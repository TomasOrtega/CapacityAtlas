/-
Copyright 2026 the agentic-information-theory contributors
SPDX-License-Identifier: Apache-2.0

Adapted from gokhanmergen/agentic-information-theory at 9ccdd654b096ee8e245964f1b67731eaf3e7b42b.
Upstream file: lean/InfoTheory/Solutions/DegradedMessageSetsBcThreeReceiversSupport/SimplexCert.lean.
Imports and declaration metadata adapted for Capacity Atlas.
-/

import CapacityAtlas.Proofs.ThreeReceiverDegradedMessages.LogBounds
import CapacityAtlas.Proofs.ThreeReceiverDegradedMessages.SimplexTreeData

/-!
# Kernel-Certified 2D Simplex Upper Bound `simplexObj ≤ 7215 / 10000`

Proves that for every `(p₀, p₁, p₂) ∈ Δ₃` and every `μ ∈ [0, min(p₁, p₂)]`,
```
simplexObj p₀ p₁ p₂ μ
  := (15 / 16) * (η₂ p₀ + η₂ p₁ + η₂ p₂)
   - (47 / 48) * (h₂ p₁ + h₂ p₂)
   - (1 / 6) * μ
   + (17 / 48) * (η₂ (p₀ + μ) + η₂ (p₁ - μ) + η₂ (p₂ - μ) + η₂ μ)
   + (591 / 1000) * (p₁ + p₂)
  ≤ 7215 / 10000.
```

## Certificate soundness
1. For any positive `(a₀, a₁, a₂)` and positive `(q₀₀, q₀₁, q₁₀, q₁₁)` satisfying
   `8 ln 2 + 17 ln((q₀₀ q₁₁)/(q₀₁ q₁₀)) ≥ 0`, applying Gibbs' inequality (`FiniteDistribution.entropyBits_le_crossEntropy`)
   to the 3-outcome law `(p₀, p₁, p₂)` and the 4-outcome law `(p₀+μ, p₁-μ, p₂-μ, μ)` cancels the
   `μ`-term completely (`≤ 0`) and yields a **convex** upper-bound function `U_{a,q}(p₀, p₁, p₂)`
   (`linear - (47/48) (h(p₁) + h(p₂))`).
2. Because `U_{a,q}` is convex on `Δ₃`, its maximum over any triangle `conv(v₀, v₁, v₂)` is bounded
   by `max_{i ∈ {0, 1, 2}} U_{a,q}(vᵢ)`.
3. Structural induction over the 273-leaf binary subdivision tree `certTree` covering the
   half-simplex `Δ₃ ∩ {p₁ ≤ p₂}`, verified by `decide` using `logIntLo` / `logIntHi`, certifies
   the global bound `≤ 7215 / 10000` (and symmetry `p₁ ↔ p₂` extends it to all of `Δ₃`).
-/

open scoped BigOperators
open CapacityAtlas

namespace InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport

/-- The 2D+μ objective arising from Claim 3 at `e = 1/16`, `λ = 4/3`, `s = -591/1000`. -/
noncomputable def simplexObj (p0 p1 p2 mu : ℝ) : ℝ :=
  (15 / 16 : ℝ) * (η₂ p0 + η₂ p1 + η₂ p2)
  - (47 / 48 : ℝ) * (h₂ p1 + h₂ p2)
  - (1 / 6 : ℝ) * mu
  + (17 / 48 : ℝ) * (η₂ (p0 + mu) + η₂ (p1 - mu) + η₂ (p2 - mu) + η₂ mu)
  + (591 / 1000 : ℝ) * (p1 + p2)

/-- Convex Gibbs-tangent upper bound `U_{a,q}(p0, p1, p2)` for positive parameters
    `a = (a0, a1, a2)` (sum `A`) and `q = (q00, q01, q10, q11)` (sum `Q`). -/
private noncomputable def tangentUB (a0 a1 a2 q00 q01 q10 q11 : ℕ) (p0 p1 p2 : ℝ) : ℝ :=
  let A : ℝ := (a0 + a1 + a2 : ℕ)
  let Q : ℝ := (q00 + q01 + q10 + q11 : ℕ)
  (-(15 / 16 : ℝ) * (p0 * Real.logb 2 ((a0 : ℝ) / A) + p1 * Real.logb 2 ((a1 : ℝ) / A) + p2 * Real.logb 2 ((a2 : ℝ) / A))
    - (17 / 48 : ℝ) * (p0 * Real.logb 2 ((q00 : ℝ) / Q) + p1 * Real.logb 2 ((q01 : ℝ) / Q) + p2 * Real.logb 2 ((q10 : ℝ) / Q))
    - (47 / 48 : ℝ) * (h₂ p1 + h₂ p2)
    + (591 / 1000 : ℝ) * (p1 + p2))

private lemma gibbs_weights {n : ℕ} (p q : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hp_sum : ∑ i, p i = 1) (hq_sum : ∑ i, q i = 1) :
    ∑ i, η₂ (p i) ≤ ∑ i, -p i * Real.logb 2 (q i) := by
  let P : FiniteDistribution (Fin n) := ⟨p, hp, hp_sum⟩
  let Q : FiniteDistribution (Fin n) := ⟨q, fun i => (hq i).le, hq_sum⟩
  exact (P.entropyBits_eq_sum ▸ P.entropyBits_le_crossEntropy Q
    (fun i hi => ((hq i).ne' hi).elim))

/-! ### Gibbs upper bound -/

private theorem simplexObj_le_tangentUB {a0 a1 a2 q00 q01 q10 q11 : ℕ}
    (ha0 : 0 < a0) (ha1 : 0 < a1) (ha2 : 0 < a2)
    (hq00 : 0 < q00) (hq01 : 0 < q01) (hq10 : 0 < q10) (hq11 : 0 < q11)
    (hmu_cancel : 0 ≤ 8 * Real.log 2 +
      17 * Real.log (((q00 * q11 : ℕ) : ℝ) / ((q01 * q10 : ℕ) : ℝ)))
    {p0 p1 p2 mu : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hsum : p0 + p1 + p2 = 1)
    (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ p1) (hmu2 : mu ≤ p2) :
    simplexObj p0 p1 p2 mu ≤ tangentUB a0 a1 a2 q00 q01 q10 q11 p0 p1 p2 := by
  set A : ℝ := ((a0 + a1 + a2 : ℕ) : ℝ)
  set Q : ℝ := ((q00 + q01 + q10 + q11 : ℕ) : ℝ)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hQ_pos : 0 < Q := by dsimp [Q]; positivity
  have hg3 := gibbs_weights ![p0, p1, p2] ![(a0 : ℝ) / A, a1 / A, a2 / A]
    (fun i => by fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> simp <;> positivity)
    (by simpa [Fin.sum_univ_three] using hsum)
    (by simp [Fin.sum_univ_three, A]; field_simp)
  have hg4 := gibbs_weights ![p0 + mu, p1 - mu, p2 - mu, mu]
    ![(q00 : ℝ) / Q, q01 / Q, q10 / Q, q11 / Q]
    (fun i => by fin_cases i <;> simp <;> linarith)
    (fun i => by fin_cases i <;> simp <;> positivity)
    (by simp [Fin.sum_univ_four]; linarith)
    (by simp [Fin.sum_univ_four, Q]; field_simp)
  simp [Fin.sum_univ_three] at hg3
  simp [Fin.sum_univ_four] at hg4
  -- Show `-(1/6) * mu - (17/48) * mu * (Real.logb 2(q00/Q) + Real.logb 2(q11/Q) - Real.logb 2(q01/Q) - Real.logb 2(q10/Q)) ≤ 0`
  have hln2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_comb :
      Real.logb 2 ((q00 : ℝ) / Q) + Real.logb 2 ((q11 : ℝ) / Q) -
        Real.logb 2 ((q01 : ℝ) / Q) - Real.logb 2 ((q10 : ℝ) / Q) =
      Real.log (((q00 * q11 : ℕ) : ℝ) / ((q01 * q10 : ℕ) : ℝ)) / Real.log 2 := by
    have hq00r : (0 : ℝ) < (q00 : ℝ) := Nat.cast_pos.mpr hq00
    have hq01r : (0 : ℝ) < (q01 : ℝ) := Nat.cast_pos.mpr hq01
    have hq10r : (0 : ℝ) < (q10 : ℝ) := Nat.cast_pos.mpr hq10
    have hq11r : (0 : ℝ) < (q11 : ℝ) := Nat.cast_pos.mpr hq11
    unfold Real.logb
    push_cast
    rw [Real.log_div hq00r.ne' hQ_pos.ne', Real.log_div hq11r.ne' hQ_pos.ne',
      Real.log_div hq01r.ne' hQ_pos.ne', Real.log_div hq10r.ne' hQ_pos.ne',
      Real.log_div (by positivity) (by positivity),
      Real.log_mul hq00r.ne' hq11r.ne', Real.log_mul hq01r.ne' hq10r.ne']
    ring
  have hcoeff_nonneg :
      0 ≤ (1 / 6 : ℝ) + (17 / 48 : ℝ) *
        (Real.logb 2 ((q00 : ℝ) / Q) + Real.logb 2 ((q11 : ℝ) / Q) -
          Real.logb 2 ((q01 : ℝ) / Q) - Real.logb 2 ((q10 : ℝ) / Q)) := by
    rw [hlog_comb]
    have hrew : (1 / 6 : ℝ) + (17 / 48 : ℝ) *
        (Real.log (((q00 * q11 : ℕ) : ℝ) / ((q01 * q10 : ℕ) : ℝ)) / Real.log 2) =
        (8 * Real.log 2 + 17 * Real.log (((q00 * q11 : ℕ) : ℝ) / ((q01 * q10 : ℕ) : ℝ))) /
          (48 * Real.log 2) := by
      field_simp [hln2_pos.ne']; ring
    rw [hrew]
    exact div_nonneg hmu_cancel (by positivity)
  have hmu_term : -mu * ((1 / 6 : ℝ) + (17 / 48 : ℝ) *
      (Real.logb 2 ((q00 : ℝ) / Q) + Real.logb 2 ((q11 : ℝ) / Q) -
        Real.logb 2 ((q01 : ℝ) / Q) - Real.logb 2 ((q10 : ℝ) / Q))) ≤ 0 := by
    nlinarith
  unfold simplexObj tangentUB
  dsimp only
  change _ ≤ -(15 / 16 : ℝ) * (p0 * Real.logb 2 ((a0 : ℝ) / A) + p1 * Real.logb 2 ((a1 : ℝ) / A) +
      p2 * Real.logb 2 ((a2 : ℝ) / A)) -
    (17 / 48 : ℝ) * (p0 * Real.logb 2 ((q00 : ℝ) / Q) + p1 * Real.logb 2 ((q01 : ℝ) / Q) +
      p2 * Real.logb 2 ((q10 : ℝ) / Q)) -
    (47 / 48 : ℝ) * (h₂ p1 + h₂ p2) + (591 / 1000 : ℝ) * (p1 + p2)
  linarith

/-! ### Convexity of the Gibbs upper bound -/

private lemma binaryEntropy_concave_three {w0 w1 w2 x0 x1 x2 : ℝ}
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hwsum : w0 + w1 + w2 = 1)
    (hx0 : 0 ≤ x0) (hx0' : x0 ≤ 1) (hx1 : 0 ≤ x1) (hx1' : x1 ≤ 1)
    (hx2 : 0 ≤ x2) (hx2' : x2 ≤ 1) :
    w0 * h₂ x0 + w1 * h₂ x1 + w2 * h₂ x2 ≤
      h₂ (w0 * x0 + w1 * x1 + w2 * x2) := by
  have h := Real.strictConcave_binEntropy.concaveOn.le_map_sum
    (t := Finset.univ) (w := ![w0, w1, w2]) (p := ![x0, x1, x2])
    (fun i _ => by fin_cases i <;> assumption)
    (by simpa [Fin.sum_univ_three] using hwsum)
    (fun i _ => by fin_cases i <;> exact ⟨by assumption, by assumption⟩)
  simp [Fin.sum_univ_three, smul_eq_mul] at h
  simpa only [mul_div_assoc, add_div] using
    div_le_div_of_nonneg_right h (Real.log_pos one_lt_two).le

private lemma tangentUB_convex_three (a0 a1 a2 q00 q01 q10 q11 : ℕ)
    {w0 w1 w2 : ℝ} (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hwsum : w0 + w1 + w2 = 1)
    {v00 v01 v02 v10 v11 v12 v20 v21 v22 : ℝ}
    (hv01 : 0 ≤ v01) (hv01' : v01 ≤ 1) (hv11 : 0 ≤ v11) (hv11' : v11 ≤ 1)
    (hv21 : 0 ≤ v21) (hv21' : v21 ≤ 1)
    (hv02 : 0 ≤ v02) (hv02' : v02 ≤ 1) (hv12 : 0 ≤ v12) (hv12' : v12 ≤ 1)
    (hv22 : 0 ≤ v22) (hv22' : v22 ≤ 1) :
    tangentUB a0 a1 a2 q00 q01 q10 q11
        (w0 * v00 + w1 * v10 + w2 * v20)
        (w0 * v01 + w1 * v11 + w2 * v21)
        (w0 * v02 + w1 * v12 + w2 * v22) ≤
      w0 * tangentUB a0 a1 a2 q00 q01 q10 q11 v00 v01 v02 +
      w1 * tangentUB a0 a1 a2 q00 q01 q10 q11 v10 v11 v12 +
      w2 * tangentUB a0 a1 a2 q00 q01 q10 q11 v20 v21 v22 := by
  have hc1 := binaryEntropy_concave_three hw0 hw1 hw2 hwsum hv01 hv01' hv11 hv11' hv21 hv21'
  have hc2 := binaryEntropy_concave_three hw0 hw1 hw2 hwsum hv02 hv02' hv12 hv12' hv22 hv22'
  unfold tangentUB
  dsimp only
  linarith

/-! ### Integer certificate checker -/

/-- Fixed-point upper bound for `10^9 * n * ln(n / D)` (returns `0` at `n = 0` or `n = D`). -/
private def pLogPHi (n D : ℕ) : ℤ :=
  if n == 0 || n == D then 0 else (n : ℤ) * logIntHi n D

/-- Check a single integer vertex `(n0, n1, n2)` (with `n0 + n1 + n2 = D`) against precomputed
    `la0, la1, la2, lq00, lq01, lq10`. -/
private def checkVertex (n0 n1 n2 D : ℕ) (la0 la1 la2 lq00 lq01 lq10 : ℤ) : Bool :=
  let term1 : ℤ :=
    -45 * ((n0 : ℤ) * la0 + (n1 : ℤ) * la1 + (n2 : ℤ) * la2) -
    17 * ((n0 : ℤ) * lq00 + (n1 : ℤ) * lq01 + (n2 : ℤ) * lq10)
  let term2 : ℤ :=
    47 * (pLogPHi n1 D + pLogPHi (D - n1) D + pLogPHi n2 D + pLogPHi (D - n2) D)
  let cLn2 : ℤ := 28368 * ((n1 : ℤ) + (n2 : ℤ)) - 34632 * (D : ℤ)
  let term3 : ℤ := cLn2 * (if 0 ≤ cLn2 then ln2IntHi else ln2IntLo)
  decide (1000 * (term1 + term2) + term3 ≤ 0)

/-- Check all 3 vertices and the `μ`-cancellation condition of a leaf. -/
private def checkLeaf (v0 v1 v2 : ℕ × ℕ × ℕ) (D a0 a1 a2 q00 q01 q10 q11 : ℕ) : Bool :=
  if a0 == 0 || a1 == 0 || a2 == 0 || q00 == 0 || q01 == 0 || q10 == 0 || q11 == 0 then false
  else if decide (8 * ln2IntLo + 17 * logIntLo (q00 * q11) (q01 * q10) < 0) then false
  else
    let A := a0 + a1 + a2
    let Q := q00 + q01 + q10 + q11
    let la0 := logIntLo a0 A
    let la1 := logIntLo a1 A
    let la2 := logIntLo a2 A
    let lq00 := logIntLo q00 Q
    let lq01 := logIntLo q01 Q
    let lq10 := logIntLo q10 Q
    checkVertex v0.1 v0.2.1 v0.2.2 D la0 la1 la2 lq00 lq01 lq10 &&
    checkVertex v1.1 v1.2.1 v1.2.2 D la0 la1 la2 lq00 lq01 lq10 &&
    checkVertex v2.1 v2.2.1 v2.2.2 D la0 la1 la2 lq00 lq01 lq10

/-- Recursive computable checker for a `TriTree`. -/
private def checkTree : TriTree → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → ℕ → Bool
  | .leaf a0 a1 a2 q00 q01 q10 q11, v0, v1, v2, D =>
      checkLeaf v0 v1 v2 D a0 a1 a2 q00 q01 q10 q11
  | .s01 l r, v0, v1, v2, D =>
      let m := v0 + v1
      checkTree l (v0 + v0) m (v2 + v2) (2 * D) &&
      checkTree r m (v1 + v1) (v2 + v2) (2 * D)
  | .s12 l r, v0, v1, v2, D =>
      let m := v1 + v2
      checkTree l (v0 + v0) (v1 + v1) m (2 * D) &&
      checkTree r (v0 + v0) m (v2 + v2) (2 * D)
  | .s20 l r, v0, v1, v2, D =>
      let m := v2 + v0
      checkTree l (v0 + v0) (v1 + v1) m (2 * D) &&
      checkTree r m (v1 + v1) (v2 + v2) (2 * D)

/-! ### Soundness of the checker -/

private lemma pLogPHi_bound (n : ℕ) {D : ℕ} (hD : 0 < D) :
    -(D : ℝ) * Real.log 2 * η₂ ((n : ℝ) / (D : ℝ)) ≤
      (pLogPHi n D : ℝ) / (logScale : ℝ) := by
  have hD_r : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hln2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold pLogPHi
  by_cases h0 : n = 0
  · subst h0; simp
  by_cases hEq : n = D
  · subst hEq
    have : ((n : ℝ) / (n : ℝ)) = 1 := div_self hD_r.ne'
    simp [this]
  · have hcond : (n == 0 || n == D) = false := by simp [h0, hEq]
    rw [if_neg (by rw [hcond]; decide)]
    have hn_pos : 0 < n := Nat.pos_of_ne_zero h0
    have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hsimp : -(D : ℝ) * Real.log 2 *
        (-((n : ℝ) / (D : ℝ)) * (Real.log ((n : ℝ) / (D : ℝ)) / Real.log 2)) =
        (n : ℝ) * Real.log ((n : ℝ) / (D : ℝ)) := by
      field_simp [hD_r.ne', hln2_pos.ne']
    simp only [Real.logb]
    rw [hsimp]
    have hhi := le_logIntHi hn_pos hD
    push_cast
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hhi hn_r.le

private lemma checkVertex_sound {n0 n1 n2 D a0 a1 a2 q00 q01 q10 q11 : ℕ}
    (hD : 0 < D) (hsum : n0 + n1 + n2 = D)
    (ha0 : 0 < a0) (ha1 : 0 < a1) (ha2 : 0 < a2)
    (hq00 : 0 < q00) (hq01 : 0 < q01) (hq10 : 0 < q10) (hq11 : 0 < q11)
    (hchk : checkVertex n0 n1 n2 D
      (logIntLo a0 (a0 + a1 + a2)) (logIntLo a1 (a0 + a1 + a2)) (logIntLo a2 (a0 + a1 + a2))
      (logIntLo q00 (q00 + q01 + q10 + q11)) (logIntLo q01 (q00 + q01 + q10 + q11))
      (logIntLo q10 (q00 + q01 + q10 + q11)) = true) :
    tangentUB a0 a1 a2 q00 q01 q10 q11
      ((n0 : ℝ) / (D : ℝ)) ((n1 : ℝ) / (D : ℝ)) ((n2 : ℝ) / (D : ℝ)) ≤ 7215 / 10000 := by
  set A := a0 + a1 + a2
  set Q := q00 + q01 + q10 + q11
  have hA : 0 < A := by omega
  have hQ : 0 < Q := by omega
  have hD_r : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hln2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hS_pos : (0 : ℝ) < (logScale : ℝ) := by unfold logScale; norm_num
  -- Unpack `hchk` into an integer inequality
  unfold checkVertex at hchk
  simp only [decide_eq_true_eq] at hchk
  set la0 := logIntLo a0 A
  set la1 := logIntLo a1 A
  set la2 := logIntLo a2 A
  set lq00 := logIntLo q00 Q
  set lq01 := logIntLo q01 Q
  set lq10 := logIntLo q10 Q
  set term1 : ℤ := -45 * ((n0 : ℤ) * la0 + (n1 : ℤ) * la1 + (n2 : ℤ) * la2) -
    17 * ((n0 : ℤ) * lq00 + (n1 : ℤ) * lq01 + (n2 : ℤ) * lq10)
  set term2 : ℤ := 47 * (pLogPHi n1 D + pLogPHi (D - n1) D + pLogPHi n2 D + pLogPHi (D - n2) D)
  set cLn2 : ℤ := 28368 * ((n1 : ℤ) + (n2 : ℤ)) - 34632 * (D : ℤ)
  set term3 : ℤ := cLn2 * (if 0 ≤ cLn2 then ln2IntHi else ln2IntLo)
  have hint_r : (1000 : ℝ) * ((term1 : ℝ) + (term2 : ℝ)) + (term3 : ℝ) ≤ 0 := by
    exact_mod_cast hchk
  -- Divide by `logScale`
  have hint_scaled : (1000 : ℝ) * ((term1 : ℝ) / (logScale : ℝ) + (term2 : ℝ) / (logScale : ℝ)) +
      (term3 : ℝ) / (logScale : ℝ) ≤ 0 := by
    have := div_nonpos_of_nonpos_of_nonneg hint_r hS_pos.le
    linarith [show (1000 * ((term1 : ℝ) + (term2 : ℝ)) + (term3 : ℝ)) / (logScale : ℝ) =
      1000 * ((term1 : ℝ) / (logScale : ℝ) + (term2 : ℝ) / (logScale : ℝ)) +
        (term3 : ℝ) / (logScale : ℝ) by ring]
  -- Bound the true real expression by the fixed-point terms
  have hla0 : (la0 : ℝ) / (logScale : ℝ) ≤ Real.log ((a0 : ℝ) / (A : ℝ)) := logIntLo_le ha0 hA
  have hla1 : (la1 : ℝ) / (logScale : ℝ) ≤ Real.log ((a1 : ℝ) / (A : ℝ)) := logIntLo_le ha1 hA
  have hla2 : (la2 : ℝ) / (logScale : ℝ) ≤ Real.log ((a2 : ℝ) / (A : ℝ)) := logIntLo_le ha2 hA
  have hlq00 : (lq00 : ℝ) / (logScale : ℝ) ≤ Real.log ((q00 : ℝ) / (Q : ℝ)) := logIntLo_le hq00 hQ
  have hlq01 : (lq01 : ℝ) / (logScale : ℝ) ≤ Real.log ((q01 : ℝ) / (Q : ℝ)) := logIntLo_le hq01 hQ
  have hlq10 : (lq10 : ℝ) / (logScale : ℝ) ≤ Real.log ((q10 : ℝ) / (Q : ℝ)) := logIntLo_le hq10 hQ
  have hterm1 :
      -45 * ((n0 : ℝ) * Real.log ((a0 : ℝ) / (A : ℝ)) + (n1 : ℝ) * Real.log ((a1 : ℝ) / (A : ℝ)) +
        (n2 : ℝ) * Real.log ((a2 : ℝ) / (A : ℝ))) -
      17 * ((n0 : ℝ) * Real.log ((q00 : ℝ) / (Q : ℝ)) + (n1 : ℝ) * Real.log ((q01 : ℝ) / (Q : ℝ)) +
        (n2 : ℝ) * Real.log ((q10 : ℝ) / (Q : ℝ))) ≤ (term1 : ℝ) / (logScale : ℝ) := by
    have ht1 : (term1 : ℝ) / (logScale : ℝ) =
        -45 * ((n0 : ℝ) * ((la0 : ℝ) / (logScale : ℝ)) +
          (n1 : ℝ) * ((la1 : ℝ) / (logScale : ℝ)) +
          (n2 : ℝ) * ((la2 : ℝ) / (logScale : ℝ))) -
        17 * ((n0 : ℝ) * ((lq00 : ℝ) / (logScale : ℝ)) +
          (n1 : ℝ) * ((lq01 : ℝ) / (logScale : ℝ)) +
          (n2 : ℝ) * ((lq10 : ℝ) / (logScale : ℝ))) := by
      dsimp only [term1]; push_cast; ring
    rw [ht1]
    have hn0 : (0 : ℝ) ≤ (n0 : ℝ) := Nat.cast_nonneg n0
    have hn1 : (0 : ℝ) ≤ (n1 : ℝ) := Nat.cast_nonneg n1
    have hn2 : (0 : ℝ) ≤ (n2 : ℝ) := Nat.cast_nonneg n2
    nlinarith
  have hn1_le : n1 ≤ D := by omega
  have hn2_le : n2 ≤ D := by omega
  have h1mn1 : (1 : ℝ) - (n1 : ℝ) / (D : ℝ) = ((D - n1 : ℕ) : ℝ) / (D : ℝ) := by
    rw [Nat.cast_sub hn1_le]; field_simp [hD_r.ne']
  have h1mn2 : (1 : ℝ) - (n2 : ℝ) / (D : ℝ) = ((D - n2 : ℕ) : ℝ) / (D : ℝ) := by
    rw [Nat.cast_sub hn2_le]; field_simp [hD_r.ne']
  have hterm2 :
      -47 * (D : ℝ) * Real.log 2 *
        (h₂ ((n1 : ℝ) / (D : ℝ)) + h₂ ((n2 : ℝ) / (D : ℝ))) ≤
      (term2 : ℝ) / (logScale : ℝ) := by
    have hb1 := pLogPHi_bound n1 hD
    have hb2 := pLogPHi_bound (D - n1) hD
    have hb3 := pLogPHi_bound n2 hD
    have hb4 := pLogPHi_bound (D - n2) hD
    have ht2 : (term2 : ℝ) / (logScale : ℝ) =
        47 * ((pLogPHi n1 D : ℝ) / (logScale : ℝ) +
          (pLogPHi (D - n1) D : ℝ) / (logScale : ℝ) +
          (pLogPHi n2 D : ℝ) / (logScale : ℝ) +
          (pLogPHi (D - n2) D : ℝ) / (logScale : ℝ)) := by
      dsimp only [term2]; push_cast; ring
    rw [ht2]
    simp only [binEntropy_bits_eq_sum]
    rw [h1mn1, h1mn2]
    linarith
  have hterm3 : (cLn2 : ℝ) * Real.log 2 ≤ (term3 : ℝ) / (logScale : ℝ) := by
    dsimp only [term3]
    split_ifs with hc
    · push_cast
      have hc_r : (0 : ℝ) ≤ (cLn2 : ℝ) := by exact_mod_cast hc
      have hln : Real.log 2 ≤ (ln2IntHi : ℝ) / (logScale : ℝ) := by
        unfold ln2IntHi logScale; linarith [Real.log_two_lt_d9]
      calc (cLn2 : ℝ) * Real.log 2
        _ ≤ (cLn2 : ℝ) * ((ln2IntHi : ℝ) / (logScale : ℝ)) := mul_le_mul_of_nonneg_left hln hc_r
        _ = (cLn2 : ℝ) * (ln2IntHi : ℝ) / (logScale : ℝ) := by ring
    · push_cast
      have hc_r : (cLn2 : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hc).le
      have hln : (ln2IntLo : ℝ) / (logScale : ℝ) ≤ Real.log 2 := by
        unfold ln2IntLo logScale; linarith [Real.log_two_gt_d9]
      calc (cLn2 : ℝ) * Real.log 2
        _ ≤ (cLn2 : ℝ) * ((ln2IntLo : ℝ) / (logScale : ℝ)) := mul_le_mul_of_nonpos_left hln hc_r
        _ = (cLn2 : ℝ) * (ln2IntLo : ℝ) / (logScale : ℝ) := by ring
  -- Combine and divide by `48000 * D * Real.log 2 > 0`
  have hcomb : (48000 * (D : ℝ) * Real.log 2) *
      (tangentUB a0 a1 a2 q00 q01 q10 q11
        ((n0 : ℝ) / (D : ℝ)) ((n1 : ℝ) / (D : ℝ)) ((n2 : ℝ) / (D : ℝ)) - 7215 / 10000) ≤ 0 := by
    have hEq : (48000 * (D : ℝ) * Real.log 2) *
        (tangentUB a0 a1 a2 q00 q01 q10 q11
          ((n0 : ℝ) / (D : ℝ)) ((n1 : ℝ) / (D : ℝ)) ((n2 : ℝ) / (D : ℝ)) - 7215 / 10000) =
        1000 * (-45 * ((n0 : ℝ) * Real.log ((a0 : ℝ) / (A : ℝ)) +
            (n1 : ℝ) * Real.log ((a1 : ℝ) / (A : ℝ)) +
            (n2 : ℝ) * Real.log ((a2 : ℝ) / (A : ℝ))) -
          17 * ((n0 : ℝ) * Real.log ((q00 : ℝ) / (Q : ℝ)) +
            (n1 : ℝ) * Real.log ((q01 : ℝ) / (Q : ℝ)) +
            (n2 : ℝ) * Real.log ((q10 : ℝ) / (Q : ℝ))) +
          (-47 * (D : ℝ) * Real.log 2 *
            (h₂ ((n1 : ℝ) / (D : ℝ)) + h₂ ((n2 : ℝ) / (D : ℝ))))) +
        (cLn2 : ℝ) * Real.log 2 := by
      unfold tangentUB Real.logb
      dsimp only [A, Q, cLn2]
      push_cast
      have hA_ne : ((a0 : ℝ) + (a1 : ℝ) + (a2 : ℝ)) ≠ 0 := by positivity
      have hQ_ne : ((q00 : ℝ) + (q01 : ℝ) + (q10 : ℝ) + (q11 : ℝ)) ≠ 0 := by positivity
      field_simp [hD_r.ne', hln2_pos.ne', hA_ne, hQ_ne]
      ring
    rw [hEq]
    linarith
  have hpos_fac : 0 < 48000 * (D : ℝ) * Real.log 2 := by positivity
  have hsub := nonpos_of_mul_nonpos_right hcomb hpos_fac
  linarith

private lemma checkLeaf_sound {v0 v1 v2 : ℕ × ℕ × ℕ} {D a0 a1 a2 q00 q01 q10 q11 : ℕ}
    (hD : 0 < D)
    (hv0 : v0.1 + v0.2.1 + v0.2.2 = D)
    (hv1 : v1.1 + v1.2.1 + v1.2.2 = D)
    (hv2 : v2.1 + v2.2.1 + v2.2.2 = D)
    (hchk : checkLeaf v0 v1 v2 D a0 a1 a2 q00 q01 q10 q11 = true)
    {w0 w1 w2 mu : ℝ}
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hwsum : w0 + w1 + w2 = 1)
    (hmu0 : 0 ≤ mu)
    (hmu1 : mu ≤ w0 * ((v0.2.1 : ℝ) / (D : ℝ)) + w1 * ((v1.2.1 : ℝ) / (D : ℝ)) +
      w2 * ((v2.2.1 : ℝ) / (D : ℝ)))
    (hmu2 : mu ≤ w0 * ((v0.2.2 : ℝ) / (D : ℝ)) + w1 * ((v1.2.2 : ℝ) / (D : ℝ)) +
      w2 * ((v2.2.2 : ℝ) / (D : ℝ))) :
    simplexObj
      (w0 * ((v0.1 : ℝ) / (D : ℝ)) + w1 * ((v1.1 : ℝ) / (D : ℝ)) + w2 * ((v2.1 : ℝ) / (D : ℝ)))
      (w0 * ((v0.2.1 : ℝ) / (D : ℝ)) + w1 * ((v1.2.1 : ℝ) / (D : ℝ)) + w2 * ((v2.2.1 : ℝ) / (D : ℝ)))
      (w0 * ((v0.2.2 : ℝ) / (D : ℝ)) + w1 * ((v1.2.2 : ℝ) / (D : ℝ)) + w2 * ((v2.2.2 : ℝ) / (D : ℝ)))
      mu ≤ 7215 / 10000 := by
  unfold checkLeaf at hchk
  split_ifs at hchk with hzero hneg
  · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hzero
    have ha0 : 0 < a0 := Nat.pos_of_ne_zero hzero.1.1.1.1.1.1
    have ha1 : 0 < a1 := Nat.pos_of_ne_zero hzero.1.1.1.1.1.2
    have ha2 : 0 < a2 := Nat.pos_of_ne_zero hzero.1.1.1.1.2
    have hq00 : 0 < q00 := Nat.pos_of_ne_zero hzero.1.1.1.2
    have hq01 : 0 < q01 := Nat.pos_of_ne_zero hzero.1.1.2
    have hq10 : 0 < q10 := Nat.pos_of_ne_zero hzero.1.2
    have hq11 : 0 < q11 := Nat.pos_of_ne_zero hzero.2
    simp only [decide_eq_true_eq, not_lt] at hneg
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hchk
    -- Prove `μ`-cancellation
    have hmu_cancel : 0 ≤ 8 * Real.log 2 +
        17 * Real.log (((q00 * q11 : ℕ) : ℝ) / ((q01 * q10 : ℕ) : ℝ)) := by
      have hS_pos : (0 : ℝ) < (logScale : ℝ) := by unfold logScale; norm_num
      have hlog := logIntLo_le (Nat.mul_pos hq00 hq11) (Nat.mul_pos hq01 hq10)
      have hln2 : (ln2IntLo : ℝ) / (logScale : ℝ) ≤ Real.log 2 := by
        unfold ln2IntLo logScale; linarith [Real.log_two_gt_d9]
      have hneg_r : (0 : ℝ) ≤ 8 * (ln2IntLo : ℝ) + 17 * (logIntLo (q00 * q11) (q01 * q10) : ℝ) := by
        exact_mod_cast hneg
      have hdiv := div_nonneg hneg_r hS_pos.le
      have hrew : (8 * (ln2IntLo : ℝ) + 17 * (logIntLo (q00 * q11) (q01 * q10) : ℝ)) /
          (logScale : ℝ) =
          8 * ((ln2IntLo : ℝ) / (logScale : ℝ)) +
            17 * ((logIntLo (q00 * q11) (q01 * q10) : ℝ) / (logScale : ℝ)) := by ring
      linarith
    have hD_r : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hp0_nn : 0 ≤ w0 * ((v0.1 : ℝ) / (D : ℝ)) + w1 * ((v1.1 : ℝ) / (D : ℝ)) +
        w2 * ((v2.1 : ℝ) / (D : ℝ)) := by positivity
    have hp1_nn : 0 ≤ w0 * ((v0.2.1 : ℝ) / (D : ℝ)) + w1 * ((v1.2.1 : ℝ) / (D : ℝ)) +
        w2 * ((v2.2.1 : ℝ) / (D : ℝ)) := by positivity
    have hp2_nn : 0 ≤ w0 * ((v0.2.2 : ℝ) / (D : ℝ)) + w1 * ((v1.2.2 : ℝ) / (D : ℝ)) +
        w2 * ((v2.2.2 : ℝ) / (D : ℝ)) := by positivity
    have hsum_v : ∀ v : ℕ × ℕ × ℕ, v.1 + v.2.1 + v.2.2 = D →
        (v.1 : ℝ) / (D : ℝ) + (v.2.1 : ℝ) / (D : ℝ) + (v.2.2 : ℝ) / (D : ℝ) = 1 := by
      intro v hv
      have : (v.1 : ℝ) + (v.2.1 : ℝ) + (v.2.2 : ℝ) = (D : ℝ) := by exact_mod_cast hv
      field_simp [hD_r.ne']; linarith
    have hpsum : (w0 * ((v0.1 : ℝ) / (D : ℝ)) + w1 * ((v1.1 : ℝ) / (D : ℝ)) + w2 * ((v2.1 : ℝ) / (D : ℝ))) +
        (w0 * ((v0.2.1 : ℝ) / (D : ℝ)) + w1 * ((v1.2.1 : ℝ) / (D : ℝ)) + w2 * ((v2.2.1 : ℝ) / (D : ℝ))) +
        (w0 * ((v0.2.2 : ℝ) / (D : ℝ)) + w1 * ((v1.2.2 : ℝ) / (D : ℝ)) + w2 * ((v2.2.2 : ℝ) / (D : ℝ))) = 1 := by
      have s0 := hsum_v v0 hv0; have s1 := hsum_v v1 hv1; have s2 := hsum_v v2 hv2
      have hfactor :
          (w0 * ((v0.1 : ℝ) / (D : ℝ)) + w1 * ((v1.1 : ℝ) / (D : ℝ)) + w2 * ((v2.1 : ℝ) / (D : ℝ))) +
          (w0 * ((v0.2.1 : ℝ) / (D : ℝ)) + w1 * ((v1.2.1 : ℝ) / (D : ℝ)) + w2 * ((v2.2.1 : ℝ) / (D : ℝ))) +
          (w0 * ((v0.2.2 : ℝ) / (D : ℝ)) + w1 * ((v1.2.2 : ℝ) / (D : ℝ)) + w2 * ((v2.2.2 : ℝ) / (D : ℝ))) =
          w0 * ((v0.1 : ℝ) / (D : ℝ) + (v0.2.1 : ℝ) / (D : ℝ) + (v0.2.2 : ℝ) / (D : ℝ)) +
          w1 * ((v1.1 : ℝ) / (D : ℝ) + (v1.2.1 : ℝ) / (D : ℝ) + (v1.2.2 : ℝ) / (D : ℝ)) +
          w2 * ((v2.1 : ℝ) / (D : ℝ) + (v2.2.1 : ℝ) / (D : ℝ) + (v2.2.2 : ℝ) / (D : ℝ)) := by ring
      rw [hfactor, s0, s1, s2]; linarith
    have hstep1 := simplexObj_le_tangentUB ha0 ha1 ha2 hq00 hq01 hq10 hq11 hmu_cancel
      hp0_nn hp1_nn hp2_nn hpsum hmu0 hmu1 hmu2
    have hdiv_le1 : ∀ a : ℕ, a ≤ D → (a : ℝ) / (D : ℝ) ≤ 1 := fun a ha =>
      (div_le_one hD_r).mpr (by exact_mod_cast ha)
    have hstep2 := tangentUB_convex_three a0 a1 a2 q00 q01 q10 q11 hw0 hw1 hw2 hwsum
      (v00 := (v0.1 : ℝ) / (D : ℝ)) (v10 := (v1.1 : ℝ) / (D : ℝ)) (v20 := (v2.1 : ℝ) / (D : ℝ))
      (by positivity) (hdiv_le1 v0.2.1 (by omega))
      (by positivity) (hdiv_le1 v1.2.1 (by omega))
      (by positivity) (hdiv_le1 v2.2.1 (by omega))
      (by positivity) (hdiv_le1 v0.2.2 (by omega))
      (by positivity) (hdiv_le1 v1.2.2 (by omega))
      (by positivity) (hdiv_le1 v2.2.2 (by omega))
    have hub0 := checkVertex_sound hD hv0 ha0 ha1 ha2 hq00 hq01 hq10 hq11 hc0
    have hub1 := checkVertex_sound hD hv1 ha0 ha1 ha2 hq00 hq01 hq10 hq11 hc1
    have hub2 := checkVertex_sound hD hv2 ha0 ha1 ha2 hq00 hq01 hq10 hq11 hc2
    have hlin : w0 * tangentUB a0 a1 a2 q00 q01 q10 q11
          ((v0.1 : ℝ) / (D : ℝ)) ((v0.2.1 : ℝ) / (D : ℝ)) ((v0.2.2 : ℝ) / (D : ℝ)) +
        w1 * tangentUB a0 a1 a2 q00 q01 q10 q11
          ((v1.1 : ℝ) / (D : ℝ)) ((v1.2.1 : ℝ) / (D : ℝ)) ((v1.2.2 : ℝ) / (D : ℝ)) +
        w2 * tangentUB a0 a1 a2 q00 q01 q10 q11
          ((v2.1 : ℝ) / (D : ℝ)) ((v2.2.1 : ℝ) / (D : ℝ)) ((v2.2.2 : ℝ) / (D : ℝ)) ≤
        7215 / 10000 := by
      have := mul_le_mul_of_nonneg_left hub0 hw0
      have := mul_le_mul_of_nonneg_left hub1 hw1
      have := mul_le_mul_of_nonneg_left hub2 hw2
      linarith
    linarith

private lemma checkTree_sound : ∀ (t : TriTree) (v0 v1 v2 : ℕ × ℕ × ℕ) (D : ℕ),
    0 < D →
    v0.1 + v0.2.1 + v0.2.2 = D →
    v1.1 + v1.2.1 + v1.2.2 = D →
    v2.1 + v2.2.1 + v2.2.2 = D →
    checkTree t v0 v1 v2 D = true →
    ∀ {w0 w1 w2 mu : ℝ},
      0 ≤ w0 → 0 ≤ w1 → 0 ≤ w2 → w0 + w1 + w2 = 1 →
      0 ≤ mu →
      mu ≤ w0 * ((v0.2.1 : ℝ) / (D : ℝ)) + w1 * ((v1.2.1 : ℝ) / (D : ℝ)) +
        w2 * ((v2.2.1 : ℝ) / (D : ℝ)) →
      mu ≤ w0 * ((v0.2.2 : ℝ) / (D : ℝ)) + w1 * ((v1.2.2 : ℝ) / (D : ℝ)) +
        w2 * ((v2.2.2 : ℝ) / (D : ℝ)) →
      simplexObj
        (w0 * ((v0.1 : ℝ) / (D : ℝ)) + w1 * ((v1.1 : ℝ) / (D : ℝ)) + w2 * ((v2.1 : ℝ) / (D : ℝ)))
        (w0 * ((v0.2.1 : ℝ) / (D : ℝ)) + w1 * ((v1.2.1 : ℝ) / (D : ℝ)) + w2 * ((v2.2.1 : ℝ) / (D : ℝ)))
        (w0 * ((v0.2.2 : ℝ) / (D : ℝ)) + w1 * ((v1.2.2 : ℝ) / (D : ℝ)) + w2 * ((v2.2.2 : ℝ) / (D : ℝ)))
        mu ≤ 7215 / 10000 := by
  intro t
  induction t with
  | leaf a0 a1 a2 q00 q01 q10 q11 =>
    intro v0 v1 v2 D hD hv0 hv1 hv2 hchk w0 w1 w2 mu hw0 hw1 hw2 hwsum hmu0 hmu1 hmu2
    exact checkLeaf_sound hD hv0 hv1 hv2 hchk hw0 hw1 hw2 hwsum hmu0 hmu1 hmu2
  | s01 l r ihl ihr =>
    intro v0 v1 v2 D hD hv0 hv1 hv2 hchk w0 w1 w2 mu hw0 hw1 hw2 hwsum hmu0 hmu1 hmu2
    simp only [checkTree, Bool.and_eq_true] at hchk
    have hD2 : 0 < 2 * D := by omega
    have hD_ne : (D : ℝ) ≠ 0 := (Nat.cast_pos.mpr hD).ne'
    rcases le_total w1 w0 with hle | hle
    · have hl := ihl (v0 + v0) (v0 + v1) (v2 + v2) (2 * D) hD2
        (by simp; omega) (by simp; omega) (by simp; omega) hchk.1
        (w0 := w0 - w1) (w1 := 2 * w1) (w2 := w2) (mu := mu)
        (by linarith) (by linarith) hw2 (by linarith) hmu0
      have hcoord : ∀ a b c : ℕ,
          (w0 - w1) * (((2 * a : ℕ) : ℝ) / ((2 * D : ℕ) : ℝ)) +
            (2 * w1) * (((a + b : ℕ) : ℝ) / ((2 * D : ℕ) : ℝ)) +
            w2 * (((2 * c : ℕ) : ℝ) / ((2 * D : ℕ) : ℝ)) =
          w0 * ((a : ℝ) / (D : ℝ)) + w1 * ((b : ℝ) / (D : ℝ)) + w2 * ((c : ℝ) / (D : ℝ)) := by
        intro a b c; push_cast; field_simp [hD_ne]; ring
      simp only [Prod.fst_add, Prod.snd_add] at hl
      simp only [← two_mul] at hl
      rw [hcoord v0.1 v1.1 v2.1, hcoord v0.2.1 v1.2.1 v2.2.1, hcoord v0.2.2 v1.2.2 v2.2.2] at hl
      exact hl hmu1 hmu2
    · have hr := ihr (v0 + v1) (v1 + v1) (v2 + v2) (2 * D) hD2
        (by simp; omega) (by simp; omega) (by simp; omega) hchk.2
        (w0 := 2 * w0) (w1 := w1 - w0) (w2 := w2) (mu := mu)
        (by linarith) (by linarith) hw2 (by linarith) hmu0
      have hcoord : ∀ a b c : ℕ,
          (2 * w0) * (((a + b : ℕ) : ℝ) / ((2 * D : ℕ) : ℝ)) +
            (w1 - w0) * (((2 * b : ℕ) : ℝ) / ((2 * D : ℕ) : ℝ)) +
            w2 * (((2 * c : ℕ) : ℝ) / ((2 * D : ℕ) : ℝ)) =
          w0 * ((a : ℝ) / (D : ℝ)) + w1 * ((b : ℝ) / (D : ℝ)) + w2 * ((c : ℝ) / (D : ℝ)) := by
        intro a b c; push_cast; field_simp [hD_ne]; ring
      simp only [Prod.fst_add, Prod.snd_add] at hr
      simp only [← two_mul] at hr
      rw [hcoord v0.1 v1.1 v2.1, hcoord v0.2.1 v1.2.1 v2.2.1, hcoord v0.2.2 v1.2.2 v2.2.2] at hr
      exact hr hmu1 hmu2
  | s12 l r ihl ihr =>
    intro v0 v1 v2 D hD hv0 hv1 hv2 hchk w0 w1 w2 mu hw0 hw1 hw2 hwsum hmu0 hmu1 hmu2
    simp only [checkTree, Bool.and_eq_true] at hchk
    have hD2 : 0 < 2 * D := by omega
    have hD_ne : (D : ℝ) ≠ 0 := (Nat.cast_pos.mpr hD).ne'
    rcases le_total w2 w1 with hle | hle
    · have hl := ihl (v0 + v0) (v1 + v1) (v1 + v2) (2 * D) hD2
        (by simp; omega) (by simp; omega) (by simp; omega) hchk.1
        (w0 := w0) (w1 := w1 - w2) (w2 := 2 * w2) (mu := mu)
        hw0 (by linarith) (by linarith) (by linarith) hmu0
      have hcoord : ∀ a b c : ℕ,
          w0 * (((2 * a : ℕ) : ℝ) / ((2 * D : ℕ) : ℝ)) +
            (w1 - w2) * (((2 * b : ℕ) : ℝ) / ((2 * D : ℕ) : ℝ)) +
            (2 * w2) * (((b + c : ℕ) : ℝ) / ((2 * D : ℕ) : ℝ)) =
          w0 * ((a : ℝ) / (D : ℝ)) + w1 * ((b : ℝ) / (D : ℝ)) + w2 * ((c : ℝ) / (D : ℝ)) := by
        intro a b c; push_cast; field_simp [hD_ne]; ring
      simp only [Prod.fst_add, Prod.snd_add] at hl
      simp only [← two_mul] at hl
      rw [hcoord v0.1 v1.1 v2.1, hcoord v0.2.1 v1.2.1 v2.2.1, hcoord v0.2.2 v1.2.2 v2.2.2] at hl
      exact hl hmu1 hmu2
    · have hr := ihr (v0 + v0) (v1 + v2) (v2 + v2) (2 * D) hD2
        (by simp; omega) (by simp; omega) (by simp; omega) hchk.2
        (w0 := w0) (w1 := 2 * w1) (w2 := w2 - w1) (mu := mu)
        hw0 (by linarith) (by linarith) (by linarith) hmu0
      have hcoord : ∀ a b c : ℕ,
          w0 * (((2 * a : ℕ) : ℝ) / ((2 * D : ℕ) : ℝ)) +
            (2 * w1) * (((b + c : ℕ) : ℝ) / ((2 * D : ℕ) : ℝ)) +
            (w2 - w1) * (((2 * c : ℕ) : ℝ) / ((2 * D : ℕ) : ℝ)) =
          w0 * ((a : ℝ) / (D : ℝ)) + w1 * ((b : ℝ) / (D : ℝ)) + w2 * ((c : ℝ) / (D : ℝ)) := by
        intro a b c; push_cast; field_simp [hD_ne]; ring
      simp only [Prod.fst_add, Prod.snd_add] at hr
      simp only [← two_mul] at hr
      rw [hcoord v0.1 v1.1 v2.1, hcoord v0.2.1 v1.2.1 v2.2.1, hcoord v0.2.2 v1.2.2 v2.2.2] at hr
      exact hr hmu1 hmu2
  | s20 l r ihl ihr =>
    intro v0 v1 v2 D hD hv0 hv1 hv2 hchk w0 w1 w2 mu hw0 hw1 hw2 hwsum hmu0 hmu1 hmu2
    simp only [checkTree, Bool.and_eq_true] at hchk
    have hD2 : 0 < 2 * D := by omega
    have hD_ne : (D : ℝ) ≠ 0 := (Nat.cast_pos.mpr hD).ne'
    rcases le_total w2 w0 with hle | hle
    · have hl := ihl (v0 + v0) (v1 + v1) (v2 + v0) (2 * D) hD2
        (by simp; omega) (by simp; omega) (by simp; omega) hchk.1
        (w0 := w0 - w2) (w1 := w1) (w2 := 2 * w2) (mu := mu)
        (by linarith) hw1 (by linarith) (by linarith) hmu0
      have hcoord : ∀ a b c : ℕ,
          (w0 - w2) * (((2 * a : ℕ) : ℝ) / ((2 * D : ℕ) : ℝ)) +
            w1 * (((2 * b : ℕ) : ℝ) / ((2 * D : ℕ) : ℝ)) +
            (2 * w2) * (((c + a : ℕ) : ℝ) / ((2 * D : ℕ) : ℝ)) =
          w0 * ((a : ℝ) / (D : ℝ)) + w1 * ((b : ℝ) / (D : ℝ)) + w2 * ((c : ℝ) / (D : ℝ)) := by
        intro a b c; push_cast; field_simp [hD_ne]; ring
      simp only [Prod.fst_add, Prod.snd_add] at hl
      simp only [← two_mul] at hl
      rw [hcoord v0.1 v1.1 v2.1, hcoord v0.2.1 v1.2.1 v2.2.1, hcoord v0.2.2 v1.2.2 v2.2.2] at hl
      exact hl hmu1 hmu2
    · have hr := ihr (v2 + v0) (v1 + v1) (v2 + v2) (2 * D) hD2
        (by simp; omega) (by simp; omega) (by simp; omega) hchk.2
        (w0 := 2 * w0) (w1 := w1) (w2 := w2 - w0) (mu := mu)
        (by linarith) hw1 (by linarith) (by linarith) hmu0
      have hcoord : ∀ a b c : ℕ,
          (2 * w0) * (((c + a : ℕ) : ℝ) / ((2 * D : ℕ) : ℝ)) +
            w1 * (((2 * b : ℕ) : ℝ) / ((2 * D : ℕ) : ℝ)) +
            (w2 - w0) * (((2 * c : ℕ) : ℝ) / ((2 * D : ℕ) : ℝ)) =
          w0 * ((a : ℝ) / (D : ℝ)) + w1 * ((b : ℝ) / (D : ℝ)) + w2 * ((c : ℝ) / (D : ℝ)) := by
        intro a b c; push_cast; field_simp [hD_ne]; ring
      simp only [Prod.fst_add, Prod.snd_add] at hr
      simp only [← two_mul] at hr
      rw [hcoord v0.1 v1.1 v2.1, hcoord v0.2.1 v1.2.1 v2.2.1, hcoord v0.2.2 v1.2.2 v2.2.2] at hr
      exact hr hmu1 hmu2

/-! ### Verification of the half-simplex and extension by symmetry -/

private theorem certTree_valid :
    checkTree certTree (2, 0, 0) (0, 0, 2) (0, 1, 1) 2 = true := by
  decide +kernel

private lemma simplexObj_le_of_le {p0 p1 p2 mu : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : p0 + p1 + p2 = 1)
    (hle : p1 ≤ p2) (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ p1) :
    simplexObj p0 p1 p2 mu ≤ 7215 / 10000 := by
  have h := checkTree_sound certTree (2, 0, 0) (0, 0, 2) (0, 1, 1) 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) certTree_valid
    (w0 := p0) (w1 := p2 - p1) (w2 := 2 * p1) (mu := mu)
    hp0 (by linarith) (by linarith) (by linarith) hmu0
  norm_num at h
  have hres := h (by linarith) (by linarith)
  have hp1_eq : 2 * p1 * (1 / 2 : ℝ) = p1 := by ring
  rw [hp1_eq, show p2 - p1 + p1 = p2 by ring] at hres
  linarith

/-- Global certified 2D+μ simplex upper bound:
    `simplexObj p0 p1 p2 mu ≤ 7215 / 10000` for all `(p0, p1, p2) ∈ Δ₃` and `μ ∈ [0, min(p1, p2)]`. -/
@[capacity_api]
theorem simplexObj_le {p0 p1 p2 mu : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hsum : p0 + p1 + p2 = 1)
    (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ p1) (hmu2 : mu ≤ p2) :
    simplexObj p0 p1 p2 mu ≤ 7215 / 10000 := by
  rcases le_total p1 p2 with hle | hle
  · exact simplexObj_le_of_le hp0 hp1 hsum hle hmu0 hmu1
  · have hsym : simplexObj p0 p1 p2 mu = simplexObj p0 p2 p1 mu := by
      unfold simplexObj; ring
    rw [hsym]
    exact simplexObj_le_of_le hp0 hp2 (by linarith) hle hmu0 hmu2

end InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport
