/-
Copyright 2026 the agentic-information-theory contributors
SPDX-License-Identifier: Apache-2.0

Adapted from gokhanmergen/agentic-information-theory at 9ccdd654b096ee8e245964f1b67731eaf3e7b42b.
Upstream file: lean/InfoTheory/Solutions/DegradedMessageSetsBcThreeReceiversSupport/NEUpperBound.lean.
Imports and declaration metadata adapted for Capacity Atlas.
-/

import CapacityAtlas.Proofs.ThreeReceiverDegradedMessages.SimplexCert

/-!
# Linear upper bound for the Nair–El Gamal region

For the Erasure–Blackwell channel, both versions of Proposition 5 satisfy
`(4/3) R₀ + R₁ ≤ 155325 / 100000` for every finite auxiliary law and its closure.
The erasure identity reduces the two common rate inequalities to entropies under
the input law. Disintegration over the cloud center, data processing, and the
simplex certificate bound the resulting conditional terms.
-/

open scoped BigOperators Classical
open CapacityAtlas CapacityAtlas.FiniteInformation InfoTheory.Problems.DegradedMessageSetsBcThreeReceivers

namespace InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport

noncomputable section

private lemma sum_entropyTerm_smul {α : Type*} [Fintype α]
    (p : FiniteDistribution α) {c : ℝ} (hc : c ≠ 0) :
    ∑ a, η₂ (c * p a) = η₂ c + c * p.entropyBits := by
  have h (a : α) : η₂ (c * p a) = p a * η₂ c + c * η₂ (p a) := by
    by_cases hp : p a = 0
    · simp [hp]
    · dsimp only
      rw [Real.logb_mul hc hp]
      ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    p.sum_probability_eq_one, one_mul, ← FiniteDistribution.entropyBits_eq_sum]

private lemma ebJoint_map_left {k₁ k₂ k₃ : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (P : FiniteDistribution (Fin k₁ × Fin k₂ × Fin k₃ × Fin 3))
    (g : (Fin k₁ × Fin k₂ × Fin k₃ × Fin 3) → α) :
    (auxiliaryJoint W_eb P).map (fun z => g z.1) = P.map g := by
  have h : (auxiliaryJoint W_eb P).map Prod.fst = P := FiniteDistribution.map_fst_joint ..
  change (auxiliaryJoint W_eb P).map (g ∘ Prod.fst) = P.map g
  rw [← FiniteDistribution.map_map, h]

/-- Both Blackwell outputs are functions of the input on the support of the joint law. -/
private lemma ebJoint_map_blackwell {k₁ k₂ k₃ : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (P : FiniteDistribution (Fin k₁ × Fin k₂ × Fin k₃ × Fin 3))
    (g : (Fin k₁ × Fin k₂ × Fin k₃ × Fin 3) → Fin 2 → Fin 2 → α) :
    (auxiliaryJoint W_eb P).map (fun z => g z.1 z.2.2.1 z.2.2.2) =
      P.map (fun t => g t (f2 t.2.2.2) (f3 t.2.2.2)) := by
  rw [← ebJoint_map_left P (fun t => g t (f2 t.2.2.2) (f3 t.2.2.2))]
  apply FiniteDistribution.ext
  intro a
  simp only [FiniteDistribution.map_apply_eq_sum_ite]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h₂' : z.2.2.1 = f2 z.1.2.2.2 <;> by_cases h₃ : z.2.2.2 = f3 z.1.2.2.2
  · rw [h₂', h₃]
  all_goals simp [auxiliaryJoint_apply, W_eb_transition, *]

/-- Exact BEC entropy identity: for any `g(t)`,
    `H(Y₁, g(t)) = h(1/16) + (1/16) H(g(t)) + (15/16) H(g(t), X)`. -/
private lemma ebJoint_entropy_Y1_pair {k₁ k₂ k₃ : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (P : FiniteDistribution (Fin k₁ × Fin k₂ × Fin k₃ × Fin 3))
    (g : (Fin k₁ × Fin k₂ × Fin k₃ × Fin 3) → α) :
    ((auxiliaryJoint W_eb P).map (fun z => (z.2.1, g z.1))).entropyBits =
      h₂ (1 / 16) + (1 / 16 : ℝ) * (P.map g).entropyBits +
        (15 / 16 : ℝ) * (P.map (fun t => (g t, t.2.2.2))).entropyBits := by
  classical
  set Q := (auxiliaryJoint W_eb P).map (fun z => (z.2.1, g z.1))
  have hQ_pmf : ∀ (y1 : Fin 4) (a : α),
      Q (y1, a) = ∑ t : Fin k₁ × Fin k₂ × Fin k₃ × Fin 3,
        if g t = a then P t * becTrans t.2.2.2 y1 else 0 := by
    intro y1 a
    unfold Q; simp only [FiniteDistribution.map_apply_eq_sum_ite, auxiliaryJoint_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fintype.sum_prod_type]
    by_cases hg : g t = a
    · rw [Finset.sum_eq_single y1]
      · simp only [hg, ↓reduceIte]
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (f2 t.2.2.2)]
        · rw [Finset.sum_eq_single (f3 t.2.2.2)]
          · simp [W_eb_transition]
          · intro c _ hne; simp [W_eb_transition, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [W_eb_transition, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y1' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hg, ↓reduceIte]
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hg]
  have hQ_erase : ∀ a : α, Q (3, a) = (1 / 16 : ℝ) * (P.map g) a := by
    intro a
    rw [hQ_pmf 3 a]
    simp only [FiniteDistribution.map_apply_eq_sum_ite]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp [becTrans_apply]; ring
  have hQ_val : ∀ (x : Fin 3) (a : α),
      Q (x.castSucc, a) = (15 / 16 : ℝ) * (P.map (fun t => (g t, t.2.2.2))) (a, x) := by
    intro x a
    rw [hQ_pmf x.castSucc a]
    simp only [FiniteDistribution.map_apply_eq_sum_ite]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hne3 : x.castSucc ≠ (3 : Fin 4) := (Fin.castSucc_lt_last x).ne
    by_cases hg : g t = a
    · by_cases hx : t.2.2.2 = x
      · simp [hg, hx, becTrans_apply, hne3]; ring
      · have hne : x.castSucc ≠ t.2.2.2.castSucc := fun h => hx (Fin.castSucc_injective _ h).symm
        simp [hg, hx, becTrans_apply, hne3, hne]
    · simp [hg]
  rw [FiniteDistribution.entropyBits_eq_sum, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  change (∑ x : Fin 3, ∑ a, η₂ (Q (x.castSucc, a))) + (∑ a, η₂ (Q (3, a))) = _
  simp_rw [hQ_val, hQ_erase]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type (fun ax : α × Fin 3 =>
    η₂ (15 / 16 * (P.map (fun t => (g t, t.2.2.2))) ax)),
    sum_entropyTerm_smul _ (by norm_num), sum_entropyTerm_smul _ (by norm_num)]
  have hb : h₂ (1 / 16) = η₂ (1 / 16) + η₂ (15 / 16) := by
    rw [binEntropy_bits_eq_sum]; norm_num
  dsimp only at hb
  linarith only [hb]

/-- For every auxiliary `g(t)`, `I(X; Y₁ | g(t)) = (15 / 16) * (H(g(t), X) - H(g(t)))` on `W_eb`. -/
private lemma ebJoint_condMutualInfo_X_Y1 {k₁ k₂ k₃ : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (P : FiniteDistribution (Fin k₁ × Fin k₂ × Fin k₃ × Fin 3))
    (g : (Fin k₁ × Fin k₂ × Fin k₃ × Fin 3) → α) :
    conditional (auxiliaryJoint W_eb P) (fun z => z.1.2.2.2) (fun z => z.2.1) (fun z => g z.1) =
      (15 / 16 : ℝ) * ((P.map (fun t => (g t, t.2.2.2))).entropyBits -
        (P.map g).entropyBits) := by
  let j := auxiliaryJoint W_eb P
  let x := fun t : Fin k₁ × Fin k₂ × Fin k₃ × Fin 3 => t.2.2.2
  let gx := fun t => (g t, x t)
  change conditional j (fun z => x z.1) (fun z => z.2.1) (fun z => g z.1) = _
  have hXg : entropy j (fun z => (x z.1, g z.1)) = (P.map gx).entropyBits := by
    rw [entropy_pair_swap, entropy_eq_map, ebJoint_map_left P gx]
  have hg : entropy j (fun z => g z.1) = (P.map g).entropyBits := by
    rw [entropy_eq_map, ebJoint_map_left]
  have hYg := ebJoint_entropy_Y1_pair P g
  have hYgx := ebJoint_entropy_Y1_pair P gx
  have hrepeat : (P.map (fun t => (gx t, x t))).entropyBits = (P.map gx).entropyBits := by
    rw [← entropy_eq_map, ← entropy_eq_map]
    exact entropy_eq_of_mutual P _ _ Prod.fst (fun z => (z, z.2)) rfl rfl
  rw [hrepeat] at hYgx
  have hXYg : entropy j (fun z => (x z.1, z.2.1, g z.1)) =
      entropy j (fun z => (z.2.1, gx z.1)) :=
    entropy_eq_of_mutual j _ _ (fun z => (z.2.1, z.2.2, z.1))
      (fun z => (z.2.2, z.1, z.2.1)) rfl rfl
  unfold conditional
  rw [hXg, hg, hXYg, entropy_eq_map, entropy_eq_map, hYg, hYgx]
  change _ = (15 / 16 : ℝ) * ((P.map gx).entropyBits - (P.map g).entropyBits)
  ring

private lemma entropyBits_sub_fst {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (p : FiniteDistribution (α × β)) :
    p.entropyBits - (p.map Prod.fst).entropyBits =
      ∑ a, p.map Prod.fst a * (p.conditionalRows a).entropyBits := by
  have h := FiniteDistribution.entropyBits_joint (p.map Prod.fst) p.conditionalRows
  rw [p.joint_conditionalRows] at h
  exact sub_eq_iff_eq_add.mpr (h.trans (add_comm ..))

private lemma entropyBits_fin3 (Q : FiniteDistribution (Fin 3)) :
    Q.entropyBits = η₂ (Q 0) + η₂ (Q 1) + η₂ (Q 2) := by
  rw [FiniteDistribution.entropyBits_eq_sum]; rw [Fin.sum_univ_three]

private lemma entropyBits_fin2 (Q : FiniteDistribution (Fin 2)) :
    Q.entropyBits = h₂ (Q 1) := by
  have hsum : Q 0 + Q 1 = 1 := by
    have := Q.sum_probability_eq_one; rw [Fin.sum_univ_two] at this; exact this
  simp only [FiniteDistribution.entropyBits_eq_sum, binEntropy_bits_eq_sum]
  rw [Fin.sum_univ_two, show Q 0 = 1 - Q 1 by linarith, add_comm]

private lemma slice_bound {k₂ k₃ : ℕ} (Q : FiniteDistribution (Fin k₂ × Fin k₃ × Fin 3)) :
    let Q_X := Q.map (fun t => t.2.2)
    let Q_Y2 := Q.map (fun t => f2 t.2.2)
    let Q_Y3 := Q.map (fun t => f3 t.2.2)
    let Q_U2Y2 := Q.map (fun t => (t.1, f2 t.2.2))
    let Q_U3Y3 := Q.map (fun t => (t.2.1, f3 t.2.2))
    let Q_U2U3 := Q.map (fun t => (t.1, t.2.1))
    (15 / 16 : ℝ) * (Q_X.entropyBits - (2 / 3 : ℝ) * Q_Y2.entropyBits -
        (2 / 3 : ℝ) * Q_Y3.entropyBits)
      - (1 / 24 : ℝ) * ((Q_U2Y2.entropyBits - (Q_U2Y2.map Prod.fst).entropyBits) +
        (Q_U3Y3.entropyBits - (Q_U3Y3.map Prod.fst).entropyBits))
      - (17 / 48 : ℝ) * (information Q_U2U3 Prod.fst Prod.snd)
      + (591 / 1000 : ℝ) * (Q_X 1 + Q_X 2) ≤ 7215 / 10000 := by
  classical
  intro Q_X Q_Y2 Q_Y3 Q_U2Y2 Q_U3Y3 Q_U2U3
  set p0 := Q_X 0
  set p1 := Q_X 1
  set p2 := Q_X 2
  have hp0 : 0 ≤ p0 := Q_X.nonnegative 0
  have hp1 : 0 ≤ p1 := Q_X.nonnegative 1
  have hp2 : 0 ≤ p2 := Q_X.nonnegative 2
  have hpsum : p0 + p1 + p2 = 1 := by
    have := Q_X.sum_probability_eq_one; rw [Fin.sum_univ_three] at this; exact this
  -- Identify `Q_Y2 1 = p2` and `Q_Y3 1 = p1`
  have hY2_1 : Q_Y2 1 = p2 := by
    unfold Q_Y2 p2 Q_X; simp only [FiniteDistribution.map_apply_eq_sum_ite]
    refine Finset.sum_congr rfl fun t _ => ?_
    have : f2 t.2.2 = 1 ↔ t.2.2 = 2 := by
      unfold f2; split_ifs with h <;> simp [h]
    simp [this]
  have hY3_1 : Q_Y3 1 = p1 := by
    unfold Q_Y3 p1 Q_X; simp only [FiniteDistribution.map_apply_eq_sum_ite]
    refine Finset.sum_congr rfl fun t _ => ?_
    have : f3 t.2.2 = 1 ↔ t.2.2 = 1 := by
      unfold f3; split_ifs with h <;> simp [h]
    simp [this]
  have hmass₂ : (∑ u₂, Q_U2Y2 (u₂, 1)) = p2 := by
    rw [← FiniteDistribution.map_snd_apply]
    unfold Q_U2Y2
    rw [FiniteDistribution.map_map]
    exact hY2_1
  have hmass₃ : (∑ u₃, Q_U3Y3 (u₃, 1)) = p1 := by
    rw [← FiniteDistribution.map_snd_apply]
    unfold Q_U3Y3
    rw [FiniteDistribution.map_map]
    exact hY3_1
  let y2hat : Fin k₂ → ℝ := fun u₂ => Q_U2Y2.conditionalRows u₂ 1
  let y3hat : Fin k₃ → ℝ := fun u₃ => Q_U3Y3.conditionalRows u₃ 1
  have hy2_bounds (u₂ : Fin k₂) : 0 ≤ y2hat u₂ ∧ y2hat u₂ ≤ 1 :=
    ⟨(Q_U2Y2.conditionalRows u₂).nonnegative 1, (Q_U2Y2.conditionalRows u₂).probability_le_one 1⟩
  have hy3_bounds (u₃ : Fin k₃) : 0 ≤ y3hat u₃ ∧ y3hat u₃ ≤ 1 :=
    ⟨(Q_U3Y3.conditionalRows u₃).nonnegative 1, (Q_U3Y3.conditionalRows u₃).probability_le_one 1⟩
  -- Marginals match `(Q_U2U3.map Prod.fst)` and `(Q_U2U3.map Prod.snd)`
  have hfst_U2 : (Q_U2Y2.map Prod.fst) = (Q_U2U3.map Prod.fst) := by
    unfold Q_U2Y2 Q_U2U3
    simp only [FiniteDistribution.map_map]; rfl
  have hfst_U3 : (Q_U3Y3.map Prod.fst) = (Q_U2U3.map Prod.snd) := by
    unfold Q_U3Y3 Q_U2U3
    simp only [FiniteDistribution.map_map]; rfl
  have hU2U3_pmf : ∀ u2 u3, Q_U2U3 (u2, u3) = ∑ x : Fin 3, Q (u2, u3, x) := by
    intro u2 u3
    unfold Q_U2U3; simp only [FiniteDistribution.map_apply_eq_sum_ite]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single u2]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single u3]
      · simp
      · intro u3' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u2' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hU2Y2_1 : ∀ u2, Q_U2Y2 (u2, 1) = ∑ u3 : Fin k₃, Q (u2, u3, 2) := by
    intro u2
    unfold Q_U2Y2; simp only [FiniteDistribution.map_apply_eq_sum_ite]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single u2]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u3 _ => ?_
      rw [Fin.sum_univ_three]; simp [f2]
    · intro u2' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hU3Y3_1 : ∀ u3, Q_U3Y3 (u3, 1) = ∑ u2 : Fin k₂, Q (u2, u3, 1) := by
    intro u3
    unfold Q_U3Y3; simp only [FiniteDistribution.map_apply_eq_sum_ite]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u2 _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single u3]
    · rw [Fin.sum_univ_three]; simp [f3]
    · intro u3' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hU2Y2_mul (u₂ : Fin k₂) : Q_U2Y2.map Prod.fst u₂ * y2hat u₂ = Q_U2Y2 (u₂, 1) :=
    Q_U2Y2.marginal_mul_conditionalRows u₂ 1
  have hU3Y3_mul (u₃ : Fin k₃) : Q_U3Y3.map Prod.fst u₃ * y3hat u₃ = Q_U3Y3 (u₃, 1) :=
    Q_U3Y3.marginal_mul_conditionalRows u₃ 1
  -- Define `mu = E[ŷ₂ ŷ₃]`
  set mu : ℝ := ∑ u2 : Fin k₂, ∑ u3 : Fin k₃, Q_U2U3 (u2, u3) * y2hat u2 * y3hat u3
  have hmu0 : 0 ≤ mu := Finset.sum_nonneg fun u2 _ => Finset.sum_nonneg fun u3 _ =>
    mul_nonneg (mul_nonneg (Q_U2U3.nonnegative _) (hy2_bounds u2).1) (hy3_bounds u3).1
  have hmu_le_p2 : mu ≤ p2 := by
    calc mu
      _ ≤ ∑ u2 : Fin k₂, ∑ u3 : Fin k₃, Q_U2U3 (u2, u3) * y2hat u2 := by
          refine Finset.sum_le_sum fun u2 _ => Finset.sum_le_sum fun u3 _ => ?_
          exact mul_le_of_le_one_right
            (mul_nonneg (Q_U2U3.nonnegative _) (hy2_bounds u2).1) (hy3_bounds u3).2
      _ = ∑ u2 : Fin k₂, (Q_U2U3.map Prod.fst) u2 * y2hat u2 := by
          refine Finset.sum_congr rfl fun u2 _ => ?_
          rw [← Finset.sum_mul, FiniteDistribution.map_fst_apply]
      _ = ∑ u2 : Fin k₂, Q_U2Y2 (u2, 1) := by
          refine Finset.sum_congr rfl fun u2 _ => ?_
          rw [← hfst_U2, hU2Y2_mul]
      _ = p2 := hmass₂
  have hmu_le_p1 : mu ≤ p1 := by
    calc mu
      _ ≤ ∑ u2 : Fin k₂, ∑ u3 : Fin k₃, Q_U2U3 (u2, u3) * y3hat u3 := by
          refine Finset.sum_le_sum fun u2 _ => Finset.sum_le_sum fun u3 _ => ?_
          have hnn : 0 ≤ Q_U2U3 (u2, u3) * y3hat u3 :=
            mul_nonneg (Q_U2U3.nonnegative _) (hy3_bounds u3).1
          calc Q_U2U3 (u2, u3) * y2hat u2 * y3hat u3
            _ = (Q_U2U3 (u2, u3) * y3hat u3) * y2hat u2 := by ring
            _ ≤ Q_U2U3 (u2, u3) * y3hat u3 := mul_le_of_le_one_right hnn (hy2_bounds u2).2
      _ = ∑ u3 : Fin k₃, (Q_U2U3.map Prod.snd) u3 * y3hat u3 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u3 _ => ?_
          rw [← Finset.sum_mul, FiniteDistribution.map_snd_apply]
      _ = ∑ u3 : Fin k₃, Q_U3Y3 (u3, 1) := by
          refine Finset.sum_congr rfl fun u3 _ => ?_
          rw [← hfst_U3, hU3Y3_mul]
      _ = p1 := hmass₃
  -- Step A: Pointwise 3-case Blackwell inequality + `4 q (1 - q) ≤ h(q)`:
  -- `4 * mu ≤ H(Y₂ | U₂) + H(Y₃ | U₃)`.
  have hblackwell : 4 * mu ≤
      (Q_U2Y2.entropyBits - (Q_U2Y2.map Prod.fst).entropyBits) +
      (Q_U3Y3.entropyBits - (Q_U3Y3.map Prod.fst).entropyBits) := by
    have hmu_split : mu ≤
        (∑ u2 : Fin k₂, (Q_U2Y2.map Prod.fst) u2 * y2hat u2 * (1 - y2hat u2)) +
        (∑ u3 : Fin k₃, (Q_U3Y3.map Prod.fst) u3 * y3hat u3 * (1 - y3hat u3)) := by
      have hpt : ∀ (u2 : Fin k₂) (u3 : Fin k₃) (x : Fin 3),
          Q (u2, u3, x) * y2hat u2 * y3hat u3 ≤
            Q (u2, u3, x) * y2hat u2 * (if x = 2 then 0 else 1) +
            Q (u2, u3, x) * y3hat u3 * (if x = 1 then 0 else 1) := by
        intro u2 u3 x
        obtain ⟨h20, h21⟩ := hy2_bounds u2
        obtain ⟨h30, h31⟩ := hy3_bounds u3
        fin_cases x
        · simp
          exact (mul_le_of_le_one_right
            (mul_nonneg (Q.probability_nonnegative (u2, u3, 0)) h20) h31).trans
              (le_add_of_nonneg_right (mul_nonneg (Q.probability_nonnegative _) h30))
        · simp
          exact mul_le_of_le_one_right (mul_nonneg (Q.probability_nonnegative _) h20) h31
        · simp
          rw [mul_right_comm]
          exact mul_le_of_le_one_right (mul_nonneg (Q.probability_nonnegative _) h30) h21
      have hsum_le :
          ∑ u2 : Fin k₂, ∑ u3 : Fin k₃, ∑ x : Fin 3, Q (u2, u3, x) * y2hat u2 * y3hat u3 ≤
          (∑ u2 : Fin k₂, ∑ u3 : Fin k₃, ∑ x : Fin 3,
              Q (u2, u3, x) * y2hat u2 * (if x = 2 then 0 else 1)) +
          (∑ u2 : Fin k₂, ∑ u3 : Fin k₃, ∑ x : Fin 3,
              Q (u2, u3, x) * y3hat u3 * (if x = 1 then 0 else 1)) := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun u2 _ => Finset.sum_le_sum fun u3 _ =>
          Finset.sum_le_sum fun x _ => hpt u2 u3 x
      have hlhs : ∑ u2 : Fin k₂, ∑ u3 : Fin k₃, ∑ x : Fin 3,
          Q (u2, u3, x) * y2hat u2 * y3hat u3 = mu := by
        refine Finset.sum_congr rfl fun u2 _ => Finset.sum_congr rfl fun u3 _ => ?_
        simp_rw [← Finset.sum_mul, hU2U3_pmf]
      have hrhs1 : ∑ u2 : Fin k₂, ∑ u3 : Fin k₃, ∑ x : Fin 3,
          Q (u2, u3, x) * y2hat u2 * (if x = 2 then 0 else 1) =
          ∑ u2 : Fin k₂, (Q_U2Y2.map Prod.fst) u2 * y2hat u2 * (1 - y2hat u2) := by
        refine Finset.sum_congr rfl fun u2 _ => ?_
        have hinner : ∑ u3 : Fin k₃, ∑ x : Fin 3,
            Q (u2, u3, x) * y2hat u2 * (if x = 2 then 0 else 1) =
            ((Q_U2U3.map Prod.fst) u2 - Q_U2Y2 (u2, 1)) * y2hat u2 := by
          have hsub : ∀ u3 : Fin k₃, ∑ x : Fin 3,
              Q (u2, u3, x) * y2hat u2 * (if x = 2 then 0 else 1) =
              (Q_U2U3 (u2, u3) - Q (u2, u3, 2)) * y2hat u2 := fun u3 => by
            rw [hU2U3_pmf, Fin.sum_univ_three, Fin.sum_univ_three]; simp; ring
          simp_rw [hsub, ← Finset.sum_mul, Finset.sum_sub_distrib, hU2Y2_1, FiniteDistribution.map_fst_apply]
        rw [hinner, ← hfst_U2]
        have hm := hU2Y2_mul u2
        rw [← hm]; ring
      have hrhs2 : ∑ u2 : Fin k₂, ∑ u3 : Fin k₃, ∑ x : Fin 3,
          Q (u2, u3, x) * y3hat u3 * (if x = 1 then 0 else 1) =
          ∑ u3 : Fin k₃, (Q_U3Y3.map Prod.fst) u3 * y3hat u3 * (1 - y3hat u3) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u3 _ => ?_
        have hinner : ∑ u2 : Fin k₂, ∑ x : Fin 3,
            Q (u2, u3, x) * y3hat u3 * (if x = 1 then 0 else 1) =
            ((Q_U2U3.map Prod.snd) u3 - Q_U3Y3 (u3, 1)) * y3hat u3 := by
          have hsub : ∀ u2 : Fin k₂, ∑ x : Fin 3,
              Q (u2, u3, x) * y3hat u3 * (if x = 1 then 0 else 1) =
              (Q_U2U3 (u2, u3) - Q (u2, u3, 1)) * y3hat u3 := fun u2 => by
            rw [hU2U3_pmf, Fin.sum_univ_three, Fin.sum_univ_three]; simp; ring
          simp_rw [hsub, ← Finset.sum_mul, Finset.sum_sub_distrib, hU3Y3_1, FiniteDistribution.map_snd_apply]
        rw [hinner, ← hfst_U3]
        have hm := hU3Y3_mul u3
        rw [← hm]; ring
      linarith
    have hbinary {A : Type} [Fintype A] [DecidableEq A]
        (p : FiniteDistribution (A × Fin 2)) :
        4 * (∑ u, p.map Prod.fst u * p.conditionalRows u 1 * (1 - p.conditionalRows u 1)) ≤
          p.entropyBits - (p.map Prod.fst).entropyBits := by
      rw [entropyBits_sub_fst p, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [entropyBits_fin2]
      have hb := four_mul_mul_one_sub_le_binaryEntropy (q := (p.conditionalRows u) 1)
        ((p.conditionalRows u).nonnegative 1) ((p.conditionalRows u).probability_le_one 1)
      linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ p.map Prod.fst u from
        (p.map Prod.fst).nonnegative u)]
    have hH2 := hbinary Q_U2Y2
    have hH3 := hbinary Q_U3Y3
    linarith
  let row₂ := fun u => FiniteDistribution.bernoulli (y2hat u)
    (hy2_bounds u).1 (hy2_bounds u).2
  let row₃ := fun u => FiniteDistribution.bernoulli (y3hat u)
    (hy3_bounds u).1 (hy3_bounds u).2
  let WZ : FiniteChannel (Fin k₂ × Fin k₃) (Bool × Bool) :=
    FiniteChannel.ofRows (fun u => independent (row₂ u.1) (row₃ u.2))
  set PZ := WZ.outputDistribution Q_U2U3
  have hPZ_tt : PZ (true, true) = mu := by
    simp only [PZ, FiniteChannel.outputDistribution_apply, WZ, FiniteChannel.ofRows,
      independent_apply, row₂, row₃, FiniteDistribution.bernoulli_true]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hm₁ (z₂ : Bool) :
      PZ.map Prod.fst z₂ = ∑ u₂, Q_U2U3.map Prod.fst u₂ * row₂ u₂ z₂ := by
    rw [FiniteDistribution.map_fst_apply]
    simp only [PZ, FiniteChannel.outputDistribution_apply, WZ, FiniteChannel.ofRows,
      independent_apply, FiniteDistribution.map_fst_apply]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.mul_sum, FiniteDistribution.sum_probability_eq_one, mul_one]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_mul]
  have hm₂ (z₃ : Bool) :
      PZ.map Prod.snd z₃ = ∑ u₃, Q_U2U3.map Prod.snd u₃ * row₃ u₃ z₃ := by
    rw [FiniteDistribution.map_snd_apply]
    simp only [PZ, FiniteChannel.outputDistribution_apply, WZ, FiniteChannel.ofRows,
      independent_apply, FiniteDistribution.map_snd_apply]
    rw [Finset.sum_comm]
    have hsum (u : Fin k₂ × Fin k₃) :
        (∑ z₂, Q_U2U3 u * (row₂ u.1 z₂ * row₃ u.2 z₃)) = Q_U2U3 u * row₃ u.2 z₃ := by
      calc
        _ = (∑ z₂, row₂ u.1 z₂) * (Q_U2U3 u * row₃ u.2 z₃) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [FiniteDistribution.sum_probability_eq_one, one_mul]
    simp_rw [hsum]
    rw [Fintype.sum_prod_type_right]
    simp only [Finset.sum_mul]
  have hPZ_fst_t : PZ.map Prod.fst true = p2 := by
    rw [hm₁]
    simp only [row₂, FiniteDistribution.bernoulli_true]
    simp_rw [← hfst_U2, hU2Y2_mul]
    exact hmass₂
  have hPZ_snd_t : PZ.map Prod.snd true = p1 := by
    rw [hm₂]
    simp only [row₃, FiniteDistribution.bernoulli_true]
    simp_rw [← hfst_U3, hU3Y3_mul]
    exact hmass₃
  let productInput := independent (Q_U2U3.map Prod.fst) (Q_U2U3.map Prod.snd)
  have hPZ_prod : WZ.outputDistribution productInput =
      independent (PZ.map Prod.fst) (PZ.map Prod.snd) := by
    apply FiniteDistribution.ext
    rintro ⟨z₂, z₃⟩
    simp only [FiniteChannel.outputDistribution_apply, productInput, WZ, FiniteChannel.ofRows,
      independent_apply, hm₁, hm₂, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  letI : MeasurableSpace (Fin k₂ × Fin k₃) := ⊤
  letI : MeasurableSpace (Bool × Bool) := ⊤
  have hac := support_joint_le_independent Q_U2U3
  have hkl := FiniteDistribution.klDiv_outputDistribution_le WZ Q_U2U3 productInput
  have hfin := InformationTheory.klDiv_ne_top_iff.mpr
    ⟨(FiniteDistribution.toPMF_toMeasure_ac_iff _ _).2 hac, MeasureTheory.Integrable.of_finite⟩
  rw [hPZ_prod] at hkl
  have hdpi : information PZ Prod.fst Prod.snd ≤ information Q_U2U3 Prod.fst Prod.snd := by
    rw [information_prod_eq_klDiv, information_prod_eq_klDiv]
    exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin hkl)
      (Real.log_nonneg one_le_two)
  have hPZ_tf : PZ (true, false) = p2 - mu := by
    have := hPZ_fst_t; rw [FiniteDistribution.map_fst_apply, Fintype.sum_bool] at this
    linarith [hPZ_tt]
  have hPZ_ft : PZ (false, true) = p1 - mu := by
    have := hPZ_snd_t; rw [FiniteDistribution.map_snd_apply, Fintype.sum_bool] at this
    linarith [hPZ_tt]
  have hPZ_ff : PZ (false, false) = p0 + mu := by
    have hsumZ := PZ.sum_probability_eq_one
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] at hsumZ
    linarith [hPZ_tt, hPZ_tf, hPZ_ft, hpsum]
  have hMI_PZ : (information PZ Prod.fst Prod.snd) =
      h₂ p2 + h₂ p1 -
        (η₂ (p0 + mu) + η₂ (p1 - mu) + η₂ (p2 - mu) + η₂ mu) := by
    rw [information_prod]
    have hj : PZ.entropyBits =
        η₂ (p0 + mu) + η₂ (p1 - mu) + η₂ (p2 - mu) + η₂ mu := by
      rw [FiniteDistribution.entropyBits_eq_sum]
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
        hPZ_tt, hPZ_tf, hPZ_ft, hPZ_ff]
      ring
    rw [hj, FiniteDistribution.entropyBits, FiniteDistribution.entropy_bool,
      FiniteDistribution.entropyBits, FiniteDistribution.entropy_bool, hPZ_fst_t, hPZ_snd_t]
  have hHX : Q_X.entropyBits = η₂ p0 + η₂ p1 + η₂ p2 := entropyBits_fin3 Q_X
  have hHY2 : Q_Y2.entropyBits = h₂ p2 := by
    rw [entropyBits_fin2, hY2_1]
  have hHY3 : Q_Y3.entropyBits = h₂ p1 := by
    rw [entropyBits_fin2, hY3_1]
  have hcert := simplexObj_le hp0 hp1 hp2 hpsum hmu0 hmu_le_p1 hmu_le_p2
  unfold simplexObj at hcert
  rw [hHX, hHY2, hHY3]
  rw [hMI_PZ] at hdpi
  linarith

private lemma entropy_loss_le_of_conditioning {Ω U V X Y : Type*}
    [Fintype Ω] [Fintype U] [Fintype V] [Fintype X] [Fintype Y]
    (p : FiniteDistribution Ω) (u : Ω → U) (v : Ω → V) (x : Ω → X) (f : X → Y) :
    entropy p (fun t => ((u t, v t), x t)) - entropy p (fun t => ((u t, v t), f (x t))) ≤
      entropy p (fun t => (u t, x t)) - entropy p (fun t => (u t, f (x t))) := by
  have h := conditional_nonneg p x v (fun t => (u t, f (x t)))
  unfold conditional at h
  rw [show entropy p (fun t => (x t, u t, f (x t))) = entropy p (fun t => (u t, x t)) from
    entropy_eq_of_mutual p _ _ (fun z => (z.2.1, z.1)) (fun z => (z.2, z.1, f z.2)) rfl rfl,
    show entropy p (fun t => (v t, u t, f (x t))) = entropy p (fun t => ((u t, v t), f (x t))) from
    entropy_eq_of_mutual p _ _ (fun z => ((z.2.1, z.1), z.2.2)) (fun z => (z.1.2, z.1.1, z.2)) rfl rfl,
    show entropy p (fun t => (x t, v t, u t, f (x t))) = entropy p (fun t => ((u t, v t), x t)) from
    entropy_eq_of_mutual p _ _ (fun z => ((z.2.2.1, z.2.1), z.1))
      (fun z => (z.2, z.1.2, z.1.1, f z.2)) rfl rfl] at h
  linarith only [h]

/-- Both forms of the closed Proposition 5 region obey the same linear bound on `W_eb`. -/
@[capacity_api]
theorem nairElGamalRegion_linear_ub (published : Bool) :
    ∀ r ∈ nairElGamalRegion published W_eb, (4 / 3 : ℝ) * r.1 + r.2 ≤ 155325 / 100000 := by
  have hclosed : IsClosed { r : ℝ × ℝ | (4 / 3 : ℝ) * r.1 + r.2 ≤ 155325 / 100000 } :=
    isClosed_le ((continuous_const.mul continuous_fst).add continuous_snd) continuous_const
  refine closure_minimal ?_ hclosed
  rintro r ⟨_, _, k₁, k₂, k₃, P, _, _, _, _, _, _, hineq9, hineq10, _⟩
  change (4 / 3 : ℝ) * r.1 + r.2 ≤ 155325 / 100000
  classical
  have hy₂ := congrArg (fun q => information q Prod.fst Prod.snd)
    (ebJoint_map_blackwell P (fun t y₂ _ => ((t.1, t.2.1), y₂)))
  have hy₃ := congrArg (fun q => information q Prod.fst Prod.snd)
    (ebJoint_map_blackwell P (fun t _ y₃ => ((t.1, t.2.2.1), y₃)))
  simp only [information_map, Function.comp_def] at hy₂ hy₃
  rw [hy₂, hy₃, ebJoint_condMutualInfo_X_Y1 P (fun t => (t.1, t.2.1, t.2.2.1))] at hineq9
  rw [hy₂, hy₃, ebJoint_condMutualInfo_X_Y1 P (fun t => (t.1, t.2.1)),
      ebJoint_condMutualInfo_X_Y1 P (fun t => (t.1, t.2.2.1))] at hineq10
  set HU1 := (P.map (fun t => t.1)).entropyBits
  set HV2 := (P.map (fun t => (t.1, t.2.1))).entropyBits
  set HV3 := (P.map (fun t => (t.1, t.2.2.1))).entropyBits
  set HV23 := (P.map (fun t => (t.1, t.2.1, t.2.2.1))).entropyBits
  set HY2 := (P.map (fun t => f2 t.2.2.2)).entropyBits
  set HY3 := (P.map (fun t => f3 t.2.2.2)).entropyBits
  set HU1X := (P.map (fun t => (t.1, t.2.2.2))).entropyBits
  set HU1Y2 := (P.map (fun t => (t.1, f2 t.2.2.2))).entropyBits
  set HU1Y3 := (P.map (fun t => (t.1, f3 t.2.2.2))).entropyBits
  set HV2X := (P.map (fun t => ((t.1, t.2.1), t.2.2.2))).entropyBits
  set HV3X := (P.map (fun t => ((t.1, t.2.2.1), t.2.2.2))).entropyBits
  set HV23X := (P.map (fun t => ((t.1, t.2.1, t.2.2.1), t.2.2.2))).entropyBits
  set HV2Y2 := (P.map (fun t => ((t.1, t.2.1), f2 t.2.2.2))).entropyBits
  set HV3Y3 := (P.map (fun t => ((t.1, t.2.2.1), f3 t.2.2.2))).entropyBits
  have hI2 : information P (fun t => (t.1, t.2.1)) (fun t => f2 t.2.2.2) =
      HV2 + HY2 - HV2Y2 := by simp only [information, entropy_eq_map]; rfl
  have hI3 : information P (fun t => (t.1, t.2.2.1)) (fun t => f3 t.2.2.2) =
      HV3 + HY3 - HV3Y3 := by simp only [information, entropy_eq_map]; rfl
  have hI23 : conditional P (fun t => (t.1, t.2.1)) (fun t => (t.1, t.2.2.1)) Prod.fst =
      HV2 + HV3 - HV23 - HU1 := by
    have ha : (P.map (fun t => ((t.1, t.2.1), t.1))).entropyBits = HV2 := by
      unfold HV2
      rw [← entropy_eq_map, ← entropy_eq_map]
      exact entropy_eq_of_mutual P _ _ Prod.fst (fun z => (z, z.1)) rfl rfl
    have hb : (P.map (fun t => ((t.1, t.2.2.1), t.1))).entropyBits = HV3 := by
      unfold HV3
      rw [← entropy_eq_map, ← entropy_eq_map]
      exact entropy_eq_of_mutual P _ _ Prod.fst (fun z => (z, z.1)) rfl rfl
    have hc : (P.map (fun t => ((t.1, t.2.1), (t.1, t.2.2.1), t.1))).entropyBits = HV23 := by
      unfold HV23
      rw [← entropy_eq_map, ← entropy_eq_map]
      exact entropy_eq_of_mutual P _ _ (fun z => (z.2.2, z.1.2, z.2.1.2))
        (fun z => ((z.1, z.2.1), (z.1, z.2.2), z.1)) rfl rfl
    simp only [conditional, entropy_eq_map]
    change (P.map (fun t => ((t.1, t.2.1), t.1))).entropyBits +
        (P.map (fun t => ((t.1, t.2.2.1), t.1))).entropyBits -
        HU1 - (P.map (fun t => ((t.1, t.2.1), (t.1, t.2.2.1), t.1))).entropyBits = _
    rw [ha, hb, hc]
    ring
  have hssa1 : HV23X ≤ HV2X + HV3X - HU1X := by
    have h := conditional_nonneg P (fun t => t.2.1) (fun t => t.2.2.1)
      (fun t => (t.1, t.2.2.2))
    unfold conditional at h
    have h₂x : entropy P (fun t => (t.2.1, t.1, t.2.2.2)) = HV2X := by
      unfold HV2X
      rw [← entropy_eq_map]
      exact entropy_eq_of_mutual P _ _ (fun z => ((z.2.1, z.1), z.2.2))
        (fun z => (z.1.2, z.1.1, z.2)) rfl rfl
    have h₃x : entropy P (fun t => (t.2.2.1, t.1, t.2.2.2)) = HV3X := by
      unfold HV3X
      rw [← entropy_eq_map]
      exact entropy_eq_of_mutual P _ _ (fun z => ((z.2.1, z.1), z.2.2))
        (fun z => (z.1.2, z.1.1, z.2)) rfl rfl
    have h₂₃x : entropy P (fun t => (t.2.1, t.2.2.1, t.1, t.2.2.2)) = HV23X := by
      unfold HV23X
      rw [← entropy_eq_map]
      exact entropy_eq_of_mutual P _ _ (fun z => ((z.2.2.1, z.1, z.2.1), z.2.2.2))
        (fun z => (z.1.2.1, z.1.2.2, z.1.1, z.2)) rfl rfl
    rw [h₂x, h₃x, h₂₃x] at h
    rw [entropy_eq_map] at h
    change 0 ≤ HV2X + HV3X - HU1X - HV23X at h
    linarith only [h]
  have hssa2 : HV2X - HV2Y2 ≤ HU1X - HU1Y2 := by
    simpa only [HV2X, HV2Y2, HU1X, HU1Y2, entropy_eq_map] using
      entropy_loss_le_of_conditioning P Prod.fst (fun t => t.2.1) (fun t => t.2.2.2) f2
  have hssa3 : HV3X - HV3Y3 ≤ HU1X - HU1Y3 := by
    simpa only [HV3X, HV3Y3, HU1X, HU1Y3, entropy_eq_map] using
      entropy_loss_le_of_conditioning P Prod.fst (fun t => t.2.2.1) (fun t => t.2.2.2) f3
  rw [hI2, hI3, hI23] at hineq9 hineq10
  have hcomb : (4 / 3 : ℝ) * r.1 + r.2 ≤
      (2 / 3 : ℝ) * (HY2 + HY3)
      + (15 / 16 : ℝ) * ((HU1X - HU1) - (2 / 3 : ℝ) * (HU1Y2 - HU1) - (2 / 3 : ℝ) * (HU1Y3 - HU1))
      - (1 / 24 : ℝ) * ((HV2Y2 - HV2) + (HV3Y3 - HV3))
      - (17 / 48 : ℝ) * (HV2 + HV3 - HV23 - HU1) := by
    linarith [hineq9, hineq10, hssa1, hssa2, hssa3]
  let conditionalTerm := ∑ u1 : Fin k₁,
    let Q := P.conditionalRows u1
    (P.map Prod.fst) u1 * (
      (15 / 16 : ℝ) * ((Q.map (fun t => t.2.2)).entropyBits -
          (2 / 3 : ℝ) * (Q.map (fun t => f2 t.2.2)).entropyBits -
          (2 / 3 : ℝ) * (Q.map (fun t => f3 t.2.2)).entropyBits)
      - (1 / 24 : ℝ) * (
          ((Q.map (fun t => (t.1, f2 t.2.2))).entropyBits -
            ((Q.map (fun t => (t.1, f2 t.2.2))).map Prod.fst).entropyBits) +
          ((Q.map (fun t => (t.2.1, f3 t.2.2))).entropyBits -
            ((Q.map (fun t => (t.2.1, f3 t.2.2))).map Prod.fst).entropyBits))
      - (17 / 48 : ℝ) * (information (Q.map (fun t => (t.1, t.2.1))) Prod.fst Prod.snd))
  have hdecomp :
      (15 / 16 : ℝ) * ((HU1X - HU1) - (2 / 3 : ℝ) * (HU1Y2 - HU1) - (2 / 3 : ℝ) * (HU1Y3 - HU1))
      - (1 / 24 : ℝ) * ((HV2Y2 - HV2) + (HV3Y3 - HV3))
      - (17 / 48 : ℝ) * (HV2 + HV3 - HV23 - HU1) = conditionalTerm := by
    unfold conditionalTerm
    have hsplit {α : Type} [Fintype α] [DecidableEq α]
        (g : (Fin k₂ × Fin k₃ × Fin 3) → α) :
        (P.map (fun t => (t.1, g t.2))).entropyBits - HU1 =
          ∑ u, P.map Prod.fst u * ((P.conditionalRows u).map g).entropyBits := by
      have h := FiniteDistribution.map_joint_snd (P.map Prod.fst) P.conditionalRows g
      rw [P.joint_conditionalRows] at h
      rw [h, FiniteDistribution.entropyBits_joint, add_sub_cancel_left]
    have sX := hsplit (fun t => t.2.2)
    have sY2 := hsplit (fun t => f2 t.2.2)
    have sY3 := hsplit (fun t => f3 t.2.2)
    have sU2 := hsplit (fun t => t.1)
    have sU3 := hsplit (fun t => t.2.1)
    have sU23 := hsplit (fun t => (t.1, t.2.1))
    have sU2Y2 := hsplit (fun t => (t.1, f2 t.2.2))
    have sU3Y3 := hsplit (fun t => (t.2.1, f3 t.2.2))
    -- Identify `HV23`, `HV2Y2`, `HV3Y3` up to `Prod.assoc` bijections
    have hV23_eq : HV23 = (P.map (fun t => (t.1, (t.2.1, t.2.2.1)))).entropyBits := rfl
    have hV2Y2_eq : HV2Y2 = (P.map (fun t => (t.1, (t.2.1, f2 t.2.2.2)))).entropyBits := by
      unfold HV2Y2
      rw [← entropy_eq_map, ← entropy_eq_map]
      exact entropy_pair_assoc P _ _ _
    have hV3Y3_eq : HV3Y3 = (P.map (fun t => (t.1, (t.2.2.1, f3 t.2.2.2)))).entropyBits := by
      unfold HV3Y3
      rw [← entropy_eq_map, ← entropy_eq_map]
      exact entropy_pair_assoc P _ _ _
    have h1 : HV2Y2 - HV2 = ((P.map (fun t => (t.1, (t.2.1, f2 t.2.2.2)))).entropyBits - HU1) -
        ((P.map (fun t => (t.1, t.2.1))).entropyBits - HU1) := by rw [hV2Y2_eq]; ring
    have h2 : HV3Y3 - HV3 = ((P.map (fun t => (t.1, (t.2.2.1, f3 t.2.2.2)))).entropyBits - HU1) -
        ((P.map (fun t => (t.1, t.2.2.1))).entropyBits - HU1) := by rw [hV3Y3_eq]; ring
    have h3 : HV2 + HV3 - HV23 - HU1 =
        ((P.map (fun t => (t.1, t.2.1))).entropyBits - HU1) +
        ((P.map (fun t => (t.1, t.2.2.1))).entropyBits - HU1) -
        ((P.map (fun t => (t.1, (t.2.1, t.2.2.1)))).entropyBits - HU1) := by rw [hV23_eq]; ring
    rw [h1, h2, h3]
    dsimp only [HU1X, HU1Y2, HU1Y3]
    rw [sX, sY2, sY3, sU2, sU3, sU23, sU2Y2, sU3Y3]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u1 _ => ?_
    set Q := P.conditionalRows u1
    have hf2 : ((Q.map (fun t => (t.1, f2 t.2.2))).map Prod.fst) = Q.map (fun t => t.1) := by
      rw [FiniteDistribution.map_map]; rfl
    have hf3 : ((Q.map (fun t => (t.2.1, f3 t.2.2))).map Prod.fst) = Q.map (fun t => t.2.1) := by
      rw [FiniteDistribution.map_map]; rfl
    have hmi : (information (Q.map (fun t => (t.1, t.2.1))) Prod.fst Prod.snd) =
        (Q.map (fun t => t.1)).entropyBits + (Q.map (fun t => t.2.1)).entropyBits -
          (Q.map (fun t => (t.1, t.2.1))).entropyBits := by
      rw [information_prod]
      simp only [FiniteDistribution.map_map]; rfl
    rw [hf2, hf3, hmi]; ring
  -- Average the dual-slope correction over the cloud center.
  set P_X := P.map (fun t => t.2.2.2)
  have hY2_h : HY2 = h₂ (P_X 2) := by
    unfold HY2
    rw [entropyBits_fin2]
    congr 1
    unfold P_X; simp only [FiniteDistribution.map_apply_eq_sum_ite]
    refine Finset.sum_congr rfl fun t _ => ?_
    have : f2 t.2.2.2 = 1 ↔ t.2.2.2 = 2 := by unfold f2; split_ifs with h <;> simp [h]
    simp [this]
  have hY3_h : HY3 = h₂ (P_X 1) := by
    unfold HY3
    rw [entropyBits_fin2]
    congr 1
    unfold P_X; simp only [FiniteDistribution.map_apply_eq_sum_ite]
    refine Finset.sum_congr rfl fun t _ => ?_
    have : f3 t.2.2.2 = 1 ↔ t.2.2.2 = 1 := by unfold f3; split_ifs with h <;> simp [h]
    simp [this]
  have hpbar_sum : P_X 1 + P_X 2 ≤ 1 := by
    have hs := P_X.sum_probability_eq_one; rw [Fin.sum_univ_three] at hs
    linarith [P_X.probability_nonnegative 0]
  have hT2 := T2_bound (P_X.nonnegative 1) (P_X.nonnegative 2) hpbar_sum
  have hPX_cond (x : Fin 3) :
      P_X x = ∑ u, P.map Prod.fst u * ((P.conditionalRows u).map (fun t => t.2.2)) x := by
    rw [show P_X x = ∑ t, if t.2.2.2 = x then P t else 0
      from FiniteDistribution.map_apply_eq_sum_ite P _ x, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [FiniteDistribution.map_apply_eq_sum_ite (P.conditionalRows u) _ x, Finset.mul_sum]
    simp_rw [mul_ite, P.marginal_mul_conditionalRows, mul_zero]
  have hT1 : conditionalTerm + (591 / 1000 : ℝ) * (P_X 1 + P_X 2) ≤ 7215 / 10000 := by
    unfold conditionalTerm
    rw [hPX_cond 1, hPX_cond 2, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    calc _
      _ ≤ ∑ u1 : Fin k₁, (P.map Prod.fst) u1 * (7215 / 10000 : ℝ) := by
          refine Finset.sum_le_sum fun u1 _ => ?_
          dsimp only
          linarith only [mul_le_mul_of_nonneg_left (slice_bound (P.conditionalRows u1))
            (show 0 ≤ (P.map Prod.fst) u1 from (P.map Prod.fst).nonnegative u1)]
      _ = 7215 / 10000 := by rw [← Finset.sum_mul, (P.map Prod.fst).sum_probability_eq_one, one_mul]
  rw [hY2_h, hY3_h] at hcomb
  change (2 / 3 : ℝ) * (h₂ (P_X 1) + h₂ (P_X 2)) -
    (591 / 1000 : ℝ) * (P_X 1 + P_X 2) ≤ 83175 / 100000 at hT2
  linarith only [hcomb, hdecomp, hT1, hT2]

end

end InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport
