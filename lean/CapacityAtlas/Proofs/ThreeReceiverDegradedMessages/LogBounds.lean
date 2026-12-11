/-
Copyright 2026 the agentic-information-theory contributors
SPDX-License-Identifier: Apache-2.0

Adapted from gokhanmergen/agentic-information-theory at 9ccdd654b096ee8e245964f1b67731eaf3e7b42b.
Upstream file: lean/InfoTheory/Solutions/DegradedMessageSetsBcThreeReceiversSupport/LogBounds.lean.
Imports and declaration metadata adapted for Capacity Atlas.
-/

import CapacityAtlas.Proofs.ThreeReceiverDegradedMessages.Channel
import CapacityAtlasForMathlib.InformationTheory.FiniteInformation.FiniteDivergence
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Certified Fixed-Point `log` Enclosures, `4 q (1 - q) ≤ h(q)`, and Rate/Tangent Bounds

Provides:
1. `four_mul_mul_one_sub_le_binaryEntropy`: `4 * q * (1 - q) ≤ h₂ q` for `q ∈ [0, 1]`.
2. Computable fixed-point (`10^9`-scaled `Int`) enclosures `logIntLo p q` and `logIntHi p q`
   satisfying `(logIntLo p q : ℝ) / 10^9 ≤ Real.log ((p : ℝ) / (q : ℝ)) ≤ (logIntHi p q : ℝ) / 10^9`
   for all positive `p, q : ℕ`, verified via range reduction `k = Nat.log2 p - Nat.log2 q` and
   Mathlib's logarithm series with a certified remainder.
3. Certified bounds on `Real.log 2`, `T₂(-591/1000) ≤ 83175 / 100000`, and all strict rate
   margins at the witness distribution `P*`.
-/

open scoped BigOperators
open CapacityAtlas

namespace InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport

/-! ### Binary entropy and its quadratic lower bound -/

/-- Binary entropy in bits. -/
scoped notation "h₂" => (fun p : ℝ => Real.binEntropy p / Real.log 2)
/-- Single entropy summand in bits. -/
scoped notation "η₂" => (fun p : ℝ => -p * Real.logb 2 p)

@[capacity_api]
lemma binEntropy_bits_eq_sum (p : ℝ) : h₂ p = η₂ p + η₂ (1 - p) := by
  simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_div,
    Real.negMulLog_def, Real.logb, mul_div_assoc]

private lemma hasDerivAt_one_sub (u : ℝ) : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
  simpa using (hasDerivAt_id' u).const_sub (1 : ℝ)

private lemma hasDerivAt_one_add (u : ℝ) : HasDerivAt (fun t : ℝ => 1 + t) 1 u := by
  simpa using (hasDerivAt_id' u).const_add (1 : ℝ)

private lemma two_mul_log_two_mul_one_sub_h₂ {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    2 * Real.log 2 * (1 - h₂ x) =
      (1 - (1 - 2 * x)) * Real.log (1 - (1 - 2 * x)) +
        (1 + (1 - 2 * x)) * Real.log (1 + (1 - 2 * x)) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hx1_pos : 0 < 1 - x := by linarith
  have h1 : 1 - (1 - 2 * x) = 2 * x := by ring
  have h2 : 1 + (1 - 2 * x) = 2 * (1 - x) := by ring
  rw [h1, h2, Real.log_mul (by norm_num) hx0.ne', Real.log_mul (by norm_num) hx1_pos.ne']
  simp only [binEntropy_bits_eq_sum, Real.logb]
  field_simp [hlog2]
  ring

private lemma hasDerivAt_symmLog {u : ℝ} (hu1 : -1 < u) (hu2 : u < 1) :
    HasDerivAt (fun t => (1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t))
      (Real.log (1 + u) - Real.log (1 - u)) u := by
  have h1m : 1 - u ≠ 0 := by linarith
  have h1p : 1 + u ≠ 0 := by linarith
  have hsum := ((hasDerivAt_one_sub u).mul ((hasDerivAt_one_sub u).log h1m)).add
    ((hasDerivAt_one_add u).mul ((hasDerivAt_one_add u).log h1p))
  convert hsum using 1 <;> first | rfl | (field_simp [h1m, h1p]; ring)

private lemma symmLog_le_two_ln2_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t) ≤ 2 * Real.log 2 * t ^ 2 := by
  -- Let `g(u) = (2 ln 2) u^2 - (1-u) ln(1-u) - (1+u) ln(1+u)` on `[0, 1]`.
  -- `g'(u) = (4 ln 2) u - ln((1+u)/(1-u))`, `g''(u) = 4 ln 2 - 2/(1-u^2)`.
  -- `g''` is ≥ 0 on `[0, t₀]` and ≤ 0 on `[t₀, 1)` where `t₀ = √(1 - 1/(2 ln 2))`.
  -- Hence `g'` is increasing on `[0, t₀]` from `g'(0) = 0` and decreasing on `[t₀, 1)`.
  -- Thus `g` is concave-like: since `g(0) = 0` and `lim_{u→1⁻} g(u) = 0`, `g(t) ≥ 0`!
  let g : ℝ → ℝ := fun u =>
    2 * Real.log 2 * u ^ 2 - ((1 - u) * Real.log (1 - u) + (1 + u) * Real.log (1 + u))
  let g' : ℝ → ℝ := fun u =>
    4 * Real.log 2 * u - (Real.log (1 + u) - Real.log (1 - u))
  have hln2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hpos_val : 0 < 1 - 1 / (2 * Real.log 2) := by
    have : 1 < 2 * Real.log 2 := by linarith
    have hdiv : 1 / (2 * Real.log 2) < 1 := (div_lt_one (by linarith)).mpr this
    linarith
  set t0 : ℝ := Real.sqrt (1 - 1 / (2 * Real.log 2))
  have ht0_pos : 0 < t0 := Real.sqrt_pos.mpr hpos_val
  have ht0_sq : t0 ^ 2 = 1 - 1 / (2 * Real.log 2) := Real.sq_sqrt hpos_val.le
  have ht0_lt1 : t0 < 1 := by
    have : t0 ^ 2 < 1 := by
      rw [ht0_sq]
      have : 0 < 1 / (2 * Real.log 2) := by positivity
      linarith
    nlinarith [ht0_pos]
  have hg_deriv : ∀ u ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (g' u) u := by
    intro u hu
    have h1 : -1 < u := by linarith [hu.1]
    have h2 : u < 1 := hu.2
    have dp : HasDerivAt (fun s : ℝ => 2 * Real.log 2 * s ^ 2) (4 * Real.log 2 * u) u := by
      convert (hasDerivAt_pow 2 u).const_mul (2 * Real.log 2) using 1 <;> first | rfl | ring
    exact dp.sub (hasDerivAt_symmLog h1 h2)
  have hg'_deriv : ∀ u ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt g' (4 * Real.log 2 - 2 / (1 - u ^ 2)) u := by
    intro u hu
    have h1m : 1 - u ≠ 0 := by linarith [hu.2]
    have h1p : 1 + u ≠ 0 := by linarith [hu.1]
    have d1 : HasDerivAt (fun s : ℝ => 4 * Real.log 2 * s) (4 * Real.log 2) u := by
      simpa using (hasDerivAt_id u).const_mul (4 * Real.log 2)
    have d2 : HasDerivAt (fun s : ℝ => Real.log (1 + s) - Real.log (1 - s))
        (1 / (1 + u) + 1 / (1 - u)) u := by
      have := ((hasDerivAt_one_add u).log h1p).sub ((hasDerivAt_one_sub u).log h1m)
      convert this using 1 <;> first | rfl | (field_simp [h1p, h1m]; ring)
    have h1u2 : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    convert d1.sub d2 using 1 <;> first | rfl | (field_simp [h1p, h1m, h1u2]; ring)
  -- `g'` is monotone on `[0, t0]`, hence `g' u ≥ g' 0 = 0` on `[0, t0]`.
  have hg'_mono : MonotoneOn g' (Set.Icc 0 t0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t0)
    · exact fun u hu => (hg'_deriv u ⟨hu.1, lt_of_le_of_lt hu.2 ht0_lt1⟩).continuousAt.continuousWithinAt
    · exact fun u hu => (hg'_deriv u ⟨(interior_subset hu).1,
        lt_of_le_of_lt (interior_subset hu).2 ht0_lt1⟩).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' := interior_subset hu
      rw [(hg'_deriv u ⟨hu'.1, lt_of_le_of_lt hu'.2 ht0_lt1⟩).deriv]
      have hden_pos : 0 < 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2, ht0_lt1]
      have hsq : u ^ 2 ≤ t0 ^ 2 := by nlinarith [hu'.1, hu'.2]
      have hge : 1 / (2 * Real.log 2) ≤ 1 - u ^ 2 := by linarith [ht0_sq]
      rw [sub_nonneg, div_le_iff₀ hden_pos]
      have hmul := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ 4 * Real.log 2)
      have hsimp : 4 * Real.log 2 * (1 / (2 * Real.log 2)) = 2 := by
        field_simp [hln2_gt.ne']; ring
      linarith
  have hg'_nonneg_left : ∀ u ∈ Set.Icc (0 : ℝ) t0, 0 ≤ g' u := by
    intro u hu
    have h0 : g' 0 = 0 := by simp [g']
    rw [← h0]
    exact hg'_mono ⟨le_rfl, ht0_pos.le⟩ hu hu.1
  -- Therefore `g` is monotone on `[0, t0]`, so `g u ≥ g 0 = 0` on `[0, t0]`.
  have hg_mono_left : MonotoneOn g (Set.Icc 0 t0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t0)
    · exact fun u hu => (hg_deriv u ⟨hu.1, lt_of_le_of_lt hu.2 ht0_lt1⟩).continuousAt.continuousWithinAt
    · exact fun u hu => (hg_deriv u ⟨(interior_subset hu).1,
        lt_of_le_of_lt (interior_subset hu).2 ht0_lt1⟩).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' := interior_subset hu
      rw [(hg_deriv u ⟨hu'.1, lt_of_le_of_lt hu'.2 ht0_lt1⟩).deriv]
      exact hg'_nonneg_left u hu'
  have hg0 : g 0 = 0 := by simp [g]
  -- Case 1: `t ≤ t0`
  by_cases hle : t ≤ t0
  · have h := hg_mono_left ⟨le_rfl, ht0_pos.le⟩ ⟨ht0, hle⟩ ht0
    dsimp only [g] at h hg0
    linarith
  -- Case 2: `t0 < t < 1`. On `[t0, 1)`, `g'' ≤ 0`, so `g'` is antitone, hence `g` is concave!
  -- Specifically, `g` is continuous on `[t0, 1]` with `g(t0) ≥ 0` and `g(1) = 0`.
  -- By concavity (`g'` antitone), `g(t) ≥ ((1 - t)/(1 - t0)) g(t0) + ((t - t0)/(1 - t0)) g(1) ≥ 0`!
  · push Not at hle
    -- Actually even simpler: by MVT on `[t0, t]` and `[t, 1]`!
    -- Since `g` is continuous on `[0, 1]` (using `0 * log 0 = 0`!), `g(1) = 0`!
    have hg1 : g 1 = 0 := by
      dsimp only [g]; norm_num
    have hg_cont : ContinuousOn g (Set.Icc t0 1) := by
      have hc1 : ContinuousOn (fun u : ℝ => 2 * Real.log 2 * u ^ 2) (Set.Icc t0 1) :=
        continuousOn_const.mul (continuousOn_pow 2)
      have hc2 : ContinuousOn (fun u : ℝ => (1 - u) * Real.log (1 - u)) (Set.Icc t0 1) :=
        (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).continuousOn
      have hc3 : ContinuousOn (fun u : ℝ => (1 + u) * Real.log (1 + u)) (Set.Icc t0 1) :=
        (Real.continuous_mul_log.comp (continuous_const.add continuous_id)).continuousOn
      exact hc1.sub (hc2.add hc3)
    -- Apply MVT on `[t0, t]` and `[t, 1]`
    have hmvt1 : ∃ c1 ∈ Set.Ioo t0 t, g' c1 = (g t - g t0) / (t - t0) := by
      have h := exists_hasDerivAt_eq_slope g g' hle
        (hg_cont.mono (Set.Icc_subset_Icc_right ht1.le))
        (fun x hx => hg_deriv x ⟨le_trans ht0_pos.le hx.1.le, lt_trans hx.2 ht1⟩)
      exact h
    have hmvt2 : ∃ c2 ∈ Set.Ioo t 1, g' c2 = (g 1 - g t) / (1 - t) := by
      have h := exists_hasDerivAt_eq_slope g g' ht1
        (hg_cont.mono (Set.Icc_subset_Icc_left hle.le))
        (fun x hx => hg_deriv x ⟨le_trans ht0_pos.le (le_trans hle.le hx.1.le), hx.2⟩)
      exact h
    obtain ⟨c1, hc1, hslope1⟩ := hmvt1
    obtain ⟨c2, hc2, hslope2⟩ := hmvt2
    -- `g'` is antitone on `[c1, c2] ⊆ [t0, 1)`
    have hg'_anti : AntitoneOn g' (Set.Icc c1 c2) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc c1 c2)
      · exact fun u hu => (hg'_deriv u ⟨le_trans ht0_pos.le (le_trans hc1.1.le hu.1),
          lt_of_le_of_lt hu.2 hc2.2⟩).continuousAt.continuousWithinAt
      · exact fun u hu => (hg'_deriv u ⟨le_trans ht0_pos.le (le_trans hc1.1.le (interior_subset hu).1),
          lt_of_le_of_lt (interior_subset hu).2 hc2.2⟩).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' := interior_subset hu
        have hu_ge : t0 ≤ u := le_trans hc1.1.le hu'.1
        have hu_lt : u < 1 := lt_of_le_of_lt hu'.2 hc2.2
        rw [(hg'_deriv u ⟨le_trans ht0_pos.le hu_ge, hu_lt⟩).deriv]
        have hden_pos : 0 < 1 - u ^ 2 := by nlinarith [ht0_pos, hu_ge, hu_lt]
        have hsq : t0 ^ 2 ≤ u ^ 2 := by nlinarith [ht0_pos, hu_ge]
        have hle_den : 1 - u ^ 2 ≤ 1 / (2 * Real.log 2) := by linarith [ht0_sq]
        rw [sub_nonpos, le_div_iff₀ hden_pos]
        have hmul := mul_le_mul_of_nonneg_left hle_den (by positivity : (0 : ℝ) ≤ 4 * Real.log 2)
        have hsimp : 4 * Real.log 2 * (1 / (2 * Real.log 2)) = 2 := by
          field_simp [hln2_gt.ne']; ring
        linarith
    have hc12 : c1 ≤ c2 := le_trans hc1.2.le hc2.1.le
    have hgc : g' c2 ≤ g' c1 := hg'_anti ⟨le_rfl, hc12⟩ ⟨hc12, le_rfl⟩ hc12
    rw [hslope1, hslope2, hg1, zero_sub] at hgc
    have hgt0 : 0 ≤ g t0 := by
      have := hg_mono_left ⟨le_rfl, ht0_pos.le⟩ ⟨ht0_pos.le, le_rfl⟩ ht0_pos.le
      linarith
    have h1mt : 0 < 1 - t := by linarith
    have htmt0 : 0 < t - t0 := by linarith
    rw [div_le_div_iff₀ h1mt htmt0] at hgc
    have hgt : 0 ≤ g t := by nlinarith
    dsimp only [g] at hgt
    linarith

/-- Elementary inequality `4 q (1 - q) ≤ h₂ q` for all `q ∈ [0, 1]`. -/
@[capacity_api]
theorem four_mul_mul_one_sub_le_binaryEntropy {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    4 * q * (1 - q) ≤ h₂ q := by
  by_cases h0 : q = 0
  · subst h0; simp
  by_cases h1 : q = 1
  · subst h1; simp
  have hq0' : 0 < q := lt_of_le_of_ne hq0 (Ne.symm h0)
  have hq1' : q < 1 := lt_of_le_of_ne hq1 h1
  have hlog2 : 0 < 2 * Real.log 2 := by positivity [Real.log_pos one_lt_two]
  have heq := two_mul_log_two_mul_one_sub_h₂ hq0' hq1'
  suffices h : 1 - h₂ q ≤ (1 - 2 * q) ^ 2 by nlinarith
  have hmul : 2 * Real.log 2 * (1 - h₂ q) ≤ 2 * Real.log 2 * (1 - 2 * q) ^ 2 := by
    rw [heq]
    set t : ℝ := 1 - 2 * q
    by_cases ht : 0 ≤ t
    · exact symmLog_le_two_ln2_sq ht (by dsimp [t]; linarith)
    · push Not at ht
      have hneg := symmLog_le_two_ln2_sq (by linarith : 0 ≤ -t) (by dsimp [t]; linarith)
      have hsym : (1 - -t) * Real.log (1 - -t) + (1 + -t) * Real.log (1 + -t) =
          (1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t) := by
        have ha : 1 - -t = 1 + t := by ring
        have hb : 1 + -t = 1 - t := by ring
        rw [ha, hb, add_comm]
      rw [hsym] at hneg
      have hsq : (-t) ^ 2 = t ^ 2 := by ring
      rw [hsq] at hneg
      exact hneg
  exact le_of_mul_le_mul_left hmul hlog2

/-! ### Computable Fixed-Point (`10^9`-scaled `Int`) `log` Enclosure -/

/-- Fixed-point scaling factor `10^9`. -/
def logScale : ℤ := 1000000000

/-- Lower bound for `10^9 * ln 2`. -/
def ln2IntLo : ℤ := 693147180

/-- Upper bound for `10^9 * ln 2`. -/
def ln2IntHi : ℤ := 693147181

/-- Rounded partial sum of twice the logarithm series at `d / s`, scaled by `logScale`. -/
private def scaledLogSeries (d s : ℤ) : ℤ :=
  ∑ i ∈ Finset.range 10,
    let j := 2 * i + 1
    2 * logScale * d ^ j / ((j : ℤ) * s ^ j)

/-- Lower endpoint of the integer enclosure for `10^9 * log(p / q)`. -/
def logIntLo (p q : ℕ) : ℤ :=
  let kp := Nat.log2 p
  let kq := Nat.log2 q
  let k : ℤ := (kp : ℤ) - (kq : ℤ)
  let a : ℤ := p * 2 ^ (kq - kp)
  let b : ℤ := q * 2 ^ (kp - kq)
  scaledLogSeries (a - b) (a + b) - 1 + k * (if 0 ≤ k then ln2IntLo else ln2IntHi)

/-- Upper endpoint obtained from the lower enclosure for the reciprocal ratio. -/
def logIntHi (p q : ℕ) : ℤ := -logIntLo q p

private lemma scaledLogSeries_le (d s : ℤ) (hs : 0 < s) :
    (scaledLogSeries d s : ℝ) ≤ 2 * (logScale : ℝ) *
      ∑ i ∈ Finset.range 10, ((d : ℝ) / (s : ℝ)) ^ (2 * i + 1) / (2 * i + 1) := by
  rw [scaledLogSeries, Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let j := 2 * i + 1
  let num := 2 * logScale * d ^ j
  let den := (j : ℤ) * s ^ j
  have hden : 0 < den := by dsimp [den, j]; positivity
  have hfloor : ⌊(num : ℝ) / (den : ℝ)⌋ = num / den := by
    rw [Int.floor_div_cast_of_nonneg hden.le, Int.floor_intCast]
  calc
    ((num / den : ℤ) : ℝ) ≤ (num : ℝ) / (den : ℝ) := hfloor ▸ Int.floor_le _
    _ = _ := by simp [num, den, j, div_eq_mul_inv, mul_inv_rev]; ring

private lemma log_shift_split {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    let a : ℤ := p * 2 ^ (q.log2 - p.log2)
    let b : ℤ := q * 2 ^ (p.log2 - q.log2)
    0 < a ∧ 0 < b ∧ (a : ℝ) < 2 * b ∧ (b : ℝ) < 2 * a ∧
    Real.log ((p : ℝ) / q) =
      (((p.log2 : ℤ) - q.log2 : ℤ) : ℝ) * Real.log 2 + Real.log ((a : ℝ) / b) := by
  have scale_lt {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
      x * 2 ^ y.log2 < 2 * (y * 2 ^ x.log2) := by
    have hx' : x < 2 ^ (x.log2 + 1) := (Nat.log2_lt hx.ne').mp (Nat.lt_succ_self _)
    calc
      _ < 2 ^ (x.log2 + 1) * 2 ^ y.log2 := by gcongr
      _ ≤ (2 ^ x.log2 * 2) * y := by rw [pow_succ]; gcongr; exact Nat.log2_self_le hy.ne'
      _ = _ := by ring
  have shifted_lt {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
      x * 2 ^ (y.log2 - x.log2) < 2 * (y * 2 ^ (x.log2 - y.log2)) := by
    let k := min x.log2 y.log2
    have hxk : x.log2 - y.log2 + k = x.log2 := by dsimp [k]; omega
    have hyk : y.log2 - x.log2 + k = y.log2 := by dsimp [k]; omega
    apply (Nat.mul_lt_mul_right (show 0 < 2 ^ k by positivity)).mp
    simpa only [mul_assoc, ← pow_add, hxk, hyk] using scale_lt hx hy
  dsimp only
  refine ⟨by positivity, by positivity, ?_, ?_, ?_⟩
  · exact_mod_cast shifted_lt hp hq
  · exact_mod_cast shifted_lt hq hp
  · have hexp : ((p.log2 - q.log2 : ℕ) : ℝ) - ((q.log2 - p.log2 : ℕ) : ℝ) =
        (p.log2 : ℝ) - q.log2 := by
      exact_mod_cast (show ((p.log2 - q.log2 : ℕ) : ℤ) - ((q.log2 - p.log2 : ℕ) : ℤ) =
        (p.log2 : ℤ) - q.log2 by omega)
    push_cast
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, ← hexp]
    ring

/-- Soundness of the fixed-point lower bound `logIntLo`. -/
@[capacity_api]
theorem logIntLo_le {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    (logIntLo p q : ℝ) / (logScale : ℝ) ≤ Real.log ((p : ℝ) / (q : ℝ)) := by
  obtain ⟨ha, hb, hab, hba, hsplit⟩ := log_shift_split hp hq
  unfold logIntLo
  set kp := Nat.log2 p
  set kq := Nat.log2 q
  set k : ℤ := (kp : ℤ) - (kq : ℤ)
  set a : ℤ := p * 2 ^ (kq - kp)
  set b : ℤ := q * 2 ^ (kp - kq)
  set u : ℝ := ((a : ℝ) - b) / (a + b : ℝ)
  have hs : 0 < a + b := add_pos ha hb
  have hsr : (0 : ℝ) < (a : ℝ) + b := by exact_mod_cast hs
  have hbr : (b : ℝ) ≠ 0 := (Int.cast_pos.mpr hb).ne'
  have hu : |u| ≤ 1 / 3 := by
    apply abs_le.mpr
    constructor
    · rw [le_div_iff₀ hsr]; linarith
    · rw [div_le_iff₀ hsr]; linarith
  have hu_sq : u ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg u) hu 2
  have htail : |u| ^ 21 / (1 - u ^ 2) ≤ 1 / (2 * (logScale : ℝ)) := by
    calc
      _ ≤ (1 / 3 : ℝ) ^ 21 / (1 - (1 / 3 : ℝ) ^ 2) := by
        gcongr
      _ ≤ _ := by norm_num [logScale]
  have hrem := Real.sum_range_sub_log_div_le (lt_of_le_of_lt hu (by norm_num)) 10
  have hlower := (abs_le.mp (hrem.trans htail)).1
  have hratio : (1 + u) / (1 - u) = (a : ℝ) / b := by
    dsimp only [u]; field_simp [hsr.ne', hbr]; ring
  rw [hratio] at hlower
  have hsum := scaledLogSeries_le (a - b) (a + b) hs
  simp only [Int.cast_sub, Int.cast_add] at hsum
  have hbase : (scaledLogSeries (a - b) (a + b) : ℝ) - 1 ≤
      (logScale : ℝ) * Real.log ((a : ℝ) / b) := by
    norm_num [logScale] at hlower hsum ⊢
    linarith
  have hshift :
      (k : ℝ) * ((if 0 ≤ k then ln2IntLo else ln2IntHi : ℤ) : ℝ) ≤
        (k : ℝ) * ((logScale : ℝ) * Real.log 2) := by
    split_ifs with hk
    · apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast hk : (0 : ℝ) ≤ k)
      norm_num [ln2IntLo, logScale]; linarith [Real.log_two_gt_d9]
    · apply mul_le_mul_of_nonpos_left _ (by exact_mod_cast (not_le.mp hk).le : (k : ℝ) ≤ 0)
      norm_num [ln2IntHi, logScale]; linarith [Real.log_two_lt_d9]
  change ((scaledLogSeries (a - b) (a + b) - 1 +
    k * (if 0 ≤ k then ln2IntLo else ln2IntHi) : ℤ) : ℝ) / (logScale : ℝ) ≤ _
  rw [div_le_iff₀ (by norm_num [logScale] : (0 : ℝ) < logScale), hsplit]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_one]
  linarith

/-- Soundness of the upper bound follows by log reciprocity. -/
@[capacity_api]
theorem le_logIntHi {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    Real.log ((p : ℝ) / (q : ℝ)) ≤ (logIntHi p q : ℝ) / (logScale : ℝ) := by
  have h := logIntLo_le hq hp
  rw [Real.log_div (Nat.cast_pos.mpr hq).ne' (Nat.cast_pos.mpr hp).ne'] at h
  rw [logIntHi, Int.cast_neg, neg_div,
    Real.log_div (Nat.cast_pos.mpr hp).ne' (Nat.cast_pos.mpr hq).ne']
  linarith

/-! ### Certified `T₂(-591/1000) ≤ 83175 / 100000` via Gibbs Tangent at `q₀ = 1097 / 3125` -/

/-- Gibbs tangent upper bound for binary entropy:
    for `p ∈ [0, 1]` and `q₀ ∈ (0, 1)`, `h(p) ≤ -p log₂ q₀ - (1 - p) log₂(1 - q₀)`. -/
private lemma binaryEntropy_le_gibbs {p q₀ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q₀) (hq1 : q₀ < 1) :
    h₂ p ≤ -p * Real.logb 2 q₀ - (1 - p) * Real.logb 2 (1 - q₀) := by
  let P := FiniteDistribution.bernoulli p hp0 hp1
  let Q := FiniteDistribution.bernoulli q₀ hq0.le hq1.le
  have hac (b : Bool) (hb : Q b = 0) : P b = 0 := by
    cases b <;> simp [Q] at hb <;> linarith
  have h := P.entropyBits_le_crossEntropy Q hac
  rw [show P.entropyBits = h₂ p from FiniteDistribution.entropyBits_bernoulli p hp0 hp1,
    Fintype.sum_bool] at h
  change h₂ p ≤ -p * Real.logb 2 q₀ + -(1 - p) * Real.logb 2 (1 - q₀) at h
  linarith

/-- Certified bound on `T₂(-591/1000)`:
    for all `p₁, p₂ ∈ [0, 1]` with `p₁ + p₂ ≤ 1`,
    `(2 / 3) * (h(p₁) + h(p₂)) - (591 / 1000) * (p₁ + p₂) ≤ 83175 / 100000`. -/
@[capacity_api]
theorem T2_bound {p₁ p₂ : ℝ} (hp1 : 0 ≤ p₁) (hp2 : 0 ≤ p₂) (hsum : p₁ + p₂ ≤ 1) :
    (2 / 3 : ℝ) * (h₂ p₁ + h₂ p₂) - (591 / 1000 : ℝ) * (p₁ + p₂) ≤
      83175 / 100000 := by
  have hp1_le : p₁ ≤ 1 := by linarith
  have hp2_le : p₂ ≤ 1 := by linarith
  set q₀ : ℝ := 1097 / 3125
  have h1 : h₂ p₁ ≤ -p₁ * Real.logb 2 q₀ - (1 - p₁) * Real.logb 2 (1 - q₀) :=
    binaryEntropy_le_gibbs hp1 hp1_le (by dsimp [q₀]; norm_num) (by dsimp [q₀]; norm_num)
  have h2 : h₂ p₂ ≤ -p₂ * Real.logb 2 q₀ - (1 - p₂) * Real.logb 2 (1 - q₀) :=
    binaryEntropy_le_gibbs hp2 hp2_le (by dsimp [q₀]; norm_num) (by dsimp [q₀]; norm_num)
  have hln2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- Certify slope `(2/3) * Real.logb 2((1 - q₀)/q₀) - 591/1000 ≤ 0` using `logIntHi 2028 1097`
  have hslope_le : (2 / 3 : ℝ) * Real.logb 2 ((1 - q₀) / q₀) - 591 / 1000 ≤ 0 := by
    have hratio : (1 - q₀) / q₀ = (2028 : ℝ) / (1097 : ℝ) := by dsimp [q₀]; norm_num
    rw [hratio]
    have hhi := le_logIntHi (p := 2028) (q := 1097) (by norm_num) (by norm_num)
    have hval : logIntHi 2028 1097 ≤ 614474000 := by decide
    have hhi' : Real.log ((2028 : ℝ) / (1097 : ℝ)) ≤ 614474000 / 1000000000 := by
      have hcast : (logIntHi 2028 1097 : ℝ) ≤ (614474000 : ℝ) := by exact_mod_cast hval
      unfold logScale at hhi
      linarith
    have hln2 := Real.log_two_gt_d9.le
    unfold Real.logb
    rw [sub_nonpos, mul_div_assoc', div_le_iff₀ hln2_pos]
    linarith
  -- Certify `-(4/3) * Real.logb 2(1 - q₀) ≤ 83175 / 100000` using `logIntLo 2028 3125`
  have hconst_le : -(4 / 3 : ℝ) * Real.logb 2 (1 - q₀) ≤ 83175 / 100000 := by
    have h1q : 1 - q₀ = (2028 : ℝ) / (3125 : ℝ) := by dsimp [q₀]; norm_num
    rw [h1q]
    have hlo := logIntLo_le (p := 2028) (q := 3125) (by norm_num) (by norm_num)
    have hval : (-432390000 : ℤ) ≤ logIntLo 2028 3125 := by decide
    have hlo' : (-432390000 : ℝ) / 1000000000 ≤ Real.log ((2028 : ℝ) / (3125 : ℝ)) := by
      have hcast : (-432390000 : ℝ) ≤ (logIntLo 2028 3125 : ℝ) := by exact_mod_cast hval
      unfold logScale at hlo
      linarith
    have hln2 := Real.log_two_gt_d9.le
    unfold Real.logb
    rw [mul_div_assoc', div_le_iff₀ hln2_pos]
    linarith
  have hlog_sub : Real.logb 2 (1 - q₀) - Real.logb 2 q₀ = Real.logb 2 ((1 - q₀) / q₀) := by
    unfold Real.logb
    have hq_ne : q₀ ≠ 0 := by dsimp [q₀]; norm_num
    have h1q_ne : 1 - q₀ ≠ 0 := by dsimp [q₀]; norm_num
    rw [Real.log_div h1q_ne hq_ne, sub_div]
  have hcomb : (2 / 3 : ℝ) * (h₂ p₁ + h₂ p₂) - (591 / 1000 : ℝ) * (p₁ + p₂) ≤
      -(4 / 3 : ℝ) * Real.logb 2 (1 - q₀) +
        ((2 / 3 : ℝ) * Real.logb 2 ((1 - q₀) / q₀) - 591 / 1000) * (p₁ + p₂) := by
    rw [← hlog_sub]
    have hsum12 : h₂ p₁ + h₂ p₂ ≤
        -2 * Real.logb 2 (1 - q₀) + (Real.logb 2 (1 - q₀) - Real.logb 2 q₀) * (p₁ + p₂) := by linarith [h1, h2]
    have hmul := mul_le_mul_of_nonneg_left hsum12 (by norm_num : (0 : ℝ) ≤ 2 / 3)
    linarith
  have hnonpos : ((2 / 3 : ℝ) * Real.logb 2 ((1 - q₀) / q₀) - 591 / 1000) * (p₁ + p₂) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hslope_le (by linarith)
  linarith

/-! ### Certified Witness Achievability Rate Margins at `P*` -/

/-- Mutual information in bits between the second satellite and its output under the witness law. -/
noncomputable def I2_star : ℝ := h₂ (7 / 20)

/-- Conditional input entropy in bits given the cloud center. -/
noncomputable def HXgU1_star : ℝ := η₂ (3 / 10) + η₂ (6 / 10) + η₂ (1 / 10)

/-- Conditional entropy in bits of the second receiver's output given the cloud center. -/
noncomputable def HY2gU1_star : ℝ := (h₂ (6 / 10) + h₂ (1 / 10)) / 2

/-- Conditional mutual information in bits between the satellites given the cloud center. -/
noncomputable def I23_star : ℝ := 2 * HY2gU1_star - HXgU1_star

/-- Input entropy in bits under the witness law. -/
noncomputable def HX_star : ℝ := η₂ (3 / 10) + 2 * η₂ (7 / 20)

/-- Mutual information in bits between the input and the first receiver. -/
noncomputable def K_star : ℝ := (15 / 16 : ℝ) * HX_star

/-- Conditional input–output mutual information in bits at receiver 1 given the cloud center. -/
noncomputable def L1_star : ℝ := (15 / 16 : ℝ) * HXgU1_star

/-- Conditional input–output mutual information in bits at receiver 1 given the second satellite. -/
noncomputable def L2_star : ℝ := (15 / 16 : ℝ) * (HXgU1_star - HY2gU1_star)

private lemma log_rat_bounds {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {lo hi : ℤ} (hlo : lo ≤ logIntLo p q) (hhi : logIntHi p q ≤ hi) :
    (lo : ℝ) / 1000000000 ≤ Real.log ((p : ℝ) / (q : ℝ)) ∧
      Real.log ((p : ℝ) / (q : ℝ)) ≤ (hi : ℝ) / 1000000000 := by
  have h1 := logIntLo_le hp hq
  have h2 := le_logIntHi hp hq
  unfold logScale at h1 h2
  have hc1 : (lo : ℝ) ≤ (logIntLo p q : ℝ) := by exact_mod_cast hlo
  have hc2 : (logIntHi p q : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi
  constructor <;> linarith

/-- Certified strict rate margins for `P*` at `(R0_wit, R1_wit, S_wit, B_wit)`. -/
@[capacity_api]
theorem witness_rate_margins :
    B_wit < I23_star ∧
    I23_star < B_wit + B_wit ∧
    R0_wit + T_wit < I2_star ∧
    R0_wit + R1_wit < K_star ∧
    R1_wit < L1_star ∧
    S_wit - B_wit < L2_star := by
  have hln2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hln2_lo := Real.log_two_gt_d9.le
  have hln2_hi := Real.log_two_lt_d9.le
  obtain ⟨_, h7_20⟩ := log_rat_bounds (p := 7) (q := 20) (by norm_num) (by norm_num)
    (lo := -1049822200) (hi := -1049822000) (by decide) (by decide)
  obtain ⟨_, h13_20⟩ := log_rat_bounds (p := 13) (q := 20) (by norm_num) (by norm_num)
    (lo := -430783000) (hi := -430782800) (by decide) (by decide)
  obtain ⟨h3_10_lo, h3_10_hi⟩ := log_rat_bounds (p := 3) (q := 10) (by norm_num) (by norm_num)
    (lo := -1203972900) (hi := -1203972700) (by decide) (by decide)
  obtain ⟨_, h6_10⟩ := log_rat_bounds (p := 6) (q := 10) (by norm_num) (by norm_num)
    (lo := -510825700) (hi := -510825500) (by decide) (by decide)
  obtain ⟨h4_10_lo, h4_10_hi⟩ := log_rat_bounds (p := 4) (q := 10) (by norm_num) (by norm_num)
    (lo := -916290800) (hi := -916290600) (by decide) (by decide)
  obtain ⟨_, h1_10⟩ := log_rat_bounds (p := 1) (q := 10) (by norm_num) (by norm_num)
    (lo := -2302585200) (hi := -2302585000) (by decide) (by decide)
  obtain ⟨h9_10_lo, h9_10_hi⟩ := log_rat_bounds (p := 9) (q := 10) (by norm_num) (by norm_num)
    (lo := -105360600) (hi := -105360400) (by decide) (by decide)
  have h6 : (1 : ℝ) - 6 / 10 = 4 / 10 := by norm_num
  have h1 : (1 : ℝ) - 1 / 10 = 9 / 10 := by norm_num
  have h7 : (1 : ℝ) - 7 / 20 = 13 / 20 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only [B_wit, I23_star, HY2gU1_star, HXgU1_star, R0_wit, R1_wit, S_wit,
      T_wit, I2_star, K_star, HX_star, L1_star, L2_star] <;>
    simp only [binEntropy_bits_eq_sum, h6, h1, h7, Real.logb] <;>
    field_simp [hln2_pos] <;>
    linarith

end InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport
