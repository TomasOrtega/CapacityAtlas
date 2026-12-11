/-
Copyright 2026 the agentic-information-theory contributors
SPDX-License-Identifier: Apache-2.0

Adapted from gokhanmergen/agentic-information-theory at 9ccdd654b096ee8e245964f1b67731eaf3e7b42b.
Upstream file: lean/InfoTheory/Solutions/DegradedMessageSetsBcThreeReceiversSupport/ErasureBounds.lean.
Imports and declaration metadata adapted for Capacity Atlas.
-/

import CapacityAtlas.Proofs.ThreeReceiverDegradedMessages.TypesAndCounts

/-!
# Erasure-Agreement Completion Bounds & Chebyshev Concentration for Receiver 1

Proves the four exact erasure-agreement completion bounds (Events 1, 2, 3b, 4b) and the
simultaneous good-erasure Chebyshev concentration bound (`bad_erasure_prob_le`) that sits
OUTSIDE the message union bound in Receiver 1's error analysis.

Key properties:
- For `n ≥ 80`, every positive probability in `P_n` (for all four events) lies in `[1/16, 1]`,
  so its per-coordinate weight `-log₂(p)` lies in `[0, 4]`.
- `isGoodErasure n δ u1 ω2 ω3 E` asserts that the un-erased weight `∑_{i ∈ E} w_i` is within
  `n * δ` of `(15 / 16) * n * H_n` for all four events simultaneously.
- By `erasure_chebyshev_tail` (with `M = 4`), `Pr_E(¬ isGoodErasure) ≤ 64 / (n * δ^2)`
  pointwise for EVERY fixed transmitted matching triple `(u1, ω2, ω3)`.
- Whenever `isGoodErasure` holds, `typeClass_erasure_completions_le` bounds the completion
  fraction for Events 1, 2, 3b, 4b directly by `poly(n) * 2^(-n * ((15/16) * H_n - δ))`
  with exact Shannon exponents (no Rényi-2 loss).
-/

open scoped BigOperators Nat
open CapacityAtlas CapacityAtlas.MethodOfTypes

namespace InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport

noncomputable section

/-! ### 1. Erasure Agreement Predicate & Elementary `Real.logb 2` Helpers -/

/-- Two codewords agree on all un-erased coordinates `E : Finset (Fin n)`. -/
def agreeOn {n : ℕ} (E : Finset (Fin n)) (x x' : Fin n → Fin 3) : Prop :=
  ∀ i ∈ E, x' i = x i

instance {n : ℕ} (E : Finset (Fin n)) (x x' : Fin n → Fin 3) : Decidable (agreeOn E x x') :=
  inferInstanceAs (Decidable (∀ i ∈ E, x' i = x i))

private lemma neg_log2_bounds {p : ℝ} (hp16 : (1 / 16 : ℝ) ≤ p) (hp1 : p ≤ 1) :
    0 ≤ -Real.logb 2 p ∧ -Real.logb 2 p ≤ 4 := by
  have hln2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hp_pos : 0 < p := by linarith
  constructor
  · unfold Real.logb
    have hlog_le : Real.log p ≤ 0 := Real.log_nonpos hp_pos.le hp1
    have : Real.log p / Real.log 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlog_le hln2.le
    linarith
  · unfold Real.logb
    have hlog16 : Real.log (1 / 16 : ℝ) = -4 * Real.log 2 := by
      have : (1 / 16 : ℝ) = ((2 : ℝ) ^ (4 : ℕ))⁻¹ := by norm_num
      rw [this, Real.log_inv, Real.log_pow]; ring
    have hle : Real.log (1 / 16 : ℝ) ≤ Real.log p := Real.log_le_log (by norm_num) hp16
    rw [hlog16] at hle
    have hdiv : -4 ≤ Real.log p / Real.log 2 := by
      rw [le_div_iff₀ hln2]; linarith
    linarith

private lemma prod_eq_two_rpow_neg_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 < g i) :
    ∏ i ∈ s, g i = (2 : ℝ) ^ (-(∑ i ∈ s, -Real.logb 2 (g i))) := by
  have hneg : -(∑ i ∈ s, -Real.logb 2 (g i)) = ∑ i ∈ s, Real.logb 2 (g i) := by
    rw [Finset.sum_neg_distrib, neg_neg]
  rw [hneg, Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact Finset.prod_congr rfl fun i hi => (Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (hg i hi)).symm

/-! ### 2. The Four Per-Coordinate Weight Functions & `isGoodErasure` -/

/-- Event 1 weight: `-log₂ P_{X, n}(x_i)`. -/
def wEv1 (n : ℕ) (u1 : Ω1 n) (ω2 : Ω2 n) (ω3 : Ω3 n) (i : Fin n) : ℝ :=
  -Real.logb 2 ((witnessType (Nat.zero_lt_of_lt i.isLt)).map Prod.snd (seqX u1 ω2 ω3 i))

/-- Event 2 weight: `-log₂ P_{X | U₁, n}(x_i | u_{1, i})`. -/
def wEv2 (n : ℕ) (u1 : Ω1 n) (ω2 : Ω2 n) (ω3 : Ω3 n) (i : Fin n) : ℝ :=
  -Real.logb 2 ((witnessType (Nat.zero_lt_of_lt i.isLt)).conditionalRows
    (decide (i ∈ u1.1)) (seqX u1 ω2 ω3 i))

/-- Event 3b weight: `-log₂ P_{U₃ | U₁, U₂, n}(u_{3, i} | u_{1, i}, u_{2, i})`. -/
def wEv3 (n : ℕ) (u1 : Ω1 n) (ω2 : Ω2 n) (ω3 : Ω3 n) (i : Fin n) : ℝ :=
  if seqU2 u1 ω2 i = true then 0
  else if i ∈ u1.1 then
    if seqU3 u1 ω3 i = true then -Real.logb 2 (6 / 9 : ℝ) else -Real.logb 2 (3 / 9 : ℝ)
  else
    if seqU3 u1 ω3 i = true then
      -Real.logb 2 (((n / 20 : ℕ) : ℝ) / ((4 * (n / 20) + n % 20 : ℕ) : ℝ))
    else
      -Real.logb 2 (((3 * (n / 20) + n % 20 : ℕ) : ℝ) / ((4 * (n / 20) + n % 20 : ℕ) : ℝ))

/-- Event 4b weight: `-log₂ P_{U₂ | U₁, U₃, n}(u_{2, i} | u_{1, i}, u_{3, i})`. -/
def wEv4 (n : ℕ) (u1 : Ω1 n) (ω2 : Ω2 n) (ω3 : Ω3 n) (i : Fin n) : ℝ :=
  if seqU3 u1 ω3 i = true then 0
  else if i ∈ u1.1 then
    if seqU2 u1 ω2 i = true then -Real.logb 2 (1 / 4 : ℝ) else -Real.logb 2 (3 / 4 : ℝ)
  else
    if seqU2 u1 ω2 i = true then
      -Real.logb 2 (((6 * (n / 20) : ℕ) : ℝ) / ((9 * (n / 20) + n % 20 : ℕ) : ℝ))
    else
      -Real.logb 2 (((3 * (n / 20) + n % 20 : ℕ) : ℝ) / ((9 * (n / 20) + n % 20 : ℕ) : ℝ))

/-- Simultaneous typicality of the erasure set `E` for all four Receiver 1 error events. -/
def isGoodErasure (n : ℕ) (δ : ℝ) (u1 : Ω1 n) (ω2 : Ω2 n) (ω3 : Ω3 n) (E : Finset (Fin n)) : Prop :=
  (15 / 16 : ℝ) * ((n : ℝ) * HX_n n) - (n : ℝ) * δ ≤ ∑ i ∈ E, wEv1 n u1 ω2 ω3 i ∧
  (15 / 16 : ℝ) * ((n : ℝ) * HXgU1_n n) - (n : ℝ) * δ ≤ ∑ i ∈ E, wEv2 n u1 ω2 ω3 i ∧
  (15 / 16 : ℝ) * ((n : ℝ) * HU3gU12_n n) - (n : ℝ) * δ ≤ ∑ i ∈ E, wEv3 n u1 ω2 ω3 i ∧
  (15 / 16 : ℝ) * ((n : ℝ) * HU2gU13_n n) - (n : ℝ) * δ ≤ ∑ i ∈ E, wEv4 n u1 ω2 ω3 i

instance (n : ℕ) (δ : ℝ) (u1 : Ω1 n) (ω2 : Ω2 n) (ω3 : Ω3 n) (E : Finset (Fin n)) :
    Decidable (isGoodErasure n δ u1 ω2 ω3 E) :=
  Classical.propDecidable _

/-! ### 3. Exact Symbol Counts of `seqX u1 ω2 ω3` on Block 0, Block 1, and Globally -/

/-- Symbol counts of `seqX u1 ω2 ω3` on Block 0 (`i ∉ u1.1`) and Block 1 (`i ∈ u1.1`). -/
@[capacity_api]
lemma seqX_block_counts {n : ℕ} (u1 : Ω1 n) {ω2 : Ω2 n} {ω3 : Ω3 n}
    (hm : matchRel n ω2 ω3) :
    (Finset.univ.filter (fun j : Fin (10 * (n / 20) + n % 20) =>
        seqX u1 ω2 ω3 (block0Equiv u1 j).1 = 0)).card = 3 * (n / 20) + n % 20 ∧
    (Finset.univ.filter (fun j : Fin (10 * (n / 20) + n % 20) =>
        seqX u1 ω2 ω3 (block0Equiv u1 j).1 = 1)).card = n / 20 ∧
    (Finset.univ.filter (fun j : Fin (10 * (n / 20) + n % 20) =>
        seqX u1 ω2 ω3 (block0Equiv u1 j).1 = 2)).card = 6 * (n / 20) ∧
    (Finset.univ.filter (fun j : Fin (10 * (n / 20)) =>
        seqX u1 ω2 ω3 (block1Equiv u1 j).1 = 0)).card = 3 * (n / 20) ∧
    (Finset.univ.filter (fun j : Fin (10 * (n / 20)) =>
        seqX u1 ω2 ω3 (block1Equiv u1 j).1 = 1)).card = 6 * (n / 20) ∧
    (Finset.univ.filter (fun j : Fin (10 * (n / 20)) =>
        seqX u1 ω2 ω3 (block1Equiv u1 j).1 = 2)).card = n / 20 := by
  have hb0_val : ∀ j : Fin (10 * (n / 20) + n % 20),
      seqX u1 ω2 ω3 (block0Equiv u1 j).1 =
        fX (decide (j ∈ ω2.1.1)) (decide (j ∈ ω3.1.1)) := by
    intro j
    unfold seqX seqU2 seqU3
    have hnot : (block0Equiv u1 j).1 ∉ u1.1 := (block0Equiv u1 j).2
    simp only [hnot, ↓reduceDIte]
    have heq : (block0Equiv u1).symm ⟨(block0Equiv u1 j).1, hnot⟩ = j := by
      have : (⟨(block0Equiv u1 j).1, hnot⟩ : { i : Fin n // i ∉ u1.1 }) = block0Equiv u1 j :=
        Subtype.ext rfl
      rw [this, Equiv.symm_apply_apply]
    rw [heq]
  have hb1_val : ∀ j : Fin (10 * (n / 20)),
      seqX u1 ω2 ω3 (block1Equiv u1 j).1 =
        fX (decide (j ∈ ω2.2.1)) (decide (j ∈ ω3.2.1)) := by
    intro j
    unfold seqX seqU2 seqU3
    have hmem : (block1Equiv u1 j).1 ∈ u1.1 := (block1Equiv u1 j).2
    simp only [hmem, ↓reduceDIte]
    have heq : (block1Equiv u1).symm ⟨(block1Equiv u1 j).1, hmem⟩ = j := by
      have : (⟨(block1Equiv u1 j).1, hmem⟩ : { i : Fin n // i ∈ u1.1 }) = block1Equiv u1 j :=
        Subtype.ext rfl
      rw [this, Equiv.symm_apply_apply]
    rw [heq]
  have h0_1 : Finset.univ.filter (fun j => seqX u1 ω2 ω3 (block0Equiv u1 j).1 = 1) = ω3.1.1 := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hb0_val]
    by_cases h2 : j ∈ ω2.1.1 <;> by_cases h3 : j ∈ ω3.1.1
    · exact absurd h3 (Finset.disjoint_left.mp hm.1 h2)
    · simp [h2, h3, fX]
    · simp [h2, h3, fX]
    · simp [h2, h3, fX]
  have h0_2 : Finset.univ.filter (fun j => seqX u1 ω2 ω3 (block0Equiv u1 j).1 = 2) = ω2.1.1 := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hb0_val]
    by_cases h2 : j ∈ ω2.1.1 <;> by_cases h3 : j ∈ ω3.1.1
    · exact absurd h3 (Finset.disjoint_left.mp hm.1 h2)
    · simp [h2, h3, fX]
    · simp [h2, h3, fX]
    · simp [h2, h3, fX]
  have h0_0 : Finset.univ.filter (fun j => seqX u1 ω2 ω3 (block0Equiv u1 j).1 = 0) =
      Finset.univ \ (ω2.1.1 ∪ ω3.1.1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hb0_val,
      Finset.mem_sdiff, Finset.mem_union]
    by_cases h2 : j ∈ ω2.1.1 <;> by_cases h3 : j ∈ ω3.1.1
    · exact absurd h3 (Finset.disjoint_left.mp hm.1 h2)
    · simp [h2, h3, fX]
    · simp [h2, h3, fX]
    · simp [h2, h3, fX]
  have h1_1 : Finset.univ.filter (fun j => seqX u1 ω2 ω3 (block1Equiv u1 j).1 = 1) = ω3.2.1 := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hb1_val]
    by_cases h2 : j ∈ ω2.2.1 <;> by_cases h3 : j ∈ ω3.2.1
    · exact absurd h3 (Finset.disjoint_left.mp hm.2 h2)
    · simp [h2, h3, fX]
    · simp [h2, h3, fX]
    · simp [h2, h3, fX]
  have h1_2 : Finset.univ.filter (fun j => seqX u1 ω2 ω3 (block1Equiv u1 j).1 = 2) = ω2.2.1 := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hb1_val]
    by_cases h2 : j ∈ ω2.2.1 <;> by_cases h3 : j ∈ ω3.2.1
    · exact absurd h3 (Finset.disjoint_left.mp hm.2 h2)
    · simp [h2, h3, fX]
    · simp [h2, h3, fX]
    · simp [h2, h3, fX]
  have h1_0 : Finset.univ.filter (fun j => seqX u1 ω2 ω3 (block1Equiv u1 j).1 = 0) =
      Finset.univ \ (ω2.2.1 ∪ ω3.2.1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hb1_val,
      Finset.mem_sdiff, Finset.mem_union]
    by_cases h2 : j ∈ ω2.2.1 <;> by_cases h3 : j ∈ ω3.2.1
    · exact absurd h3 (Finset.disjoint_left.mp hm.2 h2)
    · simp [h2, h3, fX]
    · simp [h2, h3, fX]
    · simp [h2, h3, fX]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0_0, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hm.1, ω2.1.2, ω3.1.2]; omega
  · rw [h0_1]; exact ω3.1.2
  · rw [h0_2]; exact ω2.1.2
  · rw [h1_0, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hm.2, ω2.2.2, ω3.2.2]; omega
  · rw [h1_1]; exact ω3.2.2
  · rw [h1_2]; exact ω2.2.2

/-- Splitting a sum over `Fin n` into Block 0 (`block0Equiv u1`) and Block 1 (`block1Equiv u1`). -/
@[capacity_api]
lemma sum_split_blocks {n : ℕ} (u1 : Ω1 n) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i =
      (∑ j : Fin (10 * (n / 20) + n % 20), f (block0Equiv u1 j).1) +
      (∑ j : Fin (10 * (n / 20)), f (block1Equiv u1 j).1) := by
  let e : Fin (10 * (n / 20) + n % 20) ⊕ Fin (10 * (n / 20)) ≃ Fin n :=
    { toFun := fun s => Sum.elim (fun j => (block0Equiv u1 j).1) (fun j => (block1Equiv u1 j).1) s
      invFun := fun i =>
        if h : i ∈ u1.1 then Sum.inr ((block1Equiv u1).symm ⟨i, h⟩)
        else Sum.inl ((block0Equiv u1).symm ⟨i, h⟩)
      left_inv := fun s => by
        cases s with
        | inl j =>
          have hnot : (block0Equiv u1 j).1 ∉ u1.1 := (block0Equiv u1 j).2
          simp only [Sum.elim_inl, hnot, ↓reduceDIte]
          congr 1
          have : (⟨(block0Equiv u1 j).1, hnot⟩ : { i : Fin n // i ∉ u1.1 }) = block0Equiv u1 j :=
            Subtype.ext rfl
          rw [this, Equiv.symm_apply_apply]
        | inr j =>
          have hmem : (block1Equiv u1 j).1 ∈ u1.1 := (block1Equiv u1 j).2
          simp only [Sum.elim_inr, hmem, ↓reduceDIte]
          congr 1
          have : (⟨(block1Equiv u1 j).1, hmem⟩ : { i : Fin n // i ∈ u1.1 }) = block1Equiv u1 j :=
            Subtype.ext rfl
          rw [this, Equiv.symm_apply_apply]
      right_inv := fun i => by
        by_cases h : i ∈ u1.1
        · simp [h]
        · simp [h] }
  rw [← Fintype.sum_equiv e (fun s => f (e s)) f (fun _ => rfl), Fintype.sum_sum_type]
  rfl

/-- Splitting a product over `E : Finset (Fin n)` into Block 0 and Block 1. -/
@[capacity_api]
lemma prod_split_blocks {n : ℕ} (u1 : Ω1 n) (E : Finset (Fin n)) (f : Fin n → ℝ) :
    ∏ i ∈ E, f i =
      (∏ j ∈ Finset.univ.filter (fun j : Fin (10 * (n / 20) + n % 20) =>
          (block0Equiv u1 j).1 ∈ E), f (block0Equiv u1 j).1) *
      (∏ j ∈ Finset.univ.filter (fun j : Fin (10 * (n / 20)) =>
          (block1Equiv u1 j).1 ∈ E), f (block1Equiv u1 j).1) := by
  have hdisj : Disjoint (E.filter (fun i => i ∉ u1.1)) (E.filter (fun i => i ∈ u1.1)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : E.filter (fun i => i ∉ u1.1) ∪ E.filter (fun i => i ∈ u1.1) = E := by
    ext i; by_cases h : i ∈ u1.1 <;> simp [h]
  conv_lhs => rw [← hunion]
  rw [Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_bij (fun i hi => (block0Equiv u1).symm ⟨i, (Finset.mem_filter.mp hi).2⟩)
      ?_ ?_ ?_ ?_
    · intro i hi; simp [Finset.mem_filter.mp hi]
    · intro i₁ _ i₂ _ h; simpa using congrArg (fun j => (block0Equiv u1 j).1) h
    · intro j hj
      refine ⟨(block0Equiv u1 j).1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, (block0Equiv u1 j).2⟩, by simp⟩
    · intro i hi; simp
  · refine Finset.prod_bij (fun i hi => (block1Equiv u1).symm ⟨i, (Finset.mem_filter.mp hi).2⟩)
      ?_ ?_ ?_ ?_
    · intro i hi; simp [Finset.mem_filter.mp hi]
    · intro i₁ _ i₂ _ h; simpa using congrArg (fun j => (block1Equiv u1 j).1) h
    · intro j hj
      refine ⟨(block1Equiv u1 j).1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, (block1Equiv u1 j).2⟩, by simp⟩
    · intro i hi; simp

/-- Global symbol counts of `seqX u1 ω2 ω3` on `Fin n`. -/
@[capacity_api]
lemma seqX_global_counts {n : ℕ} (u1 : Ω1 n) {ω2 : Ω2 n} {ω3 : Ω3 n}
    (hm : matchRel n ω2 ω3) :
    (Finset.univ.filter (fun i : Fin n => seqX u1 ω2 ω3 i = 0)).card = 6 * (n / 20) + n % 20 ∧
    (Finset.univ.filter (fun i : Fin n => seqX u1 ω2 ω3 i = 1)).card = 7 * (n / 20) ∧
    (Finset.univ.filter (fun i : Fin n => seqX u1 ω2 ω3 i = 2)).card = 7 * (n / 20) := by
  obtain ⟨c00, c01, c02, c10, c11, c12⟩ := seqX_block_counts u1 hm
  have hcnt : ∀ a : Fin 3,
      ((Finset.univ.filter (fun i : Fin n => seqX u1 ω2 ω3 i = a)).card : ℝ) =
      ((Finset.univ.filter (fun j : Fin (10 * (n / 20) + n % 20) =>
          seqX u1 ω2 ω3 (block0Equiv u1 j).1 = a)).card : ℝ) +
      ((Finset.univ.filter (fun j : Fin (10 * (n / 20)) =>
          seqX u1 ω2 ω3 (block1Equiv u1 j).1 = a)).card : ℝ) := by
    intro a
    have hs := sum_split_blocks u1 (fun i => if seqX u1 ω2 ω3 i = a then (1 : ℝ) else 0)
    simpa only [Finset.sum_boole] using hs
  refine ⟨?_, ?_, ?_⟩
  · have h : ((Finset.univ.filter (fun i : Fin n => seqX u1 ω2 ω3 i = 0)).card : ℝ) =
        ((6 * (n / 20) + n % 20 : ℕ) : ℝ) := by rw [hcnt 0, c00, c10]; push_cast; ring
    exact_mod_cast h
  · have h : ((Finset.univ.filter (fun i : Fin n => seqX u1 ω2 ω3 i = 1)).card : ℝ) =
        ((7 * (n / 20) : ℕ) : ℝ) := by rw [hcnt 1, c01, c11]; push_cast; ring
    exact_mod_cast h
  · have h : ((Finset.univ.filter (fun i : Fin n => seqX u1 ω2 ω3 i = 2)).card : ℝ) =
        ((7 * (n / 20) : ℕ) : ℝ) := by rw [hcnt 2, c02, c12]; push_cast; ring
    exact_mod_cast h

/-- A uniformly sampled position of each matching word has the joint witness type. -/
@[capacity_api]
theorem empiricalType_cloud_seqX {n : ℕ} (hn : 0 < n) (u : Ω1 n) {v : Ω2 n} {w : Ω3 n}
    (h : matchRel n v w) :
    empiricalType hn (fun i ↦ (decide (i ∈ u.val), seqX u v w i)) = witnessType hn := by
  obtain ⟨h00, h01, h02, h10, h11, h12⟩ := seqX_block_counts u h
  ext ⟨b, a⟩
  rw [empiricalType_apply, typeCount_eq_card]
  have split := sum_split_blocks u fun i ↦
    if (decide (i ∈ u.val), seqX u v w i) = (b, a) then (1 : ℝ) else 0
  rw [Finset.sum_boole] at split
  rw [split]
  change _ = ((if b then ![3 * (n / 20), 6 * (n / 20), n / 20] a
    else ![3 * (n / 20) + n % 20, n / 20, 6 * (n / 20)] a : ℕ) : ℝ) / n
  cases b <;> fin_cases a <;>
    simp [(block0Equiv u _).2, (block1Equiv u _).2, Finset.sum_boole,
      h00, h01, h02, h10, h11, h12]

/-- Every matching input word has the input marginal of the joint witness type. -/
@[capacity_api]
theorem empiricalType_seqX {n : ℕ} (hn : 0 < n) (u : Ω1 n) {v : Ω2 n} {w : Ω3 n}
    (h : matchRel n v w) :
    empiricalType hn (seqX u v w) = (witnessType hn).map Prod.snd := by
  have hm := congrArg (fun p : FiniteDistribution (Bool × Fin 3) ↦ p.map Prod.snd)
    (empiricalType_cloud_seqX hn u h)
  simp only [empiricalType, FiniteDistribution.map_map, Function.comp_def] at hm ⊢
  convert hm using 1
  congr 1
  exact Subsingleton.elim _ _

/-- The inputs on each cloud block have the corresponding conditional row of the joint type. -/
@[capacity_api]
theorem empiricalType_seqX_blocks {n : ℕ} (hn : 20 ≤ n) (u : Ω1 n) {v : Ω2 n} {w : Ω3 n}
    (h : matchRel n v w) :
    empiricalType (by omega) (fun j ↦ seqX u v w (block0Equiv u j).1) =
        (witnessType (show 0 < n by omega)).conditionalRows false ∧
      empiricalType (by omega) (fun j ↦ seqX u v w (block1Equiv u j).1) =
        (witnessType (show 0 < n by omega)).conditionalRows true := by
  obtain ⟨h00, h01, h02, h10, h11, h12⟩ := seqX_block_counts u h
  constructor
  · ext a
    rw [empiricalType_apply, typeCount_eq_card, witnessFalseRow_apply]
    fin_cases a <;> simp [h00, h01, h02]
  · ext a
    rw [empiricalType_apply, typeCount_eq_card, witnessTrueRow_apply hn]
    have hk : (0 : ℝ) < (n / 20 : ℕ) := Nat.cast_pos.mpr (by omega)
    fin_cases a <;> simp [h10, h11, h12] <;> field_simp

/-! ### 4. Weight Bounds (`0 ≤ w_i ≤ 4`), Exact Total Sums, and Simultaneous Chebyshev Tail -/

private lemma wEv1_bounds {n : ℕ} (hn : 80 ≤ n) (u1 : Ω1 n) (ω2 : Ω2 n) (ω3 : Ω3 n) (i : Fin n) :
    0 ≤ wEv1 n u1 ω2 ω3 i ∧ wEv1 n u1 ω2 ω3 i ≤ 4 := by
  unfold wEv1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  generalize seqX u1 ω2 ω3 i = a
  refine neg_log2_bounds ?_ (FiniteDistribution.probability_le_one _ a)
  rw [witnessInput_apply, div_le_div_iff₀ (by norm_num) hn_pos]
  fin_cases a <;> dsimp <;> exact_mod_cast (by omega : 1 * n ≤ _ * 16)

private lemma wEv2_bounds {n : ℕ} (hn : 80 ≤ n) (u1 : Ω1 n) (ω2 : Ω2 n) (ω3 : Ω3 n) (i : Fin n) :
    0 ≤ wEv2 n u1 ω2 ω3 i ∧ wEv2 n u1 ω2 ω3 i ≤ 4 := by
  unfold wEv2
  generalize seqX u1 ω2 ω3 i = a
  refine neg_log2_bounds ?_ (FiniteDistribution.probability_le_one _ a)
  by_cases hi : i ∈ u1.1
  · simp only [hi, decide_true, witnessTrueRow_apply (show 20 ≤ n by omega)]
    fin_cases a <;> norm_num
  · simp only [hi, decide_false, witnessFalseRow_apply]
    have hd : (0 : ℝ) < ((10 * (n / 20) + n % 20 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ (by norm_num) hd]
    fin_cases a <;> dsimp <;>
      exact_mod_cast (by omega : 1 * (10 * (n / 20) + n % 20) ≤ _ * 16)

private lemma wEv3_bounds {n : ℕ} (hn : 80 ≤ n) (u1 : Ω1 n) (ω2 : Ω2 n) (ω3 : Ω3 n) (i : Fin n) :
    0 ≤ wEv3 n u1 ω2 ω3 i ∧ wEv3 n u1 ω2 ω3 i ≤ 4 := by
  unfold wEv3
  split_ifs
  · exact ⟨le_rfl, by norm_num⟩
  · exact neg_log2_bounds (by norm_num) (by norm_num)
  · exact neg_log2_bounds (by norm_num) (by norm_num)
  · have hd : (0 : ℝ) < ((4 * (n / 20) + n % 20 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    refine neg_log2_bounds ?_ ?_
    · rw [div_le_div_iff₀ (by norm_num) hd]
      exact_mod_cast (show 1 * (4 * (n / 20) + n % 20) ≤ (n / 20) * 16 by omega)
    · rw [div_le_one hd]; exact_mod_cast (show n / 20 ≤ 4 * (n / 20) + n % 20 by omega)
  · have hd : (0 : ℝ) < ((4 * (n / 20) + n % 20 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    refine neg_log2_bounds ?_ ?_
    · rw [div_le_div_iff₀ (by norm_num) hd]
      exact_mod_cast (show 1 * (4 * (n / 20) + n % 20) ≤ (3 * (n / 20) + n % 20) * 16 by omega)
    · rw [div_le_one hd]; exact_mod_cast (show 3 * (n / 20) + n % 20 ≤ 4 * (n / 20) + n % 20 by omega)

private lemma wEv4_bounds {n : ℕ} (hn : 80 ≤ n) (u1 : Ω1 n) (ω2 : Ω2 n) (ω3 : Ω3 n) (i : Fin n) :
    0 ≤ wEv4 n u1 ω2 ω3 i ∧ wEv4 n u1 ω2 ω3 i ≤ 4 := by
  unfold wEv4
  split_ifs
  · exact ⟨le_rfl, by norm_num⟩
  · exact neg_log2_bounds (by norm_num) (by norm_num)
  · exact neg_log2_bounds (by norm_num) (by norm_num)
  · have hd : (0 : ℝ) < ((9 * (n / 20) + n % 20 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    refine neg_log2_bounds ?_ ?_
    · rw [div_le_div_iff₀ (by norm_num) hd]
      exact_mod_cast (show 1 * (9 * (n / 20) + n % 20) ≤ (6 * (n / 20)) * 16 by omega)
    · rw [div_le_one hd]; exact_mod_cast (show 6 * (n / 20) ≤ 9 * (n / 20) + n % 20 by omega)
  · have hd : (0 : ℝ) < ((9 * (n / 20) + n % 20 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    refine neg_log2_bounds ?_ ?_
    · rw [div_le_div_iff₀ (by norm_num) hd]
      exact_mod_cast (show 1 * (9 * (n / 20) + n % 20) ≤ (3 * (n / 20) + n % 20) * 16 by omega)
    · rw [div_le_one hd]; exact_mod_cast (show 3 * (n / 20) + n % 20 ≤ 9 * (n / 20) + n % 20 by omega)

private lemma sum_wEv1 {n : ℕ} (hn : 80 ≤ n) (u1 : Ω1 n) {ω2 : Ω2 n} {ω3 : Ω3 n}
    (hm : matchRel n ω2 ω3) :
    ∑ i : Fin n, wEv1 n u1 ω2 ω3 i = (n : ℝ) * HX_n n := by
  have hn0 : 0 < n := by omega
  rw [HX_n, dif_pos hn0]
  exact sum_neg_logb_of_empiricalType_eq hn0 (empiricalType_seqX hn0 u1 hm)

private lemma sum_wEv2 {n : ℕ} (hn : 80 ≤ n) (u1 : Ω1 n) {ω2 : Ω2 n} {ω3 : Ω3 n}
    (hm : matchRel n ω2 ω3) :
    ∑ i : Fin n, wEv2 n u1 ω2 ω3 i = (n : ℝ) * HXgU1_n n := by
  have hn0 : 0 < n := by omega
  obtain ⟨h0, h1⟩ := empiricalType_seqX_blocks (by omega : 20 ≤ n) u1 hm
  have hb0 := sum_neg_logb_of_empiricalType_eq _ h0
  have hb1 := sum_neg_logb_of_empiricalType_eq _ h1
  rw [sum_split_blocks u1, HXgU1_n, dif_pos hn0, FiniteInformation.conditionalEntropy_snd_fst,
    Fintype.sum_bool]
  simp only [wEv2, (block0Equiv u1 _).2, (block1Equiv u1 _).2, decide_true, decide_false]
  rw [hb0, hb1, witnessCloud_apply, witnessCloud_apply]
  simp only [Bool.false_eq_true, ↓reduceIte]
  field_simp [(Nat.cast_pos.mpr hn0).ne']
  ring

private lemma sum_wEv3 {n : ℕ} (hn : 80 ≤ n) (u1 : Ω1 n) {ω2 : Ω2 n} {ω3 : Ω3 n}
    (hm : matchRel n ω2 ω3) :
    ∑ i : Fin n, wEv3 n u1 ω2 ω3 i = (n : ℝ) * HU3gU12_n n := by
  obtain ⟨c00, c01, c02, c10, c11, c12⟩ := seqX_block_counts u1 hm
  rw [sum_split_blocks u1]
  have hb0 : ∑ j : Fin (10 * (n / 20) + n % 20), wEv3 n u1 ω2 ω3 (block0Equiv u1 j).1 =
      ((4 * (n / 20) + n % 20 : ℕ) : ℝ) *
        h₂ (((n / 20 : ℕ) : ℝ) / ((4 * (n / 20) + n % 20 : ℕ) : ℝ)) := by
    let p0 : ℝ := ((n / 20 : ℕ) : ℝ) / ((4 * (n / 20) + n % 20 : ℕ) : ℝ)
    let q0 : ℝ := ((3 * (n / 20) + n % 20 : ℕ) : ℝ) / ((4 * (n / 20) + n % 20 : ℕ) : ℝ)
    have hval : ∀ j : Fin (10 * (n / 20) + n % 20),
        wEv3 n u1 ω2 ω3 (block0Equiv u1 j).1 =
          match seqX u1 ω2 ω3 (block0Equiv u1 j).1 with
          | 0 => -Real.logb 2 q0
          | 1 => -Real.logb 2 p0
          | 2 => 0 := by
      intro j
      unfold wEv3 seqX
      have hnot : (block0Equiv u1 j).1 ∉ u1.1 := (block0Equiv u1 j).2
      have hnb := seqU2_seqU3_not_both_true u1 hm (block0Equiv u1 j).1
      cases h2 : seqU2 u1 ω2 (block0Equiv u1 j).1 <;> cases h3 : seqU3 u1 ω3 (block0Equiv u1 j).1
      · simp [hnot, fX, q0]
      · simp [hnot, fX, p0]
      · simp [fX]
      · exact absurd ⟨h2, h3⟩ hnb
    simp_rw [hval]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin (10 * (n / 20) + n % 20))))
      (t := (Finset.univ : Finset (Fin 3)))
      (g := fun j => seqX u1 ω2 ω3 (block0Equiv u1 j).1) (fun _ _ => Finset.mem_univ _)
      (fun j => match seqX u1 ω2 ω3 (block0Equiv u1 j).1 with | 0 => -Real.logb 2 q0 | 1 => -Real.logb 2 p0 | 2 => 0)
    rw [← hfib, Fin.sum_univ_three]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j => seqX u1 ω2 ω3 (block0Equiv u1 j).1 = 0),
        (match seqX u1 ω2 ω3 (block0Equiv u1 j).1 with | 0 => -Real.logb 2 q0 | 1 => -Real.logb 2 p0 | 2 => 0) =
        ((3 * (n / 20) + n % 20 : ℕ) : ℝ) * (-Real.logb 2 q0) := by
      rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]),
        Finset.sum_const, nsmul_eq_mul, c00]
    have h1 : ∑ j ∈ Finset.univ.filter (fun j => seqX u1 ω2 ω3 (block0Equiv u1 j).1 = 1),
        (match seqX u1 ω2 ω3 (block0Equiv u1 j).1 with | 0 => -Real.logb 2 q0 | 1 => -Real.logb 2 p0 | 2 => 0) =
        ((n / 20 : ℕ) : ℝ) * (-Real.logb 2 p0) := by
      rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]),
        Finset.sum_const, nsmul_eq_mul, c01]
    have h2 : ∑ j ∈ Finset.univ.filter (fun j => seqX u1 ω2 ω3 (block0Equiv u1 j).1 = 2),
        (match seqX u1 ω2 ω3 (block0Equiv u1 j).1 with | 0 => -Real.logb 2 q0 | 1 => -Real.logb 2 p0 | 2 => 0) = 0 := by
      rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]), Finset.sum_const_zero]
    rw [h0, h1, h2, add_zero]
    have hd : (0 : ℝ) < ((4 * (n / 20) + n % 20 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1mp : 1 - p0 = q0 := by
      dsimp only [p0, q0]; field_simp [hd.ne']; push_cast; ring
    change _ = _ * h₂ p0
    simp only [binEntropy_bits_eq_sum, h1mp]
    dsimp only [p0, q0]; field_simp [hd.ne']; ring
  have hb1 : ∑ j : Fin (10 * (n / 20)), wEv3 n u1 ω2 ω3 (block1Equiv u1 j).1 =
      ((9 * (n / 20) : ℕ) : ℝ) * h₂ (6 / 9) := by
    have hval : ∀ j : Fin (10 * (n / 20)),
        wEv3 n u1 ω2 ω3 (block1Equiv u1 j).1 =
          match seqX u1 ω2 ω3 (block1Equiv u1 j).1 with
          | 0 => -Real.logb 2 (3 / 9 : ℝ)
          | 1 => -Real.logb 2 (6 / 9 : ℝ)
          | 2 => 0 := by
      intro j
      unfold wEv3 seqX
      have hmem : (block1Equiv u1 j).1 ∈ u1.1 := (block1Equiv u1 j).2
      have hnb := seqU2_seqU3_not_both_true u1 hm (block1Equiv u1 j).1
      cases h2 : seqU2 u1 ω2 (block1Equiv u1 j).1 <;> cases h3 : seqU3 u1 ω3 (block1Equiv u1 j).1
      · simp [hmem, fX]
      · simp [hmem, fX]
      · simp [fX]
      · exact absurd ⟨h2, h3⟩ hnb
    simp_rw [hval]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin (10 * (n / 20)))))
      (t := (Finset.univ : Finset (Fin 3)))
      (g := fun j => seqX u1 ω2 ω3 (block1Equiv u1 j).1) (fun _ _ => Finset.mem_univ _)
      (fun j => match seqX u1 ω2 ω3 (block1Equiv u1 j).1 with | 0 => -Real.logb 2 (3 / 9) | 1 => -Real.logb 2 (6 / 9) | 2 => 0)
    rw [← hfib, Fin.sum_univ_three]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j => seqX u1 ω2 ω3 (block1Equiv u1 j).1 = 0),
        (match seqX u1 ω2 ω3 (block1Equiv u1 j).1 with | 0 => -Real.logb 2 (3 / 9 : ℝ) | 1 => -Real.logb 2 (6 / 9) | 2 => 0) =
        ((3 * (n / 20) : ℕ) : ℝ) * (-Real.logb 2 (3 / 9 : ℝ)) := by
      rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]),
        Finset.sum_const, nsmul_eq_mul, c10]
    have h1 : ∑ j ∈ Finset.univ.filter (fun j => seqX u1 ω2 ω3 (block1Equiv u1 j).1 = 1),
        (match seqX u1 ω2 ω3 (block1Equiv u1 j).1 with | 0 => -Real.logb 2 (3 / 9 : ℝ) | 1 => -Real.logb 2 (6 / 9) | 2 => 0) =
        ((6 * (n / 20) : ℕ) : ℝ) * (-Real.logb 2 (6 / 9 : ℝ)) := by
      rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]),
        Finset.sum_const, nsmul_eq_mul, c11]
    have h2 : ∑ j ∈ Finset.univ.filter (fun j => seqX u1 ω2 ω3 (block1Equiv u1 j).1 = 2),
        (match seqX u1 ω2 ω3 (block1Equiv u1 j).1 with | 0 => -Real.logb 2 (3 / 9 : ℝ) | 1 => -Real.logb 2 (6 / 9) | 2 => 0) = 0 := by
      rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]), Finset.sum_const_zero]
    rw [h0, h1, h2, add_zero]
    simp only [binEntropy_bits_eq_sum]; norm_num; ring
  rw [hb0, hb1]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [HU3gU12_n_eq n]; field_simp [hn_pos.ne']

private lemma sum_wEv4 {n : ℕ} (hn : 80 ≤ n) (u1 : Ω1 n) {ω2 : Ω2 n} {ω3 : Ω3 n}
    (hm : matchRel n ω2 ω3) :
    ∑ i : Fin n, wEv4 n u1 ω2 ω3 i = (n : ℝ) * HU2gU13_n n := by
  obtain ⟨c00, c01, c02, c10, c11, c12⟩ := seqX_block_counts u1 hm
  rw [sum_split_blocks u1]
  have hb0 : ∑ j : Fin (10 * (n / 20) + n % 20), wEv4 n u1 ω2 ω3 (block0Equiv u1 j).1 =
      ((9 * (n / 20) + n % 20 : ℕ) : ℝ) *
        h₂ (((6 * (n / 20) : ℕ) : ℝ) / ((9 * (n / 20) + n % 20 : ℕ) : ℝ)) := by
    let p0 : ℝ := ((6 * (n / 20) : ℕ) : ℝ) / ((9 * (n / 20) + n % 20 : ℕ) : ℝ)
    let q0 : ℝ := ((3 * (n / 20) + n % 20 : ℕ) : ℝ) / ((9 * (n / 20) + n % 20 : ℕ) : ℝ)
    have hval : ∀ j : Fin (10 * (n / 20) + n % 20),
        wEv4 n u1 ω2 ω3 (block0Equiv u1 j).1 =
          match seqX u1 ω2 ω3 (block0Equiv u1 j).1 with
          | 0 => -Real.logb 2 q0
          | 1 => 0
          | 2 => -Real.logb 2 p0 := by
      intro j
      unfold wEv4 seqX
      have hnot : (block0Equiv u1 j).1 ∉ u1.1 := (block0Equiv u1 j).2
      have hnb := seqU2_seqU3_not_both_true u1 hm (block0Equiv u1 j).1
      cases h2 : seqU2 u1 ω2 (block0Equiv u1 j).1 <;> cases h3 : seqU3 u1 ω3 (block0Equiv u1 j).1
      · simp [hnot, fX, q0]
      · simp [fX]
      · simp [hnot, fX, p0]
      · exact absurd ⟨h2, h3⟩ hnb
    simp_rw [hval]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin (10 * (n / 20) + n % 20))))
      (t := (Finset.univ : Finset (Fin 3)))
      (g := fun j => seqX u1 ω2 ω3 (block0Equiv u1 j).1) (fun _ _ => Finset.mem_univ _)
      (fun j => match seqX u1 ω2 ω3 (block0Equiv u1 j).1 with | 0 => -Real.logb 2 q0 | 1 => 0 | 2 => -Real.logb 2 p0)
    rw [← hfib, Fin.sum_univ_three]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j => seqX u1 ω2 ω3 (block0Equiv u1 j).1 = 0),
        (match seqX u1 ω2 ω3 (block0Equiv u1 j).1 with | 0 => -Real.logb 2 q0 | 1 => 0 | 2 => -Real.logb 2 p0) =
        ((3 * (n / 20) + n % 20 : ℕ) : ℝ) * (-Real.logb 2 q0) := by
      rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]),
        Finset.sum_const, nsmul_eq_mul, c00]
    have h1 : ∑ j ∈ Finset.univ.filter (fun j => seqX u1 ω2 ω3 (block0Equiv u1 j).1 = 1),
        (match seqX u1 ω2 ω3 (block0Equiv u1 j).1 with | 0 => -Real.logb 2 q0 | 1 => 0 | 2 => -Real.logb 2 p0) = 0 := by
      rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]), Finset.sum_const_zero]
    have h2 : ∑ j ∈ Finset.univ.filter (fun j => seqX u1 ω2 ω3 (block0Equiv u1 j).1 = 2),
        (match seqX u1 ω2 ω3 (block0Equiv u1 j).1 with | 0 => -Real.logb 2 q0 | 1 => 0 | 2 => -Real.logb 2 p0) =
        ((6 * (n / 20) : ℕ) : ℝ) * (-Real.logb 2 p0) := by
      rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]),
        Finset.sum_const, nsmul_eq_mul, c02]
    rw [h0, h1, h2, add_zero]
    have hd : (0 : ℝ) < ((9 * (n / 20) + n % 20 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1mp : 1 - p0 = q0 := by
      dsimp only [p0, q0]; field_simp [hd.ne']; push_cast; ring
    change _ = _ * h₂ p0
    simp only [binEntropy_bits_eq_sum, h1mp]
    dsimp only [p0, q0]; field_simp [hd.ne']; ring
  have hb1 : ∑ j : Fin (10 * (n / 20)), wEv4 n u1 ω2 ω3 (block1Equiv u1 j).1 =
      ((4 * (n / 20) : ℕ) : ℝ) * h₂ (1 / 4) := by
    have hval : ∀ j : Fin (10 * (n / 20)),
        wEv4 n u1 ω2 ω3 (block1Equiv u1 j).1 =
          match seqX u1 ω2 ω3 (block1Equiv u1 j).1 with
          | 0 => -Real.logb 2 (3 / 4 : ℝ)
          | 1 => 0
          | 2 => -Real.logb 2 (1 / 4 : ℝ) := by
      intro j
      unfold wEv4 seqX
      have hmem : (block1Equiv u1 j).1 ∈ u1.1 := (block1Equiv u1 j).2
      have hnb := seqU2_seqU3_not_both_true u1 hm (block1Equiv u1 j).1
      cases h2 : seqU2 u1 ω2 (block1Equiv u1 j).1 <;> cases h3 : seqU3 u1 ω3 (block1Equiv u1 j).1
      · simp [hmem, fX]
      · simp [fX]
      · simp [hmem, fX]
      · exact absurd ⟨h2, h3⟩ hnb
    simp_rw [hval]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin (10 * (n / 20)))))
      (t := (Finset.univ : Finset (Fin 3)))
      (g := fun j => seqX u1 ω2 ω3 (block1Equiv u1 j).1) (fun _ _ => Finset.mem_univ _)
      (fun j => match seqX u1 ω2 ω3 (block1Equiv u1 j).1 with | 0 => -Real.logb 2 (3 / 4) | 1 => 0 | 2 => -Real.logb 2 (1 / 4))
    rw [← hfib, Fin.sum_univ_three]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j => seqX u1 ω2 ω3 (block1Equiv u1 j).1 = 0),
        (match seqX u1 ω2 ω3 (block1Equiv u1 j).1 with | 0 => -Real.logb 2 (3 / 4 : ℝ) | 1 => 0 | 2 => -Real.logb 2 (1 / 4) ) =
        ((3 * (n / 20) : ℕ) : ℝ) * (-Real.logb 2 (3 / 4 : ℝ)) := by
      rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]),
        Finset.sum_const, nsmul_eq_mul, c10]
    have h1 : ∑ j ∈ Finset.univ.filter (fun j => seqX u1 ω2 ω3 (block1Equiv u1 j).1 = 1),
        (match seqX u1 ω2 ω3 (block1Equiv u1 j).1 with | 0 => -Real.logb 2 (3 / 4 : ℝ) | 1 => 0 | 2 => -Real.logb 2 (1 / 4)) = 0 := by
      rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]), Finset.sum_const_zero]
    have h2 : ∑ j ∈ Finset.univ.filter (fun j => seqX u1 ω2 ω3 (block1Equiv u1 j).1 = 2),
        (match seqX u1 ω2 ω3 (block1Equiv u1 j).1 with | 0 => -Real.logb 2 (3 / 4 : ℝ) | 1 => 0 | 2 => -Real.logb 2 (1 / 4)) =
        ((n / 20 : ℕ) : ℝ) * (-Real.logb 2 (1 / 4 : ℝ)) := by
      rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]),
        Finset.sum_const, nsmul_eq_mul, c12]
    rw [h0, h1, h2, add_zero]
    simp only [binEntropy_bits_eq_sum]; norm_num; ring
  rw [hb0, hb1]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [HU2gU13_n_eq n]; field_simp [hn_pos.ne']

/-- **Simultaneous Good-Erasure Chebyshev Tail**:
    for ANY fixed transmitted matching triple `(u1, ω2, ω3)` (`n ≥ 80`, `δ > 0`),
    `Pr_E(¬ isGoodErasure n δ u1 ω2 ω3 E) ≤ 64 / (n * δ^2)`. -/
@[capacity_api]
theorem bad_erasure_prob_le {n : ℕ} (hn : 80 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (u1 : Ω1 n) (ω2 : Ω2 n) (ω3 : Ω3 n) (hm : matchRel n ω2 ω3) :
    ∑ E : Finset (Fin n), erasurePattern n E * (if isGoodErasure n δ u1 ω2 ω3 E then (0 : ℝ) else 1) ≤
      64 / ((n : ℝ) * δ ^ 2) := by
  have hn0 : 0 < n := by omega
  have t1 := erasure_chebyshev_tail hn0 (wEv1 n u1 ω2 ω3)
    (fun i => (wEv1_bounds hn u1 ω2 ω3 i).1) (fun i => (wEv1_bounds hn u1 ω2 ω3 i).2) hδ
  have t2 := erasure_chebyshev_tail hn0 (wEv2 n u1 ω2 ω3)
    (fun i => (wEv2_bounds hn u1 ω2 ω3 i).1) (fun i => (wEv2_bounds hn u1 ω2 ω3 i).2) hδ
  have t3 := erasure_chebyshev_tail hn0 (wEv3 n u1 ω2 ω3)
    (fun i => (wEv3_bounds hn u1 ω2 ω3 i).1) (fun i => (wEv3_bounds hn u1 ω2 ω3 i).2) hδ
  have t4 := erasure_chebyshev_tail hn0 (wEv4 n u1 ω2 ω3)
    (fun i => (wEv4_bounds hn u1 ω2 ω3 i).1) (fun i => (wEv4_bounds hn u1 ω2 ω3 i).2) hδ
  rw [sum_wEv1 hn u1 hm] at t1
  rw [sum_wEv2 hn u1 hm] at t2
  rw [sum_wEv3 hn u1 hm] at t3
  rw [sum_wEv4 hn u1 hm] at t4
  have hpt : ∀ E : Finset (Fin n),
      erasurePattern n E * (if isGoodErasure n δ u1 ω2 ω3 E then (0 : ℝ) else 1) ≤
      erasurePattern n E * (if ∑ i ∈ E, wEv1 n u1 ω2 ω3 i < (15 / 16 : ℝ) * ((n : ℝ) * HX_n n) - (n : ℝ) * δ then 1 else 0) +
      erasurePattern n E * (if ∑ i ∈ E, wEv2 n u1 ω2 ω3 i < (15 / 16 : ℝ) * ((n : ℝ) * HXgU1_n n) - (n : ℝ) * δ then 1 else 0) +
      erasurePattern n E * (if ∑ i ∈ E, wEv3 n u1 ω2 ω3 i < (15 / 16 : ℝ) * ((n : ℝ) * HU3gU12_n n) - (n : ℝ) * δ then 1 else 0) +
      erasurePattern n E * (if ∑ i ∈ E, wEv4 n u1 ω2 ω3 i < (15 / 16 : ℝ) * ((n : ℝ) * HU2gU13_n n) - (n : ℝ) * δ then 1 else 0) := by
    intro E
    have hep := (erasurePattern n).probability_nonnegative E
    by_cases hg : isGoodErasure n δ u1 ω2 ω3 E
    · simp only [hg, ↓reduceIte, mul_zero]
      have hnn : ∀ P : Prop, [Decidable P] → (0 : ℝ) ≤ erasurePattern n E * (if P then 1 else 0) := by
        intro P _; split_ifs <;> linarith
      linarith [hnn (∑ i ∈ E, wEv1 n u1 ω2 ω3 i < (15 / 16 : ℝ) * ((n : ℝ) * HX_n n) - (n : ℝ) * δ),
        hnn (∑ i ∈ E, wEv2 n u1 ω2 ω3 i < (15 / 16 : ℝ) * ((n : ℝ) * HXgU1_n n) - (n : ℝ) * δ),
        hnn (∑ i ∈ E, wEv3 n u1 ω2 ω3 i < (15 / 16 : ℝ) * ((n : ℝ) * HU3gU12_n n) - (n : ℝ) * δ),
        hnn (∑ i ∈ E, wEv4 n u1 ω2 ω3 i < (15 / 16 : ℝ) * ((n : ℝ) * HU2gU13_n n) - (n : ℝ) * δ)]
    · simp only [hg, ↓reduceIte, mul_one]
      unfold isGoodErasure at hg
      push Not at hg
      have hcases :
          ∑ i ∈ E, wEv1 n u1 ω2 ω3 i < (15 / 16 : ℝ) * ((n : ℝ) * HX_n n) - (n : ℝ) * δ ∨
          ∑ i ∈ E, wEv2 n u1 ω2 ω3 i < (15 / 16 : ℝ) * ((n : ℝ) * HXgU1_n n) - (n : ℝ) * δ ∨
          ∑ i ∈ E, wEv3 n u1 ω2 ω3 i < (15 / 16 : ℝ) * ((n : ℝ) * HU3gU12_n n) - (n : ℝ) * δ ∨
          ∑ i ∈ E, wEv4 n u1 ω2 ω3 i < (15 / 16 : ℝ) * ((n : ℝ) * HU2gU13_n n) - (n : ℝ) * δ := by
        by_contra hno; push Not at hno
        exact not_lt.mpr hno.2.2.2 (hg hno.1 hno.2.1 hno.2.2.1)
      rcases hcases with h1 | h2 | h3 | h4 <;>
      · split_ifs <;> linarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset (Fin n)))) fun E _ => hpt E
  simp only [Finset.sum_add_distrib] at hsum
  have hrhs : (4 : ℝ) ^ 2 / ((n : ℝ) * δ ^ 2) + (4 : ℝ) ^ 2 / ((n : ℝ) * δ ^ 2) +
      (4 : ℝ) ^ 2 / ((n : ℝ) * δ ^ 2) + (4 : ℝ) ^ 2 / ((n : ℝ) * δ ^ 2) =
      64 / ((n : ℝ) * δ ^ 2) := by ring
  linarith

/-! ### 5. Exact Completion Bounds for Events 1, 2, 3b, and 4b on Good Erasure Patterns -/

set_option maxHeartbeats 600000 in
/-- Exact fiber cardinality over `x ∈ T_{PX_n}` in `{ (u1, ω2, ω3) | matchRel ω2 ω3 }`
    is constant (`C(6k+r, 3k) * C(7k, 6k) * C(7k, k)`), independent of `x`! -/
private lemma event1_fiber_card {n : ℕ} (x : Fin n → Fin 3)
    (hx0 : (Finset.univ.filter (fun i : Fin n => x i = 0)).card = 6 * (n / 20) + n % 20)
    (hx1 : (Finset.univ.filter (fun i : Fin n => x i = 1)).card = 7 * (n / 20))
    (hx2 : (Finset.univ.filter (fun i : Fin n => x i = 2)).card = 7 * (n / 20)) :
    (Finset.univ.filter (fun p : Ω1 n × Ω2 n × Ω3 n =>
        matchRel n p.2.1 p.2.2 ∧ seqX p.1 p.2.1 p.2.2 = x)).card =
      Nat.choose (6 * (n / 20) + n % 20) (3 * (n / 20)) *
      Nat.choose (7 * (n / 20)) (6 * (n / 20)) *
      Nat.choose (7 * (n / 20)) (n / 20) := by
  let S0 := Finset.univ.filter (fun i : Fin n => x i = 0)
  let S1 := Finset.univ.filter (fun i : Fin n => x i = 1)
  let S2 := Finset.univ.filter (fun i : Fin n => x i = 2)
  let T := (S0.powersetCard (3 * (n / 20)) ×ˢ S1.powersetCard (6 * (n / 20))) ×ˢ
    S2.powersetCard (n / 20)
  have hTcard : T.card =
      Nat.choose (6 * (n / 20) + n % 20) (3 * (n / 20)) *
      Nat.choose (7 * (n / 20)) (6 * (n / 20)) *
      Nat.choose (7 * (n / 20)) (n / 20) := by
    simp only [T, Finset.card_product, Finset.card_powersetCard, S0, S1, S2, hx0, hx1, hx2]
  rw [← hTcard]
  have hdisj01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun i h0 h1 => by
    have e0 := (Finset.mem_filter.mp h0).2; have e1 := (Finset.mem_filter.mp h1).2
    rw [e0] at e1; exact absurd e1 (by decide)
  have hdisj02 : Disjoint S0 S2 := Finset.disjoint_left.mpr fun i h0 h2 => by
    have e0 := (Finset.mem_filter.mp h0).2; have e2 := (Finset.mem_filter.mp h2).2
    rw [e0] at e2; exact absurd e2 (by decide)
  have hdisj12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun i h1 h2 => by
    have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
    rw [e1] at e2; exact absurd e2 (by decide)
  have hunion_all : S0 ∪ S1 ∪ S2 = Finset.univ := by
    ext i; simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize x i = a; fin_cases a <;> simp
  refine Finset.card_bij (fun p _ => ((p.1.1 ∩ S0, p.1.1 ∩ S1), p.1.1 ∩ S2)) ?_ ?_ ?_
  · intro ⟨u1, ω2, ω3⟩ hp
    obtain ⟨hm, heq⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨_, _, _, c10, c11, c12⟩ := seqX_block_counts u1 hm
    have hcard_inter : ∀ a : Fin 3,
        (u1.1 ∩ Finset.univ.filter (fun i : Fin n => x i = a)).card =
        (Finset.univ.filter (fun j : Fin (10 * (n / 20)) =>
          seqX u1 ω2 ω3 (block1Equiv u1 j).1 = a)).card := by
      intro a
      refine Finset.card_bij (fun i hi => (block1Equiv u1).symm ⟨i, (Finset.mem_inter.mp hi).1⟩) ?_ ?_ ?_
      · intro i hi
        obtain ⟨hu, hx⟩ := Finset.mem_inter.mp hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
        rw [heq]; exact (Finset.mem_filter.mp hx).2
      · intro i₁ _ i₂ _ h; simpa using congrArg (fun j => (block1Equiv u1 j).1) h
      · intro j hj
        refine ⟨(block1Equiv u1 j).1, Finset.mem_inter.mpr ⟨(block1Equiv u1 j).2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, by simp⟩
        rw [← heq]; exact (Finset.mem_filter.mp hj).2
    simp only [T, Finset.mem_product, Finset.mem_powersetCard]
    refine ⟨⟨⟨Finset.inter_subset_right, by rw [hcard_inter 0, c10]⟩,
      ⟨Finset.inter_subset_right, by rw [hcard_inter 1, c11]⟩⟩,
      ⟨Finset.inter_subset_right, by rw [hcard_inter 2, c12]⟩⟩
  · intro ⟨u1, ω2, ω3⟩ h1 ⟨u1', ω2', ω3'⟩ h2 hEq
    obtain ⟨hm1, heq1⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨hm2, heq2⟩ := (Finset.mem_filter.mp h2).2
    have hEq0 : u1.1 ∩ S0 = u1'.1 ∩ S0 := (Prod.mk.inj (Prod.mk.inj hEq).1).1
    have hEq1 : u1.1 ∩ S1 = u1'.1 ∩ S1 := (Prod.mk.inj (Prod.mk.inj hEq).1).2
    have hEq2 : u1.1 ∩ S2 = u1'.1 ∩ S2 := (Prod.mk.inj hEq).2
    have hu : u1 = u1' := by
      apply Subtype.ext
      have hdecomp : ∀ s : Finset (Fin n), (s ∩ S0) ∪ (s ∩ S1) ∪ (s ∩ S2) = s := fun s => by
        rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left, hunion_all, Finset.inter_univ]
      rw [← hdecomp u1.1, ← hdecomp u1'.1, hEq0, hEq1, hEq2]
    subst hu
    have hU2 : seqU2 u1 ω2 = seqU2 u1 ω2' := by
      funext i
      have h1' := f2_seqX u1 hm1 i; have h2' := f2_seqX u1 hm2 i
      rw [heq1, ← heq2] at h1'
      rw [h1'] at h2'
      cases a : seqU2 u1 ω2 i <;> cases b : seqU2 u1 ω2' i <;> simp [a, b] at h2' ⊢
    have hU3 : seqU3 u1 ω3 = seqU3 u1 ω3' := by
      funext i
      have h1' := f3_seqX u1 hm1 i; have h2' := f3_seqX u1 hm2 i
      rw [heq1, ← heq2] at h1'
      rw [h1'] at h2'
      cases a : seqU3 u1 ω3 i <;> cases b : seqU3 u1 ω3' i <;> simp [a, b] at h2' ⊢
    exact Prod.ext rfl (Prod.ext (seqU2_injective u1 hU2) (seqU3_injective u1 hU3))
  · rintro ⟨⟨A0, A1⟩, A2⟩ hA
    simp only [T, Finset.mem_product, Finset.mem_powersetCard] at hA
    obtain ⟨⟨⟨hA0S, hA0c⟩, ⟨hA1S, hA1c⟩⟩, ⟨hA2S, hA2c⟩⟩ := hA
    have hd01 : Disjoint A0 A1 := Finset.disjoint_left.mpr fun i ha hb =>
      Finset.disjoint_left.mp hdisj01 (hA0S ha) (hA1S hb)
    have hd02 : Disjoint (A0 ∪ A1) A2 := Finset.disjoint_left.mpr fun i hab hc => by
      rcases Finset.mem_union.mp hab with ha | hb
      · exact Finset.disjoint_left.mp hdisj02 (hA0S ha) (hA2S hc)
      · exact Finset.disjoint_left.mp hdisj12 (hA1S hb) (hA2S hc)
    let u1 : Ω1 n := ⟨A0 ∪ A1 ∪ A2, by
      rw [Finset.card_union_of_disjoint hd02, Finset.card_union_of_disjoint hd01, hA0c, hA1c, hA2c]; omega⟩
    have hu1_0 : u1.1 ∩ S0 = A0 := by
      ext i; simp only [u1, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨(ha | hb) | hc, hs0⟩
        · exact ha
        · exact absurd hs0 (Finset.disjoint_right.mp hdisj01 (hA1S hb))
        · exact absurd hs0 (Finset.disjoint_right.mp hdisj02 (hA2S hc))
      · intro ha; exact ⟨Or.inl (Or.inl ha), hA0S ha⟩
    have hu1_1 : u1.1 ∩ S1 = A1 := by
      ext i; simp only [u1, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨(ha | hb) | hc, hs1⟩
        · exact absurd hs1 (Finset.disjoint_left.mp hdisj01 (hA0S ha))
        · exact hb
        · exact absurd hs1 (Finset.disjoint_right.mp hdisj12 (hA2S hc))
      · intro hb; exact ⟨Or.inl (Or.inr hb), hA1S hb⟩
    have hu1_2 : u1.1 ∩ S2 = A2 := by
      ext i; simp only [u1, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨(ha | hb) | hc, hs2⟩
        · exact absurd hs2 (Finset.disjoint_left.mp hdisj02 (hA0S ha))
        · exact absurd hs2 (Finset.disjoint_left.mp hdisj12 (hA1S hb))
        · exact hc
      · intro hc; exact ⟨Or.inr hc, hA2S hc⟩
    -- Construct `ω2` from `S2` and `ω3` from `S1`
    let B20 : Finset (Fin (10 * (n / 20) + n % 20)) := Finset.univ.filter (fun j => (block0Equiv u1 j).1 ∈ S2)
    let B21 : Finset (Fin (10 * (n / 20))) := Finset.univ.filter (fun j => (block1Equiv u1 j).1 ∈ S2)
    let B30 : Finset (Fin (10 * (n / 20) + n % 20)) := Finset.univ.filter (fun j => (block0Equiv u1 j).1 ∈ S1)
    let B31 : Finset (Fin (10 * (n / 20))) := Finset.univ.filter (fun j => (block1Equiv u1 j).1 ∈ S1)
    have hcard_b1 : ∀ S : Finset (Fin n),
        (Finset.univ.filter (fun j : Fin (10 * (n / 20)) => (block1Equiv u1 j).1 ∈ S)).card = (u1.1 ∩ S).card := by
      intro S
      refine Finset.card_bij (fun j _ => (block1Equiv u1 j).1) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_inter.mpr ⟨(block1Equiv u1 j).2, (Finset.mem_filter.mp hj).2⟩
      · intro j₁ _ j₂ _ h; exact (block1Equiv u1).injective (Subtype.ext h)
      · intro i hi
        refine ⟨(block1Equiv u1).symm ⟨i, (Finset.mem_inter.mp hi).1⟩, ?_, by simp⟩
        simp [(Finset.mem_inter.mp hi).2]
    have hcard_b0 : ∀ S : Finset (Fin n),
        (Finset.univ.filter (fun j : Fin (10 * (n / 20) + n % 20) => (block0Equiv u1 j).1 ∈ S)).card =
          (S \ u1.1).card := by
      intro S
      refine Finset.card_bij (fun j _ => (block0Equiv u1 j).1) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hj).2, (block0Equiv u1 j).2⟩
      · intro j₁ _ j₂ _ h; exact (block0Equiv u1).injective (Subtype.ext h)
      · intro i hi
        refine ⟨(block0Equiv u1).symm ⟨i, (Finset.mem_sdiff.mp hi).2⟩, ?_, by simp⟩
        simp [(Finset.mem_sdiff.mp hi).1]
    have hsdiff_card : ∀ S : Finset (Fin n), (u1.1 ∩ S).card + (S \ u1.1).card = S.card := by
      intro S
      have hd : Disjoint (u1.1 ∩ S) (S \ u1.1) := Finset.disjoint_left.mpr fun i h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
      have hu : (u1.1 ∩ S) ∪ (S \ u1.1) = S := by ext i; by_cases h : i ∈ u1.1 <;> simp [h]
      rw [← Finset.card_union_of_disjoint hd, hu]
    have hB21 : B21.card = n / 20 := by rw [hcard_b1 S2, hu1_2, hA2c]
    have hB31 : B31.card = 6 * (n / 20) := by rw [hcard_b1 S1, hu1_1, hA1c]
    have hB20 : B20.card = 6 * (n / 20) := by
      have hs := hsdiff_card S2; rw [hu1_2, hA2c, hx2] at hs; rw [hcard_b0 S2]; omega
    have hB30 : B30.card = n / 20 := by
      have hs := hsdiff_card S1
      have hS1 : S1.card = 7 * (n / 20) := hx1
      rw [hu1_1, hA1c, hS1] at hs
      change (Finset.univ.filter (fun j => (block0Equiv u1 j).1 ∈ S1)).card = _
      rw [hcard_b0 S1]
      omega
    let ω2 : Ω2 n := (⟨B20, hB20⟩, ⟨B21, hB21⟩)
    let ω3 : Ω3 n := (⟨B30, hB30⟩, ⟨B31, hB31⟩)
    have hmatch : matchRel n ω2 ω3 := by
      constructor
      · exact Finset.disjoint_left.mpr fun j h2 h3 =>
          Finset.disjoint_left.mp hdisj12 (Finset.mem_filter.mp h3).2 (Finset.mem_filter.mp h2).2
      · exact Finset.disjoint_left.mpr fun j h2 h3 =>
          Finset.disjoint_left.mp hdisj12 (Finset.mem_filter.mp h3).2 (Finset.mem_filter.mp h2).2
    have hseq : seqX u1 ω2 ω3 = x := by
      funext i; unfold seqX seqU2 seqU3
      by_cases hi : i ∈ u1.1
      · simp only [hi, ↓reduceDIte, ω2, ω3, B21, B31, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.apply_symm_apply, S1, S2]
        generalize x i = a; fin_cases a <;> simp [fX]
      · simp only [hi, ↓reduceDIte, ω2, ω3, B20, B30, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.apply_symm_apply, S1, S2]
        generalize x i = a; fin_cases a <;> simp [fX]
    refine ⟨(u1, ω2, ω3), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmatch, hseq⟩,
      Prod.ext (Prod.ext hu1_0 hu1_1) hu1_2⟩

/-- **Event 1 Erasure Completion Bound**:
    for any good erasure pattern `E`, averaging over all matching triples `(u1', ω2', ω3')`
    gives agreement probability `≤ (n + 1)^3 * 2^(-n * ((15/16) * HX_n - δ))`. -/
@[capacity_api]
theorem event1_good_erasure_bound {n : ℕ} (hn : 20 ≤ n) {δ : ℝ}
    (u1 : Ω1 n) (ω2 : Ω2 n) (ω3 : Ω3 n) (hm : matchRel n ω2 ω3)
    (E : Finset (Fin n)) (hgood : isGoodErasure n δ u1 ω2 ω3 E) :
    (∑ p : Ω1 n × Ω2 n × Ω3 n,
        if matchRel n p.2.1 p.2.2 ∧ agreeOn E (seqX u1 ω2 ω3) (seqX p.1 p.2.1 p.2.2) then (1 : ℝ) else 0) /
      ((Fintype.card (Ω1 n) : ℝ) * (Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ)) ≤
      ((n + 1 : ℝ) ^ 3) * (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HX_n n - δ))) := by
  classical
  have hn0 : 0 < n := lt_of_lt_of_le (by decide) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  let x := seqX u1 ω2 ω3
  let PX : FiniteDistribution (Fin 3) := empiricalType hn0 x
  have hPX_mem : PX ∈ typesSet (Fin 3) hn0 := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
  have hPX : PX = (witnessType hn0).map Prod.snd := empiricalType_seqX hn0 u1 hm
  -- Every `x' ∈ typeClass hn0 PX` has the exact same fiber size `F`
  set F : ℕ := Nat.choose (6 * (n / 20) + n % 20) (3 * (n / 20)) *
    Nat.choose (7 * (n / 20)) (6 * (n / 20)) * Nat.choose (7 * (n / 20)) (n / 20)
  have hF_pos : 0 < F := Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by omega))
    (Nat.choose_pos (by omega))) (Nat.choose_pos (by omega))
  have hfib_eq : ∀ x' ∈ typeClass hn0 PX,
      (Finset.univ.filter (fun p : Ω1 n × Ω2 n × Ω3 n =>
        matchRel n p.2.1 p.2.2 ∧ seqX p.1 p.2.1 p.2.2 = x')).card = F := by
    intro x' hx'
    have htype : empiricalType hn0 x' = PX := (Finset.mem_filter.mp hx').2
    have hcnt : ∀ a : Fin 3, (Finset.univ.filter (fun i : Fin n => x' i = a)).card =
        (Finset.univ.filter (fun i : Fin n => x i = a)).card := by
      intro a
      simpa only [typeCount_eq_card] using (empiricalType_eq_iff hn0 x' x).mp htype a
    obtain ⟨c0, c1, c2⟩ := seqX_global_counts u1 hm
    exact event1_fiber_card x' (by rw [hcnt 0, c0]) (by rw [hcnt 1, c1]) (by rw [hcnt 2, c2])
  have hmaps : ∀ p : Ω1 n × Ω2 n × Ω3 n, matchRel n p.2.1 p.2.2 →
      seqX p.1 p.2.1 p.2.2 ∈ typeClass hn0 PX := by
    intro ⟨u1', ω2', ω3'⟩ hm'
    simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (empiricalType_seqX hn0 u1' hm').trans hPX.symm
  -- Total matching triples = `|Ω1| * |Ω2| * d3 = |typeClass hn0 PX| * F`
  have htot_eq : Fintype.card (Ω1 n) * Fintype.card (Ω2 n) * d3 n = (typeClass hn0 PX).card * F := by
    have h1 : (Finset.univ.filter (fun p : Ω1 n × Ω2 n × Ω3 n => matchRel n p.2.1 p.2.2)).card =
        Fintype.card (Ω1 n) * Fintype.card (Ω2 n) * d3 n := by
      have hprod : Finset.univ.filter (fun p : Ω1 n × Ω2 n × Ω3 n => matchRel n p.2.1 p.2.2) =
          (Finset.univ : Finset (Ω1 n)) ×ˢ
            Finset.univ.filter (fun q : Ω2 n × Ω3 n => matchRel n q.1 q.2) := by
        ext ⟨_, _, _⟩; simp
      rw [hprod, Finset.card_product, Finset.card_univ, mul_assoc]
      congr 1
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := Prod.fst) (s := Finset.univ.filter (fun q : Ω2 n × Ω3 n => matchRel n q.1 q.2))
        (t := (Finset.univ : Finset (Ω2 n))) (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      have hinner : ∀ ω2' : Ω2 n,
          ((Finset.univ.filter (fun q : Ω2 n × Ω3 n => matchRel n q.1 q.2)).filter
            (fun q => q.1 = ω2')).card = d3 n := by
        intro ω2'
        rw [← matchRel_deg_right n ω2']
        refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
        · intro ⟨a, b⟩ hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          rw [← hq.2]; exact hq.1
        · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 hb
          have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
          exact Prod.ext (e1.trans e2.symm) hb
        · intro b hb
          refine ⟨(ω2', b), ?_, rfl⟩
          simp [(Finset.mem_filter.mp hb).2]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← h1]
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun p : Ω1 n × Ω2 n × Ω3 n => seqX p.1 p.2.1 p.2.2)
      (s := Finset.univ.filter (fun p : Ω1 n × Ω2 n × Ω3 n => matchRel n p.2.1 p.2.2))
      (t := typeClass hn0 PX) (fun p hp => hmaps p (Finset.mem_filter.mp hp).2)
    rw [hfib]
    have hcongr : ∀ x' ∈ typeClass hn0 PX,
        ((Finset.univ.filter (fun p : Ω1 n × Ω2 n × Ω3 n => matchRel n p.2.1 p.2.2)).filter
          (fun p => seqX p.1 p.2.1 p.2.2 = x')).card = F := by
      intro x' hx'
      rw [← hfib_eq x' hx']
      congr 1; ext p; simp
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
  -- Agreeing matching triples = `|(typeClass hn0 PX).filter (agreeOn E x)| * F`
  have hagree_eq : (Finset.univ.filter (fun p : Ω1 n × Ω2 n × Ω3 n =>
        matchRel n p.2.1 p.2.2 ∧ agreeOn E x (seqX p.1 p.2.1 p.2.2))).card =
      ((typeClass hn0 PX).filter (fun x' => ∀ i ∈ E, x' i = x i)).card * F := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun p : Ω1 n × Ω2 n × Ω3 n => seqX p.1 p.2.1 p.2.2)
      (s := Finset.univ.filter (fun p : Ω1 n × Ω2 n × Ω3 n =>
        matchRel n p.2.1 p.2.2 ∧ agreeOn E x (seqX p.1 p.2.1 p.2.2)))
      (t := (typeClass hn0 PX).filter (fun x' => ∀ i ∈ E, x' i = x i))
      (fun p hp => Finset.mem_filter.mpr ⟨hmaps p (Finset.mem_filter.mp hp).2.1,
        (Finset.mem_filter.mp hp).2.2⟩)
    rw [hfib]
    have hcongr : ∀ x' ∈ (typeClass hn0 PX).filter (fun x' => ∀ i ∈ E, x' i = x i),
        ((Finset.univ.filter (fun p : Ω1 n × Ω2 n × Ω3 n =>
          matchRel n p.2.1 p.2.2 ∧ agreeOn E x (seqX p.1 p.2.1 p.2.2))).filter
          (fun p => seqX p.1 p.2.1 p.2.2 = x')).card = F := by
      intro x' hx'
      rw [← hfib_eq x' (Finset.mem_filter.mp hx').1]
      congr 1; ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hm', _⟩, rfl⟩; exact ⟨hm', rfl⟩
      · rintro ⟨hm', rfl⟩; exact ⟨⟨hm', (Finset.mem_filter.mp hx').2⟩, rfl⟩
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
  -- Cancel `F` and apply `typeClass_erasure_completions_le`!
  have hsum_card : (∑ p : Ω1 n × Ω2 n × Ω3 n,
        if matchRel n p.2.1 p.2.2 ∧ agreeOn E x (seqX p.1 p.2.1 p.2.2) then (1 : ℝ) else 0) =
      (((typeClass hn0 PX).filter (fun x' => ∀ i ∈ E, x' i = x i)).card : ℝ) * (F : ℝ) := by
    rw [Finset.sum_boole]
    exact_mod_cast hagree_eq
  have hden_card : (Fintype.card (Ω1 n) : ℝ) * (Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ) =
      ((typeClass hn0 PX).card : ℝ) * (F : ℝ) := by exact_mod_cast htot_eq
  rw [hsum_card, hden_card, mul_div_mul_right _ _ (Nat.cast_pos.mpr hF_pos).ne']
  have htc := typeClass_erasure_completions_le hn0 hPX_mem x E
  rw [Fintype.card_fin] at htc
  have hprod_eq : ∏ i ∈ E, PX (x i) = (2 : ℝ) ^ (-(∑ i ∈ E, wEv1 n u1 ω2 ω3 i)) := by
    have hpos : ∀ i ∈ E, 0 < PX (x i) := by
      intro i _
      rw [empiricalType_apply, typeCount_eq_card]
      exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, by simp⟩)) hn_pos
    rw [prod_eq_two_rpow_neg_sum E (fun i => PX (x i)) hpos]
    congr 2; refine Finset.sum_congr rfl fun i _ => by unfold wEv1; rw [hPX]
  rw [hprod_eq] at htc
  calc _ ≤ ((n + 1 : ℝ) ^ 3) * (2 : ℝ) ^ (-(∑ i ∈ E, wEv1 n u1 ω2 ω3 i)) := htc
    _ ≤ ((n + 1 : ℝ) ^ 3) * (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HX_n n - δ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        linarith [hgood.1]

/-- Helper: disjoint `(A, B)` pairs of fixed cardinalities `(a, b)` in `Fin m` biject with
    `typeClass hm P` for the 3-letter distribution `(m-a-b, b, a) / m`! -/
private lemma disjoint_pair_erasure_bound {m a b : ℕ} (hm : 0 < m)
    (A : { s : Finset (Fin m) // s.card = a }) (B : { s : Finset (Fin m) // s.card = b })
    (hd : Disjoint A.1 B.1) (E : Finset (Fin m)) :
    let x : Fin m → Fin 3 := fun j => fX (decide (j ∈ A.1)) (decide (j ∈ B.1))
    let P : FiniteDistribution (Fin 3) := empiricalType hm x
    ((Finset.univ.filter (fun p : { s : Finset (Fin m) // s.card = a } ×
        { s : Finset (Fin m) // s.card = b } =>
        Disjoint p.1.1 p.2.1 ∧
          ∀ j ∈ E, fX (decide (j ∈ p.1.1)) (decide (j ∈ p.2.1)) = x j)).card : ℝ) /
      ((Nat.choose m a * Nat.choose (m - a) b : ℕ) : ℝ) ≤
      ((m + 1 : ℝ) ^ 3) * ∏ j ∈ E, P (x j) := by
  classical
  dsimp only
  set x : Fin m → Fin 3 := fun j => fX (decide (j ∈ A.1)) (decide (j ∈ B.1))
  set P : FiniteDistribution (Fin 3) := empiricalType hm x
  have hP_mem : P ∈ typesSet (Fin 3) hm := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
  have hcounts_gen : ∀ (A' : { s : Finset (Fin m) // s.card = a })
      (B' : { s : Finset (Fin m) // s.card = b }), Disjoint A'.1 B'.1 →
      let x' : Fin m → Fin 3 := fun j => fX (decide (j ∈ A'.1)) (decide (j ∈ B'.1))
      (Finset.univ.filter (fun j : Fin m => x' j = 0)).card = m - a - b ∧
      (Finset.univ.filter (fun j : Fin m => x' j = 1)).card = b ∧
      (Finset.univ.filter (fun j : Fin m => x' j = 2)).card = a := by
    intro A' B' hd'
    dsimp only
    have h1 : Finset.univ.filter (fun j : Fin m => fX (decide (j ∈ A'.1)) (decide (j ∈ B'.1)) = 1) = B'.1 := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases ha' : j ∈ A'.1 <;> by_cases hb' : j ∈ B'.1
      · exact absurd hb' (Finset.disjoint_left.mp hd' ha')
      · simp [ha', hb', fX]
      · simp [ha', hb', fX]
      · simp [ha', hb', fX]
    have h2 : Finset.univ.filter (fun j : Fin m => fX (decide (j ∈ A'.1)) (decide (j ∈ B'.1)) = 2) = A'.1 := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases ha' : j ∈ A'.1 <;> by_cases hb' : j ∈ B'.1
      · exact absurd hb' (Finset.disjoint_left.mp hd' ha')
      · simp [ha', hb', fX]
      · simp [ha', hb', fX]
      · simp [ha', hb', fX]
    have h0 : Finset.univ.filter (fun j : Fin m => fX (decide (j ∈ A'.1)) (decide (j ∈ B'.1)) = 0) =
        Finset.univ \ (A'.1 ∪ B'.1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_union]
      by_cases ha' : j ∈ A'.1 <;> by_cases hb' : j ∈ B'.1
      · exact absurd hb' (Finset.disjoint_left.mp hd' ha')
      · simp [ha', hb', fX]
      · simp [ha', hb', fX]
      · simp [ha', hb', fX]
    refine ⟨?_, ?_, ?_⟩
    · rw [h0, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_union_of_disjoint hd', A'.2, B'.2]; omega
    · rw [h1, B'.2]
    · rw [h2, A'.2]
  -- Bijection between disjoint pairs `(A', B')` and `typeClass hm P`
  have hbij_tot : (typeClass hm P).card = Nat.choose m a * Nat.choose (m - a) b := by
    have hcard_pairs : (Finset.univ.filter (fun p : { s : Finset (Fin m) // s.card = a } ×
        { s : Finset (Fin m) // s.card = b } => Disjoint p.1.1 p.2.1)).card =
        Nat.choose m a * Nat.choose (m - a) b := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := Prod.fst)
        (s := Finset.univ.filter (fun p : { s : Finset (Fin m) // s.card = a } ×
          { s : Finset (Fin m) // s.card = b } => Disjoint p.1.1 p.2.1))
        (t := (Finset.univ : Finset { s : Finset (Fin m) // s.card = a }))
        (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      have hinner : ∀ A' : { s : Finset (Fin m) // s.card = a },
          ((Finset.univ.filter (fun p : { s : Finset (Fin m) // s.card = a } ×
            { s : Finset (Fin m) // s.card = b } => Disjoint p.1.1 p.2.1)).filter
            (fun p => p.1 = A')).card = Nat.choose (m - a) b := by
        intro A'
        have hsub : ((Finset.univ.filter (fun p : { s : Finset (Fin m) // s.card = a } ×
            { s : Finset (Fin m) // s.card = b } => Disjoint p.1.1 p.2.1)).filter
            (fun p => p.1 = A')).card =
            ((Finset.univ \ A'.1).powersetCard b).card := by
          refine Finset.card_bij (fun p _ => p.2.1) ?_ ?_ ?_
          · intro ⟨A1, B1⟩ hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            rw [Finset.mem_powersetCard, ← hp.2]
            exact ⟨fun j hj => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hja =>
              Finset.disjoint_left.mp hp.1 hja hj⟩, B1.2⟩
          · intro ⟨A1, B1⟩ h1 ⟨A2, B2⟩ h2 hB
            have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
            exact Prod.ext (e1.trans e2.symm) (Subtype.ext hB)
          · intro u hu
            rw [Finset.mem_powersetCard] at hu
            refine ⟨(A', ⟨u, hu.2⟩), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
            exact Finset.disjoint_left.mpr fun j hjA hju => (Finset.mem_sdiff.mp (hu.1 hju)).2 hjA
        rw [hsub, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ,
          Finset.card_univ, Fintype.card_fin, A'.2]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      congr 1
      have heq : Finset.univ.filter (fun s : Finset (Fin m) => s.card = a) =
          (Finset.univ : Finset (Fin m)).powersetCard a := by ext s; simp [Finset.mem_powersetCard]
      rw [Fintype.card_subtype, heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [← hcard_pairs]
    refine Finset.card_bij
      (fun x' hx' => (⟨Finset.univ.filter (fun j => x' j = 2), by
          have ht : empiricalType hm x' = P := (Finset.mem_filter.mp hx').2
          have h2 : (Finset.univ.filter (fun j => x' j = 2)).card =
              (Finset.univ.filter (fun j => x j = 2)).card := by
            simpa only [typeCount_eq_card] using (empiricalType_eq_iff hm x' x).mp ht 2
          rw [h2, (hcounts_gen A B hd).2.2]⟩,
        ⟨Finset.univ.filter (fun j => x' j = 1), by
          have ht : empiricalType hm x' = P := (Finset.mem_filter.mp hx').2
          have h2 : (Finset.univ.filter (fun j => x' j = 1)).card =
              (Finset.univ.filter (fun j => x j = 1)).card := by
            simpa only [typeCount_eq_card] using (empiricalType_eq_iff hm x' x).mp ht 1
          rw [h2, (hcounts_gen A B hd).2.1]⟩)) ?_ ?_ ?_
    · intro x' _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.disjoint_left.mpr fun j h2 h1 => by
        have e2 := (Finset.mem_filter.mp h2).2; have e1 := (Finset.mem_filter.mp h1).2
        rw [e2] at e1; exact absurd e1 (by decide)
    · intro x1 _ x2 _ hEq
      have e2 : Finset.univ.filter (fun j => x1 j = 2) = Finset.univ.filter (fun j => x2 j = 2) :=
        congrArg Subtype.val (Prod.mk.inj hEq).1
      have e1 : Finset.univ.filter (fun j => x1 j = 1) = Finset.univ.filter (fun j => x2 j = 1) :=
        congrArg Subtype.val (Prod.mk.inj hEq).2
      funext j
      have h2j : x1 j = 2 ↔ x2 j = 2 := by
        simpa using Finset.ext_iff.mp e2 j
      have h1j : x1 j = 1 ↔ x2 j = 1 := by
        simpa using Finset.ext_iff.mp e1 j
      generalize ha1 : x1 j = a1
      generalize ha2 : x2 j = a2
      rw [ha1, ha2] at h1j h2j
      fin_cases a1 <;> fin_cases a2 <;> simp_all
    · intro ⟨A', B'⟩ hp
      have hd' : Disjoint A'.1 B'.1 := (Finset.mem_filter.mp hp).2
      let x' : Fin m → Fin 3 := fun j => fX (decide (j ∈ A'.1)) (decide (j ∈ B'.1))
      have hmem : x' ∈ typeClass hm P := by
        simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and]
        obtain ⟨c0, c1, c2⟩ := hcounts_gen A B hd
        obtain ⟨c0', c1', c2'⟩ := hcounts_gen A' B' hd'
        refine empiricalType_eq_of_counts hm x' P fun s => ?_
        unfold P; rw [empiricalType_apply, typeCount_eq_card]
        fin_cases s <;> simp [x, x', c0, c1, c2, c0', c1', c2']
      refine ⟨x', hmem, ?_⟩
      apply Prod.ext <;> apply Subtype.ext <;> ext j <;>
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, x']
        by_cases ha' : j ∈ A'.1 <;> by_cases hb' : j ∈ B'.1
        · exact absurd hb' (Finset.disjoint_left.mp hd' ha')
        · simp [ha', hb', fX]
        · simp [ha', hb', fX]
        · simp [ha', hb', fX]
  -- Same injection maps agreeing disjoint pairs into `(typeClass hm P).filter (agreeOn E x)`
  have hle_num : (Finset.univ.filter (fun p : { s : Finset (Fin m) // s.card = a } ×
        { s : Finset (Fin m) // s.card = b } =>
        Disjoint p.1.1 p.2.1 ∧
          ∀ j ∈ E, fX (decide (j ∈ p.1.1)) (decide (j ∈ p.2.1)) = x j)).card ≤
      ((typeClass hm P).filter (fun x' => ∀ j ∈ E, x' j = x j)).card := by
    refine Finset.card_le_card_of_injOn
      (fun p => fun j => fX (decide (j ∈ p.1.1)) (decide (j ∈ p.2.1))) ?_ ?_
    · intro ⟨A', B'⟩ hp
      obtain ⟨hd', hag⟩ := (Finset.mem_filter.mp hp).2
      simp only [Finset.mem_coe, Finset.mem_filter, typeClass, Finset.mem_univ, true_and]
      refine ⟨?_, hag⟩
      obtain ⟨c0, c1, c2⟩ := hcounts_gen A B hd
      obtain ⟨c0', c1', c2'⟩ := hcounts_gen A' B' hd'
      refine empiricalType_eq_of_counts hm _ P fun s => ?_
      unfold P; rw [empiricalType_apply, typeCount_eq_card]
      fin_cases s <;> simp [x, c0, c1, c2, c0', c1', c2']
    · intro ⟨A1, B1⟩ h1 ⟨A2, B2⟩ h2 hEq
      have hd1 := (Finset.mem_filter.mp h1).2.1
      have hd2 := (Finset.mem_filter.mp h2).2.1
      have allowed {A B : Finset (Fin m)} (hd : Disjoint A B) (j : Fin m) :
          ¬ (decide (j ∈ A) = true ∧ decide (j ∈ B) = true) := by
        rintro ⟨ha, hb⟩
        exact Finset.disjoint_left.mp hd (of_decide_eq_true ha) (of_decide_eq_true hb)
      apply Prod.ext <;> apply Subtype.ext <;> ext j
      · have hj := congrArg f2 (congrFun hEq j)
        change f2 (fX (decide (j ∈ A1.1)) (decide (j ∈ B1.1))) =
          f2 (fX (decide (j ∈ A2.1)) (decide (j ∈ B2.1))) at hj
        rw [f2_fX (allowed hd1 j), f2_fX (allowed hd2 j)] at hj
        by_cases ha1 : j ∈ A1.1 <;> by_cases ha2 : j ∈ A2.1 <;> simp [ha1, ha2] at hj ⊢
      · have hj := congrArg f3 (congrFun hEq j)
        change f3 (fX (decide (j ∈ A1.1)) (decide (j ∈ B1.1))) =
          f3 (fX (decide (j ∈ A2.1)) (decide (j ∈ B2.1))) at hj
        rw [f3_fX (allowed hd1 j), f3_fX (allowed hd2 j)] at hj
        by_cases hb1 : j ∈ B1.1 <;> by_cases hb2 : j ∈ B2.1 <;> simp [hb1, hb2] at hj ⊢
  have htc := typeClass_erasure_completions_le hm hP_mem x E
  rw [Fintype.card_fin, hbij_tot] at htc
  calc _ ≤ (((typeClass hm P).filter (fun x' => ∀ j ∈ E, x' j = x j)).card : ℝ) /
          ((Nat.choose m a * Nat.choose (m - a) b : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hle_num) (Nat.cast_nonneg _)
    _ ≤ ((m + 1 : ℝ) ^ 3) * ∏ j ∈ E, P (x j) := htc

/-- **Event 2 Erasure Completion Bound** (also used for Events 3a & 4a!):
    for fixed `u1 : Ω1 n` and good erasure pattern `E`, averaging over all matching `(ω2', ω3')`
    gives agreement probability `≤ (n + 1)^6 * 2^(-n * ((15/16) * HXgU1_n - δ))`. -/
@[capacity_api]
theorem event2_good_erasure_bound {n : ℕ} (hn : 80 ≤ n) {δ : ℝ}
    (u1 : Ω1 n) (ω2 : Ω2 n) (ω3 : Ω3 n) (hm : matchRel n ω2 ω3)
    (E : Finset (Fin n)) (hgood : isGoodErasure n δ u1 ω2 ω3 E) :
    (∑ p : Ω2 n × Ω3 n,
        if matchRel n p.1 p.2 ∧ agreeOn E (seqX u1 ω2 ω3) (seqX u1 p.1 p.2) then (1 : ℝ) else 0) /
      ((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ)) ≤
      ((n + 1 : ℝ) ^ 6) * (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HXgU1_n n - δ))) := by
  classical
  let E0 : Finset (Fin (10 * (n / 20) + n % 20)) :=
    Finset.univ.filter (fun j => (block0Equiv u1 j).1 ∈ E)
  let E1 : Finset (Fin (10 * (n / 20))) :=
    Finset.univ.filter (fun j => (block1Equiv u1 j).1 ∈ E)
  let x0 : Fin (10 * (n / 20) + n % 20) → Fin 3 :=
    fun j => fX (decide (j ∈ ω2.1.1)) (decide (j ∈ ω3.1.1))
  let x1 : Fin (10 * (n / 20)) → Fin 3 :=
    fun j => fX (decide (j ∈ ω2.2.1)) (decide (j ∈ ω3.2.1))
  have hm0 : 0 < 10 * (n / 20) + n % 20 := by omega
  have hm1 : 0 < 10 * (n / 20) := by omega
  -- Factor the agreeing `(ω2', ω3')` count into Block 0 × Block 1!
  have hseq_b0 : ∀ (ω2' : Ω2 n) (ω3' : Ω3 n) (j : Fin (10 * (n / 20) + n % 20)),
      seqX u1 ω2' ω3' (block0Equiv u1 j).1 = fX (decide (j ∈ ω2'.1.1)) (decide (j ∈ ω3'.1.1)) := by
    intro ω2' ω3' j; unfold seqX seqU2 seqU3
    have hnot := (block0Equiv u1 j).2
    simp only [hnot, ↓reduceDIte]
    have heq : (block0Equiv u1).symm ⟨(block0Equiv u1 j).1, hnot⟩ = j := by
      have : (⟨(block0Equiv u1 j).1, hnot⟩ : { i : Fin n // i ∉ u1.1 }) = block0Equiv u1 j := Subtype.ext rfl
      rw [this, Equiv.symm_apply_apply]
    rw [heq]
  have hseq_b1 : ∀ (ω2' : Ω2 n) (ω3' : Ω3 n) (j : Fin (10 * (n / 20))),
      seqX u1 ω2' ω3' (block1Equiv u1 j).1 = fX (decide (j ∈ ω2'.2.1)) (decide (j ∈ ω3'.2.1)) := by
    intro ω2' ω3' j; unfold seqX seqU2 seqU3
    have hmem := (block1Equiv u1 j).2
    simp only [hmem, ↓reduceDIte]
    have heq : (block1Equiv u1).symm ⟨(block1Equiv u1 j).1, hmem⟩ = j := by
      have : (⟨(block1Equiv u1 j).1, hmem⟩ : { i : Fin n // i ∈ u1.1 }) = block1Equiv u1 j := Subtype.ext rfl
      rw [this, Equiv.symm_apply_apply]
    rw [heq]
  let S0 := Finset.univ.filter (fun p : { s : Finset (Fin (10 * (n / 20) + n % 20)) // s.card = 6 * (n / 20) } ×
      { s : Finset (Fin (10 * (n / 20) + n % 20)) // s.card = n / 20 } =>
      Disjoint p.1.1 p.2.1 ∧ ∀ j ∈ E0, fX (decide (j ∈ p.1.1)) (decide (j ∈ p.2.1)) = x0 j)
  let S1 := Finset.univ.filter (fun p : { s : Finset (Fin (10 * (n / 20))) // s.card = n / 20 } ×
      { s : Finset (Fin (10 * (n / 20))) // s.card = 6 * (n / 20) } =>
      Disjoint p.1.1 p.2.1 ∧ ∀ j ∈ E1, fX (decide (j ∈ p.1.1)) (decide (j ∈ p.2.1)) = x1 j)
  have hcard_prod : (Finset.univ.filter (fun p : Ω2 n × Ω3 n =>
        matchRel n p.1 p.2 ∧ agreeOn E (seqX u1 ω2 ω3) (seqX u1 p.1 p.2))).card = S0.card * S1.card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun p _ => ((p.1.1, p.2.1), (p.1.2, p.2.2))) ?_ ?_ ?_
    · intro ⟨ω2', ω3'⟩ hp
      obtain ⟨hm', hag⟩ := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_product]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'.1, fun j hj => ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'.2, fun j hj => ?_⟩⟩
      · have h := hag (block0Equiv u1 j).1 (Finset.mem_filter.mp hj).2
        simpa only [hseq_b0] using h
      · have h := hag (block1Equiv u1 j).1 (Finset.mem_filter.mp hj).2
        simpa only [hseq_b1] using h
    · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ _ ⟨⟨a1', a2'⟩, ⟨b1', b2'⟩⟩ _ hEq
      have h1 := (Prod.mk.inj hEq).1; have h2 := (Prod.mk.inj hEq).2
      exact Prod.ext (Prod.ext (Prod.mk.inj h1).1 (Prod.mk.inj h2).1)
        (Prod.ext (Prod.mk.inj h1).2 (Prod.mk.inj h2).2)
    · rintro ⟨⟨a0, b0⟩, ⟨a1, b1⟩⟩ hAB
      rw [Finset.mem_product] at hAB
      obtain ⟨hd0, hag0⟩ := (Finset.mem_filter.mp hAB.1).2
      obtain ⟨hd1, hag1⟩ := (Finset.mem_filter.mp hAB.2).2
      refine ⟨((a0, a1), (b0, b1)), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨hd0, hd1⟩, fun i hi => ?_⟩
      by_cases hu : i ∈ u1.1
      · let j := (block1Equiv u1).symm ⟨i, hu⟩
        have hj : j ∈ E1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [j] using hi⟩
        have h := hag1 j hj
        have hbj : (block1Equiv u1 j).1 = i := by simp [j]
        rw [← hbj, hseq_b1, hseq_b1]; exact h
      · let j := (block0Equiv u1).symm ⟨i, hu⟩
        have hj : j ∈ E0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [j] using hi⟩
        have h := hag0 j hj
        have hbj : (block0Equiv u1 j).1 = i := by simp [j]
        rw [← hbj, hseq_b0, hseq_b0]; exact h
  have hden_eq : (Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ) =
      ((Nat.choose (10 * (n / 20) + n % 20) (6 * (n / 20)) *
        Nat.choose ((10 * (n / 20) + n % 20) - 6 * (n / 20)) (n / 20) : ℕ) : ℝ) *
      ((Nat.choose (10 * (n / 20)) (n / 20) *
        Nat.choose ((10 * (n / 20)) - n / 20) (6 * (n / 20)) : ℕ) : ℝ) := by
    rw [card_Ω2]; unfold d3
    have e1 : (10 * (n / 20) + n % 20) - 6 * (n / 20) = 4 * (n / 20) + n % 20 := by omega
    have e2 : 10 * (n / 20) - n / 20 = 9 * (n / 20) := by omega
    rw [e1, e2]; push_cast; ring
  have hnum_eq : (∑ p : Ω2 n × Ω3 n,
        if matchRel n p.1 p.2 ∧ agreeOn E (seqX u1 ω2 ω3) (seqX u1 p.1 p.2) then (1 : ℝ) else 0) =
      (S0.card : ℝ) * (S1.card : ℝ) := by
    rw [Finset.sum_boole]; exact_mod_cast hcard_prod
  rw [hnum_eq, hden_eq, mul_div_mul_comm]
  have hb0 := disjoint_pair_erasure_bound hm0
    ω2.1 ω3.1 hm.1 E0
  have hb1 := disjoint_pair_erasure_bound hm1
    ω2.2 ω3.2 hm.2 E1
  dsimp only at hb0 hb1
  have hn0 : 0 < n := by omega
  obtain ⟨h0, h1⟩ := empiricalType_seqX_blocks (by omega : 20 ≤ n) u1 hm
  have hP0 : empiricalType hm0 x0 = (witnessType hn0).conditionalRows false := by
    convert h0 using 2
    exact funext (fun j ↦ (hseq_b0 ω2 ω3 j).symm)
  have hP1 : empiricalType hm1 x1 = (witnessType hn0).conditionalRows true := by
    convert h1 using 2
    exact funext (fun j ↦ (hseq_b1 ω2 ω3 j).symm)
  have hmul := mul_le_mul hb0 hb1 (by positivity)
    (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => (empiricalType hm0 x0).nonnegative _))
  have hpoly : ((10 * (n / 20) + n % 20 : ℕ) + 1 : ℝ) ^ 3 * ((10 * (n / 20) : ℕ) + 1 : ℝ) ^ 3 ≤
      (n + 1 : ℝ) ^ 6 := by
    have h1 : ((10 * (n / 20) + n % 20 : ℕ) + 1 : ℝ) ^ 3 ≤ (n + 1 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 10 * (n / 20) + n % 20 + 1 ≤ n + 1 by omega)) 3
    have h2 : ((10 * (n / 20) : ℕ) + 1 : ℝ) ^ 3 ≤ (n + 1 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 10 * (n / 20) + 1 ≤ n + 1 by omega)) 3
    calc _ ≤ (n + 1 : ℝ) ^ 3 * (n + 1 : ℝ) ^ 3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (n + 1 : ℝ) ^ 6 := by ring
  have hprod_comb : (∏ j ∈ E0, (empiricalType hm0 x0) (x0 j)) *
      (∏ j ∈ E1, (empiricalType hm1 x1) (x1 j)) =
      (2 : ℝ) ^ (-(∑ i ∈ E, wEv2 n u1 ω2 ω3 i)) := by
    let g : Fin n → ℝ := fun i =>
      (witnessType hn0).conditionalRows (decide (i ∈ u1.1)) (seqX u1 ω2 ω3 i)
    have hsplit_p := prod_split_blocks u1 E g
    have h0_eq : ∏ j ∈ E0, (empiricalType hm0 x0) (x0 j) =
        ∏ j ∈ E0, g (block0Equiv u1 j).1 := Finset.prod_congr rfl fun j _ => by
      rw [hP0]; dsimp only [g]; simp [(block0Equiv u1 j).2, x0, hseq_b0]
    have h1_eq : ∏ j ∈ E1, (empiricalType hm1 x1) (x1 j) =
        ∏ j ∈ E1, g (block1Equiv u1 j).1 := Finset.prod_congr rfl fun j _ => by
      rw [hP1]; dsimp only [g]; simp [(block1Equiv u1 j).2, x1, hseq_b1]
    rw [h0_eq, h1_eq, ← hsplit_p]
    have hg_pos : ∀ i ∈ E, 0 < g i := by
      intro i _; dsimp only [g]
      by_cases hi : i ∈ u1.1
      · simp only [hi, decide_true, witnessTrueRow_apply (show 20 ≤ n by omega)]
        generalize seqX u1 ω2 ω3 i = a
        fin_cases a <;> norm_num
      · simp only [hi, decide_false, witnessFalseRow_apply]
        have hd : (0 : ℝ) < ((10 * (n / 20) + n % 20 : ℕ) : ℝ) := Nat.cast_pos.mpr hm0
        generalize seqX u1 ω2 ω3 i = a
        fin_cases a <;> exact div_pos (Nat.cast_pos.mpr (by dsimp; omega)) hd
    exact prod_eq_two_rpow_neg_sum E g hg_pos
  have hprod_nn : 0 ≤ (∏ j ∈ E0, (empiricalType hm0 x0) (x0 j)) *
      (∏ j ∈ E1, (empiricalType hm1 x1) (x1 j)) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => (empiricalType hm0 x0).nonnegative _)
      (Finset.prod_nonneg fun _ _ => (empiricalType hm1 x1).nonnegative _)
  calc _ ≤ (((10 * (n / 20) + n % 20 : ℕ) + 1 : ℝ) ^ 3 * ∏ j ∈ E0, (empiricalType hm0 x0) (x0 j)) *
          (((10 * (n / 20) : ℕ) + 1 : ℝ) ^ 3 * ∏ j ∈ E1, (empiricalType hm1 x1) (x1 j)) := hmul
    _ = (((10 * (n / 20) + n % 20 : ℕ) + 1 : ℝ) ^ 3 * ((10 * (n / 20) : ℕ) + 1 : ℝ) ^ 3) *
          ((∏ j ∈ E0, (empiricalType hm0 x0) (x0 j)) *
           (∏ j ∈ E1, (empiricalType hm1 x1) (x1 j))) := by ring
    _ ≤ ((n + 1 : ℝ) ^ 6) * (2 : ℝ) ^ (-(∑ i ∈ E, wEv2 n u1 ω2 ω3 i)) := by
        rw [← hprod_comb]
        exact mul_le_mul_of_nonneg_right hpoly hprod_nn
    _ ≤ ((n + 1 : ℝ) ^ 6) * (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HXgU1_n n - δ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        linarith [hgood.2.1]

/-- Helper: fixed-size subsets `T ⊆ Fin m \ A` agreeing with `B` on `E` have completion fraction
    `≤ (m - a + 1)^2 * ∏_{j ∈ E \ A} p_Bool(j ∈ B)`. -/
private lemma disjoint_subset_erasure_bound {m a b : ℕ} (hm : a < m) (hab : a + b ≤ m)
    (A : { s : Finset (Fin m) // s.card = a }) (B : { s : Finset (Fin m) // s.card = b })
    (hd : Disjoint A.1 B.1) (E : Finset (Fin m)) :
    ((Finset.univ.filter (fun B' : { s : Finset (Fin m) // s.card = b } =>
        Disjoint A.1 B'.1 ∧ ∀ j ∈ E, decide (j ∈ B'.1) = decide (j ∈ B.1))).card : ℝ) /
      (Nat.choose (m - a) b : ℝ) ≤
      (((m - a : ℕ) + 1 : ℝ) ^ 2) *
        ∏ j ∈ E \ A.1,
          if j ∈ B.1 then ((b : ℝ) / ((m - a : ℕ) : ℝ))
          else (((m - a - b : ℕ) : ℝ) / ((m - a : ℕ) : ℝ)) := by
  classical
  have hma_pos : 0 < m - a := by omega
  have hcard_compl : (Finset.univ \ A.1).card = m - a := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, A.2]
  let eC : Fin (m - a) ≃ { j : Fin m // j ∉ A.1 } :=
    ((Finset.univ \ A.1).orderIsoOfFin hcard_compl).toEquiv.trans
      { toFun := fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
        invFun := fun x => ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let xB : Fin (m - a) → Bool := fun l => decide ((eC l).1 ∈ B.1)
  let P : FiniteDistribution Bool := empiricalType hma_pos xB
  let E' : Finset (Fin (m - a)) := Finset.univ.filter (fun l => (eC l).1 ∈ E)
  have hP_mem : P ∈ typesSet Bool hma_pos := Finset.mem_image.mpr ⟨xB, Finset.mem_univ _, rfl⟩
  have hcnt_t : (Finset.univ.filter (fun l : Fin (m - a) => xB l = true)).card = b := by
    trans B.1.card
    · refine Finset.card_bij (fun l _ => (eC l).1) ?_ ?_ ?_
      · intro l hl; exact decide_eq_true_eq.mp (Finset.mem_filter.mp hl).2
      · intro l₁ _ l₂ _ h; exact eC.injective (Subtype.ext h)
      · intro j hj
        have hnotA : j ∉ A.1 := Finset.disjoint_right.mp hd hj
        refine ⟨eC.symm ⟨j, hnotA⟩, ?_, by simp⟩
        simp [xB, hj]
    · exact B.2
  have hcnt_f : (Finset.univ.filter (fun l : Fin (m - a) => xB l = false)).card = m - a - b := by
    have hd_tf : Disjoint (Finset.univ.filter (fun l : Fin (m - a) => xB l = true))
        (Finset.univ.filter (fun l : Fin (m - a) => xB l = false)) :=
      Finset.disjoint_left.mpr fun l h1 h2 => by
        have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
        rw [e1] at e2; exact absurd e2 (by decide)
    have hu : Finset.univ.filter (fun l : Fin (m - a) => xB l = true) ∪
        Finset.univ.filter (fun l : Fin (m - a) => xB l = false) = Finset.univ := by
      ext l; cases h : xB l <;> simp
    have hc := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint hd_tf, hcnt_t, Finset.card_univ, Fintype.card_fin] at hc; omega
  have hP_t : P true = (b : ℝ) / ((m - a : ℕ) : ℝ) := by
    unfold P; rw [empiricalType_apply, typeCount_eq_card, hcnt_t]
  have hP_f : P false = ((m - a - b : ℕ) : ℝ) / ((m - a : ℕ) : ℝ) := by
    unfold P; rw [empiricalType_apply, typeCount_eq_card, hcnt_f]
  have hT_card : (typeClass hma_pos P).card = Nat.choose (m - a) b := by
    have hbij : (typeClass hma_pos P).card = ((Finset.univ : Finset (Fin (m - a))).powersetCard b).card := by
      refine Finset.card_bij (fun y _ => Finset.univ.filter (fun l => y l = true)) ?_ ?_ ?_
      · intro y hy
        have ht : empiricalType hma_pos y = P := (Finset.mem_filter.mp hy).2
        have h2 : (Finset.univ.filter (fun l => y l = true)).card = b := by
          simpa only [typeCount_eq_card, hcnt_t] using
            (empiricalType_eq_iff hma_pos y xB).mp ht true
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h2⟩
      · intro y1 _ y2 _ hEq; funext l
        have := Finset.ext_iff.mp hEq l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        cases h1 : y1 l <;> cases h2 : y2 l <;> simp_all
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        refine ⟨fun l => decide (l ∈ s), ?_, by ext l; simp⟩
        simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and]
        refine empiricalType_eq_of_counts hma_pos _ P fun c => ?_
        cases c
        · rw [hP_f]
          have hc_f : (Finset.univ.filter (fun l : Fin (m - a) => decide (l ∈ s) = false)).card = m - a - b := by
            have heq : Finset.univ.filter (fun l : Fin (m - a) => decide (l ∈ s) = false) = Finset.univ \ s := by
              ext l; simp
            rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hs.2]
          rw [hc_f]
        · rw [hP_t]
          have hc_t : (Finset.univ.filter (fun l : Fin (m - a) => decide (l ∈ s) = true)).card = b := by
            convert hs.2; ext l; simp
          rw [hc_t]
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hle_num : (Finset.univ.filter (fun B' : { s : Finset (Fin m) // s.card = b } =>
        Disjoint A.1 B'.1 ∧ ∀ j ∈ E, decide (j ∈ B'.1) = decide (j ∈ B.1))).card ≤
      ((typeClass hma_pos P).filter (fun y => ∀ l ∈ E', y l = xB l)).card := by
    refine Finset.card_le_card_of_injOn (fun B' => fun l => decide ((eC l).1 ∈ B'.1)) ?_ ?_
    · intro B' hB'
      obtain ⟨hd', hag⟩ := (Finset.mem_filter.mp hB').2
      simp only [Finset.mem_coe, Finset.mem_filter, typeClass, Finset.mem_univ, true_and]
      refine ⟨?_, fun l hl => hag (eC l).1 (Finset.mem_filter.mp hl).2⟩
      have hcnt_t' : (Finset.univ.filter (fun l : Fin (m - a) => decide ((eC l).1 ∈ B'.1) = true)).card = b := by
        trans B'.1.card
        · refine Finset.card_bij (fun l _ => (eC l).1) ?_ ?_ ?_
          · intro l hl; exact decide_eq_true_eq.mp (Finset.mem_filter.mp hl).2
          · intro l₁ _ l₂ _ h; exact eC.injective (Subtype.ext h)
          · intro j hj
            have hnotA : j ∉ A.1 := Finset.disjoint_right.mp hd' hj
            refine ⟨eC.symm ⟨j, hnotA⟩, ?_, by simp⟩; simp [hj]
        · exact B'.2
      refine empiricalType_eq_of_counts hma_pos _ P fun c => ?_
      cases c
      · rw [hP_f]
        have hc_f : (Finset.univ.filter (fun l : Fin (m - a) => decide ((eC l).1 ∈ B'.1) = false)).card =
            m - a - b := by
          have hd_tf : Disjoint (Finset.univ.filter (fun l : Fin (m - a) => decide ((eC l).1 ∈ B'.1) = true))
              (Finset.univ.filter (fun l : Fin (m - a) => decide ((eC l).1 ∈ B'.1) = false)) :=
            Finset.disjoint_left.mpr fun l h1 h2 => by
              have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
              rw [e1] at e2; exact absurd e2 (by decide)
          have hu : Finset.univ.filter (fun l : Fin (m - a) => decide ((eC l).1 ∈ B'.1) = true) ∪
              Finset.univ.filter (fun l : Fin (m - a) => decide ((eC l).1 ∈ B'.1) = false) = Finset.univ := by
            ext l; by_cases h : (eC l).1 ∈ B'.1 <;> simp [h]
          have hc := congrArg Finset.card hu
          rw [Finset.card_union_of_disjoint hd_tf, hcnt_t', Finset.card_univ, Fintype.card_fin] at hc; omega
        rw [hc_f]
      · rw [hP_t, hcnt_t']
    · intro B1 h1 B2 h2 hEq
      have hd1 := (Finset.mem_filter.mp h1).2.1
      have hd2 := (Finset.mem_filter.mp h2).2.1
      apply Subtype.ext; ext j
      by_cases hjA : j ∈ A.1
      · simp [Finset.disjoint_left.mp hd1 hjA, Finset.disjoint_left.mp hd2 hjA]
      · have hl := congrFun hEq (eC.symm ⟨j, hjA⟩)
        simpa using hl
  have htc := typeClass_erasure_completions_le hma_pos hP_mem xB E'
  rw [Fintype.card_bool, hT_card] at htc
  have hprod_eq : ∏ l ∈ E', P (xB l) =
      ∏ j ∈ E \ A.1,
        if j ∈ B.1 then ((b : ℝ) / ((m - a : ℕ) : ℝ))
        else (((m - a - b : ℕ) : ℝ) / ((m - a : ℕ) : ℝ)) := by
    refine Finset.prod_bij (fun l _ => (eC l).1) ?_ ?_ ?_ ?_
    · intro l hl; exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hl).2, (eC l).2⟩
    · intro l₁ _ l₂ _ h; exact eC.injective (Subtype.ext h)
    · intro j hj
      refine ⟨eC.symm ⟨j, (Finset.mem_sdiff.mp hj).2⟩, ?_, by simp⟩
      simp [E', (Finset.mem_sdiff.mp hj).1]
    · intro l _
      dsimp only [xB]
      by_cases hb : (eC l).1 ∈ B.1
      · simp [hb, hP_t]
      · simp [hb, hP_f]
  rw [hprod_eq] at htc
  calc _ ≤ (((typeClass hma_pos P).filter (fun y => ∀ l ∈ E', y l = xB l)).card : ℝ) /
          (Nat.choose (m - a) b : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hle_num) (Nat.cast_nonneg _)
    _ ≤ _ := htc

/-- **Event 3b Erasure Completion Bound**:
    for fixed `(u1, ω2, ω3)` with `matchRel n ω2 ω3` and good erasure pattern `E`,
    averaging over `ω3'` matching `ω2` gives agreement probability
    `≤ (n + 1)^4 * 2^(-n * ((15/16) * HU3gU12_n - δ))`. -/
@[capacity_api]
theorem event3b_good_erasure_bound {n : ℕ} (hn : 80 ≤ n) {δ : ℝ}
    (u1 : Ω1 n) (ω2 : Ω2 n) (ω3 : Ω3 n) (hm : matchRel n ω2 ω3)
    (E : Finset (Fin n)) (hgood : isGoodErasure n δ u1 ω2 ω3 E) :
    (∑ ω3' : Ω3 n,
        if matchRel n ω2 ω3' ∧ agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2 ω3') then (1 : ℝ) else 0) /
      (d3 n : ℝ) ≤
      ((n + 1 : ℝ) ^ 4) * (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HU3gU12_n n - δ))) := by
  classical
  let E0 : Finset (Fin (10 * (n / 20) + n % 20)) :=
    Finset.univ.filter (fun j => (block0Equiv u1 j).1 ∈ E)
  let E1 : Finset (Fin (10 * (n / 20))) :=
    Finset.univ.filter (fun j => (block1Equiv u1 j).1 ∈ E)
  let S0 := Finset.univ.filter (fun B0 : { s : Finset (Fin (10 * (n / 20) + n % 20)) // s.card = n / 20 } =>
    Disjoint ω2.1.1 B0.1 ∧ ∀ j ∈ E0, decide (j ∈ B0.1) = decide (j ∈ ω3.1.1))
  let S1 := Finset.univ.filter (fun B1 : { s : Finset (Fin (10 * (n / 20))) // s.card = 6 * (n / 20) } =>
    Disjoint ω2.2.1 B1.1 ∧ ∀ j ∈ E1, decide (j ∈ B1.1) = decide (j ∈ ω3.2.1))
  have hcard_prod : (Finset.univ.filter (fun ω3' : Ω3 n =>
        matchRel n ω2 ω3' ∧ agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2 ω3'))).card = S0.card * S1.card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun ω3' _ => ω3') ?_ (fun _ _ _ _ h => h) ?_
    · intro ω3' hω3'
      obtain ⟨hm', hag⟩ := (Finset.mem_filter.mp hω3').2
      rw [Finset.mem_product]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'.1, fun j hj => ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'.2, fun j hj => ?_⟩⟩
      · have hi := hag (block0Equiv u1 j).1 (Finset.mem_filter.mp hj).2
        have hU3 := fX_inj_right (seqU2_seqU3_not_both_true u1 hm' _) (seqU2_seqU3_not_both_true u1 hm _) hi
        have hnot := (block0Equiv u1 j).2
        have heq : (block0Equiv u1).symm ⟨(block0Equiv u1 j).1, hnot⟩ = j := by
          have : (⟨(block0Equiv u1 j).1, hnot⟩ : { i : Fin n // i ∉ u1.1 }) = block0Equiv u1 j := Subtype.ext rfl
          rw [this, Equiv.symm_apply_apply]
        simpa [seqU3, hnot, heq] using hU3
      · have hi := hag (block1Equiv u1 j).1 (Finset.mem_filter.mp hj).2
        have hU3 := fX_inj_right (seqU2_seqU3_not_both_true u1 hm' _) (seqU2_seqU3_not_both_true u1 hm _) hi
        have hmem := (block1Equiv u1 j).2
        have heq : (block1Equiv u1).symm ⟨(block1Equiv u1 j).1, hmem⟩ = j := by
          have : (⟨(block1Equiv u1 j).1, hmem⟩ : { i : Fin n // i ∈ u1.1 }) = block1Equiv u1 j := Subtype.ext rfl
          rw [this, Equiv.symm_apply_apply]
        simpa [seqU3, hmem, heq] using hU3
    · intro ⟨B0, B1⟩ hB
      rw [Finset.mem_product] at hB
      obtain ⟨hd0, hag0⟩ := (Finset.mem_filter.mp hB.1).2
      obtain ⟨hd1, hag1⟩ := (Finset.mem_filter.mp hB.2).2
      refine ⟨(B0, B1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨hd0, hd1⟩, fun i hi => ?_⟩
      unfold seqX
      congr 1; unfold seqU3
      by_cases hu : i ∈ u1.1
      · simp only [hu, ↓reduceDIte]
        exact hag1 ((block1Equiv u1).symm ⟨i, hu⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi⟩)
      · simp only [hu, ↓reduceDIte]
        exact hag0 ((block0Equiv u1).symm ⟨i, hu⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi⟩)
  have hnum_eq : (∑ ω3' : Ω3 n,
        if matchRel n ω2 ω3' ∧ agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2 ω3') then (1 : ℝ) else 0) =
      (S0.card : ℝ) * (S1.card : ℝ) := by
    rw [Finset.sum_boole]; exact_mod_cast hcard_prod
  have hden_eq : (d3 n : ℝ) =
      (Nat.choose ((10 * (n / 20) + n % 20) - 6 * (n / 20)) (n / 20) : ℝ) *
      (Nat.choose (10 * (n / 20) - n / 20) (6 * (n / 20)) : ℝ) := by
    unfold d3
    have e1 : (10 * (n / 20) + n % 20) - 6 * (n / 20) = 4 * (n / 20) + n % 20 := by omega
    have e2 : 10 * (n / 20) - n / 20 = 9 * (n / 20) := by omega
    rw [e1, e2]; push_cast; rfl
  rw [hnum_eq, hden_eq, mul_div_mul_comm]
  have hb0 := disjoint_subset_erasure_bound (show 6 * (n / 20) < 10 * (n / 20) + n % 20 by omega)
    (show 6 * (n / 20) + n / 20 ≤ 10 * (n / 20) + n % 20 by omega) ω2.1 ω3.1 hm.1 E0
  have hb1 := disjoint_subset_erasure_bound (show n / 20 < 10 * (n / 20) by omega)
    (show n / 20 + 6 * (n / 20) ≤ 10 * (n / 20) by omega) ω2.2 ω3.2 hm.2 E1
  have hmul := mul_le_mul hb0 hb1 (by positivity) (by positivity)
  have hpoly : (((10 * (n / 20) + n % 20 - 6 * (n / 20) : ℕ) + 1 : ℝ) ^ 2) *
      (((10 * (n / 20) - n / 20 : ℕ) + 1 : ℝ) ^ 2) ≤ (n + 1 : ℝ) ^ 4 := by
    have h1 : (((10 * (n / 20) + n % 20 - 6 * (n / 20) : ℕ) + 1 : ℝ) ^ 2) ≤ (n + 1 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 10 * (n / 20) + n % 20 - 6 * (n / 20) + 1 ≤ n + 1 by omega)) 2
    have h2 : (((10 * (n / 20) - n / 20 : ℕ) + 1 : ℝ) ^ 2) ≤ (n + 1 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 10 * (n / 20) - n / 20 + 1 ≤ n + 1 by omega)) 2
    calc _ ≤ (n + 1 : ℝ) ^ 2 * (n + 1 : ℝ) ^ 2 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (n + 1 : ℝ) ^ 4 := by ring
  let g : Fin n → ℝ := fun i => (2 : ℝ) ^ (-(wEv3 n u1 ω2 ω3 i))
  have hprod_eq :
      (∏ j ∈ E0 \ ω2.1.1,
        if j ∈ ω3.1.1 then ((n / 20 : ℕ) : ℝ) / ((10 * (n / 20) + n % 20 - 6 * (n / 20) : ℕ) : ℝ)
        else ((10 * (n / 20) + n % 20 - 6 * (n / 20) - n / 20 : ℕ) : ℝ) /
          ((10 * (n / 20) + n % 20 - 6 * (n / 20) : ℕ) : ℝ)) *
      (∏ j ∈ E1 \ ω2.2.1,
        if j ∈ ω3.2.1 then ((6 * (n / 20) : ℕ) : ℝ) / ((10 * (n / 20) - n / 20 : ℕ) : ℝ)
        else ((10 * (n / 20) - n / 20 - 6 * (n / 20) : ℕ) : ℝ) /
          ((10 * (n / 20) - n / 20 : ℕ) : ℝ)) =
      (2 : ℝ) ^ (-(∑ i ∈ E, wEv3 n u1 ω2 ω3 i)) := by
    have hsplit_g := prod_split_blocks u1 E g
    have h0_eq : ∏ j ∈ E0, g (block0Equiv u1 j).1 =
        ∏ j ∈ E0 \ ω2.1.1,
          if j ∈ ω3.1.1 then ((n / 20 : ℕ) : ℝ) / ((10 * (n / 20) + n % 20 - 6 * (n / 20) : ℕ) : ℝ)
          else ((10 * (n / 20) + n % 20 - 6 * (n / 20) - n / 20 : ℕ) : ℝ) /
            ((10 * (n / 20) + n % 20 - 6 * (n / 20) : ℕ) : ℝ) := by
      rw [← Finset.prod_subset Finset.sdiff_subset]
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hnot2 : j ∉ ω2.1.1 := (Finset.mem_sdiff.mp hj).2
        have hnot1 : (block0Equiv u1 j).1 ∉ u1.1 := (block0Equiv u1 j).2
        have heq : (block0Equiv u1).symm ⟨(block0Equiv u1 j).1, hnot1⟩ = j := by
          have : (⟨(block0Equiv u1 j).1, hnot1⟩ : { i : Fin n // i ∉ u1.1 }) = block0Equiv u1 j := Subtype.ext rfl
          rw [this, Equiv.symm_apply_apply]
        have hu2 : seqU2 u1 ω2 (block0Equiv u1 j).1 = false := by simp [seqU2, hnot1, heq, hnot2]
        have e1 : 10 * (n / 20) + n % 20 - 6 * (n / 20) = 4 * (n / 20) + n % 20 := by omega
        have e2 : 10 * (n / 20) + n % 20 - 6 * (n / 20) - n / 20 = 3 * (n / 20) + n % 20 := by omega
        rw [e2, e1]
        dsimp only [g]; unfold wEv3; simp only [hu2, hnot1, ↓reduceIte, Bool.false_eq_true, seqU3, heq, ↓reduceDIte]
        by_cases h3 : j ∈ ω3.1.1
        · simp only [h3, decide_true, ↓reduceIte, neg_neg]
          exact Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
        · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte, neg_neg]
          exact Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
      · intro j hj hnot
        have hj2 : j ∈ ω2.1.1 := by by_contra h; exact hnot (Finset.mem_sdiff.mpr ⟨hj, h⟩)
        have hnot1 := (block0Equiv u1 j).2
        have heq : (block0Equiv u1).symm ⟨(block0Equiv u1 j).1, hnot1⟩ = j := by
          have : (⟨(block0Equiv u1 j).1, hnot1⟩ : { i : Fin n // i ∉ u1.1 }) = block0Equiv u1 j := Subtype.ext rfl
          rw [this, Equiv.symm_apply_apply]
        dsimp only [g]; unfold wEv3; simp [seqU2, hnot1, heq, hj2]
    have h1_eq : ∏ j ∈ E1, g (block1Equiv u1 j).1 =
        ∏ j ∈ E1 \ ω2.2.1,
          if j ∈ ω3.2.1 then ((6 * (n / 20) : ℕ) : ℝ) / ((10 * (n / 20) - n / 20 : ℕ) : ℝ)
          else ((10 * (n / 20) - n / 20 - 6 * (n / 20) : ℕ) : ℝ) /
            ((10 * (n / 20) - n / 20 : ℕ) : ℝ) := by
      rw [← Finset.prod_subset Finset.sdiff_subset]
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hnot2 : j ∉ ω2.2.1 := (Finset.mem_sdiff.mp hj).2
        have hmem1 : (block1Equiv u1 j).1 ∈ u1.1 := (block1Equiv u1 j).2
        have heq : (block1Equiv u1).symm ⟨(block1Equiv u1 j).1, hmem1⟩ = j := by
          have : (⟨(block1Equiv u1 j).1, hmem1⟩ : { i : Fin n // i ∈ u1.1 }) = block1Equiv u1 j := Subtype.ext rfl
          rw [this, Equiv.symm_apply_apply]
        have hu2 : seqU2 u1 ω2 (block1Equiv u1 j).1 = false := by simp [seqU2, hmem1, heq, hnot2]
        have e1 : 10 * (n / 20) - n / 20 = 9 * (n / 20) := by omega
        have e2 : 10 * (n / 20) - n / 20 - 6 * (n / 20) = 3 * (n / 20) := by omega
        have hk_ne : ((n / 20 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
        rw [e2, e1]
        dsimp only [g]; unfold wEv3; simp only [hu2, hmem1, ↓reduceIte, Bool.false_eq_true, seqU3, heq, ↓reduceDIte]
        by_cases h3 : j ∈ ω3.2.1
        · simp only [h3, decide_true, ↓reduceIte, neg_neg]
          rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (by norm_num)]; push_cast; field_simp [hk_ne]
        · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte, neg_neg]
          rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (by norm_num)]; push_cast; field_simp [hk_ne]
      · intro j hj hnot
        have hj2 : j ∈ ω2.2.1 := by by_contra h; exact hnot (Finset.mem_sdiff.mpr ⟨hj, h⟩)
        have hmem1 := (block1Equiv u1 j).2
        have heq : (block1Equiv u1).symm ⟨(block1Equiv u1 j).1, hmem1⟩ = j := by
          have : (⟨(block1Equiv u1 j).1, hmem1⟩ : { i : Fin n // i ∈ u1.1 }) = block1Equiv u1 j := Subtype.ext rfl
          rw [this, Equiv.symm_apply_apply]
        dsimp only [g]; unfold wEv3; simp [seqU2, hmem1, heq, hj2]
    rw [← h0_eq, ← h1_eq, ← hsplit_g]
    dsimp only [g]
    rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2), Finset.sum_neg_distrib]
  have hprod_nn : 0 ≤ (2 : ℝ) ^ (-(∑ i ∈ E, wEv3 n u1 ω2 ω3 i)) := by positivity
  calc _ ≤ _ := hmul
    _ = (((10 * (n / 20) + n % 20 - 6 * (n / 20) : ℕ) + 1 : ℝ) ^ 2 *
          ((10 * (n / 20) - n / 20 : ℕ) + 1 : ℝ) ^ 2) *
          (2 : ℝ) ^ (-(∑ i ∈ E, wEv3 n u1 ω2 ω3 i)) := by rw [← hprod_eq]; ring
    _ ≤ ((n + 1 : ℝ) ^ 4) * (2 : ℝ) ^ (-(∑ i ∈ E, wEv3 n u1 ω2 ω3 i)) :=
        mul_le_mul_of_nonneg_right hpoly hprod_nn
    _ ≤ ((n + 1 : ℝ) ^ 4) * (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HU3gU12_n n - δ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        linarith [hgood.2.2.1]

/-- **Event 4b Erasure Completion Bound**:
    for fixed `(u1, ω2, ω3)` with `matchRel n ω2 ω3` and good erasure pattern `E`,
    averaging over `ω2'` matching `ω3` gives agreement probability
    `≤ (n + 1)^4 * 2^(-n * ((15/16) * HU2gU13_n - δ))`. -/
@[capacity_api]
theorem event4b_good_erasure_bound {n : ℕ} (hn : 80 ≤ n) {δ : ℝ}
    (u1 : Ω1 n) (ω2 : Ω2 n) (ω3 : Ω3 n) (hm : matchRel n ω2 ω3)
    (E : Finset (Fin n)) (hgood : isGoodErasure n δ u1 ω2 ω3 E) :
    (∑ ω2' : Ω2 n,
        if matchRel n ω2' ω3 ∧ agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2' ω3) then (1 : ℝ) else 0) /
      (d2 n : ℝ) ≤
      ((n + 1 : ℝ) ^ 4) * (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HU2gU13_n n - δ))) := by
  classical
  let E0 : Finset (Fin (10 * (n / 20) + n % 20)) :=
    Finset.univ.filter (fun j => (block0Equiv u1 j).1 ∈ E)
  let E1 : Finset (Fin (10 * (n / 20))) :=
    Finset.univ.filter (fun j => (block1Equiv u1 j).1 ∈ E)
  let S0 := Finset.univ.filter (fun A0 : { s : Finset (Fin (10 * (n / 20) + n % 20)) // s.card = 6 * (n / 20) } =>
    Disjoint ω3.1.1 A0.1 ∧ ∀ j ∈ E0, decide (j ∈ A0.1) = decide (j ∈ ω2.1.1))
  let S1 := Finset.univ.filter (fun A1 : { s : Finset (Fin (10 * (n / 20))) // s.card = n / 20 } =>
    Disjoint ω3.2.1 A1.1 ∧ ∀ j ∈ E1, decide (j ∈ A1.1) = decide (j ∈ ω2.2.1))
  have hcard_prod : (Finset.univ.filter (fun ω2' : Ω2 n =>
        matchRel n ω2' ω3 ∧ agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2' ω3))).card = S0.card * S1.card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun ω2' _ => ω2') ?_ (fun _ _ _ _ h => h) ?_
    · intro ω2' hω2'
      obtain ⟨hm', hag⟩ := (Finset.mem_filter.mp hω2').2
      rw [Finset.mem_product]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'.1.symm, fun j hj => ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'.2.symm, fun j hj => ?_⟩⟩
      · have hi := hag (block0Equiv u1 j).1 (Finset.mem_filter.mp hj).2
        have hU2 := fX_inj_left (seqU2_seqU3_not_both_true u1 hm' _) (seqU2_seqU3_not_both_true u1 hm _) hi
        have hnot := (block0Equiv u1 j).2
        have heq : (block0Equiv u1).symm ⟨(block0Equiv u1 j).1, hnot⟩ = j := by
          have : (⟨(block0Equiv u1 j).1, hnot⟩ : { i : Fin n // i ∉ u1.1 }) = block0Equiv u1 j := Subtype.ext rfl
          rw [this, Equiv.symm_apply_apply]
        simpa [seqU2, hnot, heq] using hU2
      · have hi := hag (block1Equiv u1 j).1 (Finset.mem_filter.mp hj).2
        have hU2 := fX_inj_left (seqU2_seqU3_not_both_true u1 hm' _) (seqU2_seqU3_not_both_true u1 hm _) hi
        have hmem := (block1Equiv u1 j).2
        have heq : (block1Equiv u1).symm ⟨(block1Equiv u1 j).1, hmem⟩ = j := by
          have : (⟨(block1Equiv u1 j).1, hmem⟩ : { i : Fin n // i ∈ u1.1 }) = block1Equiv u1 j := Subtype.ext rfl
          rw [this, Equiv.symm_apply_apply]
        simpa [seqU2, hmem, heq] using hU2
    · intro ⟨A0, A1⟩ hA
      rw [Finset.mem_product] at hA
      obtain ⟨hd0, hag0⟩ := (Finset.mem_filter.mp hA.1).2
      obtain ⟨hd1, hag1⟩ := (Finset.mem_filter.mp hA.2).2
      refine ⟨(A0, A1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨hd0.symm, hd1.symm⟩, fun i hi => ?_⟩
      unfold seqX
      congr 1; unfold seqU2
      by_cases hu : i ∈ u1.1
      · simp only [hu, ↓reduceDIte]
        exact hag1 ((block1Equiv u1).symm ⟨i, hu⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi⟩)
      · simp only [hu, ↓reduceDIte]
        exact hag0 ((block0Equiv u1).symm ⟨i, hu⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi⟩)
  have hnum_eq : (∑ ω2' : Ω2 n,
        if matchRel n ω2' ω3 ∧ agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2' ω3) then (1 : ℝ) else 0) =
      (S0.card : ℝ) * (S1.card : ℝ) := by
    rw [Finset.sum_boole]; exact_mod_cast hcard_prod
  have hden_eq : (d2 n : ℝ) =
      (Nat.choose ((10 * (n / 20) + n % 20) - n / 20) (6 * (n / 20)) : ℝ) *
      (Nat.choose (10 * (n / 20) - 6 * (n / 20)) (n / 20) : ℝ) := by
    unfold d2
    have e1 : (10 * (n / 20) + n % 20) - n / 20 = 9 * (n / 20) + n % 20 := by omega
    have e2 : 10 * (n / 20) - 6 * (n / 20) = 4 * (n / 20) := by omega
    rw [e1, e2]; push_cast; rfl
  rw [hnum_eq, hden_eq, mul_div_mul_comm]
  have hb0 := disjoint_subset_erasure_bound (show n / 20 < 10 * (n / 20) + n % 20 by omega)
    (show n / 20 + 6 * (n / 20) ≤ 10 * (n / 20) + n % 20 by omega) ω3.1 ω2.1 hm.1.symm E0
  have hb1 := disjoint_subset_erasure_bound (show 6 * (n / 20) < 10 * (n / 20) by omega)
    (show 6 * (n / 20) + n / 20 ≤ 10 * (n / 20) by omega) ω3.2 ω2.2 hm.2.symm E1
  have hmul := mul_le_mul hb0 hb1 (by positivity) (by positivity)
  have hpoly : (((10 * (n / 20) + n % 20 - n / 20 : ℕ) + 1 : ℝ) ^ 2) *
      (((10 * (n / 20) - 6 * (n / 20) : ℕ) + 1 : ℝ) ^ 2) ≤ (n + 1 : ℝ) ^ 4 := by
    have h1 : (((10 * (n / 20) + n % 20 - n / 20 : ℕ) + 1 : ℝ) ^ 2) ≤ (n + 1 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 10 * (n / 20) + n % 20 - n / 20 + 1 ≤ n + 1 by omega)) 2
    have h2 : (((10 * (n / 20) - 6 * (n / 20) : ℕ) + 1 : ℝ) ^ 2) ≤ (n + 1 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 10 * (n / 20) - 6 * (n / 20) + 1 ≤ n + 1 by omega)) 2
    calc _ ≤ (n + 1 : ℝ) ^ 2 * (n + 1 : ℝ) ^ 2 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (n + 1 : ℝ) ^ 4 := by ring
  let g : Fin n → ℝ := fun i => (2 : ℝ) ^ (-(wEv4 n u1 ω2 ω3 i))
  have hprod_eq :
      (∏ j ∈ E0 \ ω3.1.1,
        if j ∈ ω2.1.1 then ((6 * (n / 20) : ℕ) : ℝ) / ((10 * (n / 20) + n % 20 - n / 20 : ℕ) : ℝ)
        else ((10 * (n / 20) + n % 20 - n / 20 - 6 * (n / 20) : ℕ) : ℝ) /
          ((10 * (n / 20) + n % 20 - n / 20 : ℕ) : ℝ)) *
      (∏ j ∈ E1 \ ω3.2.1,
        if j ∈ ω2.2.1 then ((n / 20 : ℕ) : ℝ) / ((10 * (n / 20) - 6 * (n / 20) : ℕ) : ℝ)
        else ((10 * (n / 20) - 6 * (n / 20) - n / 20 : ℕ) : ℝ) /
          ((10 * (n / 20) - 6 * (n / 20) : ℕ) : ℝ)) =
      (2 : ℝ) ^ (-(∑ i ∈ E, wEv4 n u1 ω2 ω3 i)) := by
    have hsplit_g := prod_split_blocks u1 E g
    have h0_eq : ∏ j ∈ E0, g (block0Equiv u1 j).1 =
        ∏ j ∈ E0 \ ω3.1.1,
          if j ∈ ω2.1.1 then ((6 * (n / 20) : ℕ) : ℝ) / ((10 * (n / 20) + n % 20 - n / 20 : ℕ) : ℝ)
          else ((10 * (n / 20) + n % 20 - n / 20 - 6 * (n / 20) : ℕ) : ℝ) /
            ((10 * (n / 20) + n % 20 - n / 20 : ℕ) : ℝ) := by
      rw [← Finset.prod_subset Finset.sdiff_subset]
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hnot3 : j ∉ ω3.1.1 := (Finset.mem_sdiff.mp hj).2
        have hnot1 : (block0Equiv u1 j).1 ∉ u1.1 := (block0Equiv u1 j).2
        have heq : (block0Equiv u1).symm ⟨(block0Equiv u1 j).1, hnot1⟩ = j := by
          have : (⟨(block0Equiv u1 j).1, hnot1⟩ : { i : Fin n // i ∉ u1.1 }) = block0Equiv u1 j := Subtype.ext rfl
          rw [this, Equiv.symm_apply_apply]
        have hu3 : seqU3 u1 ω3 (block0Equiv u1 j).1 = false := by simp [seqU3, hnot1, heq, hnot3]
        have e1 : 10 * (n / 20) + n % 20 - n / 20 = 9 * (n / 20) + n % 20 := by omega
        have e2 : 10 * (n / 20) + n % 20 - n / 20 - 6 * (n / 20) = 3 * (n / 20) + n % 20 := by omega
        rw [e2, e1]
        dsimp only [g]; unfold wEv4; simp only [hu3, hnot1, ↓reduceIte, Bool.false_eq_true, seqU2, heq, ↓reduceDIte]
        by_cases h2 : j ∈ ω2.1.1
        · simp only [h2, decide_true, ↓reduceIte, neg_neg]
          exact Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
        · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, neg_neg]
          exact Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
      · intro j hj hnot
        have hj3 : j ∈ ω3.1.1 := by by_contra h; exact hnot (Finset.mem_sdiff.mpr ⟨hj, h⟩)
        have hnot1 := (block0Equiv u1 j).2
        have heq : (block0Equiv u1).symm ⟨(block0Equiv u1 j).1, hnot1⟩ = j := by
          have : (⟨(block0Equiv u1 j).1, hnot1⟩ : { i : Fin n // i ∉ u1.1 }) = block0Equiv u1 j := Subtype.ext rfl
          rw [this, Equiv.symm_apply_apply]
        dsimp only [g]; unfold wEv4; simp [seqU3, hnot1, heq, hj3]
    have h1_eq : ∏ j ∈ E1, g (block1Equiv u1 j).1 =
        ∏ j ∈ E1 \ ω3.2.1,
          if j ∈ ω2.2.1 then ((n / 20 : ℕ) : ℝ) / ((10 * (n / 20) - 6 * (n / 20) : ℕ) : ℝ)
          else ((10 * (n / 20) - 6 * (n / 20) - n / 20 : ℕ) : ℝ) /
            ((10 * (n / 20) - 6 * (n / 20) : ℕ) : ℝ) := by
      rw [← Finset.prod_subset Finset.sdiff_subset]
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hnot3 : j ∉ ω3.2.1 := (Finset.mem_sdiff.mp hj).2
        have hmem1 : (block1Equiv u1 j).1 ∈ u1.1 := (block1Equiv u1 j).2
        have heq : (block1Equiv u1).symm ⟨(block1Equiv u1 j).1, hmem1⟩ = j := by
          have : (⟨(block1Equiv u1 j).1, hmem1⟩ : { i : Fin n // i ∈ u1.1 }) = block1Equiv u1 j := Subtype.ext rfl
          rw [this, Equiv.symm_apply_apply]
        have hu3 : seqU3 u1 ω3 (block1Equiv u1 j).1 = false := by simp [seqU3, hmem1, heq, hnot3]
        have e1 : 10 * (n / 20) - 6 * (n / 20) = 4 * (n / 20) := by omega
        have e2 : 10 * (n / 20) - 6 * (n / 20) - n / 20 = 3 * (n / 20) := by omega
        have hk_ne : ((n / 20 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
        rw [e2, e1]
        dsimp only [g]; unfold wEv4; simp only [hu3, hmem1, ↓reduceIte, Bool.false_eq_true, seqU2, heq, ↓reduceDIte]
        by_cases h2 : j ∈ ω2.2.1
        · simp only [h2, decide_true, ↓reduceIte, neg_neg]
          rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (by norm_num)]; push_cast; field_simp [hk_ne]
        · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, neg_neg]
          rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (by norm_num)]; push_cast; field_simp [hk_ne]
      · intro j hj hnot
        have hj3 : j ∈ ω3.2.1 := by by_contra h; exact hnot (Finset.mem_sdiff.mpr ⟨hj, h⟩)
        have hmem1 := (block1Equiv u1 j).2
        have heq : (block1Equiv u1).symm ⟨(block1Equiv u1 j).1, hmem1⟩ = j := by
          have : (⟨(block1Equiv u1 j).1, hmem1⟩ : { i : Fin n // i ∈ u1.1 }) = block1Equiv u1 j := Subtype.ext rfl
          rw [this, Equiv.symm_apply_apply]
        dsimp only [g]; unfold wEv4; simp [seqU3, hmem1, heq, hj3]
    rw [← h0_eq, ← h1_eq, ← hsplit_g]
    dsimp only [g]
    rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2), Finset.sum_neg_distrib]
  have hprod_nn : 0 ≤ (2 : ℝ) ^ (-(∑ i ∈ E, wEv4 n u1 ω2 ω3 i)) := by positivity
  calc _ ≤ _ := hmul
    _ = (((10 * (n / 20) + n % 20 - n / 20 : ℕ) + 1 : ℝ) ^ 2 *
          ((10 * (n / 20) - 6 * (n / 20) : ℕ) + 1 : ℝ) ^ 2) *
          (2 : ℝ) ^ (-(∑ i ∈ E, wEv4 n u1 ω2 ω3 i)) := by rw [← hprod_eq]; ring
    _ ≤ ((n + 1 : ℝ) ^ 4) * (2 : ℝ) ^ (-(∑ i ∈ E, wEv4 n u1 ω2 ω3 i)) :=
        mul_le_mul_of_nonneg_right hpoly hprod_nn
    _ ≤ ((n + 1 : ℝ) ^ 4) * (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HU2gU13_n n - δ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        linarith [hgood.2.2.2]

end

end InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport
