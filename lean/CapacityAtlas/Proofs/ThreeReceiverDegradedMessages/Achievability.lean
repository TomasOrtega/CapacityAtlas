/-
Copyright 2026 the agentic-information-theory contributors
SPDX-License-Identifier: Apache-2.0

Adapted from gokhanmergen/agentic-information-theory at 9ccdd654b096ee8e245964f1b67731eaf3e7b42b.
Upstream file: lean/InfoTheory/Solutions/DegradedMessageSetsBcThreeReceiversSupport/Achievability.lean.
Imports and declaration metadata adapted for Capacity Atlas.
-/

import CapacityAtlas.Proofs.ThreeReceiverDegradedMessages.ErasureBounds

/-!
# Achievability of `(R0_wit, R1_wit) = (0.2545, 1.2144)` on `W_eb`

Proves `(R0_wit, R1_wit) ∈ dms3CapacityRegion W_eb` by random constant-composition
codebook generation with uniform tie-breaking over matching codeword pairs, combining:
1. Encoding failure via Lemma 1 (`matching_empty_prob_le`).
2. Receiver 2 & 3 collision probabilities via `rec2_collision_prob` and `rec3_collision_prob`.
3. Pointwise bad-erasure Chebyshev concentration (`bad_erasure_prob_le`, outside the message union bound).
4. Pointwise product-measure domination for Receiver 1 Events 1, 2, 3a, 3b, 4a, 4b via Lemma 2
   (`inv_sq_Srest_le`, `tieBreak_single_le`, `tieBreak_distinct_le`, `tieBreak_collide_le`) and
   exact type-class erasure completion bounds (`event1_good_erasure_bound`, `event2_good_erasure_bound`,
   `event3b_good_erasure_bound`, `event4b_good_erasure_bound`).
5. Deterministic code extraction by averaging the joint codebook and tie-breaking law.
-/

open scoped BigOperators Nat
open CapacityAtlas InfoTheory.Problems.DegradedMessageSetsBcThreeReceivers Filter Topology

namespace InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport

noncomputable section

/-! ### 1. Generic Marginalization Helpers for Product Averages & Tie-Breaking Tables -/

private lemma finAvg_codebook_pair222 {α β γ ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    {i₁ i₁' : ι₁} (h1 : i₁ ≠ i₁') {i₂ i₂' : ι₂} (h2 : i₂ ≠ i₂') {i₃ i₃' : ι₃} (h3 : i₃ ≠ i₃')
    (g : α → α → β → β → γ → γ → ℝ) :
    finAvg (fun C : (ι₁ → α) × (ι₂ → β) × (ι₃ → γ) =>
      g (C.1 i₁) (C.1 i₁') (C.2.1 i₂) (C.2.1 i₂') (C.2.2 i₃) (C.2.2 i₃')) =
    finAvg (fun a : α => finAvg (fun a' : α => finAvg (fun b : β => finAvg (fun b' : β =>
      finAvg (fun c : γ => finAvg (fun c' : γ => g a a' b b' c c')))))) := by
  rw [finAvg_prod]
  have hf1 : ∀ f1 : ι₁ → α,
      finAvg (fun p : (ι₂ → β) × (ι₃ → γ) => g (f1 i₁) (f1 i₁') (p.1 i₂) (p.1 i₂') (p.2 i₃) (p.2 i₃')) =
      finAvg (fun b : β => finAvg (fun b' : β => finAvg (fun c : γ => finAvg (fun c' : γ =>
        g (f1 i₁) (f1 i₁') b b' c c')))) := fun f1 => by
    rw [finAvg_prod]
    have hf2 : ∀ f2 : ι₂ → β,
        finAvg (fun f3 : ι₃ → γ => g (f1 i₁) (f1 i₁') (f2 i₂) (f2 i₂') (f3 i₃) (f3 i₃')) =
        finAvg (fun c : γ => finAvg (fun c' : γ => g (f1 i₁) (f1 i₁') (f2 i₂) (f2 i₂') c c')) := fun f2 => by
      rw [finAvg_pi_two_coords h3 (fun c c' => g (f1 i₁) (f1 i₁') (f2 i₂) (f2 i₂') c c')]
    simp_rw [hf2]
    rw [finAvg_pi_two_coords h2 (fun b b' => finAvg (fun c => finAvg (fun c' => g (f1 i₁) (f1 i₁') b b' c c')))]
  simp_rw [hf1]
  rw [finAvg_pi_two_coords h1 (fun a a' => finAvg (fun b => finAvg (fun b' => finAvg (fun c => finAvg (fun c' => g a a' b b' c c')))))]

private lemma finAvg_codebook_pair111 {α β γ ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    (i₁ : ι₁) (i₂ : ι₂) (i₃ : ι₃) (g : α → β → γ → ℝ) :
    finAvg (fun C : (ι₁ → α) × (ι₂ → β) × (ι₃ → γ) => g (C.1 i₁) (C.2.1 i₂) (C.2.2 i₃)) =
    finAvg (fun a : α => finAvg (fun b : β => finAvg (fun c : γ => g a b c))) := by
  rw [finAvg_prod]
  have hf1 : ∀ f1 : ι₁ → α,
      finAvg (fun p : (ι₂ → β) × (ι₃ → γ) => g (f1 i₁) (p.1 i₂) (p.2 i₃)) =
      finAvg (fun b : β => finAvg (fun c : γ => g (f1 i₁) b c)) := fun f1 => by
    rw [finAvg_prod]
    have hf2 : ∀ f2 : ι₂ → β,
        finAvg (fun f3 : ι₃ → γ => g (f1 i₁) (f2 i₂) (f3 i₃)) =
        finAvg (fun c : γ => g (f1 i₁) (f2 i₂) c) := fun f2 =>
      finAvg_pi_coord i₃ (fun c => g (f1 i₁) (f2 i₂) c)
    simp_rw [hf2]
    exact finAvg_pi_coord i₂ (fun b => finAvg (fun c => g (f1 i₁) b c))
  simp_rw [hf1]
  exact finAvg_pi_coord i₁ (fun a => finAvg (fun b => finAvg (fun c => g a b c)))

private lemma finAvg_codebook_pair221 {α β γ ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    {i₁ i₁' : ι₁} (h1 : i₁ ≠ i₁') {i₂ i₂' : ι₂} (h2 : i₂ ≠ i₂') (i₃ : ι₃)
    (g : α → α → β → β → γ → ℝ) :
    finAvg (fun C : (ι₁ → α) × (ι₂ → β) × (ι₃ → γ) =>
      g (C.1 i₁) (C.1 i₁') (C.2.1 i₂) (C.2.1 i₂') (C.2.2 i₃)) =
    finAvg (fun a : α => finAvg (fun a' : α => finAvg (fun b : β => finAvg (fun b' : β =>
      finAvg (fun c : γ => g a a' b b' c))))) := by
  rw [finAvg_prod]
  have hf1 : ∀ f1 : ι₁ → α,
      finAvg (fun p : (ι₂ → β) × (ι₃ → γ) => g (f1 i₁) (f1 i₁') (p.1 i₂) (p.1 i₂') (p.2 i₃)) =
      finAvg (fun b : β => finAvg (fun b' : β => finAvg (fun c : γ =>
        g (f1 i₁) (f1 i₁') b b' c))) := fun f1 => by
    rw [finAvg_prod]
    have hf2 : ∀ f2 : ι₂ → β,
        finAvg (fun f3 : ι₃ → γ => g (f1 i₁) (f1 i₁') (f2 i₂) (f2 i₂') (f3 i₃)) =
        finAvg (fun c : γ => g (f1 i₁) (f1 i₁') (f2 i₂) (f2 i₂') c) := fun f2 =>
      finAvg_pi_coord i₃ (fun c => g (f1 i₁) (f1 i₁') (f2 i₂) (f2 i₂') c)
    simp_rw [hf2]
    rw [finAvg_pi_two_coords h2 (fun b b' => finAvg (fun c => g (f1 i₁) (f1 i₁') b b' c))]
  simp_rw [hf1]
  rw [finAvg_pi_two_coords h1 (fun a a' => finAvg (fun b => finAvg (fun b' => finAvg (fun c => g a a' b b' c))))]

private lemma finAvg_codebook_pair212 {α β γ ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    {i₁ i₁' : ι₁} (h1 : i₁ ≠ i₁') (i₂ : ι₂) {i₃ i₃' : ι₃} (h3 : i₃ ≠ i₃')
    (g : α → α → β → γ → γ → ℝ) :
    finAvg (fun C : (ι₁ → α) × (ι₂ → β) × (ι₃ → γ) =>
      g (C.1 i₁) (C.1 i₁') (C.2.1 i₂) (C.2.2 i₃) (C.2.2 i₃')) =
    finAvg (fun a : α => finAvg (fun a' : α => finAvg (fun b : β =>
      finAvg (fun c : γ => finAvg (fun c' : γ => g a a' b c c'))))) := by
  rw [finAvg_prod]
  have hf1 : ∀ f1 : ι₁ → α,
      finAvg (fun p : (ι₂ → β) × (ι₃ → γ) => g (f1 i₁) (f1 i₁') (p.1 i₂) (p.2 i₃) (p.2 i₃')) =
      finAvg (fun b : β => finAvg (fun c : γ => finAvg (fun c' : γ =>
        g (f1 i₁) (f1 i₁') b c c'))) := fun f1 => by
    rw [finAvg_prod]
    have hf2 : ∀ f2 : ι₂ → β,
        finAvg (fun f3 : ι₃ → γ => g (f1 i₁) (f1 i₁') (f2 i₂) (f3 i₃) (f3 i₃')) =
        finAvg (fun c : γ => finAvg (fun c' : γ => g (f1 i₁) (f1 i₁') (f2 i₂) c c')) := fun f2 => by
      rw [finAvg_pi_two_coords h3 (fun c c' => g (f1 i₁) (f1 i₁') (f2 i₂) c c')]
    simp_rw [hf2]
    exact finAvg_pi_coord i₂ (fun b => finAvg (fun c => finAvg (fun c' => g (f1 i₁) (f1 i₁') b c c')))
  simp_rw [hf1]
  rw [finAvg_pi_two_coords h1 (fun a a' => finAvg (fun b => finAvg (fun c => finAvg (fun c' => g a a' b c c'))))]

private lemma finAvg_codebook_pair122 {α β γ ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    (i₁ : ι₁) {i₂ i₂' : ι₂} (h2 : i₂ ≠ i₂') {i₃ i₃' : ι₃} (h3 : i₃ ≠ i₃')
    (g : α → β → β → γ → γ → ℝ) :
    finAvg (fun C : (ι₁ → α) × (ι₂ → β) × (ι₃ → γ) =>
      g (C.1 i₁) (C.2.1 i₂) (C.2.1 i₂') (C.2.2 i₃) (C.2.2 i₃')) =
    finAvg (fun a : α => finAvg (fun b : β => finAvg (fun b' : β =>
      finAvg (fun c : γ => finAvg (fun c' : γ => g a b b' c c'))))) := by
  rw [finAvg_prod]
  have hf1 : ∀ f1 : ι₁ → α,
      finAvg (fun p : (ι₂ → β) × (ι₃ → γ) => g (f1 i₁) (p.1 i₂) (p.1 i₂') (p.2 i₃) (p.2 i₃')) =
      finAvg (fun b : β => finAvg (fun b' : β => finAvg (fun c : γ => finAvg (fun c' : γ =>
        g (f1 i₁) b b' c c')))) := fun f1 => by
    rw [finAvg_prod]
    have hf2 : ∀ f2 : ι₂ → β,
        finAvg (fun f3 : ι₃ → γ => g (f1 i₁) (f2 i₂) (f2 i₂') (f3 i₃) (f3 i₃')) =
        finAvg (fun c : γ => finAvg (fun c' : γ => g (f1 i₁) (f2 i₂) (f2 i₂') c c')) := fun f2 => by
      rw [finAvg_pi_two_coords h3 (fun c c' => g (f1 i₁) (f2 i₂) (f2 i₂') c c')]
    simp_rw [hf2]
    rw [finAvg_pi_two_coords h2 (fun b b' => finAvg (fun c => finAvg (fun c' => g (f1 i₁) b b' c c')))]
  simp_rw [hf1]
  exact finAvg_pi_coord i₁ (fun a => finAvg (fun b => finAvg (fun b' => finAvg (fun c => finAvg (fun c' => g a b b' c c')))))

private lemma finAvg_codebook_pair112 {α β γ ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    (i₁ : ι₁) (i₂ : ι₂) {i₃ i₃' : ι₃} (h3 : i₃ ≠ i₃')
    (g : α → β → γ → γ → ℝ) :
    finAvg (fun C : (ι₁ → α) × (ι₂ → β) × (ι₃ → γ) =>
      g (C.1 i₁) (C.2.1 i₂) (C.2.2 i₃) (C.2.2 i₃')) =
    finAvg (fun a : α => finAvg (fun b : β => finAvg (fun c : γ × γ => g a b c.1 c.2))) := by
  rw [finAvg_prod]
  have hf1 : ∀ f1 : ι₁ → α,
      finAvg (fun p : (ι₂ → β) × (ι₃ → γ) => g (f1 i₁) (p.1 i₂) (p.2 i₃) (p.2 i₃')) =
      finAvg (fun b : β => finAvg (fun c : γ × γ => g (f1 i₁) b c.1 c.2)) := fun f1 => by
    rw [finAvg_prod]
    have hf2 : ∀ f2 : ι₂ → β,
        finAvg (fun f3 : ι₃ → γ => g (f1 i₁) (f2 i₂) (f3 i₃) (f3 i₃')) =
        finAvg (fun c : γ × γ => g (f1 i₁) (f2 i₂) c.1 c.2) := fun f2 =>
      (finAvg_pi_two_coords h3 (fun c c' => g (f1 i₁) (f2 i₂) c c')).trans (finAvg_prod (fun p : γ × γ => g (f1 i₁) (f2 i₂) p.1 p.2)).symm
    simp_rw [hf2]
    exact finAvg_pi_coord i₂ (fun b => finAvg (fun c : γ × γ => g (f1 i₁) b c.1 c.2))
  simp_rw [hf1]
  exact finAvg_pi_coord i₁ (fun a => finAvg (fun b => finAvg (fun c : γ × γ => g a b c.1 c.2)))

private lemma finAvg_codebook_pair121 {α β γ ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    (i₁ : ι₁) {i₂ i₂' : ι₂} (h2 : i₂ ≠ i₂') (i₃ : ι₃)
    (g : α → β → β → γ → ℝ) :
    finAvg (fun C : (ι₁ → α) × (ι₂ → β) × (ι₃ → γ) =>
      g (C.1 i₁) (C.2.1 i₂) (C.2.1 i₂') (C.2.2 i₃)) =
    finAvg (fun a : α => finAvg (fun b : β × β => finAvg (fun c : γ => g a b.1 b.2 c))) := by
  rw [finAvg_prod]
  have hf1 : ∀ f1 : ι₁ → α,
      finAvg (fun p : (ι₂ → β) × (ι₃ → γ) => g (f1 i₁) (p.1 i₂) (p.1 i₂') (p.2 i₃)) =
      finAvg (fun b : β × β => finAvg (fun c : γ => g (f1 i₁) b.1 b.2 c)) := fun f1 => by
    rw [finAvg_prod]
    have hf2 : ∀ f2 : ι₂ → β,
        finAvg (fun f3 : ι₃ → γ => g (f1 i₁) (f2 i₂) (f2 i₂') (f3 i₃)) =
        finAvg (fun c : γ => g (f1 i₁) (f2 i₂) (f2 i₂') c) := fun f2 =>
      finAvg_pi_coord i₃ (fun c => g (f1 i₁) (f2 i₂) (f2 i₂') c)
    simp_rw [hf2]
    exact (finAvg_pi_two_coords h2 (fun b b' => finAvg (fun c => g (f1 i₁) b b' c))).trans (finAvg_prod (fun p : β × β => finAvg (fun c => g (f1 i₁) p.1 p.2 c))).symm
  simp_rw [hf1]
  exact finAvg_pi_coord i₁ (fun a => finAvg (fun b : β × β => finAvg (fun c => g a b.1 b.2 c)))


private lemma finset_sum_swap_4_4 {ι₁ ι₂ ι₃ ι₄ α β γ δ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : ι₁ → ι₂ → ι₃ → ι₄ → α → β → γ → δ → ℝ) :
    (∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, ∑ a, ∑ b, ∑ c, ∑ d, f i₁ i₂ i₃ i₄ a b c d) =
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, f i₁ i₂ i₃ i₄ a b c d := by
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (i : ι₁ × ι₂ × ι₃ × ι₄) (a : α × β × γ × δ) =>
        f i.1 i.2.1 i.2.2.1 i.2.2.2 a.1 a.2.1 a.2.2.1 a.2.2.2))

private lemma finset_sum_swap_3_3 {ι₁ ι₂ ι₃ α β γ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype α] [Fintype β] [Fintype γ]
    (f : ι₁ → ι₂ → ι₃ → α → β → γ → ℝ) :
    (∑ i₁, ∑ i₂, ∑ i₃, ∑ a, ∑ b, ∑ c, f i₁ i₂ i₃ a b c) =
    ∑ a, ∑ b, ∑ c, ∑ i₁, ∑ i₂, ∑ i₃, f i₁ i₂ i₃ a b c := by
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (i : ι₁ × ι₂ × ι₃) (a : α × β × γ) =>
        f i.1 i.2.1 i.2.2 a.1 a.2.1 a.2.2))

/-! ### 2. Codebook, Tie-Breaking Table Distribution, and Deterministic Code -/

/-- Index for the common message and the two satellite bins. -/
abbrev Idx (M0 MS2 MS3 : ℕ) := Fin M0 × Fin MS2 × Fin MS3

/-- Cloud centers and satellite codewords for one length-`n` codebook. -/
abbrev Codebook (n M0 MS2 MS3 N2 N3 : ℕ) :=
  (Fin M0 → Ω1 n) ×
  (Fin M0 × Fin MS2 → Fin N2 → Ω2 n) ×
  (Fin M0 × Fin MS3 → Fin N3 → Ω3 n)

/-- The selected matching satellite pair in each product bin, if any. -/
abbrev TieTable (M0 MS2 MS3 N2 N3 : ℕ) :=
  Idx M0 MS2 MS3 → Option (Fin N2 × Fin N3)

private def binChoice {n M0 MS2 MS3 N2 N3 : ℕ}
    (C : Codebook n M0 MS2 MS3 N2 N3) (idx : Idx M0 MS2 MS3) :=
  matchingChoice (matchRel n) (C.2.1 (idx.1, idx.2.1)) (C.2.2 (idx.1, idx.2.2))

private lemma binChoice_some {n M0 MS2 MS3 N2 N3 : ℕ}
    (C : Codebook n M0 MS2 MS3 N2 N3) (idx : Idx M0 MS2 MS3) (p : Fin N2 × Fin N3) :
    binChoice C idx (some p) = selProb (matchRel n)
      (C.2.1 (idx.1, idx.2.1)) (C.2.2 (idx.1, idx.2.2)) p.1 p.2 := rfl

/-- Independent tie-breaking choices across all bins of a fixed codebook. -/
def tableLaw {n M0 MS2 MS3 N2 N3 : ℕ} (C : Codebook n M0 MS2 MS3 N2 N3) :
    FiniteDistribution (TieTable M0 MS2 MS3 N2 N3) :=
  FiniteDistribution.productFamily (binChoice C)

private lemma sum_tableLaw_pair {n M0 MS2 MS3 N2 N3 : ℕ}
    (C : Codebook n M0 MS2 MS3 N2 N3) {i j : Idx M0 MS2 MS3} (hne : i ≠ j)
    (g : Option (Fin N2 × Fin N3) → Option (Fin N2 × Fin N3) → ℝ) :
    ∑ τ, tableLaw C τ * g (τ i) (τ j) =
      ∑ a, ∑ b, binChoice C i a * binChoice C j b * g a b := by
  rw [← FiniteDistribution.sum_map_mul (tableLaw C) (fun τ => (τ i, τ j)) (fun pair => g pair.1 pair.2),
    tableLaw, FiniteDistribution.map_productFamily_eval_pair _ hne, Fintype.sum_prod_type]
  rfl

/-- A tie-breaking table `τ` is valid for `C` if every `some (j, k)` is an actual matching pair. -/
def validTable {n M0 MS2 MS3 N2 N3 : ℕ}
    (C : Codebook n M0 MS2 MS3 N2 N3) (τ : TieTable M0 MS2 MS3 N2 N3) : Prop :=
  ∀ idx : Idx M0 MS2 MS3, ∀ p : Fin N2 × Fin N3, τ idx = some p →
    matchRel n (C.2.1 (idx.1, idx.2.1) p.1) (C.2.2 (idx.1, idx.2.2) p.2)

private lemma tableLaw_eq_zero_of_not_valid {n M0 MS2 MS3 N2 N3 : ℕ}
    (C : Codebook n M0 MS2 MS3 N2 N3) (τ : TieTable M0 MS2 MS3 N2 N3)
    (h : ¬ validTable C τ) : tableLaw C τ = 0 := by
  unfold validTable at h; push Not at h
  obtain ⟨idx, p, hτ, hnm⟩ := h
  change (∏ idx, binChoice C idx (τ idx)) = 0
  refine Finset.prod_eq_zero (Finset.mem_univ idx) ?_
  rw [hτ]; simp [binChoice_some, selProb_apply, hnm]

/-- Codeword assigned to `(m0, s2, s3)` by `(C, τ)`. -/
def codewordOf {n M0 MS2 MS3 N2 N3 : ℕ}
    (C : Codebook n M0 MS2 MS3 N2 N3) (τ : TieTable M0 MS2 MS3 N2 N3)
    (idx : Idx M0 MS2 MS3) : Fin n → Fin 3 :=
  match τ idx with
  | some p => seqX (C.1 idx.1) (C.2.1 (idx.1, idx.2.1) p.1) (C.2.2 (idx.1, idx.2.2) p.2)
  | none => fun _ => 0

/-- Deterministic encoder from `(C, τ)` and an injection `ι : Fin M1 ↪ Fin MS2 × Fin MS3`. -/
def encOf {n M0 M1 MS2 MS3 N2 N3 : ℕ}
    (C : Codebook n M0 MS2 MS3 N2 N3) (τ : TieTable M0 MS2 MS3 N2 N3)
    (ι : Fin M1 ↪ Fin MS2 × Fin MS3) : Fin M0 → Fin M1 → Fin n → Fin 3 :=
  fun m0 m1 => codewordOf C τ (m0, (ι m1).1, (ι m1).2)

/-- Deterministic Decoder 1: unique valid `(m0, m1)` with `(τ (m0, ι m1)).isSome` consistent with `y1`. -/
def dec1Of {n M0 M1 MS2 MS3 N2 N3 : ℕ} (hM0 : 0 < M0) (hM1 : 0 < M1)
    (C : Codebook n M0 MS2 MS3 N2 N3) (τ : TieTable M0 MS2 MS3 N2 N3)
    (ι : Fin M1 ↪ Fin MS2 × Fin MS3) (y1 : Fin n → Fin 4) : Fin M0 × Fin M1 :=
  let S := Finset.univ.filter (fun p : Fin M0 × Fin M1 =>
    (τ (p.1, (ι p.2).1, (ι p.2).2)).isSome ∧
    ∀ i : Fin n, y1 i ≠ 3 → (encOf C τ ι p.1 p.2 i).castSucc = y1 i)
  if h : S.card = 1 then (Finset.card_eq_one.mp h).choose else (⟨0, hM0⟩, ⟨0, hM1⟩)

/-- Deterministic Decoder 2: unique `m0` having a `U2`-codeword matching `y2`. -/
def dec2Of {n M0 MS2 MS3 N2 N3 : ℕ} (hM0 : 0 < M0)
    (C : Codebook n M0 MS2 MS3 N2 N3) (y2 : Fin n → Fin 2) : Fin M0 :=
  let S := Finset.univ.filter (fun m0 : Fin M0 =>
    ∃ s2 : Fin MS2, ∃ j : Fin N2, ∀ i : Fin n,
      (if seqU2 (C.1 m0) (C.2.1 (m0, s2) j) i then (1 : Fin 2) else 0) = y2 i)
  if h : S.card = 1 then (Finset.card_eq_one.mp h).choose else ⟨0, hM0⟩

/-- Deterministic Decoder 3: unique `m0` having a `U3`-codeword matching `y3`. -/
def dec3Of {n M0 MS2 MS3 N2 N3 : ℕ} (hM0 : 0 < M0)
    (C : Codebook n M0 MS2 MS3 N2 N3) (y3 : Fin n → Fin 2) : Fin M0 :=
  let S := Finset.univ.filter (fun m0 : Fin M0 =>
    ∃ s3 : Fin MS3, ∃ k : Fin N3, ∀ i : Fin n,
      (if seqU3 (C.1 m0) (C.2.2 (m0, s3) k) i then (1 : Fin 2) else 0) = y3 i)
  if h : S.card = 1 then (Finset.card_eq_one.mp h).choose else ⟨0, hM0⟩

private def codeOf {n M0 M1 MS2 MS3 N2 N3 : ℕ} (hM0 : 0 < M0) (hM1 : 0 < M1)
    (C : Codebook n M0 MS2 MS3 N2 N3) (τ : TieTable M0 MS2 MS3 N2 N3)
    (ι : Fin M1 ↪ Fin MS2 × Fin MS3) : Code (Fin 3) (Fin 4) (Fin 2) (Fin 2) n where
  common := M0
  privateMessages := M1
  common_pos := hM0
  privateMessages_pos := hM1
  encode := encOf C τ ι
  decode₁ := dec1Of hM0 hM1 C τ ι
  decode₂ := dec2Of hM0 C
  decode₃ := dec3Of hM0 C

/-! ### 3. Pointwise Error Decomposition for Fixed `(C, τ)` and `(m0, m1)` -/

private lemma dec1Of_err_implies {n M0 M1 MS2 MS3 N2 N3 : ℕ} (hM0 : 0 < M0) (hM1 : 0 < M1)
    (C : Codebook n M0 MS2 MS3 N2 N3) (τ : TieTable M0 MS2 MS3 N2 N3)
    (ι : Fin M1 ↪ Fin MS2 × Fin MS3) (m0 : Fin M0) (m1 : Fin M1)
    {p : Fin N2 × Fin N3} (hτ : τ (m0, (ι m1).1, (ι m1).2) = some p)
    (E : Finset (Fin n))
    (herr : dec1Of hM0 hM1 C τ ι (eraseAt E (encOf C τ ι m0 m1)) ≠ (m0, m1)) :
    ∃ idx' : Idx M0 MS2 MS3, idx' ≠ (m0, (ι m1).1, (ι m1).2) ∧
      ∃ p' : Fin N2 × Fin N3, τ idx' = some p' ∧
        agreeOn E (encOf C τ ι m0 m1) (codewordOf C τ idx') := by
  let y1 := eraseAt E (encOf C τ ι m0 m1)
  let S := Finset.univ.filter (fun q : Fin M0 × Fin M1 =>
    (τ (q.1, (ι q.2).1, (ι q.2).2)).isSome ∧
    ∀ i : Fin n, y1 i ≠ 3 → (encOf C τ ι q.1 q.2 i).castSucc = y1 i)
  have hmem : (m0, m1) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hτ, Option.isSome_some, true_and]
    intro i hi
    dsimp only [y1, eraseAt] at hi ⊢
    by_cases hiE : i ∈ E
    · simp [hiE]
    · simp [hiE] at hi
  by_contra hno
  push Not at hno
  have hS_eq : S = {(m0, m1)} := by
    ext ⟨m0', m1'⟩
    simp only [Finset.mem_singleton]
    constructor
    · intro hq
      by_contra hne
      have hidx_ne : (m0', (ι m1').1, (ι m1').2) ≠ (m0, (ι m1).1, (ι m1).2) := by
        intro heq; apply hne
        have hm0 : m0' = m0 := (Prod.mk.inj heq).1
        have hpair : ι m1' = ι m1 := Prod.ext (Prod.mk.inj (Prod.mk.inj heq).2).1
          (Prod.mk.inj (Prod.mk.inj heq).2).2
        exact Prod.ext hm0 (ι.injective hpair)
      obtain ⟨hsome, hcons⟩ := (Finset.mem_filter.mp hq).2
      obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.mp hsome
      apply hno (m0', (ι m1').1, (ι m1').2) hidx_ne p' hp'
      intro i hiE
      have hne3 : y1 i ≠ 3 := by
        dsimp only [y1, eraseAt]; simp only [hiE, ↓reduceIte]
        exact (Fin.castSucc_lt_last _).ne
      have hc := hcons i hne3
      dsimp only [y1, eraseAt] at hc; simp only [hiE, ↓reduceIte] at hc
      exact Fin.castSucc_injective 3 hc
    · intro h; rw [h]; exact hmem
  have hcard1 : S.card = 1 := by rw [hS_eq, Finset.card_singleton]
  have hdec : dec1Of hM0 hM1 C τ ι y1 = (m0, m1) := by
    unfold dec1Of
    change (if h : S.card = 1 then (Finset.card_eq_one.mp h).choose else (⟨0, hM0⟩, ⟨0, hM1⟩)) = (m0, m1)
    simp only [hcard1, ↓reduceDIte]
    have hch := (Finset.card_eq_one.mp hcard1).choose_spec
    exact Finset.singleton_injective (hch.symm.trans hS_eq)
  exact herr hdec

private lemma dec2Of_err_implies {n M0 MS2 MS3 N2 N3 : ℕ} (hM0 : 0 < M0)
    (C : Codebook n M0 MS2 MS3 N2 N3) (m0 : Fin M0) (s2 : Fin MS2) (j : Fin N2)
    {ω3 : Ω3 n} (hm : matchRel n (C.2.1 (m0, s2) j) ω3)
    (herr : dec2Of hM0 C (fun i => f2 (seqX (C.1 m0) (C.2.1 (m0, s2) j) ω3 i)) ≠ m0) :
    ∃ m0' : Fin M0, m0' ≠ m0 ∧ ∃ s2' : Fin MS2, ∃ j' : Fin N2,
      seqU2 (C.1 m0') (C.2.1 (m0', s2') j') = seqU2 (C.1 m0) (C.2.1 (m0, s2) j) := by
  let y2 : Fin n → Fin 2 := fun i => f2 (seqX (C.1 m0) (C.2.1 (m0, s2) j) ω3 i)
  let S := Finset.univ.filter (fun m0' : Fin M0 =>
    ∃ s2' : Fin MS2, ∃ j' : Fin N2, ∀ i : Fin n,
      (if seqU2 (C.1 m0') (C.2.1 (m0', s2') j') i then (1 : Fin 2) else 0) = y2 i)
  have hmem : m0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨s2, j, fun i => (f2_seqX (C.1 m0) hm i).symm⟩
  by_contra hno
  push Not at hno
  have hS_eq : S = {m0} := by
    ext m0'
    simp only [Finset.mem_singleton]
    constructor
    · intro hq
      by_contra hne
      obtain ⟨s2', j', hmatch⟩ := (Finset.mem_filter.mp hq).2
      apply hno m0' hne s2' j'
      funext i
      have h1 := hmatch i
      dsimp only [y2] at h1
      rw [f2_seqX (C.1 m0) hm i] at h1
      cases a : seqU2 (C.1 m0') (C.2.1 (m0', s2') j') i <;>
        cases b : seqU2 (C.1 m0) (C.2.1 (m0, s2) j) i <;> simp_all
    · rintro rfl; exact hmem
  have hcard1 : S.card = 1 := by rw [hS_eq, Finset.card_singleton]
  have hdec : dec2Of hM0 C y2 = m0 := by
    unfold dec2Of
    change (if h : S.card = 1 then (Finset.card_eq_one.mp h).choose else ⟨0, hM0⟩) = m0
    simp only [hcard1, ↓reduceDIte]
    have hch := (Finset.card_eq_one.mp hcard1).choose_spec
    exact Finset.singleton_injective (hch.symm.trans hS_eq)
  exact herr hdec

private lemma dec3Of_err_implies {n M0 MS2 MS3 N2 N3 : ℕ} (hM0 : 0 < M0)
    (C : Codebook n M0 MS2 MS3 N2 N3) (m0 : Fin M0) (s3 : Fin MS3) (k : Fin N3)
    {ω2 : Ω2 n} (hm : matchRel n ω2 (C.2.2 (m0, s3) k))
    (herr : dec3Of hM0 C (fun i => f3 (seqX (C.1 m0) ω2 (C.2.2 (m0, s3) k) i)) ≠ m0) :
    ∃ m0' : Fin M0, m0' ≠ m0 ∧ ∃ s3' : Fin MS3, ∃ k' : Fin N3,
      seqU3 (C.1 m0') (C.2.2 (m0', s3') k') = seqU3 (C.1 m0) (C.2.2 (m0, s3) k) := by
  let y3 : Fin n → Fin 2 := fun i => f3 (seqX (C.1 m0) ω2 (C.2.2 (m0, s3) k) i)
  let S := Finset.univ.filter (fun m0' : Fin M0 =>
    ∃ s3' : Fin MS3, ∃ k' : Fin N3, ∀ i : Fin n,
      (if seqU3 (C.1 m0') (C.2.2 (m0', s3') k') i then (1 : Fin 2) else 0) = y3 i)
  have hmem : m0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨s3, k, fun i => (f3_seqX (C.1 m0) hm i).symm⟩
  by_contra hno
  push Not at hno
  have hS_eq : S = {m0} := by
    ext m0'
    simp only [Finset.mem_singleton]
    constructor
    · intro hq
      by_contra hne
      obtain ⟨s3', k', hmatch⟩ := (Finset.mem_filter.mp hq).2
      apply hno m0' hne s3' k'
      funext i
      have h1 := hmatch i
      dsimp only [y3] at h1
      rw [f3_seqX (C.1 m0) hm i] at h1
      cases a : seqU3 (C.1 m0') (C.2.2 (m0', s3') k') i <;>
        cases b : seqU3 (C.1 m0) (C.2.2 (m0, s3) k) i <;> simp_all
    · rintro rfl; exact hmem
  have hcard1 : S.card = 1 := by rw [hS_eq, Finset.card_singleton]
  have hdec : dec3Of hM0 C y3 = m0 := by
    unfold dec3Of
    change (if h : S.card = 1 then (Finset.card_eq_one.mp h).choose else ⟨0, hM0⟩) = m0
    simp only [hcard1, ↓reduceDIte]
    have hch := (Finset.card_eq_one.mp hcard1).choose_spec
    exact Finset.singleton_injective (hch.symm.trans hS_eq)
  exact herr hdec

/-! ### 4. Inverse-Second-Moment Constant Bound `B_inv2 ≤ 33 / ((N - 1)^4 * p^2)` -/

/-- For `K ≥ 12000000`, `(9 / 10 : ℝ)^K ≤ 1 / (K : ℝ)^4`. -/
private lemma nine_tenths_pow_le_inv_pow4 {K : ℕ} (hK : 12000000 ≤ K) :
    (9 / 10 : ℝ) ^ K ≤ 1 / ((K : ℝ) ^ 4) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : (1 / 10 : ℝ) ≤ Real.log (10 / 9 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 10)
    have hinv : Real.log (9 / 10 : ℝ) = -Real.log (10 / 9 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith
  have h10_9 : ((K : ℝ) ^ 4) ≤ (10 / 9 : ℝ) ^ K := by
    have hexp_ge : Real.exp ((K : ℝ) / 10) ≤ (10 / 9 : ℝ) ^ K := by
      have hpow : (10 / 9 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log (10 / 9 : ℝ)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [hpow]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (K : ℝ) / 10) 6
    have hterm5 : ((K : ℝ) / 10) ^ 5 / (Nat.factorial 5 : ℝ) ≤
        ∑ i ∈ Finset.range 6, ((K : ℝ) / 10) ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ => ((K : ℝ) / 10) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (by norm_num : 5 < 6))
    have hK_r : (12000000 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hfac5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num
    rw [hfac5] at hterm5
    have hpoly : (K : ℝ) ^ 4 ≤ ((K : ℝ) / 10) ^ 5 / 120 := by
      have h1 : ((K : ℝ) / 10) ^ 5 / 120 = (K : ℝ) ^ 4 * ((K : ℝ) / 12000000) := by ring
      rw [h1]
      have hge1 : 1 ≤ (K : ℝ) / 12000000 := by rw [le_div_iff₀ (by norm_num)]; linarith
      nlinarith [pow_nonneg hK_pos.le 4]
    linarith
  have h9_10 : (9 / 10 : ℝ) ^ K = ((10 / 9 : ℝ) ^ K)⁻¹ := by
    rw [← inv_pow]; norm_num
  rw [h9_10, one_div]
  exact inv_anti₀ (by positivity) h10_9

/-- Packaged Lemma 2 domination constants for `matchRel n` (and its `flip`) when `N ≥ 12000001`
    and `(N - 1) * pMatch n ≤ 1`:
    - `B_inv2 ≤ 33 / ((N - 1)^4 * (pMatch n)^2)`
    - Single codeword: `(N^2 / (|Ω2| |Ω3|)) * √B_inv2 ≤ 24 / (|Ω2| * d3)`
    - Distinct indices: `(N^4 / (|Ω2|^2 |Ω3|^2)) * B_inv2 ≤ 528 / (|Ω2| * d3)^2`
    - Colliding index: `(N^3 / (|Ω2| |Ω3|^2)) * B_inv2 ≤ (528 / N) / (|Ω2| * d3^2)`! -/
private lemma domination_constants {n N : ℕ} (hn : 80 ≤ n) (hN : 12000001 ≤ N)
    (hNp : ((N - 1 : ℕ) : ℝ) * pMatch n ≤ 1) :
    let B := finAvg (fun c : (Fin (N - 2) → Ω2 n) × (Fin (N - 1) → Ω3 n) =>
      (1 : ℝ) / ((1 + (restHits (matchRel n) c.1 c.2 : ℝ)) ^ 2))
    let B_flip := finAvg (fun c : (Fin (N - 2) → Ω3 n) × (Fin (N - 1) → Ω2 n) =>
      (1 : ℝ) / ((1 + (restHits (fun u3 u2 => matchRel n u2 u3) c.1 c.2 : ℝ)) ^ 2))
    ((N : ℝ) * (N : ℝ) / ((Fintype.card (Ω2 n) : ℝ) * (Fintype.card (Ω3 n) : ℝ))) * Real.sqrt B ≤
      24 / ((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ)) ∧
    ((N : ℝ) ^ 2 * (N : ℝ) ^ 2 / ((Fintype.card (Ω2 n) : ℝ) ^ 2 * (Fintype.card (Ω3 n) : ℝ) ^ 2)) * B ≤
      528 / (((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ)) ^ 2) ∧
    ((N : ℝ) * (N : ℝ) ^ 2 / ((Fintype.card (Ω2 n) : ℝ) * (Fintype.card (Ω3 n) : ℝ) ^ 2)) * B ≤
      (528 / (N : ℝ)) / ((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ) ^ 2) ∧
    ((N : ℝ) ^ 2 * (N : ℝ) ^ 2 / ((Fintype.card (Ω3 n) : ℝ) ^ 2 * (Fintype.card (Ω2 n) : ℝ) ^ 2)) * B_flip ≤
      528 / (((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ)) ^ 2) ∧
    ((N : ℝ) * (N : ℝ) ^ 2 / ((Fintype.card (Ω3 n) : ℝ) * (Fintype.card (Ω2 n) : ℝ) ^ 2)) * B_flip ≤
      (528 / (N : ℝ)) / ((Fintype.card (Ω3 n) : ℝ) * (d2 n : ℝ) ^ 2) := by
  dsimp only
  have hn20 : 20 ≤ n := by omega
  have := nonempty_Ω2 hn20; have := nonempty_Ω3 hn20
  have hp_pos : 0 < pMatch n := pMatch_pos hn20
  have hp_le1 : pMatch n ≤ 1 := by
    unfold pMatch
    rw [div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
    have hdeg := matchRel_deg_right n (Classical.arbitrary (Ω2 n))
    rw [← hdeg]; exact_mod_cast Finset.card_le_univ _
  have hK_ge : 12000000 ≤ N - 1 := by omega
  have hN1_eq : (((N - 2 : ℕ) : ℝ) + 1) = ((N - 1 : ℕ) : ℝ) := by
    have : N - 2 + 1 = N - 1 := by omega
    exact_mod_cast this
  have hN1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_le2 : (N : ℝ) ≤ 2 * ((N - 1 : ℕ) : ℝ) := by
    have : N ≤ 2 * (N - 1) := by omega
    exact_mod_cast this
  have htail_le : (9 / 10 : ℝ) ^ (N - 1) ≤ 1 / (((N - 1 : ℕ) : ℝ) ^ 4 * (pMatch n) ^ 2) := by
    calc (9 / 10 : ℝ) ^ (N - 1)
      _ ≤ 1 / (((N - 1 : ℕ) : ℝ) ^ 4) := nine_tenths_pow_le_inv_pow4 hK_ge
      _ ≤ 1 / (((N - 1 : ℕ) : ℝ) ^ 4 * (pMatch n) ^ 2) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have hp2 : (pMatch n) ^ 2 ≤ 1 := by nlinarith
          nlinarith [pow_nonneg hN1_pos.le 4]
  have hB_le : finAvg (fun c : (Fin (N - 2) → Ω2 n) × (Fin (N - 1) → Ω3 n) =>
        (1 : ℝ) / ((1 + (restHits (matchRel n) c.1 c.2 : ℝ)) ^ 2)) ≤
      33 / (((N - 1 : ℕ) : ℝ) ^ 4 * (pMatch n) ^ 2) := by
    have hinv := inv_sq_Srest_le (matchRel n) (m := N - 2) (K := N - 1) (by omega) (d3_pos hn20)
      (matchRel_deg_right n) (matchRel_deg_left n) hNp
    dsimp only at hinv
    rw [hN1_eq] at hinv
    have hpow4 : ((N - 1 : ℕ) : ℝ) ^ 2 * ((N - 1 : ℕ) : ℝ) ^ 2 * (pMatch n) ^ 2 =
        ((N - 1 : ℕ) : ℝ) ^ 4 * (pMatch n) ^ 2 := by ring
    change _ ≤ 32 / (((N - 1 : ℕ) : ℝ) ^ 2 * ((N - 1 : ℕ) : ℝ) ^ 2 * (pMatch n) ^ 2) +
      (9 / 10 : ℝ) ^ (N - 1) at hinv
    rw [hpow4] at hinv
    have hadd33 : 32 / (((N - 1 : ℕ) : ℝ) ^ 4 * (pMatch n) ^ 2) +
        1 / (((N - 1 : ℕ) : ℝ) ^ 4 * (pMatch n) ^ 2) =
        33 / (((N - 1 : ℕ) : ℝ) ^ 4 * (pMatch n) ^ 2) := by ring
    linarith
  have hBflip_le : finAvg (fun c : (Fin (N - 2) → Ω3 n) × (Fin (N - 1) → Ω2 n) =>
        (1 : ℝ) / ((1 + (restHits (fun u3 u2 => matchRel n u2 u3) c.1 c.2 : ℝ)) ^ 2)) ≤
      33 / (((N - 1 : ℕ) : ℝ) ^ 4 * (pMatch n) ^ 2) := by
    have hNp_flip : ((N - 1 : ℕ) : ℝ) * ((d2 n : ℝ) / (Fintype.card (Ω2 n) : ℝ)) ≤ 1 := by
      rwa [← pMatch_eq_left hn20]
    have hinv := inv_sq_Srest_le (fun u3 u2 => matchRel n u2 u3) (m := N - 2) (K := N - 1)
      (by omega) (d2_pos hn20) (matchRel_deg_left n) (matchRel_deg_right n) hNp_flip
    dsimp only at hinv
    rw [← pMatch_eq_left hn20, hN1_eq] at hinv
    have hpow4 : ((N - 1 : ℕ) : ℝ) ^ 2 * ((N - 1 : ℕ) : ℝ) ^ 2 * (pMatch n) ^ 2 =
        ((N - 1 : ℕ) : ℝ) ^ 4 * (pMatch n) ^ 2 := by ring
    rw [hpow4] at hinv
    have hadd33 : 32 / (((N - 1 : ℕ) : ℝ) ^ 4 * (pMatch n) ^ 2) +
        1 / (((N - 1 : ℕ) : ℝ) ^ 4 * (pMatch n) ^ 2) =
        33 / (((N - 1 : ℕ) : ℝ) ^ 4 * (pMatch n) ^ 2) := by ring
    linarith
  have hc2_pos : (0 : ℝ) < (Fintype.card (Ω2 n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc3_pos : (0 : ℝ) < (Fintype.card (Ω3 n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd3_r : (0 : ℝ) < (d3 n : ℝ) := Nat.cast_pos.mpr (d3_pos hn20)
  have hd2_r : (0 : ℝ) < (d2 n : ℝ) := Nat.cast_pos.mpr (d2_pos hn20)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod_eq : (Fintype.card (Ω3 n) : ℝ) * pMatch n = (d3 n : ℝ) := by
    unfold pMatch; field_simp [hc3_pos.ne']
  have hprod_eq2 : (Fintype.card (Ω2 n) : ℝ) * pMatch n = (d2 n : ℝ) := by
    rw [pMatch_eq_left hn20]; field_simp [hc2_pos.ne']
  have hsym_card : (Fintype.card (Ω3 n) : ℝ) * (d2 n : ℝ) = (Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ) := by
    have h := pMatch_eq_left hn20
    unfold pMatch at h
    field_simp [hc2_pos.ne', hc3_pos.ne'] at h
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Single codeword: `≤ 24 / (|Ω2| * d3)`
    have hsqrt : Real.sqrt (finAvg (fun c : (Fin (N - 2) → Ω2 n) × (Fin (N - 1) → Ω3 n) =>
        (1 : ℝ) / ((1 + (restHits (matchRel n) c.1 c.2 : ℝ)) ^ 2))) ≤
        6 / (((N - 1 : ℕ) : ℝ) ^ 2 * pMatch n) := by
      calc _ ≤ Real.sqrt (33 / (((N - 1 : ℕ) : ℝ) ^ 4 * (pMatch n) ^ 2)) := Real.sqrt_le_sqrt hB_le
        _ ≤ Real.sqrt ((6 / (((N - 1 : ℕ) : ℝ) ^ 2 * pMatch n)) ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            rw [div_pow, mul_pow, ← pow_mul]
            refine div_le_div_of_nonneg_right (by norm_num) (by positivity)
        _ = 6 / (((N - 1 : ℕ) : ℝ) ^ 2 * pMatch n) := Real.sqrt_sq (by positivity)
    calc _ ≤ ((N : ℝ) * (N : ℝ) / ((Fintype.card (Ω2 n) : ℝ) * (Fintype.card (Ω3 n) : ℝ))) *
            (6 / (((N - 1 : ℕ) : ℝ) ^ 2 * pMatch n)) :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = 6 * ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ 2 /
            ((Fintype.card (Ω2 n) : ℝ) * ((Fintype.card (Ω3 n) : ℝ) * pMatch n)) := by
          field_simp [hc2_pos.ne', hc3_pos.ne', hN1_pos.ne', hp_pos.ne']
      _ ≤ 6 * 2 ^ 2 / ((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ)) := by
          rw [hprod_eq]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hr : (N : ℝ) / ((N - 1 : ℕ) : ℝ) ≤ 2 := (div_le_iff₀ hN1_pos).mpr hN_le2
          have hr2 : ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ 2 ≤ 2 ^ 2 :=
            pow_le_pow_left₀ (by positivity) hr 2
          linarith
      _ = 24 / ((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ)) := by ring
  · -- Distinct indices (Event 3a)
    calc _ ≤ ((N : ℝ) ^ 2 * (N : ℝ) ^ 2 / ((Fintype.card (Ω2 n) : ℝ) ^ 2 * (Fintype.card (Ω3 n) : ℝ) ^ 2)) *
            (33 / (((N - 1 : ℕ) : ℝ) ^ 4 * (pMatch n) ^ 2)) :=
          mul_le_mul_of_nonneg_left hB_le (by positivity)
      _ = 33 * ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ 4 /
            (((Fintype.card (Ω2 n) : ℝ) * ((Fintype.card (Ω3 n) : ℝ) * pMatch n)) ^ 2) := by
          field_simp [hc2_pos.ne', hc3_pos.ne', hN1_pos.ne', hp_pos.ne']
      _ ≤ 33 * 2 ^ 4 / (((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ)) ^ 2) := by
          rw [hprod_eq]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hr : (N : ℝ) / ((N - 1 : ℕ) : ℝ) ≤ 2 := (div_le_iff₀ hN1_pos).mpr hN_le2
          have hr4 : ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ 4 ≤ 2 ^ 4 :=
            pow_le_pow_left₀ (by positivity) hr 4
          linarith
      _ = 528 / (((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ)) ^ 2) := by ring
  · -- Colliding index (Event 3b)
    calc _ ≤ ((N : ℝ) * (N : ℝ) ^ 2 / ((Fintype.card (Ω2 n) : ℝ) * (Fintype.card (Ω3 n) : ℝ) ^ 2)) *
            (33 / (((N - 1 : ℕ) : ℝ) ^ 4 * (pMatch n) ^ 2)) :=
          mul_le_mul_of_nonneg_left hB_le (by positivity)
      _ = (33 * ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ 4 / (N : ℝ)) /
            ((Fintype.card (Ω2 n) : ℝ) * ((Fintype.card (Ω3 n) : ℝ) * pMatch n) ^ 2) := by
          field_simp [hc2_pos.ne', hc3_pos.ne', hN1_pos.ne', hp_pos.ne', hN_pos.ne']
      _ ≤ (33 * 2 ^ 4 / (N : ℝ)) / ((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ) ^ 2) := by
          rw [hprod_eq]
          refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hN_pos.le) (by positivity)
          have hr : (N : ℝ) / ((N - 1 : ℕ) : ℝ) ≤ 2 := (div_le_iff₀ hN1_pos).mpr hN_le2
          have hr4 : ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ 4 ≤ 2 ^ 4 :=
            pow_le_pow_left₀ (by positivity) hr 4
          linarith
      _ = (528 / (N : ℝ)) / ((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ) ^ 2) := by ring
  · -- Distinct indices flipped (Event 4a)
    calc _ ≤ ((N : ℝ) ^ 2 * (N : ℝ) ^ 2 / ((Fintype.card (Ω3 n) : ℝ) ^ 2 * (Fintype.card (Ω2 n) : ℝ) ^ 2)) *
            (33 / (((N - 1 : ℕ) : ℝ) ^ 4 * (pMatch n) ^ 2)) :=
          mul_le_mul_of_nonneg_left hBflip_le (by positivity)
      _ = 33 * ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ 4 /
            (((Fintype.card (Ω3 n) : ℝ) * ((Fintype.card (Ω2 n) : ℝ) * pMatch n)) ^ 2) := by
          field_simp [hc2_pos.ne', hc3_pos.ne', hN1_pos.ne', hp_pos.ne']
      _ ≤ 33 * 2 ^ 4 / (((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ)) ^ 2) := by
          rw [hprod_eq2, hsym_card]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hr : (N : ℝ) / ((N - 1 : ℕ) : ℝ) ≤ 2 := (div_le_iff₀ hN1_pos).mpr hN_le2
          have hr4 : ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ 4 ≤ 2 ^ 4 :=
            pow_le_pow_left₀ (by positivity) hr 4
          linarith
      _ = 528 / (((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ)) ^ 2) := by ring
  · -- Colliding index flipped (Event 4b)
    calc _ ≤ ((N : ℝ) * (N : ℝ) ^ 2 / ((Fintype.card (Ω3 n) : ℝ) * (Fintype.card (Ω2 n) : ℝ) ^ 2)) *
            (33 / (((N - 1 : ℕ) : ℝ) ^ 4 * (pMatch n) ^ 2)) :=
          mul_le_mul_of_nonneg_left hBflip_le (by positivity)
      _ = (33 * ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ 4 / (N : ℝ)) /
            ((Fintype.card (Ω3 n) : ℝ) * ((Fintype.card (Ω2 n) : ℝ) * pMatch n) ^ 2) := by
          field_simp [hc2_pos.ne', hc3_pos.ne', hN1_pos.ne', hp_pos.ne', hN_pos.ne']
      _ ≤ (33 * 2 ^ 4 / (N : ℝ)) / ((Fintype.card (Ω3 n) : ℝ) * (d2 n : ℝ) ^ 2) := by
          rw [hprod_eq2]
          refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hN_pos.le) (by positivity)
          have hr : (N : ℝ) / ((N - 1 : ℕ) : ℝ) ≤ 2 := (div_le_iff₀ hN1_pos).mpr hN_le2
          have hr4 : ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ 4 ≤ 2 ^ 4 :=
            pow_le_pow_left₀ (by positivity) hr 4
          linarith
      _ = (528 / (N : ℝ)) / ((Fintype.card (Ω3 n) : ℝ) * (d2 n : ℝ) ^ 2) := by ring

/-! ### 5. Single-Message Expected Error Bound Over Random `(C, τ)` (Modular Decomposition) -/

private def goodAgDef {n M0 MS2 MS3 N : ℕ} (δ : ℝ) (m0 : Fin M0) (s2 : Fin MS2) (s3 : Fin MS3)
    (C : Codebook n M0 MS2 MS3 N N) (p : Fin N × Fin N)
    (idx' : Idx M0 MS2 MS3) (p' : Fin N × Fin N) : ℝ :=
  ∑ E : Finset (Fin n), erasurePattern n E *
    (if isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E ∧
        agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
          (seqX (C.1 idx'.1) (C.2.1 (idx'.1, idx'.2.1) p'.1) (C.2.2 (idx'.1, idx'.2.2) p'.2))
      then 1 else 0)

private def tEncDef {n M0 MS2 MS3 N : ℕ} (m0 : Fin M0) (s2 : Fin MS2) (s3 : Fin MS3)
    (_C : Codebook n M0 MS2 MS3 N N) (τ : TieTable M0 MS2 MS3 N N) : ℝ :=
  if (τ (m0, s2, s3)).isNone then 1 else 0

private def tR2Def {n M0 MS2 MS3 N : ℕ} (m0 : Fin M0) (s2 : Fin MS2) (s3 : Fin MS3)
    (C : Codebook n M0 MS2 MS3 N N) (τ : TieTable M0 MS2 MS3 N N) : ℝ :=
  match τ (m0, s2, s3) with
  | none => 0
  | some p => ∑ m0' : Fin M0, if m0' ≠ m0 then
      ∑ s2' : Fin MS2, ∑ j' : Fin N,
        if seqU2 (C.1 m0') (C.2.1 (m0', s2') j') = seqU2 (C.1 m0) (C.2.1 (m0, s2) p.1) then 1 else 0 else 0

private def tR3Def {n M0 MS2 MS3 N : ℕ} (m0 : Fin M0) (s2 : Fin MS2) (s3 : Fin MS3)
    (C : Codebook n M0 MS2 MS3 N N) (τ : TieTable M0 MS2 MS3 N N) : ℝ :=
  match τ (m0, s2, s3) with
  | none => 0
  | some p => ∑ m0' : Fin M0, if m0' ≠ m0 then
      ∑ s3' : Fin MS3, ∑ k' : Fin N,
        if seqU3 (C.1 m0') (C.2.2 (m0', s3') k') = seqU3 (C.1 m0) (C.2.2 (m0, s3) p.2) then 1 else 0 else 0

private def tBadDef {n M0 MS2 MS3 N : ℕ} (δ : ℝ) (m0 : Fin M0) (s2 : Fin MS2) (s3 : Fin MS3)
    (C : Codebook n M0 MS2 MS3 N N) (τ : TieTable M0 MS2 MS3 N N) : ℝ :=
  match τ (m0, s2, s3) with
  | none => 0
  | some p => ∑ E : Finset (Fin n), erasurePattern n E *
      (if isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E then 0 else 1)

private def tEv1Def {n M0 MS2 MS3 N : ℕ} (δ : ℝ) (m0 : Fin M0) (s2 : Fin MS2) (s3 : Fin MS3)
    (C : Codebook n M0 MS2 MS3 N N) (τ : TieTable M0 MS2 MS3 N N) : ℝ :=
  match τ (m0, s2, s3) with
  | none => 0
  | some p => ∑ m0' : Fin M0, if m0' ≠ m0 then ∑ s2' : Fin MS2, ∑ s3' : Fin MS3,
      match τ (m0', s2', s3') with
      | none => 0
      | some p' => goodAgDef δ m0 s2 s3 C p (m0', s2', s3') p' else 0

private def tEv2Def {n M0 MS2 MS3 N : ℕ} (δ : ℝ) (m0 : Fin M0) (s2 : Fin MS2) (s3 : Fin MS3)
    (C : Codebook n M0 MS2 MS3 N N) (τ : TieTable M0 MS2 MS3 N N) : ℝ :=
  match τ (m0, s2, s3) with
  | none => 0
  | some p => ∑ s2' : Fin MS2, if s2' ≠ s2 then ∑ s3' : Fin MS3, if s3' ≠ s3 then
      match τ (m0, s2', s3') with
      | none => 0
      | some p' => goodAgDef δ m0 s2 s3 C p (m0, s2', s3') p' else 0 else 0

private def tEv3aDef {n M0 MS2 MS3 N : ℕ} (δ : ℝ) (m0 : Fin M0) (s2 : Fin MS2) (s3 : Fin MS3)
    (C : Codebook n M0 MS2 MS3 N N) (τ : TieTable M0 MS2 MS3 N N) : ℝ :=
  match τ (m0, s2, s3) with
  | none => 0
  | some p => ∑ s3' : Fin MS3, if s3' ≠ s3 then
      match τ (m0, s2, s3') with
      | none => 0
      | some p' => if p.1 ≠ p'.1 then goodAgDef δ m0 s2 s3 C p (m0, s2, s3') p' else 0 else 0

private def tEv3bDef {n M0 MS2 MS3 N : ℕ} (δ : ℝ) (m0 : Fin M0) (s2 : Fin MS2) (s3 : Fin MS3)
    (C : Codebook n M0 MS2 MS3 N N) (τ : TieTable M0 MS2 MS3 N N) : ℝ :=
  match τ (m0, s2, s3) with
  | none => 0
  | some p => ∑ s3' : Fin MS3, if s3' ≠ s3 then
      match τ (m0, s2, s3') with
      | none => 0
      | some p' => if p.1 = p'.1 then goodAgDef δ m0 s2 s3 C p (m0, s2, s3') p' else 0 else 0

private def tEv4aDef {n M0 MS2 MS3 N : ℕ} (δ : ℝ) (m0 : Fin M0) (s2 : Fin MS2) (s3 : Fin MS3)
    (C : Codebook n M0 MS2 MS3 N N) (τ : TieTable M0 MS2 MS3 N N) : ℝ :=
  match τ (m0, s2, s3) with
  | none => 0
  | some p => ∑ s2' : Fin MS2, if s2' ≠ s2 then
      match τ (m0, s2', s3) with
      | none => 0
      | some p' => if p.2 ≠ p'.2 then goodAgDef δ m0 s2 s3 C p (m0, s2', s3) p' else 0 else 0

private def tEv4bDef {n M0 MS2 MS3 N : ℕ} (δ : ℝ) (m0 : Fin M0) (s2 : Fin MS2) (s3 : Fin MS3)
    (C : Codebook n M0 MS2 MS3 N N) (τ : TieTable M0 MS2 MS3 N N) : ℝ :=
  match τ (m0, s2, s3) with
  | none => 0
  | some p => ∑ s2' : Fin MS2, if s2' ≠ s2 then
      match τ (m0, s2', s3) with
      | none => 0
      | some p' => if p.2 = p'.2 then goodAgDef δ m0 s2 s3 C p (m0, s2', s3) p' else 0 else 0

private lemma finAvg_sum_sum_mul {α ι₁ ι₂ : Type*} [Fintype α] [Fintype ι₁] [Fintype ι₂]
    (w : ι₁ → ι₂ → ℝ) (f : α → ι₁ → ι₂ → ℝ) :
    finAvg (fun a => ∑ j : ι₁, ∑ k : ι₂, w j k * f a j k) =
    ∑ j : ι₁, ∑ k : ι₂, w j k * finAvg (fun a => f a j k) := by
  rw [Finset.expect_sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.expect_sum_comm]; exact Finset.sum_congr rfl fun k _ => finAvg_mul_const ..

private lemma finAvg_prod_curry {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    finAvg (fun a : α => finAvg (fun b : β => f a b)) = finAvg (fun p : α × β => f p.1 p.2) :=
  (finAvg_prod (fun p : α × β => f p.1 p.2)).symm

private lemma finset_sum_swap_2_1 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  calc _ = ∑ a, ∑ c, ∑ b, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private lemma selProb_flip_top {n N : ℕ} (c2 : Fin N → Ω2 n) (c3 : Fin N → Ω3 n) (j k : Fin N) :
    selProb (matchRel n) c2 c3 j k = selProb (fun u3 u2 => matchRel n u2 u3) c3 c2 k j := by
  simp only [selProb_apply, matchSet]
  by_cases hm : matchRel n (c2 j) (c3 k)
  · simp only [hm, ↓reduceIte]
    congr 2
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨a, b⟩ hp; simp [(Finset.mem_filter.mp hp).2]
    · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro ⟨b, a⟩ hp; exact ⟨(a, b), by simp [(Finset.mem_filter.mp hp).2], rfl⟩
  · simp [hm]

/-- Step 1: Pointwise bound for every codebook `C`, summing over `τ` weighted by `tableLaw C τ`. -/
private lemma pointwise_C_err_le {n M0 M1 MS2 MS3 N : ℕ}
    (hM0 : 0 < M0) (hM1 : 0 < M1) (δ : ℝ)
    (ι : Fin M1 ↪ Fin MS2 × Fin MS3) (m0 : Fin M0) (m1 : Fin M1)
    (C : Codebook n M0 MS2 MS3 N N) :
    (∑ τ : TieTable M0 MS2 MS3 N N, tableLaw C τ *
      ∑ y : Fin n → Fin 4 × Fin 2 × Fin 2,
        if dec1Of hM0 hM1 C τ ι (fun i => (y i).1) ≠ (m0, m1) ∨
           dec2Of hM0 C (fun i => (y i).2.1) ≠ m0 ∨
           dec3Of hM0 C (fun i => (y i).2.2) ≠ m0
        then (W_eb.block n).transition (encOf C τ ι m0 m1) y else 0) ≤
    (∑ τ, tableLaw C τ * tEncDef m0 (ι m1).1 (ι m1).2 C τ) +
    (∑ τ, tableLaw C τ * tR2Def m0 (ι m1).1 (ι m1).2 C τ) +
    (∑ τ, tableLaw C τ * tR3Def m0 (ι m1).1 (ι m1).2 C τ) +
    (∑ τ, tableLaw C τ * tBadDef δ m0 (ι m1).1 (ι m1).2 C τ) +
    (∑ τ, tableLaw C τ * tEv1Def δ m0 (ι m1).1 (ι m1).2 C τ) +
    (∑ τ, tableLaw C τ * tEv2Def δ m0 (ι m1).1 (ι m1).2 C τ) +
    (∑ τ, tableLaw C τ * tEv3aDef δ m0 (ι m1).1 (ι m1).2 C τ) +
    (∑ τ, tableLaw C τ * tEv3bDef δ m0 (ι m1).1 (ι m1).2 C τ) +
    (∑ τ, tableLaw C τ * tEv4aDef δ m0 (ι m1).1 (ι m1).2 C τ) +
    (∑ τ, tableLaw C τ * tEv4bDef δ m0 (ι m1).1 (ι m1).2 C τ) := by
  classical
  set s2 := (ι m1).1
  set s3 := (ι m1).2
  set idx0 : Idx M0 MS2 MS3 := (m0, s2, s3)
  let goodAg := goodAgDef (n := n) (N := N) δ m0 s2 s3
  let tEnc := tEncDef (n := n) (N := N) m0 s2 s3
  let tR2 := tR2Def (n := n) (N := N) m0 s2 s3
  let tR3 := tR3Def (n := n) (N := N) m0 s2 s3
  let tBad := tBadDef (n := n) (N := N) δ m0 s2 s3
  let tEv1 := tEv1Def (n := n) (N := N) δ m0 s2 s3
  let tEv2 := tEv2Def (n := n) (N := N) δ m0 s2 s3
  let tEv3a := tEv3aDef (n := n) (N := N) δ m0 s2 s3
  let tEv3b := tEv3bDef (n := n) (N := N) δ m0 s2 s3
  let tEv4a := tEv4aDef (n := n) (N := N) δ m0 s2 s3
  let tEv4b := tEv4bDef (n := n) (N := N) δ m0 s2 s3
  change _ ≤ (∑ τ, tableLaw C τ * tEnc C τ) + (∑ τ, tableLaw C τ * tR2 C τ) +
      (∑ τ, tableLaw C τ * tR3 C τ) + (∑ τ, tableLaw C τ * tBad C τ) +
      (∑ τ, tableLaw C τ * tEv1 C τ) + (∑ τ, tableLaw C τ * tEv2 C τ) +
      (∑ τ, tableLaw C τ * tEv3a C τ) + (∑ τ, tableLaw C τ * tEv3b C τ) +
      (∑ τ, tableLaw C τ * tEv4a C τ) + (∑ τ, tableLaw C τ * tEv4b C τ)
  simp only [← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_le_sum fun τ _ => ?_
  by_cases hval : validTable C τ
  · refine mul_le_mul_of_nonneg_left ?_ ((tableLaw C).probability_nonnegative τ)
    cases hτ : τ idx0 with
    | none =>
      have hle1 : (∑ y : Fin n → Fin 4 × Fin 2 × Fin 2,
          if dec1Of hM0 hM1 C τ ι (fun i => (y i).1) ≠ (m0, m1) ∨
             dec2Of hM0 C (fun i => (y i).2.1) ≠ m0 ∨
             dec3Of hM0 C (fun i => (y i).2.2) ≠ m0
          then (W_eb.block n).transition (encOf C τ ι m0 m1) y else 0) ≤ 1 := by
        calc _ ≤ ∑ y, (W_eb.block n).transition (encOf C τ ι m0 m1) y :=
              Finset.sum_le_sum fun y _ => by split_ifs; exact le_rfl; exact (W_eb.block n).nonnegative _ _
          _ = 1 := (W_eb.block n).row_sum _
      simp only [tEnc, tR2, tR3, tBad, tEv1, tEv2, tEv3a, tEv3b, tEv4a, tEv4b,
        tEncDef, tR2Def, tR3Def, tBadDef, tEv1Def, tEv2Def, tEv3aDef, tEv3bDef, tEv4aDef, tEv4bDef]
      dsimp only [idx0] at hτ
      simpa [hτ] using hle1
    | some p =>
      have hm := hval idx0 p hτ
      have hx : encOf C τ ι m0 m1 = seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) := by
        simp [encOf, codewordOf, idx0, s2, s3, hτ]
      -- Rewrite channel sum as erasure-subset sum via `sum_W_eb_power_eq_sum_erasure`
      have heras : (∑ y : Fin n → Fin 4 × Fin 2 × Fin 2,
            if dec1Of hM0 hM1 C τ ι (fun i => (y i).1) ≠ (m0, m1) ∨
               dec2Of hM0 C (fun i => (y i).2.1) ≠ m0 ∨
               dec3Of hM0 C (fun i => (y i).2.2) ≠ m0
            then (W_eb.block n).transition (encOf C τ ι m0 m1) y else 0) =
          ∑ E : Finset (Fin n), erasurePattern n E *
            (if dec1Of hM0 hM1 C τ ι (eraseAt E (encOf C τ ι m0 m1)) ≠ (m0, m1) ∨
                dec2Of hM0 C (fun i => f2 (encOf C τ ι m0 m1 i)) ≠ m0 ∨
                dec3Of hM0 C (fun i => f3 (encOf C τ ι m0 m1 i)) ≠ m0
             then (1 : ℝ) else 0) := by
        have h1 := sum_W_eb_power_eq_sum_erasure (encOf C τ ι m0 m1)
          (fun y => if dec1Of hM0 hM1 C τ ι (fun i => (y i).1) ≠ (m0, m1) ∨
                       dec2Of hM0 C (fun i => (y i).2.1) ≠ m0 ∨
                       dec3Of hM0 C (fun i => (y i).2.2) ≠ m0 then (1 : ℝ) else 0)
        convert h1 using 1
        refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
      rw [heras]
      -- Helper nonnegativity of `goodAg`
      have hga_nn : ∀ idx' p', 0 ≤ goodAg C p idx' p' := fun idx' p' =>
        Finset.sum_nonneg fun E _ => mul_nonneg ((erasurePattern n).probability_nonnegative E) (by split_ifs <;> norm_num)
      -- Bound each `E` term by indicator union bound
      have hsum_er : ∀ E : Finset (Fin n),
          (if dec1Of hM0 hM1 C τ ι (eraseAt E (encOf C τ ι m0 m1)) ≠ (m0, m1) ∨
              dec2Of hM0 C (fun i => f2 (encOf C τ ι m0 m1 i)) ≠ m0 ∨
              dec3Of hM0 C (fun i => f3 (encOf C τ ι m0 m1 i)) ≠ m0
           then (1 : ℝ) else 0) ≤
          tR2 C τ + tR3 C τ +
          (if isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E then 0 else 1) +
          (if isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E then
            (∑ m0' : Fin M0, if m0' ≠ m0 then ∑ s2' : Fin MS2, ∑ s3' : Fin MS3,
              match τ (m0', s2', s3') with
              | none => (0 : ℝ)
              | some p' => if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                  (seqX (C.1 m0') (C.2.1 (m0', s2') p'.1) (C.2.2 (m0', s3') p'.2)) then 1 else 0 else 0) +
            (∑ s2' : Fin MS2, if s2' ≠ s2 then ∑ s3' : Fin MS3, if s3' ≠ s3 then
              match τ (m0, s2', s3') with
              | none => (0 : ℝ)
              | some p' => if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                  (seqX (C.1 m0) (C.2.1 (m0, s2') p'.1) (C.2.2 (m0, s3') p'.2)) then 1 else 0 else 0 else 0) +
            (∑ s3' : Fin MS3, if s3' ≠ s3 then
              match τ (m0, s2, s3') with
              | none => (0 : ℝ)
              | some p' => if p.1 ≠ p'.1 then
                  if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                    (seqX (C.1 m0) (C.2.1 (m0, s2) p'.1) (C.2.2 (m0, s3') p'.2)) then 1 else 0 else 0 else 0) +
            (∑ s3' : Fin MS3, if s3' ≠ s3 then
              match τ (m0, s2, s3') with
              | none => (0 : ℝ)
              | some p' => if p.1 = p'.1 then
                  if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                    (seqX (C.1 m0) (C.2.1 (m0, s2) p'.1) (C.2.2 (m0, s3') p'.2)) then 1 else 0 else 0 else 0) +
            (∑ s2' : Fin MS2, if s2' ≠ s2 then
              match τ (m0, s2', s3) with
              | none => (0 : ℝ)
              | some p' => if p.2 ≠ p'.2 then
                  if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                    (seqX (C.1 m0) (C.2.1 (m0, s2') p'.1) (C.2.2 (m0, s3) p'.2)) then 1 else 0 else 0 else 0) +
            (∑ s2' : Fin MS2, if s2' ≠ s2 then
              match τ (m0, s2', s3) with
              | none => (0 : ℝ)
              | some p' => if p.2 = p'.2 then
                  if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                    (seqX (C.1 m0) (C.2.1 (m0, s2') p'.1) (C.2.2 (m0, s3) p'.2)) then 1 else 0 else 0 else 0)
          else 0) := by
        intro E
        have hnn_r2 : 0 ≤ tR2 C τ := by
          dsimp only [tR2, tR2Def]; dsimp only [idx0] at hτ; rw [hτ]
          exact Finset.sum_nonneg fun _ _ => by
            split_ifs
            · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            · exact le_rfl
        have hnn_r3 : 0 ≤ tR3 C τ := by
          dsimp only [tR3, tR3Def]; dsimp only [idx0] at hτ; rw [hτ]
          exact Finset.sum_nonneg fun _ _ => by
            split_ifs
            · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            · exact le_rfl
        have hnn_s1 : ∀ (P : Prop) [Decidable P], 0 ≤ (if P then (0 : ℝ) else 1) := fun _ _ => by split_ifs <;> norm_num
        have hnn_ev : ∀ a b c d e f : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e → 0 ≤ f →
            0 ≤ (if isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E then
              a + b + c + d + e + f else 0) := fun _ _ _ _ _ _ ha hb hc hd he hf => by split_ifs <;> linarith
        have ha1 : 0 ≤ ∑ m0' : Fin M0, if m0' ≠ m0 then ∑ s2' : Fin MS2, ∑ s3' : Fin MS3,
            match τ (m0', s2', s3') with
            | none => (0 : ℝ)
            | some p' => if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                (seqX (C.1 m0') (C.2.1 (m0', s2') p'.1) (C.2.2 (m0', s3') p'.2)) then 1 else 0 else 0 :=
          Finset.sum_nonneg fun _ _ => by
            split_ifs
            · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> first | exact le_rfl | (split_ifs <;> norm_num)
            · exact le_rfl
        have ha2 : 0 ≤ ∑ s2' : Fin MS2, if s2' ≠ s2 then ∑ s3' : Fin MS3, if s3' ≠ s3 then
            match τ (m0, s2', s3') with
            | none => (0 : ℝ)
            | some p' => if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                (seqX (C.1 m0) (C.2.1 (m0, s2') p'.1) (C.2.2 (m0, s3') p'.2)) then 1 else 0 else 0 else 0 :=
          Finset.sum_nonneg fun _ _ => by
            split_ifs
            · exact Finset.sum_nonneg fun _ _ => by
                split_ifs
                · split <;> first | exact le_rfl | (split_ifs <;> norm_num)
                · exact le_rfl
            · exact le_rfl
        have ha3 : 0 ≤ ∑ s3' : Fin MS3, if s3' ≠ s3 then
            match τ (m0, s2, s3') with
            | none => (0 : ℝ)
            | some p' => if p.1 ≠ p'.1 then
                if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                  (seqX (C.1 m0) (C.2.1 (m0, s2) p'.1) (C.2.2 (m0, s3') p'.2)) then 1 else 0 else 0 else 0 :=
          Finset.sum_nonneg fun _ _ => by
            split_ifs
            · split <;> first | exact le_rfl | (split_ifs <;> norm_num)
            · exact le_rfl
        have ha4 : 0 ≤ ∑ s3' : Fin MS3, if s3' ≠ s3 then
            match τ (m0, s2, s3') with
            | none => (0 : ℝ)
            | some p' => if p.1 = p'.1 then
                if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                  (seqX (C.1 m0) (C.2.1 (m0, s2) p'.1) (C.2.2 (m0, s3') p'.2)) then 1 else 0 else 0 else 0 :=
          Finset.sum_nonneg fun _ _ => by
            split_ifs
            · split <;> first | exact le_rfl | (split_ifs <;> norm_num)
            · exact le_rfl
        have ha5 : 0 ≤ ∑ s2' : Fin MS2, if s2' ≠ s2 then
            match τ (m0, s2', s3) with
            | none => (0 : ℝ)
            | some p' => if p.2 ≠ p'.2 then
                if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                  (seqX (C.1 m0) (C.2.1 (m0, s2') p'.1) (C.2.2 (m0, s3) p'.2)) then 1 else 0 else 0 else 0 :=
          Finset.sum_nonneg fun _ _ => by
            split_ifs
            · split <;> first | exact le_rfl | (split_ifs <;> norm_num)
            · exact le_rfl
        have ha6 : 0 ≤ ∑ s2' : Fin MS2, if s2' ≠ s2 then
            match τ (m0, s2', s3) with
            | none => (0 : ℝ)
            | some p' => if p.2 = p'.2 then
                if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                  (seqX (C.1 m0) (C.2.1 (m0, s2') p'.1) (C.2.2 (m0, s3) p'.2)) then 1 else 0 else 0 else 0 :=
          Finset.sum_nonneg fun _ _ => by
            split_ifs
            · split <;> first | exact le_rfl | (split_ifs <;> norm_num)
            · exact le_rfl
        by_cases hE : dec1Of hM0 hM1 C τ ι (eraseAt E (encOf C τ ι m0 m1)) ≠ (m0, m1) ∨
            dec2Of hM0 C (fun i => f2 (encOf C τ ι m0 m1 i)) ≠ m0 ∨
            dec3Of hM0 C (fun i => f3 (encOf C τ ι m0 m1 i)) ≠ m0
        · simp only [if_pos hE]
          rcases hE with h1 | h2 | h3
          · by_cases hgood : isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E
            · simp only [if_pos hgood, add_zero]
              obtain ⟨⟨m0', s2', s3'⟩, hne_idx, p', hτ', hag⟩ := dec1Of_err_implies hM0 hM1 C τ ι m0 m1 hτ E h1
              rw [hx] at hag
              have hcw : codewordOf C τ (m0', s2', s3') =
                  seqX (C.1 m0') (C.2.1 (m0', s2') p'.1) (C.2.2 (m0', s3') p'.2) := by
                simp [codewordOf, hτ']
              rw [hcw] at hag
              by_cases hm0' : m0' ≠ m0
              · have hge1 : (1 : ℝ) ≤ ∑ m0'' : Fin M0, if m0'' ≠ m0 then ∑ s2'' : Fin MS2, ∑ s3'' : Fin MS3,
                    match τ (m0'', s2'', s3'') with
                    | none => (0 : ℝ)
                    | some p'' => if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                        (seqX (C.1 m0'') (C.2.1 (m0'', s2'') p''.1) (C.2.2 (m0'', s3'') p''.2)) then 1 else 0 else 0 := by
                  calc (1 : ℝ) ≤ match τ (m0', s2', s3') with
                        | none => (0 : ℝ)
                        | some p'' => if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                            (seqX (C.1 m0') (C.2.1 (m0', s2') p''.1) (C.2.2 (m0', s3') p''.2)) then 1 else 0 := by
                          rw [hτ']; simp [hag]
                    _ ≤ ∑ s3'' : Fin MS3, match τ (m0', s2', s3'') with
                        | none => (0 : ℝ)
                        | some p'' => if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                            (seqX (C.1 m0') (C.2.1 (m0', s2') p''.1) (C.2.2 (m0', s3'') p''.2)) then 1 else 0 :=
                          Finset.single_le_sum (f := fun s3'' : Fin MS3 => match τ (m0', s2', s3'') with
                            | none => (0 : ℝ)
                            | some p'' => if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                                (seqX (C.1 m0') (C.2.1 (m0', s2') p''.1) (C.2.2 (m0', s3'') p''.2)) then 1 else 0)
                            (fun _ _ => by split <;> first | exact le_rfl | (split_ifs <;> norm_num)) (Finset.mem_univ s3')
                    _ ≤ ∑ s2'' : Fin MS2, ∑ s3'' : Fin MS3, match τ (m0', s2'', s3'') with
                        | none => (0 : ℝ)
                        | some p'' => if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                            (seqX (C.1 m0') (C.2.1 (m0', s2'') p''.1) (C.2.2 (m0', s3'') p''.2)) then 1 else 0 :=
                          Finset.single_le_sum (f := fun s2'' : Fin MS2 => ∑ s3'' : Fin MS3, match τ (m0', s2'', s3'') with
                            | none => (0 : ℝ)
                            | some p'' => if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                                (seqX (C.1 m0') (C.2.1 (m0', s2'') p''.1) (C.2.2 (m0', s3'') p''.2)) then 1 else 0)
                            (fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> first | exact le_rfl | (split_ifs <;> norm_num)) (Finset.mem_univ s2')
                    _ ≤ _ := by
                          have hs := Finset.single_le_sum
                            (f := fun m0'' : Fin M0 => if m0'' ≠ m0 then ∑ s2'' : Fin MS2, ∑ s3'' : Fin MS3,
                              match τ (m0'', s2'', s3'') with
                              | none => (0 : ℝ)
                              | some p'' => if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                                  (seqX (C.1 m0'') (C.2.1 (m0'', s2'') p''.1) (C.2.2 (m0'', s3'') p''.2)) then 1 else 0 else 0)
                            (fun _ _ => by
            split_ifs
            · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> first | exact le_rfl | (split_ifs <;> norm_num)
            · exact le_rfl)
                            (Finset.mem_univ m0')
                          simpa [hm0'] using hs
                linarith only [hnn_r2, hnn_r3, hge1, ha2, ha3, ha4, ha5, ha6]
              · push Not at hm0'; rw [hm0'] at hne_idx hτ' hag
                by_cases hs2' : s2' ≠ s2
                · by_cases hs3' : s3' ≠ s3
                  · have hge2 : (1 : ℝ) ≤ ∑ s2'' : Fin MS2, if s2'' ≠ s2 then ∑ s3'' : Fin MS3, if s3'' ≠ s3 then
                        match τ (m0, s2'', s3'') with
                        | none => (0 : ℝ)
                        | some p'' => if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                            (seqX (C.1 m0) (C.2.1 (m0, s2'') p''.1) (C.2.2 (m0, s3'') p''.2)) then 1 else 0 else 0 else 0 := by
                      have h1' : (1 : ℝ) ≤ if s3' ≠ s3 then match τ (m0, s2', s3') with
                          | none => (0 : ℝ)
                          | some p'' => if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                              (seqX (C.1 m0) (C.2.1 (m0, s2') p''.1) (C.2.2 (m0, s3') p''.2)) then 1 else 0 else 0 := by
                        simp [hs3', hτ', hag]
                      have h2' := Finset.single_le_sum (f := fun s3'' : Fin MS3 => if s3'' ≠ s3 then
                          match τ (m0, s2', s3'') with
                          | none => (0 : ℝ)
                          | some p'' => if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                              (seqX (C.1 m0) (C.2.1 (m0, s2') p''.1) (C.2.2 (m0, s3'') p''.2)) then 1 else 0 else 0)
                        (fun _ _ => by
            split_ifs
            · split <;> first | exact le_rfl | (split_ifs <;> norm_num)
            · exact le_rfl) (Finset.mem_univ s3')
                      have h3' := Finset.single_le_sum (f := fun s2'' : Fin MS2 => if s2'' ≠ s2 then ∑ s3'' : Fin MS3,
                          if s3'' ≠ s3 then match τ (m0, s2'', s3'') with
                          | none => (0 : ℝ)
                          | some p'' => if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                              (seqX (C.1 m0) (C.2.1 (m0, s2'') p''.1) (C.2.2 (m0, s3'') p''.2)) then 1 else 0 else 0 else 0)
                        (fun _ _ => by
            split_ifs
            · exact Finset.sum_nonneg fun _ _ => by
                split_ifs
                · split <;> first | exact le_rfl | (split_ifs <;> norm_num)
                · exact le_rfl
            · exact le_rfl)
                        (Finset.mem_univ s2')
                      simp only [if_pos hs2'] at h3'; linarith only [h1', h2', h3']
                    linarith only [hnn_r2, hnn_r3, ha1, hge2, ha3, ha4, ha5, ha6]
                  · push Not at hs3'; rw [hs3'] at hne_idx hτ' hag
                    by_cases hk : p.2 ≠ p'.2
                    · have hge5 : (1 : ℝ) ≤ ∑ s2'' : Fin MS2, if s2'' ≠ s2 then match τ (m0, s2'', s3) with
                          | none => (0 : ℝ)
                          | some p'' => if p.2 ≠ p''.2 then
                              if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                                (seqX (C.1 m0) (C.2.1 (m0, s2'') p''.1) (C.2.2 (m0, s3) p''.2)) then 1 else 0 else 0 else 0 := by
                        have hs := Finset.single_le_sum (f := fun s2'' : Fin MS2 => if s2'' ≠ s2 then match τ (m0, s2'', s3) with
                            | none => (0 : ℝ)
                            | some p'' => if p.2 ≠ p''.2 then
                                if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                                  (seqX (C.1 m0) (C.2.1 (m0, s2'') p''.1) (C.2.2 (m0, s3) p''.2)) then 1 else 0 else 0 else 0)
                          (fun _ _ => by
            split_ifs
            · split <;> first | exact le_rfl | (split_ifs <;> norm_num)
            · exact le_rfl) (Finset.mem_univ s2')
                        simpa only [if_pos hs2', hτ', if_pos hk, if_pos hag] using hs
                      linarith only [hnn_r2, hnn_r3, ha1, ha2, ha3, ha4, hge5, ha6]
                    · push Not at hk
                      have hge6 : (1 : ℝ) ≤ ∑ s2'' : Fin MS2, if s2'' ≠ s2 then match τ (m0, s2'', s3) with
                          | none => (0 : ℝ)
                          | some p'' => if p.2 = p''.2 then
                              if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                                (seqX (C.1 m0) (C.2.1 (m0, s2'') p''.1) (C.2.2 (m0, s3) p''.2)) then 1 else 0 else 0 else 0 := by
                        have hs := Finset.single_le_sum (f := fun s2'' : Fin MS2 => if s2'' ≠ s2 then match τ (m0, s2'', s3) with
                            | none => (0 : ℝ)
                            | some p'' => if p.2 = p''.2 then
                                if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                                  (seqX (C.1 m0) (C.2.1 (m0, s2'') p''.1) (C.2.2 (m0, s3) p''.2)) then 1 else 0 else 0 else 0)
                          (fun _ _ => by
            split_ifs
            · split <;> first | exact le_rfl | (split_ifs <;> norm_num)
            · exact le_rfl) (Finset.mem_univ s2')
                        simpa only [if_pos hs2', hτ', if_pos hk, if_pos hag] using hs
                      linarith only [hnn_r2, hnn_r3, ha1, ha2, ha3, ha4, ha5, hge6]
                · push Not at hs2'; rw [hs2'] at hne_idx hτ' hag
                  have hs3' : s3' ≠ s3 := fun he => hne_idx (by subst he; rfl)
                  by_cases hj : p.1 ≠ p'.1
                  · have hge3 : (1 : ℝ) ≤ ∑ s3'' : Fin MS3, if s3'' ≠ s3 then match τ (m0, s2, s3'') with
                        | none => (0 : ℝ)
                        | some p'' => if p.1 ≠ p''.1 then
                            if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                              (seqX (C.1 m0) (C.2.1 (m0, s2) p''.1) (C.2.2 (m0, s3'') p''.2)) then 1 else 0 else 0 else 0 := by
                      have hs := Finset.single_le_sum (f := fun s3'' : Fin MS3 => if s3'' ≠ s3 then match τ (m0, s2, s3'') with
                          | none => (0 : ℝ)
                          | some p'' => if p.1 ≠ p''.1 then
                              if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                                (seqX (C.1 m0) (C.2.1 (m0, s2) p''.1) (C.2.2 (m0, s3'') p''.2)) then 1 else 0 else 0 else 0)
                        (fun _ _ => by
            split_ifs
            · split <;> first | exact le_rfl | (split_ifs <;> norm_num)
            · exact le_rfl) (Finset.mem_univ s3')
                      simpa only [if_pos hs3', hτ', if_pos hj, if_pos hag] using hs
                    linarith only [hnn_r2, hnn_r3, ha1, ha2, hge3, ha4, ha5, ha6]
                  · push Not at hj
                    have hge4 : (1 : ℝ) ≤ ∑ s3'' : Fin MS3, if s3'' ≠ s3 then match τ (m0, s2, s3'') with
                        | none => (0 : ℝ)
                        | some p'' => if p.1 = p''.1 then
                            if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                              (seqX (C.1 m0) (C.2.1 (m0, s2) p''.1) (C.2.2 (m0, s3'') p''.2)) then 1 else 0 else 0 else 0 := by
                      have hs := Finset.single_le_sum (f := fun s3'' : Fin MS3 => if s3'' ≠ s3 then match τ (m0, s2, s3'') with
                          | none => (0 : ℝ)
                          | some p'' => if p.1 = p''.1 then
                              if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                                (seqX (C.1 m0) (C.2.1 (m0, s2) p''.1) (C.2.2 (m0, s3'') p''.2)) then 1 else 0 else 0 else 0)
                        (fun _ _ => by
            split_ifs
            · split <;> first | exact le_rfl | (split_ifs <;> norm_num)
            · exact le_rfl) (Finset.mem_univ s3')
                      simpa only [if_pos hs3', hτ', if_pos hj, if_pos hag] using hs
                    linarith only [hnn_r2, hnn_r3, ha1, ha2, ha3, hge4, ha5, ha6]
            · simp only [if_neg hgood, add_zero]; linarith only [hnn_r2, hnn_r3]
          · rw [hx] at h2
            obtain ⟨m0', hm0', s2', j', heq2⟩ := dec2Of_err_implies hM0 C m0 s2 p.1 hm h2
            have hge_r2 : 1 ≤ tR2 C τ := by
              dsimp only [tR2, tR2Def]; dsimp only [idx0] at hτ; rw [hτ]
              calc (1 : ℝ) ≤ if seqU2 (C.1 m0') (C.2.1 (m0', s2') j') = seqU2 (C.1 m0) (C.2.1 (m0, s2) p.1) then 1 else 0 := by simp [heq2]
                _ ≤ ∑ j'' : Fin N, if seqU2 (C.1 m0') (C.2.1 (m0', s2') j'') = seqU2 (C.1 m0) (C.2.1 (m0, s2) p.1) then 1 else 0 :=
                    Finset.single_le_sum (f := fun j'' : Fin N => if seqU2 (C.1 m0') (C.2.1 (m0', s2') j'') = seqU2 (C.1 m0) (C.2.1 (m0, s2) p.1) then (1 : ℝ) else 0)
                      (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ j')
                _ ≤ ∑ s2'' : Fin MS2, ∑ j'' : Fin N, if seqU2 (C.1 m0') (C.2.1 (m0', s2'') j'') = seqU2 (C.1 m0) (C.2.1 (m0, s2) p.1) then 1 else 0 :=
                    Finset.single_le_sum (f := fun s2'' : Fin MS2 => ∑ j'' : Fin N, if seqU2 (C.1 m0') (C.2.1 (m0', s2'') j'') = seqU2 (C.1 m0) (C.2.1 (m0, s2) p.1) then (1 : ℝ) else 0)
                      (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ s2')
                _ ≤ _ := by
                    have hs := Finset.single_le_sum (f := fun m0'' : Fin M0 => if m0'' ≠ m0 then
                        ∑ s2'' : Fin MS2, ∑ j'' : Fin N, if seqU2 (C.1 m0'') (C.2.1 (m0'', s2'') j'') = seqU2 (C.1 m0) (C.2.1 (m0, s2) p.1) then (1 : ℝ) else 0 else 0)
                      (fun _ _ => by
            split_ifs
            · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            · exact le_rfl) (Finset.mem_univ m0')
                    simpa [hm0'] using hs
            have hs1 := hnn_s1 (isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E)
            have hev := hnn_ev _ _ _ _ _ _ ha1 ha2 ha3 ha4 ha5 ha6
            linarith only [hge_r2, hnn_r3, hs1, hev]
          · rw [hx] at h3
            obtain ⟨m0', hm0', s3', k', heq3⟩ := dec3Of_err_implies hM0 C m0 s3 p.2 hm h3
            have hge_r3 : 1 ≤ tR3 C τ := by
              dsimp only [tR3, tR3Def]; dsimp only [idx0] at hτ; rw [hτ]
              calc (1 : ℝ) ≤ if seqU3 (C.1 m0') (C.2.2 (m0', s3') k') = seqU3 (C.1 m0) (C.2.2 (m0, s3) p.2) then 1 else 0 := by simp [heq3]
                _ ≤ ∑ k'' : Fin N, if seqU3 (C.1 m0') (C.2.2 (m0', s3') k'') = seqU3 (C.1 m0) (C.2.2 (m0, s3) p.2) then 1 else 0 :=
                    Finset.single_le_sum (f := fun k'' : Fin N => if seqU3 (C.1 m0') (C.2.2 (m0', s3') k'') = seqU3 (C.1 m0) (C.2.2 (m0, s3) p.2) then (1 : ℝ) else 0)
                      (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ k')
                _ ≤ ∑ s3'' : Fin MS3, ∑ k'' : Fin N, if seqU3 (C.1 m0') (C.2.2 (m0', s3'') k'') = seqU3 (C.1 m0) (C.2.2 (m0, s3) p.2) then 1 else 0 :=
                    Finset.single_le_sum (f := fun s3'' : Fin MS3 => ∑ k'' : Fin N, if seqU3 (C.1 m0') (C.2.2 (m0', s3'') k'') = seqU3 (C.1 m0) (C.2.2 (m0, s3) p.2) then (1 : ℝ) else 0)
                      (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ s3')
                _ ≤ _ := by
                    have hs := Finset.single_le_sum (f := fun m0'' : Fin M0 => if m0'' ≠ m0 then
                        ∑ s3'' : Fin MS3, ∑ k'' : Fin N, if seqU3 (C.1 m0'') (C.2.2 (m0'', s3'') k'') = seqU3 (C.1 m0) (C.2.2 (m0, s3) p.2) then (1 : ℝ) else 0 else 0)
                      (fun _ _ => by
            split_ifs
            · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            · exact le_rfl) (Finset.mem_univ m0')
                    simpa [hm0'] using hs
            have hs1 := hnn_s1 (isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E)
            have hev := hnn_ev _ _ _ _ _ _ ha1 ha2 ha3 ha4 ha5 ha6
            linarith only [hnn_r2, hge_r3, hs1, hev]
        · simp only [if_neg hE]
          have h1 := hnn_s1 (isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E)
          have h2 := hnn_ev _ _ _ _ _ _ ha1 ha2 ha3 ha4 ha5 ha6
          linarith only [hnn_r2, hnn_r3, h1, h2]
      -- Sum `hsum_er E` weighted by `erasurePattern n E`!
      have hmul_sum := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset (Fin n)))) fun E _ => mul_le_mul_of_nonneg_left (hsum_er E) ((erasurePattern n).probability_nonnegative E)
      have hconst_r2 : (∑ E : Finset (Fin n), erasurePattern n E * tR2 C τ) = tR2 C τ := by
        rw [← Finset.sum_mul, (erasurePattern n).sum_probability_eq_one, one_mul]
      have hconst_r3 : (∑ E : Finset (Fin n), erasurePattern n E * tR3 C τ) = tR3 C τ := by
        rw [← Finset.sum_mul, (erasurePattern n).sum_probability_eq_one, one_mul]
      have hpull : ∀ (P : Prop) [Decidable P] (a b c d e f : ℝ),
          (if P then a + b + c + d + e + f else 0) =
          (if P then a else 0) + (if P then b else 0) + (if P then c else 0) +
          (if P then d else 0) + (if P then e else 0) + (if P then f else 0) := by
        intro P _ a b c d e f; split_ifs <;> ring
      -- Identify each of the 6 `E`-weighted sums with `tEv1..tEv4b`!
      have hEv1_eq : (∑ E : Finset (Fin n), erasurePattern n E *
          (if isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E then
            ∑ m0' : Fin M0, if m0' ≠ m0 then ∑ s2' : Fin MS2, ∑ s3' : Fin MS3,
              match τ (m0', s2', s3') with
              | none => (0 : ℝ)
              | some p' => if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                  (seqX (C.1 m0') (C.2.1 (m0', s2') p'.1) (C.2.2 (m0', s3') p'.2)) then 1 else 0 else 0
          else 0)) = tEv1 C τ := by
        dsimp only [tEv1, tEv1Def]; dsimp only [idx0] at hτ; rw [hτ]
        have h1 : ∀ E : Finset (Fin n), erasurePattern n E *
            (if isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E then
              ∑ m0' : Fin M0, if m0' ≠ m0 then ∑ s2' : Fin MS2, ∑ s3' : Fin MS3,
                match τ (m0', s2', s3') with
                | none => (0 : ℝ)
                | some p' => if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                    (seqX (C.1 m0') (C.2.1 (m0', s2') p'.1) (C.2.2 (m0', s3') p'.2)) then 1 else 0 else 0 else 0) =
            ∑ m0' : Fin M0, if m0' ≠ m0 then ∑ s2' : Fin MS2, ∑ s3' : Fin MS3,
              match τ (m0', s2', s3') with
              | none => (0 : ℝ)
              | some p' => erasurePattern n E *
                  (if isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E ∧
                      agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                        (seqX (C.1 m0') (C.2.1 (m0', s2') p'.1) (C.2.2 (m0', s3') p'.2)) then 1 else 0) else 0 := by
          intro E
          by_cases hg : isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E
          · simp only [hg, ↓reduceIte, true_and, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m0' _ => ?_
            by_cases hm0' : m0' ≠ m0
            · simp only [if_pos hm0', Finset.mul_sum]
              refine Finset.sum_congr rfl fun s2' _ => Finset.sum_congr rfl fun s3' _ => ?_
              cases τ (m0', s2', s3') <;> simp
            · simp [hm0']
          · simp only [hg, ↓reduceIte, false_and, mul_zero]
            symm; refine Finset.sum_eq_zero fun m0' _ => ?_
            by_cases hm0' : m0' ≠ m0
            · simp only [if_pos hm0']
              refine Finset.sum_eq_zero fun s2' _ => Finset.sum_eq_zero fun s3' _ => ?_
              cases τ (m0', s2', s3') <;> simp
            · simp [hm0']
        simp_rw [h1]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m0' _ => ?_
        by_cases hm0' : m0' ≠ m0
        · simp only [if_pos hm0']; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s2' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s3' _ => by cases τ (m0', s2', s3') <;> simp [goodAgDef]
        · simp [hm0']
      have hEv2_eq : (∑ E : Finset (Fin n), erasurePattern n E *
          (if isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E then
            ∑ s2' : Fin MS2, if s2' ≠ s2 then ∑ s3' : Fin MS3, if s3' ≠ s3 then
              match τ (m0, s2', s3') with
              | none => (0 : ℝ)
              | some p' => if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                  (seqX (C.1 m0) (C.2.1 (m0, s2') p'.1) (C.2.2 (m0, s3') p'.2)) then 1 else 0 else 0 else 0
          else 0)) = tEv2 C τ := by
        dsimp only [tEv2, tEv2Def]; dsimp only [idx0] at hτ; rw [hτ]
        have h1 : ∀ E : Finset (Fin n), erasurePattern n E *
            (if isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E then
              ∑ s2' : Fin MS2, if s2' ≠ s2 then ∑ s3' : Fin MS3, if s3' ≠ s3 then
                match τ (m0, s2', s3') with
                | none => (0 : ℝ)
                | some p' => if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                    (seqX (C.1 m0) (C.2.1 (m0, s2') p'.1) (C.2.2 (m0, s3') p'.2)) then 1 else 0 else 0 else 0 else 0) =
            ∑ s2' : Fin MS2, if s2' ≠ s2 then ∑ s3' : Fin MS3, if s3' ≠ s3 then
              match τ (m0, s2', s3') with
              | none => (0 : ℝ)
              | some p' => erasurePattern n E *
                  (if isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E ∧
                      agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                        (seqX (C.1 m0) (C.2.1 (m0, s2') p'.1) (C.2.2 (m0, s3') p'.2)) then 1 else 0) else 0 else 0 := by
          intro E
          by_cases hg : isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E
          · simp only [hg, ↓reduceIte, true_and, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s2' _ => ?_
            by_cases hs2' : s2' ≠ s2
            · simp only [if_pos hs2', Finset.mul_sum]
              refine Finset.sum_congr rfl fun s3' _ => ?_
              by_cases hs3' : s3' ≠ s3
              · simp only [if_pos hs3']; cases τ (m0, s2', s3') <;> simp
              · simp [hs3']
            · simp [hs2']
          · simp only [hg, ↓reduceIte, false_and, mul_zero]
            symm; refine Finset.sum_eq_zero fun s2' _ => ?_
            by_cases hs2' : s2' ≠ s2
            · simp only [if_pos hs2']
              refine Finset.sum_eq_zero fun s3' _ => ?_
              by_cases hs3' : s3' ≠ s3
              · simp only [if_pos hs3']; cases τ (m0, s2', s3') <;> simp
              · simp [hs3']
            · simp [hs2']
        simp_rw [h1]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s2' _ => ?_
        by_cases hs2' : s2' ≠ s2
        · simp only [if_pos hs2']; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s3' _ => ?_
          by_cases hs3' : s3' ≠ s3
          · simp only [if_pos hs3']; cases τ (m0, s2', s3') <;> simp [goodAgDef]
          · simp [hs3']
        · simp [hs2']
      have hEv3a_eq : (∑ E : Finset (Fin n), erasurePattern n E *
          (if isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E then
            ∑ s3' : Fin MS3, if s3' ≠ s3 then match τ (m0, s2, s3') with
              | none => (0 : ℝ)
              | some p' => if p.1 ≠ p'.1 then
                  if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                    (seqX (C.1 m0) (C.2.1 (m0, s2) p'.1) (C.2.2 (m0, s3') p'.2)) then 1 else 0 else 0 else 0
          else 0)) = tEv3a C τ := by
        dsimp only [tEv3a, tEv3aDef]; dsimp only [idx0] at hτ; rw [hτ]
        have h1 : ∀ E : Finset (Fin n), erasurePattern n E *
            (if isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E then
              ∑ s3' : Fin MS3, if s3' ≠ s3 then match τ (m0, s2, s3') with
                | none => (0 : ℝ)
                | some p' => if p.1 ≠ p'.1 then
                    if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                      (seqX (C.1 m0) (C.2.1 (m0, s2) p'.1) (C.2.2 (m0, s3') p'.2)) then 1 else 0 else 0 else 0 else 0) =
            ∑ s3' : Fin MS3, if s3' ≠ s3 then match τ (m0, s2, s3') with
              | none => (0 : ℝ)
              | some p' => if p.1 ≠ p'.1 then erasurePattern n E *
                  (if isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E ∧
                      agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                        (seqX (C.1 m0) (C.2.1 (m0, s2) p'.1) (C.2.2 (m0, s3') p'.2)) then 1 else 0) else 0 else 0 := by
          intro E
          by_cases hg : isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E
          · simp only [hg, ↓reduceIte, true_and, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s3' _ => ?_
            by_cases hs3' : s3' ≠ s3
            · simp only [if_pos hs3']; cases τ (m0, s2, s3') with
              | none => simp
              | some p' => by_cases hp : p.1 ≠ p'.1 <;> simp [hp]
            · simp [hs3']
          · simp only [hg, ↓reduceIte, false_and, mul_zero]
            symm; refine Finset.sum_eq_zero fun s3' _ => ?_
            by_cases hs3' : s3' ≠ s3
            · simp only [if_pos hs3']; cases τ (m0, s2, s3') with
              | none => simp
              | some p' => by_cases hp : p.1 ≠ p'.1 <;> simp [hp]
            · simp [hs3']
        simp_rw [h1]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s3' _ => ?_
        by_cases hs3' : s3' ≠ s3
        · simp only [if_pos hs3']; cases τ (m0, s2, s3') with
          | none => simp
          | some p' => by_cases hp : p.1 ≠ p'.1 <;> simp [hp, goodAgDef]
        · simp [hs3']
      have hEv3b_eq : (∑ E : Finset (Fin n), erasurePattern n E *
          (if isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E then
            ∑ s3' : Fin MS3, if s3' ≠ s3 then match τ (m0, s2, s3') with
              | none => (0 : ℝ)
              | some p' => if p.1 = p'.1 then
                  if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                    (seqX (C.1 m0) (C.2.1 (m0, s2) p'.1) (C.2.2 (m0, s3') p'.2)) then 1 else 0 else 0 else 0
          else 0)) = tEv3b C τ := by
        dsimp only [tEv3b, tEv3bDef]; dsimp only [idx0] at hτ; rw [hτ]
        have h1 : ∀ E : Finset (Fin n), erasurePattern n E *
            (if isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E then
              ∑ s3' : Fin MS3, if s3' ≠ s3 then match τ (m0, s2, s3') with
                | none => (0 : ℝ)
                | some p' => if p.1 = p'.1 then
                    if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                      (seqX (C.1 m0) (C.2.1 (m0, s2) p'.1) (C.2.2 (m0, s3') p'.2)) then 1 else 0 else 0 else 0 else 0) =
            ∑ s3' : Fin MS3, if s3' ≠ s3 then match τ (m0, s2, s3') with
              | none => (0 : ℝ)
              | some p' => if p.1 = p'.1 then erasurePattern n E *
                  (if isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E ∧
                      agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                        (seqX (C.1 m0) (C.2.1 (m0, s2) p'.1) (C.2.2 (m0, s3') p'.2)) then 1 else 0) else 0 else 0 := by
          intro E
          by_cases hg : isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E
          · simp only [hg, ↓reduceIte, true_and, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s3' _ => ?_
            by_cases hs3' : s3' ≠ s3
            · simp only [if_pos hs3']; cases τ (m0, s2, s3') with
              | none => simp
              | some p' => by_cases hp : p.1 = p'.1 <;> simp [hp]
            · simp [hs3']
          · simp only [hg, ↓reduceIte, false_and, mul_zero]
            symm; refine Finset.sum_eq_zero fun s3' _ => ?_
            by_cases hs3' : s3' ≠ s3
            · simp only [if_pos hs3']; cases τ (m0, s2, s3') with
              | none => simp
              | some p' => by_cases hp : p.1 = p'.1 <;> simp [hp]
            · simp [hs3']
        simp_rw [h1]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s3' _ => ?_
        by_cases hs3' : s3' ≠ s3
        · simp only [if_pos hs3']; cases τ (m0, s2, s3') with
          | none => simp
          | some p' => by_cases hp : p.1 = p'.1 <;> simp [hp, goodAgDef]
        · simp [hs3']
      have hEv4a_eq : (∑ E : Finset (Fin n), erasurePattern n E *
          (if isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E then
            ∑ s2' : Fin MS2, if s2' ≠ s2 then match τ (m0, s2', s3) with
              | none => (0 : ℝ)
              | some p' => if p.2 ≠ p'.2 then
                  if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                    (seqX (C.1 m0) (C.2.1 (m0, s2') p'.1) (C.2.2 (m0, s3) p'.2)) then 1 else 0 else 0 else 0
          else 0)) = tEv4a C τ := by
        dsimp only [tEv4a, tEv4aDef]; dsimp only [idx0] at hτ; rw [hτ]
        have h1 : ∀ E : Finset (Fin n), erasurePattern n E *
            (if isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E then
              ∑ s2' : Fin MS2, if s2' ≠ s2 then match τ (m0, s2', s3) with
                | none => (0 : ℝ)
                | some p' => if p.2 ≠ p'.2 then
                    if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                      (seqX (C.1 m0) (C.2.1 (m0, s2') p'.1) (C.2.2 (m0, s3) p'.2)) then 1 else 0 else 0 else 0 else 0) =
            ∑ s2' : Fin MS2, if s2' ≠ s2 then match τ (m0, s2', s3) with
              | none => (0 : ℝ)
              | some p' => if p.2 ≠ p'.2 then erasurePattern n E *
                  (if isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E ∧
                      agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                        (seqX (C.1 m0) (C.2.1 (m0, s2') p'.1) (C.2.2 (m0, s3) p'.2)) then 1 else 0) else 0 else 0 := by
          intro E
          by_cases hg : isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E
          · simp only [hg, ↓reduceIte, true_and, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s2' _ => ?_
            by_cases hs2' : s2' ≠ s2
            · simp only [if_pos hs2']; cases τ (m0, s2', s3) with
              | none => simp
              | some p' => by_cases hp : p.2 ≠ p'.2 <;> simp [hp]
            · simp [hs2']
          · simp only [hg, ↓reduceIte, false_and, mul_zero]
            symm; refine Finset.sum_eq_zero fun s2' _ => ?_
            by_cases hs2' : s2' ≠ s2
            · simp only [if_pos hs2']; cases τ (m0, s2', s3) with
              | none => simp
              | some p' => by_cases hp : p.2 ≠ p'.2 <;> simp [hp]
            · simp [hs2']
        simp_rw [h1]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s2' _ => ?_
        by_cases hs2' : s2' ≠ s2
        · simp only [if_pos hs2']; cases τ (m0, s2', s3) with
          | none => simp
          | some p' => by_cases hp : p.2 ≠ p'.2 <;> simp [hp, goodAgDef]
        · simp [hs2']
      have hEv4b_eq : (∑ E : Finset (Fin n), erasurePattern n E *
          (if isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E then
            ∑ s2' : Fin MS2, if s2' ≠ s2 then match τ (m0, s2', s3) with
              | none => (0 : ℝ)
              | some p' => if p.2 = p'.2 then
                  if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                    (seqX (C.1 m0) (C.2.1 (m0, s2') p'.1) (C.2.2 (m0, s3) p'.2)) then 1 else 0 else 0 else 0
          else 0)) = tEv4b C τ := by
        dsimp only [tEv4b, tEv4bDef]; dsimp only [idx0] at hτ; rw [hτ]
        have h1 : ∀ E : Finset (Fin n), erasurePattern n E *
            (if isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E then
              ∑ s2' : Fin MS2, if s2' ≠ s2 then match τ (m0, s2', s3) with
                | none => (0 : ℝ)
                | some p' => if p.2 = p'.2 then
                    if agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                      (seqX (C.1 m0) (C.2.1 (m0, s2') p'.1) (C.2.2 (m0, s3) p'.2)) then 1 else 0 else 0 else 0 else 0) =
            ∑ s2' : Fin MS2, if s2' ≠ s2 then match τ (m0, s2', s3) with
              | none => (0 : ℝ)
              | some p' => if p.2 = p'.2 then erasurePattern n E *
                  (if isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E ∧
                      agreeOn E (seqX (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2))
                        (seqX (C.1 m0) (C.2.1 (m0, s2') p'.1) (C.2.2 (m0, s3) p'.2)) then 1 else 0) else 0 else 0 := by
          intro E
          by_cases hg : isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E
          · simp only [hg, ↓reduceIte, true_and, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s2' _ => ?_
            by_cases hs2' : s2' ≠ s2
            · simp only [if_pos hs2']; cases τ (m0, s2', s3) with
              | none => simp
              | some p' => by_cases hp : p.2 = p'.2 <;> simp [hp]
            · simp [hs2']
          · simp only [hg, ↓reduceIte, false_and, mul_zero]
            symm; refine Finset.sum_eq_zero fun s2' _ => ?_
            by_cases hs2' : s2' ≠ s2
            · simp only [if_pos hs2']; cases τ (m0, s2', s3) with
              | none => simp
              | some p' => by_cases hp : p.2 = p'.2 <;> simp [hp]
            · simp [hs2']
        simp_rw [h1]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s2' _ => ?_
        by_cases hs2' : s2' ≠ s2
        · simp only [if_pos hs2']; cases τ (m0, s2', s3) with
          | none => simp
          | some p' => by_cases hp : p.2 = p'.2 <;> simp [hp, goodAgDef]
        · simp [hs2']
      have hBad_eq : (∑ E : Finset (Fin n), erasurePattern n E *
          (if isGoodErasure n δ (C.1 m0) (C.2.1 (m0, s2) p.1) (C.2.2 (m0, s3) p.2) E then 0 else 1)) =
          tBad C τ := by dsimp only [tBad, tBadDef]; dsimp only [idx0] at hτ; rw [hτ]
      have htEnc0 : tEnc C τ = 0 := by dsimp only [tEnc, tEncDef]; dsimp only [idx0] at hτ; simp [hτ]
      simp_rw [hpull, mul_add, Finset.sum_add_distrib] at hmul_sum
      rw [hconst_r2, hconst_r3, hBad_eq, hEv1_eq, hEv2_eq, hEv3a_eq, hEv3b_eq, hEv4a_eq, hEv4b_eq] at hmul_sum
      linarith
  · rw [tableLaw_eq_zero_of_not_valid C τ hval, zero_mul, zero_mul]

private lemma avg_Enc_le {n M0 MS2 MS3 N : ℕ} (hn : 80 ≤ n) (hN : 12000001 ≤ N)
    (m0 : Fin M0) (s2 : Fin MS2) (s3 : Fin MS3) :
    finAvg (fun C : Codebook n M0 MS2 MS3 N N => ∑ τ, tableLaw C τ * tEncDef m0 s2 s3 C τ) ≤
      1 / ((N : ℝ) * (N : ℝ) * pMatch n) := by
  have hn20 : 20 ≤ n := by omega
  have := nonempty_Ω1 hn20; have := nonempty_Ω2 hn20; have := nonempty_Ω3 hn20
  let idx0 : Idx M0 MS2 MS3 := (m0, s2, s3)
  let tEnc := tEncDef (n := n) (N := N) m0 s2 s3
  change finAvg (fun C => ∑ τ, tableLaw C τ * tEnc C τ) ≤ _
  have h1 : ∀ C : Codebook n M0 MS2 MS3 N N,
      ∑ τ, tableLaw C τ * tEnc C τ =
        if (matchSet (matchRel n) (C.2.1 (m0, s2)) (C.2.2 (m0, s3))).Nonempty then 0 else 1 := by
    intro C
    dsimp only [tEnc, tEncDef]
    rw [tableLaw, FiniteDistribution.sum_productFamily_mul_eval (binChoice C) (fun o => if o.isNone then 1 else 0) (m0, s2, s3), Fintype.sum_option]
    simp [binChoice, matchingChoice_none]
  simp_rw [h1]
  rw [finAvg_codebook_pair111 m0 (m0, s2) (m0, s3)
    (fun _ c2 c3 => if (matchSet (matchRel n) c2 c3).Nonempty then (0 : ℝ) else 1),
    Fintype.expect_const, finAvg_prod_curry]
  have hm := matching_empty_prob_le (matchRel n) (N₂ := N) (N₃ := N) (by omega) (by omega)
    (d3_pos hn20) (matchRel_deg_right n) (matchRel_deg_left n)
  have hrew : (fun c : (Fin N → Ω2 n) × (Fin N → Ω3 n) =>
      if (matchSet (matchRel n) c.1 c.2).Nonempty then (0 : ℝ) else 1) =
      fun c => if matchSet (matchRel n) c.1 c.2 = ∅ then (1 : ℝ) else 0 := by
    funext c; by_cases h : (matchSet (matchRel n) c.1 c.2).Nonempty
    · simp [h, Finset.nonempty_iff_ne_empty.mp h]
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  rw [hrew]; exact hm

private lemma avg_R2_le {n M0 MS2 MS3 N : ℕ} (hn : 80 ≤ n)
    (m0 : Fin M0) (s2 : Fin MS2) (s3 : Fin MS3) :
    finAvg (fun C : Codebook n M0 MS2 MS3 N N => ∑ τ, tableLaw C τ * tR2Def m0 s2 s3 C τ) ≤
      ((M0 : ℝ) * (MS2 : ℝ) * (N : ℝ)) / (Nat.choose n (7 * (n / 20)) : ℝ) := by
  classical
  have hn20 : 20 ≤ n := by omega
  have := nonempty_Ω1 hn20; have := nonempty_Ω2 hn20; have := nonempty_Ω3 hn20
  let idx0 : Idx M0 MS2 MS3 := (m0, s2, s3)
  let tR2 := tR2Def (n := n) (N := N) m0 s2 s3
  change finAvg (fun C => ∑ τ, tableLaw C τ * tR2 C τ) ≤ _
  have h1 : ∀ C : Codebook n M0 MS2 MS3 N N,
      ∑ τ, tableLaw C τ * tR2 C τ =
        ∑ m0' : Fin M0, if m0' ≠ m0 then ∑ s2' : Fin MS2, ∑ j' : Fin N,
          ∑ j : Fin N, (∑ k : Fin N, selProb (matchRel n) (C.2.1 (m0, s2)) (C.2.2 (m0, s3)) j k) *
            (if seqU2 (C.1 m0') (C.2.1 (m0', s2') j') = seqU2 (C.1 m0) (C.2.1 (m0, s2) j) then 1 else 0) else 0 := by
    intro C
    dsimp only [tR2, tR2Def]
    rw [tableLaw, FiniteDistribution.sum_productFamily_mul_eval (binChoice C) (fun o => match o with
      | none => 0
      | some p => ∑ m0' : Fin M0, if m0' ≠ m0 then ∑ s2' : Fin MS2, ∑ j' : Fin N,
          if seqU2 (C.1 m0') (C.2.1 (m0', s2') j') = seqU2 (C.1 m0) (C.2.1 (m0, s2) p.1) then 1 else 0 else 0) (m0, s2, s3)]
    rw [Fintype.sum_option]; simp only [mul_zero, zero_add, binChoice_some, Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    have hswap : ∀ m0' : Fin M0,
        (∑ j : Fin N, ∑ k : Fin N, selProb (matchRel n) (C.2.1 (m0, s2)) (C.2.2 (m0, s3)) j k *
          (if m0' ≠ m0 then ∑ s2' : Fin MS2, ∑ j' : Fin N,
            if seqU2 (C.1 m0') (C.2.1 (m0', s2') j') = seqU2 (C.1 m0) (C.2.1 (m0, s2) j) then 1 else 0 else 0)) =
        if m0' ≠ m0 then ∑ s2' : Fin MS2, ∑ j' : Fin N, ∑ j : Fin N,
          (∑ k : Fin N, selProb (matchRel n) (C.2.1 (m0, s2)) (C.2.2 (m0, s3)) j k) *
            (if seqU2 (C.1 m0') (C.2.1 (m0', s2') j') = seqU2 (C.1 m0) (C.2.1 (m0, s2) j) then 1 else 0) else 0 := by
      intro m0'
      by_cases hm0' : m0' ≠ m0
      · simp only [if_pos hm0']
        have hpull : ∀ j : Fin N,
            ∑ k : Fin N, selProb (matchRel n) (C.2.1 (m0, s2)) (C.2.2 (m0, s3)) j k *
              (∑ s2' : Fin MS2, ∑ j' : Fin N,
                if seqU2 (C.1 m0') (C.2.1 (m0', s2') j') = seqU2 (C.1 m0) (C.2.1 (m0, s2) j) then 1 else 0) =
            ∑ s2' : Fin MS2, ∑ j' : Fin N,
              (∑ k : Fin N, selProb (matchRel n) (C.2.1 (m0, s2)) (C.2.2 (m0, s3)) j k) *
                (if seqU2 (C.1 m0') (C.2.1 (m0', s2') j') = seqU2 (C.1 m0) (C.2.1 (m0, s2) j) then 1 else 0) := by
          intro j; rw [← Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
        simp_rw [hpull]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · simp [hm0']
    have hcomm1 : (∑ j : Fin N, ∑ k : Fin N, ∑ m0' : Fin M0,
          selProb (matchRel n) (C.2.1 (m0, s2)) (C.2.2 (m0, s3)) j k *
            (if m0' ≠ m0 then ∑ s2' : Fin MS2, ∑ j' : Fin N,
              if seqU2 (C.1 m0') (C.2.1 (m0', s2') j') = seqU2 (C.1 m0) (C.2.1 (m0, s2) j) then 1 else 0 else 0)) =
        ∑ m0' : Fin M0, ∑ j : Fin N, ∑ k : Fin N,
          selProb (matchRel n) (C.2.1 (m0, s2)) (C.2.2 (m0, s3)) j k *
            (if m0' ≠ m0 then ∑ s2' : Fin MS2, ∑ j' : Fin N,
              if seqU2 (C.1 m0') (C.2.1 (m0', s2') j') = seqU2 (C.1 m0) (C.2.1 (m0, s2) j) then 1 else 0 else 0) := by
      calc _ = ∑ j : Fin N, ∑ m0' : Fin M0, ∑ k : Fin N, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hcomm1]; exact Finset.sum_congr rfl fun m0' _ => hswap m0'
  simp_rw [h1]
  -- Pull sums outside `finAvg`, then bound each fixed `(m0' ≠ m0, s2', j')` term by `1 / C(n, 7k)`
  rw [Finset.expect_sum_comm]
  calc _ ≤ ∑ _m0' : Fin M0, ((MS2 : ℝ) * (N : ℝ)) / (Nat.choose n (7 * (n / 20)) : ℝ) := by
        refine Finset.sum_le_sum fun m0' _ => ?_
        by_cases hm0' : m0' ≠ m0
        · simp only [if_pos hm0']
          rw [Finset.expect_sum_comm]
          calc _ ≤ ∑ _s2' : Fin MS2, (N : ℝ) / (Nat.choose n (7 * (n / 20)) : ℝ) := by
                refine Finset.sum_le_sum fun s2' _ => ?_
                rw [Finset.expect_sum_comm]
                calc _ ≤ ∑ _j' : Fin N, (1 : ℝ) / (Nat.choose n (7 * (n / 20)) : ℝ) := by
                      refine Finset.sum_le_sum fun j' _ => ?_
                      -- Average over `(C.1 m0', C.2.1 (m0', s2') j')` while holding `(C.1 m0, C.2.1 (m0, s2), C.2.2 (m0, s3))` fixed!
                      have hpair_ne : (m0', s2') ≠ (m0, s2) := fun he => hm0' (Prod.mk.inj he).1
                      rw [finAvg_codebook_pair221 hm0' hpair_ne (m0, s3)
                        (fun u1' u1 c2' c2 c3 =>
                          ∑ j : Fin N, (∑ k : Fin N, selProb (matchRel n) c2 c3 j k) *
                            (if seqU2 u1' (c2' j') = seqU2 u1 (c2 j) then 1 else 0))]
                      have hstep : finAvg (fun u1' : Ω1 n => finAvg (fun u1 : Ω1 n =>
                          finAvg (fun c2' : Fin N → Ω2 n => finAvg (fun c2 : Fin N → Ω2 n =>
                            finAvg (fun c3 : Fin N → Ω3 n =>
                              ∑ j : Fin N, (∑ k : Fin N, selProb (matchRel n) c2 c3 j k) *
                                (if seqU2 u1' (c2' j') = seqU2 u1 (c2 j) then 1 else 0)))))) ≤
                          1 / (Nat.choose n (7 * (n / 20)) : ℝ) := by
                        -- Cleaner: swap directly at the outer level without nested congr
                        rw [Finset.expect_comm]
                        refine le_trans (finAvg_mono fun u1 => ?_) (by rw [Fintype.expect_const])
                        rw [Finset.expect_comm]
                        have h2 : ∀ c2' : Fin N → Ω2 n,
                            finAvg (fun u1' : Ω1 n => finAvg (fun c2 : Fin N → Ω2 n =>
                              finAvg (fun c3 : Fin N → Ω3 n =>
                                ∑ j : Fin N, (∑ k : Fin N, selProb (matchRel n) c2 c3 j k) *
                                  (if seqU2 u1' (c2' j') = seqU2 u1 (c2 j) then 1 else 0)))) =
                            finAvg (fun c2 : Fin N → Ω2 n => finAvg (fun c3 : Fin N → Ω3 n =>
                              finAvg (fun u1' : Ω1 n =>
                                ∑ j : Fin N, (∑ k : Fin N, selProb (matchRel n) c2 c3 j k) *
                                  (if seqU2 u1' (c2' j') = seqU2 u1 (c2 j) then 1 else 0)))) := by
                          intro c2'; rw [Finset.expect_comm]
                          refine congrArg finAvg (funext fun c2 => Finset.expect_comm _ _ _)
                        simp_rw [h2]; rw [Finset.expect_comm]
                        refine le_trans (finAvg_mono fun c2 => ?_) (by rw [Fintype.expect_const])
                        rw [Finset.expect_comm]
                        refine le_trans (finAvg_mono fun c3 => ?_) (by rw [Fintype.expect_const])
                        -- Now `(u1, c2, c3)` are FIXED; average over `(c2', u1')`!
                        have hcoll : finAvg (fun c2' : Fin N → Ω2 n => finAvg (fun u1' : Ω1 n =>
                            ∑ j : Fin N, (∑ k : Fin N, selProb (matchRel n) c2 c3 j k) *
                              (if seqU2 u1' (c2' j') = seqU2 u1 (c2 j) then 1 else 0))) =
                            ∑ j : Fin N, (∑ k : Fin N, selProb (matchRel n) c2 c3 j k) *
                              finAvg (fun p : Ω1 n × Ω2 n => if seqU2 p.1 p.2 = seqU2 u1 (c2 j) then 1 else 0) := by
                          simp_rw [Finset.expect_sum_comm, finAvg_mul_const]
                          refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
                          rw [Finset.expect_comm, finAvg_prod]
                          exact congrArg finAvg (funext fun u1' =>
                            finAvg_pi_coord j' (fun ω2 => if seqU2 u1' ω2 = seqU2 u1 (c2 j) then (1 : ℝ) else 0))
                        rw [hcoll]
                        have hsum_sel_le1 : ∑ j : Fin N, ∑ k : Fin N, selProb (matchRel n) c2 c3 j k ≤ 1 :=
                          selProb_sum_le_one (matchRel n) c2 c3
                        calc _ ≤ ∑ j : Fin N, (∑ k : Fin N, selProb (matchRel n) c2 c3 j k) *
                                (1 / (Nat.choose n (7 * (n / 20)) : ℝ)) :=
                              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
                                (rec2_collision_prob hn20 (seqU2 u1 (c2 j)))
                                (Finset.sum_nonneg fun _ _ => selProb_nonneg ..)
                          _ = (∑ j : Fin N, ∑ k : Fin N, selProb (matchRel n) c2 c3 j k) *
                                (1 / (Nat.choose n (7 * (n / 20)) : ℝ)) := (Finset.sum_mul ..).symm
                          _ ≤ 1 * (1 / (Nat.choose n (7 * (n / 20)) : ℝ)) :=
                              mul_le_mul_of_nonneg_right hsum_sel_le1 (by positivity)
                          _ = 1 / (Nat.choose n (7 * (n / 20)) : ℝ) := one_mul _
                      exact hstep
                  _ = (N : ℝ) / (Nat.choose n (7 * (n / 20)) : ℝ) := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
            _ = ((MS2 : ℝ) * (N : ℝ)) / (Nat.choose n (7 * (n / 20)) : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        · simp only [hm0', ↓reduceIte, Fintype.expect_const]; positivity
    _ = ((M0 : ℝ) * (MS2 : ℝ) * (N : ℝ)) / (Nat.choose n (7 * (n / 20)) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma avg_R3_le {n M0 MS2 MS3 N : ℕ} (hn : 80 ≤ n)
    (m0 : Fin M0) (s2 : Fin MS2) (s3 : Fin MS3) :
    finAvg (fun C : Codebook n M0 MS2 MS3 N N => ∑ τ, tableLaw C τ * tR3Def m0 s2 s3 C τ) ≤
      ((M0 : ℝ) * (MS3 : ℝ) * (N : ℝ)) / (Nat.choose n (7 * (n / 20)) : ℝ) := by
  classical
  have hn20 : 20 ≤ n := by omega
  have := nonempty_Ω1 hn20; have := nonempty_Ω2 hn20; have := nonempty_Ω3 hn20
  let idx0 : Idx M0 MS2 MS3 := (m0, s2, s3)
  let tR3 := tR3Def (n := n) (N := N) m0 s2 s3
  change finAvg (fun C => ∑ τ, tableLaw C τ * tR3 C τ) ≤ _
  have h1 : ∀ C : Codebook n M0 MS2 MS3 N N,
      ∑ τ, tableLaw C τ * tR3 C τ =
        ∑ m0' : Fin M0, if m0' ≠ m0 then ∑ s3' : Fin MS3, ∑ k' : Fin N,
          ∑ k : Fin N, (∑ j : Fin N, selProb (matchRel n) (C.2.1 (m0, s2)) (C.2.2 (m0, s3)) j k) *
            (if seqU3 (C.1 m0') (C.2.2 (m0', s3') k') = seqU3 (C.1 m0) (C.2.2 (m0, s3) k) then 1 else 0) else 0 := by
    intro C
    dsimp only [tR3, tR3Def]
    rw [tableLaw, FiniteDistribution.sum_productFamily_mul_eval (binChoice C) (fun o => match o with
      | none => 0
      | some p => ∑ m0' : Fin M0, if m0' ≠ m0 then ∑ s3' : Fin MS3, ∑ k' : Fin N,
          if seqU3 (C.1 m0') (C.2.2 (m0', s3') k') = seqU3 (C.1 m0) (C.2.2 (m0, s3) p.2) then 1 else 0 else 0) (m0, s2, s3)]
    rw [Fintype.sum_option]; simp only [mul_zero, zero_add, binChoice_some, Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    have hcomm1 : (∑ j : Fin N, ∑ k : Fin N, ∑ m0' : Fin M0,
          selProb (matchRel n) (C.2.1 (m0, s2)) (C.2.2 (m0, s3)) j k *
            (if m0' ≠ m0 then ∑ s3' : Fin MS3, ∑ k' : Fin N,
              if seqU3 (C.1 m0') (C.2.2 (m0', s3') k') = seqU3 (C.1 m0) (C.2.2 (m0, s3) k) then 1 else 0 else 0)) =
        ∑ m0' : Fin M0, ∑ k : Fin N, ∑ j : Fin N,
          selProb (matchRel n) (C.2.1 (m0, s2)) (C.2.2 (m0, s3)) j k *
            (if m0' ≠ m0 then ∑ s3' : Fin MS3, ∑ k' : Fin N,
              if seqU3 (C.1 m0') (C.2.2 (m0', s3') k') = seqU3 (C.1 m0) (C.2.2 (m0, s3) k) then 1 else 0 else 0) := by
      calc _ = ∑ k : Fin N, ∑ j : Fin N, ∑ m0' : Fin M0, _ := Finset.sum_comm
        _ = ∑ k : Fin N, ∑ m0' : Fin M0, ∑ j : Fin N, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hcomm1]
    refine Finset.sum_congr rfl fun m0' _ => ?_
    by_cases hm0' : m0' ≠ m0
    · simp only [if_pos hm0']
      have hpull : ∀ k : Fin N,
          ∑ j : Fin N, selProb (matchRel n) (C.2.1 (m0, s2)) (C.2.2 (m0, s3)) j k *
            (∑ s3' : Fin MS3, ∑ k' : Fin N,
              if seqU3 (C.1 m0') (C.2.2 (m0', s3') k') = seqU3 (C.1 m0) (C.2.2 (m0, s3) k) then 1 else 0) =
          ∑ s3' : Fin MS3, ∑ k' : Fin N,
            (∑ j : Fin N, selProb (matchRel n) (C.2.1 (m0, s2)) (C.2.2 (m0, s3)) j k) *
              (if seqU3 (C.1 m0') (C.2.2 (m0', s3') k') = seqU3 (C.1 m0) (C.2.2 (m0, s3) k) then 1 else 0) := by
        intro k; rw [← Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
      simp_rw [hpull]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    · simp [hm0']
  simp_rw [h1]
  rw [Finset.expect_sum_comm]
  calc _ ≤ ∑ _m0' : Fin M0, ((MS3 : ℝ) * (N : ℝ)) / (Nat.choose n (7 * (n / 20)) : ℝ) := by
        refine Finset.sum_le_sum fun m0' _ => ?_
        by_cases hm0' : m0' ≠ m0
        · simp only [if_pos hm0']; rw [Finset.expect_sum_comm]
          calc _ ≤ ∑ _s3' : Fin MS3, (N : ℝ) / (Nat.choose n (7 * (n / 20)) : ℝ) := by
                refine Finset.sum_le_sum fun s3' _ => ?_
                rw [Finset.expect_sum_comm]
                calc _ ≤ ∑ _k' : Fin N, (1 : ℝ) / (Nat.choose n (7 * (n / 20)) : ℝ) := by
                      refine Finset.sum_le_sum fun k' _ => ?_
                      have hpair_ne : (m0', s3') ≠ (m0, s3) := fun he => hm0' (Prod.mk.inj he).1
                      rw [finAvg_codebook_pair212 hm0' (m0, s2) hpair_ne
                        (fun u1' u1 c2 c3' c3 =>
                          ∑ k : Fin N, (∑ j : Fin N, selProb (matchRel n) c2 c3 j k) *
                            (if seqU3 u1' (c3' k') = seqU3 u1 (c3 k) then 1 else 0))]
                      rw [Finset.expect_comm]
                      refine le_trans (finAvg_mono fun u1 => ?_) (by rw [Fintype.expect_const])
                      rw [Finset.expect_comm]
                      refine le_trans (finAvg_mono fun c2 => ?_) (by rw [Fintype.expect_const])
                      have hsw : ∀ u1' : Ω1 n,
                          finAvg (fun c3' : Fin N → Ω3 n => finAvg (fun c3 : Fin N → Ω3 n =>
                            ∑ k : Fin N, (∑ j : Fin N, selProb (matchRel n) c2 c3 j k) *
                              (if seqU3 u1' (c3' k') = seqU3 u1 (c3 k) then 1 else 0))) =
                          finAvg (fun c3 : Fin N → Ω3 n => finAvg (fun c3' : Fin N → Ω3 n =>
                            ∑ k : Fin N, (∑ j : Fin N, selProb (matchRel n) c2 c3 j k) *
                              (if seqU3 u1' (c3' k') = seqU3 u1 (c3 k) then 1 else 0))) := fun _ => Finset.expect_comm _ _ _
                      simp_rw [hsw]; rw [Finset.expect_comm]
                      refine le_trans (finAvg_mono fun c3 => ?_) (by rw [Fintype.expect_const])
                      have hcoll : finAvg (fun u1' : Ω1 n => finAvg (fun c3' : Fin N → Ω3 n =>
                          ∑ k : Fin N, (∑ j : Fin N, selProb (matchRel n) c2 c3 j k) *
                            (if seqU3 u1' (c3' k') = seqU3 u1 (c3 k) then 1 else 0))) =
                          ∑ k : Fin N, (∑ j : Fin N, selProb (matchRel n) c2 c3 j k) *
                            finAvg (fun p : Ω1 n × Ω3 n => if seqU3 p.1 p.2 = seqU3 u1 (c3 k) then 1 else 0) := by
                        simp_rw [Finset.expect_sum_comm, finAvg_mul_const]
                        refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
                        rw [finAvg_prod]
                        exact congrArg finAvg (funext fun u1' =>
                          finAvg_pi_coord k' (fun ω3 => if seqU3 u1' ω3 = seqU3 u1 (c3 k) then (1 : ℝ) else 0))
                      rw [hcoll]
                      have hsum_sel_le1 : ∑ k : Fin N, ∑ j : Fin N, selProb (matchRel n) c2 c3 j k ≤ 1 := by
                        rw [Finset.sum_comm]
                        exact selProb_sum_le_one (matchRel n) c2 c3
                      calc _ ≤ ∑ k : Fin N, (∑ j : Fin N, selProb (matchRel n) c2 c3 j k) *
                              (1 / (Nat.choose n (7 * (n / 20)) : ℝ)) :=
                            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
                              (rec3_collision_prob hn20 (seqU3 u1 (c3 k)))
                              (Finset.sum_nonneg fun _ _ => selProb_nonneg ..)
                        _ = (∑ k : Fin N, ∑ j : Fin N, selProb (matchRel n) c2 c3 j k) *
                              (1 / (Nat.choose n (7 * (n / 20)) : ℝ)) := (Finset.sum_mul ..).symm
                        _ ≤ 1 * (1 / (Nat.choose n (7 * (n / 20)) : ℝ)) :=
                            mul_le_mul_of_nonneg_right hsum_sel_le1 (by positivity)
                        _ = 1 / (Nat.choose n (7 * (n / 20)) : ℝ) := one_mul _
                  _ = (N : ℝ) / (Nat.choose n (7 * (n / 20)) : ℝ) := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
            _ = ((MS3 : ℝ) * (N : ℝ)) / (Nat.choose n (7 * (n / 20)) : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        · simp only [hm0', ↓reduceIte, Fintype.expect_const]; positivity
    _ = ((M0 : ℝ) * (MS3 : ℝ) * (N : ℝ)) / (Nat.choose n (7 * (n / 20)) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma avg_Bad_le {n M0 MS2 MS3 N : ℕ} (hn : 80 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (m0 : Fin M0) (s2 : Fin MS2) (s3 : Fin MS3) :
    finAvg (fun C : Codebook n M0 MS2 MS3 N N => ∑ τ, tableLaw C τ * tBadDef δ m0 s2 s3 C τ) ≤
      64 / ((n : ℝ) * δ ^ 2) := by
  classical
  have hn20 : 20 ≤ n := by omega
  have := nonempty_Ω1 hn20; have := nonempty_Ω2 hn20; have := nonempty_Ω3 hn20
  let idx0 : Idx M0 MS2 MS3 := (m0, s2, s3)
  let tBad := tBadDef (n := n) (N := N) δ m0 s2 s3
  change finAvg (fun C => ∑ τ, tableLaw C τ * tBad C τ) ≤ _
  refine le_trans (finAvg_mono fun C => ?_) (by rw [Fintype.expect_const])
  calc ∑ τ, tableLaw C τ * tBad C τ
    _ ≤ ∑ τ, tableLaw C τ * (64 / ((n : ℝ) * δ ^ 2)) := by
        refine Finset.sum_le_sum fun τ _ => ?_
        by_cases hval : validTable C τ
        · refine mul_le_mul_of_nonneg_left ?_ ((tableLaw C).probability_nonnegative τ)
          dsimp only [tBad, tBadDef]
          cases hτ : τ (m0, s2, s3) with
          | none => positivity
          | some p => exact bad_erasure_prob_le hn hδ _ _ _ (hval (m0, s2, s3) p hτ)
        · rw [tableLaw_eq_zero_of_not_valid C τ hval, zero_mul, zero_mul]
    _ = 64 / ((n : ℝ) * δ ^ 2) := by rw [← Finset.sum_mul, (tableLaw C).sum_probability_eq_one, one_mul]

private lemma avg_Ev1_le {n M0 MS2 MS3 N : ℕ} (hn : 80 ≤ n)
    (hN : 12000001 ≤ N) (hNp : ((N - 1 : ℕ) : ℝ) * pMatch n ≤ 1) (δ : ℝ)
    (m0 : Fin M0) (s2 : Fin MS2) (s3 : Fin MS3) :
    finAvg (fun C : Codebook n M0 MS2 MS3 N N => ∑ τ, tableLaw C τ * tEv1Def δ m0 s2 s3 C τ) ≤
      (M0 : ℝ) * (MS2 : ℝ) * (MS3 : ℝ) * 24 * ((n + 1 : ℝ) ^ 3) *
        (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HX_n n - δ))) := by
  classical
  have hn20 : 20 ≤ n := by omega
  have := nonempty_Ω1 hn20; have := nonempty_Ω2 hn20; have := nonempty_Ω3 hn20
  obtain ⟨hdom1, hdom3a, hdom3b, hdom4a, hdom4b⟩ := domination_constants hn hN hNp
  let idx0 : Idx M0 MS2 MS3 := (m0, s2, s3)
  let goodAg := goodAgDef (n := n) (N := N) δ m0 s2 s3
  let tEv1 := tEv1Def (n := n) (N := N) δ m0 s2 s3
  have hsel_sum_le1 : ∀ (c2 : Fin N → Ω2 n) (c3 : Fin N → Ω3 n),
      ∑ j : Fin N, ∑ k : Fin N, selProb (matchRel n) c2 c3 j k ≤ 1 := selProb_sum_le_one (matchRel n)
  change finAvg (fun C => ∑ τ, tableLaw C τ * tEv1 C τ) ≤ _
  have hrew : ∀ C : Codebook n M0 MS2 MS3 N N,
      ∑ τ, tableLaw C τ * tEv1 C τ =
        ∑ m0' : Fin M0, if m0' ≠ m0 then ∑ s2' : Fin MS2, ∑ s3' : Fin MS3,
          ∑ j : Fin N, ∑ k : Fin N, selProb (matchRel n) (C.2.1 (m0, s2)) (C.2.2 (m0, s3)) j k *
            (∑ j' : Fin N, ∑ k' : Fin N, selProb (matchRel n) (C.2.1 (m0', s2')) (C.2.2 (m0', s3')) j' k' *
              goodAg C (j, k) (m0', s2', s3') (j', k')) else 0 := by
    intro C
    have hsplit : ∀ τ, tableLaw C τ * tEv1 C τ =
        ∑ m0' : Fin M0, if m0' ≠ m0 then ∑ s2' : Fin MS2, ∑ s3' : Fin MS3,
          tableLaw C τ * (match τ idx0, τ (m0', s2', s3') with
            | some p, some p' => goodAg C p (m0', s2', s3') p'
            | _, _ => 0) else 0 := by
      intro τ; dsimp only [tEv1, tEv1Def, idx0]; cases τ (m0, s2, s3) with
      | none => simp
      | some p =>
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m0' _ => ?_
        split_ifs
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s2' _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s3' _ => by cases τ (m0', s2', s3') <;> simp [goodAg]
        · simp
    simp_rw [hsplit]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m0' _ => ?_
    by_cases hm0' : m0' ≠ m0
    · simp only [if_pos hm0']; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s2' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s3' _ => ?_
      have hidx_ne : idx0 ≠ (m0', s2', s3') := fun he => hm0' (Prod.mk.inj he).1.symm
      rw [sum_tableLaw_pair C hidx_ne (fun o1 o2 => match o1, o2 with | some p, some p' => goodAg C p (m0', s2', s3') p' | _, _ => 0)]
      rw [Fintype.sum_option]; simp only [Fintype.sum_option, mul_zero, zero_add, Finset.sum_const_zero]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k' _ => by simp only [binChoice_some, idx0]; ring
    · simp [hm0']
  simp_rw [hrew]; rw [Finset.expect_sum_comm]
  set B1 : ℝ := 24 * ((n + 1 : ℝ) ^ 3) * (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HX_n n - δ)))
  have hB1_nn : 0 ≤ B1 := by positivity
  calc _ ≤ ∑ _m0' : Fin M0, (MS2 : ℝ) * (MS3 : ℝ) * B1 := by
        refine Finset.sum_le_sum fun m0' _ => ?_
        by_cases hm0' : m0' ≠ m0
        · simp only [if_pos hm0']; rw [Finset.expect_sum_comm]
          calc _ ≤ ∑ _s2' : Fin MS2, (MS3 : ℝ) * B1 := by
                refine Finset.sum_le_sum fun s2' _ => ?_
                rw [Finset.expect_sum_comm]
                calc _ ≤ ∑ _s3' : Fin MS3, B1 := by
                      refine Finset.sum_le_sum fun s3' _ => ?_
                      have h2ne : (m0, s2) ≠ (m0', s2') := fun he => hm0' (Prod.mk.inj he).1.symm
                      have h3ne : (m0, s3) ≠ (m0', s3') := fun he => hm0' (Prod.mk.inj he).1.symm
                      dsimp only [goodAg, goodAgDef]
                      rw [finAvg_codebook_pair222 hm0'.symm h2ne h3ne
                        (fun u1 u1' c2 c2' c3 c3' =>
                          ∑ j : Fin N, ∑ k : Fin N, selProb (matchRel n) c2 c3 j k *
                            (∑ j' : Fin N, ∑ k' : Fin N, selProb (matchRel n) c2' c3' j' k' *
                              ∑ E : Finset (Fin n), erasurePattern n E *
                                (if isGoodErasure n δ u1 (c2 j) (c3 k) E ∧
                                    agreeOn E (seqX u1 (c2 j) (c3 k)) (seqX u1' (c2' j') (c3' k')) then 1 else 0)))]
                      -- Pull `(u1, c2, c3)` outside `(u1', c2', c3')`!
                      refine le_trans (finAvg_mono fun u1 => ?_) (by rw [Fintype.expect_const])
                      rw [Finset.expect_comm]
                      refine le_trans (finAvg_mono fun c2 => ?_) (by rw [Fintype.expect_const])
                      have hsw1 : ∀ u1' : Ω1 n,
                          finAvg (fun c2' : Fin N → Ω2 n => finAvg (fun c3 : Fin N → Ω3 n =>
                            finAvg (fun c3' : Fin N → Ω3 n =>
                              ∑ j : Fin N, ∑ k : Fin N, selProb (matchRel n) c2 c3 j k *
                                (∑ j' : Fin N, ∑ k' : Fin N, selProb (matchRel n) c2' c3' j' k' *
                                  ∑ E : Finset (Fin n), erasurePattern n E *
                                    (if isGoodErasure n δ u1 (c2 j) (c3 k) E ∧
                                        agreeOn E (seqX u1 (c2 j) (c3 k)) (seqX u1' (c2' j') (c3' k')) then 1 else 0))))) =
                          finAvg (fun c3 : Fin N → Ω3 n => finAvg (fun c2' : Fin N → Ω2 n =>
                            finAvg (fun c3' : Fin N → Ω3 n =>
                              ∑ j : Fin N, ∑ k : Fin N, selProb (matchRel n) c2 c3 j k *
                                (∑ j' : Fin N, ∑ k' : Fin N, selProb (matchRel n) c2' c3' j' k' *
                                  ∑ E : Finset (Fin n), erasurePattern n E *
                                    (if isGoodErasure n δ u1 (c2 j) (c3 k) E ∧
                                        agreeOn E (seqX u1 (c2 j) (c3 k)) (seqX u1' (c2' j') (c3' k')) then 1 else 0))))) :=
                        fun _ => Finset.expect_comm _ _ _
                      simp_rw [hsw1]; rw [Finset.expect_comm]
                      refine le_trans (finAvg_mono fun c3 => ?_) (by rw [Fintype.expect_const])
                      -- Now `(u1, c2, c3)` are FIXED! Pull `∑ j, ∑ k, selProb c2 c3 j k * (...)` outside `finAvg_{u1', c2', c3'}`!
                      have hinner : ∀ j k : Fin N, matchRel n (c2 j) (c3 k) →
                          finAvg (fun u1' : Ω1 n => finAvg (fun c2' : Fin N → Ω2 n =>
                            finAvg (fun c3' : Fin N → Ω3 n =>
                              ∑ j' : Fin N, ∑ k' : Fin N, selProb (matchRel n) c2' c3' j' k' *
                                ∑ E : Finset (Fin n), erasurePattern n E *
                                  (if isGoodErasure n δ u1 (c2 j) (c3 k) E ∧
                                      agreeOn E (seqX u1 (c2 j) (c3 k)) (seqX u1' (c2' j') (c3' k')) then 1 else 0)))) ≤ B1 := by
                        intro j k hm_jk
                        -- Decompose by `ω2' = c2' j', ω3' = c3' k'` and apply `tieBreak_single_le` + `hdom1` + `event1_good_erasure_bound`!
                        have hdecomp : ∀ u1' c2' c3',
                            (∑ j' : Fin N, ∑ k' : Fin N, selProb (matchRel n) c2' c3' j' k' *
                              ∑ E : Finset (Fin n), erasurePattern n E *
                                (if isGoodErasure n δ u1 (c2 j) (c3 k) E ∧
                                    agreeOn E (seqX u1 (c2 j) (c3 k)) (seqX u1' (c2' j') (c3' k')) then 1 else 0)) =
                            ∑ E : Finset (Fin n), erasurePattern n E *
                              ∑ ω2' : Ω2 n, ∑ ω3' : Ω3 n,
                                (if matchRel n ω2' ω3' ∧ isGoodErasure n δ u1 (c2 j) (c3 k) E ∧
                                    agreeOn E (seqX u1 (c2 j) (c3 k)) (seqX u1' ω2' ω3') then (1 : ℝ) else 0) *
                                (∑ j' : Fin N, ∑ k' : Fin N,
                                  if c2' j' = ω2' ∧ c3' k' = ω3' then selProb (matchRel n) c2' c3' j' k' else 0) := by
                          intro u1' c2' c3'
                          have hpt' : ∀ j' k', selProb (matchRel n) c2' c3' j' k' *
                              (∑ E : Finset (Fin n), erasurePattern n E *
                                (if isGoodErasure n δ u1 (c2 j) (c3 k) E ∧
                                    agreeOn E (seqX u1 (c2 j) (c3 k)) (seqX u1' (c2' j') (c3' k')) then 1 else 0)) =
                              ∑ E : Finset (Fin n), erasurePattern n E *
                                ∑ ω2' : Ω2 n, ∑ ω3' : Ω3 n,
                                  (if matchRel n ω2' ω3' ∧ isGoodErasure n δ u1 (c2 j) (c3 k) E ∧
                                      agreeOn E (seqX u1 (c2 j) (c3 k)) (seqX u1' ω2' ω3') then (1 : ℝ) else 0) *
                                  (if c2' j' = ω2' ∧ c3' k' = ω3' then selProb (matchRel n) c2' c3' j' k' else 0) := by
                            intro j' k'
                            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun E _ => ?_
                            rw [Finset.sum_eq_single (c2' j')]
                            · rw [Finset.sum_eq_single (c3' k')]
                              · by_cases hm' : matchRel n (c2' j') (c3' k') <;>
                                simp [selProb_apply, hm', mul_comm]
                              · intro _ _ hne; simp [hne.symm]
                              · intro h; exact absurd (Finset.mem_univ _) h
                            · intro _ _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne.symm]
                            · intro h; exact absurd (Finset.mem_univ _) h
                          simp_rw [hpt']
                          rw [finset_sum_swap_2_1]
                          -- Pull `erasurePattern n E` and `∑ ω2', ∑ ω3'` outside `∑ j', ∑ k'`
                          refine Finset.sum_congr rfl fun E _ => ?_
                          simp_rw [← Finset.mul_sum]; congr 1
                          rw [finset_sum_swap_2_1]
                          refine Finset.sum_congr rfl fun ω2' _ => ?_
                          rw [finset_sum_swap_2_1]
                          refine Finset.sum_congr rfl fun ω3' _ => ?_
                          simp_rw [← Finset.mul_sum]
                        simp_rw [hdecomp]
                        have hstep_u1' : ∀ u1' : Ω1 n,
                            finAvg (fun c2' : Fin N → Ω2 n => finAvg (fun c3' : Fin N → Ω3 n =>
                              ∑ E : Finset (Fin n), erasurePattern n E *
                                ∑ ω2' : Ω2 n, ∑ ω3' : Ω3 n,
                                  (if matchRel n ω2' ω3' ∧ isGoodErasure n δ u1 (c2 j) (c3 k) E ∧
                                      agreeOn E (seqX u1 (c2 j) (c3 k)) (seqX u1' ω2' ω3') then (1 : ℝ) else 0) *
                                  (∑ j' : Fin N, ∑ k' : Fin N,
                                    if c2' j' = ω2' ∧ c3' k' = ω3' then selProb (matchRel n) c2' c3' j' k' else 0))) ≤
                            ∑ E : Finset (Fin n), erasurePattern n E *
                              ∑ ω2' : Ω2 n, ∑ ω3' : Ω3 n,
                                (if matchRel n ω2' ω3' ∧ isGoodErasure n δ u1 (c2 j) (c3 k) E ∧
                                    agreeOn E (seqX u1 (c2 j) (c3 k)) (seqX u1' ω2' ω3') then (1 : ℝ) else 0) *
                                (24 / ((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ))) := by
                          intro u1'
                          rw [finAvg_prod_curry, Finset.expect_sum_comm]
                          refine Finset.sum_le_sum fun E _ => ?_
                          rw [finAvg_mul_const]
                          refine mul_le_mul_of_nonneg_left ?_ ((erasurePattern n).probability_nonnegative E)
                          rw [Finset.expect_sum_comm]
                          refine Finset.sum_le_sum fun ω2' _ => ?_
                          rw [Finset.expect_sum_comm]
                          refine Finset.sum_le_sum fun ω3' _ => ?_
                          rw [finAvg_mul_const]
                          by_cases hcond : matchRel n ω2' ω3' ∧ isGoodErasure n δ u1 (c2 j) (c3 k) E ∧
                              agreeOn E (seqX u1 (c2 j) (c3 k)) (seqX u1' ω2' ω3')
                          · simp only [if_pos hcond, one_mul]
                            exact le_trans (tieBreak_single_le (matchRel n) (by omega) ω2' ω3' hcond.1) hdom1
                          · simp [hcond]
                        calc _ ≤ finAvg (fun u1' : Ω1 n =>
                                ∑ E : Finset (Fin n), erasurePattern n E *
                                  ∑ ω2' : Ω2 n, ∑ ω3' : Ω3 n,
                                    (if matchRel n ω2' ω3' ∧ isGoodErasure n δ u1 (c2 j) (c3 k) E ∧
                                        agreeOn E (seqX u1 (c2 j) (c3 k)) (seqX u1' ω2' ω3') then (1 : ℝ) else 0) *
                                    (24 / ((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ)))) := finAvg_mono hstep_u1'
                          _ = ∑ E : Finset (Fin n), erasurePattern n E *
                                (24 * ((∑ p : Ω1 n × Ω2 n × Ω3 n,
                                    if matchRel n p.2.1 p.2.2 ∧ isGoodErasure n δ u1 (c2 j) (c3 k) E ∧
                                        agreeOn E (seqX u1 (c2 j) (c3 k)) (seqX p.1 p.2.1 p.2.2) then (1 : ℝ) else 0) /
                                  ((Fintype.card (Ω1 n) : ℝ) * (Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ)))) := by
                              rw [Finset.expect_sum_comm]; refine Finset.sum_congr rfl fun E _ => ?_
                              rw [finAvg_mul_const]; congr 1
                              simp only [Fintype.expect_eq_sum_div_card]
                              simp_rw [← Finset.sum_mul, Fintype.sum_prod_type]
                              ring
                          _ ≤ ∑ E : Finset (Fin n), erasurePattern n E * B1 := by
                              refine Finset.sum_le_sum fun E _ => mul_le_mul_of_nonneg_left ?_ ((erasurePattern n).probability_nonnegative E)
                              by_cases hg : isGoodErasure n δ u1 (c2 j) (c3 k) E
                              · have hrew_g : (∑ p : Ω1 n × Ω2 n × Ω3 n,
                                    if matchRel n p.2.1 p.2.2 ∧ isGoodErasure n δ u1 (c2 j) (c3 k) E ∧
                                        agreeOn E (seqX u1 (c2 j) (c3 k)) (seqX p.1 p.2.1 p.2.2) then (1 : ℝ) else 0) =
                                    ∑ p : Ω1 n × Ω2 n × Ω3 n,
                                      if matchRel n p.2.1 p.2.2 ∧ agreeOn E (seqX u1 (c2 j) (c3 k)) (seqX p.1 p.2.1 p.2.2) then 1 else 0 :=
                                  Finset.sum_congr rfl fun p _ => by simp [hg]
                                rw [hrew_g]
                                have hev := event1_good_erasure_bound (by omega) u1 (c2 j) (c3 k) hm_jk E hg
                                have hmul := mul_le_mul_of_nonneg_left hev (by norm_num : (0 : ℝ) ≤ 24)
                                dsimp only [B1]; linarith
                              · simp only [hg, false_and, and_false, ↓reduceIte, Finset.sum_const_zero, zero_div, mul_zero]
                                exact hB1_nn
                          _ = B1 := by rw [← Finset.sum_mul, (erasurePattern n).sum_probability_eq_one, one_mul]
                      -- Combine over `(j, k)` using `∑ j k, selProb ≤ 1`!
                      have hpull_jk : finAvg (fun u1' : Ω1 n => finAvg (fun c2' : Fin N → Ω2 n =>
                          finAvg (fun c3' : Fin N → Ω3 n =>
                            ∑ j : Fin N, ∑ k : Fin N, selProb (matchRel n) c2 c3 j k *
                              (∑ j' : Fin N, ∑ k' : Fin N, selProb (matchRel n) c2' c3' j' k' *
                                ∑ E : Finset (Fin n), erasurePattern n E *
                                  (if isGoodErasure n δ u1 (c2 j) (c3 k) E ∧
                                      agreeOn E (seqX u1 (c2 j) (c3 k)) (seqX u1' (c2' j') (c3' k')) then 1 else 0))))) =
                          ∑ j : Fin N, ∑ k : Fin N, selProb (matchRel n) c2 c3 j k *
                            finAvg (fun u1' : Ω1 n => finAvg (fun c2' : Fin N → Ω2 n =>
                              finAvg (fun c3' : Fin N → Ω3 n =>
                                ∑ j' : Fin N, ∑ k' : Fin N, selProb (matchRel n) c2' c3' j' k' *
                                  ∑ E : Finset (Fin n), erasurePattern n E *
                                    (if isGoodErasure n δ u1 (c2 j) (c3 k) E ∧
                                        agreeOn E (seqX u1 (c2 j) (c3 k)) (seqX u1' (c2' j') (c3' k')) then 1 else 0)))) := by
                        simp_rw [finAvg_sum_sum_mul]
                      rw [hpull_jk]
                      calc _ ≤ ∑ j : Fin N, ∑ k : Fin N, selProb (matchRel n) c2 c3 j k * B1 := by
                            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
                            by_cases hm_jk : matchRel n (c2 j) (c3 k)
                            · exact mul_le_mul_of_nonneg_left (hinner j k hm_jk) (selProb_nonneg ..)
                            · simp [selProb_apply, hm_jk]
                        _ = (∑ j : Fin N, ∑ k : Fin N, selProb (matchRel n) c2 c3 j k) * B1 := by
                            simp_rw [← Finset.sum_mul]
                        _ ≤ 1 * B1 := mul_le_mul_of_nonneg_right (hsel_sum_le1 c2 c3) hB1_nn
                        _ = B1 := one_mul _
                  _ = (MS3 : ℝ) * B1 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ = (MS2 : ℝ) * (MS3 : ℝ) * B1 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        · simp only [hm0', ↓reduceIte, Fintype.expect_const]; positivity
    _ = (M0 : ℝ) * (MS2 : ℝ) * (MS3 : ℝ) * 24 * ((n + 1 : ℝ) ^ 3) *
          (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HX_n n - δ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp only [B1]; ring

private lemma avg_Ev2_le {n M0 MS2 MS3 N : ℕ} (hn : 80 ≤ n)
    (hN : 12000001 ≤ N) (hNp : ((N - 1 : ℕ) : ℝ) * pMatch n ≤ 1) (δ : ℝ)
    (m0 : Fin M0) (s2 : Fin MS2) (s3 : Fin MS3) :
    finAvg (fun C : Codebook n M0 MS2 MS3 N N => ∑ τ, tableLaw C τ * tEv2Def δ m0 s2 s3 C τ) ≤
      (MS2 : ℝ) * (MS3 : ℝ) * 24 * ((n + 1 : ℝ) ^ 6) *
        (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HXgU1_n n - δ))) := by
  classical
  have hn20 : 20 ≤ n := by omega
  have := nonempty_Ω1 hn20; have := nonempty_Ω2 hn20; have := nonempty_Ω3 hn20
  obtain ⟨hdom1, hdom3a, hdom3b, hdom4a, hdom4b⟩ := domination_constants hn hN hNp
  let idx0 : Idx M0 MS2 MS3 := (m0, s2, s3)
  let goodAg := goodAgDef (n := n) (N := N) δ m0 s2 s3
  let tEv2 := tEv2Def (n := n) (N := N) δ m0 s2 s3
  have hsel_sum_le1 : ∀ (c2 : Fin N → Ω2 n) (c3 : Fin N → Ω3 n),
      ∑ j : Fin N, ∑ k : Fin N, selProb (matchRel n) c2 c3 j k ≤ 1 := selProb_sum_le_one (matchRel n)
  change finAvg (fun C => ∑ τ, tableLaw C τ * tEv2 C τ) ≤ _
  have hrew : ∀ C : Codebook n M0 MS2 MS3 N N,
      ∑ τ, tableLaw C τ * tEv2 C τ =
        ∑ s2' : Fin MS2, if s2' ≠ s2 then ∑ s3' : Fin MS3, if s3' ≠ s3 then
          ∑ j : Fin N, ∑ k : Fin N, selProb (matchRel n) (C.2.1 (m0, s2)) (C.2.2 (m0, s3)) j k *
            (∑ j' : Fin N, ∑ k' : Fin N, selProb (matchRel n) (C.2.1 (m0, s2')) (C.2.2 (m0, s3')) j' k' *
              goodAg C (j, k) (m0, s2', s3') (j', k')) else 0 else 0 := by
    intro C
    have hsplit : ∀ τ, tableLaw C τ * tEv2 C τ =
        ∑ s2' : Fin MS2, if s2' ≠ s2 then ∑ s3' : Fin MS3, if s3' ≠ s3 then
          tableLaw C τ * (match τ idx0, τ (m0, s2', s3') with
            | some p, some p' => goodAg C p (m0, s2', s3') p'
            | _, _ => 0) else 0 else 0 := by
      intro τ; dsimp only [tEv2, tEv2Def, idx0]; cases τ (m0, s2, s3) with
      | none => simp
      | some p =>
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s2' _ => ?_
        split_ifs
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s3' _ => by
            split_ifs
            · cases τ (m0, s2', s3') <;> simp [goodAg]
            · simp
        · simp
    simp_rw [hsplit]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s2' _ => ?_
    by_cases hs2' : s2' ≠ s2
    · simp only [if_pos hs2']; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s3' _ => ?_
      by_cases hs3' : s3' ≠ s3
      · simp only [if_pos hs3']
        have hidx_ne : idx0 ≠ (m0, s2', s3') := fun he => hs2' (Prod.mk.inj (Prod.mk.inj he).2).1.symm
        rw [sum_tableLaw_pair C hidx_ne (fun o1 o2 => match o1, o2 with | some p, some p' => goodAg C p (m0, s2', s3') p' | _, _ => 0)]
        rw [Fintype.sum_option]; simp only [Fintype.sum_option, mul_zero, zero_add, Finset.sum_const_zero]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ => by simp only [binChoice_some, idx0]; ring
      · simp [hs3']
    · simp [hs2']
  simp_rw [hrew]; rw [Finset.expect_sum_comm]
  set B2 : ℝ := 24 * ((n + 1 : ℝ) ^ 6) * (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HXgU1_n n - δ)))
  have hB2_nn : 0 ≤ B2 := by positivity
  calc _ ≤ ∑ _s2' : Fin MS2, (MS3 : ℝ) * B2 := by
        refine Finset.sum_le_sum fun s2' _ => ?_
        by_cases hs2' : s2' ≠ s2
        · simp only [if_pos hs2']; rw [Finset.expect_sum_comm]
          calc _ ≤ ∑ _s3' : Fin MS3, B2 := by
                refine Finset.sum_le_sum fun s3' _ => ?_
                by_cases hs3' : s3' ≠ s3
                · simp only [if_pos hs3']
                  have h2ne : (m0, s2) ≠ (m0, s2') := fun he => hs2' (Prod.mk.inj he).2.symm
                  have h3ne : (m0, s3) ≠ (m0, s3') := fun he => hs3' (Prod.mk.inj he).2.symm
                  dsimp only [goodAg, goodAgDef]
                  rw [finAvg_codebook_pair122 m0 h2ne h3ne
                    (fun u1 c2 c2' c3 c3' =>
                      ∑ j : Fin N, ∑ k : Fin N, selProb (matchRel n) c2 c3 j k *
                        (∑ j' : Fin N, ∑ k' : Fin N, selProb (matchRel n) c2' c3' j' k' *
                          ∑ E : Finset (Fin n), erasurePattern n E *
                            (if isGoodErasure n δ u1 (c2 j) (c3 k) E ∧
                                agreeOn E (seqX u1 (c2 j) (c3 k)) (seqX u1 (c2' j') (c3' k')) then 1 else 0)))]
                  refine le_trans (finAvg_mono fun u1 => ?_) (by rw [Fintype.expect_const])
                  refine le_trans (finAvg_mono fun c2 => ?_) (by rw [Fintype.expect_const])
                  rw [Finset.expect_comm]
                  refine le_trans (finAvg_mono fun c3 => ?_) (by rw [Fintype.expect_const])
                  have hinner : ∀ j k : Fin N, matchRel n (c2 j) (c3 k) →
                      finAvg (fun c2' : Fin N → Ω2 n => finAvg (fun c3' : Fin N → Ω3 n =>
                        ∑ j' : Fin N, ∑ k' : Fin N, selProb (matchRel n) c2' c3' j' k' *
                          ∑ E : Finset (Fin n), erasurePattern n E *
                            (if isGoodErasure n δ u1 (c2 j) (c3 k) E ∧
                                agreeOn E (seqX u1 (c2 j) (c3 k)) (seqX u1 (c2' j') (c3' k')) then 1 else 0))) ≤ B2 := by
                    intro j k hm_jk
                    have hdecomp : ∀ c2' c3',
                        (∑ j' : Fin N, ∑ k' : Fin N, selProb (matchRel n) c2' c3' j' k' *
                          ∑ E : Finset (Fin n), erasurePattern n E *
                            (if isGoodErasure n δ u1 (c2 j) (c3 k) E ∧
                                agreeOn E (seqX u1 (c2 j) (c3 k)) (seqX u1 (c2' j') (c3' k')) then 1 else 0)) =
                        ∑ E : Finset (Fin n), erasurePattern n E *
                          ∑ ω2' : Ω2 n, ∑ ω3' : Ω3 n,
                            (if matchRel n ω2' ω3' ∧ isGoodErasure n δ u1 (c2 j) (c3 k) E ∧
                                agreeOn E (seqX u1 (c2 j) (c3 k)) (seqX u1 ω2' ω3') then (1 : ℝ) else 0) *
                            (∑ j' : Fin N, ∑ k' : Fin N,
                              if c2' j' = ω2' ∧ c3' k' = ω3' then selProb (matchRel n) c2' c3' j' k' else 0) := by
                      intro c2' c3'
                      have hpt' : ∀ j' k', selProb (matchRel n) c2' c3' j' k' *
                          (∑ E : Finset (Fin n), erasurePattern n E *
                            (if isGoodErasure n δ u1 (c2 j) (c3 k) E ∧
                                agreeOn E (seqX u1 (c2 j) (c3 k)) (seqX u1 (c2' j') (c3' k')) then 1 else 0)) =
                          ∑ E : Finset (Fin n), erasurePattern n E *
                            ∑ ω2' : Ω2 n, ∑ ω3' : Ω3 n,
                              (if matchRel n ω2' ω3' ∧ isGoodErasure n δ u1 (c2 j) (c3 k) E ∧
                                  agreeOn E (seqX u1 (c2 j) (c3 k)) (seqX u1 ω2' ω3') then (1 : ℝ) else 0) *
                              (if c2' j' = ω2' ∧ c3' k' = ω3' then selProb (matchRel n) c2' c3' j' k' else 0) := by
                        intro j' k'
                        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun E _ => ?_
                        rw [Finset.sum_eq_single (c2' j')]
                        · rw [Finset.sum_eq_single (c3' k')]
                          · by_cases hm' : matchRel n (c2' j') (c3' k') <;>
                            simp [selProb_apply, hm', mul_comm]
                          · intro _ _ hne; simp [hne.symm]
                          · intro h; exact absurd (Finset.mem_univ _) h
                        · intro _ _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne.symm]
                        · intro h; exact absurd (Finset.mem_univ _) h
                      simp_rw [hpt']
                      rw [finset_sum_swap_2_1]
                      refine Finset.sum_congr rfl fun E _ => ?_
                      simp_rw [← Finset.mul_sum]; congr 1
                      rw [finset_sum_swap_2_1]
                      refine Finset.sum_congr rfl fun ω2' _ => ?_
                      rw [finset_sum_swap_2_1]
                      refine Finset.sum_congr rfl fun ω3' _ => ?_
                      simp_rw [← Finset.mul_sum]
                    simp_rw [hdecomp]
                    rw [finAvg_prod_curry, Finset.expect_sum_comm]
                    calc _ ≤ ∑ E : Finset (Fin n), erasurePattern n E * B2 := by
                          refine Finset.sum_le_sum fun E _ => ?_
                          rw [finAvg_mul_const]
                          refine mul_le_mul_of_nonneg_left ?_ ((erasurePattern n).probability_nonnegative E)
                          rw [Finset.expect_sum_comm]
                          calc _ ≤ ∑ ω2' : Ω2 n, ∑ ω3' : Ω3 n,
                                  (if matchRel n ω2' ω3' ∧ isGoodErasure n δ u1 (c2 j) (c3 k) E ∧
                                      agreeOn E (seqX u1 (c2 j) (c3 k)) (seqX u1 ω2' ω3') then (1 : ℝ) else 0) *
                                  (24 / ((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ))) := by
                                refine Finset.sum_le_sum fun ω2' _ => ?_
                                rw [Finset.expect_sum_comm]; refine Finset.sum_le_sum fun ω3' _ => ?_
                                rw [finAvg_mul_const]
                                by_cases hcond : matchRel n ω2' ω3' ∧ isGoodErasure n δ u1 (c2 j) (c3 k) E ∧
                                    agreeOn E (seqX u1 (c2 j) (c3 k)) (seqX u1 ω2' ω3')
                                · simp only [if_pos hcond, one_mul]
                                  exact le_trans (tieBreak_single_le (matchRel n) (by omega) ω2' ω3' hcond.1) hdom1
                                · simp [hcond]
                            _ = 24 * ((∑ p : Ω2 n × Ω3 n,
                                  if matchRel n p.1 p.2 ∧ isGoodErasure n δ u1 (c2 j) (c3 k) E ∧
                                      agreeOn E (seqX u1 (c2 j) (c3 k)) (seqX u1 p.1 p.2) then (1 : ℝ) else 0) /
                                  ((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ))) := by
                                simp_rw [← Finset.sum_mul, Fintype.sum_prod_type]; ring
                            _ ≤ B2 := by
                                by_cases hg : isGoodErasure n δ u1 (c2 j) (c3 k) E
                                · have hrew_g : (∑ p : Ω2 n × Ω3 n,
                                      if matchRel n p.1 p.2 ∧ isGoodErasure n δ u1 (c2 j) (c3 k) E ∧
                                          agreeOn E (seqX u1 (c2 j) (c3 k)) (seqX u1 p.1 p.2) then (1 : ℝ) else 0) =
                                      ∑ p : Ω2 n × Ω3 n,
                                        if matchRel n p.1 p.2 ∧ agreeOn E (seqX u1 (c2 j) (c3 k)) (seqX u1 p.1 p.2) then 1 else 0 :=
                                    Finset.sum_congr rfl fun p _ => by simp [hg]
                                  rw [hrew_g]
                                  have hev := event2_good_erasure_bound hn u1 (c2 j) (c3 k) hm_jk E hg
                                  have hmul := mul_le_mul_of_nonneg_left hev (by norm_num : (0 : ℝ) ≤ 24)
                                  dsimp only [B2]; linarith
                                · simp only [hg, false_and, and_false, ↓reduceIte, Finset.sum_const_zero, zero_div, mul_zero]
                                  exact hB2_nn
                      _ = B2 := by rw [← Finset.sum_mul, (erasurePattern n).sum_probability_eq_one, one_mul]
                  have hpull_jk : finAvg (fun c2' : Fin N → Ω2 n => finAvg (fun c3' : Fin N → Ω3 n =>
                      ∑ j : Fin N, ∑ k : Fin N, selProb (matchRel n) c2 c3 j k *
                        (∑ j' : Fin N, ∑ k' : Fin N, selProb (matchRel n) c2' c3' j' k' *
                          ∑ E : Finset (Fin n), erasurePattern n E *
                            (if isGoodErasure n δ u1 (c2 j) (c3 k) E ∧
                                agreeOn E (seqX u1 (c2 j) (c3 k)) (seqX u1 (c2' j') (c3' k')) then 1 else 0)))) =
                      ∑ j : Fin N, ∑ k : Fin N, selProb (matchRel n) c2 c3 j k *
                        finAvg (fun c2' : Fin N → Ω2 n => finAvg (fun c3' : Fin N → Ω3 n =>
                          ∑ j' : Fin N, ∑ k' : Fin N, selProb (matchRel n) c2' c3' j' k' *
                            ∑ E : Finset (Fin n), erasurePattern n E *
                              (if isGoodErasure n δ u1 (c2 j) (c3 k) E ∧
                                  agreeOn E (seqX u1 (c2 j) (c3 k)) (seqX u1 (c2' j') (c3' k')) then 1 else 0))) := by
                    simp_rw [finAvg_sum_sum_mul]
                  rw [hpull_jk]
                  calc _ ≤ ∑ j : Fin N, ∑ k : Fin N, selProb (matchRel n) c2 c3 j k * B2 := by
                        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
                        by_cases hm_jk : matchRel n (c2 j) (c3 k)
                        · exact mul_le_mul_of_nonneg_left (hinner j k hm_jk) (selProb_nonneg ..)
                        · simp [selProb_apply, hm_jk]
                    _ = (∑ j : Fin N, ∑ k : Fin N, selProb (matchRel n) c2 c3 j k) * B2 := by
                        simp_rw [← Finset.sum_mul]
                    _ ≤ 1 * B2 := mul_le_mul_of_nonneg_right (hsel_sum_le1 c2 c3) hB2_nn
                    _ = B2 := one_mul _
                · simp only [hs3', ↓reduceIte, Fintype.expect_const]; exact hB2_nn
            _ = (MS3 : ℝ) * B2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        · simp only [hs2', ↓reduceIte, Fintype.expect_const]; positivity
    _ = (MS2 : ℝ) * (MS3 : ℝ) * 24 * ((n + 1 : ℝ) ^ 6) *
          (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HXgU1_n n - δ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp only [B2]; ring

private lemma avg_Ev3a_le {n M0 MS2 MS3 N : ℕ} (hn : 80 ≤ n)
    (hN : 12000001 ≤ N) (hNp : ((N - 1 : ℕ) : ℝ) * pMatch n ≤ 1) (δ : ℝ)
    (m0 : Fin M0) (s2 : Fin MS2) (s3 : Fin MS3) :
    finAvg (fun C : Codebook n M0 MS2 MS3 N N => ∑ τ, tableLaw C τ * tEv3aDef δ m0 s2 s3 C τ) ≤
      (MS3 : ℝ) * 528 * ((n + 1 : ℝ) ^ 6) *
        (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HXgU1_n n - δ))) := by
  classical
  have hn20 : 20 ≤ n := by omega
  have := nonempty_Ω1 hn20; have := nonempty_Ω2 hn20; have := nonempty_Ω3 hn20
  obtain ⟨hdom1, hdom3a, hdom3b, hdom4a, hdom4b⟩ := domination_constants hn hN hNp
  let idx0 : Idx M0 MS2 MS3 := (m0, s2, s3)
  let goodAg := goodAgDef (n := n) (N := N) δ m0 s2 s3
  let tEv3a := tEv3aDef (n := n) (N := N) δ m0 s2 s3
  have hsel_sum_le1 : ∀ (c2 : Fin N → Ω2 n) (c3 : Fin N → Ω3 n),
      ∑ j : Fin N, ∑ k : Fin N, selProb (matchRel n) c2 c3 j k ≤ 1 := selProb_sum_le_one (matchRel n)
  change finAvg (fun C => ∑ τ, tableLaw C τ * tEv3a C τ) ≤ _
  set B3a : ℝ := 528 * ((n + 1 : ℝ) ^ 6) * (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HXgU1_n n - δ)))
  have hB3a_nn : 0 ≤ B3a := by positivity
  have hrew : ∀ C : Codebook n M0 MS2 MS3 N N,
      ∑ τ, tableLaw C τ * tEv3a C τ =
        ∑ s3' : Fin MS3, if s3' ≠ s3 then
          ∑ ω2 : Ω2 n, ∑ ω2' : Ω2 n, ∑ ω3 : Ω3 n, ∑ ω3' : Ω3 n,
            (if matchRel n ω2 ω3 ∧ matchRel n ω2' ω3' then
              (∑ E : Finset (Fin n), erasurePattern n E *
                (if isGoodErasure n δ (C.1 m0) ω2 ω3 E ∧
                    agreeOn E (seqX (C.1 m0) ω2 ω3) (seqX (C.1 m0) ω2' ω3') then 1 else 0)) *
              (∑ j1 : Fin N, ∑ j2 : Fin N,
                if j1 ≠ j2 ∧ C.2.1 (m0, s2) j1 = ω2 ∧ C.2.1 (m0, s2) j2 = ω2' then
                  (∑ k1 : Fin N, if C.2.2 (m0, s3) k1 = ω3 then selProb (matchRel n) (C.2.1 (m0, s2)) (C.2.2 (m0, s3)) j1 k1 else 0) *
                  (∑ k2 : Fin N, if C.2.2 (m0, s3') k2 = ω3' then selProb (matchRel n) (C.2.1 (m0, s2)) (C.2.2 (m0, s3')) j2 k2 else 0)
                else 0)
            else 0) else 0 := by
    intro C
    have hsplit : ∀ τ, tableLaw C τ * tEv3a C τ =
        ∑ s3' : Fin MS3, if s3' ≠ s3 then
          tableLaw C τ * (match τ idx0, τ (m0, s2, s3') with
            | some p, some p' => if p.1 ≠ p'.1 then goodAg C p (m0, s2, s3') p' else 0
            | _, _ => 0) else 0 := by
      intro τ; dsimp only [tEv3a, tEv3aDef, idx0]; cases τ (m0, s2, s3) with
      | none => simp
      | some p =>
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s3' _ => ?_
        split_ifs
        · cases τ (m0, s2, s3') <;> simp [goodAg]
        · simp
    simp_rw [hsplit]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s3' _ => ?_
    by_cases hs3' : s3' ≠ s3
    · simp only [if_pos hs3']
      have hidx_ne : idx0 ≠ (m0, s2, s3') := fun he => hs3' (Prod.mk.inj (Prod.mk.inj he).2).2.symm
      rw [sum_tableLaw_pair C hidx_ne (fun o1 o2 => match o1, o2 with | some p, some p' => if p.1 ≠ p'.1 then goodAg C p (m0, s2, s3') p' else 0 | _, _ => 0)]
      rw [Fintype.sum_option]; simp only [Fintype.sum_option, mul_zero, zero_add, Finset.sum_const_zero]
      rw [Fintype.sum_prod_type]
      -- Re-index `(j1, k1, j2, k2)` by `(ω2, ω2', ω3, ω3')`
      have hpt_idx : ∀ j1 k1 j2 k2 : Fin N,
          binChoice C idx0 (some (j1, k1)) * binChoice C (m0, s2, s3') (some (j2, k2)) *
            (if j1 ≠ j2 then goodAg C (j1, k1) (m0, s2, s3') (j2, k2) else 0) =
          ∑ ω2 : Ω2 n, ∑ ω2' : Ω2 n, ∑ ω3 : Ω3 n, ∑ ω3' : Ω3 n,
            if matchRel n ω2 ω3 ∧ matchRel n ω2' ω3' then
              (∑ E : Finset (Fin n), erasurePattern n E *
                (if isGoodErasure n δ (C.1 m0) ω2 ω3 E ∧
                    agreeOn E (seqX (C.1 m0) ω2 ω3) (seqX (C.1 m0) ω2' ω3') then 1 else 0)) *
              (if j1 ≠ j2 ∧ C.2.1 (m0, s2) j1 = ω2 ∧ C.2.1 (m0, s2) j2 = ω2' then
                (if C.2.2 (m0, s3) k1 = ω3 then selProb (matchRel n) (C.2.1 (m0, s2)) (C.2.2 (m0, s3)) j1 k1 else 0) *
                (if C.2.2 (m0, s3') k2 = ω3' then selProb (matchRel n) (C.2.1 (m0, s2)) (C.2.2 (m0, s3')) j2 k2 else 0)
              else 0)
            else 0 := by
        intro j1 k1 j2 k2
        rw [Finset.sum_eq_single (C.2.1 (m0, s2) j1)]
        · rw [Finset.sum_eq_single (C.2.1 (m0, s2) j2)]
          · rw [Finset.sum_eq_single (C.2.2 (m0, s3) k1)]
            · rw [Finset.sum_eq_single (C.2.2 (m0, s3') k2)]
              · by_cases h1 : matchRel n (C.2.1 (m0, s2) j1) (C.2.2 (m0, s3) k1)
                · by_cases h2 : matchRel n (C.2.1 (m0, s2) j2) (C.2.2 (m0, s3') k2)
                  · by_cases hj : j1 ≠ j2
                    · simp [binChoice_some, idx0, goodAg, goodAgDef, h1, h2, hj]; ring
                    · simp [hj]
                  · simp [binChoice_some, selProb_apply, idx0, h2]
                · simp [binChoice_some, selProb_apply, idx0, h1]
              · intro _ _ hne; simp [hne.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro _ _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro _ _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
              simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro _ _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hstep1 : ∀ j1 k1,
          (∑ p2 : Fin N × Fin N, binChoice C idx0 (some (j1, k1)) * binChoice C (m0, s2, s3') (some p2) *
            (if j1 ≠ p2.1 then goodAg C (j1, k1) (m0, s2, s3') p2 else 0)) =
          ∑ j2 : Fin N, ∑ k2 : Fin N,
            binChoice C idx0 (some (j1, k1)) * binChoice C (m0, s2, s3') (some (j2, k2)) *
              (if j1 ≠ j2 then goodAg C (j1, k1) (m0, s2, s3') (j2, k2) else 0) :=
        fun _ _ => Fintype.sum_prod_type _
      simp_rw [hstep1, hpt_idx]
      -- Swap `(j1, k1, j2, k2)` inside `(ω2, ω2', ω3, ω3')`
      rw [finset_sum_swap_4_4]
      refine Finset.sum_congr rfl fun ω2 _ => Finset.sum_congr rfl fun ω2' _ =>
        Finset.sum_congr rfl fun ω3 _ => Finset.sum_congr rfl fun ω3' _ => ?_
      by_cases hm : matchRel n ω2 ω3 ∧ matchRel n ω2' ω3'
      · simp only [if_pos hm]
        simp_rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j2 _ => ?_
        by_cases hc : j1 ≠ j2 ∧ C.2.1 (m0, s2) j1 = ω2 ∧ C.2.1 (m0, s2) j2 = ω2'
        · simp only [if_pos hc, ← Finset.mul_sum, ← Finset.sum_mul]
        · simp [hc]
      · simp [hm]
    · simp [hs3']
  simp_rw [hrew]; rw [Finset.expect_sum_comm]
  calc _ ≤ ∑ _s3' : Fin MS3, B3a := by
        refine Finset.sum_le_sum fun s3' _ => ?_
        by_cases hs3' : s3' ≠ s3
        · simp only [if_pos hs3']
          have h3ne : (m0, s3) ≠ (m0, s3') := fun he => hs3' (Prod.mk.inj he).2.symm
          rw [finAvg_codebook_pair112 m0 (m0, s2) h3ne
            (fun u1 c2 c3 c3' =>
              ∑ ω2 : Ω2 n, ∑ ω2' : Ω2 n, ∑ ω3 : Ω3 n, ∑ ω3' : Ω3 n,
                if matchRel n ω2 ω3 ∧ matchRel n ω2' ω3' then
                  (∑ E : Finset (Fin n), erasurePattern n E *
                    (if isGoodErasure n δ u1 ω2 ω3 E ∧
                        agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2' ω3') then 1 else 0)) *
                  (∑ j1 : Fin N, ∑ j2 : Fin N,
                    if j1 ≠ j2 ∧ c2 j1 = ω2 ∧ c2 j2 = ω2' then
                      (∑ k1 : Fin N, if c3 k1 = ω3 then selProb (matchRel n) c2 c3 j1 k1 else 0) *
                      (∑ k2 : Fin N, if c3' k2 = ω3' then selProb (matchRel n) c2 c3' j2 k2 else 0)
                    else 0)
                else 0)]
          refine le_trans (finAvg_mono fun u1 => ?_) (by rw [Fintype.expect_const])
          rw [finAvg_prod_curry]
          simp_rw [Finset.expect_sum_comm]
          calc _ ≤ ∑ ω2 : Ω2 n, ∑ ω2' : Ω2 n, ∑ ω3 : Ω3 n, ∑ ω3' : Ω3 n,
                  if matchRel n ω2 ω3 ∧ matchRel n ω2' ω3' then
                    (∑ E : Finset (Fin n), erasurePattern n E *
                      (if isGoodErasure n δ u1 ω2 ω3 E ∧
                          agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2' ω3') then 1 else 0)) *
                    (528 / (((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ)) ^ 2))
                  else 0 := by
                refine Finset.sum_le_sum fun ω2 _ => Finset.sum_le_sum fun ω2' _ =>
                  Finset.sum_le_sum fun ω3 _ => Finset.sum_le_sum fun ω3' _ => ?_
                by_cases hm : matchRel n ω2 ω3 ∧ matchRel n ω2' ω3'
                · simp only [if_pos hm, finAvg_mul_const]
                  refine mul_le_mul_of_nonneg_left
                    (le_trans (tieBreak_distinct_le (matchRel n) ω2 ω2' ω3 ω3' hm.1 hm.2) hdom3a)
                    (Finset.sum_nonneg fun E _ => mul_nonneg ((erasurePattern n).probability_nonnegative E) (by split_ifs <;> norm_num))
                · simp [hm]
            _ = ∑ ω2 : Ω2 n, ∑ ω3 : Ω3 n, if matchRel n ω2 ω3 then
                  (1 / ((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ))) *
                    ∑ E : Finset (Fin n), erasurePattern n E *
                      (528 * ((∑ p : Ω2 n × Ω3 n,
                          if matchRel n p.1 p.2 ∧ isGoodErasure n δ u1 ω2 ω3 E ∧
                              agreeOn E (seqX u1 ω2 ω3) (seqX u1 p.1 p.2) then (1 : ℝ) else 0) /
                        ((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ)))) else 0 := by
                refine Finset.sum_congr rfl fun ω2 _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun ω3 _ => ?_
                by_cases hm1 : matchRel n ω2 ω3
                · simp only [hm1, true_and, ↓reduceIte]
                  have hpull : (∑ ω2' : Ω2 n, ∑ ω3' : Ω3 n,
                        if matchRel n ω2' ω3' then
                          (∑ E : Finset (Fin n), erasurePattern n E *
                            (if isGoodErasure n δ u1 ω2 ω3 E ∧
                                agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2' ω3') then 1 else 0)) *
                          (528 / (((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ)) ^ 2)) else 0) =
                      ∑ E : Finset (Fin n), erasurePattern n E *
                        ((∑ ω2' : Ω2 n, ∑ ω3' : Ω3 n,
                          if matchRel n ω2' ω3' ∧ isGoodErasure n δ u1 ω2 ω3 E ∧
                              agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2' ω3') then (1 : ℝ) else 0) *
                          (528 / (((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ)) ^ 2))) := by
                    have hinner : ∀ ω2' ω3',
                        (if matchRel n ω2' ω3' then
                          (∑ E : Finset (Fin n), erasurePattern n E *
                            (if isGoodErasure n δ u1 ω2 ω3 E ∧
                                agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2' ω3') then 1 else 0)) *
                          (528 / (((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ)) ^ 2)) else 0) =
                        ∑ E : Finset (Fin n), erasurePattern n E *
                          ((if matchRel n ω2' ω3' ∧ isGoodErasure n δ u1 ω2 ω3 E ∧
                              agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2' ω3') then (1 : ℝ) else 0) *
                            (528 / (((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ)) ^ 2))) := fun ω2' ω3' => by
                      by_cases hm2 : matchRel n ω2' ω3'
                      · simp only [hm2, true_and, ↓reduceIte, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
                      · simp [hm2]
                    simp_rw [hinner]
                    rw [finset_sum_swap_2_1]
                    refine Finset.sum_congr rfl fun E _ => ?_
                    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
                  rw [hpull, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun E _ => ?_
                  conv_rhs => rw [Fintype.sum_prod_type]
                  ring
                · simp [hm1]
            _ ≤ ∑ ω2 : Ω2 n, ∑ ω3 : Ω3 n, if matchRel n ω2 ω3 then
                  (1 / ((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ))) * B3a else 0 := by
                refine Finset.sum_le_sum fun ω2 _ => Finset.sum_le_sum fun ω3 _ => ?_
                by_cases hm1 : matchRel n ω2 ω3
                · simp only [hm1, ↓reduceIte]
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  calc _ ≤ ∑ E : Finset (Fin n), erasurePattern n E * B3a := by
                        refine Finset.sum_le_sum fun E _ => mul_le_mul_of_nonneg_left ?_ ((erasurePattern n).probability_nonnegative E)
                        by_cases hg : isGoodErasure n δ u1 ω2 ω3 E
                        · have hrew_g : (∑ p : Ω2 n × Ω3 n,
                              if matchRel n p.1 p.2 ∧ isGoodErasure n δ u1 ω2 ω3 E ∧
                                  agreeOn E (seqX u1 ω2 ω3) (seqX u1 p.1 p.2) then (1 : ℝ) else 0) =
                              ∑ p : Ω2 n × Ω3 n, if matchRel n p.1 p.2 ∧ agreeOn E (seqX u1 ω2 ω3) (seqX u1 p.1 p.2) then 1 else 0 :=
                            Finset.sum_congr rfl fun p _ => by simp [hg]
                          rw [hrew_g]
                          have hev := event2_good_erasure_bound hn u1 ω2 ω3 hm1 E hg
                          have hmul := mul_le_mul_of_nonneg_left hev (by norm_num : (0 : ℝ) ≤ 528)
                          dsimp only [B3a]; linarith
                        · simp only [hg, false_and, and_false, ↓reduceIte, Finset.sum_const_zero, zero_div, mul_zero]
                          exact hB3a_nn
                    _ = B3a := by rw [← Finset.sum_mul, (erasurePattern n).sum_probability_eq_one, one_mul]
                · simp [hm1]
            _ = B3a := by
                have hcnt : ∀ ω2 : Ω2 n, (∑ ω3 : Ω3 n, if matchRel n ω2 ω3 then
                      (1 / ((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ))) * B3a else 0) =
                    (d3 n : ℝ) * ((1 / ((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ))) * B3a) := fun ω2 => by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, matchRel_deg_right n ω2]
                simp_rw [hcnt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                have hc2_ne : (Fintype.card (Ω2 n) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
                have hd3_ne : (d3 n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (d3_pos hn20)).ne'
                field_simp [hc2_ne, hd3_ne]
        · simp only [hs3', ↓reduceIte, Fintype.expect_const]; exact hB3a_nn
    _ = (MS3 : ℝ) * 528 * ((n + 1 : ℝ) ^ 6) *
          (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HXgU1_n n - δ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp only [B3a]; ring

private lemma avg_Ev3b_le {n M0 MS2 MS3 N : ℕ} (hn : 80 ≤ n)
    (hN : 12000001 ≤ N) (hNp : ((N - 1 : ℕ) : ℝ) * pMatch n ≤ 1) (δ : ℝ)
    (m0 : Fin M0) (s2 : Fin MS2) (s3 : Fin MS3) :
    finAvg (fun C : Codebook n M0 MS2 MS3 N N => ∑ τ, tableLaw C τ * tEv3bDef δ m0 s2 s3 C τ) ≤
      ((MS3 : ℝ) / (N : ℝ)) * 528 * ((n + 1 : ℝ) ^ 4) *
        (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HU3gU12_n n - δ))) := by
  classical
  have hn20 : 20 ≤ n := by omega
  have := nonempty_Ω1 hn20; have := nonempty_Ω2 hn20; have := nonempty_Ω3 hn20
  obtain ⟨hdom1, hdom3a, hdom3b, hdom4a, hdom4b⟩ := domination_constants hn hN hNp
  let idx0 : Idx M0 MS2 MS3 := (m0, s2, s3)
  let goodAg := goodAgDef (n := n) (N := N) δ m0 s2 s3
  let tEv3b := tEv3bDef (n := n) (N := N) δ m0 s2 s3
  have hsel_sum_le1 : ∀ (c2 : Fin N → Ω2 n) (c3 : Fin N → Ω3 n),
      ∑ j : Fin N, ∑ k : Fin N, selProb (matchRel n) c2 c3 j k ≤ 1 := selProb_sum_le_one (matchRel n)
  change finAvg (fun C => ∑ τ, tableLaw C τ * tEv3b C τ) ≤ _
  set B3b : ℝ := (528 / (N : ℝ)) * ((n + 1 : ℝ) ^ 4) * (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HU3gU12_n n - δ)))
  have hB3b_nn : 0 ≤ B3b := by positivity
  have hrew : ∀ C : Codebook n M0 MS2 MS3 N N,
      ∑ τ, tableLaw C τ * tEv3b C τ =
        ∑ s3' : Fin MS3, if s3' ≠ s3 then
          ∑ ω2 : Ω2 n, ∑ ω3 : Ω3 n, ∑ ω3' : Ω3 n,
            (if matchRel n ω2 ω3 ∧ matchRel n ω2 ω3' then
              (∑ E : Finset (Fin n), erasurePattern n E *
                (if isGoodErasure n δ (C.1 m0) ω2 ω3 E ∧
                    agreeOn E (seqX (C.1 m0) ω2 ω3) (seqX (C.1 m0) ω2 ω3') then 1 else 0)) *
              (∑ j : Fin N,
                if C.2.1 (m0, s2) j = ω2 then
                  (∑ k1 : Fin N, if C.2.2 (m0, s3) k1 = ω3 then selProb (matchRel n) (C.2.1 (m0, s2)) (C.2.2 (m0, s3)) j k1 else 0) *
                  (∑ k2 : Fin N, if C.2.2 (m0, s3') k2 = ω3' then selProb (matchRel n) (C.2.1 (m0, s2)) (C.2.2 (m0, s3')) j k2 else 0)
                else 0)
            else 0) else 0 := by
    intro C
    have hsplit : ∀ τ, tableLaw C τ * tEv3b C τ =
        ∑ s3' : Fin MS3, if s3' ≠ s3 then
          tableLaw C τ * (match τ idx0, τ (m0, s2, s3') with
            | some p, some p' => if p.1 = p'.1 then goodAg C p (m0, s2, s3') p' else 0
            | _, _ => 0) else 0 := by
      intro τ; dsimp only [tEv3b, tEv3bDef, idx0]; cases τ (m0, s2, s3) with
      | none => simp
      | some p =>
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s3' _ => ?_
        split_ifs
        · cases τ (m0, s2, s3') <;> simp [goodAg]
        · simp
    simp_rw [hsplit]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s3' _ => ?_
    by_cases hs3' : s3' ≠ s3
    · simp only [if_pos hs3']
      have hidx_ne : idx0 ≠ (m0, s2, s3') := fun he => hs3' (Prod.mk.inj (Prod.mk.inj he).2).2.symm
      rw [sum_tableLaw_pair C hidx_ne (fun o1 o2 => match o1, o2 with | some p, some p' => if p.1 = p'.1 then goodAg C p (m0, s2, s3') p' else 0 | _, _ => 0)]
      rw [Fintype.sum_option]; simp only [Fintype.sum_option, mul_zero, zero_add, Finset.sum_const_zero]
      rw [Fintype.sum_prod_type]
      have hcol : ∀ j1 k1,
          (∑ p2 : Fin N × Fin N, binChoice C idx0 (some (j1, k1)) * binChoice C (m0, s2, s3') (some p2) *
            (if j1 = p2.1 then goodAg C (j1, k1) (m0, s2, s3') p2 else 0)) =
          ∑ k2 : Fin N, binChoice C idx0 (some (j1, k1)) * binChoice C (m0, s2, s3') (some (j1, k2)) *
            goodAg C (j1, k1) (m0, s2, s3') (j1, k2) := by
        intro j1 k1; rw [Fintype.sum_prod_type, Finset.sum_eq_single j1]
        · simp
        · intro j2 _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hcol]
      have hpt_idx : ∀ j k1 k2 : Fin N,
          binChoice C idx0 (some (j, k1)) * binChoice C (m0, s2, s3') (some (j, k2)) *
            goodAg C (j, k1) (m0, s2, s3') (j, k2) =
          ∑ ω2 : Ω2 n, ∑ ω3 : Ω3 n, ∑ ω3' : Ω3 n,
            if matchRel n ω2 ω3 ∧ matchRel n ω2 ω3' then
              (∑ E : Finset (Fin n), erasurePattern n E *
                (if isGoodErasure n δ (C.1 m0) ω2 ω3 E ∧
                    agreeOn E (seqX (C.1 m0) ω2 ω3) (seqX (C.1 m0) ω2 ω3') then 1 else 0)) *
              (if C.2.1 (m0, s2) j = ω2 then
                (if C.2.2 (m0, s3) k1 = ω3 then selProb (matchRel n) (C.2.1 (m0, s2)) (C.2.2 (m0, s3)) j k1 else 0) *
                (if C.2.2 (m0, s3') k2 = ω3' then selProb (matchRel n) (C.2.1 (m0, s2)) (C.2.2 (m0, s3')) j k2 else 0)
              else 0)
            else 0 := by
        intro j k1 k2
        rw [Finset.sum_eq_single (C.2.1 (m0, s2) j)]
        · rw [Finset.sum_eq_single (C.2.2 (m0, s3) k1)]
          · rw [Finset.sum_eq_single (C.2.2 (m0, s3') k2)]
            · by_cases h1 : matchRel n (C.2.1 (m0, s2) j) (C.2.2 (m0, s3) k1)
              · by_cases h2 : matchRel n (C.2.1 (m0, s2) j) (C.2.2 (m0, s3') k2)
                · simp [binChoice_some, idx0, goodAg, goodAgDef, h1, h2]; ring
                · simp [binChoice_some, selProb_apply, idx0, h2]
              · simp [binChoice_some, selProb_apply, idx0, h1]
            · intro _ _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro _ _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro _ _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hpt_idx]
      rw [finset_sum_swap_3_3]
      refine Finset.sum_congr rfl fun ω2 _ => Finset.sum_congr rfl fun ω3 _ =>
        Finset.sum_congr rfl fun ω3' _ => ?_
      by_cases hm : matchRel n ω2 ω3 ∧ matchRel n ω2 ω3'
      · simp only [if_pos hm]
        simp_rw [← Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hc : C.2.1 (m0, s2) j = ω2
        · simp only [hc, ↓reduceIte, ← Finset.mul_sum, ← Finset.sum_mul]
        · simp [hc]
      · simp [hm]
    · simp [hs3']
  simp_rw [hrew]; rw [Finset.expect_sum_comm]
  calc _ ≤ ∑ _s3' : Fin MS3, B3b := by
        refine Finset.sum_le_sum fun s3' _ => ?_
        by_cases hs3' : s3' ≠ s3
        · simp only [if_pos hs3']
          have h3ne : (m0, s3) ≠ (m0, s3') := fun he => hs3' (Prod.mk.inj he).2.symm
          rw [finAvg_codebook_pair112 m0 (m0, s2) h3ne
            (fun u1 c2 c3 c3' =>
              ∑ ω2 : Ω2 n, ∑ ω3 : Ω3 n, ∑ ω3' : Ω3 n,
                if matchRel n ω2 ω3 ∧ matchRel n ω2 ω3' then
                  (∑ E : Finset (Fin n), erasurePattern n E *
                    (if isGoodErasure n δ u1 ω2 ω3 E ∧
                        agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2 ω3') then 1 else 0)) *
                  (∑ j : Fin N,
                    if c2 j = ω2 then
                      (∑ k1 : Fin N, if c3 k1 = ω3 then selProb (matchRel n) c2 c3 j k1 else 0) *
                      (∑ k2 : Fin N, if c3' k2 = ω3' then selProb (matchRel n) c2 c3' j k2 else 0)
                    else 0)
                else 0)]
          refine le_trans (finAvg_mono fun u1 => ?_) (by rw [Fintype.expect_const])
          rw [finAvg_prod_curry]
          simp_rw [Finset.expect_sum_comm]
          calc _ ≤ ∑ ω2 : Ω2 n, ∑ ω3 : Ω3 n, ∑ ω3' : Ω3 n,
                  if matchRel n ω2 ω3 ∧ matchRel n ω2 ω3' then
                    (∑ E : Finset (Fin n), erasurePattern n E *
                      (if isGoodErasure n δ u1 ω2 ω3 E ∧
                          agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2 ω3') then 1 else 0)) *
                    ((528 / (N : ℝ)) / ((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ) ^ 2))
                  else 0 := by
                refine Finset.sum_le_sum fun ω2 _ => Finset.sum_le_sum fun ω3 _ =>
                  Finset.sum_le_sum fun ω3' _ => ?_
                by_cases hm : matchRel n ω2 ω3 ∧ matchRel n ω2 ω3'
                · simp only [if_pos hm, finAvg_mul_const]
                  refine mul_le_mul_of_nonneg_left
                    (le_trans (tieBreak_collide_le (matchRel n) (by omega) ω2 ω3 ω3' hm.1 hm.2) hdom3b)
                    (Finset.sum_nonneg fun E _ => mul_nonneg ((erasurePattern n).probability_nonnegative E) (by split_ifs <;> norm_num))
                · simp [hm]
            _ = ∑ ω2 : Ω2 n, ∑ ω3 : Ω3 n, if matchRel n ω2 ω3 then
                  (1 / ((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ))) *
                    ∑ E : Finset (Fin n), erasurePattern n E *
                      ((528 / (N : ℝ)) * ((∑ ω3' : Ω3 n,
                          if matchRel n ω2 ω3' ∧ isGoodErasure n δ u1 ω2 ω3 E ∧
                              agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2 ω3') then (1 : ℝ) else 0) /
                        (d3 n : ℝ))) else 0 := by
                refine Finset.sum_congr rfl fun ω2 _ => Finset.sum_congr rfl fun ω3 _ => ?_
                by_cases hm1 : matchRel n ω2 ω3
                · simp only [hm1, true_and, ↓reduceIte]
                  have hpull : (∑ ω3' : Ω3 n,
                        if matchRel n ω2 ω3' then
                          (∑ E : Finset (Fin n), erasurePattern n E *
                            (if isGoodErasure n δ u1 ω2 ω3 E ∧
                                agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2 ω3') then 1 else 0)) *
                          ((528 / (N : ℝ)) / ((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ) ^ 2)) else 0) =
                      ∑ E : Finset (Fin n), erasurePattern n E *
                        ((∑ ω3' : Ω3 n,
                          if matchRel n ω2 ω3' ∧ isGoodErasure n δ u1 ω2 ω3 E ∧
                              agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2 ω3') then (1 : ℝ) else 0) *
                          ((528 / (N : ℝ)) / ((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ) ^ 2))) := by
                    have hinner : ∀ ω3',
                        (if matchRel n ω2 ω3' then
                          (∑ E : Finset (Fin n), erasurePattern n E *
                            (if isGoodErasure n δ u1 ω2 ω3 E ∧
                                agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2 ω3') then 1 else 0)) *
                          ((528 / (N : ℝ)) / ((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ) ^ 2)) else 0) =
                        ∑ E : Finset (Fin n), erasurePattern n E *
                          ((if matchRel n ω2 ω3' ∧ isGoodErasure n δ u1 ω2 ω3 E ∧
                              agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2 ω3') then (1 : ℝ) else 0) *
                            ((528 / (N : ℝ)) / ((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ) ^ 2))) := fun ω3' => by
                      by_cases hm2 : matchRel n ω2 ω3'
                      · simp only [hm2, true_and, ↓reduceIte, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
                      · simp [hm2]
                    simp_rw [hinner]; rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun E _ => by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
                  rw [hpull, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun E _ => by ring
                · simp [hm1]
            _ ≤ ∑ ω2 : Ω2 n, ∑ ω3 : Ω3 n, if matchRel n ω2 ω3 then
                  (1 / ((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ))) * B3b else 0 := by
                refine Finset.sum_le_sum fun ω2 _ => Finset.sum_le_sum fun ω3 _ => ?_
                by_cases hm1 : matchRel n ω2 ω3
                · simp only [hm1, ↓reduceIte]
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  calc _ ≤ ∑ E : Finset (Fin n), erasurePattern n E * B3b := by
                        refine Finset.sum_le_sum fun E _ => mul_le_mul_of_nonneg_left ?_ ((erasurePattern n).probability_nonnegative E)
                        by_cases hg : isGoodErasure n δ u1 ω2 ω3 E
                        · have hrew_g : (∑ ω3' : Ω3 n,
                              if matchRel n ω2 ω3' ∧ isGoodErasure n δ u1 ω2 ω3 E ∧
                                  agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2 ω3') then (1 : ℝ) else 0) =
                              ∑ ω3' : Ω3 n, if matchRel n ω2 ω3' ∧ agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2 ω3') then 1 else 0 :=
                            Finset.sum_congr rfl fun _ _ => by simp [hg]
                          rw [hrew_g]
                          have hev := event3b_good_erasure_bound hn u1 ω2 ω3 hm1 E hg
                          have hmul := mul_le_mul_of_nonneg_left hev (by positivity : (0 : ℝ) ≤ 528 / (N : ℝ))
                          dsimp only [B3b]; linarith
                        · simp only [hg, false_and, and_false, ↓reduceIte, Finset.sum_const_zero, zero_div, mul_zero]
                          exact hB3b_nn
                    _ = B3b := by rw [← Finset.sum_mul, (erasurePattern n).sum_probability_eq_one, one_mul]
                · simp [hm1]
            _ = B3b := by
                have hcnt : ∀ ω2 : Ω2 n, (∑ ω3 : Ω3 n, if matchRel n ω2 ω3 then
                      (1 / ((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ))) * B3b else 0) =
                    (d3 n : ℝ) * ((1 / ((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ))) * B3b) := fun ω2 => by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, matchRel_deg_right n ω2]
                simp_rw [hcnt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                have hc2_ne : (Fintype.card (Ω2 n) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
                have hd3_ne : (d3 n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (d3_pos hn20)).ne'
                field_simp [hc2_ne, hd3_ne]
        · simp only [hs3', ↓reduceIte, Fintype.expect_const]; exact hB3b_nn
    _ = ((MS3 : ℝ) / (N : ℝ)) * 528 * ((n + 1 : ℝ) ^ 4) *
          (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HU3gU12_n n - δ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp only [B3b]; ring

private lemma avg_Ev4a_le {n M0 MS2 MS3 N : ℕ} (hn : 80 ≤ n)
    (hN : 12000001 ≤ N) (hNp : ((N - 1 : ℕ) : ℝ) * pMatch n ≤ 1) (δ : ℝ)
    (m0 : Fin M0) (s2 : Fin MS2) (s3 : Fin MS3) :
    finAvg (fun C : Codebook n M0 MS2 MS3 N N => ∑ τ, tableLaw C τ * tEv4aDef δ m0 s2 s3 C τ) ≤
      (MS2 : ℝ) * 528 * ((n + 1 : ℝ) ^ 6) *
        (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HXgU1_n n - δ))) := by
  classical
  have hn20 : 20 ≤ n := by omega
  have := nonempty_Ω1 hn20; have := nonempty_Ω2 hn20; have := nonempty_Ω3 hn20
  obtain ⟨hdom1, hdom3a, hdom3b, hdom4a, hdom4b⟩ := domination_constants hn hN hNp
  let idx0 : Idx M0 MS2 MS3 := (m0, s2, s3)
  let goodAg := goodAgDef (n := n) (N := N) δ m0 s2 s3
  let tEv4a := tEv4aDef (n := n) (N := N) δ m0 s2 s3
  have hsel_sum_le1 : ∀ (c2 : Fin N → Ω2 n) (c3 : Fin N → Ω3 n),
      ∑ j : Fin N, ∑ k : Fin N, selProb (matchRel n) c2 c3 j k ≤ 1 := selProb_sum_le_one (matchRel n)
  have hsel_flip : ∀ (c2 : Fin N → Ω2 n) (c3 : Fin N → Ω3 n) (j k : Fin N),
      selProb (matchRel n) c2 c3 j k = selProb (fun u3 u2 => matchRel n u2 u3) c3 c2 k j := selProb_flip_top
  change finAvg (fun C => ∑ τ, tableLaw C τ * tEv4a C τ) ≤ _
  set B4a : ℝ := 528 * ((n + 1 : ℝ) ^ 6) * (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HXgU1_n n - δ)))
  have hB4a_nn : 0 ≤ B4a := by positivity
  have hrew : ∀ C : Codebook n M0 MS2 MS3 N N,
      ∑ τ, tableLaw C τ * tEv4a C τ =
        ∑ s2' : Fin MS2, if s2' ≠ s2 then
          ∑ ω3 : Ω3 n, ∑ ω3' : Ω3 n, ∑ ω2 : Ω2 n, ∑ ω2' : Ω2 n,
            (if matchRel n ω2 ω3 ∧ matchRel n ω2' ω3' then
              (∑ E : Finset (Fin n), erasurePattern n E *
                (if isGoodErasure n δ (C.1 m0) ω2 ω3 E ∧
                    agreeOn E (seqX (C.1 m0) ω2 ω3) (seqX (C.1 m0) ω2' ω3') then 1 else 0)) *
              (∑ k1 : Fin N, ∑ k2 : Fin N,
                if k1 ≠ k2 ∧ C.2.2 (m0, s3) k1 = ω3 ∧ C.2.2 (m0, s3) k2 = ω3' then
                  (∑ j1 : Fin N, if C.2.1 (m0, s2) j1 = ω2 then
                    selProb (fun u3 u2 => matchRel n u2 u3) (C.2.2 (m0, s3)) (C.2.1 (m0, s2)) k1 j1 else 0) *
                  (∑ j2 : Fin N, if C.2.1 (m0, s2') j2 = ω2' then
                    selProb (fun u3 u2 => matchRel n u2 u3) (C.2.2 (m0, s3)) (C.2.1 (m0, s2')) k2 j2 else 0)
                else 0)
            else 0) else 0 := by
    intro C
    have hsplit : ∀ τ, tableLaw C τ * tEv4a C τ =
        ∑ s2' : Fin MS2, if s2' ≠ s2 then
          tableLaw C τ * (match τ idx0, τ (m0, s2', s3) with
            | some p, some p' => if p.2 ≠ p'.2 then goodAg C p (m0, s2', s3) p' else 0
            | _, _ => 0) else 0 := by
      intro τ; dsimp only [tEv4a, tEv4aDef, idx0]; cases τ (m0, s2, s3) with
      | none => simp
      | some p =>
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s2' _ => ?_
        split_ifs
        · cases τ (m0, s2', s3) <;> simp [goodAg]
        · simp
    simp_rw [hsplit]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s2' _ => ?_
    by_cases hs2' : s2' ≠ s2
    · simp only [if_pos hs2']
      have hidx_ne : idx0 ≠ (m0, s2', s3) := fun he => hs2' (Prod.mk.inj (Prod.mk.inj he).2).1.symm
      rw [sum_tableLaw_pair C hidx_ne (fun o1 o2 => match o1, o2 with | some p, some p' => if p.2 ≠ p'.2 then goodAg C p (m0, s2', s3) p' else 0 | _, _ => 0)]
      rw [Fintype.sum_option]; simp only [Fintype.sum_option, mul_zero, zero_add, Finset.sum_const_zero]
      rw [Fintype.sum_prod_type]
      have hpt_idx : ∀ j1 k1 j2 k2 : Fin N,
          binChoice C idx0 (some (j1, k1)) * binChoice C (m0, s2', s3) (some (j2, k2)) *
            (if k1 ≠ k2 then goodAg C (j1, k1) (m0, s2', s3) (j2, k2) else 0) =
          ∑ ω3 : Ω3 n, ∑ ω3' : Ω3 n, ∑ ω2 : Ω2 n, ∑ ω2' : Ω2 n,
            if matchRel n ω2 ω3 ∧ matchRel n ω2' ω3' then
              (∑ E : Finset (Fin n), erasurePattern n E *
                (if isGoodErasure n δ (C.1 m0) ω2 ω3 E ∧
                    agreeOn E (seqX (C.1 m0) ω2 ω3) (seqX (C.1 m0) ω2' ω3') then 1 else 0)) *
              (if k1 ≠ k2 ∧ C.2.2 (m0, s3) k1 = ω3 ∧ C.2.2 (m0, s3) k2 = ω3' then
                (if C.2.1 (m0, s2) j1 = ω2 then
                  selProb (fun u3 u2 => matchRel n u2 u3) (C.2.2 (m0, s3)) (C.2.1 (m0, s2)) k1 j1 else 0) *
                (if C.2.1 (m0, s2') j2 = ω2' then
                  selProb (fun u3 u2 => matchRel n u2 u3) (C.2.2 (m0, s3)) (C.2.1 (m0, s2')) k2 j2 else 0)
              else 0)
            else 0 := by
        intro j1 k1 j2 k2
        rw [Finset.sum_eq_single (C.2.2 (m0, s3) k1)]
        · rw [Finset.sum_eq_single (C.2.2 (m0, s3) k2)]
          · rw [Finset.sum_eq_single (C.2.1 (m0, s2) j1)]
            · rw [Finset.sum_eq_single (C.2.1 (m0, s2') j2)]
              · by_cases h1 : matchRel n (C.2.1 (m0, s2) j1) (C.2.2 (m0, s3) k1)
                · by_cases h2 : matchRel n (C.2.1 (m0, s2') j2) (C.2.2 (m0, s3) k2)
                  · by_cases hk : k1 ≠ k2
                    · simp [binChoice_some, idx0, goodAg, goodAgDef, h1, h2, hk, hsel_flip]; ring
                    · simp [hk]
                  · simp [binChoice_some, selProb_apply, idx0, h2]
                · simp [binChoice_some, selProb_apply, idx0, h1]
              · intro _ _ hne; simp [hne.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro _ _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro _ _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
              simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro _ _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hstep1 : ∀ j1 k1,
          (∑ p2 : Fin N × Fin N, binChoice C idx0 (some (j1, k1)) * binChoice C (m0, s2', s3) (some p2) *
            (if k1 ≠ p2.2 then goodAg C (j1, k1) (m0, s2', s3) p2 else 0)) =
          ∑ j2 : Fin N, ∑ k2 : Fin N,
            binChoice C idx0 (some (j1, k1)) * binChoice C (m0, s2', s3) (some (j2, k2)) *
              (if k1 ≠ k2 then goodAg C (j1, k1) (m0, s2', s3) (j2, k2) else 0) :=
        fun _ _ => Fintype.sum_prod_type _
      simp_rw [hstep1, hpt_idx]
      rw [finset_sum_swap_4_4]
      refine Finset.sum_congr rfl fun ω3 _ => Finset.sum_congr rfl fun ω3' _ =>
        Finset.sum_congr rfl fun ω2 _ => Finset.sum_congr rfl fun ω2' _ => ?_
      by_cases hm : matchRel n ω2 ω3 ∧ matchRel n ω2' ω3'
      · simp only [if_pos hm]
        simp_rw [← Finset.mul_sum]; congr 1
        -- Reorder `∑ j1, ∑ k1, ∑ j2, ∑ k2` to `∑ k1, ∑ k2, ∑ j1, ∑ j2`
        rw [Finset.sum_comm]
        have hc1 : ∀ k1 : Fin N,
            (∑ j1 : Fin N, ∑ j2 : Fin N, ∑ k2 : Fin N,
              if k1 ≠ k2 ∧ C.2.2 (m0, s3) k1 = ω3 ∧ C.2.2 (m0, s3) k2 = ω3' then
                (if C.2.1 (m0, s2) j1 = ω2 then
                  selProb (fun u3 u2 => matchRel n u2 u3) (C.2.2 (m0, s3)) (C.2.1 (m0, s2)) k1 j1 else 0) *
                (if C.2.1 (m0, s2') j2 = ω2' then
                  selProb (fun u3 u2 => matchRel n u2 u3) (C.2.2 (m0, s3)) (C.2.1 (m0, s2')) k2 j2 else 0) else 0) =
            ∑ k2 : Fin N, ∑ j1 : Fin N, ∑ j2 : Fin N,
              if k1 ≠ k2 ∧ C.2.2 (m0, s3) k1 = ω3 ∧ C.2.2 (m0, s3) k2 = ω3' then
                (if C.2.1 (m0, s2) j1 = ω2 then
                  selProb (fun u3 u2 => matchRel n u2 u3) (C.2.2 (m0, s3)) (C.2.1 (m0, s2)) k1 j1 else 0) *
                (if C.2.1 (m0, s2') j2 = ω2' then
                  selProb (fun u3 u2 => matchRel n u2 u3) (C.2.2 (m0, s3)) (C.2.1 (m0, s2')) k2 j2 else 0) else 0 := by
          intro k1; exact finset_sum_swap_2_1 _
        simp_rw [hc1]
        refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_
        by_cases hc : k1 ≠ k2 ∧ C.2.2 (m0, s3) k1 = ω3 ∧ C.2.2 (m0, s3) k2 = ω3'
        · simp only [if_pos hc, ← Finset.mul_sum, ← Finset.sum_mul]
        · simp [hc]
      · simp [hm]
    · simp [hs2']
  simp_rw [hrew]; rw [Finset.expect_sum_comm]
  calc _ ≤ ∑ _s2' : Fin MS2, B4a := by
        refine Finset.sum_le_sum fun s2' _ => ?_
        by_cases hs2' : s2' ≠ s2
        · simp only [if_pos hs2']
          have h2ne : (m0, s2) ≠ (m0, s2') := fun he => hs2' (Prod.mk.inj he).2.symm
          rw [finAvg_codebook_pair121 m0 h2ne (m0, s3)
            (fun u1 c2 c2' c3 =>
              ∑ ω3 : Ω3 n, ∑ ω3' : Ω3 n, ∑ ω2 : Ω2 n, ∑ ω2' : Ω2 n,
                if matchRel n ω2 ω3 ∧ matchRel n ω2' ω3' then
                  (∑ E : Finset (Fin n), erasurePattern n E *
                    (if isGoodErasure n δ u1 ω2 ω3 E ∧
                        agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2' ω3') then 1 else 0)) *
                  (∑ k1 : Fin N, ∑ k2 : Fin N,
                    if k1 ≠ k2 ∧ c3 k1 = ω3 ∧ c3 k2 = ω3' then
                      (∑ j1 : Fin N, if c2 j1 = ω2 then
                        selProb (fun u3 u2 => matchRel n u2 u3) c3 c2 k1 j1 else 0) *
                      (∑ j2 : Fin N, if c2' j2 = ω2' then
                        selProb (fun u3 u2 => matchRel n u2 u3) c3 c2' k2 j2 else 0)
                    else 0)
                else 0)]
          refine le_trans (finAvg_mono fun u1 => ?_) (by rw [Fintype.expect_const])
          rw [Finset.expect_comm, finAvg_prod_curry]
          simp_rw [Finset.expect_sum_comm]
          calc _ ≤ ∑ ω3 : Ω3 n, ∑ ω3' : Ω3 n, ∑ ω2 : Ω2 n, ∑ ω2' : Ω2 n,
                  if matchRel n ω2 ω3 ∧ matchRel n ω2' ω3' then
                    (∑ E : Finset (Fin n), erasurePattern n E *
                      (if isGoodErasure n δ u1 ω2 ω3 E ∧
                          agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2' ω3') then 1 else 0)) *
                    (528 / (((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ)) ^ 2))
                  else 0 := by
                refine Finset.sum_le_sum fun ω3 _ => Finset.sum_le_sum fun ω3' _ =>
                  Finset.sum_le_sum fun ω2 _ => Finset.sum_le_sum fun ω2' _ => ?_
                by_cases hm : matchRel n ω2 ω3 ∧ matchRel n ω2' ω3'
                · simp only [if_pos hm, finAvg_mul_const]
                  refine mul_le_mul_of_nonneg_left
                    (le_trans (tieBreak_distinct_le (fun u3 u2 => matchRel n u2 u3) ω3 ω3' ω2 ω2' hm.1 hm.2) hdom4a)
                    (Finset.sum_nonneg fun E _ => mul_nonneg ((erasurePattern n).probability_nonnegative E) (by split_ifs <;> norm_num))
                · simp [hm]
            _ = ∑ ω2 : Ω2 n, ∑ ω3 : Ω3 n, if matchRel n ω2 ω3 then
                  (1 / ((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ))) *
                    ∑ E : Finset (Fin n), erasurePattern n E *
                      (528 * ((∑ p : Ω2 n × Ω3 n,
                          if matchRel n p.1 p.2 ∧ isGoodErasure n δ u1 ω2 ω3 E ∧
                              agreeOn E (seqX u1 ω2 ω3) (seqX u1 p.1 p.2) then (1 : ℝ) else 0) /
                        ((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ)))) else 0 := by
                -- Reorder `∑ ω3, ∑ ω3', ∑ ω2, ∑ ω2'` to `∑ ω2, ∑ ω3, ∑ ω2', ∑ ω3'`
                have hreord : (∑ ω3 : Ω3 n, ∑ ω3' : Ω3 n, ∑ ω2 : Ω2 n, ∑ ω2' : Ω2 n,
                      if matchRel n ω2 ω3 ∧ matchRel n ω2' ω3' then
                        (∑ E : Finset (Fin n), erasurePattern n E *
                          (if isGoodErasure n δ u1 ω2 ω3 E ∧
                              agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2' ω3') then 1 else 0)) *
                        (528 / (((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ)) ^ 2)) else 0) =
                    ∑ ω2 : Ω2 n, ∑ ω3 : Ω3 n, ∑ ω2' : Ω2 n, ∑ ω3' : Ω3 n,
                      if matchRel n ω2 ω3 ∧ matchRel n ω2' ω3' then
                        (∑ E : Finset (Fin n), erasurePattern n E *
                          (if isGoodErasure n δ u1 ω2 ω3 E ∧
                              agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2' ω3') then 1 else 0)) *
                        (528 / (((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ)) ^ 2)) else 0 := by
                  have h1 : ∀ ω3 : Ω3 n, (∑ ω3' : Ω3 n, ∑ ω2 : Ω2 n, ∑ ω2' : Ω2 n,
                        if matchRel n ω2 ω3 ∧ matchRel n ω2' ω3' then
                          (∑ E : Finset (Fin n), erasurePattern n E *
                            (if isGoodErasure n δ u1 ω2 ω3 E ∧
                                agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2' ω3') then 1 else 0)) *
                          (528 / (((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ)) ^ 2)) else 0) =
                      ∑ ω2 : Ω2 n, ∑ ω2' : Ω2 n, ∑ ω3' : Ω3 n,
                        if matchRel n ω2 ω3 ∧ matchRel n ω2' ω3' then
                          (∑ E : Finset (Fin n), erasurePattern n E *
                            (if isGoodErasure n δ u1 ω2 ω3 E ∧
                                agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2' ω3') then 1 else 0)) *
                          (528 / (((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ)) ^ 2)) else 0 := by
                    intro ω3; rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  simp_rw [h1]; exact Finset.sum_comm
                rw [hreord]
                refine Finset.sum_congr rfl fun ω2 _ => Finset.sum_congr rfl fun ω3 _ => ?_
                by_cases hm1 : matchRel n ω2 ω3
                · simp only [hm1, true_and, ↓reduceIte]
                  have hpull : (∑ ω2' : Ω2 n, ∑ ω3' : Ω3 n,
                        if matchRel n ω2' ω3' then
                          (∑ E : Finset (Fin n), erasurePattern n E *
                            (if isGoodErasure n δ u1 ω2 ω3 E ∧
                                agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2' ω3') then 1 else 0)) *
                          (528 / (((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ)) ^ 2)) else 0) =
                      ∑ E : Finset (Fin n), erasurePattern n E *
                        ((∑ ω2' : Ω2 n, ∑ ω3' : Ω3 n,
                          if matchRel n ω2' ω3' ∧ isGoodErasure n δ u1 ω2 ω3 E ∧
                              agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2' ω3') then (1 : ℝ) else 0) *
                          (528 / (((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ)) ^ 2))) := by
                    have hinner : ∀ ω2' ω3',
                        (if matchRel n ω2' ω3' then
                          (∑ E : Finset (Fin n), erasurePattern n E *
                            (if isGoodErasure n δ u1 ω2 ω3 E ∧
                                agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2' ω3') then 1 else 0)) *
                          (528 / (((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ)) ^ 2)) else 0) =
                        ∑ E : Finset (Fin n), erasurePattern n E *
                          ((if matchRel n ω2' ω3' ∧ isGoodErasure n δ u1 ω2 ω3 E ∧
                              agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2' ω3') then (1 : ℝ) else 0) *
                            (528 / (((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ)) ^ 2))) := fun ω2' ω3' => by
                      by_cases hm2 : matchRel n ω2' ω3'
                      · simp only [hm2, true_and, ↓reduceIte, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
                      · simp [hm2]
                    simp_rw [hinner]
                    rw [finset_sum_swap_2_1]
                    refine Finset.sum_congr rfl fun E _ => by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
                  rw [hpull, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun E _ => ?_
                  conv_rhs => rw [Fintype.sum_prod_type]
                  ring
                · simp [hm1]
            _ ≤ ∑ ω2 : Ω2 n, ∑ ω3 : Ω3 n, if matchRel n ω2 ω3 then
                  (1 / ((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ))) * B4a else 0 := by
                refine Finset.sum_le_sum fun ω2 _ => Finset.sum_le_sum fun ω3 _ => ?_
                by_cases hm1 : matchRel n ω2 ω3
                · simp only [hm1, ↓reduceIte]
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  calc _ ≤ ∑ E : Finset (Fin n), erasurePattern n E * B4a := by
                        refine Finset.sum_le_sum fun E _ => mul_le_mul_of_nonneg_left ?_ ((erasurePattern n).probability_nonnegative E)
                        by_cases hg : isGoodErasure n δ u1 ω2 ω3 E
                        · have hrew_g : (∑ p : Ω2 n × Ω3 n,
                              if matchRel n p.1 p.2 ∧ isGoodErasure n δ u1 ω2 ω3 E ∧
                                  agreeOn E (seqX u1 ω2 ω3) (seqX u1 p.1 p.2) then (1 : ℝ) else 0) =
                              ∑ p : Ω2 n × Ω3 n, if matchRel n p.1 p.2 ∧ agreeOn E (seqX u1 ω2 ω3) (seqX u1 p.1 p.2) then 1 else 0 :=
                            Finset.sum_congr rfl fun p _ => by simp [hg]
                          rw [hrew_g]
                          have hev := event2_good_erasure_bound hn u1 ω2 ω3 hm1 E hg
                          have hmul := mul_le_mul_of_nonneg_left hev (by norm_num : (0 : ℝ) ≤ 528)
                          dsimp only [B4a]; linarith
                        · simp only [hg, false_and, and_false, ↓reduceIte, Finset.sum_const_zero, zero_div, mul_zero]
                          exact hB4a_nn
                    _ = B4a := by rw [← Finset.sum_mul, (erasurePattern n).sum_probability_eq_one, one_mul]
                · simp [hm1]
            _ = B4a := by
                have hcnt : ∀ ω2 : Ω2 n, (∑ ω3 : Ω3 n, if matchRel n ω2 ω3 then
                      (1 / ((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ))) * B4a else 0) =
                    (d3 n : ℝ) * ((1 / ((Fintype.card (Ω2 n) : ℝ) * (d3 n : ℝ))) * B4a) := fun ω2 => by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, matchRel_deg_right n ω2]
                simp_rw [hcnt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                have hc2_ne : (Fintype.card (Ω2 n) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
                have hd3_ne : (d3 n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (d3_pos hn20)).ne'
                field_simp [hc2_ne, hd3_ne]
        · simp only [hs2', ↓reduceIte, Fintype.expect_const]; exact hB4a_nn
    _ = (MS2 : ℝ) * 528 * ((n + 1 : ℝ) ^ 6) *
          (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HXgU1_n n - δ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp only [B4a]; ring

private lemma avg_Ev4b_le {n M0 MS2 MS3 N : ℕ} (hn : 80 ≤ n)
    (hN : 12000001 ≤ N) (hNp : ((N - 1 : ℕ) : ℝ) * pMatch n ≤ 1) (δ : ℝ)
    (m0 : Fin M0) (s2 : Fin MS2) (s3 : Fin MS3) :
    finAvg (fun C : Codebook n M0 MS2 MS3 N N => ∑ τ, tableLaw C τ * tEv4bDef δ m0 s2 s3 C τ) ≤
      ((MS2 : ℝ) / (N : ℝ)) * 528 * ((n + 1 : ℝ) ^ 4) *
        (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HU2gU13_n n - δ))) := by
  classical
  have hn20 : 20 ≤ n := by omega
  have := nonempty_Ω1 hn20; have := nonempty_Ω2 hn20; have := nonempty_Ω3 hn20
  obtain ⟨hdom1, hdom3a, hdom3b, hdom4a, hdom4b⟩ := domination_constants hn hN hNp
  let idx0 : Idx M0 MS2 MS3 := (m0, s2, s3)
  let goodAg := goodAgDef (n := n) (N := N) δ m0 s2 s3
  let tEv4b := tEv4bDef (n := n) (N := N) δ m0 s2 s3
  have hsel_sum_le1 : ∀ (c2 : Fin N → Ω2 n) (c3 : Fin N → Ω3 n),
      ∑ j : Fin N, ∑ k : Fin N, selProb (matchRel n) c2 c3 j k ≤ 1 := selProb_sum_le_one (matchRel n)
  have hsel_flip : ∀ (c2 : Fin N → Ω2 n) (c3 : Fin N → Ω3 n) (j k : Fin N),
      selProb (matchRel n) c2 c3 j k = selProb (fun u3 u2 => matchRel n u2 u3) c3 c2 k j := selProb_flip_top
  change finAvg (fun C => ∑ τ, tableLaw C τ * tEv4b C τ) ≤ _
  set B4b : ℝ := (528 / (N : ℝ)) * ((n + 1 : ℝ) ^ 4) * (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HU2gU13_n n - δ)))
  have hB4b_nn : 0 ≤ B4b := by positivity
  have hrew : ∀ C : Codebook n M0 MS2 MS3 N N,
      ∑ τ, tableLaw C τ * tEv4b C τ =
        ∑ s2' : Fin MS2, if s2' ≠ s2 then
          ∑ ω3 : Ω3 n, ∑ ω2 : Ω2 n, ∑ ω2' : Ω2 n,
            (if matchRel n ω2 ω3 ∧ matchRel n ω2' ω3 then
              (∑ E : Finset (Fin n), erasurePattern n E *
                (if isGoodErasure n δ (C.1 m0) ω2 ω3 E ∧
                    agreeOn E (seqX (C.1 m0) ω2 ω3) (seqX (C.1 m0) ω2' ω3) then 1 else 0)) *
              (∑ k : Fin N,
                if C.2.2 (m0, s3) k = ω3 then
                  (∑ j1 : Fin N, if C.2.1 (m0, s2) j1 = ω2 then
                    selProb (fun u3 u2 => matchRel n u2 u3) (C.2.2 (m0, s3)) (C.2.1 (m0, s2)) k j1 else 0) *
                  (∑ j2 : Fin N, if C.2.1 (m0, s2') j2 = ω2' then
                    selProb (fun u3 u2 => matchRel n u2 u3) (C.2.2 (m0, s3)) (C.2.1 (m0, s2')) k j2 else 0)
                else 0)
            else 0) else 0 := by
    intro C
    have hsplit : ∀ τ, tableLaw C τ * tEv4b C τ =
        ∑ s2' : Fin MS2, if s2' ≠ s2 then
          tableLaw C τ * (match τ idx0, τ (m0, s2', s3) with
            | some p, some p' => if p.2 = p'.2 then goodAg C p (m0, s2', s3) p' else 0
            | _, _ => 0) else 0 := by
      intro τ; dsimp only [tEv4b, tEv4bDef, idx0]; cases τ (m0, s2, s3) with
      | none => simp
      | some p =>
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s2' _ => ?_
        split_ifs
        · cases τ (m0, s2', s3) <;> simp [goodAg]
        · simp
    simp_rw [hsplit]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s2' _ => ?_
    by_cases hs2' : s2' ≠ s2
    · simp only [if_pos hs2']
      have hidx_ne : idx0 ≠ (m0, s2', s3) := fun he => hs2' (Prod.mk.inj (Prod.mk.inj he).2).1.symm
      rw [sum_tableLaw_pair C hidx_ne (fun o1 o2 => match o1, o2 with | some p, some p' => if p.2 = p'.2 then goodAg C p (m0, s2', s3) p' else 0 | _, _ => 0)]
      rw [Fintype.sum_option]; simp only [Fintype.sum_option, mul_zero, zero_add, Finset.sum_const_zero]
      rw [Fintype.sum_prod_type]
      have hcol : ∀ j1 k1,
          (∑ p2 : Fin N × Fin N, binChoice C idx0 (some (j1, k1)) * binChoice C (m0, s2', s3) (some p2) *
            (if k1 = p2.2 then goodAg C (j1, k1) (m0, s2', s3) p2 else 0)) =
          ∑ j2 : Fin N, binChoice C idx0 (some (j1, k1)) * binChoice C (m0, s2', s3) (some (j2, k1)) *
            goodAg C (j1, k1) (m0, s2', s3) (j2, k1) := by
        intro j1 k1; rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j2 _ => ?_
        rw [Finset.sum_eq_single k1]
        · simp
        · intro k2 _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hcol]
      have hpt_idx : ∀ j1 k j2 : Fin N,
          binChoice C idx0 (some (j1, k)) * binChoice C (m0, s2', s3) (some (j2, k)) *
            goodAg C (j1, k) (m0, s2', s3) (j2, k) =
          ∑ ω3 : Ω3 n, ∑ ω2 : Ω2 n, ∑ ω2' : Ω2 n,
            if matchRel n ω2 ω3 ∧ matchRel n ω2' ω3 then
              (∑ E : Finset (Fin n), erasurePattern n E *
                (if isGoodErasure n δ (C.1 m0) ω2 ω3 E ∧
                    agreeOn E (seqX (C.1 m0) ω2 ω3) (seqX (C.1 m0) ω2' ω3) then 1 else 0)) *
              (if C.2.2 (m0, s3) k = ω3 then
                (if C.2.1 (m0, s2) j1 = ω2 then
                  selProb (fun u3 u2 => matchRel n u2 u3) (C.2.2 (m0, s3)) (C.2.1 (m0, s2)) k j1 else 0) *
                (if C.2.1 (m0, s2') j2 = ω2' then
                  selProb (fun u3 u2 => matchRel n u2 u3) (C.2.2 (m0, s3)) (C.2.1 (m0, s2')) k j2 else 0)
              else 0)
            else 0 := by
        intro j1 k j2
        rw [Finset.sum_eq_single (C.2.2 (m0, s3) k)]
        · rw [Finset.sum_eq_single (C.2.1 (m0, s2) j1)]
          · rw [Finset.sum_eq_single (C.2.1 (m0, s2') j2)]
            · by_cases h1 : matchRel n (C.2.1 (m0, s2) j1) (C.2.2 (m0, s3) k)
              · by_cases h2 : matchRel n (C.2.1 (m0, s2') j2) (C.2.2 (m0, s3) k)
                · simp [binChoice_some, idx0, goodAg, goodAgDef, h1, h2, hsel_flip]; ring
                · simp [binChoice_some, selProb_apply, idx0, h2]
              · simp [binChoice_some, selProb_apply, idx0, h1]
            · intro _ _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro _ _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro _ _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hpt_idx]
      rw [finset_sum_swap_3_3]
      refine Finset.sum_congr rfl fun ω3 _ => Finset.sum_congr rfl fun ω2 _ =>
        Finset.sum_congr rfl fun ω2' _ => ?_
      by_cases hm : matchRel n ω2 ω3 ∧ matchRel n ω2' ω3
      · simp only [if_pos hm]
        simp_rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hc : C.2.2 (m0, s3) k = ω3
        · simp only [hc, ↓reduceIte, ← Finset.mul_sum, ← Finset.sum_mul]
        · simp [hc]
      · simp [hm]
    · simp [hs2']
  simp_rw [hrew]; rw [Finset.expect_sum_comm]
  calc _ ≤ ∑ _s2' : Fin MS2, B4b := by
        refine Finset.sum_le_sum fun s2' _ => ?_
        by_cases hs2' : s2' ≠ s2
        · simp only [if_pos hs2']
          have h2ne : (m0, s2) ≠ (m0, s2') := fun he => hs2' (Prod.mk.inj he).2.symm
          rw [finAvg_codebook_pair121 m0 h2ne (m0, s3)
            (fun u1 c2 c2' c3 =>
              ∑ ω3 : Ω3 n, ∑ ω2 : Ω2 n, ∑ ω2' : Ω2 n,
                if matchRel n ω2 ω3 ∧ matchRel n ω2' ω3 then
                  (∑ E : Finset (Fin n), erasurePattern n E *
                    (if isGoodErasure n δ u1 ω2 ω3 E ∧
                        agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2' ω3) then 1 else 0)) *
                  (∑ k : Fin N,
                    if c3 k = ω3 then
                      (∑ j1 : Fin N, if c2 j1 = ω2 then
                        selProb (fun u3 u2 => matchRel n u2 u3) c3 c2 k j1 else 0) *
                      (∑ j2 : Fin N, if c2' j2 = ω2' then
                        selProb (fun u3 u2 => matchRel n u2 u3) c3 c2' k j2 else 0)
                    else 0)
                else 0)]
          refine le_trans (finAvg_mono fun u1 => ?_) (by rw [Fintype.expect_const])
          rw [Finset.expect_comm, finAvg_prod_curry]
          simp_rw [Finset.expect_sum_comm]
          calc _ ≤ ∑ ω3 : Ω3 n, ∑ ω2 : Ω2 n, ∑ ω2' : Ω2 n,
                  if matchRel n ω2 ω3 ∧ matchRel n ω2' ω3 then
                    (∑ E : Finset (Fin n), erasurePattern n E *
                      (if isGoodErasure n δ u1 ω2 ω3 E ∧
                          agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2' ω3) then 1 else 0)) *
                    ((528 / (N : ℝ)) / ((Fintype.card (Ω3 n) : ℝ) * (d2 n : ℝ) ^ 2))
                  else 0 := by
                refine Finset.sum_le_sum fun ω3 _ => Finset.sum_le_sum fun ω2 _ =>
                  Finset.sum_le_sum fun ω2' _ => ?_
                by_cases hm : matchRel n ω2 ω3 ∧ matchRel n ω2' ω3
                · simp only [if_pos hm, finAvg_mul_const]
                  refine mul_le_mul_of_nonneg_left
                    (le_trans (tieBreak_collide_le (fun u3 u2 => matchRel n u2 u3) (by omega) ω3 ω2 ω2' hm.1 hm.2) hdom4b)
                    (Finset.sum_nonneg fun E _ => mul_nonneg ((erasurePattern n).probability_nonnegative E) (by split_ifs <;> norm_num))
                · simp [hm]
            _ = ∑ ω3 : Ω3 n, ∑ ω2 : Ω2 n, if matchRel n ω2 ω3 then
                  (1 / ((Fintype.card (Ω3 n) : ℝ) * (d2 n : ℝ))) *
                    ∑ E : Finset (Fin n), erasurePattern n E *
                      ((528 / (N : ℝ)) * ((∑ ω2' : Ω2 n,
                          if matchRel n ω2' ω3 ∧ isGoodErasure n δ u1 ω2 ω3 E ∧
                              agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2' ω3) then (1 : ℝ) else 0) /
                        (d2 n : ℝ))) else 0 := by
                refine Finset.sum_congr rfl fun ω3 _ => Finset.sum_congr rfl fun ω2 _ => ?_
                by_cases hm1 : matchRel n ω2 ω3
                · simp only [hm1, true_and, ↓reduceIte]
                  have hpull : (∑ ω2' : Ω2 n,
                        if matchRel n ω2' ω3 then
                          (∑ E : Finset (Fin n), erasurePattern n E *
                            (if isGoodErasure n δ u1 ω2 ω3 E ∧
                                agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2' ω3) then 1 else 0)) *
                          ((528 / (N : ℝ)) / ((Fintype.card (Ω3 n) : ℝ) * (d2 n : ℝ) ^ 2)) else 0) =
                      ∑ E : Finset (Fin n), erasurePattern n E *
                        ((∑ ω2' : Ω2 n,
                          if matchRel n ω2' ω3 ∧ isGoodErasure n δ u1 ω2 ω3 E ∧
                              agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2' ω3) then (1 : ℝ) else 0) *
                          ((528 / (N : ℝ)) / ((Fintype.card (Ω3 n) : ℝ) * (d2 n : ℝ) ^ 2))) := by
                    have hinner : ∀ ω2',
                        (if matchRel n ω2' ω3 then
                          (∑ E : Finset (Fin n), erasurePattern n E *
                            (if isGoodErasure n δ u1 ω2 ω3 E ∧
                                agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2' ω3) then 1 else 0)) *
                          ((528 / (N : ℝ)) / ((Fintype.card (Ω3 n) : ℝ) * (d2 n : ℝ) ^ 2)) else 0) =
                        ∑ E : Finset (Fin n), erasurePattern n E *
                          ((if matchRel n ω2' ω3 ∧ isGoodErasure n δ u1 ω2 ω3 E ∧
                              agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2' ω3) then (1 : ℝ) else 0) *
                            ((528 / (N : ℝ)) / ((Fintype.card (Ω3 n) : ℝ) * (d2 n : ℝ) ^ 2))) := fun ω2' => by
                      by_cases hm2 : matchRel n ω2' ω3
                      · simp only [hm2, true_and, ↓reduceIte, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
                      · simp [hm2]
                    simp_rw [hinner]; rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun E _ => by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
                  rw [hpull, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun E _ => by ring
                · simp [hm1]
            _ ≤ ∑ ω3 : Ω3 n, ∑ ω2 : Ω2 n, if matchRel n ω2 ω3 then
                  (1 / ((Fintype.card (Ω3 n) : ℝ) * (d2 n : ℝ))) * B4b else 0 := by
                refine Finset.sum_le_sum fun ω3 _ => Finset.sum_le_sum fun ω2 _ => ?_
                by_cases hm1 : matchRel n ω2 ω3
                · simp only [hm1, ↓reduceIte]
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  calc _ ≤ ∑ E : Finset (Fin n), erasurePattern n E * B4b := by
                        refine Finset.sum_le_sum fun E _ => mul_le_mul_of_nonneg_left ?_ ((erasurePattern n).probability_nonnegative E)
                        by_cases hg : isGoodErasure n δ u1 ω2 ω3 E
                        · have hrew_g : (∑ ω2' : Ω2 n,
                              if matchRel n ω2' ω3 ∧ isGoodErasure n δ u1 ω2 ω3 E ∧
                                  agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2' ω3) then (1 : ℝ) else 0) =
                              ∑ ω2' : Ω2 n, if matchRel n ω2' ω3 ∧ agreeOn E (seqX u1 ω2 ω3) (seqX u1 ω2' ω3) then 1 else 0 :=
                            Finset.sum_congr rfl fun _ _ => by simp [hg]
                          rw [hrew_g]
                          have hev := event4b_good_erasure_bound hn u1 ω2 ω3 hm1 E hg
                          have hmul := mul_le_mul_of_nonneg_left hev (by positivity : (0 : ℝ) ≤ 528 / (N : ℝ))
                          dsimp only [B4b]; linarith
                        · simp only [hg, false_and, and_false, ↓reduceIte, Finset.sum_const_zero, zero_div, mul_zero]
                          exact hB4b_nn
                    _ = B4b := by rw [← Finset.sum_mul, (erasurePattern n).sum_probability_eq_one, one_mul]
                · simp [hm1]
            _ = B4b := by
                have hcnt : ∀ ω3 : Ω3 n, (∑ ω2 : Ω2 n, if matchRel n ω2 ω3 then
                      (1 / ((Fintype.card (Ω3 n) : ℝ) * (d2 n : ℝ))) * B4b else 0) =
                    (d2 n : ℝ) * ((1 / ((Fintype.card (Ω3 n) : ℝ) * (d2 n : ℝ))) * B4b) := fun ω3 => by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, matchRel_deg_left n ω3]
                simp_rw [hcnt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                have hc3_ne : (Fintype.card (Ω3 n) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
                have hd2_ne : (d2 n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (d2_pos hn20)).ne'
                field_simp [hc3_ne, hd2_ne]
        · simp only [hs2', ↓reduceIte, Fintype.expect_const]; exact hB4b_nn
    _ = ((MS2 : ℝ) / (N : ℝ)) * 528 * ((n + 1 : ℝ) ^ 4) *
          (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HU2gU13_n n - δ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp only [B4b]; ring

/-- Expected error probability for a FIXED message `(m0, m1)` over the random ensemble `(C, τ)`. -/
private lemma expected_msg_err_le {n M0 M1 MS2 MS3 N : ℕ} (hn : 80 ≤ n)
    (hM0 : 0 < M0) (hM1 : 0 < M1) (_hMS2 : 0 < MS2) (_hMS3 : 0 < MS3)
    (hN : 12000001 ≤ N) (hNp : ((N - 1 : ℕ) : ℝ) * pMatch n ≤ 1)
    {δ : ℝ} (hδ : 0 < δ)
    (ι : Fin M1 ↪ Fin MS2 × Fin MS3) (m0 : Fin M0) (m1 : Fin M1) :
    finAvg (fun C : Codebook n M0 MS2 MS3 N N =>
      ∑ τ : TieTable M0 MS2 MS3 N N, tableLaw C τ *
        ∑ y : Fin n → Fin 4 × Fin 2 × Fin 2,
          if dec1Of hM0 hM1 C τ ι (fun i => (y i).1) ≠ (m0, m1) ∨
             dec2Of hM0 C (fun i => (y i).2.1) ≠ m0 ∨
             dec3Of hM0 C (fun i => (y i).2.2) ≠ m0
          then (W_eb.block n).transition (encOf C τ ι m0 m1) y else 0) ≤
      1 / ((N : ℝ) * (N : ℝ) * pMatch n) +
      ((M0 : ℝ) * (MS2 : ℝ) * (N : ℝ)) / (Nat.choose n (7 * (n / 20)) : ℝ) +
      ((M0 : ℝ) * (MS3 : ℝ) * (N : ℝ)) / (Nat.choose n (7 * (n / 20)) : ℝ) +
      64 / ((n : ℝ) * δ ^ 2) +
      (M0 : ℝ) * (MS2 : ℝ) * (MS3 : ℝ) * 24 * ((n + 1 : ℝ) ^ 3) *
        (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HX_n n - δ))) +
      (MS2 : ℝ) * (MS3 : ℝ) * 24 * ((n + 1 : ℝ) ^ 6) *
        (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HXgU1_n n - δ))) +
      ((MS3 : ℝ) + (MS2 : ℝ)) * 528 * ((n + 1 : ℝ) ^ 6) *
        (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HXgU1_n n - δ))) +
      ((MS3 : ℝ) / (N : ℝ)) * 528 * ((n + 1 : ℝ) ^ 4) *
        (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HU3gU12_n n - δ))) +
      ((MS2 : ℝ) / (N : ℝ)) * 528 * ((n + 1 : ℝ) ^ 4) *
        (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HU2gU13_n n - δ))) := by
  have hmono := finAvg_mono (pointwise_C_err_le (n := n) (N := N) hM0 hM1 δ ι m0 m1)
  simp only [Finset.expect_add_distrib] at hmono
  have hEnc := avg_Enc_le (MS2 := MS2) (MS3 := MS3) hn hN m0 (ι m1).1 (ι m1).2
  have hR2 := avg_R2_le (N := N) (MS3 := MS3) hn m0 (ι m1).1 (ι m1).2
  have hR3 := avg_R3_le (N := N) (MS2 := MS2) hn m0 (ι m1).1 (ι m1).2
  have hBad := avg_Bad_le (N := N) (MS2 := MS2) (MS3 := MS3) hn hδ m0 (ι m1).1 (ι m1).2
  have hEv1 := avg_Ev1_le hn hN hNp δ m0 (ι m1).1 (ι m1).2
  have hEv2 := avg_Ev2_le hn hN hNp δ m0 (ι m1).1 (ι m1).2
  have hEv3a := avg_Ev3a_le hn hN hNp δ m0 (ι m1).1 (ι m1).2
  have hEv3b := avg_Ev3b_le hn hN hNp δ m0 (ι m1).1 (ι m1).2
  have hEv4a := avg_Ev4a_le hn hN hNp δ m0 (ι m1).1 (ι m1).2
  have hEv4b := avg_Ev4b_le hn hN hNp δ m0 (ι m1).1 (ι m1).2
  linarith

/-! ### 6. Polynomial-Times-Exponential Decay & Final Achievability Theorem -/

private lemma poly_mul_two_rpow_neg_tendsto (k : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ => ((n + 1 : ℝ) ^ k) * (2 : ℝ) ^ (-((n : ℝ) * γ))) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set c : ℝ := γ * Real.log 2
  have hc_pos : 0 < c := mul_pos hγ (Real.log_pos one_lt_two)
  let C : ℝ := ((2 : ℝ) ^ k * (Nat.factorial (k + 1) : ℝ)) / (c ^ (k + 1))
  refine ⟨max 1 (Nat.ceil (C / ε) + 1), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left ..) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hexp_eq : (2 : ℝ) ^ (-((n : ℝ) * γ)) = (Real.exp ((n : ℝ) * c))⁻¹ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg]
    congr 1; dsimp only [c]; ring
  have hexp_ge : ((n : ℝ) * c) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) ≤ Real.exp ((n : ℝ) * c) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) * c) (k + 2)
    have hterm := Finset.single_le_sum (f := fun i => ((n : ℝ) * c) ^ i / (Nat.factorial i : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega : k + 1 < k + 2))
    linarith
  have hn1_le : (n + 1 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  have hle_Cn : ((n + 1 : ℝ) ^ k) * (2 : ℝ) ^ (-((n : ℝ) * γ)) ≤ C / (n : ℝ) := by
    rw [hexp_eq]
    have h1 : (Real.exp ((n : ℝ) * c))⁻¹ ≤ (Nat.factorial (k + 1) : ℝ) / (((n : ℝ) * c) ^ (k + 1)) := by
      have := inv_anti₀ (by positivity) hexp_ge
      rwa [inv_div] at this
    calc ((n + 1 : ℝ) ^ k) * (Real.exp ((n : ℝ) * c))⁻¹
      _ ≤ ((2 * (n : ℝ)) ^ k) * ((Nat.factorial (k + 1) : ℝ) / (((n : ℝ) * c) ^ (k + 1))) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hn1_le k) h1 (by positivity) (by positivity)
      _ = C / (n : ℝ) := by
          dsimp only [C]; rw [mul_pow, mul_pow, pow_succ]
          field_simp [hn_pos.ne', hc_pos.ne']
  have hC_lt : C / (n : ℝ) < ε := by
    have hge : Nat.ceil (C / ε) + 1 ≤ n := le_trans (le_max_right ..) hn
    have hgt : C / ε < (n : ℝ) := by
      have h1 : C / ε ≤ (Nat.ceil (C / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (C / ε) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hge
      linarith
    rw [div_lt_iff₀ hn_pos]
    have := (div_lt_iff₀ hε).mp hgt
    linarith
  linarith

/-- Derandomization: if every message's expected error over `(C, τ)` is `≤ ε`, then
    there exists a deterministic code `(enc, dec1, dec2, dec3)` with average error `≤ ε`. -/
private lemma exists_code_of_expected_msg_err_le {n M0 M1 MS N : ℕ} (hn20 : 20 ≤ n)
    (hM0_pos : 0 < M0) (hM1_pos : 0 < M1) (ε : ℝ)
    (ι : Fin M1 ↪ Fin MS × Fin MS)
    (hbound_each : ∀ (m0 : Fin M0) (m1 : Fin M1),
      finAvg (fun C : Codebook n M0 MS MS N N =>
        ∑ τ : TieTable M0 MS MS N N, tableLaw C τ *
          ∑ y : Fin n → Fin 4 × Fin 2 × Fin 2,
            if dec1Of hM0_pos hM1_pos C τ ι (fun i => (y i).1) ≠ (m0, m1) ∨
               dec2Of hM0_pos C (fun i => (y i).2.1) ≠ m0 ∨
               dec3Of hM0_pos C (fun i => (y i).2.2) ≠ m0
            then (W_eb.block n).transition (encOf C τ ι m0 m1) y else 0) ≤ ε) :
    ∃ c : Code (Fin 3) (Fin 4) (Fin 2) (Fin 2) n,
      c.common = M0 ∧ c.privateMessages = M1 ∧ c.error W_eb ≤ ε := by
  classical
  have := nonempty_Ω1 hn20; have := nonempty_Ω2 hn20; have := nonempty_Ω3 hn20
  letI : Nonempty (Fin M0) := ⟨⟨0, hM0_pos⟩⟩
  letI : Nonempty (Fin M1) := ⟨⟨0, hM1_pos⟩⟩
  let loss (C : Codebook n M0 MS MS N N) (τ : TieTable M0 MS MS N N) (m : Fin M0 × Fin M1) :=
    ∑ y : Fin n → Fin 4 × Fin 2 × Fin 2,
      if dec1Of hM0_pos hM1_pos C τ ι (fun i => (y i).1) ≠ m ∨
         dec2Of hM0_pos C (fun i => (y i).2.1) ≠ m.1 ∨ dec3Of hM0_pos C (fun i => (y i).2.2) ≠ m.1
      then (W_eb.block n).transition (encOf C τ ι m.1 m.2) y else 0
  have herr C τ : (codeOf hM0_pos hM1_pos C τ ι).error W_eb = 𝔼 m, loss C τ m := by
    unfold Code.error FiniteInformation.averageError
    apply Finset.expect_congr rfl
    rintro ⟨m₀, m₁⟩ _
    dsimp only [codeOf, loss, Function.uncurry]
    apply Finset.sum_congr rfl
    intro y _
    split_ifs <;> rfl
  have hmean : (𝔼 C : Codebook n M0 MS MS N N,
      ∑ τ, tableLaw C τ * (codeOf hM0_pos hM1_pos C τ ι).error W_eb) ≤ ε := by
    simp_rw [herr, Finset.mul_expect, ← Finset.expect_sum_comm]
    rw [Finset.expect_comm]
    exact (Finset.expect_le_expect fun m _ => hbound_each m.1 m.2).trans_eq (Fintype.expect_const _)
  obtain ⟨C, _, hC⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hmean
  obtain ⟨τ, hτ⟩ := FiniteProductProbability.exists_value_le_weighted_mean (tableLaw C)
    (fun τ => (codeOf hM0_pos hM1_pos C τ ι).error W_eb)
    (tableLaw C).nonnegative (tableLaw C).sum_probability
  exact ⟨codeOf hM0_pos hM1_pos C τ ι, rfl, rfl, hτ.trans hC⟩

set_option maxHeartbeats 600000 in
/-- **Operational Achievability Theorem**:
    `(R0_wit, R1_wit) = (0.2545, 1.2144)` is achievable on `W_eb`. -/
@[capacity_problem "three-receiver-broadcast-degraded-message-sets", capacity_statement, capacity_solved,
  capacity_formal_proof, capacity_claim "erasure-blackwell-achievability" 1]
theorem witness_achievable : (R0_wit, R1_wit) ∈ dms3CapacityRegion W_eb := by
  classical
  refine achievable_of_fixedMessageCounts W_eb (R0_wit, R1_wit) R0_wit_nonneg R1_wit_nonneg
    (fun ε hε => ?_)
  obtain ⟨hm1, hm2, hm3, hm4, hm5, hm6⟩ := witness_rate_margins
  set m1 := I23_star - B_wit
  set m2 := (B_wit + B_wit) - I23_star
  set m3 := I2_star - (R0_wit + T_wit)
  set m4 := K_star - (R0_wit + R1_wit)
  set m5 := L1_star - R1_wit
  set m6 := L2_star - (S_wit - B_wit)
  have hm1_pos : 0 < m1 := by dsimp [m1]; linarith
  have hm2_pos : 0 < m2 := by dsimp [m2]; linarith
  have hm3_pos : 0 < m3 := by dsimp [m3]; linarith
  have hm4_pos : 0 < m4 := by dsimp [m4]; linarith
  have hm5_pos : 0 < m5 := by dsimp [m5]; linarith
  have hm6_pos : 0 < m6 := by dsimp [m6]; linarith
  set δ : ℝ := min (min m1 m2) (min (min m3 m4) (min m5 m6)) / 8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ_le1 : 8 * δ ≤ m1 := by dsimp [δ]; linarith [min_le_left (min m1 m2) (min (min m3 m4) (min m5 m6)), min_le_left m1 m2]
  have hδ_le2 : 8 * δ ≤ m2 := by dsimp [δ]; linarith [min_le_left (min m1 m2) (min (min m3 m4) (min m5 m6)), min_le_right m1 m2]
  have hδ_le3 : 8 * δ ≤ m3 := by dsimp [δ]; linarith [min_le_right (min m1 m2) (min (min m3 m4) (min m5 m6)), min_le_left (min m3 m4) (min m5 m6), min_le_left m3 m4]
  have hδ_le4 : 8 * δ ≤ m4 := by dsimp [δ]; linarith [min_le_right (min m1 m2) (min (min m3 m4) (min m5 m6)), min_le_left (min m3 m4) (min m5 m6), min_le_right m3 m4]
  have hδ_le5 : 8 * δ ≤ m5 := by dsimp [δ]; linarith [min_le_right (min m1 m2) (min (min m3 m4) (min m5 m6)), min_le_right (min m3 m4) (min m5 m6), min_le_left m5 m6]
  have hδ_le6 : 8 * δ ≤ m6 := by dsimp [δ]; linarith [min_le_right (min m1 m2) (min (min m3 m4) (min m5 m6)), min_le_right (min m3 m4) (min m5 m6), min_le_right m5 m6]
  -- Extract eventual `asymptotic_type_bounds` and all decay thresholds
  obtain ⟨N_type, _, htype⟩ := asymptotic_type_bounds hδ
  have hdec1 := Metric.tendsto_atTop.mp (poly_mul_two_rpow_neg_tendsto 4 (show 0 < m1 - δ by linarith)) (1 / 2) (by norm_num)
  have hdec2 := Metric.tendsto_atTop.mp (poly_mul_two_rpow_neg_tendsto 4 (show 0 < m2 - δ by linarith)) (ε / 10) (by positivity)
  have hdec3 := Metric.tendsto_atTop.mp (poly_mul_two_rpow_neg_tendsto 2 (show 0 < m3 - δ by linarith)) (ε / 80) (by positivity)
  have hdec4 := Metric.tendsto_atTop.mp (poly_mul_two_rpow_neg_tendsto 3 (show 0 < m4 - 2 * δ by linarith)) (ε / 1000) (by positivity)
  have hdec5 := Metric.tendsto_atTop.mp (poly_mul_two_rpow_neg_tendsto 6 (show 0 < m5 - 2 * δ by linarith)) (ε / 30000) (by positivity)
  have hdec6 := Metric.tendsto_atTop.mp (poly_mul_two_rpow_neg_tendsto 4 (show 0 < m6 - 2 * δ by linarith)) (ε / 30000) (by positivity)
  have hN_big : ∃ N_bin : ℕ, ∀ n ≥ N_bin, (12000001 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * B_wit) := by
    have ht := Metric.tendsto_atTop.mp (poly_mul_two_rpow_neg_tendsto 0 B_wit_pos) (1 / 12000001) (by norm_num)
    obtain ⟨Nb, hNb⟩ := ht
    refine ⟨Nb, fun n hn => ?_⟩
    have h := hNb n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), pow_zero, one_mul,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at h
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * B_wit) := Real.rpow_pos_of_pos (by norm_num) _
    have hlt := (inv_lt_comm₀ hpos (by norm_num : (0 : ℝ) < 1 / 12000001)).mp h
    norm_num at hlt; linarith
  obtain ⟨N1, hN1⟩ := hdec1; obtain ⟨N2, hN2⟩ := hdec2; obtain ⟨N3, hN3⟩ := hdec3
  obtain ⟨N4, hN4⟩ := hdec4; obtain ⟨N5, hN5⟩ := hdec5; obtain ⟨N6, hN6⟩ := hdec6
  obtain ⟨Nb, hNb⟩ := hN_big
  let N_cheb : ℕ := Nat.ceil (640 / (ε * δ ^ 2)) + 1
  refine ⟨max 80 (max N_type (max N_cheb (max Nb (max N1 (max N2 (max N3 (max N4 (max N5 N6)))))))), fun n hn => ?_⟩
  have hn80 : 80 ≤ n := le_trans (le_max_left ..) hn
  have hrest1 := le_trans (le_max_right ..) hn
  have hn_type : N_type ≤ n := le_trans (le_max_left ..) hrest1
  have hrest2 := le_trans (le_max_right ..) hrest1
  have hn_cheb : N_cheb ≤ n := le_trans (le_max_left ..) hrest2
  have hrest3 := le_trans (le_max_right ..) hrest2
  have hn_b : Nb ≤ n := le_trans (le_max_left ..) hrest3
  have hrest4 := le_trans (le_max_right ..) hrest3
  have hn_1 : N1 ≤ n := le_trans (le_max_left ..) hrest4
  have hrest5 := le_trans (le_max_right ..) hrest4
  have hn_2 : N2 ≤ n := le_trans (le_max_left ..) hrest5
  have hrest6 := le_trans (le_max_right ..) hrest5
  have hn_3 : N3 ≤ n := le_trans (le_max_left ..) hrest6
  have hrest7 := le_trans (le_max_right ..) hrest6
  have hn_4 : N4 ≤ n := le_trans (le_max_left ..) hrest7
  have hrest8 := le_trans (le_max_right ..) hrest7
  have hn_5 : N5 ≤ n := le_trans (le_max_left ..) hrest8
  have hn_6 : N6 ≤ n := le_trans (le_max_right ..) hrest8
  have hn20 : 20 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hHX, hHXgU1, hHU3, hHU2, hpM_ge, hpM_le, hch_le⟩ := htype n hn_type
  -- Blocklength parameters `M0, M1, MS, N`
  dsimp only
  set M0 : ℕ := fixedMessageCount n R0_wit
  set M1 : ℕ := fixedMessageCount n R1_wit
  set MS : ℕ := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * S_wit))
  set N : ℕ := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * B_wit))
  have hM0_pos : 0 < M0 := fixedMessageCount_pos _ _
  have hM1_pos : 0 < M1 := fixedMessageCount_pos _ _
  have h2S_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * S_wit) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg hn_pos.le S_wit_pos.le)
  have h2B_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * B_wit) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg hn_pos.le B_wit_pos.le)
  have hM0_le : (M0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R0_wit) :=
    fixedMessageCount_le_rpow n R0_wit_nonneg
  have hM1_le : (M1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R1_wit) :=
    fixedMessageCount_le_rpow n R1_wit_nonneg
  have hMS_ge : (2 : ℝ) ^ ((n : ℝ) * S_wit) ≤ (MS : ℝ) := Nat.le_ceil _
  have hMS_pos : 0 < MS := by
    have : (1 : ℝ) ≤ (MS : ℝ) := le_trans h2S_ge1 hMS_ge
    exact_mod_cast (show (0 : ℝ) < (MS : ℝ) by linarith)
  have hMS_le : (MS : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * S_wit) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * S_wit))
    linarith
  have hN_ge : (2 : ℝ) ^ ((n : ℝ) * B_wit) ≤ (N : ℝ) := Nat.le_ceil _
  have hN_le : (N : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * B_wit) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * B_wit))
    linarith
  have hN_big_n : 12000001 ≤ N := by
    have h1 := hNb n hn_b
    have h2 : (12000001 : ℝ) ≤ (N : ℝ) := le_trans h1 hN_ge
    exact_mod_cast h2
  -- Injection `ι : Fin M1 ↪ Fin MS × Fin MS` since `M1 ≤ MS * MS`
  have hM1_le_MS2 : M1 ≤ MS * MS := by
    have h1 : (M1 : ℝ) ≤ (MS : ℝ) * (MS : ℝ) := by
      calc (M1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R1_wit) := hM1_le
        _ = (2 : ℝ) ^ ((n : ℝ) * S_wit) * (2 : ℝ) ^ ((n : ℝ) * S_wit) := by
            rw [← Real.rpow_add (by norm_num), R1_wit_eq]; congr 1; ring
        _ ≤ (MS : ℝ) * (MS : ℝ) := mul_le_mul hMS_ge hMS_ge (by positivity) (by positivity)
    exact_mod_cast h1
  let ι : Fin M1 ↪ Fin MS × Fin MS :=
    (Fin.castLEEmb hM1_le_MS2).trans finProdFinEquiv.symm.toEmbedding
  -- Check `(N - 1) * pMatch n ≤ 1`
  have hNp : ((N - 1 : ℕ) : ℝ) * pMatch n ≤ 1 := by
    have hN1_le : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N 1)
    have hd1 := hN1 n hn_1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd1
    calc ((N - 1 : ℕ) : ℝ) * pMatch n
      _ ≤ (N : ℝ) * pMatch n := mul_le_mul_of_nonneg_right hN1_le (pMatch_pos hn20).le
      _ ≤ (2 * (2 : ℝ) ^ ((n : ℝ) * B_wit)) *
            (((n + 1 : ℝ) ^ 4) * (2 : ℝ) ^ (-((n : ℝ) * (I23_star - δ)))) :=
          mul_le_mul hN_le hpM_le (pMatch_pos hn20).le (by positivity)
      _ = 2 * (((n + 1 : ℝ) ^ 4) * (2 : ℝ) ^ (-((n : ℝ) * (m1 - δ)))) := by
          have hpow : (2 : ℝ) ^ ((n : ℝ) * B_wit) * (2 : ℝ) ^ (-((n : ℝ) * (I23_star - δ))) =
              (2 : ℝ) ^ (-((n : ℝ) * (m1 - δ))) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp [m1]; ring
          rw [← hpow]; ring
      _ ≤ 2 * (1 / 2) := by linarith
      _ = 1 := by norm_num
  -- Bound the expected average error over `(C, τ)` by `ε`!
  have := nonempty_Ω1 hn20; have := nonempty_Ω2 hn20; have := nonempty_Ω3 hn20
  have hbound_each : ∀ (m0 : Fin M0) (m1 : Fin M1),
      finAvg (fun C : Codebook n M0 MS MS N N =>
        ∑ τ : TieTable M0 MS MS N N, tableLaw C τ *
          ∑ y : Fin n → Fin 4 × Fin 2 × Fin 2,
            if dec1Of hM0_pos hM1_pos C τ ι (fun i => (y i).1) ≠ (m0, m1) ∨
               dec2Of hM0_pos C (fun i => (y i).2.1) ≠ m0 ∨
               dec3Of hM0_pos C (fun i => (y i).2.2) ≠ m0
            then (W_eb.block n).transition (encOf C τ ι m0 m1) y else 0) ≤ ε := by
    intro m0 m1
    have hmain := expected_msg_err_le hn80 hM0_pos hM1_pos hMS_pos hMS_pos hN_big_n hNp hδ ι m0 m1
    -- Bound each of the 9 terms by `ε / 10`!
    have ht1 : 1 / ((N : ℝ) * (N : ℝ) * pMatch n) ≤ ε / 10 := by
      have hd2 := hN2 n hn_2; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd2
      have hden : ((n + 1 : ℝ) ^ 4)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * (m2 - δ)) ≤ (N : ℝ) * (N : ℝ) * pMatch n := by
        calc ((n + 1 : ℝ) ^ 4)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * (m2 - δ))
          _ = (2 : ℝ) ^ ((n : ℝ) * B_wit) * (2 : ℝ) ^ ((n : ℝ) * B_wit) *
                (((n + 1 : ℝ) ^ 4)⁻¹ * (2 : ℝ) ^ (-((n : ℝ) * (I23_star + δ)))) := by
              have hpow : (2 : ℝ) ^ ((n : ℝ) * B_wit) * (2 : ℝ) ^ ((n : ℝ) * B_wit) *
                  (2 : ℝ) ^ (-((n : ℝ) * (I23_star + δ))) = (2 : ℝ) ^ ((n : ℝ) * (m2 - δ)) := by
                rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
                congr 1; dsimp [m2]; ring
              rw [← hpow]; ring
          _ ≤ (N : ℝ) * (N : ℝ) * pMatch n :=
              mul_le_mul (mul_le_mul hN_ge hN_ge (by positivity) (by positivity)) hpM_ge (by positivity) (by positivity)
      calc 1 / ((N : ℝ) * (N : ℝ) * pMatch n)
        _ ≤ 1 / (((n + 1 : ℝ) ^ 4)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * (m2 - δ))) :=
            one_div_le_one_div_of_le (by positivity) hden
        _ = ((n + 1 : ℝ) ^ 4) * (2 : ℝ) ^ (-((n : ℝ) * (m2 - δ))) := by
            rw [div_mul_eq_div_div, div_inv_eq_mul, one_mul, Real.rpow_neg (by norm_num), div_eq_mul_inv]
        _ ≤ ε / 10 := hd2.le
    have ht2 : ((M0 : ℝ) * (MS : ℝ) * (N : ℝ)) / (Nat.choose n (7 * (n / 20)) : ℝ) ≤ ε / 10 := by
      have hd3 := hN3 n hn_3; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd3
      have hnum : (M0 : ℝ) * (MS : ℝ) * (N : ℝ) ≤ 4 * (2 : ℝ) ^ ((n : ℝ) * (R0_wit + T_wit)) := by
        calc (M0 : ℝ) * (MS : ℝ) * (N : ℝ)
          _ ≤ (2 : ℝ) ^ ((n : ℝ) * R0_wit) * (2 * (2 : ℝ) ^ ((n : ℝ) * S_wit)) *
                (2 * (2 : ℝ) ^ ((n : ℝ) * B_wit)) :=
              mul_le_mul (mul_le_mul hM0_le hMS_le (by positivity) (by positivity)) hN_le (by positivity) (by positivity)
          _ = 4 * (2 : ℝ) ^ ((n : ℝ) * (R0_wit + T_wit)) := by
              have hpow : (2 : ℝ) ^ ((n : ℝ) * R0_wit) * (2 : ℝ) ^ ((n : ℝ) * S_wit) * (2 : ℝ) ^ ((n : ℝ) * B_wit) =
                  (2 : ℝ) ^ ((n : ℝ) * (R0_wit + T_wit)) := by
                rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; unfold T_wit; ring
              rw [← hpow]; ring
      calc ((M0 : ℝ) * (MS : ℝ) * (N : ℝ)) / (Nat.choose n (7 * (n / 20)) : ℝ)
        _ = ((M0 : ℝ) * (MS : ℝ) * (N : ℝ)) * (1 / (Nat.choose n (7 * (n / 20)) : ℝ)) := by ring
        _ ≤ (4 * (2 : ℝ) ^ ((n : ℝ) * (R0_wit + T_wit))) *
              (((n + 1 : ℝ) ^ 2) * (2 : ℝ) ^ (-((n : ℝ) * (I2_star - δ)))) :=
            mul_le_mul hnum hch_le (by positivity) (by positivity)
        _ = 4 * (((n + 1 : ℝ) ^ 2) * (2 : ℝ) ^ (-((n : ℝ) * (m3 - δ)))) := by
            have hpow : (2 : ℝ) ^ ((n : ℝ) * (R0_wit + T_wit)) * (2 : ℝ) ^ (-((n : ℝ) * (I2_star - δ))) =
                (2 : ℝ) ^ (-((n : ℝ) * (m3 - δ))) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp [m3]; ring
            rw [← hpow]; ring
        _ ≤ 4 * (ε / 80) := by linarith only [hd3]
        _ ≤ ε / 10 := by linarith only [hε]
    have ht4 : 64 / ((n : ℝ) * δ ^ 2) ≤ ε / 10 := by
      have hge : N_cheb ≤ n := hn_cheb
      have hgt : 640 / (ε * δ ^ 2) < (n : ℝ) := by
        have h1 : 640 / (ε * δ ^ 2) ≤ (Nat.ceil (640 / (ε * δ ^ 2)) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (640 / (ε * δ ^ 2)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hge
        linarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hmul := (div_lt_iff₀ (by positivity : 0 < ε * δ ^ 2)).mp hgt
      linarith
    have ht5 : (M0 : ℝ) * (MS : ℝ) * (MS : ℝ) * 24 * ((n + 1 : ℝ) ^ 3) *
        (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HX_n n - δ))) ≤ ε / 10 := by
      have hd4 := hN4 n hn_4; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd4
      have hnum : (M0 : ℝ) * (MS : ℝ) * (MS : ℝ) ≤ 4 * (2 : ℝ) ^ ((n : ℝ) * (R0_wit + R1_wit)) := by
        calc (M0 : ℝ) * (MS : ℝ) * (MS : ℝ)
          _ ≤ (2 : ℝ) ^ ((n : ℝ) * R0_wit) * (2 * (2 : ℝ) ^ ((n : ℝ) * S_wit)) *
                (2 * (2 : ℝ) ^ ((n : ℝ) * S_wit)) :=
              mul_le_mul (mul_le_mul hM0_le hMS_le (by positivity) (by positivity)) hMS_le (by positivity) (by positivity)
          _ = 4 * (2 : ℝ) ^ ((n : ℝ) * (R0_wit + R1_wit)) := by
              have hpow : (2 : ℝ) ^ ((n : ℝ) * R0_wit) * (2 : ℝ) ^ ((n : ℝ) * S_wit) * (2 : ℝ) ^ ((n : ℝ) * S_wit) =
                  (2 : ℝ) ^ ((n : ℝ) * (R0_wit + R1_wit)) := by
                rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; rw [R1_wit_eq]; ring
              rw [← hpow]; ring
      have hexp : (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HX_n n - δ))) ≤
          (2 : ℝ) ^ (-((n : ℝ) * (K_star - 2 * δ))) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hK : K_star - 2 * δ ≤ (15 / 16 : ℝ) * HX_n n - δ := by
          unfold K_star
          linarith only [hHX, hδ]
        exact neg_le_neg (mul_le_mul_of_nonneg_left hK hn_pos.le)
      calc _ ≤ (4 * (2 : ℝ) ^ ((n : ℝ) * (R0_wit + R1_wit))) * 24 * ((n + 1 : ℝ) ^ 3) *
              (2 : ℝ) ^ (-((n : ℝ) * (K_star - 2 * δ))) := by
            have h1 := mul_le_mul hnum hexp (by positivity) (by positivity)
            have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 24 * ((n + 1 : ℝ) ^ 3))
            linarith
        _ = 96 * (((n + 1 : ℝ) ^ 3) * (2 : ℝ) ^ (-((n : ℝ) * (m4 - 2 * δ)))) := by
            have hpow : (2 : ℝ) ^ ((n : ℝ) * (R0_wit + R1_wit)) * (2 : ℝ) ^ (-((n : ℝ) * (K_star - 2 * δ))) =
                (2 : ℝ) ^ (-((n : ℝ) * (m4 - 2 * δ))) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp [m4]; ring
            rw [← hpow]; ring
        _ ≤ 96 * (ε / 1000) := by linarith only [hd4]
        _ ≤ ε / 10 := by linarith only [hε]
    have ht67 : (MS : ℝ) * (MS : ℝ) * 24 * ((n + 1 : ℝ) ^ 6) *
          (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HXgU1_n n - δ))) +
        ((MS : ℝ) + (MS : ℝ)) * 528 * ((n + 1 : ℝ) ^ 6) *
          (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HXgU1_n n - δ))) ≤ 2 * (ε / 10) := by
      have hd5 := hN5 n hn_5; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd5
      have hnum : (MS : ℝ) * (MS : ℝ) * 24 + ((MS : ℝ) + (MS : ℝ)) * 528 ≤
          2208 * (2 : ℝ) ^ ((n : ℝ) * R1_wit) := by
        have hMS2 : (MS : ℝ) * (MS : ℝ) ≤ 4 * (2 : ℝ) ^ ((n : ℝ) * R1_wit) := by
          calc (MS : ℝ) * (MS : ℝ) ≤ (2 * (2 : ℝ) ^ ((n : ℝ) * S_wit)) * (2 * (2 : ℝ) ^ ((n : ℝ) * S_wit)) :=
                mul_le_mul hMS_le hMS_le (by positivity) (by positivity)
            _ = 4 * (2 : ℝ) ^ ((n : ℝ) * R1_wit) := by
                have hpow : (2 : ℝ) ^ ((n : ℝ) * S_wit) * (2 : ℝ) ^ ((n : ℝ) * S_wit) = (2 : ℝ) ^ ((n : ℝ) * R1_wit) := by
                  rw [← Real.rpow_add (by norm_num), R1_wit_eq]; congr 1; ring
                rw [← hpow]; ring
        have hMS1 : (MS : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R1_wit) := by
          have hS_le : (2 : ℝ) ^ ((n : ℝ) * S_wit) ≤ (2 : ℝ) ^ ((n : ℝ) * R1_wit) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hSR : S_wit ≤ R1_wit := by rw [R1_wit_eq]; linarith [S_wit_pos]
            exact mul_le_mul_of_nonneg_left hSR hn_pos.le
          linarith
        linarith
      have hexp : (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HXgU1_n n - δ))) ≤
          (2 : ℝ) ^ (-((n : ℝ) * (L1_star - 2 * δ))) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hL1 : L1_star - 2 * δ ≤ (15 / 16 : ℝ) * HXgU1_n n - δ := by
          unfold L1_star
          linarith only [hHXgU1, hδ]
        exact neg_le_neg (mul_le_mul_of_nonneg_left hL1 hn_pos.le)
      calc _ = ((MS : ℝ) * (MS : ℝ) * 24 + ((MS : ℝ) + (MS : ℝ)) * 528) *
              (((n + 1 : ℝ) ^ 6) * (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HXgU1_n n - δ)))) := by ring
        _ ≤ (2208 * (2 : ℝ) ^ ((n : ℝ) * R1_wit)) *
              (((n + 1 : ℝ) ^ 6) * (2 : ℝ) ^ (-((n : ℝ) * (L1_star - 2 * δ)))) :=
            mul_le_mul hnum (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity) (by positivity)
        _ = 2208 * (((n + 1 : ℝ) ^ 6) * (2 : ℝ) ^ (-((n : ℝ) * (m5 - 2 * δ)))) := by
            have hpow : (2 : ℝ) ^ ((n : ℝ) * R1_wit) * (2 : ℝ) ^ (-((n : ℝ) * (L1_star - 2 * δ))) =
                (2 : ℝ) ^ (-((n : ℝ) * (m5 - 2 * δ))) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp [m5]; ring
            rw [← hpow]; ring
        _ ≤ 2208 * (ε / 30000) := by linarith only [hd5]
        _ ≤ 2 * (ε / 10) := by linarith only [hε]
    have ht8 : ((MS : ℝ) / (N : ℝ)) * 528 * ((n + 1 : ℝ) ^ 4) *
        (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HU3gU12_n n - δ))) ≤ ε / 10 := by
      have hd6 := hN6 n hn_6; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd6
      have hrat : (MS : ℝ) / (N : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * (S_wit - B_wit)) := by
        calc (MS : ℝ) / (N : ℝ)
          _ ≤ (2 * (2 : ℝ) ^ ((n : ℝ) * S_wit)) / ((2 : ℝ) ^ ((n : ℝ) * B_wit)) :=
              div_le_div₀ (by positivity) hMS_le (by positivity) hN_ge
          _ = 2 * (2 : ℝ) ^ ((n : ℝ) * (S_wit - B_wit)) := by
              rw [mul_div_assoc, ← Real.rpow_sub (by norm_num)]; congr 2; ring
      have hexp : (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HU3gU12_n n - δ))) ≤
          (2 : ℝ) ^ (-((n : ℝ) * (L2_star - 2 * δ))) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hL2 : L2_star - 2 * δ ≤ (15 / 16 : ℝ) * HU3gU12_n n - δ := by
          unfold L2_star
          linarith only [hHU3, hδ]
        exact neg_le_neg (mul_le_mul_of_nonneg_left hL2 hn_pos.le)
      calc _ ≤ (2 * (2 : ℝ) ^ ((n : ℝ) * (S_wit - B_wit))) * 528 * ((n + 1 : ℝ) ^ 4) *
              (2 : ℝ) ^ (-((n : ℝ) * (L2_star - 2 * δ))) := by
            have h1 := mul_le_mul hrat hexp (by positivity) (by positivity)
            have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 528 * ((n + 1 : ℝ) ^ 4))
            linarith
        _ = 1056 * (((n + 1 : ℝ) ^ 4) * (2 : ℝ) ^ (-((n : ℝ) * (m6 - 2 * δ)))) := by
            have hpow : (2 : ℝ) ^ ((n : ℝ) * (S_wit - B_wit)) * (2 : ℝ) ^ (-((n : ℝ) * (L2_star - 2 * δ))) =
                (2 : ℝ) ^ (-((n : ℝ) * (m6 - 2 * δ))) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp [m6]; ring
            rw [← hpow]; ring
        _ ≤ 1056 * (ε / 30000) := by linarith only [hd6]
        _ ≤ ε / 10 := by linarith only [hε]
    have ht9 : ((MS : ℝ) / (N : ℝ)) * 528 * ((n + 1 : ℝ) ^ 4) *
        (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HU2gU13_n n - δ))) ≤ ε / 10 := by
      have hd6 := hN6 n hn_6; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd6
      have hrat : (MS : ℝ) / (N : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * (S_wit - B_wit)) := by
        calc (MS : ℝ) / (N : ℝ)
          _ ≤ (2 * (2 : ℝ) ^ ((n : ℝ) * S_wit)) / ((2 : ℝ) ^ ((n : ℝ) * B_wit)) :=
              div_le_div₀ (by positivity) hMS_le (by positivity) hN_ge
          _ = 2 * (2 : ℝ) ^ ((n : ℝ) * (S_wit - B_wit)) := by
              rw [mul_div_assoc, ← Real.rpow_sub (by norm_num)]; congr 2; ring
      have hexp : (2 : ℝ) ^ (-((n : ℝ) * ((15 / 16 : ℝ) * HU2gU13_n n - δ))) ≤
          (2 : ℝ) ^ (-((n : ℝ) * (L2_star - 2 * δ))) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hL2 : L2_star - 2 * δ ≤ (15 / 16 : ℝ) * HU2gU13_n n - δ := by
          unfold L2_star
          linarith only [hHU2, hδ]
        exact neg_le_neg (mul_le_mul_of_nonneg_left hL2 hn_pos.le)
      calc _ ≤ (2 * (2 : ℝ) ^ ((n : ℝ) * (S_wit - B_wit))) * 528 * ((n + 1 : ℝ) ^ 4) *
              (2 : ℝ) ^ (-((n : ℝ) * (L2_star - 2 * δ))) := by
            have h1 := mul_le_mul hrat hexp (by positivity) (by positivity)
            have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 528 * ((n + 1 : ℝ) ^ 4))
            linarith
        _ = 1056 * (((n + 1 : ℝ) ^ 4) * (2 : ℝ) ^ (-((n : ℝ) * (m6 - 2 * δ)))) := by
            have hpow : (2 : ℝ) ^ ((n : ℝ) * (S_wit - B_wit)) * (2 : ℝ) ^ (-((n : ℝ) * (L2_star - 2 * δ))) =
                (2 : ℝ) ^ (-((n : ℝ) * (m6 - 2 * δ))) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp [m6]; ring
            rw [← hpow]; ring
        _ ≤ 1056 * (ε / 30000) := by linarith only [hd6]
        _ ≤ ε / 10 := by linarith only [hε]
    linarith only [hmain, ht1, ht2, ht4, ht5, ht67, ht8, ht9, hε]
  exact exists_code_of_expected_msg_err_le hn20 hM0_pos hM1_pos ε ι hbound_each

end

end InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport
