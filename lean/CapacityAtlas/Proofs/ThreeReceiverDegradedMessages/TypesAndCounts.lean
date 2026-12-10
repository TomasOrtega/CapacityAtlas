/-
Copyright 2026 the agentic-information-theory contributors
SPDX-License-Identifier: Apache-2.0

Adapted from gokhanmergen/agentic-information-theory at 9ccdd654b096ee8e245964f1b67731eaf3e7b42b.
Upstream file: lean/InfoTheory/Solutions/DegradedMessageSetsBcThreeReceiversSupport/TypesAndCounts.lean.
Uses the shared finite law and type-class estimates.
-/

import CapacityAtlas.Proofs.ThreeReceiverDegradedMessages.LogBounds
import CapacityAtlas.Proofs.ThreeReceiverDegradedMessages.CoveringLemmas
import CapacityAtlasForMathlib.InformationTheory.FiniteInformation.TypeClasses

/-!
# Explicit Constant-Composition Type Classes, Exact Counts, and Asymptotic Exponents

For any blocklength `n ≥ 20`, let `k = n / 20 ≥ 1` and `r = n % 20 < 20` (`20 * k + r = n`).
We define the exact-count constant-composition spaces matching the witness 6-atom law `P*`:
- `Ω1 n`: subsets `I₁ ⊆ Fin n` of size `10 * k` (with `I₀ = univ \ I₁` of size `10 * k + r`).
- `Ω2 n`: pairs `(A₀, A₁)` with `A₀ ⊆ Fin (10*k+r)` (`|A₀| = 6*k`) and `A₁ ⊆ Fin (10*k)` (`|A₁| = k`).
- `Ω3 n`: pairs `(B₀, B₁)` with `B₀ ⊆ Fin (10*k+r)` (`|B₀| = k`) and `B₁ ⊆ Fin (10*k)` (`|B₁| = 6*k`).
- `matchRel n ω2 ω3`: `Disjoint ω2.1.1 ω3.1.1 ∧ Disjoint ω2.2.1 ω3.2.1`.

Provides:
1. Exact cardinalities `card_Ω1`, `card_Ω2`, `card_Ω3` and exact biregular degrees `d2 n`, `d3 n`.
2. Sequence decoding maps `seqU2`, `seqU3`, `seqX`, injectivity, and exact marginal uniformity
   (`rec2_collision_prob`, `rec3_collision_prob`, `event1_marginal_prob_le`).
3. Generic type-class erasure completion lemma (`typeClass_erasure_completions_le`) and its
   four specializations (`event1_completion_le`, `event2_completion_le`, `event3b_completion_le`,
   `event4b_completion_le`), together with the corresponding Chebyshev erasure concentration bounds.
4. Asymptotic convergence of all `P_n` entropies and `pMatch n` to the exact `P*` values
   (`asymptotic_type_bounds`).
-/

open scoped BigOperators Nat
open CapacityAtlas CapacityAtlas.MethodOfTypes CapacityAtlas.FiniteInformation Filter Topology

namespace InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport

noncomputable section

/-! ### 1. Canonical Fixed-Cardinality Spaces `Ω1`, `Ω2`, `Ω3` and `matchRel` -/

/-- Index subsets `I₁ ⊆ Fin n` of size `10 * (n / 20)`. -/
abbrev Ω1 (n : ℕ) := { s : Finset (Fin n) // s.card = 10 * (n / 20) }

/-- Conditional `U₂`-type codewords on `(I₀, I₁)` (sizes `6*k` on `I₀`, `k` on `I₁`). -/
abbrev Ω2 (n : ℕ) :=
  { s : Finset (Fin (10 * (n / 20) + n % 20)) // s.card = 6 * (n / 20) } ×
  { s : Finset (Fin (10 * (n / 20))) // s.card = n / 20 }

/-- Conditional `U₃`-type codewords on `(I₀, I₁)` (sizes `k` on `I₀`, `6*k` on `I₁`). -/
abbrev Ω3 (n : ℕ) :=
  { s : Finset (Fin (10 * (n / 20) + n % 20)) // s.card = n / 20 } ×
  { s : Finset (Fin (10 * (n / 20))) // s.card = 6 * (n / 20) }

/-- Matching relation `(U₁, U₂, U₃) ∈ T_{P_n}`: `U₂` and `U₃` have disjoint supports on both blocks. -/
def matchRel (n : ℕ) (ω2 : Ω2 n) (ω3 : Ω3 n) : Prop :=
  Disjoint ω2.1.1 ω3.1.1 ∧ Disjoint ω2.2.1 ω3.2.1

instance (n : ℕ) : DecidableRel (matchRel n) := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Exact degree of every `ω2 : Ω2 n` in `matchRel n`. -/
def d3 (n : ℕ) : ℕ :=
  Nat.choose (4 * (n / 20) + n % 20) (n / 20) * Nat.choose (9 * (n / 20)) (6 * (n / 20))

/-- Exact degree of every `ω3 : Ω3 n` in `matchRel n`. -/
def d2 (n : ℕ) : ℕ :=
  Nat.choose (9 * (n / 20) + n % 20) (6 * (n / 20)) * Nat.choose (4 * (n / 20)) (n / 20)

private lemma card_subtype_card_eq {m a : ℕ} :
    Fintype.card { s : Finset (Fin m) // s.card = a } = Nat.choose m a := by
  have heq : Finset.univ.filter (fun s : Finset (Fin m) => s.card = a) =
      (Finset.univ : Finset (Fin m)).powersetCard a := by
    ext s; simp [Finset.mem_powersetCard]
  rw [Fintype.card_subtype, heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_disjoint_subtype {m a b : ℕ} (s : Finset (Fin m)) (hs : s.card = a) :
    (Finset.univ.filter (fun t : { t : Finset (Fin m) // t.card = b } => Disjoint s t.1)).card =
      Nat.choose (m - a) b := by
  have hbij : (Finset.univ.filter (fun t : { t : Finset (Fin m) // t.card = b } => Disjoint s t.1)).card =
      ((Finset.univ \ s).powersetCard b).card := by
    refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
    · intro t ht
      have hdisj : Disjoint s t.1 := (Finset.mem_filter.mp ht).2
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxs =>
        Finset.disjoint_left.mp hdisj hxs hx⟩, t.2⟩
    · intro t₁ _ t₂ _ h; exact Subtype.ext h
    · intro u hu
      rw [Finset.mem_powersetCard] at hu
      refine ⟨⟨u, hu.2⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Finset.disjoint_left]
      intro x hxs hxu
      exact (Finset.mem_sdiff.mp (hu.1 hxu)).2 hxs
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Fintype.card_fin, hs]

@[capacity_api]
lemma card_Ω1 (n : ℕ) : Fintype.card (Ω1 n) = Nat.choose n (10 * (n / 20)) := card_subtype_card_eq

@[capacity_api]
lemma card_Ω2 (n : ℕ) :
    Fintype.card (Ω2 n) =
      Nat.choose (10 * (n / 20) + n % 20) (6 * (n / 20)) *
      Nat.choose (10 * (n / 20)) (n / 20) := by
  rw [Fintype.card_prod, card_subtype_card_eq, card_subtype_card_eq]

@[capacity_api]
lemma card_Ω3 (n : ℕ) :
    Fintype.card (Ω3 n) =
      Nat.choose (10 * (n / 20) + n % 20) (n / 20) *
      Nat.choose (10 * (n / 20)) (6 * (n / 20)) := by
  rw [Fintype.card_prod, card_subtype_card_eq, card_subtype_card_eq]

@[capacity_api]
lemma nonempty_Ω1 {n : ℕ} (hn : 20 ≤ n) : Nonempty (Ω1 n) := by
  rw [← Fintype.card_pos_iff, card_Ω1]
  exact Nat.choose_pos (by omega)

@[capacity_api]
lemma nonempty_Ω2 {n : ℕ} (hn : 20 ≤ n) : Nonempty (Ω2 n) := by
  rw [← Fintype.card_pos_iff, card_Ω2]
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

@[capacity_api]
lemma nonempty_Ω3 {n : ℕ} (hn : 20 ≤ n) : Nonempty (Ω3 n) := by
  rw [← Fintype.card_pos_iff, card_Ω3]
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

@[capacity_api]
lemma d3_pos {n : ℕ} (hn : 20 ≤ n) : 0 < d3 n := by
  unfold d3
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

@[capacity_api]
lemma d2_pos {n : ℕ} (hn : 20 ≤ n) : 0 < d2 n := by
  unfold d2
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

@[capacity_api]
lemma matchRel_deg_right (n : ℕ) (ω2 : Ω2 n) :
    (Finset.univ.filter (fun ω3 : Ω3 n => matchRel n ω2 ω3)).card = d3 n := by
  have hprod : Finset.univ.filter (fun ω3 : Ω3 n => matchRel n ω2 ω3) =
      (Finset.univ.filter (fun t => Disjoint ω2.1.1 t.1)) ×ˢ
      (Finset.univ.filter (fun t => Disjoint ω2.2.1 t.1)) := by
    ext ⟨t1, t2⟩
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp [matchRel]
  rw [hprod, Finset.card_product, card_disjoint_subtype ω2.1.1 ω2.1.2,
    card_disjoint_subtype ω2.2.1 ω2.2.2]
  unfold d3
  congr 2 <;> omega

@[capacity_api]
lemma matchRel_deg_left (n : ℕ) (ω3 : Ω3 n) :
    (Finset.univ.filter (fun ω2 : Ω2 n => matchRel n ω2 ω3)).card = d2 n := by
  have hprod : Finset.univ.filter (fun ω2 : Ω2 n => matchRel n ω2 ω3) =
      (Finset.univ.filter (fun t => Disjoint ω3.1.1 t.1)) ×ˢ
      (Finset.univ.filter (fun t => Disjoint ω3.2.1 t.1)) := by
    ext ⟨t1, t2⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, matchRel, disjoint_comm]
  rw [hprod, Finset.card_product, card_disjoint_subtype ω3.1.1 ω3.1.2,
    card_disjoint_subtype ω3.2.1 ω3.2.2]
  unfold d2
  congr 2 <;> omega

/-- Exact constant-composition matching probability `p_n = d3 n / |Ω3 n| = d2 n / |Ω2 n|`. -/
def pMatch (n : ℕ) : ℝ := (d3 n : ℝ) / (Fintype.card (Ω3 n) : ℝ)

@[capacity_api]
lemma pMatch_eq_left {n : ℕ} (hn : 20 ≤ n) :
    pMatch n = (d2 n : ℝ) / (Fintype.card (Ω2 n) : ℝ) := by
  haveI := nonempty_Ω2 hn
  haveI := nonempty_Ω3 hn
  exact biregular_ratio_eq (matchRel n) (matchRel_deg_right n) (matchRel_deg_left n)

@[capacity_api]
lemma pMatch_pos {n : ℕ} (hn : 20 ≤ n) : 0 < pMatch n := by
  haveI := nonempty_Ω3 hn
  exact div_pos (Nat.cast_pos.mpr (d3_pos hn)) (Nat.cast_pos.mpr Fintype.card_pos)

/-! ### 2. Decoding Maps `seqU2`, `seqU3`, `seqX` and Exact Marginal Uniformity -/

/-- Order isomorphism `Fin (10*k + r) ≃ { i : Fin n // i ∉ u1.1 }`. -/
def block0Equiv {n : ℕ} (u1 : Ω1 n) : Fin (10 * (n / 20) + n % 20) ≃ { i : Fin n // i ∉ u1.1 } :=
  let hcard : (Finset.univ \ u1.1).card = 10 * (n / 20) + n % 20 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, u1.2]; omega
  ((Finset.univ \ u1.1).orderIsoOfFin hcard).toEquiv.trans
    { toFun := fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
      invFun := fun x => ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Order isomorphism `Fin (10*k) ≃ { i : Fin n // i ∈ u1.1 }`. -/
def block1Equiv {n : ℕ} (u1 : Ω1 n) : Fin (10 * (n / 20)) ≃ { i : Fin n // i ∈ u1.1 } :=
  (u1.1.orderIsoOfFin u1.2).toEquiv

/-- Decode `(u1, ω2)` to a binary sequence `Fin n → Bool`. -/
def seqU2 {n : ℕ} (u1 : Ω1 n) (ω2 : Ω2 n) : Fin n → Bool := fun i =>
  if h : i ∈ u1.1 then decide ((block1Equiv u1).symm ⟨i, h⟩ ∈ ω2.2.1)
  else decide ((block0Equiv u1).symm ⟨i, h⟩ ∈ ω2.1.1)

/-- Decode `(u1, ω3)` to a binary sequence `Fin n → Bool`. -/
def seqU3 {n : ℕ} (u1 : Ω1 n) (ω3 : Ω3 n) : Fin n → Bool := fun i =>
  if h : i ∈ u1.1 then decide ((block1Equiv u1).symm ⟨i, h⟩ ∈ ω3.2.1)
  else decide ((block0Equiv u1).symm ⟨i, h⟩ ∈ ω3.1.1)

/-- Decode `(u1, ω2, ω3)` to a channel input codeword `Fin n → Fin 3`. -/
def seqX {n : ℕ} (u1 : Ω1 n) (ω2 : Ω2 n) (ω3 : Ω3 n) : Fin n → Fin 3 :=
  fun i => fX (seqU2 u1 ω2 i) (seqU3 u1 ω3 i)

@[capacity_api]
lemma seqU2_seqU3_not_both_true {n : ℕ} (u1 : Ω1 n) {ω2 : Ω2 n} {ω3 : Ω3 n}
    (hm : matchRel n ω2 ω3) (i : Fin n) :
    ¬ (seqU2 u1 ω2 i = true ∧ seqU3 u1 ω3 i = true) := by
  unfold seqU2 seqU3
  by_cases h : i ∈ u1.1
  · simp only [h, ↓reduceDIte, decide_eq_true_eq]
    exact fun ⟨h2, h3⟩ => Finset.disjoint_left.mp hm.2 h2 h3
  · simp only [h, ↓reduceDIte, decide_eq_true_eq]
    exact fun ⟨h2, h3⟩ => Finset.disjoint_left.mp hm.1 h2 h3

@[capacity_api]
lemma f2_seqX {n : ℕ} (u1 : Ω1 n) {ω2 : Ω2 n} {ω3 : Ω3 n}
    (hm : matchRel n ω2 ω3) (i : Fin n) :
    f2 (seqX u1 ω2 ω3 i) = if seqU2 u1 ω2 i then 1 else 0 :=
  f2_fX (seqU2_seqU3_not_both_true u1 hm i)

@[capacity_api]
lemma f3_seqX {n : ℕ} (u1 : Ω1 n) {ω2 : Ω2 n} {ω3 : Ω3 n}
    (hm : matchRel n ω2 ω3) (i : Fin n) :
    f3 (seqX u1 ω2 ω3 i) = if seqU3 u1 ω3 i then 1 else 0 :=
  f3_fX (seqU2_seqU3_not_both_true u1 hm i)

@[capacity_api]
lemma seqU2_injective {n : ℕ} (u1 : Ω1 n) : Function.Injective (seqU2 u1) := by
  intro ω2 ω2' heq
  apply Prod.ext <;> apply Subtype.ext <;> ext j
  · have hi := congrFun heq (block0Equiv u1 j).1
    have hnot : (block0Equiv u1 j).1 ∉ u1.1 := (block0Equiv u1 j).2
    simpa [seqU2, hnot] using hi
  · have hi := congrFun heq (block1Equiv u1 j).1
    have hmem : (block1Equiv u1 j).1 ∈ u1.1 := (block1Equiv u1 j).2
    simpa [seqU2, hmem] using hi

@[capacity_api]
lemma seqU3_injective {n : ℕ} (u1 : Ω1 n) : Function.Injective (seqU3 u1) := by
  intro ω3 ω3' heq
  apply Prod.ext <;> apply Subtype.ext <;> ext j
  · have hi := congrFun heq (block0Equiv u1 j).1
    have hnot : (block0Equiv u1 j).1 ∉ u1.1 := (block0Equiv u1 j).2
    simpa [seqU3, hnot] using hi
  · have hi := congrFun heq (block1Equiv u1 j).1
    have hmem : (block1Equiv u1 j).1 ∈ u1.1 := (block1Equiv u1 j).2
    simpa [seqU3, hmem] using hi

@[capacity_api]
lemma seqU2_true_card {n : ℕ} (u1 : Ω1 n) (ω2 : Ω2 n) :
    (Finset.univ.filter (fun i : Fin n => seqU2 u1 ω2 i = true)).card = 7 * (n / 20) := by
  have hsplit : Finset.univ.filter (fun i : Fin n => seqU2 u1 ω2 i = true) =
      (Finset.univ.filter (fun i : Fin n => i ∈ u1.1 ∧ seqU2 u1 ω2 i = true)) ∪
      (Finset.univ.filter (fun i : Fin n => i ∉ u1.1 ∧ seqU2 u1 ω2 i = true)) := by
    ext i; by_cases h : i ∈ u1.1 <;> simp [h]
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin n => i ∈ u1.1 ∧ seqU2 u1 ω2 i = true))
      (Finset.univ.filter (fun i : Fin n => i ∉ u1.1 ∧ seqU2 u1 ω2 i = true)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hc1 : (Finset.univ.filter (fun i : Fin n => i ∈ u1.1 ∧ seqU2 u1 ω2 i = true)).card = n / 20 := by
    trans ω2.2.1.card
    · refine Finset.card_bij
        (fun i hi => (block1Equiv u1).symm ⟨i, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
      · intro i hi
        obtain ⟨hmem, hseq⟩ := (Finset.mem_filter.mp hi).2
        simpa [seqU2, hmem] using hseq
      · intro i₁ hi₁ i₂ hi₂ hEq
        have := congrArg (fun j => (block1Equiv u1 j).1) hEq
        simpa using this
      · intro j hj
        refine ⟨(block1Equiv u1 j).1, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(block1Equiv u1 j).2, by simp [seqU2, (block1Equiv u1 j).2, hj]⟩
    · exact ω2.2.2
  have hc0 : (Finset.univ.filter (fun i : Fin n => i ∉ u1.1 ∧ seqU2 u1 ω2 i = true)).card = 6 * (n / 20) := by
    trans ω2.1.1.card
    · refine Finset.card_bij
        (fun i hi => (block0Equiv u1).symm ⟨i, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
      · intro i hi
        obtain ⟨hnot, hseq⟩ := (Finset.mem_filter.mp hi).2
        simpa [seqU2, hnot] using hseq
      · intro i₁ hi₁ i₂ hi₂ hEq
        have := congrArg (fun j => (block0Equiv u1 j).1) hEq
        simpa using this
      · intro j hj
        refine ⟨(block0Equiv u1 j).1, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(block0Equiv u1 j).2, by simp [seqU2, (block0Equiv u1 j).2, hj]⟩
    · exact ω2.1.2
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hc1, hc0]
  omega

/-- Exact marginal collision probability for Receiver 2 (`seqU2` is uniform on weight-`7k` strings!). -/
@[capacity_api]
theorem rec2_collision_prob {n : ℕ} (hn : 20 ≤ n) (y2 : Fin n → Bool) :
    finAvg (fun p : Ω1 n × Ω2 n => if seqU2 p.1 p.2 = y2 then (1 : ℝ) else 0) ≤
      1 / (Nat.choose n (7 * (n / 20)) : ℝ) := by
  let S : Finset (Fin n) := Finset.univ.filter (fun i => y2 i = true)
  by_cases hS : S.card = 7 * (n / 20)
  · -- Count `(u1, ω2)` with `seqU2 u1 ω2 = y2`: `ω2` is unique given `u1`, and `u1` must satisfy
    -- `|(u1 ∩ S)| = k` (and `|(u1 \ S)| = 9k`). Count = `C(7k, k) * C(n - 7k, 9k)`.
    have hcnt : (Finset.univ.filter (fun p : Ω1 n × Ω2 n => seqU2 p.1 p.2 = y2)).card =
        Nat.choose (7 * (n / 20)) (n / 20) * Nat.choose (n - 7 * (n / 20)) (9 * (n / 20)) := by
      let T := S.powersetCard (n / 20) ×ˢ (Finset.univ \ S).powersetCard (9 * (n / 20))
      have hTcard : T.card =
          Nat.choose (7 * (n / 20)) (n / 20) * Nat.choose (n - 7 * (n / 20)) (9 * (n / 20)) := by
        rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS]
      rw [← hTcard]
      refine Finset.card_bij (fun p _ => (p.1.1 ∩ S, p.1.1 \ S)) ?_ ?_ ?_
      · intro ⟨u1, ω2⟩ hp
        have heq : seqU2 u1 ω2 = y2 := (Finset.mem_filter.mp hp).2
        have hinter_card : (u1.1 ∩ S).card = n / 20 := by
          trans ω2.2.1.card
          · refine Finset.card_bij (fun i hi => (block1Equiv u1).symm ⟨i, (Finset.mem_inter.mp hi).1⟩) ?_ ?_ ?_
            · intro i hi
              obtain ⟨hu, hs⟩ := Finset.mem_inter.mp hi
              have hy : y2 i = true := (Finset.mem_filter.mp hs).2
              rw [← heq] at hy; simpa [seqU2, hu] using hy
            · intro i₁ _ i₂ _ h; simpa using congrArg (fun j => (block1Equiv u1 j).1) h
            · intro j hj
              refine ⟨(block1Equiv u1 j).1, ?_, by simp⟩
              refine Finset.mem_inter.mpr ⟨(block1Equiv u1 j).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
              rw [← heq]; simp [seqU2, (block1Equiv u1 j).2, hj]
          · exact ω2.2.2
        have hsdiff_card : (u1.1 \ S).card = 9 * (n / 20) := by
          have hdisj : Disjoint (u1.1 ∩ S) (u1.1 \ S) :=
            Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
          have hunion : (u1.1 ∩ S) ∪ (u1.1 \ S) = u1.1 := by ext x; by_cases hx : x ∈ S <;> simp [hx]
          have hcard := congrArg Finset.card hunion
          rw [Finset.card_union_of_disjoint hdisj, hinter_card, u1.2] at hcard; omega
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
        exact ⟨⟨Finset.inter_subset_right, hinter_card⟩,
          ⟨fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩, hsdiff_card⟩⟩
      · intro ⟨u1, ω2⟩ h1 ⟨u1', ω2'⟩ h2 hEq
        have heq1 : seqU2 u1 ω2 = y2 := (Finset.mem_filter.mp h1).2
        have heq2 : seqU2 u1' ω2' = y2 := (Finset.mem_filter.mp h2).2
        have hu : u1 = u1' := by
          apply Subtype.ext
          have hu1 : (u1.1 ∩ S) ∪ (u1.1 \ S) = u1.1 := by ext x; by_cases hx : x ∈ S <;> simp [hx]
          have hu2 : (u1'.1 ∩ S) ∪ (u1'.1 \ S) = u1'.1 := by ext x; by_cases hx : x ∈ S <;> simp [hx]
          rw [← hu1, ← hu2, (Prod.mk.inj hEq).1, (Prod.mk.inj hEq).2]
        subst hu
        exact Prod.ext rfl (seqU2_injective u1 (heq1.trans heq2.symm))
      · intro ⟨A, B⟩ hAB
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hAB
        obtain ⟨⟨hAS, hAc⟩, ⟨hBS, hBc⟩⟩ := hAB
        have hdisjAB : Disjoint A B := by
          rw [Finset.disjoint_left]; intro x hxA hxB
          exact (Finset.mem_sdiff.mp (hBS hxB)).2 (hAS hxA)
        let u1 : Ω1 n := ⟨A ∪ B, by rw [Finset.card_union_of_disjoint hdisjAB, hAc, hBc]; omega⟩
        have h1_inter : u1.1 ∩ S = A := by
          ext x; simp only [u1, Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hxA | hxB, hxS⟩
            · exact hxA
            · exact absurd hxS (Finset.mem_sdiff.mp (hBS hxB)).2
          · intro hxA; exact ⟨Or.inl hxA, hAS hxA⟩
        have h1_sdiff : u1.1 \ S = B := by
          ext x; simp only [u1, Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hxA | hxB, hxS⟩
            · exact absurd (hAS hxA) hxS
            · exact hxB
          · intro hxB; exact ⟨Or.inr hxB, (Finset.mem_sdiff.mp (hBS hxB)).2⟩
        let A1 : Finset (Fin (10 * (n / 20))) :=
          Finset.univ.filter (fun j => (block1Equiv u1 j).1 ∈ S)
        let A0 : Finset (Fin (10 * (n / 20) + n % 20)) :=
          Finset.univ.filter (fun j => (block0Equiv u1 j).1 ∈ S)
        have hA1c : A1.card = n / 20 := by
          trans (u1.1 ∩ S).card
          · refine Finset.card_bij (fun j _ => (block1Equiv u1 j).1) ?_ ?_ ?_
            · intro j hj; exact Finset.mem_inter.mpr ⟨(block1Equiv u1 j).2, (Finset.mem_filter.mp hj).2⟩
            · intro j₁ _ j₂ _ h; exact (block1Equiv u1).injective (Subtype.ext h)
            · intro x hx
              refine ⟨(block1Equiv u1).symm ⟨x, (Finset.mem_inter.mp hx).1⟩, ?_, by simp⟩
              simp [A1, (Finset.mem_inter.mp hx).2]
          · rw [h1_inter, hAc]
        have hA0c : A0.card = 6 * (n / 20) := by
          have hSdiff : (S \ u1.1).card = 6 * (n / 20) := by
            have hdisj : Disjoint (u1.1 ∩ S) (S \ u1.1) := by
              rw [Finset.disjoint_left]; intro x hx1 hx2
              exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
            have hunion : (u1.1 ∩ S) ∪ (S \ u1.1) = S := by
              ext x; by_cases h : x ∈ u1.1 <;> simp [h]
            have hcard := congrArg Finset.card hunion
            rw [Finset.card_union_of_disjoint hdisj, h1_inter, hAc, hS] at hcard; omega
          rw [← hSdiff]
          refine Finset.card_bij (fun j _ => (block0Equiv u1 j).1) ?_ ?_ ?_
          · intro j hj; exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hj).2, (block0Equiv u1 j).2⟩
          · intro j₁ _ j₂ _ h; exact (block0Equiv u1).injective (Subtype.ext h)
          · intro x hx
            refine ⟨(block0Equiv u1).symm ⟨x, (Finset.mem_sdiff.mp hx).2⟩, ?_, by simp⟩
            simp [A0, (Finset.mem_sdiff.mp hx).1]
        refine ⟨(u1, (⟨A0, hA0c⟩, ⟨A1, hA1c⟩)), ?_, Prod.ext h1_inter h1_sdiff⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        funext i
        unfold seqU2
        by_cases hi : i ∈ u1.1
        · simp only [hi, ↓reduceDIte, A1, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.apply_symm_apply, S]
          cases h : y2 i <;> simp
        · simp only [hi, ↓reduceDIte, A0, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.apply_symm_apply, S]
          cases h : y2 i <;> simp
    -- Exact factorial identity: `C(n, 7k) * C(7k, k) * C(n - 7k, 9k) = |Ω1| * |Ω2|`
    have hnat_id :
        Nat.choose n (7 * (n / 20)) *
          (Nat.choose (7 * (n / 20)) (n / 20) * Nat.choose (n - 7 * (n / 20)) (9 * (n / 20))) =
        Fintype.card (Ω1 n) * Fintype.card (Ω2 n) := by
      rw [card_Ω1, card_Ω2]
      set k := n / 20; set r := n % 20
      have hn_eq : n = 20 * k + r := by omega
      have h1 := Nat.choose_mul_factorial_mul_factorial (show 7 * k ≤ n by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 7 * k by omega)
      have h3 := Nat.choose_mul_factorial_mul_factorial (show 9 * k ≤ n - 7 * k by omega)
      have h4 := Nat.choose_mul_factorial_mul_factorial (show 10 * k ≤ n by omega)
      have h5 := Nat.choose_mul_factorial_mul_factorial (show 6 * k ≤ 10 * k + r by omega)
      have h6 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 10 * k by omega)
      have heq1 : n - 10 * k = 10 * k + r := by omega
      have heq2 : (10 * k + r) - 6 * k = 4 * k + r := by omega
      have heq3 : 10 * k - k = 9 * k := by omega
      have heq4 : 7 * k - k = 6 * k := by omega
      have heq5 : (n - 7 * k) - 9 * k = 4 * k + r := by omega
      rw [heq4] at h2; rw [heq5] at h3; rw [heq1] at h4; rw [heq2] at h5; rw [heq3] at h6
      have hfac_pos : 0 < (k)! * (6 * k)! * (9 * k)! * (4 * k + r)! * (7 * k)! * (n - 7 * k)! *
          (10 * k)! * (10 * k + r)! := by positivity
      apply Nat.eq_of_mul_eq_mul_right hfac_pos
      have hlhs :
          Nat.choose n (7 * k) * (Nat.choose (7 * k) k * Nat.choose (n - 7 * k) (9 * k)) *
            ((k)! * (6 * k)! * (9 * k)! * (4 * k + r)! * (7 * k)! * (n - 7 * k)! *
              (10 * k)! * (10 * k + r)!) =
          (Nat.choose n (7 * k) * (7 * k)! * (n - 7 * k)!) *
            (Nat.choose (7 * k) k * (k)! * (6 * k)!) *
            (Nat.choose (n - 7 * k) (9 * k) * (9 * k)! * (4 * k + r)!) *
            ((10 * k)! * (10 * k + r)!) := by ring
      have hrhs :
          Nat.choose n (10 * k) * (Nat.choose (10 * k + r) (6 * k) * Nat.choose (10 * k) k) *
            ((k)! * (6 * k)! * (9 * k)! * (4 * k + r)! * (7 * k)! * (n - 7 * k)! *
              (10 * k)! * (10 * k + r)!) =
          (Nat.choose n (10 * k) * (10 * k)! * (10 * k + r)!) *
            (Nat.choose (10 * k + r) (6 * k) * (6 * k)! * (4 * k + r)!) *
            (Nat.choose (10 * k) k * (k)! * (9 * k)!) *
            ((7 * k)! * (n - 7 * k)!) := by ring
      rw [hlhs, hrhs, h1, h2, h3, h4, h5, h6]
      ring
    simp only [Fintype.expect_eq_sum_div_card]
    rw [Finset.sum_boole, hcnt, Fintype.card_prod]
    have hch_pos : (0 : ℝ) < (Nat.choose n (7 * (n / 20)) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    haveI := nonempty_Ω1 hn
    haveI := nonempty_Ω2 hn
    have hden_pos : (0 : ℝ) < ((Fintype.card (Ω1 n) * Fintype.card (Ω2 n) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
    rw [div_le_div_iff₀ hden_pos hch_pos, one_mul]
    have hcast : ((Nat.choose n (7 * (n / 20)) *
        (Nat.choose (7 * (n / 20)) (n / 20) * Nat.choose (n - 7 * (n / 20)) (9 * (n / 20))) : ℕ) : ℝ) =
        ((Fintype.card (Ω1 n) * Fintype.card (Ω2 n) : ℕ) : ℝ) := by exact_mod_cast hnat_id
    push_cast at hcast ⊢
    linarith
  · -- Zero matches when `S.card ≠ 7 * k`
    have hzero : ∀ p : Ω1 n × Ω2 n, seqU2 p.1 p.2 ≠ y2 := by
      intro ⟨u1, ω2⟩ heq
      apply hS
      have := seqU2_true_card u1 ω2
      rwa [heq] at this
    have h0 : finAvg (fun p : Ω1 n × Ω2 n => if seqU2 p.1 p.2 = y2 then (1 : ℝ) else 0) = 0 := by
      have hfun : (fun p : Ω1 n × Ω2 n => if seqU2 p.1 p.2 = y2 then (1 : ℝ) else 0) = fun _ => 0 := by
        funext p; simp [hzero p]
      have := nonempty_Ω1 hn; have := nonempty_Ω2 hn
      rw [hfun, Fintype.expect_const]
    rw [h0]; positivity

/-- Exact marginal collision probability for Receiver 3 (symmetric to Receiver 2!). -/
@[capacity_api]
theorem rec3_collision_prob {n : ℕ} (hn : 20 ≤ n) (y3 : Fin n → Bool) :
    finAvg (fun p : Ω1 n × Ω3 n => if seqU3 p.1 p.2 = y3 then (1 : ℝ) else 0) ≤
      1 / (Nat.choose n (7 * (n / 20)) : ℝ) := by
  -- Bijection `(u1, ω3) ↦ (u1', ω2)`? No: `r` is in block 0, so we prove directly the exact same way!
  let S : Finset (Fin n) := Finset.univ.filter (fun i => y3 i = true)
  by_cases hS : S.card = 7 * (n / 20)
  · have hcnt : (Finset.univ.filter (fun p : Ω1 n × Ω3 n => seqU3 p.1 p.2 = y3)).card =
        Nat.choose (7 * (n / 20)) (6 * (n / 20)) * Nat.choose (n - 7 * (n / 20)) (4 * (n / 20)) := by
      let T := S.powersetCard (6 * (n / 20)) ×ˢ (Finset.univ \ S).powersetCard (4 * (n / 20))
      have hTcard : T.card =
          Nat.choose (7 * (n / 20)) (6 * (n / 20)) * Nat.choose (n - 7 * (n / 20)) (4 * (n / 20)) := by
        rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS]
      rw [← hTcard]
      refine Finset.card_bij (fun p _ => (p.1.1 ∩ S, p.1.1 \ S)) ?_ ?_ ?_
      · intro ⟨u1, ω3⟩ hp
        have heq : seqU3 u1 ω3 = y3 := (Finset.mem_filter.mp hp).2
        have hinter_card : (u1.1 ∩ S).card = 6 * (n / 20) := by
          rw [← ω3.2.2]
          refine Finset.card_bij (fun i hi => (block1Equiv u1).symm ⟨i, (Finset.mem_inter.mp hi).1⟩) ?_ ?_ ?_
          · intro i hi
            obtain ⟨hu, hs⟩ := Finset.mem_inter.mp hi
            have hy : y3 i = true := (Finset.mem_filter.mp hs).2
            rw [← heq] at hy; simpa [seqU3, hu] using hy
          · intro i₁ _ i₂ _ h; simpa using congrArg (fun j => (block1Equiv u1 j).1) h
          · intro j hj
            refine ⟨(block1Equiv u1 j).1, ?_, by simp⟩
            refine Finset.mem_inter.mpr ⟨(block1Equiv u1 j).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            rw [← heq]; simp [seqU3, (block1Equiv u1 j).2, hj]
        have hsdiff_card : (u1.1 \ S).card = 4 * (n / 20) := by
          have hdisj : Disjoint (u1.1 ∩ S) (u1.1 \ S) :=
            Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
          have hunion : (u1.1 ∩ S) ∪ (u1.1 \ S) = u1.1 := by ext x; by_cases hx : x ∈ S <;> simp [hx]
          have hcard := congrArg Finset.card hunion
          rw [Finset.card_union_of_disjoint hdisj, hinter_card, u1.2] at hcard; omega
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
        exact ⟨⟨Finset.inter_subset_right, hinter_card⟩,
          ⟨fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩, hsdiff_card⟩⟩
      · intro ⟨u1, ω3⟩ h1 ⟨u1', ω3'⟩ h2 hEq
        have heq1 : seqU3 u1 ω3 = y3 := (Finset.mem_filter.mp h1).2
        have heq2 : seqU3 u1' ω3' = y3 := (Finset.mem_filter.mp h2).2
        have hu : u1 = u1' := by
          apply Subtype.ext
          have hu1 : (u1.1 ∩ S) ∪ (u1.1 \ S) = u1.1 := by ext x; by_cases hx : x ∈ S <;> simp [hx]
          have hu2 : (u1'.1 ∩ S) ∪ (u1'.1 \ S) = u1'.1 := by ext x; by_cases hx : x ∈ S <;> simp [hx]
          rw [← hu1, ← hu2, (Prod.mk.inj hEq).1, (Prod.mk.inj hEq).2]
        subst hu
        exact Prod.ext rfl (seqU3_injective u1 (heq1.trans heq2.symm))
      · intro ⟨A, B⟩ hAB
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hAB
        obtain ⟨⟨hAS, hAc⟩, ⟨hBS, hBc⟩⟩ := hAB
        have hdisjAB : Disjoint A B := by
          rw [Finset.disjoint_left]; intro x hxA hxB
          exact (Finset.mem_sdiff.mp (hBS hxB)).2 (hAS hxA)
        let u1 : Ω1 n := ⟨A ∪ B, by rw [Finset.card_union_of_disjoint hdisjAB, hAc, hBc]; omega⟩
        have h1_inter : u1.1 ∩ S = A := by
          ext x; simp only [u1, Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hxA | hxB, hxS⟩
            · exact hxA
            · exact absurd hxS (Finset.mem_sdiff.mp (hBS hxB)).2
          · intro hxA; exact ⟨Or.inl hxA, hAS hxA⟩
        have h1_sdiff : u1.1 \ S = B := by
          ext x; simp only [u1, Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hxA | hxB, hxS⟩
            · exact absurd (hAS hxA) hxS
            · exact hxB
          · intro hxB; exact ⟨Or.inr hxB, (Finset.mem_sdiff.mp (hBS hxB)).2⟩
        let B1 : Finset (Fin (10 * (n / 20))) :=
          Finset.univ.filter (fun j => (block1Equiv u1 j).1 ∈ S)
        let B0 : Finset (Fin (10 * (n / 20) + n % 20)) :=
          Finset.univ.filter (fun j => (block0Equiv u1 j).1 ∈ S)
        have hB1c : B1.card = 6 * (n / 20) := by
          rw [← hAc, ← h1_inter]
          refine Finset.card_bij (fun j _ => (block1Equiv u1 j).1) ?_ ?_ ?_
          · intro j hj; exact Finset.mem_inter.mpr ⟨(block1Equiv u1 j).2, (Finset.mem_filter.mp hj).2⟩
          · intro j₁ _ j₂ _ h; exact (block1Equiv u1).injective (Subtype.ext h)
          · intro x hx
            refine ⟨(block1Equiv u1).symm ⟨x, (Finset.mem_inter.mp hx).1⟩, ?_, by simp⟩
            simp [B1, (Finset.mem_inter.mp hx).2]
        have hB0c : B0.card = n / 20 := by
          have hSdiff : (S \ u1.1).card = n / 20 := by
            have hdisj : Disjoint (u1.1 ∩ S) (S \ u1.1) := by
              rw [Finset.disjoint_left]; intro x hx1 hx2
              exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
            have hunion : (u1.1 ∩ S) ∪ (S \ u1.1) = S := by
              ext x; by_cases h : x ∈ u1.1 <;> simp [h]
            have hcard := congrArg Finset.card hunion
            rw [Finset.card_union_of_disjoint hdisj, h1_inter, hAc, hS] at hcard; omega
          trans (S \ u1.1).card
          · refine Finset.card_bij (fun j _ => (block0Equiv u1 j).1) ?_ ?_ ?_
            · intro j hj; exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hj).2, (block0Equiv u1 j).2⟩
            · intro j₁ _ j₂ _ h; exact (block0Equiv u1).injective (Subtype.ext h)
            · intro x hx
              refine ⟨(block0Equiv u1).symm ⟨x, (Finset.mem_sdiff.mp hx).2⟩, ?_, by simp⟩
              simp [B0, (Finset.mem_sdiff.mp hx).1]
          · exact hSdiff
        refine ⟨(u1, (⟨B0, hB0c⟩, ⟨B1, hB1c⟩)), ?_, Prod.ext h1_inter h1_sdiff⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        funext i; unfold seqU3
        by_cases hi : i ∈ u1.1
        · simp only [hi, ↓reduceDIte, B1, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.apply_symm_apply, S]
          cases h : y3 i <;> simp
        · simp only [hi, ↓reduceDIte, B0, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.apply_symm_apply, S]
          cases h : y3 i <;> simp
    have hnat_id :
        Nat.choose n (7 * (n / 20)) *
          (Nat.choose (7 * (n / 20)) (6 * (n / 20)) * Nat.choose (n - 7 * (n / 20)) (4 * (n / 20))) =
        Fintype.card (Ω1 n) * Fintype.card (Ω3 n) := by
      rw [card_Ω1, card_Ω3]
      set k := n / 20; set r := n % 20
      have h1 := Nat.choose_mul_factorial_mul_factorial (show 7 * k ≤ n by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show 6 * k ≤ 7 * k by omega)
      have h3 := Nat.choose_mul_factorial_mul_factorial (show 4 * k ≤ n - 7 * k by omega)
      have h4 := Nat.choose_mul_factorial_mul_factorial (show 10 * k ≤ n by omega)
      have h5 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 10 * k + r by omega)
      have h6 := Nat.choose_mul_factorial_mul_factorial (show 6 * k ≤ 10 * k by omega)
      have heq1 : n - 10 * k = 10 * k + r := by omega
      have heq2 : (10 * k + r) - k = 9 * k + r := by omega
      have heq3 : 10 * k - 6 * k = 4 * k := by omega
      have heq4 : 7 * k - 6 * k = k := by omega
      have heq5 : (n - 7 * k) - 4 * k = 9 * k + r := by omega
      rw [heq4] at h2; rw [heq5] at h3; rw [heq1] at h4; rw [heq2] at h5; rw [heq3] at h6
      have hfac_pos : 0 < (k)! * (6 * k)! * (4 * k)! * (9 * k + r)! * (7 * k)! * (n - 7 * k)! *
          (10 * k)! * (10 * k + r)! := by positivity
      apply Nat.eq_of_mul_eq_mul_right hfac_pos
      have hlhs :
          Nat.choose n (7 * k) * (Nat.choose (7 * k) (6 * k) * Nat.choose (n - 7 * k) (4 * k)) *
            ((k)! * (6 * k)! * (4 * k)! * (9 * k + r)! * (7 * k)! * (n - 7 * k)! *
              (10 * k)! * (10 * k + r)!) =
          (Nat.choose n (7 * k) * (7 * k)! * (n - 7 * k)!) *
            (Nat.choose (7 * k) (6 * k) * (6 * k)! * (k)!) *
            (Nat.choose (n - 7 * k) (4 * k) * (4 * k)! * (9 * k + r)!) *
            ((10 * k)! * (10 * k + r)!) := by ring
      have hrhs :
          Nat.choose n (10 * k) * (Nat.choose (10 * k + r) k * Nat.choose (10 * k) (6 * k)) *
            ((k)! * (6 * k)! * (4 * k)! * (9 * k + r)! * (7 * k)! * (n - 7 * k)! *
              (10 * k)! * (10 * k + r)!) =
          (Nat.choose n (10 * k) * (10 * k)! * (10 * k + r)!) *
            (Nat.choose (10 * k + r) k * (k)! * (9 * k + r)!) *
            (Nat.choose (10 * k) (6 * k) * (6 * k)! * (4 * k)!) *
            ((7 * k)! * (n - 7 * k)!) := by ring
      rw [hlhs, hrhs, h1, h2, h3, h4, h5, h6]; ring
    simp only [Fintype.expect_eq_sum_div_card]
    rw [Finset.sum_boole, hcnt, Fintype.card_prod]
    have hch_pos : (0 : ℝ) < (Nat.choose n (7 * (n / 20)) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    haveI := nonempty_Ω1 hn; haveI := nonempty_Ω3 hn
    have hden_pos : (0 : ℝ) < ((Fintype.card (Ω1 n) * Fintype.card (Ω3 n) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
    rw [div_le_div_iff₀ hden_pos hch_pos, one_mul]
    have hcast : ((Nat.choose n (7 * (n / 20)) *
        (Nat.choose (7 * (n / 20)) (6 * (n / 20)) * Nat.choose (n - 7 * (n / 20)) (4 * (n / 20))) : ℕ) : ℝ) =
        ((Fintype.card (Ω1 n) * Fintype.card (Ω3 n) : ℕ) : ℝ) := by exact_mod_cast hnat_id
    push_cast at hcast ⊢; linarith
  · have hzero : ∀ p : Ω1 n × Ω3 n, seqU3 p.1 p.2 ≠ y3 := by
      intro ⟨u1, ω3⟩ heq
      apply hS
      have hcard : (Finset.univ.filter (fun i : Fin n => seqU3 u1 ω3 i = true)).card = 7 * (n / 20) := by
        have hsplit : Finset.univ.filter (fun i : Fin n => seqU3 u1 ω3 i = true) =
            (Finset.univ.filter (fun i : Fin n => i ∈ u1.1 ∧ seqU3 u1 ω3 i = true)) ∪
            (Finset.univ.filter (fun i : Fin n => i ∉ u1.1 ∧ seqU3 u1 ω3 i = true)) := by
          ext i; by_cases h : i ∈ u1.1 <;> simp [h]
        have hdisj : Disjoint
            (Finset.univ.filter (fun i : Fin n => i ∈ u1.1 ∧ seqU3 u1 ω3 i = true))
            (Finset.univ.filter (fun i : Fin n => i ∉ u1.1 ∧ seqU3 u1 ω3 i = true)) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
        have hc1 : (Finset.univ.filter (fun i : Fin n => i ∈ u1.1 ∧ seqU3 u1 ω3 i = true)).card = 6 * (n / 20) := by
          trans ω3.2.1.card
          · refine Finset.card_bij (fun i hi => (block1Equiv u1).symm ⟨i, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
            · intro i hi; obtain ⟨hmem, hseq⟩ := (Finset.mem_filter.mp hi).2; simpa [seqU3, hmem] using hseq
            · intro i₁ _ i₂ _ hEq; simpa using congrArg (fun j => (block1Equiv u1 j).1) hEq
            · intro j hj
              refine ⟨(block1Equiv u1 j).1, ?_, by simp⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨(block1Equiv u1 j).2, by simp [seqU3, (block1Equiv u1 j).2, hj]⟩
          · exact ω3.2.2
        have hc0 : (Finset.univ.filter (fun i : Fin n => i ∉ u1.1 ∧ seqU3 u1 ω3 i = true)).card = n / 20 := by
          trans ω3.1.1.card
          · refine Finset.card_bij (fun i hi => (block0Equiv u1).symm ⟨i, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
            · intro i hi; obtain ⟨hnot, hseq⟩ := (Finset.mem_filter.mp hi).2; simpa [seqU3, hnot] using hseq
            · intro i₁ _ i₂ _ hEq; simpa using congrArg (fun j => (block0Equiv u1 j).1) hEq
            · intro j hj
              refine ⟨(block0Equiv u1 j).1, ?_, by simp⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨(block0Equiv u1 j).2, by simp [seqU3, (block0Equiv u1 j).2, hj]⟩
          · exact ω3.1.2
        rw [hsplit, Finset.card_union_of_disjoint hdisj, hc1, hc0]; omega
      rwa [heq] at hcard
    have h0 : finAvg (fun p : Ω1 n × Ω3 n => if seqU3 p.1 p.2 = y3 then (1 : ℝ) else 0) = 0 := by
      have hfun : (fun p : Ω1 n × Ω3 n => if seqU3 p.1 p.2 = y3 then (1 : ℝ) else 0) = fun _ => 0 := by
        funext p; simp [hzero p]
      have := nonempty_Ω1 hn; have := nonempty_Ω3 hn
      rw [hfun, Fintype.expect_const]
    rw [h0]; positivity

/-! ### 3. Generic Type-Class Cardinality & Erasure Completion Lemmas -/

/-- Exact binomial bounds from `Bridge.MethodOfTypes`:
    `((m + 1)^2)⁻¹ * 2^(m * h(a / m)) ≤ C(m, a) ≤ 2^(m * h(a / m))`. -/
@[capacity_api]
lemma choose_bounds_h₂ {m a : ℕ} (hm : 0 < m) (ha : a ≤ m) :
    ((m + 1 : ℝ) ^ 2)⁻¹ * (2 : ℝ) ^ ((m : ℝ) * h₂ ((a : ℝ) / (m : ℝ))) ≤ (Nat.choose m a : ℝ) ∧
    (Nat.choose m a : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * h₂ ((a : ℝ) / (m : ℝ))) := by
  classical
  let x0 : Fin m → Bool := fun i => decide (i.1 < a)
  have hcnt_t : typeCount x0 true = a := by
    rw [typeCount_eq_card]
    have hset : Finset.univ.filter (fun i : Fin m => decide (i.1 < a) = true) =
        (Finset.range a).attach.image (fun j => ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) ha⟩) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
      constructor
      · intro hi; exact ⟨i.1, hi, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact hj
    rw [hset, Finset.card_image_of_injective _ (fun j₁ j₂ h => Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_range]
  have hcnt_f : typeCount x0 false = m - a := by
    have hsum := sum_typeCount x0
    rw [Fintype.sum_bool, hcnt_t] at hsum; omega
  have hcard : (typeClass hm (empiricalType hm x0)).card = Nat.choose m a := by
    have hbij : (typeClass hm (empiricalType hm x0)).card =
        ((Finset.univ : Finset (Fin m)).powersetCard a).card := by
      refine Finset.card_bij (fun x _ => Finset.univ.filter (fun i => x i = true)) ?_ ?_ ?_
      · intro x hx
        simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hcnt := (empiricalType_eq_iff hm x x0).mp hx true
        rw [Finset.mem_powersetCard, ← typeCount_eq_card, hcnt, hcnt_t]
        exact ⟨Finset.subset_univ _, rfl⟩
      · intro x₁ _ x₂ _ hEq
        funext i
        have hi : i ∈ Finset.univ.filter (fun j => x₁ j = true) ↔
            i ∈ Finset.univ.filter (fun j => x₂ j = true) := by rw [hEq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        cases h1 : x₁ i <;> cases h2 : x₂ i <;> simp_all
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        refine ⟨fun i => decide (i ∈ s), ?_, by ext i; simp⟩
        simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [empiricalType_eq_iff hm]
        intro b
        have ht : typeCount (fun i : Fin m => decide (i ∈ s)) true = a := by
          rw [typeCount_eq_card]; convert hs.2; ext i; simp
        cases b
        · have hsum := sum_typeCount (fun i : Fin m => decide (i ∈ s))
          rw [Fintype.sum_bool, ht] at hsum; omega
        · rw [ht, hcnt_t]
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hent : (empiricalType hm x0).entropyBits = h₂ ((a : ℝ) / (m : ℝ)) := by
    rw [FiniteDistribution.entropyBits, FiniteDistribution.entropy_bool, empiricalType_apply, hcnt_t]
  have hmem : empiricalType hm x0 ∈ typesSet Bool hm :=
    Finset.mem_image.mpr ⟨x0, Finset.mem_univ _, rfl⟩
  have hge := typeClass_card_ge hm hmem
  have hle := typeClass_card_le hm (empiricalType hm x0)
  rw [hcard, hent, Fintype.card_bool] at hge
  rw [hcard, hent] at hle
  exact ⟨hge, hle⟩

/-- **Generic Type-Class Erasure Completion Bound**:
    for any empirical type `P ∈ typesSet α hm`, fixed `x ∈ typeClass hm P`, and non-erased
    coordinates `E : Finset (Fin m)`,
    `|{ x̂ ∈ T_P | ∀ i ∈ E, x̂ i = x i }| / |T_P| ≤ (m + 1)^|α| * ∏_{i ∈ E} P(x i)`. -/
@[capacity_api]
theorem typeClass_erasure_completions_le {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (hm : 0 < m) {P : FiniteDistribution α} (hP : P ∈ typesSet α hm)
    (x : Fin m → α) (E : Finset (Fin m)) :
    (((typeClass hm P).filter (fun xhat => ∀ i ∈ E, xhat i = x i)).card : ℝ) /
      ((typeClass hm P).card : ℝ) ≤
      ((m + 1 : ℝ) ^ Fintype.card α) * ∏ i ∈ E, P (x i) := by
  classical
  have hcard_pos : (0 : ℝ) < ((typeClass hm P).card : ℝ) := by
    have hge := typeClass_card_ge hm hP
    have hpos : (0 : ℝ) < ((m + 1 : ℝ) ^ Fintype.card α)⁻¹ * (2 : ℝ) ^ ((m : ℝ) * P.entropyBits) :=
      mul_pos (inv_pos.mpr (by positivity)) (Real.rpow_pos_of_pos (by norm_num) _)
    linarith
  have hden_pos : (0 : ℝ) < (m + 1 : ℝ) ^ Fintype.card α := by positivity
  -- Every `x̂ ∈ typeClass hm P` has `(P.iid m) x̂ = 2^(-m * H(P)) ≥ ((m+1)^|α| * |T_P|)⁻¹`
  have hpt_lb : ∀ xhat ∈ typeClass hm P,
      1 / ((typeClass hm P).card : ℝ) ≤
        ((m + 1 : ℝ) ^ Fintype.card α) * (P.iid m) xhat := by
    intro xhat hxhat
    have htype : empiricalType hm xhat = P := (Finset.mem_filter.mp hxhat).2
    rw [iid_apply_of_empiricalType_eq hm htype]
    have hge := typeClass_card_ge hm hP
    have hmul1 : (2 : ℝ) ^ ((m : ℝ) * P.entropyBits) * (2 : ℝ) ^ (-((m : ℝ) * P.entropyBits)) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
    rw [div_le_iff₀ hcard_pos]
    have h1 : 1 ≤ ((m + 1 : ℝ) ^ Fintype.card α) * ((typeClass hm P).card : ℝ) *
        (2 : ℝ) ^ (-((m : ℝ) * P.entropyBits)) := by
      have hge2 := mul_le_mul_of_nonneg_left hge hden_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hden_pos.ne', one_mul] at hge2
      have hge3 := mul_le_mul_of_nonneg_right hge2
        (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-((m : ℝ) * P.entropyBits))))
      rw [hmul1] at hge3
      linarith
    linarith
  -- Sum over matching completions in `typeClass hm P`, then relax to all `x̂ : Fin m → α` matching `x` on `E`
  have hsum1 : (((typeClass hm P).filter (fun xhat => ∀ i ∈ E, xhat i = x i)).card : ℝ) /
      ((typeClass hm P).card : ℝ) ≤
      ((m + 1 : ℝ) ^ Fintype.card α) *
        ∑ xhat ∈ Finset.univ.filter (fun xhat : Fin m → α => ∀ i ∈ E, xhat i = x i),
          (P.iid m) xhat := by
    calc (((typeClass hm P).filter (fun xhat => ∀ i ∈ E, xhat i = x i)).card : ℝ) /
          ((typeClass hm P).card : ℝ)
      _ = ∑ _xhat ∈ (typeClass hm P).filter (fun xhat => ∀ i ∈ E, xhat i = x i),
            (1 / ((typeClass hm P).card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, one_div, div_eq_mul_inv]
      _ ≤ ∑ xhat ∈ (typeClass hm P).filter (fun xhat => ∀ i ∈ E, xhat i = x i),
            (((m + 1 : ℝ) ^ Fintype.card α) * (P.iid m) xhat) :=
          Finset.sum_le_sum fun xhat hxhat => hpt_lb xhat (Finset.mem_filter.mp hxhat).1
      _ = ((m + 1 : ℝ) ^ Fintype.card α) *
            ∑ xhat ∈ (typeClass hm P).filter (fun xhat => ∀ i ∈ E, xhat i = x i),
              (P.iid m) xhat := (Finset.mul_sum ..).symm
      _ ≤ ((m + 1 : ℝ) ^ Fintype.card α) *
            ∑ xhat ∈ Finset.univ.filter (fun xhat : Fin m → α => ∀ i ∈ E, xhat i = x i),
              (P.iid m) xhat := by
          refine mul_le_mul_of_nonneg_left ?_ hden_pos.le
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (P.iid m).nonnegative _)
          intro xhat hxhat
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxhat).2⟩
  -- Evaluate `∑_{x̂ : x̂|_E = x|_E} ∏_i P(x̂ i) = ∏_{i ∈ E} P(x i)`
  have hsum_eq : ∑ xhat ∈ Finset.univ.filter (fun xhat : Fin m → α => ∀ i ∈ E, xhat i = x i),
      (P.iid m) xhat = ∏ i ∈ E, P (x i) := by
    have hrew : ∑ xhat ∈ Finset.univ.filter (fun xhat : Fin m → α => ∀ i ∈ E, xhat i = x i),
        (P.iid m) xhat =
        ∑ xhat : Fin m → α, ∏ i : Fin m, if i ∈ E then (if xhat i = x i then P (x i) else 0) else P (xhat i) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun xhat : Fin m → α => ∀ i ∈ E, xhat i = x i)))]
      · refine Finset.sum_congr rfl fun xhat hxhat => ?_
        have hagree := (Finset.mem_filter.mp hxhat).2
        change ∏ i : Fin m, P (xhat i) = _
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ E
        · simp [hi, hagree i hi]
        · simp [hi]
      · intro xhat _ hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
        obtain ⟨i, hi, hne⟩ := hnot
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hne])
    rw [hrew, (Fintype.prod_sum (fun (i : Fin m) (a : α) =>
      if i ∈ E then (if a = x i then P (x i) else 0) else P a)).symm]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ E)]
    have h1 : ∏ i ∈ Finset.univ.filter (· ∈ E),
        ∑ a : α, (if i ∈ E then (if a = x i then P (x i) else 0) else P a) =
        ∏ i ∈ E, P (x i) := by
      refine Finset.prod_congr (by ext i; simp) fun i hi => ?_
      have hi' : i ∈ E := hi
      simp [hi']
    have h2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ i ∈ E),
        ∑ a : α, (if i ∈ E then (if a = x i then P (x i) else 0) else P a) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hi' : i ∉ E := (Finset.mem_filter.mp hi).2
      simp [hi', P.sum_probability_eq_one]
    rw [h1, h2, mul_one]
  rwa [hsum_eq] at hsum1

/-! ### 4. Empirical Distributions `P_n` and Exact Asymptotic Convergence to `P*` -/

private def witnessCounts (n : ℕ) (z : Bool × Fin 3) : ℕ :=
  if z.1 then ![3 * (n / 20), 6 * (n / 20), n / 20] z.2
  else ![3 * (n / 20) + n % 20, n / 20, 6 * (n / 20)] z.2

/-- Joint empirical law of the cloud bit and the ternary channel input of a matching word. -/
def witnessType {n : ℕ} (hn : 0 < n) : FiniteDistribution (Bool × Fin 3) where
  probability z := (witnessCounts n z : ℝ) / n
  nonnegative _ := by positivity
  sum_probability := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [witnessCounts, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    rw [← add_div, ← add_div, ← add_div, ← add_div, ← add_div]
    apply (div_eq_one_iff_eq (Nat.cast_pos.mpr hn).ne').mpr
    exact_mod_cast (show 3 * (n / 20) + 6 * (n / 20) + n / 20 +
      (3 * (n / 20) + n % 20 + n / 20 + 6 * (n / 20)) = n by omega)

@[capacity_api]
theorem witnessCloud_apply {n : ℕ} (hn : 0 < n) (b : Bool) :
    (witnessType hn).map Prod.fst b =
      ((if b then 10 * (n / 20) else 10 * (n / 20) + n % 20 : ℕ) : ℝ) / n := by
  rw [FiniteDistribution.map_fst_apply, Fin.sum_univ_three]
  cases b <;> dsimp [witnessType, witnessCounts] <;> change (_ : ℝ) / n + _ / n + _ / n = _ <;>
    rw [← add_div, ← add_div] <;> congr 1 <;> simp <;> ring

@[capacity_api]
theorem witnessInput_apply {n : ℕ} (hn : 0 < n) (a : Fin 3) :
    (witnessType hn).map Prod.snd a =
      ((![6 * (n / 20) + n % 20, 7 * (n / 20), 7 * (n / 20)] a : ℕ) : ℝ) / n := by
  rw [FiniteDistribution.map_snd_apply, Fintype.sum_bool]
  fin_cases a <;> dsimp [witnessType, witnessCounts] <;> change (_ : ℝ) / n + _ / n = _ <;>
    rw [← add_div] <;> congr 1 <;> simp <;> ring

@[capacity_api]
theorem witnessFalseRow_apply {n : ℕ} (hn : 0 < n) (a : Fin 3) :
    (witnessType hn).conditionalRows false a =
      ((![3 * (n / 20) + n % 20, n / 20, 6 * (n / 20)] a : ℕ) : ℝ) / (10 * (n / 20) + n % 20 : ℕ) := by
  have h : 0 < (witnessType hn).map Prod.fst false := by
    rw [witnessCloud_apply]
    exact div_pos (Nat.cast_pos.mpr (by dsimp; omega)) (Nat.cast_pos.mpr hn)
  rw [FiniteDistribution.conditionalRows_apply_of_pos _ h, witnessCloud_apply]
  change (_ / (n : ℝ)) / (_ / (n : ℝ)) = _
  rw [div_div_div_cancel_right₀ (Nat.cast_pos.mpr hn).ne']
  rfl

@[capacity_api]
theorem witnessTrueRow_apply {n : ℕ} (hn : 20 ≤ n) (a : Fin 3) :
    (witnessType (show 0 < n by omega)).conditionalRows true a =
      ![(3 : ℝ) / 10, 6 / 10, 1 / 10] a := by
  have hn0 : 0 < n := by omega
  have hk : (0 : ℝ) < (n / 20 : ℕ) := Nat.cast_pos.mpr (by omega)
  have h : 0 < (witnessType hn0).map Prod.fst true := by
    rw [witnessCloud_apply]
    exact div_pos (Nat.cast_pos.mpr (by dsimp; omega)) (Nat.cast_pos.mpr hn0)
  rw [FiniteDistribution.conditionalRows_apply_of_pos _ h, witnessCloud_apply]
  change (_ / (n : ℝ)) / (_ / (n : ℝ)) = _
  rw [div_div_div_cancel_right₀ (Nat.cast_pos.mpr hn0).ne']
  fin_cases a <;> dsimp [witnessType, witnessCounts] <;> push_cast <;> field_simp

/-- Input entropy in bits of the witness type, with zero exponent for an empty block. -/
def HX_n (n : ℕ) : ℝ :=
  if hn : 0 < n then ((witnessType hn).map Prod.snd).entropyBits else 0

/-- Conditional input entropy in bits given the cloud bit, with zero exponent for an empty block. -/
def HXgU1_n (n : ℕ) : ℝ :=
  if hn : 0 < n then FiniteInformation.conditionalEntropy (witnessType hn) Prod.snd Prod.fst else 0

/-- Entropy in bits of `U₃` given the cloud bit and `U₂` in the witness type. -/
def HU3gU12_n (n : ℕ) : ℝ :=
  if hn : 0 < n then conditionalEntropy (witnessType hn) (fun z ↦ decide (z.2 = 1))
    (fun z ↦ (z.1, decide (z.2 = 2))) else 0

/-- Entropy in bits of `U₂` given the cloud bit and `U₃` in the witness type. -/
def HU2gU13_n (n : ℕ) : ℝ :=
  if hn : 0 < n then conditionalEntropy (witnessType hn) (fun z ↦ decide (z.2 = 2))
    (fun z ↦ (z.1, decide (z.2 = 1))) else 0

private theorem satelliteEntropy (P : FiniteDistribution (Bool × Fin 3)) (a b : Fin 3)
    (h0a : 0 ≠ a) (h0b : 0 ≠ b) (hab : a ≠ b) :
    conditionalEntropy P (fun z ↦ decide (z.2 = a)) (fun z ↦ (z.1, decide (z.2 = b))) =
      ∑ c, (P (c, 0) + P (c, a)) * h₂ (P (c, a) / (P (c, 0) + P (c, a))) := by
  rw [conditionalEntropy_bool_eq_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  rw [Fintype.sum_bool]
  fin_cases a <;> fin_cases b <;> try contradiction
  all_goals cases c <;> norm_num [FiniteDistribution.map_apply_eq_sum_ite, Fintype.sum_prod_type,
    Fintype.sum_bool, Fin.sum_univ_three, Fin.ext_iff] <;> rfl

private theorem witnessSatelliteEntropy {n : ℕ} (hn : 0 < n) (a b : Fin 3)
    (h0a : 0 ≠ a) (h0b : 0 ≠ b) (hab : a ≠ b) :
    conditionalEntropy (witnessType hn) (fun z ↦ decide (z.2 = a)) (fun z ↦ (z.1, decide (z.2 = b))) =
      ∑ c, ((witnessCounts n (c, 0) + witnessCounts n (c, a) : ℕ) : ℝ) / n *
        h₂ ((witnessCounts n (c, a) : ℝ) / (witnessCounts n (c, 0) + witnessCounts n (c, a) : ℕ)) := by
  rw [satelliteEntropy _ a b h0a h0b hab]
  apply Finset.sum_congr rfl
  intro c _
  have mass (z) : (witnessType hn) z = (witnessCounts n z : ℝ) / n := rfl
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  simp only [mass, ← add_div, ← Nat.cast_add, div_div_div_cancel_right₀ hn0]

@[capacity_api]
theorem HU3gU12_n_eq (n : ℕ) :
    HU3gU12_n n =
      ((4 * (n / 20) + n % 20 : ℕ) : ℝ) / n * h₂ (((n / 20 : ℕ) : ℝ) / (4 * (n / 20) + n % 20 : ℕ)) +
      ((9 * (n / 20) : ℕ) : ℝ) / n * h₂ (6 / 9) := by
  by_cases hn : 0 < n
  · rw [HU3gU12_n, dif_pos hn,
      witnessSatelliteEntropy _ 1 2 (by decide) (by decide) (by decide), Fintype.sum_bool, add_comm]
    have h0 : 3 * (n / 20) + n % 20 + n / 20 = 4 * (n / 20) + n % 20 := by omega
    have h1 : 3 * (n / 20) + 6 * (n / 20) = 9 * (n / 20) := by omega
    dsimp [witnessCounts]
    rw [h0, h1]
    by_cases hk : n / 20 = 0
    · simp [hk]
    have hk' : ((n / 20 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    congr 3
    push_cast
    field_simp
  · obtain rfl := Nat.eq_zero_of_not_pos hn
    norm_num [HU3gU12_n]

@[capacity_api]
theorem HU2gU13_n_eq (n : ℕ) :
    HU2gU13_n n =
      ((9 * (n / 20) + n % 20 : ℕ) : ℝ) / n * h₂ (((6 * (n / 20) : ℕ) : ℝ) / (9 * (n / 20) + n % 20 : ℕ)) +
      ((4 * (n / 20) : ℕ) : ℝ) / n * h₂ (1 / 4) := by
  by_cases hn : 0 < n
  · rw [HU2gU13_n, dif_pos hn,
      witnessSatelliteEntropy _ 2 1 (by decide) (by decide) (by decide), Fintype.sum_bool, add_comm]
    have h0 : 3 * (n / 20) + n % 20 + 6 * (n / 20) = 9 * (n / 20) + n % 20 := by omega
    have h1 : 3 * (n / 20) + n / 20 = 4 * (n / 20) := by omega
    dsimp [witnessCounts]
    rw [h0, h1]
    by_cases hk : n / 20 = 0
    · simp [hk]
    have hk' : ((n / 20 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    congr 3
    push_cast
    field_simp
  · obtain rfl := Nat.eq_zero_of_not_pos hn
    norm_num [HU2gU13_n]

private lemma continuous_entropyTerm : Continuous η₂ := by
  convert Real.continuous_negMulLog.div_const (Real.log 2) using 1
  funext p
  rw [Real.logb, Real.negMulLog_def]
  ring

/-- Linear ratio convergence `(a * (n / 20) + b * (n % 20)) / (c * (n / 20) + d * (n % 20)) → a / c`. -/
private lemma tendsto_div_mod_ratio (a b c d : ℕ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => (((a * (n / 20) + b * (n % 20) : ℕ) : ℝ) /
      ((c * (n / 20) + d * (n % 20) : ℕ) : ℝ))) atTop (nhds ((a : ℝ) / (c : ℝ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- For `n ≥ 20 * M`, `k = n / 20 ≥ M` and `r = n % 20 < 20`.
  -- `|(a*k + b*r)/(c*k + d*r) - a/c| = |c*b - a*d| * r / (c * (c*k + d*r)) ≤ 20 * (c*b + a*d) / (c^2 * k)`.
  let C : ℝ := 20 * ((c : ℝ) * (b : ℝ) + (a : ℝ) * (d : ℝ)) / ((c : ℝ) ^ 2)
  refine ⟨20 * (Nat.ceil (C / ε) + 1), fun n hn => ?_⟩
  rw [Real.dist_eq]
  set k := n / 20; set r := n % 20
  have hk_ge : Nat.ceil (C / ε) + 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hr_le : (r : ℝ) ≤ 20 := by exact_mod_cast (Nat.mod_lt n (by norm_num : 0 < 20)).le
  have hden_pos : (0 : ℝ) < (c : ℝ) * (k : ℝ) + (d : ℝ) * (r : ℝ) := by positivity
  push_cast
  have hdiff : ((a : ℝ) * (k : ℝ) + (b : ℝ) * (r : ℝ)) / ((c : ℝ) * (k : ℝ) + (d : ℝ) * (r : ℝ)) -
      (a : ℝ) / (c : ℝ) =
      (((c : ℝ) * (b : ℝ) - (a : ℝ) * (d : ℝ)) * (r : ℝ)) /
        ((c : ℝ) * ((c : ℝ) * (k : ℝ) + (d : ℝ) * (r : ℝ))) := by
    field_simp [hden_pos.ne', hc_pos.ne']; ring
  rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (c : ℝ) * ((c : ℝ) * (k : ℝ) + (d : ℝ) * (r : ℝ)))]
  have hnum : |((c : ℝ) * (b : ℝ) - (a : ℝ) * (d : ℝ)) * (r : ℝ)| ≤
      20 * ((c : ℝ) * (b : ℝ) + (a : ℝ) * (d : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (a := (r : ℝ)) (Nat.cast_nonneg r)]
    have hab : |(c : ℝ) * (b : ℝ) - (a : ℝ) * (d : ℝ)| ≤ (c : ℝ) * (b : ℝ) + (a : ℝ) * (d : ℝ) := by
      have h1 : (0 : ℝ) ≤ (c : ℝ) * (b : ℝ) := by positivity
      have h2 : (0 : ℝ) ≤ (a : ℝ) * (d : ℝ) := by positivity
      rw [abs_le]; constructor <;> linarith
    have hmul := mul_le_mul hab hr_le (Nat.cast_nonneg r) (by positivity)
    linarith
  have hden_ge : (c : ℝ) ^ 2 * (k : ℝ) ≤ (c : ℝ) * ((c : ℝ) * (k : ℝ) + (d : ℝ) * (r : ℝ)) := by
    have : (0 : ℝ) ≤ (c : ℝ) * (d : ℝ) * (r : ℝ) := by positivity
    nlinarith
  have hstep : |((c : ℝ) * (b : ℝ) - (a : ℝ) * (d : ℝ)) * (r : ℝ)| /
      ((c : ℝ) * ((c : ℝ) * (k : ℝ) + (d : ℝ) * (r : ℝ))) ≤ C / (k : ℝ) := by
    dsimp only [C]
    rw [div_div]
    calc _ ≤ (20 * ((c : ℝ) * (b : ℝ) + (a : ℝ) * (d : ℝ))) / ((c : ℝ) * ((c : ℝ) * (k : ℝ) + (d : ℝ) * (r : ℝ))) :=
            div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (20 * ((c : ℝ) * (b : ℝ) + (a : ℝ) * (d : ℝ))) / ((c : ℝ) ^ 2 * (k : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
  have hk_gt : C / ε < (k : ℝ) := by
    have h1 : C / ε ≤ (Nat.ceil (C / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (C / ε) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_ge
    linarith
  have hC_lt : C / (k : ℝ) < ε := by
    rw [div_lt_iff₀ hk_pos]
    have := (div_lt_iff₀ hε).mp hk_gt
    linarith
  linarith

/-- Exact algebraic identity: `0.2 * h(1/4) + 0.45 * h(2/3) = H(3/10, 6/10, 1/10) - (h(6/10) + h(1/10)) / 2`. -/
private lemma L2_entropy_identity :
    (4 / 20 : ℝ) * h₂ (1 / 4) + (9 / 20 : ℝ) * h₂ (6 / 9) =
      HXgU1_star - HY2gU1_star := by
  unfold HXgU1_star HY2gU1_star
  simp only [binEntropy_bits_eq_sum, Real.logb]
  norm_num
  have hln2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h1 : Real.log (1 / 4 : ℝ) = Real.log (1 / 10 : ℝ) - Real.log (2 / 5 : ℝ) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have h2 : Real.log (3 / 4 : ℝ) = Real.log (3 / 10 : ℝ) - Real.log (2 / 5 : ℝ) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have h3 : Real.log (2 / 3 : ℝ) = Real.log (3 / 5 : ℝ) - Real.log (9 / 10 : ℝ) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have h4 : Real.log (1 / 3 : ℝ) = Real.log (3 / 10 : ℝ) - Real.log (9 / 10 : ℝ) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  rw [h1, h2, h3, h4]
  field_simp [hln2]
  ring

private lemma I23_entropy_identity :
    ((10 / 20 : ℝ) * h₂ (1 / 10) + (10 / 20 : ℝ) * h₂ (6 / 10)) -
    ((4 / 20 : ℝ) * h₂ (1 / 4) + (9 / 20 : ℝ) * h₂ (6 / 9)) = I23_star := by
  have h := L2_entropy_identity
  unfold I23_star HY2gU1_star at *
  linarith

/-- All `P_n` entropies and matching/collision probabilities converge to their exact `P*` limits! -/
@[capacity_api]
theorem asymptotic_type_bounds {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 20 ≤ N ∧ ∀ n ≥ N,
      HX_star - δ < HX_n n ∧
      HXgU1_star - δ < HXgU1_n n ∧
      (HXgU1_star - HY2gU1_star) - δ < HU3gU12_n n ∧
      (HXgU1_star - HY2gU1_star) - δ < HU2gU13_n n ∧
      ((n + 1 : ℝ) ^ 4)⁻¹ * (2 : ℝ) ^ (-((n : ℝ) * (I23_star + δ))) ≤ pMatch n ∧
      pMatch n ≤ ((n + 1 : ℝ) ^ 4) * (2 : ℝ) ^ (-((n : ℝ) * (I23_star - δ))) ∧
      (1 : ℝ) / (Nat.choose n (7 * (n / 20)) : ℝ) ≤
        ((n + 1 : ℝ) ^ 2) * (2 : ℝ) ^ (-((n : ℝ) * (I2_star - δ))) := by
  have hdiv20 : ∀ n : ℕ, 20 * (n / 20) + n % 20 = n := fun n => by omega
  -- 1. `HX_n → HX_star`
  have ht_HX : Tendsto HX_n atTop (nhds HX_star) := by
    have h0 := tendsto_div_mod_ratio 6 1 20 1 (by norm_num)
    have h1 := tendsto_div_mod_ratio 7 0 20 1 (by norm_num)
    simp only [one_mul, zero_mul, add_zero, hdiv20] at h0 h1
    have hx := (continuous_entropyTerm.tendsto _).comp h0
    have hy := (continuous_entropyTerm.tendsto _).comp h1
    have ht := (hx.add hy).add hy
    have hl : η₂ (6 / 20) + η₂ (7 / 20) + η₂ (7 / 20) = HX_star := by
      unfold HX_star
      rw [show (6 / 20 : ℝ) = 3 / 10 by norm_num]
      ring
    rw [← hl]
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [HX_n, dif_pos (show 0 < n by omega), FiniteDistribution.entropyBits_eq_sum, Fin.sum_univ_three]
    simp only [witnessInput_apply]
    rfl
  -- 2. `HXgU1_n → HXgU1_star`
  have ht_HXgU1 : Tendsto HXgU1_n atTop (nhds HXgU1_star) := by
    have hw0 := tendsto_div_mod_ratio 10 1 20 1 (by norm_num)
    have hw1 := tendsto_div_mod_ratio 10 0 20 1 (by norm_num)
    have h0 := tendsto_div_mod_ratio 3 1 10 1 (by norm_num)
    have h1 := tendsto_div_mod_ratio 1 0 10 1 (by norm_num)
    have h2 := tendsto_div_mod_ratio 6 0 10 1 (by norm_num)
    simp only [one_mul, zero_mul, add_zero, hdiv20] at hw0 hw1 h0 h1 h2
    have hfalse := (((continuous_entropyTerm.tendsto _).comp h0).add
      ((continuous_entropyTerm.tendsto _).comp h1)).add ((continuous_entropyTerm.tendsto _).comp h2)
    have ht := (hw0.mul hfalse).add
      (hw1.mul (tendsto_const_nhds (x := η₂ (3 / 10) + η₂ (6 / 10) + η₂ (1 / 10))))
    simp only [Nat.cast_ofNat, Nat.cast_one] at ht
    have hl : (10 / 20 : ℝ) * (η₂ (3 / 10) + η₂ (1 / 10) + η₂ (6 / 10)) +
        (10 / 20 : ℝ) * (η₂ (3 / 10) + η₂ (6 / 10) + η₂ (1 / 10)) = HXgU1_star := by
      unfold HXgU1_star
      ring
    rw [← hl]
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 20] with n hn
    rw [HXgU1_n, dif_pos (show 0 < n by omega), FiniteInformation.conditionalEntropy_snd_fst,
      Fintype.sum_bool, add_comm]
    simp only [witnessCloud_apply, FiniteDistribution.entropyBits_eq_sum, Fin.sum_univ_three,
      witnessTrueRow_apply hn, witnessFalseRow_apply]
    rfl
  -- 3. `HU3gU12_n → HXgU1_star - HY2gU1_star`
  have ht_HU3 : Tendsto HU3gU12_n atTop (nhds (HXgU1_star - HY2gU1_star)) := by
    have hw0 := tendsto_div_mod_ratio 4 1 20 1 (by norm_num)
    have hw1 := tendsto_div_mod_ratio 9 0 20 1 (by norm_num)
    have hr0 := tendsto_div_mod_ratio 1 0 4 1 (by norm_num)
    simp only [one_mul, zero_mul, add_zero, hdiv20] at hw0 hw1 hr0
    have hlim := (hw0.mul (((Real.binEntropy_continuous.div_const (Real.log 2)).tendsto _).comp hr0)).add
      (hw1.mul (tendsto_const_nhds (x := h₂ (6 / 9))))
    simp only [Nat.cast_ofNat, Nat.cast_one] at hlim
    rw [← L2_entropy_identity]
    apply hlim.congr
    intro n
    rw [HU3gU12_n_eq n]
    rfl
  -- 4. `HU2gU13_n → HXgU1_star - HY2gU1_star`
  have ht_HU2 : Tendsto HU2gU13_n atTop (nhds (HXgU1_star - HY2gU1_star)) := by
    have hw0 := tendsto_div_mod_ratio 9 1 20 1 (by norm_num)
    have hw1 := tendsto_div_mod_ratio 4 0 20 1 (by norm_num)
    have hr0 := tendsto_div_mod_ratio 6 0 9 1 (by norm_num)
    simp only [one_mul, zero_mul, add_zero, hdiv20] at hw0 hw1 hr0
    have hlim := (hw0.mul (((Real.binEntropy_continuous.div_const (Real.log 2)).tendsto _).comp hr0)).add
      (hw1.mul (tendsto_const_nhds (x := h₂ (1 / 4))))
    rw [← L2_entropy_identity, add_comm]
    apply hlim.congr
    intro n
    rw [HU2gU13_n_eq n]
    rfl
  -- 5. Exponent of `pMatch n`: `expPM n = (den_ent - num_ent) → I23_star`
  let denEnt : ℕ → ℝ := fun n =>
    (((10 * (n / 20) + n % 20 : ℕ) : ℝ) / (n : ℝ)) *
      h₂ (((n / 20 : ℕ) : ℝ) / ((10 * (n / 20) + n % 20 : ℕ) : ℝ)) +
    (((10 * (n / 20) : ℕ) : ℝ) / (n : ℝ)) * h₂ (6 / 10)
  have ht_denEnt : Tendsto denEnt atTop
      (nhds ((10 / 20 : ℝ) * h₂ (1 / 10) + (10 / 20 : ℝ) * h₂ (6 / 10))) := by
    have hw0 : Tendsto (fun n => (((10 * (n / 20) + n % 20 : ℕ) : ℝ) / (n : ℝ))) atTop (nhds (10 / 20 : ℝ)) := by
      have h := tendsto_div_mod_ratio 10 1 20 1 (by norm_num)
      have heq : (fun n : ℕ => (((10 * (n / 20) + 1 * (n % 20) : ℕ) : ℝ) /
          ((20 * (n / 20) + 1 * (n % 20) : ℕ) : ℝ))) =
          fun n => (((10 * (n / 20) + n % 20 : ℕ) : ℝ) / (n : ℝ)) := by
        funext n; simp only [one_mul, hdiv20 n]
      rw [heq] at h; convert h using 2; try norm_num
    have hw1 : Tendsto (fun n => (((10 * (n / 20) : ℕ) : ℝ) / (n : ℝ))) atTop (nhds (10 / 20 : ℝ)) := by
      have h := tendsto_div_mod_ratio 10 0 20 1 (by norm_num)
      have heq : (fun n : ℕ => (((10 * (n / 20) + 0 * (n % 20) : ℕ) : ℝ) /
          ((20 * (n / 20) + 1 * (n % 20) : ℕ) : ℝ))) =
          fun n => (((10 * (n / 20) : ℕ) : ℝ) / (n : ℝ)) := by
        funext n; simp only [zero_mul, add_zero, one_mul, hdiv20 n]
      rw [heq] at h; convert h using 2; try norm_num
    have hr0 : Tendsto (fun n => (((n / 20 : ℕ) : ℝ) / ((10 * (n / 20) + n % 20 : ℕ) : ℝ))) atTop (nhds (1 / 10 : ℝ)) := by
      have h := tendsto_div_mod_ratio 1 0 10 1 (by norm_num)
      have heq : (fun n : ℕ => (((1 * (n / 20) + 0 * (n % 20) : ℕ) : ℝ) /
          ((10 * (n / 20) + 1 * (n % 20) : ℕ) : ℝ))) =
          fun n => (((n / 20 : ℕ) : ℝ) / ((10 * (n / 20) + n % 20 : ℕ) : ℝ)) := by
        funext n; simp only [one_mul, zero_mul, add_zero]
      rw [heq] at h; convert h using 2; try norm_num
    exact (hw0.mul (((Real.binEntropy_continuous.div_const (Real.log 2)).tendsto _).comp hr0)).add (hw1.mul tendsto_const_nhds)
  have ht_I23 : Tendsto (fun n => denEnt n - HU3gU12_n n) atTop (nhds I23_star) := by
    rw [← I23_entropy_identity, L2_entropy_identity]
    exact ht_denEnt.sub ht_HU3
  -- 6. `h(7k / n) → I2_star`
  have ht_I2 : Tendsto (fun n => h₂ (((7 * (n / 20) : ℕ) : ℝ) / (n : ℝ))) atTop (nhds I2_star) := by
    have hr : Tendsto (fun n => (((7 * (n / 20) : ℕ) : ℝ) / (n : ℝ))) atTop (nhds (7 / 20 : ℝ)) := by
      have h := tendsto_div_mod_ratio 7 0 20 1 (by norm_num)
      have heq : (fun n : ℕ => (((7 * (n / 20) + 0 * (n % 20) : ℕ) : ℝ) /
          ((20 * (n / 20) + 1 * (n % 20) : ℕ) : ℝ))) =
          fun n => (((7 * (n / 20) : ℕ) : ℝ) / (n : ℝ)) := by
        funext n; simp only [zero_mul, add_zero, one_mul, hdiv20 n]
      rw [heq] at h; convert h using 2; try norm_num
    exact ((Real.binEntropy_continuous.div_const (Real.log 2)).tendsto _).comp hr
  -- Combine all 6 eventual bounds!
  have e1 := (Metric.tendsto_atTop.mp ht_HX) δ hδ
  have e2 := (Metric.tendsto_atTop.mp ht_HXgU1) δ hδ
  have e3 := (Metric.tendsto_atTop.mp ht_HU3) δ hδ
  have e4 := (Metric.tendsto_atTop.mp ht_HU2) δ hδ
  have e5 := (Metric.tendsto_atTop.mp ht_I23) δ hδ
  have e6 := (Metric.tendsto_atTop.mp ht_I2) δ hδ
  obtain ⟨N1, hN1⟩ := e1; obtain ⟨N2, hN2⟩ := e2; obtain ⟨N3, hN3⟩ := e3
  obtain ⟨N4, hN4⟩ := e4; obtain ⟨N5, hN5⟩ := e5; obtain ⟨N6, hN6⟩ := e6
  refine ⟨max 20 (max N1 (max N2 (max N3 (max N4 (max N5 N6))))), le_max_left .., fun n hn => ?_⟩
  have hn20 : 20 ≤ n := le_trans (le_max_left ..) hn
  have h1 := hN1 n (by omega); have h2 := hN2 n (by omega); have h3 := hN3 n (by omega)
  have h4 := hN4 n (by omega); have h5 := hN5 n (by omega); have h6 := hN6 n (by omega)
  rw [Real.dist_eq, abs_lt] at h1 h2 h3 h4 h5 h6
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Derive `pMatch` bounds from `choose_bounds_binaryEntropy`
  have hk_pos : 0 < n / 20 := by omega
  have b_n1 := choose_bounds_h₂ (m := 4 * (n / 20) + n % 20) (a := n / 20) (by omega) (by omega)
  have b_n2 := choose_bounds_h₂ (m := 9 * (n / 20)) (a := 6 * (n / 20)) (by omega) (by omega)
  have b_d1 := choose_bounds_h₂ (m := 10 * (n / 20) + n % 20) (a := n / 20) (by omega) (by omega)
  have b_d2 := choose_bounds_h₂ (m := 10 * (n / 20)) (a := 6 * (n / 20)) (by omega) (by omega)
  have hr9 : ((6 * (n / 20) : ℕ) : ℝ) / ((9 * (n / 20) : ℕ) : ℝ) = 6 / 9 := by
    push_cast; have : ((n / 20 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos).ne'; field_simp [this]
  have hr10 : ((6 * (n / 20) : ℕ) : ℝ) / ((10 * (n / 20) : ℕ) : ℝ) = 6 / 10 := by
    push_cast; have : ((n / 20 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos).ne'; field_simp [this]
  rw [hr9] at b_n2; rw [hr10] at b_d2
  have hnum_exp : ((4 * (n / 20) + n % 20 : ℕ) : ℝ) *
        h₂ (((n / 20 : ℕ) : ℝ) / ((4 * (n / 20) + n % 20 : ℕ) : ℝ)) +
      ((9 * (n / 20) : ℕ) : ℝ) * h₂ (6 / 9) = (n : ℝ) * HU3gU12_n n := by
    rw [HU3gU12_n_eq n]; field_simp [hn_pos.ne']
  have hden_exp : ((10 * (n / 20) + n % 20 : ℕ) : ℝ) *
        h₂ (((n / 20 : ℕ) : ℝ) / ((10 * (n / 20) + n % 20 : ℕ) : ℝ)) +
      ((10 * (n / 20) : ℕ) : ℝ) * h₂ (6 / 10) = (n : ℝ) * denEnt n := by
    dsimp only [denEnt]; field_simp [hn_pos.ne']
  have hnum_le : (d3 n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * HU3gU12_n n) := by
    unfold d3; push_cast
    calc _ ≤ _ := mul_le_mul b_n1.2 b_n2.2 (Nat.cast_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ ((n : ℝ) * HU3gU12_n n) := by rw [← Real.rpow_add (by norm_num), hnum_exp]
  have hnum_ge : ((n + 1 : ℝ) ^ 4)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * HU3gU12_n n) ≤ (d3 n : ℝ) := by
    unfold d3; push_cast
    calc _ ≤ (((4 * (n / 20) + n % 20 : ℕ) + 1 : ℝ) ^ 2)⁻¹ * (2 : ℝ) ^ (((4 * (n / 20) + n % 20 : ℕ) : ℝ) *
              h₂ (((n / 20 : ℕ) : ℝ) / ((4 * (n / 20) + n % 20 : ℕ) : ℝ))) *
            ((((9 * (n / 20) : ℕ) + 1 : ℝ) ^ 2)⁻¹ * (2 : ℝ) ^ (((9 * (n / 20) : ℕ) : ℝ) * h₂ (6 / 9))) := by
          have hc1 : (((4 * (n / 20) + n % 20 : ℕ) + 1 : ℝ) ^ 2) ≤ (n + 1 : ℝ) ^ 2 := by
            refine pow_le_pow_left₀ (by positivity) ?_ 2; exact_mod_cast (show 4 * (n / 20) + n % 20 + 1 ≤ n + 1 by omega)
          have hc2 : (((9 * (n / 20) : ℕ) + 1 : ℝ) ^ 2) ≤ (n + 1 : ℝ) ^ 2 := by
            refine pow_le_pow_left₀ (by positivity) ?_ 2; exact_mod_cast (show 9 * (n / 20) + 1 ≤ n + 1 by omega)
          have hinv : ((n + 1 : ℝ) ^ 4)⁻¹ ≤
              (((4 * (n / 20) + n % 20 : ℕ) + 1 : ℝ) ^ 2)⁻¹ * ((((9 * (n / 20) : ℕ) + 1 : ℝ) ^ 2)⁻¹) := by
            rw [← mul_inv]
            refine inv_anti₀ (by positivity) ?_
            have : (n + 1 : ℝ) ^ 4 = (n + 1 : ℝ) ^ 2 * (n + 1 : ℝ) ^ 2 := by ring
            rw [this]
            exact mul_le_mul hc1 hc2 (by positivity) (by positivity)
          have hpow : (2 : ℝ) ^ ((n : ℝ) * HU3gU12_n n) =
              (2 : ℝ) ^ (((4 * (n / 20) + n % 20 : ℕ) : ℝ) *
                h₂ (((n / 20 : ℕ) : ℝ) / ((4 * (n / 20) + n % 20 : ℕ) : ℝ))) *
              (2 : ℝ) ^ (((9 * (n / 20) : ℕ) : ℝ) * h₂ (6 / 9)) := by
            rw [← Real.rpow_add (by norm_num), hnum_exp]
          rw [hpow]
          have hmul := mul_le_mul_of_nonneg_right hinv (by positivity : (0 : ℝ) ≤
            (2 : ℝ) ^ (((4 * (n / 20) + n % 20 : ℕ) : ℝ) *
              h₂ (((n / 20 : ℕ) : ℝ) / ((4 * (n / 20) + n % 20 : ℕ) : ℝ))) *
            (2 : ℝ) ^ (((9 * (n / 20) : ℕ) : ℝ) * h₂ (6 / 9)))
          linarith
      _ ≤ _ := mul_le_mul b_n1.1 b_n2.1 (by positivity) (by positivity)
  have hden_le : (Fintype.card (Ω3 n) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * denEnt n) := by
    rw [card_Ω3]; push_cast
    calc _ ≤ _ := mul_le_mul b_d1.2 b_d2.2 (Nat.cast_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ ((n : ℝ) * denEnt n) := by rw [← Real.rpow_add (by norm_num), hden_exp]
  have hden_ge : ((n + 1 : ℝ) ^ 4)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * denEnt n) ≤ (Fintype.card (Ω3 n) : ℝ) := by
    rw [card_Ω3]; push_cast
    calc _ ≤ (((10 * (n / 20) + n % 20 : ℕ) + 1 : ℝ) ^ 2)⁻¹ * (2 : ℝ) ^ (((10 * (n / 20) + n % 20 : ℕ) : ℝ) *
              h₂ (((n / 20 : ℕ) : ℝ) / ((10 * (n / 20) + n % 20 : ℕ) : ℝ))) *
            ((((10 * (n / 20) : ℕ) + 1 : ℝ) ^ 2)⁻¹ * (2 : ℝ) ^ (((10 * (n / 20) : ℕ) : ℝ) * h₂ (6 / 10))) := by
          have hc1 : (((10 * (n / 20) + n % 20 : ℕ) + 1 : ℝ) ^ 2) ≤ (n + 1 : ℝ) ^ 2 := by
            refine pow_le_pow_left₀ (by positivity) ?_ 2; exact_mod_cast (show 10 * (n / 20) + n % 20 + 1 ≤ n + 1 by omega)
          have hc2 : (((10 * (n / 20) : ℕ) + 1 : ℝ) ^ 2) ≤ (n + 1 : ℝ) ^ 2 := by
            refine pow_le_pow_left₀ (by positivity) ?_ 2; exact_mod_cast (show 10 * (n / 20) + 1 ≤ n + 1 by omega)
          have hinv : ((n + 1 : ℝ) ^ 4)⁻¹ ≤
              (((10 * (n / 20) + n % 20 : ℕ) + 1 : ℝ) ^ 2)⁻¹ * ((((10 * (n / 20) : ℕ) + 1 : ℝ) ^ 2)⁻¹) := by
            rw [← mul_inv]
            refine inv_anti₀ (by positivity) ?_
            have : (n + 1 : ℝ) ^ 4 = (n + 1 : ℝ) ^ 2 * (n + 1 : ℝ) ^ 2 := by ring
            rw [this]
            exact mul_le_mul hc1 hc2 (by positivity) (by positivity)
          have hpow : (2 : ℝ) ^ ((n : ℝ) * denEnt n) =
              (2 : ℝ) ^ (((10 * (n / 20) + n % 20 : ℕ) : ℝ) *
                h₂ (((n / 20 : ℕ) : ℝ) / ((10 * (n / 20) + n % 20 : ℕ) : ℝ))) *
              (2 : ℝ) ^ (((10 * (n / 20) : ℕ) : ℝ) * h₂ (6 / 10)) := by
            rw [← Real.rpow_add (by norm_num), hden_exp]
          rw [hpow]
          have hmul := mul_le_mul_of_nonneg_right hinv (by positivity : (0 : ℝ) ≤
            (2 : ℝ) ^ (((10 * (n / 20) + n % 20 : ℕ) : ℝ) *
              h₂ (((n / 20 : ℕ) : ℝ) / ((10 * (n / 20) + n % 20 : ℕ) : ℝ))) *
            (2 : ℝ) ^ (((10 * (n / 20) : ℕ) : ℝ) * h₂ (6 / 10)))
          linarith
      _ ≤ _ := mul_le_mul b_d1.1 b_d2.1 (by positivity) (by positivity)
  -- Receiver 2/3 binomial lower bound
  have b_rec2 := (choose_bounds_h₂ (m := n) (a := 7 * (n / 20)) (by omega) (by omega)).1
  have := nonempty_Ω3 hn20
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · -- Lower bound on `pMatch n`
    unfold pMatch
    calc ((n + 1 : ℝ) ^ 4)⁻¹ * (2 : ℝ) ^ (-((n : ℝ) * (I23_star + δ)))
      _ ≤ ((n + 1 : ℝ) ^ 4)⁻¹ * (2 : ℝ) ^ (-((n : ℝ) * (denEnt n - HU3gU12_n n))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hle := mul_le_mul_of_nonneg_left (show denEnt n - HU3gU12_n n ≤ I23_star + δ by linarith [h5.2]) hn_pos.le
          linarith
      _ = (((n + 1 : ℝ) ^ 4)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * HU3gU12_n n)) /
            ((2 : ℝ) ^ ((n : ℝ) * denEnt n)) := by
          rw [mul_div_assoc, ← Real.rpow_sub (by norm_num)]; congr 2; ring
      _ ≤ (d3 n : ℝ) / (Fintype.card (Ω3 n) : ℝ) :=
          div_le_div₀ (by positivity) hnum_ge (Nat.cast_pos.mpr Fintype.card_pos) hden_le
  · -- Upper bound on `pMatch n`
    unfold pMatch
    calc (d3 n : ℝ) / (Fintype.card (Ω3 n) : ℝ)
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * HU3gU12_n n) /
            (((n + 1 : ℝ) ^ 4)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * denEnt n)) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = ((n + 1 : ℝ) ^ 4) * (2 : ℝ) ^ (-((n : ℝ) * (denEnt n - HU3gU12_n n))) := by
          rw [div_mul_eq_div_div, div_inv_eq_mul, mul_comm _ ((n + 1 : ℝ) ^ 4),
            mul_div_assoc, ← Real.rpow_sub (by norm_num)]; congr 2; ring
      _ ≤ ((n + 1 : ℝ) ^ 4) * (2 : ℝ) ^ (-((n : ℝ) * (I23_star - δ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hle := mul_le_mul_of_nonneg_left (show I23_star - δ ≤ denEnt n - HU3gU12_n n by linarith [h5.1]) hn_pos.le
          linarith
  · -- Upper bound on `1 / C(n, 7k)`
    calc (1 : ℝ) / (Nat.choose n (7 * (n / 20)) : ℝ)
      _ ≤ 1 / (((n + 1 : ℝ) ^ 2)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * h₂ (((7 * (n / 20) : ℕ) : ℝ) / (n : ℝ)))) :=
          one_div_le_one_div_of_le (by positivity) b_rec2
      _ = ((n + 1 : ℝ) ^ 2) * (2 : ℝ) ^ (-((n : ℝ) * h₂ (((7 * (n / 20) : ℕ) : ℝ) / (n : ℝ)))) := by
          rw [div_mul_eq_div_div, div_inv_eq_mul, one_mul, Real.rpow_neg (by norm_num), div_eq_mul_inv]
      _ ≤ ((n + 1 : ℝ) ^ 2) * (2 : ℝ) ^ (-((n : ℝ) * (I2_star - δ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hle := mul_le_mul_of_nonneg_left (show I2_star - δ ≤ h₂ (((7 * (n / 20) : ℕ) : ℝ) / (n : ℝ)) by linarith [h6.1]) hn_pos.le
          linarith

end

end InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport
