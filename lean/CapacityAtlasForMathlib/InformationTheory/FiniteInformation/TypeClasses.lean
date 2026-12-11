/-
Copyright 2026 the agentic-information-theory contributors
SPDX-License-Identifier: Apache-2.0

Adapted from gokhanmergen/agentic-information-theory at 9ccdd654b096ee8e245964f1b67731eaf3e7b42b.
Upstream file: `lean/InfoTheory/Bridge/MethodOfTypes.lean`.
Only the finite type-class estimates used by the coding proof are included.
-/

import CapacityAtlasForMathlib.InformationTheory.InformationDensity
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.DomMulAct

open scoped BigOperators Nat
namespace CapacityAtlas.MethodOfTypes

variable {α : Type*} [Fintype α]

/-- Empirical count of a symbol in a word. -/
@[capacity_shared_api]
noncomputable def typeCount {n : ℕ} (x : Fin n → α) (a : α) : ℕ :=
  Nat.card {i // x i = a}

omit [Fintype α] in
/-- A symbol count as the cardinality of its fiber. -/
@[capacity_shared_api]
theorem typeCount_eq_card [DecidableEq α] {n : ℕ} (x : Fin n → α) (a : α) :
    typeCount x a = (Finset.univ.filter (fun i : Fin n => x i = a)).card := by
  rw [typeCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The symbol counts partition the positions of a word. -/
@[capacity_shared_api]
theorem sum_typeCount {n : ℕ} (x : Fin n → α) :
    ∑ a : α, typeCount x a = n := by
  classical
  simp_rw [typeCount_eq_card]
  simpa using (Finset.card_eq_sum_card_fiberwise (f := x)
    (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset α))
    (fun _ _ => Finset.mem_univ _)).symm

omit [Fintype α] in
private lemma typeCount_le {n : ℕ} (x : Fin n → α) (a : α) : typeCount x a ≤ n := by
  classical
  simpa only [typeCount, Nat.card_eq_fintype_card, Fintype.card_fin] using
    Fintype.card_subtype_le (fun i ↦ x i = a)

/-- Empirical type of a nonempty word, obtained by sampling a uniform position. -/
@[capacity_shared_api]
noncomputable def empiricalType {n : ℕ} (hn : 0 < n) (x : Fin n → α) : FiniteDistribution α := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact (FiniteDistribution.uniform (Fin n)).map x

/-- The empirical mass is the relative frequency of its symbol. -/
@[capacity_shared_api]
theorem empiricalType_apply {n : ℕ} (hn : 0 < n) (x : Fin n → α) (a : α) :
    empiricalType hn x a = (typeCount x a : ℝ) / (n : ℝ) := by
  classical
  change (∑ _i : Fin n with x _i = a, (Fintype.card (Fin n) : ℝ)⁻¹) = _
  simp only [Finset.sum_const, nsmul_eq_mul, Fintype.card_fin, typeCount_eq_card, div_eq_mul_inv]

/-- A law equals the empirical law if its masses are the indicated relative frequencies. -/
@[capacity_shared_api]
theorem empiricalType_eq_of_counts [DecidableEq α] {n : ℕ} (hn : 0 < n)
    (x : Fin n → α) (P : FiniteDistribution α)
    (h : ∀ a, (Finset.univ.filter (fun i => x i = a)).card / (n : ℝ) = P a) :
    empiricalType hn x = P := by
  ext a
  rw [empiricalType_apply, typeCount_eq_card]
  exact h a

/-- Type class of sequences with the given empirical distribution. -/
@[capacity_shared_api]
noncomputable def typeClass {n : ℕ} (hn : 0 < n) (P : FiniteDistribution α) :
    Finset (Fin n → α) :=
  by classical exact Finset.univ.filter (fun x => empiricalType hn x = P)

/-- All empirical types of words of length `n`. -/
@[capacity_shared_api]
noncomputable def typesSet (α : Type*) [Fintype α] {n : ℕ} (hn : 0 < n) :
    Finset (FiniteDistribution α) :=
  by classical exact Finset.univ.image (empiricalType hn)

/-- Empirical types agree exactly when all symbol counts agree. -/
@[capacity_shared_api]
theorem empiricalType_eq_iff {n : ℕ} (hn : 0 < n) (x y : Fin n → α) :
    empiricalType hn x = empiricalType hn y ↔ ∀ a : α, typeCount x a = typeCount y a := by
  constructor
  · intro h a
    have hmass := congrArg (fun P : FiniteDistribution α => P a) h
    rw [empiricalType_apply, empiricalType_apply] at hmass
    exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0)).mp hmass
  · intro h
    ext a
    rw [empiricalType_apply, empiricalType_apply, h a]

/-- The number of empirical types is at most `(n + 1) ^ |α|`. -/
@[capacity_shared_api]
theorem card_typesSet_le (α : Type*) [Fintype α] {n : ℕ} (hn : 0 < n) :
    (typesSet α hn).card ≤ (n + 1) ^ (Fintype.card α) := by
  classical
  have represented (P : typesSet α hn) : ∃ x, empiricalType hn x = P.val := by
    simpa only [typesSet, Finset.mem_image, Finset.mem_univ, true_and] using P.property
  choose word hword using represented
  let counts (P : typesSet α hn) (a : α) : Fin (n + 1) :=
    ⟨typeCount (word P) a, Nat.lt_succ_of_le (typeCount_le _ _)⟩
  have hinj : Function.Injective counts := by
    intro P Q h
    apply Subtype.ext
    rw [← hword P, ← hword Q, empiricalType_eq_iff]
    exact fun a ↦ congrArg Fin.val (congrFun h a)
  simpa using Fintype.card_le_of_injective counts hinj

private lemma prod_comp_eq_prod_pow_typeCount {n : ℕ} (x : Fin n → α) (f : α → ℝ) :
    ∏ i : Fin n, f (x i) = ∏ a : α, (f a) ^ (typeCount x a) := by
  classical
  simpa only [Finset.prod_const, typeCount_eq_card] using
    (Finset.prod_fiberwise' Finset.univ x f).symm

/-- Summing the information content of symbols under their empirical law gives blocklength times entropy. -/
@[capacity_shared_api]
theorem sum_neg_logb_of_empiricalType_eq {n : ℕ} {x : Fin n → α} {P : FiniteDistribution α}
    (hn : 0 < n) (h : empiricalType hn x = P) :
    ∑ i, -Real.logb 2 (P (x i)) = n * P.entropyBits := by
  classical
  rw [FiniteDistribution.entropyBits_eq_sum, Finset.mul_sum,
    ← Finset.sum_fiberwise' Finset.univ x (fun a ↦ -Real.logb 2 (P a))]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hp : (n : ℝ) * P a = (typeCount x a : ℝ) := by
    rw [← h, empiricalType_apply, mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne']
  rw [typeCount_eq_card] at hp
  rw [← hp]
  ring

/-- Under the i.i.d. law of its empirical type, each word has mass `2^(-n H(P))`. -/
@[capacity_shared_api]
theorem iid_apply_of_empiricalType_eq {n : ℕ} (hn : 0 < n) {x : Fin n → α}
    {P : FiniteDistribution α} (hx : empiricalType hn x = P) :
    P.iid n x = (2 : ℝ) ^ (-((n : ℝ) * P.entropyBits)) := by
  subst P
  rw [FiniteDistribution.entropyBits_eq_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
    Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  change (∏ i : Fin n, empiricalType hn x (x i)) = _
  rw [prod_comp_eq_prod_pow_typeCount]
  refine Finset.prod_congr rfl fun a _ => ?_
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmul : (n : ℝ) * empiricalType hn x a = (typeCount x a : ℝ) := by
    rw [empiricalType_apply, mul_div_cancel₀ _ hn_pos.ne']
  rw [show -((n : ℝ) * (-empiricalType hn x a * Real.logb 2 (empiricalType hn x a))) =
    (typeCount x a : ℝ) * Real.logb 2 (empiricalType hn x a) by rw [← hmul]; ring]
  by_cases hc : typeCount x a = 0
  · simp [hc]
  · have hpos : 0 < empiricalType hn x a := by
      rw [empiricalType_apply]
      exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)) hn_pos
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hpos,
      Real.rpow_natCast]

private lemma typeClass_prob_eq {n : ℕ} (hn : 0 < n) (P : FiniteDistribution α) :
    ∑ x ∈ typeClass hn P, P.iid n x =
      ((typeClass hn P).card : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * P.entropyBits)) := by
  classical
  have hconst (x : Fin n → α) (hx : x ∈ typeClass hn P) :
      P.iid n x = (2 : ℝ) ^ (-((n : ℝ) * P.entropyBits)) :=
    iid_apply_of_empiricalType_eq hn (Finset.mem_filter.mp hx).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

/-- **Type Class Cardinality Upper Bound** (Cover & Thomas, Theorem 11.1.3):
    `|T(P)| ≤ 2^{n H(P)}`. -/
@[capacity_shared_api]
theorem typeClass_card_le {n : ℕ} (hn : 0 < n) (P : FiniteDistribution α) :
    ((typeClass hn P).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * P.entropyBits) := by
  have hsum_le : ∑ x ∈ typeClass hn P, (P.iid n) x ≤ 1 := by
    calc ∑ x ∈ typeClass hn P, (P.iid n) x
      _ ≤ ∑ x : Fin n → α, (P.iid n) x :=
          Finset.sum_le_univ_sum_of_nonneg fun x => (P.iid n).nonnegative x
      _ = 1 := (P.iid n).sum_probability
  rw [typeClass_prob_eq hn P] at hsum_le
  rwa [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    mul_inv_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _), one_mul] at hsum_le

/-- A type class is the orbit of its word under position permutations. -/
private lemma typeClass_card_mul_prod_factorial {n : ℕ} (hn : 0 < n) (x₀ : Fin n → α) :
    (typeClass hn (empiricalType hn x₀)).card * ∏ a : α, (typeCount x₀ a)! = n ! := by
  classical
  let G := (Equiv.Perm (Fin n))ᵈᵐᵃ
  have card_fiber (x : Fin n → α) (a : α) :
      Fintype.card {i // x i = a} = typeCount x a := by
    exact Nat.card_eq_fintype_card.symm
  have orbit : ↑(typeClass hn (empiricalType hn x₀)) = MulAction.orbit G x₀ := by
    ext x
    simp only [Finset.mem_coe, typeClass, Finset.mem_filter, Finset.mem_univ, true_and,
      empiricalType_eq_iff, MulAction.mem_orbit_iff]
    constructor
    · intro h
      let e (a : α) : {i // x i = a} ≃ {i // x₀ i = a} :=
        Fintype.equivOfCardEq (by simpa only [card_fiber] using h a)
      exact ⟨DomMulAct.mk (Equiv.ofFiberEquiv e), funext (Equiv.ofFiberEquiv_map e)⟩
    · rintro ⟨σ, rfl⟩ a
      rw [← card_fiber, ← card_fiber]
      exact Fintype.card_congr ((DomMulAct.mk.symm σ).subtypeEquiv (fun _ => Iff.rfl))
  have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G x₀)
  rw [Nat.card_prod, ← orbit, Nat.card_coe_set_eq, Set.ncard_coe_finset] at h
  have stab := Nat.card_congr (DomMulAct.stabilizerMulEquiv x₀).toEquiv
  rw [← Nat.card_congr MulOpposite.opEquiv, Nat.card_pi] at stab
  simp_rw [Nat.card_eq_fintype_card, Fintype.card_perm, card_fiber] at stab
  rw [stab] at h
  have group := Nat.card_congr (DomMulAct.mk : Equiv.Perm (Fin n) ≃ G)
  rw [← group, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at h
  exact h

/-- Elementary natural-number inequality `p! * p^q ≤ q! * p^p`, used to prove that
    `P^n(T(Q)) ≤ P^n(T(P))` for every empirical type `Q` (Cover & Thomas, Lemma 11.1.3). -/
private lemma factorial_mul_pow_le (p q : ℕ) : p ! * p ^ q ≤ q ! * p ^ p := by
  rcases le_total p q with h | h
  · calc
      _ = (p ! * p ^ (q - p)) * p ^ p := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.factorial_mul_pow_sub_le_factorial h)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    calc
      _ = (q ! * (q + 1).ascFactorial d) * (q + d) ^ q := by rw [Nat.factorial_mul_ascFactorial]
      _ ≤ (q ! * (q + d) ^ d) * (q + d) ^ q := by gcongr; exact Nat.ascFactorial_le_pow_add q d
      _ = _ := by rw [pow_add]; ring

/-- **Maximum-Likelihood Property of Type Classes** (Cover & Thomas, Lemma 11.1.3):
    for any two empirical types `P, Q ∈ 𝒫_n(α)`, `P^n(T(Q)) ≤ P^n(T(P))`. -/
private lemma typeClass_prob_le_self {n : ℕ} (hn : 0 < n) (xP xQ : Fin n → α) :
    ∑ x ∈ typeClass hn (empiricalType hn xQ), ((empiricalType hn xP).iid n) x ≤
      ∑ x ∈ typeClass hn (empiricalType hn xP), ((empiricalType hn xP).iid n) x := by
  classical
  let P := empiricalType hn xP
  let Q := empiricalType hn xQ
  -- Step 1: Natural-number multinomial inequality
  have hprod_nat : ∏ a : α, ((typeCount xP a)! * (typeCount xP a) ^ (typeCount xQ a)) ≤
      ∏ a : α, ((typeCount xQ a)! * (typeCount xP a) ^ (typeCount xP a)) :=
    Finset.prod_le_prod (fun _ _ => by positivity) fun a _ =>
      factorial_mul_pow_le (typeCount xP a) (typeCount xQ a)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod_nat
  have hmult_nat :
      (typeClass hn Q).card * ∏ a : α, (typeCount xP a) ^ (typeCount xQ a) ≤
        (typeClass hn P).card * ∏ a : α, (typeCount xP a) ^ (typeCount xP a) := by
    have hmul := Nat.mul_le_mul_left ((typeClass hn Q).card * (typeClass hn P).card) hprod_nat
    have hQfac := typeClass_card_mul_prod_factorial hn xQ
    have hPfac := typeClass_card_mul_prod_factorial hn xP
    have hlhs : (typeClass hn Q).card * (typeClass hn P).card *
        ((∏ a : α, (typeCount xP a)!) * ∏ a : α, (typeCount xP a) ^ (typeCount xQ a)) =
        n ! * ((typeClass hn Q).card * ∏ a : α, (typeCount xP a) ^ (typeCount xQ a)) := by
      calc (typeClass hn Q).card * (typeClass hn P).card *
            ((∏ a : α, (typeCount xP a)!) * ∏ a : α, (typeCount xP a) ^ (typeCount xQ a))
        _ = ((typeClass hn P).card * ∏ a : α, (typeCount xP a)!) *
              ((typeClass hn Q).card * ∏ a : α, (typeCount xP a) ^ (typeCount xQ a)) := by ring
        _ = n ! * ((typeClass hn Q).card * ∏ a : α, (typeCount xP a) ^ (typeCount xQ a)) := by
            rw [hPfac]
    have hrhs : (typeClass hn Q).card * (typeClass hn P).card *
        ((∏ a : α, (typeCount xQ a)!) * ∏ a : α, (typeCount xP a) ^ (typeCount xP a)) =
        n ! * ((typeClass hn P).card * ∏ a : α, (typeCount xP a) ^ (typeCount xP a)) := by
      calc (typeClass hn Q).card * (typeClass hn P).card *
            ((∏ a : α, (typeCount xQ a)!) * ∏ a : α, (typeCount xP a) ^ (typeCount xP a))
        _ = ((typeClass hn Q).card * ∏ a : α, (typeCount xQ a)!) *
              ((typeClass hn P).card * ∏ a : α, (typeCount xP a) ^ (typeCount xP a)) := by ring
        _ = n ! * ((typeClass hn P).card * ∏ a : α, (typeCount xP a) ^ (typeCount xP a)) := by
            rw [hQfac]
    rw [hlhs, hrhs] at hmul
    exact Nat.le_of_mul_le_mul_left hmul (Nat.factorial_pos n)
  -- Step 2: Evaluate both sums as `|T(R)| * (∏ (p a)^(r a)) / n^n`
  have hsum_eval : ∀ xR : Fin n → α,
      ∑ x ∈ typeClass hn (empiricalType hn xR), (P.iid n) x =
        (((typeClass hn (empiricalType hn xR)).card *
          ∏ a : α, (typeCount xP a) ^ (typeCount xR a) : ℕ) : ℝ) / (n : ℝ) ^ n := by
    intro xR
    have hconst : ∀ x ∈ typeClass hn (empiricalType hn xR),
        (P.iid n) x =
          ((∏ a : α, (typeCount xP a) ^ (typeCount xR a) : ℕ) : ℝ) / (n : ℝ) ^ n := by
      intro x hx
      simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hcnt : ∀ a : α, typeCount x a = typeCount xR a := (empiricalType_eq_iff hn x xR).mp hx
      change ∏ i : Fin n, P (x i) = _
      rw [prod_comp_eq_prod_pow_typeCount]
      simp_rw [hcnt]
      dsimp only [P]
      simp_rw [empiricalType_apply]
      simp_rw [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, sum_typeCount]
      push_cast
      rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, mul_div_assoc]
  rw [hsum_eval xQ, hsum_eval xP]
  have hnn_pos : (0 : ℝ) < (n : ℝ) ^ n := by positivity
  exact div_le_div_of_nonneg_right (by exact_mod_cast hmult_nat) (le_of_lt hnn_pos)

/-- **Type Class Cardinality Lower Bound** (Cover & Thomas, Theorem 11.1.3):
    for any empirical type `P ∈ 𝒫_n(α)`,
    `((n + 1)^{|α|})⁻¹ * 2^{n H(P)} ≤ |T(P)|`. -/
@[capacity_shared_api]
theorem typeClass_card_ge {n : ℕ} (hn : 0 < n) {P : FiniteDistribution α} (hP : P ∈ typesSet α hn) :
    ((n + 1 : ℝ) ^ (Fintype.card α))⁻¹ * (2 : ℝ) ^ ((n : ℝ) * P.entropyBits) ≤
      ((typeClass hn P).card : ℝ) := by
  classical
  simp only [typesSet, Finset.mem_image, Finset.mem_univ, true_and] at hP
  obtain ⟨xP, rfl⟩ := hP
  -- Partition `Fin n → α` by empirical type
  have hpart : (∑ Q ∈ typesSet α hn, ∑ x ∈ typeClass hn Q,
      ((empiricalType hn xP).iid n) x) = 1 := by
    unfold typesSet typeClass
    rw [Finset.sum_fiberwise_of_maps_to (fun x hx ↦ Finset.mem_image_of_mem (empiricalType hn) hx)]
    exact ((empiricalType hn xP).iid n).sum_probability
  -- Bound each type class probability by `P^n(T(P))`
  have hle_max : ∀ Q ∈ typesSet α hn,
      ∑ x ∈ typeClass hn Q, ((empiricalType hn xP).iid n) x ≤
        ∑ x ∈ typeClass hn (empiricalType hn xP), ((empiricalType hn xP).iid n) x := by
    intro Q hQ
    simp only [typesSet, Finset.mem_image, Finset.mem_univ, true_and] at hQ
    obtain ⟨xQ, rfl⟩ := hQ
    exact typeClass_prob_le_self hn xP xQ
  have hprob_nonneg : 0 ≤ ∑ x ∈ typeClass hn (empiricalType hn xP),
      ((empiricalType hn xP).iid n) x :=
    Finset.sum_nonneg fun x _ => ((empiricalType hn xP).iid n).nonnegative x
  have hcard_types : ((typesSet α hn).card : ℝ) ≤ (n + 1 : ℝ) ^ (Fintype.card α) := by
    exact_mod_cast card_typesSet_le α hn
  have h1_le : 1 ≤ ((n + 1 : ℝ) ^ (Fintype.card α)) *
      ∑ x ∈ typeClass hn (empiricalType hn xP), ((empiricalType hn xP).iid n) x := by
    calc (1 : ℝ)
      _ = ∑ Q ∈ typesSet α hn, ∑ x ∈ typeClass hn Q,
            ((empiricalType hn xP).iid n) x := hpart.symm
      _ ≤ ∑ _Q ∈ typesSet α hn, ∑ x ∈ typeClass hn (empiricalType hn xP),
            ((empiricalType hn xP).iid n) x := Finset.sum_le_sum hle_max
      _ = ((typesSet α hn).card : ℝ) * ∑ x ∈ typeClass hn (empiricalType hn xP),
            ((empiricalType hn xP).iid n) x := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n + 1 : ℝ) ^ (Fintype.card α)) * ∑ x ∈ typeClass hn (empiricalType hn xP),
            ((empiricalType hn xP).iid n) x :=
          mul_le_mul_of_nonneg_right hcard_types hprob_nonneg
  have hden_pos : (0 : ℝ) < (n + 1 : ℝ) ^ (Fintype.card α) := by positivity
  have hprob_ge : ((n + 1 : ℝ) ^ (Fintype.card α))⁻¹ ≤
      ∑ x ∈ typeClass hn (empiricalType hn xP), ((empiricalType hn xP).iid n) x := by
    rw [inv_le_iff_one_le_mul₀' hden_pos]
    exact h1_le
  rwa [typeClass_prob_eq hn _, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)] at hprob_ge

end CapacityAtlas.MethodOfTypes
