/-
Copyright 2026 the agentic-information-theory contributors
SPDX-License-Identifier: Apache-2.0

Adapted from gokhanmergen/agentic-information-theory at 9ccdd654b096ee8e245964f1b67731eaf3e7b42b.
Upstream file: lean/InfoTheory/Solutions/DegradedMessageSetsBcThreeReceiversSupport/CoveringLemmas.lean.
Imports and declaration metadata adapted for Capacity Atlas.
-/

import CapacityAtlas.Proofs.ThreeReceiverDegradedMessages.Channel
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Probability.Distributions.Uniform

/-!
# Abstract Covering, Inverse-Second-Moment, Tie-Breaking, and Erasure Chebyshev Lemmas

Finite covering and concentration estimates for the code construction on `W_eb`.

1. `matching_empty_prob_le` (**Lemma 1**): pairwise-independent matching + Chebyshev bound
   `Pr(M = ∅) ≤ 1 / (N₂ * N₃ * p)` for any biregular bipartite relation `rel : Ω₂ → Ω₃ → Prop`.
2. `covered_fraction_tail_le` (**Lemma 2a**): moment-generating function induction (at `t = 1 / p`,
   via convexity of `exp` on `[0, 1]`) giving `Pr(covFrac < K * p / 4) ≤ (9 / 10)^K` whenever
   `K * p ≤ 1`.
3. `binomial_inv_sq_le` (**Lemma 2b**): `∑_{j=0}^m C(m, j) r^j (1-r)^{m-j} / (1 + j)^2 ≤ 2 / ((m+1)^2 r^2)`.
4. `inv_sq_Srest_le` (**Lemma 2 combined**):
   `E[1 / (1 + S_rest)^2] ≤ 32 / ((m + 1)^2 * K^2 * p^2) + (9 / 10)^K`.
5. Pointwise tie-breaking domination lemmas (`tieBreak_single_le`, `tieBreak_distinct_le`,
   `tieBreak_collide_le`) for single messages, non-colliding pairs (Events 3a/4a), and colliding
   pairs (Events 3b/4b).
6. `erasure_chebyshev_tail`: weighted Bernoulli Chebyshev concentration under `erasurePattern` for
   Receiver 1 error Events 1, 2, 3a, 3b, 4a, 4b.
-/

open scoped BigOperators Nat
open InfoTheory CapacityAtlas

namespace InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport

noncomputable section

/-! ### Uniform expectations over codebooks -/

/-- Uniform average over a finite type. -/
scoped notation "finAvg" => (Finset.expect (M := ℝ) Finset.univ)

@[capacity_api]
lemma finAvg_mul_const {ι : Type*} [Fintype ι] (c : ℝ) (f : ι → ℝ) :
    finAvg (fun x => c * f x) = c * finAvg f :=
  Finset.mul_expect _ _ _ |>.symm

@[capacity_api]
lemma finAvg_mono {ι : Type*} [Fintype ι] {f g : ι → ℝ} (h : ∀ x, f x ≤ g x) :
    finAvg f ≤ finAvg g :=
  Finset.expect_le_expect fun x _ => h x

@[capacity_api]
lemma finAvg_nonneg {ι : Type*} [Fintype ι] {f : ι → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ finAvg f :=
  Finset.expect_nonneg fun x _ => h x

@[capacity_api]
lemma finAvg_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    finAvg f = finAvg (fun a => finAvg (fun b => f (a, b))) := by
  rw [← Finset.expect_product, Finset.univ_product_univ]

@[capacity_api]
lemma finAvg_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    finAvg (fun a => f (e a)) = finAvg f :=
  Fintype.expect_equiv e _ _ (fun _ => rfl)

@[capacity_api]
lemma finAvg_mul_indep {α β : Type*} [Fintype α] [Fintype β] (f : α → ℝ) (g : β → ℝ) :
    finAvg (fun p : α × β => f p.1 * g p.2) = finAvg f * finAvg g := by
  rw [finAvg_prod]
  have h1 : (fun a => finAvg (fun b => f a * g b)) = fun a => f a * finAvg g := by
    funext a; exact finAvg_mul_const (f a) g
  rw [h1]
  have h2 : (fun a => f a * finAvg g) = fun a => finAvg g * f a := by funext a; ring
  rw [h2, finAvg_mul_const, mul_comm]

/-- Cauchy–Schwarz / Jensen for `finAvg`: `(finAvg f)^2 ≤ finAvg (f^2)`. -/
@[capacity_api]
lemma sq_finAvg_le_finAvg_sq {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    (finAvg f) ^ 2 ≤ finAvg (fun x => (f x) ^ 2) := by
  have hnn : 0 ≤ finAvg (fun x => (f x - finAvg f) ^ 2) := finAvg_nonneg fun _ => sq_nonneg _
  have hexp : finAvg (fun x => (f x - finAvg f) ^ 2) =
      finAvg (fun x => (f x) ^ 2) - (finAvg f) ^ 2 := by
    have h1 : (fun x => (f x - finAvg f) ^ 2) =
        fun x => ((f x) ^ 2 + (-2 * finAvg f) * f x) + (finAvg f) ^ 2 := by
      funext x; ring
    rw [h1, Finset.expect_add_distrib, Finset.expect_add_distrib, finAvg_mul_const, Fintype.expect_const]
    ring
  linarith

/-- A uniformly sampled function is uniform at any coordinate. -/
@[capacity_api]
lemma finAvg_pi_coord {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (i : ι) (g : α → ℝ) : finAvg (fun f : ι → α => g (f i)) = finAvg g := by
  rw [← finAvg_equiv (Equiv.funSplitAt i α).symm, finAvg_prod]
  simp [Equiv.funSplitAt, Equiv.piSplitAt]

/-- Two distinct coordinates of a uniformly sampled function are independent and uniform. -/
@[capacity_api]
lemma finAvg_pi_two_coords {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    {i j : ι} (hne : i ≠ j) (g : α → α → ℝ) :
    finAvg (fun f : ι → α => g (f i) (f j)) = finAvg (fun a => finAvg (g a)) := by
  rw [← finAvg_equiv (Equiv.funSplitAt i α).symm, finAvg_prod]
  simp only [Equiv.funSplitAt, Equiv.piSplitAt, Equiv.coe_fn_symm_mk, ↓reduceDIte,
    dif_neg hne.symm]
  exact congrArg (fun f : α → ℝ => finAvg f) (funext fun a =>
    finAvg_pi_coord (⟨j, hne.symm⟩ : {k // k ≠ i}) (g a))

/-! ### 1. Lemma 1: Pairwise-Independent Matching & Chebyshev Bound -/

section Biregular

variable {Ω₂ Ω₃ : Type*} [Fintype Ω₂] [Fintype Ω₃] [Nonempty Ω₂] [Nonempty Ω₃]
variable [DecidableEq Ω₂] [DecidableEq Ω₃]
variable (rel : Ω₂ → Ω₃ → Prop) [DecidableRel rel]

/-- Matching pairs `(j, k)` between codebooks `c₂ : Fin N₂ → Ω₂` and `c₃ : Fin N₃ → Ω₃`. -/
def matchSet {N₂ N₃ : ℕ} (c₂ : Fin N₂ → Ω₂) (c₃ : Fin N₃ → Ω₃) : Finset (Fin N₂ × Fin N₃) :=
  Finset.univ.filter (fun jk => rel (c₂ jk.1) (c₃ jk.2))

omit [DecidableEq Ω₂] [DecidableEq Ω₃] in
@[capacity_api]
lemma biregular_ratio_eq {d₂ d₃ : ℕ}
    (hd₃ : ∀ u₂ : Ω₂, (Finset.univ.filter (fun u₃ => rel u₂ u₃)).card = d₃)
    (hd₂ : ∀ u₃ : Ω₃, (Finset.univ.filter (fun u₂ => rel u₂ u₃)).card = d₂) :
    (d₃ : ℝ) / (Fintype.card Ω₃ : ℝ) = (d₂ : ℝ) / (Fintype.card Ω₂ : ℝ) := by
  have hcount : Fintype.card Ω₂ * d₃ = Fintype.card Ω₃ * d₂ := by
    have h1 : ∑ u₂ : Ω₂, (Finset.univ.filter (fun u₃ => rel u₂ u₃)).card =
        Fintype.card Ω₂ * d₃ := by simp [hd₃]
    have h2 : ∑ u₃ : Ω₃, (Finset.univ.filter (fun u₂ => rel u₂ u₃)).card =
        Fintype.card Ω₃ * d₂ := by simp [hd₂]
    have h3 : ∑ u₂ : Ω₂, (Finset.univ.filter (fun u₃ => rel u₂ u₃)).card =
        ∑ u₃ : Ω₃, (Finset.univ.filter (fun u₂ => rel u₂ u₃)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    omega
  have h2pos : (Fintype.card Ω₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h3pos : (Fintype.card Ω₃ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [div_eq_div_iff h3pos h2pos]
  have hcast : (Fintype.card Ω₂ : ℝ) * (d₃ : ℝ) = (Fintype.card Ω₃ : ℝ) * (d₂ : ℝ) := by
    exact_mod_cast hcount
  linarith

omit [DecidableEq Ω₂] [DecidableEq Ω₃] in
/-- **Lemma 1 (Pairwise-Independent Matching & Chebyshev)**:
    For any biregular relation with matching probability `p = d₃ / |Ω₃| = d₂ / |Ω₂| > 0`,
    `Pr(matchSet c₂ c₃ = ∅) ≤ 1 / (N₂ * N₃ * p)`. -/
@[capacity_api]
theorem matching_empty_prob_le {N₂ N₃ d₂ d₃ : ℕ} (hN₂ : 0 < N₂) (hN₃ : 0 < N₃) (hd₃_pos : 0 < d₃)
    (hd₃ : ∀ u₂ : Ω₂, (Finset.univ.filter (fun u₃ => rel u₂ u₃)).card = d₃)
    (hd₂ : ∀ u₃ : Ω₃, (Finset.univ.filter (fun u₂ => rel u₂ u₃)).card = d₂) :
    let p : ℝ := (d₃ : ℝ) / (Fintype.card Ω₃ : ℝ)
    finAvg (fun c : (Fin N₂ → Ω₂) × (Fin N₃ → Ω₃) =>
      if matchSet rel c.1 c.2 = ∅ then (1 : ℝ) else 0) ≤
      1 / ((N₂ : ℝ) * (N₃ : ℝ) * p) := by
  dsimp only
  set p : ℝ := (d₃ : ℝ) / (Fintype.card Ω₃ : ℝ)
  have hp_eq : p = (d₂ : ℝ) / (Fintype.card Ω₂ : ℝ) := biregular_ratio_eq rel hd₃ hd₂
  have hp_pos : 0 < p := div_pos (Nat.cast_pos.mpr hd₃_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have hμ_pos : 0 < (N₂ : ℝ) * (N₃ : ℝ) * p := by positivity
  set Z : (Fin N₂ → Ω₂) × (Fin N₃ → Ω₃) → ℝ := fun c => ((matchSet rel c.1 c.2).card : ℝ)
  have hZ_sum : ∀ c, Z c = ∑ jk : Fin N₂ × Fin N₃, if rel (c.1 jk.1) (c.2 jk.2) then (1 : ℝ) else 0 := by
    intro c; dsimp only [Z, matchSet]; rw [Finset.sum_boole]
  -- Helper: single indicator expectation is `p`
  have hind1 : ∀ (j : Fin N₂) (k : Fin N₃),
      finAvg (fun c : (Fin N₂ → Ω₂) × (Fin N₃ → Ω₃) =>
        if rel (c.1 j) (c.2 k) then (1 : ℝ) else 0) = p := by
    intro j k
    rw [finAvg_prod]
    have hinner : ∀ c₂ : Fin N₂ → Ω₂,
        finAvg (fun c₃ : Fin N₃ → Ω₃ => if rel (c₂ j) (c₃ k) then (1 : ℝ) else 0) = p := by
      intro c₂
      rw [finAvg_pi_coord k (fun u₃ => if rel (c₂ j) u₃ then (1 : ℝ) else 0)]
      simp only [Fintype.expect_eq_sum_div_card]
      rw [Finset.sum_boole, hd₃ (c₂ j)]
    simp_rw [hinner, Fintype.expect_const]
  -- Helper: pair of distinct indicators has expectation `p^2`
  have hind2 : ∀ (jk₁ jk₂ : Fin N₂ × Fin N₃), jk₁ ≠ jk₂ →
      finAvg (fun c : (Fin N₂ → Ω₂) × (Fin N₃ → Ω₃) =>
        (if rel (c.1 jk₁.1) (c.2 jk₁.2) then (1 : ℝ) else 0) *
        (if rel (c.1 jk₂.1) (c.2 jk₂.2) then (1 : ℝ) else 0)) = p ^ 2 := by
    intro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ hne
    by_cases hj : j₁ = j₂
    · subst hj
      have hk : k₁ ≠ k₂ := fun h => hne (by subst h; rfl)
      rw [finAvg_prod]
      have hinner : ∀ c₂ : Fin N₂ → Ω₂,
          finAvg (fun c₃ : Fin N₃ → Ω₃ =>
            (if rel (c₂ j₁) (c₃ k₁) then (1 : ℝ) else 0) *
            (if rel (c₂ j₁) (c₃ k₂) then (1 : ℝ) else 0)) = p ^ 2 := by
        intro c₂
        rw [finAvg_pi_two_coords hk (fun u₃ v₃ =>
          (if rel (c₂ j₁) u₃ then (1 : ℝ) else 0) * (if rel (c₂ j₁) v₃ then (1 : ℝ) else 0))]
        simp_rw [finAvg_mul_const]
        have hf : finAvg (fun u₃ : Ω₃ => if rel (c₂ j₁) u₃ then (1 : ℝ) else 0) = p := by
          simp only [Fintype.expect_eq_sum_div_card]; rw [Finset.sum_boole, hd₃ (c₂ j₁)]
        simp_rw [hf]
        rw [show (fun u₃ => (if rel (c₂ j₁) u₃ then (1 : ℝ) else 0) * p) =
            fun u₃ => p * (if rel (c₂ j₁) u₃ then (1 : ℝ) else 0) by funext _; ring]
        rw [finAvg_mul_const, hf]; ring
      simp_rw [hinner, Fintype.expect_const]
    · by_cases hk : k₁ = k₂
      · subst hk
        -- Swap product order: fix `c₃`, average over `c₂` at distinct `j₁ ≠ j₂`
        rw [← finAvg_equiv (Equiv.prodComm (Fin N₃ → Ω₃) (Fin N₂ → Ω₂)), finAvg_prod]
        have hinner : ∀ c₃ : Fin N₃ → Ω₃,
            finAvg (fun c₂ : Fin N₂ → Ω₂ =>
              (if rel (c₂ j₁) (c₃ k₁) then (1 : ℝ) else 0) *
              (if rel (c₂ j₂) (c₃ k₁) then (1 : ℝ) else 0)) = p ^ 2 := by
          intro c₃
          rw [finAvg_pi_two_coords hj (fun u₂ v₂ =>
            (if rel u₂ (c₃ k₁) then (1 : ℝ) else 0) * (if rel v₂ (c₃ k₁) then (1 : ℝ) else 0))]
          simp_rw [finAvg_mul_const]
          have hf : finAvg (fun u₂ : Ω₂ => if rel u₂ (c₃ k₁) then (1 : ℝ) else 0) = p := by
            rw [hp_eq]; simp only [Fintype.expect_eq_sum_div_card]; rw [Finset.sum_boole, hd₂ (c₃ k₁)]
          simp_rw [hf]
          rw [show (fun u₂ => (if rel u₂ (c₃ k₁) then (1 : ℝ) else 0) * p) =
              fun u₂ => p * (if rel u₂ (c₃ k₁) then (1 : ℝ) else 0) by funext _; ring]
          rw [finAvg_mul_const, hf]; ring
        have hrew : (fun a : Fin N₃ → Ω₃ => finAvg (fun b : Fin N₂ → Ω₂ =>
            (if rel ((Equiv.prodComm _ _ (a, b)).1 j₁) ((Equiv.prodComm _ _ (a, b)).2 k₁) then (1 : ℝ) else 0) *
            (if rel ((Equiv.prodComm _ _ (a, b)).1 j₂) ((Equiv.prodComm _ _ (a, b)).2 k₁) then (1 : ℝ) else 0))) =
            fun _ => p ^ 2 := funext fun c₃ => hinner c₃
        rw [hrew, Fintype.expect_const]
      · -- Both `j₁ ≠ j₂` and `k₁ ≠ k₂`
        rw [finAvg_prod]
        have hinner : ∀ c₂ : Fin N₂ → Ω₂,
            finAvg (fun c₃ : Fin N₃ → Ω₃ =>
              (if rel (c₂ j₁) (c₃ k₁) then (1 : ℝ) else 0) *
              (if rel (c₂ j₂) (c₃ k₂) then (1 : ℝ) else 0)) = p ^ 2 := by
          intro c₂
          rw [finAvg_pi_two_coords hk (fun u₃ v₃ =>
            (if rel (c₂ j₁) u₃ then (1 : ℝ) else 0) * (if rel (c₂ j₂) v₃ then (1 : ℝ) else 0))]
          simp_rw [finAvg_mul_const]
          have hf2 : finAvg (fun v₃ : Ω₃ => if rel (c₂ j₂) v₃ then (1 : ℝ) else 0) = p := by
            simp only [Fintype.expect_eq_sum_div_card]; rw [Finset.sum_boole, hd₃ (c₂ j₂)]
          have hf1 : finAvg (fun u₃ : Ω₃ => if rel (c₂ j₁) u₃ then (1 : ℝ) else 0) = p := by
            simp only [Fintype.expect_eq_sum_div_card]; rw [Finset.sum_boole, hd₃ (c₂ j₁)]
          simp_rw [hf2]
          rw [show (fun u₃ => (if rel (c₂ j₁) u₃ then (1 : ℝ) else 0) * p) =
              fun u₃ => p * (if rel (c₂ j₁) u₃ then (1 : ℝ) else 0) by funext _; ring]
          rw [finAvg_mul_const, hf1]; ring
        simp_rw [hinner, Fintype.expect_const]
  -- Compute `E[Z] = N₂ * N₃ * p` and `E[Z^2] = N₂ * N₃ * p + N₂ * N₃ * (N₂ * N₃ - 1) * p^2`
  have hEZ : finAvg Z = (N₂ : ℝ) * (N₃ : ℝ) * p := by
    have h1 : finAvg Z = ∑ jk : Fin N₂ × Fin N₃,
        finAvg (fun c : (Fin N₂ → Ω₂) × (Fin N₃ → Ω₃) =>
          if rel (c.1 jk.1) (c.2 jk.2) then (1 : ℝ) else 0) := by
      simp only [Fintype.expect_eq_sum_div_card]
      simp_rw [hZ_sum]
      rw [Finset.sum_comm, Finset.sum_div]
    rw [h1]
    simp_rw [hind1]
    simp [mul_assoc]
  have hEZ2 : finAvg (fun c => (Z c) ^ 2) =
      (N₂ : ℝ) * (N₃ : ℝ) * p + ((N₂ : ℝ) * (N₃ : ℝ) * ((N₂ : ℝ) * (N₃ : ℝ) - 1)) * p ^ 2 := by
    have hsq : ∀ c, (Z c) ^ 2 = ∑ jk₁ : Fin N₂ × Fin N₃, ∑ jk₂ : Fin N₂ × Fin N₃,
        (if rel (c.1 jk₁.1) (c.2 jk₁.2) then (1 : ℝ) else 0) *
        (if rel (c.1 jk₂.1) (c.2 jk₂.2) then (1 : ℝ) else 0) := by
      intro c; rw [sq, hZ_sum, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have h1 : finAvg (fun c => (Z c) ^ 2) =
        ∑ jk₁ : Fin N₂ × Fin N₃, ∑ jk₂ : Fin N₂ × Fin N₃,
          finAvg (fun c : (Fin N₂ → Ω₂) × (Fin N₃ → Ω₃) =>
            (if rel (c.1 jk₁.1) (c.2 jk₁.2) then (1 : ℝ) else 0) *
            (if rel (c.1 jk₂.1) (c.2 jk₂.2) then (1 : ℝ) else 0)) := by
      simp only [Fintype.expect_eq_sum_div_card]
      simp_rw [hsq]
      rw [Finset.sum_comm]
      have hcomm : ∀ jk₁ : Fin N₂ × Fin N₃,
          (∑ c : (Fin N₂ → Ω₂) × (Fin N₃ → Ω₃), ∑ jk₂ : Fin N₂ × Fin N₃,
            (if rel (c.1 jk₁.1) (c.2 jk₁.2) then (1 : ℝ) else 0) *
            (if rel (c.1 jk₂.1) (c.2 jk₂.2) then (1 : ℝ) else 0)) =
          ∑ jk₂ : Fin N₂ × Fin N₃, ∑ c : (Fin N₂ → Ω₂) × (Fin N₃ → Ω₃),
            (if rel (c.1 jk₁.1) (c.2 jk₁.2) then (1 : ℝ) else 0) *
            (if rel (c.1 jk₂.1) (c.2 jk₂.2) then (1 : ℝ) else 0) :=
        fun _ => Finset.sum_comm
      simp_rw [hcomm]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_div _ _ _
    rw [h1]
    have hsplit : ∀ jk₁ : Fin N₂ × Fin N₃,
        ∑ jk₂ : Fin N₂ × Fin N₃,
          finAvg (fun c : (Fin N₂ → Ω₂) × (Fin N₃ → Ω₃) =>
            (if rel (c.1 jk₁.1) (c.2 jk₁.2) then (1 : ℝ) else 0) *
            (if rel (c.1 jk₂.1) (c.2 jk₂.2) then (1 : ℝ) else 0)) =
        p + ((N₂ : ℝ) * (N₃ : ℝ) - 1) * p ^ 2 := by
      intro jk₁
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jk₁)]
      have hdiag : finAvg (fun c : (Fin N₂ → Ω₂) × (Fin N₃ → Ω₃) =>
          (if rel (c.1 jk₁.1) (c.2 jk₁.2) then (1 : ℝ) else 0) *
          (if rel (c.1 jk₁.1) (c.2 jk₁.2) then (1 : ℝ) else 0)) = p := by
        have : ∀ c : (Fin N₂ → Ω₂) × (Fin N₃ → Ω₃),
            (if rel (c.1 jk₁.1) (c.2 jk₁.2) then (1 : ℝ) else 0) *
            (if rel (c.1 jk₁.1) (c.2 jk₁.2) then (1 : ℝ) else 0) =
            if rel (c.1 jk₁.1) (c.2 jk₁.2) then (1 : ℝ) else 0 := fun c => by split_ifs <;> ring
        simp_rw [this]
        exact hind1 jk₁.1 jk₁.2
      have hoff : ∑ jk₂ ∈ Finset.univ.erase jk₁,
          finAvg (fun c : (Fin N₂ → Ω₂) × (Fin N₃ → Ω₃) =>
            (if rel (c.1 jk₁.1) (c.2 jk₁.2) then (1 : ℝ) else 0) *
            (if rel (c.1 jk₂.1) (c.2 jk₂.2) then (1 : ℝ) else 0)) =
          ((N₂ : ℝ) * (N₃ : ℝ) - 1) * p ^ 2 := by
        have hcongr : ∀ jk₂ ∈ Finset.univ.erase jk₁,
            finAvg (fun c : (Fin N₂ → Ω₂) × (Fin N₃ → Ω₃) =>
              (if rel (c.1 jk₁.1) (c.2 jk₁.2) then (1 : ℝ) else 0) *
              (if rel (c.1 jk₂.1) (c.2 jk₂.2) then (1 : ℝ) else 0)) = p ^ 2 :=
          fun jk₂ hmem => hind2 jk₁ jk₂ (Finset.ne_of_mem_erase hmem).symm
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        have h1le : 1 ≤ N₂ * N₃ := Nat.mul_pos hN₂ hN₃
        rw [Nat.cast_sub h1le, Nat.cast_mul, Nat.cast_one]
      rw [hdiag, hoff]
    simp_rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    ring
  -- Chebyshev: `μ^2 * Pr(Z = 0) ≤ E[(Z - μ)^2] = μ(1 - p) ≤ μ`
  set μ : ℝ := (N₂ : ℝ) * (N₃ : ℝ) * p
  have hvar : finAvg (fun c => (Z c - μ) ^ 2) ≤ μ := by
    have hexp : finAvg (fun c => (Z c - μ) ^ 2) =
        finAvg (fun c => (Z c) ^ 2) - 2 * μ * finAvg Z + μ ^ 2 := by
      have : (fun c => (Z c - μ) ^ 2) = fun c => ((Z c) ^ 2 + (-2 * μ) * Z c) + μ ^ 2 := by
        funext c; ring
      rw [this, Finset.expect_add_distrib, Finset.expect_add_distrib, finAvg_mul_const, Fintype.expect_const]; ring
    rw [hexp, hEZ2, hEZ]
    have hnn : 0 ≤ (N₂ : ℝ) * (N₃ : ℝ) * p ^ 2 := by positivity
    dsimp only [μ]
    nlinarith
  have hmarkov : μ ^ 2 * finAvg (fun c : (Fin N₂ → Ω₂) × (Fin N₃ → Ω₃) =>
      if matchSet rel c.1 c.2 = ∅ then (1 : ℝ) else 0) ≤
      finAvg (fun c => (Z c - μ) ^ 2) := by
    rw [← finAvg_mul_const]
    refine finAvg_mono fun c => ?_
    by_cases hem : matchSet rel c.1 c.2 = ∅
    · simp [hem, Z]
    · simp only [hem, ↓reduceIte, mul_zero]; exact sq_nonneg _
  rw [le_div_iff₀ hμ_pos]
  nlinarith

/-! ### 2. Lemma 2a: Direct MGF Induction for Covered Fraction Tail -/

/-- Subset of `Ω₂` covered by `v : Fin K → Ω₃`. -/
def coveredSet {K : ℕ} (v : Fin K → Ω₃) : Finset Ω₂ :=
  Finset.univ.filter (fun u₂ => ∃ k : Fin K, rel u₂ (v k))

/-- Covered fraction `|coveredSet v| / |Ω₂| ∈ [0, 1]`. -/
def covFrac {K : ℕ} (v : Fin K → Ω₃) : ℝ :=
  ((coveredSet rel v).card : ℝ) / (Fintype.card Ω₂ : ℝ)

/-- Stopped cumulative increment sum for MGF induction. -/
def stoppedSum (p : ℝ) : ∀ {K : ℕ}, (Fin K → Ω₃) → ℝ
  | 0, _ => 0
  | K + 1, v =>
      let prev : Fin K → Ω₃ := fun i => v i.castSucc
      stoppedSum p prev +
        if covFrac rel prev < 1 / 2 then covFrac rel v - covFrac rel prev else p

omit [Fintype Ω₃] [Nonempty Ω₂] [Nonempty Ω₃] [DecidableEq Ω₂] [DecidableEq Ω₃] in
private lemma coveredSet_castSucc_subset {K : ℕ} (v : Fin (K + 1) → Ω₃) :
    coveredSet rel (fun i : Fin K => v i.castSucc) ⊆ coveredSet rel v := by
  intro u₂ hu
  simp only [coveredSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  obtain ⟨k, hk⟩ := hu
  exact ⟨k.castSucc, hk⟩

omit [Fintype Ω₃] [Nonempty Ω₂] [Nonempty Ω₃] [DecidableEq Ω₂] [DecidableEq Ω₃] in
private lemma covFrac_castSucc_le {K : ℕ} (v : Fin (K + 1) → Ω₃) :
    covFrac rel (fun i : Fin K => v i.castSucc) ≤ covFrac rel v := by
  unfold covFrac
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card (coveredSet_castSucc_subset rel v)))
    (Nat.cast_nonneg _)

omit [Fintype Ω₃] [Nonempty Ω₂] [Nonempty Ω₃] [DecidableEq Ω₂] [DecidableEq Ω₃] in
private lemma stoppedSum_eq_covFrac_of_lt_half (p : ℝ) :
    ∀ {K : ℕ} (v : Fin K → Ω₃), covFrac rel v < 1 / 2 → stoppedSum rel p v = covFrac rel v := by
  intro K
  induction K with
  | zero =>
    intro v _
    unfold stoppedSum covFrac coveredSet
    simp
  | succ K ih =>
    intro v hv
    have hprev_le : covFrac rel (fun i : Fin K => v i.castSucc) ≤ covFrac rel v :=
      covFrac_castSucc_le rel v
    have hprev_lt : covFrac rel (fun i : Fin K => v i.castSucc) < 1 / 2 :=
      lt_of_le_of_lt hprev_le hv
    unfold stoppedSum
    simp only [hprev_lt, ↓reduceIte]
    rw [ih (fun i => v i.castSucc) hprev_lt]
    ring

/-- Convexity bound `exp(-t) ≤ 1 - t * (1 - exp(-1))` for `t ∈ [0, 1]`. -/
private lemma exp_neg_le_linear {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (-t) ≤ 1 - t * (1 - Real.exp (-1)) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (by linarith : 0 ≤ 1 - t) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have h1 : t * (-1 : ℝ) = -t := by ring
  rw [h1] at hconv
  linarith

/-- Elementary numerical bound `exp(1/4) * (1 + exp(-1)) / 2 ≤ 9 / 10`. -/
private lemma exp_quarter_mul_half_le :
    Real.exp (1 / 4 : ℝ) * ((1 + Real.exp (-1 : ℝ)) / 2) ≤ 9 / 10 := by
  -- Use `e^(-1/4) ≥ 1 - 1/4 + (1/4)^2/2 - (1/4)^3/6` or `e^(1/4) ≤ 13/10` and `e^(-1) ≤ 37/100`!
  -- Actually `1 + x ≤ exp x` gives:
  -- `exp(1/4) = (exp(-1/4))⁻¹ ≤ (1 - 1/4)⁻¹ = 4/3`? Too loose? Check: `(4/3) * (1 + 2/5) / 2`...
  -- Better: `Real.add_one_le_exp`:
  -- `exp(-1/4) ≥ 1 - 1/4 = 3/4`? No, `(1 + 1/16)^4 ≤ exp(1/4)` gives lower;
  -- For upper bound on `exp(1/4)`: `exp(-1/4) = (exp(-1/16))^4 ≥ (1 - 1/16)^4 = (15/16)^4 = 50625/65536`,
  -- so `exp(1/4) ≤ 65536 / 50625 ≈ 1.2945`!
  -- For upper bound on `exp(-1)`: `exp(1) = (exp(1/4))^4 ≥ (1 + 1/4)^4`? No, `(1 + 1/10)^10 = 2.5937`,
  -- so `exp(-1) ≤ (10/11)^10 ≈ 0.3855`!
  -- Product: `1.2945 * (1 + 0.3855) / 2 = 0.8968 ≤ 9 / 10 = 0.9`!!
  have h1 : (15 / 16 : ℝ) ^ 4 ≤ Real.exp (-1 / 4 : ℝ) := by
    have hstep : (15 / 16 : ℝ) ≤ Real.exp (-1 / 16 : ℝ) := by
      have := Real.add_one_le_exp (-1 / 16 : ℝ); linarith
    calc (15 / 16 : ℝ) ^ 4
      _ ≤ (Real.exp (-1 / 16 : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) hstep 4
      _ = Real.exp (4 * (-1 / 16 : ℝ)) := (Real.exp_nat_mul _ 4).symm
      _ = Real.exp (-1 / 4 : ℝ) := by norm_num
  have hexp_q : Real.exp (1 / 4 : ℝ) ≤ (16 / 15 : ℝ) ^ 4 := by
    have hinv : Real.exp (1 / 4 : ℝ) = (Real.exp (-1 / 4 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; norm_num
    rw [hinv]
    calc (Real.exp (-1 / 4 : ℝ))⁻¹
      _ ≤ ((15 / 16 : ℝ) ^ 4)⁻¹ := inv_anti₀ (by norm_num) h1
      _ = (16 / 15 : ℝ) ^ 4 := by norm_num
  have h2 : (11 / 10 : ℝ) ^ 10 ≤ Real.exp (1 : ℝ) := by
    have hstep : (11 / 10 : ℝ) ≤ Real.exp (1 / 10 : ℝ) := by
      have := Real.add_one_le_exp (1 / 10 : ℝ); linarith
    calc (11 / 10 : ℝ) ^ 10
      _ ≤ (Real.exp (1 / 10 : ℝ)) ^ 10 := pow_le_pow_left₀ (by norm_num) hstep 10
      _ = Real.exp (10 * (1 / 10 : ℝ)) := (Real.exp_nat_mul _ 10).symm
      _ = Real.exp (1 : ℝ) := by norm_num
  have hexp_m1 : Real.exp (-1 : ℝ) ≤ (10 / 11 : ℝ) ^ 10 := by
    rw [Real.exp_neg]
    calc (Real.exp (1 : ℝ))⁻¹
      _ ≤ ((11 / 10 : ℝ) ^ 10)⁻¹ := inv_anti₀ (by norm_num) h2
      _ = (10 / 11 : ℝ) ^ 10 := by norm_num
  have hprod : Real.exp (1 / 4 : ℝ) * ((1 + Real.exp (-1 : ℝ)) / 2) ≤
      (16 / 15 : ℝ) ^ 4 * ((1 + (10 / 11 : ℝ) ^ 10) / 2) := by
    refine mul_le_mul hexp_q (by linarith) (by positivity) (by positivity)
  have hnum : (16 / 15 : ℝ) ^ 4 * ((1 + (10 / 11 : ℝ) ^ 10) / 2) ≤ 9 / 10 := by norm_num
  linarith

omit [DecidableEq Ω₃] in
/-- **Lemma 2a (Direct MGF Coverage Bound)**:
    If `K * p ≤ 1`, then `Pr(covFrac v < K * p / 4) ≤ (9 / 10) ^ K`. -/
@[capacity_api]
theorem covered_fraction_tail_le {K d₂ d₃ : ℕ} (hd₃_pos : 0 < d₃)
    (hd₃ : ∀ u₂ : Ω₂, (Finset.univ.filter (fun u₃ => rel u₂ u₃)).card = d₃)
    (hd₂ : ∀ u₃ : Ω₃, (Finset.univ.filter (fun u₂ => rel u₂ u₃)).card = d₂)
    (hKp : (K : ℝ) * ((d₃ : ℝ) / (Fintype.card Ω₃ : ℝ)) ≤ 1) :
    let p : ℝ := (d₃ : ℝ) / (Fintype.card Ω₃ : ℝ)
    finAvg (fun v : Fin K → Ω₃ => if covFrac rel v < (K : ℝ) * p / 4 then (1 : ℝ) else 0) ≤
      (9 / 10 : ℝ) ^ K := by
  dsimp only
  set p : ℝ := (d₃ : ℝ) / (Fintype.card Ω₃ : ℝ)
  have hp_eq : p = (d₂ : ℝ) / (Fintype.card Ω₂ : ℝ) := biregular_ratio_eq rel hd₃ hd₂
  have hp_pos : 0 < p := div_pos (Nat.cast_pos.mpr hd₃_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have hcard2_pos : (0 : ℝ) < (Fintype.card Ω₂ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Step 1: Inductive MGF bound `E[exp(-stoppedSum / p)] ≤ ((1 + exp(-1)) / 2)^k`
  have hmgf : ∀ k : ℕ,
      finAvg (fun v : Fin k → Ω₃ => Real.exp (-(stoppedSum rel p v) / p)) ≤
        ((1 + Real.exp (-1 : ℝ)) / 2) ^ k := by
    intro k
    induction k with
    | zero =>
      simp only [stoppedSum, neg_zero, zero_div, Real.exp_zero, pow_zero]
      rw [Fintype.expect_const]
    | succ k ih =>
      -- Decompose `Fin (k + 1) → Ω₃ ≃ (Fin k → Ω₃) × Ω₃`
      let e : (Fin (k + 1) → Ω₃) ≃ (Fin k → Ω₃) × Ω₃ :=
        { toFun := fun v => (fun i => v i.castSucc, v (Fin.last k))
          invFun := fun pv => Fin.snoc pv.1 pv.2
          left_inv := fun v => by
            funext i
            refine Fin.lastCases ?_ ?_ i
            · simp
            · intro j; simp
          right_inv := fun ⟨prev, u⟩ => by
            refine Prod.ext ?_ (by simp)
            funext j; simp }
      rw [← finAvg_equiv e.symm, finAvg_prod]
      -- Inner average over `u : Ω₃` for a fixed prefix `prev : Fin k → Ω₃`
      have hstep : ∀ prev : Fin k → Ω₃,
          finAvg (fun u : Ω₃ => Real.exp (-(stoppedSum rel p (e.symm (prev, u))) / p)) ≤
            Real.exp (-(stoppedSum rel p prev) / p) * ((1 + Real.exp (-1 : ℝ)) / 2) := by
        intro prev
        have hprev_eq : ∀ u : Ω₃, (fun i : Fin k => e.symm (prev, u) i.castSucc) = prev := by
          intro u; funext i; simp [e]
        by_cases hlt : covFrac rel prev < 1 / 2
        · -- Active case: increment `X u = covFrac (snoc prev u) - covFrac prev ∈ [0, p]`
          let X : Ω₃ → ℝ := fun u => covFrac rel (e.symm (prev, u)) - covFrac rel prev
          have hrew : ∀ u : Ω₃,
              Real.exp (-(stoppedSum rel p (e.symm (prev, u))) / p) =
                Real.exp (-(stoppedSum rel p prev) / p) * Real.exp (-(X u / p)) := by
            intro u
            have hs : stoppedSum rel p (e.symm (prev, u)) = stoppedSum rel p prev + X u := by
              conv_lhs => unfold stoppedSum
              rw [hprev_eq u]
              simp only [hlt, ↓reduceIte, X]
            rw [hs, ← Real.exp_add]
            congr 1; ring
          simp_rw [hrew, finAvg_mul_const]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          -- Show `0 ≤ X u / p ≤ 1` for all `u`
          have hX_bounds : ∀ u : Ω₃, 0 ≤ X u ∧ X u ≤ p := by
            intro u
            have hsub : coveredSet rel prev ⊆ coveredSet rel (e.symm (prev, u)) := by
              have := coveredSet_castSucc_subset rel (e.symm (prev, u))
              rwa [hprev_eq u] at this
            have hdiff_sub : coveredSet rel (e.symm (prev, u)) \ coveredSet rel prev ⊆
                Finset.univ.filter (fun u₂ => rel u₂ u) := by
              intro u₂ hu₂
              rw [Finset.mem_sdiff] at hu₂
              simp only [coveredSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu₂ ⊢
              obtain ⟨j, hj⟩ := hu₂.1
              refine Fin.lastCases ?_ ?_ j hj
              · intro hlast; simpa [e] using hlast
              · intro j' hj'
                exfalso; apply hu₂.2
                exact ⟨j', by simpa [e] using hj'⟩
            have hcard_diff :
                (coveredSet rel (e.symm (prev, u))).card - (coveredSet rel prev).card ≤ d₂ := by
              rw [← Finset.card_sdiff_of_subset hsub]
              exact le_trans (Finset.card_le_card hdiff_sub) (by rw [hd₂ u])
            have hle_card : (coveredSet rel prev).card ≤ (coveredSet rel (e.symm (prev, u))).card :=
              Finset.card_le_card hsub
            have hX0 : 0 ≤ X u := by
              dsimp only [X, covFrac]
              exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle_card) hcard2_pos.le)
            refine ⟨hX0, ?_⟩
            rw [hp_eq]
            dsimp only [X, covFrac]
            rw [← sub_div]
            refine div_le_div_of_nonneg_right ?_ hcard2_pos.le
            have : ((coveredSet rel (e.symm (prev, u))).card : ℝ) - ((coveredSet rel prev).card : ℝ) =
                (((coveredSet rel (e.symm (prev, u))).card - (coveredSet rel prev).card : ℕ) : ℝ) := by
              rw [Nat.cast_sub hle_card]
            rw [this]
            exact_mod_cast hcard_diff
          -- Compute exact `finAvg X = (1 - covFrac prev) * p ≥ p / 2`
          have hEX : finAvg X = (1 - covFrac rel prev) * p := by
            have hX_sum : ∀ u : Ω₃,
                X u = (∑ u₂ : Ω₂, if u₂ ∉ coveredSet rel prev ∧ rel u₂ u then (1 : ℝ) else 0) /
                  (Fintype.card Ω₂ : ℝ) := by
              intro u
              have hsub : coveredSet rel prev ⊆ coveredSet rel (e.symm (prev, u)) := by
                have := coveredSet_castSucc_subset rel (e.symm (prev, u))
                rwa [hprev_eq u] at this
              have hsdiff_eq : coveredSet rel (e.symm (prev, u)) \ coveredSet rel prev =
                  Finset.univ.filter (fun u₂ => u₂ ∉ coveredSet rel prev ∧ rel u₂ u) := by
                ext u₂
                simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨h1, h2⟩
                  refine ⟨h2, ?_⟩
                  simp only [coveredSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                  obtain ⟨j, hj⟩ := h1
                  refine Fin.lastCases (fun hl => by simpa [e] using hl)
                    (fun j' hj' => absurd ⟨j', by simpa [e] using hj'⟩ h2) j hj
                · rintro ⟨h1, h2⟩
                  refine ⟨?_, h1⟩
                  simp only [coveredSet, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨Fin.last k, by simpa [e] using h2⟩
              dsimp only [X, covFrac]
              rw [← sub_div]
              congr 1
              have hle_c := Finset.card_le_card hsub
              rw [show ((coveredSet rel (e.symm (prev, u))).card : ℝ) - ((coveredSet rel prev).card : ℝ) =
                  (((coveredSet rel (e.symm (prev, u))).card - (coveredSet rel prev).card : ℕ) : ℝ) by
                rw [Nat.cast_sub hle_c], ← Finset.card_sdiff_of_subset hsub, hsdiff_eq, Finset.card_filter]
              push_cast
              refine Finset.sum_congr rfl fun u₂ _ => by split_ifs <;> simp
            simp only [Fintype.expect_eq_sum_div_card]
            simp_rw [hX_sum, ← Finset.sum_div]
            rw [Finset.sum_comm]
            have hinner2 : ∀ u₂ : Ω₂,
                (∑ u : Ω₃, if u₂ ∉ coveredSet rel prev ∧ rel u₂ u then (1 : ℝ) else 0) =
                  if u₂ ∉ coveredSet rel prev then (d₃ : ℝ) else 0 := by
              intro u₂
              by_cases hmem : u₂ ∉ coveredSet rel prev
              · simp [hmem, Finset.sum_boole, hd₃ u₂]
              · simp [hmem]
            simp_rw [hinner2]
            have hcnt : (∑ u₂ : Ω₂, if u₂ ∉ coveredSet rel prev then (d₃ : ℝ) else 0) =
                ((Fintype.card Ω₂ - (coveredSet rel prev).card : ℕ) : ℝ) * (d₃ : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              congr 2
              have hcompl : Finset.univ.filter (fun u₂ => u₂ ∉ coveredSet rel prev) =
                  Finset.univ \ coveredSet rel prev := by ext u₂; simp
              rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
            rw [hcnt, Nat.cast_sub (Finset.card_le_univ _)]
            have hcard3_pos : (0 : ℝ) < (Fintype.card Ω₃ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
            dsimp only [covFrac, p]
            field_simp [hcard2_pos.ne', hcard3_pos.ne']
          have hlin : finAvg (fun u : Ω₃ => Real.exp (-(X u / p))) ≤
              finAvg (fun u : Ω₃ => 1 - (X u / p) * (1 - Real.exp (-1 : ℝ))) := by
            refine finAvg_mono fun u => ?_
            obtain ⟨h0, h1⟩ := hX_bounds u
            exact exp_neg_le_linear (div_nonneg h0 hp_pos.le) ((div_le_one hp_pos).mpr h1)
          have heval : finAvg (fun u : Ω₃ => 1 - (X u / p) * (1 - Real.exp (-1 : ℝ))) =
              1 - ((1 - Real.exp (-1 : ℝ)) / p) * finAvg X := by
            have hrew2 : (fun u : Ω₃ => 1 - (X u / p) * (1 - Real.exp (-1 : ℝ))) =
                fun u => 1 - ((1 - Real.exp (-1 : ℝ)) / p) * X u := by
              funext u; ring
            rw [hrew2, Finset.expect_sub_distrib, Fintype.expect_const, finAvg_mul_const]
          rw [heval, hEX] at hlin
          have h1me : 0 ≤ 1 - Real.exp (-1 : ℝ) := by
            have : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
            linarith
          have hsimp : 1 - (1 - Real.exp (-1 : ℝ)) / p * ((1 - covFrac rel prev) * p) =
              1 - (1 - covFrac rel prev) * (1 - Real.exp (-1 : ℝ)) := by
            field_simp [hp_pos.ne']
          rw [hsimp] at hlin
          nlinarith
        · -- Stopped case: deterministic increment `p`, so `exp(-1) ≤ (1 + exp(-1)) / 2`
          have hrew : ∀ u : Ω₃,
              Real.exp (-(stoppedSum rel p (e.symm (prev, u))) / p) =
                Real.exp (-(stoppedSum rel p prev) / p) * Real.exp (-1 : ℝ) := by
            intro u
            have hs : stoppedSum rel p (e.symm (prev, u)) = stoppedSum rel p prev + p := by
              conv_lhs => unfold stoppedSum
              rw [hprev_eq u]
              simp only [hlt, ↓reduceIte]
            rw [hs, ← Real.exp_add]
            congr 1; field_simp [hp_pos.ne']; ring
          simp_rw [hrew, Fintype.expect_const]
          have hle1 : Real.exp (-1 : ℝ) ≤ (1 + Real.exp (-1 : ℝ)) / 2 := by
            have : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
            linarith
          exact mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le
      calc finAvg (fun prev : Fin k → Ω₃ =>
              finAvg (fun u : Ω₃ => Real.exp (-(stoppedSum rel p (e.symm (prev, u))) / p)))
        _ ≤ finAvg (fun prev : Fin k → Ω₃ =>
              Real.exp (-(stoppedSum rel p prev) / p) * ((1 + Real.exp (-1 : ℝ)) / 2)) :=
            finAvg_mono hstep
        _ = ((1 + Real.exp (-1 : ℝ)) / 2) *
              finAvg (fun prev : Fin k → Ω₃ => Real.exp (-(stoppedSum rel p prev) / p)) := by
            rw [← finAvg_mul_const]; congr 1; funext _; ring
        _ ≤ ((1 + Real.exp (-1 : ℝ)) / 2) * ((1 + Real.exp (-1 : ℝ)) / 2) ^ k :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ((1 + Real.exp (-1 : ℝ)) / 2) ^ (k + 1) := by rw [pow_succ']
  -- Step 2: Un-stop + Markov at `t = 1 / p`
  have hpt : ∀ v : Fin K → Ω₃,
      (if covFrac rel v < (K : ℝ) * p / 4 then (1 : ℝ) else 0) ≤
        Real.exp ((K : ℝ) / 4) * Real.exp (-(stoppedSum rel p v) / p) := by
    intro v
    split_ifs with h
    · have hhalf : covFrac rel v < 1 / 2 := by linarith
      rw [stoppedSum_eq_covFrac_of_lt_half rel p v hhalf, ← Real.exp_add]
      have harg : 0 ≤ (K : ℝ) / 4 + -(covFrac rel v) / p := by
        have h1 : covFrac rel v / p < (K : ℝ) / 4 := by
          rw [div_lt_iff₀ hp_pos]; linarith
        rw [neg_div]; linarith
      exact Real.one_le_exp harg
    · positivity
  calc finAvg (fun v : Fin K → Ω₃ => if covFrac rel v < (K : ℝ) * p / 4 then (1 : ℝ) else 0)
    _ ≤ finAvg (fun v : Fin K → Ω₃ =>
          Real.exp ((K : ℝ) / 4) * Real.exp (-(stoppedSum rel p v) / p)) := finAvg_mono hpt
    _ = Real.exp ((K : ℝ) / 4) *
          finAvg (fun v : Fin K → Ω₃ => Real.exp (-(stoppedSum rel p v) / p)) := finAvg_mul_const _ _
    _ ≤ Real.exp ((K : ℝ) / 4) * ((1 + Real.exp (-1 : ℝ)) / 2) ^ K :=
        mul_le_mul_of_nonneg_left (hmgf K) (Real.exp_pos _).le
    _ = (Real.exp (1 / 4 : ℝ) * ((1 + Real.exp (-1 : ℝ)) / 2)) ^ K := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    _ ≤ (9 / 10 : ℝ) ^ K := pow_le_pow_left₀ (by positivity) exp_quarter_mul_half_le K

/-! ### 3. Lemma 2b & Combined Inverse-Second-Moment Bound -/

/-- Exact binomial inverse-second-moment bound:
    `∑_{j=0}^m C(m, j) r^j (1 - r)^(m - j) / (1 + j)^2 ≤ 2 / ((m + 1)^2 * r^2)`. -/
@[capacity_api]
theorem binomial_inv_sq_le (m : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∑ j ∈ Finset.range (m + 1),
        (Nat.choose m j : ℝ) * r ^ j * (1 - r) ^ (m - j) / ((1 + (j : ℝ)) ^ 2) ≤
      2 / (((m : ℝ) + 1) ^ 2 * r ^ 2) := by
  have h1mr : 0 ≤ 1 - r := by linarith
  -- Step 1: `1 / (1 + j)^2 ≤ 2 / ((1 + j) * (2 + j))`
  have hstep1 :
      ∑ j ∈ Finset.range (m + 1),
          (Nat.choose m j : ℝ) * r ^ j * (1 - r) ^ (m - j) / ((1 + (j : ℝ)) ^ 2) ≤
      ∑ j ∈ Finset.range (m + 1),
          (Nat.choose m j : ℝ) * r ^ j * (1 - r) ^ (m - j) *
            (2 / ((1 + (j : ℝ)) * (2 + (j : ℝ)))) := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- Step 2: `(m+1)*(m+2)*C(m, j) = (j+1)*(j+2)*C(m+2, j+2)`
  have hchoose : ∀ j : ℕ,
      (m + 1) * (m + 2) * Nat.choose m j = (j + 1) * (j + 2) * Nat.choose (m + 2) (j + 2) := by
    intro j
    have h1 : (m + 2) * Nat.choose (m + 1) (j + 1) = Nat.choose (m + 2) (j + 2) * (j + 2) := by
      have := Nat.add_one_mul_choose_eq (m + 1) (j + 1)
      linarith
    have h2 : (m + 1) * Nat.choose m j = Nat.choose (m + 1) (j + 1) * (j + 1) := by
      have := Nat.add_one_mul_choose_eq m j
      linarith
    calc (m + 1) * (m + 2) * Nat.choose m j
      _ = (m + 2) * ((m + 1) * Nat.choose m j) := by ring
      _ = (m + 2) * (Nat.choose (m + 1) (j + 1) * (j + 1)) := by rw [h2]
      _ = ((m + 2) * Nat.choose (m + 1) (j + 1)) * (j + 1) := by ring
      _ = (Nat.choose (m + 2) (j + 2) * (j + 2)) * (j + 1) := by rw [h1]
      _ = (j + 1) * (j + 2) * Nat.choose (m + 2) (j + 2) := by ring
  have hterm : ∀ j ∈ Finset.range (m + 1),
      (Nat.choose m j : ℝ) * r ^ j * (1 - r) ^ (m - j) *
        (2 / ((1 + (j : ℝ)) * (2 + (j : ℝ)))) =
      (2 / (((m : ℝ) + 1) * ((m : ℝ) + 2) * r ^ 2)) *
        ((Nat.choose (m + 2) (j + 2) : ℝ) * r ^ (j + 2) * (1 - r) ^ ((m + 2) - (j + 2))) := by
    intro j _
    have hcast : ((m : ℝ) + 1) * ((m : ℝ) + 2) * (Nat.choose m j : ℝ) =
        (1 + (j : ℝ)) * (2 + (j : ℝ)) * (Nat.choose (m + 2) (j + 2) : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) (hchoose j)
      push_cast at this
      linarith
    have hsub : (m + 2) - (j + 2) = m - j := by omega
    rw [hsub]
    have hne1 : (1 + (j : ℝ)) * (2 + (j : ℝ)) ≠ 0 := by positivity
    have hne2 : ((m : ℝ) + 1) * ((m : ℝ) + 2) * r ^ 2 ≠ 0 := by positivity
    field_simp [hne1, hne2]
    rw [pow_add]
    have hfac : (Nat.choose m j : ℝ) * r ^ j * r ^ 2 * (1 - r) ^ (m - j) * ((m : ℝ) + 1) * ((m : ℝ) + 2) =
        (((m : ℝ) + 1) * ((m : ℝ) + 2) * (Nat.choose m j : ℝ)) * r ^ j * r ^ 2 * (1 - r) ^ (m - j) := by ring
    rw [hfac, hcast]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hstep1
  -- Step 3: the shifted binomial sum is `≤ (r + (1 - r))^(m + 2) = 1`
  have hbinom_le :
      ∑ j ∈ Finset.range (m + 1),
        (Nat.choose (m + 2) (j + 2) : ℝ) * r ^ (j + 2) * (1 - r) ^ ((m + 2) - (j + 2)) ≤ 1 := by
    have hfull : ∑ k ∈ Finset.range (m + 3),
        (Nat.choose (m + 2) k : ℝ) * r ^ k * (1 - r) ^ ((m + 2) - k) = 1 := by
      have h := add_pow r (1 - r) (m + 2)
      rw [add_sub_cancel, one_pow] at h
      conv_rhs => rw [h]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hinj : ∑ j ∈ Finset.range (m + 1),
        (Nat.choose (m + 2) (j + 2) : ℝ) * r ^ (j + 2) * (1 - r) ^ ((m + 2) - (j + 2)) =
      ∑ k ∈ (Finset.range (m + 1)).image (· + 2),
        (Nat.choose (m + 2) k : ℝ) * r ^ k * (1 - r) ^ ((m + 2) - k) := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
    rw [hinj]
    conv_rhs => rw [← hfull]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0.le _))
        (pow_nonneg (sub_nonneg.mpr hr1) _))
    intro k hk
    simp only [Finset.mem_image, Finset.mem_range] at hk ⊢
    obtain ⟨j, hj, rfl⟩ := hk
    omega
  have hstep2 : (2 / (((m : ℝ) + 1) * ((m : ℝ) + 2) * r ^ 2)) *
      ∑ j ∈ Finset.range (m + 1),
        (Nat.choose (m + 2) (j + 2) : ℝ) * r ^ (j + 2) * (1 - r) ^ ((m + 2) - (j + 2)) ≤
      2 / (((m : ℝ) + 1) ^ 2 * r ^ 2) := by
    calc _
      _ ≤ (2 / (((m : ℝ) + 1) * ((m : ℝ) + 2) * r ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left hbinom_le (by positivity)
      _ = 2 / (((m : ℝ) + 1) * ((m : ℝ) + 2) * r ^ 2) := mul_one _
      _ ≤ 2 / (((m : ℝ) + 1) ^ 2 * r ^ 2) := by
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          nlinarith
  linarith

/-- For any fixed subset `S : Finset Ω₂`, averaging `f(|{j : c j ∈ S}|)` over `c : Fin m → Ω₂`
    equals the exact `Binomial(m, |S| / |Ω₂|)` expectation! -/
@[capacity_api]
lemma finAvg_hits_eq_binomial {m : ℕ} (S : Finset Ω₂) (f : ℕ → ℝ) :
    let r : ℝ := (S.card : ℝ) / (Fintype.card Ω₂ : ℝ)
    finAvg (fun c : Fin m → Ω₂ => f ((Finset.univ.filter (fun j : Fin m => c j ∈ S)).card)) =
      ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * r ^ j * (1 - r) ^ (m - j) * f j := by
  dsimp only
  set r : ℝ := (S.card : ℝ) / (Fintype.card Ω₂ : ℝ)
  have hcard_pos : (0 : ℝ) < (Fintype.card Ω₂ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1mr : 1 - r = ((Fintype.card Ω₂ - S.card : ℕ) : ℝ) / (Fintype.card Ω₂ : ℝ) := by
    rw [Nat.cast_sub (Finset.card_le_univ S)]; dsimp [r]; field_simp [hcard_pos.ne']
  -- Group `c : Fin m → Ω₂` by the hit subset `A = {j : c j ∈ S} : Finset (Fin m)`
  simp only [Fintype.expect_eq_sum_div_card]
  have hpart : ∑ c : Fin m → Ω₂, f ((Finset.univ.filter (fun j : Fin m => c j ∈ S)).card) =
      ∑ A : Finset (Fin m),
        (((Finset.univ.filter (fun c : Fin m → Ω₂ =>
            Finset.univ.filter (fun j => c j ∈ S) = A)).card : ℝ) * f A.card) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin m → Ω₂)))
      (t := (Finset.univ : Finset (Finset (Fin m))))
      (g := fun c => Finset.univ.filter (fun j : Fin m => c j ∈ S))
      (fun _ _ => Finset.mem_univ _)
      (fun c => f ((Finset.univ.filter (fun j : Fin m => c j ∈ S)).card))
    rw [← hfib]
    refine Finset.sum_congr rfl fun A _ => ?_
    have hconst : ∀ c ∈ Finset.univ.filter (fun c : Fin m → Ω₂ =>
        Finset.univ.filter (fun j => c j ∈ S) = A),
        f ((Finset.univ.filter (fun j : Fin m => c j ∈ S)).card) = f A.card := by
      intro c hc; rw [(Finset.mem_filter.mp hc).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  -- Exact fiber cardinality: `|S|^|A| * (|Ω₂| - |S|)^(m - |A|)`
  have hfiber : ∀ A : Finset (Fin m),
      (Finset.univ.filter (fun c : Fin m → Ω₂ =>
          Finset.univ.filter (fun j => c j ∈ S) = A)).card =
        S.card ^ A.card * (Fintype.card Ω₂ - S.card) ^ (m - A.card) := by
    intro A
    let F := Finset.univ.filter (fun c : Fin m → Ω₂ => Finset.univ.filter (fun j => c j ∈ S) = A)
    let T := (A → S) × ({ j : Fin m // j ∉ A } → { u : Ω₂ // u ∉ S })
    have hbij : F.card = Fintype.card T := by
      refine Finset.card_bij
        (fun c hc => (fun j => ⟨c j.1, by
            have hA : Finset.univ.filter (fun i : Fin m => c i ∈ S) = A := (Finset.mem_filter.mp hc).2
            let k : Fin m := j.1
            have hk : k ∈ A := j.2
            rw [← hA] at hk
            exact (Finset.mem_filter.mp hk).2⟩,
          fun j => ⟨c j.1, by
            have hA : Finset.univ.filter (fun i : Fin m => c i ∈ S) = A := (Finset.mem_filter.mp hc).2
            intro hmem
            let k : Fin m := j.1
            have hk : k ∈ Finset.univ.filter (fun i : Fin m => c i ∈ S) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
            rw [hA] at hk
            exact j.2 hk⟩))
        (fun _ _ => Finset.mem_univ _)
        (fun c₁ _ c₂ _ heq => by
          funext j
          by_cases hj : j ∈ A
          · exact congrArg Subtype.val (congrFun (Prod.mk.inj heq).1 ⟨j, hj⟩)
          · exact congrArg Subtype.val (congrFun (Prod.mk.inj heq).2 ⟨j, hj⟩))
        (fun ⟨g1, g2⟩ _ => by
          refine ⟨fun j => if hj : j ∈ A then (g1 ⟨j, hj⟩).1 else (g2 ⟨j, hj⟩).1, ?_, ?_⟩
          · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hj : j ∈ A
            · simp [hj, (g1 ⟨j, hj⟩).2]
            · simp [hj, (g2 ⟨j, hj⟩).2]
          · refine Prod.ext ?_ ?_
            · funext j; apply Subtype.ext; simp [j.2]
            · funext j; apply Subtype.ext; simp [j.2])
    rw [hbij]
    simp only [T, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe]
    have hc1 : Fintype.card { j : Fin m // j ∉ A } = m - A.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    have hc2 : Fintype.card { u : Ω₂ // u ∉ S } = Fintype.card Ω₂ - S.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    rw [hc1, hc2]
  rw [hpart]
  simp_rw [hfiber, Fintype.card_fun, Fintype.card_fin]
  -- Group `A : Finset (Fin m)` by `j = A.card ∈ range (m + 1)`
  have hgroup : ∑ A : Finset (Fin m),
      ((S.card ^ A.card * (Fintype.card Ω₂ - S.card) ^ (m - A.card) : ℕ) : ℝ) * f A.card =
      ∑ j ∈ Finset.range (m + 1),
        (Nat.choose m j : ℝ) * ((S.card ^ j * (Fintype.card Ω₂ - S.card) ^ (m - j) : ℕ) : ℝ) * f j := by
    have hfib2 := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Finset (Fin m))))
      (t := Finset.range (m + 1))
      (g := Finset.card)
      (fun A _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ A)))
      (fun A => ((S.card ^ A.card * (Fintype.card Ω₂ - S.card) ^ (m - A.card) : ℕ) : ℝ) * f A.card)
    rw [← hfib2]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hconst : ∀ A ∈ Finset.univ.filter (fun A : Finset (Fin m) => A.card = j),
        ((S.card ^ A.card * (Fintype.card Ω₂ - S.card) ^ (m - A.card) : ℕ) : ℝ) * f A.card =
          ((S.card ^ j * (Fintype.card Ω₂ - S.card) ^ (m - j) : ℕ) : ℝ) * f j := by
      intro A hA; rw [(Finset.mem_filter.mp hA).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard_j : (Finset.univ.filter (fun A : Finset (Fin m) => A.card = j)).card = Nat.choose m j := by
      have : Finset.univ.filter (fun A : Finset (Fin m) => A.card = j) =
          (Finset.univ : Finset (Fin m)).powersetCard j := by
        ext A; simp [Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcard_j, mul_assoc]
  rw [hgroup, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [h1mr]
  push_cast
  have hpow : (Fintype.card Ω₂ : ℝ) ^ m = (Fintype.card Ω₂ : ℝ) ^ j * (Fintype.card Ω₂ : ℝ) ^ (m - j) := by
    rw [← pow_add, Nat.add_sub_of_le hj_le]
  dsimp only [r]
  rw [hpow, div_pow, div_pow]
  field_simp [hcard_pos.ne']

/-- Number of elements in `c₂ : Fin m → Ω₂` matched by at least one element of `c₃ : Fin K → Ω₃`. -/
def restHits {m K : ℕ} (c₂ : Fin m → Ω₂) (c₃ : Fin K → Ω₃) : ℕ :=
  (Finset.univ.filter (fun j : Fin m => ∃ k : Fin K, rel (c₂ j) (c₃ k))).card

omit [DecidableEq Ω₃] in
/-- **Lemma 2 (Combined Inverse-Second-Moment Bound)**:
    If `K * p ≤ 1`, then
    `E[1 / (1 + restHits c₂ c₃)^2] ≤ 32 / ((m + 1)^2 * K^2 * p^2) + (9 / 10)^K`. -/
@[capacity_api]
theorem inv_sq_Srest_le {m K d₂ d₃ : ℕ} (hK : 0 < K) (hd₃_pos : 0 < d₃)
    (hd₃ : ∀ u₂ : Ω₂, (Finset.univ.filter (fun u₃ => rel u₂ u₃)).card = d₃)
    (hd₂ : ∀ u₃ : Ω₃, (Finset.univ.filter (fun u₂ => rel u₂ u₃)).card = d₂)
    (hKp : (K : ℝ) * ((d₃ : ℝ) / (Fintype.card Ω₃ : ℝ)) ≤ 1) :
    let p : ℝ := (d₃ : ℝ) / (Fintype.card Ω₃ : ℝ)
    finAvg (fun c : (Fin m → Ω₂) × (Fin K → Ω₃) =>
      (1 : ℝ) / ((1 + (restHits rel c.1 c.2 : ℝ)) ^ 2)) ≤
      32 / (((m : ℝ) + 1) ^ 2 * (K : ℝ) ^ 2 * p ^ 2) + (9 / 10 : ℝ) ^ K := by
  dsimp only
  set p : ℝ := (d₃ : ℝ) / (Fintype.card Ω₃ : ℝ)
  have hp_pos : 0 < p := div_pos (Nat.cast_pos.mpr hd₃_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  rw [← finAvg_equiv (Equiv.prodComm (Fin K → Ω₃) (Fin m → Ω₂)), finAvg_prod]
  have hinner : ∀ c₃ : Fin K → Ω₃,
      finAvg (fun c₂ : Fin m → Ω₂ => (1 : ℝ) / ((1 + (restHits rel c₂ c₃ : ℝ)) ^ 2)) ≤
        32 / (((m : ℝ) + 1) ^ 2 * (K : ℝ) ^ 2 * p ^ 2) +
          if covFrac rel c₃ < (K : ℝ) * p / 4 then (1 : ℝ) else 0 := by
    intro c₃
    by_cases hlt : covFrac rel c₃ < (K : ℝ) * p / 4
    · simp only [hlt, ↓reduceIte]
      have hle1 : finAvg (fun c₂ : Fin m → Ω₂ => (1 : ℝ) / ((1 + (restHits rel c₂ c₃ : ℝ)) ^ 2)) ≤ 1 := by
        calc _ ≤ finAvg (fun _ : Fin m → Ω₂ => (1 : ℝ)) := finAvg_mono fun c₂ => by
              rw [div_le_one (by positivity)]
              have hnn : (0 : ℝ) ≤ (restHits rel c₂ c₃ : ℝ) := Nat.cast_nonneg _
              nlinarith
          _ = 1 := Fintype.expect_const 1
      have hnn : 0 ≤ 32 / (((m : ℝ) + 1) ^ 2 * (K : ℝ) ^ 2 * p ^ 2) := by positivity
      linarith
    · simp only [hlt, ↓reduceIte, add_zero]
      push Not at hlt
      have hr_pos : 0 < covFrac rel c₃ := lt_of_lt_of_le (by positivity) hlt
      have hr_le1 : covFrac rel c₃ ≤ 1 := by
        unfold covFrac
        exact (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr
          (Nat.cast_le.mpr (Finset.card_le_univ _))
      have hhits : (fun c₂ : Fin m → Ω₂ => (1 : ℝ) / ((1 + (restHits rel c₂ c₃ : ℝ)) ^ 2)) =
          fun c₂ => (fun j : ℕ => (1 : ℝ) / ((1 + (j : ℝ)) ^ 2))
            ((Finset.univ.filter (fun j : Fin m => c₂ j ∈ coveredSet rel c₃)).card) := by
        funext c₂
        have hset : restHits rel c₂ c₃ = (Finset.univ.filter (fun j : Fin m => c₂ j ∈ coveredSet rel c₃)).card := by
          unfold restHits; congr 1; ext j; simp [coveredSet]
        rw [hset]
      rw [hhits]
      have hbin_eq := finAvg_hits_eq_binomial (m := m) (coveredSet rel c₃) (fun j : ℕ => (1 : ℝ) / ((1 + (j : ℝ)) ^ 2))
      dsimp only at hbin_eq
      rw [hbin_eq]
      have hbin := binomial_inv_sq_le m hr_pos hr_le1
      have hrew : (∑ j ∈ Finset.range (m + 1),
          (Nat.choose m j : ℝ) * (covFrac rel c₃) ^ j * (1 - covFrac rel c₃) ^ (m - j) *
            (1 / (1 + (j : ℝ)) ^ 2)) =
          ∑ j ∈ Finset.range (m + 1),
            (Nat.choose m j : ℝ) * (covFrac rel c₃) ^ j * (1 - covFrac rel c₃) ^ (m - j) /
              (1 + (j : ℝ)) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => by ring
      change ∑ j ∈ Finset.range (m + 1),
          (Nat.choose m j : ℝ) * (covFrac rel c₃) ^ j * (1 - covFrac rel c₃) ^ (m - j) *
            (1 / (1 + (j : ℝ)) ^ 2) ≤ _
      rw [hrew]
      calc _ ≤ 2 / (((m : ℝ) + 1) ^ 2 * (covFrac rel c₃) ^ 2) := hbin
        _ ≤ 2 / (((m : ℝ) + 1) ^ 2 * ((K : ℝ) * p / 4) ^ 2) := by
            refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlt 2) (by positivity)
        _ = 32 / (((m : ℝ) + 1) ^ 2 * (K : ℝ) ^ 2 * p ^ 2) := by
            have hne1 : ((m : ℝ) + 1) ^ 2 * ((K : ℝ) * p / 4) ^ 2 ≠ 0 := by positivity
            have hne2 : ((m : ℝ) + 1) ^ 2 * (K : ℝ) ^ 2 * p ^ 2 ≠ 0 := by positivity
            field_simp [hne1, hne2]; ring
  calc _ ≤ finAvg (fun c₃ : Fin K → Ω₃ =>
            32 / (((m : ℝ) + 1) ^ 2 * (K : ℝ) ^ 2 * p ^ 2) +
              if covFrac rel c₃ < (K : ℝ) * p / 4 then (1 : ℝ) else 0) :=
        finAvg_mono hinner
    _ = 32 / (((m : ℝ) + 1) ^ 2 * (K : ℝ) ^ 2 * p ^ 2) +
          finAvg (fun c₃ : Fin K → Ω₃ => if covFrac rel c₃ < (K : ℝ) * p / 4 then (1 : ℝ) else 0) := by
        rw [Finset.expect_add_distrib, Fintype.expect_const]
    _ ≤ 32 / (((m : ℝ) + 1) ^ 2 * (K : ℝ) ^ 2 * p ^ 2) + (9 / 10 : ℝ) ^ K := by
        linarith [covered_fraction_tail_le rel hd₃_pos hd₃ hd₂ hKp]

/-! ### 4. Pointwise Tie-Breaking Domination Lemmas (Events 1/2, 3a/4a, 3b/4b) -/

/-- Uniform matching pair, with `none` selected exactly when the bin is empty. -/
def matchingChoice {N₂ N₃ : ℕ} (c₂ : Fin N₂ → Ω₂) (c₃ : Fin N₃ → Ω₃) :
    FiniteDistribution (Option (Fin N₂ × Fin N₃)) :=
  let pairs := matchSet rel c₂ c₃
  FiniteDistribution.ofPMF (if h : pairs.Nonempty then
    PMF.uniformOfFinset (pairs.map Function.Embedding.some) h.map
  else PMF.pure none)

omit [Fintype Ω₂] [Fintype Ω₃] [Nonempty Ω₂] [Nonempty Ω₃] [DecidableEq Ω₂] [DecidableEq Ω₃] in
@[capacity_api]
lemma matchingChoice_none {N₂ N₃ : ℕ} (c₂ : Fin N₂ → Ω₂) (c₃ : Fin N₃ → Ω₃) :
    matchingChoice rel c₂ c₃ none = if (matchSet rel c₂ c₃).Nonempty then 0 else 1 := by
  by_cases h : (matchSet rel c₂ c₃).Nonempty <;> simp [matchingChoice, h, PMF.pure_apply]

/-- Point mass of an individual candidate in the tie-breaking law. -/
def selProb {N₂ N₃ : ℕ} (c₂ : Fin N₂ → Ω₂) (c₃ : Fin N₃ → Ω₃) (j : Fin N₂) (k : Fin N₃) : ℝ :=
  matchingChoice rel c₂ c₃ (some (j, k))

omit [Fintype Ω₂] [Fintype Ω₃] [Nonempty Ω₂] [Nonempty Ω₃] [DecidableEq Ω₂] [DecidableEq Ω₃] in
@[capacity_api]
lemma selProb_apply {N₂ N₃ : ℕ} (c₂ : Fin N₂ → Ω₂) (c₃ : Fin N₃ → Ω₃) (j : Fin N₂) (k : Fin N₃) :
    selProb rel c₂ c₃ j k =
      if rel (c₂ j) (c₃ k) then (1 : ℝ) / (matchSet rel c₂ c₃).card else 0 := by
  by_cases h : rel (c₂ j) (c₃ k)
  · have hm : (j, k) ∈ matchSet rel c₂ c₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    simp [selProb, matchingChoice, h, (show (matchSet rel c₂ c₃).Nonempty from ⟨_, hm⟩), hm, one_div]
  · have hm : (j, k) ∉ matchSet rel c₂ c₃ := by simp [matchSet, h]
    by_cases hs : (matchSet rel c₂ c₃).Nonempty <;> simp [selProb, matchingChoice, h, hs, hm, PMF.pure_apply]

omit [Fintype Ω₂] [Fintype Ω₃] [Nonempty Ω₂] [Nonempty Ω₃] [DecidableEq Ω₂] [DecidableEq Ω₃] in
@[capacity_api]
lemma selProb_sum_le_one {N₂ N₃ : ℕ} (c₂ : Fin N₂ → Ω₂) (c₃ : Fin N₃ → Ω₃) :
    ∑ j, ∑ k, selProb rel c₂ c₃ j k ≤ 1 := by
  have h := (matchingChoice rel c₂ c₃).sum_probability_eq_one
  rw [Fintype.sum_option, Fintype.sum_prod_type] at h
  unfold selProb
  linarith [(matchingChoice rel c₂ c₃).probability_nonnegative none]

omit [Fintype Ω₂] [Fintype Ω₃] [Nonempty Ω₂] [Nonempty Ω₃] [DecidableEq Ω₂] [DecidableEq Ω₃] in
@[capacity_api]
lemma selProb_nonneg {N₂ N₃ : ℕ} (c₂ : Fin N₂ → Ω₂) (c₃ : Fin N₃ → Ω₃) (j : Fin N₂) (k : Fin N₃) :
    0 ≤ selProb rel c₂ c₃ j k :=
  (matchingChoice rel c₂ c₃).nonnegative _

omit [Fintype Ω₂] [Fintype Ω₃] [Nonempty Ω₂] [Nonempty Ω₃] [DecidableEq Ω₂] [DecidableEq Ω₃] in
/-- Each matching row other than the fixed row contributes a distinct pair. -/
private lemma card_matchSet_ge_one_add_restHits {N₂ N₃ m : ℕ}
    (c₂ : Fin N₂ → Ω₂) (c₃ : Fin N₃ → Ω₃) (j₀ : Fin N₂) (k₀ : Fin N₃)
    (hmatch : rel (c₂ j₀) (c₃ k₀))
    (emb2 : Fin m ↪ Fin N₂) (hnot : ∀ i : Fin m, emb2 i ≠ j₀)
    (emb3 : Fin (N₃ - 1) ↪ Fin N₃) :
    1 + restHits rel (c₂ ∘ emb2) (c₃ ∘ emb3) ≤ (matchSet rel c₂ c₃).card := by
  classical
  -- Map each `i ∈ hits` to `(emb2 i, emb3 (choose k)) ∈ matchSet \ {(j₀, k₀)}`
  let hits := Finset.univ.filter (fun i : Fin m => ∃ l : Fin (N₃ - 1), rel (c₂ (emb2 i)) (c₃ (emb3 l)))
  have hmem0 : (j₀, k₀) ∈ matchSet rel c₂ c₃ := by
    simp [matchSet, hmatch]
  have hsub : hits.card ≤ ((matchSet rel c₂ c₃).erase (j₀, k₀)).card := by
    refine Finset.card_le_card_of_injOn
      (fun i => (emb2 i, if h : ∃ l : Fin (N₃ - 1), rel (c₂ (emb2 i)) (c₃ (emb3 l))
        then emb3 (Classical.choose h) else k₀))
      ?_ ?_
    · intro i hi
      have hEx : ∃ l : Fin (N₃ - 1), rel (c₂ (emb2 i)) (c₃ (emb3 l)) :=
        (Finset.mem_filter.mp hi).2
      rw [Finset.mem_coe, Finset.mem_erase, matchSet, Finset.mem_filter]
      simp only [hEx, ↓reduceDIte, Finset.mem_univ, true_and]
      exact ⟨fun hEq => hnot i (Prod.mk.inj hEq).1, Classical.choose_spec hEx⟩
    · intro i₁ _ i₂ _ hEq
      exact emb2.injective (Prod.mk.inj hEq).1
  have herase := Finset.card_erase_of_mem hmem0
  change 1 + hits.card ≤ (matchSet rel c₂ c₃).card
  have hpos : 0 < (matchSet rel c₂ c₃).card := Finset.card_pos.mpr ⟨(j₀, k₀), hmem0⟩
  omega

private lemma card_ne_fin {N : ℕ} (k₀ : Fin N) :
    Fintype.card { k : Fin N // k ≠ k₀ } = N - 1 := by
  have hset : (Finset.univ.filter (fun k : Fin N => k ≠ k₀)) = Finset.univ.erase k₀ := by
    ext k; simp
  rw [Fintype.card_subtype, hset, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

private def splitOneIdx {N : ℕ} (k₀ : Fin N) : Fin (N - 1) ≃ { k : Fin N // k ≠ k₀ } :=
  (Fintype.equivFinOfCardEq (card_ne_fin k₀)).symm

private def splitOneEmb {N : ℕ} (k₀ : Fin N) : Fin (N - 1) ↪ Fin N :=
  ⟨fun l => (splitOneIdx k₀ l).1, fun _ _ h => (splitOneIdx k₀).injective (Subtype.ext h)⟩

private def splitOneEquiv {N : ℕ} (α : Type*) (k₀ : Fin N) :
    (Fin N → α) ≃ α × (Fin (N - 1) → α) where
  toFun c := (c k₀, fun l => c (splitOneIdx k₀ l).1)
  invFun p k := if h : k = k₀ then p.1 else p.2 ((splitOneIdx k₀).symm ⟨k, h⟩)
  left_inv c := by
    funext k; dsimp only
    by_cases h : k = k₀
    · simp [h]
    · simp only [h, ↓reduceDIte]
      rw [Equiv.apply_symm_apply]
  right_inv p := by
    refine Prod.ext (by simp) ?_
    funext l; dsimp only
    have hne : (splitOneIdx k₀ l).1 ≠ k₀ := (splitOneIdx k₀ l).2
    simp only [hne, ↓reduceDIte]
    have heq : (⟨(splitOneIdx k₀ l).1, hne⟩ : { k : Fin N // k ≠ k₀ }) = splitOneIdx k₀ l :=
      Subtype.ext rfl
    rw [heq, Equiv.symm_apply_apply]

private lemma splitOneEquiv_symm_self {N : ℕ} {α : Type*} (k₀ : Fin N) (a : α)
    (c' : Fin (N - 1) → α) : (splitOneEquiv α k₀).symm (a, c') k₀ = a := by
  simp [splitOneEquiv]

private lemma splitOneEquiv_symm_comp {N : ℕ} {α : Type*} (k₀ : Fin N) (a : α)
    (c' : Fin (N - 1) → α) : (splitOneEquiv α k₀).symm (a, c') ∘ splitOneEmb k₀ = c' := by
  funext l
  change (splitOneEquiv α k₀).symm (a, c') (splitOneIdx k₀ l).1 = c' l
  have hne : (splitOneIdx k₀ l).1 ≠ k₀ := (splitOneIdx k₀ l).2
  dsimp only [splitOneEquiv, Equiv.coe_fn_symm_mk]
  simp only [hne, ↓reduceDIte]
  have heq : (⟨(splitOneIdx k₀ l).1, hne⟩ : { k : Fin N // k ≠ k₀ }) = splitOneIdx k₀ l :=
    Subtype.ext rfl
  rw [heq, Equiv.symm_apply_apply]

private lemma card_ne2_fin {N : ℕ} {j₁ j₂ : Fin N} (hne : j₁ ≠ j₂) :
    Fintype.card { j : Fin N // j ≠ j₁ ∧ j ≠ j₂ } = N - 2 := by
  have hset : (Finset.univ.filter (fun j : Fin N => j ≠ j₁ ∧ j ≠ j₂)) =
      (Finset.univ.erase j₁).erase j₂ := by ext j; simp [and_comm]
  rw [Fintype.card_subtype, hset,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

private def splitTwoIdx {N : ℕ} {j₁ j₂ : Fin N} (hne : j₁ ≠ j₂) :
    Fin (N - 2) ≃ { j : Fin N // j ≠ j₁ ∧ j ≠ j₂ } :=
  (Fintype.equivFinOfCardEq (card_ne2_fin hne)).symm

private def splitTwoEmb {N : ℕ} {j₁ j₂ : Fin N} (hne : j₁ ≠ j₂) : Fin (N - 2) ↪ Fin N :=
  ⟨fun i => (splitTwoIdx hne i).1, fun _ _ h => (splitTwoIdx hne).injective (Subtype.ext h)⟩

private def splitTwoEquiv {N : ℕ} (α : Type*) {j₁ j₂ : Fin N} (hne : j₁ ≠ j₂) :
    (Fin N → α) ≃ (α × α) × (Fin (N - 2) → α) where
  toFun c := ((c j₁, c j₂), fun i => c (splitTwoIdx hne i).1)
  invFun p j :=
    if h1 : j = j₁ then p.1.1
    else if h2 : j = j₂ then p.1.2
    else p.2 ((splitTwoIdx hne).symm ⟨j, h1, h2⟩)
  left_inv c := by
    funext j; dsimp only; split_ifs with h1 h2
    · exact h1 ▸ rfl
    · exact h2 ▸ rfl
    · rw [Equiv.apply_symm_apply]
  right_inv p := by
    refine Prod.ext (Prod.ext (by simp) (by simp [hne.symm])) ?_
    funext i; dsimp only
    have h := (splitTwoIdx hne i).2
    simp only [h.1, h.2, ↓reduceDIte]
    have heq : (⟨(splitTwoIdx hne i).1, h.1, h.2⟩ : { j : Fin N // j ≠ j₁ ∧ j ≠ j₂ }) =
        splitTwoIdx hne i := Subtype.ext rfl
    rw [heq, Equiv.symm_apply_apply]

private lemma splitTwoEquiv_symm_fst {N : ℕ} {α : Type*} {j₁ j₂ : Fin N} (hne : j₁ ≠ j₂)
    (a b : α) (c' : Fin (N - 2) → α) : (splitTwoEquiv α hne).symm ((a, b), c') j₁ = a := by
  simp [splitTwoEquiv]

private lemma splitTwoEquiv_symm_snd {N : ℕ} {α : Type*} {j₁ j₂ : Fin N} (hne : j₁ ≠ j₂)
    (a b : α) (c' : Fin (N - 2) → α) : (splitTwoEquiv α hne).symm ((a, b), c') j₂ = b := by
  simp [splitTwoEquiv, hne.symm]

private lemma splitTwoEquiv_symm_comp {N : ℕ} {α : Type*} {j₁ j₂ : Fin N} (hne : j₁ ≠ j₂)
    (a b : α) (c' : Fin (N - 2) → α) :
    (splitTwoEquiv α hne).symm ((a, b), c') ∘ splitTwoEmb hne = c' := by
  funext i
  change (splitTwoEquiv α hne).symm ((a, b), c') (splitTwoIdx hne i).1 = c' i
  have h := (splitTwoIdx hne i).2
  dsimp only [splitTwoEquiv, Equiv.coe_fn_symm_mk]
  simp only [h.1, h.2, ↓reduceDIte]
  have heq : (⟨(splitTwoIdx hne i).1, h.1, h.2⟩ : { j : Fin N // j ≠ j₁ ∧ j ≠ j₂ }) =
      splitTwoIdx hne i := Subtype.ext rfl
  rw [heq, Equiv.symm_apply_apply]

omit [Fintype Ω₂] [Nonempty Ω₂] [DecidableEq Ω₂] in
/-- Helper: given fixed `c₂ : Fin N₂ → Ω₂`, fixed `j₀ : Fin N₂`, fixed `u₃ : Ω₃` with `rel (c₂ j₀) u₃`,
    and any embedding `emb2 : Fin m ↪ Fin N₂` avoiding `j₀`,
    `avg_{c₃} [∑_k 1{c₃ k = u₃} * selProb c₂ c₃ j₀ k] ≤ (N₃ / |Ω₃|) * avg_{c₃' : Fin (N₃-1) → Ω₃} [1 / (1 + restHits (c₂ ∘ emb2) c₃')]`. -/
private lemma inner_selProb_le {N₂ N₃ m : ℕ}
    (c₂ : Fin N₂ → Ω₂) (j₀ : Fin N₂) (u₃ : Ω₃) (hmatch : rel (c₂ j₀) u₃)
    (emb2 : Fin m ↪ Fin N₂) (hnot : ∀ i : Fin m, emb2 i ≠ j₀) :
    finAvg (fun c₃ : Fin N₃ → Ω₃ =>
        ∑ k : Fin N₃, if c₃ k = u₃ then selProb rel c₂ c₃ j₀ k else 0) ≤
      ((N₃ : ℝ) / (Fintype.card Ω₃ : ℝ)) *
        finAvg (fun c₃' : Fin (N₃ - 1) → Ω₃ =>
          (1 : ℝ) / (1 + (restHits rel (c₂ ∘ emb2) c₃' : ℝ))) := by
  have hsum : finAvg (fun c₃ : Fin N₃ → Ω₃ =>
        ∑ k : Fin N₃, if c₃ k = u₃ then selProb rel c₂ c₃ j₀ k else 0) =
      ∑ k : Fin N₃, finAvg (fun c₃ : Fin N₃ → Ω₃ =>
        if c₃ k = u₃ then selProb rel c₂ c₃ j₀ k else 0) := by
    simp only [Fintype.expect_eq_sum_div_card]; rw [Finset.sum_comm, Finset.sum_div]
  rw [hsum]
  have hterm : ∀ k₀ : Fin N₃,
      finAvg (fun c₃ : Fin N₃ → Ω₃ => if c₃ k₀ = u₃ then selProb rel c₂ c₃ j₀ k₀ else 0) ≤
        ((1 : ℝ) / (Fintype.card Ω₃ : ℝ)) *
          finAvg (fun c₃' : Fin (N₃ - 1) → Ω₃ =>
            (1 : ℝ) / (1 + (restHits rel (c₂ ∘ emb2) c₃' : ℝ))) := by
    intro k₀
    rw [← finAvg_equiv (splitOneEquiv Ω₃ k₀).symm, finAvg_prod]
    have hpt : ∀ a : Ω₃,
        finAvg (fun c₃' : Fin (N₃ - 1) → Ω₃ =>
          if (splitOneEquiv Ω₃ k₀).symm (a, c₃') k₀ = u₃ then
            selProb rel c₂ ((splitOneEquiv Ω₃ k₀).symm (a, c₃')) j₀ k₀ else 0) ≤
        if a = u₃ then
          finAvg (fun c₃' : Fin (N₃ - 1) → Ω₃ => (1 : ℝ) / (1 + (restHits rel (c₂ ∘ emb2) c₃' : ℝ)))
        else 0 := by
      intro a
      by_cases ha : a = u₃
      · subst ha
        simp only [↓reduceIte]
        refine finAvg_mono fun c₃' => ?_
        have hk0 := splitOneEquiv_symm_self k₀ a c₃'
        have hcomp := splitOneEquiv_symm_comp k₀ a c₃'
        simp only [hk0, ↓reduceIte, selProb_apply, hmatch]
        have hge := card_matchSet_ge_one_add_restHits rel c₂ ((splitOneEquiv Ω₃ k₀).symm (a, c₃')) j₀ k₀
          (by simpa [hk0] using hmatch) emb2 hnot (splitOneEmb k₀)
        rw [hcomp] at hge
        have hge_r : (1 : ℝ) + (restHits rel (c₂ ∘ emb2) c₃' : ℝ) ≤
            ((matchSet rel c₂ ((splitOneEquiv Ω₃ k₀).symm (a, c₃'))).card : ℝ) := by exact_mod_cast hge
        exact one_div_le_one_div_of_le (by positivity) hge_r
      · simp only [ha, ↓reduceIte]
        have h0 : ∀ c₃' : Fin (N₃ - 1) → Ω₃,
            (if (splitOneEquiv Ω₃ k₀).symm (a, c₃') k₀ = u₃ then
              selProb rel c₂ ((splitOneEquiv Ω₃ k₀).symm (a, c₃')) j₀ k₀ else 0) = 0 := by
          intro c₃'; rw [splitOneEquiv_symm_self]; simp [ha]
        simp_rw [h0]; rw [Fintype.expect_const]
    calc _ ≤ finAvg (fun a : Ω₃ => if a = u₃ then
              finAvg (fun c₃' : Fin (N₃ - 1) → Ω₃ =>
                (1 : ℝ) / (1 + (restHits rel (c₂ ∘ emb2) c₃' : ℝ))) else 0) :=
          finAvg_mono hpt
      _ = ((1 : ℝ) / (Fintype.card Ω₃ : ℝ)) *
            finAvg (fun c₃' : Fin (N₃ - 1) → Ω₃ =>
              (1 : ℝ) / (1 + (restHits rel (c₂ ∘ emb2) c₃' : ℝ))) := by
          simp only [Fintype.expect_eq_sum_div_card]; rw [Finset.sum_ite_eq' Finset.univ u₃]; simp [div_eq_mul_inv, mul_comm]
  calc ∑ k : Fin N₃, finAvg (fun c₃ : Fin N₃ → Ω₃ =>
          if c₃ k = u₃ then selProb rel c₂ c₃ j₀ k else 0)
    _ ≤ ∑ _k : Fin N₃, ((1 : ℝ) / (Fintype.card Ω₃ : ℝ)) *
          finAvg (fun c₃' : Fin (N₃ - 1) → Ω₃ =>
            (1 : ℝ) / (1 + (restHits rel (c₂ ∘ emb2) c₃' : ℝ))) := Finset.sum_le_sum fun k _ => hterm k
    _ = ((N₃ : ℝ) / (Fintype.card Ω₃ : ℝ)) *
          finAvg (fun c₃' : Fin (N₃ - 1) → Ω₃ =>
            (1 : ℝ) / (1 + (restHits rel (c₂ ∘ emb2) c₃' : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Pointwise single-codeword tie-breaking domination** (for Events 1 & 2):
    for any matching `(u₂, u₃)`,
    `Pr(X = (u₂, u₃)) ≤ (N₂ N₃ / (|Ω₂| |Ω₃|)) * √(E[1 / (1 + restHits_{N₂-2, N₃-1})^2])`. -/
@[capacity_api]
theorem tieBreak_single_le {N₂ N₃ : ℕ} (hN₂ : 2 ≤ N₂)
    (u₂ : Ω₂) (u₃ : Ω₃) (hmatch : rel u₂ u₃) :
    finAvg (fun c : (Fin N₂ → Ω₂) × (Fin N₃ → Ω₃) =>
        ∑ j : Fin N₂, ∑ k : Fin N₃,
          if c.1 j = u₂ ∧ c.2 k = u₃ then selProb rel c.1 c.2 j k else 0) ≤
      ((N₂ : ℝ) * (N₃ : ℝ) / ((Fintype.card Ω₂ : ℝ) * (Fintype.card Ω₃ : ℝ))) *
        Real.sqrt (finAvg (fun c : (Fin (N₂ - 2) → Ω₂) × (Fin (N₃ - 1) → Ω₃) =>
          (1 : ℝ) / ((1 + (restHits rel c.1 c.2 : ℝ)) ^ 2))) := by
  have hsum : finAvg (fun c : (Fin N₂ → Ω₂) × (Fin N₃ → Ω₃) =>
        ∑ j : Fin N₂, ∑ k : Fin N₃,
          if c.1 j = u₂ ∧ c.2 k = u₃ then selProb rel c.1 c.2 j k else 0) =
      ∑ j : Fin N₂, finAvg (fun c : (Fin N₂ → Ω₂) × (Fin N₃ → Ω₃) =>
        if c.1 j = u₂ then ∑ k : Fin N₃, if c.2 k = u₃ then selProb rel c.1 c.2 j k else 0 else 0) := by
    simp only [Fintype.expect_eq_sum_div_card]
    have hrew : ∀ c : (Fin N₂ → Ω₂) × (Fin N₃ → Ω₃),
        (∑ j : Fin N₂, ∑ k : Fin N₃,
          if c.1 j = u₂ ∧ c.2 k = u₃ then selProb rel c.1 c.2 j k else 0) =
        ∑ j : Fin N₂, if c.1 j = u₂ then
          ∑ k : Fin N₃, if c.2 k = u₃ then selProb rel c.1 c.2 j k else 0 else 0 := by
      intro c; refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : c.1 j = u₂ <;> simp [hj]
    simp_rw [hrew]
    rw [Finset.sum_comm, Finset.sum_div]
  rw [hsum]
  set B := finAvg (fun c : (Fin (N₂ - 2) → Ω₂) × (Fin (N₃ - 1) → Ω₃) =>
    (1 : ℝ) / ((1 + (restHits rel c.1 c.2 : ℝ)) ^ 2))
  have hB_nn : 0 ≤ B := finAvg_nonneg fun _ => by positivity
  have hterm : ∀ j₀ : Fin N₂,
      finAvg (fun c : (Fin N₂ → Ω₂) × (Fin N₃ → Ω₃) =>
        if c.1 j₀ = u₂ then ∑ k : Fin N₃, if c.2 k = u₃ then selProb rel c.1 c.2 j₀ k else 0 else 0) ≤
      ((N₃ : ℝ) / ((Fintype.card Ω₂ : ℝ) * (Fintype.card Ω₃ : ℝ))) * Real.sqrt B := by
    intro j₀
    -- Pick a second distinct index `j₁ ≠ j₀` so we embed `Fin (N₂ - 2)` avoiding both `j₀, j₁`
    have hex : ∃ j₁ : Fin N₂, j₁ ≠ j₀ := by
      by_cases h0 : j₀ = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by subst h0; intro h; cases h⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
    obtain ⟨j₁, hj₁⟩ := hex
    have hne : j₀ ≠ j₁ := hj₁.symm
    rw [finAvg_prod, ← finAvg_equiv (splitTwoEquiv Ω₂ hne).symm, finAvg_prod]
    have hpt : ∀ ab : Ω₂ × Ω₂,
        finAvg (fun c₂' : Fin (N₂ - 2) → Ω₂ =>
          finAvg (fun c₃ : Fin N₃ → Ω₃ =>
            if (splitTwoEquiv Ω₂ hne).symm (ab, c₂') j₀ = u₂ then
              ∑ k : Fin N₃, if c₃ k = u₃ then
                selProb rel ((splitTwoEquiv Ω₂ hne).symm (ab, c₂')) c₃ j₀ k else 0
            else 0)) ≤
        if ab.1 = u₂ then ((N₃ : ℝ) / (Fintype.card Ω₃ : ℝ)) * Real.sqrt B else 0 := by
      intro ⟨a, b⟩
      by_cases ha : a = u₂
      · subst ha
        simp only [↓reduceIte]
        have hstep1 : ∀ c₂' : Fin (N₂ - 2) → Ω₂,
            finAvg (fun c₃ : Fin N₃ → Ω₃ =>
              if (splitTwoEquiv Ω₂ hne).symm ((a, b), c₂') j₀ = a then
                ∑ k : Fin N₃, if c₃ k = u₃ then
                  selProb rel ((splitTwoEquiv Ω₂ hne).symm ((a, b), c₂')) c₃ j₀ k else 0
              else 0) ≤
            ((N₃ : ℝ) / (Fintype.card Ω₃ : ℝ)) *
              finAvg (fun c₃' : Fin (N₃ - 1) → Ω₃ => (1 : ℝ) / (1 + (restHits rel c₂' c₃' : ℝ))) := by
          intro c₂'
          have hj0 := splitTwoEquiv_symm_fst hne a b c₂'
          have hcomp := splitTwoEquiv_symm_comp hne a b c₂'
          simp only [hj0, ↓reduceIte]
          have hin := inner_selProb_le (N₃ := N₃) rel ((splitTwoEquiv Ω₂ hne).symm ((a, b), c₂')) j₀ u₃
            (by simpa [hj0] using hmatch) (splitTwoEmb hne) (fun i => (splitTwoIdx hne i).2.1)
          rwa [hcomp] at hin
        calc _ ≤ finAvg (fun c₂' : Fin (N₂ - 2) → Ω₂ =>
                ((N₃ : ℝ) / (Fintype.card Ω₃ : ℝ)) *
                  finAvg (fun c₃' : Fin (N₃ - 1) → Ω₃ => (1 : ℝ) / (1 + (restHits rel c₂' c₃' : ℝ)))) :=
              finAvg_mono hstep1
          _ = ((N₃ : ℝ) / (Fintype.card Ω₃ : ℝ)) *
                finAvg (fun c : (Fin (N₂ - 2) → Ω₂) × (Fin (N₃ - 1) → Ω₃) =>
                  (1 : ℝ) / (1 + (restHits rel c.1 c.2 : ℝ))) := by
              rw [finAvg_mul_const, finAvg_prod (fun c : (Fin (N₂ - 2) → Ω₂) × (Fin (N₃ - 1) → Ω₃) =>
                (1 : ℝ) / (1 + (restHits rel c.1 c.2 : ℝ)))]
          _ ≤ ((N₃ : ℝ) / (Fintype.card Ω₃ : ℝ)) * Real.sqrt B := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hcs := sq_finAvg_le_finAvg_sq
                (fun c : (Fin (N₂ - 2) → Ω₂) × (Fin (N₃ - 1) → Ω₃) =>
                  (1 : ℝ) / (1 + (restHits rel c.1 c.2 : ℝ)))
              have hsq_eq : finAvg (fun c : (Fin (N₂ - 2) → Ω₂) × (Fin (N₃ - 1) → Ω₃) =>
                  ((1 : ℝ) / (1 + (restHits rel c.1 c.2 : ℝ))) ^ 2) = B := by
                dsimp [B]; congr 1; funext c; rw [one_div_pow]
              rw [hsq_eq] at hcs
              exact Real.le_sqrt_of_sq_le hcs
      · simp only [ha, ↓reduceIte]
        have h0 : ∀ c₂' : Fin (N₂ - 2) → Ω₂,
            finAvg (fun c₃ : Fin N₃ → Ω₃ =>
              if (splitTwoEquiv Ω₂ hne).symm ((a, b), c₂') j₀ = u₂ then
                ∑ k : Fin N₃, if c₃ k = u₃ then
                  selProb rel ((splitTwoEquiv Ω₂ hne).symm ((a, b), c₂')) c₃ j₀ k else 0
              else 0) = 0 := by
          intro c₂'
          have : ∀ c₃, (if (splitTwoEquiv Ω₂ hne).symm ((a, b), c₂') j₀ = u₂ then
              ∑ k : Fin N₃, if c₃ k = u₃ then
                selProb rel ((splitTwoEquiv Ω₂ hne).symm ((a, b), c₂')) c₃ j₀ k else 0
            else 0) = 0 := fun _ => by rw [splitTwoEquiv_symm_fst]; simp [ha]
          simp_rw [this]; rw [Fintype.expect_const]
        simp_rw [h0]; rw [Fintype.expect_const]
    calc _ ≤ finAvg (fun ab : Ω₂ × Ω₂ =>
            if ab.1 = u₂ then ((N₃ : ℝ) / (Fintype.card Ω₃ : ℝ)) * Real.sqrt B else 0) :=
          finAvg_mono hpt
      _ = ((N₃ : ℝ) / ((Fintype.card Ω₂ : ℝ) * (Fintype.card Ω₃ : ℝ))) * Real.sqrt B := by
          rw [finAvg_prod]
          have hconst : ∀ a : Ω₂, finAvg (fun _ : Ω₂ =>
              if a = u₂ then ((N₃ : ℝ) / (Fintype.card Ω₃ : ℝ)) * Real.sqrt B else 0) =
              if a = u₂ then ((N₃ : ℝ) / (Fintype.card Ω₃ : ℝ)) * Real.sqrt B else 0 :=
            fun _ => Fintype.expect_const _
          simp_rw [hconst]
          simp only [Fintype.expect_eq_sum_div_card]; rw [Finset.sum_ite_eq' Finset.univ u₂]; simp; ring
  calc ∑ j : Fin N₂, _
    _ ≤ ∑ _j : Fin N₂, ((N₃ : ℝ) / ((Fintype.card Ω₂ : ℝ) * (Fintype.card Ω₃ : ℝ))) * Real.sqrt B :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = ((N₂ : ℝ) * (N₃ : ℝ) / ((Fintype.card Ω₂ : ℝ) * (Fintype.card Ω₃ : ℝ))) * Real.sqrt B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Pointwise distinct-index tie-breaking domination** (Events 3a & 4a):
    for any matching `(u₂, u₃)` and `(u₂', u₃')`,
    `Pr(k₂* ≠ k̂₂*, (U₂, U₃) = (u₂, u₃), (Û₂, Û₃) = (u₂', u₃')) ≤ (N₂² N₃² / (|Ω₂|² |Ω₃|²)) * B_inv2`. -/
@[capacity_api]
theorem tieBreak_distinct_le {N₂ N₃ : ℕ}
    (u₂ u₂' : Ω₂) (u₃ u₃' : Ω₃) (hm1 : rel u₂ u₃) (hm2 : rel u₂' u₃') :
    finAvg (fun c : (Fin N₂ → Ω₂) × (Fin N₃ → Ω₃) × (Fin N₃ → Ω₃) =>
        ∑ j₁ : Fin N₂, ∑ j₂ : Fin N₂,
          if j₁ ≠ j₂ ∧ c.1 j₁ = u₂ ∧ c.1 j₂ = u₂' then
            (∑ k₁ : Fin N₃, if c.2.1 k₁ = u₃ then selProb rel c.1 c.2.1 j₁ k₁ else 0) *
            (∑ k₂ : Fin N₃, if c.2.2 k₂ = u₃' then selProb rel c.1 c.2.2 j₂ k₂ else 0)
          else 0) ≤
      ((N₂ : ℝ) ^ 2 * (N₃ : ℝ) ^ 2 / ((Fintype.card Ω₂ : ℝ) ^ 2 * (Fintype.card Ω₃ : ℝ) ^ 2)) *
        finAvg (fun c : (Fin (N₂ - 2) → Ω₂) × (Fin (N₃ - 1) → Ω₃) =>
          (1 : ℝ) / ((1 + (restHits rel c.1 c.2 : ℝ)) ^ 2)) := by
  set B := finAvg (fun c : (Fin (N₂ - 2) → Ω₂) × (Fin (N₃ - 1) → Ω₃) =>
    (1 : ℝ) / ((1 + (restHits rel c.1 c.2 : ℝ)) ^ 2))
  have hsum : finAvg (fun c : (Fin N₂ → Ω₂) × (Fin N₃ → Ω₃) × (Fin N₃ → Ω₃) =>
        ∑ j₁ : Fin N₂, ∑ j₂ : Fin N₂,
          if j₁ ≠ j₂ ∧ c.1 j₁ = u₂ ∧ c.1 j₂ = u₂' then
            (∑ k₁ : Fin N₃, if c.2.1 k₁ = u₃ then selProb rel c.1 c.2.1 j₁ k₁ else 0) *
            (∑ k₂ : Fin N₃, if c.2.2 k₂ = u₃' then selProb rel c.1 c.2.2 j₂ k₂ else 0)
          else 0) =
      ∑ j₁ : Fin N₂, ∑ j₂ : Fin N₂,
        finAvg (fun c : (Fin N₂ → Ω₂) × (Fin N₃ → Ω₃) × (Fin N₃ → Ω₃) =>
          if j₁ ≠ j₂ ∧ c.1 j₁ = u₂ ∧ c.1 j₂ = u₂' then
            (∑ k₁ : Fin N₃, if c.2.1 k₁ = u₃ then selProb rel c.1 c.2.1 j₁ k₁ else 0) *
            (∑ k₂ : Fin N₃, if c.2.2 k₂ = u₃' then selProb rel c.1 c.2.2 j₂ k₂ else 0)
          else 0) := by
    simp only [Fintype.expect_eq_sum_div_card]
    rw [Finset.sum_comm]
    have hcomm : ∀ j₁ : Fin N₂,
        (∑ c : (Fin N₂ → Ω₂) × (Fin N₃ → Ω₃) × (Fin N₃ → Ω₃), ∑ j₂ : Fin N₂,
          if j₁ ≠ j₂ ∧ c.1 j₁ = u₂ ∧ c.1 j₂ = u₂' then
            (∑ k₁ : Fin N₃, if c.2.1 k₁ = u₃ then selProb rel c.1 c.2.1 j₁ k₁ else 0) *
            (∑ k₂ : Fin N₃, if c.2.2 k₂ = u₃' then selProb rel c.1 c.2.2 j₂ k₂ else 0)
          else 0) =
        ∑ j₂ : Fin N₂, ∑ c : (Fin N₂ → Ω₂) × (Fin N₃ → Ω₃) × (Fin N₃ → Ω₃),
          if j₁ ≠ j₂ ∧ c.1 j₁ = u₂ ∧ c.1 j₂ = u₂' then
            (∑ k₁ : Fin N₃, if c.2.1 k₁ = u₃ then selProb rel c.1 c.2.1 j₁ k₁ else 0) *
            (∑ k₂ : Fin N₃, if c.2.2 k₂ = u₃' then selProb rel c.1 c.2.2 j₂ k₂ else 0)
          else 0 := fun _ => Finset.sum_comm
    simp_rw [hcomm]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_div _ _ _
  rw [hsum]
  have hterm : ∀ j₁ j₂ : Fin N₂,
      finAvg (fun c : (Fin N₂ → Ω₂) × (Fin N₃ → Ω₃) × (Fin N₃ → Ω₃) =>
        if j₁ ≠ j₂ ∧ c.1 j₁ = u₂ ∧ c.1 j₂ = u₂' then
          (∑ k₁ : Fin N₃, if c.2.1 k₁ = u₃ then selProb rel c.1 c.2.1 j₁ k₁ else 0) *
          (∑ k₂ : Fin N₃, if c.2.2 k₂ = u₃' then selProb rel c.1 c.2.2 j₂ k₂ else 0)
        else 0) ≤
      ((N₃ : ℝ) ^ 2 / ((Fintype.card Ω₂ : ℝ) ^ 2 * (Fintype.card Ω₃ : ℝ) ^ 2)) * B := by
    intro j₁ j₂
    by_cases hne : j₁ ≠ j₂
    · rw [finAvg_prod, ← finAvg_equiv (splitTwoEquiv Ω₂ hne).symm, finAvg_prod]
      have hpt : ∀ ab : Ω₂ × Ω₂,
          finAvg (fun c₂' : Fin (N₂ - 2) → Ω₂ =>
            finAvg (fun c3pair : (Fin N₃ → Ω₃) × (Fin N₃ → Ω₃) =>
              if j₁ ≠ j₂ ∧ (splitTwoEquiv Ω₂ hne).symm (ab, c₂') j₁ = u₂ ∧
                  (splitTwoEquiv Ω₂ hne).symm (ab, c₂') j₂ = u₂' then
                (∑ k₁ : Fin N₃, if c3pair.1 k₁ = u₃ then
                  selProb rel ((splitTwoEquiv Ω₂ hne).symm (ab, c₂')) c3pair.1 j₁ k₁ else 0) *
                (∑ k₂ : Fin N₃, if c3pair.2 k₂ = u₃' then
                  selProb rel ((splitTwoEquiv Ω₂ hne).symm (ab, c₂')) c3pair.2 j₂ k₂ else 0)
              else 0)) ≤
          if ab = (u₂, u₂') then ((N₃ : ℝ) ^ 2 / (Fintype.card Ω₃ : ℝ) ^ 2) * B else 0 := by
        intro ⟨a, b⟩
        by_cases hab : (a, b) = (u₂, u₂')
        · cases Prod.mk.inj hab with
          | intro ha hb =>
            subst ha; subst hb
            simp only [↓reduceIte]
            have hinner : ∀ c₂' : Fin (N₂ - 2) → Ω₂,
                finAvg (fun c3pair : (Fin N₃ → Ω₃) × (Fin N₃ → Ω₃) =>
                  if j₁ ≠ j₂ ∧ (splitTwoEquiv Ω₂ hne).symm ((a, b), c₂') j₁ = a ∧
                      (splitTwoEquiv Ω₂ hne).symm ((a, b), c₂') j₂ = b then
                    (∑ k₁ : Fin N₃, if c3pair.1 k₁ = u₃ then
                      selProb rel ((splitTwoEquiv Ω₂ hne).symm ((a, b), c₂')) c3pair.1 j₁ k₁ else 0) *
                    (∑ k₂ : Fin N₃, if c3pair.2 k₂ = u₃' then
                      selProb rel ((splitTwoEquiv Ω₂ hne).symm ((a, b), c₂')) c3pair.2 j₂ k₂ else 0)
                  else 0) ≤
                ((N₃ : ℝ) ^ 2 / (Fintype.card Ω₃ : ℝ) ^ 2) *
                  (finAvg (fun c₃' : Fin (N₃ - 1) → Ω₃ =>
                    (1 : ℝ) / (1 + (restHits rel c₂' c₃' : ℝ)))) ^ 2 := by
              intro c₂'
              have hj1' := splitTwoEquiv_symm_fst hne a b c₂'
              have hj2' := splitTwoEquiv_symm_snd hne a b c₂'
              have hcomp := splitTwoEquiv_symm_comp hne a b c₂'
              have hcond : j₁ ≠ j₂ ∧ (splitTwoEquiv Ω₂ hne).symm ((a, b), c₂') j₁ = a ∧
                  (splitTwoEquiv Ω₂ hne).symm ((a, b), c₂') j₂ = b := ⟨hne, hj1', hj2'⟩
              simp_rw [if_pos hcond]
              rw [finAvg_mul_indep
                (fun c₃ => ∑ k₁ : Fin N₃, if c₃ k₁ = u₃ then
                  selProb rel ((splitTwoEquiv Ω₂ hne).symm ((a, b), c₂')) c₃ j₁ k₁ else 0)
                (fun c₃ => ∑ k₂ : Fin N₃, if c₃ k₂ = u₃' then
                  selProb rel ((splitTwoEquiv Ω₂ hne).symm ((a, b), c₂')) c₃ j₂ k₂ else 0)]
              have hi1 := inner_selProb_le (N₃ := N₃) rel ((splitTwoEquiv Ω₂ hne).symm ((a, b), c₂')) j₁ u₃
                (by simpa [hj1'] using hm1) (splitTwoEmb hne) (fun i => (splitTwoIdx hne i).2.1)
              have hi2 := inner_selProb_le (N₃ := N₃) rel ((splitTwoEquiv Ω₂ hne).symm ((a, b), c₂')) j₂ u₃'
                (by simpa [hj2'] using hm2) (splitTwoEmb hne) (fun i => (splitTwoIdx hne i).2.2)
              rw [hcomp] at hi1 hi2
              have hnn2 : 0 ≤ finAvg (fun c₃ : Fin N₃ → Ω₃ =>
                  ∑ k₂ : Fin N₃, if c₃ k₂ = u₃' then
                    selProb rel ((splitTwoEquiv Ω₂ hne).symm ((a, b), c₂')) c₃ j₂ k₂ else 0) :=
                finAvg_nonneg fun _ => Finset.sum_nonneg fun _ _ => by
                  split_ifs; exact selProb_nonneg ..; exact le_rfl
              have hnn_rhs : 0 ≤ ((N₃ : ℝ) / (Fintype.card Ω₃ : ℝ)) *
                  finAvg (fun c₃' : Fin (N₃ - 1) → Ω₃ => (1 : ℝ) / (1 + (restHits rel c₂' c₃' : ℝ))) :=
                mul_nonneg (by positivity) (finAvg_nonneg fun _ => by positivity)
              have hmul := mul_le_mul hi1 hi2 hnn2 hnn_rhs
              calc _ ≤ _ := hmul
                _ = ((N₃ : ℝ) ^ 2 / (Fintype.card Ω₃ : ℝ) ^ 2) *
                      (finAvg (fun c₃' : Fin (N₃ - 1) → Ω₃ =>
                        (1 : ℝ) / (1 + (restHits rel c₂' c₃' : ℝ)))) ^ 2 := by ring
            have hjen : ∀ c₂' : Fin (N₂ - 2) → Ω₂,
                (finAvg (fun c₃' : Fin (N₃ - 1) → Ω₃ =>
                  (1 : ℝ) / (1 + (restHits rel c₂' c₃' : ℝ)))) ^ 2 ≤
                finAvg (fun c₃' : Fin (N₃ - 1) → Ω₃ =>
                  (1 : ℝ) / ((1 + (restHits rel c₂' c₃' : ℝ)) ^ 2)) := by
              intro c₂'
              have hcs := sq_finAvg_le_finAvg_sq (fun c₃' : Fin (N₃ - 1) → Ω₃ =>
                (1 : ℝ) / (1 + (restHits rel c₂' c₃' : ℝ)))
              have hsq : (fun c₃' : Fin (N₃ - 1) → Ω₃ =>
                  ((1 : ℝ) / (1 + (restHits rel c₂' c₃' : ℝ))) ^ 2) =
                  fun c₃' => (1 : ℝ) / ((1 + (restHits rel c₂' c₃' : ℝ)) ^ 2) := by
                funext _; rw [one_div_pow]
              rwa [hsq] at hcs
            have hB_eq : finAvg (fun c₂' : Fin (N₂ - 2) → Ω₂ =>
                finAvg (fun c₃' : Fin (N₃ - 1) → Ω₃ =>
                  (1 : ℝ) / ((1 + (restHits rel c₂' c₃' : ℝ)) ^ 2))) = B :=
              (finAvg_prod (fun c : (Fin (N₂ - 2) → Ω₂) × (Fin (N₃ - 1) → Ω₃) =>
                (1 : ℝ) / ((1 + (restHits rel c.1 c.2 : ℝ)) ^ 2))).symm
            calc _ ≤ finAvg (fun c₂' : Fin (N₂ - 2) → Ω₂ =>
                    ((N₃ : ℝ) ^ 2 / (Fintype.card Ω₃ : ℝ) ^ 2) *
                      (finAvg (fun c₃' : Fin (N₃ - 1) → Ω₃ =>
                        (1 : ℝ) / (1 + (restHits rel c₂' c₃' : ℝ)))) ^ 2) := finAvg_mono hinner
              _ = ((N₃ : ℝ) ^ 2 / (Fintype.card Ω₃ : ℝ) ^ 2) *
                    finAvg (fun c₂' : Fin (N₂ - 2) → Ω₂ =>
                      (finAvg (fun c₃' : Fin (N₃ - 1) → Ω₃ =>
                        (1 : ℝ) / (1 + (restHits rel c₂' c₃' : ℝ)))) ^ 2) := finAvg_mul_const _ _
              _ ≤ ((N₃ : ℝ) ^ 2 / (Fintype.card Ω₃ : ℝ) ^ 2) * B := by
                  rw [← hB_eq]
                  exact mul_le_mul_of_nonneg_left (finAvg_mono hjen) (by positivity)
        · simp only [hab, ↓reduceIte]
          have h0 : ∀ c₂' : Fin (N₂ - 2) → Ω₂,
              finAvg (fun c3pair : (Fin N₃ → Ω₃) × (Fin N₃ → Ω₃) =>
                if j₁ ≠ j₂ ∧ (splitTwoEquiv Ω₂ hne).symm ((a, b), c₂') j₁ = u₂ ∧
                    (splitTwoEquiv Ω₂ hne).symm ((a, b), c₂') j₂ = u₂' then
                  (∑ k₁ : Fin N₃, if c3pair.1 k₁ = u₃ then
                    selProb rel ((splitTwoEquiv Ω₂ hne).symm ((a, b), c₂')) c3pair.1 j₁ k₁ else 0) *
                  (∑ k₂ : Fin N₃, if c3pair.2 k₂ = u₃' then
                    selProb rel ((splitTwoEquiv Ω₂ hne).symm ((a, b), c₂')) c3pair.2 j₂ k₂ else 0)
                else 0) = 0 := by
            intro c₂'
            have : ∀ p : (Fin N₃ → Ω₃) × (Fin N₃ → Ω₃),
                (if j₁ ≠ j₂ ∧ (splitTwoEquiv Ω₂ hne).symm ((a, b), c₂') j₁ = u₂ ∧
                    (splitTwoEquiv Ω₂ hne).symm ((a, b), c₂') j₂ = u₂' then
                  (∑ k₁ : Fin N₃, if p.1 k₁ = u₃ then
                    selProb rel ((splitTwoEquiv Ω₂ hne).symm ((a, b), c₂')) p.1 j₁ k₁ else 0) *
                  (∑ k₂ : Fin N₃, if p.2 k₂ = u₃' then
                    selProb rel ((splitTwoEquiv Ω₂ hne).symm ((a, b), c₂')) p.2 j₂ k₂ else 0)
                else 0) = 0 := fun _ => by
              rw [splitTwoEquiv_symm_fst, splitTwoEquiv_symm_snd]
              have hnot : ¬ (a = u₂ ∧ b = u₂') := fun ⟨h1, h2⟩ => hab (Prod.ext h1 h2)
              simp [hnot]
            simp_rw [this]; rw [Fintype.expect_const]
          simp_rw [h0]; rw [Fintype.expect_const]
      calc _ ≤ finAvg (fun ab : Ω₂ × Ω₂ =>
              if ab = (u₂, u₂') then ((N₃ : ℝ) ^ 2 / (Fintype.card Ω₃ : ℝ) ^ 2) * B else 0) :=
            finAvg_mono hpt
        _ = ((N₃ : ℝ) ^ 2 / ((Fintype.card Ω₂ : ℝ) ^ 2 * (Fintype.card Ω₃ : ℝ) ^ 2)) * B := by
            simp only [Fintype.expect_eq_sum_div_card]
            rw [Finset.sum_ite_eq' Finset.univ (u₂, u₂')]
            simp [Fintype.card_prod]; ring
    · simp only [hne, false_and, ↓reduceIte, Fintype.expect_const]
      have hB_nn : 0 ≤ B := finAvg_nonneg fun _ => by positivity
      positivity
  calc ∑ j₁ : Fin N₂, ∑ j₂ : Fin N₂, _
    _ ≤ ∑ _j₁ : Fin N₂, ∑ _j₂ : Fin N₂,
          ((N₃ : ℝ) ^ 2 / ((Fintype.card Ω₂ : ℝ) ^ 2 * (Fintype.card Ω₃ : ℝ) ^ 2)) * B :=
        Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ _ => hterm j₁ j₂
    _ = ((N₂ : ℝ) ^ 2 * (N₃ : ℝ) ^ 2 / ((Fintype.card Ω₂ : ℝ) ^ 2 * (Fintype.card Ω₃ : ℝ) ^ 2)) * B := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Pointwise collision tie-breaking domination** (Events 3b & 4b — the heart of the disproof!):
    for any `u₂` matching both `u₃` and `u₃'`,
    `Pr(k₂* = k̂₂*, U₂(k₂*) = u₂, U₃ = u₃, Û₃ = u₃') ≤ (N₂ N₃² / (|Ω₂| |Ω₃|²)) * B_inv2`. -/
@[capacity_api]
theorem tieBreak_collide_le {N₂ N₃ : ℕ} (hN₂ : 2 ≤ N₂)
    (u₂ : Ω₂) (u₃ u₃' : Ω₃) (hm1 : rel u₂ u₃) (hm2 : rel u₂ u₃') :
    finAvg (fun c : (Fin N₂ → Ω₂) × (Fin N₃ → Ω₃) × (Fin N₃ → Ω₃) =>
        ∑ j : Fin N₂,
          if c.1 j = u₂ then
            (∑ k₁ : Fin N₃, if c.2.1 k₁ = u₃ then selProb rel c.1 c.2.1 j k₁ else 0) *
            (∑ k₂ : Fin N₃, if c.2.2 k₂ = u₃' then selProb rel c.1 c.2.2 j k₂ else 0)
          else 0) ≤
      ((N₂ : ℝ) * (N₃ : ℝ) ^ 2 / ((Fintype.card Ω₂ : ℝ) * (Fintype.card Ω₃ : ℝ) ^ 2)) *
        finAvg (fun c : (Fin (N₂ - 2) → Ω₂) × (Fin (N₃ - 1) → Ω₃) =>
          (1 : ℝ) / ((1 + (restHits rel c.1 c.2 : ℝ)) ^ 2)) := by
  set B := finAvg (fun c : (Fin (N₂ - 2) → Ω₂) × (Fin (N₃ - 1) → Ω₃) =>
    (1 : ℝ) / ((1 + (restHits rel c.1 c.2 : ℝ)) ^ 2))
  have hsum : finAvg (fun c : (Fin N₂ → Ω₂) × (Fin N₃ → Ω₃) × (Fin N₃ → Ω₃) =>
        ∑ j : Fin N₂,
          if c.1 j = u₂ then
            (∑ k₁ : Fin N₃, if c.2.1 k₁ = u₃ then selProb rel c.1 c.2.1 j k₁ else 0) *
            (∑ k₂ : Fin N₃, if c.2.2 k₂ = u₃' then selProb rel c.1 c.2.2 j k₂ else 0)
          else 0) =
      ∑ j : Fin N₂,
        finAvg (fun c : (Fin N₂ → Ω₂) × (Fin N₃ → Ω₃) × (Fin N₃ → Ω₃) =>
          if c.1 j = u₂ then
            (∑ k₁ : Fin N₃, if c.2.1 k₁ = u₃ then selProb rel c.1 c.2.1 j k₁ else 0) *
            (∑ k₂ : Fin N₃, if c.2.2 k₂ = u₃' then selProb rel c.1 c.2.2 j k₂ else 0)
          else 0) := by
    simp only [Fintype.expect_eq_sum_div_card]; rw [Finset.sum_comm, Finset.sum_div]
  rw [hsum]
  have hterm : ∀ j₀ : Fin N₂,
      finAvg (fun c : (Fin N₂ → Ω₂) × (Fin N₃ → Ω₃) × (Fin N₃ → Ω₃) =>
        if c.1 j₀ = u₂ then
          (∑ k₁ : Fin N₃, if c.2.1 k₁ = u₃ then selProb rel c.1 c.2.1 j₀ k₁ else 0) *
          (∑ k₂ : Fin N₃, if c.2.2 k₂ = u₃' then selProb rel c.1 c.2.2 j₀ k₂ else 0)
        else 0) ≤
      ((N₃ : ℝ) ^ 2 / ((Fintype.card Ω₂ : ℝ) * (Fintype.card Ω₃ : ℝ) ^ 2)) * B := by
    intro j₀
    have hex : ∃ j₁ : Fin N₂, j₁ ≠ j₀ := by
      by_cases h0 : j₀ = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by subst h0; intro h; cases h⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
    obtain ⟨j₁, hj₁⟩ := hex
    have hne : j₀ ≠ j₁ := hj₁.symm
    rw [finAvg_prod, ← finAvg_equiv (splitTwoEquiv Ω₂ hne).symm, finAvg_prod]
    have hpt : ∀ ab : Ω₂ × Ω₂,
        finAvg (fun c₂' : Fin (N₂ - 2) → Ω₂ =>
          finAvg (fun c3pair : (Fin N₃ → Ω₃) × (Fin N₃ → Ω₃) =>
            if (splitTwoEquiv Ω₂ hne).symm (ab, c₂') j₀ = u₂ then
              (∑ k₁ : Fin N₃, if c3pair.1 k₁ = u₃ then
                selProb rel ((splitTwoEquiv Ω₂ hne).symm (ab, c₂')) c3pair.1 j₀ k₁ else 0) *
              (∑ k₂ : Fin N₃, if c3pair.2 k₂ = u₃' then
                selProb rel ((splitTwoEquiv Ω₂ hne).symm (ab, c₂')) c3pair.2 j₀ k₂ else 0)
            else 0)) ≤
        if ab.1 = u₂ then ((N₃ : ℝ) ^ 2 / (Fintype.card Ω₃ : ℝ) ^ 2) * B else 0 := by
      intro ⟨a, b⟩
      by_cases ha : a = u₂
      · subst ha
        simp only [↓reduceIte]
        have hinner : ∀ c₂' : Fin (N₂ - 2) → Ω₂,
            finAvg (fun c3pair : (Fin N₃ → Ω₃) × (Fin N₃ → Ω₃) =>
              if (splitTwoEquiv Ω₂ hne).symm ((a, b), c₂') j₀ = a then
                (∑ k₁ : Fin N₃, if c3pair.1 k₁ = u₃ then
                  selProb rel ((splitTwoEquiv Ω₂ hne).symm ((a, b), c₂')) c3pair.1 j₀ k₁ else 0) *
                (∑ k₂ : Fin N₃, if c3pair.2 k₂ = u₃' then
                  selProb rel ((splitTwoEquiv Ω₂ hne).symm ((a, b), c₂')) c3pair.2 j₀ k₂ else 0)
              else 0) ≤
            ((N₃ : ℝ) ^ 2 / (Fintype.card Ω₃ : ℝ) ^ 2) *
              (finAvg (fun c₃' : Fin (N₃ - 1) → Ω₃ =>
                (1 : ℝ) / (1 + (restHits rel c₂' c₃' : ℝ)))) ^ 2 := by
          intro c₂'
          have hj0' := splitTwoEquiv_symm_fst hne a b c₂'
          have hcomp := splitTwoEquiv_symm_comp hne a b c₂'
          simp only [hj0', ↓reduceIte]
          rw [finAvg_mul_indep
            (fun c₃ => ∑ k₁ : Fin N₃, if c₃ k₁ = u₃ then
              selProb rel ((splitTwoEquiv Ω₂ hne).symm ((a, b), c₂')) c₃ j₀ k₁ else 0)
            (fun c₃ => ∑ k₂ : Fin N₃, if c₃ k₂ = u₃' then
              selProb rel ((splitTwoEquiv Ω₂ hne).symm ((a, b), c₂')) c₃ j₀ k₂ else 0)]
          have hi1 := inner_selProb_le (N₃ := N₃) rel ((splitTwoEquiv Ω₂ hne).symm ((a, b), c₂')) j₀ u₃
            (by simpa [hj0'] using hm1) (splitTwoEmb hne) (fun i => (splitTwoIdx hne i).2.1)
          have hi2 := inner_selProb_le (N₃ := N₃) rel ((splitTwoEquiv Ω₂ hne).symm ((a, b), c₂')) j₀ u₃'
            (by simpa [hj0'] using hm2) (splitTwoEmb hne) (fun i => (splitTwoIdx hne i).2.1)
          rw [hcomp] at hi1 hi2
          have hnn2 : 0 ≤ finAvg (fun c₃ : Fin N₃ → Ω₃ =>
              ∑ k₂ : Fin N₃, if c₃ k₂ = u₃' then
                selProb rel ((splitTwoEquiv Ω₂ hne).symm ((a, b), c₂')) c₃ j₀ k₂ else 0) :=
            finAvg_nonneg fun _ => Finset.sum_nonneg fun _ _ => by
              split_ifs; exact selProb_nonneg ..; exact le_rfl
          have hnn_rhs : 0 ≤ ((N₃ : ℝ) / (Fintype.card Ω₃ : ℝ)) *
              finAvg (fun c₃' : Fin (N₃ - 1) → Ω₃ => (1 : ℝ) / (1 + (restHits rel c₂' c₃' : ℝ))) :=
            mul_nonneg (by positivity) (finAvg_nonneg fun _ => by positivity)
          have hmul := mul_le_mul hi1 hi2 hnn2 hnn_rhs
          calc _ ≤ _ := hmul
            _ = ((N₃ : ℝ) ^ 2 / (Fintype.card Ω₃ : ℝ) ^ 2) *
                  (finAvg (fun c₃' : Fin (N₃ - 1) → Ω₃ =>
                    (1 : ℝ) / (1 + (restHits rel c₂' c₃' : ℝ)))) ^ 2 := by ring
        have hjen : ∀ c₂' : Fin (N₂ - 2) → Ω₂,
            (finAvg (fun c₃' : Fin (N₃ - 1) → Ω₃ =>
              (1 : ℝ) / (1 + (restHits rel c₂' c₃' : ℝ)))) ^ 2 ≤
            finAvg (fun c₃' : Fin (N₃ - 1) → Ω₃ =>
              (1 : ℝ) / ((1 + (restHits rel c₂' c₃' : ℝ)) ^ 2)) := by
          intro c₂'
          have hcs := sq_finAvg_le_finAvg_sq (fun c₃' : Fin (N₃ - 1) → Ω₃ =>
            (1 : ℝ) / (1 + (restHits rel c₂' c₃' : ℝ)))
          have hsq : (fun c₃' : Fin (N₃ - 1) → Ω₃ =>
              ((1 : ℝ) / (1 + (restHits rel c₂' c₃' : ℝ))) ^ 2) =
              fun c₃' => (1 : ℝ) / ((1 + (restHits rel c₂' c₃' : ℝ)) ^ 2) := by
            funext _; rw [one_div_pow]
          rwa [hsq] at hcs
        have hB_eq : finAvg (fun c₂' : Fin (N₂ - 2) → Ω₂ =>
            finAvg (fun c₃' : Fin (N₃ - 1) → Ω₃ =>
              (1 : ℝ) / ((1 + (restHits rel c₂' c₃' : ℝ)) ^ 2))) = B :=
          (finAvg_prod (fun c : (Fin (N₂ - 2) → Ω₂) × (Fin (N₃ - 1) → Ω₃) =>
            (1 : ℝ) / ((1 + (restHits rel c.1 c.2 : ℝ)) ^ 2))).symm
        calc _ ≤ finAvg (fun c₂' : Fin (N₂ - 2) → Ω₂ =>
                ((N₃ : ℝ) ^ 2 / (Fintype.card Ω₃ : ℝ) ^ 2) *
                  (finAvg (fun c₃' : Fin (N₃ - 1) → Ω₃ =>
                    (1 : ℝ) / (1 + (restHits rel c₂' c₃' : ℝ)))) ^ 2) := finAvg_mono hinner
          _ = ((N₃ : ℝ) ^ 2 / (Fintype.card Ω₃ : ℝ) ^ 2) *
                finAvg (fun c₂' : Fin (N₂ - 2) → Ω₂ =>
                  (finAvg (fun c₃' : Fin (N₃ - 1) → Ω₃ =>
                    (1 : ℝ) / (1 + (restHits rel c₂' c₃' : ℝ)))) ^ 2) := finAvg_mul_const _ _
          _ ≤ ((N₃ : ℝ) ^ 2 / (Fintype.card Ω₃ : ℝ) ^ 2) * B := by
              rw [← hB_eq]
              exact mul_le_mul_of_nonneg_left (finAvg_mono hjen) (by positivity)
      · simp only [ha, ↓reduceIte]
        have h0 : ∀ c₂' : Fin (N₂ - 2) → Ω₂,
            finAvg (fun c3pair : (Fin N₃ → Ω₃) × (Fin N₃ → Ω₃) =>
              if (splitTwoEquiv Ω₂ hne).symm ((a, b), c₂') j₀ = u₂ then
                (∑ k₁ : Fin N₃, if c3pair.1 k₁ = u₃ then
                  selProb rel ((splitTwoEquiv Ω₂ hne).symm ((a, b), c₂')) c3pair.1 j₀ k₁ else 0) *
                (∑ k₂ : Fin N₃, if c3pair.2 k₂ = u₃' then
                  selProb rel ((splitTwoEquiv Ω₂ hne).symm ((a, b), c₂')) c3pair.2 j₀ k₂ else 0)
              else 0) = 0 := by
          intro c₂'
          have : ∀ p : (Fin N₃ → Ω₃) × (Fin N₃ → Ω₃),
              (if (splitTwoEquiv Ω₂ hne).symm ((a, b), c₂') j₀ = u₂ then
                (∑ k₁ : Fin N₃, if p.1 k₁ = u₃ then
                  selProb rel ((splitTwoEquiv Ω₂ hne).symm ((a, b), c₂')) p.1 j₀ k₁ else 0) *
                (∑ k₂ : Fin N₃, if p.2 k₂ = u₃' then
                  selProb rel ((splitTwoEquiv Ω₂ hne).symm ((a, b), c₂')) p.2 j₀ k₂ else 0)
              else 0) = 0 := fun _ => by rw [splitTwoEquiv_symm_fst]; simp [ha]
          simp_rw [this]; rw [Fintype.expect_const]
        simp_rw [h0]; rw [Fintype.expect_const]
    calc _ ≤ finAvg (fun ab : Ω₂ × Ω₂ =>
            if ab.1 = u₂ then ((N₃ : ℝ) ^ 2 / (Fintype.card Ω₃ : ℝ) ^ 2) * B else 0) :=
          finAvg_mono hpt
      _ = ((N₃ : ℝ) ^ 2 / ((Fintype.card Ω₂ : ℝ) * (Fintype.card Ω₃ : ℝ) ^ 2)) * B := by
          rw [finAvg_prod]
          have hconst : ∀ a : Ω₂, finAvg (fun _ : Ω₂ =>
              if a = u₂ then ((N₃ : ℝ) ^ 2 / (Fintype.card Ω₃ : ℝ) ^ 2) * B else 0) =
              if a = u₂ then ((N₃ : ℝ) ^ 2 / (Fintype.card Ω₃ : ℝ) ^ 2) * B else 0 :=
            fun _ => Fintype.expect_const _
          simp_rw [hconst]
          simp only [Fintype.expect_eq_sum_div_card]; rw [Finset.sum_ite_eq' Finset.univ u₂]; simp; ring
  calc ∑ j : Fin N₂, _
    _ ≤ ∑ _j : Fin N₂, ((N₃ : ℝ) ^ 2 / ((Fintype.card Ω₂ : ℝ) * (Fintype.card Ω₃ : ℝ) ^ 2)) * B :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = ((N₂ : ℝ) * (N₃ : ℝ) ^ 2 / ((Fintype.card Ω₂ : ℝ) * (Fintype.card Ω₃ : ℝ) ^ 2)) * B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Biregular

/-! ### 5. Weighted Bernoulli Chebyshev Bound under `erasurePattern` -/

/-- **Weighted Bernoulli Chebyshev Bound under `erasurePattern`**:
    for any `n > 0`, `w : Fin n → ℝ` with `0 ≤ w i ≤ M`, and `δ > 0`,
    `Pr_E(∑_{i ∈ E} w_i < (15/16) ∑_i w_i - n δ) ≤ M^2 / (n δ^2)`. -/
@[capacity_api]
theorem erasure_chebyshev_tail {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) {M δ : ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hwM : ∀ i, w i ≤ M) (hδ : 0 < δ) :
    ∑ E : Finset (Fin n), erasurePattern n E *
        (if ∑ i ∈ E, w i < (15 / 16 : ℝ) * (∑ i : Fin n, w i) - (n : ℝ) * δ then (1 : ℝ) else 0) ≤
      M ^ 2 / ((n : ℝ) * δ ^ 2) := by
  let total (E : Finset (Fin n)) := ∑ i ∈ E, w i
  let center := (15 / 16 : ℝ) * ∑ i, w i
  let fluct (i : Fin n) (keep : Bool) := ((if keep then 1 else 0) - (15 / 16 : ℝ)) * w i
  have hcenter (i : Fin n) : FiniteProductProbability.mean retention (fluct i) = 0 := by
    norm_num [FiniteProductProbability.mean, fluct, retention]; ring
  have hvar : (∑ E, erasurePattern n E * (total E - center) ^ 2) =
      (15 / 256 : ℝ) * ∑ i, (w i) ^ 2 := by
    rw [erasurePattern, FiniteDistribution.sum_map_mul]
    have hdiff (keep : Fin n → Bool) :
        total (Finset.univ.filter (fun i => keep i = true)) - center = ∑ i, fluct i (keep i) := by
      simp only [total, center, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by cases keep i <;> simp [fluct]; ring
    simp_rw [hdiff]
    change (∑ word, FiniteProductProbability.mass retention word * _) = _
    rw [FiniteProductProbability.sum_mass_mul_centered_sum_sq retention fluct retention.sum_probability_eq_one hcenter,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      norm_num [FiniteProductProbability.mean, fluct, retention]; ring
  have hsum : (∑ i, (w i) ^ 2) ≤ (n : ℝ) * M ^ 2 := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => pow_le_pow_left₀ (hw0 i) (hwM i) 2
  have hnd : 0 < (n : ℝ) * δ := by positivity
  calc
    _ ≤ ∑ E, if total E ≤ center - (n : ℝ) * δ then erasurePattern n E else 0 := by
      refine Finset.sum_le_sum fun E _ => ?_
      change erasurePattern n E * (if total E < center - (n : ℝ) * δ then 1 else 0) ≤ _
      split_ifs <;> simp_all
      linarith
    _ ≤ _ := FiniteProductProbability.lowerTail_mass_le_secondMoment_div_sq
      (erasurePattern n) total (erasurePattern n).nonnegative center _ hnd
    _ ≤ ((n : ℝ) * M ^ 2) / ((n : ℝ) * δ) ^ 2 := by
      rw [hvar]
      have hnonneg : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = _ := by field_simp

end

end InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport
