/-
Copyright 2026 The Capacity Atlas Authors
Licensed under the Apache License, Version 2.0 (the "License").
See https://www.apache.org/licenses/LICENSE-2.0
-/

import CapacityAtlasForMathlib.InformationTheory.FiniteInformation.Identities

open scoped BigOperators

namespace CapacityAtlas.FiniteDistribution

variable {A B : Type*} [Fintype A] [Fintype B]

/-- A point mass of the first marginal, summed over the second coordinate. -/
@[capacity_shared_api]
theorem map_fst_apply [DecidableEq A] (p : FiniteDistribution (A × B)) (a : A) :
    p.map Prod.fst a = ∑ b, p (a, b) := by
  rw [map_apply_eq_sum_ite, Fintype.sum_prod_type, Finset.sum_comm]
  simp

/-- A point mass of the second marginal, summed over the first coordinate. -/
@[capacity_shared_api]
theorem map_snd_apply [DecidableEq B] (p : FiniteDistribution (A × B)) (b : B) :
    p.map Prod.snd b = ∑ a, p (a, b) := by
  rw [map_apply_eq_sum_ite, Fintype.sum_prod_type]
  simp

@[capacity_shared_api]
theorem apply_eq_zero_of_map_fst_eq_zero [DecidableEq A]
    (p : FiniteDistribution (A × B)) {a : A} (ha : p.map Prod.fst a = 0) (b : B) :
    p (a, b) = 0 := by
  apply le_antisymm _ (p.nonnegative _)
  rw [map_fst_apply] at ha
  calc
    p (a, b) ≤ ∑ b, p (a, b) :=
      Finset.single_le_sum (fun b _ ↦ p.nonnegative (a, b)) (Finset.mem_univ b)
    _ = 0 := ha

/-- Conditional rows use the second marginal on events of probability zero. -/
@[capacity_shared_api]
noncomputable def conditionalRows [DecidableEq A] [DecidableEq B]
    (p : FiniteDistribution (A × B)) (a : A) : FiniteDistribution B := by
  classical
  exact if ha : p.map Prod.fst a = 0 then p.map Prod.snd else
    { probability := fun b ↦ p (a, b) / p.map Prod.fst a
      nonnegative := fun b ↦ div_nonneg (p.nonnegative _) ((p.map Prod.fst).nonnegative a)
      sum_probability := by rw [← Finset.sum_div, ← map_fst_apply, div_self ha] }

/-- A conditional row on a positive-mass event is obtained by division by the marginal. -/
@[capacity_shared_api]
theorem conditionalRows_apply_of_pos [DecidableEq A] [DecidableEq B]
    (p : FiniteDistribution (A × B)) {a : A} (ha : 0 < p.map Prod.fst a) (b : B) :
    p.conditionalRows a b = p (a, b) / p.map Prod.fst a := by
  simp only [conditionalRows, ha.ne', ↓reduceDIte]
  rfl

@[capacity_shared_api]
theorem marginal_mul_conditionalRows [DecidableEq A] [DecidableEq B]
    (p : FiniteDistribution (A × B)) (a : A) (b : B) :
    p.map Prod.fst a * p.conditionalRows a b = p (a, b) := by
  classical
  by_cases ha : p.map Prod.fst a = 0
  · simp only [ha, zero_mul, p.apply_eq_zero_of_map_fst_eq_zero ha b]
  · simp only [conditionalRows, ha, ↓reduceDIte]
    change p.map Prod.fst a * (p (a, b) / p.map Prod.fst a) = p (a, b)
    exact mul_div_cancel₀ _ ha

@[capacity_shared_api]
theorem joint_conditionalRows [DecidableEq A] [DecidableEq B]
    (p : FiniteDistribution (A × B)) :
    (p.map Prod.fst).joint p.conditionalRows = p := by
  ext z
  exact p.marginal_mul_conditionalRows z.1 z.2

end CapacityAtlas.FiniteDistribution

namespace CapacityAtlas.FiniteInformation

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

/-- Conditional entropy in bits is the mean entropy of the conditional rows. -/
@[capacity_shared_api]
theorem conditionalEntropy_snd_fst [DecidableEq A] [DecidableEq B] (p : FiniteDistribution (A × B)) :
    conditionalEntropy p Prod.snd Prod.fst =
      ∑ a, p.map Prod.fst a * (p.conditionalRows a).entropyBits := by
  unfold conditionalEntropy
  change entropy p Prod.swap - entropy p Prod.fst = _
  rw [entropy_of_injective p _ Prod.swap_injective, entropy_eq_map]
  have h := (p.map Prod.fst).entropyBits_joint p.conditionalRows
  rw [p.joint_conditionalRows] at h
  linarith

/-- Conditional entropy in bits of a Boolean observable from its joint and conditioning masses. -/
@[capacity_shared_api]
theorem conditionalEntropy_bool_eq_sum {Ω C : Type*} [Fintype Ω] [Fintype C] [DecidableEq C]
    (p : FiniteDistribution Ω) (f : Ω → Bool) (g : Ω → C) :
    conditionalEntropy p f g = ∑ c, p.map g c *
      (Real.binEntropy ((p.map (fun z ↦ (g z, f z)) (c, true)) / p.map g c) / Real.log 2) := by
  let J := p.map (fun z ↦ (g z, f z))
  have hcond : conditionalEntropy J Prod.snd Prod.fst = conditionalEntropy p f g := by
    simp only [J, conditionalEntropy, entropy_map, Function.comp_def]
  have hm : J.map Prod.fst = p.map g := by
    rw [FiniteDistribution.map_map]
    rfl
  rw [← hcond, conditionalEntropy_snd_fst]
  apply Finset.sum_congr rfl
  intro c _
  rw [← hm]
  by_cases hz : J.map Prod.fst c = 0
  · simp [hz]
  rw [FiniteDistribution.entropyBits, FiniteDistribution.entropy_bool,
    FiniteDistribution.conditionalRows_apply_of_pos _
      (((J.map Prod.fst).nonnegative c).lt_of_ne (Ne.symm hz))]

/-- Conditional information is the average information of its conditional joint laws. -/
@[capacity_shared_api]
theorem conditional_joint (p : FiniteDistribution A)
    (rows : A → FiniteDistribution (B × C)) :
    conditional (p.joint rows) (fun z ↦ z.2.1) (fun z ↦ z.2.2) Prod.fst =
      ∑ a, p a * information (rows a) Prod.fst Prod.snd := by
  classical
  have hb : entropy (p.joint rows) (fun z ↦ (z.2.1, z.1)) =
      (p.joint (fun a ↦ (rows a).map Prod.fst)).entropyBits := by
    rw [entropy_pair_swap]
    simp only [entropy_eq_map, FiniteDistribution.map_joint_snd]
  have hc : entropy (p.joint rows) (fun z ↦ (z.2.2, z.1)) =
      (p.joint (fun a ↦ (rows a).map Prod.snd)).entropyBits := by
    rw [entropy_pair_swap]
    simp only [entropy_eq_map, FiniteDistribution.map_joint_snd]
  have hbc : entropy (p.joint rows) (fun z ↦ (z.2.1, z.2.2, z.1)) =
      (p.joint rows).entropyBits := by
    rw [entropy_eq_map]
    unfold FiniteDistribution.entropyBits
    rw [FiniteDistribution.entropy_map_of_injective _ _ (by
      intro z z' hab
      rcases z with ⟨a, b, c⟩
      rcases z' with ⟨a', b', c'⟩
      simpa only [Prod.mk.injEq, and_comm, and_left_comm, and_assoc] using hab)]
  have hrow (a : A) : entropy (rows a) (fun z ↦ (z.1, z.2)) = (rows a).entropyBits := by
    rw [entropy_eq_map]
    unfold FiniteDistribution.entropyBits
    rw [FiniteDistribution.entropy_map_of_injective _ _ (by exact fun _ _ h ↦ h)]
  unfold conditional
  rw [hb, hc, hbc]
  simp only [information, hrow]
  simp only [entropy_eq_map, FiniteDistribution.map_fst_joint,
    FiniteDistribution.entropyBits, FiniteDistribution.entropy_joint]
  simp only [div_eq_mul_inv, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
  ring

end CapacityAtlas.FiniteInformation
