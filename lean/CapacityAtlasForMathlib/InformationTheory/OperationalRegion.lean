/-
Copyright 2026 The Capacity Atlas Authors
Licensed under the Apache License, Version 2.0 (the "License").
See https://www.apache.org/licenses/LICENSE-2.0
-/

import CapacityAtlasForMathlib.InformationTheory.RateRegion
import Mathlib.Topology.MetricSpace.Pseudo.Pi

namespace CapacityAtlas.Operational

/-- Rate of a positive finite message set, in bits per physical channel use.
The zero-blocklength value is immaterial: achievability only uses positive lengths. -/
noncomputable def messageRate (messages blocklength : ℕ) : ℝ :=
  Real.logb 2 messages / blocklength

/-- Rate-closed, nonnegative vanishing-average-error achievability.
Unlike `FiniteChannel.AchievableRate`, this includes an epsilon rate tolerance.
Their rates need not agree at the boundary. The named obligations in
`CapacityAtlas.Obligations.Interfaces` state the intended closure and supremum bridges.
These bridges are proof tasks, not hypotheses used to define capacity. -/
def Achievable (Code : ℕ → Type*)
    (admissible : ∀ n, Code n → Prop) (error rate : ∀ n, Code n → ℝ)
    (target : ℝ) : Prop :=
  0 ≤ target ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧
    ∀ n, N ≤ n → ∃ code : Code n,
      admissible n code ∧ error n code ≤ ε ∧ target - ε ≤ rate n code

/-- Scalar operational capacity for a specified family of physical codes. -/
noncomputable def capacity (Code : ℕ → Type*)
    (admissible : ∀ n, Code n → Prop) (error rate : ∀ n, Code n → ℝ) : ℝ :=
  sSup {target | Achievable Code admissible error rate target}

/-- Closed two-message achievable region, with one shared error and rate tolerance. -/
def achievableRegion (Code : ℕ → Type*)
    (admissible : ∀ n, Code n → Prop) (error : ∀ n, Code n → ℝ)
    (rates : ∀ n, Code n → RatePair) : Set RatePair :=
  {target | 0 ≤ target.1 ∧ 0 ≤ target.2 ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ n, N ≤ n →
      ∃ code : Code n, admissible n code ∧ error n code ≤ ε ∧
        target.1 - ε ≤ (rates n code).1 ∧ target.2 - ε ≤ (rates n code).2}

/-- The two-message region includes its boundary through the shared tolerance. -/
theorem isClosed_achievableRegion (Code : ℕ → Type*)
    (admissible : ∀ n, Code n → Prop) (error : ∀ n, Code n → ℝ)
    (rates : ∀ n, Code n → RatePair) :
    IsClosed (achievableRegion Code admissible error rates) := by
  apply isClosed_of_closure_subset
  intro target htarget
  have h₀ := closure_minimal (fun _ (h : _ ∈ achievableRegion Code admissible error rates) => h.1)
    (isClosed_le continuous_const continuous_fst) htarget
  have h₁ := closure_minimal (fun _ (h : _ ∈ achievableRegion Code admissible error rates) => h.2.1)
    (isClosed_le continuous_const continuous_snd) htarget
  refine ⟨h₀, h₁, fun ε hε => ?_⟩
  obtain ⟨nearby, hnearby, hdist⟩ := Metric.mem_closure_iff.mp htarget (ε / 2) (half_pos hε)
  obtain ⟨N, hN, hcodes⟩ := hnearby.2.2 (ε / 2) (half_pos hε)
  refine ⟨N, hN, fun n hn => ?_⟩
  obtain ⟨code, hadmissible, herror, hleft, hright⟩ := hcodes n hn
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
  exact ⟨code, hadmissible, herror.trans (by linarith),
    by linarith [(abs_lt.mp hdist.1).2], by linarith [(abs_lt.mp hdist.2).2]⟩

/-- Indexed achievability with one code and one tolerance for every rate coordinate. -/
def achievableVectorRegion {ι : Type*} (Code : ℕ → Type*)
    (admissible : ∀ n, Code n → Prop) (error : ∀ n, Code n → ℝ)
    (rates : ∀ n, Code n → ι → ℝ) : Set (ι → ℝ) :=
  {target | (∀ i, 0 ≤ target i) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ n, N ≤ n →
      ∃ code : Code n, admissible n code ∧ error n code ≤ ε ∧
        ∀ i, target i - ε ≤ rates n code i}

theorem achievableVectorRegion_downward {ι : Type*} {Code : ℕ → Type*}
    {admissible : ∀ n, Code n → Prop} {error : ∀ n, Code n → ℝ}
    {rates : ∀ n, Code n → ι → ℝ} {lower upper : ι → ℝ}
    (hupper : upper ∈ achievableVectorRegion Code admissible error rates)
    (hlower : ∀ i, 0 ≤ lower i) (hle : ∀ i, lower i ≤ upper i) :
    lower ∈ achievableVectorRegion Code admissible error rates := by
  refine ⟨hlower, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN, hcodes⟩ := hupper.2 ε hε
  refine ⟨N, hN, fun n hn ↦ ?_⟩
  obtain ⟨code, hadmissible, herror, hrates⟩ := hcodes n hn
  exact ⟨code, hadmissible, herror, fun i ↦ (sub_le_sub_right (hle i) ε).trans (hrates i)⟩

/-- Finite rate vectors already include their boundary through the shared rate tolerance. -/
theorem isClosed_achievableVectorRegion {ι : Type*} [Fintype ι] (Code : ℕ → Type*)
    (admissible : ∀ n, Code n → Prop) (error : ∀ n, Code n → ℝ)
    (rates : ∀ n, Code n → ι → ℝ) :
    IsClosed (achievableVectorRegion Code admissible error rates) := by
  apply isClosed_of_closure_subset
  intro target htarget
  have hnonneg : ∀ i, 0 ≤ target i := by
    intro i
    have hclosed : IsClosed {r : ι → ℝ | 0 ≤ r i} :=
      isClosed_le continuous_const (continuous_apply i)
    exact closure_minimal (fun _ hr ↦ hr.1 i) hclosed htarget
  refine ⟨hnonneg, fun ε hε ↦ ?_⟩
  obtain ⟨nearby, hnearby, hdist⟩ :=
    Metric.mem_closure_iff.mp htarget (ε / 2) (half_pos hε)
  obtain ⟨N, hN, hcodes⟩ := hnearby.2 (ε / 2) (half_pos hε)
  refine ⟨N, hN, fun n hn ↦ ?_⟩
  obtain ⟨code, hadmissible, herror, hrates⟩ := hcodes n hn
  refine ⟨code, hadmissible, herror.trans (by linarith), fun i ↦ ?_⟩
  have hcoordinate := (dist_le_pi_dist target nearby i).trans_lt hdist
  rw [Real.dist_eq] at hcoordinate
  have := (abs_lt.mp hcoordinate).2
  linarith [hrates i]

theorem closure_achievableVectorRegion {ι : Type*} [Fintype ι] (Code : ℕ → Type*)
    (admissible : ∀ n, Code n → Prop) (error : ∀ n, Code n → ℝ)
    (rates : ∀ n, Code n → ι → ℝ) :
    closure (achievableVectorRegion Code admissible error rates) =
      achievableVectorRegion Code admissible error rates :=
  (isClosed_achievableVectorRegion Code admissible error rates).closure_eq

end CapacityAtlas.Operational
