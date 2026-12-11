/-
Copyright 2026 the agentic-information-theory contributors
SPDX-License-Identifier: Apache-2.0

Adapted from gokhanmergen/agentic-information-theory at 9ccdd654b096ee8e245964f1b67731eaf3e7b42b.
Upstream file: lean/InfoTheory/PaperProofs/Dms3PublishedRegion.lean.
-/

import CapacityAtlas.Proofs.ThreeReceiverDegradedMessages.NEUpperBound
import CapacityAtlas.Proofs.ThreeReceiverDegradedMessages.Achievability

open CapacityAtlas InfoTheory.Problems.DegradedMessageSetsBcThreeReceivers
open InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport

namespace InfoTheory.PaperProofs.Dms3PublishedRegion

/-- Closed inner region of Nair–El Gamal, IEEE Trans. Inf. Theory 55(10), 2009,
Proposition 5, equation (18). The satellites are `V₂ = (U, U₂)` and `V₃ = (U, U₃)`,
so each determines the shared cloud center `U`. -/
@[capacity_problem "three-receiver-broadcast-degraded-message-sets", capacity_definition]
noncomputable def nairElGamalPublishedRegion {X Y₁ Y₂ Y₃ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃]
    (W : FiniteChannel X (Y₁ × Y₂ × Y₃)) : Set RatePair :=
  nairElGamalRegion true W

/-- The preprint region is contained in the published region. Its two bounds
on `2R₀ + R₁` and `R₁` add to the extra published bound on `2R₀ + 2R₁`. -/
@[capacity_api]
theorem frozen_subset_published {X Y₁ Y₂ Y₃ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃]
    (W : FiniteChannel X (Y₁ × Y₂ × Y₃)) :
    nairElGamalInnerBound W ⊆ nairElGamalPublishedRegion W := by
  refine closure_mono ?_
  rintro r ⟨h₀, h₁, k₁, k₂, k₃, p, ha, hb, hc, hd, he, hf, hg, hh, _, hi⟩
  refine ⟨h₀, h₁, k₁, k₂, k₃, p, ha, hb, hc, hd, he, hf, hg, hh, ?_⟩
  change 2 * r.1 + 2 * r.2 ≤ _
  linarith only [hg, hi]

/-- Every rate pair in the published region of `W_eb` satisfies
`(4/3) R₀ + R₁ ≤ 155325 / 100000`. -/
@[capacity_api]
theorem published_linear_ub :
    ∀ r ∈ nairElGamalPublishedRegion W_eb, (4 / 3 : ℝ) * r.1 + r.2 ≤ 155325 / 100000 :=
  nairElGamalRegion_linear_ub true

/-- The achievable witness `(0.2545, 1.2144)` lies outside the published region. -/
@[capacity_api]
theorem witness_not_mem_published : (R0_wit, R1_wit) ∉ nairElGamalPublishedRegion W_eb := by
  intro hmem
  have hub := published_linear_ub (R0_wit, R1_wit) hmem
  dsimp only at hub
  linarith [witness_objective_val]

/-- The Erasure–Blackwell capacity region differs from the published Proposition 5 region. -/
@[capacity_problem "three-receiver-broadcast-degraded-message-sets", capacity_statement, capacity_solved,
  capacity_formal_proof, capacity_claim "published-inner-bound-suboptimal" 1]
theorem capacity_ne_published : dms3CapacityRegion W_eb ≠ nairElGamalPublishedRegion W_eb := by
  intro heq
  exact witness_not_mem_published (heq ▸ witness_achievable)

end InfoTheory.PaperProofs.Dms3PublishedRegion
