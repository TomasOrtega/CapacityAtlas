/-
Copyright 2026 the agentic-information-theory contributors
SPDX-License-Identifier: Apache-2.0

Adapted from gokhanmergen/agentic-information-theory at 9ccdd654b096ee8e245964f1b67731eaf3e7b42b.
Upstream file: `lean/InfoTheory/Bridge/Mathlib.lean`.
-/

import CapacityAtlasForMathlib.InformationTheory.FiniteInformation.Disintegration
import CapacityAtlasForMathlib.InformationTheory.FiniteChannel.PMF
import CapacityAtlasForMathlib.InformationTheory.MeasureInformation
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace CapacityAtlas.FiniteDistribution

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Absolute continuity of finite laws expressed using their point masses. -/
@[capacity_shared_api]
theorem toPMF_toMeasure_ac_iff [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (p q : FiniteDistribution A) :
    p.toPMF.toMeasure ≪ q.toPMF.toMeasure ↔ ∀ a, q a = 0 → p a = 0 := by
  constructor
  · intro h a ha
    have hq : q.toPMF.toMeasure {a} = 0 := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), toPMF_apply, ha,
        ENNReal.ofReal_zero]
    have hp := h hq
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), toPMF_apply,
      ENNReal.ofReal_eq_zero] at hp
    exact le_antisymm hp (p.nonnegative a)
  · intro h s hs
    rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete, ENNReal.tsum_eq_zero] at hs ⊢
    intro a
    by_cases ha : a ∈ s
    · have hq : q a ≤ 0 := by
        simpa only [Set.indicator_of_mem ha, toPMF_apply, ENNReal.ofReal_eq_zero] using hs a
      simp [ha, h a (le_antisymm hq (q.nonnegative a))]
    · simp [ha]

/-- The real value of mathlib's KL divergence, in bits, for absolutely continuous finite laws. -/
@[capacity_shared_api]
theorem toReal_klDiv_div_log_two [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (p q : FiniteDistribution A) (h : ∀ a, q a = 0 → p a = 0) :
    (InformationTheory.klDiv p.toPMF.toMeasure q.toPMF.toMeasure).toReal / Real.log 2 =
      ∑ a, p a * Real.logb 2 (p a / q a) := by
  have hac := (p.toPMF_toMeasure_ac_iff q).2 h
  rw [InformationTheory.toReal_klDiv_of_measure_eq hac (by simp),
    integral_fintype Integrable.of_finite, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_eq_mul, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
    toPMF_apply_toReal]
  by_cases hp : p a = 0
  · simp [hp]
  have hq : q a ≠ 0 := fun ha => hp (h a ha)
  have hqmass : q.toPMF.toMeasure {a} ≠ 0 := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), toPMF_apply]
    exact (ENNReal.ofReal_pos.mpr ((q.nonnegative a).lt_of_ne hq.symm)).ne'
  have hrn : p.toPMF.toMeasure.rnDeriv q.toPMF.toMeasure a =
      p.toPMF.toMeasure {a} / q.toPMF.toMeasure {a} := by
    apply (ENNReal.eq_div_iff hqmass (measure_ne_top _ _)).mpr
    have hmass := Measure.setLIntegral_rnDeriv hac {a}
    rw [lintegral_singleton] at hmass
    simpa [mul_comm] using hmass
  rw [llr_def]
  dsimp only
  rw [hrn, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), ENNReal.toReal_div,
    toPMF_apply_toReal, toPMF_apply_toReal, Real.logb, mul_div_assoc]

/-- Gibbs' inequality in entropy and cross-entropy form. -/
@[capacity_shared_api]
theorem entropyBits_le_crossEntropy (p q : FiniteDistribution A)
    (h : ∀ a, q a = 0 → p a = 0) :
    p.entropyBits ≤ ∑ a, -p a * Real.logb 2 (q a) := by
  have hkl : 0 ≤ ∑ a, p a * Real.logb 2 (p a / q a) := by
    simp only [Real.logb, ← mul_div_assoc, ← Finset.sum_div]
    exact div_nonneg (sum_mul_log_div_nonnegative p q p.nonnegative q.nonnegative
      p.sum_probability q.sum_probability (fun a ↦ mt (h a))) (Real.log_pos one_lt_two).le
  have hterm (a : A) : p a * Real.logb 2 (p a / q a) =
      -p a * Real.logb 2 (q a) - -p a * Real.logb 2 (p a) := by
    by_cases ha : p a = 0
    · simp [ha]
    rw [Real.logb_div ha (fun hq => ha (h a hq))]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← entropyBits_eq_sum] at hkl
  exact sub_nonneg.mp hkl

/-- KL divergence decreases under a finite stochastic channel, including for singular inputs. -/
@[capacity_shared_api]
theorem klDiv_outputDistribution_le [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace B]
    (W : FiniteChannel A B) (p q : FiniteDistribution A) :
    InformationTheory.klDiv (W.outputDistribution p).toPMF.toMeasure
      (W.outputDistribution q).toPMF.toMeasure ≤
      InformationTheory.klDiv p.toPMF.toMeasure q.toPMF.toMeasure := by
  let κ : Kernel A B := ⟨fun a ↦ (W.toPMF a).toMeasure, Measurable.of_discrete⟩
  letI : IsMarkovKernel κ := ⟨fun a ↦ inferInstanceAs (IsProbabilityMeasure (W.toPMF a).toMeasure)⟩
  have comp (r : FiniteDistribution A) :
      (W.outputDistribution r).toPMF.toMeasure = κ ∘ₘ r.toPMF.toMeasure := by
    ext s hs
    rw [W.toPMF_outputDistribution, PMF.toMeasure_bind_apply _ _ _ hs, tsum_fintype,
      Measure.bind_apply hs κ.aemeasurable, lintegral_fintype]
    simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]
    rfl
  rw [comp p, comp q]
  exact MeasureInformation.klDiv_comp_le _ _ _

end CapacityAtlas.FiniteDistribution

namespace CapacityAtlas.FiniteInformation

variable {A B : Type*} [Fintype A] [Fintype B]

/-- A finite joint law is supported on the support of the independent law of its marginals. -/
@[capacity_shared_api]
theorem support_joint_le_independent [DecidableEq A] [DecidableEq B]
    (p : FiniteDistribution (A × B)) (z : A × B)
    (hz : independent (p.map Prod.fst) (p.map Prod.snd) z = 0) : p z = 0 := by
  change p.map Prod.fst z.1 * p.map Prod.snd z.2 = 0 at hz
  rcases mul_eq_zero.mp hz with hf | hs
  · exact p.apply_eq_zero_of_map_fst_eq_zero hf z.2
  · apply le_antisymm _ (p.nonnegative z)
    rw [p.map_snd_apply] at hs
    exact (Finset.single_le_sum (fun a _ => p.nonnegative (a, z.2))
      (Finset.mem_univ z.1)).trans_eq hs

/-- Finite mutual information in bits is mathlib's KL divergence from independence, scaled to bits. -/
@[capacity_shared_api]
theorem information_prod_eq_klDiv [DecidableEq A] [DecidableEq B]
    [MeasurableSpace (A × B)] [DiscreteMeasurableSpace (A × B)]
    (p : FiniteDistribution (A × B)) :
    information p Prod.fst Prod.snd =
      (InformationTheory.klDiv p.toPMF.toMeasure
        (independent (p.map Prod.fst) (p.map Prod.snd)).toPMF.toMeasure).toReal / Real.log 2 := by
  rw [information_prod, FiniteDistribution.toReal_klDiv_div_log_two _ _
    (support_joint_le_independent p)]
  have hterm (z : A × B) :
      p z * Real.logb 2 (p z / independent (p.map Prod.fst) (p.map Prod.snd) z) =
        p z * Real.logb 2 (p z) - p z * Real.logb 2 (p.map Prod.fst z.1) -
          p z * Real.logb 2 (p.map Prod.snd z.2) := by
    by_cases hp : p z = 0
    · simp [hp]
    have hprod := mt (support_joint_le_independent p z) hp
    rw [independent_apply] at hprod ⊢
    rw [Real.logb_div hp hprod, Real.logb_mul (mul_ne_zero_iff.mp hprod).1
      (mul_ne_zero_iff.mp hprod).2]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [← p.sum_map_mul Prod.fst (fun a => Real.logb 2 (p.map Prod.fst a)),
    ← p.sum_map_mul Prod.snd (fun b => Real.logb 2 (p.map Prod.snd b))]
  simp only [FiniteDistribution.entropyBits_eq_sum, neg_mul, Finset.sum_neg_distrib]
  ring

end CapacityAtlas.FiniteInformation
