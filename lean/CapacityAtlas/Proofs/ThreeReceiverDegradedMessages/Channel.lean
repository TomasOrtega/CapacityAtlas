/-
Copyright 2026 the agentic-information-theory contributors
SPDX-License-Identifier: Apache-2.0

Adapted from gokhanmergen/agentic-information-theory at 9ccdd654b096ee8e245964f1b67731eaf3e7b42b.
Upstream file: lean/InfoTheory/Solutions/DegradedMessageSetsBcThreeReceiversSupport/Channel.lean.
Uses Capacity Atlas's finite channel and memoryless product definitions.
-/

import CapacityAtlas.Channels.ThreeReceiverDegradedMessages
import CapacityAtlasForMathlib.InformationTheory.FiniteProductDistribution

/-!
# The Erasure-Blackwell 3-DMBC `W_{1/16}` and Witness Rates

Defines the 3-input, 3-receiver broadcast channel `W_eb`:
- Input `X ∈ Fin 3` (`0, 1, 2`)
- Receiver 1: `Y₁ = BEC_{1/16}(X) ∈ Fin 4` (`0, 1, 2` = un-erased `X`, `3` = erasure)
- Receiver 2: `Y₂ = 1[X = 2] ∈ Fin 2` (deterministic)
- Receiver 3: `Y₃ = 1[X = 1] ∈ Fin 2` (deterministic)

Also defines the exact rational witness rates `(R₀, R₁) = (2545/10000, 12144/10000)` and proves
the exact erasure-subset expansion of `(W_eb.block n).transition x y`.
-/

open scoped BigOperators
open CapacityAtlas

namespace InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport

noncomputable section

/-- Deterministic output of Receiver 2: `Y₂ = 1[X = 2]`. -/
def f2 (x : Fin 3) : Fin 2 := if x = 2 then 1 else 0

/-- Deterministic output of Receiver 3: `Y₃ = 1[X = 1]`. -/
def f3 (x : Fin 3) : Fin 2 := if x = 1 then 1 else 0

/-- Deterministic map `(U₂, U₃) ↦ X` on the support `{(false,false), (false,true), (true,false)}`. -/
def fX (u2 u3 : Bool) : Fin 3 :=
  match u2, u3 with
  | false, false => 0
  | false, true  => 1
  | true,  false => 2
  | true,  true  => 0

@[capacity_api]
lemma f2_fX {u2 u3 : Bool} (h : ¬(u2 = true ∧ u3 = true)) :
    f2 (fX u2 u3) = if u2 then 1 else 0 := by
  cases u2 <;> cases u3 <;> simp [f2, fX] at h ⊢

@[capacity_api]
lemma f3_fX {u2 u3 : Bool} (h : ¬(u2 = true ∧ u3 = true)) :
    f3 (fX u2 u3) = if u3 then 1 else 0 := by
  cases u2 <;> cases u3 <;> simp [f3, fX] at h ⊢

@[capacity_api]
lemma fX_inj_right {u2 u3 u3' : Bool}
    (h : ¬(u2 = true ∧ u3 = true)) (h' : ¬(u2 = true ∧ u3' = true))
    (heq : fX u2 u3 = fX u2 u3') : u3 = u3' := by
  cases u2 <;> cases u3 <;> cases u3' <;> simp [fX] at h h' heq ⊢

@[capacity_api]
lemma fX_inj_left {u2 u2' u3 : Bool}
    (h : ¬(u2 = true ∧ u3 = true)) (h' : ¬(u2' = true ∧ u3 = true))
    (heq : fX u2 u3 = fX u2' u3) : u2 = u2' := by
  cases u2 <;> cases u2' <;> cases u3 <;> simp [fX] at h h' heq ⊢

/-- Receiver 1 retains each input symbol independently with probability 15/16. -/
def retention : FiniteDistribution Bool :=
  FiniteDistribution.bernoulli (15 / 16) (by norm_num) (by norm_num)

/-- The erasure–Blackwell channel, driven by one Bernoulli draw per use. -/
@[capacity_problem "three-receiver-broadcast-degraded-message-sets", capacity_definition]
def W_eb : FiniteChannel (Fin 3) (Fin 4 × Fin 2 × Fin 2) :=
  FiniteChannel.ofRows fun x =>
    retention.map fun keep => (if keep then x.castSucc else 3, f2 x, f3 x)

/-- Receiver 1's output law obtained by forgetting the two Blackwell outputs. -/
def becTrans (x : Fin 3) : FiniteDistribution (Fin 4) :=
  (W_eb.rowDistribution x).map Prod.fst

@[capacity_api]
lemma becTrans_apply (x : Fin 3) (y : Fin 4) :
    becTrans x y = if y = 3 then 1 / 16 else if y = x.castSucc then 15 / 16 else 0 := by
  rw [becTrans, W_eb, FiniteChannel.rowDistribution_ofRows, FiniteDistribution.map_map]
  have h := (Fin.castSucc_lt_last x).ne
  change x.castSucc ≠ (3 : Fin 4) at h
  by_cases he : y = 3 <;> by_cases hx : y = x.castSucc <;>
    simp_all [FiniteDistribution.map_apply_eq_sum_ite, retention, eq_comm]
  norm_num

@[capacity_api]
lemma W_eb_transition (x : Fin 3) (y : Fin 4 × Fin 2 × Fin 2) :
    W_eb.transition x y =
      becTrans x y.1 * (if y.2.1 = f2 x then 1 else 0) * (if y.2.2 = f3 x then 1 else 0) := by
  rw [becTrans_apply]
  have h : x.castSucc ≠ (3 : Fin 4) := (Fin.castSucc_lt_last x).ne
  rcases y with ⟨a, b, c⟩
  by_cases h₂ : b = f2 x <;> by_cases h₃ : c = f3 x <;>
    by_cases he : a = 3 <;> by_cases hx : a = x.castSucc <;>
    simp_all [W_eb, FiniteDistribution.map_apply_eq_sum_ite, retention, eq_comm]
  norm_num

/-- Retained positions in a word of independent Bernoulli draws. -/
def erasurePattern (n : ℕ) : FiniteDistribution (Finset (Fin n)) :=
  (retention.iid n).map fun keep => Finset.univ.filter (fun i => keep i = true)

/-- Probability of retaining exactly the coordinates in `E`. -/
@[capacity_api]
lemma erasurePattern_apply {n : ℕ} (E : Finset (Fin n)) :
    erasurePattern n E = (15 / 16 : ℝ) ^ E.card * (1 / 16 : ℝ) ^ (n - E.card) := by
  have hf (keep : Fin n → Bool) :
      Finset.univ.filter (fun i => keep i = true) = E ↔ keep = fun i => decide (i ∈ E) := by
    simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
    exact forall_congr' fun i => by cases keep i <;> by_cases hi : i ∈ E <;> simp [hi]
  rw [erasurePattern, FiniteDistribution.map_apply_eq_sum_ite]
  simp_rw [hf]
  rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _), FiniteDistribution.iid_apply]
  have hbit (i : Fin n) : retention (decide (i ∈ E)) = if i ∈ E then 15/16 else 1/16 := by
    by_cases h : i ∈ E <;> norm_num [retention, h]
  simp_rw [hbit]
  rw [Finset.prod_ite]
  simp [← Finset.mem_compl, Finset.card_compl, div_pow]

/-- Keep the input at positions in `E` and send the erasure symbol elsewhere. -/
def eraseAt {n : ℕ} (E : Finset (Fin n)) (x : Fin n → Fin 3) : Fin n → Fin 4 :=
  fun i => if i ∈ E then (x i).castSucc else 3

/-- Expectations under the memoryless channel can be taken over its retained positions. -/
@[capacity_api]
lemma sum_W_eb_power_eq_sum_erasure {n : ℕ} (x : Fin n → Fin 3)
    (g : (Fin n → Fin 4 × Fin 2 × Fin 2) → ℝ) :
    ∑ y : Fin n → Fin 4 × Fin 2 × Fin 2, g y * (W_eb.block n).transition x y =
      ∑ E : Finset (Fin n), erasurePattern n E *
        g (fun i => (eraseAt E x i, f2 (x i), f3 (x i))) := by
  let outputs (i : Fin n) (keep : Bool) : Fin 4 × Fin 2 × Fin 2 :=
    (if keep then (x i).castSucc else 3, f2 (x i), f3 (x i))
  have hrow : (W_eb.block n).rowDistribution x =
      (retention.iid n).map (fun keep i => outputs i (keep i)) := by
    rw [← FiniteDistribution.productFamily_const_eq_iid, FiniteDistribution.map_productFamily]
    rfl
  simp_rw [mul_comm (g _), ← FiniteChannel.rowDistribution_apply, hrow]
  rw [FiniteDistribution.sum_map_mul, erasurePattern, FiniteDistribution.sum_map_mul]
  simp [eraseAt, outputs]

/-! ### Witness rational rates -/

/-- Common message rate `R₀ = 0.2545`. -/
def R0_wit : ℝ := 2545 / 10000

/-- Private message rate `R₁ = 1.2144`. -/
def R1_wit : ℝ := 12144 / 10000

/-- Split rates `S₂ = S₃ = 0.6072`, with `S₂ + S₃ = R₁`. -/
def S_wit : ℝ := 6072 / 10000

/-- Binning rates `B₂ = B₃ = 0.0723`. -/
def B_wit : ℝ := 723 / 10000

/-- Satellite total rate `T₂ = T₃ = S + B = 0.6795`. -/
def T_wit : ℝ := S_wit + B_wit

@[capacity_api]
lemma R0_wit_nonneg : 0 ≤ R0_wit := by unfold R0_wit; norm_num
@[capacity_api]
lemma R1_wit_nonneg : 0 ≤ R1_wit := by unfold R1_wit; norm_num
@[capacity_api]
lemma S_wit_pos : 0 < S_wit := by unfold S_wit; norm_num
@[capacity_api]
lemma B_wit_pos : 0 < B_wit := by unfold B_wit; norm_num
@[capacity_api]
lemma R1_wit_eq : R1_wit = S_wit + S_wit := by unfold R1_wit S_wit; norm_num

@[capacity_api]
lemma witness_objective_val : (4 / 3 : ℝ) * R0_wit + R1_wit = 46612 / 30000 := by
  unfold R0_wit R1_wit; norm_num

end

end InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport
