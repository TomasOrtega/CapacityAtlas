/-
Copyright 2026 the agentic-information-theory contributors
SPDX-License-Identifier: Apache-2.0

Adapted from gokhanmergen/agentic-information-theory at 9ccdd654b096ee8e245964f1b67731eaf3e7b42b.
Upstream files: `Problems/DegradedMessageSetsBcThreeReceivers.lean` and `PaperProofs/Dms3PublishedRegion.lean`.
-/

import CapacityAtlasForMathlib.InformationTheory.FiniteInformation.Identities
import CapacityAtlasForMathlib.InformationTheory.OperationalRegion

open CapacityAtlas
open scoped BigOperators

namespace InfoTheory.Problems.DegradedMessageSetsBcThreeReceivers

variable {X Y₁ Y₂ Y₃ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃]

/-- A deterministic code with one common message and one private message for receiver 1. -/
@[capacity_problem "three-receiver-broadcast-degraded-message-sets", capacity_definition]
structure Code (X Y₁ Y₂ Y₃ : Type*) (n : ℕ) where
  /-- Size of the common message set. -/
  common : ℕ
  /-- Size of the private message set. -/
  privateMessages : ℕ
  /-- The common message set is nonempty. -/
  common_pos : 0 < common
  /-- The private message set is nonempty. -/
  privateMessages_pos : 0 < privateMessages
  /-- Encoder of the two messages. -/
  encode : Fin common → Fin privateMessages → Fin n → X
  /-- Receiver 1 estimates both messages. -/
  decode₁ : (Fin n → Y₁) → Fin common × Fin privateMessages
  /-- Receiver 2 estimates the common message. -/
  decode₂ : (Fin n → Y₂) → Fin common
  /-- Receiver 3 estimates the common message. -/
  decode₃ : (Fin n → Y₃) → Fin common

/-- Joint average block error. Each decoder sees only its receiver's output word. -/
@[capacity_problem "three-receiver-broadcast-degraded-message-sets", capacity_definition]
noncomputable def Code.error {n : ℕ} (c : Code X Y₁ Y₂ Y₃ n)
    (W : FiniteChannel X (Y₁ × Y₂ × Y₃)) : ℝ :=
  FiniteInformation.averageError (W.block n) (Function.uncurry c.encode) fun m y =>
    c.decode₁ (fun i => (y i).1) ≠ m ∨ c.decode₂ (fun i => (y i).2.1) ≠ m.1 ∨
      c.decode₃ (fun i => (y i).2.2) ≠ m.1

/-- Expand the joint block error into a sum over the two independent messages. -/
@[capacity_api]
theorem Code.error_eq_sum {n : ℕ} (c : Code X Y₁ Y₂ Y₃ n)
    (W : FiniteChannel X (Y₁ × Y₂ × Y₃)) :
    c.error W = ((1 : ℝ) / ((c.common * c.privateMessages : ℕ) : ℝ)) *
      ∑ m₀ : Fin c.common, ∑ m₁ : Fin c.privateMessages, ∑ y : Fin n → Y₁ × Y₂ × Y₃,
        if c.decode₁ (fun i => (y i).1) ≠ (m₀, m₁) ∨
           c.decode₂ (fun i => (y i).2.1) ≠ m₀ ∨ c.decode₃ (fun i => (y i).2.2) ≠ m₀
        then (W.block n).transition (c.encode m₀ m₁) y else 0 := by
  simp only [Code.error, FiniteInformation.averageError, Fintype.expect_eq_sum_div_card,
    Fintype.card_prod, Fintype.card_fin, Fintype.sum_prod_type, Function.uncurry,
    div_eq_mul_inv, one_mul]
  rw [mul_comm]

/-- Operational capacity for one common message and one private message for receiver 1. -/
@[capacity_problem "three-receiver-broadcast-degraded-message-sets", capacity_definition]
noncomputable def dms3CapacityRegion (W : FiniteChannel X (Y₁ × Y₂ × Y₃)) : Set RatePair :=
  Operational.achievableRegion (Code X Y₁ Y₂ Y₃) (fun _ _ => True) (fun _ c => c.error W)
    (fun n c => (Operational.messageRate c.common n, Operational.messageRate c.privateMessages n))

/-- The positive message count used by the fixed-rate code construction. -/
@[capacity_problem "three-receiver-broadcast-degraded-message-sets", capacity_definition]
noncomputable def fixedMessageCount (n : ℕ) (rate : ℝ) : ℕ :=
  max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * rate)⌋₊

/-- Fixed-size code construction always has a message to send. -/
@[capacity_api]
theorem fixedMessageCount_pos (n : ℕ) (rate : ℝ) : 0 < fixedMessageCount n rate :=
  Nat.zero_lt_one.trans_le (le_max_left ..)

/-- Rounding the message count down respects its target exponent. -/
@[capacity_api]
theorem fixedMessageCount_le_rpow (n : ℕ) {rate : ℝ} (hr : 0 ≤ rate) :
    (fixedMessageCount n rate : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * rate) := by
  rw [fixedMessageCount, Nat.cast_max, Nat.cast_one]
  exact max_le (Real.one_le_rpow one_le_two (by positivity)) (Nat.floor_le (by positivity))

private theorem fixedMessageCount_rate {n : ℕ} (hn : 0 < n) (rate : ℝ) :
    rate - 1 / (n : ℝ) ≤ Operational.messageRate (fixedMessageCount n rate) n := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm : 0 < fixedMessageCount n rate := fixedMessageCount_pos _ _
  have hmR : 0 < (fixedMessageCount n rate : ℝ) := Nat.cast_pos.mpr hm
  have hfloor := Nat.lt_floor_add_one ((2 : ℝ) ^ ((n : ℝ) * rate))
  have hle : (⌊(2 : ℝ) ^ ((n : ℝ) * rate)⌋₊ : ℝ) ≤ fixedMessageCount n rate := by
    exact_mod_cast (le_max_right 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * rate))))
  have hlt : (2 : ℝ) ^ ((n : ℝ) * rate) < 2 * (fixedMessageCount n rate : ℝ) := by
    have h1 : (1 : ℝ) ≤ fixedMessageCount n rate := by exact_mod_cast hm
    linarith
  have hlog := Real.logb_lt_logb (b := 2) one_lt_two (by positivity) hlt
  rw [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num),
    Real.logb_mul (by norm_num) hmR.ne', Real.logb_self_eq_one one_lt_two] at hlog
  unfold Operational.messageRate
  apply (le_div_iff₀ hnR).mpr
  rw [sub_mul, div_mul_cancel₀ _ hnR.ne']
  linarith

/-- Codes at the floored message counts suffice for operational achievability. -/
@[capacity_api]
theorem achievable_of_fixedMessageCounts (W : FiniteChannel X (Y₁ × Y₂ × Y₃))
    (r : RatePair) (h₀ : 0 ≤ r.1) (h₁ : 0 ≤ r.2)
    (hcodes : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ c : Code X Y₁ Y₂ Y₃ n,
      c.common = fixedMessageCount n r.1 ∧ c.privateMessages = fixedMessageCount n r.2 ∧
        c.error W ≤ ε) : r ∈ dms3CapacityRegion W := by
  refine ⟨h₀, h₁, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hcodes ε hε
  refine ⟨max N ⌈ε⁻¹⌉₊, lt_of_lt_of_le (Nat.ceil_pos.mpr (inv_pos.mpr hε)) (le_max_right ..),
    fun n hn => ?_⟩
  have hnε : ε⁻¹ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right ..) hn))
  have hn_pos : 0 < n := Nat.cast_pos.mp ((inv_pos.mpr hε).trans_le hnε)
  have htol : 1 / (n : ℝ) ≤ ε := by
    rw [one_div, ← inv_inv ε]
    exact inv_anti₀ (inv_pos.mpr hε) hnε
  obtain ⟨c, hc₀, hc₁, he⟩ := hN n (le_trans (le_max_left ..) hn)
  refine ⟨c, trivial, he, ?_, ?_⟩
  · dsimp only
    rw [hc₀]
    exact (sub_le_sub_left htol _).trans (fixedMessageCount_rate hn_pos _)
  · dsimp only
    rw [hc₁]
    exact (sub_le_sub_left htol _).trans (fixedMessageCount_rate hn_pos _)

private theorem Code.exists_subcode {n k l : ℕ} (c : Code X Y₁ Y₂ Y₃ n)
    (W : FiniteChannel X (Y₁ × Y₂ × Y₃)) (hk : 0 < k) (hl : 0 < l)
    (hk' : k ≤ c.common) (hl' : l ≤ c.privateMessages) :
    ∃ d : Code X Y₁ Y₂ Y₃ n, d.common = k ∧ d.privateMessages = l ∧ d.error W ≤ c.error W := by
  classical
  letI : NeZero c.common := ⟨c.common_pos.ne'⟩
  letI : NeZero c.privateMessages := ⟨c.privateMessages_pos.ne'⟩
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  letI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  let e₀ (s : Fin c.common) (m : Fin k) := s + Fin.castLE hk' m
  let e₁ (s : Fin c.privateMessages) (m : Fin l) := s + Fin.castLE hl' m
  have he₀ (s : Fin c.common) : Function.Injective (e₀ s) :=
    fun _ _ h => Fin.castLE_injective hk' (add_left_cancel h)
  have he₁ (s : Fin c.privateMessages) : Function.Injective (e₁ s) :=
    fun _ _ h => Fin.castLE_injective hl' (add_left_cancel h)
  let restrict (s : Fin c.common × Fin c.privateMessages) : Code X Y₁ Y₂ Y₃ n :=
    { common := k
      privateMessages := l
      common_pos := hk
      privateMessages_pos := hl
      encode := fun m₀ m₁ => c.encode (e₀ s.1 m₀) (e₁ s.2 m₁)
      decode₁ := fun y =>
        (Function.invFun (e₀ s.1) (c.decode₁ y).1, Function.invFun (e₁ s.2) (c.decode₁ y).2)
      decode₂ := fun y => Function.invFun (e₀ s.1) (c.decode₂ y)
      decode₃ := fun y => Function.invFun (e₀ s.1) (c.decode₃ y) }
  let fail (m : Fin c.common × Fin c.privateMessages) (y : Fin n → Y₁ × Y₂ × Y₃) :=
    c.decode₁ (fun i => (y i).1) ≠ m ∨ c.decode₂ (fun i => (y i).2.1) ≠ m.1 ∨
      c.decode₃ (fun i => (y i).2.2) ≠ m.1
  let err (m : Fin c.common × Fin c.privateMessages) : ℝ :=
    ∑ y, if fail m y then (W.block n).transition (c.encode m.1 m.2) y else 0
  let cost (s : Fin c.common × Fin c.privateMessages) :=
    𝔼 m : Fin k × Fin l, err (e₀ s.1 m.1, e₁ s.2 m.2)
  have hle (s : Fin c.common × Fin c.privateMessages) : (restrict s).error W ≤ cost s := by
    unfold Code.error FiniteInformation.averageError cost
    refine Finset.expect_le_expect fun m _ => Finset.sum_le_sum fun y _ => ?_
    by_cases h : fail (e₀ s.1 m.1, e₁ s.2 m.2) y
    · dsimp only [err, restrict, Function.uncurry]
      simp only [h, if_true]
      split_ifs
      · exact le_rfl
      · exact (W.block n).nonnegative _ _
    · have hs :
          c.decode₁ (fun i => (y i).1) = (e₀ s.1 m.1, e₁ s.2 m.2) ∧
          c.decode₂ (fun i => (y i).2.1) = e₀ s.1 m.1 ∧
          c.decode₃ (fun i => (y i).2.2) = e₀ s.1 m.1 := by
        simpa only [fail, not_or, not_not] using h
      have hi₀ := Function.leftInverse_invFun (he₀ s.1) m.1
      have hi₁ := Function.leftInverse_invFun (he₁ s.2) m.2
      simp [h, restrict, hs.1, hs.2.1, hs.2.2, hi₀, hi₁]
  have hinner (m : Fin k × Fin l) :
      (𝔼 s : Fin c.common × Fin c.privateMessages, err (e₀ s.1 m.1, e₁ s.2 m.2)) = c.error W := by
    let e := (Equiv.addRight (Fin.castLE hk' m.1)).prodCongr (Equiv.addRight (Fin.castLE hl' m.2))
    calc
      _ = Finset.expect Finset.univ err :=
        Fintype.expect_equiv e (fun s => err (e₀ s.1 m.1, e₁ s.2 m.2)) err (fun _ => rfl)
      _ = c.error W := by
        simp only [Code.error, FiniteInformation.averageError, err, fail, Function.uncurry]
  have havg : (𝔼 s, cost s) = c.error W := by
    unfold cost
    rw [Finset.expect_comm]
    simp only [hinner, Fintype.expect_const]
  obtain ⟨s, _, hs⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty havg.le
  exact ⟨restrict s, rfl, rfl, (hle s).trans hs⟩

private theorem fixedMessageCount_le_of_rate_le {n m : ℕ} {rate : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hle : rate ≤ Operational.messageRate m n) :
    fixedMessageCount n rate ≤ m := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog : (n : ℝ) * rate ≤ Real.logb 2 m := by
    simpa [Operational.messageRate, mul_comm] using (le_div_iff₀ hnR).mp hle
  have hpow := Real.rpow_le_rpow_left_iff one_lt_two |>.mpr hlog
  rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hmR] at hpow
  exact max_le hm (by exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ (2 : ℝ) ^ ((n : ℝ) * rate))).trans hpow)

/-- Closing the achievable rates at the floored message counts gives the operational region. -/
@[capacity_api]
theorem dms3CapacityRegion_eq_closure_fixed (W : FiniteChannel X (Y₁ × Y₂ × Y₃)) :
    dms3CapacityRegion W = closure {r : RatePair | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ c : Code X Y₁ Y₂ Y₃ n,
        c.common = fixedMessageCount n r.1 ∧ c.privateMessages = fixedMessageCount n r.2 ∧
          c.error W ≤ ε} := by
  apply Set.Subset.antisymm
  · intro r hr
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    let near : RatePair := (max 0 (r.1 - ε / 2), max 0 (r.2 - ε / 2))
    refine ⟨near, ⟨le_max_left .., le_max_left .., fun δ hδ => ?_⟩, ?_⟩
    · let tol := min δ (ε / 2)
      have htol : 0 < tol := lt_min hδ (half_pos hε)
      obtain ⟨N, hNp, hN⟩ := hr.2.2 tol htol
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨c, _, he, h₀, h₁⟩ := hN n hn
      have hn_pos := hNp.trans_le hn
      have hδ' : tol ≤ δ := min_le_left ..
      have hε' : tol ≤ ε / 2 := min_le_right ..
      have hrate_pos {M : ℕ} (hM : 0 < M) : 0 ≤ Operational.messageRate M n :=
        div_nonneg (Real.logb_nonneg one_lt_two (by exact_mod_cast hM)) (Nat.cast_nonneg _)
      have hc₀ : near.1 ≤ Operational.messageRate c.common n :=
        max_le (hrate_pos c.common_pos) ((sub_le_sub_left hε' _).trans h₀)
      have hc₁ : near.2 ≤ Operational.messageRate c.privateMessages n :=
        max_le (hrate_pos c.privateMessages_pos) ((sub_le_sub_left hε' _).trans h₁)
      obtain ⟨d, hd₀, hd₁, hde⟩ := c.exists_subcode W
        (fixedMessageCount_pos n near.1) (fixedMessageCount_pos n near.2)
        (fixedMessageCount_le_of_rate_le hn_pos c.common_pos hc₀)
        (fixedMessageCount_le_of_rate_le hn_pos c.privateMessages_pos hc₁)
      exact ⟨d, hd₀, hd₁, (hde.trans he).trans hδ'⟩
    · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
      dsimp only [near]
      refine ⟨abs_lt.mpr ⟨by linarith [max_le hr.1 (show r.1 - ε / 2 ≤ r.1 by linarith)],
        by linarith [le_max_right 0 (r.1 - ε / 2)]⟩,
        abs_lt.mpr ⟨by linarith [max_le hr.2.1 (show r.2 - ε / 2 ≤ r.2 by linarith)],
          by linarith [le_max_right 0 (r.2 - ε / 2)]⟩⟩
  · exact closure_minimal (fun r hr => achievable_of_fixedMessageCounts W r hr.1 hr.2.1 hr.2.2)
      (Operational.isClosed_achievableRegion ..)

/-- Joint law of the auxiliaries, input and three outputs for Proposition 5. -/
@[capacity_problem "three-receiver-broadcast-degraded-message-sets", capacity_definition]
def auxiliaryJoint {k₁ k₂ k₃ : ℕ} (W : FiniteChannel X (Y₁ × Y₂ × Y₃))
    (p : FiniteDistribution (Fin k₁ × Fin k₂ × Fin k₃ × X)) :=
  FiniteInformation.joint p (W.encoded fun a => a.2.2.2)

/-- Point masses of the joint law used in Proposition 5. -/
@[capacity_api]
theorem auxiliaryJoint_apply {k₁ k₂ k₃ : ℕ} (W : FiniteChannel X (Y₁ × Y₂ × Y₃))
    (p : FiniteDistribution (Fin k₁ × Fin k₂ × Fin k₃ × X)) (z : _ × (Y₁ × Y₂ × Y₃)) :
    auxiliaryJoint W p z = p z.1 * W.transition z.1.2.2.2 z.2 := rfl

/-- Inequalities shared by the two forms of Proposition 5, with their version-specific constraint. -/
@[capacity_api]
noncomputable def nairElGamalRegion (published : Bool) (W : FiniteChannel X (Y₁ × Y₂ × Y₃)) :
    Set RatePair :=
  closure {r | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧
    ∃ (k₁ k₂ k₃ : ℕ) (p : FiniteDistribution (Fin k₁ × Fin k₂ × Fin k₃ × X)),
      let j := auxiliaryJoint W p
      let u := fun z : (Fin k₁ × Fin k₂ × Fin k₃ × X) × (Y₁ × Y₂ × Y₃) => z.1.1
      let v₂ := fun z => (u z, z.1.2.1)
      let v₃ := fun z => (u z, z.1.2.2.1)
      let x := fun z => z.1.2.2.2
      let y₁ := fun z => z.2.1
      let a := FiniteInformation.information j v₂ (fun z => z.2.2.1)
      let b := FiniteInformation.information j v₃ (fun z => z.2.2.2)
      let c := FiniteInformation.conditional p (fun t => (t.1, t.2.1))
        (fun t => (t.1, t.2.2.1)) Prod.fst
      let d := FiniteInformation.conditional j x y₁ v₂
      let e := FiniteInformation.conditional j x y₁ v₃
      let f := FiniteInformation.conditional j x y₁ u
      let g := FiniteInformation.conditional j x y₁ (fun z => (u z, z.1.2.1, z.1.2.2.1))
      r.1 ≤ a ∧ r.1 ≤ b ∧ 2 * r.1 ≤ a + b - c ∧
      r.1 + r.2 ≤ FiniteInformation.information j x y₁ ∧
      r.1 + r.2 ≤ a + d ∧ r.1 + r.2 ≤ b + e ∧
      2 * r.1 + r.2 ≤ a + b + g - c ∧ 2 * r.1 + 2 * r.2 ≤ a + d + b + e - c ∧
      if published then 2 * r.1 + 2 * r.2 ≤ a + b + f + g - c
      else r.2 ≤ d + e ∧ r.2 ≤ f}

/-- The closed Proposition 5 region from arXiv:0712.3327v2, equation (14). -/
@[capacity_problem "three-receiver-broadcast-degraded-message-sets", capacity_definition]
noncomputable def nairElGamalInnerBound (W : FiniteChannel X (Y₁ × Y₂ × Y₃)) : Set RatePair :=
  nairElGamalRegion false W

end InfoTheory.Problems.DegradedMessageSetsBcThreeReceivers
