/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.GeneralPrimeTruncatedNilpotencyBase
import CollatzAnalytic.GeneralPrimeTruncatedSlopeDichotomyBase

/-!
# General Odd-Prime Truncated `0^A`-Free Kirchhoff Operator & Volume Dichotomy (`#627`)

Combines `#625` (`GeneralPrimeKirchhoffOperatorCore`) and `#626` (`TruncatedSubshiftKirchhoffCore`)
unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`):

1. **Exact `ord_p(2)` Double Dead-Coset Support & Stationary-Weight Fidelity Dichotomy (`r = 1`):**
   - Live support size on `(ℤ / p ℤ)^×` equals `min A (ord_p(2))` exactly.
   - Strict positivity everywhere holds iff `ord_p(2) = p - 1 ∧ p - 1 ≤ A`.
   - Exact equality `h_{p, 1}^{(1, s, A)} = h_{p, 1}^{(1, s)}` holds iff `ord_p(2) ∣ A`.
   - Concrete witnesses: `(p = 3, A = 1)`, `(p = 5, A = 2)`, and `(p = 7, ∀ A ≥ 1)`.
2. **Principal Declaration `#627`:**
   `general_prime_truncated_subshift_kirchhoff_nilpotency_dead_cosets_and_dichotomy_core`
   bundling `GeneralPrimeTruncatedSubshiftKirchhoffBase`, `GeneralPrimeTruncatedNilpotencyBase`,
   `GeneralPrimeTruncatedSlopeDichotomyBase`, and Section 1 below (`collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.GeneralPrimeTruncatedSubshiftKirchhoffCore

open scoped BigOperators
open Filter
open CollatzAnalytic.GeneralPrimeKirchhoffOperatorBase
open CollatzAnalytic.GeneralPrimeKirchhoffOperatorCore
open CollatzAnalytic.GeneralPrimeKirchhoffSlopeDichotomyBase
open CollatzAnalytic.GeneralPrimeTruncatedSubshiftKirchhoffBase
open CollatzAnalytic.GeneralPrimeTruncatedNilpotencyBase
open CollatzAnalytic.GeneralPrimeTruncatedSlopeDichotomyBase

/-! ## 1. Exact `ord_p(2)` Double Dead-Coset Support & Stationary-Weight Fidelity (`r = 1`) -/

lemma twoPowOrder_ge_two {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    2 ≤ twoPowOrder p hp hp2 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hpos : 1 ≤ twoPowOrder p hp hp2 := (two_zmod_unit_order_pos_dvd hp hp2).1
  by_contra hlt
  have h1 : twoPowOrder p hp hp2 = 1 := by omega
  have hpow : (ZMod.unitOfCoprime 2
      ((Nat.coprime_primes (by decide : Nat.Prime 2) hp).mpr hp2.symm)) ^ 1 = 1 := by
    have := pow_orderOf_eq_one (ZMod.unitOfCoprime 2
      ((Nat.coprime_primes (by decide : Nat.Prime 2) hp).mpr hp2.symm))
    unfold twoPowOrder at h1; rwa [h1] at this
  have hz : (2 : ZMod p) = 1 := by
    have := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hpow; simpa using this
  have hsub : ((1 : ℕ) : ZMod p) = 0 := by rw [Nat.cast_one]; linear_combination hz
  exact hp.not_dvd_one ((ZMod.natCast_eq_zero_iff 1 p).mp hsub)

/-- Exact positivity iff for `r = 1` truncated eigenweights on `(ℤ / p ℤ)^×`. -/
theorem primeTruncKirchhoffWeight_one_pos_iff {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {A : ℕ} (hA : 1 ≤ A) {s : ℝ} (hs : 0 < s) {y : ℕ} (hy : y ∈ primeCoprimeClasses p 1) :
    0 < primeTruncKirchhoffWeight p 1 s A 1 y ↔
      ∃ a ∈ Finset.Icc 1 A, (2 : ZMod p) ^ a * (y : ZMod p) = 1 := by
  have hy_nd : y % p ≠ 0 := (mem_primeCoprimeClasses_iff.mp hy).2
  have hp1 : (0 : ℝ) < (p - 1 : ℝ) := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have h2s : 0 < (2 : ℝ) ^ s - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hs)
  have h2A : (2 : ℝ) ^ (-(s * (A : ℝ))) < 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (inv_lt_one₀ (Real.rpow_pos_of_pos (by norm_num) _)).mpr
      (Real.one_lt_rpow (by norm_num) (mul_pos hs (by exact_mod_cast hA)))
  have hpref : 0 < (p - 1 : ℝ) * ((2 : ℝ) ^ s - 1) / (1 - (2 : ℝ) ^ (-(s * (A : ℝ)))) :=
    div_pos (mul_pos hp1 h2s) (by linarith)
  rw [primeTruncKirchhoffWeight_one_pos_one hp hp2 A hs y, mul_pos_iff_of_pos_left hpref]
  unfold primeTruncCosetWeight; rw [ite_eq_left hy_nd]
  constructor
  · intro hpos; by_contra hno; push Not at hno
    have hz : ∑ a ∈ Finset.Icc 1 A,
        (if (2 : ZMod p) ^ a * (y : ZMod p) = 1 then (2 : ℝ) ^ (-(s * (a : ℝ))) else 0) = 0 :=
      Finset.sum_eq_zero fun a ha => ite_eq_right (hno a ha)
    linarith
  · rintro ⟨a₀, ha₀, heq⟩
    exact Finset.sum_pos'
      (fun _ _ => by split_ifs; exact (Real.rpow_pos_of_pos (by norm_num) _).le; exact le_rfl)
      ⟨a₀, ha₀, by rw [ite_eq_left heq]; exact Real.rpow_pos_of_pos (by norm_num) _⟩

/-- Live `r = 1` support subset of `(ℤ / p ℤ)^×` for step cap `A`. -/
noncomputable def primeTruncLiveSupport (p A : ℕ) : Finset ℕ :=
  @Finset.filter ℕ
    (fun y : ℕ => ∃ a ∈ Finset.Icc 1 A, (2 : ZMod p) ^ a * (y : ZMod p) = 1)
    (Classical.decPred _) (primeCoprimeClasses p 1)

/-- **Exact `r = 1` Live Support Cardinality `min A (ord_p(2))` on `(ℤ / p ℤ)^×`.** -/
theorem primeTruncKirchhoffWeight_one_support_card {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (A : ℕ) :
    (primeTruncLiveSupport p A).card = min A (twoPowOrder p hp hp2) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let u2 : (ZMod p)ˣ := ZMod.unitOfCoprime 2
    ((Nat.coprime_primes (by decide : Nat.Prime 2) hp).mpr hp2.symm)
  have hu2_val : (2 : ZMod p) = (u2 : ZMod p) := by simp [u2]
  let d : ℕ := twoPowOrder p hp hp2
  have hd_pos : 1 ≤ d := (two_zmod_unit_order_pos_dvd hp hp2).1
  have hcard_eq : (Finset.Icc 1 (min A d)).card = min A d := by simp
  rw [← hcard_eq]; symm
  refine Finset.card_bij (fun a _ => (((u2⁻¹ : (ZMod p)ˣ) ^ a : (ZMod p)ˣ) : ZMod p).val) ?_ ?_ ?_
  · intro a ha
    have ha_m := Finset.mem_Icc.mp ha
    set yz : ZMod p := (((u2⁻¹ : (ZMod p)ˣ) ^ a : (ZMod p)ˣ) : ZMod p)
    have hlt : yz.val < p := ZMod.val_lt yz
    have hnd : yz.val % p ≠ 0 := by
      rw [Nat.mod_eq_of_lt hlt]
      exact fun h0 => Units.ne_zero _ (by
        have hc : (yz.val : ZMod p) = 0 := by rw [h0]; simp
        rwa [ZMod.natCast_zmod_val] at hc)
    have hhit : (2 : ZMod p) ^ a * (yz.val : ZMod p) = 1 := by
      rw [ZMod.natCast_zmod_val, hu2_val, ← Units.val_pow_eq_pow_val]
      dsimp only [yz]
      rw [← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
    unfold primeTruncLiveSupport
    exact @Finset.mem_filter _ _ (Classical.decPred _) |>.mpr
      ⟨mem_primeCoprimeClasses_iff.mpr ⟨by rwa [pow_one], hnd⟩,
        a, Finset.mem_Icc.mpr ⟨ha_m.1, le_trans ha_m.2 (min_le_left _ _)⟩, hhit⟩
  · intro a₁ h₁ a₂ h₂ heq
    have h1m := Finset.mem_Icc.mp h₁; have h2m := Finset.mem_Icc.mp h₂
    have hz : (((u2⁻¹ : (ZMod p)ˣ) ^ a₁ : (ZMod p)ˣ) : ZMod p) =
        (((u2⁻¹ : (ZMod p)ˣ) ^ a₂ : (ZMod p)ˣ) : ZMod p) := by
      rw [← ZMod.natCast_zmod_val (((u2⁻¹ : (ZMod p)ˣ) ^ a₁ : (ZMod p)ˣ) : ZMod p),
        ← ZMod.natCast_zmod_val (((u2⁻¹ : (ZMod p)ˣ) ^ a₂ : (ZMod p)ˣ) : ZMod p), heq]
    have hpu : (u2 ^ a₁ : (ZMod p)ˣ) = u2 ^ a₂ := by
      have : (u2⁻¹ : (ZMod p)ˣ) ^ a₁ = (u2⁻¹ : (ZMod p)ˣ) ^ a₂ := Units.ext hz
      simpa [inv_pow] using congrArg Inv.inv this
    have hmd : a₁ % d = a₂ % d := pow_eq_pow_iff_modEq.mp hpu
    have h1d : a₁ ≤ d := le_trans h1m.2 (min_le_right _ _)
    have h2d : a₂ ≤ d := le_trans h2m.2 (min_le_right _ _)
    by_cases e1 : a₁ = d
    · rw [e1, Nat.mod_self] at hmd
      by_cases e2 : a₂ = d; · rw [e1, e2]
      · rw [Nat.mod_eq_of_lt (by omega : a₂ < d)] at hmd; omega
    · by_cases e2 : a₂ = d
      · rw [e2, Nat.mod_self, Nat.mod_eq_of_lt (by omega : a₁ < d)] at hmd; omega
      · rw [Nat.mod_eq_of_lt (by omega : a₁ < d), Nat.mod_eq_of_lt (by omega : a₂ < d)] at hmd; exact hmd
  · intro y hy
    unfold primeTruncLiveSupport at hy
    rcases (@Finset.mem_filter _ _ (Classical.decPred _) |>.mp hy) with ⟨hyc, a, ha, hhit⟩
    have ha_m := Finset.mem_Icc.mp ha
    let a₀ : ℕ := (a - 1) % d + 1
    have ha₀_le_a : a₀ ≤ a := by
      have h1 : (a - 1) % d ≤ a - 1 := Nat.mod_le _ _; dsimp [a₀]; omega
    have ha₀_le_d : a₀ ≤ d := by have := Nat.mod_lt (a - 1) hd_pos; dsimp [a₀]; omega
    have ha₀_mem : a₀ ∈ Finset.Icc 1 (min A d) :=
      Finset.mem_Icc.mpr ⟨by dsimp [a₀]; omega, le_min (le_trans ha₀_le_a ha_m.2) ha₀_le_d⟩
    have hpow_eq : (u2 ^ a₀ : (ZMod p)ˣ) = u2 ^ a := pow_eq_pow_iff_modEq.mpr (by
      have hdm := Nat.div_add_mod (a - 1) d
      change a₀ % d = a % d
      conv_rhs => rw [show a = a₀ + ((a - 1) / d) * d by dsimp [a₀]; rw [Nat.mul_comm]; omega]
      exact (Nat.add_mul_mod_self_right _ _ _).symm)
    have hhit0 : (2 : ZMod p) ^ a₀ * (y : ZMod p) = 1 := by
      have : (2 : ZMod p) ^ a₀ = (2 : ZMod p) ^ a := by
        rw [hu2_val, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, hpow_eq]
      rwa [this]
    have hylt : y < p := by simpa [pow_one] using (mem_primeCoprimeClasses_iff.mp hyc).1
    have hz : (((u2⁻¹ : (ZMod p)ˣ) ^ a₀ : (ZMod p)ˣ) : ZMod p) = (y : ZMod p) := by
      have hmul : (2 : ZMod p) ^ a₀ * (((u2⁻¹ : (ZMod p)ˣ) ^ a₀ : (ZMod p)ˣ) : ZMod p) = 1 := by
        rw [hu2_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow,
          mul_inv_cancel, one_pow, Units.val_one]
      have h2ne : (2 : ZMod p) ^ a₀ ≠ 0 := by
        rw [hu2_val, ← Units.val_pow_eq_pow_val]; exact Units.ne_zero _
      exact mul_left_cancel₀ h2ne (hmul.trans hhit0.symm)
    exact ⟨a₀, ha₀_mem, by rw [hz, ZMod.val_natCast, Nat.mod_eq_of_lt hylt]⟩

/-- **Double Dead-Coset Dichotomy (`∀` odd prime `p`, `A ≥ 1`, `s > 0`):**
strict positivity everywhere on `(ℤ / p ℤ)^×` holds iff `ord_p(2) = p - 1 ∧ p - 1 ≤ A`. -/
theorem primeTruncKirchhoffWeight_one_all_pos_iff {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {A : ℕ} (hA : 1 ≤ A) {s : ℝ} (hs : 0 < s) :
    (∀ y ∈ primeCoprimeClasses p 1, 0 < primeTruncKirchhoffWeight p 1 s A 1 y) ↔
      twoPowOrder p hp hp2 = p - 1 ∧ p - 1 ≤ A := by
  let S : Finset ℕ := primeTruncLiveSupport p A
  have hcardS : S.card = min A (twoPowOrder p hp hp2) :=
    primeTruncKirchhoffWeight_one_support_card hp hp2 A
  have hcardU : (primeCoprimeClasses p 1).card = p - 1 := by
    rw [primeCoprimeClasses_card hp le_rfl]; simp
  have hd_le : twoPowOrder p hp hp2 ≤ p - 1 :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (two_zmod_unit_order_pos_dvd hp hp2).2
  constructor
  · intro hall
    have heq : S = primeCoprimeClasses p 1 := by
      unfold S primeTruncLiveSupport
      exact @Finset.filter_true_of_mem _ _ (Classical.decPred _) _ fun y hy =>
        (primeTruncKirchhoffWeight_one_pos_iff hp hp2 hA hs hy).mp (hall y hy)
    have hmin : min A (twoPowOrder p hp hp2) = p - 1 := by rw [← hcardS, heq, hcardU]
    omega
  · rintro ⟨hd_eq, hAge⟩ y hy
    rw [primeTruncKirchhoffWeight_one_pos_iff hp hp2 hA hs hy]
    have hmin : min A (twoPowOrder p hp hp2) = p - 1 := by omega
    have hsub : S ⊆ primeCoprimeClasses p 1 := by
      unfold S primeTruncLiveSupport; exact @Finset.filter_subset _ _ (Classical.decPred _) _
    have heq : S = primeCoprimeClasses p 1 :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcardS, hcardU, hmin])
    have hyS : y ∈ S := heq ▸ hy
    unfold S primeTruncLiveSupport at hyS
    exact (@Finset.mem_filter _ _ (Classical.decPred _) |>.mp hyS).2

/-- Closed-form ratio between truncated and untruncated `r = 1` coset weights. -/
lemma primeTruncCosetWeight_ratio_eq_full {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (A : ℕ) {s : ℝ} (hs : 0 < s) {y : ℕ} (hy_nd : y % p ≠ 0)
    {a₀ : ℕ} (ha₀ : a₀ ∈ Finset.Icc 1 (twoPowOrder p hp hp2))
    (hhit : (2 : ZMod p) ^ a₀ * (y : ZMod p) = 1) :
    let d := twoPowOrder p hp hp2
    let K := if a₀ ≤ A % d then A / d + 1 else A / d
    primeTruncCosetWeight p A s y =
      (1 - (2 : ℝ) ^ (-(s * ((K * d : ℕ) : ℝ)))) * primeCosetWeight p hp hp2 s y := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let u2 : (ZMod p)ˣ := ZMod.unitOfCoprime 2
    ((Nat.coprime_primes (by decide : Nat.Prime 2) hp).mpr hp2.symm)
  intro d K
  have hd_pos : 1 ≤ d := (two_zmod_unit_order_pos_dvd hp hp2).1
  have ha0_m := Finset.mem_Icc.mp ha₀
  have ha0_d : a₀ ≤ d := ha0_m.2
  have hrem_lt : A % d < d := Nat.mod_lt A hd_pos
  have huniq : ∀ a : ℕ, (2 : ZMod p) ^ a * (y : ZMod p) = 1 ↔ a % d = a₀ % d := fun a => by
    have hu : ∀ n : ℕ, (2 : ZMod p) ^ n = ((u2 ^ n : (ZMod p)ˣ) : ZMod p) := fun n => by simp [u2]
    have hy_ne : (y : ZMod p) ≠ 0 := fun h =>
      hy_nd (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff y p).mp h))
    constructor
    · intro ha
      have hpe : (u2 ^ a : (ZMod p)ˣ) = u2 ^ a₀ := Units.ext (by
        rw [← hu a, ← hu a₀]; exact mul_right_cancel₀ hy_ne (ha.trans hhit.symm))
      exact pow_eq_pow_iff_modEq.mp hpe
    · intro hmd
      have : (2 : ZMod p) ^ a = (2 : ZMod p) ^ a₀ := by
        rw [hu a, hu a₀, pow_eq_pow_iff_modEq.mpr hmd]
      rw [this, hhit]
  have hsum_K : primeTruncCosetWeight p A s y =
      ∑ k ∈ Finset.range K, (2 : ℝ) ^ (-(s * ((a₀ + k * d : ℕ) : ℝ))) := by
    unfold primeTruncCosetWeight; rw [ite_eq_left hy_nd, ← Finset.sum_filter]; symm
    refine Finset.sum_bij (fun k _ => a₀ + k * d) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro k hk
      have hkl : k < K := Finset.mem_range.mp hk
      have hleA : a₀ + k * d ≤ A := by
        have hdm := Nat.div_add_mod A d
        dsimp [K] at hkl
        split_ifs at hkl with hle
        · nlinarith [ha0_d, hdm]
        · have hkd : (k + 1) * d ≤ (A / d) * d := Nat.mul_le_mul_right d hkl
          rw [Nat.add_mul, one_mul] at hkd
          rw [Nat.mul_comm d (A / d)] at hdm
          omega
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, hleA⟩, (huniq _).mpr (Nat.add_mul_mod_self_right a₀ k d)⟩
    · intro k₁ _ k₂ _ heq; exact Nat.eq_of_mul_eq_mul_right hd_pos (Nat.add_left_cancel heq)
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haI, haeq⟩
      have ham := Finset.mem_Icc.mp haI
      have hmd := (huniq a).mp haeq
      have hge : a₀ ≤ a := by
        by_contra hlt
        rw [Nat.mod_eq_of_lt (by omega : a < d)] at hmd
        by_cases e : a₀ = d
        · rw [e, Nat.mod_self] at hmd; omega
        · rw [Nat.mod_eq_of_lt (by omega : a₀ < d)] at hmd; omega
      obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hge).mp (show a₀ % d = a % d from hmd.symm)
      have ha_eq : a = a₀ + k * d := by rw [Nat.mul_comm]; omega
      have hkl : k < K := by
        have hdm := Nat.div_add_mod A d; dsimp [K]
        split_ifs with hle
        · have : k * d < (A / d + 1) * d := by nlinarith [ha0_m.1, hdm, hrem_lt]
          exact lt_of_mul_lt_mul_right this (Nat.zero_le d)
        · have : k * d < (A / d) * d := by nlinarith [hdm]
          exact lt_of_mul_lt_mul_right this (Nat.zero_le d)
      exact ⟨k, Finset.mem_range.mpr hkl, ha_eq.symm⟩
  have hlive : y % p ≠ 0 ∧ ∃ a ∈ Finset.Icc 1 d, (2 : ZMod p) ^ a * (y : ZMod p) = 1 :=
    ⟨hy_nd, a₀, ha₀, hhit⟩
  have ha_eq : Classical.choose hlive.2 = a₀ := by
    set a₁ := Classical.choose hlive.2
    have h1m := Finset.mem_Icc.mp (Classical.choose_spec hlive.2).1
    have hmd := (huniq a₁).mp (Classical.choose_spec hlive.2).2
    by_cases e1 : a₁ = d
    · rw [e1, Nat.mod_self] at hmd
      by_cases e0 : a₀ = d; · rw [e1, e0]
      · rw [Nat.mod_eq_of_lt (by omega : a₀ < d)] at hmd; omega
    · by_cases e0 : a₀ = d
      · rw [e0, Nat.mod_self, Nat.mod_eq_of_lt (by omega : a₁ < d)] at hmd; omega
      · rw [Nat.mod_eq_of_lt (by omega : a₁ < d), Nat.mod_eq_of_lt (by omega : a₀ < d)] at hmd
        exact hmd
  rw [hsum_K]; unfold primeCosetWeight; rw [dite_eq_left hlive, ha_eq]
  set q : ℝ := (2 : ℝ) ^ (-(s * (d : ℝ)))
  have hq_lt1 : q < 1 := by
    dsimp [q]; rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (inv_lt_one₀ (Real.rpow_pos_of_pos (by norm_num) _)).mpr
      (Real.one_lt_rpow (by norm_num) (mul_pos hs (by exact_mod_cast hd_pos)))
  have hrew : ∀ k : ℕ, (2 : ℝ) ^ (-(s * ((a₀ + k * d : ℕ) : ℝ))) =
      (2 : ℝ) ^ (-(s * (a₀ : ℝ))) * q ^ k := fun k => by
    dsimp [q]; rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(s * (d : ℝ)))) k,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; ring
  have hqK : q ^ K = (2 : ℝ) ^ (-(s * ((K * d : ℕ) : ℝ))) := by
    dsimp [q]; rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(s * (d : ℝ)))) K,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; push_cast; ring
  have hfac : (2 : ℝ) ^ (-(s * (a₀ : ℝ))) / (1 - q) =
      (2 : ℝ) ^ (s * ((d - a₀ : ℕ) : ℝ)) / ((2 : ℝ) ^ (s * (d : ℝ)) - 1) := by
    have h2d : (2 : ℝ) ^ (s * (d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have h2dm : (2 : ℝ) ^ (s * (d : ℝ)) - 1 ≠ 0 :=
      (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (mul_pos hs (by exact_mod_cast hd_pos)))).ne'
    have hmul : (2 : ℝ) ^ (s * (d : ℝ)) * (2 : ℝ) ^ (-(s * (a₀ : ℝ))) =
        (2 : ℝ) ^ (s * ((d - a₀ : ℕ) : ℝ)) := by
      dsimp only [d]; rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Nat.cast_sub ha0_m.2]; ring_nf
    rw [show q = ((2 : ℝ) ^ (s * (d : ℝ)))⁻¹ from Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) _]
    field_simp [h2d, h2dm]; linarith only [hmul]
  simp_rw [hrew, ← Finset.mul_sum]; rw [geom_sum_eq hq_lt1.ne, hqK]
  have h1q : (1 - (2 : ℝ) ^ (-(s * ((K * d : ℕ) : ℝ)))) * ((2 : ℝ) ^ (-(s * (a₀ : ℝ))) / (1 - q)) =
      (2 : ℝ) ^ (-(s * (a₀ : ℝ))) * (((2 : ℝ) ^ (-(s * ((K * d : ℕ) : ℝ))) - 1) / (q - 1)) := by
    field_simp [show q - 1 ≠ 0 by linarith, show 1 - q ≠ 0 by linarith]; ring
  rw [← h1q, hfac]

/-- **Exact `ord_p(2) ∣ A` Stationary-Weight Fidelity Dichotomy (`r = 1`).** -/
theorem primeTruncKirchhoffWeight_one_eq_full_iff {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {A : ℕ} (hA : 1 ≤ A) {s : ℝ} (hs : 0 < s) :
    (∀ y ∈ primeCoprimeClasses p 1,
      primeTruncKirchhoffWeight p 1 s A 1 y = primeKirchhoffWeight p 1 s 1 y) ↔
    twoPowOrder p hp hp2 ∣ A := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let u2 : (ZMod p)ˣ := ZMod.unitOfCoprime 2
    ((Nat.coprime_primes (by decide : Nat.Prime 2) hp).mpr hp2.symm)
  have hu2_val : (2 : ZMod p) = (u2 : ZMod p) := by simp [u2]
  let d : ℕ := twoPowOrder p hp hp2
  have hd_pos : 1 ≤ d := (two_zmod_unit_order_pos_dvd hp hp2).1
  have h2A_pos : 0 < 1 - (2 : ℝ) ^ (-(s * (A : ℝ))) := by
    have : (2 : ℝ) ^ (-(s * (A : ℝ))) < 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact (inv_lt_one₀ (Real.rpow_pos_of_pos (by norm_num) _)).mpr
        (Real.one_lt_rpow (by norm_num) (mul_pos hs (by exact_mod_cast hA)))
    linarith
  constructor
  · intro heq; by_contra hndvd
    have hrem : 1 ≤ A % d := by
      have : A % d ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0); omega
    let y1 : ℕ := (((u2⁻¹ : (ZMod p)ˣ) : ZMod p)).val
    have hy1_lt : y1 < p := ZMod.val_lt _
    have hy1_nd : y1 % p ≠ 0 := by
      rw [Nat.mod_eq_of_lt hy1_lt]
      exact fun h0 => Units.ne_zero (u2⁻¹ : (ZMod p)ˣ) (by
        have hc : (y1 : ZMod p) = 0 := by rw [h0]; simp
        rwa [ZMod.natCast_zmod_val] at hc)
    have hy1_mem : y1 ∈ primeCoprimeClasses p 1 :=
      mem_primeCoprimeClasses_iff.mpr ⟨by rwa [pow_one], hy1_nd⟩
    have hy1_hit : (2 : ZMod p) ^ 1 * (y1 : ZMod p) = 1 := by
      dsimp only [y1]
      rw [pow_one, ZMod.natCast_zmod_val, hu2_val, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hratio := primeTruncCosetWeight_ratio_eq_full hp hp2 A hs hy1_nd
      (Finset.mem_Icc.mpr ⟨le_rfl, hd_pos⟩) hy1_hit
    dsimp only at hratio; rw [ite_eq_left hrem] at hratio
    have hKd_gt : A < (A / d + 1) * d := by
      have hdm := Nat.div_add_mod A d; have hlt := Nat.mod_lt A hd_pos; nlinarith
    have hpow_lt : (2 : ℝ) ^ (-(s * (((A / d + 1) * d : ℕ) : ℝ))) < (2 : ℝ) ^ (-(s * (A : ℝ))) :=
      (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr (by
        have : (A : ℝ) < (((A / d + 1) * d : ℕ) : ℝ) := by exact_mod_cast hKd_gt
        nlinarith)
    have hcos_pos : 0 < primeCosetWeight p hp hp2 s y1 := by
      have hlive : y1 % p ≠ 0 ∧ ∃ a ∈ Finset.Icc 1 d, (2 : ZMod p) ^ a * (y1 : ZMod p) = 1 :=
        ⟨hy1_nd, 1, Finset.mem_Icc.mpr ⟨le_rfl, hd_pos⟩, hy1_hit⟩
      unfold primeCosetWeight; rw [dite_eq_left hlive]
      exact div_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (mul_pos hs (by exact_mod_cast hd_pos))))
    have hp1_pos : (0 : ℝ) < (p - 1 : ℝ) := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      linarith
    have hpref_pos : 0 < (p - 1 : ℝ) * ((2 : ℝ) ^ s - 1) :=
      mul_pos hp1_pos (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hs))
    have hgt : primeKirchhoffWeight p 1 s 1 y1 < primeTruncKirchhoffWeight p 1 s A 1 y1 := by
      rw [primeTruncKirchhoffWeight_one_pos_one hp hp2 A hs y1,
        primeKirchhoffWeight_one_pos_one hp hp2 hs y1, hratio]
      have hrat : 1 < (1 - (2 : ℝ) ^ (-(s * (((A / d + 1) * d : ℕ) : ℝ)))) /
          (1 - (2 : ℝ) ^ (-(s * (A : ℝ)))) := (one_lt_div h2A_pos).mpr (by linarith)
      have hrew : (p - 1 : ℝ) * ((2 : ℝ) ^ s - 1) / (1 - (2 : ℝ) ^ (-(s * (A : ℝ)))) *
          ((1 - (2 : ℝ) ^ (-(s * (((A / d + 1) * d : ℕ) : ℝ)))) * primeCosetWeight p hp hp2 s y1) =
          ((1 - (2 : ℝ) ^ (-(s * (((A / d + 1) * d : ℕ) : ℝ)))) /
            (1 - (2 : ℝ) ^ (-(s * (A : ℝ))))) *
          ((p - 1 : ℝ) * ((2 : ℝ) ^ s - 1) * primeCosetWeight p hp hp2 s y1) := by ring
      rw [hrew]; exact lt_mul_of_one_lt_left (mul_pos hpref_pos hcos_pos) hrat
    linarith [heq y1 hy1_mem]
  · intro hdvd y hy
    have hy_nd : y % p ≠ 0 := (mem_primeCoprimeClasses_iff.mp hy).2
    rw [primeTruncKirchhoffWeight_one_pos_one hp hp2 A hs y,
      primeKirchhoffWeight_one_pos_one hp hp2 hs y]
    by_cases hlive : ∃ a₀ ∈ Finset.Icc 1 d, (2 : ZMod p) ^ a₀ * (y : ZMod p) = 1
    · obtain ⟨a₀, ha₀, hhit⟩ := hlive
      have hratio := primeTruncCosetWeight_ratio_eq_full hp hp2 A hs hy_nd ha₀ hhit
      have hmod0 : A % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hnotle : ¬ (a₀ ≤ A % d) := by have := (Finset.mem_Icc.mp ha₀).1; omega
      dsimp only at hratio; rw [ite_eq_right hnotle, Nat.div_mul_cancel hdvd] at hratio
      rw [hratio]; field_simp [h2A_pos.ne']
    · have h1 : primeTruncCosetWeight p A s y = 0 := by
        unfold primeTruncCosetWeight; rw [ite_eq_left hy_nd]
        refine Finset.sum_eq_zero fun a ha => ite_eq_right fun hhit => hlive ?_
        have ha_ge : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        let a₀ := (a - 1) % d + 1
        refine ⟨a₀, Finset.mem_Icc.mpr ⟨by omega, by have := Nat.mod_lt (a - 1) hd_pos; omega⟩, ?_⟩
        have hpow : (u2 ^ a₀ : (ZMod p)ˣ) = u2 ^ a := pow_eq_pow_iff_modEq.mpr (by
          have hdm := Nat.div_add_mod (a - 1) d
          change a₀ % d = a % d
          conv_rhs => rw [show a = a₀ + ((a - 1) / d) * d by dsimp [a₀]; rw [Nat.mul_comm]; omega]
          exact (Nat.add_mul_mod_self_right _ _ _).symm)
        have : (2 : ZMod p) ^ a₀ = (2 : ZMod p) ^ a := by
          rw [hu2_val, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, hpow]
        rwa [this]
      have h2 : primeCosetWeight p hp hp2 s y = 0 := by
        unfold primeCosetWeight; rw [dite_eq_right (fun h => hlive h.2)]
      rw [h1, h2, mul_zero, mul_zero]

attribute [local irreducible] primeTruncKirchhoffOp primeKirchhoffOp in
/-- Concrete double dead-coset witnesses: `(p=3, A=1)`, `(p=5, A=2)`, and `(p=7, ∀ A ≥ 1)`. -/
theorem primeTruncKirchhoffWeight_concrete_dead_cosets {s : ℝ} (hs : 0 < s) :
    (0 < primeTruncKirchhoffWeight 3 1 s 1 1 2 ∧ primeTruncKirchhoffWeight 3 1 s 1 1 1 = 0) ∧
    ((∀ y ∈ ({3, 4} : Finset ℕ), 0 < primeTruncKirchhoffWeight 5 1 s 2 1 y) ∧
      (∀ y ∈ ({1, 2} : Finset ℕ), primeTruncKirchhoffWeight 5 1 s 2 1 y = 0)) ∧
    (∀ A : ℕ, 1 ≤ A → ∀ y ∈ ({3, 5, 6} : Finset ℕ), primeTruncKirchhoffWeight 7 1 s A 1 y = 0) := by
  have hzero_of_no_hit : ∀ {p A y : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hA : 1 ≤ A),
      y ∈ primeCoprimeClasses p 1 →
      (¬ ∃ a ∈ Finset.Icc 1 A, (2 : ZMod p) ^ a * (y : ZMod p) = 1) →
      primeTruncKirchhoffWeight p 1 s A 1 y = 0 := fun {_ A y} hp hp2 hA hy hno => by
    rw [primeTruncKirchhoffWeight_one_pos_one hp hp2 A hs y]
    unfold primeTruncCosetWeight; rw [ite_eq_left (mem_primeCoprimeClasses_iff.mp hy).2]
    rw [Finset.sum_eq_zero fun a ha => ite_eq_right fun hh => hno ⟨a, ha, hh⟩, mul_zero]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact (primeTruncKirchhoffWeight_one_pos_iff (by decide) (by decide) le_rfl hs
      (mem_primeCoprimeClasses_iff.mpr (by decide))).mpr ⟨1, by decide, by decide⟩
  · refine hzero_of_no_hit (by decide) (by decide) le_rfl
      (mem_primeCoprimeClasses_iff.mpr (by decide)) ?_
    rintro ⟨a, ha, heq⟩; have : a = 1 := by have := Finset.mem_Icc.mp ha; omega
    subst this; exact absurd heq (by decide)
  · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact (primeTruncKirchhoffWeight_one_pos_iff (by decide) (by decide) (by decide) hs
        (mem_primeCoprimeClasses_iff.mpr (by decide))).mpr ⟨1, by decide, by decide⟩
    · exact (primeTruncKirchhoffWeight_one_pos_iff (by decide) (by decide) (by decide) hs
        (mem_primeCoprimeClasses_iff.mpr (by decide))).mpr ⟨2, by decide, by decide⟩
  · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · refine hzero_of_no_hit (by decide) (by decide) (by decide)
        (mem_primeCoprimeClasses_iff.mpr (by decide)) ?_
      rintro ⟨a, ha, heq⟩
      have : a = 1 ∨ a = 2 := by have := Finset.mem_Icc.mp ha; omega
      rcases this with rfl | rfl <;> exact absurd heq (by decide)
    · refine hzero_of_no_hit (by decide) (by decide) (by decide)
        (mem_primeCoprimeClasses_iff.mpr (by decide)) ?_
      rintro ⟨a, ha, heq⟩
      have : a = 1 ∨ a = 2 := by have := Finset.mem_Icc.mp ha; omega
      rcases this with rfl | rfl <;> exact absurd heq (by decide)
  · intro A hA y hy
    have hmem : y ∈ primeCoprimeClasses 7 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> exact mem_primeCoprimeClasses_iff.mpr (by decide)
    refine hzero_of_no_hit (by decide) (by decide) hA hmem ?_
    rintro ⟨a, _, heq⟩
    have h2m : ∀ n : ℕ, (2 : ZMod 7) ^ n = 1 ∨ (2 : ZMod 7) ^ n = 2 ∨ (2 : ZMod 7) ^ n = 4 := fun n => by
      induction n with
      | zero => left; decide
      | succ k ih => rw [pow_succ]; rcases ih with h | h | h <;> rw [h] <;> decide
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> rcases h2m a with h | h | h <;> rw [h] at heq <;> exact absurd heq (by decide)

/-! ## 2. Principal Declaration `#627` (`0` Axioms, Honest Non-Closure) -/

/-- **Principal `#627` Bundle (`0` Axioms, `Side A` / `Side B`):**
Universal all-odd-prime `p ≥ 3`, all-`A ≥ 1`, all-`r ≥ 1`, all-`s > 0`, all-`p ∤ c` truncated
`0^A`-free Kirchhoff operator theory unifying `#625` and `#626`, exact `ord_p(2)` double dead-coset
and divisibility fidelity dichotomies, universal prime-subshift critical-exponent dichotomy, and
explicit `collatz_conjecture_closed = false`. -/
theorem general_prime_truncated_subshift_kirchhoff_nilpotency_dead_cosets_and_dichotomy_core :
    (∀ (p : ℕ), Nat.Prime p → p ≠ 2 → ∀ (A : ℕ) (s : ℝ), 0 < s →
      primeTruncKirchhoffEigenval p A s = (1 / (p : ℝ)) * ∑ a ∈ Finset.Icc 1 A, primeTruncStepWeight p s a ∧
      primeTruncKirchhoffEigenval p A 1 = 1 - (2 : ℝ) ^ (-(A : ℝ)) ∧
      primeTruncKirchhoffEigenval p A s < primeKirchhoffEigenval p s) ∧
    (∀ (p : ℕ) (s : ℝ), 0 < s →
      Tendsto (fun A : ℕ => primeTruncKirchhoffEigenval p A s) atTop (nhds (primeKirchhoffEigenval p s))) ∧
    (∀ (p : ℕ), Nat.Prime p → p ≠ 2 → ∀ (c : ℤ) (s : ℝ) (A r : ℕ),
      1 ≤ A → 0 < s → 1 ≤ r → c % (p : ℤ) ≠ 0 → ∀ (f : ℕ → ℝ) (y : ℕ),
        ((primeTruncKirchhoffOp p c s A r)^[r] f) y =
          (primeTruncKirchhoffEigenval p A s) ^ r *
            primeTruncKirchhoffWeight p c s A r y * primeCoprimeMean p r f ∧
        primeTruncKirchhoffOp p c s A r (primeTruncKirchhoffWeight p c s A r) y =
          primeTruncKirchhoffEigenval p A s * primeTruncKirchhoffWeight p c s A r y ∧
        primeTruncKirchhoffWeight p c s A r (mulModPrimePow p c r y) =
          primeTruncKirchhoffWeight p 1 s A r y) ∧
    (∀ (p : ℕ), Nat.Prime p → p ≠ 2 → ∀ (c : ℤ) (s : ℝ) (A r : ℕ),
      1 ≤ A → 0 < s → 1 ≤ r → c % (p : ℤ) ≠ 0 →
        primeCoprimeMean p r (primeTruncKirchhoffWeight p c s A r) = 1 ∧
        primeCoprimeMean p r (fun y => (primeTruncKirchhoffWeight p c s A r y) ^ 2) =
          primeCoprimeMean p 1 (fun y => (primeTruncKirchhoffWeight p c s A 1 y) ^ 2) +
            ∑ j ∈ Finset.Icc 2 r, primeCoprimeMean p j (fun y => (primeTruncTopDigitFluc p c s A j y) ^ 2)) ∧
    (∀ (p : ℕ), Nat.Prime p → p ≠ 2 → ∀ (c : ℤ) (s : ℝ) (A r : ℕ),
      0 < s → ∀ (f : ℕ → ℝ), (∀ x, 0 ≤ f x) → ∀ y : ℕ,
        primeTruncKirchhoffOp p c s A r f y ≤ primeKirchhoffOp p c s r f y) ∧
    (∀ (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) (A : ℕ) (s : ℝ), 1 ≤ A → 0 < s →
      (primeTruncLiveSupport p A).card = min A (twoPowOrder p hp hp2) ∧
      ((∀ y ∈ primeCoprimeClasses p 1, 0 < primeTruncKirchhoffWeight p 1 s A 1 y) ↔
        twoPowOrder p hp hp2 = p - 1 ∧ p - 1 ≤ A) ∧
      ((∀ y ∈ primeCoprimeClasses p 1,
          primeTruncKirchhoffWeight p 1 s A 1 y = primeKirchhoffWeight p 1 s 1 y) ↔
        twoPowOrder p hp hp2 ∣ A)) ∧
    ((∀ (p : ℕ), Nat.Prime p → p ≠ 2 → ∀ A : ℕ, 1 ≤ A → A ≤ p →
        ∀ s : ℝ, 0 < s → s ≤ 1 → primeTruncKirchhoffEigenval p A s < 1) ∧
     (∀ (p : ℕ), Nat.Prime p → p ≠ 2 → ∀ A : ℕ, p + 1 ≤ A →
        ∃! sStar : ℝ, sStar ∈ Set.Ioo (0 : ℝ) 1 ∧ primeTruncKirchhoffEigenval p A sStar = 1 ∧
          (∀ s ∈ Set.Ioo (0 : ℝ) sStar, 1 < primeTruncKirchhoffEigenval p A s) ∧
          (∀ s ∈ Set.Ioc sStar 1, primeTruncKirchhoffEigenval p A s < 1)) ∧
     (1 < primeTruncKirchhoffEigenval 5 6 (1 / 4) ∧ primeTruncKirchhoffEigenval 5 6 (1 / 3) < 1)) ∧
    (∀ s : ℝ, 0 < s →
      (0 < primeTruncKirchhoffWeight 3 1 s 1 1 2 ∧ primeTruncKirchhoffWeight 3 1 s 1 1 1 = 0) ∧
      ((∀ y ∈ ({3, 4} : Finset ℕ), 0 < primeTruncKirchhoffWeight 5 1 s 2 1 y) ∧
        (∀ y ∈ ({1, 2} : Finset ℕ), primeTruncKirchhoffWeight 5 1 s 2 1 y = 0)) ∧
      (∀ A : ℕ, 1 ≤ A → ∀ y ∈ ({3, 5, 6} : Finset ℕ), primeTruncKirchhoffWeight 7 1 s A 1 y = 0)) ∧
    ((∀ ε : ℝ, 0 < ε → ε < 1 → ∃ A₀ : ℕ, 4 ≤ A₀ ∧ ∀ A : ℕ, A₀ ≤ A →
        ∀ sStar ∈ Set.Ioo (0 : ℝ) 1, primeTruncKirchhoffEigenval 3 A sStar = 1 → 1 - ε < sStar) ∧
     (∀ p : ℕ, Nat.Prime p → 5 ≤ p →
        ∃ sInf : ℝ, sInf ∈ Set.Ioo (0 : ℝ) 1 ∧ primeKirchhoffEigenval p sInf = 1 ∧
          (∀ A : ℕ, p + 1 ≤ A → ∀ sStar ∈ Set.Ioo (0 : ℝ) 1,
            primeTruncKirchhoffEigenval p A sStar = 1 → sStar < sInf) ∧
          (∀ ε : ℝ, 0 < ε → ε < sInf → ∃ A₀ : ℕ, p + 1 ≤ A₀ ∧ ∀ A : ℕ, A₀ ≤ A →
            ∀ sStar ∈ Set.Ioo (0 : ℝ) 1, primeTruncKirchhoffEigenval p A sStar = 1 →
              sInf - ε < sStar ∧ sStar < sInf))) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun _ hp _ A _ hs => ⟨primeTruncKirchhoffEigenval_eq_sum hp.pos A hs,
      primeTruncKirchhoffEigenval_at_one _ A, primeTruncKirchhoffEigenval_lt_full hp.pos A hs⟩,
   fun p _ hs => tendsto_primeTruncKirchhoffEigenval p hs,
   fun _ hp hp2 _ _ _ _ hA hs hr hc f y =>
     ⟨primeTruncKirchhoffOp_iterate_r_eq_rank_one hp hp2 hA hs hc hr f y,
      primeTruncKirchhoffWeight_fixed hp hp2 hA hs hr hc y,
      primeTruncKirchhoffWeight_odd_c_conjugacy hp hr hc y⟩,
   fun _ hp hp2 _ _ _ _ hA hs hr hc =>
     ⟨primeCoprimeMean_primeTruncKirchhoffWeight hp hp2 hA hs hr hc,
      primeTruncKirchhoffWeight_l2_pythagoras hp hp2 hA hs hc hr⟩,
   fun _ hp hp2 _ _ _ _ hs _ hf y => primeTruncKirchhoffOp_le_full hp hp2 hs hf y,
   fun _ hp hp2 A _ hA hs =>
     ⟨primeTruncKirchhoffWeight_one_support_card hp hp2 A,
      primeTruncKirchhoffWeight_one_all_pos_iff hp hp2 hA hs,
      primeTruncKirchhoffWeight_one_eq_full_iff hp hp2 hA hs⟩,
   ⟨fun _ hp hp2 _ hA1 hAp _ hs0 hs1 =>
      primeTruncKirchhoffEigenval_subcritical_le_prime hp hp2 hA1 hAp hs0 hs1,
    fun _ hp hp2 _ hA => primeTruncKirchhoffEigenval_unique_root_gt_prime hp hp2 hA,
    primeTruncKirchhoffEigenval_five_six_bracket⟩,
   fun _ hs => primeTruncKirchhoffWeight_concrete_dead_cosets hs,
   primeTruncKirchhoffEigenval_asymptotic_limit_dichotomy,
   ⟨false, rfl⟩⟩

end CollatzAnalytic.GeneralPrimeTruncatedSubshiftKirchhoffCore

-- APAF Bioinformatics | GeneralPrimeTruncatedSubshiftKirchhoffCore.lean | Approved | 2026-12-23
