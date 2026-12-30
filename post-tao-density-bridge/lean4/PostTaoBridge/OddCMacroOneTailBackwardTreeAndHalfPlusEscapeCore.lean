/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PostTaoBridge.TwoThreeAdicResonanceDecoupling
import PostTaoBridge.OddCHalvingTupleTransferBase
import PostTaoBridge.OddCCeilingAndEscapeBridgeBase
import PostTaoBridge.OddCCeilingAndEscapeBridgeCore
import PostTaoBridge.OddCAboveMinBackwardTreeBase
import PostTaoBridge.OddCEntryAtomPowAndDirichletCeilingCore
import PostTaoBridge.OddCMacroOneTailBackwardTreeCert

/-!
# Odd-`c` Macro-Step `(a, 1^k)` Backward Tree & Unconditional `5/9` Escape (`PT #309`)

Zero-`PT #298`, zero-legacy-hub structural milestone extending `PT #308` past both the `a ≥ 2`
Perron-Frobenius ceiling (`0.492658`) and `1/2`: closed-form macro-step `(a, 1^k)` chain (`u > 4c`,
`k ∈ {0, 1, 2}`), exact `c`-independence mod `729`, pairwise-disjoint `strictAboveTreeC` subtrees,
unconditional `OddCEntryAtomPow c (5/9) 20000 1` (`K_pos = 2200` for `b > 4c`), multi-orbit `5/9`
escape, escaping-orbit count cap, and principal declaration `#309`
(`collatz_conjecture_closed = false`). Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`.
-/

namespace PostTaoBridge.OddCMacroOneTailBackwardTreeAndHalfPlusEscapeCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCCeilingAndEscapeBridgeBase
open PostTaoBridge.OddCCeilingAndEscapeBridgeCore
open PostTaoBridge.OddCAboveMinBackwardTreeBase
open PostTaoBridge.OddCEntryAtomPowAndDirichletCeilingCore
open PostTaoBridge.OddCMacroOneTailBackwardTreeCert

/-! ## 1. Modular Inversion & Normalised States Mod `27` / `729` -/

private lemma exists_inv_mod_pow3 {c : ℕ} (hc3 : c % 3 ≠ 0) (m : ℕ) :
    ∃ inv : ℕ, inv < 3 ^ m ∧ (inv * c) % 3 ^ m = 1 % 3 ^ m := by
  have hcop : Nat.Coprime c (3 ^ m) :=
    ((Nat.prime_three.coprime_iff_not_dvd.mpr fun hd => hc3 (Nat.mod_eq_zero_of_dvd hd)).symm).pow_right m
  have : NeZero (3 ^ m) := ⟨by positivity⟩
  let u : ZMod (3 ^ m) := (c : ZMod (3 ^ m))
  have hmul_z : ((u⁻¹).val : ZMod (3 ^ m)) * (c : ZMod (3 ^ m)) = 1 := by
    rw [ZMod.natCast_zmod_val, mul_comm]
    exact ZMod.mul_inv_of_unit u ((ZMod.isUnit_iff_coprime c (3 ^ m)).mpr hcop)
  have hval := congrArg ZMod.val hmul_z
  rw [ZMod.val_mul, ZMod.val_natCast, ZMod.val_natCast,
    show (1 : ZMod (3 ^ m)).val = 1 % 3 ^ m by rw [← Nat.cast_one, ZMod.val_natCast]] at hval
  exact ⟨(u⁻¹).val, ZMod.val_lt _, by rwa [← Nat.mul_mod] at hval⟩

/-- Normalised mod-`729` lift `u729 < 729` with `3 ∤ u729` and `(u729 * c) % 729 = u % 729`. -/
lemma exists_norm_lift729 {c u : ℕ} (hc3 : c % 3 ≠ 0) (hu3 : u % 3 ≠ 0) :
    ∃ u729 : ℕ, u729 < 729 ∧ u729 % 3 ≠ 0 ∧ (u729 * c) % 729 = u % 729 := by
  obtain ⟨inv, _, hinv⟩ := exists_inv_mod_pow3 hc3 6
  have hinv' : (inv * c) % 729 = 1 := by simpa using hinv
  let u729 := (u * inv) % 729
  have h1 : (u729 * c) % 729 = u % 729 := by
    calc (u * inv % 729 * c) % 729 = (u * inv * c) % 729 := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (u * ((inv * c) % 729)) % 729 := by rw [mul_assoc, Nat.mul_mod_mod]
      _ = u % 729 := by rw [hinv', mul_one]
  refine ⟨u729, Nat.mod_lt _ (by decide), fun hdiv => ?_, h1⟩
  have h3 : (u729 * c) % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hdiv) c)
  have hm3 := congrArg (· % 3) h1
  simp only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 729)] at hm3
  exact hu3 (hm3 ▸ h3)

/-- Canonical mod-`27` state `s < 27` with `(s * c) % 27 = u % 27` (for `3 ∤ c`). -/
noncomputable def normState27 (c u : ℕ) : ℕ :=
  if h : ∃ s < 27, (s * c) % 27 = u % 27 then Classical.choose h else 0

lemma normState27_spec {c u : ℕ} (hc3 : c % 3 ≠ 0) (hu3 : u % 3 ≠ 0) :
    normState27 c u < 27 ∧ normState27 c u % 3 ≠ 0 ∧ (normState27 c u * c) % 27 = u % 27 := by
  obtain ⟨u729, _, _, hu729⟩ := exists_norm_lift729 hc3 hu3
  have hex : ∃ s < 27, (s * c) % 27 = u % 27 := ⟨u729 % 27, Nat.mod_lt _ (by decide), by
    have hm := congrArg (· % 27) hu729
    rw [Nat.mod_mod_of_dvd _ (by decide : 27 ∣ 729), Nat.mod_mod_of_dvd _ (by decide : 27 ∣ 729)] at hm
    rwa [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]⟩
  have hspec := Classical.choose_spec hex
  rw [show normState27 c u = Classical.choose hex by unfold normState27; exact dite_eq_left hex]
  refine ⟨hspec.1, fun hdiv => ?_, hspec.2⟩
  have h3 : (Classical.choose hex * c) % 3 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hdiv) c)
  have hm3 := congrArg (· % 3) hspec.2
  simp only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 27)] at hm3
  exact hu3 (hm3 ▸ h3)

lemma normState27_eq_of_mul_mod27 {c u s : ℕ} (hc3 : c % 3 ≠ 0) (hu3 : u % 3 ≠ 0)
    (hs : s < 27) (hmod : (s * c) % 27 = u % 27) : normState27 c u = s := by
  have ⟨hlt, _, hsp⟩ := normState27_spec hc3 hu3
  have h1z : ((normState27 c u : ℤ) * (c : ℤ)) % 27 = ((s : ℤ) * (c : ℤ)) % 27 := by
    exact_mod_cast hsp.trans hmod.symm
  have hdvd : (27 : ℤ) ∣ ((normState27 c u : ℤ) - (s : ℤ)) * (c : ℤ) :=
    Int.dvd_of_emod_eq_zero (by rw [sub_mul, Int.sub_emod, h1z, sub_self, Int.zero_emod])
  have hcop : IsCoprime (27 : ℤ) (c : ℤ) := by
    have h3 : Nat.Coprime 3 c := Nat.prime_three.coprime_iff_not_dvd.mpr fun hd => hc3 (Nat.mod_eq_zero_of_dvd hd)
    exact_mod_cast (by simpa using h3.pow_left 3 : Nat.Coprime 27 c)
  have hd27 := hcop.dvd_of_dvd_mul_right hdvd
  omega

/-! ## 2. Macro-Step `(a, 1^k)` Arithmetic, Closed Form, & Exact `c`-Independence -/

/-- Exact backward macro-step chain: `w_0 = (2^a u - c) / 3`, `w_{j+1} = (2 w_j - c) / 3`. -/
def macroNodeC (c u a : ℕ) : ℕ → ℕ
  | 0 => (2 ^ a * u - c) / 3
  | j + 1 => (2 * macroNodeC c u a j - c) / 3

/-- Return-type bundle recording exact algebraic and dynamic invariants of a macro-step `(a, k)`. -/
structure MacroStepProps (c u u729 a k : ℕ) : Prop where
  pow_gt : 3 ^ (k + 1) < 2 ^ (a + k)
  zero_eq : 3 * macroNodeC c u a 0 + c = 2 ^ a * u
  gt_parent : u < macroNodeC c u a k
  closed_form : 3 ^ (k + 1) * macroNodeC c u a k + (3 ^ (k + 1) - 2 ^ (k + 1)) * c = 2 ^ (a + k) * u
  odd_wk : macroNodeC c u a k % 2 = 1
  nd3_wk : macroNodeC c u a k % 3 ≠ 0
  reach_u : Nat.iterate (syrOddStepC c) (k + 1) (macroNodeC c u a k) = u
  chain : ∀ t ≤ k, Nat.iterate (syrOddStepC c) t (macroNodeC c u a k) = macroNodeC c u a (k - t) ∧
    u < macroNodeC c u a (k - t)
  dec : ∀ j < k, macroNodeC c u a (j + 1) < macroNodeC c u a j
  state_eq : normState27 c (macroNodeC c u a k) = macroNodeNorm u729 a k % 27

private lemma syrOddStepC_of_pow2 {c y a x : ℕ} (hy : 1 ≤ y) (hx_odd : x % 2 = 1)
    (_hx_pos : 1 ≤ x) (h : 3 * y + c = 2 ^ a * x) : syrOddStepC c y = x := by
  have hv_zero : v2 x = 0 := by
    by_contra hne
    have h2x : 2 ∣ x := dvd_trans (dvd_pow_self 2 hne) (two_pow_v2_dvd (by omega)); omega
  have hv_eq : ∀ k, v2 (2 ^ k * x) = k := fun k => by
    induction k with
    | zero => simpa using hv_zero
    | succ k ih => rw [pow_succ', mul_assoc, v2_two_mul (Nat.mul_pos (Nat.two_pow_pos k) (by omega)), ih]; omega
  unfold syrOddStepC
  simp only [show y ≠ 0 by omega, ↓reduceIte, h, hv_eq a, Nat.mul_div_cancel_left _ (Nat.two_pow_pos a)]

private lemma single_backward_step_mod {c x q m a : ℕ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (hx_odd : x % 2 = 1) (hx3 : x % 3 ≠ 0)
    (_hx_pos : 1 ≤ x) (ha : 1 ≤ a) (hlt_sub : c < 2 ^ a * x) (hm : 1 ≤ m)
    (hcong : (q * c) % 3 ^ (m + 1) = x % 3 ^ (m + 1))
    (hdvd3 : (2 ^ a * q - 1) % 3 = 0) (hnd3 : ((2 ^ a * q - 1) / 3) % 3 ≠ 0) :
    3 * ((2 ^ a * x - c) / 3) + c = 2 ^ a * x ∧ ((2 ^ a * x - c) / 3) % 2 = 1 ∧
      ((2 ^ a * x - c) / 3) % 3 ≠ 0 ∧ syrOddStepC c ((2 ^ a * x - c) / 3) = x ∧
      (((2 ^ a * q - 1) / 3) * c) % 3 ^ m = ((2 ^ a * x - c) / 3) % 3 ^ m := by
  have h3dvd_pow : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (by omega)
  have hq_pos : 1 ≤ q := by
    by_contra h0; rw [show q = 0 by omega, zero_mul, Nat.zero_mod] at hcong
    have hm3 := congrArg (· % 3) hcong
    rw [Nat.zero_mod, Nat.mod_mod_of_dvd _ h3dvd_pow] at hm3; exact hx3 hm3.symm
  have h2aq : 1 ≤ 2 ^ a * q := Nat.mul_pos (Nat.two_pow_pos a) hq_pos
  have hcong_diff : (2 ^ a * x - c) % 3 ^ (m + 1) = ((2 ^ a * q - 1) * c) % 3 ^ (m + 1) := by
    have hmul : (2 ^ a * x) % 3 ^ (m + 1) = (2 ^ a * q * c) % 3 ^ (m + 1) := by
      calc (2 ^ a * x) % 3 ^ (m + 1) = (2 ^ a * (x % 3 ^ (m + 1))) % 3 ^ (m + 1) := by rw [Nat.mul_mod_mod]
        _ = (2 ^ a * q * c) % 3 ^ (m + 1) := by rw [← hcong, Nat.mul_mod_mod, mul_assoc]
    have hm_z : ((2 ^ a * x : ℕ) : ℤ) % ((3 ^ (m + 1) : ℕ) : ℤ) =
        ((2 ^ a * q * c : ℕ) : ℤ) % ((3 ^ (m + 1) : ℕ) : ℤ) := by exact_mod_cast hmul
    have hz : ((2 ^ a * x - c : ℕ) : ℤ) % ((3 ^ (m + 1) : ℕ) : ℤ) =
        (((2 ^ a * q - 1) * c : ℕ) : ℤ) % ((3 ^ (m + 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sub hlt_sub.le, Nat.cast_mul (2 ^ a * q - 1) c, Nat.cast_sub h2aq, Nat.cast_one, sub_mul, one_mul,
        show ((2 ^ a * q : ℕ) : ℤ) * (c : ℤ) = ((2 ^ a * q * c : ℕ) : ℤ) by push_cast; rfl,
        Int.sub_emod, hm_z, ← Int.sub_emod]
    exact_mod_cast hz
  set q' := (2 ^ a * q - 1) / 3
  have hq'_mul : 3 * q' = 2 ^ a * q - 1 := by omega
  have h3dvd : 3 ∣ 2 ^ a * x - c := Nat.dvd_of_mod_eq_zero (by
    have hm3 := congrArg (· % 3) hcong_diff
    simp only [Nat.mod_mod_of_dvd _ h3dvd_pow] at hm3
    rw [hm3, ← hq'_mul, mul_assoc]; exact Nat.mul_mod_right 3 _)
  set y := (2 ^ a * x - c) / 3
  have h3y : 3 * y = 2 ^ a * x - c := Nat.mul_div_cancel' h3dvd
  have h3y_add : 3 * y + c = 2 ^ a * x := by omega
  have hy_odd : y % 2 = 1 := by
    have : (2 ^ a * x) % 2 = 0 := by
      rw [Nat.mul_mod, Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega)), zero_mul, Nat.zero_mod]
    omega
  have hy_mod : (q' * c) % 3 ^ m = y % 3 ^ m := by
    have h1z : ((3 * y : ℕ) : ℤ) % ((3 ^ (m + 1) : ℕ) : ℤ) =
        ((3 * (q' * c) : ℕ) : ℤ) % ((3 ^ (m + 1) : ℕ) : ℤ) := by
      exact_mod_cast (by rw [h3y, hcong_diff, ← hq'_mul, mul_assoc] : (3 * y) % 3 ^ (m + 1) = (3 * (q' * c)) % 3 ^ (m + 1))
    obtain ⟨t, ht⟩ : ((3 ^ (m + 1) : ℕ) : ℤ) ∣ 3 * ((y : ℤ) - ((q' * c : ℕ) : ℤ)) :=
      Int.dvd_of_emod_eq_zero (by
        rw [show 3 * ((y : ℤ) - ((q' * c : ℕ) : ℤ)) = ((3 * y : ℕ) : ℤ) - ((3 * (q' * c) : ℕ) : ℤ) by push_cast; ring,
          Int.sub_emod, h1z, sub_self, Int.zero_emod])
    have hdm : ((3 ^ m : ℕ) : ℤ) ∣ (y : ℤ) - ((q' * c : ℕ) : ℤ) :=
      ⟨t, by rw [show ((3 ^ (m + 1) : ℕ) : ℤ) = 3 * ((3 ^ m : ℕ) : ℤ) by push_cast [pow_succ']; rfl] at ht; linarith⟩
    obtain ⟨t', ht'⟩ := hdm
    have hmodz : (y : ℤ) % ((3 ^ m : ℕ) : ℤ) = ((q' * c : ℕ) : ℤ) % ((3 ^ m : ℕ) : ℤ) := by
      rw [show (y : ℤ) = ((q' * c : ℕ) : ℤ) + ((3 ^ m : ℕ) : ℤ) * t' by linarith, Int.add_mul_emod_self_left]
    exact (by exact_mod_cast hmodz : y % 3 ^ m = (q' * c) % 3 ^ m).symm
  have hy3 : y % 3 ≠ 0 := fun hdiv => by
    have h3_m : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
    have hm3 := congrArg (· % 3) hy_mod
    rw [Nat.mod_mod_of_dvd _ h3_m, Nat.mod_mod_of_dvd _ h3_m, hdiv] at hm3
    rcases Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hm3) with h3q | h3c
    · exact hnd3 (Nat.mod_eq_zero_of_dvd h3q)
    · exact hc3 (Nat.mod_eq_zero_of_dvd h3c)
  exact ⟨h3y_add, hy_odd, hy3, syrOddStepC_of_pow2 (by omega) hx_odd _hx_pos h3y_add, hy_mod⟩

private lemma mod27_of_mod_pow3 {q c w m : ℕ} (hc3 : c % 3 ≠ 0) (hw3 : w % 3 ≠ 0)
    (hm : 3 ≤ m) (h : (q * c) % 3 ^ m = w % 3 ^ m) : normState27 c w = q % 27 := by
  refine normState27_eq_of_mul_mod27 hc3 hw3 (Nat.mod_lt _ (by decide)) ?_
  have hdvd : 27 ∣ 3 ^ m := by simpa using Nat.pow_dvd_pow 3 hm
  have hm27 := congrArg (· % 27) h
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd] at hm27
  rwa [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private lemma gt_of_closed_form {d s w c u : ℕ} (hcu4 : 4 * c < u) (hgt : 3 ^ d < 2 ^ s)
    (hco : 3 ^ d - 2 ^ d ≤ 4 * (2 ^ s - 3 ^ d))
    (hcf : 3 ^ d * w + (3 ^ d - 2 ^ d) * c = 2 ^ s * u) : u < w := by
  have hsub : (3 ^ d - 2 ^ d) * c < (2 ^ s - 3 ^ d) * u :=
    calc (3 ^ d - 2 ^ d) * c ≤ 4 * (2 ^ s - 3 ^ d) * c := Nat.mul_le_mul_right c hco
      _ = (2 ^ s - 3 ^ d) * (4 * c) := by ring
      _ < (2 ^ s - 3 ^ d) * u := Nat.mul_lt_mul_of_pos_left hcu4 (by omega)
  have hsp : 2 ^ s * u = 3 ^ d * u + (2 ^ s - 3 ^ d) * u := by rw [← add_mul, Nat.add_sub_of_le hgt.le]
  exact Nat.lt_of_mul_lt_mul_left (show 3 ^ d * u < 3 ^ d * w by omega)

/-- Full verified properties of any valid macro-step `(a, k)` (`k ∈ {0, 1, 2}`, `a ∈ [2, 18]`)
    starting from odd `u > 4c` with `3 ∤ u`. -/
lemma macroNodeC_props {c u u729 a k : ℕ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (hc_pos : 1 ≤ c)
    (hu_odd : u % 2 = 1) (hu3 : u % 3 ≠ 0) (hcu4 : 4 * c < u)
    (hu729_eq : (u729 * c) % 729 = u % 729)
    (ha2 : 2 ≤ a) (ha18 : a ≤ 18) (hk2 : k ≤ 2)
    (hvalid : certMacroValid u729 a k = true) : MacroStepProps c u u729 a k := by
  have h2a_ge4 : 4 ≤ 2 ^ a := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) ha2)
  have hd0_and_q0 : (2 ^ a * u729 - 1) % 3 = 0 ∧ ((2 ^ a * u729 - 1) / 3) % 3 ≠ 0 := by
    interval_cases k <;> simp only [certMacroValid, certPow2_eq, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hvalid
    · exact hvalid.1
    · exact hvalid.1.1
    · exact hvalid.1.1.1
  have hp0 : 3 * macroNodeC c u a 0 + c = 2 ^ a * u ∧ macroNodeC c u a 0 % 2 = 1 ∧
      macroNodeC c u a 0 % 3 ≠ 0 ∧ syrOddStepC c (macroNodeC c u a 0) = u ∧
      (macroNodeNorm u729 a 0 * c) % 3 ^ 5 = macroNodeC c u a 0 % 3 ^ 5 := by
    simpa [macroNodeC, macroNodeNorm, certPow2_eq] using
      single_backward_step_mod hc_odd hc3 hu_odd hu3 (by omega) (by omega) (by nlinarith)
        (by decide : 1 ≤ 5) (by simpa using hu729_eq) hd0_and_q0.1 hd0_and_q0.2
  have hw0_gt : u < macroNodeC c u a 0 := by nlinarith [hp0.1]
  interval_cases k
  · simp only [certMacroValid, certPow2_eq, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    exact ⟨hvalid.2, hp0.1, hw0_gt, by simpa using hp0.1, hp0.2.1, hp0.2.2.1, by simpa using hp0.2.2.2.1,
      fun t ht => by interval_cases t; exact ⟨rfl, hw0_gt⟩, fun _ hj => (Nat.not_lt_zero _ hj).elim,
      mod27_of_mod_pow3 hc3 hp0.2.2.1 (by decide) hp0.2.2.2.2⟩
  · simp only [certMacroValid, certPow2_eq, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hvalid
    have hp1 : 3 * macroNodeC c u a 1 + c = 2 * macroNodeC c u a 0 ∧ macroNodeC c u a 1 % 2 = 1 ∧
        macroNodeC c u a 1 % 3 ≠ 0 ∧ syrOddStepC c (macroNodeC c u a 1) = macroNodeC c u a 0 ∧
        (macroNodeNorm u729 a 1 * c) % 3 ^ 4 = macroNodeC c u a 1 % 3 ^ 4 := by
      simpa [macroNodeC, macroNodeNorm, certPow2_eq, pow_one] using
        single_backward_step_mod hc_odd hc3 hp0.2.1 hp0.2.2.1 (by omega) (by decide : 1 ≤ 1)
          (by omega : c < 2 ^ 1 * macroNodeC c u a 0) (by decide : 1 ≤ 4) hp0.2.2.2.2
          (by simpa [macroNodeNorm, certPow2_eq, pow_one] using hvalid.1.2.1)
          (by simpa [macroNodeNorm, certPow2_eq, pow_one] using hvalid.1.2.2)
    have hcf : 3 ^ 2 * macroNodeC c u a 1 + (3 ^ 2 - 2 ^ 2) * c = 2 ^ (a + 1) * u := by
      have : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ']
      rw [this]; norm_num; linarith [hp0.1, hp1.1]
    have hw1_gt := gt_of_closed_form hcu4 hvalid.2 (macro_wk_gt_u_coeff ha2 ha18 (by decide : 1 ≤ 2) hvalid.2) hcf
    refine ⟨hvalid.2, hp0.1, hw1_gt, hcf, hp1.2.1, hp1.2.2.1,
      by show syrOddStepC c (syrOddStepC c (macroNodeC c u a 1)) = u; rw [hp1.2.2.2.1, hp0.2.2.2.1],
      fun t ht => by interval_cases t; exact ⟨rfl, hw1_gt⟩; exact ⟨by simpa using hp1.2.2.2.1, hw0_gt⟩,
      fun j hj => by interval_cases j; show macroNodeC c u a 1 < macroNodeC c u a 0; omega,
      mod27_of_mod_pow3 hc3 hp1.2.2.1 (by decide) hp1.2.2.2.2⟩
  · simp only [certMacroValid, certPow2_eq, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hvalid
    have hp1 : 3 * macroNodeC c u a 1 + c = 2 * macroNodeC c u a 0 ∧ macroNodeC c u a 1 % 2 = 1 ∧
        macroNodeC c u a 1 % 3 ≠ 0 ∧ syrOddStepC c (macroNodeC c u a 1) = macroNodeC c u a 0 ∧
        (macroNodeNorm u729 a 1 * c) % 3 ^ 4 = macroNodeC c u a 1 % 3 ^ 4 := by
      simpa [macroNodeC, macroNodeNorm, certPow2_eq, pow_one] using
        single_backward_step_mod hc_odd hc3 hp0.2.1 hp0.2.2.1 (by omega) (by decide : 1 ≤ 1)
          (by omega : c < 2 ^ 1 * macroNodeC c u a 0) (by decide : 1 ≤ 4) hp0.2.2.2.2
          (by simpa [macroNodeNorm, certPow2_eq, pow_one] using hvalid.1.1.2.1)
          (by simpa [macroNodeNorm, certPow2_eq, pow_one] using hvalid.1.1.2.2)
    have hw1_gt_c : c < macroNodeC c u a 1 := by omega
    have hp2 : 3 * macroNodeC c u a 2 + c = 2 * macroNodeC c u a 1 ∧ macroNodeC c u a 2 % 2 = 1 ∧
        macroNodeC c u a 2 % 3 ≠ 0 ∧ syrOddStepC c (macroNodeC c u a 2) = macroNodeC c u a 1 ∧
        (macroNodeNorm u729 a 2 * c) % 3 ^ 3 = macroNodeC c u a 2 % 3 ^ 3 := by
      simpa [macroNodeC, macroNodeNorm, certPow2_eq, pow_one] using
        single_backward_step_mod hc_odd hc3 hp1.2.1 hp1.2.2.1 (by omega) (by decide : 1 ≤ 1)
          (by omega : c < 2 ^ 1 * macroNodeC c u a 1) (by decide : 1 ≤ 3) hp1.2.2.2.2
          (by simpa [macroNodeNorm, certPow2_eq, pow_one] using hvalid.1.2.1)
          (by simpa [macroNodeNorm, certPow2_eq, pow_one] using hvalid.1.2.2)
    have hcf : 3 ^ 3 * macroNodeC c u a 2 + (3 ^ 3 - 2 ^ 3) * c = 2 ^ (a + 2) * u := by
      have : 2 ^ (a + 2) = 4 * 2 ^ a := by rw [pow_add]; ring
      rw [this]; norm_num; linarith [hp0.1, hp1.1, hp2.1]
    have hw2_gt := gt_of_closed_form hcu4 hvalid.2 (macro_wk_gt_u_coeff ha2 ha18 (by decide : 2 ≤ 2) hvalid.2) hcf
    refine ⟨hvalid.2, hp0.1, hw2_gt, hcf, hp2.2.1, hp2.2.2.1,
      by show syrOddStepC c (syrOddStepC c (syrOddStepC c (macroNodeC c u a 2))) = u
         rw [hp2.2.2.2.1, hp1.2.2.2.1, hp0.2.2.2.1],
      fun t ht => by
        interval_cases t
        · exact ⟨rfl, hw2_gt⟩
        · exact ⟨by simpa using hp2.2.2.2.1, show u < macroNodeC c u a 1 by omega⟩
        · exact ⟨by show syrOddStepC c (syrOddStepC c (macroNodeC c u a 2)) = macroNodeC c u a 0
                    rw [hp2.2.2.2.1, hp1.2.2.2.1], hw0_gt⟩,
      fun j hj => by
        interval_cases j
        · show macroNodeC c u a 1 < macroNodeC c u a 0; omega
        · show macroNodeC c u a 2 < macroNodeC c u a 1; omega,
      mod27_of_mod_pow3 hc3 hp2.2.2.1 (by decide) hp2.2.2.2.2⟩

/-! ## 3. Macro-Step Inclusion & Exact Pairwise Disjointness -/

lemma reachesStrictlyAboveC_macro_step_up {c u w k z : ℕ}
    (hreach_u : Nat.iterate (syrOddStepC c) (k + 1) w = u)
    (hgt_chain : ∀ t ≤ k, u < Nat.iterate (syrOddStepC c) t w)
    (hr : ReachesStrictlyAboveC c w z) : ReachesStrictlyAboveC c u z := by
  obtain ⟨j, hj, hgt⟩ := hr
  refine ⟨j + (k + 1), by rw [add_comm, Function.iterate_add_apply, hj, hreach_u], fun i hi => ?_⟩
  by_cases h1 : i < j
  · exact lt_trans (by simpa using hgt_chain 0 (Nat.zero_le k)) (hgt i h1)
  · have hiter : Nat.iterate (syrOddStepC c) i z = Nat.iterate (syrOddStepC c) (i - j) w := by
      rw [← hj, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
    exact hiter ▸ hgt_chain (i - j) (by omega)

/-- Exact pairwise disjointness of distinct macro-step subtrees `(a₁, k₁) ≠ (a₂, k₂)`. -/
lemma reachesStrictlyAboveC_macro_disjoint {c u u729 a₁ k₁ a₂ k₂ z : ℕ} (hu_pos : 1 ≤ u)
    (hp₁ : MacroStepProps c u u729 a₁ k₁) (hp₂ : MacroStepProps c u u729 a₂ k₂)
    (hr₁ : ReachesStrictlyAboveC c (macroNodeC c u a₁ k₁) z)
    (hr₂ : ReachesStrictlyAboveC c (macroNodeC c u a₂ k₂) z) : a₁ = a₂ ∧ k₁ = k₂ := by
  obtain ⟨j₁, hj₁, hgt₁⟩ := hr₁; obtain ⟨j₂, hj₂, hgt₂⟩ := hr₂
  have hfirst : ∀ (a k j : ℕ), MacroStepProps c u u729 a k →
      Nat.iterate (syrOddStepC c) j z = macroNodeC c u a k →
      (∀ i < j, macroNodeC c u a k < Nat.iterate (syrOddStepC c) i z) →
      Nat.iterate (syrOddStepC c) (j + (k + 1)) z = u ∧
        ∀ i < j + (k + 1), u < Nat.iterate (syrOddStepC c) i z := fun a k j hp hj hg =>
    ⟨by rw [add_comm, Function.iterate_add_apply, hj, hp.reach_u], fun i hi => by
      by_cases h : i < j
      · exact lt_trans hp.gt_parent (hg i h)
      · have he : Nat.iterate (syrOddStepC c) i z =
            Nat.iterate (syrOddStepC c) (i - j) (macroNodeC c u a k) := by
          rw [← hj, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
        rw [he, (hp.chain (i - j) (by omega)).1]; exact (hp.chain (i - j) (by omega)).2⟩
  have hf₁ := hfirst a₁ k₁ j₁ hp₁ hj₁ hgt₁
  have hf₂ := hfirst a₂ k₂ j₂ hp₂ hj₂ hgt₂
  have hT_eq : j₁ + (k₁ + 1) = j₂ + (k₂ + 1) := by
    rcases lt_trichotomy (j₁ + (k₁ + 1)) (j₂ + (k₂ + 1)) with h | h | h
    · have := hf₂.2 _ h; rw [hf₁.1] at this; omega
    · exact h
    · have := hf₁.2 _ h; rw [hf₂.1] at this; omega
  have hjk : j₁ + k₁ = j₂ + k₂ := by omega
  have hw0_eq : macroNodeC c u a₁ 0 = macroNodeC c u a₂ 0 := by
    have h1 : Nat.iterate (syrOddStepC c) (j₁ + k₁) z = macroNodeC c u a₁ 0 := by
      rw [add_comm, Function.iterate_add_apply, hj₁, (hp₁.chain k₁ le_rfl).1, Nat.sub_self]
    have h2 : Nat.iterate (syrOddStepC c) (j₂ + k₂) z = macroNodeC c u a₂ 0 := by
      rw [add_comm, Function.iterate_add_apply, hj₂, (hp₂.chain k₂ le_rfl).1, Nat.sub_self]
    rw [← h1, hjk, h2]
  have ha_eq : a₁ = a₂ := Nat.pow_right_injective (by decide : 2 ≤ 2)
    (Nat.eq_of_mul_eq_mul_right hu_pos (hp₁.zero_eq.symm.trans (by rw [hw0_eq]; exact hp₂.zero_eq)))
  subst ha_eq
  have hstrict : ∀ m₁ m₂, m₁ < m₂ → (∀ j < m₂, macroNodeC c u a₁ (j + 1) < macroNodeC c u a₁ j) →
      macroNodeC c u a₁ m₂ < macroNodeC c u a₁ m₁ := fun m₁ m₂ hlt hd => by
    induction hlt with
    | refl => exact hd m₁ (Nat.lt_succ_self _)
    | @step m _ ih => exact lt_trans (hd m (Nat.lt_succ_self _)) (ih fun j hj => hd j (by omega))
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have := hgt₁ j₂ (by omega); rw [hj₂] at this; have := hstrict k₁ k₂ hlt hp₂.dec; omega
  · rfl
  · have := hgt₂ j₁ (by omega); rw [hj₁] at this; have := hstrict k₂ k₁ hgt hp₁.dec; omega

/-! ## 4. Strong Induction (`K_pos = 2200` for `b > 4c`), Root Escape (`K_pos = 20000`), & `5/9` Entry Atom -/

private def certMacroPairsFinset : Finset (ℕ × ℕ) :=
  certMacroAList.toFinset ×ˢ certMacroKList.toFinset

private lemma certMacroChildSum_eq_finset_sum (u729 : ℕ) :
    certMacroChildSum u729 =
      ∑ p ∈ certMacroPairsFinset.filter (fun p => certMacroValid u729 p.1 p.2 = true),
        certMacroWNum (p.2 + 1) (p.1 + p.2) * certMacroLam (macroNodeNorm u729 p.1 p.2 % 27) := by
  have h1 := certMacroChildSum_eq_pair_sum u729
  rw [h1, ← List.sum_toFinset _ (by decide : certMacroAList.Nodup)]
  have hprod : ∑ p ∈ certMacroPairsFinset, certMacroTerm u729 p.1 p.2 =
      ∑ a ∈ certMacroAList.toFinset, (certMacroTerm u729 a 0 + certMacroTerm u729 a 1 + certMacroTerm u729 a 2) := by
    unfold certMacroPairsFinset; rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show certMacroKList.toFinset = {0, 1, 2} by decide]; simp [add_assoc]
  rw [← hprod, Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ => by simp [certMacroTerm]

/-- Strong-induction strictly-above-bottom macro-tree lower bound for every odd `u > 4c`, `3 ∤ u`. -/
theorem aboveMin_macro_strict_tree_card_lb {c u N : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hc_pos : 1 ≤ c) (hu_odd : u % 2 = 1) (hu3 : u % 3 ≠ 0) (hcu4 : 4 * c < u) (hN : u ≤ N) :
    ((certMacroLam (normState27 c u) : ℝ) / (391 * 557)) * ((N : ℝ) / (u : ℝ)) ^ ((5 : ℝ) / 9) ≤
      ((strictAboveTreeC c u N).card : ℝ) := by
  suffices hmain : ∀ d u : ℕ, u % 2 = 1 → u % 3 ≠ 0 → 4 * c < u → u ≤ N → N - u = d →
      ((certMacroLam (normState27 c u) : ℝ) / (391 * 557)) * ((N : ℝ) / (u : ℝ)) ^ ((5 : ℝ) / 9) ≤
        ((strictAboveTreeC c u N).card : ℝ) from hmain (N - u) u hu_odd hu3 hcu4 hN rfl
  intro d; induction d using Nat.strongRecOn with
  | ind d ih =>
    intro u hu_odd hu3 hcu4 huN hd
    have hns := normState27_spec hc3 hu3
    have hlam_bd := certMacroLam_bounds hns.2.1 hns.1
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    by_cases hbase : 3 * N < 2 ^ 18 * u
    · have hcard1 : (1 : ℝ) ≤ ((strictAboveTreeC c u N).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨u, mem_strictAboveTreeC.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hu_odd, reachesStrictlyAboveC_self c u⟩⟩
      have hratio_le : (N : ℝ) / (u : ℝ) ≤ (2 : ℝ) ^ (18 : ℕ) / 3 := by
        rw [div_le_div_iff₀ hu_pos (by norm_num : (0 : ℝ) < 3)]
        linarith [show (3 * N : ℝ) ≤ (2 ^ 18 * u : ℝ) by exact_mod_cast hbase.le]
      have hpow_le := (Real.rpow_le_rpow (div_nonneg hN_pos.le hu_pos.le) hratio_le
        (by norm_num : (0 : ℝ) ≤ (5 : ℝ) / 9)).trans two_pow_18_div_3_rpow_le_557
      have hfac_le : (certMacroLam (normState27 c u) : ℝ) / (391 * 557) ≤ 1 / 557 := by
        linarith [show (certMacroLam (normState27 c u) : ℝ) ≤ 391 by exact_mod_cast hlam_bd.2]
      have hprod := (mul_le_mul hfac_le hpow_le (Real.rpow_nonneg (div_nonneg hN_pos.le hu_pos.le) _)
        (by norm_num)).trans (by norm_num : (1 : ℝ) / 557 * 557 ≤ 1)
      linarith
    · have hbig : 2 ^ 18 * u ≤ 3 * N := by omega
      obtain ⟨u729, hu729_lt, hu729_3, hu729_eq⟩ := exists_norm_lift729 hc3 hu3
      have hu729_mod27 : normState27 c u = u729 % 27 :=
        normState27_eq_of_mul_mod27 hc3 hu3 (Nat.mod_lt _ (by decide)) (by
          have hm := congrArg (· % 27) hu729_eq
          rw [Nat.mod_mod_of_dvd _ (by decide : 27 ∣ 729), Nat.mod_mod_of_dvd _ (by decide : 27 ∣ 729)] at hm
          rwa [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod])
      let P := certMacroPairsFinset.filter (fun p => certMacroValid u729 p.1 p.2 = true)
      let child : ℕ × ℕ → ℕ := fun p => macroNodeC c u p.1 p.2
      let sub : ℕ × ℕ → Finset ℕ := fun p => strictAboveTreeC c (child p) N
      have hP_bd : ∀ p ∈ P, 2 ≤ p.1 ∧ p.1 ≤ 18 ∧ p.2 ≤ 2 := fun p hp => by
        have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        have ha := List.mem_toFinset.mp hmem.1; have hk := List.mem_toFinset.mp hmem.2
        simp only [certMacroAList, List.mem_cons, List.not_mem_nil, or_false] at ha
        simp only [certMacroKList, List.mem_cons, List.not_mem_nil, or_false] at hk
        omega
      have hprops : ∀ p ∈ P, MacroStepProps c u u729 p.1 p.2 := fun p hp =>
        let ⟨ha2, ha18, hk2⟩ := hP_bd p hp
        macroNodeC_props hc_odd hc3 hc_pos hu_odd hu3 hcu4 hu729_eq ha2 ha18 hk2 (Finset.mem_filter.mp hp).2
      have hdisj : (P : Set (ℕ × ℕ)).PairwiseDisjoint sub := fun p₁ hp₁ p₂ hp₂ hne =>
        Finset.disjoint_left.mpr fun z hz₁ hz₂ =>
          hne (let heq := reachesStrictlyAboveC_macro_disjoint (by omega) (hprops p₁ hp₁) (hprops p₂ hp₂)
                (mem_strictAboveTreeC.mp hz₁).2.2 (mem_strictAboveTreeC.mp hz₂).2.2
               Prod.ext heq.1 heq.2)
      have hsub_all : P.biUnion sub ⊆ strictAboveTreeC c u N :=
        Finset.biUnion_subset.mpr fun p hp z hzp =>
          let hp' := hprops p hp; let hz' := mem_strictAboveTreeC.mp hzp
          mem_strictAboveTreeC.mpr ⟨hz'.1, hz'.2.1, reachesStrictlyAboveC_macro_step_up hp'.reach_u
            (fun t ht => by rw [(hp'.chain t ht).1]; exact (hp'.chain t ht).2) hz'.2.2⟩
      have hcard_ge : ∑ p ∈ P, ((sub p).card : ℝ) ≤ ((strictAboveTreeC c u N).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion hdisj).symm.le.trans (Finset.card_le_card hsub_all)
      have hchild_sum : ∀ p ∈ P,
          ((certMacroWNum (p.2 + 1) (p.1 + p.2) *
            certMacroLam (macroNodeNorm u729 p.1 p.2 % 27) : ℕ) : ℝ) /
            (10000 * (391 * 557)) * ((N : ℝ) / (u : ℝ)) ^ ((5 : ℝ) / 9) ≤ ((sub p).card : ℝ) := fun p hp => by
        have ⟨ha2, ha18, hk2⟩ := hP_bd p hp; have hp' := hprops p hp
        have hwk_le_2a : 3 ^ (p.2 + 1) * child p ≤ 2 ^ (p.1 + p.2) * u := by
          have := hp'.closed_form; dsimp only [child]; omega
        have hwk_le_N : child p ≤ N := Nat.le_of_mul_le_mul_left (show 3 ^ (p.2 + 1) * child p ≤ 3 ^ (p.2 + 1) * N from
          calc 3 ^ (p.2 + 1) * child p ≤ 2 ^ (p.1 + p.2) * u := hwk_le_2a
            _ = 2 ^ p.2 * (2 ^ p.1 * u) := by rw [pow_add]; ring
            _ ≤ 3 ^ p.2 * (2 ^ 18 * u) := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
                (Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide) ha18))
            _ ≤ 3 ^ p.2 * (3 * N) := Nat.mul_le_mul_left _ hbig
            _ = 3 ^ (p.2 + 1) * N := by rw [pow_succ]; ring) (by positivity)
        have hgt_p : u < child p := hp'.gt_parent
        have hih := ih (N - child p) (by omega) (child p) hp'.odd_wk hp'.nd3_wk (by omega) hwk_le_N rfl
        have hw_pos : (0 : ℝ) < (child p : ℝ) := by exact_mod_cast (show 0 < child p by omega)
        have hratio_ge : (3 : ℝ) ^ (p.2 + 1) / (2 : ℝ) ^ (p.1 + p.2) * ((N : ℝ) / (u : ℝ)) ≤ (N : ℝ) / (child p : ℝ) := by
          have hwr : (3 : ℝ) ^ (p.2 + 1) * (child p : ℝ) ≤ (2 : ℝ) ^ (p.1 + p.2) * (u : ℝ) := by exact_mod_cast hwk_le_2a
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hw_pos]; nlinarith [hN_pos.le]
        have hpow_ge : ((3 : ℝ) ^ (p.2 + 1) / (2 : ℝ) ^ (p.1 + p.2)) ^ ((5 : ℝ) / 9) *
            ((N : ℝ) / (u : ℝ)) ^ ((5 : ℝ) / 9) ≤ ((N : ℝ) / (child p : ℝ)) ^ ((5 : ℝ) / 9) := by
          rw [← Real.mul_rpow (by positivity) (div_nonneg hN_pos.le hu_pos.le)]
          exact Real.rpow_le_rpow (by positivity) hratio_ge (by norm_num : (0 : ℝ) ≤ (5 : ℝ) / 9)
        have hw := certMacroWNum_rpow_le (d := p.2 + 1) (s := p.1 + p.2) (by omega) (by omega) (by omega) (by omega) hp'.pow_gt
        have hlam_nn : (0 : ℝ) ≤ (certMacroLam (macroNodeNorm u729 p.1 p.2 % 27) : ℝ) / (391 * 557) := by positivity
        rw [hp'.state_eq] at hih
        calc ((certMacroWNum (p.2 + 1) (p.1 + p.2) * certMacroLam (macroNodeNorm u729 p.1 p.2 % 27) : ℕ) : ℝ) /
                (10000 * (391 * 557)) * ((N : ℝ) / (u : ℝ)) ^ ((5 : ℝ) / 9)
            = ((certMacroLam (macroNodeNorm u729 p.1 p.2 % 27) : ℝ) / (391 * 557)) *
                (((certMacroWNum (p.2 + 1) (p.1 + p.2) : ℝ) / 10000) * ((N : ℝ) / (u : ℝ)) ^ ((5 : ℝ) / 9)) := by push_cast; ring
          _ ≤ ((certMacroLam (macroNodeNorm u729 p.1 p.2 % 27) : ℝ) / (391 * 557)) *
                (((3 : ℝ) ^ (p.2 + 1) / (2 : ℝ) ^ (p.1 + p.2)) ^ ((5 : ℝ) / 9) * ((N : ℝ) / (u : ℝ)) ^ ((5 : ℝ) / 9)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg (div_nonneg hN_pos.le hu_pos.le) _)) hlam_nn
          _ ≤ ((sub p).card : ℝ) := (mul_le_mul_of_nonneg_left hpow_ge hlam_nn).trans hih
      have hcert := cert_macro_lift_ineq u729 hu729_lt hu729_3
      rw [certMacroChildSum_eq_finset_sum] at hcert
      have hcert_r : (certMacroLam (u729 % 27) : ℝ) * 10000 ≤
          ∑ p ∈ P, ((certMacroWNum (p.2 + 1) (p.1 + p.2) * certMacroLam (macroNodeNorm u729 p.1 p.2 % 27) : ℕ) : ℝ) := by
        simpa [certMacroScale] using (by exact_mod_cast hcert : (certMacroLam (u729 % 27) : ℝ) * (certMacroScale : ℝ) ≤
          ∑ p ∈ P, ((certMacroWNum (p.2 + 1) (p.1 + p.2) * certMacroLam (macroNodeNorm u729 p.1 p.2 % 27) : ℕ) : ℝ))
      rw [hu729_mod27]
      calc ((certMacroLam (u729 % 27) : ℝ) / (391 * 557)) * ((N : ℝ) / (u : ℝ)) ^ ((5 : ℝ) / 9)
          = ((certMacroLam (u729 % 27) : ℝ) * 10000) / (10000 * (391 * 557)) * ((N : ℝ) / (u : ℝ)) ^ ((5 : ℝ) / 9) := by ring
        _ ≤ (∑ p ∈ P, ((certMacroWNum (p.2 + 1) (p.1 + p.2) * certMacroLam (macroNodeNorm u729 p.1 p.2 % 27) : ℕ) : ℝ)) /
              (10000 * (391 * 557)) * ((N : ℝ) / (u : ℝ)) ^ ((5 : ℝ) / 9) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcert_r (by norm_num)) (by positivity)
        _ = ∑ p ∈ P, ((certMacroWNum (p.2 + 1) (p.1 + p.2) * certMacroLam (macroNodeNorm u729 p.1 p.2 % 27) : ℕ) : ℝ) /
              (10000 * (391 * 557)) * ((N : ℝ) / (u : ℝ)) ^ ((5 : ℝ) / 9) := by rw [Finset.sum_div, Finset.sum_mul]
        _ ≤ ((strictAboveTreeC c u N).card : ℝ) := (Finset.sum_le_sum hchild_sum).trans hcard_ge

private lemma ratio_lb_2200 {c u N : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (hc_pos : 1 ≤ c)
    (hu_odd : u % 2 = 1) (hu3 : u % 3 ≠ 0) (hcu4 : 4 * c < u) (hN : u ≤ N) :
    ((N : ℝ) / (u : ℝ)) ^ ((5 : ℝ) / 9) ≤ 2200 * ((strictAboveTreeC c u N).card : ℝ) := by
  have hlb := aboveMin_macro_strict_tree_card_lb hc_odd hc3 hc_pos hu_odd hu3 hcu4 hN
  have hns := normState27_spec hc3 hu3
  have hlam_ge : (100 : ℝ) ≤ (certMacroLam (normState27 c u) : ℝ) := by exact_mod_cast (certMacroLam_bounds hns.2.1 hns.1).1
  have hfac : (1 : ℝ) / 2200 ≤ (certMacroLam (normState27 c u) : ℝ) / (391 * 557) := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
  have := mul_le_mul_of_nonneg_right hfac (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) / (u : ℝ)) ((5 : ℝ) / 9))
  linarith

/-- Sharper `K_pos = 2200` unconditional `5/9`-power backward-tree bound for every bottom `b > 4c`. -/
theorem aboveMin_macro_tree_card_ge_five_ninths_gt_four_c {c b N : ℕ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (hc_pos : 1 ≤ c)
    (hb_bot : IsSyrBottomC c b) (hb3 : b % 3 ≠ 0) (hcb4 : 4 * c < b) (hN : b ≤ N) :
    (N : ℝ) ^ ((5 : ℝ) / 9) ≤ 2200 * (b : ℝ) ^ ((5 : ℝ) / 9) *
      (((Finset.Ico 1 (N + 1)).filter (fun y => y % 2 = 1 ∧ SyrReachesAsMinC c b y)).card : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_bot.2.1
  have hcard_le : ((strictAboveTreeC c b N).card : ℝ) ≤
      (((Finset.Ico 1 (N + 1)).filter (fun y => y % 2 = 1 ∧ SyrReachesAsMinC c b y)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (strictAboveTreeC_subset_basin hb_bot)
  have hdiv : ((N : ℝ) / (b : ℝ)) ^ ((5 : ℝ) / 9) ≤ 2200 *
      (((Finset.Ico 1 (N + 1)).filter (fun y => y % 2 = 1 ∧ SyrReachesAsMinC c b y)).card : ℝ) := by
    linarith [ratio_lb_2200 hc_odd hc3 hc_pos hb_bot.1 hb3 hcb4 hN]
  rw [Real.div_rpow (by positivity) hb_pos.le, div_le_iff₀ (by positivity)] at hdiv; linarith

/-- **Unconditional `5/9`-power macro-step backward-tree theorem (`K_pos = 20000`, `C_scale = 1`):**
    holds for ALL odd `c ≥ 1` with `3 ∤ c`, ALL bottoms `b ≥ c` with `3 ∤ b`, and ALL `N ≥ b`. -/
theorem aboveMin_macro_tree_card_ge_five_ninths {c b N : ℕ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hb_bot : IsSyrBottomC c b) (hb3 : b % 3 ≠ 0) (hcb : c ≤ b) (hN : b ≤ N) :
    (N : ℝ) ^ ((5 : ℝ) / 9) ≤ 20000 * (b : ℝ) ^ ((5 : ℝ) / 9) *
      (((Finset.Ico 1 (N + 1)).filter (fun y => y % 2 = 1 ∧ SyrReachesAsMinC c b y)).card : ℝ) := by
  have hc_pos : 1 ≤ c := by omega
  let basin := (Finset.Ico 1 (N + 1)).filter (fun y => y % 2 = 1 ∧ SyrReachesAsMinC c b y)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_bot.2.1
  by_cases hcb4 : 4 * c < b
  · linarith [aboveMin_macro_tree_card_ge_five_ninths_gt_four_c hc_odd hc3 hc_pos hb_bot hb3 hcb4 hN,
      show (0 : ℝ) ≤ (b : ℝ) ^ ((5 : ℝ) / 9) * (basin.card : ℝ) by positivity]
  · have hdiv : ((N : ℝ) / (b : ℝ)) ^ ((5 : ℝ) / 9) ≤ 20000 * (basin.card : ℝ) := by
      by_cases hN43 : N < 43 * b
      · have hcard1 : (1 : ℝ) ≤ (basin.card : ℝ) := by
          have hb_mem : b ∈ basin := Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨hb_bot.2.1, by omega⟩, hb_bot.1, ⟨⟨0, rfl⟩, hb_bot.2.2⟩⟩
          exact_mod_cast Finset.card_pos.mpr ⟨b, hb_mem⟩
        have hpow := (Real.rpow_le_rpow (by positivity)
          (show (N : ℝ) / (b : ℝ) ≤ 43 by rw [div_le_iff₀ hb_pos]; exact_mod_cast hN43.le)
          (by norm_num : (0 : ℝ) ≤ (5 : ℝ) / 9)).trans forty_three_rpow_five_ninths_le_9
        linarith
      · have hns := normState27_spec hc3 hb3
        obtain ⟨a0, ha4, ha7, hd0, hq0⟩ := root_escape_exists_a0 (normState27 c b) hns.1 hns.2.1
        have h2lo : 16 ≤ 2 ^ a0 := le_trans (by norm_num : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) ha4)
        have h2hi : 2 ^ a0 ≤ 128 := le_trans (Nat.pow_le_pow_right (by decide) ha7) (by norm_num)
        have hstep := single_backward_step_mod hc_odd hc3 hb_bot.1 hb3 hb_bot.2.1 (by omega)
          (by nlinarith) (by decide : 1 ≤ 2) (by simpa using hns.2.2) hd0 hq0
        set y0 := (2 ^ a0 * b - c) / 3
        have hy0_lo : 5 * b ≤ y0 := by nlinarith [hstep.1]
        have hy0_hi : y0 ≤ 43 * b := by nlinarith [hstep.1]
        have hsub : strictAboveTreeC c y0 N ⊆ basin := fun z hz => by
          have hz' := mem_strictAboveTreeC.mp hz
          exact Finset.mem_filter.mpr ⟨hz'.1, hz'.2.1, reachesStrictlyAboveC_imp_reachesAsMinC hb_bot
            (reachesStrictlyAboveC_step_up hstep.2.2.2.1 (by omega) hz'.2.2)⟩
        have hcard_le : ((strictAboveTreeC c y0 N).card : ℝ) ≤ (basin.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have hdiv_y0 : ((N : ℝ) / (y0 : ℝ)) ^ ((5 : ℝ) / 9) ≤ 2200 * (basin.card : ℝ) := by
          linarith [ratio_lb_2200 hc_odd hc3 hc_pos hstep.2.1 hstep.2.2.1 (by nlinarith) (by omega : y0 ≤ N)]
        have hy0_pos : (0 : ℝ) < (y0 : ℝ) := by exact_mod_cast (show 0 < y0 by omega)
        have hratio : (N : ℝ) / (b : ℝ) ≤ 43 * ((N : ℝ) / (y0 : ℝ)) := by
          rw [mul_div_assoc', div_le_div_iff₀ hb_pos hy0_pos]
          nlinarith [show (y0 : ℝ) ≤ 43 * (b : ℝ) by exact_mod_cast hy0_hi, show (0 : ℝ) ≤ (N : ℝ) by positivity]
        have hpow : ((N : ℝ) / (b : ℝ)) ^ ((5 : ℝ) / 9) ≤ 9 * ((N : ℝ) / (y0 : ℝ)) ^ ((5 : ℝ) / 9) :=
          calc ((N : ℝ) / (b : ℝ)) ^ ((5 : ℝ) / 9)
              ≤ (43 * ((N : ℝ) / (y0 : ℝ))) ^ ((5 : ℝ) / 9) := Real.rpow_le_rpow (by positivity) hratio (by norm_num)
            _ = (43 : ℝ) ^ ((5 : ℝ) / 9) * ((N : ℝ) / (y0 : ℝ)) ^ ((5 : ℝ) / 9) := Real.mul_rpow (by norm_num) (by positivity)
            _ ≤ 9 * ((N : ℝ) / (y0 : ℝ)) ^ ((5 : ℝ) / 9) := mul_le_mul_of_nonneg_right forty_three_rpow_five_ninths_le_9 (by positivity)
        linarith
    rw [Real.div_rpow (by positivity) hb_pos.le, div_le_iff₀ (by positivity)] at hdiv; linarith

/-- Zero-hypothesis unconditional `OddCEntryAtomPow c (5/9) 20000 1` for every odd `c ≥ 1`, `3 ∤ c`. -/
theorem odd_c_entry_atom_pow_five_ninths_unconditional {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    OddCEntryAtomPow c ((5 : ℝ) / 9) 20000 1 :=
  ⟨by decide, fun _ hb_bot hb3 hcb _ hN => aboveMin_macro_tree_card_ge_five_ninths hc_odd hc3 hb_bot hb3 hcb (by simpa using hN)⟩

/-! ## 5. Multi-Orbit `5/9` Escape, Count Cap, Non-Vacuity, & Principal Declaration `#309` -/

/-- **Zero-hypothesis unconditional `α = 5/9` multi-orbit escape bound (`K_pos = 20000`, `C_scale = 1`).** -/
theorem odd_c_unconditional_multi_orbit_five_ninths_escape
    {c r B k N T : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (xs : Fin r → ℕ)
    (hodd : ∀ i, xs i % 2 = 1) (hpos : ∀ i, 1 ≤ xs i) (hbd : ∀ i, max (xs i) c ≤ B)
    (hinj : ∀ i s t, Nat.iterate (syrOddStepC c) s (xs i) = Nat.iterate (syrOddStepC c) t (xs i) → s = t)
    (hdisj : ∀ i j, i ≠ j → ∀ s t, Nat.iterate (syrOddStepC c) s (xs i) ≠ Nat.iterate (syrOddStepC c) t (xs j))
    (hN : B * 2 ^ k ≤ N) :
    (r * k : ℝ) * (N : ℝ) ^ ((5 : ℝ) / 9) ≤
      20000 * ∑ y ∈ Finset.Ico 1 (N + 1), ((finiteOrbitMinC c T y : ℕ) : ℝ) ^ ((5 : ℝ) / 9) :=
  odd_c_multi_orbit_pow_cost_of_escape (α := (5 : ℝ) / 9) (K_pos := 20000) (C_scale := 1)
    hc_odd hc3 (by norm_num) (by norm_num) (odd_c_entry_atom_pow_five_ninths_unconditional hc_odd hc3)
    xs hodd hpos hbd hinj hdisj (by simpa using hN)

/-- **Unconditional escaping-orbit count cap from any finite `5/9`-moment ceiling.** -/
theorem odd_c_escaping_orbit_count_cap_of_five_ninths_moment
    {c r B k N T : ℕ} {M : ℝ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (hN_pos : 1 ≤ N)
    (xs : Fin r → ℕ) (hodd : ∀ i, xs i % 2 = 1) (hpos : ∀ i, 1 ≤ xs i) (hbd : ∀ i, max (xs i) c ≤ B)
    (hinj : ∀ i s t, Nat.iterate (syrOddStepC c) s (xs i) = Nat.iterate (syrOddStepC c) t (xs i) → s = t)
    (hdisj : ∀ i j, i ≠ j → ∀ s t, Nat.iterate (syrOddStepC c) s (xs i) ≠ Nat.iterate (syrOddStepC c) t (xs j))
    (hN : B * 2 ^ k ≤ N)
    (hmom : ∑ y ∈ Finset.Ico 1 (N + 1), ((finiteOrbitMinC c T y : ℕ) : ℝ) ^ ((5 : ℝ) / 9) ≤ M * (N : ℝ) ^ ((5 : ℝ) / 9)) :
    (r * k : ℝ) ≤ 20000 * M :=
  le_of_mul_le_mul_right ((odd_c_unconditional_multi_orbit_five_ninths_escape (T := T)
    hc_odd hc3 xs hodd hpos hbd hinj hdisj hN).trans (by linarith))
    (Real.rpow_pos_of_pos (by exact_mod_cast hN_pos) _)

/-- Non-vacuity witness (`3x + 5`, `b = 23 > 4 * 5`) and `2/5 < 1/2 < 5/9 ≤ 1` separation. -/
lemma pt309_nonvacuity_and_exponent_separation :
    ((2 : ℝ) / 5 < (1 : ℝ) / 2 ∧ (1 : ℝ) / 2 < (5 : ℝ) / 9 ∧ (5 : ℝ) / 9 ≤ 1) ∧
    (IsSyrBottomC 5 23 ∧ 23 % 3 ≠ 0 ∧ 4 * 5 < 23) := by
  have h23 := syrOddStepC_of_pow2 (c := 5) (y := 23) (a := 1) (x := 37) (by decide) (by decide) (by decide) (by norm_num)
  have h37 := syrOddStepC_of_pow2 (c := 5) (y := 37) (a := 2) (x := 29) (by decide) (by decide) (by decide) (by norm_num)
  have h29 := syrOddStepC_of_pow2 (c := 5) (y := 29) (a := 2) (x := 23) (by decide) (by decide) (by decide) (by norm_num)
  have hmod : ∀ j : ℕ, Nat.iterate (syrOddStepC 5) j 23 = 23 ∨
      Nat.iterate (syrOddStepC 5) j 23 = 37 ∨ Nat.iterate (syrOddStepC 5) j 23 = 29 := fun j => by
    induction j with
    | zero => left; rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h | h <;> simp [h, h23, h37, h29]
  exact ⟨⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨⟨by decide, by decide, fun j => by rcases hmod j with h | h | h <;> rw [h] <;> decide⟩, by decide, by decide⟩⟩

/-- **Principal Declaration `#309` (`odd_c_macro_one_tail_backward_tree_and_half_plus_escape_core`):**
    Zero-`PT #298` unconditional closure bundling the `486/486` mod-`729` lift certificate,
    `K_pos = 2200` (`b > 4c`) and `K_pos = 20000` (`b ≥ c`) `5/9`-power backward trees,
    `OddCEntryAtomPow c (5/9) 20000 1`, multi-orbit `5/9` escape and count cap, `3x + 5`
    (`b = 23 > 4 * 5`) non-vacuity, `3x + 5` / `3x + 3` foils, and `collatz_conjecture_closed = false`. -/
theorem odd_c_macro_one_tail_backward_tree_and_half_plus_escape_core :
    (∀ u729 : ℕ, u729 < 729 → u729 % 3 ≠ 0 → certMacroLam (u729 % 27) * certMacroScale ≤ certMacroChildSum u729) ∧
    (∀ {c b N : ℕ}, c % 2 = 1 → c % 3 ≠ 0 → 1 ≤ c → IsSyrBottomC c b → b % 3 ≠ 0 → 4 * c < b → b ≤ N →
      (N : ℝ) ^ ((5 : ℝ) / 9) ≤ 2200 * (b : ℝ) ^ ((5 : ℝ) / 9) *
        (((Finset.Ico 1 (N + 1)).filter (fun y => y % 2 = 1 ∧ SyrReachesAsMinC c b y)).card : ℝ)) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 → OddCEntryAtomPow c ((5 : ℝ) / 9) 20000 1) ∧
    (∀ {c r B k N T : ℕ}, c % 2 = 1 → c % 3 ≠ 0 → ∀ xs : Fin r → ℕ,
      (∀ i, xs i % 2 = 1) → (∀ i, 1 ≤ xs i) → (∀ i, max (xs i) c ≤ B) →
      (∀ i s t, Nat.iterate (syrOddStepC c) s (xs i) = Nat.iterate (syrOddStepC c) t (xs i) → s = t) →
      (∀ i j, i ≠ j → ∀ s t, Nat.iterate (syrOddStepC c) s (xs i) ≠ Nat.iterate (syrOddStepC c) t (xs j)) →
      B * 2 ^ k ≤ N → (r * k : ℝ) * (N : ℝ) ^ ((5 : ℝ) / 9) ≤
        20000 * ∑ y ∈ Finset.Ico 1 (N + 1), ((finiteOrbitMinC c T y : ℕ) : ℝ) ^ ((5 : ℝ) / 9)) ∧
    (∀ {c r B k N T : ℕ} {M : ℝ}, c % 2 = 1 → c % 3 ≠ 0 → 1 ≤ N → ∀ xs : Fin r → ℕ,
      (∀ i, xs i % 2 = 1) → (∀ i, 1 ≤ xs i) → (∀ i, max (xs i) c ≤ B) →
      (∀ i s t, Nat.iterate (syrOddStepC c) s (xs i) = Nat.iterate (syrOddStepC c) t (xs i) → s = t) →
      (∀ i j, i ≠ j → ∀ s t, Nat.iterate (syrOddStepC c) s (xs i) ≠ Nat.iterate (syrOddStepC c) t (xs j)) →
      B * 2 ^ k ≤ N → ∑ y ∈ Finset.Ico 1 (N + 1), ((finiteOrbitMinC c T y : ℕ) : ℝ) ^ ((5 : ℝ) / 9) ≤ M * (N : ℝ) ^ ((5 : ℝ) / 9) →
      (r * k : ℝ) ≤ 20000 * M) ∧
    (((2 : ℝ) / 5 < (1 : ℝ) / 2 ∧ (1 : ℝ) / 2 < (5 : ℝ) / 9 ∧ (5 : ℝ) / 9 ≤ 1) ∧
      (IsSyrBottomC 5 23 ∧ 23 % 3 ≠ 0 ∧ 4 * 5 < 23)) ∧
    ((∀ m : ℕ, syrOddStepC 5 (5 * m) = 5 * syrOddStepC 1 m) ∧
      IsSyrBottomC 5 5 ∧ SyrReachesAsMinC 5 5 5 ∧ SyrReachesAsMinC 5 5 25) ∧
    ((∀ m : ℕ, syrOddStepC 3 (3 * m) = 3 * syrOddStepC 1 m) ∧ IsSyrBottomC 3 3 ∧
      2 ≤ ((Finset.Ico 1 16).filter (fun y => y % 2 = 1 ∧ SyrReachesAsMinC 3 3 y)).card) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨cert_macro_lift_ineq,
   fun hc hc3 hcp hb hb3 hcb4 hN => aboveMin_macro_tree_card_ge_five_ninths_gt_four_c hc hc3 hcp hb hb3 hcb4 hN,
   fun hc hc3 => odd_c_entry_atom_pow_five_ninths_unconditional hc hc3,
   fun hc hc3 xs ho hp hb hi hd hN => odd_c_unconditional_multi_orbit_five_ninths_escape hc hc3 xs ho hp hb hi hd hN,
   fun hc hc3 hNp xs ho hp hb hi hd hN hm => odd_c_escaping_orbit_count_cap_of_five_ninths_moment hc hc3 hNp xs ho hp hb hi hd hN hm,
   pt309_nonvacuity_and_exponent_separation,
   three_x_plus_5_scaling_and_nonvacuity,
   three_x_plus_3_div3_scaling_shows_coprime3_necessary,
   ⟨false, rfl⟩⟩

end PostTaoBridge.OddCMacroOneTailBackwardTreeAndHalfPlusEscapeCore

/- APAF Bioinformatics | OddCMacroOneTailBackwardTreeAndHalfPlusEscapeCore.lean | Approved | 2026-12-28 -/
