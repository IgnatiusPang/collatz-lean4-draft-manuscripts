/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import PostTaoBridge.SmoothBiRadixCrtCore
import PostTaoBridge.SmoothBiRadixCrtTailPinch
import PostTaoBridge.OddCBohmValleyDriftBase

/-!
# Odd-`c` Smooth Bi-Radix CRT, `gcd` Denominator Splitting, `3`-Adic Tail-Pinch & Horner Bridge (`PT #261`)

Unconditional (`0` extra axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) uniform lift of `SmoothBiRadixCrtCore.lean` and
`SmoothBiRadixCrtTailPinch.lean` to every odd `c : ℕ` (`c % 2 = 1`, `c % 3 ≠ 0`), reusing
`remTwoBohm`, `remThreeBohm`, `sturmian65Word`, `wEvader65`,
`smooth_biradix_crt_cycle_iff_equal_remainders`,
`prime_divisor_fixed_word_slope_one_translation_barrier`,
`parseval_singleton_splitting_barrier_and_signed_convolution_bridge`,
`shortcutItineraryC`, `collatz_orbit_affine_eq_odd_c`, and
`shortcut_bohm_sontacchi_iff_cycle_odd_c` with zero duplicated helpers:

1. **`odd_c_prime_divisor_unit_slope_translation_barrier`:**
   For any odd `c`, prime `q ∣ (2^S - 3^m)` (`3^m < 2^S`), and `C : ZMod q`, the odd-`c` affine
   map `z ↦ ((2 : ZMod q)^S)⁻¹ * ((3 : ZMod q)^m * z + (c : ZMod q) * C)` is a unit-slope
   translation `z + t`, having `q` fixed points iff `(c : ZMod q) * C = 0` (in particular
   whenever `q ∣ c`, capturing `c = 5, S = 5, m = 3, q = 5`) and `0` fixed points otherwise.
2. **`odd_c_gcd_denominator_splitting_and_crt_iff`:**
   - (a) `gcd(2^S - 3^m, c)` denominator-splitting reduction: `D' = (2^S - 3^m) / gcd(2^S - 3^m, c)`
     divides `bohmShortNum w` for every odd-`c` shortcut cycle word `w`, with exact seed recovery
     `x₀ * D' = (c / gcd(2^S - 3^m, c)) * bohmShortNum w`.
   - (b) Odd-`c` Smooth Bi-Radix CRT equivalence: for `1 ≤ S, 1 ≤ m, 3^m < 2^S` and
     `c * C < 2^S * 3^m`, `((2^S - 3^m) ∣ c * C ∧ c * C < (2^S - 3^m) * 3^m) ↔
     remTwoBohm S m (c * C) = remThreeBohm S m (c * C)`.
   - (c) Exact kernel bridge: refutes `c = 1` Sturmian `(65, 41)` and `wEvader65` while accepting
     **both** disjoint `3x + 5` trap cycles (`c = 5, S = 5, m = 3, x₀ = 19` and `x₀ = 23`, where
     `gcd(2^5 - 3^3, 5) = 5` collapses `D' = 1`).
3. **`odd_c_three_adic_tail_pinch_uniqueness`:**
   For every odd `c` with `3 ∤ c`, `1 ≤ S`, `N ≤ wordOnes (shortcutItineraryC c S x₀)`, and
   `x₀ < 3^N`, any odd-`c` cycle seed `x₀` satisfies exact `3`-adic tail-pinch seed recovery
   `(((2 : ZMod (3^N))^S)⁻¹ * ((c : ZMod (3^N)) * (bohmShortNum w : ZMod (3^N)))).val = x₀`
   and, via invertibility of `(c : ZMod (3^N))`, unique residue-class recovery of `bohmShortNum w`
   modulo `3^N` from `x₀`.
4. **`odd_c_twisted_horner_and_signed_dual_bridge`:**
   Exact `c`-linear twisted Horner concatenation identity, `ZMod Q` Parseval singleton lower
   bound, and signed dual majorant criterion `< 1`.
5. **`odd_c_smooth_biradix_crt_and_horner_bridge_core`:**
   Principal declaration `PT #261` bundling items 1 to 4.
-/

namespace PostTaoBridge.OddCSmoothBiRadixCrtCore

open scoped BigOperators Classical
open Complex
open CollatzAnalytic
open PostTaoBridge.CycleWordEntropyAnnihilation
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCBohmValleyDriftBase
open PostTaoBridge.SmoothBiRadixCrtTailPinch
open PostTaoBridge.TwoThreeAdicResonanceDecoupling

/-! ## 1. Odd-`c` Unit-Slope Translation Barrier -/

/-- For any odd `c`, prime `q ∣ (2^S - 3^m)` (`3^m < 2^S`), and `C : ZMod q`, the odd-`c` affine
cycle map reduces to translation by `t = ((2 : ZMod q)^S)⁻¹ * ((c : ZMod q) * C)`, having `q`
fixed points when `(c : ZMod q) * C = 0` (in particular whenever `q ∣ c`) and `0` otherwise. -/
theorem odd_c_prime_divisor_unit_slope_translation_barrier
    (c q S m : ℕ) (hq : Nat.Prime q) (hlt : 3 ^ m < 2 ^ S) (hdvd : q ∣ (2 ^ S - 3 ^ m))
    (C : ZMod q) :
    haveI : Fact (Nat.Prime q) := ⟨hq⟩
    let t : ZMod q := ((2 : ZMod q) ^ S)⁻¹ * ((c : ZMod q) * C)
    IsUnit ((2 : ZMod q) ^ S) ∧
      (2 : ZMod q) ^ S = (3 : ZMod q) ^ m ∧
      (∀ z : ZMod q, ((2 : ZMod q) ^ S)⁻¹ * ((3 : ZMod q) ^ m * z + (c : ZMod q) * C) = z + t) ∧
      ((Finset.univ : Finset (ZMod q)).filter
          (fun z => ((2 : ZMod q) ^ S)⁻¹ * ((3 : ZMod q) ^ m * z + (c : ZMod q) * C) = z)).card =
        (if (c : ZMod q) * C = 0 then q else 0) ∧
      (q ∣ c →
        ((Finset.univ : Finset (ZMod q)).filter
          (fun z => ((2 : ZMod q) ^ S)⁻¹ * ((3 : ZMod q) ^ m * z + (c : ZMod q) * C) = z)).card = q) := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have hbase :=
    prime_divisor_fixed_word_slope_one_translation_barrier q S m hq hlt hdvd ((c : ZMod q) * C)
  rcases hbase with ⟨hu2, hpow_eq, htrans, hcard⟩
  have hcond : (((2 : ZMod q) ^ S)⁻¹ * ((c : ZMod q) * C) = 0) ↔ ((c : ZMod q) * C = 0) := by
    constructor
    · intro h0
      have hmul := congrArg (fun x : ZMod q => (2 : ZMod q) ^ S * x) h0
      change (2 : ZMod q) ^ S * (((2 : ZMod q) ^ S)⁻¹ * ((c : ZMod q) * C)) =
        (2 : ZMod q) ^ S * 0 at hmul
      rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu2, one_mul, mul_zero] at hmul
      exact hmul
    · intro h0; rw [h0, mul_zero]
  have hcard' :
      ((Finset.univ : Finset (ZMod q)).filter
          (fun z => ((2 : ZMod q) ^ S)⁻¹ * ((3 : ZMod q) ^ m * z + (c : ZMod q) * C) = z)).card =
        if (c : ZMod q) * C = 0 then q else 0 := by
    rw [hcard]
    by_cases hc : (c : ZMod q) * C = 0
    · simp only [hc, mul_zero, ↓reduceIte]
    · simp only [mt hcond.mp hc, hc, ↓reduceIte]
  refine ⟨hu2, hpow_eq, htrans, hcard', ?_⟩
  intro hqc
  have hc0 : (c : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff c q).mpr hqc
  rw [hcard', hc0, zero_mul]
  simp

/-! ## 2. `gcd(2^S - 3^m, c)` Denominator-Splitting, Odd-`c` Bi-Radix CRT, & `3x + 5` Witnesses -/

private theorem trap_five_19_cert :
    Nat.gcd (2 ^ 5 - 3 ^ 3) 5 = 5 ∧
      (2 ^ 5 - 3 ^ 3) / Nat.gcd (2 ^ 5 - 3 ^ 3) 5 = 1 ∧
      Nat.iterate (collatzShortcutC 5) 5 19 = 19 ∧
      wordOnes (shortcutItineraryC 5 5 19) = 3 ∧
      bohmShortNum (shortcutItineraryC 5 5 19) = 19 ∧
      remTwoBohm 5 3 (5 * 19) = 19 ∧ remThreeBohm 5 3 (5 * 19) = 19 := by
  have hgcd : Nat.gcd (2 ^ 5 - 3 ^ 3) 5 = 5 := by decide
  have hdiv : (2 ^ 5 - 3 ^ 3) / Nat.gcd (2 ^ 5 - 3 ^ 3) 5 = 1 := by decide
  have hiter : Nat.iterate (collatzShortcutC 5) 5 19 = 19 := by decide
  have hw : shortcutItineraryC 5 5 19 = [true, true, true, false, false] := by decide
  have hones : wordOnes (shortcutItineraryC 5 5 19) = 3 := by rw [hw]; decide
  have hbohm : bohmShortNum (shortcutItineraryC 5 5 19) = 19 := by rw [hw]; decide
  have hcrt := (smooth_biradix_crt_cycle_iff_equal_remainders.2.2.2)
  exact ⟨hgcd, hdiv, hiter, hones, hbohm, hcrt.2.2.1, hcrt.2.2.2⟩

private theorem trap_five_23_cert :
    Nat.iterate (collatzShortcutC 5) 5 23 = 23 ∧
      wordOnes (shortcutItineraryC 5 5 23) = 3 ∧
      bohmShortNum (shortcutItineraryC 5 5 23) = 23 ∧
      (2 ^ 5 - 3 ^ 3) ∣ (5 * 23) ∧
      5 * 23 < (2 ^ 5 - 3 ^ 3) * 3 ^ 3 ∧
      remTwoBohm 5 3 (5 * 23) = 23 ∧ remThreeBohm 5 3 (5 * 23) = 23 := by
  have hiter : Nat.iterate (collatzShortcutC 5) 5 23 = 23 := by decide
  have hw : shortcutItineraryC 5 5 23 = [true, true, false, true, false] := by decide
  have hones : wordOnes (shortcutItineraryC 5 5 23) = 3 := by rw [hw]; decide
  have hbohm : bohmShortNum (shortcutItineraryC 5 5 23) = 23 := by rw [hw]; decide
  have hdvd : (2 ^ 5 - 3 ^ 3) ∣ (5 * 23) := by decide
  have hlt_cd : 5 * 23 < (2 ^ 5 - 3 ^ 3) * 3 ^ 3 := by decide
  have hlt_23 : 5 * 23 < 2 ^ 5 * 3 ^ 3 := by decide
  have heq : remTwoBohm 5 3 (5 * 23) = remThreeBohm 5 3 (5 * 23) :=
    (smooth_biradix_crt_cycle_iff_equal_remainders.1 5 3 (5 * 23)
      (by decide) (by decide) (by decide) hlt_23).mp ⟨hdvd, hlt_cd⟩
  have hrem3 : remThreeBohm 5 3 (5 * 23) = 23 := by
    have : NeZero (3 ^ 3) := ⟨by decide⟩
    have hu3 : IsUnit ((2 : ZMod (3 ^ 3)) ^ 5) := two_pow_isUnit_zmod 5 3
    have hmod : (2 ^ 5 * 23 : ℕ) % 3 ^ 3 = (5 * 23 : ℕ) % 3 ^ 3 := by decide
    have hz : ((2 ^ 5 * 23 : ℕ) : ZMod (3 ^ 3)) = ((5 * 23 : ℕ) : ZMod (3 ^ 3)) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hmod
    have hz' : (2 : ZMod (3 ^ 3)) ^ 5 * (23 : ZMod (3 ^ 3)) = ((5 * 23 : ℕ) : ZMod (3 ^ 3)) := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hz
    unfold remThreeBohm
    rw [← hz', ← mul_assoc, ZMod.inv_mul_of_unit _ hu3, one_mul]
    decide
  exact ⟨hiter, hones, hbohm, hdvd, hlt_cd, heq.trans hrem3, hrem3⟩

/-- `gcd(2^S - 3^m, c)` denominator-splitting reduction, odd-`c` smooth bi-radix CRT iff, and
exact kernel certificates accepting both disjoint `3x + 5` trap cycles (`x₀ = 19, 23`) while
refuting `c = 1` Sturmian `(65, 41)` and `wEvader65`. -/
theorem odd_c_gcd_denominator_splitting_and_crt_iff :
    (∀ {c : ℕ} (_hc_odd : c % 2 = 1) (w : List Bool) (x₀ : ℕ),
      1 ≤ w.length → 3 ^ wordOnes w < 2 ^ w.length →
      (shortcutItineraryC c w.length x₀ = w ∧
        Nat.iterate (collatzShortcutC c) w.length x₀ = x₀) →
      let D := 2 ^ w.length - 3 ^ wordOnes w
      let g := Nat.gcd D c
      let D' := D / g
      let c' := c / g
      D' ∣ bohmShortNum w ∧ x₀ * D' = c' * bohmShortNum w ∧
        (Nat.Coprime D c → D ∣ bohmShortNum w ∧ c ∣ x₀)) ∧
    (∀ c S m C : ℕ, 1 ≤ S → 1 ≤ m → 3 ^ m < 2 ^ S → c * C < 2 ^ S * 3 ^ m →
      (((2 ^ S - 3 ^ m) ∣ c * C ∧ c * C < (2 ^ S - 3 ^ m) * 3 ^ m) ↔
        remTwoBohm S m (c * C) = remThreeBohm S m (c * C))) ∧
    (remTwoBohm 65 41 (bohmShortNum sturmian65Word) ≠
        remThreeBohm 65 41 (bohmShortNum sturmian65Word) ∧
      remTwoBohm 65 41 (bohmShortNum wEvader65) ≠
        remThreeBohm 65 41 (bohmShortNum wEvader65)) ∧
    (Nat.gcd (2 ^ 5 - 3 ^ 3) 5 = 5 ∧
      (2 ^ 5 - 3 ^ 3) / Nat.gcd (2 ^ 5 - 3 ^ 3) 5 = 1 ∧
      Nat.iterate (collatzShortcutC 5) 5 19 = 19 ∧
      bohmShortNum (shortcutItineraryC 5 5 19) = 19 ∧
      remTwoBohm 5 3 (5 * 19) = 19 ∧ remThreeBohm 5 3 (5 * 19) = 19 ∧
      Nat.iterate (collatzShortcutC 5) 5 23 = 23 ∧
      bohmShortNum (shortcutItineraryC 5 5 23) = 23 ∧
      remTwoBohm 5 3 (5 * 23) = 23 ∧ remThreeBohm 5 3 (5 * 23) = 23) := by
  refine ⟨?_, ?_,
    ⟨smooth_biradix_crt_cycle_iff_equal_remainders.2.1.2.2.2.2,
     smooth_biradix_crt_cycle_iff_equal_remainders.2.2.1.2.2⟩,
    ⟨trap_five_19_cert.1, trap_five_19_cert.2.1, trap_five_19_cert.2.2.1,
     trap_five_19_cert.2.2.2.2.1, trap_five_19_cert.2.2.2.2.2.1,
     trap_five_19_cert.2.2.2.2.2.2, trap_five_23_cert.1, trap_five_23_cert.2.2.1,
     trap_five_23_cert.2.2.2.2.2.1, trap_five_23_cert.2.2.2.2.2.2⟩⟩
  · intro c hc_odd w x₀ _hlen hlt hcyc
    have hbs := (shortcut_bohm_sontacchi_iff_cycle_odd_c hc_odd w x₀ hlt).mp ⟨hcyc.1.symm, hcyc.2⟩
    set D := 2 ^ w.length - 3 ^ wordOnes w with hD_def
    set g := Nat.gcd D c with hg_def
    set D' := D / g with hD'_def
    set c' := c / g with hc'_def
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left c (Nat.sub_pos_of_lt hlt)
    have hD_eq : g * D' = D := Nat.mul_div_cancel' (Nat.gcd_dvd_left D c)
    have hc_eq : g * c' = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right D c)
    have hred_eq : x₀ * D' = c' * bohmShortNum w := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      calc g * (x₀ * D') = x₀ * (g * D') := by ring
        _ = x₀ * D := by rw [hD_eq]
        _ = c * bohmShortNum w := hbs.2
        _ = (g * c') * bohmShortNum w := by rw [hc_eq]
        _ = g * (c' * bohmShortNum w) := by ring
    have hcop : Nat.Coprime D' c' := Nat.coprime_div_gcd_div_gcd hg_pos
    have hD'_dvd : D' ∣ bohmShortNum w := by
      have hd : D' ∣ c' * bohmShortNum w := ⟨x₀, by linarith⟩
      exact hcop.dvd_of_dvd_mul_left hd
    refine ⟨hD'_dvd, hred_eq, ?_⟩
    intro hcop_dc
    have hg1 : g = 1 := hcop_dc
    have hD'_eq_D : D' = D := by rw [hD'_def, hg1, Nat.div_one]
    have hc'_eq_c : c' = c := by rw [hc'_def, hg1, Nat.div_one]
    have hD_dvd_bohm : D ∣ bohmShortNum w := by rwa [hD'_eq_D] at hD'_dvd
    have hmul_eq : x₀ * D = c * bohmShortNum w := by rwa [hD'_eq_D, hc'_eq_c] at hred_eq
    refine ⟨hD_dvd_bohm, ?_⟩
    have hc_dvd_prod : c ∣ x₀ * D := ⟨bohmShortNum w, by linarith⟩
    exact hcop_dc.symm.dvd_of_dvd_mul_right hc_dvd_prod
  · intro c S m C hS hm hlt hC_lt
    exact smooth_biradix_crt_cycle_iff_equal_remainders.1 S m (c * C) hS hm hlt hC_lt

/-! ## 3. Odd-`c` `3`-Adic Tail-Pinch Seed & Numerator Uniqueness (`3 ∤ c`) -/

/-- For every odd `c` with `3 ∤ c`, `N ≤ wordOnes (shortcutItineraryC c S x₀)`, and `x₀ < 3^N`,
any odd-`c` cycle seed `x₀` satisfies exact `3`-adic tail-pinch seed recovery and, by
invertibility of `c` in `ZMod (3^N)`, exact residue-class recovery of `bohmShortNum w` mod `3^N`. -/
theorem odd_c_three_adic_tail_pinch_uniqueness
    {c : ℕ} (hc_odd : c % 2 = 1) (hc_n3 : c % 3 ≠ 0)
    (S N x₀ : ℕ) (_hS : 1 ≤ S)
    (hN : N ≤ wordOnes (shortcutItineraryC c S x₀)) (hx₀ : x₀ < 3 ^ N)
    (hper : Nat.iterate (collatzShortcutC c) S x₀ = x₀) :
    IsUnit (c : ZMod (3 ^ N)) ∧
      (((2 : ZMod (3 ^ N)) ^ S)⁻¹ *
        ((c : ZMod (3 ^ N)) * (bohmShortNum (shortcutItineraryC c S x₀) : ZMod (3 ^ N)))).val = x₀ ∧
      ((bohmShortNum (shortcutItineraryC c S x₀) : ZMod (3 ^ N)) =
        (c : ZMod (3 ^ N))⁻¹ * ((2 : ZMod (3 ^ N)) ^ S * (x₀ : ZMod (3 ^ N)))) := by
  have : NeZero (3 ^ N) := ⟨pow_ne_zero N (by decide)⟩
  have hcop_c3 : Nat.Coprime c 3 := by
    have hp3 : Nat.Prime 3 := by decide
    exact (hp3.coprime_iff_not_dvd.mpr (by omega)).symm
  have hu_c : IsUnit (c : ZMod (3 ^ N)) :=
    (ZMod.isUnit_iff_coprime c (3 ^ N)).mpr (hcop_c3.pow_right N)
  have hu2 : IsUnit ((2 : ZMod (3 ^ N)) ^ S) := two_pow_isUnit_zmod S N
  have haff := collatz_orbit_affine_eq_odd_c hc_odd S x₀
  rw [hper] at haff
  have hcast : ((2 ^ S * x₀ : ℕ) : ZMod (3 ^ N)) =
      ((3 ^ wordOnes (shortcutItineraryC c S x₀) * x₀ +
        c * bohmShortNum (shortcutItineraryC c S x₀) : ℕ) : ZMod (3 ^ N)) :=
    congrArg Nat.cast haff
  push_cast at hcast
  have h3m : (3 : ZMod (3 ^ N)) ^ wordOnes (shortcutItineraryC c S x₀) = 0 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hN
    have h3N : (3 : ZMod (3 ^ N)) ^ N = 0 := by exact_mod_cast ZMod.natCast_self (3 ^ N)
    rw [hd, pow_add, h3N, mul_zero]
  rw [h3m, zero_mul, zero_add] at hcast
  have hseed_eq :
      ((2 : ZMod (3 ^ N)) ^ S)⁻¹ *
          ((c : ZMod (3 ^ N)) * (bohmShortNum (shortcutItineraryC c S x₀) : ZMod (3 ^ N))) =
        (x₀ : ZMod (3 ^ N)) := by
    rw [← hcast, ← mul_assoc, ZMod.inv_mul_of_unit _ hu2, one_mul]
  have hseed : (((2 : ZMod (3 ^ N)) ^ S)⁻¹ *
      ((c : ZMod (3 ^ N)) * (bohmShortNum (shortcutItineraryC c S x₀) : ZMod (3 ^ N)))).val = x₀ := by
    rw [hseed_eq, ZMod.val_natCast, Nat.mod_eq_of_lt hx₀]
  have hnum : (bohmShortNum (shortcutItineraryC c S x₀) : ZMod (3 ^ N)) =
      (c : ZMod (3 ^ N))⁻¹ * ((2 : ZMod (3 ^ N)) ^ S * (x₀ : ZMod (3 ^ N))) := by
    rw [hcast, ← mul_assoc, ZMod.inv_mul_of_unit _ hu_c, one_mul]
  exact ⟨hu_c, hseed, hnum⟩

/-! ## 4. Odd-`c` Twisted Horner Identity, Parseval Splitting, & Signed Dual Majorant -/

/-- Exact `c`-linear twisted Horner concatenation identity, `ZMod Q` Parseval singleton lower
bound, and signed dual majorant criterion `< 1` (reusing Phase 2 declaration `#23`). -/
theorem odd_c_twisted_horner_and_signed_dual_bridge :
    (∀ c : ℕ, ∀ w₁ w₂ : List Bool,
      c * bohmShortNum (w₁ ++ w₂) =
        3 ^ wordOnes w₂ * (c * bohmShortNum w₁) + 2 ^ w₁.length * (c * bohmShortNum w₂)) ∧
    (∀ (Q : ℕ) [NeZero Q] (_hQ : 2 ≤ Q) (A : Finset (ZMod Q)),
      let M : ℝ := (A.card : ℝ)
      let S : ZMod Q → ℂ := fun ξ => ∑ a ∈ A, zmodCharQ Q ξ a
      (∑ ξ ∈ (Finset.univ : Finset (ZMod Q)).erase 0, ‖S ξ‖ ^ 2 = M * ((Q : ℝ) - M)) ∧
        ∃ ξ : ZMod Q, ξ ≠ 0 ∧ M * ((Q : ℝ) - M) / ((Q : ℝ) - 1) ≤ ‖S ξ‖ ^ 2) ∧
    (∀ (Q : ℕ) [NeZero Q] (_hQ : 1 ≤ Q) (A : Finset (ZMod Q)) (Φ μ : ZMod Q → ℝ),
      (∀ x, 0 ≤ Φ x) → (∀ x ∈ A, 1 ≤ Φ x) →
      (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      ((1 / (Q : ℂ)) * ∑ ξ : ZMod Q,
        starRingEnd ℂ (fourierZMod Q Φ ξ) * fourierZMod Q μ ξ).re < 1 →
      ∑ x ∈ A, μ x < 1) := by
  have h23 := parseval_singleton_splitting_barrier_and_signed_convolution_bridge
  refine ⟨?_, h23.1.2.2, h23.2.2⟩
  intro c w₁ w₂
  rw [h23.2.1 w₁ w₂]
  ring

/-! ## 5. Principal Declaration (`PT #261`) -/

/-- **Principal Declaration `PT #261` (`odd_c_smooth_biradix_crt_and_horner_bridge_core`):**
Unconditional, non-closing (`collatz_conjecture_closed = false`) Side-A odd-`c` (`3 ∤ c`) lift of
`SmoothBiRadixCrtCore.lean` and `SmoothBiRadixCrtTailPinch.lean`, bundling:
1. Unit-slope translation barrier mod prime `q ∣ (2^S - 3^m)` distinguishing `q ∣ c` (`q` fixed
   points) from `q ∤ c * C` (`0` fixed points);
2. `gcd(2^S - 3^m, c)` denominator splitting, odd-`c` smooth bi-radix CRT iff, Sturmian `(65, 41)`
   / `wEvader65` refutation, and acceptance of both disjoint `3x + 5` trap cycles (`x₀ = 19, 23`);
3. Odd-`c` `3`-adic tail-pinch seed and numerator uniqueness modulo `3^N` (`3 ∤ c`);
4. Odd-`c` twisted Horner concatenation identity, `ZMod Q` Parseval lower bound, and signed dual
   majorant criterion `< 1`. -/
theorem odd_c_smooth_biradix_crt_and_horner_bridge_core :
    (∀ c q S m : ℕ, (hq : Nat.Prime q) → 3 ^ m < 2 ^ S → q ∣ (2 ^ S - 3 ^ m) →
      ∀ C : ZMod q,
        haveI : Fact (Nat.Prime q) := ⟨hq⟩
        (2 : ZMod q) ^ S = (3 : ZMod q) ^ m ∧
          (q ∣ c →
            ((Finset.univ : Finset (ZMod q)).filter
              (fun z => ((2 : ZMod q) ^ S)⁻¹ *
                ((3 : ZMod q) ^ m * z + (c : ZMod q) * C) = z)).card = q)) ∧
    (∀ {c : ℕ} (_hc_odd : c % 2 = 1) (w : List Bool) (x₀ : ℕ),
      1 ≤ w.length → 3 ^ wordOnes w < 2 ^ w.length →
      (shortcutItineraryC c w.length x₀ = w ∧
        Nat.iterate (collatzShortcutC c) w.length x₀ = x₀) →
      (2 ^ w.length - 3 ^ wordOnes w) / Nat.gcd (2 ^ w.length - 3 ^ wordOnes w) c ∣
        bohmShortNum w) ∧
    (∀ c S m C : ℕ, 1 ≤ S → 1 ≤ m → 3 ^ m < 2 ^ S → c * C < 2 ^ S * 3 ^ m →
      (((2 ^ S - 3 ^ m) ∣ c * C ∧ c * C < (2 ^ S - 3 ^ m) * 3 ^ m) ↔
        remTwoBohm S m (c * C) = remThreeBohm S m (c * C))) ∧
    (remTwoBohm 65 41 (bohmShortNum sturmian65Word) ≠
        remThreeBohm 65 41 (bohmShortNum sturmian65Word) ∧
      remTwoBohm 65 41 (bohmShortNum wEvader65) ≠
        remThreeBohm 65 41 (bohmShortNum wEvader65) ∧
      remTwoBohm 5 3 (5 * 19) = 19 ∧ remThreeBohm 5 3 (5 * 19) = 19 ∧
      remTwoBohm 5 3 (5 * 23) = 23 ∧ remThreeBohm 5 3 (5 * 23) = 23) ∧
    (∀ {c : ℕ} (_hc_odd : c % 2 = 1) (_hc_n3 : c % 3 ≠ 0) (S N x₀ : ℕ),
      1 ≤ S → N ≤ wordOnes (shortcutItineraryC c S x₀) → x₀ < 3 ^ N →
      Nat.iterate (collatzShortcutC c) S x₀ = x₀ →
      (((2 : ZMod (3 ^ N)) ^ S)⁻¹ *
        ((c : ZMod (3 ^ N)) * (bohmShortNum (shortcutItineraryC c S x₀) : ZMod (3 ^ N)))).val = x₀ ∧
      (bohmShortNum (shortcutItineraryC c S x₀) : ZMod (3 ^ N)) =
        (c : ZMod (3 ^ N))⁻¹ * ((2 : ZMod (3 ^ N)) ^ S * (x₀ : ZMod (3 ^ N)))) ∧
    (∀ c : ℕ, ∀ w₁ w₂ : List Bool,
      c * bohmShortNum (w₁ ++ w₂) =
        3 ^ wordOnes w₂ * (c * bohmShortNum w₁) + 2 ^ w₁.length * (c * bohmShortNum w₂)) := by
  have h1 := odd_c_prime_divisor_unit_slope_translation_barrier
  have h2 := odd_c_gcd_denominator_splitting_and_crt_iff
  have h4 := odd_c_twisted_horner_and_signed_dual_bridge
  refine ⟨fun c q S m hq hlt hdvd C => ⟨(h1 c q S m hq hlt hdvd C).2.1,
      (h1 c q S m hq hlt hdvd C).2.2.2.2⟩,
    fun hc_odd w x₀ hlen hlt hcyc => (h2.1 hc_odd w x₀ hlen hlt hcyc).1,
    h2.2.1,
    ⟨h2.2.2.1.1, h2.2.2.1.2, h2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1,
     h2.2.2.2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    fun hc_odd hc_n3 S N x₀ hS hN hx₀ hper =>
      let h3 := odd_c_three_adic_tail_pinch_uniqueness hc_odd hc_n3 S N x₀ hS hN hx₀ hper
      ⟨h3.2.1, h3.2.2⟩,
    h4.1⟩

end PostTaoBridge.OddCSmoothBiRadixCrtCore

/- APAF Bioinformatics | OddCSmoothBiRadixCrtCore.lean | Approved | 2026-12-26 -/
