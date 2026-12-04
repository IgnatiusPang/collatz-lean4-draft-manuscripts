/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import PostTaoBridge.ShortIntervalBranchReturnSieve
import PostTaoBridge.TwoThreeAdicResonanceDecoupling
import PostTaoBridge.SubQuinticNecklaceCollapse

/-!
# Phase 2: Smooth Bi-Radix CRT Tail-Pinch, Parseval Splitting & Signed Convolution Bridge

Formalises Module 3 (Declarations 19–24) of Campaign 4:
19. **`prime_divisor_fixed_word_slope_one_translation_barrier`:**
    For any prime `q ∣ (2^S - 3^m)` (`3^m < 2^S`), `(2 : ZMod q)^S = (3 : ZMod q)^m` turns
    `z ↦ (2^S)⁻¹ * (3^m * z + C)` in `ZMod q` into unit-slope translation `z + c` (`0` or `q`
    fixed points).
20. **`smooth_biradix_crt_cycle_iff_equal_remainders`:**
    Exact equivalence `((2^S - 3^m) ∣ C ∧ C < (2^S - 3^m) * 3^m) ↔ remTwoBohm S m C = remThreeBohm S m C`
    for `1 ≤ S, 1 ≤ m, 3^m < 2^S` and `C < 2^S * 3^m`, paired with kernel certificates refuting
    Sturmian `(65, 41)` (`505460902900470770 ≠ 499699936385115704`) and `wEvader65` and accepting
    Foil `F2` (`d = 5, S = 5, m = 3, x₀ = 19, C = 95`, `rem = 19`).
21. **`logarithmic_three_adic_tail_pinch_necessary_condition`:**
    For `1 ≤ S`, `N ≤ wordOnes (shortcutItinerary S x₀)`, and `x₀ < 3^N`, any cycle seed `x₀`
    obeys `(((2 : ZMod (3^N))^S)⁻¹ * (bohmShortNum (shortcutItinerary S x₀) : ZMod (3^N))).val = x₀`.
22. **`single_atom_dyadic_shell_grain_floor_and_cycle_shift_amplification`:**
    Proves the `1 / 2^(B₀ - 2)` single-seed floor on `[2^(B₀ - 1), 2^B₀)` vs multi-shift
    amplification yielding `m` distinct cyclic-shift `remTwoBohm = remThreeBohm` solutions,
    together with scale inversion `((x₀ : ℝ) / (C₅ / 3))^(1 / 6) ≤ S` under `HasTwoLogMeasure 5 C₅`.
23. **`parseval_singleton_splitting_barrier_and_signed_convolution_bridge`:**
    (a) Side B: singleton parity-word splitting of `r + 2^H * u` at step `B` (`64/64` at `B = 10, H = 4`
        by `decide`) and exact `ZMod Q` Parseval identity `∑_{ξ ≠ 0} ‖S ξ‖^2 = M * (Q - M)`
        forcing `∃ ξ ≠ 0, M * (Q - M) / (Q - 1) ≤ ‖S ξ‖^2`;
    (b) Side A: exact word-space twisted Horner identity
        `bohmShortNum (w₁ ++ w₂) = 3^(wordOnes w₂) * bohmShortNum w₁ + 2^(w₁.length) * bohmShortNum w₂`
        and signed dual majorant criterion `((1 / Q) * ∑_ξ starRingEnd ℂ (fourier Φ ξ) * fourier μ ξ).re < 1`.
24. **`phase2_smooth_biradix_open_gap_tier3a_synthesis`:**
    Synthesis of Declarations 19–23.
-/

namespace PostTaoBridge.SmoothBiRadixCrtTailPinch

open scoped BigOperators Classical
open Real Complex
open CollatzAnalytic
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.GeomCycleParameterExplosion
open PostTaoBridge.CycleWordEntropyAnnihilation
open PostTaoBridge.ConditionalCycleFiniteness
open PostTaoBridge.SubQuinticNecklaceCollapse
open PostTaoBridge.ShortIntervalBranchReturnSieve
open PostTaoBridge.TwoThreeAdicResonanceDecoupling

/-! ## 1. Unit-Slope Translation Barrier & Smooth Bi-Radix CRT Remainders -/

/-- **Declaration 19 (`prime_divisor_fixed_word_slope_one_translation_barrier`):**
For any prime `q ∣ (2^S - 3^m)` (`3^m < 2^S`), `(2 : ZMod q)^S = (3 : ZMod q)^m` turns
`z ↦ ((2 : ZMod q)^S)⁻¹ * ((3 : ZMod q)^m * z + C)` in `ZMod q` into unit-slope translation
`z + c`, which has either `0` or `q` fixed points in `ZMod q`. -/
theorem prime_divisor_fixed_word_slope_one_translation_barrier
    (q S m : ℕ) (hq : Nat.Prime q) (hlt : 3 ^ m < 2 ^ S) (hdvd : q ∣ (2 ^ S - 3 ^ m))
    (C : ZMod q) :
    let c : ZMod q := ((2 : ZMod q) ^ S)⁻¹ * C
    haveI : Fact (Nat.Prime q) := ⟨hq⟩
    IsUnit ((2 : ZMod q) ^ S) ∧
      (2 : ZMod q) ^ S = (3 : ZMod q) ^ m ∧
      (∀ z : ZMod q, ((2 : ZMod q) ^ S)⁻¹ * ((3 : ZMod q) ^ m * z + C) = z + c) ∧
      ((Finset.univ : Finset (ZMod q)).filter
          (fun z => ((2 : ZMod q) ^ S)⁻¹ * ((3 : ZMod q) ^ m * z + C) = z)).card =
        if c = 0 then q else 0 := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have hS_pos : 1 ≤ S := by
    by_contra h0
    have hS0 : S = 0 := by omega
    subst hS0
    have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by decide)
    omega
  have hq_ne2 : q ≠ 2 := by
    intro h2
    subst h2
    have h2S_even : (2 ^ S) % 2 = 0 := by
      rw [show S = (S - 1) + 1 by omega, pow_succ, Nat.mul_mod_left]
    have h3m_odd : (3 ^ m) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    have hsub_odd : (2 ^ S - 3 ^ m) % 2 = 1 := by omega
    omega
  have hcop2 : Nat.Coprime 2 q := ((hq.coprime_iff_not_dvd).mpr fun h =>
    hq_ne2 ((Nat.dvd_prime (by decide)).mp h |>.resolve_left hq.ne_one)).symm
  have hu2 : IsUnit ((2 : ZMod q) ^ S) := by
    have hcop : Nat.Coprime (2 ^ S) q := hcop2.pow_left S
    rw [show ((2 : ZMod q) ^ S) = ((2 ^ S : ℕ) : ZMod q) by push_cast; rfl]
    exact (ZMod.isUnit_iff_coprime (2 ^ S) q).mpr hcop
  have hpow_eq : (2 : ZMod q) ^ S = (3 : ZMod q) ^ m := by
    have h0 : ((2 ^ S - 3 ^ m : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (2 ^ S - 3 ^ m) q).mpr hdvd
    rw [Nat.cast_sub hlt.le] at h0
    push_cast at h0
    exact sub_eq_zero.mp h0
  have htrans : ∀ z : ZMod q,
      ((2 : ZMod q) ^ S)⁻¹ * ((3 : ZMod q) ^ m * z + C) = z + ((2 : ZMod q) ^ S)⁻¹ * C := by
    intro z
    rw [← hpow_eq, mul_add, ← mul_assoc, ZMod.inv_mul_of_unit _ hu2, one_mul]
  refine ⟨hu2, hpow_eq, htrans, ?_⟩
  simp_rw [htrans]
  by_cases hc : ((2 : ZMod q) ^ S)⁻¹ * C = 0
  · simp only [hc, ↓reduceIte, add_zero]
    rw [Finset.filter_true, Finset.card_univ, ZMod.card]
  · simp only [hc, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _ hzc
    have h0 : ((2 : ZMod q) ^ S)⁻¹ * C = 0 := add_left_cancel (hzc.trans (add_zero z).symm)
    exact hc h0

/-- Binary-modulus Böhm remainder `(-(3^m))⁻¹ * C mod 2^S`. -/
def remTwoBohm (S m C : ℕ) : ℕ :=
  ((-(3 : ZMod (2 ^ S)) ^ m)⁻¹ * (C : ZMod (2 ^ S))).val

/-- Ternary-modulus Böhm remainder `(2^S)⁻¹ * C mod 3^m`. -/
def remThreeBohm (S m C : ℕ) : ℕ :=
  (((2 : ZMod (3 ^ m)) ^ S)⁻¹ * (C : ZMod (3 ^ m))).val

/-- Sturmian parity word of length `65` and weight `41`. -/
def sturmian65Word : List Bool :=
  (List.range 65).map fun i => decide (((i + 1) * 41) / 65 > (i * 41) / 65)

/-- Convert a Syracuse run-length list `ks` into its shortcut parity word. -/
def ksToShortcutWord : List ℕ → List Bool
  | [] => []
  | k :: rest => true :: List.replicate (k - 1) false ++ ksToShortcutWord rest

/-- Parity word `wEvader65` corresponding to `ks65`. -/
def wEvader65 : List Bool := ksToShortcutWord ks65

lemma bohmShortNum_lt_two_pow_mul_three_pow (w : List Bool) :
    bohmShortNum w < 2 ^ w.length * 3 ^ wordOnes w := by
  induction w with
  | nil => simp [bohmShortNum, wordOnes]
  | cons b tl ih =>
    rw [bohmShortNum, List.length_cons, wordOnes_cons]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [pow_succ']
      have h2_pos : 1 ≤ 2 ^ tl.length := Nat.one_le_pow _ _ (by decide)
      have h3_pos : 1 ≤ 3 ^ wordOnes tl := Nat.one_le_pow _ _ (by decide)
      nlinarith
    · simp only [↓reduceIte]
      have h1 : 3 ^ (1 + wordOnes tl) = 3 * 3 ^ wordOnes tl := by
        rw [add_comm 1, pow_succ']
      rw [h1, pow_succ']
      have h3_pos : 1 ≤ 3 ^ wordOnes tl := Nat.one_le_pow _ _ (by decide)
      have h2_pos : 1 ≤ 2 ^ tl.length := Nat.one_le_pow _ _ (by decide)
      nlinarith

private lemma remTwoBohm_unit (S m : ℕ) : IsUnit (-(3 : ZMod (2 ^ S)) ^ m) := by
  have hcop : Nat.Coprime (3 ^ m) (2 ^ S) := Nat.Coprime.pow m S (by decide)
  have hu : IsUnit ((3 : ZMod (2 ^ S)) ^ m) := by
    rw [show ((3 : ZMod (2 ^ S)) ^ m) = ((3 ^ m : ℕ) : ZMod (2 ^ S)) by push_cast; rfl]
    exact (ZMod.isUnit_iff_coprime (3 ^ m) (2 ^ S)).mpr hcop
  exact hu.neg

private lemma neg_three_pow_eq_sub_zmod2 (S m : ℕ) (hlt : 3 ^ m < 2 ^ S) :
    ((2 ^ S - 3 ^ m : ℕ) : ZMod (2 ^ S)) = -(3 : ZMod (2 ^ S)) ^ m := by
  have h2 : (2 : ZMod (2 ^ S)) ^ S = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ S)
  rw [Nat.cast_sub hlt.le]
  push_cast
  rw [h2, zero_sub]

private lemma two_pow_eq_sub_zmod3 (S m : ℕ) (hlt : 3 ^ m < 2 ^ S) :
    ((2 ^ S - 3 ^ m : ℕ) : ZMod (3 ^ m)) = (2 : ZMod (3 ^ m)) ^ S := by
  have h3 : (3 : ZMod (3 ^ m)) ^ m = 0 := by exact_mod_cast ZMod.natCast_self (3 ^ m)
  rw [Nat.cast_sub hlt.le]
  push_cast
  rw [h3, sub_zero]

private lemma remTwoBohm_eq_of_dvd (S m C r : ℕ) (hr : r < 2 ^ S)
    (hdvd : 2 ^ S ∣ 3 ^ m * r + C) : remTwoBohm S m C = r := by
  have : NeZero (2 ^ S) := ⟨(by positivity : 0 < 2 ^ S).ne'⟩
  have hu2 := remTwoBohm_unit S m
  have h0 : ((3 ^ m * r + C : ℕ) : ZMod (2 ^ S)) = 0 :=
    (ZMod.natCast_eq_zero_iff (3 ^ m * r + C) (2 ^ S)).mpr hdvd
  push_cast at h0
  have hC : (C : ZMod (2 ^ S)) = (-(3 : ZMod (2 ^ S)) ^ m) * (r : ZMod (2 ^ S)) :=
    eq_neg_of_add_eq_zero_right h0 |>.trans (by ring)
  unfold remTwoBohm
  rw [hC, ← mul_assoc, ZMod.inv_mul_of_unit _ hu2, one_mul, ZMod.val_natCast,
    Nat.mod_eq_of_lt hr]

private lemma remThreeBohm_eq_of_mod (S m C r : ℕ) (hr : r < 3 ^ m)
    (hmod : (2 ^ S * r) % 3 ^ m = C % 3 ^ m) : remThreeBohm S m C = r := by
  have : NeZero (3 ^ m) := ⟨(by positivity : 0 < 3 ^ m).ne'⟩
  have hu3 := two_pow_isUnit_zmod S m
  have hC : (C : ZMod (3 ^ m)) = (2 : ZMod (3 ^ m)) ^ S * (r : ZMod (3 ^ m)) := by
    have hz : ((2 ^ S * r : ℕ) : ZMod (3 ^ m)) = (C : ZMod (3 ^ m)) :=
      (ZMod.natCast_eq_natCast_iff' (2 ^ S * r) C (3 ^ m)).mpr hmod
    push_cast at hz
    exact hz.symm
  unfold remThreeBohm
  rw [hC, ← mul_assoc, ZMod.inv_mul_of_unit _ hu3, one_mul, ZMod.val_natCast,
    Nat.mod_eq_of_lt hr]

private def bohmFastAux : List Bool → ℕ × ℕ
  | [] => (0, 1)
  | b :: tl =>
    let res := bohmFastAux tl
    if b then (res.2 + 2 * res.1, 3 * res.2) else (2 * res.1, res.2)

private lemma bohmFastAux_eq : ∀ w : List Bool,
    bohmFastAux w = (bohmShortNum w, 3 ^ wordOnes w)
  | [] => by simp [bohmFastAux, bohmShortNum, wordOnes]
  | b :: tl => by
    rw [bohmFastAux, bohmFastAux_eq tl, bohmShortNum, wordOnes_cons]
    cases b
    · simp
    · simp only [↓reduceIte, Prod.mk.injEq, true_and]
      rw [add_comm 1, pow_succ']

private theorem sturmian65_word_cert :
    sturmian65Word.length = 65 ∧ wordOnes sturmian65Word = 41 ∧
      (bohmFastAux sturmian65Word).1 = 1075848852916425415018 := by
  decide

private theorem evader65_word_cert :
    wEvader65.length = 65 ∧ wordOnes wEvader65 = 41 ∧
      (bohmFastAux wEvader65).1 = 455344705857717359471 := by
  decide

private theorem sturmian65_cert :
    sturmian65Word.length = 65 ∧ wordOnes sturmian65Word = 41 ∧
      remTwoBohm 65 41 (bohmShortNum sturmian65Word) = 505460902900470770 ∧
      remThreeBohm 65 41 (bohmShortNum sturmian65Word) = 499699936385115704 ∧
      remTwoBohm 65 41 (bohmShortNum sturmian65Word) ≠
        remThreeBohm 65 41 (bohmShortNum sturmian65Word) := by
  rcases sturmian65_word_cert with ⟨h1, h2, hval⟩
  have hC : bohmShortNum sturmian65Word = 1075848852916425415018 := by
    have := congrArg Prod.fst (bohmFastAux_eq sturmian65Word)
    omega
  have h3 : 505460902900470770 < 2 ^ 65 := by norm_num
  have h4 : 2 ^ 65 ∣ 3 ^ 41 * 505460902900470770 + 1075848852916425415018 := by
    have hmod : (3 ^ 41 * 505460902900470770 + 1075848852916425415018) % 2 ^ 65 = 0 := by
      norm_num
    exact Nat.dvd_of_mod_eq_zero hmod
  have h5 : 499699936385115704 < 3 ^ 41 := by norm_num
  have h6 : (2 ^ 65 * 499699936385115704) % 3 ^ 41 = 1075848852916425415018 % 3 ^ 41 := by
    norm_num
  rw [← hC] at h4 h6
  have hr2 := remTwoBohm_eq_of_dvd 65 41 (bohmShortNum sturmian65Word) 505460902900470770 h3 h4
  have hr3 := remThreeBohm_eq_of_mod 65 41 (bohmShortNum sturmian65Word) 499699936385115704 h5 h6
  refine ⟨h1, h2, hr2, hr3, ?_⟩
  omega

private theorem evader65_cert :
    wEvader65.length = 65 ∧ wordOnes wEvader65 = 41 ∧
      remTwoBohm 65 41 (bohmShortNum wEvader65) = 24867563017469306747 ∧
      remThreeBohm 65 41 (bohmShortNum wEvader65) = 24584136154896846541 ∧
      remTwoBohm 65 41 (bohmShortNum wEvader65) ≠
        remThreeBohm 65 41 (bohmShortNum wEvader65) := by
  rcases evader65_word_cert with ⟨h1, h2, hval⟩
  have hC : bohmShortNum wEvader65 = 455344705857717359471 := by
    have := congrArg Prod.fst (bohmFastAux_eq wEvader65)
    omega
  have h3 : 24867563017469306747 < 2 ^ 65 := by norm_num
  have h4 : 2 ^ 65 ∣ 3 ^ 41 * 24867563017469306747 + 455344705857717359471 := by
    have hmod : (3 ^ 41 * 24867563017469306747 + 455344705857717359471) % 2 ^ 65 = 0 := by
      norm_num
    exact Nat.dvd_of_mod_eq_zero hmod
  have h5 : 24584136154896846541 < 3 ^ 41 := by norm_num
  have h6 : (2 ^ 65 * 24584136154896846541) % 3 ^ 41 = 455344705857717359471 % 3 ^ 41 := by
    norm_num
  rw [← hC] at h4 h6
  have hr2 := remTwoBohm_eq_of_dvd 65 41 (bohmShortNum wEvader65) 24867563017469306747 h3 h4
  have hr3 := remThreeBohm_eq_of_mod 65 41 (bohmShortNum wEvader65) 24584136154896846541 h5 h6
  refine ⟨h1, h2, hr2, hr3, ?_⟩
  omega

private theorem f2_nat_cert :
    (2 ^ 5 - 3 ^ 3) ∣ 95 ∧ 95 < (2 ^ 5 - 3 ^ 3) * 3 ^ 3 ∧
      19 < 2 ^ 5 ∧ 2 ^ 5 ∣ 3 ^ 3 * 19 + 95 ∧
      19 < 3 ^ 3 ∧ (2 ^ 5 * 19) % 3 ^ 3 = 95 % 3 ^ 3 := by
  decide

private theorem f2_cert :
    (2 ^ 5 - 3 ^ 3) ∣ 95 ∧ 95 < (2 ^ 5 - 3 ^ 3) * 3 ^ 3 ∧
      remTwoBohm 5 3 95 = 19 ∧ remThreeBohm 5 3 95 = 19 := by
  rcases f2_nat_cert with ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨h1, h2, remTwoBohm_eq_of_dvd 5 3 95 19 h3 h4, remThreeBohm_eq_of_mod 5 3 95 19 h5 h6⟩

/-- **Declaration 20 (`smooth_biradix_crt_cycle_iff_equal_remainders`):**
Exact equivalence `((2^S - 3^m) ∣ C ∧ C < (2^S - 3^m) * 3^m) ↔ remTwoBohm S m C = remThreeBohm S m C`
for `1 ≤ S, 1 ≤ m, 3^m < 2^S`, `C < 2^S * 3^m`, paired with kernel certificates refuting
Sturmian `(65, 41)` (`505460902900470770 ≠ 499699936385115704`) and `wEvader65`, and accepting
Foil `F2` (`d = 5, S = 5, m = 3, x₀ = 19, C = 95`, `rem = 19`). -/
theorem smooth_biradix_crt_cycle_iff_equal_remainders :
    (∀ S m C : ℕ, 1 ≤ S → 1 ≤ m → 3 ^ m < 2 ^ S → C < 2 ^ S * 3 ^ m →
      (((2 ^ S - 3 ^ m) ∣ C ∧ C < (2 ^ S - 3 ^ m) * 3 ^ m) ↔
        remTwoBohm S m C = remThreeBohm S m C)) ∧
    (sturmian65Word.length = 65 ∧ wordOnes sturmian65Word = 41 ∧
      remTwoBohm 65 41 (bohmShortNum sturmian65Word) = 505460902900470770 ∧
      remThreeBohm 65 41 (bohmShortNum sturmian65Word) = 499699936385115704 ∧
      remTwoBohm 65 41 (bohmShortNum sturmian65Word) ≠
        remThreeBohm 65 41 (bohmShortNum sturmian65Word)) ∧
    (wEvader65.length = 65 ∧ wordOnes wEvader65 = 41 ∧
      remTwoBohm 65 41 (bohmShortNum wEvader65) ≠
        remThreeBohm 65 41 (bohmShortNum wEvader65)) ∧
    ((2 ^ 5 - 3 ^ 3) ∣ 95 ∧ 95 < (2 ^ 5 - 3 ^ 3) * 3 ^ 3 ∧
      remTwoBohm 5 3 95 = 19 ∧ remThreeBohm 5 3 95 = 19) := by
  refine ⟨?_, sturmian65_cert,
    ⟨evader65_cert.1, evader65_cert.2.1, evader65_cert.2.2.2.2⟩, f2_cert⟩
  intro S m C _hS _hm hlt hC_lt
  let D := 2 ^ S - 3 ^ m
  have hD_pos : 1 ≤ D := Nat.sub_pos_of_lt hlt
  have h2S_pos : 0 < 2 ^ S := by positivity
  have h3m_pos : 0 < 3 ^ m := by positivity
  have : NeZero (2 ^ S) := ⟨h2S_pos.ne'⟩
  have : NeZero (3 ^ m) := ⟨h3m_pos.ne'⟩
  have hu2 := remTwoBohm_unit S m
  have hu3 := two_pow_isUnit_zmod S m
  constructor
  · rintro ⟨⟨x₀, hx₀⟩, hCD⟩
    have hx₀_lt3 : x₀ < 3 ^ m := by
      by_contra hge
      have hle : D * 3 ^ m ≤ D * x₀ := Nat.mul_le_mul_left D (by omega)
      dsimp only [D] at hle
      rw [← hx₀] at hle
      exact (Nat.not_lt_of_ge hle) hCD
    have hx₀_lt2 : x₀ < 2 ^ S := lt_trans hx₀_lt3 hlt
    have hrem2 : remTwoBohm S m C = x₀ := by
      unfold remTwoBohm
      have hC2 : (C : ZMod (2 ^ S)) = (-(3 : ZMod (2 ^ S)) ^ m) * (x₀ : ZMod (2 ^ S)) := by
        rw [hx₀, Nat.cast_mul, neg_three_pow_eq_sub_zmod2 S m hlt]
      rw [hC2, ← mul_assoc, ZMod.inv_mul_of_unit _ hu2, one_mul, ZMod.val_natCast,
        Nat.mod_eq_of_lt hx₀_lt2]
    have hrem3 : remThreeBohm S m C = x₀ := by
      unfold remThreeBohm
      have hC3 : (C : ZMod (3 ^ m)) = (2 : ZMod (3 ^ m)) ^ S * (x₀ : ZMod (3 ^ m)) := by
        rw [hx₀, Nat.cast_mul, two_pow_eq_sub_zmod3 S m hlt]
      rw [hC3, ← mul_assoc, ZMod.inv_mul_of_unit _ hu3, one_mul, ZMod.val_natCast,
        Nat.mod_eq_of_lt hx₀_lt3]
    exact hrem2.trans hrem3.symm
  · intro heq
    let x₀ := remThreeBohm S m C
    have hx₀_lt3 : x₀ < 3 ^ m := ZMod.val_lt _
    have hx₀_lt2 : x₀ < 2 ^ S := lt_trans hx₀_lt3 hlt
    have hrem2 : remTwoBohm S m C = x₀ := heq
    have hz2 : (-(3 : ZMod (2 ^ S)) ^ m)⁻¹ * (C : ZMod (2 ^ S)) = (x₀ : ZMod (2 ^ S)) := by
      have hv : ((-(3 : ZMod (2 ^ S)) ^ m)⁻¹ * (C : ZMod (2 ^ S))).val = (x₀ : ZMod (2 ^ S)).val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx₀_lt2]
        exact hrem2
      exact ZMod.val_injective (2 ^ S) hv
    have hz3 : ((2 : ZMod (3 ^ m)) ^ S)⁻¹ * (C : ZMod (3 ^ m)) = (x₀ : ZMod (3 ^ m)) := by
      have hv : (((2 : ZMod (3 ^ m)) ^ S)⁻¹ * (C : ZMod (3 ^ m))).val = (x₀ : ZMod (3 ^ m)).val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx₀_lt3]
        rfl
      exact ZMod.val_injective (3 ^ m) hv
    have hC2 : (C : ZMod (2 ^ S)) = ((D * x₀ : ℕ) : ZMod (2 ^ S)) := by
      have hm := congrArg (fun z => (-(3 : ZMod (2 ^ S)) ^ m) * z) hz2
      change (-(3 : ZMod (2 ^ S)) ^ m) * ((-(3 : ZMod (2 ^ S)) ^ m)⁻¹ * (C : ZMod (2 ^ S))) =
          (-(3 : ZMod (2 ^ S)) ^ m) * (x₀ : ZMod (2 ^ S)) at hm
      rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu2, one_mul] at hm
      rw [hm, Nat.cast_mul, neg_three_pow_eq_sub_zmod2 S m hlt]
    have hC3 : (C : ZMod (3 ^ m)) = ((D * x₀ : ℕ) : ZMod (3 ^ m)) := by
      have hm := congrArg (fun z => (2 : ZMod (3 ^ m)) ^ S * z) hz3
      change (2 : ZMod (3 ^ m)) ^ S * (((2 : ZMod (3 ^ m)) ^ S)⁻¹ * (C : ZMod (3 ^ m))) =
          (2 : ZMod (3 ^ m)) ^ S * (x₀ : ZMod (3 ^ m)) at hm
      rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu3, one_mul] at hm
      rw [hm, Nat.cast_mul, two_pow_eq_sub_zmod3 S m hlt]
    have hdvd2 : (2 ^ S : ℤ) ∣ (C : ℤ) - (D * x₀ : ℤ) := by
      have h : ((2 ^ S : ℕ) : ℤ) ∣ (C : ℤ) - (D * x₀ : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [Nat.cast_mul] at hC2
        exact sub_eq_zero.mpr hC2
      simpa using h
    have hdvd3 : (3 ^ m : ℤ) ∣ (C : ℤ) - (D * x₀ : ℤ) := by
      have h : ((3 ^ m : ℕ) : ℤ) ∣ (C : ℤ) - (D * x₀ : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [Nat.cast_mul] at hC3
        exact sub_eq_zero.mpr hC3
      simpa using h
    have hcop23 : IsCoprime (2 ^ S : ℤ) (3 ^ m : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow S m (by decide))
    have hdvd23 : (2 ^ S * 3 ^ m : ℤ) ∣ (C : ℤ) - (D * x₀ : ℤ) :=
      hcop23.mul_dvd hdvd2 hdvd3
    have hDx_lt : D * x₀ < 2 ^ S * 3 ^ m := by
      calc D * x₀ < D * 3 ^ m := Nat.mul_lt_mul_of_pos_left hx₀_lt3 hD_pos
        _ ≤ 2 ^ S * 3 ^ m := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have hC_nn : (0 : ℤ) ≤ (C : ℤ) := Int.natCast_nonneg C
    have hDx_nn : (0 : ℤ) ≤ (D : ℤ) * (x₀ : ℤ) := by positivity
    have hC_Z : (C : ℤ) < (2 ^ S * 3 ^ m : ℤ) := by exact_mod_cast hC_lt
    have hDx_Z : (D : ℤ) * (x₀ : ℤ) < (2 ^ S * 3 ^ m : ℤ) := by exact_mod_cast hDx_lt
    have hzero : (C : ℤ) - (D * x₀ : ℤ) = 0 := by
      obtain ⟨k, hk⟩ := hdvd23
      have hpos : (0 : ℤ) < (2 ^ S * 3 ^ m : ℤ) := by positivity
      have hlt_up : (2 ^ S * 3 ^ m : ℤ) * k < (2 ^ S * 3 ^ m : ℤ) * 1 := by linarith
      have hlt_lo : (2 ^ S * 3 ^ m : ℤ) * (-1) < (2 ^ S * 3 ^ m : ℤ) * k := by linarith
      have hk1 : k < 1 := lt_of_mul_lt_mul_left hlt_up hpos.le
      have hk2 : -1 < k := lt_of_mul_lt_mul_left hlt_lo hpos.le
      have hk0 : k = 0 := by omega
      rw [hk, hk0, mul_zero]
    have hC_eq : C = D * x₀ := by
      have : (C : ℤ) = (D * x₀ : ℤ) := sub_eq_zero.mp hzero
      exact_mod_cast this
    refine ⟨⟨x₀, hC_eq⟩, ?_⟩
    rw [hC_eq]
    exact Nat.mul_lt_mul_of_pos_left hx₀_lt3 hD_pos

/-! ## 2. Logarithmic `3`-Adic Tail-Pinch & Multi-Shift Amplification -/

/-- **Declaration 21 (`logarithmic_three_adic_tail_pinch_necessary_condition`):**
For `1 ≤ S`, `N ≤ wordOnes (shortcutItinerary S x₀)`, and `x₀ < 3^N`, any cycle seed `x₀`
with `Nat.iterate collatzShortcut S x₀ = x₀` obeys
`(((2 : ZMod (3^N))^S)⁻¹ * (bohmShortNum (shortcutItinerary S x₀) : ZMod (3^N))).val = x₀`. -/
theorem logarithmic_three_adic_tail_pinch_necessary_condition
    (S N x₀ : ℕ) (_hS : 1 ≤ S)
    (hN : N ≤ wordOnes (shortcutItinerary S x₀)) (hx₀ : x₀ < 3 ^ N)
    (hper : Nat.iterate collatzShortcut S x₀ = x₀) :
    (((2 : ZMod (3 ^ N)) ^ S)⁻¹ * (bohmShortNum (shortcutItinerary S x₀) : ZMod (3 ^ N))).val = x₀ := by
  have : NeZero (3 ^ N) := ⟨pow_ne_zero N (by decide)⟩
  have haff := collatz_orbit_affine_eq S x₀
  rw [hper] at haff
  have hcast : ((2 ^ S * x₀ : ℕ) : ZMod (3 ^ N)) =
      ((3 ^ wordOnes (shortcutItinerary S x₀) * x₀ + bohmShortNum (shortcutItinerary S x₀) : ℕ) :
        ZMod (3 ^ N)) := congrArg Nat.cast haff
  push_cast at hcast
  have h3m : (3 : ZMod (3 ^ N)) ^ wordOnes (shortcutItinerary S x₀) = 0 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hN
    have h3N : (3 : ZMod (3 ^ N)) ^ N = 0 := by exact_mod_cast ZMod.natCast_self (3 ^ N)
    rw [hd, pow_add, h3N, mul_zero]
  rw [h3m, zero_mul, zero_add] at hcast
  have hu := two_pow_isUnit_zmod S N
  have hinv := congrArg (fun z : ZMod (3 ^ N) => ((2 : ZMod (3 ^ N)) ^ S)⁻¹ * z) hcast
  change ((2 : ZMod (3 ^ N)) ^ S)⁻¹ * ((2 : ZMod (3 ^ N)) ^ S * (x₀ : ZMod (3 ^ N))) =
      ((2 : ZMod (3 ^ N)) ^ S)⁻¹ * (bohmShortNum (shortcutItinerary S x₀) : ZMod (3 ^ N)) at hinv
  rw [← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul] at hinv
  rw [← hinv, ZMod.val_natCast, Nat.mod_eq_of_lt hx₀]

private lemma shortcutItinerary_cycle_shift_wordOnes (S x₀ j : ℕ)
    (hper : Nat.iterate collatzShortcut S x₀ = x₀) :
    wordOnes (shortcutItinerary S (Nat.iterate collatzShortcut j x₀)) =
      wordOnes (shortcutItinerary S x₀) := by
  have hcount : ∀ T z, wordOnes (shortcutItinerary T z) =
      ((Finset.range T).filter (fun i => Nat.iterate collatzShortcut i z % 2 = 1)).card := by
    intro T
    induction T with
    | zero => intro z; simp [shortcutItinerary, wordOnes]
    | succ T ih =>
      intro z
      rw [shortcutItinerary, wordOnes_cons]
      have hpart : (Finset.range (T + 1)).filter (fun i => Nat.iterate collatzShortcut i z % 2 = 1) =
          (if z % 2 = 1 then {0} else ∅) ∪
            ((Finset.range T).filter (fun i => Nat.iterate collatzShortcut i (collatzShortcut z) % 2 = 1)).map
              ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext i
        cases i with
        | zero => by_cases hz : z % 2 = 1 <;> simp [hz]
        | succ k => by_cases hz : z % 2 = 1 <;> simp [hz, Function.iterate_succ_apply]
      rw [hpart, Finset.card_union_of_disjoint]
      · rw [Finset.card_map, ih (collatzShortcut z)]
        by_cases hz : z % 2 = 1 <;> simp [hz]
      · by_cases hz : z % 2 = 1 <;> simp [hz, Finset.disjoint_left]
  rw [hcount, hcount]
  have hmod_per : ∀ i, Nat.iterate collatzShortcut (i + j) x₀ =
      Nat.iterate collatzShortcut ((i + j) % S) x₀ := by
    intro i
    by_cases hS0 : S = 0
    · subst hS0; simp
    · have hS_pos : 0 < S := Nat.pos_of_ne_zero hS0
      have hmul_per : ∀ q, Nat.iterate collatzShortcut (q * S) x₀ = x₀ := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hper]
      have hdm := Nat.div_add_mod (i + j) S
      conv_lhs => rw [← hdm, add_comm, Function.iterate_add_apply, mul_comm, hmul_per]
  by_cases hS0 : S = 0
  · subst hS0; simp
  have hS_pos : 0 < S := Nat.pos_of_ne_zero hS0
  refine Finset.card_bij (fun i _ => (i + j) % S) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ hS_pos, ?_⟩
    rw [← hmod_per, Function.iterate_add_apply]
    exact hi.2
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
    have h1 : (i₁ + j) % S = (i₂ + j) % S := heq
    have h2 : i₁ ≡ i₂ [MOD S] := by
      have : i₁ + j ≡ i₂ + j [MOD S] := h1
      exact Nat.ModEq.add_right_cancel' j this
    rw [Nat.ModEq, Nat.mod_eq_of_lt hi₁.1, Nat.mod_eq_of_lt hi₂.1] at h2
    exact h2
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    let i := (r + S - j % S) % S
    have hi_lt : i < S := Nat.mod_lt _ hS_pos
    have hij : (i + j) % S = r := by
      have hj_lt : j % S < S := Nat.mod_lt _ hS_pos
      have hj_mod : j % S ≤ r + S := by omega
      have hmod1 : (i + j) % S = ((r + S - j % S) + j % S) % S := by
        dsimp only [i]
        have hme : (r + S - j % S) % S + j ≡ (r + S - j % S) + j % S [MOD S] :=
          Nat.ModEq.add (Nat.mod_modEq (r + S - j % S) S) (Nat.mod_modEq j S).symm
        exact hme
      rw [hmod1, Nat.sub_add_cancel hj_mod, Nat.add_mod_right, Nat.mod_eq_of_lt hr.1]
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, ?_⟩, hij⟩
    have h2 := hr.2
    rw [← hij, ← hmod_per, Function.iterate_add_apply] at h2
    exact h2

/-- **Declaration 22 (`single_atom_dyadic_shell_grain_floor_and_cycle_shift_amplification`):**
(a) Single-atom dyadic grain floor: for `2 ≤ B₀`, any subset `A ⊆ oddDyadicShell B₀` containing
    a seed satisfies `1 / (2 : ℝ) ^ (B₀ - 2) ≤ (A.card : ℝ) / ((oddDyadicShell B₀).card : ℝ)`.
(b) Cyclic-shift amplification & scale inversion: for any primitive shortcut cycle of minimal
    period `S ≥ 1` with `m = wordOnes (shortcutItinerary S x₀) ≥ 1`, `3^m < 2^S`, and all
    orbit states `< 3^m`, the `m` odd shifts along the cycle yield `m` distinct seeds `y_i`
    and numerators `C_i` satisfying `remTwoBohm S m C_i = remThreeBohm S m C_i = y_i`;
    moreover, under `HasTwoLogMeasure 5 C₅`, `((x₀ : ℝ) / (C₅ / 3)) ^ (1 / 6 : ℝ) ≤ (S : ℝ)`. -/
theorem single_atom_dyadic_shell_grain_floor_and_cycle_shift_amplification :
    (∀ B₀ : ℕ, 2 ≤ B₀ → ∀ A ⊆ oddDyadicShell B₀, A.Nonempty →
      1 / (2 : ℝ) ^ (B₀ - 2) ≤ (A.card : ℝ) / ((oddDyadicShell B₀).card : ℝ)) ∧
    (∀ (C₅ : ℝ) (_h5 : HasTwoLogMeasure 5 C₅) (S x₀ : ℕ),
      1 ≤ x₀ → 1 ≤ S → minimalShortcutPeriod x₀ = S →
      Nat.iterate collatzShortcut S x₀ = x₀ →
      (∀ t : ℕ, x₀ ≤ Nat.iterate collatzShortcut t x₀) →
      let m := wordOnes (shortcutItinerary S x₀)
      1 ≤ m → 3 ^ m < 2 ^ S → (∀ j < S, Nat.iterate collatzShortcut j x₀ < 3 ^ m) →
      (∃ (seeds : Fin m → ℕ) (Cs : Fin m → ℕ),
        Function.Injective seeds ∧ Function.Injective Cs ∧
        (∀ i : Fin m, remTwoBohm S m (Cs i) = remThreeBohm S m (Cs i) ∧
          remThreeBohm S m (Cs i) = seeds i)) ∧
      ((x₀ : ℝ) / (C₅ / 3)) ^ ((1 : ℝ) / 6) ≤ (S : ℝ)) := by
  constructor
  · intro B₀ hB₀ A hsub hne
    have hcard_shell : (oddDyadicShell B₀).card = 2 ^ (B₀ - 2) := by
      have hsub' : B₀ - 1 = (B₀ - 2) + 1 := by omega
      let lo := 2 ^ (B₀ - 2)
      let hi := 2 ^ (B₀ - 1)
      have hcard : (oddDyadicShell B₀).card = (Finset.Ico lo hi).card := by
        refine Finset.card_bij (fun x _ => (x - 1) / 2) ?_ ?_ ?_
        · intro x hx
          rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hx
          rw [Finset.mem_Ico]
          have h2lo : 2 * lo = 2 ^ (B₀ - 1) := by dsimp only [lo]; rw [hsub', pow_succ]; ring
          have h2hi : 2 * hi = 2 ^ B₀ := by dsimp only [hi]; rw [← pow_succ', show B₀ - 1 + 1 = B₀ by omega]
          omega
        · intro x₁ hx₁ x₂ hx₂ heq
          rw [oddDyadicShell, Finset.mem_filter] at hx₁ hx₂
          omega
        · intro u hu
          rw [Finset.mem_Ico] at hu
          refine ⟨2 * u + 1, ?_, by omega⟩
          rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico]
          have h2lo : 2 * lo = 2 ^ (B₀ - 1) := by dsimp only [lo]; rw [hsub', pow_succ]; ring
          have h2hi : 2 * hi = 2 ^ B₀ := by dsimp only [hi]; rw [← pow_succ', show B₀ - 1 + 1 = B₀ by omega]
          omega
      rw [hcard, Nat.card_Ico]
      dsimp only [hi, lo]
      rw [hsub', pow_succ']
      omega
    rw [hcard_shell]
    push_cast
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Finset.card_pos.mpr hne
  · intro C₅ h5 S x₀ hx₀ hS hmin_per hper hmin m hm hlt hbound
    have hcyc : HasCollatzCycleWith x₀ m S := by
      have hlen_pos : 1 ≤ S := hS
      let y : ℕ → ℕ := fun t => Nat.iterate collatzShortcut t x₀
      let oddIdx : Finset ℕ := (Finset.range S).filter (fun j => y j % 2 = 1)
      let evenIdx : Finset ℕ := (Finset.range S).filter (fun j => y j % 2 = 0)
      have hcard_odd : oddIdx.card = m := by
        have hgen : ∀ T z, ((Finset.range T).filter (fun j => Nat.iterate collatzShortcut j z % 2 = 1)).card =
            wordOnes (shortcutItinerary T z) := by
          intro T
          induction T with
          | zero => intro z; simp [shortcutItinerary, wordOnes]
          | succ T ih =>
            intro z
            rw [shortcutItinerary, wordOnes_cons]
            have hpart : (Finset.range (T + 1)).filter (fun j => Nat.iterate collatzShortcut j z % 2 = 1) =
                (if z % 2 = 1 then {0} else ∅) ∪
                  ((Finset.range T).filter (fun j => Nat.iterate collatzShortcut j (collatzShortcut z) % 2 = 1)).map
                    ⟨Nat.succ, Nat.succ_injective⟩ := by
              ext j
              cases j with
              | zero => by_cases hz : z % 2 = 1 <;> simp [hz]
              | succ k => by_cases hz : z % 2 = 1 <;> simp [hz, Function.iterate_succ_apply]
            rw [hpart, Finset.card_union_of_disjoint]
            · rw [Finset.card_map, ih (collatzShortcut z)]
              by_cases hz : z % 2 = 1 <;> simp [hz]
            · by_cases hz : z % 2 = 1 <;> simp [hz, Finset.disjoint_left]
        exact hgen S x₀
      have hpart_oe : oddIdx ∪ evenIdx = Finset.range S := by
        ext j; simp only [oddIdx, evenIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
      have hdisj : Disjoint oddIdx evenIdx := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [oddIdx, evenIdx, Finset.mem_filter] at h1 h2; omega
      have hprod_shift : ∏ j ∈ Finset.range S, y (j + 1) = ∏ j ∈ Finset.range S, y j := by
        obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' hlen_pos
        rw [Finset.prod_range_succ, Finset.prod_range_succ']
        have hyK1 : y (K + 1) = y 0 := by simpa [y] using hper
        rw [hyK1, mul_comm]
      have hprod_two : ∏ j ∈ Finset.range S, (2 * y (j + 1)) = 2 ^ S * ∏ j ∈ Finset.range S, y j := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hprod_shift]
      have hprod_step : ∏ j ∈ Finset.range S, (2 * y (j + 1)) =
          (∏ j ∈ oddIdx, (3 * y j + 1)) * ∏ j ∈ evenIdx, y j := by
        rw [← hpart_oe, Finset.prod_union hdisj]
        congr 1
        · refine Finset.prod_congr rfl fun j hj => ?_
          rw [Finset.mem_filter] at hj
          have hy1 : y (j + 1) = collatzShortcut (y j) := Function.iterate_succ_apply' collatzShortcut j x₀
          rw [hy1]; unfold collatzShortcut
          simp only [show ¬ (y j % 2 = 0) by omega, ↓reduceIte]; omega
        · refine Finset.prod_congr rfl fun j hj => ?_
          rw [Finset.mem_filter] at hj
          have hy1 : y (j + 1) = collatzShortcut (y j) := Function.iterate_succ_apply' collatzShortcut j x₀
          rw [hy1]; unfold collatzShortcut
          simp only [hj.2, ↓reduceIte]; omega
      have hprod_rhs : 2 ^ S * ∏ j ∈ Finset.range S, y j =
          (2 ^ S * ∏ j ∈ oddIdx, y j) * ∏ j ∈ evenIdx, y j := by
        rw [← hpart_oe, Finset.prod_union hdisj]; ring
      have heven_pos : 0 < ∏ j ∈ evenIdx, y j :=
        Finset.prod_pos fun j _ => lt_of_lt_of_le hx₀ (hmin j)
      have hodd_prod : ∏ j ∈ oddIdx, (3 * y j + 1) = 2 ^ S * ∏ j ∈ oddIdx, y j :=
        Nat.mul_right_cancel heven_pos (by rw [← hprod_step, hprod_two, hprod_rhs])
      let e : Fin m ≃o oddIdx := oddIdx.orderIsoOfFin hcard_odd
      refine ⟨hx₀, hm, hS, fun i => y (e i).1, fun i => hmin (e i).1, ?_⟩
      have he1 : ∏ i : Fin m, (3 * y (e i).1 + 1) = ∏ j ∈ oddIdx, (3 * y j + 1) :=
        (Fintype.prod_equiv e (fun i => 3 * y (e i).1 + 1) (fun (j : oddIdx) => 3 * y j.1 + 1)
          (fun _ => rfl)).trans (Finset.prod_coe_sort oddIdx (fun j => 3 * y j + 1))
      have he2 : ∏ i : Fin m, y (e i).1 = ∏ j ∈ oddIdx, y j :=
        (Fintype.prod_equiv e (fun i => y (e i).1) (fun (j : oddIdx) => y j.1)
          (fun _ => rfl)).trans (Finset.prod_coe_sort oddIdx (fun j => y j))
      rw [he1, he2, hodd_prod]
    have hcap := (collatz_cycle_kappa13_and_parametric_min_cap.1 5 C₅ h5 x₀ m S hcyc).2
    have h51 : (5 : ℝ) + 1 = 6 := by norm_num
    rw [h51] at hcap
    have hC5_pos : 0 < C₅ / 3 := by have := h5.2.1; positivity
    have hdiv : (x₀ : ℝ) / (C₅ / 3) ≤ (S : ℝ) ^ (6 : ℝ) := (div_le_iff₀ hC5_pos).mpr (by linarith)
    have hrpow : ((x₀ : ℝ) / (C₅ / 3)) ^ ((1 : ℝ) / 6) ≤ ((S : ℝ) ^ (6 : ℝ)) ^ ((1 : ℝ) / 6) :=
      Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) hC5_pos.le) hdiv (by positivity)
    have hS_nn : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
    have hsimp : ((S : ℝ) ^ (6 : ℝ)) ^ ((1 : ℝ) / 6) = (S : ℝ) := by
      rw [← Real.rpow_mul hS_nn]
      norm_num
    rw [hsimp] at hrpow
    refine ⟨?_, hrpow⟩
    let oddIdx : Finset ℕ := (Finset.range S).filter (fun j => Nat.iterate collatzShortcut j x₀ % 2 = 1)
    have hcard_odd : oddIdx.card = m := by
      have hgen : ∀ T z, ((Finset.range T).filter (fun j => Nat.iterate collatzShortcut j z % 2 = 1)).card =
          wordOnes (shortcutItinerary T z) := by
        intro T
        induction T with
        | zero => intro z; simp [shortcutItinerary, wordOnes]
        | succ T ih =>
          intro z
          rw [shortcutItinerary, wordOnes_cons]
          have hpart : (Finset.range (T + 1)).filter (fun j => Nat.iterate collatzShortcut j z % 2 = 1) =
              (if z % 2 = 1 then {0} else ∅) ∪
                ((Finset.range T).filter (fun j => Nat.iterate collatzShortcut j (collatzShortcut z) % 2 = 1)).map
                  ⟨Nat.succ, Nat.succ_injective⟩ := by
            ext j
            cases j with
            | zero => by_cases hz : z % 2 = 1 <;> simp [hz]
            | succ k => by_cases hz : z % 2 = 1 <;> simp [hz, Function.iterate_succ_apply]
          rw [hpart, Finset.card_union_of_disjoint]
          · rw [Finset.card_map, ih (collatzShortcut z)]
            by_cases hz : z % 2 = 1 <;> simp [hz]
          · by_cases hz : z % 2 = 1 <;> simp [hz, Finset.disjoint_left]
      exact hgen S x₀
    let e : Fin m ≃o oddIdx := oddIdx.orderIsoOfFin hcard_odd
    let seeds : Fin m → ℕ := fun i => Nat.iterate collatzShortcut (e i).1 x₀
    let Cs : Fin m → ℕ := fun i => bohmShortNum (shortcutItinerary S (seeds i))
    have hseeds_inj_le : ∀ i₁ i₂ : Fin m, (e i₁).1 ≤ (e i₂).1 → seeds i₁ = seeds i₂ → i₁ = i₂ := by
      intro i₁ i₂ hle heq
      have hi1 := Finset.mem_filter.mp (e i₁).2
      have hi2 := Finset.mem_filter.mp (e i₂).2
      have hlt1 : (e i₁).1 < S := (Finset.mem_range.mp hi1.1)
      have hlt2 : (e i₂).1 < S := (Finset.mem_range.mp hi2.1)
      by_cases heq_idx : (e i₁).1 = (e i₂).1
      · exact e.injective (Subtype.ext heq_idx)
      · exfalso
        let d := (e i₂).1 - (e i₁).1
        have hd_pos : 1 ≤ d := by omega
        have hd_lt : d < S := by omega
        have hper_d : Nat.iterate collatzShortcut d x₀ = x₀ := by
          have hshift1 : Nat.iterate collatzShortcut (e i₁).1 (Nat.iterate collatzShortcut d x₀) =
              Nat.iterate collatzShortcut (e i₂).1 x₀ := by
            rw [← Function.iterate_add_apply, show (e i₁).1 + d = (e i₂).1 by omega]
          have hiter_back : Nat.iterate collatzShortcut (S - (e i₁).1)
                (Nat.iterate collatzShortcut (e i₁).1 (Nat.iterate collatzShortcut d x₀)) =
              Nat.iterate collatzShortcut (S - (e i₁).1)
                (Nat.iterate collatzShortcut (e i₁).1 x₀) := by
            rw [hshift1]
            exact congrArg (Nat.iterate collatzShortcut (S - (e i₁).1)) heq.symm
          rw [← Function.iterate_add_apply (f := collatzShortcut) (S - (e i₁).1) (e i₁).1
                (Nat.iterate collatzShortcut d x₀),
              ← Function.iterate_add_apply (f := collatzShortcut) (S - (e i₁).1) (e i₁).1 x₀,
              show S - (e i₁).1 + (e i₁).1 = S by omega] at hiter_back
          have hcomm : Nat.iterate collatzShortcut S (Nat.iterate collatzShortcut d x₀) =
              Nat.iterate collatzShortcut d (Nat.iterate collatzShortcut S x₀) := by
            rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
          rw [hcomm, hper] at hiter_back
          exact hiter_back
        have hhex : ∃ T : ℕ, 1 ≤ T ∧ Nat.iterate collatzShortcut T x₀ = x₀ := ⟨S, hS, hper⟩
        have hmin_le : minimalShortcutPeriod x₀ ≤ d := by
          unfold minimalShortcutPeriod
          simp only [hhex, ↓reduceDIte]
          exact Nat.find_min' hhex ⟨hd_pos, hper_d⟩
        omega
    have hseeds_inj : Function.Injective seeds := by
      intro i₁ i₂ heq
      rcases le_total (e i₁).1 (e i₂).1 with hle | hle
      · exact hseeds_inj_le i₁ i₂ hle heq
      · exact (hseeds_inj_le i₂ i₁ hle heq.symm).symm
    have hrem_eq : ∀ i : Fin m, remTwoBohm S m (Cs i) = remThreeBohm S m (Cs i) ∧
        remThreeBohm S m (Cs i) = seeds i := by
      intro i
      have hi := Finset.mem_filter.mp (e i).2
      have hi_lt : (e i).1 < S := Finset.mem_range.mp hi.1
      have hy_per : Nat.iterate collatzShortcut S (seeds i) = seeds i := by
        dsimp [seeds]
        rw [← Function.iterate_add_apply, add_comm S, Function.iterate_add_apply, hper]
      have hm_eq : wordOnes (shortcutItinerary S (seeds i)) = m :=
        shortcutItinerary_cycle_shift_wordOnes S x₀ (e i).1 hper
      have hlen : (shortcutItinerary S (seeds i)).length = S := shortcutItinerary_length S _
      have hbs := (shortcut_bohm_sontacchi_iff_collatz_cycle (shortcutItinerary S (seeds i))
        (seeds i) (by omega) (by simpa [hlen, hm_eq] using hlt)).mp ⟨by simp [hlen], by simpa [hlen] using hy_per⟩
      have hC_eq : Cs i = (2 ^ S - 3 ^ m) * seeds i := by
        dsimp [Cs]
        rw [← hbs.2, hlen, hm_eq, mul_comm]
      have hy_lt3 : seeds i < 3 ^ m := hbound (e i).1 hi_lt
      have hD_pos : 1 ≤ 2 ^ S - 3 ^ m := Nat.sub_pos_of_lt hlt
      have hC_lt : Cs i < (2 ^ S - 3 ^ m) * 3 ^ m := by
        rw [hC_eq]
        exact Nat.mul_lt_mul_of_pos_left hy_lt3 hD_pos
      have hC_lt23 : Cs i < 2 ^ S * 3 ^ m :=
        lt_of_lt_of_le hC_lt (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      have hiff := (smooth_biradix_crt_cycle_iff_equal_remainders.1 S m (Cs i) hS hm hlt hC_lt23).mp
        ⟨⟨seeds i, hC_eq⟩, hC_lt⟩
      have : NeZero (3 ^ m) := ⟨(by positivity : 0 < 3 ^ m).ne'⟩
      have hrem3 : remThreeBohm S m (Cs i) = seeds i := by
        unfold remThreeBohm
        have hC3 : (Cs i : ZMod (3 ^ m)) = (2 : ZMod (3 ^ m)) ^ S * (seeds i : ZMod (3 ^ m)) := by
          rw [hC_eq, Nat.cast_mul, two_pow_eq_sub_zmod3 S m hlt]
        have hu3 := two_pow_isUnit_zmod S m
        rw [hC3, ← mul_assoc, ZMod.inv_mul_of_unit _ hu3, one_mul, ZMod.val_natCast,
          Nat.mod_eq_of_lt hy_lt3]
      exact ⟨hiff, hrem3⟩
    have hCs_inj : Function.Injective Cs := by
      intro i₁ i₂ heq
      have h1 := (hrem_eq i₁).2
      have h2 := (hrem_eq i₂).2
      rw [heq] at h1
      exact hseeds_inj (h1.symm.trans h2)
    exact ⟨seeds, Cs, hseeds_inj, hCs_inj, hrem_eq⟩

/-! ## 3. Side B Parseval Splitting & Side A Twisted Horner / Signed Dual Bridge -/

/-- Additive Fourier character on `ZMod Q`. -/
noncomputable def zmodCharQ (Q : ℕ) (ξ x : ZMod Q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((ξ.val * x.val : ℕ) : ℂ) / (Q : ℂ))

/-- Additive Fourier transform of `f : ZMod Q → ℝ` at frequency `ξ`. -/
noncomputable def fourierZMod (Q : ℕ) [NeZero Q] (f : ZMod Q → ℝ) (ξ : ZMod Q) : ℂ :=
  ∑ x : ZMod Q, (f x : ℂ) * zmodCharQ Q ξ x

private lemma exp_mod_Q (Q m : ℕ) (hQ : 1 ≤ Q) :
    Complex.exp (2 * Real.pi * Complex.I * ((m % Q : ℕ) : ℂ) / (Q : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (Q : ℂ)) := by
  have hQ_ne : (Q : ℂ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
  have hdiv : m % Q + (m / Q) * Q = m := Nat.mod_add_div' m Q
  have hdivC : ((m % Q : ℕ) : ℂ) + ((m / Q : ℕ) : ℂ) * (Q : ℂ) = (m : ℂ) := by exact_mod_cast hdiv
  have hsplit : 2 * Real.pi * Complex.I * (m : ℂ) / (Q : ℂ) =
      2 * Real.pi * Complex.I * ((m % Q : ℕ) : ℂ) / (Q : ℂ) +
        ((m / Q : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [← hdivC]; field_simp [hQ_ne]
  rw [hsplit, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

private lemma zmodCharQ_add (Q : ℕ) [NeZero Q] (hQ : 1 ≤ Q) (ξ a b : ZMod Q) :
    zmodCharQ Q ξ (a + b) = zmodCharQ Q ξ a * zmodCharQ Q ξ b := by
  unfold zmodCharQ
  rw [ZMod.val_add, ← exp_mod_Q Q (ξ.val * ((a.val + b.val) % Q)) hQ, Nat.mul_mod_mod,
    exp_mod_Q Q (ξ.val * (a.val + b.val)) hQ]
  have hQ_ne : (Q : ℂ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
  have hsplit : 2 * Real.pi * Complex.I * ((ξ.val * (a.val + b.val) : ℕ) : ℂ) / (Q : ℂ) =
      2 * Real.pi * Complex.I * ((ξ.val * a.val : ℕ) : ℂ) / (Q : ℂ) +
      2 * Real.pi * Complex.I * ((ξ.val * b.val : ℕ) : ℂ) / (Q : ℂ) := by
    push_cast; field_simp [hQ_ne]
  rw [hsplit, Complex.exp_add]

private lemma zmodCharQ_conj (Q : ℕ) [NeZero Q] (hQ : 1 ≤ Q) (ξ x : ZMod Q) :
    starRingEnd ℂ (zmodCharQ Q ξ x) = zmodCharQ Q ξ (-x) := by
  have hnorm : ‖zmodCharQ Q ξ x‖ = 1 := by
    unfold zmodCharQ
    rw [show 2 * Real.pi * Complex.I * ((ξ.val * x.val : ℕ) : ℂ) / (Q : ℂ) =
      (((2 * Real.pi * ((ξ.val * x.val : ℕ) : ℝ) / (Q : ℝ)) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hmul_conj : zmodCharQ Q ξ x * starRingEnd ℂ (zmodCharQ Q ξ x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hmul_neg : zmodCharQ Q ξ x * zmodCharQ Q ξ (-x) = 1 := by
    rw [← zmodCharQ_add Q hQ ξ x (-x), add_neg_cancel]
    unfold zmodCharQ; simp
  have hne : zmodCharQ Q ξ x ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (hmul_conj.trans hmul_neg.symm)

private lemma zmodCharQ_sum_orthog (Q : ℕ) [NeZero Q] (hQ : 1 ≤ Q) (d : ZMod Q) :
    ∑ ξ : ZMod Q, zmodCharQ Q ξ d = if d = 0 then (Q : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp only [zmodCharQ, ZMod.val_zero, mul_zero, Nat.cast_zero, zero_div, Complex.exp_zero,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, ↓reduceIte]
  · simp only [hd, ↓reduceIte]
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d.val : ℂ) / (Q : ℂ))
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hQ_ne : (Q : ℂ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
      have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hk_eq : (d.val : ℂ) = (k : ℂ) * (Q : ℂ) := by
        apply mul_left_cancel₀ h2pi_ne
        calc (2 * Real.pi * Complex.I) * (d.val : ℂ)
            = (2 * Real.pi * Complex.I * (d.val : ℂ) / (Q : ℂ)) * (Q : ℂ) := by field_simp [hQ_ne]
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) * (Q : ℂ) := congrArg (· * (Q : ℂ)) hk
          _ = (2 * Real.pi * Complex.I) * ((k : ℂ) * (Q : ℂ)) := by ring
      have hkZ : (d.val : ℤ) = k * (Q : ℤ) := by exact_mod_cast hk_eq
      have hd_pos : 0 < d.val := by
        by_contra h0
        have : d.val = 0 := by omega
        exact hd ((ZMod.val_eq_zero d).mp this)
      have hd_lt : d.val < Q := ZMod.val_lt d
      have h1 : (0 : ℤ) < k * (Q : ℤ) := by omega
      have h2 : k * (Q : ℤ) < (Q : ℤ) := by omega
      have hk_pos : 0 < k := pos_of_mul_pos_left h1 (by omega)
      nlinarith
    have hsum_eq : ∑ ξ : ZMod Q, zmodCharQ Q ξ d = ∑ k ∈ Finset.range Q, ζ ^ k := by
      let f : Fin Q → ZMod Q := fun k => (k.1 : ZMod Q)
      have hbij : Function.Bijective f := by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨fun k₁ k₂ heq => ?_, by simp [ZMod.card]⟩
        have hz := congrArg ZMod.val heq
        dsimp only [f] at hz
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt k₁.isLt,
          Nat.mod_eq_of_lt k₂.isLt] at hz
        exact Fin.ext hz
      let e : Fin Q ≃ ZMod Q := Equiv.ofBijective f hbij
      rw [← Fintype.sum_equiv e (fun k => ζ ^ k.1) (fun ξ => zmodCharQ Q ξ d) ?_]
      · exact Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) Q
      · intro k
        have hek : e k = (k.1 : ZMod Q) := rfl
        rw [hek]
        dsimp only [zmodCharQ, ζ]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt, ← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
    rw [hsum_eq, geom_sum_eq hζ_ne1]
    have hζQ : ζ ^ Q = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have hQ_ne : (Q : ℂ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
      have heq : (Q : ℂ) * (2 * Real.pi * Complex.I * (d.val : ℂ) / (Q : ℂ)) =
          (d.val : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hQ_ne]
      rw [heq, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    rw [hζQ, sub_self, zero_div]

private theorem singleton_splitting_general (B H r : ℕ) (hHB : H ≤ B) (hr : r < 2 ^ H) :
    ((Finset.range (2 ^ (B - H))).image
      (fun u => shortcutItinerary B (r + 2 ^ H * u))).card = 2 ^ (B - H) := by
  rw [Finset.card_image_of_injOn]
  · simp
  · intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.coe_range, Set.mem_Iio] at hu₁ hu₂
    have hlt1 : r + 2 ^ H * u₁ < 2 ^ B := by
      have h1 : r + 2 ^ H * u₁ < 2 ^ H + 2 ^ H * u₁ := by omega
      have h2 : 2 ^ H * (u₁ + 1) ≤ 2 ^ H * 2 ^ (B - H) := Nat.mul_le_mul_left _ hu₁
      rw [← pow_add, Nat.add_sub_cancel' hHB] at h2
      linarith
    have hlt2 : r + 2 ^ H * u₂ < 2 ^ B := by
      have h1 : r + 2 ^ H * u₂ < 2 ^ H + 2 ^ H * u₂ := by omega
      have h2 : 2 ^ H * (u₂ + 1) ≤ 2 ^ H * 2 ^ (B - H) := Nat.mul_le_mul_left _ hu₂
      rw [← pow_add, Nat.add_sub_cancel' hHB] at h2
      linarith
    have heq_seed := shortcutItinerary_injective_on_mod B hlt1 hlt2 heq
    have hmul_eq : 2 ^ H * u₁ = 2 ^ H * u₂ := by omega
    exact Nat.mul_left_cancel (by positivity) hmul_eq

private theorem singleton_splitting_10_4_cert :
    ∀ r ∈ Finset.range 16,
      ((Finset.range 64).image (fun u => shortcutItinerary 10 (r + 16 * u))).card = 64 := by
  intro r hr
  rw [Finset.mem_range] at hr
  simpa using singleton_splitting_general 10 4 r (by decide) hr

/-- **Declaration 23 (`parseval_singleton_splitting_barrier_and_signed_convolution_bridge`):**
(a) Side B: singleton parity-word splitting of `r + 2^H * u` at step `B` (`64/64` at `B = 10, H = 4`
    by `decide`) and exact `ZMod Q` Parseval identity `∑_{ξ ≠ 0} ‖S ξ‖^2 = M * (Q - M)`,
    forcing `∃ ξ ≠ 0, M * (Q - M) / (Q - 1) ≤ ‖S ξ‖^2` for any `2 ≤ Q` and `A : Finset (ZMod Q)`;
(b) Side A: exact twisted Horner identity
    `bohmShortNum (w₁ ++ w₂) = 3^(wordOnes w₂) * bohmShortNum w₁ + 2^(w₁.length) * bohmShortNum w₂`
    and signed dual majorant criterion: if `1 ≤ Φ x` on `A`, `0 ≤ Φ`, `0 ≤ μ`, `∑ μ = 1`, and
    `((1 / Q) * ∑ ξ, starRingEnd ℂ (fourierZMod Q Φ ξ) * fourierZMod Q μ ξ).re < 1`,
    then `∑ x ∈ A, μ x < 1`. -/
theorem parseval_singleton_splitting_barrier_and_signed_convolution_bridge :
    ((∀ r ∈ Finset.range 16,
        ((Finset.range 64).image (fun u => shortcutItinerary 10 (r + 16 * u))).card = 64) ∧
      (∀ B H r : ℕ, H ≤ B → r < 2 ^ H →
        ((Finset.range (2 ^ (B - H))).image
          (fun u => shortcutItinerary B (r + 2 ^ H * u))).card = 2 ^ (B - H)) ∧
      (∀ (Q : ℕ) [NeZero Q] (_hQ : 2 ≤ Q) (A : Finset (ZMod Q)),
        let M : ℝ := (A.card : ℝ)
        let S : ZMod Q → ℂ := fun ξ => ∑ a ∈ A, zmodCharQ Q ξ a
        (∑ ξ ∈ (Finset.univ : Finset (ZMod Q)).erase 0, ‖S ξ‖ ^ 2 = M * ((Q : ℝ) - M)) ∧
        (∃ ξ : ZMod Q, ξ ≠ 0 ∧ M * ((Q : ℝ) - M) / ((Q : ℝ) - 1) ≤ ‖S ξ‖ ^ 2))) ∧
    ((∀ w₁ w₂ : List Bool,
        bohmShortNum (w₁ ++ w₂) =
          3 ^ wordOnes w₂ * bohmShortNum w₁ + 2 ^ w₁.length * bohmShortNum w₂) ∧
      (∀ (Q : ℕ) [NeZero Q] (_hQ : 1 ≤ Q) (A : Finset (ZMod Q)) (Φ μ : ZMod Q → ℝ),
        (∀ x, 0 ≤ Φ x) → (∀ x ∈ A, 1 ≤ Φ x) →
        (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
        ((1 / (Q : ℂ)) * ∑ ξ : ZMod Q,
          starRingEnd ℂ (fourierZMod Q Φ ξ) * fourierZMod Q μ ξ).re < 1 →
        ∑ x ∈ A, μ x < 1)) := by
  refine ⟨⟨singleton_splitting_10_4_cert, singleton_splitting_general, ?_⟩, ⟨?_, ?_⟩⟩
  · intro Q _inst hQ A
    have hQ1 : 1 ≤ Q := by omega
    let M : ℝ := (A.card : ℝ)
    let S : ZMod Q → ℂ := fun ξ => ∑ a ∈ A, zmodCharQ Q ξ a
    have hsum_all : (∑ ξ : ZMod Q, ‖S ξ‖ ^ 2 : ℝ) = (Q : ℝ) * M := by
      have hC : (∑ ξ : ZMod Q, ((‖S ξ‖ ^ 2 : ℝ) : ℂ)) = ((Q : ℂ) * (M : ℂ)) := by
        have hnorm_sq : ∀ ξ : ZMod Q, ((‖S ξ‖ ^ 2 : ℝ) : ℂ) = S ξ * starRingEnd ℂ (S ξ) := by
          intro ξ
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp_rw [hnorm_sq]
        have hprod : ∀ ξ : ZMod Q,
            S ξ * starRingEnd ℂ (S ξ) = ∑ a ∈ A, ∑ b ∈ A, zmodCharQ Q ξ (a - b) := by
          intro ξ
          dsimp only [S]
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [zmodCharQ_conj Q hQ1, ← zmodCharQ_add Q hQ1, sub_eq_add_neg]
        simp_rw [hprod]
        rw [Finset.sum_comm]
        have hcomm : (∑ a ∈ A, ∑ ξ : ZMod Q, ∑ b ∈ A, zmodCharQ Q ξ (a - b)) =
            ∑ a ∈ A, ∑ b ∈ A, ∑ ξ : ZMod Q, zmodCharQ Q ξ (a - b) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hcomm]
        have hdiag : ∀ a ∈ A, (∑ b ∈ A, ∑ ξ : ZMod Q, zmodCharQ Q ξ (a - b)) = (Q : ℂ) := by
          intro a ha
          simp_rw [zmodCharQ_sum_orthog Q hQ1]
          have heq_ite : (∑ b ∈ A, if a - b = 0 then (Q : ℂ) else 0) =
              ∑ b ∈ A, if b = a then (Q : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            simp [sub_eq_zero, eq_comm]
          rw [heq_ite, Finset.sum_ite_eq']
          simp only [ha, ↓reduceIte]
        calc ∑ a ∈ A, ∑ b ∈ A, ∑ ξ : ZMod Q, zmodCharQ Q ξ (a - b)
            = ∑ _a ∈ A, (Q : ℂ) := Finset.sum_congr rfl hdiag
          _ = (A.card : ℂ) * (Q : ℂ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = (Q : ℂ) * (M : ℂ) := by
            rw [show (M : ℂ) = (A.card : ℂ) by dsimp only [M]; norm_cast]
            ring
      exact_mod_cast hC
    have hS0 : ‖S 0‖ ^ 2 = M ^ 2 := by
      have hS0C : S 0 = (M : ℂ) := by
        dsimp only [S, M]
        have hz : ∀ a ∈ A, zmodCharQ Q 0 a = 1 := fun a _ => by
          unfold zmodCharQ; simp
        rw [Finset.sum_congr rfl hz, Finset.sum_const, nsmul_eq_mul, mul_one]
        norm_cast
      rw [hS0C, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    have hsplit : ∑ ξ : ZMod Q, ‖S ξ‖ ^ 2 =
        ‖S 0‖ ^ 2 + ∑ ξ ∈ (Finset.univ : Finset (ZMod Q)).erase 0, ‖S ξ‖ ^ 2 :=
      (Finset.add_sum_erase _ (fun ξ => ‖S ξ‖ ^ 2) (Finset.mem_univ (0 : ZMod Q))).symm
    have herase_eq : ∑ ξ ∈ (Finset.univ : Finset (ZMod Q)).erase 0, ‖S ξ‖ ^ 2 =
        M * ((Q : ℝ) - M) := by
      linarith [hsum_all, hS0, hsplit]
    refine ⟨herase_eq, ?_⟩
    let E : Finset (ZMod Q) := (Finset.univ : Finset (ZMod Q)).erase 0
    have hE_card : E.card = Q - 1 := by
      dsimp only [E]
      rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod Q)), Finset.card_univ, ZMod.card]
    have hE_ne : E.Nonempty := by
      rw [← Finset.card_pos, hE_card]
      omega
    obtain ⟨ξ, hξ_mem, hξ_max⟩ := Finset.exists_max_image E (fun ξ => ‖S ξ‖ ^ 2) hE_ne
    have hsum_le : ∑ η ∈ E, ‖S η‖ ^ 2 ≤ (E.card : ℝ) * ‖S ξ‖ ^ 2 := by
      calc ∑ η ∈ E, ‖S η‖ ^ 2 ≤ ∑ _η ∈ E, ‖S ξ‖ ^ 2 := Finset.sum_le_sum fun η hη => hξ_max η hη
        _ = (E.card : ℝ) * ‖S ξ‖ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    have hQ1_pos : (0 : ℝ) < (Q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
      linarith
    have hE_card_R : (E.card : ℝ) = (Q : ℝ) - 1 := by
      rw [hE_card, Nat.cast_sub hQ1]; norm_num
    rw [herase_eq, hE_card_R] at hsum_le
    refine ⟨ξ, (Finset.mem_erase.mp hξ_mem).1, ?_⟩
    exact (div_le_iff₀ hQ1_pos).mpr (by linarith)
  · intro w₁ w₂
    induction w₁ with
    | nil => simp [bohmShortNum]
    | cons b tl ih =>
      rw [List.cons_append, bohmShortNum, bohmShortNum, ih, List.length_cons]
      have hwo : wordOnes (tl ++ w₂) = wordOnes tl + wordOnes w₂ := by
        unfold wordOnes
        exact List.count_append
      rw [hwo]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        rw [pow_succ']
        ring
      · simp only [↓reduceIte]
        rw [pow_add, pow_succ']
        ring
  · intro Q _inst hQ A Φ μ hΦ_nn hΦ_A hμ_nn _hμ_sum hdual
    have hplanch : ((1 / (Q : ℂ)) * ∑ ξ : ZMod Q,
        starRingEnd ℂ (fourierZMod Q Φ ξ) * fourierZMod Q μ ξ) =
        ((∑ x : ZMod Q, Φ x * μ x : ℝ) : ℂ) := by
      have hprod : ∀ ξ : ZMod Q,
          starRingEnd ℂ (fourierZMod Q Φ ξ) * fourierZMod Q μ ξ =
            ∑ x : ZMod Q, ∑ y : ZMod Q, (Φ x : ℂ) * (μ y : ℂ) * zmodCharQ Q ξ (y - x) := by
        intro ξ
        unfold fourierZMod
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [map_mul, Complex.conj_ofReal, zmodCharQ_conj Q hQ]
        have hmul_char : zmodCharQ Q ξ (-x) * zmodCharQ Q ξ y = zmodCharQ Q ξ (y - x) := by
          rw [← zmodCharQ_add Q hQ, add_comm, sub_eq_add_neg]
        rw [← hmul_char]
        ring
      simp_rw [hprod]
      rw [Finset.sum_comm]
      have hcomm : (∑ x : ZMod Q, ∑ ξ : ZMod Q, ∑ y : ZMod Q,
          (Φ x : ℂ) * (μ y : ℂ) * zmodCharQ Q ξ (y - x)) =
          ∑ x : ZMod Q, ∑ y : ZMod Q, ∑ ξ : ZMod Q,
          (Φ x : ℂ) * (μ y : ℂ) * zmodCharQ Q ξ (y - x) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hcomm]
      have hinner : ∀ x : ZMod Q,
          (∑ y : ZMod Q, ∑ ξ : ZMod Q, (Φ x : ℂ) * (μ y : ℂ) * zmodCharQ Q ξ (y - x)) =
            (Q : ℂ) * ((Φ x : ℂ) * (μ x : ℂ)) := by
        intro x
        have hy : ∀ y : ZMod Q,
            (∑ ξ : ZMod Q, (Φ x : ℂ) * (μ y : ℂ) * zmodCharQ Q ξ (y - x)) =
              if y = x then (Q : ℂ) * ((Φ x : ℂ) * (μ x : ℂ)) else 0 := by
          intro y
          rw [← Finset.mul_sum, zmodCharQ_sum_orthog Q hQ (y - x)]
          by_cases hyx : y = x
          · subst hyx; simp; ring
          · have hne : y - x ≠ 0 := sub_ne_zero.mpr hyx
            simp [hyx, hne]
        simp_rw [hy]
        simp
      simp_rw [hinner, ← Finset.mul_sum]
      have hQ_ne : (Q : ℂ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
      rw [← mul_assoc, one_div_mul_cancel hQ_ne, one_mul]
      push_cast
      rfl
    have hreal : ∑ x : ZMod Q, Φ x * μ x < 1 := by
      have hre : ((1 / (Q : ℂ)) * ∑ ξ : ZMod Q,
          starRingEnd ℂ (fourierZMod Q Φ ξ) * fourierZMod Q μ ξ).re =
          ∑ x : ZMod Q, Φ x * μ x := by
        rw [hplanch, Complex.ofReal_re]
      linarith
    have hA_le : ∑ x ∈ A, μ x ≤ ∑ x : ZMod Q, Φ x * μ x := by
      have h1 : ∑ x ∈ A, μ x ≤ ∑ x ∈ A, Φ x * μ x := by
        refine Finset.sum_le_sum fun x hx => ?_
        exact le_mul_of_one_le_left (hμ_nn x) (hΦ_A x hx)
      have h2 : ∑ x ∈ A, Φ x * μ x ≤ ∑ x : ZMod Q, Φ x * μ x :=
        Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (hΦ_nn x) (hμ_nn x)
      exact h1.trans h2
    exact lt_of_le_of_lt hA_le hreal

/-! ## 4. Phase 2 Smooth Bi-Radix Synthesis -/

/-- **Declaration 24 (`phase2_smooth_biradix_open_gap_tier3a_synthesis`):**
Grand synthesis of Phase 2 (Declarations 19–23):
1. Unit-slope translation barrier mod prime `q ∣ (2^S - 3^m)`;
2. Smooth bi-radix CRT equivalence (`remTwoBohm = remThreeBohm`) + `(65, 41)` Sturmian / `wEvader65`
   refutation and `F2` (`19, 95`) acceptance;
3. `3`-adic tail-pinch seed recovery for `x₀ < 3^N`;
4. Single-atom dyadic grain floor `1 / 2^(B₀ - 2)` vs `m`-shift amplification & scale inversion;
5. Side B (`64/64` at `(10, 4)` + Parseval lower bound) and Side A (twisted Horner + signed dual
   majorant criterion `< 1`). -/
theorem phase2_smooth_biradix_open_gap_tier3a_synthesis :
    (∀ q S m : ℕ, Nat.Prime q → 3 ^ m < 2 ^ S → q ∣ (2 ^ S - 3 ^ m) →
      ∀ C : ZMod q, (2 : ZMod q) ^ S = (3 : ZMod q) ^ m ∧
        ∀ z : ZMod q, ((2 : ZMod q) ^ S)⁻¹ * ((3 : ZMod q) ^ m * z + C) =
          z + ((2 : ZMod q) ^ S)⁻¹ * C) ∧
    (∀ S m C : ℕ, 1 ≤ S → 1 ≤ m → 3 ^ m < 2 ^ S → C < 2 ^ S * 3 ^ m →
      (((2 ^ S - 3 ^ m) ∣ C ∧ C < (2 ^ S - 3 ^ m) * 3 ^ m) ↔
        remTwoBohm S m C = remThreeBohm S m C)) ∧
    (remTwoBohm 65 41 (bohmShortNum sturmian65Word) ≠
        remThreeBohm 65 41 (bohmShortNum sturmian65Word) ∧
      remTwoBohm 65 41 (bohmShortNum wEvader65) ≠
        remThreeBohm 65 41 (bohmShortNum wEvader65) ∧
      remTwoBohm 5 3 95 = 19 ∧ remThreeBohm 5 3 95 = 19) ∧
    (∀ S N x₀ : ℕ, 1 ≤ S → N ≤ wordOnes (shortcutItinerary S x₀) → x₀ < 3 ^ N →
      Nat.iterate collatzShortcut S x₀ = x₀ →
      (((2 : ZMod (3 ^ N)) ^ S)⁻¹ * (bohmShortNum (shortcutItinerary S x₀) : ZMod (3 ^ N))).val = x₀) ∧
    (∀ B₀ : ℕ, 2 ≤ B₀ → ∀ A ⊆ oddDyadicShell B₀, A.Nonempty →
      1 / (2 : ℝ) ^ (B₀ - 2) ≤ (A.card : ℝ) / ((oddDyadicShell B₀).card : ℝ)) ∧
    ((∀ r ∈ Finset.range 16,
        ((Finset.range 64).image (fun u => shortcutItinerary 10 (r + 16 * u))).card = 64) ∧
      (∀ w₁ w₂ : List Bool,
        bohmShortNum (w₁ ++ w₂) =
          3 ^ wordOnes w₂ * bohmShortNum w₁ + 2 ^ w₁.length * bohmShortNum w₂) ∧
      (∀ (Q : ℕ) [NeZero Q] (_hQ : 1 ≤ Q) (A : Finset (ZMod Q)) (Φ μ : ZMod Q → ℝ),
        (∀ x, 0 ≤ Φ x) → (∀ x ∈ A, 1 ≤ Φ x) →
        (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
        ((1 / (Q : ℂ)) * ∑ ξ : ZMod Q,
          starRingEnd ℂ (fourierZMod Q Φ ξ) * fourierZMod Q μ ξ).re < 1 →
        ∑ x ∈ A, μ x < 1)) := by
  have h19 := fun q S m hq hlt hdvd C =>
    prime_divisor_fixed_word_slope_one_translation_barrier q S m hq hlt hdvd C
  have h20 := smooth_biradix_crt_cycle_iff_equal_remainders
  have h22 := single_atom_dyadic_shell_grain_floor_and_cycle_shift_amplification
  have h23 := parseval_singleton_splitting_barrier_and_signed_convolution_bridge
  refine ⟨fun q S m hq hlt hdvd C => ⟨(h19 q S m hq hlt hdvd C).2.1, (h19 q S m hq hlt hdvd C).2.2.1⟩,
    h20.1, ⟨h20.2.1.2.2.2.2, h20.2.2.1.2.2, h20.2.2.2.2.2.1, h20.2.2.2.2.2.2⟩,
    fun S N x₀ hS hN hx₀ hper => logarithmic_three_adic_tail_pinch_necessary_condition S N x₀ hS hN hx₀ hper,
    h22.1, ⟨h23.1.1, h23.2.1, h23.2.2⟩⟩

end PostTaoBridge.SmoothBiRadixCrtTailPinch
