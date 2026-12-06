/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AdjacentSwapChristoffelReduction

/-!
# Campaign 13 Track 13A Part 1: Sturmian Swap `{2, 3}`-Valuation Sieve & Quotient Gap

Sharpens the adjacent-swap 3-term `{2, 3}`-unit divisibility condition
`(2^S - 3^A) ∣ sturmianSwapY A S c r A_r jStar ε` from
`AdjacentSwapChristoffelReduction`:
- `sturmianSwapYRed`: `{2, 3}`-stripped positive odd `3`-coprime core of `|sturmianSwapY|`;
- `sturmianSwapY_sharp_three_mul_two_pow_and_val_floor`: halves the Archimedean ceiling to
  `|sturmianSwapY| < 3 * 2^S`, proves universal `3`-adic valuation divisibility
  `3 ^ min (A - jStar) A_r ∣ sturmianSwapY` (`min ≥ 1`), characterises evenness
  `2 ∣ Y ↔ mechPos = 0`, and eliminates all `mechPos = 0` swaps unconditionally;
- `adjacent_swap_coprime_six_quotient_gap_and_subconvergent_exclusion`: proves `gcd(Y_red, 6) = 1`,
  deduces the quotient gap `Y_red = D ∨ 5 * D ≤ Y_red` (ruling out `q ∈ {2, 3, 4}`), and
  excludes every sub-convergent swap with `2 * 3^A ≤ 2^S`;
- `adjacent_swap_logarithmic_shift_window_compression`: compresses the valuation shift index to
  `min (A - jStar) A_r ≤ 9 * Nat.log 2 S + 130` via Padé `κ = 14`.
-/

namespace CollatzAnalytic.SturmianSwapTwoThreeValuationSieve

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ChristoffelClosedFormModD
open CollatzAnalytic.AdjacentSwapChristoffelReduction

/-! ## 1. `{2, 3}`-Stripped Core `sturmianSwapYRed` & Sharp Archimedean Bound -/

/-- `{2, 3}`-free positive core obtained by dividing `(sturmianSwapY ...).natAbs` by
its exact `2`-adic and `3`-adic parts. -/
def sturmianSwapYRed (A S c r A_r jStar : ℕ) (ε : ℤ) : ℕ :=
  let y := (sturmianSwapY A S c r A_r jStar ε).natAbs
  let y2 := y / 2 ^ y.factorization 2
  y2 / 3 ^ y2.factorization 3

lemma sturmianSwapYRed_mul_eq {A S c r A_r jStar : ℕ} {ε : ℤ}
    (hne : sturmianSwapY A S c r A_r jStar ε ≠ 0) :
    let y := (sturmianSwapY A S c r A_r jStar ε).natAbs
    let y2 := y / 2 ^ y.factorization 2
    2 ^ y.factorization 2 * 3 ^ y2.factorization 3 * sturmianSwapYRed A S c r A_r jStar ε = y ∧
    ¬ (2 ∣ sturmianSwapYRed A S c r A_r jStar ε) ∧
    ¬ (3 ∣ sturmianSwapYRed A S c r A_r jStar ε) := by
  intro y y2
  have hy_pos : 0 < y := Int.natAbs_pos.mpr hne
  have hd2 : 2 ^ y.factorization 2 ∣ y := Nat.ordProj_dvd y 2
  have hy2_pos : 0 < y2 := Nat.div_pos (Nat.le_of_dvd hy_pos hd2) (by positivity)
  have hd3 : 3 ^ y2.factorization 3 ∣ y2 := Nat.ordProj_dvd y2 3
  have hmul : 2 ^ y.factorization 2 * 3 ^ y2.factorization 3 * sturmianSwapYRed A S c r A_r jStar ε = y := by
    have h1 : 3 ^ y2.factorization 3 * sturmianSwapYRed A S c r A_r jStar ε = y2 := by
      dsimp only [sturmianSwapYRed]; exact Nat.mul_div_cancel' hd3
    calc 2 ^ y.factorization 2 * 3 ^ y2.factorization 3 * sturmianSwapYRed A S c r A_r jStar ε
        = 2 ^ y.factorization 2 * (3 ^ y2.factorization 3 * sturmianSwapYRed A S c r A_r jStar ε) := by ring
      _ = 2 ^ y.factorization 2 * y2 := by rw [h1]
      _ = y := Nat.mul_div_cancel' hd2
  have hnd2_y2 : ¬ (2 ∣ y2) := Nat.not_dvd_ordCompl (by decide) hy_pos.ne'
  have hnd2 : ¬ (2 ∣ sturmianSwapYRed A S c r A_r jStar ε) :=
    fun h2 => hnd2_y2 (dvd_trans h2 (Nat.div_dvd_of_dvd hd3))
  have hnd3 : ¬ (3 ∣ sturmianSwapYRed A S c r A_r jStar ε) :=
    Nat.not_dvd_ordCompl (by decide) hy2_pos.ne'
  exact ⟨hmul, hnd2, hnd3⟩

private lemma two_pow_lt_three_pow_pred_of_four_le (S : ℕ) (hS : 4 ≤ S) :
    2 ^ S < 3 ^ (S - 1) := by
  induction S, hS using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ, show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
    omega

private lemma four_le_S_of_two_le_A (A S : ℕ) (hA : 2 ≤ A) (hlt : 3 ^ A < 2 ^ S) : 4 ≤ S := by
  have h9 : 9 ≤ 3 ^ A := by
    calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ A := Nat.pow_le_pow_right (by decide) hA
  by_contra hS3
  have hle3 : S ≤ 3 := Nat.not_lt.mp hS3
  have h2S : 2 ^ S ≤ 8 := by
    calc 2 ^ S ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hle3
      _ = 8 := by decide
  omega

lemma mechTerm_twice_lt_three_pow2 (A S c jStar : ℕ) (hA : 2 ≤ A)
    (hc : c ≤ S - 2) (hlt : 3 ^ A < 2 ^ S) (hjStar : jStar < A)
    (hjStar_mod : (jStar * S + c) % A = A - 1) :
    2 * (3 ^ (A - jStar) * 2 ^ mechPos A S c jStar) < 3 * 2 ^ S := by
  have hS4 : 4 ≤ S := four_le_S_of_two_le_A A S hA hlt
  have hsub : 2 * 3 ^ (A - 1 - jStar) * 2 ^ mechPos A S c jStar < 2 ^ S := by
    have hdm : A * mechPos A S c jStar + (jStar * S + c) % A = jStar * S + c :=
      Nat.div_add_mod _ _
    rw [hjStar_mod] at hdm
    have hexp_lt : A + A * mechPos A S c jStar < (jStar + 1) * S := by
      calc A + A * mechPos A S c jStar = jStar * S + c + 1 := by omega
        _ < jStar * S + S := by omega
        _ = (jStar + 1) * S := by ring
    have hpowA : (2 * 3 ^ (A - 1 - jStar) * 2 ^ mechPos A S c jStar) ^ A < (2 ^ S) ^ A := by
      have hlhs : (2 * 3 ^ (A - 1 - jStar) * 2 ^ mechPos A S c jStar) ^ A =
          (3 ^ A) ^ (A - 1 - jStar) * 2 ^ (A + A * mechPos A S c jStar) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (A - 1 - jStar) A,
          pow_mul 3 A (A - 1 - jStar)]
        ring
      have h2_lt : 2 ^ (A + A * mechPos A S c jStar) < 2 ^ ((jStar + 1) * S) :=
        Nat.pow_lt_pow_right (by decide : 1 < 2) hexp_lt
      have h3_le : (3 ^ A) ^ (A - 1 - jStar) ≤ (2 ^ S) ^ (A - 1 - jStar) :=
        Nat.pow_le_pow_left hlt.le _
      calc (2 * 3 ^ (A - 1 - jStar) * 2 ^ mechPos A S c jStar) ^ A
          = (3 ^ A) ^ (A - 1 - jStar) * 2 ^ (A + A * mechPos A S c jStar) := hlhs
        _ < (3 ^ A) ^ (A - 1 - jStar) * 2 ^ ((jStar + 1) * S) :=
            Nat.mul_lt_mul_of_pos_left h2_lt (by positivity)
        _ ≤ (2 ^ S) ^ (A - 1 - jStar) * 2 ^ ((jStar + 1) * S) :=
            Nat.mul_le_mul_right _ h3_le
        _ = 2 ^ (S * (A - 1 - jStar) + (jStar + 1) * S) := by rw [← pow_mul, ← pow_add]
        _ = 2 ^ (S * A) := by
            congr 1
            have hex : S * (A - 1 - jStar) + (jStar + 1) * S = S * ((A - 1 - jStar) + (jStar + 1)) := by ring
            rw [hex, show (A - 1 - jStar) + (jStar + 1) = A by omega]
        _ = (2 ^ S) ^ A := by rw [pow_mul]
    exact (Nat.pow_lt_pow_iff_left (by omega : A ≠ 0)).mp hpowA
  have hmul3 : 2 * (3 ^ (A - jStar) * 2 ^ mechPos A S c jStar) =
      3 * (2 * 3 ^ (A - 1 - jStar) * 2 ^ mechPos A S c jStar) := by
    rw [show A - jStar = (A - 1 - jStar) + 1 by omega, pow_succ']; ring
  omega

lemma parentTerm_bounds (A S r A_r : ℕ) (hA : 2 ≤ A) (hlt : 3 ^ A < 2 ^ S)
    (hr_pos : 1 ≤ r) (hr_lt : r < S) (hSAr : S * A_r = r * A + 1) :
    3 ^ A < 2 ^ (S - r) * 3 ^ A_r ∧
    2 * (2 ^ (S - r) * 3 ^ A_r) < 3 * 2 ^ S := by
  have hS4 : 4 ≤ S := four_le_S_of_two_le_A A S hA hlt
  have h3Ar_pow : (3 ^ A_r) ^ S = (3 ^ A) ^ r * 3 := by
    rw [← pow_mul, mul_comm A_r S, hSAr, pow_succ, mul_comm r A, pow_mul]
  constructor
  · have hpow : (3 ^ A) ^ S < (2 ^ (S - r) * 3 ^ A_r) ^ S := by
      have hlhs : (3 ^ A) ^ S = (3 ^ A) ^ (S - r) * (3 ^ A) ^ r := by
        rw [← pow_add, Nat.sub_add_cancel hr_lt.le]
      have hrhs : (2 ^ (S - r) * 3 ^ A_r) ^ S = ((2 ^ S) ^ (S - r) * (3 ^ A) ^ r) * 3 := by
        rw [mul_pow, ← pow_mul, mul_comm (S - r) S, pow_mul, h3Ar_pow]; ring
      have h1 : (3 ^ A) ^ (S - r) ≤ (2 ^ S) ^ (S - r) := Nat.pow_le_pow_left hlt.le _
      have h2 : (3 ^ A) ^ (S - r) * (3 ^ A) ^ r ≤ (2 ^ S) ^ (S - r) * (3 ^ A) ^ r :=
        Nat.mul_le_mul_right _ h1
      have hpos : 0 < (2 ^ S) ^ (S - r) * (3 ^ A) ^ r := by positivity
      omega
    exact (Nat.pow_lt_pow_iff_left (by omega : S ≠ 0)).mp hpow
  · have hpow : (2 * (2 ^ (S - r) * 3 ^ A_r)) ^ S < (3 * 2 ^ S) ^ S := by
      have hlhs : (2 * (2 ^ (S - r) * 3 ^ A_r)) ^ S =
          3 * 2 ^ S * ((2 ^ S) ^ (S - r) * (3 ^ A) ^ r) := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm (S - r) S, pow_mul, h3Ar_pow]; ring
      have h3r : (3 ^ A) ^ r < (2 ^ S) ^ r := Nat.pow_lt_pow_left hlt (Nat.ne_of_gt hr_pos)
      have hstep1 : (2 ^ S) ^ (S - r) * (3 ^ A) ^ r < (2 ^ S) ^ (S - r) * (2 ^ S) ^ r :=
        Nat.mul_lt_mul_of_pos_left h3r (by positivity)
      have hstep2 : (2 ^ S) ^ (S - r) * (2 ^ S) ^ r = (2 ^ S) ^ S := by
        rw [← pow_add, Nat.sub_add_cancel hr_lt.le]
      have h3_lt : 3 * 2 ^ S < 3 ^ S := by
        have h2S := two_pow_lt_three_pow_pred_of_four_le S hS4
        have h3S : 3 * 3 ^ (S - 1) = 3 ^ S := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ S)]
        omega
      have hrhs : (3 * 2 ^ S) ^ S = 3 ^ S * (2 ^ S) ^ S := by rw [mul_pow]
      calc (2 * (2 ^ (S - r) * 3 ^ A_r)) ^ S
          = (3 * 2 ^ S) * ((2 ^ S) ^ (S - r) * (3 ^ A) ^ r) := hlhs
        _ < (3 * 2 ^ S) * ((2 ^ S) ^ (S - r) * (2 ^ S) ^ r) :=
            Nat.mul_lt_mul_of_pos_left hstep1 (by positivity)
        _ = (3 * 2 ^ S) * (2 ^ S) ^ S := by rw [hstep2]
        _ < 3 ^ S * (2 ^ S) ^ S := Nat.mul_lt_mul_of_pos_right h3_lt (by positivity)
        _ = (3 * 2 ^ S) ^ S := hrhs.symm
    exact (Nat.pow_lt_pow_iff_left (by omega : S ≠ 0)).mp hpow

private lemma three_pow_mod_eight (A : ℕ) : 3 ^ A % 8 = 1 ∨ 3 ^ A % 8 = 3 := by
  induction A with
  | zero => left; decide
  | succ k ih => rw [pow_succ']; rcases ih with h | h <;> [right; left] <;> omega

private lemma swapY_nonzero_of_bezout (A S c r A_r jStar : ℕ) (hA : 2 ≤ A) (hAS : A < S)
    (hr_lt : r < S) (hSAr : S * A_r = r * A + 1) (hjStar : jStar < A)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    sturmianSwapY A S c r A_r jStar ε ≠ 0 := by
  by_cases hs0 : mechPos A S c jStar = 0
  · have hj0 : jStar = 0 := by
      unfold mechPos at hs0
      by_contra hjnz
      have hnum : A ≤ jStar * S + c := by nlinarith [Nat.pos_of_ne_zero hjnz]
      have hdiv : 1 ≤ (jStar * S + c) / A := Nat.div_pos hnum (by omega)
      omega
    subst hj0
    dsimp only [sturmianSwapY]
    rw [Nat.sub_zero, hs0, pow_zero, mul_one]
    rcases hε with rfl | rfl
    · have hpos : (0 : ℤ) < (2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r := by positivity
      linarith
    · intro hz
      have heq : 2 * 3 ^ A = 2 ^ (S - r) * 3 ^ A_r := by
        have hZ : 2 * (3 : ℤ) ^ A = (2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r := by linarith
        exact_mod_cast hZ
      by_cases hSr2 : 2 ≤ S - r
      · have h4 : 4 ∣ 2 ^ (S - r) := by
          obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hSr2
          rw [ht, pow_add]; exact ⟨2 ^ t, by ring⟩
        have h4_mul : 4 ∣ 2 ^ (S - r) * 3 ^ A_r := dvd_mul_of_dvd_left h4 _
        rw [← heq] at h4_mul
        have h3odd : 3 ^ A % 2 = 1 := by simp [Nat.pow_mod]
        omega
      · have hSr1 : S - r = 1 := by omega
        rw [hSr1, pow_one] at heq
        have h3eq : 3 ^ A = 3 ^ A_r := by omega
        have hAr : A = A_r := Nat.pow_right_injective (by decide : 1 < 3) h3eq
        rw [← hAr, show r = S - 1 by omega] at hSAr
        have hsub : S * A - (S - 1) * A = A := by
          rw [← Nat.sub_mul, Nat.sub_sub_self (by omega), one_mul]
        omega
  · have hs1 : 1 ≤ mechPos A S c jStar := Nat.pos_of_ne_zero hs0
    have h1 : (2 : ℤ) ∣ (3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar :=
      dvd_mul_of_dvd_right (dvd_pow_self 2 (Nat.ne_of_gt hs1)) _
    have h2 : (2 : ℤ) ∣ (2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r :=
      dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    have h3odd : ((3 : ℤ) ^ A) % 2 = 1 := by exact_mod_cast (by simp [Nat.pow_mod] : 3 ^ A % 2 = 1)
    rcases h1 with ⟨k1, hk1⟩; rcases h2 with ⟨k2, hk2⟩
    intro hz
    dsimp only [sturmianSwapY] at hz
    rw [hk1, hk2] at hz
    rcases hε with rfl | rfl <;> omega

/-- **Principal Declaration 1 (`sturmianSwapY_sharp_three_mul_two_pow_and_val_floor`):**
For every coprime triple `(A, S, c)` (`2 ≤ A < S`, `c ≤ S - 2`, `3^A < 2^S`) and adjacent-swap sign
`ε ∈ {1, -1}`:
1. Tight Archimedean ceiling: `|sturmianSwapY| < 3 * 2^S` (halving `6 * 2^S`);
2. Universal `3`-adic valuation floor: `1 ≤ min (A - jStar) A_r` and
   `(3 : ℤ) ^ min (A - jStar) A_r ∣ sturmianSwapY`;
3. Exact parity law `(2 : ℤ) ∣ sturmianSwapY ↔ mechPos A S c jStar = 0`, and unconditional
   exclusion of all `mechPos A S c jStar = 0` boundary swaps (`¬ (2^S - 3^A ∣ wordC (swapFront01 wc))`). -/
theorem sturmianSwapY_sharp_three_mul_two_pow_and_val_floor (A S c r jStar : ℕ)
    (hA : 2 ≤ A) (hAS : A < S) (hc : c ≤ S - 2) (hcop : Nat.Coprime A S) (hlt : 3 ^ A < 2 ^ S)
    (hr : r < S) (hrm : (r * A) % S = S - 1)
    (hjStar : jStar < A) (hjStar_mod : (jStar * S + c) % A = A - 1) :
    let A_r := (r * A + 1) / S
    let wc : ℕ → Bool := fun k => decide (isMechOne A S c (k % S))
    (∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      |sturmianSwapY A S c r A_r jStar ε| < 3 * (2 : ℤ) ^ S ∧
      (1 ≤ min (A - jStar) A_r ∧
        (3 : ℤ) ^ min (A - jStar) A_r ∣ sturmianSwapY A S c r A_r jStar ε) ∧
      (((2 : ℤ) ∣ sturmianSwapY A S c r A_r jStar ε) ↔ mechPos A S c jStar = 0)) ∧
    (wc 0 ≠ wc 1 → mechPos A S c jStar = 0 →
      ¬ ((2 ^ S - 3 ^ A) ∣ wordC S (swapFront01 S wc))) := by
  intro A_r wc
  obtain ⟨r', hr'_lt, hr'_mod, hSAr', hr'_pos, hAr'_pos, _, _, _⟩ :=
    stern_brocot_parent_bezout_and_power_bound A S (by omega) hAS hcop
  obtain ⟨_, _, hr'_uniq⟩ := exists_unique_carry_index (by omega : 1 ≤ S) hcop.symm
  have hr_eq : r = r' :=
    (hr'_uniq.2 r (Finset.mem_range.mpr hr) hrm).trans
      (hr'_uniq.2 r' (Finset.mem_range.mpr hr'_lt) hr'_mod).symm
  subst hr_eq
  have hSAr : S * A_r = r * A + 1 := hSAr'
  have hAr_pos : 1 ≤ A_r := hAr'_pos
  have hAr_le : A_r ≤ A := by
    have : S * A_r ≤ S * A := by nlinarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hterm1 := mechTerm_twice_lt_three_pow2 A S c jStar hA hc hlt hjStar hjStar_mod
  have hterm2 := parentTerm_bounds A S r A_r hA hlt hr'_pos hr hSAr
  have hS4 : 4 ≤ S := four_le_S_of_two_le_A A S hA hlt
  refine ⟨fun ε hε => ?_, ?_⟩
  · have h3_min : (3 : ℤ) ^ min (A - jStar) A_r ∣ sturmianSwapY A S c r A_r jStar ε := by
      have hm1 : min (A - jStar) A_r ≤ A - jStar := min_le_left _ _
      have hm2 : min (A - jStar) A_r ≤ A_r := min_le_right _ _
      have hm3 : min (A - jStar) A_r ≤ A := le_trans hm2 hAr_le
      have hd1 : (3 : ℤ) ^ min (A - jStar) A_r ∣
          (3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar :=
        dvd_mul_of_dvd_left (pow_dvd_pow (3 : ℤ) hm1) _
      have hd2 : (3 : ℤ) ^ min (A - jStar) A_r ∣ (2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r :=
        dvd_mul_of_dvd_right (pow_dvd_pow (3 : ℤ) hm2) _
      have hd3 : (3 : ℤ) ^ min (A - jStar) A_r ∣ (3 : ℤ) ^ A := pow_dvd_pow (3 : ℤ) hm3
      dsimp only [sturmianSwapY]
      exact dvd_add hd1 (dvd_mul_of_dvd_right (dvd_sub hd2 hd3) _)
    have hY_lt : |sturmianSwapY A S c r A_r jStar ε| < 3 * (2 : ℤ) ^ S := by
      have ht1Z : 2 * ((3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar) < 3 * (2 : ℤ) ^ S := by
        exact_mod_cast hterm1
      have hp_gt : (3 : ℤ) ^ A < (2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r := by exact_mod_cast hterm2.1
      have hp_ub : 2 * ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r) < 3 * (2 : ℤ) ^ S := by
        exact_mod_cast hterm2.2
      have hdiff_abs : 2 * |(2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A| < 3 * (2 : ℤ) ^ S := by
        rw [abs_of_pos (sub_pos.mpr hp_gt)]
        have : (0 : ℤ) < (3 : ℤ) ^ A := by positivity
        linarith
      have h1_pos : (0 : ℤ) ≤ (3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar := by positivity
      have heps_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
      have htri := abs_add_le ((3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar)
        (ε * ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A))
      rw [abs_of_nonneg h1_pos, abs_mul, heps_abs, one_mul] at htri
      dsimp only [sturmianSwapY]
      linarith
    have hpar : (2 : ℤ) ∣ sturmianSwapY A S c r A_r jStar ε ↔ mechPos A S c jStar = 0 := by
      have h2_p : (2 : ℤ) ∣ (2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r :=
        dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      have h3_odd : ((3 : ℤ) ^ A) % 2 = 1 := by exact_mod_cast (by simp [Nat.pow_mod] : 3 ^ A % 2 = 1)
      constructor
      · intro h2
        by_contra hnz
        have hs1 : 1 ≤ mechPos A S c jStar := Nat.pos_of_ne_zero hnz
        have h1 : (2 : ℤ) ∣ (3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar :=
          dvd_mul_of_dvd_right (dvd_pow_self 2 (Nat.ne_of_gt hs1)) _
        rcases h1 with ⟨k1, hk1⟩; rcases h2_p with ⟨k2, hk2⟩
        dsimp only [sturmianSwapY] at h2
        rw [hk1, hk2] at h2
        rcases hε with rfl | rfl <;> omega
      · intro hs0
        dsimp only [sturmianSwapY]
        rw [hs0, pow_zero, mul_one]
        have h3_odd2 : ((3 : ℤ) ^ (A - jStar)) % 2 = 1 := by
          exact_mod_cast (by simp [Nat.pow_mod] : 3 ^ (A - jStar) % 2 = 1)
        rcases h2_p with ⟨k2, hk2⟩
        rw [hk2]
        rcases hε with rfl | rfl <;> omega
    exact ⟨hY_lt, ⟨le_min (by omega) hAr_pos, h3_min⟩, hpar⟩
  · intro hne hs0 h_dvd
    have hj0 : jStar = 0 := by
      unfold mechPos at hs0
      by_contra hjnz
      have hnum : A ≤ jStar * S + c := by nlinarith [Nat.pos_of_ne_zero hjnz]
      have hdiv : 1 ≤ (jStar * S + c) / A := Nat.div_pos hnum (by omega)
      omega
    subst hj0
    have hc_eq : c = A - 1 := by
      unfold mechPos at hs0
      simp only [zero_mul, zero_add] at hs0
      have hcA : c < A := by
        by_contra hge
        exact absurd (Nat.div_pos (Nat.not_lt.mp hge) (by omega)) (by omega)
      rw [zero_mul, zero_add, Nat.mod_eq_of_lt hcA] at hjStar_mod
      exact hjStar_mod
    have hwc0 : wc 0 = true := by
      dsimp only [wc]
      rw [Nat.zero_mod, decide_eq_true_iff, isMechOne_iff_mod (by omega) hAS.le (by omega) (by omega),
        zero_mul, zero_add, Nat.mod_eq_of_lt (by omega : S - 1 - c < S)]
      omega
    have hwc1 : wc 1 = false := by
      cases h : wc 1 with
      | false => rfl
      | true => exact absurd (hwc0.trans h.symm) hne
    have hiff := (one_swap_and_adjacent_swap_christoffel_three_term_iff A S c r 0 hA hAS hc hcop hlt
      hr hrm hjStar hjStar_mod).2 hne
    obtain ⟨hdvdY, _⟩ := hiff.mp h_dvd
    dsimp only at hdvdY
    have heps : (if wc 0 = true ∧ wc 1 = false then (1 : ℤ) else -1) = 1 := by
      simp [hwc0, hwc1]
    rw [heps] at hdvdY
    have hY_simp : sturmianSwapY A S c r A_r 0 1 = (2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r := by
      dsimp only [sturmianSwapY]
      rw [Nat.sub_zero, hs0, pow_zero, mul_one, one_mul]
      ring
    rw [hY_simp] at hdvdY
    have hD_cast : ((2 ^ S - 3 ^ A : ℕ) : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ A := by zify [hlt.le]
    rw [← hD_cast, show (2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r = ((2 ^ (S - r) * 3 ^ A_r : ℕ) : ℤ) by
      push_cast; rfl, Int.natCast_dvd_natCast] at hdvdY
    have hcop_D := coprime_diff_smooth (by omega) (by omega) hlt A_r (S - r)
    rw [mul_comm (3 ^ A_r) (2 ^ (S - r))] at hcop_D
    have hD_dvd1 : 2 ^ S - 3 ^ A ∣ 1 := by
      have hmul1 : 2 ^ S - 3 ^ A ∣ 2 ^ (S - r) * 3 ^ A_r * 1 := by simpa using hdvdY
      exact hcop_D.dvd_of_dvd_mul_left hmul1
    have hD5 : 5 ≤ 2 ^ S - 3 ^ A := by
      have h2S0 : 2 ^ S % 8 = 0 := by
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hS4
        rw [ht, pow_add, show 2 ^ 4 = 8 * 2 by decide]; omega
      have h3mod8 := three_pow_mod_eight A
      omega
    have hle1 : 2 ^ S - 3 ^ A ≤ 1 := Nat.le_of_dvd (by decide) hD_dvd1
    omega

/-! ## 2. Coprime-to-`6` Quotient Gap (`q = 1 ∨ q ≥ 5`), Sub-Convergent Exclusion, & `O(log S)` Compression -/

private lemma two_pow_succ_lt_two_mul_three_pow (A : ℕ) (hA : 2 ≤ A) :
    2 ^ (A + 1) < 2 * 3 ^ A := by
  induction A, hA using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ', pow_succ']; omega

private lemma subconvergent_parent_lt_pow2 (A S r A_r : ℕ) (hA : 2 ≤ A) (hAS : A < S)
    (hsub : 2 * 3 ^ A ≤ 2 ^ S) (hr_lt : r < S) (hSAr : S * A_r = r * A + 1) :
    2 ≤ r ∧ 2 ^ (S - r) * 3 ^ A_r < 2 ^ S := by
  have hr2 : 2 ≤ r := by
    by_contra hr1
    have hr_zero_or_one : r = 0 ∨ r = 1 := by omega
    rcases hr_zero_or_one with rfl | rfl
    · simp only [zero_mul, zero_add] at hSAr
      have hS1 : S = 1 := by
        by_contra hne1
        have h2S : 2 ≤ S := by omega
        rcases Nat.eq_zero_or_pos A_r with h0 | hpos
        · rw [h0, mul_zero] at hSAr; omega
        · nlinarith
      omega
    · rw [one_mul] at hSAr
      have hAr_pos : 1 ≤ A_r := by
        by_contra h0
        have : A_r = 0 := by omega
        rw [this, mul_zero] at hSAr; omega
      have hSA : S ≤ A + 1 := by nlinarith
      have hpowA := two_pow_succ_lt_two_mul_three_pow A hA
      have hpowS : 2 ^ S ≤ 2 ^ (A + 1) := Nat.pow_le_pow_right (by decide) hSA
      omega
  have h3Ar_pow : (3 ^ A_r) ^ S = (3 ^ A) ^ r * 3 := by
    rw [← pow_mul, mul_comm A_r S, hSAr, pow_succ, mul_comm r A, pow_mul]
  have hpow : (2 ^ (S - r) * 3 ^ A_r) ^ S < (2 ^ S) ^ S := by
    have hlhs : (2 ^ (S - r) * 3 ^ A_r) ^ S = 3 * (2 ^ S) ^ (S - r) * (3 ^ A) ^ r := by
      rw [mul_pow, ← pow_mul, mul_comm (S - r) S, pow_mul, h3Ar_pow]; ring
    have h2r_mul : 2 ^ r * (3 ^ A) ^ r ≤ (2 ^ S) ^ r := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left hsub r
    have h3_lt_2r : 3 < 2 ^ r := by
      calc 3 < 2 ^ 2 := by decide
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr2
    have hrhs_split : (2 ^ S) ^ S = (2 ^ S) ^ (S - r) * (2 ^ S) ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hr_lt.le]
    calc (2 ^ (S - r) * 3 ^ A_r) ^ S
        = 3 * ((2 ^ S) ^ (S - r) * (3 ^ A) ^ r) := by rw [hlhs]; ring
      _ < 2 ^ r * ((2 ^ S) ^ (S - r) * (3 ^ A) ^ r) :=
          Nat.mul_lt_mul_of_pos_right h3_lt_2r (by positivity)
      _ = (2 ^ S) ^ (S - r) * (2 ^ r * (3 ^ A) ^ r) := by ring
      _ ≤ (2 ^ S) ^ (S - r) * (2 ^ S) ^ r := Nat.mul_le_mul_left _ h2r_mul
      _ = (2 ^ S) ^ S := hrhs_split.symm
  exact ⟨hr2, (Nat.pow_lt_pow_iff_left (by omega : S ≠ 0)).mp hpow⟩

private lemma two_mul_three_pow_add_le_pow2 (A : ℕ) (hA : 3 ≤ A) :
    4 * 3 ^ A ≤ 2 ^ (2 * A + 1) := by
  induction A, hA using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    calc 4 * 3 ^ (k + 1) = 3 * (4 * 3 ^ k) := by rw [pow_succ']; ring
      _ ≤ 3 * 2 ^ (2 * k + 1) := Nat.mul_le_mul_left 3 ih
      _ ≤ 4 * 2 ^ (2 * k + 1) := by omega
      _ = 2 ^ (2 * (k + 1) + 1) := by rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]; ring

private lemma mechPos_top_le_S_sub_two (A S c : ℕ) (hA : 2 ≤ A) (hAS : A < S) (hc : c ≤ S - 2)
    (hmod : ((A - 1) * S + c) % A = A - 1) :
    mechPos A S c (A - 1) ≤ S - 2 := by
  have hdm : A * mechPos A S c (A - 1) + ((A - 1) * S + c) % A = (A - 1) * S + c :=
    Nat.div_add_mod _ _
  rw [hmod] at hdm
  have hAS_eq : (A - 1) * S + S = A * S := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left S (by omega))]
  have h1 : A * (mechPos A S c (A - 1) + 1) < A * S := by
    rw [mul_add, mul_one]; omega
  have hlt : mechPos A S c (A - 1) + 1 < S := (Nat.mul_lt_mul_left (by omega : 0 < A)).mp h1
  omega

private lemma subconvergent_div_false (A S c r A_r jStar : ℕ) (hA : 2 ≤ A) (hAS : A < S)
    (hc : c ≤ S - 2) (hlt : 3 ^ A < 2 ^ S) (hsub : 2 * 3 ^ A ≤ 2 ^ S)
    (hr_pos : 1 ≤ r) (hr_lt : r < S) (hSAr : S * A_r = r * A + 1) (hAr_pos : 1 ≤ A_r)
    (hAr_le : A_r ≤ A) (hjStar : jStar < A) (hjStar_mod : (jStar * S + c) % A = A - 1)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hdvd : ((2 : ℤ) ^ S - (3 : ℤ) ^ A) ∣ sturmianSwapY A S c r A_r jStar ε) : False := by
  have hY_ne := swapY_nonzero_of_bezout A S c r A_r jStar hA hAS hr_lt hSAr hjStar ε hε
  have hm1 : (3 : ℤ) ^ min (A - jStar) A_r ∣ sturmianSwapY A S c r A_r jStar ε := by
    have hd1 : (3 : ℤ) ^ min (A - jStar) A_r ∣
        (3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar :=
      dvd_mul_of_dvd_left (pow_dvd_pow (3 : ℤ) (min_le_left _ _)) _
    have hd2 : (3 : ℤ) ^ min (A - jStar) A_r ∣ (2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r :=
      dvd_mul_of_dvd_right (pow_dvd_pow (3 : ℤ) (min_le_right _ _)) _
    have hd3 : (3 : ℤ) ^ min (A - jStar) A_r ∣ (3 : ℤ) ^ A :=
      pow_dvd_pow (3 : ℤ) (le_trans (min_le_right _ _) hAr_le)
    dsimp only [sturmianSwapY]
    exact dvd_add hd1 (dvd_mul_of_dvd_right (dvd_sub hd2 hd3) _)
  have hD_cast : ((2 ^ S - 3 ^ A : ℕ) : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ A := by zify [hlt.le]
  have hdvd_nat : 2 ^ S - 3 ^ A ∣ (sturmianSwapY A S c r A_r jStar ε).natAbs :=
    Int.natCast_dvd.mp (by rwa [hD_cast])
  have h3m_nat : 3 ^ min (A - jStar) A_r ∣ (sturmianSwapY A S c r A_r jStar ε).natAbs :=
    Int.natCast_dvd.mp hm1
  have hcop_3m := coprime_diff_smooth (by omega) (by omega) hlt (min (A - jStar) A_r) 0
  rw [pow_zero, mul_one] at hcop_3m
  have hmul_dvd : 3 ^ min (A - jStar) A_r * (2 ^ S - 3 ^ A) ∣
      (sturmianSwapY A S c r A_r jStar ε).natAbs :=
    hcop_3m.symm.mul_dvd_of_dvd_of_dvd h3m_nat hdvd_nat
  have hle_abs : 3 ^ min (A - jStar) A_r * (2 ^ S - 3 ^ A) ≤
      (sturmianSwapY A S c r A_r jStar ε).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hY_ne) hmul_dvd
  have hleZ : (3 : ℤ) ^ min (A - jStar) A_r * ((2 : ℤ) ^ S - (3 : ℤ) ^ A) ≤
      |sturmianSwapY A S c r A_r jStar ε| := by
    have := Int.ofNat_le.mpr hle_abs
    simpa [hD_cast, Int.natCast_natAbs] using this
  obtain ⟨hr2, hp_lt_2S⟩ := subconvergent_parent_lt_pow2 A S r A_r hA hAS hsub hr_lt hSAr
  have hp_gt_3A := (parentTerm_bounds A S r A_r hA hlt hr_pos hr_lt hSAr).1
  have ht1_lt := mechTerm_twice_lt_three_pow2 A S c jStar hA hc hlt hjStar hjStar_mod
  set t1Z : ℤ := (3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar
  set pZ : ℤ := (2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r
  have hp_ltZ : pZ < (2 : ℤ) ^ S := by dsimp only [pZ]; exact_mod_cast hp_lt_2S
  have hp_gtZ : (3 : ℤ) ^ A < pZ := by dsimp only [pZ]; exact_mod_cast hp_gt_3A
  have ht1Z_ub : 2 * t1Z < 3 * (2 : ℤ) ^ S := by dsimp only [t1Z]; exact_mod_cast ht1_lt
  have ht1Z_nn : 0 ≤ t1Z := by positivity
  have hsubZ : 2 * (3 : ℤ) ^ A ≤ (2 : ℤ) ^ S := by exact_mod_cast hsub
  have hm3_ge1 : 1 ≤ min (A - jStar) A_r := le_min (by omega) hAr_pos
  have h3D_le : 3 * ((2 : ℤ) ^ S - (3 : ℤ) ^ A) ≤ |sturmianSwapY A S c r A_r jStar ε| := by
    have hpow3 : (3 : ℤ) ≤ (3 : ℤ) ^ min (A - jStar) A_r := by
      calc (3 : ℤ) = (3 : ℤ) ^ 1 := by ring
        _ ≤ (3 : ℤ) ^ min (A - jStar) A_r := pow_le_pow_right₀ (by norm_num) hm3_ge1
    have hDn : (0 : ℤ) ≤ (2 : ℤ) ^ S - (3 : ℤ) ^ A := by linarith [hp_gtZ, hp_ltZ]
    exact (mul_le_mul_of_nonneg_right hpow3 hDn).trans hleZ
  by_cases h43 : 4 * 3 ^ A ≤ 2 ^ S
  · have h43Z : 4 * (3 : ℤ) ^ A ≤ (2 : ℤ) ^ S := by exact_mod_cast h43
    have hlt_3D : |sturmianSwapY A S c r A_r jStar ε| < 3 * ((2 : ℤ) ^ S - (3 : ℤ) ^ A) := by
      dsimp only [sturmianSwapY]
      rw [abs_lt]
      rcases hε with rfl | rfl <;>
      · constructor <;> linarith [ht1Z_nn, ht1Z_ub, hp_gtZ, hp_ltZ, h43Z]
    linarith [h3D_le, hlt_3D]
  · have h43_gt : 2 ^ S < 4 * 3 ^ A := Nat.not_le.mp h43
    by_cases hj_top : jStar = A - 1
    · have hs_le : mechPos A S c jStar ≤ S - 2 := by
        subst hj_top
        exact mechPos_top_le_S_sub_two A S c hA hAS hc hjStar_mod
      have ht1_tight : 4 * t1Z ≤ 3 * (2 : ℤ) ^ S := by
        have h2pow : 4 * 2 ^ mechPos A S c jStar ≤ 2 ^ S := by
          calc 4 * 2 ^ mechPos A S c jStar = 2 ^ (mechPos A S c jStar + 2) := by rw [pow_add]; ring
            _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) (by omega)
        have h2Z : 4 * (2 : ℤ) ^ mechPos A S c jStar ≤ (2 : ℤ) ^ S := by exact_mod_cast h2pow
        have hAj1 : A - jStar = 1 := by omega
        dsimp only [t1Z]; rw [hAj1, pow_one]; linarith [h2Z]
      have hlt_3D : |sturmianSwapY A S c r A_r jStar ε| < 3 * ((2 : ℤ) ^ S - (3 : ℤ) ^ A) := by
        dsimp only [sturmianSwapY]
        rw [abs_lt]
        rcases hε with rfl | rfl <;>
        · constructor <;> linarith [ht1Z_nn, ht1_tight, hp_gtZ, hp_ltZ, hsubZ]
      linarith [h3D_le, hlt_3D]
    · have hAj2 : 2 ≤ A - jStar := by omega
      by_cases hAr2 : 2 ≤ A_r
      · have hm2 : 2 ≤ min (A - jStar) A_r := le_min hAj2 hAr2
        have h9D_le : 9 * ((2 : ℤ) ^ S - (3 : ℤ) ^ A) ≤ |sturmianSwapY A S c r A_r jStar ε| := by
          have hpow9 : (9 : ℤ) ≤ (3 : ℤ) ^ min (A - jStar) A_r := by
            calc (9 : ℤ) = (3 : ℤ) ^ 2 := by norm_num
              _ ≤ (3 : ℤ) ^ min (A - jStar) A_r := pow_le_pow_right₀ (by norm_num) hm2
          have hDn : (0 : ℤ) ≤ (2 : ℤ) ^ S - (3 : ℤ) ^ A := by linarith [hp_gtZ, hp_ltZ]
          exact (mul_le_mul_of_nonneg_right hpow9 hDn).trans hleZ
        have hY_lt3 : |sturmianSwapY A S c r A_r jStar ε| < 3 * (2 : ℤ) ^ S := by
          dsimp only [sturmianSwapY]
          rw [abs_lt]
          rcases hε with rfl | rfl <;>
          · constructor <;> linarith [ht1Z_nn, ht1Z_ub, hp_gtZ, hp_ltZ]
        linarith [h9D_le, hY_lt3, hsubZ]
      · have hAr1 : A_r = 1 := by omega
        rw [hAr1, mul_one] at hSAr
        have hA2 : A = 2 := by
          by_contra hAne2
          have hA3 : 3 ≤ A := by omega
          have hS_ge : 2 * A + 1 ≤ S := by nlinarith
          have hpowS := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hS_ge
          have h43_ok := le_trans (two_mul_three_pow_add_le_pow2 A hA3) hpowS
          omega
        subst hA2
        have hS5 : S = 5 := by
          have h1 : 18 ≤ 2 ^ S := by omega
          have h2 : 2 ^ S < 36 := by omega
          by_contra hSne5
          have hle4_or_ge6 : S ≤ 4 ∨ 6 ≤ S := by omega
          rcases hle4_or_ge6 with h4 | h6
          · have : 2 ^ S ≤ 16 := Nat.pow_le_pow_right (by decide) h4
            omega
          · have : 64 ≤ 2 ^ S := le_trans (by decide : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by decide) h6)
            omega
        subst hS5
        have hr_eq : r = 2 := by omega
        subst hr_eq
        have hj0 : jStar = 0 := by omega
        subst hj0
        have hc_cases : c = 1 ∨ c = 3 := by
          have hc3 : c ≤ 3 := hc
          have hmodc : c % 2 = 1 := by simpa using hjStar_mod
          omega
        rcases hc_cases with rfl | rfl <;>
        · rcases hε with rfl | rfl <;>
            norm_num [sturmianSwapY, mechPos, hAr1] at h3D_le

/-- **Principal Declaration 2 (`adjacent_swap_coprime_six_quotient_gap_and_subconvergent_exclusion`):**
1. The `{2, 3}`-stripped core `sturmianSwapYRed` is coprime to `6`, and
   `((2 : ℤ)^S - 3^A ∣ sturmianSwapY ...) ↔ (2^S - 3^A ∣ sturmianSwapYRed ...)`;
2. Every adjacent-swap `D`-divisibility forces `sturmianSwapYRed = D ∨ 5 * D ≤ sturmianSwapYRed`,
   eliminating quotients `q ∈ {2, 3, 4}` unconditionally;
3. Every sub-convergent swap obeying `2 * 3^A ≤ 2^S` is unconditionally excluded:
   `¬ ((2^S - 3^A) ∣ wordC S (swapFront01 S wc))`. -/
theorem adjacent_swap_coprime_six_quotient_gap_and_subconvergent_exclusion
    (A S c r jStar : ℕ) (hA : 2 ≤ A) (hAS : A < S) (hc : c ≤ S - 2)
    (hcop : Nat.Coprime A S) (hlt : 3 ^ A < 2 ^ S) (hr : r < S) (hrm : (r * A) % S = S - 1)
    (hjStar : jStar < A) (hjStar_mod : (jStar * S + c) % A = A - 1) :
    let A_r := (r * A + 1) / S
    let D := 2 ^ S - 3 ^ A
    let wc : ℕ → Bool := fun k => decide (isMechOne A S c (k % S))
    (∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      Nat.Coprime (sturmianSwapYRed A S c r A_r jStar ε) 6 ∧
      (((2 : ℤ) ^ S - (3 : ℤ) ^ A ∣ sturmianSwapY A S c r A_r jStar ε) ↔
        D ∣ sturmianSwapYRed A S c r A_r jStar ε) ∧
      (((2 : ℤ) ^ S - (3 : ℤ) ^ A ∣ sturmianSwapY A S c r A_r jStar ε) →
        sturmianSwapYRed A S c r A_r jStar ε = D ∨
        5 * D ≤ sturmianSwapYRed A S c r A_r jStar ε)) ∧
    (2 * 3 ^ A ≤ 2 ^ S → wc 0 ≠ wc 1 → ¬ (D ∣ wordC S (swapFront01 S wc))) := by
  intro A_r D wc
  obtain ⟨r', hr'_lt, hr'_mod, hSAr', hr'_pos, hAr'_pos, hAr'_le, _, _⟩ :=
    stern_brocot_parent_bezout_and_power_bound A S (by omega) hAS hcop
  obtain ⟨_, _, hr'_uniq⟩ := exists_unique_carry_index (by omega : 1 ≤ S) hcop.symm
  have hr_eq : r = r' :=
    (hr'_uniq.2 r (Finset.mem_range.mpr hr) hrm).trans
      (hr'_uniq.2 r' (Finset.mem_range.mpr hr'_lt) hr'_mod).symm
  subst hr_eq
  have hD_cast : (D : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ A := by dsimp only [D]; zify [hlt.le]
  refine ⟨fun ε hε => ?_, ?_⟩
  · have hY_ne := swapY_nonzero_of_bezout A S c r A_r jStar hA hAS hr hSAr' hjStar ε hε
    obtain ⟨hmul_eq, hnd2, hnd3⟩ := sturmianSwapYRed_mul_eq hY_ne
    set Yred := sturmianSwapYRed A S c r A_r jStar ε
    set y := (sturmianSwapY A S c r A_r jStar ε).natAbs
    set y2 := y / 2 ^ y.factorization 2
    have hcop6 : Nat.Coprime Yred 6 := by
      have hc2 : Nat.Coprime Yred 2 := ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnd2).symm
      have hc3 : Nat.Coprime Yred 3 := ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnd3).symm
      exact hc2.mul_right hc3
    have hiff : ((2 : ℤ) ^ S - (3 : ℤ) ^ A ∣ sturmianSwapY A S c r A_r jStar ε) ↔ D ∣ Yred := by
      rw [← hD_cast, Int.natCast_dvd]
      have hcop_D := coprime_diff_smooth (by omega) (by omega) hlt (y2.factorization 3) (y.factorization 2)
      rw [mul_comm (3 ^ y2.factorization 3) (2 ^ y.factorization 2)] at hcop_D
      have h1 : D ∣ y ↔ D ∣ 2 ^ y.factorization 2 * 3 ^ y2.factorization 3 * Yred := by rw [hmul_eq]
      rw [h1]
      exact ⟨fun hd => hcop_D.dvd_of_dvd_mul_left hd, fun hd => dvd_mul_of_dvd_right hd _⟩
    refine ⟨hcop6, hiff, ?_⟩
    intro hdvdY
    have hdvdR : D ∣ Yred := hiff.mp hdvdY
    rcases hdvdR with ⟨q, hq⟩
    have hYred_pos : 0 < Yred := by
      by_contra h0
      have hYz : Yred = 0 := by omega
      rw [hYz, mul_zero] at hmul_eq
      exact hY_ne (Int.natAbs_eq_zero.mp hmul_eq.symm)
    have hq_pos : 1 ≤ q := by
      by_contra hq0
      have : q = 0 := by omega
      rw [this, mul_zero] at hq
      omega
    have hq_dvd : q ∣ Yred := ⟨D, by rw [hq, mul_comm]⟩
    have hq_nd2 : ¬ (2 ∣ q) := fun h2 => hnd2 (dvd_trans h2 hq_dvd)
    have hq_nd3 : ¬ (3 ∣ q) := fun h3 => hnd3 (dvd_trans h3 hq_dvd)
    by_cases hq1 : q = 1
    · left; rw [hq, hq1, mul_one]
    · right
      have hq5 : 5 ≤ q := by omega
      nlinarith
  · intro hsub hne hdvd
    have hiff := (one_swap_and_adjacent_swap_christoffel_three_term_iff A S c r jStar hA hAS hc hcop hlt
      hr hrm hjStar hjStar_mod).2 hne
    obtain ⟨hdvdY, _⟩ := hiff.mp hdvd
    dsimp only at hdvdY
    set ε : ℤ := if wc 0 = true ∧ wc 1 = false then 1 else -1
    have hε : ε = 1 ∨ ε = -1 := by dsimp only [ε]; split_ifs <;> simp
    exact subconvergent_div_false A S c r A_r jStar hA hAS hc hlt hsub hr'_pos hr hSAr'
      hAr'_pos hAr'_le hjStar hjStar_mod ε hε hdvdY

/-- **Principal Declaration 3 (`adjacent_swap_logarithmic_shift_window_compression`):**
Under `(2^S - 3^A) ∣ wordC S (swapFront01 S wc)` (`wc 0 ≠ wc 1`), combining the `3`-adic
valuation floor `3 ^ min (A - jStar) A_r ∣ sturmianSwapY` with Padé `κ = 14` compresses the
candidate shift parameter unconditionally to `min (A - jStar) A_r ≤ 9 * Nat.log 2 S + 130`
(`O(log S)` out of `S`). -/
theorem adjacent_swap_logarithmic_shift_window_compression (A S c r jStar : ℕ)
    (hA : 2 ≤ A) (hAS : A < S) (hc : c ≤ S - 2) (hcop : Nat.Coprime A S) (hlt : 3 ^ A < 2 ^ S)
    (hr : r < S) (hrm : (r * A) % S = S - 1)
    (hjStar : jStar < A) (hjStar_mod : (jStar * S + c) % A = A - 1) :
    let A_r := (r * A + 1) / S
    let wc : ℕ → Bool := fun k => decide (isMechOne A S c (k % S))
    wc 0 ≠ wc 1 →
    (2 ^ S - 3 ^ A) ∣ wordC S (swapFront01 S wc) →
    min (A - jStar) A_r ≤ 9 * Nat.log 2 S + 130 := by
  intro A_r wc hne hdvd
  obtain ⟨r', hr'_lt, hr'_mod, hSAr', _, hAr'_pos, hAr'_le, _, _⟩ :=
    stern_brocot_parent_bezout_and_power_bound A S (by omega) hAS hcop
  obtain ⟨_, _, hr'_uniq⟩ := exists_unique_carry_index (by omega : 1 ≤ S) hcop.symm
  have hr_eq : r = r' :=
    (hr'_uniq.2 r (Finset.mem_range.mpr hr) hrm).trans
      (hr'_uniq.2 r' (Finset.mem_range.mpr hr'_lt) hr'_mod).symm
  subst hr_eq
  set ε : ℤ := if wc 0 = true ∧ wc 1 = false then 1 else -1
  have hε : ε = 1 ∨ ε = -1 := by dsimp only [ε]; split_ifs <;> simp
  have hiff := (one_swap_and_adjacent_swap_christoffel_three_term_iff A S c r jStar hA hAS hc hcop hlt
    hr hrm hjStar hjStar_mod).2 hne
  obtain ⟨hdvdY, hYnz⟩ := hiff.mp hdvd
  have hval := (sturmianSwapY_sharp_three_mul_two_pow_and_val_floor A S c r jStar hA hAS hc hcop hlt
    hr hrm hjStar hjStar_mod).1 ε hε
  have hpade := ((adjacent_swap_christoffel_archimedean_pade14_and_f2_sharpness A S c r jStar hA hAS hc
    hcop hlt hr hrm hjStar hjStar_mod).1 ε hε).2.2
  have hD_cast : ((2 ^ S - 3 ^ A : ℕ) : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ A := by zify [hlt.le]
  have hdvd_nat : 2 ^ S - 3 ^ A ∣ (sturmianSwapY A S c r A_r jStar ε).natAbs :=
    Int.natCast_dvd.mp (by rwa [hD_cast])
  have h3m_nat : 3 ^ min (A - jStar) A_r ∣ (sturmianSwapY A S c r A_r jStar ε).natAbs :=
    Int.natCast_dvd.mp hval.2.1.2
  have hcop_3m := coprime_diff_smooth (by omega) (by omega) hlt (min (A - jStar) A_r) 0
  rw [pow_zero, mul_one] at hcop_3m
  have hle_abs : 3 ^ min (A - jStar) A_r * (2 ^ S - 3 ^ A) ≤
      (sturmianSwapY A S c r A_r jStar ε).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hYnz) (hcop_3m.symm.mul_dvd_of_dvd_of_dvd h3m_nat hdvd_nat)
  have hD_pos : (0 : ℝ) < ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by
    have : 0 < 2 ^ S - 3 ^ A := Nat.sub_pos_of_lt hlt
    exact_mod_cast this
  have hleR : (3 : ℝ) ^ min (A - jStar) A_r * ((2 ^ S - 3 ^ A : ℕ) : ℝ) ≤
      (|sturmianSwapY A S c r A_r jStar ε| : ℝ) := by
    have h1 : ((3 ^ min (A - jStar) A_r * (2 ^ S - 3 ^ A) : ℕ) : ℝ) ≤
        ((sturmianSwapY A S c r A_r jStar ε).natAbs : ℝ) := by exact_mod_cast hle_abs
    simpa [Int.cast_abs] using h1
  have h3mR : (3 : ℝ) ^ min (A - jStar) A_r ≤ (180 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14 :=
    le_of_mul_le_mul_right (hleR.trans hpade) hD_pos
  have h3m_nat_le : 3 ^ min (A - jStar) A_r ≤ 180 * 10 ^ 55 * S ^ 14 := by exact_mod_cast h3mR
  have hS_lt : S < 2 ^ (Nat.log 2 S + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) S
  have h14_lt : S ^ 14 < (2 ^ 14) ^ (Nat.log 2 S + 1) := by
    calc S ^ 14 < (2 ^ (Nat.log 2 S + 1)) ^ 14 := Nat.pow_lt_pow_left hS_lt (by decide)
      _ = (2 ^ 14) ^ (Nat.log 2 S + 1) := by rw [← pow_mul, mul_comm, pow_mul]
  have h214_39 : 2 ^ 14 < 3 ^ 9 := by decide
  have hS14_3 : S ^ 14 < 3 ^ (9 * Nat.log 2 S + 9) := by
    have hpow := Nat.pow_lt_pow_left h214_39 (Nat.succ_ne_zero (Nat.log 2 S))
    have h9 : (3 ^ 9) ^ (Nat.log 2 S + 1) = 3 ^ (9 * Nat.log 2 S + 9) := by
      rw [← pow_mul, mul_add, mul_one]
    exact h14_lt.trans (hpow.trans_eq h9)
  have h180_lt : 180 * 10 ^ 55 < 3 ^ 121 := by decide
  have htot_lt : 3 ^ min (A - jStar) A_r < 3 ^ (9 * Nat.log 2 S + 130) := by
    calc 3 ^ min (A - jStar) A_r ≤ 180 * 10 ^ 55 * S ^ 14 := h3m_nat_le
      _ < 3 ^ 121 * 3 ^ (9 * Nat.log 2 S + 9) :=
          mul_lt_mul' h180_lt.le hS14_3 (by positivity) (by positivity)
      _ = 3 ^ (9 * Nat.log 2 S + 130) := by rw [← pow_add]; congr 1; omega
  exact le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp htot_lt)

end CollatzAnalytic.SturmianSwapTwoThreeValuationSieve

/- APAF Bioinformatics | SturmianSwapTwoThreeValuationSieve.lean | Approved | 2026-12-07 -/
