/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Algebra.Polynomial.AlgebraMap
import InvariantFilterSoundness.CarryPolyFoundations
import InvariantFilterSoundness.FreyCarryPolynomialCurve

/-!
# Multi-Root Characteristic Spectrum & Bézout Adjoint Core (`MultiRootSpectrumCore`)

Core definitions (`adjOnes2`, `polyEnergy2`, `bezoutAdjointPoly`) and Theorems 1–4
(`power_split_strict_lt_and_characteristic_poly_separable`, `perron_frobenius_complex_root_dominance`,
`unit_circle_roots_iff_eisenstein_seven_divisibility`, `bezout_adjoint_and_perron_frobenius_gap_bounds`).
-/

namespace InvariantFilterSoundness

open scoped BigOperators
open Polynomial

/-- Overlapping adjacent `11`-bit count in the binary expansion of `n`. -/
def adjOnes2 (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else (if n % 4 = 3 then 1 else 0) + adjOnes2 (n / 2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- Exact Parseval `ℓ²` coefficient energy `∑_i coeff_i(P)^2` on the unit circle. -/
noncomputable def polyEnergy2 (P : Polynomial ℤ) : ℤ :=
  ∑ i ∈ P.support, (P.coeff i) ^ 2

/-- Bézout adjoint `A_{S,m}(X) ∈ ℤ[X]` satisfying
`(2 - X) * A_{S,m}(X) = (2^S - 3^m) - (X^S - (X + 1)^m)`. -/
noncomputable def bezoutAdjointPoly (S m : ℕ) : Polynomial ℤ :=
  (∑ r ∈ Finset.range S, Polynomial.C ((2 : ℤ) ^ (S - 1 - r)) * Polynomial.X ^ r) -
    (∑ u ∈ Finset.range m, Polynomial.C ((3 : ℤ) ^ (m - 1 - u)) * (Polynomial.X + 1) ^ u)

@[simp] lemma adjOnes2_zero : adjOnes2 0 = 0 := by rw [adjOnes2]; simp

lemma adjOnes2_step {n : ℕ} (hn : n ≠ 0) :
    adjOnes2 n = (if n % 4 = 3 then 1 else 0) + adjOnes2 (n / 2) := by
  conv_lhs => rw [adjOnes2]
  simp [hn]

private lemma complex_norm_sq_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- **Theorem 1 (Exponent Split Strict Inequality & Universal Squarefreeness of `X^S - (X+1)^m`):**
For all `1 ≤ m < S`, `m^m * (S - m)^{S - m} < S^S`, and `P_{S,m}(X) = X^S - (X + 1)^m` has only
simple roots in `ℂ`. -/
theorem power_split_strict_lt_and_characteristic_poly_separable {S m : ℕ}
    (hm : 1 ≤ m) (hmS : m < S) :
    m ^ m * (S - m) ^ (S - m) < S ^ S ∧
      ∀ z : ℂ, z ^ S = (z + 1) ^ m →
        (S : ℂ) * z ^ (S - 1) ≠ (m : ℂ) * (z + 1) ^ (m - 1) := by
  let d := S - m
  have hd_pos : 1 ≤ d := by omega
  have hd_lt : d < S := by omega
  have h1 : m ^ m < S ^ m := Nat.pow_lt_pow_left hmS (by omega)
  have h2 : d ^ d < S ^ d := Nat.pow_lt_pow_left hd_lt (by omega)
  have hmul : m ^ m * d ^ d < S ^ m * S ^ d := Nat.mul_lt_mul'' h1 h2
  have hpowS : S ^ m * S ^ d = S ^ S := by
    rw [← pow_add, show m + d = S by omega]
  have hstrict : m ^ m * (S - m) ^ (S - m) < S ^ S := by
    simpa [d, hpowS] using hmul
  refine ⟨hstrict, ?_⟩
  intro z hz hder
  have hz0 : z ≠ 0 := by
    rintro rfl
    have hS0 : (0 : ℂ) ^ S = 0 := zero_pow (by omega)
    rw [hS0, zero_add, one_pow] at hz
    exact zero_ne_one hz
  have hz1 : z + 1 ≠ 0 := by
    intro h
    have hp : z ^ S = 0 := by rw [hz, h, zero_pow (by omega)]
    exact absurd hp (pow_ne_zero S hz0)
  have hmul_eq : (S : ℂ) * z ^ (S - 1) * (z * (z + 1)) =
      (m : ℂ) * (z + 1) ^ (m - 1) * (z * (z + 1)) := by
    rw [hder]
  have hS_pow : z ^ (S - 1) * z = z ^ S := by
    have hS1 : S = (S - 1) + 1 := by omega
    conv_rhs => rw [hS1, pow_succ]
  have hm_pow : (z + 1) ^ (m - 1) * (z + 1) = (z + 1) ^ m := by
    have hm1 : m = (m - 1) + 1 := by omega
    conv_rhs => rw [hm1, pow_succ]
  have hlin_mul : (S : ℂ) * (z + 1) * z ^ S = (m : ℂ) * z * z ^ S := by
    calc (S : ℂ) * (z + 1) * z ^ S
        = (S : ℂ) * z ^ S * (z + 1) := by ring
      _ = (S : ℂ) * (z ^ (S - 1) * z) * (z + 1) := by rw [← hS_pow]
      _ = (S : ℂ) * z ^ (S - 1) * (z * (z + 1)) := by ring
      _ = (m : ℂ) * (z + 1) ^ (m - 1) * (z * (z + 1)) := hmul_eq
      _ = (m : ℂ) * z * ((z + 1) ^ (m - 1) * (z + 1)) := by ring
      _ = (m : ℂ) * z * (z + 1) ^ m := by rw [hm_pow]
      _ = (m : ℂ) * z * z ^ S := by rw [hz]
  have hlin : (S : ℂ) * (z + 1) = (m : ℂ) * z :=
    mul_right_cancel₀ (pow_ne_zero S hz0) hlin_mul
  have hS_cast : (S : ℂ) = (m : ℂ) + (d : ℂ) := by exact_mod_cast (show S = m + d by omega)
  have hdz : (d : ℂ) * z = -(S : ℂ) := by
    calc (d : ℂ) * z = ((S : ℂ) - (m : ℂ)) * z := by rw [hS_cast]; ring
      _ = (S : ℂ) * z - (m : ℂ) * z := by ring
      _ = (S : ℂ) * z - (S : ℂ) * (z + 1) := by rw [← hlin]
      _ = -(S : ℂ) := by ring
  have hdz1 : (d : ℂ) * (z + 1) = -(m : ℂ) := by
    rw [mul_add, hdz, hS_cast]
    ring
  have hpow_d : ((d : ℂ) * z) ^ S = (d : ℂ) ^ d * ((d : ℂ) * (z + 1)) ^ m := by
    calc ((d : ℂ) * z) ^ S
        = (d : ℂ) ^ S * z ^ S := mul_pow _ _ _
      _ = (d : ℂ) ^ (d + m) * (z + 1) ^ m := by rw [hz, show S = d + m by omega]
      _ = (d : ℂ) ^ d * ((d : ℂ) ^ m * (z + 1) ^ m) := by rw [pow_add]; ring
      _ = (d : ℂ) ^ d * ((d : ℂ) * (z + 1)) ^ m := by rw [mul_pow]
  rw [hdz, hdz1] at hpow_d
  have hnorm := congrArg norm hpow_d
  simp only [norm_pow, norm_mul, norm_neg, Complex.norm_natCast] at hnorm
  have hnat : (S : ℝ) ^ S = (d : ℝ) ^ d * (m : ℝ) ^ m := hnorm
  have hstrictR : ((m ^ m * (S - m) ^ (S - m) : ℕ) : ℝ) < ((S ^ S : ℕ) : ℝ) := by
    exact_mod_cast hstrict
  push_cast at hstrictR
  dsimp [d] at hnat
  linarith

private lemma rho_ratio_strict_mono {S m : ℕ} (hm : 1 ≤ m) (hmS : m < S)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    (x / (x + 1)) ^ m * x ^ (S - m) < (y / (y + 1)) ^ m * y ^ (S - m) := by
  have hx1 : 0 < x + 1 := by linarith
  have hy1 : 0 < y + 1 := by linarith
  have hfrac_lt : x / (x + 1) < y / (y + 1) := by
    rw [div_lt_div_iff₀ hx1 hy1]
    linarith
  have hpow1 : (x / (x + 1)) ^ m < (y / (y + 1)) ^ m :=
    pow_lt_pow_left₀ hfrac_lt (by positivity) (by omega)
  have hpow2 : x ^ (S - m) < y ^ (S - m) :=
    pow_lt_pow_left₀ hxy (le_of_lt hx) (by omega)
  exact mul_lt_mul' (le_of_lt hpow1) hpow2 (pow_nonneg (le_of_lt hx) _)
    (pow_pos (div_pos (by linarith) hy1) _)

/-- **Theorem 2 (Perron–Frobenius Complex Root Dominance):**
Every complex root `z ∈ ℂ` of `z^S = (z + 1)^m` (`1 ≤ m`, `3^m < 2^S`) is dominated in modulus
by the unique positive Perron–Frobenius root `ρ ∈ (1, 2)`: `‖z‖ ≤ ρ`, with `‖z‖ = ρ ↔ z = ρ`. -/
theorem perron_frobenius_complex_root_dominance {S m : ℕ} (hm : 1 ≤ m) (hgt : 3 ^ m < 2 ^ S)
    {ρ : ℝ} (hρ1 : 1 < ρ) (_hρ2 : ρ < 2) (hρ : ρ ^ S = (ρ + 1) ^ m)
    (z : ℂ) (hz : z ^ S = (z + 1) ^ m) :
    ‖z‖ ≤ ρ ∧ (‖z‖ = ρ ↔ z = (ρ : ℂ)) := by
  have hmS : m < S := by
    by_contra hle
    have hSm : S ≤ m := by omega
    have h2S : 2 ^ S ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hSm
    have h23 : 2 ^ m < 3 ^ m := Nat.pow_lt_pow_left (by decide) (by omega)
    omega
  have hnorm_le : ‖z‖ ≤ ρ := by
    by_contra hlt_rho
    have hρ_lt_z : ρ < ‖z‖ := lt_of_not_ge hlt_rho
    have hz_pos : 0 < ‖z‖ := by linarith
    have hmod_eq : ‖z‖ ^ S = ‖z + 1‖ ^ m := by
      calc ‖z‖ ^ S = ‖z ^ S‖ := (norm_pow z S).symm
        _ = ‖(z + 1) ^ m‖ := by rw [hz]
        _ = ‖z + 1‖ ^ m := norm_pow (z + 1) m
    have htri : ‖z + 1‖ ^ m ≤ (‖z‖ + 1) ^ m := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa using norm_add_le z (1 : ℂ)
    have hz_bound : ‖z‖ ^ S ≤ (‖z‖ + 1) ^ m := by linarith
    have hratio_z : (‖z‖ / (‖z‖ + 1)) ^ m * ‖z‖ ^ (S - m) ≤ 1 := by
      have hz1 : 0 < ‖z‖ + 1 := by linarith
      have hSsplit : ‖z‖ ^ S = ‖z‖ ^ m * ‖z‖ ^ (S - m) := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hmS)]
      calc (‖z‖ / (‖z‖ + 1)) ^ m * ‖z‖ ^ (S - m)
          = (‖z‖ ^ m * ‖z‖ ^ (S - m)) / (‖z‖ + 1) ^ m := by rw [div_pow]; ring
        _ = ‖z‖ ^ S / (‖z‖ + 1) ^ m := by rw [← hSsplit]
        _ ≤ (‖z‖ + 1) ^ m / (‖z‖ + 1) ^ m := div_le_div_of_nonneg_right hz_bound (by positivity)
        _ = 1 := div_self (pow_ne_zero m (by linarith))
    have hratio_rho : (ρ / (ρ + 1)) ^ m * ρ ^ (S - m) = 1 := by
      have hSsplit : ρ ^ S = ρ ^ m * ρ ^ (S - m) := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hmS)]
      calc (ρ / (ρ + 1)) ^ m * ρ ^ (S - m)
          = (ρ ^ m * ρ ^ (S - m)) / (ρ + 1) ^ m := by rw [div_pow]; ring
        _ = ρ ^ S / (ρ + 1) ^ m := by rw [← hSsplit]
        _ = (ρ + 1) ^ m / (ρ + 1) ^ m := by rw [hρ]
        _ = 1 := div_self (pow_ne_zero m (by linarith))
    have hmono := rho_ratio_strict_mono hm hmS (by linarith : 0 < ρ) hρ_lt_z
    linarith
  refine ⟨hnorm_le, ?_⟩
  constructor
  · intro heq
    have hmod_eq : ‖z + 1‖ ^ m = (ρ + 1) ^ m := by
      calc ‖z + 1‖ ^ m = ‖(z + 1) ^ m‖ := (norm_pow _ _).symm
        _ = ‖z ^ S‖ := by rw [hz]
        _ = ‖z‖ ^ S := norm_pow _ _
        _ = ρ ^ S := by rw [heq]
        _ = (ρ + 1) ^ m := hρ
    have hz1_norm : ‖z + 1‖ = ρ + 1 := by
      rcases lt_trichotomy ‖z + 1‖ (ρ + 1) with hlt | he | hgt'
      · have hp := pow_lt_pow_left₀ hlt (norm_nonneg _) (by omega : m ≠ 0)
        linarith
      · exact he
      · have hp := pow_lt_pow_left₀ hgt' (by linarith : 0 ≤ ρ + 1) (by omega : m ≠ 0)
        linarith
    have hns1 : z.re ^ 2 + z.im ^ 2 = ρ ^ 2 := by
      rw [← complex_norm_sq_eq_re_im, heq]
    have hns2 : (z.re + 1) ^ 2 + z.im ^ 2 = (ρ + 1) ^ 2 := by
      have hre : (z + 1).re = z.re + 1 := by simp
      have him : (z + 1).im = z.im := by simp
      have hsq := complex_norm_sq_eq_re_im (z + 1)
      rw [hre, him, hz1_norm] at hsq
      exact hsq.symm
    have hre_eq : z.re = ρ := by linarith
    have him_sq : z.im ^ 2 = 0 := by nlinarith
    have him_eq : z.im = 0 := by nlinarith
    apply Complex.ext
    · simpa using hre_eq
    · simpa using him_eq
  · intro hzr
    rw [hzr, Complex.norm_of_nonneg (by linarith)]

private lemma phi3_dvd_X_pow_three_mul_sub_one (k : ℕ) :
    (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ) ∣
      (Polynomial.X ^ (3 * k) - (1 : Polynomial ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨Polynomial.X ^ 3 * q + (Polynomial.X - 1), ?_⟩
    have hexp : Polynomial.X ^ (3 * (k + 1)) - (1 : Polynomial ℤ) =
        Polynomial.X ^ 3 * (Polynomial.X ^ (3 * k) - 1) + (Polynomial.X ^ 3 - 1) := by
      rw [show 3 * (k + 1) = 3 * k + 3 by ring, pow_add]
      ring
    rw [hexp, hq]
    ring

private lemma phi3_dvd_Xp1_pow_even_sub (k : ℕ) :
    (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ) ∣
      ((Polynomial.X + 1) ^ (2 * k) - Polynomial.X ^ (4 * k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨(Polynomial.X + 1) ^ 2 * q + Polynomial.X ^ (4 * k) * (Polynomial.X + 1 - Polynomial.X ^ 2), ?_⟩
    have hexp : (Polynomial.X + 1 : Polynomial ℤ) ^ (2 * (k + 1)) - Polynomial.X ^ (4 * (k + 1)) =
        (Polynomial.X + 1) ^ 2 * ((Polynomial.X + 1) ^ (2 * k) - Polynomial.X ^ (4 * k)) +
          Polynomial.X ^ (4 * k) * ((Polynomial.X + 1) ^ 2 - Polynomial.X ^ 4) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, show 4 * (k + 1) = 4 * k + 4 by ring,
        pow_add, pow_add]
      ring
    rw [hexp, hq]
    ring

/-- **Theorem 3 (Unit-Circle Classification & Eisenstein Prime `7` Divisibility):**
For every `m ≥ 1` and `S : ℕ`:
1. `‖z‖ = 1 ∧ z^S = (z + 1)^m ↔ z^2 + z + 1 = 0 ∧ 2 ∣ m ∧ 3 ∣ (S + m)`.
2. Over `ℤ[X]`, `(X^2 + X + 1) ∣ (X^S - (X + 1)^m) ↔ 2 ∣ m ∧ 3 ∣ (S + m)`.
3. Evaluating at `X = 2` turns `(X^2 + X + 1)` into Eisenstein norm `7 = 2^2 + 2 + 1 ∣ (2^S - 3^m)`. -/
theorem unit_circle_roots_iff_eisenstein_seven_divisibility {S m : ℕ} (hm : 1 ≤ m) :
    ((∀ z : ℂ, (‖z‖ = 1 ∧ z ^ S = (z + 1) ^ m) ↔
        (z ^ 2 + z + 1 = 0 ∧ m % 2 = 0 ∧ (S + m) % 3 = 0)) ∧
     (((Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ) ∣
        (Polynomial.X ^ S - (Polynomial.X + 1) ^ m)) ↔ (m % 2 = 0 ∧ (S + m) % 3 = 0)) ∧
     ((m % 2 = 0 ∧ (S + m) % 3 = 0) → ((7 : ℤ) ∣ ((2 : ℤ) ^ S - (3 : ℤ) ^ m)))) := by
  have hcomplex : ∀ z : ℂ, (‖z‖ = 1 ∧ z ^ S = (z + 1) ^ m) ↔
      (z ^ 2 + z + 1 = 0 ∧ m % 2 = 0 ∧ (S + m) % 3 = 0) := by
    intro z
    constructor
    · rintro ⟨hz1, hzeq⟩
      have hz1_pow : ‖z + 1‖ ^ m = 1 := by
        calc ‖z + 1‖ ^ m = ‖(z + 1) ^ m‖ := (norm_pow _ _).symm
          _ = ‖z ^ S‖ := by rw [hzeq]
          _ = ‖z‖ ^ S := norm_pow _ _
          _ = 1 ^ S := by rw [hz1]
          _ = 1 := one_pow S
      have hz1_norm : ‖z + 1‖ = 1 := by
        rcases lt_trichotomy ‖z + 1‖ 1 with hlt | he | hgt'
        · have hp := pow_lt_pow_left₀ hlt (norm_nonneg _) (by omega : m ≠ 0)
          rw [one_pow] at hp; linarith
        · exact he
        · have hp := pow_lt_pow_left₀ hgt' (by norm_num : (0 : ℝ) ≤ 1) (by omega : m ≠ 0)
          rw [one_pow] at hp; linarith
      have hsq1 : z.re ^ 2 + z.im ^ 2 = 1 := by
        rw [← complex_norm_sq_eq_re_im, hz1, one_pow]
      have hsq2 : (z.re + 1) ^ 2 + z.im ^ 2 = 1 := by
        have hsq := complex_norm_sq_eq_re_im (z + 1)
        have hre : (z + 1).re = z.re + 1 := by simp
        have him : (z + 1).im = z.im := by simp
        rw [hre, him, hz1_norm, one_pow] at hsq
        exact hsq.symm
      have hre_val : z.re = -1 / 2 := by linarith
      have him_val : z.im ^ 2 = 3 / 4 := by nlinarith
      have hphi : z ^ 2 + z + 1 = 0 := by
        apply Complex.ext
        · have hre2 : (z ^ 2 + z + 1).re = z.re ^ 2 - z.im ^ 2 + z.re + 1 := by
            simp [pow_two]
          simp only [Complex.zero_re]
          rw [hre2, hre_val, him_val]; norm_num
        · have him2 : (z ^ 2 + z + 1).im = 2 * z.re * z.im + z.im := by
            simp [pow_two]; ring
          simp only [Complex.zero_im]
          rw [him2, hre_val]; ring
      have hz3 : z ^ 3 = 1 := by
        calc z ^ 3 = (z - 1) * (z ^ 2 + z + 1) + 1 := by ring
          _ = (z - 1) * 0 + 1 := by rw [hphi]
          _ = 1 := by ring
      have hzp1 : z + 1 = -z ^ 2 := by linear_combination hphi
      have hm_even : m % 2 = 0 := by
        have hcube : (z ^ S) ^ 3 = ((z + 1) ^ m) ^ 3 := congrArg (· ^ 3) hzeq
        have hl : (z ^ S) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz3, one_pow]
        have hr : ((z + 1) ^ m) ^ 3 = (-1 : ℂ) ^ m := by
          rw [hzp1]
          have hzm : (-z ^ 2) ^ m = (-1 : ℂ) ^ m * z ^ (2 * m) := by
            rw [show -z ^ 2 = (-1 : ℂ) * z ^ 2 by ring, mul_pow, ← pow_mul]
          have h3m : ((-1 : ℂ) ^ m) ^ 3 = (-1 : ℂ) ^ m := by
            rw [← pow_mul, mul_comm m 3, pow_mul]; norm_num
          have hz2m3 : (z ^ (2 * m)) ^ 3 = 1 := by
            rw [← pow_mul, mul_comm (2 * m) 3, pow_mul, hz3, one_pow]
          rw [hzm, mul_pow, h3m, hz2m3, mul_one]
        have hneg1 : (-1 : ℂ) ^ m = 1 := hr.symm.trans (hcube.symm.trans hl)
        by_contra hodd
        have hm_split : m = 2 * (m / 2) + 1 := by omega
        rw [hm_split, pow_add, pow_mul] at hneg1
        norm_num at hneg1
      have hzp_eq : z ^ S = z ^ (2 * m) := by
        have hm_split : m = 2 * (m / 2) := by omega
        have hz4 : (-z ^ 2) ^ 2 = z ^ 4 := by ring
        calc z ^ S = (z + 1) ^ m := hzeq
          _ = (-z ^ 2) ^ m := by rw [hzp1]
          _ = ((-z ^ 2) ^ 2) ^ (m / 2) := by conv_lhs => rw [hm_split, pow_mul]
          _ = (z ^ 4) ^ (m / 2) := by rw [hz4]
          _ = z ^ (4 * (m / 2)) := by rw [← pow_mul]
          _ = z ^ (2 * m) := by rw [show 4 * (m / 2) = 2 * m by omega]
      have hzSm : z ^ (S + m) = 1 := by
        calc z ^ (S + m) = z ^ S * z ^ m := pow_add _ _ _
          _ = z ^ (2 * m) * z ^ m := by rw [hzp_eq]
          _ = z ^ (3 * m) := by rw [← pow_add]; ring_nf
          _ = (z ^ 3) ^ m := by rw [pow_mul]
          _ = 1 := by rw [hz3, one_pow]
      have hzmod : z ^ ((S + m) % 3) = 1 := by
        have hsplit : S + m = 3 * ((S + m) / 3) + (S + m) % 3 := by omega
        conv_lhs at hzSm => rw [hsplit, pow_add, pow_mul, hz3, one_pow, one_mul]
        exact hzSm
      have hz_ne1 : z ≠ 1 := by
        intro h1
        rw [h1] at hphi; norm_num at hphi
      have hz2_ne1 : z ^ 2 ≠ 1 := by
        intro h2
        have h1 : z = 1 := by
          calc z = z ^ 3 / z ^ 2 := by
                have hz0 : z ≠ 0 := by intro h0; rw [h0] at hz1; norm_num at hz1
                field_simp [hz0]
            _ = 1 / 1 := by rw [hz3, h2]
            _ = 1 := by norm_num
        exact hz_ne1 h1
      have hmod3 : (S + m) % 3 = 0 := by
        rcases (show (S + m) % 3 = 0 ∨ (S + m) % 3 = 1 ∨ (S + m) % 3 = 2 by omega) with h0 | h1 | h2
        · exact h0
        · rw [h1, pow_one] at hzmod; exact False.elim (hz_ne1 hzmod)
        · rw [h2] at hzmod; exact False.elim (hz2_ne1 hzmod)
      exact ⟨hphi, hm_even, hmod3⟩
    · rintro ⟨hphi, hm_even, hmod3⟩
      have hz3 : z ^ 3 = 1 := by
        calc z ^ 3 = (z - 1) * (z ^ 2 + z + 1) + 1 := by ring
          _ = (z - 1) * 0 + 1 := by rw [hphi]
          _ = 1 := by ring
      have hnorm3 : ‖z‖ ^ 3 = 1 := by rw [← norm_pow, hz3, norm_one]
      have hz1 : ‖z‖ = 1 := by
        rcases lt_trichotomy ‖z‖ 1 with hlt | he | hgt'
        · have hp := pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide : 3 ≠ 0)
          rw [one_pow] at hp; linarith
        · exact he
        · have hp := pow_lt_pow_left₀ hgt' (by norm_num : (0 : ℝ) ≤ 1) (by decide : 3 ≠ 0)
          rw [one_pow] at hp; linarith
      have hz0 : z ≠ 0 := by intro h0; rw [h0] at hz3; norm_num at hz3
      have hzp1 : z + 1 = -z ^ 2 := by linear_combination hphi
      have hm_split : m = 2 * (m / 2) := by omega
      have hz4 : (-z ^ 2) ^ 2 = z ^ 4 := by ring
      have hxp1_pow : (z + 1) ^ m = z ^ (2 * m) := by
        calc (z + 1) ^ m = (-z ^ 2) ^ m := by rw [hzp1]
          _ = ((-z ^ 2) ^ 2) ^ (m / 2) := by conv_lhs => rw [hm_split, pow_mul]
          _ = (z ^ 4) ^ (m / 2) := by rw [hz4]
          _ = z ^ (4 * (m / 2)) := by rw [← pow_mul]
          _ = z ^ (2 * m) := by rw [show 4 * (m / 2) = 2 * m by omega]
      have hzSm : z ^ (S + m) = 1 := by
        have h3k : S + m = 3 * ((S + m) / 3) := by omega
        rw [h3k, pow_mul, hz3, one_pow]
      have hzeq_mul : z ^ S * z ^ m = z ^ (2 * m) * z ^ m := by
        calc z ^ S * z ^ m = z ^ (S + m) := (pow_add _ _ _).symm
          _ = 1 := hzSm
          _ = (z ^ 3) ^ m := by rw [hz3, one_pow]
          _ = z ^ (2 * m + m) := by rw [← pow_mul, show 3 * m = 2 * m + m by ring]
          _ = z ^ (2 * m) * z ^ m := pow_add _ _ _
      exact ⟨hz1, (mul_right_cancel₀ (pow_ne_zero m hz0) hzeq_mul).trans hxp1_pow.symm⟩
  have hpoly : ((Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ) ∣
      (Polynomial.X ^ S - (Polynomial.X + 1) ^ m)) ↔ (m % 2 = 0 ∧ (S + m) % 3 = 0) := by
    constructor
    · rintro ⟨Q, hQ⟩
      let ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
      have hω_phi : ω ^ 2 + ω + 1 = 0 := by
        apply Complex.ext
        · have hre : (ω ^ 2 + ω + 1).re = (-1 / 2 : ℝ) ^ 2 - (Real.sqrt 3 / 2) ^ 2 + (-1 / 2) + 1 := by
            simp [ω, pow_two]
          simp only [Complex.zero_re]
          rw [hre, div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        · have him : (ω ^ 2 + ω + 1).im = 2 * (-1 / 2 : ℝ) * (Real.sqrt 3 / 2) + Real.sqrt 3 / 2 := by
            simp [ω, pow_two]; ring
          simp only [Complex.zero_im]
          rw [him]; ring
      have hω_norm : ‖ω‖ = 1 := by
        have hns : ‖ω‖ ^ 2 = 1 := by
          rw [complex_norm_sq_eq_re_im]
          simp only [ω]
          rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        rcases lt_trichotomy ‖ω‖ 1 with hlt | he | hgt'
        · have hp := pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide : 2 ≠ 0); rw [one_pow] at hp; linarith
        · exact he
        · have hp := pow_lt_pow_left₀ hgt' (by norm_num : (0 : ℝ) ≤ 1) (by decide : 2 ≠ 0); rw [one_pow] at hp; linarith
      have haev := congrArg (Polynomial.aeval ω) hQ
      simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_one] at haev
      rw [hω_phi, zero_mul] at haev
      have hω_eq : ω ^ S = (ω + 1) ^ m := sub_eq_zero.mp haev
      have hres := (hcomplex ω).mp ⟨hω_norm, hω_eq⟩
      exact hres.2
    · rintro ⟨hm_even, hmod3⟩
      let Φ₃ : Polynomial ℤ := Polynomial.X ^ 2 + Polynomial.X + 1
      have h1 : Φ₃ ∣ (Polynomial.X ^ (3 * (S / 3)) - (1 : Polynomial ℤ)) :=
        phi3_dvd_X_pow_three_mul_sub_one (S / 3)
      have h2 : Φ₃ ∣ (Polynomial.X ^ (3 * ((2 * m) / 3)) - (1 : Polynomial ℤ)) :=
        phi3_dvd_X_pow_three_mul_sub_one ((2 * m) / 3)
      have h3 : Φ₃ ∣ ((Polynomial.X + 1) ^ (2 * (m / 2)) - Polynomial.X ^ (4 * (m / 2))) :=
        phi3_dvd_Xp1_pow_even_sub (m / 2)
      have hr_eq : S % 3 = (2 * m) % 3 := by omega
      have hS_split : S = 3 * (S / 3) + S % 3 := by omega
      have h2m_split : 2 * m = 3 * ((2 * m) / 3) + (2 * m) % 3 := by omega
      have hdiff1 : Φ₃ ∣ (Polynomial.X ^ S - Polynomial.X ^ (2 * m)) := by
        have hid : Polynomial.X ^ S - Polynomial.X ^ (2 * m) =
            Polynomial.X ^ (S % 3) * (Polynomial.X ^ (3 * (S / 3)) - (1 : Polynomial ℤ)) -
              Polynomial.X ^ (S % 3) * (Polynomial.X ^ (3 * ((2 * m) / 3)) - (1 : Polynomial ℤ)) := by
          conv_lhs => rw [hS_split, h2m_split, ← hr_eq, pow_add, pow_add]
          ring
        rw [hid]
        exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
      have hdiff2 : Φ₃ ∣ ((Polynomial.X + 1) ^ m - Polynomial.X ^ (2 * m)) := by
        have hm1 : m = 2 * (m / 2) := by omega
        have hm2 : 2 * m = 4 * (m / 2) := by omega
        have hid2 : (Polynomial.X + 1 : Polynomial ℤ) ^ m - Polynomial.X ^ (2 * m) =
            (Polynomial.X + 1) ^ (2 * (m / 2)) - Polynomial.X ^ (4 * (m / 2)) := by
          rw [hm2]
          exact congrArg (fun u => (Polynomial.X + 1 : Polynomial ℤ) ^ u - Polynomial.X ^ (4 * (m / 2))) hm1
        rw [hid2]
        exact h3
      have htot : (Polynomial.X ^ S - (Polynomial.X + 1 : Polynomial ℤ) ^ m : Polynomial ℤ) =
          (Polynomial.X ^ S - Polynomial.X ^ (2 * m)) -
            ((Polynomial.X + 1 : Polynomial ℤ) ^ m - Polynomial.X ^ (2 * m)) := by
        ring
      rw [htot]
      exact dvd_sub hdiff1 hdiff2
  refine ⟨hcomplex, hpoly, ?_⟩
  intro hcond
  rcases (hpoly.mpr hcond) with ⟨Q, hQ⟩
  refine ⟨Q.eval 2, ?_⟩
  have hev := congrArg (Polynomial.eval 2) hQ
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_one] at hev
  norm_num at hev
  linarith

private lemma bezout_geom_telescope (c : ℤ) (A : Polynomial ℤ) (n : ℕ) :
    (Polynomial.C c - A) * (∑ r ∈ Finset.range n, Polynomial.C (c ^ (n - 1 - r)) * A ^ r) =
      Polynomial.C (c ^ n) - A ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show n + 1 - 1 - n = 0 by omega, pow_zero, map_one, one_mul, mul_add]
    have hsum_congr :
        (∑ r ∈ Finset.range n, Polynomial.C (c ^ (n + 1 - 1 - r)) * A ^ r) =
          Polynomial.C c * (∑ r ∈ Finset.range n, Polynomial.C (c ^ (n - 1 - r)) * A ^ r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro r hr
      have hrn : r < n := Finset.mem_range.mp hr
      rw [show n + 1 - 1 - r = (n - 1 - r) + 1 by omega, pow_succ', map_mul]
      ring
    rw [hsum_congr, show (Polynomial.C c - A) * (Polynomial.C c * ∑ r ∈ Finset.range n,
        Polynomial.C (c ^ (n - 1 - r)) * A ^ r) =
      Polynomial.C c * ((Polynomial.C c - A) * ∑ r ∈ Finset.range n,
        Polynomial.C (c ^ (n - 1 - r)) * A ^ r) by ring, ih, pow_succ', pow_succ', map_mul]
    ring

/-- **Theorem 4 (Bézout Adjoint & Perron–Frobenius Spectral Gap Sandwich):**
The explicit polynomial `bezoutAdjointPoly S m` satisfies
`(2 - X) * A_{S,m}(X) = (2^S - 3^m) - (X^S - (X + 1)^m)` in `ℤ[X]`, yielding
`(2 - ρ) * A_{S,m}(ρ) = 2^S - 3^m` and the two-sided gap sandwich
`(S - m) * ρ^{S-1} ≤ A_{S,m}(ρ) ≤ S * 2^{S-1}`. -/
theorem bezout_adjoint_and_perron_frobenius_gap_bounds :
    (∀ S m : ℕ,
      (2 - Polynomial.X) * bezoutAdjointPoly S m =
        Polynomial.C ((2 : ℤ) ^ S - (3 : ℤ) ^ m) - (Polynomial.X ^ S - (Polynomial.X + 1) ^ m)) ∧
    (∀ {S m : ℕ}, 1 ≤ m → 3 ^ m < 2 ^ S → ∀ {ρ : ℝ}, 1 < ρ → ρ < 2 → ρ ^ S = (ρ + 1) ^ m →
      (2 - ρ) * Polynomial.aeval ρ (bezoutAdjointPoly S m) = (2 : ℝ) ^ S - (3 : ℝ) ^ m ∧
      ((S - m : ℕ) : ℝ) * ρ ^ (S - 1) ≤ Polynomial.aeval ρ (bezoutAdjointPoly S m) ∧
      Polynomial.aeval ρ (bezoutAdjointPoly S m) ≤ (S : ℝ) * (2 : ℝ) ^ (S - 1)) := by
  have hid : ∀ S m : ℕ,
      (2 - Polynomial.X) * bezoutAdjointPoly S m =
        Polynomial.C ((2 : ℤ) ^ S - (3 : ℤ) ^ m) - (Polynomial.X ^ S - (Polynomial.X + 1) ^ m) := by
    intro S m
    have h1 := bezout_geom_telescope 2 Polynomial.X S
    have h2 := bezout_geom_telescope 3 (Polynomial.X + 1) m
    have hC2 : (Polynomial.C (2 : ℤ) - Polynomial.X) = (2 - Polynomial.X : Polynomial ℤ) := by
      simp
    have hC3 : (Polynomial.C (3 : ℤ) - (Polynomial.X + 1)) = (2 - Polynomial.X : Polynomial ℤ) := by
      simp; ring
    rw [hC2] at h1
    rw [hC3] at h2
    unfold bezoutAdjointPoly
    rw [mul_sub, h1, h2, map_sub]
    ring
  refine ⟨hid, ?_⟩
  intro S m hm hgt ρ hρ1 hρ2 hρ
  have hmS : m < S := by
    by_contra hle
    have hSm : S ≤ m := by omega
    have h2S : 2 ^ S ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hSm
    have h23 : 2 ^ m < 3 ^ m := Nat.pow_lt_pow_left (by decide) (by omega)
    omega
  have haev := congrArg (Polynomial.aeval ρ) (hid S m)
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_one, map_ofNat] at haev
  have hgap : (2 - ρ) * Polynomial.aeval ρ (bezoutAdjointPoly S m) = (2 : ℝ) ^ S - (3 : ℝ) ^ m := by
    have h0 : ρ ^ S - (ρ + 1) ^ m = 0 := by linarith
    simpa [h0] using haev
  have hup : Polynomial.aeval ρ (bezoutAdjointPoly S m) ≤ (S : ℝ) * (2 : ℝ) ^ (S - 1) := by
    unfold bezoutAdjointPoly
    simp only [map_sub, map_sum, map_mul, map_pow, map_add, aeval_X, map_one, map_ofNat]
    have hsum1 :
        ∑ r ∈ Finset.range S, (2 : ℝ) ^ (S - 1 - r) * ρ ^ r ≤
          ∑ _r ∈ Finset.range S, (2 : ℝ) ^ (S - 1) := by
      refine Finset.sum_le_sum ?_
      intro r hr
      have hrS : r < S := Finset.mem_range.mp hr
      have hrp : ρ ^ r ≤ (2 : ℝ) ^ r := pow_le_pow_left₀ (by linarith) (by linarith) r
      calc (2 : ℝ) ^ (S - 1 - r) * ρ ^ r
          ≤ (2 : ℝ) ^ (S - 1 - r) * (2 : ℝ) ^ r := mul_le_mul_of_nonneg_left hrp (by positivity)
        _ = (2 : ℝ) ^ ((S - 1 - r) + r) := (pow_add _ _ _).symm
        _ = (2 : ℝ) ^ (S - 1) := by rw [show S - 1 - r + r = S - 1 by omega]
    have hsum2 : 0 ≤ ∑ u ∈ Finset.range m, (3 : ℝ) ^ (m - 1 - u) * (ρ + 1) ^ u := by
      refine Finset.sum_nonneg ?_
      intro u _
      positivity
    have hcard : ∑ _r ∈ Finset.range S, (2 : ℝ) ^ (S - 1) = (S : ℝ) * (2 : ℝ) ^ (S - 1) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hlo : ((S - m : ℕ) : ℝ) * ρ ^ (S - 1) ≤ Polynomial.aeval ρ (bezoutAdjointPoly S m) := by
    let g : ℝ → ℝ := fun x => x ^ S - (x + 1) ^ m
    have hg_cont : ContinuousOn g (Set.Icc ρ 2) :=
      ((continuous_pow S).sub ((continuous_id.add continuous_const).pow m)).continuousOn
    have hg_diff : DifferentiableOn ℝ g (Set.Ioo ρ 2) :=
      ((differentiable_pow S).sub ((differentiable_id.add (differentiable_const 1)).pow m)).differentiableOn
    obtain ⟨c, ⟨hρc, hc2⟩, hc_slope⟩ := exists_deriv_eq_slope g hρ2 hg_cont hg_diff
    have hderiv_c : deriv g c = (S : ℝ) * c ^ (S - 1) - (m : ℝ) * (c + 1) ^ (m - 1) := by
      have hd1 : HasDerivAt (fun x : ℝ => x ^ S) ((S : ℝ) * c ^ (S - 1)) c := hasDerivAt_pow S c
      have hd_add : HasDerivAt (fun x : ℝ => x + 1) 1 c := (hasDerivAt_id c).add_const (1 : ℝ)
      have hd2 : HasDerivAt (fun x : ℝ => (x + 1) ^ m) ((m : ℝ) * (c + 1) ^ (m - 1) * 1) c :=
        (hasDerivAt_pow m (c + 1)).comp c hd_add
      have hgd : HasDerivAt g ((S : ℝ) * c ^ (S - 1) - (m : ℝ) * (c + 1) ^ (m - 1)) c := by
        dsimp [g]
        simpa only [mul_one] using HasDerivAt.fun_sub hd1 hd2
      exact hgd.deriv
    have hsl : (g 2 - g ρ) / (2 - ρ) = Polynomial.aeval ρ (bezoutAdjointPoly S m) := by
      have hg2 : g 2 = (2 : ℝ) ^ S - (3 : ℝ) ^ m := by dsimp [g]; norm_num
      have hgρ : g ρ = 0 := by dsimp [g]; linarith
      rw [hg2, hgρ, sub_zero, ← hgap]
      field_simp [show (2 - ρ) ≠ 0 by linarith]
    have hratio_c : 1 < (c / (c + 1)) ^ m * c ^ (S - m) := by
      have hmono := rho_ratio_strict_mono hm hmS (by linarith : 0 < ρ) hρc
      have hrho_one : (ρ / (ρ + 1)) ^ m * ρ ^ (S - m) = 1 := by
        have hSsplit : ρ ^ S = ρ ^ m * ρ ^ (S - m) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hmS)]
        calc (ρ / (ρ + 1)) ^ m * ρ ^ (S - m)
            = (ρ ^ m * ρ ^ (S - m)) / (ρ + 1) ^ m := by rw [div_pow]; ring
          _ = ρ ^ S / (ρ + 1) ^ m := by rw [← hSsplit]
          _ = 1 := by rw [hρ]; exact div_self (pow_ne_zero m (by linarith))
      linarith
    have hc_gt : (c + 1) ^ m < c ^ S := by
      have hSsplit : c ^ S = c ^ m * c ^ (S - m) := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hmS)]
      have hc1_pos : 0 < (c + 1) ^ m := pow_pos (by linarith) m
      have hdiv : 1 < c ^ S / (c + 1) ^ m := by
        calc 1 < (c / (c + 1)) ^ m * c ^ (S - m) := hratio_c
          _ = (c ^ m * c ^ (S - m)) / (c + 1) ^ m := by rw [div_pow]; ring
          _ = c ^ S / (c + 1) ^ m := by rw [← hSsplit]
      exact (one_lt_div hc1_pos).mp hdiv
    have hc_pos : 0 < c := by linarith
    have hc_pow_pred : (c + 1) ^ (m - 1) ≤ c ^ (S - 1) := by
      have hm1 : m = (m - 1) + 1 := by omega
      have hS1 : S = (S - 1) + 1 := by omega
      have hstep1 : (c + 1) ^ (m - 1) * c < (c + 1) ^ (m - 1) * (c + 1) :=
        mul_lt_mul_of_pos_left (by linarith) (pow_pos (by linarith : 0 < c + 1) (m - 1))
      have hstep2 : (c + 1) ^ (m - 1) * (c + 1) = (c + 1) ^ m := by
        conv_rhs => rw [hm1, pow_succ]
      have hstep3 : c ^ S = c ^ (S - 1) * c := by
        conv_lhs => rw [hS1, pow_succ]
      have hmul_lt : (c + 1) ^ (m - 1) * c < c ^ (S - 1) * c := by linarith
      exact le_of_lt (lt_of_mul_lt_mul_right hmul_lt (le_of_lt hc_pos))
    have hpow_rho_c : ρ ^ (S - 1) ≤ c ^ (S - 1) :=
      pow_le_pow_left₀ (by linarith) (le_of_lt hρc) (S - 1)
    have hSm_cast : ((S - m : ℕ) : ℝ) = (S : ℝ) - (m : ℝ) := by
      exact_mod_cast (Int.ofNat_sub (le_of_lt hmS))
    calc ((S - m : ℕ) : ℝ) * ρ ^ (S - 1)
        = ((S : ℝ) - (m : ℝ)) * ρ ^ (S - 1) := by rw [hSm_cast]
      _ ≤ ((S : ℝ) - (m : ℝ)) * c ^ (S - 1) := by
          apply mul_le_mul_of_nonneg_left hpow_rho_c
          have : (m : ℝ) ≤ (S : ℝ) := by exact_mod_cast le_of_lt hmS
          linarith
      _ = (S : ℝ) * c ^ (S - 1) - (m : ℝ) * c ^ (S - 1) := by ring
      _ ≤ (S : ℝ) * c ^ (S - 1) - (m : ℝ) * (c + 1) ^ (m - 1) := by
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
          nlinarith
      _ = deriv g c := hderiv_c.symm
      _ = Polynomial.aeval ρ (bezoutAdjointPoly S m) := hc_slope.trans hsl
  exact ⟨hgap, hlo, hup⟩

end InvariantFilterSoundness
