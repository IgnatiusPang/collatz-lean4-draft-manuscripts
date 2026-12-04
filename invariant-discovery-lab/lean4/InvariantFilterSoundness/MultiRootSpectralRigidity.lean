/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Algebra.Polynomial.AlgebraMap
import InvariantFilterSoundness.FreyCarryPolynomialCurve

/-!
# Multi-Root Characteristic Spectrum, Parseval Energy & `F7` Barrier (`MultiRootSpectralRigidity`)

Extends the scheme-theoretic `{0, 1}[X]` Frey–carry curve (`FreyCarryPolynomialCurve.lean`) from
single real fibres `X ∈ {-1, 0, 1, 2, ρ}` to the full `S`-root characteristic spectrum of
`P_{S,m}(X) = X^S - (X + 1)^m = 0` in `ℂ`, the unit-circle Parseval `L²` norm, the exact
two-way Böhm–Sontacchi realisability theorem, and the `F7` rational Mahler continuation barrier.

Formalises `8` universal (`∀`) principal theorems with zero `sorryAx` and zero `Lean.ofReduceBool`:
1. `power_split_strict_lt_and_characteristic_poly_separable`: `m^m (S-m)^(S-m) < S^S` and
   universal squarefreeness of `X^S - (X + 1)^m` in `ℂ` for all `1 ≤ m < S`.
2. `perron_frobenius_complex_root_dominance`: all complex roots `z` satisfy `‖z‖ ≤ ρ_{S,m} < 2`,
   with equality `‖z‖ = ρ_{S,m}` iff `z = ρ_{S,m}`.
3. `unit_circle_roots_iff_eisenstein_seven_divisibility`: complete unit-circle root
   classification `‖z‖ = 1 ∧ z^S = (z+1)^m ↔ z^2 + z + 1 = 0 ∧ 2 ∣ m ∧ 3 ∣ (S + m)`, exact
   cyclotomic divisibility `(X^2 + X + 1) ∣ (X^S - (X + 1)^m)` in `ℤ[X]`, and induced
   Eisenstein prime norm divisibility `7 ∣ (2^S - 3^m)`.
4. `bezout_adjoint_and_perron_frobenius_gap_bounds`: explicit Bézout adjoint `A_{S,m}(X)` solving
   `(2 - X) A_{S,m}(X) = (2^S - 3^m) - (X^S - (X+1)^m)` and two-sided spectral gap sandwich
   `(S - m) ρ^{S-1} ≤ A_{S,m}(ρ) ≤ S * 2^{S-1}`.
5. `perron_frobenius_gibbs_carry_expectation_and_peak`: Gibbs-weighted carry expectation
   `E_ρ[Q_{x_t}(ρ)] = 1 / (2 - ρ)` and peak-step bit-length carry lower bound.
6. `bohm_sontacchi_iff_syracuse_cycle`: two-way Böhm–Sontacchi cycle realisability (`IFF`).
7. `parseval_ising_carry_energy_identity`: exact Parseval / Ising `11`-correlation law
   `E_2((2 - X) f_m) + 4 * adjOnes2 m = 5 * s_2(m)` and sharp `[1, 5] * s_2(m)` sandwich.
8. `f7_mahler_rational_ghost_continuation_barrier`: explicit cleared-denominator Mahler rational
   ghost `x_0 = 1/5` (`S = 3, m = 1`) solving all off-unit-circle characteristic roots while
   exhibiting an unavoidable `X = 1` unit-circle pole.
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

private lemma rippleCarryBits_le_add (a b : ℕ) (c : Bool) : rippleCarryBits a b c ≤ a + b := by
  induction ha_ind : a + b using Nat.strongRecOn generalizing a b c with
  | ind N ih =>
    subst ha_ind
    by_cases h0 : a = 0 ∧ b = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp
    · have hsum_lt : a / 2 + b / 2 < a + b := by
        have : 0 < a ∨ 0 < b := by omega
        rcases this with ha | hb <;> omega
      let cin : ℕ := if c then 1 else 0
      let c' : Bool := decide (2 ≤ a % 2 + b % 2 + cin)
      have ih_sub := ih (a / 2 + b / 2) hsum_lt (a / 2) (b / 2) c' rfl
      rw [rippleCarryBits_step h0 c]
      change (if c' then 1 else 0) + 2 * rippleCarryBits (a / 2) (b / 2) c' ≤ a + b
      by_cases hc' : c' = true
      · have hmod_ge : 1 ≤ a % 2 + b % 2 := by
          dsimp [c', cin] at hc'
          rcases c <;> simp at hc' <;> omega
        rw [hc'] at ih_sub ⊢
        simp only [↓reduceIte]
        omega
      · have hc'f : c' = false := Bool.eq_false_iff.mpr hc'
        rw [hc'f] at ih_sub ⊢
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        omega

private lemma binPoly_aeval_bound {ρ : ℝ} (hρ1 : 1 < ρ) :
    ∀ L M : ℕ, M < 2 ^ L → (ρ - 1) * Polynomial.aeval ρ (binPoly M) ≤ ρ ^ L - 1
  | 0, M, hM => by
    have hM0 : M = 0 := by simp at hM; exact hM
    subst hM0; simp
  | L + 1, M, hM => by
    have hhalf : M / 2 < 2 ^ L := by rw [pow_succ'] at hM; omega
    have ih := binPoly_aeval_bound hρ1 L (M / 2) hhalf
    rw [binPoly_step_decomp M]
    simp only [map_add, map_mul, aeval_X]
    have haC : Polynomial.aeval ρ (Polynomial.C ((M % 2 : ℕ) : ℤ)) = (((M % 2 : ℕ) : ℤ) : ℝ) := by simp
    rw [haC]
    have hm2_le : (((M % 2 : ℕ) : ℤ) : ℝ) ≤ 1 := by
      have : M % 2 ≤ 1 := by omega
      exact_mod_cast this
    have hmul : (ρ - 1) * ((((M % 2 : ℕ) : ℤ) : ℝ) + ρ * Polynomial.aeval ρ (binPoly (M / 2))) ≤
        (ρ - 1) + ρ * (ρ ^ L - 1) := by
      have hp1 : 0 ≤ ρ - 1 := by linarith
      have h1 : (ρ - 1) * (((M % 2 : ℕ) : ℤ) : ℝ) ≤ ρ - 1 := by nlinarith
      have h2 : ρ * ((ρ - 1) * Polynomial.aeval ρ (binPoly (M / 2))) ≤ ρ * (ρ ^ L - 1) := by
        apply mul_le_mul_of_nonneg_left ih (by linarith)
      linarith
    have hrhs : (ρ - 1) + ρ * (ρ ^ L - 1) = ρ ^ (L + 1) - 1 := by
      rw [pow_succ']; ring
    linarith

/-- **Theorem 5 (Perron–Frobenius Gibbs Carry Expectation & Peak Bit-Length Bound):**
Along any `m`-step odd Syracuse cycle (`3^m < 2^S`) with characteristic root `ρ ∈ (1, 2)`:
1. The Gibbs-weighted average of `Q_{x_t}(ρ)` equals `1 / (2 - ρ)`.
2. At least one cycle step satisfies `1 ≤ (2 - ρ) * Q_{x_t}(ρ)` (and one `≤ 1`).
3. At that peak step `t`, `(ρ - 1) ≤ (2 - ρ) * (ρ^{L₂(3 x_t + 1)} - 1)`. -/
theorem perron_frobenius_gibbs_carry_expectation_and_peak (m : ℕ) (hm : 1 ≤ m)
    (x : ℕ → ℕ) (hodd : ∀ t, x t % 2 = 1)
    (hstep : ∀ t, x (t + 1) = syracuseOdd (x t)) (hper : x m = x 0)
    {ρ : ℝ} (hρ1 : 1 < ρ) (hρ2 : ρ < 2)
    (hρ : ρ ^ (∑ j ∈ Finset.range m, padicValNat 2 (3 * x j + 1)) = (ρ + 1) ^ m) :
    let partHalving := fun t => ∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1)
    let w := fun t => (ρ + 1) ^ (m - 1 - t) * ρ ^ partHalving t
    ((2 - ρ) * (∑ t ∈ Finset.range m, w t * Polynomial.aeval ρ (syracuseCarryPoly (x t))) =
      ∑ t ∈ Finset.range m, w t) ∧
    (∃ t ∈ Finset.range m, 1 ≤ (2 - ρ) * Polynomial.aeval ρ (syracuseCarryPoly (x t))) ∧
    (∃ t' ∈ Finset.range m, (2 - ρ) * Polynomial.aeval ρ (syracuseCarryPoly (x t')) ≤ 1) ∧
    (∃ t ∈ Finset.range m, ρ - 1 ≤ (2 - ρ) * (ρ ^ bitLength2 (3 * x t + 1) - 1)) := by
  intro partHalving w
  obtain ⟨hcyc, _⟩ := syracuse_cycle_curve_and_zariski_jet_divisibility m hm x hodd hstep hper
  have haev := congrArg (Polynomial.aeval ρ) hcyc
  simp only [map_add, map_sub, map_mul, map_pow, map_sum, aeval_X, map_one, map_ofNat] at haev
  have h0 : (ρ + 1) ^ m - ρ ^ partHalving m = 0 := by
    dsimp [partHalving]; linarith
  rw [h0, zero_mul, zero_add] at haev
  have hexp :
      (2 - ρ) * (∑ t ∈ Finset.range m, w t * Polynomial.aeval ρ (syracuseCarryPoly (x t))) =
        ∑ t ∈ Finset.range m, w t := by
    have haev' :
        ∑ t ∈ Finset.range m, w t =
          (2 - ρ) * ∑ t ∈ Finset.range m, w t * Polynomial.aeval ρ (syracuseCarryPoly (x t)) := by
      simpa [w, partHalving] using haev
    exact haev'.symm
  have hw_pos : ∀ t ∈ Finset.range m, 0 < w t := by
    intro t _
    dsimp [w]
    positivity
  have hne : (Finset.range m).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hpeak : ∃ t ∈ Finset.range m, 1 ≤ (2 - ρ) * Polynomial.aeval ρ (syracuseCarryPoly (x t)) := by
    by_contra hnone
    push Not at hnone
    have hlt : ∑ t ∈ Finset.range m, w t * ((2 - ρ) * Polynomial.aeval ρ (syracuseCarryPoly (x t))) <
        ∑ t ∈ Finset.range m, w t := by
      refine Finset.sum_lt_sum_of_nonempty hne ?_
      intro t ht
      have hlt_t := hnone t ht
      have hwt := hw_pos t ht
      nlinarith
    have hrew :
        ∑ t ∈ Finset.range m, w t * ((2 - ρ) * Polynomial.aeval ρ (syracuseCarryPoly (x t))) =
          (2 - ρ) * (∑ t ∈ Finset.range m, w t * Polynomial.aeval ρ (syracuseCarryPoly (x t))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro t _; ring
    linarith
  have hmin : ∃ t' ∈ Finset.range m, (2 - ρ) * Polynomial.aeval ρ (syracuseCarryPoly (x t')) ≤ 1 := by
    by_contra hnone
    push Not at hnone
    have hlt : ∑ t ∈ Finset.range m, w t <
        ∑ t ∈ Finset.range m, w t * ((2 - ρ) * Polynomial.aeval ρ (syracuseCarryPoly (x t))) := by
      refine Finset.sum_lt_sum_of_nonempty hne ?_
      intro t ht
      have hgt_t := hnone t ht
      have hwt := hw_pos t ht
      nlinarith
    have hrew :
        ∑ t ∈ Finset.range m, w t * ((2 - ρ) * Polynomial.aeval ρ (syracuseCarryPoly (x t))) =
          (2 - ρ) * (∑ t ∈ Finset.range m, w t * Polynomial.aeval ρ (syracuseCarryPoly (x t))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro t _; ring
    linarith
  refine ⟨hexp, hpeak, hmin, ?_⟩
  rcases hpeak with ⟨t, ht, hpeak_t⟩
  have hcarry_lt : syracuseCarryInt (x t) < 2 ^ bitLength2 (3 * x t + 1) := by
    have hle1 : syracuseCarryInt (x t) ≤ 2 * x t + x t := rippleCarryBits_le_add (2 * x t) (x t) true
    have hlt2 : 3 * x t + 1 < 2 ^ bitLength2 (3 * x t + 1) := (bitLength2_bounds (by omega)).2
    omega
  have hpoly_bd := binPoly_aeval_bound hρ1 (bitLength2 (3 * x t + 1)) (syracuseCarryInt (x t)) hcarry_lt
  change (ρ - 1) * Polynomial.aeval ρ (syracuseCarryPoly (x t)) ≤
    ρ ^ bitLength2 (3 * x t + 1) - 1 at hpoly_bd
  have hpos_2r : 0 < 2 - ρ := by linarith
  have hpos_r1 : 0 < ρ - 1 := by linarith
  have hcombined :
      ρ - 1 ≤ (2 - ρ) * ((ρ - 1) * Polynomial.aeval ρ (syracuseCarryPoly (x t))) := by
    calc ρ - 1 = (ρ - 1) * 1 := by ring
      _ ≤ (ρ - 1) * ((2 - ρ) * Polynomial.aeval ρ (syracuseCarryPoly (x t))) :=
          mul_le_mul_of_nonneg_left hpeak_t (le_of_lt hpos_r1)
      _ = (2 - ρ) * ((ρ - 1) * Polynomial.aeval ρ (syracuseCarryPoly (x t))) := by ring
  have hcombined2 :
      (2 - ρ) * ((ρ - 1) * Polynomial.aeval ρ (syracuseCarryPoly (x t))) ≤
        (2 - ρ) * (ρ ^ bitLength2 (3 * x t + 1) - 1) :=
    mul_le_mul_of_nonneg_left hpoly_bd (le_of_lt hpos_2r)
  exact ⟨t, ht, le_trans hcombined hcombined2⟩

private lemma padicValNat_two_pow_mul_odd (r q : ℕ) (hq : q % 2 = 1) :
    padicValNat 2 (2 ^ r * q) = r := by
  have hq0 : q ≠ 0 := by omega
  have hp0 : 2 ^ r * q ≠ 0 := Nat.mul_ne_zero (pow_ne_zero r (by decide)) hq0
  rw [Nat.padicValNat_def]
  refine le_antisymm ?_ ?_
  · by_contra hgt
    have hr1 : r + 1 ≤ multiplicity 2 (2 ^ r * q) := by omega
    have hd : 2 ^ (r + 1) ∣ 2 ^ r * q := (Nat.pow_dvd_iff_le_multiplicity (by decide) hp0).mpr hr1
    rw [pow_succ'] at hd
    have hmul_assoc : 2 ^ r * 2 ∣ 2 ^ r * q := by simpa [mul_comm] using hd
    have h2q : 2 ∣ q := (Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 2) r)).mp hmul_assoc
    omega
  · have hd : 2 ^ r ∣ 2 ^ r * q := dvd_mul_right _ _
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide) hp0).mp hd

private lemma odd_eq_two_pow_mul_imp_syracuseOdd (n k_val next : ℕ)
    (hnext_odd : next % 2 = 1) (heq : 3 * n + 1 = 2 ^ k_val * next) :
    padicValNat 2 (3 * n + 1) = k_val ∧ syracuseOdd n = next := by
  have hval : padicValNat 2 (3 * n + 1) = k_val := by
    rw [heq]
    exact padicValNat_two_pow_mul_odd k_val next hnext_odd
  have hsyr : syracuseOdd n = next := by
    unfold syracuseOdd
    rw [hval, heq, mul_comm (2 ^ k_val) next, Nat.mul_div_cancel _ (pow_pos (by decide) k_val)]
  exact ⟨hval, hsyr⟩

/-- **Theorem 6 (Two-Way Böhm–Sontacchi Cycle Realisability Theorem):**
For any halving schedule `k : ℕ → ℕ` (`1 ≤ k t` for `t < m`, `S = ∑_{t<m} k_t`, `3^m < 2^S`),
`(2^S - 3^m) ∣ B_Ω(2)` holds in `ℤ` **if and only if** `x_0 = B_Ω(2) / (2^S - 3^m)` initiates
a genuine positive odd `m`-step Syracuse cycle with exact step halvings `v₂(3 x_t + 1) = k_t`. -/
theorem bohm_sontacchi_iff_syracuse_cycle (m : ℕ) (hm : 1 ≤ m) (k : ℕ → ℕ)
    (hk : ∀ t < m, 1 ≤ k t) (hgt : 3 ^ m < 2 ^ (∑ j ∈ Finset.range m, k j)) :
    let P := fun t => ∑ j ∈ Finset.range t, k j
    let S := P m
    let B2 : ℤ := ∑ t ∈ Finset.range m, (3 : ℤ) ^ (m - 1 - t) * (2 : ℤ) ^ P t
    (((2 : ℤ) ^ S - (3 : ℤ) ^ m) ∣ B2) ↔
      (∃ x : ℕ → ℕ,
        (∀ t, x t % 2 = 1) ∧
        (∀ t, 0 < x t) ∧
        (∀ t, x (t + 1) = syracuseOdd (x t)) ∧
        (∀ t < m, padicValNat 2 (3 * x t + 1) = k t) ∧
        x m = x 0 ∧
        (x 0 : ℤ) * ((2 : ℤ) ^ S - (3 : ℤ) ^ m) = B2) := by
  intro P S B2
  constructor
  · rintro ⟨x0Z, hx0Z⟩
    let D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ m
    have hD_pos : 0 < D := by
      have hltZ : ((3 ^ m : ℕ) : ℤ) < ((2 ^ S : ℕ) : ℤ) := by exact_mod_cast hgt
      push_cast at hltZ
      dsimp [D]; linarith
    have hS_pos : 1 ≤ S := by
      have h0 := hk 0 (by omega)
      have hm_eq : m = (m - 1) + 1 := by omega
      dsimp [S, P]
      rw [hm_eq, Finset.sum_range_succ']
      omega
    have h2S_even : ((2 : ℤ) ^ S) % 2 = 0 := by
      have hS1 : S = (S - 1) + 1 := by omega
      rw [hS1, pow_succ']; omega
    have h3m_odd : ((3 : ℤ) ^ m) % 2 = 1 := by
      have : ∀ u : ℕ, ((3 : ℤ) ^ u) % 2 = 1 := by
        intro u; induction u with
        | zero => simp
        | succ u ih => rw [pow_succ']; omega
      exact this m
    have hD_odd : D % 2 = 1 := by dsimp [D]; omega
    have hcop2D : IsCoprime (2 : ℤ) D := ⟨-(D / 2), 1, by omega⟩
    let k_rot : ℕ → ℕ := fun t => k (t % m)
    have hk_rot : ∀ t, 1 ≤ k_rot t := fun t => hk (t % m) (Nat.mod_lt t (by omega))
    let P_rot : ℕ → ℕ → ℕ := fun t u => ∑ i ∈ Finset.range u, k_rot (t + i)
    let B_rot : ℕ → ℤ := fun t => ∑ u ∈ Finset.range m, (3 : ℤ) ^ (m - 1 - u) * (2 : ℤ) ^ P_rot t u
    have hP0 : ∀ u ≤ m, P_rot 0 u = P u := by
      intro u hu
      refine Finset.sum_congr rfl ?_
      intro i hi
      have him : i < m := lt_of_lt_of_le (Finset.mem_range.mp hi) hu
      dsimp [k_rot]
      rw [zero_add, Nat.mod_eq_of_lt him]
    have hB0 : B_rot 0 = B2 := by
      dsimp [B_rot, B2]
      refine Finset.sum_congr rfl ?_
      intro u hu
      have hum : u ≤ m := le_of_lt (Finset.mem_range.mp hu)
      rw [hP0 u hum]
    have hPm : ∀ t, P_rot t m = S := by
      intro t
      induction t with
      | zero => exact hP0 m le_rfl
      | succ t ih =>
        have hstep_l : P_rot (t + 1) m + k_rot t = ∑ i ∈ Finset.range (m + 1), k_rot (t + i) := by
          have hsum_eq : (∑ i ∈ Finset.range m, k_rot (t + 1 + i)) =
              ∑ i ∈ Finset.range m, k_rot (t + (i + 1)) :=
            Finset.sum_congr rfl fun i _ => congrArg k_rot (by omega)
          dsimp [P_rot]
          rw [Finset.sum_range_succ' (fun i => k_rot (t + i)) m, add_zero, hsum_eq, add_comm]
        have hstep_r : ∑ i ∈ Finset.range (m + 1), k_rot (t + i) = P_rot t m + k_rot (t + m) := by
          dsimp [P_rot]
          rw [Finset.sum_range_succ]
        have hk_per : k_rot (t + m) = k_rot t := by
          dsimp [k_rot]; rw [Nat.add_mod_right]
        omega
    have hBm : B_rot m = B_rot 0 := by
      dsimp [B_rot, P_rot, k_rot]
      refine Finset.sum_congr rfl ?_
      intro u _
      congr 2
      refine Finset.sum_congr rfl ?_
      intro i _
      simp only [zero_add, add_comm m i, Nat.add_mod_right]
    have hP_shift : ∀ t u, P_rot t (u + 1) = k_rot t + P_rot (t + 1) u := by
      intro t u
      dsimp [P_rot]
      rw [Finset.sum_range_succ', add_zero, add_comm]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro i _; ring_nf
    have hB_rec : ∀ t, 3 * B_rot t + D = (2 : ℤ) ^ (k_rot t) * B_rot (t + 1) := by
      intro t
      let m1 := m - 1
      have hm_eq : m = m1 + 1 := by omega
      have hrange_eq : Finset.range m = Finset.range (m1 + 1) := congrArg Finset.range hm_eq
      have hlhs : 3 * B_rot t =
          (∑ u ∈ Finset.range m1, (3 : ℤ) ^ (m1 - u) * (2 : ℤ) ^ (P_rot t (u + 1))) +
            (3 : ℤ) ^ m := by
        dsimp [B_rot]
        rw [hrange_eq]
        have hrew_sum :
            (∑ u ∈ Finset.range (m1 + 1), (3 : ℤ) ^ (m - 1 - u) * (2 : ℤ) ^ P_rot t u) =
              ∑ u ∈ Finset.range (m1 + 1), (3 : ℤ) ^ (m1 - u) * (2 : ℤ) ^ P_rot t u := rfl
        rw [hrew_sum, Finset.sum_range_succ']
        simp only [P_rot, Finset.range_zero, Finset.sum_empty, pow_zero, mul_one, Nat.sub_zero]
        rw [mul_add, Finset.mul_sum]
        have hm1_term : (3 : ℤ) * (3 : ℤ) ^ m1 = (3 : ℤ) ^ m := by
          rw [hm_eq, pow_succ']
        rw [hm1_term]
        congr 1
        refine Finset.sum_congr rfl ?_
        intro u hu
        have hu_lt : u < m1 := Finset.mem_range.mp hu
        have hexp : m1 - (u + 1) + 1 = m1 - u := by omega
        calc (3 : ℤ) * ((3 : ℤ) ^ (m1 - (u + 1)) * (2 : ℤ) ^ (∑ i ∈ Finset.range (u + 1), k_rot (t + i)))
            = (3 : ℤ) ^ (m1 - (u + 1) + 1) * (2 : ℤ) ^ (∑ i ∈ Finset.range (u + 1), k_rot (t + i)) := by
                rw [pow_succ']; ring
          _ = (3 : ℤ) ^ (m1 - u) * (2 : ℤ) ^ (P_rot t (u + 1)) := by rw [hexp]
      have hrhs : (2 : ℤ) ^ (k_rot t) * B_rot (t + 1) =
          (∑ u ∈ Finset.range m1, (3 : ℤ) ^ (m1 - u) * (2 : ℤ) ^ (P_rot t (u + 1))) +
            (2 : ℤ) ^ S := by
        dsimp [B_rot]
        rw [hrange_eq]
        have hrew_sum :
            (∑ u ∈ Finset.range (m1 + 1), (3 : ℤ) ^ (m - 1 - u) * (2 : ℤ) ^ P_rot (t + 1) u) =
              ∑ u ∈ Finset.range (m1 + 1), (3 : ℤ) ^ (m1 - u) * (2 : ℤ) ^ P_rot (t + 1) u := rfl
        rw [hrew_sum, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, mul_add, Finset.mul_sum]
        have hlast_exp : k_rot t + P_rot (t + 1) m1 = S := by
          rw [← hP_shift t m1, ← hm_eq, hPm t]
        have hlast : (2 : ℤ) ^ (k_rot t) * (2 : ℤ) ^ (P_rot (t + 1) m1) = (2 : ℤ) ^ S := by
          rw [← pow_add, hlast_exp]
        rw [hlast]
        congr 1
        refine Finset.sum_congr rfl ?_
        intro u _
        rw [hP_shift t u, pow_add]
        ring
      rw [hlhs, hrhs]
      dsimp [D]
      ring
    have hB_pos : ∀ t, 0 < B_rot t := by
      intro t
      dsimp [B_rot]
      apply Finset.sum_pos
      · intro u _; positivity
      · exact Finset.nonempty_range_iff.mpr (by omega)
    have hB_odd : ∀ t, B_rot t % 2 = 1 := by
      intro t
      let m1 := m - 1
      have hm_eq : m = m1 + 1 := by omega
      have hrange_eq : Finset.range m = Finset.range (m1 + 1) := congrArg Finset.range hm_eq
      dsimp [B_rot]
      rw [hrange_eq]
      have hrew_sum :
          (∑ u ∈ Finset.range (m1 + 1), (3 : ℤ) ^ (m - 1 - u) * (2 : ℤ) ^ P_rot t u) =
            ∑ u ∈ Finset.range (m1 + 1), (3 : ℤ) ^ (m1 - u) * (2 : ℤ) ^ P_rot t u := rfl
      rw [hrew_sum, Finset.sum_range_succ']
      simp only [P_rot, Finset.range_zero, Finset.sum_empty, pow_zero, mul_one, Nat.sub_zero]
      have hsum_even :
          (∑ u ∈ Finset.range m1,
            (3 : ℤ) ^ (m1 - (u + 1)) * (2 : ℤ) ^ (∑ i ∈ Finset.range (u + 1), k_rot (t + i))) % 2 = 0 := by
        have h2dvd : (2 : ℤ) ∣ ∑ u ∈ Finset.range m1,
            (3 : ℤ) ^ (m1 - (u + 1)) * (2 : ℤ) ^ (∑ i ∈ Finset.range (u + 1), k_rot (t + i)) := by
          apply Finset.dvd_sum
          intro u _
          apply dvd_mul_of_dvd_right
          have hge1 : 1 ≤ ∑ i ∈ Finset.range (u + 1), k_rot (t + i) := by
            rw [Finset.sum_range_succ']
            simp only [add_zero]
            have := hk_rot t
            omega
          exact dvd_pow_self (2 : ℤ) (by omega)
        exact Int.emod_eq_zero_of_dvd h2dvd
      have h3m1_odd : ((3 : ℤ) ^ m1) % 2 = 1 := by
        have : ∀ u : ℕ, ((3 : ℤ) ^ u) % 2 = 1 := by
          intro u; induction u with
          | zero => simp
          | succ u ih => rw [pow_succ']; omega
        exact this m1
      omega
    have hB_dvd : ∀ t, D ∣ B_rot t := by
      intro t
      induction t with
      | zero => rw [hB0]; exact ⟨x0Z, hx0Z⟩
      | succ t ih =>
        have hmul_dvd : D ∣ (2 : ℤ) ^ (k_rot t) * B_rot (t + 1) := by
          rw [← hB_rec t]
          exact dvd_add (dvd_mul_of_dvd_right ih 3) dvd_rfl
        have hcop_pow : IsCoprime ((2 : ℤ) ^ (k_rot t)) D := hcop2D.pow_left
        exact hcop_pow.symm.dvd_of_dvd_mul_left hmul_dvd
    let x : ℕ → ℕ := fun t => (B_rot t / D).toNat
    have hx_spec : ∀ t, (x t : ℤ) * D = B_rot t := by
      intro t
      have hq_nonneg : 0 ≤ B_rot t / D := Int.ediv_nonneg (le_of_lt (hB_pos t)) (le_of_lt hD_pos)
      have hx_eq : (x t : ℤ) = B_rot t / D := Int.toNat_of_nonneg hq_nonneg
      rw [hx_eq, mul_comm]
      exact Int.mul_ediv_cancel' (hB_dvd t)
    have hx_pos : ∀ t, 0 < x t := by
      intro t
      have h0 : 0 < (x t : ℤ) * D := by rw [hx_spec t]; exact hB_pos t
      have hxZ : 0 < (x t : ℤ) := by nlinarith
      exact_mod_cast hxZ
    have hx_odd : ∀ t, x t % 2 = 1 := by
      intro t
      have hprod_odd : ((x t : ℤ) * D) % 2 = 1 := by rw [hx_spec t]; exact hB_odd t
      have hxZ_odd : (x t : ℤ) % 2 = 1 := by
        rcases Int.emod_two_eq_zero_or_one (x t : ℤ) with h0 | h1
        · have h0mul : ((x t : ℤ) * D) % 2 = 0 := by
            rw [Int.mul_emod, h0, zero_mul, Int.zero_emod]
          omega
        · exact h1
      omega
    have hx_step_eq : ∀ t, 3 * x t + 1 = 2 ^ k_rot t * x (t + 1) := by
      intro t
      have hZ : ((3 * x t + 1 : ℕ) : ℤ) * D = ((2 ^ k_rot t * x (t + 1) : ℕ) : ℤ) * D := by
        push_cast
        calc (3 * (x t : ℤ) + 1) * D = 3 * ((x t : ℤ) * D) + D := by ring
          _ = 3 * B_rot t + D := by rw [hx_spec t]
          _ = (2 : ℤ) ^ (k_rot t) * B_rot (t + 1) := hB_rec t
          _ = (2 : ℤ) ^ (k_rot t) * ((x (t + 1) : ℤ) * D) := by rw [hx_spec (t + 1)]
          _ = ((2 : ℤ) ^ (k_rot t) * (x (t + 1) : ℤ)) * D := by ring
      have hZc : ((3 * x t + 1 : ℕ) : ℤ) = ((2 ^ k_rot t * x (t + 1) : ℕ) : ℤ) :=
        mul_right_cancel₀ (ne_of_gt hD_pos) hZ
      exact_mod_cast hZc
    have hx_val_syr : ∀ t, padicValNat 2 (3 * x t + 1) = k_rot t ∧ x (t + 1) = syracuseOdd (x t) := by
      intro t
      obtain ⟨hv, hs⟩ := odd_eq_two_pow_mul_imp_syracuseOdd (x t) (k_rot t) (x (t + 1)) (hx_odd (t + 1)) (hx_step_eq t)
      exact ⟨hv, hs.symm⟩
    refine ⟨x, hx_odd, hx_pos, fun t => (hx_val_syr t).2, ?_, ?_, ?_⟩
    · intro t ht
      rw [(hx_val_syr t).1]
      dsimp [k_rot]; rw [Nat.mod_eq_of_lt ht]
    · have hmZ : (x m : ℤ) * D = (x 0 : ℤ) * D := by rw [hx_spec m, hx_spec 0, hBm]
      have hZc : (x m : ℤ) = (x 0 : ℤ) := mul_right_cancel₀ (ne_of_gt hD_pos) hmZ
      exact_mod_cast hZc
    · rw [hx_spec 0, hB0]
  · rintro ⟨x, hodd, _, hstep, hvals, hper, hB_eq⟩
    exact ⟨(x 0 : ℤ), by rw [mul_comm, hB_eq]⟩

private lemma polyEnergy2_eq_sum_range (R : Polynomial ℤ) (M : ℕ)
    (hM : ∀ i ∈ R.support, i < M) :
    polyEnergy2 R = ∑ i ∈ Finset.range M, (R.coeff i) ^ 2 := by
  unfold polyEnergy2
  refine Finset.sum_subset ?_ ?_
  · intro i hi
    exact Finset.mem_range.mpr (hM i hi)
  · intro i _ hi_not
    have hcoeff : R.coeff i = 0 := by simpa [Polynomial.mem_support_iff] using hi_not
    simp [hcoeff]

private lemma polyEnergy2_C_add_X_mul (c : ℤ) (P : Polynomial ℤ) :
    polyEnergy2 (Polynomial.C c + Polynomial.X * P) = c ^ 2 + polyEnergy2 P := by
  let Q := Polynomial.C c + Polynomial.X * P
  let N := max (Q.natDegree + 1) (P.natDegree + 1)
  have hN_P : ∀ i ∈ P.support, i < N := by
    intro i hi
    have hle := Polynomial.le_natDegree_of_mem_supp i hi
    omega
  have hN_Q : ∀ i ∈ Q.support, i < N + 1 := by
    intro i hi
    have hle := Polynomial.le_natDegree_of_mem_supp i hi
    omega
  rw [polyEnergy2_eq_sum_range Q (N + 1) hN_Q, polyEnergy2_eq_sum_range P N hN_P, Finset.sum_range_succ']
  have hQ0 : Q.coeff 0 = c := by simp [Q]
  have hQi : ∀ i : ℕ, Q.coeff (i + 1) = P.coeff i := by
    intro i
    dsimp [Q]
    rw [coeff_C_of_ne_zero (Nat.succ_ne_zero i), coeff_X_mul, zero_add]
  rw [hQ0, add_comm]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _; rw [hQi i]

private lemma adjOnes2_le_popcount2 (m : ℕ) : adjOnes2 m ≤ popcount2 m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [popcount2_zero]
    · have ih_half := ih (m / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hm0) (by decide))
      rw [adjOnes2_step hm0]
      conv_rhs => rw [popcount2]; simp [hm0]
      by_cases hm4 : m % 4 = 3
      · have hm2 : m % 2 = 1 := by omega
        simp [hm4, hm2]; omega
      · simp [hm4]; omega

/-- **Theorem 7 (Unit-Circle Parseval Energy & Ising `11`-Correlation Law):**
For every `m : ℕ`, the Parseval `ℓ²` coefficient energy `E_2(P) = ∑_i coeff_i(P)^2` satisfies:
`E_2(f_m) = s_2(m)` and `E_2((2 - X) f_m) + 4 * adjOnes2(m) = 5 * s_2(m)`, forcing
`s_2(m) ≤ E_2((2 - X) f_m) ≤ 5 * s_2(m)`. -/
theorem parseval_ising_carry_energy_identity (m : ℕ) :
    polyEnergy2 (binPoly m) = (popcount2 m : ℤ) ∧
    polyEnergy2 ((2 - Polynomial.X) * binPoly m) + 4 * (adjOnes2 m : ℤ) = 5 * (popcount2 m : ℤ) ∧
    (popcount2 m : ℤ) ≤ polyEnergy2 ((2 - Polynomial.X) * binPoly m) ∧
    polyEnergy2 ((2 - Polynomial.X) * binPoly m) ≤ 5 * (popcount2 m : ℤ) := by
  have h1 : ∀ n : ℕ, polyEnergy2 (binPoly n) = (popcount2 n : ℤ) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [polyEnergy2, popcount2_zero]
      · have ih_half := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide))
        rw [binPoly_ne_zero_eq hn0, polyEnergy2_C_add_X_mul, ih_half]
        conv_rhs => rw [popcount2]; simp [hn0]
        rcases Nat.mod_two_eq_zero_or_one n with h0 | h1m
        · have hcast : ((n % 2 : ℕ) : ℤ) = 0 := by omega
          rw [hcast]; omega
        · have hcast : ((n % 2 : ℕ) : ℤ) = 1 := by omega
          rw [hcast]; omega
  have h2 : ∀ n : ℕ,
      polyEnergy2 ((2 - Polynomial.X) * binPoly n) + 4 * (adjOnes2 n : ℤ) = 5 * (popcount2 n : ℤ) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [polyEnergy2, popcount2_zero]
      · have ih_half := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide))
        let b0 : ℤ := ((n % 2 : ℕ) : ℤ)
        let b1 : ℤ := (((n / 2) % 2 : ℕ) : ℤ)
        let P2 : Polynomial ℤ := binPoly ((n / 2) / 2)
        let R : Polynomial ℤ := (2 - Polynomial.X) * P2 - Polynomial.C b1
        have hbin_half : binPoly (n / 2) = Polynomial.C b1 + Polynomial.X * P2 :=
          binPoly_step_decomp (n / 2)
        have hmul_half : (2 - Polynomial.X) * binPoly (n / 2) = Polynomial.C (2 * b1) + Polynomial.X * R := by
          rw [hbin_half]
          dsimp [R]
          simp only [map_mul, map_ofNat]
          ring
        have hE_half : polyEnergy2 ((2 - Polynomial.X) * binPoly (n / 2)) = (2 * b1) ^ 2 + polyEnergy2 R := by
          rw [hmul_half, polyEnergy2_C_add_X_mul]
        have hbin_cur : binPoly n = Polynomial.C b0 + Polynomial.X * (Polynomial.C b1 + Polynomial.X * P2) := by
          rw [binPoly_step_decomp n, hbin_half]
        have hmul_cur : (2 - Polynomial.X) * binPoly n =
            Polynomial.C (2 * b0) + Polynomial.X * (Polynomial.C (2 * b1 - b0) + Polynomial.X * R) := by
          rw [hbin_cur]
          dsimp [R]
          simp only [map_sub, map_mul, map_ofNat]
          ring
        have hE_cur : polyEnergy2 ((2 - Polynomial.X) * binPoly n) =
            (2 * b0) ^ 2 + (2 * b1 - b0) ^ 2 + polyEnergy2 R := by
          rw [hmul_cur, polyEnergy2_C_add_X_mul, polyEnergy2_C_add_X_mul, add_assoc]
        have hdiffE : polyEnergy2 ((2 - Polynomial.X) * binPoly n) =
            5 * b0 ^ 2 - 4 * b0 * b1 + polyEnergy2 ((2 - Polynomial.X) * binPoly (n / 2)) := by
          rw [hE_cur, hE_half]; ring
        have hb0_cases : b0 = 0 ∨ b0 = 1 := by dsimp [b0]; omega
        have hb0_sq : b0 ^ 2 = b0 := by
          rcases hb0_cases with h | h <;> rw [h] <;> norm_num
        have hb0b1 : b0 * b1 = (if n % 4 = 3 then (1 : ℤ) else 0) := by
          have h01 : (b0 = 0 ∧ n % 2 = 0) ∨ (b0 = 1 ∧ n % 2 = 1) := by dsimp [b0]; omega
          have h11 : (b1 = 0 ∧ (n / 2) % 2 = 0) ∨ (b1 = 1 ∧ (n / 2) % 2 = 1) := by dsimp [b1]; omega
          rcases h01 with ⟨hb0v, hm0⟩ | ⟨hb0v, hm0⟩ <;>
            rcases h11 with ⟨hb1v, hm1⟩ | ⟨hb1v, hm1⟩ <;>
            rw [hb0v, hb1v] <;> split_ifs <;> omega
        have hpop : (popcount2 n : ℤ) = b0 + (popcount2 (n / 2) : ℤ) := by
          have hp_nat : popcount2 n = n % 2 + popcount2 (n / 2) := by
            conv_lhs => rw [popcount2]
            simp [hn0]
          rw [hp_nat, Nat.cast_add]
        have hadj : (adjOnes2 n : ℤ) = (if n % 4 = 3 then (1 : ℤ) else 0) + (adjOnes2 (n / 2) : ℤ) := by
          rw [adjOnes2_step hn0]
          split_ifs <;> omega
        rw [hb0_sq, mul_assoc 4 b0 b1, hb0b1] at hdiffE
        linarith
  have h1m := h1 m
  have h2m := h2 m
  have hle : (adjOnes2 m : ℤ) ≤ (popcount2 m : ℤ) := by exact_mod_cast adjOnes2_le_popcount2 m
  have h0_adj : (0 : ℤ) ≤ (adjOnes2 m : ℤ) := by positivity
  refine ⟨h1m, h2m, by linarith, by linarith⟩

/-- **Theorem 8 (`F7` Mahler Rational Ghost Continuation Barrier):**
On the positive rational `F3` fixed point `x_0 = 1/5` (`S = 3, m = 1`, `3 * (1/5) + 1 = 8/5 = 2^3 * (1/5)`),
the periodic `2`-adic bit polynomials `N(X) = 1 + X^2 + X^3 - X^4` and
`M(X) = 1 + X + X^2 + X^3 - X^5 - X^6` satisfy the cleared-denominator Frey–carry curve
`(X + 1) N(X) + (1 - X^4) - X^3 N(X) = (2 - X) M(X)` identically in `ℤ[X]`:
1. At `X = 2`, `N(2) / (1 - 2^4) = 1/5` and `M(2) / (1 - 2^4) = 27/5 > 0`.
2. At **every** complex root `z` of `z^3 = z + 1`, `1 - z^4 ≠ 0` and `(2 - z) * (M(z) / (1 - z^4)) = 1`
   (including positivity at the Perron–Frobenius root `ρ_{3,1} ∈ (1, 2)`).
3. Yet `(1 - X^4) ∤ M(X)` over `ℤ[X]` because `M(1) = 2 ≠ 0` enforces an unavoidable unit-circle pole at `X = 1`. -/
theorem f7_mahler_rational_ghost_continuation_barrier :
    let N : Polynomial ℤ := 1 + Polynomial.X ^ 2 + Polynomial.X ^ 3 - Polynomial.X ^ 4
    let M : Polynomial ℤ :=
      1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 - Polynomial.X ^ 5 - Polynomial.X ^ 6
    ((Polynomial.X + 1) * N + (1 - Polynomial.X ^ 4) - Polynomial.X ^ 3 * N =
      (2 - Polynomial.X) * M) ∧
    (N.eval 2 = -3 ∧ M.eval 2 = -81 ∧ (1 - (2 : ℤ) ^ 4) = -15 ∧ M.eval 1 = 2 ∧ N.eval 1 = 2) ∧
    (∀ z : ℂ, z ^ 3 = z + 1 →
      1 - z ^ 4 ≠ 0 ∧ (2 - z) * (Polynomial.aeval z M / (1 - z ^ 4)) = 1) ∧
    (∀ ρ : ℝ, 1 < ρ → ρ < 2 → ρ ^ 3 = ρ + 1 →
      0 < Polynomial.aeval ρ M / (1 - ρ ^ 4)) ∧
    (¬ ∃ Q : Polynomial ℤ, (1 - Polynomial.X ^ 4) * Q = M) := by
  intro N M
  have hid : (Polynomial.X + 1) * N + (1 - Polynomial.X ^ 4) - Polynomial.X ^ 3 * N =
      (2 - Polynomial.X) * M := by
    dsimp [N, M]; ring
  have hevals : N.eval 2 = -3 ∧ M.eval 2 = -81 ∧ (1 - (2 : ℤ) ^ 4) = -15 ∧
      M.eval 1 = 2 ∧ N.eval 1 = 2 := by
    dsimp [N, M]
    simp only [eval_sub, eval_add, eval_pow, eval_X, eval_one]
    norm_num
  have hroots : ∀ z : ℂ, z ^ 3 = z + 1 →
      1 - z ^ 4 ≠ 0 ∧ (2 - z) * (Polynomial.aeval z M / (1 - z ^ 4)) = 1 := by
    intro z hz
    have hden_ne : 1 - z ^ 4 ≠ 0 := by
      intro hden0
      have hz4 : z ^ 4 = 1 := by linear_combination -hden0
      have hnorm4 : ‖z‖ ^ 4 = 1 := by rw [← norm_pow, hz4, norm_one]
      have hz1 : ‖z‖ = 1 := by
        rcases lt_trichotomy ‖z‖ 1 with hlt | he | hgt'
        · have hp := pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide : 4 ≠ 0)
          rw [one_pow] at hp; linarith
        · exact he
        · have hp := pow_lt_pow_left₀ hgt' (by norm_num : (0 : ℝ) ≤ 1) (by decide : 4 ≠ 0)
          rw [one_pow] at hp; linarith
      have huc := ((unit_circle_roots_iff_eisenstein_seven_divisibility (S := 3) (m := 1) le_rfl).1 z).mp
        ⟨hz1, by simpa using hz⟩
      omega
    have haev := congrArg (Polynomial.aeval z) hid
    simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_one, map_ofNat] at haev
    have hlhs_eq : (z + 1) * Polynomial.aeval z N + (1 - z ^ 4) - z ^ 3 * Polynomial.aeval z N =
        1 - z ^ 4 := by
      have hsub : (z + 1) - z ^ 3 = 0 := by linear_combination -hz
      calc (z + 1) * Polynomial.aeval z N + (1 - z ^ 4) - z ^ 3 * Polynomial.aeval z N
          = ((z + 1) - z ^ 3) * Polynomial.aeval z N + (1 - z ^ 4) := by ring
        _ = 1 - z ^ 4 := by rw [hsub, zero_mul, zero_add]
    have hmul_eq : (2 - z) * Polynomial.aeval z M = 1 - z ^ 4 := by
      simpa [hlhs_eq] using haev.symm
    refine ⟨hden_ne, ?_⟩
    rw [mul_div_assoc', hmul_eq, div_self hden_ne]
  have hrho_pos : ∀ ρ : ℝ, 1 < ρ → ρ < 2 → ρ ^ 3 = ρ + 1 →
      0 < Polynomial.aeval ρ M / (1 - ρ ^ 4) := by
    intro ρ hρ1 hρ2 hρ
    have hden_ne : 1 - ρ ^ 4 ≠ 0 := by
      have h4 : 1 < ρ ^ 4 := by
        have := pow_lt_pow_left₀ hρ1 (by norm_num) (by decide : 4 ≠ 0)
        simpa using this
      linarith
    have haev := congrArg (Polynomial.aeval ρ) hid
    simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_one, map_ofNat] at haev
    have hlhs_eq : (ρ + 1) * Polynomial.aeval ρ N + (1 - ρ ^ 4) - ρ ^ 3 * Polynomial.aeval ρ N =
        1 - ρ ^ 4 := by
      have hsub : (ρ + 1) - ρ ^ 3 = 0 := by linarith
      calc (ρ + 1) * Polynomial.aeval ρ N + (1 - ρ ^ 4) - ρ ^ 3 * Polynomial.aeval ρ N
          = ((ρ + 1) - ρ ^ 3) * Polynomial.aeval ρ N + (1 - ρ ^ 4) := by ring
        _ = 1 - ρ ^ 4 := by rw [hsub, zero_mul, zero_add]
    have hmul_eq : (2 - ρ) * Polynomial.aeval ρ M = 1 - ρ ^ 4 := by
      simpa [hlhs_eq] using haev.symm
    have hprod : (2 - ρ) * (Polynomial.aeval ρ M / (1 - ρ ^ 4)) = 1 := by
      rw [mul_div_assoc', hmul_eq, div_self hden_ne]
    have h2r : 0 < 2 - ρ := by linarith
    nlinarith
  have hno_div : ¬ ∃ Q : Polynomial ℤ, (1 - Polynomial.X ^ 4) * Q = M := by
    rintro ⟨Q, hQ⟩
    have hev1 := congrArg (Polynomial.eval 1) hQ
    simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_X] at hev1
    have hM1 : M.eval 1 = 2 := hevals.2.2.2.1
    linarith
  exact ⟨hid, hevals, hroots, hrho_pos, hno_div⟩

end InvariantFilterSoundness
