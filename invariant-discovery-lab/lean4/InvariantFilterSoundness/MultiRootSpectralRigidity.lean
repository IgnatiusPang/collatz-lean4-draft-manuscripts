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
import InvariantFilterSoundness.MultiRootSpectrumCore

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
