/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracusePrimitiveHadamardAndPostnikovBase
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Syracuse Primitive Transfer, Parseval Aliasing, and Coset Ceiling (`SB #752` Base)

Foundational analytic companion to `SyracusePrimitiveHadamardAndPostnikovCore`:
- Spectral definitions (`syracuseDiagLambda`, `syracuseStepOperatorMatrix`, `cTwoP`, `qM`,
  `sigmaPlusSq`, `sigmaPlus`, `cosetMaxEig`),
- Promoted elementary weight, unit-circle, cube-root-of-unity (`omega3`), and finite Poisson helpers,
- Theorem A2: exact primitive Parseval aliasing identity, negative deficit, limit `C_2(3, α)`,
  and diagonal-times-Hadamard flat single-character output norm,
- Strict universal bounds `1 < σ_+(α) < √3`, exact 6-mode coset eigenvalue ceiling
  `cosetMaxEig θ₀ z ≤ σ_+(α)^2`, 3-point discrete Fourier identity, and closed form for `d, b`.

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
Zero `sorry`, zero `native_decide`, zero `maxHeartbeats`, zero `MeasureTheory`, zero `Padic`.
-/

namespace CollatzAnalytic

open Finset Complex Filter Topology
open scoped BigOperators

/-! ## Section 1: Spectral Definitions -/

/-- Diagonal Syracuse transfer multiplier on level `M + 1` mode `m'` at exponent `α`. -/
noncomputable def syracuseDiagLambda (M m' : ℕ) (α : ℝ) : ℂ :=
  let z : ℝ := (2 : ℝ) ^ (-α)
  let u : ℂ := Complex.exp (Real.pi * Complex.I * (m' : ℂ) / ((3 ^ M : ℕ) : ℂ))
  ((1 - (z : ℂ)) * u) / (1 - (z : ℂ) * u)

/-- Exact finite-level transfer matrix entry `Λ_{M+1}(m', α) · G_{M, c}(m', m)`. -/
noncomputable def syracuseStepOperatorMatrix (M : ℕ) (c : ℤ) (α : ℝ) (m' m : ℕ) : ℂ :=
  syracuseDiagLambda M m' α * syracuseCouplingG M c m' m

/-- Parseval variance constant `C_2(p, α) = p (1 - 2^{-α}) / (1 + 2^{-α})`. -/
noncomputable def cTwoP (p α : ℝ) : ℝ :=
  p * (1 - (2 : ℝ) ^ (-α)) / (1 + (2 : ℝ) ^ (-α))

/-- Primitive aliasing decay factor `q_M(α) = 2^{-2 α · 3^{M - 1}}`. -/
noncomputable def qM (M : ℕ) (α : ℝ) : ℝ :=
  (2 : ℝ) ^ (-2 * α * (3 ^ (M - 1) : ℝ))

/-- Squared asymptotic 6-mode coset spectral norm `σ_+(α)^2`. -/
noncomputable def sigmaPlusSq (α : ℝ) : ℝ :=
  let z : ℝ := (2 : ℝ) ^ (-α)
  1 + (1 - z) ^ 2 * (1 / (1 + z) ^ 2 + (1 + z ^ 2) / (1 + z ^ 2 + z ^ 4))

/-- Asymptotic 6-mode coset spectral norm `σ_+(α) = √(σ_+(α)^2)`. -/
noncomputable def sigmaPlus (α : ℝ) : ℝ := Real.sqrt (sigmaPlusSq α)

/-- Maximum eigenvalue of a 6-mode coset block at base angle `θ₀` and weight `z`. -/
noncomputable def cosetMaxEig (θ₀ z : ℝ) : ℝ :=
  let u : ℂ := (z ^ 2 : ℂ) * Complex.exp (2 * Complex.I * θ₀)
  let ub : ℂ := (z ^ 2 : ℂ) * Complex.exp (-2 * Complex.I * θ₀)
  3 * ((1 - z) / (1 + z)) *
    ((1 - z ^ 12) + ‖u * (1 - z ^ 8) + ub ^ 2 * (1 - z ^ 4)‖) / ‖1 - u ^ 3‖ ^ 2

/-! ## Section 2: Promoted Weight, Unit-Circle, Cube-Root, and Finite Poisson Helpers -/

lemma two_rpow_neg_bounds {α : ℝ} (hα : 0 < α) :
    0 < (2 : ℝ) ^ (-α) ∧ (2 : ℝ) ^ (-α) < 1 :=
  ⟨Real.rpow_pos_of_pos (by norm_num) _,
   Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)⟩
lemma qM_eq_z_pow (M : ℕ) (α : ℝ) : qM M α = ((2 : ℝ) ^ (-α)) ^ (2 * 3 ^ (M - 1)) := by
  unfold qM
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1; push_cast; ring
lemma norm_exp_I_mul_real (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by simp
lemma norm_eZ_one (N : ℕ) (k : ℤ) : ‖eZ N k‖ = 1 := by
  unfold eZ
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (N : ℂ) =
    ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma c_norm_sq_eq (w : ℂ) : ((‖w‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ w * w := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
lemma syracuseDiagLambda_norm_sq (M m' : ℕ) {α : ℝ} (hα : 0 < α) :
    ‖syracuseDiagLambda M m' α‖ ^ 2 =
      (1 - (2 : ℝ) ^ (-α)) ^ 2 /
        ‖1 - (((2 : ℝ) ^ (-α) : ℝ) : ℂ) *
          Complex.exp (Real.pi * Complex.I * (m' : ℂ) / ((3 ^ M : ℕ) : ℂ))‖ ^ 2 := by
  have ⟨_, hz1⟩ := two_rpow_neg_bounds hα
  unfold syracuseDiagLambda; dsimp only
  have hu : ‖Complex.exp (Real.pi * Complex.I * (m' : ℂ) / ((3 ^ M : ℕ) : ℂ))‖ = 1 := by
    rw [show Real.pi * Complex.I * (m' : ℂ) / ((3 ^ M : ℕ) : ℂ) =
      Complex.I * ((Real.pi * (m' : ℝ) / ((3 ^ M : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; ring,
      norm_exp_I_mul_real]
  rw [norm_div, div_pow, norm_mul, hu, mul_one,
    show 1 - (((2 : ℝ) ^ (-α) : ℝ) : ℂ) = ((1 - (2 : ℝ) ^ (-α) : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]

lemma ne_one_sub_mul_unit {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) {u : ℂ} (hu : ‖u‖ = 1) :
    1 - (z : ℂ) * u ≠ 0 := fun h => by
  have : ‖(z : ℂ) * u‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
  rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz0] at this
  linarith

private lemma poisson_partial_frac {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) {u : ℂ} (hu : ‖u‖ = 1) :
    (((1 - z ^ 2) / ‖1 - (z : ℂ) * u‖ ^ 2 : ℝ) : ℂ) =
      1 + (z : ℂ) * u / (1 - (z : ℂ) * u) +
        (z : ℂ) * starRingEnd ℂ u / (1 - (z : ℂ) * starRingEnd ℂ u) := by
  have h1 := ne_one_sub_mul_unit hz0 hz1 hu
  have hu_c : ‖starRingEnd ℂ u‖ = 1 := by rwa [Complex.norm_conj]
  have h2 := ne_one_sub_mul_unit hz0 hz1 hu_c
  have huu : u * starRingEnd ℂ u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  have hnsq : (‖1 - (z : ℂ) * u‖ : ℂ) ^ 2 =
      (1 - (z : ℂ) * u) * (1 - (z : ℂ) * starRingEnd ℂ u) := by
    have := c_norm_sq_eq (1 - (z : ℂ) * u)
    rw [map_sub, map_one, map_mul, Complex.conj_ofReal] at this
    rw [← Complex.ofReal_pow, this, mul_comm]
  push_cast; rw [hnsq]; field_simp [h1, h2]
  linear_combination (z : ℂ) ^ 2 * huu

private lemma finite_geom_frac_sum {N : ℕ} (hN : 0 < N) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    ∑ k ∈ Finset.range N, ((z : ℂ) * eZ N (k : ℤ)) / (1 - (z : ℂ) * eZ N (k : ℤ)) =
      (N : ℂ) * (z : ℂ) ^ N / (1 - (z : ℂ) ^ N) := by
  have hden : 1 - (z : ℂ) ^ N ≠ 0 := by
    exact_mod_cast (sub_pos.mpr (pow_lt_one₀ hz0.le hz1 hN.ne')).ne'
  have hterm : ∀ k ∈ Finset.range N,
      ((z : ℂ) * eZ N (k : ℤ)) / (1 - (z : ℂ) * eZ N (k : ℤ)) =
        (1 - (z : ℂ) ^ N)⁻¹ *
          ∑ j ∈ Finset.range N, (z : ℂ) ^ (j + 1) * eZ N ((j + 1 : ℤ) * k) := by
    intro k _; set t : ℂ := (z : ℂ) * eZ N (k : ℤ)
    have htN : t ^ N = (z : ℂ) ^ N := by
      dsimp only [t]
      rw [mul_pow, show (eZ N (k : ℤ)) ^ N = eZ N ((N : ℤ) * k) by
        unfold eZ; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring,
        (eZ_eq_one_iff hN _).mpr (dvd_mul_right _ _), mul_one]
    have h1t := ne_one_sub_mul_unit hz0 hz1 (norm_eZ_one N k)
    have hgeom : (∑ j ∈ Finset.range N, t ^ (j + 1)) * (1 - t) = t * (1 - (z : ℂ) ^ N) := by
      rw [← htN, show ∑ j ∈ Finset.range N, t ^ (j + 1) = t * ∑ j ∈ Finset.range N, t ^ j by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, mul_assoc]
      congr 1; linear_combination -geom_sum_mul t N
    have hrw : ∑ j ∈ Finset.range N, (z : ℂ) ^ (j + 1) * eZ N ((j + 1 : ℤ) * k) =
        ∑ j ∈ Finset.range N, t ^ (j + 1) := Finset.sum_congr rfl fun j _ => by
      dsimp only [t]; rw [mul_pow]; congr 1
      unfold eZ; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hrw]
    have hge : (1 - t) * ∑ j ∈ Finset.range N, t ^ (j + 1) = t * (1 - (z : ℂ) ^ N) := by
      linear_combination hgeom
    calc t / (1 - t)
        = (t * (1 - (z : ℂ) ^ N)) / ((1 - (z : ℂ) ^ N) * (1 - t)) := by field_simp [hden, h1t]
      _ = ((1 - t) * ∑ j ∈ Finset.range N, t ^ (j + 1)) / ((1 - (z : ℂ) ^ N) * (1 - t)) := by
            rw [← hge]
      _ = (1 - (z : ℂ) ^ N)⁻¹ * ∑ j ∈ Finset.range N, t ^ (j + 1) := by
            have : (1 - t) ≠ 0 := h1t; field_simp [hden, this]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range N,
      ∑ k ∈ Finset.range N, (z : ℂ) ^ (j + 1) * eZ N ((j + 1 : ℤ) * k) =
        if j = N - 1 then (N : ℂ) * (z : ℂ) ^ N else 0 := fun j hj => by
    have := Finset.mem_range.mp hj
    rw [← Finset.mul_sum, eZ_geom_sum hN (j + 1)]
    by_cases hlast : j = N - 1
    · rw [ite_eq_left (by rw [hlast, show ((N - 1 : ℕ) : ℤ) + 1 = N by omega]), ite_eq_left hlast,
        show j + 1 = N by omega]; ring
    · have hnd : ¬ ((N : ℤ) ∣ (j + 1 : ℤ)) := fun hd => by
        have hle := Int.le_of_dvd (by omega : (0 : ℤ) < j + 1) hd; omega
      rw [ite_eq_right hnd, ite_eq_right hlast, mul_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range N) (N - 1),
    ite_eq_left (Finset.mem_range.mpr (by omega))]; ring

private lemma poisson_full_sum {N : ℕ} (hN : 0 < N) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    ∑ k ∈ Finset.range N, (1 - z) ^ 2 / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2 =
      (N : ℝ) * ((1 - z) / (1 + z)) * ((1 + z ^ N) / (1 - z ^ N)) := by
  have hzN : z ^ N < 1 := pow_lt_one₀ hz0.le hz1 hN.ne'
  have hc : ∑ k ∈ Finset.range N, (((1 - z ^ 2) / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2 : ℝ) : ℂ) =
      (((N : ℝ) * ((1 + z ^ N) / (1 - z ^ N)) : ℝ) : ℂ) := by
    calc ∑ k ∈ Finset.range N, (((1 - z ^ 2) / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2 : ℝ) : ℂ)
        = ∑ k ∈ Finset.range N,
            (1 + (z : ℂ) * eZ N (k : ℤ) / (1 - (z : ℂ) * eZ N (k : ℤ)) +
              (z : ℂ) * starRingEnd ℂ (eZ N (k : ℤ)) / (1 - (z : ℂ) * starRingEnd ℂ (eZ N (k : ℤ)))) :=
          Finset.sum_congr rfl fun k _ => poisson_partial_frac hz0 hz1 (norm_eZ_one N (k : ℤ))
      _ = (N : ℂ) + (N : ℂ) * (z : ℂ) ^ N / (1 - (z : ℂ) ^ N) +
            (N : ℂ) * (z : ℂ) ^ N / (1 - (z : ℂ) ^ N) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, mul_one,
            show ∑ k ∈ Finset.range N,
              (z : ℂ) * starRingEnd ℂ (eZ N (k : ℤ)) / (1 - (z : ℂ) * starRingEnd ℂ (eZ N (k : ℤ))) =
              starRingEnd ℂ (∑ k ∈ Finset.range N,
                (z : ℂ) * eZ N (k : ℤ) / (1 - (z : ℂ) * eZ N (k : ℤ))) by
              rw [map_sum]
              exact Finset.sum_congr rfl fun k _ => by
                simp [map_div₀, map_sub, map_mul, Complex.conj_ofReal],
            finite_geom_frac_sum hN hz0 hz1,
            show starRingEnd ℂ ((N : ℂ) * (z : ℂ) ^ N / (1 - (z : ℂ) ^ N)) =
              (N : ℂ) * (z : ℂ) ^ N / (1 - (z : ℂ) ^ N) by
              simp [map_div₀, map_sub, map_mul, map_pow, Complex.conj_ofReal]]
      _ = (((N : ℝ) * ((1 + z ^ N) / (1 - z ^ N)) : ℝ) : ℂ) := by
          push_cast
          field_simp [show 1 - (z : ℂ) ^ N ≠ 0 by exact_mod_cast (by linarith : 1 - z ^ N ≠ 0)]
          ring
  have hr : ∑ k ∈ Finset.range N, (1 - z ^ 2) / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2 =
      (N : ℝ) * ((1 + z ^ N) / (1 - z ^ N)) := by exact_mod_cast hc
  calc ∑ k ∈ Finset.range N, (1 - z) ^ 2 / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2
      = ∑ k ∈ Finset.range N,
          ((1 - z) / (1 + z)) * ((1 - z ^ 2) / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2) :=
        Finset.sum_congr rfl fun k _ => by field_simp [(by linarith : 1 + z ≠ 0)]; ring
    _ = ((1 - z) / (1 + z)) * ∑ k ∈ Finset.range N, (1 - z ^ 2) / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2 := by
        rw [← Finset.mul_sum]
    _ = (N : ℝ) * ((1 - z) / (1 + z)) * ((1 + z ^ N) / (1 - z ^ N)) := by rw [hr]; ring

private lemma eZ_eq_diag_exp (M m' : ℕ) :
    eZ (2 * 3 ^ M) (m' : ℤ) = Complex.exp (Real.pi * Complex.I * (m' : ℂ) / ((3 ^ M : ℕ) : ℂ)) := by
  unfold eZ; congr 1
  have h3 : ((3 ^ M : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (by decide : 0 < 3) M).ne'
  push_cast; field_simp [h3]

/-- Primitive cube root of unity `ω = exp(2πi/3)`. -/
noncomputable def omega3 : ℂ := eZ 3 1
lemma omega3_cube : omega3 ^ 3 = 1 := by
  unfold omega3 eZ; rw [← Complex.exp_nat_mul]
  rw [show (3 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / ((3 : ℕ) : ℂ)) =
    2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I]
lemma omega3_sum_zero : 1 + omega3 + omega3 ^ 2 = 0 :=
  (mul_eq_zero.mp (show (omega3 - 1) * (1 + omega3 + omega3 ^ 2) = 0 by
    linear_combination omega3_cube)).resolve_left <|
    sub_ne_zero.mpr fun h => by have := (eZ_eq_one_iff (by decide : 0 < 3) 1).mp h; omega
lemma omega3_conj : starRingEnd ℂ omega3 = omega3 ^ 2 := by
  unfold omega3; rw [eZ_conj, eZ_modEq (by decide : 0 < 3) (show (-1 : ℤ) ≡ 2 [ZMOD 3] by decide)]
  unfold eZ; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma omega3_pow_norm (k : ℕ) : ‖omega3 ^ k‖ = 1 := by
  rw [norm_pow]; unfold omega3; exact (norm_eZ_one 3 1).symm ▸ one_pow k
lemma omega3_pow_mod (k : ℕ) : omega3 ^ k = omega3 ^ (k % 3) := by
  conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, omega3_cube, one_pow, one_mul]
lemma omega3_sq_conj : starRingEnd ℂ (omega3 ^ 2) = omega3 := by
  rw [map_pow, omega3_conj]; linear_combination omega3 * omega3_cube

/-! ## Section 3: Theorem A2 (Transfer Factorisation & Primitive Parseval Aliasing) -/

/-- Exact primitive Parseval aliasing identity for all `M ≥ 1` and `α > 0`. -/
theorem syracuse_primitive_parseval_aliasing_exact (M : ℕ) (hM : 1 ≤ M) {α : ℝ} (hα : 0 < α) :
    3 * ((4 * (3 : ℝ) ^ (M - 1))⁻¹ *
      ∑ m' ∈ primModes3Pow (M + 1), ‖syracuseDiagLambda M m' α‖ ^ 2) =
      cTwoP 3 α * ((1 - (qM M α) ^ 2) / (1 + qM M α + (qM M α) ^ 2)) := by
  set z : ℝ := (2 : ℝ) ^ (-α)
  have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα
  set N1 := 2 * 3 ^ M; set N2 := 2 * 3 ^ (M - 1)
  have hN1_eq : N1 = 3 * N2 := by
    have hp : 3 ^ M = 3 * 3 ^ (M - 1) := by
      conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
    omega
  have hprim : primModes3Pow (M + 1) = (Finset.range N1) \ ((Finset.range N2).image (3 * ·)) := by
    ext m'
    simp only [mem_primModes3Pow_iff, Nat.add_sub_cancel, Finset.mem_sdiff, Finset.mem_range,
      Finset.mem_image]
    exact ⟨fun ⟨hlt, hnd⟩ => ⟨hlt, fun ⟨k, _, hk⟩ => hnd ⟨k, hk.symm⟩⟩,
      fun ⟨hlt, hno⟩ => ⟨hlt, fun ⟨k, hk⟩ => hno ⟨k, by omega, hk.symm⟩⟩⟩
  have hsub : (Finset.range N2).image (3 * ·) ⊆ Finset.range N1 := fun m' hm' => by
    rcases Finset.mem_image.mp hm' with ⟨k, hk, rfl⟩
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
  let F : ℕ → ℝ := fun m' => (1 - z) ^ 2 / ‖1 - (z : ℂ) * eZ N1 (m' : ℤ)‖ ^ 2
  have hlam : ∀ m', ‖syracuseDiagLambda M m' α‖ ^ 2 = F m' := fun m' => by
    rw [syracuseDiagLambda_norm_sq M m' hα]; dsimp only [F]; rw [eZ_eq_diag_exp]
  have hF3 : ∀ k, F (3 * k) = (1 - z) ^ 2 / ‖1 - (z : ℂ) * eZ N2 (k : ℤ)‖ ^ 2 := fun k => by
    dsimp only [F]
    have he : eZ N1 ((3 * k : ℕ) : ℤ) = eZ N2 (k : ℤ) := by
      have := eZ_div_mul N2 3 (by decide) (k : ℤ)
      rw [show N2 * 3 = N1 by omega] at this
      simpa [Nat.cast_mul] using this
    rw [he]
  have hq : qM M α = z ^ N2 := qM_eq_z_pow M α
  have hq3 : z ^ N1 = (qM M α) ^ 3 := by rw [hq, hN1_eq, mul_comm, pow_mul]
  have hq_pos : 0 < qM M α := by rw [hq]; exact pow_pos hz0 _
  have hq_lt1 : qM M α < 1 := by rw [hq]; exact pow_lt_one₀ hz0.le hz1 (by positivity)
  simp_rw [hlam]
  rw [hprim, Finset.sum_sdiff_eq_sub hsub, Finset.sum_image (fun a _ b _ hab => by omega),
    Finset.sum_congr rfl fun k _ => hF3 k,
    poisson_full_sum (N := N1) (by positivity) hz0 hz1,
    poisson_full_sum (N := N2) (by positivity) hz0 hz1, hq3, ← hq]
  unfold cTwoP
  rw [show (N1 : ℝ) = 3 * (2 * (3 : ℝ) ^ (M - 1)) by push_cast [hN1_eq, N2]; ring,
    show (N2 : ℝ) = 2 * (3 : ℝ) ^ (M - 1) by push_cast [N2]; ring]
  field_simp [(by positivity : (3 : ℝ) ^ (M - 1) ≠ 0), (by linarith : 1 + z ≠ 0),
    (by linarith : 1 - qM M α ≠ 0), (by nlinarith [pow_pos hq_pos 2] : 1 - (qM M α) ^ 3 ≠ 0),
    (by positivity : 1 + qM M α + (qM M α) ^ 2 ≠ 0)]; ring

/-- Exact negative primitive aliasing deficit for all `M ≥ 1` and `α > 0`. -/
theorem syracuse_primitive_aliasing_negative_bias (M : ℕ) (hM : 1 ≤ M) {α : ℝ} (hα : 0 < α) :
    3 * ((4 * (3 : ℝ) ^ (M - 1))⁻¹ *
      ∑ m' ∈ primModes3Pow (M + 1), ‖syracuseDiagLambda M m' α‖ ^ 2) - cTwoP 3 α =
      -cTwoP 3 α * (qM M α * (1 + 2 * qM M α) / (1 + qM M α + (qM M α) ^ 2)) ∧
    3 * ((4 * (3 : ℝ) ^ (M - 1))⁻¹ *
      ∑ m' ∈ primModes3Pow (M + 1), ‖syracuseDiagLambda M m' α‖ ^ 2) - cTwoP 3 α < 0 := by
  have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα
  have hc2 : 0 < cTwoP 3 α := div_pos (by linarith) (by linarith)
  have hq : 0 < qM M α := by rw [qM_eq_z_pow]; exact pow_pos hz0 _
  have hd : 0 < 1 + qM M α + (qM M α) ^ 2 := by positivity
  have heq : 3 * ((4 * (3 : ℝ) ^ (M - 1))⁻¹ *
      ∑ m' ∈ primModes3Pow (M + 1), ‖syracuseDiagLambda M m' α‖ ^ 2) - cTwoP 3 α =
      -cTwoP 3 α * (qM M α * (1 + 2 * qM M α) / (1 + qM M α + (qM M α) ^ 2)) := by
    rw [syracuse_primitive_parseval_aliasing_exact M hM hα]; field_simp [hd.ne']; ring
  exact ⟨heq, heq ▸ mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc2) (div_pos (by positivity) hd)⟩

/-- Asymptotic convergence of the primitive Parseval mean to `C_2(3, α)`. -/
theorem syracuse_primitive_aliasing_tendsto {α : ℝ} (hα : 0 < α) :
    Tendsto (fun M : ℕ => 3 * ((4 * (3 : ℝ) ^ (M - 1))⁻¹ *
      ∑ m' ∈ primModes3Pow (M + 1), ‖syracuseDiagLambda M m' α‖ ^ 2)) atTop (nhds (cTwoP 3 α)) := by
  have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα
  have hq_t : Tendsto (fun M : ℕ => qM M α) atTop (nhds 0) := by
    refine squeeze_zero'
      (Eventually.of_forall fun M => by unfold qM; exact (Real.rpow_pos_of_pos (by norm_num) _).le)
      ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one hz0.le hz1)
    filter_upwards [eventually_ge_atTop 1] with M hM
    rw [qM_eq_z_pow]; refine pow_le_pow_of_le_one hz0.le hz1.le ?_
    induction M with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; norm_num
      · have := ih (by omega)
        have hp : 3 ^ k = 3 * 3 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        simp only [Nat.add_sub_cancel]; omega
  have hrhs : Tendsto (fun M : ℕ =>
      cTwoP 3 α * ((1 - (qM M α) ^ 2) / (1 + qM M α + (qM M α) ^ 2)))
      atTop (nhds (cTwoP 3 α)) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub (hq_t.pow 2)).div
      (((tendsto_const_nhds (x := (1 : ℝ))).add hq_t).add (hq_t.pow 2)) (by norm_num)).const_mul
      (cTwoP 3 α)
  exact hrhs.congr' (by filter_upwards [eventually_ge_atTop 1] with M hM
                        exact (syracuse_primitive_parseval_aliasing_exact M hM hα).symm)

/-- Exact diagonal-times-Hadamard factorisation and flat single-character output norm. -/
theorem syracuse_transfer_factorisation_and_flat_output
    (M : ℕ) (hM : 2 ≤ M) (c : ℤ) (hc : ¬ ((3 : ℤ) ∣ c)) {α : ℝ} (hα : 0 < α)
    (m : ℕ) (hm : m ∈ primModes3Pow M) :
    (∀ m' ∈ primModes3Pow (M + 1),
      syracuseStepOperatorMatrix M c α m' m =
        syracuseDiagLambda M m' α * syracuseCouplingG M c m' m) ∧
    (∑ m' ∈ primModes3Pow (M + 1), ‖syracuseStepOperatorMatrix M c α m' m‖ ^ 2 =
      3 * ((4 * (3 : ℝ) ^ (M - 1))⁻¹ *
        ∑ m' ∈ primModes3Pow (M + 1), ‖syracuseDiagLambda M m' α‖ ^ 2)) ∧
    (∑ m' ∈ primModes3Pow (M + 1), ‖syracuseStepOperatorMatrix M c α m' m‖ ^ 2 < cTwoP 3 α) := by
  have heq : ∑ m' ∈ primModes3Pow (M + 1), ‖syracuseStepOperatorMatrix M c α m' m‖ ^ 2 =
      3 * ((4 * (3 : ℝ) ^ (M - 1))⁻¹ *
        ∑ m' ∈ primModes3Pow (M + 1), ‖syracuseDiagLambda M m' α‖ ^ 2) := by
    rw [Finset.sum_congr rfl (fun m' hm' => by
      unfold syracuseStepOperatorMatrix
      rw [norm_mul, mul_pow,
        (syracuseCouplingG_complex_hadamard_flatness M hM c hc m hm m' hm').2, mul_comm]),
      ← Finset.mul_sum]
    have hpow : (3 : ℝ) ^ (M - 1) = 3 * (3 : ℝ) ^ (M - 2) := by
      conv_lhs => rw [show M - 1 = (M - 2) + 1 by omega, pow_succ']
    field_simp [hpow, (by positivity : (3 : ℝ) ^ (M - 2) ≠ 0)]; rw [hpow]; ring
  exact ⟨fun _ _ => rfl, heq,
    heq ▸ by linarith [(syracuse_primitive_aliasing_negative_bias M (by omega) hα).2]⟩

/-! ## Section 4: `σ_+` Bounds, Coset Ceiling, and 3-Point Closed Form -/

/-- Strict universal bounds `1 < σ_+(α) < √3` for all `α > 0`. -/
theorem syracuse_sigma_plus_strict_bounds {α : ℝ} (hα : 0 < α) :
    1 < sigmaPlus α ∧ sigmaPlus α < Real.sqrt 3 := by
  set z : ℝ := (2 : ℝ) ^ (-α)
  have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα
  have hgt1 : 1 < sigmaPlusSq α := by
    unfold sigmaPlusSq; dsimp only
    linarith [mul_pos (by positivity : 0 < (1 - z) ^ 2)
      (by positivity : 0 < 1 / (1 + z) ^ 2 + (1 + z ^ 2) / (1 + z ^ 2 + z ^ 4))]
  have hlt3 : sigmaPlusSq α < 3 := by
    unfold sigmaPlusSq; dsimp only
    have h1 : (1 - z) ^ 2 / (1 + z) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
    have h2 : (1 - z) ^ 2 * (1 + z ^ 2) / (1 + z ^ 2 + z ^ 4) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith [show (1 - z) ^ 2 < 1 by nlinarith, sq_nonneg z, pow_pos hz0 4]
    linarith [show (1 - z) ^ 2 * (1 / (1 + z) ^ 2 + (1 + z ^ 2) / (1 + z ^ 2 + z ^ 4)) =
      (1 - z) ^ 2 / (1 + z) ^ 2 + (1 - z) ^ 2 * (1 + z ^ 2) / (1 + z ^ 2 + z ^ 4) by ring]
  exact ⟨by unfold sigmaPlus; rw [show (1 : ℝ) = Real.sqrt 1 by simp]
            exact Real.sqrt_lt_sqrt (by norm_num) hgt1,
    by unfold sigmaPlus; exact Real.sqrt_lt_sqrt (by linarith) hlt3⟩
/-- Exact 6-mode coset eigenvalue ceiling: `cosetMaxEig θ₀ z ≤ σ_+(α)^2` with equality at `θ₀ = 0`. -/
theorem syracuse_coset_max_eig_le_sigma_plus_sq (θ₀ : ℝ) {α : ℝ} (hα : 0 < α) :
    cosetMaxEig θ₀ ((2 : ℝ) ^ (-α)) ≤ sigmaPlusSq α ∧
      cosetMaxEig 0 ((2 : ℝ) ^ (-α)) = sigmaPlusSq α := by
  set z : ℝ := (2 : ℝ) ^ (-α); have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα
  set u : ℂ := (z ^ 2 : ℂ) * Complex.exp (2 * Complex.I * θ₀)
  set ub : ℂ := (z ^ 2 : ℂ) * Complex.exp (-2 * Complex.I * θ₀)
  have hu_n : ‖u‖ = z ^ 2 := by
    dsimp only [u]
    rw [norm_mul, show (2 : ℂ) * Complex.I * θ₀ = ((2 * θ₀ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one,
      show (z : ℂ) ^ 2 = ((z ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hub_n : ‖ub‖ = z ^ 2 := by
    dsimp only [ub]
    rw [norm_mul, show (-2 : ℂ) * Complex.I * θ₀ = ((-2 * θ₀ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one,
      show (z : ℂ) ^ 2 = ((z ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have huub : u * ub = (z : ℂ) ^ 4 := by
    dsimp only [u, ub]
    calc (z : ℂ) ^ 2 * Complex.exp (2 * Complex.I * θ₀) *
            ((z : ℂ) ^ 2 * Complex.exp (-2 * Complex.I * θ₀))
        = (z : ℂ) ^ 4 * (Complex.exp (2 * Complex.I * θ₀) *
            Complex.exp (-2 * Complex.I * θ₀)) := by ring
      _ = (z : ℂ) ^ 4 := by rw [← Complex.exp_add]; simp
  have h1z6 : 0 < 1 - z ^ 6 := sub_pos.mpr (pow_lt_one₀ hz0.le hz1 (by decide))
  have hden_ge : 1 - z ^ 6 ≤ ‖1 - u ^ 3‖ := by
    have := norm_sub_norm_le (1 : ℂ) (u ^ 3); rw [norm_one, norm_pow, hu_n] at this
    linarith [show (z ^ 2) ^ 3 = z ^ 6 by ring]
  have hden_pos : 0 < ‖1 - u ^ 3‖ := lt_of_lt_of_le h1z6 hden_ge
  have hden_ub : ‖1 - ub ^ 3‖ = ‖1 - u ^ 3‖ := by
    have hcu : starRingEnd ℂ u = ub := by
      dsimp only [u, ub]
      rw [map_mul, map_pow, Complex.conj_ofReal, ← Complex.exp_conj,
        map_mul, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
      congr 2; ring
    rw [show 1 - ub ^ 3 = starRingEnd ℂ (1 - u ^ 3) by rw [map_sub, map_one, map_pow, hcu],
      Complex.norm_conj]
  have hmid_le : ‖u * (1 - (z : ℂ) ^ 8) + ub ^ 2 * (1 - (z : ℂ) ^ 4)‖ ≤
      (z ^ 2 + z ^ 4) * ‖1 - u ^ 3‖ := by
    have h1 : u * ub ^ 3 = (z : ℂ) ^ 4 * ub ^ 2 := by
      rw [show u * ub ^ 3 = (u * ub) * ub ^ 2 by ring, huub]
    have h2 : ub ^ 2 * u ^ 3 = (z : ℂ) ^ 8 * u := by
      rw [show ub ^ 2 * u ^ 3 = (u * ub) ^ 2 * u by ring, huub]; ring
    have heq_m : u * (1 - (z : ℂ) ^ 8) + ub ^ 2 * (1 - (z : ℂ) ^ 4) =
        u * (1 - ub ^ 3) + ub ^ 2 * (1 - u ^ 3) := by
      linear_combination h1 + h2
    rw [heq_m]
    calc ‖u * (1 - ub ^ 3) + ub ^ 2 * (1 - u ^ 3)‖
        ≤ ‖u * (1 - ub ^ 3)‖ + ‖ub ^ 2 * (1 - u ^ 3)‖ := norm_add_le _ _
      _ = ‖u‖ * ‖1 - ub ^ 3‖ + ‖ub‖ ^ 2 * ‖1 - u ^ 3‖ := by rw [norm_mul u, norm_mul (ub ^ 2), norm_pow]
      _ = (z ^ 2 + z ^ 4) * ‖1 - u ^ 3‖ := by rw [hu_n, hub_n, hden_ub]; ring
  have hsp : sigmaPlusSq α =
      3 * ((1 - z) / (1 + z)) * ((1 + z ^ 2 + z ^ 4 + z ^ 6) / (1 - z ^ 6)) := by
    unfold sigmaPlusSq; dsimp only
    have h1z : 1 + z ≠ 0 := by linarith
    have h1z2 : 1 + z ^ 2 + z ^ 4 ≠ 0 := by positivity
    have h1z6ne : 1 - z ^ 6 ≠ 0 := h1z6.ne'
    field_simp [h1z, h1z2, h1z6ne]; ring
  refine ⟨?_, ?_⟩
  · unfold cosetMaxEig; dsimp only; rw [hsp]
    have hp1 : (1 - z ^ 12) / ‖1 - u ^ 3‖ ^ 2 ≤ (1 + z ^ 6) / (1 - z ^ 6) := by
      rw [show 1 - z ^ 12 = (1 - z ^ 6) * (1 + z ^ 6) by ring,
        div_le_div_iff₀ (by positivity) h1z6]
      have hsq : (1 - z ^ 6) ^ 2 ≤ ‖1 - u ^ 3‖ ^ 2 :=
        sq_le_sq' (by linarith : -‖1 - u ^ 3‖ ≤ 1 - z ^ 6) hden_ge
      nlinarith [pow_nonneg hz0.le 6]
    have hp2 : ‖u * (1 - (z : ℂ) ^ 8) + ub ^ 2 * (1 - (z : ℂ) ^ 4)‖ / ‖1 - u ^ 3‖ ^ 2 ≤
        (z ^ 2 + z ^ 4) / (1 - z ^ 6) :=
      (div_le_div_of_nonneg_right hmid_le (by positivity)).trans <| by
        rw [show ((z ^ 2 + z ^ 4) * ‖1 - u ^ 3‖) / ‖1 - u ^ 3‖ ^ 2 =
          (z ^ 2 + z ^ 4) / ‖1 - u ^ 3‖ by field_simp [hden_pos.ne']]
        exact div_le_div_of_nonneg_left (by positivity) h1z6 hden_ge
    calc 3 * ((1 - z) / (1 + z)) *
            ((1 - z ^ 12) + ‖u * (1 - (z : ℂ) ^ 8) + ub ^ 2 * (1 - (z : ℂ) ^ 4)‖) /
            ‖1 - u ^ 3‖ ^ 2
        = 3 * ((1 - z) / (1 + z)) * ((1 - z ^ 12) / ‖1 - u ^ 3‖ ^ 2 +
            ‖u * (1 - (z : ℂ) ^ 8) + ub ^ 2 * (1 - (z : ℂ) ^ 4)‖ / ‖1 - u ^ 3‖ ^ 2) := by ring
      _ ≤ 3 * ((1 - z) / (1 + z)) * ((1 + z ^ 6) / (1 - z ^ 6) + (z ^ 2 + z ^ 4) / (1 - z ^ 6)) :=
            mul_le_mul_of_nonneg_left (add_le_add hp1 hp2)
              (by linarith [div_pos (sub_pos.mpr hz1) (by linarith : 0 < 1 + z)])
      _ = 3 * ((1 - z) / (1 + z)) * ((1 + z ^ 2 + z ^ 4 + z ^ 6) / (1 - z ^ 6)) := by ring
  · unfold cosetMaxEig; dsimp only; rw [hsp]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hnn : 0 ≤ z ^ 2 * (1 - z ^ 8) + z ^ 4 * (1 - z ^ 4) := by
      have := pow_lt_one₀ hz0.le hz1 (show 8 ≠ 0 by decide)
      have := pow_lt_one₀ hz0.le hz1 (show 4 ≠ 0 by decide)
      nlinarith [pow_pos hz0 2, pow_pos hz0 4]
    rw [show (z : ℂ) ^ 2 * (1 - (z : ℂ) ^ 8) + ((z : ℂ) ^ 2) ^ 2 * (1 - (z : ℂ) ^ 4) =
        ((z ^ 2 * (1 - z ^ 8) + z ^ 4 * (1 - z ^ 4) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn,
      show (1 : ℂ) - ((z : ℂ) ^ 2) ^ 3 = ((1 - z ^ 6 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1z6]; field_simp [h1z6.ne']; ring

lemma three_point_fourier_eq (a₀ a₁ a₂ : ℝ) (z₀ z₁ z₂ : ℂ) (hz : z₀ + z₁ + z₂ = 0) :
    let p1 : ℂ := (z₀ + omega3 ^ 2 * z₁ + omega3 * z₂) / (Real.sqrt 3 : ℂ)
    let p2 : ℂ := (z₀ + omega3 * z₁ + omega3 ^ 2 * z₂) / (Real.sqrt 3 : ℂ)
    ‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 = ‖p1‖ ^ 2 + ‖p2‖ ^ 2 ∧
    a₀ * ‖z₀‖ ^ 2 + a₁ * ‖z₁‖ ^ 2 + a₂ * ‖z₂‖ ^ 2 =
      ((a₀ + a₁ + a₂) / 3) * (‖p1‖ ^ 2 + ‖p2‖ ^ 2) +
      2 * (starRingEnd ℂ p1 * p2 *
        (((a₀ : ℂ) + (a₁ : ℂ) * omega3 + (a₂ : ℂ) * omega3 ^ 2) / 3)).re := by
  dsimp only
  set p1 : ℂ := (z₀ + omega3 ^ 2 * z₁ + omega3 * z₂) / (Real.sqrt 3 : ℂ)
  set p2 : ℂ := (z₀ + omega3 * z₁ + omega3 ^ 2 * z₂) / (Real.sqrt 3 : ℂ)
  have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hω2 : omega3 ^ 2 = -1 - omega3 := by linear_combination omega3_sum_zero
  have hω3 : omega3 ^ 3 = 1 := omega3_cube
  have hω4 : omega3 ^ 4 = omega3 := by rw [show 4 = 3 + 1 by decide, pow_add, hω3, one_mul, pow_one]
  have hz0 : z₀ = (p1 + p2) / (Real.sqrt 3 : ℂ) := by
    dsimp only [p1, p2]; field_simp [hs3]; rw [hs3_sq]
    linear_combination -(z₁ + z₂) * omega3_sum_zero + hz
  have hz1 : z₁ = (p1 * omega3 + p2 * omega3 ^ 2) / (Real.sqrt 3 : ℂ) := by
    dsimp only [p1, p2]; field_simp [hs3]; rw [hs3_sq]; ring_nf
    simp only [hω4, hω3, hω2]; linear_combination hz
  have hz2 : z₂ = (p1 * omega3 ^ 2 + p2 * omega3) / (Real.sqrt 3 : ℂ) := by
    dsimp only [p1, p2]; field_simp [hs3]; rw [hs3_sq]; ring_nf
    simp only [hω4, hω3, hω2]; linear_combination hz
  refine ⟨by exact_mod_cast (show ((‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 : ℝ) : ℂ) =
      ((‖p1‖ ^ 2 + ‖p2‖ ^ 2 : ℝ) : ℂ) by
    rw [Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_add,
      c_norm_sq_eq, c_norm_sq_eq, c_norm_sq_eq, c_norm_sq_eq, c_norm_sq_eq, hz0, hz1, hz2]
    simp only [map_div₀, map_add, map_mul, Complex.conj_ofReal, omega3_conj, omega3_sq_conj]
    field_simp [hs3]; rw [hs3_sq]; ring_nf; simp only [hω4, hω3, hω2]; ring), ?_⟩
  have hre := congrArg Complex.re
    (show ((a₀ * ‖z₀‖ ^ 2 + a₁ * ‖z₁‖ ^ 2 + a₂ * ‖z₂‖ ^ 2 : ℝ) : ℂ) =
      (((a₀ + a₁ + a₂) / 3 : ℝ) : ℂ) * ((‖p1‖ ^ 2 + ‖p2‖ ^ 2 : ℝ) : ℂ) +
      starRingEnd ℂ p1 * p2 * (((a₀ : ℂ) + (a₁ : ℂ) * omega3 + (a₂ : ℂ) * omega3 ^ 2) / 3) +
      starRingEnd ℂ (starRingEnd ℂ p1 * p2 *
        (((a₀ : ℂ) + (a₁ : ℂ) * omega3 + (a₂ : ℂ) * omega3 ^ 2) / 3)) by
    have hω5 : omega3 ^ 5 = omega3 ^ 2 := by rw [show 5 = 3 + 2 by decide, pow_add, hω3, one_mul]
    have hω6 : omega3 ^ 6 = 1 := by rw [show 6 = 3 * 2 by decide, pow_mul, hω3, one_pow]
    have hcj3 : starRingEnd ℂ (3 : ℂ) = 3 := map_ofNat (starRingEnd ℂ) 3
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
      c_norm_sq_eq, hz0, hz1, hz2, map_div₀, map_add, map_mul, map_pow, hcj3,
      Complex.conj_ofReal, omega3_conj,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    field_simp [hs3]; rw [hs3_sq]; ring_nf; simp only [hω6, hω5, hω4, hω3, hω2]; ring)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.conj_re] at hre
  have hmid : (((a₀ + a₁ + a₂) / 3 : ℝ) : ℂ) * ((‖p1‖ ^ 2 + ‖p2‖ ^ 2 : ℝ) : ℂ) =
      (((a₀ + a₁ + a₂) / 3 * (‖p1‖ ^ 2 + ‖p2‖ ^ 2) : ℝ) : ℂ) := by push_cast; rfl
  rw [hmid] at hre; simp only [Complex.ofReal_re] at hre; linarith

private lemma avg_lam_sq_eq (θ₀ : ℝ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (r : ℕ) :
    let u : ℂ := Complex.exp (Complex.I * ((θ₀ + Real.pi * (r : ℝ) / 3 : ℝ) : ℂ))
    let v : ℂ := (z ^ 2 : ℂ) * Complex.exp (2 * Complex.I * θ₀)
    ((1 - z) ^ 2 / ‖1 - (z : ℂ) * u‖ ^ 2 + (1 - z) ^ 2 / ‖1 + (z : ℂ) * u‖ ^ 2) / 2 =
      ((1 - z) / (1 + z)) * ((1 - z ^ 4) / ‖1 - v * omega3 ^ r‖ ^ 2) := by
  dsimp only
  set u : ℂ := Complex.exp (Complex.I * ((θ₀ + Real.pi * (r : ℝ) / 3 : ℝ) : ℂ))
  set v : ℂ := (z ^ 2 : ℂ) * Complex.exp (2 * Complex.I * θ₀)
  have hu2 : u ^ 2 = Complex.exp (2 * Complex.I * θ₀) * omega3 ^ r := by
    dsimp only [u, omega3, eZ]; rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  have h1m := ne_one_sub_mul_unit hz0 hz1 (norm_exp_I_mul_real (θ₀ + Real.pi * (r : ℝ) / 3))
  have h1p : 1 + (z : ℂ) * u ≠ 0 := by
    have hnu : ‖-u‖ = 1 := by rw [norm_neg]; exact norm_exp_I_mul_real (θ₀ + Real.pi * (r : ℝ) / 3)
    have hne := ne_one_sub_mul_unit hz0 hz1 hnu
    simpa [mul_neg, sub_neg_eq_add] using hne
  have hprod : ‖1 - (z : ℂ) * u‖ ^ 2 * ‖1 + (z : ℂ) * u‖ ^ 2 = ‖1 - v * omega3 ^ r‖ ^ 2 := by
    rw [← mul_pow]; congr 1; rw [← norm_mul]; congr 1
    rw [show (1 - (z : ℂ) * u) * (1 + (z : ℂ) * u) = 1 - (z : ℂ) ^ 2 * u ^ 2 by ring, hu2]
    dsimp [v]; ring
  have hsum : ‖1 - (z : ℂ) * u‖ ^ 2 + ‖1 + (z : ℂ) * u‖ ^ 2 = 2 * (1 + z ^ 2) := by
    have huu : starRingEnd ℂ u * u = 1 := by
      rw [← c_norm_sq_eq, norm_exp_I_mul_real]; norm_num
    have hc : ((‖1 - (z : ℂ) * u‖ ^ 2 + ‖1 + (z : ℂ) * u‖ ^ 2 : ℝ) : ℂ) =
        ((2 * (1 + z ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_add, c_norm_sq_eq, c_norm_sq_eq]
      simp only [map_sub, map_add, map_one, map_mul, Complex.conj_ofReal, Complex.ofReal_mul,
        Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_ofNat]
      linear_combination 2 * (z : ℂ) ^ 2 * huu
    exact_mod_cast hc
  have h1m_p : 0 < ‖1 - (z : ℂ) * u‖ ^ 2 := pow_pos (norm_pos_iff.mpr h1m) 2
  have h1p_p : 0 < ‖1 + (z : ℂ) * u‖ ^ 2 := pow_pos (norm_pos_iff.mpr h1p) 2
  rw [← hprod, div_add_div _ _ h1m_p.ne' h1p_p.ne',
    show ((1 - z) ^ 2 * ‖1 + (z : ℂ) * u‖ ^ 2 + ‖1 - (z : ℂ) * u‖ ^ 2 * (1 - z) ^ 2) =
      (1 - z) ^ 2 * (‖1 - (z : ℂ) * u‖ ^ 2 + ‖1 + (z : ℂ) * u‖ ^ 2) by ring, hsum]
  field_simp [h1m_p.ne', h1p_p.ne', (by linarith : 1 + z ≠ 0)]; ring

private lemma omega3_rational_sums (x : ℂ)
    (h0 : 1 - x ≠ 0) (h1 : 1 - x * omega3 ≠ 0) (h2 : 1 - x * omega3 ^ 2 ≠ 0) :
    (1 - x) * (1 - x * omega3) * (1 - x * omega3 ^ 2) = 1 - x ^ 3 ∧
    x / (1 - x) + x * omega3 / (1 - x * omega3) + x * omega3 ^ 2 / (1 - x * omega3 ^ 2) =
      3 * x ^ 3 / (1 - x ^ 3) ∧
    x / (1 - x) + x * omega3 / (1 - x * omega3) * omega3 +
      x * omega3 ^ 2 / (1 - x * omega3 ^ 2) * omega3 ^ 2 = 3 * x ^ 2 / (1 - x ^ 3) ∧
    x / (1 - x) + x * omega3 ^ 2 / (1 - x * omega3 ^ 2) * omega3 +
      x * omega3 / (1 - x * omega3) * omega3 ^ 2 = 3 * x / (1 - x ^ 3) := by
  have hω2 : omega3 ^ 2 = -1 - omega3 := by linear_combination omega3_sum_zero
  have hω3 : omega3 ^ 3 = 1 := omega3_cube
  have hω4 : omega3 ^ 4 = omega3 := by rw [show 4 = 3 + 1 by decide, pow_add, hω3, one_mul, pow_one]
  have hω5 : omega3 ^ 5 = omega3 ^ 2 := by rw [show 5 = 3 + 2 by decide, pow_add, hω3, one_mul]
  have hdp : (1 - x) * (1 - x * omega3) * (1 - x * omega3 ^ 2) = 1 - x ^ 3 := by
    ring_nf; simp only [hω3, hω2]; ring
  refine ⟨hdp, ?_, ?_, ?_⟩
  · rw [← hdp]; field_simp [h0, h1, h2]; ring_nf; simp only [hω3, hω2]; ring
  · rw [← hdp]; field_simp [h0, h1, h2]; ring_nf; simp only [hω5, hω4, hω3, hω2]; ring
  · rw [← hdp]; field_simp [h0, h1, h2]; ring_nf; simp only [hω5, hω4, hω3, hω2]; ring

private lemma coset_d_b_closed_form (θ₀ : ℝ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    let v : ℂ := (z ^ 2 : ℂ) * Complex.exp (2 * Complex.I * θ₀)
    let a : ℕ → ℝ := fun r => ((1 - z) / (1 + z)) * ((1 - z ^ 4) / ‖1 - v * omega3 ^ r‖ ^ 2)
    (a 0 + a 1 + a 2) / 3 = ((1 - z) / (1 + z)) * ((1 - z ^ 12) / ‖1 - v ^ 3‖ ^ 2) ∧
    ‖((a 0 : ℂ) + (a 1 : ℂ) * omega3 + (a 2 : ℂ) * omega3 ^ 2) / 3‖ =
      ((1 - z) / (1 + z)) *
        (‖v * (1 - (z : ℂ) ^ 8) +
            ((z ^ 2 : ℂ) * Complex.exp (-2 * Complex.I * θ₀)) ^ 2 * (1 - (z : ℂ) ^ 4)‖ /
          ‖1 - v ^ 3‖ ^ 2) := by
  dsimp only
  generalize hv_def : (z ^ 2 : ℂ) * Complex.exp (2 * Complex.I * θ₀) = v
  generalize hvb_def : (z ^ 2 : ℂ) * Complex.exp (-2 * Complex.I * θ₀) = vb
  have hvb : starRingEnd ℂ v = vb := by
    rw [← hv_def, ← hvb_def, map_mul, map_pow, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2; rw [map_mul, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]; ring
  have hvvb : v * vb = (z : ℂ) ^ 4 := by
    rw [← hv_def, ← hvb_def]; calc (z : ℂ) ^ 2 * Complex.exp (2 * Complex.I * θ₀) *
      ((z : ℂ) ^ 2 * Complex.exp (-2 * Complex.I * θ₀)) =
      (z : ℂ) ^ 4 * (Complex.exp (2 * Complex.I * θ₀) * Complex.exp (-2 * Complex.I * θ₀)) := by ring
      _ = (z : ℂ) ^ 4 := by rw [← Complex.exp_add]; simp
  have hv_n : ‖v‖ = z ^ 2 := by
    rw [← hv_def, norm_mul, show (2 : ℂ) * Complex.I * θ₀ = ((2 * θ₀ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one,
      show (z : ℂ) ^ 2 = ((z ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hvr : ∀ r : ℕ, 1 - v * omega3 ^ r ≠ 0 := fun r h => by
    have : ‖v * omega3 ^ r‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    rw [norm_mul, hv_n, omega3_pow_norm, mul_one] at this; nlinarith
  have hvbr : ∀ r : ℕ, 1 - vb * omega3 ^ (2 * r) ≠ 0 := fun r h => hvr r <| by
    have hs : starRingEnd ℂ (1 - v * omega3 ^ r) = 0 := by
      rwa [map_sub, map_one, map_mul, hvb, map_pow, omega3_conj, ← pow_mul]
    simpa using congrArg (starRingEnd ℂ) hs
  have hinv : ∀ r : ℕ, (((1 - z ^ 4) / ‖1 - v * omega3 ^ r‖ ^ 2 : ℝ) : ℂ) =
      1 + v * omega3 ^ r / (1 - v * omega3 ^ r) +
        vb * omega3 ^ (2 * r) / (1 - vb * omega3 ^ (2 * r)) := fun r => by
    have hnsq : (‖1 - v * omega3 ^ r‖ : ℂ) ^ 2 =
        (1 - v * omega3 ^ r) * (1 - vb * omega3 ^ (2 * r)) := by
      have := c_norm_sq_eq (1 - v * omega3 ^ r)
      rw [map_sub, map_one, map_mul, hvb, map_pow, omega3_conj, ← pow_mul] at this
      rw [← Complex.ofReal_pow, this, mul_comm]
    have hpow : omega3 ^ r * omega3 ^ (2 * r) = 1 := by
      rw [← pow_add, show r + 2 * r = 3 * r by ring, pow_mul, omega3_cube, one_pow]
    push_cast; rw [hnsq]; field_simp [hvr r, hvbr r]
    have hprod_eq : v * omega3 ^ r * (vb * omega3 ^ (2 * r)) = (z : ℂ) ^ 4 := by
      rw [show v * omega3 ^ r * (vb * omega3 ^ (2 * r)) =
        (v * vb) * (omega3 ^ r * omega3 ^ (2 * r)) by ring, hvvb, hpow, mul_one]
    linear_combination hprod_eq
  have hω4 : omega3 ^ 4 = omega3 := by
    rw [show 4 = 3 + 1 by decide, pow_add, omega3_cube, one_mul, pow_one]
  have hne0 := hvr 0; have hne1 := hvr 1; have hne2 := hvr 2
  have hnb0 := hvbr 0; have hnb1 := hvbr 1; have hnb2 := hvbr 2
  simp only [pow_zero, mul_one, pow_one, mul_zero, show 2 * 1 = 2 by decide,
    show 2 * 2 = 4 by decide, hω4] at hne0 hne1 hne2 hnb0 hnb1 hnb2
  have ⟨hdpv, hv_s0, hv_b, _⟩ := omega3_rational_sums v hne0 hne1 hne2
  have ⟨hdpvb, hvb_s0, _, hvb_b⟩ := omega3_rational_sums vb hnb0 hnb2 hnb1
  have h1v3 : 1 - v ^ 3 ≠ 0 := by rw [← hdpv]; exact mul_ne_zero (mul_ne_zero hne0 hne1) hne2
  have h1vb3 : 1 - vb ^ 3 ≠ 0 := by rw [← hdpvb]; exact mul_ne_zero (mul_ne_zero hnb0 hnb2) hnb1
  have hden_eq : (‖1 - v ^ 3‖ : ℂ) ^ 2 = (1 - v ^ 3) * (1 - vb ^ 3) := by
    have := c_norm_sq_eq (1 - v ^ 3)
    rw [map_sub, map_one, map_pow, hvb, mul_comm] at this
    simpa [Complex.ofReal_pow] using this
  have hden_pos : 0 < ‖1 - v ^ 3‖ ^ 2 := by
    have : 0 < 1 - z ^ 6 := sub_pos.mpr (pow_lt_one₀ hz0.le hz1 (by decide))
    have := norm_sub_norm_le (1 : ℂ) (v ^ 3); rw [norm_one, norm_pow, hv_n] at this
    nlinarith [show (z ^ 2) ^ 3 = z ^ 6 by ring]
  have hsum_d : ((1 - z ^ 4) / ‖1 - v * omega3 ^ 0‖ ^ 2 + (1 - z ^ 4) / ‖1 - v * omega3 ^ 1‖ ^ 2 +
      (1 - z ^ 4) / ‖1 - v * omega3 ^ 2‖ ^ 2 : ℝ) = 3 * (1 - z ^ 12) / ‖1 - v ^ 3‖ ^ 2 := by
    exact_mod_cast (show (((1 - z ^ 4) / ‖1 - v * omega3 ^ 0‖ ^ 2 +
        (1 - z ^ 4) / ‖1 - v * omega3 ^ 1‖ ^ 2 +
        (1 - z ^ 4) / ‖1 - v * omega3 ^ 2‖ ^ 2 : ℝ) : ℂ) =
        ((3 * (1 - z ^ 12) / ‖1 - v ^ 3‖ ^ 2 : ℝ) : ℂ) by
      have h0 := hinv 0; have h1 := hinv 1; have h2 := hinv 2
      push_cast at h0 h1 h2 ⊢; rw [h0, h1, h2, hden_eq]
      simp only [pow_zero, mul_one, pow_one, hω4]
      rw [show (1 + v / (1 - v) + vb / (1 - vb)) +
          (1 + v * omega3 / (1 - v * omega3) + vb * omega3 ^ 2 / (1 - vb * omega3 ^ 2)) +
          (1 + v * omega3 ^ 2 / (1 - v * omega3 ^ 2) + vb * omega3 / (1 - vb * omega3)) =
          3 + (v / (1 - v) + v * omega3 / (1 - v * omega3) + v * omega3 ^ 2 / (1 - v * omega3 ^ 2)) +
          (vb / (1 - vb) + vb * omega3 / (1 - vb * omega3) + vb * omega3 ^ 2 / (1 - vb * omega3 ^ 2)) by ring,
        hv_s0, hvb_s0]
      field_simp [h1v3, h1vb3]
      have hvv3 : v ^ 3 * vb ^ 3 = (z : ℂ) ^ 12 := by
        rw [show v ^ 3 * vb ^ 3 = (v * vb) ^ 3 by ring, hvvb]; ring
      linear_combination -hvv3)
  have hsum_b : (((1 - z ^ 4) / ‖1 - v * omega3 ^ 0‖ ^ 2 : ℝ) : ℂ) +
      (((1 - z ^ 4) / ‖1 - v * omega3 ^ 1‖ ^ 2 : ℝ) : ℂ) * omega3 +
      (((1 - z ^ 4) / ‖1 - v * omega3 ^ 2‖ ^ 2 : ℝ) : ℂ) * omega3 ^ 2 =
      3 * (vb * (1 - (z : ℂ) ^ 8) + v ^ 2 * (1 - (z : ℂ) ^ 4)) / ((‖1 - v ^ 3‖ ^ 2 : ℝ) : ℂ) := by
    have h0 := hinv 0; have h1 := hinv 1; have h2 := hinv 2
    rw [h0, h1, h2, Complex.ofReal_pow, hden_eq]
    simp only [pow_zero, mul_one, pow_one, mul_zero, show 2 * 1 = 2 by decide,
      show 2 * 2 = 4 by decide, hω4]
    rw [show (1 + v / (1 - v) + vb / (1 - vb)) +
        (1 + v * omega3 / (1 - v * omega3) + vb * omega3 ^ 2 / (1 - vb * omega3 ^ 2)) * omega3 +
        (1 + v * omega3 ^ 2 / (1 - v * omega3 ^ 2) + vb * omega3 / (1 - vb * omega3)) * omega3 ^ 2 =
        (1 + omega3 + omega3 ^ 2) +
        (v / (1 - v) + v * omega3 / (1 - v * omega3) * omega3 +
          v * omega3 ^ 2 / (1 - v * omega3 ^ 2) * omega3 ^ 2) +
        (vb / (1 - vb) + vb * omega3 ^ 2 / (1 - vb * omega3 ^ 2) * omega3 +
          vb * omega3 / (1 - vb * omega3) * omega3 ^ 2) by ring,
      omega3_sum_zero, zero_add, hv_b, hvb_b]
    field_simp [h1v3, h1vb3]
    have h1eq : v ^ 2 * vb ^ 3 = (z : ℂ) ^ 8 * vb := by
      rw [show v ^ 2 * vb ^ 3 = (v * vb) ^ 2 * vb by ring, hvvb]; ring
    have h2eq : vb * v ^ 3 = (z : ℂ) ^ 4 * v ^ 2 := by
      rw [show vb * v ^ 3 = (v * vb) * v ^ 2 by ring, hvvb]
    linear_combination -h1eq - h2eq
  refine ⟨by rw [show _ + _ + _ = ((1 - z) / (1 + z)) * ((1 - z ^ 4) / ‖1 - v * omega3 ^ 0‖ ^ 2 +
      (1 - z ^ 4) / ‖1 - v * omega3 ^ 1‖ ^ 2 + (1 - z ^ 4) / ‖1 - v * omega3 ^ 2‖ ^ 2) by ring,
      hsum_d]; ring, ?_⟩
  rw [show ((((1 - z) / (1 + z)) * ((1 - z ^ 4) / ‖1 - v * omega3 ^ 0‖ ^ 2) : ℝ) : ℂ) +
      ((((1 - z) / (1 + z)) * ((1 - z ^ 4) / ‖1 - v * omega3 ^ 1‖ ^ 2) : ℝ) : ℂ) * omega3 +
      ((((1 - z) / (1 + z)) * ((1 - z ^ 4) / ‖1 - v * omega3 ^ 2‖ ^ 2) : ℝ) : ℂ) * omega3 ^ 2 =
      (((1 - z) / (1 + z) : ℝ) : ℂ) *
        ((((1 - z ^ 4) / ‖1 - v * omega3 ^ 0‖ ^ 2 : ℝ) : ℂ) +
         (((1 - z ^ 4) / ‖1 - v * omega3 ^ 1‖ ^ 2 : ℝ) : ℂ) * omega3 +
         (((1 - z ^ 4) / ‖1 - v * omega3 ^ 2‖ ^ 2 : ℝ) : ℂ) * omega3 ^ 2) by push_cast; ring,
    hsum_b]
  simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hden_pos, show ‖(3 : ℂ)‖ = 3 by norm_num]
  rw [show ‖vb * (1 - (z : ℂ) ^ 8) + v ^ 2 * (1 - (z : ℂ) ^ 4)‖ =
      ‖v * (1 - (z : ℂ) ^ 8) + vb ^ 2 * (1 - (z : ℂ) ^ 4)‖ by
    rw [← Complex.norm_conj]; congr 1
    rw [map_add, map_mul, map_mul, map_pow, hvb, show starRingEnd ℂ vb = v by
      rw [← hvb, RingHomCompTriple.comp_apply, RingHom.id_apply]]
    simp [map_sub, map_one, map_pow, Complex.conj_ofReal]]
  rw [abs_of_pos (sub_pos.mpr hz1), abs_of_pos (by linarith : 0 < 1 + z)]
  ring

/-- Closed-form sum `d(θ₀) + |b(θ₀)| = cosetMaxEig θ₀ z / 3` on any 6-mode coset block. -/
lemma coset_a_eq_and_bound (M m0 : ℕ) (hM : 2 ≤ M) {α : ℝ} (hα : 0 < α) :
    let z : ℝ := (2 : ℝ) ^ (-α)
    let θ₀ : ℝ := Real.pi * (m0 : ℝ) / ((3 ^ M : ℕ) : ℝ)
    let a : ℕ → ℝ := fun r =>
      (‖syracuseDiagLambda M (m0 + r * 3 ^ (M - 1)) α‖ ^ 2 +
       ‖syracuseDiagLambda M (m0 + (r + 3) * 3 ^ (M - 1)) α‖ ^ 2) / 2
    (a 0 + a 1 + a 2) / 3 + ‖((a 0 : ℂ) + (a 1 : ℂ) * omega3 + (a 2 : ℂ) * omega3 ^ 2) / 3‖ =
      cosetMaxEig θ₀ z / 3 := by
  dsimp only; set z : ℝ := (2 : ℝ) ^ (-α); have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα
  set θ₀ : ℝ := Real.pi * (m0 : ℝ) / ((3 ^ M : ℕ) : ℝ)
  have h3p : (3 : ℂ) ^ M = 3 * (3 : ℂ) ^ (M - 1) := by
    exact_mod_cast (show 3 ^ M = 3 * 3 ^ (M - 1) by
      conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ'])
  have hnec : (3 : ℂ) ^ (M - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have ha : ∀ r : ℕ, (‖syracuseDiagLambda M (m0 + r * 3 ^ (M - 1)) α‖ ^ 2 +
      ‖syracuseDiagLambda M (m0 + (r + 3) * 3 ^ (M - 1)) α‖ ^ 2) / 2 =
      ((1 - z) / (1 + z)) *
        ((1 - z ^ 4) / ‖1 - ((z ^ 2 : ℂ) * Complex.exp (2 * Complex.I * θ₀)) * omega3 ^ r‖ ^ 2) := by
    intro r; rw [syracuseDiagLambda_norm_sq _ _ hα, syracuseDiagLambda_norm_sq _ _ hα]
    have hu1 : Complex.exp (Real.pi * Complex.I * ((m0 + r * 3 ^ (M - 1) : ℕ) : ℂ) /
        ((3 ^ M : ℕ) : ℂ)) = Complex.exp (Complex.I * ((θ₀ + Real.pi * (r : ℝ) / 3 : ℝ) : ℂ)) := by
      congr 1; dsimp [θ₀]; push_cast; rw [h3p]; field_simp [hnec]
    have hu2 : Complex.exp (Real.pi * Complex.I * ((m0 + (r + 3) * 3 ^ (M - 1) : ℕ) : ℂ) /
        ((3 ^ M : ℕ) : ℂ)) = -Complex.exp (Complex.I * ((θ₀ + Real.pi * (r : ℝ) / 3 : ℝ) : ℂ)) := by
      rw [← hu1, ← mul_neg_one, ← Complex.exp_pi_mul_I, ← Complex.exp_add]
      congr 1; push_cast; rw [h3p]; field_simp [hnec]; ring
    rw [hu1, hu2, mul_neg, sub_neg_eq_add]; exact avg_lam_sq_eq θ₀ hz0 hz1 r
  have ⟨hd, hb⟩ := coset_d_b_closed_form θ₀ hz0 hz1
  dsimp only at hd hb
  rw [ha 0, ha 1, ha 2, hd, hb]
  unfold cosetMaxEig; dsimp only; ring

end CollatzAnalytic

/- APAF Bioinformatics | SyracusePrimitiveAliasingAndCosetBase.lean | Approved | 2026-12-31 -/
