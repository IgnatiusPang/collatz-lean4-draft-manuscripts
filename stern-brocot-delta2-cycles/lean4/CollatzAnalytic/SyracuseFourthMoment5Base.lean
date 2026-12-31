/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracusePrimitive5AliasingAndCosetBase
import CollatzAnalytic.SyracusePrimitive5PlancherelBase
import CollatzAnalytic.SyracuseFourthMomentBase
import CollatzAnalytic.TwinRootElementaryBoundsBase
import Mathlib.Tactic

/-!
# 5-Adic Syracuse Fourth Moment and Pure-Kernel Rational Certificate (`SB #757` Pillar 2)

Unconditional, non-closing (`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`) formalisation of the exact finite-`M` primitive 5-adic
fourth-moment identity, strict finite-`M` fourth- and third-moment upper bounds, asymptotic
fourth-moment limit `E_4(2^{-α})`, and the pure-kernel rational `k_0 = 2` certificate at
`α = 1/200`, `K_3 = 30`.

Reuses `eTwo`, `eFour` from `SyracuseFourthMomentBase` and `poisson_partial_frac_c`,
`finite_geom_frac_shift`, `qM5_eq_z_pow`, `syracuseDiagLambda5_norm_sq`, and
`syracuse_primitive_aliasing5_negative_bias` from `SyracusePrimitive5AliasingAndCosetBase`.
Kernel-clean: standard Lean axioms only, pure `Finset` / `Real` / `Complex` proofs.
-/

namespace CollatzAnalytic

open Finset Complex Filter Topology
open scoped BigOperators

/-! ## Section 1: 5-Adic Primitive Moment Definitions -/

/-- Primitive-mode mean of `‖syracuseDiagLambda5 M m' α‖^4` over `primModes5Pow (M + 1)`. -/
noncomputable def primMeanLam4_5 (M : ℕ) (α : ℝ) : ℝ :=
  ((16 * 5 ^ (M - 1) : ℕ) : ℝ)⁻¹ * ∑ m' ∈ primModes5Pow (M + 1), ‖syracuseDiagLambda5 M m' α‖ ^ 4

/-- Primitive-mode mean of `‖syracuseDiagLambda5 M m' α‖^3` over `primModes5Pow (M + 1)`. -/
noncomputable def primMeanLam3_5 (M : ℕ) (α : ℝ) : ℝ :=
  ((16 * 5 ^ (M - 1) : ℕ) : ℝ)⁻¹ * ∑ m' ∈ primModes5Pow (M + 1), ‖syracuseDiagLambda5 M m' α‖ ^ 3

/-! ## Section 2: Finite 5-Adic Poisson `L^2` Sum and Exact Finite-`M` Fourth Moment -/

private lemma eZ_diag5_exp_fm (M m' : ℕ) :
    eZ (4 * 5 ^ M) (m' : ℤ) = Complex.exp (Real.pi * Complex.I * (m' : ℂ) / ((2 * 5 ^ M : ℕ) : ℂ)) := by
  unfold eZ; congr 1
  have h5 : ((5 ^ M : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (by decide : 0 < 5) M).ne'
  push_cast; field_simp [h5]; ring

private lemma z5_eZ_pow (N k j : ℕ) (z : ℝ) :
    ((z : ℂ) * eZ N (k : ℤ)) ^ (j + 1) = (z : ℂ) ^ (j + 1) * eZ N ((j + 1 : ℤ) * k) := by
  rw [mul_pow]; congr 1; unfold eZ; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma z5_eZ_pow_N {N : ℕ} (hN : 0 < N) (k : ℕ) (z : ℝ) :
    ((z : ℂ) * eZ N (k : ℤ)) ^ N = (z : ℂ) ^ N := by
  rw [mul_pow, show (eZ N (k : ℤ)) ^ N = eZ N ((N : ℤ) * k) by
        unfold eZ; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring,
    (eZ_eq_one_iff hN _).mpr (dvd_mul_right _ _), mul_one]

private lemma z5_norm_sq_one_sub {z : ℝ} {u : ℂ} :
    (‖1 - (z : ℂ) * u‖ : ℂ) ^ 2 = (1 - (z : ℂ) * u) * (1 - (z : ℂ) * starRingEnd ℂ u) := by
  have h := c_norm_sq_eq (1 - (z : ℂ) * u)
  rw [map_sub, map_one, map_mul, Complex.conj_ofReal] at h
  rw [← Complex.ofReal_pow, h, mul_comm]

private lemma geom_frac_sq_sum5 {N : ℕ} (hN : 0 < N) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    ∑ k ∈ Finset.range N, (((z : ℂ) * eZ N (k : ℤ)) / (1 - (z : ℂ) * eZ N (k : ℤ))) ^ 2 =
      (N : ℂ) * (z : ℂ) ^ N * (((N : ℂ) - 1 + (z : ℂ) ^ N) / (1 - (z : ℂ) ^ N) ^ 2) := by
  have hdenR : (1 : ℝ) - z ^ N ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hz0.le hz1 hN.ne')).ne'
  set ZN : ℂ := (z : ℂ) ^ N
  have hden : 1 - ZN ≠ 0 := by show (1 : ℂ) - (z : ℂ) ^ N ≠ 0; exact_mod_cast hdenR
  let cj : ℕ → ℂ := fun j => (j : ℂ) / (1 - ZN) + (N : ℂ) * ZN / (1 - ZN) ^ 2
  have hterm : ∀ k ∈ Finset.range N, (((z : ℂ) * eZ N (k : ℤ)) / (1 - (z : ℂ) * eZ N (k : ℤ))) ^ 2 =
      ∑ j ∈ Finset.range N, cj j * ((z : ℂ) ^ (j + 1) * eZ N ((j + 1 : ℤ) * k)) := fun k _ => by
    set t := (z : ℂ) * eZ N (k : ℤ)
    have htN := z5_eZ_pow_N hN k z
    have htn : ‖t‖ < 1 := by
      dsimp [t]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz0, norm_eZ5, mul_one]
      exact hz1
    have h1t := ne_one_sub_lt_one htn
    have hS0 : (1 - t) * ∑ j ∈ Finset.range N, t ^ (j + 1) = t * (1 - ZN) := by
      have hsum : ∑ j ∈ Finset.range N, t ^ (j + 1) = t * ∑ j ∈ Finset.range N, t ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hsum]; linear_combination -t * geom_sum_mul t N - t * htN
    have hS1 : (1 - t) * ∑ j ∈ Finset.range N, (j : ℂ) * t ^ (j + 1) =
        t * (∑ j ∈ Finset.range N, t ^ (j + 1)) - (N : ℂ) * t * ZN := by
      have hind : ∀ m : ℕ, (1 - t) * ∑ j ∈ Finset.range m, (j : ℂ) * t ^ (j + 1) =
          t * (∑ j ∈ Finset.range m, t ^ (j + 1)) - (m : ℂ) * t ^ (m + 1) := fun m => by
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]; push_cast; ring
      have hm := hind N
      rw [show t ^ (N + 1) = t * ZN by rw [pow_succ, htN]; ring] at hm
      linear_combination hm
    rw [show ∑ j ∈ Finset.range N, cj j * ((z : ℂ) ^ (j + 1) * eZ N ((j + 1 : ℤ) * k)) =
          (1 - ZN)⁻¹ * (∑ j ∈ Finset.range N, (j : ℂ) * t ^ (j + 1)) +
            ((N : ℂ) * ZN / (1 - ZN) ^ 2) * (∑ j ∈ Finset.range N, t ^ (j + 1)) by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [← z5_eZ_pow N k j z]; dsimp only [cj]; ring,
      div_pow, div_eq_iff (pow_ne_zero 2 h1t)]
    symm; field_simp [hden]
    linear_combination (1 - ZN) * (1 - t) * hS1 + (1 - ZN) * t * hS0 + (N : ℂ) * ZN * (1 - t) * hS0
  have hinner : ∀ j ∈ Finset.range N,
      ∑ k ∈ Finset.range N, cj j * ((z : ℂ) ^ (j + 1) * eZ N ((j + 1 : ℤ) * k)) =
      if j = N - 1 then cj (N - 1) * ((N : ℂ) * ZN) else 0 := fun j hj => by
    have := Finset.mem_range.mp hj
    rw [← Finset.mul_sum, ← Finset.mul_sum, eZ_geom_sum hN (j + 1)]
    by_cases hlast : j = N - 1
    · rw [ite_eq_left (by rw [hlast, show ((N - 1 : ℕ) : ℤ) + 1 = N by omega]),
          ite_eq_left hlast, show j + 1 = N by omega, hlast]; dsimp only [ZN]; ring
    · rw [ite_eq_right (fun hd => by have := Int.le_of_dvd (by omega : (0 : ℤ) < j + 1) hd; omega),
          ite_eq_right hlast, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.sum_congr rfl hinner,
    Finset.sum_ite_eq' (Finset.range N) (N - 1), ite_eq_left (Finset.mem_range.mpr (by omega))]
  dsimp only [cj]; rw [Nat.cast_sub hN, Nat.cast_one]; field_simp [hden]; ring

private lemma poisson5_full_l1 {N : ℕ} (hN : 0 < N) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    ∑ k ∈ Finset.range N, (1 - z ^ 2) / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2 =
      (N : ℝ) * ((1 + z ^ N) / (1 - z ^ N)) := by
  have hzN : z ^ N < 1 := pow_lt_one₀ hz0.le hz1 hN.ne'
  have hzn : ‖(z : ℂ)‖ = z := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz0]
  have hsh := finite_geom_frac_shift hN (x := (z : ℂ)) (by rwa [hzn]) 0 hN
  simp only [Nat.cast_zero, zero_mul, neg_zero, eZ_zero, mul_one, ↓reduceIte] at hsh
  have hc : ∑ k ∈ Finset.range N, (((1 - z ^ 2) / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2 : ℝ) : ℂ) =
      (((N : ℝ) * ((1 + z ^ N) / (1 - z ^ N)) : ℝ) : ℂ) := by
    have hpt : ∀ k ∈ Finset.range N, (((1 - z ^ 2) / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2 : ℝ) : ℂ) =
        1 + (z : ℂ) * eZ N (k : ℤ) / (1 - (z : ℂ) * eZ N (k : ℤ)) +
          starRingEnd ℂ ((z : ℂ) * eZ N (k : ℤ)) / (1 - starRingEnd ℂ ((z : ℂ) * eZ N (k : ℤ))) := fun k _ => by
      have hk : ‖(z : ℂ) * eZ N (k : ℤ)‖ = z := by rw [norm_mul, hzn, norm_eZ5, mul_one]
      have hp := poisson_partial_frac_c (x := (z : ℂ) * eZ N (k : ℤ)) (by rwa [hk])
      rwa [hk] at hp
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hcon : ∑ k ∈ Finset.range N, starRingEnd ℂ ((z : ℂ) * eZ N (k : ℤ) / (1 - (z : ℂ) * eZ N (k : ℤ))) =
        ∑ k ∈ Finset.range N, starRingEnd ℂ ((z : ℂ) * eZ N (k : ℤ)) / (1 - starRingEnd ℂ ((z : ℂ) * eZ N (k : ℤ))) :=
      Finset.sum_congr rfl fun _ _ => by simp [map_div₀, map_sub, map_one]
    rw [← hcon, ← map_sum, hsh]
    simp only [map_div₀, map_sub, map_mul, map_pow, map_one, Complex.conj_ofReal, Complex.conj_natCast]
    push_cast; field_simp [show (1 : ℂ) - (z : ℂ) ^ N ≠ 0 by exact_mod_cast (by linarith : 1 - z ^ N ≠ 0)]; ring
  exact_mod_cast hc

private lemma poisson5_pt_sq {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) {u : ℂ} (hu : ‖u‖ = 1) :
    ((((1 - z ^ 2) / ‖1 - (z : ℂ) * u‖ ^ 2) ^ 2 : ℝ) : ℂ) =
      (2 / (1 - (z : ℂ) ^ 2)) * (((1 - z ^ 2) / ‖1 - (z : ℂ) * u‖ ^ 2 : ℝ) : ℂ) - 1 +
        ((z : ℂ) * u / (1 - (z : ℂ) * u)) ^ 2 + starRingEnd ℂ (((z : ℂ) * u / (1 - (z : ℂ) * u)) ^ 2) := by
  have hzn : ‖(z : ℂ) * u‖ = z := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz0, hu, mul_one]
  have hden2 : (1 : ℂ) - (z : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by nlinarith : 1 - z ^ 2 ≠ 0)
  have h1 := ne_one_sub_lt_one (x := (z : ℂ) * u) (by rwa [hzn])
  have h2 := ne_one_sub_lt_one (x := (z : ℂ) * starRingEnd ℂ u) (by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz0, Complex.norm_conj, hu, mul_one]; exact hz1)
  have huu : u * starRingEnd ℂ u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  set s := (z : ℂ) * u / (1 - (z : ℂ) * u); set sb := starRingEnd ℂ s
  have hsb : sb = (z : ℂ) * starRingEnd ℂ u / (1 - (z : ℂ) * starRingEnd ℂ u) := by
    simp [sb, s, map_div₀, map_sub, map_mul, Complex.conj_ofReal]
  have hP : (((1 - z ^ 2) / ‖1 - (z : ℂ) * u‖ ^ 2 : ℝ) : ℂ) = 1 + s + sb := by
    have hp := poisson_partial_frac_c (x := (z : ℂ) * u) (by rwa [hzn])
    rw [hzn, map_mul, Complex.conj_ofReal] at hp; rw [hp, hsb]
  have hssb : s * sb = (z : ℂ) ^ 2 / (1 - (z : ℂ) ^ 2) * (((1 - z ^ 2) / ‖1 - (z : ℂ) * u‖ ^ 2 : ℝ) : ℂ) := by
    rw [hsb]; dsimp only [s]; push_cast; rw [z5_norm_sq_one_sub]; field_simp [h1, h2, hden2]
    linear_combination (z : ℂ) ^ 2 * huu
  rw [Complex.ofReal_pow, hP, show starRingEnd ℂ (s ^ 2) = sb ^ 2 by rw [map_pow],
    show (1 + s + sb) ^ 2 = 2 * (1 + s + sb) - 1 + 2 * (s * sb) + s ^ 2 + sb ^ 2 by ring, hssb, hP]
  field_simp [hden2]; ring

private lemma poisson5_full_l2 {N : ℕ} (hN : 0 < N) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    ∑ k ∈ Finset.range N, (1 - z) ^ 4 / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 4 =
      (N : ℝ) * eFour z * ((1 + z ^ N) / (1 - z ^ N) +
        2 * (N : ℝ) * ((1 - z ^ 2) / (1 + z ^ 2)) * (z ^ N / (1 - z ^ N) ^ 2)) := by
  have hzN : z ^ N < 1 := pow_lt_one₀ hz0.le hz1 hN.ne'
  have hdenZ : (1 : ℂ) - (z : ℂ) ^ N ≠ 0 := by exact_mod_cast (by linarith : 1 - z ^ N ≠ 0)
  have hden2 : (1 : ℂ) - (z : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by nlinarith : 1 - z ^ 2 ≠ 0)
  have hc : ∑ k ∈ Finset.range N, ((((1 - z ^ 2) / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2) ^ 2 : ℝ) : ℂ) =
      (((N : ℝ) * ((1 + z ^ 2) / (1 - z ^ 2) * ((1 + z ^ N) / (1 - z ^ N)) +
        2 * (N : ℝ) * z ^ N / (1 - z ^ N) ^ 2) : ℝ) : ℂ) := by
    have hpt : ∀ k ∈ Finset.range N, ((((1 - z ^ 2) / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2) ^ 2 : ℝ) : ℂ) =
        (2 / (1 - (z : ℂ) ^ 2)) * (((1 - z ^ 2) / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2 : ℝ) : ℂ) - 1 +
          ((z : ℂ) * eZ N (k : ℤ) / (1 - (z : ℂ) * eZ N (k : ℤ))) ^ 2 +
          starRingEnd ℂ (((z : ℂ) * eZ N (k : ℤ) / (1 - (z : ℂ) * eZ N (k : ℤ))) ^ 2) :=
      fun k _ => poisson5_pt_sq hz0 hz1 (norm_eZ5 N (k : ℤ))
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, ← map_sum, geom_frac_sq_sum5 hN hz0 hz1, ← Complex.ofReal_sum, poisson5_full_l1 hN hz0 hz1]
    simp only [map_div₀, map_sub, map_add, map_mul, map_pow, map_one, Complex.conj_ofReal, Complex.conj_natCast]
    push_cast; field_simp [hdenZ, hden2]; ring
  have hr : ∑ k ∈ Finset.range N, ((1 - z ^ 2) / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2) ^ 2 =
      (N : ℝ) * ((1 + z ^ 2) / (1 - z ^ 2) * ((1 + z ^ N) / (1 - z ^ N)) +
        2 * (N : ℝ) * z ^ N / (1 - z ^ N) ^ 2) := by
    rw [← Complex.ofReal_inj]; simpa only [Complex.ofReal_sum] using hc
  calc ∑ k ∈ Finset.range N, (1 - z) ^ 4 / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 4
      = ((1 - z) / (1 + z)) ^ 2 * ∑ k ∈ Finset.range N, ((1 - z ^ 2) / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by field_simp [(by linarith : 1 + z ≠ 0)]; ring
    _ = _ := by
        rw [hr]; unfold eFour
        field_simp [(by linarith : 1 + z ≠ 0), (by linarith : 1 - z ≠ 0),
          (by nlinarith : 1 - z ^ 2 ≠ 0), (by positivity : 1 + z ^ 2 ≠ 0), (by linarith : 1 - z ^ N ≠ 0)]
        ring

private lemma fourth5_prim_alg (z t n e : ℝ) (hn : n ≠ 0) (ht0 : 0 < t) (ht1 : t < 1) (hz2 : 1 + z ^ 2 ≠ 0) :
    (4 * n)⁻¹ *
      (5 * n * e * ((1 + t ^ 5) / (1 - t ^ 5) +
          2 * (5 * n) * ((1 - z ^ 2) / (1 + z ^ 2)) * (t ^ 5 / (1 - t ^ 5) ^ 2)) -
        n * e * ((1 + t) / (1 - t) +
          2 * n * ((1 - z ^ 2) / (1 + z ^ 2)) * (t / (1 - t) ^ 2))) =
    e * ((2 + t - t ^ 3 - 2 * t ^ 4) / (2 * (1 + t + t ^ 2 + t ^ 3 + t ^ 4)) -
      (n / 2) * ((1 - z ^ 2) / (1 + z ^ 2)) *
        (t * (1 + 4 * t + 10 * t ^ 2 + 20 * t ^ 3 + 10 * t ^ 4 + 4 * t ^ 5 + t ^ 6) /
          (1 + t + t ^ 2 + t ^ 3 + t ^ 4) ^ 2)) := by
  have ht5 : 1 - t ^ 5 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ ht0.le ht1 (by decide))).ne'
  have hphi : 1 + t + t ^ 2 + t ^ 3 + t ^ 4 ≠ 0 := by positivity
  field_simp [hn, (by linarith : 1 - t ≠ 0), ht5, hphi, hz2]; ring

/-- Exact finite-`M` primitive 5-adic fourth-moment identity for all `M ≥ 1` and `α > 0`.
Leading term matches `syracuse_primitive_parseval_aliasing5_exact` (`SB #756`), and the
linear-in-`n` penalty numerator is palindromic with all positive coefficients. -/
theorem exact_finite_M_fourth_moment5 (M : ℕ) (hM : 1 ≤ M) {α : ℝ} (hα : 0 < α) :
    let z : ℝ := (2 : ℝ) ^ (-α)
    let n : ℕ := 4 * 5 ^ (M - 1)
    let t : ℝ := qM5 M α
    let phi5 : ℝ := 1 + t + t ^ 2 + t ^ 3 + t ^ 4
    primMeanLam4_5 M α = eFour z *
      ((2 + t - t ^ 3 - 2 * t ^ 4) / (2 * phi5) -
        ((n : ℝ) / 2) * ((1 - z ^ 2) / (1 + z ^ 2)) *
          (t * (1 + 4 * t + 10 * t ^ 2 + 20 * t ^ 3 + 10 * t ^ 4 + 4 * t ^ 5 + t ^ 6) / phi5 ^ 2)) := by
  have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα
  set z : ℝ := (2 : ℝ) ^ (-α); set N2 : ℕ := 4 * 5 ^ (M - 1); set N1 : ℕ := 4 * 5 ^ M
  have hN1_eq : N1 = 5 * N2 := by
    have : 5 ^ M = 5 * 5 ^ (M - 1) := by conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
    omega
  have hprim : primModes5Pow (M + 1) = (Finset.range N1) \ ((Finset.range N2).image (5 * ·)) := by
    ext m'; simp only [mem_primModes5Pow_iff, Nat.add_sub_cancel, Finset.mem_sdiff, Finset.mem_range, Finset.mem_image]
    exact ⟨fun ⟨hlt, hnd⟩ => ⟨hlt, fun ⟨k, _, hk⟩ => hnd ⟨k, hk.symm⟩⟩,
           fun ⟨hlt, hno⟩ => ⟨hlt, fun ⟨k, hk⟩ => hno ⟨k, by omega, hk.symm⟩⟩⟩
  have hsub : (Finset.range N2).image (5 * ·) ⊆ Finset.range N1 := fun _ hm' => by
    rcases Finset.mem_image.mp hm' with ⟨k, hk, rfl⟩
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
  let F : ℕ → ℝ := fun m' => (1 - z) ^ 4 / ‖1 - (z : ℂ) * eZ N1 (m' : ℤ)‖ ^ 4
  have hlam : ∀ m', ‖syracuseDiagLambda5 M m' α‖ ^ 4 = F m' := fun m' => by
    rw [show ‖syracuseDiagLambda5 M m' α‖ ^ 4 = (‖syracuseDiagLambda5 M m' α‖ ^ 2) ^ 2 by ring,
      syracuseDiagLambda5_norm_sq M m' hα]; dsimp only [F]; rw [eZ_diag5_exp_fm, div_pow]; ring
  have hF5 : ∀ k, F (5 * k) = (1 - z) ^ 4 / ‖1 - (z : ℂ) * eZ N2 (k : ℤ)‖ ^ 4 := fun k => by
    dsimp only [F]; have he := eZ_div_mul N2 5 (by decide) (k : ℤ)
    rw [show N2 * 5 = N1 by omega] at he
    rw [show eZ N1 ((5 * k : ℕ) : ℤ) = eZ N2 (k : ℤ) by simpa [Nat.cast_mul] using he]
  have hq : qM5 M α = z ^ N2 := qM5_eq_z_pow M α
  change ((16 * 5 ^ (M - 1) : ℕ) : ℝ)⁻¹ * ∑ m' ∈ primModes5Pow (M + 1), ‖syracuseDiagLambda5 M m' α‖ ^ 4 = _
  simp_rw [hlam]
  rw [hprim, Finset.sum_sdiff_eq_sub hsub, Finset.sum_image (fun _ _ _ _ hab => by omega),
    Finset.sum_congr rfl fun k _ => hF5 k,
    poisson5_full_l2 (N := N1) (by positivity) hz0 hz1,
    poisson5_full_l2 (N := N2) (by positivity) hz0 hz1,
    show z ^ N1 = (qM5 M α) ^ 5 by rw [hq, hN1_eq, mul_comm, pow_mul], ← hq,
    show ((16 * 5 ^ (M - 1) : ℕ) : ℝ) = 4 * (N2 : ℝ) by push_cast [N2]; ring,
    show (N1 : ℝ) = 5 * (N2 : ℝ) by push_cast [hN1_eq]; ring]
  exact fourth5_prim_alg z (qM5 M α) (N2 : ℝ) (eFour z)
    (Nat.cast_ne_zero.mpr (by positivity))
    (by rw [hq]; exact pow_pos hz0 _)
    (by rw [hq]; exact pow_lt_one₀ hz0.le hz1 (by positivity))
    (by positivity)

/-! ## Section 3: Strict Fourth/Third-Moment Bounds and Asymptotic Limit -/

private lemma bernoulli_quad5 {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ n : ℕ, 1 + (n : ℝ) * δ + (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ n
  | 0 => by norm_num
  | k + 1 => by
    have ih := bernoulli_quad5 hδ k
    have hk1 : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      cases k with
      | zero => norm_num
      | succ j => push_cast; rw [show ((j : ℝ) + 1) - 1 = (j : ℝ) by ring]; positivity
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + δ)
    have hdiff : (1 + (k : ℝ) * δ + (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2) * (1 + δ) -
        (1 + ((k : ℝ) + 1) * δ + ((k : ℝ) + 1) * (k : ℝ) / 2 * δ ^ 2) =
        (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 3 := by ring
    calc 1 + ((k + 1 : ℕ) : ℝ) * δ + ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2 * δ ^ 2
        = 1 + ((k : ℝ) + 1) * δ + ((k : ℝ) + 1) * (k : ℝ) / 2 * δ ^ 2 := by push_cast; ring
      _ ≤ (1 + (k : ℝ) * δ + (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2) * (1 + δ) := by
          linarith [hdiff, mul_nonneg hk1 (pow_nonneg hδ 3)]
      _ ≤ (1 + δ) ^ k * (1 + δ) := hmul
      _ = (1 + δ) ^ (k + 1) := (pow_succ (1 + δ) k).symm

/-- Strict finite-`M` fourth- and third-moment upper bounds and asymptotic limit `E_4(2^{-α})`. -/
theorem strict_fourth_and_third_moment_bounds5 {α : ℝ} (hα : 0 < α) :
    (∀ M : ℕ, 1 ≤ M → primMeanLam4_5 M α < eFour ((2 : ℝ) ^ (-α))) ∧
    (∀ M : ℕ, 1 ≤ M → primMeanLam3_5 M α < Real.sqrt (eTwo ((2 : ℝ) ^ (-α)) * eFour ((2 : ℝ) ^ (-α)))) ∧
    Tendsto (fun M : ℕ => primMeanLam4_5 M α) atTop (nhds (eFour ((2 : ℝ) ^ (-α)))) := by
  set z : ℝ := (2 : ℝ) ^ (-α); have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα
  have he4_pos : 0 < eFour z := div_pos (by positivity) (by positivity)
  have hm4_lt : ∀ M : ℕ, 1 ≤ M → primMeanLam4_5 M α < eFour z := fun M hM => by
    have heq := exact_finite_M_fourth_moment5 M hM hα
    dsimp only at heq; rw [heq]
    set n : ℕ := 4 * 5 ^ (M - 1); set t : ℝ := qM5 M α
    set phi5 : ℝ := 1 + t + t ^ 2 + t ^ 3 + t ^ 4
    have ht0 : 0 < t := by dsimp [t]; rw [qM5_eq_z_pow]; exact pow_pos hz0 _
    have hphi_pos : 0 < phi5 := by positivity
    have hfrac : (2 + t - t ^ 3 - 2 * t ^ 4) / (2 * phi5) < 1 :=
      (div_lt_one (by positivity)).mpr (by dsimp [phi5]; nlinarith [pow_pos ht0 2, pow_pos ht0 3, pow_pos ht0 4])
    have hpen : 0 < ((n : ℝ) / 2) * ((1 - z ^ 2) / (1 + z ^ 2)) *
        (t * (1 + 4 * t + 10 * t ^ 2 + 20 * t ^ 3 + 10 * t ^ 4 + 4 * t ^ 5 + t ^ 6) / phi5 ^ 2) :=
      mul_pos (mul_pos (by positivity) (div_pos (by nlinarith) (by positivity)))
        (div_pos (by positivity) (by positivity))
    simpa only [mul_one] using mul_lt_mul_of_pos_left (by linarith :
      (2 + t - t ^ 3 - 2 * t ^ 4) / (2 * phi5) -
        ((n : ℝ) / 2) * ((1 - z ^ 2) / (1 + z ^ 2)) *
          (t * (1 + 4 * t + 10 * t ^ 2 + 20 * t ^ 3 + 10 * t ^ 4 + 4 * t ^ 5 + t ^ 6) / phi5 ^ 2) < 1) he4_pos
  have hm3_lt : ∀ M : ℕ, 1 ≤ M → primMeanLam3_5 M α < Real.sqrt (eTwo z * eFour z) := fun M hM => by
    set D : ℝ := ((16 * 5 ^ (M - 1) : ℕ) : ℝ)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (primModes5Pow (M + 1))
      (fun m' => ‖syracuseDiagLambda5 M m' α‖) (fun m' => ‖syracuseDiagLambda5 M m' α‖ ^ 2)
    have hs3 : ∑ m' ∈ primModes5Pow (M + 1), ‖syracuseDiagLambda5 M m' α‖ * ‖syracuseDiagLambda5 M m' α‖ ^ 2 =
        ∑ m' ∈ primModes5Pow (M + 1), ‖syracuseDiagLambda5 M m' α‖ ^ 3 := Finset.sum_congr rfl fun _ _ => by ring
    have hs4 : ∑ m' ∈ primModes5Pow (M + 1), (‖syracuseDiagLambda5 M m' α‖ ^ 2) ^ 2 =
        ∑ m' ∈ primModes5Pow (M + 1), ‖syracuseDiagLambda5 M m' α‖ ^ 4 := Finset.sum_congr rfl fun _ _ => by ring
    rw [hs3, hs4] at hcs
    set m2 : ℝ := D⁻¹ * ∑ m' ∈ primModes5Pow (M + 1), ‖syracuseDiagLambda5 M m' α‖ ^ 2
    have hm2_nn : 0 ≤ m2 := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    have hm2_lt : m2 < eTwo z := by
      have hbias := (syracuse_primitive_aliasing5_negative_bias M hM hα).2
      rw [show (16 * (5 : ℝ) ^ (M - 1)) = D by push_cast [D]; ring,
          show cTwoP 5 α = 5 * eTwo z by unfold cTwoP eTwo; ring] at hbias; linarith
    have hm3_sq : (primMeanLam3_5 M α) ^ 2 ≤ m2 * primMeanLam4_5 M α := by
      unfold primMeanLam3_5 primMeanLam4_5; dsimp only [m2]
      calc (D⁻¹ * ∑ m' ∈ primModes5Pow (M + 1), ‖syracuseDiagLambda5 M m' α‖ ^ 3) ^ 2
          = (D⁻¹) ^ 2 * (∑ m' ∈ primModes5Pow (M + 1), ‖syracuseDiagLambda5 M m' α‖ ^ 3) ^ 2 := by ring
        _ ≤ (D⁻¹) ^ 2 * ((∑ m' ∈ primModes5Pow (M + 1), ‖syracuseDiagLambda5 M m' α‖ ^ 2) *
              (∑ m' ∈ primModes5Pow (M + 1), ‖syracuseDiagLambda5 M m' α‖ ^ 4)) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = _ := by ring
    exact Real.lt_sqrt_of_sq_lt (lt_of_le_of_lt hm3_sq
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hm4_lt M hM).le hm2_nn) (mul_lt_mul_of_pos_right hm2_lt he4_pos)))
  have htend : Tendsto (fun M : ℕ => primMeanLam4_5 M α) atTop (nhds (eFour z)) := by
    let nSeq : ℕ → ℕ := fun M => 4 * 5 ^ (M - 1)
    let tSeq : ℕ → ℝ := fun M => qM5 M α
    have hn_ge : ∀ M : ℕ, 1 ≤ M → M ≤ nSeq M := fun M _ => by
      have := Nat.lt_pow_self (a := 5) (by decide : 1 < 5) (n := M - 1); dsimp only [nSeq]; omega
    have htz : Tendsto tSeq atTop (nhds 0) := squeeze_zero'
      (Eventually.of_forall fun M => by dsimp [tSeq]; rw [qM5_eq_z_pow]; exact (pow_pos hz0 _).le)
      (by filter_upwards [eventually_ge_atTop 1] with M hM
          dsimp [tSeq]; rw [qM5_eq_z_pow]
          exact pow_le_pow_of_le_one hz0.le hz1.le (hn_ge M hM))
      (tendsto_pow_atTop_nhds_zero_of_lt_one hz0.le hz1)
    have hnt_z : Tendsto (fun M : ℕ => (nSeq M : ℝ) * tSeq M) atTop (nhds 0) := by
      set δ : ℝ := z⁻¹ - 1
      have hδ : 0 < δ := by dsimp only [δ]; rw [sub_pos, one_lt_inv₀ hz0]; exact hz1
      have hmaj : Tendsto (fun M : ℕ => 2 / (δ ^ 2 * ((M : ℝ) - 1))) atTop (nhds 0) :=
        (by simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (sq_pos_of_pos hδ)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds :
            Tendsto (fun M : ℕ => (M : ℝ) + (-1)) atTop atTop))).const_mul 2 :
          Tendsto (fun M : ℕ => 2 * (δ ^ 2 * ((M : ℝ) + (-1)))⁻¹) atTop (nhds 0)).congr fun M => by ring
      refine squeeze_zero'
        (Eventually.of_forall fun M => by dsimp [tSeq]; rw [qM5_eq_z_pow]; positivity) ?_ hmaj
      filter_upwards [eventually_ge_atTop 2] with M hM
      have hgeM : (M : ℝ) ≤ (nSeq M : ℝ) := by exact_mod_cast hn_ge M (by omega)
      have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have ht_eq : tSeq M = z ^ nSeq M := qM5_eq_z_pow M α
      have ht_pos : 0 < tSeq M := by rw [ht_eq]; exact pow_pos hz0 _
      have hb : (nSeq M : ℝ) * ((nSeq M : ℝ) - 1) / 2 * δ ^ 2 ≤ (tSeq M)⁻¹ := by
        have := bernoulli_quad5 hδ.le (nSeq M)
        rw [show 1 + δ = z⁻¹ by dsimp only [δ]; ring, inv_pow, ← ht_eq] at this
        linarith [show (0 : ℝ) ≤ (nSeq M : ℝ) * δ by positivity]
      have h1 : (nSeq M : ℝ) * ((nSeq M : ℝ) - 1) / 2 * δ ^ 2 * tSeq M ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hb ht_pos.le; rwa [inv_mul_cancel₀ ht_pos.ne'] at this
      have hden_pos : 0 < δ ^ 2 * ((M : ℝ) - 1) := mul_pos (sq_pos_of_pos hδ) (by linarith)
      rw [le_div_iff₀ hden_pos]
      have hmul_le := mul_le_mul_of_nonneg_left (show (M : ℝ) - 1 ≤ (nSeq M : ℝ) - 1 by linarith)
        (show 0 ≤ δ ^ 2 * (nSeq M : ℝ) * tSeq M by positivity)
      linarith
    have hphi_t := ((((tendsto_const_nhds (x := (1 : ℝ))).add htz).add (htz.pow 2)).add (htz.pow 3)).add (htz.pow 4)
    have h1 := ((((tendsto_const_nhds (x := (2 : ℝ))).add htz).sub (htz.pow 3)).sub ((htz.pow 4).const_mul 2)).div
      (hphi_t.const_mul 2) (by norm_num)
    have hpoly_t := (((((((tendsto_const_nhds (x := (1 : ℝ))).add (htz.const_mul 4)).add
      ((htz.pow 2).const_mul 10)).add ((htz.pow 3).const_mul 20)).add ((htz.pow 4).const_mul 10)).add
      ((htz.pow 5).const_mul 4)).add (htz.pow 6))
    have h2 := hpoly_t.div (hphi_t.pow 2) (by norm_num)
    refine (by simpa using (h1.sub (((hnt_z.div_const 2).mul_const ((1 - z ^ 2) / (1 + z ^ 2))).mul h2)).const_mul (eFour z) :
      Tendsto _ atTop (nhds (eFour z))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have heq := exact_finite_M_fourth_moment5 M hM hα
    dsimp only at heq; rw [heq]; dsimp only [z, nSeq, tSeq]; ring
  exact ⟨hm4_lt, hm3_lt, htend⟩

/-! ## Section 4: Pure-Kernel Rational `k_0 = 2` Certificate (`α = 1/200, K_3 = 30`) -/

/-- Pure-kernel rational bracket for `2^{-1/200}` and `k_0 = 2` closure floor. -/
theorem z200_rational_k0_2_cert5 :
    (49827 / 50000 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 200 : ℝ)) ∧
    (2 : ℝ) ^ (-(1 / 200 : ℝ)) ≤ (996541 / 1000000 : ℝ) ∧
    (5 : ℝ) ^ 6 * 30 * (eTwo ((2 : ℝ) ^ (-(1 / 200 : ℝ))) * eFour ((2 : ℝ) ^ (-(1 / 200 : ℝ)))) < 1 ∧
    (5 : ℝ) ^ 6 * 30 * (eTwo ((2 : ℝ) ^ (-(1 / 200 : ℝ))) * eFour ((2 : ℝ) ^ (-(1 / 200 : ℝ)))) ≤
      (9437 / 10000 : ℝ) ^ 6 ∧
    (0 : ℝ) < 7719 / 10000 ∧
    (7719 / 10000 : ℝ) ≤
      (9877 / 10000 - (9437 / 10000) * (123 / 10000) / (1 - 9437 / 10000)) / (10123 / 10000) := by
  set z : ℝ := (2 : ℝ) ^ (-(1 / 200 : ℝ))
  have hz_pos : 0 < z := Real.rpow_pos_of_pos (by norm_num) _
  set z5 : ℝ := z ^ 5; set z25 : ℝ := z5 ^ 5
  set z50 : ℝ := z25 ^ 2; set z100 : ℝ := z50 ^ 2; set z200 : ℝ := z100 ^ 2
  have hz200 : z200 = (1 / 2 : ℝ) := by
    have heq : z200 = z ^ (5 * 5 * 2 * 2 * 2) := by
      dsimp only [z200, z100, z50, z25, z5]
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [heq]; dsimp only [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hlo : (49827 / 50000 : ℝ) ≤ z := by
    by_contra h; push Not at h
    have h1 : z5 < 4914097 / 5000000 :=
      (pow_lt_pow_left₀ h hz_pos.le (by norm_num)).trans (by norm_num)
    have h2 : z25 < 1833997 / 2000000 :=
      (pow_lt_pow_left₀ h1 (by positivity) (by norm_num)).trans (by norm_num)
    have h3 : z50 < 8408863 / 10000000 :=
      (pow_lt_pow_left₀ h2 (by positivity) (by norm_num)).trans (by norm_num)
    have h4 : z100 < 707090 / 1000000 :=
      (pow_lt_pow_left₀ h3 (by positivity) (by norm_num)).trans (by norm_num)
    have h5 : z200 < 1 / 2 :=
      (pow_lt_pow_left₀ h4 (by positivity) (by norm_num)).trans (by norm_num)
    linarith [hz200]
  have hhi : z ≤ (996541 / 1000000 : ℝ) := by
    by_contra h; push Not at h
    have h1 : (4914121 / 5000000 : ℝ) < z5 :=
      (by norm_num : (4914121 / 5000000 : ℝ) < (996541 / 1000000 : ℝ) ^ 5).trans
        (pow_lt_pow_left₀ h (by norm_num) (by norm_num))
    have h2 : (286569 / 312500 : ℝ) < z25 :=
      (by norm_num : (286569 / 312500 : ℝ) < (4914121 / 5000000 : ℝ) ^ 5).trans
        (pow_lt_pow_left₀ h1 (by norm_num) (by norm_num))
    have h3 : (840905 / 1000000 : ℝ) < z50 :=
      (by norm_num : (840905 / 1000000 : ℝ) < (286569 / 312500 : ℝ) ^ 2).trans
        (pow_lt_pow_left₀ h2 (by norm_num) (by norm_num))
    have h4 : (70712 / 100000 : ℝ) < z100 :=
      (by norm_num : (70712 / 100000 : ℝ) < (840905 / 1000000 : ℝ) ^ 2).trans
        (pow_lt_pow_left₀ h3 (by norm_num) (by norm_num))
    have h5 : (1 / 2 : ℝ) < z200 :=
      (by norm_num : (1 / 2 : ℝ) < (70712 / 100000 : ℝ) ^ 2).trans
        (pow_lt_pow_left₀ h4 (by norm_num) (by norm_num))
    linarith [hz200]
  have hprod : eTwo z * eFour z ≤
      (1 - (49827 / 50000 : ℝ)) ^ 2 * (1 + (996541 / 1000000 : ℝ) ^ 2) / (1 + 49827 / 50000 : ℝ) ^ 4 := by
    unfold eTwo eFour
    have hnum_eq : (1 - z) / (1 + z) * ((1 - z) * (1 + z ^ 2) / (1 + z) ^ 3) =
        (1 - z) ^ 2 * (1 + z ^ 2) / (1 + z) ^ 4 := by
      field_simp [(by linarith : 1 + z ≠ 0)]
    rw [hnum_eq]
    have h1z_nn : 0 ≤ 1 - z := by linarith
    have hnum_le : (1 - z) ^ 2 * (1 + z ^ 2) ≤
        (1 - (49827 / 50000 : ℝ)) ^ 2 * (1 + (996541 / 1000000 : ℝ) ^ 2) :=
      mul_le_mul (pow_le_pow_left₀ h1z_nn (by linarith) 2)
        (by nlinarith [pow_le_pow_left₀ hz_pos.le hhi 2]) (by positivity) (by positivity)
    exact div_le_div₀ (by norm_num) hnum_le (by positivity) (pow_le_pow_left₀ (by norm_num) (by linarith) 4)
  have hbound : (5 : ℝ) ^ 6 * 30 * (eTwo z * eFour z) ≤ (9437 / 10000 : ℝ) ^ 6 := by
    have hmul := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ (5 : ℝ) ^ 6 * 30)
    have hnum : (5 : ℝ) ^ 6 * 30 * ((1 - (49827 / 50000 : ℝ)) ^ 2 * (1 + (996541 / 1000000 : ℝ) ^ 2) /
        (1 + 49827 / 50000 : ℝ) ^ 4) ≤ (9437 / 10000 : ℝ) ^ 6 := by norm_num
    linarith
  exact ⟨hlo, hhi, lt_of_le_of_lt hbound (by norm_num), hbound, by norm_num, by norm_num⟩

end CollatzAnalytic

/-!
APAF Bioinformatics | SyracuseFourthMoment5Base.lean | Approved | 2026-12-31
-/
