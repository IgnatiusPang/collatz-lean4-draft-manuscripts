/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseUniversalCharactersBase
import CollatzAnalytic.SyracuseUniversalAliasingAndOscillationBase
import CollatzAnalytic.SyracuseFourthMomentBase
import CollatzAnalytic.SyracuseFourthMoment5Base
import Mathlib.Tactic

/-!
# Universal Odd-Prime Syracuse Fourth Moment Base (`SB #759`, File 3)

Unconditional, zero-axiom formalisation for every odd prime `p`, every `M ≥ 1`, and every
`α > 0` of:
1. Primitive-mode fourth and third moment means `primMeanLam4P p M α` and `primMeanLam3P p M α`,
   and the exact finite-`M` palindromic penalty `fourthMomentPenaltyP p M α`.
2. Exact finite-`M` primitive fourth-moment identity `exact_finite_M_fourth_momentP`:
   `primMeanLam4P p M α = eFour (2^{-α}) * (aliasingFactorP p (qMP p M α) - fourthMomentPenaltyP p M α)`.
3. Strict positivity of `fourthMomentPenaltyP p M α` (`fourthMomentPenaltyP_pos`) via
   palindromic pairing `j ↔ p - 1 - j` of `∑_{j < p} t^j - p * t^{(p - 1)/2}`.
4. Strict finite-`M` fourth- and third-moment upper bounds and asymptotic limit
   `Tendsto (fun M => primMeanLam4P p M α) atTop (nhds (eFour (2^{-α})))`
   (`strict_fourth_and_third_moment_boundsP`).
5. Exact recovery of `SB #753` (`p = 3`) and `SB #757` (`p = 5`) fourth moments
   (`exact_finite_M_fourth_momentP_recovers_p3_and_p5`).

Pure `Finset` / `Real` / `Complex` proofs. Closure posture:
`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`.
-/

namespace CollatzAnalytic

open Finset Complex Filter Topology
open scoped BigOperators

/-! ## Section 1: Universal Moment Definitions -/

/-- Primitive-mode mean of `‖syracuseDiagLambdaP p (M + 1) m' α‖^4` over `primModesPPow p (M + 1)`. -/
noncomputable def primMeanLam4P (p M : ℕ) (α : ℝ) : ℝ :=
  let N2 := (p - 1) * p ^ (M - 1)
  (((p - 1) * N2 : ℕ) : ℝ)⁻¹ *
    ∑ m' ∈ primModesPPow p (M + 1), ‖syracuseDiagLambdaP p (M + 1) m' α‖ ^ 4

/-- Primitive-mode mean of `‖syracuseDiagLambdaP p (M + 1) m' α‖^3` over `primModesPPow p (M + 1)`. -/
noncomputable def primMeanLam3P (p M : ℕ) (α : ℝ) : ℝ :=
  let N2 := (p - 1) * p ^ (M - 1)
  (((p - 1) * N2 : ℕ) : ℝ)⁻¹ *
    ∑ m' ∈ primModesPPow p (M + 1), ‖syracuseDiagLambdaP p (M + 1) m' α‖ ^ 3

/-- Exact finite-`M` palindromic fourth-moment penalty for odd prime `p`, level `M`, and `α`. -/
noncomputable def fourthMomentPenaltyP (p M : ℕ) (α : ℝ) : ℝ :=
  let N2 := (p - 1) * p ^ (M - 1)
  let z := (2 : ℝ) ^ (-α)
  let t := qMP p M α
  (2 * (N2 : ℝ) / ((p - 1 : ℕ) : ℝ)) * ((1 - z ^ 2) / (1 + z ^ 2)) *
    (t * ((∑ j ∈ Finset.range p, t ^ j) ^ 2 - (p : ℝ) ^ 2 * t ^ (p - 1)) / (1 - t ^ p) ^ 2)

/-! ## Section 2: General-`N` Finite Poisson `L^2` Helpers (`univFM_`) -/

private lemma univFM_z_eZ_pow (N k j : ℕ) (z : ℝ) :
    ((z : ℂ) * eZ N (k : ℤ)) ^ (j + 1) = (z : ℂ) ^ (j + 1) * eZ N ((j + 1 : ℤ) * k) := by
  rw [mul_pow]; congr 1; unfold eZ; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
private lemma univFM_z_eZ_pow_N {N : ℕ} (hN : 0 < N) (k : ℕ) (z : ℝ) :
    ((z : ℂ) * eZ N (k : ℤ)) ^ N = (z : ℂ) ^ N := by
  rw [mul_pow, show (eZ N (k : ℤ)) ^ N = eZ N ((N : ℤ) * k) by
        unfold eZ; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring,
    (eZ_eq_one_iff hN _).mpr (dvd_mul_right _ _), mul_one]
private lemma univFM_norm_sq_one_sub {z : ℝ} {u : ℂ} :
    (‖1 - (z : ℂ) * u‖ : ℂ) ^ 2 = (1 - (z : ℂ) * u) * (1 - (z : ℂ) * starRingEnd ℂ u) := by
  have h := c_norm_sq_eq (1 - (z : ℂ) * u)
  rw [map_sub, map_one, map_mul, Complex.conj_ofReal] at h
  rw [← Complex.ofReal_pow, h, mul_comm]
private lemma univFM_norm_one_sub_eZ_neg (N : ℕ) (z : ℝ) (k : ℕ) :
    ‖1 - (z : ℂ) * eZ N (-(k : ℤ))‖ = ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ := by
  have hconj : starRingEnd ℂ (1 - (z : ℂ) * eZ N (k : ℤ)) = 1 - (z : ℂ) * eZ N (-(k : ℤ)) := by
    simp [map_sub, map_one, map_mul, Complex.conj_ofReal, eZ_conj]
  rw [← hconj, Complex.norm_conj]

private lemma univFM_poisson_pf {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) {u : ℂ} (hu : ‖u‖ = 1) :
    (((1 - z ^ 2) / ‖1 - (z : ℂ) * u‖ ^ 2 : ℝ) : ℂ) =
      1 + (z : ℂ) * u / (1 - (z : ℂ) * u) +
        (z : ℂ) * starRingEnd ℂ u / (1 - (z : ℂ) * starRingEnd ℂ u) := by
  have h1 := ne_one_sub_mul_unit hz0 hz1 hu
  have h2 := ne_one_sub_mul_unit hz0 hz1 (by rwa [Complex.norm_conj] : ‖starRingEnd ℂ u‖ = 1)
  have huu : u * starRingEnd ℂ u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  push_cast; rw [univFM_norm_sq_one_sub]; field_simp [h1, h2]
  linear_combination (z : ℂ) ^ 2 * huu

private lemma univFM_geom_frac_sum {N : ℕ} (hN : 0 < N) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    ∑ k ∈ Finset.range N, ((z : ℂ) * eZ N (k : ℤ)) / (1 - (z : ℂ) * eZ N (k : ℤ)) =
      (N : ℂ) * (z : ℂ) ^ N / (1 - (z : ℂ) ^ N) := by
  have hden : (1 : ℂ) - (z : ℂ) ^ N ≠ 0 := by
    exact_mod_cast (sub_pos.mpr (pow_lt_one₀ hz0.le hz1 hN.ne')).ne'
  have hterm : ∀ k ∈ Finset.range N,
      ((z : ℂ) * eZ N (k : ℤ)) / (1 - (z : ℂ) * eZ N (k : ℤ)) =
        (1 - (z : ℂ) ^ N)⁻¹ * ∑ j ∈ Finset.range N, (z : ℂ) ^ (j + 1) * eZ N ((j + 1 : ℤ) * k) :=
    fun k _ => by
      set s := (z : ℂ) * eZ N (k : ℤ)
      have h1s := ne_one_sub_mul_unit hz0 hz1 (norm_eZ_one N k)
      have hge : (1 - s) * ∑ j ∈ Finset.range N, s ^ (j + 1) = s * (1 - (z : ℂ) ^ N) := by
        rw [← univFM_z_eZ_pow_N hN k z,
          show ∑ j ∈ Finset.range N, s ^ (j + 1) = s * ∑ j ∈ Finset.range N, s ^ j by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
        linear_combination -s * geom_sum_mul s N
      rw [Finset.sum_congr rfl fun j _ => (univFM_z_eZ_pow N k j z).symm, div_eq_iff h1s]
      calc s = s * (1 - (z : ℂ) ^ N) / (1 - (z : ℂ) ^ N) := by field_simp [hden]
        _ = _ := by rw [← hge]; ring
  have hinner : ∀ j ∈ Finset.range N,
      ∑ k ∈ Finset.range N, (z : ℂ) ^ (j + 1) * eZ N ((j + 1 : ℤ) * k) =
        if j = N - 1 then (N : ℂ) * (z : ℂ) ^ N else 0 := fun j hj => by
    have := Finset.mem_range.mp hj
    rw [← Finset.mul_sum, eZ_geom_sum hN (j + 1)]
    by_cases hlast : j = N - 1
    · rw [ite_eq_left (by rw [hlast, show ((N - 1 : ℕ) : ℤ) + 1 = N by omega]),
          ite_eq_left hlast, show j + 1 = N by omega]; ring
    · rw [ite_eq_right (fun hd => by have := Int.le_of_dvd (by omega : (0 : ℤ) < j + 1) hd; omega),
          ite_eq_right hlast, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl hinner,
    Finset.sum_ite_eq' (Finset.range N) (N - 1), ite_eq_left (Finset.mem_range.mpr (by omega))]
  ring

private lemma univFM_geom_frac_sq_sum {N : ℕ} (hN : 0 < N) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    ∑ k ∈ Finset.range N, (((z : ℂ) * eZ N (k : ℤ)) / (1 - (z : ℂ) * eZ N (k : ℤ))) ^ 2 =
      (N : ℂ) * (z : ℂ) ^ N * (((N : ℂ) - 1 + (z : ℂ) ^ N) / (1 - (z : ℂ) ^ N) ^ 2) := by
  have hdenR : (1 : ℝ) - z ^ N ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hz0.le hz1 hN.ne')).ne'
  set ZN : ℂ := (z : ℂ) ^ N
  have hden : 1 - ZN ≠ 0 := by show (1 : ℂ) - (z : ℂ) ^ N ≠ 0; exact_mod_cast hdenR
  let cj : ℕ → ℂ := fun j => (j : ℂ) / (1 - ZN) + (N : ℂ) * ZN / (1 - ZN) ^ 2
  have hterm : ∀ k ∈ Finset.range N,
      (((z : ℂ) * eZ N (k : ℤ)) / (1 - (z : ℂ) * eZ N (k : ℤ))) ^ 2 =
        ∑ j ∈ Finset.range N, cj j * ((z : ℂ) ^ (j + 1) * eZ N ((j + 1 : ℤ) * k)) := fun k _ => by
    set s := (z : ℂ) * eZ N (k : ℤ)
    have hsN := univFM_z_eZ_pow_N hN k z
    have h1s := ne_one_sub_mul_unit hz0 hz1 (norm_eZ_one N k)
    have hS0 : (1 - s) * ∑ j ∈ Finset.range N, s ^ (j + 1) = s * (1 - ZN) := by
      have hsum : ∑ j ∈ Finset.range N, s ^ (j + 1) = s * ∑ j ∈ Finset.range N, s ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hsum]; linear_combination -s * geom_sum_mul s N - s * hsN
    have hS1 : (1 - s) * ∑ j ∈ Finset.range N, (j : ℂ) * s ^ (j + 1) =
        s * (∑ j ∈ Finset.range N, s ^ (j + 1)) - (N : ℂ) * s * ZN := by
      have hind : ∀ m : ℕ, (1 - s) * ∑ j ∈ Finset.range m, (j : ℂ) * s ^ (j + 1) =
          s * (∑ j ∈ Finset.range m, s ^ (j + 1)) - (m : ℂ) * s ^ (m + 1) := fun m => by
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]; push_cast; ring
      have hm := hind N
      rw [show s ^ (N + 1) = s * ZN by rw [pow_succ, hsN]; ring] at hm
      linear_combination hm
    rw [show ∑ j ∈ Finset.range N, cj j * ((z : ℂ) ^ (j + 1) * eZ N ((j + 1 : ℤ) * k)) =
          (1 - ZN)⁻¹ * (∑ j ∈ Finset.range N, (j : ℂ) * s ^ (j + 1)) +
            ((N : ℂ) * ZN / (1 - ZN) ^ 2) * (∑ j ∈ Finset.range N, s ^ (j + 1)) by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [← univFM_z_eZ_pow N k j z]; dsimp only [cj]; ring,
      div_pow, div_eq_iff (pow_ne_zero 2 h1s)]
    symm; field_simp [hden]
    linear_combination (1 - ZN) * (1 - s) * hS1 + (1 - ZN) * s * hS0 + (N : ℂ) * ZN * (1 - s) * hS0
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

private lemma univFM_poisson_full_l1 {N : ℕ} (hN : 0 < N) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    ∑ k ∈ Finset.range N, (1 - z ^ 2) / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2 =
      (N : ℝ) * ((1 + z ^ N) / (1 - z ^ N)) := by
  have hzN : z ^ N < 1 := pow_lt_one₀ hz0.le hz1 hN.ne'
  exact_mod_cast (calc
    ∑ k ∈ Finset.range N, (((1 - z ^ 2) / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2 : ℝ) : ℂ)
      = ∑ k ∈ Finset.range N, (1 + (z : ℂ) * eZ N (k : ℤ) / (1 - (z : ℂ) * eZ N (k : ℤ)) +
          (z : ℂ) * starRingEnd ℂ (eZ N (k : ℤ)) / (1 - (z : ℂ) * starRingEnd ℂ (eZ N (k : ℤ)))) :=
        Finset.sum_congr rfl fun k _ => univFM_poisson_pf hz0 hz1 (norm_eZ_one N (k : ℤ))
    _ = (N : ℂ) + (N : ℂ) * (z : ℂ) ^ N / (1 - (z : ℂ) ^ N) +
          starRingEnd ℂ ((N : ℂ) * (z : ℂ) ^ N / (1 - (z : ℂ) ^ N)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one, univFM_geom_frac_sum hN hz0 hz1,
          ← univFM_geom_frac_sum hN hz0 hz1, map_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ => by
          simp [map_div₀, map_sub, map_mul, Complex.conj_ofReal]
    _ = (((N : ℝ) * ((1 + z ^ N) / (1 - z ^ N)) : ℝ) : ℂ) := by
        simp only [map_div₀, map_sub, map_mul, map_pow, map_one, Complex.conj_ofReal,
          Complex.conj_natCast]
        push_cast
        field_simp [show (1 : ℂ) - (z : ℂ) ^ N ≠ 0 by exact_mod_cast (by linarith : 1 - z ^ N ≠ 0)]
        ring)

private lemma univFM_poisson_pt_sq {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) {u : ℂ} (hu : ‖u‖ = 1) :
    ((((1 - z ^ 2) / ‖1 - (z : ℂ) * u‖ ^ 2) ^ 2 : ℝ) : ℂ) =
      (2 / (1 - (z : ℂ) ^ 2)) * (((1 - z ^ 2) / ‖1 - (z : ℂ) * u‖ ^ 2 : ℝ) : ℂ) - 1 +
        ((z : ℂ) * u / (1 - (z : ℂ) * u)) ^ 2 +
        starRingEnd ℂ (((z : ℂ) * u / (1 - (z : ℂ) * u)) ^ 2) := by
  have hden2 : (1 : ℂ) - (z : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by nlinarith : 1 - z ^ 2 ≠ 0)
  have h1 := ne_one_sub_mul_unit hz0 hz1 hu
  have h2 := ne_one_sub_mul_unit hz0 hz1 (by rwa [Complex.norm_conj] : ‖starRingEnd ℂ u‖ = 1)
  have huu : u * starRingEnd ℂ u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  set s := (z : ℂ) * u / (1 - (z : ℂ) * u); set sb := starRingEnd ℂ s
  have hsb : sb = (z : ℂ) * starRingEnd ℂ u / (1 - (z : ℂ) * starRingEnd ℂ u) := by
    simp [sb, s, map_div₀, map_sub, map_mul, Complex.conj_ofReal]
  have hP : (((1 - z ^ 2) / ‖1 - (z : ℂ) * u‖ ^ 2 : ℝ) : ℂ) = 1 + s + sb := by
    rw [univFM_poisson_pf hz0 hz1 hu, ← hsb]
  have hssb : s * sb = (z : ℂ) ^ 2 / (1 - (z : ℂ) ^ 2) *
      (((1 - z ^ 2) / ‖1 - (z : ℂ) * u‖ ^ 2 : ℝ) : ℂ) := by
    rw [hsb]; dsimp only [s]; push_cast; rw [univFM_norm_sq_one_sub]; field_simp [h1, h2, hden2]
    linear_combination (z : ℂ) ^ 2 * huu
  rw [Complex.ofReal_pow, hP, show starRingEnd ℂ (s ^ 2) = sb ^ 2 by rw [map_pow],
    show (1 + s + sb) ^ 2 = 2 * (1 + s + sb) - 1 + 2 * (s * sb) + s ^ 2 + sb ^ 2 by ring, hssb, hP]
  field_simp [hden2]; ring

private lemma univFM_poisson_full_l2 {N : ℕ} (hN : 0 < N) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    ∑ k ∈ Finset.range N, (1 - z) ^ 4 / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 4 =
      (N : ℝ) * eFour z * ((1 + z ^ N) / (1 - z ^ N) +
        2 * (N : ℝ) * ((1 - z ^ 2) / (1 + z ^ 2)) * (z ^ N / (1 - z ^ N) ^ 2)) := by
  have hzN : z ^ N < 1 := pow_lt_one₀ hz0.le hz1 hN.ne'
  have hdenZ : (1 : ℂ) - (z : ℂ) ^ N ≠ 0 := by exact_mod_cast (by linarith : 1 - z ^ N ≠ 0)
  have hden2 : (1 : ℂ) - (z : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by nlinarith : 1 - z ^ 2 ≠ 0)
  have hc : ∑ k ∈ Finset.range N, ((((1 - z ^ 2) / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2) ^ 2 : ℝ) : ℂ) =
      (((N : ℝ) * ((1 + z ^ 2) / (1 - z ^ 2) * ((1 + z ^ N) / (1 - z ^ N)) +
        2 * (N : ℝ) * z ^ N / (1 - z ^ N) ^ 2) : ℝ) : ℂ) := by
    have hpt : ∀ k ∈ Finset.range N,
        ((((1 - z ^ 2) / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2) ^ 2 : ℝ) : ℂ) =
          (2 / (1 - (z : ℂ) ^ 2)) * (((1 - z ^ 2) / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2 : ℝ) : ℂ) - 1 +
            ((z : ℂ) * eZ N (k : ℤ) / (1 - (z : ℂ) * eZ N (k : ℤ))) ^ 2 +
            starRingEnd ℂ (((z : ℂ) * eZ N (k : ℤ) / (1 - (z : ℂ) * eZ N (k : ℤ))) ^ 2) :=
      fun k _ => univFM_poisson_pt_sq hz0 hz1 (norm_eZ_one N (k : ℤ))
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, ← map_sum, univFM_geom_frac_sq_sum hN hz0 hz1, ← Complex.ofReal_sum,
      univFM_poisson_full_l1 hN hz0 hz1]
    simp only [map_div₀, map_sub, map_add, map_mul, map_pow, map_one, Complex.conj_ofReal,
      Complex.conj_natCast]
    push_cast; field_simp [hdenZ, hden2]; ring
  have hr : ∑ k ∈ Finset.range N, ((1 - z ^ 2) / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2) ^ 2 =
      (N : ℝ) * ((1 + z ^ 2) / (1 - z ^ 2) * ((1 + z ^ N) / (1 - z ^ N)) +
        2 * (N : ℝ) * z ^ N / (1 - z ^ N) ^ 2) := by
    rw [← Complex.ofReal_inj]; simpa only [Complex.ofReal_sum] using hc
  calc ∑ k ∈ Finset.range N, (1 - z) ^ 4 / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 4
      = ((1 - z) / (1 + z)) ^ 2 *
          ∑ k ∈ Finset.range N, ((1 - z ^ 2) / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by
          field_simp [(by linarith : 1 + z ≠ 0)]; ring
    _ = _ := by
        rw [hr]; unfold eFour
        field_simp [(by linarith : 1 + z ≠ 0), (by linarith : 1 - z ≠ 0),
          (by nlinarith : 1 - z ^ 2 ≠ 0), (by positivity : 1 + z ^ 2 ≠ 0),
          (by linarith : 1 - z ^ N ≠ 0)]
        ring

private lemma univFM_weighted_geom_telescope (p : ℕ) (hp : 1 ≤ p) (t : ℝ) :
    (1 - t) * ∑ j ∈ Finset.range p, (j : ℝ) * t ^ j =
      (∑ j ∈ Finset.range p, t ^ j) - 1 - ((p - 1 : ℕ) : ℝ) * t ^ p := by
  induction p with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · rw [Finset.sum_range_succ (fun j => (j : ℝ) * t ^ j) k,
        Finset.sum_range_succ (fun j => t ^ j) k, Nat.add_sub_cancel, mul_add, ih (by omega),
        show ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ k),
        pow_succ]; ring
private lemma univFM_aliasing_telescoping (p : ℕ) (hp : 1 ≤ p) (t : ℝ) :
    (1 - t) * ∑ j ∈ Finset.range p, (((p - 1 : ℕ) : ℝ) - 2 * (j : ℝ)) * t ^ j =
      (p : ℝ) * (1 + t ^ p) - (1 + t) * ∑ j ∈ Finset.range p, t ^ j := by
  have hgeom : (1 - t) * ∑ j ∈ Finset.range p, t ^ j = 1 - t ^ p := by
    linarith [geom_sum_mul t p]
  have hsplit : ∑ j ∈ Finset.range p, (((p - 1 : ℕ) : ℝ) - 2 * (j : ℝ)) * t ^ j =
      ((p - 1 : ℕ) : ℝ) * (∑ j ∈ Finset.range p, t ^ j) -
        2 * ∑ j ∈ Finset.range p, (j : ℝ) * t ^ j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsplit, mul_sub, mul_left_comm (1 - t), mul_left_comm (1 - t), hgeom,
    univFM_weighted_geom_telescope p hp t, Nat.cast_sub hp, Nat.cast_one]
  linear_combination -hgeom
private lemma univFM_bernoulli_quad {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ n : ℕ, 1 + (n : ℝ) * δ + (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ n
  | 0 => by norm_num
  | k + 1 => by
    have hk1 : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      cases k with
      | zero => norm_num
      | succ j => push_cast; rw [show ((j : ℝ) + 1) - 1 = (j : ℝ) by ring]; positivity
    have hmul := mul_le_mul_of_nonneg_right (univFM_bernoulli_quad hδ k) (by linarith : 0 ≤ 1 + δ)
    have hdiff : (1 + (k : ℝ) * δ + (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2) * (1 + δ) -
        (1 + ((k : ℝ) + 1) * δ + ((k : ℝ) + 1) * (k : ℝ) / 2 * δ ^ 2) =
        (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 3 := by ring
    calc 1 + ((k + 1 : ℕ) : ℝ) * δ + ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2 * δ ^ 2
        = 1 + ((k : ℝ) + 1) * δ + ((k : ℝ) + 1) * (k : ℝ) / 2 * δ ^ 2 := by push_cast; ring
      _ ≤ (1 + (k : ℝ) * δ + (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2) * (1 + δ) := by
          linarith [hdiff, mul_nonneg hk1 (pow_nonneg hδ 3)]
      _ ≤ (1 + δ) ^ k * (1 + δ) := hmul
      _ = (1 + δ) ^ (k + 1) := (pow_succ (1 + δ) k).symm

/-! ## Section 3: Exact Universal Finite-`M` Fourth-Moment Identity -/

/-- Exact universal finite-`M` primitive fourth-moment identity for every odd prime `p`,
every `M ≥ 1`, and every `α > 0`. -/
theorem exact_finite_M_fourth_momentP
    {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (M : ℕ) (hM : 1 ≤ M) {α : ℝ} (hα : 0 < α) :
    primMeanLam4P p M α =
      eFour ((2 : ℝ) ^ (-α)) * (aliasingFactorP p (qMP p M α) - fourthMomentPenaltyP p M α) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα
  set z : ℝ := (2 : ℝ) ^ (-α)
  set N2 : ℕ := (p - 1) * p ^ (M - 1)
  set N1 : ℕ := (p - 1) * p ^ M
  have hN1_eq : N1 = p * N2 := by
    have hpow : p ^ M = p * p ^ (M - 1) := by
      conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
    dsimp only [N1, N2]; rw [hpow]; ring
  have hN2_pos : 0 < N2 := mul_pos (by omega) (pow_pos hp.pos _)
  have hN1_pos : 0 < N1 := by rw [hN1_eq]; exact mul_pos hp.pos hN2_pos
  have hprim : primModesPPow p (M + 1) = (Finset.range N1) \ ((Finset.range N2).image (p * ·)) := by
    ext m'; simp only [univP_mem_primModesPPow_iff, Nat.add_sub_cancel, Finset.mem_sdiff,
      Finset.mem_range, Finset.mem_image]
    exact ⟨fun ⟨hlt, hnd⟩ => ⟨hlt, fun ⟨k, _, hk⟩ => hnd ⟨k, hk.symm⟩⟩,
           fun ⟨hlt, hno⟩ => ⟨hlt, fun ⟨k, hk⟩ => hno ⟨k, by nlinarith, hk.symm⟩⟩⟩
  have hsub : (Finset.range N2).image (p * ·) ⊆ Finset.range N1 := fun m' hm' => by
    rcases Finset.mem_image.mp hm' with ⟨k, hk, rfl⟩
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; nlinarith)
  let F : ℕ → ℝ := fun m' => (1 - z) ^ 4 / ‖1 - (z : ℂ) * eZ N1 (m' : ℤ)‖ ^ 4
  have hlam : ∀ m', ‖syracuseDiagLambdaP p (M + 1) m' α‖ ^ 4 = F m' := fun m' => by
    unfold syracuseDiagLambdaP; dsimp only [F]
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    simp only [Nat.add_sub_cancel]
    rw [univFM_norm_one_sub_eZ_neg N1 z m']
  have hFp : ∀ k, F (p * k) = (1 - z) ^ 4 / ‖1 - (z : ℂ) * eZ N2 (k : ℤ)‖ ^ 4 := fun k => by
    dsimp only [F]
    have he := eZ_div_mul N2 p hp.pos (k : ℤ)
    rw [show N2 * p = N1 by rw [hN1_eq, mul_comm]] at he
    rw [show eZ N1 ((p * k : ℕ) : ℤ) = eZ N2 (k : ℤ) by simpa [Nat.cast_mul] using he]
  set t : ℝ := qMP p M α
  have ht_def : t = z ^ N2 := rfl
  have htp : z ^ N1 = t ^ p := by rw [ht_def, hN1_eq, mul_comm, pow_mul]
  have ht0 : 0 < t := by rw [ht_def]; exact pow_pos hz0 _
  have ht1 : t < 1 := by rw [ht_def]; exact pow_lt_one₀ hz0.le hz1 hN2_pos.ne'
  have h1t : 1 - t ≠ 0 := (sub_pos.mpr ht1).ne'
  have h1tp : 1 - t ^ p ≠ 0 := (sub_pos.mpr (pow_lt_one₀ ht0.le ht1 (by omega))).ne'
  have hgeom : (1 - t) * ∑ j ∈ Finset.range p, t ^ j = 1 - t ^ p := by
    have := geom_sum_mul t p; linarith
  have hS_pos : 0 < ∑ j ∈ Finset.range p, t ^ j :=
    Finset.sum_pos (fun j _ => pow_pos ht0 j) (Finset.nonempty_range_iff.mpr (by omega))
  have hN2R : (N2 : ℝ) ≠ 0 := by exact_mod_cast hN2_pos.ne'
  have hp1R : ((p - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : p - 1 ≠ 0)
  have hz2R : 1 + z ^ 2 ≠ 0 := by positivity
  have hterm1 : ((p : ℝ) * ((1 + t ^ p) / (1 - t ^ p)) - (1 + t) / (1 - t)) /
      ((p - 1 : ℕ) : ℝ) = aliasingFactorP p t := by
    have hdiff : (p : ℝ) * ((1 + t ^ p) / (1 - t ^ p)) - (1 + t) / (1 - t) =
        ((p : ℝ) * (1 + t ^ p) - (1 + t) * ∑ j ∈ Finset.range p, t ^ j) / (1 - t ^ p) := by
      rw [show (1 + t) / (1 - t) = ((1 + t) * ∑ j ∈ Finset.range p, t ^ j) / (1 - t ^ p) by
        rw [← hgeom]; field_simp [h1t, hS_pos.ne']]
      ring
    rw [hdiff, ← univFM_aliasing_telescoping p (by omega) t, ← hgeom,
      mul_div_mul_left _ _ h1t, div_div, mul_comm (∑ j ∈ Finset.range p, t ^ j)]
    rfl
  have hterm2 : (2 * (N2 : ℝ) / ((p - 1 : ℕ) : ℝ)) * ((1 - z ^ 2) / (1 + z ^ 2)) *
      ((p : ℝ) ^ 2 * (t ^ p / (1 - t ^ p) ^ 2) - t / (1 - t) ^ 2) =
      -fourthMomentPenaltyP p M α := by
    have hsub_eq : (p : ℝ) ^ 2 * (t ^ p / (1 - t ^ p) ^ 2) - t / (1 - t) ^ 2 =
        -(t * ((∑ j ∈ Finset.range p, t ^ j) ^ 2 - (p : ℝ) ^ 2 * t ^ (p - 1)) /
          (1 - t ^ p) ^ 2) := by
      have hsq : t / (1 - t) ^ 2 = (t * (∑ j ∈ Finset.range p, t ^ j) ^ 2) / (1 - t ^ p) ^ 2 := by
        rw [← hgeom]; field_simp [h1t, hS_pos.ne']
      have hpowp : t ^ p = t * t ^ (p - 1) := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
      rw [hsq, hpowp]; ring
    rw [hsub_eq]; unfold fourthMomentPenaltyP; dsimp only; ring
  unfold primMeanLam4P; dsimp only
  simp_rw [hlam]
  rw [hprim, Finset.sum_sdiff_eq_sub hsub,
    Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hp.pos hab),
    Finset.sum_congr rfl fun k _ => hFp k,
    univFM_poisson_full_l2 hN1_pos hz0 hz1,
    univFM_poisson_full_l2 hN2_pos hz0 hz1, htp, ← ht_def,
    show (((p - 1) * N2 : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) * (N2 : ℝ) by push_cast; rfl,
    show (N1 : ℝ) = (p : ℝ) * (N2 : ℝ) by exact_mod_cast hN1_eq]
  have hcombine : (((p - 1 : ℕ) : ℝ) * (N2 : ℝ))⁻¹ *
      ((p : ℝ) * (N2 : ℝ) * eFour z *
          ((1 + t ^ p) / (1 - t ^ p) +
            2 * ((p : ℝ) * (N2 : ℝ)) * ((1 - z ^ 2) / (1 + z ^ 2)) * (t ^ p / (1 - t ^ p) ^ 2)) -
        (N2 : ℝ) * eFour z *
          ((1 + t) / (1 - t) +
            2 * (N2 : ℝ) * ((1 - z ^ 2) / (1 + z ^ 2)) * (t / (1 - t) ^ 2))) =
      eFour z * (((p : ℝ) * ((1 + t ^ p) / (1 - t ^ p)) - (1 + t) / (1 - t)) /
          ((p - 1 : ℕ) : ℝ) +
        (2 * (N2 : ℝ) / ((p - 1 : ℕ) : ℝ)) * ((1 - z ^ 2) / (1 + z ^ 2)) *
          ((p : ℝ) ^ 2 * (t ^ p / (1 - t ^ p) ^ 2) - t / (1 - t) ^ 2)) := by
    field_simp [hN2R, hp1R, h1t, h1tp, hz2R]; ring
  rw [hcombine, hterm1, hterm2, sub_eq_add_neg]

/-! ## Section 4: Strict Positivity of Penalty, Moment Bounds, & Asymptotic Limit -/

private lemma univFM_geom_minus_p_mid_pos {p : ℕ} (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < (∑ j ∈ Finset.range p, t ^ j) - (p : ℝ) * t ^ (p / 2) := by
  set m : ℕ := p / 2
  have hp_eq : p = 2 * m + 1 := by omega
  have hm1 : 1 ≤ m := by omega
  have hsplit : ∑ j ∈ Finset.range p, t ^ j =
      (∑ j ∈ Finset.range m, t ^ j) + t ^ m +
        (∑ j ∈ Finset.range m, t ^ (p - 1 - j)) := by
    have h1 : Finset.range p = Finset.range (m + 1) ∪ Finset.Ico (m + 1) p := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Ico (m + 1) p) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
    have hIco : ∑ j ∈ Finset.Ico (m + 1) p, t ^ j = ∑ j ∈ Finset.range m, t ^ (p - 1 - j) :=
      Finset.sum_nbij (fun j => p - 1 - j)
        (fun j hj => by have := Finset.mem_Ico.mp hj; exact Finset.mem_range.mpr (by omega))
        (fun a ha b hb h => by
          have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; dsimp only at h; omega)
        (fun y hy => by
          have := Finset.mem_range.mp hy
          exact ⟨p - 1 - y, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
            by dsimp only; omega⟩)
        (fun j hj => by
          have := Finset.mem_Ico.mp hj
          rw [show p - 1 - (p - 1 - j) = j by omega])
    rw [h1, Finset.sum_union hdisj, Finset.sum_range_succ, hIco]
  have hp_sum : (p : ℝ) * t ^ m = t ^ m + ∑ _j ∈ Finset.range m, (2 * t ^ m) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      show (p : ℝ) = 2 * (m : ℝ) + 1 by exact_mod_cast hp_eq]
    ring
  rw [hsplit, hp_sum,
    show (∑ j ∈ Finset.range m, t ^ j) + t ^ m + (∑ j ∈ Finset.range m, t ^ (p - 1 - j)) -
        (t ^ m + ∑ _j ∈ Finset.range m, (2 * t ^ m)) =
      ∑ j ∈ Finset.range m, (t ^ j + t ^ (p - 1 - j) - 2 * t ^ m) by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring]
  refine Finset.sum_pos (fun j hj => ?_) (Finset.nonempty_range_iff.mpr (by omega))
  have hj' := Finset.mem_range.mp hj
  have hsq : t ^ j + t ^ (p - 1 - j) - 2 * t ^ m = t ^ j * (1 - t ^ (m - j)) ^ 2 := by
    have h1 : t ^ m = t ^ j * t ^ (m - j) := by rw [← pow_add]; congr 1; omega
    have h2 : t ^ (p - 1 - j) = t ^ j * (t ^ (m - j)) ^ 2 := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [h1, h2]; ring
  rw [hsq]
  exact mul_pos (pow_pos ht0 j)
    (sq_pos_of_pos (sub_pos.mpr (pow_lt_one₀ ht0.le ht1 (by omega))))

/-- Strict positivity of `fourthMomentPenaltyP p M α` for every odd prime `p`, `M ≥ 1`, `α > 0`. -/
theorem fourthMomentPenaltyP_pos
    {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (M : ℕ) (_hM : 1 ≤ M) {α : ℝ} (hα : 0 < α) :
    0 < fourthMomentPenaltyP p M α := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα
  set z : ℝ := (2 : ℝ) ^ (-α)
  set N2 : ℕ := (p - 1) * p ^ (M - 1)
  set t : ℝ := qMP p M α
  have hN2_pos : 0 < N2 := mul_pos (by omega) (pow_pos hp.pos _)
  have ht0 : 0 < t := pow_pos hz0 _
  have ht1 : t < 1 := pow_lt_one₀ hz0.le hz1 hN2_pos.ne'
  have hsum_pos : 0 < (∑ j ∈ Finset.range p, t ^ j) + (p : ℝ) * t ^ (p / 2) :=
    add_pos (Finset.sum_pos (fun j _ => pow_pos ht0 j) (Finset.nonempty_range_iff.mpr (by omega)))
      (mul_pos (by exact_mod_cast hp.pos) (pow_pos ht0 _))
  have hfac : (∑ j ∈ Finset.range p, t ^ j) ^ 2 - (p : ℝ) ^ 2 * t ^ (p - 1) =
      ((∑ j ∈ Finset.range p, t ^ j) - (p : ℝ) * t ^ (p / 2)) *
        ((∑ j ∈ Finset.range p, t ^ j) + (p : ℝ) * t ^ (p / 2)) := by
    rw [show t ^ (p - 1) = (t ^ (p / 2)) ^ 2 by rw [← pow_mul]; congr 1; omega]; ring
  unfold fourthMomentPenaltyP; dsimp only
  have hden_pos : 0 < (1 - t ^ p) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (pow_lt_one₀ ht0.le ht1 (by omega)))
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
  have hnum_pos : 0 < (∑ j ∈ Finset.range p, t ^ j) ^ 2 - (p : ℝ) ^ 2 * t ^ (p - 1) := by
    rw [hfac]; exact mul_pos (univFM_geom_minus_p_mid_pos hp3 hp_odd ht0 ht1) hsum_pos
  exact mul_pos (mul_pos (div_pos (by exact_mod_cast (by omega : 0 < 2 * N2)) hp1_pos)
    (div_pos (by nlinarith) (by positivity))) (div_pos (mul_pos ht0 hnum_pos) hden_pos)

/-- Strict universal fourth- and third-moment bounds and asymptotic convergence to
`eFour (2^{-α})` for every odd prime `p` and every `α > 0`. -/
theorem strict_fourth_and_third_moment_boundsP
    {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) {α : ℝ} (hα : 0 < α) :
    (∀ M : ℕ, 1 ≤ M → primMeanLam4P p M α < eFour ((2 : ℝ) ^ (-α)) * aliasingFactorP p (qMP p M α)) ∧
    (∀ M : ℕ, 1 ≤ M → primMeanLam4P p M α < eFour ((2 : ℝ) ^ (-α))) ∧
    (∀ M : ℕ, 1 ≤ M →
      primMeanLam3P p M α <
        Real.sqrt (eTwo ((2 : ℝ) ^ (-α)) * eFour ((2 : ℝ) ^ (-α))) * aliasingFactorP p (qMP p M α)) ∧
    (∀ M : ℕ, 1 ≤ M →
      primMeanLam3P p M α < Real.sqrt (eTwo ((2 : ℝ) ^ (-α)) * eFour ((2 : ℝ) ^ (-α)))) ∧
    Tendsto (fun M : ℕ => primMeanLam4P p M α) atTop (nhds (eFour ((2 : ℝ) ^ (-α)))) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα
  set z : ℝ := (2 : ℝ) ^ (-α)
  have he4_pos : 0 < eFour z := div_pos (by positivity) (by positivity)
  have hm4_af : ∀ M : ℕ, 1 ≤ M → primMeanLam4P p M α < eFour z * aliasingFactorP p (qMP p M α) :=
    fun M hM => by
      rw [exact_finite_M_fourth_momentP hp hp_odd M hM hα]
      have hpen := fourthMomentPenaltyP_pos hp hp_odd M hM hα
      nlinarith
  have haf_b : ∀ M : ℕ, 1 ≤ M → 0 < aliasingFactorP p (qMP p M α) ∧ aliasingFactorP p (qMP p M α) < 1 :=
    fun M _ => syracuse_primitive_aliasingP_negative_bias hp3 hp_odd
      (pow_pos hz0 _) (pow_lt_one₀ hz0.le hz1 (Nat.mul_pos (by omega) (pow_pos hp.pos _)).ne') |>.imp_right And.left
  have hm4_lt : ∀ M : ℕ, 1 ≤ M → primMeanLam4P p M α < eFour z := fun M hM =>
    (hm4_af M hM).trans (by nlinarith [(haf_b M hM).2])
  have hm3_af : ∀ M : ℕ, 1 ≤ M →
      primMeanLam3P p M α < Real.sqrt (eTwo z * eFour z) * aliasingFactorP p (qMP p M α) :=
    fun M hM => by
      set N2 : ℕ := (p - 1) * p ^ (M - 1)
      set D : ℝ := (((p - 1) * N2 : ℕ) : ℝ)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (primModesPPow p (M + 1))
        (fun m' => ‖syracuseDiagLambdaP p (M + 1) m' α‖)
        (fun m' => ‖syracuseDiagLambdaP p (M + 1) m' α‖ ^ 2)
      have hs3 : ∑ m' ∈ primModesPPow p (M + 1),
          ‖syracuseDiagLambdaP p (M + 1) m' α‖ * ‖syracuseDiagLambdaP p (M + 1) m' α‖ ^ 2 =
          ∑ m' ∈ primModesPPow p (M + 1), ‖syracuseDiagLambdaP p (M + 1) m' α‖ ^ 3 :=
        Finset.sum_congr rfl fun _ _ => by ring
      have hs4 : ∑ m' ∈ primModesPPow p (M + 1),
          (‖syracuseDiagLambdaP p (M + 1) m' α‖ ^ 2) ^ 2 =
          ∑ m' ∈ primModesPPow p (M + 1), ‖syracuseDiagLambdaP p (M + 1) m' α‖ ^ 4 :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hs3, hs4] at hcs
      set m2 : ℝ := D⁻¹ * ∑ m' ∈ primModesPPow p (M + 1), ‖syracuseDiagLambdaP p (M + 1) m' α‖ ^ 2
      have hm2_eq : m2 = eTwo z * aliasingFactorP p (qMP p M α) := by
        have hpa := syracuse_primitive_parseval_aliasingP_exact hp hp_odd M hM hα
        dsimp only at hpa
        have hcard : ((Finset.range ((p - 1) * p ^ M)).filter (fun m' => ¬ (p ∣ m'))).card =
            (p - 1) * N2 := by
          change (primModesPPow p (M + 1)).card = (p - 1) * N2
          rw [card_primModesPPow p (M + 1) hp (by omega)]
          dsimp only [N2]; rw [show M + 1 - 2 = M - 1 by omega]; ring
        rw [hcard] at hpa
        have hc2 : cTwoP (p : ℝ) α = (p : ℝ) * eTwo z := by unfold cTwoP eTwo; ring
        rw [hc2] at hpa
        have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.pos.ne'
        have h := mul_left_cancel₀ hp_ne (by simpa [mul_assoc] using hpa)
        simpa [m2, D, primModesPPow, mul_assoc] using h
      have hm2_nn : 0 ≤ m2 := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
      have hm3_sq : (primMeanLam3P p M α) ^ 2 ≤ m2 * primMeanLam4P p M α := by
        unfold primMeanLam3P primMeanLam4P; dsimp only [m2]
        calc (D⁻¹ * ∑ m' ∈ primModesPPow p (M + 1), ‖syracuseDiagLambdaP p (M + 1) m' α‖ ^ 3) ^ 2
            = (D⁻¹) ^ 2 *
                (∑ m' ∈ primModesPPow p (M + 1), ‖syracuseDiagLambdaP p (M + 1) m' α‖ ^ 3) ^ 2 := by ring
          _ ≤ (D⁻¹) ^ 2 *
                ((∑ m' ∈ primModesPPow p (M + 1), ‖syracuseDiagLambdaP p (M + 1) m' α‖ ^ 2) *
                  (∑ m' ∈ primModesPPow p (M + 1), ‖syracuseDiagLambdaP p (M + 1) m' α‖ ^ 4)) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
          _ = _ := by ring
      have he2_pos : 0 < eTwo z := div_pos (by linarith) (by linarith)
      have hrhs_pos : 0 < Real.sqrt (eTwo z * eFour z) * aliasingFactorP p (qMP p M α) :=
        mul_pos (Real.sqrt_pos.mpr (mul_pos he2_pos he4_pos)) (haf_b M hM).1
      have hprod_lt : m2 * primMeanLam4P p M α <
          (Real.sqrt (eTwo z * eFour z) * aliasingFactorP p (qMP p M α)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_pos he2_pos he4_pos).le, hm2_eq]
        have hmul := mul_lt_mul_of_pos_left (hm4_af M hM) (mul_pos he2_pos (haf_b M hM).1)
        linarith
      have hlt_sq : (primMeanLam3P p M α) ^ 2 <
          (Real.sqrt (eTwo z * eFour z) * aliasingFactorP p (qMP p M α)) ^ 2 :=
        lt_of_le_of_lt hm3_sq hprod_lt
      exact lt_of_pow_lt_pow_left₀ 2 hrhs_pos.le hlt_sq
  have hm3_lt : ∀ M : ℕ, 1 ≤ M → primMeanLam3P p M α < Real.sqrt (eTwo z * eFour z) := fun M hM => by
    have hs_pos : 0 < Real.sqrt (eTwo z * eFour z) :=
      Real.sqrt_pos.mpr (mul_pos (div_pos (by linarith) (by linarith)) he4_pos)
    exact (hm3_af M hM).trans (by nlinarith [(haf_b M hM).2])
  have htend : Tendsto (fun M : ℕ => primMeanLam4P p M α) atTop (nhds (eFour z)) := by
    let nSeq : ℕ → ℕ := fun M => (p - 1) * p ^ (M - 1)
    let tSeq : ℕ → ℝ := fun M => qMP p M α
    have hq_t := (syracuse_primitive_aliasingP_tendsto hp hp_odd hα).1
    have hn_ge : ∀ M : ℕ, 1 ≤ M → M ≤ nSeq M := fun M _ => by
      have hpm : M ≤ p ^ (M - 1) := by
        induction M with
        | zero => omega
        | succ k ih =>
          by_cases hk : k = 0
          · subst hk; simp
          · have ih' := ih (by omega)
            have hpow : p ^ k = p * p ^ (k - 1) := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
            simp only [Nat.add_sub_cancel]; rw [hpow]
            have : 1 ≤ p ^ (k - 1) := Nat.one_le_pow _ _ hp.pos
            nlinarith
      dsimp only [nSeq]; exact hpm.trans (Nat.le_mul_of_pos_left _ (by omega))
    have hnt_z : Tendsto (fun M : ℕ => (nSeq M : ℝ) * tSeq M) atTop (nhds 0) := by
      set δ : ℝ := z⁻¹ - 1
      have hδ : 0 < δ := by dsimp only [δ]; rw [sub_pos, one_lt_inv₀ hz0]; exact hz1
      have hmaj : Tendsto (fun M : ℕ => 2 / (δ ^ 2 * ((M : ℝ) - 1))) atTop (nhds 0) :=
        (by simpa [div_eq_mul_inv] using
            (tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (sq_pos_of_pos hδ)
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds :
                Tendsto (fun M : ℕ => (M : ℝ) + (-1)) atTop atTop))).const_mul 2 :
          Tendsto (fun M : ℕ => 2 * (δ ^ 2 * ((M : ℝ) + (-1)))⁻¹) atTop (nhds 0)).congr
          fun M => by ring
      refine squeeze_zero'
        (Eventually.of_forall fun M => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz0.le _)) ?_ hmaj
      filter_upwards [eventually_ge_atTop 2] with M hM
      have hgeM : (M : ℝ) ≤ (nSeq M : ℝ) := by exact_mod_cast hn_ge M (by omega)
      have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have ht_eq : tSeq M = z ^ nSeq M := rfl
      have ht_pos : 0 < tSeq M := by rw [ht_eq]; exact pow_pos hz0 _
      have hb : (nSeq M : ℝ) * ((nSeq M : ℝ) - 1) / 2 * δ ^ 2 ≤ (tSeq M)⁻¹ := by
        have hbq := univFM_bernoulli_quad hδ.le (nSeq M)
        rw [show 1 + δ = z⁻¹ by dsimp only [δ]; ring, inv_pow, ← ht_eq] at hbq
        linarith [show (0 : ℝ) ≤ (nSeq M : ℝ) * δ by positivity]
      have h1 : (nSeq M : ℝ) * ((nSeq M : ℝ) - 1) / 2 * δ ^ 2 * tSeq M ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hb ht_pos.le; rwa [inv_mul_cancel₀ ht_pos.ne'] at this
      have hden_pos : 0 < δ ^ 2 * ((M : ℝ) - 1) := mul_pos (sq_pos_of_pos hδ) (by linarith)
      rw [le_div_iff₀ hden_pos]
      have hmul_le := mul_le_mul_of_nonneg_left (show (M : ℝ) - 1 ≤ (nSeq M : ℝ) - 1 by linarith)
        (show 0 ≤ δ ^ 2 * (nSeq M : ℝ) * tSeq M by positivity)
      linarith
    have hpoly_t : ∀ (n : ℕ) (c : ℕ → ℝ),
        Tendsto (fun q : ℝ => ∑ j ∈ Finset.range n, c j * q ^ j)
          (nhds 0) (nhds (if 0 < n then c 0 else 0)) := fun n c => by
      induction n with
      | zero => simp
      | succ k ih =>
        have hk : Tendsto (fun q : ℝ => c k * q ^ k) (nhds 0) (nhds (if k = 0 then c 0 else 0)) := by
          by_cases hk0 : k = 0
          · subst hk0; simp
          · simpa [hk0, zero_pow hk0] using
              ((continuous_pow k).continuousAt.tendsto (x := (0 : ℝ))).const_mul (c k)
        have hfun : (fun q : ℝ => ∑ j ∈ Finset.range (k + 1), c j * q ^ j) =
            fun q => (∑ j ∈ Finset.range k, c j * q ^ j) + c k * q ^ k := by
          funext q; rw [Finset.sum_range_succ]
        rw [hfun]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · simpa [hk0, Nat.pos_of_ne_zero hk0, Nat.succ_pos] using ih.add hk
    have hp1_ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : p - 1 ≠ 0)
    have haf_t : Tendsto (fun M => aliasingFactorP p (tSeq M)) atTop (nhds 1) := by
      have hnum : Tendsto (fun q : ℝ => ∑ j ∈ Finset.range p,
          (((p - 1 : ℕ) : ℝ) - 2 * (j : ℝ)) * q ^ j) (nhds 0) (nhds ((p - 1 : ℕ) : ℝ)) := by
        simpa [show 0 < p by omega] using
          hpoly_t p (fun j => ((p - 1 : ℕ) : ℝ) - 2 * (j : ℝ))
      have hden : Tendsto (fun q : ℝ => ((p - 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range p, q ^ j)
          (nhds 0) (nhds ((p - 1 : ℕ) : ℝ)) := by
        simpa [show 0 < p by omega] using
          (hpoly_t p (fun _ => (1 : ℝ))).const_mul ((p - 1 : ℕ) : ℝ)
      have h := hnum.div hden hp1_ne
      rw [div_self hp1_ne] at h
      exact h.comp hq_t
    have hpen_t : Tendsto (fun M => fourthMomentPenaltyP p M α) atTop (nhds 0) := by
      set C : ℝ := (2 * (p : ℝ) ^ 2 / ((p - 1 : ℕ) : ℝ)) * ((1 - z ^ 2) / (1 + z ^ 2))
      have hden_t : Tendsto (fun M => (1 - (tSeq M) ^ p) ^ 2) atTop (nhds 1) := by
        have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hq_t.pow p)).pow 2
        simpa [zero_pow (by omega : p ≠ 0)] using h
      have hmaj : Tendsto (fun M => C * ((nSeq M : ℝ) * tSeq M) / (1 - (tSeq M) ^ p) ^ 2)
          atTop (nhds 0) := by
        simpa [Pi.div_def] using (hnt_z.const_mul C).div hden_t one_ne_zero
      refine squeeze_zero' ?_ ?_ hmaj
      · filter_upwards [eventually_ge_atTop 1] with M hM
        exact (fourthMomentPenaltyP_pos hp hp_odd M hM hα).le
      · filter_upwards [eventually_ge_atTop 1] with M _
        have ht0 : 0 < tSeq M := pow_pos hz0 _
        have ht1 : tSeq M < 1 :=
          pow_lt_one₀ hz0.le hz1 (Nat.mul_pos (by omega) (pow_pos hp.pos _)).ne'
        have hsum_le : ∑ j ∈ Finset.range p, (tSeq M) ^ j ≤ (p : ℝ) := by
          calc ∑ j ∈ Finset.range p, (tSeq M) ^ j
              ≤ ∑ _j ∈ Finset.range p, (1 : ℝ) :=
                Finset.sum_le_sum fun j _ => pow_le_one₀ ht0.le ht1.le
            _ = (p : ℝ) := by simp
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range p, (tSeq M) ^ j :=
          Finset.sum_nonneg fun j _ => pow_nonneg ht0.le j
        have hnum_le : (∑ j ∈ Finset.range p, (tSeq M) ^ j) ^ 2 -
            (p : ℝ) ^ 2 * (tSeq M) ^ (p - 1) ≤ (p : ℝ) ^ 2 := by
          nlinarith [pow_nonneg ht0.le (p - 1)]
        have hden_pos : 0 < (1 - (tSeq M) ^ p) ^ 2 :=
          sq_pos_of_pos (sub_pos.mpr (pow_lt_one₀ ht0.le ht1 (by omega)))
        unfold fourthMomentPenaltyP; dsimp only [C, nSeq, tSeq]
        have hc_nn : 0 ≤ (2 * (nSeq M : ℝ) / ((p - 1 : ℕ) : ℝ)) * ((1 - z ^ 2) / (1 + z ^ 2)) :=
          mul_nonneg (div_nonneg (by positivity) (by positivity))
            (div_nonneg (by nlinarith) (by positivity))
        calc (2 * (nSeq M : ℝ) / ((p - 1 : ℕ) : ℝ)) * ((1 - z ^ 2) / (1 + z ^ 2)) *
              (tSeq M * ((∑ j ∈ Finset.range p, (tSeq M) ^ j) ^ 2 -
                (p : ℝ) ^ 2 * (tSeq M) ^ (p - 1)) / (1 - (tSeq M) ^ p) ^ 2)
            ≤ (2 * (nSeq M : ℝ) / ((p - 1 : ℕ) : ℝ)) * ((1 - z ^ 2) / (1 + z ^ 2)) *
              (tSeq M * (p : ℝ) ^ 2 / (1 - (tSeq M) ^ p) ^ 2) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hnum_le ht0.le) hden_pos.le) hc_nn
          _ = C * ((nSeq M : ℝ) * tSeq M) / (1 - (tSeq M) ^ p) ^ 2 := by
              dsimp only [C]; ring
    have hrhs : Tendsto
        (fun M => eFour z * (aliasingFactorP p (tSeq M) - fourthMomentPenaltyP p M α))
        atTop (nhds (eFour z)) := by
      simpa using (haf_t.sub hpen_t).const_mul (eFour z)
    refine hrhs.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    exact (exact_finite_M_fourth_momentP hp hp_odd M hM hα).symm
  exact ⟨hm4_af, hm4_lt, hm3_af, hm3_lt, htend⟩

/-! ## Section 5: Exact Recovery of `p = 3` (`SB #753`) and `p = 5` (`SB #757`) -/

/-- Exact recovery of `primMeanLam4` (`p = 3`) and `primMeanLam4_5` (`p = 5`) from
`primMeanLam4P` for every `M ≥ 1` and `α > 0`. -/
theorem exact_finite_M_fourth_momentP_recovers_p3_and_p5
    (M : ℕ) (_hM : 1 ≤ M) {α : ℝ} (hα : 0 < α) :
    primMeanLam4P 3 M α = primMeanLam4 M α ∧ primMeanLam4P 5 M α = primMeanLam4_5 M α := by
  constructor
  · unfold primMeanLam4P primMeanLam4
    have hset : primModesPPow 3 (M + 1) = primModes3Pow (M + 1) := by
      ext m'; simp [primModesPPow, primModes3Pow]
    have hnorm : ∀ m', ‖syracuseDiagLambdaP 3 (M + 1) m' α‖ ^ 4 =
        ‖syracuseDiagLambda M m' α‖ ^ 4 := fun m' => by
      rw [show ‖syracuseDiagLambda M m' α‖ ^ 4 = (‖syracuseDiagLambda M m' α‖ ^ 2) ^ 2 by ring,
        syracuseDiagLambda_norm_sq M m' hα]
      unfold syracuseDiagLambdaP
      have ⟨_, hz1⟩ := two_rpow_neg_bounds hα
      rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      simp only [Nat.add_sub_cancel]
      have he : eZ ((3 - 1) * 3 ^ M) (m' : ℤ) =
          Complex.exp (Real.pi * Complex.I * (m' : ℂ) / ((3 ^ M : ℕ) : ℂ)) := by
        unfold eZ; congr 1
        have h3 : ((3 ^ M : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (by decide : 0 < 3) M).ne'
        push_cast; field_simp [h3]
      rw [univFM_norm_one_sub_eZ_neg, he, div_pow]; ring
    rw [hset, Finset.sum_congr rfl fun m' _ => hnorm m']
    push_cast; ring
  · unfold primMeanLam4P primMeanLam4_5
    have hset : primModesPPow 5 (M + 1) = primModes5Pow (M + 1) := by
      ext m'; simp [primModesPPow, primModes5Pow]
    have hnorm : ∀ m', ‖syracuseDiagLambdaP 5 (M + 1) m' α‖ ^ 4 =
        ‖syracuseDiagLambda5 M m' α‖ ^ 4 := fun m' => by
      rw [show ‖syracuseDiagLambda5 M m' α‖ ^ 4 = (‖syracuseDiagLambda5 M m' α‖ ^ 2) ^ 2 by ring,
        syracuseDiagLambda5_norm_sq M m' hα]
      unfold syracuseDiagLambdaP
      have ⟨_, hz1⟩ := two_rpow_neg_bounds hα
      rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      simp only [Nat.add_sub_cancel]
      have he : eZ ((5 - 1) * 5 ^ M) (m' : ℤ) =
          Complex.exp (Real.pi * Complex.I * (m' : ℂ) / ((2 * 5 ^ M : ℕ) : ℂ)) := by
        unfold eZ; congr 1
        have h5 : ((5 ^ M : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (by decide : 0 < 5) M).ne'
        push_cast; field_simp [h5]; ring
      rw [univFM_norm_one_sub_eZ_neg, he, div_pow]; ring
    rw [hset, Finset.sum_congr rfl fun m' _ => hnorm m']
    push_cast; ring

end CollatzAnalytic

/-!
APAF Bioinformatics | SyracuseUniversalFourthMomentBase.lean | Approved | 2026-12-31
-/
