/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracusePrimitive5HadamardAndPostnikovBase
import CollatzAnalytic.SyracusePrimitiveAliasingAndCosetBase
import CollatzAnalytic.P5TwinFourChainAndFeketeCertBase
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Syracuse 5-Adic Primitive Transfer, Parseval Aliasing, and 20-Mode Coset Base (`SB #756`)
Definitions, Parseval aliasing, transfer factorisation, 20-mode coset average, Toeplitz
domination, universal `1 < σ_+^{(5)}(α) < √5` bounds, and `p5_twin` threshold chain.
Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`. Zero `sorry`, `native_decide`, `maxHeartbeats`, `MeasureTheory`.
-/

namespace CollatzAnalytic

open Finset Complex Filter Topology
open scoped BigOperators
open CollatzAnalytic.TwinRootElementaryBoundsBase
open CollatzAnalytic.PadicMellinFactorisationBase

/-! ## Section 1: 5-Adic Spectral Definitions -/

/-- Diagonal 5-adic Syracuse transfer multiplier on level `M + 1` mode `m'` at exponent `α`. -/
noncomputable def syracuseDiagLambda5 (M m' : ℕ) (α : ℝ) : ℂ :=
  let z : ℝ := (2 : ℝ) ^ (-α)
  let u : ℂ := Complex.exp (Real.pi * Complex.I * (m' : ℂ) / ((2 * 5 ^ M : ℕ) : ℂ))
  ((1 - (z : ℂ)) * u) / (1 - (z : ℂ) * u)

/-- Exact finite-level 5-adic transfer matrix entry `Λ_{M+1}^{(5)}(m', α) · G_{M, c}^{(5)}(m', m)`. -/
noncomputable def syracuseStepOperatorMatrix5 (M : ℕ) (c : ℤ) (α : ℝ) (m' m : ℕ) : ℂ :=
  syracuseDiagLambda5 M m' α * syracuseCouplingG5 M c m' m

/-- Primitive 5-adic aliasing decay factor `q_M^{(5)}(α) = 2^{-4 α · 5^{M - 1}}`. -/
noncomputable def qM5 (M : ℕ) (α : ℝ) : ℝ :=
  (2 : ℝ) ^ (-4 * α * (5 ^ (M - 1) : ℝ))

/-- Squared asymptotic 20-mode coset spectral norm `(σ_+^{(5)}(α))^2`. -/
noncomputable def sigmaPlus5Sq (α : ℝ) : ℝ :=
  let z : ℝ := (2 : ℝ) ^ (-α)
  let s0 : ℝ := 1 + z ^ 20
  let s1 : ℝ := z ^ 4 + z ^ 16
  let s2 : ℝ := z ^ 8 + z ^ 12
  5 * ((1 - z) / (1 + z)) *
    ((2 * s0 + s1 + s2) / 2 + Real.sqrt (((s1 - s2) / 2) ^ 2 + (s1 + s2) ^ 2)) / (1 - z ^ 20)

/-- Asymptotic 20-mode coset spectral norm `σ_+^{(5)}(α) = √(sigmaPlus5Sq α)`. -/
noncomputable def sigmaPlus5 (α : ℝ) : ℝ := Real.sqrt (sigmaPlus5Sq α)

/-- Primitive fifth root of unity `ω_5 = exp(2πi/5)`. -/
noncomputable def omega5 : ℂ := eZ 5 1

/-- 4-point quarter-circle averaged squared multiplier `a_r(θ₀)` on a 20-mode coset. -/
noncomputable def cosetAvg5 (θ₀ z : ℝ) (r : ℕ) : ℝ :=
  let v : ℂ := (z ^ 4 : ℂ) * Complex.exp (4 * Complex.I * θ₀)
  ((1 - z) / (1 + z)) * ((1 - z ^ 8) / ‖1 - v * omega5 ^ (4 * r)‖ ^ 2)

/-- Exact Hermitian Toeplitz Fourier coefficient `c_d(θ₀, z)` of `cosetAvg5 θ₀ z`. -/
noncomputable def toeplitzCoeff5 (θ₀ z : ℝ) (d : ℕ) : ℂ :=
  let v : ℂ := (z ^ 4 : ℂ) * Complex.exp (4 * Complex.I * θ₀)
  let vb : ℂ := (z ^ 4 : ℂ) * Complex.exp (-4 * Complex.I * θ₀)
  let pref : ℂ := (((1 - z) / (1 + z) / ‖1 - v ^ 5‖ ^ 2 : ℝ) : ℂ)
  if d % 5 = 0 then pref * (1 - (z : ℂ) ^ 40)
  else
    let k := d % 5
    pref * (v ^ k * (1 - (z : ℂ) ^ (8 * (5 - k))) + vb ^ (5 - k) * (1 - (z : ℂ) ^ (8 * k)))

/-! ## Section 2: Fifth-Root, Unit-Circle, and Shifted Finite Poisson Helpers -/

lemma qM5_eq_z_pow (M : ℕ) (α : ℝ) : qM5 M α = ((2 : ℝ) ^ (-α)) ^ (4 * 5 ^ (M - 1)) := by
  unfold qM5; rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1; push_cast; ring
lemma pow5_M_eq (M : ℕ) (hM : 2 ≤ M) : 5 ^ M = 5 * 5 ^ (M - 1) := by
  conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
lemma syracuseDiagLambda5_norm_sq (M m' : ℕ) {α : ℝ} (hα : 0 < α) :
    ‖syracuseDiagLambda5 M m' α‖ ^ 2 =
      (1 - (2 : ℝ) ^ (-α)) ^ 2 /
        ‖1 - (((2 : ℝ) ^ (-α) : ℝ) : ℂ) *
          Complex.exp (Real.pi * Complex.I * (m' : ℂ) / ((2 * 5 ^ M : ℕ) : ℂ))‖ ^ 2 := by
  have ⟨_, hz1⟩ := two_rpow_neg_bounds hα
  unfold syracuseDiagLambda5; dsimp only
  have hu : ‖Complex.exp (Real.pi * Complex.I * (m' : ℂ) / ((2 * 5 ^ M : ℕ) : ℂ))‖ = 1 := by
    rw [show Real.pi * Complex.I * (m' : ℂ) / ((2 * 5 ^ M : ℕ) : ℂ) =
      Complex.I * ((Real.pi * (m' : ℝ) / ((2 * 5 ^ M : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; ring,
      norm_exp_I_mul_real]
  rw [norm_div, div_pow, norm_mul, hu, mul_one,
    show 1 - (((2 : ℝ) ^ (-α) : ℝ) : ℂ) = ((1 - (2 : ℝ) ^ (-α) : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
lemma omega5_pow_eq_eZ (k : ℕ) : omega5 ^ k = eZ 5 (k : ℤ) := by
  unfold omega5 eZ; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
lemma omega5_pow_five : omega5 ^ 5 = 1 := by
  rw [omega5_pow_eq_eZ]; exact (eZ_eq_one_iff (by decide : 0 < 5) 5).mpr dvd_rfl
lemma omega5_pow_norm (k : ℕ) : ‖omega5 ^ k‖ = 1 := by
  rw [omega5_pow_eq_eZ]; exact norm_eZ5 5 (k : ℤ)
lemma omega5_pow_mod (k : ℕ) : omega5 ^ k = omega5 ^ (k % 5) := by
  conv_lhs => rw [← Nat.div_add_mod k 5, pow_add, pow_mul, omega5_pow_five, one_pow, one_mul]
lemma omega5_conj : starRingEnd ℂ omega5 = omega5 ^ 4 := by
  unfold omega5; rw [eZ_conj, eZ_modEq (by decide : 0 < 5) (show (-1 : ℤ) ≡ 4 [ZMOD 5] by decide)]
  exact (omega5_pow_eq_eZ 4).symm
lemma omega5_pow_conj (k : ℕ) : starRingEnd ℂ (omega5 ^ k) = omega5 ^ ((4 * k) % 5) := by
  rw [map_pow, omega5_conj, ← pow_mul, omega5_pow_mod]

lemma omega5_geom_sum (m : ℤ) :
    ∑ k ∈ Finset.range 5, omega5 ^ ((m * (k : ℤ)).emod 5).toNat =
      if (5 : ℤ) ∣ m then 5 else 0 := by
  have hterm : ∀ k ∈ Finset.range 5, omega5 ^ ((m * (k : ℤ)).emod 5).toNat = eZ 5 (m * k) :=
    fun k _ => by
      rw [omega5_pow_eq_eZ]; refine eZ_modEq (by decide : 0 < 5) ?_
      have hto : (((m * (k : ℤ)).emod 5).toNat : ℤ) = (m * (k : ℤ)).emod 5 :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
      rw [hto]; exact Int.emod_emod (m * k) 5
  rw [Finset.sum_congr rfl hterm]; exact eZ_geom_sum (by decide : 0 < 5) m

lemma ne_one_sub_lt_one {x : ℂ} (hx : ‖x‖ < 1) : 1 - x ≠ 0 := fun h => by
  have : ‖x‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
  linarith

lemma poisson_partial_frac_c {x : ℂ} (hx : ‖x‖ < 1) :
    (((1 - ‖x‖ ^ 2) / ‖1 - x‖ ^ 2 : ℝ) : ℂ) =
      1 + x / (1 - x) + starRingEnd ℂ x / (1 - starRingEnd ℂ x) := by
  have h1 := ne_one_sub_lt_one hx
  have h2 := ne_one_sub_lt_one (by rwa [Complex.norm_conj] : ‖starRingEnd ℂ x‖ < 1)
  have hnsq : ((‖1 - x‖ ^ 2 : ℝ) : ℂ) = (1 - x) * (1 - starRingEnd ℂ x) := by
    rw [c_norm_sq_eq, map_sub, map_one, mul_comm]
  have hxx : x * starRingEnd ℂ x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_div, hnsq]; field_simp [h1, h2]
  rw [Complex.ofReal_sub, Complex.ofReal_one]; linear_combination hxx

lemma finite_geom_frac_shift {N : ℕ} (hN : 0 < N) {x : ℂ} (hx : ‖x‖ < 1)
    (d : ℕ) (hd : d < N) :
    ∑ k ∈ Finset.range N,
      (x * eZ N (k : ℤ) / (1 - x * eZ N (k : ℤ))) * eZ N (-((d : ℤ) * k)) =
      (N : ℂ) * x ^ (if d = 0 then N else d) / (1 - x ^ N) := by
  have hxN : ‖x ^ N‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx hN.ne'
  have hden := ne_one_sub_lt_one hxN
  have hterm : ∀ k ∈ Finset.range N,
      (x * eZ N (k : ℤ) / (1 - x * eZ N (k : ℤ))) * eZ N (-((d : ℤ) * k)) =
        (1 - x ^ N)⁻¹ * ∑ j ∈ Finset.range N,
          x ^ (j + 1) * eZ N (((j + 1 : ℤ) - d) * k) := fun k _ => by
    set t : ℂ := x * eZ N (k : ℤ)
    have ht_lt : ‖t‖ < 1 := by dsimp [t]; rw [norm_mul, norm_eZ5, mul_one]; exact hx
    have h1t := ne_one_sub_lt_one ht_lt
    have htN : t ^ N = x ^ N := by
      dsimp [t]; rw [mul_pow, show (eZ N (k : ℤ)) ^ N = eZ N ((N : ℤ) * k) by
        unfold eZ; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring,
        (eZ_eq_one_iff hN _).mpr (dvd_mul_right _ _), mul_one]
    have hgeom : (1 - t) * ∑ j ∈ Finset.range N, t ^ (j + 1) = t * (1 - x ^ N) := by
      rw [← htN, show ∑ j ∈ Finset.range N, t ^ (j + 1) = t * ∑ j ∈ Finset.range N, t ^ j by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
      linear_combination -t * geom_sum_mul t N
    have ht_div : t / (1 - t) = (1 - x ^ N)⁻¹ * ∑ j ∈ Finset.range N, t ^ (j + 1) := by
      calc t / (1 - t)
          = (t * (1 - x ^ N)) / ((1 - x ^ N) * (1 - t)) := by field_simp [hden, h1t]
        _ = ((1 - t) * ∑ j ∈ Finset.range N, t ^ (j + 1)) / ((1 - x ^ N) * (1 - t)) := by rw [← hgeom]
        _ = (1 - x ^ N)⁻¹ * ∑ j ∈ Finset.range N, t ^ (j + 1) := by field_simp [hden, h1t]
    rw [ht_div, mul_assoc, Finset.sum_mul]
    refine congrArg ((1 - x ^ N)⁻¹ * ·) (Finset.sum_congr rfl fun j _ => ?_)
    dsimp [t]; rw [mul_pow, show (eZ N (k : ℤ)) ^ (j + 1) = eZ N ((j + 1 : ℤ) * k) by
      unfold eZ; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring, mul_assoc, ← eZ_add]
    congr 2; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  set tgt : ℕ := (if d = 0 then N else d) - 1
  have htgt_lt : tgt < N := by dsimp [tgt]; split_ifs <;> omega
  have htgt_succ : tgt + 1 = if d = 0 then N else d := by dsimp [tgt]; split_ifs <;> omega
  have hinner : ∀ j ∈ Finset.range N,
      ∑ k ∈ Finset.range N, x ^ (j + 1) * eZ N (((j + 1 : ℤ) - d) * k) =
        if j = tgt then (N : ℂ) * x ^ (if d = 0 then N else d) else 0 := fun j hj => by
    have hjN := Finset.mem_range.mp hj
    rw [← Finset.mul_sum, eZ_geom_sum hN ((j + 1 : ℤ) - d)]
    have hiff : (N : ℤ) ∣ (j + 1 : ℤ) - d ↔ j = tgt := by
      constructor
      · rintro ⟨q, hq⟩
        have hlt : -(N : ℤ) < (j + 1 : ℤ) - d := by omega
        have hle : (j + 1 : ℤ) - d ≤ (N : ℤ) := by omega
        have hq_b : q = 0 ∨ q = 1 := by
          have : -1 < q := by nlinarith
          have : q ≤ 1 := by nlinarith
          omega
        rcases hq_b with rfl | rfl <;> (dsimp [tgt]; split_ifs <;> omega)
      · intro h; subst h; dsimp [tgt]; split_ifs with hd0
        · subst hd0; refine ⟨1, by omega⟩
        · refine ⟨0, by omega⟩
    by_cases h : j = tgt
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, h, htgt_succ]; ring
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, mul_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range N) tgt,
    ite_eq_left (Finset.mem_range.mpr htgt_lt)]; ring

private lemma poisson_full_sum_shift {N : ℕ} (hN : 0 < N) {x : ℂ} (hx : ‖x‖ < 1) :
    ∑ k ∈ Finset.range N, (1 - ‖x‖ ^ 2) / ‖1 - x * eZ N (k : ℤ)‖ ^ 2 =
      (N : ℝ) * (((1 - ‖x ^ N‖ ^ 2) / ‖1 - x ^ N‖ ^ 2)) := by
  have hxN : ‖x ^ N‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx hN.ne'
  have h1 := finite_geom_frac_shift hN hx 0 hN
  simp only [Nat.cast_zero, zero_mul, neg_zero, eZ_zero, mul_one, ↓reduceIte] at h1
  have hc : ∑ k ∈ Finset.range N, (((1 - ‖x‖ ^ 2) / ‖1 - x * eZ N (k : ℤ)‖ ^ 2 : ℝ) : ℂ) =
      (((N : ℝ) * ((1 - ‖x ^ N‖ ^ 2) / ‖1 - x ^ N‖ ^ 2) : ℝ) : ℂ) := by
    calc ∑ k ∈ Finset.range N, (((1 - ‖x‖ ^ 2) / ‖1 - x * eZ N (k : ℤ)‖ ^ 2 : ℝ) : ℂ)
        = ∑ k ∈ Finset.range N, (1 + x * eZ N (k : ℤ) / (1 - x * eZ N (k : ℤ)) +
            starRingEnd ℂ (x * eZ N (k : ℤ)) / (1 - starRingEnd ℂ (x * eZ N (k : ℤ)))) :=
          Finset.sum_congr rfl fun k _ => by
            have hk : ‖x * eZ N (k : ℤ)‖ = ‖x‖ := by rw [norm_mul, norm_eZ5, mul_one]
            have h := poisson_partial_frac_c (x := x * eZ N (k : ℤ)) (by rwa [hk])
            rwa [hk] at h
      _ = (N : ℂ) + (N : ℂ) * x ^ N / (1 - x ^ N) +
            starRingEnd ℂ ((N : ℂ) * x ^ N / (1 - x ^ N)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, mul_one, h1, ← h1, map_sum]
          congr 1; exact Finset.sum_congr rfl fun k _ => by simp [map_div₀, map_sub, map_one]
      _ = (N : ℂ) * (1 + x ^ N / (1 - x ^ N) +
            starRingEnd ℂ (x ^ N) / (1 - starRingEnd ℂ (x ^ N))) := by
          simp only [map_div₀, map_sub, map_mul, map_one, map_natCast]; ring
      _ = (((N : ℝ) * ((1 - ‖x ^ N‖ ^ 2) / ‖1 - x ^ N‖ ^ 2) : ℝ) : ℂ) := by
          rw [← poisson_partial_frac_c hxN]; push_cast; rfl
  exact_mod_cast hc

private lemma poisson_full_sum5 {N : ℕ} (hN : 0 < N) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    ∑ k ∈ Finset.range N, (1 - z) ^ 2 / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2 =
      (N : ℝ) * ((1 - z) / (1 + z)) * ((1 + z ^ N) / (1 - z ^ N)) := by
  have hzn : ‖(z : ℂ)‖ = z := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz0]
  have h := poisson_full_sum_shift hN (x := (z : ℂ)) (by rwa [hzn])
  have hznN : ‖(z : ℂ) ^ N‖ = z ^ N := by rw [norm_pow, hzn]
  have hzN_lt1 : z ^ N < 1 := pow_lt_one₀ hz0.le hz1 hN.ne'
  rw [hzn, hznN, show (1 - (z : ℂ) ^ N) = ((1 - z ^ N : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at h
  calc ∑ k ∈ Finset.range N, (1 - z) ^ 2 / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2
      = ((1 - z) / (1 + z)) * ∑ k ∈ Finset.range N, (1 - z ^ 2) / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by
          field_simp [(by linarith : 1 + z ≠ 0)]; ring
    _ = ((1 - z) / (1 + z)) * ((N : ℝ) * ((1 - (z ^ N) ^ 2) / (1 - z ^ N) ^ 2)) := by rw [h]
    _ = (N : ℝ) * ((1 - z) / (1 + z)) * ((1 + z ^ N) / (1 - z ^ N)) := by
        field_simp [(by linarith : 1 - z ^ N ≠ 0)]; ring

private lemma eZ_eq_diag5_exp (M m' : ℕ) :
    eZ (4 * 5 ^ M) (m' : ℤ) = Complex.exp (Real.pi * Complex.I * (m' : ℂ) / ((2 * 5 ^ M : ℕ) : ℂ)) := by
  unfold eZ; congr 1
  have h5 : ((5 ^ M : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (by decide : 0 < 5) M).ne'
  push_cast; field_simp [h5]; ring

/-! ## Section 3: Primitive 5-Adic Parseval Aliasing & Transfer Factorisation -/

/-- Exact primitive 5-adic Parseval aliasing identity for all `M ≥ 1` and `α > 0`. -/
theorem syracuse_primitive_parseval_aliasing5_exact (M : ℕ) (hM : 1 ≤ M) {α : ℝ} (hα : 0 < α) :
    5 * ((16 * (5 : ℝ) ^ (M - 1))⁻¹ *
      ∑ m' ∈ primModes5Pow (M + 1), ‖syracuseDiagLambda5 M m' α‖ ^ 2) =
      cTwoP 5 α * ((2 + qM5 M α - (qM5 M α) ^ 3 - 2 * (qM5 M α) ^ 4) /
        (2 * (1 + qM5 M α + (qM5 M α) ^ 2 + (qM5 M α) ^ 3 + (qM5 M α) ^ 4))) := by
  set z : ℝ := (2 : ℝ) ^ (-α)
  have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα
  set N1 := 4 * 5 ^ M; set N2 := 4 * 5 ^ (M - 1)
  have hN1_eq : N1 = 5 * N2 := by
    have hp : 5 ^ M = 5 * 5 ^ (M - 1) := by
      conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
    omega
  have hprim : primModes5Pow (M + 1) = (Finset.range N1) \ ((Finset.range N2).image (5 * ·)) := by
    ext m'
    simp only [mem_primModes5Pow_iff, Nat.add_sub_cancel, Finset.mem_sdiff, Finset.mem_range,
      Finset.mem_image]
    exact ⟨fun ⟨hlt, hnd⟩ => ⟨hlt, fun ⟨k, _, hk⟩ => hnd ⟨k, hk.symm⟩⟩,
      fun ⟨hlt, hno⟩ => ⟨hlt, fun ⟨k, hk⟩ => hno ⟨k, by omega, hk.symm⟩⟩⟩
  have hsub : (Finset.range N2).image (5 * ·) ⊆ Finset.range N1 := fun m' hm' => by
    rcases Finset.mem_image.mp hm' with ⟨k, hk, rfl⟩
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
  let F : ℕ → ℝ := fun m' => (1 - z) ^ 2 / ‖1 - (z : ℂ) * eZ N1 (m' : ℤ)‖ ^ 2
  have hlam : ∀ m', ‖syracuseDiagLambda5 M m' α‖ ^ 2 = F m' := fun m' => by
    rw [syracuseDiagLambda5_norm_sq M m' hα]; dsimp only [F]; rw [eZ_eq_diag5_exp]
  have hF5 : ∀ k, F (5 * k) = (1 - z) ^ 2 / ‖1 - (z : ℂ) * eZ N2 (k : ℤ)‖ ^ 2 := fun k => by
    dsimp only [F]
    have he : eZ N1 ((5 * k : ℕ) : ℤ) = eZ N2 (k : ℤ) := by
      have := eZ_div_mul N2 5 (by decide) (k : ℤ)
      rw [show N2 * 5 = N1 by omega] at this
      simpa [Nat.cast_mul] using this
    rw [he]
  have hq : qM5 M α = z ^ N2 := qM5_eq_z_pow M α
  have hq5 : z ^ N1 = (qM5 M α) ^ 5 := by rw [hq, hN1_eq, mul_comm, pow_mul]
  have hq_pos : 0 < qM5 M α := by rw [hq]; exact pow_pos hz0 _
  have hq_lt1 : qM5 M α < 1 := by rw [hq]; exact pow_lt_one₀ hz0.le hz1 (by positivity)
  have h1q5 : 1 - (qM5 M α) ^ 5 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hq_pos.le hq_lt1 (by decide))).ne'
  simp_rw [hlam]
  rw [hprim, Finset.sum_sdiff_eq_sub hsub, Finset.sum_image (fun a _ b _ hab => by omega),
    Finset.sum_congr rfl fun k _ => hF5 k,
    poisson_full_sum5 (N := N1) (by positivity) hz0 hz1,
    poisson_full_sum5 (N := N2) (by positivity) hz0 hz1, hq5, ← hq]
  unfold cTwoP
  rw [show (N1 : ℝ) = 5 * (4 * (5 : ℝ) ^ (M - 1)) by push_cast [hN1_eq, N2]; ring,
    show (N2 : ℝ) = 4 * (5 : ℝ) ^ (M - 1) by push_cast [N2]; ring]
  have hd : 0 < 1 + qM5 M α + (qM5 M α) ^ 2 + (qM5 M α) ^ 3 + (qM5 M α) ^ 4 := by positivity
  field_simp [(by positivity : (5 : ℝ) ^ (M - 1) ≠ 0), (by linarith : 1 + z ≠ 0),
    (by linarith : 1 - qM5 M α ≠ 0), h1q5, hd.ne']; ring

/-- Exact negative primitive 5-adic aliasing deficit for all `M ≥ 1` and `α > 0`. -/
theorem syracuse_primitive_aliasing5_negative_bias (M : ℕ) (hM : 1 ≤ M) {α : ℝ} (hα : 0 < α) :
    5 * ((16 * (5 : ℝ) ^ (M - 1))⁻¹ *
      ∑ m' ∈ primModes5Pow (M + 1), ‖syracuseDiagLambda5 M m' α‖ ^ 2) - cTwoP 5 α =
      -cTwoP 5 α * (qM5 M α * (1 + 2 * qM5 M α + 3 * (qM5 M α) ^ 2 + 4 * (qM5 M α) ^ 3) /
        (2 * (1 + qM5 M α + (qM5 M α) ^ 2 + (qM5 M α) ^ 3 + (qM5 M α) ^ 4))) ∧
    5 * ((16 * (5 : ℝ) ^ (M - 1))⁻¹ *
      ∑ m' ∈ primModes5Pow (M + 1), ‖syracuseDiagLambda5 M m' α‖ ^ 2) - cTwoP 5 α < 0 := by
  have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα
  have hc2 : 0 < cTwoP 5 α := div_pos (by linarith) (by linarith)
  have hq : 0 < qM5 M α := by rw [qM5_eq_z_pow]; exact pow_pos hz0 _
  have hd : 0 < 2 * (1 + qM5 M α + (qM5 M α) ^ 2 + (qM5 M α) ^ 3 + (qM5 M α) ^ 4) := by positivity
  have heq : 5 * ((16 * (5 : ℝ) ^ (M - 1))⁻¹ *
      ∑ m' ∈ primModes5Pow (M + 1), ‖syracuseDiagLambda5 M m' α‖ ^ 2) - cTwoP 5 α =
      -cTwoP 5 α * (qM5 M α * (1 + 2 * qM5 M α + 3 * (qM5 M α) ^ 2 + 4 * (qM5 M α) ^ 3) /
        (2 * (1 + qM5 M α + (qM5 M α) ^ 2 + (qM5 M α) ^ 3 + (qM5 M α) ^ 4))) := by
    rw [syracuse_primitive_parseval_aliasing5_exact M hM hα]; field_simp [hd.ne']; ring
  exact ⟨heq, heq ▸ mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc2) (div_pos (by positivity) hd)⟩

/-- Asymptotic convergence of the primitive 5-adic Parseval mean to `C_2(5, α)`. -/
theorem syracuse_primitive_aliasing5_tendsto {α : ℝ} (hα : 0 < α) :
    Tendsto (fun M : ℕ => 5 * ((16 * (5 : ℝ) ^ (M - 1))⁻¹ *
      ∑ m' ∈ primModes5Pow (M + 1), ‖syracuseDiagLambda5 M m' α‖ ^ 2)) atTop (nhds (cTwoP 5 α)) := by
  have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα
  have hq_t : Tendsto (fun M : ℕ => qM5 M α) atTop (nhds 0) := by
    refine squeeze_zero'
      (Eventually.of_forall fun M => by unfold qM5; exact (Real.rpow_pos_of_pos (by norm_num) _).le)
      ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one hz0.le hz1)
    filter_upwards [eventually_ge_atTop 1] with M hM
    rw [qM5_eq_z_pow]; refine pow_le_pow_of_le_one hz0.le hz1.le ?_
    induction M with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; norm_num
      · have := ih (by omega)
        have hp : 5 ^ k = 5 * 5 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        simp only [Nat.add_sub_cancel]; omega
  have hrhs : Tendsto (fun M : ℕ =>
      cTwoP 5 α * ((2 + qM5 M α - (qM5 M α) ^ 3 - 2 * (qM5 M α) ^ 4) /
        (2 * (1 + qM5 M α + (qM5 M α) ^ 2 + (qM5 M α) ^ 3 + (qM5 M α) ^ 4))))
      atTop (nhds (cTwoP 5 α)) := by
    have hnum := (((tendsto_const_nhds (x := (2 : ℝ))).add hq_t).sub (hq_t.pow 3)).sub
      ((hq_t.pow 4).const_mul 2)
    have hden := ((((((tendsto_const_nhds (x := (1 : ℝ))).add hq_t).add (hq_t.pow 2)).add
      (hq_t.pow 3)).add (hq_t.pow 4)).const_mul 2)
    simpa using (hnum.div hden (by norm_num)).const_mul (cTwoP 5 α)
  exact hrhs.congr' (by filter_upwards [eventually_ge_atTop 1] with M hM
                        exact (syracuse_primitive_parseval_aliasing5_exact M hM hα).symm)

/-- Exact diagonal-times-Hadamard factorisation and flat single-character output norm for `p = 5`. -/
theorem syracuse_transfer5_factorisation_and_flat_output
    (M : ℕ) (hM : 2 ≤ M) (c : ℤ) (hc : ¬ ((5 : ℤ) ∣ c)) {α : ℝ} (hα : 0 < α)
    (m : ℕ) (hm : m ∈ primModes5Pow M) :
    (∀ m' ∈ primModes5Pow (M + 1),
      syracuseStepOperatorMatrix5 M c α m' m =
        syracuseDiagLambda5 M m' α * syracuseCouplingG5 M c m' m) ∧
    (∑ m' ∈ primModes5Pow (M + 1), ‖syracuseStepOperatorMatrix5 M c α m' m‖ ^ 2 =
      5 * ((16 * (5 : ℝ) ^ (M - 1))⁻¹ *
        ∑ m' ∈ primModes5Pow (M + 1), ‖syracuseDiagLambda5 M m' α‖ ^ 2)) ∧
    (∑ m' ∈ primModes5Pow (M + 1), ‖syracuseStepOperatorMatrix5 M c α m' m‖ ^ 2 < cTwoP 5 α) := by
  have heq : ∑ m' ∈ primModes5Pow (M + 1), ‖syracuseStepOperatorMatrix5 M c α m' m‖ ^ 2 =
      5 * ((16 * (5 : ℝ) ^ (M - 1))⁻¹ *
        ∑ m' ∈ primModes5Pow (M + 1), ‖syracuseDiagLambda5 M m' α‖ ^ 2) := by
    rw [Finset.sum_congr rfl (fun m' hm' => by
      unfold syracuseStepOperatorMatrix5
      rw [norm_mul, mul_pow,
        (syracuseCouplingG5_complex_hadamard_flatness M hM c hc m hm m' hm').2, mul_comm]),
      ← Finset.mul_sum]
    have hpow : (5 : ℝ) ^ (M - 1) = 5 * (5 : ℝ) ^ (M - 2) := by
      conv_lhs => rw [show M - 1 = (M - 2) + 1 by omega, pow_succ']
    field_simp [hpow, (by positivity : (5 : ℝ) ^ (M - 2) ≠ 0)]; rw [hpow]; ring
  exact ⟨fun _ _ => rfl, heq,
    heq ▸ by linarith [(syracuse_primitive_aliasing5_negative_bias M (by omega) hα).2]⟩

/-! ## Section 4: 20-Mode Quarter-Circle Average & Toeplitz Domination -/

private lemma norm_z4_exp (θ₀ : ℝ) {z : ℝ} (hz0 : 0 < z) (s : ℝ) :
    ‖(z ^ 4 : ℂ) * Complex.exp ((s : ℂ) * Complex.I * θ₀)‖ = z ^ 4 := by
  rw [norm_mul, show (s : ℂ) * Complex.I * θ₀ = ((s * θ₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, show (z : ℂ) ^ 4 = ((z ^ 4 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
private lemma conj_z4_exp (θ₀ z : ℝ) :
    starRingEnd ℂ ((z ^ 4 : ℂ) * Complex.exp (4 * Complex.I * θ₀)) =
      (z ^ 4 : ℂ) * Complex.exp (-4 * Complex.I * θ₀) := by
  rw [map_mul, map_pow, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2; rw [map_mul, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]; ring
private lemma mul_z4_exp (θ₀ z : ℝ) :
    ((z ^ 4 : ℂ) * Complex.exp (4 * Complex.I * θ₀)) *
      ((z ^ 4 : ℂ) * Complex.exp (-4 * Complex.I * θ₀)) = (z : ℂ) ^ 8 := by
  calc (z : ℂ) ^ 4 * Complex.exp (4 * Complex.I * θ₀) *
        ((z : ℂ) ^ 4 * Complex.exp (-4 * Complex.I * θ₀))
      = (z : ℂ) ^ 8 * (Complex.exp (4 * Complex.I * θ₀) * Complex.exp (-4 * Complex.I * θ₀)) := by ring
    _ = (z : ℂ) ^ 8 := by rw [← Complex.exp_add]; simp

/-- Exact 4-point quarter-circle average over `j ∈ Fin 4` equals `cosetAvg5 θ₀ z r`. -/
theorem coset20_avg_a_r_eq (M m0 r : ℕ) (hM : 2 ≤ M) {α : ℝ} (hα : 0 < α) :
    let z : ℝ := (2 : ℝ) ^ (-α)
    let θ₀ : ℝ := Real.pi * (m0 : ℝ) / ((2 * 5 ^ M : ℕ) : ℝ)
    (1 / 4 : ℝ) * ∑ j : Fin 4,
      ‖syracuseDiagLambda5 M ((m0 + 4 * r * 5 ^ (M - 1) + j.1 * 5 ^ M) % (4 * 5 ^ M)) α‖ ^ 2 =
      cosetAvg5 θ₀ z r := by
  dsimp only
  set z : ℝ := (2 : ℝ) ^ (-α)
  have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα
  set θ₀ : ℝ := Real.pi * (m0 : ℝ) / ((2 * 5 ^ M : ℕ) : ℝ)
  set u₀ : ℂ := Complex.exp (Complex.I * ((θ₀ + 2 * Real.pi * (r : ℝ) / 5 : ℝ) : ℂ))
  have h5p : (5 : ℂ) ^ M = 5 * (5 : ℂ) ^ (M - 1) := by exact_mod_cast pow5_M_eq M hM
  have h5ne : (5 : ℂ) ^ (M - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hu_mod : ∀ j : ℕ,
      Complex.exp (Real.pi * Complex.I *
          (((m0 + 4 * r * 5 ^ (M - 1) + j * 5 ^ M) % (4 * 5 ^ M) : ℕ) : ℂ) /
          ((2 * 5 ^ M : ℕ) : ℂ)) = u₀ * eZ 4 (j : ℤ) := fun j => by
    rw [← eZ_eq_diag5_exp,
      eZ_modEq (by positivity : 0 < 4 * 5 ^ M)
        (Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ (4 * 5 ^ M))),
      eZ_eq_diag5_exp]
    dsimp only [u₀, eZ]; rw [← Complex.exp_add]; congr 1
    dsimp [θ₀]; push_cast; rw [h5p]; field_simp [h5ne]; ring
  have hx_norm : ‖(z : ℂ) * u₀‖ = z := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz0,
      norm_exp_I_mul_real, mul_one]
  have hx4 : ((z : ℂ) * u₀) ^ 4 = ((z ^ 4 : ℂ) * Complex.exp (4 * Complex.I * θ₀)) * omega5 ^ (4 * r) := by
    rw [mul_pow, mul_assoc]; congr 1
    dsimp only [u₀]; rw [← Complex.exp_nat_mul, omega5_pow_eq_eZ]
    unfold eZ; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hshift := poisson_full_sum_shift (N := 4) (by decide) (x := (z : ℂ) * u₀) (by rwa [hx_norm])
  have hx4_norm : ‖((z : ℂ) * u₀) ^ 4‖ = z ^ 4 := by rw [norm_pow, hx_norm]
  rw [hx_norm, hx4_norm, hx4] at hshift
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    ‖syracuseDiagLambda5 M ((m0 + 4 * r * 5 ^ (M - 1) + j * 5 ^ M) % (4 * 5 ^ M)) α‖ ^ 2) 4]
  simp_rw [syracuseDiagLambda5_norm_sq M _ hα, hu_mod]
  unfold cosetAvg5; dsimp only
  calc (1 / 4 : ℝ) * ∑ j ∈ Finset.range 4, (1 - z) ^ 2 / ‖1 - (z : ℂ) * (u₀ * eZ 4 (j : ℤ))‖ ^ 2
      = (1 / 4 : ℝ) * (((1 - z) / (1 + z)) *
          ∑ j ∈ Finset.range 4, (1 - z ^ 2) / ‖1 - ((z : ℂ) * u₀) * eZ 4 (j : ℤ)‖ ^ 2) := by
        refine congrArg ((1 / 4 : ℝ) * ·) ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc]; field_simp [(by linarith : 1 + z ≠ 0)]; ring
    _ = ((1 - z) / (1 + z)) * ((1 - z ^ 8) /
          ‖1 - (z : ℂ) ^ 4 * Complex.exp (4 * Complex.I * θ₀) * omega5 ^ (4 * r)‖ ^ 2) := by
        rw [hshift]; ring

lemma toeplitzCoeff5_dft_eq (θ₀ : ℝ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (d : ℕ) (hd : d < 5) :
    (1 / 5 : ℂ) * ∑ r ∈ Finset.range 5,
      ((cosetAvg5 θ₀ z r : ℝ) : ℂ) * omega5 ^ ((4 * (5 - d) * r) % 5) =
      toeplitzCoeff5 θ₀ z d := by
  generalize hv_def : (z ^ 4 : ℂ) * Complex.exp (4 * Complex.I * θ₀) = v
  generalize hvb_def : (z ^ 4 : ℂ) * Complex.exp (-4 * Complex.I * θ₀) = vb
  have hvb : starRingEnd ℂ v = vb := by rw [← hv_def, ← hvb_def]; exact conj_z4_exp θ₀ z
  have hv_n : ‖v‖ = z ^ 4 := by rw [← hv_def]; exact norm_z4_exp θ₀ hz0 4
  have hvvb : v * vb = (z : ℂ) ^ 8 := by rw [← hv_def, ← hvb_def]; exact mul_z4_exp θ₀ z
  have hv_lt : ‖v‖ < 1 := by rw [hv_n]; exact pow_lt_one₀ hz0.le hz1 (by decide)
  have h1v5 := ne_one_sub_lt_one (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg v) hv_lt (by decide) : ‖v ^ 5‖ < 1)
  have h1vb5 := ne_one_sub_lt_one (by
    rw [← hvb, ← map_pow, Complex.norm_conj, norm_pow]
    exact pow_lt_one₀ (norm_nonneg v) hv_lt (by decide) : ‖vb ^ 5‖ < 1)
  have hnsq5 : ((‖1 - v ^ 5‖ ^ 2 : ℝ) : ℂ) = (1 - v ^ 5) * (1 - vb ^ 5) := by
    rw [c_norm_sq_eq, map_sub, map_one, map_pow, hvb, mul_comm]
  have hrot : ∀ r : ℕ, omega5 ^ ((4 * (5 - d) * r) % 5) = eZ 5 ((d : ℤ) * r) := fun r => by
    rw [← omega5_pow_mod, omega5_pow_eq_eZ]
    refine eZ_modEq (by decide : 0 < 5) (Int.modEq_iff_dvd.mpr ⟨((d : ℤ) - 4) * r, ?_⟩)
    push_cast [Nat.cast_sub hd.le]; ring
  have hrot' : ∀ r : ℕ, omega5 ^ (4 * r) = eZ 5 (-(r : ℤ)) := fun r => by
    rw [omega5_pow_eq_eZ]
    exact eZ_modEq (by decide : 0 < 5) (Int.modEq_iff_dvd.mpr ⟨-r, by push_cast; ring⟩)
  have hterm : ∀ r ∈ Finset.range 5,
      ((((1 - z ^ 8) / ‖1 - v * omega5 ^ (4 * r)‖ ^ 2 : ℝ) : ℂ)) * omega5 ^ ((4 * (5 - d) * r) % 5) =
        eZ 5 ((d : ℤ) * r) +
        (vb * eZ 5 (r : ℤ) / (1 - vb * eZ 5 (r : ℤ))) * eZ 5 ((d : ℤ) * r) +
        (v * eZ 5 (-(r : ℤ)) / (1 - v * eZ 5 (-(r : ℤ)))) * eZ 5 ((d : ℤ) * r) := fun r _ => by
    have hxn : ‖v * omega5 ^ (4 * r)‖ = z ^ 4 := by rw [norm_mul, hv_n, omega5_pow_norm, mul_one]
    have hp := poisson_partial_frac_c (x := v * omega5 ^ (4 * r))
      (by rw [hxn]; exact pow_lt_one₀ hz0.le hz1 (by decide))
    rw [hxn, show (z ^ 4) ^ 2 = z ^ 8 by ring, hrot' r, map_mul, hvb, eZ_conj, neg_neg] at hp
    rw [hrot' r, hrot r, hp]; ring
  have hsum_neg : ∑ r ∈ Finset.range 5,
      (v * eZ 5 (-(r : ℤ)) / (1 - v * eZ 5 (-(r : ℤ)))) * eZ 5 ((d : ℤ) * r) =
      (5 : ℂ) * v ^ (if d = 0 then 5 else d) / (1 - v ^ 5) := by
    have hsh := finite_geom_frac_shift (N := 5) (by decide) hv_lt d hd
    have hnb : ∑ r ∈ Finset.range 5,
        (v * eZ 5 (r : ℤ) / (1 - v * eZ 5 (r : ℤ))) * eZ 5 (-((d : ℤ) * r)) =
        ∑ r ∈ Finset.range 5,
          (v * eZ 5 (-(r : ℤ)) / (1 - v * eZ 5 (-(r : ℤ)))) * eZ 5 ((d : ℤ) * r) :=
      Finset.sum_nbij (fun r => (5 - r) % 5)
        (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
        (fun a ha b hb h => by
          have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; dsimp at h; omega)
        (fun y hy => ⟨(5 - y) % 5, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (by decide))),
          by have := Finset.mem_range.mp hy; dsimp; omega⟩)
        (fun r hr => by
          have hr' := Finset.mem_range.mp hr
          have hc : (((5 - r) % 5 : ℕ) : ℤ) ≡ -(r : ℤ) [ZMOD 5] := by
            interval_cases r <;> rw [Int.ModEq] <;> norm_num
          have h1 : eZ 5 (-(((5 - r) % 5 : ℕ) : ℤ)) = eZ 5 (r : ℤ) :=
            eZ_modEq (by decide : 0 < 5) (by simpa using hc.neg)
          have h2 : eZ 5 ((d : ℤ) * (((5 - r) % 5 : ℕ) : ℤ)) = eZ 5 (-((d : ℤ) * r)) :=
            eZ_modEq (by decide : 0 < 5) (by simpa using hc.mul_left (d : ℤ))
          rw [h1, h2])
    exact hnb.symm.trans hsh
  have hsum_pos : ∑ r ∈ Finset.range 5,
      (vb * eZ 5 (r : ℤ) / (1 - vb * eZ 5 (r : ℤ))) * eZ 5 ((d : ℤ) * r) =
      (5 : ℂ) * vb ^ (if d = 0 then 5 else 5 - d) / (1 - vb ^ 5) := by
    set m : ℕ := if d = 0 then 0 else 5 - d
    have hm : m < 5 := by dsimp [m]; split_ifs <;> omega
    have hsh := finite_geom_frac_shift (N := 5) (by decide)
      (by rwa [← hvb, Complex.norm_conj] : ‖vb‖ < 1) m hm
    have hmeq : ∀ r : ℕ, eZ 5 ((d : ℤ) * r) = eZ 5 (-((m : ℤ) * r)) := fun r =>
      eZ_modEq (by decide : 0 < 5) (by
        dsimp [m]; split_ifs with h0
        · subst h0; simp
        · refine Int.modEq_iff_dvd.mpr ⟨-r, ?_⟩; push_cast [Nat.cast_sub hd.le]; ring)
    simp_rw [hmeq]; rw [hsh, show (if m = 0 then 5 else m) = if d = 0 then 5 else 5 - d by
      dsimp [m]; split_ifs <;> omega]; norm_num
  have hscale : (1 / 5 : ℂ) * ∑ r ∈ Finset.range 5,
      ((cosetAvg5 θ₀ z r : ℝ) : ℂ) * omega5 ^ ((4 * (5 - d) * r) % 5) =
      (((1 - z) / (1 + z) : ℝ) : ℂ) * ((1 / 5 : ℂ) * ∑ r ∈ Finset.range 5,
        ((((1 - z ^ 8) / ‖1 - v * omega5 ^ (4 * r)‖ ^ 2 : ℝ) : ℂ)) *
          omega5 ^ ((4 * (5 - d) * r) % 5)) := by
    unfold cosetAvg5; dsimp only; rw [hv_def]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by push_cast; ring
  have hconst : ∑ r ∈ Finset.range 5, eZ 5 ((d : ℤ) * r) = if d = 0 then 5 else 0 := by
    rw [eZ_geom_sum (by decide : 0 < 5) (d : ℤ)]
    by_cases h0 : d = 0
    · subst h0; simp
    · simp [h0, show ¬ ((5 : ℤ) ∣ (d : ℤ)) from fun h => by
        have := Int.le_of_dvd (by omega : (0 : ℤ) < d) h; omega]
  rw [hscale, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    hconst, hsum_pos, hsum_neg]
  unfold toeplitzCoeff5; dsimp only
  rw [hv_def, hvb_def, Nat.mod_eq_of_lt hd]
  have h1z_c : (((1 - z) / (1 + z) / ‖1 - v ^ 5‖ ^ 2 : ℝ) : ℂ) =
      (((1 - z) / (1 + z) : ℝ) : ℂ) / ((1 - v ^ 5) * (1 - vb ^ 5)) := by
    rw [Complex.ofReal_div, hnsq5]
  by_cases h0 : d = 0
  · subst h0; simp only [↓reduceIte, h1z_c]
    have hcore : (1 / 5 : ℂ) * (5 + 5 * vb ^ 5 / (1 - vb ^ 5) + 5 * v ^ 5 / (1 - v ^ 5)) =
        (1 - (z : ℂ) ^ 40) / ((1 - v ^ 5) * (1 - vb ^ 5)) := by
      field_simp [h1v5, h1vb5]
      have hvvb5 : v ^ 5 * vb ^ 5 = (z : ℂ) ^ 40 := by
        rw [show v ^ 5 * vb ^ 5 = (v * vb) ^ 5 by ring, hvvb]; ring
      linear_combination -hvvb5
    rw [hcore]; ring
  · simp only [h0, ↓reduceIte, h1z_c]
    have hcore : (1 / 5 : ℂ) * (0 + 5 * vb ^ (5 - d) / (1 - vb ^ 5) + 5 * v ^ d / (1 - v ^ 5)) =
        (v ^ d * (1 - (z : ℂ) ^ (8 * (5 - d))) + vb ^ (5 - d) * (1 - (z : ℂ) ^ (8 * d))) /
          ((1 - v ^ 5) * (1 - vb ^ 5)) := by
      field_simp [h1v5, h1vb5]
      have ha : v ^ d * vb ^ 5 = (z : ℂ) ^ (8 * d) * vb ^ (5 - d) := by
        rw [show vb ^ 5 = vb ^ d * vb ^ (5 - d) by rw [← pow_add]; congr 1; omega,
          show v ^ d * (vb ^ d * vb ^ (5 - d)) = (v * vb) ^ d * vb ^ (5 - d) by ring, hvvb, ← pow_mul]
      have hb : vb ^ (5 - d) * v ^ 5 = (z : ℂ) ^ (8 * (5 - d)) * v ^ d := by
        rw [show v ^ 5 = v ^ (5 - d) * v ^ d by rw [← pow_add]; congr 1; omega,
          show vb ^ (5 - d) * (v ^ (5 - d) * v ^ d) = (v * vb) ^ (5 - d) * v ^ d by ring, hvvb, ← pow_mul]
      linear_combination -5 * ha - 5 * hb
    rw [hcore]; ring

/-- Real positivity and closed form of `toeplitzCoeff5 0 z d` for `0 < z < 1`. -/
lemma toeplitzCoeff5_zero_eq {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (d : ℕ) :
    toeplitzCoeff5 0 z d =
      ((((1 - z) / (1 + z)) *
        (if d % 5 = 0 then (1 + z ^ 20) else z ^ (4 * (d % 5)) + z ^ (4 * (5 - d % 5))) /
        (1 - z ^ 20) : ℝ) : ℂ) := by
  have h1z20 : 0 < 1 - z ^ 20 := sub_pos.mpr (pow_lt_one₀ hz0.le hz1 (by decide))
  have h1z : 0 < 1 + z := by linarith
  unfold toeplitzCoeff5; dsimp only
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  have hnsq : ‖(1 : ℂ) - ((z : ℂ) ^ 4) ^ 5‖ ^ 2 = (1 - z ^ 20) ^ 2 := by
    rw [show (1 : ℂ) - ((z : ℂ) ^ 4) ^ 5 = ((1 - z ^ 20 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1z20]
  rw [hnsq]
  by_cases h0 : d % 5 = 0
  · simp only [h0, ↓reduceIte]; push_cast
    rw [show (1 : ℂ) - (z : ℂ) ^ 40 = (1 - (z : ℂ) ^ 20) * (1 + (z : ℂ) ^ 20) by ring]
    field_simp [h1z.ne', h1z20.ne']
  · simp only [h0, ↓reduceIte]; set k := d % 5
    have hk_lt : k < 5 := Nat.mod_lt d (by decide)
    have hnum : ((z : ℂ) ^ 4) ^ k * (1 - (z : ℂ) ^ (8 * (5 - k))) +
        ((z : ℂ) ^ 4) ^ (5 - k) * (1 - (z : ℂ) ^ (8 * k)) =
        ((z : ℂ) ^ (4 * k) + (z : ℂ) ^ (4 * (5 - k))) * (1 - (z : ℂ) ^ 20) := by
      rw [← pow_mul, ← pow_mul]
      have ha : (z : ℂ) ^ (4 * k) * (z : ℂ) ^ (8 * (5 - k)) = (z : ℂ) ^ (4 * (5 - k)) * (z : ℂ) ^ 20 := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hb : (z : ℂ) ^ (4 * (5 - k)) * (z : ℂ) ^ (8 * k) = (z : ℂ) ^ (4 * k) * (z : ℂ) ^ 20 := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      linear_combination -ha - hb
    rw [hnum]; push_cast; field_simp [h1z.ne', h1z20.ne']

/-- Exact Toeplitz entry domination `|c_d(θ₀, z)| ≤ c_d(0, z)` for all `θ₀ ∈ ℝ`, `z ∈ (0, 1)`, `d : ℕ`. -/
theorem coset20_toeplitz_entry_abs_le_zero (θ₀ : ℝ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (d : ℕ) :
    ‖toeplitzCoeff5 θ₀ z d‖ ≤ (toeplitzCoeff5 0 z d).re ∧
      0 < (toeplitzCoeff5 0 z d).re ∧
      toeplitzCoeff5 0 z d = (((toeplitzCoeff5 0 z d).re : ℝ) : ℂ) := by
  have h0eq := toeplitzCoeff5_zero_eq hz0 hz1 d
  have h1z20 : 0 < 1 - z ^ 20 := sub_pos.mpr (pow_lt_one₀ hz0.le hz1 (by decide))
  have h1z_pos : 0 < (1 - z) / (1 + z) := div_pos (sub_pos.mpr hz1) (by linarith)
  have hre_pos : 0 < (toeplitzCoeff5 0 z d).re := by
    rw [h0eq, Complex.ofReal_re]; split_ifs <;> positivity
  refine ⟨?_, hre_pos, by rw [h0eq, Complex.ofReal_re]⟩
  generalize hv_def : (z ^ 4 : ℂ) * Complex.exp (4 * Complex.I * θ₀) = v
  generalize hvb_def : (z ^ 4 : ℂ) * Complex.exp (-4 * Complex.I * θ₀) = vb
  have hcv : starRingEnd ℂ v = vb := by rw [← hv_def, ← hvb_def]; exact conj_z4_exp θ₀ z
  have hv_n : ‖v‖ = z ^ 4 := by rw [← hv_def]; exact norm_z4_exp θ₀ hz0 4
  have hvb_n : ‖vb‖ = z ^ 4 := by rw [← hcv, Complex.norm_conj, hv_n]
  have hvvb : v * vb = (z : ℂ) ^ 8 := by rw [← hv_def, ← hvb_def]; exact mul_z4_exp θ₀ z
  have hden_ge : 1 - z ^ 20 ≤ ‖1 - v ^ 5‖ := by
    have := norm_sub_norm_le (1 : ℂ) (v ^ 5); rw [norm_one, norm_pow, hv_n] at this
    linarith [show (z ^ 4) ^ 5 = z ^ 20 by ring]
  have hden_pos : 0 < ‖1 - v ^ 5‖ := lt_of_lt_of_le h1z20 hden_ge
  have hden_vb : ‖1 - vb ^ 5‖ = ‖1 - v ^ 5‖ := by
    rw [show 1 - vb ^ 5 = starRingEnd ℂ (1 - v ^ 5) by rw [map_sub, map_one, map_pow, hcv],
      Complex.norm_conj]
  rw [h0eq, Complex.ofReal_re]; unfold toeplitzCoeff5; dsimp only
  rw [hv_def, hvb_def]
  have hpref_n : ‖(((1 - z) / (1 + z) / ‖1 - v ^ 5‖ ^ 2 : ℝ) : ℂ)‖ =
      ((1 - z) / (1 + z)) / ‖1 - v ^ 5‖ ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos h1z_pos (pow_pos hden_pos 2))]
  by_cases h0 : d % 5 = 0
  · simp only [h0, ↓reduceIte, norm_mul, hpref_n]
    have h1z40 : 0 < 1 - z ^ 40 := sub_pos.mpr (pow_lt_one₀ hz0.le hz1 (by decide))
    rw [show (1 : ℂ) - (z : ℂ) ^ 40 = ((1 - z ^ 40 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1z40,
      show 1 - z ^ 40 = (1 - z ^ 20) * (1 + z ^ 20) by ring]
    have hsq : (1 - z ^ 20) ^ 2 ≤ ‖1 - v ^ 5‖ ^ 2 :=
      sq_le_sq' (by linarith : -‖1 - v ^ 5‖ ≤ 1 - z ^ 20) hden_ge
    calc ((1 - z) / (1 + z)) / ‖1 - v ^ 5‖ ^ 2 * ((1 - z ^ 20) * (1 + z ^ 20))
        = ((1 - z) / (1 + z)) * (1 + z ^ 20) * ((1 - z ^ 20) / ‖1 - v ^ 5‖ ^ 2) := by ring
      _ ≤ ((1 - z) / (1 + z)) * (1 + z ^ 20) * (1 / (1 - z ^ 20)) :=
          mul_le_mul_of_nonneg_left (by rw [div_le_div_iff₀ (pow_pos hden_pos 2) h1z20]; nlinarith)
            (by positivity)
      _ = ((1 - z) / (1 + z)) * (1 + z ^ 20) / (1 - z ^ 20) := by ring
  · simp only [h0, ↓reduceIte]; set k := d % 5
    have hk_lt : k < 5 := Nat.mod_lt d (by decide)
    have hcancel : v ^ k * (1 - (z : ℂ) ^ (8 * (5 - k))) + vb ^ (5 - k) * (1 - (z : ℂ) ^ (8 * k)) =
        v ^ k * (1 - vb ^ 5) + vb ^ (5 - k) * (1 - v ^ 5) := by
      have ha : v ^ k * vb ^ 5 = (z : ℂ) ^ (8 * k) * vb ^ (5 - k) := by
        rw [show vb ^ 5 = vb ^ k * vb ^ (5 - k) by rw [← pow_add]; congr 1; omega,
          show v ^ k * (vb ^ k * vb ^ (5 - k)) = (v * vb) ^ k * vb ^ (5 - k) by ring, hvvb, ← pow_mul]
      have hb : vb ^ (5 - k) * v ^ 5 = (z : ℂ) ^ (8 * (5 - k)) * v ^ k := by
        rw [show v ^ 5 = v ^ (5 - k) * v ^ k by rw [← pow_add]; congr 1; omega,
          show vb ^ (5 - k) * (v ^ (5 - k) * v ^ k) = (v * vb) ^ (5 - k) * v ^ k by ring, hvvb, ← pow_mul]
      linear_combination ha + hb
    rw [hcancel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos h1z_pos (pow_pos hden_pos 2))]
    have htri : ‖v ^ k * (1 - vb ^ 5) + vb ^ (5 - k) * (1 - v ^ 5)‖ ≤
        (z ^ (4 * k) + z ^ (4 * (5 - k))) * ‖1 - v ^ 5‖ :=
      (norm_add_le _ _).trans <| by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, hv_n, hvb_n, hden_vb, ← pow_mul, ← pow_mul]; ring_nf; rfl
    calc ((1 - z) / (1 + z)) / ‖1 - v ^ 5‖ ^ 2 * ‖v ^ k * (1 - vb ^ 5) + vb ^ (5 - k) * (1 - v ^ 5)‖
        ≤ ((1 - z) / (1 + z)) / ‖1 - v ^ 5‖ ^ 2 *
            ((z ^ (4 * k) + z ^ (4 * (5 - k))) * ‖1 - v ^ 5‖) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = ((1 - z) / (1 + z)) * (z ^ (4 * k) + z ^ (4 * (5 - k))) / ‖1 - v ^ 5‖ := by
          field_simp [hden_pos.ne']
      _ ≤ ((1 - z) / (1 + z)) * (z ^ (4 * k) + z ^ (4 * (5 - k))) / (1 - z ^ 20) :=
          div_le_div_of_nonneg_left (by positivity) h1z20 hden_ge

/-! ## Section 5: Universal Bounds on `σ_+^{(5)}(α)` and `p5_twin` Ordering -/

/-- Universal strict bounds `1 < (σ_+^{(5)}(α))^2 < 5` for all `α > 0`. -/
lemma syracuse_sigma_plus5_sq_strict_bounds {α : ℝ} (hα : 0 < α) :
    1 < sigmaPlus5Sq α ∧ sigmaPlus5Sq α < 5 := by
  set z : ℝ := (2 : ℝ) ^ (-α); have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα
  set s0 : ℝ := 1 + z ^ 20; set s1 : ℝ := z ^ 4 + z ^ 16; set s2 : ℝ := z ^ 8 + z ^ 12
  have ⟨hs1_pos, hs2_pos⟩ : 0 < s1 ∧ 0 < s2 := ⟨by positivity, by positivity⟩
  have ⟨h1z, h1z20⟩ : 0 < 1 + z ∧ 0 < 1 - z ^ 20 := ⟨by linarith, sub_pos.mpr (pow_lt_one₀ hz0.le hz1 (by decide))⟩
  set rad : ℝ := Real.sqrt (((s1 - s2) / 2) ^ 2 + (s1 + s2) ^ 2)
  have hsp : sigmaPlus5Sq α = 5 * ((1 - z) / (1 + z)) * ((2 * s0 + s1 + s2) / 2 + rad) / (1 - z ^ 20) := rfl
  refine ⟨?_, ?_⟩
  · rw [hsp, lt_div_iff₀ h1z20]
    have hrad_ge : s1 + s2 ≤ rad :=
      (Real.sqrt_sq (by linarith : 0 ≤ s1 + s2)).symm.le.trans
        (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((s1 - s2) / 2)]))
    have hpoly : 5 * (1 - z) * (2 * s0 + 3 * s1 + 3 * s2) - 2 * (1 + z) * (1 - z ^ 20) =
        (1 - z) ^ 3 * (8 * z ^ 18 + 12 * z ^ 17 + 12 * z ^ 16 + 8 * z ^ 15 +
          15 * z ^ 14 + 18 * z ^ 13 + 17 * z ^ 12 + 12 * z ^ 11 + 18 * z ^ 10 +
          20 * z ^ 9 + 18 * z ^ 8 + 12 * z ^ 7 + 17 * z ^ 6 + 18 * z ^ 5 +
          15 * z ^ 4 + 8 * z ^ 3 + 12 * z ^ 2 + 12 * z + 8) := by
      dsimp [s0, s1, s2]; ring
    have hpos_p18 : 0 < 8 * z ^ 18 + 12 * z ^ 17 + 12 * z ^ 16 + 8 * z ^ 15 +
          15 * z ^ 14 + 18 * z ^ 13 + 17 * z ^ 12 + 12 * z ^ 11 + 18 * z ^ 10 +
          20 * z ^ 9 + 18 * z ^ 8 + 12 * z ^ 7 + 17 * z ^ 6 + 18 * z ^ 5 +
          15 * z ^ 4 + 8 * z ^ 3 + 12 * z ^ 2 + 12 * z + 8 := by positivity
    have hgt : 2 * (1 + z) * (1 - z ^ 20) < 5 * (1 - z) * (2 * s0 + 3 * s1 + 3 * s2) := by
      have hp := mul_pos (pow_pos (sub_pos.mpr hz1) 3) hpos_p18
      linarith [hpoly]
    have hstep1 : (1 - z ^ 20) < 5 * ((1 - z) / (1 + z)) * (s0 + 3 / 2 * (s1 + s2)) := by
      rw [show 5 * ((1 - z) / (1 + z)) * (s0 + 3 / 2 * (s1 + s2)) =
        5 * (1 - z) * (2 * s0 + 3 * s1 + 3 * s2) / (2 * (1 + z)) by field_simp [h1z.ne']; ring,
        lt_div_iff₀ (by positivity)]; linarith
    have hstep2 : s0 + 3 / 2 * (s1 + s2) ≤ (2 * s0 + s1 + s2) / 2 + rad := by linarith
    nlinarith [div_pos (sub_pos.mpr hz1) h1z]
  · rw [hsp, div_lt_iff₀ h1z20]
    have hrad_lt : rad < 3 / 2 * (s1 + s2) :=
      (Real.sqrt_lt_sqrt (by positivity) (by nlinarith)).trans_eq
        (Real.sqrt_sq (by linarith : 0 ≤ 3 / 2 * (s1 + s2)))
    have hrow : ((1 - z) / (1 + z)) * (s0 + 2 * s1 + 2 * s2) < 1 - z ^ 20 := by
      have hid1 : s0 + 2 * s1 + 2 * s2 = (1 + z ^ 4) * (1 + z ^ 4 + z ^ 8 + z ^ 12 + z ^ 16) := by
        dsimp [s0, s1, s2]; ring
      have hid2 : 1 - z ^ 20 = (1 - z ^ 4) * (1 + z ^ 4 + z ^ 8 + z ^ 12 + z ^ 16) := by ring
      rw [hid1, hid2, show ((1 - z) / (1 + z)) * ((1 + z ^ 4) * (1 + z ^ 4 + z ^ 8 + z ^ 12 + z ^ 16)) =
        ((1 - z) * (1 + z ^ 4) / (1 + z)) * (1 + z ^ 4 + z ^ 8 + z ^ 12 + z ^ 16) by ring]
      refine mul_lt_mul_of_pos_right ?_ (by positivity)
      rw [div_lt_iff₀ h1z]
      have hdiff : (1 - z ^ 4) * (1 + z) - (1 - z) * (1 + z ^ 4) = 2 * z * (1 - z ^ 3) := by ring
      have hz3 : z ^ 3 < 1 := pow_lt_one₀ hz0.le hz1 (by decide)
      nlinarith
    nlinarith [div_pos (sub_pos.mpr hz1) h1z]

/-- Universal strict bounds `1 < σ_+^{(5)}(α) < √5` for all `α > 0`. -/
theorem syracuse_sigma_plus5_strict_bounds {α : ℝ} (hα : 0 < α) :
    1 < sigmaPlus5 α ∧ sigmaPlus5 α < Real.sqrt 5 := by
  have ⟨h1, h5⟩ := syracuse_sigma_plus5_sq_strict_bounds hα
  exact ⟨by unfold sigmaPlus5; rw [show (1 : ℝ) = Real.sqrt 1 by simp]
            exact Real.sqrt_lt_sqrt (by norm_num) h1,
    by unfold sigmaPlus5; exact Real.sqrt_lt_sqrt (by linarith) h5⟩

/-- Exact `p5_twin` chain: `1 < C_2(5, s_*(5)) < (σ_+^{(5)}(s_*(5)))^2 < 5`. -/
theorem p5_twin_c2_lt_sigma_plus5_sq_lt_five :
    1 < cTwoP 5 (twinRootS 5) ∧
    cTwoP 5 (twinRootS 5) < sigmaPlus5Sq (twinRootS 5) ∧
    sigmaPlus5Sq (twinRootS 5) < 5 := by
  have hs : 0 < twinRootS 5 := (twinRoot_spec (p := 5) (by decide)).1
  set z : ℝ := (2 : ℝ) ^ (-twinRootS 5)
  have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hs
  have h1 : 1 < cTwoP 5 (twinRootS 5) := by
    have hgt := p5_c2_twin_gt_one
    unfold cTwoConst at hgt; unfold cTwoP; unfold twinWeightW at hgt
    simpa [Nat.cast_ofNat] using hgt
  have h2 : cTwoP 5 (twinRootS 5) < sigmaPlus5Sq (twinRootS 5) := by
    unfold cTwoP sigmaPlus5Sq; dsimp only
    have h1z20 : 0 < 1 - z ^ 20 := sub_pos.mpr (pow_lt_one₀ hz0.le hz1 (by decide))
    have hfac : 0 < 5 * ((1 - z) / (1 + z)) :=
      mul_pos (by norm_num) (div_pos (sub_pos.mpr hz1) (by linarith))
    have hnum_gt : 1 - z ^ 20 <
        (2 * (1 + z ^ 20) + (z ^ 4 + z ^ 16) + (z ^ 8 + z ^ 12)) / 2 +
          Real.sqrt ((((z ^ 4 + z ^ 16) - (z ^ 8 + z ^ 12)) / 2) ^ 2 +
            ((z ^ 4 + z ^ 16) + (z ^ 8 + z ^ 12)) ^ 2) := by
      have hsq := Real.sqrt_nonneg ((((z ^ 4 + z ^ 16) - (z ^ 8 + z ^ 12)) / 2) ^ 2 +
        ((z ^ 4 + z ^ 16) + (z ^ 8 + z ^ 12)) ^ 2)
      linarith [show 0 < z ^ 20 by positivity, show 0 < z ^ 4 + z ^ 16 + (z ^ 8 + z ^ 12) by positivity]
    rw [show 5 * (1 - z) / (1 + z) = 5 * ((1 - z) / (1 + z)) by ring, lt_div_iff₀ h1z20]
    exact mul_lt_mul_of_pos_left hnum_gt hfac
  exact ⟨h1, h2, (syracuse_sigma_plus5_sq_strict_bounds hs).2⟩

end CollatzAnalytic

/- APAF Bioinformatics | SyracusePrimitive5AliasingAndCosetBase.lean | Approved | 2026-12-31 -/
