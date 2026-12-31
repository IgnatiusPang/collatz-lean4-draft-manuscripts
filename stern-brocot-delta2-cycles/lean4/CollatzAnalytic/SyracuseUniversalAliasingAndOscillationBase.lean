/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracusePrimitiveCharactersBase
import CollatzAnalytic.SyracusePrimitiveAliasingAndCosetBase
import CollatzAnalytic.SyracusePrimitive5AliasingAndCosetBase
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Universal Odd-Prime Syracuse Aliasing and Fibre Oscillation Base (`SB #758`, Lane 2)

Standalone, zero-axiom foundational module (no dependency on
`SyracuseUniversalCharactersBase`) establishing for every odd prime `p` (and every odd
natural number `p >= 3` for the elementary fibre oscillation bound):
1. `syracuseDiagLambdaP`, `qMP`, and `aliasingFactorP`.
2. Exact primitive Parseval aliasing identity (`syracuse_primitive_parseval_aliasingP_exact`)
   via total-sum minus `p`-multiple-sum and the telescoping identity relating
   `p * (1 + q^p) - (1 + q) * sum_{j < p} q^j` to `sum_{j < p} ((p - 1) - 2*j) * q^j`.
3. Universal positivity and strict negative aliasing bias
   (`syracuse_primitive_aliasingP_negative_bias`) via `j <-> p - 1 - j` pairing.
4. Doubly-exponential convergence to `C_2(p, α)` from strictly below
   (`syracuse_primitive_aliasingP_tendsto`).
5. Exact recovery of `SB #752` (`p = 3`) and `SB #756` (`p = 5`) aliasing factors
   (`aliasingFactorP_three_and_five_eq`).
6. Exact `C_2(p, α) < 1` threshold characterisation and strict decrease in `p`
   (`cTwoP_lt_one_iff_all_odd_prime`).
7. Sharp universal odd-`p` elementary zero-sum fibre oscillation bound with constant
   `p / 2` and explicit sharpness witnesses (`odd_p_elem_fibre_oscillation_exact`),
   plus specialisation to `p = 3` (`1`, `SB #753`) and `p = 5` (`2`, `SB #757`).

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`.
-/

namespace CollatzAnalytic

open Finset Complex Filter Topology
open scoped BigOperators

/-! ## Section 1: Universal Spectral Definitions -/

/-- Diagonal `p`-adic Syracuse transfer multiplier at level `M`, mode `m'`, and exponent `α`. -/
noncomputable def syracuseDiagLambdaP (p M m' : ℕ) (α : ℝ) : ℂ :=
  ((1 - (2 : ℝ) ^ (-α) : ℝ) : ℂ) /
    (1 - (((2 : ℝ) ^ (-α) : ℝ) : ℂ) * eZ ((p - 1) * p ^ (M - 1)) (-(m' : ℤ)))

/-- Primitive `p`-adic aliasing decay factor `q_{M, p}(α) = (2^{-α})^{(p - 1) p^{M - 1}}`. -/
noncomputable def qMP (p M : ℕ) (α : ℝ) : ℝ :=
  ((2 : ℝ) ^ (-α)) ^ ((p - 1) * p ^ (M - 1))

/-- Universal odd-`p` primitive Parseval aliasing factor in `q`. -/
noncomputable def aliasingFactorP (p : ℕ) (q : ℝ) : ℝ :=
  (∑ j ∈ Finset.range p, (((p - 1 : ℕ) : ℝ) - 2 * (j : ℝ)) * q ^ j) /
    (((p - 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range p, q ^ j)

/-! ## Section 2: Private Finite Poisson and Telescoping Helpers (`univAO_`) -/

private lemma univAO_norm_diag_sq (p M m' : ℕ) {α : ℝ} (hα : 0 < α) :
    ‖syracuseDiagLambdaP p M m' α‖ ^ 2 =
      (1 - (2 : ℝ) ^ (-α)) ^ 2 /
        ‖1 - (((2 : ℝ) ^ (-α) : ℝ) : ℂ) *
          eZ ((p - 1) * p ^ (M - 1)) (-(m' : ℤ))‖ ^ 2 := by
  have ⟨_, hz1⟩ := two_rpow_neg_bounds hα
  unfold syracuseDiagLambdaP
  rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]

private lemma univAO_poisson_full_sum_neg {N : ℕ} (hN : 0 < N) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    ∑ k ∈ Finset.range N, (1 - z) ^ 2 / ‖1 - (z : ℂ) * eZ N (-(k : ℤ))‖ ^ 2 =
      (N : ℝ) * ((1 - z) / (1 + z)) * ((1 + z ^ N) / (1 - z ^ N)) := by
  have hzn : ‖(z : ℂ)‖ = z := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz0]
  have hsh := finite_geom_frac_shift hN (x := (z : ℂ)) (by rwa [hzn]) 0 hN
  simp only [Nat.cast_zero, zero_mul, neg_zero, eZ_zero, mul_one, ↓reduceIte] at hsh
  have hsum_pos : ∑ k ∈ Finset.range N,
      (1 - z ^ 2) / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2 =
      (N : ℝ) * ((1 + z ^ N) / (1 - z ^ N)) := by
    have hzN : ‖(z : ℂ) ^ N‖ < 1 := by
      rw [norm_pow, hzn]; exact pow_lt_one₀ hz0.le hz1 hN.ne'
    have h1zN : 1 - z ^ N ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hz0.le hz1 hN.ne')).ne'
    have hc : ∑ k ∈ Finset.range N,
        (((1 - z ^ 2) / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2 : ℝ) : ℂ) =
        (((N : ℝ) * ((1 + z ^ N) / (1 - z ^ N)) : ℝ) : ℂ) := by
      calc ∑ k ∈ Finset.range N, (((1 - z ^ 2) / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2 : ℝ) : ℂ)
          = ∑ k ∈ Finset.range N,
              (1 + (z : ℂ) * eZ N (k : ℤ) / (1 - (z : ℂ) * eZ N (k : ℤ)) +
                starRingEnd ℂ ((z : ℂ) * eZ N (k : ℤ)) /
                  (1 - starRingEnd ℂ ((z : ℂ) * eZ N (k : ℤ)))) :=
            Finset.sum_congr rfl fun k _ => by
              have hk : ‖(z : ℂ) * eZ N (k : ℤ)‖ = z := by
                rw [norm_mul, hzn, norm_eZ_one, mul_one]
              have hp := poisson_partial_frac_c (x := (z : ℂ) * eZ N (k : ℤ)) (by rwa [hk])
              rwa [hk] at hp
        _ = (N : ℂ) + (N : ℂ) * (z : ℂ) ^ N / (1 - (z : ℂ) ^ N) +
              starRingEnd ℂ ((N : ℂ) * (z : ℂ) ^ N / (1 - (z : ℂ) ^ N)) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul, mul_one, hsh, ← hsh, map_sum]
            congr 1; exact Finset.sum_congr rfl fun k _ => by
              simp [map_div₀, map_sub, map_one]
        _ = (((N : ℝ) * ((1 + z ^ N) / (1 - z ^ N)) : ℝ) : ℂ) := by
            simp only [map_div₀, map_sub, map_mul, map_one, map_natCast, map_pow,
              Complex.conj_ofReal]
            push_cast
            have hden : 1 - (z : ℂ) ^ N ≠ 0 := by exact_mod_cast h1zN
            field_simp [hden]; ring
    exact_mod_cast hc
  have hnb : ∑ k ∈ Finset.range N, (1 - z) ^ 2 / ‖1 - (z : ℂ) * eZ N (-(k : ℤ))‖ ^ 2 =
      ∑ k ∈ Finset.range N, (1 - z) ^ 2 / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2 :=
    Finset.sum_nbij (fun k => (N - k) % N)
      (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hN))
      (fun a ha b hb h => by
        have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb
        by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
        · omega
        · subst ha0; simp only [Nat.sub_zero, Nat.mod_self] at h
          rw [Nat.mod_eq_of_lt (by omega : N - b < N)] at h; omega
        · subst hb0; simp only [Nat.sub_zero, Nat.mod_self] at h
          rw [Nat.mod_eq_of_lt (by omega : N - a < N)] at h; omega
        · dsimp only at h
          rw [Nat.mod_eq_of_lt (by omega : N - a < N),
            Nat.mod_eq_of_lt (by omega : N - b < N)] at h; omega)
      (fun y hy => by
        have hy' := Finset.mem_range.mp hy
        refine ⟨(N - y) % N, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hN)), ?_⟩
        by_cases hy0 : y = 0
        · subst hy0; simp
        · dsimp only; rw [Nat.mod_eq_of_lt (by omega : N - y < N),
            Nat.mod_eq_of_lt (by omega : N - (N - y) < N)]; omega)
      (fun k hk => by
        have hk' := Finset.mem_range.mp hk
        have he : eZ N (-(k : ℤ)) = eZ N (((N - k) % N : ℕ) : ℤ) := by
          by_cases hk0 : k = 0
          · subst hk0; simp
          · rw [Nat.mod_eq_of_lt (by omega : N - k < N)]
            exact eZ_modEq hN (Int.modEq_iff_dvd.mpr ⟨1, by push_cast [Nat.cast_sub hk'.le]; ring⟩)
        rw [he])
  rw [hnb]
  calc ∑ k ∈ Finset.range N, (1 - z) ^ 2 / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2
      = ((1 - z) / (1 + z)) *
          ∑ k ∈ Finset.range N, (1 - z ^ 2) / ‖1 - (z : ℂ) * eZ N (k : ℤ)‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by
          field_simp [(by linarith : 1 + z ≠ 0)]; ring
    _ = ((1 - z) / (1 + z)) * ((N : ℝ) * ((1 + z ^ N) / (1 - z ^ N))) := by rw [hsum_pos]
    _ = (N : ℝ) * ((1 - z) / (1 + z)) * ((1 + z ^ N) / (1 - z ^ N)) := by ring

private lemma univAO_weighted_geom_telescope (p : ℕ) (hp : 1 ≤ p) (q : ℝ) :
    (1 - q) * ∑ j ∈ Finset.range p, (j : ℝ) * q ^ j =
      (∑ j ∈ Finset.range p, q ^ j) - 1 - ((p - 1 : ℕ) : ℝ) * q ^ p := by
  induction p with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have ih' := ih (by omega)
      rw [Finset.sum_range_succ (fun j => (j : ℝ) * q ^ j) k,
        Finset.sum_range_succ (fun j => q ^ j) k, Nat.add_sub_cancel]
      rw [mul_add, ih', show ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 by
        exact_mod_cast Nat.cast_sub (by omega : 1 ≤ k), pow_succ]
      ring

private lemma univAO_aliasing_telescoping (p : ℕ) (hp : 1 ≤ p) (q : ℝ) :
    (1 - q) * ∑ j ∈ Finset.range p, (((p - 1 : ℕ) : ℝ) - 2 * (j : ℝ)) * q ^ j =
      (p : ℝ) * (1 + q ^ p) - (1 + q) * ∑ j ∈ Finset.range p, q ^ j := by
  have hgeom : (1 - q) * ∑ j ∈ Finset.range p, q ^ j = 1 - q ^ p := by
    have := geom_sum_mul q p; linarith
  have hwt := univAO_weighted_geom_telescope p hp q
  have hsplit : ∑ j ∈ Finset.range p, (((p - 1 : ℕ) : ℝ) - 2 * (j : ℝ)) * q ^ j =
      ((p - 1 : ℕ) : ℝ) * (∑ j ∈ Finset.range p, q ^ j) -
        2 * ∑ j ∈ Finset.range p, (j : ℝ) * q ^ j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit, mul_sub, mul_left_comm (1 - q), mul_left_comm (1 - q), hgeom, hwt,
    Nat.cast_sub hp, Nat.cast_one]
  linear_combination -hgeom

private lemma univAO_card_filter_ndvd_p (p q : ℕ) (hp : 0 < p) :
    ((Finset.range (p * q)).filter (fun x => ¬ (p ∣ x))).card = (p - 1) * q := by
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range (p * q)) (p := (p ∣ ·))
  have hdvd : (Finset.range (p * q)).filter (fun x => p ∣ x) = (Finset.range q).image (p * ·) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hx, k, rfl⟩
      exact ⟨k, by nlinarith, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨by nlinarith, k, rfl⟩
  have hcard_d : ((Finset.range (p * q)).filter (fun x => p ∣ x)).card = q := by
    rw [hdvd, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hp h),
      Finset.card_range]
  rw [Finset.card_range, hcard_d] at hpart
  have hsub : p * q - q = (p - 1) * q := by
    rw [Nat.sub_mul, one_mul]
  omega

private lemma univAO_pairing_sum_pos {p : ℕ} (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < ∑ j ∈ Finset.range p, (((p - 1 : ℕ) : ℝ) - 2 * (j : ℝ)) * q ^ j := by
  set m : ℕ := p / 2
  have hp_eq : p = 2 * m + 1 := by omega
  have hm1 : 1 ≤ m := by omega
  have hsplit : ∑ j ∈ Finset.range p, (((p - 1 : ℕ) : ℝ) - 2 * (j : ℝ)) * q ^ j =
      (∑ j ∈ Finset.range m, (((p - 1 : ℕ) : ℝ) - 2 * (j : ℝ)) * q ^ j) +
      (((p - 1 : ℕ) : ℝ) - 2 * (m : ℝ)) * q ^ m +
      (∑ j ∈ Finset.range m, (((p - 1 : ℕ) : ℝ) - 2 * ((p - 1 - j : ℕ) : ℝ)) * q ^ (p - 1 - j)) := by
    have h1 : Finset.range p = Finset.range (m + 1) ∪ (Finset.Ico (m + 1) p) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Ico (m + 1) p) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
    have hIco : ∑ j ∈ Finset.Ico (m + 1) p, (((p - 1 : ℕ) : ℝ) - 2 * (j : ℝ)) * q ^ j =
        ∑ j ∈ Finset.range m, (((p - 1 : ℕ) : ℝ) - 2 * ((p - 1 - j : ℕ) : ℝ)) * q ^ (p - 1 - j) :=
      Finset.sum_nbij (fun j => p - 1 - j)
        (fun j hj => by
          have := Finset.mem_Ico.mp hj; exact Finset.mem_range.mpr (by omega))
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
  have hmid : (((p - 1 : ℕ) : ℝ) - 2 * (m : ℝ)) * q ^ m = 0 := by
    have : ((p - 1 : ℕ) : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (by omega : p - 1 = 2 * m)
    rw [this]; ring
  rw [hsplit, hmid, add_zero, ← Finset.sum_add_distrib]
  have hpair : ∑ j ∈ Finset.range m,
      ((((p - 1 : ℕ) : ℝ) - 2 * (j : ℝ)) * q ^ j +
        (((p - 1 : ℕ) : ℝ) - 2 * ((p - 1 - j : ℕ) : ℝ)) * q ^ (p - 1 - j)) =
      ∑ j ∈ Finset.range m, (((p - 1 : ℕ) : ℝ) - 2 * (j : ℝ)) * (q ^ j - q ^ (p - 1 - j)) :=
    Finset.sum_congr rfl fun j hj => by
      have hj' := Finset.mem_range.mp hj
      have hc : ((p - 1 - j : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) - (j : ℝ) := by
        exact_mod_cast Nat.cast_sub (by omega : j ≤ p - 1)
      rw [hc]; ring
  rw [hpair]
  refine Finset.sum_pos (fun j hj => ?_) (Finset.nonempty_range_iff.mpr (by omega))
  have hj' := Finset.mem_range.mp hj
  have hcoeff : 0 < ((p - 1 : ℕ) : ℝ) - 2 * (j : ℝ) := by
    have : 2 * j < p - 1 := by omega
    have : (2 * j : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hpow : q ^ (p - 1 - j) < q ^ j :=
    pow_lt_pow_right_of_lt_one₀ hq0 hq1 (by omega)
  exact mul_pos hcoeff (sub_pos.mpr hpow)

private lemma univAO_card_fin_lt (p k : ℕ) (hk : k ≤ p) :
    ((Finset.univ : Finset (Fin p)).filter (fun i => i.val < k)).card = k := by
  have hbij : (Finset.univ : Finset (Fin p)).filter (fun i => i.val < k) =
      (Finset.range k).attach.image (fun x => ⟨x.val, lt_of_lt_of_le (Finset.mem_range.mp x.property) hk⟩) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, true_and]
    constructor
    · intro hi; exact ⟨⟨i.val, Finset.mem_range.mpr hi⟩, Fin.ext rfl⟩
    · rintro ⟨x, rfl⟩; exact Finset.mem_range.mp x.property
  rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Finset.card_range]

/-! ## Section 3: Universal Primitive Parseval Aliasing Theorems -/

/-- Exact universal primitive Parseval aliasing identity for every odd prime `p`, every `M >= 1`,
and every `α > 0`. -/
theorem syracuse_primitive_parseval_aliasingP_exact
    {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (M : ℕ) (hM : 1 ≤ M) {α : ℝ} (hα : 0 < α) :
    let primSet := (Finset.range ((p - 1) * p ^ M)).filter (fun m' => ¬ (p ∣ m'))
    (p : ℝ) * (((primSet.card : ℕ) : ℝ)⁻¹ *
      ∑ m' ∈ primSet, ‖syracuseDiagLambdaP p (M + 1) m' α‖ ^ 2) =
      cTwoP (p : ℝ) α * aliasingFactorP p (qMP p M α) := by
  dsimp only
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  set z : ℝ := (2 : ℝ) ^ (-α)
  have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα
  set N1 : ℕ := (p - 1) * p ^ M
  set N2 : ℕ := (p - 1) * p ^ (M - 1)
  have hN1_eq : N1 = p * N2 := by
    have hpow : p ^ M = p * p ^ (M - 1) := by
      conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
    dsimp only [N1, N2]; rw [hpow]; ring
  have hN1_pos : 0 < N1 := mul_pos (by omega) (pow_pos (by omega) M)
  have hN2_pos : 0 < N2 := mul_pos (by omega) (pow_pos (by omega) (M - 1))
  have hprim : (Finset.range N1).filter (fun m' => ¬ (p ∣ m')) =
      (Finset.range N1) \ ((Finset.range N2).image (p * ·)) := by
    ext m'
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hlt, hnd⟩; exact ⟨hlt, fun ⟨k, _, hk⟩ => hnd ⟨k, hk.symm⟩⟩
    · rintro ⟨hlt, hno⟩; exact ⟨hlt, fun ⟨k, hk⟩ => hno ⟨k, by nlinarith, hk.symm⟩⟩
  have hsub : (Finset.range N2).image (p * ·) ⊆ Finset.range N1 := fun m' hm' => by
    rcases Finset.mem_image.mp hm' with ⟨k, hk, rfl⟩
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; nlinarith)
  have hcard : ((Finset.range N1).filter (fun m' => ¬ (p ∣ m'))).card = (p - 1) * N2 := by
    rw [hN1_eq]; exact univAO_card_filter_ndvd_p p N2 (by omega)
  let F : ℕ → ℝ := fun m' => (1 - z) ^ 2 / ‖1 - (z : ℂ) * eZ N1 (-(m' : ℤ))‖ ^ 2
  have hlam : ∀ m', ‖syracuseDiagLambdaP p (M + 1) m' α‖ ^ 2 = F m' := fun m' => by
    rw [univAO_norm_diag_sq p (M + 1) m' hα]; simp [F, N1, z]
  have hFp : ∀ k, F (p * k) = (1 - z) ^ 2 / ‖1 - (z : ℂ) * eZ N2 (-(k : ℤ))‖ ^ 2 := fun k => by
    dsimp only [F]
    have he : eZ N1 (-((p * k : ℕ) : ℤ)) = eZ N2 (-(k : ℤ)) := by
      have h := eZ_div_mul N2 p (by omega) (-(k : ℤ))
      rw [show N2 * p = N1 by rw [hN1_eq, mul_comm]] at h
      simpa [Nat.cast_mul, mul_neg] using h
    rw [he]
  set q : ℝ := qMP p M α
  have hq_def : q = z ^ N2 := rfl
  have hqp : z ^ N1 = q ^ p := by rw [hq_def, hN1_eq, mul_comm, pow_mul]
  have hq0 : 0 < q := by rw [hq_def]; exact pow_pos hz0 _
  have hq1 : q < 1 := by rw [hq_def]; exact pow_lt_one₀ hz0.le hz1 hN2_pos.ne'
  have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  have h1qp : 1 - q ^ p ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))).ne'
  have hS_pos : 0 < ∑ j ∈ Finset.range p, q ^ j :=
    Finset.sum_pos (fun j _ => pow_pos hq0 j) (Finset.nonempty_range_iff.mpr (by omega))
  have hgeom : (1 - q) * ∑ j ∈ Finset.range p, q ^ j = 1 - q ^ p := by
    have := geom_sum_mul q p; linarith
  have htel := univAO_aliasing_telescoping p (by omega) q
  rw [hcard]
  simp_rw [hlam]
  rw [hprim, Finset.sum_sdiff_eq_sub hsub,
    Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) hab),
    Finset.sum_congr rfl fun k _ => hFp k,
    univAO_poisson_full_sum_neg hN1_pos hz0 hz1,
    univAO_poisson_full_sum_neg hN2_pos hz0 hz1, hqp, ← hq_def]
  unfold cTwoP aliasingFactorP
  rw [show (N1 : ℝ) = (p : ℝ) * (N2 : ℝ) by exact_mod_cast hN1_eq,
    show (((p - 1) * N2 : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) * (N2 : ℝ) by push_cast; rfl]
  have hN2R : (N2 : ℝ) ≠ 0 := by exact_mod_cast hN2_pos.ne'
  have hp1R : ((p - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : p - 1 ≠ 0)
  have h1zR : 1 + z ≠ 0 := by linarith
  have hdiff : ((p : ℝ) * (N2 : ℝ)) * ((1 - z) / (1 + z)) * ((1 + q ^ p) / (1 - q ^ p)) -
      (N2 : ℝ) * ((1 - z) / (1 + z)) * ((1 + q) / (1 - q)) =
      (N2 : ℝ) * ((1 - z) / (1 + z)) *
        (((p : ℝ) * (1 + q ^ p) - (1 + q) * ∑ j ∈ Finset.range p, q ^ j) / (1 - q ^ p)) := by
    rw [show (1 + q) / (1 - q) = ((1 + q) * ∑ j ∈ Finset.range p, q ^ j) / (1 - q ^ p) by
      rw [← hgeom]; field_simp [h1q, hS_pos.ne']]
    ring
  rw [hdiff, ← htel, ← hgeom,
    show (1 - q) * (∑ j ∈ Finset.range p, (((p - 1 : ℕ) : ℝ) - 2 * (j : ℝ)) * q ^ j) /
      ((1 - q) * ∑ j ∈ Finset.range p, q ^ j) =
      (∑ j ∈ Finset.range p, (((p - 1 : ℕ) : ℝ) - 2 * (j : ℝ)) * q ^ j) /
        ∑ j ∈ Finset.range p, q ^ j by
      exact mul_div_mul_left _ _ h1q]
  change _ = (p : ℝ) * (1 - z) / (1 + z) * _
  field_simp [hN2R, hp1R, h1zR, hS_pos.ne']

/-- Universal positivity, strict negative aliasing bias, and exact deficit formula for every
odd `p >= 3` and every `q ∈ (0, 1)`. -/
theorem syracuse_primitive_aliasingP_negative_bias
    {p : ℕ} (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < aliasingFactorP p q ∧
    aliasingFactorP p q < 1 ∧
    1 - aliasingFactorP p q =
      2 * (∑ j ∈ Finset.range p, (j : ℝ) * q ^ j) /
        (((p - 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range p, q ^ j) := by
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
  have hS_pos : 0 < ∑ j ∈ Finset.range p, q ^ j :=
    Finset.sum_pos (fun j _ => pow_pos hq0 j) (Finset.nonempty_range_iff.mpr (by omega))
  have hden_pos : 0 < ((p - 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range p, q ^ j := mul_pos hp1_pos hS_pos
  have hnum_pos := univAO_pairing_sum_pos hp3 hp_odd hq0 hq1
  have hpos : 0 < aliasingFactorP p q := div_pos hnum_pos hden_pos
  have hdef : 1 - aliasingFactorP p q =
      2 * (∑ j ∈ Finset.range p, (j : ℝ) * q ^ j) /
        (((p - 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range p, q ^ j) := by
    unfold aliasingFactorP
    have hsplit : ∑ j ∈ Finset.range p, (((p - 1 : ℕ) : ℝ) - 2 * (j : ℝ)) * q ^ j =
        ((p - 1 : ℕ) : ℝ) * (∑ j ∈ Finset.range p, q ^ j) -
          2 * ∑ j ∈ Finset.range p, (j : ℝ) * q ^ j := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]; field_simp [hden_pos.ne']; ring
  have hwt_pos : 0 < ∑ j ∈ Finset.range p, (j : ℝ) * q ^ j := by
    have hle : (1 : ℝ) * q ^ 1 ≤ ∑ j ∈ Finset.range p, (j : ℝ) * q ^ j := by
      have h := Finset.single_le_sum (f := fun j : ℕ => (j : ℝ) * q ^ j)
        (fun j _ => by positivity) (Finset.mem_range.mpr (by omega : 1 < p))
      simpa using h
    linarith [show (0 : ℝ) < (1 : ℝ) * q ^ 1 by positivity]
  have hlt1 : aliasingFactorP p q < 1 := by
    have : 0 < 1 - aliasingFactorP p q := by rw [hdef]; exact div_pos (by linarith) hden_pos
    linarith
  exact ⟨hpos, hlt1, hdef⟩

/-- Convergence of the universal primitive Parseval mean to `C_2(p, α)` from strictly below
for every odd prime `p` and every `α > 0`. -/
theorem syracuse_primitive_aliasingP_tendsto
    {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) {α : ℝ} (hα : 0 < α) :
    let meanP : ℕ → ℝ := fun M =>
      let primSet := (Finset.range ((p - 1) * p ^ M)).filter (fun m' => ¬ (p ∣ m'))
      (p : ℝ) * (((primSet.card : ℕ) : ℝ)⁻¹ *
        ∑ m' ∈ primSet, ‖syracuseDiagLambdaP p (M + 1) m' α‖ ^ 2)
    Tendsto (fun M : ℕ => qMP p M α) atTop (nhds 0) ∧
    Tendsto meanP atTop (nhds (cTwoP (p : ℝ) α)) ∧
    (∀ M : ℕ, 1 ≤ M → meanP M < cTwoP (p : ℝ) α) := by
  dsimp only
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  set z : ℝ := (2 : ℝ) ^ (-α)
  have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα
  have hq_t : Tendsto (fun M : ℕ => qMP p M α) atTop (nhds 0) := by
    refine squeeze_zero'
      (Eventually.of_forall fun M => pow_nonneg hz0.le _)
      ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one hz0.le hz1)
    filter_upwards [eventually_ge_atTop 1] with M hM
    refine pow_le_pow_of_le_one hz0.le hz1.le ?_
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
          have : 1 ≤ p ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
          nlinarith
    have : 2 ≤ p - 1 := by omega
    nlinarith
  have hpoly_t : ∀ (n : ℕ) (c : ℕ → ℝ),
      Tendsto (fun q : ℝ => ∑ j ∈ Finset.range n, c j * q ^ j)
        (nhds 0) (nhds (if 0 < n then c 0 else 0)) := fun n c => by
    induction n with
    | zero => simp
    | succ k ih =>
      have hk : Tendsto (fun q : ℝ => c k * q ^ k) (nhds 0) (nhds (if k = 0 then c 0 else 0)) := by
        have h := ((continuous_pow k).continuousAt.tendsto (x := (0 : ℝ))).const_mul (c k)
        by_cases hk0 : k = 0
        · subst hk0; simp
        · simpa [hk0, zero_pow hk0] using h
      have hadd := ih.add hk
      have hfun : (fun q : ℝ => ∑ j ∈ Finset.range (k + 1), c j * q ^ j) =
          fun q => (∑ j ∈ Finset.range k, c j * q ^ j) + c k * q ^ k := by
        funext q; rw [Finset.sum_range_succ]
      rw [hfun]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simpa [hk0, Nat.pos_of_ne_zero hk0, Nat.succ_pos] using hadd
  have hnum_t : Tendsto
      (fun q : ℝ => ∑ j ∈ Finset.range p, (((p - 1 : ℕ) : ℝ) - 2 * (j : ℝ)) * q ^ j)
      (nhds 0) (nhds ((p - 1 : ℕ) : ℝ)) := by
    simpa [show 0 < p by omega] using hpoly_t p (fun j => ((p - 1 : ℕ) : ℝ) - 2 * (j : ℝ))
  have hden_t : Tendsto
      (fun q : ℝ => ((p - 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range p, q ^ j)
      (nhds 0) (nhds ((p - 1 : ℕ) : ℝ)) := by
    have h := (hpoly_t p (fun _ => (1 : ℝ))).const_mul ((p - 1 : ℕ) : ℝ)
    simpa [show 0 < p by omega] using h
  have hp1_ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : p - 1 ≠ 0)
  have haf_t : Tendsto (aliasingFactorP p) (nhds 0) (nhds 1) := by
    have h := hnum_t.div hden_t hp1_ne
    rw [div_self hp1_ne] at h; exact h
  have hrhs_t : Tendsto (fun M : ℕ => cTwoP (p : ℝ) α * aliasingFactorP p (qMP p M α))
      atTop (nhds (cTwoP (p : ℝ) α)) := by
    simpa using (haf_t.comp hq_t).const_mul (cTwoP (p : ℝ) α)
  have hmean_t := hrhs_t.congr' (by
    filter_upwards [eventually_ge_atTop 1] with M hM
    exact (syracuse_primitive_parseval_aliasingP_exact hp hp_odd M hM hα).symm)
  refine ⟨hq_t, hmean_t, fun M hM => ?_⟩
  rw [syracuse_primitive_parseval_aliasingP_exact hp hp_odd M hM hα]
  have hc2_pos : 0 < cTwoP (p : ℝ) α := by
    unfold cTwoP
    exact div_pos (mul_pos (by exact_mod_cast (by omega : 0 < p)) (sub_pos.mpr hz1)) (by linarith)
  have hq0 : 0 < qMP p M α := pow_pos hz0 _
  have hq1 : qMP p M α < 1 :=
    pow_lt_one₀ hz0.le hz1 (Nat.mul_pos (by omega) (pow_pos (by omega) (M - 1))).ne'
  have ⟨_, hlt1, _⟩ := syracuse_primitive_aliasingP_negative_bias hp3 hp_odd hq0 hq1
  nlinarith

/-- Exact recovery of `SB #752` (`p = 3`) and `SB #756` (`p = 5`) aliasing factors. -/
theorem aliasingFactorP_three_and_five_eq (q : ℝ) :
    aliasingFactorP 3 q = (1 - q ^ 2) / (1 + q + q ^ 2) ∧
    aliasingFactorP 5 q = (2 + q - q ^ 3 - 2 * q ^ 4) / (2 * (1 + q + q ^ 2 + q ^ 3 + q ^ 4)) := by
  constructor
  · unfold aliasingFactorP
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
    rw [show (2 : ℝ) + -(2 * q ^ 2) = 2 * (1 - q ^ 2) by ring]
    exact mul_div_mul_left _ _ (by norm_num)
  · unfold aliasingFactorP
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
    rw [show (4 : ℝ) + 2 * q + -(2 * q ^ 3) + -(4 * q ^ 4) = 2 * (2 + q - q ^ 3 - 2 * q ^ 4) by ring,
      show (4 : ℝ) * (1 + q + q ^ 2 + q ^ 3 + q ^ 4) =
        2 * (2 * (1 + q + q ^ 2 + q ^ 3 + q ^ 4)) by ring]
    exact mul_div_mul_left _ _ (by norm_num)

/-- Exact threshold equivalence for `C_2(p, α) < 1` across all `p >= 3` and `α > 0`,
together with strict decrease of the threshold in `p`. -/
theorem cTwoP_lt_one_iff_all_odd_prime :
    (∀ p : ℕ, 3 ≤ p → ∀ α : ℝ, 0 < α →
      (cTwoP (p : ℝ) α < 1 ↔
        α < Real.log (((p : ℝ) + 1) / ((p : ℝ) - 1)) / Real.log 2)) ∧
    (∀ p₁ p₂ : ℕ, 3 ≤ p₁ → p₁ < p₂ →
      Real.log (((p₂ : ℝ) + 1) / ((p₂ : ℝ) - 1)) / Real.log 2 <
        Real.log (((p₁ : ℝ) + 1) / ((p₁ : ℝ) - 1)) / Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨fun p hp α hα => ?_, fun p₁ p₂ hp₁ hlt => ?_⟩
  · have ⟨hz0, _⟩ := two_rpow_neg_bounds hα
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hp_sub : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hp_add : (0 : ℝ) < (p : ℝ) + 1 := by linarith
    have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
    have hinv : (2 : ℝ) ^ (-α) = ((2 : ℝ) ^ α)⁻¹ := Real.rpow_neg (by norm_num) α
    unfold cTwoP
    rw [div_lt_one (by linarith : 0 < 1 + (2 : ℝ) ^ (-α))]
    constructor
    · intro h
      have h1 : (p : ℝ) - 1 < ((p : ℝ) + 1) * (2 : ℝ) ^ (-α) := by linarith
      rw [hinv] at h1
      have h2 : (2 : ℝ) ^ α < ((p : ℝ) + 1) / ((p : ℝ) - 1) := by
        rw [lt_div_iff₀ hp_sub]
        have hmul := mul_lt_mul_of_pos_right h1 h2a_pos
        rw [mul_assoc, inv_mul_cancel₀ h2a_pos.ne', mul_one] at hmul
        linarith
      have hlog := Real.log_lt_log h2a_pos h2
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
      exact (lt_div_iff₀ hlog2).mpr hlog
    · intro h
      have hlog : α * Real.log 2 < Real.log (((p : ℝ) + 1) / ((p : ℝ) - 1)) :=
        (lt_div_iff₀ hlog2).mp h
      rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
      have h2 : (2 : ℝ) ^ α < ((p : ℝ) + 1) / ((p : ℝ) - 1) :=
        (Real.log_lt_log_iff h2a_pos (div_pos hp_add hp_sub)).mp hlog
      have h3 : ((p : ℝ) - 1) * (2 : ℝ) ^ α < (p : ℝ) + 1 := by
        linarith [(lt_div_iff₀ hp_sub).mp h2]
      have h4 : (p : ℝ) - 1 < ((p : ℝ) + 1) * ((2 : ℝ) ^ α)⁻¹ := by
        have hmul := mul_lt_mul_of_pos_right h3 (inv_pos.mpr h2a_pos)
        rw [mul_assoc, mul_inv_cancel₀ h2a_pos.ne', mul_one] at hmul
        exact hmul
      rw [← hinv] at h4; linarith
  · have hp1R : (3 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp₁
    have hltR : (p₁ : ℝ) < (p₂ : ℝ) := by exact_mod_cast hlt
    have hfrac : ((p₂ : ℝ) + 1) / ((p₂ : ℝ) - 1) < ((p₁ : ℝ) + 1) / ((p₁ : ℝ) - 1) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    exact div_lt_div_of_pos_right
      (Real.log_lt_log (div_pos (by linarith) (by linarith)) hfrac) hlog2

/-! ## Section 4: Sharp Universal Odd-`p` Zero-Sum Fibre Oscillation -/

/-- Sharp universal zero-sum fibre oscillation bound for every odd `p >= 3`, with optimal
constant `p / 2` and explicit sharpness witnesses. -/
theorem odd_p_elem_fibre_oscillation_exact
    {p : ℕ} [NeZero p] (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1) :
    (∀ a : Fin p → ℝ, ∀ B : ℝ, (∑ i : Fin p, a i) = 0 → (∀ i, |a i| ≤ B) →
      (∑ i : Fin p, max (a i) 0) ≤ ((p / 2 : ℕ) : ℝ) * B) ∧
    (∀ c a : Fin p → ℝ, ∀ B : ℝ, (∑ i : Fin p, a i) = 0 → (∀ i, |a i| ≤ B) →
      |∑ i : Fin p, c i * a i| ≤
        ((p / 2 : ℕ) : ℝ) *
          (Finset.univ.sup' Finset.univ_nonempty c -
            Finset.univ.inf' Finset.univ_nonempty c) * B) ∧
    (let a_sharp : Fin p → ℝ := fun i =>
        if i.val < p / 2 then 1 else if i.val = p / 2 then 0 else -1
     let c_sharp : Fin p → ℝ := fun i => if i.val < p / 2 then 1 else 0
     (∑ i : Fin p, a_sharp i) = 0 ∧
     (∀ i : Fin p, |a_sharp i| ≤ 1) ∧
     (∑ i : Fin p, max (a_sharp i) 0) = ((p / 2 : ℕ) : ℝ) ∧
     |∑ i : Fin p, c_sharp i * a_sharp i| = ((p / 2 : ℕ) : ℝ) ∧
     (Finset.univ.sup' Finset.univ_nonempty c_sharp -
       Finset.univ.inf' Finset.univ_nonempty c_sharp) = 1) := by
  have hpos : ∀ a : Fin p → ℝ, ∀ B : ℝ, (∑ i : Fin p, a i) = 0 → (∀ i, |a i| ≤ B) →
      (∑ i : Fin p, max (a i) 0) ≤ ((p / 2 : ℕ) : ℝ) * B := fun a B hs hB => by
    let P := (Finset.univ : Finset (Fin p)).filter (fun i => 0 < a i)
    let N := (Finset.univ : Finset (Fin p)).filter (fun i => ¬ (0 < a i))
    have hcard : P.card + N.card = p := by
      simpa [P, N] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin p))) (p := fun i => 0 < a i)
    have hsp := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin p)) (fun i => 0 < a i) a
    have hsumP : ∑ i : Fin p, max (a i) 0 = ∑ i ∈ P, a i := by
      rw [← Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (Fin p)) (fun i => 0 < a i)]
      change (∑ i ∈ P, max (a i) 0) + (∑ i ∈ N, max (a i) 0) = _
      rw [Finset.sum_congr rfl fun i hi => max_eq_left (Finset.mem_filter.mp hi).2.le,
        Finset.sum_eq_zero fun i hi => max_eq_right (not_lt.mp (Finset.mem_filter.mp hi).2),
        add_zero]
    have hBnn : 0 ≤ B := le_trans (abs_nonneg (a ⟨0, by omega⟩)) (hB ⟨0, by omega⟩)
    have hP_le : ∑ i ∈ P, a i ≤ (P.card : ℝ) * B :=
      (Finset.sum_le_sum fun i _ => (abs_le.mp (hB i)).2).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    have hN_le : ∑ i ∈ P, a i ≤ (N.card : ℝ) * B := by
      have heq : ∑ i ∈ P, a i = ∑ i ∈ N, (-a i) := by
        rw [Finset.sum_neg_distrib]
        change ∑ i ∈ P, a i + ∑ i ∈ N, a i = _ at hsp; linarith
      rw [heq]
      calc ∑ i ∈ N, (-a i)
          ≤ ∑ _i ∈ N, B := Finset.sum_le_sum fun i _ => by linarith [(abs_le.mp (hB i)).1]
        _ = (N.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsumP]
    by_cases hP : P.card ≤ p / 2
    · exact hP_le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hP) hBnn)
    · exact hN_le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : N.card ≤ p / 2)) hBnn)
  have hside : ∀ c a : Fin p → ℝ, ∀ B : ℝ, (∑ i : Fin p, a i) = 0 → (∀ i, |a i| ≤ B) →
      ∑ i : Fin p, c i * a i ≤
        ((p / 2 : ℕ) : ℝ) *
          (Finset.univ.sup' Finset.univ_nonempty c -
            Finset.univ.inf' Finset.univ_nonempty c) * B := fun c a B hs hB => by
    set cm := Finset.univ.inf' Finset.univ_nonempty c
    set cM := Finset.univ.sup' Finset.univ_nonempty c
    have hdiff : 0 ≤ cM - cm :=
      sub_nonneg.mpr ((Finset.inf'_le c (Finset.mem_univ ⟨0, by omega⟩)).trans
        (Finset.le_sup' c (Finset.mem_univ ⟨0, by omega⟩)))
    rw [show ∑ i : Fin p, c i * a i = ∑ i : Fin p, (c i - cm) * a i by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, mul_zero, sub_zero]]
    calc ∑ i : Fin p, (c i - cm) * a i
        ≤ ∑ i : Fin p, (cM - cm) * max (a i) 0 := Finset.sum_le_sum fun i _ => by
          have hl := Finset.inf'_le c (Finset.mem_univ i)
          have hh := Finset.le_sup' c (Finset.mem_univ i)
          by_cases ha : 0 ≤ a i
          · rw [max_eq_left ha]; exact mul_le_mul_of_nonneg_right (by linarith) ha
          · rw [max_eq_right (by linarith), mul_zero]
            exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      _ = (cM - cm) * ∑ i : Fin p, max (a i) 0 := by rw [← Finset.mul_sum]
      _ ≤ (cM - cm) * (((p / 2 : ℕ) : ℝ) * B) := mul_le_mul_of_nonneg_left (hpos a B hs hB) hdiff
      _ = ((p / 2 : ℕ) : ℝ) * (cM - cm) * B := by ring
  refine ⟨hpos, fun c a B hs hB => abs_le.mpr ⟨?_, hside c a B hs hB⟩, ?_⟩
  · have hneg := hside c (fun i => -a i) B (by simp [Finset.sum_neg_distrib, hs])
      (fun i => by rw [abs_neg]; exact hB i)
    have heq : ∑ i : Fin p, c i * (-a i) = -∑ i : Fin p, c i * a i := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith
  · dsimp only
    set m : ℕ := p / 2
    have hL : ((Finset.univ : Finset (Fin p)).filter (fun i => i.val < m)).card = m :=
      univAO_card_fin_lt p m (by omega)
    have hLM : ((Finset.univ : Finset (Fin p)).filter (fun i => i.val < m + 1)).card = m + 1 :=
      univAO_card_fin_lt p (m + 1) (by omega)
    have hR : ((Finset.univ : Finset (Fin p)).filter (fun i => ¬ (i.val < m + 1))).card = m := by
      have hp_part := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin p))) (p := fun i => i.val < m + 1)
      rw [hLM, Finset.card_univ, Fintype.card_fin] at hp_part; omega
    have hsum_a : ∑ i : Fin p,
        (if i.val < m then (1 : ℝ) else if i.val = m then 0 else -1) = 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin p))
        (fun i => i.val < m + 1)]
      have hleft : ∑ i ∈ (Finset.univ : Finset (Fin p)).filter (fun i => i.val < m + 1),
          (if i.val < m then (1 : ℝ) else if i.val = m then 0 else -1) = (m : ℝ) := by
        rw [Finset.sum_congr rfl (g := fun i : Fin p => if i.val < m then (1 : ℝ) else 0)
          fun i hi => by
            have := (Finset.mem_filter.mp hi).2
            by_cases hlt : i.val < m
            · simp [hlt]
            · rw [ite_eq_right hlt, ite_eq_left (by omega : i.val = m), ite_eq_right hlt]]
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
          mul_one, mul_zero, add_zero, Finset.filter_filter]
        have heq_f : (Finset.univ : Finset (Fin p)).filter (fun i => i.val < m + 1 ∧ i.val < m) =
            (Finset.univ : Finset (Fin p)).filter (fun i => i.val < m) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [heq_f, hL]
      have hright : ∑ i ∈ (Finset.univ : Finset (Fin p)).filter (fun i => ¬ (i.val < m + 1)),
          (if i.val < m then (1 : ℝ) else if i.val = m then 0 else -1) = -(m : ℝ) := by
        rw [Finset.sum_congr rfl fun i hi => by
          have := (Finset.mem_filter.mp hi).2
          rw [ite_eq_right (by omega : ¬ (i.val < m)), ite_eq_right (by omega : i.val ≠ m)]]
        rw [Finset.sum_const, nsmul_eq_mul, hR]; ring
      rw [hleft, hright]; ring
    have hbd_a : ∀ i : Fin p,
        |if i.val < m then (1 : ℝ) else if i.val = m then 0 else -1| ≤ 1 := fun i => by
      split_ifs <;> norm_num
    have hpos_a : ∑ i : Fin p,
        max (if i.val < m then (1 : ℝ) else if i.val = m then 0 else -1) 0 = (m : ℝ) := by
      have heq_t : ∀ i : Fin p,
          max (if i.val < m then (1 : ℝ) else if i.val = m then 0 else -1) 0 =
            if i.val < m then (1 : ℝ) else 0 := fun i => by
        split_ifs <;> norm_num
      simp_rw [heq_t]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        mul_one, mul_zero, add_zero, hL]
    have hca : |∑ i : Fin p,
        (if i.val < m then (1 : ℝ) else 0) *
          (if i.val < m then (1 : ℝ) else if i.val = m then 0 else -1)| = (m : ℝ) := by
      have heq_t : ∀ i : Fin p,
          (if i.val < m then (1 : ℝ) else 0) *
            (if i.val < m then (1 : ℝ) else if i.val = m then 0 else -1) =
            if i.val < m then (1 : ℝ) else 0 := fun i => by
        split_ifs <;> norm_num
      simp_rw [heq_t]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        mul_one, mul_zero, add_zero, hL, abs_of_nonneg (Nat.cast_nonneg m)]
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin p => if i.val < m then (1 : ℝ) else 0) = 1 :=
      le_antisymm (Finset.sup'_le _ _ fun i _ => by split_ifs <;> norm_num)
        (le_trans (by simp [show 0 < m by omega] : (1 : ℝ) ≤
            (if (⟨0, by omega⟩ : Fin p).val < m then (1 : ℝ) else 0))
          (Finset.le_sup' (fun i : Fin p => if i.val < m then (1 : ℝ) else 0)
            (Finset.mem_univ ⟨0, by omega⟩)))
    have hinf : Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin p => if i.val < m then (1 : ℝ) else 0) = 0 :=
      le_antisymm
        ((Finset.inf'_le (fun i : Fin p => if i.val < m then (1 : ℝ) else 0)
            (Finset.mem_univ ⟨m, by omega⟩)).trans (by simp))
        (Finset.le_inf' _ _ fun i _ => by split_ifs <;> norm_num)
    exact ⟨hsum_a, hbd_a, hpos_a, hca, by rw [hsup, hinf]; norm_num⟩

/-- Specialisation of `odd_p_elem_fibre_oscillation_exact` to `p = 3` (`SB #753`, constant `1`)
and `p = 5` (`SB #757`, constant `2`), with strict growth of `p / 2` along odd naturals. -/
theorem odd_p_elem_fibre_oscillation_specialises_three_and_five :
    (3 / 2 : ℕ) = 1 ∧
    (5 / 2 : ℕ) = 2 ∧
    (∀ a : Fin 3 → ℝ, ∀ B : ℝ, (∑ i : Fin 3, a i) = 0 → (∀ i, |a i| ≤ B) →
      (∑ i : Fin 3, max (a i) 0) ≤ 1 * B) ∧
    (∀ a : Fin 5 → ℝ, ∀ B : ℝ, (∑ i : Fin 5, a i) = 0 → (∀ i, |a i| ≤ B) →
      (∑ i : Fin 5, max (a i) 0) ≤ 2 * B) ∧
    (∀ p₁ p₂ : ℕ, p₁ % 2 = 1 → p₂ % 2 = 1 → p₁ < p₂ → p₁ / 2 < p₂ / 2) := by
  have h3 := (odd_p_elem_fibre_oscillation_exact (p := 3) (by decide) (by decide)).1
  have h5 := (odd_p_elem_fibre_oscillation_exact (p := 5) (by decide) (by decide)).1
  exact ⟨by decide, by decide, fun a B hs hB => by simpa using h3 a B hs hB,
    fun a B hs hB => by simpa using h5 a B hs hB, fun _ _ h1 h2 hlt => by omega⟩

end CollatzAnalytic
