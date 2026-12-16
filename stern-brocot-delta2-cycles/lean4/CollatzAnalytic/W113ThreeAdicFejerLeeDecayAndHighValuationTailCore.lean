/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.W113ThreeAdicFejerBohrKernelDualityCore

/-!
# `3`-Adic Fejér Lee-Distance Decay & High-Valuation Tail Elimination (`Track 75A`, `#509`)

Upper-bounds `fejerBohrKernel` on `ZMod N` by the inverse-square Lee distance and eliminates all
high `3`-adic valuation frequencies `3^r ∣ η` from `#506`/`#507`'s Bohr major-arc sum:

1. **Exact Lee-Distance Fejér Kernel Decay (`0` Premises):**
   For `zmodLeeDist N z := min z.val (N - z.val)` and `η * s ≠ 0`,
   `fejerBohrKernel N T s η ≤ N² / (4 * (2 * T + 1) * zmodLeeDist N (η * s)²)`.
2. **Exact `3`-Adic Valuation Cutoff & Unconditional Tail Cap (`0` Premises):**
   Because `s = 2^{K + M}` is a unit modulo `3^A`, `3^r ∣ η` with `η ≠ 0` forces
   `3^r ≤ zmodLeeDist (3^A) (η * s)`, emptying `B_T(δ)` on `3^r ∣ η` whenever
   `3^{2 A} ≤ 4 * δ * (2 * T + 1) * 3^{2 r}`, and capping the entire tail uniformly by
   `(2 / 3^A) * ∑_{η ≠ 0, 3^r ∣ η} fejerBohrKernel (3^A) T s η ≤ 2^M / 3^{2 r}`
   (`≤ 1 / 2^M` unconditionally whenever `2^M ≤ 3^r`).
-/

namespace CollatzAnalytic.W113ThreeAdicFejerLeeDecayAndHighValuationTailCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic
open CollatzAnalytic.TwoBlockTwistedPlancherelShellsAndDE0149Core
open CollatzAnalytic.W113ThreeAdicFejerBohrKernelDualityCore

private instance instNeZeroThreePowLD (n : ℕ) : NeZero (3 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 3) n)⟩

/-! ## 1. Lee Distance on `ZMod N` & Trigonometric Lower Bound (`0` Premises) -/

/-- Symmetric Lee (circular) distance `min z.val (N - z.val)` on `ZMod N`. -/
def zmodLeeDist (N : ℕ) (z : ZMod N) : ℕ :=
  min z.val (N - z.val)

lemma zmodLeeDist_neg (N : ℕ) [NeZero N] (z : ZMod N) :
    zmodLeeDist N (-z) = zmodLeeDist N z := by
  unfold zmodLeeDist
  by_cases hz : z = 0
  · subst hz; simp
  · rw [ZMod.neg_val]
    simp only [hz, ↓reduceIte]
    have hlt : z.val < N := ZMod.val_lt z
    rw [Nat.sub_sub_self hlt.le, min_comm]

lemma zmodLeeDist_pos_of_ne_zero (N : ℕ) [NeZero N] {z : ZMod N} (hz : z ≠ 0) :
    1 ≤ zmodLeeDist N z := by
  unfold zmodLeeDist
  have hv_lt : z.val < N := ZMod.val_lt z
  have hv_pos : 0 < z.val := Nat.pos_of_ne_zero fun hv0 =>
    hz (@ZMod.val_injective N _ z 0 (hv0.trans ZMod.val_zero.symm))
  exact le_min hv_pos (by omega)

lemma zmodLeeDist_le_half (N : ℕ) [NeZero N] (z : ZMod N) :
    2 * zmodLeeDist N z ≤ N := by
  unfold zmodLeeDist
  omega

private lemma exists_half_rep_zmodLeeDist (N : ℕ) [NeZero N] (z : ZMod N) :
    ∃ w : ZMod N, (w = z ∨ w = -z) ∧ w.val = zmodLeeDist N z ∧ 2 * w.val ≤ N := by
  by_cases hz0 : z = 0
  · subst hz0
    refine ⟨0, Or.inl rfl, ?_, by simp⟩
    simp [zmodLeeDist]
  · by_cases hhalf : 2 * z.val ≤ N
    · refine ⟨z, Or.inl rfl, ?_, hhalf⟩
      unfold zmodLeeDist
      exact (min_eq_left (by omega)).symm
    · refine ⟨-z, Or.inr rfl, ?_, ?_⟩
      · rw [ZMod.neg_val]; simp only [hz0, ↓reduceIte]
        unfold zmodLeeDist
        exact (min_eq_right (by omega)).symm
      · rw [ZMod.neg_val]; simp only [hz0, ↓reduceIte]; omega

private lemma one_sub_mul_geom_sum_pow (z : ℂ) :
    ∀ n : ℕ, (1 - z) * ∑ j ∈ Finset.range n, z ^ j = 1 - z ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, mul_add, one_sub_mul_geom_sum_pow z n, pow_succ]
    ring

private lemma norm_one_sub_exp_mul_I (θ : ℝ) (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    2 * θ / Real.pi ≤ ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ := by
  let z : ℂ := 1 - Complex.exp ((θ : ℂ) * Complex.I)
  have hnsq : ‖z‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : z.re = 1 - Real.cos θ := by
      dsimp [z]
      rw [Complex.exp_ofReal_mul_I]
      simp [Complex.cos_ofReal_re]
    have him : z.im = -Real.sin θ := by
      dsimp [z]
      rw [Complex.exp_ofReal_mul_I]
      simp [Complex.sin_ofReal_re]
    rw [hre, him]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (θ / 2)
      have h2 := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h1
      linarith
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h1 := Real.sin_two_mul (θ / 2)
      rwa [show 2 * (θ / 2) = θ by ring] at h1
    have hsc : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [hcos, hsin]
    calc (1 - (1 - 2 * Real.sin (θ / 2) ^ 2)) * (1 - (1 - 2 * Real.sin (θ / 2) ^ 2)) +
          (-(2 * Real.sin (θ / 2) * Real.cos (θ / 2))) *
            (-(2 * Real.sin (θ / 2) * Real.cos (θ / 2)))
        = (2 * Real.sin (θ / 2)) ^ 2 * (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) := by ring
      _ = (2 * Real.sin (θ / 2)) ^ 2 := by rw [hsc, mul_one]
  have hsin_lb : 2 * θ / Real.pi ≤ 2 * Real.sin (θ / 2) := by
    have hml := Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith)
    have hdiv : (2 / Real.pi) * (θ / 2) = θ / Real.pi := by field_simp [Real.pi_ne_zero]
    have hsin_half : θ / Real.pi ≤ Real.sin (θ / 2) := by rwa [← hdiv]
    linarith [hsin_half, show 2 * (θ / Real.pi) = 2 * θ / Real.pi by ring]
  have hlin_nn : 0 ≤ 2 * θ / Real.pi := div_nonneg (by linarith) Real.pi_pos.le
  have hsq : (2 * θ / Real.pi) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [hnsq]
    exact pow_le_pow_left₀ hlin_nn hsin_lb 2
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hlin_nn, Real.sqrt_sq (norm_nonneg z)] at hsqrt

lemma stdChar_neg_eq_star (N : ℕ) [NeZero N] (z : ZMod N) :
    stdChar N (-z) = star (stdChar N z) := by
  have hmul : stdChar N z * stdChar N (-z) = 1 := by
    rw [← stdChar_add, add_neg_cancel, stdChar_zero]
  have hunit : stdChar N z * star (stdChar N z) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_stdChar]
    norm_num
  exact mul_left_cancel₀ (fun h0 => by
    have := congrArg norm h0
    simp [norm_stdChar] at this) (hmul.trans hunit.symm)

private lemma stdChar_mul_nat_eq_pow (N : ℕ) [NeZero N] (z : ZMod N) :
    ∀ j : ℕ, stdChar N (z * (j : ZMod N)) = (stdChar N z) ^ j
  | 0 => by simp [stdChar_zero]
  | j + 1 => by
    rw [Nat.cast_succ, mul_add, mul_one, stdChar_add, stdChar_mul_nat_eq_pow N z j, pow_succ]

lemma zmodFT_fejerStepIndicator_eq_geom (N T : ℕ) [NeZero N] (s η : ZMod N) :
    zmodFT N (fejerStepIndicator N T s) η =
      ∑ j ∈ Finset.range (2 * T + 1), (stdChar N (η * s)) ^ j := by
  unfold zmodFT fejerStepIndicator
  have hrw : ∀ r : ZMod N,
      ((∑ j ∈ Finset.range (2 * T + 1),
          if ((j : ℕ) : ZMod N) * s = r then (1 : ℝ) else 0 : ℝ) : ℂ) *
        stdChar N (η * r) =
      ∑ j ∈ Finset.range (2 * T + 1),
        if ((j : ℕ) : ZMod N) * s = r then stdChar N (η * r) else 0 := fun r => by
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  simp_rw [hrw]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hin : ∀ r : ZMod N,
      (if ((j : ℕ) : ZMod N) * s = r then stdChar N (η * r) else 0) =
      if r = ((j : ℕ) : ZMod N) * s then stdChar N (η * (((j : ℕ) : ZMod N) * s)) else 0 := fun r => by
    by_cases h : ((j : ℕ) : ZMod N) * s = r
    · subst h; simp
    · simp [h, ne_comm.mp h]
  simp_rw [hin]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [show η * (((j : ℕ) : ZMod N) * s) = (η * s) * (j : ZMod N) by ring]
  exact stdChar_mul_nat_eq_pow N (η * s) j

/-! ## 2. Lee-Distance Fejér Kernel Decay Bound (`0` Premises) -/

/-- **Exact Lee-Distance Fejér Kernel Decay (`0` Premises, `#509`):**
For every `η : ZMod N` with `η * s ≠ 0`,
`fejerBohrKernel N T s η ≤ N² / (4 * (2 * T + 1) * (zmodLeeDist N (η * s))²)`. -/
theorem fejerBohrKernel_le_lee_inv_sq (N T : ℕ) [NeZero N] (s η : ZMod N) (hne : η * s ≠ 0) :
    fejerBohrKernel N T s η ≤
      (N : ℝ) ^ 2 / (4 * (2 * (T : ℝ) + 1) * (zmodLeeDist N (η * s) : ℝ) ^ 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hd_posNat : 1 ≤ zmodLeeDist N (η * s) := zmodLeeDist_pos_of_ne_zero N hne
  have hd_pos : (0 : ℝ) < (zmodLeeDist N (η * s) : ℝ) := Nat.cast_pos.mpr hd_posNat
  have hgeom : (1 - stdChar N (η * s)) * zmodFT N (fejerStepIndicator N T s) η =
      1 - (stdChar N (η * s)) ^ (2 * T + 1) := by
    rw [zmodFT_fejerStepIndicator_eq_geom, one_sub_mul_geom_sum_pow]
  have hnum_le : ‖(1 : ℂ) - (stdChar N (η * s)) ^ (2 * T + 1)‖ ≤ 2 := by
    calc ‖(1 : ℂ) - (stdChar N (η * s)) ^ (2 * T + 1)‖
        ≤ ‖(1 : ℂ)‖ + ‖(stdChar N (η * s)) ^ (2 * T + 1)‖ := norm_sub_le _ _
      _ = 1 + ‖stdChar N (η * s)‖ ^ (2 * T + 1) := by simp
      _ = 2 := by rw [norm_stdChar, one_pow]; ring
  have hnorm_prod : ‖1 - stdChar N (η * s)‖ * ‖zmodFT N (fejerStepIndicator N T s) η‖ ≤ 2 := by
    rw [← norm_mul, hgeom]; exact hnum_le
  obtain ⟨w, hw_or, hw_val, hw_half⟩ := exists_half_rep_zmodLeeDist N (η * s)
  have hnorm_eq : ‖1 - stdChar N w‖ = ‖1 - stdChar N (η * s)‖ := by
    rcases hw_or with rfl | rfl
    · rfl
    · rw [stdChar_neg_eq_star]
      have hstar : (1 : ℂ) - star (stdChar N (η * s)) = star ((1 : ℂ) - stdChar N (η * s)) := by
        simp
      rw [hstar, norm_star]
  let θ : ℝ := 2 * Real.pi * (w.val : ℝ) / (N : ℝ)
  have hθ_nn : 0 ≤ θ := by positivity
  have hθ_le : θ ≤ Real.pi := by
    dsimp [θ]
    rw [div_le_iff₀ hN_pos]
    have h2w : (2 : ℝ) * (w.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast hw_half
    nlinarith [Real.pi_pos]
  have hstd_w : stdChar N w = Complex.exp ((θ : ℂ) * Complex.I) := by
    unfold stdChar
    dsimp [θ]
    push_cast
    have hN_neC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    congr 1; field_simp [hN_neC]
  have hden_lb : 4 * (zmodLeeDist N (η * s) : ℝ) / (N : ℝ) ≤ ‖1 - stdChar N (η * s)‖ := by
    rw [← hnorm_eq, hstd_w]
    have hraw := norm_one_sub_exp_mul_I θ hθ_nn hθ_le
    have hθ_calc : 2 * θ / Real.pi = 4 * (w.val : ℝ) / (N : ℝ) := by
      dsimp [θ]; field_simp [Real.pi_ne_zero, hN_pos.ne']; ring
    rw [hθ_calc, hw_val] at hraw
    exact hraw
  have hstep : (4 * (zmodLeeDist N (η * s) : ℝ) / (N : ℝ)) *
      ‖zmodFT N (fejerStepIndicator N T s) η‖ ≤ 2 :=
    le_trans (mul_le_mul_of_nonneg_right hden_lb (norm_nonneg _)) hnorm_prod
  have hft_le : ‖zmodFT N (fejerStepIndicator N T s) η‖ ≤
      (N : ℝ) / (2 * (zmodLeeDist N (η * s) : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div, div_le_iff₀ hN_pos] at hstep
    linarith
  have hft_sq : ‖zmodFT N (fejerStepIndicator N T s) η‖ ^ 2 ≤
      (N : ℝ) ^ 2 / (4 * (zmodLeeDist N (η * s) : ℝ) ^ 2) := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hft_le 2
    have hrw : ((N : ℝ) / (2 * (zmodLeeDist N (η * s) : ℝ))) ^ 2 =
        (N : ℝ) ^ 2 / (4 * (zmodLeeDist N (η * s) : ℝ) ^ 2) := by ring
    exact hsq.trans_eq hrw
  unfold fejerBohrKernel
  have h2T1_pos : (0 : ℝ) < 2 * (T : ℝ) + 1 := by positivity
  calc ‖zmodFT N (fejerStepIndicator N T s) η‖ ^ 2 / (2 * (T : ℝ) + 1)
      ≤ ((N : ℝ) ^ 2 / (4 * (zmodLeeDist N (η * s) : ℝ) ^ 2)) / (2 * (T : ℝ) + 1) :=
        div_le_div_of_nonneg_right hft_sq h2T1_pos.le
    _ = (N : ℝ) ^ 2 / (4 * (2 * (T : ℝ) + 1) * (zmodLeeDist N (η * s) : ℝ) ^ 2) := by
        rw [div_div]
        ring

/-! ## 3. `3`-Adic High-Valuation Cutoff & Unconditional Tail Elimination (`0` Premises) -/

private lemma isUnit_two_pow_mod_three_pow (k A : ℕ) : IsUnit ((2 ^ k : ℕ) : ZMod (3 ^ A)) := by
  rw [ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_left k (Nat.Coprime.pow_right A (by decide : Nat.Coprime 2 3))

lemma three_pow_dvd_leeDist_mul_two_pow {K M A r : ℕ} (hr : r ≤ A) {η : ZMod (3 ^ A)}
    (hη_ne : η ≠ 0) (hdvd : 3 ^ r ∣ η.val) :
    let s : ZMod (3 ^ A) := ((2 ^ (K + M) : ℕ) : ZMod (3 ^ A))
    η * s ≠ 0 ∧ 3 ^ r ∣ zmodLeeDist (3 ^ A) (η * s) ∧ 3 ^ r ≤ zmodLeeDist (3 ^ A) (η * s) := by
  intro s
  have hs_unit : IsUnit s := isUnit_two_pow_mod_three_pow (K + M) A
  have hmul_ne : η * s ≠ 0 := fun h0 => hη_ne (hs_unit.mul_left_eq_zero.mp h0)
  have h3r_dvd_3A : 3 ^ r ∣ 3 ^ A := Nat.pow_dvd_pow 3 hr
  have hval_dvd : 3 ^ r ∣ (η * s).val := by
    have hmod : (η * s).val = (η.val * 2 ^ (K + M)) % 3 ^ A := by
      have hcast : η * s = ((η.val * 2 ^ (K + M) : ℕ) : ZMod (3 ^ A)) := by
        push_cast [s, ZMod.natCast_zmod_val]
        rfl
      rw [hcast, ZMod.val_natCast]
    rw [hmod, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ h3r_dvd_3A]
    exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left hdvd _)
  have hsub_dvd : 3 ^ r ∣ 3 ^ A - (η * s).val := Nat.dvd_sub h3r_dvd_3A hval_dvd
  have hlee_dvd : 3 ^ r ∣ zmodLeeDist (3 ^ A) (η * s) := by
    unfold zmodLeeDist
    rcases min_cases (η * s).val (3 ^ A - (η * s).val) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin]; exact hval_dvd
    · rw [hmin]; exact hsub_dvd
  have hlee_pos : 1 ≤ zmodLeeDist (3 ^ A) (η * s) := zmodLeeDist_pos_of_ne_zero (3 ^ A) hmul_ne
  exact ⟨hmul_ne, hlee_dvd, Nat.le_of_dvd hlee_pos hlee_dvd⟩

/-- **Exact `3`-Adic High-Valuation Cutoff (`0` Premises, `#509`):**
Whenever `3^{2 A} ≤ 4 * δ * (2 * T + 1) * 3^{2 r}`, no nonzero frequency divisible by `3^r` lies in
`B_T(δ)`. -/
theorem fejerBohr_high_valuation_empty (K M A r T : ℕ) (hr : r ≤ A) {δ : ℝ} (_hδ : 0 < δ)
    (hcut : (3 : ℝ) ^ (2 * A) ≤ 4 * δ * (2 * (T : ℝ) + 1) * (3 : ℝ) ^ (2 * r)) :
    let s : ZMod (3 ^ A) := ((2 ^ (K + M) : ℕ) : ZMod (3 ^ A))
    ∀ η : ZMod (3 ^ A), η ≠ 0 → 3 ^ r ∣ η.val → fejerBohrKernel (3 ^ A) T s η ≤ δ := by
  intro s η hη_ne hdvd
  obtain ⟨hmul_ne, _, h3r_le⟩ := three_pow_dvd_leeDist_mul_two_pow (K := K) (M := M) hr hη_ne hdvd
  have hlee := fejerBohrKernel_le_lee_inv_sq (3 ^ A) T s η hmul_ne
  have hpowN : ((3 ^ A : ℕ) : ℝ) ^ 2 = (3 : ℝ) ^ (2 * A) := by
    push_cast; rw [← pow_mul, mul_comm A 2]
  have hden_le : 4 * (2 * (T : ℝ) + 1) * (3 : ℝ) ^ (2 * r) ≤
      4 * (2 * (T : ℝ) + 1) * (zmodLeeDist (3 ^ A) (η * s) : ℝ) ^ 2 := by
    have h3r_leR : (3 : ℝ) ^ r ≤ (zmodLeeDist (3 ^ A) (η * s) : ℝ) := by exact_mod_cast h3r_le
    have hsq : (3 : ℝ) ^ (2 * r) ≤ (zmodLeeDist (3 ^ A) (η * s) : ℝ) ^ 2 := by
      have hsq' := pow_le_pow_left₀ (by positivity) h3r_leR 2
      have hrw : ((3 : ℝ) ^ r) ^ 2 = (3 : ℝ) ^ (2 * r) := by rw [← pow_mul, mul_comm r 2]
      exact hrw.symm.trans_le hsq'
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have h2T1_3r_pos : 0 < 4 * (2 * (T : ℝ) + 1) * (3 : ℝ) ^ (2 * r) := by positivity
  calc fejerBohrKernel (3 ^ A) T s η
      ≤ ((3 ^ A : ℕ) : ℝ) ^ 2 / (4 * (2 * (T : ℝ) + 1) * (zmodLeeDist (3 ^ A) (η * s) : ℝ) ^ 2) := hlee
    _ = (3 : ℝ) ^ (2 * A) / (4 * (2 * (T : ℝ) + 1) * (zmodLeeDist (3 ^ A) (η * s) : ℝ) ^ 2) := by
        rw [hpowN]
    _ ≤ (3 : ℝ) ^ (2 * A) / (4 * (2 * (T : ℝ) + 1) * (3 : ℝ) ^ (2 * r)) :=
        div_le_div_of_nonneg_left (by positivity) h2T1_3r_pos hden_le
    _ ≤ δ := by
        rw [div_le_iff₀ h2T1_3r_pos]
        linarith

private lemma sum_inv_sq_le_two (m : ℕ) :
    ∑ d ∈ Finset.Icc 1 m, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have hsucc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : (m + 1) ∉ Finset.Icc 1 m := by simp
      have h_tele : ∀ k : ℕ, 1 ≤ k →
          ∑ d ∈ Finset.Icc 1 k, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 2 - 1 / (k : ℝ) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => simp; norm_num
        | succ k hk1 ihk =>
          have hs' : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hn' : (k + 1) ∉ Finset.Icc 1 k := by simp
          rw [hs', Finset.sum_insert hn']
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
          have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
            push_cast
            have hdiff : (1 : ℝ) / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
              field_simp [hk_pos.ne']; ring
            rw [hdiff]
            refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
            nlinarith
          linarith
      have hle := h_tele (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
      have hpos : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
      linarith

/-- **Unconditional `3`-Adic High-Valuation Tail Bound (`0` Premises, `#509`):**
For every `r ≤ A`, `T = (2 * 3^A) / 2^M`, and `s = 2^{K+M}`, the entire `3^r ∣ η` tail satisfies
`(2 / 3^A) * ∑_{η ≠ 0, 3^r ∣ η} fejerBohrKernel (3^A) T s η ≤ 2^M / 3^{2r}` (`≤ 1 / 2^M` when `2^M ≤ 3^r`). -/
theorem fejerBohr_high_valuation_tail_le (K M A r : ℕ) (hr : r ≤ A) :
    let T_bound : ℕ := (2 * 3 ^ A) / 2 ^ M
    let s : ZMod (3 ^ A) := ((2 ^ (K + M) : ℕ) : ZMod (3 ^ A))
    let S_r : Finset (ZMod (3 ^ A)) :=
      (Finset.univ.erase (0 : ZMod (3 ^ A))).filter (fun η => 3 ^ r ∣ η.val)
    (2 / (3 : ℝ) ^ A) * ∑ η ∈ S_r, fejerBohrKernel (3 ^ A) T_bound s η ≤
      (2 : ℝ) ^ M / (3 : ℝ) ^ (2 * r) ∧
      (2 ^ M ≤ 3 ^ r →
        (2 / (3 : ℝ) ^ A) * ∑ η ∈ S_r, fejerBohrKernel (3 ^ A) T_bound s η ≤ 1 / (2 : ℝ) ^ M) := by
  intro T_bound s S_r
  have h3r_dvd_3A : 3 ^ r ∣ 3 ^ A := Nat.pow_dvd_pow 3 hr
  have hperm_maps : Set.MapsTo (fun η : ZMod (3 ^ A) => η * s) (S_r : Set (ZMod (3 ^ A)))
      (S_r : Set (ZMod (3 ^ A))) := fun η hη => by
    have hηf := Finset.mem_filter.mp (Finset.mem_coe.mp hη)
    have hη_ne : η ≠ 0 := (Finset.mem_erase.mp hηf.1).1
    obtain ⟨hmul_ne, _, _⟩ := three_pow_dvd_leeDist_mul_two_pow (K := K) (M := M) hr hη_ne hηf.2
    have hval_dvd : 3 ^ r ∣ (η * s).val := by
      have hmod : (η * s).val = (η.val * 2 ^ (K + M)) % 3 ^ A := by
        have hcast : η * s = ((η.val * 2 ^ (K + M) : ℕ) : ZMod (3 ^ A)) := by
          push_cast [s, ZMod.natCast_zmod_val]; rfl
        rw [hcast, ZMod.val_natCast]
      rw [hmod, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ h3r_dvd_3A]
      exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left hηf.2 _)
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hmul_ne, Finset.mem_univ _⟩, hval_dvd⟩)
  have hperm_inj : Set.InjOn (fun η : ZMod (3 ^ A) => η * s) (S_r : Set (ZMod (3 ^ A))) := by
    intro η₁ _ η₂ _ heq
    exact (isUnit_two_pow_mod_three_pow (K + M) A).mul_right_cancel heq
  have hperm_img : S_r.image (fun η : ZMod (3 ^ A) => η * s) = S_r := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨η, hη, rfl⟩
      exact Finset.mem_coe.mp (hperm_maps (Finset.mem_coe.mpr hη))
    · rw [Finset.card_image_of_injOn hperm_inj]
  have hstep_pt : ∀ η ∈ S_r,
      fejerBohrKernel (3 ^ A) T_bound s η ≤
        (3 : ℝ) ^ (2 * A) / (4 * (2 * (T_bound : ℝ) + 1) * (zmodLeeDist (3 ^ A) (η * s) : ℝ) ^ 2) := by
    intro η hη
    have hηf := Finset.mem_filter.mp hη
    have hη_ne : η ≠ 0 := (Finset.mem_erase.mp hηf.1).1
    obtain ⟨hmul_ne, _, _⟩ := three_pow_dvd_leeDist_mul_two_pow (K := K) (M := M) hr hη_ne hηf.2
    have hlee := fejerBohrKernel_le_lee_inv_sq (3 ^ A) T_bound s η hmul_ne
    have hpowN : ((3 ^ A : ℕ) : ℝ) ^ 2 = (3 : ℝ) ^ (2 * A) := by
      push_cast; rw [← pow_mul, mul_comm A 2]
    rw [← hpowN]; exact hlee
  have hsum_pt : ∑ η ∈ S_r, fejerBohrKernel (3 ^ A) T_bound s η ≤
      ∑ z ∈ S_r,
        (3 : ℝ) ^ (2 * A) / (4 * (2 * (T_bound : ℝ) + 1) * (zmodLeeDist (3 ^ A) z : ℝ) ^ 2) := by
    calc ∑ η ∈ S_r, fejerBohrKernel (3 ^ A) T_bound s η
        ≤ ∑ η ∈ S_r,
            (3 : ℝ) ^ (2 * A) / (4 * (2 * (T_bound : ℝ) + 1) * (zmodLeeDist (3 ^ A) (η * s) : ℝ) ^ 2) :=
          Finset.sum_le_sum hstep_pt
      _ = ∑ z ∈ S_r.image (fun η : ZMod (3 ^ A) => η * s),
            (3 : ℝ) ^ (2 * A) / (4 * (2 * (T_bound : ℝ) + 1) * (zmodLeeDist (3 ^ A) z : ℝ) ^ 2) :=
          (Finset.sum_image (f := fun z : ZMod (3 ^ A) =>
            (3 : ℝ) ^ (2 * A) / (4 * (2 * (T_bound : ℝ) + 1) * (zmodLeeDist (3 ^ A) z : ℝ) ^ 2))
            (fun a ha b hb heq => hperm_inj ha hb heq)).symm
      _ = ∑ z ∈ S_r,
            (3 : ℝ) ^ (2 * A) / (4 * (2 * (T_bound : ℝ) + 1) * (zmodLeeDist (3 ^ A) z : ℝ) ^ 2) := by
          rw [hperm_img]
  let D : Finset ℕ := Finset.Icc 1 (3 ^ (A - r))
  have hmaps_d : ∀ z ∈ S_r, zmodLeeDist (3 ^ A) z / 3 ^ r ∈ D := fun z hz => by
    have hzf := Finset.mem_filter.mp hz
    have hz_ne : z ≠ 0 := (Finset.mem_erase.mp hzf.1).1
    have hpos : 1 ≤ zmodLeeDist (3 ^ A) z := zmodLeeDist_pos_of_ne_zero (3 ^ A) hz_ne
    have hsub_dvd : 3 ^ r ∣ 3 ^ A - z.val := Nat.dvd_sub h3r_dvd_3A hzf.2
    have hdvd_lee : 3 ^ r ∣ zmodLeeDist (3 ^ A) z := by
      unfold zmodLeeDist
      rcases min_cases z.val (3 ^ A - z.val) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin]; exact hzf.2
      · rw [hmin]; exact hsub_dvd
    have hdiv_pos : 1 ≤ zmodLeeDist (3 ^ A) z / 3 ^ r := by
      obtain ⟨d, hd⟩ := hdvd_lee
      have hd_pos : 1 ≤ d := by
        by_contra h0
        have : d = 0 := by omega
        subst this; omega
      have h3r_pos : 0 < 3 ^ r := pow_pos (by decide) r
      rw [hd, Nat.mul_div_cancel_left _ h3r_pos]
      exact hd_pos
    have hlee_lt : zmodLeeDist (3 ^ A) z ≤ 3 ^ A :=
      (Nat.min_le_left _ _).trans (ZMod.val_lt z).le
    have h3A_eq : 3 ^ A = 3 ^ r * 3 ^ (A - r) := by
      rw [← pow_add, Nat.add_sub_cancel' hr]
    have hdiv_le : zmodLeeDist (3 ^ A) z / 3 ^ r ≤ 3 ^ (A - r) := by
      rw [Nat.div_le_iff_le_mul_add_pred (pow_pos (by decide) r)]
      have h1 : zmodLeeDist (3 ^ A) z ≤ 3 ^ (A - r) * 3 ^ r := by
        calc zmodLeeDist (3 ^ A) z ≤ 3 ^ A := hlee_lt
          _ = 3 ^ (A - r) * 3 ^ r := by rw [h3A_eq, mul_comm]
      omega
    exact Finset.mem_Icc.mpr ⟨hdiv_pos, hdiv_le⟩
  have hpart_Sr : S_r = D.biUnion (fun d => S_r.filter (fun z => zmodLeeDist (3 ^ A) z / 3 ^ r = d)) := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hz => ⟨zmodLeeDist (3 ^ A) z / 3 ^ r, hmaps_d z hz, hz, rfl⟩,
      fun ⟨_, _, hz, _⟩ => hz⟩
  have hdisj_Sr : (D : Set ℕ).PairwiseDisjoint
      (fun d => S_r.filter (fun z => zmodLeeDist (3 ^ A) z / 3 ^ r = d)) := by
    intro d₁ _ d₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro z hz1 hz2
    exact hne ((Finset.mem_filter.mp hz1).2.symm.trans (Finset.mem_filter.mp hz2).2)
  have hfibre_le2 : ∀ d ∈ D,
      (S_r.filter (fun z => zmodLeeDist (3 ^ A) z / 3 ^ r = d)).card ≤ 2 := fun d hd => by
    let F := S_r.filter (fun z => zmodLeeDist (3 ^ A) z / 3 ^ r = d)
    let target : Finset (ZMod (3 ^ A)) :=
      {((d * 3 ^ r : ℕ) : ZMod (3 ^ A)), -((d * 3 ^ r : ℕ) : ZMod (3 ^ A))}
    have hsub_t : F ⊆ target := fun z hz => by
      have hzf := Finset.mem_filter.mp hz
      have hzs := Finset.mem_filter.mp hzf.1
      have hsub_dvd : 3 ^ r ∣ 3 ^ A - z.val := Nat.dvd_sub h3r_dvd_3A hzs.2
      have hdvd_lee : 3 ^ r ∣ zmodLeeDist (3 ^ A) z := by
        unfold zmodLeeDist
        rcases min_cases z.val (3 ^ A - z.val) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · rw [hmin]; exact hzs.2
        · rw [hmin]; exact hsub_dvd
      have hlee_eq : zmodLeeDist (3 ^ A) z = d * 3 ^ r := by
        calc zmodLeeDist (3 ^ A) z = 3 ^ r * (zmodLeeDist (3 ^ A) z / 3 ^ r) :=
              (Nat.mul_div_cancel' hdvd_lee).symm
          _ = d * 3 ^ r := by rw [hzf.2, mul_comm]
      rcases min_cases z.val (3 ^ A - z.val) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · have hzval : z.val = d * 3 ^ r := by
          calc z.val = zmodLeeDist (3 ^ A) z := hmin.symm
            _ = d * 3 ^ r := hlee_eq
        have hz_eq : z = ((d * 3 ^ r : ℕ) : ZMod (3 ^ A)) := by
          rw [← ZMod.natCast_zmod_val z, hzval]
        exact Finset.mem_insert.mpr (Or.inl hz_eq)
      · have hneg_val : (-z).val = d * 3 ^ r := by
          have hz_ne : z ≠ 0 := (Finset.mem_erase.mp hzs.1).1
          rw [ZMod.neg_val]; simp only [hz_ne, ↓reduceIte]
          calc 3 ^ A - z.val = zmodLeeDist (3 ^ A) z := hmin.symm
            _ = d * 3 ^ r := hlee_eq
        have hz_eq : z = -((d * 3 ^ r : ℕ) : ZMod (3 ^ A)) := by
          have hneg : -z = ((d * 3 ^ r : ℕ) : ZMod (3 ^ A)) := by
            rw [← ZMod.natCast_zmod_val (-z), hneg_val]
          calc z = -(-z) := (neg_neg z).symm
            _ = -((d * 3 ^ r : ℕ) : ZMod (3 ^ A)) := by rw [hneg]
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hz_eq))
    exact (Finset.card_le_card hsub_t).trans Finset.card_le_two
  have hsum_by_d : ∑ z ∈ S_r,
        (3 : ℝ) ^ (2 * A) / (4 * (2 * (T_bound : ℝ) + 1) * (zmodLeeDist (3 ^ A) z : ℝ) ^ 2) ≤
      ∑ d ∈ D, 2 * ((3 : ℝ) ^ (2 * A) /
        (4 * (2 * (T_bound : ℝ) + 1) * (((d : ℝ) * (3 : ℝ) ^ r) ^ 2))) := by
    calc ∑ z ∈ S_r,
          (3 : ℝ) ^ (2 * A) / (4 * (2 * (T_bound : ℝ) + 1) * (zmodLeeDist (3 ^ A) z : ℝ) ^ 2)
        = ∑ d ∈ D, ∑ z ∈ S_r.filter (fun z => zmodLeeDist (3 ^ A) z / 3 ^ r = d),
            (3 : ℝ) ^ (2 * A) / (4 * (2 * (T_bound : ℝ) + 1) * (zmodLeeDist (3 ^ A) z : ℝ) ^ 2) := by
          conv_lhs => rw [hpart_Sr]
          exact Finset.sum_biUnion hdisj_Sr
      _ ≤ ∑ d ∈ D, 2 * ((3 : ℝ) ^ (2 * A) /
            (4 * (2 * (T_bound : ℝ) + 1) * (((d : ℝ) * (3 : ℝ) ^ r) ^ 2))) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hconst : ∑ z ∈ S_r.filter (fun z => zmodLeeDist (3 ^ A) z / 3 ^ r = d),
                (3 : ℝ) ^ (2 * A) / (4 * (2 * (T_bound : ℝ) + 1) * (zmodLeeDist (3 ^ A) z : ℝ) ^ 2) =
              ((S_r.filter (fun z => zmodLeeDist (3 ^ A) z / 3 ^ r = d)).card : ℝ) *
                ((3 : ℝ) ^ (2 * A) / (4 * (2 * (T_bound : ℝ) + 1) * (((d : ℝ) * (3 : ℝ) ^ r) ^ 2))) := by
            have hterm : ∀ z ∈ S_r.filter (fun z => zmodLeeDist (3 ^ A) z / 3 ^ r = d),
                (3 : ℝ) ^ (2 * A) / (4 * (2 * (T_bound : ℝ) + 1) * (zmodLeeDist (3 ^ A) z : ℝ) ^ 2) =
                (3 : ℝ) ^ (2 * A) / (4 * (2 * (T_bound : ℝ) + 1) * (((d : ℝ) * (3 : ℝ) ^ r) ^ 2)) := by
              intro z hz
              have hzf := Finset.mem_filter.mp hz
              have hzs := Finset.mem_filter.mp hzf.1
              have hdvd_lee : 3 ^ r ∣ zmodLeeDist (3 ^ A) z := by
                unfold zmodLeeDist
                rcases min_cases z.val (3 ^ A - z.val) with ⟨hmin, _⟩ | ⟨hmin, _⟩
                · rw [hmin]; exact hzs.2
                · rw [hmin]; exact Nat.dvd_sub h3r_dvd_3A hzs.2
              have hlee_eq : zmodLeeDist (3 ^ A) z = d * 3 ^ r := by
                calc zmodLeeDist (3 ^ A) z = 3 ^ r * (zmodLeeDist (3 ^ A) z / 3 ^ r) :=
                      (Nat.mul_div_cancel' hdvd_lee).symm
                  _ = d * 3 ^ r := by rw [hzf.2, mul_comm]
              have hcast : (zmodLeeDist (3 ^ A) z : ℝ) = (d : ℝ) * (3 : ℝ) ^ r := by
                exact_mod_cast hlee_eq
              rw [hcast]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
          rw [hconst]
          have hcardR : ((S_r.filter (fun z => zmodLeeDist (3 ^ A) z / 3 ^ r = d)).card : ℝ) ≤ 2 := by
            exact_mod_cast hfibre_le2 d hd
          exact mul_le_mul_of_nonneg_right hcardR (by positivity)
  have hsum_inv_fact : ∑ d ∈ D, 2 * ((3 : ℝ) ^ (2 * A) /
        (4 * (2 * (T_bound : ℝ) + 1) * (((d : ℝ) * (3 : ℝ) ^ r) ^ 2))) =
      ((3 : ℝ) ^ (2 * A) / (2 * (2 * (T_bound : ℝ) + 1) * (3 : ℝ) ^ (2 * r))) *
        ∑ d ∈ D, (1 : ℝ) / (d : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have h3r_sq : ((3 : ℝ) ^ r) ^ 2 = (3 : ℝ) ^ (2 * r) := by rw [← pow_mul, mul_comm r 2]
    rw [mul_pow, h3r_sq]
    have hT_ne : (2 * (T_bound : ℝ) + 1) ≠ 0 := by positivity
    have h3_ne : (3 : ℝ) ^ (2 * r) ≠ 0 := by positivity
    by_cases hd0 : (d : ℝ) = 0
    · simp [hd0]
    · field_simp [hT_ne, h3_ne, hd0]; ring
  have hsum_le_inv2 := sum_inv_sq_le_two (3 ^ (A - r))
  have htail_mid : ∑ η ∈ S_r, fejerBohrKernel (3 ^ A) T_bound s η ≤
      (3 : ℝ) ^ (2 * A) / ((2 * (T_bound : ℝ) + 1) * (3 : ℝ) ^ (2 * r)) := by
    calc ∑ η ∈ S_r, fejerBohrKernel (3 ^ A) T_bound s η
        ≤ ∑ d ∈ D, 2 * ((3 : ℝ) ^ (2 * A) /
            (4 * (2 * (T_bound : ℝ) + 1) * (((d : ℝ) * (3 : ℝ) ^ r) ^ 2))) :=
          hsum_pt.trans hsum_by_d
      _ = ((3 : ℝ) ^ (2 * A) / (2 * (2 * (T_bound : ℝ) + 1) * (3 : ℝ) ^ (2 * r))) *
            ∑ d ∈ D, (1 : ℝ) / (d : ℝ) ^ 2 := hsum_inv_fact
      _ ≤ ((3 : ℝ) ^ (2 * A) / (2 * (2 * (T_bound : ℝ) + 1) * (3 : ℝ) ^ (2 * r))) * 2 :=
          mul_le_mul_of_nonneg_left hsum_le_inv2 (by positivity)
      _ = (3 : ℝ) ^ (2 * A) / ((2 * (T_bound : ℝ) + 1) * (3 : ℝ) ^ (2 * r)) := by
          have hT_ne : (2 * (T_bound : ℝ) + 1) ≠ 0 := by positivity
          have h3_ne : (3 : ℝ) ^ (2 * r) ≠ 0 := by positivity
          field_simp [hT_ne, h3_ne]
  have hdiv_T : (2 * (3 : ℝ) ^ A) / (2 * (T_bound : ℝ) + 1) ≤ (2 : ℝ) ^ M := by
    have h2T1_pos : (0 : ℝ) < 2 * (T_bound : ℝ) + 1 := by positivity
    rw [div_le_iff₀ h2T1_pos]
    have hnat_lt : 2 * 3 ^ A < (T_bound + 1) * 2 ^ M := by
      have h2M_pos : 0 < 2 ^ M := pow_pos (by decide) M
      have hdm := Nat.div_add_mod (2 * 3 ^ A) (2 ^ M)
      have hmod := Nat.mod_lt (2 * 3 ^ A) h2M_pos
      dsimp [T_bound]
      nlinarith
    have hR_lt : 2 * (3 : ℝ) ^ A ≤ ((T_bound : ℝ) + 1) * (2 : ℝ) ^ M := by
      exact_mod_cast hnat_lt.le
    have hT_le : (T_bound : ℝ) + 1 ≤ 2 * (T_bound : ℝ) + 1 := by linarith
    exact (hR_lt.trans (mul_le_mul_of_nonneg_right hT_le (pow_nonneg (by norm_num) M))).trans_eq
      (mul_comm _ _)
  have hmain : (2 / (3 : ℝ) ^ A) * ∑ η ∈ S_r, fejerBohrKernel (3 ^ A) T_bound s η ≤
      (2 : ℝ) ^ M / (3 : ℝ) ^ (2 * r) := by
    have h3A_pos : (0 : ℝ) < (3 : ℝ) ^ A := by positivity
    have h3r_pos : (0 : ℝ) < (3 : ℝ) ^ (2 * r) := by positivity
    calc (2 / (3 : ℝ) ^ A) * ∑ η ∈ S_r, fejerBohrKernel (3 ^ A) T_bound s η
        ≤ (2 / (3 : ℝ) ^ A) * ((3 : ℝ) ^ (2 * A) / ((2 * (T_bound : ℝ) + 1) * (3 : ℝ) ^ (2 * r))) :=
          mul_le_mul_of_nonneg_left htail_mid (by positivity)
      _ = ((2 * (3 : ℝ) ^ A) / (2 * (T_bound : ℝ) + 1)) / (3 : ℝ) ^ (2 * r) := by
          have h3A_sq : (3 : ℝ) ^ (2 * A) = (3 : ℝ) ^ A * (3 : ℝ) ^ A := by
            rw [← pow_add, two_mul]
          rw [h3A_sq]
          have hT_ne : (2 * (T_bound : ℝ) + 1) ≠ 0 := by positivity
          field_simp [h3A_pos.ne', h3r_pos.ne', hT_ne]
      _ ≤ (2 : ℝ) ^ M / (3 : ℝ) ^ (2 * r) :=
          div_le_div_of_nonneg_right hdiv_T h3r_pos.le
  refine ⟨hmain, fun h2M_le => ?_⟩
  have h2M_leR : (2 : ℝ) ^ M ≤ (3 : ℝ) ^ r := by exact_mod_cast h2M_le
  have h2M_sq : (2 : ℝ) ^ M * (2 : ℝ) ^ M ≤ (3 : ℝ) ^ (2 * r) := by
    have hsq := pow_le_pow_left₀ (by positivity) h2M_leR 2
    have hrw1 : ((2 : ℝ) ^ M) ^ 2 = (2 : ℝ) ^ M * (2 : ℝ) ^ M := sq _
    have hrw2 : ((3 : ℝ) ^ r) ^ 2 = (3 : ℝ) ^ (2 * r) := by rw [← pow_mul, mul_comm r 2]
    linarith
  have hcmp : (2 : ℝ) ^ M / (3 : ℝ) ^ (2 * r) ≤ 1 / (2 : ℝ) ^ M := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact hmain.trans hcmp

/-- **Principal Declaration `#509` (`Track 75A`: Lee-Distance Decay & `3`-Adic High-Valuation Tail Elimination):** -/
theorem w113_three_adic_fejer_lee_decay_and_high_valuation_tail :
    (∀ (N T : ℕ) [NeZero N] (s η : ZMod N), η * s ≠ 0 →
      fejerBohrKernel N T s η ≤
        (N : ℝ) ^ 2 / (4 * (2 * (T : ℝ) + 1) * (zmodLeeDist N (η * s) : ℝ) ^ 2)) ∧
    (∀ (K M A r T : ℕ), r ≤ A → ∀ {δ : ℝ}, 0 < δ →
      (3 : ℝ) ^ (2 * A) ≤ 4 * δ * (2 * (T : ℝ) + 1) * (3 : ℝ) ^ (2 * r) →
      let s : ZMod (3 ^ A) := ((2 ^ (K + M) : ℕ) : ZMod (3 ^ A))
      ∀ η : ZMod (3 ^ A), η ≠ 0 → 3 ^ r ∣ η.val → fejerBohrKernel (3 ^ A) T s η ≤ δ) ∧
    (∀ (K M A r : ℕ), r ≤ A →
      let T_bound : ℕ := (2 * 3 ^ A) / 2 ^ M
      let s : ZMod (3 ^ A) := ((2 ^ (K + M) : ℕ) : ZMod (3 ^ A))
      let S_r : Finset (ZMod (3 ^ A)) :=
        (Finset.univ.erase (0 : ZMod (3 ^ A))).filter (fun η => 3 ^ r ∣ η.val)
      (2 / (3 : ℝ) ^ A) * ∑ η ∈ S_r, fejerBohrKernel (3 ^ A) T_bound s η ≤
        (2 : ℝ) ^ M / (3 : ℝ) ^ (2 * r) ∧
        (2 ^ M ≤ 3 ^ r →
          (2 / (3 : ℝ) ^ A) * ∑ η ∈ S_r, fejerBohrKernel (3 ^ A) T_bound s η ≤ 1 / (2 : ℝ) ^ M)) :=
  ⟨fun N T _ s η hne => fejerBohrKernel_le_lee_inv_sq N T s η hne,
   fun K M A r T hr _ hδ hcut => fejerBohr_high_valuation_empty K M A r T hr hδ hcut,
   fun K M A r hr => fejerBohr_high_valuation_tail_le K M A r hr⟩

end CollatzAnalytic.W113ThreeAdicFejerLeeDecayAndHighValuationTailCore

-- APAF Bioinformatics | W113ThreeAdicFejerLeeDecayAndHighValuationTailCore.lean | Approved | 2026-12-17
