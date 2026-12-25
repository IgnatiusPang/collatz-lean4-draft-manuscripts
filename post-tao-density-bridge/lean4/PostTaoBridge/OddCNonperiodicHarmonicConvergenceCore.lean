/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.PSeries
import PostTaoBridge.UnconditionalNonperiodicOrbitHarmonicConvergenceCore
import PostTaoBridge.OddCErgodicStoppingLawCore

/-!
# Odd-`c` Unconditional Non-Periodic Harmonic Convergence (`Track 84A` / `#239`)

Extends `UnconditionalNonperiodicOrbitHarmonicConvergenceCore` (`Track 84A`) unconditionally to
every odd `c ≥ 1` with `3 ∤ c`:
1. `syracuse_step_embeds_into_collatzShortcutC` and
   `syracuse_orbit_embeds_strictMono_into_shortcut_odd_c`.
2. `nonperiodic_orbit_dyadic_shell_card_bound_odd_c` (for all `K ≥ oddCMinShell c`).
3. `unconditional_nonperiodic_shortcut_orbit_harmonic_convergence_odd_c`,
   `unconditional_nonperiodic_syracuse_orbit_harmonic_convergence_odd_c`, and
   `unconditional_nonperiodic_syracuse_orbit_log_power_harmonic_convergence_odd_c`.
4. `periodic_cycle_superpoly_shell_forced_into_ergodic_exceptional_set_odd_c`.
5. **Principal Declaration `#239`:** `odd_c_unconditional_nonperiodic_harmonic_convergence_core`
   with explicit `3x + 5` periodic cycle witnesses (`1` and `19`) and
   `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCNonperiodicHarmonicConvergenceCore

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.UnconditionalNonperiodicOrbitHarmonicConvergenceCore
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCErgodicStoppingLawCore

/-! ## 1. Compact Dyadic-Shell Summability Helpers -/

private lemma exp_one_lt_four_loc : Real.exp 1 < 4 := by
  have hh : Real.exp (1 / 2 : ℝ) < 2 := by
    have hs : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)]
    have hm := mul_lt_mul_of_pos_left hs (Real.exp_pos (1 / 2 : ℝ))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm; linarith
  calc Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by rw [← Real.exp_add]; norm_num
    _ < 2 * 2 := mul_lt_mul'' hh hh (Real.exp_pos _).le (Real.exp_pos _).le
    _ = 4 := by norm_num

private lemma bad_shell_log_pow_summable_loc (p : ℕ) :
    Summable (fun K : ℕ =>
      (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
        (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ))) := by
  let m : ℕ := max 4 (2 ^ (p + 1))
  rw [← summable_nat_add_iff m]
  have h_inv_sq : Summable (fun n : ℕ => ((2 * Real.log 2) ^ p) / (((n + m : ℕ) : ℝ) ^ 2)) :=
    Summable.congr
      (((summable_nat_add_iff m).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).mul_left
        ((2 * Real.log 2) ^ p))
      fun n => by ring
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) h_inv_sq
  let K := n + m
  have hKp : 2 ^ (p + 1) ≤ K := le_trans (le_max_right 4 _) (by dsimp [K]; omega)
  have hK_posN : 0 < K := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hKp
  have hlogp : p + 1 ≤ Nat.log 2 K := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hK_posN.ne').mpr hKp
  have hsq : (p + 2) * (Nat.log 2 K + 1) ≤ (Nat.log 2 K + 1) ^ 2 := by nlinarith
  have hpow_p2 : K ^ (p + 2) ≤ 2 ^ ((Nat.log 2 K + 1) ^ 2) :=
    calc K ^ (p + 2) ≤ (2 ^ (Nat.log 2 K + 1)) ^ (p + 2) :=
          Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) K).le _
      _ = 2 ^ ((p + 2) * (Nat.log 2 K + 1)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ ((Nat.log 2 K + 1) ^ 2) := Nat.pow_le_pow_right (by decide) hsq
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_posN
  have hinv : (1 : ℝ) / (2 : ℝ) ^ ((Nat.log 2 K + 1) ^ 2) ≤ 1 / (K : ℝ) ^ (p + 2) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hpow_p2)
  have hrpow : (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ)) =
      1 / (2 : ℝ) ^ ((Nat.log 2 K + 1) ^ 2) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  have hm4 : 4 ≤ m := le_max_left _ _
  have hK1_le : ((K + 1 : ℕ) : ℝ) * Real.log 2 ≤ (K : ℝ) * (2 * Real.log 2) := by
    have hK1 : ((K + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (by omega : K + 1 ≤ 2 * K)
    have hl2_nn : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    linarith [mul_le_mul_of_nonneg_right hK1 hl2_nn]
  change (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
      (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ)) ≤
    ((2 * Real.log 2) ^ p) / ((K : ℝ) ^ 2)
  rw [hrpow]
  calc (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p * (1 / (2 : ℝ) ^ ((Nat.log 2 K + 1) ^ 2))
      ≤ ((K : ℝ) * (2 * Real.log 2)) ^ p * (1 / (K : ℝ) ^ (p + 2)) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hK1_le p) hinv (by positivity) (by positivity)
    _ = ((2 * Real.log 2) ^ p) / ((K : ℝ) ^ 2) := by
        rw [mul_pow, pow_add]; field_simp [pow_ne_zero p hK_pos.ne']

private lemma good_shell_log_pow_summable_loc (C : ℝ) (hC : 0 < C) (p : ℕ) :
    Summable (fun K : ℕ =>
      (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
        ((Real.exp (C * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) + 1) *
          ((5 * K + 1 : ℕ) : ℝ) / (2 : ℝ) ^ K)) := by
  have hgeom : Summable (fun K : ℕ => (2 : ℝ) * ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ K) :=
    (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num))).mul_left 2
  have hc_pos : 0 < Real.log 2 / (4 * C) := div_pos (Real.log_pos (by norm_num)) (by positivity)
  have ht_inv : Tendsto (fun K : ℕ => 64 * (2 : ℝ) / (K : ℝ) ^ (3 / 4 : ℝ)) atTop (nhds 0) := by
    have hpow : Tendsto (fun K : ℕ => (1 : ℝ) / (K : ℝ) ^ (3 / 4 : ℝ)) atTop (nhds 0) :=
      Tendsto.congr' (by
        filter_upwards [eventually_ge_atTop 1] with K _
        simp only [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg K), one_div])
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using hpow.const_mul (64 * (2 : ℝ))
  have hc4 : 0 < Real.log 2 / 4 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have ht_poly : Tendsto (fun x : ℝ => x ^ (p + 1) * Real.exp (-(Real.log 2 / 4 * x))) atTop (nhds 0) := by
    have hmul := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (p + 1)).comp
      (tendsto_id.const_mul_atTop hc4)).const_mul ((4 / Real.log 2) ^ (p + 1))
    rw [mul_zero] at hmul
    refine Tendsto.congr' ?_ hmul
    filter_upwards with x
    have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    simp only [Function.comp_apply, id_eq]
    rw [← mul_assoc, ← mul_pow, show (4 / Real.log 2) * (Real.log 2 / 4 * x) = x by field_simp [hl2]]
  have hCp : (0 : ℝ) < (Real.log 2) ^ p * (2 ^ p * 6) := by positivity
  have hev : ∀ᶠ K : ℕ in atTop,
      (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
        ((Real.exp (C * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) + 1) *
          ((5 * K + 1 : ℕ) : ℝ) / (2 : ℝ) ^ K) ≤
      2 * ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ K := by
    filter_upwards [ht_inv.eventually (gt_mem_nhds hc_pos),
      (ht_poly.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (div_pos (by norm_num : (0 : ℝ) < 1) hCp)),
      eventually_ge_atTop 4] with K hKb hPb hK4
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    let y : ℝ := ((K + 1 : ℕ) : ℝ) * Real.log 2
    have hl2_lo : (1 / 2 : ℝ) < Real.log 2 := by
      have hh : Real.exp (1 / 2 : ℝ) < 2 := by
        have hs : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
          linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)]
        have hm := mul_lt_mul_of_pos_left hs (Real.exp_pos (1 / 2 : ℝ))
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm; linarith
      have hl := Real.log_lt_log (Real.exp_pos _) hh; rwa [Real.log_exp] at hl
    have hl2_hi : Real.log 2 ≤ 1 := by
      have hl := Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)
      rwa [Real.log_exp] at hl
    have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (by omega : K + 1 ≤ 2 * K)
    have hy_ge2 : 2 ≤ y := by
      have h5 : (5 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ K + 1)
      dsimp [y]; nlinarith
    have hy_pos : 0 < y := by linarith
    have hy_le : y ≤ 2 * (K : ℝ) := by
      dsimp [y]; exact (mul_le_mul hK1_le hl2_hi (by linarith) (by positivity)).trans_eq (mul_one _)
    have hlog_y : Real.log y ≤ 8 * y ^ (1 / 8 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos (1 / 8 : ℝ))
      rw [show Real.log y = 8 * Real.log (y ^ (1 / 8 : ℝ)) by rw [Real.log_rpow hy_pos]; ring]; linarith
    have hlog_sq : (Real.log y) ^ 2 ≤ 64 * (2 * (K : ℝ) ^ (1 / 4 : ℝ)) := by
      have hsq := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_y 2
      have hrw : (8 * y ^ (1 / 8 : ℝ)) ^ 2 = 64 * y ^ (1 / 4 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast (y ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hy_pos.le]; norm_num
      have hy14 : y ^ (1 / 4 : ℝ) ≤ 2 * (K : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 := Real.rpow_le_rpow hy_pos.le hy_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [Real.mul_rpow (by norm_num) hK_pos.le] at h1
        have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
        nlinarith [Real.rpow_pos_of_pos hK_pos (1 / 4 : ℝ)]
      linarith
    have hdiv_lt : (Real.log y) ^ 2 / (K : ℝ) < Real.log 2 / (4 * C) := by
      have h1 := div_le_div_of_nonneg_right hlog_sq hK_pos.le
      have h2 : (64 * (2 * (K : ℝ) ^ (1 / 4 : ℝ))) / (K : ℝ) = 64 * (2 : ℝ) / (K : ℝ) ^ (3 / 4 : ℝ) := by
        calc _ = 64 * (2 : ℝ) * ((K : ℝ) ^ (1 / 4 : ℝ) / (K : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = 64 * (2 : ℝ) * (K : ℝ) ^ ((1 / 4 : ℝ) - 1) := by rw [← Real.rpow_sub hK_pos]
          _ = _ := by rw [show (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) by norm_num, Real.rpow_neg hK_pos.le, div_eq_mul_inv]; ring
      rw [h2] at h1
      have hnn : 0 ≤ 64 * (2 : ℝ) / (K : ℝ) ^ (3 / 4 : ℝ) := by positivity
      exact h1.trans_lt (by simpa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using hKb)
    have hmul : C * (Real.log y) ^ 2 ≤ Real.log 2 * ((K : ℝ) / 4) := by
      have h2 := mul_lt_mul_of_pos_left ((div_lt_iff₀ hK_pos).mp hdiv_lt) hC
      have hrew : C * (Real.log 2 / (4 * C) * (K : ℝ)) = Real.log 2 * ((K : ℝ) / 4) := by field_simp [hC.ne']
      linarith
    have hE : Real.exp (C * (Real.log y) ^ (2 : ℝ)) + 1 ≤ 2 * (2 : ℝ) ^ ((K : ℝ) / 4) := by
      have he1 : Real.exp (C * (Real.log y) ^ (2 : ℝ)) ≤ (2 : ℝ) ^ ((K : ℝ) / 4) := by
        rw [Real.rpow_two, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact Real.exp_le_exp.mpr hmul
      linarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ (K : ℝ) / 4)]
    have hpoly : (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p * ((5 * K + 1 : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((K : ℝ) / 4) := by
      have h5K : ((5 * K + 1 : ℕ) : ℝ) ≤ 6 * (K : ℝ) := by exact_mod_cast (by omega : 5 * K + 1 ≤ 6 * K)
      have hple : (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p * ((5 * K + 1 : ℕ) : ℝ) ≤
          ((Real.log 2) ^ p * (2 ^ p * 6)) * (K : ℝ) ^ (p + 1) := by
        calc _ ≤ (2 * (K : ℝ) * Real.log 2) ^ p * (6 * (K : ℝ)) :=
              mul_le_mul (pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_right hK1_le (by linarith)) p) h5K (by positivity) (by positivity)
          _ = _ := by rw [mul_pow, mul_pow, pow_succ]; ring
      have hnn : 0 ≤ (K : ℝ) ^ (p + 1) * Real.exp (-(Real.log 2 / 4 * (K : ℝ))) := by positivity
      have hP' : (K : ℝ) ^ (p + 1) * Real.exp (-(Real.log 2 / 4 * (K : ℝ))) <
          1 / ((Real.log 2) ^ p * (2 ^ p * 6)) := by
        simpa [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg hnn] using hPb
      have hm1 := mul_lt_mul_of_pos_left hP' hCp
      rw [mul_one_div_cancel hCp.ne'] at hm1
      have hm2 := mul_le_mul_of_nonneg_right hm1.le (Real.exp_pos ((Real.log 2 / 4) * (K : ℝ))).le
      have hcan : Real.exp (-(Real.log 2 / 4 * (K : ℝ))) * Real.exp ((Real.log 2 / 4) * (K : ℝ)) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h2eq : (2 : ℝ) ^ ((K : ℝ) / 4) = Real.exp ((Real.log 2 / 4) * (K : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      rw [h2eq]
      calc _ ≤ ((Real.log 2) ^ p * (2 ^ p * 6)) * (K : ℝ) ^ (p + 1) := hple
        _ = (((Real.log 2) ^ p * (2 ^ p * 6)) * ((K : ℝ) ^ (p + 1) *
              Real.exp (-(Real.log 2 / 4 * (K : ℝ))))) * Real.exp ((Real.log 2 / 4) * (K : ℝ)) := by
            calc _ = ((Real.log 2) ^ p * (2 ^ p * 6)) * (K : ℝ) ^ (p + 1) * 1 := by ring
              _ = _ := by rw [← hcan]; ring
        _ ≤ 1 * Real.exp ((Real.log 2 / 4) * (K : ℝ)) := hm2
        _ = _ := one_mul _
    have hnum : (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
        ((Real.exp (C * (Real.log y) ^ (2 : ℝ)) + 1) * ((5 * K + 1 : ℕ) : ℝ)) ≤
        2 * (2 : ℝ) ^ ((K : ℝ) / 2) := by
      have hadd : (2 : ℝ) ^ ((K : ℝ) / 4) * (2 : ℝ) ^ ((K : ℝ) / 4) = (2 : ℝ) ^ ((K : ℝ) / 2) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      have hmul := mul_le_mul hE hpoly (by positivity) (by positivity)
      linarith
    have hdiv : (2 : ℝ) ^ ((K : ℝ) / 2) / (2 : ℝ) ^ K = ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ K := by
      rw [← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_sub (by norm_num),
        ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) K,
        ← Real.rpow_mul (by norm_num), one_div, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num)]
      congr 1; ring
    calc _ = ((((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
            ((Real.exp (C * (Real.log y) ^ (2 : ℝ)) + 1) * ((5 * K + 1 : ℕ) : ℝ))) / (2 : ℝ) ^ K := by ring
      _ ≤ (2 * (2 : ℝ) ^ ((K : ℝ) / 2)) / (2 : ℝ) ^ K := div_le_div_of_nonneg_right hnum (by positivity)
      _ = 2 * ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ K := by rw [mul_div_assoc, hdiv]
  refine Summable.of_norm_bounded_eventually hgeom (by
    rw [Filter.eventually_cofinite]
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev
    refine (Set.finite_lt_nat K₀).subset fun K hK => ?_
    by_contra hge
    apply hK
    have hnn : 0 ≤ (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
        ((Real.exp (C * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) + 1) *
          ((5 * K + 1 : ℕ) : ℝ) / (2 : ℝ) ^ K) := by positivity
    change ‖(((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
        ((Real.exp (C * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) + 1) *
          ((5 * K + 1 : ℕ) : ℝ) / (2 : ℝ) ^ K)‖ ≤ 2 * ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ K
    rw [Real.norm_of_nonneg hnn]
    exact hK₀ K (Nat.le_of_not_lt hge))

/-! ## 2. Odd-`c` Syracuse-to-Shortcut Embedding -/

lemma syracuse_step_embeds_into_collatzShortcutC {c x y a : ℕ}
    (hx_odd : x % 2 = 1) (ha : 1 ≤ a) (hstep : 2 ^ a * y = 3 * x + c) :
    (collatzShortcutC c)^[a] x = y := by
  have h1 : collatzShortcutC c x = 2 ^ (a - 1) * y := by
    unfold collatzShortcutC
    simp only [show x % 2 ≠ 0 by omega, ↓reduceIte]
    have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
    rw [← hstep, hpow, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [show a = (a - 1) + 1 by omega, Function.iterate_succ_apply, h1]
  exact iterate_collatzShortcutC_pow2_mul c (a - 1) y

private lemma iterate_eventually_periodic_of_noninj_loc {α : Type*} (f : α → α) {x₀ : α}
    (hnot : ¬ Function.Injective (fun n : ℕ => f^[n] x₀)) :
    ∃ N d : ℕ, 1 ≤ d ∧ ∀ n : ℕ, ∃ m < N + d, f^[n] x₀ = f^[m] x₀ := by
  rw [Function.Injective] at hnot; push Not at hnot
  rcases hnot with ⟨n₁, n₂, heq, hne⟩
  wlog hlt : n₁ < n₂ generalizing n₁ n₂
  · exact this n₂ n₁ heq.symm hne.symm (by omega)
  let d := n₂ - n₁
  have hd : 1 ≤ d := by omega
  refine ⟨n₁, d, hd, fun n => ?_⟩
  by_cases hn : n < n₁ + d
  · exact ⟨n, hn, rfl⟩
  · have hper : ∀ q : ℕ, f^[n₁ + q * d] x₀ = f^[n₁] x₀ := fun q => by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show n₁ + (q + 1) * d = d + (n₁ + q * d) by ring, Function.iterate_add_apply, ih,
          ← Function.iterate_add_apply, show d + n₁ = n₂ by omega, heq]
    let q := (n - n₁) / d; let r := (n - n₁) % d
    have hr_lt : r < d := Nat.mod_lt _ hd
    have hdm : d * q + r = n - n₁ := Nat.div_add_mod (n - n₁) d
    refine ⟨n₁ + r, by omega, ?_⟩
    rw [show n = r + (n₁ + q * d) by have := Nat.mul_comm q d; omega,
      Function.iterate_add_apply, hper q, ← Function.iterate_add_apply, add_comm]

theorem syracuse_orbit_embeds_strictMono_into_shortcut_odd_c {c : ℕ} {u : ℕ → ℕ}
    (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1)
    (hinj : Function.Injective u)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) :
    ∃ idx : ℕ → ℕ, StrictMono idx ∧ (∀ t : ℕ, (collatzShortcutC c)^[idx t] (u 0) = u t) ∧
      Function.Injective (fun n : ℕ => (collatzShortcutC c)^[n] (u 0)) := by
  let a_seq : ℕ → ℕ := fun t => (hstep t).choose
  let idx : ℕ → ℕ := Nat.rec 0 (fun t acc => acc + a_seq t)
  have hstrict : StrictMono idx := strictMono_nat_of_lt_succ fun t => by
    change idx t < idx t + a_seq t
    have ha : 1 ≤ a_seq t := (hstep t).choose_spec.1
    omega
  have hemb : ∀ t : ℕ, (collatzShortcutC c)^[idx t] (u 0) = u t := fun t => by
    induction t with
    | zero => simp [idx]
    | succ t ih =>
      rw [show idx (t + 1) = a_seq t + idx t by change idx t + a_seq t = _; ring,
        Function.iterate_add_apply, ih]
      exact syracuse_step_embeds_into_collatzShortcutC (hodd t).2 (hstep t).choose_spec.1
        (hstep t).choose_spec.2
  have hinj_sc : Function.Injective (fun n : ℕ => (collatzShortcutC c)^[n] (u 0)) := by
    by_contra hnot
    obtain ⟨N, d, _, hfin⟩ := iterate_eventually_periodic_of_noninj_loc (collatzShortcutC c) hnot
    have hcov : Set.univ ⊆ ⋃ m : Fin (N + d),
        {t : ℕ | (collatzShortcutC c)^[idx t] (u 0) = (collatzShortcutC c)^[m.1] (u 0)} := fun t _ => by
      obtain ⟨m, hm, hmeq⟩ := hfin (idx t); exact Set.mem_iUnion.mpr ⟨⟨m, hm⟩, hmeq⟩
    refine Set.infinite_univ ((Set.finite_iUnion fun m : Fin (N + d) => ?_).subset hcov)
    exact Set.Subsingleton.finite fun t₁ ht1 t₂ ht2 =>
      hinj (by rw [← hemb t₁, ← hemb t₂]; exact ht1.trans ht2.symm)
  exact ⟨idx, hstrict, hemb, hinj_sc⟩

/-! ## 3. Dyadic-Shell Bound & Unconditional Odd-`c` Harmonic Convergence -/

theorem nonperiodic_orbit_dyadic_shell_card_bound_odd_c {c x₀ : ℕ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (hx : 1 ≤ x₀)
    (hinj : Function.Injective (fun n : ℕ => (collatzShortcutC c)^[n] x₀)) :
    ∃ C_ε : ℝ, 0 < C_ε ∧
      ∀ (N K : ℕ), oddCMinShell c ≤ K →
        let M_K : ℝ := Real.exp (C_ε * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ))
        let S_K := (Finset.range N).filter (fun n =>
          2 ^ K ≤ (collatzShortcutC c)^[n] x₀ ∧ (collatzShortcutC c)^[n] x₀ < 2 ^ (K + 1))
        (S_K.card : ℝ) ≤
          (2 : ℝ) ^ K * (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ)) +
          (M_K + 1) * ((5 * K + 1 : ℕ) : ℝ) := by
  obtain ⟨C_ε, hC_pos, hall⟩ :=
    unconditional_odd_c_exact_ergodic_stopping_upper_bound (1 / 10) (by norm_num)
  obtain ⟨hshell, _, _, _, _⟩ := hall c hc_odd hc3
  refine ⟨C_ε, hC_pos, fun N K hK => ?_⟩
  intro M_K S_K
  have hK4 : 4 ≤ K := le_trans (oddCMinShell_ge_four c) hK
  let α : ℝ := 2 / (2 - Real.log 3 / Real.log 2) + 1 / 10
  let f_ε : ℕ → ℝ := fun n => Real.exp (C_ε * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))
  let τ_ε : ℕ → ℕ := fun n => Nat.floor (α * (Nat.log 2 n : ℝ))
  let E_ε : Set ℕ := {n : ℕ | 1 ≤ n ∧ ∀ t ≤ τ_ε n, f_ε n < ((Nat.iterate (collatzShortcutC c) t n : ℕ) : ℝ)}
  let S_bad := S_K.filter (fun n => (collatzShortcutC c)^[n] x₀ ∈ E_ε)
  let S_good := S_K.filter (fun n => (collatzShortcutC c)^[n] x₀ ∉ E_ε)
  have hS_split : S_K.card = S_bad.card + S_good.card :=
    (Finset.card_filter_add_card_filter_not (s := S_K) (p := fun n => (collatzShortcutC c)^[n] x₀ ∈ E_ε)).symm
  have hbad_le : S_bad.card ≤ (dyadicShell E_ε K).card := by
    unfold dyadicShell
    refine Finset.card_le_card_of_injOn (fun n => (collatzShortcutC c)^[n] x₀)
      (fun n hn => ?_) (fun _ _ _ _ heq => hinj heq)
    have hn' := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
    exact Finset.mem_coe.mpr (by convert Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (Finset.mem_filter.mp hn'.1).2, hn'.2⟩)
  have hbad_R : (S_bad.card : ℝ) ≤ (2 : ℝ) ^ K * (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ)) := by
    have hbad1 : (S_bad.card : ℝ) ≤ ((dyadicShell E_ε K).card : ℝ) := by exact_mod_cast hbad_le
    have hdens := hshell K hK
    unfold dyadicShellDensity at hdens
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)] at hdens
    linarith
  have hgood_hex : ∀ n ∈ S_good,
      ∃ r : ℕ, r < 5 * K + 1 ∧ (collatzShortcutC c)^[n + r] x₀ < Nat.floor M_K + 1 := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hKmem := (Finset.mem_filter.mp hn'.1).2
    have hy_pos : 1 ≤ (collatzShortcutC c)^[n] x₀ := collatzShortcutC_iterate_pos c n hx
    have hex_t : ∃ t ≤ τ_ε ((collatzShortcutC c)^[n] x₀),
        ((Nat.iterate (collatzShortcutC c) t ((collatzShortcutC c)^[n] x₀) : ℕ) : ℝ) ≤
          f_ε ((collatzShortcutC c)^[n] x₀) := by
      by_contra hnone; push Not at hnone; exact hn'.2 ⟨hy_pos, hnone⟩
    rcases hex_t with ⟨r, hr_le, hr_val⟩
    have hlog_eq : Nat.log 2 ((collatzShortcutC c)^[n] x₀) = K := Nat.log_eq_of_pow_le_of_lt_pow hKmem.1 hKmem.2
    have hr_lt_5K : r < 5 * K + 1 := by
      have hα_lt : α < 5 := ergodic_gamma_add_tenth_lt_five
      have hmul_lt : α * (Nat.log 2 ((collatzShortcutC c)^[n] x₀) : ℝ) < ((5 * K + 1 : ℕ) : ℝ) := by
        rw [hlog_eq]; push_cast; linarith [mul_le_mul_of_nonneg_right hα_lt.le (Nat.cast_nonneg K)]
      have hα_nn : 0 ≤ α := by
        have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hlt : Real.log 3 / Real.log 2 < 2 :=
          (div_lt_iff₀ hl2).mpr (by
            have h34 := Real.log_lt_log (by norm_num) (by norm_num : (3 : ℝ) < (2 : ℝ) ^ 2)
            rwa [Real.log_pow] at h34)
        have hpos : 0 < 2 / (2 - Real.log 3 / Real.log 2) := div_pos (by norm_num) (by linarith)
        dsimp [α]; linarith
      have hfl : τ_ε ((collatzShortcutC c)^[n] x₀) < 5 * K + 1 :=
        (Nat.floor_lt (mul_nonneg hα_nn (Nat.cast_nonneg _))).mpr hmul_lt
      omega
    have hf_le_MK : f_ε ((collatzShortcutC c)^[n] x₀) ≤ M_K := by
      have hy_ge16 : (16 : ℝ) ≤ ((collatzShortcutC c)^[n] x₀ : ℝ) := by
        exact_mod_cast (show 16 ≤ 2 ^ K from (show 16 = 2 ^ 4 by norm_num).trans_le
          (Nat.pow_le_pow_right (by decide) hK4)).trans hKmem.1
      have hlog_ge : 1 < Real.log ((collatzShortcutC c)^[n] x₀ : ℝ) := by
        have hl := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (lt_trans exp_one_lt_four_loc (by norm_num)) hy_ge16)
        rwa [Real.log_exp] at hl
      have hlog_lt : Real.log ((collatzShortcutC c)^[n] x₀ : ℝ) < ((K + 1 : ℕ) : ℝ) * Real.log 2 := by
        have hl := Real.log_lt_log (by positivity) (by exact_mod_cast hKmem.2 : ((collatzShortcutC c)^[n] x₀ : ℝ) < (2 : ℝ) ^ (K + 1))
        rwa [Real.log_pow] at hl
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Real.log_pos hlog_ge).le (Real.log_le_log (by linarith) hlog_lt.le) (by norm_num)) hC_pos.le)
    have hr_val' : (((collatzShortcutC c)^[n + r] x₀ : ℕ) : ℝ) ≤ M_K := by
      rw [show (collatzShortcutC c)^[n + r] x₀ = Nat.iterate (collatzShortcutC c) r ((collatzShortcutC c)^[n] x₀) by
        rw [← Function.iterate_add_apply, add_comm r n]]
      exact hr_val.trans hf_le_MK
    exact ⟨r, hr_lt_5K, Nat.lt_succ_of_le ((Nat.le_floor_iff (Real.exp_pos _).le).mpr hr_val')⟩
  let phi : ℕ → ℕ × ℕ := fun n =>
    if h : n ∈ S_good then ((collatzShortcutC c)^[n + (hgood_hex n h).choose] x₀, (hgood_hex n h).choose) else (0, 0)
  have hmaps : Set.MapsTo phi (S_good : Set ℕ)
      ((Finset.range (Nat.floor M_K + 1) ×ˢ Finset.range (5 * K + 1) : Finset (ℕ × ℕ)) : Set _) := by
    intro n hn; have hn' := Finset.mem_coe.mp hn; simp only [phi, hn', ↓reduceDIte]
    have hsp := (hgood_hex n hn').choose_spec
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hsp.2, Finset.mem_range.mpr hsp.1⟩)
  have hinj_phi : Set.InjOn phi (S_good : Set ℕ) := by
    intro n₁ hn1 n₂ hn2 heq
    have hn1' := Finset.mem_coe.mp hn1; have hn2' := Finset.mem_coe.mp hn2
    simp only [phi, hn1', hn2', ↓reduceDIte, Prod.mk.injEq] at heq
    have hsum_eq := hinj (heq.1.trans (congrArg (fun k => (collatzShortcutC c)^[n₂ + k] x₀) heq.2.symm))
    omega
  have hgood_R : (S_good.card : ℝ) ≤ (M_K + 1) * ((5 * K + 1 : ℕ) : ℝ) := by
    have h1 : (S_good.card : ℝ) ≤ ((Nat.floor M_K + 1 : ℕ) : ℝ) * ((5 * K + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by simpa [Finset.card_product, Finset.card_range] using
        Finset.card_le_card_of_injOn phi hmaps hinj_phi)
    have hfl_le : (Nat.floor M_K : ℝ) ≤ M_K := Nat.floor_le (Real.exp_pos _).le
    exact h1.trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg _))
  have htot : (S_K.card : ℝ) = (S_bad.card : ℝ) + (S_good.card : ℝ) := by exact_mod_cast hS_split
  linarith

theorem nonperiodic_shortcut_orbit_log_pow_harmonic_summable_odd_c {c x₀ : ℕ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (hx : 1 ≤ x₀)
    (hinj : Function.Injective (fun n : ℕ => (collatzShortcutC c)^[n] x₀)) (p : ℕ) :
    Summable (fun n : ℕ => (Real.log (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ)) ^ p /
        (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      ∑ n ∈ Finset.range N, (Real.log (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ)) ^ p /
        (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ) ≤ C := by
  obtain ⟨C_ε, hC_pos, hshell_bd⟩ := nonperiodic_orbit_dyadic_shell_card_bound_odd_c hc_odd hc3 hx hinj
  let K_c := oddCMinShell c
  have hKc4 : 4 ≤ K_c := oddCMinShell_ge_four c
  let g_bad : ℕ → ℝ := fun K =>
    (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p * (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ))
  let g_good : ℕ → ℝ := fun K =>
    (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
      ((Real.exp (C_ε * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) + 1) *
        ((5 * K + 1 : ℕ) : ℝ) / (2 : ℝ) ^ K)
  have hg_bad_sum := bad_shell_log_pow_summable_loc p
  have hg_good_sum := good_shell_log_pow_summable_loc C_ε hC_pos p
  let C_bound : ℝ :=
    ((2 ^ K_c : ℕ) : ℝ) * (Real.log ((2 ^ K_c : ℕ) : ℝ)) ^ p +
      (∑' K : ℕ, g_bad K) + (∑' K : ℕ, g_good K) + 1
  have hC_bound_pos : 0 < C_bound := by
    have hlog_nn : 0 ≤ Real.log ((2 ^ K_c : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_pow K_c 2 (by decide))
    have hb : 0 ≤ ∑' K : ℕ, g_bad K := tsum_nonneg (fun _ => by positivity)
    have hg : 0 ≤ ∑' K : ℕ, g_good K := tsum_nonneg (fun _ => by positivity)
    dsimp [C_bound]; positivity
  have hterm_nn : ∀ n : ℕ,
      0 ≤ (Real.log (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ)) ^ p /
        (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ) := fun n => by
    have hy1 : (1 : ℝ) ≤ (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ) := by
      exact_mod_cast collatzShortcutC_iterate_pos c n hx
    have := Real.log_nonneg hy1; positivity
  have hrange_le : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, (Real.log (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ)) ^ p /
        (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ) ≤ C_bound := fun N => by
    let maxVal := (Finset.range N).sup (fun n => (collatzShortcutC c)^[n] x₀)
    let Kmax := Nat.log 2 maxVal + 1
    let S_low := (Finset.range N).filter (fun n => (collatzShortcutC c)^[n] x₀ < 2 ^ K_c)
    let S_sh : ℕ → Finset ℕ := fun K => (Finset.range N).filter (fun n =>
      2 ^ K ≤ (collatzShortcutC c)^[n] x₀ ∧ (collatzShortcutC c)^[n] x₀ < 2 ^ (K + 1))
    have hpart : (Finset.range N : Finset ℕ) = S_low ∪ (Finset.Ico K_c Kmax).biUnion S_sh := by
      ext n; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ico,
        Finset.mem_range, S_low, S_sh]
      refine ⟨fun hn => ?_, fun h => by rcases h with ⟨hn, _⟩ | ⟨_, _, hn, _⟩ <;> exact hn⟩
      by_cases hlt : (collatzShortcutC c)^[n] x₀ < 2 ^ K_c
      · exact Or.inl ⟨hn, hlt⟩
      · right
        have hy_pos : 0 < (collatzShortcutC c)^[n] x₀ := collatzShortcutC_iterate_pos c n hx
        have hK_ge : K_c ≤ Nat.log 2 ((collatzShortcutC c)^[n] x₀) :=
          (Nat.le_log_iff_pow_le (by decide : 1 < 2) hy_pos.ne').mpr (by omega)
        have hmono := Nat.log_mono_right (b := 2)
          (Finset.le_sup (f := fun m => (collatzShortcutC c)^[m] x₀) (Finset.mem_range.mpr hn))
        exact ⟨Nat.log 2 ((collatzShortcutC c)^[n] x₀), ⟨hK_ge, Nat.lt_succ_of_le hmono⟩, hn,
          Nat.pow_log_le_self 2 hy_pos.ne', Nat.lt_pow_succ_log_self (by decide : 1 < 2) _⟩
    have hdisj_low : Disjoint S_low ((Finset.Ico K_c Kmax).biUnion S_sh) :=
      Finset.disjoint_left.mpr fun n hn1 hn2 => by
        have h1 := (Finset.mem_filter.mp hn1).2
        rcases Finset.mem_biUnion.mp hn2 with ⟨K, hK, hnK⟩
        have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Finset.mem_Ico.mp hK).1
        have h2 := (Finset.mem_filter.mp hnK).2.1; omega
    have hdisj_sh : Set.PairwiseDisjoint (Finset.Ico K_c Kmax : Set ℕ) S_sh :=
      fun K₁ _ K₂ _ hne => Finset.disjoint_left.mpr fun n hn1 hn2 => by
        have h1 := (Finset.mem_filter.mp hn1).2; have h2 := (Finset.mem_filter.mp hn2).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : K₁ + 1 ≤ K₂); omega
        · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : K₂ + 1 ≤ K₁); omega
    have hlow_le : ∑ n ∈ S_low, (Real.log (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ)) ^ p /
        (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ) ≤
        ((2 ^ K_c : ℕ) : ℝ) * (Real.log ((2 ^ K_c : ℕ) : ℝ)) ^ p := by
      have hcard_low : S_low.card ≤ 2 ^ K_c := by
        have hle := Finset.card_le_card_of_injOn (s := S_low) (t := Finset.range (2 ^ K_c))
          (fun n => (collatzShortcutC c)^[n] x₀)
          (fun n hn => Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2))
          (fun _ _ _ _ heq => hinj heq)
        simpa [Finset.card_range] using hle
      have hterm : ∑ n ∈ S_low, (Real.log (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ)) ^ p /
          (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ) ≤ (S_low.card : ℝ) * (Real.log ((2 ^ K_c : ℕ) : ℝ)) ^ p := by
        calc _ ≤ ∑ _n ∈ S_low, (Real.log ((2 ^ K_c : ℕ) : ℝ)) ^ p := Finset.sum_le_sum fun n hn => by
                have hy1 : (1 : ℝ) ≤ (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ) := by
                  exact_mod_cast collatzShortcutC_iterate_pos c n hx
                have hy_le : (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ) ≤ ((2 ^ K_c : ℕ) : ℝ) := by
                  exact_mod_cast (Finset.mem_filter.mp hn).2.le
                exact (div_le_self (by have := Real.log_nonneg hy1; positivity) hy1).trans
                  (pow_le_pow_left₀ (Real.log_nonneg hy1) (Real.log_le_log (by positivity) hy_le) p)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have hlog_nn : 0 ≤ Real.log ((2 ^ K_c : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.one_le_pow K_c 2 (by decide))
      exact hterm.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_low) (by positivity))
    have hsh_le : ∀ K ∈ Finset.Ico K_c Kmax,
        ∑ n ∈ S_sh K, (Real.log (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ)) ^ p /
            (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ) ≤ g_bad K + g_good K := fun K hKmem => by
      have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      have hterm : ∑ n ∈ S_sh K, (Real.log (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ)) ^ p /
            (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ) ≤
          (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p * (((S_sh K).card : ℝ) / (2 : ℝ) ^ K) := by
        calc _ ≤ ∑ _n ∈ S_sh K, (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p / (2 : ℝ) ^ K :=
                Finset.sum_le_sum fun n hn => by
                  have hm := (Finset.mem_filter.mp hn).2
                  have hlo : (2 : ℝ) ^ K ≤ (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ) := by exact_mod_cast hm.1
                  have hhi : (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ) < (2 : ℝ) ^ (K + 1) := by exact_mod_cast hm.2
                  have hlnn : 0 ≤ Real.log (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ) :=
                    Real.log_nonneg (by exact_mod_cast collatzShortcutC_iterate_pos c n hx)
                  have hl := Real.log_lt_log (by exact_mod_cast collatzShortcutC_iterate_pos c n hx) hhi
                  rw [Real.log_pow] at hl
                  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ hlnn hl.le p) h2K_pos hlo
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hbd := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (hshell_bd N K (Finset.mem_Ico.mp hKmem).1) h2K_pos.le)
        (show 0 ≤ (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p by positivity)
      have hrew : (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
          (((2 : ℝ) ^ K * (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ)) +
            (Real.exp (C_ε * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) + 1) *
              ((5 * K + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ K) = g_bad K + g_good K := by
        dsimp [g_bad, g_good]; field_simp [h2K_pos.ne']
      exact hterm.trans (hbd.trans_eq hrew)
    have hsum_eq :
        ∑ n ∈ Finset.range N, (Real.log (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ)) ^ p /
            (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ) =
          ∑ n ∈ S_low, (Real.log (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ)) ^ p /
              (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ) +
            ∑ K ∈ Finset.Ico K_c Kmax, ∑ n ∈ S_sh K,
              (Real.log (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ)) ^ p /
                (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ) := by
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hdisj_low, Finset.sum_biUnion hdisj_sh]
    have hsh_sum : ∑ K ∈ Finset.Ico K_c Kmax, ∑ n ∈ S_sh K,
        (Real.log (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ)) ^ p /
          (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ) ≤
        (∑' K : ℕ, g_bad K) + (∑' K : ℕ, g_good K) :=
      (Finset.sum_le_sum hsh_le).trans (by
        rw [Finset.sum_add_distrib]
        exact add_le_add (hg_bad_sum.sum_le_tsum _ (fun _ _ => by positivity))
          (hg_good_sum.sum_le_tsum _ (fun _ _ => by positivity)))
    rw [hsum_eq]; dsimp [C_bound]; linarith
  exact ⟨summable_of_sum_range_le hterm_nn hrange_le, C_bound, hC_bound_pos, hrange_le⟩

theorem unconditional_nonperiodic_shortcut_orbit_harmonic_convergence_odd_c {c x₀ : ℕ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (hx : 1 ≤ x₀)
    (hinj : Function.Injective (fun n : ℕ => (collatzShortcutC c)^[n] x₀)) :
    Summable (fun n : ℕ => (1 : ℝ) / (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      ∑ n ∈ Finset.range N, (1 : ℝ) / (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ) ≤ C := by
  simpa using nonperiodic_shortcut_orbit_log_pow_harmonic_summable_odd_c hc_odd hc3 hx hinj 0

theorem unconditional_nonperiodic_syracuse_orbit_harmonic_convergence_odd_c {c : ℕ} {u : ℕ → ℕ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) (hinj : Function.Injective u)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) :
    Summable (fun t : ℕ => (1 : ℝ) / (u t : ℝ)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C := by
  obtain ⟨idx, hstrict, hemb, hinj_sc⟩ := syracuse_orbit_embeds_strictMono_into_shortcut_odd_c hodd hinj hstep
  obtain ⟨hsumm, C, hC_pos, hbd⟩ :=
    unconditional_nonperiodic_shortcut_orbit_harmonic_convergence_odd_c hc_odd hc3 (hodd 0).1 hinj_sc
  refine ⟨Summable.congr (hsumm.comp_injective hstrict.injective) (fun t => by simp [hemb t]),
    C, hC_pos, fun M => ?_⟩
  have hsub : Finset.image idx (Finset.Icc 1 M) ⊆ Finset.range (idx M + 1) := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hstrict.monotone (Finset.mem_Icc.mp ht).2))
  calc ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ)
      = ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (((collatzShortcutC c)^[idx t] (u 0) : ℕ) : ℝ) :=
          Finset.sum_congr rfl fun t _ => by rw [hemb t]
    _ = ∑ n ∈ Finset.image idx (Finset.Icc 1 M), (1 : ℝ) / (((collatzShortcutC c)^[n] (u 0) : ℕ) : ℝ) :=
          (Finset.sum_image (f := fun n => (1 : ℝ) / (((collatzShortcutC c)^[n] (u 0) : ℕ) : ℝ))
            fun _ _ _ _ hab => hstrict.injective hab).symm
    _ ≤ ∑ n ∈ Finset.range (idx M + 1), (1 : ℝ) / (((collatzShortcutC c)^[n] (u 0) : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ C := hbd (idx M + 1)

theorem unconditional_nonperiodic_syracuse_orbit_log_power_harmonic_convergence_odd_c
    {c : ℕ} {u : ℕ → ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) (hinj : Function.Injective u)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) (p : ℕ) :
    Summable (fun t : ℕ => (Real.log (u t : ℝ)) ^ p / (u t : ℝ)) := by
  obtain ⟨idx, hstrict, hemb, hinj_sc⟩ := syracuse_orbit_embeds_strictMono_into_shortcut_odd_c hodd hinj hstep
  obtain ⟨hsumm, _⟩ := nonperiodic_shortcut_orbit_log_pow_harmonic_summable_odd_c hc_odd hc3 (hodd 0).1 hinj_sc p
  exact Summable.congr (hsumm.comp_injective hstrict.injective) (fun t => by simp [hemb t])

theorem periodic_cycle_superpoly_shell_forced_into_ergodic_exceptional_set_odd_c :
    ∃ C_ε : ℝ, 0 < C_ε ∧ ∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      let α : ℝ := 2 / (2 - Real.log 3 / Real.log 2) + 1 / 10
      let f_ε : ℕ → ℝ := fun n => Real.exp (C_ε * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))
      let τ_ε : ℕ → ℕ := fun n => Nat.floor (α * (Nat.log 2 n : ℝ))
      let E_ε : Set ℕ := {n : ℕ | 1 ≤ n ∧ ∀ t ≤ τ_ε n, f_ε n < ((Nat.iterate (collatzShortcutC c) t n : ℕ) : ℝ)}
      (∀ K : ℕ, oddCMinShell c ≤ K →
        dyadicShellDensity E_ε K ≤ (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ))) ∧
      ∀ {S x_min : ℕ}, 1 ≤ S → 3 ≤ x_min →
        (collatzShortcutC c)^[S] x_min = x_min →
        (∀ t : ℕ, x_min ≤ (collatzShortcutC c)^[t] x_min) →
        ∀ K t : ℕ, oddCMinShell c ≤ K →
          Real.exp (C_ε * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) < (x_min : ℝ) →
          2 ^ K ≤ (collatzShortcutC c)^[t] x_min → (collatzShortcutC c)^[t] x_min < 2 ^ (K + 1) →
          (collatzShortcutC c)^[t] x_min ∈ E_ε := by
  obtain ⟨C_ε, hC_pos, hall⟩ :=
    unconditional_odd_c_exact_ergodic_stopping_upper_bound (1 / 10) (by norm_num)
  refine ⟨C_ε, hC_pos, fun c hc_odd hc3 => ?_⟩
  obtain ⟨hshell, _, _, _, _⟩ := hall c hc_odd hc3
  refine ⟨hshell, fun {_ x_min} _ hx_min _ hmin K t hK hMK hlo hhi => ?_⟩
  have hK4 : 4 ≤ K := le_trans (oddCMinShell_ge_four c) hK
  refine ⟨by have := hmin t; omega, fun r _ => ?_⟩
  have h16 : (16 : ℝ) ≤ ((collatzShortcutC c)^[t] x_min : ℝ) := by
    exact_mod_cast (show 16 ≤ 2 ^ K from (show 16 = 2 ^ 4 by norm_num).trans_le
      (Nat.pow_le_pow_right (by decide) hK4)).trans hlo
  have hlog_ge : 1 < Real.log ((collatzShortcutC c)^[t] x_min : ℝ) := by
    have hl := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (lt_trans exp_one_lt_four_loc (by norm_num)) h16)
    rwa [Real.log_exp] at hl
  have hlog_lt : Real.log ((collatzShortcutC c)^[t] x_min : ℝ) < ((K + 1 : ℕ) : ℝ) * Real.log 2 := by
    have hl := Real.log_lt_log (by positivity) (by exact_mod_cast hhi : ((collatzShortcutC c)^[t] x_min : ℝ) < (2 : ℝ) ^ (K + 1))
    rwa [Real.log_pow] at hl
  have hf_le : Real.exp (C_ε * (Real.log (Real.log ((collatzShortcutC c)^[t] x_min : ℝ))) ^ (2 : ℝ)) ≤
      Real.exp (C_ε * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Real.log_pos hlog_ge).le (Real.log_le_log (by linarith) hlog_lt.le) (by norm_num)) hC_pos.le)
  have hmin_r : (x_min : ℝ) ≤ ((Nat.iterate (collatzShortcutC c) r ((collatzShortcutC c)^[t] x_min) : ℕ) : ℝ) := by
    rw [show Nat.iterate (collatzShortcutC c) r ((collatzShortcutC c)^[t] x_min) = (collatzShortcutC c)^[t + r] x_min by
      rw [← Function.iterate_add_apply, add_comm r t]]
    exact_mod_cast hmin (t + r)
  exact (hf_le.trans_lt hMK).trans_le hmin_r

/-! ## 4. Principal Declaration `#239` (`0` Axioms, Honest Scope) -/

/-- **Principal Declaration `#239` (`0` Axioms, Odd-`c` `Track 84A`):**
Bundles unconditional non-periodic shortcut & Syracuse harmonic convergence, log-power reciprocal
summability, periodic-cycle super-poly shell forcing into `E_ε` for all odd `c ≥ 1` with `3 ∤ c`,
explicit `3x + 5` periodic witnesses (`1` and `19`), and `collatz_conjecture_closed = false`. -/
theorem odd_c_unconditional_nonperiodic_harmonic_convergence_core :
    (∀ (c x₀ : ℕ), c % 2 = 1 → c % 3 ≠ 0 → 1 ≤ x₀ →
      Function.Injective (fun n : ℕ => (collatzShortcutC c)^[n] x₀) →
      Summable (fun n : ℕ => (1 : ℝ) / (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
        ∑ n ∈ Finset.range N, (1 : ℝ) / (((collatzShortcutC c)^[n] x₀ : ℕ) : ℝ) ≤ C) ∧
    (∀ (c : ℕ) (u : ℕ → ℕ), c % 2 = 1 → c % 3 ≠ 0 →
      (∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) → Function.Injective u →
      (∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) →
      Summable (fun t : ℕ => (1 : ℝ) / (u t : ℝ)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C) ∧
      (∀ p : ℕ, Summable (fun t : ℕ => (Real.log (u t : ℝ)) ^ p / (u t : ℝ)))) ∧
    (∃ C_ε : ℝ, 0 < C_ε ∧ ∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      let α : ℝ := 2 / (2 - Real.log 3 / Real.log 2) + 1 / 10
      let f_ε : ℕ → ℝ := fun n => Real.exp (C_ε * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))
      let τ_ε : ℕ → ℕ := fun n => Nat.floor (α * (Nat.log 2 n : ℝ))
      let E_ε : Set ℕ := {n : ℕ | 1 ≤ n ∧ ∀ t ≤ τ_ε n, f_ε n < ((Nat.iterate (collatzShortcutC c) t n : ℕ) : ℝ)}
      ∀ {S x_min : ℕ}, 1 ≤ S → 3 ≤ x_min →
        (collatzShortcutC c)^[S] x_min = x_min →
        (∀ t : ℕ, x_min ≤ (collatzShortcutC c)^[t] x_min) →
        ∀ K t : ℕ, oddCMinShell c ≤ K →
          Real.exp (C_ε * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) < (x_min : ℝ) →
          2 ^ K ≤ (collatzShortcutC c)^[t] x_min → (collatzShortcutC c)^[t] x_min < 2 ^ (K + 1) →
          (collatzShortcutC c)^[t] x_min ∈ E_ε) ∧
    ((collatzShortcutC 5)^[3] 1 = 1 ∧ (collatzShortcutC 5)^[5] 19 = 19) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  obtain ⟨C_ε, hC_pos, hper⟩ := periodic_cycle_superpoly_shell_forced_into_ergodic_exceptional_set_odd_c
  refine ⟨fun _ _ hc hc3 hx hinj =>
      unconditional_nonperiodic_shortcut_orbit_harmonic_convergence_odd_c hc hc3 hx hinj,
    fun _ _ hc hc3 hodd hinj hstep =>
      let ⟨hs, C, hC, hbd⟩ := unconditional_nonperiodic_syracuse_orbit_harmonic_convergence_odd_c hc hc3 hodd hinj hstep
      ⟨hs, ⟨C, hC, hbd⟩, fun p =>
        unconditional_nonperiodic_syracuse_orbit_log_power_harmonic_convergence_odd_c hc hc3 hodd hinj hstep p⟩,
    ⟨C_ε, hC_pos, fun c hc hc3 => (hper c hc hc3).2⟩,
    by decide,
    ⟨false, rfl⟩⟩

end PostTaoBridge.OddCNonperiodicHarmonicConvergenceCore

-- APAF Bioinformatics | OddCNonperiodicHarmonicConvergenceCore.lean | Approved | 2026-12-24
