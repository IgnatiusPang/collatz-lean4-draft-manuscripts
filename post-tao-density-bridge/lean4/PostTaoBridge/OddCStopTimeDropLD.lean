/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import PostTaoBridge.OddCStopTimeRateAndConcentrationBase
import PostTaoBridge.OddCStopTimeShellAndStoppingDefs

/-!
# `3x + c` Stopping-Time Two-Sided Finite-`N` Large Deviations (`PT #316` Drop LD)

Proves the universal deterministic carry bound `syrTupleCP_div_two_pow_le_geom_all_p`
(`C_j / 2^{S_j} ≤ (c / (p - 2)) * (p / 2)^j` for all odd `p ≥ 3`, odd `c ≥ 1`, odd `x`, `j : ℕ`)
and the exact two-sided finite-`N` Everett-Terras stopping-time large-deviation theorem
`three_x_c_drop_stopping_time_lower_and_upper_ld` with `η`-independent carry threshold
`M0DropC c δ = max 4 (2 * Nat.log 2 (2 * c) + 2)`.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCStopTimeDropLD

open scoped BigOperators Classical
open Real
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCKorecOptimalScalingBase
open PostTaoBridge.OddCTrajectoryTubeAndTerrasBase
open PostTaoBridge.OddCStopTimeRateAndConcentrationBase
open PostTaoBridge.OddCStopTimeShellAndStoppingDefs

/-! ## 1. Universal Deterministic Carry Bound & Thresholds -/

/-- Explicit `η`-independent shell threshold for the `3x + c` stopping-time upper tail. -/
def M0DropC (c : ℕ) (_δ : ℝ) : ℕ :=
  max 4 (2 * Nat.log 2 (2 * c) + 2)

lemma M0DropC_spec {c M : ℕ} {δ : ℝ} (hM : M0DropC c δ ≤ M) :
    4 ≤ M ∧ 2 * (c : ℝ) < (2 : ℝ) ^ ((M : ℝ) / 2) := by
  have h4 : 4 ≤ M := le_trans (le_max_left _ _) hM
  have hl : 2 * Nat.log 2 (2 * c) + 2 ≤ M := le_trans (le_max_right _ _) hM
  have hnat : 2 * c < 2 ^ (Nat.log 2 (2 * c) + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * c)
  have hle : ((Nat.log 2 (2 * c) + 1 : ℕ) : ℝ) ≤ (M : ℝ) / 2 := by
    have h1 : 2 * ((Nat.log 2 (2 * c) + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (show 2 * (Nat.log 2 (2 * c) + 1) ≤ M by omega)
    linarith
  refine ⟨h4, ?_⟩
  calc 2 * (c : ℝ) = ((2 * c : ℕ) : ℝ) := by push_cast; ring
    _ < ((2 ^ (Nat.log 2 (2 * c) + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (2 : ℝ) ^ ((Nat.log 2 (2 * c) + 1 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
    _ ≤ (2 : ℝ) ^ ((M : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle

lemma syrValSumP_sub_ge {p c x j r : ℕ}
    (hp : p % 2 = 1) (hc : c % 2 = 1) (hx : x % 2 = 1) (hr : r ≤ j) :
    r ≤ syrValSumP p c x j - syrValSumP p c x (j - r) := by
  have hmono : ∀ a b : ℕ, a ≤ b → b - a ≤ syrValSumP p c x b - syrValSumP p c x a := by
    intro a b hab
    induction hab with
    | refl => simp
    | step h ih =>
        rename_i m
        have hstep : 1 ≤ padicValNat 2 (p * (syrOddStepP p c)^[m] x + c) :=
          (syrOddStepP_spec hp hc (syrOddStepP_iter_odd (k := m) hp hc hx)).1
        have hle_m := syrValSumP_mono (p := p) (c := c) (x := x) h
        rw [syrValSumP_succ_right]; omega
  simpa [show j - (j - r) = r by omega] using hmono (j - r) j (Nat.sub_le j r)

private lemma geom_Icc_gt_one_exact {j : ℕ} {q : ℝ} (hq : 1 < q) :
    ∑ r ∈ Finset.Icc 1 j, q ^ r ≤ (q / (q - 1)) * q ^ j := by
  have hshift : ∑ r ∈ Finset.Icc 1 j, q ^ r = q * ∑ b ∈ Finset.range j, q ^ b := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun r _ => r - 1)
      (fun r hr => by simp only [Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega)
      (fun r1 h1 r2 h2 _ => by simp only [Finset.mem_Icc] at h1 h2; omega)
      (fun b hb => ⟨b + 1, by simp only [Finset.mem_Icc, Finset.mem_range] at hb ⊢; omega, by omega⟩)
      (fun r hr => by
        simp only [Finset.mem_Icc] at hr
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ'])
  rw [hshift, geom_sum_eq hq.ne']
  calc q * ((q ^ j - 1) / (q - 1))
      ≤ q * (q ^ j / (q - 1)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by linarith)) (by linarith)
    _ = (q / (q - 1)) * q ^ j := by ring

/-- Exact universal deterministic carry bound: `C_j / 2^{S_j} ≤ (c / (p - 2)) * (p / 2)^j`
for every odd `p ≥ 3`, odd `c ≥ 1`, odd `x`, and `j : ℕ`. -/
lemma syrTupleCP_div_two_pow_le_geom_all_p {p c x j : ℕ}
    (hp : p % 2 = 1) (hp3 : 3 ≤ p) (hc : c % 2 = 1) (hx : x % 2 = 1) :
    (syrTupleCP p c x j : ℝ) / (2 : ℝ) ^ syrValSumP p c x j ≤
      ((c : ℝ) / ((p : ℝ) - 2)) * ((p : ℝ) / 2) ^ j := by
  have hp_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hshift : (syrTupleCP p c x j : ℝ) / (2 : ℝ) ^ syrValSumP p c x j =
      ((c : ℝ) / (p : ℝ)) * ∑ r ∈ Finset.Icc 1 j,
        (p : ℝ) ^ r / (2 : ℝ) ^ (syrValSumP p c x j - syrValSumP p c x (j - r)) := by
    rw [syrTupleCP_eq_sum]; push_cast
    rw [mul_div_assoc, Finset.sum_div, show ((c : ℝ) / (p : ℝ)) = (c : ℝ) * (1 / (p : ℝ)) by ring,
      mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_bij (s := Finset.range j) (t := Finset.Icc 1 j) (fun i _ => i + 1)
      (fun i hi => by
        rw [Finset.mem_range] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h => by omega)
      (fun r hr => by
        rw [Finset.mem_Icc] at hr
        exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩) ?_
    intro i hi; simp only [Finset.mem_range] at hi
    have hsub_idx : j - 1 - i = j - (i + 1) := by omega
    have hmono := syrValSumP_mono (p := p) (c := c) (x := x) (Nat.sub_le j (i + 1))
    have h2eq : (2 : ℝ) ^ syrValSumP p c x j =
        (2 : ℝ) ^ syrValSumP p c x (j - (i + 1)) *
          (2 : ℝ) ^ (syrValSumP p c x j - syrValSumP p c x (j - (i + 1))) := by
      rw [← pow_add, Nat.add_sub_of_le hmono]
    rw [hsub_idx, h2eq, pow_succ']
    field_simp [hp_pos.ne', (show (2 : ℝ) ^ syrValSumP p c x (j - (i + 1)) ≠ 0 by positivity),
      (show (2 : ℝ) ^ (syrValSumP p c x j - syrValSumP p c x (j - (i + 1))) ≠ 0 by positivity)]
  rw [hshift]
  have hsum : ∑ r ∈ Finset.Icc 1 j,
        (p : ℝ) ^ r / (2 : ℝ) ^ (syrValSumP p c x j - syrValSumP p c x (j - r)) ≤
      ∑ r ∈ Finset.Icc 1 j, ((p : ℝ) / 2) ^ r := Finset.sum_le_sum fun r hr => by
    have hge := syrValSumP_sub_ge (p := p) (c := c) (x := x) hp hc hx (Finset.mem_Icc.mp hr).2
    rw [div_pow]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by norm_num) hge)
  have hgeom := geom_Icc_gt_one_exact (j := j) (q := (p : ℝ) / 2) (by linarith)
  have hcoeff : ((c : ℝ) / (p : ℝ)) * (((p : ℝ) / 2) / ((p : ℝ) / 2 - 1)) =
      (c : ℝ) / ((p : ℝ) - 2) := by
    field_simp [hp_pos.ne', (show (p : ℝ) - 2 ≠ 0 by linarith)]
  calc ((c : ℝ) / (p : ℝ)) * _
      ≤ ((c : ℝ) / (p : ℝ)) * ((((p : ℝ) / 2) / ((p : ℝ) / 2 - 1)) * ((p : ℝ) / 2) ^ j) :=
        mul_le_mul_of_nonneg_left (le_trans hsum hgeom) (by positivity)
    _ = ((c : ℝ) / ((p : ℝ) - 2)) * ((p : ℝ) / 2) ^ j := by rw [← mul_assoc, hcoeff]

lemma odd_shell_card_ratio {M : ℕ} (hM : 1 ≤ M) :
    ((2 ^ (M + 1) - 1 : ℕ) : ℝ) ≤ 4 * ((dyadicOddShell M).card : ℝ) := by
  rw [dyadicOddShell_card hM]
  have hnat : 2 ^ (M + 1) - 1 ≤ 4 * 2 ^ (M - 1) := by
    have h1 : 4 * 2 ^ (M - 1) = 2 ^ (M + 1) := by
      calc 4 * 2 ^ (M - 1) = 2 ^ 2 * 2 ^ (M - 1) := by norm_num
        _ = 2 ^ (2 + (M - 1)) := by rw [← pow_add]
        _ = 2 ^ (M + 1) := by congr 1; omega
    omega
  exact_mod_cast hnat

/-! ## 2. Exact Two-Sided Finite-`N` Stopping-Time LD for `3x + c` -/

private lemma p3_upper_carry_lt_half {c M t x : ℕ} {δ : ℝ}
    (hc : c % 2 = 1) (hxlo : 2 ^ M ≤ x) (hxodd : x % 2 = 1)
    (hδ1 : δ < deltaMaxP 3) (h2t : 2 * t ≤ M) (h2c : 2 * (c : ℝ) < (2 : ℝ) ^ ((M : ℝ) / 2)) :
    (syrTupleCP 3 c x t : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x t < (x : ℝ) ^ (1 - δ) / 2 := by
  have hc0 := syrTupleCP_div_two_pow_le_geom_all_p (p := 3) (c := c) (x := x) (j := t)
    (by decide) (by decide) hc hxodd
  have h32 : ((3 : ℝ) / 2) ^ t ≤ ((3 : ℝ) / 2) ^ ((M : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    have : (t : ℝ) ≤ (M : ℝ) / 2 := by
      have : 2 * (t : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2t
      linarith
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) this
  have hprod : (2 : ℝ) ^ ((M : ℝ) / 2) * ((3 : ℝ) / 2) ^ ((M : ℝ) / 2) =
      (2 : ℝ) ^ (Real.logb 4 3 * (M : ℝ)) := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num), show (2 : ℝ) * (3 / 2) = 3 by norm_num,
      show (M : ℝ) / 2 = (1 / 2) * (M : ℝ) by ring, Real.rpow_mul (by norm_num),
      Real.rpow_mul (by norm_num)]
    congr 1
    have h43 : (4 : ℝ) ^ Real.logb 4 3 = 3 := Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
    have hsq : ((2 : ℝ) ^ Real.logb 4 3) ^ (2 : ℝ) = 3 := by
      rw [← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
        show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, h43]
    calc (3 : ℝ) ^ ((1 : ℝ) / 2) = (((2 : ℝ) ^ Real.logb 4 3) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
          rw [hsq]
      _ = (2 : ℝ) ^ Real.logb 4 3 := by rw [← Real.rpow_mul (by positivity)]; norm_num
  have h3_le : (2 : ℝ) ^ (Real.logb 4 3 * (M : ℝ)) ≤ (x : ℝ) ^ (1 - δ) := by
    have h1 : Real.logb 4 3 < 1 - δ := by rw [deltaMaxP_three_eq] at hδ1; linarith
    have hδ_lt1 : δ < 1 := lt_trans hδ1 (lt_trans p3_deltaMax_lt_quarter (by norm_num))
    calc (2 : ℝ) ^ (Real.logb 4 3 * (M : ℝ))
        ≤ (2 : ℝ) ^ ((1 - δ) * (M : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
      _ = ((2 : ℝ) ^ M) ^ (1 - δ) := by
          rw [← Real.rpow_natCast (2 : ℝ) M, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ ≤ (x : ℝ) ^ (1 - δ) := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hxlo) (by linarith)
  have hc1' : (syrTupleCP 3 c x t : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x t ≤
      (c : ℝ) * ((3 : ℝ) / 2) ^ ((M : ℝ) / 2) := by
    have h1 : ((c : ℝ) / ((3 : ℕ) - 2)) = (c : ℝ) := by norm_num
    rw [h1] at hc0
    exact le_trans hc0 (mul_le_mul_of_nonneg_left h32 (Nat.cast_nonneg c))
  have hlt_c : 2 * (c : ℝ) * ((3 : ℝ) / 2) ^ ((M : ℝ) / 2) < (x : ℝ) ^ (1 - δ) :=
    calc 2 * (c : ℝ) * ((3 : ℝ) / 2) ^ ((M : ℝ) / 2)
        < (2 : ℝ) ^ ((M : ℝ) / 2) * ((3 : ℝ) / 2) ^ ((M : ℝ) / 2) :=
          mul_lt_mul_of_pos_right h2c (by positivity)
      _ = (2 : ℝ) ^ (Real.logb 4 3 * (M : ℝ)) := hprod
      _ ≤ (x : ℝ) ^ (1 - δ) := h3_le
  linarith

/-- Exact two-sided finite-`N` Everett-Terras stopping-time large-deviation bounds for `3x + c`
(all odd `c ≥ 1`, all `δ ∈ (0, 1 - log_4 3)`): zero-carry-loss prefactor-`1` per-step lower
tail and `η`-independent upper tail at `M0DropC c δ`. -/
theorem three_x_c_drop_stopping_time_lower_and_upper_ld {c M t : ℕ} {δ : ℝ}
    (hc : c % 2 = 1) (hc_pos : 1 ≤ c) (hδ0 : 0 < δ) (hδ1 : δ < deltaMaxP 3) :
    (1 ≤ t → (t : ℝ) < δ * gammaCritP 3 * (M : ℝ) →
      (((dyadicOddShell M).filter (fun x => tauDropC c δ x ≤ t)).card : ℝ) ≤
        4 * (t : ℝ) * ((dyadicOddShell M).card : ℝ) *
          Real.exp (-(M : ℝ) * psiStopDrop δ ((t : ℝ) / (M : ℝ)))) ∧
    (δ * gammaCritP 3 * (M : ℝ) < (t : ℝ) → 2 * t ≤ M → M0DropC c δ ≤ M →
      (((dyadicOddShell M).filter (fun x => t < tauDropC c δ x)).card : ℝ) ≤
        64 * ((dyadicOddShell M).card : ℝ) *
          Real.exp (-(M : ℝ) * psiStopDrop δ ((t : ℝ) / (M : ℝ)))) := by
  set b := Real.logb 2 3
  set g3 := gammaCritP 3
  have hb1 : 1 < b := by dsimp [b]; rw [Real.logb]; linarith [p3_log2_bounds.1]
  have hb_lo : (3 : ℝ) / 2 < b := by dsimp [b]; rw [Real.logb]; linarith [p3_log2_bounds.1]
  have hb2 : b < 2 := by dsimp [b]; rw [Real.logb]; linarith [p3_log2_bounds.2.1]
  have hg3_eq : g3 = 1 / (2 - b) := gammaCritP_three_eq
  have hg3_pos : 0 < g3 := gammaCritP_pos (Or.inl rfl)
  have hdg3_lt : δ * g3 < 1 / 2 := by
    have := mul_lt_mul_of_pos_right hδ1 hg3_pos
    linarith [deltaMaxP_mul_gammaCritP (p := 3) (Or.inl rfl)]
  have hpsi := psiStopDrop_properties_and_quad_lower hδ0 hδ1
  constructor
  · intro ht hlt
    have hM_pos_r : (0 : ℝ) < (M : ℝ) := by
      have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      nlinarith [mul_pos hδ0 hg3_pos]
    have hM1 : 1 ≤ M := by exact_mod_cast (by linarith : (0 : ℝ) < (M : ℝ))
    have ht_cap : t < M / 2 + 1 := by
      have hnat : 2 * t < M := by exact_mod_cast (by nlinarith : (2 * t : ℝ) < (M : ℝ))
      omega
    set NM := 2 ^ (M + 1) - 1
    let fj : ℕ → Finset ℕ := fun j =>
      (dyadicOddShell M).filter (fun x => ((syrOddStepP 3 c)^[j] x : ℝ) < (x : ℝ) ^ (1 - δ))
    have hsub : (dyadicOddShell M).filter (fun x => tauDropC c δ x ≤ t) ⊆
        (Finset.Icc 1 t).biUnion fj := fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_biUnion, fj] at hx ⊢
      obtain ⟨j, hj, hdrop⟩ := tauDropC_le_imp_exists ((dyadicOddShell_log2_bounds hx.1).1.symm ▸ ht_cap) hx.2
      exact ⟨j, hj, hx.1, hdrop⟩
    have hj_bd : ∀ j ∈ Finset.Icc 1 t,
        ((fj j).card : ℝ) ≤
          (NM : ℝ) * Real.exp (-(M : ℝ) * psiStopDrop δ ((t : ℝ) / (M : ℝ))) := fun j hj => by
      obtain ⟨hj1, hjt⟩ := Finset.mem_Icc.mp hj
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
      have hjt_r : (j : ℝ) ≤ (t : ℝ) := by exact_mod_cast hjt
      set aj := b + δ * (M : ℝ) / (j : ℝ)
      have haj_gt2 : 2 < aj := by
        have h1 : 1 / g3 < δ * (M : ℝ) / (j : ℝ) := by
          rw [div_lt_div_iff₀ hg3_pos hj_pos]; nlinarith
        have h2 : 1 / g3 = 2 - b := by rw [hg3_eq]; field_simp [(show 2 - b ≠ 0 by linarith)]
        dsimp [aj]; linarith
      set S0 := Nat.floor ((j : ℝ) * aj) + 1
      have hhor : δ * g3 ≤ (1 - δ) / b := by
        have hδ1' : δ < 1 - Real.logb 4 3 := deltaMaxP_three_eq ▸ hδ1
        rw [Real.logb] at hδ1'
        rw [hg3_eq]; dsimp [b]; rw [Real.logb]
        have hlog4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        rw [hlog4] at hδ1'
        have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have h2m : 0 < 2 - Real.log 3 / Real.log 2 := by linarith [p3_log2_bounds.2.1]
        have hl3 : 0 < Real.log 3 / Real.log 2 := by linarith [p3_log2_bounds.1]
        rw [show δ * (1 / (2 - Real.log 3 / Real.log 2)) =
          δ / (2 - Real.log 3 / Real.log 2) by ring, div_le_div_iff₀ h2m hl3]
        have h1' : 2 * δ < 2 - Real.log 3 / Real.log 2 := by
          have := (div_lt_iff₀ (by linarith : 0 < 2 * Real.log 2)).mp
            (by linarith : Real.log 3 / (2 * Real.log 2) < 1 - δ)
          have := (div_lt_iff₀ hl2).mpr (by linarith : Real.log 3 < (2 - 2 * δ) * Real.log 2)
          linarith
        nlinarith
      have hS0_le_M : S0 ≤ M := by
        have hmul : (j : ℝ) * aj = (j : ℝ) * b + δ * (M : ℝ) := by
          dsimp [aj]; field_simp [hj_pos.ne']
        have hjb : (j : ℝ) * b < (1 - δ) * (M : ℝ) := by
          have hb_pos : 0 < b := by linarith
          calc (j : ℝ) * b < (((1 - δ) / b) * (M : ℝ)) * b :=
                mul_lt_mul_of_pos_right (by nlinarith) hb_pos
            _ = (1 - δ) * (M : ℝ) := by field_simp [hb_pos.ne']
        have : Nat.floor ((j : ℝ) * aj) < M := (Nat.floor_lt (by positivity)).mpr (by linarith)
        omega
      have hpow : 2 ^ S0 ≤ NM := le_trans (Nat.pow_le_pow_right (by decide) hS0_le_M) (by
        have := Nat.one_le_pow M 2 (by decide); dsimp [NM]; rw [pow_succ']; omega)
      have hsub_j : fj j ⊆
          (Finset.Icc 1 NM).filter (fun x => x % 2 = 1 ∧ S0 ≤ syrValSumP 3 c x j) := fun x hx => by
        obtain ⟨hx_sh, hdrop⟩ := Finset.mem_filter.mp hx
        have hmem := Finset.mem_filter.mp hx_sh
        have ⟨hxlo, hxhi⟩ := Finset.mem_Ico.mp hmem.1
        have hxodd := hmem.2
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨le_trans (Nat.one_le_pow M 2 (by decide)) hxlo, by dsimp [NM]; omega⟩,
            hxodd, ?_⟩
        by_contra hlt_S
        have haff : (2 : ℝ) ^ syrValSumP 3 c x j * ((syrOddStepP 3 c)^[j] x : ℝ) =
            (3 : ℝ) ^ j * (x : ℝ) + (syrTupleCP 3 c x j : ℝ) := by
          exact_mod_cast syr_affine_identity_general_p 3 c j x (by decide) hc hxodd
        have hC_pos : 0 < (syrTupleCP 3 c x j : ℝ) := by
          exact_mod_cast syrTupleCP_pos (p := 3) (c := c) (x := x) (k := j) hc_pos hj1
        have h2S_le : (2 : ℝ) ^ syrValSumP 3 c x j ≤ (2 : ℝ) ^ ((j : ℝ) * aj) := by
          rw [← Real.rpow_natCast (2 : ℝ)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have h1 : (syrValSumP 3 c x j : ℝ) ≤ (Nat.floor ((j : ℝ) * aj) : ℝ) := by
            exact_mod_cast (show syrValSumP 3 c x j ≤ Nat.floor ((j : ℝ) * aj) by omega)
          exact le_trans h1 (Nat.floor_le (by positivity))
        have h3x_le : (2 : ℝ) ^ ((j : ℝ) * aj) * (x : ℝ) ^ (1 - δ) ≤ (3 : ℝ) ^ j * (x : ℝ) := by
          have hx_pos : (0 : ℝ) < (x : ℝ) := by
            exact_mod_cast le_trans (Nat.one_le_pow M 2 (by decide)) hxlo
          have h2M : (2 : ℝ) ^ (δ * (M : ℝ)) ≤ (x : ℝ) ^ δ := by
            calc (2 : ℝ) ^ (δ * (M : ℝ)) = ((2 : ℝ) ^ M) ^ δ := by
                  rw [← Real.rpow_natCast (2 : ℝ) M, ← Real.rpow_mul (by norm_num)]; congr 1; ring
              _ ≤ (x : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hxlo) hδ0.le
          have h3j : (2 : ℝ) ^ ((j : ℝ) * b) = (3 : ℝ) ^ j := by
            rw [mul_comm, Real.rpow_mul (by norm_num),
              Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), Real.rpow_natCast]
          have hsplit : (2 : ℝ) ^ ((j : ℝ) * aj) = (3 : ℝ) ^ j * (2 : ℝ) ^ (δ * (M : ℝ)) := by
            rw [← h3j, ← Real.rpow_add (by norm_num)]; congr 1
            dsimp [aj]; field_simp [hj_pos.ne']
          rw [hsplit]
          calc (3 : ℝ) ^ j * (2 : ℝ) ^ (δ * (M : ℝ)) * (x : ℝ) ^ (1 - δ)
              ≤ (3 : ℝ) ^ j * (x : ℝ) ^ δ * (x : ℝ) ^ (1 - δ) := by gcongr
            _ = (3 : ℝ) ^ j * (x : ℝ) := by rw [mul_assoc, ← Real.rpow_add hx_pos]; simp
        have hlt_l : (2 : ℝ) ^ syrValSumP 3 c x j * ((syrOddStepP 3 c)^[j] x : ℝ) <
            (2 : ℝ) ^ ((j : ℝ) * aj) * (x : ℝ) ^ (1 - δ) :=
          lt_of_lt_of_le (mul_lt_mul_of_pos_left hdrop (by positivity))
            (mul_le_mul_of_nonneg_right h2S_le (by positivity))
        linarith
      have htail := terras_everett_valsum_upper_tail_of_ge (p := 3) (c := c) (t := j) (S0 := S0)
        (N := NM) (a := aj) (by decide) hc hj1 haj_gt2
        (le_of_lt (by dsimp [S0]; push_cast; exact Nat.lt_floor_add_one _)) hpow
      have hrate_eq : kappaEverett aj * (j : ℝ) = (M : ℝ) * psiStopDrop δ ((j : ℝ) / (M : ℝ)) := by
        unfold psiStopDrop
        have : b + δ / ((j : ℝ) / (M : ℝ)) = aj := by dsimp [aj]; field_simp [hM_pos_r.ne', hj_pos.ne']
        change kappaEverett aj * (j : ℝ) =
          (M : ℝ) * (((j : ℝ) / (M : ℝ)) * kappaEverett (b + δ / ((j : ℝ) / (M : ℝ))))
        rw [this]; field_simp [hM_pos_r.ne']
      have hmono_rate : psiStopDrop δ ((t : ℝ) / (M : ℝ)) ≤ psiStopDrop δ ((j : ℝ) / (M : ℝ)) := by
        rcases eq_or_lt_of_le hjt_r with heq | hlt_jt
        · rw [heq]
        · exact (hpsi.2.1
            ⟨div_pos hj_pos hM_pos_r, (div_lt_iff₀ hM_pos_r).mpr (by linarith)⟩
            ⟨div_pos (by linarith) hM_pos_r, (div_lt_iff₀ hM_pos_r).mpr hlt⟩
            (div_lt_div_of_pos_right hlt_jt hM_pos_r)).le
      exact le_trans (by exact_mod_cast Finset.card_le_card hsub_j)
        (le_trans htail (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (Nat.cast_nonneg _)))
    have hbi : (((dyadicOddShell M).filter (fun x => tauDropC c δ x ≤ t)).card : ℝ) ≤
        ∑ j ∈ Finset.Icc 1 t, ((fj j).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have hsum := Finset.sum_le_sum hj_bd
    rw [Finset.sum_const, Nat.card_Icc, show t + 1 - 1 = t by omega, nsmul_eq_mul] at hsum
    have hNM := odd_shell_card_ratio hM1
    calc _ ≤ (t : ℝ) * ((NM : ℝ) * Real.exp (-(M : ℝ) * psiStopDrop δ ((t : ℝ) / (M : ℝ)))) :=
            le_trans hbi hsum
      _ ≤ (t : ℝ) * ((4 * ((dyadicOddShell M).card : ℝ)) *
            Real.exp (-(M : ℝ) * psiStopDrop δ ((t : ℝ) / (M : ℝ)))) := by gcongr
      _ = 4 * (t : ℝ) * ((dyadicOddShell M).card : ℝ) *
            Real.exp (-(M : ℝ) * psiStopDrop δ ((t : ℝ) / (M : ℝ))) := by ring
  · intro hgt h2t hM0
    obtain ⟨hM4, h2c⟩ := M0DropC_spec hM0
    have hM1 : 1 ≤ M := by omega
    have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have ht1 : 1 ≤ t := by
      exact_mod_cast (by linarith [lt_trans (mul_pos (mul_pos hδ0 hg3_pos) hM_pos_r) hgt] : (0 : ℝ) < (t : ℝ))
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
    set a := b + δ * (M : ℝ) / (t : ℝ)
    have ha_gt : (3 : ℝ) / 2 < a := by dsimp [a]; linarith [div_pos (mul_pos hδ0 hM_pos_r) ht_pos]
    have ha_lt2 : a < 2 := by
      have h1 : δ * (M : ℝ) / (t : ℝ) < 1 / g3 := by rw [div_lt_div_iff₀ ht_pos hg3_pos]; linarith
      have h2 : 1 / g3 = 2 - b := by rw [hg3_eq]; field_simp [(show 2 - b ≠ 0 by linarith)]
      dsimp [a]; linarith
    set S0 := Nat.floor ((t : ℝ) * a) + 3
    have hS0_le : S0 ≤ M + 3 := by
      have ht_r : 2 * (t : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2t
      have : Nat.floor ((t : ℝ) * a) < M := (Nat.floor_lt (by positivity)).mpr (by nlinarith)
      omega
    set Nbig := 2 ^ (M + 3)
    have hpow : 2 ^ S0 ≤ Nbig := Nat.pow_le_pow_right (by decide) hS0_le
    have hsub : (dyadicOddShell M).filter (fun x => t < tauDropC c δ x) ⊆
        (Finset.Icc 1 Nbig).filter (fun x => x % 2 = 1 ∧ syrValSumP 3 c x t < S0) := fun x hx => by
      obtain ⟨hx_sh, hlt_tau⟩ := Finset.mem_filter.mp hx
      have hmem := Finset.mem_filter.mp hx_sh
      have ⟨hxlo, hxhi⟩ := Finset.mem_Ico.mp hmem.1
      have hxodd := hmem.2
      have hcap : t ≤ Nat.log 2 x / 2 + 1 := by rw [(dyadicOddShell_log2_bounds hx_sh).1]; omega
      have hge := lt_tauDropC_imp_ge ht1 hcap hlt_tau
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨le_trans (Nat.one_le_pow M 2 (by decide)) hxlo,
          le_trans (le_of_lt hxhi) (Nat.pow_le_pow_right (by decide) (by omega : M + 1 ≤ M + 3))⟩,
          hxodd, ?_⟩
      by_contra hge_S
      have hS_lb : (t : ℝ) * a + 2 ≤ (syrValSumP 3 c x t : ℝ) := by
        have h1 : (t : ℝ) * a + 2 < (S0 : ℝ) := by
          dsimp [S0]; push_cast; linarith [Nat.lt_floor_add_one ((t : ℝ) * a)]
        linarith [show (S0 : ℝ) ≤ (syrValSumP 3 c x t : ℝ) by exact_mod_cast not_lt.mp hge_S]
      have hx_pos : (0 : ℝ) < (x : ℝ) := by
        exact_mod_cast le_trans (Nat.one_le_pow M 2 (by decide)) hxlo
      have haff : (2 : ℝ) ^ syrValSumP 3 c x t * ((syrOddStepP 3 c)^[t] x : ℝ) =
          (3 : ℝ) ^ t * (x : ℝ) + (syrTupleCP 3 c x t : ℝ) := by
        exact_mod_cast syr_affine_identity_general_p 3 c t x (by decide) hc hxodd
      have hmain : (x : ℝ) * ((3 : ℝ) ^ t / (2 : ℝ) ^ syrValSumP 3 c x t) <
          (x : ℝ) ^ (1 - δ) / 2 := by
        have h3t : (3 : ℝ) ^ t = (2 : ℝ) ^ ((t : ℝ) * b) := by
          rw [mul_comm, Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), Real.rpow_natCast]
        have h2S : 4 * (3 : ℝ) ^ t * (2 : ℝ) ^ (δ * (M : ℝ)) ≤ (2 : ℝ) ^ syrValSumP 3 c x t := by
          have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hS_lb
          rw [Real.rpow_natCast, Real.rpow_add (by norm_num), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num,
            show (t : ℝ) * a = (t : ℝ) * b + δ * (M : ℝ) by dsimp [a]; field_simp [ht_pos.ne'],
            Real.rpow_add (by norm_num), ← h3t] at hr
          linarith
        have hx_d_lt : (x : ℝ) ^ δ < 2 * (2 : ℝ) ^ (δ * (M : ℝ)) := by
          have hδ_lt1 : δ < 1 := lt_trans hδ1 (lt_trans p3_deltaMax_lt_quarter (by norm_num))
          calc (x : ℝ) ^ δ < ((2 : ℝ) ^ (M + 1)) ^ δ :=
                Real.rpow_lt_rpow hx_pos.le (by exact_mod_cast hxhi) hδ0
            _ = (2 : ℝ) ^ δ * (2 : ℝ) ^ (δ * (M : ℝ)) := by
                rw [← Real.rpow_natCast (2 : ℝ) (M + 1), ← Real.rpow_mul (by norm_num),
                  ← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
            _ < 2 * (2 : ℝ) ^ (δ * (M : ℝ)) :=
                mul_lt_mul_of_pos_right (by
                  simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hδ_lt1)
                  (by positivity)
        have hden_lt : 2 * (3 : ℝ) ^ t * (x : ℝ) ^ δ < (2 : ℝ) ^ syrValSumP 3 c x t := by
          linarith [mul_lt_mul_of_pos_left hx_d_lt (by positivity : (0 : ℝ) < 2 * (3 : ℝ) ^ t)]
        rw [show (x : ℝ) ^ (1 - δ) = (x : ℝ) / (x : ℝ) ^ δ by rw [Real.rpow_sub hx_pos, Real.rpow_one],
          show (x : ℝ) / (x : ℝ) ^ δ / 2 = (x : ℝ) / (2 * (x : ℝ) ^ δ) by ring,
          mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_lt_mul_of_pos_left hden_lt hx_pos]
      have hcarry := p3_upper_carry_lt_half hc hxlo hxodd hδ1 h2t h2c
      have hEq : ((syrOddStepP 3 c)^[t] x : ℝ) =
          (x : ℝ) * ((3 : ℝ) ^ t / (2 : ℝ) ^ syrValSumP 3 c x t) +
          (syrTupleCP 3 c x t : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x t := by
        field_simp [(by positivity : (2 : ℝ) ^ syrValSumP 3 c x t ≠ 0)]; linarith
      linarith
    have htail := terras_everett_valsum_lower_tail_shift2 (p := 3) (c := c) (t := t) (N := Nbig)
      (a := a) (by decide) hc ht1 ha_gt ha_lt2 hpow
    have hrate_eq : kappaEverett a * (t : ℝ) = (M : ℝ) * psiStopDrop δ ((t : ℝ) / (M : ℝ)) := by
      unfold psiStopDrop
      have : b + δ / ((t : ℝ) / (M : ℝ)) = a := by dsimp [a]; field_simp [hM_pos_r.ne', ht_pos.ne']
      change kappaEverett a * (t : ℝ) =
        (M : ℝ) * (((t : ℝ) / (M : ℝ)) * kappaEverett (b + δ / ((t : ℝ) / (M : ℝ))))
      rw [this]; field_simp [hM_pos_r.ne']
    have hNbig : (Nbig : ℝ) = 16 * ((dyadicOddShell M).card : ℝ) := by
      rw [dyadicOddShell_card hM1]; dsimp [Nbig]
      have : 2 ^ (M + 3) = 16 * 2 ^ (M - 1) := by
        calc 2 ^ (M + 3) = 2 ^ (4 + (M - 1)) := by congr 1; omega
          _ = 2 ^ 4 * 2 ^ (M - 1) := by rw [pow_add]
          _ = 16 * 2 ^ (M - 1) := by norm_num
      exact_mod_cast this
    calc _ ≤ 4 * (Nbig : ℝ) * Real.exp (-kappaEverett a * (t : ℝ)) :=
            le_trans (by exact_mod_cast Finset.card_le_card hsub) htail
      _ = 64 * ((dyadicOddShell M).card : ℝ) *
            Real.exp (-(M : ℝ) * psiStopDrop δ ((t : ℝ) / (M : ℝ))) := by
            rw [hNbig, show -kappaEverett a * (t : ℝ) = -(M : ℝ) * psiStopDrop δ ((t : ℝ) / (M : ℝ)) by linarith]
            ring

end PostTaoBridge.OddCStopTimeDropLD

/- APAF Bioinformatics | OddCStopTimeDropLD.lean | Approved | 2026-12-28 -/
