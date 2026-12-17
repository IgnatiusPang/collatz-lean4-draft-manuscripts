/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.CycleWordFoundations
import CollatzAnalytic.TwoSwapCutRotation
import CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
import CollatzAnalytic.OneBlockDispersionStripBase
import CollatzAnalytic.Tier3AFrontierProblem
import CollatzAnalytic.ZeroPremiseSubUnitOrbitEntropyBootstrapBase
import CollatzAnalytic.FrontierWitnessSharpCeilingBoxScaleAndDichotomyCore
import CollatzAnalytic.Seam2BoundaryCrossingShortExcursionAndHighAltitudeSplitCore
import CollatzAnalytic.ConditionalTier3AMasterTheoremCore
import CollatzAnalytic.OpenAIComparatorEffectiveABCAndPeriodExponentBridgeCore

/-!
# Parametric `k`-Checkpoint Endpoint Slope Locking & Two-Wall Tier 3A Collapse (`Track 87A`, `#543`)

Unifies `NarrowedSeam1` and `Seam2A_ShortPolynomialPeakExcursions` into one parametric `k`-block
checkpoint survivor bound on `checkpointSurvivorSet k X` without altering or enlarging `#534`'s
`S / 4` split `Seam2B_MacroscopicHighAltitudeResidence`:
1. **`checkpointSurvivorSet` & `ParametricHighAltitudeExclusion`:**
   Defines the finite `k`-checkpoint survivor set inside `[X, 35 * X]` (pinning every step `≤ k * k_B`
   above `X` and every endpoint `r * k_B` for `r ≤ k` below `35 * X`) and proves
   `ParametricHighAltitudeExclusion 1 ↔ Seam2B_MacroscopicHighAltitudeResidence`.
2. **`frontier_cycle_block_endpoint_slope_lock` (`0` Premises):**
   Using only `W.hmin` (`iterShortcut s W.x_min ≥ W.x_min`), endpoint confinement
   `x_t, x_{t+L} ∈ [W.x_min, 35 * W.x_min]` locks `|a * log 3 - L * log 2| ≤ log 35 + L / (3 * x_min)`
   even when intermediate steps climb above `35 * W.x_min`.
3. **`parametric_k_checkpoint_pigeonhole` & `frontier_witness_embeds_into_checkpointSurvivorSet` (`0` Premises):**
   For every `k : ℕ`, if `< S / (2 * (k + 1))` cycle steps exceed `35 * x_min`, at least `S / 2`
   distinct cycle integers embed into `checkpointSurvivorSet k W.x_min`.
4. **`sub_half_checkpoint_survivor_bound_caps_period_and_xmin` & `parametric_tier3a_two_wall_reduction` (`#543`):**
   Pairs the embedding with `OpenAILogTwoDivLogThreeExponentTwo` (`C_x * S^(201/100)`) and
   `OpenAIClassicalABCVariantLt` to reduce `Tier3A_NoNontrivialPositiveCycles` to
   `ParametricHighAltitudeExclusion k` plus a `< X^(100/201)` bound on `checkpointSurvivorSet k X`.
-/

namespace CollatzAnalytic.ParametricCheckpointSeamCollapseCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ConstantGapValleyABCRadicalAndF3SeparationCore
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
open CollatzAnalytic.OneBlockDispersionStripBase
open CollatzAnalytic.Tier3AFrontierProblem
open CollatzAnalytic.ZeroPremiseSubUnitOrbitEntropyBootstrapBase
open CollatzAnalytic.FrontierWitnessSharpCeilingBoxScaleAndDichotomyCore
open CollatzAnalytic.Seam2BoundaryCrossingShortExcursionAndHighAltitudeSplitCore
open CollatzAnalytic.ConditionalTier3AMasterTheoremCore
open CollatzAnalytic.OpenAIComparatorEffectiveABCAndPeriodExponentBridgeCore

/-! ## 1. `checkpointSurvivorSet`, `ParametricHighAltitudeExclusion`, & `k = 1` Equivalence -/

/-- Integers `y ∈ [X, 35 * X]` remaining at or above `X` across `k * k_B` shortcut steps and
returning to `≤ 35 * X` at every checkpoint `r * k_B` (`r ≤ k`, `k_B = hoverBoxScale X 35`). -/
noncomputable def checkpointSurvivorSet (k X : ℕ) : Finset ℕ :=
  let k_B := hoverBoxScale X 35
  (Finset.Icc X (35 * X)).filter (fun y =>
    (∀ s ≤ k * k_B, X ≤ iterShortcut s y) ∧
    (∀ r ≤ k, iterShortcut (r * k_B) y ≤ 35 * X))

/-- Parametric high-altitude exclusion: rules out `FrontierCycleWitness` orbits spending at least
`S / (2 * (k + 1))` steps strictly above `35 * x_min` at Track 80A sharp scales. -/
def ParametricHighAltitudeExclusion (k : ℕ) : Prop :=
  ∀ C_x C_box c_rad : ℝ, 1 ≤ C_x → 0 < C_box → 0 < c_rad →
    ¬ ∃ W : FrontierCycleWitness,
      let m := onesTotal W.S (fun j => (iterShortcut j W.x_min % 2 == 1))
      let W_box := hoverBoxScale W.x_min 35 + 128
      let E_above := (Finset.range W.S).filter (fun t =>
        35 * (W.x_min : ℝ) < (iterShortcut t W.x_min : ℝ))
      2 ≤ W.S ∧
      (W.x_min : ℝ) ≤ C_x * (W.S : ℝ) ^ (201 / 100 : ℝ) ∧
      (W_box : ℝ) ≤ C_box * (Real.log (W.S : ℝ) / Real.log 2) ∧
      c_rad * ((2 : ℝ) ^ W.S) ^ (100 / 101 : ℝ) ≤ (radNat (2 ^ W.S - 3 ^ m) : ℝ) ∧
      (1 / (2 * ((k : ℝ) + 1))) * (W.S : ℝ) ≤ (E_above.card : ℝ)

/-- Exact equivalence at `k = 1`, preserving `#534`'s `S / 4` `Seam2B` split intact. -/
theorem parametricHighAltitudeExclusion_one_iff_seam2B :
    ParametricHighAltitudeExclusion 1 ↔ Seam2B_MacroscopicHighAltitudeResidence := by
  constructor <;> intro h C_x C_box c_rad hCx hCbox hcrad <;>
    rintro ⟨W, hS, hxmin, hbox, hrad, habv⟩
  · apply h C_x C_box c_rad hCx hCbox hcrad
    refine ⟨W, hS, hxmin, hbox, hrad, ?_⟩
    convert habv using 2
    norm_num
  · apply h C_x C_box c_rad hCx hCbox hcrad
    refine ⟨W, hS, hxmin, hbox, hrad, ?_⟩
    convert habv using 2
    norm_num

/-! ## 2. Block-Endpoint Slope Lock Across Arbitrary Interior Excursions (`0` Premises) -/

/-- Endpoint confinement `x_t, x_{t+L} ∈ [W.x_min, 35 * W.x_min]` locks the net odd-step ratio
across any `L`-step block via `W.hmin` alone, with zero upper bounds required at interior steps. -/
theorem frontier_cycle_block_endpoint_slope_lock (W : FrontierCycleWitness) (t L : ℕ) :
    let a := onesTotal L (fun j => (iterShortcut (t + j) W.x_min % 2 == 1))
    3 ^ a * iterShortcut t W.x_min ≤ 2 ^ L * iterShortcut (t + L) W.x_min ∧
    Real.log (iterShortcut (t + L) W.x_min : ℝ) - Real.log (iterShortcut t W.x_min : ℝ) ≤
      (a : ℝ) * Real.log 3 - (L : ℝ) * Real.log 2 + (L : ℝ) / (3 * (W.x_min : ℝ)) ∧
    ((iterShortcut t W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ) →
      (iterShortcut (t + L) W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ) →
      -Real.log 35 - (L : ℝ) / (3 * (W.x_min : ℝ)) ≤ (a : ℝ) * Real.log 3 - (L : ℝ) * Real.log 2 ∧
      (a : ℝ) * Real.log 3 - (L : ℝ) * Real.log 2 ≤ Real.log 35) := by
  intro a
  have ha_eq : a = onesTotal L (fun j => (iterShortcut j (iterShortcut t W.x_min) % 2 == 1)) := by
    dsimp [a]
    congr 1
    ext j
    rw [iterShortcut_add]
  have hmul_raw := (iterShortcut_three_pow_mul_le_two_pow_mul L (iterShortcut t W.x_min)).1
  have hmul : 3 ^ a * iterShortcut t W.x_min ≤ 2 ^ L * iterShortcut (t + L) W.x_min := by
    rwa [← ha_eq, ← iterShortcut_add t L W.x_min] at hmul_raw
  have hxmin_pos : (0 : ℝ) < (W.x_min : ℝ) := by
    exact_mod_cast (by have := W.hx_ge3; omega : 0 < W.x_min)
  have hcard : (((Finset.range L).filter (fun j =>
      iterShortcut (t + j) W.x_min % 2 == 1)).card : ℝ) = (a : ℝ) := by
    clear ha_eq hmul_raw hmul
    exact_mod_cast by
      dsimp [a]
      induction L with
      | zero => simp [onesTotal]
      | succ L ih =>
          rw [Finset.range_add_one, Finset.filter_insert, onesTotal_succ]
          split_ifs with hb
          · rw [Finset.card_insert_of_notMem (by simp), ih]
          · rw [ih]; omega
  have htel : ∑ j ∈ Finset.range L,
      (Real.log (iterShortcut (t + (j + 1)) W.x_min : ℝ) -
        Real.log (iterShortcut (t + j) W.x_min : ℝ)) =
      Real.log (iterShortcut (t + L) W.x_min : ℝ) - Real.log (iterShortcut t W.x_min : ℝ) := by
    simpa [add_zero] using
      (Finset.sum_range_sub (fun j => Real.log (iterShortcut (t + j) W.x_min : ℝ)) L)
  have hterm : ∑ j ∈ Finset.range L,
      (Real.log (iterShortcut (t + (j + 1)) W.x_min : ℝ) -
        Real.log (iterShortcut (t + j) W.x_min : ℝ)) ≤
      ∑ j ∈ Finset.range L,
        ((if iterShortcut (t + j) W.x_min % 2 = 1 then Real.log 3 else 0) +
          (1 / 3 : ℝ) / (iterShortcut (t + j) W.x_min : ℝ) - Real.log 2) := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [show t + (j + 1) = (t + j) + 1 by omega, iterShortcut_succ_right]
    have hx1 : 1 ≤ iterShortcut (t + j) W.x_min :=
      le_trans (by have := W.hx_ge3; omega) (W.hmin (t + j))
    have hst := shortcutStep_log_step_bound hx1
    have h13 : (1 / 3 : ℝ) / (iterShortcut (t + j) W.x_min : ℝ) =
        1 / (3 * (iterShortcut (t + j) W.x_min : ℝ)) := by ring
    have hpos3 : (0 : ℝ) ≤ (1 / 3 : ℝ) / (iterShortcut (t + j) W.x_min : ℝ) := by positivity
    by_cases hodd : iterShortcut (t + j) W.x_min % 2 = 1
    · simp only [hodd, ↓reduceIte] at hst ⊢; linarith
    · simp only [hodd, ↓reduceIte] at hst ⊢; linarith
  have hm_eq : ∑ j ∈ Finset.range L,
      (if iterShortcut (t + j) W.x_min % 2 = 1 then Real.log 3 else 0) = (a : ℝ) * Real.log 3 := by
    have hfil : ∀ j : ℕ, (if iterShortcut (t + j) W.x_min % 2 = 1 then Real.log 3 else 0) =
        if (iterShortcut (t + j) W.x_min % 2 == 1) = true then Real.log 3 else 0 := fun j => by
      by_cases h : iterShortcut (t + j) W.x_min % 2 = 1 <;> simp [h]
    simp_rw [hfil, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
  have h13_sum : ∑ j ∈ Finset.range L, (1 / 3 : ℝ) / (iterShortcut (t + j) W.x_min : ℝ) ≤
      (L : ℝ) / (3 * (W.x_min : ℝ)) := by
    calc ∑ j ∈ Finset.range L, (1 / 3 : ℝ) / (iterShortcut (t + j) W.x_min : ℝ)
        ≤ ∑ _j ∈ Finset.range L, (1 : ℝ) / (3 * (W.x_min : ℝ)) := Finset.sum_le_sum fun j _ => by
          have hge : 3 * (W.x_min : ℝ) ≤ 3 * (iterShortcut (t + j) W.x_min : ℝ) := by
            gcongr; exact_mod_cast W.hmin (t + j)
          rw [show (1 / 3 : ℝ) / (iterShortcut (t + j) W.x_min : ℝ) =
              1 / (3 * (iterShortcut (t + j) W.x_min : ℝ)) by ring]
          exact one_div_le_one_div_of_le (by positivity) hge
      _ = (L : ℝ) / (3 * (W.x_min : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hrec : ∑ j ∈ Finset.range L,
      ((if iterShortcut (t + j) W.x_min % 2 = 1 then Real.log 3 else 0) +
        (1 / 3 : ℝ) / (iterShortcut (t + j) W.x_min : ℝ) - Real.log 2) =
      (a : ℝ) * Real.log 3 - (L : ℝ) * Real.log 2 +
        ∑ j ∈ Finset.range L, (1 / 3 : ℝ) / (iterShortcut (t + j) W.x_min : ℝ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, hm_eq]
    ring
  have hlog_ub : Real.log (iterShortcut (t + L) W.x_min : ℝ) -
      Real.log (iterShortcut t W.x_min : ℝ) ≤
      (a : ℝ) * Real.log 3 - (L : ℝ) * Real.log 2 + (L : ℝ) / (3 * (W.x_min : ℝ)) := by
    linarith
  refine ⟨hmul, hlog_ub, fun hxt hxtL => ?_⟩
  have hxt_pos : (0 : ℝ) < (iterShortcut t W.x_min : ℝ) := by
    exact_mod_cast le_trans (by have := W.hx_ge3; omega) (W.hmin t)
  have hxtL_pos : (0 : ℝ) < (iterShortcut (t + L) W.x_min : ℝ) := by
    exact_mod_cast le_trans (by have := W.hx_ge3; omega) (W.hmin (t + L))
  have hxt_ge : (W.x_min : ℝ) ≤ (iterShortcut t W.x_min : ℝ) := by exact_mod_cast W.hmin t
  have hxtL_ge : (W.x_min : ℝ) ≤ (iterShortcut (t + L) W.x_min : ℝ) := by exact_mod_cast W.hmin (t + L)
  have hlog_diff_lo : -Real.log 35 ≤ Real.log (iterShortcut (t + L) W.x_min : ℝ) -
      Real.log (iterShortcut t W.x_min : ℝ) := by
    have h1 := Real.log_le_log hxmin_pos hxtL_ge
    have h2 := Real.log_le_log hxt_pos hxt
    rw [Real.log_mul (by norm_num) hxmin_pos.ne'] at h2
    linarith
  have hlog_diff_hi : Real.log (iterShortcut (t + L) W.x_min : ℝ) -
      Real.log (iterShortcut t W.x_min : ℝ) ≤ Real.log 35 := by
    have h1 := Real.log_le_log hxtL_pos hxtL
    have h2 := Real.log_le_log hxmin_pos hxt_ge
    rw [Real.log_mul (by norm_num) hxmin_pos.ne'] at h1
    linarith
  have hmulR : ((3 : ℝ) ^ a) * (iterShortcut t W.x_min : ℝ) ≤
      ((2 : ℝ) ^ L) * (iterShortcut (t + L) W.x_min : ℝ) := by exact_mod_cast hmul
  have hlog_mul := Real.log_le_log (by positivity) hmulR
  rw [Real.log_mul (by positivity) hxt_pos.ne', Real.log_mul (by positivity) hxtL_pos.ne',
    Real.log_pow, Real.log_pow] at hlog_mul
  refine ⟨by linarith, by linarith⟩

/-! ## 3. Parametric `k`-Checkpoint Union Bound & `checkpointSurvivorSet` Embedding (`0` Premises) -/

/-- Across any `FrontierCycleWitness`, `W.S ≤ G_ckpt.card + (k + 1) * E_above.card` holds cleanly
for arbitrary step count `k` and checkpoint spacing `Δ`. -/
theorem parametric_k_checkpoint_pigeonhole (W : FrontierCycleWitness) (k Δ : ℕ) :
    let E_above := (Finset.range W.S).filter (fun t =>
      35 * (W.x_min : ℝ) < (iterShortcut t W.x_min : ℝ))
    let G_ckpt := (Finset.range W.S).filter (fun t =>
      ∀ r ≤ k, (iterShortcut (t + r * Δ) W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ))
    W.S ≤ G_ckpt.card + (k + 1) * E_above.card := by
  intro E_above G_ckpt
  let B_bad : Finset ℕ := (Finset.range (k + 1)).biUnion fun r =>
    E_above.image fun e => (e + W.S - (r * Δ) % W.S) % W.S
  have hsub : Finset.range W.S \ G_ckpt ⊆ B_bad := fun t ht => by
    have htm := Finset.mem_sdiff.mp ht
    have ht_lt : t < W.S := Finset.mem_range.mp htm.1
    have hnot : ¬ ∀ r ≤ k, (iterShortcut (t + r * Δ) W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ) := by
      intro hall
      exact htm.2 (Finset.mem_filter.mpr ⟨htm.1, hall⟩)
    push Not at hnot
    rcases hnot with ⟨r, hrk, hgt⟩
    let e := (t + r * Δ) % W.S
    have he_mem : e ∈ E_above := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ W.hS), ?_⟩
      rwa [← iterShortcut_periodic_mod W.hcyc (t + r * Δ)]
    have hrecover : (e + W.S - (r * Δ) % W.S) % W.S = t := by
      let sr := (r * Δ) % W.S
      have hsr_lt : sr < W.S := Nat.mod_lt _ W.hS
      have he_eq : e = (t + sr) % W.S := by
        dsimp [e, sr]
        exact (Nat.add_mod_mod t (r * Δ) W.S).symm
      by_cases hlt : t + sr < W.S
      · have he_val : e = t + sr := by rw [he_eq, Nat.mod_eq_of_lt hlt]
        have he_sub : e + W.S - sr = t + W.S := by omega
        rw [show (r * Δ) % W.S = sr by rfl, he_sub, Nat.add_mod_right, Nat.mod_eq_of_lt ht_lt]
      · have hge : W.S ≤ t + sr := by omega
        have hlt2 : t + sr - W.S < W.S := by omega
        have he_val : e = t + sr - W.S := by
          rw [he_eq, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
        have he_sub : e + W.S - sr = t := by omega
        rw [show (r * Δ) % W.S = sr by rfl, he_sub, Nat.mod_eq_of_lt ht_lt]
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le hrk),
      Finset.mem_image.mpr ⟨e, he_mem, hrecover⟩⟩
  have hB_card : B_bad.card ≤ (k + 1) * E_above.card := by
    calc B_bad.card
        ≤ ∑ _r ∈ Finset.range (k + 1), (E_above.image fun e =>
            (e + W.S - (_r * Δ) % W.S) % W.S).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ Finset.range (k + 1), E_above.card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = (k + 1) * E_above.card := by simp
  have hsplit : W.S = G_ckpt.card + (Finset.range W.S \ G_ckpt).card := by
    have hG_sub : G_ckpt ⊆ Finset.range W.S := Finset.filter_subset _ _
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset hG_sub, Finset.card_range]
  have hsdiff : (Finset.range W.S \ G_ckpt).card ≤ B_bad.card := Finset.card_le_card hsub
  omega

/-- Any `FrontierCycleWitness` with `< S / (2 * (k + 1))` exterior steps embeds over `S / 2`
distinct cycle integers into `checkpointSurvivorSet k W.x_min`. -/
theorem frontier_witness_embeds_into_checkpointSurvivorSet (W : FrontierCycleWitness) (k : ℕ)
    (h_sparse : (((Finset.range W.S).filter (fun t =>
      35 * (W.x_min : ℝ) < (iterShortcut t W.x_min : ℝ))).card : ℝ) <
      (1 / (2 * ((k : ℝ) + 1))) * (W.S : ℝ)) :
    (W.S : ℝ) / 2 < ((checkpointSurvivorSet k W.x_min).card : ℝ) := by
  let k_B := hoverBoxScale W.x_min 35
  let E_above := (Finset.range W.S).filter (fun t =>
    35 * (W.x_min : ℝ) < (iterShortcut t W.x_min : ℝ))
  let G_ckpt := (Finset.range W.S).filter (fun t =>
    ∀ r ≤ k, (iterShortcut (t + r * k_B) W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ))
  have hpigN := parametric_k_checkpoint_pigeonhole W k k_B
  dsimp only at hpigN
  have hpig : (W.S : ℝ) ≤ (G_ckpt.card : ℝ) + ((k : ℝ) + 1) * (E_above.card : ℝ) := by
    dsimp only [E_above, G_ckpt]
    exact_mod_cast hpigN
  have hmul_lt : ((k : ℝ) + 1) * (E_above.card : ℝ) < (1 / 2 : ℝ) * (W.S : ℝ) := by
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    calc ((k : ℝ) + 1) * (E_above.card : ℝ)
        < ((k : ℝ) + 1) * ((1 / (2 * ((k : ℝ) + 1))) * (W.S : ℝ)) :=
          mul_lt_mul_of_pos_left h_sparse hk1_pos
      _ = (1 / 2 : ℝ) * (W.S : ℝ) := by field_simp [hk1_pos.ne']
  have hG_gt : (W.S : ℝ) / 2 < (G_ckpt.card : ℝ) := by linarith
  have hinj : Set.InjOn (fun t => iterShortcut t W.x_min) (G_ckpt : Set ℕ) :=
    (obd_primitive_cycle_injOn W.hS W.hcyc W.hprim).mono
      (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have hmaps : Set.MapsTo (fun t => iterShortcut t W.x_min) (G_ckpt : Set ℕ)
      (checkpointSurvivorSet k W.x_min : Set ℕ) := fun t ht => by
    have htm := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
    have h0R : (iterShortcut t W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ) := by
      simpa using htm 0 (Nat.zero_le k)
    have h0 : iterShortcut t W.x_min ≤ 35 * W.x_min := by exact_mod_cast h0R
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨W.hmin t, h0⟩, fun s _ => ?_, fun r hr => ?_⟩)
    · rw [← iterShortcut_add t s W.x_min]; exact W.hmin (t + s)
    · rw [← iterShortcut_add t (r * k_B) W.x_min]; exact_mod_cast htm r hr
  have hle_R : (G_ckpt.card : ℝ) ≤ ((checkpointSurvivorSet k W.x_min).card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn _ hmaps hinj
  exact lt_of_lt_of_le hG_gt hle_R

/-! ## 4. Period & `x_min` Cap (`OAI Family 382`) + Principal Two-Wall Reduction (`#543`) -/

/-- Any survivor bound `|(checkpointSurvivorSet k X)| ≤ C_k * X^β` with `β < 100 / 201` caps both
`W.S` and `W.x_min` uniformly across all low-exterior `FrontierCycleWitness` under Family `382`. -/
theorem sub_half_checkpoint_survivor_bound_caps_period_and_xmin
    (h_per : OpenAILogTwoDivLogThreeExponentTwo) (k : ℕ) {β C_k : ℝ}
    (hβ0 : 0 ≤ β) (hβ_lt : β < 100 / 201) (hCk : 0 < C_k)
    (h_surv : ∀ X : ℕ, 3 ≤ X → ((checkpointSurvivorSet k X).card : ℝ) ≤ C_k * (X : ℝ) ^ β) :
    ∃ S_max X_max : ℕ, ∀ W : FrontierCycleWitness,
      (1 / (2 * ((k : ℝ) + 1))) * (W.S : ℝ) ≤
        (((Finset.range W.S).filter (fun t =>
          35 * (W.x_min : ℝ) < (iterShortcut t W.x_min : ℝ))).card : ℝ) ∨
      (W.S ≤ S_max ∧ W.x_min ≤ X_max) := by
  have hmu := openai_period_exponent_two_iff_two_three_log_exponent_two.mp h_per
  obtain ⟨C_x, hCx1, hxmin_all⟩ :=
    frontier_witness_sharp_xmin_ceiling_from_irrationality_exp hmu (by norm_num : (0 : ℝ) < 1 / 100)
  let δ : ℝ := 1 - (201 / 100 : ℝ) * β
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let B_const : ℝ := 2 * C_k * C_x ^ β
  have hB_pos : 0 < B_const := by
    have : 0 < C_x ^ β := Real.rpow_pos_of_pos (by linarith) _
    positivity
  obtain ⟨S_max, hS_ge⟩ := exists_nat_ge (B_const ^ (1 / δ) + 1)
  obtain ⟨X_max, hX_ge⟩ := exists_nat_ge (C_x * (S_max : ℝ) ^ (201 / 100 : ℝ) + 1)
  refine ⟨S_max, X_max, fun W => ?_⟩
  by_cases h_hi : (1 / (2 * ((k : ℝ) + 1))) * (W.S : ℝ) ≤
      (((Finset.range W.S).filter (fun t =>
        35 * (W.x_min : ℝ) < (iterShortcut t W.x_min : ℝ))).card : ℝ)
  · exact Or.inl h_hi
  · right
    have h_sparse : (((Finset.range W.S).filter (fun t =>
        35 * (W.x_min : ℝ) < (iterShortcut t W.x_min : ℝ))).card : ℝ) <
        (1 / (2 * ((k : ℝ) + 1))) * (W.S : ℝ) := lt_of_not_ge h_hi
    have hemb := frontier_witness_embeds_into_checkpointSurvivorSet W k h_sparse
    have hsurvW := h_surv W.x_min W.hx_ge3
    have hxminW : (W.x_min : ℝ) ≤ C_x * (W.S : ℝ) ^ (201 / 100 : ℝ) := by
      have h1 := hxmin_all W
      rwa [show (2 : ℝ) + 1 / 100 = 201 / 100 by norm_num] at h1
    have hS_pos : (0 : ℝ) < (W.S : ℝ) := by exact_mod_cast W.hS
    have hx_pos : (0 : ℝ) < (W.x_min : ℝ) := by
      exact_mod_cast (by have := W.hx_ge3; omega : 0 < W.x_min)
    have hrp_x : (W.x_min : ℝ) ^ β ≤ (C_x * (W.S : ℝ) ^ (201 / 100 : ℝ)) ^ β :=
      Real.rpow_le_rpow hx_pos.le hxminW hβ0
    have hmul_pow : (C_x * (W.S : ℝ) ^ (201 / 100 : ℝ)) ^ β =
        C_x ^ β * (W.S : ℝ) ^ ((201 / 100 : ℝ) * β) := by
      rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg hS_pos.le _), ← Real.rpow_mul hS_pos.le]
    have hS_half : (W.S : ℝ) / 2 < C_k * (C_x ^ β * (W.S : ℝ) ^ ((201 / 100 : ℝ) * β)) := by
      calc (W.S : ℝ) / 2 < ((checkpointSurvivorSet k W.x_min).card : ℝ) := hemb
        _ ≤ C_k * (W.x_min : ℝ) ^ β := hsurvW
        _ ≤ C_k * (C_x * (W.S : ℝ) ^ (201 / 100 : ℝ)) ^ β :=
            mul_le_mul_of_nonneg_left hrp_x hCk.le
        _ = C_k * (C_x ^ β * (W.S : ℝ) ^ ((201 / 100 : ℝ) * β)) := by rw [hmul_pow]
    have hS_lt_mul : (W.S : ℝ) < B_const * (W.S : ℝ) ^ ((201 / 100 : ℝ) * β) := by
      dsimp [B_const]; linarith
    have hSp_pos : 0 < (W.S : ℝ) ^ ((201 / 100 : ℝ) * β) := Real.rpow_pos_of_pos hS_pos _
    have hSδ_eq : (W.S : ℝ) ^ δ = (W.S : ℝ) / (W.S : ℝ) ^ ((201 / 100 : ℝ) * β) := by
      dsimp [δ]
      rw [Real.rpow_sub hS_pos, Real.rpow_one]
    have hSδ_lt : (W.S : ℝ) ^ δ < B_const := by
      rw [hSδ_eq]
      exact (div_lt_iff₀ hSp_pos).mpr hS_lt_mul
    have hS_lt_pow : (W.S : ℝ) < B_const ^ (1 / δ) := by
      have hp := Real.rpow_lt_rpow (Real.rpow_nonneg hS_pos.le _) hSδ_lt (one_div_pos.mpr hδ_pos)
      rwa [← Real.rpow_mul hS_pos.le, mul_one_div_cancel hδ_pos.ne', Real.rpow_one] at hp
    have hWS_le : W.S ≤ S_max := by
      have hWR : (W.S : ℝ) ≤ (S_max : ℝ) := hS_lt_pow.le.trans (by linarith)
      exact_mod_cast hWR
    have hSpow_le : (W.S : ℝ) ^ (201 / 100 : ℝ) ≤ (S_max : ℝ) ^ (201 / 100 : ℝ) :=
      Real.rpow_le_rpow hS_pos.le (by exact_mod_cast hWS_le) (by norm_num)
    have hWX_le : W.x_min ≤ X_max := by
      have hXR : (W.x_min : ℝ) ≤ (X_max : ℝ) := by
        calc (W.x_min : ℝ) ≤ C_x * (W.S : ℝ) ^ (201 / 100 : ℝ) := hxminW
          _ ≤ C_x * (S_max : ℝ) ^ (201 / 100 : ℝ) := mul_le_mul_of_nonneg_left hSpow_le (by linarith)
          _ ≤ (X_max : ℝ) := by linarith
      exact_mod_cast hXR
    exact ⟨hWS_le, hWX_le⟩

/-- **Principal Declaration `#543` (`Track 87A`: Parametric `k`-Checkpoint Two-Wall Tier 3A Reduction):**
1. Preserves `#534`'s `S / 4` split intact (`ParametricHighAltitudeExclusion 1 ↔ Seam2B_MacroscopicHighAltitudeResidence`).
2. For any `k : ℕ`, under OpenAI Families `382`–`383`, `ParametricHighAltitudeExclusion k`, and an
   asymptotic `< 100 / 201` bound on `checkpointSurvivorSet k X`, eliminates all large `FrontierCycleWitness`
   above an explicit `X_max` and reduces `Tier3A_NoNontrivialPositiveCycles` to checking `W.x_min ≤ X_max`. -/
theorem parametric_tier3a_two_wall_reduction :
    (ParametricHighAltitudeExclusion 1 ↔ Seam2B_MacroscopicHighAltitudeResidence) ∧
    (∀ (k : ℕ), OpenAILogTwoDivLogThreeExponentTwo → OpenAIClassicalABCVariantLt →
      ParametricHighAltitudeExclusion k →
      ∀ {β C_k : ℝ}, 0 ≤ β → β < 100 / 201 → 0 < C_k →
      (∀ X : ℕ, 3 ≤ X → ((checkpointSurvivorSet k X).card : ℝ) ≤ C_k * (X : ℝ) ^ β) →
      ∃ X_max : ℕ, (∀ W : FrontierCycleWitness, W.x_min ≤ X_max → False) →
        Tier3A_NoNontrivialPositiveCycles) := by
  refine ⟨parametricHighAltitudeExclusion_one_iff_seam2B,
    fun k h_per h_abc h_hi β C_k hβ0 hβ_lt hCk h_surv => ?_⟩
  obtain ⟨_S_max, X_max, hcap⟩ :=
    sub_half_checkpoint_survivor_bound_caps_period_and_xmin h_per k hβ0 hβ_lt hCk h_surv
  refine ⟨X_max, fun h_small => ?_⟩
  by_contra h_neg
  obtain ⟨C_x, C_box, _C_band, c_rad, hCx1, hCbox_pos, _hCband_pos, hcrad_pos,
    W, hS2, hxmin, hbox, hradW, _⟩ :=
    conditional_tier3a_counterexample_normal_form h_per h_abc h_neg
  rcases hcap W with h_abv | ⟨_, hX_le⟩
  · exact h_hi C_x C_box c_rad hCx1 hCbox_pos hcrad_pos ⟨W, hS2, hxmin, hbox, hradW, h_abv⟩
  · exact h_small W hX_le

end CollatzAnalytic.ParametricCheckpointSeamCollapseCore

-- APAF Bioinformatics | ParametricCheckpointSeamCollapseCore.lean | Approved | 2026-12-17
