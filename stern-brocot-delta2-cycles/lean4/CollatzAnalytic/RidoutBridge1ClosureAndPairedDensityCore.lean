/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
import CollatzAnalytic.SwapHypercubeCellTransportContraction
import CollatzAnalytic.ThreeBlockSwapFourierCore
import CollatzAnalytic.SeedInvariantTreeCore
import CollatzAnalytic.Tier3CNoSkippingValleyLadder

/-!
# Conditional Bridge 1 Closure via Ridout & Paired Backward-Tree Density Reductions (`Step 5B`)

Combines `CramerSupermartingaleAndStripThinningCore` with Campaign 27 prepending cell transport
(`SwapHypercubeCellTransportContraction`) and `ballot_cellTV_le_swap3Avg` (`ThreeBlockSwapFourierCore`):

1. **Polynomial-Band Bridge 1 Closure (`ridout_poly_band_closes_cellTV_w1_and_post_meander`):**
   `RidoutStubbornPathBudget (fun L => L ^ 8)` closes `cellTV (a_poly L) L = O(L⁻¹)`, `w1Dist = O(L⁻¹)`,
   and Post-Meander shell sparsity `K^(-3/2 - η) · 2^(H₂(log₃ 2) K)`.
2. **Exponential-Band Bridge 1 Closure (`ridout_exp_band_closes_threshold_a` & monotonicity):**
   `RidoutStubbornPathBudget R_bridge1` closes exponential `cellTV` and `w1Dist` decay (`2^(-γ_tv L)`),
   **Sub-Main Threshold A** `O(2^((H₂(log₃ 2) - δ₀) K))`, and implies the polynomial-band hypothesis.
3. **Paired Backward-Tree Reductions (`DE-0098`):**
   `positive_backward_density_excludes_unbounded_under_almost_all` (`HasPositiveBackwardTreeDensity ∧
   AlmostAllBoundedOrbits → Tier3C_NoUnboundedOrbits`) and `backward_preimage_attains_bounded_minimum`.
-/

namespace CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.SwapHypercubeCore
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore
open CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCellTransportContraction
open CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.SpitzerBallotLowerBoundCore
open CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.Tier3CNoSkippingValleyLadder

/-! ## 1. Arithmetic & Polynomial-Band Closure (`R_fn L = L ^ 8`) -/

lemma sum_ballotLiftIndH_one_pos (L : ℕ) :
    0 < ∑ y : ZMod (2 ^ L), ballotLiftIndH 1 1 L y := by
  let w_all : Fin L → Bool := fun _ => true
  have hw_valid : ballotValidH 1 1 L w_all := by
    intro t
    have hones : onesTotal (t.val + 1) (extendWord L w_all) = t.val + 1 := by
      unfold onesTotal
      have hfilt : (Finset.range (t.val + 1)).filter (fun i => extendWord L w_all i = true) =
          Finset.range (t.val + 1) := by
        rw [Finset.filter_eq_self]
        intro i hi
        have hiL : i < L := lt_of_lt_of_le (Finset.mem_range.mp hi) t.2
        simp only [extendWord, hiL, ↓reduceDIte, w_all]
      rw [hfilt, Finset.card_range]
    rw [hones, Nat.mul_one, Nat.mul_one]
    exact Nat.pow_lt_pow_left (by decide : 2 < 3) (Nat.succ_ne_zero t.val)
  have hsum_eq : (∑ y : ZMod (2 ^ L), ballotLiftIndH 1 1 L y) =
      ((Finset.univ.filter (ballotValidH 1 1 L)).card : ℝ) := by
    unfold ballotLiftIndH; rw [Finset.sum_comm]
    have h1 : ∀ w ∈ Finset.univ.filter (ballotValidH 1 1 L),
        (∑ y : ZMod (2 ^ L), if wordLift L (extendWord L w) = y then (1 : ℝ) else 0) = 1 := by
      intro w _; rw [Finset.sum_eq_single (wordLift L (extendWord L w))]
      · simp
      · intro y _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum_eq]
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨w_all, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_valid⟩⟩)

lemma cellTV_nonneg (a L : ℕ) (μ : ZMod (2 ^ L) → ℝ) : 0 ≤ cellTV a L μ := by
  unfold cellTV; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

lemma pow_eight_le_two_pow_of_ge64 : ∀ n : ℕ, 64 ≤ n → n ^ 8 ≤ 2 ^ n
  | 0, h => by omega
  | n + 1, h => by
      rcases eq_or_lt_of_le h with h64 | hgt
      · have hn : n = 63 := by omega
        subst hn; decide
      · have ih := pow_eight_le_two_pow_of_ge64 n (by omega)
        have hstep : 64 ^ 8 * (n + 1) ^ 8 ≤ 65 ^ 8 * n ^ 8 := by
          rw [← mul_pow, ← mul_pow]
          exact Nat.pow_le_pow_left (by nlinarith) 8
        have h65 : 65 ^ 8 ≤ 2 * 64 ^ 8 := by decide
        have hmul : 64 ^ 8 * (n + 1) ^ 8 ≤ 64 ^ 8 * (2 * n ^ 8) := calc
          64 ^ 8 * (n + 1) ^ 8 ≤ 65 ^ 8 * n ^ 8 := hstep
          _ ≤ (2 * 64 ^ 8) * n ^ 8 := Nat.mul_le_mul_right _ h65
          _ = 64 ^ 8 * (2 * n ^ 8) := by ring
        have h2 : (n + 1) ^ 8 ≤ 2 * n ^ 8 := Nat.le_of_mul_le_mul_left hmul (by decide)
        calc (n + 1) ^ 8 ≤ 2 * n ^ 8 := h2
          _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

lemma rpow_nine_mul_neg_exp_le {δ : ℝ} (hδ : 0 < δ) (L : ℕ) :
    (L : ℝ) ^ 9 * (2 : ℝ) ^ (-δ * (L : ℝ)) ≤ (9 / (δ * Real.log 2)) ^ 9 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := δ * Real.log 2 / 9
  have hc : 0 < c := by positivity
  let u : ℝ := c * (L : ℝ)
  have hu_nn : 0 ≤ u := by positivity
  have hu_exp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hu9 : u ^ 9 ≤ Real.exp (9 * u) := by
    calc u ^ 9 ≤ (Real.exp u) ^ 9 := pow_le_pow_left₀ hu_nn hu_exp 9
      _ = Real.exp ((9 : ℕ) * u) := (Real.exp_nat_mul u 9).symm
      _ = Real.exp (9 * u) := by norm_cast
  have hexp_eq : Real.exp (9 * u) = (2 : ℝ) ^ (δ * (L : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1; dsimp [u, c]; ring
  have hL9 : (L : ℝ) ^ 9 = (9 / (δ * Real.log 2)) ^ 9 * u ^ 9 := by
    dsimp [u, c]; field_simp [hδ.ne', hlog2.ne']
  have hcancel : (2 : ℝ) ^ (δ * (L : ℝ)) * (2 : ℝ) ^ (-δ * (L : ℝ)) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; simp
  calc (L : ℝ) ^ 9 * (2 : ℝ) ^ (-δ * (L : ℝ))
      = (9 / (δ * Real.log 2)) ^ 9 * (u ^ 9 * (2 : ℝ) ^ (-δ * (L : ℝ))) := by rw [hL9]; ring
    _ ≤ (9 / (δ * Real.log 2)) ^ 9 * ((2 : ℝ) ^ (δ * (L : ℝ)) * (2 : ℝ) ^ (-δ * (L : ℝ))) := by
        gcongr; exact hexp_eq ▸ hu9
    _ = (9 / (δ * Real.log 2)) ^ 9 := by rw [hcancel, mul_one]

lemma div_add_sub_one_div_le (x d : ℕ) (hd : 0 < d) : (x + d - 1) / d ≤ x / d + 1 := by
  apply Nat.lt_succ_iff.mp
  rw [Nat.div_lt_iff_lt_mul hd]
  have h1 := Nat.div_add_mod x d
  have h2 := Nat.mod_lt x hd
  have h3 : (x / d + 1).succ * d = d * (x / d) + 2 * d := by rw [Nat.succ_eq_add_one]; ring
  rw [h3]; omega

/-- Logarithmic-depth partition parameter `a_poly L = Nat.log 2 L + 1` (capped at `1` below `32`). -/
def a_poly (L : ℕ) : ℕ := if L < 32 then 1 else Nat.log 2 L + 1

lemma a_poly_bounds {L : ℕ} (hL : 64 ≤ L) :
    1 ≤ a_poly L ∧ L < 3 ^ a_poly L ∧ 3 ^ a_poly L ≤ 3 * L ^ 2 := by
  have ha_eq : a_poly L = Nat.log 2 L + 1 := by unfold a_poly; simp [show ¬ (L < 32) by omega]
  rw [ha_eq]
  have hL_lt : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by decide) L
  have h2_le_L : 2 ^ Nat.log 2 L ≤ L := Nat.pow_log_le_self 2 (by omega)
  have h23 : 2 ^ (Nat.log 2 L + 1) ≤ 3 ^ (Nat.log 2 L + 1) :=
    Nat.pow_le_pow_left (by decide) _
  have h34 : 3 ^ (Nat.log 2 L + 1) ≤ 3 * (2 ^ Nat.log 2 L) ^ 2 := by
    calc 3 ^ (Nat.log 2 L + 1) = 3 * 3 ^ Nat.log 2 L := by rw [pow_succ]; ring
      _ ≤ 3 * 4 ^ Nat.log 2 L := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by decide) _)
      _ = 3 * (2 ^ Nat.log 2 L) ^ 2 := by rw [show 4 = 2 ^ 2 by decide, ← pow_mul, mul_comm 2, pow_mul]
  exact ⟨by omega, lt_of_lt_of_le hL_lt h23, le_trans h34 (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left h2_le_L 2))⟩

/-- **Polynomial-Band Bridge 1 Closure:** `RidoutStubbornPathBudget (fun L => L ^ 8)` yields
`O(L⁻¹)` decay for both `cellTV` and `w1Dist` and closes unconditional-form Post-Meander shell sparsity
`K^(-3/2 - η) · 2^(H₂(log₃ 2) K)`. -/
theorem ridout_poly_band_closes_cellTV_w1_and_post_meander
    (hbud : RidoutStubbornPathBudget (fun L => L ^ 8)) :
    ∃ C_poly : ℝ, 0 < C_poly ∧
      (∀ L : ℕ, 2 ≤ L → cellTV (a_poly L) L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ))) ∧
      (∀ L : ℕ, 2 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ))) ∧
      (∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
        let M : ℕ := Nat.floor (((1 : ℝ) / 4) * Real.logb 2 (K : ℝ))
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
          ballotLiftIndH 1 1 (K + M) x ≤
          (C'' / (((K : ℝ) * Real.sqrt (K : ℝ)) * (K : ℝ) ^ η)) *
            (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ))) := by
  obtain ⟨C_avg, hCavg_pos, L₁, hL1, havg⟩ := swap3Avg_exponential_decay_of_stubborn_budget hbud
  let L_cut := max L₁ 64
  let C_u9 : ℝ := (9 / (bridge1AvgDecayRate * Real.log 2)) ^ 9
  let term : ℕ → ℝ := fun L =>
    2 / (3 ^ a_poly L : ℝ) + cellTV (a_poly L) L (ballotProbH 1 1 L) + (3 ^ a_poly L : ℝ) / (2 ^ L : ℝ)
  let C_pref : ℝ := ∑ L ∈ Finset.Ico 2 L_cut, (L : ℝ) * term L
  have hCpref_nn : 0 ≤ C_pref := Finset.sum_nonneg fun L _ =>
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (add_nonneg (by positivity) (cellTV_nonneg _ _ _)) (by positivity))
  let C_tail : ℝ := 20 + 2 * C_avg * C_u9
  let C_poly : ℝ := max C_tail C_pref + 1
  have hCpoly_pos : 0 < C_poly := by positivity
  have htail_bound : ∀ L : ℕ, L_cut ≤ L → term L ≤ C_tail / (L : ℝ) := by
    intro L hL
    have hL64 : 64 ≤ L := le_trans (le_max_right _ _) hL
    have hL1' : L₁ ≤ L := le_trans (le_max_left _ _) hL
    have hL8 : L ^ 8 ≤ 2 ^ L := pow_eight_le_two_pow_of_ge64 L hL64
    have hL4_pos : 0 < L ^ 4 := pow_pos (by omega) 4
    have hL4_le : L ^ 4 * L ^ 4 ≤ 2 ^ L := by rw [show L ^ 4 * L ^ 4 = L ^ 8 by ring]; exact hL8
    let H := 2 ^ L / L ^ 4
    let R := L ^ 8
    have hH1 : 1 ≤ H := Nat.le_div_iff_mul_le hL4_pos |>.mpr (by nlinarith)
    have hH_le_box : H * L ^ 4 ≤ 2 ^ L := Nat.div_mul_le_self _ _
    have h2L_le_2H : (2 : ℝ) ^ L ≤ 2 * (H : ℝ) * (L : ℝ) ^ 4 := by
      have hdiv : 2 ^ L < (H + 1) * L ^ 4 := by
        have hm := Nat.div_add_mod (2 ^ L) (L ^ 4)
        have hmod := Nat.mod_lt (2 ^ L) hL4_pos
        dsimp [H]; nlinarith
      have hH_le2 : H + 1 ≤ 2 * H := by omega
      have hnat : 2 ^ L ≤ 2 * H * L ^ 4 := le_trans hdiv.le (Nat.mul_le_mul_right _ hH_le2)
      exact_mod_cast hnat
    obtain ⟨ha1, hL_lt_3a, h3a_le⟩ := a_poly_bounds hL64
    have hH_le_div64 : H ≤ 2 ^ L / 64 := Nat.div_le_div_left (by
      calc 64 ≤ 64 ^ 4 := by decide
        _ ≤ L ^ 4 := Nat.pow_le_pow_left hL64 4) (by decide)
    have h2L_ge64 : 64 ^ 8 ≤ 2 ^ L := le_trans (Nat.pow_le_pow_left hL64 8) hL8
    have hdiv_3a : (2 ^ L + 3 ^ a_poly L - 1) / 3 ^ a_poly L ≤ 2 ^ L / 64 + 1 := by
      have h3a_64 : 64 < 3 ^ a_poly L := by omega
      exact le_trans (div_add_sub_one_div_le (2 ^ L) (3 ^ a_poly L) (by omega))
        (Nat.add_le_add_right (Nat.div_le_div_left h3a_64.le (by omega)) 1)
    have hHL : H + (2 ^ L + 3 ^ a_poly L - 1) / 3 ^ a_poly L + 1 ≤ 2 ^ L := by omega
    have hR2 : 2 ≤ R := by dsimp [R]; nlinarith [show 2 ≤ L by omega]
    let ε : ℝ := C_avg * (2 : ℝ) ^ (-bridge1AvgDecayRate * (L : ℝ))
    have hε_nn : 0 ≤ ε := by positivity
    have hcell := ballot_cellTV_le_swap3Avg ha1 hH1 hR2 hL8 hHL (sum_ballotLiftIndH_one_pos L) ε hε_nn
      (fun ξ hne hdist => havg L hL1' ξ hne hdist)
    have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hLr_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
    have h3a_R : (3 ^ a_poly L : ℝ) ≤ 3 * (L : ℝ) ^ 2 := by exact_mod_cast h3a_le
    have hL_lt_3aR : (L : ℝ) ≤ (3 ^ a_poly L : ℝ) := by exact_mod_cast hL_lt_3a.le
    have h2L_ge8R : (L : ℝ) ^ 8 ≤ (2 : ℝ) ^ L := by exact_mod_cast hL8
    have ht1 : 2 / (3 ^ a_poly L : ℝ) ≤ 2 / (L : ℝ) := div_le_div_of_nonneg_left (by norm_num) hLr_pos hL_lt_3aR
    have ht2 : (3 ^ a_poly L : ℝ) / (2 ^ L : ℝ) ≤ 3 / (L : ℝ) := by
      calc (3 ^ a_poly L : ℝ) / (2 ^ L : ℝ) ≤ (3 * (L : ℝ) ^ 2) / (L : ℝ) ^ 8 :=
            div_le_div₀ (by positivity) h3a_R (by positivity) h2L_ge8R
        _ ≤ 3 / (L : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hLr_pos]
            calc (3 * (L : ℝ) ^ 2) * (L : ℝ) = 3 * (L : ℝ) ^ 3 := by ring
              _ ≤ 3 * (L : ℝ) ^ 8 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLr_ge1 (by omega)) (by norm_num)
    have ht3a : ((3 ^ a_poly L : ℝ) / 2) * (2 * (H : ℝ) / (2 ^ L : ℝ)) ≤ 3 / (L : ℝ) := by
      have hH_L4 : (H : ℝ) * (L : ℝ) ^ 4 ≤ (2 : ℝ) ^ L := by exact_mod_cast hH_le_box
      have hH_div : (H : ℝ) / (2 ^ L : ℝ) ≤ 1 / (L : ℝ) ^ 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      calc ((3 ^ a_poly L : ℝ) / 2) * (2 * (H : ℝ) / (2 ^ L : ℝ))
          = (3 ^ a_poly L : ℝ) * ((H : ℝ) / (2 ^ L : ℝ)) := by ring
        _ ≤ (3 * (L : ℝ) ^ 2) * (1 / (L : ℝ) ^ 4) := mul_le_mul h3a_R hH_div (by positivity) (by positivity)
        _ ≤ 3 / (L : ℝ) := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) hLr_pos]
            calc (3 * (L : ℝ) ^ 2) * (L : ℝ) = 3 * (L : ℝ) ^ 3 := by ring
              _ ≤ 3 * (L : ℝ) ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLr_ge1 (by omega)) (by norm_num)
    have ht3b : ((3 ^ a_poly L : ℝ) / 2) * (1 / (2 ^ L : ℝ)) ≤ 2 / (L : ℝ) := by
      calc ((3 ^ a_poly L : ℝ) / 2) * (1 / (2 ^ L : ℝ))
          = (1 / 2 : ℝ) * ((3 ^ a_poly L : ℝ) / (2 ^ L : ℝ)) := by ring
        _ ≤ (1 / 2 : ℝ) * (3 / (L : ℝ)) := mul_le_mul_of_nonneg_left ht2 (by norm_num)
        _ = (3 / 2 : ℝ) / (L : ℝ) := by ring
        _ ≤ 2 / (L : ℝ) := div_le_div_of_nonneg_right (by norm_num) hLr_pos.le
    have ht3c : ((3 ^ a_poly L : ℝ) / 2) * ((2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) ≤ 3 / (L : ℝ) := by
      have hHR_pos : 0 < (H : ℝ) * (R : ℝ) := by positivity
      have hdiv_le : (2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ)) ≤ 2 * (L : ℝ) ^ 4 / (L : ℝ) ^ 8 := by
        rw [div_le_div_iff₀ hHR_pos (by positivity)]
        have hR_eq : (R : ℝ) = (L : ℝ) ^ 8 := by dsimp [R]; push_cast; rfl
        nlinarith [h2L_le_2H]
      calc ((3 ^ a_poly L : ℝ) / 2) * ((2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ)))
          ≤ (3 * (L : ℝ) ^ 2 / 2) * (2 * (L : ℝ) ^ 4 / (L : ℝ) ^ 8) :=
            mul_le_mul (by linarith) hdiv_le (by positivity) (by positivity)
        _ = 3 * (L : ℝ) ^ 6 / (L : ℝ) ^ 8 := by ring
        _ ≤ 3 / (L : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hLr_pos]
            calc (3 * (L : ℝ) ^ 6) * (L : ℝ) = 3 * (L : ℝ) ^ 7 := by ring
              _ ≤ 3 * (L : ℝ) ^ 8 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLr_ge1 (by omega)) (by norm_num)
    have ht4_fac : 1 + (3 ^ a_poly L : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ) ≤ 2 := by
      have hH2 : (H : ℝ) + 1 ≤ 2 * (H : ℝ) := by exact_mod_cast (by omega : H + 1 ≤ 2 * H)
      have hH_L4 : (H : ℝ) * (L : ℝ) ^ 4 ≤ (2 : ℝ) ^ L := by exact_mod_cast hH_le_box
      have hnum_le : (3 ^ a_poly L : ℝ) * ((H : ℝ) + 1) ≤ (2 ^ L : ℝ) := by
        have h6 : (6 : ℝ) ≤ (L : ℝ) ^ 2 := by exact_mod_cast (by nlinarith [hL64] : 6 ≤ L ^ 2)
        calc (3 ^ a_poly L : ℝ) * ((H : ℝ) + 1) ≤ (3 * (L : ℝ) ^ 2) * (2 * (H : ℝ)) :=
              mul_le_mul h3a_R hH2 (by positivity) (by positivity)
          _ = 6 * (L : ℝ) ^ 2 * (H : ℝ) := by ring
          _ ≤ ((L : ℝ) ^ 2 * (L : ℝ) ^ 2) * (H : ℝ) := by
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h6 (by positivity)) (by positivity)
          _ = (H : ℝ) * (L : ℝ) ^ 4 := by ring
          _ ≤ (2 : ℝ) ^ L := hH_L4
      have hdiv1 : (3 ^ a_poly L : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ) ≤ 1 :=
        (div_le_one (by positivity : (0 : ℝ) < (2 ^ L : ℝ))).mpr hnum_le
      linarith
    have ht4 : (1 + (3 ^ a_poly L : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ)) * (R : ℝ) * ε ≤
        2 * C_avg * C_u9 / (L : ℝ) := by
      have hu9 := rpow_nine_mul_neg_exp_le (show 0 < bridge1AvgDecayRate by unfold bridge1AvgDecayRate; positivity) L
      have hRe : (R : ℝ) * ε = (C_avg * ((L : ℝ) ^ 9 * (2 : ℝ) ^ (-bridge1AvgDecayRate * (L : ℝ)))) / (L : ℝ) := by
        dsimp [R, ε]; push_cast; field_simp [hLr_pos.ne']
      have h1 : (R : ℝ) * ε ≤ C_avg * C_u9 / (L : ℝ) := by
        rw [hRe]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu9 hCavg_pos.le) hLr_pos.le
      calc _ ≤ 2 * ((R : ℝ) * ε) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right ht4_fac (by positivity)
        _ ≤ 2 * (C_avg * C_u9 / (L : ℝ)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = 2 * C_avg * C_u9 / (L : ℝ) := by ring
    dsimp [term, C_tail]
    have hsplit : ((3 ^ a_poly L : ℝ) / 2) *
          (2 * (H : ℝ) / (2 ^ L : ℝ) + 1 / (2 ^ L : ℝ) + (2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) =
        ((3 ^ a_poly L : ℝ) / 2) * (2 * (H : ℝ) / (2 ^ L : ℝ)) +
          ((3 ^ a_poly L : ℝ) / 2) * (1 / (2 ^ L : ℝ)) +
          ((3 ^ a_poly L : ℝ) / 2) * ((2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) := by ring
    rw [hsplit] at hcell
    have hsum13 : 2 / (L : ℝ) + 3 / (L : ℝ) + 3 / (L : ℝ) + 2 / (L : ℝ) + 3 / (L : ℝ) ≤ 20 / (L : ℝ) := by
      rw [← add_div, ← add_div, ← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) hLr_pos.le
    have h20 : (20 + 2 * C_avg * C_u9) / (L : ℝ) = 20 / (L : ℝ) + 2 * C_avg * C_u9 / (L : ℝ) := by ring
    linarith only [ht1, ht2, ht3a, ht3b, ht3c, ht4, hcell, hsum13, h20]
  have hterm_all : ∀ L : ℕ, 2 ≤ L → term L ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ)) := by
    intro L hL
    have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    rw [Real.rpow_neg hLr.le, Real.rpow_one, ← div_eq_mul_inv]
    by_cases hcut : L_cut ≤ L
    · have ht := htail_bound L hcut
      have hC : C_tail ≤ C_poly := by dsimp [C_poly]; linarith [le_max_left C_tail C_pref]
      exact ht.trans (div_le_div_of_nonneg_right hC hLr.le)
    · have hmem : L ∈ Finset.Ico 2 L_cut := Finset.mem_Ico.mpr ⟨hL, Nat.lt_of_not_ge hcut⟩
      have hsingle : (L : ℝ) * term L ≤ C_pref :=
        Finset.single_le_sum (f := fun j : ℕ => (j : ℝ) * term j)
          (fun j _ => mul_nonneg (Nat.cast_nonneg _)
            (add_nonneg (add_nonneg (by positivity) (cellTV_nonneg _ _ _)) (by positivity))) hmem
      have ht : term L ≤ C_pref / (L : ℝ) := (le_div_iff₀ hLr).mpr (by linarith)
      have hC : C_pref ≤ C_poly := by dsimp [C_poly]; linarith [le_max_right C_tail C_pref]
      exact ht.trans (div_le_div_of_nonneg_right hC hLr.le)
  have hcell_all : ∀ L : ℕ, 2 ≤ L → cellTV (a_poly L) L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ)) := by
    intro L hL
    have h1 := hterm_all L hL
    have hnn1 : 0 ≤ 2 / (3 ^ a_poly L : ℝ) := by positivity
    have hnn2 : 0 ≤ (3 ^ a_poly L : ℝ) / (2 ^ L : ℝ) := by positivity
    dsimp [term] at h1; linarith
  have hw1_all : ∀ L : ℕ, 2 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ)) := by
    intro L hL
    have hwL := ballotProbH_isProbWeight (sum_ballotLiftIndH_one_pos L)
    have h1 := w1Dist_le_cell_mesh_add_w1CellDist (a_poly L) L hwL
    have h2 := w1CellDist_le_cellTV (a := a_poly L) hwL
    have h3 := hterm_all L hL
    dsimp [term] at h3; linarith
  have hpost := (m_step_prepending_cell_transport_and_log_depth_reduction).2.2.1
    C_poly 1 a_poly hCpoly_pos (by norm_num) hterm_all
  refine ⟨C_poly, hCpoly_pos, hcell_all, hw1_all, ?_⟩
  simpa using hpost

/-! ## 2. Exponential-Band Bridge 1 Closure (`R_bridge1`) & Monotonicity -/

/-- Logarithmic-depth exponential parameter `a_exp L = L / (32 * 10^11)` (capped at `1` below cutoff). -/
def a_exp (L : ℕ) : ℕ := if L < 64 * 10 ^ 11 then 1 else L / (32 * 10 ^ 11)

private lemma div_mul_sub_one_le {L D : ℕ} (hD : 0 < D) :
    (L : ℝ) / (D : ℝ) - 1 ≤ ((L / D : ℕ) : ℝ) := by
  have h1 : L < (L / D) * D + D := by
    have := Nat.div_add_mod L D; have := Nat.mod_lt L hD; nlinarith
  have h1r : (L : ℝ) < ((L / D : ℕ) : ℝ) * (D : ℝ) + (D : ℝ) := by exact_mod_cast h1
  rw [sub_le_iff_le_add, div_le_iff₀ (by exact_mod_cast hD)]; nlinarith

private lemma nat_div_real_le (L D : ℕ) (hD : 0 < D) :
    ((L / D : ℕ) : ℝ) ≤ (L : ℝ) / (D : ℝ) :=
  (le_div_iff₀ (by exact_mod_cast hD)).mpr (by exact_mod_cast Nat.div_mul_le_self L D)

lemma exp_tail_bound_helper {C_avg : ℝ} (hCavg_pos : 0 < C_avg)
    {K L : ℕ} (hK_pos : 0 < K) (hL64 : 64 * K ≤ L)
    (havg : ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < 2 ^ (L / (4 * K)) →
      swap3Avg L ξ ≤ C_avg * (2 : ℝ) ^ (-(1 / (2 * (K : ℝ))) * (L : ℝ))) :
    2 / (3 ^ (L / (32 * K)) : ℝ) + cellTV (L / (32 * K)) L (ballotProbH 1 1 L) +
      (3 ^ (L / (32 * K)) : ℝ) / (2 ^ L : ℝ) ≤
      (20 + 6 * C_avg) * (2 : ℝ) ^ (-(1 / (64 * (K : ℝ))) * (L : ℝ)) := by
  let γ_tv : ℝ := 1 / (64 * (K : ℝ))
  let β_avg : ℝ := 1 / (2 * (K : ℝ))
  let eR := L / (4 * K)
  let eH := L / (8 * K)
  let a := L / (32 * K)
  have h4K : 0 < 4 * K := by omega
  have h8K : 0 < 8 * K := by omega
  have h16K : 0 < 16 * K := by omega
  have h32K : 0 < 32 * K := by omega
  have ha2 : 2 ≤ a := (Nat.le_div_iff_mul_le h32K).mpr (by omega)
  have heR : 16 ≤ eR := (Nat.le_div_iff_mul_le h4K).mpr (by omega)
  have heH : 8 ≤ eH := (Nat.le_div_iff_mul_le h8K).mpr (by omega)
  have h2a : 2 * a ≤ L / (16 * K) := (Nat.le_div_iff_mul_le h16K).mpr (calc
    2 * (L / (32 * K)) * (16 * K) = L / (32 * K) * (32 * K) := by ring
    _ ≤ L := Nat.div_mul_le_self L (32 * K))
  have h3a_le_L16 : 3 ^ a ≤ 2 ^ (L / (16 * K)) := by
    calc 3 ^ a ≤ 4 ^ a := Nat.pow_le_pow_left (by decide) a
      _ = 2 ^ (2 * a) := by rw [show 4 = 2 ^ 2 by decide, ← pow_mul]
      _ ≤ 2 ^ (L / (16 * K)) := Nat.pow_le_pow_right (by decide) h2a
  have heH_le_L : eH ≤ L := Nat.div_le_self _ _
  have heR_le_L : eR ≤ L := Nat.div_le_self _ _
  let H := 2 ^ (L - eH)
  let R := 2 ^ eR
  have hH1 : 1 ≤ H := Nat.one_le_pow _ 2 (by decide)
  have hR2 : 2 ≤ R := le_trans (by decide : 2 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by decide) heR)
  have hRL : R ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) heR_le_L
  have hHL : H + (2 ^ L + 3 ^ a - 1) / 3 ^ a + 1 ≤ 2 ^ L := by
    have h3a9 : 9 ≤ 3 ^ a := le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by decide) ha2)
    have hH_quarter : H ≤ 2 ^ L / 4 := by
      have hsub : L - eH + 2 ≤ L := by omega
      have hpow : 2 ^ (L - eH) * 4 ≤ 2 ^ L := by
        calc 2 ^ (L - eH) * 4 = 2 ^ (L - eH + 2) := by rw [pow_add]; ring
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hsub
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr hpow
    have hdiv3 : (2 ^ L + 3 ^ a - 1) / 3 ^ a ≤ 2 ^ L / 9 + 1 :=
      le_trans (div_add_sub_one_div_le (2 ^ L) (3 ^ a) (by positivity))
        (Nat.add_le_add_right (Nat.div_le_div_left h3a9 (by decide)) 1)
    have h2L36 : 36 ≤ 2 ^ L := le_trans (by decide : 36 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  let ε : ℝ := C_avg * (2 : ℝ) ^ (-β_avg * (L : ℝ))
  have hcell := ballot_cellTV_le_swap3Avg (by omega : 1 ≤ a) hH1 hR2 hRL hHL
    (sum_ballotLiftIndH_one_pos L) ε (by positivity) havg
  let r : ℝ := (L : ℝ) / (K : ℝ)
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := by positivity
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
  have hr64 : 64 ≤ r := by rw [le_div_iff₀ hK_pos_r]; exact_mod_cast hL64
  have hr_le_L : r ≤ (L : ℝ) := div_le_self (Nat.cast_nonneg _) hK_ge1
  have hγ_r : γ_tv * (L : ℝ) = r / 64 := by dsimp [γ_tv, r]; ring
  have hb_r : β_avg * (L : ℝ) = r / 2 := by dsimp [β_avg, r]; ring
  have ha_lb : r / 32 - 1 ≤ (a : ℝ) := by
    have h1 := div_mul_sub_one_le (L := L) h32K
    have h2 : (L : ℝ) / ((32 * K : ℕ) : ℝ) = r / 32 := by push_cast; dsimp [r]; ring
    rw [h2] at h1; exact h1
  have heH_lb : r / 8 - 1 ≤ (eH : ℝ) := by
    have h1 := div_mul_sub_one_le (L := L) h8K
    have h2 : (L : ℝ) / ((8 * K : ℕ) : ℝ) = r / 8 := by push_cast; dsimp [r]; ring
    rw [h2] at h1; exact h1
  have heR_lb : r / 4 - 1 ≤ (eR : ℝ) := by
    have h1 := div_mul_sub_one_le (L := L) h4K
    have h2 : (L : ℝ) / ((4 * K : ℕ) : ℝ) = r / 4 := by push_cast; dsimp [r]; ring
    rw [h2] at h1; exact h1
  have h16_ub : ((L / (16 * K) : ℕ) : ℝ) ≤ r / 16 := by
    have h1 := nat_div_real_le L (16 * K) h16K
    have h2 : (L : ℝ) / ((16 * K : ℕ) : ℝ) = r / 16 := by push_cast; dsimp [r]; ring
    rw [h2] at h1; exact h1
  have heH_ub : (eH : ℝ) ≤ r / 8 := by
    have h1 := nat_div_real_le L (8 * K) h8K
    have h2 : (L : ℝ) / ((8 * K : ℕ) : ℝ) = r / 8 := by push_cast; dsimp [r]; ring
    rw [h2] at h1; exact h1
  have heR_ub : (eR : ℝ) ≤ r / 4 := by
    have h1 := nat_div_real_le L (4 * K) h4K
    have h2 : (L : ℝ) / ((4 * K : ℕ) : ℝ) = r / 4 := by push_cast; dsimp [r]; ring
    rw [h2] at h1; exact h1
  have h2a_ge : (2 : ℝ) ^ (γ_tv * (L : ℝ)) ≤ (3 ^ a : ℝ) := by
    calc (2 : ℝ) ^ (γ_tv * (L : ℝ)) ≤ (2 : ℝ) ^ (a : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hγ_r, hr64, ha_lb])
      _ = (2 ^ a : ℝ) := Real.rpow_natCast 2 a
      _ ≤ (3 ^ a : ℝ) := by exact_mod_cast Nat.pow_le_pow_left (by decide) a
  have ht1 : 2 / (3 ^ a : ℝ) ≤ 2 * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
    calc 2 / (3 ^ a : ℝ) ≤ 2 / (2 : ℝ) ^ (γ_tv * (L : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) h2a_ge
      _ = 2 * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num), neg_mul]
  have h3aR : (3 ^ a : ℝ) ≤ (2 : ℝ) ^ ((L / (16 * K) : ℕ) : ℝ) := by
    calc (3 ^ a : ℝ) = ((3 ^ a : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((2 ^ (L / (16 * K)) : ℕ) : ℝ) := by exact_mod_cast h3a_le_L16
      _ = (2 : ℝ) ^ ((L / (16 * K) : ℕ) : ℝ) := by push_cast; rw [Real.rpow_natCast]
  have ht2 : (3 ^ a : ℝ) / (2 ^ L : ℝ) ≤ (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
    calc (3 ^ a : ℝ) / (2 ^ L : ℝ) ≤ (2 : ℝ) ^ ((L / (16 * K) : ℕ) : ℝ) / (2 ^ L : ℝ) :=
          div_le_div_of_nonneg_right h3aR (by positivity)
      _ = (2 : ℝ) ^ (((L / (16 * K) : ℕ) : ℝ) - (L : ℝ)) := by
          rw [← Real.rpow_natCast 2 L, div_eq_mul_inv, ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
          rfl
      _ ≤ (2 : ℝ) ^ (-γ_tv * (L : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hγ_r, h16_ub, hr_le_L, hr64])
  have hH_eq : (H : ℝ) / (2 ^ L : ℝ) = (2 : ℝ) ^ (-(eH : ℝ)) := by
    dsimp [H]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 (L - eH), ← Real.rpow_natCast 2 L,
      Nat.cast_sub heH_le_L, div_eq_mul_inv, ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; ring
  have ht3a : ((3 ^ a : ℝ) / 2) * (2 * (H : ℝ) / (2 ^ L : ℝ)) ≤ 4 * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
    calc _ = (3 ^ a : ℝ) * ((H : ℝ) / (2 ^ L : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ ((L / (16 * K) : ℕ) : ℝ) * (2 : ℝ) ^ (-(eH : ℝ)) := by
          rw [hH_eq]; exact mul_le_mul_of_nonneg_right h3aR (by positivity)
      _ = (2 : ℝ) ^ (((L / (16 * K) : ℕ) : ℝ) - (eH : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; rfl
      _ ≤ (2 : ℝ) ^ (2 - γ_tv * (L : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hγ_r, heH_lb, h16_ub, hr64])
      _ = 4 * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
          rw [show (2 : ℝ) - γ_tv * (L : ℝ) = (2 : ℝ) + (-γ_tv * (L : ℝ)) by ring, Real.rpow_add (by norm_num)]; norm_num
  have ht3b : ((3 ^ a : ℝ) / 2) * (1 / (2 ^ L : ℝ)) ≤ (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
    calc ((3 ^ a : ℝ) / 2) * (1 / (2 ^ L : ℝ))
        = (1 / 2 : ℝ) * ((3 ^ a : ℝ) / (2 ^ L : ℝ)) := by ring
      _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := mul_le_mul_of_nonneg_left ht2 (by norm_num)
      _ ≤ 1 * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := one_mul _
  have ht3c : ((3 ^ a : ℝ) / 2) * ((2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) ≤ 4 * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
    have hsplit_HR : (2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ)) = (2 : ℝ) ^ ((eH : ℝ) - (eR : ℝ)) := by
      dsimp [H, R]
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 L,
        ← Real.rpow_natCast 2 (L - eH), ← Real.rpow_natCast 2 eR, Nat.cast_sub heH_le_L,
        ← Real.rpow_add (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; ring
    have h3a_half : (3 ^ a : ℝ) / 2 ≤ (2 : ℝ) ^ ((L / (16 * K) : ℕ) : ℝ) := by
      linarith [h3aR, show (0 : ℝ) ≤ (3 ^ a : ℝ) by positivity]
    calc _ ≤ (2 : ℝ) ^ ((L / (16 * K) : ℕ) : ℝ) * (2 : ℝ) ^ ((eH : ℝ) - (eR : ℝ)) := by
          rw [hsplit_HR]; exact mul_le_mul_of_nonneg_right h3a_half (by positivity)
      _ = (2 : ℝ) ^ (((L / (16 * K) : ℕ) : ℝ) + ((eH : ℝ) - (eR : ℝ))) :=
          (Real.rpow_add (by norm_num) _ _).symm
      _ ≤ (2 : ℝ) ^ (2 - γ_tv * (L : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hγ_r, heR_lb, h16_ub, heH_ub, hr64])
      _ = 4 * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
          rw [show (2 : ℝ) - γ_tv * (L : ℝ) = (2 : ℝ) + (-γ_tv * (L : ℝ)) by ring, Real.rpow_add (by norm_num)]; norm_num
  have ht4_fac : 1 + (3 ^ a : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ) ≤ 6 := by
    have hH2 : (H : ℝ) + 1 ≤ 2 * (H : ℝ) := by exact_mod_cast (by omega : H + 1 ≤ 2 * H)
    have hfrac : (3 ^ a : ℝ) * (H : ℝ) / (2 ^ L : ℝ) ≤ 2 := by
      calc (3 ^ a : ℝ) * (H : ℝ) / (2 ^ L : ℝ) = (3 ^ a : ℝ) * ((H : ℝ) / (2 ^ L : ℝ)) := by ring
        _ ≤ (2 : ℝ) ^ ((L / (16 * K) : ℕ) : ℝ) * (2 : ℝ) ^ (-(eH : ℝ)) := by
            rw [hH_eq]; exact mul_le_mul_of_nonneg_right h3aR (by positivity)
        _ = (2 : ℝ) ^ (((L / (16 * K) : ℕ) : ℝ) - (eH : ℝ)) := by
            rw [← Real.rpow_add (by norm_num)]; rfl
        _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [h16_ub, heH_lb, hr64])
        _ = 2 := by norm_num
    have hdiv_eq : (3 ^ a : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ) ≤
        2 * ((3 ^ a : ℝ) * (H : ℝ) / (2 ^ L : ℝ)) := by
      have hnum : (3 ^ a : ℝ) * ((H : ℝ) + 1) ≤ 2 * ((3 ^ a : ℝ) * (H : ℝ)) := by
        nlinarith [show (0 : ℝ) ≤ (3 ^ a : ℝ) by positivity, hH2]
      calc (3 ^ a : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ)
          ≤ (2 * ((3 ^ a : ℝ) * (H : ℝ))) / (2 ^ L : ℝ) := div_le_div_of_nonneg_right hnum (by positivity)
        _ = 2 * ((3 ^ a : ℝ) * (H : ℝ) / (2 ^ L : ℝ)) := by ring
    linarith
  have ht4 : (1 + (3 ^ a : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ)) * (R : ℝ) * ε ≤
      6 * C_avg * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
    have hRe_le : (R : ℝ) * ε ≤ C_avg * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
      calc (R : ℝ) * ε = C_avg * ((2 : ℝ) ^ (eR : ℝ) * (2 : ℝ) ^ (-β_avg * (L : ℝ))) := by
            dsimp [ε, R]; rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 eR]; ring
        _ = C_avg * (2 : ℝ) ^ ((eR : ℝ) - β_avg * (L : ℝ)) := by
            rw [← Real.rpow_add (by norm_num)]; congr 2; ring
        _ ≤ C_avg * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [heR_ub, hb_r, hγ_r, hr64]))
              hCavg_pos.le
    calc _ ≤ 6 * ((R : ℝ) * ε) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right ht4_fac (by positivity)
      _ ≤ 6 * (C_avg * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) := mul_le_mul_of_nonneg_left hRe_le (by norm_num)
      _ = 6 * C_avg * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by ring
  have hsplit : ((3 ^ a : ℝ) / 2) *
        (2 * (H : ℝ) / (2 ^ L : ℝ) + 1 / (2 ^ L : ℝ) + (2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) =
      ((3 ^ a : ℝ) / 2) * (2 * (H : ℝ) / (2 ^ L : ℝ)) +
        ((3 ^ a : ℝ) / 2) * (1 / (2 ^ L : ℝ)) +
        ((3 ^ a : ℝ) / 2) * ((2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) := by ring
  rw [hsplit] at hcell
  have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by positivity
  linarith only [ht1, ht2, ht3a, ht3b, ht3c, ht4, hcell, hpow_nn]

/-- **Exponential-Band Bridge 1 Closure:** `RidoutStubbornPathBudget R_bridge1` yields exponential
decay `2^(-γ_tv L)` of `cellTV` and `w1Dist`, and closes **Sub-Main Threshold A**
`∑ x ∈ [2^K, 2^(K+1)), ballotLiftIndH 1 1 (K + M) x ≤ C' · 2^((H₂(log₃ 2) - δ₀) K)`. -/
theorem ridout_exp_band_closes_threshold_a (hbud : RidoutStubbornPathBudget R_bridge1) :
    ∃ γ_tv C_exp : ℝ, 0 < γ_tv ∧ 0 < C_exp ∧
      (∀ L : ℕ, 1 ≤ L → cellTV (a_exp L) L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
      (∀ L : ℕ, 1 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
      (∃ δ₀ C' : ℝ, 0 < δ₀ ∧ 0 < C' ∧ ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
        let M : ℕ := Nat.floor ((min (1 / 2 : ℝ) (γ_tv / 4)) * (K : ℝ))
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
          ballotLiftIndH 1 1 (K + M) x ≤
          C' * (2 : ℝ) ^ ((binEntropy (Real.log 2 / Real.log 3) - δ₀) * (K : ℝ))) := by
  obtain ⟨C_avg, hCavg_pos, L₁, _, havg⟩ := swap3Avg_exponential_decay_of_stubborn_budget hbud
  let K₁₁ := (10 : ℕ) ^ 11
  let γ_tv : ℝ := 1 / (64 * (10 : ℝ) ^ 11)
  have hγ_pos : 0 < γ_tv := by dsimp [γ_tv]; norm_num
  let L_cut := max L₁ (64 * K₁₁)
  let term : ℕ → ℝ := fun L =>
    2 / (3 ^ a_exp L : ℝ) + cellTV (a_exp L) L (ballotProbH 1 1 L) + (3 ^ a_exp L : ℝ) / (2 ^ L : ℝ)
  let C_pref : ℝ := ∑ L ∈ Finset.Ico 1 L_cut, term L * (2 : ℝ) ^ (γ_tv * (L : ℝ))
  have hCpref_nn : 0 ≤ C_pref := Finset.sum_nonneg fun L _ =>
    mul_nonneg (add_nonneg (add_nonneg (by positivity) (cellTV_nonneg _ _ _)) (by positivity)) (by positivity)
  let C_tail : ℝ := 20 + 6 * C_avg
  let C_exp : ℝ := max C_tail C_pref + 1
  have hCexp_pos : 0 < C_exp := by positivity
  have htail_bound : ∀ L : ℕ, L_cut ≤ L → term L ≤ C_tail * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
    intro L hL
    have hL64 : 64 * K₁₁ ≤ L := le_trans (le_max_right _ _) hL
    have ha_eq : a_exp L = L / (32 * K₁₁) := by
      unfold a_exp
      split_ifs with hlt
      · exact absurd hlt (not_lt.mpr hL64)
      · rfl
    have hK_eq : (K₁₁ : ℝ) = (10 : ℝ) ^ 11 := by dsimp [K₁₁]; norm_num
    have havg' : ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < 2 ^ (L / (4 * K₁₁)) →
        swap3Avg L ξ ≤ C_avg * (2 : ℝ) ^ (-(1 / (2 * (K₁₁ : ℝ))) * (L : ℝ)) := by
      intro ξ hne hdist
      have h0 := havg L (le_trans (le_max_left _ _) hL) ξ hne hdist
      rwa [show -(1 / (2 * (K₁₁ : ℝ))) * (L : ℝ) = -bridge1AvgDecayRate * (L : ℝ) by
        unfold bridge1AvgDecayRate; rw [hK_eq]]
    have hhelper := exp_tail_bound_helper hCavg_pos (show 0 < K₁₁ by dsimp [K₁₁]; positivity) hL64 havg'
    rw [← ha_eq] at hhelper
    have hγ_eq : -(1 / (64 * (K₁₁ : ℝ))) * (L : ℝ) = -γ_tv * (L : ℝ) := by
      dsimp [γ_tv]; rw [hK_eq]
    dsimp [term, C_tail]
    rwa [← hγ_eq]
  have hterm_all : ∀ L : ℕ, 1 ≤ L → term L ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
    intro L hL
    have hcancel : (2 : ℝ) ^ (γ_tv * (L : ℝ)) * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; simp
    by_cases hcut : L_cut ≤ L
    · have ht := htail_bound L hcut
      have hC : C_tail ≤ C_exp := by dsimp [C_exp]; linarith [le_max_left C_tail C_pref]
      exact ht.trans (mul_le_mul_of_nonneg_right hC (by positivity))
    · have hmem : L ∈ Finset.Ico 1 L_cut := Finset.mem_Ico.mpr ⟨hL, Nat.lt_of_not_ge hcut⟩
      have hsingle : term L * (2 : ℝ) ^ (γ_tv * (L : ℝ)) ≤ C_pref :=
        Finset.single_le_sum (f := fun j : ℕ => term j * (2 : ℝ) ^ (γ_tv * (j : ℝ)))
          (fun j _ => mul_nonneg (add_nonneg (add_nonneg (by positivity) (cellTV_nonneg _ _ _)) (by positivity)) (by positivity)) hmem
      have ht : term L ≤ C_pref * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
        calc term L = (term L * (2 : ℝ) ^ (γ_tv * (L : ℝ))) * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
              rw [mul_assoc, hcancel, mul_one]
          _ ≤ C_pref * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := mul_le_mul_of_nonneg_right hsingle (by positivity)
      have hC : C_pref ≤ C_exp := by dsimp [C_exp]; linarith [le_max_right C_tail C_pref]
      exact ht.trans (mul_le_mul_of_nonneg_right hC (by positivity))
  have hcell_all : ∀ L : ℕ, 1 ≤ L → cellTV (a_exp L) L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
    intro L hL
    have hnn1 : 0 ≤ 2 / (3 ^ a_exp L : ℝ) := by positivity
    have hnn2 : 0 ≤ (3 ^ a_exp L : ℝ) / (2 ^ L : ℝ) := by positivity
    calc cellTV (a_exp L) L (ballotProbH 1 1 L)
        ≤ 2 / (3 ^ a_exp L : ℝ) + cellTV (a_exp L) L (ballotProbH 1 1 L) := le_add_of_nonneg_left hnn1
      _ ≤ 2 / (3 ^ a_exp L : ℝ) + cellTV (a_exp L) L (ballotProbH 1 1 L) + (3 ^ a_exp L : ℝ) / (2 ^ L : ℝ) :=
          le_add_of_nonneg_right hnn2
      _ ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := hterm_all L hL
  have hw1_all : ∀ L : ℕ, 1 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
    intro L hL
    have hwL := ballotProbH_isProbWeight (sum_ballotLiftIndH_one_pos L)
    have h1 := w1Dist_le_cell_mesh_add_w1CellDist (a_exp L) L hwL
    have h2 := w1CellDist_le_cellTV (a := a_exp L) hwL
    calc w1Dist L (ballotProbH 1 1 L)
        ≤ 2 / (3 ^ a_exp L : ℝ) + w1CellDist (a_exp L) L (ballotProbH 1 1 L) + (3 ^ a_exp L : ℝ) / (2 ^ L : ℝ) := h1
      _ ≤ 2 / (3 ^ a_exp L : ℝ) + cellTV (a_exp L) L (ballotProbH 1 1 L) + (3 ^ a_exp L : ℝ) / (2 ^ L : ℝ) :=
          add_le_add (add_le_add le_rfl h2) le_rfl
      _ ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := hterm_all L hL
  exact ⟨γ_tv, C_exp, hγ_pos, hCexp_pos, hcell_all, hw1_all,
    (m_step_prepending_cell_transport_and_log_depth_reduction).2.2.2 C_exp γ_tv a_exp hCexp_pos hγ_pos hterm_all⟩

theorem ridout_budget_eventual_mono {R₁ R₂ : ℕ → ℕ}
    (hmono : ∃ L_m : ℕ, ∀ L : ℕ, L_m ≤ L → R₁ L ≤ R₂ L)
    (hbud : RidoutStubbornPathBudget R₂) : RidoutStubbornPathBudget R₁ := by
  obtain ⟨L_m, hLm⟩ := hmono
  obtain ⟨L₀, hL₀⟩ := hbud
  exact ⟨max L₀ L_m, fun L hL ξ hξ hdist => hL₀ L (le_trans (le_max_left _ _) hL) ξ hξ
    (lt_of_lt_of_le hdist (hLm L (le_trans (le_max_right _ _) hL)))⟩

private lemma pow_eight_le_two_pow_div {D L : ℕ} (hD_pos : 0 < D) (hD_ub : D ≤ 2 ^ 39)
    (hL : 750 * D ≤ L) : L ^ 8 ≤ 2 ^ (L / D) := by
  let m := L / D
  have hm_ge : 750 ≤ m := (Nat.le_div_iff_mul_le hD_pos).mpr (mul_comm 750 D ▸ hL)
  have hL_lt : L ≤ D * (m + 1) := by
    have h1 : D * m + L % D = L := Nat.div_add_mod L D
    have h2 : L % D < D := Nat.mod_lt L hD_pos
    have h3 : D * (m + 1) = D * m + D := by ring
    omega
  have hD8 : D ^ 8 ≤ 2 ^ 312 := calc
    D ^ 8 ≤ (2 ^ 39) ^ 8 := Nat.pow_le_pow_left hD_ub 8
    _ = 2 ^ 312 := by rw [← pow_mul]
  have hm8 : (m + 1) ^ 8 ≤ 2 ^ (m - 312) := by
    have hge : 64 ≤ m - 320 := by omega
    have h1 := pow_eight_le_two_pow_of_ge64 (m - 320) hge
    have hm_le : m + 1 ≤ 2 * (m - 320) := by omega
    calc (m + 1) ^ 8 ≤ (2 * (m - 320)) ^ 8 := Nat.pow_le_pow_left hm_le 8
      _ = 2 ^ 8 * (m - 320) ^ 8 := by rw [mul_pow]
      _ ≤ 2 ^ 8 * 2 ^ (m - 320) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (m - 312) := by rw [← pow_add, show 8 + (m - 320) = m - 312 by omega]
  calc L ^ 8 ≤ (D * (m + 1)) ^ 8 := Nat.pow_le_pow_left hL_lt 8
    _ = D ^ 8 * (m + 1) ^ 8 := by rw [mul_pow]
    _ ≤ 2 ^ 312 * 2 ^ (m - 312) := Nat.mul_le_mul hD8 hm8
    _ = 2 ^ m := by rw [← pow_add, show 312 + (m - 312) = m by omega]

theorem ridout_bridge1_implies_poly_band (hbud : RidoutStubbornPathBudget R_bridge1) :
    RidoutStubbornPathBudget (fun L => L ^ 8) := by
  refine ridout_budget_eventual_mono ⟨750 * (4 * 10 ^ 11), fun L hL => ?_⟩ hbud
  exact pow_eight_le_two_pow_div (by norm_num) (by norm_num) hL

/-! ## 3. Paired Backward-Tree Density Reductions (`DE-0098`) -/

/-- **Paired Backward-Tree Positive-Density Hypothesis (`DE-0098`):**
Every backward Collatz-closed set containing a coprime-to-`3` seed has positive asymptotic
natural density in `[1, X]`. -/
def HasPositiveBackwardTreeDensity : Prop :=
  ∀ S : ℕ → Prop, IsBackwardCollatzClosed S →
    (∃ x₀ : ℕ, 1 ≤ x₀ ∧ x₀ % 3 ≠ 0 ∧ S x₀) →
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → c * (X : ℝ) ≤ (seedReachCount S X : ℝ)

/-- **Almost-All Bounded Shortcut Orbits:** `UnboundedOrbit` has natural density `0`. -/
def AlmostAllBoundedOrbits : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    (seedReachCount UnboundedOrbit X : ℝ) ≤ ε * (X : ℝ)

/-- Positive backward-tree density combined with almost-all bounded orbits excludes all unbounded
shortcut orbits (`Tier3C_NoUnboundedOrbits`). -/
theorem positive_backward_density_excludes_unbounded_under_almost_all
    (hpos : HasPositiveBackwardTreeDensity) (haa : AlmostAllBoundedOrbits) :
    Tier3C_NoUnboundedOrbits := by
  intro x₀ hx₀
  by_contra hnot
  push Not at hnot
  have hunb : UnboundedOrbit x₀ := hnot
  obtain ⟨x₁, hx1, hx1_3, hunb1, _⟩ := unbounded_orbit_exists_coprime3_seed hx₀ hunb
  have hclosed : IsBackwardCollatzClosed UnboundedOrbit := by
    refine ⟨fun n _ hn => ?_, fun m _ hm hm3 => ?_⟩
    · have hr : ReachesSeed n (2 * n) := by
        refine ⟨1, ?_⟩
        have hstep : shortcutStep (2 * n) = n := by unfold shortcutStep; simp [show (2 * n) % 2 = 0 by omega]
        simpa [iterShortcut] using hstep
      exact unboundedOrbit_of_reachesSeed hr hn
    · have hr : ReachesSeed m ((2 * m - 1) / 3) := by
        refine ⟨1, ?_⟩
        have hstep : shortcutStep ((2 * m - 1) / 3) = m := by
          unfold shortcutStep
          have hodd : ((2 * m - 1) / 3) % 2 ≠ 0 := by omega
          simp only [hodd, ↓reduceIte]; omega
        simpa [iterShortcut] using hstep
      exact unboundedOrbit_of_reachesSeed hr hm
  obtain ⟨c, hc_pos, X₀, hX₀⟩ := hpos UnboundedOrbit hclosed ⟨x₁, hx1, hx1_3, hunb1⟩
  obtain ⟨X₁, hX₁⟩ := haa (c / 2) (by positivity)
  let X := max (max X₀ X₁) 1
  have hlo := hX₀ X (le_trans (le_max_left _ _) (le_max_left _ _))
  have hhi := hX₁ X (le_trans (le_max_right _ _) (le_max_left _ _))
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (le_max_right (max X₀ X₁) 1 : 1 ≤ X)
  nlinarith

theorem backward_preimage_attains_bounded_minimum (a : ℕ) (ha : 1 ≤ a) :
    ∃ m_a : ℕ, 1 ≤ m_a ∧ m_a ≤ a ∧ m_a % 3 ≠ 2 ∧ ReachesSeed a m_a ∧
      (∀ n : ℕ, 1 ≤ n → ReachesSeed a n → m_a ≤ n) := by
  have hex : ∃ n : ℕ, 1 ≤ n ∧ ReachesSeed a n := ⟨a, ha, 0, rfl⟩
  classical
  let m_a := Nat.find hex
  have hm_spec : 1 ≤ m_a ∧ ReachesSeed a m_a := Nat.find_spec hex
  have hm_min : ∀ n : ℕ, 1 ≤ n → ReachesSeed a n → m_a ≤ n := fun n hn1 hreach =>
    Nat.find_min' hex ⟨hn1, hreach⟩
  have hm_le_a : m_a ≤ a := hm_min a ha ⟨0, rfl⟩
  have hm_mod3 : m_a % 3 ≠ 2 := by
    intro hmod2
    have hm2 : 3 * (m_a / 3) + 2 = m_a := by omega
    let u' := (2 * m_a - 1) / 3
    have hu'_eq : 3 * u' + 1 = 2 * m_a := by dsimp [u']; omega
    have hu'_odd : u' % 2 = 1 := by omega
    have hu'_pos : 1 ≤ u' := by omega
    have hu'_lt : u' < m_a := by omega
    have hstep : shortcutStep u' = m_a := by
      unfold shortcutStep
      have hne : u' % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]; omega
    have hreach_u' : ReachesSeed a u' := by
      rcases hm_spec.2 with ⟨t, ht⟩
      exact ⟨t + 1, by simpa [iterShortcut, hstep] using ht⟩
    have hle := hm_min u' hu'_pos hreach_u'
    omega
  exact ⟨m_a, hm_spec.1, hm_le_a, hm_mod3, hm_spec.2, hm_min⟩

end CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore

-- APAF Bioinformatics | RidoutBridge1ClosureAndPairedDensityCore.lean | Approved | 2026-12-11
