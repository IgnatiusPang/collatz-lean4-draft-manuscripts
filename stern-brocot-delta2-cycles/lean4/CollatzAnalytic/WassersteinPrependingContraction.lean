/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.LowPassFourierCore
import CollatzAnalytic.LowPassBallotTeleportationAndMartingale
import CollatzAnalytic.LinearDefectPolyBoxExclusion
import CollatzAnalytic.BidirectionalEntropyHeight
import CollatzAnalytic.BidirectionalSubwordCollisionVise
import CollatzAnalytic.SharpEntropyValleyAndCarryModes
import CollatzAnalytic.SpitzerBallotRenewalAndMeanderBound
import CollatzAnalytic.WassersteinIntervalCore
import CollatzAnalytic.WassersteinAntipodalCore

/-!
# Non-Fourier Real-Line Wasserstein-1 Prepending Contraction & `3`-Adic TV Reduction (`Track 26A`)

1. `real_line_prepending_lift_and_wasserstein_contraction`: exact real-line prepending geometry,
   Kantorovich-Rubinstein `W₁` 1-step contraction (`1/3` scaling), and `H = 1` even-branch vanishing.
2. `antipodal_appending_exact_half_wasserstein_and_mod3_contraction`: exact antipodal `1/2` halving of
   `w1Dist` and `mod3TV` (`1/4` for `mod3L2Sq`) across infinitely many `L`.
3. `wasserstein_tent_threshold_a_and_three_adic_tv_reduction`: zero-Fourier 1-Lipschitz tent-function
   short-interval bound, exponential Threshold A & post-Meander `K^(-3/2 - η)` reductions, `m`-step
   unrolling, and explicit `> 2 ^ 27` witness (`K₀ = 20, M₀ = 10`).
-/

namespace CollatzAnalytic.WassersteinPrependingContraction

open scoped BigOperators
open Real
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.LowPassBallotTeleportationAndMartingale
open CollatzAnalytic.LinearDefectPolyBoxExclusion
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.SpitzerBallotCore
open CollatzAnalytic.SharpEntropyValleyAndCarryModes
open CollatzAnalytic.SpitzerBallotRenewalAndMeanderBound
open CollatzAnalytic.WassersteinIntervalCore
open CollatzAnalytic.WassersteinAntipodalCore

export CollatzAnalytic.WassersteinIntervalCore
  (IsOneLip gridPt expectGrid unifGrid IsProbWeight w1Dist oddBranchR tentFunc
   mod3Mass mod3BranchMass mod3TV mod3L2Sq ballotProbH)

export CollatzAnalytic.WassersteinAntipodalCore (ballotProb)

/-! ## 1. Principal Declaration 1: Real-Line Prepending Lift & `W₁` Contraction -/

/-- **Principal Declaration 1 (`real_line_prepending_lift_and_wasserstein_contraction`):**
Formalises the exact real-line 3-branch prepending lift on `[0, 1]`, the 1-step
Kantorovich-Rubinstein `W₁` contraction inequality with strict `1/3` odd-branch scaling, and
the `H = 1` even-branch vanishing (`p₀ = 0, p₁ = 1`). -/
theorem real_line_prepending_lift_and_wasserstein_contraction :
    (∀ (L : ℕ) (x : ZMod (2 ^ L)),
      gridPt (L + 1) (mulTwoLift L x) = gridPt L x ∧
      gridPt (L + 1) (oddPrependLift L x) =
        (gridPt L x + (oddBranchR L x : ℝ)) / 3 - 1 / (3 * (2 ^ (L + 1) : ℝ)) ∧
      oddBranchR L x < 3) ∧
    (∀ (L numH denH : ℕ), 2 * denH < numH →
      0 < ∑ y : ZMod (2 ^ (L + 1)), ballotLiftIndH numH denH (L + 1) y →
      let M₀ : ℝ := ∑ x : ZMod (2 ^ L), ballotLiftIndH numH (2 * denH) L x
      let M₁ : ℝ := ∑ x : ZMod (2 ^ L), ballotLiftIndH (3 * numH) (2 * denH) L x
      let p₀ : ℝ := M₀ / (M₀ + M₁)
      let p₁ : ℝ := M₁ / (M₀ + M₁)
      let μ₀ : ZMod (2 ^ L) → ℝ :=
        if M₀ = 0 then (fun _ => 1 / (2 ^ L : ℝ)) else ballotProbH numH (2 * denH) L
      let μ₁ : ZMod (2 ^ L) → ℝ :=
        if M₁ = 0 then (fun _ => 1 / (2 ^ L : ℝ)) else ballotProbH (3 * numH) (2 * denH) L
      let w_r : ℕ → ℝ := fun r => mod3BranchMass L μ₁ r
      let ν_r : ℕ → ZMod (2 ^ L) → ℝ := fun r x =>
        if w_r r = 0 then (1 / (2 ^ L : ℝ)) else if oddBranchR L x = r then μ₁ x / w_r r else 0
      w1Dist (L + 1) (ballotProbH numH denH (L + 1)) ≤
        p₀ * (w1Dist L μ₀ + 1 / (2 ^ (L + 1) : ℝ)) +
        p₁ * ((1 / 3 : ℝ) * (∑ r ∈ Finset.range 3, w_r r * w1Dist L (ν_r r)) +
              (∑ r ∈ Finset.range 3, |w_r r - 1 / 3|) + 2 / (2 ^ L : ℝ))) ∧
    (∀ (L : ℕ) (x : ZMod (2 ^ L)), ballotLiftIndH 1 1 (L + 1) (mulTwoLift L x) = 0) := by
  refine ⟨fun L x => ⟨mulTwoLift_gridPt_eq L x, oddPrependLift_gridPt_eq L x, oddBranchR_lt_three L x⟩,
    one_step_w1_contraction_aux, fun L x => ?_⟩
  unfold ballotLiftIndH
  refine Finset.sum_eq_zero fun w hw => ?_
  have hw_f : ballotValidH 1 1 (L + 1) w := (Finset.mem_filter.mp hw).2
  have h0 := hw_f ⟨0, Nat.succ_pos L⟩
  simp only [Nat.mul_one, zero_add, pow_one] at h0
  by_cases hres : wordLift (L + 1) (extendWord (L + 1) w) = mulTwoLift L x
  · have hm : (wordLift (L + 1) (extendWord (L + 1) w)).val % 2 = 0 := by
      rw [hres]; exact mulTwoLift_mod_two L x
    have hbit0 : w 0 = false := by
      have hlt : 0 < L + 1 := Nat.succ_pos L
      have hbm := wordLift_bit0_mod_two L (extendWord (L + 1) w)
      have hwb : (extendWord (L + 1) w 0 == true) = false := by
        cases hc : extendWord (L + 1) w 0
        · rfl
        · simp [hc, hbm] at hm
      dsimp [extendWord] at hwb
      simpa [hlt] using hwb
    have hA1 : onesTotal 1 (extendWord (L + 1) w) = 0 := by
      unfold onesTotal; rw [Finset.range_one]
      have : extendWord (L + 1) w 0 = false := by dsimp [extendWord]; simp [hbit0]
      simp [this]
    rw [hA1, pow_zero] at h0
    omega
  · simp [hres]

/-! ## 2. Principal Declaration 2: Antipodal Exact `1/2` Contraction (`W₁` & `mod 3`) -/

/-- **Principal Declaration 2 (`antipodal_appending_exact_half_wasserstein_and_mod3_contraction`):**
Proves exact antipodal `1/2` contraction of BOTH real-line `w1Dist` and `ZMod 3` total variation
(`1/4` for `mod3L2Sq`) whenever `⌊L log₃ 2⌋ = ⌊(L - 1) log₃ 2⌋`, plus infinitely many such `L`. -/
theorem antipodal_appending_exact_half_wasserstein_and_mod3_contraction :
    (∀ (s₀ L : ℕ), 1 ≤ s₀ → 1 ≤ L →
      0 < ∑ y : ZMod (2 ^ (L - 1)), ballotLiftInd s₀ (L - 1) y →
      Nat.floor ((L : ℝ) * (Real.log 2 / Real.log 3)) =
        Nat.floor (((L - 1 : ℕ) : ℝ) * (Real.log 2 / Real.log 3)) →
      w1Dist L (ballotProb s₀ L) = (1 / 2 : ℝ) * w1Dist (L - 1) (ballotProb s₀ (L - 1)) ∧
      mod3TV L (ballotProb s₀ L) = (1 / 2 : ℝ) * mod3TV (L - 1) (ballotProb s₀ (L - 1)) ∧
      mod3L2Sq L (ballotProb s₀ L) = (1 / 4 : ℝ) * mod3L2Sq (L - 1) (ballotProb s₀ (L - 1))) ∧
    (∀ N : ℕ, ∃ L : ℕ, N ≤ L ∧ 1 ≤ L ∧
      Nat.floor ((L : ℝ) * (Real.log 2 / Real.log 3)) =
        Nat.floor (((L - 1 : ℕ) : ℝ) * (Real.log 2 / Real.log 3))) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have halpha_nn : 0 ≤ Real.log 2 / Real.log 3 := div_nonneg hlog2.le hlog3.le
  refine ⟨fun s₀ L hs₀ hL hpos hfloor => ?_, fun N => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hL
    rw [Nat.add_comm 1 m] at hpos hfloor ⊢
    simp only [Nat.add_sub_cancel] at hfloor ⊢
    have hpos_m : 0 < ∑ y : ZMod (2 ^ m), ballotLiftInd s₀ m y := by
      simpa [Nat.add_sub_cancel] using hpos
    have hstep : ∀ a : ℕ, 2 ^ m < 3 ^ (a + s₀) → 2 ^ (m + 1) < 3 ^ (a + s₀) := by
      intro a hlt; by_contra hge
      have hle : 3 ^ (a + s₀) ≤ 2 ^ (m + 1) := le_of_not_gt hge
      have hlog_lo : (m : ℝ) * Real.log 2 < ((a + s₀ : ℕ) : ℝ) * Real.log 3 := by
        simpa [Real.log_pow] using Real.log_lt_log (by positivity)
          (by exact_mod_cast hlt : ((2 ^ m : ℕ) : ℝ) < ((3 ^ (a + s₀) : ℕ) : ℝ))
      have hlog_hi : ((a + s₀ : ℕ) : ℝ) * Real.log 3 ≤ ((m + 1 : ℕ) : ℝ) * Real.log 2 := by
        simpa [Real.log_pow] using Real.log_le_log (by positivity)
          (by exact_mod_cast hle : ((3 ^ (a + s₀) : ℕ) : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ))
      have hdiv_lo : (m : ℝ) * (Real.log 2 / Real.log 3) < (a + s₀ : ℕ) := by
        rw [mul_div_assoc', div_lt_iff₀ hlog3]; exact hlog_lo
      have hdiv_hi : ((a + s₀ : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) := by
        rw [mul_div_assoc', le_div_iff₀ hlog3]; exact hlog_hi
      have hfl1 := Nat.floor_lt (mul_nonneg (Nat.cast_nonneg m) halpha_nn) |>.mpr hdiv_lo
      have hfl2 := Nat.le_floor hdiv_hi
      omega
    have hmass : (∑ y : ZMod (2 ^ (m + 1)), ballotLiftInd s₀ (m + 1) y) =
        2 * ∑ u : ZMod (2 ^ m), ballotLiftInd s₀ m u := by
      rw [antipodal_univ_sum_pair m (ballotLiftInd s₀ (m + 1))]
      have hpair_eq : ∀ u : ZMod (2 ^ m),
          ballotLiftInd s₀ (m + 1) (u.val : ZMod (2 ^ (m + 1))) +
            ballotLiftInd s₀ (m + 1) ((u.val + 2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) =
          2 * ballotLiftInd s₀ m u := fun u => by
        have hp := antipodal_pair_ballotLiftInd hs₀ hstep u; rw [hp.1, hp.2]; ring
      simp_rw [hpair_eq, ← Finset.mul_sum]
    have hpos1 : 0 < ∑ y : ZMod (2 ^ (m + 1)), ballotLiftInd s₀ (m + 1) y := by linarith
    have hprob0 : IsProbWeight m (ballotProb s₀ m) := by
      rw [ballotProb]; exact ballotProbH_isProbWeight (by simpa [← ballotLiftInd_eq_ballotLiftIndH] using hpos_m)
    have hprob1 : IsProbWeight (m + 1) (ballotProb s₀ (m + 1)) := by
      rw [ballotProb]; exact ballotProbH_isProbWeight (by simpa [← ballotLiftInd_eq_ballotLiftIndH] using hpos1)
    have hp_val : ∀ u : ZMod (2 ^ m),
        ballotProb s₀ (m + 1) (u.val : ZMod (2 ^ (m + 1))) = (1 / 2 : ℝ) * ballotProb s₀ m u ∧
        ballotProb s₀ (m + 1) ((u.val + 2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) = (1 / 2 : ℝ) * ballotProb s₀ m u := by
      intro u
      have hp := antipodal_pair_ballotLiftInd hs₀ hstep u
      simp only [ballotProb_eq_ballotLiftInd]
      rw [hp.1, hp.2, hmass]
      constructor <;> ring
    have hgrid0 : ∀ u : ZMod (2 ^ m),
        gridPt (m + 1) (u.val : ZMod (2 ^ (m + 1))) = gridPt m u / 2 ∧
        gridPt (m + 1) ((u.val + 2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) = (gridPt m u + 1) / 2 := by
      intro u
      have hy0_lt : u.val < 2 ^ (m + 1) := lt_trans u.val_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self m))
      have hy1_lt : u.val + 2 ^ m < 2 ^ (m + 1) := by
        have hlt := u.val_lt
        have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; omega
        omega
      have h2m : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
      unfold gridPt
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hy0_lt, ZMod.val_natCast, Nat.mod_eq_of_lt hy1_lt,
        pow_succ]
      push_cast
      constructor <;> field_simp [h2m.ne'] <;> ring
    have hexp_fold : ∀ g : ℝ → ℝ,
        expectGrid (m + 1) (ballotProb s₀ (m + 1)) g - unifGrid (m + 1) g =
          (1 / 2 : ℝ) * (expectGrid m (ballotProb s₀ m) (fun t => g (t / 2) + g ((t + 1) / 2)) -
            unifGrid m (fun t => g (t / 2) + g ((t + 1) / 2))) := fun g => by
      have hexp : expectGrid (m + 1) (ballotProb s₀ (m + 1)) g =
          (1 / 2 : ℝ) * expectGrid m (ballotProb s₀ m) (fun t => g (t / 2) + g ((t + 1) / 2)) := by
        unfold expectGrid
        rw [antipodal_univ_sum_pair m (fun y => ballotProb s₀ (m + 1) y * g (gridPt (m + 1) y))]
        simp_rw [(hp_val _).1, (hp_val _).2, (hgrid0 _).1, (hgrid0 _).2]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      have hunif : unifGrid (m + 1) g =
          (1 / 2 : ℝ) * unifGrid m (fun t => g (t / 2) + g ((t + 1) / 2)) := by
        unfold unifGrid
        rw [antipodal_univ_sum_pair m (fun y => g (gridPt (m + 1) y))]
        simp_rw [(hgrid0 _).1, (hgrid0 _).2]
        rw [pow_succ]; ring
      rw [hexp, hunif]; ring
    have hw1_le : w1Dist (m + 1) (ballotProb s₀ (m + 1)) ≤ (1 / 2 : ℝ) * w1Dist m (ballotProb s₀ m) := by
      refine w1Dist_le_of_forall (mul_nonneg (by positivity) (w1Dist_nonneg m _)) fun g hg => ?_
      have hlip_h : IsOneLip (fun t => g (t / 2) + g ((t + 1) / 2)) := fun a b ha0 ha1 hb0 hb1 => by
        have h1 := hg (a / 2) (b / 2) (by linarith) (by linarith) (by linarith) (by linarith)
        have h2 := hg ((a + 1) / 2) ((b + 1) / 2) (by linarith) (by linarith) (by linarith) (by linarith)
        have ha_sub : a / 2 - b / 2 = (a - b) / 2 := by ring
        have ha1_sub : (a + 1) / 2 - (b + 1) / 2 = (a - b) / 2 := by ring
        rw [ha_sub] at h1; rw [ha1_sub] at h2
        calc |(g (a / 2) + g ((a + 1) / 2)) - (g (b / 2) + g ((b + 1) / 2))|
            = |(g (a / 2) - g (b / 2)) + (g ((a + 1) / 2) - g ((b + 1) / 2))| := by ring_nf
          _ ≤ |g (a / 2) - g (b / 2)| + |g ((a + 1) / 2) - g ((b + 1) / 2)| := abs_add_le _ _
          _ ≤ |(a - b) / 2| + |(a - b) / 2| := add_le_add h1 h2
          _ = |a - b| := by rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring
      rw [hexp_fold g, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact mul_le_mul_of_nonneg_left (abs_expectGrid_sub_unifGrid_le_w1Dist hprob0 hlip_h) (by positivity)
    have hw1_ge : (1 / 2 : ℝ) * w1Dist m (ballotProb s₀ m) ≤ w1Dist (m + 1) (ballotProb s₀ (m + 1)) := by
      have hmul2 : w1Dist m (ballotProb s₀ m) ≤ 2 * w1Dist (m + 1) (ballotProb s₀ (m + 1)) := by
        refine w1Dist_le_of_forall (mul_nonneg (by norm_num) (w1Dist_nonneg (m + 1) _)) fun f hf => ?_
        let g : ℝ → ℝ := fun u => if u ≤ 1 / 2 then f (2 * u) / 2 else (f (2 * u - 1) + f 1 - f 0) / 2
        have hg_lip : IsOneLip g := fun a b ha0 ha1 hb0 hb1 => by
          have hg_le : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → x ≤ y → |g x - g y| ≤ y - x := by
            intro x y hx0 hx1 hy0 hy1 hxy
            by_cases hx : x ≤ 1 / 2 <;> by_cases hy : y ≤ 1 / 2
            · dsimp [g]; rw [if_pos hx, if_pos hy, ← sub_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
              have hfx := hf (2 * x) (2 * y) (by linarith) (by linarith) (by linarith) (by linarith)
              have hrhs : |2 * x - 2 * y| = 2 * (y - x) := by
                rw [abs_sub_comm, abs_of_nonneg (by linarith)]; ring
              linarith
            · have h1 := hf (2 * x) 1 (by linarith) (by linarith) (by norm_num) (by norm_num)
              have h2 := hf (2 * y - 1) 0 (by linarith) (by linarith) (by norm_num) (by norm_num)
              have hr1 : |2 * x - 1| = 1 - 2 * x := by
                rw [abs_sub_comm, abs_of_nonneg (by linarith)]
              have hr2 : |2 * y - 1 - 0| = 2 * y - 1 := by
                rw [sub_zero, abs_of_nonneg (by linarith)]
              dsimp [g]; rw [if_pos hx, if_neg hy]
              have hdif : f (2 * x) / 2 - (f (2 * y - 1) + f 1 - f 0) / 2 =
                  ((f (2 * x) - f 1) - (f (2 * y - 1) - f 0)) / 2 := by ring
              rw [hdif, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
              have htri := abs_sub_le (f (2 * x) - f 1) 0 (f (2 * y - 1) - f 0)
              rw [sub_zero, zero_sub, abs_neg] at htri
              linarith
            · linarith
            · dsimp [g]; rw [if_neg hx, if_neg hy]
              have hdif : (f (2 * x - 1) + f 1 - f 0) / 2 - (f (2 * y - 1) + f 1 - f 0) / 2 =
                  (f (2 * x - 1) - f (2 * y - 1)) / 2 := by ring
              rw [hdif, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
              have hfx := hf (2 * x - 1) (2 * y - 1) (by linarith) (by linarith) (by linarith) (by linarith)
              have hrhs : |2 * x - 1 - (2 * y - 1)| = 2 * (y - x) := by
                rw [abs_sub_comm, abs_of_nonneg (by linarith)]; ring
              linarith
          rcases le_total a b with hab | hba
          · exact (hg_le a b ha0 ha1 hb0 hb1 hab).trans_eq (by rw [abs_of_nonpos (by linarith), neg_sub])
          · rw [abs_sub_comm (g a) (g b), abs_sub_comm a b]
            exact (hg_le b a hb0 hb1 ha0 ha1 hba).trans_eq (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hba)])
        have hcomp : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
            g (t / 2) + g ((t + 1) / 2) = f t + (f 1 - f 0) / 2 := by
          intro t ht0 ht1
          dsimp [g]
          rw [if_pos (by linarith)]
          by_cases ht0' : t = 0
          · subst ht0'; simp; ring
          · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
            rw [if_neg (by linarith), show 2 * (t / 2) = t by ring, show 2 * ((t + 1) / 2) - 1 = t by ring]
            ring
        have hid_f : expectGrid m (ballotProb s₀ m) (fun t => g (t / 2) + g ((t + 1) / 2)) -
            unifGrid m (fun t => g (t / 2) + g ((t + 1) / 2)) =
            expectGrid m (ballotProb s₀ m) f - unifGrid m f := by
          have hx1 : expectGrid m (ballotProb s₀ m) (fun t => g (t / 2) + g ((t + 1) / 2)) =
              expectGrid m (ballotProb s₀ m) (fun t => f t + (f 1 - f 0) / 2) := by
            unfold expectGrid; refine Finset.sum_congr rfl fun u _ => ?_
            have hu := gridPt_mem_Icc m u; dsimp only; rw [hcomp _ hu.1 hu.2]
          have hx2 : unifGrid m (fun t => g (t / 2) + g ((t + 1) / 2)) =
              unifGrid m (fun t => f t + (f 1 - f 0) / 2) := by
            unfold unifGrid; congr 1; refine Finset.sum_congr rfl fun u _ => ?_
            have hu := gridPt_mem_Icc m u; dsimp only; rw [hcomp _ hu.1 hu.2]
          rw [hx1, hx2]
          have hsc1 := expectGrid_sub_const hprob0 f (-((f 1 - f 0) / 2))
          have hsc2 := unifGrid_sub_const m f (-((f 1 - f 0) / 2))
          simp only [sub_neg_eq_add] at hsc1 hsc2
          rw [hsc1, hsc2]; ring
        have hbd := abs_expectGrid_sub_unifGrid_le_w1Dist hprob1 hg_lip
        rw [hexp_fold g, hid_f, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hbd
        linarith
      linarith
    have hw1_eq : w1Dist (m + 1) (ballotProb s₀ (m + 1)) = (1 / 2 : ℝ) * w1Dist m (ballotProb s₀ m) :=
      le_antisymm hw1_le hw1_ge
    let P : ℕ → ℝ := fun r => mod3Mass m (ballotProb s₀ m) r
    have hPsum : P 0 + P 1 + P 2 = 1 := by
      dsimp [P, mod3Mass]
      have hbi : (Finset.range 3).biUnion (fun r => Finset.univ.filter (fun u : ZMod (2 ^ m) => u.val % 3 = r)) =
          Finset.univ := by
        ext u; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun _ => trivial, fun _ => ⟨u.val % 3, Nat.mod_lt _ (by decide), rfl⟩⟩
      have htot := hprob0.2
      rw [← hbi, Finset.sum_biUnion (fun r₁ _ r₂ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2))] at htot
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at htot
      exact htot
    have hQ : ∀ r : ℕ, mod3Mass (m + 1) (ballotProb s₀ (m + 1)) r =
        (1 / 2 : ℝ) * ∑ u : ZMod (2 ^ m),
          ((if u.val % 3 = r then ballotProb s₀ m u else 0) +
           (if (u.val + 2 ^ m) % 3 = r then ballotProb s₀ m u else 0)) := fun r => by
      unfold mod3Mass
      rw [Finset.sum_filter]
      change ∑ y : ZMod (2 ^ (m + 1)), (if y.val % 3 = r then ballotProb s₀ (m + 1) y else 0) = _
      rw [antipodal_univ_sum_pair m (fun y => if y.val % 3 = r then ballotProb s₀ (m + 1) y else 0)]
      have hy₀_lt : ∀ u : ZMod (2 ^ m), u.val < 2 ^ (m + 1) :=
        fun u => lt_trans u.val_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self m))
      have hy₁_lt : ∀ u : ZMod (2 ^ m), u.val + 2 ^ m < 2 ^ (m + 1) := fun u => by
        have hlt := u.val_lt; have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; omega
        omega
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hv0 : ((u.val : ZMod (2 ^ (m + 1)))).val = u.val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hy₀_lt u)]
      have hv1 : (((u.val + 2 ^ m : ℕ) : ZMod (2 ^ (m + 1)))).val = u.val + 2 ^ m := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hy₁_lt u)]
      rw [hv0, hv1, (hp_val u).1, (hp_val u).2]
      split_ifs <;> ring
    have hmod_cases : 2 ^ m % 3 = 1 ∨ 2 ^ m % 3 = 2 := by
      have hm_mod := two_pow_mod_three m
      split_ifs at hm_mod <;> [left; right] <;> exact hm_mod
    have hQ_eval : ∀ d ∈ ({1, 2} : Finset ℕ), 2 ^ m % 3 = d →
        mod3TV (m + 1) (ballotProb s₀ (m + 1)) = (1 / 2 : ℝ) * mod3TV m (ballotProb s₀ m) ∧
        mod3L2Sq (m + 1) (ballotProb s₀ (m + 1)) = (1 / 4 : ℝ) * mod3L2Sq m (ballotProb s₀ m) := by
      intro d hdmem hd
      have hd' : d = 1 ∨ d = 2 := by simpa using hdmem
      have hQr : ∀ r : ℕ, r < 3 → mod3Mass (m + 1) (ballotProb s₀ (m + 1)) r =
          (1 / 2 : ℝ) * (P r + P ((r + 3 - d) % 3)) := fun r hr3 => by
        rw [hQ r]
        have hstep_r : ∀ u : ZMod (2 ^ m),
            ((if u.val % 3 = r then ballotProb s₀ m u else 0) +
             (if (u.val + 2 ^ m) % 3 = r then ballotProb s₀ m u else 0)) =
            (if u.val % 3 = r then ballotProb s₀ m u else 0) +
            (if u.val % 3 = (r + 3 - d) % 3 then ballotProb s₀ m u else 0) := fun u => by
          have hmod_eq : (u.val + 2 ^ m) % 3 = r ↔ u.val % 3 = (r + 3 - d) % 3 := by
            rcases hd' with rfl | rfl <;> (rw [Nat.add_mod, hd]; omega)
          rw [if_congr hmod_eq (rfl : ballotProb s₀ m u = _) (rfl : (0 : ℝ) = 0)]
        simp_rw [hstep_r]
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
        rfl
      have htv_eq : mod3TV (m + 1) (ballotProb s₀ (m + 1)) =
          (1 / 2 : ℝ) * (|mod3Mass (m + 1) (ballotProb s₀ (m + 1)) 0 - 1 / 3| +
            |mod3Mass (m + 1) (ballotProb s₀ (m + 1)) 1 - 1 / 3| +
            |mod3Mass (m + 1) (ballotProb s₀ (m + 1)) 2 - 1 / 3|) := by
        unfold mod3TV; rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have htv0 : mod3TV m (ballotProb s₀ m) =
          (1 / 2 : ℝ) * (|P 0 - 1 / 3| + |P 1 - 1 / 3| + |P 2 - 1 / 3|) := by
        unfold mod3TV; dsimp [P]; rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have hl2_eq : mod3L2Sq (m + 1) (ballotProb s₀ (m + 1)) =
          (mod3Mass (m + 1) (ballotProb s₀ (m + 1)) 0 - 1 / 3) ^ 2 +
          (mod3Mass (m + 1) (ballotProb s₀ (m + 1)) 1 - 1 / 3) ^ 2 +
          (mod3Mass (m + 1) (ballotProb s₀ (m + 1)) 2 - 1 / 3) ^ 2 := by
        unfold mod3L2Sq; rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have hl2_0 : mod3L2Sq m (ballotProb s₀ m) =
          (P 0 - 1 / 3) ^ 2 + (P 1 - 1 / 3) ^ 2 + (P 2 - 1 / 3) ^ 2 := by
        unfold mod3L2Sq; dsimp [P]; rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      rw [htv_eq, htv0, hl2_eq, hl2_0]
      rcases hd' with rfl | rfl
      · have h0 := hQr 0 (by decide); have h1 := hQr 1 (by decide); have h2 := hQr 2 (by decide)
        norm_num at h0 h1 h2
        exact antipodal_mod3_perm_halving hPsum _ _ _ (by linarith) (by linarith) (by linarith)
      · have h0 := hQr 0 (by decide); have h1 := hQr 1 (by decide); have h2 := hQr 2 (by decide)
        norm_num at h0 h1 h2
        have hperm := antipodal_mod3_perm_halving hPsum
          (mod3Mass (m + 1) (ballotProb s₀ (m + 1)) 2)
          (mod3Mass (m + 1) (ballotProb s₀ (m + 1)) 0)
          (mod3Mass (m + 1) (ballotProb s₀ (m + 1)) 1)
          (by linarith) (by linarith) (by linarith)
        constructor <;> linarith [hperm.1, hperm.2]
    rcases hmod_cases with hm1 | hm2
    · exact ⟨hw1_eq, hQ_eval 1 (by decide) hm1⟩
    · exact ⟨hw1_eq, hQ_eval 2 (by decide) hm2⟩
  · obtain ⟨L, hNL, hL1, hstep⟩ := (dyadic_martingale_energy_and_even_step_antipodal_annihilation).2.2.2 1 N (by decide)
    refine ⟨L, hNL, hL1, ?_⟩
    by_contra hne
    have hmono : Nat.floor (((L - 1 : ℕ) : ℝ) * (Real.log 2 / Real.log 3)) <
        Nat.floor ((L : ℝ) * (Real.log 2 / Real.log 3)) := by
      have hle : Nat.floor (((L - 1 : ℕ) : ℝ) * (Real.log 2 / Real.log 3)) ≤
          Nat.floor ((L : ℝ) * (Real.log 2 / Real.log 3)) :=
        Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le L 1) halpha_nn)
      omega
    set k : ℕ := Nat.floor ((L : ℝ) * (Real.log 2 / Real.log 3))
    have hk_ge1 : 1 ≤ k := by omega
    have hpow_lo : 2 ^ (L - 1) < 3 ^ ((k - 1) + 1) := by
      rw [Nat.sub_add_cancel hk_ge1]
      have hk_gt : ((L - 1 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) < (k : ℝ) := by
        have hfl_lt := Nat.lt_floor_add_one (((L - 1 : ℕ) : ℝ) * (Real.log 2 / Real.log 3))
        have : (Nat.floor (((L - 1 : ℕ) : ℝ) * (Real.log 2 / Real.log 3)) + 1 : ℕ) ≤ k := hmono
        have hr : ((Nat.floor (((L - 1 : ℕ) : ℝ) * (Real.log 2 / Real.log 3)) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by
          exact_mod_cast this
        linarith
      rw [mul_div_assoc', div_lt_iff₀ hlog3] at hk_gt
      have hexp := Real.exp_lt_exp.mpr hk_gt
      have hl : Real.exp (((L - 1 : ℕ) : ℝ) * Real.log 2) = ((2 ^ (L - 1) : ℕ) : ℝ) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]; norm_cast
      have hr : Real.exp ((k : ℝ) * Real.log 3) = ((3 ^ k : ℕ) : ℝ) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]; norm_cast
      rw [hl, hr] at hexp
      exact_mod_cast hexp
    have hpow_hi : 3 ^ ((k - 1) + 1) ≤ 2 ^ L := by
      rw [Nat.sub_add_cancel hk_ge1]
      have hk_le : (k : ℝ) ≤ (L : ℝ) * (Real.log 2 / Real.log 3) :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg L) halpha_nn)
      rw [mul_div_assoc', le_div_iff₀ hlog3] at hk_le
      have hexp := Real.exp_le_exp.mpr hk_le
      have hl : Real.exp ((k : ℝ) * Real.log 3) = ((3 ^ k : ℕ) : ℝ) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]; norm_cast
      have hr : Real.exp ((L : ℝ) * Real.log 2) = ((2 ^ L : ℕ) : ℝ) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]; norm_cast
      rw [hl, hr] at hexp
      exact_mod_cast hexp
    have hbad := hstep (k - 1) hpow_lo
    omega

/-! ## 3. Principal Declaration 3: Tent Threshold A, Post-Meander Reduction, & Unrolling -/

/-- **Principal Declaration 3 (`wasserstein_tent_threshold_a_and_three_adic_tv_reduction`):**
Zero-Fourier tent-function short-interval bound, conditional reductions to Threshold A and strict
post-Meander improvement past `K^(-3/2) * 2^(H₂(log₃ 2) * K)`, exact `m`-step unrolling of `1/3`
contraction, and explicit `> 2 ^ 27` scale witness. -/
theorem wasserstein_tent_threshold_a_and_three_adic_tv_reduction :
    (∀ (K M : ℕ) (μ : ZMod (2 ^ (K + M)) → ℝ), IsProbWeight (K + M) μ →
      (∀ δ : ℝ, 0 < δ →
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)), μ x ≤
          1 / (2 ^ M : ℝ) + 2 / (2 ^ (K + M) : ℝ) + 2 * δ + w1Dist (K + M) μ / δ) ∧
      ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)), μ x ≤
        1 / (2 ^ M : ℝ) + 2 / (2 ^ (K + M) : ℝ) + 3 * Real.sqrt (w1Dist (K + M) μ)) ∧
    (∀ (C γ : ℝ), 0 < C → 0 < γ →
      (∀ L : ℕ, 1 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C * (2 : ℝ) ^ (-γ * (L : ℝ))) →
      ∃ δ₀ C' : ℝ, 0 < δ₀ ∧ 0 < C' ∧ ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
        let M : ℕ := Nat.floor ((min (1 / 2 : ℝ) (γ / 4)) * (K : ℝ))
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
          ballotLiftIndH 1 1 (K + M) x ≤
          C' * (2 : ℝ) ^ ((binEntropy (Real.log 2 / Real.log 3) - δ₀) * (K : ℝ))) ∧
    (∀ (C β : ℝ), 0 < C → 0 < β →
      (∀ L : ℕ, 2 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C * (L : ℝ) ^ (-β)) →
      ∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
        let M : ℕ := Nat.floor ((β / 4) * Real.logb 2 (K : ℝ))
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
          ballotLiftIndH 1 1 (K + M) x ≤
          (C'' / (((K : ℝ) * Real.sqrt (K : ℝ)) * (K : ℝ) ^ η)) *
            (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ))) ∧
    (∀ (a ε : ℕ → ℝ) (n₀ m : ℕ),
      (∀ n : ℕ, 0 ≤ a n) →
      (∀ n : ℕ, a (n + 1) ≤ (1 / 3 : ℝ) * a n + ε n) →
      a (n₀ + m) ≤ (1 / 3 : ℝ) ^ m * a n₀ +
        ∑ j ∈ Finset.range m, (1 / 3 : ℝ) ^ (m - 1 - j) * ε (n₀ + j)) ∧
    ∃ K₀ M₀ : ℕ, 2 ^ 27 < 2 ^ (K₀ + M₀) ∧ 1 ≤ M₀ ∧
      1 / (2 ^ M₀ : ℝ) + 2 / (2 ^ (K₀ + M₀) : ℝ) < 1 / 500 := by
  refine ⟨tent_interval_bound_aux, ?_, ?_, ?_, ?_⟩
  · intro C γ hC hγ hw1
    set α : ℝ := binEntropy (Real.log 2 / Real.log 3)
    have hα_pos : 0 < α := binEntropy_p0_bounds.1
    have hα_lt : α < 19 / 20 := dyadic_shell_strict_valley_exact_binEntropy_bound.1
    have h1mα : (1 / 20 : ℝ) < 1 - α := by linarith
    rcases ballot_normalised_series_summable_and_k_inv_three_halves.2.1 with ⟨C₃₂, hC₃₂, hcnt⟩
    let c_m : ℝ := min (1 / 2 : ℝ) (γ / 4)
    have hcm_pos : 0 < c_m := lt_min (by norm_num) (by linarith)
    have hcm_le_γ4 : c_m ≤ γ / 4 := min_le_right _ _
    let δ₀ : ℝ := min ((1 - α) * c_m) (γ / 4)
    have hδ₀_pos : 0 < δ₀ := lt_min (mul_pos (by linarith) hcm_pos) (by linarith)
    let C' : ℝ := C₃₂ * (6 + 3 * Real.sqrt C)
    have hC'_pos : 0 < C' := by positivity
    refine ⟨δ₀, C', hδ₀_pos, hC'_pos, Nat.ceil (1 / c_m) + 2, fun K hK => ?_⟩
    dsimp only
    set M : ℕ := Nat.floor ((min (1 / 2 : ℝ) (γ / 4)) * (K : ℝ))
    let W := Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1))
    by_cases htot : ballotWordCount (K + M) = 0
    · have hsum0 : ∑ x ∈ W, ballotLiftIndH 1 1 (K + M) x = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have htot_eq : (∑ y : ZMod (2 ^ (K + M)), ballotLiftIndH 1 1 (K + M) y) = 0 := by
          rw [← ballotWordCount_eq_sum_ballotLiftIndH]; simp [htot]
        have hle := Finset.single_le_sum (fun y _ => ballotLiftIndH_nonneg 1 1 (K + M) y) (Finset.mem_univ x)
        linarith [ballotLiftIndH_nonneg 1 1 (K + M) x]
      change ∑ x ∈ W, ballotLiftIndH 1 1 (K + M) x ≤ _
      rw [hsum0]; positivity
    · have htot_pos_nat : 0 < ballotWordCount (K + M) := Nat.pos_of_ne_zero htot
      have htot_pos : (0 : ℝ) < (ballotWordCount (K + M) : ℝ) := by exact_mod_cast htot_pos_nat
      have hK_ge1 : 1 ≤ K := by omega
      have hKM_ge1 : 1 ≤ K + M := by omega
      have hM_lo : c_m * (K : ℝ) - 1 ≤ (M : ℝ) := by
        have hlt := Nat.lt_floor_add_one (c_m * (K : ℝ))
        have hMeq : (M : ℝ) = (Nat.floor (c_m * (K : ℝ)) : ℝ) := rfl
        linarith
      have hM_hi : (M : ℝ) ≤ c_m * (K : ℝ) := by
        have hle := Nat.floor_le (mul_nonneg hcm_pos.le (Nat.cast_nonneg K))
        exact hle
      have hprob_sum : ∑ x ∈ W, ballotLiftIndH 1 1 (K + M) x =
          (ballotWordCount (K + M) : ℝ) * ∑ x ∈ W, ballotProbH 1 1 (K + M) x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold ballotProbH
        rw [← ballotWordCount_eq_sum_ballotLiftIndH]
        field_simp [htot_pos.ne']
      have hprob_wt : IsProbWeight (K + M) (ballotProbH 1 1 (K + M)) :=
        ballotProbH_isProbWeight (by rw [← ballotWordCount_eq_sum_ballotLiftIndH]; exact htot_pos)
      have htent := (tent_interval_bound_aux K M (ballotProbH 1 1 (K + M)) hprob_wt).2
      have hcnt_bd := hcnt (K + M) hKM_ge1
      have hKM_one : 1 ≤ ((K + M : ℕ) : ℝ) * Real.sqrt ((K + M : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) ≤ ((K + M : ℕ) : ℝ) := by exact_mod_cast hKM_ge1
        have h2 : (1 : ℝ) ≤ Real.sqrt ((K + M : ℕ) : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
        nlinarith
      have hcnt_bd' : (ballotWordCount (K + M) : ℝ) ≤ C₃₂ * (2 : ℝ) ^ (α * ((K + M : ℕ) : ℝ)) := by
        calc (ballotWordCount (K + M) : ℝ)
            ≤ (C₃₂ / (((K + M : ℕ) : ℝ) * Real.sqrt ((K + M : ℕ) : ℝ))) * (2 : ℝ) ^ (α * ((K + M : ℕ) : ℝ)) := hcnt_bd
          _ ≤ (C₃₂ / 1) * (2 : ℝ) ^ (α * ((K + M : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC₃₂.le (by norm_num) hKM_one) (Real.rpow_pos_of_pos (by norm_num) _).le
          _ = C₃₂ * (2 : ℝ) ^ (α * ((K + M : ℕ) : ℝ)) := by rw [div_one]
      have hw1_KM := hw1 (K + M) hKM_ge1
      have hsqrt_w1 : Real.sqrt (w1Dist (K + M) (ballotProbH 1 1 (K + M))) ≤
          Real.sqrt C * (2 : ℝ) ^ (-(γ / 2) * ((K + M : ℕ) : ℝ)) := by
        have hsq_eq : (2 : ℝ) ^ (-γ * ((K + M : ℕ) : ℝ)) = ((2 : ℝ) ^ (-(γ / 2) * ((K + M : ℕ) : ℝ))) ^ 2 := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(γ / 2) * ((K + M : ℕ) : ℝ))) 2, ← Real.rpow_mul (by norm_num)]; congr 1; ring
        have h2 : Real.sqrt (C * (2 : ℝ) ^ (-γ * ((K + M : ℕ) : ℝ))) = Real.sqrt C * (2 : ℝ) ^ (-(γ / 2) * ((K + M : ℕ) : ℝ)) := by
          rw [hsq_eq, Real.sqrt_mul hC.le, Real.sqrt_sq (Real.rpow_pos_of_pos (by norm_num) _).le]
        exact (Real.sqrt_le_sqrt hw1_KM).trans_eq h2
      have htwoM : (1 : ℝ) / (2 ^ M : ℝ) + 2 / (2 ^ (K + M) : ℝ) ≤ 3 * (2 : ℝ) ^ (-(M : ℝ)) := by
        have h2M_pos : (0 : ℝ) < (2 ^ M : ℝ) := by positivity
        have hpow_le : (2 ^ M : ℝ) ≤ (2 ^ (K + M) : ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
        have hdiv1 : (1 : ℝ) / (2 ^ M : ℝ) = (2 : ℝ) ^ (-(M : ℝ)) := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
        have hdiv2 : (2 : ℝ) / (2 ^ (K + M) : ℝ) ≤ 2 * (2 : ℝ) ^ (-(M : ℝ)) := by
          rw [← hdiv1, mul_one_div]
          exact div_le_div_of_nonneg_left (by norm_num) h2M_pos hpow_le
        linarith
      have hterm1 : (2 : ℝ) ^ (α * ((K + M : ℕ) : ℝ)) * (3 * (2 : ℝ) ^ (-(M : ℝ))) ≤
          6 * (2 : ℝ) ^ ((α - δ₀) * (K : ℝ)) := by
        have hexp_eq : (2 : ℝ) ^ (α * ((K + M : ℕ) : ℝ)) * (2 : ℝ) ^ (-(M : ℝ)) =
            (2 : ℝ) ^ (α * (K : ℝ) - (1 - α) * (M : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
        have hexp_le : α * (K : ℝ) - (1 - α) * (M : ℝ) ≤ (α - δ₀) * (K : ℝ) + 1 := by
          have hδ1 : δ₀ ≤ (1 - α) * c_m := min_le_left _ _
          have h1 : (1 - α) * (c_m * (K : ℝ) - 1) ≤ (1 - α) * (M : ℝ) :=
            mul_le_mul_of_nonneg_left hM_lo (by linarith)
          have h2 : δ₀ * (K : ℝ) ≤ ((1 - α) * c_m) * (K : ℝ) :=
            mul_le_mul_of_nonneg_right hδ1 (Nat.cast_nonneg K)
          linarith
        calc (2 : ℝ) ^ (α * ((K + M : ℕ) : ℝ)) * (3 * (2 : ℝ) ^ (-(M : ℝ)))
            = 3 * ((2 : ℝ) ^ (α * ((K + M : ℕ) : ℝ)) * (2 : ℝ) ^ (-(M : ℝ))) := by ring
          _ = 3 * (2 : ℝ) ^ (α * (K : ℝ) - (1 - α) * (M : ℝ)) := by rw [hexp_eq]
          _ ≤ 3 * (2 : ℝ) ^ ((α - δ₀) * (K : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le) (by norm_num)
          _ = 6 * (2 : ℝ) ^ ((α - δ₀) * (K : ℝ)) := by
              rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
      have hterm2 : (2 : ℝ) ^ (α * ((K + M : ℕ) : ℝ)) *
          (3 * Real.sqrt C * (2 : ℝ) ^ (-(γ / 2) * ((K + M : ℕ) : ℝ))) ≤
          3 * Real.sqrt C * (2 : ℝ) ^ ((α - δ₀) * (K : ℝ)) := by
        have hexp_eq : (2 : ℝ) ^ (α * ((K + M : ℕ) : ℝ)) * (2 : ℝ) ^ (-(γ / 2) * ((K + M : ℕ) : ℝ)) =
            (2 : ℝ) ^ ((α - γ / 2) * ((K + M : ℕ) : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        have hexp_le : (α - γ / 2) * ((K + M : ℕ) : ℝ) ≤ (α - δ₀) * (K : ℝ) := by
          have hδ2 : δ₀ ≤ γ / 4 := min_le_right _ _
          have hM1 : α * (M : ℝ) ≤ 1 * (M : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg M)
          have hM2 : (M : ℝ) ≤ (γ / 4) * (K : ℝ) :=
            hM_hi.trans (mul_le_mul_of_nonneg_right hcm_le_γ4 (Nat.cast_nonneg K))
          have hγM : 0 ≤ (γ / 2) * (M : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg M)
          have hδK : δ₀ * (K : ℝ) ≤ (γ / 4) * (K : ℝ) := mul_le_mul_of_nonneg_right hδ2 (Nat.cast_nonneg K)
          push_cast
          linarith
        calc (2 : ℝ) ^ (α * ((K + M : ℕ) : ℝ)) * (3 * Real.sqrt C * (2 : ℝ) ^ (-(γ / 2) * ((K + M : ℕ) : ℝ)))
            = 3 * Real.sqrt C * ((2 : ℝ) ^ (α * ((K + M : ℕ) : ℝ)) * (2 : ℝ) ^ (-(γ / 2) * ((K + M : ℕ) : ℝ))) := by ring
          _ = 3 * Real.sqrt C * (2 : ℝ) ^ ((α - γ / 2) * ((K + M : ℕ) : ℝ)) := by rw [hexp_eq]
          _ ≤ 3 * Real.sqrt C * (2 : ℝ) ^ ((α - δ₀) * (K : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le) (by positivity)
      change ∑ x ∈ W, ballotLiftIndH 1 1 (K + M) x ≤ _
      calc ∑ x ∈ W, ballotLiftIndH 1 1 (K + M) x
          = (ballotWordCount (K + M) : ℝ) * ∑ x ∈ W, ballotProbH 1 1 (K + M) x := hprob_sum
        _ ≤ (C₃₂ * (2 : ℝ) ^ (α * ((K + M : ℕ) : ℝ))) *
              (3 * (2 : ℝ) ^ (-(M : ℝ)) + 3 * Real.sqrt C * (2 : ℝ) ^ (-(γ / 2) * ((K + M : ℕ) : ℝ))) := by
            refine mul_le_mul hcnt_bd' ?_ (Finset.sum_nonneg fun x _ => hprob_wt.1 x) (by positivity)
            linarith
        _ = C₃₂ * ((2 : ℝ) ^ (α * ((K + M : ℕ) : ℝ)) * (3 * (2 : ℝ) ^ (-(M : ℝ))) +
              (2 : ℝ) ^ (α * ((K + M : ℕ) : ℝ)) * (3 * Real.sqrt C * (2 : ℝ) ^ (-(γ / 2) * ((K + M : ℕ) : ℝ)))) := by ring
        _ ≤ C₃₂ * (6 * (2 : ℝ) ^ ((α - δ₀) * (K : ℝ)) + 3 * Real.sqrt C * (2 : ℝ) ^ ((α - δ₀) * (K : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hC₃₂.le
        _ = C' * (2 : ℝ) ^ ((α - δ₀) * (K : ℝ)) := by dsimp [C']; ring
  · intro C β hC hβ hw1
    set α : ℝ := binEntropy (Real.log 2 / Real.log 3)
    have hα_pos : 0 < α := binEntropy_p0_bounds.1
    have hα_lt : α < 19 / 20 := dyadic_shell_strict_valley_exact_binEntropy_bound.1
    rcases ballot_normalised_series_summable_and_k_inv_three_halves.2.1 with ⟨C₃₂, hC₃₂, hcnt⟩
    let η : ℝ := β / 80
    have hη_pos : 0 < η := by positivity
    let C'' : ℝ := C₃₂ * (6 + 3 * Real.sqrt C)
    have hC''_pos : 0 < C'' := by positivity
    refine ⟨η, C'', hη_pos, hC''_pos, max 4 (Nat.ceil ((2 : ℝ) ^ (4 / β))),
      le_trans (by decide : 2 ≤ 4) (le_max_left 4 _), fun K hK => ?_⟩
    dsimp only
    set M : ℕ := Nat.floor ((β / 4) * Real.logb 2 (K : ℝ))
    let W := Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1))
    have hK4 : 4 ≤ K := le_trans (le_max_left _ _) hK
    have hK2 : 2 ≤ K := by omega
    have hKM2 : 2 ≤ K + M := by omega
    have hKM1 : 1 ≤ K + M := by omega
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hK_gt1 : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 1 < K)
    by_cases htot : ballotWordCount (K + M) = 0
    · have hsum0 : ∑ x ∈ W, ballotLiftIndH 1 1 (K + M) x = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have htot_eq : (∑ y : ZMod (2 ^ (K + M)), ballotLiftIndH 1 1 (K + M) y) = 0 := by
          rw [← ballotWordCount_eq_sum_ballotLiftIndH]; simp [htot]
        have hle := Finset.single_le_sum (fun y _ => ballotLiftIndH_nonneg 1 1 (K + M) y) (Finset.mem_univ x)
        linarith [ballotLiftIndH_nonneg 1 1 (K + M) x]
      change ∑ x ∈ W, ballotLiftIndH 1 1 (K + M) x ≤ _
      rw [hsum0]; positivity
    · have htot_pos_nat : 0 < ballotWordCount (K + M) := Nat.pos_of_ne_zero htot
      have htot_pos : (0 : ℝ) < (ballotWordCount (K + M) : ℝ) := by exact_mod_cast htot_pos_nat
      have hlogK_nn : 0 ≤ (β / 4) * Real.logb 2 (K : ℝ) :=
        mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) hK_gt1.le)
      have hM_lo : (β / 4) * Real.logb 2 (K : ℝ) - 1 ≤ (M : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((β / 4) * Real.logb 2 (K : ℝ)); linarith
      have hM_hi : (M : ℝ) ≤ (β / 4) * Real.logb 2 (K : ℝ) := Nat.floor_le hlogK_nn
      have hprob_sum : ∑ x ∈ W, ballotLiftIndH 1 1 (K + M) x =
          (ballotWordCount (K + M) : ℝ) * ∑ x ∈ W, ballotProbH 1 1 (K + M) x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
        unfold ballotProbH; rw [← ballotWordCount_eq_sum_ballotLiftIndH]; field_simp [htot_pos.ne']
      have hprob_wt : IsProbWeight (K + M) (ballotProbH 1 1 (K + M)) :=
        ballotProbH_isProbWeight (by rw [← ballotWordCount_eq_sum_ballotLiftIndH]; exact htot_pos)
      have htent := (tent_interval_bound_aux K M (ballotProbH 1 1 (K + M)) hprob_wt).2
      have hcnt_bd := hcnt (K + M) hKM1
      have hK_denom_pos : 0 < (K : ℝ) * Real.sqrt (K : ℝ) := by positivity
      have hdenom_mono : (K : ℝ) * Real.sqrt (K : ℝ) ≤ ((K + M : ℕ) : ℝ) * Real.sqrt ((K + M : ℕ) : ℝ) := by
        have hle : (K : ℝ) ≤ ((K + M : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right K M
        exact mul_le_mul hle (Real.sqrt_le_sqrt hle) (by positivity) (by positivity)
      have hcnt_bd' : (ballotWordCount (K + M) : ℝ) ≤
          (C₃₂ / ((K : ℝ) * Real.sqrt (K : ℝ))) * ((2 : ℝ) ^ (α * (K : ℝ)) * (2 : ℝ) ^ (α * (M : ℝ))) := by
        have hpow_sp : (2 : ℝ) ^ (α * ((K + M : ℕ) : ℝ)) = (2 : ℝ) ^ (α * (K : ℝ)) * (2 : ℝ) ^ (α * (M : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
        rw [← hpow_sp]
        exact hcnt_bd.trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hC₃₂.le hK_denom_pos hdenom_mono) (Real.rpow_pos_of_pos (by norm_num) _).le)
      have hw1_KM : w1Dist (K + M) (ballotProbH 1 1 (K + M)) ≤ C * ((K + M : ℕ) : ℝ) ^ (-β) :=
        hw1 (K + M) hKM2
      have hK_rpow_le : ((K + M : ℕ) : ℝ) ^ (-β) ≤ (K : ℝ) ^ (-β) := by
        have hle : (K : ℝ) ≤ ((K + M : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right K M
        exact Real.rpow_le_rpow_of_nonpos hK_pos hle (by linarith)
      have hsqrt_w1 : Real.sqrt (w1Dist (K + M) (ballotProbH 1 1 (K + M))) ≤
          Real.sqrt C * (K : ℝ) ^ (-(β / 2)) := by
        have h1 : Real.sqrt (w1Dist (K + M) (ballotProbH 1 1 (K + M))) ≤ Real.sqrt (C * (K : ℝ) ^ (-β)) :=
          Real.sqrt_le_sqrt (hw1_KM.trans (mul_le_mul_of_nonneg_left hK_rpow_le hC.le))
        have hsq_eq : (K : ℝ) ^ (-β) = ((K : ℝ) ^ (-(β / 2))) ^ 2 := by
          rw [← Real.rpow_natCast ((K : ℝ) ^ (-(β / 2))) 2, ← Real.rpow_mul hK_pos.le]
          congr 1; ring
        have h2 : Real.sqrt (C * (K : ℝ) ^ (-β)) = Real.sqrt C * (K : ℝ) ^ (-(β / 2)) := by
          rw [hsq_eq, Real.sqrt_mul hC.le, Real.sqrt_sq (Real.rpow_pos_of_pos hK_pos _).le]
        exact h1.trans_eq h2
      have htwoM : (1 : ℝ) / (2 ^ M : ℝ) + 2 / (2 ^ (K + M) : ℝ) ≤ 3 * (2 : ℝ) ^ (-(M : ℝ)) := by
        have h2M_pos : (0 : ℝ) < (2 ^ M : ℝ) := by positivity
        have hpow_le : (2 ^ M : ℝ) ≤ (2 ^ (K + M) : ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
        have hdiv1 : (1 : ℝ) / (2 ^ M : ℝ) = (2 : ℝ) ^ (-(M : ℝ)) := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
        have hdiv2 : (2 : ℝ) / (2 ^ (K + M) : ℝ) ≤ 2 * (2 : ℝ) ^ (-(M : ℝ)) := by
          rw [← hdiv1, mul_one_div]
          exact div_le_div_of_nonneg_left (by norm_num) h2M_pos hpow_le
        linarith
      have hrpow_logK : ∀ t : ℝ, (2 : ℝ) ^ (t * Real.logb 2 (K : ℝ)) = (K : ℝ) ^ t := fun t => by
        rw [mul_comm t (Real.logb 2 (K : ℝ)), Real.rpow_mul (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) hK_pos]
      have hterm1 : (2 : ℝ) ^ (α * (M : ℝ)) * (3 * (2 : ℝ) ^ (-(M : ℝ))) ≤ 6 * (K : ℝ) ^ (-η) := by
        have hexp_eq : (2 : ℝ) ^ (α * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ)) = (2 : ℝ) ^ (-(1 - α) * (M : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        have hexp_le : -(1 - α) * (M : ℝ) ≤ (-η) * Real.logb 2 (K : ℝ) + 1 := by
          have h1 : (1 / 20 : ℝ) * ((β / 4) * Real.logb 2 (K : ℝ) - 1) ≤ (1 - α) * (M : ℝ) := by
            have ha : (1 / 20 : ℝ) * (M : ℝ) ≤ (1 - α) * (M : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg M)
            have hb : (1 / 20 : ℝ) * ((β / 4) * Real.logb 2 (K : ℝ) - 1) ≤ (1 / 20 : ℝ) * (M : ℝ) :=
              mul_le_mul_of_nonneg_left hM_lo (by norm_num)
            exact hb.trans ha
          dsimp [η]; linarith
        calc (2 : ℝ) ^ (α * (M : ℝ)) * (3 * (2 : ℝ) ^ (-(M : ℝ)))
            = 3 * (2 : ℝ) ^ (-(1 - α) * (M : ℝ)) := by rw [← hexp_eq]; ring
          _ ≤ 3 * (2 : ℝ) ^ ((-η) * Real.logb 2 (K : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le) (by norm_num)
          _ = 6 * (K : ℝ) ^ (-η) := by
              rw [Real.rpow_add (by norm_num), Real.rpow_one, hrpow_logK (-η)]; ring
      have hterm2 : (2 : ℝ) ^ (α * (M : ℝ)) * (3 * Real.sqrt C * (K : ℝ) ^ (-(β / 2))) ≤
          3 * Real.sqrt C * (K : ℝ) ^ (-η) := by
        have h2aM : (2 : ℝ) ^ (α * (M : ℝ)) ≤ (K : ℝ) ^ (β / 4) := by
          calc (2 : ℝ) ^ (α * (M : ℝ))
              ≤ (2 : ℝ) ^ (1 * (M : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
                  (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg M))
            _ ≤ (2 : ℝ) ^ ((β / 4) * Real.logb 2 (K : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = (K : ℝ) ^ (β / 4) := hrpow_logK (β / 4)
        have hK_comb : (K : ℝ) ^ (β / 4) * (K : ℝ) ^ (-(β / 2)) ≤ (K : ℝ) ^ (-η) := by
          rw [← Real.rpow_add hK_pos]
          refine Real.rpow_le_rpow_of_exponent_le hK_gt1.le ?_
          dsimp [η]; linarith
        calc (2 : ℝ) ^ (α * (M : ℝ)) * (3 * Real.sqrt C * (K : ℝ) ^ (-(β / 2)))
            = 3 * Real.sqrt C * ((2 : ℝ) ^ (α * (M : ℝ)) * (K : ℝ) ^ (-(β / 2))) := by ring
          _ ≤ 3 * Real.sqrt C * ((K : ℝ) ^ (β / 4) * (K : ℝ) ^ (-(β / 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2aM (Real.rpow_pos_of_pos hK_pos _).le) (by positivity)
          _ ≤ 3 * Real.sqrt C * (K : ℝ) ^ (-η) :=
              mul_le_mul_of_nonneg_left hK_comb (by positivity)
      have hK_neg_η : (K : ℝ) ^ (-η) = 1 / (K : ℝ) ^ η := by
        rw [Real.rpow_neg hK_pos.le, one_div]
      change ∑ x ∈ W, ballotLiftIndH 1 1 (K + M) x ≤ _
      calc ∑ x ∈ W, ballotLiftIndH 1 1 (K + M) x
          = (ballotWordCount (K + M) : ℝ) * ∑ x ∈ W, ballotProbH 1 1 (K + M) x := hprob_sum
        _ ≤ ((C₃₂ / ((K : ℝ) * Real.sqrt (K : ℝ))) * ((2 : ℝ) ^ (α * (K : ℝ)) * (2 : ℝ) ^ (α * (M : ℝ)))) *
              (3 * (2 : ℝ) ^ (-(M : ℝ)) + 3 * Real.sqrt C * (K : ℝ) ^ (-(β / 2))) := by
            refine mul_le_mul hcnt_bd' ?_ (Finset.sum_nonneg fun x _ => hprob_wt.1 x) (by positivity)
            linarith
        _ = ((C₃₂ / ((K : ℝ) * Real.sqrt (K : ℝ))) * (2 : ℝ) ^ (α * (K : ℝ))) *
              ((2 : ℝ) ^ (α * (M : ℝ)) * (3 * (2 : ℝ) ^ (-(M : ℝ))) +
               (2 : ℝ) ^ (α * (M : ℝ)) * (3 * Real.sqrt C * (K : ℝ) ^ (-(β / 2)))) := by ring
        _ ≤ ((C₃₂ / ((K : ℝ) * Real.sqrt (K : ℝ))) * (2 : ℝ) ^ (α * (K : ℝ))) *
              (6 * (K : ℝ) ^ (-η) + 3 * Real.sqrt C * (K : ℝ) ^ (-η)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
        _ = (C'' / (((K : ℝ) * Real.sqrt (K : ℝ)) * (K : ℝ) ^ η)) * (2 : ℝ) ^ (α * (K : ℝ)) := by
            rw [hK_neg_η]; dsimp [C'']; ring
  · intro a ε n₀ m _ha hstep
    induction m with
    | zero => simp
    | succ k ih =>
        have hsk := hstep (n₀ + k)
        rw [Nat.add_assoc] at hsk
        calc a (n₀ + (k + 1))
            ≤ (1 / 3 : ℝ) * a (n₀ + k) + ε (n₀ + k) := hsk
          _ ≤ (1 / 3 : ℝ) * ((1 / 3 : ℝ) ^ k * a n₀ +
                ∑ j ∈ Finset.range k, (1 / 3 : ℝ) ^ (k - 1 - j) * ε (n₀ + j)) + ε (n₀ + k) :=
              add_le_add (mul_le_mul_of_nonneg_left ih (by norm_num)) le_rfl
          _ = (1 / 3 : ℝ) ^ (k + 1) * a n₀ +
                ((∑ j ∈ Finset.range k, (1 / 3 : ℝ) * ((1 / 3 : ℝ) ^ (k - 1 - j) * ε (n₀ + j))) +
                  ε (n₀ + k)) := by
              rw [mul_add, Finset.mul_sum, ← mul_assoc, pow_succ']; ring
          _ = (1 / 3 : ℝ) ^ (k + 1) * a n₀ +
                ∑ j ∈ Finset.range (k + 1), (1 / 3 : ℝ) ^ ((k + 1) - 1 - j) * ε (n₀ + j) := by
              congr 1
              rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
              congr 1
              refine Finset.sum_congr rfl fun j hj => ?_
              have hj_lt : j < k := Finset.mem_range.mp hj
              have hsub : k - j = (k - 1 - j) + 1 := by omega
              rw [hsub, pow_succ']; ring
  · exact ⟨20, 10, by decide, by decide, by norm_num⟩

end CollatzAnalytic.WassersteinPrependingContraction

/- APAF Bioinformatics | WassersteinPrependingContraction.lean | Approved | 2026-12-10 -/
