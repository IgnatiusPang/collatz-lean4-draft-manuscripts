/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CollatzAnalytic.LowPassFourierCore
import CollatzAnalytic.LowPassBallotTeleportationAndMartingale
import CollatzAnalytic.SpitzerBallotCore
import CollatzAnalytic.WassersteinIntervalCore

/-!
# Supporting Core: One-Step `W₁` Contraction, Antipodal Appending & Tent Bounds (`Track 26A`)

Isolates the modular core lemmas for `WassersteinPrependingContraction.lean`:
- `one_step_w1_contraction_aux`: 1-step Kantorovich-Rubinstein `W₁` contraction inequality.
- `antipodal_pair_ballotLiftInd`, `antipodal_univ_sum_pair`, `antipodal_mod3_perm_halving`:
  exact `1/2` antipodal appending identities on `[0, 1]` and `ZMod 3`.
- `ballotWordCount_eq_sum_ballotLiftIndH` and `tent_interval_bound_aux`:
  zero-Fourier 1-Lipschitz tent-function dyadic short-interval bound.
-/

namespace CollatzAnalytic.WassersteinAntipodalCore

open scoped BigOperators
open Real
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.LowPassBallotTeleportationAndMartingale
open CollatzAnalytic.SpitzerBallotCore
open CollatzAnalytic.WassersteinIntervalCore

/-- Normalised `s₀`-shifted strict-ballot probability weight `ballotProbH (3 ^ s₀) 1 L`. -/
noncomputable def ballotProb (s₀ L : ℕ) : ZMod (2 ^ L) → ℝ :=
  ballotProbH (3 ^ s₀) 1 L

lemma ballotProb_eq_ballotLiftInd (s₀ L : ℕ) :
    ballotProb s₀ L =
      fun x => ballotLiftInd s₀ L x / ∑ y : ZMod (2 ^ L), ballotLiftInd s₀ L y := by
  unfold ballotProb ballotProbH
  rw [ballotLiftInd_eq_ballotLiftIndH]

lemma gzero_shift_isOneLip {g : ℝ → ℝ} (hg : IsOneLip g) :
    let g' : ℝ → ℝ := fun t => g t - g 0
    IsOneLip g' ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |g' t| ≤ 1 := by
  intro g'
  refine ⟨fun a b ha0 ha1 hb0 hb1 => ?_, fun t ht0 ht1 => ?_⟩
  · dsimp [g']; rw [sub_sub_sub_cancel_right]; exact hg a b ha0 ha1 hb0 hb1
  · dsimp [g']
    calc |g t - g 0| ≤ |t - 0| := hg t 0 ht0 ht1 (by norm_num) (by norm_num)
      _ = t := by rw [sub_zero, abs_of_nonneg ht0]
      _ ≤ 1 := ht1

lemma scaled_branch_isOneLip (r : ℕ) (hr : r < 3) {g : ℝ → ℝ} (hg : IsOneLip g) :
    IsOneLip (fun t : ℝ => 3 * g ((t + (r : ℝ)) / 3)) := by
  intro a b ha0 ha1 hb0 hb1
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hr2 : (r : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp hr
  have h1a : 0 ≤ (a + (r : ℝ)) / 3 := by positivity
  have h2a : (a + (r : ℝ)) / 3 ≤ 1 := by linarith
  have h1b : 0 ≤ (b + (r : ℝ)) / 3 := by positivity
  have h2b : (b + (r : ℝ)) / 3 ≤ 1 := by linarith
  have hlip := hg _ _ h1a h2a h1b h2b
  calc |3 * g ((a + (r : ℝ)) / 3) - 3 * g ((b + (r : ℝ)) / 3)|
      = 3 * |g ((a + (r : ℝ)) / 3) - g ((b + (r : ℝ)) / 3)| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num)]
    _ ≤ 3 * |(a + (r : ℝ)) / 3 - (b + (r : ℝ)) / 3| := mul_le_mul_of_nonneg_left hlip (by norm_num)
    _ = |a - b| := by
          rw [show (a + (r : ℝ)) / 3 - (b + (r : ℝ)) / 3 = (a - b) / 3 by ring,
            abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
          ring

lemma abs_unifGrid_branch_le_one (L r : ℕ) (hr : r < 3) {g : ℝ → ℝ}
    (hg_bd : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |g t| ≤ 1) :
    |unifGrid L (fun t => g ((t + (r : ℝ)) / 3))| ≤ 1 := by
  have h2L : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
  have hr2 : (r : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp hr
  unfold unifGrid
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 ^ L : ℝ))]
  calc (1 / (2 ^ L : ℝ)) * |∑ x : ZMod (2 ^ L), g ((gridPt L x + (r : ℝ)) / 3)|
      ≤ (1 / (2 ^ L : ℝ)) * ∑ x : ZMod (2 ^ L), |g ((gridPt L x + (r : ℝ)) / 3)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (2 ^ L : ℝ)) * ∑ _x : ZMod (2 ^ L), (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
        have hx := gridPt_mem_Icc L x
        exact hg_bd _ (by linarith [hx.1, (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]) (by linarith [hx.2])
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
        push_cast; field_simp [h2L.ne']

lemma one_step_w1_contraction_aux (L numH denH : ℕ) (hH : 2 * denH < numH)
    (hpos : 0 < ∑ y : ZMod (2 ^ (L + 1)), ballotLiftIndH numH denH (L + 1) y) :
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
            (∑ r ∈ Finset.range 3, |w_r r - 1 / 3|) + 2 / (2 ^ L : ℝ)) := by
  intro M₀ M₁ p₀ p₁ μ₀ μ₁ w_r ν_r
  have hmix := ballotProbH_eq_even_odd_mixture hH hpos
  have hMsum : M₀ + M₁ = ∑ y : ZMod (2 ^ (L + 1)), ballotLiftIndH numH denH (L + 1) y := hmix.1
  have hMtot_pos : 0 < M₀ + M₁ := hMsum ▸ hpos
  have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg fun x _ => ballotLiftIndH_nonneg _ _ _ x
  have hM₁_nn : 0 ≤ M₁ := Finset.sum_nonneg fun x _ => ballotLiftIndH_nonneg _ _ _ x
  have hp₀_nn : 0 ≤ p₀ := div_nonneg hM₀_nn hMtot_pos.le
  have hp₁_nn : 0 ≤ p₁ := div_nonneg hM₁_nn hMtot_pos.le
  have hp_sum : p₀ + p₁ = 1 := by
    dsimp [p₀, p₁]; rw [← add_div, div_self hMtot_pos.ne']
  have hprob_parent : IsProbWeight (L + 1) (ballotProbH numH denH (L + 1)) :=
    ballotProbH_isProbWeight hpos
  have hprob_unif : IsProbWeight L (fun _ : ZMod (2 ^ L) => 1 / (2 ^ L : ℝ)) := by
    have h2L : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
    refine ⟨fun _ => by positivity, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    push_cast; field_simp [h2L.ne']
  have hprob_μ₀ : IsProbWeight L μ₀ := by
    dsimp [μ₀]; split_ifs with h0
    · exact hprob_unif
    · exact ballotProbH_isProbWeight (lt_of_le_of_ne hM₀_nn (Ne.symm h0))
  have hprob_μ₁ : IsProbWeight L μ₁ := by
    dsimp [μ₁]; split_ifs with h1
    · exact hprob_unif
    · exact ballotProbH_isProbWeight (lt_of_le_of_ne hM₁_nn (Ne.symm h1))
  have hw_r_nn : ∀ r : ℕ, 0 ≤ w_r r := fun r => by
    dsimp [w_r, mod3BranchMass]; exact Finset.sum_nonneg fun x _ => hprob_μ₁.1 x
  have hprob_ν : ∀ r : ℕ, IsProbWeight L (ν_r r) := fun r => by
    by_cases hr : w_r r = 0
    · refine ⟨fun x => ?_, ?_⟩
      · dsimp only [ν_r]; rw [if_pos hr]; positivity
      · have hfun : (fun x : ZMod (2 ^ L) => ν_r r x) = fun _ => 1 / (2 ^ L : ℝ) := funext fun x => by
          dsimp only [ν_r]; exact if_pos hr
        simp_rw [hfun]; exact hprob_unif.2
    · refine ⟨fun x => ?_, ?_⟩
      · dsimp only [ν_r]; rw [if_neg hr]
        by_cases hrx : oddBranchR L x = r
        · rw [if_pos hrx]; exact div_nonneg (hprob_μ₁.1 x) (hw_r_nn r)
        · rw [if_neg hrx]
      · have hterm : ∀ x : ZMod (2 ^ L), ν_r r x = if oddBranchR L x = r then μ₁ x / w_r r else 0 := fun x => by
          dsimp only [ν_r]; exact if_neg hr
        simp_rw [hterm]
        have hfilt : (∑ x : ZMod (2 ^ L), if oddBranchR L x = r then μ₁ x / w_r r else 0) =
            (∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => oddBranchR L x = r), μ₁ x) / w_r r := by
          rw [Finset.sum_div, Finset.sum_filter]
        exact hfilt.trans (div_self hr)
  have hw_sum : ∑ r ∈ Finset.range 3, w_r r = 1 := sum_mod3BranchMass hprob_μ₁
  have hdisj : Disjoint (Finset.image (mulTwoLift L) Finset.univ)
      (Finset.image (oddPrependLift L) Finset.univ) := by
    rw [Finset.disjoint_left]
    rintro y hy0 hy1
    rcases Finset.mem_image.mp hy0 with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hy1 with ⟨x₂, _, heq⟩
    exact mulTwoLift_ne_oddPrependLift L x₁ x₂ heq.symm
  have hunion : Finset.image (mulTwoLift L) Finset.univ ∪
      Finset.image (oddPrependLift L) Finset.univ = (Finset.univ : Finset (ZMod (2 ^ (L + 1)))) := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (mulTwoLift_inj L),
      Finset.card_image_of_injective _ (oddPrependLift_inj L),
      Finset.card_univ, ZMod.card, ZMod.card, pow_succ]
    ring
  have hrhs_nn : 0 ≤ p₀ * (w1Dist L μ₀ + 1 / (2 ^ (L + 1) : ℝ)) +
      p₁ * ((1 / 3 : ℝ) * (∑ r ∈ Finset.range 3, w_r r * w1Dist L (ν_r r)) +
        (∑ r ∈ Finset.range 3, |w_r r - 1 / 3|) + 2 / (2 ^ L : ℝ)) := by
    refine add_nonneg (mul_nonneg hp₀_nn (add_nonneg (w1Dist_nonneg L μ₀) (by positivity)))
      (mul_nonneg hp₁_nn (add_nonneg (add_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun r _ => mul_nonneg (hw_r_nn r) (w1Dist_nonneg L (ν_r r))))
        (Finset.sum_nonneg fun r _ => abs_nonneg _)) (by positivity)))
  refine w1Dist_le_of_forall hrhs_nn fun g hg => ?_
  let g' : ℝ → ℝ := fun t => g t - g 0
  obtain ⟨hg'_lip, hg'_bd⟩ := gzero_shift_isOneLip hg
  have hshift_eq : expectGrid (L + 1) (ballotProbH numH denH (L + 1)) g - unifGrid (L + 1) g =
      expectGrid (L + 1) (ballotProbH numH denH (L + 1)) g' - unifGrid (L + 1) g' := by
    dsimp [g']
    rw [expectGrid_sub_const hprob_parent g (g 0), unifGrid_sub_const (L + 1) g (g 0)]
    ring
  rw [hshift_eq]
  have heven_sum : ∑ x : ZMod (2 ^ L), ballotProbH numH denH (L + 1) (mulTwoLift L x) *
        g' (gridPt (L + 1) (mulTwoLift L x)) = p₀ * expectGrid L μ₀ g' := by
    by_cases h0 : M₀ = 0
    · have hp0 : p₀ = 0 := by dsimp [p₀]; rw [h0, zero_div]
      rw [hp0, zero_mul]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [hmix.2.1 x]
      have hval0 : ballotLiftIndH numH (2 * denH) L x = 0 := by
        have hle : ballotLiftIndH numH (2 * denH) L x ≤ M₀ :=
          Finset.single_le_sum (fun y _ => ballotLiftIndH_nonneg _ _ _ y) (Finset.mem_univ x)
        linarith [ballotLiftIndH_nonneg numH (2 * denH) L x]
      rw [hval0, zero_div, zero_mul]
    · have hterm : ∀ x : ZMod (2 ^ L),
          ballotProbH numH denH (L + 1) (mulTwoLift L x) * g' (gridPt (L + 1) (mulTwoLift L x)) =
          p₀ * (μ₀ x * g' (gridPt L x)) := fun x => by
        rw [hmix.2.1 x, mulTwoLift_gridPt_eq]
        have hμ₀ : μ₀ x = ballotLiftIndH numH (2 * denH) L x / M₀ := by
          dsimp only [μ₀]; rw [if_neg h0]; rfl
        rw [hμ₀]
        change (ballotLiftIndH numH (2 * denH) L x / (M₀ + M₁)) * g' (gridPt L x) =
          (M₀ / (M₀ + M₁)) * ((ballotLiftIndH numH (2 * denH) L x / M₀) * g' (gridPt L x))
        field_simp [hMtot_pos.ne', h0]
      unfold expectGrid
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => hterm x
  have hodd_sum : ∑ x : ZMod (2 ^ L), ballotProbH numH denH (L + 1) (oddPrependLift L x) *
        g' (gridPt (L + 1) (oddPrependLift L x)) =
      p₁ * ∑ x : ZMod (2 ^ L), μ₁ x * g' (gridPt (L + 1) (oddPrependLift L x)) := by
    by_cases h1 : M₁ = 0
    · have hp1 : p₁ = 0 := by dsimp [p₁]; rw [h1, zero_div]
      rw [hp1, zero_mul]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [hmix.2.2 x]
      have hval0 : ballotLiftIndH (3 * numH) (2 * denH) L x = 0 := by
        have hle : ballotLiftIndH (3 * numH) (2 * denH) L x ≤ M₁ :=
          Finset.single_le_sum (fun y _ => ballotLiftIndH_nonneg _ _ _ y) (Finset.mem_univ x)
        linarith [ballotLiftIndH_nonneg (3 * numH) (2 * denH) L x]
      rw [hval0, zero_div, zero_mul]
    · have hterm : ∀ x : ZMod (2 ^ L),
          ballotProbH numH denH (L + 1) (oddPrependLift L x) * g' (gridPt (L + 1) (oddPrependLift L x)) =
          p₁ * (μ₁ x * g' (gridPt (L + 1) (oddPrependLift L x))) := fun x => by
        rw [hmix.2.2 x]
        have hμ₁ : μ₁ x = ballotLiftIndH (3 * numH) (2 * denH) L x / M₁ := by
          dsimp only [μ₁]; rw [if_neg h1]; rfl
        rw [hμ₁]
        change (ballotLiftIndH (3 * numH) (2 * denH) L x / (M₀ + M₁)) * _ =
          (M₁ / (M₀ + M₁)) * ((ballotLiftIndH (3 * numH) (2 * denH) L x / M₁) * _)
        field_simp [hMtot_pos.ne', h1]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => hterm x
  have hexp_split : expectGrid (L + 1) (ballotProbH numH denH (L + 1)) g' =
      p₀ * expectGrid L μ₀ g' +
      p₁ * ∑ x : ZMod (2 ^ L), μ₁ x * g' (gridPt (L + 1) (oddPrependLift L x)) := by
    calc expectGrid (L + 1) (ballotProbH numH denH (L + 1)) g'
        = (∑ y ∈ Finset.image (mulTwoLift L) Finset.univ,
              ballotProbH numH denH (L + 1) y * g' (gridPt (L + 1) y)) +
            (∑ y ∈ Finset.image (oddPrependLift L) Finset.univ,
              ballotProbH numH denH (L + 1) y * g' (gridPt (L + 1) y)) := by
            unfold expectGrid; rw [← hunion, Finset.sum_union hdisj]
      _ = (∑ x : ZMod (2 ^ L), ballotProbH numH denH (L + 1) (mulTwoLift L x) *
              g' (gridPt (L + 1) (mulTwoLift L x))) +
            (∑ x : ZMod (2 ^ L), ballotProbH numH denH (L + 1) (oddPrependLift L x) *
              g' (gridPt (L + 1) (oddPrependLift L x))) := by
            rw [Finset.sum_image (fun x₁ _ x₂ _ h => mulTwoLift_inj L h),
              Finset.sum_image (fun x₁ _ x₂ _ h => oddPrependLift_inj L h)]
      _ = p₀ * expectGrid L μ₀ g' +
            p₁ * ∑ x : ZMod (2 ^ L), μ₁ x * g' (gridPt (L + 1) (oddPrependLift L x)) := by
            rw [heven_sum, hodd_sum]
  have hodd_approx : |∑ x : ZMod (2 ^ L), μ₁ x * g' (gridPt (L + 1) (oddPrependLift L x)) -
      unifGrid (L + 1) g'| ≤
      (1 / 3 : ℝ) * (∑ r ∈ Finset.range 3, w_r r * w1Dist L (ν_r r)) +
        (∑ r ∈ Finset.range 3, |w_r r - 1 / 3|) + 2 / (2 ^ L : ℝ) := by
    have hshift_pts : |∑ x : ZMod (2 ^ L), μ₁ x * g' (gridPt (L + 1) (oddPrependLift L x)) -
        ∑ x : ZMod (2 ^ L), μ₁ x * g' ((gridPt L x + (oddBranchR L x : ℝ)) / 3)| ≤
        1 / (3 * (2 ^ (L + 1) : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      have hsub_rw : ∀ x : ZMod (2 ^ L),
          μ₁ x * g' (gridPt (L + 1) (oddPrependLift L x)) -
            μ₁ x * g' ((gridPt L x + (oddBranchR L x : ℝ)) / 3) =
          μ₁ x * (g' (gridPt (L + 1) (oddPrependLift L x)) -
            g' ((gridPt L x + (oddBranchR L x : ℝ)) / 3)) := fun x => by ring
      simp_rw [hsub_rw]
      calc |∑ x : ZMod (2 ^ L), μ₁ x * (g' (gridPt (L + 1) (oddPrependLift L x)) -
              g' ((gridPt L x + (oddBranchR L x : ℝ)) / 3))|
          ≤ ∑ x : ZMod (2 ^ L), |μ₁ x * (g' (gridPt (L + 1) (oddPrependLift L x)) -
              g' ((gridPt L x + (oddBranchR L x : ℝ)) / 3))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : ZMod (2 ^ L), μ₁ x * (1 / (3 * (2 ^ (L + 1) : ℝ))) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [abs_mul, abs_of_nonneg (hprob_μ₁.1 x)]
            have ha := gridPt_mem_Icc (L + 1) (oddPrependLift L x)
            have hx := gridPt_mem_Icc L x
            have hr2 : (oddBranchR L x : ℝ) ≤ 2 := by
              exact_mod_cast Nat.lt_succ_iff.mp (oddBranchR_lt_three L x)
            have hb0 : 0 ≤ (gridPt L x + (oddBranchR L x : ℝ)) / 3 := by
              linarith [hx.1, (Nat.cast_nonneg (oddBranchR L x) : (0 : ℝ) ≤ oddBranchR L x)]
            have hb1 : (gridPt L x + (oddBranchR L x : ℝ)) / 3 ≤ 1 := by linarith [hx.2]
            have hlip := hg'_lip _ _ ha.1 ha.2 hb0 hb1
            have hpt : |gridPt (L + 1) (oddPrependLift L x) - (gridPt L x + (oddBranchR L x : ℝ)) / 3| =
                1 / (3 * (2 ^ (L + 1) : ℝ)) := by
              rw [oddPrependLift_gridPt_eq, sub_sub_cancel_left, abs_neg,
                abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (3 * (2 ^ (L + 1) : ℝ)))]
            exact mul_le_mul_of_nonneg_left (hlip.trans_eq hpt) (hprob_μ₁.1 x)
        _ = 1 / (3 * (2 ^ (L + 1) : ℝ)) := by rw [← Finset.sum_mul, hprob_μ₁.2, one_mul]
    have hbranch_sum : ∑ x : ZMod (2 ^ L), μ₁ x * g' ((gridPt L x + (oddBranchR L x : ℝ)) / 3) =
        ∑ r ∈ Finset.range 3, w_r r * expectGrid L (ν_r r) (fun t => g' ((t + (r : ℝ)) / 3)) := by
      have hpart : (Finset.range 3).biUnion (fun r => Finset.univ.filter (fun x : ZMod (2 ^ L) => oddBranchR L x = r)) =
          Finset.univ := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun _ => trivial, fun _ => ⟨oddBranchR L x, oddBranchR_lt_three L x, rfl⟩⟩
      conv_lhs => rw [← hpart]
      rw [Finset.sum_biUnion (fun r₁ _ r₂ _ hne => Finset.disjoint_filter.mpr fun x _ h1 h2 => hne (h1.symm.trans h2))]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hwr : w_r r = 0
      · rw [hwr, zero_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hle : μ₁ x ≤ w_r r := Finset.single_le_sum (fun y _ => hprob_μ₁.1 y) hx
        have hμ0 : μ₁ x = 0 := by linarith [hprob_μ₁.1 x]
        rw [hμ0, zero_mul]
      · unfold expectGrid
        rw [Finset.mul_sum]
        have hfilt_ν : ∑ x : ZMod (2 ^ L), w_r r * (ν_r r x * g' ((gridPt L x + (r : ℝ)) / 3)) =
            ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => oddBranchR L x = r),
              w_r r * (ν_r r x * g' ((gridPt L x + (r : ℝ)) / 3)) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp only [ν_r]; rw [if_neg hwr]
          by_cases hrx : oddBranchR L x = r
          · simp [hrx]
          · simp [hrx]
        rw [hfilt_ν]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hrx : oddBranchR L x = r := (Finset.mem_filter.mp hx).2
        dsimp only [ν_r]
        rw [if_neg hwr, if_pos hrx, hrx]
        field_simp [hwr]
    let B : ℕ → ℝ := fun r => unifGrid L (fun t => g' ((t + (r : ℝ)) / 3))
    have hterm_bd : ∀ r ∈ Finset.range 3,
        |w_r r * expectGrid L (ν_r r) (fun t => g' ((t + (r : ℝ)) / 3)) - (1 / 3 : ℝ) * B r| ≤
          (1 / 3 : ℝ) * (w_r r * w1Dist L (ν_r r)) + |w_r r - 1 / 3| := by
      intro r hr
      have hr3 : r < 3 := Finset.mem_range.mp hr
      have hid : w_r r * expectGrid L (ν_r r) (fun t => g' ((t + (r : ℝ)) / 3)) - (1 / 3 : ℝ) * B r =
          w_r r * (expectGrid L (ν_r r) (fun t => g' ((t + (r : ℝ)) / 3)) - B r) +
          (w_r r - 1 / 3) * B r := by ring
      have hlip3 := scaled_branch_isOneLip r hr3 hg'_lip
      have hw1_r : |expectGrid L (ν_r r) (fun t => g' ((t + (r : ℝ)) / 3)) - B r| ≤
          (1 / 3 : ℝ) * w1Dist L (ν_r r) := by
        have hsc1 : expectGrid L (ν_r r) (fun t => 3 * g' ((t + (r : ℝ)) / 3)) =
            3 * expectGrid L (ν_r r) (fun t => g' ((t + (r : ℝ)) / 3)) := by
          unfold expectGrid; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        have hsc2 : unifGrid L (fun t => 3 * g' ((t + (r : ℝ)) / 3)) = 3 * B r := by
          dsimp [B]; unfold unifGrid; rw [← Finset.mul_sum, mul_left_comm]
        have hsc : expectGrid L (ν_r r) (fun t => 3 * g' ((t + (r : ℝ)) / 3)) -
            unifGrid L (fun t => 3 * g' ((t + (r : ℝ)) / 3)) =
            3 * (expectGrid L (ν_r r) (fun t => g' ((t + (r : ℝ)) / 3)) - B r) := by
          rw [hsc1, hsc2]; ring
        have hbd := abs_expectGrid_sub_unifGrid_le_w1Dist (hprob_ν r) hlip3
        rw [hsc, abs_mul, abs_of_nonneg (by norm_num)] at hbd
        linarith
      have hB_bd : |B r| ≤ 1 := abs_unifGrid_branch_le_one L r hr3 hg'_bd
      rw [hid]
      calc |w_r r * (expectGrid L (ν_r r) (fun t => g' ((t + (r : ℝ)) / 3)) - B r) +
            (w_r r - 1 / 3) * B r|
          ≤ |w_r r * (expectGrid L (ν_r r) (fun t => g' ((t + (r : ℝ)) / 3)) - B r)| +
            |(w_r r - 1 / 3) * B r| := abs_add_le _ _
        _ = w_r r * |expectGrid L (ν_r r) (fun t => g' ((t + (r : ℝ)) / 3)) - B r| +
            |w_r r - 1 / 3| * |B r| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (hw_r_nn r)]
        _ ≤ w_r r * ((1 / 3 : ℝ) * w1Dist L (ν_r r)) + |w_r r - 1 / 3| * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hw1_r (hw_r_nn r))
              (mul_le_mul_of_nonneg_left hB_bd (abs_nonneg _))
        _ = (1 / 3 : ℝ) * (w_r r * w1Dist L (ν_r r)) + |w_r r - 1 / 3| := by ring
    have hgrid3 := abs_threeBranch_unifGrid_sub_le L hg'_lip
    have htri1 : |∑ r ∈ Finset.range 3, w_r r * expectGrid L (ν_r r) (fun t => g' ((t + (r : ℝ)) / 3)) -
        (1 / 3 : ℝ) * ∑ r ∈ Finset.range 3, B r| ≤
        (1 / 3 : ℝ) * (∑ r ∈ Finset.range 3, w_r r * w1Dist L (ν_r r)) +
          ∑ r ∈ Finset.range 3, |w_r r - 1 / 3| := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc |∑ r ∈ Finset.range 3, (w_r r * expectGrid L (ν_r r) (fun t => g' ((t + (r : ℝ)) / 3)) -
              (1 / 3 : ℝ) * B r)|
          ≤ ∑ r ∈ Finset.range 3, |w_r r * expectGrid L (ν_r r) (fun t => g' ((t + (r : ℝ)) / 3)) -
              (1 / 3 : ℝ) * B r| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ Finset.range 3, ((1 / 3 : ℝ) * (w_r r * w1Dist L (ν_r r)) + |w_r r - 1 / 3|) :=
            Finset.sum_le_sum hterm_bd
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have herr_sum : 1 / (3 * (2 ^ (L + 1) : ℝ)) + 1 / (2 ^ L : ℝ) ≤ 2 / (2 ^ L : ℝ) := by
      have h2L : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
      have hpow : (2 : ℝ) ^ (L + 1) = 2 * (2 ^ L : ℝ) := by rw [pow_succ]; ring
      rw [hpow]; field_simp [h2L.ne']; norm_num
    have hsplit_abs : ∀ a b c d : ℝ, |a - d| ≤ |a - b| + |b - c| + |c - d| := fun a b c d => by
      have h1 := abs_sub_le a b d
      have h2 := abs_sub_le b c d
      linarith
    have hmain := hsplit_abs
      (∑ x : ZMod (2 ^ L), μ₁ x * g' (gridPt (L + 1) (oddPrependLift L x)))
      (∑ x : ZMod (2 ^ L), μ₁ x * g' ((gridPt L x + (oddBranchR L x : ℝ)) / 3))
      ((1 / 3 : ℝ) * ∑ r ∈ Finset.range 3, B r)
      (unifGrid (L + 1) g')
    rw [hbranch_sum] at hshift_pts hmain
    dsimp [B] at htri1 hgrid3 hmain
    linarith
  have heven_approx : |expectGrid L μ₀ g' - unifGrid (L + 1) g'| ≤ w1Dist L μ₀ + 1 / (2 ^ (L + 1) : ℝ) := by
    have h1 := abs_expectGrid_sub_unifGrid_le_w1Dist hprob_μ₀ hg'_lip
    have h2 := abs_unifGrid_succ_sub_le L hg'_lip
    rw [abs_sub_comm] at h2
    linarith [abs_sub_le (expectGrid L μ₀ g') (unifGrid L g') (unifGrid (L + 1) g')]
  calc |expectGrid (L + 1) (ballotProbH numH denH (L + 1)) g' - unifGrid (L + 1) g'|
      = |p₀ * (expectGrid L μ₀ g' - unifGrid (L + 1) g') +
          p₁ * (∑ x : ZMod (2 ^ L), μ₁ x * g' (gridPt (L + 1) (oddPrependLift L x)) - unifGrid (L + 1) g')| := by
          rw [hexp_split]
          have hsub : unifGrid (L + 1) g' = (p₀ + p₁) * unifGrid (L + 1) g' := by rw [hp_sum, one_mul]
          conv_lhs => rhs; rw [hsub]
          ring_nf
    _ ≤ |p₀ * (expectGrid L μ₀ g' - unifGrid (L + 1) g')| +
          |p₁ * (∑ x : ZMod (2 ^ L), μ₁ x * g' (gridPt (L + 1) (oddPrependLift L x)) - unifGrid (L + 1) g')| :=
          abs_add_le _ _
    _ = p₀ * |expectGrid L μ₀ g' - unifGrid (L + 1) g'| +
          p₁ * |∑ x : ZMod (2 ^ L), μ₁ x * g' (gridPt (L + 1) (oddPrependLift L x)) - unifGrid (L + 1) g'| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hp₀_nn, abs_of_nonneg hp₁_nn]
    _ ≤ p₀ * (w1Dist L μ₀ + 1 / (2 ^ (L + 1) : ℝ)) +
          p₁ * ((1 / 3 : ℝ) * (∑ r ∈ Finset.range 3, w_r r * w1Dist L (ν_r r)) +
            (∑ r ∈ Finset.range 3, |w_r r - 1 / 3|) + 2 / (2 ^ L : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left heven_approx hp₀_nn)
            (mul_le_mul_of_nonneg_left hodd_approx hp₁_nn)

def appendBit (m : ℕ) (b : Bool) (p : Fin m → Bool) : Fin (m + 1) → Bool :=
  fun i => if h : i.val < m then p ⟨i.val, h⟩ else b

lemma ballotValid_appendBit_iff {s₀ m : ℕ} (hs₀ : 1 ≤ s₀)
    (hstep : ∀ a : ℕ, 2 ^ m < 3 ^ (a + s₀) → 2 ^ (m + 1) < 3 ^ (a + s₀))
    (b : Bool) (p : Fin m → Bool) :
    ballotValid s₀ (m + 1) (appendBit m b p) ↔ ballotValid s₀ m p := by
  have hpre : ∀ t ≤ m, onesTotal t (extendWord (m + 1) (appendBit m b p)) =
      onesTotal t (extendWord m p) := fun t ht => onesTotal_congr fun k hk => by
    dsimp [extendWord, appendBit]
    have hkm : k < m := lt_of_lt_of_le hk ht
    have hkm1 : k < m + 1 := Nat.lt_succ_of_lt hkm
    simp [hkm, hkm1]
  constructor
  · intro hv t
    have hvt := hv ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩
    rwa [hpre (t.val + 1) t.isLt] at hvt
  · intro hp t
    by_cases ht : t.val < m
    · rw [hpre (t.val + 1) ht]; exact hp ⟨t.val, ht⟩
    · have htm : t.val = m := by have := t.isLt; omega
      rw [htm]
      cases m with
      | zero =>
          have h0 : 2 ^ 0 < 3 ^ (0 + s₀) := by
            have h3s : 3 ≤ 3 ^ s₀ :=
              le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 3) hs₀)
            rw [zero_add]; omega
          exact lt_of_lt_of_le (hstep 0 h0) (Nat.pow_le_pow_right (by decide : 0 < 3) (by simp [zero_add]))
      | succ k =>
          have hwk := hp ⟨k, Nat.lt_succ_self k⟩
          rw [← hpre (k + 1) (Nat.le_refl (k + 1))] at hwk
          have hmono : onesTotal (k + 1) (extendWord (k + 1 + 1) (appendBit (k + 1) b p)) ≤
              onesTotal (k + 1 + 1) (extendWord (k + 1 + 1) (appendBit (k + 1) b p)) := by
            unfold onesTotal
            exact Finset.card_le_card fun j hj => by
              simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
              exact ⟨by omega, hj.2⟩
          exact lt_of_lt_of_le (hstep _ hwk) (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega))

lemma antipodal_pair_ballotLiftInd {s₀ m : ℕ} (hs₀ : 1 ≤ s₀)
    (hstep : ∀ a : ℕ, 2 ^ m < 3 ^ (a + s₀) → 2 ^ (m + 1) < 3 ^ (a + s₀))
    (u : ZMod (2 ^ m)) :
    ballotLiftInd s₀ (m + 1) (u.val : ZMod (2 ^ (m + 1))) = ballotLiftInd s₀ m u ∧
    ballotLiftInd s₀ (m + 1) ((u.val + 2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) = ballotLiftInd s₀ m u := by
  let proj := ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.le_succ m)) (ZMod (2 ^ m))
  let y₀ : ZMod (2 ^ (m + 1)) := (u.val : ZMod (2 ^ (m + 1)))
  let y₁ : ZMod (2 ^ (m + 1)) := ((u.val + 2 ^ m : ℕ) : ZMod (2 ^ (m + 1)))
  have hy₀_lt : u.val < 2 ^ (m + 1) := lt_trans u.val_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self m))
  have hy₁_lt : u.val + 2 ^ m < 2 ^ (m + 1) := by
    have hlt := u.val_lt
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; omega
    omega
  have hy₀_val : y₀.val = u.val := by dsimp [y₀]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hy₀_lt]
  have hy₁_val : y₁.val = u.val + 2 ^ m := by dsimp [y₁]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hy₁_lt]
  have hy_pair : ∀ y : ZMod (2 ^ (m + 1)), proj y = u ↔ y = y₀ ∨ y = y₁ := by
    intro y
    have hval_iff : proj y = u ↔ y.val % 2 ^ m = u.val := by
      constructor
      · intro h; rw [← zmod_castHom_val_eq (Nat.pow_dvd_pow 2 (Nat.le_succ m)) y, h]
      · intro h; apply ZMod.val_injective; rw [zmod_castHom_val_eq]; exact h
    rw [hval_iff]
    constructor
    · intro hmod
      have hdiv : y.val / 2 ^ m < 2 := by
        have hlt : y.val < 2 ^ m * 2 := lt_of_lt_of_eq y.val_lt (by rw [pow_succ])
        exact Nat.div_lt_of_lt_mul hlt
      cases hq : y.val / 2 ^ m with
      | zero =>
          left; apply ZMod.val_injective; rw [hy₀_val]
          have := Nat.div_add_mod y.val (2 ^ m); rw [hq, mul_zero, zero_add] at this; linarith
      | succ k =>
          have hk0 : k = 0 := by cases k with | zero => rfl | succ _ => exfalso; omega
          subst hk0
          right; apply ZMod.val_injective; rw [hy₁_val]
          have := Nat.div_add_mod y.val (2 ^ m); rw [hq, zero_add, mul_one] at this; linarith
    · rintro (rfl | rfl)
      · rw [hy₀_val, Nat.mod_eq_of_lt u.val_lt]
      · rw [hy₁_val, Nat.add_mod_right, Nat.mod_eq_of_lt u.val_lt]
  have hper := (dyadic_martingale_energy_and_even_step_antipodal_annihilation).2.2.1
    s₀ (m + 1) hs₀ (Nat.succ_pos m) (by simpa using hstep)
  have heq_y01 : ballotLiftInd s₀ (m + 1) y₁ = ballotLiftInd s₀ (m + 1) y₀ := by
    have heq_y₁ : y₁ = y₀ + ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) := by dsimp [y₀, y₁]; push_cast; rfl
    rw [heq_y₁]; exact hper.1 y₀
  have hdisj : y₀ ≠ y₁ := by
    intro h; have hv := congrArg ZMod.val h; rw [hy₀_val, hy₁_val] at hv
    have : 0 < 2 ^ m := pow_pos (by decide) m; omega
  have hfib : (∑ y ∈ Finset.univ.filter (fun y : ZMod (2 ^ (m + 1)) => proj y = u),
      ballotLiftInd s₀ (m + 1) y) = ballotLiftInd s₀ (m + 1) y₀ + ballotLiftInd s₀ (m + 1) y₁ := by
    have hset : Finset.univ.filter (fun y : ZMod (2 ^ (m + 1)) => proj y = u) = {y₀, y₁} := by
      ext y; simp [hy_pair y]
    rw [hset, Finset.sum_pair hdisj]
  have hproj_sum : (∑ y ∈ Finset.univ.filter (fun y : ZMod (2 ^ (m + 1)) => proj y = u),
      ballotLiftInd s₀ (m + 1) y) = 2 * ballotLiftInd s₀ m u := by
    unfold ballotLiftInd
    rw [Finset.sum_comm]
    have hterm : ∀ w : Fin (m + 1) → Bool,
        (∑ y ∈ Finset.univ.filter (fun y : ZMod (2 ^ (m + 1)) => proj y = u),
          if wordLift (m + 1) (extendWord (m + 1) w) = y then (1 : ℝ) else 0) =
        if wordLift m (extendWord m (fun i : Fin m => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) = u
        then 1 else 0 := by
      intro w
      let p : Fin m → Bool := fun i => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have hcast := wordLift_prefix_cast (Nat.le_succ m) (extendWord (m + 1) w)
      have h1 : onesTotal m (extendWord (m + 1) w) = onesTotal m (extendWord m p) :=
        onesTotal_congr fun k hk => by dsimp [extendWord, p]; simp [hk, Nat.lt_succ_of_lt hk]
      have h2 : wordC m (extendWord (m + 1) w) = wordC m (extendWord m p) :=
        wordC_congr fun k hk => by dsimp [extendWord, p]; simp [hk, Nat.lt_succ_of_lt hk]
      have hext : wordLift m (extendWord (m + 1) w) = wordLift m (extendWord m p) := by
        unfold wordLift; rw [h1, h2]
      have hproj_eq : proj (wordLift (m + 1) (extendWord (m + 1) w)) = wordLift m (extendWord m p) :=
        hcast.trans hext
      by_cases hu : wordLift m (extendWord m p) = u
      · have hmem : wordLift (m + 1) (extendWord (m + 1) w) ∈
            Finset.univ.filter (fun y : ZMod (2 ^ (m + 1)) => proj y = u) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hproj_eq.trans hu⟩
        rw [if_pos hu, Finset.sum_eq_single (wordLift (m + 1) (extendWord (m + 1) w))]
        · simp
        · intro y _ hy; simp [hy.symm]
        · intro hnot; exact absurd hmem hnot
      · rw [if_neg hu]
        refine Finset.sum_eq_zero fun y hy => ?_
        have hne : wordLift (m + 1) (extendWord (m + 1) w) ≠ y := fun h => by
          have hy' := (Finset.mem_filter.mp hy).2
          rw [← h, hproj_eq] at hy'
          exact hu hy'
        simp [hne]
    simp_rw [hterm]
    let e : (Fin m → Bool) × Bool ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun pb => appendBit m pb.2 pb.1
        invFun := fun w => (fun i => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, w ⟨m, Nat.lt_succ_self m⟩)
        left_inv := fun ⟨p, b⟩ => by
          ext i
          · dsimp [appendBit]; simp [i.isLt]
          · dsimp [appendBit]; simp
        right_inv := fun w => by
          ext i; dsimp [appendBit]; split_ifs with h
          · rfl
          · have him : i = ⟨m, Nat.lt_succ_self m⟩ :=
              Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.not_lt.mp h))
            rw [him] }
    rw [Finset.sum_filter, ← Equiv.sum_comp e]
    have hfilt_eq : ∀ pb : (Fin m → Bool) × Bool,
        (if ballotValid s₀ (m + 1) (e pb) then
          if wordLift m (extendWord m (fun i : Fin m => e pb ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) = u
          then (1 : ℝ) else 0
         else 0) =
        (if ballotValid s₀ m pb.1 then
          if wordLift m (extendWord m pb.1) = u then (1 : ℝ) else 0
         else 0) := fun ⟨p, b⟩ => by
      have hval : ballotValid s₀ (m + 1) (e (p, b)) ↔ ballotValid s₀ m p :=
        ballotValid_appendBit_iff hs₀ hstep b p
      have hp : (fun i : Fin m => e (p, b) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = p := by
        ext i; dsimp [e, appendBit]; simp [i.isLt]
      simp only [hval, hp]
    simp_rw [hfilt_eq]
    rw [← Finset.sum_filter]
    have hset_eq : Finset.univ.filter (fun pb : (Fin m → Bool) × Bool => ballotValid s₀ m pb.1) =
        Finset.univ.filter (ballotValid s₀ m) ×ˢ (Finset.univ : Finset Bool) := by
      ext ⟨p, b⟩; simp
    rw [hset_eq, Finset.sum_product]
    simp only [Fintype.sum_bool]
    have hdbl : (∑ p ∈ Finset.univ.filter (ballotValid s₀ m),
        ((if wordLift m (extendWord m p) = u then (1 : ℝ) else 0) +
         (if wordLift m (extendWord m p) = u then (1 : ℝ) else 0))) =
        2 * ∑ p ∈ Finset.univ.filter (ballotValid s₀ m),
          if wordLift m (extendWord m p) = u then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    exact hdbl
  constructor <;> linarith

lemma antipodal_univ_sum_pair (m : ℕ) (F : ZMod (2 ^ (m + 1)) → ℝ) :
    ∑ y : ZMod (2 ^ (m + 1)), F y =
      ∑ u : ZMod (2 ^ m), (F (u.val : ZMod (2 ^ (m + 1))) +
        F ((u.val + 2 ^ m : ℕ) : ZMod (2 ^ (m + 1)))) := by
  let proj := ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.le_succ m)) (ZMod (2 ^ m))
  rw [← Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) (g := proj)]
  refine Finset.sum_congr rfl fun u _ => ?_
  let y₀ : ZMod (2 ^ (m + 1)) := (u.val : ZMod (2 ^ (m + 1)))
  let y₁ : ZMod (2 ^ (m + 1)) := ((u.val + 2 ^ m : ℕ) : ZMod (2 ^ (m + 1)))
  have hy₀_lt : u.val < 2 ^ (m + 1) := lt_trans u.val_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self m))
  have hy₁_lt : u.val + 2 ^ m < 2 ^ (m + 1) := by
    have hlt := u.val_lt
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; omega
    omega
  have hy₀_val : y₀.val = u.val := by dsimp [y₀]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hy₀_lt]
  have hy₁_val : y₁.val = u.val + 2 ^ m := by dsimp [y₁]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hy₁_lt]
  have hdisj : y₀ ≠ y₁ := fun h => by
    have hv := congrArg ZMod.val h; rw [hy₀_val, hy₁_val] at hv
    have : 0 < 2 ^ m := pow_pos (by decide) m; omega
  have hset : Finset.univ.filter (fun y : ZMod (2 ^ (m + 1)) => proj y = u) = {y₀, y₁} := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    have hval_iff : proj y = u ↔ y.val % 2 ^ m = u.val := by
      constructor
      · intro h; rw [← zmod_castHom_val_eq (Nat.pow_dvd_pow 2 (Nat.le_succ m)) y, h]
      · intro h; apply ZMod.val_injective; rw [zmod_castHom_val_eq]; exact h
    rw [hval_iff]
    constructor
    · intro hmod
      have hdiv : y.val / 2 ^ m < 2 := by
        have hlt : y.val < 2 ^ m * 2 := lt_of_lt_of_eq y.val_lt (by rw [pow_succ])
        exact Nat.div_lt_of_lt_mul hlt
      cases hq : y.val / 2 ^ m with
      | zero =>
          left; apply ZMod.val_injective; rw [hy₀_val]
          have := Nat.div_add_mod y.val (2 ^ m); rw [hq, mul_zero, zero_add] at this; linarith
      | succ k =>
          have hk0 : k = 0 := by cases k with | zero => rfl | succ _ => exfalso; omega
          subst hk0
          right; apply ZMod.val_injective; rw [hy₁_val]
          have := Nat.div_add_mod y.val (2 ^ m); rw [hq, zero_add, mul_one] at this; linarith
    · rintro (rfl | rfl)
      · rw [hy₀_val, Nat.mod_eq_of_lt u.val_lt]
      · rw [hy₁_val, Nat.add_mod_right, Nat.mod_eq_of_lt u.val_lt]
  rw [hset, Finset.sum_pair hdisj]

lemma antipodal_mod3_perm_halving {p₀ p₁ p₂ : ℝ} (_hsum : p₀ + p₁ + p₂ = 1)
    (q₀ q₁ q₂ : ℝ) (h0 : q₀ = (1 - p₁) / 2) (h1 : q₁ = (1 - p₂) / 2) (h2 : q₂ = (1 - p₀) / 2) :
    ((1 / 2 : ℝ) * (|q₀ - 1 / 3| + |q₁ - 1 / 3| + |q₂ - 1 / 3|) =
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (|p₀ - 1 / 3| + |p₁ - 1 / 3| + |p₂ - 1 / 3|))) ∧
    ((q₀ - 1 / 3) ^ 2 + (q₁ - 1 / 3) ^ 2 + (q₂ - 1 / 3) ^ 2 =
      (1 / 4 : ℝ) * ((p₀ - 1 / 3) ^ 2 + (p₁ - 1 / 3) ^ 2 + (p₂ - 1 / 3) ^ 2)) := by
  have e0 : q₀ - 1 / 3 = -(p₁ - 1 / 3) / 2 := by linarith
  have e1 : q₁ - 1 / 3 = -(p₂ - 1 / 3) / 2 := by linarith
  have e2 : q₂ - 1 / 3 = -(p₀ - 1 / 3) / 2 := by linarith
  constructor
  · rw [e0, e1, e2, abs_div, abs_div, abs_div, abs_neg, abs_neg, abs_neg,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  · rw [e0, e1, e2]; ring

lemma ballotWordCount_eq_sum_ballotLiftIndH (L : ℕ) :
    (ballotWordCount L : ℝ) = ∑ y : ZMod (2 ^ L), ballotLiftIndH 1 1 L y := by
  unfold ballotWordCount ballotPosWords ballotLiftIndH
  rw [Finset.sum_comm]
  have h1 : ∀ w : Fin L → Bool,
      (∑ y : ZMod (2 ^ L), if wordLift L (extendWord L w) = y then (1 : ℝ) else 0) = 1 := fun w => by
    rw [Finset.sum_eq_single (wordLift L (extendWord L w))]
    · simp
    · intro y _ hy; simp [hy.symm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hset : Finset.univ.filter (fun w : Fin L → Bool => ∀ t : ℕ, 1 ≤ t → t ≤ L → 2 ^ t < 3 ^ finOnesPrefix t w) =
      Finset.univ.filter (ballotValidH 1 1 L) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hpre : ∀ t : ℕ, t ≤ L → finOnesPrefix t w = onesTotal t (extendWord L w) := fun t ht => by
      unfold finOnesPrefix onesTotal
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
        refine ⟨hi.1, ?_⟩
        dsimp [extendWord]; simp [i.isLt, hi.2]
      · intro _ _ _ _ h; exact Fin.ext h
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
        refine ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1, ?_⟩, rfl⟩
        dsimp [extendWord] at hk; simpa [show k < L by omega] using hk.2
    constructor
    · intro h t; rw [← hpre (t.val + 1) t.isLt, Nat.mul_one, Nat.mul_one]
      exact h (t.val + 1) (Nat.succ_pos _) t.isLt
    · intro h t ht1 htL; rw [hpre t htL]
      have hv := h ⟨t - 1, by omega⟩
      simpa [Nat.sub_add_cancel ht1] using hv
  rw [hset]
  simp_rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma tent_interval_bound_aux (K M : ℕ) (μ : ZMod (2 ^ (K + M)) → ℝ)
    (hμ : IsProbWeight (K + M) μ) :
    (∀ δ : ℝ, 0 < δ →
      ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)), μ x ≤
        1 / (2 ^ M : ℝ) + 2 / (2 ^ (K + M) : ℝ) + 2 * δ + w1Dist (K + M) μ / δ) ∧
    ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)), μ x ≤
      1 / (2 ^ M : ℝ) + 2 / (2 ^ (K + M) : ℝ) + 3 * Real.sqrt (w1Dist (K + M) μ) := by
  have hbound_δ : ∀ δ : ℝ, 0 < δ →
      ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)), μ x ≤
        1 / (2 ^ M : ℝ) + 2 / (2 ^ (K + M) : ℝ) + 2 * δ + w1Dist (K + M) μ / δ := by
    intro δ hδ
    let W := Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1))
    have hind : ∑ x ∈ W, μ x ≤ expectGrid (K + M) μ (tentFunc M δ) := by
      unfold expectGrid
      calc ∑ x ∈ W, μ x
          = ∑ x ∈ W, μ x * tentFunc M δ (gridPt (K + M) x) := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hmem := (Finset.mem_filter.mp hx).2
              have h2M : (0 : ℝ) < (2 ^ M : ℝ) := by positivity
              have h2K : (0 : ℝ) < (2 ^ K : ℝ) := by positivity
              have h2KM : (2 : ℝ) ^ (K + M) = (2 ^ K : ℝ) * (2 ^ M : ℝ) := by
                rw [pow_add]
              have hlo : 1 / (2 ^ M : ℝ) ≤ gridPt (K + M) x := by
                unfold gridPt; rw [h2KM, div_le_div_iff₀ h2M (by positivity)]
                have hxlo : (2 ^ K : ℝ) ≤ (x.val : ℝ) := by exact_mod_cast hmem.1
                nlinarith
              have hhi : gridPt (K + M) x ≤ 2 / (2 ^ M : ℝ) := by
                unfold gridPt; rw [h2KM, div_le_div_iff₀ (by positivity) h2M]
                have hxhi : (x.val : ℝ) ≤ (2 ^ (K + 1) : ℝ) := by exact_mod_cast le_of_lt hmem.2
                have h2K1 : (2 : ℝ) ^ (K + 1) = 2 * (2 ^ K : ℝ) := by rw [pow_succ]; ring
                nlinarith
              rw [tentFunc_eq_one_on_dyadic M hlo hhi, mul_one]
        _ ≤ ∑ x : ZMod (2 ^ (K + M)), μ x * tentFunc M δ (gridPt (K + M) x) :=
              Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (hμ.1 x) (tentFunc_nonneg M δ _)
    have hlip := tentFunc_scaled_isOneLip M hδ
    have hw1 := abs_expectGrid_sub_unifGrid_le_w1Dist hμ hlip
    have hscale : expectGrid (K + M) μ (fun t => δ * tentFunc M δ t) -
        unifGrid (K + M) (fun t => δ * tentFunc M δ t) =
        δ * (expectGrid (K + M) μ (tentFunc M δ) - unifGrid (K + M) (tentFunc M δ)) := by
      unfold expectGrid unifGrid
      have h1 : ∑ x : ZMod (2 ^ (K + M)), μ x * (δ * tentFunc M δ (gridPt (K + M) x)) =
          δ * ∑ x : ZMod (2 ^ (K + M)), μ x * tentFunc M δ (gridPt (K + M) x) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      have h2 : (1 / (2 ^ (K + M) : ℝ)) * ∑ x : ZMod (2 ^ (K + M)), δ * tentFunc M δ (gridPt (K + M) x) =
          δ * ((1 / (2 ^ (K + M) : ℝ)) * ∑ x : ZMod (2 ^ (K + M)), tentFunc M δ (gridPt (K + M) x)) := by
        rw [← Finset.mul_sum]; ring
      rw [h1, h2]; ring
    rw [hscale, abs_mul, abs_of_nonneg hδ.le] at hw1
    have hdiv : expectGrid (K + M) μ (tentFunc M δ) - unifGrid (K + M) (tentFunc M δ) ≤
        w1Dist (K + M) μ / δ := by
      have hle : δ * (expectGrid (K + M) μ (tentFunc M δ) - unifGrid (K + M) (tentFunc M δ)) ≤
          w1Dist (K + M) μ := (mul_le_mul_of_nonneg_left (le_abs_self _) hδ.le).trans hw1
      exact (le_div_iff₀' hδ).mpr hle
    have hunif := unifGrid_tentFunc_le K M hδ
    linarith
  refine ⟨hbound_δ, ?_⟩
  by_cases hw0 : w1Dist (K + M) μ = 0
  · rw [hw0, Real.sqrt_zero, mul_zero, add_zero]
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hb := hbound_δ (ε / 4) (by linarith)
    rw [hw0, zero_div, add_zero] at hb
    linarith
  · have hw_pos : 0 < w1Dist (K + M) μ := lt_of_le_of_ne (w1Dist_nonneg _ _) (Ne.symm hw0)
    let δ := Real.sqrt (w1Dist (K + M) μ)
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hw_pos
    have hb := hbound_δ δ hδ_pos
    have hdiv_sq : w1Dist (K + M) μ / δ = δ := by
      have hsq : δ * δ = w1Dist (K + M) μ := Real.mul_self_sqrt hw_pos.le
      rw [div_eq_iff hδ_pos.ne', hsq]
    rw [hdiv_sq] at hb
    linarith

end CollatzAnalytic.WassersteinAntipodalCore

/- APAF Bioinformatics | WassersteinAntipodalCore.lean | Approved | 2026-12-10 -/
