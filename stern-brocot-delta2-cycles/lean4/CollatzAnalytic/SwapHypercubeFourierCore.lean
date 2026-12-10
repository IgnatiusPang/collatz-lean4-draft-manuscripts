/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CollatzAnalytic.SwapHypercubeCore
import CollatzAnalytic.PrependingCellTransportCore

/-!
# Supporting Core: Hypercube Cosine-Product DFT & Zero-Swap Decay (`Track 27A-2`)

Builds on `SwapHypercubeCore` to establish:
1. Disjoint fiber partition of `ballotWords L` over `canonBallotWords L` with exact cardinality
   `2 ^ (activePairSet L w₀).card`.
2. Normalized fiber pushforward `fiberProb L w₀` and pointwise DFT cosine-product identity
   `norm_dftZMod_fiberProb_eq_prod_cos`.
3. Non-Fourier fiber convexity (`w1Dist_ballotProbH_le_fiber_avg`, `mod3TV_ballotProbH_le_fiber_avg`)
   and Fourier envelope `norm_dftZMod_ballotProbH_le_swapCosineAvg`.
4. Unconditional `card_zeroSwapBallotWords_le_two_pow`: zero-swap ballot words at length `2*R`
   number at most `2^R`.
-/

namespace CollatzAnalytic.SwapHypercubeFourierCore

open scoped BigOperators
open Real
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore
open CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCore

private instance instNeZeroTwoPowSHF (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. Disjoint Fiber Partition of Strict-Ballot Words -/

lemma fiberFinset_subset_ballotWords {L : ℕ} {w₀ : Fin L → Bool} (hw₀ : w₀ ∈ ballotWords L) :
    fiberFinset L w₀ ⊆ ballotWords L := by
  intro w hw
  rw [fiberFinset, Finset.mem_image] at hw
  rcases hw with ⟨T, hT, rfl⟩
  rw [ballotWords, Finset.mem_filter] at hw₀ ⊢
  exact ⟨Finset.mem_univ _, ballotValidH_applySubFlips hw₀.2 (Finset.mem_powerset.mp hT)⟩

lemma fiberFinset_card {L : ℕ} {w₀ : Fin L → Bool} (hcanon : canonWord L w₀ = w₀) :
    (fiberFinset L w₀).card = 2 ^ (activePairSet L w₀).card := by
  unfold fiberFinset
  have heven : ∀ r ∈ activePairSet L w₀, w₀ ⟨2 * r.1, by omega⟩ = true := by
    intro r hr; rw [← hcanon]; exact canonWord_mem_active_even w₀ hr
  have hodd : ∀ r ∈ activePairSet L w₀, w₀ ⟨2 * r.1 + 1, by omega⟩ = false := by
    intro r hr; rw [← hcanon]; exact canonWord_mem_active_odd w₀ hr
  rw [Finset.card_image_of_injOn (applySubFlips_injOn_active L w₀ heven hodd), Finset.card_powerset]

lemma fiberFinset_disjoint_of_ne {L : ℕ} {w₁ w₂ : Fin L → Bool}
    (hc₁ : canonWord L w₁ = w₁) (hc₂ : canonWord L w₂ = w₂) (hne : w₁ ≠ w₂) :
    Disjoint (fiberFinset L w₁) (fiberFinset L w₂) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  rw [fiberFinset, Finset.mem_image] at hw1 hw2
  rcases hw1 with ⟨T₁, hT₁, rfl⟩
  rcases hw2 with ⟨T₂, hT₂, heq⟩
  have hc_eq := congrArg (canonWord L) heq
  rw [canonWord_applySubFlips w₁ (Finset.mem_powerset.mp hT₁),
    canonWord_applySubFlips w₂ (Finset.mem_powerset.mp hT₂), hc₁, hc₂] at hc_eq
  exact hne hc_eq.symm

lemma ballotWords_eq_biUnion_canon (L : ℕ) :
    ballotWords L = (canonBallotWords L).biUnion (fiberFinset L) := by
  ext w
  rw [Finset.mem_biUnion]
  constructor
  · intro hw
    have hw_val : ballotValidH 1 1 L w := (Finset.mem_filter.mp hw).2
    let T := (activePairSet L w).filter (fun r => w ⟨2 * r.1, by omega⟩ = false)
    let w₀ := canonWord L w
    have hw0_val : ballotValidH 1 1 L w₀ := by
      dsimp [w₀]; unfold canonWord; exact ballotValidH_applySubFlips hw_val (Finset.filter_subset _ _)
    refine ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0_val⟩,
      canonWord_idem L w⟩, ?_⟩
    rw [fiberFinset, Finset.mem_image]
    refine ⟨T, Finset.mem_powerset.mpr ?_, (canonWord_eq_applySubFlips w).symm⟩
    rw [activePairSet_canonWord]; exact Finset.filter_subset _ _
  · rintro ⟨w₀, hw₀, hw⟩
    have hw0B : w₀ ∈ ballotWords L := (Finset.mem_filter.mp hw₀).1
    exact fiberFinset_subset_ballotWords hw0B hw

/-! ## 2. Fiber Probability Distribution & Cosine Product DFT -/

/-- Normalized hypercube fiber distribution pushed forward to `ZMod (2^L)`. -/
noncomputable def fiberProb (L : ℕ) (w₀ : Fin L → Bool) : ZMod (2 ^ L) → ℝ :=
  fun x => (∑ w ∈ fiberFinset L w₀, if wordLift L (extendWord L w) = x then (1 : ℝ) else 0) /
    ((fiberFinset L w₀).card : ℝ)

lemma fiberProb_isProbWeight {L : ℕ} {w₀ : Fin L → Bool} (hcanon : canonWord L w₀ = w₀) :
    IsProbWeight L (fiberProb L w₀) := by
  have hcard : 0 < (fiberFinset L w₀).card := by
    rw [fiberFinset_card hcanon]; exact pow_pos (by decide : 0 < 2) _
  have hcard_pos : (0 : ℝ) < ((fiberFinset L w₀).card : ℝ) := Nat.cast_pos.mpr hcard
  refine ⟨fun x => div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) hcard_pos.le, ?_⟩
  unfold fiberProb
  rw [← Finset.sum_div, Finset.sum_comm]
  have h1 : (∑ w ∈ fiberFinset L w₀, ∑ x : ZMod (2 ^ L),
      if wordLift L (extendWord L w) = x then (1 : ℝ) else 0) = ((fiberFinset L w₀).card : ℝ) := by
    have hinner : ∀ w ∈ fiberFinset L w₀,
        (∑ x : ZMod (2 ^ L), if wordLift L (extendWord L w) = x then (1 : ℝ) else 0) = (1 : ℝ) := by
      intro w _
      rw [Finset.sum_eq_single (wordLift L (extendWord L w))]
      · simp
      · intro x _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h1, div_self hcard_pos.ne']

lemma norm_one_add_eZMod_div_two (L : ℕ) (z : ZMod (2 ^ L)) :
    ‖((1 : ℂ) + eZMod L z) / 2‖ = |Real.cos (Real.pi * (z.val : ℝ) / (2 ^ L : ℝ))| := by
  let θ : ℝ := 2 * Real.pi * (z.val : ℝ) / (2 ^ L : ℝ)
  have he_eq : eZMod L z = Complex.exp (-((θ : ℂ) * Complex.I)) := by
    unfold eZMod
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt z.val_lt]
    dsimp [θ]; push_cast
    have h2L_neC : ((2 : ℂ) ^ L) ≠ 0 := pow_ne_zero L (by norm_num)
    congr 1; field_simp [h2L_neC]
  let w : ℂ := ((1 : ℂ) + eZMod L z) / 2
  have hw_nsq : ‖w‖ ^ 2 = (Real.cos (θ / 2)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : w.re = (1 + Real.cos θ) / 2 := by
      dsimp [w]; rw [he_eq, show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I]
      simp [Real.cos_neg, Complex.cos_ofReal_re]
    have him : w.im = -(Real.sin θ) / 2 := by
      dsimp [w]; rw [he_eq, show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I]
      simp [Real.sin_neg, Complex.sin_ofReal_re]
    rw [hre, him]
    have hcos : 1 + Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h1
      linarith
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h1 := Real.sin_two_mul (θ / 2)
      rwa [show 2 * (θ / 2) = θ by ring] at h1
    have hsc : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
    rw [hcos, hsin]
    calc ((2 * Real.cos (θ / 2) ^ 2) / 2) * ((2 * Real.cos (θ / 2) ^ 2) / 2) +
          (-(2 * Real.sin (θ / 2) * Real.cos (θ / 2)) / 2) * (-(2 * Real.sin (θ / 2) * Real.cos (θ / 2)) / 2)
        = (Real.cos (θ / 2) ^ 2) * (Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2) := by ring
      _ = Real.cos (θ / 2) ^ 2 := by rw [hsc, mul_one]
  have hθ_half : θ / 2 = Real.pi * (z.val : ℝ) / (2 ^ L : ℝ) := by
    dsimp [θ]; ring
  rw [← hθ_half]
  have hsqrt := congrArg Real.sqrt hw_nsq
  rwa [Real.sqrt_sq (norm_nonneg w), Real.sqrt_sq_eq_abs] at hsqrt

private lemma prod_one_add_div_two {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℂ) :
    ∏ r ∈ S, (((1 : ℂ) + f r) / 2) =
      (1 / ((2 ^ S.card : ℕ) : ℂ)) * ∑ T ∈ S.powerset, ∏ r ∈ T, f r := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.card_insert_of_notMem ha, pow_succ,
      Finset.powerset_insert]
    have hdisj : Disjoint S.powerset (S.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]; intro T h1 h2
      rw [Finset.mem_image] at h2
      rcases h2 with ⟨T', _, rfl⟩
      rw [Finset.mem_powerset] at h1
      exact ha (h1 (Finset.mem_insert_self a T'))
    rw [Finset.sum_union hdisj, Finset.sum_image]
    · have hsum_ins : ∑ T ∈ S.powerset, ∏ r ∈ insert a T, f r = f a * ∑ T ∈ S.powerset, ∏ r ∈ T, f r := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T hT => ?_
        have hnot : a ∉ T := fun hm => ha ((Finset.mem_powerset.mp hT) hm)
        exact Finset.prod_insert hnot
      rw [hsum_ins]
      push_cast
      have h2s : ((2 : ℂ) ^ S.card) ≠ 0 := pow_ne_zero S.card (by norm_num)
      field_simp [h2s]
    · intro T₁ h1 T₂ h2 heq
      have h1' : a ∉ T₁ := fun hm => ha ((Finset.mem_powerset.mp h1) hm)
      have h2' : a ∉ T₂ := fun hm => ha ((Finset.mem_powerset.mp h2) hm)
      have he1 := congrArg (fun s => Finset.erase s a) heq
      simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using he1

private lemma eZMod_sum_eq_prod {L : ℕ} {ι : Type*} [DecidableEq ι] (g : ι → ZMod (2 ^ L))
    (T : Finset ι) :
    eZMod L (∑ r ∈ T, g r) = ∏ r ∈ T, eZMod L (g r) := by
  induction T using Finset.induction_on with
  | empty => simp [eZMod_zero]
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, eZMod_add, Finset.prod_insert ha, ih]

lemma dftZMod_fiberProb_eq_prod {L : ℕ} {w₀ : Fin L → Bool} (hcanon : canonWord L w₀ = w₀)
    (ξ : ZMod (2 ^ L)) :
    dftZMod L (fiberProb L w₀) ξ =
      eZMod L (ξ * wordLift L (extendWord L w₀)) *
        ∏ r ∈ activePairSet L w₀, (((1 : ℂ) + eZMod L (ξ * swapDelta L w₀ r)) / 2) := by
  have heven : ∀ r ∈ activePairSet L w₀, w₀ ⟨2 * r.1, by omega⟩ = true := by
    intro r hr; rw [← hcanon]; exact canonWord_mem_active_even w₀ hr
  have hodd : ∀ r ∈ activePairSet L w₀, w₀ ⟨2 * r.1 + 1, by omega⟩ = false := by
    intro r hr; rw [← hcanon]; exact canonWord_mem_active_odd w₀ hr
  have hcard : (fiberFinset L w₀).card = 2 ^ (activePairSet L w₀).card := fiberFinset_card hcanon
  have hsum_x : dftZMod L (fiberProb L w₀) ξ =
      (1 / ((fiberFinset L w₀).card : ℂ)) *
        ∑ w ∈ fiberFinset L w₀, eZMod L (ξ * wordLift L (extendWord L w)) := by
    unfold dftZMod fiberProb
    simp_rw [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast, div_mul_eq_mul_div,
      ← Finset.sum_div]
    rw [one_mul]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single (wordLift L (extendWord L w))]
    · simp
    · intro x _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_x, hcard]
  have hfib_sum : ∑ w ∈ fiberFinset L w₀, eZMod L (ξ * wordLift L (extendWord L w)) =
      ∑ T ∈ (activePairSet L w₀).powerset,
        eZMod L (ξ * wordLift L (extendWord L (applySubFlips L w₀ T))) := by
    unfold fiberFinset
    exact Finset.sum_image (fun a ha b hb heq => applySubFlips_injOn_active L w₀ heven hodd ha hb heq)
  rw [hfib_sum]
  have hterm : ∀ T ∈ (activePairSet L w₀).powerset,
      eZMod L (ξ * wordLift L (extendWord L (applySubFlips L w₀ T))) =
        eZMod L (ξ * wordLift L (extendWord L w₀)) * ∏ r ∈ T, eZMod L (ξ * swapDelta L w₀ r) := by
    intro T hT
    rw [wordLift_applySubFlips w₀ heven hodd (Finset.mem_powerset.mp hT), mul_add, eZMod_add,
      Finset.mul_sum, eZMod_sum_eq_prod]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  rw [prod_one_add_div_two]
  ring

lemma norm_dftZMod_fiberProb_eq_prod_cos {L : ℕ} {w₀ : Fin L → Bool} (hcanon : canonWord L w₀ = w₀)
    (ξ : ZMod (2 ^ L)) :
    ‖dftZMod L (fiberProb L w₀) ξ‖ =
      ∏ r ∈ activePairSet L w₀, |Real.cos (Real.pi * ((ξ * swapDelta L w₀ r).val : ℝ) / (2 ^ L : ℝ))| := by
  rw [dftZMod_fiberProb_eq_prod hcanon ξ, norm_mul, norm_eZMod, one_mul, norm_prod]
  refine Finset.prod_congr rfl fun r _ => norm_one_add_eZMod_div_two L (ξ * swapDelta L w₀ r)

/-! ## 3. Fiber Convexity for `w1Dist`, `mod3TV`, and `swapCosineAvg` -/

/-- Hypercube fiber-averaged cosine product envelope for Fourier modes. -/
noncomputable def swapCosineAvg (L : ℕ) (ξ : ZMod (2 ^ L)) : ℝ :=
  ∑ w₀ ∈ canonBallotWords L,
    (((fiberFinset L w₀).card : ℝ) / ((ballotWords L).card : ℝ)) *
      ∏ r ∈ activePairSet L w₀, |Real.cos (Real.pi * ((ξ * swapDelta L w₀ r).val : ℝ) / (2 ^ L : ℝ))|

lemma ballotProbH_eq_fiber_convex_combo {L : ℕ}
    (hpos : 0 < ∑ y : ZMod (2 ^ L), ballotLiftIndH 1 1 L y) :
    let p_fib := fun w₀ : Fin L → Bool => ((fiberFinset L w₀).card : ℝ) / ((ballotWords L).card : ℝ)
    0 < (ballotWords L).card ∧
    (∀ w₀ ∈ canonBallotWords L, 0 ≤ p_fib w₀) ∧
    (∑ w₀ ∈ canonBallotWords L, p_fib w₀ = 1) ∧
    (∀ x : ZMod (2 ^ L), ballotProbH 1 1 L x = ∑ w₀ ∈ canonBallotWords L, p_fib w₀ * fiberProb L w₀ x) := by
  intro p_fib
  have hM_eq : (∑ y : ZMod (2 ^ L), ballotLiftIndH 1 1 L y) = ((ballotWords L).card : ℝ) := by
    unfold ballotLiftIndH ballotWords
    rw [Finset.sum_comm]
    have h1 : ∀ w ∈ Finset.univ.filter (ballotValidH 1 1 L),
        (∑ y : ZMod (2 ^ L), if wordLift L (extendWord L w) = y then (1 : ℝ) else 0) = 1 := by
      intro w _
      rw [Finset.sum_eq_single (wordLift L (extendWord L w))]
      · simp
      · intro y _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hB_pos : 0 < (ballotWords L).card := by
    have : (0 : ℝ) < ((ballotWords L).card : ℝ) := hM_eq ▸ hpos
    exact Nat.cast_pos.mp this
  have hB_posR : (0 : ℝ) < ((ballotWords L).card : ℝ) := Nat.cast_pos.mpr hB_pos
  have hsum_card : ∑ w₀ ∈ canonBallotWords L, (fiberFinset L w₀).card = (ballotWords L).card := by
    rw [ballotWords_eq_biUnion_canon L, Finset.card_biUnion]
    intro w₁ hw₁ w₂ hw₂ hne
    exact fiberFinset_disjoint_of_ne (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2 hne
  have hp_nn : ∀ w₀ ∈ canonBallotWords L, 0 ≤ p_fib w₀ := fun w₀ _ => by dsimp [p_fib]; positivity
  have hp_sum : ∑ w₀ ∈ canonBallotWords L, p_fib w₀ = 1 := by
    dsimp [p_fib]; rw [← Finset.sum_div, ← Nat.cast_sum, hsum_card, div_self hB_posR.ne']
  refine ⟨hB_pos, hp_nn, hp_sum, fun x => ?_⟩
  unfold ballotProbH
  rw [hM_eq]
  have hnum : ballotLiftIndH 1 1 L x =
      ∑ w₀ ∈ canonBallotWords L,
        ∑ w ∈ fiberFinset L w₀, if wordLift L (extendWord L w) = x then (1 : ℝ) else 0 := by
    unfold ballotLiftIndH
    change ∑ w ∈ ballotWords L, (if wordLift L (extendWord L w) = x then (1 : ℝ) else 0) = _
    rw [ballotWords_eq_biUnion_canon L, Finset.sum_biUnion]
    intro w₁ hw₁ w₂ hw₂ hne
    exact fiberFinset_disjoint_of_ne (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2 hne
  rw [hnum, Finset.sum_div]
  refine Finset.sum_congr rfl fun w₀ hw₀ => ?_
  have hcanon : canonWord L w₀ = w₀ := (Finset.mem_filter.mp hw₀).2
  have hfcard : 0 < ((fiberFinset L w₀).card : ℝ) := by
    rw [fiberFinset_card hcanon]; positivity
  dsimp [p_fib]; unfold fiberProb
  field_simp [hB_posR.ne', hfcard.ne']

lemma norm_dftZMod_ballotProbH_le_swapCosineAvg {L : ℕ}
    (hpos : 0 < ∑ y : ZMod (2 ^ L), ballotLiftIndH 1 1 L y)
    (ξ : ZMod (2 ^ L)) :
    ‖dftZMod L (ballotProbH 1 1 L) ξ‖ ≤ swapCosineAvg L ξ := by
  obtain ⟨_, hp_nn, _, hw_eq⟩ := ballotProbH_eq_fiber_convex_combo hpos
  have hdft_eq : dftZMod L (ballotProbH 1 1 L) ξ =
      ∑ w₀ ∈ canonBallotWords L,
        ((((fiberFinset L w₀).card : ℝ) / ((ballotWords L).card : ℝ) : ℝ) : ℂ) *
          dftZMod L (fiberProb L w₀) ξ := by
    unfold dftZMod
    simp_rw [hw_eq, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₀ _ => by
      simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hdft_eq]
  calc ‖∑ w₀ ∈ canonBallotWords L,
        ((((fiberFinset L w₀).card : ℝ) / ((ballotWords L).card : ℝ) : ℝ) : ℂ) *
          dftZMod L (fiberProb L w₀) ξ‖
      ≤ ∑ w₀ ∈ canonBallotWords L,
          ‖((((fiberFinset L w₀).card : ℝ) / ((ballotWords L).card : ℝ) : ℝ) : ℂ) *
            dftZMod L (fiberProb L w₀) ξ‖ := norm_sum_le _ _
    _ = swapCosineAvg L ξ := by
        unfold swapCosineAvg
        refine Finset.sum_congr rfl fun w₀ hw₀ => ?_
        have hcanon := (Finset.mem_filter.mp hw₀).2
        rw [norm_mul, Complex.norm_of_nonneg (hp_nn w₀ hw₀), norm_dftZMod_fiberProb_eq_prod_cos hcanon]

lemma w1Dist_ballotProbH_le_fiber_avg {L : ℕ}
    (hpos : 0 < ∑ y : ZMod (2 ^ L), ballotLiftIndH 1 1 L y) :
    w1Dist L (ballotProbH 1 1 L) ≤
      ∑ w₀ ∈ canonBallotWords L,
        (((fiberFinset L w₀).card : ℝ) / ((ballotWords L).card : ℝ)) * w1Dist L (fiberProb L w₀) := by
  obtain ⟨_, hp_nn, hp_sum, hw_eq⟩ := ballotProbH_eq_fiber_convex_combo hpos
  have hwt : ballotProbH 1 1 L = fun x =>
      ∑ w₀ ∈ canonBallotWords L, (((fiberFinset L w₀).card : ℝ) / ((ballotWords L).card : ℝ)) * fiberProb L w₀ x :=
    funext hw_eq
  rw [hwt]
  exact w1Dist_convex_combo (canonBallotWords L) L _ (fiberProb L) hp_nn hp_sum fun w₀ hw₀ =>
    fiberProb_isProbWeight (Finset.mem_filter.mp hw₀).2

lemma mod3TV_ballotProbH_le_fiber_avg {L : ℕ}
    (hpos : 0 < ∑ y : ZMod (2 ^ L), ballotLiftIndH 1 1 L y) :
    mod3TV L (ballotProbH 1 1 L) ≤
      ∑ w₀ ∈ canonBallotWords L,
        (((fiberFinset L w₀).card : ℝ) / ((ballotWords L).card : ℝ)) * mod3TV L (fiberProb L w₀) := by
  obtain ⟨_, hp_nn, hp_sum, hw_eq⟩ := ballotProbH_eq_fiber_convex_combo hpos
  exact mod3TV_convex_combo (canonBallotWords L) _ (fiberProb L) (ballotProbH 1 1 L) hp_nn hp_sum hw_eq

/-! ## 4. Unconditional `<= 2^R` Zero-Swap Ballot Word Bound -/

theorem card_zeroSwapBallotWords_le_two_pow (R : ℕ) :
    (Finset.univ.filter (fun w : Fin (2 * R) → Bool =>
      ballotValidH 1 1 (2 * R) w ∧ activePairSet (2 * R) w = ∅)).card ≤ 2 ^ R := by
  let S₀ := Finset.univ.filter (fun w : Fin (2 * R) → Bool =>
    ballotValidH 1 1 (2 * R) w ∧ activePairSet (2 * R) w = ∅)
  let oddProj : (Fin (2 * R) → Bool) → (Fin R → Bool) := fun w r => w ⟨2 * r.1 + 1, by omega⟩
  calc S₀.card ≤ (Finset.univ : Finset (Fin R → Bool)).card := by
        refine Finset.card_le_card_of_injOn oddProj (fun _ _ => Finset.mem_univ _) ?_
        intro w₁ hw₁ w₂ hw₂ hodd
        simp only [S₀, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
        have hstep : ∀ (k : ℕ) (hk : k ≤ R) (j : ℕ) (_hj : j < 2 * k),
            w₁ ⟨j, by omega⟩ = w₂ ⟨j, by omega⟩ := by
          intro k
          induction k with
          | zero => intro _ j hj; omega
          | succ m ih =>
            intro hmR
            have hm_le : m ≤ R := by omega
            have hprefix := ih hm_le
            intro j hj
            rcases lt_or_ge j (2 * m) with hjm | hjge
            · exact hprefix j hjm
            · have h2m1_lt : 2 * m + 1 < 2 * R := by omega
              have hodd_m : w₁ ⟨2 * m + 1, h2m1_lt⟩ = w₂ ⟨2 * m + 1, h2m1_lt⟩ := by
                have h := congrFun hodd ⟨m, by omega⟩
                simpa [oddProj] using h
              by_cases hj_even : j = 2 * m
              · subst hj_even
                have hA_eq : pairOnesBefore (2 * R) w₁ m = pairOnesBefore (2 * R) w₂ m := by
                  unfold pairOnesBefore onesTotal
                  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]
                  constructor <;> rintro ⟨him, hbit⟩ <;> refine ⟨him, ?_⟩
                  · have hiL : i < 2 * R := by omega
                    have hwi : extendWord (2 * R) w₁ i = extendWord (2 * R) w₂ i := by
                      simp only [extendWord, hiL, ↓reduceDIte]
                      exact hprefix i him
                    rwa [← hwi]
                  · have hiL : i < 2 * R := by omega
                    have hwi : extendWord (2 * R) w₁ i = extendWord (2 * R) w₂ i := by
                      simp only [extendWord, hiL, ↓reduceDIte]
                      exact hprefix i him
                    rwa [hwi]
                let A := pairOnesBefore (2 * R) w₁ m
                have hr_mem : (⟨m, by omega⟩ : Fin (2 * R / 2)) ∉ activePairSet (2 * R) w₁ := by
                  rw [hw₁.2]; exact Finset.notMem_empty _
                have hr_mem2 : (⟨m, by omega⟩ : Fin (2 * R / 2)) ∉ activePairSet (2 * R) w₂ := by
                  rw [hw₂.2]; exact Finset.notMem_empty _
                by_cases hpow : 2 ^ (2 * m + 1) < 3 ^ A
                · have hw1_eq : w₁ ⟨2 * m, by omega⟩ = w₁ ⟨2 * m + 1, h2m1_lt⟩ := by
                    by_contra hne
                    apply hr_mem
                    rw [activePairSet, Finset.mem_filter]
                    exact ⟨Finset.mem_univ _, (isActivePairB_iff _ _ _).mpr ⟨h2m1_lt, hpow, hne⟩⟩
                  have hw2_eq : w₂ ⟨2 * m, by omega⟩ = w₂ ⟨2 * m + 1, h2m1_lt⟩ := by
                    by_contra hne
                    apply hr_mem2
                    rw [activePairSet, Finset.mem_filter]
                    exact ⟨Finset.mem_univ _, (isActivePairB_iff _ _ _).mpr ⟨h2m1_lt, hA_eq ▸ hpow, hne⟩⟩
                  rw [hw1_eq, hw2_eq]; exact hodd_m
                · have hw1_true : w₁ ⟨2 * m, by omega⟩ = true := by
                    have hbv := hw₁.1 ⟨2 * m, by omega⟩
                    by_contra hf
                    have hf' : w₁ ⟨2 * m, by omega⟩ = false := Bool.eq_false_iff.mpr hf
                    have hA1 : onesTotal (2 * m + 1) (extendWord (2 * R) w₁) = A := by
                      rw [onesTotal_succ]
                      have hext : extendWord (2 * R) w₁ (2 * m) = false := by
                        simp [extendWord, show 2 * m < 2 * R by omega, hf']
                      simp [A, pairOnesBefore, hext]
                    dsimp only at hbv
                    rw [hA1, Nat.mul_one, Nat.mul_one] at hbv
                    exact hpow hbv
                  have hw2_true : w₂ ⟨2 * m, by omega⟩ = true := by
                    have hbv := hw₂.1 ⟨2 * m, by omega⟩
                    by_contra hf
                    have hf' : w₂ ⟨2 * m, by omega⟩ = false := Bool.eq_false_iff.mpr hf
                    have hA2 : onesTotal (2 * m + 1) (extendWord (2 * R) w₂) = A := by
                      rw [onesTotal_succ]
                      have hext : extendWord (2 * R) w₂ (2 * m) = false := by
                        simp [extendWord, show 2 * m < 2 * R by omega, hf']
                      simp [A, hA_eq, pairOnesBefore, hext]
                    dsimp only at hbv
                    rw [hA2, Nat.mul_one, Nat.mul_one] at hbv
                    exact hpow hbv
                  rw [hw1_true, hw2_true]
              · have hj_eq : j = 2 * m + 1 := by omega
                subst hj_eq; exact hodd_m
        ext i; exact hstep R (le_refl R) i.1 i.2
    _ = 2 ^ R := by simp

end CollatzAnalytic.SwapHypercubeFourierCore

-- APAF Bioinformatics | SwapHypercubeFourierCore.lean | Approved | 2026-12-10
