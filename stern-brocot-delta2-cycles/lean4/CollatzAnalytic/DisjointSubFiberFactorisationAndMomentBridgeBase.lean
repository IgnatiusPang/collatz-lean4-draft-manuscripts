/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SuffixTwoAdicPeelingAndSubKorecExemptionCore

/-!
# Prefix-Suffix Fiber Factorisation, `FejerL2` Moment Bridge, & `smoothBox` High-Band Split (`Track 52A` Part 1)

Builds directly on `#369` (`FejerSpectralMeasureAndAvgLowPassBase`,
`SuffixTwoAdicPeelingAndSubKorecExemptionCore`):

1. **Disjoint Sub-Fiber Complex Base-Phase & Norm Factorisation:**
   `dftZMod_subFiberProb3_eq_prod`, `disjoint_subFiberProb3_complex_base_phase_factorisation`,
   `disjoint_subFiberProb3_dft_norm_mul`, and `prefix_damped_suffix_peeling_fejer_l2_le`.
2. **Moment-Averaged Hierarchy:**
   `FejerL2Swap3MomentBudget (2 * δ) (2 * η) C_L2 → FejerMeanSwap3Budget δ η (Real.sqrt C_L2)
   ← ExceptionalFrequencyDensityBudget δ η C_E C_nr`, closing sub-Korec strict-valley sparsity.
3. **`smoothBox` High-Band Split:**
   `smoothBox_norm_div_two_pow_le_inv_circDist_sq`, `split_shift_smoothBox_sub_le`, and
   `cellTV_high_band_split_le`, isolating the `O(1 / circDist^2)` roll-off on an exceptional
   high-band set `E`.
-/

namespace CollatzAnalytic.DisjointSubFiberFactorisationAndMomentBridgeBase

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore
open CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.FejerShortIntervalCore
open CollatzAnalytic.FejerCellLowPassCore
open CollatzAnalytic.SwapHypercubeCore
open CollatzAnalytic.ThreeBlockSwapHypercubeCore
open CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.SharpEntropyValleyAndCarryModes
open CollatzAnalytic.SpitzerBallotCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore
open CollatzAnalytic.SpitzerBallotRenewalAndMeanderBound
open CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore
open CollatzAnalytic.Tier3CNoSkippingValleyLadder
open CollatzAnalytic.SubExponentialSqrtValleySparsity
open CollatzAnalytic.FejerSpectralMeasureAndAvgLowPassBase
open CollatzAnalytic.SuffixTwoAdicPeelingAndSubKorecExemptionCore

private instance instNeZeroTwoPowDSFB (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. Sub-Fiber Base-Phase Factorisation & Prefix-Suffix Peeling -/

private lemma eZMod_sum_finset {L : ℕ} {ι : Type*} [DecidableEq ι]
    (g : ι → ZMod (2 ^ L)) (S : Finset ι) :
    eZMod L (∑ r ∈ S, g r) = ∏ r ∈ S, eZMod L (g r) := by
  induction S using Finset.induction_on with
  | empty => simp [eZMod_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, eZMod_add, Finset.prod_insert ha, ih]

theorem dftZMod_subFiberProb3_eq_prod {L : ℕ} {w₀ : Fin L → Bool}
    (hw₀ : w₀ ∈ canonBallotWords3 L) {T : Finset (Fin (L / 3))} (hT : T ⊆ activeTripleSet L w₀)
    (ξ : ZMod (2 ^ L)) :
    dftZMod L (subFiberProb3 L w₀ T) ξ =
      eZMod L (ξ * wordLift L (extendWord L w₀)) * ∏ r ∈ T, tripleFactorC L w₀ ξ r := by
  have hsum_x : dftZMod L (subFiberProb3 L w₀ T) ξ = (1 / ((3 : ℂ) ^ T.card)) *
      ∑ c ∈ choicesSupported T,
        eZMod L (ξ * wordLift L (extendWord L (applyTripleChoicesOn L w₀ T c))) := by
    unfold dftZMod subFiberProb3
    simp_rw [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_ofNat,
      div_mul_eq_mul_div, ← Finset.sum_div, one_mul]
    congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single (wordLift L (extendWord L (applyTripleChoicesOn L w₀ T c)))]
    · simp
    · intro x _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hterm : ∀ c ∈ choicesSupported T,
      eZMod L (ξ * wordLift L (extendWord L (applyTripleChoicesOn L w₀ T c))) =
        eZMod L (ξ * wordLift L (extendWord L w₀)) *
          ∏ r ∈ T, eZMod L (ξ * tripleShiftZMod L w₀ r (c r)) := fun c _ => by
    rw [wordLift_applyTripleChoicesOn_eq hw₀ c hT, mul_add, eZMod_add, Finset.mul_sum, eZMod_sum_finset]
  rw [hsum_x, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  unfold tripleFactorC; rw [prod_sum_fin3_div_three]; ring

theorem disjoint_subFiberProb3_complex_base_phase_factorisation {L : ℕ} {w₀ : Fin L → Bool}
    (hw₀ : w₀ ∈ canonBallotWords3 L) {T₁ T₂ : Finset (Fin (L / 3))}
    (hT₁ : T₁ ⊆ activeTripleSet L w₀) (hT₂ : T₂ ⊆ activeTripleSet L w₀)
    (hdisj : Disjoint T₁ T₂) (ξ : ZMod (2 ^ L)) :
    eZMod L (ξ * wordLift L (extendWord L w₀)) * dftZMod L (subFiberProb3 L w₀ (T₁ ∪ T₂)) ξ =
      dftZMod L (subFiberProb3 L w₀ T₁) ξ * dftZMod L (subFiberProb3 L w₀ T₂) ξ := by
  rw [dftZMod_subFiberProb3_eq_prod hw₀ (Finset.union_subset hT₁ hT₂) ξ,
    dftZMod_subFiberProb3_eq_prod hw₀ hT₁ ξ, dftZMod_subFiberProb3_eq_prod hw₀ hT₂ ξ,
    Finset.prod_union hdisj]
  ring

theorem disjoint_subFiberProb3_dft_norm_mul {L : ℕ} {w₀ : Fin L → Bool}
    (hw₀ : w₀ ∈ canonBallotWords3 L) {T₁ T₂ : Finset (Fin (L / 3))}
    (hT₁ : T₁ ⊆ activeTripleSet L w₀) (hT₂ : T₂ ⊆ activeTripleSet L w₀)
    (hdisj : Disjoint T₁ T₂) (ξ : ZMod (2 ^ L)) :
    ‖dftZMod L (subFiberProb3 L w₀ (T₁ ∪ T₂)) ξ‖ =
      ‖dftZMod L (subFiberProb3 L w₀ T₁) ξ‖ * ‖dftZMod L (subFiberProb3 L w₀ T₂) ξ‖ := by
  have h := congrArg norm (disjoint_subFiberProb3_complex_base_phase_factorisation hw₀ hT₁ hT₂ hdisj ξ)
  simpa [norm_mul, norm_eZMod] using h

/-- Active `3`-blocks strictly before the dyadic horizon `3 * r < K`. -/
def prefixActiveTriples (K M : ℕ) (w₀ : Fin (K + M) → Bool) : Finset (Fin ((K + M) / 3)) :=
  (activeTripleSet (K + M) w₀).filter (fun r => 3 * r.1 < K)

lemma disjoint_prefix_suffix_activeTriples (K M : ℕ) (w₀ : Fin (K + M) → Bool) :
    Disjoint (prefixActiveTriples K M w₀) (suffixActiveTriples K M w₀) := by
  rw [Finset.disjoint_left]
  intro r hr1 hr2
  have h1 := (Finset.mem_filter.mp hr1).2
  have h2 := (Finset.mem_filter.mp hr2).2
  omega

lemma prefix_union_suffix_activeTriples_eq (K M : ℕ) (w₀ : Fin (K + M) → Bool) :
    prefixActiveTriples K M w₀ ∪ suffixActiveTriples K M w₀ = activeTripleSet (K + M) w₀ := by
  ext r; simp only [Finset.mem_union, prefixActiveTriples, suffixActiveTriples, Finset.mem_filter]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h; by_cases hlt : 3 * r.1 < K
    · exact Or.inl ⟨h, hlt⟩
    · exact Or.inr ⟨h, not_lt.mp hlt⟩

theorem prefix_damped_suffix_peeling_fejer_l2_le {K M : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    {w₀ : Fin (K + M) → Bool} (hw₀ : w₀ ∈ canonBallotWords3 (K + M))
    (S : Finset (ZMod (2 ^ (K + M)))) {B_pref : ℝ} (_hB_nn : 0 ≤ B_pref)
    (hpref : ∀ ξ ∈ S, ‖dftZMod (K + M) (subFiberProb3 (K + M) w₀ (prefixActiveTriples K M w₀)) ξ‖ ≤ B_pref) :
    ∑ ξ ∈ S, muFejer (K + M) (2 ^ K) ξ * ‖dftZMod (K + M) (fiberProb3 (K + M) w₀) ξ‖ ^ 2 ≤
      B_pref ^ 2 * (1 / 3 : ℝ) ^ (suffixActiveTriples K M w₀).card := by
  let L := K + M; let P := prefixActiveTriples K M w₀; let T := suffixActiveTriples K M w₀
  have hnorm_eq : ∀ ξ : ZMod (2 ^ L),
      ‖dftZMod L (fiberProb3 L w₀) ξ‖ =
        ‖dftZMod L (subFiberProb3 L w₀ P) ξ‖ * ‖dftZMod L (subFiberProb3 L w₀ T) ξ‖ := fun ξ => by
    have h1 := norm_dftZMod_fiberProb3_eq_prod hw₀ ξ
    have h2 := congrArg norm (dftZMod_subFiberProb3_eq_prod hw₀ (Finset.Subset.refl _) ξ)
    simp only [norm_mul, norm_eZMod, one_mul, norm_prod] at h2
    rw [h1, ← h2, ← prefix_union_suffix_activeTriples_eq K M w₀]
    exact disjoint_subFiberProb3_dft_norm_mul hw₀ (Finset.filter_subset _ _)
      (Finset.filter_subset _ _) (disjoint_prefix_suffix_activeTriples K M w₀) ξ
  have hdiag := suffix_peeling_fejer_l2_diagonal_eq hK hM hw₀
  calc ∑ ξ ∈ S, muFejer L (2 ^ K) ξ * ‖dftZMod L (fiberProb3 L w₀) ξ‖ ^ 2
      ≤ ∑ ξ ∈ S, muFejer L (2 ^ K) ξ * (B_pref ^ 2 * ‖dftZMod L (subFiberProb3 L w₀ T) ξ‖ ^ 2) :=
        Finset.sum_le_sum fun ξ hξ => by
          rw [hnorm_eq ξ, mul_pow]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hpref ξ hξ) 2) (sq_nonneg _)) (muFejer_nonneg L (2 ^ K) ξ)
    _ = B_pref ^ 2 * ∑ ξ ∈ S, muFejer L (2 ^ K) ξ * ‖dftZMod L (subFiberProb3 L w₀ T) ξ‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ _ => by ring
    _ ≤ B_pref ^ 2 * ∑ ξ : ZMod (2 ^ L), muFejer L (2 ^ K) ξ * ‖dftZMod L (subFiberProb3 L w₀ T) ξ‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun ξ =>
          mul_nonneg (muFejer_nonneg L (2 ^ K) ξ) (sq_nonneg _)) (sq_nonneg _)
    _ = B_pref ^ 2 * (1 / 3 : ℝ) ^ T.card := by rw [hdiag]

/-! ## 2. Fejér `L¹` and `L²` Frequency-Averaged Moment Hierarchy -/

/-- Frequency-averaged `muFejer`-weighted `swap3Avg` low-band contraction budget (`Track 52A`). -/
def FejerMeanSwap3Budget (δ η C_M : ℝ) : Prop :=
  binEntropy (Real.log 2 / Real.log 3) < δ ∧ δ ≤ 1 ∧ 0 < η ∧ η ≤ 1 ∧ 0 < C_M ∧
  ∀ K M : ℕ, 1 ≤ K → 1 ≤ M →
    ∑ ξ ∈ (Finset.univ.erase (0 : ZMod (2 ^ (K + M)))).filter (fun ξ => circDist (K + M) ξ < 2 ^ (2 * M)),
        muFejer (K + M) (2 ^ K) ξ * swap3Avg (K + M) ξ ≤
      C_M * ((2 : ℝ) ^ (-δ * (M : ℝ)) + (2 : ℝ) ^ (-η * ((K + M : ℕ) : ℝ)))

/-- Frequency-averaged `muFejer`-weighted `(swap3Avg)^2` `L²` moment budget (`Track 52A`). -/
def FejerL2Swap3MomentBudget (δ₂ η₂ C_L2 : ℝ) : Prop :=
  2 * binEntropy (Real.log 2 / Real.log 3) < δ₂ ∧ δ₂ ≤ 2 ∧ 0 < η₂ ∧ η₂ ≤ 2 ∧ 0 < C_L2 ∧
  ∀ K M : ℕ, 1 ≤ K → 1 ≤ M →
    ∑ ξ ∈ (Finset.univ.erase (0 : ZMod (2 ^ (K + M)))).filter (fun ξ => circDist (K + M) ξ < 2 ^ (2 * M)),
        muFejer (K + M) (2 ^ K) ξ * (swap3Avg (K + M) ξ) ^ 2 ≤
      C_L2 * ((2 : ℝ) ^ (-δ₂ * (M : ℝ)) + (2 : ℝ) ^ (-η₂ * ((K + M : ℕ) : ℝ)))

theorem fejer_l2_moment_implies_fejer_mean_budget {δ η C_L2 : ℝ}
    (hL2 : FejerL2Swap3MomentBudget (2 * δ) (2 * η) C_L2) :
    FejerMeanSwap3Budget δ η (Real.sqrt C_L2) := by
  rcases hL2 with ⟨hδ0, hδ1, hη0, hη1, hCL2, hsum⟩
  refine ⟨by linarith, by linarith, by linarith, by linarith, Real.sqrt_pos.mpr hCL2, fun K M hK hM => ?_⟩
  let L := K + M
  let S_low := (Finset.univ.erase (0 : ZMod (2 ^ L))).filter (fun ξ => circDist L ξ < 2 ^ (2 * M))
  have hQ : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by decide)
  have hQL : 2 ^ K ≤ 2 ^ L := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hcs := muFejer_weighted_l1_le_l2_root hQ hQL S_low (swap3Avg L)
  have hlhs : ∑ ξ ∈ S_low, muFejer L (2 ^ K) ξ * swap3Avg L ξ =
      ∑ ξ ∈ S_low, muFejer L (2 ^ K) ξ * |swap3Avg L ξ| :=
    Finset.sum_congr rfl fun ξ _ => by
      have hnn := (norm_nonneg _).trans (norm_dftZMod_ballotProbH_le_swap3Avg (sum_ballotLiftIndH_one_pos L) ξ)
      rw [abs_of_nonneg hnn]
  have hsqrt : Real.sqrt (C_L2 * ((2 : ℝ) ^ (-(2 * δ) * (M : ℝ)) + (2 : ℝ) ^ (-(2 * η) * (L : ℝ)))) ≤
      Real.sqrt C_L2 * ((2 : ℝ) ^ (-δ * (M : ℝ)) + (2 : ℝ) ^ (-η * (L : ℝ))) := by
    rw [Real.sqrt_mul hCL2.le]
    have ha_sq : (2 : ℝ) ^ (-(2 * δ) * (M : ℝ)) = ((2 : ℝ) ^ (-δ * (M : ℝ))) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have hb_sq : (2 : ℝ) ^ (-(2 * η) * (L : ℝ)) = ((2 : ℝ) ^ (-η * (L : ℝ))) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have hsub : Real.sqrt ((2 : ℝ) ^ (-(2 * δ) * (M : ℝ)) + (2 : ℝ) ^ (-(2 * η) * (L : ℝ))) ≤
        (2 : ℝ) ^ (-δ * (M : ℝ)) + (2 : ℝ) ^ (-η * (L : ℝ)) := by
      rw [ha_sq, hb_sq, Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-δ * (M : ℝ)) by positivity,
        show (0 : ℝ) ≤ (2 : ℝ) ^ (-η * (L : ℝ)) by positivity]
    exact mul_le_mul_of_nonneg_left hsub (Real.sqrt_nonneg _)
  calc ∑ ξ ∈ S_low, muFejer L (2 ^ K) ξ * swap3Avg L ξ
      = ∑ ξ ∈ S_low, muFejer L (2 ^ K) ξ * |swap3Avg L ξ| := hlhs
    _ ≤ Real.sqrt (∑ ξ ∈ S_low, muFejer L (2 ^ K) ξ * (swap3Avg L ξ) ^ 2) := hcs
    _ ≤ Real.sqrt (C_L2 * ((2 : ℝ) ^ (-(2 * δ) * (M : ℝ)) + (2 : ℝ) ^ (-(2 * η) * (L : ℝ)))) :=
        Real.sqrt_le_sqrt (hsum K M hK hM)
    _ ≤ _ := hsqrt

theorem exceptional_freq_density_implies_fejer_mean_budget {δ η C_E C_nr : ℝ}
    (hbud : ExceptionalFrequencyDensityBudget δ η C_E C_nr) :
    FejerMeanSwap3Budget δ η (max C_E C_nr) := by
  rcases hbud with ⟨hδ0, hδ1, hη0, hη1, hCE, hCnr, hspec⟩
  refine ⟨hδ0, hδ1, hη0, hη1, lt_of_lt_of_le hCE (le_max_left _ _), fun K M hK hM => ?_⟩
  let L := K + M
  let S_low := (Finset.univ.erase (0 : ZMod (2 ^ L))).filter (fun ξ => circDist L ξ < 2 ^ (2 * M))
  rcases hspec K M hK hM with ⟨E, hE_card, hE_nr⟩
  let S_E := S_low.filter (fun ξ => ξ ∈ E); let S_good := S_low.filter (fun ξ => ξ ∉ E)
  have hQ : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by decide)
  have hQL : 2 ^ K ≤ 2 ^ L := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hE_sum : ∑ ξ ∈ S_E, muFejer L (2 ^ K) ξ * swap3Avg L ξ ≤ C_E * (2 : ℝ) ^ (-δ * (M : ℝ)) := by
    have hterm : ∀ ξ ∈ S_E, muFejer L (2 ^ K) ξ * swap3Avg L ξ ≤ 1 / (2 : ℝ) ^ M := fun ξ _ => by
      have hm1 := muFejer_le_q_div_two_pow hQ hQL ξ
      push_cast at hm1
      have hm2 : (2 : ℝ) ^ K / (2 : ℝ) ^ L = 1 / (2 : ℝ) ^ M := by
        rw [show L = K + M from rfl, pow_add]; field_simp
      rw [hm2] at hm1
      exact (mul_le_of_le_one_right (muFejer_nonneg L (2 ^ K) ξ) (swap3Avg_le_one L ξ)).trans hm1
    calc ∑ ξ ∈ S_E, muFejer L (2 ^ K) ξ * swap3Avg L ξ
        ≤ (S_E.card : ℝ) * (1 / (2 : ℝ) ^ M) := (Finset.sum_le_sum hterm).trans_eq (by simp [nsmul_eq_mul])
      _ ≤ (E.card : ℝ) * (1 / (2 : ℝ) ^ M) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2) (by positivity)
      _ ≤ (C_E * (2 : ℝ) ^ ((1 - δ) * (M : ℝ))) * (1 / (2 : ℝ) ^ M) :=
          mul_le_mul_of_nonneg_right hE_card (by positivity)
      _ = C_E * (2 : ℝ) ^ (-δ * (M : ℝ)) := by
          rw [← Real.rpow_natCast 2 M, one_div, ← Real.rpow_neg (by norm_num), mul_assoc,
            ← Real.rpow_add (by norm_num)]; congr 2; ring
  have hgood_sum : ∑ ξ ∈ S_good, muFejer L (2 ^ K) ξ * swap3Avg L ξ ≤ C_nr * (2 : ℝ) ^ (-η * (L : ℝ)) := by
    have hmu : ∑ ξ ∈ S_good, muFejer L (2 ^ K) ξ ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg (muFejer_nonneg L (2 ^ K))).trans_eq (sum_muFejer_eq_one hQ hQL)
    calc ∑ ξ ∈ S_good, muFejer L (2 ^ K) ξ * swap3Avg L ξ
        ≤ ∑ ξ ∈ S_good, muFejer L (2 ^ K) ξ * (C_nr * (2 : ℝ) ^ (-η * (L : ℝ))) :=
          Finset.sum_le_sum fun ξ hξ => by
            have h1 := Finset.mem_filter.mp hξ; have h2 := Finset.mem_filter.mp h1.1
            exact mul_le_mul_of_nonneg_left (hE_nr ξ h1.2 (Finset.mem_erase.mp h2.1).1 h2.2)
              (muFejer_nonneg L (2 ^ K) ξ)
      _ = (∑ ξ ∈ S_good, muFejer L (2 ^ K) ξ) * (C_nr * (2 : ℝ) ^ (-η * (L : ℝ))) := (Finset.sum_mul _ _ _).symm
      _ ≤ C_nr * (2 : ℝ) ^ (-η * (L : ℝ)) := (mul_le_mul_of_nonneg_right hmu (by positivity)).trans_eq (one_mul _)
  have hsplit := (Finset.sum_filter_add_sum_filter_not S_low (fun ξ => ξ ∈ E)
    (fun ξ => muFejer L (2 ^ K) ξ * swap3Avg L ξ)).symm
  have h1 : C_E * (2 : ℝ) ^ (-δ * (M : ℝ)) ≤ max C_E C_nr * (2 : ℝ) ^ (-δ * (M : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have h2 : C_nr * (2 : ℝ) ^ (-η * (L : ℝ)) ≤ max C_E C_nr * (2 : ℝ) ^ (-η * (L : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  linarith

private lemma strict_forever_valley_shell_le_ballot_sum_dsf {K M : ℕ}
    (hK : 2 ≤ K) (hM1 : 1 ≤ M) (hMK : M ≤ K) (K₀ : ℕ) (hK₀ : K₀ ≤ K)
    (hlock : ∀ K' : ℕ, K₀ ≤ K' → ∀ y₀ : ℕ, 2 ^ K' ≤ y₀ → y₀ < 2 ^ (K' + 1) →
      IsStrictForeverValley y₀ → ∀ t : ℕ, 1 ≤ t → t ≤ K' ^ 2 →
        2 ^ t < 3 ^ onesTotal t (fun k => iterShortcut k y₀ % 2 == 1)) :
    (((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y)).card : ℝ) ≤
      ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
        ballotLiftIndH 1 1 (K + M) x := by
  let L := K + M
  let S_sh := (Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y)
  let W := Finset.univ.filter (fun x : ZMod (2 ^ L) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1))
  let toW : ℕ → ZMod (2 ^ L) := fun y => (y : ZMod (2 ^ L))
  have h2K1 : 2 ^ (K + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by dsimp [L]; omega)
  have hmaps : ∀ y ∈ S_sh, toW y ∈ W := fun y hy => by
    have hm := Finset.mem_Ico.mp (Finset.mem_filter.mp hy).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hm.2 h2K1)]
  have hinj : Set.InjOn toW (S_sh : Set ℕ) := fun y₁ hy1 y₂ hy2 heq => by
    have h1 := lt_of_lt_of_le (Finset.mem_Ico.mp (Finset.mem_filter.mp hy1).1).2 h2K1
    have h2 := lt_of_lt_of_le (Finset.mem_Ico.mp (Finset.mem_filter.mp hy2).1).2 h2K1
    have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
  have hL_le_K2 : L ≤ K ^ 2 := by
    have h2K_sq : 2 * K ≤ K ^ 2 := by
      calc 2 * K ≤ K * K := Nat.mul_le_mul_right K hK
        _ = K ^ 2 := (sq K).symm
    dsimp [L]; omega
  have hge1 : ∀ y ∈ S_sh, (1 : ℝ) ≤ ballotLiftIndH 1 1 L (toW y) := fun y hy => by
    have hm := Finset.mem_filter.mp hy; have hy_ico := Finset.mem_Ico.mp hm.1
    let wy : ℕ → Bool := fun k => iterShortcut k y % 2 == 1
    let w : Fin L → Bool := fun i => wy i.1
    have hones_t : ∀ t ≤ L, onesTotal t (extendWord L w) = onesTotal t wy := fun t ht => by
      unfold onesTotal; congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]
      exact and_congr_right fun hk => by simp [extendWord, lt_of_lt_of_le hk ht, w, wy]
    have hc_eq : wordC L (extendWord L w) = wordC L wy := Finset.sum_congr rfl fun k hk => by
      have hoa : onesAfter L (extendWord L w) k = onesAfter L wy k := by
        unfold onesAfter; congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_Ioo]
        exact and_congr_right fun hj => by simp [extendWord, hj.2, w, wy]
      simp [extendWord, Finset.mem_range.mp hk, hoa, w, wy]
    have hval_w : ballotValidH 1 1 L w := fun t => by
      rw [Nat.mul_one, Nat.mul_one, hones_t (t.1 + 1) t.2]
      exact hlock K hK₀ y hy_ico.1 hy_ico.2 hm.2 (t.1 + 1) (Nat.succ_pos _) (le_trans t.2 hL_le_K2)
    have hblock := collatz_block_eq_wordC L wy (fun k => iterShortcut k y)
      (fun k _ => by rw [iterShortcut_succ_right]; exact isCollatzStep_shortcutStep _)
    change 2 ^ L * iterShortcut L y = 3 ^ onesTotal L wy * y + wordC L wy at hblock
    rw [← hones_t L le_rfl, ← hc_eq] at hblock
    set A := onesTotal L (extendWord L w)
    have hz_y' : (3 : ZMod (2 ^ L)) ^ A * (y : ZMod (2 ^ L)) + (wordC L (extendWord L w) : ZMod (2 ^ L)) = 0 := by
      have hz : ((2 ^ L * iterShortcut L y : ℕ) : ZMod (2 ^ L)) = 0 := by
        rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
      rw [hblock] at hz; simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hz
    have hz_w' : (3 : ZMod (2 ^ L)) ^ A * wordLift L (extendWord L w) +
        (wordC L (extendWord L w) : ZMod (2 ^ L)) = 0 := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val] using
        wordLift_linear_eq_zero L (extendWord L w)
    have h3_diff : (3 : ZMod (2 ^ L)) ^ A * ((y : ZMod (2 ^ L)) - wordLift L (extendWord L w)) = 0 := by
      calc _ = ((3 : ZMod (2 ^ L)) ^ A * (y : ZMod (2 ^ L)) + (wordC L (extendWord L w) : ZMod (2 ^ L))) -
            ((3 : ZMod (2 ^ L)) ^ A * wordLift L (extendWord L w) + (wordC L (extendWord L w) : ZMod (2 ^ L))) := by ring
        _ = 0 := by rw [hz_y', hz_w', sub_self]
    have hwl_eq : wordLift L (extendWord L w) = toW y := by
      have hmul := congrArg (fun z : ZMod (2 ^ L) => (inv3ZMod L) ^ A * z) h3_diff
      simp only [mul_zero] at hmul
      rw [show (inv3ZMod L) ^ A * ((3 : ZMod (2 ^ L)) ^ A * ((y : ZMod (2 ^ L)) - wordLift L (extendWord L w))) =
        ((3 : ZMod (2 ^ L)) ^ A * (inv3ZMod L) ^ A) * ((y : ZMod (2 ^ L)) - wordLift L (extendWord L w)) by ring,
        inv3_pow_cancel, one_mul] at hmul
      exact (sub_eq_zero.mp hmul).symm
    unfold ballotLiftIndH
    have hmem : w ∈ Finset.univ.filter (ballotValidH 1 1 L) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval_w⟩
    calc (1 : ℝ) = if wordLift L (extendWord L w) = toW y then (1 : ℝ) else 0 := by simp [hwl_eq]
      _ ≤ _ := Finset.single_le_sum (f := fun u : Fin L → Bool =>
            if wordLift L (extendWord L u) = toW y then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hmem
  calc (S_sh.card : ℝ) = ∑ _y ∈ S_sh, (1 : ℝ) := by simp
    _ ≤ ∑ y ∈ S_sh, ballotLiftIndH 1 1 L (toW y) := Finset.sum_le_sum hge1
    _ = ∑ x ∈ S_sh.image toW, ballotLiftIndH 1 1 L x := (Finset.sum_image (fun a ha b hb h => hinj ha hb h)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
        (fun x _ _ => ballotLiftIndH_nonneg 1 1 L x)

theorem sub_korec_strict_valley_sparsity_of_fejer_mean_budget {δ η C_M : ℝ}
    (hbud : FejerMeanSwap3Budget δ η C_M) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∃ K₁ : ℕ, 16 ≤ K₁ ∧ ∃ C_sub : ℝ, 0 < C_sub ∧
      ∀ K : ℕ, K₁ ≤ K →
        ((((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y)).card : ℕ) : ℝ) ≤
          (C_sub / ((K : ℝ) * Real.sqrt (K : ℝ))) *
            (2 : ℝ) ^ ((binEntropy (Real.log 2 / Real.log 3) - δ') * (K : ℝ)) := by
  rcases hbud with ⟨hh_lt_δ, hδ_le_one, hη_pos, hη_le_one, hCM_pos, hmean⟩
  rcases full_prefix_and_multileg_strict_valley_ballot_lock with ⟨K₀, _, hlock⟩
  rcases ballot_normalised_series_summable_and_k_inv_three_halves.2.1 with ⟨C₃₂, hC32_pos, hbw_bd⟩
  set h : ℝ := binEntropy (Real.log 2 / Real.log 3)
  set δ' : ℝ := (δ - h) * (η / 2); have hδ'_pos : 0 < δ' := mul_pos (sub_pos.mpr hh_lt_δ) (by linarith)
  set K₁ : ℕ := max K₀ (Nat.ceil (4 / η) + 16)
  set C_pref : ℝ := 2 * (4 + 2 * C_M); set C_sub : ℝ := C₃₂ * C_pref * (2 : ℝ) ^ (δ - h)
  refine ⟨δ', hδ'_pos, K₁, le_trans (by omega) (le_max_right _ _), C_sub, by positivity, fun K hKK1 => ?_⟩
  have hK_K0 : K₀ ≤ K := le_trans (le_max_left _ _) hKK1
  have hK16 : 16 ≤ K := le_trans (le_trans (by omega : 16 ≤ Nat.ceil (4 / η) + 16) (le_max_right _ _)) hKK1
  have h4η_le_K : 4 / η ≤ (K : ℝ) := by
    have hle : Nat.ceil (4 / η) + 16 ≤ K := le_trans (le_max_right _ _) hKK1
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil (4 / η) ≤ K))
  let M : ℕ := Nat.floor ((η / 2) * (K : ℝ))
  have hM1 : 1 ≤ M := by
    have hm := mul_le_mul_of_nonneg_left h4η_le_K (by positivity : 0 ≤ η / 2)
    have hcalc : (η / 2) * (4 / η) = 2 := by field_simp [hη_pos.ne']; ring
    exact le_trans (by decide : 1 ≤ 2) (Nat.le_floor (by linarith : (2 : ℝ) ≤ (η / 2) * (K : ℝ)))
  have hM_le_K : M ≤ K := by
    have hfl : (M : ℝ) ≤ (η / 2) * (K : ℝ) := Nat.floor_le (by positivity)
    have h1 : (η / 2) * (K : ℝ) ≤ (K : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)
    exact_mod_cast hfl.trans h1
  let L := K + M
  let S_low := (Finset.univ.erase (0 : ZMod (2 ^ L))).filter (fun ξ => circDist L ξ < 2 ^ (2 * M))
  have hR2 : 2 ≤ 2 ^ (2 * M) := le_trans (by decide : (2 : ℕ) ≤ (2 : ℕ) ^ 2)
    (Nat.pow_le_pow_right (n := 2) (by decide) (by omega))
  have hshort := (ballot_dyadic_short_interval_le_fejer_swap3Avg (by omega : 1 ≤ K) hM1 hR2).1
  have hδM_le_ηL : δ * (M : ℝ) ≤ η * (L : ℝ) := by
    have h1 : δ * (M : ℝ) ≤ 1 * (M : ℝ) := mul_le_mul_of_nonneg_right hδ_le_one (Nat.cast_nonneg _)
    have h2 : (M : ℝ) ≤ (η / 2) * (K : ℝ) := Nat.floor_le (by positivity)
    have h3 : (η / 2) * (K : ℝ) ≤ η * (K : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have h4 : η * (K : ℝ) ≤ η * (L : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast (by dsimp [L]; omega : K ≤ L)) hη_pos.le
    linarith
  have h2pow_M : (1 : ℝ) / (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (-δ * (M : ℝ)) := by
    rw [← Real.rpow_natCast 2 M, one_div, ← Real.rpow_neg (by norm_num)]
    have h1 : δ * (M : ℝ) ≤ 1 * (M : ℝ) := mul_le_mul_of_nonneg_right hδ_le_one (Nat.cast_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2pow_L : (2 : ℝ) ^ (-η * (L : ℝ)) ≤ (2 : ℝ) ^ (-δ * (M : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hprob_bd : ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
        ballotProbH 1 1 L x ≤ C_pref * (2 : ℝ) ^ (-δ * (M : ℝ)) := by
    have h2M_div : (2 : ℝ) ^ M / ((2 ^ (2 * M) : ℕ) : ℝ) = 1 / (2 : ℝ) ^ M := by
      push_cast; rw [two_mul, pow_add]; field_simp [(show (0 : ℝ) < (2 : ℝ) ^ M by positivity).ne']
    change ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
        ballotProbH 1 1 L x ≤
      2 * (1 / (2 : ℝ) ^ M + ∑ ξ ∈ S_low, muFejer L (2 ^ K) ξ * swap3Avg L ξ +
        (2 : ℝ) ^ M / ((2 ^ (2 * M) : ℕ) : ℝ)) at hshort
    rw [h2M_div] at hshort
    have hm' : ∑ ξ ∈ S_low, muFejer L (2 ^ K) ξ * swap3Avg L ξ ≤ 2 * C_M * (2 : ℝ) ^ (-δ * (M : ℝ)) :=
      (hmean K M (by omega) hM1).trans (show C_M * ((2 : ℝ) ^ (-δ * (M : ℝ)) + (2 : ℝ) ^ (-η * (L : ℝ))) ≤
        2 * C_M * (2 : ℝ) ^ (-δ * (M : ℝ)) by nlinarith [h2pow_L, hCM_pos])
    calc _ ≤ 2 * (1 / (2 : ℝ) ^ M + ∑ ξ ∈ S_low, muFejer L (2 ^ K) ξ * swap3Avg L ξ + 1 / (2 : ℝ) ^ M) := hshort
      _ ≤ 2 * (2 * (2 : ℝ) ^ (-δ * (M : ℝ)) + 2 * C_M * (2 : ℝ) ^ (-δ * (M : ℝ)) + 2 * (2 : ℝ) ^ (-δ * (M : ℝ))) := by
          linarith [h2pow_M, hm', show (0 : ℝ) ≤ (2 : ℝ) ^ (-δ * (M : ℝ)) by positivity]
      _ = C_pref * (2 : ℝ) ^ (-δ * (M : ℝ)) := by dsimp [C_pref]; ring
  have hballot_tot : (∑ y : ZMod (2 ^ L), ballotLiftIndH 1 1 L y) = (ballotWordCount L : ℝ) := by
    unfold ballotLiftIndH ballotWordCount ballotPosWords; rw [Finset.sum_comm]
    have h1 : ∀ w ∈ Finset.univ.filter (ballotValidH 1 1 L),
        (∑ y : ZMod (2 ^ L), if wordLift L (extendWord L w) = y then (1 : ℝ) else 0) = 1 := fun w _ => by
      rw [Finset.sum_eq_single (wordLift L (extendWord L w))]
      · simp
      · intro _ _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 2; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ballotValidH]
    exact ⟨fun hv t ht1 htL => by
        have ht_eq : t - 1 + 1 = t := Nat.sub_add_cancel ht1
        have hb := hv ⟨t - 1, by omega⟩
        rw [finOnesPrefix_eq_onesTotal_extendWord htL]
        simpa [ht_eq, Nat.mul_one] using hb,
      fun hv t => by
        have hb := hv (t.1 + 1) (Nat.succ_pos _) t.2
        rw [finOnesPrefix_eq_onesTotal_extendWord t.2] at hb
        simpa [Nat.mul_one] using hb⟩
  have hbw_pos : (0 : ℝ) < (ballotWordCount L : ℝ) := hballot_tot ▸ sum_ballotLiftIndH_one_pos L
  have hsh_prob : ((((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y)).card : ℕ) : ℝ) ≤
      (ballotWordCount L : ℝ) * (C_pref * (2 : ℝ) ^ (-δ * (M : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left hprob_bd hbw_pos.le
    have hrw : (ballotWordCount L : ℝ) *
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)), ballotProbH 1 1 L x =
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)), ballotLiftIndH 1 1 L x := by
      unfold ballotProbH; rw [← Finset.sum_div, hballot_tot]; exact mul_div_cancel₀ _ hbw_pos.ne'
    rw [hrw] at hmul
    exact (strict_forever_valley_shell_le_ballot_sum_dsf (by omega) hM1 hM_le_K K₀ hK_K0 hlock).trans hmul
  have hdiv_le : C₃₂ / ((L : ℝ) * Real.sqrt (L : ℝ)) ≤ C₃₂ / ((K : ℝ) * Real.sqrt (K : ℝ)) := by
    have hKL_r : (K : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : K ≤ L)
    exact div_le_div_of_nonneg_left hC32_pos.le (by positivity)
      (mul_le_mul hKL_r (Real.sqrt_le_sqrt hKL_r) (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
  have hM_lb : (η / 2) * (K : ℝ) - 1 < (M : ℝ) := by have := Nat.lt_floor_add_one ((η / 2) * (K : ℝ)); linarith
  have hexp_bound : h * (L : ℝ) - δ * (M : ℝ) ≤ (h - δ') * (K : ℝ) + (δ - h) := by
    have hLr : (L : ℝ) = (K : ℝ) + (M : ℝ) := by push_cast [L]; rfl
    have hdiff_pos : 0 < δ - h := sub_pos.mpr hh_lt_δ
    rw [hLr]; calc h * ((K : ℝ) + (M : ℝ)) - δ * (M : ℝ) = h * (K : ℝ) - (δ - h) * (M : ℝ) := by ring
      _ ≤ h * (K : ℝ) - (δ - h) * ((η / 2) * (K : ℝ) - 1) := by nlinarith
      _ = (h - δ') * (K : ℝ) + (δ - h) := by dsimp [δ']; ring
  have hpow_prod : (2 : ℝ) ^ (h * (L : ℝ)) * (2 : ℝ) ^ (-δ * (M : ℝ)) ≤
      (2 : ℝ) ^ ((h - δ') * (K : ℝ)) * (2 : ℝ) ^ (δ - h) := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  calc _ ≤ (ballotWordCount L : ℝ) * (C_pref * (2 : ℝ) ^ (-δ * (M : ℝ))) := hsh_prob
    _ ≤ ((C₃₂ / ((K : ℝ) * Real.sqrt (K : ℝ))) * (2 : ℝ) ^ (h * (L : ℝ))) * (C_pref * (2 : ℝ) ^ (-δ * (M : ℝ))) :=
        mul_le_mul_of_nonneg_right ((hbw_bd L (by omega)).trans
          (mul_le_mul_of_nonneg_right hdiv_le (by positivity))) (by positivity)
    _ = (C₃₂ / ((K : ℝ) * Real.sqrt (K : ℝ)) * C_pref) * ((2 : ℝ) ^ (h * (L : ℝ)) * (2 : ℝ) ^ (-δ * (M : ℝ))) := by ring
    _ ≤ (C₃₂ / ((K : ℝ) * Real.sqrt (K : ℝ)) * C_pref) * ((2 : ℝ) ^ ((h - δ') * (K : ℝ)) * (2 : ℝ) ^ (δ - h)) :=
        mul_le_mul_of_nonneg_left hpow_prod (by positivity)
    _ = (C_sub / ((K : ℝ) * Real.sqrt (K : ℝ))) * (2 : ℝ) ^ ((h - δ') * (K : ℝ)) := by dsimp [C_sub]; ring

/-! ## 3. `smoothBox` High-Band Split & `1 / circDist^2` Double-Box Roll-Off -/

/-- `Q`-independent double-box roll-off bound via `#369`'s `smoothBox_dft_norm_eq_sqrt_muFejer_prod`. -/
lemma smoothBox_norm_div_two_pow_le_inv_circDist_sq {L Q H : ℕ}
    (hQ : 1 ≤ Q) (hH : 1 ≤ H) (hQL : Q ≤ 2 ^ L) (hHL : H ≤ 2 ^ L)
    {ξ : ZMod (2 ^ L)} (hξ : ξ ≠ 0) :
    (1 / (2 ^ L : ℝ)) * ‖dftZMod L (smoothBox L Q H) ξ‖ ≤
      (2 ^ L : ℝ) / (4 * (H : ℝ) * (circDist L ξ : ℝ) ^ 2) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have h2L_pos : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
  have hcd_pos : (0 : ℝ) < (circDist L ξ : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero fun h0 => by
      have hmin : min ξ.val (2 ^ L - ξ.val) = 0 := by simpa [circDist] using h0
      rcases min_cases ξ.val (2 ^ L - ξ.val) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hξ (by rw [← ZMod.natCast_zmod_val ξ, h1.symm.trans hmin, Nat.cast_zero])
      · have := ξ.val_lt; omega
  have hmuQ : Real.sqrt (muFejer L Q ξ) ≤ (2 ^ L : ℝ) / (2 * (circDist L ξ : ℝ) * Real.sqrt ((Q : ℝ) * (2 ^ L : ℝ))) := by
    unfold muFejer; rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    exact (div_le_div_of_nonneg_right (norm_dftZMod_boxInd_le hQL hξ) (by positivity)).trans_eq (by rw [div_div, mul_assoc])
  have hmuH : Real.sqrt (muFejer L H ξ) ≤ (2 ^ L : ℝ) / (2 * (circDist L ξ : ℝ) * Real.sqrt ((H : ℝ) * (2 ^ L : ℝ))) := by
    unfold muFejer; rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    exact (div_le_div_of_nonneg_right (norm_dftZMod_boxInd_le hHL hξ) (by positivity)).trans_eq (by rw [div_div, mul_assoc])
  rw [smoothBox_dft_norm_eq_sqrt_muFejer_prod hQ hH ξ]
  have hden : Real.sqrt ((Q : ℝ) * (2 ^ L : ℝ)) * Real.sqrt ((H : ℝ) * (2 ^ L : ℝ)) =
      Real.sqrt (Q : ℝ) * Real.sqrt (H : ℝ) * (2 ^ L : ℝ) := by
    rw [Real.sqrt_mul hQ_pos.le, Real.sqrt_mul hH_pos.le]
    calc _ = Real.sqrt (Q : ℝ) * Real.sqrt (H : ℝ) * (Real.sqrt (2 ^ L : ℝ) * Real.sqrt (2 ^ L : ℝ)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt h2L_pos.le]
  calc _ ≤ Real.sqrt ((Q : ℝ) / (H : ℝ)) *
          ((2 ^ L : ℝ) / (2 * (circDist L ξ : ℝ) * Real.sqrt ((Q : ℝ) * (2 ^ L : ℝ)))) *
          ((2 ^ L : ℝ) / (2 * (circDist L ξ : ℝ) * Real.sqrt ((H : ℝ) * (2 ^ L : ℝ)))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hmuQ (Real.sqrt_nonneg _)) hmuH (Real.sqrt_nonneg _) (by positivity)
    _ = (2 ^ L : ℝ) / (4 * (H : ℝ) * (circDist L ξ : ℝ) ^ 2) := by
        rw [Real.sqrt_div hQ_pos.le, div_mul_div_comm, div_mul_div_comm]
        have hmul_den : Real.sqrt (H : ℝ) * (2 * (circDist L ξ : ℝ) * Real.sqrt ((Q : ℝ) * (2 ^ L : ℝ))) *
            (2 * (circDist L ξ : ℝ) * Real.sqrt ((H : ℝ) * (2 ^ L : ℝ))) =
            4 * (Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ)) * (circDist L ξ : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * (2 ^ L : ℝ) := by
          calc _ = 4 * (circDist L ξ : ℝ) ^ 2 * Real.sqrt (H : ℝ) *
                  (Real.sqrt ((Q : ℝ) * (2 ^ L : ℝ)) * Real.sqrt ((H : ℝ) * (2 ^ L : ℝ))) := by ring
            _ = _ := by rw [hden]; ring
        rw [hmul_den, Real.mul_self_sqrt hH_pos.le]
        field_simp [(Real.sqrt_pos.mpr hQ_pos).ne', h2L_pos.ne', hH_pos.ne', hcd_pos.ne']

private lemma circDist_mem_pair {L : ℕ} (_hL1 : 1 ≤ L) {ξ : ZMod (2 ^ L)} (hξ : ξ ≠ 0)
    (hd_lt : circDist L ξ < 2 ^ L) :
    ξ ∈ ({(circDist L ξ : ZMod (2 ^ L)), -(circDist L ξ : ZMod (2 ^ L))} : Finset (ZMod (2 ^ L))) := by
  have hneg_val : (-ξ).val = 2 ^ L - ξ.val := by
    have := ZMod.neg_val ξ; simp only [hξ, ↓reduceIte] at this; exact this
  have hcd_eq : min ξ.val (-ξ).val = circDist L ξ := by unfold circDist; rw [hneg_val]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases min_cases ξ.val (-ξ).val with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · left; apply ZMod.val_injective; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd_lt, ← hcd_eq, hmin]
  · right; rw [← neg_eq_iff_eq_neg]; apply ZMod.val_injective
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd_lt, ← hcd_eq, hmin]

lemma split_shift_smoothBox_sub_le {L Q H R : ℕ}
    (hH1 : 1 ≤ H) (hQL : Q ≤ 2 ^ L) (hHL : H ≤ 2 ^ L) (hR : 2 ≤ R) (hRL : R ≤ 2 ^ L)
    (w : ZMod (2 ^ L) → ℝ) (hw : IsProbWeight L w)
    (E : Finset (ZMod (2 ^ L))) (ε D_E : ℝ) (_hε_nn : 0 ≤ ε) (hDE_pos : 0 < D_E)
    (hE_dist : ∀ ξ ∈ E, (D_E : ℝ) ≤ (circDist L ξ : ℝ))
    (hlow : ∀ ξ : ZMod (2 ^ L), ξ ∉ E → ξ ≠ 0 → circDist L ξ < R → ‖dftZMod L w ξ‖ ≤ ε)
    (shift : ZMod (2 ^ L)) :
    |∑ x : ZMod (2 ^ L), smoothBox L Q H (x - shift) * w x - (Q : ℝ) / (2 ^ L : ℝ)| ≤
      2 * (Q : ℝ) / (2 ^ L : ℝ) * (R : ℝ) * ε +
        (E.card : ℝ) * ((2 ^ L : ℝ) / (4 * (H : ℝ) * D_E ^ 2)) +
        (2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ)) := by
  have h2L_pos : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
  have hL1 : 1 ≤ L := by cases L with | zero => simp at hRL; omega | succ k => exact Nat.succ_pos k
  let φ : ZMod (2 ^ L) → ℝ := fun x => smoothBox L Q H (x - shift)
  have hdft_φ : ∀ ξ : ZMod (2 ^ L), dftZMod L φ ξ = eZMod L (ξ * shift) * dftZMod L (smoothBox L Q H) ξ := fun ξ => by
    unfold φ dftZMod; rw [Finset.mul_sum]; refine Fintype.sum_equiv (Equiv.subRight shift) _ _ fun y => ?_
    have he : eZMod L (ξ * y) = eZMod L (ξ * shift) * eZMod L (ξ * (y - shift)) := by rw [← eZMod_add]; congr 1; ring
    change (smoothBox L Q H (y - shift) : ℂ) * eZMod L (ξ * y) =
      eZMod L (ξ * shift) * ((smoothBox L Q H (y - shift) : ℂ) * eZMod L (ξ * (y - shift)))
    rw [he]; ring
  have hdft_φ0 : dftZMod L φ 0 = (Q : ℂ) := by
    rw [hdft_φ 0, zero_mul, eZMod_zero, one_mul]; unfold dftZMod
    simp_rw [zero_mul, eZMod_zero, mul_one, ← Complex.ofReal_sum, sum_smoothBox hQL hH1 hHL, Complex.ofReal_natCast]
  have hdft_w0 : dftZMod L w 0 = 1 := by
    unfold dftZMod; simp_rw [zero_mul, eZMod_zero, mul_one, ← Complex.ofReal_sum, hw.2, Complex.ofReal_one]
  have hdft_w_le1 : ∀ ξ : ZMod (2 ^ L), ‖dftZMod L w ξ‖ ≤ 1 := fun ξ => by
    unfold dftZMod
    calc _ ≤ ∑ x : ZMod (2 ^ L), ‖(w x : ℂ) * eZMod L (ξ * x)‖ := norm_sum_le _ _
      _ = ∑ x : ZMod (2 ^ L), w x := Finset.sum_congr rfl fun x _ => by
          rw [norm_mul, norm_eZMod, mul_one, Complex.norm_of_nonneg (hw.1 x)]
      _ = 1 := hw.2
  have hre_sub : |(2 ^ L : ℝ) * (∑ x : ZMod (2 ^ L), φ x * w x) - (Q : ℝ)| ≤
      ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖ := by
    have hnorm := congrArg Complex.re (dftZMod_parseval_inner L φ w)
    have hlhs_re : (((2 ^ L : ℕ) : ℂ) * ∑ d : ZMod (2 ^ L), ((φ d * w d : ℝ) : ℂ)).re =
        (2 ^ L : ℝ) * ∑ x : ZMod (2 ^ L), φ x * w x := by
      have : (((2 ^ L : ℕ) : ℂ) * ∑ d : ZMod (2 ^ L), ((φ d * w d : ℝ) : ℂ)) =
          (((2 ^ L : ℝ) * ∑ x : ZMod (2 ^ L), φ x * w x : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]; congr 2; exact Nat.cast_pow 2 L
      rw [this, Complex.ofReal_re]
    have hsplit0 : (∑ ξ : ZMod (2 ^ L), dftZMod L φ ξ * star (dftZMod L w ξ)).re =
        (Q : ℝ) + ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), (dftZMod L φ ξ * star (dftZMod L w ξ)).re := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod (2 ^ L))), Complex.add_re, Complex.re_sum]
      congr 1; rw [hdft_φ0, hdft_w0, star_one, mul_one]; simp
    have hdiff_eq : (2 ^ L : ℝ) * (∑ x : ZMod (2 ^ L), φ x * w x) - (Q : ℝ) =
        ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), (dftZMod L φ ξ * star (dftZMod L w ξ)).re := by
      linarith [hlhs_re, hnorm, hsplit0]
    rw [hdiff_eq]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ξ _ =>
      (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star]))
  have hnorm_φ : ∀ ξ : ZMod (2 ^ L), ‖dftZMod L φ ξ‖ = ‖dftZMod L (smoothBox L Q H) ξ‖ := fun ξ => by
    rw [hdft_φ ξ, norm_mul, norm_eZMod, one_mul]
  have hφ_le_Q : ∀ ξ : ZMod (2 ^ L), ‖dftZMod L φ ξ‖ ≤ (Q : ℝ) := fun ξ => by
    rw [hnorm_φ ξ]; unfold dftZMod
    calc _ ≤ ∑ x : ZMod (2 ^ L), ‖(smoothBox L Q H x : ℂ) * eZMod L (ξ * x)‖ := norm_sum_le _ _
      _ = ∑ x : ZMod (2 ^ L), smoothBox L Q H x := Finset.sum_congr rfl fun x _ => by
          rw [norm_mul, norm_eZMod, mul_one, Complex.norm_of_nonneg (smoothBox_nonneg L Q H x)]
      _ = (Q : ℝ) := sum_smoothBox hQL hH1 hHL
  let S_low := (Finset.univ.erase (0 : ZMod (2 ^ L))).filter (fun ξ => circDist L ξ < R)
  let S_hi := (Finset.univ.erase (0 : ZMod (2 ^ L))).filter (fun ξ => R ≤ circDist L ξ)
  let S_good := S_low.filter (fun ξ => ξ ∉ E); let S_bad := S_low.filter (fun ξ => ξ ∈ E)
  have hsplit : ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖ =
      ((∑ ξ ∈ S_good, ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖) +
       (∑ ξ ∈ S_bad, ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖)) +
      (∑ ξ ∈ S_hi, ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖) := by
    have hhi_eq : (Finset.univ.erase (0 : ZMod (2 ^ L))).filter (fun ξ => ¬ circDist L ξ < R) = S_hi := by
      ext ξ; simp [S_hi, not_lt]
    have hbad_eq : S_low.filter (fun ξ => ¬ ξ ∉ E) = S_bad := by
      ext ξ; simp [S_bad]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase 0) (fun ξ => circDist L ξ < R),
      ← Finset.sum_filter_add_sum_filter_not S_low (fun ξ => ξ ∉ E), hhi_eq, hbad_eq]
  have hSlow_card : S_low.card ≤ 2 * R := by
    have hsub : S_low ⊆ (Finset.range R).biUnion (fun d =>
        ({(d : ZMod (2 ^ L)), -(d : ZMod (2 ^ L))} : Finset (ZMod (2 ^ L)))) := fun ξ hξ => by
      have hf := Finset.mem_filter.mp hξ
      exact Finset.mem_biUnion.mpr ⟨circDist L ξ, Finset.mem_range.mpr hf.2,
        circDist_mem_pair hL1 (Finset.mem_erase.mp hf.1).1 (lt_of_lt_of_le hf.2 hRL)⟩
    calc S_low.card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ d ∈ Finset.range R, ({(d : ZMod (2 ^ L)), -(d : ZMod (2 ^ L))} : Finset (ZMod (2 ^ L))).card := Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ Finset.range R, (2 : ℕ) := Finset.sum_le_sum fun _ _ => Finset.card_le_two
      _ = 2 * R := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  have hgood_sum : ∑ ξ ∈ S_good, ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖ ≤ 2 * (Q : ℝ) * (R : ℝ) * ε := calc
    _ ≤ ∑ _ξ ∈ S_good, (Q : ℝ) * ε := Finset.sum_le_sum fun ξ hξ => by
        have h1 := Finset.mem_filter.mp hξ; have h2 := Finset.mem_filter.mp h1.1
        exact mul_le_mul (hφ_le_Q ξ) (hlow ξ h1.2 (Finset.mem_erase.mp h2.1).1 h2.2) (norm_nonneg _) (Nat.cast_nonneg Q)
    _ = (S_good.card : ℝ) * ((Q : ℝ) * ε) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (R : ℝ)) * ((Q : ℝ) * ε) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.card_filter_le _ _).trans hSlow_card) (by positivity)
    _ = 2 * (Q : ℝ) * (R : ℝ) * ε := by ring
  have hnorm_roll : ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 →
      (1 / (2 ^ L : ℝ)) * ‖dftZMod L φ ξ‖ ≤ (2 ^ L : ℝ) / (4 * (H : ℝ) * (circDist L ξ : ℝ) ^ 2) := fun ξ hne => by
    rcases eq_or_lt_of_le (Nat.zero_le Q) with hQ0 | hQ1
    · rw [← hQ0] at hφ_le_Q
      have hz : ‖dftZMod L φ ξ‖ = 0 := le_antisymm (by simpa using hφ_le_Q ξ) (norm_nonneg _)
      rw [hz, mul_zero]; positivity
    · rw [hnorm_φ ξ]; exact smoothBox_norm_div_two_pow_le_inv_circDist_sq hQ1 hH1 hQL hHL hne
  have hbad_div : (∑ ξ ∈ S_bad, ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖) / (2 ^ L : ℝ) ≤
      (E.card : ℝ) * ((2 ^ L : ℝ) / (4 * (H : ℝ) * D_E ^ 2)) := by
    rw [Finset.sum_div]
    calc _ ≤ ∑ _ξ ∈ S_bad, (2 ^ L : ℝ) / (4 * (H : ℝ) * D_E ^ 2) := Finset.sum_le_sum fun ξ hξ => by
          have h1 := Finset.mem_filter.mp hξ; have h2 := Finset.mem_filter.mp h1.1
          have hmul : (‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖) / (2 ^ L : ℝ) ≤ (1 / (2 ^ L : ℝ)) * ‖dftZMod L φ ξ‖ := by
            calc (‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖) / (2 ^ L : ℝ)
                ≤ (‖dftZMod L φ ξ‖ * 1) / (2 ^ L : ℝ) :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hdft_w_le1 ξ) (norm_nonneg _)) h2L_pos.le
              _ = (1 / (2 ^ L : ℝ)) * ‖dftZMod L φ ξ‖ := by ring
          have hD : D_E ^ 2 ≤ (circDist L ξ : ℝ) ^ 2 := pow_le_pow_left₀ hDE_pos.le (hE_dist ξ h1.2) 2
          exact hmul.trans ((hnorm_roll ξ (Finset.mem_erase.mp h2.1).1).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hD (by positivity))))
      _ = (S_bad.card : ℝ) * ((2 ^ L : ℝ) / (4 * (H : ℝ) * D_E ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2) (by positivity)
  have hhi_sum : ∑ ξ ∈ S_hi, ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖ ≤ (2 ^ L : ℝ) ^ 2 / ((H : ℝ) * (R : ℝ)) := by
    let g : ℕ → ℝ := fun d => (2 ^ L : ℝ) ^ 2 / (4 * (H : ℝ) * (d : ℝ) ^ 2)
    have h2L_half : 2 * 2 ^ (L - 1) = 2 ^ L := by
      conv_rhs => rw [← Nat.sub_add_cancel hL1, pow_add, pow_one, mul_comm]
    have hterm_le : ∀ ξ ∈ S_hi, ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖ ≤ g (circDist L ξ) := fun ξ hξ => by
      have hsm := hnorm_roll ξ (Finset.mem_erase.mp (Finset.mem_filter.mp hξ).1).1
      have h1 : ‖dftZMod L φ ξ‖ ≤ g (circDist L ξ) := by
        have hmul := mul_le_mul_of_nonneg_left hsm h2L_pos.le
        rw [← mul_assoc, mul_one_div_cancel h2L_pos.ne', one_mul] at hmul
        exact hmul.trans_eq (by dsimp [g]; ring)
      exact (mul_le_of_le_one_right (norm_nonneg _) (hdft_w_le1 ξ)).trans h1
    have hfib : ∑ ξ ∈ S_hi, g (circDist L ξ) =
        ∑ d ∈ Finset.Icc R (2 ^ (L - 1)), ∑ ξ ∈ S_hi.filter (fun ξ => circDist L ξ = d), g (circDist L ξ) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext ξ; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
        constructor
        · intro hξ; have hne := (Finset.mem_erase.mp (Finset.mem_filter.mp hξ).1).1
          have : (-ξ).val = 2 ^ L - ξ.val := by have := ZMod.neg_val ξ; simp only [hne, ↓reduceIte] at this; exact this
          exact ⟨circDist L ξ, ⟨(Finset.mem_filter.mp hξ).2, by unfold circDist; omega⟩, hξ, rfl⟩
        · rintro ⟨d, _, hξ, _⟩; exact hξ
      · intro d₁ _ d₂ _ hne s hs₁ hs₂ x hx
        exact absurd ((Finset.mem_filter.mp (hs₁ hx)).2.symm.trans (Finset.mem_filter.mp (hs₂ hx)).2) hne
    have hfib_le : ∑ ξ ∈ S_hi, g (circDist L ξ) ≤ ∑ d ∈ Finset.Icc R (2 ^ (L - 1)), 2 * g d := by
      rw [hfib]; refine Finset.sum_le_sum fun d hd => ?_
      have hsub : S_hi.filter (fun ξ => circDist L ξ = d) ⊆
          ({(d : ZMod (2 ^ L)), -(d : ZMod (2 ^ L))} : Finset (ZMod (2 ^ L))) := fun ξ hξ => by
        have hm := Finset.mem_filter.mp hξ; have hd_lt : d < 2 ^ L := by have := (Finset.mem_Icc.mp hd).2; omega
        simpa [hm.2] using circDist_mem_pair hL1 (Finset.mem_erase.mp (Finset.mem_filter.mp hm.1).1).1 (hm.2.symm ▸ hd_lt)
      calc ∑ ξ ∈ S_hi.filter (fun ξ => circDist L ξ = d), g (circDist L ξ)
          = ∑ _ξ ∈ S_hi.filter (fun ξ => circDist L ξ = d), g d :=
            Finset.sum_congr rfl fun ξ hξ => by rw [(Finset.mem_filter.mp hξ).2]
        _ = ((S_hi.filter (fun ξ => circDist L ξ = d)).card : ℝ) * g d := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * g d := mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_le_two) (by dsimp [g]; positivity)
    calc _ ≤ ∑ ξ ∈ S_hi, g (circDist L ξ) := Finset.sum_le_sum hterm_le
      _ ≤ ∑ d ∈ Finset.Icc R (2 ^ (L - 1)), 2 * g d := hfib_le
      _ = ((2 ^ L : ℝ) ^ 2 / (2 * (H : ℝ))) * ∑ d ∈ Finset.Icc R (2 ^ (L - 1)), (1 : ℝ) / (d : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by dsimp [g]; ring
      _ ≤ ((2 ^ L : ℝ) ^ 2 / (2 * (H : ℝ))) * (2 / (R : ℝ)) :=
          mul_le_mul_of_nonneg_left (inv_sq_sum_Ioc_le hR) (by positivity)
      _ = (2 ^ L : ℝ) ^ 2 / ((H : ℝ) * (R : ℝ)) := by ring
  have hdiv := div_le_div_of_nonneg_right (hre_sub.trans (hsplit ▸ add_le_add (add_le_add hgood_sum le_rfl) hhi_sum)) h2L_pos.le
  have hdiv_lhs : |(2 ^ L : ℝ) * (∑ x : ZMod (2 ^ L), φ x * w x) - (Q : ℝ)| / (2 ^ L : ℝ) =
      |∑ x : ZMod (2 ^ L), φ x * w x - (Q : ℝ) / (2 ^ L : ℝ)| := by
    rw [← abs_of_pos h2L_pos, ← abs_div, abs_of_pos h2L_pos]; congr 1; field_simp [h2L_pos.ne']
  rw [hdiv_lhs] at hdiv
  calc _ ≤ (2 * (Q : ℝ) * (R : ℝ) * ε + ∑ ξ ∈ S_bad, ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖ +
          (2 ^ L : ℝ) ^ 2 / ((H : ℝ) * (R : ℝ))) / (2 ^ L : ℝ) := hdiv
    _ = 2 * (Q : ℝ) / (2 ^ L : ℝ) * (R : ℝ) * ε + (∑ ξ ∈ S_bad, ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖) / (2 ^ L : ℝ) +
          (2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ)) := by field_simp [h2L_pos.ne']
    _ ≤ _ := by linarith

end CollatzAnalytic.DisjointSubFiberFactorisationAndMomentBridgeBase

-- APAF Bioinformatics | DisjointSubFiberFactorisationAndMomentBridgeBase.lean | Approved | 2026-12-14
