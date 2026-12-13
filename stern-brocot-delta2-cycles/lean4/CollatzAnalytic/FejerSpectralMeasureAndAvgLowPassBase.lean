/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.FejerShortIntervalCore
import CollatzAnalytic.FejerCellLowPassCore
import CollatzAnalytic.ThreeBlockSwapFourierCore
import CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore

/-!
# Normalised Fejér Spectral Measure `muFejer` & Frequency-Averaged Low-Pass Base (`Track 51A` Part 1)

Replaces pointwise supremum low-pass envelopes inside Fejér's dyadic short-interval inequality
and `cellTV` bounds by exact spectral averages over the probability measure
`muFejer L Q ξ := ‖dftZMod L (boxInd L Q) ξ‖^2 / (Q * 2^L)` on `ZMod (2 ^ L)`:

1. `muFejer_nonneg`, `muFejer_eq_norm_dft_fejerTriangle`, `sum_muFejer_eq_one`,
   `muFejer_zero_eq`, `muFejer_le_q_div_two_pow`, `muFejer_tail_sum_le`.
2. `fejerTriangle_short_interval_freq_avg_bound` and `muFejer_weighted_l1_le_l2_root`.
3. `ballot_dyadic_short_interval_le_fejer_swap3Avg` (`L¹` & `L²`-root bounds).
4. `smoothBox_dft_norm_eq_sqrt_muFejer_prod` and `ballot_cellTV_le_fejer_freq_sum`.
-/

namespace CollatzAnalytic.FejerSpectralMeasureAndAvgLowPassBase

open scoped BigOperators
open Real
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore
open CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.FejerShortIntervalCore
open CollatzAnalytic.FejerCellLowPassCore
open CollatzAnalytic.SwapHypercubeCore
open CollatzAnalytic.ThreeBlockSwapHypercubeCore
open CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore

private instance instNeZeroTwoPowFSMA (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. Normalised Spectral Probability Measure `muFejer` -/

/-- Normalised Fejér spectral probability measure on `ZMod (2 ^ L)` for box `[0, Q)`. -/
noncomputable def muFejer (L Q : ℕ) (ξ : ZMod (2 ^ L)) : ℝ :=
  ‖dftZMod L (boxInd L Q) ξ‖ ^ 2 / ((Q : ℝ) * (2 ^ L : ℝ))

lemma muFejer_nonneg (L Q : ℕ) (ξ : ZMod (2 ^ L)) : 0 ≤ muFejer L Q ξ := by
  unfold muFejer; positivity

lemma muFejer_eq_norm_dft_fejerTriangle {L Q : ℕ} (hQ : 1 ≤ Q) (ξ : ZMod (2 ^ L)) :
    muFejer L Q ξ = ‖dftZMod L (fejerTriangle L Q) ξ‖ / (2 ^ L : ℝ) := by
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  rw [dftZMod_fejerTriangle_eq L Q ξ, Complex.norm_of_nonneg (by positivity)]
  unfold muFejer; ring

lemma sum_muFejer_eq_one {L Q : ℕ} (hQ : 1 ≤ Q) (hQL : Q ≤ 2 ^ L) :
    ∑ ξ : ZMod (2 ^ L), muFejer L Q ξ = 1 := by
  simp_rw [muFejer_eq_norm_dft_fejerTriangle hQ, ← Finset.sum_div, div_eq_mul_inv, mul_comm _ ((2 ^ L : ℝ)⁻¹)]
  simpa [one_div] using fejerTriangle_fourier_l1_eq_one hQ hQL

private lemma card_boxInd_fsma {L Q : ℕ} (hQL : Q ≤ 2 ^ L) :
    ∑ x : ZMod (2 ^ L), boxInd L Q x = (Q : ℝ) := by
  unfold boxInd
  have heq : Finset.univ.filter (fun u : ZMod (2 ^ L) => u.val < Q) =
      (Finset.range Q).image (fun k : ℕ => (k : ZMod (2 ^ L))) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hu; exact ⟨u.val, hu, ZMod.natCast_zmod_val u⟩
    · rintro ⟨k, hk, rfl⟩; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hk hQL)]; exact hk
  have hcard : (Finset.univ.filter (fun u : ZMod (2 ^ L) => u.val < Q)).card = Q := by
    rw [heq, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb h
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp ha) hQL),
      Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hb) hQL)] at hv
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]

lemma muFejer_zero_eq {L Q : ℕ} (hQ : 1 ≤ Q) (hQL : Q ≤ 2 ^ L) :
    muFejer L Q 0 = (Q : ℝ) / (2 ^ L : ℝ) := by
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hdft0 : dftZMod L (boxInd L Q) 0 = (Q : ℂ) := by
    unfold dftZMod
    simp only [zero_mul, eZMod_zero, mul_one]
    rw [← Complex.ofReal_sum, card_boxInd_fsma hQL, Complex.ofReal_natCast]
  unfold muFejer
  rw [hdft0, Complex.norm_natCast]
  field_simp [hQ_pos.ne']

lemma muFejer_le_q_div_two_pow {L Q : ℕ} (hQ : 1 ≤ Q) (hQL : Q ≤ 2 ^ L) (ξ : ZMod (2 ^ L)) :
    muFejer L Q ξ ≤ (Q : ℝ) / (2 ^ L : ℝ) := by
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hnorm : ‖dftZMod L (boxInd L Q) ξ‖ ≤ (Q : ℝ) := by
    unfold dftZMod
    calc ‖∑ x : ZMod (2 ^ L), (boxInd L Q x : ℂ) * eZMod L (ξ * x)‖
        ≤ ∑ x : ZMod (2 ^ L), ‖(boxInd L Q x : ℂ) * eZMod L (ξ * x)‖ := norm_sum_le _ _
      _ = ∑ x : ZMod (2 ^ L), boxInd L Q x := Finset.sum_congr rfl fun x _ => by
          rw [norm_mul, norm_eZMod, mul_one, Complex.norm_of_nonneg (by unfold boxInd; split_ifs <;> norm_num)]
      _ = (Q : ℝ) := card_boxInd_fsma hQL
  unfold muFejer
  calc ‖dftZMod L (boxInd L Q) ξ‖ ^ 2 / ((Q : ℝ) * (2 ^ L : ℝ))
      ≤ (Q : ℝ) ^ 2 / ((Q : ℝ) * (2 ^ L : ℝ)) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by positivity)
    _ = (Q : ℝ) / (2 ^ L : ℝ) := by field_simp [hQ_pos.ne']

private lemma circDist_le_half_two_pow {L : ℕ} (hL1 : 1 ≤ L) {ξ : ZMod (2 ^ L)} (hξ : ξ ≠ 0) :
    circDist L ξ ≤ 2 ^ (L - 1) := by
  have hneg_val : (-ξ).val = 2 ^ L - ξ.val := by
    have := ZMod.neg_val ξ
    simp only [hξ, ↓reduceIte] at this
    exact this
  have h2L_half : 2 * 2 ^ (L - 1) = 2 ^ L := by
    conv_rhs => rw [← Nat.sub_add_cancel hL1, pow_add, pow_one, mul_comm]
  unfold circDist; omega

private lemma circDist_fiber_card_le_two {L d : ℕ} (hL1 : 1 ≤ L) (hd : d ≤ 2 ^ (L - 1))
    (S : Finset (ZMod (2 ^ L))) (hS : ∀ ξ ∈ S, ξ ≠ 0 ∧ circDist L ξ = d) :
    S.card ≤ 2 := by
  have h2L_half : 2 * 2 ^ (L - 1) = 2 ^ L := by
    conv_rhs => rw [← Nat.sub_add_cancel hL1, pow_add, pow_one, mul_comm]
  have hpos_half : 0 < 2 ^ (L - 1) := pow_pos (by decide) (L - 1)
  have hd_lt : d < 2 ^ L := by omega
  have hsub : S ⊆ ({(d : ZMod (2 ^ L)), (-(d : ZMod (2 ^ L)))} : Finset (ZMod (2 ^ L))) := by
    intro ξ hξ
    rcases hS ξ hξ with ⟨hne, hcd⟩
    have hneg_val : (-ξ).val = 2 ^ L - ξ.val := by
      have := ZMod.neg_val ξ
      simp only [hne, ↓reduceIte] at this
      exact this
    have hcd_eq : min ξ.val (-ξ).val = d := by unfold circDist at hcd; rwa [← hneg_val] at hcd
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases min_cases ξ.val (-ξ).val with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · left; apply ZMod.val_injective; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd_lt, ← hcd_eq, hmin]
    · right; rw [← neg_eq_iff_eq_neg]; apply ZMod.val_injective
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd_lt, ← hcd_eq, hmin]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

lemma muFejer_tail_sum_le {L Q R : ℕ} (hQ : 1 ≤ Q) (hQL : Q ≤ 2 ^ L) (hR : 2 ≤ R)
    (hRL : R ≤ 2 ^ L) :
    ∑ ξ ∈ (Finset.univ.erase (0 : ZMod (2 ^ L))).filter (fun ξ => R ≤ circDist L ξ), muFejer L Q ξ ≤
      (2 ^ L : ℝ) / ((Q : ℝ) * (R : ℝ)) := by
  have hL1 : 1 ≤ L := by
    cases L with
    | zero => simp at hRL; omega
    | succ k => exact Nat.succ_pos k
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have h2L_pos : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
  let S_hi := (Finset.univ.erase (0 : ZMod (2 ^ L))).filter (fun ξ => R ≤ circDist L ξ)
  let F : ZMod (2 ^ L) → ℝ := fun ξ => (2 ^ L : ℝ) / (4 * (Q : ℝ) * (circDist L ξ : ℝ) ^ 2)
  let g : ℕ → ℝ := fun d => (2 ^ L : ℝ) / (4 * (Q : ℝ) * (d : ℝ) ^ 2)
  have hterm_le : ∀ ξ ∈ S_hi, muFejer L Q ξ ≤ F ξ := fun ξ hξ => by
    have hne : ξ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hξ).1).1
    have hbox := norm_dftZMod_boxInd_le hQL hne
    have hsq : ‖dftZMod L (boxInd L Q) ξ‖ ^ 2 ≤ ((2 ^ L : ℝ) / (2 * (circDist L ξ : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbox 2
    calc muFejer L Q ξ
        = ‖dftZMod L (boxInd L Q) ξ‖ ^ 2 / ((Q : ℝ) * (2 ^ L : ℝ)) := rfl
      _ ≤ ((2 ^ L : ℝ) / (2 * (circDist L ξ : ℝ))) ^ 2 / ((Q : ℝ) * (2 ^ L : ℝ)) :=
          div_le_div_of_nonneg_right hsq (by positivity)
      _ = F ξ := by dsimp [F]; field_simp [h2L_pos.ne', hQ_pos.ne']; norm_num
  have hfib : ∑ ξ ∈ S_hi, F ξ = ∑ d ∈ Finset.Icc R (2 ^ (L - 1)),
      ∑ ξ ∈ S_hi.filter (fun ξ => circDist L ξ = d), F ξ := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext ξ; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
      constructor
      · intro hξ
        have hne : ξ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hξ).1).1
        exact ⟨circDist L ξ, ⟨(Finset.mem_filter.mp hξ).2, circDist_le_half_two_pow hL1 hne⟩, hξ, rfl⟩
      · rintro ⟨d, _, hξ, _⟩; exact hξ
    · intro d₁ _ d₂ _ hne s hs₁ hs₂ x hx
      exact absurd ((Finset.mem_filter.mp (hs₁ hx)).2.symm.trans (Finset.mem_filter.mp (hs₂ hx)).2) hne
  have hsum_bd : ∑ d ∈ Finset.Icc R (2 ^ (L - 1)),
      ∑ ξ ∈ S_hi.filter (fun ξ => circDist L ξ = d), F ξ ≤
      ∑ d ∈ Finset.Icc R (2 ^ (L - 1)), 2 * g d := by
    refine Finset.sum_le_sum fun d hd => ?_
    have hconst : ∑ ξ ∈ S_hi.filter (fun ξ => circDist L ξ = d), F ξ =
        ((S_hi.filter (fun ξ => circDist L ξ = d)).card : ℝ) * g d := by
      calc ∑ ξ ∈ S_hi.filter (fun ξ => circDist L ξ = d), F ξ
          = ∑ _ξ ∈ S_hi.filter (fun ξ => circDist L ξ = d), g d :=
            Finset.sum_congr rfl fun ξ hξ => by dsimp [F, g]; rw [(Finset.mem_filter.mp hξ).2]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hcard := circDist_fiber_card_le_two hL1 (Finset.mem_Icc.mp hd).2
      (S_hi.filter (fun ξ => circDist L ξ = d)) fun ξ hξ => by
        have hm := Finset.mem_filter.mp hξ
        exact ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hm.1).1).1, hm.2⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by dsimp [g]; positivity)
  have hrewrite : ∑ d ∈ Finset.Icc R (2 ^ (L - 1)), 2 * g d =
      ((2 ^ L : ℝ) / (2 * (Q : ℝ))) * ∑ d ∈ Finset.Icc R (2 ^ (L - 1)), (1 : ℝ) / (d : ℝ) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_; dsimp [g]; ring
  calc ∑ ξ ∈ S_hi, muFejer L Q ξ ≤ ∑ ξ ∈ S_hi, F ξ := Finset.sum_le_sum hterm_le
    _ = _ := hfib
    _ ≤ ∑ d ∈ Finset.Icc R (2 ^ (L - 1)), 2 * g d := hsum_bd
    _ = ((2 ^ L : ℝ) / (2 * (Q : ℝ))) * ∑ d ∈ Finset.Icc R (2 ^ (L - 1)), (1 : ℝ) / (d : ℝ) ^ 2 := hrewrite
    _ ≤ ((2 ^ L : ℝ) / (2 * (Q : ℝ))) * (2 / (R : ℝ)) :=
        mul_le_mul_of_nonneg_left (inv_sq_sum_Ioc_le hR) (by positivity)
    _ = (2 ^ L : ℝ) / ((Q : ℝ) * (R : ℝ)) := by ring

/-! ## 2. Frequency-Averaged Dyadic Short-Interval & `L²` Spectral Inequalities -/

lemma fejerTriangle_short_interval_freq_avg_bound {K M R : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hR : 2 ≤ R)
    (w : ZMod (2 ^ (K + M)) → ℝ) (hw : IsProbWeight (K + M) w) :
    let L := K + M
    let Q := 2 ^ K
    let S_low := (Finset.univ.erase (0 : ZMod (2 ^ L))).filter (fun ξ => circDist L ξ < R)
    ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => Q ≤ x.val ∧ x.val < 2 ^ (K + 1)), w x ≤
      2 * (1 / (2 ^ M : ℝ) +
        (∑ ξ ∈ S_low, muFejer L Q ξ * ‖dftZMod L w ξ‖) + (2 ^ M : ℝ) / (R : ℝ)) := by
  intro L Q S_low
  have hQ : 1 ≤ Q := Nat.one_le_pow K 2 (by decide)
  have hQL : Q ≤ 2 ^ L := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have h2L_pos : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
  let x₀ : ZMod (2 ^ L) := ((2 ^ K + 2 ^ (K - 1) : ℕ) : ZMod (2 ^ L))
  let φ : ZMod (2 ^ L) → ℝ := fun x => fejerTriangle L Q (x - x₀)
  have hbox_le :
      ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => Q ≤ x.val ∧ x.val < 2 ^ (K + 1)), w x ≤
        2 * ∑ x : ZMod (2 ^ L), φ x * w x := by
    calc ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => Q ≤ x.val ∧ x.val < 2 ^ (K + 1)), w x
        ≤ ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => Q ≤ x.val ∧ x.val < 2 ^ (K + 1)), 2 * (φ x * w x) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hmem := (Finset.mem_filter.mp hx).2
          have hhalf : (1 / 2 : ℝ) ≤ φ x := fejerTriangle_ge_half_on_dyadic hK hM x hmem.1 hmem.2
          have hwx : 0 ≤ w x := hw.1 x
          nlinarith
      _ = 2 * ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => Q ≤ x.val ∧ x.val < 2 ^ (K + 1)), φ x * w x := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * ∑ x : ZMod (2 ^ L), φ x * w x := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun x => ?_) (by norm_num)
          exact mul_nonneg (fejerTriangle_nonneg L Q _) (hw.1 x)
  have hdft_φ : ∀ ξ : ZMod (2 ^ L), dftZMod L φ ξ = eZMod L (ξ * x₀) * dftZMod L (fejerTriangle L Q) ξ := by
    intro ξ; unfold φ dftZMod; rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight x₀ : ZMod (2 ^ L) ≃ ZMod (2 ^ L)) _ _ fun y => ?_
    have he' : eZMod L (ξ * y) = eZMod L (ξ * x₀) * eZMod L (ξ * (y - x₀)) := by
      rw [← eZMod_add]; congr 1; ring
    change (fejerTriangle L Q (y - x₀) : ℂ) * eZMod L (ξ * y) =
      eZMod L (ξ * x₀) * ((fejerTriangle L Q (y - x₀) : ℂ) * eZMod L (ξ * (y - x₀)))
    rw [he']; ring
  have hdft_φ0 : dftZMod L φ 0 = (Q : ℂ) := by
    rw [hdft_φ 0, zero_mul, eZMod_zero, one_mul, dftZMod_fejerTriangle_eq L Q 0]
    have hdftb0 : dftZMod L (boxInd L Q) 0 = (Q : ℂ) := by
      unfold dftZMod; simp only [zero_mul, eZMod_zero, mul_one]
      rw [← Complex.ofReal_sum, card_boxInd_fsma hQL, Complex.ofReal_natCast]
    rw [hdftb0, Complex.norm_natCast, show (Q : ℝ) ^ 2 / (Q : ℝ) = (Q : ℝ) by field_simp [hQ_pos.ne']]
    exact Complex.ofReal_natCast Q
  have hdft_w0 : dftZMod L w 0 = 1 := by
    unfold dftZMod; simp only [zero_mul, eZMod_zero, mul_one]
    rw [← Complex.ofReal_sum, hw.2, Complex.ofReal_one]
  have hdft_w_le_1 : ∀ ξ : ZMod (2 ^ L), ‖dftZMod L w ξ‖ ≤ 1 := by
    intro ξ; unfold dftZMod
    calc ‖∑ x : ZMod (2 ^ L), (w x : ℂ) * eZMod L (ξ * x)‖
        ≤ ∑ x : ZMod (2 ^ L), ‖(w x : ℂ) * eZMod L (ξ * x)‖ := norm_sum_le _ _
      _ = ∑ x : ZMod (2 ^ L), w x := Finset.sum_congr rfl fun x _ => by
          rw [norm_mul, norm_eZMod, mul_one, Complex.norm_of_nonneg (hw.1 x)]
      _ = 1 := hw.2
  have hpars := dftZMod_parseval_inner L φ w
  have hre_sum : ∑ x : ZMod (2 ^ L), φ x * w x ≤
      (Q : ℝ) / (2 ^ L : ℝ) +
        ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), muFejer L Q ξ * ‖dftZMod L w ξ‖ := by
    have hnorm := congrArg Complex.re hpars
    have hlhs_re : (((2 ^ L : ℕ) : ℂ) * ∑ d : ZMod (2 ^ L), ((φ d * w d : ℝ) : ℂ)).re =
        (2 ^ L : ℝ) * ∑ x : ZMod (2 ^ L), φ x * w x := by
      have : (((2 ^ L : ℕ) : ℂ) * ∑ d : ZMod (2 ^ L), ((φ d * w d : ℝ) : ℂ)) =
          ((((2 ^ L : ℝ) * ∑ x : ZMod (2 ^ L), φ x * w x : ℝ) : ℂ)) := by
        rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast (2 ^ L), ← Complex.ofReal_mul]
        congr 2; exact Nat.cast_pow 2 L
      rw [this, Complex.ofReal_re]
    have hrhs_re : (∑ ξ : ZMod (2 ^ L), dftZMod L φ ξ * star (dftZMod L w ξ)).re ≤
        (Q : ℝ) + ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod (2 ^ L))), Complex.add_re, Complex.re_sum]
      have h0_term : (dftZMod L φ 0 * star (dftZMod L w 0)).re = (Q : ℝ) := by
        rw [hdft_φ0, hdft_w0, star_one, mul_one]; simp
      rw [h0_term]
      refine add_le_add le_rfl (Finset.sum_le_sum fun ξ _ => ?_)
      exact (Complex.re_le_norm _).trans (by rw [norm_mul, norm_star])
    have hmul_le : (2 ^ L : ℝ) * ∑ x : ZMod (2 ^ L), φ x * w x ≤
        (Q : ℝ) + ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖ := by
      linarith [hlhs_re, hnorm, hrhs_re]
    have hdiv := div_le_div_of_nonneg_right hmul_le h2L_pos.le
    calc ∑ x : ZMod (2 ^ L), φ x * w x
        = ((2 ^ L : ℝ) * ∑ x : ZMod (2 ^ L), φ x * w x) / (2 ^ L : ℝ) := by field_simp [h2L_pos.ne']
      _ ≤ ((Q : ℝ) + ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), ‖dftZMod L φ ξ‖ * ‖dftZMod L w ξ‖) / (2 ^ L : ℝ) := hdiv
      _ = (Q : ℝ) / (2 ^ L : ℝ) +
            ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), muFejer L Q ξ * ‖dftZMod L w ξ‖ := by
          rw [add_div, Finset.sum_div]; congr 1
          refine Finset.sum_congr rfl fun ξ _ => ?_
          rw [hdft_φ ξ, norm_mul, norm_eZMod, one_mul, muFejer_eq_norm_dft_fejerTriangle hQ ξ]
          ring
  let S_hi := (Finset.univ.erase (0 : ZMod (2 ^ L))).filter (fun ξ => R ≤ circDist L ξ)
  have hsplit : ∑ ξ ∈ Finset.univ.erase (0 : ZMod (2 ^ L)), muFejer L Q ξ * ‖dftZMod L w ξ‖ =
      (∑ ξ ∈ S_low, muFejer L Q ξ * ‖dftZMod L w ξ‖) +
      (∑ ξ ∈ S_hi, muFejer L Q ξ * ‖dftZMod L w ξ‖) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase 0) (fun ξ => circDist L ξ < R)]
    dsimp [S_low, S_hi]; congr 2; ext ξ; simp [not_lt]
  have hhi_sum : ∑ ξ ∈ S_hi, muFejer L Q ξ * ‖dftZMod L w ξ‖ ≤ (2 ^ M : ℝ) / (R : ℝ) := by
    by_cases hRL : R ≤ 2 ^ L
    · calc ∑ ξ ∈ S_hi, muFejer L Q ξ * ‖dftZMod L w ξ‖
          ≤ ∑ ξ ∈ S_hi, muFejer L Q ξ * 1 :=
            Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left (hdft_w_le_1 ξ) (muFejer_nonneg L Q ξ)
        _ = ∑ ξ ∈ S_hi, muFejer L Q ξ := by simp
        _ ≤ (2 ^ L : ℝ) / ((Q : ℝ) * (R : ℝ)) := muFejer_tail_sum_le hQ hQL hR hRL
        _ = (2 ^ M : ℝ) / (R : ℝ) := by
            dsimp [L, Q]; rw [pow_add]; push_cast
            field_simp [hQ_pos.ne', (show (0 : ℝ) < (2 ^ K : ℝ) by positivity).ne']
    · have hS_empty : S_hi = ∅ := Finset.filter_eq_empty_iff.mpr fun ξ hξ => by
        have hne : ξ ≠ 0 := (Finset.mem_erase.mp hξ).1
        have hcd := circDist_le_half_two_pow (by omega : 1 ≤ L) hne
        have hhalf : 2 ^ (L - 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [hS_empty, Finset.sum_empty]; positivity
  have hQM : (Q : ℝ) / (2 ^ L : ℝ) = 1 / (2 ^ M : ℝ) := by
    dsimp [L, Q]; rw [pow_add]; push_cast
    field_simp [(show (0 : ℝ) < (2 ^ K : ℝ) by positivity).ne']
  rw [hsplit] at hre_sum
  linarith [hbox_le, hre_sum, hhi_sum, hQM]

lemma muFejer_weighted_l1_le_l2_root {L Q : ℕ} (hQ : 1 ≤ Q) (hQL : Q ≤ 2 ^ L)
    (S : Finset (ZMod (2 ^ L))) (f : ZMod (2 ^ L) → ℝ) :
    ∑ ξ ∈ S, muFejer L Q ξ * |f ξ| ≤ Real.sqrt (∑ ξ ∈ S, muFejer L Q ξ * (f ξ) ^ 2) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt S
    (fun ξ => Real.sqrt (muFejer L Q ξ))
    (fun ξ => Real.sqrt (muFejer L Q ξ) * |f ξ|)
  have hlhs : ∑ ξ ∈ S, Real.sqrt (muFejer L Q ξ) * (Real.sqrt (muFejer L Q ξ) * |f ξ|) =
      ∑ ξ ∈ S, muFejer L Q ξ * |f ξ| := by
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (muFejer_nonneg L Q ξ)]
  have hrhs1 : ∑ ξ ∈ S, (Real.sqrt (muFejer L Q ξ)) ^ 2 ≤ 1 := calc
    ∑ ξ ∈ S, (Real.sqrt (muFejer L Q ξ)) ^ 2
        = ∑ ξ ∈ S, muFejer L Q ξ :=
          Finset.sum_congr rfl fun ξ _ => Real.sq_sqrt (muFejer_nonneg L Q ξ)
    _ ≤ ∑ ξ : ZMod (2 ^ L), muFejer L Q ξ := Finset.sum_le_univ_sum_of_nonneg (muFejer_nonneg L Q)
    _ = 1 := sum_muFejer_eq_one hQ hQL
  have hrhs2 : ∑ ξ ∈ S, (Real.sqrt (muFejer L Q ξ) * |f ξ|) ^ 2 =
      ∑ ξ ∈ S, muFejer L Q ξ * (f ξ) ^ 2 := by
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [mul_pow, Real.sq_sqrt (muFejer_nonneg L Q ξ), sq_abs]
  rw [hlhs, hrhs2] at hcs
  exact hcs.trans (calc
    Real.sqrt (∑ ξ ∈ S, (Real.sqrt (muFejer L Q ξ)) ^ 2) * Real.sqrt (∑ ξ ∈ S, muFejer L Q ξ * f ξ ^ 2)
        ≤ Real.sqrt 1 * Real.sqrt (∑ ξ ∈ S, muFejer L Q ξ * f ξ ^ 2) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hrhs1) (Real.sqrt_nonneg _)
    _ = Real.sqrt (∑ ξ ∈ S, muFejer L Q ξ * f ξ ^ 2) := by rw [Real.sqrt_one, one_mul])

theorem ballot_dyadic_short_interval_le_fejer_swap3Avg {K M R : ℕ}
    (hK : 1 ≤ K) (hM : 1 ≤ M) (hR : 2 ≤ R) :
    let L := K + M
    let S_low := (Finset.univ.erase (0 : ZMod (2 ^ L))).filter (fun ξ => circDist L ξ < R)
    ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
        ballotProbH 1 1 L x ≤
      2 * (1 / (2 ^ M : ℝ) +
        (∑ ξ ∈ S_low, muFejer L (2 ^ K) ξ * swap3Avg L ξ) + (2 ^ M : ℝ) / (R : ℝ)) ∧
    ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
        ballotProbH 1 1 L x ≤
      2 * (1 / (2 ^ M : ℝ) +
        Real.sqrt (∑ ξ ∈ S_low, muFejer L (2 ^ K) ξ * (swap3Avg L ξ) ^ 2) + (2 ^ M : ℝ) / (R : ℝ)) := by
  intro L S_low
  have hpos := sum_ballotLiftIndH_one_pos L
  have hw := ballotProbH_isProbWeight hpos
  have hbase := fejerTriangle_short_interval_freq_avg_bound hK hM hR (ballotProbH 1 1 L) hw
  have hs3_nn : ∀ ξ : ZMod (2 ^ L), 0 ≤ swap3Avg L ξ := fun ξ =>
    (norm_nonneg _).trans (norm_dftZMod_ballotProbH_le_swap3Avg hpos ξ)
  have hl1 : ∑ ξ ∈ S_low, muFejer L (2 ^ K) ξ * ‖dftZMod L (ballotProbH 1 1 L) ξ‖ ≤
      ∑ ξ ∈ S_low, muFejer L (2 ^ K) ξ * swap3Avg L ξ :=
    Finset.sum_le_sum fun ξ _ =>
      mul_le_mul_of_nonneg_left (norm_dftZMod_ballotProbH_le_swap3Avg hpos ξ) (muFejer_nonneg L (2 ^ K) ξ)
  have hQ : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by decide)
  have hQL : 2 ^ K ≤ 2 ^ L := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hl2 : ∑ ξ ∈ S_low, muFejer L (2 ^ K) ξ * swap3Avg L ξ ≤
      Real.sqrt (∑ ξ ∈ S_low, muFejer L (2 ^ K) ξ * (swap3Avg L ξ) ^ 2) := by
    have hcs := muFejer_weighted_l1_le_l2_root hQ hQL S_low (swap3Avg L)
    refine le_trans (Finset.sum_le_sum fun ξ _ => ?_) hcs
    rw [abs_of_nonneg (hs3_nn ξ)]
  exact ⟨by linarith [hbase, hl1], by linarith [hbase, hl1, hl2]⟩

/-! ## 3. Frequency-Summed `smoothBox` & `cellTV` Envelope -/

lemma smoothBox_dft_norm_eq_sqrt_muFejer_prod {L Q H : ℕ} (hQ : 1 ≤ Q) (hH : 1 ≤ H)
    (ξ : ZMod (2 ^ L)) :
    (1 / (2 ^ L : ℝ)) * ‖dftZMod L (smoothBox L Q H) ξ‖ =
      Real.sqrt ((Q : ℝ) / (H : ℝ)) * Real.sqrt (muFejer L Q ξ) * Real.sqrt (muFejer L H ξ) := by
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have h2L_pos : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
  rw [dftZMod_smoothBox_eq L Q H ξ, norm_mul, norm_mul, Complex.norm_of_nonneg (by positivity)]
  have hsqQ : Real.sqrt (muFejer L Q ξ) = ‖dftZMod L (boxInd L Q) ξ‖ / Real.sqrt ((Q : ℝ) * (2 ^ L : ℝ)) := by
    unfold muFejer; rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hsqH : Real.sqrt (muFejer L H ξ) = ‖dftZMod L (boxInd L H) ξ‖ / Real.sqrt ((H : ℝ) * (2 ^ L : ℝ)) := by
    unfold muFejer; rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  rw [hsqQ, hsqH, Real.sqrt_div hQ_pos.le]
  have hmul_den : Real.sqrt (H : ℝ) * Real.sqrt ((Q : ℝ) * (2 ^ L : ℝ)) * Real.sqrt ((H : ℝ) * (2 ^ L : ℝ)) =
      (H : ℝ) * (2 ^ L : ℝ) * Real.sqrt (Q : ℝ) := by
    rw [Real.sqrt_mul hQ_pos.le, Real.sqrt_mul hH_pos.le]
    calc Real.sqrt (H : ℝ) * (Real.sqrt (Q : ℝ) * Real.sqrt (2 ^ L : ℝ)) * (Real.sqrt (H : ℝ) * Real.sqrt (2 ^ L : ℝ))
        = (Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ)) * (Real.sqrt (2 ^ L : ℝ) * Real.sqrt (2 ^ L : ℝ)) * Real.sqrt (Q : ℝ) := by ring
      _ = (H : ℝ) * (2 ^ L : ℝ) * Real.sqrt (Q : ℝ) := by
          rw [Real.mul_self_sqrt hH_pos.le, Real.mul_self_sqrt h2L_pos.le]
  have hne_Q : Real.sqrt (Q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hQ_pos).ne'
  have hne_H : Real.sqrt (H : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hH_pos).ne'
  have hne_Q2L : Real.sqrt ((Q : ℝ) * (2 ^ L : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hne_H2L : Real.sqrt ((H : ℝ) * (2 ^ L : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  calc (1 / (2 ^ L : ℝ)) * (1 / (H : ℝ) * ‖dftZMod L (boxInd L Q) ξ‖ * ‖dftZMod L (boxInd L H) ξ‖)
      = (‖dftZMod L (boxInd L Q) ξ‖ * ‖dftZMod L (boxInd L H) ξ‖ * Real.sqrt (Q : ℝ)) /
          ((H : ℝ) * (2 ^ L : ℝ) * Real.sqrt (Q : ℝ)) := by
          field_simp [h2L_pos.ne', hH_pos.ne', hne_Q]
    _ = (‖dftZMod L (boxInd L Q) ξ‖ * ‖dftZMod L (boxInd L H) ξ‖ * Real.sqrt (Q : ℝ)) /
          (Real.sqrt (H : ℝ) * Real.sqrt ((Q : ℝ) * (2 ^ L : ℝ)) * Real.sqrt ((H : ℝ) * (2 ^ L : ℝ))) := by
          rw [hmul_den]
    _ = Real.sqrt (Q : ℝ) / Real.sqrt (H : ℝ) *
          (‖dftZMod L (boxInd L Q) ξ‖ / Real.sqrt ((Q : ℝ) * (2 ^ L : ℝ))) *
          (‖dftZMod L (boxInd L H) ξ‖ / Real.sqrt ((H : ℝ) * (2 ^ L : ℝ))) := by
          field_simp [hne_H, hne_Q2L, hne_H2L]

theorem ballot_cellTV_le_fejer_freq_sum {a L H R : ℕ}
    (ha : 1 ≤ a) (hH1 : 1 ≤ H) (hR : 2 ≤ R) (hRL : R ≤ 2 ^ L)
    (hHL : H + (2 ^ L + 3 ^ a - 1) / 3 ^ a + 1 ≤ 2 ^ L) :
    let S_low := (Finset.univ.erase (0 : ZMod (2 ^ L))).filter (fun ξ => circDist L ξ < R)
    let M_low := S_low.sup' (by
      have hL1 : 1 ≤ L := by
        cases L with
        | zero => simp at hRL; omega
        | succ k => exact Nat.succ_pos k
      have : Fact (1 < 2 ^ L) := ⟨one_lt_pow₀ (by decide : 1 < 2) (by omega)⟩
      refine ⟨(1 : ZMod (2 ^ L)), Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩⟩
      · intro h1
        have hval := congrArg ZMod.val h1; rw [ZMod.val_one, ZMod.val_zero] at hval; omega
      · unfold circDist; rw [ZMod.val_one]; omega) (fun ξ => swap3Avg L ξ)
    cellTV a L (ballotProbH 1 1 L) ≤
      ((3 ^ a : ℝ) / 2) *
        (2 * (H : ℝ) / (2 ^ L : ℝ) + 1 / (2 ^ L : ℝ) + (2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) +
      (1 + (3 ^ a : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ)) * (R : ℝ) * M_low ∧
    M_low ≤ ∑ ξ ∈ S_low, swap3Avg L ξ := by
  intro S_low M_low
  have hpos := sum_ballotLiftIndH_one_pos L
  have hne_S : S_low.Nonempty := by
    have hL1 : 1 ≤ L := by
      cases L with
      | zero => simp at hRL; omega
      | succ k => exact Nat.succ_pos k
    have : Fact (1 < 2 ^ L) := ⟨one_lt_pow₀ (by decide : 1 < 2) (by omega)⟩
    refine ⟨(1 : ZMod (2 ^ L)), Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩⟩
    · intro h1; have hval := congrArg ZMod.val h1; rw [ZMod.val_one, ZMod.val_zero] at hval; omega
    · unfold circDist; rw [ZMod.val_one]; omega
  have hM_nn : 0 ≤ M_low := by
    rcases hne_S with ⟨ξ₀, hξ₀⟩
    exact le_trans ((norm_nonneg _).trans (norm_dftZMod_ballotProbH_le_swap3Avg hpos ξ₀))
      (Finset.le_sup' (fun ξ => swap3Avg L ξ) hξ₀)
  have hcell := cellTV_le_low_pass_fejer ha hH1 hR hRL hHL (ballotProbH 1 1 L)
    (ballotProbH_isProbWeight hpos) M_low hM_nn fun ξ hne hdist =>
      (norm_dftZMod_ballotProbH_le_swap3Avg hpos ξ).trans
        (Finset.le_sup' (fun ζ => swap3Avg L ζ) (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hdist⟩))
  have hM_le_sum : M_low ≤ ∑ ξ ∈ S_low, swap3Avg L ξ := by
    refine Finset.sup'_le hne_S (fun ξ => swap3Avg L ξ) fun ξ hξ => ?_
    exact Finset.single_le_sum (fun ζ _ => (norm_nonneg _).trans (norm_dftZMod_ballotProbH_le_swap3Avg hpos ζ)) hξ
  exact ⟨hcell, hM_le_sum⟩

lemma fejerTriangle_eq_zero_of_circDist_ge {L Q : ℕ} (hQL : Q ≤ 2 ^ L)
    {y : ZMod (2 ^ L)} (hy : Q ≤ circDist L y) :
    fejerTriangle L Q y = 0 := by
  unfold fejerTriangle
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ => ?_)
  unfold boxInd
  by_cases hu : u.val < Q
  · by_cases huy : (u - y).val < Q
    · exfalso
      have hy0 : y ≠ 0 := by
        rintro rfl
        have hcd0 : circDist L (0 : ZMod (2 ^ L)) = 0 := by unfold circDist; simp
        omega
      have hneg_val : (-y).val = 2 ^ L - y.val := by
        have := ZMod.neg_val y; simp only [hy0, ↓reduceIte] at this; exact this
      have hcd1 : circDist L y ≤ y.val := min_le_left _ _
      have hcd2 : circDist L y ≤ (-y).val := by unfold circDist; rw [← hneg_val]; exact min_le_right _ _
      by_cases hle : (u - y).val ≤ u.val
      · have hy_eq : y = ((u.val - (u - y).val : ℕ) : ZMod (2 ^ L)) := by
          rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
        have hy_val : y.val = u.val - (u - y).val := by
          conv_lhs => rw [hy_eq]
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        omega
      · have hle2 : u.val ≤ (u - y).val := le_of_not_ge hle
        have hny_eq : -y = (((u - y).val - u.val : ℕ) : ZMod (2 ^ L)) := by
          rw [Nat.cast_sub hle2, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
        have hny_val : (-y).val = (u - y).val - u.val := by
          conv_lhs => rw [hny_eq]
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        omega
    · simp [hu, huy]
  · simp [hu]

lemma circDist_two_pow_mul_odd_ge {L e : ℕ} (he : e < L) {u : ZMod (2 ^ L)}
    (hodd : u.val % 2 = 1) :
    2 ^ e ≤ circDist L ((2 : ZMod (2 ^ L)) ^ e * u) := by
  let uv : ℕ := u.val
  let w : ZMod (2 ^ L) := (2 : ZMod (2 ^ L)) ^ e * u
  have hLme_pos : 2 ≤ 2 ^ (L - e) :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  have hw_eq : w = ((2 ^ e * uv : ℕ) : ZMod (2 ^ L)) := by
    dsimp [w, uv]; push_cast; rw [ZMod.natCast_zmod_val]
  have hmod_eq : (2 ^ e * uv) % 2 ^ L = 2 ^ e * (uv % 2 ^ (L - e)) := by
    have h2L : 2 ^ L = 2 ^ e * 2 ^ (L - e) := by rw [← pow_add, Nat.add_sub_cancel' he.le]
    rw [h2L, Nat.mul_mod_mul_left]
  have hw_val : w.val = 2 ^ e * (uv % 2 ^ (L - e)) := by
    rw [hw_eq, ZMod.val_natCast, hmod_eq]
  have humod_odd : (uv % 2 ^ (L - e)) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd uv (dvd_pow_self 2 (by omega))]; exact hodd
  have humod_lt : uv % 2 ^ (L - e) ≤ 2 ^ (L - e) - 1 := by
    have := Nat.mod_lt uv (pow_pos (by decide : 0 < 2) (L - e)); omega
  have hw_lo : 2 ^ e ≤ w.val := by
    rw [hw_val]; exact Nat.le_mul_of_pos_right (2 ^ e) (by omega)
  have hw_hi : w.val ≤ 2 ^ L - 2 ^ e := by
    have h2L : 2 ^ L = 2 ^ e * 2 ^ (L - e) := by rw [← pow_add, Nat.add_sub_cancel' he.le]
    rw [hw_val]
    calc 2 ^ e * (uv % 2 ^ (L - e)) ≤ 2 ^ e * (2 ^ (L - e) - 1) := Nat.mul_le_mul_left _ humod_lt
      _ = 2 ^ e * 2 ^ (L - e) - 2 ^ e := by rw [Nat.mul_sub_left_distrib, mul_one]
      _ = 2 ^ L - 2 ^ e := by rw [← h2L]
  change 2 ^ e ≤ circDist L w
  unfold circDist; exact le_min hw_lo (by omega)

lemma swap3Avg_le_one (L : ℕ) (ξ : ZMod (2 ^ L)) : swap3Avg L ξ ≤ 1 := by
  have hpos := sum_ballotLiftIndH_one_pos L
  have hM_eq : (∑ y : ZMod (2 ^ L), ballotLiftIndH 1 1 L y) = ((ballotWords L).card : ℝ) := by
    unfold ballotLiftIndH ballotWords; rw [Finset.sum_comm]
    have h1 : ∀ w ∈ Finset.univ.filter (ballotValidH 1 1 L),
        (∑ y : ZMod (2 ^ L), if wordLift L (extendWord L w) = y then (1 : ℝ) else 0) = 1 := by
      intro w _; rw [Finset.sum_eq_single (wordLift L (extendWord L w))]
      · simp
      · intro y _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hB_pos : (0 : ℝ) < ((ballotWords L).card : ℝ) := hM_eq ▸ hpos
  have hnorm_fib : ∀ w₀ ∈ canonBallotWords3 L,
      ∏ r ∈ activeTripleSet L w₀, ‖tripleFactorC L w₀ ξ r‖ ≤ 1 := fun w₀ hw₀ => by
    rw [← norm_dftZMod_fiberProb3_eq_prod hw₀ ξ]
    unfold dftZMod
    calc ‖∑ x : ZMod (2 ^ L), (fiberProb3 L w₀ x : ℂ) * eZMod L (ξ * x)‖
        ≤ ∑ x : ZMod (2 ^ L), ‖(fiberProb3 L w₀ x : ℂ) * eZMod L (ξ * x)‖ := norm_sum_le _ _
      _ = ∑ x : ZMod (2 ^ L), fiberProb3 L w₀ x := Finset.sum_congr rfl fun x _ => by
          have hfx : 0 ≤ fiberProb3 L w₀ x := by unfold fiberProb3; positivity
          rw [norm_mul, norm_eZMod, mul_one, Complex.norm_of_nonneg hfx]
      _ = 1 := by
          unfold fiberProb3
          rw [← Finset.sum_div, Finset.sum_comm]
          have h1 : ∀ w ∈ fiberFinset3 L w₀,
              (∑ x : ZMod (2 ^ L), if wordLift L (extendWord L w) = x then (1 : ℝ) else 0) = 1 := by
            intro w _; rw [Finset.sum_eq_single (wordLift L (extendWord L w))]
            · simp
            · intro x _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hfpos : 0 < ((fiberFinset3 L w₀).card : ℝ) := by rw [fiberFinset3_card hw₀]; positivity
          exact div_self hfpos.ne'
  have hwt_sum : ∑ w₀ ∈ canonBallotWords3 L, ((fiberFinset3 L w₀).card : ℝ) / ((ballotWords L).card : ℝ) = 1 := by
    rw [← Finset.sum_div]
    have hcard : (∑ w₀ ∈ canonBallotWords3 L, (fiberFinset3 L w₀).card) = (ballotWords L).card := by
      rw [ballotWords_eq_biUnion_canon3 L, Finset.card_biUnion]
      intro w₁ _ w₂ _ hne; exact fiberFinset3_disjoint_of_ne hne
    have hcast : (∑ w₀ ∈ canonBallotWords3 L, ((fiberFinset3 L w₀).card : ℝ)) = ((ballotWords L).card : ℝ) := by
      exact_mod_cast hcard
    rw [hcast, div_self hB_pos.ne']
  unfold swap3Avg
  calc ∑ w₀ ∈ canonBallotWords3 L, (((fiberFinset3 L w₀).card : ℝ) / ((ballotWords L).card : ℝ)) *
          ∏ r ∈ activeTripleSet L w₀, ‖tripleFactorC L w₀ ξ r‖
      ≤ ∑ w₀ ∈ canonBallotWords3 L, (((fiberFinset3 L w₀).card : ℝ) / ((ballotWords L).card : ℝ)) * 1 :=
        Finset.sum_le_sum fun w₀ hw₀ => mul_le_mul_of_nonneg_left (hnorm_fib w₀ hw₀) (by positivity)
    _ = 1 := by simp [hwt_sum]

end CollatzAnalytic.FejerSpectralMeasureAndAvgLowPassBase

-- APAF Bioinformatics | FejerSpectralMeasureAndAvgLowPassBase.lean | Approved | 2026-12-13
