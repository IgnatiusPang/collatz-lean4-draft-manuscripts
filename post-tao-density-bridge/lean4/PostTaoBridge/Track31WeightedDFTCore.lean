/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import PostTaoBridge.TwistedMultiscaleL1Decay

/-!
# Campaign 16 Phase 2B (Part 2B): Track 3.1 Weighted DFT Collision Decay & Modular Slice Orlicz Closure

Combines pointwise `ℓ² / π_F ≤ ℓ¹` cancellation, `twisted_multiscale_l1_gaussian_bound`,
`dft_gaussian_sum_le`, `s ≤ 297` vs `s ≥ 298` slice-mass splitting, and
`dft_parseval_and_weighted_fourier_tier3b_criteria.2` to prove:

1. **`track_3_1_weighted_dft_collision_bound`**
2. **`modular_slice_orlicz_uniform_bound`**
-/

namespace PostTaoBridge.TwistedMultiscaleL1Decay

open scoped BigOperators Classical
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SyracuseKLRegularity
open PostTaoBridge.SyracuseMutualInfoCriteria
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.UnifiedSyracuseFrontierBridge

noncomputable section

/-- Exact representation of `syrSliceQ s F (syrTupleJointLaw s M) a` (`a ≤ M`) as both a
    `boundedTuples M s` cardinality weight and a `geomRealTupleExpect` indicator. -/
theorem syrSliceQ_eq_boundedTuples_and_geomReal (s M a : ℕ) (ha_le : a ≤ M) (F : Finset ℕ) :
    syrSliceQ s F (syrTupleJointLaw s M) a =
      (((boundedTuples M s).filter (fun l => l.sum = a)).card : ℝ) * (1 / 2 : ℝ) ^ a ∧
    syrSliceQ s F (syrTupleJointLaw s M) a =
      geomRealTupleExpect s (fun l => if l.sum = a then 1 else 0) := by
  have := neZero_three_pow s
  have hq_sum : syrSliceQ s F (syrTupleJointLaw s M) a =
      (((boundedTuples M s).filter (fun l => l.sum = a)).card : ℝ) * (1 / 2 : ℝ) ^ a := by
    unfold syrSliceQ syrTupleJointLaw
    have hpart : (posTuplesLe s M).filter (fun ks => ks.sum = a) =
        Finset.univ.biUnion fun w : ZMod (3 ^ s) =>
          (posTuplesLe s M).filter (fun ks => ks.sum = a ∧ foldSyrZMod s ks 0 = w) := by
      ext ks; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨_, h.1, h.2, rfl⟩, fun ⟨_, h1, h2, _⟩ => ⟨h1, h2⟩⟩
    have hdisj : ((Finset.univ : Finset (ZMod (3 ^ s))) : Set (ZMod (3 ^ s))).PairwiseDisjoint
        (fun w => (posTuplesLe s M).filter (fun ks => ks.sum = a ∧ foldSyrZMod s ks 0 = w)) := by
      intro u _ v _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro ks hu hv; exact hne ((Finset.mem_filter.mp hu).2.2.symm.trans (Finset.mem_filter.mp hv).2.2)
    change (∑ w : ZMod (3 ^ s), ∑ ks ∈ (posTuplesLe s M).filter
      (fun ks => ks.sum = a ∧ foldSyrZMod s ks 0 = w), (1 / 2 : ℝ) ^ ks.sum) = _
    rw [← Finset.sum_biUnion hdisj, ← hpart,
      Finset.sum_congr rfl (fun ks hks => show (1 / 2 : ℝ) ^ ks.sum = (1 / 2 : ℝ) ^ a by
        rw [(Finset.mem_filter.mp hks).2]), Finset.sum_const, nsmul_eq_mul]
    congr 2
    refine Finset.card_nbij' List.reverse List.reverse
      (fun ks hks => by
        rcases Finset.mem_filter.mp hks with ⟨hm, hsum⟩
        rcases posTuplesLe_mem_iff s M ks |>.mp hm with ⟨hlen, hpos, hleM⟩
        exact Finset.mem_filter.mpr ⟨mem_boundedTuples_iff.mpr ⟨by simp [hlen], fun c hc =>
          ⟨hpos c (List.mem_reverse.mp hc),
           (nat_le_list_sum (List.mem_reverse.mp hc)).trans hleM⟩⟩,
          by simp [hsum]⟩)
      (fun l hl => by
        rcases Finset.mem_filter.mp hl with ⟨hm, hsum⟩
        rcases mem_boundedTuples_iff.mp hm with ⟨hlen, hbd⟩
        exact Finset.mem_filter.mpr ⟨posTuplesLe_mem_iff s M l.reverse |>.mpr
          ⟨by simp [hlen], fun c hc => (hbd c (List.mem_reverse.mp hc)).1, by simp [hsum, ha_le]⟩,
          by simp [hsum]⟩)
      (fun _ _ => List.reverse_reverse _) (fun _ _ => List.reverse_reverse _)
  refine ⟨hq_sum, ?_⟩
  have hc := congrArg Complex.re (geomTupleExpect_eq_finset_sum_of_sum_eq s a M ha_le (fun _ => True))
  have hof := congrArg Complex.re (geomTupleExpect_ofReal s 1 (by norm_num)
    (fun l => if l.sum = a then (1 : ℝ) else 0) (fun _ _ _ => by split_ifs <;> norm_num))
  simp only [Complex.ofReal_re, and_true] at hc hof
  have hcon : geomTupleExpect s (fun l => if l.sum = a then (1 : ℂ) else 0) =
      geomTupleExpect s (fun l => ((if l.sum = a then (1 : ℝ) else 0 : ℝ) : ℂ)) :=
    geomTupleExpect_congr_len s _ _ fun _ _ _ => by split_ifs <;> simp
  rw [hcon] at hc
  have hrhs : ((((boundedTuples M s).filter (fun l => l.sum = a)).card : ℂ) * (1 / 2 : ℂ) ^ a).re =
      (((boundedTuples M s).filter (fun l => l.sum = a)).card : ℝ) * (1 / 2 : ℝ) ^ a := by
    have hcast : ((((boundedTuples M s).filter (fun l => l.sum = a)).card : ℂ) * (1 / 2 : ℂ) ^ a) =
        (((((boundedTuples M s).filter (fun l => l.sum = a)).card : ℝ) * (1 / 2 : ℝ) ^ a : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  linarith [hq_sum]

theorem trk31_slice_mass_eq_geomReal (s M : ℕ) (F : Finset ℕ) (hFM : F ⊆ Finset.range (M + 1)) :
    (∑ a ∈ F, syrSliceQ s F (syrTupleJointLaw s M) a) =
      geomRealTupleExpect s (fun l => if l.sum ∈ F then 1 else 0) := by
  have hqa : ∀ a ∈ F, syrSliceQ s F (syrTupleJointLaw s M) a =
      geomRealTupleExpect s (fun l => if l.sum = a then 1 else 0) := fun a ha =>
    (syrSliceQ_eq_boundedTuples_and_geomReal s M a
      (by have := Finset.mem_range.mp (hFM ha); omega) F).2
  rw [Finset.sum_congr rfl hqa, ← geomRealTupleExpect_finset_sum_of_bd F s 1 (by norm_num) _
    (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
  refine geomRealTupleExpect_congr_len s _ _ fun l _ _ => ?_
  by_cases hlF : l.sum ∈ F
  · have h1 : ∀ a, (if l.sum = a then (1 : ℝ) else 0) = if a = l.sum then 1 else 0 :=
      fun _ => by simp [eq_comm]
    simp_rw [h1]; rw [Finset.sum_ite_eq' F]
  · simp only [hlF, ↓reduceIte]
    exact Finset.sum_eq_zero fun a ha => by simp [show l.sum ≠ a by rintro rfl; exact hlF ha]

theorem trk31_sliceDFT_sub_syrTwistedDist_sum_norm_le (s r : ℕ) (_hs : 1 ≤ s)
    (hr : r < 3 * s + 1) :
    let M := 3 * s + 1
    let F := canonicalDriftSlice s
    let p := syrTupleJointLaw s M
    let M_F := ∑ a ∈ F, syrSliceQ s F p a
    ∑ w : ZMod (3 ^ s),
      ‖sliceDFT M (fun a => if a ∈ F then p a w else 0) r -
        syrTwistedDist s (centeredDFTAngle M r) w‖ ≤ 1 - M_F := by
  have := neZero_three_pow s
  intro M F p M_F
  set θ := centeredDFTAngle M r
  have hFM : F ⊆ Finset.range M := Finset.filter_subset _ _
  have hFM1 : F ⊆ Finset.range (M + 1) := hFM.trans (Finset.range_mono (Nat.le_succ M))
  have hdft_eq : ∀ w : ZMod (3 ^ s),
      sliceDFT M (fun a => if a ∈ F then p a w else 0) r =
        geomTupleExpect s (fun l =>
          if l.sum ∈ F ∧ syracIterOffset (halfMod3Pow s) l = w then
            Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0) := by
    intro w
    have hflt_F : (Finset.range M).filter (fun a => a ∈ F) = F := by
      ext a; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun ha => ⟨hFM ha, ha⟩⟩
    have hsum_F : sliceDFT M (fun a => if a ∈ F then p a w else 0) r =
        ∑ a ∈ F, (p a w : ℂ) * Complex.exp (((θ * (a : ℝ) : ℝ) : ℂ) * Complex.I) := by
      unfold sliceDFT
      have hite : ∀ a ∈ Finset.range M,
          ((if a ∈ F then p a w else 0 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((a * r : ℕ) : ℂ) / (M : ℂ)) =
          if a ∈ F then (p a w : ℂ) * Complex.exp (((θ * (a : ℝ) : ℝ) : ℂ) * Complex.I) else 0 := by
        intro a _
        rw [(centeredDFTAngle_abs_and_exp M r a (by dsimp [M]; omega) hr).2]
        dsimp [θ]; split_ifs <;> simp
      rw [Finset.sum_congr rfl hite, ← Finset.sum_filter, hflt_F]
    rw [hsum_F]
    have hpa : ∀ a ∈ F, (p a w : ℂ) * Complex.exp (((θ * (a : ℝ) : ℝ) : ℂ) * Complex.I) =
        geomTupleExpect s (fun l =>
          if l.sum = a ∧ syracIterOffset (halfMod3Pow s) l = w then
            Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0) := by
      intro a ha
      have ha_le : a ≤ M := (Finset.mem_range.mp (hFM ha)).le
      have hrev_card :
          ((posTuplesLe s M).filter (fun ks => ks.sum = a ∧ foldSyrZMod s ks 0 = w)).card =
            ((boundedTuples M s).filter (fun l => l.sum = a ∧ syracIterOffset (halfMod3Pow s) l = w)).card := by
        refine Finset.card_nbij' List.reverse List.reverse
          (fun ks hks => by
            rcases Finset.mem_filter.mp hks with ⟨hm, hsum, hf⟩
            rcases posTuplesLe_mem_iff s M ks |>.mp hm with ⟨hlen, hpos, hleM⟩
            refine Finset.mem_filter.mpr ⟨mem_boundedTuples_iff.mpr ⟨by simp [hlen], fun c hc =>
              ⟨hpos c (List.mem_reverse.mp hc),
               (nat_le_list_sum (List.mem_reverse.mp hc)).trans hleM⟩⟩,
              by simp [hsum], ?_⟩
            rwa [← foldSyrZMod_zero_eq_syracIterOffset_reverse s ks hpos])
          (fun l hl => by
            rcases Finset.mem_filter.mp hl with ⟨hm, hsum, hoff⟩
            rcases mem_boundedTuples_iff.mp hm with ⟨hlen, hbd⟩
            have hpos_rev : ∀ c ∈ l.reverse, 1 ≤ c := fun c hc => (hbd c (List.mem_reverse.mp hc)).1
            refine Finset.mem_filter.mpr ⟨posTuplesLe_mem_iff s M l.reverse |>.mpr
              ⟨by simp [hlen], hpos_rev, by simp [hsum, ha_le]⟩, by simp [hsum], ?_⟩
            rw [foldSyrZMod_zero_eq_syracIterOffset_reverse s l.reverse hpos_rev, List.reverse_reverse]
            exact hoff)
          (fun _ _ => List.reverse_reverse _) (fun _ _ => List.reverse_reverse _)
      have hp_card : p a w =
          (((boundedTuples M s).filter (fun l => l.sum = a ∧ syracIterOffset (halfMod3Pow s) l = w)).card : ℝ) *
            (1 / 2 : ℝ) ^ a := by
        dsimp [p]; unfold syrTupleJointLaw
        rw [Finset.sum_congr rfl (fun ks hks => show (1 / 2 : ℝ) ^ ks.sum = (1 / 2 : ℝ) ^ a by
          rw [(Finset.mem_filter.mp hks).2.1]), Finset.sum_const, nsmul_eq_mul, hrev_card]
      have hp_c : (p a w : ℂ) =
          (((boundedTuples M s).filter (fun l => l.sum = a ∧ syracIterOffset (halfMod3Pow s) l = w)).card : ℂ) *
            (1 / 2 : ℂ) ^ a := by rw [hp_card]; push_cast; rfl
      rw [hp_c,
        ← geomTupleExpect_eq_finset_sum_of_sum_eq s a M ha_le (fun l => syracIterOffset (halfMod3Pow s) l = w),
        mul_comm _ (Complex.exp _), ← geomTupleExpect_mul_left]
      refine geomTupleExpect_congr_len s _ _ fun l _ _ => ?_
      by_cases h1 : l.sum = a ∧ syracIterOffset (halfMod3Pow s) l = w
      · simp [h1]
      · simp [h1]
    rw [Finset.sum_congr rfl hpa,
      ← geomTupleExpect_finset_sum_of_bd F s 1 (by norm_num) _
        (fun _ _ _ _ _ => by split_ifs <;> simp only [norm_exp_twist, norm_zero, le_refl, zero_le_one])]
    refine geomTupleExpect_congr_len s _ _ fun l _ _ => ?_
    by_cases hw : syracIterOffset (halfMod3Pow s) l = w
    · by_cases hlF : l.sum ∈ F
      · have h1 : ∀ a, (if l.sum = a ∧ syracIterOffset (halfMod3Pow s) l = w then
            Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0) =
            if a = l.sum then Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0 :=
          fun _ => by simp [hw, eq_comm]
        simp_rw [h1]; rw [Finset.sum_ite_eq' F]; simp [hlF, hw]
      · simp only [hlF, hw, ↓reduceIte, and_true]
        exact Finset.sum_eq_zero fun a ha => by simp [show l.sum ≠ a by rintro rfl; exact hlF ha]
    · simp [hw]
  have hdiff_eq : ∀ w : ZMod (3 ^ s),
      sliceDFT M (fun a => if a ∈ F then p a w else 0) r =
        syrTwistedDist s θ w -
          geomTupleExpect s (fun l =>
            if l.sum ∉ F ∧ syracIterOffset (halfMod3Pow s) l = w then
              Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0) := by
    intro w
    rw [hdft_eq w]; unfold syrTwistedDist
    symm; rw [sub_eq_iff_eq_add]
    rw [← geomTupleExpect_add_of_bd s 1 (by norm_num) _ _
      (fun _ _ _ => by split_ifs <;> simp only [norm_exp_twist, norm_zero, le_refl, zero_le_one])
      (fun _ _ _ => by split_ifs <;> simp only [norm_exp_twist, norm_zero, le_refl, zero_le_one])]
    refine geomTupleExpect_congr_len s _ _ fun l _ _ => ?_
    by_cases hw : syracIterOffset (halfMod3Pow s) l = w
    · by_cases hlF : l.sum ∈ F <;> simp [hw, hlF]
    · simp [hw]
  have hMF_eq : M_F = geomRealTupleExpect s (fun l => if l.sum ∈ F then 1 else 0) :=
    trk31_slice_mass_eq_geomReal s M F hFM1
  have htail_sum :
      ∑ w : ZMod (3 ^ s), ‖geomTupleExpect s (fun l =>
        if l.sum ∉ F ∧ syracIterOffset (halfMod3Pow s) l = w then
          Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0)‖ ≤ 1 - M_F := by
    have hpt : ∀ w, ‖geomTupleExpect s (fun l =>
        if l.sum ∉ F ∧ syracIterOffset (halfMod3Pow s) l = w then
          Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0)‖ ≤
        geomRealTupleExpect s (fun l =>
          if l.sum ∉ F ∧ syracIterOffset (halfMod3Pow s) l = w then 1 else 0) := fun w => by
      refine (norm_geomTupleExpect_le_real s 1 (by norm_num) _
        (fun _ _ _ => by split_ifs <;> simp only [norm_exp_twist, norm_zero, le_refl, zero_le_one])).trans_eq ?_
      exact geomRealTupleExpect_congr_len s _ _ fun _ _ _ => by
        split_ifs <;> simp only [norm_exp_twist, norm_zero]
    refine (Finset.sum_le_sum fun w _ => hpt w).trans_eq ?_
    rw [← geomRealTupleExpect_finset_sum_of_bd Finset.univ s 1 (by norm_num) _
      (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
    have hcol : geomRealTupleExpect s (fun l => ∑ w : ZMod (3 ^ s),
        if l.sum ∉ F ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) =
        geomRealTupleExpect s (fun l => if l.sum ∉ F then 1 else 0) := by
      refine geomRealTupleExpect_congr_len s _ _ fun l _ _ => ?_
      by_cases hlF : l.sum ∈ F
      · simp [hlF]
      · have h1 : ∀ w, (if ¬ False ∧ syracIterOffset (halfMod3Pow s) l = w then (1 : ℝ) else 0) =
            if w = syracIterOffset (halfMod3Pow s) l then 1 else 0 := fun _ => by simp [eq_comm]
        simp only [hlF]; simp_rw [h1]; rw [Finset.sum_ite_eq' Finset.univ]; simp
    rw [hcol, hMF_eq]
    have hadd := geomRealTupleExpect_add_of_bd s 1 (by norm_num)
      (fun l => if l.sum ∈ F then (1 : ℝ) else 0)
      (fun l => if l.sum ∉ F then (1 : ℝ) else 0)
      (fun _ _ _ => by split_ifs <;> norm_num) (fun _ _ _ => by split_ifs <;> norm_num)
    have htot : geomRealTupleExpect s
        (fun l => (if l.sum ∈ F then (1 : ℝ) else 0) + (if l.sum ∉ F then (1 : ℝ) else 0)) = 1 :=
      (geomRealTupleExpect_congr_len s _ _ fun l _ _ => by by_cases h : l.sum ∈ F <;> simp [h]).trans
        (geomRealTupleExpect_const_one s)
    linarith
  have hsum_diff : ∑ w : ZMod (3 ^ s), ‖sliceDFT M (fun a => if a ∈ F then p a w else 0) r -
      syrTwistedDist s θ w‖ ≤ 1 - M_F := by
    calc ∑ w : ZMod (3 ^ s), ‖sliceDFT M (fun a => if a ∈ F then p a w else 0) r -
          syrTwistedDist s θ w‖
        = ∑ w : ZMod (3 ^ s), ‖-(geomTupleExpect s (fun l =>
            if l.sum ∉ F ∧ syracIterOffset (halfMod3Pow s) l = w then
              Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0))‖ := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [hdiff_eq w, sub_sub_cancel_left]
      _ ≤ 1 - M_F := by
          simp_rw [norm_neg]; exact htail_sum
  exact hsum_diff

theorem trk31_sliceDFT_sub_syrTwistedDist_l1_le (s r : ℕ) (hs : 1 ≤ s)
    (hr : r < 3 * s + 1) :
    let M := 3 * s + 1
    let F := canonicalDriftSlice s
    let p := syrTupleJointLaw s M
    let M_F := ∑ a ∈ F, syrSliceQ s F p a
    ∑ w : ZMod (3 ^ s), ‖sliceDFT M (fun a => if a ∈ F then p a w else 0) r‖ ≤
      (∑ w : ZMod (3 ^ s), ‖syrTwistedDist s (centeredDFTAngle M r) w‖) + (1 - M_F) := by
  intro M F p M_F
  have hd := trk31_sliceDFT_sub_syrTwistedDist_sum_norm_le s r hs hr
  have hpt : ∀ w : ZMod (3 ^ s), ‖sliceDFT M (fun a => if a ∈ F then p a w else 0) r‖ ≤
      ‖syrTwistedDist s (centeredDFTAngle M r) w‖ +
        ‖sliceDFT M (fun a => if a ∈ F then p a w else 0) r -
          syrTwistedDist s (centeredDFTAngle M r) w‖ := fun w => by
    have h := norm_add_le (syrTwistedDist s (centeredDFTAngle M r) w)
      (sliceDFT M (fun a => if a ∈ F then p a w else 0) r -
        syrTwistedDist s (centeredDFTAngle M r) w)
    rwa [add_sub_cancel] at h
  have := neZero_three_pow s
  calc ∑ w : ZMod (3 ^ s), ‖sliceDFT M (fun a => if a ∈ F then p a w else 0) r‖
      ≤ ∑ w : ZMod (3 ^ s), (‖syrTwistedDist s (centeredDFTAngle M r) w‖ +
          ‖sliceDFT M (fun a => if a ∈ F then p a w else 0) r -
            syrTwistedDist s (centeredDFTAngle M r) w‖) := Finset.sum_le_sum fun w _ => hpt w
    _ = (∑ w : ZMod (3 ^ s), ‖syrTwistedDist s (centeredDFTAngle M r) w‖) +
          ∑ w : ZMod (3 ^ s), ‖sliceDFT M (fun a => if a ∈ F then p a w else 0) r -
            syrTwistedDist s (centeredDFTAngle M r) w‖ := Finset.sum_add_distrib
    _ ≤ (∑ w : ZMod (3 ^ s), ‖syrTwistedDist s (centeredDFTAngle M r) w‖) + (1 - M_F) :=
        add_le_add le_rfl hd

theorem trk31_slice_tail_decay (s : ℕ) :
    let M := 3 * s + 1
    let F := canonicalDriftSlice s
    let M_F := ∑ a ∈ F, syrSliceQ s F (syrTupleJointLaw s M) a
    1 - M_F ≤ 3 * (18 / 19 : ℝ) ^ (s / 4) := by
  intro M F M_F
  have : NeZero (3 ^ s) := neZero_three_pow s
  by_cases hs0 : s = 0
  · subst hs0
    have hnn : 0 ≤ M_F := Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    simp; linarith
  · have hFM : F ⊆ Finset.range (M + 1) :=
      (Finset.filter_subset _ _).trans (Finset.range_mono (Nat.le_succ M))
    have hMF_eq : M_F = geomRealTupleExpect s (fun l => if l.sum ∈ F then 1 else 0) :=
      trk31_slice_mass_eq_geomReal s M F hFM
    have h1sub : 1 - M_F = geomRealTupleExpect s (fun l => if l.sum ∉ F then 1 else 0) := by
      rw [hMF_eq]
      have hadd := geomRealTupleExpect_add_of_bd s 1 (by norm_num)
        (fun l => if l.sum ∈ F then (1 : ℝ) else 0)
        (fun l => if l.sum ∉ F then (1 : ℝ) else 0)
        (fun _ _ _ => by split_ifs <;> norm_num) (fun _ _ _ => by split_ifs <;> norm_num)
      have htot : geomRealTupleExpect s
          (fun l => (if l.sum ∈ F then (1 : ℝ) else 0) + (if l.sum ∉ F then (1 : ℝ) else 0)) = 1 :=
        (geomRealTupleExpect_congr_len s _ _ fun l _ _ => by by_cases h : l.sum ∈ F <;> simp [h]).trans
          (geomRealTupleExpect_const_one s)
      linarith
    rw [h1sub]
    have hsplit : geomRealTupleExpect s (fun l => if l.sum ∉ F then (1 : ℝ) else 0) ≤
        geomRealTupleExpect s (fun l => if 4 * l.sum ≤ 7 * s then (1 : ℝ) else 0) +
          geomRealTupleExpect s (fun l => if 9 * s ≤ 4 * l.sum then (1 : ℝ) else 0) := by
      have hpt : ∀ l : List ℕ, l.length = s → (∀ c ∈ l, 1 ≤ c) →
          (if l.sum ∉ F then (1 : ℝ) else 0) ≤
            (if 4 * l.sum ≤ 7 * s then 1 else 0) + (if 9 * s ≤ 4 * l.sum then 1 else 0) := by
        intro l _ _
        by_cases hlF : l.sum ∈ F
        · simp only [hlF, not_true_eq_false, ↓reduceIte]; positivity
        · simp only [hlF, not_false_eq_true, ↓reduceIte]
          by_cases hlo : 4 * l.sum ≤ 7 * s
          · simp only [hlo, ↓reduceIte]; split_ifs <;> norm_num
          · have hhi : 9 * s ≤ 4 * l.sum := by
              by_contra hlt
              apply hlF
              dsimp [F, canonicalDriftSlice]
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
            simp [hlo, hhi]
      refine (geomRealTupleExpect_mono_of_bd s 2 (by norm_num) _ _
        (fun _ _ _ => by split_ifs <;> norm_num)
        (fun _ _ _ => ⟨by positivity, by split_ifs <;> norm_num⟩) hpt).trans_eq ?_
      exact geomRealTupleExpect_add_of_bd s 1 (by norm_num) _ _
        (fun _ _ _ => by split_ifs <;> norm_num) (fun _ _ _ => by split_ifs <;> norm_num)
    have hmap_pow : ∀ (t : ℝ) (u : List ℕ), (u.map fun a => t ^ a).prod = t ^ u.sum := by
      intro t u; induction u with
      | nil => simp
      | cons a u ih => simp [List.map_cons, List.prod_cons, ih, pow_add]
    have hlo_bd : geomRealTupleExpect s (fun l => if 4 * l.sum ≤ 7 * s then (1 : ℝ) else 0) ≤
        (18 / 19 : ℝ) ^ (s / 4) := by
      have h45_eq : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (4 / 5 : ℝ) ^ (k + 1)) =
          fun k => (2 / 5 : ℝ) * (2 / 5 : ℝ) ^ k := funext fun k => by
        rw [← mul_pow, show (1 / 2 : ℝ) * (4 / 5) = 2 / 5 by norm_num, pow_succ']
      have hsum_f : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (4 / 5 : ℝ) ^ (k + 1)) := by
        rw [h45_eq]
        exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hval_f : geomRealExpect (fun a => (4 / 5 : ℝ) ^ a) = 2 / 3 := by
        unfold geomRealExpect
        rw [h45_eq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      have hind := geomRealTupleExpect_indicator_le_prod (m := s)
        (P := fun l => 4 * l.sum ≤ 7 * s) (f := fun a => (4 / 5 : ℝ) ^ a)
        (C := (5 / 4 : ℝ) ^ ((7 * s) / 4)) (by positivity) (fun _ => by positivity) hsum_f
        fun l _ _ _ => by
          rw [hmap_pow]
          calc (1 : ℝ) = (5 / 4 : ℝ) ^ ((7 * s) / 4) * (4 / 5 : ℝ) ^ ((7 * s) / 4) := by
                rw [← mul_pow]; norm_num
            _ ≤ (5 / 4 : ℝ) ^ ((7 * s) / 4) * (4 / 5 : ℝ) ^ l.sum :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
      rw [hval_f] at hind
      set q := s / 4; set rem := s % 4
      have hrem : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 := by omega
      have h54 : (5 / 4 : ℝ) ^ ((7 * s) / 4) =
          (5 / 4 : ℝ) ^ (7 * q) * (5 / 4 : ℝ) ^ (7 * rem / 4) := by
        rw [← pow_add, show 7 * q + 7 * rem / 4 = (7 * s) / 4 by omega]
      have h23 : (2 / 3 : ℝ) ^ s = (2 / 3 : ℝ) ^ (4 * q) * (2 / 3 : ℝ) ^ rem := by
        rw [← pow_add, show 4 * q + rem = s by omega]
      rw [h54, h23] at hind
      have hq : (5 / 4 : ℝ) ^ (7 * q) * (2 / 3 : ℝ) ^ (4 * q) ≤ (18 / 19 : ℝ) ^ q := by
        rw [pow_mul, pow_mul, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by norm_num) q
      have hr1 : (5 / 4 : ℝ) ^ (7 * rem / 4) * (2 / 3 : ℝ) ^ rem ≤ 1 := by
        rcases hrem with h | h | h | h <;> simp [h] <;> norm_num
      refine hind.trans ?_
      calc ((5 / 4 : ℝ) ^ (7 * q) * (5 / 4 : ℝ) ^ (7 * rem / 4)) *
            ((2 / 3 : ℝ) ^ (4 * q) * (2 / 3 : ℝ) ^ rem)
          = ((5 / 4 : ℝ) ^ (7 * q) * (2 / 3 : ℝ) ^ (4 * q)) *
              ((5 / 4 : ℝ) ^ (7 * rem / 4) * (2 / 3 : ℝ) ^ rem) := by ring
        _ ≤ (18 / 19 : ℝ) ^ q * 1 := mul_le_mul hq hr1 (by positivity) (by positivity)
        _ = (18 / 19 : ℝ) ^ q := mul_one _
    have hhi_bd : geomRealTupleExpect s (fun l => if 9 * s ≤ 4 * l.sum then (1 : ℝ) else 0) ≤
        2 * (18 / 19 : ℝ) ^ (s / 4) := by
      have h109_eq : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (10 / 9 : ℝ) ^ (k + 1)) =
          fun k => (5 / 9 : ℝ) * (5 / 9 : ℝ) ^ k := funext fun k => by
        rw [← mul_pow, show (1 / 2 : ℝ) * (10 / 9) = 5 / 9 by norm_num, pow_succ']
      have hsum_f : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (10 / 9 : ℝ) ^ (k + 1)) := by
        rw [h109_eq]
        exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hval_f : geomRealExpect (fun a => (10 / 9 : ℝ) ^ a) = 5 / 4 := by
        unfold geomRealExpect
        rw [h109_eq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      have hind := geomRealTupleExpect_indicator_le_prod (m := s)
        (P := fun l => 9 * s ≤ 4 * l.sum) (f := fun a => (10 / 9 : ℝ) ^ a)
        (C := (9 / 10 : ℝ) ^ ((9 * s + 3) / 4)) (by positivity) (fun _ => by positivity) hsum_f
        fun l _ _ _ => by
          rw [hmap_pow]
          calc (1 : ℝ) = (9 / 10 : ℝ) ^ ((9 * s + 3) / 4) * (10 / 9 : ℝ) ^ ((9 * s + 3) / 4) := by
                rw [← mul_pow]; norm_num
            _ ≤ (9 / 10 : ℝ) ^ ((9 * s + 3) / 4) * (10 / 9 : ℝ) ^ l.sum :=
                mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      rw [hval_f] at hind
      set q := s / 4
      have h9 : (9 / 10 : ℝ) ^ ((9 * s + 3) / 4) ≤ (9 / 10 : ℝ) ^ (9 * q) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [q]; omega)
      have h5 : (5 / 4 : ℝ) ^ s ≤ (5 / 4 : ℝ) ^ (3 + 4 * q) :=
        pow_le_pow_right₀ (by norm_num) (by dsimp [q]; omega)
      have hq : (9 / 10 : ℝ) ^ (9 * q) * (5 / 4 : ℝ) ^ (4 * q) ≤ (18 / 19 : ℝ) ^ q := by
        rw [pow_mul, pow_mul, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by norm_num) q
      refine hind.trans ?_
      calc (9 / 10 : ℝ) ^ ((9 * s + 3) / 4) * (5 / 4 : ℝ) ^ s
          ≤ (9 / 10 : ℝ) ^ (9 * q) * (5 / 4 : ℝ) ^ (3 + 4 * q) :=
            mul_le_mul h9 h5 (by positivity) (by positivity)
        _ = (5 / 4 : ℝ) ^ 3 * ((9 / 10 : ℝ) ^ (9 * q) * (5 / 4 : ℝ) ^ (4 * q)) := by
            rw [pow_add]; ring
        _ ≤ 2 * (18 / 19 : ℝ) ^ q :=
            mul_le_mul (by norm_num) hq (by positivity) (by norm_num)
    linarith

/-- **Track 3.1 Weighted DFT Collision Decay (`track_3_1_weighted_dft_collision_bound`):**
    Assuming `AllLevelTwistedFourierDecay`, there exists `C₃ > 0` independent of `s` such that
    for all `1 ≤ s`, `M = 3s + 1`, and `F_s = canonicalDriftSlice s`,
    `∑_w (if π_F(w) = 0 then 0 else ((1 / M) * ∑_{r < M} ‖sliceDFT M (p_F · w) r‖^2) / π_F(w)) ≤ C₃ * M_F / √s`. -/
theorem track_3_1_weighted_dft_collision_bound (hdec_all : AllLevelTwistedFourierDecay) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ s : ℕ, 1 ≤ s →
      let M := 3 * s + 1
      let F := canonicalDriftSlice s
      let p := syrTupleJointLaw s M
      let M_F := ∑ a ∈ F, syrSliceQ s F p a
      (∑ w : ZMod (3 ^ s),
        if syrSlicePi s F p w = 0 then 0
        else ((1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
          ‖sliceDFT M (fun a => if a ∈ F then p a w else 0) r‖ ^ 2) / syrSlicePi s F p w) ≤
        C₃ * M_F / Real.sqrt (s : ℝ) := by
  obtain ⟨C_step, hCs_pos, hstep⟩ := twisted_liftDiffC_l1_inv_sq_decay hdec_all
  obtain ⟨C_tail, hCt_pos, hCt⟩ := exp_mul_poly_le_const (r := (18 / 19 : ℝ))
    (by norm_num) (by norm_num) 1
  let C₃ : ℝ := max 18 (2 * (12 + 4 * C_step + 12 * C_tail))
  refine ⟨C₃, by positivity, fun s hs => ?_⟩
  have := neZero_three_pow s
  intro M F p M_F
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hsqrt_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs_pos
  have hM_pos : (0 : ℝ) < (M : ℝ) := by dsimp [M]; positivity
  have hFM : F ⊆ Finset.range M := Finset.filter_subset _ _
  have hp_nn : ∀ a w, 0 ≤ p a w := fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hdft_le_pi : ∀ w : ZMod (3 ^ s), ∀ r : ℕ,
      ‖sliceDFT M (fun a => if a ∈ F then p a w else 0) r‖ ≤ syrSlicePi s F p w := by
    intro w r
    unfold sliceDFT syrSlicePi
    have hflt_F : (Finset.range M).filter (fun a => a ∈ F) = F := by
      ext a; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun ha => ⟨hFM ha, ha⟩⟩
    calc ‖∑ a ∈ Finset.range M, ((if a ∈ F then p a w else 0 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((a * r : ℕ) : ℂ) / (M : ℂ))‖
        ≤ ∑ a ∈ Finset.range M, ‖((if a ∈ F then p a w else 0 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((a * r : ℕ) : ℂ) / (M : ℂ))‖ := norm_sum_le _ _
      _ = ∑ a ∈ Finset.range M, if a ∈ F then p a w else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [norm_mul, show 2 * Real.pi * Complex.I * ((a * r : ℕ) : ℂ) / (M : ℂ) =
              ((2 * Real.pi * ((a * r : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs]
          split_ifs <;> [exact abs_of_nonneg (hp_nn a w); simp]
      _ = ∑ a ∈ F, p a w := by rw [← Finset.sum_filter, hflt_F]
  have hl2_le_l1 :
      (∑ w : ZMod (3 ^ s),
        if syrSlicePi s F p w = 0 then 0
        else ((1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
          ‖sliceDFT M (fun a => if a ∈ F then p a w else 0) r‖ ^ 2) / syrSlicePi s F p w) ≤
      (1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
        ∑ w : ZMod (3 ^ s), ‖sliceDFT M (fun a => if a ∈ F then p a w else 0) r‖ := by
    have hpt_w : ∀ w : ZMod (3 ^ s),
        (if syrSlicePi s F p w = 0 then 0
        else ((1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
          ‖sliceDFT M (fun a => if a ∈ F then p a w else 0) r‖ ^ 2) / syrSlicePi s F p w) ≤
        (1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
          ‖sliceDFT M (fun a => if a ∈ F then p a w else 0) r‖ := by
      intro w
      by_cases hpi0 : syrSlicePi s F p w = 0
      · simp only [hpi0, ↓reduceIte]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      · simp only [hpi0, ↓reduceIte]
        have hpi_pos : 0 < syrSlicePi s F p w :=
          lt_of_le_of_ne (Finset.sum_nonneg fun a _ => hp_nn a w) (Ne.symm hpi0)
        rw [mul_div_assoc, Finset.sum_div]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by positivity)
        rw [sq, mul_div_assoc]
        exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one hpi_pos).mpr (hdft_le_pi w r))
    refine (Finset.sum_le_sum fun w _ => hpt_w w).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hpi_sum_eq_MF : ∑ w : ZMod (3 ^ s), syrSlicePi s F p w = M_F := by
    unfold syrSlicePi; dsimp [M_F]; unfold syrSliceQ; exact Finset.sum_comm
  by_cases hs_sm : s ≤ 297
  · have hMF_nn : 0 ≤ M_F := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun w _ => hp_nn a w
    have hl1_le_MF : (1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
        ∑ w : ZMod (3 ^ s), ‖sliceDFT M (fun a => if a ∈ F then p a w else 0) r‖ ≤ M_F := by
      calc (1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
            ∑ w : ZMod (3 ^ s), ‖sliceDFT M (fun a => if a ∈ F then p a w else 0) r‖
          ≤ (1 / (M : ℝ)) * ∑ _r ∈ Finset.range M, ∑ w : ZMod (3 ^ s), syrSlicePi s F p w :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun w _ => hdft_le_pi w r) (by positivity)
        _ = M_F := by
            rw [hpi_sum_eq_MF, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hM_pos.ne']
    have hsq18 : Real.sqrt (s : ℝ) ≤ 18 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by exact_mod_cast (by omega : s ≤ 18 ^ 2)⟩
    have h18_le : (18 : ℝ) ≤ C₃ := le_max_left _ _
    refine (hl2_le_l1.trans hl1_le_MF).trans ?_
    rw [le_div_iff₀ hsqrt_pos]
    calc M_F * Real.sqrt (s : ℝ) ≤ M_F * 18 := mul_le_mul_of_nonneg_left hsq18 hMF_nn
      _ ≤ M_F * C₃ := mul_le_mul_of_nonneg_left h18_le hMF_nn
      _ = C₃ * M_F := mul_comm _ _
  · have hs_ge : 298 ≤ s := by omega
    have h18_pow : (18 / 19 : ℝ) ^ 18 ≤ 1 / 2 := by
      have hber := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 18) 18
      have h2_le : (2 : ℝ) ≤ (19 / 18 : ℝ) ^ 18 := by norm_num at hber; linarith
      have hmul : (19 / 18 : ℝ) ^ 18 * (18 / 19 : ℝ) ^ 18 = 1 := by rw [← mul_pow]; norm_num
      nlinarith [show (0 : ℝ) ≤ (18 / 19 : ℝ) ^ 18 by positivity]
    have hMF_half : 1 / 2 ≤ M_F := by
      have htail := trk31_slice_tail_decay s
      have hq72 : 72 ≤ s / 4 := by omega
      have hpow72 : (18 / 19 : ℝ) ^ (s / 4) ≤ 1 / 16 := by
        calc (18 / 19 : ℝ) ^ (s / 4)
            ≤ (18 / 19 : ℝ) ^ 72 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hq72
          _ = ((18 / 19 : ℝ) ^ 18) ^ 4 := by rw [← pow_mul]
          _ ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) h18_pow 4
          _ = 1 / 16 := by norm_num
      linarith
    have htail_sqrt : 1 - M_F ≤ (12 * C_tail) / Real.sqrt (s : ℝ) := by
      have htail := trk31_slice_tail_decay s
      have hsq_le_s : Real.sqrt (s : ℝ) ≤ 4 * (((s / 4 + 1 : ℕ) : ℝ)) := by
        have h1 : Real.sqrt (s : ℝ) ≤ (s : ℝ) := by
          have hge1 : (1 : ℝ) ≤ Real.sqrt (s : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hs)
          nlinarith [Real.mul_self_sqrt hs_pos.le]
        exact h1.trans (by exact_mod_cast (show s ≤ 4 * (s / 4 + 1) by omega))
      rw [le_div_iff₀ hsqrt_pos]
      calc (1 - M_F) * Real.sqrt (s : ℝ)
          ≤ (3 * (18 / 19 : ℝ) ^ (s / 4)) * (4 * (((s / 4 + 1 : ℕ) : ℝ))) :=
            mul_le_mul htail hsq_le_s (Real.sqrt_nonneg _)
              (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
        _ = 12 * ((((s / 4 + 1 : ℕ) : ℝ) ^ 1) * (18 / 19 : ℝ) ^ (s / 4)) := by ring
        _ ≤ 12 * C_tail := mul_le_mul_of_nonneg_left (hCt (s / 4)) (by norm_num)
    have hr_pt : ∀ r ∈ Finset.range M,
        ∑ w : ZMod (3 ^ s), ‖sliceDFT M (fun a => if a ∈ F then p a w else 0) r‖ ≤
          Real.exp (-((2 * (s : ℝ) / (9 * Real.pi ^ 2)) * (centeredDFTAngle M r) ^ 2)) +
            (4 * C_step + 12 * C_tail) / Real.sqrt (s : ℝ) := by
      intro r hr
      have h1 := trk31_sliceDFT_sub_syrTwistedDist_l1_le s r hs (Finset.mem_range.mp hr)
      have hθ := (centeredDFTAngle_abs_and_exp M r 0 (by dsimp [M]; omega)
        (Finset.mem_range.mp hr)).1
      have h2 := twisted_multiscale_l1_gaussian_bound hCs_pos hstep s hs (centeredDFTAngle M r) hθ
      have h4s : 4 * C_step / (s : ℝ) ≤ 4 * C_step / Real.sqrt (s : ℝ) := by
        refine div_le_div_of_nonneg_left (by positivity) hsqrt_pos ?_
        have hge1 : (1 : ℝ) ≤ Real.sqrt (s : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hs)
        nlinarith [Real.mul_self_sqrt hs_pos.le]
      have hadd_div : 4 * C_step / Real.sqrt (s : ℝ) + (12 * C_tail) / Real.sqrt (s : ℝ) =
          (4 * C_step + 12 * C_tail) / Real.sqrt (s : ℝ) := by ring
      linarith
    have havg :
        (1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
          ∑ w : ZMod (3 ^ s), ‖sliceDFT M (fun a => if a ∈ F then p a w else 0) r‖ ≤
        (12 + 4 * C_step + 12 * C_tail) / Real.sqrt (s : ℝ) := by
      have hg := dft_gaussian_sum_le s hs
      calc (1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
            ∑ w : ZMod (3 ^ s), ‖sliceDFT M (fun a => if a ∈ F then p a w else 0) r‖
          ≤ (1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
              (Real.exp (-((2 * (s : ℝ) / (9 * Real.pi ^ 2)) * (centeredDFTAngle M r) ^ 2)) +
                (4 * C_step + 12 * C_tail) / Real.sqrt (s : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hr_pt) (by positivity)
        _ = (1 / (M : ℝ)) * (∑ r ∈ Finset.range M,
              Real.exp (-((2 * (s : ℝ) / (9 * Real.pi ^ 2)) * (centeredDFTAngle M r) ^ 2))) +
              (4 * C_step + 12 * C_tail) / Real.sqrt (s : ℝ) := by
            rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            congr 1; field_simp [hM_pos.ne']
        _ ≤ 12 / Real.sqrt (s : ℝ) + (4 * C_step + 12 * C_tail) / Real.sqrt (s : ℝ) :=
            add_le_add hg le_rfl
        _ = (12 + 4 * C_step + 12 * C_tail) / Real.sqrt (s : ℝ) := by ring
    refine (hl2_le_l1.trans havg).trans ?_
    have hC3_ge : 2 * (12 + 4 * C_step + 12 * C_tail) ≤ C₃ := le_max_right _ _
    refine div_le_div_of_nonneg_right ?_ hsqrt_pos.le
    nlinarith [hMF_half, hC3_ge, hCs_pos, hCt_pos]

/-- **Uniform Modular Slice `L log L` Orlicz Bound (`modular_slice_orlicz_uniform_bound`):**
    Combines `kl_regularity_of_twisted_fourier_decay`, `syrSliceQ_central_variance_le_two_s`,
    `track_3_1_weighted_dft_collision_bound`, and `dft_parseval_and_weighted_fourier_tier3b_criteria.2`. -/
theorem modular_slice_orlicz_uniform_bound (hdec_all : AllLevelTwistedFourierDecay) :
    ∃ C_Orlicz : ℝ, 0 < C_Orlicz ∧ ∀ s : ℕ, 1 ≤ s →
      let M := 3 * s + 1
      let F := canonicalDriftSlice s
      let p := syrTupleJointLaw s M
      (∑ a ∈ F, syrSliceQ s F p a *
        ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
          let f := if syrSliceQ s F p a = 0 then 0 else (3 : ℝ) ^ s * p a w / syrSliceQ s F p a
          f * Real.log (1 + f))) ≤ C_Orlicz := by
  obtain ⟨C_KL, _, hKL⟩ := kl_regularity_of_twisted_fourier_decay hdec_all
  obtain ⟨C₃, hC3_pos, hC3⟩ := track_3_1_weighted_dft_collision_bound hdec_all
  let C_raw : ℝ := 1 + C_KL + 1 / Real.exp 1 + gibbsGaussianConst 2 + max 0 (Real.log C₃)
  let C_Orlicz : ℝ := max 1 C_raw
  refine ⟨C_Orlicz, by positivity, fun s hs => ?_⟩
  intro M F p
  have : NeZero (3 ^ s) := neZero_three_pow s
  have hpi_le : ∀ w : ZMod (3 ^ s), syrSlicePi s F p w ≤ stationarySyracuseMeasure s w := by
    intro w
    have hpart : (F.biUnion fun a =>
        (posTuplesLe s M).filter (fun ks => ks.sum = a ∧ foldSyrZMod s ks 0 = w)) ⊆
        (posTuplesLe s M).filter (fun ks => foldSyrZMod s ks 0 = w) := by
      intro ks hks
      rcases Finset.mem_biUnion.mp hks with ⟨_, _, hm⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2.2⟩
    have hdisj : (F : Set ℕ).PairwiseDisjoint
        (fun a => (posTuplesLe s M).filter (fun ks => ks.sum = a ∧ foldSyrZMod s ks 0 = w)) := by
      intro a₁ _ a₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro ks h1 h2; exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    dsimp [p]; unfold syrSlicePi syrTupleJointLaw
    rw [← Finset.sum_biUnion hdisj]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hpart (fun _ _ _ => by positivity)).trans
      ((Finset.sum_filter (fun ks => foldSyrZMod s ks 0 = w)
        (fun ks : List ℕ => (1 / 2 : ℝ) ^ ks.sum)).trans_le
        (stationarySyracuseMeasure_ge_posTuplesLe s M hs w))
  have hmass := (forward_markov_R_s_unifies_orlicz_bulk_and_cycle_atom.1 s M F).1
  have hcrit := (dft_parseval_and_weighted_fourier_tier3b_criteria).2
    s M 2 C₃ C_KL F p (stationarySyracuseMeasure s)
    hs (by dsimp [M]; omega) (by norm_num) hC3_pos (Finset.filter_subset _ _)
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    hpi_le (hKL s hs) hmass (syrSliceQ_central_variance_le_two_s s M F) (hC3 s hs)
  exact hcrit.2.trans (le_max_right 1 C_raw)

end
end PostTaoBridge.TwistedMultiscaleL1Decay

/- APAF Bioinformatics | Track31WeightedDFTCore.lean | Approved | 2026-12-07 -/
