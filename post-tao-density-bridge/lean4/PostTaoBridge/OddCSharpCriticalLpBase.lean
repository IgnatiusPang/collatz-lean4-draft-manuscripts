/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import PostTaoBridge.OddCPreExhaustionGreenBase

/-!
# Odd-`c` Sharp Critical `L^p` Slice Bounds, `L^{4/3}` Ratio Moment, & Split-Green Tail (`PT #255`)

Lifts the `L^{4/3}` slice-to-marginal ratio moment (`SliceLpRatioCancellation`) and the narrow-window
critical `L^p` (`p ∈ (1, 2)`) slice density and split-Green uniform-integrability tail bounds
(`SharpCriticalLpTransfer`) uniformly to every odd `c` with `3 ∤ c`, keeping all analytic constants
independent of `c` via `Equiv.sum_comp (mulOddCEquiv c s hc3)`:
1. `odd_c_modular_slice_ratio_l43_uniform_bound`: uniform `L^{4/3}` ratio moment across all `c : ℤ`
   with `c % 3 ≠ 0` and all `s ≥ 1`.
2. `odd_c_narrow_slice_uniform_lp_and_tail_of_bounds` and
   `odd_c_narrow_slice_uniform_lp_and_tail_bounds`: exact `c`-independent narrow-window `L^p` bound
   `≤ C_narrow` and complement Negative-Binomial tail `≤ C_nb * s^(-(η / 32))`.
3. `oddC_preOrlicz_syrGreenRNC_split_tail_bound`: splits `preOrlicz_syrGreenRNC_le_drift_sum` into
   `L^p`-controlled `G_core` (`a ∈ narrowDriftSlice η s`) and `L^1`-controlled `G_tail`.
-/

namespace PostTaoBridge.OddCSharpCriticalLpBase

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.SyracuseMutualInfoCriteria
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedMultiscaleL1Decay
open PostTaoBridge.SliceLpRatioCancellation
open PostTaoBridge.PreExhaustionCosetDriftWeight
open PostTaoBridge.PreExhaustionOrliczShellBridge
open PostTaoBridge.UnifiedSyracuseFrontierBridge
open PostTaoBridge.NegBinGaussianWindow
open PostTaoBridge.TwistedMultiscaleDiffL1
open PostTaoBridge.TwistedDifferenceLpEnvelope
open PostTaoBridge.SharpCriticalLpTransfer
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCPreExhaustionGreenBase

noncomputable section

/-! ## 1. `mulOddCEquiv` Invariance Helpers -/

lemma odd_c_modularSliceDensityC_lp_sum_eq (c : ℤ) (s a : ℕ) (hc3 : c % 3 ≠ 0) (p : ℝ) :
    ∑ w : ZMod (3 ^ s), (modularSliceDensityC c s a w) ^ p =
      ∑ w : ZMod (3 ^ s), (modularSliceDensity s a w) ^ p := by
  let e := mulOddCEquiv c s hc3
  rw [← Equiv.sum_comp e (fun w => (modularSliceDensityC c s a w) ^ p)]
  refine Finset.sum_congr rfl fun w _ => ?_
  change (modularSliceDensityC c s a ((c : ZMod (3 ^ s)) * w)) ^ p = _
  rw [modularSliceDensityC_mul c s a hc3 w]

lemma odd_c_syrSliceQ_sum_eq (c : ℤ) (s : ℕ) (hc3 : c % 3 ≠ 0) (S : Finset ℕ) :
    ∑ a ∈ S, syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLawC c s (3 * s + 1)) a =
      ∑ a ∈ S, syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a :=
  Finset.sum_congr rfl fun a _ => syrSliceQ_odd_c_eq c s (3 * s + 1) a hc3 (canonicalDriftSlice s)

lemma odd_c_modularSliceDensityC_avg_le_one (c : ℤ) (s a : ℕ) :
    (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), modularSliceDensityC c s a w ≤ 1 := by
  have : NeZero (3 ^ s) := ⟨pow_ne_zero s (by decide)⟩
  let F := canonicalDriftSlice s
  let lawC := syrTupleJointLawC c s (3 * s + 1)
  by_cases hq0 : syrSliceQ s F lawC a = 0
  · have hf0 : ∀ w : ZMod (3 ^ s), modularSliceDensityC c s a w = 0 := fun w => by
      unfold modularSliceDensityC
      change (if syrSliceQ s F lawC a = 0 then 0 else _) = 0
      simp [hq0]
    simp [hf0]
  · have hsum_eq : ∑ w : ZMod (3 ^ s), modularSliceDensityC c s a w = (3 : ℝ) ^ s := by
      have hterm : ∀ w : ZMod (3 ^ s),
          modularSliceDensityC c s a w = (3 : ℝ) ^ s * lawC a w / syrSliceQ s F lawC a := by
        intro w; unfold modularSliceDensityC
        change (if syrSliceQ s F lawC a = 0 then 0 else _) = _
        simp [hq0]; rfl
      rw [Finset.sum_congr rfl fun w _ => hterm w, ← Finset.sum_div, ← Finset.mul_sum]
      change (3 : ℝ) ^ s * syrSliceQ s F lawC a / syrSliceQ s F lawC a = (3 : ℝ) ^ s
      field_simp [hq0]
    rw [hsum_eq, one_div, inv_mul_cancel₀ (by positivity : (3 : ℝ) ^ s ≠ 0)]

/-! ## 2. Odd-`c` `L^{4/3}` Slice-to-Marginal Ratio Moment -/

/-- Uniform `L^{4/3}` slice-to-marginal ratio moment bound for every `c : ℤ` with `3 ∤ c`,
with constant `C_ratio` independent of `c`. -/
theorem odd_c_modular_slice_ratio_l43_uniform_bound (hdec_all : AllLevelTwistedFourierDecay) :
    ∃ C_ratio : ℝ, 0 < C_ratio ∧ ∀ (c : ℤ), c % 3 ≠ 0 → ∀ s : ℕ, 1 ≤ s →
      let M := 3 * s + 1
      let F := canonicalDriftSlice s
      let p := syrTupleJointLawC c s M
      (∑ a ∈ F, ∑ w : ZMod (3 ^ s),
        if syrSliceQ s F p a = 0 ∨ syrSlicePi s F p w = 0 then 0
        else p a w * (p a w / (syrSliceQ s F p a * syrSlicePi s F p w)) ^ ((1 / 3 : ℝ))) ≤
        C_ratio := by
  obtain ⟨C_ratio, hCr_pos, hCr⟩ := modular_slice_ratio_l43_uniform_bound hdec_all
  refine ⟨C_ratio, hCr_pos, fun c hc3 s hs => ?_⟩
  let M := 3 * s + 1
  let F := canonicalDriftSlice s
  let pC := syrTupleJointLawC c s M
  let p1 := syrTupleJointLaw s M
  let e := mulOddCEquiv c s hc3
  have hsum_eq :
      (∑ a ∈ F, ∑ w : ZMod (3 ^ s),
        if syrSliceQ s F pC a = 0 ∨ syrSlicePi s F pC w = 0 then 0
        else pC a w * (pC a w / (syrSliceQ s F pC a * syrSlicePi s F pC w)) ^ ((1 / 3 : ℝ))) =
      ∑ a ∈ F, ∑ w : ZMod (3 ^ s),
        if syrSliceQ s F p1 a = 0 ∨ syrSlicePi s F p1 w = 0 then 0
        else p1 a w * (p1 a w / (syrSliceQ s F p1 a * syrSlicePi s F p1 w)) ^ ((1 / 3 : ℝ)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun w _ => ?_
    change (if syrSliceQ s F pC a = 0 ∨ syrSlicePi s F pC ((c : ZMod (3 ^ s)) * w) = 0 then 0
      else pC a ((c : ZMod (3 ^ s)) * w) *
        (pC a ((c : ZMod (3 ^ s)) * w) /
          (syrSliceQ s F pC a * syrSlicePi s F pC ((c : ZMod (3 ^ s)) * w))) ^ ((1 / 3 : ℝ))) = _
    have hq_eq : syrSliceQ s F pC a = syrSliceQ s F p1 a := syrSliceQ_odd_c_eq c s M a hc3 F
    have hpi_eq : syrSlicePi s F pC ((c : ZMod (3 ^ s)) * w) = syrSlicePi s F p1 w :=
      syrSlicePi_odd_c_mul c s M hc3 F w
    have hp_eq : pC a ((c : ZMod (3 ^ s)) * w) = p1 a w := syrTupleJointLawC_mul c s M a hc3 w
    rw [hq_eq, hpi_eq, hp_eq]
  dsimp only
  exact hsum_eq.le.trans (hCr s hs)

/-! ## 3. Odd-`c` Narrow-Window Uniform `L^p` Bound & Complement Tail -/

theorem odd_c_narrow_slice_uniform_lp_and_tail_of_bounds
    (p : ℝ) (hp1 : 1 < p) (hp2 : p < 2)
    (C_stat : ℝ) (hCs_pos : 0 < C_stat)
    (h_stat : ∀ s : ℕ, 1 ≤ s →
      (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
        ((3 : ℝ) ^ s * stationarySyracuseMeasure s w) ^ p ≤ C_stat)
    (C_env : ℝ) (hCe_pos : 0 < C_env)
    (h_env : let η : ℝ := (2 - p) / (4 * p ^ 2); ∀ s : ℕ, 16 ≤ s →
      ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
        ((3 : ℝ) ^ s * syrSliceDiffEnvelope s w) ^ p) ^ (1 / p) ≤
        C_env * (s : ℝ) ^ (-(1 / 2 : ℝ) - η)) :
    let η : ℝ := (2 - p) / (4 * p ^ 2)
    let C_narrow : ℝ := (C_stat ^ (1 / p) + 30 * C_env) ^ p
    ∃ s₀ : ℕ, 256 ≤ s₀ ∧ ∃ C_nb : ℝ, 0 < C_nb ∧
      ∀ (c : ℤ), c % 3 ≠ 0 → ∀ s : ℕ, s₀ ≤ s →
        (∀ a ∈ narrowDriftSlice η s,
          (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (modularSliceDensityC c s a w) ^ p ≤ C_narrow) ∧
        (∑ a ∈ canonicalDriftSlice s \ narrowDriftSlice η s,
          syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLawC c s (3 * s + 1)) a ≤
            C_nb * (s : ℝ) ^ (-(η / 32))) := by
  intro η C_narrow
  obtain ⟨s₀, hs0_256, C_nb, hCnb_pos, hbd⟩ :=
    narrow_slice_uniform_lp_and_tail_of_bounds p hp1 hp2 C_stat hCs_pos h_stat C_env hCe_pos h_env
  refine ⟨s₀, hs0_256, C_nb, hCnb_pos, fun c hc3 s hs => ?_⟩
  obtain ⟨hlp, htail⟩ := hbd s hs
  refine ⟨fun a ha => ?_, ?_⟩
  · rw [odd_c_modularSliceDensityC_lp_sum_eq c s a hc3 p]
    exact hlp a ha
  · rw [odd_c_syrSliceQ_sum_eq c s hc3]
    exact htail

theorem odd_c_narrow_slice_uniform_lp_and_tail_bounds
    (hdec_all : AllLevelTwistedFourierDecay)
    (p : ℝ) (hp1 : 1 < p) (hp2 : p < 2) :
    let η : ℝ := (2 - p) / (4 * p ^ 2)
    ∃ s₀ : ℕ, 256 ≤ s₀ ∧ ∃ C_narrow : ℝ, 0 < C_narrow ∧ ∃ C_nb : ℝ, 0 < C_nb ∧
      ∀ (c : ℤ), c % 3 ≠ 0 → ∀ s : ℕ, s₀ ≤ s →
        (∀ a ∈ narrowDriftSlice η s,
          (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (modularSliceDensityC c s a w) ^ p ≤ C_narrow) ∧
        (∑ a ∈ canonicalDriftSlice s \ narrowDriftSlice η s,
          syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLawC c s (3 * s + 1)) a ≤
            C_nb * (s : ℝ) ^ (-(η / 32))) := by
  intro η
  obtain ⟨s₀, hs0_256, C_narrow, hCn_pos, C_nb, hCnb_pos, hbd⟩ :=
    narrow_slice_uniform_lp_and_tail_bounds hdec_all p hp1 hp2
  refine ⟨s₀, hs0_256, C_narrow, hCn_pos, C_nb, hCnb_pos, fun c hc3 s hs => ?_⟩
  obtain ⟨hlp, htail⟩ := hbd s hs
  refine ⟨fun a ha => ?_, ?_⟩
  · rw [odd_c_modularSliceDensityC_lp_sum_eq c s a hc3 p]
    exact hlp a ha
  · rw [odd_c_syrSliceQ_sum_eq c s hc3]
    exact htail

/-! ## 4. Odd-`c` Split-Green Uniform-Integrability Tail Bound -/

private lemma oddC_ui_tail_split_le {g a b M p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hle : g ≤ a + b) (hM : 0 < M) (hp : 1 < p) :
    (if M < g then g else 0) ≤ ((2 : ℝ) ^ p / M ^ (p - 1)) * a ^ p + 2 * b := by
  split_ifs with hMg
  · by_cases hab : a ≤ b
    · have : g ≤ 2 * b := by linarith
      exact this.trans (le_add_of_nonneg_left (by positivity))
    · have hba : b < a := lt_of_not_ge hab
      have ha_pos : 0 < a := lt_of_le_of_lt hb hba
      have hpow1 : 1 ≤ (2 * a / M) ^ (p - 1) :=
        Real.one_le_rpow ((one_le_div hM).mpr (by linarith)) (sub_nonneg.mpr hp.le)
      have h2 : (2 : ℝ) * (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p := by
        conv_lhs => lhs; rw [← Real.rpow_one (2 : ℝ)]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      have hap : a * a ^ (p - 1) = a ^ p := by
        conv_lhs => lhs; rw [← Real.rpow_one a]
        rw [← Real.rpow_add ha_pos]; congr 1; ring
      have hcore : g ≤ ((2 : ℝ) ^ p / M ^ (p - 1)) * a ^ p :=
        calc g ≤ 2 * a := by linarith
          _ = (2 * a) * 1 := (mul_one _).symm
          _ ≤ (2 * a) * (2 * a / M) ^ (p - 1) := mul_le_mul_of_nonneg_left hpow1 (by positivity)
          _ = ((2 * (2 : ℝ) ^ (p - 1)) * (a * a ^ (p - 1))) / M ^ (p - 1) := by
              rw [Real.div_rpow (by positivity) hM.le, Real.mul_rpow (by norm_num) ha_pos.le]; ring
          _ = ((2 : ℝ) ^ p / M ^ (p - 1)) * a ^ p := by rw [h2, hap]; ring
      exact hcore.trans (le_add_of_nonneg_right (by positivity))
  · positivity

private lemma oddC_harmonic_bin_mod_avg
    (K s a : ℕ) (hK : 2000 ≤ K) (g : ZMod (3 ^ s) → ℝ) (hg : ∀ w, 0 ≤ g w) :
    let N := 2 ^ (K + 1) - 1
    let W := preExhaustionWindow K
    ∑ y ∈ Finset.Icc 1 N, (driftWeight K s a y * g (y : ZMod (3 ^ s))) / ((y : ℝ) * logNorm N) ≤
      (12 / (W.card : ℝ)) * syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a *
        ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), g w) := by
  intro N W
  have : NeZero (3 ^ s) := ⟨pow_ne_zero s (by decide)⟩
  have hN1 : 1 ≤ N := by
    have : 2 ≤ 2 ^ (K + 1) := Nat.le_self_pow (by omega) 2
    dsimp [N]; omega
  have hLN_pos : 0 < logNorm N := oddC_logNorm_pos N hN1
  have hW_pos : (0 : ℝ) < (W.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (preExhaustion_goodSeeds_invariants K (by omega)).1)
  let F := canonicalDriftSlice s
  let law := syrTupleJointLaw s (3 * s + 1)
  have hfilt_eq :
      ∑ y ∈ Finset.Icc 1 N, (driftWeight K s a y * g (y : ZMod (3 ^ s))) / ((y : ℝ) * logNorm N) =
        (4 / (W.card : ℝ)) * syrSliceQ s F law a *
          ∑ y ∈ (Finset.Icc 1 N).filter (inHarmonicBin K s a), g (y : ZMod (3 ^ s)) * (1 / (y : ℝ)) := by
    have hterm : ∀ y ∈ Finset.Icc 1 N,
        (driftWeight K s a y * g (y : ZMod (3 ^ s))) / ((y : ℝ) * logNorm N) =
          if inHarmonicBin K s a y then
            (4 / (W.card : ℝ)) * syrSliceQ s F law a * (g (y : ZMod (3 ^ s)) * (1 / (y : ℝ)))
          else 0 := fun y _ => by
      unfold driftWeight; split_ifs
      · rw [show 2 ^ (K + 1) - 1 = N from rfl, show preExhaustionWindow K = W from rfl]
        dsimp only [F, law]; field_simp [hLN_pos.ne', hW_pos.ne']
      · simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.mul_sum]
  rw [hfilt_eq]
  have hpart_w : (Finset.Icc 1 N).filter (inHarmonicBin K s a) =
      Finset.univ.biUnion fun w : ZMod (3 ^ s) =>
        (Finset.Icc 1 N).filter (fun y => inHarmonicBin K s a y ∧ (y : ZMod (3 ^ s)) = w) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨_, h.1, h.2, rfl⟩, fun ⟨_, h1, h2, _⟩ => ⟨h1, h2⟩⟩
  have hdisj_w : ((Finset.univ : Finset (ZMod (3 ^ s))) : Set (ZMod (3 ^ s))).PairwiseDisjoint
      (fun w => (Finset.Icc 1 N).filter (fun y => inHarmonicBin K s a y ∧ (y : ZMod (3 ^ s)) = w)) := by
    intro u _ v _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro y hu hv; exact hne ((Finset.mem_filter.mp hu).2.2.symm.trans (Finset.mem_filter.mp hv).2.2)
  have hw_sum : ∑ y ∈ (Finset.Icc 1 N).filter (inHarmonicBin K s a), g (y : ZMod (3 ^ s)) * (1 / (y : ℝ)) ≤
      (3 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), g w := by
    rw [hpart_w, Finset.sum_biUnion hdisj_w, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    have hconst : ∑ y ∈ (Finset.Icc 1 N).filter (fun y => inHarmonicBin K s a y ∧ (y : ZMod (3 ^ s)) = w),
          g (y : ZMod (3 ^ s)) * (1 / (y : ℝ)) =
        g w * ∑ y ∈ (Finset.Icc 1 N).filter (fun y => inHarmonicBin K s a y ∧ (y : ZMod (3 ^ s)) = w),
          (1 / (y : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2.2]
    rw [hconst, mul_comm (3 / (3 : ℝ) ^ s) (g w)]
    exact mul_le_mul_of_nonneg_left (preOrlicz_mod_three_pow_harmonic_le K s a N w) (hg w)
  have hq_nn : 0 ≤ syrSliceQ s F law a :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  calc (4 / (W.card : ℝ)) * syrSliceQ s F law a *
        ∑ y ∈ (Finset.Icc 1 N).filter (inHarmonicBin K s a), g (y : ZMod (3 ^ s)) * (1 / (y : ℝ))
      ≤ (4 / (W.card : ℝ)) * syrSliceQ s F law a * ((3 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), g w) :=
        mul_le_mul_of_nonneg_left hw_sum (by positivity)
    _ = (12 / (W.card : ℝ)) * syrSliceQ s F law a * ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), g w) := by ring

lemma oddC_preOrlicz_syrGreenRNC_split_tail_bound
    {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (p η C_narrow C_nb : ℝ) (s₀ K : ℕ) (hp1 : 1 < p) (hη0 : 0 < η)
    (hCn : 0 < C_narrow) (hCnb : 0 < C_nb)
    (hK : oddCPreExhaustionFloor c ≤ K) (hKs0 : 10 * s₀ ≤ K)
    (hcore_lp : ∀ s : ℕ, s₀ ≤ s → ∀ a ∈ narrowDriftSlice η s,
      (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (modularSliceDensityC (c : ℤ) s a w) ^ p ≤ C_narrow)
    (htail_nb : ∀ s : ℕ, s₀ ≤ s →
      ∑ a ∈ canonicalDriftSlice s \ narrowDriftSlice η s,
        syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLawC (c : ℤ) s (3 * s + 1)) a ≤
          C_nb * (s : ℝ) ^ (-(η / 32)))
    (M : ℝ) (hM : 0 < M) :
    let N := 2 ^ (K + 1) - 1
    let A := preExhaustionGoodSeedsC c K
    let W := preExhaustionWindow K
    syrGreenUITailC c K N A W M ≤
      ((2 : ℝ) ^ p / M ^ (p - 1)) * (12 * (30000 : ℝ) ^ (p - 1) * C_narrow) +
        24 * C_nb * (20 : ℝ) ^ (η / 32) * (K : ℝ) ^ (-(η / 32)) := by
  intro N A W
  have hK2000 : 2000 ≤ K := le_trans (le_max_left _ _) hK
  have hK_not : ¬ K < 2000 := by omega
  have hc3Z : (c : ℤ) % 3 ≠ 0 := by omega
  have hN1 : 1 ≤ N := by
    have : 2 ≤ 2 ^ (K + 1) := Nat.le_self_pow (by omega) 2
    dsimp [N]; omega
  have hLN_pos : 0 < logNorm N := oddC_logNorm_pos N hN1
  have hW_pos : (0 : ℝ) < (W.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (preExhaustionGoodSeedsC_invariants (c := c) hK).1)
  let G_core : ℕ → ℝ := fun y => ∑ s ∈ W, ∑ a ∈ narrowDriftSlice η s,
    driftWeight K s a y * modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s))
  let G_tail : ℕ → ℝ := fun y => ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s \ narrowDriftSlice η s,
    driftWeight K s a y * modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s))
  have hsplit_rn : ∀ y ∈ Finset.Icc 1 N, syrGreenRNC c K N A W y ≤ G_core y + G_tail y := fun y hy => by
    have hg := preOrlicz_syrGreenRNC_le_drift_sum hc_odd hc3 hK (Finset.mem_Icc.mp hy).1
    have hrow : ∀ s ∈ W,
        ∑ a ∈ canonicalDriftSlice s, driftWeight K s a y * modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s)) =
          (∑ a ∈ narrowDriftSlice η s,
            driftWeight K s a y * modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s))) +
          ∑ a ∈ canonicalDriftSlice s \ narrowDriftSlice η s,
            driftWeight K s a y * modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s)) := fun s _ =>
      (Finset.sum_sdiff (Finset.filter_subset _ _)).symm.trans (add_comm _ _)
    exact hg.trans_eq (by rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib])
  have hui_split : syrGreenUITailC c K N A W M ≤
      ((2 : ℝ) ^ p / M ^ (p - 1)) * (∑ y ∈ Finset.Icc 1 N, (G_core y) ^ p / ((y : ℝ) * logNorm N)) +
        2 * ∑ y ∈ Finset.Icc 1 N, G_tail y / ((y : ℝ) * logNorm N) := by
    have hpt : ∀ y ∈ Finset.Icc 1 N,
        (if M < syrGreenRNC c K N A W y then syrGreenRNC c K N A W y / ((y : ℝ) * logNorm N) else 0) ≤
          ((2 : ℝ) ^ p / M ^ (p - 1)) * ((G_core y) ^ p / ((y : ℝ) * logNorm N)) +
            2 * (G_tail y / ((y : ℝ) * logNorm N)) := fun y hy => by
      have hden_pos : 0 < (y : ℝ) * logNorm N := mul_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hy).1) hLN_pos
      have hgc_nn : 0 ≤ G_core y := Finset.sum_nonneg fun s _ =>
        Finset.sum_nonneg fun a _ => mul_nonneg (oddC_driftWeight_nonneg K s a y)
          (modularSliceDensityC_nonneg (c : ℤ) s a _)
      have hgt_nn : 0 ≤ G_tail y := Finset.sum_nonneg fun s _ =>
        Finset.sum_nonneg fun a _ => mul_nonneg (oddC_driftWeight_nonneg K s a y)
          (modularSliceDensityC_nonneg (c : ℤ) s a _)
      have hdiv := div_le_div_of_nonneg_right
        (oddC_ui_tail_split_le hgc_nn hgt_nn (hsplit_rn y hy) hM hp1) hden_pos.le
      have hite_div : (if M < syrGreenRNC c K N A W y then syrGreenRNC c K N A W y else 0) /
            ((y : ℝ) * logNorm N) =
          if M < syrGreenRNC c K N A W y then syrGreenRNC c K N A W y / ((y : ℝ) * logNorm N) else 0 := by
        split_ifs <;> simp
      rw [hite_div] at hdiv; exact hdiv.trans_eq (by ring)
    unfold syrGreenUITailC; rw [Finset.sum_filter]
    calc _ ≤ ∑ y ∈ Finset.Icc 1 N, (((2 : ℝ) ^ p / M ^ (p - 1)) * ((G_core y) ^ p / ((y : ℝ) * logNorm N)) +
            2 * (G_tail y / ((y : ℝ) * logNorm N))) := Finset.sum_le_sum hpt
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hcore_bd : ∑ y ∈ Finset.Icc 1 N, (G_core y) ^ p / ((y : ℝ) * logNorm N) ≤
      12 * (30000 : ℝ) ^ (p - 1) * C_narrow := by
    have hpt_y : ∀ y ∈ Finset.Icc 1 N, (G_core y) ^ p ≤
        (30000 : ℝ) ^ (p - 1) * ∑ s ∈ W, ∑ a ∈ narrowDriftSlice η s,
          driftWeight K s a y * (modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s))) ^ p := fun y _ => by
      let idx := W.sigma (narrowDriftSlice η)
      have hω_sum : ∑ p_sa ∈ idx, driftWeight K p_sa.1 p_sa.2 y ≤ 30000 := by
        rw [Finset.sum_sigma]
        exact (Finset.sum_le_sum fun s _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun _ _ _ => oddC_driftWeight_nonneg K s _ y).trans
          (drift_weight_sum_uniform_bound K y hK2000)
      have hj := sliceLp_rpow_omega_jensen idx (fun p_sa => driftWeight K p_sa.1 p_sa.2 y)
        (fun p_sa => modularSliceDensityC (c : ℤ) p_sa.1 p_sa.2 (y : ZMod (3 ^ p_sa.1)))
        30000 p (by norm_num) hp1.le (fun _ _ => oddC_driftWeight_nonneg K _ _ y) hω_sum
        (fun _ _ => modularSliceDensityC_nonneg (c : ℤ) _ _ _)
      rw [Finset.sum_sigma, Finset.sum_sigma] at hj; exact hj
    have hswap : ∑ y ∈ Finset.Icc 1 N, (G_core y) ^ p / ((y : ℝ) * logNorm N) ≤
        (30000 : ℝ) ^ (p - 1) * ∑ s ∈ W, ∑ a ∈ narrowDriftSlice η s, ∑ y ∈ Finset.Icc 1 N,
          (driftWeight K s a y * (modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s))) ^ p) /
            ((y : ℝ) * logNorm N) := by
      have h1 : ∑ y ∈ Finset.Icc 1 N, (G_core y) ^ p / ((y : ℝ) * logNorm N) ≤
          (30000 : ℝ) ^ (p - 1) * ∑ y ∈ Finset.Icc 1 N,
            (∑ s ∈ W, ∑ a ∈ narrowDriftSlice η s,
              driftWeight K s a y * (modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s))) ^ p) /
              ((y : ℝ) * logNorm N) := by
        calc _ ≤ ∑ y ∈ Finset.Icc 1 N, ((30000 : ℝ) ^ (p - 1) * ∑ s ∈ W, ∑ a ∈ narrowDriftSlice η s,
                driftWeight K s a y * (modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s))) ^ p) /
                ((y : ℝ) * logNorm N) :=
              Finset.sum_le_sum fun y hy => div_le_div_of_nonneg_right (hpt_y y hy)
                (mul_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hy).1) hLN_pos).le
          _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      refine h1.trans_eq ?_; congr 1
      simp_rw [Finset.sum_div]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hs_bd : ∀ s ∈ W, ∑ a ∈ narrowDriftSlice η s, ∑ y ∈ Finset.Icc 1 N,
        (driftWeight K s a y * (modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s))) ^ p) /
          ((y : ℝ) * logNorm N) ≤ (12 / (W.card : ℝ)) * C_narrow := fun s hs => by
      have hs_s0 : s₀ ≤ s := by
        simp only [W, preExhaustionWindow, hK_not, ↓reduceIte, Finset.mem_Icc] at hs; omega
      have ha_bd : ∀ a ∈ narrowDriftSlice η s, ∑ y ∈ Finset.Icc 1 N,
          (driftWeight K s a y * (modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s))) ^ p) /
            ((y : ℝ) * logNorm N) ≤
          (12 / (W.card : ℝ)) * syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a *
            C_narrow := fun a ha =>
        (oddC_harmonic_bin_mod_avg K s a hK2000
          (fun w => (modularSliceDensityC (c : ℤ) s a w) ^ p)
          (fun w => Real.rpow_nonneg (modularSliceDensityC_nonneg (c : ℤ) s a w) p)).trans
          (mul_le_mul_of_nonneg_left (hcore_lp s hs_s0 a ha) (by
            have : 0 ≤ syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a :=
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
            positivity))
      have hq_sub : ∑ a ∈ narrowDriftSlice η s,
          syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity).trans
          (forward_markov_R_s_unifies_orlicz_bulk_and_cycle_atom.1 s (3 * s + 1)
            (canonicalDriftSlice s)).1
      calc _ ≤ ∑ a ∈ narrowDriftSlice η s, (12 / (W.card : ℝ)) *
              syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a * C_narrow :=
            Finset.sum_le_sum ha_bd
        _ = (12 / (W.card : ℝ)) * C_narrow * ∑ a ∈ narrowDriftSlice η s,
              syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (12 / (W.card : ℝ)) * C_narrow := by
            have := mul_le_mul_of_nonneg_left hq_sub (by positivity : 0 ≤ (12 / (W.card : ℝ)) * C_narrow)
            linarith
    calc _ ≤ (30000 : ℝ) ^ (p - 1) * ∑ _s ∈ W, (12 / (W.card : ℝ)) * C_narrow :=
          hswap.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hs_bd) (by positivity))
      _ = 12 * (30000 : ℝ) ^ (p - 1) * C_narrow := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hW_pos.ne']
  have htail_bd : ∑ y ∈ Finset.Icc 1 N, G_tail y / ((y : ℝ) * logNorm N) ≤
      12 * C_nb * (20 : ℝ) ^ (η / 32) * (K : ℝ) ^ (-(η / 32)) := by
    have hswap : ∑ y ∈ Finset.Icc 1 N, G_tail y / ((y : ℝ) * logNorm N) =
        ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s \ narrowDriftSlice η s, ∑ y ∈ Finset.Icc 1 N,
          (driftWeight K s a y * modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s))) /
            ((y : ℝ) * logNorm N) := by
      dsimp [G_tail]; simp_rw [Finset.sum_div]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hs_bd : ∀ s ∈ W, ∑ a ∈ canonicalDriftSlice s \ narrowDriftSlice η s, ∑ y ∈ Finset.Icc 1 N,
        (driftWeight K s a y * modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s))) /
          ((y : ℝ) * logNorm N) ≤
        (12 / (W.card : ℝ)) * (C_nb * (20 : ℝ) ^ (η / 32) * (K : ℝ) ^ (-(η / 32))) := fun s hs => by
      have hs_mem := hs
      simp only [W, preExhaustionWindow, hK_not, ↓reduceIte, Finset.mem_Icc] at hs_mem
      have hs_s0 : s₀ ≤ s := by omega
      have hK_20s : (K : ℝ) / 20 ≤ (s : ℝ) := by
        have hR : (K : ℝ) ≤ 20 * (s : ℝ) := by exact_mod_cast (show K ≤ 20 * s by omega)
        linarith
      have hpow_k : (s : ℝ) ^ (-(η / 32)) ≤ (20 : ℝ) ^ (η / 32) * (K : ℝ) ^ (-(η / 32)) :=
        (Real.rpow_le_rpow_of_nonpos (by positivity) hK_20s (by linarith)).trans_eq (by
          rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num),
            ← Real.rpow_neg_one 20, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 20), mul_comm,
            show (-1 : ℝ) * -(η / 32) = η / 32 by ring])
      have ha_bd : ∀ a ∈ canonicalDriftSlice s \ narrowDriftSlice η s, ∑ y ∈ Finset.Icc 1 N,
          (driftWeight K s a y * modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s))) /
            ((y : ℝ) * logNorm N) ≤
          (12 / (W.card : ℝ)) * syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLawC (c : ℤ) s (3 * s + 1)) a := by
        intro a _
        have hq_nn : 0 ≤ syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
        rw [syrSliceQ_odd_c_eq (c : ℤ) s (3 * s + 1) a hc3Z (canonicalDriftSlice s)]
        have hstep := oddC_harmonic_bin_mod_avg K s a hK2000
          (fun w => modularSliceDensityC (c : ℤ) s a w)
          (fun w => modularSliceDensityC_nonneg (c : ℤ) s a w)
        have hc_nn : 0 ≤ (12 / (W.card : ℝ)) *
            syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a :=
          mul_nonneg (div_nonneg (by norm_num) hW_pos.le) hq_nn
        exact hstep.trans (mul_le_of_le_one_right hc_nn (odd_c_modularSliceDensityC_avg_le_one (c : ℤ) s a))
      calc _ ≤ ∑ a ∈ canonicalDriftSlice s \ narrowDriftSlice η s, (12 / (W.card : ℝ)) *
              syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLawC (c : ℤ) s (3 * s + 1)) a :=
            Finset.sum_le_sum ha_bd
        _ = (12 / (W.card : ℝ)) * ∑ a ∈ canonicalDriftSlice s \ narrowDriftSlice η s,
              syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLawC (c : ℤ) s (3 * s + 1)) a :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (12 / (W.card : ℝ)) * (C_nb * (s : ℝ) ^ (-(η / 32))) :=
            mul_le_mul_of_nonneg_left (htail_nb s hs_s0) (by positivity)
        _ ≤ (12 / (W.card : ℝ)) * (C_nb * ((20 : ℝ) ^ (η / 32) * (K : ℝ) ^ (-(η / 32)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_k hCnb.le) (by positivity)
        _ = (12 / (W.card : ℝ)) * (C_nb * (20 : ℝ) ^ (η / 32) * (K : ℝ) ^ (-(η / 32))) := by ring
    calc _ = _ := hswap
      _ ≤ ∑ _s ∈ W, (12 / (W.card : ℝ)) * (C_nb * (20 : ℝ) ^ (η / 32) * (K : ℝ) ^ (-(η / 32))) :=
          Finset.sum_le_sum hs_bd
      _ = 12 * C_nb * (20 : ℝ) ^ (η / 32) * (K : ℝ) ^ (-(η / 32)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hW_pos.ne']
  have h1 := mul_le_mul_of_nonneg_left hcore_bd (by positivity : 0 ≤ (2 : ℝ) ^ p / M ^ (p - 1))
  have h2 := mul_le_mul_of_nonneg_left htail_bd (by norm_num : (0 : ℝ) ≤ 2)
  linarith

end
end PostTaoBridge.OddCSharpCriticalLpBase

/- APAF Bioinformatics | OddCSharpCriticalLpBase.lean | Approved | 2026-12-26 -/
