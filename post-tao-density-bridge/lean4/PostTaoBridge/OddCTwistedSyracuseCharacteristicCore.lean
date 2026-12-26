/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.TwistedSyracuseCharacteristic
import PostTaoBridge.OddCSyracuseMutualInfoCriteriaCore
import PostTaoBridge.OddCSubcriticalLpGreenTauberianCore

/-!
# Odd-`c` Twisted Syracuse Characteristic, Gibbs Entropy, & Weighted Fourier Criteria (`PT #282`)

Universal odd-`c` (`c : ℤ`, `c % 3 ≠ 0`) lift of `TwistedSyracuseCharacteristic`
(`Campaign 15 Phase 4B`), building directly on `OddCSyracuseMutualInfoCriteriaCore` (`PT #281`) and
reusing `twisted_geometric_characteristic_modulus_and_gaussian_decay`,
`slice_halving_gibbs_gaussian_entropy_bound`, `dft_parseval_and_weighted_fourier_tier3b_criteria`,
`syrTwistedDistC_mul`, `syrTwistedDist_zero_eq_stationarySyracuseMeasure`,
`syracTwistedCharAtC_eq`, `sliceDFT_odd_c_mul`, `syrSlicePi_odd_c_mul`, `syrSliceQ_odd_c_eq`,
`three_dvd_mul_val_of_pos`, `syrUniformKL_odd_c_eq`, `mulLpPhi`, and
`syracuse_ifs_lp_phase_transition_odd_c_vs_five_foil` with zero cloned helpers:

1. **`twisted_geometric_characteristic_and_odd_c_invariance` (`Section 1`):**
   Records the geometric series, exact squared modulus `1 / (5 - 4 * cos θ)`, and sub-Gaussian
   decay `exp(-8 θ^2 / (9 π^2))` of `twistedStepChar θ`, proves exact `θ = 0` agreement
   `syrTwistedDistC c s 0 w = (stationarySyracuseMeasureC c s w : ℂ)` and `mulOddCEquiv` scaling
   invariance of `syracTwistedCharAtC`, `syrTwistedDistC`, and `sliceDFT` across all `c % 3 ≠ 0`,
   and proves the universal `c = 3` twisted collapse `syrTwistedDistC_c3_support`.
2. **`slice_halving_gibbs_gaussian_entropy_bound_odd_c` (`Section 2`):**
   Shell-free discrete Gaussian partition bound `(8 * √V + 8) * √s` and mass-proportional Gibbs
   entropy bound `syrSliceEntropyA ≤ (M_F / 2) * log s + gibbsGaussianConst V` directly on
   `syrTupleJointLawC c s M` with `c`-independent variance threshold `V * s`.
3. **`dft_parseval_and_weighted_fourier_tier3b_criteria_odd_c` (`Section 3`):**
   Finite-`M` DFT Parseval identity, `mulOddCEquiv` invariance of the weighted DFT collision sum,
   and constant-insensitive weighted Fourier `L^2` collision bounds yielding uniform
   `s`- and `c`-independent `syrSliceMI` and conditional-density `L log L` Orlicz slice bounds on
   `syrTupleJointLawC c s M`.
4. **`twisted_char_five_slope_and_c3_collapse_witness` (`Section 4`):**
   Contrasts `a = 3` (`twistedStepChar 0 = 1`, `‖twistedStepChar π‖^2 = 1 / 9`,
   `syracuseLpPhi (3 / 2) < 1`) with the `5x + 1` slope foil (`mulLpPhi 5 2 = 5 / 3 > 1` and
   `1 < mulLpPhi 5 p` for all `p > 1`), gives an exact non-vacuity attainment of the weighted
   Fourier criterion at `s = 1, M = 2, F = {1, 2}, V = 1, C₃ = 1` for both `c = 5` and `c = -1`,
   separates `c = 3` twisted collapse (`syrTwistedDistC 3 1 θ 1 = 0` for all `θ : ℝ`, against
   `syrTwistedDistC 5 1 0 1 = 2 / 3`), and includes `3x + 5` trap-cycle and even-`c` (`c = 2`)
   witnesses.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCTwistedSyracuseCharacteristicCore

open scoped BigOperators Classical
open Real Complex
open PostTaoBridge.SyracuseKLRegularity
open PostTaoBridge.SyracuseMutualInfoCriteria
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.SubcriticalLpGreenTauberianBridge
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCStationaryMomentsAndCheckpointCore
open PostTaoBridge.OddCSyracuseKLRegularityCore
open PostTaoBridge.OddCSubcriticalLpGreenTauberianCore
open PostTaoBridge.OddCSyracuseMutualInfoCriteriaCore

noncomputable section

/-! ## 1. Twisted Characteristic Function, Odd-`c` Scaling Invariance, & `c = 3` Support -/

/-- Exact `θ = 0` recovery of `stationarySyracuseMeasureC c s` from `syrTwistedDistC c s 0`
for every `c : ℤ` with `c % 3 ≠ 0` and every `s ≥ 1`. -/
theorem syrTwistedDistC_zero_eq_stationaryC {c : ℤ} (hc : c % 3 ≠ 0) {s : ℕ} (hs : 1 ≤ s)
    (w : ZMod (3 ^ s)) :
    syrTwistedDistC c s 0 w = (stationarySyracuseMeasureC c s w : ℂ) := by
  let e := mulOddCEquiv c s hc
  have hw : w = (c : ZMod (3 ^ s)) * e.symm w := (e.apply_symm_apply w).symm
  rw [hw, syrTwistedDistC_mul c s hc 0 (e.symm w),
    syrTwistedDist_zero_eq_stationarySyracuseMeasure s hs (e.symm w),
    stationarySyracuseMeasureC_mul c s hc (e.symm w)]

/-- For `c = 3`, every `j ≥ 1`, and every frequency `θ : ℝ`, `syrTwistedDistC 3 j θ` vanishes
outside `{w | 3 ∣ w.val}`. -/
theorem syrTwistedDistC_c3_support {j : ℕ} (hj : 1 ≤ j) (θ : ℝ)
    {w : ZMod (3 ^ j)} (hw : ¬ 3 ∣ w.val) :
    syrTwistedDistC 3 j θ w = 0 := by
  unfold syrTwistedDistC
  have hzero : ∀ k : ℕ, geomTupleExpect k (fun _ => (0 : ℂ)) = 0 := by
    intro k
    induction k with
    | zero => simp [geomTupleExpect]
    | succ n ih => simp [geomTupleExpect, ih, geomExpect]
  refine (geomTupleExpect_congr_len j _ (fun _ => (0 : ℂ)) fun l _ _ => ?_).trans (hzero j)
  have hne : syracIterOffsetC ((3 : ℤ) : ZMod (3 ^ j)) (halfMod3Pow j) l ≠ w := by
    intro heq
    apply hw
    rw [← heq, syracIterOffsetC_eq_mul]
    exact three_dvd_mul_val_of_pos hj (syracIterOffset (halfMod3Pow j) l)
  exact ite_eq_right hne

/-- Exact invariance of the `π_F`-weighted finite-`M` DFT collision sum under odd-`c` unit scaling. -/
theorem weighted_dft_sum_odd_c_eq {c : ℤ} (hc : c % 3 ≠ 0) (s M : ℕ) (F : Finset ℕ) :
    (∑ w : ZMod (3 ^ s),
      if syrSlicePi s F (syrTupleJointLawC c s M) w = 0 then 0
      else ((1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
        ‖sliceDFT M (fun a => if a ∈ F then syrTupleJointLawC c s M a w else 0) r‖ ^ 2) /
        syrSlicePi s F (syrTupleJointLawC c s M) w) =
    ∑ w : ZMod (3 ^ s),
      if syrSlicePi s F (UnifiedSyracuseFrontierBridge.syrTupleJointLaw s M) w = 0 then 0
      else ((1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
        ‖sliceDFT M (fun a => if a ∈ F then UnifiedSyracuseFrontierBridge.syrTupleJointLaw s M a w
          else 0) r‖ ^ 2) /
        syrSlicePi s F (UnifiedSyracuseFrontierBridge.syrTupleJointLaw s M) w := by
  let e := mulOddCEquiv c s hc
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun w _ => ?_
  change (if syrSlicePi s F (syrTupleJointLawC c s M) ((c : ZMod (3 ^ s)) * w) = 0 then 0
    else ((1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
      ‖sliceDFT M (fun a => if a ∈ F then
        syrTupleJointLawC c s M a ((c : ZMod (3 ^ s)) * w) else 0) r‖ ^ 2) /
      syrSlicePi s F (syrTupleJointLawC c s M) ((c : ZMod (3 ^ s)) * w)) = _
  rw [syrSlicePi_odd_c_mul c s M hc F w]
  simp_rw [sliceDFT_odd_c_mul c s M _ hc F w]

/-- Bundles the twisted geometric step characteristic identities (series, exact squared modulus,
and sub-Gaussian decay on `[-π, π]`) with universal odd-`c` (`c % 3 ≠ 0`) scaling invariance of
`syracTwistedCharAtC`, `syrTwistedDistC`, and `sliceDFT`. -/
theorem twisted_geometric_characteristic_and_odd_c_invariance :
    (∀ θ : ℝ,
      (∑' b : ℕ, ((1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (b + 1)) =
        twistedStepChar θ) ∧
    (∀ θ : ℝ, ‖twistedStepChar θ‖ ^ 2 = 1 / (5 - 4 * Real.cos θ)) ∧
    (∀ θ : ℝ, |θ| ≤ Real.pi →
      ‖twistedStepChar θ‖ ^ 2 ≤ 1 / (1 + (8 / Real.pi ^ 2) * θ ^ 2) ∧
        1 / (1 + (8 / Real.pi ^ 2) * θ ^ 2) ≤
          Real.exp (-((8 / (9 * Real.pi ^ 2)) * θ ^ 2))) ∧
    (∀ (c : ℤ), c % 3 ≠ 0 →
      (∀ (θ : ℝ) (N m : ℕ) (ξ : ZMod (3 ^ N)),
        syracTwistedCharAtC c θ N m ξ = syracTwistedCharAt θ N m (ξ * (c : ZMod (3 ^ N)))) ∧
      (∀ (s : ℕ) (θ : ℝ) (w : ZMod (3 ^ s)),
        syrTwistedDistC c s θ ((c : ZMod (3 ^ s)) * w) = syrTwistedDist s θ w) ∧
      (∀ (s : ℕ), 1 ≤ s → ∀ w : ZMod (3 ^ s),
        syrTwistedDistC c s 0 w = (stationarySyracuseMeasureC c s w : ℂ)) ∧
      (∀ (s M r : ℕ) (F : Finset ℕ) (w : ZMod (3 ^ s)),
        sliceDFT M (fun a => if a ∈ F then
          syrTupleJointLawC c s M a ((c : ZMod (3 ^ s)) * w) else 0) r =
        sliceDFT M (fun a => if a ∈ F then
          UnifiedSyracuseFrontierBridge.syrTupleJointLaw s M a w else 0) r)) := by
  have hb := twisted_geometric_characteristic_modulus_and_gaussian_decay
  exact ⟨hb.1, hb.2.1, hb.2.2, fun c hc =>
    ⟨fun θ N m ξ => syracTwistedCharAtC_eq c θ N m ξ,
     fun s θ w => syrTwistedDistC_mul c s hc θ w,
     fun _ hs w => syrTwistedDistC_zero_eq_stationaryC hc hs w,
     fun s M r F w => sliceDFT_odd_c_mul c s M r hc F w⟩⟩

/-! ## 2. Odd-`c` Shell-Free Discrete Gaussian Gibbs Entropy Bound -/

/-- Universal odd-`c` (`c : ℤ`, `c % 3 ≠ 0`) shell-free discrete Gaussian partition bound and
mass-proportional Gibbs entropy inequality directly on `syrTupleJointLawC c s M`. -/
theorem slice_halving_gibbs_gaussian_entropy_bound_odd_c :
    (∀ (s : ℕ) (V : ℝ) (F : Finset ℕ), 1 ≤ s → 0 < V →
      (∑ a ∈ F, Real.exp (-(((a : ℝ) - 2 * (s : ℝ)) ^ 2) / (4 * V * (s : ℝ)))) ≤
        (8 * Real.sqrt V + 8) * Real.sqrt (s : ℝ)) ∧
    (∀ (c : ℤ), c % 3 ≠ 0 → ∀ (s M : ℕ) (V : ℝ) (F : Finset ℕ),
      1 ≤ s → 0 < V →
      let p := syrTupleJointLawC c s M
      let M_F := ∑ a ∈ F, syrSliceQ s F p a
      (∑ a ∈ F, syrSliceQ s F p a * ((a : ℝ) - 2 * (s : ℝ)) ^ 2) ≤ V * (s : ℝ) →
      syrSliceEntropyA s F p ≤ (M_F / 2) * Real.log (s : ℝ) + gibbsGaussianConst V) := by
  refine ⟨slice_halving_gibbs_gaussian_entropy_bound.1, fun c hc s M V F hs hV hvar => ?_⟩
  exact slice_halving_gibbs_gaussian_entropy_bound.2 s V F (syrTupleJointLawC c s M) hs hV
    (fun a _ w => syrTupleJointLawC_nonneg c s M a w)
    (syrTupleJointLawC_mass_le_one hc s M F) hvar

/-! ## 3. Odd-`c` DFT Parseval & Constant-Insensitive Weighted Fourier `L^2` Criteria -/

/-- Universal odd-`c` (`c : ℤ`, `c % 3 ≠ 0`) finite-`M` DFT Parseval identity and
constant-insensitive weighted Fourier `L^2` collision-to-Orlicz criteria on
`syrTupleJointLawC c s M`, with constants completely independent of `c`. -/
theorem dft_parseval_and_weighted_fourier_tier3b_criteria_odd_c :
    (∀ (M : ℕ) (c : ℕ → ℝ), 1 ≤ M →
      (1 / (M : ℝ)) * (∑ r ∈ Finset.range M, ‖sliceDFT M c r‖ ^ 2) =
        ∑ a ∈ Finset.range M, (c a) ^ 2) ∧
    (∀ (c : ℤ), c % 3 ≠ 0 → ∀ (s M : ℕ) (V C₃ C_KL : ℝ) (F : Finset ℕ) (pi_s : ZMod (3 ^ s) → ℝ),
      1 ≤ s → 1 ≤ M → 0 < V → 0 < C₃ →
      F ⊆ Finset.range M →
      (∀ w, syrSlicePi s F (syrTupleJointLawC c s M) w ≤ pi_s w) →
      syrUniformKL s pi_s ≤ C_KL →
      let p := syrTupleJointLawC c s M
      let M_F := ∑ a ∈ F, syrSliceQ s F p a
      (∑ a ∈ F, syrSliceQ s F p a * ((a : ℝ) - 2 * (s : ℝ)) ^ 2) ≤ V * (s : ℝ) →
      (∑ w : ZMod (3 ^ s),
        if syrSlicePi s F p w = 0 then 0
        else ((1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
          ‖sliceDFT M (fun a => if a ∈ F then p a w else 0) r‖ ^ 2) / syrSlicePi s F p w) ≤
        C₃ * M_F / Real.sqrt (s : ℝ) →
      syrSliceMI s F p ≤ gibbsGaussianConst V + max 0 (Real.log C₃) ∧
        (∑ a ∈ F, syrSliceQ s F p a *
          ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
            let f := if syrSliceQ s F p a = 0 then 0 else (3 : ℝ) ^ s * p a w / syrSliceQ s F p a
            f * Real.log (1 + f))) ≤
          1 + C_KL + 1 / Real.exp 1 + gibbsGaussianConst V + max 0 (Real.log C₃)) := by
  refine ⟨dft_parseval_and_weighted_fourier_tier3b_criteria.1,
    fun c hc s M V C₃ C_KL F pi_s hs hM hV hC3 hFM hpi_le hKL hvar hfour => ?_⟩
  exact dft_parseval_and_weighted_fourier_tier3b_criteria.2 s M V C₃ C_KL F
    (syrTupleJointLawC c s M) pi_s hs hM hV hC3 hFM
    (fun a _ w => syrTupleJointLawC_nonneg c s M a w) hpi_le hKL
    (syrTupleJointLawC_mass_le_one hc s M F) hvar hfour

/-! ## 4. Multi-Foil Witness: `5x + 1` Slope Contrast, `c = 3` Collapse, & `3x + 5` Attainment -/

/-- Multi-foil witness certifying:
1. `a = 3` twisted characteristic evaluations (`twistedStepChar 0 = 1`,
   `‖twistedStepChar π‖^2 = 1 / 9`, `syracuseLpPhi (3 / 2) < 1`) contrasted with the `5x + 1`
   slope foil (`mulLpPhi 5 2 = 5 / 3 > 1` and `1 < mulLpPhi 5 p` for all `p > 1`);
2. Non-vacuity attainment of `dft_parseval_and_weighted_fourier_tier3b_criteria_odd_c` at
   `s = 1, M = 3, F = {1, 2}, V = 1, C₃ = 1, C_KL = log 3` for both `c = 5` and `c = -1`;
3. `c = 3` twisted collapse (`syrTwistedDistC 3 1 θ 1 = syrTwistedDistC 3 1 θ 2 = 0` for every
   `θ : ℝ`, against `syrTwistedDistC 5 1 0 1 = 2 / 3`);
4. `3x + 5` trap-cycle compatibility (`{1, 19, 23}`) and even-`c` (`c = 2`) halving failure. -/
theorem twisted_char_five_slope_and_c3_collapse_witness :
    let F : Finset ℕ := {1, 2}
    (twistedStepChar 0 = 1 ∧
      ‖twistedStepChar Real.pi‖ ^ 2 = 1 / 9 ∧
      syracuseLpPhi (3 / 2) < 1 ∧
      mulLpPhi 5 2 = 5 / 3 ∧
      ∀ p : ℝ, 1 < p → 1 < mulLpPhi 5 p) ∧
    (∀ θ : ℝ, syrTwistedDistC 3 1 θ 1 = 0 ∧ syrTwistedDistC 3 1 θ 2 = 0) ∧
    (syrTwistedDistC 5 1 0 1 = (2 / 3 : ℂ) ∧ syrTwistedDistC 5 1 0 2 = (1 / 3 : ℂ)) ∧
    (∀ c ∈ ({5, -1} : Finset ℤ),
      syrSliceMI 1 F (syrTupleJointLawC c 1 2) ≤ gibbsGaussianConst 1 + max 0 (Real.log 1) ∧
      (∑ a ∈ F, syrSliceQ 1 F (syrTupleJointLawC c 1 2) a *
        ((1 / (3 : ℝ) ^ 1) * ∑ w : ZMod (3 ^ 1),
          let f := if syrSliceQ 1 F (syrTupleJointLawC c 1 2) a = 0 then 0
            else (3 : ℝ) ^ 1 * syrTupleJointLawC c 1 2 a w / syrSliceQ 1 F (syrTupleJointLawC c 1 2) a
          f * Real.log (1 + f))) ≤
        1 + Real.log 3 + 1 / Real.exp 1 + gibbsGaussianConst 1 + max 0 (Real.log 1)) ∧
    (∀ x ∈ ({1, 19, 23} : Finset ℕ), 0 < stationarySyracuseMeasureC 5 1 (x : ZMod (3 ^ 1))) ∧
    (syrOddStepC 2 1 = 5 ∧ padicValNat 2 (3 * 1 + 2) = 0) := by
  intro F
  have h0 : twistedStepChar 0 = 1 := by
    unfold twistedStepChar; simp; norm_num
  have hpi : ‖twistedStepChar Real.pi‖ ^ 2 = 1 / 9 := by
    rw [twisted_geometric_characteristic_modulus_and_gaussian_decay.2.1 Real.pi, Real.cos_pi]
    norm_num
  have hphi := syracuse_ifs_lp_phase_transition_odd_c_vs_five_foil
  have h32 : syracuseLpPhi (3 / 2) < 1 := (hphi.2.2.2.1 (3 / 2) (by norm_num) (by norm_num)).1
  have h5_2 : mulLpPhi 5 2 = 5 / 3 := hphi.2.2.2.2.2.2.1
  have h5_gt : ∀ p : ℝ, 1 < p → 1 < mulLpPhi 5 p := hphi.2.2.2.2.2.2.2
  have hc3_tw : ∀ θ : ℝ, syrTwistedDistC 3 1 θ 1 = 0 ∧ syrTwistedDistC 3 1 θ 2 = 0 := fun θ =>
    ⟨syrTwistedDistC_c3_support le_rfl θ (by decide),
     syrTwistedDistC_c3_support le_rfl θ (by decide)⟩
  have hkl5_vals := kl_regularity_five_trap_and_orlicz_witness.1
  have hc5_tw : syrTwistedDistC 5 1 0 1 = (2 / 3 : ℂ) ∧ syrTwistedDistC 5 1 0 2 = (1 / 3 : ℂ) := by
    rw [syrTwistedDistC_zero_eq_stationaryC (by decide) le_rfl 1,
      syrTwistedDistC_zero_eq_stationaryC (by decide) le_rfl 2,
      hkl5_vals.2.1, hkl5_vals.2.2.1]
    norm_num
  have hnonvac : ∀ c ∈ ({5, -1} : Finset ℤ),
      syrSliceMI 1 F (syrTupleJointLawC c 1 2) ≤ gibbsGaussianConst 1 + max 0 (Real.log 1) ∧
      (∑ a ∈ F, syrSliceQ 1 F (syrTupleJointLawC c 1 2) a *
        ((1 / (3 : ℝ) ^ 1) * ∑ w : ZMod (3 ^ 1),
          let f := if syrSliceQ 1 F (syrTupleJointLawC c 1 2) a = 0 then 0
            else (3 : ℝ) ^ 1 * syrTupleJointLawC c 1 2 a w / syrSliceQ 1 F (syrTupleJointLawC c 1 2) a
          f * Real.log (1 + f))) ≤
        1 + Real.log 3 + 1 / Real.exp 1 + gibbsGaussianConst 1 + max 0 (Real.log 1) := by
    have hparseval := dft_parseval_and_weighted_fourier_tier3b_criteria.1
    have hF_sub : F ⊆ Finset.range 3 := by intro a ha; simp [F] at ha ⊢; omega
    have hpos_m1 : ∀ c : ℤ, c % 3 ≠ 0 →
        syrSliceMI 1 F (syrTupleJointLawC c 1 2) ≤ gibbsGaussianConst 1 + max 0 (Real.log 1) ∧
        (∑ a ∈ F, syrSliceQ 1 F (syrTupleJointLawC c 1 2) a *
          ((1 / (3 : ℝ) ^ 1) * ∑ w : ZMod (3 ^ 1),
            let f := if syrSliceQ 1 F (syrTupleJointLawC c 1 2) a = 0 then 0
              else (3 : ℝ) ^ 1 * syrTupleJointLawC c 1 2 a w / syrSliceQ 1 F (syrTupleJointLawC c 1 2) a
            f * Real.log (1 + f))) ≤
          1 + Real.log 3 + 1 / Real.exp 1 + gibbsGaussianConst 1 + max 0 (Real.log 1) := by
      intro c hc
      let p := syrTupleJointLawC c 1 2
      have hvar_c : ∑ a ∈ F, syrSliceQ 1 F p a * ((a : ℝ) - 2 * (1 : ℝ)) ^ 2 ≤ 1 * (1 : ℝ) := by
        have heq_q : ∀ a, syrSliceQ 1 F p a =
            syrSliceQ 1 F (UnifiedSyracuseFrontierBridge.syrTupleJointLaw 1 2) a :=
          fun a => syrSliceQ_odd_c_eq c 1 2 a hc F
        have heq_p : ∀ a, syrSliceQ 1 F p a =
            syrSliceQ 1 F (syrTupleJointLawC 5 1 2) a :=
          fun a => (heq_q a).trans (syrSliceQ_odd_c_eq 5 1 2 a (by decide) F).symm
        have hq5_sum : ∑ a ∈ F, syrSliceQ 1 F (syrTupleJointLawC 5 1 2) a = 3 / 4 :=
          mutual_info_c3_collapse_and_five_trap_witness.1.1
        have hsq_le : ∀ a ∈ F, ((a : ℝ) - 2 * (1 : ℝ)) ^ 2 ≤ 1 := by
          intro a ha; simp [F] at ha; rcases ha with rfl | rfl <;> norm_num
        calc ∑ a ∈ F, syrSliceQ 1 F p a * ((a : ℝ) - 2 * (1 : ℝ)) ^ 2
            ≤ ∑ a ∈ F, syrSliceQ 1 F p a * 1 := Finset.sum_le_sum fun a ha =>
              mul_le_mul_of_nonneg_left (hsq_le a ha)
                (Finset.sum_nonneg fun w _ => syrTupleJointLawC_nonneg c 1 2 a w)
          _ = ∑ a ∈ F, syrSliceQ 1 F (syrTupleJointLawC 5 1 2) a := by
              simp [heq_p]
          _ = 3 / 4 := hq5_sum
          _ ≤ 1 * (1 : ℝ) := by norm_num
      have hKL_c : syrUniformKL 1 (syrSlicePi 1 F p) ≤ Real.log 3 := by
        rw [syrUniformKL_syrSlicePi_odd_c_eq hc 1 2 F,
          ← syrUniformKL_syrSlicePi_odd_c_eq (c := 5) (by decide) 1 2 F,
          mutual_info_c3_collapse_and_five_trap_witness.1.2.2.2.2.2.1]
        have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        linarith
      have hcol_c : (∑ w : ZMod (3 ^ 1),
          if syrSlicePi 1 F p w = 0 then 0
          else ((1 / (3 : ℝ)) * ∑ r ∈ Finset.range 3,
            ‖sliceDFT 3 (fun a => if a ∈ F then p a w else 0) r‖ ^ 2) / syrSlicePi 1 F p w) ≤
          1 * (∑ a ∈ F, syrSliceQ 1 F p a) / Real.sqrt (1 : ℝ) := by
        have hrew : ∀ w : ZMod (3 ^ 1),
            (1 / (3 : ℝ)) * ∑ r ∈ Finset.range 3,
              ‖sliceDFT 3 (fun a => if a ∈ F then p a w else 0) r‖ ^ 2 =
            ∑ a ∈ F, (p a w) ^ 2 := by
          intro w
          have hp3 := hparseval 3 (fun a => if a ∈ F then p a w else 0) (by decide)
          push_cast at hp3
          rw [hp3]
          have hite : ∀ a : ℕ, (if a ∈ F then p a w else 0) ^ 2 =
              if a ∈ F then (p a w) ^ 2 else 0 := fun a => by split_ifs <;> simp
          have hsumF : (Finset.range 3).filter (· ∈ F) = F := by
            ext a; simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun ha => ⟨hF_sub ha, ha⟩⟩
          simp_rw [hite, ← Finset.sum_filter, hsumF]
        simp_rw [hrew]
        have hpt : ∀ w : ZMod (3 ^ 1),
            (if syrSlicePi 1 F p w = 0 then 0
             else (∑ a ∈ F, (p a w) ^ 2) / syrSlicePi 1 F p w) ≤ syrSlicePi 1 F p w := by
          intro w
          by_cases hz : syrSlicePi 1 F p w = 0
          · simp [hz]
          · simp only [hz, ↓reduceIte]
            have hpi_nn : 0 ≤ syrSlicePi 1 F p w :=
              Finset.sum_nonneg fun a _ => syrTupleJointLawC_nonneg c 1 2 a w
            have hpi_pos : 0 < syrSlicePi 1 F p w := lt_of_le_of_ne hpi_nn (Ne.symm hz)
            rw [div_le_iff₀ hpi_pos]
            have hsq_le : ∑ a ∈ F, (p a w) ^ 2 ≤ (∑ a ∈ F, p a w) ^ 2 := by
              rw [Finset.sum_insert (by decide), Finset.sum_singleton,
                Finset.sum_insert (by decide), Finset.sum_singleton]
              have h1 := syrTupleJointLawC_nonneg c 1 2 1 w
              have h2 := syrTupleJointLawC_nonneg c 1 2 2 w
              nlinarith
            simpa [syrSlicePi, sq] using hsq_le
        calc (∑ w : ZMod (3 ^ 1), if syrSlicePi 1 F p w = 0 then 0
                else (∑ a ∈ F, (p a w) ^ 2) / syrSlicePi 1 F p w)
            ≤ ∑ w : ZMod (3 ^ 1), syrSlicePi 1 F p w := Finset.sum_le_sum fun w _ => hpt w
          _ = ∑ a ∈ F, syrSliceQ 1 F p a := by unfold syrSlicePi syrSliceQ; exact Finset.sum_comm
          _ = 1 * (∑ a ∈ F, syrSliceQ 1 F p a) / Real.sqrt (1 : ℝ) := by simp
      have hres := dft_parseval_and_weighted_fourier_tier3b_criteria.2 1 3 1 1 (Real.log 3) F p
        (syrSlicePi 1 F p) le_rfl (by decide) (by norm_num) (by norm_num) hF_sub
        (fun a _ w => syrTupleJointLawC_nonneg c 1 2 a w) (fun _ => le_rfl) hKL_c
        (syrTupleJointLawC_mass_le_one hc 1 2 F) hvar_c hcol_c
      exact hres
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact hpos_m1 5 (by decide)
    · exact hpos_m1 (-1) (by decide)
  exact ⟨⟨h0, hpi, h32, h5_2, h5_gt⟩, hc3_tw, hc5_tw, hnonvac,
    hkl5_vals.2.2.2.2.2.2, mutual_info_c3_collapse_and_five_trap_witness.2.2⟩

/-- **PT `#282` (`odd_c_twisted_syracuse_characteristic_core`):**
Universal odd-`c` (`c : ℤ`, `c % 3 ≠ 0`) lift of `TwistedSyracuseCharacteristic`
(`Campaign 15 Phase 4B`), bundling the twisted geometric step characteristic identities,
`mulOddCEquiv` scaling invariance of `syracTwistedCharAtC`/`syrTwistedDistC`/`sliceDFT`, exact
`θ = 0` recovery of `stationarySyracuseMeasureC`, shell-free discrete Gaussian Gibbs entropy,
finite-`M` DFT Parseval and constant-insensitive weighted Fourier `L^2` collision-to-Orlicz
criteria on `syrTupleJointLawC`, the `5x + 1` slope-foil contrast, `c = 3` twisted collapse,
`3x + 5` / `c = -1` / `c = 2` witnesses, and `collatz_conjecture_closed = false`. -/
theorem odd_c_twisted_syracuse_characteristic_core :
    (∀ θ : ℝ, ‖twistedStepChar θ‖ ^ 2 = 1 / (5 - 4 * Real.cos θ)) ∧
    (∀ θ : ℝ, |θ| ≤ Real.pi →
      ‖twistedStepChar θ‖ ^ 2 ≤ 1 / (1 + (8 / Real.pi ^ 2) * θ ^ 2) ∧
        1 / (1 + (8 / Real.pi ^ 2) * θ ^ 2) ≤
          Real.exp (-((8 / (9 * Real.pi ^ 2)) * θ ^ 2))) ∧
    (∀ (c : ℤ), c % 3 ≠ 0 →
      (∀ (s : ℕ), 1 ≤ s → ∀ w : ZMod (3 ^ s),
        syrTwistedDistC c s 0 w = (stationarySyracuseMeasureC c s w : ℂ)) ∧
      (∀ (s M : ℕ) (V : ℝ) (F : Finset ℕ), 1 ≤ s → 0 < V →
        let p := syrTupleJointLawC c s M
        let M_F := ∑ a ∈ F, syrSliceQ s F p a
        (∑ a ∈ F, syrSliceQ s F p a * ((a : ℝ) - 2 * (s : ℝ)) ^ 2) ≤ V * (s : ℝ) →
        syrSliceEntropyA s F p ≤ (M_F / 2) * Real.log (s : ℝ) + gibbsGaussianConst V) ∧
      (∀ (s M : ℕ) (V C₃ C_KL : ℝ) (F : Finset ℕ) (pi_s : ZMod (3 ^ s) → ℝ),
        1 ≤ s → 1 ≤ M → 0 < V → 0 < C₃ → F ⊆ Finset.range M →
        (∀ w, syrSlicePi s F (syrTupleJointLawC c s M) w ≤ pi_s w) →
        syrUniformKL s pi_s ≤ C_KL →
        let p := syrTupleJointLawC c s M
        let M_F := ∑ a ∈ F, syrSliceQ s F p a
        (∑ a ∈ F, syrSliceQ s F p a * ((a : ℝ) - 2 * (s : ℝ)) ^ 2) ≤ V * (s : ℝ) →
        (∑ w : ZMod (3 ^ s),
          if syrSlicePi s F p w = 0 then 0
          else ((1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
            ‖sliceDFT M (fun a => if a ∈ F then p a w else 0) r‖ ^ 2) / syrSlicePi s F p w) ≤
          C₃ * M_F / Real.sqrt (s : ℝ) →
        syrSliceMI s F p ≤ gibbsGaussianConst V + max 0 (Real.log C₃) ∧
          (∑ a ∈ F, syrSliceQ s F p a *
            ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
              let f := if syrSliceQ s F p a = 0 then 0 else (3 : ℝ) ^ s * p a w / syrSliceQ s F p a
              f * Real.log (1 + f))) ≤
            1 + C_KL + 1 / Real.exp 1 + gibbsGaussianConst V + max 0 (Real.log C₃))) ∧
    (∀ (j : ℕ), 1 ≤ j → ∀ (θ : ℝ) (w : ZMod (3 ^ j)),
      ¬ 3 ∣ w.val → syrTwistedDistC 3 j θ w = 0) ∧
    (syracuseLpPhi (3 / 2) < 1 ∧ mulLpPhi 5 2 = 5 / 3 ∧ ∀ p : ℝ, 1 < p → 1 < mulLpPhi 5 p) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  have hi := twisted_geometric_characteristic_and_odd_c_invariance
  have hg := slice_halving_gibbs_gaussian_entropy_bound_odd_c
  have hf := dft_parseval_and_weighted_fourier_tier3b_criteria_odd_c
  have hw := twisted_char_five_slope_and_c3_collapse_witness.1
  exact ⟨hi.2.1, hi.2.2.1,
    fun c hc => ⟨(hi.2.2.2 c hc).2.2.1, hg.2 c hc, hf.2 c hc⟩,
    fun _ hj θ _ hw3 => syrTwistedDistC_c3_support hj θ hw3,
    ⟨hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2⟩,
    ⟨false, rfl⟩⟩

end

end PostTaoBridge.OddCTwistedSyracuseCharacteristicCore

/- APAF Bioinformatics | OddCTwistedSyracuseCharacteristicCore.lean | Approved | 2026-12-26 -/
