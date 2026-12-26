/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.SyracuseMutualInfoCriteria
import PostTaoBridge.OddCSyracuseKLRegularityCore
import PostTaoBridge.OddCCarryAsymmetryAndModThreeFloorCore
import PostTaoBridge.OddCTao2022InterfaceAndProjectiveCore

/-!
# Odd-`c` Finite-Slice Mutual-Information & Orlicz Criteria (`PT #281`)

Universal odd-`c` (`c : ℤ`, `c % 3 ≠ 0`) lift of `SyracuseMutualInfoCriteria`
(`Campaign 15 Phase 2B.2`), independent of `AllLevelTwistedFourierDecay` and reusing
`slice_orlicz_le_kl_plus_mutual_info`, `weighted_renyi_and_log_peak_bound_mutual_info`,
`mulOddCEquiv`, `syrTupleJointLawC_mul`, `syrSliceQ_odd_c_eq`, `syrSlicePi_odd_c_mul`,
`forward_markov_R_s_unifies_orlicz_bulk_and_cycle_atom`, `syrUniformKL_c3_collapse_lower_bound`,
`kl_regularity_five_trap_and_orlicz_witness`, and `tao2022_five_trap_and_sharpness_witness` with
zero cloned helpers:

1. **Exact `mulOddCEquiv` Invariance of Slice Functionals (`Section 1`):**
   Proves `syrSliceEntropyA_odd_c_eq`, `syrSliceMI_odd_c_eq`, `syrWeightedCollision_odd_c_eq`,
   `syrLogPeakExpect_odd_c_eq`, and `syrUniformKL_syrSlicePi_odd_c_eq` on `syrTupleJointLawC c s M`
   for every `c : ℤ` with `c % 3 ≠ 0`, plus the universal `c = 3` subgroup-support theorem
   `three_dvd_mul_val_of_pos` and `syrTupleJointLawC_c3_support`.
2. **`slice_orlicz_le_kl_plus_mutual_info_odd_c` (`Section 2`):**
   Exact conditional-density `L log L` Orlicz slice bound `≤ 1 + KL + MI` and `mulOddCEquiv`
   invariance on `syrTupleJointLawC c s M`, sub-probability KL monotonicity (`+ 1 / exp 1`), and
   `c = 3` breakdown (`syrSlicePi` supported strictly inside `{w | 3 ∣ w.val}`).
3. **`weighted_renyi_and_log_peak_bound_mutual_info_odd_c` (`Section 3`):**
   Weighted Rényi-`H₂` bound (cancelling `(M_F / 2) * log s`), `D_KL`-cancelling log-peak bound,
   and the Rényi-to-Orlicz corollary on `syrTupleJointLawC c s M` under `syrWeightedCollision ≤
   C₃ * M_F / √s`.
4. **`mutual_info_c3_collapse_and_five_trap_witness` (`Section 4`):**
   Explicit exact separation on `s = 1, M = 2, F = {1, 2}` (`M_F = 3 / 4`): `c = 5` and `c = -1`
   both attain `syrSliceMI = log 2` and `syrUniformKL = (3 / 4) * log 3 - log 2`, whereas `c = 3`
   collapses onto `{0}` (a product law `(q / M_F) * δ₀`) with strictly smaller
   `syrSliceMI = (3 / 4) * log (4 / 3)` and strictly larger
   `syrUniformKL = (3 / 2) * (log 3 - log 2)`, paired with `3x + 5` trap-cycle compatibility
   (`{1, 19, 23}`) and even-`c` (`c = 2`) halving failure.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCSyracuseMutualInfoCriteriaCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.SyracuseKLRegularity
open PostTaoBridge.SyracuseMutualInfoCriteria
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCSyracuseKLRegularityCore
open PostTaoBridge.OddCTao2022InterfaceAndProjectiveCore

noncomputable section

/-! ## 1. `c = 3` Subgroup Support & Exact `mulOddCEquiv` Invariance -/

/-- Any multiple of `3` in `ZMod (3 ^ s)` (`1 ≤ s`) has canonical representative divisible by `3`. -/
theorem three_dvd_mul_val_of_pos {s : ℕ} (hs : 1 ≤ s) (x : ZMod (3 ^ s)) :
    3 ∣ (((3 : ℤ) : ZMod (3 ^ s)) * x).val := by
  have : NeZero (3 ^ s) := ⟨pow_ne_zero s (by decide)⟩
  have h3pow : 3 ∣ 3 ^ s := dvd_pow_self 3 (by omega)
  have hcast : ((3 : ℤ) : ZMod (3 ^ s)) * x = ((3 * x.val : ℕ) : ZMod (3 ^ s)) := by
    rw [show ((3 : ℤ) : ZMod (3 ^ s)) = ((3 : ℕ) : ZMod (3 ^ s)) by norm_cast,
      Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.val_natCast]
  exact (Nat.dvd_mod_iff h3pow).mpr (dvd_mul_right 3 x.val)

/-- For `c = 3` and every `s ≥ 1`, `syrTupleJointLawC 3 s M` vanishes outside `{w | 3 ∣ w.val}`. -/
theorem syrTupleJointLawC_c3_support {s : ℕ} (hs : 1 ≤ s) (M a : ℕ)
    {w : ZMod (3 ^ s)} (hw : ¬ 3 ∣ w.val) :
    syrTupleJointLawC 3 s M a w = 0 := by
  unfold syrTupleJointLawC
  refine Finset.sum_eq_zero fun ks hks => ?_
  rw [Finset.mem_filter] at hks
  exfalso
  apply hw
  rw [← hks.2.2, foldSyrZModC_zero_eq_mul]
  exact three_dvd_mul_val_of_pos hs (foldSyrZMod s ks 0)

/-- Non-negativity of `syrTupleJointLawC` for every `c : ℤ`. -/
theorem syrTupleJointLawC_nonneg (c : ℤ) (s M a : ℕ) (w : ZMod (3 ^ s)) :
    0 ≤ syrTupleJointLawC c s M a w :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- Total slice mass of `syrTupleJointLawC` is bounded by `1` whenever `c % 3 ≠ 0`. -/
theorem syrTupleJointLawC_mass_le_one {c : ℤ} (hc : c % 3 ≠ 0) (s M : ℕ) (F : Finset ℕ) :
    (∑ a ∈ F, syrSliceQ s F (syrTupleJointLawC c s M) a) ≤ 1 := by
  have heq : (∑ a ∈ F, syrSliceQ s F (syrTupleJointLawC c s M) a) =
      ∑ a ∈ F, syrSliceQ s F (UnifiedSyracuseFrontierBridge.syrTupleJointLaw s M) a :=
    Finset.sum_congr rfl fun a _ => syrSliceQ_odd_c_eq c s M a hc F
  rw [heq]
  exact (UnifiedSyracuseFrontierBridge.forward_markov_R_s_unifies_orlicz_bulk_and_cycle_atom.1
    s M F).1

/-- Exact odd-`c` invariance of `syrSliceEntropyA` under `c % 3 ≠ 0`. -/
theorem syrSliceEntropyA_odd_c_eq {c : ℤ} (hc : c % 3 ≠ 0) (s M : ℕ) (F : Finset ℕ) :
    syrSliceEntropyA s F (syrTupleJointLawC c s M) =
      syrSliceEntropyA s F (UnifiedSyracuseFrontierBridge.syrTupleJointLaw s M) := by
  unfold syrSliceEntropyA
  congr 1
  exact Finset.sum_congr rfl fun a _ => by
    rw [syrSliceQ_odd_c_eq c s M a hc F]

/-- Exact odd-`c` invariance of `syrSliceMI` under `c % 3 ≠ 0`. -/
theorem syrSliceMI_odd_c_eq {c : ℤ} (hc : c % 3 ≠ 0) (s M : ℕ) (F : Finset ℕ) :
    syrSliceMI s F (syrTupleJointLawC c s M) =
      syrSliceMI s F (UnifiedSyracuseFrontierBridge.syrTupleJointLaw s M) := by
  let e := mulOddCEquiv c s hc
  unfold syrSliceMI
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun w _ => ?_
  change (if syrTupleJointLawC c s M a ((c : ZMod (3 ^ s)) * w) = 0 then 0
    else syrTupleJointLawC c s M a ((c : ZMod (3 ^ s)) * w) *
      Real.log (syrTupleJointLawC c s M a ((c : ZMod (3 ^ s)) * w) /
        (syrSlicePi s F (syrTupleJointLawC c s M) ((c : ZMod (3 ^ s)) * w) *
          syrSliceQ s F (syrTupleJointLawC c s M) a))) = _
  rw [syrTupleJointLawC_mul c s M a hc w,
    syrSlicePi_odd_c_mul c s M hc F w,
    syrSliceQ_odd_c_eq c s M a hc F]

/-- Exact odd-`c` invariance of `syrWeightedCollision` under `c % 3 ≠ 0`. -/
theorem syrWeightedCollision_odd_c_eq {c : ℤ} (hc : c % 3 ≠ 0) (s M : ℕ) (F : Finset ℕ) :
    syrWeightedCollision s F (syrTupleJointLawC c s M) =
      syrWeightedCollision s F (UnifiedSyracuseFrontierBridge.syrTupleJointLaw s M) := by
  let e := mulOddCEquiv c s hc
  unfold syrWeightedCollision
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun w _ => ?_
  change (if syrSlicePi s F (syrTupleJointLawC c s M) ((c : ZMod (3 ^ s)) * w) = 0 then 0
    else (∑ a ∈ F, (syrTupleJointLawC c s M a ((c : ZMod (3 ^ s)) * w)) ^ 2) /
      syrSlicePi s F (syrTupleJointLawC c s M) ((c : ZMod (3 ^ s)) * w)) = _
  rw [syrSlicePi_odd_c_mul c s M hc F w]
  have hsq : (∑ a ∈ F, (syrTupleJointLawC c s M a ((c : ZMod (3 ^ s)) * w)) ^ 2) =
      ∑ a ∈ F, (UnifiedSyracuseFrontierBridge.syrTupleJointLaw s M a w) ^ 2 :=
    Finset.sum_congr rfl fun a _ => by rw [syrTupleJointLawC_mul c s M a hc w]
  rw [hsq]

/-- Exact odd-`c` invariance of `syrLogPeakExpect` with scaled peak envelope under `c % 3 ≠ 0`. -/
theorem syrLogPeakExpect_odd_c_eq {c : ℤ} (hc : c % 3 ≠ 0) (s M : ℕ) (F : Finset ℕ)
    (peak : ZMod (3 ^ s) → ℝ) :
    syrLogPeakExpect s F (syrTupleJointLawC c s M) (fun w => peak ((mulOddCEquiv c s hc).symm w)) =
      syrLogPeakExpect s F (UnifiedSyracuseFrontierBridge.syrTupleJointLaw s M) peak := by
  let e := mulOddCEquiv c s hc
  unfold syrLogPeakExpect
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun w _ => ?_
  change (if syrSlicePi s F (syrTupleJointLawC c s M) ((c : ZMod (3 ^ s)) * w) = 0 then 0
    else syrSlicePi s F (syrTupleJointLawC c s M) ((c : ZMod (3 ^ s)) * w) *
      Real.log (Real.sqrt (s : ℝ) * (3 : ℝ) ^ s * peak (e.symm (e w)))) = _
  rw [e.symm_apply_apply w, syrSlicePi_odd_c_mul c s M hc F w]

/-- Exact odd-`c` invariance of `syrUniformKL s (syrSlicePi s F (syrTupleJointLawC c s M))`. -/
theorem syrUniformKL_syrSlicePi_odd_c_eq {c : ℤ} (hc : c % 3 ≠ 0) (s M : ℕ) (F : Finset ℕ) :
    syrUniformKL s (syrSlicePi s F (syrTupleJointLawC c s M)) =
      syrUniformKL s (syrSlicePi s F (UnifiedSyracuseFrontierBridge.syrTupleJointLaw s M)) := by
  let e := mulOddCEquiv c s hc
  unfold syrUniformKL
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun w _ => ?_
  change (if syrSlicePi s F (syrTupleJointLawC c s M) ((c : ZMod (3 ^ s)) * w) = 0 then 0
    else syrSlicePi s F (syrTupleJointLawC c s M) ((c : ZMod (3 ^ s)) * w) *
      Real.log ((3 : ℝ) ^ s * syrSlicePi s F (syrTupleJointLawC c s M) ((c : ZMod (3 ^ s)) * w))) = _
  rw [syrSlicePi_odd_c_mul c s M hc F w]

/-! ## 2. Odd-`c` Conditional-Density Orlicz-to-`(KL + MI)` & Sub-Probability Monotonicity -/

/-- Exact odd-`c` invariance of the conditional-density `L log L` Orlicz slice integral. -/
theorem slice_orlicz_integral_odd_c_eq {c : ℤ} (hc : c % 3 ≠ 0) (s M : ℕ) (F : Finset ℕ) :
    (∑ a ∈ F, syrSliceQ s F (syrTupleJointLawC c s M) a *
      ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
        let f := if syrSliceQ s F (syrTupleJointLawC c s M) a = 0 then 0
          else (3 : ℝ) ^ s * syrTupleJointLawC c s M a w /
            syrSliceQ s F (syrTupleJointLawC c s M) a
        f * Real.log (1 + f))) =
    ∑ a ∈ F, syrSliceQ s F (UnifiedSyracuseFrontierBridge.syrTupleJointLaw s M) a *
      ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
        let f := if syrSliceQ s F (UnifiedSyracuseFrontierBridge.syrTupleJointLaw s M) a = 0 then 0
          else (3 : ℝ) ^ s * UnifiedSyracuseFrontierBridge.syrTupleJointLaw s M a w /
            syrSliceQ s F (UnifiedSyracuseFrontierBridge.syrTupleJointLaw s M) a
        f * Real.log (1 + f)) := by
  let e := mulOddCEquiv c s hc
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [syrSliceQ_odd_c_eq c s M a hc F]
  congr 2
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun w _ => ?_
  change (let f := if syrSliceQ s F (UnifiedSyracuseFrontierBridge.syrTupleJointLaw s M) a = 0 then 0
            else (3 : ℝ) ^ s * syrTupleJointLawC c s M a ((c : ZMod (3 ^ s)) * w) /
              syrSliceQ s F (UnifiedSyracuseFrontierBridge.syrTupleJointLaw s M) a
          f * Real.log (1 + f)) = _
  rw [syrTupleJointLawC_mul c s M a hc w]

/-- Universal odd-`c` (`c : ℤ`, `c % 3 ≠ 0`) conditional-density `L log L` Orlicz-to-`(KL + MI)`
decomposition on `syrTupleJointLawC c s M`, sub-probability KL monotonicity (`+ 1 / exp 1`), and
exact `c`-invariance of the slice marginal KL and mutual information. -/
theorem slice_orlicz_le_kl_plus_mutual_info_odd_c {c : ℤ} (hc : c % 3 ≠ 0) :
    (∀ (s M : ℕ) (F : Finset ℕ),
      let p := syrTupleJointLawC c s M
      (∑ a ∈ F, syrSliceQ s F p a *
        ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
          let f := if syrSliceQ s F p a = 0 then 0 else (3 : ℝ) ^ s * p a w / syrSliceQ s F p a
          f * Real.log (1 + f))) ≤
        1 + syrUniformKL s (syrSlicePi s F p) + syrSliceMI s F p) ∧
    (∀ (s M : ℕ) (F : Finset ℕ) (pi_s : ZMod (3 ^ s) → ℝ),
      (∀ w, syrSlicePi s F (syrTupleJointLawC c s M) w ≤ pi_s w) →
      syrUniformKL s (syrSlicePi s F (syrTupleJointLawC c s M)) ≤
        syrUniformKL s pi_s + 1 / Real.exp 1) ∧
    (∀ (s M : ℕ) (F : Finset ℕ),
      syrUniformKL s (syrSlicePi s F (syrTupleJointLawC c s M)) =
        syrUniformKL s (syrSlicePi s F (UnifiedSyracuseFrontierBridge.syrTupleJointLaw s M)) ∧
      syrSliceMI s F (syrTupleJointLawC c s M) =
        syrSliceMI s F (UnifiedSyracuseFrontierBridge.syrTupleJointLaw s M)) := by
  refine ⟨fun s M F => ?_, fun s M F pi_s hle => ?_, fun s M F =>
    ⟨syrUniformKL_syrSlicePi_odd_c_eq hc s M F, syrSliceMI_odd_c_eq hc s M F⟩⟩
  · exact slice_orlicz_le_kl_plus_mutual_info.2.1 s F (syrTupleJointLawC c s M)
      (fun a _ w => syrTupleJointLawC_nonneg c s M a w)
      (syrTupleJointLawC_mass_le_one hc s M F)
  · refine slice_orlicz_le_kl_plus_mutual_info.2.2 s _ pi_s fun w => ⟨?_, hle w⟩
    exact Finset.sum_nonneg fun a _ => syrTupleJointLawC_nonneg c s M a w

/-! ## 3. Odd-`c` Weighted Rényi-`H₂`, Log-Peak, & Rényi-to-Orlicz Criteria -/

/-- Universal odd-`c` (`c : ℤ`, `c % 3 ≠ 0`) weighted Rényi-`H₂` mutual-information bound,
`D_KL`-cancelling log-peak bound, and Rényi-to-Orlicz slice criterion on `syrTupleJointLawC`. -/
theorem weighted_renyi_and_log_peak_bound_mutual_info_odd_c {c : ℤ} (hc : c % 3 ≠ 0) :
    (∀ (s M : ℕ) (F : Finset ℕ),
      let p := syrTupleJointLawC c s M
      let M_F := ∑ a ∈ F, syrSliceQ s F p a
      0 < M_F →
      syrSliceMI s F p ≤
        syrSliceEntropyA s F p + M_F * Real.log (syrWeightedCollision s F p / M_F)) ∧
    (∀ (s M : ℕ) (F : Finset ℕ) (peak : ZMod (3 ^ s) → ℝ),
      1 ≤ s →
      (∀ w, 0 < peak w) →
      (∀ a ∈ F, ∀ w, syrTupleJointLawC c s M a w ≤ peak w) →
      let p := syrTupleJointLawC c s M
      let M_F := ∑ a ∈ F, syrSliceQ s F p a
      syrUniformKL s (syrSlicePi s F p) + syrSliceMI s F p ≤
        syrSliceEntropyA s F p - (M_F / 2) * Real.log (s : ℝ) + syrLogPeakExpect s F p peak) ∧
    (∀ (s M : ℕ) (F : Finset ℕ) (C₃ C_KL : ℝ) (pi_s : ZMod (3 ^ s) → ℝ),
      1 ≤ s → 0 < C₃ →
      (∀ w, syrSlicePi s F (syrTupleJointLawC c s M) w ≤ pi_s w) →
      syrUniformKL s pi_s ≤ C_KL →
      let p := syrTupleJointLawC c s M
      let M_F := ∑ a ∈ F, syrSliceQ s F p a
      syrWeightedCollision s F p ≤ C₃ * M_F / Real.sqrt (s : ℝ) →
      (∑ a ∈ F, syrSliceQ s F p a *
        ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
          let f := if syrSliceQ s F p a = 0 then 0 else (3 : ℝ) ^ s * p a w / syrSliceQ s F p a
          f * Real.log (1 + f))) ≤
        1 + C_KL + 1 / Real.exp 1 + syrSliceEntropyA s F p -
          (M_F / 2) * Real.log (s : ℝ) + max 0 (Real.log C₃)) := by
  refine ⟨fun s M F hM_pos => ?_, fun s M F peak hs hpk_pos hpk_le => ?_,
    fun s M F C₃ C_KL pi_s hs hC3 hpi_le hKL hcol_le => ?_⟩
  · exact weighted_renyi_and_log_peak_bound_mutual_info.1 s F (syrTupleJointLawC c s M)
      (fun a _ w => syrTupleJointLawC_nonneg c s M a w) hM_pos
  · exact weighted_renyi_and_log_peak_bound_mutual_info.2 s F (syrTupleJointLawC c s M) peak hs
      (fun a _ w => syrTupleJointLawC_nonneg c s M a w) hpk_pos hpk_le
  · let p := syrTupleJointLawC c s M
    let M_F := ∑ a ∈ F, syrSliceQ s F p a
    have hp_nn : ∀ a ∈ F, ∀ w, 0 ≤ p a w := fun a _ w => syrTupleJointLawC_nonneg c s M a w
    have hM_nn : 0 ≤ M_F := Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun w _ => hp_nn a ha w
    have hM_le1 : M_F ≤ 1 := syrTupleJointLawC_mass_le_one hc s M F
    have horl := (slice_orlicz_le_kl_plus_mutual_info_odd_c hc).1 s M F
    have hklm := (slice_orlicz_le_kl_plus_mutual_info_odd_c hc).2.1 s M F pi_s hpi_le
    have hs_posR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    have hsqrt_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs_posR
    have hmi_ub : syrSliceMI s F p ≤
        syrSliceEntropyA s F p - (M_F / 2) * Real.log (s : ℝ) + max 0 (Real.log C₃) := by
      by_cases hM0 : M_F = 0
      · have hq0 : ∀ a ∈ F, syrSliceQ s F p a = 0 := fun a ha =>
          le_antisymm
            ((Finset.single_le_sum (fun b hb => Finset.sum_nonneg fun w _ => hp_nn b hb w) ha).trans_eq hM0)
            (Finset.sum_nonneg fun w _ => hp_nn a ha w)
        have hp0 : ∀ a ∈ F, ∀ w, p a w = 0 := fun a ha w =>
          le_antisymm
            ((Finset.single_le_sum (fun u _ => hp_nn a ha u) (Finset.mem_univ w)).trans_eq (hq0 a ha))
            (hp_nn a ha w)
        have hmi0 : syrSliceMI s F p = 0 := by
          unfold syrSliceMI
          exact Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun w _ => by simp [hp0 a ha w]
        have hent0 : syrSliceEntropyA s F p = 0 := by
          unfold syrSliceEntropyA
          rw [Finset.sum_eq_zero fun a ha => by simp [hq0 a ha], neg_zero]
        rw [hmi0, hent0, hM0]
        have hmax_nn : 0 ≤ max 0 (Real.log C₃) := le_max_left _ _
        linarith
      · have hM_pos : 0 < M_F := lt_of_le_of_ne hM_nn (Ne.symm hM0)
        have hrenyi := weighted_renyi_and_log_peak_bound_mutual_info.1 s F p hp_nn hM_pos
        obtain ⟨a₀, ha₀, w₀, hw₀_pos⟩ : ∃ a ∈ F, ∃ w : ZMod (3 ^ s), 0 < p a w := by
          by_contra hall
          push Not at hall
          have h0 : M_F = 0 := Finset.sum_eq_zero fun a ha =>
            Finset.sum_eq_zero fun w _ => le_antisymm (hall a ha w) (hp_nn a ha w)
          exact hM0 h0
        have hcol_pos : 0 < syrWeightedCollision s F p := by
          unfold syrWeightedCollision
          have hpi0 : 0 < syrSlicePi s F p w₀ :=
            lt_of_lt_of_le hw₀_pos (Finset.single_le_sum (fun b hb => hp_nn b hb w₀) ha₀)
          have hsq0 : 0 < ∑ a ∈ F, (p a w₀) ^ 2 :=
            lt_of_lt_of_le (sq_pos_of_pos hw₀_pos)
              (Finset.single_le_sum (f := fun b => (p b w₀) ^ 2) (fun _ _ => sq_nonneg _) ha₀)
          have hterm : 0 < (if syrSlicePi s F p w₀ = 0 then 0
              else (∑ a ∈ F, (p a w₀) ^ 2) / syrSlicePi s F p w₀) := by
            simp only [hpi0.ne', ↓reduceIte]; exact div_pos hsq0 hpi0
          exact lt_of_lt_of_le hterm (Finset.single_le_sum
            (f := fun w : ZMod (3 ^ s) => if syrSlicePi s F p w = 0 then 0
              else (∑ a ∈ F, (p a w) ^ 2) / syrSlicePi s F p w)
            (fun w _ => by
              split_ifs with hz
              · exact le_rfl
              · exact div_nonneg (Finset.sum_nonneg fun b _ => sq_nonneg _)
                  (Finset.sum_nonneg fun b hb => hp_nn b hb w)) (Finset.mem_univ w₀))
        have hrat : syrWeightedCollision s F p / M_F ≤ C₃ / Real.sqrt (s : ℝ) := by
          rw [div_le_iff₀ hM_pos]
          linarith [show C₃ * M_F / Real.sqrt (s : ℝ) = (C₃ / Real.sqrt (s : ℝ)) * M_F by ring]
        have hlog_rat : Real.log (syrWeightedCollision s F p / M_F) ≤
            Real.log C₃ - (1 / 2 : ℝ) * Real.log (s : ℝ) := by
          have hl := Real.log_le_log (div_pos hcol_pos hM_pos) hrat
          rw [Real.log_div hC3.ne' hsqrt_pos.ne', Real.log_sqrt hs_posR.le] at hl
          linarith
        have hmul := mul_le_mul_of_nonneg_left hlog_rat hM_pos.le
        have hMC3 : M_F * Real.log C₃ ≤ max 0 (Real.log C₃) := by
          rcases le_or_gt (Real.log C₃) 0 with hle | hgt
          · exact (mul_nonpos_of_nonneg_of_nonpos hM_pos.le hle).trans (le_max_left _ _)
          · exact (mul_le_of_le_one_left hgt.le hM_le1).trans (le_max_right _ _)
        linarith
    linarith

/-! ## 4. Multi-Foil Separation: `c = 3` Collapse, `3x + 5`, `c = -1`, & Even-`c` -/

private lemma posTuplesLe_one_two_eq :
    posTuplesLe 1 2 = ({[1], [2]} : Finset (List ℕ)) := by
  ext ks
  rw [posTuplesLe_mem_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hlen, hpos, hsum⟩
    cases ks with
    | nil => simp at hlen
    | cons a rest =>
      cases rest with
      | nil =>
        have ha1 : 1 ≤ a := hpos a (by simp)
        have ha2 : a ≤ 2 := by simpa using hsum
        have : a = 1 ∨ a = 2 := by omega
        rcases this with rfl | rfl <;> simp
      | cons _ _ => simp at hlen
  · rintro (rfl | rfl) <;> simp

private lemma syrTupleJointLawC_one_two_val (c : ℤ) (a : ℕ) (w : ZMod (3 ^ 1)) :
    syrTupleJointLawC c 1 2 a w =
      (if a = 1 ∧ ((c : ZMod (3 ^ 1)) * 2 = w) then (1 / 2 : ℝ) else 0) +
      (if a = 2 ∧ ((c : ZMod (3 ^ 1)) = w) then (1 / 4 : ℝ) else 0) := by
  have hp1 : TaoSyracuseRenewalCore.syracusePeriod 1 = 2 := by decide
  have h1 : foldSyrZModC c 1 [1] 0 = (c : ZMod (3 ^ 1)) * 2 := by
    change stepMapC c 1 ((1 - 1) % TaoSyracuseRenewalCore.syracusePeriod 1 + 1) 0 =
      (c : ZMod (3 ^ 1)) * 2
    rw [hp1]; unfold stepMapC; simp; rw [hp1]; norm_num
  have h2 : foldSyrZModC c 1 [2] 0 = (c : ZMod (3 ^ 1)) := by
    change stepMapC c 1 ((2 - 1) % TaoSyracuseRenewalCore.syracusePeriod 1 + 1) 0 =
      (c : ZMod (3 ^ 1))
    rw [hp1]; unfold stepMapC; simp; rw [hp1]; norm_num
  unfold syrTupleJointLawC
  rw [posTuplesLe_one_two_eq, Finset.sum_filter,
    Finset.sum_insert (by decide), Finset.sum_singleton, h1, h2]
  simp only [List.sum_cons, List.sum_nil, add_zero, one_div, pow_one]
  congr 1
  · by_cases h : a = 1 ∧ (c : ZMod (3 ^ 1)) * 2 = w
    · have h' : 1 = a ∧ (c : ZMod (3 ^ 1)) * 2 = w := ⟨h.1.symm, h.2⟩
      rw [ite_eq_left h', ite_eq_left h]
    · have h' : ¬ (1 = a ∧ (c : ZMod (3 ^ 1)) * 2 = w) := fun ⟨ha, hw⟩ => h ⟨ha.symm, hw⟩
      rw [ite_eq_right h', ite_eq_right h]
  · by_cases h : a = 2 ∧ (c : ZMod (3 ^ 1)) = w
    · have h' : 2 = a ∧ (c : ZMod (3 ^ 1)) = w := ⟨h.1.symm, h.2⟩
      rw [ite_eq_left h', ite_eq_left h]; norm_num
    · have h' : ¬ (2 = a ∧ (c : ZMod (3 ^ 1)) = w) := fun ⟨ha, hw⟩ => h ⟨ha.symm, hw⟩
      rw [ite_eq_right h', ite_eq_right h]

/-- Exact evaluation witness on `s = 1, M = 2, F = {1, 2}` (`M_F = 3 / 4`) separating `c = 5`
and `c = -1` (`syrSliceMI = log 2`, `syrUniformKL = (3 / 4) * log 3 - log 2`) from `c = 3`
(`syrSliceMI = (3 / 4) * log (4 / 3) < log 2`, `syrUniformKL = (3 / 2) * (log 3 - log 2)`),
paired with `3x + 5` trap-cycle compatibility (`{1, 19, 23}`) and even-`c` (`c = 2`) halving
failure. -/
theorem mutual_info_c3_collapse_and_five_trap_witness :
    let F : Finset ℕ := {1, 2}
    let p5 := syrTupleJointLawC 5 1 2
    let pm1 := syrTupleJointLawC (-1) 1 2
    let p3 := syrTupleJointLawC 3 1 2
    (∑ a ∈ F, syrSliceQ 1 F p5 a = 3 / 4 ∧
      syrSliceMI 1 F p5 = Real.log 2 ∧
      syrSliceMI 1 F pm1 = Real.log 2 ∧
      syrSliceMI 1 F p3 = (3 / 4 : ℝ) * Real.log (4 / 3) ∧
      syrSliceMI 1 F p3 < syrSliceMI 1 F p5 ∧
      syrUniformKL 1 (syrSlicePi 1 F p5) = (3 / 4 : ℝ) * Real.log 3 - Real.log 2 ∧
      syrUniformKL 1 (syrSlicePi 1 F p3) = (3 / 2 : ℝ) * (Real.log 3 - Real.log 2) ∧
      syrUniformKL 1 (syrSlicePi 1 F p5) < syrUniformKL 1 (syrSlicePi 1 F p3)) ∧
    (∀ x ∈ ({1, 19, 23} : Finset ℕ),
      0 < stationarySyracuseMeasureC 5 1 (x : ZMod (3 ^ 1)) ∧
      unshortcutCollatzMinC 5 x = collatzOrbitMinC 5 x) ∧
    (syrOddStepC 2 1 = 5 ∧ padicValNat 2 (3 * 1 + 2) = 0) := by
  intro F p5 pm1 p3
  have huni1 : (Finset.univ : Finset (ZMod (3 ^ 1))) = {0, 1, 2} := by decide
  have hc5_2 : ((5 : ℤ) : ZMod (3 ^ 1)) * 2 = 1 := by decide
  have hc5_1 : ((5 : ℤ) : ZMod (3 ^ 1)) = 2 := by decide
  have hc3_2 : ((3 : ℤ) : ZMod (3 ^ 1)) * 2 = 0 := by decide
  have hc3_1 : ((3 : ℤ) : ZMod (3 ^ 1)) = 0 := by decide
  have hp5_val : ∀ a w, p5 a w =
      (if a = 1 ∧ ((1 : ZMod (3 ^ 1)) = w) then (1 / 2 : ℝ) else 0) +
      (if a = 2 ∧ ((2 : ZMod (3 ^ 1)) = w) then (1 / 4 : ℝ) else 0) := fun a w => by
    dsimp only [p5]; rw [syrTupleJointLawC_one_two_val, hc5_2, hc5_1]
  have hp3_val : ∀ a w, p3 a w =
      (if a = 1 ∧ ((0 : ZMod (3 ^ 1)) = w) then (1 / 2 : ℝ) else 0) +
      (if a = 2 ∧ ((0 : ZMod (3 ^ 1)) = w) then (1 / 4 : ℝ) else 0) := fun a w => by
    dsimp only [p3]; rw [syrTupleJointLawC_one_two_val, hc3_2, hc3_1]
  have h01 : (0 : ZMod (3 ^ 1)) ≠ 1 := by decide
  have h02 : (0 : ZMod (3 ^ 1)) ≠ 2 := by decide
  have h10 : (1 : ZMod (3 ^ 1)) ≠ 0 := by decide
  have h12 : (1 : ZMod (3 ^ 1)) ≠ 2 := by decide
  have h20 : (2 : ZMod (3 ^ 1)) ≠ 0 := by decide
  have h21 : (2 : ZMod (3 ^ 1)) ≠ 1 := by decide
  have hq5_1 : syrSliceQ 1 F p5 1 = 1 / 2 := by
    unfold syrSliceQ; rw [huni1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]; simp only [hp5_val, h10, h12, h21]
    norm_num
  have hq5_2 : syrSliceQ 1 F p5 2 = 1 / 4 := by
    unfold syrSliceQ; rw [huni1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]; simp only [hp5_val, h12, h20, h21]
    norm_num
  have hq3_1 : syrSliceQ 1 F p3 1 = 1 / 2 := by
    unfold syrSliceQ; rw [huni1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]; simp only [hp3_val, h01, h02]
    norm_num
  have hq3_2 : syrSliceQ 1 F p3 2 = 1 / 4 := by
    unfold syrSliceQ; rw [huni1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]; simp only [hp3_val, h01, h02]
    norm_num
  have hpi5 : ∀ w : ZMod (3 ^ 1),
      syrSlicePi 1 F p5 w = (if w = 1 then (1 / 2 : ℝ) else 0) + (if w = 2 then 1 / 4 else 0) := by
    intro w; unfold syrSlicePi
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    have hw_eq : w = 0 ∨ w = 1 ∨ w = 2 := by
      have hm : w ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 1))) := huni1 ▸ Finset.mem_univ w
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    rcases hw_eq with rfl | rfl | rfl <;>
      simp [hp5_val, h01, h02, h10, h12, h20, h21]
  have hpi3 : ∀ w : ZMod (3 ^ 1),
      syrSlicePi 1 F p3 w = if w = 0 then (3 / 4 : ℝ) else 0 := by
    intro w; unfold syrSlicePi
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    have hw_eq : w = 0 ∨ w = 1 ∨ w = 2 := by
      have hm : w ∈ ({0, 1, 2} : Finset (ZMod (3 ^ 1))) := huni1 ▸ Finset.mem_univ w
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    rcases hw_eq with rfl | rfl | rfl
    · simp [hp3_val]; norm_num
    · simp [hp3_val, h01, h10]
    · simp [hp3_val, h02, h20]
  have hmass5 : ∑ a ∈ F, syrSliceQ 1 F p5 a = 3 / 4 := by
    rw [Finset.sum_insert (by decide), Finset.sum_singleton, hq5_1, hq5_2]; norm_num
  have hmi5 : syrSliceMI 1 F p5 = Real.log 2 := by
    unfold syrSliceMI
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [huni1, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [hp5_val, hpi5, hq5_1, hq5_2, h01, h02, h10, h12, h20, h21, ↓reduceIte]
    norm_num
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hmim1 : syrSliceMI 1 F pm1 = Real.log 2 := by
    rw [syrSliceMI_odd_c_eq (c := -1) (by decide) 1 2 F,
      ← syrSliceMI_odd_c_eq (c := 5) (by decide) 1 2 F, hmi5]
  have hmi3 : syrSliceMI 1 F p3 = (3 / 4 : ℝ) * Real.log (4 / 3) := by
    unfold syrSliceMI
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [huni1, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [hp3_val, hpi3, hq3_1, hq3_2, h01, h02, h10, h20, ↓reduceIte]
    norm_num; ring
  have hmi_lt : syrSliceMI 1 F p3 < syrSliceMI 1 F p5 := by
    rw [hmi3, hmi5]
    have h43 : Real.log ((4 / 3 : ℝ) ^ 3) < Real.log ((2 : ℝ) ^ 4) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h43; push_cast at h43; linarith
  have hkl5 : syrUniformKL 1 (syrSlicePi 1 F p5) = (3 / 4 : ℝ) * Real.log 3 - Real.log 2 := by
    unfold syrUniformKL
    rw [huni1, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [hpi5, h01, h02, h12, h21, ↓reduceIte]; norm_num
    rw [Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hkl3 : syrUniformKL 1 (syrSlicePi 1 F p3) = (3 / 2 : ℝ) * (Real.log 3 - Real.log 2) := by
    unfold syrUniformKL
    rw [huni1, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [hpi3, h10, h20, ↓reduceIte]; norm_num
    rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.log_pow,
      Real.log_div (by norm_num) (by norm_num)]; push_cast; ring
  have hkl_lt : syrUniformKL 1 (syrSlicePi 1 F p5) < syrUniformKL 1 (syrSlicePi 1 F p3) := by
    rw [hkl5, hkl3]
    have h27 : Real.log ((2 : ℝ) ^ 2) < Real.log ((3 : ℝ) ^ 3) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h27; push_cast at h27; linarith
  have htrap := kl_regularity_five_trap_and_orlicz_witness.1.2.2.2.2.2.2
  have hunsh := tao2022_five_trap_and_sharpness_witness.1
  have htrap_pair : ∀ x ∈ ({1, 19, 23} : Finset ℕ),
      0 < stationarySyracuseMeasureC 5 1 (x : ZMod (3 ^ 1)) ∧
      unshortcutCollatzMinC 5 x = collatzOrbitMinC 5 x := by
    intro x hx
    refine ⟨htrap x hx, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hunsh.1.1.trans hunsh.1.2.symm
    · exact hunsh.2.1.1.trans hunsh.2.1.2.symm
    · exact hunsh.2.2.1.1.trans hunsh.2.2.1.2.symm
  have heven : syrOddStepC 2 1 = 5 ∧ padicValNat 2 (3 * 1 + 2) = 0 := by
    have hv : padicValNat 2 5 = 0 := by
      rw [Nat.padicValNat_def]
      exact multiplicity_eq_zero_of_not_dvd (by decide)
    have hsyr : syrOddStepC 2 1 = 5 := by
      unfold syrOddStepC
      have hv2 : v2 5 = 0 := by unfold v2; simp
      rw [show 3 * 1 + 2 = 5 by norm_num, hv2]
      norm_num
    exact ⟨hsyr, hv⟩
  exact ⟨⟨hmass5, hmi5, hmim1, hmi3, hmi_lt, hkl5, hkl3, hkl_lt⟩, htrap_pair, heven⟩

/-- **PT `#281` (`odd_c_syracuse_mutual_info_criteria_core`):**
Universal odd-`c` (`c : ℤ`, `c % 3 ≠ 0`) lift of `SyracuseMutualInfoCriteria`
(`Campaign 15 Phase 2B.2`), bundling `mulOddCEquiv` invariance of slice entropy, mutual
information, weighted collision, and marginal KL, the `L log L` Orlicz-to-`(KL + MI)`
decomposition, sub-probability KL monotonicity, weighted Rényi-`H₂` and `D_KL`-cancelling log-peak
mutual-information bounds on `syrTupleJointLawC`, the `c = 3` subgroup collapse witness, `3x + 5`
/ `c = -1` / `c = 2` witnesses, and `collatz_conjecture_closed = false`. -/
theorem odd_c_syracuse_mutual_info_criteria_core :
    (∀ (c : ℤ), c % 3 ≠ 0 →
      (∀ (s M : ℕ) (F : Finset ℕ),
        let p := syrTupleJointLawC c s M
        (∑ a ∈ F, syrSliceQ s F p a *
          ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
            let f := if syrSliceQ s F p a = 0 then 0 else (3 : ℝ) ^ s * p a w / syrSliceQ s F p a
            f * Real.log (1 + f))) ≤
          1 + syrUniformKL s (syrSlicePi s F p) + syrSliceMI s F p) ∧
      (∀ (s M : ℕ) (F : Finset ℕ) (pi_s : ZMod (3 ^ s) → ℝ),
        (∀ w, syrSlicePi s F (syrTupleJointLawC c s M) w ≤ pi_s w) →
        syrUniformKL s (syrSlicePi s F (syrTupleJointLawC c s M)) ≤
          syrUniformKL s pi_s + 1 / Real.exp 1) ∧
      (∀ (s M : ℕ) (F : Finset ℕ),
        let p := syrTupleJointLawC c s M
        let M_F := ∑ a ∈ F, syrSliceQ s F p a
        0 < M_F →
        syrSliceMI s F p ≤
          syrSliceEntropyA s F p + M_F * Real.log (syrWeightedCollision s F p / M_F)) ∧
      (∀ (s M : ℕ) (F : Finset ℕ) (peak : ZMod (3 ^ s) → ℝ),
        1 ≤ s → (∀ w, 0 < peak w) →
        (∀ a ∈ F, ∀ w, syrTupleJointLawC c s M a w ≤ peak w) →
        let p := syrTupleJointLawC c s M
        let M_F := ∑ a ∈ F, syrSliceQ s F p a
        syrUniformKL s (syrSlicePi s F p) + syrSliceMI s F p ≤
          syrSliceEntropyA s F p - (M_F / 2) * Real.log (s : ℝ) + syrLogPeakExpect s F p peak)) ∧
    (∀ (s : ℕ), 1 ≤ s → ∀ (M a : ℕ) (w : ZMod (3 ^ s)),
      ¬ 3 ∣ w.val → syrTupleJointLawC 3 s M a w = 0) ∧
    (syrSliceMI 1 {1, 2} (syrTupleJointLawC 5 1 2) = Real.log 2 ∧
      syrSliceMI 1 {1, 2} (syrTupleJointLawC (-1) 1 2) = Real.log 2 ∧
      syrSliceMI 1 {1, 2} (syrTupleJointLawC 3 1 2) = (3 / 4 : ℝ) * Real.log (4 / 3) ∧
      syrSliceMI 1 {1, 2} (syrTupleJointLawC 3 1 2) <
        syrSliceMI 1 {1, 2} (syrTupleJointLawC 5 1 2) ∧
      syrUniformKL 1 (syrSlicePi 1 {1, 2} (syrTupleJointLawC 5 1 2)) <
        syrUniformKL 1 (syrSlicePi 1 {1, 2} (syrTupleJointLawC 3 1 2))) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  have hw := mutual_info_c3_collapse_and_five_trap_witness.1
  refine ⟨fun _ hc =>
      let o := slice_orlicz_le_kl_plus_mutual_info_odd_c hc
      let r := weighted_renyi_and_log_peak_bound_mutual_info_odd_c hc
      ⟨o.1, o.2.1, r.1, r.2.1⟩,
    fun _ hs M a _ hw3 => syrTupleJointLawC_c3_support hs M a hw3,
    ⟨hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.2.2⟩,
    ⟨false, rfl⟩⟩

end

end PostTaoBridge.OddCSyracuseMutualInfoCriteriaCore

/- APAF Bioinformatics | OddCSyracuseMutualInfoCriteriaCore.lean | Approved | 2026-12-26 -/
