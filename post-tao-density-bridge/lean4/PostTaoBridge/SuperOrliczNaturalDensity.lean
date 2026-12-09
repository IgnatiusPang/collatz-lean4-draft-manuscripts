import Mathlib
import PostTaoBridge.SuperOrliczStepDecay
import PostTaoBridge.SuperOrliczStationaryBound
import PostTaoBridge.SliceLpRatioCancellation
import PostTaoBridge.GreenLpPolynomialBridge
import PostTaoBridge.PreExhaustionOrliczShellBridge
import PostTaoBridge.QuantitativeOrliczNaturalDensity

/-!
# Super-Orlicz `(log(1 + (√δ)⁻¹))^(-r)` Arbitrary-Power Natural-Density Transfer

Upgrades `QuantitativeOrliczNaturalDensity` (`O(1 / log(1 + δ^(-1/2)))`, `r = 1`) from
`AllLevelTwistedFourierDecay` alone (zero new hypotheses) to arbitrarily high logarithmic
powers `O_r((log(1 + (√δ)⁻¹))^(-r)) + √δ` for every `r : ℕ` (`1 ≤ r`):
1. `modular_slice_super_orlicz_uniform_bound`: uniform `(log(1 + ·))^r` slice Orlicz bound
   via `stationary_super_orlicz_uniform_bound` + `modular_slice_ratio_l43_uniform_bound`.
2. `quantitative_super_orlicz_full_dyadic_shell_transfer_bound`: explicit `O_r((log(1 + (√δ)⁻¹))^(-r))`
   full dyadic-shell transfer for arbitrary `f : ℕ → ℝ` via `odd_shell_transfer_to_full_dyadic_shell`.
-/

namespace PostTaoBridge.SuperOrliczNaturalDensity

open Real
open scoped BigOperators Classical
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.SyracuseMutualInfoCriteria
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.SubcriticalLpGreenTauberianBridge
open PostTaoBridge.OrliczGreenTauberianBridge
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.TwistedMultiscaleL1Decay
open PostTaoBridge.PreExhaustionCosetDriftWeight
open PostTaoBridge.PreExhaustionOrliczShellBridge
open PostTaoBridge.UnifiedSyracuseFrontierBridge
open PostTaoBridge.QuantitativeOrliczNaturalDensity
open PostTaoBridge.SliceLpRatioCancellation
open PostTaoBridge.GreenLpPolynomialBridge
open PostTaoBridge.SuperOrliczStepDecay
open PostTaoBridge.SuperOrliczStationaryBound

noncomputable section

/-- Finite weighted Green Super-Orlicz moment on `Finset.Icc 1 N`. -/
def syrGreenSuperOrliczMoment (r K N : ℕ) (A W : Finset ℕ) : ℝ :=
  ∑ y ∈ Finset.Icc 1 N,
    superOrliczPsi r (syrGreenRN K N A W y) / ((y : ℝ) * logNorm N)

private lemma superOrlicz_logNorm_pos (N : ℕ) (hN : 1 ≤ N) : 0 < logNorm N := by
  unfold logNorm
  have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ≤ ∑ x ∈ Finset.Ico 1 (N + 1), (1 : ℝ) / (x : ℝ) :=
    Finset.single_le_sum (f := fun x : ℕ => (1 : ℝ) / (x : ℝ))
      (fun x _ => by positivity) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  exact lt_of_lt_of_le (by norm_num) h1

private lemma superOrlicz_rn_nonneg (K N : ℕ) (A W : Finset ℕ) (y : ℕ) :
    0 ≤ syrGreenRN K N A W y := by
  unfold syrGreenRN
  split_ifs
  · exact le_rfl
  · have hlog : 0 ≤ logNorm N := by
      unfold logNorm; exact Finset.sum_nonneg fun _ _ => by positivity
    positivity

private lemma driftWeight_nonneg (K s a y : ℕ) : 0 ≤ driftWeight K s a y := by
  unfold driftWeight
  split_ifs
  · have h1 : 0 ≤ logNorm (2 ^ (K + 1) - 1) := by
      unfold logNorm; exact Finset.sum_nonneg fun _ _ => by positivity
    have hq : 0 ≤ syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    positivity
  · exact le_rfl

private lemma modularSliceDensity_nonneg (s a : ℕ) (w : ZMod (3 ^ s)) :
    0 ≤ modularSliceDensity s a w := by
  unfold modularSliceDensity
  dsimp only
  split_ifs
  · exact le_rfl
  · have hp : 0 ≤ syrTupleJointLaw s (3 * s + 1) a w := Finset.sum_nonneg fun _ _ => by positivity
    have hq : 0 ≤ syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    positivity

/-! ## 2. Modular Slice & Pre-Exhaustion Green Super-Orlicz Uniform Boundedness -/

/-- **Principal Declaration 7 (`modular_slice_super_orlicz_uniform_bound`):**
    Combines `stationary_super_orlicz_uniform_bound` and `modular_slice_ratio_l43_uniform_bound`
    (`AllLevelTwistedFourierDecay`) to yield uniform Super-Orlicz boundedness across all slices
    `s ≥ 1` for every power `r : ℕ` (`1 ≤ r`). -/
theorem modular_slice_super_orlicz_uniform_bound (hdec_all : AllLevelTwistedFourierDecay)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ C_Orlicz_r : ℝ, 0 < C_Orlicz_r ∧ ∀ s : ℕ, 1 ≤ s →
      let M := 3 * s + 1
      let F := canonicalDriftSlice s
      let p := syrTupleJointLaw s M
      (∑ a ∈ F, syrSliceQ s F p a *
        ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
          superOrliczPsi r (modularSliceDensity s a w))) ≤ C_Orlicz_r := by
  obtain ⟨C_stat_r, hCs_pos, h_stat⟩ := stationary_super_orlicz_uniform_bound hdec_all r hr
  obtain ⟨C_ratio, hCr_pos, h_ratio⟩ := modular_slice_ratio_l43_uniform_bound hdec_all
  let C_Orlicz_r : ℝ := (2 : ℝ) ^ (r - 1) * (C_stat_r + (((3 * r : ℕ) : ℝ) ^ r) * C_ratio)
  refine ⟨C_Orlicz_r, by positivity, fun s hs => ?_⟩
  intro M F law
  have := neZero_three_pow s
  have hp_nn : ∀ a w, 0 ≤ law a w := fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hq_nn : ∀ a, 0 ≤ syrSliceQ s F law a := fun a => Finset.sum_nonneg fun _ _ => hp_nn a _
  have hpi_nn : ∀ w, 0 ≤ syrSlicePi s F law w := fun w => Finset.sum_nonneg fun a _ => hp_nn a w
  have h3s_pos : (0 : ℝ) < (3 : ℝ) ^ s := by positivity
  have hrow_eq : ∀ a ∈ F,
      syrSliceQ s F law a * ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
        superOrliczPsi r (modularSliceDensity s a w)) =
        ∑ w : ZMod (3 ^ s),
          if syrSliceQ s F law a = 0 ∨ syrSlicePi s F law w = 0 then 0
          else law a w * (Real.log (1 + modularSliceDensity s a w)) ^ r := by
    intro a haF
    by_cases hq0 : syrSliceQ s F law a = 0
    · have hf0 : ∀ w, modularSliceDensity s a w = 0 := fun w => by
        unfold modularSliceDensity
        change (if syrSliceQ s F law a = 0 then 0 else _) = 0
        simp [hq0]
      have hpsi0 : superOrliczPsi r 0 = 0 := by unfold superOrliczPsi; simp
      simp [hq0, hf0, hpsi0]
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hpi0 : syrSlicePi s F law w = 0
      · have hlaw0 : law a w = 0 := le_antisymm
          ((Finset.single_le_sum (fun b _ => hp_nn b w) haF).trans_eq hpi0) (hp_nn a w)
        have hf0 : modularSliceDensity s a w = 0 := by
          unfold modularSliceDensity
          change (if syrSliceQ s F law a = 0 then 0 else (3 : ℝ) ^ s * law a w / syrSliceQ s F law a) = 0
          simp [hlaw0]
        have hpsi0 : superOrliczPsi r 0 = 0 := by unfold superOrliczPsi; simp
        simp [hpi0, hf0, hpsi0]
      · have hnot0 : ¬ (syrSliceQ s F law a = 0 ∨ syrSlicePi s F law w = 0) :=
          fun h => h.elim hq0 hpi0
        simp only [hnot0, ↓reduceIte]
        have hf_eq : modularSliceDensity s a w = (3 : ℝ) ^ s * law a w / syrSliceQ s F law a := by
          unfold modularSliceDensity
          change (if syrSliceQ s F law a = 0 then 0 else (3 : ℝ) ^ s * law a w / syrSliceQ s F law a) = _
          simp [hq0]
        unfold superOrliczPsi
        rw [hf_eq]
        field_simp [hq0, h3s_pos.ne']
  have hpt : ∀ a ∈ F, ∀ w : ZMod (3 ^ s),
      (if syrSliceQ s F law a = 0 ∨ syrSlicePi s F law w = 0 then 0
        else law a w * (Real.log (1 + modularSliceDensity s a w)) ^ r) ≤
        (2 : ℝ) ^ (r - 1) *
          (law a w * (Real.log (1 + (3 : ℝ) ^ s * syrSlicePi s F law w)) ^ r +
            (((3 * r : ℕ) : ℝ) ^ r) *
              (if syrSliceQ s F law a = 0 ∨ syrSlicePi s F law w = 0 then 0
                else law a w * (law a w / (syrSliceQ s F law a * syrSlicePi s F law w)) ^ ((1 / 3 : ℝ)))) := by
    intro a _ w
    by_cases h0 : syrSliceQ s F law a = 0 ∨ syrSlicePi s F law w = 0
    · simp only [h0, ↓reduceIte]
      have hlog_nn : 0 ≤ Real.log (1 + (3 : ℝ) ^ s * syrSlicePi s F law w) :=
        Real.log_nonneg (by linarith [mul_nonneg h3s_pos.le (hpi_nn w)])
      have h1 : 0 ≤ law a w * (Real.log (1 + (3 : ℝ) ^ s * syrSlicePi s F law w)) ^ r :=
        mul_nonneg (hp_nn a w) (pow_nonneg hlog_nn r)
      positivity
    · simp only [h0, ↓reduceIte]
      have hq_pos : 0 < syrSliceQ s F law a := lt_of_le_of_ne (hq_nn a) (fun h => h0 (Or.inl h.symm))
      have hpi_pos : 0 < syrSlicePi s F law w := lt_of_le_of_ne (hpi_nn w) (fun h => h0 (Or.inr h.symm))
      let A_w : ℝ := (3 : ℝ) ^ s * syrSlicePi s F law w
      let B_aw : ℝ := law a w / (syrSliceQ s F law a * syrSlicePi s F law w)
      have hA_nn : 0 ≤ A_w := mul_nonneg h3s_pos.le hpi_pos.le
      have hB_nn : 0 ≤ B_aw := div_nonneg (hp_nn a w) (mul_pos hq_pos hpi_pos).le
      have hf_eq : modularSliceDensity s a w = A_w * B_aw := by
        unfold modularSliceDensity
        change (if syrSliceQ s F law a = 0 then 0 else (3 : ℝ) ^ s * law a w / syrSliceQ s F law a) = A_w * B_aw
        dsimp [A_w, B_aw]
        simp [hq_pos.ne']
        field_simp [hq_pos.ne', hpi_pos.ne']
      have h1AB : 1 + A_w * B_aw ≤ (1 + A_w) * (1 + B_aw) := by nlinarith
      have hlog_split : Real.log (1 + modularSliceDensity s a w) ≤
          Real.log (1 + A_w) + Real.log (1 + B_aw) := by
        rw [hf_eq, ← Real.log_mul (by linarith) (by linarith)]
        exact Real.log_le_log (by nlinarith) h1AB
      have hlogA_nn : 0 ≤ Real.log (1 + A_w) := Real.log_nonneg (by linarith)
      have hlogB_nn : 0 ≤ Real.log (1 + B_aw) := Real.log_nonneg (by linarith)
      have hlogf_nn : 0 ≤ Real.log (1 + modularSliceDensity s a w) := by
        rw [hf_eq]; exact Real.log_nonneg (by nlinarith)
      have hpow_split : (Real.log (1 + modularSliceDensity s a w)) ^ r ≤
          (2 : ℝ) ^ (r - 1) * ((Real.log (1 + A_w)) ^ r +
            (((3 * r : ℕ) : ℝ) ^ r) * B_aw ^ ((1 / 3 : ℝ))) := by
        have h1 := (pow_le_pow_left₀ hlogf_nn hlog_split r).trans
          (superOrlicz_rpow_log_add_le hlogA_nn hlogB_nn r hr)
        exact h1.trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (superOrlicz_log_rpow_le_third hB_nn r hr)) (by positivity))
      calc law a w * (Real.log (1 + modularSliceDensity s a w)) ^ r
          ≤ law a w * ((2 : ℝ) ^ (r - 1) * ((Real.log (1 + A_w)) ^ r +
              (((3 * r : ℕ) : ℝ) ^ r) * B_aw ^ ((1 / 3 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hpow_split (hp_nn a w)
        _ = (2 : ℝ) ^ (r - 1) * (law a w * (Real.log (1 + A_w)) ^ r +
              (((3 * r : ℕ) : ℝ) ^ r) * (law a w * B_aw ^ ((1 / 3 : ℝ)))) := by ring
  have hstat_part :
      ∑ a ∈ F, ∑ w : ZMod (3 ^ s),
        law a w * (Real.log (1 + (3 : ℝ) ^ s * syrSlicePi s F law w)) ^ r ≤ C_stat_r := by
    calc ∑ a ∈ F, ∑ w : ZMod (3 ^ s),
            law a w * (Real.log (1 + (3 : ℝ) ^ s * syrSlicePi s F law w)) ^ r
        = ∑ w : ZMod (3 ^ s),
            syrSlicePi s F law w * (Real.log (1 + (3 : ℝ) ^ s * syrSlicePi s F law w)) ^ r := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [← Finset.sum_mul]; rfl
      _ ≤ ∑ w : ZMod (3 ^ s),
            stationarySyracuseMeasure s w *
              (Real.log (1 + (3 : ℝ) ^ s * stationarySyracuseMeasure s w)) ^ r := by
          refine Finset.sum_le_sum fun w _ => ?_
          have hpi_le := sliceLp_syrSlicePi_le_stationary s hs w
          have hlog_le : Real.log (1 + (3 : ℝ) ^ s * syrSlicePi s F law w) ≤
              Real.log (1 + (3 : ℝ) ^ s * stationarySyracuseMeasure s w) :=
            Real.log_le_log (by linarith [mul_nonneg h3s_pos.le (hpi_nn w)])
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpi_le h3s_pos.le))
          have hlog_nn : 0 ≤ Real.log (1 + (3 : ℝ) ^ s * syrSlicePi s F law w) :=
            Real.log_nonneg (by linarith [mul_nonneg h3s_pos.le (hpi_nn w)])
          exact mul_le_mul hpi_le (pow_le_pow_left₀ hlog_nn hlog_le r)
            (pow_nonneg hlog_nn r) ((hpi_nn w).trans hpi_le)
      _ ≤ C_stat_r := h_stat s hs
  have hratio_part :
      ∑ a ∈ F, ∑ w : ZMod (3 ^ s),
        (if syrSliceQ s F law a = 0 ∨ syrSlicePi s F law w = 0 then 0
          else law a w * (law a w / (syrSliceQ s F law a * syrSlicePi s F law w)) ^ ((1 / 3 : ℝ))) ≤
        C_ratio := h_ratio s hs
  calc (∑ a ∈ F, syrSliceQ s F law a * ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
          superOrliczPsi r (modularSliceDensity s a w)))
      = ∑ a ∈ F, ∑ w : ZMod (3 ^ s),
          if syrSliceQ s F law a = 0 ∨ syrSlicePi s F law w = 0 then 0
          else law a w * (Real.log (1 + modularSliceDensity s a w)) ^ r :=
        Finset.sum_congr rfl hrow_eq
    _ ≤ ∑ a ∈ F, ∑ w : ZMod (3 ^ s),
          (2 : ℝ) ^ (r - 1) *
            (law a w * (Real.log (1 + (3 : ℝ) ^ s * syrSlicePi s F law w)) ^ r +
              (((3 * r : ℕ) : ℝ) ^ r) *
                (if syrSliceQ s F law a = 0 ∨ syrSlicePi s F law w = 0 then 0
                  else law a w * (law a w / (syrSliceQ s F law a * syrSlicePi s F law w)) ^ ((1 / 3 : ℝ)))) :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun w _ => hpt a ha w
    _ = (2 : ℝ) ^ (r - 1) *
          ((∑ a ∈ F, ∑ w : ZMod (3 ^ s),
              law a w * (Real.log (1 + (3 : ℝ) ^ s * syrSlicePi s F law w)) ^ r) +
            (((3 * r : ℕ) : ℝ) ^ r) * ∑ a ∈ F, ∑ w : ZMod (3 ^ s),
              if syrSliceQ s F law a = 0 ∨ syrSlicePi s F law w = 0 then 0
              else law a w * (law a w / (syrSliceQ s F law a * syrSlicePi s F law w)) ^ ((1 / 3 : ℝ))) := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ (r - 1) * (C_stat_r + (((3 * r : ℕ) : ℝ) ^ r) * C_ratio) :=
        mul_le_mul_of_nonneg_left (add_le_add hstat_part (mul_le_mul_of_nonneg_left hratio_part (by positivity)))
          (by positivity)

private lemma superOrlicz_drift_sum_le_avg_mod
    (K s a : ℕ) (hK : 2000 ≤ K) (_hs : 1 ≤ s) (_haF : a ∈ canonicalDriftSlice s)
    (H : ZMod (3 ^ s) → ℝ) (hH_nn : ∀ w, 0 ≤ H w) :
    let N := 2 ^ (K + 1) - 1
    let W := preExhaustionWindow K
    let F := canonicalDriftSlice s
    let law := syrTupleJointLaw s (3 * s + 1)
    ∑ y ∈ Finset.Icc 1 N, (driftWeight K s a y * H (y : ZMod (3 ^ s))) / ((y : ℝ) * logNorm N) ≤
      (12 / (W.card : ℝ)) * syrSliceQ s F law a * ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), H w) := by
  intro N W F law
  have := neZero_three_pow s
  have hN1 : 1 ≤ N := by dsimp [N]; have h2K : 2 ≤ 2 ^ (K + 1) := Nat.le_self_pow (by omega) 2; omega
  have hlog_pos : 0 < logNorm N := superOrlicz_logNorm_pos N hN1
  have hinv := preExhaustion_goodSeeds_invariants K (by omega)
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hinv.1)
  have hp_nn : ∀ a' w, 0 ≤ law a' w := fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hq_nn : 0 ≤ syrSliceQ s F law a := Finset.sum_nonneg fun _ _ => hp_nn a _
  have hby_w : ∑ y ∈ Finset.Icc 1 N, (driftWeight K s a y * H (y : ZMod (3 ^ s))) / ((y : ℝ) * logNorm N) =
      ∑ w : ZMod (3 ^ s), H w *
        ∑ y ∈ (Finset.Icc 1 N).filter (fun y : ℕ => (y : ZMod (3 ^ s)) = w),
          driftWeight K s a y / ((y : ℝ) * logNorm N) := by
    calc _ = ∑ y ∈ Finset.Icc 1 N, ∑ w : ZMod (3 ^ s),
            if (y : ZMod (3 ^ s)) = w then
              (driftWeight K s a y * H w) / ((y : ℝ) * logNorm N) else 0 := by
          refine Finset.sum_congr rfl fun y _ => by
            symm
            simp [Finset.sum_ite_eq Finset.univ (y : ZMod (3 ^ s))
              (fun w => (driftWeight K s a y * H w) / ((y : ℝ) * logNorm N))]
      _ = ∑ w : ZMod (3 ^ s), ∑ y ∈ Finset.Icc 1 N,
            if (y : ZMod (3 ^ s)) = w then
              H w * (driftWeight K s a y / ((y : ℝ) * logNorm N)) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ => by
            split_ifs <;> ring
      _ = ∑ w : ZMod (3 ^ s), H w *
            ∑ y ∈ (Finset.Icc 1 N).filter (fun y : ℕ => (y : ZMod (3 ^ s)) = w),
              driftWeight K s a y / ((y : ℝ) * logNorm N) := by
          refine Finset.sum_congr rfl fun w _ => by
            symm
            rw [Finset.mul_sum, Finset.sum_filter]
  rw [hby_w]
  have hmod_le : ∀ w : ZMod (3 ^ s),
      ∑ y ∈ (Finset.Icc 1 N).filter (fun y : ℕ => (y : ZMod (3 ^ s)) = w),
        driftWeight K s a y / ((y : ℝ) * logNorm N) ≤
        ((12 / (W.card : ℝ)) * syrSliceQ s F law a) * (1 / (3 : ℝ) ^ s) := by
    intro w
    have hterm : ∀ y ∈ (Finset.Icc 1 N).filter (fun y : ℕ => (y : ZMod (3 ^ s)) = w),
        driftWeight K s a y / ((y : ℝ) * logNorm N) =
          if inHarmonicBin K s a y then
            ((4 / (W.card : ℝ)) * syrSliceQ s F law a) * (1 / (y : ℝ)) else 0 := by
      intro y hy
      have hy1 : (y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1; omega)
      unfold driftWeight
      change (if inHarmonicBin K s a y then (4 * logNorm N / (W.card : ℝ)) * syrSliceQ s F law a else 0) /
          ((y : ℝ) * logNorm N) = _
      split_ifs
      · field_simp [hlog_pos.ne', hW_pos.ne', hy1]
      · simp
    calc ∑ y ∈ (Finset.Icc 1 N).filter (fun y : ℕ => (y : ZMod (3 ^ s)) = w),
            driftWeight K s a y / ((y : ℝ) * logNorm N)
        = ∑ y ∈ (Finset.Icc 1 N).filter (fun y : ℕ => (y : ZMod (3 ^ s)) = w),
            if inHarmonicBin K s a y then
              ((4 / (W.card : ℝ)) * syrSliceQ s F law a) * (1 / (y : ℝ)) else 0 :=
          Finset.sum_congr rfl hterm
      _ = ((4 / (W.card : ℝ)) * syrSliceQ s F law a) *
            ∑ y ∈ (Finset.Icc 1 N).filter (fun y : ℕ => inHarmonicBin K s a y ∧ (y : ZMod (3 ^ s)) = w),
              (1 / (y : ℝ)) := by
          have hfil : (Finset.Icc 1 N).filter (fun y : ℕ => inHarmonicBin K s a y ∧ (y : ZMod (3 ^ s)) = w) =
              ((Finset.Icc 1 N).filter (fun y : ℕ => (y : ZMod (3 ^ s)) = w)).filter (fun y : ℕ => inHarmonicBin K s a y) := by
            ext y; simp only [Finset.mem_filter]; tauto
          rw [hfil, Finset.sum_filter (s := (Finset.Icc 1 N).filter (fun y : ℕ => (y : ZMod (3 ^ s)) = w)),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      _ ≤ ((4 / (W.card : ℝ)) * syrSliceQ s F law a) * (3 / (3 : ℝ) ^ s) :=
          mul_le_mul_of_nonneg_left (preOrlicz_mod_three_pow_harmonic_le K s a N w) (by positivity)
      _ = ((12 / (W.card : ℝ)) * syrSliceQ s F law a) * (1 / (3 : ℝ) ^ s) := by ring
  calc ∑ w : ZMod (3 ^ s), H w *
          ∑ y ∈ (Finset.Icc 1 N).filter (fun y : ℕ => (y : ZMod (3 ^ s)) = w),
            driftWeight K s a y / ((y : ℝ) * logNorm N)
      ≤ ∑ w : ZMod (3 ^ s), H w * (((12 / (W.card : ℝ)) * syrSliceQ s F law a) * (1 / (3 : ℝ) ^ s)) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hmod_le w) (hH_nn w)
    _ = (12 / (W.card : ℝ)) * syrSliceQ s F law a * ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), H w) := by
        rw [← Finset.sum_mul]; ring

private lemma green_super_orlicz_uniform_bound (hdec_all : AllLevelTwistedFourierDecay)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ C_Green_r : ℝ, 0 < C_Green_r ∧ ∀ K : ℕ, 2000 ≤ K →
      syrGreenSuperOrliczMoment r K (2 ^ (K + 1) - 1)
        (preExhaustionGoodSeeds K) (preExhaustionWindow K) ≤ C_Green_r := by
  obtain ⟨C_Orlicz_r, hCo_pos, hslice⟩ := modular_slice_super_orlicz_uniform_bound hdec_all r hr
  let C_Green_r : ℝ := (2 : ℝ) ^ (r - 1) * (12 * (Real.log 30000) ^ r + 12 * C_Orlicz_r)
  refine ⟨C_Green_r, by have : 0 ≤ Real.log 30000 := Real.log_nonneg (by norm_num); positivity, fun K hK => ?_⟩
  let N := 2 ^ (K + 1) - 1
  let A := preExhaustionGoodSeeds K
  let W := preExhaustionWindow K
  have hinv := preExhaustion_goodSeeds_invariants K (by omega)
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hinv.1)
  have hpoint : ∀ y ∈ Finset.Icc 1 N,
      superOrliczPsi r (syrGreenRN K N A W y) ≤
        (2 : ℝ) ^ (r - 1) * ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
          driftWeight K s a y * ((Real.log 30000) ^ r * modularSliceDensity s a (y : ZMod (3 ^ s)) +
            superOrliczPsi r (modularSliceDensity s a (y : ZMod (3 ^ s)))) := by
    intro y hy
    have hy1 : 1 ≤ y := (Finset.mem_Icc.mp hy).1
    have hle := preOrlicz_syrGreenRN_le_drift_sum hK hy1
    dsimp only at hle
    have hpsi_mono : superOrliczPsi r (syrGreenRN K N A W y) ≤
        superOrliczPsi r (∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
          driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s))) := by
      have hrn_nn : 0 ≤ syrGreenRN K N A W y := superOrlicz_rn_nonneg K N A W y
      have hsum_nn : 0 ≤ ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
          driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s)) :=
        Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ =>
          mul_nonneg (driftWeight_nonneg K s a y) (modularSliceDensity_nonneg s a _)
      unfold superOrliczPsi
      exact mul_le_mul hle
        (pow_le_pow_left₀ (Real.log_nonneg (by linarith))
          (Real.log_le_log (by linarith) (by linarith)) r)
        (pow_nonneg (Real.log_nonneg (by linarith)) r) hsum_nn
    let pairs := W.sigma canonicalDriftSlice
    have hjensen := superOrliczPsi_subprob_jensen r hr pairs
      (fun p => driftWeight K p.1 p.2 y)
      (fun p => modularSliceDensity p.1 p.2 (y : ZMod (3 ^ p.1)))
      30000 (by norm_num)
      (fun p _ => driftWeight_nonneg K p.1 p.2 y)
      (fun p _ => modularSliceDensity_nonneg p.1 p.2 _)
      (by simpa [pairs, Finset.sum_sigma'] using drift_weight_sum_uniform_bound K y hK)
    have hsigma1 : (∑ i ∈ pairs, driftWeight K i.1 i.2 y * modularSliceDensity i.1 i.2 (y : ZMod (3 ^ i.1))) =
        ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
          driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s)) :=
      (Finset.sum_sigma' W canonicalDriftSlice
        (fun s a => driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s)))).symm
    have hsigma2 : (∑ i ∈ pairs, driftWeight K i.1 i.2 y *
          ((Real.log 30000) ^ r * modularSliceDensity i.1 i.2 (y : ZMod (3 ^ i.1)) +
            superOrliczPsi r (modularSliceDensity i.1 i.2 (y : ZMod (3 ^ i.1))))) =
        ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
          driftWeight K s a y * ((Real.log 30000) ^ r * modularSliceDensity s a (y : ZMod (3 ^ s)) +
            superOrliczPsi r (modularSliceDensity s a (y : ZMod (3 ^ s)))) :=
      (Finset.sum_sigma' W canonicalDriftSlice (fun s a =>
        driftWeight K s a y * ((Real.log 30000) ^ r * modularSliceDensity s a (y : ZMod (3 ^ s)) +
          superOrliczPsi r (modularSliceDensity s a (y : ZMod (3 ^ s)))))).symm
    rw [hsigma1, hsigma2] at hjensen
    exact hpsi_mono.trans hjensen
  have hlogN_pos : 0 < logNorm N := superOrlicz_logNorm_pos N (by dsimp [N]; have h2K : 2 ≤ 2 ^ (K + 1) := Nat.le_self_pow (by omega) 2; omega)
  have hy_div_le : ∀ y ∈ Finset.Icc 1 N,
      superOrliczPsi r (syrGreenRN K N A W y) / ((y : ℝ) * logNorm N) ≤
        (2 : ℝ) ^ (r - 1) * ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
          (driftWeight K s a y * ((Real.log 30000) ^ r * modularSliceDensity s a (y : ZMod (3 ^ s)) +
            superOrliczPsi r (modularSliceDensity s a (y : ZMod (3 ^ s))))) / ((y : ℝ) * logNorm N) := by
    intro y hy
    have hy1 : 1 ≤ y := (Finset.mem_Icc.mp hy).1
    have hden_pos : 0 < (y : ℝ) * logNorm N := mul_pos (Nat.cast_pos.mpr hy1) hlogN_pos
    calc superOrliczPsi r (syrGreenRN K N A W y) / ((y : ℝ) * logNorm N)
        ≤ ((2 : ℝ) ^ (r - 1) * ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
            driftWeight K s a y * ((Real.log 30000) ^ r * modularSliceDensity s a (y : ZMod (3 ^ s)) +
              superOrliczPsi r (modularSliceDensity s a (y : ZMod (3 ^ s))))) / ((y : ℝ) * logNorm N) :=
          div_le_div_of_nonneg_right (hpoint y hy) hden_pos.le
      _ = (2 : ℝ) ^ (r - 1) * ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
            (driftWeight K s a y * ((Real.log 30000) ^ r * modularSliceDensity s a (y : ZMod (3 ^ s)) +
              superOrliczPsi r (modularSliceDensity s a (y : ZMod (3 ^ s))))) / ((y : ℝ) * logNorm N) := by
          rw [mul_div_assoc, Finset.sum_div]; congr 1
          refine Finset.sum_congr rfl fun s _ => Finset.sum_div _ _ _
  have hsplit_main : syrGreenSuperOrliczMoment r K N A W ≤
      (2 : ℝ) ^ (r - 1) *
        ((Real.log 30000) ^ r * ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
          ∑ y ∈ Finset.Icc 1 N,
            (driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s))) / ((y : ℝ) * logNorm N) +
        ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s, ∑ y ∈ Finset.Icc 1 N,
          (driftWeight K s a y * superOrliczPsi r (modularSliceDensity s a (y : ZMod (3 ^ s)))) /
            ((y : ℝ) * logNorm N)) := by
    have hinner : ∑ y ∈ Finset.Icc 1 N, ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
          (driftWeight K s a y * ((Real.log 30000) ^ r * modularSliceDensity s a (y : ZMod (3 ^ s)) +
            superOrliczPsi r (modularSliceDensity s a (y : ZMod (3 ^ s))))) / ((y : ℝ) * logNorm N) =
        (Real.log 30000) ^ r * ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
          ∑ y ∈ Finset.Icc 1 N,
            (driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s))) / ((y : ℝ) * logNorm N) +
        ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s, ∑ y ∈ Finset.Icc 1 N,
          (driftWeight K s a y * superOrliczPsi r (modularSliceDensity s a (y : ZMod (3 ^ s)))) /
            ((y : ℝ) * logNorm N) := by
      have h1 : ∀ y ∈ Finset.Icc 1 N, ∀ s ∈ W,
          ∑ a ∈ canonicalDriftSlice s,
            (driftWeight K s a y * ((Real.log 30000) ^ r * modularSliceDensity s a (y : ZMod (3 ^ s)) +
              superOrliczPsi r (modularSliceDensity s a (y : ZMod (3 ^ s))))) / ((y : ℝ) * logNorm N) =
          (Real.log 30000) ^ r * ∑ a ∈ canonicalDriftSlice s,
              (driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s))) / ((y : ℝ) * logNorm N) +
            ∑ a ∈ canonicalDriftSlice s,
              (driftWeight K s a y * superOrliczPsi r (modularSliceDensity s a (y : ZMod (3 ^ s)))) /
                ((y : ℝ) * logNorm N) := by
        intro y _ s _
        symm
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      calc ∑ y ∈ Finset.Icc 1 N, ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
              (driftWeight K s a y * ((Real.log 30000) ^ r * modularSliceDensity s a (y : ZMod (3 ^ s)) +
                superOrliczPsi r (modularSliceDensity s a (y : ZMod (3 ^ s))))) / ((y : ℝ) * logNorm N)
          = ∑ y ∈ Finset.Icc 1 N,
              ((Real.log 30000) ^ r * ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
                  (driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s))) / ((y : ℝ) * logNorm N) +
                ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
                  (driftWeight K s a y * superOrliczPsi r (modularSliceDensity s a (y : ZMod (3 ^ s)))) /
                    ((y : ℝ) * logNorm N)) := by
            refine Finset.sum_congr rfl fun y hy => ?_
            rw [Finset.sum_congr rfl (h1 y hy), Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (Real.log 30000) ^ r * ∑ y ∈ Finset.Icc 1 N, ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
                (driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s))) / ((y : ℝ) * logNorm N) +
              ∑ y ∈ Finset.Icc 1 N, ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
                (driftWeight K s a y * superOrliczPsi r (modularSliceDensity s a (y : ZMod (3 ^ s)))) /
                  ((y : ℝ) * logNorm N) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ = (Real.log 30000) ^ r * ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s, ∑ y ∈ Finset.Icc 1 N,
                (driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s))) / ((y : ℝ) * logNorm N) +
              ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s, ∑ y ∈ Finset.Icc 1 N,
                (driftWeight K s a y * superOrliczPsi r (modularSliceDensity s a (y : ZMod (3 ^ s)))) /
                  ((y : ℝ) * logNorm N) := by
            have hsw1 : ∑ y ∈ Finset.Icc 1 N, ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
                  (driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s))) / ((y : ℝ) * logNorm N) =
                ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s, ∑ y ∈ Finset.Icc 1 N,
                  (driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s))) / ((y : ℝ) * logNorm N) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
            have hsw2 : ∑ y ∈ Finset.Icc 1 N, ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
                  (driftWeight K s a y * superOrliczPsi r (modularSliceDensity s a (y : ZMod (3 ^ s)))) /
                    ((y : ℝ) * logNorm N) =
                ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s, ∑ y ∈ Finset.Icc 1 N,
                  (driftWeight K s a y * superOrliczPsi r (modularSliceDensity s a (y : ZMod (3 ^ s)))) /
                    ((y : ℝ) * logNorm N) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
            rw [hsw1, hsw2]
    unfold syrGreenSuperOrliczMoment
    calc _ ≤ ∑ y ∈ Finset.Icc 1 N, (2 : ℝ) ^ (r - 1) * ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
              (driftWeight K s a y * ((Real.log 30000) ^ r * modularSliceDensity s a (y : ZMod (3 ^ s)) +
                superOrliczPsi r (modularSliceDensity s a (y : ZMod (3 ^ s))))) / ((y : ℝ) * logNorm N) :=
          Finset.sum_le_sum hy_div_le
      _ = (2 : ℝ) ^ (r - 1) * ∑ y ∈ Finset.Icc 1 N, ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
              (driftWeight K s a y * ((Real.log 30000) ^ r * modularSliceDensity s a (y : ZMod (3 ^ s)) +
                superOrliczPsi r (modularSliceDensity s a (y : ZMod (3 ^ s))))) / ((y : ℝ) * logNorm N) :=
          (Finset.mul_sum _ _ _).symm
      _ = (2 : ℝ) ^ (r - 1) * _ := by rw [hinner]
  have hs_range : ∀ s ∈ W, 1 ≤ s := fun s hs => by
    dsimp [W] at hs; unfold preExhaustionWindow at hs
    split_ifs at hs with hlt
    · omega
    · rw [Finset.mem_Icc] at hs; omega
  have hpart1 : ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s, ∑ y ∈ Finset.Icc 1 N,
      (driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s))) / ((y : ℝ) * logNorm N) ≤ 12 := by
    have hs_bd : ∀ s ∈ W, ∑ a ∈ canonicalDriftSlice s, ∑ y ∈ Finset.Icc 1 N,
        (driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s))) / ((y : ℝ) * logNorm N) ≤
        12 / (W.card : ℝ) := by
      intro s hsW
      have hs1 := hs_range s hsW
      let F := canonicalDriftSlice s
      let M := 3 * s + 1
      let law := syrTupleJointLaw s M
      have := neZero_three_pow s
      have ha_bd : ∀ a ∈ F, ∑ y ∈ Finset.Icc 1 N,
          (driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s))) / ((y : ℝ) * logNorm N) ≤
          (12 / (W.card : ℝ)) * syrSliceQ s F law a := by
        intro a haF
        have hstep := superOrlicz_drift_sum_le_avg_mod K s a hK hs1 haF
          (fun w => modularSliceDensity s a w)
          (fun _ => modularSliceDensity_nonneg s a _)
        have havg1 : (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), modularSliceDensity s a w ≤ 1 := by
          by_cases hq0 : syrSliceQ s F law a = 0
          · have hf0 : ∀ w, modularSliceDensity s a w = 0 := fun w => by
              unfold modularSliceDensity
              change (if syrSliceQ s F law a = 0 then 0 else _) = 0
              simp [hq0]
            simp [hf0]
          · have hf_eq : ∀ w : ZMod (3 ^ s),
                modularSliceDensity s a w = (3 : ℝ) ^ s * law a w / syrSliceQ s F law a := fun w => by
              unfold modularSliceDensity
              change (if syrSliceQ s F law a = 0 then 0 else (3 : ℝ) ^ s * law a w / syrSliceQ s F law a) = _
              simp [hq0]
            simp_rw [hf_eq, ← Finset.sum_div, ← Finset.mul_sum]
            change (1 / (3 : ℝ) ^ s) * ((3 : ℝ) ^ s * syrSliceQ s F law a / syrSliceQ s F law a) ≤ 1
            have h3s_ne : (3 : ℝ) ^ s ≠ 0 := by positivity
            rw [mul_div_assoc, div_self hq0, mul_one, one_div_mul_cancel h3s_ne]
        exact hstep.trans (mul_le_of_le_one_right (by
          have hp_nn : ∀ a' w, 0 ≤ law a' w := fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
          have hq_nn : 0 ≤ syrSliceQ s F law a := Finset.sum_nonneg fun _ _ => hp_nn a _
          positivity) havg1)
      have hmass_le1 : ∑ a ∈ F, syrSliceQ s F law a ≤ 1 :=
        (forward_markov_R_s_unifies_orlicz_bulk_and_cycle_atom.1 s M F).1
      calc ∑ a ∈ F, ∑ y ∈ Finset.Icc 1 N,
              (driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s))) / ((y : ℝ) * logNorm N)
          ≤ ∑ a ∈ F, (12 / (W.card : ℝ)) * syrSliceQ s F law a := Finset.sum_le_sum ha_bd
        _ = (12 / (W.card : ℝ)) * ∑ a ∈ F, syrSliceQ s F law a := (Finset.mul_sum _ _ _).symm
        _ ≤ 12 / (W.card : ℝ) := mul_le_of_le_one_right (by positivity) hmass_le1
    calc _ ≤ ∑ _s ∈ W, (12 / (W.card : ℝ)) := Finset.sum_le_sum hs_bd
      _ = (W.card : ℝ) * (12 / (W.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 12 := by field_simp [hW_pos.ne']
  have hpart2 : ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s, ∑ y ∈ Finset.Icc 1 N,
      (driftWeight K s a y * superOrliczPsi r (modularSliceDensity s a (y : ZMod (3 ^ s)))) /
        ((y : ℝ) * logNorm N) ≤ 12 * C_Orlicz_r := by
    have hs_bd : ∀ s ∈ W, ∑ a ∈ canonicalDriftSlice s, ∑ y ∈ Finset.Icc 1 N,
        (driftWeight K s a y * superOrliczPsi r (modularSliceDensity s a (y : ZMod (3 ^ s)))) /
          ((y : ℝ) * logNorm N) ≤ (12 / (W.card : ℝ)) * C_Orlicz_r := by
      intro s hsW
      have hs1 := hs_range s hsW
      let F := canonicalDriftSlice s
      let M := 3 * s + 1
      let law := syrTupleJointLaw s M
      have ha_bd : ∀ a ∈ F, ∑ y ∈ Finset.Icc 1 N,
          (driftWeight K s a y * superOrliczPsi r (modularSliceDensity s a (y : ZMod (3 ^ s)))) /
            ((y : ℝ) * logNorm N) ≤
          (12 / (W.card : ℝ)) * syrSliceQ s F law a *
            ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), superOrliczPsi r (modularSliceDensity s a w)) :=
        fun a haF => superOrlicz_drift_sum_le_avg_mod K s a hK hs1 haF
          (fun w => superOrliczPsi r (modularSliceDensity s a w))
          (fun w => by
            unfold superOrliczPsi
            have hf_nn : 0 ≤ modularSliceDensity s a w := modularSliceDensity_nonneg s a w
            exact mul_nonneg hf_nn (pow_nonneg (Real.log_nonneg (by linarith)) r))
      calc ∑ a ∈ F, ∑ y ∈ Finset.Icc 1 N,
              (driftWeight K s a y * superOrliczPsi r (modularSliceDensity s a (y : ZMod (3 ^ s)))) /
                ((y : ℝ) * logNorm N)
          ≤ ∑ a ∈ F, (12 / (W.card : ℝ)) * syrSliceQ s F law a *
              ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), superOrliczPsi r (modularSliceDensity s a w)) :=
            Finset.sum_le_sum ha_bd
        _ = (12 / (W.card : ℝ)) * ∑ a ∈ F, syrSliceQ s F law a *
              ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), superOrliczPsi r (modularSliceDensity s a w)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        _ ≤ (12 / (W.card : ℝ)) * C_Orlicz_r :=
            mul_le_mul_of_nonneg_left (hslice s hs1) (by positivity)
    calc _ ≤ ∑ _s ∈ W, (12 / (W.card : ℝ)) * C_Orlicz_r := Finset.sum_le_sum hs_bd
      _ = (W.card : ℝ) * ((12 / (W.card : ℝ)) * C_Orlicz_r) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 12 * C_Orlicz_r := by field_simp [hW_pos.ne']
  have hlog30_nn : 0 ≤ Real.log 30000 := Real.log_nonneg (by norm_num)
  calc syrGreenSuperOrliczMoment r K N A W
      ≤ (2 : ℝ) ^ (r - 1) * ((Real.log 30000) ^ r * 12 + 12 * C_Orlicz_r) :=
        hsplit_main.trans (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hpart1 (pow_nonneg hlog30_nn r)) hpart2)
          (by positivity))
    _ = C_Green_r := by dsimp [C_Green_r]; ring

/-! ## 3. Quantitative Super-Orlicz `O_r((log(1 + (√δ)⁻¹))^(-r))` Full Dyadic-Shell Transfer -/

private lemma syrGreenUITail_le_superOrlicz_div
    (r K N : ℕ) (hN : 1 ≤ N) (A W : Finset ℕ) (M : ℝ) (hM : 0 < M) :
    syrGreenUITail K N A W M ≤
      syrGreenSuperOrliczMoment r K N A W / (Real.log (1 + M)) ^ r := by
  have hlogM_pos : 0 < Real.log (1 + M) := Real.log_pos (by linarith)
  have hlogM_r_pos : 0 < (Real.log (1 + M)) ^ r := pow_pos hlogM_pos r
  have hlogN_pos : 0 < logNorm N := superOrlicz_logNorm_pos N hN
  rw [le_div_iff₀ hlogM_r_pos]
  unfold syrGreenUITail syrGreenSuperOrliczMoment
  rw [Finset.sum_mul]
  calc ∑ y ∈ (Finset.Icc 1 N).filter (fun y => M < syrGreenRN K N A W y),
          (syrGreenRN K N A W y / ((y : ℝ) * logNorm N)) * (Real.log (1 + M)) ^ r
      ≤ ∑ y ∈ (Finset.Icc 1 N).filter (fun y => M < syrGreenRN K N A W y),
          superOrliczPsi r (syrGreenRN K N A W y) / ((y : ℝ) * logNorm N) := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hy_mem := Finset.mem_filter.mp hy
        have hy1 : 1 ≤ y := (Finset.mem_Icc.mp hy_mem.1).1
        have hden_pos : 0 < (y : ℝ) * logNorm N := mul_pos (Nat.cast_pos.mpr hy1) hlogN_pos
        have hrn_gt : M < syrGreenRN K N A W y := hy_mem.2
        have hlog_le : Real.log (1 + M) ≤ Real.log (1 + syrGreenRN K N A W y) :=
          Real.log_le_log (by linarith) (by linarith)
        have hpow_le : (Real.log (1 + M)) ^ r ≤ (Real.log (1 + syrGreenRN K N A W y)) ^ r :=
          pow_le_pow_left₀ hlogM_pos.le hlog_le r
        have hnum : syrGreenRN K N A W y * (Real.log (1 + M)) ^ r ≤
            superOrliczPsi r (syrGreenRN K N A W y) := by
          unfold superOrliczPsi
          exact mul_le_mul_of_nonneg_left hpow_le (superOrlicz_rn_nonneg K N A W y)
        calc (syrGreenRN K N A W y / ((y : ℝ) * logNorm N)) * (Real.log (1 + M)) ^ r
            = (syrGreenRN K N A W y * (Real.log (1 + M)) ^ r) / ((y : ℝ) * logNorm N) := by ring
          _ ≤ superOrliczPsi r (syrGreenRN K N A W y) / ((y : ℝ) * logNorm N) :=
              div_le_div_of_nonneg_right hnum hden_pos.le
    _ ≤ ∑ y ∈ Finset.Icc 1 N, superOrliczPsi r (syrGreenRN K N A W y) / ((y : ℝ) * logNorm N) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ => ?_
        have hnn := superOrlicz_rn_nonneg K N A W y
        have hpsi_nn : 0 ≤ superOrliczPsi r (syrGreenRN K N A W y) := by
          unfold superOrliczPsi
          exact mul_nonneg hnn (pow_nonneg (Real.log_nonneg (by linarith)) r)
        exact div_nonneg hpsi_nn (by positivity)

/-- **Principal Declaration 8 (`quantitative_super_orlicz_full_dyadic_shell_transfer_bound`):**
    Under `AllLevelTwistedFourierDecay` alone, for every `r : ℕ` (`1 ≤ r`) there exists
    `C_Green_r > 0` such that for every monotone `g` (and lifted via `monoNatEnvelope` to every
    arbitrary `f : ℕ → ℝ`) satisfying `logDensityAt (collatzExceptionalSet f) (2^(K-a+1)-1) ≤ δ`
    for `a < v` (`2000 + v ≤ K`),
    `dyadicShellDensity (collatzExceptionalSet f) K ≤ 2 * (K^2 / 2^((K-v)/2000) + C_Green_r / (log(1 + (√δ)⁻¹))^r + √δ) + 2 / 2^v`. -/
theorem quantitative_super_orlicz_full_dyadic_shell_transfer_bound
    (hdec_all : AllLevelTwistedFourierDecay) (r : ℕ) (hr : 1 ≤ r) :
    ∃ C_Green_r : ℝ, 0 < C_Green_r ∧
      (∀ (g : ℕ → ℝ), Monotone g → ∀ (K v : ℕ), 1 ≤ v → 2000 + v ≤ K →
        ∀ (δ : ℝ), 0 < δ →
          (∀ a < v, logDensityAt (collatzExceptionalSet g) (2 ^ (K - a + 1) - 1) ≤ δ) →
          dyadicShellDensity (collatzExceptionalSet g) K ≤
            2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
              C_Green_r / (Real.log (1 + (Real.sqrt δ)⁻¹)) ^ r + Real.sqrt δ) +
              2 / (2 : ℝ) ^ v) ∧
      (∀ (f : ℕ → ℝ) (K v : ℕ), 1 ≤ v → 2000 + v ≤ K →
        ∀ (δ : ℝ), 0 < δ →
          (∀ a < v,
            logDensityAt (collatzExceptionalSet (monoNatEnvelope f)) (2 ^ (K - a + 1) - 1) ≤ δ) →
          dyadicShellDensity (collatzExceptionalSet f) K ≤
            2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
              C_Green_r / (Real.log (1 + (Real.sqrt δ)⁻¹)) ^ r + Real.sqrt δ) +
              2 / (2 : ℝ) ^ v) := by
  obtain ⟨C_Green_r, hCg_pos, hCg⟩ := green_super_orlicz_uniform_bound hdec_all r hr
  have hodd_bd : ∀ (g : ℕ → ℝ), Monotone g → ∀ (K : ℕ), 2000 ≤ K → ∀ (δ : ℝ), 0 < δ →
      logDensityAt (collatzExceptionalSet g) (2 ^ (K + 1) - 1) ≤ δ →
      (((oddDyadicShell (K + 1)).filter (· ∈ collatzExceptionalSet g)).card : ℝ) / (2 : ℝ) ^ K ≤
        (K : ℝ) ^ 2 / (2 : ℝ) ^ (K / 2000) +
          (C_Green_r / (Real.log (1 + (Real.sqrt δ)⁻¹)) ^ r + Real.sqrt δ) := by
    intro g hg K hK δ hδ hlog_le
    obtain ⟨hW_ne, hA_sub, hA_noninc⟩ := preExhaustion_goodSeeds_invariants K (by omega)
    let M : ℝ := (Real.sqrt δ)⁻¹
    have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
    have hM_pos : 0 < M := inv_pos.mpr hsqrt_pos
    have htaub := (green_uniform_integrability_upgrades_log_density_to_nat_density_one g hg).1
      K (preExhaustionGoodSeeds K) (preExhaustionWindow K) M (by omega) hW_ne hA_sub hA_noninc hM_pos
    have hM_log : M * logDensityAt (collatzExceptionalSet g) (2 ^ (K + 1) - 1) ≤ Real.sqrt δ := by
      have hM_mul : M * δ = Real.sqrt δ := by
        dsimp [M]
        calc (Real.sqrt δ)⁻¹ * δ = (Real.sqrt δ)⁻¹ * (Real.sqrt δ * Real.sqrt δ) := by
              rw [Real.mul_self_sqrt hδ.le]
          _ = Real.sqrt δ := by field_simp [hsqrt_pos.ne']
      exact (mul_le_mul_of_nonneg_left hlog_le hM_pos.le).trans_eq hM_mul
    have hN1 : 1 ≤ 2 ^ (K + 1) - 1 := by
      have h2K : 2 ≤ 2 ^ (K + 1) := by
        simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 1 ≤ K + 1 by omega)
      omega
    have hlogM_pos : 0 < Real.log (1 + (Real.sqrt δ)⁻¹) := Real.log_pos (by linarith)
    have hui_le : syrGreenUITail K (2 ^ (K + 1) - 1)
        (preExhaustionGoodSeeds K) (preExhaustionWindow K) M ≤
        C_Green_r / (Real.log (1 + (Real.sqrt δ)⁻¹)) ^ r := by
      have ht := syrGreenUITail_le_superOrlicz_div r K (2 ^ (K + 1) - 1) hN1
        (preExhaustionGoodSeeds K) (preExhaustionWindow K) M hM_pos
      exact ht.trans (div_le_div_of_nonneg_right (hCg K hK) (pow_nonneg hlogM_pos.le r))
    have hrem := preExhaustion_shell_remainder_exp_bound K hK
    linarith
  have hmono_bd : ∀ (g : ℕ → ℝ), Monotone g → ∀ (K v : ℕ), 1 ≤ v → 2000 + v ≤ K →
      ∀ (δ : ℝ), 0 < δ →
        (∀ a < v, logDensityAt (collatzExceptionalSet g) (2 ^ (K - a + 1) - 1) ≤ δ) →
        dyadicShellDensity (collatzExceptionalSet g) K ≤
          2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
            C_Green_r / (Real.log (1 + (Real.sqrt δ)⁻¹)) ^ r + Real.sqrt δ) +
            2 / (2 : ℝ) ^ v := by
    intro g hg K v hv1 hKv δ hδ hlog_all
    have hlogM_pos : 0 < Real.log (1 + (Real.sqrt δ)⁻¹) := Real.log_pos (by linarith [inv_pos.mpr (Real.sqrt_pos.mpr hδ)])
    have hR_nn : 0 ≤ C_Green_r / (Real.log (1 + (Real.sqrt δ)⁻¹)) ^ r + Real.sqrt δ := by positivity
    simpa [add_assoc] using odd_shell_transfer_to_full_dyadic_shell g hg K v hv1 hKv
      (C_Green_r / (Real.log (1 + (Real.sqrt δ)⁻¹)) ^ r + Real.sqrt δ) hR_nn
      (fun a ha => by
        simpa [add_assoc] using hodd_bd g hg (K - a) (by omega) δ hδ (hlog_all a ha))
  refine ⟨C_Green_r, hCg_pos, hmono_bd, fun f K v hv1 hKv δ hδ hlog_all => ?_⟩
  obtain ⟨hmono_env, hsub_env, _⟩ := monoNatEnvelope_monotone_and_exceptional_subset f
  have hsub_shell : dyadicShellDensity (collatzExceptionalSet f) K ≤
      dyadicShellDensity (collatzExceptionalSet (monoNatEnvelope f)) K := by
    unfold dyadicShellDensity dyadicShell
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Finset.card_le_card fun x hx => by
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hsub_env hx.2⟩
  exact hsub_shell.trans (hmono_bd (monoNatEnvelope f) hmono_env K v hv1 hKv δ hδ hlog_all)

end
end PostTaoBridge.SuperOrliczNaturalDensity

/- APAF Bioinformatics | SuperOrliczNaturalDensity.lean | Approved | 2026-12-09 -/
