/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib
import PostTaoBridge.TwistedDifferenceLpEnvelope
import PostTaoBridge.NegBinGaussianWindow
import PostTaoBridge.GreenLpPolynomialBridge
import PostTaoBridge.OrliczGreenTauberianBridge

/-!
# Track A4: Sharp Critical `L^p` (`p ∈ (1, 2)`) Unconditional Polynomial Natural-Density Transfer

Closes the Track A4 sharp critical subcritical-IFS range `p ∈ (1, 2)` (transfer exponent
`1 - 1 / p` arbitrarily close to `1 / 2`) using `AllLevelTwistedFourierDecay` alone (zero new
hypotheses or axioms):
1. `narrow_slice_uniform_lp_and_tail_bounds`: combines `stationary_lp_uniform_bound_of_twisted_fourier`,
   `twisted_slice_diff_lp_envelope_decay`, and `negBin_narrow_window_lower_and_tail_bounds` to
   establish uniform `L^p` slice density boundedness (`≤ C_narrow`) across `a ∈ narrowDriftSlice η s`
   plus polynomial NegBin tail decay `C_nb * s^(-(η / 32))` on the complement.
2. `syrGreenUITail_split_bound` & `preOrlicz_syrGreenRN_split_bounds`: splits `preOrlicz_syrGreenRN_le_drift_sum`
   into `L^p`-controlled `G_core` (`a ∈ narrowDriftSlice η s`) and `L^1`-controlled `G_tail`.
3. **`unconditional_critical_lp_full_dyadic_shell_transfer_bound`**: explicit finite-shell polynomial
   transfer bound `O(δ^(1 - 1/p))` + `O((K - v)^(-γ))` for every `p ∈ (1, 2)` (both monotone `g`
   and arbitrary `f` via `monoNatEnvelope f`).
4. **`unconditional_critical_lp_asymptotic_shell_density_bound`**: asymptotic `∀ᶠ K` dyadic-shell
   bound `2 * C_p * δ^(1 - 1/p) + ε` for every `p ∈ (1, 2)`.
-/

namespace PostTaoBridge.SharpCriticalLpTransfer

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SyracuseKLRegularity
open PostTaoBridge.SyracuseMutualInfoCriteria
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.SubcriticalLpGreenTauberianBridge
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.TwistedMultiscaleL1Decay
open PostTaoBridge.SliceLpRatioCancellation
open PostTaoBridge.PreExhaustionCosetDriftWeight
open PostTaoBridge.PreExhaustionOrliczShellBridge
open PostTaoBridge.OrliczGreenTauberianBridge
open PostTaoBridge.QuantitativeOrliczNaturalDensity
open PostTaoBridge.GreenLpPolynomialBridge
open PostTaoBridge.UnifiedSyracuseFrontierBridge
open PostTaoBridge.UnconditionalPolynomialNaturalDensity
open PostTaoBridge.TwistedMultiscaleDiffL1
open PostTaoBridge.TwistedDifferenceLpEnvelope
open PostTaoBridge.NegBinGaussianWindow

noncomputable section

/-! ## 1. Uniform Narrow-Window Slice `L^p` Bound & Complement Tail -/

theorem narrow_slice_uniform_lp_and_tail_of_bounds
    (p : ℝ) (hp1 : 1 < p) (hp2 : p < 2)
    (C_stat : ℝ) (hCs_pos : 0 < C_stat)
    (h_stat : ∀ s : ℕ, 1 ≤ s →
      (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), ((3 : ℝ) ^ s * stationarySyracuseMeasure s w) ^ p ≤ C_stat)
    (C_env : ℝ) (hCe_pos : 0 < C_env)
    (h_env : let η : ℝ := (2 - p) / (4 * p ^ 2); ∀ s : ℕ, 16 ≤ s →
      ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), ((3 : ℝ) ^ s * syrSliceDiffEnvelope s w) ^ p) ^ (1 / p) ≤
        C_env * (s : ℝ) ^ (-(1 / 2 : ℝ) - η)) :
    let η : ℝ := (2 - p) / (4 * p ^ 2)
    let C_narrow : ℝ := (C_stat ^ (1 / p) + 30 * C_env) ^ p
    ∃ s₀ : ℕ, 256 ≤ s₀ ∧ ∃ C_nb : ℝ, 0 < C_nb ∧
      ∀ s : ℕ, s₀ ≤ s →
        (∀ a ∈ narrowDriftSlice η s,
          (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (modularSliceDensity s a w) ^ p ≤ C_narrow) ∧
        (∑ a ∈ canonicalDriftSlice s \ narrowDriftSlice η s,
          syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a ≤
            C_nb * (s : ℝ) ^ (-(η / 32))) := by
  intro η C_narrow
  have hη0 : 0 < η := div_pos (by linarith) (by positivity)
  have hη14 : η < 1 / 4 := by
    dsimp [η]; rw [div_lt_iff₀ (by positivity)]
    have hp2_gt1 : 1 < p ^ 2 := by nlinarith
    nlinarith
  obtain ⟨s₀, hs0_256, C_nb, hCnb_pos, h_nb⟩ :=
    negBin_narrow_window_lower_and_tail_bounds η hη0 hη14
  let C_norm : ℝ := C_stat ^ (1 / p) + 30 * C_env
  have hCnorm_pos : 0 < C_norm := by positivity
  refine ⟨s₀, hs0_256, C_nb, hCnb_pos, fun s hs => ?_⟩
  obtain ⟨hq_lo, htail⟩ := h_nb s hs
  refine ⟨fun a ha => ?_, htail⟩
  have := neZero_three_pow s
  have hs16 : 16 ≤ s := by omega
  have hs1 : 1 ≤ s := by omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  have hp_pos : 0 < p := by linarith
  have hp_ge1 : 1 ≤ p := hp1.le
  have h3s_pos : (0 : ℝ) < (3 : ℝ) ^ s := by positivity
  let F := canonicalDriftSlice s
  let law := syrTupleJointLaw s (3 * s + 1)
  have haF : a ∈ F := (Finset.mem_filter.mp ha).1
  have hq_lb := hq_lo a ha
  have hq_pos : 0 < syrSliceQ s F law a := lt_of_lt_of_le (by positivity) hq_lb
  let u : ZMod (3 ^ s) → ℝ := fun w => (3 : ℝ) ^ s * stationarySyracuseMeasure s w
  let v : ZMod (3 ^ s) → ℝ := fun w => ((3 : ℝ) ^ s * syrSliceDiffEnvelope s w) / syrSliceQ s F law a
  have hu_nn : ∀ w, 0 ≤ u w := fun w => mul_nonneg h3s_pos.le ((stationarySyracuseMeasure_prob s).1 w)
  have hv_nn : ∀ w, 0 ≤ v w := fun w => by
    dsimp [v]; refine div_nonneg (mul_nonneg h3s_pos.le ?_) hq_pos.le
    unfold syrSliceDiffEnvelope; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hf_nn : ∀ w, 0 ≤ modularSliceDensity s a w := fun w => by
    unfold modularSliceDensity; dsimp; split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg h3s_pos.le (Finset.sum_nonneg fun _ _ => by positivity)) hq_pos.le
  have hpt_le : ∀ w : ZMod (3 ^ s), modularSliceDensity s a w ≤ u w + v w := fun w => by
    have hdiff := (abs_le.mp (syrSliceDiff_le_envelope s a haF w)).2
    have hlaw_le : law a w ≤ syrSliceQ s F law a * stationarySyracuseMeasure s w + syrSliceDiffEnvelope s w := by
      linarith
    have hdens : modularSliceDensity s a w = (3 : ℝ) ^ s * law a w / syrSliceQ s F law a := by
      have hq_ne : syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a ≠ 0 :=
        hq_pos.ne'
      unfold modularSliceDensity; dsimp; simp [hq_ne]; rfl
    rw [hdens]
    calc (3 : ℝ) ^ s * law a w / syrSliceQ s F law a
        ≤ (3 : ℝ) ^ s * (syrSliceQ s F law a * stationarySyracuseMeasure s w +
            syrSliceDiffEnvelope s w) / syrSliceQ s F law a :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlaw_le h3s_pos.le) hq_pos.le
      _ = u w + v w := by dsimp [u, v]; field_simp [hq_pos.ne']
  have hsum_pow : ∑ w : ZMod (3 ^ s), (modularSliceDensity s a w) ^ p ≤
      ∑ w : ZMod (3 ^ s), (u w + v w) ^ p :=
    Finset.sum_le_sum fun w _ => Real.rpow_le_rpow (hf_nn w) (hpt_le w) hp_pos.le
  have hmink := finset_lp_minkowski_add (Finset.univ : Finset (ZMod (3 ^ s))) u v p hp_ge1
    (fun w _ => hu_nn w) (fun w _ => hv_nn w)
  have hscale : ∀ (g : ZMod (3 ^ s) → ℝ), (∀ w, 0 ≤ g w) →
      ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (g w) ^ p) ^ (1 / p) =
        (1 / (3 : ℝ) ^ s) ^ (1 / p) * (∑ w : ZMod (3 ^ s), (g w) ^ p) ^ (1 / p) := fun g hg =>
    Real.mul_rpow (by positivity) (Finset.sum_nonneg fun w _ => Real.rpow_nonneg (hg w) p)
  have hnorm_le : ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (modularSliceDensity s a w) ^ p) ^ (1 / p) ≤
      ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (u w) ^ p) ^ (1 / p) +
        ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (v w) ^ p) ^ (1 / p) := by
    have h1 := (Real.rpow_le_rpow (Finset.sum_nonneg fun w _ => Real.rpow_nonneg (hf_nn w) p)
      hsum_pow (by positivity : 0 ≤ 1 / p)).trans hmink
    rw [hscale _ hf_nn, hscale u hu_nn, hscale v hv_nn, ← mul_add]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hu_bd : ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (u w) ^ p) ^ (1 / p) ≤ C_stat ^ (1 / p) :=
    Real.rpow_le_rpow (mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ =>
      Real.rpow_nonneg (hu_nn w) p)) (h_stat s hs1) (by positivity)
  have hv_pull : ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (v w) ^ p) ^ (1 / p) =
      (1 / syrSliceQ s F law a) *
        ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), ((3 : ℝ) ^ s * syrSliceDiffEnvelope s w) ^ p) ^ (1 / p) := by
    have hrew : ∑ w : ZMod (3 ^ s), (v w) ^ p = (1 / syrSliceQ s F law a) ^ p *
        ∑ w : ZMod (3 ^ s), ((3 : ℝ) ^ s * syrSliceDiffEnvelope s w) ^ p := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
      have h0 : 0 ≤ (3 : ℝ) ^ s * syrSliceDiffEnvelope s w := by
        refine mul_nonneg h3s_pos.le ?_; unfold syrSliceDiffEnvelope
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      rw [← Real.mul_rpow (by positivity) h0]; dsimp [v]; congr 1; ring
    rw [hrew, mul_left_comm, Real.mul_rpow (by positivity) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun w _ => Real.rpow_nonneg (mul_nonneg h3s_pos.le (by
          unfold syrSliceDiffEnvelope
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _))) p)),
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hinv_q : 1 / syrSliceQ s F law a ≤ 30 * (s : ℝ) ^ (1 / 2 + (3 / 4 : ℝ) * η) := by
    calc 1 / syrSliceQ s F law a
        ≤ 1 / ((1 / 30 : ℝ) * (s : ℝ) ^ (-(1 / 2 : ℝ) - (3 / 4 : ℝ) * η)) :=
          one_div_le_one_div_of_le (by positivity) hq_lb
      _ = 30 * (s : ℝ) ^ (1 / 2 + (3 / 4 : ℝ) * η) := by
          rw [show (-(1 / 2 : ℝ) - (3 / 4 : ℝ) * η) = -(1 / 2 + (3 / 4 : ℝ) * η) by ring,
            Real.rpow_neg hs_pos.le]
          field_simp [(Real.rpow_pos_of_pos hs_pos _).ne']
  have hs_cancel : 30 * (s : ℝ) ^ (1 / 2 + (3 / 4 : ℝ) * η) *
      (C_env * (s : ℝ) ^ (-(1 / 2 : ℝ) - η)) ≤ 30 * C_env := by
    have hradd : (s : ℝ) ^ (1 / 2 + (3 / 4 : ℝ) * η) * (s : ℝ) ^ (-(1 / 2 : ℝ) - η) =
        (s : ℝ) ^ (-((1 / 4 : ℝ) * η)) := by
      rw [← Real.rpow_add hs_pos]; congr 2; ring
    have hrle1 : (s : ℝ) ^ (-((1 / 4 : ℝ) * η)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hs_ge1 (by linarith)
    calc 30 * (s : ℝ) ^ (1 / 2 + (3 / 4 : ℝ) * η) * (C_env * (s : ℝ) ^ (-(1 / 2 : ℝ) - η))
        = 30 * C_env * ((s : ℝ) ^ (1 / 2 + (3 / 4 : ℝ) * η) * (s : ℝ) ^ (-(1 / 2 : ℝ) - η)) := by ring
      _ = 30 * C_env * (s : ℝ) ^ (-((1 / 4 : ℝ) * η)) := by rw [hradd]
      _ ≤ 30 * C_env * 1 := mul_le_mul_of_nonneg_left hrle1 (by positivity)
      _ = 30 * C_env := by ring
  have hv_bd : ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (v w) ^ p) ^ (1 / p) ≤ 30 * C_env := by
    rw [hv_pull]
    have h3env_nn : ∀ w : ZMod (3 ^ s), 0 ≤ (3 : ℝ) ^ s * syrSliceDiffEnvelope s w := fun w => by
      refine mul_nonneg h3s_pos.le ?_; unfold syrSliceDiffEnvelope
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    calc (1 / syrSliceQ s F law a) *
          ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), ((3 : ℝ) ^ s * syrSliceDiffEnvelope s w) ^ p) ^ (1 / p)
        ≤ (30 * (s : ℝ) ^ (1 / 2 + (3 / 4 : ℝ) * η)) * (C_env * (s : ℝ) ^ (-(1 / 2 : ℝ) - η)) :=
          mul_le_mul hinv_q (h_env s hs16) (Real.rpow_nonneg (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun w _ => Real.rpow_nonneg (h3env_nn w) p)) _) (by positivity)
      _ ≤ 30 * C_env := hs_cancel
  have hnorm_tot : ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (modularSliceDensity s a w) ^ p) ^ (1 / p) ≤
      C_norm := hnorm_le.trans (add_le_add hu_bd hv_bd)
  have havg_nn : 0 ≤ (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (modularSliceDensity s a w) ^ p :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => Real.rpow_nonneg (hf_nn w) p)
  have hfin := Real.rpow_le_rpow (Real.rpow_nonneg havg_nn _) hnorm_tot hp_pos.le
  rwa [← Real.rpow_mul havg_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hfin

theorem narrow_slice_uniform_lp_and_tail_bounds
    (hdec_all : AllLevelTwistedFourierDecay)
    (p : ℝ) (hp1 : 1 < p) (hp2 : p < 2) :
    let η : ℝ := (2 - p) / (4 * p ^ 2)
    ∃ s₀ : ℕ, 256 ≤ s₀ ∧ ∃ C_narrow : ℝ, 0 < C_narrow ∧ ∃ C_nb : ℝ, 0 < C_nb ∧
      ∀ s : ℕ, s₀ ≤ s →
        (∀ a ∈ narrowDriftSlice η s,
          (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (modularSliceDensity s a w) ^ p ≤ C_narrow) ∧
        (∑ a ∈ canonicalDriftSlice s \ narrowDriftSlice η s,
          syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a ≤
            C_nb * (s : ℝ) ^ (-(η / 32))) := by
  intro η
  obtain ⟨C_stat, hCs_pos, h_stat⟩ :=
    stationary_lp_uniform_bound_of_twisted_fourier hdec_all p hp1 hp2
  obtain ⟨C_env, hCe_pos, h_env⟩ :=
    twisted_slice_diff_lp_envelope_decay hdec_all p hp1 hp2
  obtain ⟨s₀, hs0_256, C_nb, hCnb_pos, h_res⟩ :=
    narrow_slice_uniform_lp_and_tail_of_bounds p hp1 hp2 C_stat hCs_pos h_stat C_env hCe_pos h_env
  exact ⟨s₀, hs0_256, (C_stat ^ (1 / p) + 30 * C_env) ^ p, by positivity, C_nb, hCnb_pos, h_res⟩

/-! ## 2. Split-Green UI Tail Bound (`G_core` in `L^p`, `G_tail` in `L^1`) -/

private lemma syrGreenUITail_split_pt {g a b M p : ℝ} (_hg : 0 ≤ g) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hle : g ≤ a + b) (hM : 0 < M) (hp : 1 < p) :
    (if M < g then g else 0) ≤ ((2 : ℝ) ^ p / M ^ (p - 1)) * a ^ p + 2 * b := by
  split_ifs with hMg
  · by_cases hab : a ≤ b
    · have h2b : g ≤ 2 * b := by linarith
      exact h2b.trans (le_add_of_nonneg_left (by positivity))
    · have hba : b < a := lt_of_not_ge hab
      have ha_pos : 0 < a := lt_of_le_of_lt hb hba
      have hM_lt_2a : M < 2 * a := by linarith
      have hratio : 1 ≤ 2 * a / M := (one_le_div hM).mpr hM_lt_2a.le
      have hpow1 : 1 ≤ (2 * a / M) ^ (p - 1) :=
        Real.one_le_rpow hratio (sub_nonneg.mpr hp.le)
      have hp_eq : (2 * a) * (2 * a / M) ^ (p - 1) = ((2 : ℝ) ^ p / M ^ (p - 1)) * a ^ p := by
        rw [Real.div_rpow (by positivity) hM.le, Real.mul_rpow (by norm_num) ha_pos.le]
        have h2 : (2 : ℝ) * (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p := by
          conv_lhs => lhs; rw [← Real.rpow_one (2 : ℝ)]
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        have ha_p : a * a ^ (p - 1) = a ^ p := by
          conv_lhs => lhs; rw [← Real.rpow_one a]
          rw [← Real.rpow_add ha_pos]; congr 1; ring
        calc (2 * a) * ((2 : ℝ) ^ (p - 1) * a ^ (p - 1) / M ^ (p - 1))
            = (2 * (2 : ℝ) ^ (p - 1)) * (a * a ^ (p - 1)) / M ^ (p - 1) := by ring
          _ = ((2 : ℝ) ^ p / M ^ (p - 1)) * a ^ p := by rw [h2, ha_p]; ring
      have hcore : g ≤ ((2 : ℝ) ^ p / M ^ (p - 1)) * a ^ p := by
        calc g ≤ 2 * a := by linarith
          _ = (2 * a) * 1 := (mul_one _).symm
          _ ≤ (2 * a) * (2 * a / M) ^ (p - 1) := mul_le_mul_of_nonneg_left hpow1 (by positivity)
          _ = ((2 : ℝ) ^ p / M ^ (p - 1)) * a ^ p := hp_eq
      exact hcore.trans (le_add_of_nonneg_right (by positivity))
  · positivity

private lemma modularSliceDensity_avg_le_one (s a : ℕ) :
    letI := neZero_three_pow s
    (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), modularSliceDensity s a w ≤ 1 := by
  have := neZero_three_pow s
  let F := canonicalDriftSlice s
  let law := syrTupleJointLaw s (3 * s + 1)
  unfold modularSliceDensity; dsimp
  by_cases hq0 : syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a = 0
  · simp [hq0]
  · simp only [hq0, ↓reduceIte]
    have hq0' : syrSliceQ s F law a ≠ 0 := hq0
    have hsum : ∑ w : ZMod (3 ^ s), (3 : ℝ) ^ s * law a w / syrSliceQ s F law a =
        (3 : ℝ) ^ s * (∑ w : ZMod (3 ^ s), law a w) / syrSliceQ s F law a := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
    have hq_eq : ∑ w : ZMod (3 ^ s), law a w = syrSliceQ s F law a := rfl
    rw [hsum, hq_eq]
    field_simp [hq0, show (3 : ℝ) ^ s ≠ 0 by positivity]
    exact le_rfl

private lemma syrSliceQ_canonical_sum_le_one (s : ℕ) :
    ∑ a ∈ canonicalDriftSlice s,
      syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a ≤ 1 := by
  let F := canonicalDriftSlice s
  let M := 3 * s + 1
  have hFM : F ⊆ Finset.range (M + 1) := (Finset.filter_subset _ _).trans (Finset.range_mono (Nat.le_succ M))
  rw [trk31_slice_mass_eq_geomReal s M F hFM]
  exact geomRealTupleExpect_le_const s 1 (by norm_num) _ fun _ _ _ => by split_ifs <;> norm_num

lemma preOrlicz_syrGreenRN_split_tail_bound
    (p η C_narrow C_nb : ℝ) (s₀ K : ℕ) (hp1 : 1 < p) (hη0 : 0 < η)
    (hCn : 0 < C_narrow) (hCnb : 0 < C_nb) (hK : 2000 ≤ K) (hKs0 : 10 * s₀ ≤ K)
    (hcore_lp : ∀ s : ℕ, s₀ ≤ s → ∀ a ∈ narrowDriftSlice η s,
      (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (modularSliceDensity s a w) ^ p ≤ C_narrow)
    (htail_nb : ∀ s : ℕ, s₀ ≤ s →
      ∑ a ∈ canonicalDriftSlice s \ narrowDriftSlice η s,
        syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a ≤
          C_nb * (s : ℝ) ^ (-(η / 32)))
    (M : ℝ) (hM : 0 < M) :
    let N := 2 ^ (K + 1) - 1
    let A := preExhaustionGoodSeeds K
    let W := preExhaustionWindow K
    syrGreenUITail K N A W M ≤
      ((2 : ℝ) ^ p / M ^ (p - 1)) * (12 * (30000 : ℝ) ^ (p - 1) * C_narrow) +
        24 * C_nb * (20 : ℝ) ^ (η / 32) * (K : ℝ) ^ (-(η / 32)) := by
  intro N A W
  have hK_not : ¬ K < 2000 := by omega
  have hN1 : 1 ≤ N := by
    have : 2 ≤ 2 ^ (K + 1) := Nat.le_self_pow (by omega) 2
    dsimp [N]; omega
  have hLN_pos : 0 < logNorm N := by
    unfold logNorm
    have h1 : 1 ∈ Finset.Ico 1 (N + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have := Finset.single_le_sum (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) (fun _ _ => by positivity) h1
    linarith
  obtain ⟨hW_ne, _, _⟩ := preExhaustion_goodSeeds_invariants K (by omega)
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW_ne)
  let G_core : ℕ → ℝ := fun y => ∑ s ∈ W, ∑ a ∈ narrowDriftSlice η s,
    driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s))
  let G_tail : ℕ → ℝ := fun y => ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s \ narrowDriftSlice η s,
    driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s))
  have hdw_nn : ∀ s a y, 0 ≤ driftWeight K s a y := fun s a y => by
    unfold driftWeight; split_ifs
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    · exact le_rfl
  have hms_nn : ∀ s a (w : ZMod (3 ^ s)), 0 ≤ modularSliceDensity s a w := fun s a w => by
    unfold modularSliceDensity; dsimp; split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
  have hsplit_rn : ∀ y ∈ Finset.Icc 1 N, syrGreenRN K N A W y ≤ G_core y + G_tail y := fun y hy => by
    have hy1 : 1 ≤ y := (Finset.mem_Icc.mp hy).1
    have hg := preOrlicz_syrGreenRN_le_drift_sum hK hy1
    have hrow : ∀ s ∈ W,
        ∑ a ∈ canonicalDriftSlice s, driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s)) =
          (∑ a ∈ narrowDriftSlice η s,
            driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s))) +
          ∑ a ∈ canonicalDriftSlice s \ narrowDriftSlice η s,
            driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s)) := fun s _ =>
      (Finset.sum_sdiff (Finset.filter_subset _ _)).symm.trans (add_comm _ _)
    have hrow_sum :
        (∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
          driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s))) =
          G_core y + G_tail y := by
      rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
    exact hg.trans_eq hrow_sum
  have hui_split : syrGreenUITail K N A W M ≤
      ((2 : ℝ) ^ p / M ^ (p - 1)) * (∑ y ∈ Finset.Icc 1 N, (G_core y) ^ p / ((y : ℝ) * logNorm N)) +
        2 * ∑ y ∈ Finset.Icc 1 N, G_tail y / ((y : ℝ) * logNorm N) := by
    have hpt : ∀ y ∈ Finset.Icc 1 N,
        (if M < syrGreenRN K N A W y then syrGreenRN K N A W y / ((y : ℝ) * logNorm N) else 0) ≤
          ((2 : ℝ) ^ p / M ^ (p - 1)) * ((G_core y) ^ p / ((y : ℝ) * logNorm N)) +
            2 * (G_tail y / ((y : ℝ) * logNorm N)) := fun y hy => by
      have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hy).1
      have hden_pos : 0 < (y : ℝ) * logNorm N := mul_pos hy_pos hLN_pos
      have hrn_nn : 0 ≤ syrGreenRN K N A W y := by unfold syrGreenRN; split_ifs <;> positivity
      have hgc_nn : 0 ≤ G_core y := Finset.sum_nonneg fun s _ =>
        Finset.sum_nonneg fun a _ => mul_nonneg (hdw_nn s a y) (hms_nn s a _)
      have hgt_nn : 0 ≤ G_tail y := Finset.sum_nonneg fun s _ =>
        Finset.sum_nonneg fun a _ => mul_nonneg (hdw_nn s a y) (hms_nn s a _)
      have hs := syrGreenUITail_split_pt hrn_nn hgc_nn hgt_nn (hsplit_rn y hy) hM hp1
      have hdiv := div_le_div_of_nonneg_right hs hden_pos.le
      have hite_div : (if M < syrGreenRN K N A W y then syrGreenRN K N A W y else 0) / ((y : ℝ) * logNorm N) =
          if M < syrGreenRN K N A W y then syrGreenRN K N A W y / ((y : ℝ) * logNorm N) else 0 := by
        split_ifs <;> simp
      rw [hite_div] at hdiv
      refine hdiv.trans_eq ?_; ring
    unfold syrGreenUITail
    rw [Finset.sum_filter]
    calc ∑ y ∈ Finset.Icc 1 N, (if M < syrGreenRN K N A W y then syrGreenRN K N A W y / ((y : ℝ) * logNorm N) else 0)
        ≤ ∑ y ∈ Finset.Icc 1 N, (((2 : ℝ) ^ p / M ^ (p - 1)) * ((G_core y) ^ p / ((y : ℝ) * logNorm N)) +
            2 * (G_tail y / ((y : ℝ) * logNorm N))) := Finset.sum_le_sum hpt
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hharm : ∀ s ∈ W, ∀ (a : ℕ) (g : ZMod (3 ^ s) → ℝ), (∀ w, 0 ≤ g w) →
      ∑ y ∈ Finset.Icc 1 N, (driftWeight K s a y * g (y : ZMod (3 ^ s))) / ((y : ℝ) * logNorm N) ≤
        (12 / (W.card : ℝ)) * syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a *
          ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), g w) := by
    intro s _ a g hg
    have := neZero_three_pow s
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
        unfold driftWeight; split_ifs with hbin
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
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y hy => ?_; rw [(Finset.mem_filter.mp hy).2.2]
      rw [hconst, mul_comm (3 / (3 : ℝ) ^ s) (g w)]
      exact mul_le_mul_of_nonneg_left (preOrlicz_mod_three_pow_harmonic_le K s a N w) (hg w)
    have hq_nn : 0 ≤ syrSliceQ s F law a :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    calc (4 / (W.card : ℝ)) * syrSliceQ s F law a *
          ∑ y ∈ (Finset.Icc 1 N).filter (inHarmonicBin K s a), g (y : ZMod (3 ^ s)) * (1 / (y : ℝ))
        ≤ (4 / (W.card : ℝ)) * syrSliceQ s F law a * ((3 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), g w) :=
          mul_le_mul_of_nonneg_left hw_sum (by positivity)
      _ = (12 / (W.card : ℝ)) * syrSliceQ s F law a * ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), g w) := by ring
  have hcore_bd : ∑ y ∈ Finset.Icc 1 N, (G_core y) ^ p / ((y : ℝ) * logNorm N) ≤
      12 * (30000 : ℝ) ^ (p - 1) * C_narrow := by
    have hpt_y : ∀ y ∈ Finset.Icc 1 N, (G_core y) ^ p ≤
        (30000 : ℝ) ^ (p - 1) * ∑ s ∈ W, ∑ a ∈ narrowDriftSlice η s,
          driftWeight K s a y * (modularSliceDensity s a (y : ZMod (3 ^ s))) ^ p := fun y _ => by
      let idx := W.sigma (narrowDriftSlice η)
      have hω_sum : ∑ p_sa ∈ idx, driftWeight K p_sa.1 p_sa.2 y ≤ 30000 := by
        rw [Finset.sum_sigma]
        calc ∑ s ∈ W, ∑ a ∈ narrowDriftSlice η s, driftWeight K s a y
            ≤ ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s, driftWeight K s a y :=
              Finset.sum_le_sum fun s _ => Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset _ _) fun _ _ _ => hdw_nn _ _ _
          _ ≤ 30000 := drift_weight_sum_uniform_bound K y hK
      have hj := sliceLp_rpow_omega_jensen idx (fun p_sa => driftWeight K p_sa.1 p_sa.2 y)
        (fun p_sa => modularSliceDensity p_sa.1 p_sa.2 (y : ZMod (3 ^ p_sa.1)))
        30000 p (by norm_num) hp1.le (fun _ _ => hdw_nn _ _ _) hω_sum (fun _ _ => hms_nn _ _ _)
      rw [Finset.sum_sigma, Finset.sum_sigma] at hj; exact hj
    have hswap : ∑ y ∈ Finset.Icc 1 N, (G_core y) ^ p / ((y : ℝ) * logNorm N) ≤
        (30000 : ℝ) ^ (p - 1) * ∑ s ∈ W, ∑ a ∈ narrowDriftSlice η s, ∑ y ∈ Finset.Icc 1 N,
          (driftWeight K s a y * (modularSliceDensity s a (y : ZMod (3 ^ s))) ^ p) / ((y : ℝ) * logNorm N) := by
      have h1 : ∑ y ∈ Finset.Icc 1 N, (G_core y) ^ p / ((y : ℝ) * logNorm N) ≤
          (30000 : ℝ) ^ (p - 1) * ∑ y ∈ Finset.Icc 1 N,
            (∑ s ∈ W, ∑ a ∈ narrowDriftSlice η s,
              driftWeight K s a y * (modularSliceDensity s a (y : ZMod (3 ^ s))) ^ p) /
              ((y : ℝ) * logNorm N) := by
        calc _ ≤ ∑ y ∈ Finset.Icc 1 N, ((30000 : ℝ) ^ (p - 1) * ∑ s ∈ W, ∑ a ∈ narrowDriftSlice η s,
                driftWeight K s a y * (modularSliceDensity s a (y : ZMod (3 ^ s))) ^ p) /
                ((y : ℝ) * logNorm N) :=
              Finset.sum_le_sum fun y hy => div_le_div_of_nonneg_right (hpt_y y hy)
                (mul_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hy).1) hLN_pos).le
          _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      refine h1.trans_eq ?_; congr 1
      simp_rw [Finset.sum_div]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
    have hs_bd : ∀ s ∈ W, ∑ a ∈ narrowDriftSlice η s, ∑ y ∈ Finset.Icc 1 N,
        (driftWeight K s a y * (modularSliceDensity s a (y : ZMod (3 ^ s))) ^ p) / ((y : ℝ) * logNorm N) ≤
        (12 / (W.card : ℝ)) * C_narrow := fun s hs => by
      have hs_s0 : s₀ ≤ s := by
        simp only [W, preExhaustionWindow, hK_not, ↓reduceIte, Finset.mem_Icc] at hs
        omega
      have ha_bd : ∀ a ∈ narrowDriftSlice η s, ∑ y ∈ Finset.Icc 1 N,
          (driftWeight K s a y * (modularSliceDensity s a (y : ZMod (3 ^ s))) ^ p) / ((y : ℝ) * logNorm N) ≤
          (12 / (W.card : ℝ)) * syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a * C_narrow :=
        fun a ha => (hharm s hs a (fun w => (modularSliceDensity s a w) ^ p)
          (fun w => Real.rpow_nonneg (hms_nn s a w) p)).trans
          (mul_le_mul_of_nonneg_left (hcore_lp s hs_s0 a ha) (by
            have : 0 ≤ syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a :=
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
            positivity))
      have hq_sub : ∑ a ∈ narrowDriftSlice η s,
          syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity).trans
          (syrSliceQ_canonical_sum_le_one s)
      calc _ ≤ ∑ a ∈ narrowDriftSlice η s, (12 / (W.card : ℝ)) *
              syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a * C_narrow :=
            Finset.sum_le_sum ha_bd
        _ = (12 / (W.card : ℝ)) * C_narrow * ∑ a ∈ narrowDriftSlice η s,
              syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (12 / (W.card : ℝ)) * C_narrow := by
            have := mul_le_mul_of_nonneg_left hq_sub (by positivity : 0 ≤ (12 / (W.card : ℝ)) * C_narrow)
            linarith
    calc ∑ y ∈ Finset.Icc 1 N, (G_core y) ^ p / ((y : ℝ) * logNorm N)
        ≤ (30000 : ℝ) ^ (p - 1) * ∑ s ∈ W, ∑ a ∈ narrowDriftSlice η s, ∑ y ∈ Finset.Icc 1 N,
            (driftWeight K s a y * (modularSliceDensity s a (y : ZMod (3 ^ s))) ^ p) / ((y : ℝ) * logNorm N) :=
          hswap
      _ ≤ (30000 : ℝ) ^ (p - 1) * ∑ _s ∈ W, (12 / (W.card : ℝ)) * C_narrow :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hs_bd) (by positivity)
      _ = 12 * (30000 : ℝ) ^ (p - 1) * C_narrow := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hW_pos.ne']
  have htail_bd : ∑ y ∈ Finset.Icc 1 N, G_tail y / ((y : ℝ) * logNorm N) ≤
      12 * C_nb * (20 : ℝ) ^ (η / 32) * (K : ℝ) ^ (-(η / 32)) := by
    have hswap : ∑ y ∈ Finset.Icc 1 N, G_tail y / ((y : ℝ) * logNorm N) =
        ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s \ narrowDriftSlice η s, ∑ y ∈ Finset.Icc 1 N,
          (driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s))) / ((y : ℝ) * logNorm N) := by
      dsimp [G_tail]; simp_rw [Finset.sum_div]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
    have hs_bd : ∀ s ∈ W, ∑ a ∈ canonicalDriftSlice s \ narrowDriftSlice η s, ∑ y ∈ Finset.Icc 1 N,
        (driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s))) / ((y : ℝ) * logNorm N) ≤
        (12 / (W.card : ℝ)) * (C_nb * (20 : ℝ) ^ (η / 32) * (K : ℝ) ^ (-(η / 32))) := fun s hs => by
      have hs_mem := hs
      simp only [W, preExhaustionWindow, hK_not, ↓reduceIte, Finset.mem_Icc] at hs_mem
      have hs_s0 : s₀ ≤ s := by omega
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      have hK_20s : (K : ℝ) / 20 ≤ (s : ℝ) := by
        have hnat : K ≤ 20 * s := by omega
        have hR : (K : ℝ) ≤ 20 * (s : ℝ) := by exact_mod_cast hnat
        linarith
      have hpow_k : (s : ℝ) ^ (-(η / 32)) ≤ (20 : ℝ) ^ (η / 32) * (K : ℝ) ^ (-(η / 32)) := by
        have h1 : (s : ℝ) ^ (-(η / 32)) ≤ ((K : ℝ) / 20) ^ (-(η / 32)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hK_20s (by linarith)
        refine h1.trans_eq ?_
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num),
          ← Real.rpow_neg_one 20, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 20), mul_comm,
          show (-1 : ℝ) * -(η / 32) = η / 32 by ring]
      have ha_bd : ∀ a ∈ canonicalDriftSlice s \ narrowDriftSlice η s, ∑ y ∈ Finset.Icc 1 N,
          (driftWeight K s a y * modularSliceDensity s a (y : ZMod (3 ^ s))) / ((y : ℝ) * logNorm N) ≤
          (12 / (W.card : ℝ)) * syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a := by
        intro a _
        have hq_nn : 0 ≤ syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
        refine (hharm s hs a (fun w => modularSliceDensity s a w) (hms_nn s a)).trans ?_
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (modularSliceDensity_avg_le_one s a)
          (mul_nonneg (by positivity) hq_nn)
      calc _ ≤ ∑ a ∈ canonicalDriftSlice s \ narrowDriftSlice η s, (12 / (W.card : ℝ)) *
              syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a :=
            Finset.sum_le_sum ha_bd
        _ = (12 / (W.card : ℝ)) * ∑ a ∈ canonicalDriftSlice s \ narrowDriftSlice η s,
              syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (12 / (W.card : ℝ)) * (C_nb * (s : ℝ) ^ (-(η / 32))) :=
            mul_le_mul_of_nonneg_left (htail_nb s hs_s0) (by positivity)
        _ ≤ (12 / (W.card : ℝ)) * (C_nb * ((20 : ℝ) ^ (η / 32) * (K : ℝ) ^ (-(η / 32)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_k hCnb.le) (by positivity)
        _ = (12 / (W.card : ℝ)) * (C_nb * (20 : ℝ) ^ (η / 32) * (K : ℝ) ^ (-(η / 32))) := by ring
    calc ∑ y ∈ Finset.Icc 1 N, G_tail y / ((y : ℝ) * logNorm N)
        = _ := hswap
      _ ≤ ∑ _s ∈ W, (12 / (W.card : ℝ)) * (C_nb * (20 : ℝ) ^ (η / 32) * (K : ℝ) ^ (-(η / 32))) :=
          Finset.sum_le_sum hs_bd
      _ = 12 * C_nb * (20 : ℝ) ^ (η / 32) * (K : ℝ) ^ (-(η / 32)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hW_pos.ne']
  have h1 := mul_le_mul_of_nonneg_left hcore_bd (by positivity : 0 ≤ (2 : ℝ) ^ p / M ^ (p - 1))
  have h2 := mul_le_mul_of_nonneg_left htail_bd (by norm_num : (0 : ℝ) ≤ 2)
  linarith

/-! ## 3. Principal Declarations: Sharp Critical `L^p` (`p ∈ (1, 2)`) Transfer -/

theorem critical_lp_full_dyadic_shell_of_narrow
    (p : ℝ) (hp1 : 1 < p) (hp2 : p < 2)
    (s₀ : ℕ) (C_narrow C_nb : ℝ) (hCn_pos : 0 < C_narrow) (hCnb_pos : 0 < C_nb)
    (h_narrow : let η : ℝ := (2 - p) / (4 * p ^ 2); ∀ s : ℕ, s₀ ≤ s →
      (∀ a ∈ narrowDriftSlice η s,
        (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (modularSliceDensity s a w) ^ p ≤ C_narrow) ∧
      (∑ a ∈ canonicalDriftSlice s \ narrowDriftSlice η s,
        syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a ≤
          C_nb * (s : ℝ) ^ (-(η / 32)))) :
    let η : ℝ := (2 - p) / (4 * p ^ 2)
    let γ : ℝ := (2 - p) / (128 * p ^ 2)
    let K₀ : ℕ := max 2000 (10 * s₀)
    let C_p : ℝ := 1 + (2 : ℝ) ^ p * (12 * (30000 : ℝ) ^ (p - 1) * C_narrow)
    let C_tail : ℝ := 24 * C_nb * (20 : ℝ) ^ (η / 32)
    (∀ (g : ℕ → ℝ), Monotone g → ∀ (K v : ℕ), 1 ≤ v → K₀ + v ≤ K →
      ∀ (δ : ℝ), 0 < δ →
        (∀ a < v, logDensityAt (collatzExceptionalSet g) (2 ^ (K - a + 1) - 1) ≤ δ) →
        dyadicShellDensity (collatzExceptionalSet g) K ≤
          2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
            C_p * δ ^ (1 - 1 / p) + C_tail * ((K - v : ℕ) : ℝ) ^ (-γ)) + 2 / (2 : ℝ) ^ v) ∧
    (∀ (f : ℕ → ℝ) (K v : ℕ), 1 ≤ v → K₀ + v ≤ K →
      ∀ (δ : ℝ), 0 < δ →
        (∀ a < v,
          logDensityAt (collatzExceptionalSet (monoNatEnvelope f)) (2 ^ (K - a + 1) - 1) ≤ δ) →
        dyadicShellDensity (collatzExceptionalSet f) K ≤
          2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
            C_p * δ ^ (1 - 1 / p) + C_tail * ((K - v : ℕ) : ℝ) ^ (-γ)) + 2 / (2 : ℝ) ^ v) := by
  intro η γ K₀ C_p C_tail
  have hη0 : 0 < η := div_pos (by linarith) (by positivity)
  have hγ_eq : γ = η / 32 := by dsimp [γ, η]; ring
  have hCp_pos : 0 < C_p := by positivity
  have hCtail_pos : 0 < C_tail := by positivity
  have hodd_step : ∀ (g : ℕ → ℝ), Monotone g → ∀ (m : ℕ), K₀ ≤ m → ∀ (δ : ℝ), 0 < δ →
      logDensityAt (collatzExceptionalSet g) (2 ^ (m + 1) - 1) ≤ δ →
      (((oddDyadicShell (m + 1)).filter (· ∈ collatzExceptionalSet g)).card : ℝ) / (2 : ℝ) ^ m ≤
        (m : ℝ) ^ 2 / (2 : ℝ) ^ (m / 2000) + C_p * δ ^ (1 - 1 / p) + C_tail * (m : ℝ) ^ (-γ) := by
    intro g hg m hm δ hδ hlog_le
    have hm2000 : 2000 ≤ m := le_trans (le_max_left _ _) hm
    have hm10s0 : 10 * s₀ ≤ m := le_trans (le_max_right _ _) hm
    obtain ⟨hW_ne, hA_sub, hA_noninc⟩ := preExhaustion_goodSeeds_invariants m (by omega)
    let M : ℝ := δ ^ (-(1 / p))
    have hM_pos : 0 < M := Real.rpow_pos_of_pos hδ _
    have htaub := (green_uniform_integrability_upgrades_log_density_to_nat_density_one g hg).1
      m (preExhaustionGoodSeeds m) (preExhaustionWindow m) M (by omega) hW_ne hA_sub hA_noninc hM_pos
    have hM_log : M * logDensityAt (collatzExceptionalSet g) (2 ^ (m + 1) - 1) ≤ δ ^ (1 - 1 / p) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_le hM_pos.le
      have hid : M * δ = δ ^ (1 - 1 / p) := by
        dsimp [M]; conv_lhs => rhs; rw [← Real.rpow_one δ]
        rw [← Real.rpow_add hδ]; congr 1; ring
      exact h1.trans_eq hid
    have hMp_eq : (2 : ℝ) ^ p / M ^ (p - 1) = (2 : ℝ) ^ p * δ ^ (1 - 1 / p) := by
      dsimp [M]
      rw [← Real.rpow_mul hδ.le, div_eq_mul_inv, ← Real.rpow_neg hδ.le]
      congr 2; field_simp [(by linarith : p ≠ 0)]
    have hui := preOrlicz_syrGreenRN_split_tail_bound p η C_narrow C_nb s₀ m hp1 hη0 hCn_pos hCnb_pos
      hm2000 hm10s0 (fun s hs => (h_narrow s hs).1) (fun s hs => (h_narrow s hs).2) M hM_pos
    dsimp only at hui
    have hpow_eta : (m : ℝ) ^ (-(η / 32)) = (m : ℝ) ^ (-γ) := by rw [hγ_eq]
    rw [hMp_eq, hpow_eta] at hui
    have hrem := preExhaustion_shell_remainder_exp_bound m hm2000
    dsimp only [C_p, C_tail]; linarith
  have hmono_bd : ∀ (g : ℕ → ℝ), Monotone g → ∀ (K v : ℕ), 1 ≤ v → K₀ + v ≤ K →
      ∀ (δ : ℝ), 0 < δ →
        (∀ a < v, logDensityAt (collatzExceptionalSet g) (2 ^ (K - a + 1) - 1) ≤ δ) →
        dyadicShellDensity (collatzExceptionalSet g) K ≤
          2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
            C_p * δ ^ (1 - 1 / p) + C_tail * ((K - v : ℕ) : ℝ) ^ (-γ)) + 2 / (2 : ℝ) ^ v := by
    intro g hg K v hv1 hKv δ hδ hlog_all
    have h2000_v : 2000 + v ≤ K := le_trans (Nat.add_le_add_right (le_max_left 2000 (10 * s₀)) v) hKv
    refine (odd_shell_transfer_to_full_dyadic_shell g hg K v hv1 h2000_v
      (C_p * δ ^ (1 - 1 / p) + C_tail * ((K - v : ℕ) : ℝ) ^ (-γ)) (by positivity)
      (fun a ha => ?_)).trans_eq (by ring)
    have hKa_ge : K₀ ≤ K - a := by omega
    have hKv_le : ((K - v : ℕ) : ℝ) ≤ ((K - a : ℕ) : ℝ) := by exact_mod_cast (by omega : K - v ≤ K - a)
    have hKv_pos : (0 : ℝ) < ((K - v : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K - v)
    have hrpow_le : ((K - a : ℕ) : ℝ) ^ (-γ) ≤ ((K - v : ℕ) : ℝ) ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos hKv_pos hKv_le (by rw [hγ_eq]; linarith)
    have ho := hodd_step g hg (K - a) hKa_ge δ hδ (hlog_all a ha)
    have hmul : C_tail * ((K - a : ℕ) : ℝ) ^ (-γ) ≤ C_tail * ((K - v : ℕ) : ℝ) ^ (-γ) :=
      mul_le_mul_of_nonneg_left hrpow_le hCtail_pos.le
    linarith
  refine ⟨hmono_bd, fun f K v hv1 hKv δ hδ hlog_all => ?_⟩
  obtain ⟨hmono_env, hsub_env, _⟩ := monoNatEnvelope_monotone_and_exceptional_subset f
  have hsub_shell : dyadicShellDensity (collatzExceptionalSet f) K ≤
      dyadicShellDensity (collatzExceptionalSet (monoNatEnvelope f)) K := by
    unfold dyadicShellDensity dyadicShell
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Finset.card_le_card fun x hx => by
      rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hsub_env hx.2⟩
  exact hsub_shell.trans (hmono_bd (monoNatEnvelope f) hmono_env K v hv1 hKv δ hδ hlog_all)

/-- **Principal Declaration 3 (`unconditional_critical_lp_full_dyadic_shell_transfer_bound`):**
    Under `AllLevelTwistedFourierDecay` alone (zero new hypotheses), for every `p ∈ (1, 2)`
    there exist `K₀ ≥ 2000`, `C_p > 0`, `C_tail > 0`, and `γ = (2 - p) / (128 * p^2) > 0`
    delivering unconditional polynomial transfer `O(δ^(1 - 1/p))` on full dyadic shells
    `[2^K, 2^(K+1))` for every monotone `g : ℕ → ℝ` and every arbitrary diverging threshold
    `f : ℕ → ℝ` via `monoNatEnvelope f`. -/
theorem unconditional_critical_lp_full_dyadic_shell_transfer_bound
    (hdec_all : AllLevelTwistedFourierDecay)
    (p : ℝ) (hp1 : 1 < p) (hp2 : p < 2) :
    let γ : ℝ := (2 - p) / (128 * p ^ 2)
    ∃ K₀ : ℕ, 2000 ≤ K₀ ∧ ∃ C_p : ℝ, 0 < C_p ∧ ∃ C_tail : ℝ, 0 < C_tail ∧
      (∀ (g : ℕ → ℝ), Monotone g → ∀ (K v : ℕ), 1 ≤ v → K₀ + v ≤ K →
        ∀ (δ : ℝ), 0 < δ →
          (∀ a < v, logDensityAt (collatzExceptionalSet g) (2 ^ (K - a + 1) - 1) ≤ δ) →
          dyadicShellDensity (collatzExceptionalSet g) K ≤
            2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
              C_p * δ ^ (1 - 1 / p) + C_tail * ((K - v : ℕ) : ℝ) ^ (-γ)) + 2 / (2 : ℝ) ^ v) ∧
      (∀ (f : ℕ → ℝ) (K v : ℕ), 1 ≤ v → K₀ + v ≤ K →
        ∀ (δ : ℝ), 0 < δ →
          (∀ a < v,
            logDensityAt (collatzExceptionalSet (monoNatEnvelope f)) (2 ^ (K - a + 1) - 1) ≤ δ) →
          dyadicShellDensity (collatzExceptionalSet f) K ≤
            2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
              C_p * δ ^ (1 - 1 / p) + C_tail * ((K - v : ℕ) : ℝ) ^ (-γ)) + 2 / (2 : ℝ) ^ v) := by
  intro γ
  obtain ⟨s₀, _, C_narrow, hCn_pos, C_nb, hCnb_pos, h_narrow⟩ :=
    narrow_slice_uniform_lp_and_tail_bounds hdec_all p hp1 hp2
  obtain ⟨hmono_bd, hfull_bd⟩ :=
    critical_lp_full_dyadic_shell_of_narrow p hp1 hp2 s₀ C_narrow C_nb hCn_pos hCnb_pos h_narrow
  exact ⟨_, le_max_left _ _, _, by positivity, _, by positivity, hmono_bd, hfull_bd⟩

private lemma nat_cube_le_two_pow_add_ten (m : ℕ) : m ^ 3 ≤ 2 ^ (m + 10) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    by_cases hm4 : m < 4
    · have h1 : (m + 1) ^ 3 ≤ 64 := Nat.pow_le_pow_left (by omega : m + 1 ≤ 4) 3
      have h2 : 1024 ≤ 2 ^ (m + 1 + 10) := by
        calc 1024 = 2 ^ 10 := by norm_num
          _ ≤ 2 ^ (m + 1 + 10) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have hm_ge : 4 ≤ m := by omega
      have hm2 : 3 * m + 1 ≤ m ^ 2 := by nlinarith
      have hm3 : 4 * m ^ 2 ≤ m ^ 3 := by nlinarith
      have hbig : (m + 1) ^ 3 ≤ 2 * m ^ 3 := by
        have hexp : (m + 1) ^ 3 = m ^ 3 + 3 * m ^ 2 + 3 * m + 1 := by ring
        omega
      calc (m + 1) ^ 3 ≤ 2 * m ^ 3 := hbig
        _ ≤ 2 * 2 ^ (m + 10) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1 + 10) := by rw [← pow_succ', show m + 10 + 1 = m + 1 + 10 by omega]

theorem critical_lp_asymptotic_of_full_dyadic_shell
    (p : ℝ) (hp1 : 1 < p) (hp2 : p < 2)
    (K₀ : ℕ) (C_p C_tail : ℝ) (hCp_pos : 0 < C_p) (hCtail_pos : 0 < C_tail)
    (hfull : let γ : ℝ := (2 - p) / (128 * p ^ 2);
      ∀ (f : ℕ → ℝ) (K v : ℕ), 1 ≤ v → K₀ + v ≤ K → ∀ (δ : ℝ), 0 < δ →
        (∀ a < v,
          logDensityAt (collatzExceptionalSet (monoNatEnvelope f)) (2 ^ (K - a + 1) - 1) ≤ δ) →
        dyadicShellDensity (collatzExceptionalSet f) K ≤
          2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
            C_p * δ ^ (1 - 1 / p) + C_tail * ((K - v : ℕ) : ℝ) ^ (-γ)) + 2 / (2 : ℝ) ^ v) :
    ∀ (f : ℕ → ℝ) (δ ε : ℝ), 0 < δ → 0 < ε →
      (∀ᶠ N in Filter.atTop, logDensityAt (collatzExceptionalSet (monoNatEnvelope f)) N ≤ δ) →
      ∀ᶠ K in Filter.atTop, dyadicShellDensity (collatzExceptionalSet f) K ≤
        2 * C_p * δ ^ (1 - 1 / p) + ε := by
  let γ : ℝ := (2 - p) / (128 * p ^ 2)
  have hγ_pos : 0 < γ := div_pos (by linarith) (by positivity)
  intro f δ ε hδ hε hlog
  rw [Filter.eventually_atTop] at hlog ⊢
  obtain ⟨N₀, hN0⟩ := hlog
  have hpow2 : Filter.Tendsto (fun v : ℕ => (2 : ℝ) / (2 : ℝ) ^ v) Filter.atTop (nhds 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
    rw [mul_zero] at h1
    exact h1.congr fun v => by rw [one_div, inv_pow, div_eq_mul_inv]
  rw [Metric.tendsto_atTop] at hpow2
  obtain ⟨v₀, hv0⟩ := hpow2 (ε / 3) (by linarith)
  let v : ℕ := max 1 v₀
  have hv1 : 1 ≤ v := le_max_left 1 v₀
  have hv_bd : (2 : ℝ) / (2 : ℝ) ^ v < ε / 3 := by
    have := hv0 v (le_max_right 1 v₀)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  have h_rpow : Filter.Tendsto (fun x : ℝ => C_tail * x ^ (-γ)) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_rpow_neg_atTop hγ_pos).const_mul C_tail
  rw [Metric.tendsto_atTop] at h_rpow
  obtain ⟨X₀, hX0⟩ := h_rpow (ε / 6) (by linarith)
  let t₀ : ℕ := max 10 (max v (Nat.ceil ((6 * (4000 : ℝ) ^ 2 * 1024) / ε) + 1))
  let K₁ : ℕ := max (K₀ + v) (max (N₀ + v) (max (2000 * t₀ + v) (Nat.ceil X₀ + v)))
  refine ⟨K₁, fun K hK => ?_⟩
  have hK0v : K₀ + v ≤ K := le_trans (le_max_left _ _) hK
  have hKN0 : N₀ + v ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK
  have hKt0 : 2000 * t₀ + v ≤ K :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hK
  have hKX0 : Nat.ceil X₀ + v ≤ K :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hK
  have hlog_all : ∀ a < v,
      logDensityAt (collatzExceptionalSet (monoNatEnvelope f)) (2 ^ (K - a + 1) - 1) ≤ δ := fun a ha => by
    have hpow_gt : K - a < 2 ^ (K - a + 1) :=
      (Nat.lt_pow_self (by decide : 1 < 2)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    exact hN0 _ (by omega)
  have hshell := hfull f K v hv1 hK0v δ hδ hlog_all
  let t : ℕ := (K - v) / 2000
  have ht_ge_t0 : t₀ ≤ t := by dsimp [t]; omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hK_le_4000t : (K : ℝ) ≤ 4000 * (t : ℝ) := by
    have hv_le_t : v ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht_ge_t0
    exact_mod_cast (by omega : K ≤ 4000 * t)
  have h2t_ge : ((t : ℝ) ^ 3 / 1024) ≤ (2 : ℝ) ^ t := by
    have hcubeR : (t : ℝ) ^ 3 ≤ (2 : ℝ) ^ (t + 10) := by exact_mod_cast nat_cube_le_two_pow_add_ten t
    rw [pow_add, show (2 : ℝ) ^ 10 = 1024 by norm_num] at hcubeR; linarith
  have hrem_lt : (K : ℝ) ^ 2 / (2 : ℝ) ^ t ≤ ε / 6 := by
    have ht_ge_eps : (6 * (4000 : ℝ) ^ 2 * 1024) / ε ≤ (t : ℝ) := by
      have hc : (6 * (4000 : ℝ) ^ 2 * 1024) / ε ≤ (Nat.ceil ((6 * (4000 : ℝ) ^ 2 * 1024) / ε) : ℝ) :=
        Nat.le_ceil _
      have hnat : Nat.ceil ((6 * (4000 : ℝ) ^ 2 * 1024) / ε) ≤ t :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht_ge_t0))
      exact hc.trans (by exact_mod_cast hnat)
    have hdiv_t : (6 * (4000 : ℝ) ^ 2 * 1024) / (t : ℝ) ≤ ε :=
      (div_le_iff₀ ht_pos).mpr ((div_le_iff₀ hε).mp ht_ge_eps |>.trans_eq (mul_comm _ _))
    have hdiv_t6 : ((4000 : ℝ) ^ 2 * 1024) / (t : ℝ) ≤ ε / 6 := by
      have : 6 * (((4000 : ℝ) ^ 2 * 1024) / (t : ℝ)) ≤ ε := by rw [← mul_div_assoc, ← mul_assoc]; exact hdiv_t
      linarith
    calc (K : ℝ) ^ 2 / (2 : ℝ) ^ t ≤ (4000 * (t : ℝ)) ^ 2 / ((t : ℝ) ^ 3 / 1024) :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hK_le_4000t 2) (by positivity) h2t_ge
      _ = ((4000 : ℝ) ^ 2 * 1024) / (t : ℝ) := by field_simp [ht_pos.ne']
      _ ≤ ε / 6 := hdiv_t6
  have htail_lt : C_tail * ((K - v : ℕ) : ℝ) ^ (-γ) < ε / 6 := by
    have hx_ge : X₀ ≤ ((K - v : ℕ) : ℝ) :=
      (Nat.le_ceil X₀).trans (by exact_mod_cast (by omega : Nat.ceil X₀ ≤ K - v))
    have hd := hX0 ((K - v : ℕ) : ℝ) hx_ge
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
  calc dyadicShellDensity (collatzExceptionalSet f) K
      ≤ 2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
          C_p * δ ^ (1 - 1 / p) + C_tail * ((K - v : ℕ) : ℝ) ^ (-γ)) + 2 / (2 : ℝ) ^ v := hshell
    _ ≤ 2 * (ε / 6 + C_p * δ ^ (1 - 1 / p) + ε / 6) + ε / 3 := by
        dsimp only [t, γ] at hrem_lt htail_lt
        linarith
    _ = 2 * C_p * δ ^ (1 - 1 / p) + ε := by ring

/-- **Principal Declaration 4 (`unconditional_critical_lp_asymptotic_shell_density_bound`):**
    For every `p ∈ (1, 2)` there exists `C_p > 0` such that for any arbitrary threshold `f : ℕ → ℝ`
    with `∀ᶠ N, logDensityAt (collatzExceptionalSet (monoNatEnvelope f)) N ≤ δ`,
    `∀ᶠ K, dyadicShellDensity (collatzExceptionalSet f) K ≤ 2 * C_p * δ^(1 - 1/p) + ε`. -/
theorem unconditional_critical_lp_asymptotic_shell_density_bound
    (hdec_all : AllLevelTwistedFourierDecay)
    (p : ℝ) (hp1 : 1 < p) (hp2 : p < 2) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ (f : ℕ → ℝ) (δ ε : ℝ), 0 < δ → 0 < ε →
      (∀ᶠ N in Filter.atTop, logDensityAt (collatzExceptionalSet (monoNatEnvelope f)) N ≤ δ) →
      ∀ᶠ K in Filter.atTop, dyadicShellDensity (collatzExceptionalSet f) K ≤
        2 * C_p * δ ^ (1 - 1 / p) + ε := by
  obtain ⟨K₀, _, C_p, hCp_pos, C_tail, hCtail_pos, _, hfull⟩ :=
    unconditional_critical_lp_full_dyadic_shell_transfer_bound hdec_all p hp1 hp2
  exact ⟨C_p, hCp_pos,
    critical_lp_asymptotic_of_full_dyadic_shell p hp1 hp2 K₀ C_p C_tail hCp_pos hCtail_pos hfull⟩

end
end PostTaoBridge.SharpCriticalLpTransfer

/- APAF Bioinformatics | SharpCriticalLpTransfer.lean | Approved | 2026-12-09 -/
