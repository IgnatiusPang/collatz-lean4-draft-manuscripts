/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import PostTaoBridge.OddCPreExhaustionGreenBase

/-!
# Odd-`c` Uniform Green Super-Orlicz Moment Bound (`PT #254`)

Transports `modular_slice_super_orlicz_uniform_bound` via `Equiv.sum_comp (mulOddCEquiv c s hc3)`
and proves uniform boundedness of `syrGreenSuperOrliczMomentC` across all odd `c` (`c % 2 = 1`,
`c % 3 ≠ 0`) and all `K ≥ oddCPreExhaustionFloor c` with constants independent of `c`.
-/

namespace PostTaoBridge.OddCGreenSuperOrliczBoundBase

open Real
open scoped BigOperators Classical
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.SyracuseMutualInfoCriteria
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedMultiscaleL1Decay
open PostTaoBridge.PreExhaustionCosetDriftWeight
open PostTaoBridge.PreExhaustionOrliczShellBridge
open PostTaoBridge.UnifiedSyracuseFrontierBridge
open PostTaoBridge.SuperOrliczStationaryBound
open PostTaoBridge.SuperOrliczNaturalDensity
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCPreExhaustionGreenBase

noncomputable section

/-! ## 1. `mulOddCEquiv` Transport of Super-Orlicz Slice & Green Bounds -/

/-- Uniform Super-Orlicz slice bound for all `c : ℤ` with `3 ∤ c`, with `C_Orlicz_r`
independent of `c` via `Equiv.sum_comp (mulOddCEquiv c s hc3)`. -/
theorem odd_c_modular_slice_super_orlicz_uniform_bound
    (hdec_all : AllLevelTwistedFourierDecay) (r : ℕ) (hr : 1 ≤ r) :
    ∃ C_Orlicz_r : ℝ, 0 < C_Orlicz_r ∧
      ∀ (c : ℤ), c % 3 ≠ 0 → ∀ s : ℕ, 1 ≤ s →
        let M := 3 * s + 1
        let F := canonicalDriftSlice s
        let p := syrTupleJointLawC c s M
        (∑ a ∈ F, syrSliceQ s F p a *
          ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
            superOrliczPsi r (modularSliceDensityC c s a w))) ≤ C_Orlicz_r := by
  obtain ⟨C_Orlicz_r, hCo_pos, hCo⟩ := modular_slice_super_orlicz_uniform_bound hdec_all r hr
  refine ⟨C_Orlicz_r, hCo_pos, fun c hc3 s hs => ?_⟩
  let M := 3 * s + 1
  let F := canonicalDriftSlice s
  let p := syrTupleJointLawC c s M
  let e := mulOddCEquiv c s hc3
  have hsum_eq :
      (∑ a ∈ F, syrSliceQ s F p a *
        ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
          superOrliczPsi r (modularSliceDensityC c s a w))) =
      ∑ a ∈ F, syrSliceQ s F (syrTupleJointLaw s M) a *
        ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
          superOrliczPsi r (modularSliceDensity s a w)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [syrSliceQ_odd_c_eq c s M a hc3 F]
    congr 2
    rw [← Equiv.sum_comp e (fun w => superOrliczPsi r (modularSliceDensityC c s a w))]
    refine Finset.sum_congr rfl fun w _ => ?_
    change superOrliczPsi r (modularSliceDensityC c s a ((c : ZMod (3 ^ s)) * w)) = _
    rw [modularSliceDensityC_mul c s a hc3 w]
  dsimp only
  exact hsum_eq.le.trans (hCo s hs)

private lemma oddC_drift_sum_le_avg_mod
    (K s a : ℕ) (hK : 2000 ≤ K) (_hs : 1 ≤ s) (_haF : a ∈ canonicalDriftSlice s)
    (H : ZMod (3 ^ s) → ℝ) (hH_nn : ∀ w, 0 ≤ H w) :
    let N := 2 ^ (K + 1) - 1
    let W := preExhaustionWindow K
    let F := canonicalDriftSlice s
    let law := syrTupleJointLaw s (3 * s + 1)
    ∑ y ∈ Finset.Icc 1 N, (driftWeight K s a y * H (y : ZMod (3 ^ s))) / ((y : ℝ) * logNorm N) ≤
      (12 / (W.card : ℝ)) * syrSliceQ s F law a * ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), H w) := by
  intro N W F law
  have : NeZero (3 ^ s) := ⟨pow_ne_zero s (by decide)⟩
  have hN1 : 1 ≤ N := by
    dsimp [N]; have h2K : 2 ≤ 2 ^ (K + 1) := Nat.le_self_pow (by omega) 2; omega
  have hlog_pos : 0 < logNorm N := oddC_logNorm_pos N hN1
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
      have hy1 : (y : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1; omega)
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
              ((Finset.Icc 1 N).filter (fun y : ℕ => (y : ZMod (3 ^ s)) = w)).filter
                (fun y : ℕ => inHarmonicBin K s a y) := by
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

/-- Uniform odd-`c` Green Super-Orlicz moment bound across all `c` (`c % 2 = 1`, `c % 3 ≠ 0`)
and all `K ≥ oddCPreExhaustionFloor c`. -/
theorem odd_c_green_super_orlicz_uniform_bound
    (hdec_all : AllLevelTwistedFourierDecay) (r : ℕ) (hr : 1 ≤ r) :
    ∃ C_Green_r : ℝ, 0 < C_Green_r ∧
      ∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
        ∀ K : ℕ, oddCPreExhaustionFloor c ≤ K →
          syrGreenSuperOrliczMomentC c r K (2 ^ (K + 1) - 1)
            (preExhaustionGoodSeedsC c K) (preExhaustionWindow K) ≤ C_Green_r := by
  obtain ⟨C_Orlicz_r, hCo_pos, hslice⟩ := odd_c_modular_slice_super_orlicz_uniform_bound hdec_all r hr
  let C_Green_r : ℝ := (2 : ℝ) ^ (r - 1) * (12 * (Real.log 30000) ^ r + 12 * C_Orlicz_r)
  have hlog30_nn : 0 ≤ Real.log 30000 := Real.log_nonneg (by norm_num)
  refine ⟨C_Green_r, by positivity, fun {c} hc_odd hc3 K hK => ?_⟩
  have hK2000 : 2000 ≤ K := le_trans (le_max_left _ _) hK
  have hc3Z : (c : ℤ) % 3 ≠ 0 := by omega
  let N := 2 ^ (K + 1) - 1
  let A := preExhaustionGoodSeedsC c K
  let W := preExhaustionWindow K
  have hinv := preExhaustionGoodSeedsC_invariants (c := c) hK
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hinv.1)
  have hpoint : ∀ y ∈ Finset.Icc 1 N,
      superOrliczPsi r (syrGreenRNC c K N A W y) ≤
        (2 : ℝ) ^ (r - 1) * ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
          driftWeight K s a y * ((Real.log 30000) ^ r * modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s)) +
            superOrliczPsi r (modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s)))) := by
    intro y hy
    have hy1 : 1 ≤ y := (Finset.mem_Icc.mp hy).1
    have hle := preOrlicz_syrGreenRNC_le_drift_sum hc_odd hc3 hK hy1
    dsimp only at hle
    have hpsi_mono : superOrliczPsi r (syrGreenRNC c K N A W y) ≤
        superOrliczPsi r (∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
          driftWeight K s a y * modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s))) := by
      have hrn_nn := oddC_syrGreenRNC_nonneg c K N A W y
      have hsum_nn : 0 ≤ ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
          driftWeight K s a y * modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s)) :=
        Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ =>
          mul_nonneg (oddC_driftWeight_nonneg K s a y) (modularSliceDensityC_nonneg (c : ℤ) s a _)
      unfold superOrliczPsi
      exact mul_le_mul hle
        (pow_le_pow_left₀ (Real.log_nonneg (by linarith))
          (Real.log_le_log (by linarith) (by linarith)) r)
        (pow_nonneg (Real.log_nonneg (by linarith)) r) hsum_nn
    let pairs := W.sigma canonicalDriftSlice
    have hjensen := superOrliczPsi_subprob_jensen r hr pairs
      (fun p => driftWeight K p.1 p.2 y)
      (fun p => modularSliceDensityC (c : ℤ) p.1 p.2 (y : ZMod (3 ^ p.1)))
      30000 (by norm_num)
      (fun p _ => oddC_driftWeight_nonneg K p.1 p.2 y)
      (fun p _ => modularSliceDensityC_nonneg (c : ℤ) p.1 p.2 _)
      (by simpa [pairs, Finset.sum_sigma'] using drift_weight_sum_uniform_bound K y hK2000)
    have hsigma1 : (∑ i ∈ pairs, driftWeight K i.1 i.2 y *
          modularSliceDensityC (c : ℤ) i.1 i.2 (y : ZMod (3 ^ i.1))) =
        ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
          driftWeight K s a y * modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s)) :=
      (Finset.sum_sigma' W canonicalDriftSlice
        (fun s a => driftWeight K s a y * modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s)))).symm
    have hsigma2 : (∑ i ∈ pairs, driftWeight K i.1 i.2 y *
          ((Real.log 30000) ^ r * modularSliceDensityC (c : ℤ) i.1 i.2 (y : ZMod (3 ^ i.1)) +
            superOrliczPsi r (modularSliceDensityC (c : ℤ) i.1 i.2 (y : ZMod (3 ^ i.1))))) =
        ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
          driftWeight K s a y * ((Real.log 30000) ^ r * modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s)) +
            superOrliczPsi r (modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s)))) :=
      (Finset.sum_sigma' W canonicalDriftSlice (fun s a =>
        driftWeight K s a y * ((Real.log 30000) ^ r * modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s)) +
          superOrliczPsi r (modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s)))))).symm
    rw [hsigma1, hsigma2] at hjensen
    exact hpsi_mono.trans hjensen
  have hlogN_pos : 0 < logNorm N :=
    oddC_logNorm_pos N (by dsimp [N]; have h2K : 2 ≤ 2 ^ (K + 1) := Nat.le_self_pow (by omega) 2; omega)
  have hsplit_main :
      syrGreenSuperOrliczMomentC c r K N A W ≤
        (2 : ℝ) ^ (r - 1) *
          ((Real.log 30000) ^ r *
              (∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s, ∑ y ∈ Finset.Icc 1 N,
                (driftWeight K s a y * modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s))) /
                  ((y : ℝ) * logNorm N)) +
            (∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s, ∑ y ∈ Finset.Icc 1 N,
              (driftWeight K s a y * superOrliczPsi r (modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s)))) /
                ((y : ℝ) * logNorm N))) := by
    have hpt_div : ∀ y ∈ Finset.Icc 1 N,
        superOrliczPsi r (syrGreenRNC c K N A W y) / ((y : ℝ) * logNorm N) ≤
          (2 : ℝ) ^ (r - 1) *
            ((Real.log 30000) ^ r * ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
                (driftWeight K s a y * modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s))) /
                  ((y : ℝ) * logNorm N) +
              ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
                (driftWeight K s a y * superOrliczPsi r (modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s)))) /
                  ((y : ℝ) * logNorm N)) := by
      intro y hy
      have hy1 : 1 ≤ y := (Finset.mem_Icc.mp hy).1
      have hden_pos : 0 < (y : ℝ) * logNorm N := mul_pos (Nat.cast_pos.mpr hy1) hlogN_pos
      calc superOrliczPsi r (syrGreenRNC c K N A W y) / ((y : ℝ) * logNorm N)
          ≤ ((2 : ℝ) ^ (r - 1) * ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
              driftWeight K s a y * ((Real.log 30000) ^ r * modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s)) +
                superOrliczPsi r (modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s))))) /
              ((y : ℝ) * logNorm N) :=
            div_le_div_of_nonneg_right (hpoint y hy) hden_pos.le
        _ = (2 : ℝ) ^ (r - 1) * ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
              ((Real.log 30000) ^ r * ((driftWeight K s a y * modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s))) /
                  ((y : ℝ) * logNorm N)) +
                (driftWeight K s a y * superOrliczPsi r (modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s)))) /
                  ((y : ℝ) * logNorm N)) := by
            rw [mul_div_assoc, Finset.sum_div]
            congr 1; refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun a _ => by ring
        _ = _ := by
            congr 1
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsw1 : ∑ y ∈ Finset.Icc 1 N, ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
          (driftWeight K s a y * modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s))) /
            ((y : ℝ) * logNorm N) =
        ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s, ∑ y ∈ Finset.Icc 1 N,
          (driftWeight K s a y * modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s))) /
            ((y : ℝ) * logNorm N) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hsw2 : ∑ y ∈ Finset.Icc 1 N, ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
          (driftWeight K s a y * superOrliczPsi r (modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s)))) /
            ((y : ℝ) * logNorm N) =
        ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s, ∑ y ∈ Finset.Icc 1 N,
          (driftWeight K s a y * superOrliczPsi r (modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s)))) /
            ((y : ℝ) * logNorm N) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    unfold syrGreenSuperOrliczMomentC
    calc _ ≤ ∑ y ∈ Finset.Icc 1 N, (2 : ℝ) ^ (r - 1) *
              ((Real.log 30000) ^ r * ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
                  (driftWeight K s a y * modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s))) /
                    ((y : ℝ) * logNorm N) +
                ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s,
                  (driftWeight K s a y * superOrliczPsi r (modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s)))) /
                    ((y : ℝ) * logNorm N)) := Finset.sum_le_sum hpt_div
      _ = (2 : ℝ) ^ (r - 1) * _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hsw1, hsw2]
  have hs_range : ∀ s ∈ W, 1 ≤ s := fun s hs => by
    dsimp [W] at hs; unfold preExhaustionWindow at hs
    split_ifs at hs with hlt
    · omega
    · rw [Finset.mem_Icc] at hs; omega
  have hpart1 : ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s, ∑ y ∈ Finset.Icc 1 N,
      (driftWeight K s a y * modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s))) /
        ((y : ℝ) * logNorm N) ≤ 12 := by
    have hs_bd : ∀ s ∈ W, ∑ a ∈ canonicalDriftSlice s, ∑ y ∈ Finset.Icc 1 N,
        (driftWeight K s a y * modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s))) /
          ((y : ℝ) * logNorm N) ≤ 12 / (W.card : ℝ) := by
      intro s hsW
      have hs1 := hs_range s hsW
      let F := canonicalDriftSlice s
      let M := 3 * s + 1
      let law := syrTupleJointLaw s M
      let lawC := syrTupleJointLawC (c : ℤ) s M
      have : NeZero (3 ^ s) := ⟨pow_ne_zero s (by decide)⟩
      have ha_bd : ∀ a ∈ F, ∑ y ∈ Finset.Icc 1 N,
          (driftWeight K s a y * modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s))) /
            ((y : ℝ) * logNorm N) ≤ (12 / (W.card : ℝ)) * syrSliceQ s F law a := by
        intro a haF
        have hstep := oddC_drift_sum_le_avg_mod K s a hK2000 hs1 haF
          (fun w => modularSliceDensityC (c : ℤ) s a w)
          (fun _ => modularSliceDensityC_nonneg (c : ℤ) s a _)
        have havg1 : (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), modularSliceDensityC (c : ℤ) s a w ≤ 1 := by
          have hq_eq : syrSliceQ s F lawC a = syrSliceQ s F law a :=
            syrSliceQ_odd_c_eq (c : ℤ) s M a hc3Z F
          by_cases hq0 : syrSliceQ s F lawC a = 0
          · have hf0 : ∀ w, modularSliceDensityC (c : ℤ) s a w = 0 := fun w => by
              unfold modularSliceDensityC
              change (if syrSliceQ s F lawC a = 0 then 0 else _) = 0
              simp [hq0]
            simp [hf0]
          · have hsum_eq : ∑ w : ZMod (3 ^ s), modularSliceDensityC (c : ℤ) s a w = (3 : ℝ) ^ s := by
              have hterm : ∀ w : ZMod (3 ^ s),
                  modularSliceDensityC (c : ℤ) s a w = (3 : ℝ) ^ s * lawC a w / syrSliceQ s F lawC a := by
                intro w; unfold modularSliceDensityC
                change (if syrSliceQ s F lawC a = 0 then 0 else _) = _
                simp [hq0]; rfl
              rw [Finset.sum_congr rfl fun w _ => hterm w, ← Finset.sum_div, ← Finset.mul_sum]
              change (3 : ℝ) ^ s * syrSliceQ s F lawC a / syrSliceQ s F lawC a = (3 : ℝ) ^ s
              field_simp [hq0]
            rw [hsum_eq, one_div, inv_mul_cancel₀ (by positivity : (3 : ℝ) ^ s ≠ 0)]
        have hq_nn : 0 ≤ syrSliceQ s F law a :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
        exact hstep.trans (mul_le_of_le_one_right
          (mul_nonneg (div_nonneg (by norm_num) hW_pos.le) hq_nn) havg1)
      have hq_sum_le : ∑ a ∈ F, syrSliceQ s F law a ≤ 1 :=
        (forward_markov_R_s_unifies_orlicz_bulk_and_cycle_atom.1 s M F).1
      calc _ ≤ ∑ a ∈ F, (12 / (W.card : ℝ)) * syrSliceQ s F law a := Finset.sum_le_sum ha_bd
        _ = (12 / (W.card : ℝ)) * ∑ a ∈ F, syrSliceQ s F law a := (Finset.mul_sum _ _ _).symm
        _ ≤ (12 / (W.card : ℝ)) * 1 := mul_le_mul_of_nonneg_left hq_sum_le (by positivity)
        _ = 12 / (W.card : ℝ) := mul_one _
    calc _ ≤ ∑ _s ∈ W, (12 / (W.card : ℝ)) := Finset.sum_le_sum hs_bd
      _ = (W.card : ℝ) * (12 / (W.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 12 := by field_simp [hW_pos.ne']
  have hpart2 : ∑ s ∈ W, ∑ a ∈ canonicalDriftSlice s, ∑ y ∈ Finset.Icc 1 N,
      (driftWeight K s a y * superOrliczPsi r (modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s)))) /
        ((y : ℝ) * logNorm N) ≤ 12 * C_Orlicz_r := by
    have hs_bd : ∀ s ∈ W, ∑ a ∈ canonicalDriftSlice s, ∑ y ∈ Finset.Icc 1 N,
        (driftWeight K s a y * superOrliczPsi r (modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s)))) /
          ((y : ℝ) * logNorm N) ≤ (12 / (W.card : ℝ)) * C_Orlicz_r := by
      intro s hsW
      have hs1 := hs_range s hsW
      let F := canonicalDriftSlice s
      let M := 3 * s + 1
      let law := syrTupleJointLaw s M
      let lawC := syrTupleJointLawC (c : ℤ) s M
      have ha_bd : ∀ a ∈ F, ∑ y ∈ Finset.Icc 1 N,
          (driftWeight K s a y * superOrliczPsi r (modularSliceDensityC (c : ℤ) s a (y : ZMod (3 ^ s)))) /
            ((y : ℝ) * logNorm N) ≤
          (12 / (W.card : ℝ)) * (syrSliceQ s F lawC a *
            ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), superOrliczPsi r (modularSliceDensityC (c : ℤ) s a w))) := by
        intro a haF
        have hstep := oddC_drift_sum_le_avg_mod K s a hK2000 hs1 haF
          (fun w => superOrliczPsi r (modularSliceDensityC (c : ℤ) s a w))
          (fun w => by
            unfold superOrliczPsi
            have hnn := modularSliceDensityC_nonneg (c : ℤ) s a w
            exact mul_nonneg hnn (pow_nonneg (Real.log_nonneg (by linarith)) r))
        dsimp only at hstep
        have hq_eq : syrSliceQ s F lawC a = syrSliceQ s F law a :=
          syrSliceQ_odd_c_eq (c : ℤ) s M a hc3Z F
        rw [← hq_eq] at hstep
        simpa [mul_assoc] using hstep
      calc _ ≤ ∑ a ∈ F, (12 / (W.card : ℝ)) * (syrSliceQ s F lawC a *
              ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), superOrliczPsi r (modularSliceDensityC (c : ℤ) s a w))) :=
            Finset.sum_le_sum ha_bd
        _ = (12 / (W.card : ℝ)) * ∑ a ∈ F, syrSliceQ s F lawC a *
              ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), superOrliczPsi r (modularSliceDensityC (c : ℤ) s a w)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (12 / (W.card : ℝ)) * C_Orlicz_r :=
            mul_le_mul_of_nonneg_left (hslice (c : ℤ) hc3Z s hs1) (by positivity)
    calc _ ≤ ∑ _s ∈ W, (12 / (W.card : ℝ)) * C_Orlicz_r := Finset.sum_le_sum hs_bd
      _ = (W.card : ℝ) * ((12 / (W.card : ℝ)) * C_Orlicz_r) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 12 * C_Orlicz_r := by field_simp [hW_pos.ne']
  calc syrGreenSuperOrliczMomentC c r K N A W
      ≤ (2 : ℝ) ^ (r - 1) * ((Real.log 30000) ^ r * 12 + 12 * C_Orlicz_r) :=
        hsplit_main.trans (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hpart1 (pow_nonneg hlog30_nn r)) hpart2)
          (by positivity))
    _ = C_Green_r := by dsimp [C_Green_r]; ring

end
end PostTaoBridge.OddCGreenSuperOrliczBoundBase

/- APAF Bioinformatics | OddCGreenSuperOrliczBoundBase.lean | Approved | 2026-12-26 -/
