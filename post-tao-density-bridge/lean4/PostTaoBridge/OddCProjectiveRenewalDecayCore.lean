/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.ProjectiveLiftMultiScaleDecayBridge
import PostTaoBridge.OddCTwoThreeAdicResonanceDecouplingBase
import PostTaoBridge.OddCStationaryMomentsAndCheckpointCore

/-!
# Odd-`c` Projective Renewal Mixture, Block-Scale Contraction, & Multi-Scale Decay (`PT #266`)

Lifts `PostTaoBridge.ProjectiveRenewalMixtureBase` and
`PostTaoBridge.ProjectiveLiftMultiScaleDecayBridge` (`#216`) uniformly across every odd integer
`c ≥ 1` with `3 ∤ c` (with `c`-independent constants), reusing `topTritDeficit`, `topTritGain`,
`topTritDeficit_pushLaw_affine_unit`, `stationarySyracuse_block_scale_contraction`,
`topTritDeficit_stationary_power_decay`, and `projective_liftDiff_multiscale_pair_gain`:

1. **Odd-`c` stationary fixed-point & `topTritDeficit` unit invariance:**
   `stationarySyracuseMeasureC_fixed`, `stationarySyracuseMeasureC_iter_fixed`,
   `stationarySyracuseMeasureC_eq_pushLaw_mul`, and `topTritDeficit_stationarySyracuseMeasureC_eq`.
2. **Antitonicity & unconditional block-scale contraction:**
   `topTritDeficit_stationaryC_antitone` and `stationarySyracuseC_block_scale_contraction`
   (`(1 - 1 / 80000)` contraction over `[t, 20 * t]` for all `660 ≤ t`).
3. **Unconditional odd-`c` projective multi-scale flattening (`projective_liftDiff_multiscale_pair_gain_odd_c`):**
   `topTritDeficit` decay `C_D * (s + 1)^(-1 / 250000)`, projective `L¹` `syrTwistedDistC`
   lift-difference decay `C_L1 * (s + 1)^(-1 / 500000)` at `θ = 0`, and strictly sublinear
   `syrUniformKL s (stationarySyracuseMeasureC (c : ℤ) s) ≤ C_KL * s^(249999 / 250000)`.
4. **Non-vacuity, `c = 3` sharpness, & `3x + 5` trap-cycle compatibility:**
   Exact `s = 0` evaluation `topTritDeficit 0 (stationarySyracuseMeasureC 5 1) = (2 / 3) * log 2 > 0`,
   `c = 3` collapse sharpness `topTritDeficit 0 (pushLaw π₁ (3 * ·)) = log 3 > (2 / 3) * log 2`,
   and `syrOddStepC_five_trap_cycles_inv` (`{1, 5, 19, 23}`).

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCProjectiveRenewalDecayCore

open scoped BigOperators Classical
open Real Complex
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.SyracuseKLRegularity
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.FiniteCondEntropyCore
open PostTaoBridge.ProjectiveTopTritBase
open PostTaoBridge.ProjectiveRenewalMixtureBase
open PostTaoBridge.ProjectiveLiftMultiScaleDecayBridge
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCTwoThreeAdicResonanceDecouplingCore
open PostTaoBridge.OddCStationaryMomentsAndCheckpointCore

noncomputable section

/-! ## 1. Stationary Fixed Point & `topTritDeficit` Odd-`c` Unit Invariance -/

/-- For `c % 3 ≠ 0` and `1 ≤ N`, `stationarySyracuseMeasureC c N` is a fixed point of
`syracuseRenewalOpC c N`. -/
theorem stationarySyracuseMeasureC_fixed {c : ℤ} (hc : c % 3 ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    syracuseRenewalOpC c N (stationarySyracuseMeasureC c N) = stationarySyracuseMeasureC c N := by
  have hcN : c.natAbs % 3 ≠ 0 := by omega
  have hpi_nn : ∀ x, 0 ≤ stationarySyracuseMeasureC c N x := fun x => by
    have hm := stationarySyracuseMeasureC_mul c N hc ((mulOddCEquiv c N hc).symm x)
    have hinv : (c : ZMod (3 ^ N)) * (mulOddCEquiv c N hc).symm x = x :=
      (mulOddCEquiv c N hc).apply_symm_apply x
    rw [hinv] at hm
    rw [hm]
    exact (stationarySyracuseMeasure_prob N).1 _
  have hpi_sum : ∑ x : ZMod (3 ^ N), stationarySyracuseMeasureC c N x = 1 := by
    rw [← Equiv.sum_comp (mulOddCEquiv c N hc)]
    have hrew : (∑ x : ZMod (3 ^ N),
        stationarySyracuseMeasureC c N (mulOddCEquiv c N hc x)) =
        ∑ x : ZMod (3 ^ N), stationarySyracuseMeasure N x :=
      Finset.sum_congr rfl fun x _ => by
        change stationarySyracuseMeasureC c N ((c : ZMod (3 ^ N)) * x) = _
        exact stationarySyracuseMeasureC_mul c N hc x
    rw [hrew, (stationarySyracuseMeasure_prob N).2]
  have hq_nn := syracuseRenewalOpC_nonneg c N _ hpi_nn
  have hq_sum : ∑ x, syracuseRenewalOpC c N (stationarySyracuseMeasureC c N) x = 1 := by
    rw [syracuseRenewalOpC_sum_eq, hpi_sum]
  have h1 := syracuseRenewalOpC_pow_eq_stationary_pi hc hN _ hpi_nn hpi_sum
  have h2 := syracuseRenewalOpC_pow_eq_stationary_pi hc hN _ hq_nn hq_sum
  have hcomm : (syracuseRenewalOpC c N)^[N] (syracuseRenewalOpC c N (stationarySyracuseMeasureC c N)) =
      syracuseRenewalOpC c N ((syracuseRenewalOpC c N)^[N] (stationarySyracuseMeasureC c N)) := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  rw [hcomm, h1] at h2
  exact h2

/-- All iterates `(syracuseRenewalOpC c N)^[m]` preserve `stationarySyracuseMeasureC c N`. -/
theorem stationarySyracuseMeasureC_iter_fixed {c : ℤ} (hc : c % 3 ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    (m : ℕ) :
    (syracuseRenewalOpC c N)^[m] (stationarySyracuseMeasureC c N) =
      stationarySyracuseMeasureC c N := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, stationarySyracuseMeasureC_fixed hc hN]

/-- `stationarySyracuseMeasureC c N` equals the multiplicative pushforward of
`stationarySyracuseMeasure N` under `z ↦ c * z`. -/
theorem stationarySyracuseMeasureC_eq_pushLaw_mul {c : ℤ} (hc : c % 3 ≠ 0) (N : ℕ) :
    stationarySyracuseMeasureC c N =
      pushLaw (stationarySyracuseMeasure N) (fun z => (c : ZMod (3 ^ N)) * z) := by
  have := base_neZero_three_pow N
  let e := mulOddCEquiv c N hc
  funext y
  unfold pushLaw
  rw [Finset.sum_eq_single (e.symm y)]
  · have hsat : (c : ZMod (3 ^ N)) * e.symm y = y := e.apply_symm_apply y
    simp only [hsat, ↓reduceIte]
    have hm := stationarySyracuseMeasureC_mul c N hc (e.symm y)
    rwa [hsat] at hm
  · intro z _ hz
    have hne : (c : ZMod (3 ^ N)) * z ≠ y := by
      intro heq
      apply hz
      exact e.injective (by change (c : ZMod (3 ^ N)) * z = (c : ZMod (3 ^ N)) * e.symm y; rw [heq]; exact (e.apply_symm_apply y).symm)
    simp only [hne, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact invariance of `topTritDeficit` under odd-`c` (`c % 3 ≠ 0`) unit scaling. -/
theorem topTritDeficit_stationarySyracuseMeasureC_eq {c : ℤ} (hc : c % 3 ≠ 0) (s : ℕ) :
    topTritDeficit s (stationarySyracuseMeasureC c (s + 1)) =
      topTritDeficit s (stationarySyracuseMeasure (s + 1)) := by
  have hpush : stationarySyracuseMeasureC c (s + 1) =
      pushLaw (stationarySyracuseMeasure (s + 1)) (fun z => (c : ZMod (3 ^ (s + 1))) * z + 0) := by
    rw [stationarySyracuseMeasureC_eq_pushLaw_mul hc (s + 1)]
    congr 1; funext z; rw [add_zero]
  rw [hpush]
  exact topTritDeficit_pushLaw_affine_unit s (stationarySyracuseMeasure (s + 1))
    (c : ZMod (3 ^ (s + 1))) 0 (isUnit_intCast_zmod_three_pow c (s + 1) hc)

/-! ## 2. Antitonicity, Block-Scale Contraction, & Multi-Scale Flattening -/

/-- Scale antitonicity of `topTritDeficit` along `stationarySyracuseMeasureC c` (`c % 3 ≠ 0`). -/
theorem topTritDeficit_stationaryC_antitone {c : ℤ} (hc : c % 3 ≠ 0) {a b : ℕ} (hab : a ≤ b) :
    topTritDeficit b (stationarySyracuseMeasureC c (b + 1)) ≤
      topTritDeficit a (stationarySyracuseMeasureC c (a + 1)) := by
  rw [topTritDeficit_stationarySyracuseMeasureC_eq hc b,
    topTritDeficit_stationarySyracuseMeasureC_eq hc a]
  exact topTritDeficit_stationary_antitone hab

/-- Unconditional odd-`c` block-scale contraction of `topTritDeficit` across `[t, 20 * t]`
for all `660 ≤ t` and all `c : ℤ` with `c % 3 ≠ 0`. -/
theorem stationarySyracuseC_block_scale_contraction {c : ℤ} (hc : c % 3 ≠ 0)
    (t : ℕ) (ht : 660 ≤ t) :
    topTritDeficit (20 * t) (stationarySyracuseMeasureC c (20 * t + 1)) ≤
      (1 - (1 / 80000 : ℝ)) * topTritDeficit t (stationarySyracuseMeasureC c (t + 1)) := by
  rw [topTritDeficit_stationarySyracuseMeasureC_eq hc (20 * t),
    topTritDeficit_stationarySyracuseMeasureC_eq hc t]
  exact stationarySyracuse_block_scale_contraction t ht

/-- Unconditional odd-`c` projective multi-scale flattening (`c`-independent constants `C_D`,
`C_L1`, `C_KL`): power-law `topTritDeficit` decay, projective `L¹` `syrTwistedDistC`
lift-difference decay at `θ = 0`, and strictly sublinear `syrUniformKL` growth. -/
theorem projective_liftDiff_multiscale_pair_gain_odd_c :
    ∃ C_D C_L1 C_KL : ℝ, 0 < C_D ∧ 0 < C_L1 ∧ 0 < C_KL ∧
      ∀ (c : ℤ), c % 3 ≠ 0 →
        (∀ s : ℕ, topTritDeficit s (stationarySyracuseMeasureC c (s + 1)) ≤
          C_D * ((s + 1 : ℕ) : ℝ) ^ (-(1 / 250000 : ℝ))) ∧
        (∀ s : ℕ, 1 ≤ s →
          ∑ w : ZMod (3 ^ (s + 1)),
            ‖syrTwistedDistC c (s + 1) 0 w -
              (1 / 3 : ℂ) * syrTwistedDistC c s 0 (projMod3Pow (s + 1) s (Nat.le_succ s) w)‖ ≤
            C_L1 * ((s + 1 : ℕ) : ℝ) ^ (-(1 / 500000 : ℝ))) ∧
        (∀ s : ℕ, 1 ≤ s →
          syrUniformKL s (stationarySyracuseMeasureC c s) ≤
            C_KL * (s : ℝ) ^ (249999 / 250000 : ℝ)) := by
  obtain ⟨C_D, C_L1, C_KL, hCD_pos, hCL1_pos, hCKL_pos, hD, hL1, hKL⟩ :=
    projective_liftDiff_multiscale_pair_gain
  refine ⟨C_D, C_L1, C_KL, hCD_pos, hCL1_pos, hCKL_pos, fun c hc => ⟨?_, ?_, ?_⟩⟩
  · intro s
    rw [topTritDeficit_stationarySyracuseMeasureC_eq hc s]
    exact hD s
  · intro s hs
    rw [← Equiv.sum_comp (mulOddCEquiv c (s + 1) hc)]
    have hrew :
        (∑ w : ZMod (3 ^ (s + 1)),
          ‖syrTwistedDistC c (s + 1) 0 (mulOddCEquiv c (s + 1) hc w) -
            (1 / 3 : ℂ) * syrTwistedDistC c s 0
              (projMod3Pow (s + 1) s (Nat.le_succ s) (mulOddCEquiv c (s + 1) hc w))‖) =
        ∑ w : ZMod (3 ^ (s + 1)),
          ‖syrTwistedDist (s + 1) 0 w -
            (1 / 3 : ℂ) * syrTwistedDist s 0 (projMod3Pow (s + 1) s (Nat.le_succ s) w)‖ :=
      Finset.sum_congr rfl fun w _ => by
        change ‖syrTwistedDistC c (s + 1) 0 ((c : ZMod (3 ^ (s + 1))) * w) -
            (1 / 3 : ℂ) * syrTwistedDistC c s 0
              (projMod3Pow (s + 1) s (Nat.le_succ s) ((c : ZMod (3 ^ (s + 1))) * w))‖ = _
        rw [syrTwistedDistC_mul c (s + 1) hc 0 w,
          projMod3Pow_mulOddC c s (s + 1) (Nat.le_succ s) w,
          syrTwistedDistC_mul c s hc 0 (projMod3Pow (s + 1) s (Nat.le_succ s) w)]
    rw [hrew]
    exact hL1 s hs
  · intro s hs
    rw [syrUniformKL_odd_c_eq c s hc]
    exact hKL s hs

/-! ## 3. Non-Vacuity, `c = 3` Collapse Sharpness, & Principal Declaration (`PT #266`) -/

/-- Exact `s = 0` evaluation for `c = 5`, `c = 3` non-unit collapse sharpness showing `c % 3 ≠ 0`
is essential for `topTritDeficit` invariance, and `3x + 5` trap-cycle compatibility (`{1, 5, 19, 23}`). -/
theorem topTritDeficit_five_eval_and_c3_sharpness :
    topTritDeficit 0 (stationarySyracuseMeasureC 5 1) = (2 / 3 : ℝ) * Real.log 2 ∧
      0 < topTritDeficit 0 (stationarySyracuseMeasureC 5 1) ∧
      topTritDeficit 0 (pushLaw (stationarySyracuseMeasure 1)
        (fun z : ZMod (3 ^ 1) => (3 : ZMod (3 ^ 1)) * z)) = Real.log 3 ∧
      topTritDeficit 0 (stationarySyracuseMeasureC 5 1) <
        topTritDeficit 0 (pushLaw (stationarySyracuseMeasure 1)
          (fun z : ZMod (3 ^ 1) => (3 : ZMod (3 ^ 1)) * z)) ∧
      (∀ x ∈ fiveTrapSet, syrOddStepC 5 x ∈ fiveTrapSet) := by
  have h1 := stationarySyracuseMeasure_one_vals
  have hbase_def : topTritDeficit 0 (stationarySyracuseMeasure 1) = (2 / 3 : ℝ) * Real.log 2 := by
    have h0_eq : condEntropy3 1 0 (Nat.le_succ 0) (stationarySyracuseMeasure 1) =
        finEntropy (stationarySyracuseMeasure 1) := by
      unfold condEntropy3
      have hfm0 : finEntropy (marginal3 1 0 (Nat.le_succ 0) (stationarySyracuseMeasure 1)) = 0 := by
        unfold finEntropy
        have hval0 : ∀ x : ZMod (3 ^ 0), x = 0 := fun x =>
          ZMod.val_injective (3 ^ 0) (by have := ZMod.val_lt x; rw [ZMod.val_zero]; omega)
        have hm0 : marginal3 1 0 (Nat.le_succ 0) (stationarySyracuseMeasure 1) 0 = 1 := by
          unfold marginal3
          have hsum : (∑ x : ZMod (3 ^ 1),
              if (x.cast : ZMod (3 ^ 0)) = 0 then stationarySyracuseMeasure 1 x else 0) =
              ∑ x : ZMod (3 ^ 1), stationarySyracuseMeasure 1 x :=
            Finset.sum_congr rfl fun x _ => by rw [hval0 (x.cast : ZMod (3 ^ 0))]; simp
          exact hsum.trans (stationarySyracuseMeasure_prob 1).2
        rw [Finset.sum_eq_single 0 (fun b _ hb => absurd (hval0 b) hb)
          (fun h => absurd (Finset.mem_univ 0) h)]
        rw [hm0]; norm_num
      rw [hfm0, sub_zero]
    have hH : finEntropy (stationarySyracuseMeasure 1) =
        Real.log 3 - (2 / 3 : ℝ) * Real.log 2 := by
      unfold finEntropy
      have hu1 : (Finset.univ : Finset (ZMod (3 ^ 1))) = {0, 1, 2} := by decide
      rw [hu1, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        h1.1, h1.2.1, h1.2.2]
      norm_num
      have hl1 : Real.log (1 / 3 : ℝ) = -Real.log 3 := by rw [one_div, Real.log_inv]
      have hl2 : Real.log (2 / 3 : ℝ) = Real.log 2 - Real.log 3 := by
        rw [Real.log_div (by norm_num) (by norm_num)]
      rw [hl1, hl2]
      ring
    unfold topTritDeficit topTritGain
    rw [h0_eq, hH]
    ring
  have h5_eval : topTritDeficit 0 (stationarySyracuseMeasureC 5 1) = (2 / 3 : ℝ) * Real.log 2 := by
    rw [topTritDeficit_stationarySyracuseMeasureC_eq (c := 5) (by decide) 0, hbase_def]
  have h5_pos : 0 < topTritDeficit 0 (stationarySyracuseMeasureC 5 1) := by
    rw [h5_eval]
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have h3_eval : topTritDeficit 0 (pushLaw (stationarySyracuseMeasure 1)
      (fun z : ZMod (3 ^ 1) => (3 : ZMod (3 ^ 1)) * z)) = Real.log 3 := by
    have hpush : pushLaw (stationarySyracuseMeasure 1)
        (fun z : ZMod (3 ^ 1) => (3 : ZMod (3 ^ 1)) * z) =
        fun x : ZMod (3 ^ 1) => if x = 0 then (1 : ℝ) else 0 := by
      funext x
      unfold pushLaw
      have h3z : (3 : ZMod (3 ^ 1)) = 0 := by decide
      simp only [h3z, zero_mul]
      by_cases hx : x = 0
      · subst hx; simp [(stationarySyracuseMeasure_prob 1).2]
      · simp [hx, Ne.symm hx]
    rw [hpush]
    unfold topTritDeficit topTritGain condEntropy3
    have hH1 : finEntropy (fun x : ZMod (3 ^ 1) => if x = 0 then (1 : ℝ) else 0) = 0 := by
      unfold finEntropy
      rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb])
        (fun h => absurd (Finset.mem_univ 0) h)]
      simp
    have hH0 : finEntropy (marginal3 1 0 (Nat.le_succ 0)
        (fun x : ZMod (3 ^ 1) => if x = 0 then (1 : ℝ) else 0)) = 0 := by
      unfold finEntropy
      have hval0 : ∀ x : ZMod (3 ^ 0), x = 0 := fun x =>
        ZMod.val_injective (3 ^ 0) (by have := ZMod.val_lt x; rw [ZMod.val_zero]; omega)
      have hm0 : marginal3 1 0 (Nat.le_succ 0)
          (fun x : ZMod (3 ^ 1) => if x = 0 then (1 : ℝ) else 0) 0 = 1 := by
        unfold marginal3
        have hsum : (∑ x : ZMod (3 ^ 1),
            if (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ 0)) (ZMod (3 ^ 0))) x = 0
            then (fun x : ZMod (3 ^ 1) => if x = 0 then (1 : ℝ) else 0) x else 0) =
            ∑ x : ZMod (3 ^ 1), if x = 0 then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun x _ => by
            rw [hval0 (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ 0)) (ZMod (3 ^ 0)) x)]; simp
        exact hsum.trans (by simp)
      rw [Finset.sum_eq_single 0 (fun b _ hb => absurd (hval0 b) hb)
        (fun h => absurd (Finset.mem_univ 0) h)]
      rw [hm0]; norm_num
    rw [hH1, hH0, sub_self, sub_zero]
  have hlt : topTritDeficit 0 (stationarySyracuseMeasureC 5 1) <
      topTritDeficit 0 (pushLaw (stationarySyracuseMeasure 1)
        (fun z : ZMod (3 ^ 1) => (3 : ZMod (3 ^ 1)) * z)) := by
    rw [h5_eval, h3_eval]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_lt_3 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  exact ⟨h5_eval, h5_pos, h3_eval, hlt, syrOddStepC_five_trap_cycles_inv.2.2.2.2⟩

/-- **PT `#266` (`odd_c_projective_renewal_and_multiscale_decay_core`):**
Unified odd-`c` (`c % 3 ≠ 0`) lift of `ProjectiveRenewalMixtureBase` and
`ProjectiveLiftMultiScaleDecayBridge` (`#216`), combining stationary fixed-point invariance,
`topTritDeficit` unit invariance, antitonicity, `(1 - 1 / 80000)` block-scale contraction for
`660 ≤ t`, `c`-independent power-law `topTritDeficit` / projective `L¹` `syrTwistedDistC` /
sublinear `syrUniformKL` bounds, `c = 5` evaluation and `c = 3` sharpness, `3x + 5` trap-cycle
compatibility, and `collatz_conjecture_closed = false`. -/
theorem odd_c_projective_renewal_and_multiscale_decay_core :
    (∀ (c : ℤ), c % 3 ≠ 0 → ∀ (N m : ℕ), 1 ≤ N →
      (syracuseRenewalOpC c N)^[m] (stationarySyracuseMeasureC c N) =
        stationarySyracuseMeasureC c N) ∧
    (∀ (c : ℤ), c % 3 ≠ 0 → ∀ (s : ℕ),
      topTritDeficit s (stationarySyracuseMeasureC c (s + 1)) =
        topTritDeficit s (stationarySyracuseMeasure (s + 1))) ∧
    (∀ (c : ℤ), c % 3 ≠ 0 → ∀ (t : ℕ), 660 ≤ t →
      topTritDeficit (20 * t) (stationarySyracuseMeasureC c (20 * t + 1)) ≤
        (1 - (1 / 80000 : ℝ)) * topTritDeficit t (stationarySyracuseMeasureC c (t + 1))) ∧
    (∃ C_D C_L1 C_KL : ℝ, 0 < C_D ∧ 0 < C_L1 ∧ 0 < C_KL ∧
      ∀ (c : ℤ), c % 3 ≠ 0 →
        (∀ s : ℕ, topTritDeficit s (stationarySyracuseMeasureC c (s + 1)) ≤
          C_D * ((s + 1 : ℕ) : ℝ) ^ (-(1 / 250000 : ℝ))) ∧
        (∀ s : ℕ, 1 ≤ s →
          ∑ w : ZMod (3 ^ (s + 1)),
            ‖syrTwistedDistC c (s + 1) 0 w -
              (1 / 3 : ℂ) * syrTwistedDistC c s 0 (projMod3Pow (s + 1) s (Nat.le_succ s) w)‖ ≤
            C_L1 * ((s + 1 : ℕ) : ℝ) ^ (-(1 / 500000 : ℝ))) ∧
        (∀ s : ℕ, 1 ≤ s →
          syrUniformKL s (stationarySyracuseMeasureC c s) ≤
            C_KL * (s : ℝ) ^ (249999 / 250000 : ℝ))) ∧
    (topTritDeficit 0 (stationarySyracuseMeasureC 5 1) = (2 / 3 : ℝ) * Real.log 2 ∧
      topTritDeficit 0 (stationarySyracuseMeasureC 5 1) <
        topTritDeficit 0 (pushLaw (stationarySyracuseMeasure 1)
          (fun z : ZMod (3 ^ 1) => (3 : ZMod (3 ^ 1)) * z)) ∧
      (∀ x ∈ fiveTrapSet, syrOddStepC 5 x ∈ fiveTrapSet)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun _ hc _ m hN => stationarySyracuseMeasureC_iter_fixed hc hN m,
   fun _ hc s => topTritDeficit_stationarySyracuseMeasureC_eq hc s,
   fun _ hc t ht => stationarySyracuseC_block_scale_contraction hc t ht,
   projective_liftDiff_multiscale_pair_gain_odd_c,
   ⟨topTritDeficit_five_eval_and_c3_sharpness.1,
    topTritDeficit_five_eval_and_c3_sharpness.2.2.2.1,
    topTritDeficit_five_eval_and_c3_sharpness.2.2.2.2⟩,
   ⟨false, rfl⟩⟩

end

end PostTaoBridge.OddCProjectiveRenewalDecayCore

/- APAF Bioinformatics | OddCProjectiveRenewalDecayCore.lean | Approved | 2026-12-26 -/
