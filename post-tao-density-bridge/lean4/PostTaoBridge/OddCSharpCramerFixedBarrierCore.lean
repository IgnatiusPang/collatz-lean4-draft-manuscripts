/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import PostTaoBridge.OddCShaikFixedBarrierCore

/-!
# Odd-`c` Sharp Terras/Cramer Fixed-Barrier Base-Window Theorem (`PT-327`, Wave 102)

Unconditional, standalone, `MeasureTheory`-free, `PT #298`-free sharpening of the odd-`c`
fixed-barrier linear-in-`M` failure bound (`PT #325`), eliminating both Shaik's fixed
tolerance bottleneck `fbEta = 1 / 16` and the `fbRate / 2` halving loss.

## Main Results
1. Parametric sharp linear-in-`M` bound (`fixedBarrier_failure_count_linear_sharp_odd_c`)
   for all odd `c >= 1` (`3 ∤ c`), rational `r ∈ (a0, 1)`, `eta ∈ (0, r - a0)`, `lambda ∈ (0, 1)`,
   and `b' ∈ (0, min (binaryBarrierRate (adjustableBarrierDisplacement lambda eta)) (Real.log 2))`.
2. Full Terras/Cramer ceiling `cramerFixedBarrierCeiling := binaryBarrierRate (1 / logTwoThree - 1 / 2)`
   (`≈ 0.034688185`), `cramerPowerSavingCeiling := cramerFixedBarrierCeiling / Real.log 2`
   (`≈ 0.050044473`), and unconditional `∀ eps > 0` bound (`fixedBarrier_failure_count_cramer_eps_odd_c`).
3. Explicit machine-checked rate `cBSharpConcrete := 33 / 1000` (pure kernel proof) proving
   `80 * fbFixedRate < cBSharpConcrete < cramerFixedBarrierCeiling` via `Real.log_two_gt_d9`,
   `2 ^ 19 < 3 ^ 12`, `2 ^ 58 < 5 ^ 25`, Gibbs KL inequality, and quadratic entropy bound.
4. Optimal stitching algebra (`rate_to_N0_sharp`, `optimalStitchRate`, `optimal_stitch_balance`,
   `optimal_stitch_combined_exponent`) and literal `collatzStep` bridge (`col_orbit_subset_shortcut`).
5. Non-vacuity and foil witnesses (`3x + 1`, `3x + 5` at `19, 23, 187, 347`, `3x - 1` at `5`,
   `5x + 1` at `13`, `c = 3` degeneracy) and bundled `odd_c_sharp_cramer_fixed_barrier_core`.

## External Attribution
- Hiroyuki Nashida (`doi:10.5281/zenodo.22986670`, `doi:10.5281/zenodo.22986677`, tag `r8`).
- Idris Ali Shaik (`SSRN 7290240`, `aiXiv:2610.02411`, `FirstPassageLinearTransport`).
- Lech Mazur (`aiXiv:2609.01706`, ProofAtlas / `Erdos1135`).
- Jaan Allikvere (`doi:10.5281/zenodo.21499244`).
- Naoufal El Jaouhari (`doi:10.5281/zenodo.23377671`, `doi:10.5281/zenodo.24143728`).
- Terence Tao (`arXiv:1909.03562`).

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
-/

namespace PostTaoBridge.OddCSharpCramerFixedBarrierCore

open Filter
open scoped BigOperators Real
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCShaikParityAndAffineBase
open PostTaoBridge.OddCShaikEntropyBarrierBase
open PostTaoBridge.OddCShaikEnvelopeBase
open PostTaoBridge.OddCShaikLossTransportBase
open PostTaoBridge.OddCShaikRecertificationBase
open PostTaoBridge.OddCShaikFixedBarrierCore

noncomputable section

/-! ## 1. Parametric Sharp Fixed-Barrier Linear-in-`M` Theorem (All Odd `c ≥ 1`, `3 ∤ c`) -/

/-- Elementary quadratic-vs-exponential bound `q * q ≤ 2 ^ q` for all `q ≥ 4`. -/
theorem sq_le_two_pow_of_ge_four {q : ℕ} (hq : 4 ≤ q) : q * q ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; nlinarith [show 2 * k + 1 ≤ k * k by nlinarith]

/-- General odd-`c` reverse-loss smallness for any positive rational contraction ratio `r`. -/
theorem rank_budget_small_c_general (c : ℕ) {r : ℚ} (hr : 0 < r) :
    ∃ q0 : ℕ, ∀ q : ℕ, q0 ≤ q →
      (((c : ℚ) * ((q + 2 : ℕ) : ℚ) / r) / ((2 ^ q : ℕ) : ℚ)) ≤ 1 / 3 := by
  let m : ℕ := Nat.ceil (6 * (c : ℚ) / r)
  refine ⟨max 4 m, fun q hq => ?_⟩
  have hcm : 6 * (c : ℚ) / r ≤ (q : ℚ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 4 m).trans hq : (m : ℚ) ≤ q)
  have hq2 : ((q + 2 : ℕ) : ℚ) ≤ 2 * (q : ℚ) := by
    exact_mod_cast (show q + 2 ≤ 2 * q by have := (le_max_left 4 m).trans hq; omega)
  have hsq : (q : ℚ) * (q : ℚ) ≤ ((2 ^ q : ℕ) : ℚ) := by
    exact_mod_cast sq_le_two_pow_of_ge_four ((le_max_left 4 m).trans hq)
  have hnum : 3 * ((c : ℚ) * ((q + 2 : ℕ) : ℚ) / r) ≤ ((2 ^ q : ℕ) : ℚ) :=
    calc 3 * ((c : ℚ) * ((q + 2 : ℕ) : ℚ) / r)
        ≤ 3 * ((c : ℚ) * (2 * (q : ℚ)) / r) := by have : (0 : ℚ) ≤ c := Nat.cast_nonneg c; gcongr
      _ = (6 * (c : ℚ) / r) * (q : ℚ) := by ring
      _ ≤ (q : ℚ) * (q : ℚ) := mul_le_mul_of_nonneg_right hcm (Nat.cast_nonneg q)
      _ ≤ ((2 ^ q : ℕ) : ℚ) := hsq
  rw [div_le_iff₀ (by positivity : (0 : ℚ) < ((2 ^ q : ℕ) : ℚ))]; linarith

/-- Positivity of `binaryBarrierRate t` for every `0 < t`. -/
theorem binaryBarrierRate_pos {t : ℝ} (ht0 : 0 < t) : 0 < binaryBarrierRate t := by
  unfold binaryBarrierRate; apply sub_pos.mpr; rw [Real.binEntropy_lt_log_two]; linarith

open scoped Classical in
/-- Timed parametric sharp fixed-barrier linear-in-`M` bound for all odd `c ≥ 1` with `3 ∤ c`. -/
theorem fixedBarrier_failure_count_timed_sharp_odd_c
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (r : ℚ) (hr0 : a0 < (r : ℝ)) (hr1 : (r : ℝ) < 1)
    (eta : ℝ) (heta0 : 0 < eta) (hetaGap : eta < (r : ℝ) - a0)
    (lambda : ℝ) (hlam0 : 0 < lambda) (hlam1 : lambda < 1)
    (b' : ℝ) (hb'0 : 0 < b')
    (hb'lt : b' < min (binaryBarrierRate (adjustableBarrierDisplacement lambda eta)) (Real.log 2)) :
    ∃ C : ℝ, 0 < C ∧ ∃ L0 : ℕ, ∀ L M : ℕ, L0 ≤ L → L ≤ M →
      (((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
          (fun n => ∀ k : ℕ, k ≤ Nat.ceil (1 / (1 - (r : ℝ))) * M →
            2 ^ L ≤ (collatzShortcutC c)^[k] n)).card : ℝ)
        ≤ C * 2 ^ M * ((M : ℝ) + 1) * Real.exp (-(b' * L)) := by
  have _ := hc3
  have hrposQ : (0 : ℚ) < r := by exact_mod_cast (a0_pos.trans hr0)
  have hrposR : (0 : ℝ) < (r : ℝ) := a0_pos.trans hr0
  have hetaA0 : eta < a0 := by unfold a0 at *; linarith [logTwoThree_one_lt]
  obtain ⟨p⟩ := exists_stageSetup_minimal hr0 hr1 heta0 hetaGap
  set b : ℝ := binaryBarrierRate (adjustableBarrierDisplacement lambda eta)
  have hbb' : b' < b := lt_of_lt_of_le hb'lt (min_le_left _ _)
  have hc2 : b' < Real.log 2 := lt_of_lt_of_le hb'lt (min_le_right _ _)
  have hb0 : 0 < b := lt_trans hb'0 hbb'
  obtain ⟨q0, hq0⟩ := rank_budget_small_c_general c hrposQ
  obtain ⟨L1, hL1⟩ := eventually_atTop.1
    (eventually_interval_card_landingBadC_adjustable_le hc hlam0.le hlam1 heta0 hetaA0)
  obtain ⟨M1, hM1⟩ := eventually_atTop.1
    (eventually_card_shellInitialWindowBad_adjustable_le_c hc hlam0.le hlam1 heta0 hetaA0)
  set hmul : ℕ := Nat.ceil (1 / (1 - (r : ℝ)))
  have hgap : (0 : ℝ) < 1 - (r : ℝ) := sub_pos.mpr hr1
  have hhmul_pos : 0 < (hmul : ℝ) := lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
  set P : ℝ := terminalTailPrefactor b b' b'
  have hP : 0 < P := terminalTailPrefactor_pos hb'0 hbb' hb'0 hc2
  set K : ℝ := 1 + 6 * (c : ℝ) / (r : ℝ)
  have hK : 0 < K := by positivity
  refine ⟨2 + (hmul : ℝ) * K * P, by positivity, max (max p.M0 L1) (max M1 (max 1 q0)), ?_⟩
  intro L M hL0 hLM
  have hLp : p.M0 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL0
  have hLL1 : L1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL0
  have hMM1 : M1 ≤ M := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL0) hLM
  have hLone : 1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL0
  have hLq0 : q0 ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL0
  have hH : (M : ℝ) ≤ (1 - (r : ℝ)) * ((hmul * M : ℕ) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (Nat.le_ceil (1 / (1 - (r : ℝ)))) hgap.le
    rw [mul_one_div_cancel hgap.ne'] at h1
    push_cast; linarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) M)]
  have hsub := neverBelow_subset_failure_c hc (eta := eta) p hLM hLp hLone hH
  have hcard :
      (((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
          (fun n => ∀ k : ℕ, k ≤ hmul * M → 2 ^ L ≤ (collatzShortcutC c)^[k] n)).card : ℝ) ≤
        ((shellInitialWindowBadC c M eta).card : ℝ) +
          ((generatedFirstBadSourcesC c M L (M - 1) (hmul * M) r eta).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  set E : ℝ := Real.exp (-(b' * (L : ℝ)))
  have hE : 0 < E := Real.exp_pos _
  have hpowM : (0 : ℝ) < 2 ^ M := by positivity
  have hA : ((shellInitialWindowBadC c M eta).card : ℝ) ≤ 2 * 2 ^ M * E := by
    have hexp : Real.exp (-((M : ℝ) * b)) ≤ E := by
      apply Real.exp_le_exp.mpr
      have hLMR : (L : ℝ) ≤ M := by exact_mod_cast hLM
      nlinarith [Nat.cast_nonneg (α := ℝ) L, hb0]
    calc _ ≤ (2 : ℝ) ^ (M + 1) * E := (hM1 M hMM1).trans (mul_le_mul_of_nonneg_left hexp (by positivity))
      _ = 2 * 2 ^ M * E := by rw [pow_succ]; ring
  have hB : ((generatedFirstBadSourcesC c M L (M - 1) (hmul * M) r eta).card : ℝ) ≤
      2 ^ M * ((hmul : ℝ) * (M : ℝ) * K * P * E) := by
    have hsmall : ∀ q ∈ Finset.Icc L (M - 1),
        (((c : ℚ) * ((q + 2 : ℕ) : ℚ) / r) / ((2 ^ q : ℕ) : ℚ)) ≤ 1 / 3 :=
      fun q hq => hq0 q (hLq0.trans (Finset.mem_Icc.mp hq).1)
    have hprof := generatedFirstBadSourcesC_density_terminalProfile
      (c := c) (M := M) (L := L) (U := M - 1) (H := hmul * M) (r := r) (t := eta)
      hc hrposQ (by omega) hLone hsmall (hL1 L hLL1 (M - 1)) hb'0 hbb' hb'0 hc2
    have htail : terminalTailBound b b' b' L ≤ P * E := by
      simpa only [min_self] using terminalTailBound_le_minRate hb'0 hbb' hb'0 hc2 L
    have hdens : ((generatedFirstBadSourcesC c M L (M - 1) (hmul * M) r eta).card : ℝ) /
        (2 : ℝ) ^ M ≤ (hmul : ℝ) * (M : ℝ) * K * P * E :=
      calc _ ≤ ((hmul * M : ℕ) : ℝ) * K * terminalTailBound b b' b' L := hprof
        _ ≤ ((hmul * M : ℕ) : ℝ) * K * (P * E) :=
          mul_le_mul_of_nonneg_left htail (mul_nonneg (Nat.cast_nonneg _) hK.le)
        _ = (hmul : ℝ) * (M : ℝ) * K * P * E := by push_cast; ring
    rw [div_le_iff₀ hpowM] at hdens; linarith
  have hfinal : 2 * 2 ^ M * E + 2 ^ M * ((hmul : ℝ) * (M : ℝ) * K * P * E) ≤
      (2 + (hmul : ℝ) * K * P) * 2 ^ M * ((M : ℝ) + 1) * E := by
    nlinarith [show 0 ≤ (2 ^ M * E) * (2 * (M : ℝ) + (hmul : ℝ) * K * P) by positivity]
  exact hcard.trans ((add_le_add hA hB).trans hfinal)

open scoped Classical in
/-- Untimed parametric sharp fixed-barrier linear-in-`M` bound for all odd `c ≥ 1`, `3 ∤ c`. -/
theorem fixedBarrier_failure_count_linear_sharp_odd_c
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (r : ℚ) (hr0 : a0 < (r : ℝ)) (hr1 : (r : ℝ) < 1)
    (eta : ℝ) (heta0 : 0 < eta) (hetaGap : eta < (r : ℝ) - a0)
    (lambda : ℝ) (hlam0 : 0 < lambda) (hlam1 : lambda < 1)
    (b' : ℝ) (hb'0 : 0 < b')
    (hb'lt : b' < min (binaryBarrierRate (adjustableBarrierDisplacement lambda eta)) (Real.log 2)) :
    ∃ C : ℝ, 0 < C ∧ ∃ L0 : ℕ, ∀ L M : ℕ, L0 ≤ L → L ≤ M →
      (((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
          (fun n => ∀ k : ℕ, 2 ^ L ≤ (collatzShortcutC c)^[k] n)).card : ℝ)
        ≤ C * 2 ^ M * ((M : ℝ) + 1) * Real.exp (-(b' * L)) := by
  obtain ⟨C, hC, L0, h⟩ := fixedBarrier_failure_count_timed_sharp_odd_c hc hc3 r hr0 hr1
    eta heta0 hetaGap lambda hlam0 hlam1 b' hb'0 hb'lt
  refine ⟨C, hC, L0, fun L M hL hLM => ?_⟩
  have hsub :
      ((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
          (fun n => ∀ k : ℕ, 2 ^ L ≤ (collatzShortcutC c)^[k] n)) ⊆
        ((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
          (fun n => ∀ k : ℕ, k ≤ Nat.ceil (1 / (1 - (r : ℝ))) * M →
            2 ^ L ≤ (collatzShortcutC c)^[k] n)) := fun n hn => by
    rw [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, fun k _ => hn.2 k⟩
  exact (by exact_mod_cast Finset.card_le_card hsub :
    (((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
        (fun n => ∀ k : ℕ, 2 ^ L ≤ (collatzShortcutC c)^[k] n)).card : ℝ) ≤
      (((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
        (fun n => ∀ k : ℕ, k ≤ Nat.ceil (1 / (1 - (r : ℝ))) * M →
          2 ^ L ≤ (collatzShortcutC c)^[k] n)).card : ℝ)).trans (h L M hL hLM)

/-! ## 2. Full Terras/Cramer Asymptotic Ceiling (`∀ eps > 0`) -/

/-- Exact Terras/Cramer exponential rate `ln 2 - H_2(1 / log_2 3)` (`≈ 0.034688185`). -/
def cramerFixedBarrierCeiling : ℝ := binaryBarrierRate (1 / logTwoThree - 1 / 2)

/-- Exact Terras/Cramer power-saving exponent `1 - h_2(1 / log_2 3)` (`≈ 0.050044473`). -/
def cramerPowerSavingCeiling : ℝ := cramerFixedBarrierCeiling / Real.log 2

theorem cramerDisplacement_pos : 0 < 1 / logTwoThree - 1 / 2 := by
  linarith [one_div_lt_one_div_of_lt logTwoThree_pos (by linarith [a0_lt_one, show a0 = logTwoThree / 2 from rfl] : logTwoThree < 2)]
theorem cramerDisplacement_lt_half : 1 / logTwoThree - 1 / 2 < 1 / 2 := by
  linarith [(div_lt_one logTwoThree_pos).mpr logTwoThree_one_lt]
theorem cramerFixedBarrierCeiling_pos : 0 < cramerFixedBarrierCeiling :=
  binaryBarrierRate_pos cramerDisplacement_pos
theorem cramerFixedBarrierCeiling_lt_log_two : cramerFixedBarrierCeiling < Real.log 2 := by
  unfold cramerFixedBarrierCeiling binaryBarrierRate
  linarith [Real.binEntropy_pos (by linarith [cramerDisplacement_pos] : 0 < 1 / 2 + (1 / logTwoThree - 1 / 2))
    (by linarith [cramerDisplacement_lt_half] : 1 / 2 + (1 / logTwoThree - 1 / 2) < 1)]
theorem cramerPowerSavingCeiling_pos : 0 < cramerPowerSavingCeiling :=
  div_pos cramerFixedBarrierCeiling_pos (Real.log_pos (by norm_num))
theorem cramerPowerSavingCeiling_lt_one : cramerPowerSavingCeiling < 1 := by
  rw [cramerPowerSavingCeiling, div_lt_one (Real.log_pos (by norm_num))]; exact cramerFixedBarrierCeiling_lt_log_two

/-- Left-limit approach to the full Terras/Cramer ceiling using admissible parameters. -/
theorem exists_sharp_params_approaching_cramer {eps : ℝ} (heps0 : 0 < eps) :
    ∃ (r : ℚ) (eta lambda : ℝ),
      a0 < (r : ℝ) ∧ (r : ℝ) < 1 ∧ 0 < eta ∧ eta < (r : ℝ) - a0 ∧
      0 < lambda ∧ lambda < 1 ∧
      cramerFixedBarrierCeiling - eps <
        min (binaryBarrierRate (adjustableBarrierDisplacement lambda eta)) (Real.log 2) := by
  set dStar : ℝ := 1 / logTwoThree - 1 / 2
  have hdStar0 : 0 < dStar := cramerDisplacement_pos
  have hcont_be : Continuous Real.binEntropy := by
    have : Real.binEntropy = fun p => Real.negMulLog p + Real.negMulLog (1 - p) := by
      ext p; simp [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    rw [this]; exact Real.continuous_negMulLog.add (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))
  have hcont : Continuous binaryBarrierRate :=
    continuous_const.sub (hcont_be.comp (continuous_const.add continuous_id))
  obtain ⟨delta, hdelta0, hdelta⟩ := Metric.continuousAt_iff.mp hcont.continuousAt eps heps0
  set d : ℝ := (max 0 (dStar - delta) + dStar) / 2
  have hd_gt : max 0 (dStar - delta) < d := by dsimp only [d]; linarith [max_lt hdStar0 (by linarith : dStar - delta < dStar)]
  have hd0 : 0 < d := lt_of_le_of_lt (le_max_left _ _) hd_gt
  have hd_lt : d < dStar := by dsimp only [d]; linarith [max_lt hdStar0 (by linarith : dStar - delta < dStar)]
  have hrate_close : cramerFixedBarrierCeiling - eps < binaryBarrierRate d := by
    have hd' := hdelta (show dist d dStar < delta by
      rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [lt_of_le_of_lt (le_max_right _ _) hd_gt])
    rw [Real.dist_eq] at hd'; unfold cramerFixedBarrierCeiling; linarith [(abs_lt.mp hd').1]
  set s : ℝ := d * logTwoThree
  have hs0 : 0 < s := mul_pos hd0 logTwoThree_pos
  have hs_lt : s < 1 - a0 := by
    have hcalc : dStar * logTwoThree = 1 - a0 := by
      dsimp only [dStar]; unfold a0; field_simp [logTwoThree_pos.ne']
    rw [← hcalc]; exact mul_lt_mul_of_pos_right hd_lt logTwoThree_pos
  obtain ⟨r, hrlo, hrhi⟩ := exists_rat_btwn (show a0 + s < 1 by linarith)
  set eta : ℝ := (s + ((r : ℝ) - a0)) / 2
  have hs_eta : s < eta := by dsimp only [eta]; linarith
  have heta0 : 0 < eta := lt_trans hs0 hs_eta
  have hetaGap : eta < (r : ℝ) - a0 := by dsimp only [eta]; linarith
  set lambda : ℝ := s / eta
  have hdisp : adjustableBarrierDisplacement lambda eta = d := by
    unfold adjustableBarrierDisplacement
    rw [show lambda = s / eta from rfl, div_mul_cancel₀ _ heta0.ne',
      show s = d * logTwoThree from rfl, mul_div_cancel_right₀ _ logTwoThree_pos.ne']
  refine ⟨r, eta, lambda, by linarith, hrhi, heta0, hetaGap, div_pos hs0 heta0,
    (div_lt_one heta0).mpr hs_eta, ?_⟩
  rw [hdisp]; exact lt_min hrate_close (by linarith [cramerFixedBarrierCeiling_lt_log_two])

open scoped Classical in
/-- Unconditional linear-in-`M` fixed-barrier bound approaching the full Terras/Cramer ceiling. -/
theorem fixedBarrier_failure_count_cramer_eps_odd_c
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    {eps : ℝ} (heps0 : 0 < eps) (hepsC : eps < cramerFixedBarrierCeiling) :
    ∃ C : ℝ, 0 < C ∧ ∃ L0 : ℕ, ∀ L M : ℕ, L0 ≤ L → L ≤ M →
      (((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
          (fun n => ∀ k : ℕ, 2 ^ L ≤ (collatzShortcutC c)^[k] n)).card : ℝ)
        ≤ C * 2 ^ M * ((M : ℝ) + 1) * Real.exp (-((cramerFixedBarrierCeiling - eps) * L)) := by
  obtain ⟨r, eta, lambda, hr0, hr1, heta0, hetaGap, hlam0, hlam1, hmin⟩ :=
    exists_sharp_params_approaching_cramer heps0
  exact fixedBarrier_failure_count_linear_sharp_odd_c hc hc3 r hr0 hr1 eta heta0 hetaGap
    lambda hlam0 hlam1 (cramerFixedBarrierCeiling - eps) (sub_pos.mpr hepsC) hmin

/-! ## 3. Explicit Concrete Rate (`33 / 1000 > 80 * fbFixedRate`, Pure Kernel Proof) -/

/-- Explicit rational concrete rate strictly between `80 * fbFixedRate` and `cramerFixedBarrierCeiling`. -/
def cBSharpConcrete : ℝ := 33 / 1000

theorem cBSharpConcrete_pos : 0 < cBSharpConcrete := by unfold cBSharpConcrete; norm_num

/-- Sharp rational lower bound `19 / 12 < logTwoThree` from `2 ^ 19 < 3 ^ 12`. -/
theorem logTwoThree_gt_nineteen_twelfths : (19 / 12 : ℝ) < logTwoThree := by
  unfold logTwoThree; rw [lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  have h : Real.log ((2 : ℝ) ^ 19) < Real.log ((3 : ℝ) ^ 12) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith

/-- Sharp rational lower bound `58 / 25 < log 5 / log 2` from `2 ^ 58 < 5 ^ 25`. -/
theorem logTwoFive_gt_fiftyeight_twentyfifths : (58 / 25 : ℝ) < Real.log 5 / Real.log 2 := by
  rw [lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  have h : Real.log ((2 : ℝ) ^ 58) < Real.log ((5 : ℝ) ^ 25) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith

/-- Elementary Gibbs / KL lower bound on `binaryBarrierRate (p - 1 / 2)`. -/
theorem binaryBarrierRate_ge_kl_rational {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    Real.log 2 + p * Real.log q + (1 - p) * Real.log (1 - q) ≤ binaryBarrierRate (p - 1 / 2) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hsum : p * Real.log (q / p) + (1 - p) * Real.log ((1 - q) / (1 - p)) ≤ 0 := by
    have hm1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq0 hp0)) hp0.le
    have hm2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos h1q h1p)) h1p.le
    have heq : p * (q / p - 1) + (1 - p) * ((1 - q) / (1 - p) - 1) = 0 := by
      field_simp [hp0.ne', h1p.ne']; ring
    linarith
  rw [Real.log_div hq0.ne' hp0.ne', Real.log_div h1q.ne' h1p.ne'] at hsum
  unfold binaryBarrierRate Real.binEntropy
  rw [show (1 / 2 : ℝ) + (p - 1 / 2) = p by ring, Real.log_inv, Real.log_inv]; linarith

/-- Machine-checked lower bound `33 / 1000 < cramerFixedBarrierCeiling` via `q = 5 / 8`. -/
theorem cBSharpConcrete_lt_cramerFixedBarrierCeiling : cBSharpConcrete < cramerFixedBarrierCeiling := by
  set t : ℝ := logTwoThree
  set p : ℝ := 1 / t
  have ht_lo : (19 / 12 : ℝ) < t := logTwoThree_gt_nineteen_twelfths
  have ht_pos : 0 < t := logTwoThree_pos
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := (div_lt_one ht_pos).mpr logTwoThree_one_lt
  have hkl := binaryBarrierRate_ge_kl_rational hp0 hp1 (q := 5 / 8) (by norm_num) (by norm_num)
  have hrew : Real.log 2 + p * Real.log (5 / 8) + (1 - p) * Real.log (1 - 5 / 8) =
      (t - 3 + (Real.log 5 / Real.log 2) / t) * Real.log 2 := by
    have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    have hl3 : Real.log 3 = t * Real.log 2 := by
      dsimp only [t]; unfold logTwoThree; field_simp [hl2]
    have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]; norm_num
    rw [show (1 : ℝ) - 5 / 8 = 3 / 8 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num), h8, hl3]
    dsimp only [p]; field_simp [ht_pos.ne', hl2]; ring
  have hmono : (19 / 12 : ℝ) - 3 + (58 / 25 : ℝ) / (19 / 12) ≤
      t - 3 + (Real.log 5 / Real.log 2) / t := by
    have hl5 := div_le_div_of_nonneg_right logTwoFive_gt_fiftyeight_twentyfifths.le ht_pos.le
    have hdiff : (t - 3 + (58 / 25 : ℝ) / t) - ((19 / 12 : ℝ) - 3 + (58 / 25 : ℝ) / (19 / 12)) =
        (t - 19 / 12) * (t * (19 / 12) - 58 / 25) / (t * (19 / 12)) := by
      field_simp [ht_pos.ne']; ring
    have hnn : 0 ≤ (t - 19 / 12) * (t * (19 / 12) - 58 / 25) / (t * (19 / 12)) :=
      div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)
    linarith
  have hl2_gt : (693147180 / 1000000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnum : cBSharpConcrete < ((19 / 12 : ℝ) - 3 + (58 / 25 : ℝ) / (19 / 12)) * Real.log 2 := by
    unfold cBSharpConcrete
    have : (0 : ℝ) < (19 / 12 : ℝ) - 3 + (58 / 25 : ℝ) / (19 / 12) := by norm_num
    nlinarith
  have hfin := mul_le_mul_of_nonneg_right hmono (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  rw [hrew] at hkl
  change cBSharpConcrete < binaryBarrierRate (p - 1 / 2)
  linarith

/-- Symmetric expression for `binaryBarrierRate (u / 2)`. -/
theorem binaryBarrierRate_half_eq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    binaryBarrierRate (u / 2) =
      ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) / 2 := by
  have hp : 0 < 1 + u := by linarith
  have hm : 0 < 1 - u := by linarith
  unfold binaryBarrierRate Real.binEntropy
  rw [show (1 / 2 : ℝ) + u / 2 = (1 + u) / 2 by ring,
    show 1 - (1 + u) / 2 = (1 - u) / 2 by ring, Real.log_inv, Real.log_inv,
    Real.log_div hp.ne' (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_div hm.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-- Sharp quadratic upper bound on `binaryBarrierRate (u / 2)` for `0 ≤ u ≤ c < 1`. -/
theorem binaryBarrierRate_le_quad_div {u c : ℝ}
    (hu0 : 0 ≤ u) (huc : u ≤ c) (hc1 : c < 1) :
    binaryBarrierRate (u / 2) ≤ u ^ 2 / (2 * (1 - c ^ 2)) := by
  have hc0 : 0 ≤ c := hu0.trans huc
  have hdenom : 0 < 1 - c ^ 2 := by nlinarith
  let g : ℝ → ℝ := fun x => ((1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x)) / 2
  let h : ℝ → ℝ := fun x => x ^ 2 / (2 * (1 - c ^ 2)) - g x
  let h1 : ℝ → ℝ := fun x => x / (1 - c ^ 2) - (Real.log (1 + x) - Real.log (1 - x)) / 2
  have hh1_deriv : ∀ x ∈ Set.Icc 0 c,
      HasDerivAt h1 (1 / (1 - c ^ 2) - (1 / (1 + x) + 1 / (1 - x)) / 2) x := by
    intro x hx
    have hpx : (1 + x) ≠ 0 := by linarith [hx.1]
    have hmx : (1 - x) ≠ 0 := by linarith [hx.2, hc1]
    have d1 : HasDerivAt (fun x : ℝ => x / (1 - c ^ 2)) (1 / (1 - c ^ 2)) x :=
      (hasDerivAt_id x).div_const _
    have d2 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x :=
      ((Real.hasDerivAt_log hpx).comp x ((hasDerivAt_id x).const_add 1)).congr_deriv (by ring)
    have d3 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - x)) x :=
      ((Real.hasDerivAt_log hmx).comp x ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))).congr_deriv (by ring)
    have d4 : HasDerivAt (fun x : ℝ => (Real.log (1 + x) - Real.log (1 - x)) / 2)
        ((1 / (1 + x) + 1 / (1 - x)) / 2) x :=
      ((d2.sub d3).div_const 2).congr_deriv (by ring)
    exact d1.sub d4
  have hh1_mono : MonotoneOn h1 (Set.Icc 0 c) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 c)
      (fun x hx => (hh1_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hh1_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx' := interior_subset hx; rw [(hh1_deriv x hx').deriv]
        have hpx : 0 < 1 + x := by linarith [hx'.1]
        have hmx : 0 < 1 - x := by linarith [hx'.2, hc1]
        rw [show (1 / (1 + x) + 1 / (1 - x)) / 2 = 1 / (1 - x ^ 2) by
          field_simp [hpx.ne', hmx.ne', show (1 - x ^ 2) ≠ 0 by nlinarith]; ring, sub_nonneg]
        exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith [hx'.1, hx'.2]))
  have hh_deriv : ∀ x ∈ Set.Icc 0 c, HasDerivAt h (h1 x) x := by
    intro x hx
    have hpx : (1 + x) ≠ 0 := by linarith [hx.1]
    have hmx : (1 - x) ≠ 0 := by linarith [hx.2, hc1]
    have dsq : HasDerivAt (fun x : ℝ => x ^ 2 / (2 * (1 - c ^ 2))) (x / (1 - c ^ 2)) x :=
      ((hasDerivAt_pow 2 x).div_const (2 * (1 - c ^ 2))).congr_deriv (by field_simp [hdenom.ne']; ring)
    have dp : HasDerivAt (fun x : ℝ => 1 + x) 1 x := (hasDerivAt_id x).const_add 1
    have dm : HasDerivAt (fun x : ℝ => 1 - x) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have dlogp : HasDerivAt (fun x : ℝ => (1 + x) * Real.log (1 + x)) (Real.log (1 + x) + 1) x :=
      (dp.mul ((Real.hasDerivAt_log hpx).comp x dp)).congr_deriv
        (by change 1 * Real.log (1 + x) + (1 + x) * ((1 + x)⁻¹ * 1) = _; field_simp [hpx])
    have dlogm : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x)) (-(Real.log (1 - x) + 1)) x :=
      (dm.mul ((Real.hasDerivAt_log hmx).comp x dm)).congr_deriv
        (by change (-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1)) = _; field_simp [hmx]; ring)
    have dg : HasDerivAt g ((Real.log (1 + x) - Real.log (1 - x)) / 2) x :=
      ((dlogp.add dlogm).div_const 2).congr_deriv (by ring)
    exact dsq.sub dg
  have hh_mono : MonotoneOn h (Set.Icc 0 c) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 c)
      (fun x hx => (hh_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hh_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx' := interior_subset hx; rw [(hh_deriv x hx').deriv, ← show h1 0 = 0 by simp [h1]]
        exact hh1_mono ⟨le_rfl, hc0⟩ hx' hx'.1)
  have hu_ge : 0 ≤ h u := by rw [← show h 0 = 0 by simp [h, g]]; exact hh_mono ⟨le_rfl, hc0⟩ ⟨hu0, huc⟩ hu0
  rw [binaryBarrierRate_half_eq hu0 (lt_of_le_of_lt huc hc1)]
  dsimp only [h, g] at hu_ge; linarith

/-- Explicit machine-checked upper bound `fbRate ≤ 9 / 11534`. -/
theorem fbRate_le_nine_div_11534 : fbRate ≤ 9 / 11534 := by
  set d : ℝ := adjustableBarrierDisplacement (1 / 2) fbEta
  have hd0 : 0 ≤ d := div_nonneg (by unfold fbEta; norm_num) logTwoThree_pos.le
  have hd_hi : 2 * d ≤ 3 / 76 := by
    dsimp only [d]; rw [adjustableBarrierDisplacement, fbEta,
      show 2 * (1 / 2 * (1 / 16) / logTwoThree) = 1 / (16 * logTwoThree) by ring]
    exact (div_le_div_iff₀ (mul_pos (by norm_num) logTwoThree_pos) (by norm_num)).mpr
      (by linarith [logTwoThree_gt_nineteen_twelfths])
  have hq := binaryBarrierRate_le_quad_div (u := 2 * d) (c := 3 / 76) (by linarith) hd_hi (by norm_num)
  rw [show (2 * d) / 2 = d by ring] at hq
  calc fbRate = binaryBarrierRate d := rfl
    _ ≤ (2 * d) ^ 2 / (2 * (1 - (3 / 76 : ℝ) ^ 2)) := hq
    _ ≤ (3 / 76 : ℝ) ^ 2 / (2 * (1 - (3 / 76 : ℝ) ^ 2)) :=
      div_le_div_of_nonneg_right (by nlinarith) (by norm_num)
    _ = 9 / 11534 := by norm_num

/-- Machine-checked `> 80x` improvement over Shaik/Nashida's `fbFixedRate` (pure kernel proof). -/
theorem eighty_mul_fbFixedRate_lt_cBSharpConcrete : 80 * fbFixedRate < cBSharpConcrete := by
  have hmin : fbFixedRate ≤ fbRate / 2 := by unfold fbFixedRate; exact min_le_left _ _
  unfold cBSharpConcrete; linarith [fbRate_le_nine_div_11534]

open scoped Classical in
/-- Unconditional linear-in-`M` fixed-barrier bound at explicit concrete rate `33 / 1000`. -/
theorem fixedBarrier_failure_count_sharp_concrete_odd_c
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ L0 : ℕ, ∀ L M : ℕ, L0 ≤ L → L ≤ M →
      (((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
          (fun n => ∀ k : ℕ, 2 ^ L ≤ (collatzShortcutC c)^[k] n)).card : ℝ)
        ≤ C * 2 ^ M * ((M : ℝ) + 1) * Real.exp (-(cBSharpConcrete * L)) := by
  simpa [sub_sub_cancel] using fixedBarrier_failure_count_cramer_eps_odd_c hc hc3
    (sub_pos.mpr cBSharpConcrete_lt_cramerFixedBarrierCeiling)
    (by linarith [cBSharpConcrete_pos] : cramerFixedBarrierCeiling - cBSharpConcrete < cramerFixedBarrierCeiling)

/-! ## 4. Sharp Optimal Stitching Algebra & Standard Literal `collatzStep` Bridge -/

/-- Sharp conversion from `((log_2 N0) + 1) * exp (-(c1 * log_2 N0))` to `N0 ^ (-((1 - delta) * c1 / ln 2))`,
eliminating Nashida's factor of `2` for every `delta ∈ (0, 1)`. -/
theorem rate_to_N0_sharp (c1 delta : ℝ) (hc1 : 0 < c1) (hd0 : 0 < delta) (hd1 : delta < 1) :
    ∃ C_delta : ℝ, 0 < C_delta ∧ ∀ N0 : ℕ, 1 ≤ N0 →
      ((Nat.log 2 N0 : ℝ) + 1) * Real.exp (-(c1 * (Nat.log 2 N0 : ℝ))) ≤
        C_delta * (N0 : ℝ) ^ (-((1 - delta) * c1 / Real.log 2)) := by
  have h1d : 0 < 1 - delta := sub_pos.mpr hd1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(1 + 1 / (delta * c1)) * Real.exp ((1 - delta) * c1), by positivity, fun N0 hN0 => ?_⟩
  set L : ℕ := Nat.log 2 N0
  have hN0pos : (0 : ℝ) < N0 := by exact_mod_cast (by omega : 0 < N0)
  have hdc : 0 < delta * c1 := mul_pos hd0 hc1
  have h1 : (L : ℝ) * Real.exp (-(delta * c1 * (L : ℝ))) ≤ 1 / (delta * c1) := by
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), div_mul_eq_mul_div, le_div_iff₀ hdc]
    nlinarith [Real.add_one_le_exp (delta * c1 * (L : ℝ)), Nat.cast_nonneg (α := ℝ) L]
  have h2 : Real.exp (-(delta * c1 * (L : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) L])
  have hlogN0 : Real.log (N0 : ℝ) < ((L : ℝ) + 1) * Real.log 2 := by
    have hlt := Real.log_lt_log hN0pos
      (by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N0 : (N0 : ℝ) < 2 ^ (L + 1))
    rw [Real.log_pow] at hlt; push_cast at hlt; linarith
  have h3 : Real.exp (-((1 - delta) * c1 * (L : ℝ))) ≤
      Real.exp ((1 - delta) * c1) * (N0 : ℝ) ^ (-((1 - delta) * c1 / Real.log 2)) := by
    rw [Real.rpow_def_of_pos hN0pos, ← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_right hlogN0.le (by positivity : 0 ≤ (1 - delta) * c1 / Real.log 2)
    have heq : ((L : ℝ) + 1) * Real.log 2 * ((1 - delta) * c1 / Real.log 2) =
        (1 - delta) * c1 * ((L : ℝ) + 1) := by field_simp [hl2.ne']
    linarith
  calc ((L : ℝ) + 1) * Real.exp (-(c1 * (L : ℝ)))
      = (((L : ℝ) * Real.exp (-(delta * c1 * (L : ℝ)))) + Real.exp (-(delta * c1 * (L : ℝ)))) *
          Real.exp (-((1 - delta) * c1 * (L : ℝ))) := by
        rw [show Real.exp (-(c1 * (L : ℝ))) = Real.exp (-(delta * c1 * (L : ℝ))) *
          Real.exp (-((1 - delta) * c1 * (L : ℝ))) by rw [← Real.exp_add]; congr 1; ring]; ring
    _ ≤ (1 + 1 / (delta * c1)) * Real.exp (-((1 - delta) * c1 * (L : ℝ))) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ ≤ (1 + 1 / (delta * c1)) *
          (Real.exp ((1 - delta) * c1) * (N0 : ℝ) ^ (-((1 - delta) * c1 / Real.log 2))) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (1 + 1 / (delta * c1)) * Real.exp ((1 - delta) * c1) *
          (N0 : ℝ) ^ (-((1 - delta) * c1 / Real.log 2)) := by ring

/-- Optimal two-piece stitched power-saving exponent. -/
def optimalStitchRate (delta c_B c_s c_t : ℝ) : ℝ :=
  (1 - delta) * (min c_s c_t / (1 + min c_s c_t)) * (c_B / Real.log 2)

theorem optimalStitchRate_pos {delta c_B c_s c_t : ℝ}
    (hd1 : delta < 1) (hcB : 0 < c_B) (hcs : 0 < c_s) (hct : 0 < c_t) :
    0 < optimalStitchRate delta c_B c_s c_t := by
  unfold optimalStitchRate
  have : 0 < min c_s c_t := lt_min hcs hct
  have : 0 < 1 - delta := sub_pos.mpr hd1
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

/-- Exact optimal threshold balancing at `v = exp (c_B / (1 + c_eff) * L)`. -/
theorem optimal_stitch_balance {c_B c_s c_t L : ℝ}
    (hcB : 0 < c_B) (hcs : 0 < c_s) (hct : 0 < c_t) (hL : 0 ≤ L) :
    let c_eff := min c_s c_t
    let v := Real.exp (c_B / (1 + c_eff) * L)
    let c1 := c_eff / (1 + c_eff) * c_B
    v * Real.exp (-(c_B * L)) = Real.exp (-(c1 * L)) ∧
      Real.exp (-(c_B * L)) ≤ Real.exp (-(c1 * L)) ∧
      v ^ (-c_eff) = Real.exp (-(c1 * L)) ∧
      v ^ (-c_s) ≤ Real.exp (-(c1 * L)) ∧
      v ^ (-c_t) ≤ Real.exp (-(c1 * L)) := by
  intro c_eff v c1
  have heff : 0 < c_eff := lt_min hcs hct
  have hden : 0 < 1 + c_eff := by linarith
  have hlogv : Real.log v = c_B / (1 + c_eff) * L := Real.log_exp _
  have hvpos : 0 < v := Real.exp_pos _
  have hfac_eq : c_B / (1 + c_eff) * L * -c_eff = -(c1 * L) := by
    dsimp only [c1]; field_simp [hden.ne']
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [v, c1]; rw [← Real.exp_add]; congr 1; field_simp [hden.ne']; ring
  · apply Real.exp_le_exp.mpr; dsimp only [c1]
    have hle : c_eff / (1 + c_eff) ≤ 1 := (div_le_one hden).mpr (by linarith)
    nlinarith [mul_nonneg hcB.le hL]
  · rw [Real.rpow_def_of_pos hvpos, hlogv, hfac_eq]
  · rw [Real.rpow_def_of_pos hvpos, hlogv]; apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left (show -c_s ≤ -c_eff by linarith [min_le_left c_s c_t])
      (by positivity : 0 ≤ c_B / (1 + c_eff) * L)
    linarith [hfac_eq]
  · rw [Real.rpow_def_of_pos hvpos, hlogv]; apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left (show -c_t ≤ -c_eff by linarith [min_le_right c_s c_t])
      (by positivity : 0 ≤ c_B / (1 + c_eff) * L)
    linarith [hfac_eq]

/-- Combined sharp stitching conversion yielding `optimalStitchRate delta c_B c_s c_t`. -/
theorem optimal_stitch_combined_exponent {delta c_B c_s c_t : ℝ}
    (hd0 : 0 < delta) (hd1 : delta < 1) (hcB : 0 < c_B) (hcs : 0 < c_s) (hct : 0 < c_t) :
    ∃ C_delta : ℝ, 0 < C_delta ∧ ∀ N0 : ℕ, 1 ≤ N0 →
      ((Nat.log 2 N0 : ℝ) + 1) *
          Real.exp (-((min c_s c_t / (1 + min c_s c_t) * c_B) * (Nat.log 2 N0 : ℝ))) ≤
        C_delta * (N0 : ℝ) ^ (-optimalStitchRate delta c_B c_s c_t) := by
  have : 0 < min c_s c_t := lt_min hcs hct
  obtain ⟨C_delta, hCd, hbound⟩ := rate_to_N0_sharp (min c_s c_t / (1 + min c_s c_t) * c_B) delta
    (by positivity) hd0 hd1
  refine ⟨C_delta, hCd, fun N0 hN0 => ?_⟩
  rw [show optimalStitchRate delta c_B c_s c_t =
    (1 - delta) * (min c_s c_t / (1 + min c_s c_t) * c_B) / Real.log 2 by
      unfold optimalStitchRate; ring]
  exact hbound N0 hN0

/-- Standard literal Collatz step on `ℕ`. -/
def collatzStep (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Every single shortcut step `collatzShortcutC 1 n` lies on the literal `collatzStep` orbit. -/
theorem collatzShortcutC_one_in_collatzStep_orbit (n : ℕ) :
    ∃ m : ℕ, collatzStep^[m] n = collatzShortcutC 1 n := by
  by_cases h : n % 2 = 0
  · exact ⟨1, by simp [collatzStep, collatzShortcutC, h]⟩
  · exact ⟨2, by
      have : (3 * n + 1) % 2 = 0 := by omega
      simp [Function.iterate_succ_apply, collatzStep, collatzShortcutC, h, this]⟩

/-- Every iterate `(collatzShortcutC 1)^[k] n` is visited by the literal `collatzStep` orbit. -/
theorem col_orbit_subset_shortcut (n k : ℕ) :
    ∃ m : ℕ, collatzStep^[m] n = (collatzShortcutC 1)^[k] n := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨m1, hm1⟩ := ih
    obtain ⟨m2, hm2⟩ := collatzShortcutC_one_in_collatzStep_orbit ((collatzShortcutC 1)^[k] n)
    exact ⟨m2 + m1, by rw [Function.iterate_add_apply, hm1, hm2, Function.iterate_succ_apply']⟩

/-- Avoiding `< 2 ^ L` under literal `collatzStep` implies avoiding `< 2 ^ L` under `collatzShortcutC 1`. -/
theorem neverBelow_collatzStep_subset_shortcut (L n : ℕ)
    (h : ∀ m : ℕ, 2 ^ L ≤ collatzStep^[m] n) :
    ∀ k : ℕ, 2 ^ L ≤ (collatzShortcutC 1)^[k] n := fun k => by
  obtain ⟨m, hm⟩ := col_orbit_subset_shortcut n k; rw [← hm]; exact h m

open scoped Classical in
/-- Unconditional concrete fixed-barrier bound at rate `33 / 1000` for literal `collatzStep`. -/
theorem fixedBarrier_failure_count_sharp_concrete_collatzStep :
    ∃ C : ℝ, 0 < C ∧ ∃ L0 : ℕ, ∀ L M : ℕ, L0 ≤ L → L ≤ M →
      (((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
          (fun n => ∀ m : ℕ, 2 ^ L ≤ collatzStep^[m] n)).card : ℝ)
        ≤ C * 2 ^ M * ((M : ℝ) + 1) * Real.exp (-(cBSharpConcrete * L)) := by
  obtain ⟨C, hC, L0, h⟩ :=
    fixedBarrier_failure_count_sharp_concrete_odd_c (c := 1) (by decide) (by decide)
  refine ⟨C, hC, L0, fun L M hL hLM => ?_⟩
  have hsub :
      ((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter (fun n => ∀ m : ℕ, 2 ^ L ≤ collatzStep^[m] n)) ⊆
        ((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter (fun n => ∀ k : ℕ, 2 ^ L ≤ (collatzShortcutC 1)^[k] n)) :=
    fun n hn => by rw [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, neverBelow_collatzStep_subset_shortcut L n hn.2⟩
  exact (by exact_mod_cast Finset.card_le_card hsub : _ ≤ _).trans (h L M hL hLM)

/-! ## 5. Non-Vacuity, Foil Witnesses, & Bundled Principal Declaration (`PT #327`) -/

/-- Non-vacuity and foil separation witnesses (`3x + 1`, `3x + 5`, `c = 3`, `3x - 1`, `5x + 1`). -/
theorem three_x_plus_5_cramer_nonvacuity_witness :
    (collatzStep 1 = 4 ∧ collatzStep 4 = 2 ∧ collatzStep 2 = 1 ∧ (collatzShortcutC 1)^[2] 1 = 1 ∧
      (collatzShortcutC 5)^[5] 19 = 19 ∧ (collatzShortcutC 5)^[5] 23 = 23 ∧
      (collatzShortcutC 5)^[27] 187 = 187 ∧ (collatzShortcutC 5)^[27] 347 = 347 ∧
      (∀ n : ℕ, collatzShortcutC 3 (3 * n) = 3 * collatzShortcutC 1 n) ∧ (3 % 3 = 0) ∧
      ((fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n - 1) / 2)^[3] 5 = 5) ∧
      ((fun n : ℕ => if n % 2 = 0 then n / 2 else (5 * n + 1) / 2)^[7] 13 = 13)) :=
  ⟨by decide, by decide, by decide, by decide, three_x_plus_5_shaik_nonvacuity_witness⟩

open scoped Classical in
/-- Principal Declaration (`PT #327`): bundled unconditional Lever 2 sharp Terras/Cramer
fixed-barrier theorem for all odd `c ≥ 1` with `3 ∤ c`, explicit `33 / 1000 > 80 * fbFixedRate`
rate upgrade, sharp optimal stitching algebra, literal `collatzStep` bridge, and non-vacuity /
foil witnesses. Closure posture: `collatz_conjecture_closed = false`. -/
theorem odd_c_sharp_cramer_fixed_barrier_core :
    (0 < cramerFixedBarrierCeiling ∧ cramerFixedBarrierCeiling < Real.log 2) ∧
    (0 < cBSharpConcrete ∧ cBSharpConcrete < cramerFixedBarrierCeiling ∧
      80 * fbFixedRate < cBSharpConcrete) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
      ∀ (r : ℚ), a0 < (r : ℝ) → (r : ℝ) < 1 →
      ∀ (eta : ℝ), 0 < eta → eta < (r : ℝ) - a0 →
      ∀ (lambda : ℝ), 0 < lambda → lambda < 1 →
      ∀ (b' : ℝ), 0 < b' →
      b' < min (binaryBarrierRate (adjustableBarrierDisplacement lambda eta)) (Real.log 2) →
      ∃ C : ℝ, 0 < C ∧ ∃ L0 : ℕ, ∀ L M : ℕ, L0 ≤ L → L ≤ M →
        (((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
            (fun n => ∀ k : ℕ, 2 ^ L ≤ (collatzShortcutC c)^[k] n)).card : ℝ)
          ≤ C * 2 ^ M * ((M : ℝ) + 1) * Real.exp (-(b' * L))) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
      ∀ eps : ℝ, 0 < eps → eps < cramerFixedBarrierCeiling →
      ∃ C : ℝ, 0 < C ∧ ∃ L0 : ℕ, ∀ L M : ℕ, L0 ≤ L → L ≤ M →
        (((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
            (fun n => ∀ k : ℕ, 2 ^ L ≤ (collatzShortcutC c)^[k] n)).card : ℝ)
          ≤ C * 2 ^ M * ((M : ℝ) + 1) * Real.exp (-((cramerFixedBarrierCeiling - eps) * L))) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
      ∃ C : ℝ, 0 < C ∧ ∃ L0 : ℕ, ∀ L M : ℕ, L0 ≤ L → L ≤ M →
        (((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
            (fun n => ∀ k : ℕ, 2 ^ L ≤ (collatzShortcutC c)^[k] n)).card : ℝ)
          ≤ C * 2 ^ M * ((M : ℝ) + 1) * Real.exp (-(cBSharpConcrete * L))) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ L0 : ℕ, ∀ L M : ℕ, L0 ≤ L → L ≤ M →
      (((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
          (fun n => ∀ m : ℕ, 2 ^ L ≤ collatzStep^[m] n)).card : ℝ)
        ≤ C * 2 ^ M * ((M : ℝ) + 1) * Real.exp (-(cBSharpConcrete * L))) ∧
    (∀ (c1 delta : ℝ), 0 < c1 → 0 < delta → delta < 1 →
      ∃ C_delta : ℝ, 0 < C_delta ∧ ∀ N0 : ℕ, 1 ≤ N0 →
        ((Nat.log 2 N0 : ℝ) + 1) * Real.exp (-(c1 * (Nat.log 2 N0 : ℝ))) ≤
          C_delta * (N0 : ℝ) ^ (-((1 - delta) * c1 / Real.log 2))) ∧
    (collatzStep 1 = 4 ∧ collatzStep 4 = 2 ∧ collatzStep 2 = 1 ∧ (collatzShortcutC 1)^[2] 1 = 1 ∧
      (collatzShortcutC 5)^[5] 19 = 19 ∧ (collatzShortcutC 5)^[5] 23 = 23 ∧
      (collatzShortcutC 5)^[27] 187 = 187 ∧ (collatzShortcutC 5)^[27] 347 = 347 ∧
      (∀ n : ℕ, collatzShortcutC 3 (3 * n) = 3 * collatzShortcutC 1 n) ∧ (3 % 3 = 0) ∧
      ((fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n - 1) / 2)^[3] 5 = 5) ∧
      ((fun n : ℕ => if n % 2 = 0 then n / 2 else (5 * n + 1) / 2)^[7] 13 = 13)) :=
  ⟨⟨cramerFixedBarrierCeiling_pos, cramerFixedBarrierCeiling_lt_log_two⟩,
    ⟨cBSharpConcrete_pos, cBSharpConcrete_lt_cramerFixedBarrierCeiling, eighty_mul_fbFixedRate_lt_cBSharpConcrete⟩,
    fun hc hc3 r hr0 hr1 eta heta0 hetaGap lambda hlam0 hlam1 b' hb'0 hb'lt =>
      fixedBarrier_failure_count_linear_sharp_odd_c hc hc3 r hr0 hr1 eta heta0 hetaGap lambda hlam0 hlam1 b' hb'0 hb'lt,
    fun hc hc3 _ heps0 hepsC => fixedBarrier_failure_count_cramer_eps_odd_c hc hc3 heps0 hepsC,
    fun hc hc3 => fixedBarrier_failure_count_sharp_concrete_odd_c hc hc3,
    fixedBarrier_failure_count_sharp_concrete_collatzStep,
    fun c1 delta hc1 hd0 hd1 => rate_to_N0_sharp c1 delta hc1 hd0 hd1,
    three_x_plus_5_cramer_nonvacuity_witness⟩

end

end PostTaoBridge.OddCSharpCramerFixedBarrierCore
