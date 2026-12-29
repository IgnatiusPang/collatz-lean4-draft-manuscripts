/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCShaikRecertificationBase

/-!
# Odd-`c` Shaik Fixed-Barrier Linear-in-`M` Failure Bound (`PT-325` Stage 1B, File 6/6)

Principal assembly of `PT-325`: unconditional, standalone, `MeasureTheory`-free, `PT #298`-free
generalisation of Idris Ali Shaik's `FixedBarrier.lean` linear-in-`M` fixed-barrier re-certification
failure bound from `c = 1` to every odd integer `c ≥ 1` with `3 ∤ c`.

## Universal Rate & Odd-`c` Constants
- Fixed parameters (all `c`-independent): `fbR = 7/8` (horizon `H = 8M`), `fbEta = 1/16`,
  `lambda = 1/2`, `fbRate = binaryBarrierRate (adjustableBarrierDisplacement (1/2) fbEta)`,
  and **`fbFixedRate = min (fbRate / 2) (Real.log 2 / 2)`** (`≈ 0.000388843`).
- Linear-in-`c` scaling: reverse-loss smallness `24 * c * (q + 2) ≤ 7 * 2 ^ q` holds for all
  `q ≥ max 5 (24 * c)`, and transport multiplier scales to `K(c) = 1 + 48 * c / 7`.

## External Attribution
Honestly framed as a verified odd-`c` formalisation of existing fixed-barrier re-certification
bounds (not novel mathematics where already covered by Shaik `7290240`, Nashida `22986677`, and
GGM `2111.06170`).
- Idris Ali Shaik (`SSRN 7290240`, `doi:10.2139/ssrn.7290240`, `aiXiv:2610.02411`, `FirstPassageLinearTransport`, commit `7239f88`).
- Hiroyuki Nashida (`doi:10.5281/zenodo.22986670`, `doi:10.5281/zenodo.22986677`, `collatz-fixed-barrier-power-saving`, tag `r8`).
- Felipe Gonçalves, Rachel Greenfeld, and José Madrid (`arXiv:2111.06170`).
- Naoufal El Jaouhari (`doi:10.5281/zenodo.23377671`, `doi:10.5281/zenodo.24143728`).
- Lech Mazur (`aiXiv:2609.01706`, ProofAtlas / `Erdos1135`).
- Jaan Allikvere (`doi:10.5281/zenodo.21499244`), Hexagon (`2612.09277`), and `rStation` (`collatz_10`).
- Maxwell Siegel and Rory O'Dwyer (`arXiv:2609.33018`).

## Scope & Closure Posture
This theorem delivers **Stage 1** (odd-`c` small-`X` linear-in-`M` bound) of the two-piece odd-`c`
Nashida bridge. It does NOT close the Collatz conjecture (`collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`).
-/

namespace PostTaoBridge.OddCShaikFixedBarrierCore

open Filter
open scoped BigOperators Real
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCShaikParityAndAffineBase
open PostTaoBridge.OddCShaikEntropyBarrierBase
open PostTaoBridge.OddCShaikEnvelopeBase
open PostTaoBridge.OddCShaikLossTransportBase
open PostTaoBridge.OddCShaikRecertificationBase

noncomputable section

/-! ## 1. Cumulative-Time Invariant & Semantic Re-Certification Step -/

/-- Cumulative-time invariant `(1 - r) * elapsed + q ≤ M` along a certified odd-`c` run. -/
theorem run_elapsed_budget_c {c : ℕ} {r : ℚ} {eta : ℝ}
    {p : StageSetup (r : ℝ) eta} {n elapsed q M : ℕ}
    (hrun : RecertificationRunC c p n elapsed q) (hnShell : n ∈ dyadicShell M) :
    (1 - (r : ℝ)) * (elapsed : ℝ) + (q : ℝ) ≤ (M : ℝ) := by
  have hgap : (0 : ℝ) ≤ 1 - (r : ℝ) := by linarith [p.r_lt_one]
  induction hrun with
  | @first m hm0 hnShell' hnGood =>
    have hmM : m = M := by
      rw [← log_two_eq_of_mem_dyadicShell hnShell', log_two_eq_of_mem_dyadicShell hnShell]
    subst hmM
    have hlen : (stageLengthC c p n : ℝ) ≤ m := by
      exact_mod_cast stageLengthC_le_shell p hm0 hnShell' hnGood
    have hfl : (rationalTargetRank r m : ℝ) ≤ (r : ℝ) * m :=
      Nat.floor_le (mul_nonneg p.r_pos.le (Nat.cast_nonneg m))
    nlinarith [mul_le_mul_of_nonneg_left hlen hgap]
  | @next elapsed qprev m hrun hm0 hss hsg ih =>
    have hmq : (m : ℝ) ≤ qprev := by
      exact_mod_cast (Nat.pow_le_pow_iff_right (by norm_num)).1
        ((mem_dyadicShell.mp hss).1.trans hrun.toCertifiedRankChain.directFirstPassage.1)
    have hlen : (stageLengthC c p (orbitC c elapsed n) : ℝ) ≤ m := by
      exact_mod_cast stageLengthC_le_shell p hm0 hss hsg
    have hfl : (rationalTargetRank r m : ℝ) ≤ (r : ℝ) * m :=
      Nat.floor_le (mul_nonneg p.r_pos.le (Nat.cast_nonneg m))
    push_cast; nlinarith [mul_le_mul_of_nonneg_left hlen hgap]

/-- Any certified odd-`c` run whose orbit stays `≥ 2 ^ L` through time `H` ends in a
generated first-bad landing at some rank in `[L, M - 1]` within time `H`. -/
theorem run_firstBad_of_neverBelow_c {c : ℕ} (hc : c % 2 = 1)
    {r : ℚ} {eta : ℝ} {p : StageSetup (r : ℝ) eta} {n M L H : ℕ}
    (hnShell : n ∈ dyadicShell M) (hL : p.M0 ≤ L) (hL1 : 1 ≤ L)
    (hH : (M : ℝ) ≤ (1 - (r : ℝ)) * (H : ℝ))
    (hnever : ∀ k : ℕ, k ≤ H → 2 ^ L ≤ orbitC c k n) :
    ∀ q elapsed : ℕ, RecertificationRunC c p n elapsed q →
      HasGeneratedFirstBadLandingC c r eta n L (M - 1) H := by
  have hr0Q : (0 : ℚ) ≤ r := by exact_mod_cast p.r_pos.le
  have hr1Q : r < 1 := by exact_mod_cast p.r_lt_one
  have hgap : (0 : ℝ) < 1 - (r : ℝ) := by linarith [p.r_lt_one]
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro elapsed hrun
    have hfp := hrun.toCertifiedRankChain.directFirstPassage
    have hbud := run_elapsed_budget_c hrun hnShell
    have heposR : (0 : ℝ) < elapsed := by exact_mod_cast hrun.elapsed_pos
    have hqM : q < M := by exact_mod_cast (by nlinarith : (q : ℝ) < M)
    have heH : elapsed ≤ H := by
      have hle : (1 - (r : ℝ)) * (elapsed : ℝ) ≤ (1 - (r : ℝ)) * (H : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) q]
      exact_mod_cast le_of_mul_le_mul_left hle hgap
    have hxge : 2 ^ L ≤ orbitC c elapsed n := hnever elapsed heH
    have hLq : L ≤ q := (Nat.pow_le_pow_iff_right (by norm_num)).1 (hxge.trans hfp.1)
    by_cases hgood : orbitC c elapsed n ∈ initialWindowGoodC c eta
    · let x := orbitC c elapsed n
      let m := Nat.log 2 x
      have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hxge
      have hxshell : x ∈ dyadicShell m :=
        mem_dyadicShell.mpr ⟨Nat.pow_log_le_self 2 hxpos.ne',
          Nat.lt_pow_succ_log_self (by norm_num) x⟩
      have hLm : L ≤ m := Nat.le_log_of_pow_le (by norm_num) hxge
      have hmq : m ≤ q := (Nat.pow_le_pow_iff_right (by norm_num)).1
        ((mem_dyadicShell.mp hxshell).1.trans hfp.1)
      have hnext : rationalTargetRank r m < q :=
        (rationalTargetRank_lt_parent hr0Q hr1Q (by omega)).trans_le hmq
      exact ih _ hnext _ (RecertificationRunC.next hrun (hL.trans hLm) hxshell hgood)
    · exact hrun.toGeneratedFirstBadLandingC hc hLq (by omega) heH hgood

open scoped Classical in
theorem neverBelow_subset_failure_c {c : ℕ} (hc : c % 2 = 1)
    {r : ℚ} {eta : ℝ} (p : StageSetup (r : ℝ) eta) {M L H : ℕ}
    (hLM : L ≤ M) (hL : p.M0 ≤ L) (hL1 : 1 ≤ L)
    (hH : (M : ℝ) ≤ (1 - (r : ℝ)) * (H : ℝ)) :
    ((dyadicShell M).filter (fun n => ∀ k : ℕ, k ≤ H → 2 ^ L ≤ orbitC c k n)) ⊆
      shellInitialWindowBadC c M eta ∪
        generatedFirstBadSourcesC c M L (M - 1) H r eta := by
  intro n hn
  rcases Finset.mem_filter.mp hn with ⟨hnShell, hnever⟩
  rw [Finset.mem_union]
  by_cases hgood : n ∈ initialWindowGoodC c eta
  · right
    have hrun := RecertificationRunC.first (c := c) (p := p) (hL.trans hLM) hnShell hgood
    exact mem_generatedFirstBadSourcesC.mpr
      ⟨hnShell, run_firstBad_of_neverBelow_c hc hnShell hL hL1 hH hnever _ _ hrun⟩
  · left
    exact mem_shellInitialWindowBadC_iff.mpr ⟨hnShell, hgood⟩

/-! ## 2. Universal Fixed Parameters (`r = 7/8`, `eta = 1/16`, `lambda = 1/2`) -/

/-- Fixed rational contraction ratio `r = 7/8` (horizon `H = 8 * M`). -/
def fbR : ℚ := 7 / 8
/-- Fixed certification tolerance `eta = 1/16`. -/
def fbEta : ℝ := 1 / 16

theorem logTwoThree_lt_thirteen_eighths : logTwoThree < 13 / 8 := by
  unfold logTwoThree
  rw [div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  have h : Real.log ((3 : ℝ) ^ 8) < Real.log ((2 : ℝ) ^ 13) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h; linarith

theorem fbR_cast : ((fbR : ℚ) : ℝ) = 7 / 8 := by unfold fbR; norm_num
theorem fbR_pos : (0 : ℚ) < fbR := by unfold fbR; norm_num
theorem fbEta_pos : 0 < fbEta := by unfold fbEta; norm_num

theorem a0_lt_fbR : a0 < ((fbR : ℚ) : ℝ) := by
  rw [fbR_cast]; unfold a0; linarith [logTwoThree_lt_thirteen_eighths]

theorem fbEta_gap : fbEta < ((fbR : ℚ) : ℝ) - a0 := by
  rw [fbR_cast]; unfold fbEta a0; linarith [logTwoThree_lt_thirteen_eighths]

theorem fbEta_lt_a0 : fbEta < a0 := by
  unfold fbEta a0; linarith [logTwoThree_one_lt]

theorem exists_fixedStageSetup : Nonempty (StageSetup ((fbR : ℚ) : ℝ) fbEta) :=
  exists_stageSetup_minimal a0_lt_fbR (by rw [fbR_cast]; norm_num) fbEta_pos fbEta_gap

/-- Entropy rate of the adjustable barrier at `lambda = 1/2`, `t = fbEta = 1/16` (`c`-independent). -/
def fbRate : ℝ := binaryBarrierRate (adjustableBarrierDisplacement (1 / 2) fbEta)

theorem fbRate_pos : 0 < fbRate := by
  unfold fbRate binaryBarrierRate
  apply sub_pos.mpr
  rw [Real.binEntropy_lt_log_two]
  have hd : 0 < adjustableBarrierDisplacement (1 / 2) fbEta :=
    div_pos (by unfold fbEta; norm_num) logTwoThree_pos
  intro h; norm_num at h; linarith

/-- Explicit universal fixed-barrier exponential rate (`c`-independent). -/
def fbFixedRate : ℝ := min (fbRate / 2) (Real.log 2 / 2)

theorem fbFixedRate_pos : 0 < fbFixedRate :=
  lt_min (by linarith [fbRate_pos])
    (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])

private theorem mul_add_two_le_seven_mul_two_pow {q : ℕ} (hq : 5 ≤ q) :
    q * (q + 2) ≤ 7 * 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith

/-- Odd-`c` reverse-loss smallness holds for every `q ≥ max 5 (24 * c)`. -/
theorem rank_budget_small_c (c : ℕ) {q : ℕ} (hq : max 5 (24 * c) ≤ q) :
    (((c : ℚ) * ((q + 2 : ℕ) : ℚ) / fbR) / ((2 ^ q : ℕ) : ℚ)) ≤ 1 / 3 := by
  have hq5 : 5 ≤ q := (le_max_left 5 (24 * c)).trans hq
  have hqc : 24 * c ≤ q := (le_max_right 5 (24 * c)).trans hq
  have hnat : 24 * c * (q + 2) ≤ 7 * 2 ^ q :=
    (Nat.mul_le_mul_right (q + 2) hqc).trans (mul_add_two_le_seven_mul_two_pow hq5)
  have hQ : (24 : ℚ) * (c : ℚ) * ((q + 2 : ℕ) : ℚ) ≤ 7 * ((2 ^ q : ℕ) : ℚ) := by
    exact_mod_cast hnat
  unfold fbR
  rw [div_le_iff₀ (by positivity : (0 : ℚ) < ((2 ^ q : ℕ) : ℚ)),
    div_le_iff₀ (by norm_num : (0 : ℚ) < 7 / 8)]
  linarith

/-! ## 3. Odd-`c` Fixed-Barrier Linear-in-`M` Failure Bounds -/

open scoped Classical in
/-- Timed odd-`c` fixed-barrier failure count with linear-in-`M` factor and horizon `H = 8 * M`. -/
theorem fixedBarrier_failure_count_timed_rate_odd_c {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ L0 : ℕ, ∀ L M : ℕ, L0 ≤ L → L ≤ M →
      (((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
          (fun n => ∀ k : ℕ, k ≤ 8 * M → 2 ^ L ≤ (collatzShortcutC c)^[k] n)).card : ℝ)
        ≤ C * 2 ^ M * ((M : ℝ) + 1) * Real.exp (-(fbFixedRate * L)) := by
  have _ := hc3
  unfold fbFixedRate
  obtain ⟨p⟩ := exists_fixedStageSetup
  have hb : 0 < fbRate := fbRate_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb' : 0 < fbRate / 2 := by positivity
  have hbb' : fbRate / 2 < fbRate := by linarith
  have hc' : 0 < Real.log 2 / 2 := by positivity
  have hc2 : Real.log 2 / 2 < Real.log 2 := by linarith
  obtain ⟨L1, hL1⟩ := eventually_atTop.1
    (eventually_interval_card_landingBadC_adjustable_le hc
      (lambda := 1 / 2) (t := fbEta) (by norm_num) (by norm_num) fbEta_pos fbEta_lt_a0)
  obtain ⟨M1, hM1⟩ := eventually_atTop.1
    (eventually_card_shellInitialWindowBad_adjustable_le_c hc
      (lambda := 1 / 2) (t := fbEta) (by norm_num) (by norm_num) fbEta_pos fbEta_lt_a0)
  set P := terminalTailPrefactor fbRate (fbRate / 2) (Real.log 2 / 2) with hPdef
  have hP : 0 < P := terminalTailPrefactor_pos hb' hbb' hc' hc2
  set K : ℝ := 1 + 6 * (c : ℝ) / ((fbR : ℚ) : ℝ) with hKdef
  have hK : 0 < K := by rw [hKdef, fbR_cast]; positivity
  set rate : ℝ := min (fbRate / 2) (Real.log 2 / 2) with hratedef
  refine ⟨2 + 8 * K * P, by positivity, max (max p.M0 L1) (max M1 (max 5 (24 * c))), ?_⟩
  intro L M hL0 hLM
  have hLp : p.M0 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL0
  have hLL1 : L1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL0
  have hMM1 : M1 ≤ M :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL0) hLM
  have hLq0 : max 5 (24 * c) ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL0
  have hLone : 1 ≤ L := by omega
  have hH : (M : ℝ) ≤ (1 - ((fbR : ℚ) : ℝ)) * ((8 * M : ℕ) : ℝ) := by
    rw [fbR_cast]; push_cast; linarith
  have hsub := neverBelow_subset_failure_c hc (eta := fbEta) p hLM hLp hLone hH
  have hcard :
      (((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
          (fun n => ∀ k : ℕ, k ≤ 8 * M → 2 ^ L ≤ (collatzShortcutC c)^[k] n)).card : ℝ) ≤
        ((shellInitialWindowBadC c M fbEta).card : ℝ) +
          ((generatedFirstBadSourcesC c M L (M - 1) (8 * M) fbR fbEta).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  set E : ℝ := Real.exp (-(rate * (L : ℝ))) with hEdef
  have hE : 0 < E := Real.exp_pos _
  have hpowM : (0 : ℝ) < 2 ^ M := by positivity
  have hA : ((shellInitialWindowBadC c M fbEta).card : ℝ) ≤ 2 * 2 ^ M * E := by
    have h0 := hM1 M hMM1
    have hexp : Real.exp (-((M : ℝ) *
        binaryBarrierRate (adjustableBarrierDisplacement (1 / 2) fbEta))) ≤ E := by
      rw [hEdef]; apply Real.exp_le_exp.mpr
      change -((M : ℝ) * fbRate) ≤ -(rate * (L : ℝ))
      have hrate_le : rate ≤ fbRate := (min_le_left _ _).trans hbb'.le
      have hLMR : (L : ℝ) ≤ M := by exact_mod_cast hLM
      nlinarith [Nat.cast_nonneg (α := ℝ) L, hb]
    calc
      _ ≤ (2 : ℝ) ^ (M + 1) * E := h0.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
      _ = 2 * 2 ^ M * E := by rw [pow_succ]; ring
  have hB : ((generatedFirstBadSourcesC c M L (M - 1) (8 * M) fbR fbEta).card : ℝ) ≤
      2 ^ M * (8 * (M : ℝ) * K * P * E) := by
    have hsmall : ∀ q ∈ Finset.Icc L (M - 1),
        (((c : ℚ) * ((q + 2 : ℕ) : ℚ) / fbR) / ((2 ^ q : ℕ) : ℚ)) ≤ 1 / 3 :=
      fun q hq => rank_budget_small_c c (hLq0.trans (Finset.mem_Icc.mp hq).1)
    have hprof := generatedFirstBadSourcesC_density_terminalProfile
      (c := c) (M := M) (L := L) (U := M - 1) (H := 8 * M) (r := fbR) (t := fbEta)
      hc fbR_pos (by omega) hLone hsmall (hL1 L hLL1 (M - 1)) hb' hbb' hc' hc2
    have htail := terminalTailBound_le_minRate hb' hbb' hc' hc2 L
    have hdens : ((generatedFirstBadSourcesC c M L (M - 1) (8 * M) fbR fbEta).card : ℝ) /
        (2 : ℝ) ^ M ≤ 8 * (M : ℝ) * K * P * E := by
      calc
        _ ≤ ((8 * M : ℕ) : ℝ) * K * terminalTailBound fbRate (fbRate / 2) (Real.log 2 / 2) L := hprof
        _ ≤ ((8 * M : ℕ) : ℝ) * K * (P * E) :=
          mul_le_mul_of_nonneg_left htail (mul_nonneg (Nat.cast_nonneg _) hK.le)
        _ = 8 * (M : ℝ) * K * P * E := by push_cast; ring
    rw [div_le_iff₀ hpowM] at hdens; linarith
  have hfinal : 2 * 2 ^ M * E + 2 ^ M * (8 * (M : ℝ) * K * P * E) ≤
      (2 + 8 * K * P) * 2 ^ M * ((M : ℝ) + 1) * E := by
    have : 0 ≤ (2 ^ M * E) * (2 * (M : ℝ) + 8 * K * P) := by positivity
    linarith
  exact hcard.trans ((add_le_add hA hB).trans hfinal)

open scoped Classical in
/-- Untimed odd-`c` linear-in-`M` fixed-barrier failure bound. -/
theorem fixedBarrier_failure_count_linear_rate_odd_c {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ L0 : ℕ, ∀ L M : ℕ, L0 ≤ L → L ≤ M →
      (((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
          (fun n => ∀ k : ℕ, 2 ^ L ≤ (collatzShortcutC c)^[k] n)).card : ℝ)
        ≤ C * 2 ^ M * ((M : ℝ) + 1) * Real.exp (-(fbFixedRate * L)) := by
  obtain ⟨C, hC, L0, h⟩ := fixedBarrier_failure_count_timed_rate_odd_c hc hc3
  refine ⟨C, hC, L0, fun L M hL hLM => ?_⟩
  have hsub :
      ((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
          (fun n => ∀ k : ℕ, 2 ^ L ≤ (collatzShortcutC c)^[k] n)) ⊆
        ((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
          (fun n => ∀ k : ℕ, k ≤ 8 * M → 2 ^ L ≤ (collatzShortcutC c)^[k] n)) := by
    intro n hn; rw [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, fun k _ => hn.2 k⟩
  exact (by exact_mod_cast Finset.card_le_card hsub :
    (((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
        (fun n => ∀ k : ℕ, 2 ^ L ≤ (collatzShortcutC c)^[k] n)).card : ℝ) ≤
      (((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
        (fun n => ∀ k : ℕ, k ≤ 8 * M → 2 ^ L ≤ (collatzShortcutC c)^[k] n)).card : ℝ)).trans
    (h L M hL hLM)

open scoped Classical in
/-- Nashida-interface odd-`c` fixed-barrier failure bound with `(M + 1) * (L + 1) * exp(-c_B * L)`. -/
theorem fixedBarrier_failure_count_rate_odd_c {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ L0 : ℕ, ∀ L M : ℕ, L0 ≤ L → L ≤ M →
      (((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
          (fun n => ∀ k : ℕ, 2 ^ L ≤ (collatzShortcutC c)^[k] n)).card : ℝ)
        ≤ C * 2 ^ M * ((M : ℝ) + 1) * ((L : ℝ) + 1) * Real.exp (-(fbFixedRate * L)) := by
  obtain ⟨C, hC, L0, h⟩ := fixedBarrier_failure_count_linear_rate_odd_c hc hc3
  refine ⟨C, hC, L0, fun L M hL hLM => ?_⟩
  have hlin := h L M hL hLM
  have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
  have hbase : 0 ≤ C * 2 ^ M * ((M : ℝ) + 1) * Real.exp (-(fbFixedRate * L)) := by positivity
  calc
    _ ≤ C * 2 ^ M * ((M : ℝ) + 1) * Real.exp (-(fbFixedRate * L)) * 1 := by linarith
    _ ≤ C * 2 ^ M * ((M : ℝ) + 1) * Real.exp (-(fbFixedRate * L)) * ((L : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hL1 hbase
    _ = _ := by ring

/-! ## 4. Non-Vacuity, Foil Separation, & Bundled Principal Declaration (`PT #325`) -/

/-- Non-vacuity and foil separation witness for `3x + 5`, `c = 3`, `3x - 1`, and `5x + 1`. -/
theorem three_x_plus_5_shaik_nonvacuity_witness :
    (collatzShortcutC 5)^[5] 19 = 19 ∧ (collatzShortcutC 5)^[5] 23 = 23 ∧
    (collatzShortcutC 5)^[27] 187 = 187 ∧ (collatzShortcutC 5)^[27] 347 = 347 ∧
    (∀ n : ℕ, collatzShortcutC 3 (3 * n) = 3 * collatzShortcutC 1 n) ∧
    (3 % 3 = 0) ∧
    ((fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n - 1) / 2)^[3] 5 = 5) ∧
    ((fun n : ℕ => if n % 2 = 0 then n / 2 else (5 * n + 1) / 2)^[7] 13 = 13) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, by decide, by decide⟩
  intro n
  unfold collatzShortcutC
  by_cases h : n % 2 = 0
  · have h3 : (3 * n) % 2 = 0 := by omega
    simp only [h, h3, ↓reduceIte]; omega
  · have h3 : (3 * n) % 2 ≠ 0 := by omega
    simp only [h, h3, ↓reduceIte]; omega

open scoped Classical in
/-- Principal Declaration (`PT #325`): bundled odd-`c` Shaik linear-in-`M` fixed-barrier
re-certification theorem with universal rate `fbFixedRate > 0`, exact parity-vector bijection,
and `3x + 5` / `c = 3` / `3x - 1` / `5x + 1` non-vacuity and foil witnesses. -/
theorem odd_c_shaik_linear_m_recertification_core :
    0 < fbFixedRate ∧
    (∀ {c : ℕ}, c % 2 = 1 → ∀ M : ℕ, Function.Bijective (parityCodeC c M)) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
      ∃ C : ℝ, 0 < C ∧ ∃ L0 : ℕ, ∀ L M : ℕ, L0 ≤ L → L ≤ M →
        (((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
            (fun n => ∀ k : ℕ, k ≤ 8 * M → 2 ^ L ≤ (collatzShortcutC c)^[k] n)).card : ℝ)
          ≤ C * 2 ^ M * ((M : ℝ) + 1) * Real.exp (-(fbFixedRate * L))) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
      ∃ C : ℝ, 0 < C ∧ ∃ L0 : ℕ, ∀ L M : ℕ, L0 ≤ L → L ≤ M →
        (((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
            (fun n => ∀ k : ℕ, 2 ^ L ≤ (collatzShortcutC c)^[k] n)).card : ℝ)
          ≤ C * 2 ^ M * ((M : ℝ) + 1) * Real.exp (-(fbFixedRate * L))) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
      ∃ C : ℝ, 0 < C ∧ ∃ L0 : ℕ, ∀ L M : ℕ, L0 ≤ L → L ≤ M →
        (((Finset.Ico (2 ^ M) (2 ^ (M + 1))).filter
            (fun n => ∀ k : ℕ, 2 ^ L ≤ (collatzShortcutC c)^[k] n)).card : ℝ)
          ≤ C * 2 ^ M * ((M : ℝ) + 1) * ((L : ℝ) + 1) * Real.exp (-(fbFixedRate * L))) ∧
    ((collatzShortcutC 5)^[5] 19 = 19 ∧ (collatzShortcutC 5)^[5] 23 = 23 ∧
      (collatzShortcutC 5)^[27] 187 = 187 ∧ (collatzShortcutC 5)^[27] 347 = 347 ∧
      (∀ n : ℕ, collatzShortcutC 3 (3 * n) = 3 * collatzShortcutC 1 n) ∧
      (3 % 3 = 0) ∧
      ((fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n - 1) / 2)^[3] 5 = 5) ∧
      ((fun n : ℕ => if n % 2 = 0 then n / 2 else (5 * n + 1) / 2)^[7] 13 = 13)) :=
  ⟨fbFixedRate_pos,
    fun hc M => parityCodeC_bijective hc M,
    fun hc hc3 => fixedBarrier_failure_count_timed_rate_odd_c hc hc3,
    fun hc hc3 => fixedBarrier_failure_count_linear_rate_odd_c hc hc3,
    fun hc hc3 => fixedBarrier_failure_count_rate_odd_c hc hc3,
    three_x_plus_5_shaik_nonvacuity_witness⟩

end

end PostTaoBridge.OddCShaikFixedBarrierCore
