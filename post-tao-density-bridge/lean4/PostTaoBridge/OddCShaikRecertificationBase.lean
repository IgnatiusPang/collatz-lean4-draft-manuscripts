/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCShaikLossTransportBase

/-!
# Odd-`c` Shaik Re-Certification Runs, First-Bad Envelope, & Terminal Profile (`PT-325` Stage 1B, File 5/6)

Standalone, `MeasureTheory`-free, `PT #298`-free generalisation of Idris Ali Shaik's
minimal `Pullback.lean`, `RecertificationStep.lean`, `RecertificationRun.lean`, `Parameters.lean`,
`FirstBadEnvelope.lean`, `TerminalTail.lean`, `TerminalProfile.lean`, and
`TerminalTailAsymptotics.lean` from `c = 1` to every odd integer `c ≥ 1`.

## Key Simplifications
- `horizon_small` is unused by the fixed-barrier assembly and omitted from `StageSetup`, giving a
  universal `c`-independent startup package.
- Unused `extendedWindow`, `firstPassagePullback`, and `PolylogTerminalSchedule` are omitted.
- The rank-scaled transport multiplier scales linearly to `K(c) = 1 + 6 * c / r`.

## External Attribution
- Idris Ali Shaik (`FirstPassageLinearTransport`, commit `7239f88`).
- Hiroyuki Nashida (`doi:10.5281/zenodo.22986670`, `collatz-fixed-barrier-power-saving`, tag `r8`).

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
-/

namespace PostTaoBridge.OddCShaikRecertificationBase

open Filter
open scoped BigOperators Real Topology
open PostTaoBridge.OddCShaikParityAndAffineBase
open PostTaoBridge.OddCShaikEntropyBarrierBase
open PostTaoBridge.OddCShaikEnvelopeBase
open PostTaoBridge.OddCShaikLossTransportBase

noncomputable section

/-! ## 1. Minimal `StageSetup` and Stopped-Map Block Lengths -/

/-- Shell-scaled first-passage target `2 ^ floor(r * M)`. -/
def targetScale (r : ℝ) (M : ℕ) : ℕ := 2 ^ ⌊r * M⌋₊

/-- Target exponent for a rational contraction parameter. -/
def rationalTargetRank (r : ℚ) (m : ℕ) : ℕ := ⌊(r : ℝ) * (m : ℝ)⌋₊

theorem targetScale_rat (r : ℚ) (m : ℕ) :
    targetScale (r : ℝ) m = 2 ^ rationalTargetRank r m := by rfl

/-- Minimal scalar interface required by one odd-`c` stopped-map stage (`horizon_small` omitted). -/
structure StageSetup (r eta : ℝ) where
  M0 : ℕ
  r_pos : 0 < r
  r_lt_one : r < 1
  eta_pos : 0 < eta
  eta_le_one : eta ≤ 1
  target_one_lt : ∀ M, M0 ≤ M → 1 < targetScale r M
  target_lt_shell : ∀ M, M0 ≤ M → targetScale r M < 2 ^ M
  terminal_budget : ∀ M, M0 ≤ M →
    centralOrbitScale M * ((2 : ℝ) ^ (M + 1)) ^ (1 + eta) ≤ targetScale r M

/-- Least odd-`c` passage time at most `H`, totalised as `0` if none exists. -/
def boundedFirstPassageC (c Y H n : ℕ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, k ≤ H ∧ orbitC c k n ≤ Y then Nat.find h else 0

theorem boundedFirstPassageC_eq_find {c Y H n : ℕ}
    (h : ∃ k : ℕ, k ≤ H ∧ orbitC c k n ≤ Y) :
    boundedFirstPassageC c Y H n = Nat.find h := by
  classical
  unfold boundedFirstPassageC; exact dite_eq_left h

theorem boundedFirstPassageC_le {c Y H n : ℕ}
    (h : ∃ k : ℕ, k ≤ H ∧ orbitC c k n ≤ Y) :
    boundedFirstPassageC c Y H n ≤ H := by
  rw [boundedFirstPassageC_eq_find h]; exact (Nat.find_spec h).1

theorem boundedFirstPassageC_spec {c Y H n : ℕ}
    (h : ∃ k : ℕ, k ≤ H ∧ orbitC c k n ≤ Y) :
    orbitC c (boundedFirstPassageC c Y H n) n ≤ Y := by
  rw [boundedFirstPassageC_eq_find h]; exact (Nat.find_spec h).2

theorem boundedFirstPassageC_isFirstPassage {c Y H n : ℕ}
    (h : ∃ k : ℕ, k ≤ H ∧ orbitC c k n ≤ Y) :
    IsFirstPassageC c Y n (boundedFirstPassageC c Y H n) := by
  refine ⟨boundedFirstPassageC_spec h, fun j hj => ?_⟩
  by_contra hnot
  have hmin : boundedFirstPassageC c Y H n ≤ j := by
    rw [boundedFirstPassageC_eq_find h]
    exact Nat.find_min' h ⟨hj.le.trans (boundedFirstPassageC_le h), by omega⟩
  omega

/-- Startup-totalised odd-`c` stopped-map block length. -/
def stageLengthC (c : ℕ) {r eta : ℝ} (p : StageSetup r eta) (n : ℕ) : ℕ :=
  if p.M0 ≤ Nat.log 2 n then
    boundedFirstPassageC c (targetScale r (Nat.log 2 n)) (Nat.log 2 n) n
  else 0

theorem terminal_witness_c {c : ℕ} {r eta : ℝ} (p : StageSetup r eta)
    {M n : ℕ} (hM : p.M0 ≤ M) (hnShell : n ∈ dyadicShell M)
    (hnGood : n ∈ initialWindowGoodC c eta) :
    orbitC c M n ≤ targetScale r M := by
  have hlog := log_two_eq_of_mem_dyadicShell hnShell
  have henv := hnGood M (by simp [hlog])
  have hnUpper : (n : ℝ) ≤ (2 : ℝ) ^ (M + 1) := by
    exact_mod_cast (mem_dyadicShell.mp hnShell).2.le
  have hpow : (n : ℝ) ^ (1 + eta) ≤ ((2 : ℝ) ^ (M + 1)) ^ (1 + eta) :=
    Real.rpow_le_rpow (by positivity) hnUpper (by linarith [p.eta_pos])
  have hreal : (orbitC c M n : ℝ) ≤ targetScale r M :=
    henv.2.trans ((mul_le_mul_of_nonneg_left hpow (centralOrbitScale_pos M).le).trans
      (p.terminal_budget M hM))
  exact_mod_cast hreal

theorem bounded_passage_exists_c {c : ℕ} {r eta : ℝ} (p : StageSetup r eta)
    {M n : ℕ} (hM : p.M0 ≤ M) (hnShell : n ∈ dyadicShell M)
    (hnGood : n ∈ initialWindowGoodC c eta) :
    ∃ k : ℕ, k ≤ M ∧ orbitC c k n ≤ targetScale r M :=
  ⟨M, le_rfl, terminal_witness_c p hM hnShell hnGood⟩

theorem stageLengthC_eq_bounded {c : ℕ} {r eta : ℝ} (p : StageSetup r eta)
    {M n : ℕ} (hM : p.M0 ≤ M) (hnShell : n ∈ dyadicShell M) :
    stageLengthC c p n = boundedFirstPassageC c (targetScale r M) M n := by
  simp [stageLengthC, log_two_eq_of_mem_dyadicShell hnShell, hM]

theorem stageLengthC_le_shell {c : ℕ} {r eta : ℝ} (p : StageSetup r eta)
    {M n : ℕ} (hM : p.M0 ≤ M) (hnShell : n ∈ dyadicShell M)
    (hnGood : n ∈ initialWindowGoodC c eta) :
    stageLengthC c p n ≤ M := by
  rw [stageLengthC_eq_bounded p hM hnShell]
  exact boundedFirstPassageC_le (bounded_passage_exists_c p hM hnShell hnGood)

theorem stageLengthC_isFirstPassage {c : ℕ} {r eta : ℝ} (p : StageSetup r eta)
    {M n : ℕ} (hM : p.M0 ≤ M) (hnShell : n ∈ dyadicShell M)
    (hnGood : n ∈ initialWindowGoodC c eta) :
    IsFirstPassageC c (targetScale r M) n (stageLengthC c p n) := by
  rw [stageLengthC_eq_bounded p hM hnShell]
  exact boundedFirstPassageC_isFirstPassage (bounded_passage_exists_c p hM hnShell hnGood)

theorem stageLengthC_pos {c : ℕ} {r eta : ℝ} (p : StageSetup r eta)
    {M n : ℕ} (hM : p.M0 ≤ M) (hnShell : n ∈ dyadicShell M)
    (hnGood : n ∈ initialWindowGoodC c eta) :
    0 < stageLengthC c p n := by
  have hfp := stageLengthC_isFirstPassage p hM hnShell hnGood
  by_contra hzero
  have hz : stageLengthC c p n = 0 := Nat.eq_zero_of_not_pos hzero
  have hle : n ≤ targetScale r M := by simpa [hz] using hfp.1
  have hlt := p.target_lt_shell M hM
  have hge := (mem_dyadicShell.mp hnShell).1
  omega

theorem central_terminal_identity (eta : ℝ) (M : ℕ) :
    centralOrbitScale M * ((2 : ℝ) ^ (M + 1)) ^ (1 + eta) =
      (2 : ℝ) ^ ((a0 + eta) * M + 1 + eta) := by
  rw [centralOrbitScale_eq_two_rpow_neg_gap,
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
  congr 1; unfold driftGap; push_cast; ring

/-- Universal `c`-independent existence of a minimal `StageSetup` for `a0 < r < 1`, `0 < eta < r - a0`. -/
theorem exists_stageSetup_minimal {r eta : ℝ}
    (ha0r : a0 < r) (hr1 : r < 1) (heta0 : 0 < eta) (hetaGap : eta < r - a0) :
    Nonempty (StageSetup r eta) := by
  have hr0 : 0 < r := a0_pos.trans ha0r
  let g := r - a0 - eta
  have hg : 0 < g := by dsimp [g]; linarith
  obtain ⟨Mlin : ℕ, hMlin⟩ := exists_nat_gt ((2 + eta) / g)
  obtain ⟨Mone : ℕ, hMone⟩ := exists_nat_gt (2 / r)
  let M0 := max 1 (max Mlin Mone)
  refine ⟨{
    M0 := M0
    r_pos := hr0
    r_lt_one := hr1
    eta_pos := heta0
    eta_le_one := by linarith [a0_pos]
    target_one_lt := fun M hM => by
      have hMR : (Mone : ℝ) ≤ M := by
        exact_mod_cast (le_max_right Mlin Mone).trans ((le_max_right 1 _).trans hM)
      have hbase := hMone; rw [div_lt_iff₀ hr0] at hbase
      have hfl : r * (M : ℝ) - 1 < (⌊r * (M : ℝ)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
      have hflN : 1 < ⌊r * (M : ℝ)⌋₊ := by exact_mod_cast (by nlinarith : (1 : ℝ) < ⌊r * (M : ℝ)⌋₊)
      exact Nat.one_lt_pow (by omega) (by omega)
    target_lt_shell := fun M hM => by
      have hMpos : (0 : ℝ) < M := by exact_mod_cast lt_of_lt_of_le (by omega) ((le_max_left 1 _).trans hM)
      have hflLe : (⌊r * (M : ℝ)⌋₊ : ℝ) ≤ r * M := Nat.floor_le (by positivity)
      have hflLt : ⌊r * (M : ℝ)⌋₊ < M := by exact_mod_cast (by nlinarith : (⌊r * (M : ℝ)⌋₊ : ℝ) < M)
      exact Nat.pow_lt_pow_right (by norm_num) hflLt
    terminal_budget := fun M hM => by
      have hMR : (Mlin : ℝ) ≤ M := by
        exact_mod_cast (le_max_left Mlin Mone).trans ((le_max_right 1 _).trans hM)
      have hbase := hMlin; rw [div_lt_iff₀ hg] at hbase
      have hfl : r * (M : ℝ) - 1 < (⌊r * (M : ℝ)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
      have hExp : (a0 + eta) * M + 1 + eta ≤ (⌊r * (M : ℝ)⌋₊ : ℝ) := by
        dsimp [g] at hbase; nlinarith
      rw [central_terminal_identity eta M]
      unfold targetScale; rw [Nat.cast_pow, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp }⟩

/-! ## 2. Certified Re-Certification Runs -/

theorem parentRank_le_rationalTargetBudget {r : ℚ} (hr : 0 < r) (m : ℕ) :
    (m : ℚ) ≤ ((rationalTargetRank r m + 1 : ℕ) : ℚ) / r := by
  apply (le_div_iff₀ hr).2
  have hlt := Nat.lt_floor_add_one ((r : ℝ) * (m : ℝ))
  exact_mod_cast (by simpa [rationalTargetRank, mul_comm] using hlt.le :
    (m : ℝ) * (r : ℝ) ≤ (rationalTargetRank r m + 1 : ℕ))

theorem rationalTargetRank_lt_parent {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1) {m : ℕ} (hm : 0 < m) :
    rationalTargetRank r m < m := by
  rw [rationalTargetRank, Nat.floor_lt (by positivity)]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hrR : (r : ℝ) < 1 := by exact_mod_cast hr1
  nlinarith

/-- Nonempty finite run of certified odd-`c` stopped-map blocks. -/
inductive RecertificationRunC (c : ℕ) {r : ℚ} {eta : ℝ}
    (p : StageSetup (r : ℝ) eta) (n : ℕ) : ℕ → ℕ → Prop
  | first {m : ℕ} (hm0 : p.M0 ≤ m) (hnShell : n ∈ dyadicShell m)
      (hnGood : n ∈ initialWindowGoodC c eta) :
      RecertificationRunC c p n (stageLengthC c p n) (rationalTargetRank r m)
  | next {elapsed qprev m : ℕ} (hrun : RecertificationRunC c p n elapsed qprev)
      (hm0 : p.M0 ≤ m) (hsourceShell : orbitC c elapsed n ∈ dyadicShell m)
      (hsourceGood : orbitC c elapsed n ∈ initialWindowGoodC c eta) :
      RecertificationRunC c p n (elapsed + stageLengthC c p (orbitC c elapsed n))
        (rationalTargetRank r m)

theorem RecertificationRunC.currentRank_pos {c : ℕ} {r : ℚ} {eta : ℝ}
    {p : StageSetup (r : ℝ) eta} {n elapsed q : ℕ}
    (hrun : RecertificationRunC c p n elapsed q) : 0 < q := by
  cases hrun with
  | @first m hm0 _ _ =>
    have ht := p.target_one_lt m hm0; rw [targetScale_rat] at ht
    by_contra hq; simp [Nat.eq_zero_of_not_pos hq] at ht
  | @next _ _ m _ hm0 _ _ =>
    have ht := p.target_one_lt m hm0; rw [targetScale_rat] at ht
    by_contra hq; simp [Nat.eq_zero_of_not_pos hq] at ht

theorem RecertificationRunC.elapsed_pos {c : ℕ} {r : ℚ} {eta : ℝ}
    {p : StageSetup (r : ℝ) eta} {n elapsed q : ℕ}
    (hrun : RecertificationRunC c p n elapsed q) : 0 < elapsed := by
  cases hrun with
  | first hm0 hnShell hnGood => exact stageLengthC_pos p hm0 hnShell hnGood
  | next _ hm0 hss hsg => have := stageLengthC_pos p hm0 hss hsg; omega

theorem RecertificationRunC.toCertifiedRankChain {c : ℕ} {r : ℚ} {eta : ℝ}
    {p : StageSetup (r : ℝ) eta} {n elapsed q : ℕ}
    (hrun : RecertificationRunC c p n elapsed q) :
    CertifiedRankChainC c r n elapsed q := by
  have hr : 0 < r := by exact_mod_cast p.r_pos
  have hr1 : r < 1 := by exact_mod_cast p.r_lt_one
  induction hrun with
  | @first m hm0 hnShell hnGood =>
    exact CertifiedRankChainC.first
      (by simpa [targetScale_rat] using stageLengthC_isFirstPassage p hm0 hnShell hnGood)
      (stageLengthC_le_shell p hm0 hnShell hnGood)
      (parentRank_le_rationalTargetBudget hr m)
  | @next elapsed qprev m _ hm0 hss hsg ih =>
    have hpow : 2 ^ m ≤ 2 ^ qprev := (mem_dyadicShell.mp hss).1.trans ih.directFirstPassage.1
    have hmq : m ≤ qprev := (Nat.pow_le_pow_iff_right (by norm_num)).1 hpow
    have hmpos : 0 < m := by
      have ht := p.target_one_lt m hm0
      by_contra hm; have hm0' : m = 0 := Nat.eq_zero_of_not_pos hm; subst hm0'
      norm_num [targetScale] at ht
    have hgap : rationalTargetRank r m < qprev :=
      (rationalTargetRank_lt_parent hr.le hr1 hmpos).trans_le hmq
    exact CertifiedRankChainC.next ih hgap
      (by simpa [targetScale_rat] using stageLengthC_isFirstPassage p hm0 hss hsg)
      (stageLengthC_le_shell p hm0 hss hsg)
      (parentRank_le_rationalTargetBudget hr m)

/-! ## 3. First-Bad Landing Band & Envelope -/

/-- Half-open first-passage landing band `(2 ^ (q - 1), 2 ^ q]`. -/
def landingBand (q : ℕ) : Finset ℕ := Finset.Ioc (2 ^ (q - 1)) (2 ^ q)

/-- Points in `landingBand q` failing `initialWindowGoodC c t`. -/
def landingBadC (c q : ℕ) (t : ℝ) : Finset ℕ := by
  classical
  exact (landingBand q).filter fun y => y ∉ initialWindowGoodC c t

@[simp] theorem mem_landingBadC {c q y : ℕ} {t : ℝ} :
    y ∈ landingBadC c q t ↔ 2 ^ (q - 1) < y ∧ y ≤ 2 ^ q ∧ y ∉ initialWindowGoodC c t := by
  classical
  simp [landingBadC, landingBand, and_assoc]

theorem mem_shellInitialWindowBadC_iff {c M n : ℕ} {t : ℝ} :
    n ∈ shellInitialWindowBadC c M t ↔ n ∈ dyadicShell M ∧ n ∉ initialWindowGoodC c t := by
  classical
  simp only [shellInitialWindowBadC, Finset.mem_filter, initialWindowGoodC, Set.mem_ofPred_eq]
  refine and_congr_right fun hn => ?_
  rw [log_two_eq_of_mem_dyadicShell hn]
  push Not
  constructor
  · rintro ⟨k, hk, h | h⟩
    · exact ⟨k, hk, fun hle => False.elim ((not_lt_of_ge hle) h)⟩
    · exact ⟨k, hk, fun _ => h⟩
  · rintro ⟨k, hk, hfail⟩
    by_cases hle : centralOrbitScale k * (n : ℝ) ^ (1 - t) ≤ (orbitC c k n : ℝ)
    · exact ⟨k, hk, Or.inr (hfail hle)⟩
    · exact ⟨k, hk, Or.inl (lt_of_not_ge hle)⟩

theorem landingBadC_subset_insert_shellBad {c q : ℕ} (hq : 1 ≤ q) (t : ℝ) :
    landingBadC c q t ⊆ insert (2 ^ q) (shellInitialWindowBadC c (q - 1) t) := by
  classical
  intro y hy
  have hmem := mem_landingBadC.mp hy
  by_cases hyTop : y = 2 ^ q
  · simp [hyTop]
  · have hyShell : y ∈ dyadicShell (q - 1) :=
      mem_dyadicShell.mpr ⟨hmem.1.le, by simpa [Nat.sub_add_cancel hq] using lt_of_le_of_ne hmem.2.1 hyTop⟩
    simp [mem_shellInitialWindowBadC_iff.mpr ⟨hyShell, hmem.2.2⟩]

theorem eventually_interval_card_landingBadC_adjustable_le {c : ℕ} (hc : c % 2 = 1)
    {lambda t : ℝ} (hlambda0 : 0 ≤ lambda) (hlambda1 : lambda < 1)
    (ht0 : 0 < t) (htA : t < a0) :
    ∀ᶠ L : ℕ in atTop, ∀ U q : ℕ, q ∈ Finset.Icc L U →
      ((landingBadC c q t).card : ℝ) ≤
        1 + (2 : ℝ) ^ q *
          Real.exp (-(((q - 1 : ℕ) : ℝ) *
            binaryBarrierRate (adjustableBarrierDisplacement lambda t))) := by
  obtain ⟨M0, hM0⟩ := eventually_atTop.1
    (eventually_card_shellInitialWindowBad_adjustable_le_c hc hlambda0 hlambda1 ht0 htA)
  rw [eventually_atTop]
  refine ⟨M0 + 1, fun L hL U q hq => ?_⟩
  have hqL : L ≤ q := (Finset.mem_Icc.mp hq).1
  have hq1 : 1 ≤ q := by omega
  have hshell := hM0 (q - 1) (by omega)
  have hcard : ((landingBadC c q t).card : ℝ) ≤
      ((shellInitialWindowBadC c (q - 1) t).card : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_card (landingBadC_subset_insert_shellBad hq1 t)).trans
      (Finset.card_insert_le _ _)
  rw [Nat.sub_add_cancel hq1] at hshell
  linarith

/-- Union of loss-filtered odd-`c` first-passage sources hitting `landingBadC` across `[L, U]`. -/
def firstBadLandingEnvelopeC (c M L U H : ℕ) (r : ℚ) (t : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc L U).biUnion fun q =>
    lossFilteredTransportedSourcesC c M (2 ^ q) H (landingBadC c q t)
      ((c : ℚ) * ((q + 2 : ℕ) : ℚ) / r)

/-- Generated first-bad witness produced by a certified odd-`c` rank chain. -/
def HasGeneratedFirstBadLandingC (c : ℕ) (r : ℚ) (t : ℝ) (n L U H : ℕ) : Prop :=
  ∃ h q : ℕ, L ≤ q ∧ q ≤ U ∧ 1 ≤ h ∧ h ≤ H ∧
    CertifiedRankChainC c r n h q ∧ orbitC c h n ∈ landingBadC c q t

/-- Sources in `dyadicShell M` carrying a generated first-bad odd-`c` witness. -/
def generatedFirstBadSourcesC (c M L U H : ℕ) (r : ℚ) (t : ℝ) : Finset ℕ := by
  classical
  exact (dyadicShell M).filter fun n => HasGeneratedFirstBadLandingC c r t n L U H

@[simp] theorem mem_generatedFirstBadSourcesC {c M L U H n : ℕ} {r : ℚ} {t : ℝ} :
    n ∈ generatedFirstBadSourcesC c M L U H r t ↔
      n ∈ dyadicShell M ∧ HasGeneratedFirstBadLandingC c r t n L U H := by
  classical
  simp [generatedFirstBadSourcesC]

theorem RecertificationRunC.endpoint_mem_landingBadC {c : ℕ} (hc : c % 2 = 1)
    {r : ℚ} {eta : ℝ} {p : StageSetup (r : ℝ) eta} {n elapsed q : ℕ}
    (hrun : RecertificationRunC c p n elapsed q)
    (hbad : orbitC c elapsed n ∉ initialWindowGoodC c eta) :
    orbitC c elapsed n ∈ landingBadC c q eta := by
  have hband := firstPassageC_band hc hrun.elapsed_pos hrun.toCertifiedRankChain.directFirstPassage
  have hq := hrun.currentRank_pos
  rw [mem_landingBadC]
  refine ⟨?_, hband.2, hbad⟩
  rw [show q = (q - 1) + 1 by omega, pow_succ] at hband; omega

theorem RecertificationRunC.toGeneratedFirstBadLandingC {c : ℕ} (hc : c % 2 = 1)
    {r : ℚ} {eta : ℝ} {p : StageSetup (r : ℝ) eta} {n elapsed q L U H : ℕ}
    (hrun : RecertificationRunC c p n elapsed q)
    (hLq : L ≤ q) (hqU : q ≤ U) (hhH : elapsed ≤ H)
    (hbad : orbitC c elapsed n ∉ initialWindowGoodC c eta) :
    HasGeneratedFirstBadLandingC c r eta n L U H :=
  ⟨elapsed, q, hLq, hqU, hrun.elapsed_pos, hhH, hrun.toCertifiedRankChain,
    hrun.endpoint_mem_landingBadC hc hbad⟩

theorem generatedFirstBadSourcesC_card_le {c M L U H : ℕ} {r : ℚ} (hc : c % 2 = 1)
    (t : ℝ) (hr : 0 < r) (hUM : U < M)
    (hsmall : ∀ q ∈ Finset.Icc L U,
      (((c : ℚ) * ((q + 2 : ℕ) : ℚ) / r) / ((2 ^ q : ℕ) : ℚ)) ≤ 1 / 3) :
    ((generatedFirstBadSourcesC c M L U H r t).card : ℚ) ≤
      ∑ q ∈ Finset.Icc L U,
        (H : ℚ) * (1 + 3 * ((c : ℚ) * ((q + 2 : ℕ) : ℚ) / r)) *
          (2 : ℚ) ^ M / (2 : ℚ) ^ q * ((landingBadC c q t).card : ℚ) := by
  classical
  have hsub : generatedFirstBadSourcesC c M L U H r t ⊆
      firstBadLandingEnvelopeC c M L U H r t := by
    intro n hn
    rcases (mem_generatedFirstBadSourcesC.mp hn) with ⟨hShell, h, q, hLq, hqU, hh1, hhH, hch, hbad⟩
    unfold firstBadLandingEnvelopeC
    refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_Icc.mpr ⟨hLq, hqU⟩, ?_⟩
    exact mem_lossFilteredTransportedSourcesC.mpr
      ⟨hShell, h, hh1, hhH, hch.directFirstPassage, hbad, hch.scaledReverseLossC_le hc hr⟩
  have hcard : ((generatedFirstBadSourcesC c M L U H r t).card : ℚ) ≤
      ∑ q ∈ Finset.Icc L U,
        ((lossFilteredTransportedSourcesC c M (2 ^ q) H (landingBadC c q t)
          ((c : ℚ) * ((q + 2 : ℕ) : ℚ) / r)).card : ℚ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (card_biUnion_le_sum _ _)
  refine hcard.trans (Finset.sum_le_sum fun q hq => ?_)
  have hYM : 2 ^ q < 2 ^ M := Nat.pow_lt_pow_right (by omega) ((Finset.mem_Icc.mp hq).2.trans_lt hUM)
  simpa using lossFiltered_arbitraryTarget_transport_uniform_c hc
    (landingBadC c q t) (by positivity) (by positivity) (hsmall q hq) hYM

/-! ## 4. Exponential Terminal Tail & Linear-in-`c` Terminal Profile -/

/-- Constant for absorbing one linear rank factor before summing the geometric tail. -/
def weightedTailConstant (a a' : ℝ) : ℝ := (1 + 1 / (a - a')) / (1 - Real.exp (-a'))

theorem weightedTailConstant_pos {a a' : ℝ} (ha' : 0 < a') (haa' : a' < a) :
    0 < weightedTailConstant a a' :=
  div_pos (by linarith [one_div_pos.mpr (sub_pos.mpr haa')])
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))

theorem weighted_exp_Icc_le {a a' : ℝ} (ha' : 0 < a') (haa' : a' < a) (L U : ℕ) :
    ∑ q ∈ Finset.Icc L U, ((q + 1 : ℕ) : ℝ) * Real.exp (-(a * (q : ℝ))) ≤
      weightedTailConstant a a' * Real.exp (-(a' * (L : ℝ))) := by
  let g := a - a'
  let C := 1 + 1 / g
  have hg : 0 < g := sub_pos.mpr haa'
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hterm : ∀ q : ℕ, ((q + 1 : ℕ) : ℝ) * Real.exp (-(a * (q : ℝ))) ≤
      C * (Real.exp (-a')) ^ q := fun q => by
    have hlin : ((q + 1 : ℕ) : ℝ) ≤ C * (g * (q : ℝ) + 1) := by
      have : C * (g * (q : ℝ) + 1) = ((q + 1 : ℕ) : ℝ) + (g * (q : ℝ) + 1 / g) := by
        dsimp [C]; field_simp [hg.ne']; push_cast; ring
      rw [this]; linarith [mul_nonneg hg.le (Nat.cast_nonneg q), one_div_nonneg.mpr hg.le]
    have hpoly := hlin.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hC0)
    calc
      _ ≤ (C * Real.exp (g * (q : ℝ))) * Real.exp (-(a * (q : ℝ))) :=
        mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = C * Real.exp (-(a' * (q : ℝ))) := by
        rw [mul_assoc, ← Real.exp_add]; congr 1; congr 1; dsimp [g]; ring
      _ = _ := by rw [← Real.exp_nat_mul]; congr 2; ring
  have hgeom : ∑ q ∈ Finset.Icc L U, (Real.exp (-a')) ^ q ≤
      (Real.exp (-a')) ^ L / (1 - Real.exp (-a')) := by
    let x := Real.exp (-a')
    have hx0 : 0 ≤ x := (Real.exp_pos _).le
    have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hden : 0 < 1 - x := sub_pos.mpr hx1
    apply (le_div_iff₀ hden).2
    by_cases hLU : L ≤ U
    · suffices ∀ k, L ≤ k → (∑ q ∈ Finset.Icc L k, x ^ q) * (1 - x) = x ^ L - x ^ (k + 1) by
        linarith [this U hLU, pow_nonneg hx0 (U + 1)]
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp [pow_succ]; ring
      | succ k hk ih =>
        rw [show Finset.Icc L (k + 1) = insert (k + 1) (Finset.Icc L k) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), add_mul, ih, pow_succ (n := k + 1)]
        ring
    · rw [Finset.Icc_eq_empty (by omega)]; simp; positivity
  calc
    _ ≤ C * ∑ q ∈ Finset.Icc L U, (Real.exp (-a')) ^ q := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun q _ => hterm q
    _ ≤ C * ((Real.exp (-a')) ^ L / (1 - Real.exp (-a'))) :=
      mul_le_mul_of_nonneg_left hgeom hC0
    _ = weightedTailConstant a a' * Real.exp (-(a' * (L : ℝ))) := by
      unfold weightedTailConstant; dsimp [C, g]; rw [← Real.exp_nat_mul]
      rw [show (L : ℝ) * -a' = -(a' * (L : ℝ)) by ring]; ring

/-- Positive coefficient after replacing the two terminal exponentials by their slower rate. -/
def terminalTailPrefactor (b b' c' : ℝ) : ℝ :=
  weightedTailConstant (Real.log 2) c' + Real.exp b * weightedTailConstant b b'

/-- Explicit two-term terminal tail bound. -/
def terminalTailBound (b b' c' : ℝ) (L : ℕ) : ℝ :=
  weightedTailConstant (Real.log 2) c' * Real.exp (-(c' * (L : ℝ))) +
    Real.exp b * weightedTailConstant b b' * Real.exp (-(b' * (L : ℝ)))

theorem terminalTailPrefactor_pos {b b' c' : ℝ}
    (hb' : 0 < b') (hbb' : b' < b) (hc' : 0 < c') (hc2 : c' < Real.log 2) :
    0 < terminalTailPrefactor b b' c' := by
  have := weightedTailConstant_pos hc' hc2
  have := weightedTailConstant_pos hb' hbb'
  unfold terminalTailPrefactor; positivity

theorem terminalTailBound_le_minRate {b b' c' : ℝ}
    (hb' : 0 < b') (hbb' : b' < b) (hc' : 0 < c') (hc2 : c' < Real.log 2) (L : ℕ) :
    terminalTailBound b b' c' L ≤
      terminalTailPrefactor b b' c' * Real.exp (-(min b' c' * (L : ℝ))) := by
  have hdy : Real.exp (-(c' * (L : ℝ))) ≤ Real.exp (-(min b' c' * (L : ℝ))) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right b' c', Nat.cast_nonneg (α := ℝ) L])
  have hent : Real.exp (-(b' * (L : ℝ))) ≤ Real.exp (-(min b' c' * (L : ℝ))) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left b' c', Nat.cast_nonneg (α := ℝ) L])
  have h1 := mul_le_mul_of_nonneg_left hdy (weightedTailConstant_pos hc' hc2).le
  have h2 := mul_le_mul_of_nonneg_left hent
    (mul_nonneg (Real.exp_pos b).le (weightedTailConstant_pos hb' hbb').le)
  unfold terminalTailBound terminalTailPrefactor; linarith

theorem rank_transport_multiplier_le_c {c r : ℝ} (hc0 : 0 ≤ c) (hr : 0 < r) (q : ℕ) :
    1 + 3 * (c * ((q + 2 : ℕ) : ℝ) / r) ≤ (1 + 6 * c / r) * ((q + 1 : ℕ) : ℝ) := by
  have hq2 : ((q + 2 : ℕ) : ℝ) ≤ 2 * ((q + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) q]
  have hdiv : c * ((q + 2 : ℕ) : ℝ) / r ≤ c * (2 * ((q + 1 : ℕ) : ℝ)) / r :=
    (div_le_div_iff_of_pos_right hr).2 (mul_le_mul_of_nonneg_left hq2 hc0)
  have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) q]
  linarith [show (1 + 6 * c / r) * ((q + 1 : ℕ) : ℝ) =
    ((q + 1 : ℕ) : ℝ) + 3 * (c * (2 * ((q + 1 : ℕ) : ℝ)) / r) by ring]

/-- Complete odd-`c` terminal profile with linear-in-`c` prefactor `1 + 6 * c / r`. -/
theorem generatedFirstBadSourcesC_density_terminalProfile
    {c M L U H : ℕ} {r : ℚ} {t b b' c' : ℝ}
    (hc : c % 2 = 1) (hr : 0 < r) (hUM : U < M) (hL1 : 1 ≤ L)
    (hsmall : ∀ q ∈ Finset.Icc L U,
      (((c : ℚ) * ((q + 2 : ℕ) : ℚ) / r) / ((2 ^ q : ℕ) : ℚ)) ≤ 1 / 3)
    (hlanding : ∀ q ∈ Finset.Icc L U,
      ((landingBadC c q t).card : ℝ) ≤
        1 + (2 : ℝ) ^ q * Real.exp (-(((q - 1 : ℕ) : ℝ) * b)))
    (hb' : 0 < b') (hbb' : b' < b) (hc' : 0 < c') (hc2 : c' < Real.log 2) :
    ((generatedFirstBadSourcesC c M L U H r t).card : ℝ) / (2 : ℝ) ^ M ≤
      (H : ℝ) * (1 + 6 * (c : ℝ) / (r : ℝ)) * terminalTailBound b b' c' L := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hcard : ((generatedFirstBadSourcesC c M L U H r t).card : ℝ) ≤
      ∑ q ∈ Finset.Icc L U,
        (H : ℝ) * (1 + 3 * ((c : ℝ) * ((q + 2 : ℕ) : ℝ) / (r : ℝ))) *
          (2 : ℝ) ^ M / (2 : ℝ) ^ q * ((landingBadC c q t).card : ℝ) := by
    exact_mod_cast generatedFirstBadSourcesC_card_le hc t hr hUM hsmall
  let C : ℝ := 1 + 6 * (c : ℝ) / (r : ℝ)
  let prof : ℕ → ℝ := fun q => ((q + 1 : ℕ) : ℝ) *
    (Real.exp (-(Real.log 2 * (q : ℝ))) + Real.exp b * Real.exp (-(b * (q : ℝ))))
  have hpowM : (0 : ℝ) < 2 ^ M := by positivity
  have hdens : ∀ q : ℕ, 1 ≤ q → q ∈ Finset.Icc L U →
      ((landingBadC c q t).card : ℝ) / (2 : ℝ) ^ q ≤
        Real.exp (-(Real.log 2 * (q : ℝ))) + Real.exp b * Real.exp (-(b * (q : ℝ))) := by
    intro q hq1 hq
    have hpowq : (0 : ℝ) < 2 ^ q := by positivity
    have hdiv := (div_le_div_iff_of_pos_right hpowq).2 (hlanding q hq)
    rw [add_div, mul_div_cancel_left₀ _ hpowq.ne'] at hdiv
    have h2e : 1 / (2 : ℝ) ^ q = Real.exp (-(Real.log 2 * (q : ℝ))) := by
      have htwo : Real.exp (Real.log 2) = (2 : ℝ) := Real.exp_log (by norm_num)
      calc
        1 / (2 : ℝ) ^ q = 1 / (Real.exp (Real.log 2)) ^ q := by rw [htwo]
        _ = (Real.exp ((q : ℝ) * Real.log 2))⁻¹ := by rw [one_div, ← Real.exp_nat_mul]
        _ = Real.exp (-(Real.log 2 * (q : ℝ))) := by rw [← Real.exp_neg]; congr 1; ring
    rw [h2e] at hdiv
    refine hdiv.trans_eq ?_
    rw [← Real.exp_add]; congr 2; rw [Nat.cast_sub hq1]; push_cast; ring
  have hsum : ((generatedFirstBadSourcesC c M L U H r t).card : ℝ) ≤
      (2 : ℝ) ^ M * ((H : ℝ) * C * ∑ q ∈ Finset.Icc L U, prof q) := by
    refine hcard.trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro q hq
    have hq1 : 1 ≤ q := hL1.trans (Finset.mem_Icc.mp hq).1
    have hmult := rank_transport_multiplier_le_c (Nat.cast_nonneg c) hrR q
    have hHpow : 0 ≤ (H : ℝ) * (2 : ℝ) ^ M := by positivity
    calc
      _ = ((H : ℝ) * (2 : ℝ) ^ M) *
            (1 + 3 * ((c : ℝ) * ((q + 2 : ℕ) : ℝ) / (r : ℝ))) *
            (((landingBadC c q t).card : ℝ) / (2 : ℝ) ^ q) := by ring
      _ ≤ ((H : ℝ) * (2 : ℝ) ^ M) * (C * ((q + 1 : ℕ) : ℝ)) *
            (Real.exp (-(Real.log 2 * (q : ℝ))) + Real.exp b * Real.exp (-(b * (q : ℝ)))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hmult hHpow) (hdens q hq1 hq)
          (by positivity) (by positivity)
      _ = (2 : ℝ) ^ M * ((H : ℝ) * C * prof q) := by dsimp [prof]; ring
  have hnorm : ((generatedFirstBadSourcesC c M L U H r t).card : ℝ) / (2 : ℝ) ^ M ≤
      (H : ℝ) * C * ∑ q ∈ Finset.Icc L U, prof q :=
    (div_le_iff₀ hpowM).2 (by simpa [mul_assoc, mul_left_comm, mul_comm] using hsum)
  have htail : ∑ q ∈ Finset.Icc L U, prof q ≤ terminalTailBound b b' c' L := by
    have h1 := weighted_exp_Icc_le hc' hc2 L U
    have h2 := mul_le_mul_of_nonneg_left (weighted_exp_Icc_le hb' hbb' L U) (Real.exp_pos b).le
    have hsplit : ∑ q ∈ Finset.Icc L U, prof q =
        (∑ q ∈ Finset.Icc L U, ((q + 1 : ℕ) : ℝ) * Real.exp (-(Real.log 2 * (q : ℝ)))) +
          Real.exp b * ∑ q ∈ Finset.Icc L U, ((q + 1 : ℕ) : ℝ) * Real.exp (-(b * (q : ℝ))) := by
      simp_rw [prof, mul_add, Finset.sum_add_distrib]
      congr 1; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit]; unfold terminalTailBound; linarith
  exact hnorm.trans (mul_le_mul_of_nonneg_left htail (by dsimp [C]; positivity))

end

end PostTaoBridge.OddCShaikRecertificationBase
