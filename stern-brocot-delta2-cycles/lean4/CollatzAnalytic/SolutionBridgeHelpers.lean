/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic
import UnconditionalFlagships
import MainTheorem
import CollatzAnalytic.SharpK00PhaseTransitionCore
import CollatzAnalytic.Sharp2DK00K000PhaseTransitionCore
import CollatzAnalytic.UnconditionalBlockCountWuFloorCore
import CollatzAnalytic.ParametricKirchhoffPhaseTransitionCore
import CollatzAnalytic.GeneralPrimeKirchhoffOperatorCore
import CollatzAnalytic.TruncatedSubshiftKirchhoffCore
import CollatzAnalytic.GeneralPrimeTruncatedSubshiftKirchhoffCore
import CollatzAnalytic.GeneralPrimeKakutaniCornerCore
import CollatzAnalytic.MacroChainResolventKirchhoffCore
import CollatzAnalytic.SyracuseStepAlgebraAndAltCentreChainCore
import CollatzAnalytic.PeriodicCrossPrimeAndMultiPairPillaiCore

/-!
# Helper Bridges for `Solution.lean` (`CollatzAnalytic.SolutionBridgeHelpers`)

Holds non-contract definitional bridge lemmas extracted from `Solution.lean` so `Solution.lean`
stays compact (`< 650` lines) while every `CollatzChallenge.*` theorem remains declared directly
inside `Solution.lean` for `lake comparator`.
-/

namespace CollatzAnalytic.SolutionBridgeHelpers

open scoped BigOperators

lemma shortcutFn_iterate_eq_iterShortcut (t x : ℕ) :
    (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[t] x =
      CollatzAnalytic.CycleWordFoundations.iterShortcut t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih (CollatzAnalytic.CycleWordFoundations.shortcutStep x)

lemma collatzFn_iterate_eq_iterCollatz (k n : ℕ) :
    (fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k] n =
      CollatzLean.iterCollatz k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (CollatzLean.collatzStep n)

lemma collatzFn_iterate_eq_mainCollatzStep (k n : ℕ) :
    (fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k] n =
      MainTheorem.collatzStep^[k] n := rfl

lemma sol_onesPrefix_eq_onesTotal_extWord (L : ℕ) (w : Fin L → Bool) (k : ℕ) :
    ((Finset.range k).filter (fun i => if h : i < L then w ⟨i, h⟩ else false)).card =
      CollatzAnalytic.TwoSwapCutRotation.onesTotal k
        (CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase.extWord L w) := by
  unfold CollatzAnalytic.TwoSwapCutRotation.onesTotal
    CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase.extWord
  congr 1

lemma sol_isStrictBallot_iff (L : ℕ) (w : Fin L → Bool) :
    (List.range L).all (fun s => decide (2 ^ (s + 1) < 3 ^
        ((Finset.range (s + 1)).filter (fun i => if h : i < L then w ⟨i, h⟩ else false)).card)) = true ↔
      CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase.IsShiftedStrictBallot 0 0 L w := by
  rw [List.all_eq_true]
  constructor
  · intro h s
    have hs := of_decide_eq_true (h s.val (List.mem_range.mpr s.isLt))
    simpa only [Nat.zero_add, sol_onesPrefix_eq_onesTotal_extWord] using hs
  · intro h s hs
    have hs_lt : s < L := List.mem_range.mp hs
    apply decide_eq_true
    have hbal := h ⟨s, hs_lt⟩
    simpa only [Nat.zero_add, sol_onesPrefix_eq_onesTotal_extWord] using hbal

lemma sol_count00_eq (L : ℕ) (w : Fin L → Bool) :
    ((Finset.range (L - 1)).filter
      (fun i => if h : i + 1 < L then !w ⟨i, Nat.lt_of_succ_lt h⟩ && !w ⟨i + 1, h⟩ else false)).card =
      CollatzAnalytic.BoundedZeroZeroStarsAndBarsBase.countZeroZero L w := by
  unfold CollatzAnalytic.BoundedZeroZeroStarsAndBarsBase.countZeroZero
  congr 1; ext i
  simp only [Finset.mem_filter]
  by_cases h : i + 1 < L
  · cases h1 : w ⟨i, Nat.lt_of_succ_lt h⟩ <;> cases h2 : w ⟨i + 1, h⟩ <;> simp [h, h1, h2]
  · simp [h]

lemma sol_count000_eq (L : ℕ) (w : Fin L → Bool) :
    ((Finset.range (L - 2)).filter
      (fun i => if h : i + 2 < L then
        !w ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h)⟩ &&
        !w ⟨i + 1, Nat.lt_of_succ_lt h⟩ && !w ⟨i + 2, h⟩
      else false)).card =
      CollatzAnalytic.K00K000StarsAndBarsBase.countZeroZeroZero L w := by
  unfold CollatzAnalytic.K00K000StarsAndBarsBase.countZeroZeroZero
  congr 1; ext i
  simp only [Finset.mem_filter]
  by_cases h : i + 2 < L
  · cases h1 : w ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h)⟩ <;>
      cases h2 : w ⟨i + 1, Nat.lt_of_succ_lt h⟩ <;>
      cases h3 : w ⟨i + 2, h⟩ <;> simp [h, h1, h2, h3]
  · simp [h]

lemma sol_minM_eq_ballotMinM (t : ℕ) :
    ((List.range (t + 2)).find? (fun m => decide (2 ^ t < 3 ^ m))).getD (t + 1) =
      CollatzAnalytic.BallotShellParsevalBase.ballotMinM t := by
  have ht1 : 2 ^ t < 3 ^ (t + 1) :=
    lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_left (by decide) _)
  have hbm_le : CollatzAnalytic.BallotShellParsevalBase.ballotMinM t ≤ t + 1 :=
    CollatzAnalytic.BallotShellParsevalBase.ballotMinM_le_of_lt ht1
  have hbm_lt : 2 ^ t < 3 ^ CollatzAnalytic.BallotShellParsevalBase.ballotMinM t :=
    CollatzAnalytic.BallotShellParsevalBase.two_pow_lt_three_pow_ballotMinM t
  cases hfind : (List.range (t + 2)).find? (fun m => decide (2 ^ t < 3 ^ m)) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind (t + 1) (List.mem_range.mpr (by omega))
    exact absurd (decide_eq_true ht1) hnone
  | some m =>
    rw [Option.getD_some]
    obtain ⟨hpred, l₁, l₂, hsplit, hfail⟩ := List.find?_eq_some_iff_append.mp hfind
    have hm_lt : 2 ^ t < 3 ^ m := of_decide_eq_true hpred
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      have hbm_mem : CollatzAnalytic.BallotShellParsevalBase.ballotMinM t ∈ l₁ ++ m :: l₂ := by
        rw [← hsplit]; exact List.mem_range.mpr (by omega)
      have hpw : (l₁ ++ m :: l₂).Pairwise (· < ·) := by
        rw [← hsplit]; exact List.pairwise_lt_range
      rcases List.mem_append.mp hbm_mem with hmem1 | hmem2
      · have hf := hfail _ hmem1
        simp [decide_eq_true hbm_lt] at hf
      · rcases List.mem_cons.mp hmem2 with heq | hmem_tail
        · omega
        · have hlt_m : m < CollatzAnalytic.BallotShellParsevalBase.ballotMinM t :=
            (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 _ hmem_tail
          omega
    · exact CollatzAnalytic.BallotShellParsevalBase.ballotMinM_le_of_lt hm_lt

lemma sol_parityWord_eq (x₀ : ℕ) :
    (fun k : ℕ => decide ((fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[k] x₀ % 2 = 1)) =
      CollatzAnalytic.UnconditionalBlockCountWuFloorCore.shortcutParityWord x₀ := by
  funext k
  unfold CollatzAnalytic.UnconditionalBlockCountWuFloorCore.shortcutParityWord
  rw [shortcutFn_iterate_eq_iterShortcut]
  cases Nat.mod_two_eq_zero_or_one (CollatzAnalytic.CycleWordFoundations.iterShortcut k x₀) with
  | inl h => simp [h]
  | inr h => simp [h]

lemma sol_k00_bridge :
    let alphaBallot : ℝ := Real.log 2 / Real.log 3
    let rhoCrit : ℝ :=
      (Real.sqrt (alphaBallot * (1 - alphaBallot)) - (2 * alphaBallot - 1)) /
        (1 + Real.sqrt (alphaBallot / (1 - alphaBallot)))
    let onesPrefix : (L : ℕ) → (Fin L → Bool) → ℕ → ℕ :=
      fun L w k => ((Finset.range k).filter (fun i => if h : i < L then w ⟨i, h⟩ else false)).card
    let isStrictBallot : (L : ℕ) → (Fin L → Bool) → Bool :=
      fun L w => (List.range L).all (fun s => decide (2 ^ (s + 1) < 3 ^ onesPrefix L w (s + 1)))
    let count00 : (L : ℕ) → (Fin L → Bool) → ℕ :=
      fun L w =>
        ((Finset.range (L - 1)).filter
          (fun i => if h : i + 1 < L then !w ⟨i, Nat.lt_of_succ_lt h⟩ && !w ⟨i + 1, h⟩ else false)).card
    let minM : ℕ → ℕ :=
      fun t => ((List.range (t + 2)).find? (fun m => decide (2 ^ t < 3 ^ m))).getD (t + 1)
    ((95642 / 1000000 : ℝ) < rhoCrit ∧ rhoCrit < (95643 / 1000000 : ℝ)) ∧
    (∀ r : ℝ, 0 ≤ r → r < 1 - alphaBallot →
      (r < rhoCrit ↔
        (1 - alphaBallot) * (2 * alphaBallot - 1 + r) ^ 2 <
          alphaBallot * (1 - alphaBallot - r) ^ 2)) ∧
    (∀ α : ℝ, 0 ≤ α → α < rhoCrit →
      ∃ ε : ℝ, 0 < ε ∧ ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L →
        let K := Nat.floor (α * (L : ℝ))
        let B_L := Finset.univ.filter (fun w : Fin L → Bool =>
          isStrictBallot L w = true ∧ count00 L w ≤ K)
        ((B_L.filter (fun w => onesPrefix L w L ≤ minM L + Nat.floor (ε * (L : ℝ)))).card : ℝ) /
          (B_L.card : ℝ) ≤ C * (1 - η) ^ L) ∧
    (∀ α : ℝ, rhoCrit ≤ α → α ≤ 1 →
      ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        let K := Nat.floor (α * (L : ℝ))
        let B_L := Finset.univ.filter (fun w : Fin L → Bool =>
          isStrictBallot L w = true ∧ count00 L w ≤ K)
        c / ((L + 1 : ℝ) ^ 6) ≤
          ((B_L.filter (fun w => onesPrefix L w L = minM L)).card : ℝ) / (B_L.card : ℝ)) := by
  intro alphaBallot rhoCrit onesPrefix isStrictBallot count00 minM
  obtain ⟨hbr, hiff, hsub, hsup, _⟩ :=
    CollatzAnalytic.SharpK00PhaseTransitionCore.sharp_k00_phase_transition_subcritical_and_converse
  have hBL_eq : ∀ L K : ℕ,
      Finset.univ.filter (fun w : Fin L → Bool => isStrictBallot L w = true ∧ count00 L w ≤ K) =
      CollatzAnalytic.BoundedZeroZeroStarsAndBarsBase.k00BallotFinset L K := by
    intro L K; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      CollatzAnalytic.BoundedZeroZeroStarsAndBarsBase.k00BallotFinset,
      CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase.ballotFinset]
    dsimp only [isStrictBallot, count00, onesPrefix]
    exact and_congr (sol_isStrictBallot_iff L w) (by rw [sol_count00_eq L w])
  refine ⟨hbr, hiff, ?_, ?_⟩
  · intro α hα0 hα1
    obtain ⟨ε, hε, η, hη0, hη1, C, hC, hbd⟩ := hsub α hα0 hα1
    refine ⟨ε, hε, η, hη0, hη1, C, hC, fun L hL => ?_⟩
    have hspec := (hbd L hL).1
    dsimp only; rw [hBL_eq]
    have hfilt : (CollatzAnalytic.BoundedZeroZeroStarsAndBarsBase.k00BallotFinset L ⌊α * (L : ℝ)⌋₊).filter
        (fun w => onesPrefix L w L ≤ minM L + ⌊ε * (L : ℝ)⌋₊) =
        (CollatzAnalytic.BoundedZeroZeroStarsAndBarsBase.k00BallotFinset L ⌊α * (L : ℝ)⌋₊).filter
        (fun w => CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase.finOnes L w ≤
          CollatzAnalytic.BallotShellParsevalBase.ballotMinM L + ⌊ε * (L : ℝ)⌋₊) := by
      ext w; rw [Finset.mem_filter, Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      change onesPrefix L w L ≤ minM L + ⌊ε * (L : ℝ)⌋₊ ↔
        CollatzAnalytic.TwoSwapCutRotation.onesTotal L
          (CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase.extWord L w) ≤
          CollatzAnalytic.BallotShellParsevalBase.ballotMinM L + ⌊ε * (L : ℝ)⌋₊
      dsimp only [onesPrefix, minM]
      rw [sol_onesPrefix_eq_onesTotal_extWord L w L, sol_minM_eq_ballotMinM L]
    simpa only [hfilt] using hspec
  · intro α hα0 hα1
    obtain ⟨c, hc, L₀, hL₀, hbd⟩ := hsup α hα0 hα1
    refine ⟨c, hc, L₀, hL₀, fun L hL => ?_⟩
    have hspec := (hbd L hL).1
    dsimp only; rw [hBL_eq]
    have hfilt : (CollatzAnalytic.BoundedZeroZeroStarsAndBarsBase.k00BallotFinset L ⌊α * (L : ℝ)⌋₊).filter
        (fun w => onesPrefix L w L = minM L) =
        CollatzAnalytic.BoundedZeroZeroStarsAndBarsBase.k00BoundaryFinset L ⌊α * (L : ℝ)⌋₊ := by
      ext w; unfold CollatzAnalytic.BoundedZeroZeroStarsAndBarsBase.k00BoundaryFinset
      rw [Finset.mem_filter, Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      change onesPrefix L w L = minM L ↔
        CollatzAnalytic.TwoSwapCutRotation.onesTotal L
          (CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase.extWord L w) =
          CollatzAnalytic.BallotShellParsevalBase.ballotMinM L
      dsimp only [onesPrefix, minM]
      rw [sol_onesPrefix_eq_onesTotal_extWord L w L, sol_minM_eq_ballotMinM L]
    simpa only [hfilt] using hspec

lemma sol_2d_k00_k000_bridge :
    let alphaBallot : ℝ := Real.log 2 / Real.log 3
    let rhoCrit : ℝ :=
      (Real.sqrt (alphaBallot * (1 - alphaBallot)) - (2 * alphaBallot - 1)) /
        (1 + Real.sqrt (alphaBallot / (1 - alphaBallot)))
    let gammaStar2D : ℝ → ℝ → ℝ :=
      fun r₂ r₃ => alphaBallot * (1 - alphaBallot - 2 * r₂ + r₃) - (2 * alphaBallot - 1 + r₂) ^ 2
    let rhoCritNo000 : ℝ :=
      Real.sqrt (alphaBallot * (4 * alphaBallot - 1)) - (3 * alphaBallot - 1)
    let rhoCritClumpMax : ℝ :=
      ((Real.sqrt 5 - 5) * alphaBallot + 2) / 2
    let onesPrefix : (L : ℕ) → (Fin L → Bool) → ℕ → ℕ :=
      fun L w k => ((Finset.range k).filter (fun i => if h : i < L then w ⟨i, h⟩ else false)).card
    let isStrictBallot : (L : ℕ) → (Fin L → Bool) → Bool :=
      fun L w => (List.range L).all (fun s => decide (2 ^ (s + 1) < 3 ^ onesPrefix L w (s + 1)))
    let count00 : (L : ℕ) → (Fin L → Bool) → ℕ :=
      fun L w =>
        ((Finset.range (L - 1)).filter
          (fun i => if h : i + 1 < L then !w ⟨i, Nat.lt_of_succ_lt h⟩ && !w ⟨i + 1, h⟩ else false)).card
    let count000 : (L : ℕ) → (Fin L → Bool) → ℕ :=
      fun L w =>
        ((Finset.range (L - 2)).filter
          (fun i => if h : i + 2 < L then
            !w ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h)⟩ &&
            !w ⟨i + 1, Nat.lt_of_succ_lt h⟩ && !w ⟨i + 2, h⟩
          else false)).card
    let minM : ℕ → ℕ :=
      fun t => ((List.range (t + 2)).find? (fun m => decide (2 ^ t < 3 ^ m))).getD (t + 1)
    (∀ L m k₂ k₃ : ℕ, 1 ≤ L → m < L →
      (Finset.univ.filter (fun w : Fin L → Bool =>
          onesPrefix L w L = m ∧ count00 L w = k₂ ∧ count000 L w = k₃)).card =
        if k₂ = 0 then (if k₃ = 0 then Nat.choose (m + 1) (L - m) else 0)
        else Nat.choose (m + 1) (L - m - k₂) * Nat.choose (L - m - k₂) (k₂ - k₃) *
          Nat.choose (k₂ - 1) k₃) ∧
    ((87700 / 1000000 : ℝ) < rhoCritNo000 ∧ rhoCritNo000 < (87701 / 1000000 : ℝ)) ∧
    ((128076 / 1000000 : ℝ) < rhoCritClumpMax ∧ rhoCritClumpMax < (128077 / 1000000 : ℝ) ∧
      (133 / 100 : ℝ) * rhoCrit < rhoCritClumpMax ∧
      gammaStar2D rhoCritClumpMax rhoCritClumpMax = 0) ∧
    (∀ α : ℝ, 0 ≤ α → α < rhoCritNo000 →
      ∃ ε : ℝ, 0 < ε ∧ ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L →
        let K := Nat.floor (α * (L : ℝ))
        let B_L := Finset.univ.filter (fun w : Fin L → Bool =>
          isStrictBallot L w = true ∧ count000 L w = 0 ∧ count00 L w ≤ K)
        ((B_L.filter (fun w => onesPrefix L w L ≤ minM L + Nat.floor (ε * (L : ℝ)))).card : ℝ) /
          (B_L.card : ℝ) ≤ C * (1 - η) ^ L) ∧
    (∀ α : ℝ, rhoCritNo000 ≤ α → α ≤ 1 →
      ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        let K := Nat.floor (α * (L : ℝ))
        let B_L := Finset.univ.filter (fun w : Fin L → Bool =>
          isStrictBallot L w = true ∧ count000 L w = 0 ∧ count00 L w ≤ K)
        c / ((L + 1 : ℝ) ^ 5) ≤
          ((B_L.filter (fun w => onesPrefix L w L = minM L)).card : ℝ) / (B_L.card : ℝ)) ∧
    (rhoCrit < (11 / 100 : ℝ) ∧ 0 < gammaStar2D (11 / 100 : ℝ) (9 / 100 : ℝ) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, 2 ≤ L₀ ∧
        ∀ L : ℕ, L₀ ≤ L →
          let W_L := Finset.univ.filter (fun w : Fin L → Bool =>
            isStrictBallot L w = true ∧
              count00 L w ≤ Nat.floor ((11 / 100 : ℝ) * (L : ℝ)) ∧
              Nat.ceil ((9 / 100 : ℝ) * (L : ℝ)) ≤ count000 L w)
          0 < W_L.card ∧
          ((W_L.filter (fun w => onesPrefix L w L ≤ minM L + Nat.floor (ε * (L : ℝ)))).card : ℝ) /
            (W_L.card : ℝ) ≤ C * (1 - η) ^ L) := by
  intro alphaBallot rhoCrit gammaStar2D rhoCritNo000 rhoCritClumpMax
    onesPrefix isStrictBallot count00 count000 minM
  obtain ⟨hslice, _, hno000_br, hclump_br, _, _, hsub, hsup, hwit, _⟩ :=
    CollatzAnalytic.Sharp2DK00K000PhaseTransitionCore.sharp_2d_k00_k000_phase_transition_subcritical_and_converse
  have hno_eq : ∀ L K : ℕ,
      Finset.univ.filter (fun w : Fin L → Bool =>
        isStrictBallot L w = true ∧ count000 L w = 0 ∧ count00 L w ≤ K) =
      CollatzAnalytic.K00K000StarsAndBarsBase.no000BallotFinset L K := by
    intro L K; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      CollatzAnalytic.K00K000StarsAndBarsBase.no000BallotFinset,
      CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase.ballotFinset]
    dsimp only [count00, count000]
    exact and_congr (sol_isStrictBallot_iff L w) (by rw [sol_count000_eq L w, sol_count00_eq L w])
  have hwedge_eq : ∀ L K₂ K₃ : ℕ,
      Finset.univ.filter (fun w : Fin L → Bool =>
        isStrictBallot L w = true ∧ count00 L w ≤ K₂ ∧ K₃ ≤ count000 L w) =
      CollatzAnalytic.K00K000StarsAndBarsBase.k00k000WedgeBallotFinset L K₂ K₃ := by
    intro L K₂ K₃; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      CollatzAnalytic.K00K000StarsAndBarsBase.k00k000WedgeBallotFinset,
      CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase.ballotFinset]
    dsimp only [count00, count000]
    exact and_congr (sol_isStrictBallot_iff L w) (by rw [sol_count00_eq L w, sol_count000_eq L w])
  refine ⟨?_, hno000_br, hclump_br, ?_, ?_, ?_⟩
  · intro L m k₂ k₃ hL hm
    have heq : Finset.univ.filter (fun w : Fin L → Bool =>
        onesPrefix L w L = m ∧ count00 L w = k₂ ∧ count000 L w = k₃) =
        CollatzAnalytic.K00K000StarsAndBarsBase.k00k000Slice L m k₂ k₃ := by
      ext w; unfold CollatzAnalytic.K00K000StarsAndBarsBase.k00k000Slice
      rw [Finset.mem_filter, Finset.mem_filter]; refine and_congr_right fun _ => ?_
      change (onesPrefix L w L = m ∧ count00 L w = k₂ ∧ count000 L w = k₃) ↔
        (CollatzAnalytic.TwoSwapCutRotation.onesTotal L
          (CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase.extWord L w) = m ∧
        CollatzAnalytic.BoundedZeroZeroStarsAndBarsBase.countZeroZero L w = k₂ ∧
        CollatzAnalytic.K00K000StarsAndBarsBase.countZeroZeroZero L w = k₃)
      dsimp only [onesPrefix, count00, count000]
      rw [sol_onesPrefix_eq_onesTotal_extWord L w L, sol_count00_eq L w, sol_count000_eq L w]
    rw [heq]; exact hslice L m k₂ k₃ hL hm
  · intro α hα0 hα1
    obtain ⟨ε, hε, η, hη0, hη1, C, hC, hbd⟩ := hsub α hα0 hα1
    refine ⟨ε, hε, η, hη0, hη1, C, hC, fun L hL => ?_⟩
    dsimp only; rw [hno_eq]
    have hfilt : (CollatzAnalytic.K00K000StarsAndBarsBase.no000BallotFinset L ⌊α * (L : ℝ)⌋₊).filter
        (fun w => onesPrefix L w L ≤ minM L + ⌊ε * (L : ℝ)⌋₊) =
        (CollatzAnalytic.K00K000StarsAndBarsBase.no000BallotFinset L ⌊α * (L : ℝ)⌋₊).filter
        (fun w => CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase.finOnes L w ≤
          CollatzAnalytic.BallotShellParsevalBase.ballotMinM L + ⌊ε * (L : ℝ)⌋₊) := by
      ext w; rw [Finset.mem_filter, Finset.mem_filter]; refine and_congr_right fun _ => ?_
      change onesPrefix L w L ≤ minM L + ⌊ε * (L : ℝ)⌋₊ ↔
        CollatzAnalytic.TwoSwapCutRotation.onesTotal L
          (CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase.extWord L w) ≤
          CollatzAnalytic.BallotShellParsevalBase.ballotMinM L + ⌊ε * (L : ℝ)⌋₊
      dsimp only [onesPrefix, minM]
      rw [sol_onesPrefix_eq_onesTotal_extWord L w L, sol_minM_eq_ballotMinM L]
    simpa only [hfilt] using (hbd L hL).1
  · intro α hα0 hα1
    obtain ⟨c, hc, L₀, hL₀, hbd⟩ := hsup α hα0 hα1
    refine ⟨c, hc, L₀, hL₀, fun L hL => ?_⟩
    dsimp only; rw [hno_eq]
    have hfilt : (CollatzAnalytic.K00K000StarsAndBarsBase.no000BallotFinset L ⌊α * (L : ℝ)⌋₊).filter
        (fun w => onesPrefix L w L = minM L) =
        CollatzAnalytic.K00K000StarsAndBarsBase.no000BoundaryFinset L ⌊α * (L : ℝ)⌋₊ := by
      ext w; unfold CollatzAnalytic.K00K000StarsAndBarsBase.no000BoundaryFinset
      rw [Finset.mem_filter, Finset.mem_filter]; refine and_congr_right fun _ => ?_
      change onesPrefix L w L = minM L ↔
        CollatzAnalytic.TwoSwapCutRotation.onesTotal L
          (CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase.extWord L w) =
          CollatzAnalytic.BallotShellParsevalBase.ballotMinM L
      dsimp only [onesPrefix, minM]
      rw [sol_onesPrefix_eq_onesTotal_extWord L w L, sol_minM_eq_ballotMinM L]
    simpa only [hfilt] using (hbd L hL).1
  · obtain ⟨hgt, hgpos, ε, hε, η, hη0, hη1, C, hC, L₀, hL₀, hbd⟩ := hwit
    refine ⟨hgt, hgpos, ε, hε, η, hη0, hη1, C, hC, L₀, hL₀, fun L hL => ?_⟩
    dsimp only; rw [hwedge_eq]
    obtain ⟨hpos, hfrac, _⟩ := hbd L hL
    have hfilt : (CollatzAnalytic.K00K000StarsAndBarsBase.k00k000WedgeBallotFinset L
          ⌊(11 / 100 : ℝ) * (L : ℝ)⌋₊ ⌈(9 / 100 : ℝ) * (L : ℝ)⌉₊).filter
        (fun w => onesPrefix L w L ≤ minM L + ⌊ε * (L : ℝ)⌋₊) =
        (CollatzAnalytic.K00K000StarsAndBarsBase.k00k000WedgeBallotFinset L
          ⌊(11 / 100 : ℝ) * (L : ℝ)⌋₊ ⌈(9 / 100 : ℝ) * (L : ℝ)⌉₊).filter
        (fun w => CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase.finOnes L w ≤
          CollatzAnalytic.BallotShellParsevalBase.ballotMinM L + ⌊ε * (L : ℝ)⌋₊) := by
      ext w; rw [Finset.mem_filter, Finset.mem_filter]; refine and_congr_right fun _ => ?_
      change onesPrefix L w L ≤ minM L + ⌊ε * (L : ℝ)⌋₊ ↔
        CollatzAnalytic.TwoSwapCutRotation.onesTotal L
          (CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase.extWord L w) ≤
          CollatzAnalytic.BallotShellParsevalBase.ballotMinM L + ⌊ε * (L : ℝ)⌋₊
      dsimp only [onesPrefix, minM]
      rw [sol_onesPrefix_eq_onesTotal_extWord L w L, sol_minM_eq_ballotMinM L]
    exact ⟨hpos, by simpa only [hfilt] using hfrac⟩

lemma sol_blockcount_bridge :
    let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
    let parityWord : ℕ → ℕ → Bool := fun x₀ k => decide (shortcut^[k] x₀ % 2 = 1)
    let onesTotal : ℕ → (ℕ → Bool) → ℕ :=
      fun t w => ((Finset.range t).filter (fun i => w i = true)).card
    let isStrictBallot : ℕ → (ℕ → Bool) → Prop :=
      fun L w => ∀ t : ℕ, 1 ≤ t → t ≤ L → 2 ^ t < 3 ^ onesTotal t w
    let altRunCount : ℕ → (ℕ → Bool) → ℕ :=
      fun L w => if L = 0 then 0 else 1 + ((Finset.range (L - 1)).filter (fun t => w (t + 1) ≠ w t)).card
    (∀ r : ℕ, 2 ≤ r → 2 ∣ r → padicValNat 3 (2 ^ r - 1) = 1 + padicValNat 3 r) ∧
    (∃ C₉ : ℝ, 0 < C₉ ∧
      (∀ c : ℝ, c ≤ 2 / Real.log (Real.log 3 / Real.log 2) →
        ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ x₀ : ℕ,
          3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
          isStrictBallot L (parityWord x₀) →
          ¬ ((altRunCount L (parityWord x₀) : ℝ) ≤ c * Real.log (L : ℝ))) ∧
      (∀ K : ℕ, ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ x₀ : ℕ,
        3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
        isStrictBallot L (parityWord x₀) →
        ¬ (altRunCount L (parityWord x₀) ≤ K))) := by
  intro shortcut parityWord onesTotal isStrictBallot altRunCount
  obtain ⟨hlte, hgap, ⟨C₉, hC9, hlog_el, _, hbdd_el⟩, _, _, _, _⟩ :=
    CollatzAnalytic.UnconditionalBlockCountWuFloorCore.unconditional_blockcount_wu_floor_and_sublog_598_upgrade_core
  refine ⟨hlte, C₉, hC9, ?_, ?_⟩
  · intro c hc
    obtain ⟨L₀, hL₀, hel⟩ := hlog_el c (lt_of_le_of_lt hc hgap.2.2.2)
    refine ⟨L₀, hL₀, fun L hL x₀ hwu hbal hle => ?_⟩
    have hpw : parityWord x₀ = CollatzAnalytic.UnconditionalBlockCountWuFloorCore.shortcutParityWord x₀ :=
      sol_parityWord_eq x₀
    rw [hpw] at hbal hle
    exact hel L hL x₀ hwu hbal hle
  · intro K
    obtain ⟨L₀, hL₀, hel⟩ := hbdd_el K
    refine ⟨L₀, hL₀, fun L hL x₀ hwu hbal hle => ?_⟩
    have hpw : parityWord x₀ = CollatzAnalytic.UnconditionalBlockCountWuFloorCore.shortcutParityWord x₀ :=
      sol_parityWord_eq x₀
    rw [hpw] at hbal hle
    exact hel L hL x₀ hwu hbal hle

lemma sol_parametric_kirchhoff_bridge :
    let intMod3 : ℕ → ℤ → ℕ := fun r n => (n % ((3 : ℤ) ^ r)).toNat
    let mulMod3 : ℤ → ℕ → ℕ → ℕ := fun c r y => intMod3 r (c * (y : ℤ))
    let coprimeClasses : ℕ → Finset ℕ := fun r => (Finset.range (3 ^ r)).filter (fun x => x % 3 ≠ 0)
    let coprimeMean : ℕ → (ℕ → ℝ) → ℝ :=
      fun r f => (∑ x ∈ coprimeClasses r, f x) / ((coprimeClasses r).card : ℝ)
    let stepW : ℝ → ℕ → ℕ → ℝ :=
      fun s P a => (3 : ℝ) ^ s * (2 : ℝ) ^ (s * ((P - a : ℕ) : ℝ)) / ((2 : ℝ) ^ (s * (P : ℝ)) - 1)
    let K_param : ℤ → ℝ → ℕ → (ℕ → ℝ) → ℕ → ℝ :=
      fun c s r f y =>
        let Q : ℤ := (3 : ℤ) ^ r
        let P : ℕ := 2 * 3 ^ r
        let ym : ℤ := ((y % 3 ^ r : ℕ) : ℤ)
        (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, ∑ a ∈ Finset.Icc 1 P,
          let num : ℤ := (2 : ℤ) ^ a * (ym + (j : ℤ) * Q) - c
          if num % 3 = 0 ∧ (intMod3 r (num / 3)) % 3 ≠ 0 then
            stepW s P a * f (intMod3 r (num / 3))
          else 0
    let lam3 : ℝ → ℝ := fun s => (3 : ℝ) ^ (s - 1) / ((2 : ℝ) ^ s - 1)
    let h_param : ℤ → ℝ → ℕ → ℕ → ℝ :=
      fun c s r y => (lam3 s)⁻¹ ^ r * ((K_param c s r)^[r] (fun _ => 1) y)
    let sSing : ℝ := Real.log (3 / 2) / Real.log 2
    (∀ (c : ℤ) (s : ℝ) (r : ℕ), 0 < s → 1 ≤ r → c % 3 ≠ 0 → ∀ (f : ℕ → ℝ) (y : ℕ),
      ((K_param c s r)^[r] f) y = (lam3 s) ^ r * h_param c s r y * coprimeMean r f ∧
      K_param c s r (h_param c s r) y = lam3 s * h_param c s r y ∧
      h_param c s r (mulMod3 c r y) = h_param 1 s r y) ∧
    ((∃ C_L2 : ℝ, 0 < C_L2 ∧ ∀ {c : ℤ} {r : ℕ}, 1 ≤ r → c % 3 ≠ 0 →
        coprimeMean r (fun y => (h_param c 1 r y) ^ 2) ≤ C_L2 * ((r + 1 : ℕ) : ℝ) ^ 5) ∧
     (∀ {p : ℝ}, 1 < p → p < 2 → ∃ C_p : ℝ, 0 < C_p ∧ ∀ {c : ℤ} {r : ℕ}, 1 ≤ r → c % 3 ≠ 0 →
        coprimeMean r (fun y => (h_param c 1 r y) ^ p) ≤ C_p) ∧
     (∃ C_orl : ℝ, 0 < C_orl ∧ ∀ {c : ℤ} {r : ℕ}, 1 ≤ r → c % 3 ≠ 0 →
        coprimeMean r (fun y => h_param c 1 r y * Real.log (max (h_param c 1 r y) 1)) ≤ C_orl)) ∧
    (3 * (1 - (2 : ℝ) ^ (-sSing)) = 1 ∧
     ∀ (c : ℤ) (s : ℝ), sSing < s → c % 3 ≠ 0 → ∀ M : ℝ,
       ∃ r : ℕ, 1 ≤ r ∧ ∃ y ∈ coprimeClasses r, M ≤ h_param c s r y) := by
  intro intMod3 mulMod3 coprimeClasses coprimeMean stepW K_param lam3 h_param sSing
  obtain ⟨_, hmain, _, ⟨hL2, hLp, hOrl⟩, ⟨_, hsing_eq, _, hunbdd⟩, _⟩ :=
    CollatzAnalytic.ParametricKirchhoffPhaseTransitionCore.parametric_kirchhoff_nilpotency_lp_odd_c_transfer_and_kakutani_threshold_core
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨hsing_eq, hunbdd⟩⟩
  · intro c s r hs hr hc f y
    obtain ⟨h1, h2, h3, _⟩ := hmain c s r hs hr hc f y
    exact ⟨h1, h2, h3⟩
  · obtain ⟨C_L2, hC, hbd⟩ := hL2
    refine ⟨C_L2, hC, fun {c} {r} hr hc => ?_⟩
    have := hbd hr hc
    refine le_trans ?_ this
    apply le_of_eq; congr 1; funext y
    have h4 := (hmain c 1 r (by norm_num) hr hc (fun _ => 1) y).2.2.2
    exact congrArg (· ^ 2) h4
  · intro p hp1 hp2
    obtain ⟨C_p, hC, hbd⟩ := hLp hp1 hp2
    refine ⟨C_p, hC, fun {c} {r} hr hc => ?_⟩
    have := hbd hr hc
    refine le_trans ?_ this
    apply le_of_eq; congr 1; funext y
    have h4 := (hmain c 1 r (by norm_num) hr hc (fun _ => 1) y).2.2.2
    exact congrArg (· ^ p) h4
  · obtain ⟨C_orl, hC, hbd⟩ := hOrl
    refine ⟨C_orl, hC, fun {c} {r} hr hc => ?_⟩
    have := hbd hr hc
    refine le_trans ?_ this
    apply le_of_eq; congr 1; funext y
    have h4 := (hmain c 1 r (by norm_num) hr hc (fun _ => 1) y).2.2.2
    exact congrArg (fun x => x * Real.log (max x 1)) h4

lemma sol_chainComp_eq (p : ℕ) (c : ℤ) (r : ℕ) (As : ℕ → ℕ) (W : ℕ → ℕ → ℝ) (k : ℕ) :
    Nat.rec (motive := fun _ => (ℕ → ℝ) → ℕ → ℝ) (fun f => f)
      (fun j ih f =>
        CollatzAnalytic.SyracuseStepAlgebraBase.primeWeightedStepOp p c (As j) r (W j) (ih f)) k =
      CollatzAnalytic.SyracuseStepAlgebraBase.primeWeightedChainComp p c r As W k := by
  induction k with
  | zero => rfl
  | succ j ih =>
      funext f y
      change CollatzAnalytic.SyracuseStepAlgebraBase.primeWeightedStepOp p c (As j) r (W j)
        (Nat.rec (motive := fun _ => (ℕ → ℝ) → ℕ → ℝ) (fun f => f) _ j f) y = _
      rw [ih]; rfl

lemma sol_halvingSum_eq (L M : ℕ → ℕ) (k : ℕ) :
    (∑ i ∈ Finset.range k, (L i + 2 * M i)) =
      CollatzAnalytic.PeriodicCrossPrimeAndMultiPairPillaiCore.multiPairHalvingSum L M k := by
  induction k with
  | zero => rfl
  | succ j ih =>
      rw [Finset.sum_range_succ, ih]; rfl

lemma sol_stepSum_eq (L M : ℕ → ℕ) (k : ℕ) :
    (∑ i ∈ Finset.range k, (L i + M i)) =
      CollatzAnalytic.PeriodicCrossPrimeAndMultiPairPillaiCore.multiPairStepSum L M k := by
  induction k with
  | zero => rfl
  | succ j ih =>
      rw [Finset.sum_range_succ, ih]; rfl

lemma sol_impulseAccum_eq (L M : ℕ → ℕ) (k : ℕ) :
    Nat.rec (motive := fun _ => ℤ) 0
      (fun j acc =>
        (3 : ℤ) ^ (L j + M j) * acc +
          (2 : ℤ) ^ ((∑ i ∈ Finset.range j, (L i + 2 * M i)) + L j) *
            ((4 : ℤ) ^ (M j) - (3 : ℤ) ^ (M j))) k =
      CollatzAnalytic.PeriodicCrossPrimeAndMultiPairPillaiCore.multiPairImpulseAccum L M k := by
  induction k with
  | zero => rfl
  | succ j ih =>
      dsimp only
      rw [ih, sol_halvingSum_eq L M j]; rfl

lemma sol_nonperiodic_summable_bridge :
    let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
    ∃ C : ℝ, 0 < C ∧
      ∀ {x₀ : ℕ}, 1 ≤ x₀ → Function.Injective (fun n : ℕ => shortcut^[n] x₀) →
        Summable (fun n : ℕ => (1 : ℝ) / (shortcut^[n] x₀ : ℝ) ^ (19 / 20 : ℝ)) ∧
        ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 : ℝ) / (shortcut^[n] x₀ : ℝ) ^ (19 / 20 : ℝ) ≤ C := by
  intro shortcut
  obtain ⟨C, hC_pos, hbound⟩ := UnconditionalFlagships.nonperiodic_shortcut_orbit_nineteen_twentieths_summable
  refine ⟨C, hC_pos, ?_⟩
  intro x₀ hx₀ hinj
  have hfun : (fun n : ℕ => shortcut^[n] x₀) =
      (fun n : ℕ => CollatzAnalytic.CycleWordFoundations.iterShortcut n x₀) := by
    funext n
    exact shortcutFn_iterate_eq_iterShortcut n x₀
  rw [hfun] at hinj
  have hres := hbound hx₀ hinj
  have hfun_symm : ∀ n : ℕ, CollatzAnalytic.CycleWordFoundations.iterShortcut n x₀ = shortcut^[n] x₀ :=
    fun n => (shortcutFn_iterate_eq_iterShortcut n x₀).symm
  constructor
  · simpa only [hfun_symm] using hres.1
  · intro N
    simpa only [hfun_symm] using hres.2 N

lemma sol_adjacent_swap_bridge :
    ∃ S₀ : ℕ, ∀ (A S c : ℕ), S₀ ≤ S → 2 ≤ A → A < S → c ≤ S - 2 →
      Nat.Coprime A S → 3 ^ A < 2 ^ S →
      let wc : ℕ → Bool := fun k => decide (S ≤ ((k % S) * A + (S - 1 - c)) % S + A)
      let swap01 : ℕ → Bool :=
        fun k => if k % S = 0 then wc 1 else if k % S = 1 then wc 0 else wc k
      let onesAfter : ℕ → ℕ :=
        fun k => ((Finset.Ioo k S).filter (fun i => swap01 i = true)).card
      let wordSum : ℕ :=
        ∑ k ∈ Finset.range S, if swap01 k = true then 3 ^ onesAfter k * 2 ^ k else 0
      wc 0 ≠ wc 1 →
      ¬ ((2 ^ S - 3 ^ A) ∣ wordSum) := by
  obtain ⟨S₀, hS₀⟩ :=
    CollatzAnalytic.AdjacentSwapEffectiveFiniteness.adjacent_swap_christoffel_effective_finiteness
  refine ⟨S₀, fun A S c hS hA hAS hc hcop hlt => ?_⟩
  intro wc swap01 onesAfter wordSum hne
  have hwc_eq :
      (fun k : ℕ => decide (CollatzAnalytic.NoChristoffelCycles.isMechOne A S c (k % S))) = wc := by
    funext k
    dsimp only [wc]
    exact decide_eq_decide.mpr
      (CollatzAnalytic.NoChristoffelCycles.isMechOne_iff_mod
        (by omega) hAS.le (by omega) (Nat.mod_lt k (by omega)))
  have hswap_eq :
      CollatzAnalytic.AdjacentSwapChristoffelReduction.swapFront01 S
        (fun k : ℕ => decide (CollatzAnalytic.NoChristoffelCycles.isMechOne A S c (k % S))) =
      swap01 := by
    rw [hwc_eq]
    rfl
  have hne_mech :
      (fun k : ℕ => decide (CollatzAnalytic.NoChristoffelCycles.isMechOne A S c (k % S))) 0 ≠
      (fun k : ℕ => decide (CollatzAnalytic.NoChristoffelCycles.isMechOne A S c (k % S))) 1 := by
    rw [hwc_eq]
    exact hne
  have hspec := hS₀ A S c hS hA hAS hc hcop hlt hne_mech
  rw [hswap_eq] at hspec
  have hsum_eq :
      CollatzAnalytic.TwoSwapCutRotation.wordC S swap01 = wordSum := by
    unfold CollatzAnalytic.TwoSwapCutRotation.wordC
    dsimp only [wordSum, onesAfter]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases swap01 k <;> simp [CollatzAnalytic.TwoSwapCutRotation.onesAfter]
  rwa [hsum_eq] at hspec

lemma sol_tao_remark_1_16_bridge (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    let collatz : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else 3 * n + 1
    Filter.Tendsto
      (fun N : ℕ =>
        (({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ k : ℕ, ((collatz^[k] n : ℕ) : ℝ) < f n}).ncard : ℝ) /
          (N : ℝ))
      Filter.atTop (nhds 1) := by
  intro collatz
  have hmain := (CollatzSynthesis.tao_remark_1_16_unconditional_natural_density_one f hf).1
  unfold CollatzSynthesis.HasNatDensityOne at hmain
  refine hmain.congr fun N => ?_
  congr 1
  congr 1
  let : DecidablePred (fun n : ℕ => (CollatzSynthesis.collatzMin n : ℝ) < f n) :=
    Classical.decPred _
  have hset_eq :
      {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ k : ℕ, ((collatz^[k] n : ℕ) : ℝ) < f n} =
        (((Finset.range N).image (· + 1)).filter
          (fun n => (CollatzSynthesis.collatzMin n : ℝ) < f n) : Set ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨hn1, hnN, k, hk⟩
      refine ⟨⟨n - 1, by omega, by omega⟩, ?_⟩
      refine (CollatzSynthesis.collatzMin_lt_real_iff n (f n)).mpr ⟨k, ?_⟩
      simpa only [collatz, collatzFn_iterate_eq_iterCollatz] using hk
    · rintro ⟨⟨i, hi, rfl⟩, hmin⟩
      obtain ⟨k, hk⟩ := (CollatzSynthesis.collatzMin_lt_real_iff (i + 1) (f (i + 1))).mp hmin
      refine ⟨by omega, by omega, k, ?_⟩
      simpa only [collatz, collatzFn_iterate_eq_iterCollatz] using hk
  rw [hset_eq, Set.ncard_coe_finset]
  unfold CollatzSynthesis.natCount
  rw [Finset.card_filter, Finset.sum_image (fun a _ b _ h => by omega)]

lemma sol_kappa9_bridge :
    let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
    ∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ S x_min : ℕ, 1 ≤ S → 1 ≤ x_min →
        shortcut^[S] x_min = x_min →
        (∀ t : ℕ, x_min ≤ shortcut^[t] x_min) →
        (x_min : ℝ) ≤ (C₉ / 3) * (S : ℝ) ^ (10 : ℝ) := by
  intro shortcut
  obtain ⟨C₉, hC9_pos, hbound⟩ := UnconditionalFlagships.shortcut_cycle_kappa9_polynomial_min_bound
  refine ⟨C₉, hC9_pos, ?_⟩
  intro S x_min hS hx hcyc hmin
  have hcyc' : CollatzAnalytic.CycleWordFoundations.iterShortcut S x_min = x_min := by
    simpa only [shortcut, shortcutFn_iterate_eq_iterShortcut] using hcyc
  have hmin' : ∀ t : ℕ, x_min ≤ CollatzAnalytic.CycleWordFoundations.iterShortcut t x_min := by
    intro t
    simpa only [shortcut, shortcutFn_iterate_eq_iterShortcut] using hmin t
  exact hbound S x_min hS hx hcyc' hmin'

lemma sol_textbook_cycles_bridge :
    let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
    let collatz : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else 3 * n + 1
    (∀ S m : ℕ, 1 ≤ S → 1 ≤ m → shortcut^[S] m = m → m = 1 ∨ m = 2) →
      ∀ n ≥ 1, ∀ k ≥ 1, collatz^[k] n = n → n = 1 ∨ n = 2 ∨ n = 4 := by
  intro shortcut collatz hno n hn k hk hcyc
  have h3a : CollatzAnalytic.Tier3AFrontierProblem.Tier3A_NoNontrivialPositiveCycles := by
    intro S m hS hm hm_cyc
    have hm_cyc' : shortcut^[S] m = m := by
      simpa only [shortcut, shortcutFn_iterate_eq_iterShortcut] using hm_cyc
    exact hno S m hS hm hm_cyc'
  have hcyc' : MainTheorem.collatzStep^[k] n = n := by
    simpa only [collatz, collatzFn_iterate_eq_mainCollatzStep] using hcyc
  exact MainTheorem.tier3a_implies_textbook_collatz_no_nontrivial_cycles h3a n hn k hk hcyc'

lemma sol_step_algebra_first_part
    (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) (c : ℤ) (hc : c % (p : ℤ) ≠ 0)
    (r : ℕ) (hr : 1 ≤ r) (As : ℕ → ℕ) (W : ℕ → ℕ → ℝ) (A₀ : ℕ) (w₀ f : ℕ → ℝ) (y : ℕ) :
    let chainComp := fun (k : ℕ) =>
      Nat.rec (motive := fun _ => (ℕ → ℝ) → ℕ → ℝ) (fun g => g)
        (fun j ih g =>
          CollatzAnalytic.SyracuseStepAlgebraBase.primeWeightedStepOp p c (As j) r (W j) (ih g)) k
    chainComp r f y =
      chainComp r (fun _ => 1) y *
        CollatzAnalytic.GeneralPrimeKirchhoffOperatorBase.primeCoprimeMean p r f ∧
    chainComp r (CollatzAnalytic.SyracuseStepAlgebraBase.primeWeightedStepOp p c A₀ r w₀ f) y =
      CollatzAnalytic.SyracuseStepAlgebraBase.primeWeightMean p A₀ w₀ * chainComp r f y ∧
    (CollatzAnalytic.SyracuseStepAlgebraBase.primeWeightMean p A₀ w₀ = 0 →
      ((CollatzAnalytic.SyracuseStepAlgebraBase.primeWeightedStepOp p c A₀ r w₀)^[r + 1] f) y = 0) := by
  intro chainComp
  obtain ⟨h1, _, _, _, _⟩ :=
    CollatzAnalytic.SyracuseStepAlgebraAndAltCentreChainCore.syracuse_step_algebra_subshift_resolvent_and_alt_centre_chain_core
  have hres := h1 p hp hp2 c hc r hr As W A₀ w₀ f y
  have hcc : ∀ g z,
      CollatzAnalytic.SyracuseStepAlgebraBase.primeWeightedChainComp p c r As W r g z =
        chainComp r g z :=
    fun g z => congrFun (congrFun (sol_chainComp_eq p c r As W r).symm g) z
  rw [hcc f y, hcc (fun _ => 1) y,
    hcc (CollatzAnalytic.SyracuseStepAlgebraBase.primeWeightedStepOp p c A₀ r w₀ f) y] at hres
  exact hres

end CollatzAnalytic.SolutionBridgeHelpers

-- APAF Bioinformatics | SolutionBridgeHelpers.lean | Approved | 2026-12-24
