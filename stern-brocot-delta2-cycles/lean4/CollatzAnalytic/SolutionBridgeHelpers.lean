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

end CollatzAnalytic.SolutionBridgeHelpers

-- APAF Bioinformatics | SolutionBridgeHelpers.lean | Approved | 2026-12-24
