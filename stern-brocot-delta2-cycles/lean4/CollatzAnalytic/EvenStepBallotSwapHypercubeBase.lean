/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import CollatzAnalytic.OddQuotientRunPairAndExponentialHorizonUpwardExitCore

/-!
# Even-Step Ballot Swap-Hypercube & Discrete Two-Window Trapezoid Transfer Base (`#585` Base)

Extracted base module (`EvenStepBallotSwapHypercubeBase.lean`) preserving namespace
`CollatzAnalytic.EvenStepBallotSwapAndTrapezoidTransferBase` (Section 1: swap-hypercube factorisation).

Foundational module for `#585` (`EvenStepBallotSwapTrapezoidSupermartingaleCore`):
1. **Unpinned Even-Step Ballot Swap-Hypercube Factorisation (`DE-0185` Bypass):**
   Proves `IsStrictBallotWord (2 * P) w → evenStepBallotWord P w`, establishes zero boundary
   pinning (`2^(swapCount σ)` free hypercube fibres across `IsEvenStepBallotSkeleton P M`), and
   proves the exact `2^(swapCount σ)`-fold complex cosine factorisation of the `3^M`-periodic
   exponential sum on every fibre.
2. **Discrete Two-Window Trapezoid Majorant & Quadratic Fourier Tail Annihilation on `Z / M Z`:**
   Constructs `trapPhi1 + trapPhi2` from boxcar convolutions of width `W = M / 8`, proves
   `1 ≤ trapPhi1 Y + trapPhi2 Y` on `[0, M)` and periodic cap `≤ 2` across `ℤ`, derives the exact
   product-of-geometric-sums Fourier bound `≤ 1 / (W * |sin(π * θ)|^2)`, proves Jordan's lower
   bound `2 * |t| ≤ |sin(π * t)|` on `|t| ≤ 1 / 2`, and bounds the harmonic-square tail sum
   `∑_{h ∈ Ico H₀ N} (1 / (h : ℝ)^2) ≤ 2 / (H₀ : ℝ)` (`2 ≤ H₀`).
-/

namespace CollatzAnalytic.EvenStepBallotSwapAndTrapezoidTransferBase

open scoped BigOperators Classical
open Real Complex
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.OddQuotientRunPairAndExponentialHorizonUpwardExitCore

/-! ## 1. Unpinned Even-Step Ballot Swap-Hypercube Factorisation (`DE-0185` Bypass) -/

/-- Even-step forward ballot condition on length `2 * P`: `4^s < 3^(onesTotal (2 * s) w)` for
every `1 ≤ s ≤ P`. -/
def evenStepBallotWord (P : ℕ) (w : ℕ → Bool) : Prop :=
  ∀ s : ℕ, 1 ≤ s → s ≤ P → 4 ^ s < 3 ^ onesTotal (2 * s) w

/-- Strict forward-ballot inclusion: every word in `C_{2*P}` lies in `evenStepBallotWord P`. -/
theorem strictBallotWord_implies_evenStepBallotWord {P : ℕ} {w : ℕ → Bool}
    (hw : IsStrictBallotWord (2 * P) w) : evenStepBallotWord P w := by
  intro s hs1 hsP
  have h2s := hw (2 * s) (by omega) (by omega)
  have h4 : 4 ^ s = 2 ^ (2 * s) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  rwa [h4]

/-- Pair-sum skeleton predicate on `σ : Fin P → Fin 3` (`total = M`, all even prefixes strictly
supercritical). -/
def IsEvenStepBallotSkeleton (P M : ℕ) (σ : Fin P → Fin 3) : Prop :=
  (∑ i : Fin P, (σ i).val) = M ∧
    ∀ s : ℕ, 1 ≤ s → s ≤ P →
      4 ^ s < 3 ^ (∑ i ∈ Finset.univ.filter (fun j : Fin P => j.val < s), (σ i).val)

/-- Number of swappable `(1, 0)` / `(0, 1)` pairs (`(σ i).val = 1`) in skeleton `σ`. -/
def swapCount {P : ℕ} (σ : Fin P → Fin 3) : ℕ :=
  (Finset.univ.filter (fun i : Fin P => (σ i).val = 1)).card

/-- Construct the length-`2 * P` parity word corresponding to skeleton `σ : Fin P → Fin 3` and
boolean pair choices `τ : Fin P → Bool` (active where `(σ i).val = 1`). -/
def wordOfSkel {P : ℕ} (σ : Fin P → Fin 3) (τ : Fin P → Bool) : ℕ → Bool :=
  fun k =>
    if hk : k / 2 < P then
      let i : Fin P := ⟨k / 2, hk⟩
      if (σ i).val = 0 then false
      else if (σ i).val = 2 then true
      else if k % 2 = 0 then τ i else !(τ i)
    else false

/-- Canonical swap-choice mask: coordinates `i` with `(σ i).val = 1` vary freely over `Bool`,
while `(σ i).val ≠ 1` pins `τ i = false`. -/
def skelSwapChoices {P : ℕ} (σ : Fin P → Fin 3) : Finset (Fin P → Bool) :=
  Finset.univ.filter (fun τ => ∀ i : Fin P, (σ i).val ≠ 1 → τ i = false)

private lemma onesTotal_two_pair (n : ℕ) (w : ℕ → Bool) :
    onesTotal (2 * (n + 1)) w =
      onesTotal (2 * n) w + ((if w (2 * n) then 1 else 0) + (if w (2 * n + 1) then 1 else 0)) := by
  have h1 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
  rw [h1, onesTotal_succ, onesTotal_succ]
  omega

private lemma wordOfSkel_pair_sum {P : ℕ} (σ : Fin P → Fin 3) (τ : Fin P → Bool) (i : Fin P) :
    (if wordOfSkel σ τ (2 * i.val) then 1 else 0) +
      (if wordOfSkel σ τ (2 * i.val + 1) then 1 else 0) = (σ i).val := by
  have hdiv0 : (2 * i.val) / 2 = i.val := by omega
  have hdiv1 : (2 * i.val + 1) / 2 = i.val := by omega
  have hmod0 : (2 * i.val) % 2 = 0 := by omega
  have hmod1 : (2 * i.val + 1) % 2 = 1 := by omega
  have hi_lt : i.val < P := i.isLt
  have hw0 : wordOfSkel σ τ (2 * i.val) =
      if (σ i).val = 0 then false else if (σ i).val = 2 then true else τ i := by
    simp [wordOfSkel, hdiv0, hi_lt, hmod0]
  have hw1 : wordOfSkel σ τ (2 * i.val + 1) =
      if (σ i).val = 0 then false else if (σ i).val = 2 then true else !(τ i) := by
    simp [wordOfSkel, hdiv1, hi_lt, hmod1]
  rw [hw0, hw1]
  have hlt3 : (σ i).val < 3 := (σ i).isLt
  rcases hval : (σ i).val with _ | _ | _ | n
  · simp
  · cases τ i <;> simp
  · simp
  · omega

private lemma onesTotal_wordOfSkel {P : ℕ} (σ : Fin P → Fin 3) (τ : Fin P → Bool)
    (s : ℕ) (hs : s ≤ P) :
    onesTotal (2 * s) (wordOfSkel σ τ) =
      ∑ i ∈ Finset.univ.filter (fun j : Fin P => j.val < s), (σ i).val := by
  induction s with
  | zero => simp [onesTotal]
  | succ s ih =>
      have hsP : s < P := by omega
      rw [onesTotal_two_pair, ih (by omega), wordOfSkel_pair_sum σ τ ⟨s, hsP⟩]
      have hfilt : Finset.univ.filter (fun j : Fin P => j.val < s + 1) =
          insert ⟨s, hsP⟩ (Finset.univ.filter (fun j : Fin P => j.val < s)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨s, hsP⟩ : Fin P) ∉ Finset.univ.filter (fun j : Fin P => j.val < s) := by
        simp
      rw [hfilt, Finset.sum_insert hnot, add_comm]

/-- Single-pair Collatz block constant `wordC 2`: `0` for `(0, 0)`, `1` or `2` for sum `1`, `5` for `(1, 1)`. -/
def pairWordC (a : Fin 3) (b : Bool) : ℕ :=
  if a.val = 0 then 0 else if a.val = 2 then 5 else if b then 1 else 2

/-- Remaining odd count strictly to the right of pair `s` in skeleton `σ`. -/
def remOnesAfter {P : ℕ} (σ : Fin P → Fin 3) (s : Fin P) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin P => s.val < j.val), (σ j).val

/-- Unpinned invariance: every swap choice `τ` on `σ` preserves `evenStepBallotWord` and `onesTotal`,
and `skelSwapChoices σ` has exact cardinality `2 ^ swapCount σ`. -/
theorem evenStepBallot_unpinned_fiber_card {P M : ℕ} {σ : Fin P → Fin 3}
    (hσ : IsEvenStepBallotSkeleton P M σ) :
    (∀ τ : Fin P → Bool, evenStepBallotWord P (wordOfSkel σ τ) ∧
      onesTotal (2 * P) (wordOfSkel σ τ) = M) ∧
    (skelSwapChoices σ).card = 2 ^ swapCount σ := by
  refine ⟨fun τ => ⟨fun s hs1 hsP => ?_, ?_⟩, ?_⟩
  · rw [onesTotal_wordOfSkel σ τ s hsP]
    exact hσ.2 s hs1 hsP
  · rw [onesTotal_wordOfSkel σ τ P le_rfl]
    have hEq : Finset.univ.filter (fun j : Fin P => j.val < P) = Finset.univ := by
      ext j; simp
    rw [hEq]
    exact hσ.1
  · let S1 : Finset (Fin P) := Finset.univ.filter (fun i : Fin P => (σ i).val = 1)
    have hbij : (skelSwapChoices σ).card = (Finset.pi S1 (fun _ => (Finset.univ : Finset Bool))).card := by
      refine Finset.card_bij (fun τ _ => fun i _ => τ i) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_pi.mpr (fun _ _ => Finset.mem_univ _)
      · intro τ₁ hτ₁ τ₂ hτ₂ heq
        ext i
        by_cases hi : (σ i).val = 1
        · have him : i ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
          exact congrFun (congrFun heq i) him
        · simp only [skelSwapChoices, Finset.mem_filter, Finset.mem_univ, true_and] at hτ₁ hτ₂
          rw [hτ₁ i hi, hτ₂ i hi]
      · intro f _
        refine ⟨fun i => if hi : i ∈ S1 then f i hi else false, ?_, ?_⟩
        · simp only [skelSwapChoices, Finset.mem_filter, Finset.mem_univ, true_and]
          intro i hi
          have hnin : i ∉ S1 := by simp [S1, hi]
          simp [hnin]
        · ext i hi; simp [hi]
    rw [hbij, Finset.card_pi]
    simp [S1, swapCount]

/-- Exact carry-free linearisation of `wordC (2 * P) (wordOfSkel σ τ)` across all pairs `s : Fin P`. -/
theorem wordC_wordOfSkel_eq :
    ∀ (P : ℕ) (σ : Fin P → Fin 3) (τ : Fin P → Bool),
      wordC (2 * P) (wordOfSkel σ τ) =
        ∑ s : Fin P, 3 ^ remOnesAfter σ s * 2 ^ (2 * s.val) * pairWordC (σ s) (τ s) := by
  intro P
  induction P with
  | zero =>
      intro σ τ
      simp [wordC]
  | succ P ih =>
      intro σ τ
      let σ' : Fin P → Fin 3 := fun i => σ i.castSucc
      let τ' : Fin P → Bool := fun i => τ i.castSucc
      let last : Fin (P + 1) := Fin.last P
      let pw : ℕ → Bool := fun t =>
        if (σ last).val = 0 then false
        else if (σ last).val = 2 then true
        else if t = 0 then τ last else !(τ last)
      have hconcat : ∀ k < 2 * P + 2,
          wordOfSkel σ τ k = concatNatWord (2 * P) (wordOfSkel σ' τ') pw k := by
        intro k hk
        by_cases hk2 : k < 2 * P
        · have hkP : k / 2 < P := by omega
          have hkP1 : k / 2 < P + 1 := by omega
          simp [wordOfSkel, concatNatWord, hk2, hkP, hkP1, σ', τ']
        · have hdiv : k / 2 = P := by omega
          have hmod : (k - 2 * P = 0) ↔ (k % 2 = 0) := by omega
          have hk_lt : k / 2 < P + 1 := by omega
          have hfin_eq : (⟨k / 2, hk_lt⟩ : Fin (P + 1)) = last := Fin.ext hdiv
          simp only [wordOfSkel, hk_lt, ↓reduceDIte, concatNatWord, hk2, ↓reduceIte, hfin_eq, pw]
          by_cases h0 : (σ last).val = 0
          · simp [h0]
          · by_cases h2 : (σ last).val = 2
            · simp [h2]
            · simp [h0, h2, hmod]
      have hwordC_congr :
          wordC (2 * (P + 1)) (wordOfSkel σ τ) =
            wordC (2 * P + 2) (concatNatWord (2 * P) (wordOfSkel σ' τ') pw) :=
        wordC_congr (fun k hk => hconcat k (by omega))
      have hconv := two_block_carry_free_convolution_and_bohr_grid_inj.1
        (2 * P) 2 (wordOfSkel σ' τ') pw
      have hones_pw : onesTotal 2 pw = (σ last).val := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, onesTotal_succ, onesTotal_succ]
        have hlt3 : (σ last).val < 3 := (σ last).isLt
        rcases hv : (σ last).val with _ | _ | _ | n
        · simp [pw, hv, onesTotal]
        · cases hτ : τ last <;> simp [pw, hv, hτ, onesTotal]
        · simp [pw, hv, onesTotal]
        · omega
      have hC_pw : wordC 2 pw = pairWordC (σ last) (τ last) := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, wordC_succ, wordC_succ]
        have hlt3 : (σ last).val < 3 := (σ last).isLt
        rcases hv : (σ last).val with _ | _ | _ | n
        · simp [pw, pairWordC, hv, wordC]
        · cases hτ : τ last <;> simp [pw, pairWordC, hv, hτ, wordC]
        · simp [pw, pairWordC, hv, wordC]
        · omega
      rw [hwordC_congr, hconv.2.1, hones_pw, hC_pw, ih σ' τ', Fin.sum_univ_castSucc]
      have hrem_last : remOnesAfter σ last = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_filter] at hj
        exfalso
        exact Nat.not_lt.mpr (Fin.le_last j) hj.2
      have hrem_cast : ∀ s : Fin P, remOnesAfter σ s.castSucc = remOnesAfter σ' s + (σ last).val := by
        intro s
        have hfilt :
            Finset.univ.filter (fun j : Fin (P + 1) => s.castSucc.val < j.val) =
              insert last (Finset.image Fin.castSucc
                (Finset.univ.filter (fun j : Fin P => s.val < j.val))) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_image]
          constructor
          · intro hj
            by_cases hjl : j.val = P
            · left; exact Fin.ext hjl
            · right
              have hjP : j.val < P := by have := j.isLt; omega
              refine ⟨⟨j.val, hjP⟩, ?_, Fin.ext rfl⟩
              exact hj
          · rintro (rfl | ⟨j', hj', rfl⟩)
            · exact s.isLt
            · exact hj'
        have hnin : last ∉ Finset.image Fin.castSucc
            (Finset.univ.filter (fun j : Fin P => s.val < j.val)) := by
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
            not_exists, not_and]
          intro j' _ hjeq
          have hjlt : j'.val < P := j'.isLt
          have hlast : last.val = P := Fin.val_last P
          rw [Fin.val_castSucc] at hjeq
          omega
        simp only [remOnesAfter]
        rw [hfilt, Finset.sum_insert hnin, Finset.sum_image (by
          intro a _ b _ hab; exact Fin.castSucc_injective P hab), add_comm]
      rw [Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [hrem_cast s, pow_add]
        simp only [σ', τ', Fin.val_castSucc]
        ring
      · change 2 ^ (2 * P) * pairWordC (σ last) (τ last) =
            3 ^ remOnesAfter σ last * 2 ^ (2 * P) * pairWordC (σ last) (τ last)
        rw [hrem_last]; ring

/-- Base `0/1` inductive sum factorisation for any finite subset `S_act : Finset (Fin P)` of
binary coordinates (`Bool`), proved cleanly by `Finset.induction_on`. -/
theorem sum_filter_prod_eq_prod_add {P : ℕ} (S_act : Finset (Fin P)) (f : Fin P → Bool → ℂ) :
    (∑ τ ∈ Finset.univ.filter (fun τ : Fin P → Bool => ∀ i, i ∉ S_act → τ i = false),
      ∏ i ∈ S_act, f i (τ i)) =
    ∏ i ∈ S_act, (f i false + f i true) := by
  induction S_act using Finset.induction_on with
  | empty =>
      have huniq :
          Finset.univ.filter (fun τ : Fin P → Bool => ∀ i : Fin P, i ∉ (∅ : Finset (Fin P)) → τ i = false) =
            {fun _ => false} := by
        ext τ
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty, not_false_eq_true,
          forall_true_left, true_and, Finset.mem_singleton, funext_iff]
      rw [huniq]
      simp
  | @insert a S ha ih =>
      let F_ins := Finset.univ.filter (fun τ : Fin P → Bool => ∀ i, i ∉ insert a S → τ i = false)
      let F_sub := Finset.univ.filter (fun τ : Fin P → Bool => ∀ i, i ∉ S → τ i = false)
      have hsplit := Finset.sum_filter_add_sum_filter_not F_ins (fun τ => τ a = false)
        (fun τ => ∏ i ∈ insert a S, f i (τ i))
      have hbijF :
          (∑ τ ∈ F_ins.filter (fun τ => τ a = false), ∏ i ∈ insert a S, f i (τ i)) =
            f a false * ∑ τ ∈ F_sub, ∏ i ∈ S, f i (τ i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun τ _ => τ) ?_ ?_ ?_ ?_
        · intro τ hτ
          rw [Finset.mem_filter] at hτ
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
          by_cases hia : i = a
          · rw [hia]; exact hτ.2
          · rw [Finset.mem_filter] at hτ
            exact hτ.1.2 i (by simp [hia, hi])
        · intro _ _ _ _ h; exact h
        · intro τ hτ
          refine ⟨τ, ?_, rfl⟩
          rw [Finset.mem_filter] at hτ
          rw [Finset.mem_filter, Finset.mem_filter]
          refine ⟨⟨Finset.mem_univ _, fun i hi => hτ.2 i (by simp at hi; exact hi.2)⟩,
            hτ.2 a ha⟩
        · intro τ hτ
          rw [Finset.mem_filter] at hτ
          rw [Finset.prod_insert ha, hτ.2]
      have hbijT :
          (∑ τ ∈ F_ins.filter (fun τ => ¬ τ a = false), ∏ i ∈ insert a S, f i (τ i)) =
            f a true * ∑ τ ∈ F_sub, ∏ i ∈ S, f i (τ i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun τ _ => Function.update τ a false) ?_ ?_ ?_ ?_
        · intro τ hτ
          rw [Finset.mem_filter] at hτ
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
          by_cases hia : i = a
          · simp [hia]
          · rw [Function.update_of_ne hia]
            rw [Finset.mem_filter] at hτ
            exact hτ.1.2 i (by simp [hia, hi])
        · intro τ₁ hτ₁ τ₂ hτ₂ heq
          rw [Finset.mem_filter] at hτ₁ hτ₂
          ext i
          by_cases hia : i = a
          · have h1 : τ₁ a = true := Bool.eq_true_of_not_eq_false hτ₁.2
            have h2 : τ₂ a = true := Bool.eq_true_of_not_eq_false hτ₂.2
            rw [hia, h1, h2]
          · have heqi := congrFun heq i
            simpa [Function.update_of_ne hia] using heqi
        · intro τ hτ
          rw [Finset.mem_filter] at hτ
          refine ⟨Function.update τ a true, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_filter]
            refine ⟨⟨Finset.mem_univ _, fun i hi => ?_⟩, by simp⟩
            have hne : i ≠ a := fun h => hi (by simp [h])
            rw [Function.update_of_ne hne]
            exact hτ.2 i (fun h => hi (by simp [h]))
          · ext i
            by_cases hia : i = a
            · simp [hia, hτ.2 a ha]
            · simp [Function.update_of_ne hia]
        · intro τ hτ
          rw [Finset.mem_filter] at hτ
          have hτt : τ a = true := by cases h : τ a <;> simp_all
          rw [Finset.prod_insert ha, hτt]
          congr 1
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ a := fun h => ha (h ▸ hi)
          rw [Function.update_of_ne hne]
      rw [← hsplit, hbijF, hbijT, ih, Finset.prod_insert ha]
      ring

/-- Exact complex exponential pair norm: `‖exp(2π i α) + exp(2π i β)‖ = 2 * |cos(π * (α - β))|`. -/
lemma norm_cexp_add_cexp_eq_two_abs_cos (α β : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) +
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ))‖ =
    2 * |Real.cos (Real.pi * (α - β))| := by
  have hmid :
      Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) +
        Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) =
      Complex.exp (Real.pi * Complex.I * ((α + β : ℝ) : ℂ)) *
        (Complex.exp (Real.pi * Complex.I * ((α - β : ℝ) : ℂ)) +
          Complex.exp (- (Real.pi * Complex.I * ((α - β : ℝ) : ℂ)))) := by
    rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> push_cast <;> ring
  have hcos :
      Complex.exp (Real.pi * Complex.I * ((α - β : ℝ) : ℂ)) +
        Complex.exp (- (Real.pi * Complex.I * ((α - β : ℝ) : ℂ))) =
      (2 * Real.cos (Real.pi * (α - β)) : ℂ) := by
    have hre : 2 * Complex.cos (Real.pi * (α - β) : ℂ) =
        Complex.exp ((Real.pi * (α - β) : ℂ) * Complex.I) +
          Complex.exp (-((Real.pi * (α - β) : ℂ) * Complex.I)) := by
      rw [Complex.cos]
      ring
    calc Complex.exp (Real.pi * Complex.I * ((α - β : ℝ) : ℂ)) +
          Complex.exp (-(Real.pi * Complex.I * ((α - β : ℝ) : ℂ)))
        = Complex.exp ((Real.pi * (α - β) : ℂ) * Complex.I) +
            Complex.exp (-((Real.pi * (α - β) : ℂ) * Complex.I)) := by
          congr 2 <;> push_cast <;> ring
      _ = 2 * Complex.cos ((Real.pi * (α - β) : ℝ) : ℂ) := by
          push_cast; exact hre.symm
      _ = (2 * Real.cos (Real.pi * (α - β)) : ℂ) := by
          rw [← Complex.ofReal_cos]
  rw [hmid, hcos, norm_mul]
  have hunit : ‖Complex.exp (Real.pi * Complex.I * ((α + β : ℝ) : ℂ))‖ = 1 := by
    have heq : Real.pi * Complex.I * ((α + β : ℝ) : ℂ) = ((Real.pi * (α + β) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  rw [hunit, one_mul]
  have hrnorm : ‖((2 * Real.cos (Real.pi * (α - β)) : ℝ) : ℂ)‖ =
      |2 * Real.cos (Real.pi * (α - β))| := Complex.norm_real _
  push_cast at hrnorm ⊢
  rw [hrnorm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- **Pillar 1 Unpinned Swap-Hypercube Factorisation Theorem:**
For any pair count `P`, skeleton `σ : Fin P → Fin 3`, and real frequency scale `γ : ℝ`,
the exponential sum over `skelSwapChoices σ` of `e(γ * wordC (2 * P) (wordOfSkel σ τ))` has
exact norm `2 ^ (swapCount σ) * ∏ s with (σ s).val = 1, |cos(π * γ * 3^(remOnesAfter σ s) * 2^(2 * s))|`. -/
theorem evenStepBallot_fiber_swap_norm_eq {P : ℕ} (σ : Fin P → Fin 3) (γ : ℝ) :
    ‖∑ τ ∈ skelSwapChoices σ,
      Complex.exp (2 * Real.pi * Complex.I * (γ * (wordC (2 * P) (wordOfSkel σ τ) : ℝ) : ℂ))‖ =
    (2 : ℝ) ^ swapCount σ *
      ∏ s ∈ Finset.univ.filter (fun s : Fin P => (σ s).val = 1),
        |Real.cos (Real.pi * (γ * ((3 ^ remOnesAfter σ s * 2 ^ (2 * s.val) : ℕ) : ℝ)))| := by
  let S1 : Finset (Fin P) := Finset.univ.filter (fun i : Fin P => (σ i).val = 1)
  let S_rest : Finset (Fin P) := Finset.univ \ S1
  let constPhase : ℝ :=
    ∑ s ∈ S_rest, γ * ((3 ^ remOnesAfter σ s * 2 ^ (2 * s.val) * pairWordC (σ s) false : ℕ) : ℝ)
  let stepExp : Fin P → Bool → ℂ := fun s b =>
    Complex.exp (2 * Real.pi * Complex.I *
      ((γ * ((3 ^ remOnesAfter σ s * 2 ^ (2 * s.val) * pairWordC (σ s) b : ℕ) : ℝ) : ℝ) : ℂ))
  have hsum_eq :
      (∑ τ ∈ skelSwapChoices σ,
        Complex.exp (2 * Real.pi * Complex.I * (γ * (wordC (2 * P) (wordOfSkel σ τ) : ℝ) : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (constPhase : ℂ)) *
        ∑ τ ∈ skelSwapChoices σ, ∏ s ∈ S1, stepExp s (τ s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    simp only [skelSwapChoices, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    have hsplit_sum :
        γ * (wordC (2 * P) (wordOfSkel σ τ) : ℝ) =
          constPhase + ∑ s ∈ S1,
            γ * ((3 ^ remOnesAfter σ s * 2 ^ (2 * s.val) * pairWordC (σ s) (τ s) : ℕ) : ℝ) := by
      rw [wordC_wordOfSkel_eq P σ τ, Nat.cast_sum, Finset.mul_sum,
        ← Finset.sum_sdiff (Finset.subset_univ S1)]
      dsimp only [constPhase, S_rest]
      congr 1
      refine Finset.sum_congr rfl fun s hs => ?_
      have hnin : (σ s).val ≠ 1 := by
        intro heq
        rw [Finset.mem_sdiff] at hs
        exact hs.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
      rw [hτ s hnin]
    have hsplit_c :
        (2 * Real.pi * Complex.I * (γ * (wordC (2 * P) (wordOfSkel σ τ) : ℝ) : ℂ)) =
          2 * Real.pi * Complex.I * (constPhase : ℂ) +
            ∑ s ∈ S1, 2 * Real.pi * Complex.I *
              ((γ * ((3 ^ remOnesAfter σ s * 2 ^ (2 * s.val) * pairWordC (σ s) (τ s) : ℕ) : ℝ)) : ℂ) := by
      have hcast : ((γ * (wordC (2 * P) (wordOfSkel σ τ) : ℝ) : ℝ) : ℂ) =
          (constPhase : ℂ) + ∑ s ∈ S1,
            ((γ * ((3 ^ remOnesAfter σ s * 2 ^ (2 * s.val) * pairWordC (σ s) (τ s) : ℕ) : ℝ) : ℝ) : ℂ) := by
        exact_mod_cast hsplit_sum
      calc 2 * Real.pi * Complex.I * (γ * (wordC (2 * P) (wordOfSkel σ τ) : ℝ) : ℂ)
          = 2 * Real.pi * Complex.I * ((γ * (wordC (2 * P) (wordOfSkel σ τ) : ℝ) : ℝ) : ℂ) := by
            push_cast; rfl
        _ = 2 * Real.pi * Complex.I * ((constPhase : ℂ) + ∑ s ∈ S1,
            ((γ * ((3 ^ remOnesAfter σ s * 2 ^ (2 * s.val) * pairWordC (σ s) (τ s) : ℕ) : ℝ) : ℝ) : ℂ)) := by
            rw [hcast]
        _ = _ := by rw [mul_add, Finset.mul_sum]; push_cast; rfl
    rw [hsplit_c, Complex.exp_add, Complex.exp_sum]
    congr 1
    refine Finset.prod_congr rfl fun s _ => ?_
    simp only [stepExp]; push_cast; rfl
  rw [hsum_eq, norm_mul]
  have hunit : ‖Complex.exp (2 * Real.pi * Complex.I * (constPhase : ℂ))‖ = 1 := by
    have heq : 2 * Real.pi * Complex.I * (constPhase : ℂ) =
        ((2 * Real.pi * constPhase : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  have hprod : (∑ τ ∈ skelSwapChoices σ, ∏ s ∈ S1, stepExp s (τ s)) =
      ∏ s ∈ S1, (stepExp s false + stepExp s true) := by
    have hfilt_eq : skelSwapChoices σ =
        Finset.univ.filter (fun τ : Fin P → Bool => ∀ i, i ∉ S1 → τ i = false) := by
      ext τ; simp [skelSwapChoices, S1]
    rw [hfilt_eq]
    exact sum_filter_prod_eq_prod_add S1 stepExp
  rw [hunit, one_mul, hprod, Complex.norm_prod]
  have hterm : ∀ s ∈ S1,
      ‖stepExp s false + stepExp s true‖ =
        2 * |Real.cos (Real.pi * (γ * ((3 ^ remOnesAfter σ s * 2 ^ (2 * s.val) : ℕ) : ℝ)))| := by
    intro s hs
    have hs1 : (σ s).val = 1 := (Finset.mem_filter.mp hs).2
    have hfalse : pairWordC (σ s) false = 2 := by simp [pairWordC, hs1]
    have htrue : pairWordC (σ s) true = 1 := by simp [pairWordC, hs1]
    have hsub :
        γ * ((3 ^ remOnesAfter σ s * 2 ^ (2 * s.val) * pairWordC (σ s) false : ℕ) : ℝ) -
          γ * ((3 ^ remOnesAfter σ s * 2 ^ (2 * s.val) * pairWordC (σ s) true : ℕ) : ℝ) =
        γ * ((3 ^ remOnesAfter σ s * 2 ^ (2 * s.val) : ℕ) : ℝ) := by
      rw [hfalse, htrue, Nat.cast_mul, Nat.cast_mul]
      norm_num
      ring
    dsimp only [stepExp]
    rw [norm_cexp_add_cexp_eq_two_abs_cos, hsub]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const]
  have hcard : S1.card = swapCount σ := rfl
  rw [hcard]


end CollatzAnalytic.EvenStepBallotSwapAndTrapezoidTransferBase

-- APAF Bioinformatics | EvenStepBallotSwapHypercubeBase.lean | Approved | 2026-12-26
