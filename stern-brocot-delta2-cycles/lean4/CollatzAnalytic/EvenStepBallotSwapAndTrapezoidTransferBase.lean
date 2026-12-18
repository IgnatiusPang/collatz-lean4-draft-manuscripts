/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import CollatzAnalytic.OddQuotientRunPairAndExponentialHorizonUpwardExitCore

/-!
# Even-Step Ballot Swap-Hypercube & Discrete Two-Window Trapezoid Transfer Base (`#585` Base)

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

/-! ## 2. Discrete Two-Window Trapezoid Majorant & Quadratic Fourier Tail Annihilation -/

/-- Discrete boxcar-convolution trapezoid `Φ(W, L_A, Z)`: normalized overlap count between
`b ∈ [-(W - 1), 0]` and `a ∈ [0, L_A)` summing to `Z = a + b`. -/
noncomputable def trapPhi (W L_A : ℕ) (Z : ℤ) : ℝ :=
  (1 / (W : ℝ)) *
    ∑ b ∈ Finset.Ico (-(W : ℤ) + 1) 1,
      ∑ a ∈ Finset.Ico 0 (L_A : ℤ), if a + b = Z then (1 : ℝ) else 0

/-- First covering trapezoid window (`W = M / 8`, `L_A = M / 2 + W`). -/
noncomputable def trapPhi1 (M : ℕ) (Z : ℤ) : ℝ :=
  trapPhi (M / 8) (M / 2 + M / 8) Z

/-- Second covering trapezoid window shifted by `M / 2 + 1`. -/
noncomputable def trapPhi2 (M : ℕ) (Z : ℤ) : ℝ :=
  trapPhi (M / 8) (M / 2 + M / 8) (Z - ((M / 2 + 1 : ℕ) : ℤ))

private lemma trapPhi_nonneg {W L_A : ℕ} (Z : ℤ) : 0 ≤ trapPhi W L_A Z := by
  unfold trapPhi
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_)
  split_ifs <;> norm_num

private lemma trapPhi_le_one {W L_A : ℕ} (hW : 1 ≤ W) (Z : ℤ) : trapPhi W L_A Z ≤ 1 := by
  unfold trapPhi
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  have hinner : ∀ b ∈ Finset.Ico (-(W : ℤ) + 1) 1,
      (∑ a ∈ Finset.Ico 0 (L_A : ℤ), if a + b = Z then (1 : ℝ) else 0) ≤ 1 := by
    intro b _
    by_cases hmem : Z - b ∈ Finset.Ico 0 (L_A : ℤ)
    · have hsum : (∑ a ∈ Finset.Ico 0 (L_A : ℤ), if a + b = Z then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single (Z - b)]
        · simp
        · intro a _ hne
          have hne2 : a + b ≠ Z := fun h => hne (by omega)
          simp [hne2]
        · intro hnin; exact (hnin hmem).elim
      linarith
    · have hsum : (∑ a ∈ Finset.Ico 0 (L_A : ℤ), if a + b = Z then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have hne : a + b ≠ Z := fun h => hmem (by rw [← h]; simpa using ha)
        simp [hne]
      linarith
  have hsum_le :
      (∑ b ∈ Finset.Ico (-(W : ℤ) + 1) 1,
        ∑ a ∈ Finset.Ico 0 (L_A : ℤ), if a + b = Z then (1 : ℝ) else 0) ≤ (W : ℝ) := by
    have hcard : (Finset.Ico (-(W : ℤ) + 1) 1).card = W := by
      rw [Int.card_Ico]; omega
    calc (∑ b ∈ Finset.Ico (-(W : ℤ) + 1) 1,
            ∑ a ∈ Finset.Ico 0 (L_A : ℤ), if a + b = Z then (1 : ℝ) else 0)
        ≤ ∑ _b ∈ Finset.Ico (-(W : ℤ) + 1) 1, (1 : ℝ) := Finset.sum_le_sum hinner
      _ = (W : ℝ) := by simp [hcard]
  calc (1 / (W : ℝ)) * _ ≤ (1 / (W : ℝ)) * (W : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 1 := by field_simp [hW_pos.ne']

private lemma trapPhi_eq_one_of_mem {W L_A : ℕ} (hW : 1 ≤ W) {Z : ℤ}
    (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ (L_A : ℤ) - (W : ℤ)) : trapPhi W L_A Z = 1 := by
  unfold trapPhi
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  have hinner : ∀ b ∈ Finset.Ico (-(W : ℤ) + 1) 1,
      (∑ a ∈ Finset.Ico 0 (L_A : ℤ), if a + b = Z then (1 : ℝ) else 0) = 1 := by
    intro b hb
    rw [Finset.mem_Ico] at hb
    have hmem : Z - b ∈ Finset.Ico 0 (L_A : ℤ) := by rw [Finset.mem_Ico]; omega
    rw [Finset.sum_eq_single (Z - b)]
    · simp
    · intro a _ hne
      have hne2 : a + b ≠ Z := fun h => hne (by omega)
      simp [hne2]
    · intro hnin; exact (hnin hmem).elim
  have hcard : (Finset.Ico (-(W : ℤ) + 1) 1).card = W := by rw [Int.card_Ico]; omega
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, hcard, mul_one]
  field_simp [hW_pos.ne']

private lemma trapPhi_eq_zero_of_outside {W L_A : ℕ} {Z : ℤ}
    (h_out : Z ≤ -(W : ℤ) ∨ (L_A : ℤ) ≤ Z) : trapPhi W L_A Z = 0 := by
  unfold trapPhi
  have hzero :
      (∑ b ∈ Finset.Ico (-(W : ℤ) + 1) 1,
        ∑ a ∈ Finset.Ico 0 (L_A : ℤ), if a + b = Z then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun a ha => ?_
    rw [Finset.mem_Ico] at hb ha
    have hne : a + b ≠ Z := by rcases h_out with h | h <;> omega
    simp [hne]
  rw [hzero, mul_zero]

/-- **Pillar 2a Covering & Periodic Cap (`M ≥ 16`):**
`trapPhi1 + trapPhi2` is non-negative, covers `[0, M)` with `1 ≤ trapPhi1 Y + trapPhi2 Y`, and
satisfies the wrapped `M`-periodic upper cap `≤ 2` across `ℤ`. -/
theorem discrete_trapezoid_covering_and_periodic_cap {M : ℕ} (hM : 16 ≤ M) (Y : ℤ) :
    0 ≤ trapPhi1 M Y ∧ 0 ≤ trapPhi2 M Y ∧
    ((0 ≤ Y ∧ Y < (M : ℤ)) → 1 ≤ trapPhi1 M Y + trapPhi2 M Y) ∧
    (∑ n ∈ ({-1, 0, 1} : Finset ℤ), (trapPhi1 M (Y + n * (M : ℤ)) + trapPhi2 M (Y + n * (M : ℤ)))) ≤ 2 := by
  have hW : 1 ≤ M / 8 := by omega
  refine ⟨trapPhi_nonneg Y, trapPhi_nonneg _, ?_, ?_⟩
  · rintro ⟨hY0, hYM⟩
    by_cases hhalf : Y ≤ ((M / 2 : ℕ) : ℤ)
    · have h1 := trapPhi_eq_one_of_mem (W := M / 8) (L_A := M / 2 + M / 8) hW hY0 (by omega)
      have h2 := trapPhi_nonneg (W := M / 8) (L_A := M / 2 + M / 8) (Y - ((M / 2 + 1 : ℕ) : ℤ))
      change trapPhi1 M Y = 1 at h1
      change 0 ≤ trapPhi2 M Y at h2
      linarith
    · have h2 := trapPhi_eq_one_of_mem (W := M / 8) (L_A := M / 2 + M / 8) hW
        (Z := Y - ((M / 2 + 1 : ℕ) : ℤ)) (by omega) (by omega)
      have h1 := trapPhi_nonneg (W := M / 8) (L_A := M / 2 + M / 8) Y
      change trapPhi2 M Y = 1 at h2
      change 0 ≤ trapPhi1 M Y at h1
      linarith
  · have hsum_one : ∀ (shift : ℤ),
        (∑ n ∈ ({-1, 0, 1} : Finset ℤ), trapPhi (M / 8) (M / 2 + M / 8) (Y - shift + n * (M : ℤ))) ≤ 1 := by
      intro shift
      let Z₀ := Y - shift
      by_cases hhit : ∃ n ∈ ({-1, 0, 1} : Finset ℤ),
          -((M / 8 : ℕ) : ℤ) < Z₀ + n * (M : ℤ) ∧ Z₀ + n * (M : ℤ) < ((M / 2 + M / 8 : ℕ) : ℤ)
      · rcases hhit with ⟨n₀, hn₀, hlo, hhi⟩
        rw [Finset.sum_eq_single n₀]
        · exact trapPhi_le_one hW _
        · intro n _ hne
          have hM_nn : (0 : ℤ) ≤ (M : ℤ) := by omega
          have hdiff : n * (M : ℤ) - n₀ * (M : ℤ) ≤ -(M : ℤ) ∨ (M : ℤ) ≤ n * (M : ℤ) - n₀ * (M : ℤ) := by
            rcases le_or_gt n n₀ with hle | hgt
            · left
              have hm : n - n₀ ≤ -1 := by omega
              calc n * (M : ℤ) - n₀ * (M : ℤ) = (n - n₀) * (M : ℤ) := by ring
                _ ≤ (-1) * (M : ℤ) := mul_le_mul_of_nonneg_right hm hM_nn
                _ = -(M : ℤ) := by ring
            · right
              have hp : 1 ≤ n - n₀ := by omega
              calc (M : ℤ) = 1 * (M : ℤ) := by ring
                _ ≤ (n - n₀) * (M : ℤ) := mul_le_mul_of_nonneg_right hp hM_nn
                _ = n * (M : ℤ) - n₀ * (M : ℤ) := by ring
          have hout : Z₀ + n * (M : ℤ) ≤ -((M / 8 : ℕ) : ℤ) ∨ ((M / 2 + M / 8 : ℕ) : ℤ) ≤ Z₀ + n * (M : ℤ) := by
            rcases hdiff with hL | hR
            · left; omega
            · right; omega
          exact trapPhi_eq_zero_of_outside hout
        · intro hnin; exact (hnin hn₀).elim
      · have hzero :
            (∑ n ∈ ({-1, 0, 1} : Finset ℤ), trapPhi (M / 8) (M / 2 + M / 8) (Z₀ + n * (M : ℤ))) = 0 := by
          refine Finset.sum_eq_zero fun n hn => ?_
          have hout : Z₀ + n * (M : ℤ) ≤ -((M / 8 : ℕ) : ℤ) ∨ ((M / 2 + M / 8 : ℕ) : ℤ) ≤ Z₀ + n * (M : ℤ) := by
            by_contra hneg
            apply hhit
            refine ⟨n, hn, ?_, ?_⟩ <;> omega
          exact trapPhi_eq_zero_of_outside hout
        linarith
    have hs1 := hsum_one 0
    have hs2 := hsum_one ((M / 2 + 1 : ℕ) : ℤ)
    rw [Finset.sum_add_distrib]
    have hrew1 : (∑ n ∈ ({-1, 0, 1} : Finset ℤ), trapPhi1 M (Y + n * (M : ℤ))) =
        ∑ n ∈ ({-1, 0, 1} : Finset ℤ), trapPhi (M / 8) (M / 2 + M / 8) (Y - 0 + n * (M : ℤ)) := by
      refine Finset.sum_congr rfl fun n _ => by simp [trapPhi1]
    have hrew2 : (∑ n ∈ ({-1, 0, 1} : Finset ℤ), trapPhi2 M (Y + n * (M : ℤ))) =
        ∑ n ∈ ({-1, 0, 1} : Finset ℤ),
          trapPhi (M / 8) (M / 2 + M / 8) (Y - ((M / 2 + 1 : ℕ) : ℤ) + n * (M : ℤ)) := by
      refine Finset.sum_congr rfl fun n _ => by
        simp only [trapPhi2]
        congr 1; ring
    rw [hrew1, hrew2]
    linarith

private lemma norm_cexp_sub_one_eq_two_abs_sin (θ : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (Real.pi * θ)| := by
  have hmid :
      Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) - 1 =
        Complex.exp (Real.pi * Complex.I * (θ : ℂ)) *
          (Complex.exp (Real.pi * Complex.I * (θ : ℂ)) -
            Complex.exp (-(Real.pi * Complex.I * (θ : ℂ)))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1; ring
    · simp
  have hsin :
      Complex.exp (Real.pi * Complex.I * (θ : ℂ)) -
        Complex.exp (-(Real.pi * Complex.I * (θ : ℂ))) =
      2 * Complex.I * (Real.sin (Real.pi * θ) : ℂ) := by
    have hneg_rew : 2 * Complex.I * Complex.sin ((Real.pi * θ : ℝ) : ℂ) =
        Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) -
          Complex.exp (-(((Real.pi * θ : ℝ) : ℂ) * Complex.I)) := by
      have h1 : Complex.sin ((Real.pi * θ : ℝ) : ℂ) =
          (Complex.exp (-(((Real.pi * θ : ℝ) : ℂ) * Complex.I)) -
            Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I)) * Complex.I / 2 := by
        rw [Complex.sin]; ring_nf
      have h2 : 2 * Complex.I * Complex.sin ((Real.pi * θ : ℝ) : ℂ) =
          (Complex.exp (-(((Real.pi * θ : ℝ) : ℂ) * Complex.I)) -
            Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I)) * (Complex.I * Complex.I) := by
        rw [h1]; ring
      rw [h2, Complex.I_mul_I]
      ring
    have hcast_sin : Complex.sin ((Real.pi * θ : ℝ) : ℂ) = (Real.sin (Real.pi * θ) : ℂ) :=
      (Complex.ofReal_sin _).symm
    rw [← hcast_sin, hneg_rew]
    congr 2 <;> push_cast <;> ring
  rw [hmid, hsin, norm_mul, norm_mul, norm_mul]
  have hu : ‖Complex.exp (Real.pi * Complex.I * (θ : ℂ))‖ = 1 := by
    have heq : Real.pi * Complex.I * (θ : ℂ) = ((Real.pi * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  rw [hu, one_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_geom_sum_cexp_le_inv_abs_sin (N : ℕ) {θ : ℝ} (hsin : Real.sin (Real.pi * θ) ≠ 0) :
    ‖∑ k ∈ Finset.range N, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))‖ ≤
      1 / |Real.sin (Real.pi * θ)| := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))
  have hz_norm : ‖z‖ = 1 := by
    have heq : 2 * Real.pi * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    dsimp [z]; rw [heq, Complex.norm_exp_ofReal_mul_I]
  have hz_sub : ‖z - 1‖ = 2 * |Real.sin (Real.pi * θ)| := norm_cexp_sub_one_eq_two_abs_sin θ
  have hz_ne : z ≠ 1 := by
    intro h1
    have h0 : ‖z - 1‖ = 0 := by rw [h1, sub_self, norm_zero]
    rw [hz_sub] at h0
    have hsin0 : |Real.sin (Real.pi * θ)| = 0 := by linarith
    exact hsin (abs_eq_zero.mp hsin0)
  have hsum : (∑ k ∈ Finset.range N, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))) =
      ∑ k ∈ Finset.range N, z ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  rw [hsum, geom_sum_eq hz_ne, norm_div]
  have hnum : ‖z ^ N - 1‖ ≤ 2 := by
    calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ ^ N + 1 := by simp [norm_pow]
      _ = 2 := by rw [hz_norm, one_pow]; norm_num
  rw [hz_sub]
  have hden_pos : 0 < 2 * |Real.sin (Real.pi * θ)| := by
    have := abs_pos.mpr hsin; positivity
  calc ‖z ^ N - 1‖ / (2 * |Real.sin (Real.pi * θ)|)
      ≤ 2 / (2 * |Real.sin (Real.pi * θ)|) := div_le_div_of_nonneg_right hnum hden_pos.le
    _ = 1 / |Real.sin (Real.pi * θ)| := by field_simp [abs_ne_zero.mpr hsin]

/-- **Pillar 2b Exact Quadratic Fourier Decay & Harmonic-Square Tail Bound:**
1. The Fourier transform of `trapPhi W L_A` satisfies `≤ 1 / (W * |sin(π * θ)|^2)`.
2. Jordan's bound `2 * |t| ≤ |sin(π * t)|` on `|t| ≤ 1 / 2`.
3. Harmonic-square tail sum `∑_{h ∈ Ico H₀ N} (1 / (h : ℝ)^2) ≤ 2 / (H₀ : ℝ)` for `2 ≤ H₀`. -/
theorem discrete_trapezoid_fourier_and_quadratic_tail :
    (∀ (W L_A : ℕ) (_hW : 1 ≤ W) (θ : ℝ), Real.sin (Real.pi * θ) ≠ 0 →
      ‖∑ Z ∈ Finset.Ico (-(W : ℤ) + 1) (L_A : ℤ),
          (trapPhi W L_A Z : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (Z : ℂ))‖ ≤
        1 / ((W : ℝ) * |Real.sin (Real.pi * θ)| ^ 2)) ∧
    (∀ t : ℝ, |t| ≤ 1 / 2 → 2 * |t| ≤ |Real.sin (Real.pi * t)|) ∧
    (∀ H₀ N : ℕ, 2 ≤ H₀ →
      (∑ h ∈ Finset.Ico H₀ N, (1 : ℝ) / ((h : ℝ) ^ 2)) ≤ 2 / (H₀ : ℝ)) := by
  refine ⟨fun W L_A hW θ hsin => ?_, fun t ht => ?_, fun H₀ N hH0 => ?_⟩
  · have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
    have hsplit_sum :
        (∑ Z ∈ Finset.Ico (-(W : ℤ) + 1) (L_A : ℤ),
          (trapPhi W L_A Z : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (Z : ℂ))) =
        (1 / (W : ℂ)) *
          ((∑ b ∈ Finset.Ico (-(W : ℤ) + 1) 1, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (b : ℂ))) *
          (∑ a ∈ Finset.Ico 0 (L_A : ℤ), Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (a : ℂ)))) := by
      have htrap_rew : ∀ Z : ℤ,
          (trapPhi W L_A Z : ℂ) =
            (1 / (W : ℂ)) * ∑ b ∈ Finset.Ico (-(W : ℤ) + 1) 1,
              ∑ a ∈ Finset.Ico 0 (L_A : ℤ), if a + b = Z then (1 : ℂ) else 0 := by
        intro Z
        unfold trapPhi
        push_cast
        refine congrArg ((1 / (W : ℂ)) * ·) ?_
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> norm_num
      have hswap :
          (∑ Z ∈ Finset.Ico (-(W : ℤ) + 1) (L_A : ℤ),
            (∑ b ∈ Finset.Ico (-(W : ℤ) + 1) 1,
              ∑ a ∈ Finset.Ico 0 (L_A : ℤ),
                (if a + b = Z then (1 : ℂ) else 0) *
                  Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (Z : ℂ)))) =
          ∑ b ∈ Finset.Ico (-(W : ℤ) + 1) 1, ∑ a ∈ Finset.Ico 0 (L_A : ℤ),
            Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((a + b : ℤ) : ℂ)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mem_Ico] at hb ha
        have hmemZ : a + b ∈ Finset.Ico (-(W : ℤ) + 1) (L_A : ℤ) := by
          rw [Finset.mem_Ico]; omega
        rw [Finset.sum_eq_single (a + b)]
        · simp
        · intro Z _ hne; simp [hne.symm]
        · intro hnin; exact (hnin hmemZ).elim
      calc (∑ Z ∈ Finset.Ico (-(W : ℤ) + 1) (L_A : ℤ),
              (trapPhi W L_A Z : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (Z : ℂ)))
          = (1 / (W : ℂ)) * ∑ Z ∈ Finset.Ico (-(W : ℤ) + 1) (L_A : ℤ),
              ∑ b ∈ Finset.Ico (-(W : ℤ) + 1) 1, ∑ a ∈ Finset.Ico 0 (L_A : ℤ),
                (if a + b = Z then (1 : ℂ) else 0) *
                  Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (Z : ℂ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun Z _ => ?_
            rw [htrap_rew Z, mul_assoc, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]
        _ = (1 / (W : ℂ)) * ∑ b ∈ Finset.Ico (-(W : ℤ) + 1) 1, ∑ a ∈ Finset.Ico 0 (L_A : ℤ),
              Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((a + b : ℤ) : ℂ)) := by
            rw [hswap]
        _ = (1 / (W : ℂ)) *
              ((∑ b ∈ Finset.Ico (-(W : ℤ) + 1) 1,
                Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (b : ℂ))) *
              (∑ a ∈ Finset.Ico 0 (L_A : ℤ),
                Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (a : ℂ)))) := by
            congr 1
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Complex.exp_add]
            congr 1; push_cast; ring
    have ha_bd :
        ‖∑ a ∈ Finset.Ico 0 (L_A : ℤ), Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (a : ℂ))‖ ≤
          1 / |Real.sin (Real.pi * θ)| := by
      have hbij :
          (∑ a ∈ Finset.Ico 0 (L_A : ℤ), Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (a : ℂ))) =
            ∑ k ∈ Finset.range L_A, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ)) := by
        refine Finset.sum_bij (fun a _ => a.toNat) ?_ ?_ ?_ ?_
        · intro a ha; rw [Finset.mem_Ico] at ha; rw [Finset.mem_range]; omega
        · intro a₁ ha₁ a₂ ha₂ heq
          rw [Finset.mem_Ico] at ha₁ ha₂; omega
        · intro k hk; rw [Finset.mem_range] at hk
          refine ⟨(k : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by simp⟩
        · intro a ha; rw [Finset.mem_Ico] at ha
          have hsub : ((a.toNat : ℕ) : ℂ) = (a : ℂ) := by
            exact_mod_cast (Int.toNat_of_nonneg ha.1)
          rw [hsub]
      rw [hbij]
      exact norm_geom_sum_cexp_le_inv_abs_sin L_A hsin
    have hb_bd :
        ‖∑ b ∈ Finset.Ico (-(W : ℤ) + 1) 1, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (b : ℂ))‖ ≤
          1 / |Real.sin (Real.pi * θ)| := by
      let c0 : ℂ := Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((-(W : ℤ) + 1 : ℤ) : ℂ))
      have hbij :
          (∑ b ∈ Finset.Ico (-(W : ℤ) + 1) 1, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (b : ℂ))) =
            c0 * ∑ k ∈ Finset.range W, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun b _ => (b - (-(W : ℤ) + 1)).toNat) ?_ ?_ ?_ ?_
        · intro b hb; rw [Finset.mem_Ico] at hb; rw [Finset.mem_range]; omega
        · intro b₁ hb₁ b₂ hb₂ heq; rw [Finset.mem_Ico] at hb₁ hb₂; omega
        · intro k hk; rw [Finset.mem_range] at hk
          refine ⟨(-(W : ℤ) + 1) + (k : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
          have : (-(W : ℤ) + 1 + (k : ℤ) - (-(W : ℤ) + 1)).toNat = k := by omega
          exact this
        · intro b hb; rw [Finset.mem_Ico] at hb
          dsimp [c0]
          rw [← Complex.exp_add]
          congr 1
          have hsub : ((b - (-(W : ℤ) + 1)).toNat : ℤ) = b - (-(W : ℤ) + 1) :=
            Int.toNat_of_nonneg (by omega)
          have hsub_c : (((b - (-(W : ℤ) + 1)).toNat : ℕ) : ℂ) = (b : ℂ) - ((-(W : ℤ) + 1 : ℤ) : ℂ) := by
            exact_mod_cast hsub
          rw [hsub_c]; ring
      have hc0 : ‖c0‖ = 1 := by
        dsimp [c0]
        have heq : 2 * Real.pi * Complex.I * (θ : ℂ) * ((-(W : ℤ) + 1 : ℤ) : ℂ) =
            ((2 * Real.pi * θ * ((-(W : ℤ) + 1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [heq, Complex.norm_exp_ofReal_mul_I]
      rw [hbij, norm_mul, hc0, one_mul]
      exact norm_geom_sum_cexp_le_inv_abs_sin W hsin
    rw [hsplit_sum, norm_mul, norm_mul]
    have hinvW : ‖(1 / (W : ℂ))‖ = 1 / (W : ℝ) := by
      rw [one_div, norm_inv, Complex.norm_natCast, one_div]
    rw [hinvW]
    have hbd_prod :
        1 / (W : ℝ) *
          (‖∑ b ∈ Finset.Ico (-(W : ℤ) + 1) 1, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (b : ℂ))‖ *
          ‖∑ a ∈ Finset.Ico 0 (L_A : ℤ), Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (a : ℂ))‖) ≤
        1 / (W : ℝ) * ((1 / |Real.sin (Real.pi * θ)|) * (1 / |Real.sin (Real.pi * θ)|)) := by
      have hm1 := mul_le_mul hb_bd ha_bd (norm_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left hm1 (by positivity)
    calc _ ≤ 1 / (W : ℝ) * ((1 / |Real.sin (Real.pi * θ)|) * (1 / |Real.sin (Real.pi * θ)|)) := hbd_prod
      _ = 1 / ((W : ℝ) * |Real.sin (Real.pi * θ)| ^ 2) := by ring
  · have hpi_t : |Real.pi * t| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_pos]
    have hj := Real.mul_abs_le_abs_sin hpi_t
    rw [abs_mul, abs_of_pos Real.pi_pos] at hj
    have hsimp : (2 / Real.pi) * (Real.pi * |t|) = 2 * |t| := by
      field_simp [Real.pi_pos.ne']
    linarith
  · by_cases hlt : N ≤ H₀
    · have hemp : Finset.Ico H₀ N = ∅ := Finset.Ico_eq_empty_of_le hlt
      rw [hemp, Finset.sum_empty]
      positivity
    · have hH0N : H₀ ≤ N := by omega
      have hterm : ∀ h ∈ Finset.Ico H₀ N,
          (1 : ℝ) / ((h : ℝ) ^ 2) ≤ 1 / ((h - 1 : ℕ) : ℝ) - 1 / (h : ℝ) := by
        intro h hh
        rw [Finset.mem_Ico] at hh
        have hhc : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
          have heq : (h - 1) + 1 = h := by omega
          have hreal : ((h - 1 : ℕ) : ℝ) + 1 = (h : ℝ) := by exact_mod_cast heq
          linarith
        have hh2 : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (by omega : 2 ≤ h)
        have hh_pos : (0 : ℝ) < (h : ℝ) := by linarith
        have hm1_pos : (0 : ℝ) < (h : ℝ) - 1 := by linarith
        rw [hhc]
        have hdiff : 1 / ((h : ℝ) - 1) - 1 / (h : ℝ) = 1 / ((h : ℝ) * ((h : ℝ) - 1)) := by
          field_simp [hh_pos.ne', hm1_pos.ne']; ring
        rw [hdiff]
        exact one_div_le_one_div_of_le (mul_pos hh_pos hm1_pos) (by nlinarith)
      have htele :
          (∑ h ∈ Finset.Ico H₀ N, (1 / ((h - 1 : ℕ) : ℝ) - 1 / (h : ℝ))) =
            1 / ((H₀ - 1 : ℕ) : ℝ) - 1 / ((H₀ - 1 + (N - H₀) : ℕ) : ℝ) := by
        have hbij :
            (∑ h ∈ Finset.Ico H₀ N, (1 / ((h - 1 : ℕ) : ℝ) - 1 / (h : ℝ))) =
              ∑ k ∈ Finset.range (N - H₀),
                (1 / ((H₀ - 1 + k : ℕ) : ℝ) - 1 / ((H₀ - 1 + (k + 1) : ℕ) : ℝ)) := by
          refine Finset.sum_bij (fun h _ => h - H₀) ?_ ?_ ?_ ?_
          · intro h hh; rw [Finset.mem_Ico] at hh; rw [Finset.mem_range]; omega
          · intro h₁ hh₁ h₂ hh₂ heq; rw [Finset.mem_Ico] at hh₁ hh₂; omega
          · intro k hk; rw [Finset.mem_range] at hk
            refine ⟨H₀ + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro h hh; rw [Finset.mem_Ico] at hh
            have e1 : H₀ - 1 + (h - H₀) = h - 1 := by omega
            have e2 : H₀ - 1 + (h - H₀ + 1) = h := by omega
            rw [e1, e2]
        rw [hbij]
        exact Finset.sum_range_sub' (fun m => (1 : ℝ) / ((H₀ - 1 + m : ℕ) : ℝ)) (N - H₀)
      have hle1 : 1 / ((H₀ - 1 : ℕ) : ℝ) - 1 / ((H₀ - 1 + (N - H₀) : ℕ) : ℝ) ≤ 2 / (H₀ : ℝ) := by
        have hH_ge2 : (2 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast hH0
        have hm1_eq : ((H₀ - 1 : ℕ) : ℝ) + 1 = (H₀ : ℝ) := by
          exact_mod_cast (by omega : H₀ - 1 + 1 = H₀)
        have hhm1_pos : (0 : ℝ) < ((H₀ - 1 : ℕ) : ℝ) := by linarith
        have h2Hm : (H₀ : ℝ) ≤ 2 * ((H₀ - 1 : ℕ) : ℝ) := by linarith
        have h1_le : 1 / ((H₀ - 1 : ℕ) : ℝ) ≤ 2 / (H₀ : ℝ) := by
          rw [div_le_div_iff₀ hhm1_pos (by linarith)]
          linarith
        have hN_nn : (0 : ℝ) ≤ 1 / ((H₀ - 1 + (N - H₀) : ℕ) : ℝ) := by positivity
        linarith
      exact (Finset.sum_le_sum hterm).trans (by rw [htele]; exact hle1)

end CollatzAnalytic.EvenStepBallotSwapAndTrapezoidTransferBase

-- APAF Bioinformatics | EvenStepBallotSwapAndTrapezoidTransferBase.lean | Approved | 2026-12-18
