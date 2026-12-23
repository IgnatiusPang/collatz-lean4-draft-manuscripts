/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.BoundedZeroZeroStarsAndBarsBase
import CollatzAnalytic.K00CyclicShiftAndBinomLowerBase

/-!
# Exact 2D `(k_00, k_000)` Definitions, Cyclic Invariance & 3-State Recurrence (`#621` Base 1a)

Extends `#616` (`BoundedZeroZeroStarsAndBarsBase`) and `#620` (`K00CyclicShiftAndBinomLowerBase`)
to the joint `(k_00, k_000)` pair/triple counts on actual unweighted `C_L`:

1. `countZeroZeroZero` and `cycZeroZeroZero` with exact `rotWord` invariance.
2. Exact zero-shift cyclic equality when a word starts or ends with `true`.
3. 3-state partition (`slice2DEnd1`, `slice2DEnd01`, `slice2DEnd00`), Pascal identity
   `pascal_fEnd_sum`, and exact one-step recurrence lemmas for `K00K000RaneyAndGfBase`.

Honest scope: foundational base for `#621`; does **not** close the Collatz conjecture.
-/

namespace CollatzAnalytic.K00K000StarsAndBarsBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.BallotSlackConcentrationBase
open CollatzAnalytic.SturmianFreeDepthDiamondSupermartingaleBase
open CollatzAnalytic.PrunedBoundaryRigidityBase
open CollatzAnalytic.BoundedZeroZeroStarsAndBarsBase
open CollatzAnalytic.K00CyclicShiftAndBinomLowerBase

/-! ## 1. `countZeroZeroZero`, `cycZeroZeroZero`, & Subshift Finsets -/

/-- Exact number of adjacent `false, false, false` (`000`) triples in a length-`L` parity word. -/
def countZeroZeroZero (L : ℕ) (w : Fin L → Bool) : ℕ :=
  ((Finset.range (L - 2)).filter
    (fun i => if h : i + 2 < L then
      w ⟨i, by omega⟩ = false ∧ w ⟨i + 1, by omega⟩ = false ∧ w ⟨i + 2, h⟩ = false
    else false)).card

/-- Cyclic number of adjacent `false, false, false` (`000`) triples on `Z / L Z`. -/
def cycZeroZeroZero (L : ℕ) (hL : 1 ≤ L) (w : Fin L → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin L)).filter
    (fun i => w i = false ∧
      w ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = false ∧
      w ⟨(i.val + 2) % L, Nat.mod_lt _ (by omega)⟩ = false)).card

/-- Exact slice of length-`L` words with `m` ones, `k₂` `00`-pairs, and `k₃` `000`-triples. -/
def k00k000Slice (L m k₂ k₃ : ℕ) : Finset (Fin L → Bool) :=
  Finset.univ.filter (fun w => finOnes L w = m ∧ countZeroZero L w = k₂ ∧ countZeroZeroZero L w = k₃)

/-- Strict-ballot length-`L` `000`-free words with at most `K₂` adjacent `00` pairs. -/
def no000BallotFinset (L K₂ : ℕ) : Finset (Fin L → Bool) :=
  (ballotFinset 0 0 L).filter (fun w => countZeroZeroZero L w = 0 ∧ countZeroZero L w ≤ K₂)

/-- Minimal-`m` boundary slice of `no000BallotFinset L K₂`. -/
def no000BoundaryFinset (L K₂ : ℕ) : Finset (Fin L → Bool) :=
  (no000BallotFinset L K₂).filter (fun w => finOnes L w = ballotMinM L)

/-- Strict-ballot length-`L` words in the 2D wedge `k_00 ≤ K₂ ∧ K₃ ≤ k_000`. -/
def k00k000WedgeBallotFinset (L K₂ K₃ : ℕ) : Finset (Fin L → Bool) :=
  (ballotFinset 0 0 L).filter (fun w => countZeroZero L w ≤ K₂ ∧ K₃ ≤ countZeroZeroZero L w)

/-- Minimal-`m` boundary slice of `k00k000WedgeBallotFinset L K₂ K₃`. -/
def k00k000WedgeBoundaryFinset (L K₂ K₃ : ℕ) : Finset (Fin L → Bool) :=
  (k00k000WedgeBallotFinset L K₂ K₃).filter (fun w => finOnes L w = ballotMinM L)

/-- Words in `k00k000Slice L m k₂ k₃` ending in `true`. -/
def slice2DEnd1 (L m k₂ k₃ : ℕ) : Finset (Fin L → Bool) :=
  if h : 1 ≤ L then
    (k00k000Slice L m k₂ k₃).filter (fun w => w ⟨L - 1, by omega⟩ = true)
  else ∅

/-- Words in `k00k000Slice L m k₂ k₃` ending in `0` and not `00`. -/
def slice2DEnd01 (L m k₂ k₃ : ℕ) : Finset (Fin L → Bool) :=
  if h : 1 ≤ L then
    (k00k000Slice L m k₂ k₃).filter
      (fun w => w ⟨L - 1, by omega⟩ = false ∧
        (if h2 : 2 ≤ L then w ⟨L - 2, by omega⟩ = true else True))
  else ∅

/-- Words in `k00k000Slice L m k₂ k₃` ending in `00`. -/
def slice2DEnd00 (L m k₂ k₃ : ℕ) : Finset (Fin L → Bool) :=
  if h : 2 ≤ L then
    (k00k000Slice L m k₂ k₃).filter
      (fun w => w ⟨L - 1, by omega⟩ = false ∧ w ⟨L - 2, by omega⟩ = false)
  else ∅

lemma countZeroZeroZero_snocWord {n : ℕ} (u : Fin n → Bool) (b : Bool) :
    countZeroZeroZero (n + 1) (snocWord u b) =
      countZeroZeroZero n u +
        (if h : 2 ≤ n then
          (if u ⟨n - 2, by omega⟩ = false ∧ u ⟨n - 1, by omega⟩ = false ∧ b = false then 1 else 0)
        else 0) := by
  unfold countZeroZeroZero
  by_cases h2 : 2 ≤ n
  · simp only [h2, ↓reduceDIte]
    have hsub : (n + 1) - 2 = n - 1 := by omega
    have hrg : Finset.range (n - 1) = insert (n - 2) (Finset.range (n - 2)) := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, Finset.range_add_one]
    rw [hsub, hrg, Finset.filter_insert]
    have hfilt :
        (Finset.range (n - 2)).filter
          (fun i => if h : i + 2 < n + 1 then
            snocWord u b ⟨i, by omega⟩ = false ∧ snocWord u b ⟨i + 1, by omega⟩ = false ∧
            snocWord u b ⟨i + 2, h⟩ = false else false) =
        (Finset.range (n - 2)).filter
          (fun i => if h : i + 2 < n then
            u ⟨i, by omega⟩ = false ∧ u ⟨i + 1, by omega⟩ = false ∧ u ⟨i + 2, h⟩ = false else false) := by
      refine Finset.filter_congr fun i hi => ?_
      have hil : i < n - 2 := Finset.mem_range.mp hi
      have h1 : i + 2 < n := by omega
      have h2' : i + 2 < n + 1 := by omega
      simp only [h1, h2', ↓reduceDIte]
      have ha : snocWord u b ⟨i, by omega⟩ = u ⟨i, by omega⟩ := by
        simp [snocWord, Fin.snoc, show i < n by omega]
      have hb : snocWord u b ⟨i + 1, by omega⟩ = u ⟨i + 1, by omega⟩ := by
        simp [snocWord, Fin.snoc, show i + 1 < n by omega]
      have hc : snocWord u b ⟨i + 2, h2'⟩ = u ⟨i + 2, h1⟩ := by
        simp [snocWord, Fin.snoc, h1]
      rw [ha, hb, hc]
    rw [hfilt]
    have hlcond :
        (if h : (n - 2) + 2 < n + 1 then
          snocWord u b ⟨n - 2, by omega⟩ = false ∧ snocWord u b ⟨(n - 2) + 1, by omega⟩ = false ∧
          snocWord u b ⟨(n - 2) + 2, h⟩ = false else false) ↔
        (u ⟨n - 2, by omega⟩ = false ∧ u ⟨n - 1, by omega⟩ = false ∧ b = false) := by
      have hlt : (n - 2) + 2 < n + 1 := by omega
      simp only [hlt, ↓reduceDIte]
      have ha : snocWord u b ⟨n - 2, by omega⟩ = u ⟨n - 2, by omega⟩ := by
        simp [snocWord, Fin.snoc, show n - 2 < n by omega]
      have hb : snocWord u b ⟨(n - 2) + 1, by omega⟩ = u ⟨n - 1, by omega⟩ := by
        have heq : (⟨(n - 2) + 1, by omega⟩ : Fin (n + 1)) = Fin.castSucc ⟨n - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq]; exact Fin.snoc_castSucc _ _ _
      have hc : snocWord u b ⟨(n - 2) + 2, hlt⟩ = b := by
        have heq : (⟨(n - 2) + 2, hlt⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq, snocWord_last]
      rw [ha, hb, hc]
    by_cases hc : u ⟨n - 2, by omega⟩ = false ∧ u ⟨n - 1, by omega⟩ = false ∧ b = false
    · have hnm : (n - 2) ∉ (Finset.range (n - 2)).filter
          (fun i => if h : i + 2 < n then
            u ⟨i, by omega⟩ = false ∧ u ⟨i + 1, by omega⟩ = false ∧ u ⟨i + 2, h⟩ = false else false) := by
        simp
      rw [ite_eq_left (hlcond.mpr hc), ite_eq_left hc]
      exact Finset.card_insert_of_notMem hnm
    · rw [ite_eq_right (mt hlcond.mp hc), ite_eq_right hc, add_zero]
  · simp only [h2, ↓reduceDIte, add_zero]
    rw [show (n + 1) - 2 = 0 by omega, show n - 2 = 0 by omega]
    simp

lemma countZeroZeroZero_snoc_true {n : ℕ} (u : Fin n → Bool) :
    countZeroZeroZero (n + 1) (Fin.snoc (α := fun _ => Bool) u true) = countZeroZeroZero n u := by
  change countZeroZeroZero (n + 1) (snocWord u true) = countZeroZeroZero n u
  rw [countZeroZeroZero_snocWord]
  by_cases h2 : 2 ≤ n <;> simp [h2]

/-! ## 2. Exact `rotWord` Invariance & Zero-Shift Cyclic Equality -/

lemma cycZeroZeroZero_rotWord (L : ℕ) (hL : 1 ≤ L) (k : Fin L) (w : Fin L → Bool) :
    cycZeroZeroZero L hL (rotWord L hL k w) = cycZeroZeroZero L hL w := by
  have hmod : ∀ (i : Fin L) (d : ℕ),
      (⟨(k.val + (i.val + d) % L) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
      ⟨((k.val + i.val) % L + d) % L, Nat.mod_lt _ (by omega)⟩ := fun i d => by
    apply Fin.ext; dsimp only
    rw [Nat.add_mod k.val ((i.val + d) % L), Nat.mod_mod, ← Nat.add_mod,
      Nat.add_mod ((k.val + i.val) % L) d, Nat.mod_mod, ← Nat.add_mod, add_assoc]
  unfold cycZeroZeroZero
  refine Finset.card_bij (fun i _ => (⟨(k.val + i.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L)) ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨_, h0, h1, h2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, ?_, ?_⟩
    · dsimp only [rotWord] at h1; rwa [hmod i 1] at h1
    · dsimp only [rotWord] at h2; rwa [hmod i 2] at h2
  · intro i₁ _ i₂ _ heq
    have hval : (k.val + i₁.val) % L = (k.val + i₂.val) % L := congrArg Fin.val heq
    have hsub : ∀ i : Fin L, (L - k.val + (k.val + i.val) % L) % L = i.val := fun i => by
      rw [Nat.add_mod (L - k.val), Nat.mod_mod, ← Nat.add_mod,
        show L - k.val + (k.val + i.val) = L + i.val by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt i.isLt]
    apply Fin.ext; rw [← hsub i₁, ← hsub i₂, hval]
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨_, h0, h1, h2⟩
    let i : Fin L := ⟨(L - k.val + j.val) % L, Nat.mod_lt _ (by omega)⟩
    have hij : (⟨(k.val + i.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j := by
      apply Fin.ext; dsimp only [i]
      rw [Nat.add_mod k.val, Nat.mod_mod, ← Nat.add_mod,
        show k.val + (L - k.val + j.val) = L + j.val by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt j.isLt]
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, hij⟩
    · change w ⟨(k.val + i.val) % L, Nat.mod_lt _ (by omega)⟩ = false; rw [hij]; exact h0
    · change w ⟨(k.val + (i.val + 1) % L) % L, Nat.mod_lt _ (by omega)⟩ = false
      rw [hmod i 1, show (k.val + i.val) % L = j.val from congrArg Fin.val hij]; exact h1
    · change w ⟨(k.val + (i.val + 2) % L) % L, Nat.mod_lt _ (by omega)⟩ = false
      rw [hmod i 2, show (k.val + i.val) % L = j.val from congrArg Fin.val hij]; exact h2

lemma ballotFinset_head_true {L : ℕ} (hL : 1 ≤ L) {w : Fin L → Bool}
    (hw : w ∈ ballotFinset 0 0 L) : w ⟨0, by omega⟩ = true := by
  have hbal := (Finset.mem_filter.mp hw).2 ⟨0, by omega⟩
  simp only [zero_add, onesTotal_succ, show onesTotal 0 (extWord L w) = 0 from rfl,
    show extWord L w 0 = w ⟨0, by omega⟩ by simp [extWord, show 0 < L by omega]] at hbal
  cases hb : w ⟨0, by omega⟩
  · rw [hb] at hbal; norm_num at hbal
  · rfl

lemma countZeroZero_eq_cyc_of_end_or_head_true {L : ℕ} (hL : 1 ≤ L) {w : Fin L → Bool}
    (hbt : w ⟨0, by omega⟩ = true ∨ w ⟨L - 1, by omega⟩ = true) :
    countZeroZero L w = cycZeroZero L hL w := by
  have hle := countZeroZero_le_cycZeroZero L hL w
  refine le_antisymm hle ?_
  unfold countZeroZero cycZeroZero
  refine Finset.card_le_card_of_injOn (fun i : Fin L => i.val) ?_ ?_
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨_, h0, h1⟩
    have hil : i.val < L - 1 := by
      by_contra hge
      have heq : i = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hn : (⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ := by
        apply Fin.ext; dsimp only; rw [show i.val + 1 = L by omega, Nat.mod_self]
      rw [heq] at h0; rw [hn] at h1
      rcases hbt with ht | ht <;> simp_all
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hil, ?_⟩
    have hlt1 : i.val + 1 < L := by omega
    simp only [hlt1, ↓reduceDIte]
    exact ⟨h0, by simpa [Nat.mod_eq_of_lt hlt1] using h1⟩
  · intro i₁ _ i₂ _ heq; exact Fin.ext heq

lemma countZeroZeroZero_eq_cyc_of_end_or_head_true {L : ℕ} (hL : 1 ≤ L) {w : Fin L → Bool}
    (hbt : w ⟨0, by omega⟩ = true ∨ w ⟨L - 1, by omega⟩ = true) :
    countZeroZeroZero L w = cycZeroZeroZero L hL w := by
  have hle : countZeroZeroZero L w ≤ cycZeroZeroZero L hL w := by
    unfold countZeroZeroZero cycZeroZeroZero
    refine Finset.card_le_card_of_injOn
      (fun i : ℕ => (⟨i % L, Nat.mod_lt _ (by omega)⟩ : Fin L)) ?_ ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hir, hc⟩
      have hil : i < L - 2 := Finset.mem_range.mp hir
      have hlt2 : i + 2 < L := by omega
      have hlt1 : i + 1 < L := by omega
      have hlt0 : i < L := by omega
      simp only [hlt2, ↓reduceDIte] at hc
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · simpa [Nat.mod_eq_of_lt hlt0] using hc.1
      · simpa [Nat.mod_eq_of_lt hlt0, Nat.mod_eq_of_lt hlt1] using hc.2.1
      · simpa [Nat.mod_eq_of_lt hlt0, Nat.mod_eq_of_lt hlt2] using hc.2.2
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁ < L := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1; omega
      have h2 : i₂ < L := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1; omega
      have hv : i₁ % L = i₂ % L := congrArg Fin.val heq
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
  refine le_antisymm hle ?_
  unfold countZeroZeroZero cycZeroZeroZero
  refine Finset.card_le_card_of_injOn (fun i : Fin L => i.val) ?_ ?_
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨_, h0, h1, h2⟩
    have hil : i.val < L - 2 := by
      by_contra hge
      by_cases h1e : i.val = L - 1
      · have heq : i = ⟨L - 1, by omega⟩ := Fin.ext h1e
        have hn : (⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ := by
          apply Fin.ext; dsimp only; rw [show i.val + 1 = L by omega, Nat.mod_self]
        rw [heq] at h0; rw [hn] at h1
        rcases hbt with ht | ht <;> simp_all
      · have h2e : i.val = L - 2 := by omega
        have hn1 : (⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨L - 1, by omega⟩ := by
          apply Fin.ext; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hn2 : (⟨(i.val + 2) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ := by
          apply Fin.ext; dsimp only; rw [show i.val + 2 = L by omega, Nat.mod_self]
        rw [hn1] at h1; rw [hn2] at h2
        rcases hbt with ht | ht <;> simp_all
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hil, ?_⟩
    have hlt2 : i.val + 2 < L := by omega
    have hlt1 : i.val + 1 < L := by omega
    simp only [hlt2, ↓reduceDIte]
    exact ⟨h0, by simpa [Nat.mod_eq_of_lt hlt1] using h1, by simpa [Nat.mod_eq_of_lt hlt2] using h2⟩
  · intro i₁ _ i₂ _ heq; exact Fin.ext heq

/-! ## 3. 3-State Recurrence Formulas & One-Step Reductions -/

def fEnd1 (L m k₂ k₃ : ℕ) : ℕ :=
  if k₂ = 0 then (if k₃ = 0 then Nat.choose m (L - m) else 0)
  else Nat.choose m (L - m - k₂) * Nat.choose (L - m - k₂) (k₂ - k₃) * Nat.choose (k₂ - 1) k₃

def fEnd01 (L m k₂ k₃ : ℕ) : ℕ :=
  if k₂ = 0 then (if k₃ = 0 then Nat.choose m (L - m - 1) else 0)
  else if L - m ≤ k₂ then 0
  else Nat.choose m (L - m - k₂ - 1) * Nat.choose (L - m - k₂ - 1) (k₂ - k₃) * Nat.choose (k₂ - 1) k₃

def fEnd00 (L m k₂ k₃ : ℕ) : ℕ :=
  if k₂ = 0 ∨ L - m ≤ k₂ then 0
  else Nat.choose m (L - m - k₂ - 1) * Nat.choose (L - m - k₂ - 1) (k₂ - k₃ - 1) * Nat.choose (k₂ - 1) k₃

lemma pascal_fEnd_sum (L m k₂ k₃ : ℕ) (hL : 1 ≤ L) (hm : m < L) :
    fEnd1 L m k₂ k₃ + fEnd01 L m k₂ k₃ + fEnd00 L m k₂ k₃ =
      if k₂ = 0 then (if k₃ = 0 then Nat.choose (m + 1) (L - m) else 0)
      else Nat.choose (m + 1) (L - m - k₂) * Nat.choose (L - m - k₂) (k₂ - k₃) * Nat.choose (k₂ - 1) k₃ := by
  by_cases hk2 : k₂ = 0
  · subst hk2; by_cases hk3 : k₃ = 0
    · subst hk3; simp only [fEnd1, fEnd01, fEnd00, ↓reduceIte, true_or, add_zero]
      have hp := Nat.choose_succ_succ m (L - m - 1)
      simp only [Nat.succ_eq_add_one] at hp
      rw [show L - m - 1 + 1 = L - m by omega] at hp; linarith
    · simp [fEnd1, fEnd01, fEnd00, hk3]
  · simp only [fEnd1, fEnd01, fEnd00, hk2, false_or, ↓reduceIte]
    by_cases hk3 : k₃ < k₂
    · set z := L - m - k₂
      by_cases hle : L - m ≤ k₂
      · simp only [hle, ↓reduceIte, add_zero, show z = 0 by omega, Nat.choose_zero_right, one_mul,
          Nat.choose_eq_zero_of_lt (show 0 < k₂ - k₃ by omega), mul_zero, zero_mul]
      · simp only [hle, ↓reduceIte]
        have hz : 1 ≤ z := by omega
        have hpair : Nat.choose m (z - 1) * Nat.choose (z - 1) (k₂ - k₃) +
            Nat.choose m (z - 1) * Nat.choose (z - 1) (k₂ - k₃ - 1) =
            Nat.choose m (z - 1) * Nat.choose z (k₂ - k₃) := by
          rw [← mul_add]; congr 1
          have hp := Nat.choose_succ_succ (z - 1) (k₂ - k₃ - 1)
          simp only [Nat.succ_eq_add_one] at hp
          rw [show z - 1 + 1 = z by omega, show k₂ - k₃ - 1 + 1 = k₂ - k₃ by omega] at hp
          linarith
        have hp2 := Nat.choose_succ_succ m (z - 1)
        simp only [Nat.succ_eq_add_one] at hp2
        rw [show z - 1 + 1 = z by omega] at hp2
        calc Nat.choose m z * Nat.choose z (k₂ - k₃) * Nat.choose (k₂ - 1) k₃ +
              Nat.choose m (z - 1) * Nat.choose (z - 1) (k₂ - k₃) * Nat.choose (k₂ - 1) k₃ +
              Nat.choose m (z - 1) * Nat.choose (z - 1) (k₂ - k₃ - 1) * Nat.choose (k₂ - 1) k₃
            = (Nat.choose m z * Nat.choose z (k₂ - k₃) +
                (Nat.choose m (z - 1) * Nat.choose (z - 1) (k₂ - k₃) +
                 Nat.choose m (z - 1) * Nat.choose (z - 1) (k₂ - k₃ - 1))) *
                Nat.choose (k₂ - 1) k₃ := by ring
          _ = (Nat.choose m (z - 1) + Nat.choose m z) * Nat.choose z (k₂ - k₃) *
                Nat.choose (k₂ - 1) k₃ := by rw [hpair]; ring
          _ = Nat.choose (m + 1) z * Nat.choose z (k₂ - k₃) * Nat.choose (k₂ - 1) k₃ := by
              rw [← hp2]
    · simp [Nat.choose_eq_zero_of_lt (show k₂ - 1 < k₃ by omega)]

lemma slice2D_partition {L m k₂ k₃ : ℕ} (hL : 1 ≤ L) :
    (k00k000Slice L m k₂ k₃).card =
      (slice2DEnd1 L m k₂ k₃).card + (slice2DEnd01 L m k₂ k₃).card + (slice2DEnd00 L m k₂ k₃).card := by
  let S := k00k000Slice L m k₂ k₃
  have h1 := Finset.card_filter_add_card_filter_not (s := S) (p := fun w => w ⟨L - 1, by omega⟩ = true)
  have hneg1 : S.filter (fun w => ¬ (w ⟨L - 1, by omega⟩ = true)) =
      S.filter (fun w => w ⟨L - 1, by omega⟩ = false) := by ext w; simp [Bool.not_eq_true]
  rw [hneg1] at h1
  unfold slice2DEnd1 slice2DEnd01 slice2DEnd00
  simp only [hL, ↓reduceDIte]
  by_cases h2 : 2 ≤ L
  · simp only [h2, ↓reduceDIte]
    let S0 := S.filter (fun w => w ⟨L - 1, by omega⟩ = false)
    have hsplit := Finset.card_filter_add_card_filter_not (s := S0) (p := fun w => w ⟨L - 2, by omega⟩ = true)
    have hA : S0.filter (fun w => w ⟨L - 2, by omega⟩ = true) =
        S.filter (fun w => w ⟨L - 1, by omega⟩ = false ∧ w ⟨L - 2, by omega⟩ = true) := by
      ext w; simp [S0, and_assoc]
    have hB : S0.filter (fun w => ¬ (w ⟨L - 2, by omega⟩ = true)) =
        S.filter (fun w => w ⟨L - 1, by omega⟩ = false ∧ w ⟨L - 2, by omega⟩ = false) := by
      ext w; simp [S0, Bool.not_eq_true, and_assoc]
    rw [hA, hB] at hsplit
    change S.card = (S.filter (fun w => w ⟨L - 1, by omega⟩ = true)).card +
      (S.filter (fun w => w ⟨L - 1, by omega⟩ = false ∧ w ⟨L - 2, by omega⟩ = true)).card +
      (S.filter (fun w => w ⟨L - 1, by omega⟩ = false ∧ w ⟨L - 2, by omega⟩ = false)).card
    change (S.filter (fun w => w ⟨L - 1, by omega⟩ = false ∧ w ⟨L - 2, by omega⟩ = true)).card +
      (S.filter (fun w => w ⟨L - 1, by omega⟩ = false ∧ w ⟨L - 2, by omega⟩ = false)).card =
      (S.filter (fun w => w ⟨L - 1, by omega⟩ = false)).card at hsplit
    omega
  · simp only [h2, ↓reduceDIte, and_true, Finset.card_empty, add_zero]
    exact h1.symm

lemma slice2DEnd1_succ {n m k₂ k₃ : ℕ} (hn : 1 ≤ n) :
    (slice2DEnd1 (n + 1) m k₂ k₃).card =
      if m = 0 then 0 else (k00k000Slice n (m - 1) k₂ k₃).card := by
  unfold slice2DEnd1; simp only [show 1 ≤ n + 1 by omega, ↓reduceDIte]
  by_cases hm0 : m = 0
  · subst hm0; simp only [↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw hl
    have ho := (Finset.mem_filter.mp hw).2.1
    rw [← snocWord_initWord_last w, finOnes_snocWord, show w ⟨n, by omega⟩ = true from hl] at ho
    simp at ho
  · simp only [hm0, ↓reduceIte]
    refine Finset.card_bij (fun w _ => initWord w) ?_ ?_ ?_
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hsw, hl⟩
      rcases Finset.mem_filter.mp hsw with ⟨_, ho, hk2, hk3⟩
      have hl' : w ⟨n, by omega⟩ = true := hl
      rw [← snocWord_initWord_last w, finOnes_snocWord, hl'] at ho
      rw [← snocWord_initWord_last w, countZeroZero_snocWord hn, hl'] at hk2
      rw [← snocWord_initWord_last w, countZeroZeroZero_snocWord, hl'] at hk3
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp at ho; omega, by simpa using hk2,
        by by_cases h2 : 2 ≤ n <;> simp [h2] at hk3 ⊢ <;> exact hk3⟩
    · intro w₁ h₁ w₂ h₂ heq
      have hl₁ : w₁ ⟨n, by omega⟩ = true := (Finset.mem_filter.mp h₁).2
      have hl₂ : w₂ ⟨n, by omega⟩ = true := (Finset.mem_filter.mp h₂).2
      rw [← snocWord_initWord_last w₁, ← snocWord_initWord_last w₂, hl₁, hl₂, heq]
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨_, ho, hk2, hk3⟩
      refine ⟨snocWord u true,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, snocWord_last u true⟩,
        initWord_snocWord u true⟩
      · rw [finOnes_snocWord, ho]; simp; omega
      · rw [countZeroZero_snocWord hn, hk2]; simp
      · rw [countZeroZeroZero_snocWord, hk3]; by_cases h2 : 2 ≤ n <;> simp [h2]

lemma slice2DEnd01_succ {n m k₂ k₃ : ℕ} (hn : 1 ≤ n) :
    (slice2DEnd01 (n + 1) m k₂ k₃).card = (slice2DEnd1 n m k₂ k₃).card := by
  unfold slice2DEnd01 slice2DEnd1
  simp only [show 1 ≤ n + 1 by omega, show 2 ≤ n + 1 by omega, hn, ↓reduceDIte]
  refine Finset.card_bij (fun w _ => initWord w) ?_ ?_ ?_
  · intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hsw, hl, hp⟩
    rcases Finset.mem_filter.mp hsw with ⟨_, ho, hk2, hk3⟩
    have hl' : w ⟨n, by omega⟩ = false := hl
    have hp' : initWord w ⟨n - 1, by omega⟩ = true := hp
    rw [← snocWord_initWord_last w, finOnes_snocWord, hl'] at ho
    rw [← snocWord_initWord_last w, countZeroZero_snocWord hn, hl', hp'] at hk2
    rw [← snocWord_initWord_last w, countZeroZeroZero_snocWord] at hk3
    simp only [hp', hl'] at hk3
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa using ho, by simpa using hk2,
      by by_cases h2 : 2 ≤ n <;> simp [h2] at hk3 ⊢ <;> exact hk3⟩, hp'⟩
  · intro w₁ h₁ w₂ h₂ heq
    have hl₁ : w₁ ⟨n, by omega⟩ = false := (Finset.mem_filter.mp h₁).2.1
    have hl₂ : w₂ ⟨n, by omega⟩ = false := (Finset.mem_filter.mp h₂).2.1
    rw [← snocWord_initWord_last w₁, ← snocWord_initWord_last w₂, hl₁, hl₂, heq]
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hsu, hp⟩
    rcases Finset.mem_filter.mp hsu with ⟨_, ho, hk2, hk3⟩
    refine ⟨snocWord u false, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩,
      snocWord_last u false, ?_⟩, initWord_snocWord u false⟩
    · rw [finOnes_snocWord, ho]; simp
    · rw [countZeroZero_snocWord hn, hk2, hp]; simp
    · rw [countZeroZeroZero_snocWord, hk3]; by_cases h2 : 2 ≤ n <;> simp [h2, hp]
    · change Fin.snoc (α := fun _ => Bool) u false (Fin.castSucc ⟨n - 1, by omega⟩) = true
      rw [Fin.snoc_castSucc]; exact hp

lemma slice2DEnd00_succ {n m k₂ k₃ : ℕ} (hn : 1 ≤ n) :
    (slice2DEnd00 (n + 1) m k₂ k₃).card =
      if k₂ = 0 then 0
      else (slice2DEnd01 n m (k₂ - 1) k₃).card +
        (if k₃ = 0 then 0 else (slice2DEnd00 n m (k₂ - 1) (k₃ - 1)).card) := by
  rw [slice2DEnd00]
  simp only [show 2 ≤ n + 1 by omega, ↓reduceDIte]
  by_cases hk2 : k₂ = 0
  · subst hk2; simp only [↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw ⟨hl, hp⟩
    have hz := (Finset.mem_filter.mp hw).2.2.1
    rw [← snocWord_initWord_last w, countZeroZero_snocWord hn,
      show w ⟨n, by omega⟩ = false from hl, show initWord w ⟨n - 1, by omega⟩ = false from hp] at hz
    simp at hz
  · simp only [hk2, ↓reduceIte]
    let S := (k00k000Slice (n + 1) m k₂ k₃).filter
      (fun w => w ⟨n + 1 - 1, by omega⟩ = false ∧ w ⟨n + 1 - 2, by omega⟩ = false)
    by_cases h2 : 2 ≤ n
    · have hsp := Finset.card_filter_add_card_filter_not (s := S) (p := fun w => w ⟨n - 2, by omega⟩ = true)
      have hA : (S.filter (fun w => w ⟨n - 2, by omega⟩ = true)).card = (slice2DEnd01 n m (k₂ - 1) k₃).card := by
        unfold slice2DEnd01; simp only [hn, h2, ↓reduceDIte]
        refine Finset.card_bij (fun w _ => initWord w) ?_ ?_ ?_
        · intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwS, hpp⟩
          rcases Finset.mem_filter.mp hwS with ⟨hsw, hl, hp⟩
          rcases Finset.mem_filter.mp hsw with ⟨_, ho, h2c, h3c⟩
          have hl' : w ⟨n, by omega⟩ = false := hl
          have hp' : initWord w ⟨n - 1, by omega⟩ = false := hp
          have hpp' : initWord w ⟨n - 2, by omega⟩ = true := hpp
          rw [← snocWord_initWord_last w, finOnes_snocWord, hl'] at ho
          rw [← snocWord_initWord_last w, countZeroZero_snocWord hn, hl', hp'] at h2c
          rw [← snocWord_initWord_last w, countZeroZeroZero_snocWord] at h3c
          simp only [h2, ↓reduceDIte, hpp', hp', hl'] at h3c
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa using ho, by simp at h2c; omega, by simpa using h3c⟩, hp', hpp'⟩
        · intro w₁ h₁ w₂ h₂ heq
          have hl₁ : w₁ ⟨n, by omega⟩ = false := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2.1
          have hl₂ : w₂ ⟨n, by omega⟩ = false := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2.1
          rw [← snocWord_initWord_last w₁, ← snocWord_initWord_last w₂, hl₁, hl₂, heq]
        · intro u hu
          rcases Finset.mem_filter.mp hu with ⟨hsu, hp, hpp⟩
          rcases Finset.mem_filter.mp hsu with ⟨_, ho, h2c, h3c⟩
          refine ⟨snocWord u false, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, snocWord_last u false, ?_⟩, ?_⟩,
            initWord_snocWord u false⟩
          · rw [finOnes_snocWord, ho]; simp
          · rw [countZeroZero_snocWord hn, h2c, hp]; simp; omega
          · rw [countZeroZeroZero_snocWord, h3c]; simp [h2, hpp, hp]
          · change Fin.snoc (α := fun _ => Bool) u false (Fin.castSucc ⟨n - 1, by omega⟩) = false
            rw [Fin.snoc_castSucc]; exact hp
          · change Fin.snoc (α := fun _ => Bool) u false (Fin.castSucc ⟨n - 2, by omega⟩) = true
            rw [Fin.snoc_castSucc]; exact hpp
      have hB : (S.filter (fun w => ¬ (w ⟨n - 2, by omega⟩ = true))).card =
          if k₃ = 0 then 0 else (slice2DEnd00 n m (k₂ - 1) (k₃ - 1)).card := by
        by_cases hk3 : k₃ = 0
        · subst hk3; simp only [↓reduceIte]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w hwS hnot
          have hpp' : initWord w ⟨n - 2, by omega⟩ = false := Bool.eq_false_iff.mpr hnot
          rcases Finset.mem_filter.mp hwS with ⟨hsw, hl, hp⟩
          have h3c := (Finset.mem_filter.mp hsw).2.2.2
          rw [← snocWord_initWord_last w, countZeroZeroZero_snocWord] at h3c
          simp only [h2, ↓reduceDIte, hpp', show initWord w ⟨n - 1, by omega⟩ = false from hp,
            show w ⟨n, by omega⟩ = false from hl] at h3c
          simp at h3c
        · simp only [hk3, ↓reduceIte]; unfold slice2DEnd00; simp only [h2, ↓reduceDIte]
          refine Finset.card_bij (fun w _ => initWord w) ?_ ?_ ?_
          · intro w hw
            rcases Finset.mem_filter.mp hw with ⟨hwS, hnot⟩
            have hpp' : initWord w ⟨n - 2, by omega⟩ = false := Bool.eq_false_iff.mpr hnot
            rcases Finset.mem_filter.mp hwS with ⟨hsw, hl, hp⟩
            rcases Finset.mem_filter.mp hsw with ⟨_, ho, h2c, h3c⟩
            have hl' : w ⟨n, by omega⟩ = false := hl
            have hp' : initWord w ⟨n - 1, by omega⟩ = false := hp
            rw [← snocWord_initWord_last w, finOnes_snocWord, hl'] at ho
            rw [← snocWord_initWord_last w, countZeroZero_snocWord hn, hl', hp'] at h2c
            rw [← snocWord_initWord_last w, countZeroZeroZero_snocWord] at h3c
            simp only [h2, ↓reduceDIte, hpp', hp', hl'] at h3c
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simpa using ho, by simp at h2c; omega, by simp at h3c; omega⟩, hp', hpp'⟩
          · intro w₁ h₁ w₂ h₂ heq
            have hl₁ : w₁ ⟨n, by omega⟩ = false := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2.1
            have hl₂ : w₂ ⟨n, by omega⟩ = false := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2.1
            rw [← snocWord_initWord_last w₁, ← snocWord_initWord_last w₂, hl₁, hl₂, heq]
          · intro u hu
            rcases Finset.mem_filter.mp hu with ⟨hsu, hp, hpp⟩
            rcases Finset.mem_filter.mp hsu with ⟨_, ho, h2c, h3c⟩
            refine ⟨snocWord u false, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, snocWord_last u false, ?_⟩, ?_⟩,
              initWord_snocWord u false⟩
            · rw [finOnes_snocWord, ho]; simp
            · rw [countZeroZero_snocWord hn, h2c, hp]; simp; omega
            · rw [countZeroZeroZero_snocWord, h3c]; simp [h2, hpp, hp]; omega
            · change Fin.snoc (α := fun _ => Bool) u false (Fin.castSucc ⟨n - 1, by omega⟩) = false
              rw [Fin.snoc_castSucc]; exact hp
            · change ¬ (Fin.snoc (α := fun _ => Bool) u false (Fin.castSucc ⟨n - 2, by omega⟩) = true)
              rw [Fin.snoc_castSucc, hpp]; decide
      exact hsp.symm.trans (by rw [hA, hB])
    · have hn1 : n = 1 := by omega
      subst hn1
      have h00_empty : (slice2DEnd00 1 m (k₂ - 1) (k₃ - 1)).card = 0 := by simp [slice2DEnd00]
      rw [h00_empty, ite_self, add_zero]
      by_cases hc : m = 0 ∧ k₂ = 1 ∧ k₃ = 0
      · rcases hc with ⟨rfl, rfl, rfl⟩
        have hL : ((k00k000Slice 2 0 1 0).filter
            (fun w => w ⟨1, by omega⟩ = false ∧ w ⟨0, by omega⟩ = false)) = {fun _ => false} := by
          ext w; simp only [Finset.mem_filter, k00k000Slice, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨_, h1, h0⟩; funext i; fin_cases i <;> assumption
          · intro hw; subst hw; refine ⟨⟨?_, ?_, ?_⟩, rfl, rfl⟩ <;> decide
        have hR : slice2DEnd01 1 0 0 0 = {fun _ => false} := by
          ext w; simp only [slice2DEnd01, show 1 ≤ 1 by omega, show ¬ (2 ≤ 1) by omega, ↓reduceDIte,
            Finset.mem_filter, k00k000Slice, Finset.mem_univ, true_and, and_true, Finset.mem_singleton]
          constructor
          · rintro ⟨_, h0⟩; funext i; fin_cases i; exact h0
          · intro hw; subst hw; refine ⟨⟨?_, ?_, ?_⟩, rfl⟩ <;> decide
        change ((k00k000Slice 2 0 1 0).filter
          (fun w => w ⟨1, by omega⟩ = false ∧ w ⟨0, by omega⟩ = false)).card = (slice2DEnd01 1 0 0 0).card
        rw [hL, hR]; simp
      · have hL : S = ∅ := by
          ext w; simp only [S, Finset.mem_filter, k00k000Slice, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]
          rintro ⟨⟨ho, h2c, h3c⟩, h1, h0⟩
          have hw : w = fun _ => false := by funext i; fin_cases i <;> assumption
          subst hw
          have h0' : finOnes 2 (fun _ => false) = 0 := by decide
          have h2' : countZeroZero 2 (fun _ => false) = 1 := by decide
          have h3' : countZeroZeroZero 2 (fun _ => false) = 0 := by decide
          exact hc ⟨ho.symm.trans h0', h2c.symm.trans h2', h3c.symm.trans h3'⟩
        have hR : slice2DEnd01 1 m (k₂ - 1) k₃ = ∅ := by
          ext w; simp only [slice2DEnd01, show 1 ≤ 1 by omega, show ¬ (2 ≤ 1) by omega, ↓reduceDIte,
            Finset.mem_filter, k00k000Slice, Finset.mem_univ, true_and, and_true,
            Finset.notMem_empty, iff_false]
          rintro ⟨⟨ho, h2c, h3c⟩, h0⟩
          have hw : w = fun _ => false := by funext i; fin_cases i; exact h0
          subst hw
          have h0' : finOnes 1 (fun _ => false) = 0 := by decide
          have h2' : countZeroZero 1 (fun _ => false) = 0 := by decide
          have h3' : countZeroZeroZero 1 (fun _ => false) = 0 := by decide
          exact hc ⟨by omega, by omega, by omega⟩
        change S.card = (slice2DEnd01 1 m (k₂ - 1) k₃).card
        rw [hL, hR]; simp

end

end CollatzAnalytic.K00K000StarsAndBarsBase

/- APAF Bioinformatics | K00K000StarsAndBarsBase.lean | Approved | 2026-12-23 -/
