/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ZeroZeroFreeSupercriticalSubshiftBase
import CollatzAnalytic.ZeroZeroFreeBoundarySpikeDecayBase
import CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase

/-!
# Bounded and Linear `00`-Pair Stars-and-Bars Bijection & Two-Variable Bounds (`#616` Base)

Extends `#615` (`no00BallotFinset L`) to the exact `00`-pair count `countZeroZero L w`, proving:

1. **`countZeroZero_eq_zero_iff_isZeroZeroFree` (`Side A`):** Exact equivalence with `#615`'s
   `IsZeroZeroFree L w`.
2. **`exact_k00_slice_card_eq_choose_mul` (`Side A`):** Exact stars-and-bars bijection
   `|k00Slice L m k| = Nat.choose (m + 1) (L - m - k) * Nat.choose (L - m - 1) k` for all `m < L`,
   proved via last-bit `(A, B)` induction (split into words ending in `true` vs. `false`).
3. **`k00_slice_card_le_two_var_rat` (`Side A`):** Universal two-variable generating-function
   bound for any `x > 0, y > 0`.
4. **`k00_bounded_band_card_upper_bound` (`Side A`):** For every fixed `K : ℕ`, explicit
   `(L + 1)^(K + 1) * (1575 / 1000)^L` upper bound across the linear band `m ≤ ballotMinM L + L / 100`.
5. **`k00_linear_boundary_card_upper_bound` (`Side A`):** For `m = ballotMinM L` and `k ≤ L / 100`,
   explicit `(L + 1) * (1616 / 1000)^L` upper bound using `(x, y) = (13 / 10, 3 / 100)` (`95 * k ≤ L`).

Honest scope: covers bounded-`k` (`∀ K`) linear boundary bands and linear `k ≤ L / 100`
boundary slices; does **not** cover unconstrained `k` on general `C_L^{aper}` or close Collatz.
-/

namespace CollatzAnalytic.BoundedZeroZeroStarsAndBarsBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.ZeroZeroFreeSupercriticalSubshiftBase

/-! ## 1. `00`-Pair Counter and Subshift Finsets -/

/-- Exact number of adjacent `false, false` (`00`) pairs in a length-`L` parity word. -/
def countZeroZero (L : ℕ) (w : Fin L → Bool) : ℕ :=
  ((Finset.range (L - 1)).filter
    (fun i => if h : i + 1 < L then w ⟨i, by omega⟩ = false ∧ w ⟨i + 1, h⟩ = false else false)).card

/-- Exact slice of length-`L` words with `m` ones and `k` adjacent `00` pairs. -/
def k00Slice (L m k : ℕ) : Finset (Fin L → Bool) :=
  Finset.univ.filter (fun w => finOnes L w = m ∧ countZeroZero L w = k)

/-- Length-`L` words with at most `K` adjacent `00` pairs. -/
def k00Finset (L K : ℕ) : Finset (Fin L → Bool) :=
  Finset.univ.filter (fun w => countZeroZero L w ≤ K)

/-- Strict-ballot length-`L` words with at most `K` adjacent `00` pairs. -/
def k00BallotFinset (L K : ℕ) : Finset (Fin L → Bool) :=
  (ballotFinset 0 0 L).filter (fun w => countZeroZero L w ≤ K)

/-- Minimal-`m` boundary slice of `k00BallotFinset L K`. -/
def k00BoundaryFinset (L K : ℕ) : Finset (Fin L → Bool) :=
  (k00BallotFinset L K).filter (fun w => finOnes L w = ballotMinM L)

/-- Prefix of length `n` obtained by dropping the last bit. -/
private def initWord {n : ℕ} (w : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i => w i.castSucc

/-- Appending one bit at the right end of a length-`n` word. -/
private def snocWord {n : ℕ} (u : Fin n → Bool) (b : Bool) : Fin (n + 1) → Bool :=
  Fin.snoc u b

@[simp]
private lemma initWord_snocWord {n : ℕ} (u : Fin n → Bool) (b : Bool) :
    initWord (snocWord u b) = u := by
  funext i; simp [initWord, snocWord]

@[simp]
private lemma snocWord_last {n : ℕ} (u : Fin n → Bool) (b : Bool) :
    snocWord u b ⟨n, by omega⟩ = b := by
  change Fin.snoc (α := fun _ => Bool) u b (Fin.last n) = b
  simp

private lemma snocWord_initWord_last {n : ℕ} (w : Fin (n + 1) → Bool) :
    snocWord (initWord w) (w ⟨n, by omega⟩) = w := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · change Fin.snoc (α := fun _ => Bool) (initWord w) (w ⟨n, by omega⟩) (Fin.last n) = w (Fin.last n)
    rw [Fin.snoc_last]; rfl
  · intro j; simp [snocWord, initWord]

lemma finOnes_snocWord {n : ℕ} (u : Fin n → Bool) (b : Bool) :
    finOnes (n + 1) (snocWord u b) = finOnes n u + (if b then 1 else 0) := by
  unfold finOnes
  have hpre : ∀ r ≤ n, onesTotal r (extWord (n + 1) (snocWord u b)) = onesTotal r (extWord n u) := by
    intro r hr; induction r with
    | zero => rfl
    | succ j ih =>
        rw [onesTotal_succ, onesTotal_succ, ih (by omega)]
        have hj : j < n := by omega
        have h1 : extWord (n + 1) (snocWord u b) j = u ⟨j, hj⟩ := by
          simp [extWord, show j < n + 1 by omega, snocWord, Fin.snoc, hj]
        have h2 : extWord n u j = u ⟨j, hj⟩ := by simp [extWord, hj]
        rw [h1, h2]
  rw [onesTotal_succ, hpre n le_rfl]
  have hlast : extWord (n + 1) (snocWord u b) n = b := by
    simp only [extWord, show n < n + 1 by omega, ↓reduceDIte, snocWord_last]
  rw [hlast]

lemma countZeroZero_snocWord {n : ℕ} (hn : 1 ≤ n) (u : Fin n → Bool) (b : Bool) :
    countZeroZero (n + 1) (snocWord u b) =
      countZeroZero n u + (if u ⟨n - 1, by omega⟩ = false ∧ b = false then 1 else 0) := by
  unfold countZeroZero
  have hsub1 : (n + 1) - 1 = n := by omega
  have hrange : Finset.range n = insert (n - 1) (Finset.range (n - 1)) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.range_add_one]
  rw [hsub1, hrange, Finset.filter_insert]
  have hfilt_eq :
      (Finset.range (n - 1)).filter
          (fun i => if h : i + 1 < n + 1 then
            snocWord u b ⟨i, by omega⟩ = false ∧ snocWord u b ⟨i + 1, h⟩ = false else false) =
      (Finset.range (n - 1)).filter
          (fun i => if h : i + 1 < n then
            u ⟨i, by omega⟩ = false ∧ u ⟨i + 1, h⟩ = false else false) := by
    refine Finset.filter_congr fun i hi => ?_
    have hil : i < n - 1 := Finset.mem_range.mp hi
    have h1 : i + 1 < n := by omega
    have h2 : i + 1 < n + 1 := by omega
    have hi_n : i < n := by omega
    simp only [h1, h2, ↓reduceDIte]
    have ha : snocWord u b ⟨i, by omega⟩ = u ⟨i, hi_n⟩ := by
      simp [snocWord, Fin.snoc, hi_n]
    have hb : snocWord u b ⟨i + 1, h2⟩ = u ⟨i + 1, h1⟩ := by
      simp [snocWord, Fin.snoc, h1]
    rw [ha, hb]
  rw [hfilt_eq]
  have hlast_cond :
      (if h : (n - 1) + 1 < n + 1 then
        snocWord u b ⟨n - 1, by omega⟩ = false ∧ snocWord u b ⟨(n - 1) + 1, h⟩ = false else false) ↔
      (u ⟨n - 1, by omega⟩ = false ∧ b = false) := by
    have hlt : (n - 1) + 1 < n + 1 := by omega
    simp only [hlt, ↓reduceDIte]
    have ha : snocWord u b ⟨n - 1, by omega⟩ = u ⟨n - 1, by omega⟩ := by
      simp [snocWord, Fin.snoc, show n - 1 < n by omega]
    have hb : snocWord u b ⟨(n - 1) + 1, hlt⟩ = b := by
      have heq : (⟨(n - 1) + 1, hlt⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq, snocWord_last]
    rw [ha, hb]
  by_cases hc : u ⟨n - 1, by omega⟩ = false ∧ b = false
  · have hmem : (n - 1) ∉ (Finset.range (n - 1)).filter
        (fun i => if h : i + 1 < n then u ⟨i, by omega⟩ = false ∧ u ⟨i + 1, h⟩ = false else false) := by
      simp
    rw [ite_eq_left (hlast_cond.mpr hc), ite_eq_left hc]
    exact Finset.card_insert_of_notMem hmem
  · rw [ite_eq_right (mt hlast_cond.mp hc), ite_eq_right hc, add_zero]

lemma countZeroZero_eq_zero_iff_isZeroZeroFree (L : ℕ) (w : Fin L → Bool) :
    countZeroZero L w = 0 ↔ IsZeroZeroFree L w := by
  unfold countZeroZero IsZeroZeroFree
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h i hi hwi
    by_contra hw1
    have hf : w ⟨i.val + 1, hi⟩ = false := by cases hb : w ⟨i.val + 1, hi⟩ <;> simp_all
    have := h (Finset.mem_range.mpr (by omega : i.val < L - 1))
    simp only [hi, ↓reduceDIte, not_and] at this
    exact this hwi hf
  · intro h i hi
    have hil : i + 1 < L := by have := Finset.mem_range.mp hi; omega
    simp only [hil, ↓reduceDIte, not_and]
    intro h0 h1
    have ht := h ⟨i, by omega⟩ hil h0
    simp_all

lemma no00BallotFinset_eq_k00BallotFinset_zero (L : ℕ) :
    no00BallotFinset L = k00BallotFinset L 0 := by
  ext w; simp [no00BallotFinset, k00BallotFinset, countZeroZero_eq_zero_iff_isZeroZeroFree]

lemma no00BallotFinset_subset_k00BallotFinset (L K : ℕ) :
    no00BallotFinset L ⊆ k00BallotFinset L K := by
  intro w hw
  rw [no00BallotFinset_eq_k00BallotFinset_zero] at hw
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, by
    have := (Finset.mem_filter.mp hw).2; omega⟩

/-! ## 2. Exact Stars-and-Bars Bijection via Last-Bit `(A, B)` Induction -/

private def sliceEnd (L m k : ℕ) (b : Bool) : Finset (Fin L → Bool) :=
  if h : 1 ≤ L then
    (k00Slice L m k).filter (fun w => w ⟨L - 1, by omega⟩ = b)
  else ∅

private lemma slice_card_split {n : ℕ} (m k : ℕ) :
    (k00Slice (n + 1) m k).card = (sliceEnd (n + 1) m k true).card + (sliceEnd (n + 1) m k false).card := by
  unfold sliceEnd
  have h1 : 1 ≤ n + 1 := by omega
  simp only [h1, ↓reduceDIte]
  have h := Finset.card_filter_add_card_filter_not (s := k00Slice (n + 1) m k)
    (p := fun w => w ⟨n + 1 - 1, by omega⟩ = true)
  have hneg : (k00Slice (n + 1) m k).filter (fun w => ¬ (w ⟨n + 1 - 1, by omega⟩ = true)) =
      (k00Slice (n + 1) m k).filter (fun w => w ⟨n + 1 - 1, by omega⟩ = false) := by
    ext w; simp [Bool.not_eq_true]
  rw [hneg] at h; exact h.symm

private lemma sliceEnd_true_card {n m k : ℕ} (hn : 1 ≤ n) :
    (sliceEnd (n + 1) m k true).card =
      if m = 0 then 0 else (k00Slice n (m - 1) k).card := by
  by_cases hm0 : m = 0
  · subst hm0; simp only [↓reduceIte, sliceEnd, show 1 ≤ n + 1 by omega, ↓reduceDIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw hlast
    have hones := (Finset.mem_filter.mp hw).2.1
    rw [← snocWord_initWord_last w, finOnes_snocWord] at hones
    have hl : w ⟨n, by omega⟩ = true := by simpa [show n + 1 - 1 = n by omega] using hlast
    rw [hl] at hones; simp at hones
  · simp only [hm0, ↓reduceIte, sliceEnd, show 1 ≤ n + 1 by omega, ↓reduceDIte]
    refine Finset.card_bij (fun w _ => initWord w) ?_ ?_ ?_
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hsw, hlast⟩
      rcases Finset.mem_filter.mp hsw with ⟨_, hones, hzz⟩
      have hl : w ⟨n, by omega⟩ = true := hlast
      rw [← snocWord_initWord_last w, finOnes_snocWord, hl] at hones
      rw [← snocWord_initWord_last w, countZeroZero_snocWord hn, hl] at hzz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp at hones; omega, by simpa using hzz⟩
    · intro w₁ h₁ w₂ h₂ heq
      rw [← snocWord_initWord_last w₁, ← snocWord_initWord_last w₂]
      have h1 : w₁ ⟨n, by omega⟩ = true := (Finset.mem_filter.mp h₁).2
      have h2 : w₂ ⟨n, by omega⟩ = true := (Finset.mem_filter.mp h₂).2
      rw [h1, h2, heq]
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨_, hones, hzz⟩
      refine ⟨snocWord u true, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩,
        initWord_snocWord u true⟩
      · rw [finOnes_snocWord, hones]; simp; omega
      · rw [countZeroZero_snocWord hn, hzz]; simp
      · exact snocWord_last u true

private lemma sliceEnd_false_card {n m k : ℕ} (hn : 1 ≤ n) :
    (sliceEnd (n + 1) m k false).card =
      (sliceEnd n m k true).card + (if k = 0 then 0 else (sliceEnd n m (k - 1) false).card) := by
  have h1 : 1 ≤ n + 1 := by omega
  let S := sliceEnd (n + 1) m k false
  let S1 := S.filter (fun w => w ⟨n - 1, by omega⟩ = true)
  let S0 := S.filter (fun w => w ⟨n - 1, by omega⟩ = false)
  have hpart : S.card = S1.card + S0.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun w => w ⟨n - 1, by omega⟩ = true)
    have hneg : S.filter (fun w => ¬ (w ⟨n - 1, by omega⟩ = true)) = S0 := by
      ext w; simp [S0, Bool.not_eq_true]
    rw [hneg] at h; exact h.symm
  have hS1 : S1.card = (sliceEnd n m k true).card := by
    unfold sliceEnd; simp only [hn, ↓reduceDIte]
    refine Finset.card_bij (fun w _ => initWord w) ?_ ?_ ?_
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwS, hprev⟩
      rcases Finset.mem_filter.mp hwS with ⟨hsw, hlast⟩
      rcases Finset.mem_filter.mp hsw with ⟨_, hones, hzz⟩
      have hl : w ⟨n, by omega⟩ = false := hlast
      have hp : initWord w ⟨n - 1, by omega⟩ = true := hprev
      rw [← snocWord_initWord_last w, finOnes_snocWord, hl] at hones
      rw [← snocWord_initWord_last w, countZeroZero_snocWord hn, hl, hp] at hzz
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hones, by simpa using hzz⟩, hp⟩
    · intro w₁ h₁ w₂ h₂ heq
      rw [← snocWord_initWord_last w₁, ← snocWord_initWord_last w₂]
      have hl₁ : w₁ ⟨n, by omega⟩ = false := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
      have hl₂ : w₂ ⟨n, by omega⟩ = false := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
      rw [hl₁, hl₂, heq]
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hsu, hprev⟩
      rcases Finset.mem_filter.mp hsu with ⟨_, hones, hzz⟩
      refine ⟨snocWord u false, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, snocWord_last u false⟩, ?_⟩, initWord_snocWord u false⟩
      · rw [finOnes_snocWord, hones]; simp
      · rw [countZeroZero_snocWord hn, hzz, hprev]; simp
      · change Fin.snoc (α := fun _ => Bool) u false (Fin.castSucc ⟨n - 1, by omega⟩) = true
        rw [Fin.snoc_castSucc]; exact hprev
  have hS0 : S0.card = if k = 0 then 0 else (sliceEnd n m (k - 1) false).card := by
    by_cases hk0 : k = 0
    · subst hk0; simp only [↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hwS hprev
      rcases Finset.mem_filter.mp hwS with ⟨hsw, hlast⟩
      have hzz := (Finset.mem_filter.mp hsw).2.2
      have hl : w ⟨n, by omega⟩ = false := hlast
      have hp : initWord w ⟨n - 1, by omega⟩ = false := hprev
      rw [← snocWord_initWord_last w, countZeroZero_snocWord hn, hl, hp] at hzz
      simp at hzz
    · simp only [hk0, ↓reduceIte, sliceEnd, hn, ↓reduceDIte]
      refine Finset.card_bij (fun w _ => initWord w) ?_ ?_ ?_
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwS, hprev⟩
        rcases Finset.mem_filter.mp hwS with ⟨hsw, hlast⟩
        rcases Finset.mem_filter.mp hsw with ⟨_, hones, hzz⟩
        have hl : w ⟨n, by omega⟩ = false := hlast
        have hp : initWord w ⟨n - 1, by omega⟩ = false := hprev
        rw [← snocWord_initWord_last w, finOnes_snocWord, hl] at hones
        rw [← snocWord_initWord_last w, countZeroZero_snocWord hn, hl, hp] at hzz
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hones,
          by simp at hzz; omega⟩, hp⟩
      · intro w₁ h₁ w₂ h₂ heq
        rw [← snocWord_initWord_last w₁, ← snocWord_initWord_last w₂]
        have hl₁ : w₁ ⟨n, by omega⟩ = false := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
        have hl₂ : w₂ ⟨n, by omega⟩ = false := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
        rw [hl₁, hl₂, heq]
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hsu, hprev⟩
        rcases Finset.mem_filter.mp hsu with ⟨_, hones, hzz⟩
        refine ⟨snocWord u false, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, snocWord_last u false⟩, ?_⟩, initWord_snocWord u false⟩
        · rw [finOnes_snocWord, hones]; simp
        · rw [countZeroZero_snocWord hn, hzz, hprev]; simp; omega
        · change Fin.snoc (α := fun _ => Bool) u false (Fin.castSucc ⟨n - 1, by omega⟩) = false
          rw [Fin.snoc_castSucc]; exact hprev
  exact hpart.trans (by rw [hS1, hS0])

private lemma onesTotal_eq_sum_range (r : ℕ) (f : ℕ → Bool) :
    onesTotal r f = ∑ j ∈ Finset.range r, (if f j then 1 else 0) := by
  induction r with
  | zero => rfl
  | succ k ih => rw [onesTotal_succ, Finset.sum_range_succ, ih]

private lemma sliceEnd_true_and_false_closed_form :
    ∀ L m k : ℕ, 1 ≤ L → m < L →
      (sliceEnd L m k true).card = Nat.choose m (L - m - k) * Nat.choose (L - m - 1) k ∧
      (sliceEnd L m k false).card = Nat.choose m (L - m - k - 1) * Nat.choose (L - m - 1) k := by
  intro L
  induction L with
  | zero => intro _ _ h; omega
  | succ n ih =>
      intro m k _ hm
      by_cases hn0 : n = 0
      · subst hn0
        have hm0 : m = 0 := by omega
        subst hm0
        constructor
        · unfold sliceEnd; simp only [show 1 ≤ 1 by omega, ↓reduceDIte]
          have hem : (k00Slice 1 0 k).filter (fun w => w ⟨0, by omega⟩ = true) = ∅ := by
            ext w; simp only [Finset.mem_filter, k00Slice, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false]
            rintro ⟨⟨hones, _⟩, ht⟩
            unfold finOnes at hones
            rw [onesTotal_succ, show onesTotal 0 (extWord 1 w) = 0 from rfl,
              show extWord 1 w 0 = true by simp [extWord]; exact ht] at hones
            simp at hones
          rw [hem, Finset.card_empty]
          by_cases hk0 : k = 0
          · subst hk0; simp
          · simp [Nat.choose_eq_zero_of_lt (show 0 < k by omega)]
        · unfold sliceEnd; simp only [show 1 ≤ 1 by omega, ↓reduceDIte]
          by_cases hk0 : k = 0
          · subst hk0
            have hsing : (k00Slice 1 0 0).filter (fun w => w ⟨0, by omega⟩ = false) = {fun _ => false} := by
              ext w; simp only [Finset.mem_filter, k00Slice, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨_, hf⟩; funext i; fin_cases i; exact hf
              · intro hw; subst hw; refine ⟨⟨?_, ?_⟩, rfl⟩
                · unfold finOnes; rw [onesTotal_succ]; simp [extWord]; rfl
                · simp [countZeroZero]
            rw [hsing, Finset.card_singleton]; simp
          · have hem : (k00Slice 1 0 k).filter (fun w => w ⟨0, by omega⟩ = false) = ∅ := by
              ext w; simp only [Finset.mem_filter, k00Slice, Finset.mem_univ, true_and,
                Finset.notMem_empty, iff_false]
              rintro ⟨⟨_, hzz⟩, _⟩; simp [countZeroZero] at hzz; exact hk0 hzz.symm
            rw [hem, Finset.card_empty]
            simp [Nat.choose_eq_zero_of_lt (show 0 < k by omega)]
      · have hn1 : 1 ≤ n := by omega
        constructor
        · rw [sliceEnd_true_card hn1]
          by_cases hm0 : m = 0
          · subst hm0; simp only [↓reduceIte]
            by_cases hk : k ≤ n
            · have : n + 1 - 0 - k ≥ 1 := by omega
              rw [Nat.choose_eq_zero_of_lt (show 0 < n + 1 - 0 - k by omega)]; simp
            · simp [Nat.choose_eq_zero_of_lt (show n < k by omega)]
          · simp only [hm0, ↓reduceIte]
            by_cases hmn : m < n
            · have ⟨hA, hB⟩ := ih (m - 1) k hn1 (by omega)
              have hsplit := slice_card_split (n := n - 1) (m - 1) k
              rw [show n - 1 + 1 = n by omega] at hsplit
              rw [hsplit, hA, hB]
              have heq_z : n - (m - 1) = n + 1 - m := by omega
              rw [heq_z, ← add_mul]
              by_cases hpos : 1 ≤ n + 1 - m - k
              · congr 1
                have hpas := Nat.choose_succ_succ (m - 1) (n + 1 - m - k - 1)
                simp only [Nat.succ_eq_add_one] at hpas
                rw [show m - 1 + 1 = m by omega, show n + 1 - m - k - 1 + 1 = n + 1 - m - k by omega] at hpas
                linarith
              · have hlt : n + 1 - m - 1 < k := by omega
                simp [Nat.choose_eq_zero_of_lt hlt]
            · have hmeq : m = n := by omega
              rw [hmeq]
              have hcard_eq : (k00Slice n (n - 1) k).card =
                  if k = 0 then n else 0 := by
                have ⟨hA, hB⟩ := ih (n - 1) k hn1 (by omega)
                have hsplit := slice_card_split (n := n - 1) (n - 1) k
                rw [show n - 1 + 1 = n by omega] at hsplit
                rw [hsplit, hA, hB]
                have hz : n - (n - 1) = 1 := by omega
                rw [hz]
                by_cases hk0 : k = 0
                · subst hk0; simp; omega
                · simp [hk0, Nat.choose_eq_zero_of_lt (show 0 < k by omega)]
              rw [hcard_eq]
              by_cases hk0 : k = 0
              · subst hk0; simp [show n + 1 - n = 1 by omega]
              · simp [hk0, show n + 1 - n - 1 = 0 by omega, Nat.choose_eq_zero_of_lt (show 0 < k by omega)]
        · rw [sliceEnd_false_card hn1]
          by_cases hmn : m < n
          · have ⟨hA, _⟩ := ih m k hn1 hmn
            rw [hA]
            by_cases hk0 : k = 0
            · subst hk0; simp only [↓reduceIte, add_zero, Nat.choose_zero_right, mul_one]
              rw [show n + 1 - m - 0 - 1 = n - m by omega, show n - m - 0 = n - m by omega]
            · simp only [hk0, ↓reduceIte]
              have ⟨_, hB⟩ := ih m (k - 1) hn1 hmn
              rw [hB]
              by_cases hklt : k < n - m
              · have he1 : n + 1 - m - k - 1 = n - m - k := by omega
                have he2 : n - m - (k - 1) - 1 = n - m - k := by omega
                rw [he1, he2, ← mul_add]
                congr 1
                have hpas := Nat.choose_succ_succ (n - m - 1) (k - 1)
                simp only [Nat.succ_eq_add_one] at hpas
                rw [show n - m - 1 + 1 = n - m by omega, show k - 1 + 1 = k by omega] at hpas
                rw [show n + 1 - m - 1 = n - m by omega]
                linarith
              · by_cases hkeq : k = n - m
                · subst hkeq
                  have h1 : n - m - 1 < n - m := by omega
                  have h2 : n + 1 - m - (n - m) - 1 = 0 := by omega
                  have h3 : n - m - (n - m - 1) - 1 = 0 := by omega
                  have h4 : n + 1 - m - 1 = n - m := by omega
                  rw [h2, h3, h4, Nat.choose_eq_zero_of_lt h1, Nat.choose_zero_right, Nat.choose_self,
                    Nat.choose_self]; simp
                · have h1 : n - m - 1 < k := by omega
                  have h2 : n - m - 1 < k - 1 := by omega
                  have h3 : n + 1 - m - 1 < k := by omega
                  rw [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2, Nat.choose_eq_zero_of_lt h3]
                  simp
          · have hmeq : m = n := by omega
            rw [hmeq]
            have hA0 : (sliceEnd n n k true).card = if k = 0 then 1 else 0 := by
              unfold sliceEnd; simp only [hn1, ↓reduceDIte]
              by_cases hk0 : k = 0
              · subst hk0
                have hsing : (k00Slice n n 0).filter (fun w => w ⟨n - 1, by omega⟩ = true) = {fun _ => true} := by
                  ext w; simp only [Finset.mem_filter, k00Slice, Finset.mem_univ, true_and, Finset.mem_singleton]
                  constructor
                  · rintro ⟨⟨hones, _⟩, _⟩
                    funext i
                    by_contra hne
                    have hf : w i = false := Bool.eq_false_iff.mpr hne
                    have hle : finOnes n w ≤ n - 1 := by
                      change (Finset.filter (fun j => extWord n w j = true) (Finset.range n)).card ≤ n - 1
                      have hsum_eq : ((Finset.range n).filter (fun j => extWord n w j = true)).card =
                          ∑ j ∈ Finset.range n, (if extWord n w j then 1 else 0) := by
                        simp [Finset.sum_boole]
                      rw [hsum_eq]
                      have hlt : ∑ j ∈ Finset.range n, (if extWord n w j then 1 else 0) <
                          ∑ _j ∈ Finset.range n, 1 := by
                        refine Finset.sum_lt_sum (fun j _ => by cases extWord n w j <;> simp) ?_
                        exact ⟨i.val, Finset.mem_range.mpr i.isLt, by simp [extWord, i.isLt, hf]⟩
                      simp at hlt; omega
                    omega
                  · intro hw; subst hw; refine ⟨⟨?_, ?_⟩, rfl⟩
                    · unfold finOnes
                      have : ∀ r ≤ n, onesTotal r (extWord n (fun _ => true)) = r := fun r hr => by
                        induction r with
                        | zero => rfl
                        | succ j ih => rw [onesTotal_succ, ih (by omega), show extWord n (fun _ => true) j = true by simp [extWord, show j < n by omega]]; simp
                      exact this n le_rfl
                    · unfold countZeroZero; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                      intro i hi; have hil : i + 1 < n := by have := Finset.mem_range.mp hi; omega
                      simp [hil]
                rw [hsing, Finset.card_singleton]; simp
              · simp only [hk0, ↓reduceIte]
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro w hw _
                have ⟨hones, hzz⟩ := (Finset.mem_filter.mp hw).2
                have hall : ∀ i : Fin n, w i = true := fun i => by
                  by_contra hne
                  have hf : w i = false := Bool.eq_false_iff.mpr hne
                  have hlt : finOnes n w < n := by
                    change (Finset.filter (fun j => extWord n w j = true) (Finset.range n)).card < n
                    rw [show ((Finset.range n).filter (fun j => extWord n w j = true)).card =
                        ∑ j ∈ Finset.range n, (if extWord n w j then 1 else 0) by simp [Finset.sum_boole]]
                    have hl : ∑ j ∈ Finset.range n, (if extWord n w j then 1 else 0) <
                        ∑ _j ∈ Finset.range n, 1 := by
                      refine Finset.sum_lt_sum (fun j _ => by cases extWord n w j <;> simp) ?_
                      exact ⟨i.val, Finset.mem_range.mpr i.isLt, by simp [extWord, i.isLt, hf]⟩
                    exact hl.trans_eq (by simp)
                  omega
                have hz0 : countZeroZero n w = 0 := by
                  unfold countZeroZero; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                  intro i hi; have hil : i + 1 < n := by have := Finset.mem_range.mp hi; omega
                  simp [hil, hall]
                omega
            have hB0 : ∀ k', (sliceEnd n n k' false).card = 0 := fun k' => by
              unfold sliceEnd; simp only [hn1, ↓reduceDIte]
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro w hw hlast
              have hones := (Finset.mem_filter.mp hw).2.1
              have hlt : finOnes n w < n := by
                change (Finset.filter (fun j => extWord n w j = true) (Finset.range n)).card < n
                rw [show ((Finset.range n).filter (fun j => extWord n w j = true)).card =
                    ∑ j ∈ Finset.range n, (if extWord n w j then 1 else 0) by simp [Finset.sum_boole]]
                have hl : ∑ j ∈ Finset.range n, (if extWord n w j then 1 else 0) <
                    ∑ _j ∈ Finset.range n, 1 := by
                  refine Finset.sum_lt_sum (fun j _ => by cases extWord n w j <;> simp) ?_
                  exact ⟨n - 1, Finset.mem_range.mpr (by omega), by simp [extWord, show n - 1 < n by omega, hlast]⟩
                exact hl.trans_eq (by simp)
              omega
            rw [hA0, show (if k = 0 then 0 else (sliceEnd n n (k - 1) false).card) = 0 by
              by_cases hk0 : k = 0 <;> simp [hk0, hB0]]
            by_cases hk0 : k = 0
            · subst hk0; simp [show n + 1 - n - 1 = 0 by omega]
            · simp [hk0, show n + 1 - n - 1 = 0 by omega, Nat.choose_eq_zero_of_lt (show 0 < k by omega)]

/-- **Exact Stars-and-Bars Bijection (`#616` Theorem A):**
For all `L, m, k` with `m < L`, the number of length-`L` binary words with `m` ones and `k`
adjacent `00` pairs equals `Nat.choose (m + 1) (L - m - k) * Nat.choose (L - m - 1) k`. -/
theorem exact_k00_slice_card_eq_choose_mul (L m k : ℕ) (hm : m < L) :
    (k00Slice L m k).card = Nat.choose (m + 1) (L - m - k) * Nat.choose (L - m - 1) k := by
  have hL : 1 ≤ L := by omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  rw [slice_card_split m k]
  have ⟨hA, hB⟩ := sliceEnd_true_and_false_closed_form (n + 1) m k hL hm
  rw [hA, hB, ← add_mul]
  by_cases hpos : 1 ≤ n + 1 - m - k
  · congr 1
    have hpas := Nat.choose_succ_succ m (n + 1 - m - k - 1)
    simp only [Nat.succ_eq_add_one] at hpas
    rw [show n + 1 - m - k - 1 + 1 = n + 1 - m - k by omega] at hpas
    linarith
  · have hlt : n + 1 - m - 1 < k := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]

/-! ## 3. Universal Two-Variable Bound & Bounded / Linear Regime Upper Bounds -/

/-- Universal two-variable generating-function bound on `k00Slice L m k`. -/
lemma k00_slice_card_le_two_var_rat {L m k : ℕ} (hm : m < L) (hk : k ≤ L - m - 1)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ((k00Slice L m k).card : ℝ) ≤
      (1 + x) ^ (m + 1) * (1 + y) ^ (L - m - 1) / (x ^ (L - m - k) * y ^ k) := by
  rw [exact_k00_slice_card_eq_choose_mul L m k hm]
  push_cast
  have h1 : x ^ (L - m - k) * (Nat.choose (m + 1) (L - m - k) : ℝ) ≤ (1 + x) ^ (m + 1) := by
    by_cases hle : L - m - k ≤ m + 1
    · have hexp : (x + 1) ^ (m + 1) =
          ∑ r ∈ Finset.range (m + 2), x ^ r * (1 : ℝ) ^ (m + 1 - r) * (Nat.choose (m + 1) r : ℝ) :=
        add_pow x 1 (m + 1)
      have hterm := Finset.single_le_sum
        (f := fun r => x ^ r * (1 : ℝ) ^ (m + 1 - r) * (Nat.choose (m + 1) r : ℝ))
        (fun r _ => by positivity) (Finset.mem_range.mpr (by omega : L - m - k < m + 2))
      rw [show x + 1 = 1 + x by ring] at hexp
      simpa [one_pow, mul_one] using hterm.trans_eq hexp.symm
    · rw [Nat.choose_eq_zero_of_lt (by omega : m + 1 < L - m - k)]; simp; positivity
  have h2 : y ^ k * (Nat.choose (L - m - 1) k : ℝ) ≤ (1 + y) ^ (L - m - 1) := by
    have hexp : (y + 1) ^ (L - m - 1) =
        ∑ r ∈ Finset.range (L - m), y ^ r * (1 : ℝ) ^ (L - m - 1 - r) * (Nat.choose (L - m - 1) r : ℝ) := by
      have h := add_pow y 1 (L - m - 1)
      rwa [show L - m - 1 + 1 = L - m by omega] at h
    have hterm := Finset.single_le_sum
      (f := fun r => y ^ r * (1 : ℝ) ^ (L - m - 1 - r) * (Nat.choose (L - m - 1) r : ℝ))
      (fun r _ => by positivity) (Finset.mem_range.mpr (by omega : k < L - m))
    rw [show y + 1 = 1 + y by ring] at hexp
    simpa [one_pow, mul_one] using hterm.trans_eq hexp.symm
  have hprod : (x ^ (L - m - k) * y ^ k) *
      ((Nat.choose (m + 1) (L - m - k) : ℝ) * (Nat.choose (L - m - 1) k : ℝ)) ≤
      (1 + x) ^ (m + 1) * (1 + y) ^ (L - m - 1) := by
    have heq : (x ^ (L - m - k) * y ^ k) *
        ((Nat.choose (m + 1) (L - m - k) : ℝ) * (Nat.choose (L - m - 1) k : ℝ)) =
        (x ^ (L - m - k) * (Nat.choose (m + 1) (L - m - k) : ℝ)) *
        (y ^ k * (Nat.choose (L - m - 1) k : ℝ)) := by ring
    rw [heq]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  exact (le_div_iff₀' (by positivity)).mpr hprod

/-- Elementary binomial upper bound `Nat.choose n k ≤ (n + 1) ^ k`. -/
lemma choose_le_pow (n k : ℕ) : Nat.choose n k ≤ (n + 1) ^ k := by
  induction k generalizing n with
  | zero => simp
  | succ r ih =>
      have hmul : (r + 1) * Nat.choose n (r + 1) = n * Nat.choose (n - 1) r := by
        cases n with
        | zero => simp
        | succ m =>
            simpa [Nat.succ_sub_one, mul_comm] using (Nat.add_one_mul_choose_eq m r).symm
      have hle : Nat.choose n (r + 1) ≤ n * Nat.choose (n - 1) r := by
        rw [← hmul]
        exact Nat.le_mul_of_pos_left _ (by omega)
      have h1 : Nat.choose (n - 1) r ≤ (n + 1) ^ r :=
        (ih (n - 1)).trans (Nat.pow_le_pow_left (by omega) r)
      calc Nat.choose n (r + 1)
          ≤ n * (n + 1) ^ r := hle.trans (Nat.mul_le_mul_left n h1)
        _ ≤ (n + 1) * (n + 1) ^ r := Nat.mul_le_mul_right _ (by omega)
        _ = (n + 1) ^ (r + 1) := by rw [pow_succ']

/-- Single-slice bound in the linear band `100 * m ≤ 65 * L + 100` for fixed `k ≤ K`. -/
lemma k00_slice_band_exp_bound {L m k K : ℕ} (hm : m < L) (hk : k ≤ K)
    (hslope : 100 * m ≤ 65 * L + 100) :
    ((k00Slice L m k).card : ℝ) ≤
      9 * (7 / 5 : ℝ) ^ K * ((L + 1 : ℝ) ^ K) * (1575 / 1000 : ℝ) ^ L := by
  have h1 : ((k00Slice L m k).card : ℝ) ≤
      ((12 / 5 : ℝ) ^ (m + 1) / (7 / 5 : ℝ) ^ (L - m - k)) * (Nat.choose (L - m - 1) k : ℝ) := by
    rw [exact_k00_slice_card_eq_choose_mul L m k hm]; push_cast
    have hbin : (7 / 5 : ℝ) ^ (L - m - k) * (Nat.choose (m + 1) (L - m - k) : ℝ) ≤ (12 / 5 : ℝ) ^ (m + 1) := by
      by_cases hle : L - m - k ≤ m + 1
      · have hexp : ((7 / 5 : ℝ) + 1) ^ (m + 1) =
            ∑ r ∈ Finset.range (m + 2), (7 / 5 : ℝ) ^ r * (1 : ℝ) ^ (m + 1 - r) * (Nat.choose (m + 1) r : ℝ) :=
          add_pow (7 / 5 : ℝ) 1 (m + 1)
        have hterm := Finset.single_le_sum
          (f := fun r => (7 / 5 : ℝ) ^ r * (1 : ℝ) ^ (m + 1 - r) * (Nat.choose (m + 1) r : ℝ))
          (fun r _ => by positivity) (Finset.mem_range.mpr (by omega : L - m - k < m + 2))
        rw [show (7 / 5 : ℝ) + 1 = 12 / 5 by norm_num] at hexp
        simpa [one_pow, mul_one] using hterm.trans_eq hexp.symm
      · rw [Nat.choose_eq_zero_of_lt (by omega : m + 1 < L - m - k)]; simp; positivity
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀' (by positivity)).mpr hbin) (by positivity)
  have hpow_k : (12 / 5 : ℝ) ^ (m + 1) / (7 / 5 : ℝ) ^ (L - m - k) ≤
      (7 / 5 : ℝ) ^ K * ((12 / 5 : ℝ) ^ (m + 1) / (7 / 5 : ℝ) ^ (L - m)) := by
    have hdiv : (7 / 5 : ℝ) ^ (L - m) ≤ (7 / 5 : ℝ) ^ k * (7 / 5 : ℝ) ^ (L - m - k) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hfk : (7 / 5 : ℝ) ^ k ≤ (7 / 5 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hk
    have h1' : (1 : ℝ) / (7 / 5 : ℝ) ^ (L - m - k) ≤ (7 / 5 : ℝ) ^ k / (7 / 5 : ℝ) ^ (L - m) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    calc (12 / 5 : ℝ) ^ (m + 1) / (7 / 5 : ℝ) ^ (L - m - k)
        = (12 / 5 : ℝ) ^ (m + 1) * (1 / (7 / 5 : ℝ) ^ (L - m - k)) := by ring
      _ ≤ (12 / 5 : ℝ) ^ (m + 1) * ((7 / 5 : ℝ) ^ k / (7 / 5 : ℝ) ^ (L - m)) :=
          mul_le_mul_of_nonneg_left h1' (by positivity)
      _ ≤ (12 / 5 : ℝ) ^ (m + 1) * ((7 / 5 : ℝ) ^ K / (7 / 5 : ℝ) ^ (L - m)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hfk (by positivity)) (by positivity)
      _ = (7 / 5 : ℝ) ^ K * ((12 / 5 : ℝ) ^ (m + 1) / (7 / 5 : ℝ) ^ (L - m)) := by ring
  have hbase : (12 / 5 : ℝ) ^ (m + 1) / (7 / 5 : ℝ) ^ (L - m) ≤ 9 * (1575 / 1000 : ℝ) ^ L := by
    have h100 : ((12 / 5 : ℝ) ^ (m + 1) / (7 / 5 : ℝ) ^ (L - m)) ^ 100 ≤
        (9 * (1575 / 1000 : ℝ) ^ L) ^ 100 := by
      have heq : (12 / 5 : ℝ) ^ (m + 1) / (7 / 5 : ℝ) ^ (L - m) =
          (12 / 5 : ℝ) * (84 / 25 : ℝ) ^ m / (7 / 5 : ℝ) ^ L := by
        have hsplit : (7 / 5 : ℝ) ^ L = (7 / 5 : ℝ) ^ m * (7 / 5 : ℝ) ^ (L - m) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [hsplit, pow_succ]
        have : (84 / 25 : ℝ) = (12 / 5 : ℝ) * (7 / 5 : ℝ) := by norm_num
        rw [this, mul_pow]
        field_simp
      rw [heq, div_pow, mul_pow, ← pow_mul, ← pow_mul]
      have hmono : (84 / 25 : ℝ) ^ (m * 100) ≤ (84 / 25 : ℝ) ^ (65 * L + 100) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hrat : (84 / 25 : ℝ) ^ 65 / (7 / 5 : ℝ) ^ 100 ≤ (1575 / 1000 : ℝ) ^ 100 := by norm_num
      have hconst : (12 / 5 : ℝ) ^ 100 * (84 / 25 : ℝ) ^ 100 ≤ (9 : ℝ) ^ 100 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) 100
      have hpow_l : ((84 / 25 : ℝ) ^ 65 / (7 / 5 : ℝ) ^ 100) ^ L ≤ ((1575 / 1000 : ℝ) ^ 100) ^ L :=
        pow_le_pow_left₀ (by positivity) hrat L
      calc (12 / 5 : ℝ) ^ 100 * (84 / 25 : ℝ) ^ (m * 100) / (7 / 5 : ℝ) ^ (L * 100)
          ≤ (12 / 5 : ℝ) ^ 100 * (84 / 25 : ℝ) ^ (65 * L + 100) / (7 / 5 : ℝ) ^ (L * 100) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmono (by positivity)) (by positivity)
        _ = ((12 / 5 : ℝ) ^ 100 * (84 / 25 : ℝ) ^ 100) * ((84 / 25 : ℝ) ^ 65 / (7 / 5 : ℝ) ^ 100) ^ L := by
            have hnum : (84 / 25 : ℝ) ^ (65 * L + 100) = (84 / 25 : ℝ) ^ 100 * ((84 / 25 : ℝ) ^ 65) ^ L := by
              rw [pow_add, pow_mul, mul_comm]
            have hden : (7 / 5 : ℝ) ^ (L * 100) = ((7 / 5 : ℝ) ^ 100) ^ L := by
              rw [mul_comm L 100, pow_mul]
            rw [hnum, hden, div_pow ((84 / 25 : ℝ) ^ 65) ((7 / 5 : ℝ) ^ 100) L]
            generalize (12 / 5 : ℝ) ^ 100 = c1, (84 / 25 : ℝ) ^ 100 = c2,
              ((84 / 25 : ℝ) ^ 65) ^ L = aL, ((7 / 5 : ℝ) ^ 100) ^ L = bL
            ring
        _ ≤ (9 : ℝ) ^ 100 * ((1575 / 1000 : ℝ) ^ 100) ^ L :=
            mul_le_mul hconst hpow_l (by positivity) (by positivity)
        _ = (9 * (1575 / 1000 : ℝ) ^ L) ^ 100 := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm L 100]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 100 ≠ 0)).mp h100
  have hch : (Nat.choose (L - m - 1) k : ℝ) ≤ (L + 1 : ℝ) ^ K := by
    have h1' := choose_le_pow (L - m - 1) k
    have h2' : (L - m - 1 + 1) ^ k ≤ (L + 1) ^ K :=
      (Nat.pow_le_pow_left (by omega) k).trans (Nat.pow_le_pow_right (by omega) hk)
    exact_mod_cast h1'.trans h2'
  calc ((k00Slice L m k).card : ℝ)
      ≤ ((12 / 5 : ℝ) ^ (m + 1) / (7 / 5 : ℝ) ^ (L - m - k)) * (Nat.choose (L - m - 1) k : ℝ) := h1
    _ ≤ ((7 / 5 : ℝ) ^ K * (9 * (1575 / 1000 : ℝ) ^ L)) * (L + 1 : ℝ) ^ K :=
        mul_le_mul (hpow_k.trans (mul_le_mul_of_nonneg_left hbase (by positivity))) hch (by positivity) (by positivity)
    _ = 9 * (7 / 5 : ℝ) ^ K * ((L + 1 : ℝ) ^ K) * (1575 / 1000 : ℝ) ^ L := by ring

/-- Single-slice bound on the boundary `m = ballotMinM L` for linear `95 * k ≤ L`
using `(x, y) = (13 / 10, 3 / 100)`. -/
lemma k00_slice_linear_boundary_exp_bound {L m k : ℕ} (hm : m < L)
    (hm_slope : 19 * m ≤ 12 * L + 19) (hk_lin : 95 * k ≤ L) :
    ((k00Slice L m k).card : ℝ) ≤ 7 * (1616 / 1000 : ℝ) ^ L := by
  by_cases hk_le : k ≤ L - m - 1
  · have h2v := k00_slice_card_le_two_var_rat hm hk_le
      (x := (13 / 10 : ℝ)) (y := (3 / 100 : ℝ)) (by norm_num) (by norm_num)
    have hpow95 :
        ((1 + (13 / 10 : ℝ)) ^ (m + 1) * (1 + (3 / 100 : ℝ)) ^ (L - m - 1) /
          ((13 / 10 : ℝ) ^ (L - m - k) * (3 / 100 : ℝ) ^ k)) ^ 95 ≤
        (7 * (1616 / 1000 : ℝ) ^ L) ^ 95 := by
      have heq :
          (1 + (13 / 10 : ℝ)) ^ (m + 1) * (1 + (3 / 100 : ℝ)) ^ (L - m - 1) /
            ((13 / 10 : ℝ) ^ (L - m - k) * (3 / 100 : ℝ) ^ k) =
          (230 / 103 : ℝ) * (299 / 103 : ℝ) ^ m * (130 / 3 : ℝ) ^ k * (103 / 130 : ℝ) ^ L := by
        have hLm : L - m = (L - m - 1) + 1 := by omega
        have h13_1 : (13 / 10 : ℝ) ^ L = (13 / 10 : ℝ) ^ m * (13 / 10 : ℝ) ^ k * (13 / 10 : ℝ) ^ (L - m - k) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have h103 : (103 / 100 : ℝ) ^ L = (103 / 100 : ℝ) ^ m * (103 / 100 : ℝ) ^ (L - m - 1) * (103 / 100 : ℝ) := by
          rw [← pow_add, ← pow_succ]; congr 1; omega
        have h23 : (23 / 10 : ℝ) ^ (m + 1) = (23 / 10 : ℝ) * (23 / 10 : ℝ) ^ m := by rw [pow_succ']
        have h103_rw : (1 + (3 / 100 : ℝ)) = (103 / 100 : ℝ) := by norm_num
        have h23_rw : (1 + (13 / 10 : ℝ)) = (23 / 10 : ℝ) := by norm_num
        have h299_rw : (299 / 103 : ℝ) = (23 / 10 : ℝ) * (13 / 10 : ℝ) / (103 / 100 : ℝ) := by norm_num
        have h130_rw : (130 / 3 : ℝ) = (13 / 10 : ℝ) / (3 / 100 : ℝ) := by norm_num
        have h103_130 : (103 / 130 : ℝ) = (103 / 100 : ℝ) / (13 / 10 : ℝ) := by norm_num
        have h230 : (230 / 103 : ℝ) = (23 / 10 : ℝ) / (103 / 100 : ℝ) := by norm_num
        rw [h103_rw, h23_rw, h23, h299_rw, h130_rw, h103_130, h230,
          div_pow ((23 / 10 : ℝ) * (13 / 10 : ℝ)) (103 / 100 : ℝ) m,
          mul_pow (23 / 10 : ℝ) (13 / 10 : ℝ) m,
          div_pow (13 / 10 : ℝ) (3 / 100 : ℝ) k,
          div_pow (103 / 100 : ℝ) (13 / 10 : ℝ) L,
          h13_1, h103]
        field_simp
      rw [heq, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      have hm_mono : (299 / 103 : ℝ) ^ (m * 95) ≤ (299 / 103 : ℝ) ^ (60 * L + 95) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hk_mono : (130 / 3 : ℝ) ^ (k * 95) ≤ (130 / 3 : ℝ) ^ L :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hrat : (299 / 103 : ℝ) ^ 60 * (130 / 3 : ℝ) * (103 / 130 : ℝ) ^ 95 ≤ (1616 / 1000 : ℝ) ^ 95 := by
        norm_num
      have hconst : (230 / 103 : ℝ) ^ 95 * (299 / 103 : ℝ) ^ 95 ≤ (7 : ℝ) ^ 95 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) 95
      calc (230 / 103 : ℝ) ^ 95 * (299 / 103 : ℝ) ^ (m * 95) * (130 / 3 : ℝ) ^ (k * 95) * (103 / 130 : ℝ) ^ (L * 95)
          ≤ (230 / 103 : ℝ) ^ 95 * (299 / 103 : ℝ) ^ (60 * L + 95) * (130 / 3 : ℝ) ^ L * (103 / 130 : ℝ) ^ (L * 95) := by
            have h1' := mul_le_mul_of_nonneg_left hm_mono (by positivity : (0 : ℝ) ≤ (230 / 103 : ℝ) ^ 95)
            have h2' := mul_le_mul h1' hk_mono (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right h2' (by positivity)
        _ = ((230 / 103 : ℝ) ^ 95 * (299 / 103 : ℝ) ^ 95) *
              ((299 / 103 : ℝ) ^ 60 * (130 / 3 : ℝ) * (103 / 130 : ℝ) ^ 95) ^ L := by
            rw [pow_add, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm L 95]; ring
        _ ≤ (7 : ℝ) ^ 95 * ((1616 / 1000 : ℝ) ^ 95) ^ L :=
            mul_le_mul hconst (pow_le_pow_left₀ (by positivity) hrat L) (by positivity) (by positivity)
        _ = (7 * (1616 / 1000 : ℝ) ^ L) ^ 95 := by
            rw [mul_pow, ← pow_mul (1616 / 1000 : ℝ) 95 L, mul_comm 95 L, pow_mul]
    exact h2v.trans ((pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 95 ≠ 0)).mp hpow95)
  · rw [exact_k00_slice_card_eq_choose_mul L m k hm, Nat.choose_eq_zero_of_lt (by omega : L - m - 1 < k)]
    simp; positivity

end

end CollatzAnalytic.BoundedZeroZeroStarsAndBarsBase

/- APAF Bioinformatics | BoundedZeroZeroStarsAndBarsBase.lean | Approved | 2026-12-22 -/
