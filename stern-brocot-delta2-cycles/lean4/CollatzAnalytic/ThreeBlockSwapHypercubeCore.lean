/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import CollatzAnalytic.BilinearCarryConvolutionEnergy
import CollatzAnalytic.ValuationShellCore
import CollatzAnalytic.PrependingCellTransportCore
import CollatzAnalytic.SwapHypercubeCore

/-!
# Supporting Core: `Novel N16` `3`-Block Ballot-Preserving Swap Partition (`Track 28A`)

Partitions `ballotWords L` into disjoint `3`-block fibers under `{100, 010, 001}` and
`{110, 101, 011}` swaps:
1. `tripleOnesBefore`, `isActiveTripleB`, `canonWord3`, `fiberFinset3`, `canonBallotWords3`.
2. `ballotWords_eq_biUnion_canon3`, `fiberFinset3_disjoint_of_ne`: exact disjoint partition.
3. `three_block_lift_shifts_mod_two_pow`: exact additive `ZMod (2 ^ L)` shifts `{0, -1, -3}`
   and `{0, -2, -5}` inside active triples.
4. `cellTV_convex_combo`: non-Fourier `cellTV` convexity under finite mixtures.
-/

namespace CollatzAnalytic.ThreeBlockSwapHypercubeCore

open scoped BigOperators
open Real
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCore

private instance instNeZeroTwoPowTBSH (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-- Ones strictly before `3 * r` in word `w` of length `L`. -/
def tripleOnesBefore (L : ℕ) (w : Fin L → Bool) (r : ℕ) : ℕ :=
  onesTotal (3 * r) (extendWord L w)

/-- Checks whether `3`-block `r` in `w` admits a ballot-preserving `3`-permutation
(weight-`1` when `3^a > 2^(3r+2)`, or weight-`2` when `3^a > 2^(3r+1)`). -/
def isActiveTripleB (L : ℕ) (w : Fin L → Bool) (r : ℕ) : Bool :=
  if h3 : 3 * r + 2 < L then
    let b0 := if w ⟨3 * r, by omega⟩ then 1 else 0
    let b1 := if w ⟨3 * r + 1, by omega⟩ then 1 else 0
    let b2 := if w ⟨3 * r + 2, by omega⟩ then 1 else 0
    let s := b0 + b1 + b2
    let a := tripleOnesBefore L w r
    ((s == 1) && decide (2 ^ (3 * r + 2) < 3 ^ a)) ||
    ((s == 2) && decide (2 ^ (3 * r + 1) < 3 ^ a))
  else false

/-- Canonical representative for `3`-block `r`: pushes `1`s to the front (`100` or `110`) on active blocks. -/
def canonWord3 (L : ℕ) (w : Fin L → Bool) : Fin L → Bool := fun i =>
  let r := i.1 / 3
  if isActiveTripleB L w r then
    if h3 : 3 * r + 2 < L then
      let b0 := if w ⟨3 * r, by omega⟩ then 1 else 0
      let b1 := if w ⟨3 * r + 1, by omega⟩ then 1 else 0
      let b2 := if w ⟨3 * r + 2, by omega⟩ then 1 else 0
      decide (i.1 % 3 < b0 + b1 + b2)
    else w i
  else w i

lemma onesTotal_extendWord_congr {L₁ L₂ m : ℕ} (w₁ : Fin L₁ → Bool) (w₂ : Fin L₂ → Bool)
    (hm₁ : m ≤ L₁) (hm₂ : m ≤ L₂)
    (heq : ∀ j (hj : j < m), w₁ ⟨j, lt_of_lt_of_le hj hm₁⟩ = w₂ ⟨j, lt_of_lt_of_le hj hm₂⟩) :
    onesTotal m (extendWord L₁ w₁) = onesTotal m (extendWord L₂ w₂) := by
  unfold onesTotal; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor <;> rintro ⟨hj, hb⟩ <;> refine ⟨hj, ?_⟩ <;>
    have hj1 : j < L₁ := lt_of_lt_of_le hj hm₁ <;>
    have hj2 : j < L₂ := lt_of_lt_of_le hj hm₂
  · simpa [extendWord, hj1, hj2, heq j hj] using hb
  · simpa [extendWord, hj1, hj2, heq j hj] using hb

lemma canonWord3_sum3 {L : ℕ} (w : Fin L → Bool) {r : ℕ} (h3 : 3 * r + 2 < L) :
    (if canonWord3 L w ⟨3 * r, by omega⟩ then 1 else 0) +
      (if canonWord3 L w ⟨3 * r + 1, by omega⟩ then 1 else 0) +
      (if canonWord3 L w ⟨3 * r + 2, by omega⟩ then 1 else 0) =
    (if w ⟨3 * r, by omega⟩ then 1 else 0) +
      (if w ⟨3 * r + 1, by omega⟩ then 1 else 0) +
      (if w ⟨3 * r + 2, by omega⟩ then 1 else 0) := by
  by_cases hact : isActiveTripleB L w r = true
  · simp only [canonWord3, show (3 * r) / 3 = r by omega,
      show (3 * r + 1) / 3 = r by omega, show (3 * r + 2) / 3 = r by omega,
      show (3 * r) % 3 = 0 by omega, show (3 * r + 1) % 3 = 1 by omega,
      show (3 * r + 2) % 3 = 2 by omega, hact, ↓reduceIte, h3, ↓reduceDIte]
    cases w ⟨3 * r, by omega⟩ <;> cases w ⟨3 * r + 1, by omega⟩ <;> cases w ⟨3 * r + 2, by omega⟩ <;> decide
  · have hactf : isActiveTripleB L w r = false := Bool.eq_false_iff.mpr hact
    simp [canonWord3, show (3 * r) / 3 = r by omega,
      show (3 * r + 1) / 3 = r by omega, show (3 * r + 2) / 3 = r by omega, hactf]

lemma tripleOnesBefore_canonWord3 {L : ℕ} (w : Fin L → Bool) (r : ℕ) :
    tripleOnesBefore L (canonWord3 L w) r = tripleOnesBefore L w r := by
  have hprefix : ∀ k : ℕ, 3 * k ≤ L →
      onesTotal (3 * k) (extendWord L (canonWord3 L w)) = onesTotal (3 * k) (extendWord L w) := by
    intro k hk
    induction k with
    | zero => simp [onesTotal]
    | succ m ih =>
      have hmL : 3 * m ≤ L := by omega
      have ihm := ih hmL
      have hblk : ∀ (f : ℕ → Bool),
          onesTotal (3 * (m + 1)) f = onesTotal (3 * m) f +
            ((if f (3 * m) then 1 else 0) + (if f (3 * m + 1) then 1 else 0) + (if f (3 * m + 2) then 1 else 0)) := by
        intro f
        rw [show 3 * (m + 1) = (3 * m + 2) + 1 by omega, onesTotal_succ, onesTotal_succ, onesTotal_succ]
        by_cases h0 : f (3 * m) = true <;> by_cases h1 : f (3 * m + 1) = true <;> by_cases h2 : f (3 * m + 2) = true <;>
          simp [h0, h1, h2, Nat.add_assoc]
      rw [hblk, hblk, ihm]
      have hlt : 3 * m + 2 < L := by omega
      have hc0 : extendWord L (canonWord3 L w) (3 * m) = canonWord3 L w ⟨3 * m, by omega⟩ := by
        simp [extendWord, show 3 * m < L by omega]
      have hc1 : extendWord L (canonWord3 L w) (3 * m + 1) = canonWord3 L w ⟨3 * m + 1, by omega⟩ := by
        simp [extendWord, show 3 * m + 1 < L by omega]
      have hc2 : extendWord L (canonWord3 L w) (3 * m + 2) = canonWord3 L w ⟨3 * m + 2, by omega⟩ := by
        simp [extendWord, hlt]
      have hw0 : extendWord L w (3 * m) = w ⟨3 * m, by omega⟩ := by
        simp [extendWord, show 3 * m < L by omega]
      have hw1 : extendWord L w (3 * m + 1) = w ⟨3 * m + 1, by omega⟩ := by
        simp [extendWord, show 3 * m + 1 < L by omega]
      have hw2 : extendWord L w (3 * m + 2) = w ⟨3 * m + 2, by omega⟩ := by
        simp [extendWord, hlt]
      rw [hc0, hc1, hc2, hw0, hw1, hw2, canonWord3_sum3 w hlt]
  by_cases hrL : 3 * r ≤ L
  · exact hprefix r hrL
  · unfold tripleOnesBefore
    have hsplit_all : ∀ f : ℕ → Bool,
        onesTotal (3 * r) f = onesTotal L f +
          ((Finset.Ico L (3 * r)).filter (fun i => f i = true)).card := by
      intro f; unfold onesTotal
      have hu : Finset.range (3 * r) = Finset.range L ∪ Finset.Ico L (3 * r) := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range L) (Finset.Ico L (3 * r)) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2; simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega
      rw [hu, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    have hc_zero : ∀ w' : Fin L → Bool,
        ((Finset.Ico L (3 * r)).filter (fun i => extendWord L w' i = true)).card = 0 := by
      intro w'; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi; simp [extendWord, show ¬(i < L) by rw [Finset.mem_Ico] at hi; omega]
    change onesTotal (3 * r) (extendWord L (canonWord3 L w)) = onesTotal (3 * r) (extendWord L w)
    rw [hsplit_all, hsplit_all, hc_zero, hc_zero, add_zero, add_zero]
    let k := L / 3
    have hkm : 3 * k ≤ L := by omega
    have hih := hprefix k hkm
    have hrem_eq : ∀ i, 3 * k ≤ i → (hi2 : i < L) → canonWord3 L w ⟨i, hi2⟩ = w ⟨i, hi2⟩ := by
      intro i hi1 hi2
      have hdivL : 3 * k ≤ L ∧ L < 3 * k + 3 := by dsimp [k]; omega
      have hir : i / 3 = k := Nat.div_eq_of_lt_le (by omega) (by omega)
      have hn3 : ¬ (3 * k + 2 < L) := by omega
      simp [canonWord3, hir, isActiveTripleB, hn3]
    have hfin : ∀ f : Fin L → Bool,
        onesTotal L (extendWord L f) = onesTotal (3 * k) (extendWord L f) +
          ((Finset.Ico (3 * k) L).filter (fun i => extendWord L f i = true)).card := by
      intro f; unfold onesTotal
      have hu : Finset.range L = Finset.range (3 * k) ∪ Finset.Ico (3 * k) L := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (3 * k)) (Finset.Ico (3 * k) L) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2; simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega
      rw [hu, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    rw [hfin, hfin, hih]
    congr 2; ext i; simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor <;> rintro ⟨⟨hi1, hi2⟩, hb⟩ <;> refine ⟨⟨hi1, hi2⟩, ?_⟩
    · simp only [extendWord, hi2, ↓reduceDIte] at hb ⊢; rwa [← hrem_eq i hi1 hi2]
    · simp only [extendWord, hi2, ↓reduceDIte] at hb ⊢; rwa [hrem_eq i hi1 hi2]

lemma isActiveTripleB_canonWord3 {L : ℕ} (w : Fin L → Bool) (r : ℕ) :
    isActiveTripleB L (canonWord3 L w) r = isActiveTripleB L w r := by
  by_cases h3 : 3 * r + 2 < L
  · simp only [isActiveTripleB, h3, ↓reduceDIte]
    rw [tripleOnesBefore_canonWord3, canonWord3_sum3 w h3]
  · simp [isActiveTripleB, h3]

private lemma canonWord3_apply_of_active {L : ℕ} (z : Fin L → Bool) (i : Fin L)
    (hact : isActiveTripleB L z (i.1 / 3) = true) (h3 : 3 * (i.1 / 3) + 2 < L) :
    canonWord3 L z i =
      decide (i.1 % 3 <
        (if z ⟨3 * (i.1 / 3), by omega⟩ then 1 else 0) +
        (if z ⟨3 * (i.1 / 3) + 1, by omega⟩ then 1 else 0) +
        (if z ⟨3 * (i.1 / 3) + 2, h3⟩ then 1 else 0)) := by
  simp only [canonWord3, hact, ↓reduceIte, h3, ↓reduceDIte]

lemma canonWord3_idem {L : ℕ} (w : Fin L → Bool) :
    canonWord3 L (canonWord3 L w) = canonWord3 L w := by
  ext i
  let r := i.1 / 3
  by_cases hact : isActiveTripleB L w r = true
  · by_cases h3 : 3 * r + 2 < L
    · have hact_c : isActiveTripleB L (canonWord3 L w) r = true := by rwa [isActiveTripleB_canonWord3]
      rw [canonWord3_apply_of_active (canonWord3 L w) i hact_c h3,
        canonWord3_apply_of_active w i hact h3, canonWord3_sum3 w h3]
    · have hact_c : isActiveTripleB L (canonWord3 L w) r = true := by rwa [isActiveTripleB_canonWord3]
      simp [canonWord3, show i.1 / 3 = r by rfl, hact, hact_c, h3]
  · have hactf : isActiveTripleB L w r = false := Bool.eq_false_iff.mpr hact
    have hactf_c : isActiveTripleB L (canonWord3 L w) r = false := by rwa [isActiveTripleB_canonWord3]
    simp [canonWord3, show i.1 / 3 = r by rfl, hactf, hactf_c]

/-- Active `3`-block set and canonical ballot words on `Fin L → Bool`. -/
def activeTripleSet (L : ℕ) (w : Fin L → Bool) : Finset (Fin (L / 3)) :=
  Finset.univ.filter (fun r => isActiveTripleB L w r.1 = true)

def fiberFinset3 (L : ℕ) (w₀ : Fin L → Bool) : Finset (Fin L → Bool) :=
  (ballotWords L).filter (fun w => canonWord3 L w = w₀)

def canonBallotWords3 (L : ℕ) : Finset (Fin L → Bool) :=
  (ballotWords L).filter (fun w₀ => canonWord3 L w₀ = w₀)

lemma ballotValidH_canonWord3 {L : ℕ} {w : Fin L → Bool} (hw : ballotValidH 1 1 L w) :
    ballotValidH 1 1 L (canonWord3 L w) := by
  intro t
  let k := (t.1 + 1) / 3
  by_cases hdiv : (t.1 + 1) % 3 = 0
  · have ht_eq : t.1 + 1 = 3 * k := by omega
    have hones : onesTotal (t.1 + 1) (extendWord L (canonWord3 L w)) = onesTotal (t.1 + 1) (extendWord L w) := by
      rw [ht_eq]; exact tripleOnesBefore_canonWord3 w k
    rw [hones]; exact hw t
  · have hones_base : onesTotal (3 * k) (extendWord L (canonWord3 L w)) = onesTotal (3 * k) (extendWord L w) :=
      tripleOnesBefore_canonWord3 w k
    by_cases hk_lt : 3 * k + 2 < L
    · let a := tripleOnesBefore L w k
      by_cases hact : isActiveTripleB L w k = true
      · unfold isActiveTripleB at hact
        simp only [hk_lt, ↓reduceDIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hact
        have hpos : onesTotal (t.1 + 1) (extendWord L (canonWord3 L w)) =
            a + min ((t.1 + 1) % 3)
              ((if w ⟨3 * k, by omega⟩ then 1 else 0) +
               (if w ⟨3 * k + 1, by omega⟩ then 1 else 0) +
               (if w ⟨3 * k + 2, by omega⟩ then 1 else 0)) := by
          rcases (by omega : (t.1 + 1) % 3 = 1 ∨ (t.1 + 1) % 3 = 2) with hrem1 | hrem2
          · have ht1 : t.1 + 1 = 3 * k + 1 := by omega
            rw [hrem1, ht1, onesTotal_succ, hones_base]
            have hext : extendWord L (canonWord3 L w) (3 * k) = canonWord3 L w ⟨3 * k, by omega⟩ := by
              simp [extendWord, show 3 * k < L by omega]
            rw [hext]
            have hact' : isActiveTripleB L w k = true := by unfold isActiveTripleB; simp [hk_lt, hact]
            simp only [canonWord3, show (3 * k) / 3 = k by omega, show (3 * k) % 3 = 0 by omega,
              hact', ↓reduceIte, hk_lt, ↓reduceDIte]
            cases w ⟨3 * k, by omega⟩ <;> cases w ⟨3 * k + 1, by omega⟩ <;> cases w ⟨3 * k + 2, by omega⟩ <;> simp [a, tripleOnesBefore]
          · have ht2 : t.1 + 1 = 3 * k + 2 := by omega
            rw [hrem2, ht2, onesTotal_succ, onesTotal_succ, hones_base]
            have hext0 : extendWord L (canonWord3 L w) (3 * k) = canonWord3 L w ⟨3 * k, by omega⟩ := by
              simp [extendWord, show 3 * k < L by omega]
            have hext1 : extendWord L (canonWord3 L w) (3 * k + 1) = canonWord3 L w ⟨3 * k + 1, by omega⟩ := by
              simp [extendWord, show 3 * k + 1 < L by omega]
            rw [hext0, hext1]
            have hact' : isActiveTripleB L w k = true := by unfold isActiveTripleB; simp [hk_lt, hact]
            simp only [canonWord3, show (3 * k) / 3 = k by omega, show (3 * k + 1) / 3 = k by omega,
              show (3 * k) % 3 = 0 by omega, show (3 * k + 1) % 3 = 1 by omega,
              hact', ↓reduceIte, hk_lt, ↓reduceDIte]
            cases w ⟨3 * k, by omega⟩ <;> cases w ⟨3 * k + 1, by omega⟩ <;> cases w ⟨3 * k + 2, by omega⟩ <;> simp [a, tripleOnesBefore]
        rw [hpos]
        simp only [Nat.mul_one]
        rcases hact with ⟨hs1, hpow2⟩ | ⟨hs2, hpow1⟩
        · rw [hs1]
          have hmin1 : min ((t.1 + 1) % 3) 1 = 1 := by
            rcases (by omega : (t.1 + 1) % 3 = 1 ∨ (t.1 + 1) % 3 = 2) with h | h <;> rw [h] <;> decide
          rw [hmin1]
          have ht_le : t.1 + 1 ≤ 3 * k + 2 := by omega
          calc 2 ^ (t.1 + 1) ≤ 2 ^ (3 * k + 2) := Nat.pow_le_pow_right (by decide) ht_le
            _ < 3 ^ a := hpow2
            _ ≤ 3 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        · rw [hs2]
          rcases (by omega : (t.1 + 1) % 3 = 1 ∨ (t.1 + 1) % 3 = 2) with hrem1 | hrem2
          · rw [hrem1, show min 1 2 = 1 by decide]
            have ht1 : t.1 + 1 = 3 * k + 1 := by omega
            rw [ht1]
            exact lt_trans hpow1 (Nat.pow_lt_pow_right (by decide : 1 < 3) (by omega))
          · rw [hrem2, show min 2 2 = 2 by decide]
            have ht2 : t.1 + 1 = 3 * k + 2 := by omega
            rw [ht2]
            have hpow3 : 2 ^ (3 * k + 1) < 3 ^ a := hpow1
            calc 2 ^ (3 * k + 2) = 2 * 2 ^ (3 * k + 1) := by rw [pow_succ, mul_comm]
              _ < 2 * 3 ^ a := by nlinarith
              _ ≤ 9 * 3 ^ a := by nlinarith [Nat.one_le_pow a 3 (by decide)]
              _ = 3 ^ (a + 2) := by rw [pow_add]; ring
      · have hactf : isActiveTripleB L w k = false := Bool.eq_false_iff.mpr hact
        have heq_t : onesTotal (t.1 + 1) (extendWord L (canonWord3 L w)) = onesTotal (t.1 + 1) (extendWord L w) := by
          have hblk : ∀ i, 3 * k ≤ i → i < 3 * k + 3 →
              extendWord L (canonWord3 L w) i = extendWord L w i := by
            intro i hi1 hi2
            have hiL : i < L := by omega
            simp only [extendWord, hiL, ↓reduceDIte, canonWord3, show i / 3 = k by omega, hactf, ↓reduceIte, Bool.false_eq_true]
          rcases (by omega : (t.1 + 1) % 3 = 1 ∨ (t.1 + 1) % 3 = 2) with hrem1 | hrem2
          · rw [show t.1 + 1 = 3 * k + 1 by omega, onesTotal_succ, onesTotal_succ, hones_base, hblk (3 * k) (le_refl _) (by omega)]
          · rw [show t.1 + 1 = 3 * k + 2 by omega, onesTotal_succ, onesTotal_succ, onesTotal_succ, onesTotal_succ,
              hones_base, hblk (3 * k) (le_refl _) (by omega), hblk (3 * k + 1) (by omega) (by omega)]
        rw [heq_t]; exact hw t
    · have hactf : isActiveTripleB L w k = false := by unfold isActiveTripleB; simp [hk_lt]
      have heq_t : onesTotal (t.1 + 1) (extendWord L (canonWord3 L w)) = onesTotal (t.1 + 1) (extendWord L w) := by
        have hblk : ∀ i, 3 * k ≤ i → i < t.1 + 1 →
            extendWord L (canonWord3 L w) i = extendWord L w i := by
          intro i hi1 hi2
          have hiL : i < L := by have h1 : t.1 < L := t.2; omega
          simp only [extendWord, hiL, ↓reduceDIte, canonWord3,
            show i / 3 = k by exact Nat.div_eq_of_lt_le (by omega) (by omega), hactf, ↓reduceIte, Bool.false_eq_true]
        rcases (by omega : (t.1 + 1) % 3 = 1 ∨ (t.1 + 1) % 3 = 2) with hrem1 | hrem2
        · rw [show t.1 + 1 = 3 * k + 1 by omega, onesTotal_succ, onesTotal_succ, hones_base,
            hblk (3 * k) (le_refl _) (by omega)]
        · rw [show t.1 + 1 = 3 * k + 2 by omega, onesTotal_succ, onesTotal_succ, onesTotal_succ, onesTotal_succ,
            hones_base, hblk (3 * k) (le_refl _) (by omega), hblk (3 * k + 1) (by omega) (by omega)]
      rw [heq_t]; exact hw t

theorem ballotWords_eq_biUnion_canon3 (L : ℕ) :
    ballotWords L = (canonBallotWords3 L).biUnion (fiberFinset3 L) := by
  ext w; simp only [Finset.mem_biUnion, canonBallotWords3, fiberFinset3, Finset.mem_filter, ballotWords,
    Finset.mem_univ, true_and]
  constructor
  · intro hw; exact ⟨canonWord3 L w, ⟨ballotValidH_canonWord3 hw, canonWord3_idem w⟩, hw, rfl⟩
  · rintro ⟨_, _, hw, _⟩; exact hw

lemma fiberFinset3_disjoint_of_ne {L : ℕ} {w₁ w₂ : Fin L → Bool} (hne : w₁ ≠ w₂) :
    Disjoint (fiberFinset3 L w₁) (fiberFinset3 L w₂) := by
  rw [Finset.disjoint_left]; intro w hw1 hw2
  simp only [fiberFinset3, Finset.mem_filter] at hw1 hw2
  exact hne (hw1.2.symm.trans hw2.2)

/-- Exact `wordLift` shift differences inside active weight-`1` `{100, 010, 001}` and weight-`2`
`{110, 101, 011}` blocks at coordinate `r` (`3r + 2 < L`). -/
theorem three_block_lift_shifts_mod_two_pow (L a r : ℕ) :
    let inv3 := inv3ZMod L
    let Δ₁ := ((2 : ZMod (2 ^ L)) ^ (3 * r)) * inv3 ^ (a + 1)
    let Δ₂ := ((2 : ZMod (2 ^ L)) ^ (3 * r)) * inv3 ^ (a + 2)
    ( (-((2 : ZMod (2 ^ L)) ^ (3 * r + 1) * inv3 ^ (a + 1)) -
        (-((2 : ZMod (2 ^ L)) ^ (3 * r) * inv3 ^ (a + 1)))) = -Δ₁ ∧
      (-((2 : ZMod (2 ^ L)) ^ (3 * r + 2) * inv3 ^ (a + 1)) -
        (-((2 : ZMod (2 ^ L)) ^ (3 * r) * inv3 ^ (a + 1)))) = -3 * Δ₁ ) ∧
    ( (-((2 : ZMod (2 ^ L)) ^ (3 * r) * inv3 ^ (a + 1) + (2 : ZMod (2 ^ L)) ^ (3 * r + 2) * inv3 ^ (a + 2)) -
        (-((2 : ZMod (2 ^ L)) ^ (3 * r) * inv3 ^ (a + 1) + (2 : ZMod (2 ^ L)) ^ (3 * r + 1) * inv3 ^ (a + 2)))) = -2 * Δ₂ ∧
      (-((2 : ZMod (2 ^ L)) ^ (3 * r + 1) * inv3 ^ (a + 1) + (2 : ZMod (2 ^ L)) ^ (3 * r + 2) * inv3 ^ (a + 2)) -
        (-((2 : ZMod (2 ^ L)) ^ (3 * r) * inv3 ^ (a + 1) + (2 : ZMod (2 ^ L)) ^ (3 * r + 1) * inv3 ^ (a + 2)))) = -5 * Δ₂ ) := by
  intro inv3 Δ₁ Δ₂
  have h3inv : (3 : ZMod (2 ^ L)) * inv3 = 1 := three_inv3_cancel L
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · dsimp [Δ₁]; rw [pow_succ]; ring
  · dsimp [Δ₁]; rw [pow_add]; ring
  · dsimp [Δ₂]; rw [show 3 * r + 2 = (3 * r + 1) + 1 by omega, pow_succ, pow_succ]; ring
  · dsimp [Δ₂]
    have hmul : inv3 ^ (a + 1) = 3 * inv3 ^ (a + 2) := by
      calc inv3 ^ (a + 1) = inv3 ^ (a + 1) * (3 * inv3) := by rw [h3inv, mul_one]
        _ = 3 * (inv3 ^ (a + 1) * inv3) := by ring
        _ = 3 * inv3 ^ (a + 2) := by rw [← pow_succ]
    calc -((2 : ZMod (2 ^ L)) ^ (3 * r + 1) * inv3 ^ (a + 1) + (2 : ZMod (2 ^ L)) ^ (3 * r + 2) * inv3 ^ (a + 2)) -
          -((2 : ZMod (2 ^ L)) ^ (3 * r) * inv3 ^ (a + 1) + (2 : ZMod (2 ^ L)) ^ (3 * r + 1) * inv3 ^ (a + 2))
        = -((2 : ZMod (2 ^ L)) ^ (3 * r) * inv3 ^ (a + 1)) -
            2 * ((2 : ZMod (2 ^ L)) ^ (3 * r) * inv3 ^ (a + 2)) := by
          rw [pow_add, pow_add]; ring
      _ = -((2 : ZMod (2 ^ L)) ^ (3 * r) * (3 * inv3 ^ (a + 2))) -
            2 * ((2 : ZMod (2 ^ L)) ^ (3 * r) * inv3 ^ (a + 2)) := by rw [hmul]
      _ = -5 * ((2 : ZMod (2 ^ L)) ^ (3 * r) * inv3 ^ (a + 2)) := by ring

/-- Convexity of `cellTV` under arbitrary finite convex mixtures. -/
theorem cellTV_convex_combo {ι : Type*} (I : Finset ι) (a L : ℕ) (p : ι → ℝ)
    (μ : ι → ZMod (2 ^ L) → ℝ) (w : ZMod (2 ^ L) → ℝ)
    (hp_nn : ∀ i ∈ I, 0 ≤ p i) (hp_sum : ∑ i ∈ I, p i = 1)
    (hw_eq : ∀ x, w x = ∑ i ∈ I, p i * μ i x) :
    cellTV a L w ≤ ∑ i ∈ I, p i * cellTV a L (μ i) := by
  unfold cellTV cellMass
  have hcell_mix : ∀ r : ℕ,
      (∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => realCell a L x = r), w x) - 1 / (3 ^ a : ℝ) =
        ∑ i ∈ I, p i *
          ((∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => realCell a L x = r), μ i x) - 1 / (3 ^ a : ℝ)) := by
    intro r
    have hsum_x : (∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => realCell a L x = r), w x) =
        ∑ i ∈ I, p i * ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => realCell a L x = r), μ i x := by
      simp_rw [hw_eq]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]
    have h1 : (1 / (3 ^ a : ℝ)) = ∑ i ∈ I, p i * (1 / (3 ^ a : ℝ)) := by
      rw [← Finset.sum_mul, hp_sum, one_mul]
    conv_lhs => rw [hsum_x, h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  calc (1 / 2 : ℝ) * ∑ r ∈ Finset.range (3 ^ a),
        |(∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => realCell a L x = r), w x) - 1 / (3 ^ a : ℝ)|
      ≤ (1 / 2 : ℝ) * ∑ r ∈ Finset.range (3 ^ a), ∑ i ∈ I, p i *
          |(∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => realCell a L x = r), μ i x) - 1 / (3 ^ a : ℝ)| := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by norm_num)
        rw [hcell_mix r]
        calc |∑ i ∈ I, p i * ((∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => realCell a L x = r), μ i x) - 1 / (3 ^ a : ℝ))|
            ≤ ∑ i ∈ I, |p i * ((∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => realCell a L x = r), μ i x) - 1 / (3 ^ a : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i ∈ I, p i * |(∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => realCell a L x = r), μ i x) - 1 / (3 ^ a : ℝ)| := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [abs_mul, abs_of_nonneg (hp_nn i hi)]
    _ = ∑ i ∈ I, p i * ((1 / 2 : ℝ) * ∑ r ∈ Finset.range (3 ^ a),
          |(∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => realCell a L x = r), μ i x) - 1 / (3 ^ a : ℝ)|) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]; ring

end CollatzAnalytic.ThreeBlockSwapHypercubeCore

-- APAF Bioinformatics | ThreeBlockSwapHypercubeCore.lean | Approved | 2026-12-10
