/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import CollatzAnalytic.TwoSwapCutRotation
import CollatzAnalytic.ValuationShellCore
import CollatzAnalytic.SharpEntropyCarryAndTilt
import CollatzAnalytic.BilinearCarryConvolutionEnergy
import CollatzAnalytic.LowPassFourierCore
import CollatzAnalytic.WassersteinIntervalCore

/-!
# Supporting Core: Disjoint `10 <-> 01` Swap-Hypercube Partition (`Track 27A-2`)

Isolates the disjoint `10 <-> 01` swap-hypercube partition of strict-ballot words `B_L`:
1. `mod3TV_convex_combo`: convexity of mod-3 total variation distance.
2. `pairOnesBefore`, `isActivePairB`, `activePairSet`: disjoint adjacent pairs `(2r, 2r+1)`
   with `3^{A_{2r}} > 2^{2r+1}` and `w_{2r} != w_{2r+1}`.
3. `applySubFlips`, `canonWord`, `canonBallotWords`, `fiberFinset`: non-recursive bit-swap map,
   strict-ballot preservation, and canonical hypercube representatives.
4. `swapDelta`, `wordLift_applySubFlips`: additive `ZMod (2^L)` hypercube lift formula via
   `adjacent_pair_flip_wordC_and_two_adic_lift_step`.
-/

namespace CollatzAnalytic.SwapHypercubeCore

open scoped BigOperators
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.SharpEntropyCarryAndTilt
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore

private instance instNeZeroTwoPowSHC (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. Mod-3 TV Convexity Helper -/

lemma mod3TV_convex_combo {L : ℕ} {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (μ : ι → ZMod (2 ^ L) → ℝ) (w : ZMod (2 ^ L) → ℝ)
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1)
    (hw_eq : ∀ x : ZMod (2 ^ L), w x = ∑ i ∈ s, p i * μ i x) :
    mod3TV L w ≤ ∑ i ∈ s, p i * mod3TV L (μ i) := by
  have hmass : ∀ r : ℕ, mod3Mass L w r - 1 / 3 =
      ∑ i ∈ s, p i * (mod3Mass L (μ i) r - 1 / 3) := by
    intro r
    unfold mod3Mass
    simp_rw [hw_eq, Finset.sum_comm (s := Finset.univ.filter (fun x : ZMod (2 ^ L) => x.val % 3 = r))
      (t := s)]
    simp_rw [← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
  have habs : ∀ r : ℕ, |mod3Mass L w r - 1 / 3| ≤
      ∑ i ∈ s, p i * |mod3Mass L (μ i) r - 1 / 3| := by
    intro r; rw [hmass r]
    calc |∑ i ∈ s, p i * (mod3Mass L (μ i) r - 1 / 3)|
        ≤ ∑ i ∈ s, |p i * (mod3Mass L (μ i) r - 1 / 3)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ s, p i * |mod3Mass L (μ i) r - 1 / 3| := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [abs_mul, abs_of_nonneg (hp_nn i hi)]
  unfold mod3TV
  calc (1 / 2 : ℝ) * ∑ r ∈ Finset.range 3, |mod3Mass L w r - 1 / 3|
      ≤ (1 / 2 : ℝ) * ∑ r ∈ Finset.range 3, ∑ i ∈ s, p i * |mod3Mass L (μ i) r - 1 / 3| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => habs r) (by norm_num)
    _ = (1 / 2 : ℝ) * ∑ i ∈ s, ∑ r ∈ Finset.range 3, p i * |mod3Mass L (μ i) r - 1 / 3| := by
        rw [Finset.sum_comm]
    _ = ∑ i ∈ s, p i * ((1 / 2 : ℝ) * ∑ r ∈ Finset.range 3, |mod3Mass L (μ i) r - 1 / 3|) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]; ring

/-! ## 2. Disjoint Active Pairs & Non-Recursive Sub-Flip Map -/

/-- Number of `1`s strictly before index `2 * r`. -/
def pairOnesBefore (L : ℕ) (w : Fin L → Bool) (r : ℕ) : ℕ :=
  onesTotal (2 * r) (extendWord L w)

/-- Boolean predicate checking whether pair `(2*r, 2*r+1)` is active in `w`. -/
def isActivePairB (L : ℕ) (w : Fin L → Bool) (r : ℕ) : Bool :=
  if h : 2 * r + 1 < L then
    decide (2 ^ (2 * r + 1) < 3 ^ pairOnesBefore L w r) &&
    (w ⟨2 * r, by omega⟩ != w ⟨2 * r + 1, h⟩)
  else false

lemma isActivePairB_iff (L : ℕ) (w : Fin L → Bool) (r : ℕ) :
    isActivePairB L w r = true ↔
      ∃ h : 2 * r + 1 < L,
        2 ^ (2 * r + 1) < 3 ^ pairOnesBefore L w r ∧
        w ⟨2 * r, by omega⟩ ≠ w ⟨2 * r + 1, h⟩ := by
  unfold isActivePairB
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
    exact ⟨fun ⟨hlt, hne⟩ => ⟨h, hlt, hne⟩, fun ⟨_, hlt, hne⟩ => ⟨hlt, hne⟩⟩
  · constructor
    · intro hf; exact absurd hf (by decide)
    · rintro ⟨hlt, _⟩; exact absurd hlt h

/-- Finset of active pair indices `r < L / 2` in word `w`. -/
def activePairSet (L : ℕ) (w : Fin L → Bool) : Finset (Fin (L / 2)) :=
  Finset.univ.filter (fun r => isActivePairB L w r.1 = true)

/-- Non-recursive bit-swap across all pairs `r ∈ T`. -/
def applySubFlips (L : ℕ) (w : Fin L → Bool) (T : Finset (Fin (L / 2))) : Fin L → Bool :=
  fun i =>
    if hr : i.1 / 2 < L / 2 then
      if ⟨i.1 / 2, hr⟩ ∈ T then
        if i.1 % 2 = 0 then w ⟨2 * (i.1 / 2) + 1, by omega⟩ else w ⟨2 * (i.1 / 2), by omega⟩
      else w i
    else w i

lemma applySubFlips_empty (L : ℕ) (w : Fin L → Bool) :
    applySubFlips L w ∅ = w := by
  ext i; unfold applySubFlips
  simp only [Finset.notMem_empty, ↓reduceIte, dite_eq_ite, ite_self]

lemma applySubFlips_even {L : ℕ} (w : Fin L → Bool) (T : Finset (Fin (L / 2)))
    (r : Fin (L / 2)) :
    applySubFlips L w T ⟨2 * r.1, by omega⟩ =
      if r ∈ T then w ⟨2 * r.1 + 1, by omega⟩ else w ⟨2 * r.1, by omega⟩ := by
  unfold applySubFlips
  have hdiv : (2 * r.1) / 2 = r.1 := by omega
  have hmod : (2 * r.1) % 2 = 0 := by omega
  have hr : (2 * r.1) / 2 < L / 2 := by rw [hdiv]; exact r.2
  have hfin : (⟨(2 * r.1) / 2, hr⟩ : Fin (L / 2)) = r := Fin.ext hdiv
  simp only [hr, ↓reduceDIte, hfin, hmod, ↓reduceIte]
  split_ifs <;> try (congr 1; apply Fin.ext; dsimp; omega)
  rfl

lemma applySubFlips_odd {L : ℕ} (w : Fin L → Bool) (T : Finset (Fin (L / 2)))
    (r : Fin (L / 2)) :
    applySubFlips L w T ⟨2 * r.1 + 1, by omega⟩ =
      if r ∈ T then w ⟨2 * r.1, by omega⟩ else w ⟨2 * r.1 + 1, by omega⟩ := by
  unfold applySubFlips
  have hdiv : (2 * r.1 + 1) / 2 = r.1 := by omega
  have hmod : (2 * r.1 + 1) % 2 ≠ 0 := by omega
  have hr : (2 * r.1 + 1) / 2 < L / 2 := by rw [hdiv]; exact r.2
  have hfin : (⟨(2 * r.1 + 1) / 2, hr⟩ : Fin (L / 2)) = r := Fin.ext hdiv
  simp only [hr, ↓reduceDIte, hfin, hmod, ↓reduceIte]
  split_ifs <;> try (congr 1; apply Fin.ext; dsimp; omega)
  rfl

lemma applySubFlips_tail {L : ℕ} (w : Fin L → Bool) (T : Finset (Fin (L / 2)))
    {i : Fin L} (hi : 2 * (L / 2) ≤ i.1) :
    applySubFlips L w T i = w i := by
  unfold applySubFlips
  have hnot : ¬ (i.1 / 2 < L / 2) := by omega
  simp [hnot]

lemma applySubFlips_applySubFlips (L : ℕ) (w : Fin L → Bool) (T₁ T₂ : Finset (Fin (L / 2))) :
    applySubFlips L (applySubFlips L w T₁) T₂ = applySubFlips L w (symmDiff T₁ T₂) := by
  ext i
  by_cases hi : i.1 / 2 < L / 2
  · let r : Fin (L / 2) := ⟨i.1 / 2, hi⟩
    by_cases hmod : i.1 % 2 = 0
    · have hi_eq : i = ⟨2 * r.1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
      rw [hi_eq, applySubFlips_even]
      by_cases h2 : r ∈ T₂
      · simp only [h2, ↓reduceIte, applySubFlips_odd, applySubFlips_even]
        by_cases h1 : r ∈ T₁
        · have hnot : r ∉ symmDiff T₁ T₂ := by simp [Finset.mem_symmDiff, h1, h2]
          simp [h1, hnot]
        · have hmem : r ∈ symmDiff T₁ T₂ := by simp [Finset.mem_symmDiff, h1, h2]
          simp [h1, hmem]
      · simp only [h2, ↓reduceIte, applySubFlips_even]
        by_cases h1 : r ∈ T₁
        · have hmem : r ∈ symmDiff T₁ T₂ := by simp [Finset.mem_symmDiff, h1, h2]
          simp [h1, hmem]
        · have hnot : r ∉ symmDiff T₁ T₂ := by simp [Finset.mem_symmDiff, h1, h2]
          simp [h1, hnot]
    · have hi_eq : i = ⟨2 * r.1 + 1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
      rw [hi_eq, applySubFlips_odd]
      by_cases h2 : r ∈ T₂
      · simp only [h2, ↓reduceIte, applySubFlips_even, applySubFlips_odd]
        by_cases h1 : r ∈ T₁
        · have hnot : r ∉ symmDiff T₁ T₂ := by simp [Finset.mem_symmDiff, h1, h2]
          simp [h1, hnot]
        · have hmem : r ∈ symmDiff T₁ T₂ := by simp [Finset.mem_symmDiff, h1, h2]
          simp [h1, hmem]
      · simp only [h2, ↓reduceIte, applySubFlips_odd]
        by_cases h1 : r ∈ T₁
        · have hmem : r ∈ symmDiff T₁ T₂ := by simp [Finset.mem_symmDiff, h1, h2]
          simp [h1, hmem]
        · have hnot : r ∉ symmDiff T₁ T₂ := by simp [Finset.mem_symmDiff, h1, h2]
          simp [h1, hnot]
  · simp [applySubFlips, hi]

lemma onesTotal_extendWord_applySubFlips_even (L : ℕ) (w : Fin L → Bool)
    (T : Finset (Fin (L / 2))) (r : ℕ) (hr : 2 * r ≤ L) :
    onesTotal (2 * r) (extendWord L (applySubFlips L w T)) = onesTotal (2 * r) (extendWord L w) := by
  let σ : ℕ → ℕ := fun j =>
    if hj : j / 2 < L / 2 then
      if ⟨j / 2, hj⟩ ∈ T then
        if j % 2 = 0 then j + 1 else j - 1
      else j
    else j
  have hσ_idem : ∀ j, σ (σ j) = j := by
    intro j
    by_cases hj : j / 2 < L / 2
    · by_cases hm : (⟨j / 2, hj⟩ : Fin (L / 2)) ∈ T
      · let j' : ℕ := if j % 2 = 0 then j + 1 else j - 1
        have hσj : σ j = j' := by
          dsimp only [σ, j']; simp only [hj, ↓reduceDIte, hm, ↓reduceIte]
        have hdiv : j' / 2 = j / 2 := by dsimp [j']; split_ifs <;> omega
        have hj' : j' / 2 < L / 2 := hdiv ▸ hj
        have hf' : (⟨j' / 2, hj'⟩ : Fin (L / 2)) = ⟨j / 2, hj⟩ := Fin.ext hdiv
        have hm' : (⟨j' / 2, hj'⟩ : Fin (L / 2)) ∈ T := hf' ▸ hm
        have hback : (if j' % 2 = 0 then j' + 1 else j' - 1) = j := by
          dsimp [j']; split_ifs <;> omega
        rw [hσj]; dsimp only [σ]; simp only [hj', ↓reduceDIte, hm', ↓reduceIte]; exact hback
      · have hσj : σ j = j := by dsimp only [σ]; simp only [hj, ↓reduceDIte, hm, ↓reduceIte]
        rw [hσj]; exact hσj
    · have hσj : σ j = j := by dsimp only [σ]; simp only [hj, ↓reduceDIte]
      rw [hσj]; exact hσj
  refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    have hjL : j < L := lt_of_lt_of_le hj.1 hr
    have hj_app : applySubFlips L w T ⟨j, hjL⟩ = true := by
      simpa [extendWord, hjL] using hj.2
    by_cases hdiv : j / 2 < L / 2
    · let r' : Fin (L / 2) := ⟨j / 2, hdiv⟩
      by_cases hmem : r' ∈ T
      · by_cases hmod : j % 2 = 0
        · have hlt : j + 1 < 2 * r := by omega
          have hltL : j + 1 < L := lt_of_lt_of_le hlt hr
          have hw_true : w ⟨j + 1, hltL⟩ = true := by
            have hev := applySubFlips_even w T r'
            have hj_eq : (⟨j, hjL⟩ : Fin L) = ⟨2 * r'.1, by omega⟩ := Fin.ext (by dsimp [r']; omega)
            simp only [hmem, ↓reduceIte] at hev
            rw [hj_eq, hev] at hj_app
            simpa [Fin.ext_iff, r', show 2 * (j / 2) + 1 = j + 1 by omega] using hj_app
          have hσ : σ j = j + 1 := by dsimp [σ]; simp [hdiv, r', hmem, hmod]
          rw [hσ]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by simp [extendWord, hltL, hw_true]⟩
        · have hlt : j - 1 < 2 * r := by omega
          have hltL : j - 1 < L := lt_of_lt_of_le hlt hr
          have hw_true : w ⟨j - 1, hltL⟩ = true := by
            have hod := applySubFlips_odd w T r'
            have hj_eq : (⟨j, hjL⟩ : Fin L) = ⟨2 * r'.1 + 1, by omega⟩ := Fin.ext (by dsimp [r']; omega)
            simp only [hmem, ↓reduceIte] at hod
            rw [hj_eq, hod] at hj_app
            simpa [Fin.ext_iff, r', show 2 * (j / 2) = j - 1 by omega] using hj_app
          have hσ : σ j = j - 1 := by dsimp [σ]; simp [hdiv, r', hmem, hmod]
          rw [hσ]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by simp [extendWord, hltL, hw_true]⟩
      · have hσ : σ j = j := by dsimp [σ]; simp [hdiv, r', hmem]
        have hw_true : w ⟨j, hjL⟩ = true := by
          unfold applySubFlips at hj_app; simpa [hdiv, r', hmem] using hj_app
        rw [hσ]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj.1, by simp [extendWord, hjL, hw_true]⟩
    · have hσ : σ j = j := by dsimp [σ]; simp [hdiv]
      have hw_true : w ⟨j, hjL⟩ = true := by
        unfold applySubFlips at hj_app; simpa [hdiv] using hj_app
      rw [hσ]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj.1, by simp [extendWord, hjL, hw_true]⟩
  · intro a _ b _ hab
    have h := congrArg σ hab
    rwa [hσ_idem a, hσ_idem b] at h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    have hkL : k < L := lt_of_lt_of_le hk.1 hr
    have hk_w : w ⟨k, hkL⟩ = true := by simpa [extendWord, hkL] using hk.2
    refine ⟨σ k, ?_, hσ_idem k⟩
    by_cases hdiv : k / 2 < L / 2
    · let r' : Fin (L / 2) := ⟨k / 2, hdiv⟩
      by_cases hmem : r' ∈ T
      · by_cases hmod : k % 2 = 0
        · have hlt : k + 1 < 2 * r := by omega
          have hltL : k + 1 < L := lt_of_lt_of_le hlt hr
          have happ : applySubFlips L w T ⟨k + 1, hltL⟩ = true := by
            have hod := applySubFlips_odd w T r'
            have hk1_eq : (⟨k + 1, hltL⟩ : Fin L) = ⟨2 * r'.1 + 1, by omega⟩ := Fin.ext (by dsimp [r']; omega)
            simp only [hmem, ↓reduceIte] at hod
            rw [hk1_eq, hod]
            simpa [r', show 2 * (k / 2) = k by omega] using hk_w
          have hσ : σ k = k + 1 := by dsimp [σ]; simp [hdiv, r', hmem, hmod]
          rw [hσ]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by simp [extendWord, hltL, happ]⟩
        · have hlt : k - 1 < 2 * r := by omega
          have hltL : k - 1 < L := lt_of_lt_of_le hlt hr
          have happ : applySubFlips L w T ⟨k - 1, hltL⟩ = true := by
            have hev := applySubFlips_even w T r'
            have hk1_eq : (⟨k - 1, hltL⟩ : Fin L) = ⟨2 * r'.1, by omega⟩ := Fin.ext (by dsimp [r']; omega)
            simp only [hmem, ↓reduceIte] at hev
            rw [hk1_eq, hev]
            simpa [r', show 2 * (k / 2) + 1 = k by omega] using hk_w
          have hσ : σ k = k - 1 := by dsimp [σ]; simp [hdiv, r', hmem, hmod]
          rw [hσ]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by simp [extendWord, hltL, happ]⟩
      · have hσ : σ k = k := by dsimp [σ]; simp [hdiv, r', hmem]
        have happ : applySubFlips L w T ⟨k, hkL⟩ = true := by
          unfold applySubFlips; simpa [hdiv, r', hmem] using hk_w
        rw [hσ]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk.1, by simp [extendWord, hkL, happ]⟩
    · have hσ : σ k = k := by dsimp [σ]; simp [hdiv]
      have happ : applySubFlips L w T ⟨k, hkL⟩ = true := by
        unfold applySubFlips; simpa [hdiv] using hk_w
      rw [hσ]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk.1, by simp [extendWord, hkL, happ]⟩

lemma pairOnesBefore_applySubFlips (L : ℕ) (w : Fin L → Bool)
    (T : Finset (Fin (L / 2))) {r : ℕ} (hr : 2 * r ≤ L) :
    pairOnesBefore L (applySubFlips L w T) r = pairOnesBefore L w r :=
  onesTotal_extendWord_applySubFlips_even L w T r hr

lemma activePairSet_applySubFlips (L : ℕ) (w : Fin L → Bool) (T : Finset (Fin (L / 2))) :
    activePairSet L (applySubFlips L w T) = activePairSet L w := by
  ext r; simp only [activePairSet, Finset.mem_filter, Finset.mem_univ, true_and, isActivePairB_iff]
  have h2rL : 2 * r.1 ≤ L := by omega
  have h2r1L : 2 * r.1 + 1 < L := by omega
  have hp : pairOnesBefore L (applySubFlips L w T) r.1 = pairOnesBefore L w r.1 :=
    pairOnesBefore_applySubFlips L w T h2rL
  have hev := applySubFlips_even w T r
  have hod := applySubFlips_odd w T r
  rw [hp]
  constructor
  · rintro ⟨_, hlt, hne⟩
    refine ⟨h2r1L, hlt, ?_⟩
    by_cases hrT : r ∈ T <;> simp only [hrT, ↓reduceIte] at hev hod <;> rw [hev, hod] at hne
    · exact hne.symm
    · exact hne
  · rintro ⟨_, hlt, hne⟩
    refine ⟨h2r1L, hlt, ?_⟩
    by_cases hrT : r ∈ T <;> simp only [hrT, ↓reduceIte] at hev hod <;> rw [hev, hod]
    · exact hne.symm
    · exact hne

lemma ballotValidH_applySubFlips {L : ℕ} {w : Fin L → Bool} {T : Finset (Fin (L / 2))}
    (hw : ballotValidH 1 1 L w) (hT : T ⊆ activePairSet L w) :
    ballotValidH 1 1 L (applySubFlips L w T) := by
  intro t
  by_cases hi : t.1 / 2 < L / 2
  · let r : Fin (L / 2) := ⟨t.1 / 2, hi⟩
    by_cases hmod : t.1 % 2 = 0
    · by_cases hrT : r ∈ T
      · have hrAct := hT hrT
        rw [activePairSet, Finset.mem_filter] at hrAct
        obtain ⟨_, hlt_pow, _⟩ := (isActivePairB_iff L w r.1).mp hrAct.2
        have hlen : t.1 + 1 = 2 * r.1 + 1 := by dsimp [r]; omega
        have h2rL : 2 * r.1 ≤ L := by omega
        have hp_le : pairOnesBefore L w r.1 ≤
            onesTotal (t.1 + 1) (extendWord L (applySubFlips L w T)) := by
          rw [← pairOnesBefore_applySubFlips L w T h2rL]
          unfold pairOnesBefore onesTotal
          refine Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
        rw [hlen, Nat.mul_one, Nat.mul_one]
        have hp_le' : pairOnesBefore L w r.1 ≤
            onesTotal (2 * r.1 + 1) (extendWord L (applySubFlips L w T)) := by
          rw [← hlen]; exact hp_le
        have hpow_le' : 3 ^ pairOnesBefore L w r.1 ≤
            3 ^ onesTotal (2 * r.1 + 1) (extendWord L (applySubFlips L w T)) :=
          Nat.pow_le_pow_right (by decide : 0 < 3) hp_le'
        exact lt_of_lt_of_le hlt_pow hpow_le'
      · have hlen : t.1 = 2 * r.1 := by dsimp [r]; omega
        have happ_bit : extendWord L (applySubFlips L w T) (2 * r.1) = extendWord L w (2 * r.1) := by
          have hltL : 2 * r.1 < L := by omega
          simp only [extendWord, hltL, ↓reduceDIte]
          rw [show (⟨2 * r.1, hltL⟩ : Fin L) = ⟨2 * r.1, by omega⟩ from rfl, applySubFlips_even]
          simp [hrT]
        have heven := onesTotal_extendWord_applySubFlips_even L w T r.1 (by omega)
        rw [hlen, onesTotal_succ, heven, happ_bit, ← onesTotal_succ]
        simpa [hlen] using hw t
    · have hlen : t.1 + 1 = 2 * (r.1 + 1) := by dsimp [r]; omega
      have h2r1L : 2 * (r.1 + 1) ≤ L := by omega
      have heq := onesTotal_extendWord_applySubFlips_even L w T (r.1 + 1) h2r1L
      rw [← hlen] at heq
      rw [heq]; exact hw t
  · have ht_lt : t.1 < L := t.2
    have hL_eq : t.1 = 2 * (L / 2) := by omega
    have happ_bit : extendWord L (applySubFlips L w T) (2 * (L / 2)) = extendWord L w (2 * (L / 2)) := by
      have hltL : 2 * (L / 2) < L := by omega
      simp only [extendWord, hltL, ↓reduceDIte]
      exact applySubFlips_tail w T (le_refl _)
    have heven := onesTotal_extendWord_applySubFlips_even L w T (L / 2) (by omega)
    rw [hL_eq, onesTotal_succ, heven, happ_bit, ← onesTotal_succ]
    simpa [hL_eq] using hw t

/-! ## 3. Canonical Representatives & Disjoint Hypercube Fibers -/

/-- Canonical representative forcing `(true, false)` at every active pair. -/
def canonWord (L : ℕ) (w : Fin L → Bool) : Fin L → Bool :=
  applySubFlips L w ((activePairSet L w).filter (fun r => w ⟨2 * r.1, by omega⟩ = false))

lemma canonWord_mem_active_even {L : ℕ} (w : Fin L → Bool) {r : Fin (L / 2)}
    (hr : r ∈ activePairSet L w) :
    canonWord L w ⟨2 * r.1, by omega⟩ = true := by
  unfold canonWord
  rw [applySubFlips_even]
  have hact := hr
  rw [activePairSet, Finset.mem_filter] at hact
  obtain ⟨h2r1, _, hne⟩ := (isActivePairB_iff L w r.1).mp hact.2
  simp only [Finset.mem_filter, hr, true_and]
  split_ifs with hf
  · cases h1 : w ⟨2 * r.1 + 1, h2r1⟩ <;> simp_all
  · exact Bool.eq_true_of_not_eq_false hf

lemma canonWord_mem_active_odd {L : ℕ} (w : Fin L → Bool) {r : Fin (L / 2)}
    (hr : r ∈ activePairSet L w) :
    canonWord L w ⟨2 * r.1 + 1, by omega⟩ = false := by
  unfold canonWord
  rw [applySubFlips_odd]
  have hact := hr
  rw [activePairSet, Finset.mem_filter] at hact
  obtain ⟨h2r1, _, hne⟩ := (isActivePairB_iff L w r.1).mp hact.2
  simp only [Finset.mem_filter, hr, true_and]
  split_ifs with hf
  · exact hf
  · cases h0 : w ⟨2 * r.1, by omega⟩ <;> cases h1 : w ⟨2 * r.1 + 1, h2r1⟩ <;> simp_all

lemma canonWord_eq_applySubFlips {L : ℕ} (w : Fin L → Bool) :
    let T := (activePairSet L w).filter (fun r => w ⟨2 * r.1, by omega⟩ = false)
    w = applySubFlips L (canonWord L w) T := by
  intro T; unfold canonWord; rw [applySubFlips_applySubFlips, symmDiff_self]
  change w = applySubFlips L w ∅
  rw [applySubFlips_empty]

lemma activePairSet_canonWord (L : ℕ) (w : Fin L → Bool) :
    activePairSet L (canonWord L w) = activePairSet L w :=
  activePairSet_applySubFlips L w _

lemma canonWord_idem (L : ℕ) (w : Fin L → Bool) :
    canonWord L (canonWord L w) = canonWord L w := by
  unfold canonWord
  have hact : activePairSet L (applySubFlips L w ((activePairSet L w).filter (fun r => w ⟨2 * r.1, by omega⟩ = false))) =
      activePairSet L w :=
    activePairSet_applySubFlips L w _
  have hempty : ((activePairSet L (applySubFlips L w ((activePairSet L w).filter (fun r => w ⟨2 * r.1, by omega⟩ = false)))).filter
      (fun r => (applySubFlips L w ((activePairSet L w).filter (fun r => w ⟨2 * r.1, by omega⟩ = false))) ⟨2 * r.1, by omega⟩ = false)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro r hr; rw [hact] at hr
    have hev := canonWord_mem_active_even w hr
    unfold canonWord at hev
    simp [hev]
  rw [hempty, applySubFlips_empty]

lemma canonWord_applySubFlips {L : ℕ} (w : Fin L → Bool) {T : Finset (Fin (L / 2))}
    (hT : T ⊆ activePairSet L w) :
    canonWord L (applySubFlips L w T) = canonWord L w := by
  unfold canonWord
  rw [activePairSet_applySubFlips, applySubFlips_applySubFlips]
  congr 1
  ext r; simp only [Finset.mem_symmDiff, Finset.mem_filter]
  by_cases hr : r ∈ activePairSet L w
  · rw [applySubFlips_even]
    have hact := hr
    rw [activePairSet, Finset.mem_filter] at hact
    obtain ⟨h2r1, _, hne⟩ := (isActivePairB_iff L w r.1).mp hact.2
    by_cases hrT : r ∈ T
    · simp only [hr, true_and, hrT, ↓reduceIte]
      cases h0 : w ⟨2 * r.1, by omega⟩ <;> cases h1 : w ⟨2 * r.1 + 1, h2r1⟩ <;> simp_all
    · simp [hr, hrT]
  · have hnT : r ∉ T := fun hm => hr (hT hm)
    simp [hr, hnT]

/-- Strict-ballot words of length `L`. -/
def ballotWords (L : ℕ) : Finset (Fin L → Bool) :=
  Finset.univ.filter (ballotValidH 1 1 L)

/-- Canonical strict-ballot words `canonWord L w = w`. -/
def canonBallotWords (L : ℕ) : Finset (Fin L → Bool) :=
  (ballotWords L).filter (fun w => canonWord L w = w)

/-- Swap-hypercube fiber generated from word `w₀`. -/
def fiberFinset (L : ℕ) (w₀ : Fin L → Bool) : Finset (Fin L → Bool) :=
  (activePairSet L w₀).powerset.image (applySubFlips L w₀)

lemma applySubFlips_injOn_active (L : ℕ) (w₀ : Fin L → Bool)
    (hw0_even : ∀ r ∈ activePairSet L w₀, w₀ ⟨2 * r.1, by omega⟩ = true)
    (hw0_odd : ∀ r ∈ activePairSet L w₀, w₀ ⟨2 * r.1 + 1, by omega⟩ = false) :
    Set.InjOn (applySubFlips L w₀) ↑((activePairSet L w₀).powerset) := by
  intro T₁ hT₁ T₂ hT₂ heq
  have hT₁' : T₁ ⊆ activePairSet L w₀ := Finset.mem_powerset.mp hT₁
  have hT₂' : T₂ ⊆ activePairSet L w₀ := Finset.mem_powerset.mp hT₂
  ext r; constructor <;> intro hr
  · have hev := congrFun heq ⟨2 * r.1, by omega⟩
    rw [applySubFlips_even, applySubFlips_even] at hev
    simp only [hr, ↓reduceIte] at hev
    rw [hw0_odd r (hT₁' hr)] at hev
    by_cases hr2 : r ∈ T₂
    · exact hr2
    · simp only [hr2, ↓reduceIte] at hev
      rw [hw0_even r (hT₁' hr)] at hev
      exact absurd hev (by decide)
  · have hev := congrFun heq ⟨2 * r.1, by omega⟩
    rw [applySubFlips_even, applySubFlips_even] at hev
    simp only [hr, ↓reduceIte] at hev
    rw [hw0_odd r (hT₂' hr)] at hev
    by_cases hr1 : r ∈ T₁
    · exact hr1
    · simp only [hr1, ↓reduceIte] at hev
      rw [hw0_even r (hT₂' hr)] at hev
      exact absurd hev.symm (by decide)

/-! ## 4. Additive Swap Step `swapDelta` via `adjacent_pair_flip_wordC_and_two_adic_lift_step` -/

/-- Exact additive shift in `ZMod (2^L)` produced by flipping active pair `r` from `10` to `01`. -/
noncomputable def swapDelta (L : ℕ) (w₀ : Fin L → Bool) (r : Fin (L / 2)) : ZMod (2 ^ L) :=
  -((inv3ZMod L) ^ (pairOnesBefore L w₀ r.1 + 1) * ((2 ^ (2 * r.1) : ℕ) : ZMod (2 ^ L)))

private lemma onesTotal_eq_before_add_one_add_after (L p : ℕ) (w : ℕ → Bool)
    (hp : p + 1 < L) (hwp : w p = true) (hwp1 : w (p + 1) = false) :
    onesTotal L w = onesTotal p w + 1 + onesAfter L w (p + 1) := by
  have hp_lt : p < L := by omega
  have hsplit1 : onesTotal L w =
      onesTotal p w + (if w p = true then 1 else 0) +
      (if w (p + 1) = true then 1 else 0) + onesAfter L w (p + 1) := by
    unfold onesTotal onesAfter
    have hset : Finset.range L =
        Finset.range p ∪ ({p} : Finset ℕ) ∪ ({p + 1} : Finset ℕ) ∪ Finset.Ioo (p + 1) L := by
      ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ioo]
      omega
    have hrange : (Finset.range L).filter (fun i => w i = true) =
        ((Finset.range p).filter (fun i => w i = true)) ∪
        (({p} : Finset ℕ).filter (fun i => w i = true)) ∪
        (({p + 1} : Finset ℕ).filter (fun i => w i = true)) ∪
        ((Finset.Ioo (p + 1) L).filter (fun i => w i = true)) := by
      rw [hset, Finset.filter_union, Finset.filter_union, Finset.filter_union]
    rw [hrange]
    have hd1 : Disjoint ((Finset.range p).filter (fun i => w i = true))
        (({p} : Finset ℕ).filter (fun i => w i = true)) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton] at hi1 hi2; omega
    have hd2 : Disjoint (((Finset.range p).filter (fun i => w i = true)) ∪
        (({p} : Finset ℕ).filter (fun i => w i = true)))
        (({p + 1} : Finset ℕ).filter (fun i => w i = true)) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton] at hi1 hi2
      rcases hi1 with hi1 | hi1 <;> omega
    have hd3 : Disjoint ((((Finset.range p).filter (fun i => w i = true)) ∪
        (({p} : Finset ℕ).filter (fun i => w i = true))) ∪
        (({p + 1} : Finset ℕ).filter (fun i => w i = true)))
        ((Finset.Ioo (p + 1) L).filter (fun i => w i = true)) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
        Finset.mem_Ioo] at hi1 hi2
      rcases hi1 with (hi1 | hi1) | hi1 <;> omega
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1]
    have hc1 : (({p} : Finset ℕ).filter (fun i => w i = true)).card = if w p = true then 1 else 0 := by
      by_cases hw : w p = true
      · have hs : ({p} : Finset ℕ).filter (fun i => w i = true) = {p} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hw⟩⟩
        rw [hs, Finset.card_singleton]; simp only [hw, ↓reduceIte]
      · have hs : ({p} : Finset ℕ).filter (fun i => w i = true) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
            not_and]
          rintro rfl; exact hw
        rw [hs, Finset.card_empty]; simp [hw]
    have hc2 : (({p + 1} : Finset ℕ).filter (fun i => w i = true)).card = if w (p + 1) = true then 1 else 0 := by
      by_cases hw : w (p + 1) = true
      · have hs : ({p + 1} : Finset ℕ).filter (fun i => w i = true) = {p + 1} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hw⟩⟩
        rw [hs, Finset.card_singleton]; simp only [hw, ↓reduceIte]
      · have hs : ({p + 1} : Finset ℕ).filter (fun i => w i = true) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
            not_and]
          rintro rfl; exact hw
        rw [hs, Finset.card_empty]; simp [hw]
    rw [hc1, hc2]
  rw [hsplit1, hwp, hwp1]; simp

private lemma wordLift_dvd_linear (L : ℕ) (w : ℕ → Bool) :
    2 ^ (L + 0) ∣ 3 ^ onesTotal L w * (wordLift L w).val + wordC L w := by
  rw [add_zero, ← ZMod.natCast_eq_zero_iff]
  exact wordLift_linear_eq_zero L w

lemma wordLift_applySubFlips {L : ℕ} (w₀ : Fin L → Bool)
    (hw0_even : ∀ r ∈ activePairSet L w₀, w₀ ⟨2 * r.1, by omega⟩ = true)
    (hw0_odd : ∀ r ∈ activePairSet L w₀, w₀ ⟨2 * r.1 + 1, by omega⟩ = false)
    {T : Finset (Fin (L / 2))} (hT : T ⊆ activePairSet L w₀) :
    wordLift L (extendWord L (applySubFlips L w₀ T)) =
      wordLift L (extendWord L w₀) + ∑ r ∈ T, swapDelta L w₀ r := by
  induction T using Finset.induction_on with
  | empty => simp [applySubFlips_empty]
  | insert r T hrT ih =>
    have hTsub : T ⊆ activePairSet L w₀ := Finset.Subset.trans (Finset.subset_insert r T) hT
    have hr_act : r ∈ activePairSet L w₀ := hT (Finset.mem_insert_self r T)
    let u := applySubFlips L w₀ T
    let u' := applySubFlips L w₀ (insert r T)
    have hr_p1 : 2 * r.1 + 1 < L := by omega
    have hu_even : extendWord L u (2 * r.1) = true := by
      have hlt : 2 * r.1 < L := by omega
      simp only [extendWord, hlt, ↓reduceDIte, u]
      rw [show (⟨2 * r.1, hlt⟩ : Fin L) = ⟨2 * r.1, by omega⟩ from rfl, applySubFlips_even]
      simp only [hrT, ↓reduceIte]
      exact hw0_even r hr_act
    have hu_odd : extendWord L u (2 * r.1 + 1) = false := by
      simp only [extendWord, hr_p1, ↓reduceDIte, u]
      rw [show (⟨2 * r.1 + 1, hr_p1⟩ : Fin L) = ⟨2 * r.1 + 1, by omega⟩ from rfl, applySubFlips_odd]
      simp only [hrT, ↓reduceIte]
      exact hw0_odd r hr_act
    have hflip_eq : extendWord L u' = flipAdjPair (2 * r.1) (extendWord L u) := by
      funext i
      by_cases hiL : i < L
      · simp only [extendWord, hiL, ↓reduceDIte, u', u, flipAdjPair]
        by_cases hi1 : i = 2 * r.1
        · subst hi1
          simp only [↓reduceIte, applySubFlips_even, Finset.mem_insert_self]
          exact hw0_odd r hr_act
        · by_cases hi2 : i = 2 * r.1 + 1
          · subst hi2
            simp only [hi1, ↓reduceIte, applySubFlips_odd, Finset.mem_insert_self]
            exact hw0_even r hr_act
          · simp only [hi1, hi2, ↓reduceIte]
            by_cases hidiv : i / 2 < L / 2
            · let r' : Fin (L / 2) := ⟨i / 2, hidiv⟩
              have hr'_ne : r' ≠ r := by
                intro heq
                have hdiv : i / 2 = r.1 := congrArg Fin.val heq
                omega
              by_cases himod : i % 2 = 0
              · have hi_eq : (⟨i, hiL⟩ : Fin L) = ⟨2 * r'.1, by omega⟩ := Fin.ext (by dsimp [r']; omega)
                rw [hi_eq, applySubFlips_even, applySubFlips_even]
                by_cases hmem : r' ∈ T <;> simp [hmem, hr'_ne]
              · have hi_eq : (⟨i, hiL⟩ : Fin L) = ⟨2 * r'.1 + 1, by omega⟩ := Fin.ext (by dsimp [r']; omega)
                rw [hi_eq, applySubFlips_odd, applySubFlips_odd]
                by_cases hmem : r' ∈ T <;> simp [hmem, hr'_ne]
            · have htail : 2 * (L / 2) ≤ (⟨i, hiL⟩ : Fin L).1 := by dsimp; omega
              rw [applySubFlips_tail w₀ (insert r T) htail, applySubFlips_tail w₀ T htail]
      · have hi1 : i ≠ 2 * r.1 := by omega
        have hi2 : i ≠ 2 * r.1 + 1 := by omega
        simp only [extendWord, hiL, ↓reduceDIte, flipAdjPair, hi1, hi2, ↓reduceIte]
    have hstep := adjacent_pair_flip_wordC_and_two_adic_lift_step L 0 (2 * r.1) (extendWord L u)
      hr_p1 hu_even hu_odd (wordLift L (extendWord L u)).val (wordLift L (extendWord L u')).val
      (wordLift_dvd_linear L (extendWord L u))
      (by rw [← hflip_eq]; exact wordLift_dvd_linear L (extendWord L u'))
    have hlin := hstep.2.2.2
    rw [add_zero, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hlin
    have htot := onesTotal_eq_before_add_one_add_after L (2 * r.1) (extendWord L u) hr_p1 hu_even hu_odd
    have hpb : onesTotal (2 * r.1) (extendWord L u) = pairOnesBefore L w₀ r.1 :=
      pairOnesBefore_applySubFlips L w₀ T (by omega)
    have hmul := congrArg ((inv3ZMod L) ^ (onesTotal L (extendWord L u)) * ·) hlin
    have hinv_lhs : (inv3ZMod L) ^ onesTotal L (extendWord L u) *
        ((3 : ZMod (2 ^ L)) ^ onesTotal L (extendWord L u) *
          (wordLift L (extendWord L u') - wordLift L (extendWord L u))) =
        wordLift L (extendWord L u') - wordLift L (extendWord L u) := by
      rw [← mul_assoc, mul_comm ((inv3ZMod L) ^ _), inv3_pow_cancel, one_mul]
    have hinv_rhs : (inv3ZMod L) ^ onesTotal L (extendWord L u) *
        (-(((3 ^ onesAfter L (extendWord L u) (2 * r.1 + 1) * 2 ^ (2 * r.1) : ℕ) : ZMod (2 ^ L)))) =
        swapDelta L w₀ r := by
      rw [htot, hpb, pow_add]
      push_cast
      have hcancel : (inv3ZMod L) ^ onesAfter L (extendWord L u) (2 * r.1 + 1) *
          (3 : ZMod (2 ^ L)) ^ onesAfter L (extendWord L u) (2 * r.1 + 1) = 1 := by
        rw [mul_comm, inv3_pow_cancel]
      unfold swapDelta
      push_cast
      calc (inv3ZMod L) ^ (pairOnesBefore L w₀ r.1 + 1) *
            (inv3ZMod L) ^ onesAfter L (extendWord L u) (2 * r.1 + 1) *
            -((3 : ZMod (2 ^ L)) ^ onesAfter L (extendWord L u) (2 * r.1 + 1) *
              (2 : ZMod (2 ^ L)) ^ (2 * r.1))
          = -((inv3ZMod L) ^ (pairOnesBefore L w₀ r.1 + 1) *
              ((inv3ZMod L) ^ onesAfter L (extendWord L u) (2 * r.1 + 1) *
                (3 : ZMod (2 ^ L)) ^ onesAfter L (extendWord L u) (2 * r.1 + 1)) *
              (2 : ZMod (2 ^ L)) ^ (2 * r.1)) := by ring
        _ = -((inv3ZMod L) ^ (pairOnesBefore L w₀ r.1 + 1) * 1 *
              (2 : ZMod (2 ^ L)) ^ (2 * r.1)) := by rw [hcancel]
        _ = _ := by rw [mul_one]
    rw [hinv_lhs, hinv_rhs] at hmul
    have hfin := eq_add_of_sub_eq hmul
    rw [add_comm (swapDelta L w₀ r)] at hfin
    rw [Finset.sum_insert hrT, add_comm (swapDelta L w₀ r), ← add_assoc, ← ih hTsub]
    exact hfin

end CollatzAnalytic.SwapHypercubeCore

-- APAF Bioinformatics | SwapHypercubeCore.lean | Approved | 2026-12-10
