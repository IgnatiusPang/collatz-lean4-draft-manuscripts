/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import CollatzAnalytic.ThreeBlockSwapHypercubeCore
import CollatzAnalytic.FejerCellLowPassCore

/-!
# `Novel N18` `3`-Block Swap-Hypercube DFT Envelope `swap3Avg` (`Track 29A`)

Formalises the exact `(Fin 3)^m` hypercube fiber bijection and non-Parseval `swap3Avg`
low-pass Fourier contraction envelope:
1. `applyTripleChoices`, `choicesSupported`, `fiberFinset3_card`: exact `3 ^ (activeTripleSet L w₀).card`
   fiber cardinality over `canonBallotWords3 L`.
2. `wordLift_applyTripleChoicesOn_eq`, `dftZMod_fiberProb3_eq_prod`,
   `norm_dftZMod_fiberProb3_eq_prod`: exact additive `ZMod (2^L)` shift product and complex character
   factorisation.
3. `norm_dftZMod_ballotProbH_le_swap3Avg` and `ballot_cellTV_le_swap3Avg`: pointwise DFT envelope
   coupled to Campaign 28's zero-Parseval Fejér `cellTV` bound.
-/

namespace CollatzAnalytic.ThreeBlockSwapFourierCore

open scoped BigOperators
open Real
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.SharpEntropyCarryAndTilt
open CollatzAnalytic.WassersteinIntervalCore
open CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCore
open CollatzAnalytic.ThreeBlockSwapHypercubeCore
open CollatzAnalytic.FejerCellLowPassCore

private instance instNeZeroTwoPowTBSFC (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. `(Fin 3)^m` Choice Bijection (`card = 3^m`) -/

/-- Sum of bits inside triple `r < L / 3` of word `w`. -/
def tripleBlockSum (L : ℕ) (w : Fin L → Bool) (r : ℕ) : ℕ :=
  if h3 : 3 * r + 2 < L then
    (if w ⟨3 * r, by omega⟩ then 1 else 0) +
    (if w ⟨3 * r + 1, by omega⟩ then 1 else 0) +
    (if w ⟨3 * r + 2, h3⟩ then 1 else 0)
  else 0

/-- Evaluates `(Fin 3)` choice vector `c` on active triples of `w₀`, leaving other coordinates fixed. -/
def applyTripleChoices (L : ℕ) (w₀ : Fin L → Bool) (c : Fin (L / 3) → Fin 3) : Fin L → Bool :=
  fun i =>
    let r := i.1 / 3
    if hr : r < L / 3 then
      if isActiveTripleB L w₀ r = true then
        if tripleBlockSum L w₀ r = 1 then decide (i.1 % 3 = (c ⟨r, hr⟩).1)
        else decide (i.1 % 3 ≠ 2 - (c ⟨r, hr⟩).1)
      else w₀ i
    else w₀ i

/-- Partial evaluation of `c` restricted to `T : Finset (Fin (L / 3))`. -/
def applyTripleChoicesOn (L : ℕ) (w₀ : Fin L → Bool) (T : Finset (Fin (L / 3)))
    (c : Fin (L / 3) → Fin 3) : Fin L → Bool :=
  applyTripleChoices L w₀ (fun r => if r ∈ T then c r else 0)

/-- Choice functions supported on `S : Finset (Fin (L / 3))`. -/
def choicesSupported {L : ℕ} (S : Finset (Fin (L / 3))) : Finset (Fin (L / 3) → Fin 3) :=
  Finset.univ.filter (fun c => ∀ r : Fin (L / 3), r ∉ S → c r = 0)

lemma choicesSupported_empty {L : ℕ} :
    choicesSupported (L := L) ∅ = {(fun _ => 0)} := by
  ext c; simp only [choicesSupported, Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty,
    not_false_eq_true, forall_true_left, true_and, Finset.mem_singleton]
  exact ⟨fun h => funext h, fun h r => h ▸ rfl⟩

lemma choicesSupported_insert {L : ℕ} {a : Fin (L / 3)} {S : Finset (Fin (L / 3))} (_ha : a ∉ S) :
    choicesSupported (insert a S) =
      (Finset.univ : Finset (Fin 3)).biUnion (fun j =>
        (choicesSupported S).image (fun c => Function.update c a j)) := by
  ext c; simp only [choicesSupported, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_biUnion, Finset.mem_image, Finset.mem_insert, not_or]
  constructor
  · intro hc
    refine ⟨c a, Function.update c a 0, fun r hr => ?_, ?_⟩
    · by_cases hra : r = a
      · simp [hra]
      · simp [hra, hc r ⟨hra, hr⟩]
    · funext r; by_cases hra : r = a <;> simp [hra]
  · rintro ⟨j, c₀, hc₀, rfl⟩ r ⟨hne, hrS⟩; simp [Function.update, hne, hc₀ r hrS]

private lemma update_injOn_choices {L : ℕ} {a : Fin (L / 3)} {S : Finset (Fin (L / 3))}
    (ha : a ∉ S) (j : Fin 3) :
    Set.InjOn (fun c => Function.update c a j) (choicesSupported S : Set (Fin (L / 3) → Fin 3)) := by
  intro c₁ hc₁ c₂ hc₂ heq; funext r
  by_cases hra : r = a
  · rw [hra]; exact ((Finset.mem_filter.mp hc₁).2 a ha).trans ((Finset.mem_filter.mp hc₂).2 a ha).symm
  · simpa [Function.update, hra] using congrFun heq r

lemma card_choicesSupported {L : ℕ} (S : Finset (Fin (L / 3))) :
    (choicesSupported (L := L) S).card = 3 ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp [choicesSupported_empty]
  | insert a S ha ih =>
    rw [choicesSupported_insert ha, Finset.card_biUnion, Finset.card_insert_of_notMem ha, pow_succ']
    · have h1 : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
          ((choicesSupported S).image (fun c => Function.update c a j)).card = 3 ^ S.card :=
        fun j _ => by rw [Finset.card_image_of_injOn (update_injOn_choices ha j), ih]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro j₁ _ j₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro c hc1 hc2
      rcases Finset.mem_image.mp hc1 with ⟨c₁, _, rfl⟩
      rcases Finset.mem_image.mp hc2 with ⟨c₂, _, hfeq⟩
      exact hne (by simpa [Function.update] using (congrFun hfeq a).symm)

lemma prod_sum_fin3_div_three {L : ℕ} (S : Finset (Fin (L / 3))) (f : Fin (L / 3) → Fin 3 → ℂ) :
    ∏ r ∈ S, ((∑ j : Fin 3, f r j) / 3) =
      (1 / ((3 : ℂ) ^ S.card)) * ∑ c ∈ choicesSupported S, ∏ r ∈ S, f r (c r) := by
  induction S using Finset.induction_on with
  | empty => simp [choicesSupported_empty]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, ih, choicesSupported_insert ha, Finset.sum_biUnion]
    · have hsum_j : ∀ j : Fin 3,
          (∑ c ∈ (choicesSupported S).image (fun c => Function.update c a j), ∏ r ∈ insert a S, f r (c r)) =
            f a j * ∑ c ∈ choicesSupported S, ∏ r ∈ S, f r (c r) := by
        intro j; rw [Finset.sum_image (fun c₁ hc₁ c₂ hc₂ heq => update_injOn_choices ha j hc₁ hc₂ heq), Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.prod_insert ha, Function.update_self]; congr 1
        refine Finset.prod_congr rfl fun r hr => ?_
        simp [Function.update, show r ≠ a from fun heq => ha (heq ▸ hr)]
      simp_rw [hsum_j, ← Finset.sum_mul, Finset.card_insert_of_notMem ha, pow_succ']
      have h3 : (3 : ℂ) ≠ 0 := by norm_num
      have h3s : (3 : ℂ) ^ S.card ≠ 0 := pow_ne_zero S.card h3
      field_simp [h3, h3s]
    · intro j₁ _ j₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro c hc1 hc2
      rcases Finset.mem_image.mp hc1 with ⟨c₁, _, rfl⟩
      rcases Finset.mem_image.mp hc2 with ⟨c₂, _, hfeq⟩
      exact hne (by simpa [Function.update] using (congrFun hfeq a).symm)

private lemma activeTriple_blockSum_eq_one_or_two {L : ℕ} {w : Fin L → Bool} {r : ℕ}
    (hact : isActiveTripleB L w r = true) :
    3 * r + 2 < L ∧ (tripleBlockSum L w r = 1 ∨ tripleBlockSum L w r = 2) := by
  by_cases h3 : 3 * r + 2 < L
  · simp only [isActiveTripleB, h3, ↓reduceDIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hact
    refine ⟨h3, ?_⟩; unfold tripleBlockSum; simp only [h3, ↓reduceDIte]
    rcases hact with ⟨hs1, _⟩ | ⟨hs2, _⟩ <;> [exact Or.inl hs1; exact Or.inr hs2]
  · simp [isActiveTripleB, h3] at hact

private lemma canonWord3_active_block {L : ℕ} {w₀ : Fin L → Bool} (hcanon : canonWord3 L w₀ = w₀)
    {r : ℕ} (hact : isActiveTripleB L w₀ r = true) :
    let h3 := (activeTriple_blockSum_eq_one_or_two hact).1
    (tripleBlockSum L w₀ r = 1 →
      w₀ ⟨3 * r, by omega⟩ = true ∧ w₀ ⟨3 * r + 1, by omega⟩ = false ∧ w₀ ⟨3 * r + 2, h3⟩ = false) ∧
    (tripleBlockSum L w₀ r = 2 →
      w₀ ⟨3 * r, by omega⟩ = true ∧ w₀ ⟨3 * r + 1, by omega⟩ = true ∧ w₀ ⟨3 * r + 2, h3⟩ = false) := by
  have h3 := (activeTriple_blockSum_eq_one_or_two hact).1
  have h0 := congrFun hcanon ⟨3 * r, by omega⟩
  have h1 := congrFun hcanon ⟨3 * r + 1, by omega⟩
  have h2 := congrFun hcanon ⟨3 * r + 2, h3⟩
  simp only [canonWord3, show (3 * r) / 3 = r by omega, show (3 * r + 1) / 3 = r by omega,
    show (3 * r + 2) / 3 = r by omega, show (3 * r) % 3 = 0 by omega, show (3 * r + 1) % 3 = 1 by omega,
    show (3 * r + 2) % 3 = 2 by omega, hact, ↓reduceIte, h3, ↓reduceDIte] at h0 h1 h2
  unfold tripleBlockSum; simp only [h3, ↓reduceDIte]
  exact ⟨fun hs1 => by rw [hs1] at h0 h1 h2; exact ⟨h0.symm, h1.symm, h2.symm⟩,
    fun hs2 => by rw [hs2] at h0 h1 h2; exact ⟨h0.symm, h1.symm, h2.symm⟩⟩

private lemma applyTripleChoicesOn_sum3 {L : ℕ} {w₀ : Fin L → Bool}
    (T : Finset (Fin (L / 3))) (c : Fin (L / 3) → Fin 3) {r : ℕ} (h3 : 3 * r + 2 < L) :
    tripleBlockSum L (applyTripleChoicesOn L w₀ T c) r = tripleBlockSum L w₀ r := by
  unfold tripleBlockSum applyTripleChoicesOn applyTripleChoices
  have hrL : r < L / 3 := by omega
  simp only [h3, ↓reduceDIte, show (3 * r) / 3 = r by omega, show (3 * r + 1) / 3 = r by omega,
    show (3 * r + 2) / 3 = r by omega, hrL, ↓reduceDIte]
  by_cases hact : isActiveTripleB L w₀ r = true
  · simp only [hact, ↓reduceIte, show (3 * r) % 3 = 0 by omega,
      show (3 * r + 1) % 3 = 1 by omega, show (3 * r + 2) % 3 = 2 by omega]
    generalize hcr : (if ⟨r, hrL⟩ ∈ T then c ⟨r, hrL⟩ else 0) = j
    rcases (activeTriple_blockSum_eq_one_or_two hact).2 with hs1 | hs2
    · rw [hs1]; simp only [↓reduceIte]; simp only [tripleBlockSum, h3, ↓reduceDIte] at hs1
      fin_cases j <;> (simp; exact hs1.symm)
    · rw [hs2]; simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; simp only [tripleBlockSum, h3, ↓reduceDIte] at hs2
      fin_cases j <;> (simp; exact hs2.symm)
  · simp [hact]

lemma tripleOnesBefore_applyTripleChoicesOn {L : ℕ} {w₀ : Fin L → Bool}
    (T : Finset (Fin (L / 3))) (c : Fin (L / 3) → Fin 3) (r : ℕ) (hr : 3 * r ≤ L) :
    tripleOnesBefore L (applyTripleChoicesOn L w₀ T c) r = tripleOnesBefore L w₀ r := by
  induction r with
  | zero => simp [tripleOnesBefore, onesTotal]
  | succ m ih =>
    have hblk : ∀ (f : Fin L → Bool),
        tripleOnesBefore L f (m + 1) = tripleOnesBefore L f m + tripleBlockSum L f m := by
      intro f; unfold tripleOnesBefore
      rw [show 3 * (m + 1) = (3 * m + 2) + 1 by omega, onesTotal_succ, onesTotal_succ, onesTotal_succ]
      unfold tripleBlockSum; have hlt : 3 * m + 2 < L := by omega
      simp only [hlt, ↓reduceDIte, extendWord, show 3 * m < L by omega, show 3 * m + 1 < L by omega]
      cases f ⟨3 * m, by omega⟩ <;> cases f ⟨3 * m + 1, by omega⟩ <;> cases f ⟨3 * m + 2, hlt⟩ <;> simp [Nat.add_assoc]
    rw [hblk, hblk, ih (by omega), applyTripleChoicesOn_sum3 T c (by omega)]

lemma isActiveTripleB_applyTripleChoicesOn {L : ℕ} {w₀ : Fin L → Bool}
    (T : Finset (Fin (L / 3))) (c : Fin (L / 3) → Fin 3) (r : ℕ) :
    isActiveTripleB L (applyTripleChoicesOn L w₀ T c) r = isActiveTripleB L w₀ r := by
  by_cases h3 : 3 * r + 2 < L
  · have hs := applyTripleChoicesOn_sum3 (w₀ := w₀) T c h3
    have ha := tripleOnesBefore_applyTripleChoicesOn (w₀ := w₀) T c r (by omega)
    unfold isActiveTripleB; simp only [h3, ↓reduceDIte]
    unfold tripleBlockSum at hs; simp only [h3, ↓reduceDIte] at hs; rw [hs, ha]
  · simp [isActiveTripleB, h3]

lemma ballotValidH_applyTripleChoices {L : ℕ} {w₀ : Fin L → Bool} (hw₀ : w₀ ∈ canonBallotWords3 L)
    (c : Fin (L / 3) → Fin 3) :
    ballotValidH 1 1 L (applyTripleChoices L w₀ c) := by
  have hval : ballotValidH 1 1 L w₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hw₀).1).2
  have happ : applyTripleChoices L w₀ c = applyTripleChoicesOn L w₀ Finset.univ c := by
    ext i; simp [applyTripleChoicesOn]
  rw [happ]; intro t; let k := (t.1 + 1) / 3
  have hbase : onesTotal (3 * k) (extendWord L (applyTripleChoicesOn L w₀ Finset.univ c)) =
      tripleOnesBefore L w₀ k := tripleOnesBefore_applyTripleChoicesOn Finset.univ c k (by omega)
  by_cases hdiv : (t.1 + 1) % 3 = 0
  · have ht_eq : t.1 + 1 = 3 * k := by omega
    have hv := hval t; rw [ht_eq] at hv ⊢; rw [hbase]; exact hv
  · by_cases hk_lt : 3 * k + 2 < L
    · have hkL : k < L / 3 := by omega
      by_cases hact : isActiveTripleB L w₀ k = true
      · have hact' := hact; unfold isActiveTripleB at hact'
        simp only [hk_lt, ↓reduceDIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq] at hact'
        simp only [Nat.mul_one]
        rcases hact' with ⟨_, hpow2⟩ | ⟨hs2, hpow1⟩
        · have hle : tripleOnesBefore L w₀ k ≤
              onesTotal (t.1 + 1) (extendWord L (applyTripleChoicesOn L w₀ Finset.univ c)) := by
            rw [← hbase]; unfold onesTotal
            exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
          exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega))
            (lt_of_lt_of_le hpow2 (Nat.pow_le_pow_right (by decide) hle))
        · have hs_eq : tripleBlockSum L w₀ k = 2 := by unfold tripleBlockSum; simp [hk_lt, hs2]
          rcases (by omega : (t.1 + 1) % 3 = 1 ∨ (t.1 + 1) % 3 = 2) with hrem1 | hrem2
          · have ht1 : t.1 + 1 = 3 * k + 1 := by omega
            have hle : tripleOnesBefore L w₀ k ≤
                onesTotal (3 * k + 1) (extendWord L (applyTripleChoicesOn L w₀ Finset.univ c)) := by
              rw [← hbase]; unfold onesTotal
              exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
            rw [ht1]; exact lt_of_lt_of_le hpow1 (Nat.pow_le_pow_right (by decide) hle)
          · have ht2 : t.1 + 1 = 3 * k + 2 := by omega
            have hge1 : tripleOnesBefore L w₀ k + 1 ≤
                onesTotal (3 * k + 2) (extendWord L (applyTripleChoicesOn L w₀ Finset.univ c)) := by
              have h0 : extendWord L (applyTripleChoicesOn L w₀ Finset.univ c) (3 * k) =
                  applyTripleChoicesOn L w₀ Finset.univ c ⟨3 * k, by omega⟩ := by simp [extendWord, show 3 * k < L by omega]
              have h1 : extendWord L (applyTripleChoicesOn L w₀ Finset.univ c) (3 * k + 1) =
                  applyTripleChoicesOn L w₀ Finset.univ c ⟨3 * k + 1, by omega⟩ := by simp [extendWord, show 3 * k + 1 < L by omega]
              rw [onesTotal_succ, onesTotal_succ, hbase, h0, h1]
              unfold applyTripleChoicesOn applyTripleChoices
              simp only [show (3 * k) / 3 = k by omega, show (3 * k + 1) / 3 = k by omega, hkL,
                ↓reduceDIte, hact, ↓reduceIte, hs_eq, show (2 : ℕ) ≠ 1 by decide,
                show (3 * k) % 3 = 0 by omega, show (3 * k + 1) % 3 = 1 by omega, Finset.mem_univ]
              have hcv_lt : (c ⟨k, hkL⟩).1 < 3 := (c ⟨k, hkL⟩).2
              interval_cases hcv : (c ⟨k, hkL⟩).1 <;> simp_all
            rw [ht2]
            calc 2 ^ (3 * k + 2) = 2 * 2 ^ (3 * k + 1) := by rw [pow_succ, mul_comm]
              _ < 2 * 3 ^ tripleOnesBefore L w₀ k := by nlinarith
              _ ≤ 3 ^ (tripleOnesBefore L w₀ k + 1) := by rw [pow_succ]; nlinarith [Nat.one_le_pow (tripleOnesBefore L w₀ k) 3 (by decide)]
              _ ≤ 3 ^ onesTotal (3 * k + 2) _ := Nat.pow_le_pow_right (by decide) hge1
      · have hb : onesTotal (3 * k) (extendWord L (applyTripleChoicesOn L w₀ Finset.univ c)) =
            onesTotal (3 * k) (extendWord L w₀) := hbase
        have heq_o : onesTotal (t.1 + 1) (extendWord L (applyTripleChoicesOn L w₀ Finset.univ c)) =
            onesTotal (t.1 + 1) (extendWord L w₀) := by
          rcases (by omega : (t.1 + 1) % 3 = 1 ∨ (t.1 + 1) % 3 = 2) with hrem1 | hrem2
          · rw [show t.1 + 1 = 3 * k + 1 by omega, onesTotal_succ, onesTotal_succ, hb]
            simp [extendWord, show 3 * k < L by omega, applyTripleChoicesOn, applyTripleChoices,
              show (3 * k) / 3 = k by omega, hkL, hact]
          · rw [show t.1 + 1 = 3 * k + 2 by omega, onesTotal_succ, onesTotal_succ, onesTotal_succ, onesTotal_succ, hb]
            simp [extendWord, show 3 * k < L by omega, show 3 * k + 1 < L by omega,
              applyTripleChoicesOn, applyTripleChoices, show (3 * k) / 3 = k by omega,
              show (3 * k + 1) / 3 = k by omega, hkL, hact]
        rw [heq_o]; exact hval t
    · have hb : onesTotal (3 * k) (extendWord L (applyTripleChoicesOn L w₀ Finset.univ c)) =
          onesTotal (3 * k) (extendWord L w₀) := hbase
      have hnot : ¬ (k < L / 3) := by omega
      have heq_o : onesTotal (t.1 + 1) (extendWord L (applyTripleChoicesOn L w₀ Finset.univ c)) =
          onesTotal (t.1 + 1) (extendWord L w₀) := by
        rcases (by omega : (t.1 + 1) % 3 = 1 ∨ (t.1 + 1) % 3 = 2) with hrem1 | hrem2
        · rw [show t.1 + 1 = 3 * k + 1 by omega, onesTotal_succ, onesTotal_succ, hb]
          simp [extendWord, show 3 * k < L by omega, applyTripleChoicesOn, applyTripleChoices,
            show (3 * k) / 3 = k by omega, hnot]
        · rw [show t.1 + 1 = 3 * k + 2 by omega, onesTotal_succ, onesTotal_succ, onesTotal_succ, onesTotal_succ, hb]
          simp [extendWord, show 3 * k < L by omega, show 3 * k + 1 < L by omega,
            applyTripleChoicesOn, applyTripleChoices, show (3 * k) / 3 = k by omega,
            show (3 * k + 1) / 3 = k by omega, hnot]
      rw [heq_o]; exact hval t

lemma canonWord3_applyTripleChoices {L : ℕ} {w₀ : Fin L → Bool} (hw₀ : w₀ ∈ canonBallotWords3 L)
    (c : Fin (L / 3) → Fin 3) : canonWord3 L (applyTripleChoices L w₀ c) = w₀ := by
  have hcanon : canonWord3 L w₀ = w₀ := (Finset.mem_filter.mp hw₀).2
  have happ : applyTripleChoices L w₀ c = applyTripleChoicesOn L w₀ Finset.univ c := by
    ext i; simp [applyTripleChoicesOn]
  ext i; let r := i.1 / 3
  by_cases h3 : 3 * r + 2 < L
  · have hact_eq := happ ▸ isActiveTripleB_applyTripleChoicesOn (w₀ := w₀) Finset.univ c r
    have hsum_eq := happ ▸ applyTripleChoicesOn_sum3 (w₀ := w₀) Finset.univ c h3
    by_cases hact : isActiveTripleB L w₀ r = true
    · unfold canonWord3; simp only [show i.1 / 3 = r by rfl, hact_eq, hact, ↓reduceIte, h3, ↓reduceDIte]
      have hc := congrFun hcanon i; unfold canonWord3 at hc
      simp only [show i.1 / 3 = r by rfl, hact, ↓reduceIte, h3, ↓reduceDIte] at hc
      have hse : (if applyTripleChoices L w₀ c ⟨3 * r, by omega⟩ then 1 else 0) +
          (if applyTripleChoices L w₀ c ⟨3 * r + 1, by omega⟩ then 1 else 0) +
          (if applyTripleChoices L w₀ c ⟨3 * r + 2, h3⟩ then 1 else 0) =
          (if w₀ ⟨3 * r, by omega⟩ then 1 else 0) +
          (if w₀ ⟨3 * r + 1, by omega⟩ then 1 else 0) +
          (if w₀ ⟨3 * r + 2, h3⟩ then 1 else 0) := by simpa [tripleBlockSum, h3] using hsum_eq
      rw [hse]; exact hc
    · have hactf : isActiveTripleB L w₀ r = false := Bool.eq_false_iff.mpr hact
      simp [canonWord3, show i.1 / 3 = r by rfl, hact_eq, hactf, applyTripleChoices, show r < L / 3 by omega]
  · simp [canonWord3, show i.1 / 3 = r by rfl, isActiveTripleB, h3, applyTripleChoices, show ¬(r < L / 3) by omega]

lemma fiberFinset3_eq_image_choicesSupported {L : ℕ} {w₀ : Fin L → Bool}
    (hw₀ : w₀ ∈ canonBallotWords3 L) :
    fiberFinset3 L w₀ = (choicesSupported (activeTripleSet L w₀)).image (applyTripleChoices L w₀) := by
  ext w; simp only [fiberFinset3, choicesSupported, Finset.mem_filter, ballotWords,
    Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨_, hcw⟩
    let c : Fin (L / 3) → Fin 3 := fun r =>
      if hr : isActiveTripleB L w₀ r.1 = true then
        let h3 := (activeTriple_blockSum_eq_one_or_two hr).1
        if tripleBlockSum L w₀ r.1 = 1 then
          if w ⟨3 * r.1, by omega⟩ then 0 else if w ⟨3 * r.1 + 1, by omega⟩ then 1 else 2
        else if !w ⟨3 * r.1 + 2, h3⟩ then 0 else if !w ⟨3 * r.1 + 1, by omega⟩ then 1 else 2
      else 0
    refine ⟨c, fun r hr => ?_, ?_⟩
    · simp [c, show isActiveTripleB L w₀ r.1 ≠ true from fun ha => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)]
    · ext i; let r := i.1 / 3
      by_cases hr : r < L / 3
      · have h3 : 3 * r + 2 < L := by omega
        by_cases hact : isActiveTripleB L w₀ r = true
        · have hc_i := congrFun hcw i
          have hsum_eq : tripleBlockSum L w r = tripleBlockSum L w₀ r := by
            rw [← hcw]; unfold tripleBlockSum; simp only [h3, ↓reduceDIte]; exact (canonWord3_sum3 w h3).symm
          have hm : i.1 % 3 = 0 ∨ i.1 % 3 = 1 ∨ i.1 % 3 = 2 := by omega
          unfold applyTripleChoices; simp only [show i.1 / 3 = r by rfl, hr, ↓reduceDIte, hact, ↓reduceIte, c]
          rcases (activeTriple_blockSum_eq_one_or_two hact).2 with hs1 | hs2
          · have hsum_w : (if w ⟨3 * r, by omega⟩ then 1 else 0) + (if w ⟨3 * r + 1, by omega⟩ then 1 else 0) +
                (if w ⟨3 * r + 2, h3⟩ then 1 else 0) = 1 := by
              have hs' := hsum_eq; rw [hs1] at hs'; simpa [tripleBlockSum, h3] using hs'
            simp only [hs1, ↓reduceIte]
            rcases hm with hm0 | hm1 | hm2
            · have hi0 : i = ⟨3 * r, by omega⟩ := Fin.ext (by dsimp [r]; omega)
              simp only [hm0]; conv_rhs => rw [hi0]
              cases hb0 : w ⟨3 * r, by omega⟩ <;> cases hb1 : w ⟨3 * r + 1, by omega⟩ <;> cases hb2 : w ⟨3 * r + 2, h3⟩ <;> simp_all
            · have hi1 : i = ⟨3 * r + 1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
              simp only [hm1]; conv_rhs => rw [hi1]
              cases hb0 : w ⟨3 * r, by omega⟩ <;> cases hb1 : w ⟨3 * r + 1, by omega⟩ <;> cases hb2 : w ⟨3 * r + 2, h3⟩ <;> simp_all
            · have hi2 : i = ⟨3 * r + 2, h3⟩ := Fin.ext (by dsimp [r]; omega)
              simp only [hm2]; conv_rhs => rw [hi2]
              cases hb0 : w ⟨3 * r, by omega⟩ <;> cases hb1 : w ⟨3 * r + 1, by omega⟩ <;> cases hb2 : w ⟨3 * r + 2, h3⟩ <;> simp_all
          · have hsum_w : (if w ⟨3 * r, by omega⟩ then 1 else 0) + (if w ⟨3 * r + 1, by omega⟩ then 1 else 0) +
                (if w ⟨3 * r + 2, h3⟩ then 1 else 0) = 2 := by
              have hs' := hsum_eq; rw [hs2] at hs'; simpa [tripleBlockSum, h3] using hs'
            simp only [hs2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
            rcases hm with hm0 | hm1 | hm2
            · have hi0 : i = ⟨3 * r, by omega⟩ := Fin.ext (by dsimp [r]; omega)
              simp only [hm0]; conv_rhs => rw [hi0]
              cases hb0 : w ⟨3 * r, by omega⟩ <;> cases hb1 : w ⟨3 * r + 1, by omega⟩ <;> cases hb2 : w ⟨3 * r + 2, h3⟩ <;> simp_all
            · have hi1 : i = ⟨3 * r + 1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
              simp only [hm1]; conv_rhs => rw [hi1]
              cases hb0 : w ⟨3 * r, by omega⟩ <;> cases hb1 : w ⟨3 * r + 1, by omega⟩ <;> cases hb2 : w ⟨3 * r + 2, h3⟩ <;> simp_all
            · have hi2 : i = ⟨3 * r + 2, h3⟩ := Fin.ext (by dsimp [r]; omega)
              simp only [hm2]; conv_rhs => rw [hi2]
              cases hb0 : w ⟨3 * r, by omega⟩ <;> cases hb1 : w ⟨3 * r + 1, by omega⟩ <;> cases hb2 : w ⟨3 * r + 2, h3⟩ <;> simp_all
        · have hc_i := congrFun hcw i; have hactf : isActiveTripleB L w₀ r = false := Bool.eq_false_iff.mpr hact
          have hactw : isActiveTripleB L w r = false := by rw [← isActiveTripleB_canonWord3 w r, hcw, hactf]
          unfold canonWord3 at hc_i; simp only [show i.1 / 3 = r by rfl, hactw, Bool.false_eq_true, ↓reduceIte] at hc_i
          simp [applyTripleChoices, show i.1 / 3 = r by rfl, hr, hactf, hc_i]
      · have hc_i := congrFun hcw i
        have hactw : isActiveTripleB L w r = false := by simp [isActiveTripleB, show ¬(3 * r + 2 < L) by omega]
        unfold canonWord3 at hc_i; simp only [show i.1 / 3 = r by rfl, hactw, Bool.false_eq_true, ↓reduceIte] at hc_i
        simp [applyTripleChoices, show i.1 / 3 = r by rfl, hr, hc_i]
  · rintro ⟨c, _, rfl⟩; exact ⟨ballotValidH_applyTripleChoices hw₀ c, canonWord3_applyTripleChoices hw₀ c⟩

lemma applyTripleChoices_injOn {L : ℕ} {w₀ : Fin L → Bool} :
    Set.InjOn (applyTripleChoices L w₀) (choicesSupported (activeTripleSet L w₀)) := by
  intro c₁ hc₁ c₂ hc₂ heq; funext r
  by_cases hact : r ∈ activeTripleSet L w₀
  · have hactB : isActiveTripleB L w₀ r.1 = true := (Finset.mem_filter.mp hact).2
    have h3 := (activeTriple_blockSum_eq_one_or_two hactB).1
    have hblk0 := congrFun heq ⟨3 * r.1, by omega⟩
    have hblk1 := congrFun heq ⟨3 * r.1 + 1, by omega⟩
    have hblk2 := congrFun heq ⟨3 * r.1 + 2, h3⟩
    unfold applyTripleChoices at hblk0 hblk1 hblk2
    simp only [show (3 * r.1) / 3 = r.1 by omega, show (3 * r.1 + 1) / 3 = r.1 by omega,
      show (3 * r.1 + 2) / 3 = r.1 by omega, r.2, ↓reduceDIte, hactB, ↓reduceIte,
      show (3 * r.1) % 3 = 0 by omega, show (3 * r.1 + 1) % 3 = 1 by omega, show (3 * r.1 + 2) % 3 = 2 by omega] at hblk0 hblk1 hblk2
    rcases (activeTriple_blockSum_eq_one_or_two hactB).2 with hs1 | hs2
    · simp only [hs1, ↓reduceIte] at hblk0 hblk1 hblk2
      have h1 := (c₁ r).2; have h2 := (c₂ r).2
      apply Fin.ext; interval_cases hcv1 : (c₁ r).1 <;> interval_cases hcv2 : (c₂ r).1 <;> simp_all
    · simp only [hs2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hblk0 hblk1 hblk2
      have h1 := (c₁ r).2; have h2 := (c₂ r).2
      apply Fin.ext; interval_cases hcv1 : (c₁ r).1 <;> interval_cases hcv2 : (c₂ r).1 <;> simp_all
  · exact ((Finset.mem_filter.mp hc₁).2 r hact).trans ((Finset.mem_filter.mp hc₂).2 r hact).symm

theorem fiberFinset3_card {L : ℕ} {w₀ : Fin L → Bool} (hw₀ : w₀ ∈ canonBallotWords3 L) :
    (fiberFinset3 L w₀).card = 3 ^ (activeTripleSet L w₀).card := by
  rw [fiberFinset3_eq_image_choicesSupported hw₀, Finset.card_image_of_injOn applyTripleChoices_injOn, card_choicesSupported]

/-! ## 2. Exact `3`-Block Lift & `swap3Avg` Low-Pass Fejér `cellTV` Bound (`Novel N18`) -/

/-- Exact `ZMod (2 ^ L)` shift caused by setting active triple `r` of `w₀` to choice `j : Fin 3`. -/
noncomputable def tripleShiftZMod (L : ℕ) (w₀ : Fin L → Bool) (r : Fin (L / 3)) (j : Fin 3) :
    ZMod (2 ^ L) :=
  let a := tripleOnesBefore L w₀ r.1; let inv3 := inv3ZMod L
  let Δ₁ := ((2 : ZMod (2 ^ L)) ^ (3 * r.1)) * inv3 ^ (a + 1)
  let Δ₂ := ((2 : ZMod (2 ^ L)) ^ (3 * r.1)) * inv3 ^ (a + 2)
  if tripleBlockSum L w₀ r.1 = 1 then match j.1 with | 0 => 0 | 1 => -Δ₁ | _ => -3 * Δ₁
  else match j.1 with | 0 => 0 | 1 => -2 * Δ₂ | _ => -5 * Δ₂

private lemma flipAdjPair_lift_shift (L p : ℕ) (u u' : Fin L → Bool) (hp : p + 1 < L)
    (hu0 : u ⟨p, by omega⟩ = true) (hu1 : u ⟨p + 1, hp⟩ = false)
    (hu' : u' = fun i => if i.1 = p then false else if i.1 = p + 1 then true else u i) :
    wordLift L (extendWord L u') =
      wordLift L (extendWord L u) - (inv3ZMod L) ^ (onesTotal p (extendWord L u) + 1) * (2 : ZMod (2 ^ L)) ^ p := by
  have hflip : extendWord L u' = flipAdjPair p (extendWord L u) := by
    subst hu'; funext i; by_cases hiL : i < L
    · simp only [extendWord, hiL, ↓reduceDIte, flipAdjPair]
    · simp [extendWord, hiL, flipAdjPair, show i ≠ p by omega, show i ≠ p + 1 by omega]
  have hdvd : ∀ v : Fin L → Bool,
      2 ^ (L + 0) ∣ 3 ^ onesTotal L (extendWord L v) * (wordLift L (extendWord L v)).val + wordC L (extendWord L v) :=
    fun v => by rw [add_zero, ← ZMod.natCast_eq_zero_iff]; exact wordLift_linear_eq_zero L (extendWord L v)
  have hstep := adjacent_pair_flip_wordC_and_two_adic_lift_step L 0 p (extendWord L u) hp
    (by simp [extendWord, show p < L by omega, hu0]) (by simp [extendWord, hp, hu1])
    (wordLift L (extendWord L u)).val (wordLift L (extendWord L u')).val (hdvd u) (hflip ▸ hdvd u')
  have hlin := hstep.2.2.2; rw [add_zero, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hlin
  have hones : onesTotal L (extendWord L u) = onesTotal p (extendWord L u) + 1 + onesAfter L (extendWord L u) (p + 1) := by
    have hset : Finset.range L = Finset.range p ∪ {p} ∪ {p + 1} ∪ Finset.Ioo (p + 1) L := by
      ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ioo]; omega
    unfold onesTotal onesAfter; rw [hset, Finset.filter_union, Finset.filter_union, Finset.filter_union]
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · simp [extendWord, show p < L by omega, hp, hu0, hu1, Finset.filter_singleton]
    all_goals
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ioo] at h1 h2
      omega
  have hmul := congrArg ((inv3ZMod L) ^ (onesTotal L (extendWord L u)) * ·) hlin
  have hlhs : (inv3ZMod L) ^ onesTotal L (extendWord L u) *
      ((3 : ZMod (2 ^ L)) ^ onesTotal L (extendWord L u) * (wordLift L (extendWord L u') - wordLift L (extendWord L u))) =
      wordLift L (extendWord L u') - wordLift L (extendWord L u) := by
    rw [← mul_assoc, mul_comm ((inv3ZMod L) ^ _), inv3_pow_cancel, one_mul]
  have hrhs : (inv3ZMod L) ^ onesTotal L (extendWord L u) *
      (-(((3 ^ onesAfter L (extendWord L u) (p + 1) * 2 ^ p : ℕ) : ZMod (2 ^ L)))) =
      -((inv3ZMod L) ^ (onesTotal p (extendWord L u) + 1) * (2 : ZMod (2 ^ L)) ^ p) := by
    rw [hones, pow_add]; push_cast
    have hc : (inv3ZMod L) ^ onesAfter L (extendWord L u) (p + 1) *
        (3 : ZMod (2 ^ L)) ^ onesAfter L (extendWord L u) (p + 1) = 1 := by rw [mul_comm, inv3_pow_cancel]
    calc _ = -((inv3ZMod L) ^ (onesTotal p (extendWord L u) + 1) *
            ((inv3ZMod L) ^ onesAfter L (extendWord L u) (p + 1) * (3 : ZMod (2 ^ L)) ^ onesAfter L (extendWord L u) (p + 1)) *
            (2 : ZMod (2 ^ L)) ^ p) := by ring
      _ = _ := by rw [hc, mul_one]
  rw [hlhs, hrhs] at hmul; rw [sub_eq_iff_eq_add.mp hmul]; ring

lemma wordLift_applyTripleChoicesOn_eq {L : ℕ} {w₀ : Fin L → Bool} (hw₀ : w₀ ∈ canonBallotWords3 L)
    (c : Fin (L / 3) → Fin 3) {T : Finset (Fin (L / 3))} (hT : T ⊆ activeTripleSet L w₀) :
    wordLift L (extendWord L (applyTripleChoicesOn L w₀ T c)) =
      wordLift L (extendWord L w₀) + ∑ r ∈ T, tripleShiftZMod L w₀ r (c r) := by
  have hcanon : canonWord3 L w₀ = w₀ := (Finset.mem_filter.mp hw₀).2
  induction T using Finset.induction_on with
  | empty =>
    have happ0 : applyTripleChoicesOn L w₀ ∅ c = w₀ := by
      ext i; let r := i.1 / 3; by_cases hr : r < L / 3
      · by_cases hact : isActiveTripleB L w₀ r = true
        · have h3 := (activeTriple_blockSum_eq_one_or_two hact).1
          have hcblk := canonWord3_active_block hcanon hact
          have hm : i.1 % 3 = 0 ∨ i.1 % 3 = 1 ∨ i.1 % 3 = 2 := by omega
          unfold applyTripleChoicesOn applyTripleChoices
          simp only [show i.1 / 3 = r by rfl, hr, ↓reduceDIte, hact, ↓reduceIte, Finset.notMem_empty]
          rcases (activeTriple_blockSum_eq_one_or_two hact).2 with hs1 | hs2
          · simp only [hs1, ↓reduceIte]; rcases hcblk.1 hs1 with ⟨b0, b1, b2⟩
            rcases hm with hm | hm | hm
            · rw [show i = ⟨3 * r, by omega⟩ from Fin.ext (by dsimp [r]; omega), b0]; simp
            · rw [show i = ⟨3 * r + 1, by omega⟩ from Fin.ext (by dsimp [r]; omega), b1]; simp
            · rw [show i = ⟨3 * r + 2, h3⟩ from Fin.ext (by dsimp [r]; omega), b2]; simp
          · simp only [hs2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; rcases hcblk.2 hs2 with ⟨b0, b1, b2⟩
            rcases hm with hm | hm | hm
            · rw [show i = ⟨3 * r, by omega⟩ from Fin.ext (by dsimp [r]; omega), b0]; simp
            · rw [show i = ⟨3 * r + 1, by omega⟩ from Fin.ext (by dsimp [r]; omega), b1]; simp
            · rw [show i = ⟨3 * r + 2, h3⟩ from Fin.ext (by dsimp [r]; omega), b2]; simp
        · simp [applyTripleChoicesOn, applyTripleChoices, show i.1 / 3 = r by rfl, hr, Bool.eq_false_iff.mpr hact]
      · simp [applyTripleChoicesOn, applyTripleChoices, show i.1 / 3 = r by rfl, hr]
    rw [happ0]; simp
  | insert r T hrT ih =>
    have hr_act : r ∈ activeTripleSet L w₀ := hT (Finset.mem_insert_self r T)
    have hr_actB : isActiveTripleB L w₀ r.1 = true := (Finset.mem_filter.mp hr_act).2
    have h3 : 3 * r.1 + 2 < L := (activeTriple_blockSum_eq_one_or_two hr_actB).1
    let u := applyTripleChoicesOn L w₀ T c; let u' := applyTripleChoicesOn L w₀ (insert r T) c
    have hu_base : onesTotal (3 * r.1) (extendWord L u) = tripleOnesBefore L w₀ r.1 :=
      tripleOnesBefore_applyTripleChoicesOn T c r.1 (by omega)
    have hcblk := canonWord3_active_block hcanon hr_actB
    have hu_bits : ∀ k (hk : k < L), k / 3 = r.1 → u ⟨k, hk⟩ = w₀ ⟨k, hk⟩ := by
      intro k hk hdiv
      unfold u applyTripleChoicesOn applyTripleChoices
      simp only [hdiv, r.2, ↓reduceDIte, show (⟨r.1, r.2⟩ : Fin (L / 3)) = r from rfl, hrT, ↓reduceIte, hr_actB]
      rcases (activeTriple_blockSum_eq_one_or_two hr_actB).2 with hs1 | hs2
      · simp only [hs1, ↓reduceIte]; rcases hcblk.1 hs1 with ⟨b0, b1, b2⟩
        rcases (by omega : k = 3 * r.1 ∨ k = 3 * r.1 + 1 ∨ k = 3 * r.1 + 2) with rfl | rfl | rfl
        · simp [b0]
        · simp [b1, show (3 * r.1 + 1) % 3 = 1 by omega]
        · simp [b2, show (3 * r.1 + 2) % 3 = 2 by omega]
      · simp only [hs2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; rcases hcblk.2 hs2 with ⟨b0, b1, b2⟩
        rcases (by omega : k = 3 * r.1 ∨ k = 3 * r.1 + 1 ∨ k = 3 * r.1 + 2) with rfl | rfl | rfl
        · simp [b0]
        · simp [b1, show (3 * r.1 + 1) % 3 = 1 by omega]
        · simp [b2, show (3 * r.1 + 2) % 3 = 2 by omega]
    have hdiff_coord : ∀ i : Fin L, i.1 / 3 ≠ r.1 → u' i = u i := by
      intro i hi; unfold u' u applyTripleChoicesOn applyTripleChoices
      by_cases hdiv : i.1 / 3 < L / 3
      · have hne : (⟨i.1 / 3, hdiv⟩ : Fin (L / 3)) ≠ r := fun h => hi (congrArg Fin.val h)
        simp [hdiv, Finset.mem_insert, hne]
      · simp [hdiv]
    have hu'_blk : ∀ k (hk : k < L), k / 3 = r.1 → u' ⟨k, hk⟩ =
        if tripleBlockSum L w₀ r.1 = 1 then decide (k % 3 = (c r).1) else decide (k % 3 ≠ 2 - (c r).1) := by
      intro k hk hdiv
      unfold u' applyTripleChoicesOn applyTripleChoices
      simp only [hdiv, r.2, ↓reduceDIte, show (⟨r.1, r.2⟩ : Fin (L / 3)) = r from rfl,
        Finset.mem_insert_self, ↓reduceIte, hr_actB]
    have hstep_r : wordLift L (extendWord L u') = wordLift L (extendWord L u) + tripleShiftZMod L w₀ r (c r) := by
      have h3inv : (3 : ZMod (2 ^ L)) * inv3ZMod L = 1 := three_inv3_cancel L
      rcases (activeTriple_blockSum_eq_one_or_two hr_actB).2 with hs1 | hs2
      · rcases hcblk.1 hs1 with ⟨hb0, hb1, hb2⟩
        have hu0 : u ⟨3 * r.1, by omega⟩ = true := (hu_bits _ (by omega) (by omega)).trans hb0
        have hu1 : u ⟨3 * r.1 + 1, by omega⟩ = false := (hu_bits _ (by omega) (by omega)).trans hb1
        have hu2 : u ⟨3 * r.1 + 2, h3⟩ = false := (hu_bits _ h3 (by omega)).trans hb2
        let u1 : Fin L → Bool := fun i => if i.1 = 3 * r.1 then false else if i.1 = 3 * r.1 + 1 then true else u i
        have hl1 : wordLift L (extendWord L u1) = wordLift L (extendWord L u) -
            (inv3ZMod L) ^ (tripleOnesBefore L w₀ r.1 + 1) * (2 : ZMod (2 ^ L)) ^ (3 * r.1) := by
          simpa [hu_base] using flipAdjPair_lift_shift L (3 * r.1) u u1 (by omega) hu0 hu1 rfl
        have hcv_lt : (c r).1 < 3 := (c r).2
        interval_cases hcv : (c r).1
        · have heq : u' = u := by
            ext i; by_cases hi : i.1 / 3 = r.1
            · rw [hu'_blk i.1 i.2 hi]; simp only [hs1, ↓reduceIte]
              rcases (by omega : i.1 = 3 * r.1 ∨ i.1 = 3 * r.1 + 1 ∨ i.1 = 3 * r.1 + 2) with h | h | h
              · rw [show i = ⟨3 * r.1, by omega⟩ from Fin.ext h, hu0]
                simp [show (3 * r.1) % 3 = 0 by omega]
              · rw [show i = ⟨3 * r.1 + 1, by omega⟩ from Fin.ext h, hu1]
                simp [show (3 * r.1 + 1) % 3 = 1 by omega]
              · rw [show i = ⟨3 * r.1 + 2, h3⟩ from Fin.ext h, hu2]
                simp [show (3 * r.1 + 2) % 3 = 2 by omega]
            · exact hdiff_coord i hi
          rw [heq]; unfold tripleShiftZMod; simp [hs1, hcv]
        · have heq : u' = u1 := by
            ext i; by_cases hi : i.1 / 3 = r.1
            · rw [hu'_blk i.1 i.2 hi]; simp only [hs1, ↓reduceIte]
              rcases (by omega : i.1 = 3 * r.1 ∨ i.1 = 3 * r.1 + 1 ∨ i.1 = 3 * r.1 + 2) with h | h | h
              · simp [u1, h, show (3 * r.1) % 3 = 0 by omega]
              · simp [u1, h, show (3 * r.1 + 1) % 3 = 1 by omega]
              · rw [show i = ⟨3 * r.1 + 2, h3⟩ from Fin.ext h]; simp [u1, hu2, show (3 * r.1 + 2) % 3 = 2 by omega]
            · simp [u1, show i.1 ≠ 3 * r.1 by omega, show i.1 ≠ 3 * r.1 + 1 by omega, hdiff_coord i hi]
          rw [heq, hl1]; unfold tripleShiftZMod; simp only [hs1, ↓reduceIte, hcv]; ring
        · let u2 : Fin L → Bool := fun i => if i.1 = 3 * r.1 + 1 then false else if i.1 = 3 * r.1 + 2 then true else u1 i
          have hu1_1 : u1 ⟨3 * r.1 + 1, by omega⟩ = true := by simp [u1]
          have hu1_2 : u1 ⟨3 * r.1 + 2, h3⟩ = false := by simp [u1, hu2]
          have hones1 : onesTotal (3 * r.1 + 1) (extendWord L u1) = tripleOnesBefore L w₀ r.1 := by
            rw [onesTotal_succ]; simp only [extendWord, show 3 * r.1 < L by omega, ↓reduceDIte, u1, ↓reduceIte, Bool.false_eq_true, add_zero]
            rw [onesTotal_extendWord_congr u1 u (by omega) (by omega) (fun j hj => by simp [u1, show j ≠ 3 * r.1 by omega, show j ≠ 3 * r.1 + 1 by omega]), hu_base]
          have hl2 := flipAdjPair_lift_shift L (3 * r.1 + 1) u1 u2 h3 hu1_1 hu1_2 rfl
          rw [hones1, hl1] at hl2
          have heq : u' = u2 := by
            ext i; by_cases hi : i.1 / 3 = r.1
            · rw [hu'_blk i.1 i.2 hi]; simp only [hs1, ↓reduceIte]
              rcases (by omega : i.1 = 3 * r.1 ∨ i.1 = 3 * r.1 + 1 ∨ i.1 = 3 * r.1 + 2) with h | h | h
              · simp [u2, u1, h]
              · simp [u2, h, show (3 * r.1 + 1) % 3 = 1 by omega]
              · simp [u2, h, show (3 * r.1 + 2) % 3 = 2 by omega]
            · simp [u2, u1, show i.1 ≠ 3 * r.1 by omega, show i.1 ≠ 3 * r.1 + 1 by omega, show i.1 ≠ 3 * r.1 + 2 by omega, hdiff_coord i hi]
          rw [heq, hl2]; unfold tripleShiftZMod; simp only [hs1, ↓reduceIte, hcv]
          rw [show 3 * r.1 + 1 = (3 * r.1) + 1 by omega, pow_succ]; ring
      · rcases hcblk.2 hs2 with ⟨hb0, hb1, hb2⟩
        have hu0 : u ⟨3 * r.1, by omega⟩ = true := (hu_bits _ (by omega) (by omega)).trans hb0
        have hu1 : u ⟨3 * r.1 + 1, by omega⟩ = true := (hu_bits _ (by omega) (by omega)).trans hb1
        have hu2 : u ⟨3 * r.1 + 2, h3⟩ = false := (hu_bits _ h3 (by omega)).trans hb2
        let u1 : Fin L → Bool := fun i => if i.1 = 3 * r.1 + 1 then false else if i.1 = 3 * r.1 + 2 then true else u i
        have hones_u1 : onesTotal (3 * r.1 + 1) (extendWord L u) = tripleOnesBefore L w₀ r.1 + 1 := by
          rw [onesTotal_succ]; simp [extendWord, show 3 * r.1 < L by omega, hu0, hu_base]
        have hl1 : wordLift L (extendWord L u1) = wordLift L (extendWord L u) -
            (inv3ZMod L) ^ (tripleOnesBefore L w₀ r.1 + 2) * (2 : ZMod (2 ^ L)) ^ (3 * r.1 + 1) := by
          simpa [hones_u1] using flipAdjPair_lift_shift L (3 * r.1 + 1) u u1 h3 hu1 hu2 rfl
        have hcv_lt : (c r).1 < 3 := (c r).2
        interval_cases hcv : (c r).1
        · have heq : u' = u := by
            ext i; by_cases hi : i.1 / 3 = r.1
            · rw [hu'_blk i.1 i.2 hi]; simp only [hs2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
              rcases (by omega : i.1 = 3 * r.1 ∨ i.1 = 3 * r.1 + 1 ∨ i.1 = 3 * r.1 + 2) with h | h | h
              · rw [show i = ⟨3 * r.1, by omega⟩ from Fin.ext h, hu0]
                simp [show (3 * r.1) % 3 = 0 by omega]
              · rw [show i = ⟨3 * r.1 + 1, by omega⟩ from Fin.ext h, hu1]
                simp [show (3 * r.1 + 1) % 3 = 1 by omega]
              · rw [show i = ⟨3 * r.1 + 2, h3⟩ from Fin.ext h, hu2]
                simp [show (3 * r.1 + 2) % 3 = 2 by omega]
            · exact hdiff_coord i hi
          rw [heq]; unfold tripleShiftZMod; simp [hs2, hcv]
        · have heq : u' = u1 := by
            ext i; by_cases hi : i.1 / 3 = r.1
            · rw [hu'_blk i.1 i.2 hi]; simp only [hs2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
              rcases (by omega : i.1 = 3 * r.1 ∨ i.1 = 3 * r.1 + 1 ∨ i.1 = 3 * r.1 + 2) with h | h | h
              · rw [show i = ⟨3 * r.1, by omega⟩ from Fin.ext h]; simp [u1, hu0, show (3 * r.1) % 3 = 0 by omega]
              · simp [u1, h, show (3 * r.1 + 1) % 3 = 1 by omega]
              · simp [u1, h, show (3 * r.1 + 2) % 3 = 2 by omega]
            · simp [u1, show i.1 ≠ 3 * r.1 + 1 by omega, show i.1 ≠ 3 * r.1 + 2 by omega, hdiff_coord i hi]
          rw [heq, hl1]; unfold tripleShiftZMod; simp only [hs2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hcv]
          rw [show 3 * r.1 + 1 = (3 * r.1) + 1 by omega, pow_succ]; ring
        · let u2 : Fin L → Bool := fun i => if i.1 = 3 * r.1 then false else if i.1 = 3 * r.1 + 1 then true else u1 i
          have hu1_0 : u1 ⟨3 * r.1, by omega⟩ = true := by simp [u1, hu0]
          have hu1_1 : u1 ⟨3 * r.1 + 1, by omega⟩ = false := by simp [u1]
          have hones0 : onesTotal (3 * r.1) (extendWord L u1) = tripleOnesBefore L w₀ r.1 := by
            rw [onesTotal_extendWord_congr u1 u (by omega) (by omega) (fun j hj => by simp [u1, show j ≠ 3 * r.1 + 1 by omega, show j ≠ 3 * r.1 + 2 by omega]), hu_base]
          have hl2 := flipAdjPair_lift_shift L (3 * r.1) u1 u2 (by omega) hu1_0 hu1_1 rfl
          rw [hones0, hl1] at hl2
          have heq : u' = u2 := by
            ext i; by_cases hi : i.1 / 3 = r.1
            · rw [hu'_blk i.1 i.2 hi]; simp only [hs2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
              rcases (by omega : i.1 = 3 * r.1 ∨ i.1 = 3 * r.1 + 1 ∨ i.1 = 3 * r.1 + 2) with h | h | h
              · simp [u2, h, show (3 * r.1) % 3 = 0 by omega]
              · simp [u2, h, show (3 * r.1 + 1) % 3 = 1 by omega]
              · simp [u2, u1, h, show (3 * r.1 + 2) % 3 = 2 by omega]
            · simp [u2, u1, show i.1 ≠ 3 * r.1 by omega, show i.1 ≠ 3 * r.1 + 1 by omega, show i.1 ≠ 3 * r.1 + 2 by omega, hdiff_coord i hi]
          rw [heq, hl2]; unfold tripleShiftZMod; simp only [hs2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hcv]
          have hmul3 : inv3ZMod L ^ (tripleOnesBefore L w₀ r.1 + 1) =
              3 * inv3ZMod L ^ (tripleOnesBefore L w₀ r.1 + 2) := by
            calc inv3ZMod L ^ (tripleOnesBefore L w₀ r.1 + 1)
                = inv3ZMod L ^ (tripleOnesBefore L w₀ r.1 + 1) * (3 * inv3ZMod L) := by rw [h3inv, mul_one]
              _ = 3 * (inv3ZMod L ^ (tripleOnesBefore L w₀ r.1 + 1) * inv3ZMod L) := by ring
              _ = 3 * inv3ZMod L ^ (tripleOnesBefore L w₀ r.1 + 2) := by rw [← pow_succ]
          have h1 : inv3ZMod L ^ (tripleOnesBefore L w₀ r.1 + 1) * (2 : ZMod (2 ^ L)) ^ (3 * r.1) =
              (3 * inv3ZMod L ^ (tripleOnesBefore L w₀ r.1 + 2)) * (2 : ZMod (2 ^ L)) ^ (3 * r.1) :=
            congrArg (· * (2 : ZMod (2 ^ L)) ^ (3 * r.1)) hmul3
          have h2 : (2 : ZMod (2 ^ L)) ^ (3 * r.1 + 1) = (2 : ZMod (2 ^ L)) ^ (3 * r.1) * 2 := pow_succ _ _
          rw [h1, h2]; ring
    rw [Finset.sum_insert hrT, add_comm (tripleShiftZMod L w₀ r (c r)), ← add_assoc, hstep_r, ih (Finset.Subset.trans (Finset.subset_insert r T) hT)]

/-- Normalized `3`-block fiber probability distribution on `ZMod (2 ^ L)`. -/
noncomputable def fiberProb3 (L : ℕ) (w₀ : Fin L → Bool) : ZMod (2 ^ L) → ℝ :=
  fun x => (∑ w ∈ fiberFinset3 L w₀, if wordLift L (extendWord L w) = x then (1 : ℝ) else 0) /
    ((fiberFinset3 L w₀).card : ℝ)

/-- Per-block complex character average `(1/3) ∑_{j : Fin 3} eZMod L (ξ * tripleShiftZMod L w₀ r j)`. -/
noncomputable def tripleFactorC (L : ℕ) (w₀ : Fin L → Bool) (ξ : ZMod (2 ^ L)) (r : Fin (L / 3)) : ℂ :=
  (∑ j : Fin 3, eZMod L (ξ * tripleShiftZMod L w₀ r j)) / 3

/-- Non-Parseval `3`-block fiber-averaged Fourier envelope `swap3Avg L ξ`. -/
noncomputable def swap3Avg (L : ℕ) (ξ : ZMod (2 ^ L)) : ℝ :=
  ∑ w₀ ∈ canonBallotWords3 L, (((fiberFinset3 L w₀).card : ℝ) / ((ballotWords L).card : ℝ)) *
    ∏ r ∈ activeTripleSet L w₀, ‖tripleFactorC L w₀ ξ r‖

private lemma eZMod_sum_eq_prod3 {L : ℕ} {ι : Type*} [DecidableEq ι] (g : ι → ZMod (2 ^ L)) (S : Finset ι) :
    eZMod L (∑ r ∈ S, g r) = ∏ r ∈ S, eZMod L (g r) := by
  induction S using Finset.induction_on with
  | empty => simp [eZMod_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, eZMod_add, Finset.prod_insert ha, ih]

theorem dftZMod_fiberProb3_eq_prod {L : ℕ} {w₀ : Fin L → Bool} (hw₀ : w₀ ∈ canonBallotWords3 L)
    (ξ : ZMod (2 ^ L)) :
    dftZMod L (fiberProb3 L w₀) ξ =
      eZMod L (ξ * wordLift L (extendWord L w₀)) * ∏ r ∈ activeTripleSet L w₀, tripleFactorC L w₀ ξ r := by
  have hsum_x : dftZMod L (fiberProb3 L w₀) ξ = (1 / ((fiberFinset3 L w₀).card : ℂ)) *
      ∑ w ∈ fiberFinset3 L w₀, eZMod L (ξ * wordLift L (extendWord L w)) := by
    unfold dftZMod fiberProb3
    simp_rw [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast, div_mul_eq_mul_div, ← Finset.sum_div, one_mul]
    congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single (wordLift L (extendWord L w))]
    · simp
    · intro x _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_x, fiberFinset3_card hw₀, fiberFinset3_eq_image_choicesSupported hw₀,
    Finset.sum_image (fun a ha b hb heq => applyTripleChoices_injOn ha hb heq)]
  have hterm : ∀ c ∈ choicesSupported (activeTripleSet L w₀),
      eZMod L (ξ * wordLift L (extendWord L (applyTripleChoices L w₀ c))) =
        eZMod L (ξ * wordLift L (extendWord L w₀)) *
          ∏ r ∈ activeTripleSet L w₀, eZMod L (ξ * tripleShiftZMod L w₀ r (c r)) := by
    intro c hc
    have happ : applyTripleChoices L w₀ c = applyTripleChoicesOn L w₀ (activeTripleSet L w₀) c := by
      ext i; unfold applyTripleChoicesOn applyTripleChoices
      by_cases hdiv : i.1 / 3 < L / 3
      · by_cases hact : ⟨i.1 / 3, hdiv⟩ ∈ activeTripleSet L w₀
        · simp [hdiv, hact]
        · have hm := (Finset.mem_filter.mp hc).2 ⟨i.1 / 3, hdiv⟩ hact; simp [hdiv, hact, hm]
      · simp [hdiv]
    rw [happ, wordLift_applyTripleChoicesOn_eq hw₀ c (Finset.Subset.refl _), mul_add, eZMod_add,
      Finset.mul_sum, eZMod_sum_eq_prod3]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; unfold tripleFactorC; rw [prod_sum_fin3_div_three]
  push_cast; ring

theorem norm_dftZMod_fiberProb3_eq_prod {L : ℕ} {w₀ : Fin L → Bool} (hw₀ : w₀ ∈ canonBallotWords3 L)
    (ξ : ZMod (2 ^ L)) :
    ‖dftZMod L (fiberProb3 L w₀) ξ‖ = ∏ r ∈ activeTripleSet L w₀, ‖tripleFactorC L w₀ ξ r‖ := by
  rw [dftZMod_fiberProb3_eq_prod hw₀ ξ, norm_mul, norm_eZMod, one_mul, norm_prod]

theorem norm_dftZMod_ballotProbH_le_swap3Avg {L : ℕ}
    (hpos : 0 < ∑ y : ZMod (2 ^ L), ballotLiftIndH 1 1 L y) (ξ : ZMod (2 ^ L)) :
    ‖dftZMod L (ballotProbH 1 1 L) ξ‖ ≤ swap3Avg L ξ := by
  have hM_eq : (∑ y : ZMod (2 ^ L), ballotLiftIndH 1 1 L y) = ((ballotWords L).card : ℝ) := by
    unfold ballotLiftIndH ballotWords; rw [Finset.sum_comm]
    have h1 : ∀ w ∈ Finset.univ.filter (ballotValidH 1 1 L),
        (∑ y : ZMod (2 ^ L), if wordLift L (extendWord L w) = y then (1 : ℝ) else 0) = 1 := by
      intro w _; rw [Finset.sum_eq_single (wordLift L (extendWord L w))]
      · simp
      · intro y _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hB_posR : (0 : ℝ) < ((ballotWords L).card : ℝ) := hM_eq ▸ hpos
  have hw_eq : ∀ x : ZMod (2 ^ L), ballotProbH 1 1 L x =
      ∑ w₀ ∈ canonBallotWords3 L, (((fiberFinset3 L w₀).card : ℝ) / ((ballotWords L).card : ℝ)) * fiberProb3 L w₀ x := by
    intro x; unfold ballotProbH; rw [hM_eq]
    have hnum : ballotLiftIndH 1 1 L x =
        ∑ w₀ ∈ canonBallotWords3 L, ∑ w ∈ fiberFinset3 L w₀, if wordLift L (extendWord L w) = x then (1 : ℝ) else 0 := by
      unfold ballotLiftIndH; change ∑ w ∈ ballotWords L, _ = _
      rw [ballotWords_eq_biUnion_canon3 L, Finset.sum_biUnion]
      intro w₁ _ w₂ _ hne; exact fiberFinset3_disjoint_of_ne hne
    rw [hnum, Finset.sum_div]; refine Finset.sum_congr rfl fun w₀ hw₀ => ?_
    have hfpos : 0 < ((fiberFinset3 L w₀).card : ℝ) := by rw [fiberFinset3_card hw₀]; positivity
    unfold fiberProb3; field_simp [hB_posR.ne', hfpos.ne']
  have hdft_eq : dftZMod L (ballotProbH 1 1 L) ξ =
      ∑ w₀ ∈ canonBallotWords3 L, ((((fiberFinset3 L w₀).card : ℝ) / ((ballotWords L).card : ℝ) : ℝ) : ℂ) *
        dftZMod L (fiberProb3 L w₀) ξ := by
    unfold dftZMod; simp_rw [hw_eq, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₀ _ => by simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hdft_eq]
  calc _ ≤ ∑ w₀ ∈ canonBallotWords3 L,
          ‖((((fiberFinset3 L w₀).card : ℝ) / ((ballotWords L).card : ℝ) : ℝ) : ℂ) * dftZMod L (fiberProb3 L w₀) ξ‖ :=
          norm_sum_le _ _
    _ = swap3Avg L ξ := by
        unfold swap3Avg; refine Finset.sum_congr rfl fun w₀ hw₀ => ?_
        have hp_nn : 0 ≤ ((fiberFinset3 L w₀).card : ℝ) / ((ballotWords L).card : ℝ) := by positivity
        rw [norm_mul, Complex.norm_of_nonneg hp_nn, norm_dftZMod_fiberProb3_eq_prod hw₀]

theorem ballot_cellTV_le_swap3Avg {a L H R : ℕ}
    (ha : 1 ≤ a) (hH1 : 1 ≤ H) (hR : 2 ≤ R) (hRL : R ≤ 2 ^ L)
    (hHL : H + (2 ^ L + 3 ^ a - 1) / 3 ^ a + 1 ≤ 2 ^ L)
    (hpos : 0 < ∑ y : ZMod (2 ^ L), ballotLiftIndH 1 1 L y)
    (ε : ℝ) (hε_nn : 0 ≤ ε)
    (hcos : ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < R → swap3Avg L ξ ≤ ε) :
    cellTV a L (ballotProbH 1 1 L) ≤
      ((3 ^ a : ℝ) / 2) *
        (2 * (H : ℝ) / (2 ^ L : ℝ) + 1 / (2 ^ L : ℝ) + (2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) +
      (1 + (3 ^ a : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ)) * (R : ℝ) * ε := by
  refine cellTV_le_low_pass_fejer ha hH1 hR hRL hHL (ballotProbH 1 1 L)
    (ballotProbH_isProbWeight hpos) ε hε_nn fun ξ hne hdist => ?_
  exact (norm_dftZMod_ballotProbH_le_swap3Avg hpos ξ).trans (hcos ξ hne hdist)

end CollatzAnalytic.ThreeBlockSwapFourierCore

-- APAF Bioinformatics | ThreeBlockSwapFourierCore.lean | Approved | 2026-12-10