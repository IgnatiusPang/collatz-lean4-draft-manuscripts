/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzSynthesis.NarrowSpreadSwapBarrier
import CollatzAnalytic.MyhillDeltaTwoStructure
import CollatzAnalytic.MyhillPythagoreanSpread

/-!
# Barrier `B-64`: Aperiodic `Δ(w) = 2` & Strict Spread `< 4` Three-Letter Ghost Evading `CircularTwoSwap`

Formalizes the Side B obstruction on Direction #2 (`Δ(w) = 2`, strict spread `< 4` frontier):
even after forcing `00`-free and `1111`-free `{10, 110, 1110}` alphabet (`MyhillDeltaTwoStructure.lean`)
and exact Myhill flatness `Δ_k(w) = 2`:

1. **Concrete `29`-Bit Aperiodic Ghost (`wDelta2_29`):**
   `wDelta2_29` (`S = 29, A = 18`, `D = 2^29 - 3^18 = 149,450,423 > 2^27`, `wordC = 2,171,516,783`)
   simultaneously satisfies:
   - Exact Myhill dissonance `Δ_k(wDelta2_29) ≤ 2` for every `k < 29` (attaining `= 2`),
   - Strict rational cycle spread `< 4` (`∀ r₁ r₂ < 29, rotC wDelta2_29 r₁ < 4 * rotC wDelta2_29 r₂`),
   - Forbidden subwords `00`-free and `1111`-free,
   - Zero `CircularTwoSwap` rotations (`∀ r ∈ [1..28], 6 ≤ hammingDist w (rotateWordLeft r w)`),
   - Non-integrality `¬ (cycleDen wDelta2_29 ∣ shortcutWordDrift wDelta2_29)` (`ℤ[1/6]` ghost).
2. **Arbitrarily Long Narrow-Spread `Δ_k ≤ 2` Companion (`wSlipFamily`):**
   Pairs with `NarrowSpreadSwapBarrier` (`SpreadLe 61 20`, `< 4`, `2^27 < cycleDen w`) to show
   unbounded `Δ_k ≤ 2` rational cycle candidates evade both `CircularTwoSwap` and bounded-swap filters.
-/

namespace CollatzSynthesis.AperiodicDeltaTwoSpreadBarrier

open CollatzLean
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.MyhillPythagoreanSpread
open CollatzSynthesis.NarrowSpreadSwapBarrier

/-- `29`-bit `{10, 110, 1110}` word `"10111010101110101101101011010"` (`S = 29, A = 18`). -/
def wDelta2_29 : List Bool :=
  [true, false, true, true, true, false, true, false, true, false,
   true, true, true, false, true, false, true, true, false, true,
   true, false, true, false, true, true, false, true, false]

/-- Computable Boolean check that `w` has Myhill dissonance `≤ d` for all `1 ≤ k < w.length`. -/
def checkMaxMyhillDeltaLe (w : List Bool) (d : ℕ) : Bool :=
  (List.range w.length).all fun k =>
    (List.range w.length).all fun r₁ =>
      (List.range w.length).all fun r₂ =>
        decide (spanWeight (bitAt w) k r₁ ≤ spanWeight (bitAt w) k r₂ + d)

/-- Computable Boolean check for existence of a Myhill dissonance witness `= d`. -/
def checkExistsMyhillDeltaEq (w : List Bool) (d : ℕ) : Bool :=
  (List.range w.length).any fun k =>
    (List.range w.length).any fun r₁ =>
      (List.range w.length).any fun r₂ =>
        decide (spanWeight (bitAt w) k r₁ = spanWeight (bitAt w) k r₂ + d)

/-- Computable Boolean check that `rotC w r₁ < 4 * rotC w r₂` for all `r₁, r₂ < w.length`. -/
def checkStrictSpreadLtFour (w : List Bool) : Bool :=
  (List.range w.length).all fun r₁ =>
    (List.range w.length).all fun r₂ =>
      decide (rotC w r₁ < 4 * rotC w r₂)

/-- Computable Boolean check that every non-trivial rotation differs by at least `lb` bits. -/
def checkMinRotHammingGe (w : List Bool) (lb : ℕ) : Bool :=
  (List.range w.length).all fun r =>
    if r = 0 then true else decide (lb ≤ hammingDist w (rotateWordLeft r w))

/-- Computable Boolean check that `w` avoids `00` and `1111` cyclically. -/
def checkThreeLetterAlphabet (w : List Bool) : Bool :=
  (List.range w.length).all fun i =>
    !(bitAt w i == false && bitAt w (i + 1) == false) &&
    !(bitAt w i == true && bitAt w (i + 1) == true &&
      bitAt w (i + 2) == true && bitAt w (i + 3) == true)

theorem wDelta2_29_checks :
    wDelta2_29.length = 29 ∧
    shortcutOnes wDelta2_29 = 18 ∧
    2 ^ 27 < cycleDen wDelta2_29 ∧
    ¬ (cycleDen wDelta2_29 ∣ shortcutWordDrift wDelta2_29) ∧
    checkMaxMyhillDeltaLe wDelta2_29 2 = true ∧
    checkExistsMyhillDeltaEq wDelta2_29 2 = true ∧
    checkStrictSpreadLtFour wDelta2_29 = true ∧
    checkMinRotHammingGe wDelta2_29 6 = true ∧
    checkThreeLetterAlphabet wDelta2_29 = true := by
  decide

theorem checkMaxMyhillDeltaLe_sound {w : List Bool} {d : ℕ}
    (hc : checkMaxMyhillDeltaLe w d = true) :
    ∀ k r₁ r₂, k < w.length → r₁ < w.length → r₂ < w.length →
      spanWeight (bitAt w) k r₁ ≤ spanWeight (bitAt w) k r₂ + d := by
  intro k r₁ r₂ hk hr₁ hr₂
  unfold checkMaxMyhillDeltaLe at hc
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  exact hc k hk r₁ hr₁ r₂ hr₂

theorem checkExistsMyhillDeltaEq_sound {w : List Bool} {d : ℕ}
    (hc : checkExistsMyhillDeltaEq w d = true) :
    ∃ k r₁ r₂, k < w.length ∧ r₁ < w.length ∧ r₂ < w.length ∧
      spanWeight (bitAt w) k r₁ = spanWeight (bitAt w) k r₂ + d := by
  unfold checkExistsMyhillDeltaEq at hc
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at hc
  rcases hc with ⟨k, hk, r₁, hr₁, r₂, hr₂, heq⟩
  exact ⟨k, r₁, r₂, hk, hr₁, hr₂, heq⟩

theorem checkStrictSpreadLtFour_sound {w : List Bool}
    (hc : checkStrictSpreadLtFour w = true) :
    ∀ r₁ r₂, r₁ < w.length → r₂ < w.length → rotC w r₁ < 4 * rotC w r₂ := by
  intro r₁ r₂ hr₁ hr₂
  unfold checkStrictSpreadLtFour at hc
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  exact hc r₁ hr₁ r₂ hr₂

theorem checkMinRotHammingGe_sound {w : List Bool} {lb : ℕ}
    (hc : checkMinRotHammingGe w lb = true) :
    ∀ r, 1 ≤ r → r < w.length → lb ≤ hammingDist w (rotateWordLeft r w) := by
  intro r hr1 hr
  unfold checkMinRotHammingGe at hc
  simp only [List.all_eq_true, List.mem_range] at hc
  have hspec := hc r hr
  have hne : r ≠ 0 := by omega
  simp only [hne, ↓reduceIte, decide_eq_true_eq] at hspec
  exact hspec

theorem checkThreeLetterAlphabet_sound {w : List Bool}
    (hc : checkThreeLetterAlphabet w = true) :
    ∀ i < w.length,
      ¬ (bitAt w i = false ∧ bitAt w (i + 1) = false) ∧
      ¬ (bitAt w i = true ∧ bitAt w (i + 1) = true ∧ bitAt w (i + 2) = true ∧ bitAt w (i + 3) = true) := by
  intro i hi
  unfold checkThreeLetterAlphabet at hc
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨h00, h1111⟩ := hc i hi
  constructor
  · intro ⟨a0, a1⟩
    simp [a0, a1] at h00
  · intro ⟨a0, a1, a2, a3⟩
    simp [a0, a1, a2, a3] at h1111

private lemma sum_ite_one_eq_card (s : Finset ℕ) (p : ℕ → Bool) :
    (∑ i ∈ s, if p i then (1 : ℕ) else 0) = (s.filter (fun i => p i = true)).card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.sum_insert hxs, Finset.filter_insert]
    cases hx : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, ih]
    · simp only [↓reduceIte, ih]
      rw [Finset.card_insert_of_notMem (by simp [hxs])]
      omega

private lemma hammingDist_eq_sum : ∀ (xs ys : List Bool), ys.length = xs.length →
    hammingDist xs ys = ∑ i ∈ Finset.range xs.length, if wordAt xs i != wordAt ys i then 1 else 0
  | [], [], _ => by simp [hammingDist]
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen
  | a :: as, b :: bs, hlen => by
    simp only [List.length_cons] at hlen
    have ih := hammingDist_eq_sum as bs (by omega)
    rw [hammingDist, List.length_cons, Finset.sum_range_succ', ih]
    have hcons : ∀ i : ℕ, (wordAt (a :: as) (i + 1) != wordAt (b :: bs) (i + 1)) =
        (wordAt as i != wordAt bs i) := fun _ => rfl
    have hcongr : ∑ x ∈ Finset.range as.length,
          (if (wordAt (a :: as) (x + 1) != wordAt (b :: bs) (x + 1)) then 1 else 0) =
        ∑ x ∈ Finset.range as.length, (if (wordAt as x != wordAt bs x) then 1 else 0) :=
      Finset.sum_congr rfl fun i _ => by rw [hcons i]
    rw [hcongr]
    change (if a != b then 1 else 0) + ∑ x ∈ Finset.range as.length, (if wordAt as x != wordAt bs x then 1 else 0) =
      (∑ x ∈ Finset.range as.length, if wordAt as x != wordAt bs x then 1 else 0) +
        if wordAt (a :: as) 0 != wordAt (b :: bs) 0 then 1 else 0
    have h0 : (wordAt (a :: as) 0 != wordAt (b :: bs) 0) = (a != b) := rfl
    rw [h0, Nat.add_comm]

private lemma hammingDist_le_four_of_circularTwoSwap {u v : List Bool}
    (hswap : CircularTwoSwap u v) : hammingDist u v ≤ 4 := by
  rcases hswap with ⟨_, hlen, p₁, p₂, _, _, _, _, _, _, heq⟩
  rw [hammingDist_eq_sum u v hlen, sum_ite_one_eq_card]
  have hsub : (Finset.range u.length).filter (fun i => (wordAt u i != wordAt v i) = true) ⊆
      ({p₁, p₁ + 1, p₂, (p₂ + 1) % u.length} : Finset ℕ) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, bne_iff_ne, ne_eq, Finset.mem_insert,
      Finset.mem_singleton] at hi ⊢
    by_contra hnot
    have h1 : i ≠ p₁ := fun h => hnot (Or.inl h)
    have h2 : i ≠ p₁ + 1 := fun h => hnot (Or.inr (Or.inl h))
    have h3 : i ≠ p₂ := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
    have h4 : i ≠ (p₂ + 1) % u.length := fun h => hnot (Or.inr (Or.inr (Or.inr h)))
    exact hi.2 (heq i hi.1 h1 h2 h3 h4)
  have hcard : ({p₁, p₁ + 1, p₂, (p₂ + 1) % u.length} : Finset ℕ).card ≤ 4 := by
    have c1 := Finset.card_insert_le p₁ {p₁ + 1, p₂, (p₂ + 1) % u.length}
    have c2 := Finset.card_insert_le (p₁ + 1) {p₂, (p₂ + 1) % u.length}
    have c3 := Finset.card_insert_le p₂ {(p₂ + 1) % u.length}
    have c4 : ({(p₂ + 1) % u.length} : Finset ℕ).card = 1 := Finset.card_singleton _
    omega
  exact le_trans (Finset.card_le_card hsub) hcard

/-- **Barrier `B-64` (`aperiodic_delta_two_spread_lt_four_ghost_barrier`):**
exhibits the explicit `> 2^27` `29`-bit word `wDelta2_29` satisfying `Δ_k = 2`, strict spread `< 4`,
`{10, 110, 1110}` subword constraints, and `¬ CircularTwoSwap` across all non-trivial rotations
(`6 ≤ hammingDist`), paired with arbitrarily large narrow-spread `wSlipFamily` words (`B-47`). -/
-- [Manuscript: Section 5, Theorem 5.1(1) & Table 2 B-64 (thm:async-barriers)]
theorem aperiodic_delta_two_spread_lt_four_ghost_barrier :
    (2 ^ 27 < cycleDen wDelta2_29 ∧
      (∀ k r₁ r₂, k < 29 → r₁ < 29 → r₂ < 29 →
        spanWeight (bitAt wDelta2_29) k r₁ ≤ spanWeight (bitAt wDelta2_29) k r₂ + 2) ∧
      (∃ k r₁ r₂, k < 29 ∧ r₁ < 29 ∧ r₂ < 29 ∧
        spanWeight (bitAt wDelta2_29) k r₁ = spanWeight (bitAt wDelta2_29) k r₂ + 2) ∧
      (∀ r₁ r₂, r₁ < 29 → r₂ < 29 → rotC wDelta2_29 r₁ < 4 * rotC wDelta2_29 r₂) ∧
      (∀ r, 1 ≤ r → r < 29 → ¬ CircularTwoSwap wDelta2_29 (rotateWordLeft r wDelta2_29)) ∧
      (∀ i < 29, ¬ (bitAt wDelta2_29 i = false ∧ bitAt wDelta2_29 (i + 1) = false)) ∧
      ¬ (cycleDen wDelta2_29 ∣ shortcutWordDrift wDelta2_29)) ∧
    (∀ K_max : ℕ, ∃ w : List Bool,
      2 ^ 27 < cycleDen w ∧ SpreadLe 61 20 w ∧
        ∀ A ρ : ℕ, 2 * K_max < hammingDist w (mechanicalWord A w.length ρ)) := by
  have hc := wDelta2_29_checks
  refine ⟨⟨hc.2.2.1, ?_, ?_, ?_, ?_, ?_, hc.2.2.2.1⟩, ?_⟩
  · simpa [hc.1] using checkMaxMyhillDeltaLe_sound hc.2.2.2.2.1
  · simpa [hc.1] using checkExistsMyhillDeltaEq_sound hc.2.2.2.2.2.1
  · simpa [hc.1] using checkStrictSpreadLtFour_sound hc.2.2.2.2.2.2.1
  · intro r hr1 hr hswap
    have h6 := checkMinRotHammingGe_sound hc.2.2.2.2.2.2.2.1 r hr1 (by simpa [hc.1] using hr)
    have h4 := hammingDist_le_four_of_circularTwoSwap hswap
    omega
  · intro i hi
    exact (checkThreeLetterAlphabet_sound hc.2.2.2.2.2.2.2.2 i (by simpa [hc.1] using hi)).1
  · intro K_max
    obtain ⟨w, _, hden, _, hsp, hhd⟩ := narrow_spread_unbounded_swap_barrier K_max
    exact ⟨w, hden, hsp, hhd⟩

/-- Non-vacuity (`> 2^27`): checks `cycleDen wDelta2_29 = 149450423 > 2^27`, `minRotHammingGe 6`,
and strict spread `< 4` simultaneously. -/
example :
    cycleDen wDelta2_29 = 149450423 ∧
    2 ^ 27 < 149450423 ∧
    shortcutWordDrift wDelta2_29 = 2171516783 ∧
    checkStrictSpreadLtFour wDelta2_29 = true :=
  ⟨by decide, by decide, by decide, wDelta2_29_checks.2.2.2.2.2.2.1⟩

end CollatzSynthesis.AperiodicDeltaTwoSpreadBarrier

#print axioms CollatzSynthesis.AperiodicDeltaTwoSpreadBarrier.wDelta2_29_checks
#print axioms CollatzSynthesis.AperiodicDeltaTwoSpreadBarrier.aperiodic_delta_two_spread_lt_four_ghost_barrier
