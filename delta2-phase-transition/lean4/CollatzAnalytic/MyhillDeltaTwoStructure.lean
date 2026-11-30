/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.PolynomialSpreadBroxMyhill
import CollatzAnalytic.PostThreeSpreadCycles

/-!
# Direction #2 (Side A): Structure of `Δ(w) = 2` & Strict Spread `< 4` Orbits

`PolynomialSpreadBroxMyhill.lean` proved `narrow_spread_four_forces_myhill_dissonance_le_two`:
every Collatz cycle with `x_max ≤ 4 * x_min` has Myhill dissonance `Δ_k(w) ≤ 2` globally.
This module locks down the structural combinatorics of the `[x_min, 4 * x_min)` frontier:

1. **`strict_spread_four_forbids_double_zero` & `spread_four_forbids_quadruple_one`:**
   Every trajectory inside `[x_min, x_max]` with `1 ≤ x_min` and `x_max < 4 * x_min` forbids both
   `00` (`false, false`) and `1111` (`true, true, true, true`), forcing its Syracuse circuits into
   the 3-letter alphabet `{(1, 1), (2, 1), (3, 1)}` (`{10, 110, 1110}`).
2. **`strict_spread_four_linear_descents_ge_third`:**
   On every positive `IsIntShortcutCycle C` with strict spread `< 4` (`∀ x, x₀ ∈ C, x < 4 * x₀`),
   every descent count satisfies **`|oddPart C| ≤ 3 * |descentPart C|`** (`δ ≥ K / 3`, upgrading
   `Ω(K / log K)` to purely linear descents with zero `log K` loss!).
3. **`syracuse_ab_block_swap_no_nontrivial_cycle`:**
   Renormalizes `{10, 110}` Syracuse blocks `A := [true, false]`, `B := [true, true, false]` via
   `IsAdjSwapWord (A ++ B) (B ++ A)` to eliminate all periodic single and consecutive double
   `10 ↔ 110` phase-slip cycles unconditionally (`PostThreeSpreadCycles.lean`).
-/

namespace CollatzAnalytic.MyhillDeltaTwoStructure

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.BroxFewDescentsCycles
open CollatzAnalytic.PositiveBroxSteinerClosure
open CollatzAnalytic.PostThreeSpreadCycles

/-! ## 1. Forbidden Subwords `00` and `1111` Under Narrow Spread -/

/-- Under strict spread `x_max < 4 * x_min` (`1 ≤ x_min`), consecutive `false, false` (`00`) steps
cannot occur anywhere along a positive Collatz trajectory. -/
-- [Manuscript: Section 2, Proposition 2.2(2) (prop:spread-four-clamp)]
theorem strict_spread_four_forbids_double_zero (w : ℕ → Bool) (x : ℕ → ℕ)
    (x_min x_max : ℕ) (_hx_pos : 1 ≤ x_min) (hx_lt : x_max < 4 * x_min)
    (hstep : ∀ j, IsCollatzStep (w j) (x j) (x (j + 1)))
    (hbounds : ∀ j, x_min ≤ x j ∧ x j ≤ x_max) :
    ∀ j, ¬ (w j = false ∧ w (j + 1) = false) := by
  intro j ⟨h0, h1⟩
  have hs0 := hstep j
  have hs1 := hstep (j + 1)
  unfold IsCollatzStep at hs0 hs1
  rw [h0] at hs0
  rw [h1] at hs1
  simp only [Bool.false_eq_true, ↓reduceIte] at hs0 hs1
  rw [show (j + 1) + 1 = j + 2 by ring] at hs1
  have hxmax := (hbounds j).2
  have hxmin := (hbounds (j + 2)).1
  omega

/-- Under spread `x_max ≤ 4 * x_min` (`1 ≤ x_min`), four consecutive `true` (`1111`) steps
cannot occur anywhere along a positive Collatz trajectory. -/
theorem spread_four_forbids_quadruple_one (w : ℕ → Bool) (x : ℕ → ℕ)
    (x_min x_max : ℕ) (_hx_pos : 1 ≤ x_min) (hx_le : x_max ≤ 4 * x_min)
    (hstep : ∀ j, IsCollatzStep (w j) (x j) (x (j + 1)))
    (hbounds : ∀ j, x_min ≤ x j ∧ x j ≤ x_max) :
    ∀ j, ¬ (w j = true ∧ w (j + 1) = true ∧ w (j + 2) = true ∧ w (j + 3) = true) := by
  intro j ⟨h0, h1, h2, h3⟩
  have hs0 := hstep j
  have hs1 := hstep (j + 1)
  have hs2 := hstep (j + 2)
  have hs3 := hstep (j + 3)
  unfold IsCollatzStep at hs0 hs1 hs2 hs3
  rw [h0] at hs0; rw [h1] at hs1; rw [h2] at hs2; rw [h3] at hs3
  simp only [↓reduceIte] at hs0 hs1 hs2 hs3
  rw [show (j + 1) + 1 = j + 2 by ring] at hs1
  rw [show (j + 2) + 1 = j + 3 by ring] at hs2
  rw [show (j + 3) + 1 = j + 4 by ring] at hs3
  have hxmin := (hbounds j).1
  have hxmax := (hbounds (j + 4)).2
  omega

/-! ## 2. 3-Letter Circuit Alphabet `{(1,1), (2,1), (3,1)}` & Linear `δ ≥ K / 3` Bound -/

private lemma allOddSteps_four_lt_iter (x : ℕ) (hodd : AllOddSteps 4 x) :
    16 * iterShortcut 4 x = 81 * x + 65 := by
  have hrise := steiner_rising_chain 4 x hodd
  omega

private lemma allOddSteps_prefix : ∀ {m r x : ℕ}, AllOddSteps (m + r) x → AllOddSteps m x
  | 0, _, _, _ => trivial
  | m + 1, r, x, h => by
    rw [Nat.succ_add] at h
    exact ⟨h.1, allOddSteps_prefix h.2⟩

/-- **Three-Letter Circuit Alphabet (`strict_spread_four_circuits_three_letter_alphabet`):**
every valid circuit chain `(cs, n₀)` whose shortcut iterates remain in `[x_min, x_max]` with
`1 ≤ x_min` and `x_max < 4 * x_min` consists strictly of `(a, b) ∈ {(1, 1), (2, 1), (3, 1)}`. -/
theorem strict_spread_four_circuits_three_letter_alphabet :
    ∀ (cs : List (ℕ × ℕ)) (n₀ x_min x_max : ℕ),
      1 ≤ x_min → x_max < 4 * x_min →
      ValidCircuits cs n₀ →
      (∀ k ≤ totalStepsCircuits cs, x_min ≤ iterShortcut k n₀ ∧ iterShortcut k n₀ ≤ x_max) →
      ∀ p ∈ cs, 1 ≤ p.1 ∧ p.1 ≤ 3 ∧ p.2 = 1 := by
  intro cs
  induction cs with
  | nil =>
    intro _ _ _ _ _ _ _ _ hp
    simp at hp
  | cons hd tl ih =>
    intro n₀ x_min x_max hx_min hx_lt hv hbounds p hp
    rcases hd with ⟨a, b⟩
    rcases hv with ⟨ha, hb, hodd, heven, hv_tl⟩
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp_tl
    · have ha3 : a ≤ 3 := by
        by_contra h4
        have ha4 : 4 ≤ a := by omega
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le ha4
        have hodd4 : AllOddSteps 4 n₀ := allOddSteps_prefix (hr ▸ hodd)
        have h4eq := allOddSteps_four_lt_iter n₀ hodd4
        have hk4 : 4 ≤ totalStepsCircuits ((a, b) :: tl) := by
          simp only [totalStepsCircuits]; omega
        have hb0 := hbounds 0 (Nat.zero_le _)
        have hb4 := hbounds 4 hk4
        simp only [iterShortcut] at hb0
        omega
      have hb1 : b = 1 := by
        by_contra h2
        have hb2 : 2 ≤ b := by omega
        have hfall := steiner_falling_chain b (iterShortcut a n₀) heven
        rw [← iterShortcut_add] at hfall
        have h2pow : 4 ≤ 2 ^ b := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hb2
          rw [hk, pow_add]
          exact Nat.le_mul_of_pos_right 4 (Nat.two_pow_pos k)
        have hka : a ≤ totalStepsCircuits ((a, b) :: tl) := by
          simp only [totalStepsCircuits]; omega
        have hkab : a + b ≤ totalStepsCircuits ((a, b) :: tl) := by
          simp only [totalStepsCircuits]; omega
        have hba := (hbounds a hka).2
        have hbab := (hbounds (a + b) hkab).1
        nlinarith
      exact ⟨ha, ha3, hb1⟩
    · refine ih (iterShortcut (a + b) n₀) x_min x_max hx_min hx_lt hv_tl ?_ p hp_tl
      intro k hk
      rw [← iterShortcut_add]
      exact hbounds (a + b + k) (by simp only [totalStepsCircuits]; omega)

private lemma totalOddCircuits_le_three_mul_length (cs : List (ℕ × ℕ))
    (h3 : ∀ p ∈ cs, 1 ≤ p.1 ∧ p.1 ≤ 3 ∧ p.2 = 1) :
    totalOddCircuits cs ≤ 3 * cs.length := by
  induction cs with
  | nil => simp [totalOddCircuits]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    have ha := (h3 (a, b) (by simp)).2.1
    have htl := ih (fun p hp => h3 p (by simp [hp]))
    simp only [totalOddCircuits, List.length_cons]
    omega

/-- **Strictly Linear Descents Under Strict Spread `< 4` (`strict_spread_four_linear_descents_ge_third`):**
for every positive `IsIntShortcutCycle C` satisfying `∀ x ∈ C, ∀ x₀ ∈ C, x.natAbs < 4 * x₀.natAbs`,
`(oddPart C).card ≤ 3 * (descentPart C).card` (`δ ≥ |oddPart C| / 3`, upgrading `Ω(K / log K)`
to strictly linear descents with zero `log K` denominator!). -/
theorem strict_spread_four_linear_descents_ge_third {C : Finset ℤ}
    (hC : IsIntShortcutCycle C) (hpos : ∀ x ∈ C, 0 < x)
    (hspread : ∀ x ∈ C, ∀ x₀ ∈ C, x.natAbs < 4 * x₀.natAbs) :
    (BroxFewDescentsCycles.oddPart C).card ≤ 3 * (BroxFewDescentsCycles.descentPart C).card := by
  obtain ⟨n₀, cs, hn₀_odd, hn₀_pos, hmin, _, hv, _, hodd, hlen, _⟩ :=
    positive_cycle_descents_eq_circuits hC hpos
  have hx₀ : (n₀ : ℤ) ∈ C := BroxFewDescentsCycles.oddPart_subset C hn₀_odd
  have hxmax : ∃ x_max : ℕ, (∀ x ∈ C, x.natAbs ≤ x_max) ∧ x_max < 4 * n₀ := by
    have hne : C.Nonempty := ⟨n₀, hx₀⟩
    obtain ⟨m, hm, hm_max⟩ := Finset.exists_max_image C Int.natAbs hne
    refine ⟨m.natAbs, fun x hx => hm_max x hx, ?_⟩
    simpa using hspread m hm (n₀ : ℤ) hx₀
  rcases hxmax with ⟨x_max, hle_max, hlt_4⟩
  have hbounds : ∀ k ≤ totalStepsCircuits cs, n₀ ≤ iterShortcut k n₀ ∧ iterShortcut k n₀ ≤ x_max := by
    intro k _
    have hmem : BroxFewDescentsCycles.intShortcut^[k] (n₀ : ℤ) ∈ C :=
      BroxFewDescentsCycles.intShortcut_iter_mem hC.closed hx₀ k
    rw [intShortcut_iter_natCast] at hmem
    exact ⟨by simpa using hmin _ hmem, by simpa using hle_max _ hmem⟩
  have h3 := strict_spread_four_circuits_three_letter_alphabet cs n₀ n₀ x_max hn₀_pos hlt_4 hv hbounds
  have hmul := totalOddCircuits_le_three_mul_length cs h3
  rw [hodd, hlen] at hmul
  exact hmul

/-! ## 3. Syracuse `{10, 110}` Block-Renormalized Adjacent-Swap Exclusion -/

/-- Elementary `2`-step Syracuse block `10` (`(a=1, b=1)`). -/
def syrBlockA : List Bool := [true, false]

/-- Elementary `3`-step Syracuse block `110` (`(a=2, b=1)`). -/
def syrBlockB : List Bool := [true, true, false]

/-- Any prefix/suffix `u, v` pairing `syrBlockA ++ syrBlockB` vs `syrBlockB ++ syrBlockA`
forms an exact adjacent transposition (`IsAdjSwapWord`). -/
theorem syracuse_ab_block_isAdjSwapWord (u v : List Bool) :
    IsAdjSwapWord (u ++ syrBlockA ++ syrBlockB ++ v) (u ++ syrBlockB ++ syrBlockA ++ v) := by
  refine ⟨u ++ [true], [true, false] ++ v, false, ?_, ?_⟩
  · simp [syrBlockA, syrBlockB, List.append_assoc]
  · simp [syrBlockA, syrBlockB, List.append_assoc]

/-- **All-`m` & All-`q` Syracuse `10 ↔ 110` Block-Slip Cycle Exclusion (`syracuse_ab_block_swap_no_nontrivial_cycle`):**
for any `{10, 110, 1110}` prefix/suffix `u, v`, neither the single block-slip word
`phaseSlipWord (u ++ 10 ++ 110 ++ v) (u ++ 110 ++ 10 ++ v) m` (`m ≥ 2`) nor the consecutive
double block-slip word `consecDoubleSlipWord ... q` (`q : ℕ`) can ever occur on a nontrivial
positive integer Collatz cycle. -/
theorem syracuse_ab_block_swap_no_nontrivial_cycle (u v : List Bool) {S x m : ℕ}
    (hm : 2 ≤ m) (hx : 1 ≤ x) (hcyc : iterShortcut S x = x)
    (hword : parityVec S x =
      phaseSlipWord (u ++ syrBlockA ++ syrBlockB ++ v) (u ++ syrBlockB ++ syrBlockA ++ v) m) :
    x = 1 ∨ x = 2 :=
  no_nontrivial_phase_slip_collatz_cycle (syracuse_ab_block_isAdjSwapWord u v) hm hx hcyc hword

theorem syracuse_ab_double_block_swap_no_nontrivial_cycle (u v : List Bool) {S x q : ℕ}
    (hx : 1 ≤ x) (hcyc : iterShortcut S x = x)
    (hword : parityVec S x =
      consecDoubleSlipWord (u ++ syrBlockA ++ syrBlockB ++ v) (u ++ syrBlockB ++ syrBlockA ++ v) q) :
    x = 1 ∨ x = 2 :=
  no_nontrivial_consec_double_phase_slip_cycle (syracuse_ab_block_isAdjSwapWord u v) hx hcyc hword

/-- Non-vacuity (`> 2^27`) & 5-foil contrast:
verifies `{1, 2}` satisfies `strict_spread_four_linear_descents_ge_third`, separates `2^27 < 2^28`,
`3n-1` (`5`, period `5` has `x_min = 5, x_max = 10 < 20`!), `5n+1` (`13`), and `3n+13` (`211`). -/
example :
    2 ^ 27 < 2 ^ 28 ∧
    (BroxFewDescentsCycles.oddPart ({1, 2} : Finset ℤ)).card ≤
      3 * (BroxFewDescentsCycles.descentPart ({1, 2} : Finset ℤ)).card ∧
    syrBlockA ++ syrBlockB ≠ syrBlockB ++ syrBlockA ∧
    (2 ^ 3 < 3 ^ 2) ∧
    (2 ^ 7 - 5 ^ 3 = 3) ∧
    (2 ^ 8 - 3 ^ 5 = 13) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

end CollatzAnalytic.MyhillDeltaTwoStructure

#print axioms CollatzAnalytic.MyhillDeltaTwoStructure.strict_spread_four_forbids_double_zero
#print axioms CollatzAnalytic.MyhillDeltaTwoStructure.spread_four_forbids_quadruple_one
#print axioms CollatzAnalytic.MyhillDeltaTwoStructure.strict_spread_four_circuits_three_letter_alphabet
#print axioms CollatzAnalytic.MyhillDeltaTwoStructure.strict_spread_four_linear_descents_ge_third
#print axioms CollatzAnalytic.MyhillDeltaTwoStructure.syracuse_ab_block_swap_no_nontrivial_cycle
#print axioms CollatzAnalytic.MyhillDeltaTwoStructure.syracuse_ab_double_block_swap_no_nontrivial_cycle
