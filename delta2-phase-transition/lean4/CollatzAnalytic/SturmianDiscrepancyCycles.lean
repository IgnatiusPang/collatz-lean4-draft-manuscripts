import Mathlib.Tactic
import CollatzLean.ChristoffelCycles

/-!
# Phase 67 Track 5: Sharpness Witnesses for the Spread Threshold `3` (Side B)

`UniformSpreadCycleExclusion.lean` proves that every nontrivial positive integer cycle of the
shortcut map `T(x) = x / 2 | (3 x + 1) / 2` has `x_max > 3 * x_min`.  The mechanism there is word
combinatorics: spread `≤ 3` forces threshold parity, hence a balanced (mechanical) parity word.

This file records, kernel-checked, that this word-combinatorial step **cannot be pushed above `3`**:
"spread `≤ R` ⇒ balanced parity word" fails for rational (ghost) cycles just above `3`.

For a parity word `w` (length `S`, `A` ones, `3 ^ A < 2 ^ S`) the rational cycle is
`x_r = rotC w r / cycleDen w`, where `rotC w r = shortcutWordDrift (rotateWordLeft r w)` and
`cycleDen w = 2 ^ S - 3 ^ A`.  `CycleSteps w` checks that these numerators really satisfy the
shortcut recursion (`2 * n_{r+1} = 3 * n_r + D` on a `true` bit, `2 * n_{r+1} = n_r` on a `false` bit).

## Contents (finite witnesses only)

| word | `S` | `A` | `D = 2^S - 3^A` | spread `x_max / x_min` | bound proved |
| :--- | :-- | :-- | :-------------- | :--------------------- | :----------- |
| `w10` | 10 | 6 | 295 | `3854 / 1213` (exact) | `SpreadLe 3854 1213` |
| `w16` | 16 | 10 | 6487 | `64466 / 21259` | `< 3 + 1/30` |
| `w54` | 54 | 34 | 1337216809815415 | `≈ 3.00704` | `< 3 + 1/100` |

Each witness is shown to be (i) admissible `3 ^ A < 2 ^ S`, (ii) unbalanced, both through two
equal-length cyclic windows whose ones-counts differ by `2` and through `NotMechanical`
(`w ≠ mechanicalWord A S ρ` for every intercept `ρ`, the repository's balanced predicate),
(iii) a ghost: `D` divides no cycle numerator, and (iv) of small spread, as an integer inequality.

Packaged statements: `exists_unbalanced_ghost_spread_lt_three_add_inv_30` and
`exists_unbalanced_ghost_spread_lt_three_add_inv_100`.

## Scope (read before citing)

* **Side B outcome.**  No threshold `R > 3` is supported for "spread `≤ R` ⇒ balanced".  The lab
  `simulations/discovery/sturmian_discrepancy_spread_lab.py` finds one-swap words on the critical
  slope with spread `3.0027` (`S = 92`) and `3.0009` (`S = 130`).
* **Lab observations only, not proved here:** that the infimum of the spread over unbalanced words
  tends to `3` as `S → ∞`; that the phase-slip family `c' ++ c ^ (m - 1)` has bounded spread; that
  swap distance is unbounded at spread `≤ R`.  No `∀ m` family theorem is included: the natural
  residue argument (`5 ∣ 2 ^ (5 m) - 3 ^ (3 m)`) does not decide integrality when `m ≡ 4 (mod 5)`.
* These are **existence witnesses about ghost cycles**, not a universal barrier and not a statement
  about integer cycles, so this file earns **no `BARRIER_LEDGER.md` row**.
* **Non-vacuity / `2 ^ 27`:** `w54` has `D > 2 ^ 27` and every numerator `> 2 ^ 27`
  (`w54_den_gt`, `w54_min_gt`).  `w10` and `w16` do not: `D = 295` and `D = 6487 < 2 ^ 27`.
* **Foils.**  `3 n - 1`: the cycle `{5, 7, 10}` is balanced with spread `2`, so nothing here is
  sign-blind evidence for `3 n + 1`; the witnesses use `3 ^ A < 2 ^ S` and non-integrality explicitly.
  Ghosts: the witnesses *are* `ℤ[1/6]`-style ghosts (denominators `295`, `6487`, ...).  Pointwise:
  every statement is about one parity word.
-/

namespace CollatzAnalytic.SturmianDiscrepancyCycles

open CollatzLean

/-! ## 1. Self-contained cycle numerators, windows and predicates -/

/-- Cycle denominator `D = 2 ^ S - 3 ^ A` of a parity word (meaningful when `3 ^ A < 2 ^ S`). -/
def cycleDen (w : List Bool) : ℕ := 2 ^ w.length - 3 ^ shortcutOnes w

/-- Numerator of the `r`-th element of the rational cycle of `w`: `x_r = rotC w r / cycleDen w`. -/
def rotC (w : List Bool) (r : ℕ) : ℕ := shortcutWordDrift (rotateWordLeft r w)

/-- Parity bit read by the `r`-th cycle element. -/
def bitAt (w : List Bool) (r : ℕ) : Bool := (rotateWordLeft r w).headD false

/-- Number of ones in the cyclic window of length `L` starting at position `r`. -/
def windowOnes (w : List Bool) (r L : ℕ) : ℕ := shortcutOnes ((rotateWordLeft r w).take L)

/-- The numerators `rotC w r` obey the shortcut recursion with denominator `cycleDen w`. -/
def CycleSteps (w : List Bool) : Prop :=
  ∀ r, r < w.length →
    2 * rotC w (r + 1) = if bitAt w r then 3 * rotC w r + cycleDen w else rotC w r

/-- Two cyclic windows of the same length whose ones-counts differ by at least `2`. -/
def HasUnbalancedWindows (w : List Bool) : Prop :=
  ∃ r₁ r₂ L, windowOnes w r₁ L + 2 ≤ windowOnes w r₂ L

/-- `w` is not a mechanical (balanced) word of slope `A / S`, for any intercept. -/
def NotMechanical (A S : ℕ) (w : List Bool) : Prop :=
  ∀ rho, w ≠ mechanicalWord A S rho

/-- The rational cycle of `w` is a ghost: no element is an integer. -/
def IsGhost (w : List Bool) : Prop :=
  ∀ r, r < w.length → ¬ cycleDen w ∣ rotC w r

/-- `x_max / x_min ≤ p / q` over the rational cycle of `w`, with denominators cleared. -/
def SpreadLe (p q : ℕ) (w : List Bool) : Prop :=
  ∀ i, i < w.length → ∀ j, j < w.length → q * rotC w i ≤ p * rotC w j

/-- A lower and an upper bound on all numerators give a spread bound. -/
theorem spreadLe_of_bounds {p q m M : ℕ} {w : List Bool}
    (hb : ∀ r, r < w.length → m ≤ rotC w r ∧ rotC w r ≤ M) (hmM : q * M ≤ p * m) :
    SpreadLe p q w := by
  intro i hi j hj
  calc q * rotC w i ≤ q * M := Nat.mul_le_mul_left _ (hb i hi).2
    _ ≤ p * m := hmM
    _ ≤ p * rotC w j := Nat.mul_le_mul_left _ (hb j hj).1

/-- Reduction of `NotMechanical` to the `S` intercepts `ρ < S`. -/
theorem notMechanical_of_lt {A S : ℕ} {w : List Bool} (hS : 0 < S)
    (h : ∀ rho, rho < S → w ≠ mechanicalWord A S rho) : NotMechanical A S w := by
  intro rho
  rw [mechanicalWord_mod_S hS]
  exact h _ (Nat.mod_lt _ hS)

/-! ## 2. `S = 10`: spread exactly `3854 / 1213` -/

/-- `1101101010`: the Christoffel square `(11010)^2` with one adjacent swap. -/
def w10 : List Bool := [true, true, false, true, true, false, true, false, true, false]

theorem w10_admissible : w10.length = 10 ∧ shortcutOnes w10 = 6 ∧ 3 ^ 6 < 2 ^ 10 ∧
    cycleDen w10 = 295 := by decide +kernel

theorem w10_cycleSteps : CycleSteps w10 := by unfold CycleSteps; decide +kernel

theorem w10_unbalanced : HasUnbalancedWindows w10 := ⟨5, 0, 5, by decide +kernel⟩

theorem w10_notMechanical : NotMechanical 6 10 w10 :=
  notMechanical_of_lt (by decide) (by decide +kernel)

theorem w10_ghost : IsGhost w10 := by unfold IsGhost; decide +kernel

/-- The extreme numerators are `1213` (position `0`) and `3854` (position `5`). -/
theorem w10_extremes : rotC w10 0 = 1213 ∧ rotC w10 5 = 3854 := by decide +kernel

theorem w10_spread : SpreadLe 3854 1213 w10 :=
  spreadLe_of_bounds (m := 1213) (M := 3854) (by decide +kernel) (by decide)

/-- The spread `3854 / 1213` is strictly above `3`. -/
theorem w10_spread_gt_three : 3 * rotC w10 0 < rotC w10 5 := by decide +kernel

/-! ## 3. `S = 16`: spread `64466 / 21259 < 3 + 1 / 30` -/

/-- `1101101101011010`: the Christoffel square `(11011010)^2` with one adjacent swap. -/
def w16 : List Bool :=
  [true, true, false, true, true, false, true, true,
   false, true, false, true, true, false, true, false]

theorem w16_admissible : w16.length = 16 ∧ shortcutOnes w16 = 10 ∧ 3 ^ 10 < 2 ^ 16 ∧
    cycleDen w16 = 6487 := by decide +kernel

theorem w16_cycleSteps : CycleSteps w16 := by unfold CycleSteps; decide +kernel

theorem w16_unbalanced : HasUnbalancedWindows w16 := ⟨8, 0, 8, by decide +kernel⟩

theorem w16_notMechanical : NotMechanical 10 16 w16 :=
  notMechanical_of_lt (by decide) (by decide +kernel)

theorem w16_ghost : IsGhost w16 := by unfold IsGhost; decide +kernel

/-- The extreme numerators are `148813` (position `0`) and `451262` (position `8`);
`451262 / 148813 = 64466 / 21259`. -/
theorem w16_extremes : rotC w16 0 = 148813 ∧ rotC w16 8 = 451262 ∧
    21259 * 451262 = 64466 * 148813 := by decide +kernel

theorem w16_spread : SpreadLe 64466 21259 w16 :=
  spreadLe_of_bounds (m := 148813) (M := 451262) (by decide +kernel) (by decide)

/-- `x_max ≤ (3 + 1 / 30) * x_min`, i.e. `30 * x_max ≤ 91 * x_min`. -/
theorem w16_spread_lt_three_add_inv_30 : SpreadLe 91 30 w16 :=
  spreadLe_of_bounds (m := 148813) (M := 451262) (by decide +kernel) (by decide)

theorem w16_spread_gt_three : 3 * rotC w16 0 < rotC w16 8 := by decide +kernel

/-! ## 4. `S = 54`: spread `< 3 + 1 / 100`, with `D > 2 ^ 27` -/

/-- Christoffel block of slope `17 / 27`. -/
def c27 : List Bool :=
  [false, true, false, true, true, false, true, true, false,
   true, false, true, true, false, true, true, false, true,
   false, true, true, false, true, true, false, true, true]

/-- `c27` with one adjacent swap at positions `18, 19` (also a rotation of `c27`). -/
def c27' : List Bool :=
  [false, true, false, true, true, false, true, true, false,
   true, false, true, true, false, true, true, false, true,
   true, false, true, false, true, true, false, true, true]

/-- The phase-slip word `c27' ++ c27`. -/
def w54 : List Bool := c27' ++ c27

theorem w54_admissible : w54.length = 54 ∧ shortcutOnes w54 = 34 ∧ 3 ^ 34 < 2 ^ 54 ∧
    cycleDen w54 = 1337216809815415 := by decide +kernel

theorem w54_cycleSteps : CycleSteps w54 := by unfold CycleSteps; decide +kernel

theorem w54_unbalanced : HasUnbalancedWindows w54 := ⟨19, 46, 27, by decide +kernel⟩

theorem w54_notMechanical : NotMechanical 34 54 w54 :=
  notMechanical_of_lt (by decide) (by decide +kernel)

theorem w54_ghost : IsGhost w54 := by unfold IsGhost; decide +kernel

/-- The extreme numerators sit at positions `46` (minimum) and `19` (maximum). -/
theorem w54_extremes : rotC w54 46 = 141547256564793517 ∧ rotC w54 19 = 425638236885159806 := by
  decide +kernel

/-- `x_max ≤ (3 + 1 / 100) * x_min`, i.e. `100 * x_max ≤ 301 * x_min`. -/
theorem w54_spread_lt_three_add_inv_100 : SpreadLe 301 100 w54 :=
  spreadLe_of_bounds (m := 141547256564793517) (M := 425638236885159806)
    (by decide +kernel) (by decide)

theorem w54_spread_gt_three : 3 * rotC w54 46 < rotC w54 19 := by decide +kernel

/-- Non-vacuity above the sieve range: the denominator exceeds `2 ^ 27`. -/
theorem w54_den_gt : 2 ^ 27 < cycleDen w54 := by decide +kernel

/-- Non-vacuity above the sieve range: every numerator exceeds `2 ^ 27`. -/
theorem w54_min_gt : ∀ r, r < w54.length → 2 ^ 27 < rotC w54 r := by decide +kernel

/-! ## 5. Packaged sharpness statements -/

/-- An unbalanced ghost word with `3 ^ A < 2 ^ S` whose rational cycle has
`x_max ≤ (3 + 1 / 30) * x_min`. -/
theorem exists_unbalanced_ghost_spread_lt_three_add_inv_30 :
    ∃ w : List Bool, 3 ^ shortcutOnes w < 2 ^ w.length ∧ CycleSteps w ∧
      HasUnbalancedWindows w ∧ NotMechanical (shortcutOnes w) w.length w ∧ IsGhost w ∧
      SpreadLe 91 30 w :=
  ⟨w16, by decide +kernel, w16_cycleSteps, w16_unbalanced, w16_notMechanical, w16_ghost,
    w16_spread_lt_three_add_inv_30⟩

/-- An unbalanced ghost word with `3 ^ A < 2 ^ S`, denominator above `2 ^ 27`, whose rational
cycle has `x_max ≤ (3 + 1 / 100) * x_min`. -/
theorem exists_unbalanced_ghost_spread_lt_three_add_inv_100 :
    ∃ w : List Bool, 3 ^ shortcutOnes w < 2 ^ w.length ∧ 2 ^ 27 < cycleDen w ∧ CycleSteps w ∧
      HasUnbalancedWindows w ∧ NotMechanical (shortcutOnes w) w.length w ∧ IsGhost w ∧
      SpreadLe 301 100 w :=
  ⟨w54, by decide +kernel, w54_den_gt, w54_cycleSteps, w54_unbalanced, w54_notMechanical,
    w54_ghost, w54_spread_lt_three_add_inv_100⟩

/-! ## 6. Axiom audit -/

#print axioms spreadLe_of_bounds
#print axioms notMechanical_of_lt
#print axioms w10_admissible
#print axioms w10_cycleSteps
#print axioms w10_unbalanced
#print axioms w10_notMechanical
#print axioms w10_ghost
#print axioms w10_extremes
#print axioms w10_spread
#print axioms w10_spread_gt_three
#print axioms w16_admissible
#print axioms w16_cycleSteps
#print axioms w16_unbalanced
#print axioms w16_notMechanical
#print axioms w16_ghost
#print axioms w16_extremes
#print axioms w16_spread
#print axioms w16_spread_lt_three_add_inv_30
#print axioms w16_spread_gt_three
#print axioms w54_admissible
#print axioms w54_cycleSteps
#print axioms w54_unbalanced
#print axioms w54_notMechanical
#print axioms w54_ghost
#print axioms w54_extremes
#print axioms w54_spread_lt_three_add_inv_100
#print axioms w54_spread_gt_three
#print axioms w54_den_gt
#print axioms w54_min_gt
#print axioms exists_unbalanced_ghost_spread_lt_three_add_inv_30
#print axioms exists_unbalanced_ghost_spread_lt_three_add_inv_100

end CollatzAnalytic.SturmianDiscrepancyCycles
