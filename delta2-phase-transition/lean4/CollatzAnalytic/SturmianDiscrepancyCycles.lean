import Mathlib.Tactic
import CollatzLean.ChristoffelCycles

/-!
# Cycle Numerators, Windows, Spread Predicates & Christoffel Blocks

Self-contained definitions for `cycleDen`, `rotC`, `bitAt`, `windowOnes`, `CycleSteps`,
`HasUnbalancedWindows`, `NotMechanical`, `IsGhost`, `SpreadLe`, and the Christoffel blocks `c27`, `c27'`.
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

/-! ## 2. Christoffel Blocks `c27` and `c27'` -/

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

end CollatzAnalytic.SturmianDiscrepancyCycles
