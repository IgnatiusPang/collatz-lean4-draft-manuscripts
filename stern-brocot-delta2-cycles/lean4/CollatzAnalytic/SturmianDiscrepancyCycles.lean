import Mathlib.Tactic
import CollatzLean.ChristoffelCycles

/-!
# Cycle Numerators and Parity Bits (`CollatzAnalytic.SturmianDiscrepancyCycles`)

Core definitions for `cycleDen`, `rotC`, and `bitAt`.
-/

namespace CollatzAnalytic.SturmianDiscrepancyCycles

open CollatzLean

/-- Cycle denominator `D = 2 ^ S - 3 ^ A` of a parity word (meaningful when `3 ^ A < 2 ^ S`). -/
def cycleDen (w : List Bool) : ℕ := 2 ^ w.length - 3 ^ shortcutOnes w

/-- Numerator of the `r`-th element of the rational cycle of `w`: `x_r = rotC w r / cycleDen w`. -/
def rotC (w : List Bool) (r : ℕ) : ℕ := shortcutWordDrift (rotateWordLeft r w)

/-- Parity bit read by the `r`-th cycle element. -/
def bitAt (w : List Bool) (r : ℕ) : Bool := (rotateWordLeft r w).headD false

end CollatzAnalytic.SturmianDiscrepancyCycles
