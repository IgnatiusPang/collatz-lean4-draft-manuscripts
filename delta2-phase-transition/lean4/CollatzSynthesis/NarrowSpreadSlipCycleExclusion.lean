/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzSynthesis.NarrowSpreadSwapBarrier
import CollatzAnalytic.LowSelfShiftSwapExclusion

/-!
# Stab #1 Side A: Unconditional Integer-Cycle Exclusion of `B-47`'s `wSlipFamily`

Combines `NarrowSpreadSwapBarrier.lean` (`B-47`, which proved `wSlipFamily K` has unbounded
swap distance from `mechanicalWord` yet bounded rational spread `≤ 3.05`) with
`LowSelfShiftSwapExclusion.lean` to prove that **none** of the `wSlipFamily K` parity words
can ever realize an integer Collatz cycle:

1. **`block81_drift_diff_smooth`:**
   `shortcutWordDrift block81Base = shortcutWordDrift block81Slip + 2 ^ 45 * 3 ^ 22`
   (an exact `{2, 3}`-smooth difference between the base and slipped `81`-bit blocks).
2. **`wSlipFamily_no_integer_cycle`:**
   `∀ K : ℕ, ¬ (cycleDen (wSlipFamily K) ∣ shortcutWordDrift (wSlipFamily K))`.
-/

namespace CollatzSynthesis.NarrowSpreadSlipCycleExclusion

open CollatzLean
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.LowSelfShiftSwapExclusion
open CollatzSynthesis.NarrowSpreadSwapBarrier

/-- Exact `{2, 3}`-smooth drift difference between `block81Base` and `block81Slip`:
`shortcutWordDrift block81Base - shortcutWordDrift block81Slip = 2^45 * 3^22`. -/
theorem block81_drift_diff_smooth :
    shortcutWordDrift block81Base = shortcutWordDrift block81Slip + 2 ^ 45 * 3 ^ 22 := by
  decide

/-- **Unconditional Infinite `B-47` Slip-Family Cycle Exclusion (`wSlipFamily_no_integer_cycle`):**
for **every** `K : ℕ`, `cycleDen (wSlipFamily K)` fails to divide `shortcutWordDrift (wSlipFamily K)`,
excluding the entire `wSlipFamily` from integer Collatz cycles (`NoNontrivialCycles`). -/
theorem wSlipFamily_no_integer_cycle :
    ∀ K : ℕ, ¬ (cycleDen (wSlipFamily K) ∣ shortcutWordDrift (wSlipFamily K)) := by
  intro K
  have h := periodic_block_smooth_swap_no_integer_cycle 81 51 45 22
    (by decide) (by decide) block81_specs.2.2.2.2.1
    block81Base block81Slip
    block81_specs.1 block81_specs.2.2.1
    block81_specs.2.1 block81_specs.2.2.2.1
    (Or.inl block81_drift_diff_smooth) K
  simpa [wSlipFamily] using h

/-- Non-vacuity (`> 2^27`) & 5-foil contrast:
checks `2^27 < cycleDen (wSlipFamily 0)` (`162` bits), `wSlipFamily_no_integer_cycle 0`,
and separates `3n-1` (`5`, `2^3 < 3^2`), `ghostWord28` (`D = 2^28 - 9 > 2^27`), `5n+1` (`13`), `3n+13` (`211`). -/
example :
    (2 ^ 27 < cycleDen (wSlipFamily 0)) ∧
    ¬ (cycleDen (wSlipFamily 0) ∣ shortcutWordDrift (wSlipFamily 0)) ∧
    (2 ^ 3 < 3 ^ 2) ∧
    ((2 : ℤ) ^ 27 < (2 : ℤ) ^ 28 - 9) ∧
    (2 ^ 7 - 5 ^ 3 = 3) ∧
    (2 ^ 8 - 3 ^ 5 = 13) := by
  refine ⟨?_, wSlipFamily_no_integer_cycle 0, by decide, by norm_num, by decide, by decide⟩
  have h162 : (wSlipFamily 0).length = 162 ∧ shortcutOnes (wSlipFamily 0) = 102 := by
    rw [wSlipFamily_eq_blocksWord, blocksWord_length, blocksWord_shortcutOnes]
    simp
  unfold cycleDen
  rw [h162.1, h162.2]
  decide

end CollatzSynthesis.NarrowSpreadSlipCycleExclusion

#print axioms CollatzSynthesis.NarrowSpreadSlipCycleExclusion.block81_drift_diff_smooth
#print axioms CollatzSynthesis.NarrowSpreadSlipCycleExclusion.wSlipFamily_no_integer_cycle
