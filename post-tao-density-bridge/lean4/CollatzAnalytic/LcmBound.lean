import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat

/-!
# Phase 39A: `lcmUpTo` Core Definitions & Monotonicity

* `lcmUpTo n` is the least common multiple of `1, …, n`.
* `dvd_lcmUpTo`: for `1 ≤ j ≤ n`, `j ∣ lcmUpTo n`.
* `lcmUpTo_pos`: `0 < lcmUpTo n`.
* `lcmUpTo_mono`: `a ≤ b → lcmUpTo a ≤ lcmUpTo b`.
-/

namespace CollatzAnalytic

/-- Least common multiple of `1, …, n`. -/
def lcmUpTo (n : ℕ) : ℕ := (Finset.Icc 1 n).lcm id

theorem dvd_lcmUpTo {j n : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ n) : j ∣ lcmUpTo n :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨h1, h2⟩)

theorem lcmUpTo_pos (n : ℕ) : 0 < lcmUpTo n := by
  apply Nat.pos_of_ne_zero
  intro h
  unfold lcmUpTo at h
  rw [Finset.lcm_eq_zero_iff] at h
  simp at h

theorem lcmUpTo_mono {a b : ℕ} (h : a ≤ b) : lcmUpTo a ≤ lcmUpTo b := by
  apply Nat.le_of_dvd (lcmUpTo_pos b)
  show (Finset.Icc 1 a).lcm id ∣ _
  apply Finset.lcm_dvd
  intro j hj
  rw [Finset.mem_Icc] at hj
  exact dvd_lcmUpTo hj.1 (le_trans hj.2 h)

end CollatzAnalytic
