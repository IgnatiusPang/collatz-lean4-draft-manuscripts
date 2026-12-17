/-!
# Balanced / Christoffel Shortcut Parity Word Core (`CollatzLean.ChristoffelCycles`)

Pure Mathlib-free definitions and algebraic lemmas for `shortcutOnes`, `shortcutWordDrift`,
and cyclic rotations (`rotateWordLeft1`, `rotateWordLeft`).
-/

namespace CollatzLean

/-! ### Part 1: Forward Shortcut Word Algebra & Rotation -/

/-- Number of odd shortcut steps (`true`) in a Boolean parity word. -/
def shortcutOnes : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + shortcutOnes bs

/-- Forward shortcut Diophantine drift `C(w)`: satisfies
    `2 ^ S * iterShortcut S x = 3 ^ shortcutOnes (parityVec S x) * x + shortcutWordDrift (parityVec S x)`. -/
def shortcutWordDrift : List Bool → Nat
  | [] => 0
  | false :: bs => 2 * shortcutWordDrift bs
  | true :: bs => 3 ^ shortcutOnes bs + 2 * shortcutWordDrift bs

/-- Left cyclic shift by `1` step on a Boolean word. -/
def rotateWordLeft1 : List Bool → List Bool
  | [] => []
  | b :: bs => bs ++ [b]

/-- Left cyclic shift by `r` steps on a Boolean word. -/
def rotateWordLeft : Nat → List Bool → List Bool
  | 0, w => w
  | r + 1, w => rotateWordLeft r (rotateWordLeft1 w)

theorem shortcutOnes_append (u v : List Bool) :
    shortcutOnes (u ++ v) = shortcutOnes u + shortcutOnes v := by
  induction u with
  | nil => simp [shortcutOnes]
  | cons b bs ih =>
    simp only [List.cons_append, shortcutOnes, ih, Nat.add_assoc]

theorem shortcutOnes_rotateWordLeft1 (w : List Bool) :
    shortcutOnes (rotateWordLeft1 w) = shortcutOnes w := by
  cases w with
  | nil => rfl
  | cons b bs =>
    simp only [rotateWordLeft1, shortcutOnes_append, shortcutOnes]
    omega

theorem shortcutWordDrift_append (u v : List Bool) :
    shortcutWordDrift (u ++ v) =
      3 ^ shortcutOnes v * shortcutWordDrift u + 2 ^ u.length * shortcutWordDrift v := by
  induction u with
  | nil =>
    simp [shortcutWordDrift]
  | cons b bs ih =>
    cases b
    · simp only [List.cons_append, shortcutWordDrift, ih, List.length_cons, Nat.pow_succ]
      rw [Nat.mul_add, Nat.mul_left_comm 2 (3 ^ shortcutOnes v) (shortcutWordDrift bs),
        Nat.mul_comm (2 ^ bs.length) 2, Nat.mul_assoc 2 (2 ^ bs.length)]
    · simp only [List.cons_append, shortcutWordDrift, ih, List.length_cons, shortcutOnes_append,
        Nat.pow_add, Nat.pow_succ]
      rw [Nat.mul_add, Nat.mul_left_comm 2 (3 ^ shortcutOnes v) (shortcutWordDrift bs),
        Nat.mul_comm (2 ^ bs.length) 2, Nat.mul_assoc 2 (2 ^ bs.length),
        Nat.mul_comm (3 ^ shortcutOnes bs) (3 ^ shortcutOnes v),
        Nat.mul_add (3 ^ shortcutOnes v) (3 ^ shortcutOnes bs) (2 * shortcutWordDrift bs),
        Nat.add_assoc]

/-- Oddness of powers of `3`. -/
theorem three_pow_mod_two (n : Nat) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

/-- No positive power of `2` equals any power of `3`. -/
theorem two_pow_ne_three_pow {d a : Nat} (hd : 1 ≤ d) : 2 ^ d ≠ 3 ^ a := by
  intro heq
  cases d with
  | zero => omega
  | succ d =>
    have h2 : 2 ^ (d + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
    have h3 : 3 ^ a % 2 = 1 := three_pow_mod_two a
    have hmod := congrArg (· % 2) heq
    rw [h2, h3] at hmod
    exact absurd hmod (by decide)

/-- No power of `2` equals a positive power of `3`. -/
theorem two_pow_ne_three_pow_of_rhs_pos {d a : Nat} (ha : 1 ≤ a) : 2 ^ d ≠ 3 ^ a := by
  intro heq
  cases d with
  | zero =>
    have h3 : 3 ≤ 3 ^ a := by
      cases a with
      | zero => omega
      | succ k =>
        have hk : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
        rw [Nat.pow_succ]
        omega
    rw [Nat.pow_zero] at heq
    omega
  | succ d => exact two_pow_ne_three_pow (Nat.succ_pos d) heq

end CollatzLean
