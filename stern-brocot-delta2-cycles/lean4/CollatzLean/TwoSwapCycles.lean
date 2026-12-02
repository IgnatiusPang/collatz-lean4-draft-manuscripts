import CollatzLean.ChristoffelCycles

/-!
# Parity Word Indexing & Cyclic Rotation Helpers (`CollatzLean.TwoSwapCycles`)

Self-contained list-indexing (`wordAt`) and cyclic left-rotation (`rotateWordLeft`,
`rotateWordLeft1`) lemmas extracted for `CollatzAnalytic` and `CollatzSynthesis`.
-/

namespace CollatzLean

/-- Total 0-indexed bit lookup on `List Bool`, defaulting to `false` out of bounds. -/
def wordAt : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, i + 1 => wordAt bs i

theorem wordAt_append_lt {u v : List Bool} {i : Nat} (hi : i < u.length) :
    wordAt (u ++ v) i = wordAt u i := by
  induction u generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.cons_append, wordAt]
      exact ih (by simp at hi; omega)

theorem wordAt_append_ge {u v : List Bool} {i : Nat} (hi : u.length ≤ i) :
    wordAt (u ++ v) i = wordAt v (i - u.length) := by
  induction u generalizing i with
  | nil => simp
  | cons b bs ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      simp only [List.cons_append, wordAt, List.length_cons]
      have hsub : i + 1 - (bs.length + 1) = i - bs.length := by omega
      rw [hsub]
      exact ih (by simp at hi; omega)

theorem wordAt_take {w : List Bool} {n i : Nat} (hi : i < n) :
    wordAt (w.take n) i = wordAt w i := by
  induction w generalizing n i with
  | nil => simp [wordAt]
  | cons b bs ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [List.take_succ_cons, wordAt]
        exact ih (by omega)

theorem rotateWordLeft1_length (w : List Bool) : (rotateWordLeft1 w).length = w.length := by
  cases w with
  | nil => rfl
  | cons b bs => simp [rotateWordLeft1]

theorem rotateWordLeft_length (r : Nat) (w : List Bool) :
    (rotateWordLeft r w).length = w.length := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih => simp [rotateWordLeft, ih, rotateWordLeft1_length]

theorem wordAt_rotateWordLeft1 {w : List Bool} {i : Nat} (hi : i < w.length) :
    wordAt (rotateWordLeft1 w) i = wordAt w ((i + 1) % w.length) := by
  cases w with
  | nil => simp at hi
  | cons b bs =>
    simp only [List.length_cons] at hi ⊢
    simp only [rotateWordLeft1]
    rcases Nat.lt_or_ge i bs.length with hlt | hge
    · have hmod : (i + 1) % (bs.length + 1) = i + 1 := Nat.mod_eq_of_lt (by omega)
      rw [wordAt_append_lt hlt, hmod, wordAt]
    · have hi_eq : i = bs.length := by omega
      subst hi_eq
      have hmod : (bs.length + 1) % (bs.length + 1) = 0 := Nat.mod_self _
      rw [wordAt_append_ge (Nat.le_refl _), Nat.sub_self, hmod]
      rfl

theorem wordAt_rotateWordLeft (r : Nat) {w : List Bool} {i : Nat} (hi : i < w.length) :
    wordAt (rotateWordLeft r w) i = wordAt w ((i + r) % w.length) := by
  induction r generalizing w i with
  | zero =>
    simp only [rotateWordLeft, Nat.add_zero, Nat.mod_eq_of_lt hi]
  | succ r ih =>
    have hw_pos : 0 < w.length := by omega
    have hlen1 : (rotateWordLeft1 w).length = w.length := rotateWordLeft1_length w
    rw [rotateWordLeft, ih (by rw [hlen1]; exact hi), hlen1, wordAt_rotateWordLeft1 (Nat.mod_lt _ hw_pos)]
    have hmod_eq : ((i + r) % w.length + 1) % w.length = (i + (r + 1)) % w.length := by
      have h1 : (i + r) % w.length + 1 = i + (r + 1) - w.length * ((i + r) / w.length) := by
        have hdm := Nat.div_add_mod (i + r) w.length
        omega
      have h2 : i + (r + 1) = (i + r) % w.length + 1 + w.length * ((i + r) / w.length) := by
        have hdm := Nat.div_add_mod (i + r) w.length
        omega
      rw [h2, Nat.mul_comm w.length _, Nat.add_mul_mod_self_right]
    rw [hmod_eq]

private theorem rotateWordLeft1_rotateWordLeft (r : Nat) (w : List Bool) :
    rotateWordLeft1 (rotateWordLeft r w) = rotateWordLeft r (rotateWordLeft1 w) := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih =>
    simp only [rotateWordLeft]
    exact ih (rotateWordLeft1 w)

theorem rotateWordLeft_add (r1 r2 : Nat) (w : List Bool) :
    rotateWordLeft (r1 + r2) w = rotateWordLeft r1 (rotateWordLeft r2 w) := by
  induction r1 generalizing w with
  | zero => simp [rotateWordLeft]
  | succ r1 ih =>
    rw [Nat.add_right_comm, rotateWordLeft, rotateWordLeft, ih, rotateWordLeft1_rotateWordLeft]

theorem shortcutOnes_le_length (w : List Bool) : shortcutOnes w ≤ w.length := by
  induction w with
  | nil => simp [shortcutOnes]
  | cons b bs ih =>
    cases b <;> simp [shortcutOnes] <;> omega

end CollatzLean
