/-!
# Balanced / Christoffel Shortcut Parity Word Core (`CollatzLean.ChristoffelCycles`)

Pure Mathlib-free definitions and algebraic lemmas for `shortcutOnes`, `shortcutWordDrift`,
cyclic rotations (`rotateWordLeft1`, `rotateWordLeft`), mechanical / Christoffel parity words
(`mechanicalBit`, `mechanicalWord`, `mechFrom`), and the Galois tail sum (`christoffelTailSum`).
-/

namespace CollatzLean

/-! ### Part 1: Forward Shortcut Word Algebra & Rotation -/

/-- Number of odd shortcut steps (`true`) in a Boolean parity word. -/
def shortcutOnes : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + shortcutOnes bs

/-- Forward shortcut Diophantine drift `C(w)`: satisfies
    `2 ^ S * iterShortcut S x = 3 ^ shortcutOnes (parityVec S x) * x + shortcutWordDrift (parityVec S x)`. -/
-- [Manuscript: Section 2, Eq. (drift-rec) (sec:prelim)]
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

/-! ### Part 2: Mechanical / Christoffel Parity Words & Galois Tail Sum -/

/-- `k`-th bit of the discrete mechanical word of slope `A / S` and intercept `ρ`. -/
def mechanicalBit (A S rho k : Nat) : Bool :=
  decide ((k * A + rho) / S < ((k + 1) * A + rho) / S)

/-- Balanced (Christoffel / Sturmian periodic) Boolean word of length `S` with `A` ones and intercept `ρ`. -/
def mechanicalWord (A S rho : Nat) : List Bool :=
  (List.range S).map (mechanicalBit A S rho)

/-- Mechanical slice of length `m` starting at index `k`. -/
def mechFrom (A S rho k : Nat) : Nat → List Bool
  | 0 => []
  | m + 1 => mechanicalBit A S rho k :: mechFrom A S rho (k + 1) m

theorem mechFrom_length (A S rho k m : Nat) : (mechFrom A S rho k m).length = m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp [mechFrom, ih]

private theorem map_range_add (f : Nat → Bool) (k m : Nat) :
    (List.range m).map (fun i => f (k + i)) =
      match m with
      | 0 => []
      | m' + 1 => f k :: (List.range m').map (fun i => f (k + 1 + i)) := by
  cases m with
  | zero => rfl
  | succ m' =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    rw [show k + (i + 1) = k + 1 + i by omega]

private theorem mechFrom_eq_map_range (A S rho k m : Nat) :
    (List.range m).map (fun i => mechanicalBit A S rho (k + i)) = mechFrom A S rho k m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    rw [map_range_add]
    dsimp only
    rw [mechFrom, ih (k + 1)]

theorem mechanicalWord_eq_mechFrom (A S rho : Nat) :
    mechanicalWord A S rho = mechFrom A S rho 0 S := by
  have h : mechanicalWord A S rho =
      (List.range S).map (fun i => mechanicalBit A S rho (0 + i)) := by
    simp [mechanicalWord]
  rw [h, mechFrom_eq_map_range]

theorem mechanicalWord_length (A S rho : Nat) :
    (mechanicalWord A S rho).length = S := by
  simp [mechanicalWord]

theorem mechanicalBit_add_S {S : Nat} (hS : 0 < S) (A rho k : Nat) :
    mechanicalBit A S (rho + S) k = mechanicalBit A S rho k := by
  unfold mechanicalBit
  have h1 : (k * A + (rho + S)) / S = (k * A + rho) / S + 1 := by
    rw [← Nat.add_assoc, Nat.add_div_right _ hS]
  have h2 : ((k + 1) * A + (rho + S)) / S = ((k + 1) * A + rho) / S + 1 := by
    rw [← Nat.add_assoc, Nat.add_div_right _ hS]
  rw [h1, h2]
  simp

theorem mechanicalWord_add_S {S : Nat} (hS : 0 < S) (A rho : Nat) :
    mechanicalWord A S (rho + S) = mechanicalWord A S rho := by
  unfold mechanicalWord
  apply List.map_congr_left
  intro k _
  exact mechanicalBit_add_S hS A rho k

theorem mechanicalWord_mod_S {S : Nat} (hS : 0 < S) (A rho : Nat) :
    mechanicalWord A S rho = mechanicalWord A S (rho % S) := by
  have hdecomp : rho = rho % S + S * (rho / S) := by
    rw [Nat.add_comm]
    exact (Nat.div_add_mod rho S).symm
  let q := rho / S
  have hgen : ∀ q0 : Nat, mechanicalWord A S (rho % S + S * q0) = mechanicalWord A S (rho % S) := by
    intro q0
    induction q0 with
    | zero => simp
    | succ q0 ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, mechanicalWord_add_S hS, ih]
  calc
    mechanicalWord A S rho = mechanicalWord A S (rho % S + S * q) := by rw [← hdecomp]
    _ = mechanicalWord A S (rho % S) := hgen q

/-- Exact backward tail-sum of `3^(A' - 1 - j) * 2^((j * S' + c) / A')` for the upper
    `r` ones of phase `c < S'`. -/
def christoffelTailSum (A' S' c : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 =>
      3 ^ r * 2 ^ (((A' - 1 - r) * S' + c) / A') + christoffelTailSum A' S' c r

private theorem galois_step_index {A' S' c k : Nat}
    (hA : 1 ≤ A') (hAS : A' < S') (hc : c < S')
    (hjump : (k * A' + (S' - 1 - c)) / S' < ((k + 1) * A' + (S' - 1 - c)) / S') :
    let q := (k * A' + (S' - 1 - c)) / S'
    ((k + 1) * A' + (S' - 1 - c)) / S' = q + 1 ∧ (q * S' + c) / A' = k := by
  intro q
  have hS0 : 0 < S' := by omega
  have h_lo_le : q * S' ≤ k * A' + (S' - 1 - c) := by
    rw [Nat.mul_comm q S']
    exact Nat.mul_div_le (k * A' + (S' - 1 - c)) S'
  have h_hi_lt : k * A' + (S' - 1 - c) < (q + 1) * S' := by
    have hrem := Nat.div_add_mod (k * A' + (S' - 1 - c)) S'
    have hmod := Nat.mod_lt (k * A' + (S' - 1 - c)) hS0
    have hmul : (q + 1) * S' = S' * ((k * A' + (S' - 1 - c)) / S') + S' := by
      dsimp only [q]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ S']
    rw [hmul]
    omega
  have h_next_lt : (k + 1) * A' + (S' - 1 - c) < (q + 2) * S' := by
    have hadd : (k + 1) * A' = k * A' + A' := by rw [Nat.add_mul, Nat.one_mul]
    have hmul : (q + 2) * S' = (q + 1) * S' + S' := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    omega
  have h_next_div_lt : ((k + 1) * A' + (S' - 1 - c)) / S' < q + 2 :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm S']; exact h_next_lt)
  have hq_next : ((k + 1) * A' + (S' - 1 - c)) / S' = q + 1 := by omega
  refine ⟨hq_next, ?_⟩
  have h_next_ge : (q + 1) * S' ≤ (k + 1) * A' + (S' - 1 - c) := by
    rw [← hq_next, Nat.mul_comm _ S']
    exact Nat.mul_div_le _ S'
  have hqs : (q + 1) * S' = q * S' + S' := by rw [Nat.add_mul, Nat.one_mul]
  have hka : (k + 1) * A' = k * A' + A' := by rw [Nat.add_mul, Nat.one_mul]
  have h_ka_le : k * A' ≤ q * S' + c := by omega
  have h_ka_lt : q * S' + c < k * A' + A' := by omega
  have h_split : q * S' + c = A' * k + (q * S' + c - k * A') := by
    rw [Nat.mul_comm A' k]
    omega
  have h_rem_lt : q * S' + c - k * A' < A' := by omega
  rw [h_split, Nat.mul_add_div (by omega : 0 < A'), Nat.div_eq_of_lt h_rem_lt, Nat.add_zero]

private theorem galois_no_jump {A' S' c k : Nat}
    (hno : ¬ (k * A' + (S' - 1 - c)) / S' < ((k + 1) * A' + (S' - 1 - c)) / S') :
    ((k + 1) * A' + (S' - 1 - c)) / S' = (k * A' + (S' - 1 - c)) / S' := by
  have hle_num : k * A' + (S' - 1 - c) ≤ (k + 1) * A' + (S' - 1 - c) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hle_div := Nat.div_le_div_right hle_num (c := S')
  omega

private theorem nat_sub_one_sub_sub {a b c : Nat} (hb : b ≤ a) (hc : b = c + 1) :
    a - 1 - (a - b) = c := by omega

private theorem mechFrom_galois_tail {A' S' c : Nat}
    (hA : 1 ≤ A') (hAS : A' < S') (hc : c < S') :
    ∀ m k : Nat, k + m = S' →
      shortcutOnes (mechFrom A' S' (S' - 1 - c) k m) = A' - (k * A' + (S' - 1 - c)) / S' ∧
      2 ^ k * shortcutWordDrift (mechFrom A' S' (S' - 1 - c) k m) =
        christoffelTailSum A' S' c (A' - (k * A' + (S' - 1 - c)) / S') := by
  intro m
  induction m with
  | zero =>
    intro k hk
    have hkS : k = S' := by omega
    have hqS : (k * A' + (S' - 1 - c)) / S' = A' := by
      have hS0 : 0 < S' := by omega
      rw [hkS, Nat.mul_add_div hS0, Nat.div_eq_of_lt (by omega : S' - 1 - c < S'), Nat.add_zero]
    rw [hqS, Nat.sub_self]
    simp [mechFrom, shortcutOnes, shortcutWordDrift, christoffelTailSum]
  | succ m ih =>
    intro k hk
    have hk1_add : (k + 1) + m = S' := by omega
    obtain ⟨ih_ones, ih_drift⟩ := ih (k + 1) hk1_add
    let q := (k * A' + (S' - 1 - c)) / S'
    let q' := ((k + 1) * A' + (S' - 1 - c)) / S'
    have hq'_le : q' ≤ A' := by
      have h_le : (k + 1) * A' + (S' - 1 - c) ≤ S' * A' + (S' - 1 - c) := by
        have hm := Nat.mul_le_mul_right A' (by omega : k + 1 ≤ S')
        omega
      have hS0 : 0 < S' := by omega
      have hqS : (S' * A' + (S' - 1 - c)) / S' = A' := by
        rw [Nat.mul_add_div hS0, Nat.div_eq_of_lt (by omega : S' - 1 - c < S'), Nat.add_zero]
      exact Nat.le_trans (Nat.div_le_div_right h_le) (Nat.le_of_eq hqS)
    by_cases hjump : q < q'
    · have hbit : mechanicalBit A' S' (S' - 1 - c) k = true := by
        dsimp [q, q'] at hjump
        simp [mechanicalBit, hjump]
      obtain ⟨hq'_eq, hk_eq⟩ := galois_step_index hA hAS hc hjump
      change q' = q + 1 at hq'_eq
      rw [mechFrom, hbit]
      simp only [shortcutOnes, ↓reduceIte, shortcutWordDrift]
      let r := A' - q'
      have hr_succ : A' - q = r + 1 := by
        show A' - q = (A' - q') + 1
        omega
      have hj_eq : A' - 1 - r = q :=
        nat_sub_one_sub_sub hq'_le hq'_eq
      refine ⟨by rw [ih_ones]; show 1 + (A' - q') = A' - q; omega, ?_⟩
      change 2 ^ k * (3 ^ shortcutOnes (mechFrom A' S' (S' - 1 - c) (k + 1) m) +
          2 * shortcutWordDrift (mechFrom A' S' (S' - 1 - c) (k + 1) m)) =
        christoffelTailSum A' S' c (A' - q)
      rw [hr_succ]
      simp only [christoffelTailSum]
      rw [hj_eq, hk_eq]
      calc
        2 ^ k * (3 ^ shortcutOnes (mechFrom A' S' (S' - 1 - c) (k + 1) m) +
            2 * shortcutWordDrift (mechFrom A' S' (S' - 1 - c) (k + 1) m))
            = 3 ^ shortcutOnes (mechFrom A' S' (S' - 1 - c) (k + 1) m) * 2 ^ k +
                2 ^ (k + 1) * shortcutWordDrift (mechFrom A' S' (S' - 1 - c) (k + 1) m) := by
                  rw [Nat.mul_add, Nat.mul_comm (2 ^ k) (3 ^ _), Nat.mul_left_comm (2 ^ k) 2,
                    ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k), ← Nat.pow_succ]
        _ = 3 ^ r * 2 ^ k + christoffelTailSum A' S' c r := by
              rw [ih_ones, ih_drift]
    · have hbit : mechanicalBit A' S' (S' - 1 - c) k = false := by
        dsimp [q, q'] at hjump
        simp [mechanicalBit, hjump]
      have hq'_eq : q' = q := galois_no_jump hjump
      dsimp [q, q'] at hq'_eq
      rw [mechFrom, hbit]
      simp only [shortcutOnes, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, shortcutWordDrift]
      refine ⟨by rw [ih_ones, hq'_eq], ?_⟩
      calc
        2 ^ k * (2 * shortcutWordDrift (mechFrom A' S' (S' - 1 - c) (k + 1) m))
            = 2 ^ (k + 1) * shortcutWordDrift (mechFrom A' S' (S' - 1 - c) (k + 1) m) := by
                rw [← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
        _ = christoffelTailSum A' S' c (A' - ((k + 1) * A' + (S' - 1 - c)) / S') := ih_drift
        _ = christoffelTailSum A' S' c (A' - (k * A' + (S' - 1 - c)) / S') := by rw [hq'_eq]

theorem mechanicalWord_shortcutOnes_and_drift {A' S' c : Nat}
    (hA : 1 ≤ A') (hAS : A' < S') (hc : c < S') :
    shortcutOnes (mechanicalWord A' S' (S' - 1 - c)) = A' ∧
    shortcutWordDrift (mechanicalWord A' S' (S' - 1 - c)) = christoffelTailSum A' S' c A' := by
  have h := mechFrom_galois_tail hA hAS hc S' 0 (by omega)
  have h0 : (0 * A' + (S' - 1 - c)) / S' = 0 := by
    rw [Nat.zero_mul, Nat.zero_add]
    exact Nat.div_eq_of_lt (by omega)
  rw [h0, Nat.sub_zero, Nat.pow_zero, Nat.one_mul, ← mechanicalWord_eq_mechFrom] at h
  exact h

end CollatzLean
