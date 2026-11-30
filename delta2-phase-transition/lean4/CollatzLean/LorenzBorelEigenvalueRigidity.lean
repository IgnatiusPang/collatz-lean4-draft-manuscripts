import CollatzLean.BorelCohomologyDeterminant

namespace CollatzLean

/-!
# Phase 24C: Lorenz–Borel Spectral Diagonalization & Levi ben Gerson `det P(w) ≥ 5` Rigidity

Deepens `BorelCohomologyDeterminant.lean` (`B(ℚ) ∩ M₂(ℕ)`) by explicitly diagonalizing every
shrinking Borel word matrix `M = [[3^o, C], [0, 2^e]]` (`3^o < 2^e`):

1. **`BorelMat.eigenbasis` & `BorelMat.diagPart`:**
   Constructs the explicit integral eigenbasis change-of-frame matrix
   `P(M) = [[1, C(M)], [0, 2^e - 3^o]]` and diagonal eigenvalue matrix
   `D(M) = [[3^o, 0], [0, 2^e]]`.
2. **`BorelMat.discriminant_identity`:**
   Proves `(M.diag2 - M.diag3) ^ 2 + 4 * M.det = M.trace ^ 2` for every upper-triangular Borel matrix.
3. **`BorelMat.intertwine_diag` & `BorelMat.pow_intertwine_diag`:**
   Proves exact integral intertwining **`M * P(M) = P(M) * D(M)`** and matrix-power intertwining
   **`M^r * P(M) = P(M) * D(M)^r`**.
4. **`levi_ben_gerson_catalan_2_3` & `borel_eigenbasis_unimodular_iff_trivial`:**
   Proves Gersonides' (Levi ben Gerson's) classical theorem **`2^e = 3^o + 1 ↔ (o, e) ∈ {(0, 1), (1, 2)}`**
   via elementary mod-`8` arithmetic, showing `det P(w) = 1` (`P(w) ∈ GL₂(ℤ)`) iff `w` encodes
   pure halving `(0, 1)` or the trivial `{1, 2, 4}` cycle `(1, 2)`.
5. **`borel_eigenbasis_det_ge_five_of_odd_ge_two`:**
   Proves unconditionally that for every shrinking word with `o(w) ≥ 2`, **`5 ≤ det P(wordToBorel w)`**
   (making nontrivial Collatz cycle obstruction a genuinely non-unimodular lattice divisibility constraint).
-/

/-- Integral eigenbasis change-of-frame matrix `P(M) = [[1, M.cocycle], [0, M.diag2 - M.diag3]]`. -/
def BorelMat.eigenbasis (M : BorelMat) : BorelMat :=
  ⟨1, M.cocycle, M.diag2 - M.diag3⟩

/-- Diagonal eigenvalue matrix `D(M) = [[M.diag3, 0], [0, M.diag2]]`. -/
def BorelMat.diagPart (M : BorelMat) : BorelMat :=
  ⟨M.diag3, 0, M.diag2⟩

private theorem borel_mul_assoc_24c (A B C : BorelMat) :
    BorelMat.mul (BorelMat.mul A B) C = BorelMat.mul A (BorelMat.mul B C) := by
  rcases A with ⟨a3, ac, a2⟩
  rcases B with ⟨b3, bc, b2⟩
  rcases C with ⟨c3, cc, c2⟩
  simp only [BorelMat.mul]
  congr 1
  · exact Nat.mul_assoc a3 b3 c3
  · calc
      (a3 * b3) * cc + (a3 * bc + ac * b2) * c2
          = a3 * (b3 * cc) + (a3 * (bc * c2) + ac * (b2 * c2)) := by
              rw [Nat.mul_assoc a3 b3 cc, Nat.add_mul, Nat.mul_assoc a3 bc c2, Nat.mul_assoc ac b2 c2]
      _ = a3 * (b3 * cc + bc * c2) + ac * (b2 * c2) := by
            rw [Nat.mul_add a3, Nat.add_assoc]
  · exact Nat.mul_assoc a2 b2 c2

private theorem disc_alg_24c (a d : Nat) :
    d * d + 4 * (a * (a + d)) = (a + (a + d)) * (a + (a + d)) := by
  have h2a : a + (a + d) = 2 * a + d := by omega
  have hL : 4 * (a * (a + d)) = (2 * a) * (2 * a) + 4 * (a * d) := by
    rw [Nat.mul_add, Nat.mul_add]
    have h4a : 4 * (a * a) = (2 * a) * (2 * a) := by
      calc
        4 * (a * a) = (2 * 2) * (a * a) := by rfl
        _ = (2 * a) * (2 * a) := (Nat.mul_mul_mul_comm 2 a 2 a).symm
    rw [h4a]
  have hR : (2 * a + d) * (2 * a + d) = (2 * a) * (2 * a) + 4 * (a * d) + d * d := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have hcomm : d * (2 * a) = 2 * (a * d) := by rw [Nat.mul_comm d (2 * a), Nat.mul_assoc]
    have h2 : (2 * a) * d = 2 * (a * d) := Nat.mul_assoc 2 a d
    rw [hcomm, h2]
    omega
  rw [h2a, hL, hR]
  omega

/-- Integral Borel Discriminant Identity: `(diag2 - diag3)^2 + 4 * det(M) = tr(M)^2`. -/
theorem BorelMat.discriminant_identity (M : BorelMat) (hle : M.diag3 ≤ M.diag2) :
    (M.diag2 - M.diag3) ^ 2 + 4 * M.det = M.trace ^ 2 := by
  rcases M with ⟨a3, _, a2⟩
  simp only [BorelMat.det, BorelMat.trace] at hle ⊢
  let d : Nat := a2 - a3
  have ha2 : a2 = a3 + d := by dsimp [d]; omega
  rw [ha2, Nat.add_sub_cancel_left, Nat.pow_two, Nat.pow_two]
  exact disc_alg_24c a3 d

/-- Exact Matrix Diagonalization Intertwining Law (`M * P(M) = P(M) * D(M)`):
    for any upper-triangular `M : BorelMat` with `M.diag3 ≤ M.diag2`. -/
theorem BorelMat.intertwine_diag (M : BorelMat) (hle : M.diag3 ≤ M.diag2) :
    BorelMat.mul M (BorelMat.eigenbasis M) =
      BorelMat.mul (BorelMat.eigenbasis M) (BorelMat.diagPart M) := by
  simp only [BorelMat.mul, BorelMat.eigenbasis, BorelMat.diagPart]
  congr 1
  · omega
  · have hm : M.diag3 * M.cocycle + M.cocycle * (M.diag2 - M.diag3) = M.cocycle * M.diag2 := by
      have hmul : M.cocycle * (M.diag2 - M.diag3) = M.cocycle * M.diag2 - M.cocycle * M.diag3 :=
        Nat.mul_sub M.cocycle M.diag2 M.diag3
      have hle_m : M.cocycle * M.diag3 ≤ M.cocycle * M.diag2 := Nat.mul_le_mul_left _ hle
      rw [hmul, Nat.mul_comm M.diag3 M.cocycle]
      omega
    rw [hm]
    simp
  · exact Nat.mul_comm M.diag2 (M.diag2 - M.diag3)

/-- Matrix-Power Diagonalization Intertwining Law (`M^r * P(M) = P(M) * D(M)^r`). -/
theorem BorelMat.pow_intertwine_diag (M : BorelMat) (r : Nat) (hle : M.diag3 ≤ M.diag2) :
    BorelMat.mul (M.pow r) (BorelMat.eigenbasis M) =
      BorelMat.mul (BorelMat.eigenbasis M) ((BorelMat.diagPart M).pow r) := by
  induction r with
  | zero =>
    simp [BorelMat.pow, BorelMat.id, BorelMat.mul]
  | succ r ih =>
    simp only [BorelMat.pow]
    calc
      BorelMat.mul (BorelMat.mul M (M.pow r)) (BorelMat.eigenbasis M)
          = BorelMat.mul M (BorelMat.mul (M.pow r) (BorelMat.eigenbasis M)) :=
              borel_mul_assoc_24c M (M.pow r) (BorelMat.eigenbasis M)
      _ = BorelMat.mul M (BorelMat.mul (BorelMat.eigenbasis M) ((BorelMat.diagPart M).pow r)) := by
            rw [ih]
      _ = BorelMat.mul (BorelMat.mul M (BorelMat.eigenbasis M)) ((BorelMat.diagPart M).pow r) :=
            (borel_mul_assoc_24c M (BorelMat.eigenbasis M) ((BorelMat.diagPart M).pow r)).symm
      _ = BorelMat.mul (BorelMat.mul (BorelMat.eigenbasis M) (BorelMat.diagPart M))
              ((BorelMat.diagPart M).pow r) := by
            rw [M.intertwine_diag hle]
      _ = BorelMat.mul (BorelMat.eigenbasis M)
              (BorelMat.mul (BorelMat.diagPart M) ((BorelMat.diagPart M).pow r)) :=
            borel_mul_assoc_24c (BorelMat.eigenbasis M) (BorelMat.diagPart M) ((BorelMat.diagPart M).pow r)

private theorem three_pow_mod8_24c (k : Nat) : 3 ^ k % 8 = 1 ∨ 3 ^ k % 8 = 3 := by
  induction k with
  | zero => left; decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    rcases ih with h1 | h3
    · right; rw [h1]
    · left; rw [h3]

/-- Levi ben Gerson's (Gersonides's) Catalan Theorem for `(2, 3)`:
    `2 ^ e = 3 ^ o + 1` in `ℕ` holds if and only if `(o, e) = (0, 1)` or `(o, e) = (1, 2)`. -/
theorem levi_ben_gerson_catalan_2_3 (o e : Nat) :
    2 ^ e = 3 ^ o + 1 ↔ (o = 0 ∧ e = 1) ∨ (o = 1 ∧ e = 2) := by
  constructor
  · intro heq
    cases e with
    | zero =>
      have h3 : 1 ≤ 3 ^ o := one_le_pow_pos 3 o (by decide)
      have h20 : (2 : Nat) ^ 0 = 1 := rfl
      omega
    | succ e =>
      cases e with
      | zero =>
        have h21 : (2 : Nat) ^ 1 = 2 := rfl
        rw [h21] at heq
        cases o with
        | zero => exact Or.inl ⟨rfl, rfl⟩
        | succ o' =>
          have h3 : 3 ≤ 3 ^ (o' + 1) := by
            rw [Nat.pow_succ]
            have hp : 1 ≤ 3 ^ o' := one_le_pow_pos 3 o' (by decide)
            omega
          omega
      | succ e =>
        cases e with
        | zero =>
          have h22 : (2 : Nat) ^ 2 = 4 := rfl
          rw [h22] at heq
          cases o with
          | zero => simp at heq
          | succ o' =>
            cases o' with
            | zero => exact Or.inr ⟨rfl, rfl⟩
            | succ o'' =>
              have h3 : 9 ≤ 3 ^ (o'' + 1 + 1) := by
                rw [Nat.pow_succ, Nat.pow_succ]
                have hp : 1 ≤ 3 ^ o'' := one_le_pow_pos 3 o'' (by decide)
                omega
              omega
        | succ e' =>
          exfalso
          have hmodL : 2 ^ (e' + 1 + 1 + 1) % 8 = 0 := by
            rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
            omega
          have hmodR : (3 ^ o + 1) % 8 = 2 ∨ (3 ^ o + 1) % 8 = 4 := by
            rcases three_pow_mod8_24c o with h1 | h3
            · left; omega
            · right; omega
          omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- Unimodularity Classification of the Integral Borel Eigenbasis `P(w)`:
    for every shrinking word `w` (`3^o(w) < 2^e(w)`), `(BorelMat.eigenbasis (wordToBorel w)).det = 1`
    (`P(w) ∈ GL₂(ℤ)`) if and only if `(o(w), e(w)) = (0, 1)` (pure halving) or `(1, 2)` (the
    trivial `{1, 2, 4}` Collatz cycle). -/
theorem borel_eigenbasis_unimodular_iff_trivial (w : List Bool)
    (hshrink : 3 ^ wordOddCount w < 2 ^ wordEvenCount w) :
    (BorelMat.eigenbasis (wordToBorel w)).det = 1 ↔
      (wordOddCount w = 0 ∧ wordEvenCount w = 1) ∨
      (wordOddCount w = 1 ∧ wordEvenCount w = 2) := by
  have hdet : (BorelMat.eigenbasis (wordToBorel w)).det =
      2 ^ wordEvenCount w - 3 ^ wordOddCount w := by
    rw [wordToBorel_eq_invariants]
    simp [BorelMat.eigenbasis, BorelMat.det]
  rw [hdet]
  have hiff : 2 ^ wordEvenCount w - 3 ^ wordOddCount w = 1 ↔
      2 ^ wordEvenCount w = 3 ^ wordOddCount w + 1 := by omega
  exact hiff.trans (levi_ben_gerson_catalan_2_3 (wordOddCount w) (wordEvenCount w))

private theorem two_pow_mod_three_ne_zero_24c (e : Nat) : 2 ^ e % 3 ≠ 0 := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    have h12 : 2 ^ e % 3 = 1 ∨ 2 ^ e % 3 = 2 := by omega
    rcases h12 with h1 | h2 <;> simp [*]

/-- Nontrivial Eigenbasis Determinant Obstruction (`det P(w) ≥ 5`):
    every shrinking parity word with `2 ≤ wordOddCount w` has integral eigenbasis
    determinant `2^e - 3^o ≥ 5` (never unimodular, even, or equal to `3`). -/
theorem borel_eigenbasis_det_ge_five_of_odd_ge_two (w : List Bool) (ho : 2 ≤ wordOddCount w)
    (hshrink : 3 ^ wordOddCount w < 2 ^ wordEvenCount w) :
    5 ≤ (BorelMat.eigenbasis (wordToBorel w)).det := by
  have hdet : (BorelMat.eigenbasis (wordToBorel w)).det =
      2 ^ wordEvenCount w - 3 ^ wordOddCount w := by
    rw [wordToBorel_eq_invariants]
    simp [BorelMat.eigenbasis, BorelMat.det]
  rw [hdet]
  have h3_ge9 : 9 ≤ 3 ^ wordOddCount w := by
    have hsplit : wordOddCount w = (wordOddCount w - 2) + 2 := by omega
    rw [hsplit, Nat.pow_add]
    have hp : 1 ≤ 3 ^ (wordOddCount w - 2) := one_le_pow_pos 3 _ (by decide)
    have h32 : (3 : Nat) ^ 2 = 9 := rfl
    omega
  have he_ge4 : 4 ≤ wordEvenCount w := by
    rcases Nat.lt_or_ge (wordEvenCount w) 4 with hlt | hge
    · exfalso
      have h8 : 2 ^ wordEvenCount w ≤ 8 := by
        rcases Nat.lt_or_ge (wordEvenCount w) 3 with h3 | h3
        · rcases Nat.lt_or_ge (wordEvenCount w) 2 with h2 | h2
          · rcases Nat.lt_or_ge (wordEvenCount w) 1 with h1 | h1
            · have : wordEvenCount w = 0 := by omega
              rw [this]; decide
            · have : wordEvenCount w = 1 := by omega
              rw [this]; decide
          · have : wordEvenCount w = 2 := by omega
            rw [this]; decide
        · have : wordEvenCount w = 3 := by omega
          rw [this]; decide
      omega
    · exact hge
  have h2_ev : 2 ^ wordEvenCount w % 2 = 0 := by
    have hsp : wordEvenCount w = (wordEvenCount w - 1) + 1 := by omega
    rw [hsp, Nat.pow_succ]; omega
  have h3_odd : ∀ k, 3 ^ k % 2 = 1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  have hdiff_odd : (2 ^ wordEvenCount w - 3 ^ wordOddCount w) % 2 = 1 := by
    have h3o := h3_odd (wordOddCount w)
    omega
  have hne1 : 2 ^ wordEvenCount w - 3 ^ wordOddCount w ≠ 1 := by
    intro h1
    have heq : 2 ^ wordEvenCount w = 3 ^ wordOddCount w + 1 := by omega
    have hbad := (levi_ben_gerson_catalan_2_3 (wordOddCount w) (wordEvenCount w)).mp heq
    omega
  have hne3 : 2 ^ wordEvenCount w - 3 ^ wordOddCount w ≠ 3 := by
    intro h3
    have hsp : wordOddCount w = (wordOddCount w - 1) + 1 := by omega
    have hpow : 3 ^ wordOddCount w = 3 * 3 ^ (wordOddCount w - 1) := by
      calc
        3 ^ wordOddCount w = 3 ^ ((wordOddCount w - 1) + 1) := by rw [← hsp]
        _ = 3 * 3 ^ (wordOddCount w - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have heq : 2 ^ wordEvenCount w = 3 * (3 ^ (wordOddCount w - 1) + 1) := by
      rw [Nat.mul_add, Nat.mul_one, ← hpow]
      omega
    have hmod3 : 2 ^ wordEvenCount w % 3 = 0 := by rw [heq]; omega
    exact two_pow_mod_three_ne_zero_24c (wordEvenCount w) hmod3
  omega

end CollatzLean
