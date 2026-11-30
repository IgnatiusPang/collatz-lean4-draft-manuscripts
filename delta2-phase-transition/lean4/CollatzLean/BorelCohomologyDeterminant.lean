import CollatzLean.LanglandsBridge
import CollatzLean.AdelicShortcutValBridge
import CollatzLean.AdelicRationalCycle

namespace CollatzLean

/-!
# Phase 23D: Borel `GL₂(ℚ)` Determinant Splitting, Cayley–Hamilton, & Shortcut Representation

Deepens Phase 7D (`LanglandsBridge.lean`) and Phase 17C (`AdelicRationalCycle.lean`):

1. **`BorelMat.det`, `BorelMat.trace`, `BorelMat.det_mul`, & `BorelMat.cayley_hamilton`:**
   Establishes multiplicativity of the `2 × 2` determinant `(A.mul B).det = A.det * B.det`,
   power scaling `(M.pow r).det = M.det ^ r`, and the universal integral Cayley–Hamilton
   polynomial identity **`M² + det(M)·I = tr(M)·M`** inside `BorelMat`.
2. **`wordToBorel_det_adelic_splitting`:**
   Proves for every parity word `w` that `(wordToBorel w).det = 3^o(w) * 2^e(w)` separates
   cleanly across the `2`-adic and odd/Archimedean places:
   `val2 (wordToBorel w).det = wordEvenCount w` and `oddPart (wordToBorel w).det = 3 ^ wordOddCount w`.
3. **`wordToBorel_repeatWord`, `borel_pow_eigenvalue_cocycle_law`, & `repeatWord_preserves_lorenz_integrality`:**
   Proves `r`-fold repetition of a shrinking parity word preserves rational Lorenz eigenvectors
   and integral divisibility **`(2^e - 3^o) * n = C(w) ↔ (2^(re) - 3^(ro)) * n = C(w^r)`**.
4. **`shortcutOrbitBorel` & `shortcutBorel_projective_orbit`:**
   Constructs the compressed shortcut Borel matrix representation whose cocycle is identically
   `shortcutDrift k n` and whose projective action on `(n, 1)` computes `(2^k * T_sc^k(n), 2^k)`.
-/

/-- Determinant of a `2 × 2` upper-triangular Borel matrix `[[diag3, cocycle], [0, diag2]]`. -/
def BorelMat.det (M : BorelMat) : Nat :=
  M.diag3 * M.diag2

/-- Trace of a `2 × 2` upper-triangular Borel matrix `[[diag3, cocycle], [0, diag2]]`. -/
def BorelMat.trace (M : BorelMat) : Nat :=
  M.diag3 + M.diag2

/-- Entrywise addition of Borel matrices. -/
def BorelMat.add (A B : BorelMat) : BorelMat :=
  ⟨A.diag3 + B.diag3, A.cocycle + B.cocycle, A.diag2 + B.diag2⟩

/-- Scalar multiplication of a Borel matrix by `s : ℕ`. -/
def BorelMat.scale (s : Nat) (M : BorelMat) : BorelMat :=
  ⟨s * M.diag3, s * M.cocycle, s * M.diag2⟩

/-- `r`-th matrix power in the Borel monoid (`M.pow 0 = I`, `M.pow (r + 1) = M * M.pow r`). -/
def BorelMat.pow : BorelMat → Nat → BorelMat
  | _, 0 => BorelMat.id
  | M, r + 1 => BorelMat.mul M (M.pow r)

/-- `r`-fold concatenation `w^r` of a symbolic parity word. -/
def repeatWord : Nat → List Bool → List Bool
  | 0, _ => []
  | r + 1, w => w ++ repeatWord r w

theorem BorelMat.det_mul (A B : BorelMat) :
    (BorelMat.mul A B).det = A.det * B.det := by
  rcases A with ⟨a3, ac, a2⟩
  rcases B with ⟨b3, bc, b2⟩
  simp only [BorelMat.mul, BorelMat.det]
  calc
    (a3 * b3) * (a2 * b2) = a3 * (b3 * (a2 * b2)) := Nat.mul_assoc _ _ _
    _ = a3 * (a2 * (b3 * b2)) := by rw [Nat.mul_left_comm b3 a2 b2]
    _ = (a3 * a2) * (b3 * b2) := (Nat.mul_assoc _ _ _).symm

theorem BorelMat.det_pow (M : BorelMat) : ∀ r : Nat, (M.pow r).det = M.det ^ r
  | 0 => rfl
  | r + 1 => by
    simp only [BorelMat.pow, BorelMat.det_mul, BorelMat.det_pow M r, Nat.pow_succ, Nat.mul_comm]

theorem BorelMat.pow_diag3 (M : BorelMat) : ∀ r : Nat, (M.pow r).diag3 = M.diag3 ^ r
  | 0 => rfl
  | r + 1 => by
    simp only [BorelMat.pow, BorelMat.mul, BorelMat.pow_diag3 M r, Nat.pow_succ, Nat.mul_comm]

theorem BorelMat.pow_diag2 (M : BorelMat) : ∀ r : Nat, (M.pow r).diag2 = M.diag2 ^ r
  | 0 => rfl
  | r + 1 => by
    simp only [BorelMat.pow, BorelMat.mul, BorelMat.pow_diag2 M r, Nat.pow_succ, Nat.mul_comm]

/-- Universal Cayley–Hamilton Identity in `BorelMat ⊂ M₂(ℕ)`:
    `M² + det(M) · I = tr(M) · M` for every `2 × 2` upper-triangular matrix `M`. -/
theorem BorelMat.cayley_hamilton (M : BorelMat) :
    BorelMat.add (BorelMat.mul M M) (BorelMat.scale M.det BorelMat.id) =
      BorelMat.scale M.trace M := by
  rcases M with ⟨d3, c, d2⟩
  simp only [BorelMat.add, BorelMat.mul, BorelMat.scale, BorelMat.det, BorelMat.trace, BorelMat.id,
    Nat.mul_one, Nat.mul_zero, Nat.add_zero]
  congr 1
  · calc
      d3 * d3 + d3 * d2 = d3 * (d3 + d2) := (Nat.mul_add d3 d3 d2).symm
      _ = (d3 + d2) * d3 := Nat.mul_comm _ _
  · calc
      d3 * c + c * d2 = d3 * c + d2 * c := by rw [Nat.mul_comm c d2]
      _ = (d3 + d2) * c := (Nat.add_mul d3 d2 c).symm
  · calc
      d2 * d2 + d3 * d2 = d2 * d2 + d2 * d3 := by rw [Nat.mul_comm d3 d2]
      _ = d2 * (d2 + d3) := (Nat.mul_add d2 d2 d3).symm
      _ = (d3 + d2) * d2 := by rw [Nat.add_comm d2 d3, Nat.mul_comm]

private theorem three_pow_mod_two_23d (o : Nat) : 3 ^ o % 2 = 1 := by
  induction o with
  | zero => rfl
  | succ o ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem val2_odd_mul_two_pow_23d (u e : Nat) (hu : u % 2 = 1) :
    val2 (u * 2 ^ e) = e ∧ oddPart (u * 2 ^ e) = u := by
  induction e with
  | zero =>
    have h1 : u * 2 ^ 0 = u := Nat.mul_one u
    have hpos : 0 < u := by omega
    rw [h1]
    have hv : val2 u = 0 := by rw [val2]; split <;> omega
    have ho : oddPart u = u := by rw [oddPart]; split <;> omega
    exact ⟨hv, ho⟩
  | succ e ih =>
    have hu_pos : 0 < u := by omega
    have hmul_pos : 0 < u * 2 ^ (e + 1) := Nat.mul_pos hu_pos (one_le_pow_pos 2 (e + 1) (by omega))
    have hpow : u * 2 ^ (e + 1) = (u * 2 ^ e) * 2 := by rw [Nat.pow_succ, Nat.mul_assoc]
    have hev : (u * 2 ^ (e + 1)) % 2 = 0 := by rw [hpow]; omega
    have hdiv : (u * 2 ^ (e + 1)) / 2 = u * 2 ^ e := by
      rw [hpow]
      exact Nat.mul_div_cancel (u * 2 ^ e) (by decide)
    have hv : val2 (u * 2 ^ (e + 1)) = val2 ((u * 2 ^ (e + 1)) / 2) + 1 := by
      rw [val2]
      split
      · rfl
      · omega
    have ho : oddPart (u * 2 ^ (e + 1)) = oddPart ((u * 2 ^ (e + 1)) / 2) := by
      rw [oddPart]
      split
      · rfl
      · omega
    rw [hdiv] at hv ho
    rw [hv, ho, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

/-- Adelic Determinant Splitting Theorem:
    for every symbolic parity word `w`, `det(wordToBorel w) = 3^o(w) * 2^e(w)` factors cleanly
    into `val2 = e(w)` at the `2`-adic place and `oddPart = 3^o(w)` at the odd place. -/
theorem wordToBorel_det_adelic_splitting (w : List Bool) :
    (wordToBorel w).det = 3 ^ wordOddCount w * 2 ^ wordEvenCount w ∧
    val2 (wordToBorel w).det = wordEvenCount w ∧
    oddPart (wordToBorel w).det = 3 ^ wordOddCount w := by
  have heq : (wordToBorel w).det = 3 ^ wordOddCount w * 2 ^ wordEvenCount w := by
    rw [wordToBorel_eq_invariants]
    rfl
  obtain ⟨hv, ho⟩ :=
    val2_odd_mul_two_pow_23d (3 ^ wordOddCount w) (wordEvenCount w)
      (three_pow_mod_two_23d (wordOddCount w))
  rw [← heq] at hv ho
  exact ⟨heq, hv, ho⟩

/-- Homomorphic Power Law for Repeated Words: `wordToBorel (repeatWord r w) = (wordToBorel w)^r`. -/
theorem wordToBorel_repeatWord (r : Nat) (w : List Bool) :
    wordToBorel (repeatWord r w) = (wordToBorel w).pow r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [repeatWord, wordToBorel_append, ih, BorelMat.pow]

private theorem pow_le_pow_left_23d {a b e : Nat} (h : a ≤ b) : a ^ e ≤ b ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

/-- Upper-Right Cocycle Growth Law Under Matrix Powers:
    for any `M : BorelMat` with `M.diag3 ≤ M.diag2` and exponent `r`,
    `(M.diag2 - M.diag3) * (M.pow r).cocycle = (M.diag2 ^ r - M.diag3 ^ r) * M.cocycle`. -/
theorem borel_pow_eigenvalue_cocycle_law (M : BorelMat) (r : Nat) (hle : M.diag3 ≤ M.diag2) :
    (M.diag2 - M.diag3) * (M.pow r).cocycle = (M.diag2 ^ r - M.diag3 ^ r) * M.cocycle := by
  induction r with
  | zero =>
    simp [BorelMat.pow, BorelMat.id]
  | succ r ih =>
    have hpow_le : M.diag3 ^ r ≤ M.diag2 ^ r := pow_le_pow_left_23d hle
    have hmul_sub : (M.diag2 ^ r - M.diag3 ^ r) * M.diag3 =
        M.diag2 ^ r * M.diag3 - M.diag3 ^ (r + 1) := by
      rw [Nat.sub_mul, Nat.pow_succ]
    have hstep_sub : M.diag3 * (M.diag2 ^ r - M.diag3 ^ r) =
        M.diag3 * M.diag2 ^ r - M.diag3 ^ (r + 1) := by
      rw [Nat.mul_comm M.diag3, hmul_sub, Nat.mul_comm M.diag3]
    have hle1 : M.diag3 ^ (r + 1) ≤ M.diag3 * M.diag2 ^ r := by
      rw [Nat.pow_succ, Nat.mul_comm (M.diag3 ^ r) M.diag3]
      exact Nat.mul_le_mul_left M.diag3 hpow_le
    have hle2 : M.diag3 * M.diag2 ^ r ≤ M.diag2 ^ (r + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (M.diag2 ^ r) M.diag2]
      exact Nat.mul_le_mul_right (M.diag2 ^ r) hle
    have hstep_coc :
        (M.pow (r + 1)).cocycle = M.diag3 * (M.pow r).cocycle + M.cocycle * M.diag2 ^ r := by
      simp only [BorelMat.pow, BorelMat.mul, M.pow_diag2 r]
    rw [hstep_coc, Nat.mul_add, Nat.mul_left_comm (M.diag2 - M.diag3) M.diag3, ih]
    rw [← Nat.mul_assoc M.diag3 (M.diag2 ^ r - M.diag3 ^ r) M.cocycle,
        ← Nat.mul_assoc (M.diag2 - M.diag3) M.cocycle (M.diag2 ^ r),
        Nat.mul_comm (M.diag2 - M.diag3) M.cocycle,
        Nat.mul_assoc M.cocycle (M.diag2 - M.diag3) (M.diag2 ^ r),
        Nat.mul_comm M.cocycle ((M.diag2 - M.diag3) * M.diag2 ^ r),
        ← Nat.add_mul, hstep_sub]
    have hsub2 : (M.diag2 - M.diag3) * M.diag2 ^ r = M.diag2 ^ (r + 1) - M.diag3 * M.diag2 ^ r := by
      rw [Nat.sub_mul, Nat.pow_succ, Nat.mul_comm (M.diag2 ^ r) M.diag2]
    rw [hsub2]
    have hdiff_eq : (M.diag3 * M.diag2 ^ r - M.diag3 ^ (r + 1)) +
        (M.diag2 ^ (r + 1) - M.diag3 * M.diag2 ^ r) = M.diag2 ^ (r + 1) - M.diag3 ^ (r + 1) := by
      omega
    rw [hdiff_eq]

private theorem repeatWord_counts (r : Nat) (w : List Bool) :
    wordOddCount (repeatWord r w) = r * wordOddCount w ∧
    wordEvenCount (repeatWord r w) = r * wordEvenCount w ∧
    (wordToBorel (repeatWord r w)).cocycle = wordDrift (repeatWord r w) := by
  have ho : wordOddCount (repeatWord r w) = r * wordOddCount w := by
    induction r with
    | zero => simp [repeatWord, wordOddCount]
    | succ r ihr =>
      simp only [repeatWord]
      have hwa : ∀ xs ys : List Bool, wordOddCount (xs ++ ys) = wordOddCount xs + wordOddCount ys := by
        intro xs ys
        induction xs with
        | nil => simp [wordOddCount]
        | cons b bs ihb => cases b <;> simp [wordOddCount, ihb]; omega
      rw [hwa, ihr, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have he : wordEvenCount (repeatWord r w) = r * wordEvenCount w := by
    clear ho
    induction r with
    | zero => simp [repeatWord, wordEvenCount]
    | succ r ihr =>
      simp only [repeatWord]
      have hwa : ∀ xs ys : List Bool, wordEvenCount (xs ++ ys) = wordEvenCount xs + wordEvenCount ys := by
        intro xs ys
        induction xs with
        | nil => simp [wordEvenCount]
        | cons b bs ihb => cases b <;> simp [wordEvenCount, ihb]; omega
      rw [hwa, ihr, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have hcoc : (wordToBorel (repeatWord r w)).cocycle = wordDrift (repeatWord r w) := by
    rw [wordToBorel_eq_invariants (repeatWord r w)]
  exact ⟨ho, he, hcoc⟩

private theorem pow_lt_pow_base_23d {a b e : Nat} (ha : a < b) (he : 1 ≤ e) : a ^ e < b ^ e := by
  induction e with
  | zero => omega
  | succ e ih =>
    cases e with
    | zero => rw [Nat.pow_one, Nat.pow_one]; exact ha
    | succ e' =>
      have ih' := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      have h1 : a ^ (e' + 1) * a ≤ b ^ (e' + 1) * a := Nat.mul_le_mul_right a (Nat.le_of_lt ih')
      have h2 : b ^ (e' + 1) * a < b ^ (e' + 1) * b :=
        Nat.mul_lt_mul_of_pos_left ha (one_le_pow_pos b (e' + 1) (by omega))
      exact Nat.lt_of_le_of_lt h1 h2

/-- Lorenz-Integrality Invariance Under Word Repetition:
    for any shrinking word `w` (`3^o < 2^e`) and repetition count `1 ≤ r`, `n` is the integral
    Lorenz eigenvector of `w` if and only if it is the integral Lorenz eigenvector of `w^r`. -/
theorem repeatWord_preserves_lorenz_integrality (w : List Bool) (r n : Nat)
    (hr : 1 ≤ r) (hshrink : 3 ^ wordOddCount w < 2 ^ wordEvenCount w) :
    (2 ^ wordEvenCount w - 3 ^ wordOddCount w) * n = wordDrift w ↔
      (2 ^ wordEvenCount (repeatWord r w) - 3 ^ wordOddCount (repeatWord r w)) * n =
        wordDrift (repeatWord r w) := by
  obtain ⟨ho_r, he_r, _⟩ := repeatWord_counts r w
  rw [ho_r, he_r]
  let M := wordToBorel w
  have hM : M = ⟨3 ^ wordOddCount w, wordDrift w, 2 ^ wordEvenCount w⟩ := by
    dsimp [M]
    exact wordToBorel_eq_invariants w
  have hhle : M.diag3 ≤ M.diag2 := by rw [hM]; exact Nat.le_of_lt hshrink
  have hlaw := borel_pow_eigenvalue_cocycle_law M r hhle
  have hcoc_eq : (({ diag3 := 3 ^ wordOddCount w, cocycle := wordDrift w, diag2 := 2 ^ wordEvenCount w } : BorelMat).pow r).cocycle =
      wordDrift (repeatWord r w) := by
    rw [← hM]
    have h1 : (wordToBorel (repeatWord r w)).cocycle = (M.pow r).cocycle := by
      dsimp [M]
      rw [wordToBorel_repeatWord]
    have h2 : (wordToBorel (repeatWord r w)).cocycle = wordDrift (repeatWord r w) := by
      rw [wordToBorel_eq_invariants]
    exact h1.symm.trans h2
  rw [hM] at hlaw
  simp only at hlaw
  rw [hcoc_eq, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (wordOddCount w) r,
      Nat.mul_comm (wordEvenCount w) r] at hlaw
  have hdiff_pow_pos : 0 < 2 ^ (r * wordEvenCount w) - 3 ^ (r * wordOddCount w) := by
    have hlt_pow : (3 ^ wordOddCount w) ^ r < (2 ^ wordEvenCount w) ^ r :=
      pow_lt_pow_base_23d hshrink hr
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (wordOddCount w) r,
        Nat.mul_comm (wordEvenCount w) r] at hlt_pow
    exact Nat.sub_pos_of_lt hlt_pow
  have hdiff_single_pos : 0 < 2 ^ wordEvenCount w - 3 ^ wordOddCount w := Nat.sub_pos_of_lt hshrink
  constructor
  · intro h
    have hmul :
        (2 ^ wordEvenCount w - 3 ^ wordOddCount w) *
            ((2 ^ (r * wordEvenCount w) - 3 ^ (r * wordOddCount w)) * n) =
          (2 ^ wordEvenCount w - 3 ^ wordOddCount w) * wordDrift (repeatWord r w) := by
      calc
        (2 ^ wordEvenCount w - 3 ^ wordOddCount w) *
            ((2 ^ (r * wordEvenCount w) - 3 ^ (r * wordOddCount w)) * n)
            = (2 ^ (r * wordEvenCount w) - 3 ^ (r * wordOddCount w)) *
                ((2 ^ wordEvenCount w - 3 ^ wordOddCount w) * n) := by
                  rw [Nat.mul_left_comm]
        _ = (2 ^ (r * wordEvenCount w) - 3 ^ (r * wordOddCount w)) * wordDrift w := by rw [h]
        _ = (2 ^ wordEvenCount w - 3 ^ wordOddCount w) * wordDrift (repeatWord r w) := hlaw.symm
    exact Nat.eq_of_mul_eq_mul_left hdiff_single_pos hmul
  · intro hr_eq
    have hmul :
        (2 ^ (r * wordEvenCount w) - 3 ^ (r * wordOddCount w)) *
            ((2 ^ wordEvenCount w - 3 ^ wordOddCount w) * n) =
          (2 ^ (r * wordEvenCount w) - 3 ^ (r * wordOddCount w)) * wordDrift w := by
      calc
        (2 ^ (r * wordEvenCount w) - 3 ^ (r * wordOddCount w)) *
            ((2 ^ wordEvenCount w - 3 ^ wordOddCount w) * n)
            = (2 ^ wordEvenCount w - 3 ^ wordOddCount w) *
                ((2 ^ (r * wordEvenCount w) - 3 ^ (r * wordOddCount w)) * n) := by
                  rw [Nat.mul_left_comm]
        _ = (2 ^ wordEvenCount w - 3 ^ wordOddCount w) * wordDrift (repeatWord r w) := by rw [hr_eq]
        _ = (2 ^ (r * wordEvenCount w) - 3 ^ (r * wordOddCount w)) * wordDrift w := hlaw
    exact Nat.eq_of_mul_eq_mul_left hdiff_pow_pos hmul

/-- Compressed shortcut generator matrices in `B(ℚ) ∩ M₂(ℕ)`:
    `true` represents `(3n + 1)/2` (`⟨3, 1, 2⟩`) and `false` represents `n/2` (`⟨1, 0, 2⟩`). -/
def shortcutBranchBorel (b : Bool) : BorelMat :=
  if b then ⟨3, 1, 2⟩ else ⟨1, 0, 2⟩

/-- `k`-step compressed shortcut Borel matrix matching `iterShortcut k n`. -/
def shortcutOrbitBorel : Nat → Nat → BorelMat
  | 0, _ => BorelMat.id
  | k + 1, n => BorelMat.mul (shortcutOrbitBorel k (shortcutStep n)) (shortcutBranchBorel (decide (n % 2 = 1)))

/-- Shortcut Borel Invariants Theorem:
    `shortcutOrbitBorel k n` packs `(3 ^ shortcutOddSteps k n, shortcutDrift k n, 2 ^ k)`. -/
theorem shortcutOrbitBorel_eq_invariants (k n : Nat) :
    shortcutOrbitBorel k n = ⟨3 ^ shortcutOddSteps k n, shortcutDrift k n, 2 ^ k⟩ := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    by_cases hodd : n % 2 = 1
    · have hbr : shortcutBranchBorel (decide (n % 2 = 1)) = ⟨3, 1, 2⟩ := by
        simp [shortcutBranchBorel, hodd]
      have h10 : ¬ ((1 : Nat) = 0) := by decide
      rw [shortcutOrbitBorel, hbr, ih (shortcutStep n)]
      simp only [BorelMat.mul, shortcutOddSteps, shortcutDrift, hodd, h10, ↓reduceIte]
      congr 1
      · rw [Nat.add_comm 1, Nat.pow_add, Nat.pow_one]
      · rw [Nat.mul_one, Nat.mul_comm _ 2]
    · have hpar : n % 2 = 0 := by omega
      have h01 : ¬ ((0 : Nat) = 1) := by decide
      have hbr : shortcutBranchBorel (decide (n % 2 = 1)) = ⟨1, 0, 2⟩ := by
        simp [shortcutBranchBorel, hodd]
      rw [shortcutOrbitBorel, hbr, ih (shortcutStep n)]
      simp only [BorelMat.mul, shortcutOddSteps, shortcutDrift, hpar, h01, ↓reduceIte,
        Nat.zero_add, Nat.mul_one, Nat.mul_zero, Nat.pow_succ]
      congr 1
      exact Nat.mul_comm _ 2

/-- Compressed Shortcut Projective Borel Action Theorem:
    for all `(k, n)`, `shortcutOrbitBorel k n` acts on `(n, 1)` to produce
    `(2 ^ k * iterShortcut k n, 2 ^ k)` and its cocycle equals `shortcutDrift k n`. -/
theorem shortcutBorel_projective_orbit (k n : Nat) :
    (shortcutOrbitBorel k n).cocycle = shortcutDrift k n ∧
    BorelMat.actVec (shortcutOrbitBorel k n) (n, 1) = (2 ^ k * iterShortcut k n, 2 ^ k) := by
  rw [shortcutOrbitBorel_eq_invariants]
  refine ⟨rfl, ?_⟩
  simp only [BorelMat.actVec, Nat.mul_one]
  rw [shortcut_bohm_sontacchi k n]

end CollatzLean
