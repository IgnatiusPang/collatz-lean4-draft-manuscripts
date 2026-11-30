import CollatzLean.ParityAperiodicity
import CollatzLean.NegativeCycles
import CollatzLean.Parity

/-!
# Phase 48: Unconditional Exclusion of All Nontrivial Christoffel & Balanced Cycles (`m → ∞`)

Formalizes the complete, Mathlib-free proof that **no nontrivial Collatz cycle (`x ∉ {1, 2}`)
can have a balanced / Christoffel / periodic-Sturmian parity word** for **any** period `S ≥ 1`
and **any** circuit count `m → ∞` (extending `Stage7Gen2Validation.nontrivial_cycle_exists_multi_halving_fall_le_9125`
from `m ≤ 9,125` and `bᵢ = 1` to all `m ≥ 1` and all balanced slope parameters `A, S, ρ`).

## Five-Step Architecture (Zero Mathlib, Zero `sorry`, Zero `native_decide`)

1. **Non-coprime reduction (`cycle_repeatWord_collapse`, `mechanicalWord_gcd_repeatWord`):**
   Every periodic mechanical word `mechanicalWord A S ρ` (`1 ≤ A < S`) of length `S` with
   `d := Nat.gcd A S` collapses via `d` copies of a primitive coprime Christoffel word of length
   `S' = S / d` and `A' = A / d` (`Nat.Coprime A' S'`), preserving the rational fixed point `x`.
2. **Intercept shifts & cyclic rotations (`mechanicalWord_rotateLeft`):**
   Along any `S'`-periodic shortcut cycle, rotating the orbit by `r` steps transforms the
   parity word by `rotateWordLeft r`, which on `mechanicalWord A' S' ρ` shifts the intercept
   by `ρ + r * A' (mod S')`. Since `Nat.Coprime A' S'`, every intercept `c < S'` is realized
   on the same integer cycle.
3. **Single-swap Galois difference (`christoffel_drift_swap_diff`):**
   Writing the `1`-positions of phase `u^(c)` as `s_j(c) = (j * S' + c) / A'` (`0 ≤ j < A'`),
   the unique `j* < A'` with `(j* * S') % A' = A' - 1` produces a single `+1` jump between
   `c = 0` and `c = 1`:
   `shortcutWordDrift u^(1) - shortcutWordDrift u^(0) = 3 ^ (A' - 1 - j*) * 2 ^ ((j* * S') / A')`.
4. **`{2, 3}`-smoothness gcd obstruction (`christoffel_drift_coprime_denom`):**
   Rotation invariance modulo `|2 ^ S' - 3 ^ A'|` forces `Nat.gcd (shortcutWordDrift (u^(0))) D = 1`
   with `D := natDist (2 ^ S') (3 ^ A')`, so `x ∈ ℕ` forces `|2 ^ S' - 3 ^ A'| = 1`.
5. **Levi ben Gerson mod-8 classification (`no_nontrivial_christoffel_collatz_cycles` &
   `christoffel_minus_cycles_classification`):**
   Mod `8` rules out `2 ^ S' - 3 ^ A' = 1` for all `S' ≥ 3` (`3 ^ A' % 8 ∈ {1, 3}`, never `7`),
   and classifies `3 ^ A' - 2 ^ S' = 1` (`S' ≤ 3`), leaving solely `{1, 2}` for `3n + 1` and
   `{1, 5, 7, 10}` for `3n - 1` across all `m → ∞`.
-/

namespace CollatzLean

private theorem eq_zero_of_zero_dvd {n : Nat} (h : 0 ∣ n) : n = 0 := by
  rcases h with ⟨k, rfl⟩
  simp

private theorem coprime_of_dvd_gcd_one {a b : Nat} (hcop : Nat.Coprime a b) (h : b ∣ a) : b = 1 := by
  have hgcd : b ∣ Nat.gcd a b := Nat.dvd_gcd h (Nat.dvd_refl b)
  rw [hcop] at hgcd
  exact Nat.dvd_one.mp hgcd

/-! ### Part 1: Forward Shortcut Word Algebra, Rotation, & Repetition Collapse -/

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

/-- Concatenation of `d` copies of a word `u`. -/
def christoffelRepeatWord : Nat → List Bool → List Bool
  | 0, _ => []
  | d + 1, u => u ++ christoffelRepeatWord d u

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

private theorem parityVec_succ_right (S x : Nat) :
    parityVec (S + 1) x = parityVec S x ++ [iterShortcut S x % 2 == 1] := by
  induction S generalizing x with
  | zero => rfl
  | succ S ih =>
    rw [parityVec, ih (shortcutStep x), parityVec]
    rfl

theorem parityVec_add (a b x : Nat) :
    parityVec (a + b) x = parityVec a x ++ parityVec b (iterShortcut a x) := by
  induction a generalizing x with
  | zero => simp [parityVec, iterShortcut]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [parityVec, ih, List.cons_append, iterShortcut]

theorem parityVec_shortcut_diophantine (S x : Nat) :
    2 ^ S * iterShortcut S x =
      3 ^ shortcutOnes (parityVec S x) * x + shortcutWordDrift (parityVec S x) := by
  induction S generalizing x with
  | zero => simp [iterShortcut, parityVec, shortcutOnes, shortcutWordDrift]
  | succ S ih =>
    simp only [parityVec, shortcutOnes]
    rcases Nat.mod_two_eq_zero_or_one x with hpar | hpar
    · have hbeq : (x % 2 == 1) = false := by simp [hpar]
      have hstep : shortcutStep x = x / 2 := by unfold shortcutStep; split <;> omega
      have h2x : 2 * shortcutStep x = x := by rw [hstep]; omega
      have ih' := ih (shortcutStep x)
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, shortcutWordDrift]
      calc
        2 ^ (S + 1) * iterShortcut (S + 1) x
            = 2 * (2 ^ S * iterShortcut S (shortcutStep x)) := by
                rw [Nat.pow_succ, Nat.mul_comm (2 ^ S) 2, Nat.mul_assoc, iterShortcut]
        _ = 2 * (3 ^ shortcutOnes (parityVec S (shortcutStep x)) * shortcutStep x +
              shortcutWordDrift (parityVec S (shortcutStep x))) := by rw [ih']
        _ = 3 ^ shortcutOnes (parityVec S (shortcutStep x)) * (2 * shortcutStep x) +
              2 * shortcutWordDrift (parityVec S (shortcutStep x)) := by
                rw [Nat.mul_add, Nat.mul_left_comm 2 _ (shortcutStep x)]
        _ = 3 ^ shortcutOnes (parityVec S (shortcutStep x)) * x +
              2 * shortcutWordDrift (parityVec S (shortcutStep x)) := by rw [h2x]
    · have hbeq : (x % 2 == 1) = true := by simp [hpar]
      have hstep : shortcutStep x = (3 * x + 1) / 2 := by unfold shortcutStep; split <;> omega
      have h2x : 2 * shortcutStep x = 3 * x + 1 := by rw [hstep]; omega
      have ih' := ih (shortcutStep x)
      rw [hbeq]
      simp only [↓reduceIte, shortcutWordDrift]
      rw [Nat.add_comm 1 (shortcutOnes (parityVec S (shortcutStep x))), Nat.pow_succ]
      calc
        2 ^ (S + 1) * iterShortcut (S + 1) x
            = 2 * (2 ^ S * iterShortcut S (shortcutStep x)) := by
                rw [Nat.pow_succ, Nat.mul_comm (2 ^ S) 2, Nat.mul_assoc, iterShortcut]
        _ = 2 * (3 ^ shortcutOnes (parityVec S (shortcutStep x)) * shortcutStep x +
              shortcutWordDrift (parityVec S (shortcutStep x))) := by rw [ih']
        _ = 3 ^ shortcutOnes (parityVec S (shortcutStep x)) * (2 * shortcutStep x) +
              2 * shortcutWordDrift (parityVec S (shortcutStep x)) := by
                rw [Nat.mul_add, Nat.mul_left_comm 2 _ (shortcutStep x)]
        _ = 3 ^ shortcutOnes (parityVec S (shortcutStep x)) * (3 * x + 1) +
              2 * shortcutWordDrift (parityVec S (shortcutStep x)) := by rw [h2x]
        _ = 3 ^ shortcutOnes (parityVec S (shortcutStep x)) * 3 * x +
              (3 ^ shortcutOnes (parityVec S (shortcutStep x)) +
                2 * shortcutWordDrift (parityVec S (shortcutStep x))) := by
                rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.add_assoc]

theorem parityVec_cycle_rotate1 {S x : Nat} (hcyc : iterShortcut S x = x) :
    parityVec S (shortcutStep x) = rotateWordLeft1 (parityVec S x) := by
  cases S with
  | zero => rfl
  | succ k =>
    have h1 := parityVec_succ_right (k + 1) x
    rw [hcyc] at h1
    have hcomm : k + 1 + 1 = 1 + (k + 1) := Nat.add_comm _ _
    rw [hcomm, parityVec_add 1 (k + 1) x] at h1
    have h2 : parityVec 1 x ++ parityVec (k + 1) (iterShortcut 1 x) =
        (x % 2 == 1) :: parityVec (k + 1) (shortcutStep x) := rfl
    have h3 : parityVec (k + 1) x = (x % 2 == 1) :: parityVec k (shortcutStep x) := rfl
    rw [h2, h3] at h1
    have h4 : parityVec (k + 1) (shortcutStep x) = parityVec k (shortcutStep x) ++ [x % 2 == 1] :=
      (List.cons.inj h1).2
    rw [h3, rotateWordLeft1, h4]

theorem parityVec_cycle_rotate (r : Nat) {S x : Nat} (hcyc : iterShortcut S x = x) :
    parityVec S (iterShortcut r x) = rotateWordLeft r (parityVec S x) := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    simp only [iterShortcut, rotateWordLeft]
    have hcyc' : iterShortcut S (shortcutStep x) = shortcutStep x := by
      have h_comm : iterShortcut S (shortcutStep x) = shortcutStep (iterShortcut S x) := by
        have h1 : iterShortcut (1 + S) x = iterShortcut S (iterShortcut 1 x) := iterShortcut_add 1 S x
        have h2 : iterShortcut (S + 1) x = iterShortcut 1 (iterShortcut S x) := iterShortcut_add S 1 x
        rw [Nat.add_comm 1 S] at h1
        rw [h2] at h1
        exact h1.symm
      rw [h_comm, hcyc]
    rw [ih hcyc', parityVec_cycle_rotate1 hcyc]

private theorem parityVec_repeat_slice :
    ∀ (d S' x : Nat) (u : List Bool),
      u.length = S' →
      parityVec (d * S') x = christoffelRepeatWord d u →
      ∀ k : Nat, k < d → parityVec S' (iterShortcut (k * S') x) = u := by
  intro d
  induction d with
  | zero => intro _ _ _ _ _ k hk; omega
  | succ d ih =>
    intro S' x u hlen hrep k hk
    have hrep' : parityVec S' x ++ parityVec (d * S') (iterShortcut S' x) =
        u ++ christoffelRepeatWord d u := by
      have hmul : (d + 1) * S' = S' + d * S' := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hmul, parityVec_add] at hrep
      exact hrep
    have hlen_pv : (parityVec S' x).length = u.length := by rw [parityVec_length, hlen]
    have hsplit : parityVec S' x = u ∧
        parityVec (d * S') (iterShortcut S' x) = christoffelRepeatWord d u :=
      List.append_inj hrep' hlen_pv
    cases k with
    | zero =>
      rw [Nat.zero_mul]
      exact hsplit.1
    | succ k =>
      have ih_k := ih S' (iterShortcut S' x) u hlen hsplit.2 k (by omega)
      have hmul2 : (k + 1) * S' = S' + k * S' := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hmul2, iterShortcut_add]
      exact ih_k

private theorem monotone_affine_lt_orbit (E O C : Nat) (y : Nat → Nat)
    (hlt : O * y 0 + C < E * y 0) :
    ∀ d : Nat, (∀ i, i < d → E * y (i + 1) = O * y i + C) →
    ∀ k, k ≤ d → k = 0 ∨ y k < y 0 := by
  intro d hrec k hk
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    cases k with
    | zero =>
      right
      have h0 := hrec 0 (by omega)
      simp only [Nat.zero_add] at h0
      rcases Nat.lt_or_ge (y 1) (y 0) with hlt1 | hge1
      · exact hlt1
      · have hm := Nat.mul_le_mul_left E hge1
        omega
    | succ k' =>
      have hk1 : k' + 1 ≤ d := by omega
      rcases ih hk1 with h0 | h_lt
      · omega
      · right
        have hstep := hrec (k' + 1) (by omega)
        have h_eq : k' + 1 + 1 = k' + 2 := rfl
        rw [h_eq] at hstep
        have hlt_step : E * y (k' + 2) < E * y 0 := by
          rcases Nat.eq_zero_or_pos O with hO | hO
          · rw [hO, Nat.zero_mul] at hstep hlt
            omega
          · have hm_lt := Nat.mul_lt_mul_of_pos_left h_lt hO
            omega
        rcases Nat.lt_or_ge (y (k' + 2)) (y 0) with hlt2 | hge2
        · exact hlt2
        · have hm2 := Nat.mul_le_mul_left E hge2
          omega

private theorem monotone_affine_gt_orbit (E O C : Nat) (y : Nat → Nat)
    (hgt : E * y 0 < O * y 0 + C) :
    ∀ d : Nat, (∀ i, i < d → E * y (i + 1) = O * y i + C) →
    ∀ k, k ≤ d → k = 0 ∨ y 0 < y k := by
  intro d hrec k hk
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    cases k with
    | zero =>
      right
      have h0 := hrec 0 (by omega)
      simp only [Nat.zero_add] at h0
      rcases Nat.lt_or_ge (y 0) (y 1) with hlt1 | hge1
      · exact hlt1
      · have hm := Nat.mul_le_mul_left E hge1
        omega
    | succ k' =>
      have hk1 : k' + 1 ≤ d := by omega
      rcases ih hk1 with h0 | h_gt
      · omega
      · right
        have hstep := hrec (k' + 1) (by omega)
        have hgt_step : E * y 0 < E * y (k' + 2) := by
          have hmO := Nat.mul_le_mul_left O (Nat.le_of_lt h_gt)
          have : k' + 1 + 1 = k' + 2 := rfl
          rw [this] at hstep
          omega
        rcases Nat.lt_or_ge (y 0) (y (k' + 2)) with hlt2 | hge2
        · exact hlt2
        · have hm2 := Nat.mul_le_mul_left E hge2
          omega

/-- **Periodic Power Collapse:** if a cycle of period `d * S'` (`1 ≤ d`) has parity word
    `christoffelRepeatWord d u` (`u.length = S'`), it already closes in `S'` steps (`iterShortcut S' x = x`). -/
theorem cycle_repeatWord_collapse {d S' x : Nat}
    (hd : 1 ≤ d) {u : List Bool} (hlen : u.length = S')
    (hcyc : iterShortcut (d * S') x = x)
    (hpv : parityVec (d * S') x = christoffelRepeatWord d u) :
    iterShortcut S' x = x ∧ parityVec S' x = u := by
  have hslice := parityVec_repeat_slice d S' x u hlen hpv
  have hpv0 : parityVec S' x = u := by
    have h := hslice 0 hd
    rw [Nat.zero_mul] at h
    exact h
  refine ⟨?_, hpv0⟩
  let y : Nat → Nat := fun k => iterShortcut (k * S') x
  have hrec : ∀ i, i < d → 2 ^ S' * y (i + 1) = 3 ^ shortcutOnes u * y i + shortcutWordDrift u := by
    intro i hi
    have hsm := parityVec_shortcut_diophantine S' (y i)
    rw [hslice i hi] at hsm
    have hm1 : (i + 1) * S' = i * S' + S' := by rw [Nat.add_mul, Nat.one_mul]
    dsimp [y]
    rw [hm1, iterShortcut_add]
    exact hsm
  have hy0 : y 0 = x := by dsimp [y]; rw [Nat.zero_mul]; rfl
  have hyd : y d = x := hcyc
  rcases Nat.lt_trichotomy (3 ^ shortcutOnes u * x + shortcutWordDrift u) (2 ^ S' * x) with
    hlt | heq | hgt
  · have hlt' : 3 ^ shortcutOnes u * y 0 + shortcutWordDrift u < 2 ^ S' * y 0 := by
      rw [hy0]; exact hlt
    have hmono := monotone_affine_lt_orbit (2 ^ S') (3 ^ shortcutOnes u) (shortcutWordDrift u) y
      hlt' d hrec d (Nat.le_refl _)
    rcases hmono with hd0 | hd_lt
    · omega
    · rw [hy0, hyd] at hd_lt
      omega
  · have h1 := hrec 0 hd
    simp only [Nat.zero_add] at h1
    rw [hy0] at h1
    have hy1_eq : 2 ^ S' * y 1 = 2 ^ S' * x := by rw [h1, heq]
    have h2pos : 0 < 2 ^ S' := one_le_pow_pos 2 S' (by decide)
    have hy1 : y 1 = x := Nat.eq_of_mul_eq_mul_left h2pos hy1_eq
    dsimp [y] at hy1
    rw [Nat.one_mul] at hy1
    exact hy1
  · have hgt' : 2 ^ S' * y 0 < 3 ^ shortcutOnes u * y 0 + shortcutWordDrift u := by
      rw [hy0]; exact hgt
    have hmono := monotone_affine_gt_orbit (2 ^ S') (3 ^ shortcutOnes u) (shortcutWordDrift u) y
      hgt' d hrec d (Nat.le_refl _)
    rcases hmono with hd0 | hd_gt
    · omega
    · rw [hy0, hyd] at hd_gt
      omega

/-! ### Part 2: Mechanical / Christoffel Words, Non-Coprime Collapse, & Rotations -/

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

theorem mechanicalBit_shift_k (A S rho k : Nat) :
    mechanicalBit A S rho (k + 1) = mechanicalBit A S (rho + A) k := by
  unfold mechanicalBit
  have h1 : (k + 1) * A + rho = k * A + (rho + A) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_comm A rho]
  have h2 : (k + 1 + 1) * A + rho = (k + 1) * A + (rho + A) := by
    rw [Nat.add_mul (k + 1) 1 A, Nat.one_mul, Nat.add_assoc, Nat.add_comm A rho]
  rw [h1, h2]

private theorem mechFrom_shift_rho (A S rho k m : Nat) :
    mechFrom A S rho (k + 1) m = mechFrom A S (rho + A) k m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    simp only [mechFrom, mechanicalBit_shift_k, ih]

private theorem mechFrom_snoc (A S rho k m : Nat) :
    mechFrom A S rho k (m + 1) = mechFrom A S rho k m ++ [mechanicalBit A S rho (k + m)] := by
  induction m generalizing k with
  | zero => simp [mechFrom]
  | succ m ih =>
    rw [mechFrom, ih (k + 1), mechFrom, List.cons_append, show k + 1 + m = k + (m + 1) by omega]

/-- Left cyclic shift of a mechanical word shifts its intercept `ρ` by `+ A`. -/
theorem mechanicalWord_rotateLeft1 {S : Nat} (hS : 1 ≤ S) (A rho : Nat) :
    rotateWordLeft1 (mechanicalWord A S rho) = mechanicalWord A S (rho + A) := by
  have hS_eq : S = (S - 1) + 1 := by omega
  rw [mechanicalWord_eq_mechFrom, mechanicalWord_eq_mechFrom]
  calc
    rotateWordLeft1 (mechFrom A S rho 0 S)
        = rotateWordLeft1 (mechFrom A S rho 0 ((S - 1) + 1)) := by
            have heq : S = (S - 1) + 1 := hS_eq; rw [← heq]
    _ = mechFrom A S rho 1 (S - 1) ++ [mechanicalBit A S rho 0] := by
            rw [mechFrom, rotateWordLeft1]
    _ = mechFrom A S (rho + A) 0 (S - 1) ++ [mechanicalBit A S (rho + A) (S - 1)] := by
            rw [mechFrom_shift_rho]
            congr 2
            unfold mechanicalBit
            have h0S : 0 < S := hS
            have h1 : (S - 1) * A + (rho + A) = A * S + rho := by
              calc
                (S - 1) * A + (rho + A) = ((S - 1) * A + A) + rho := by omega
                _ = ((S - 1) + 1) * A + rho := by rw [Nat.add_mul, Nat.one_mul]
                _ = S * A + rho := by rw [← hS_eq]
                _ = A * S + rho := by rw [Nat.mul_comm]
            have h2 : (S - 1 + 1) * A + (rho + A) = A * S + (A + rho) := by
              rw [← hS_eq, Nat.mul_comm S A, Nat.add_comm rho A]
            have h3 : (0 + 1) * A + rho = A + rho := by simp
            rw [h1, h2, h3, Nat.zero_mul, Nat.zero_add]
            have hd1 : (A * S + rho) / S = A + rho / S := by
              rw [Nat.mul_comm A S, Nat.mul_add_div h0S]
            have hd2 : (A * S + (A + rho)) / S = A + (A + rho) / S := by
              rw [Nat.mul_comm A S, Nat.mul_add_div h0S]
            rw [hd1, hd2]
            simp
    _ = mechFrom A S (rho + A) 0 ((S - 1) + 1) := by
            rw [mechFrom_snoc, Nat.zero_add]
    _ = mechFrom A S (rho + A) 0 S := by
            have heq : S = (S - 1) + 1 := hS_eq; rw [← heq]

theorem mechanicalWord_rotateLeft {S : Nat} (hS : 1 ≤ S) (A rho r : Nat) :
    rotateWordLeft r (mechanicalWord A S rho) = mechanicalWord A S (rho + r * A) := by
  induction r generalizing rho with
  | zero => simp [rotateWordLeft]
  | succ r ih =>
    simp only [rotateWordLeft, mechanicalWord_rotateLeft1 hS, ih]
    rw [Nat.add_assoc, show (r + 1) * A = A + r * A by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]]

private theorem coprime_div_gcd {a b : Nat} (hb : 0 < b) :
    Nat.Coprime (a / Nat.gcd a b) (b / Nat.gcd a b) := by
  let d := Nat.gcd a b
  have hda : d ∣ a := Nat.gcd_dvd_left a b
  have hdb : d ∣ b := Nat.gcd_dvd_right a b
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · rw [h0] at hdb; have := eq_zero_of_zero_dvd hdb; omega
    · exact hpos
  let g := Nat.gcd (a / d) (b / d)
  have hga : g ∣ a / d := Nat.gcd_dvd_left _ _
  have hgb : g ∣ b / d := Nat.gcd_dvd_right _ _
  have hdga : d * g ∣ a := by
    have hmul := Nat.mul_dvd_mul_left d hga
    rw [Nat.mul_div_cancel' hda] at hmul
    exact hmul
  have hdgb : d * g ∣ b := by
    have hmul := Nat.mul_dvd_mul_left d hgb
    rw [Nat.mul_div_cancel' hdb] at hmul
    exact hmul
  have hdg : d * g ∣ d := Nat.dvd_gcd hdga hdgb
  have hdg_le : d * g ≤ d := Nat.le_of_dvd hd_pos hdg
  have hg1 : g ≤ 1 := by
    rcases Nat.lt_or_ge g 2 with h2 | h2
    · omega
    · exfalso
      have hm := Nat.mul_le_mul_left d h2
      omega
  have hbd_pos : 0 < b / d := by
    rcases Nat.eq_zero_or_pos (b / d) with h0 | hpos
    · have hc := Nat.mul_div_cancel' hdb
      rw [h0, Nat.mul_zero] at hc
      omega
    · exact hpos
  have hg_pos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h0 | hpos
    · rw [h0] at hgb; have := eq_zero_of_zero_dvd hgb; omega
    · exact hpos
  change g = 1
  omega

private theorem mechanicalBit_div_gcd {A S rho : Nat} (hS : 0 < S) (k : Nat) :
    let d := Nat.gcd A S
    mechanicalBit A S rho k = mechanicalBit (A / d) (S / d) (rho / d) k := by
  intro d
  have hda : d ∣ A := Nat.gcd_dvd_left A S
  have hds : d ∣ S := Nat.gcd_dvd_right A S
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · rw [h0] at hds; have := eq_zero_of_zero_dvd hds; omega
    · exact hpos
  have hA_eq : A = (A / d) * d := (Nat.div_mul_cancel hda).symm
  have hS_eq : S = (S / d) * d := (Nat.div_mul_cancel hds).symm
  have hdiv_num : ∀ m : Nat, (m * A + rho) / S = (m * (A / d) + rho / d) / (S / d) := by
    intro m
    have hr : rho = d * (rho / d) + rho % d := (Nat.div_add_mod rho d).symm
    have hnum : (m * A + rho) / d = m * (A / d) + rho / d := by
      calc
        (m * A + rho) / d
            = (d * (m * (A / d) + rho / d) + rho % d) / d := by
                congr 1
                calc
                  m * A + rho = m * ((A / d) * d) + (d * (rho / d) + rho % d) := by
                    rw [← hA_eq, ← hr]
                  _ = d * (m * (A / d) + rho / d) + rho % d := by
                    rw [Nat.mul_add, Nat.mul_comm (A / d) d, Nat.mul_left_comm m d (A / d),
                      Nat.add_assoc]
        _ = (m * (A / d) + rho / d) + (rho % d) / d := Nat.mul_add_div hd_pos _ _
        _ = m * (A / d) + rho / d := by rw [Nat.div_eq_of_lt (Nat.mod_lt rho hd_pos), Nat.add_zero]
    rw [← hnum, Nat.div_div_eq_div_mul, Nat.mul_comm d (S / d), ← hS_eq]
  unfold mechanicalBit
  rw [hdiv_num k, hdiv_num (k + 1)]

private theorem mechanicalBit_periodic (A' S' rho' : Nat) (hS' : 0 < S') :
    ∀ k : Nat, mechanicalBit A' S' rho' (k + S') = mechanicalBit A' S' rho' k := by
  intro k
  unfold mechanicalBit
  have h1 : ((k + S') * A' + rho') / S' = (k * A' + rho') / S' + A' := by
    calc
      ((k + S') * A' + rho') / S'
          = ((k * A' + rho') + S' * A') / S' := by
              congr 1
              rw [Nat.add_mul]
              omega
      _ = (k * A' + rho') / S' + A' := Nat.add_mul_div_left _ _ hS'
  have h2 : ((k + S' + 1) * A' + rho') / S' = ((k + 1) * A' + rho') / S' + A' := by
    calc
      ((k + S' + 1) * A' + rho') / S'
          = (((k + 1) * A' + rho') + S' * A') / S' := by
              congr 1
              rw [show k + S' + 1 = (k + 1) + S' by omega, Nat.add_mul]
              omega
      _ = ((k + 1) * A' + rho') / S' + A' := Nat.add_mul_div_left _ _ hS'
  rw [h1, h2]
  simp

private theorem mechFrom_add (A' S' rho' k m n : Nat) :
    mechFrom A' S' rho' k (m + n) = mechFrom A' S' rho' k m ++ mechFrom A' S' rho' (k + m) n := by
  induction m generalizing k with
  | zero => simp [mechFrom]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [mechFrom, ih (k + 1), List.cons_append, Nat.add_assoc, Nat.add_comm 1 m]

private theorem mechFrom_shift_S' (A' S' rho' : Nat) (hS' : 0 < S') (k m : Nat) :
    mechFrom A' S' rho' (k + S') m = mechFrom A' S' rho' k m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    simp only [mechFrom, mechanicalBit_periodic A' S' rho' hS' k]
    have heq : k + S' + 1 = (k + 1) + S' := by omega
    rw [heq, ih (k + 1)]

private theorem mechFrom_div_gcd {A S rho : Nat} (hS : 0 < S) :
    ∀ (m k0 : Nat),
      mechFrom A S rho k0 m = mechFrom (A / Nat.gcd A S) (S / Nat.gcd A S) (rho / Nat.gcd A S) k0 m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro k0
    simp only [mechFrom, mechanicalBit_div_gcd hS k0, ih (k0 + 1)]

/-- Non-coprime `gcd` collapse on mechanical words:
    `mechanicalWord A S rho = christoffelRepeatWord d (mechanicalWord (A / d) (S / d) (rho / d))`. -/
theorem mechanicalWord_gcd_repeatWord {A S : Nat} (hS : 0 < S) (rho : Nat) :
    let d := Nat.gcd A S
    mechanicalWord A S rho = christoffelRepeatWord d (mechanicalWord (A / d) (S / d) (rho / d)) := by
  intro d
  have hds : d ∣ S := Nat.gcd_dvd_right A S
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · rw [h0] at hds; have := eq_zero_of_zero_dvd hds; omega
    · exact hpos
  let S' := S / d
  let A' := A / d
  let rho' := rho / d
  have hS_eq : S = d * S' := (Nat.mul_div_cancel' hds).symm
  have hS'_pos : 0 < S' := by
    rcases Nat.eq_zero_or_pos S' with h0 | hpos
    · rw [h0, Nat.mul_zero] at hS_eq; omega
    · exact hpos
  have h_eq_from : ∀ d0 k0 : Nat,
      mechFrom A S rho k0 (d0 * S') =
        christoffelRepeatWord d0 (mechFrom A' S' rho' k0 S') := by
    intro d0
    induction d0 with
    | zero => intro _; simp [mechFrom, christoffelRepeatWord]
    | succ d0 ih =>
      intro k0
      have hmul : (d0 + 1) * S' = S' + d0 * S' := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hmul, mechFrom_add, christoffelRepeatWord]
      have hhead : mechFrom A S rho k0 S' = mechFrom A' S' rho' k0 S' :=
        mechFrom_div_gcd hS S' k0
      have htail : mechFrom A S rho (k0 + S') (d0 * S') =
          christoffelRepeatWord d0 (mechFrom A' S' rho' k0 S') := by
        rw [ih (k0 + S'), mechFrom_shift_S' A' S' rho' hS'_pos k0 S']
      rw [hhead, htail]
  rw [mechanicalWord_eq_mechFrom, mechanicalWord_eq_mechFrom]
  have h_lhs : mechFrom A S rho 0 S = mechFrom A S rho 0 (d * S') := by rw [← hS_eq]
  rw [h_lhs, h_eq_from d 0]

/-! ### Part 3: Galois `1`-Position Sum & Single-Swap Difference (`c = 0` vs `c = 1`) -/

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

private theorem nodup_map_of_inj (f : Nat → Nat) (l : List Nat) (hl : l.Nodup)
    (hinj : ∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2 (fun x y hx hy hxy => hinj x y (List.mem_cons_of_mem a hx)
      (List.mem_cons_of_mem a hy) hxy)⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hfb⟩
    have hab : b = a := hinj b a (List.mem_cons_of_mem a hb) List.mem_cons_self hfb
    rw [hab] at hb
    exact hl.1 hb

private theorem nodup_length_le_bound :
    ∀ (M : Nat) (l : List Nat), l.Nodup → (∀ y, y ∈ l → y < M) → l.length ≤ M := by
  intro M
  induction M with
  | zero =>
    intro l _ hlt
    cases l with
    | nil => simp
    | cons a _ => exact absurd (hlt a List.mem_cons_self) (by omega)
  | succ m ih =>
    intro l hnd hlt
    by_cases hm_mem : m ∈ l
    · have hnd' := hnd.erase m
      have hlt' : ∀ y, y ∈ l.erase m → y < m := by
        intro y hy
        have hne : y ≠ m := fun h => hnd.not_mem_erase (h ▸ hy)
        have := hlt y ((List.mem_erase_of_ne hne).mp hy)
        omega
      have hle := ih (l.erase m) hnd' hlt'
      have her := List.length_erase_of_mem hm_mem
      have hpos := List.length_pos_of_mem hm_mem
      omega
    · have hlt' : ∀ y, y ∈ l → y < m := by
        intro y hy
        have := hlt y hy
        have hne : y ≠ m := fun h => hm_mem (h ▸ hy)
        omega
      exact Nat.le_trans (ih l hnd hlt') (Nat.le_succ m)

private theorem nodup_range_map_surj {M : Nat} (f : Nat → Nat)
    (hrng : ∀ x, x < M → f x < M)
    (hinj : ∀ x y, x < M → y < M → f x = f y → x = y) :
    ∀ target, target < M → ∃ x, x < M ∧ f x = target := by
  intro target htarget
  let l := (List.range M).map f
  have hnd : l.Nodup :=
    nodup_map_of_inj f (List.range M) List.nodup_range (fun x y hx hy =>
      hinj x y (List.mem_range.mp hx) (List.mem_range.mp hy))
  by_cases hmem : target ∈ l
  · rw [List.mem_map] at hmem
    rcases hmem with ⟨x, hx, hfx⟩
    exact ⟨x, List.mem_range.mp hx, hfx⟩
  · exfalso
    have hnd' : (target :: l).Nodup := List.nodup_cons.mpr ⟨hmem, hnd⟩
    have hlt' : ∀ y, y ∈ (target :: l) → y < M := by
      intro y hy
      cases List.mem_cons.mp hy with
      | inl heq => subst heq; exact htarget
      | inr hmeml =>
        rw [List.mem_map] at hmeml
        rcases hmeml with ⟨x, hx, hfx⟩
        subst hfx
        exact hrng x (List.mem_range.mp hx)
    have hle := nodup_length_le_bound M (target :: l) hnd' hlt'
    have hlen : (target :: l).length = M + 1 := by simp [l]
    omega

theorem mod_mul_inj {M a x y : Nat} (hcop : Nat.Coprime a M)
    (hx : x < M) (hy : y < M) (hmod : (x * a) % M = (y * a) % M) : x = y := by
  rcases Nat.lt_trichotomy x y with hxy | rfl | hyx
  · exfalso
    have hdvd : M ∣ (y - x) * a := by
      have hsub : (y - x) * a = y * a - x * a := Nat.sub_mul y x a
      have hmod_sub : (y * a - x * a) % M = 0 := by
        have hy_le : x * a ≤ y * a := Nat.mul_le_mul_right a (Nat.le_of_lt hxy)
        have h1 := Nat.div_add_mod (x * a) M
        have h2 := Nat.div_add_mod (y * a) M
        have hd_eq : y * a - x * a = M * (y * a / M - x * a / M) := by
          rw [Nat.mul_sub]
          omega
        rw [hd_eq, Nat.mul_mod_right]
      rw [hsub]
      exact Nat.dvd_of_mod_eq_zero hmod_sub
    have hM_dvd : M ∣ y - x := hcop.symm.dvd_of_dvd_mul_right hdvd
    have hle := Nat.le_of_dvd (by omega : 0 < y - x) hM_dvd
    omega
  · rfl
  · exfalso
    have hdvd : M ∣ (x - y) * a := by
      have hsub : (x - y) * a = x * a - y * a := Nat.sub_mul x y a
      have hmod_sub : (x * a - y * a) % M = 0 := by
        have hx_le : y * a ≤ x * a := Nat.mul_le_mul_right a (Nat.le_of_lt hyx)
        have h1 := Nat.div_add_mod (y * a) M
        have h2 := Nat.div_add_mod (x * a) M
        have hd_eq : x * a - y * a = M * (x * a / M - y * a / M) := by
          rw [Nat.mul_sub]
          omega
        rw [hd_eq, Nat.mul_mod_right]
      rw [hsub]
      exact Nat.dvd_of_mod_eq_zero hmod_sub
    have hM_dvd : M ∣ x - y := hcop.symm.dvd_of_dvd_mul_right hdvd
    have hle := Nat.le_of_dvd (by omega : 0 < x - y) hM_dvd
    omega

theorem mod_mul_surj {M a : Nat} (hM : 0 < M) (hcop : Nat.Coprime a M) :
    ∀ target, target < M → ∃ x, x < M ∧ (x * a) % M = target :=
  nodup_range_map_surj (fun x => (x * a) % M) (fun _ _ => Nat.mod_lt _ hM)
    (fun _ _ hx hy hmod => mod_mul_inj hcop hx hy hmod)

private theorem div_succ_eq_of_mod_lt {n M : Nat} (hM : 0 < M) (hlt : n % M < M - 1) :
    (n + 1) / M = n / M := by
  have h1 := Nat.div_add_mod n M
  have h2 : n + 1 = M * (n / M) + (n % M + 1) := by omega
  rw [h2, Nat.mul_add_div hM, Nat.div_eq_of_lt (by omega : n % M + 1 < M), Nat.add_zero]

private theorem div_succ_eq_succ_of_mod_eq {n M : Nat} (hM : 0 < M) (heq : n % M = M - 1) :
    (n + 1) / M = n / M + 1 := by
  have h1 := Nat.div_add_mod n M
  have h2 : n + 1 = M * (n / M + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [h2, Nat.mul_div_cancel_left _ hM]

private theorem christoffelTailSum_add_eq_diff {A' S' : Nat} (hA : 1 ≤ A') (hcop : Nat.Coprime S' A')
    (jstar : Nat) (hjstar_lt : jstar < A') (hjstar_mod : (jstar * S') % A' = A' - 1) :
    ∀ r : Nat, r ≤ A' →
      christoffelTailSum A' S' 1 r =
        christoffelTailSum A' S' 0 r +
          (if A' - jstar ≤ r then 3 ^ (A' - 1 - jstar) * 2 ^ ((jstar * S') / A') else 0) := by
  intro r hr
  induction r with
  | zero =>
    have hnot : ¬ A' - jstar ≤ 0 := by omega
    simp [christoffelTailSum, hnot]
  | succ r ih =>
    have ihr := ih (by omega)
    simp only [christoffelTailSum, Nat.add_zero]
    by_cases hj_eq : A' - 1 - r = jstar
    · have hr_eq : r = A' - 1 - jstar := by omega
      have hdiv : ((A' - 1 - r) * S' + 1) / A' = ((A' - 1 - r) * S') / A' + 1 := by
        rw [hj_eq]
        exact div_succ_eq_succ_of_mod_eq hA hjstar_mod
      have hpow2 : 2 ^ (((A' - 1 - r) * S') / A' + 1) =
          2 ^ (((A' - 1 - r) * S') / A') + 2 ^ (((A' - 1 - r) * S') / A') := by
        rw [Nat.pow_succ]
        omega
      have hc1 : ¬ A' - jstar ≤ r := by omega
      have hc2 : A' - jstar ≤ r + 1 := by omega
      rw [hdiv, hpow2, ihr]
      simp only [hc1, hc2, ↓reduceIte]
      rw [hj_eq, hr_eq, Nat.add_zero, Nat.mul_add]
      omega
    · have hj_lt : A' - 1 - r < A' := by omega
      have hj_mod_ne : ((A' - 1 - r) * S') % A' ≠ A' - 1 := by
        intro heq
        exact hj_eq (mod_mul_inj hcop hj_lt hjstar_lt (heq.trans hjstar_mod.symm))
      have hj_mod_lt : ((A' - 1 - r) * S') % A' < A' - 1 := by
        have := Nat.mod_lt ((A' - 1 - r) * S') hA
        omega
      have hdiv : ((A' - 1 - r) * S' + 1) / A' = ((A' - 1 - r) * S') / A' :=
        div_succ_eq_of_mod_lt hA hj_mod_lt
      rw [hdiv, ihr]
      by_cases hle : A' - jstar ≤ r
      · have hle' : A' - jstar ≤ r + 1 := by omega
        simp only [hle, hle', ↓reduceIte]
        omega
      · have hle' : ¬ A' - jstar ≤ r + 1 := by omega
        simp only [hle, hle', ↓reduceIte]
        omega

/-- **Single-Swap Exact Formula (`c = 0` vs `c = 1`):**
    `shortcutWordDrift u^(1) = shortcutWordDrift u^(0) + 3 ^ (A' - 1 - j*) * 2 ^ ((j* * S') / A')`. -/
theorem christoffel_drift_swap_diff {A' S' : Nat}
    (hA : 1 ≤ A') (hAS : A' < S') (hcop : Nat.Coprime A' S') :
    ∃ jstar : Nat, jstar < A' ∧ (jstar * S') % A' = A' - 1 ∧
      shortcutWordDrift (mechanicalWord A' S' (S' - 2)) =
        shortcutWordDrift (mechanicalWord A' S' (S' - 1)) +
          3 ^ (A' - 1 - jstar) * 2 ^ ((jstar * S') / A') := by
  have hc0 : (0 : Nat) < S' := by omega
  have hc1 : (1 : Nat) < S' := by omega
  obtain ⟨jstar, hjstar_lt, hjstar_mod⟩ := mod_mul_surj hA hcop.symm (A' - 1) (by omega)
  refine ⟨jstar, hjstar_lt, hjstar_mod, ?_⟩
  have h0 := (mechanicalWord_shortcutOnes_and_drift hA hAS hc0).2
  have h1 := (mechanicalWord_shortcutOnes_and_drift hA hAS hc1).2
  have hdiff := christoffelTailSum_add_eq_diff hA hcop.symm jstar hjstar_lt hjstar_mod A' (Nat.le_refl _)
  have hle : A' - jstar ≤ A' := by omega
  simp only [hle, ↓reduceIte] at hdiff
  have hs0 : S' - 1 - 0 = S' - 1 := by omega
  have hs1 : S' - 1 - 1 = S' - 2 := by omega
  rw [hs0] at h0
  rw [hs1] at h1
  rw [h0, h1]
  exact hdiff

/-! ### Part 4: Universal `{2, 3}`-Smoothness & Levi ben Gerson Mod-8 Classification -/

theorem coprime_23_of_natDist_pow {A' S' : Nat} (hA : 1 ≤ A') (hS : 1 ≤ S') :
    Nat.Coprime (natDist (2 ^ S') (3 ^ A')) 2 ∧ Nat.Coprime (natDist (2 ^ S') (3 ^ A')) 3 := by
  have hS_split : S' = (S' - 1) + 1 := by omega
  have hA_split : A' = (A' - 1) + 1 := by omega
  have h2even : 2 ^ S' % 2 = 0 := by rw [hS_split, Nat.pow_succ]; omega
  have h3odd : 3 ^ A' % 2 = 1 := by
    clear hS hS_split hA hA_split h2even
    induction A' with
    | zero => simp
    | succ a ih => rw [Nat.pow_succ]; omega
  have h3dvd : 3 ^ A' % 3 = 0 := by rw [hA_split, Nat.pow_succ]; omega
  have h2ndvd : 2 ^ S' % 3 = 1 ∨ 2 ^ S' % 3 = 2 := by
    clear hA hA_split hS hS_split h2even h3odd h3dvd
    induction S' with
    | zero => simp
    | succ s ih =>
      rw [Nat.pow_succ]
      rcases ih with h | h <;> omega
  let D := natDist (2 ^ S') (3 ^ A')
  have hD_odd : D % 2 = 1 := by unfold D natDist; omega
  have hD_mod3 : D % 3 ≠ 0 := by
    unfold D natDist
    rcases h2ndvd with h | h <;> omega
  have hcop2 : Nat.Coprime D 2 := by
    rw [Nat.Coprime]
    have hgd := Nat.gcd_dvd_right D 2
    have hgd_l := Nat.gcd_dvd_left D 2
    have hle : Nat.gcd D 2 ≤ 2 := Nat.le_of_dvd (by decide) hgd
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · have hpos : 0 < Nat.gcd D 2 := by
        rcases Nat.eq_zero_or_pos (Nat.gcd D 2) with h0 | hp
        · rw [h0] at hgd; have := eq_zero_of_zero_dvd hgd; omega
        · exact hp
      omega
    · rw [heq] at hgd_l
      omega
  have hcop3 : Nat.Coprime D 3 := by
    rw [Nat.Coprime]
    have hgd := Nat.gcd_dvd_right D 3
    have hgd_l := Nat.gcd_dvd_left D 3
    have hle : Nat.gcd D 3 ≤ 3 := Nat.le_of_dvd (by decide) hgd
    have hne0 : Nat.gcd D 3 ≠ 0 := by
      intro h0; rw [h0] at hgd; have := eq_zero_of_zero_dvd hgd; omega
    have hmod_le : Nat.gcd D 3 = 1 ∨ Nat.gcd D 3 = 2 ∨ Nat.gcd D 3 = 3 := by omega
    rcases hmod_le with h1 | h2 | h3
    · exact h1
    · exfalso; rw [h2] at hgd; omega
    · exfalso; rw [h3] at hgd_l; omega
  exact ⟨hcop2, hcop3⟩

private theorem dvd_rotateWordLeft1_iff {g : Nat} (hg2 : Nat.Coprime g 2) (hg3 : Nat.Coprime g 3)
    (w : List Bool) (hdD : g ∣ natDist (2 ^ w.length) (3 ^ shortcutOnes w)) :
    g ∣ shortcutWordDrift (rotateWordLeft1 w) ↔ g ∣ shortcutWordDrift w := by
  cases w with
  | nil => simp [rotateWordLeft1]
  | cons b bs =>
    cases b
    · have h1 : shortcutWordDrift (false :: bs) = 2 * shortcutWordDrift bs := rfl
      have h2 : shortcutWordDrift (rotateWordLeft1 (false :: bs)) =
          1 * shortcutWordDrift bs + 2 ^ bs.length * 0 := by
        simp only [rotateWordLeft1]
        rw [shortcutWordDrift_append]
        simp [shortcutOnes, shortcutWordDrift]
      rw [h1, h2, Nat.one_mul, Nat.mul_zero, Nat.add_zero]
      constructor
      · intro h; exact Nat.dvd_mul_left_of_dvd h 2
      · intro h; exact hg2.dvd_of_dvd_mul_left h
    · let O := 3 ^ shortcutOnes bs
      let E := 2 ^ bs.length
      let C := shortcutWordDrift bs
      have hC1 : shortcutWordDrift (true :: bs) = O + 2 * C := rfl
      have hC2 : shortcutWordDrift (rotateWordLeft1 (true :: bs)) = 3 * C + E := by
        simp only [rotateWordLeft1]
        rw [shortcutWordDrift_append]
        simp [shortcutOnes, shortcutWordDrift, E, C]
      have h_rel : 3 * shortcutWordDrift (true :: bs) + natDist (2 * E) (3 * O) =
          2 * shortcutWordDrift (rotateWordLeft1 (true :: bs)) ∨
          2 * shortcutWordDrift (rotateWordLeft1 (true :: bs)) + natDist (2 * E) (3 * O) =
            3 * shortcutWordDrift (true :: bs) := by
        rw [hC1, hC2]
        unfold natDist
        omega
      have hdD' : g ∣ natDist (2 * E) (3 * O) := by
        have hlen : (true :: bs).length = bs.length + 1 := rfl
        have ho : shortcutOnes (true :: bs) = shortcutOnes bs + 1 := by
          simp [shortcutOnes]; omega
        rw [hlen, ho, Nat.pow_succ, Nat.mul_comm E 2, Nat.pow_succ, Nat.mul_comm O 3] at hdD
        exact hdD
      constructor
      · intro hrot
        have h3 : g ∣ 3 * shortcutWordDrift (true :: bs) := by
          rcases h_rel with hr | hr
          · have h2rot := Nat.dvd_mul_left_of_dvd hrot 2
            rw [← hr] at h2rot
            exact (Nat.dvd_add_left hdD').mp h2rot
          · rw [← hr]
            exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd hrot 2) hdD'
        exact hg3.dvd_of_dvd_mul_left h3
      · intro hw
        have h2 : g ∣ 2 * shortcutWordDrift (rotateWordLeft1 (true :: bs)) := by
          rcases h_rel with hr | hr
          · rw [← hr]
            exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd hw 3) hdD'
          · have h3w := Nat.dvd_mul_left_of_dvd hw 3
            rw [← hr] at h3w
            exact (Nat.dvd_add_left hdD').mp h3w
        exact hg2.dvd_of_dvd_mul_left h2

private theorem dvd_rotateWordLeft_iff {g : Nat} (hg2 : Nat.Coprime g 2) (hg3 : Nat.Coprime g 3)
    (r : Nat) (w : List Bool) (hdD : g ∣ natDist (2 ^ w.length) (3 ^ shortcutOnes w)) :
    g ∣ shortcutWordDrift (rotateWordLeft r w) ↔ g ∣ shortcutWordDrift w := by
  induction r generalizing w with
  | zero => simp [rotateWordLeft]
  | succ r ih =>
    simp only [rotateWordLeft]
    have hdD1 : g ∣ natDist (2 ^ (rotateWordLeft1 w).length) (3 ^ shortcutOnes (rotateWordLeft1 w)) := by
      have hlen1 : (rotateWordLeft1 w).length = w.length := by cases w <;> simp [rotateWordLeft1]
      rw [hlen1, shortcutOnes_rotateWordLeft1]
      exact hdD
    exact (ih (rotateWordLeft1 w) hdD1).trans (dvd_rotateWordLeft1_iff hg2 hg3 w hdD)

/-- **Universal Lowest-Terms Christoffel Theorem:**
    for every coprime `1 ≤ A' < S'` and every intercept `rho : Nat`,
    `Nat.Coprime (shortcutWordDrift (mechanicalWord A' S' rho)) (natDist (2 ^ S') (3 ^ A'))`. -/
theorem christoffel_drift_coprime_denom {A' S' : Nat}
    (hA : 1 ≤ A') (hAS : A' < S') (hcop : Nat.Coprime A' S') (rho : Nat) :
    Nat.Coprime (shortcutWordDrift (mechanicalWord A' S' rho)) (natDist (2 ^ S') (3 ^ A')) := by
  let D := natDist (2 ^ S') (3 ^ A')
  let u0 := mechanicalWord A' S' (S' - 1)
  let u1 := mechanicalWord A' S' (S' - 2)
  let g := Nat.gcd (shortcutWordDrift u0) D
  have hg_u0 : g ∣ shortcutWordDrift u0 := Nat.gcd_dvd_left _ _
  have hg_D : g ∣ D := Nat.gcd_dvd_right _ _
  have hS1 : 1 ≤ S' := by omega
  have hcop23 := coprime_23_of_natDist_pow hA hS1
  have hg2 : Nat.Coprime g 2 := hcop23.1.coprime_dvd_left hg_D
  have hg3 : Nat.Coprime g 3 := hcop23.2.coprime_dvd_left hg_D
  have hS_pos : 0 < S' := by omega
  have hlen_u0 : u0.length = S' := mechanicalWord_length A' S' (S' - 1)
  have hones_u0 : shortcutOnes u0 = A' := (mechanicalWord_shortcutOnes_and_drift hA hAS hS_pos).1
  have hg_D_u0 : g ∣ natDist (2 ^ u0.length) (3 ^ shortcutOnes u0) := by
    rw [hlen_u0, hones_u0]; exact hg_D
  obtain ⟨r_swap, _, hr_swap⟩ := mod_mul_surj hS_pos hcop (S' - 1) (by omega)
  have hu1_rot : rotateWordLeft r_swap u0 = u1 := by
    dsimp [u0, u1]
    rw [mechanicalWord_rotateLeft hS1, mechanicalWord_mod_S hS_pos A' (S' - 1 + r_swap * A')]
    have hmod_eq : (S' - 1 + r_swap * A') % S' = S' - 2 := by
      have h1 : S' * (r_swap * A' / S') + r_swap * A' % S' = r_swap * A' := Nat.div_add_mod _ _
      have h2 : S' - 1 + r_swap * A' = S' * (r_swap * A' / S' + 1) + (S' - 2) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [h2, Nat.add_comm, Nat.mul_comm S', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : S' - 2 < S')]
    rw [hmod_eq]
  have hg_u1 : g ∣ shortcutWordDrift u1 := by
    rw [← hu1_rot]
    exact (dvd_rotateWordLeft_iff hg2 hg3 r_swap u0 hg_D_u0).mpr hg_u0
  obtain ⟨jstar, _, _, hswap_eq⟩ := christoffel_drift_swap_diff hA hAS hcop
  have hg_pow : g ∣ 3 ^ (A' - 1 - jstar) * 2 ^ ((jstar * S') / A') := by
    have hswap' : shortcutWordDrift u1 =
        shortcutWordDrift u0 + 3 ^ (A' - 1 - jstar) * 2 ^ ((jstar * S') / A') := hswap_eq
    rw [hswap'] at hg_u1
    exact (Nat.dvd_add_right hg_u0).mp hg_u1
  have hg_pow2 : Nat.Coprime g (2 ^ ((jstar * S') / A')) :=
    hg2.pow_right ((jstar * S') / A')
  have hg_pow3 : Nat.Coprime g (3 ^ (A' - 1 - jstar)) :=
    hg3.pow_right (A' - 1 - jstar)
  have hg_prod : Nat.Coprime g (3 ^ (A' - 1 - jstar) * 2 ^ ((jstar * S') / A')) :=
    hg_pow3.mul_right hg_pow2
  have hg_eq1 : g = 1 := coprime_of_dvd_gcd_one hg_prod.symm hg_pow
  have hcop_u0 : Nat.Coprime (shortcutWordDrift u0) D := hg_eq1
  let target := (rho % S' + 1) % S'
  obtain ⟨r_rho, _, hr_rho⟩ := mod_mul_surj hS_pos hcop target (Nat.mod_lt _ hS_pos)
  have h_rot_rho : rotateWordLeft r_rho u0 = mechanicalWord A' S' rho := by
    dsimp [u0]
    rw [mechanicalWord_rotateLeft hS1, mechanicalWord_mod_S hS_pos A' (S' - 1 + r_rho * A'),
      mechanicalWord_mod_S hS_pos A' rho]
    have hmod_eq : (S' - 1 + r_rho * A') % S' = rho % S' := by
      have h1 : S' * (r_rho * A' / S') + r_rho * A' % S' = r_rho * A' := Nat.div_add_mod _ _
      have h2 : rho % S' < S' := Nat.mod_lt rho hS_pos
      by_cases hltS : rho % S' + 1 < S'
      · have hr2 : target = rho % S' + 1 := Nat.mod_eq_of_lt hltS
        rw [hr2] at hr_rho
        have hsplit : S' - 1 + r_rho * A' = S' * (r_rho * A' / S' + 1) + rho % S' := by
          rw [Nat.mul_add, Nat.mul_one]
          omega
        rw [hsplit, Nat.add_comm, Nat.mul_comm S', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]
      · have hr2 : target = 0 := by
          have h_eqS : rho % S' + 1 = S' := by omega
          dsimp [target]
          rw [h_eqS, Nat.mod_self]
        rw [hr2] at hr_rho
        have hsplit : S' - 1 + r_rho * A' = S' * (r_rho * A' / S') + rho % S' := by omega
        rw [hsplit, Nat.add_comm, Nat.mul_comm S', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]
    rw [hmod_eq]
  rw [← h_rot_rho]
  let g_r := Nat.gcd (shortcutWordDrift (rotateWordLeft r_rho u0)) D
  have hgr_rot : g_r ∣ shortcutWordDrift (rotateWordLeft r_rho u0) := Nat.gcd_dvd_left _ _
  have hgr_D : g_r ∣ D := Nat.gcd_dvd_right _ _
  have hgr2 : Nat.Coprime g_r 2 := hcop23.1.coprime_dvd_left hgr_D
  have hgr3 : Nat.Coprime g_r 3 := hcop23.2.coprime_dvd_left hgr_D
  have hgr_D_u0 : g_r ∣ natDist (2 ^ u0.length) (3 ^ shortcutOnes u0) := by
    rw [hlen_u0, hones_u0]; exact hgr_D
  have hgr_u0 : g_r ∣ shortcutWordDrift u0 :=
    (dvd_rotateWordLeft_iff hgr2 hgr3 r_rho u0 hgr_D_u0).mp hgr_rot
  have hgr_g0 : g_r ∣ Nat.gcd (shortcutWordDrift u0) D := Nat.dvd_gcd hgr_u0 hgr_D
  rw [hcop_u0] at hgr_g0
  exact Nat.dvd_one.mp hgr_g0

private theorem three_pow_mod_eight (n : Nat) : 3 ^ n % 8 = 1 ∨ 3 ^ n % 8 = 3 := by
  induction n with
  | zero => left; decide
  | succ n ih =>
    rw [Nat.pow_succ]
    rcases ih with h | h
    · right; omega
    · left; omega

private theorem three_pow_mod_eight_eq_one_even {n : Nat} (h : 3 ^ n % 8 = 1) :
    ∃ m : Nat, n = 2 * m := by
  refine ⟨n / 2, ?_⟩
  have hr : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hr with h0 | h1
  · omega
  · exfalso
    have hsplit : n = 2 * (n / 2) + 1 := by omega
    have heven : 3 ^ (2 * (n / 2)) % 8 = 1 := by
      clear h h1 hsplit
      induction (n / 2) with
      | zero => decide
      | succ k ih =>
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.pow_add]
        omega
    rw [hsplit, Nat.pow_succ] at h
    omega

/-- **Levi ben Gerson `2^S' - 3^A' = 1` Classification:**
    the unique positive integer solution (`A' ≥ 1`) is `(A', S') = (1, 2)`. -/
theorem two_pow_sub_three_pow_eq_one {A' S' : Nat}
    (hA : 1 ≤ A') (hlt : 3 ^ A' < 2 ^ S') (heq : 2 ^ S' - 3 ^ A' = 1) :
    A' = 1 ∧ S' = 2 := by
  rcases Nat.lt_or_ge S' 3 with hS_lt3 | hS_ge3
  · cases S' with
    | zero =>
      have h3 : 3 ^ 1 ≤ 3 ^ A' := Nat.pow_le_pow_right (by decide) hA
      omega
    | succ s =>
      cases s with
      | zero =>
        have h3 : 3 ^ 1 ≤ 3 ^ A' := Nat.pow_le_pow_right (by decide) hA
        omega
      | succ s2 =>
        have hs20 : s2 = 0 := by omega
        subst hs20
        have h3A : 3 ^ A' = 3 := by omega
        have hA1 : A' = 1 := by
          rcases Nat.lt_or_ge A' 2 with hA2 | hA2
          · omega
          · have : 3 ^ 2 ≤ 3 ^ A' := Nat.pow_le_pow_right (by decide) hA2
            omega
        exact ⟨hA1, rfl⟩
  · exfalso
    have h8 : 2 ^ S' = 8 * 2 ^ (S' - 3) := by
      have hs : S' = (S' - 3) + 3 := by omega
      rw [hs, Nat.pow_add, Nat.mul_comm]
      rfl
    have hmod : 3 ^ A' % 8 = 7 := by omega
    rcases three_pow_mod_eight A' with h1 | h3 <;> omega

/-- **Levi ben Gerson `3^A' - 2^S' = 1` Classification:**
    the unique positive integer solutions (`A', S' ≥ 1`) are `(1, 1)` and `(2, 3)`. -/
theorem three_pow_sub_two_pow_eq_one {A' S' : Nat}
    (hA : 1 ≤ A') (hS : 1 ≤ S') (hlt : 2 ^ S' < 3 ^ A') (heq : 3 ^ A' - 2 ^ S' = 1) :
    (A' = 1 ∧ S' = 1) ∨ (A' = 2 ∧ S' = 3) := by
  rcases Nat.lt_or_ge S' 3 with hS_lt3 | hS_ge3
  · have hS12 : S' = 1 ∨ S' = 2 := by omega
    rcases hS12 with rfl | rfl
    · have h3A : 3 ^ A' = 3 := by omega
      have hA1 : A' = 1 := by
        rcases Nat.lt_or_ge A' 2 with hA2 | hA2
        · omega
        · have : 3 ^ 2 ≤ 3 ^ A' := Nat.pow_le_pow_right (by decide) hA2
          omega
      exact Or.inl ⟨hA1, rfl⟩
    · exfalso
      have h3A : 3 ^ A' = 5 := by omega
      have hA_split : A' = (A' - 1) + 1 := by omega
      rw [hA_split, Nat.pow_succ] at h3A
      omega
  · have h8 : 2 ^ S' = 8 * 2 ^ (S' - 3) := by
      have hs : S' = (S' - 3) + 3 := by omega
      rw [hs, Nat.pow_add, Nat.mul_comm]
      rfl
    have hmod : 3 ^ A' % 8 = 1 := by omega
    obtain ⟨m, hm⟩ := three_pow_mod_eight_eq_one_even hmod
    have hm1 : 1 ≤ m := by omega
    let p := 3 ^ m
    have hp_ge3 : 3 ≤ p := show 3 ^ 1 ≤ 3 ^ m from Nat.pow_le_pow_right (by decide) hm1
    have hp_odd : p % 2 = 1 := by
      clear hA hS hlt heq hS_ge3 h8 hmod hm hm1 hp_ge3
      induction m with
      | zero => simp [p]
      | succ k ih => dsimp [p] at ih ⊢; rw [Nat.pow_succ]; omega
    let u := (p - 1) / 2
    have hu_pos : 1 ≤ u := by omega
    have hu_eq : 2 * u = p - 1 := by omega
    have hv_eq : 2 * (u + 1) = p + 1 := by omega
    have hp2 : p * p = 3 ^ A' := by
      dsimp [p]
      rw [hm, ← Nat.pow_add, show m + m = 2 * m by omega]
    have hp_le_pp : p ≤ p * p := by
      have hm_le := Nat.mul_le_mul_left p (by omega : 1 ≤ p)
      rw [Nat.mul_one] at hm_le
      exact hm_le
    have h_diff : (p - 1) * (p + 1) = 2 ^ S' := by
      calc
        (p - 1) * (p + 1) = (p - 1) * p + (p - 1) * 1 := Nat.mul_add (p - 1) p 1
        _ = (p * p - p) + (p - 1) := by rw [Nat.sub_mul, Nat.one_mul, Nat.mul_one, Nat.mul_comm]
        _ = p * p - 1 := by omega
        _ = 2 ^ S' := by rw [hp2]; omega
    have h_uv : u * (u + 1) = 2 ^ (S' - 2) := by
      have h4 : 4 * (u * (u + 1)) = (2 * u) * (2 * (u + 1)) := by
        calc
          4 * (u * (u + 1)) = (2 * 2) * (u * (u + 1)) := rfl
          _ = 2 * (u * (2 * (u + 1))) := by rw [Nat.mul_assoc 2 2 _, Nat.mul_left_comm 2 u (u + 1)]
          _ = (2 * u) * (2 * (u + 1)) := by rw [← Nat.mul_assoc]
      have hS2 : 2 ^ S' = 4 * 2 ^ (S' - 2) := by
        have hs : S' = (S' - 2) + 2 := by omega
        rw [hs, Nat.pow_add, Nat.mul_comm]
        rfl
      rw [hu_eq, hv_eq, h_diff, hS2] at h4
      omega
    have h_cop_pow : ∀ z : Nat, z % 2 = 1 → z ∣ 2 ^ (S' - 2) → z = 1 := by
      intro z hz hd
      have hz2 : Nat.Coprime z 2 := by
        rw [Nat.Coprime]
        have hgd := Nat.gcd_dvd_right z 2
        have hgdl := Nat.gcd_dvd_left z 2
        have hle : Nat.gcd z 2 ≤ 2 := Nat.le_of_dvd (by decide) hgd
        rcases Nat.lt_or_eq_of_le hle with hlt2 | heq2
        · have hpos : 0 < Nat.gcd z 2 := by
            rcases Nat.eq_zero_or_pos (Nat.gcd z 2) with h0 | hp
            · rw [h0] at hgd; have := eq_zero_of_zero_dvd hgd; omega
            · exact hp
          omega
        · rw [heq2] at hgdl; omega
      have hzp := hz2.pow_right (S' - 2)
      exact coprime_of_dvd_gcd_one hzp.symm hd
    have hu_le1 : u = 1 := by
      rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1
      · have hv_odd : (u + 1) % 2 = 1 := by omega
        have hv_dvd : u + 1 ∣ 2 ^ (S' - 2) := ⟨u, by rw [Nat.mul_comm, h_uv]⟩
        have hv1 := h_cop_pow (u + 1) hv_odd hv_dvd
        omega
      · exact h_cop_pow u hu1 ⟨u + 1, h_uv.symm⟩
    have hp3 : p = 3 := by omega
    have hm_eq1 : m = 1 := by
      rcases Nat.lt_or_ge m 2 with hm2 | hm2
      · omega
      · exfalso
        have : 3 ^ 2 ≤ p := Nat.pow_le_pow_right (by decide) hm2
        omega
    have hA2 : A' = 2 := by omega
    have hS3 : S' = 3 := by
      have : 2 ^ S' = 8 := by rw [hA2] at heq; omega
      rcases Nat.lt_trichotomy S' 3 with h3 | h3 | h3
      · exfalso
        have : 2 ^ S' ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · exact h3
      · exfalso
        have : 2 ^ 4 ≤ 2 ^ S' := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    exact Or.inr ⟨hA2, hS3⟩

private theorem mechFrom_zero_false (S rho : Nat) (_hS : 0 < S) :
    ∀ m k : Nat, mechFrom 0 S rho k m = List.replicate m false := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro k
    have hbit : mechanicalBit 0 S rho k = false := by simp [mechanicalBit]
    simp only [mechFrom, hbit, List.replicate_succ, ih (k + 1)]

private theorem mechFrom_full_true (S rho : Nat) (hS : 0 < S) :
    ∀ m k : Nat, mechFrom S S rho k m = List.replicate m true := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro k
    have hbit : mechanicalBit S S rho k = true := by
      unfold mechanicalBit
      have hdiv : ((k + 1) * S + rho) / S = (k * S + rho) / S + 1 := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (k * S) S, Nat.add_assoc,
          Nat.add_comm S (k * S + rho), Nat.add_div_right _ hS]
      rw [hdiv]
      simp
    simp only [mechFrom, hbit, List.replicate_succ, ih (k + 1)]

/-- **Main Positive Collatz (`3n + 1`) Balanced / Christoffel Cycle Theorem (`m → ∞`):**
    for **every** period `S ≥ 1`, circuit count, slope numerator `A ≤ S`, and intercept `ρ`,
    if a periodic shortcut cycle `iterShortcut S x = x` (`x ≥ 1`) realizes `mechanicalWord A S ρ`,
    then `x = 1 ∨ x = 2`. -/
theorem no_nontrivial_christoffel_collatz_cycles (S x A rho : Nat)
    (hS : 1 ≤ S) (hx : 1 ≤ x) (hAS : A ≤ S)
    (hcyc : iterShortcut S x = x)
    (hpv : parityVec S x = mechanicalWord A S rho) :
    x = 1 ∨ x = 2 := by
  by_cases hA0 : A = 0
  · exfalso
    have h0 : mechanicalWord 0 S rho = List.replicate S false := by
      rw [mechanicalWord_eq_mechFrom]
      exact mechFrom_zero_false S rho hS S 0
    have hones_rep : ∀ n, shortcutOnes (List.replicate n false) = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, shortcutOnes, ih]
    have hdr_rep : ∀ n, shortcutWordDrift (List.replicate n false) = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, shortcutWordDrift, ih]
    have hdio := parityVec_shortcut_diophantine S x
    rw [hcyc, hpv, hA0, h0, hones_rep, hdr_rep, Nat.pow_zero, Nat.one_mul, Nat.add_zero] at hdio
    have h2pos : 2 ≤ 2 ^ S := show 2 ^ 1 ≤ 2 ^ S from Nat.pow_le_pow_right (by decide) hS
    have hm := Nat.mul_le_mul_right x h2pos
    omega
  · by_cases hAS_eq : A = S
    · exfalso
      have h1 : mechanicalWord S S rho = List.replicate S true := by
        rw [mechanicalWord_eq_mechFrom]
        exact mechFrom_full_true S rho hS S 0
      have hones_rep : ∀ n, shortcutOnes (List.replicate n true) = n := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => simp [List.replicate_succ, shortcutOnes, ih]; omega
      have hdio := parityVec_shortcut_diophantine S x
      rw [hcyc, hpv, hAS_eq, h1, hones_rep] at hdio
      have h23 : 2 ^ S < 3 ^ S := by
        clear hcyc hpv hA0 hAS hAS_eq h1 hones_rep hdio hx
        induction S with
        | zero => omega
        | succ s ih =>
          cases s with
          | zero => decide
          | succ s' =>
            have ih' := ih (by omega)
            rw [Nat.pow_succ, Nat.pow_succ]
            have h1lt : 2 ^ (s' + 1) * 2 ≤ 3 ^ (s' + 1) * 2 := Nat.mul_le_mul_right 2 (Nat.le_of_lt ih')
            have h3pos : 0 < 3 ^ (s' + 1) := one_le_pow_pos 3 _ (by decide)
            omega
      have hm := Nat.mul_lt_mul_of_pos_right h23 hx
      omega
    · have hA_pos : 1 ≤ A := by omega
      have hA_lt_S : A < S := by omega
      let d := Nat.gcd A S
      let A' := A / d
      let S' := S / d
      let rho' := rho / d
      have hds : d ∣ S := Nat.gcd_dvd_right A S
      have hda : d ∣ A := Nat.gcd_dvd_left A S
      have hd_pos : 1 ≤ d := by
        rcases Nat.eq_zero_or_pos d with h0 | hp
        · rw [h0] at hds; have := eq_zero_of_zero_dvd hds; omega
        · exact hp
      have hS_eq : d * S' = S := Nat.mul_div_cancel' hds
      have hA_eq : d * A' = A := Nat.mul_div_cancel' hda
      have hS'_pos : 1 ≤ S' := by
        rcases Nat.eq_zero_or_pos S' with h0 | hp
        · rw [h0, Nat.mul_zero] at hS_eq; omega
        · exact hp
      have hA'_pos : 1 ≤ A' := by
        rcases Nat.eq_zero_or_pos A' with h0 | hp
        · rw [h0, Nat.mul_zero] at hA_eq; omega
        · exact hp
      have hA'_lt_S' : A' < S' := by
        rcases Nat.lt_or_ge A' S' with h | hle
        · exact h
        · exfalso; have hm := Nat.mul_le_mul_left d hle; omega
      have hcop : Nat.Coprime A' S' := coprime_div_gcd hS
      have hrep := mechanicalWord_gcd_repeatWord (A := A) hS rho
      change mechanicalWord A S rho = christoffelRepeatWord d (mechanicalWord A' S' rho') at hrep
      rw [hrep] at hpv
      rw [← hS_eq] at hcyc hpv
      have hcol := cycle_repeatWord_collapse hd_pos (mechanicalWord_length A' S' rho') hcyc hpv
      have hdio := parityVec_shortcut_diophantine S' x
      rw [hcol.1, hcol.2] at hdio
      have hones' : shortcutOnes (mechanicalWord A' S' rho') = A' := by
        rw [mechanicalWord_mod_S hS'_pos A' rho']
        let c := S' - 1 - rho' % S'
        have hc : c < S' := by omega
        have hsc : S' - 1 - c = rho' % S' := by
          have := Nat.mod_lt rho' hS'_pos
          omega
        rw [← hsc]
        exact (mechanicalWord_shortcutOnes_and_drift hA'_pos hA'_lt_S' hc).1
      rw [hones'] at hdio
      have h_C_of_ones : ∀ (w : List Bool), 1 ≤ shortcutOnes w → 1 ≤ shortcutWordDrift w := by
        intro w hw
        induction w with
        | nil => simp [shortcutOnes] at hw
        | cons b bs ihw =>
          cases b
          · simp only [shortcutOnes, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hw
            simp only [shortcutWordDrift]
            have := ihw hw
            omega
          · simp only [shortcutWordDrift]
            have := one_le_pow_pos 3 (shortcutOnes bs) (by decide)
            omega
      have hC_pos : 1 ≤ shortcutWordDrift (mechanicalWord A' S' rho') :=
        h_C_of_ones (mechanicalWord A' S' rho') (by rw [hones']; exact hA'_pos)
      have hpow_lt : 3 ^ A' < 2 ^ S' := by
        rcases Nat.lt_or_ge (3 ^ A') (2 ^ S') with h | h
        · exact h
        · exfalso; have hm := Nat.mul_le_mul_right x h; omega
      let D := natDist (2 ^ S') (3 ^ A')
      have hD_eq : D = 2 ^ S' - 3 ^ A' := by unfold D natDist; omega
      have h_mul_eq : D * x = shortcutWordDrift (mechanicalWord A' S' rho') := by
        rw [hD_eq, Nat.sub_mul]
        omega
      have hdvd : D ∣ shortcutWordDrift (mechanicalWord A' S' rho') := ⟨x, h_mul_eq.symm⟩
      have hcop_CD := christoffel_drift_coprime_denom hA'_pos hA'_lt_S' hcop rho'
      have hD1 : D = 1 := coprime_of_dvd_gcd_one hcop_CD hdvd
      have hsub1 : 2 ^ S' - 3 ^ A' = 1 := hD_eq ▸ hD1
      obtain ⟨hA1, hS2⟩ := two_pow_sub_three_pow_eq_one hA'_pos hpow_lt hsub1
      rw [hA1, hS2, mechanicalWord_mod_S (by decide : 0 < 2) 1 rho'] at h_mul_eq
      rw [hD1, Nat.one_mul] at h_mul_eq
      have hmod2 : rho' % 2 = 0 ∨ rho' % 2 = 1 := by omega
      rcases hmod2 with hr0 | hr1
      · have hw : mechanicalWord 1 2 (rho' % 2) = [false, true] := by rw [hr0]; decide
        have hC2 : shortcutWordDrift (mechanicalWord 1 2 (rho' % 2)) = 2 := by rw [hw]; decide
        right; omega
      · have hw : mechanicalWord 1 2 (rho' % 2) = [true, false] := by rw [hr1]; decide
        have hC1 : shortcutWordDrift (mechanicalWord 1 2 (rho' % 2)) = 1 := by rw [hw]; decide
        left; omega

/-! ### Part 5: `3n - 1` Negative-Collatz Shortcut Classification (`x ∈ {1, 5, 7, 10}`) -/

/-- Compressed `3n - 1` shortcut map on `ℕ`. -/
def shortcutMinusStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n - 1) / 2

def iterShortcutMinus : Nat → Nat → Nat
  | 0, n => n
  | m + 1, n => iterShortcutMinus m (shortcutMinusStep n)

def parityVecMinus : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, n => (n % 2 == 1) :: parityVecMinus k (shortcutMinusStep n)

theorem parityVecMinus_length (k n : Nat) : (parityVecMinus k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [parityVecMinus, ih]

theorem parityVecMinus_add (a b x : Nat) :
    parityVecMinus (a + b) x = parityVecMinus a x ++ parityVecMinus b (iterShortcutMinus a x) := by
  induction a generalizing x with
  | zero => simp [parityVecMinus, iterShortcutMinus]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [parityVecMinus, ih, List.cons_append, iterShortcutMinus]

theorem iterShortcutMinus_add (a b n : Nat) :
    iterShortcutMinus (a + b) n = iterShortcutMinus b (iterShortcutMinus a n) := by
  induction a generalizing n with
  | zero => simp [iterShortcutMinus]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [iterShortcutMinus]
    exact ih (shortcutMinusStep n)

private theorem shortcutMinusStep_pos {n : Nat} (hn : 1 ≤ n) : 1 ≤ shortcutMinusStep n := by
  unfold shortcutMinusStep
  split <;> omega

private theorem iterShortcutMinus_pos (k : Nat) {n : Nat} (hn : 1 ≤ n) : 1 ≤ iterShortcutMinus k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    simp only [iterShortcutMinus]
    exact ih (shortcutMinusStep_pos hn)

theorem parityVecMinus_shortcut_diophantine (S x : Nat) (hx : 1 ≤ x) :
    2 ^ S * iterShortcutMinus S x + shortcutWordDrift (parityVecMinus S x) =
      3 ^ shortcutOnes (parityVecMinus S x) * x := by
  induction S generalizing x with
  | zero => simp [iterShortcutMinus, parityVecMinus, shortcutOnes, shortcutWordDrift]
  | succ S ih =>
    simp only [parityVecMinus, shortcutOnes]
    have hstep_pos : 1 ≤ shortcutMinusStep x := shortcutMinusStep_pos hx
    have ih' := ih (shortcutMinusStep x) hstep_pos
    rcases Nat.mod_two_eq_zero_or_one x with hpar | hpar
    · have hbeq : (x % 2 == 1) = false := by simp [hpar]
      have hstep : shortcutMinusStep x = x / 2 := by unfold shortcutMinusStep; split <;> omega
      have h2x : 2 * shortcutMinusStep x = x := by rw [hstep]; omega
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, shortcutWordDrift]
      calc
        2 ^ (S + 1) * iterShortcutMinus (S + 1) x + 2 * shortcutWordDrift (parityVecMinus S (shortcutMinusStep x))
            = 2 * (2 ^ S * iterShortcutMinus S (shortcutMinusStep x) +
                shortcutWordDrift (parityVecMinus S (shortcutMinusStep x))) := by
                  rw [Nat.pow_succ, Nat.mul_comm (2 ^ S) 2, Nat.mul_assoc, Nat.mul_add, iterShortcutMinus]
        _ = 2 * (3 ^ shortcutOnes (parityVecMinus S (shortcutMinusStep x)) * shortcutMinusStep x) := by
              rw [ih']
        _ = 3 ^ shortcutOnes (parityVecMinus S (shortcutMinusStep x)) * (2 * shortcutMinusStep x) := by
              rw [Nat.mul_left_comm]
        _ = 3 ^ shortcutOnes (parityVecMinus S (shortcutMinusStep x)) * x := by rw [h2x]
    · have hbeq : (x % 2 == 1) = true := by simp [hpar]
      have hstep : shortcutMinusStep x = (3 * x - 1) / 2 := by unfold shortcutMinusStep; split <;> omega
      have h2x : 2 * shortcutMinusStep x + 1 = 3 * x := by rw [hstep]; omega
      rw [hbeq]
      simp only [↓reduceIte, shortcutWordDrift]
      rw [Nat.add_comm 1 (shortcutOnes (parityVecMinus S (shortcutMinusStep x))), Nat.pow_succ]
      calc
        2 ^ (S + 1) * iterShortcutMinus (S + 1) x +
            (3 ^ shortcutOnes (parityVecMinus S (shortcutMinusStep x)) +
              2 * shortcutWordDrift (parityVecMinus S (shortcutMinusStep x)))
            = 2 * (2 ^ S * iterShortcutMinus S (shortcutMinusStep x) +
                shortcutWordDrift (parityVecMinus S (shortcutMinusStep x))) +
                3 ^ shortcutOnes (parityVecMinus S (shortcutMinusStep x)) := by
                  rw [Nat.pow_succ, Nat.mul_comm (2 ^ S) 2, Nat.mul_assoc, Nat.mul_add, iterShortcutMinus]
                  omega
        _ = 2 * (3 ^ shortcutOnes (parityVecMinus S (shortcutMinusStep x)) * shortcutMinusStep x) +
              3 ^ shortcutOnes (parityVecMinus S (shortcutMinusStep x)) := by rw [ih']
        _ = 3 ^ shortcutOnes (parityVecMinus S (shortcutMinusStep x)) * (2 * shortcutMinusStep x + 1) := by
              rw [Nat.mul_left_comm, Nat.mul_add, Nat.mul_one]
        _ = 3 ^ shortcutOnes (parityVecMinus S (shortcutMinusStep x)) * (3 * x) := by rw [h2x]
        _ = 3 ^ shortcutOnes (parityVecMinus S (shortcutMinusStep x)) * 3 * x := by rw [Nat.mul_assoc]

private theorem parityVecMinus_repeat_slice :
    ∀ (d S' x : Nat) (u : List Bool),
      u.length = S' →
      parityVecMinus (d * S') x = christoffelRepeatWord d u →
      ∀ k : Nat, k < d → parityVecMinus S' (iterShortcutMinus (k * S') x) = u := by
  intro d
  induction d with
  | zero => intro _ _ _ _ _ k hk; omega
  | succ d ih =>
    intro S' x u hlen hrep k hk
    have hrep' : parityVecMinus S' x ++ parityVecMinus (d * S') (iterShortcutMinus S' x) =
        u ++ christoffelRepeatWord d u := by
      have hmul : (d + 1) * S' = S' + d * S' := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hmul, parityVecMinus_add] at hrep
      exact hrep
    have hlen_pv : (parityVecMinus S' x).length = u.length := by rw [parityVecMinus_length, hlen]
    have hsplit := List.append_inj hrep' hlen_pv
    cases k with
    | zero =>
      rw [Nat.zero_mul]
      exact hsplit.1
    | succ k =>
      have ih_k := ih S' (iterShortcutMinus S' x) u hlen hsplit.2 k (by omega)
      have hmul2 : (k + 1) * S' = S' + k * S' := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hmul2, iterShortcutMinus_add]
      exact ih_k

private theorem monotone_affine_minus_lt_orbit (E O C : Nat) (y : Nat → Nat)
    (h_init : O * y 0 < E * y 0 + C) :
    ∀ d : Nat, (∀ i, i < d → E * y (i + 1) + C = O * y i) →
    ∀ k, k ≤ d → k = 0 ∨ y k < y 0 := by
  intro d hrec k hk
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    cases k with
    | zero =>
      right
      have h0 := hrec 0 (by omega)
      simp only [Nat.zero_add] at h0
      rcases Nat.lt_or_ge (y 1) (y 0) with hlt1 | hge1
      · exact hlt1
      · have hm := Nat.mul_le_mul_left E hge1
        omega
    | succ k' =>
      have hk1 : k' + 1 ≤ d := by omega
      rcases ih hk1 with h0 | h_lt
      · omega
      · right
        have hstep := hrec (k' + 1) (by omega)
        have hlt_step : E * y (k' + 2) < E * y 0 := by
          have hmO := Nat.mul_le_mul_left O (Nat.le_of_lt h_lt)
          have : k' + 1 + 1 = k' + 2 := rfl
          rw [this] at hstep
          omega
        rcases Nat.lt_or_ge (y (k' + 2)) (y 0) with hlt2 | hge2
        · exact hlt2
        · have hm2 := Nat.mul_le_mul_left E hge2
          omega

private theorem monotone_affine_minus_gt_orbit (E O C : Nat) (y : Nat → Nat)
    (h_init : E * y 0 + C < O * y 0) :
    ∀ d : Nat, (∀ i, i < d → E * y (i + 1) + C = O * y i) →
    ∀ k, k ≤ d → k = 0 ∨ y 0 < y k := by
  intro d hrec k hk
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    cases k with
    | zero =>
      right
      have h0 := hrec 0 (by omega)
      simp only [Nat.zero_add] at h0
      rcases Nat.lt_or_ge (y 0) (y 1) with hlt1 | hge1
      · exact hlt1
      · have hm := Nat.mul_le_mul_left E hge1
        omega
    | succ k' =>
      have hk1 : k' + 1 ≤ d := by omega
      rcases ih hk1 with h0 | h_gt
      · omega
      · right
        have hstep := hrec (k' + 1) (by omega)
        have hgt_step : E * y 0 < E * y (k' + 2) := by
          have : k' + 1 + 1 = k' + 2 := rfl
          rw [this] at hstep
          rcases Nat.eq_zero_or_pos O with hO | hO
          · rw [hO, Nat.zero_mul] at h_init hstep
            omega
          · have hm_lt := Nat.mul_lt_mul_of_pos_left h_gt hO
            omega
        rcases Nat.lt_or_ge (y 0) (y (k' + 2)) with hlt2 | hge2
        · exact hlt2
        · have hm2 := Nat.mul_le_mul_left E hge2
          omega

theorem cycle_minus_repeatWord_collapse {d S' x : Nat}
    (hd : 1 ≤ d) (hx : 1 ≤ x) {u : List Bool} (hlen : u.length = S')
    (hcyc : iterShortcutMinus (d * S') x = x)
    (hpv : parityVecMinus (d * S') x = christoffelRepeatWord d u) :
    iterShortcutMinus S' x = x ∧ parityVecMinus S' x = u := by
  have hslice := parityVecMinus_repeat_slice d S' x u hlen hpv
  have hpv0 : parityVecMinus S' x = u := by
    have h := hslice 0 hd
    rw [Nat.zero_mul] at h
    exact h
  refine ⟨?_, hpv0⟩
  let y : Nat → Nat := fun k => iterShortcutMinus (k * S') x
  have hrec : ∀ i, i < d →
      2 ^ S' * y (i + 1) + shortcutWordDrift u = 3 ^ shortcutOnes u * y i := by
    intro i hi
    have hyi_pos : 1 ≤ y i := iterShortcutMinus_pos (i * S') hx
    have hsm := parityVecMinus_shortcut_diophantine S' (y i) hyi_pos
    rw [hslice i hi] at hsm
    have hm1 : (i + 1) * S' = i * S' + S' := by rw [Nat.add_mul, Nat.one_mul]
    dsimp [y]
    rw [hm1, iterShortcutMinus_add]
    exact hsm
  have hy0 : y 0 = x := by dsimp [y]; rw [Nat.zero_mul]; rfl
  have hyd : y d = x := hcyc
  rcases Nat.lt_trichotomy (3 ^ shortcutOnes u * x) (2 ^ S' * x + shortcutWordDrift u) with
    hlt | heq | hgt
  · have hlt' : 3 ^ shortcutOnes u * y 0 < 2 ^ S' * y 0 + shortcutWordDrift u := by
      rw [hy0]; exact hlt
    have hmono := monotone_affine_minus_lt_orbit (2 ^ S') (3 ^ shortcutOnes u) (shortcutWordDrift u) y
      hlt' d hrec d (Nat.le_refl _)
    rcases hmono with hd0 | hd_lt
    · omega
    · rw [hy0, hyd] at hd_lt
      omega
  · have h1 := hrec 0 hd
    simp only [Nat.zero_add] at h1
    rw [hy0] at h1
    have hy1_eq : 2 ^ S' * y 1 = 2 ^ S' * x := by omega
    have h2pos : 0 < 2 ^ S' := one_le_pow_pos 2 S' (by decide)
    have hy1 : y 1 = x := Nat.eq_of_mul_eq_mul_left h2pos hy1_eq
    dsimp [y] at hy1
    rw [Nat.one_mul] at hy1
    exact hy1
  · have hgt' : 2 ^ S' * y 0 + shortcutWordDrift u < 3 ^ shortcutOnes u * y 0 := by
      rw [hy0]; exact hgt
    have hmono := monotone_affine_minus_gt_orbit (2 ^ S') (3 ^ shortcutOnes u) (shortcutWordDrift u) y
      hgt' d hrec d (Nat.le_refl _)
    rcases hmono with hd0 | hd_gt
    · omega
    · rw [hy0, hyd] at hd_gt
      omega

/-- **Complete `3n - 1` Balanced / Christoffel Cycle Classification:**
    the only balanced shortcut cycles of `shortcutMinusStep` (`m → ∞`) lie in `{1, 5, 7, 10}`
    (i.e. `{1}` and `{5, 7, 10}` corresponding to `-1` and `-5`). In particular, the `-17`
    cycle (`S = 11, A = 7, 3^7 - 2^11 = 139`) is non-balanced. -/
theorem christoffel_minus_cycles_classification (S x A rho : Nat)
    (hS : 1 ≤ S) (hx : 1 ≤ x) (hAS : A ≤ S)
    (hcyc : iterShortcutMinus S x = x)
    (hpv : parityVecMinus S x = mechanicalWord A S rho) :
    x = 1 ∨ x = 5 ∨ x = 7 ∨ x = 10 := by
  by_cases hA0 : A = 0
  · exfalso
    have h0 : mechanicalWord 0 S rho = List.replicate S false := by
      rw [mechanicalWord_eq_mechFrom]
      exact mechFrom_zero_false S rho hS S 0
    have hones_rep : ∀ n, shortcutOnes (List.replicate n false) = 0 := by
      intro n; induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, shortcutOnes, ih]
    have hdio := parityVecMinus_shortcut_diophantine S x hx
    rw [hcyc, hpv, hA0, h0, hones_rep, Nat.pow_zero, Nat.one_mul] at hdio
    have h2pos : 2 ≤ 2 ^ S := show 2 ^ 1 ≤ 2 ^ S from Nat.pow_le_pow_right (by decide) hS
    have hm := Nat.mul_le_mul_right x h2pos
    omega
  · by_cases hAS_eq : A = S
    · have h1 : mechanicalWord S S rho = List.replicate S true := by
        rw [mechanicalWord_eq_mechFrom]
        exact mechFrom_full_true S rho hS S 0
      have hones_rep : ∀ n, shortcutOnes (List.replicate n true) = n := by
        intro n; induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, shortcutOnes, ih]; omega
      have hdr_rep : ∀ n, shortcutWordDrift (List.replicate n true) + 2 ^ n = 3 ^ n := by
        intro n
        induction n with
        | zero => simp [shortcutWordDrift]
        | succ n ih =>
          simp only [List.replicate_succ, shortcutWordDrift, hones_rep]
          rw [Nat.pow_succ, Nat.pow_succ]
          omega
      have hdio := parityVecMinus_shortcut_diophantine S x hx
      rw [hcyc, hpv, hAS_eq, h1, hones_rep] at hdio
      have hdrS := hdr_rep S
      have h2lt3 : 2 ^ S < 3 ^ S := by
        clear hcyc hpv hA0 hAS hAS_eq h1 hones_rep hdr_rep hdrS hdio hx
        induction S with
        | zero => omega
        | succ s ih =>
          cases s with
          | zero => decide
          | succ s' =>
            have ih' := ih (by omega)
            rw [Nat.pow_succ, Nat.pow_succ]
            have h1lt : 2 ^ (s' + 1) * 2 ≤ 3 ^ (s' + 1) * 2 := Nat.mul_le_mul_right 2 (Nat.le_of_lt ih')
            have h3pos : 0 < 3 ^ (s' + 1) := one_le_pow_pos 3 _ (by decide)
            omega
      have hx1 : x = 1 := by
        rcases Nat.lt_or_ge x 2 with hx2 | hx2
        · omega
        · exfalso
          have hsub : 1 ≤ 3 ^ S - 2 ^ S := by omega
          have hm : (3 ^ S - 2 ^ S) * 2 ≤ (3 ^ S - 2 ^ S) * x := Nat.mul_le_mul_left _ hx2
          have h_eq : (3 ^ S - 2 ^ S) * x = 3 ^ S - 2 ^ S := by
            rw [Nat.sub_mul]
            omega
          omega
      exact Or.inl hx1
    · have hA_pos : 1 ≤ A := by omega
      have hA_lt_S : A < S := by omega
      let d := Nat.gcd A S
      let A' := A / d
      let S' := S / d
      let rho' := rho / d
      have hds : d ∣ S := Nat.gcd_dvd_right A S
      have hda : d ∣ A := Nat.gcd_dvd_left A S
      have hd_pos : 1 ≤ d := by
        rcases Nat.eq_zero_or_pos d with h0 | hp
        · rw [h0] at hds; have := eq_zero_of_zero_dvd hds; omega
        · exact hp
      have hS_eq : d * S' = S := Nat.mul_div_cancel' hds
      have hA_eq : d * A' = A := Nat.mul_div_cancel' hda
      have hS'_pos : 1 ≤ S' := by
        rcases Nat.eq_zero_or_pos S' with h0 | hp
        · rw [h0, Nat.mul_zero] at hS_eq; omega
        · exact hp
      have hA'_pos : 1 ≤ A' := by
        rcases Nat.eq_zero_or_pos A' with h0 | hp
        · rw [h0, Nat.mul_zero] at hA_eq; omega
        · exact hp
      have hA'_lt_S' : A' < S' := by
        rcases Nat.lt_or_ge A' S' with h | hle
        · exact h
        · exfalso; have hm := Nat.mul_le_mul_left d hle; omega
      have hcop : Nat.Coprime A' S' := coprime_div_gcd hS
      have hrep := mechanicalWord_gcd_repeatWord (A := A) hS rho
      change mechanicalWord A S rho = christoffelRepeatWord d (mechanicalWord A' S' rho') at hrep
      rw [hrep] at hpv
      rw [← hS_eq] at hcyc hpv
      have hcol := cycle_minus_repeatWord_collapse hd_pos hx
        (mechanicalWord_length A' S' rho') hcyc hpv
      have hdio := parityVecMinus_shortcut_diophantine S' x hx
      rw [hcol.1, hcol.2] at hdio
      have hones' : shortcutOnes (mechanicalWord A' S' rho') = A' := by
        rw [mechanicalWord_mod_S hS'_pos A' rho']
        let c := S' - 1 - rho' % S'
        have hc : c < S' := by omega
        have hsc : S' - 1 - c = rho' % S' := by
          have := Nat.mod_lt rho' hS'_pos
          omega
        rw [← hsc]
        exact (mechanicalWord_shortcutOnes_and_drift hA'_pos hA'_lt_S' hc).1
      rw [hones'] at hdio
      have h_C_of_ones : ∀ (w : List Bool), 1 ≤ shortcutOnes w → 1 ≤ shortcutWordDrift w := by
        intro w hw
        induction w with
        | nil => simp [shortcutOnes] at hw
        | cons b bs ihw =>
          cases b
          · simp only [shortcutOnes, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hw
            simp only [shortcutWordDrift]
            have := ihw hw
            omega
          · simp only [shortcutWordDrift]
            have := one_le_pow_pos 3 (shortcutOnes bs) (by decide)
            omega
      have hC_pos : 1 ≤ shortcutWordDrift (mechanicalWord A' S' rho') :=
        h_C_of_ones (mechanicalWord A' S' rho') (by rw [hones']; exact hA'_pos)
      have hpow_lt : 2 ^ S' < 3 ^ A' := by
        rcases Nat.lt_or_ge (2 ^ S') (3 ^ A') with h | h
        · exact h
        · exfalso; have hm := Nat.mul_le_mul_right x h; omega
      let D := natDist (2 ^ S') (3 ^ A')
      have hD_eq : D = 3 ^ A' - 2 ^ S' := by unfold D natDist; omega
      have h_mul_eq : D * x = shortcutWordDrift (mechanicalWord A' S' rho') := by
        rw [hD_eq, Nat.sub_mul]
        omega
      have hdvd : D ∣ shortcutWordDrift (mechanicalWord A' S' rho') := ⟨x, h_mul_eq.symm⟩
      have hcop_CD := christoffel_drift_coprime_denom hA'_pos hA'_lt_S' hcop rho'
      have hD1 : D = 1 := coprime_of_dvd_gcd_one hcop_CD hdvd
      have hsub1 : 3 ^ A' - 2 ^ S' = 1 := hD_eq ▸ hD1
      rcases three_pow_sub_two_pow_eq_one hA'_pos hS'_pos hpow_lt hsub1 with ⟨hA1, hS1⟩ | ⟨hA2, hS3⟩
      · omega
      · rw [hA2, hS3, mechanicalWord_mod_S (by decide : 0 < 3) 2 rho'] at h_mul_eq
        rw [hD1, Nat.one_mul] at h_mul_eq
        have hmod3 : rho' % 3 = 0 ∨ rho' % 3 = 1 ∨ rho' % 3 = 2 := by omega
        rcases hmod3 with hr0 | hr1 | hr2
        · have hw : mechanicalWord 2 3 (rho' % 3) = [false, true, true] := by rw [hr0]; decide
          have hC10 : shortcutWordDrift (mechanicalWord 2 3 (rho' % 3)) = 10 := by rw [hw]; decide
          right; right; right; omega
        · have hw : mechanicalWord 2 3 (rho' % 3) = [true, false, true] := by rw [hr1]; decide
          have hC7 : shortcutWordDrift (mechanicalWord 2 3 (rho' % 3)) = 7 := by rw [hw]; decide
          right; right; left; omega
        · have hw : mechanicalWord 2 3 (rho' % 3) = [true, true, false] := by rw [hr2]; decide
          have hC5 : shortcutWordDrift (mechanicalWord 2 3 (rho' % 3)) = 5 := by rw [hw]; decide
          right; left; omega

end CollatzLean
