import CollatzLean.CycleCarryLaw
import CollatzLean.WangTileDuality

/-!
# Phase 58 (Frontier 2): Base-3 Kummer Doubling-Carry, Foil-1 Trap (`B-20a`), & Ternary Anagram Wall

Explores the base-3 complementary half of the `(2, 3)` Kummer arithmetic alongside `Base6ChannelConservation`:

1. **Base-3 Digit Sum & Doubling-Carry Conservation (`base3Sum`, `base3DoubleCarries`,
   `base3Sum_two_mul`, `odd_shortcut_base3_kummer_balance`, `syracuse_base3Sum_pow_bound`):**
   Every multiplication by `3` + `1` simply appends a `1`-trit (`base3Sum (3n + 1) = base3Sum n + 1`),
   whereas halving by `2` inverts ternary doubling (`base3Sum (2k) + 2 * base3DoubleCarries k = 2 * base3Sum k`).
   Composing gives exact odd shortcut balance `2 * base3Sum (T(n)) = base3Sum n + 1 + 2 * base3DoubleCarries (T(n))`
   and Syracuse contraction `base3Sum n + 1 ≤ 2^{v₂(3n+1)} * base3Sum (S(n))`.
2. **Discovered Foil-1 Trap (`B-20a`, `base3Sum_three_mul_sub_one_of_mod3_ne_zero`) & `count2` Separation
   (`base3Count2_breaks_minus_seven`, `base3_breaks_five_thirteen`):**
   Proves that `base3Sum` ALONE obeys `base3Sum (3n - 1) = base3Sum n + 1` for EVERY `n` with `3 ∤ n`
   (including both `3n - 1` cycles `5` and `17`!), whereas `base3Count2` is strictly invariant under
   `3n + 1` yet jumps under `3n - 1` (`7 ↦ 20`) and `5n + 1` (`13 ↦ 66`, `83 ↦ 416`).
3. **Parametric Infinite Ternary Anagram Wall (`base3AnagramSeed`, `base3AnagramSeed_digit_count_eq`):**
   Constructs `base3AnagramSeed k := (1404 * 81^k + 71) / 5` (`> 2^27` for `k ≥ 6`) whose Syracuse
   step `(2106 * 81^k + 109) / 5` strictly grows while permuting its base-3 digits identically.
-/

namespace CollatzLean

/-- Canonical LSB-first base-3 digit list of `n : Nat`. -/
def base3Digits (n : Nat) : List Nat :=
  if _h : n = 0 then []
  else (n % 3) :: base3Digits (n / 3)
termination_by n
decreasing_by omega

@[simp]
theorem base3Digits_zero : base3Digits 0 = [] := by
  rw [base3Digits]; simp

theorem base3Digits_step {n : Nat} (hn : 0 < n) :
    base3Digits n = (n % 3) :: base3Digits (n / 3) := by
  have hne : n ≠ 0 := by omega
  rw [base3Digits]
  simp [hne]

/-- Fuel-bounded structural base-3 digit decoder for pure-kernel `decide`. -/
def base3DigitsFuel : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, n => if n = 0 then [] else (n % 3) :: base3DigitsFuel fuel (n / 3)

theorem base3DigitsFuel_eq_base3Digits :
    ∀ fuel n : Nat, n < 3 ^ fuel → base3DigitsFuel fuel n = base3Digits n
  | 0, n, hn => by
    have hz : n = 0 := by
      have : 3 ^ 0 = 1 := rfl
      omega
    subst hz
    simp [base3DigitsFuel]
  | fuel + 1, n, hn => by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [base3DigitsFuel]
    · have hne : n ≠ 0 := by omega
      have hdiv : n / 3 < 3 ^ fuel := by
        rw [Nat.pow_succ] at hn
        omega
      rw [base3DigitsFuel]
      simp only [hne, ↓reduceIte, base3Digits_step hpos]
      exact congrArg ((n % 3) :: ·) (base3DigitsFuel_eq_base3Digits fuel (n / 3) hdiv)

theorem base3Digits_lt_three (n : Nat) : ∀ d ∈ base3Digits n, d < 3 := by
  refine Nat.strongRecOn (motive := fun x => ∀ d ∈ base3Digits x, d < 3) n ?_
  intro x ih d hd
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp at hd
  · rw [base3Digits_step hx, List.mem_cons] at hd
    rcases hd with rfl | hd
    · omega
    · exact ih (x / 3) (by omega) d hd

/-- Base-3 digit sum `s₃(n)`. -/
def base3Sum (n : Nat) : Nat :=
  if _h : n = 0 then 0
  else n % 3 + base3Sum (n / 3)
termination_by n
decreasing_by omega

@[simp]
theorem base3Sum_zero : base3Sum 0 = 0 := by
  rw [base3Sum]; simp

theorem base3Sum_step {n : Nat} (hn : 0 < n) :
    base3Sum n = n % 3 + base3Sum (n / 3) := by
  have hne : n ≠ 0 := by omega
  rw [base3Sum]
  simp [hne]

theorem base3Sum_three_mul_add {n r : Nat} (hr : r < 3) :
    base3Sum (3 * n + r) = r + base3Sum n := by
  rcases Nat.eq_zero_or_pos (3 * n + r) with hz | hpos
  · have hn0 : n = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hn0 hr0
    simp
  · rw [base3Sum_step hpos]
    have hmod : (3 * n + r) % 3 = r := by omega
    have hdiv : (3 * n + r) / 3 = n := by omega
    rw [hmod, hdiv]

theorem base3Sum_three_mul_add_one (n : Nat) :
    base3Sum (3 * n + 1) = base3Sum n + 1 := by
  rw [base3Sum_three_mul_add (by decide)]
  omega

/-- Count of digit `2` in base `3`. -/
def base3Count2 (n : Nat) : Nat :=
  if _h : n = 0 then 0
  else (if n % 3 = 2 then 1 else 0) + base3Count2 (n / 3)
termination_by n
decreasing_by omega

@[simp]
theorem base3Count2_zero : base3Count2 0 = 0 := by
  rw [base3Count2]; simp

theorem base3Count2_step {n : Nat} (hn : 0 < n) :
    base3Count2 n = (if n % 3 = 2 then 1 else 0) + base3Count2 (n / 3) := by
  have hne : n ≠ 0 := by omega
  rw [base3Count2]
  simp [hne]

theorem base3Count2_three_mul_add_one (n : Nat) :
    base3Count2 (3 * n + 1) = base3Count2 n := by
  rw [base3Count2_step (by omega)]
  have hmod : (3 * n + 1) % 3 = 1 := by omega
  have hdiv : (3 * n + 1) / 3 = n := by omega
  simp [hmod, hdiv]

/-- Auxiliary base-3 doubling carry counter with incoming carry `c`. -/
def base3DoubleCarriesAux (c k : Nat) : Nat :=
  if _h : k = 0 ∧ c = 0 then 0
  else
    let nc := (2 * (k % 3) + c) / 3
    nc + base3DoubleCarriesAux nc (k / 3)
termination_by (k, c)
decreasing_by
  all_goals
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · right; omega
    · left; omega

/-- Total base-3 carries generated when computing `k + k = 2k`. -/
def base3DoubleCarries (k : Nat) : Nat :=
  base3DoubleCarriesAux 0 k

private theorem base3DoubleCarriesAux_zero_zero :
    base3DoubleCarriesAux 0 0 = 0 := by
  rw [base3DoubleCarriesAux]; simp

private theorem base3DoubleCarriesAux_step {c k : Nat} (h : ¬ (k = 0 ∧ c = 0)) :
    base3DoubleCarriesAux c k =
      (2 * (k % 3) + c) / 3 + base3DoubleCarriesAux ((2 * (k % 3) + c) / 3) (k / 3) := by
  rw [base3DoubleCarriesAux]
  simp [h]

private theorem base3Sum_two_mul_add_carry_aux :
    ∀ M k c : Nat, 2 * k + c ≤ M → c ≤ 1 →
      base3Sum (2 * k + c) + 2 * base3DoubleCarriesAux c k = 2 * base3Sum k + c := by
  intro M
  induction M with
  | zero =>
    intro k c hle _
    have hk : k = 0 := by omega
    have hc : c = 0 := by omega
    subst hk hc
    simp [base3DoubleCarriesAux_zero_zero]
  | succ M ih =>
    intro k c hle hc1
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hc_cases : c = 0 ∨ c = 1 := by omega
      rcases hc_cases with rfl | rfl
      · simp [base3DoubleCarriesAux_zero_zero]
      · have hne : ¬ (0 = 0 ∧ 1 = 0) := by omega
        rw [base3DoubleCarriesAux_step hne, base3DoubleCarriesAux_zero_zero,
          show base3Sum (2 * 0 + 1) = 1 from by
            rw [show (2 * 0 + 1 : Nat) = 1 from rfl, base3Sum_step (by decide),
              show (1 % 3 : Nat) = 1 from rfl, show (1 / 3 : Nat) = 0 from rfl,
              base3Sum_zero],
          base3Sum_zero]
    · have hne : ¬ (k = 0 ∧ c = 0) := by omega
      rw [base3DoubleCarriesAux_step hne]
      let q := (2 * (k % 3) + c) / 3
      let r := (2 * (k % 3) + c) % 3
      have hq1 : q ≤ 1 := by dsimp [q]; omega
      have hr3 : r < 3 := by dsimp [r]; omega
      have hdecomp : 2 * k + c = 3 * (2 * (k / 3) + q) + r := by
        dsimp [q, r]; omega
      have hsum_step : base3Sum (2 * k + c) = r + base3Sum (2 * (k / 3) + q) := by
        rw [hdecomp, base3Sum_three_mul_add hr3]
      have hk_step : base3Sum k = k % 3 + base3Sum (k / 3) := base3Sum_step hk
      have hsub_le : 2 * (k / 3) + q ≤ M := by
        dsimp [q]; omega
      have hih := ih (k / 3) q hsub_le hq1
      rw [hsum_step, hk_step]
      dsimp [q, r] at hih ⊢
      omega

/-- Exact Base-3 Kummer Doubling-Carry Identity: `s₃(2k) + 2·c₃(k) = 2·s₃(k)`. -/
theorem base3Sum_two_mul (k : Nat) :
    base3Sum (2 * k) + 2 * base3DoubleCarries k = 2 * base3Sum k :=
  base3Sum_two_mul_add_carry_aux (2 * k) k 0 (Nat.le_refl _) (by decide)

theorem base3Sum_two_mul_le (k : Nat) : base3Sum (2 * k) ≤ 2 * base3Sum k := by
  have h := base3Sum_two_mul k
  omega

/-- Exact Odd Shortcut Base-3 Kummer Conservation:
    `2 * s₃(T(n)) = s₃(n) + 1 + 2 * c₃(T(n))` for odd `n`. -/
theorem odd_shortcut_base3_kummer_balance {n : Nat} (hodd : n % 2 = 1) :
    2 * base3Sum ((3 * n + 1) / 2) =
      base3Sum n + 1 + 2 * base3DoubleCarries ((3 * n + 1) / 2) := by
  have heq : 2 * ((3 * n + 1) / 2) = 3 * n + 1 := by omega
  have hkum := base3Sum_two_mul ((3 * n + 1) / 2)
  rw [heq, base3Sum_three_mul_add_one] at hkum
  omega

private theorem base3Sum_two_pow_mul_le (v y : Nat) :
    base3Sum (2 ^ v * y) ≤ 2 ^ v * base3Sum y := by
  induction v generalizing y with
  | zero => simp
  | succ v ih =>
    have hmul : 2 ^ (v + 1) * y = 2 ^ v * (2 * y) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    have hpow : 2 ^ (v + 1) * base3Sum y = 2 ^ v * (2 * base3Sum y) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [hmul, hpow]
    have h1 := ih (2 * y)
    have h2 : 2 ^ v * base3Sum (2 * y) ≤ 2 ^ v * (2 * base3Sum y) :=
      Nat.mul_le_mul_left (2 ^ v) (base3Sum_two_mul_le y)
    omega

/-- Unconditional Syracuse Base-3 Digit-Sum Contraction: `s₃(n) + 1 ≤ 2^{v₂(3n+1)} * s₃(S(n))`. -/
theorem syracuse_base3Sum_pow_bound (n : Nat) :
    base3Sum n + 1 ≤ 2 ^ syracuseVal n * base3Sum (syracuseStep n) := by
  have hfac : 2 ^ syracuseVal n * syracuseStep n = 3 * n + 1 :=
    two_pow_val2_mul_oddPart (3 * n + 1) (by omega)
  have hle := base3Sum_two_pow_mul_le (syracuseVal n) (syracuseStep n)
  rw [hfac, base3Sum_three_mul_add_one] at hle
  exact hle

/-! ### 2. Barrier `B-20a` (Base-3 Sum Blindness to `3n - 1`) & `count2` 4-Foil Separation -/

/-- **Barrier `B-20a` (`3n - 1` Trap on `base3Sum` Alone):**
    whenever `3 ∤ n`, subtracting `1` borrows only from the unit trit (`> 0`), so
    `base3Sum (3n - 1) = base3Sum n + 1 = base3Sum (3n + 1)` (blind to `3n - 1` cycles `5` and `17`!). -/
theorem base3Sum_three_mul_sub_one_of_mod3_ne_zero {n : Nat} (h3 : n % 3 ≠ 0) :
    base3Sum (3 * n - 1) = base3Sum n + 1 := by
  have hnpos : 1 ≤ n := by omega
  have hdecomp : 3 * n - 1 = 3 * (n - 1) + 2 := by omega
  have hsub_eq : 3 * (n / 3) + (n % 3 - 1) = n - 1 := by omega
  have hrlt : n % 3 - 1 < 3 := by omega
  rw [hdecomp, base3Sum_three_mul_add (by decide), ← hsub_eq, base3Sum_three_mul_add hrlt,
    base3Sum_step hnpos]
  omega

private def base3SumFuel : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else n % 3 + base3SumFuel fuel (n / 3)

private theorem base3SumFuel_eq :
    ∀ fuel n : Nat, n < 3 ^ fuel → base3SumFuel fuel n = base3Sum n
  | 0, n, hn => by
    have hz : n = 0 := by
      have : 3 ^ 0 = 1 := rfl
      omega
    subst hz; simp [base3SumFuel]
  | fuel + 1, n, hn => by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [base3SumFuel]
    · have hne : n ≠ 0 := by omega
      have hdiv : n / 3 < 3 ^ fuel := by rw [Nat.pow_succ] at hn; omega
      rw [base3SumFuel]
      simp only [hne, ↓reduceIte, base3Sum_step hpos, base3SumFuel_eq fuel (n / 3) hdiv]

private def base3Count2Fuel : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else (if n % 3 = 2 then 1 else 0) + base3Count2Fuel fuel (n / 3)

private theorem base3Count2Fuel_eq :
    ∀ fuel n : Nat, n < 3 ^ fuel → base3Count2Fuel fuel n = base3Count2 n
  | 0, n, hn => by
    have hz : n = 0 := by
      have : 3 ^ 0 = 1 := rfl
      omega
    subst hz; simp [base3Count2Fuel]
  | fuel + 1, n, hn => by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [base3Count2Fuel]
    · have hne : n ≠ 0 := by omega
      have hdiv : n / 3 < 3 ^ fuel := by rw [Nat.pow_succ] at hn; omega
      rw [base3Count2Fuel]
      simp only [hne, ↓reduceIte, base3Count2_step hpos, base3Count2Fuel_eq fuel (n / 3) hdiv]

/-- Resolving Foil 1 via `base3Count2`: `3n + 1` preserves `base3Count2`, whereas `3n - 1` at
    `n = 7` (`→ 20`) fails (`base3Count2 20 = 2 ≠ 1 = base3Count2 7`). -/
theorem base3Count2_breaks_minus_seven :
    base3Count2 (3 * 7 - 1) = 2 ∧ base3Count2 7 = 1 ∧ base3Count2 (3 * 7 - 1) ≠ base3Count2 7 := by
  rw [← base3Count2Fuel_eq 8 (3 * 7 - 1) (by decide), ← base3Count2Fuel_eq 8 7 (by decide)]
  decide

/-- Resolving Foil 3 (`5n + 1`): `base3Count2` fails at `13 → 66` and `base3Sum (5n+1) ≠ base3Sum n + 1` at `83 → 416`. -/
theorem base3_breaks_five_thirteen :
    base3Count2 (5 * 13 + 1) ≠ base3Count2 13 ∧ base3Sum (5 * 83 + 1) ≠ base3Sum 83 + 1 := by
  rw [← base3Count2Fuel_eq 8 (5 * 13 + 1) (by decide), ← base3Count2Fuel_eq 8 13 (by decide),
    ← base3SumFuel_eq 8 (5 * 83 + 1) (by decide), ← base3SumFuel_eq 8 83 (by decide)]
  decide

/-! ### 3. Parametric Infinite Ternary Anagram Family (`base3AnagramSeed k`) -/

/-- Evaluate an LSB-first base-3 list to `Nat`. -/
def base3Val : List Nat → Nat
  | [] => 0
  | d :: ds => d + 3 * base3Val ds

/-- Canonical predicate (no trailing MSB zeros) guaranteeing `base3Digits (base3Val ds) = ds`. -/
def IsCanonicalBase3 : List Nat → Prop
  | [] => True
  | [d] => 1 ≤ d ∧ d < 3
  | d :: d' :: ds => d < 3 ∧ IsCanonicalBase3 (d' :: ds)

private theorem isCanonicalBase3_cons_of_ne_nil {d : Nat} {ds : List Nat}
    (hd : d < 3) (hne : ds ≠ []) (hds : IsCanonicalBase3 ds) :
    IsCanonicalBase3 (d :: ds) := by
  cases ds with
  | nil => exact False.elim (hne rfl)
  | cons d' ds' => exact ⟨hd, hds⟩

private theorem base3Val_pos_of_canonical {d : Nat} {ds : List Nat}
    (h : IsCanonicalBase3 (d :: ds)) : 0 < base3Val (d :: ds) := by
  induction ds generalizing d with
  | nil =>
    simp only [IsCanonicalBase3] at h
    simp only [base3Val]
    omega
  | cons d' ds' ih =>
    simp only [IsCanonicalBase3] at h
    have hpos := ih h.2
    simp only [base3Val] at hpos ⊢
    omega

theorem base3Digits_of_base3Val_canonical (ds : List Nat) (h : IsCanonicalBase3 ds) :
    base3Digits (base3Val ds) = ds := by
  induction ds with
  | nil => simp [base3Val]
  | cons d ds ih =>
    have hpos := base3Val_pos_of_canonical h
    rw [base3Digits_step hpos]
    cases ds with
    | nil =>
      simp only [IsCanonicalBase3] at h
      simp only [base3Val]
      have hmod : (d + 3 * 0) % 3 = d := by omega
      have hdiv : (d + 3 * 0) / 3 = 0 := by omega
      rw [hmod, hdiv, base3Digits_zero]
    | cons d' ds' =>
      simp only [IsCanonicalBase3] at h
      have ih' := ih h.2
      simp only [base3Val]
      have hmod : (d + 3 * (d' + 3 * base3Val ds')) % 3 = d := by omega
      have hdiv : (d + 3 * (d' + 3 * base3Val ds')) / 3 = d' + 3 * base3Val ds' := by omega
      rw [hmod, hdiv]
      exact congrArg (d :: ·) ih'

private theorem base3Val_append (xs ys : List Nat) :
    base3Val (xs ++ ys) = base3Val xs + 3 ^ xs.length * base3Val ys := by
  induction xs with
  | nil => simp [base3Val]
  | cons x xs ih =>
    simp only [List.cons_append, base3Val, List.length_cons, Nat.pow_succ, ih]
    rw [Nat.mul_add, ← Nat.mul_assoc 3 (3 ^ xs.length), Nat.mul_comm 3 (3 ^ xs.length)]
    omega

private def repeatTernary4 (pat : List Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => pat ++ repeatTernary4 pat k

private theorem repeatTernary4_length (pat : List Nat) (hlen : pat.length = 4) (k : Nat) :
    (repeatTernary4 pat k).length = 4 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [repeatTernary4, List.length_append, hlen, ih]
    omega

private theorem repeatTernary4_count (pat : List Nat) (k d : Nat) :
    (repeatTernary4 pat k).count d = k * pat.count d := by
  induction k with
  | zero => simp [repeatTernary4]
  | succ k ih =>
    simp only [repeatTernary4, List.count_append, ih]
    rw [Nat.succ_mul, Nat.add_comm]

private theorem isCanonicalBase3_append_of_right {xs ys : List Nat}
    (hxs : ∀ d ∈ xs, d < 3) (hne : ys ≠ []) (hys : IsCanonicalBase3 ys) :
    IsCanonicalBase3 (xs ++ ys) := by
  induction xs with
  | nil => exact hys
  | cons x xs ih =>
    have hx : x < 3 := hxs x (by simp)
    have hrest : ∀ d ∈ xs, d < 3 := fun d hd => hxs d (by simp [hd])
    have hne' : xs ++ ys ≠ [] := by
      intro h
      cases xs <;> simp_all
    rw [List.cons_append]
    exact isCanonicalBase3_cons_of_ne_nil hx hne' (ih hrest)

private theorem eightyOne_mod_five (k : Nat) : 81 ^ k % 5 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private theorem eightyOne_ge_one (k : Nat) : 1 ≤ 81 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

/-- Infinite parametric ternary anagram family `(1404 * 81^k + 71) / 5` (`> 2^27` for `k ≥ 6`). -/
def base3AnagramSeed (k : Nat) : Nat :=
  (1404 * 81 ^ k + 71) / 5

/-- Syracuse image `(2106 * 81^k + 109) / 5` of `base3AnagramSeed k`. -/
def base3AnagramTarget (k : Nat) : Nat :=
  (2106 * 81 ^ k + 109) / 5

theorem five_mul_base3AnagramSeed (k : Nat) :
    5 * base3AnagramSeed k = 1404 * 81 ^ k + 71 := by
  have hm := eightyOne_mod_five k
  unfold base3AnagramSeed
  omega

theorem five_mul_base3AnagramTarget (k : Nat) :
    5 * base3AnagramTarget k = 2106 * 81 ^ k + 109 := by
  have hm := eightyOne_mod_five k
  unfold base3AnagramTarget
  omega

private theorem eightyOne_pow_mod_two (k : Nat) : 81 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

theorem base3AnagramSeed_odd (k : Nat) : base3AnagramSeed k % 2 = 1 := by
  have h5 := five_mul_base3AnagramSeed k
  have h81_odd := eightyOne_pow_mod_two k
  omega

theorem base3AnagramSeed_strictMono (k : Nat) :
    base3AnagramSeed k < base3AnagramSeed (k + 1) := by
  have h1 := five_mul_base3AnagramSeed k
  have h2 := five_mul_base3AnagramSeed (k + 1)
  have hp : 81 ^ (k + 1) = 81 ^ k * 81 := Nat.pow_succ 81 k
  rw [hp] at h2
  have hge := eightyOne_ge_one k
  omega

theorem lt_base3AnagramSeed (k : Nat) : k < base3AnagramSeed k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hs := base3AnagramSeed_strictMono k
    omega

theorem base3AnagramSeed_six_gt_134m : 134217728 < base3AnagramSeed 6 := by
  decide

private theorem oddPart_two_mul_odd_b3 (m : Nat) (hm : m % 2 = 1) : oddPart (2 * m) = m := by
  have hpos : 0 < 2 * m ∧ (2 * m) % 2 = 0 := by omega
  have h1 : oddPart (2 * m) = oddPart ((2 * m) / 2) := by
    rw [oddPart]; simp [hpos]
  have hdiv : (2 * m) / 2 = m := by omega
  have hno : ¬ (0 < m ∧ m % 2 = 0) := by omega
  have h2 : oddPart m = m := by
    rw [oddPart]; simp [hno]
  rw [h1, hdiv, h2]

theorem syracuseStep_base3AnagramSeed (k : Nat) :
    syracuseStep (base3AnagramSeed k) = base3AnagramTarget k := by
  have h1 := five_mul_base3AnagramSeed k
  have h2 := five_mul_base3AnagramTarget k
  have h81_odd := eightyOne_pow_mod_two k
  have hmul : 3 * base3AnagramSeed k + 1 = 2 * base3AnagramTarget k := by omega
  have hodd : base3AnagramTarget k % 2 = 1 := by omega
  unfold syracuseStep
  rw [hmul]
  exact oddPart_two_mul_odd_b3 _ hodd

theorem base3AnagramSeed_lt_syracuse (k : Nat) :
    base3AnagramSeed k < syracuseStep (base3AnagramSeed k) := by
  rw [syracuseStep_base3AnagramSeed]
  have h1 := five_mul_base3AnagramSeed k
  have h2 := five_mul_base3AnagramTarget k
  have hge := eightyOne_ge_one k
  omega

private theorem base3Val_rep2101 (k : Nat) :
    5 * base3Val (repeatTernary4 [2, 1, 0, 1] k) = 2 * (81 ^ k - 1) := by
  induction k with
  | zero => simp [repeatTernary4, base3Val]
  | succ k ih =>
    simp only [repeatTernary4, base3Val_append]
    have hpat : base3Val [2, 1, 0, 1] = 32 := by decide
    have hlen : ([2, 1, 0, 1] : List Nat).length = 4 := by decide
    have h34 : 3 ^ 4 = 81 := by decide
    have hge := eightyOne_ge_one k
    have hp : 81 ^ (k + 1) = 81 ^ k * 81 := Nat.pow_succ 81 k
    rw [hpat, hlen, h34]
    omega

private theorem base3Val_rep1210 (k : Nat) :
    5 * base3Val (repeatTernary4 [1, 2, 1, 0] k) = 81 ^ k - 1 := by
  induction k with
  | zero => simp [repeatTernary4, base3Val]
  | succ k ih =>
    simp only [repeatTernary4, base3Val_append]
    have hpat : base3Val [1, 2, 1, 0] = 16 := by decide
    have hlen : ([1, 2, 1, 0] : List Nat).length = 4 := by decide
    have h34 : 3 ^ 4 = 81 := by decide
    have hge := eightyOne_ge_one k
    have hp : 81 ^ (k + 1) = 81 ^ k * 81 := Nat.pow_succ 81 k
    rw [hpat, hlen, h34]
    omega

theorem base3Digits_base3AnagramSeed (k : Nat) :
    base3Digits (base3AnagramSeed k) = [1, 2, 2] ++ repeatTernary4 [2, 1, 0, 1] k ++ [1, 0, 1] := by
  have hcan : IsCanonicalBase3 ([1, 2, 2] ++ repeatTernary4 [2, 1, 0, 1] k ++ [1, 0, 1]) := by
    rw [List.append_assoc]
    apply isCanonicalBase3_append_of_right
    · intro d hd; simp at hd; omega
    · simp
    · apply isCanonicalBase3_append_of_right
      · induction k with
        | zero => simp [repeatTernary4]
        | succ k ih =>
          intro d hd
          simp only [repeatTernary4, List.mem_append] at hd
          rcases hd with hd | hd
          · simp at hd; omega
          · exact ih d hd
      · simp
      · simp [IsCanonicalBase3]
  have hval : base3Val ([1, 2, 2] ++ repeatTernary4 [2, 1, 0, 1] k ++ [1, 0, 1]) = base3AnagramSeed k := by
    rw [List.append_assoc, base3Val_append, base3Val_append]
    have hpre : base3Val [1, 2, 2] = 25 := by decide
    have hpre_len : ([1, 2, 2] : List Nat).length = 3 := by decide
    have hsuf : base3Val [1, 0, 1] = 10 := by decide
    have hrep_len := repeatTernary4_length [2, 1, 0, 1] (by decide) k
    have hrep_val := base3Val_rep2101 k
    have h5 := five_mul_base3AnagramSeed k
    have h33 : 3 ^ 3 = 27 := by decide
    have h34 : 3 ^ 4 = 81 := by decide
    have h3rep : 3 ^ (4 * k) = 81 ^ k := by rw [Nat.pow_mul, h34]
    have hge := eightyOne_ge_one k
    rw [hpre, hpre_len, h33, hrep_len, h3rep, hsuf]
    omega
  rw [← hval]
  exact base3Digits_of_base3Val_canonical _ hcan

theorem base3Digits_syracuseStep_base3AnagramSeed (k : Nat) :
    base3Digits (syracuseStep (base3AnagramSeed k)) =
      [2, 0, 1, 1] ++ repeatTernary4 [1, 2, 1, 0] k ++ [2, 1] := by
  have hcan : IsCanonicalBase3 ([2, 0, 1, 1] ++ repeatTernary4 [1, 2, 1, 0] k ++ [2, 1]) := by
    rw [List.append_assoc]
    apply isCanonicalBase3_append_of_right
    · intro d hd; simp at hd; omega
    · simp
    · apply isCanonicalBase3_append_of_right
      · induction k with
        | zero => simp [repeatTernary4]
        | succ k ih =>
          intro d hd
          simp only [repeatTernary4, List.mem_append] at hd
          rcases hd with hd | hd
          · simp at hd; omega
          · exact ih d hd
      · simp
      · simp [IsCanonicalBase3]
  have hval : base3Val ([2, 0, 1, 1] ++ repeatTernary4 [1, 2, 1, 0] k ++ [2, 1]) =
      base3AnagramTarget k := by
    rw [List.append_assoc, base3Val_append, base3Val_append]
    have hpre : base3Val [2, 0, 1, 1] = 38 := by decide
    have hpre_len : ([2, 0, 1, 1] : List Nat).length = 4 := by decide
    have hsuf : base3Val [2, 1] = 5 := by decide
    have hrep_len := repeatTernary4_length [1, 2, 1, 0] (by decide) k
    have hrep_val := base3Val_rep1210 k
    have h5 := five_mul_base3AnagramTarget k
    have h34 : 3 ^ 4 = 81 := by decide
    have h3rep : 3 ^ (4 * k) = 81 ^ k := by rw [Nat.pow_mul, h34]
    have hge := eightyOne_ge_one k
    rw [hpre, hpre_len, h34, hrep_len, h3rep, hsuf]
    omega
  rw [syracuseStep_base3AnagramSeed, ← hval]
  exact base3Digits_of_base3Val_canonical _ hcan

/-- Exact ternary digit-multiset conservation along the infinite rising family `base3AnagramSeed k`. -/
theorem base3AnagramSeed_digit_count_eq (k d : Nat) :
    (base3Digits (syracuseStep (base3AnagramSeed k))).count d =
      (base3Digits (base3AnagramSeed k)).count d := by
  rw [base3Digits_syracuseStep_base3AnagramSeed, base3Digits_base3AnagramSeed]
  simp only [List.count_append, repeatTernary4_count]
  have hp1 : ([2, 1, 0, 1] : List Nat).count d = ([1, 2, 1, 0] : List Nat).count d := by
    simp only [List.count_cons, List.count_nil]
    by_cases h0 : d = 0 <;> by_cases h1 : d = 1 <;> by_cases h2 : d = 2 <;>
      simp [h0, h1, h2] <;> omega
  have hp2 : ([1, 2, 2] : List Nat).count d + ([1, 0, 1] : List Nat).count d =
      ([2, 0, 1, 1] : List Nat).count d + ([2, 1] : List Nat).count d := by
    simp only [List.count_cons, List.count_nil]
    by_cases h0 : d = 0 <;> by_cases h1 : d = 1 <;> by_cases h2 : d = 2 <;>
      simp [h0, h1, h2] <;> omega
  rw [hp1]
  omega

end CollatzLean
