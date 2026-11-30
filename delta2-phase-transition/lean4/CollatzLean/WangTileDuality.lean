import CollatzLean.Steiner

/-!
# Phase 35E: The Six-Tile `2 ↔ 3` Duality and the Base-6 Cellular Automaton

A single local rule `3 * r + d = 2 * q + r'` (with `r, r' ∈ {0, 1}` and `d, q ∈ {0, 1, 2}`: six
Wang tiles with west `r`, north `d`, south `q`, east `r'`) carries both primes at once:

* read along a **row** (ternary digits, most significant first) it divides by `2`
  (`rowPass_spec`);
* read down a **column** (binary digits, least significant first) it multiplies by `3` and adds
  the incoming carry (`colPass_spec`).

Tiling a rectangle is consistent in both sweep orders (`gridCols_eq_gridRows`) and its boundary
satisfies the mixed-radix law `N_top + 3^w * L = 2^h * N_bottom + R` (`grid_boundary`).
With zero west boundary the tiling converts base `3` into base `2` (`grid_base_conversion`),
and an odd Collatz step is one tile column with carry-in `2` (`odd_shortcut_is_tile_column`).

In base `6 = 2 * 3` the same rule becomes carry-free: multiplication by `3` is a radius-one
cellular automaton (`mul3Base6_spec`, `mul3Base6_local`), and the whole shortcut map is a
composition of such local maps (`collatz_base6_cellular`).
-/

namespace CollatzLean

/-- The tile rule: `(south, east)` from `(west, north)`. -/
def tile (r d : Nat) : Nat × Nat := ((3 * r + d) / 2, (3 * r + d) % 2)

theorem tile_eq (r d : Nat) : 3 * r + d = 2 * (tile r d).1 + (tile r d).2 := by
  simp only [tile]; omega

theorem tile_range (r d : Nat) (hr : r < 2) (hd : d < 3) :
    (tile r d).1 < 3 ∧ (tile r d).2 < 2 := by
  simp only [tile]; omega

/-- Ternary value, most significant digit first. -/
def tritsVal : List Nat → Nat
  | [] => 0
  | d :: ds => d * 3 ^ ds.length + tritsVal ds

/-- Binary value, least significant bit first. -/
def bitsVal : List Nat → Nat
  | [] => 0
  | b :: bs => b + 2 * bitsVal bs

/-- Sweep one row west to east: `(south word, east remainder)`. -/
def rowPass (r : Nat) : List Nat → List Nat × Nat
  | [] => ([], r)
  | d :: ds => ((tile r d).1 :: (rowPass (tile r d).2 ds).1, (rowPass (tile r d).2 ds).2)

/-- Sweep one column north to south: `(east word, south carry)`. -/
def colPass (d : Nat) : List Nat → List Nat × Nat
  | [] => ([], d)
  | r :: rs => ((tile r d).2 :: (colPass (tile r d).1 rs).1, (colPass (tile r d).1 rs).2)

theorem rowPass_length (r : Nat) (ds : List Nat) : (rowPass r ds).1.length = ds.length := by
  induction ds generalizing r with
  | nil => rfl
  | cons d ds ih => simp [rowPass, ih]

theorem colPass_length (d : Nat) (rs : List Nat) : (colPass d rs).1.length = rs.length := by
  induction rs generalizing d with
  | nil => rfl
  | cons r rs ih => simp [colPass, ih]

/-- **Rows divide by two in base three.** -/
theorem rowPass_spec (r : Nat) (ds : List Nat) :
    3 ^ ds.length * r + tritsVal ds = 2 * tritsVal (rowPass r ds).1 + (rowPass r ds).2 := by
  induction ds generalizing r with
  | nil => simp [rowPass, tritsVal]
  | cons d ds ih =>
    have ht := tile_eq r d
    have h := ih (tile r d).2
    simp only [rowPass, tritsVal, List.length_cons, rowPass_length, Nat.pow_succ]
    generalize (tile r d).1 = q at ht ⊢
    generalize (tile r d).2 = r' at ht h ⊢
    generalize 3 ^ ds.length = P at h ⊢
    have e : P * (3 * r + d) = P * (2 * q + r') := by rw [ht]
    simp only [Nat.mul_add] at e
    have e1 : P * 3 * r = P * (3 * r) := Nat.mul_assoc _ _ _
    have e2 : d * P = P * d := Nat.mul_comm _ _
    have e3 : P * (2 * q) = 2 * (q * P) := by grind
    omega

/-- **Columns multiply by three in base two.** -/
theorem colPass_spec (d : Nat) (rs : List Nat) :
    3 * bitsVal rs + d = bitsVal (colPass d rs).1 + 2 ^ rs.length * (colPass d rs).2 := by
  induction rs generalizing d with
  | nil => simp [colPass, bitsVal]
  | cons r rs ih =>
    have ht := tile_eq r d
    have h := ih (tile r d).1
    simp only [colPass, bitsVal, List.length_cons, Nat.pow_succ]
    have e : 2 ^ rs.length * 2 * (colPass (tile r d).1 rs).2
        = 2 * (2 ^ rs.length * (colPass (tile r d).1 rs).2) := by grind
    omega

/-- Tile a rectangle row by row: `(bottom word, east column)`. -/
def gridRows : List Nat → List Nat → List Nat × List Nat
  | [], top => (top, [])
  | l :: ls, top =>
    ((gridRows ls (rowPass l top).1).1, (rowPass l top).2 :: (gridRows ls (rowPass l top).1).2)

/-- Tile a rectangle column by column: `(bottom word, east column)`. -/
def gridCols : List Nat → List Nat → List Nat × List Nat
  | left, [] => ([], left)
  | left, d :: ds =>
    ((colPass d left).2 :: (gridCols (colPass d left).1 ds).1, (gridCols (colPass d left).1 ds).2)

theorem gridRows_bottom_length (left top : List Nat) :
    (gridRows left top).1.length = top.length := by
  induction left generalizing top with
  | nil => rfl
  | cons l ls ih => simp [gridRows, ih, rowPass_length]

theorem gridRows_right_length (left top : List Nat) :
    (gridRows left top).2.length = left.length := by
  induction left generalizing top with
  | nil => rfl
  | cons l ls ih => simp [gridRows, ih]

/-- **Mixed-radix boundary law of a tiled rectangle.** -/
theorem grid_boundary (left top : List Nat) :
    tritsVal top + 3 ^ top.length * bitsVal left
      = 2 ^ left.length * tritsVal (gridRows left top).1 + bitsVal (gridRows left top).2 := by
  induction left generalizing top with
  | nil => simp [gridRows, bitsVal]
  | cons l ls ih =>
    have hrow := rowPass_spec l top
    have h := ih (rowPass l top).1
    rw [rowPass_length] at h
    simp only [gridRows, bitsVal, List.length_cons, Nat.pow_succ]
    have e1 : 3 ^ top.length * (l + 2 * bitsVal ls)
        = 3 ^ top.length * l + 2 * (3 ^ top.length * bitsVal ls) := by grind
    have e2 : 2 ^ ls.length * 2 * tritsVal (gridRows ls (rowPass l top).1).1
        = 2 * (2 ^ ls.length * tritsVal (gridRows ls (rowPass l top).1).1) := by grind
    omega

theorem gridRows_nil_top (left : List Nat) : gridRows left [] = ([], left) := by
  induction left with
  | nil => rfl
  | cons l ls ih => simp [gridRows, rowPass, ih]

theorem gridRows_cons_top (left : List Nat) (d : Nat) (ds : List Nat) :
    gridRows left (d :: ds)
      = ((colPass d left).2 :: (gridRows (colPass d left).1 ds).1,
          (gridRows (colPass d left).1 ds).2) := by
  induction left generalizing d ds with
  | nil => rfl
  | cons l ls ih => simp only [gridRows, rowPass, colPass, ih]

/-- **Sweep-order independence.** Tiling by rows and tiling by columns give the same rectangle. -/
theorem gridCols_eq_gridRows (left top : List Nat) : gridCols left top = gridRows left top := by
  induction top generalizing left with
  | nil => rw [gridRows_nil_top]; cases left <;> rfl
  | cons d ds ih =>
    rw [gridRows_cons_top]
    cases left <;> simp only [gridCols, ih]

theorem bitsVal_zeros (h : Nat) : bitsVal (List.replicate h 0) = 0 := by
  induction h with
  | zero => rfl
  | succ h ih => simp [List.replicate_succ, bitsVal, ih]

theorem bitsVal_lt (bs : List Nat) (hb : ∀ b ∈ bs, b < 2) : bitsVal bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsVal]
  | cons b bs ih =>
    have h1 := hb b (by simp)
    have h2 := ih (fun x hx => hb x (by simp [hx]))
    simp only [bitsVal, List.length_cons, Nat.pow_succ]
    omega

theorem rowPass_rem_lt (r : Nat) (ds : List Nat) (hr : r < 2) : (rowPass r ds).2 < 2 := by
  induction ds generalizing r with
  | nil => exact hr
  | cons d ds ih =>
    simp only [rowPass]
    exact ih _ (by simp only [tile]; omega)

theorem gridRows_right_bits (left top : List Nat) (hl : ∀ l ∈ left, l < 2) :
    ∀ b ∈ (gridRows left top).2, b < 2 := by
  induction left generalizing top with
  | nil => intro b hb; simp [gridRows] at hb
  | cons l ls ih =>
    intro b hb
    simp only [gridRows, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact rowPass_rem_lt l top (hl l (by simp))
    · exact ih _ (fun x hx => hl x (by simp [hx])) b hb

/-- **Base conversion.** With zero west boundary, a height-`h` tiling of the ternary word `top`
    outputs `N / 2^h` at the bottom and the low `h` binary digits of `N` on the east side. -/
theorem grid_base_conversion (h : Nat) (top : List Nat) :
    tritsVal (gridRows (List.replicate h 0) top).1 = tritsVal top / 2 ^ h ∧
      bitsVal (gridRows (List.replicate h 0) top).2 = tritsVal top % 2 ^ h := by
  have hb := grid_boundary (List.replicate h 0) top
  rw [bitsVal_zeros, Nat.mul_zero, Nat.add_zero, List.length_replicate] at hb
  have hlt := bitsVal_lt (gridRows (List.replicate h 0) top).2
    (gridRows_right_bits _ top (fun l hl => by
      have := List.eq_of_mem_replicate hl; omega))
  rw [gridRows_right_length, List.length_replicate] at hlt
  rw [hb]
  constructor
  · rw [Nat.mul_add_div (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hlt, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- **An odd Collatz step is one tile column.** For `n = 1 + 2 * v` with `v` in binary, the
    shortcut value `T(n) = 3 * v + 2` is the column sweep of `v` with carry-in `2`. -/
theorem odd_shortcut_is_tile_column (rs : List Nat) :
    shortcutStep (bitsVal (1 :: rs))
      = bitsVal (colPass 2 rs).1 + 2 ^ rs.length * (colPass 2 rs).2 := by
  have h := colPass_spec 2 rs
  have hodd : (1 + 2 * bitsVal rs) % 2 ≠ 0 := by omega
  simp only [bitsVal, shortcutStep, hodd, ↓reduceIte]
  omega

/-- Base-6 value, least significant digit first. -/
def sixVal : List Nat → Nat
  | [] => 0
  | d :: ds => d + 6 * sixVal ds

/-- Multiplication by `3` (plus carry-in `c`) in base `6`. The carry passed to the next digit is
    `d / 2`: it depends on the current input digit only, never on the incoming carry. -/
def mul3Base6 (c : Nat) : List Nat → List Nat
  | [] => [c]
  | d :: ds => (3 * (d % 2) + c) :: mul3Base6 (d / 2) ds

theorem mul3Base6_spec (c : Nat) (ds : List Nat) :
    sixVal (mul3Base6 c ds) = 3 * sixVal ds + c := by
  induction ds generalizing c with
  | nil => simp [mul3Base6, sixVal]
  | cons d ds ih => simp only [mul3Base6, sixVal, ih]; omega

theorem mul3Base6_digits (c : Nat) (ds : List Nat) (hc : c < 3) (hd : ∀ d ∈ ds, d < 6) :
    ∀ x ∈ mul3Base6 c ds, x < 6 := by
  induction ds generalizing c with
  | nil => intro x hx; simp [mul3Base6] at hx; omega
  | cons d ds ih =>
    intro x hx
    simp only [mul3Base6, List.mem_cons] at hx
    have hd6 := hd d (by simp)
    rcases hx with rfl | hx
    · omega
    · exact ih (d / 2) (by omega) (fun y hy => hd y (by simp [hy])) x hx

/-- **Radius-one locality.** Output digit `i + 1` of `3 * n` in base `6` is determined by input
    digits `i` and `i + 1` alone. -/
theorem mul3Base6_local (c : Nat) (ds : List Nat) (i : Nat) (hi : i + 1 < ds.length) :
    (mul3Base6 c ds).getD (i + 1) 0 = 3 * (ds.getD (i + 1) 0 % 2) + ds.getD i 0 / 2 := by
  induction ds generalizing c i with
  | nil => simp at hi
  | cons d ds ih =>
    cases ds with
    | nil => simp at hi
    | cons d' ds' =>
      cases i with
      | zero => simp [mul3Base6]
      | succ i =>
        have := ih (d / 2) i (by simpa using hi)
        simpa [mul3Base6] using this

theorem mul3Base6_head_lt (c : Nat) (ds : List Nat) (hc : c < 3) :
    ∃ x xs, mul3Base6 c ds = x :: xs ∧ x < 6 := by
  cases ds with
  | nil => exact ⟨c, [], rfl, by omega⟩
  | cons d ds => exact ⟨3 * (d % 2) + c, _, rfl, by omega⟩

theorem sixVal_tail_of_mul3 (c : Nat) (ds : List Nat) (hc : c < 3) (k : Nat)
    (hk : 3 * sixVal ds + c = 6 * k) : sixVal (mul3Base6 c ds).tail = k := by
  obtain ⟨x, xs, hx, hlt⟩ := mul3Base6_head_lt c ds hc
  have := mul3Base6_spec c ds
  rw [hx] at this ⊢
  simp only [sixVal, List.tail_cons] at this ⊢
  omega

/-- The shortcut Collatz map on base-6 digit strings, built only from the local rule. -/
def collatzBase6 (ds : List Nat) : List Nat :=
  if sixVal ds % 2 = 0 then (mul3Base6 0 ds).tail
  else (mul3Base6 0 (mul3Base6 1 ds)).tail

/-- **Collatz is a cellular automaton in base six.** Halving is "multiply by three, shift one
    digit", and `3 * n + 1` never carries, so `T` is a composition of radius-one local maps. -/
theorem collatz_base6_cellular (ds : List Nat) :
    sixVal (collatzBase6 ds) = shortcutStep (sixVal ds) := by
  unfold collatzBase6 shortcutStep
  rcases Nat.mod_two_eq_zero_or_one (sixVal ds) with hpar | hpar
  · simp only [hpar, ↓reduceIte]
    exact sixVal_tail_of_mul3 0 ds (by omega) _ (by omega)
  · have hne : sixVal ds % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    apply sixVal_tail_of_mul3 0 _ (by omega)
    rw [mul3Base6_spec]
    omega

end CollatzLean
