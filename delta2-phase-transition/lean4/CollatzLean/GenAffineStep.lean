import CollatzLean.ClusterCollisionCalculus

namespace CollatzLean

/-!
# Phase 66 (C1 + C3): general `q n ± 1` odd-to-odd step and the Object #1 law bundle

The `BiRadixCarrySystem` v7 bundles are parameterised by the map so that the kill-switch foils become
statements about instances. This Mathlib-free module provides:

1. `genNum q minus n` (`q n + 1` or `q n - 1`), `genSyrStep`, `genSyrVal`, `iterGenSyr`, with
   `(3, +)` definitionally equal to `syracuseStep` / `syracuseVal`.
2. `structure OverflowLaws (q) (minus) : Prop` — the pilot law bundle for Object #1 with four
   named fields.
3. Verdicts as theorems:
   * neutral fields (hold for every odd `q ≥ 3` and both signs): `genSyr_affine_step`,
     `genSyr_window_transfer`;
   * discriminating fields: `mod4_drop` and `mersenne_shield` hold at `(3, +)` and fail at
     `(3, -)` and `(5, +)`, uniformly and with witnesses above `2^27`.

**Scope (stated honestly):** the two discriminating fields break on `3n - 1` only up to the
mirror `n ↦ -n` (for `3n - 1` the dropping class is `3 mod 4`, not `1 mod 4`). They show the
bundle is sign- and slope-sensitive; they exclude no cycle. Cycle separation of `3n - 1` comes
from the size object (ratio sign), not from Object #1.
-/

/-- Numerator of the general odd step: `q n - 1` if `minus`, else `q n + 1`. -/
def genNum (q : Nat) (minus : Bool) (n : Nat) : Nat :=
  if minus then q * n - 1 else q * n + 1

/-- General odd-to-odd step `n ↦ oddPart (q n ± 1)`. -/
def genSyrStep (q : Nat) (minus : Bool) (n : Nat) : Nat := oddPart (genNum q minus n)

/-- Halving exponent of the general step. -/
def genSyrVal (q : Nat) (minus : Bool) (n : Nat) : Nat := val2 (genNum q minus n)

/-- Iterate of the general step. -/
def iterGenSyr (q : Nat) (minus : Bool) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => iterGenSyr q minus k (genSyrStep q minus x)

theorem genSyrStep_three_plus (n : Nat) : genSyrStep 3 false n = syracuseStep n := rfl

theorem genSyrVal_three_plus (n : Nat) : genSyrVal 3 false n = syracuseVal n := rfl

theorem iterGenSyr_three_plus (k n : Nat) : iterGenSyr 3 false k n = iterSyracuse k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [iterGenSyr, iterSyracuse, genSyrStep_three_plus, ih]

private theorem val2_two_pow_mul_odd_66 (v t : Nat) (ht : t % 2 = 1) :
    val2 (2 ^ v * t) = v := by
  induction v with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, val2]
    have hne : t % 2 ≠ 0 := by omega
    simp [hne]
  | succ v ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc]
    have hpos : 0 < 2 * (2 ^ v * t) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (one_le_pow_pos 2 v (by decide)) (by omega))
    have hev : (2 * (2 ^ v * t)) % 2 = 0 := by omega
    have hdiv : (2 * (2 ^ v * t)) / 2 = 2 ^ v * t := by omega
    rw [val2]
    simp only [hpos, hev, and_self, ↓reduceDIte, hdiv]
    rw [ih]

/-- **Neutral law 1 (affine step):** `2^v * T(n) = q n ± 1` for every `q`, sign and `n`. -/
theorem genSyr_affine_step (q : Nat) (minus : Bool) (n : Nat) :
    2 ^ genSyrVal q minus n * genSyrStep q minus n = genNum q minus n := by
  unfold genSyrVal genSyrStep
  rcases Nat.eq_zero_or_pos (genNum q minus n) with h0 | hpos
  · rw [h0]; rw [oddPart]; simp
  · exact two_pow_val2_mul_oddPart _ hpos

private theorem genNum_window (q : Nat) (minus : Bool) (d u r : Nat) (hqr : 1 ≤ q * r) :
    genNum q minus (2 ^ d * u + r) = 2 ^ d * (q * u) + genNum q minus r := by
  unfold genNum
  have hexp : q * (2 ^ d * u + r) = 2 ^ d * (q * u) + q * r := by
    rw [Nat.mul_add, Nat.mul_left_comm]
  cases minus with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
  | true => simp only [↓reduceIte]; omega

private theorem genNum_pos (q : Nat) (minus : Bool) (r : Nat) (hq : 3 ≤ q) (hr : 1 ≤ r) :
    1 ≤ genNum q minus r := by
  unfold genNum
  have h : 3 ≤ q * r := Nat.le_trans hq (Nat.le_mul_of_pos_right q hr)
  cases minus <;> simp <;> omega

/-- **Neutral law 2 (window transfer):** for every `q ≥ 3`, both signs and every odd `r`, an
    upper block passes through one step untouched except for the factor `q`, as long as the step's
    halving exponent fits in the window. -/
theorem genSyr_window_transfer (q : Nat) (minus : Bool) (hq : 3 ≤ q) (d u r : Nat)
    (hr : r % 2 = 1) (hv : genSyrVal q minus r < d) :
    genSyrVal q minus (2 ^ d * u + r) = genSyrVal q minus r ∧
    genSyrStep q minus (2 ^ d * u + r) =
      2 ^ (d - genSyrVal q minus r) * (q * u) + genSyrStep q minus r := by
  have hr1 : 1 ≤ r := by omega
  have hnum_pos := genNum_pos q minus r hq hr1
  have hqr : 1 ≤ q * r := Nat.le_trans (by omega) (Nat.le_mul_of_pos_right q hr1)
  let v := genSyrVal q minus r
  have hfact : 2 ^ v * genSyrStep q minus r = genNum q minus r := genSyr_affine_step q minus r
  have hodd : genSyrStep q minus r % 2 = 1 := oddPart_odd _ hnum_pos
  have hd_pow : 2 ^ d = 2 ^ v * 2 ^ (d - v) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hsplit : genNum q minus (2 ^ d * u + r) =
      2 ^ v * (2 ^ (d - v) * (q * u) + genSyrStep q minus r) := by
    rw [genNum_window q minus d u r hqr, Nat.mul_add, hfact, hd_pow, Nat.mul_assoc]
  have heven : (2 ^ (d - v) * (q * u)) % 2 = 0 := by
    have hpow : 2 ^ (d - v) = 2 * 2 ^ (d - v - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    rw [hpow, Nat.mul_assoc]; omega
  have hpar : (2 ^ (d - v) * (q * u) + genSyrStep q minus r) % 2 = 1 := by omega
  constructor
  · unfold genSyrVal
    rw [hsplit, val2_two_pow_mul_odd_66 v _ hpar]
    rfl
  · unfold genSyrStep
    rw [hsplit, oddPart_two_pow_mul_odd_62 v _ hpar]
    rfl

/-- **Object #1 law bundle (`OverflowLaws`)**, parameterised by the map `n ↦ oddPart (q n ± 1)`. -/
structure OverflowLaws (q : Nat) (minus : Bool) : Prop where
  /-- `2^v * T(n) = q n ± 1`. -/
  affine_step : ∀ n : Nat,
    2 ^ genSyrVal q minus n * genSyrStep q minus n = genNum q minus n
  /-- An upper block passes through a non-overflowing step multiplied by `q`. -/
  window_transfer : ∀ d u r : Nat, r % 2 = 1 → genSyrVal q minus r < d →
    genSyrStep q minus (2 ^ d * u + r) =
      2 ^ (d - genSyrVal q minus r) * (q * u) + genSyrStep q minus r
  /-- The residue class `1 mod 4` drops in one step (smallest certified window). -/
  mod4_drop : ∀ n : Nat, n % 4 = 1 → 1 < n → genSyrStep q minus n < n
  /-- No odd `n` has numerator twice a Mersenne number (no rising step lands on `2^B - 1`). -/
  mersenne_shield : ∀ n B : Nat, n % 2 = 1 → genNum q minus n ≠ 2 * (2 ^ B - 1)

/-- **The `3n + 1` instance.** -/
theorem overflowLaws_three_plus : OverflowLaws 3 false where
  affine_step := genSyr_affine_step 3 false
  window_transfer := fun d u r hr hv =>
    (genSyr_window_transfer 3 false (by decide) d u r hr hv).2
  mod4_drop := by
    intro n hmod hn
    obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
    have hnum : genNum 3 false (4 * k + 1) = 2 ^ 2 * (3 * k + 1) := by
      unfold genNum; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    unfold genSyrStep
    rw [hnum, oddPart_two_pow_mul_any_62]
    have := oddPart_le_62 (3 * k + 1)
    omega
  mersenne_shield := fun n B _ => mod3_mersenne_jump_shield n B

/-- **Foil 1 verdict, uniform:** under `3n - 1` every `n ≡ 1 (mod 4)`, `n > 1`, *rises*. -/
theorem three_minus_mod4_rises (n : Nat) (hmod : n % 4 = 1) (hn : 1 < n) :
    n < genSyrStep 3 true n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
  have hnum : genNum 3 true (4 * k + 1) = 2 ^ 1 * (6 * k + 1) := by
    unfold genNum; simp only [↓reduceIte]; omega
  unfold genSyrStep
  rw [hnum, oddPart_two_pow_mul_odd_62 1 _ (by omega)]
  omega

/-- **Foil 3 verdict, uniform:** under `5n + 1` every `n ≡ 1 (mod 4)` *rises*. -/
theorem five_plus_mod4_rises (n : Nat) (hmod : n % 4 = 1) : n < genSyrStep 5 false n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
  have hnum : genNum 5 false (4 * k + 1) = 2 ^ 1 * (10 * k + 3) := by
    unfold genNum; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  unfold genSyrStep
  rw [hnum, oddPart_two_pow_mul_odd_62 1 _ (by omega)]
  omega

/-- The bundle is not inhabited at `3n - 1` (field `mod4_drop` breaks at `5` and at `17`). -/
theorem not_overflowLaws_three_minus : ¬ OverflowLaws 3 true := fun h =>
  absurd (h.mod4_drop 5 (by decide) (by decide))
    (Nat.not_lt.mpr (Nat.le_of_lt (three_minus_mod4_rises 5 (by decide) (by decide))))

/-- The bundle is not inhabited at `5n + 1` (field `mod4_drop` breaks at `13` and at `17`). -/
theorem not_overflowLaws_five_plus : ¬ OverflowLaws 5 false := fun h =>
  absurd (h.mod4_drop 13 (by decide) (by decide))
    (Nat.not_lt.mpr (Nat.le_of_lt (five_plus_mod4_rises 13 (by decide))))

/-- `mersenne_shield` also fails on both foils, with witnesses above `2^27`:
    `3 * 357913941 - 1 = 2 * (2^29 - 1)` and `5 * 429496729 + 1 = 2 * (2^30 - 1)`. -/
theorem mersenne_shield_breaks_foils :
    (2 ^ 27 < 357913941 ∧ 357913941 % 2 = 1 ∧ genNum 3 true 357913941 = 2 * (2 ^ 29 - 1)) ∧
    (2 ^ 27 < 429496729 ∧ 429496729 % 2 = 1 ∧ genNum 5 false 429496729 = 2 * (2 ^ 30 - 1)) := by
  refine ⟨⟨by decide, by decide, ?_⟩, ⟨by decide, by decide, ?_⟩⟩
  · unfold genNum; decide
  · unfold genNum; decide

/-- Foil cycles on the general map: `5 → 7 → 5` under `3n - 1`; `13 → 33 → 83 → 13` under
    `5n + 1`. -/
theorem genSyr_foil_cycles :
    iterGenSyr 3 true 2 5 = 5 ∧ iterGenSyr 5 false 3 13 = 13 := by
  have s5 : genSyrStep 3 true 5 = 7 := by
    change oddPart (2 ^ 1 * 7) = 7; exact oddPart_two_pow_mul_odd_62 1 7 (by decide)
  have s7 : genSyrStep 3 true 7 = 5 := by
    change oddPart (2 ^ 2 * 5) = 5; exact oddPart_two_pow_mul_odd_62 2 5 (by decide)
  have s13 : genSyrStep 5 false 13 = 33 := by
    change oddPart (2 ^ 1 * 33) = 33; exact oddPart_two_pow_mul_odd_62 1 33 (by decide)
  have s33 : genSyrStep 5 false 33 = 83 := by
    change oddPart (2 ^ 1 * 83) = 83; exact oddPart_two_pow_mul_odd_62 1 83 (by decide)
  have s83 : genSyrStep 5 false 83 = 13 := by
    change oddPart (2 ^ 5 * 13) = 13; exact oddPart_two_pow_mul_odd_62 5 13 (by decide)
  constructor
  · simp only [iterGenSyr, s5, s7]
  · simp only [iterGenSyr, s13, s33, s83]

/-- **Non-vacuity above `2^27`:** the `(3, +)` drop field applies at `n = 2^27 + 1`, where both
    foils rise. -/
example :
    genSyrStep 3 false (2 ^ 27 + 1) < 2 ^ 27 + 1 ∧
    2 ^ 27 + 1 < genSyrStep 3 true (2 ^ 27 + 1) ∧
    2 ^ 27 + 1 < genSyrStep 5 false (2 ^ 27 + 1) :=
  ⟨overflowLaws_three_plus.mod4_drop _ (by decide) (by decide),
   three_minus_mod4_rises _ (by decide) (by decide),
   five_plus_mod4_rises _ (by decide)⟩

end CollatzLean
