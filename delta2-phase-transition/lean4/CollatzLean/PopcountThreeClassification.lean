import CollatzLean.CarryObstruction
import CollatzLean.CyclePopcountThreeSynthesis

namespace CollatzLean

/-!
# Phase 26D: Symbolic `popcount = 3` 3-Step Syracuse Classification (`4 ≤ s₂(S³(z)) ≤ 9`)

Classifies all odd `popcount = 3` integers `z = 2^a + 2^b + 1` (`12 ≤ a`, `1 ≤ b < a`)
uniformly after `3` Syracuse steps across all **11 symbolic carry regimes**:

1. **`b = 1..6` low-bit boundary collisions:** explicit closed-form `3`-step identities yielding
   exact Hamming weights `5, 5, 6, 5, 8, 7`.
2. **`a - b = 1..4` high-bit adjacency collisions (`7 ≤ b`):** explicit closed-form `3`-step
   identities yielding exact Hamming weights `4, 5, 7, 7`.
3. **Generic well-separated regime (`7 ≤ b`, `5 ≤ a - b`):** proves zero inter-block carries across
   all three steps (`iterSyracuse 3 (2^a + 2^b + 1) = 2^(a - 6) * 27 + 2^(b - 6) * 27 + 1`)
   and exact Hamming weight **`9`** (`iterSyracuse_three_popcount_three_generic`).
4. **Universal `odd_popcount_three_three_step_bounds`:**
   for **every** odd `y ≥ 4097` with `popcount y = 3`, proves
   **`4 ≤ popcount (iterSyracuse 3 y) ∧ popcount (iterSyracuse 3 y) ≤ 9`** — enabling the
   `7/2` (`(7 * o + 13) / 2`) amortized cycle popcount upgrade in Phase 26E!
-/

private theorem pow_le_pow_exp_26d {b e1 e2 : Nat} (hb : 1 ≤ b) (h : e1 ≤ e2) : b ^ e1 ≤ b ^ e2 := by
  have hsplit : e2 = e1 + (e2 - e1) := by omega
  rw [hsplit, Nat.pow_add]
  have hpos : 1 ≤ b ^ (e2 - e1) := one_le_pow_pos b _ hb
  have hm := Nat.mul_le_mul_left (b ^ e1) hpos
  omega

private theorem oddPart_two_mul_26d (y : Nat) (hy : 1 ≤ y) : oddPart (2 * y) = oddPart y := by
  have hcond : 0 < 2 * y ∧ (2 * y) % 2 = 0 := ⟨by omega, by omega⟩
  rw [oddPart]
  simp only [hcond, and_self, ↓reduceDIte]
  have hdiv : (2 * y) / 2 = y := Nat.mul_div_cancel_left y (by decide)
  rw [hdiv]

private theorem oddPart_of_odd_26d (y : Nat) (hy : y % 2 = 1) : oddPart y = y := by
  rw [oddPart]
  split <;> omega

private theorem oddPart_two_pow_mul_26d (e u : Nat) (hu_pos : 1 ≤ u) (hu_odd : u % 2 = 1) :
    oddPart (2 ^ e * u) = u := by
  induction e with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul]
    exact oddPart_of_odd_26d u hu_odd
  | succ e ih =>
    have hpow : 2 ^ (e + 1) * u = 2 * (2 ^ e * u) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc]
    have hpos : 1 ≤ 2 ^ e * u := Nat.mul_pos (one_le_pow_pos 2 e (by decide)) hu_pos
    rw [hpow, oddPart_two_mul_26d _ hpos, ih]

private theorem syracuseStep_two_pow_mul_26d (e u : Nat) (hu_pos : 1 ≤ u) (hu_odd : u % 2 = 1)
    (n : Nat) (h : 3 * n + 1 = 2 ^ e * u) : syracuseStep n = u := by
  dsimp [syracuseStep]
  rw [h]
  exact oddPart_two_pow_mul_26d e u hu_pos hu_odd

private theorem two_pow_odd_add_const_26d (e c r : Nat) (he : 1 ≤ e) (hr : r % 2 = 1) :
    (2 ^ e * c + r) % 2 = 1 := by
  have hsp : e = (e - 1) + 1 := by omega
  rw [hsp, Nat.pow_succ, Nat.mul_comm (2 ^ (e - 1)) 2, Nat.mul_assoc]
  omega

private theorem two_pow_split_shift_26d (s r : Nat) :
    2 ^ (s + r) = 2 ^ s * 2 ^ r := Nat.pow_add 2 s r

/-! ### Low-Bit Regimes `b = 1..6` (`12 ≤ a`) -/

private theorem pop3_b1_26d (a : Nat) (ha : 12 ≤ a) :
    iterSyracuse 3 (2 ^ a + 2 ^ 1 + 1) = 2 ^ (a - 7) * 27 + 1 ∧
    popcount (iterSyracuse 3 (2 ^ a + 2 ^ 1 + 1)) = 5 := by
  let k := a - 12
  have ha_eq : a = k + 12 := by dsimp [k]; omega
  have ha7_eq : a - 7 = k + 5 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 12) + 2 ^ 1 + 1) = 2 ^ (k + 11) * 3 + 5 := by
    apply syracuseStep_two_pow_mul_26d 1 _ (by omega)
      (two_pow_odd_add_const_26d (k + 11) 3 5 (by omega) (by decide))
    have hp : 2 ^ (k + 12) = 2 * 2 ^ (k + 11) := by
      rw [show k + 12 = 1 + (k + 11) by omega, Nat.pow_add]
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    rw [hp, h21]; omega
  have hs2 : syracuseStep (2 ^ (k + 11) * 3 + 5) = 2 ^ (k + 7) * 9 + 1 := by
    apply syracuseStep_two_pow_mul_26d 4 _ (by omega)
      (two_pow_odd_add_const_26d (k + 7) 9 1 (by omega) (by decide))
    have hp : 2 ^ (k + 11) = 16 * 2 ^ (k + 7) := by
      rw [show k + 11 = 4 + (k + 7) by omega, Nat.pow_add]
    have h24 : (2 : Nat) ^ 4 = 16 := rfl
    rw [hp, h24]; omega
  have hs3 : syracuseStep (2 ^ (k + 7) * 9 + 1) = 2 ^ (k + 5) * 27 + 1 := by
    apply syracuseStep_two_pow_mul_26d 2 _ (by omega)
      (two_pow_odd_add_const_26d (k + 5) 27 1 (by omega) (by decide))
    have hp : 2 ^ (k + 7) = 4 * 2 ^ (k + 5) := by
      rw [show k + 7 = 2 + (k + 5) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hit3 : iterSyracuse 3 (2 ^ a + 2 ^ 1 + 1) = 2 ^ (a - 7) * 27 + 1 := by
    rw [ha7_eq, ha_eq]
    simp only [iterSyracuse, hs1, hs2, hs3]
  have hr : 1 < 2 ^ (a - 7) := by
    have hle := pow_le_pow_exp_26d (b := 2) (by decide) (by omega : 1 ≤ a - 7)
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    omega
  have hpop : popcount (2 ^ (a - 7) * 27 + 1) = 5 := by
    rw [popcount_add_mul_two_pow (a - 7) 27 1 hr,
        (by decide : popcount 27 = 4), (by decide : popcount 1 = 1)]
  exact ⟨hit3, by rw [hit3]; exact hpop⟩

private theorem pop3_b2_26d (a : Nat) (ha : 12 ≤ a) :
    iterSyracuse 3 (2 ^ a + 2 ^ 2 + 1) = 2 ^ (a - 8) * 27 + 1 ∧
    popcount (iterSyracuse 3 (2 ^ a + 2 ^ 2 + 1)) = 5 := by
  let k := a - 12
  have ha_eq : a = k + 12 := by dsimp [k]; omega
  have ha8_eq : a - 8 = k + 4 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 12) + 2 ^ 2 + 1) = 2 ^ (k + 8) * 3 + 1 := by
    apply syracuseStep_two_pow_mul_26d 4 _ (by omega)
      (two_pow_odd_add_const_26d (k + 8) 3 1 (by omega) (by decide))
    have hp : 2 ^ (k + 12) = 16 * 2 ^ (k + 8) := by
      rw [show k + 12 = 4 + (k + 8) by omega, Nat.pow_add]
    have h24 : (2 : Nat) ^ 4 = 16 := rfl
    rw [hp, h24]; omega
  have hs2 : syracuseStep (2 ^ (k + 8) * 3 + 1) = 2 ^ (k + 6) * 9 + 1 := by
    apply syracuseStep_two_pow_mul_26d 2 _ (by omega)
      (two_pow_odd_add_const_26d (k + 6) 9 1 (by omega) (by decide))
    have hp : 2 ^ (k + 8) = 4 * 2 ^ (k + 6) := by
      rw [show k + 8 = 2 + (k + 6) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hs3 : syracuseStep (2 ^ (k + 6) * 9 + 1) = 2 ^ (k + 4) * 27 + 1 := by
    apply syracuseStep_two_pow_mul_26d 2 _ (by omega)
      (two_pow_odd_add_const_26d (k + 4) 27 1 (by omega) (by decide))
    have hp : 2 ^ (k + 6) = 4 * 2 ^ (k + 4) := by
      rw [show k + 6 = 2 + (k + 4) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hit3 : iterSyracuse 3 (2 ^ a + 2 ^ 2 + 1) = 2 ^ (a - 8) * 27 + 1 := by
    rw [ha8_eq, ha_eq]
    simp only [iterSyracuse, hs1, hs2, hs3]
  have hr : 1 < 2 ^ (a - 8) := by
    have hle := pow_le_pow_exp_26d (b := 2) (by decide) (by omega : 1 ≤ a - 8)
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    omega
  have hpop : popcount (2 ^ (a - 8) * 27 + 1) = 5 := by
    rw [popcount_add_mul_two_pow (a - 8) 27 1 hr,
        (by decide : popcount 27 = 4), (by decide : popcount 1 = 1)]
  exact ⟨hit3, by rw [hit3]; exact hpop⟩

private theorem pop3_b3_26d (a : Nat) (ha : 12 ≤ a) :
    iterSyracuse 3 (2 ^ a + 2 ^ 3 + 1) = 2 ^ (a - 4) * 27 + 17 ∧
    popcount (iterSyracuse 3 (2 ^ a + 2 ^ 3 + 1)) = 6 := by
  let k := a - 12
  have ha_eq : a = k + 12 := by dsimp [k]; omega
  have ha4_eq : a - 4 = k + 8 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 12) + 2 ^ 3 + 1) = 2 ^ (k + 10) * 3 + 7 := by
    apply syracuseStep_two_pow_mul_26d 2 _ (by omega)
      (two_pow_odd_add_const_26d (k + 10) 3 7 (by omega) (by decide))
    have hp : 2 ^ (k + 12) = 4 * 2 ^ (k + 10) := by
      rw [show k + 12 = 2 + (k + 10) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hs2 : syracuseStep (2 ^ (k + 10) * 3 + 7) = 2 ^ (k + 9) * 9 + 11 := by
    apply syracuseStep_two_pow_mul_26d 1 _ (by omega)
      (two_pow_odd_add_const_26d (k + 9) 9 11 (by omega) (by decide))
    have hp : 2 ^ (k + 10) = 2 * 2 ^ (k + 9) := by
      rw [show k + 10 = 1 + (k + 9) by omega, Nat.pow_add]
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    rw [hp, h21]; omega
  have hs3 : syracuseStep (2 ^ (k + 9) * 9 + 11) = 2 ^ (k + 8) * 27 + 17 := by
    apply syracuseStep_two_pow_mul_26d 1 _ (by omega)
      (two_pow_odd_add_const_26d (k + 8) 27 17 (by omega) (by decide))
    have hp : 2 ^ (k + 9) = 2 * 2 ^ (k + 8) := by
      rw [show k + 9 = 1 + (k + 8) by omega, Nat.pow_add]
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    rw [hp, h21]; omega
  have hit3 : iterSyracuse 3 (2 ^ a + 2 ^ 3 + 1) = 2 ^ (a - 4) * 27 + 17 := by
    rw [ha4_eq, ha_eq]
    simp only [iterSyracuse, hs1, hs2, hs3]
  have hr : 17 < 2 ^ (a - 4) := by
    have hle := pow_le_pow_exp_26d (b := 2) (by decide) (by omega : 8 ≤ a - 4)
    have h28 : (2 : Nat) ^ 8 = 256 := rfl
    omega
  have hpop : popcount (2 ^ (a - 4) * 27 + 17) = 6 := by
    rw [popcount_add_mul_two_pow (a - 4) 27 17 hr,
        (by decide : popcount 27 = 4), (by decide : popcount 17 = 2)]
  exact ⟨hit3, by rw [hit3]; exact hpop⟩

private theorem pop3_b4_26d (a : Nat) (ha : 12 ≤ a) :
    iterSyracuse 3 (2 ^ a + 2 ^ 4 + 1) = 2 ^ (a - 9) * 27 + 1 ∧
    popcount (iterSyracuse 3 (2 ^ a + 2 ^ 4 + 1)) = 5 := by
  let k := a - 12
  have ha_eq : a = k + 12 := by dsimp [k]; omega
  have ha9_eq : a - 9 = k + 3 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 12) + 2 ^ 4 + 1) = 2 ^ (k + 10) * 3 + 13 := by
    apply syracuseStep_two_pow_mul_26d 2 _ (by omega)
      (two_pow_odd_add_const_26d (k + 10) 3 13 (by omega) (by decide))
    have hp : 2 ^ (k + 12) = 4 * 2 ^ (k + 10) := by
      rw [show k + 12 = 2 + (k + 10) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hs2 : syracuseStep (2 ^ (k + 10) * 3 + 13) = 2 ^ (k + 7) * 9 + 5 := by
    apply syracuseStep_two_pow_mul_26d 3 _ (by omega)
      (two_pow_odd_add_const_26d (k + 7) 9 5 (by omega) (by decide))
    have hp : 2 ^ (k + 10) = 8 * 2 ^ (k + 7) := by
      rw [show k + 10 = 3 + (k + 7) by omega, Nat.pow_add]
    have h23 : (2 : Nat) ^ 3 = 8 := rfl
    rw [hp, h23]; omega
  have hs3 : syracuseStep (2 ^ (k + 7) * 9 + 5) = 2 ^ (k + 3) * 27 + 1 := by
    apply syracuseStep_two_pow_mul_26d 4 _ (by omega)
      (two_pow_odd_add_const_26d (k + 3) 27 1 (by omega) (by decide))
    have hp : 2 ^ (k + 7) = 16 * 2 ^ (k + 3) := by
      rw [show k + 7 = 4 + (k + 3) by omega, Nat.pow_add]
    have h24 : (2 : Nat) ^ 4 = 16 := rfl
    rw [hp, h24]; omega
  have hit3 : iterSyracuse 3 (2 ^ a + 2 ^ 4 + 1) = 2 ^ (a - 9) * 27 + 1 := by
    rw [ha9_eq, ha_eq]
    simp only [iterSyracuse, hs1, hs2, hs3]
  have hr : 1 < 2 ^ (a - 9) := by
    have hle := pow_le_pow_exp_26d (b := 2) (by decide) (by omega : 3 ≤ a - 9)
    have h23 : (2 : Nat) ^ 3 = 8 := rfl
    omega
  have hpop : popcount (2 ^ (a - 9) * 27 + 1) = 5 := by
    rw [popcount_add_mul_two_pow (a - 9) 27 1 hr,
        (by decide : popcount 27 = 4), (by decide : popcount 1 = 1)]
  exact ⟨hit3, by rw [hit3]; exact hpop⟩

private theorem pop3_b5_26d (a : Nat) (ha : 12 ≤ a) :
    iterSyracuse 3 (2 ^ a + 2 ^ 5 + 1) = 2 ^ (a - 5) * 27 + 29 ∧
    popcount (iterSyracuse 3 (2 ^ a + 2 ^ 5 + 1)) = 8 := by
  let k := a - 12
  have ha_eq : a = k + 12 := by dsimp [k]; omega
  have ha5_eq : a - 5 = k + 7 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 12) + 2 ^ 5 + 1) = 2 ^ (k + 10) * 3 + 25 := by
    apply syracuseStep_two_pow_mul_26d 2 _ (by omega)
      (two_pow_odd_add_const_26d (k + 10) 3 25 (by omega) (by decide))
    have hp : 2 ^ (k + 12) = 4 * 2 ^ (k + 10) := by
      rw [show k + 12 = 2 + (k + 10) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hs2 : syracuseStep (2 ^ (k + 10) * 3 + 25) = 2 ^ (k + 8) * 9 + 19 := by
    apply syracuseStep_two_pow_mul_26d 2 _ (by omega)
      (two_pow_odd_add_const_26d (k + 8) 9 19 (by omega) (by decide))
    have hp : 2 ^ (k + 10) = 4 * 2 ^ (k + 8) := by
      rw [show k + 10 = 2 + (k + 8) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hs3 : syracuseStep (2 ^ (k + 8) * 9 + 19) = 2 ^ (k + 7) * 27 + 29 := by
    apply syracuseStep_two_pow_mul_26d 1 _ (by omega)
      (two_pow_odd_add_const_26d (k + 7) 27 29 (by omega) (by decide))
    have hp : 2 ^ (k + 8) = 2 * 2 ^ (k + 7) := by
      rw [show k + 8 = 1 + (k + 7) by omega, Nat.pow_add]
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    rw [hp, h21]; omega
  have hit3 : iterSyracuse 3 (2 ^ a + 2 ^ 5 + 1) = 2 ^ (a - 5) * 27 + 29 := by
    rw [ha5_eq, ha_eq]
    simp only [iterSyracuse, hs1, hs2, hs3]
  have hr : 29 < 2 ^ (a - 5) := by
    have hle := pow_le_pow_exp_26d (b := 2) (by decide) (by omega : 7 ≤ a - 5)
    have h27 : (2 : Nat) ^ 7 = 128 := rfl
    omega
  have hpop : popcount (2 ^ (a - 5) * 27 + 29) = 8 := by
    rw [popcount_add_mul_two_pow (a - 5) 27 29 hr,
        (by decide : popcount 27 = 4), (by decide : popcount 29 = 4)]
  exact ⟨hit3, by rw [hit3]; exact hpop⟩

private theorem pop3_b6_26d (a : Nat) (ha : 12 ≤ a) :
    iterSyracuse 3 (2 ^ a + 2 ^ 6 + 1) = 2 ^ (a - 8) * 27 + 7 ∧
    popcount (iterSyracuse 3 (2 ^ a + 2 ^ 6 + 1)) = 7 := by
  let k := a - 12
  have ha_eq : a = k + 12 := by dsimp [k]; omega
  have ha8_eq : a - 8 = k + 4 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 12) + 2 ^ 6 + 1) = 2 ^ (k + 10) * 3 + 49 := by
    apply syracuseStep_two_pow_mul_26d 2 _ (by omega)
      (two_pow_odd_add_const_26d (k + 10) 3 49 (by omega) (by decide))
    have hp : 2 ^ (k + 12) = 4 * 2 ^ (k + 10) := by
      rw [show k + 12 = 2 + (k + 10) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hs2 : syracuseStep (2 ^ (k + 10) * 3 + 49) = 2 ^ (k + 8) * 9 + 37 := by
    apply syracuseStep_two_pow_mul_26d 2 _ (by omega)
      (two_pow_odd_add_const_26d (k + 8) 9 37 (by omega) (by decide))
    have hp : 2 ^ (k + 10) = 4 * 2 ^ (k + 8) := by
      rw [show k + 10 = 2 + (k + 8) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hs3 : syracuseStep (2 ^ (k + 8) * 9 + 37) = 2 ^ (k + 4) * 27 + 7 := by
    apply syracuseStep_two_pow_mul_26d 4 _ (by omega)
      (two_pow_odd_add_const_26d (k + 4) 27 7 (by omega) (by decide))
    have hp : 2 ^ (k + 8) = 16 * 2 ^ (k + 4) := by
      rw [show k + 8 = 4 + (k + 4) by omega, Nat.pow_add]
    have h24 : (2 : Nat) ^ 4 = 16 := rfl
    rw [hp, h24]; omega
  have hit3 : iterSyracuse 3 (2 ^ a + 2 ^ 6 + 1) = 2 ^ (a - 8) * 27 + 7 := by
    rw [ha8_eq, ha_eq]
    simp only [iterSyracuse, hs1, hs2, hs3]
  have hr : 7 < 2 ^ (a - 8) := by
    have hle := pow_le_pow_exp_26d (b := 2) (by decide) (by omega : 4 ≤ a - 8)
    have h24 : (2 : Nat) ^ 4 = 16 := rfl
    omega
  have hpop : popcount (2 ^ (a - 8) * 27 + 7) = 7 := by
    rw [popcount_add_mul_two_pow (a - 8) 27 7 hr,
        (by decide : popcount 27 = 4), (by decide : popcount 7 = 3)]
  exact ⟨hit3, by rw [hit3]; exact hpop⟩

/-! ### High-Bit Adjacency Regimes `a - b = 1..4` (`12 ≤ a`, `7 ≤ b`) -/

private theorem pop3_gap1_26d (a b : Nat) (ha : 12 ≤ a) (hb : 7 ≤ b) (hgap : a - b = 1) :
    iterSyracuse 3 (2 ^ a + 2 ^ b + 1) = 2 ^ (a - 7) * 81 + 1 ∧
    popcount (iterSyracuse 3 (2 ^ a + 2 ^ b + 1)) = 4 := by
  let k := b - 7
  have hb_eq : b = k + 7 := by dsimp [k]; omega
  have ha_eq : a = k + 8 := by dsimp [k]; omega
  have ha7_eq : a - 7 = k + 1 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 8) + 2 ^ (k + 7) + 1) = 2 ^ (k + 5) * 9 + 1 := by
    apply syracuseStep_two_pow_mul_26d 2 _ (by omega)
      (two_pow_odd_add_const_26d (k + 5) 9 1 (by omega) (by decide))
    have hp1 : 2 ^ (k + 8) = 8 * 2 ^ (k + 5) := by
      rw [show k + 8 = 3 + (k + 5) by omega, Nat.pow_add]
    have hp2 : 2 ^ (k + 7) = 4 * 2 ^ (k + 5) := by
      rw [show k + 7 = 2 + (k + 5) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp1, hp2, h22]; omega
  have hs2 : syracuseStep (2 ^ (k + 5) * 9 + 1) = 2 ^ (k + 3) * 27 + 1 := by
    apply syracuseStep_two_pow_mul_26d 2 _ (by omega)
      (two_pow_odd_add_const_26d (k + 3) 27 1 (by omega) (by decide))
    have hp : 2 ^ (k + 5) = 4 * 2 ^ (k + 3) := by
      rw [show k + 5 = 2 + (k + 3) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hs3 : syracuseStep (2 ^ (k + 3) * 27 + 1) = 2 ^ (k + 1) * 81 + 1 := by
    apply syracuseStep_two_pow_mul_26d 2 _ (by omega)
      (two_pow_odd_add_const_26d (k + 1) 81 1 (by omega) (by decide))
    have hp : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by
      rw [show k + 3 = 2 + (k + 1) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hit3 : iterSyracuse 3 (2 ^ a + 2 ^ b + 1) = 2 ^ (a - 7) * 81 + 1 := by
    rw [ha7_eq, ha_eq, hb_eq]
    simp only [iterSyracuse, hs1, hs2, hs3]
  have hr : 1 < 2 ^ (a - 7) := by
    have hle := pow_le_pow_exp_26d (b := 2) (by decide) (by omega : 1 ≤ a - 7)
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    omega
  have hpop : popcount (2 ^ (a - 7) * 81 + 1) = 4 := by
    rw [popcount_add_mul_two_pow (a - 7) 81 1 hr,
        (by decide : popcount 81 = 3), (by decide : popcount 1 = 1)]
  exact ⟨hit3, by rw [hit3]; exact hpop⟩

private theorem pop3_gap2_26d (a b : Nat) (ha : 12 ≤ a) (hb : 7 ≤ b) (hgap : a - b = 2) :
    iterSyracuse 3 (2 ^ a + 2 ^ b + 1) = 2 ^ (a - 8) * 135 + 1 ∧
    popcount (iterSyracuse 3 (2 ^ a + 2 ^ b + 1)) = 5 := by
  let k := b - 7
  have hb_eq : b = k + 7 := by dsimp [k]; omega
  have ha_eq : a = k + 9 := by dsimp [k]; omega
  have ha8_eq : a - 8 = k + 1 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 9) + 2 ^ (k + 7) + 1) = 2 ^ (k + 5) * 15 + 1 := by
    apply syracuseStep_two_pow_mul_26d 2 _ (by omega)
      (two_pow_odd_add_const_26d (k + 5) 15 1 (by omega) (by decide))
    have hp1 : 2 ^ (k + 9) = 16 * 2 ^ (k + 5) := by
      rw [show k + 9 = 4 + (k + 5) by omega, Nat.pow_add]
    have hp2 : 2 ^ (k + 7) = 4 * 2 ^ (k + 5) := by
      rw [show k + 7 = 2 + (k + 5) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp1, hp2, h22]; omega
  have hs2 : syracuseStep (2 ^ (k + 5) * 15 + 1) = 2 ^ (k + 3) * 45 + 1 := by
    apply syracuseStep_two_pow_mul_26d 2 _ (by omega)
      (two_pow_odd_add_const_26d (k + 3) 45 1 (by omega) (by decide))
    have hp : 2 ^ (k + 5) = 4 * 2 ^ (k + 3) := by
      rw [show k + 5 = 2 + (k + 3) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hs3 : syracuseStep (2 ^ (k + 3) * 45 + 1) = 2 ^ (k + 1) * 135 + 1 := by
    apply syracuseStep_two_pow_mul_26d 2 _ (by omega)
      (two_pow_odd_add_const_26d (k + 1) 135 1 (by omega) (by decide))
    have hp : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by
      rw [show k + 3 = 2 + (k + 1) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hit3 : iterSyracuse 3 (2 ^ a + 2 ^ b + 1) = 2 ^ (a - 8) * 135 + 1 := by
    rw [ha8_eq, ha_eq, hb_eq]
    simp only [iterSyracuse, hs1, hs2, hs3]
  have hr : 1 < 2 ^ (a - 8) := by
    have hle := pow_le_pow_exp_26d (b := 2) (by decide) (by omega : 1 ≤ a - 8)
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    omega
  have hpop : popcount (2 ^ (a - 8) * 135 + 1) = 5 := by
    rw [popcount_add_mul_two_pow (a - 8) 135 1 hr,
        (by decide : popcount 135 = 4), (by decide : popcount 1 = 1)]
  exact ⟨hit3, by rw [hit3]; exact hpop⟩

private theorem pop3_gap3_26d (a b : Nat) (ha : 12 ≤ a) (hb : 7 ≤ b) (hgap : a - b = 3) :
    iterSyracuse 3 (2 ^ a + 2 ^ b + 1) = 2 ^ (a - 9) * 243 + 1 ∧
    popcount (iterSyracuse 3 (2 ^ a + 2 ^ b + 1)) = 7 := by
  let k := b - 7
  have hb_eq : b = k + 7 := by dsimp [k]; omega
  have ha_eq : a = k + 10 := by dsimp [k]; omega
  have ha9_eq : a - 9 = k + 1 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 10) + 2 ^ (k + 7) + 1) = 2 ^ (k + 5) * 27 + 1 := by
    apply syracuseStep_two_pow_mul_26d 2 _ (by omega)
      (two_pow_odd_add_const_26d (k + 5) 27 1 (by omega) (by decide))
    have hp1 : 2 ^ (k + 10) = 32 * 2 ^ (k + 5) := by
      rw [show k + 10 = 5 + (k + 5) by omega, Nat.pow_add]
    have hp2 : 2 ^ (k + 7) = 4 * 2 ^ (k + 5) := by
      rw [show k + 7 = 2 + (k + 5) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp1, hp2, h22]; omega
  have hs2 : syracuseStep (2 ^ (k + 5) * 27 + 1) = 2 ^ (k + 3) * 81 + 1 := by
    apply syracuseStep_two_pow_mul_26d 2 _ (by omega)
      (two_pow_odd_add_const_26d (k + 3) 81 1 (by omega) (by decide))
    have hp : 2 ^ (k + 5) = 4 * 2 ^ (k + 3) := by
      rw [show k + 5 = 2 + (k + 3) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hs3 : syracuseStep (2 ^ (k + 3) * 81 + 1) = 2 ^ (k + 1) * 243 + 1 := by
    apply syracuseStep_two_pow_mul_26d 2 _ (by omega)
      (two_pow_odd_add_const_26d (k + 1) 243 1 (by omega) (by decide))
    have hp : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by
      rw [show k + 3 = 2 + (k + 1) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hit3 : iterSyracuse 3 (2 ^ a + 2 ^ b + 1) = 2 ^ (a - 9) * 243 + 1 := by
    rw [ha9_eq, ha_eq, hb_eq]
    simp only [iterSyracuse, hs1, hs2, hs3]
  have hr : 1 < 2 ^ (a - 9) := by
    have hle := pow_le_pow_exp_26d (b := 2) (by decide) (by omega : 1 ≤ a - 9)
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    omega
  have hpop : popcount (2 ^ (a - 9) * 243 + 1) = 7 := by
    rw [popcount_add_mul_two_pow (a - 9) 243 1 hr,
        (by decide : popcount 243 = 6), (by decide : popcount 1 = 1)]
  exact ⟨hit3, by rw [hit3]; exact hpop⟩

private theorem pop3_gap4_26d (a b : Nat) (ha : 12 ≤ a) (hb : 7 ≤ b) (hgap : a - b = 4) :
    iterSyracuse 3 (2 ^ a + 2 ^ b + 1) = 2 ^ (a - 10) * 459 + 1 ∧
    popcount (iterSyracuse 3 (2 ^ a + 2 ^ b + 1)) = 7 := by
  let k := b - 7
  have hb_eq : b = k + 7 := by dsimp [k]; omega
  have ha_eq : a = k + 11 := by dsimp [k]; omega
  have ha10_eq : a - 10 = k + 1 := by dsimp [k]; omega
  have hs1 : syracuseStep (2 ^ (k + 11) + 2 ^ (k + 7) + 1) = 2 ^ (k + 5) * 51 + 1 := by
    apply syracuseStep_two_pow_mul_26d 2 _ (by omega)
      (two_pow_odd_add_const_26d (k + 5) 51 1 (by omega) (by decide))
    have hp1 : 2 ^ (k + 11) = 64 * 2 ^ (k + 5) := by
      rw [show k + 11 = 6 + (k + 5) by omega, Nat.pow_add]
    have hp2 : 2 ^ (k + 7) = 4 * 2 ^ (k + 5) := by
      rw [show k + 7 = 2 + (k + 5) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp1, hp2, h22]; omega
  have hs2 : syracuseStep (2 ^ (k + 5) * 51 + 1) = 2 ^ (k + 3) * 153 + 1 := by
    apply syracuseStep_two_pow_mul_26d 2 _ (by omega)
      (two_pow_odd_add_const_26d (k + 3) 153 1 (by omega) (by decide))
    have hp : 2 ^ (k + 5) = 4 * 2 ^ (k + 3) := by
      rw [show k + 5 = 2 + (k + 3) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hs3 : syracuseStep (2 ^ (k + 3) * 153 + 1) = 2 ^ (k + 1) * 459 + 1 := by
    apply syracuseStep_two_pow_mul_26d 2 _ (by omega)
      (two_pow_odd_add_const_26d (k + 1) 459 1 (by omega) (by decide))
    have hp : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by
      rw [show k + 3 = 2 + (k + 1) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hp, h22]; omega
  have hit3 : iterSyracuse 3 (2 ^ a + 2 ^ b + 1) = 2 ^ (a - 10) * 459 + 1 := by
    rw [ha10_eq, ha_eq, hb_eq]
    simp only [iterSyracuse, hs1, hs2, hs3]
  have hr : 1 < 2 ^ (a - 10) := by
    have hle := pow_le_pow_exp_26d (b := 2) (by decide) (by omega : 1 ≤ a - 10)
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    omega
  have hpop : popcount (2 ^ (a - 10) * 459 + 1) = 7 := by
    rw [popcount_add_mul_two_pow (a - 10) 459 1 hr,
        (by decide : popcount 459 = 6), (by decide : popcount 1 = 1)]
  exact ⟨hit3, by rw [hit3]; exact hpop⟩

/-! ### Generic Separated `popcount = 3` (`7 ≤ b`, `5 ≤ a - b`): Exact Jump to `popcount = 9` -/

/-- Well-Separated `popcount = 3` 3-Step Jump (`7 ≤ b`, `5 ≤ a - b`):
    `iterSyracuse 3 (2^a + 2^b + 1) = 2^(a - 6) * 27 + 2^(b - 6) * 27 + 1` and its Hamming weight
    jumps strictly from `3` to **`9`**. -/
theorem iterSyracuse_three_popcount_three_generic (a b : Nat) (hb : 7 ≤ b) (hgap : 5 ≤ a - b) :
    iterSyracuse 3 (2 ^ a + 2 ^ b + 1) = 2 ^ (a - 6) * 27 + 2 ^ (b - 6) * 27 + 1 ∧
    popcount (iterSyracuse 3 (2 ^ a + 2 ^ b + 1)) = 9 := by
  let k := b - 7
  let d := a - b - 5
  have hb_eq : b = k + 7 := by dsimp [k]; omega
  have ha_eq : a = k + d + 12 := by dsimp [k, d]; omega
  have hb6_eq : b - 6 = k + 1 := by dsimp [k]; omega
  have ha6_eq : a - 6 = k + d + 6 := by dsimp [k, d]; omega
  have hodd_sum : ∀ e c1 f c2, 1 ≤ e → 1 ≤ f →
      (2 ^ e * c1 + 2 ^ f * c2 + 1) % 2 = 1 := by
    intro e c1 f c2 he hf
    have he1 : e = (e - 1) + 1 := by omega
    have hf1 : f = (f - 1) + 1 := by omega
    rw [he1, hf1, Nat.pow_succ, Nat.pow_succ,
        Nat.mul_comm (2 ^ (e - 1)) 2, Nat.mul_comm (2 ^ (f - 1)) 2,
        Nat.mul_assoc, Nat.mul_assoc]
    omega
  have hs1 : syracuseStep (2 ^ (k + d + 12) + 2 ^ (k + 7) + 1) =
      2 ^ (k + d + 10) * 3 + 2 ^ (k + 5) * 3 + 1 := by
    apply syracuseStep_two_pow_mul_26d 2 _ (by omega)
      (hodd_sum (k + d + 10) 3 (k + 5) 3 (by omega) (by omega))
    have hpa : 2 ^ (k + d + 12) = 4 * 2 ^ (k + d + 10) := by
      rw [show k + d + 12 = 2 + (k + d + 10) by omega, Nat.pow_add]
    have hpb : 2 ^ (k + 7) = 4 * 2 ^ (k + 5) := by
      rw [show k + 7 = 2 + (k + 5) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hpa, hpb, h22]; omega
  have hs2 : syracuseStep (2 ^ (k + d + 10) * 3 + 2 ^ (k + 5) * 3 + 1) =
      2 ^ (k + d + 8) * 9 + 2 ^ (k + 3) * 9 + 1 := by
    apply syracuseStep_two_pow_mul_26d 2 _ (by omega)
      (hodd_sum (k + d + 8) 9 (k + 3) 9 (by omega) (by omega))
    have hpa : 2 ^ (k + d + 10) = 4 * 2 ^ (k + d + 8) := by
      rw [show k + d + 10 = 2 + (k + d + 8) by omega, Nat.pow_add]
    have hpb : 2 ^ (k + 5) = 4 * 2 ^ (k + 3) := by
      rw [show k + 5 = 2 + (k + 3) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hpa, hpb, h22]; omega
  have hs3 : syracuseStep (2 ^ (k + d + 8) * 9 + 2 ^ (k + 3) * 9 + 1) =
      2 ^ (k + d + 6) * 27 + 2 ^ (k + 1) * 27 + 1 := by
    apply syracuseStep_two_pow_mul_26d 2 _ (by omega)
      (hodd_sum (k + d + 6) 27 (k + 1) 27 (by omega) (by omega))
    have hpa : 2 ^ (k + d + 8) = 4 * 2 ^ (k + d + 6) := by
      rw [show k + d + 8 = 2 + (k + d + 6) by omega, Nat.pow_add]
    have hpb : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by
      rw [show k + 3 = 2 + (k + 1) by omega, Nat.pow_add]
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    rw [hpa, hpb, h22]; omega
  have hit3 : iterSyracuse 3 (2 ^ a + 2 ^ b + 1) = 2 ^ (a - 6) * 27 + 2 ^ (b - 6) * 27 + 1 := by
    rw [ha6_eq, hb6_eq, ha_eq, hb_eq]
    simp only [iterSyracuse, hs1, hs2, hs3]
  have hb6_ge2 : 2 ≤ 2 ^ (b - 6) := by
    have hle := pow_le_pow_exp_26d (b := 2) (by decide) (by omega : 1 ≤ b - 6)
    have h21 : (2 : Nat) ^ 1 = 2 := rfl
    omega
  have hr_low : 1 < 2 ^ (b - 6) := by omega
  have hpop_low : popcount (2 ^ (b - 6) * 27 + 1) = 5 := by
    rw [popcount_add_mul_two_pow (b - 6) 27 1 hr_low,
        (by decide : popcount 27 = 4), (by decide : popcount 1 = 1)]
  have hblk_lt : 2 ^ (b - 6) * 27 + 1 < 2 ^ (a - 6) := by
    have hpow_le : 2 ^ (b - 6) * 32 ≤ 2 ^ (a - 6) := by
      have h25 : (2 : Nat) ^ 5 = 32 := rfl
      rw [← h25, ← Nat.pow_add]
      exact pow_le_pow_exp_26d (b := 2) (by decide) (by omega : b - 6 + 5 ≤ a - 6)
    omega
  have hpop : popcount (2 ^ (a - 6) * 27 + 2 ^ (b - 6) * 27 + 1) = 9 := by
    have hassoc : 2 ^ (a - 6) * 27 + 2 ^ (b - 6) * 27 + 1 =
        2 ^ (a - 6) * 27 + (2 ^ (b - 6) * 27 + 1) := Nat.add_assoc _ _ 1
    rw [hassoc, popcount_add_mul_two_pow (a - 6) 27 (2 ^ (b - 6) * 27 + 1) hblk_lt,
        hpop_low, (by decide : popcount 27 = 4)]
  exact ⟨hit3, by rw [hit3]; exact hpop⟩

/-- Complete 11-Regime Symbolic Classification for `2^a + 2^b + 1` (`12 ≤ a`, `1 ≤ b < a`):
    every odd `popcount = 3` integer ≥ `4097` lands strictly inside **`[4, 9]`** after `3`
    Syracuse steps (`iterSyracuse 3`). -/
theorem iterSyracuse_three_popcount_three_bounds (a b : Nat) (ha : 12 ≤ a)
    (hb : 1 ≤ b) (hba : b < a) :
    4 ≤ popcount (iterSyracuse 3 (2 ^ a + 2 ^ b + 1)) ∧
    popcount (iterSyracuse 3 (2 ^ a + 2 ^ b + 1)) ≤ 9 := by
  by_cases hb1 : b = 1
  · subst hb1; have h := (pop3_b1_26d a ha).2; omega
  · by_cases hb2 : b = 2
    · subst hb2; have h := (pop3_b2_26d a ha).2; omega
    · by_cases hb3 : b = 3
      · subst hb3; have h := (pop3_b3_26d a ha).2; omega
      · by_cases hb4 : b = 4
        · subst hb4; have h := (pop3_b4_26d a ha).2; omega
        · by_cases hb5 : b = 5
          · subst hb5; have h := (pop3_b5_26d a ha).2; omega
          · by_cases hb6 : b = 6
            · subst hb6; have h := (pop3_b6_26d a ha).2; omega
            · have hb7 : 7 ≤ b := by omega
              by_cases hg1 : a - b = 1
              · have h := (pop3_gap1_26d a b ha hb7 hg1).2; omega
              · by_cases hg2 : a - b = 2
                · have h := (pop3_gap2_26d a b ha hb7 hg2).2; omega
                · by_cases hg3 : a - b = 3
                  · have h := (pop3_gap3_26d a b ha hb7 hg3).2; omega
                  · by_cases hg4 : a - b = 4
                    · have h := (pop3_gap4_26d a b ha hb7 hg4).2; omega
                    · have hg5 : 5 ≤ a - b := by omega
                      have h := (iterSyracuse_three_popcount_three_generic a b hb7 hg5).2
                      omega

/-- Universal 3-Step Syracuse Popcount Bracket for Odd `popcount = 3` Integers `y ≥ 4097`:
    `4 ≤ popcount (iterSyracuse 3 y) ≤ 9`. -/
theorem odd_popcount_three_three_step_bounds (y : Nat) (hy : 4097 ≤ y)
    (hodd : y % 2 = 1) (hpop : popcount y = 3) :
    4 ≤ popcount (iterSyracuse 3 y) ∧ popcount (iterSyracuse 3 y) ≤ 9 := by
  obtain ⟨a, b, hb1, hba, hy_eq⟩ := popcount_eq_three_odd y hodd hpop
  have ha12 : 12 ≤ a := by
    rcases Nat.lt_or_ge a 12 with hlt | hge
    · exfalso
      have ha_pow : 2 ^ a ≤ 2048 := by
        have := pow_le_pow_exp_26d (b := 2) (by decide) (by omega : a ≤ 11)
        have h211 : (2 : Nat) ^ 11 = 2048 := rfl
        omega
      have hb_pow : 2 ^ b ≤ 1024 := by
        have := pow_le_pow_exp_26d (b := 2) (by decide) (by omega : b ≤ 10)
        have h210 : (2 : Nat) ^ 10 = 1024 := rfl
        omega
      omega
    · exact hge
  rw [hy_eq]
  exact iterSyracuse_three_popcount_three_bounds a b ha12 hb1 hba

end CollatzLean
