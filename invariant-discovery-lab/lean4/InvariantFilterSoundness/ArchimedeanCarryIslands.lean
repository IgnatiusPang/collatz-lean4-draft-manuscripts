/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import InvariantFilterSoundness.SyracuseCarryConservation
import InvariantFilterSoundness.MultistepCarryRigidity

/-!
# Wave-4 Archimedean–Carry–Zero-Bit Bridge (`ArchimedeanCarryIslands`)

Synthesises the cross-ledger meta-pattern discovered across `25,057` certified refutations
and all existing formalised suites: previous failed ansatzes lived inside isolated coordinate
systems (`1`-bits/carries alone, local `(2, 3)`-adic quotients alone, or unbounded magnitude),
without linking **binary bit-length** `L₂(n)`, **internal zero-bits** `z₂(n) = L₂(n) - s₂(n)`,
and **top-MSB carry overflow** `τ(n) = L₂(3n + 1) - L₂(n) ∈ {1, 2}` to Syracuse binary carries.

Formalises `10` universal (`∀`) bridge theorems with zero `sorryAx` and zero `Lean.ofReduceBool`:
1. `popcount2_le_bitLength2` and **Universal Kummer Carry–BitLength Duality**
   (`popcount2_add_le_bitLength2_add_popcount2`).
2. **Exact Archimedean Carry Ceiling (`syracuse_archimedean_carry_ceiling`):**
   `carries₂(2n, n + 1) + v₂(n + 1) + 1 ≤ L₂(3n + 1)` for every odd `n`.
3. **Exact Bit-Length Step & Dyadic `2/3`-Shell Law (`syracuse_bitLength2_step_and_dyadic_shell`):**
   `L₂(T_odd(n)) + v₂(3n + 1) = L₂(n) + τ(n)` with `τ(n) ∈ {1, 2}` and
   `τ(n) = 2 ↔ 2 ^ (L₂(n) + 1) ≤ 3n + 1`.
4. **Zero-Bit Conservation & Doubling (`syracuse_zeroBits2_step_conservation_and_doubling`)** and
   **Dual Halving Pinch (`syracuse_halving_dual_pinch`):**
   `v₂(3n + 1) ≤ 2 * s₂(n)` and `v₂(3n + 1) ≤ 2 * z₂(n) + 2`.
5. **Exact `00`-Barrier Carry-Island Splitting (`popcount2_shift_add_of_lt_two_pow`,
   `double_zero_barrier_splits_syracuse_carries`):**
   every binary `00` gap splits `carries₂(2n, n + 1)` additively across independent carry islands.
6. **Non-Trivial Mersenne Escape (`two_step_zeroBits2_pos_of_ge_three`)** and **Global Cycle
   Synthesis (`syracuse_nontrivial_cycle_archimedean_carry_synthesis`)**:
   simultaneous cycle laws `∑ v₂ = ∑ τ`, `m ≤ 2 ∑ z₂`, `13 * m ≤ 6 ∑ L₂`, and
   `5 * m + 3 ∑ (v₂(orb t + 1) + 1) ≤ 3 ∑ L₂(3 * orb t + 1)`.
-/

namespace InvariantFilterSoundness

open scoped BigOperators

/-- Binary bit-length `L₂(n)` (`0` for `0`, `⌊log₂ n⌋ + 1` for `n > 0`). -/
def bitLength2 (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else 1 + bitLength2 (n / 2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- Internal binary zero-bit count `z₂(n) = L₂(n) - s₂(n)`. -/
def zeroBits2 (n : ℕ) : ℕ :=
  bitLength2 n - popcount2 n

/-- Top-MSB overflow bit `τ(n) = L₂(3n + 1) - L₂(n)` (`∈ {1, 2}` for odd `n`). -/
def topCarry (n : ℕ) : ℕ :=
  bitLength2 (3 * n + 1) - bitLength2 n

@[simp] lemma bitLength2_zero : bitLength2 0 = 0 := by rw [bitLength2]; simp

lemma bitLength2_pos_of_ne_zero {n : ℕ} (hn : n ≠ 0) : 0 < bitLength2 n := by
  rw [bitLength2]; simp [hn]

lemma bitLength2_two_mul {k : ℕ} (hk : k ≠ 0) : bitLength2 (2 * k) = bitLength2 k + 1 := by
  rw [bitLength2]; simp [hk]; omega

lemma bitLength2_two_mul_add_one (k : ℕ) : bitLength2 (2 * k + 1) = bitLength2 k + 1 := by
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [bitLength2]
  simp only [show 2 * k + 1 ≠ 0 by omega, ↓reduceDIte, hdiv]
  omega

lemma bitLength2_bounds {n : ℕ} (hn : 0 < n) :
    2 ^ (bitLength2 n - 1) ≤ n ∧ n < 2 ^ bitLength2 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hk : 0 < k := by omega
      have hkne : k ≠ 0 := by omega
      obtain ⟨hlo, hhi⟩ := ih k (by omega) hk
      have hkp : 0 < bitLength2 k := bitLength2_pos_of_ne_zero hkne
      have hsub : (bitLength2 k - 1) + 1 = bitLength2 k := by omega
      have hpow_lo : 2 ^ (bitLength2 (2 * k) - 1) = 2 * 2 ^ (bitLength2 k - 1) := by
        rw [bitLength2_two_mul hkne, show bitLength2 k + 1 - 1 = (bitLength2 k - 1) + 1 by omega, pow_succ']
      have hpow_hi : 2 ^ bitLength2 (2 * k) = 2 * 2 ^ bitLength2 k := by
        rw [bitLength2_two_mul hkne, pow_succ']
      omega
    · rcases eq_or_ne k 0 with rfl | hkne
      · rw [bitLength2_two_mul_add_one, bitLength2_zero]
        norm_num
      · obtain ⟨hlo, hhi⟩ := ih k (by omega) (by omega)
        have hkp : 0 < bitLength2 k := bitLength2_pos_of_ne_zero hkne
        have hpow_lo : 2 ^ (bitLength2 (2 * k + 1) - 1) = 2 * 2 ^ (bitLength2 k - 1) := by
          rw [bitLength2_two_mul_add_one, show bitLength2 k + 1 - 1 = (bitLength2 k - 1) + 1 by omega, pow_succ']
        have hpow_hi : 2 ^ bitLength2 (2 * k + 1) = 2 * 2 ^ bitLength2 k := by
          rw [bitLength2_two_mul_add_one, pow_succ']
        omega

lemma bitLength2_eq_of_bounds {n L : ℕ} (hn : 0 < n) (hlo : 2 ^ (L - 1) ≤ n) (hhi : n < 2 ^ L)
    (hL : 0 < L) : bitLength2 n = L := by
  obtain ⟨blo, bhi⟩ := bitLength2_bounds hn
  have hbp : 0 < bitLength2 n := bitLength2_pos_of_ne_zero (by omega)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : bitLength2 n ≤ L - 1 := by omega
    have hp : 2 ^ bitLength2 n ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by decide) hle
    omega
  · have hle : L ≤ bitLength2 n - 1 := by omega
    have hp : 2 ^ L ≤ 2 ^ (bitLength2 n - 1) := Nat.pow_le_pow_right (by decide) hle
    omega

private lemma padicValNat_two_odd' (k : ℕ) : padicValNat 2 (2 * k + 1) = 0 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd (by omega)

private lemma padicValNat_two_mul' {k : ℕ} (hk : k ≠ 0) :
    padicValNat 2 (2 * k) = padicValNat 2 k + 1 := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def]
  have h2ne0 : (2 : ℕ) ≠ 0 := by decide
  have h2ne1 : (2 : ℕ) ≠ 1 := by decide
  have hmul_ne : 2 * k ≠ 0 := Nat.mul_ne_zero h2ne0 hk
  refine le_antisymm ?_ ?_
  · by_contra hgt
    have hge : multiplicity 2 k + 2 ≤ multiplicity 2 (2 * k) := by omega
    have hd : 2 ^ (multiplicity 2 k + 2) ∣ 2 * k :=
      (Nat.pow_dvd_iff_le_multiplicity h2ne1 hmul_ne).mpr hge
    rw [show multiplicity 2 k + 2 = 1 + (multiplicity 2 k + 1) by ring, pow_add, pow_one] at hd
    have hd' : 2 ^ (multiplicity 2 k + 1) ∣ k := (Nat.mul_dvd_mul_iff_left (by decide)).mp hd
    have hm := (Nat.pow_dvd_iff_le_multiplicity h2ne1 hk).mp hd'
    omega
  · have hd : 2 ^ (multiplicity 2 k + 1) ∣ 2 * k := by
      rw [add_comm, pow_add, pow_one]
      exact Nat.mul_dvd_mul_left 2 ((Nat.pow_dvd_iff_le_multiplicity h2ne1 hk).mpr le_rfl)
    exact (Nat.pow_dvd_iff_le_multiplicity h2ne1 hmul_ne).mp hd

lemma bitLength2_div_two_pow_padicValNat {m : ℕ} (hm : m ≠ 0) :
    bitLength2 (m / 2 ^ padicValNat 2 m) + padicValNat 2 m = bitLength2 m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hk : k ≠ 0 := by omega
      rw [padicValNat_two_mul' hk, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.mul_div_right _ (by decide), bitLength2_two_mul hk]
      have ihm := ih k (by omega) hk
      omega
    · rw [padicValNat_two_odd', pow_zero, Nat.div_one, add_zero]

/-- Binary Hamming weight never exceeds binary bit-length: `s₂(n) ≤ L₂(n)`. -/
theorem popcount2_le_bitLength2 (n : ℕ) : popcount2 n ≤ bitLength2 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have hk : k ≠ 0 := by omega
        rw [popcount2_two_mul, bitLength2_two_mul hk]
        have := ih k (by omega)
        omega
      · rw [popcount2_two_mul_add_one, bitLength2_two_mul_add_one]
        have := ih k (by omega)
        omega

/-- **Universal Kummer Carry–BitLength Duality (`W4-1`):**
For all `a b : ℕ`, both `0 < a + b → s₂(a) + s₂(b) + 1 ≤ L₂(a + b) + s₂(a + b)` and
`s₂(a) + s₂(b) + 2 ≤ L₂(a + b + 1) + s₂(a + b + 1)`. -/
theorem popcount2_add_le_bitLength2_add_popcount2 (a b : ℕ) :
    (0 < a + b → popcount2 a + popcount2 b + 1 ≤ bitLength2 (a + b) + popcount2 (a + b)) ∧
    (popcount2 a + popcount2 b + 2 ≤ bitLength2 (a + b + 1) + popcount2 (a + b + 1)) := by
  suffices h : ∀ s a b : ℕ, a + b ≤ s →
      (0 < a + b → popcount2 a + popcount2 b + 1 ≤ bitLength2 (a + b) + popcount2 (a + b)) ∧
      (popcount2 a + popcount2 b + 2 ≤ bitLength2 (a + b + 1) + popcount2 (a + b + 1)) from
    h (a + b) a b le_rfl
  intro s
  induction s with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    refine ⟨by intro h0; omega, ?_⟩
    rw [show (0 : ℕ) + 0 + 1 = 2 * 0 + 1 by decide, bitLength2_two_mul_add_one,
      popcount2_two_mul_add_one, bitLength2_zero, popcount2_zero]
  | succ s ih =>
    intro a b hab
    rcases Nat.even_or_odd' a with ⟨a', rfl | rfl⟩ <;> rcases Nat.even_or_odd' b with ⟨b', rfl | rfl⟩
    · obtain ⟨ih1, ih2⟩ := ih a' b' (by omega)
      refine ⟨?_, ?_⟩
      · intro hpos
        have hab' : a' + b' ≠ 0 := by omega
        rw [show 2 * a' + 2 * b' = 2 * (a' + b') by ring, popcount2_two_mul, popcount2_two_mul,
          popcount2_two_mul, bitLength2_two_mul hab']
        have := ih1 (by omega)
        omega
      · rcases eq_or_ne (a' + b') 0 with hz | hnz
        · have ha0 : a' = 0 := by omega
          have hb0 : b' = 0 := by omega
          subst ha0; subst hb0
          rw [show 2 * 0 + 2 * 0 + 1 = 2 * 0 + 1 by decide, bitLength2_two_mul_add_one,
            popcount2_two_mul_add_one, popcount2_two_mul, bitLength2_zero, popcount2_zero]
        · rw [show 2 * a' + 2 * b' + 1 = 2 * (a' + b') + 1 by ring, popcount2_two_mul,
            popcount2_two_mul, bitLength2_two_mul_add_one, popcount2_two_mul_add_one]
          have := ih1 (by omega)
          omega
    · obtain ⟨ih1, ih2⟩ := ih a' b' (by omega)
      refine ⟨?_, ?_⟩
      · intro _
        rcases eq_or_ne (a' + b') 0 with hz | hnz
        · have ha0 : a' = 0 := by omega
          have hb0 : b' = 0 := by omega
          subst ha0; subst hb0
          rw [show 2 * 0 + (2 * 0 + 1) = 2 * 0 + 1 by decide, popcount2_two_mul,
            popcount2_two_mul_add_one, bitLength2_two_mul_add_one, bitLength2_zero, popcount2_zero]
        · rw [show 2 * a' + (2 * b' + 1) = 2 * (a' + b') + 1 by ring, popcount2_two_mul,
            popcount2_two_mul_add_one, bitLength2_two_mul_add_one, popcount2_two_mul_add_one]
          have := ih1 (by omega)
          omega
      · rw [show 2 * a' + (2 * b' + 1) + 1 = 2 * (a' + b' + 1) by ring, popcount2_two_mul,
          popcount2_two_mul_add_one, bitLength2_two_mul (by omega), popcount2_two_mul]
        omega
    · obtain ⟨ih1, ih2⟩ := ih a' b' (by omega)
      refine ⟨?_, ?_⟩
      · intro _
        rcases eq_or_ne (a' + b') 0 with hz | hnz
        · have ha0 : a' = 0 := by omega
          have hb0 : b' = 0 := by omega
          subst ha0; subst hb0
          rw [show (2 * 0 + 1) + 2 * 0 = 2 * 0 + 1 by decide, popcount2_two_mul,
            popcount2_two_mul_add_one, bitLength2_two_mul_add_one, bitLength2_zero, popcount2_zero]
        · rw [show (2 * a' + 1) + 2 * b' = 2 * (a' + b') + 1 by ring, popcount2_two_mul,
            popcount2_two_mul_add_one, bitLength2_two_mul_add_one, popcount2_two_mul_add_one]
          have := ih1 (by omega)
          omega
      · rw [show (2 * a' + 1) + 2 * b' + 1 = 2 * (a' + b' + 1) by ring, popcount2_two_mul,
          popcount2_two_mul_add_one, bitLength2_two_mul (by omega), popcount2_two_mul]
        omega
    · obtain ⟨_, ih2⟩ := ih a' b' (by omega)
      refine ⟨?_, ?_⟩
      · intro _
        rw [show (2 * a' + 1) + (2 * b' + 1) = 2 * (a' + b' + 1) by ring,
          popcount2_two_mul_add_one, popcount2_two_mul_add_one,
          bitLength2_two_mul (by omega), popcount2_two_mul]
        omega
      · rw [show (2 * a' + 1) + (2 * b' + 1) + 1 = 2 * (a' + b' + 1) + 1 by ring,
          popcount2_two_mul_add_one, popcount2_two_mul_add_one,
          bitLength2_two_mul_add_one, popcount2_two_mul_add_one]
        omega

/-- **Exact Archimedean Carry Ceiling (`W4-2`):**
For every odd integer `n = 2 * k + 1`, binary carries plus trailing ones of `n` are tightly
capped by the bit-length of `3n + 1`: `carries₂(2n, n + 1) + v₂(n + 1) + 1 ≤ L₂(3n + 1)`. -/
theorem syracuse_archimedean_carry_ceiling (k : ℕ) :
    carries2 (2 * (2 * k + 1)) (2 * k + 2) + padicValNat 2 (2 * k + 2) + 1 ≤
      bitLength2 (3 * (2 * k + 1) + 1) := by
  have hdual := (popcount2_add_le_bitLength2_add_popcount2 (2 * (2 * k + 1)) (2 * k + 1)).2
  rw [popcount2_two_mul, show 2 * (2 * k + 1) + (2 * k + 1) + 1 = 3 * (2 * k + 1) + 1 by ring] at hdual
  have hcons := syracuse_hamming_carry_run_conservation k
  unfold syracuseOdd at hcons
  rw [popcount2_div_two_pow_padicValNat] at hcons
  omega

/-- **Exact Bit-Length Step & Dyadic `2/3`-Shell Law (`W4-3`):**
For every odd integer `n = 2 * k + 1`,
`L₂(T_odd(n)) + v₂(3n + 1) = L₂(n) + τ(n)` with `τ(n) ∈ {1, 2}`, and `τ(n) = 2` iff
`2 ^ (L₂(n) + 1) ≤ 3n + 1` (the upper third of the dyadic shell). -/
theorem syracuse_bitLength2_step_and_dyadic_shell (k : ℕ) :
    bitLength2 (syracuseOdd (2 * k + 1)) + padicValNat 2 (3 * (2 * k + 1) + 1) =
      bitLength2 (2 * k + 1) + topCarry (2 * k + 1) ∧
    (topCarry (2 * k + 1) = 1 ∨ topCarry (2 * k + 1) = 2) ∧
    (topCarry (2 * k + 1) = 2 ↔
      2 ^ (bitLength2 (2 * k + 1) + 1) ≤ 3 * (2 * k + 1) + 1) := by
  set n := 2 * k + 1
  have hn_pos : 0 < n := by omega
  obtain ⟨hlo, hhi⟩ := bitLength2_bounds hn_pos
  have hLn_pos : 0 < bitLength2 n := bitLength2_pos_of_ne_zero (by omega)
  have h3_pos : 0 < 3 * n + 1 := by omega
  have hstep_pow : (bitLength2 n - 1) + 1 = bitLength2 n := by omega
  have hp2 : 2 ^ bitLength2 n = 2 * 2 ^ (bitLength2 n - 1) := by
    calc 2 ^ bitLength2 n = 2 ^ ((bitLength2 n - 1) + 1) := congrArg (2 ^ ·) hstep_pow.symm
    _ = 2 * 2 ^ (bitLength2 n - 1) := by rw [pow_succ']
  have h3_lo : 2 ^ bitLength2 n ≤ 3 * n + 1 := by omega
  have h3_hi : 3 * n + 1 < 2 ^ (bitLength2 n + 2) := by
    have hp4 : 2 ^ (bitLength2 n + 2) = 4 * 2 ^ bitLength2 n := by
      rw [pow_add]; ring
    omega
  have hstep : bitLength2 (syracuseOdd n) + padicValNat 2 (3 * n + 1) = bitLength2 (3 * n + 1) := by
    unfold syracuseOdd
    exact bitLength2_div_two_pow_padicValNat (by omega)
  by_cases hshell : 2 ^ (bitLength2 n + 1) ≤ 3 * n + 1
  · have hL3 : bitLength2 (3 * n + 1) = bitLength2 n + 2 :=
      bitLength2_eq_of_bounds h3_pos (by simpa using hshell) h3_hi (by omega)
    have htc : topCarry n = 2 := by unfold topCarry; omega
    refine ⟨by unfold topCarry; omega, Or.inr htc, ⟨fun _ => hshell, fun _ => htc⟩⟩
  · push Not at hshell
    have hL3 : bitLength2 (3 * n + 1) = bitLength2 n + 1 :=
      bitLength2_eq_of_bounds h3_pos (by simpa using h3_lo) hshell (by omega)
    have htc : topCarry n = 1 := by unfold topCarry; omega
    refine ⟨by unfold topCarry; omega, Or.inl htc, ⟨fun h2 => by omega, fun hge => by omega⟩⟩

/-- **Exact Zero-Bit Conservation & Doubling Law (`W4-4`):**
Eliminates carry dependence via the Archimedean carry ceiling to obtain the sharp bound
`z₂(T_odd(n)) + v₂(3n + 1) + 2 ≤ 2 * z₂(n) + 2 * τ(n)`. -/
theorem syracuse_zeroBits2_step_conservation_and_doubling (k : ℕ) :
    zeroBits2 (syracuseOdd (2 * k + 1)) + padicValNat 2 (3 * (2 * k + 1) + 1) +
        popcount2 (2 * k + 1) + 1 =
      zeroBits2 (2 * k + 1) + topCarry (2 * k + 1) +
        padicValNat 2 (2 * k + 2) + carries2 (2 * (2 * k + 1)) (2 * k + 2) ∧
    zeroBits2 (syracuseOdd (2 * k + 1)) + padicValNat 2 (3 * (2 * k + 1) + 1) + 2 ≤
      2 * zeroBits2 (2 * k + 1) + 2 * topCarry (2 * k + 1) := by
  obtain ⟨hLstep, htc_cases, _⟩ := syracuse_bitLength2_step_and_dyadic_shell k
  have hcons := syracuse_hamming_carry_run_conservation k
  have hceil := syracuse_archimedean_carry_ceiling k
  have hp_cur := popcount2_le_bitLength2 (2 * k + 1)
  have hp_nxt := popcount2_le_bitLength2 (syracuseOdd (2 * k + 1))
  have hL3 : bitLength2 (3 * (2 * k + 1) + 1) = bitLength2 (2 * k + 1) + topCarry (2 * k + 1) := by
    have hd : bitLength2 (syracuseOdd (2 * k + 1)) + padicValNat 2 (3 * (2 * k + 1) + 1) =
        bitLength2 (3 * (2 * k + 1) + 1) := by
      unfold syracuseOdd
      exact bitLength2_div_two_pow_padicValNat (by omega)
    omega
  unfold zeroBits2
  omega

/-- **Dual Ones-and-Zeros Halving Pinch (`W4-5`):**
Every odd Syracuse step satisfies *both* `v₂(3n + 1) ≤ 2 * s₂(n)` and `v₂(3n + 1) ≤ 2 * z₂(n) + 2`,
forcing deep `2`-adic descents to balance `1`-bits and internal `0`-bits simultaneously. -/
theorem syracuse_halving_dual_pinch (k : ℕ) :
    padicValNat 2 (3 * (2 * k + 1) + 1) ≤ 2 * popcount2 (2 * k + 1) ∧
    padicValNat 2 (3 * (2 * k + 1) + 1) ≤ 2 * zeroBits2 (2 * k + 1) + 2 := by
  obtain ⟨_, htc_cases, _⟩ := syracuse_bitLength2_step_and_dyadic_shell k
  obtain ⟨_, hzdoub⟩ := syracuse_zeroBits2_step_conservation_and_doubling k
  have hv_le := syracuse_valuation_le_carries_succ k
  have hcons := syracuse_hamming_carry_run_conservation k
  have hs_pos : 1 ≤ popcount2 (syracuseOdd (2 * k + 1)) := by
    obtain ⟨hpos, hodd⟩ := syracuseOdd_pos_and_odd (2 * k + 1)
    have heq : syracuseOdd (2 * k + 1) = 2 * (syracuseOdd (2 * k + 1) / 2) + 1 := by omega
    rw [heq, popcount2_two_mul_add_one]
    omega
  have hv_np1 : 1 ≤ padicValNat 2 (2 * k + 2) := by
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, padicValNat_two_mul' (by omega)]
    omega
  refine ⟨by omega, ?_⟩
  rcases htc_cases with h1 | h2 <;> omega

/-- Non-overlapping block decomposition of binary Hamming weight:
if `r < 2 ^ m`, then `s₂(2 ^ m * q + r) = s₂(q) + s₂(r)`. -/
theorem popcount2_shift_add_of_lt_two_pow (m q r : ℕ) (hr : r < 2 ^ m) :
    popcount2 (2 ^ m * q + r) = popcount2 q + popcount2 r := by
  induction m generalizing q r with
  | zero =>
    have hr0 : r = 0 := by simpa using hr
    subst hr0; simp
  | succ m ih =>
    rcases Nat.even_or_odd' r with ⟨r', rfl | rfl⟩
    · have hr' : r' < 2 ^ m := by rw [pow_succ'] at hr; omega
      rw [show 2 ^ (m + 1) * q + 2 * r' = 2 * (2 ^ m * q + r') by rw [pow_succ']; ring,
        popcount2_two_mul, popcount2_two_mul]
      exact ih q r' hr'
    · have hr' : r' < 2 ^ m := by rw [pow_succ'] at hr; omega
      rw [show 2 ^ (m + 1) * q + (2 * r' + 1) = 2 * (2 ^ m * q + r') + 1 by rw [pow_succ']; ring,
        popcount2_two_mul_add_one, popcount2_two_mul_add_one]
      have := ih q r' hr'
      omega

/-- **Exact `00`-Barrier Carry-Island Decomposition (`W4-6`):**
Whenever `3 ≤ m` and `r < 2 ^ (m - 2)` (bits `m - 2` and `m - 1` of `2 ^ m * q + r` are both `0`),
no binary carry can cross bit `m` during `(2n) + (n + 1)`:
`carries₂(2n, n + 1) = carries₂(2q, q) + carries₂(2r, r + 1)`. -/
theorem double_zero_barrier_splits_syracuse_carries (m q r : ℕ)
    (hm : 3 ≤ m) (hr : r < 2 ^ (m - 2)) :
    popcount2 (3 * (2 ^ m * q + r) + 1) = popcount2 (3 * q) + popcount2 (3 * r + 1) ∧
    carries2 (2 * (2 ^ m * q + r)) (2 ^ m * q + r + 1) =
      carries2 (2 * q) q + carries2 (2 * r) (r + 1) := by
  have hm_eq : 2 + (m - 2) = m := by omega
  have hp4 : 2 ^ m = 4 * 2 ^ (m - 2) := by
    calc 2 ^ m = 2 ^ (2 + (m - 2)) := congrArg (2 ^ ·) hm_eq.symm
    _ = 4 * 2 ^ (m - 2) := by rw [pow_add]; ring
  have h1 : 1 ≤ 2 ^ (m - 2) := Nat.one_le_pow _ _ (by decide)
  have h2r_lt : 2 * r < 2 ^ m := by omega
  have hr1_lt : r + 1 < 2 ^ m := by omega
  have h3r1_lt : 3 * r + 1 < 2 ^ m := by omega
  have hs3 : popcount2 (3 * (2 ^ m * q + r) + 1) = popcount2 (3 * q) + popcount2 (3 * r + 1) := by
    rw [show 3 * (2 ^ m * q + r) + 1 = 2 ^ m * (3 * q) + (3 * r + 1) by ring]
    exact popcount2_shift_add_of_lt_two_pow m (3 * q) (3 * r + 1) h3r1_lt
  have hs2n : popcount2 (2 * (2 ^ m * q + r)) = popcount2 (2 * q) + popcount2 (2 * r) := by
    rw [show 2 * (2 ^ m * q + r) = 2 ^ m * (2 * q) + 2 * r by ring]
    exact popcount2_shift_add_of_lt_two_pow m (2 * q) (2 * r) h2r_lt
  have hsnp1 : popcount2 (2 ^ m * q + r + 1) = popcount2 q + popcount2 (r + 1) := by
    rw [show 2 ^ m * q + r + 1 = 2 ^ m * q + (r + 1) by ring]
    exact popcount2_shift_add_of_lt_two_pow m q (r + 1) hr1_lt
  have hle_q : popcount2 (3 * q) ≤ popcount2 (2 * q) + popcount2 q := by
    rw [show 3 * q = 2 * q + q by ring]
    exact popcount2_add_le _ _
  have hle_r : popcount2 (3 * r + 1) ≤ popcount2 (2 * r) + popcount2 (r + 1) := by
    rw [show 3 * r + 1 = 2 * r + (r + 1) by ring]
    exact popcount2_add_le _ _
  refine ⟨hs3, ?_⟩
  unfold carries2
  rw [show 2 * (2 ^ m * q + r) + (2 ^ m * q + r + 1) = 3 * (2 ^ m * q + r) + 1 by ring,
    show 2 * q + q = 3 * q by ring, show 2 * r + (r + 1) = 3 * r + 1 by ring,
    hs2n, hsnp1, hs3]
  omega

private lemma eq_two_pow_sub_one_of_zeroBits2_eq_zero (n : ℕ) (hz : zeroBits2 n = 0) :
    n + 1 = 2 ^ bitLength2 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have hk : k ≠ 0 := by omega
        have hp := popcount2_le_bitLength2 k
        unfold zeroBits2 at hz
        rw [bitLength2_two_mul hk, popcount2_two_mul] at hz
        omega
      · unfold zeroBits2 at hz
        rw [bitLength2_two_mul_add_one, popcount2_two_mul_add_one] at hz
        have ihk := ih k (by omega) (by unfold zeroBits2; omega)
        rw [bitLength2_two_mul_add_one, pow_succ']
        omega

private lemma zeroBits2_three_mul_two_pow_sub_one (j : ℕ) (hj : 1 ≤ j) :
    zeroBits2 (3 * 2 ^ j - 1) = 1 := by
  have hp1 : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
  have hsplit : 3 * 2 ^ j - 1 = 2 ^ (j + 1) + (2 ^ j - 1) := by
    rw [pow_succ']; omega
  have hr_lt : 2 ^ j - 1 < 2 ^ (j + 1) := by rw [pow_succ']; omega
  have hpop_sub : ∀ t : ℕ, popcount2 (2 ^ t - 1) = t := by
    intro t
    induction t with
    | zero => simp
    | succ t iht =>
      have ht1 : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by decide)
      rw [show 2 ^ (t + 1) - 1 = 2 * (2 ^ t - 1) + 1 by rw [pow_succ']; omega,
        popcount2_two_mul_add_one, iht]
  have hpop : popcount2 (3 * 2 ^ j - 1) = j + 1 := by
    rw [hsplit, show 2 ^ (j + 1) + (2 ^ j - 1) = 2 ^ (j + 1) * 1 + (2 ^ j - 1) by ring,
      popcount2_shift_add_of_lt_two_pow (j + 1) 1 (2 ^ j - 1) hr_lt,
      show (1 : ℕ) = 2 * 0 + 1 by decide, popcount2_two_mul_add_one, popcount2_zero, hpop_sub]
    omega
  have hL : bitLength2 (3 * 2 ^ j - 1) = j + 2 := by
    refine bitLength2_eq_of_bounds (by omega) ?_ ?_ (by omega)
    · rw [show j + 2 - 1 = j + 1 by omega, pow_succ']; omega
    · rw [show j + 2 = (j + 1) + 1 by omega, pow_succ', pow_succ']; omega
  unfold zeroBits2
  omega

/-- **Non-Trivial Mersenne Escape (`W4-7`):**
Unlike the fixed point `n = 1` (`z₂(1) = 0`), every odd integer `n ≥ 3` guarantees at least one
internal zero-bit within `{n, T_odd(n)}`: `1 ≤ z₂(n) + z₂(T_odd(n))`. -/
theorem two_step_zeroBits2_pos_of_ge_three (n : ℕ) (hn3 : 3 ≤ n) (hodd : n % 2 = 1) :
    1 ≤ zeroBits2 n + zeroBits2 (syracuseOdd n) := by
  rcases eq_or_ne (zeroBits2 n) 0 with hz0 | hzne
  · have hm := eq_two_pow_sub_one_of_zeroBits2_eq_zero n hz0
    have hL2 : 2 ≤ bitLength2 n := by
      by_contra hlt
      have hle1 : bitLength2 n ≤ 1 := by omega
      have hp : 2 ^ bitLength2 n ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hle1
      omega
    set j := bitLength2 n - 1
    have hj : 1 ≤ j := by omega
    have hpow : 2 ^ bitLength2 n = 2 * 2 ^ j := by
      rw [show bitLength2 n = j + 1 by omega, pow_succ']
    have h3n1 : 3 * n + 1 = 2 * (3 * 2 ^ j - 1) := by omega
    have hj_even : 2 ∣ 2 ^ j := by
      rw [show j = (j - 1) + 1 by omega, pow_succ']
      exact dvd_mul_right 2 _
    obtain ⟨m', hm'⟩ := hj_even
    have hodd_q : ¬ (2 ∣ 3 * 2 ^ j - 1) := by
      have hp1 : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
      omega
    have hv1 : padicValNat 2 (3 * n + 1) = 1 := by
      have hp1 : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
      rw [h3n1, padicValNat_two_mul' (by omega), Nat.padicValNat_def,
        multiplicity_eq_zero_of_not_dvd hodd_q, zero_add]
    have hsyr : syracuseOdd n = 3 * 2 ^ j - 1 := by
      unfold syracuseOdd
      rw [hv1, h3n1, pow_one]
      omega
    rw [hz0, zero_add, hsyr, zeroBits2_three_mul_two_pow_sub_one j hj]
  · omega

/-- **Global Archimedean–Carry–Zero-Bit Cycle Synthesis (`W4-8`):**
Around *every* non-trivial periodic odd Syracuse orbit `orb` of period `m` lying in `[3, ∞)`,
simultaneously enforces:
1. Exact dyadic-shell overflow balance: `∑ t < m, v₂(3 * orb t + 1) = ∑ t < m, τ(orb t)`.
2. Zero-bit density floor: `m ≤ 2 * ∑ t < m, z₂(orb t)` (`z̄₂ ≥ 1/2`).
3. Combined bit-length floor: `13 * m ≤ 6 * ∑ t < m, L₂(orb t)` (`L̄₂ ≥ 13/6` from `s̄₂ ≥ 5/3` and `z̄₂ ≥ 1/2`).
4. Cycle bit-length vs carry-rigidity ceiling:
   `5 * m + 3 * ∑ t < m, (v₂(orb t + 1) + 1) ≤ 3 * ∑ t < m, L₂(3 * orb t + 1)`. -/
theorem syracuse_nontrivial_cycle_archimedean_carry_synthesis (orb : ℕ → ℕ) (m : ℕ)
    (hper : ∀ t, orb (t + m) = orb t)
    (hstep : ∀ t, 3 ≤ orb t ∧ orb t % 2 = 1 ∧ orb (t + 1) = syracuseOdd (orb t)) :
    (∑ t ∈ Finset.range m, padicValNat 2 (3 * orb t + 1) =
      ∑ t ∈ Finset.range m, topCarry (orb t)) ∧
    (m ≤ 2 * ∑ t ∈ Finset.range m, zeroBits2 (orb t)) ∧
    (13 * m ≤ 6 * ∑ t ∈ Finset.range m, bitLength2 (orb t)) ∧
    (5 * m + 3 * ∑ t ∈ Finset.range m, (padicValNat 2 (orb t + 1) + 1) ≤
      3 * ∑ t ∈ Finset.range m, bitLength2 (3 * orb t + 1)) := by
  have hperm : orb m = orb 0 := by simpa using hper 0
  have hshiftL : ∑ t ∈ Finset.range m, bitLength2 (orb (t + 1)) =
      ∑ t ∈ Finset.range m, bitLength2 (orb t) := by
    have h1 := Finset.sum_range_succ' (fun t => bitLength2 (orb t)) m
    have h2 := Finset.sum_range_succ (fun t => bitLength2 (orb t)) m
    rw [hperm] at h2
    omega
  have hshiftZ : ∑ t ∈ Finset.range m, zeroBits2 (orb (t + 1)) =
      ∑ t ∈ Finset.range m, zeroBits2 (orb t) := by
    have h1 := Finset.sum_range_succ' (fun t => zeroBits2 (orb t)) m
    have h2 := Finset.sum_range_succ (fun t => zeroBits2 (orb t)) m
    rw [hperm] at h2
    omega
  have hL_pt : ∀ t ∈ Finset.range m,
      bitLength2 (orb (t + 1)) + padicValNat 2 (3 * orb t + 1) =
        bitLength2 (orb t) + topCarry (orb t) := by
    intro t _
    obtain ⟨_, hodd, hnx⟩ := hstep t
    have ho : orb t = 2 * (orb t / 2) + 1 := by omega
    rw [hnx, ho]
    exact (syracuse_bitLength2_step_and_dyadic_shell (orb t / 2)).1
  have hL_sum := Finset.sum_congr rfl hL_pt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hshiftL] at hL_sum
  have hdyadic : ∑ t ∈ Finset.range m, padicValNat 2 (3 * orb t + 1) =
      ∑ t ∈ Finset.range m, topCarry (orb t) := by omega
  have hZ_pt : ∀ t ∈ Finset.range m,
      1 ≤ zeroBits2 (orb t) + zeroBits2 (orb (t + 1)) := by
    intro t _
    obtain ⟨hge3, hodd, hnx⟩ := hstep t
    rw [hnx]
    exact two_step_zeroBits2_pos_of_ge_three (orb t) hge3 hodd
  have hZ_sum := Finset.sum_le_sum hZ_pt
  rw [Finset.sum_add_distrib, hshiftZ] at hZ_sum
  have hm_sum : ∑ _t ∈ Finset.range m, (1 : ℕ) = m := by simp
  rw [hm_sum] at hZ_sum
  obtain ⟨hc5m, hs5m⟩ := syracuse_nontrivial_cycle_carry_rate_five_thirds orb m hper hstep
  have hLz_pt : ∀ t ∈ Finset.range m,
      bitLength2 (orb t) = popcount2 (orb t) + zeroBits2 (orb t) := by
    intro t _
    have hp := popcount2_le_bitLength2 (orb t)
    unfold zeroBits2
    omega
  have hLz_sum := Finset.sum_congr rfl hLz_pt
  rw [Finset.sum_add_distrib] at hLz_sum
  have hceil_pt : ∀ t ∈ Finset.range m,
      carries2 (2 * orb t) (orb t + 1) + (padicValNat 2 (orb t + 1) + 1) ≤
        bitLength2 (3 * orb t + 1) := by
    intro t _
    obtain ⟨_, hodd, _⟩ := hstep t
    have ho : orb t = 2 * (orb t / 2) + 1 := by omega
    have hc := syracuse_archimedean_carry_ceiling (orb t / 2)
    rw [ho, show 2 * (orb t / 2) + 1 + 1 = 2 * (orb t / 2) + 2 by ring]
    omega
  have hceil_sum := Finset.sum_le_sum hceil_pt
  rw [Finset.sum_add_distrib] at hceil_sum
  refine ⟨hdyadic, by omega, by omega, by omega⟩

end InvariantFilterSoundness
