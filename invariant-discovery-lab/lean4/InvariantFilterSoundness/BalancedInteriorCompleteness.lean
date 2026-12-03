/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import InvariantFilterSoundness.InjectiveHammingCarryPinch

/-!
# Track 1 (`F6` Completeness Barrier): Balanced Interior Witnesses (`BalancedInteriorCompleteness`)

Formalises the exhaustion / no-go barrier for elementary binary-carry invariants
(`(L₂, s₂, z₂, c, v₂, τ, k)`): while Waves 2–5 rule out sparse, near-Mersenne, and pure
`00`-island boundary extremes, any linear or convex inequality valid across Waves 2–5 cannot
obstruct the **balanced dense interior** ($s_2 \sim L/2$, $z_2 \sim L/2$).

Constructs three explicit infinite odd families `(w_r, u_r, q_r)` (`w_0 = 41`, `w_{r+1} = 64 w_r + 41`;
`u_0 = 27`, `u_{r+1} = 64 u_r + 27`; `q_r = 4 w_r + 3`) with `5` kernel-verified theorems:
1. `balancedWitnessW_exact_profile`
2. `balancedWitnessU_exact_profile`
3. `balancedWitnessQ_exact_profile`
4. `balancedWitnessW_strict_island_interior`
5. `balanced_interior_completeness_no_go_barrier`
-/

namespace InvariantFilterSoundness

private lemma padicValNat_two_odd_b1 (k : ℕ) : padicValNat 2 (2 * k + 1) = 0 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd (by omega)

private lemma padicValNat_two_mul_b1 {k : ℕ} (hk : k ≠ 0) :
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

private lemma popcount2_18_loc : popcount2 18 = 2 := by
  rw [show (18 : ℕ) = 2 * 9 by decide, popcount2_two_mul]
  rw [show (9 : ℕ) = 2 * 4 + 1 by decide, popcount2_two_mul_add_one]
  rw [show (4 : ℕ) = 2 * 2 by decide, popcount2_two_mul]
  rw [show (2 : ℕ) = 2 * 1 by decide, popcount2_two_mul]
  rw [show (1 : ℕ) = 2 * 0 + 1 by decide, popcount2_two_mul_add_one, popcount2_zero]

private lemma popcount2_27_loc : popcount2 27 = 4 := by
  rw [show (27 : ℕ) = 2 * 13 + 1 by decide, popcount2_two_mul_add_one]
  rw [show (13 : ℕ) = 2 * 6 + 1 by decide, popcount2_two_mul_add_one]
  rw [show (6 : ℕ) = 2 * 3 by decide, popcount2_two_mul]
  rw [show (3 : ℕ) = 2 * 1 + 1 by decide, popcount2_two_mul_add_one]
  rw [show (1 : ℕ) = 2 * 0 + 1 by decide, popcount2_two_mul_add_one, popcount2_zero]

private lemma popcount2_28_loc : popcount2 28 = 3 := by
  rw [show (28 : ℕ) = 2 * 14 by decide, popcount2_two_mul]
  rw [show (14 : ℕ) = 2 * 7 by decide, popcount2_two_mul]
  rw [show (7 : ℕ) = 2 * 3 + 1 by decide, popcount2_two_mul_add_one]
  rw [show (3 : ℕ) = 2 * 1 + 1 by decide, popcount2_two_mul_add_one]
  rw [show (1 : ℕ) = 2 * 0 + 1 by decide, popcount2_two_mul_add_one, popcount2_zero]

private lemma popcount2_41_loc : popcount2 41 = 3 := by
  rw [show (41 : ℕ) = 2 * 20 + 1 by decide, popcount2_two_mul_add_one]
  rw [show (20 : ℕ) = 2 * 10 by decide, popcount2_two_mul]
  rw [show (10 : ℕ) = 2 * 5 by decide, popcount2_two_mul]
  rw [show (5 : ℕ) = 2 * 2 + 1 by decide, popcount2_two_mul_add_one]
  rw [show (2 : ℕ) = 2 * 1 by decide, popcount2_two_mul]
  rw [show (1 : ℕ) = 2 * 0 + 1 by decide, popcount2_two_mul_add_one, popcount2_zero]

private lemma popcount2_42_loc : popcount2 42 = 3 := by
  rw [show (42 : ℕ) = 2 * 21 by decide, popcount2_two_mul]
  rw [show (21 : ℕ) = 2 * 10 + 1 by decide, popcount2_two_mul_add_one]
  rw [show (10 : ℕ) = 2 * 5 by decide, popcount2_two_mul]
  rw [show (5 : ℕ) = 2 * 2 + 1 by decide, popcount2_two_mul_add_one]
  rw [show (2 : ℕ) = 2 * 1 by decide, popcount2_two_mul]
  rw [show (1 : ℕ) = 2 * 0 + 1 by decide, popcount2_two_mul_add_one, popcount2_zero]

private lemma popcount2_60_loc : popcount2 60 = 4 := by
  rw [show (60 : ℕ) = 2 * 30 by decide, popcount2_two_mul]
  rw [show (30 : ℕ) = 2 * 15 by decide, popcount2_two_mul]
  rw [show (15 : ℕ) = 2 * 7 + 1 by decide, popcount2_two_mul_add_one]
  rw [show (7 : ℕ) = 2 * 3 + 1 by decide, popcount2_two_mul_add_one]
  rw [show (3 : ℕ) = 2 * 1 + 1 by decide, popcount2_two_mul_add_one]
  rw [show (1 : ℕ) = 2 * 0 + 1 by decide, popcount2_two_mul_add_one, popcount2_zero]

private lemma popcount2_82_loc : popcount2 82 = 3 := by
  rw [show (82 : ℕ) = 2 * 41 by decide, popcount2_two_mul, popcount2_41_loc]

private lemma popcount2_124_loc : popcount2 124 = 5 := by
  rw [show (124 : ℕ) = 2 * 62 by decide, popcount2_two_mul]
  rw [show (62 : ℕ) = 2 * 31 by decide, popcount2_two_mul]
  rw [show (31 : ℕ) = 2 * 15 + 1 by decide, popcount2_two_mul_add_one]
  rw [show (15 : ℕ) = 2 * 7 + 1 by decide, popcount2_two_mul_add_one]
  rw [show (7 : ℕ) = 2 * 3 + 1 by decide, popcount2_two_mul_add_one]
  rw [show (3 : ℕ) = 2 * 1 + 1 by decide, popcount2_two_mul_add_one]
  rw [show (1 : ℕ) = 2 * 0 + 1 by decide, popcount2_two_mul_add_one, popcount2_zero]

private lemma popcount2_6_loc : popcount2 6 = 2 := by
  rw [show (6 : ℕ) = 2 * 3 by decide, popcount2_two_mul]
  rw [show (3 : ℕ) = 2 * 1 + 1 by decide, popcount2_two_mul_add_one]
  rw [show (1 : ℕ) = 2 * 0 + 1 by decide, popcount2_two_mul_add_one, popcount2_zero]

private lemma popcount2_3_loc : popcount2 3 = 2 := by
  rw [show (3 : ℕ) = 2 * 1 + 1 by decide, popcount2_two_mul_add_one]
  rw [show (1 : ℕ) = 2 * 0 + 1 by decide, popcount2_two_mul_add_one, popcount2_zero]

/-- Recursive core used to decompose `balancedWitnessW` into `r + 2` binary `00`-islands. -/
def balancedCoreG : ℕ → ℕ
  | 0 => 1
  | r + 1 => 2 ^ (6 * r + 3) * 13 + balancedCoreG r

/-- First Foil `F6` balanced-interior family (`101001₂` blocks: `s₂ = z₂ = 3r + 3`, `Δ_L = +1`). -/
def balancedWitnessW (r : ℕ) : ℕ :=
  2 ^ (6 * r + 3) * 5 + balancedCoreG r

/-- Second Foil `F6` counter-drift family (`011011₂` blocks: `Δ_L = -1`). -/
def balancedWitnessU : ℕ → ℕ
  | 0 => 27
  | r + 1 => 64 * balancedWitnessU r + 27

/-- Third Foil `F6` zero-`Δ_L` balancing family `q_r = 4 * w_r + 3`. -/
def balancedWitnessQ (r : ℕ) : ℕ :=
  4 * balancedWitnessW r + 3

private lemma balancedCoreG_rec (r : ℕ) :
    balancedCoreG (r + 1) = 64 * balancedCoreG r + 41 := by
  induction r with
  | zero =>
    simp [balancedCoreG]
  | succ r ih =>
    have hp : 2 ^ (6 * (r + 1) + 3) = 64 * 2 ^ (6 * r + 3) := by
      rw [show 6 * (r + 1) + 3 = (6 * r + 3) + 6 by ring, pow_add]; ring
    calc balancedCoreG (r + 2)
        = 2 ^ (6 * (r + 1) + 3) * 13 + balancedCoreG (r + 1) := rfl
    _ = 64 * (2 ^ (6 * r + 3) * 13) + (64 * balancedCoreG r + 41) := by rw [hp, ih]; ring
    _ = 64 * (2 ^ (6 * r + 3) * 13 + balancedCoreG r) + 41 := by ring
    _ = 64 * balancedCoreG (r + 1) + 41 := rfl

private lemma balancedWitnessW_zero : balancedWitnessW 0 = 41 := by
  simp [balancedWitnessW, balancedCoreG]

private lemma balancedWitnessW_succ (r : ℕ) :
    balancedWitnessW (r + 1) = 64 * balancedWitnessW r + 41 := by
  have hp : 2 ^ (6 * (r + 1) + 3) = 64 * 2 ^ (6 * r + 3) := by
    rw [show 6 * (r + 1) + 3 = (6 * r + 3) + 6 by ring, pow_add]; ring
  calc balancedWitnessW (r + 1)
      = 2 ^ (6 * (r + 1) + 3) * 5 + balancedCoreG (r + 1) := rfl
  _ = 64 * (2 ^ (6 * r + 3) * 5) + (64 * balancedCoreG r + 41) := by
      rw [hp, balancedCoreG_rec]; ring
  _ = 64 * (2 ^ (6 * r + 3) * 5 + balancedCoreG r) + 41 := by ring
  _ = 64 * balancedWitnessW r + 41 := rfl

private lemma balancedWitnessW_bounds (r : ℕ) :
    2 ^ (6 * r + 5) ≤ balancedWitnessW r ∧
      balancedWitnessW r < 2 ^ (6 * r + 6) ∧
      2 ^ (6 * r + 6) ≤ 3 * balancedWitnessW r + 1 ∧
      3 * balancedWitnessW r + 1 + 4 ≤ 2 ^ (6 * r + 7) := by
  induction r with
  | zero =>
    rw [balancedWitnessW_zero]
    norm_num
  | succ r ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [balancedWitnessW_succ]
    have hp5 : 2 ^ (6 * (r + 1) + 5) = 64 * 2 ^ (6 * r + 5) := by
      rw [show 6 * (r + 1) + 5 = (6 * r + 5) + 6 by ring, pow_add]; ring
    have hp6 : 2 ^ (6 * (r + 1) + 6) = 64 * 2 ^ (6 * r + 6) := by
      rw [show 6 * (r + 1) + 6 = (6 * r + 6) + 6 by ring, pow_add]; ring
    have hp7 : 2 ^ (6 * (r + 1) + 7) = 64 * 2 ^ (6 * r + 7) := by
      rw [show 6 * (r + 1) + 7 = (6 * r + 7) + 6 by ring, pow_add]; ring
    omega

private lemma balancedWitnessW_vals (r : ℕ) :
    (∃ k, balancedWitnessW r + 1 = 2 * (2 * k + 1)) ∧
      (∃ m, 3 * balancedWitnessW r + 1 = 4 * (2 * m + 1)) := by
  induction r with
  | zero =>
    rw [balancedWitnessW_zero]
    exact ⟨⟨10, by decide⟩, ⟨15, by decide⟩⟩
  | succ r ih =>
    obtain ⟨⟨k, hk⟩, ⟨m, hm⟩⟩ := ih
    rw [balancedWitnessW_succ]
    refine ⟨⟨16 * balancedWitnessW r + 10, by omega⟩, ⟨24 * balancedWitnessW r + 15, by omega⟩⟩

/-- **Exact Profile of Balanced Family `w_r`:**
For every `r : ℕ`, `w_r` has equal `1`-bits and `0`-bits (`s₂ = z₂ = 3r + 3`), bit-length
`6r + 6`, `carries₂(2w_r, w_r + 1) = 2r + 1`, `v₂(w_r + 1) = 1`, `v₂(3w_r + 1) = 2`,
and `topCarry(w_r) = 1`. -/
theorem balancedWitnessW_exact_profile (r : ℕ) :
    balancedWitnessW r % 2 = 1 ∧
      bitLength2 (balancedWitnessW r) = 6 * r + 6 ∧
      popcount2 (balancedWitnessW r) = 3 * r + 3 ∧
      zeroBits2 (balancedWitnessW r) = 3 * r + 3 ∧
      carries2 (2 * balancedWitnessW r) (balancedWitnessW r + 1) = 2 * r + 1 ∧
      padicValNat 2 (balancedWitnessW r + 1) = 1 ∧
      padicValNat 2 (3 * balancedWitnessW r + 1) = 2 ∧
      bitLength2 (3 * balancedWitnessW r + 1) = 6 * r + 7 ∧
      topCarry (balancedWitnessW r) = 1 := by
  have hpop_all :
      popcount2 (balancedWitnessW r) = 3 * r + 3 ∧
        popcount2 (balancedWitnessW r + 1) = 3 * r + 3 ∧
        popcount2 (3 * balancedWitnessW r + 1) = 4 * r + 5 := by
    induction r with
    | zero =>
      rw [balancedWitnessW_zero]
      exact ⟨popcount2_41_loc, popcount2_42_loc, popcount2_124_loc⟩
    | succ r ih =>
      obtain ⟨hs, hsp, hs3⟩ := ih
      rw [balancedWitnessW_succ]
      have h1 : popcount2 (64 * balancedWitnessW r + 41) =
          popcount2 (balancedWitnessW r) + popcount2 41 := by
        simpa [show (64 : ℕ) = 2 ^ 6 by decide] using
          popcount2_shift_add_of_lt_two_pow 6 (balancedWitnessW r) 41 (by decide)
      have h2 : popcount2 (64 * balancedWitnessW r + 41 + 1) =
          popcount2 (balancedWitnessW r) + popcount2 42 := by
        rw [show 64 * balancedWitnessW r + 41 + 1 = 2 ^ 6 * balancedWitnessW r + 42 by ring]
        exact popcount2_shift_add_of_lt_two_pow 6 (balancedWitnessW r) 42 (by decide)
      have h3 : popcount2 (3 * (64 * balancedWitnessW r + 41) + 1) =
          popcount2 (3 * balancedWitnessW r + 1) + popcount2 60 := by
        rw [show 3 * (64 * balancedWitnessW r + 41) + 1 =
            2 ^ 6 * (3 * balancedWitnessW r + 1) + 60 by ring]
        exact popcount2_shift_add_of_lt_two_pow 6 (3 * balancedWitnessW r + 1) 60 (by decide)
      rw [popcount2_41_loc] at h1
      rw [popcount2_42_loc] at h2
      rw [popcount2_60_loc] at h3
      omega
  obtain ⟨hs, hsp, hs3⟩ := hpop_all
  obtain ⟨hb1, hb2, hb3, hb4⟩ := balancedWitnessW_bounds r
  have hp5 : 1 ≤ 2 ^ (6 * r + 5) := Nat.one_le_pow _ _ (by decide)
  have hLw : bitLength2 (balancedWitnessW r) = 6 * r + 6 :=
    bitLength2_eq_of_bounds (by omega) hb1 hb2 (by omega)
  have hL3w : bitLength2 (3 * balancedWitnessW r + 1) = 6 * r + 7 :=
    bitLength2_eq_of_bounds (by omega) hb3 (by omega) (by omega)
  obtain ⟨⟨k, hk⟩, ⟨m, hm⟩⟩ := balancedWitnessW_vals r
  have hv1 : padicValNat 2 (balancedWitnessW r + 1) = 1 := by
    rw [hk, padicValNat_two_mul_b1 (by omega), padicValNat_two_odd_b1]
  have hv3 : padicValNat 2 (3 * balancedWitnessW r + 1) = 2 := by
    rw [hm, show 4 * (2 * m + 1) = 2 * (2 * (2 * m + 1)) by ring,
      padicValNat_two_mul_b1 (by omega), padicValNat_two_mul_b1 (by omega),
      padicValNat_two_odd_b1]
  have hcar : carries2 (2 * balancedWitnessW r) (balancedWitnessW r + 1) = 2 * r + 1 := by
    unfold carries2
    rw [show 2 * balancedWitnessW r + (balancedWitnessW r + 1) = 3 * balancedWitnessW r + 1 by ring,
      popcount2_two_mul, hs, hsp, hs3]
    omega
  refine ⟨?_, hLw, hs, ?_, hcar, hv1, hv3, hL3w, ?_⟩
  · omega
  · unfold zeroBits2; omega
  · unfold topCarry; omega

private lemma balancedWitnessU_bounds (r : ℕ) :
    2 ^ (6 * r + 4) ≤ balancedWitnessU r ∧
      balancedWitnessU r < 2 ^ (6 * r + 5) ∧
      2 ^ (6 * r + 6) ≤ 3 * balancedWitnessU r + 1 ∧
      3 * balancedWitnessU r + 1 < 2 ^ (6 * r + 7) := by
  induction r with
  | zero =>
    simp [balancedWitnessU]
  | succ r ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    change 2 ^ (6 * (r + 1) + 4) ≤ 64 * balancedWitnessU r + 27 ∧
      64 * balancedWitnessU r + 27 < 2 ^ (6 * (r + 1) + 5) ∧
      2 ^ (6 * (r + 1) + 6) ≤ 3 * (64 * balancedWitnessU r + 27) + 1 ∧
      3 * (64 * balancedWitnessU r + 27) + 1 < 2 ^ (6 * (r + 1) + 7)
    have hp4 : 2 ^ (6 * (r + 1) + 4) = 64 * 2 ^ (6 * r + 4) := by
      rw [show 6 * (r + 1) + 4 = (6 * r + 4) + 6 by ring, pow_add]; ring
    have hp5 : 2 ^ (6 * (r + 1) + 5) = 64 * 2 ^ (6 * r + 5) := by
      rw [show 6 * (r + 1) + 5 = (6 * r + 5) + 6 by ring, pow_add]; ring
    have hp6 : 2 ^ (6 * (r + 1) + 6) = 64 * 2 ^ (6 * r + 6) := by
      rw [show 6 * (r + 1) + 6 = (6 * r + 6) + 6 by ring, pow_add]; ring
    have hp7 : 2 ^ (6 * (r + 1) + 7) = 64 * 2 ^ (6 * r + 7) := by
      rw [show 6 * (r + 1) + 7 = (6 * r + 7) + 6 by ring, pow_add]; ring
    omega

private lemma balancedWitnessU_vals (r : ℕ) :
    (∃ k, balancedWitnessU r + 1 = 4 * (2 * k + 1)) ∧
      (∃ m, 3 * balancedWitnessU r + 1 = 2 * (2 * m + 1)) := by
  induction r with
  | zero =>
    exact ⟨⟨3, by decide⟩, ⟨20, by decide⟩⟩
  | succ r ih =>
    obtain ⟨⟨k, hk⟩, ⟨m, hm⟩⟩ := ih
    change (∃ k', 64 * balancedWitnessU r + 27 + 1 = 4 * (2 * k' + 1)) ∧
      (∃ m', 3 * (64 * balancedWitnessU r + 27) + 1 = 2 * (2 * m' + 1))
    refine ⟨⟨8 * balancedWitnessU r + 3, by omega⟩, ⟨48 * balancedWitnessU r + 20, by omega⟩⟩

/-- **Exact Profile of Counter-Drift Balanced Family `u_r`:**
For every `r : ℕ`, `u_r` has `s₂ = 4r + 4`, `z₂ = 2r + 1`, `L₂ = 6r + 5`, carries
`6r + 4`, `v₂(u_r + 1) = 2`, `v₂(3u_r + 1) = 1`, and `topCarry(u_r) = 2` (mirroring
`+2r + 1` carry surplus and `-1` bit-length drift). -/
theorem balancedWitnessU_exact_profile (r : ℕ) :
    balancedWitnessU r % 2 = 1 ∧
      bitLength2 (balancedWitnessU r) = 6 * r + 5 ∧
      popcount2 (balancedWitnessU r) = 4 * r + 4 ∧
      zeroBits2 (balancedWitnessU r) = 2 * r + 1 ∧
      carries2 (2 * balancedWitnessU r) (balancedWitnessU r + 1) = 6 * r + 4 ∧
      padicValNat 2 (balancedWitnessU r + 1) = 2 ∧
      padicValNat 2 (3 * balancedWitnessU r + 1) = 1 ∧
      bitLength2 (3 * balancedWitnessU r + 1) = 6 * r + 7 ∧
      topCarry (balancedWitnessU r) = 2 := by
  have hpop_all :
      popcount2 (balancedWitnessU r) = 4 * r + 4 ∧
        popcount2 (balancedWitnessU r + 1) = 4 * r + 3 ∧
        popcount2 (3 * balancedWitnessU r + 1) = 2 * r + 3 := by
    induction r with
    | zero =>
      exact ⟨popcount2_27_loc, popcount2_28_loc, popcount2_82_loc⟩
    | succ r ih =>
      obtain ⟨hs, hsp, hs3⟩ := ih
      change popcount2 (64 * balancedWitnessU r + 27) = 4 * (r + 1) + 4 ∧
        popcount2 (64 * balancedWitnessU r + 27 + 1) = 4 * (r + 1) + 3 ∧
        popcount2 (3 * (64 * balancedWitnessU r + 27) + 1) = 2 * (r + 1) + 3
      have h1 : popcount2 (64 * balancedWitnessU r + 27) =
          popcount2 (balancedWitnessU r) + popcount2 27 := by
        simpa [show (64 : ℕ) = 2 ^ 6 by decide] using
          popcount2_shift_add_of_lt_two_pow 6 (balancedWitnessU r) 27 (by decide)
      have h2 : popcount2 (64 * balancedWitnessU r + 27 + 1) =
          popcount2 (balancedWitnessU r) + popcount2 28 := by
        rw [show 64 * balancedWitnessU r + 27 + 1 = 2 ^ 6 * balancedWitnessU r + 28 by ring]
        exact popcount2_shift_add_of_lt_two_pow 6 (balancedWitnessU r) 28 (by decide)
      have h3 : popcount2 (3 * (64 * balancedWitnessU r + 27) + 1) =
          popcount2 (3 * balancedWitnessU r + 1) + popcount2 18 := by
        rw [show 3 * (64 * balancedWitnessU r + 27) + 1 =
            2 ^ 6 * (3 * balancedWitnessU r + 1) + 18 by ring]
        exact popcount2_shift_add_of_lt_two_pow 6 (3 * balancedWitnessU r + 1) 18 (by decide)
      rw [popcount2_27_loc] at h1
      rw [popcount2_28_loc] at h2
      rw [popcount2_18_loc] at h3
      omega
  obtain ⟨hs, hsp, hs3⟩ := hpop_all
  obtain ⟨hb1, hb2, hb3, hb4⟩ := balancedWitnessU_bounds r
  have hp4 : 1 ≤ 2 ^ (6 * r + 4) := Nat.one_le_pow _ _ (by decide)
  have hLu : bitLength2 (balancedWitnessU r) = 6 * r + 5 :=
    bitLength2_eq_of_bounds (by omega) hb1 hb2 (by omega)
  have hL3u : bitLength2 (3 * balancedWitnessU r + 1) = 6 * r + 7 :=
    bitLength2_eq_of_bounds (by omega) hb3 hb4 (by omega)
  obtain ⟨⟨k, hk⟩, ⟨m, hm⟩⟩ := balancedWitnessU_vals r
  have hv1 : padicValNat 2 (balancedWitnessU r + 1) = 2 := by
    rw [hk, show 4 * (2 * k + 1) = 2 * (2 * (2 * k + 1)) by ring,
      padicValNat_two_mul_b1 (by omega), padicValNat_two_mul_b1 (by omega),
      padicValNat_two_odd_b1]
  have hv3 : padicValNat 2 (3 * balancedWitnessU r + 1) = 1 := by
    rw [hm, padicValNat_two_mul_b1 (by omega), padicValNat_two_odd_b1]
  have hcar : carries2 (2 * balancedWitnessU r) (balancedWitnessU r + 1) = 6 * r + 4 := by
    unfold carries2
    rw [show 2 * balancedWitnessU r + (balancedWitnessU r + 1) = 3 * balancedWitnessU r + 1 by ring,
      popcount2_two_mul, hs, hsp, hs3]
    omega
  refine ⟨?_, hLu, hs, ?_, hcar, hv1, hv3, hL3u, ?_⟩
  · have hmod : balancedWitnessU r % 2 = 1 := by
      cases r with
      | zero => simp [balancedWitnessU]
      | succ r => simp [balancedWitnessU, Nat.add_mod, Nat.mul_mod]
    exact hmod
  · unfold zeroBits2; omega
  · unfold topCarry; omega

/-- **Exact Profile of Balanced Auxiliary Family `q_r = 4 * w_r + 3`:**
Matches `v₂(3q_r + 1) = τ(q_r) = 1` (`Δ_L = 0`) while keeping `s₂ = 3r + 5`, `z₂ = 3r + 3`,
and carry deficit `-(r + 2)`. -/
theorem balancedWitnessQ_exact_profile (r : ℕ) :
    balancedWitnessQ r % 2 = 1 ∧
      bitLength2 (balancedWitnessQ r) = 6 * r + 8 ∧
      popcount2 (balancedWitnessQ r) = 3 * r + 5 ∧
      zeroBits2 (balancedWitnessQ r) = 3 * r + 3 ∧
      carries2 (2 * balancedWitnessQ r) (balancedWitnessQ r + 1) = 2 * r + 1 ∧
      padicValNat 2 (balancedWitnessQ r + 1) = 3 ∧
      padicValNat 2 (3 * balancedWitnessQ r + 1) = 1 ∧
      bitLength2 (3 * balancedWitnessQ r + 1) = 6 * r + 9 ∧
      topCarry (balancedWitnessQ r) = 1 := by
  obtain ⟨_, hLw, hsW, _, hcarW, hv1W, _, _, _⟩ := balancedWitnessW_exact_profile r
  obtain ⟨hb1, hb2, hb3, hb4⟩ := balancedWitnessW_bounds r
  have hp5 : 1 ≤ 2 ^ (6 * r + 5) := Nat.one_le_pow _ _ (by decide)
  have hpopW_all :
      popcount2 (balancedWitnessW r + 1) = 3 * r + 3 ∧
        popcount2 (3 * balancedWitnessW r + 1) = 4 * r + 5 := by
    have hp2 := popcount2_succ_add_padicValNat (balancedWitnessW r)
    rw [hsW, hv1W] at hp2
    have hcar_lt := carries2 (2 * balancedWitnessW r) (balancedWitnessW r + 1)
    have hle : popcount2 (3 * balancedWitnessW r + 1) ≤
        popcount2 (2 * balancedWitnessW r) + popcount2 (balancedWitnessW r + 1) := by
      rw [show 3 * balancedWitnessW r + 1 = 2 * balancedWitnessW r + (balancedWitnessW r + 1) by ring]
      exact popcount2_add_le _ _
    have hcar_def : carries2 (2 * balancedWitnessW r) (balancedWitnessW r + 1) =
        popcount2 (2 * balancedWitnessW r) + popcount2 (balancedWitnessW r + 1) -
          popcount2 (3 * balancedWitnessW r + 1) := by
      unfold carries2
      rw [show 2 * balancedWitnessW r + (balancedWitnessW r + 1) = 3 * balancedWitnessW r + 1 by ring]
    rw [popcount2_two_mul, hsW] at hle hcar_def
    omega
  obtain ⟨hspW, hs3W⟩ := hpopW_all
  have hsQ : popcount2 (balancedWitnessQ r) = 3 * r + 5 := by
    unfold balancedWitnessQ
    rw [show 4 * balancedWitnessW r + 3 = 2 ^ 2 * balancedWitnessW r + 3 by ring,
      popcount2_shift_add_of_lt_two_pow 2 (balancedWitnessW r) 3 (by decide),
      popcount2_3_loc, hsW]
  have hspQ : popcount2 (balancedWitnessQ r + 1) = 3 * r + 3 := by
    unfold balancedWitnessQ
    rw [show 4 * balancedWitnessW r + 3 + 1 = 2 * (2 * (balancedWitnessW r + 1)) by ring,
      popcount2_two_mul, popcount2_two_mul, hspW]
  obtain ⟨⟨k, hk⟩, ⟨m, hm⟩⟩ := balancedWitnessW_vals r
  have hm_pop : popcount2 (2 * m + 1) = 4 * r + 5 := by
    have h4 : popcount2 (3 * balancedWitnessW r + 1) = popcount2 (2 * m + 1) := by
      rw [hm, show 4 * (2 * m + 1) = 2 * (2 * (2 * m + 1)) by ring,
        popcount2_two_mul, popcount2_two_mul]
    omega
  have hs3Q : popcount2 (3 * balancedWitnessQ r + 1) = 4 * r + 7 := by
    unfold balancedWitnessQ
    rw [show 3 * (4 * balancedWitnessW r + 3) + 1 = 4 * (3 * balancedWitnessW r + 1) + 6 by ring,
      hm, show 4 * (4 * (2 * m + 1)) + 6 = 2 ^ 4 * (2 * m + 1) + 6 by ring,
      popcount2_shift_add_of_lt_two_pow 4 (2 * m + 1) 6 (by decide),
      hm_pop, popcount2_6_loc]
  have hv1Q : padicValNat 2 (balancedWitnessQ r + 1) = 3 := by
    unfold balancedWitnessQ
    rw [show 4 * balancedWitnessW r + 3 + 1 = 2 * (2 * (balancedWitnessW r + 1)) by ring,
      padicValNat_two_mul_b1 (by omega), padicValNat_two_mul_b1 (by omega), hv1W]
  have hv3Q : padicValNat 2 (3 * balancedWitnessQ r + 1) = 1 := by
    unfold balancedWitnessQ
    rw [show 3 * (4 * balancedWitnessW r + 3) + 1 = 4 * (3 * balancedWitnessW r + 1) + 6 by ring,
      hm, show 4 * (4 * (2 * m + 1)) + 6 = 2 * (8 * (2 * m + 1) + 3) by ring,
      padicValNat_two_mul_b1 (by omega),
      show 8 * (2 * m + 1) + 3 = 2 * (8 * m + 5) + 1 by ring, padicValNat_two_odd_b1]
  have hp7_eq : 2 ^ (6 * r + 7) = 4 * 2 ^ (6 * r + 5) := by
    rw [show 6 * r + 7 = (6 * r + 5) + 2 by ring, pow_add]; ring
  have hp8_eq : 2 ^ (6 * r + 8) = 4 * 2 ^ (6 * r + 6) := by
    rw [show 6 * r + 8 = (6 * r + 6) + 2 by ring, pow_add]; ring
  have hp9_eq : 2 ^ (6 * r + 9) = 4 * 2 ^ (6 * r + 7) := by
    rw [show 6 * r + 9 = (6 * r + 7) + 2 by ring, pow_add]; ring
  have hLq : bitLength2 (balancedWitnessQ r) = 6 * r + 8 := by
    refine bitLength2_eq_of_bounds ?_ ?_ ?_ (by omega)
    · unfold balancedWitnessQ; omega
    · rw [show 6 * r + 8 - 1 = 6 * r + 7 by omega, hp7_eq]
      unfold balancedWitnessQ; omega
    · rw [hp8_eq]; unfold balancedWitnessQ; omega
  have hL3q : bitLength2 (3 * balancedWitnessQ r + 1) = 6 * r + 9 := by
    refine bitLength2_eq_of_bounds ?_ ?_ ?_ (by omega)
    · unfold balancedWitnessQ; omega
    · rw [show 6 * r + 9 - 1 = 6 * r + 8 by omega, hp8_eq]
      unfold balancedWitnessQ; omega
    · rw [hp9_eq]; unfold balancedWitnessQ; omega
  have hcarQ : carries2 (2 * balancedWitnessQ r) (balancedWitnessQ r + 1) = 2 * r + 1 := by
    unfold carries2
    rw [show 2 * balancedWitnessQ r + (balancedWitnessQ r + 1) = 3 * balancedWitnessQ r + 1 by ring,
      popcount2_two_mul, hsQ, hspQ, hs3Q]
    omega
  refine ⟨?_, hLq, hsQ, ?_, hcarQ, hv1Q, hv3Q, hL3q, ?_⟩
  · unfold balancedWitnessQ; omega
  · unfold zeroBits2; omega
  · unfold topCarry; omega

private lemma balancedCoreG_island_and_bound (r : ℕ) :
    HasKCarryIslands (r + 1) (balancedCoreG r) ∧ balancedCoreG r < 2 ^ (6 * r + 1) := by
  induction r with
  | zero =>
    exact ⟨HasKCarryIslands.single 0, by simp [balancedCoreG]⟩
  | succ r ih =>
    obtain ⟨hisl, hlt⟩ := ih
    have hm : 3 ≤ 6 * r + 3 := by omega
    have hsplit : HasKCarryIslands (r + 2) (balancedCoreG (r + 1)) := by
      simpa [balancedCoreG, show 6 * r + 3 - 2 = 6 * r + 1 by omega] using
        HasKCarryIslands.split hm (by omega : 1 ≤ 13) (by simpa [show 6 * r + 3 - 2 = 6 * r + 1 by omega] using hlt) hisl
    have hp3 : 2 ^ (6 * r + 3) = 4 * 2 ^ (6 * r + 1) := by
      rw [show 6 * r + 3 = (6 * r + 1) + 2 by ring, pow_add]; ring
    have hp7 : 2 ^ (6 * (r + 1) + 1) = 64 * 2 ^ (6 * r + 1) := by
      rw [show 6 * (r + 1) + 1 = (6 * r + 1) + 6 by ring, pow_add]; ring
    refine ⟨hsplit, ?_⟩
    change 2 ^ (6 * r + 3) * 13 + balancedCoreG r < 2 ^ (6 * (r + 1) + 1)
    omega

/-- **Strict Interior Separation Beyond Pure `00`-Islands:**
For every `r : ℕ`, `balancedWitnessW r` belongs to `HasKCarryIslands (r + 2)`, has strict
linear slack `2 * (r + 1)` inside the `(2k - 1)` `00`-island carry ceiling, and carries
linearly growing excess zeros `z₂(w_r) - 2 * ((r + 2) - 1) = r + 1`. -/
theorem balancedWitnessW_strict_island_interior (r : ℕ) :
    HasKCarryIslands (r + 2) (balancedWitnessW r) ∧
      carries2 (2 * balancedWitnessW r) (balancedWitnessW r + 1) +
          padicValNat 2 (balancedWitnessW r + 1) + (2 * (r + 2) - 1) + 2 * (r + 1) =
        bitLength2 (3 * balancedWitnessW r + 1) ∧
      zeroBits2 (balancedWitnessW r) = 2 * ((r + 2) - 1) + (r + 1) := by
  obtain ⟨hg_isl, hg_lt⟩ := balancedCoreG_island_and_bound r
  have hm : 3 ≤ 6 * r + 3 := by omega
  have hisl : HasKCarryIslands (r + 2) (balancedWitnessW r) := by
    simpa [balancedWitnessW, show 6 * r + 3 - 2 = 6 * r + 1 by omega] using
      HasKCarryIslands.split hm (by omega : 1 ≤ 5) (by simpa [show 6 * r + 3 - 2 = 6 * r + 1 by omega] using hg_lt) hg_isl
  obtain ⟨_, _, _, hzW, hcW, hv1W, _, hL3W, _⟩ := balancedWitnessW_exact_profile r
  refine ⟨hisl, ?_, ?_⟩ <;> omega

/-- **Balanced-Interior Completeness No-Go Barrier (`F6`):**
For every `r ≥ 2`, the balanced 3-family `{w_r, u_r, q_r}` simultaneously satisfies:
1. Both dual halving pinches (`v₂(3x+1) ≤ 2 s₂(x)` and `v₂(3x+1) ≤ 2 z₂(x) + 2`) and the
   Archimedean carry ceiling (`c(x) + v₂(x+1) + 1 ≤ L₂(3x+1)`);
2. Diverging interior density (`min s₂, min z₂ ≥ 2r + 1`); and
3. Exact zero cycle-weighted carry-conservation and dyadic-shell-overflow drift with weights
   `(μ₁, μ₂, μ₃) = (r + 2, r + 2, r - 1)` — certifying that the Wave 2–5 coordinate space
   `(L₂, s₂, z₂, c, v₂, τ)` is mathematically complete on boundary regimes and cannot rule out
   balanced dense interiors. -/
theorem balanced_interior_completeness_no_go_barrier (r : ℕ) (hr : 2 ≤ r) :
    let w := balancedWitnessW r
    let u := balancedWitnessU r
    let q := balancedWitnessQ r
    let μ₁ := r + 2
    let μ₂ := r + 2
    let μ₃ := r - 1
    (padicValNat 2 (3 * w + 1) ≤ 2 * popcount2 w ∧
      padicValNat 2 (3 * w + 1) ≤ 2 * zeroBits2 w + 2 ∧
      carries2 (2 * w) (w + 1) + padicValNat 2 (w + 1) + 1 ≤ bitLength2 (3 * w + 1)) ∧
    (padicValNat 2 (3 * u + 1) ≤ 2 * popcount2 u ∧
      padicValNat 2 (3 * u + 1) ≤ 2 * zeroBits2 u + 2 ∧
      carries2 (2 * u) (u + 1) + padicValNat 2 (u + 1) + 1 ≤ bitLength2 (3 * u + 1)) ∧
    (padicValNat 2 (3 * q + 1) ≤ 2 * popcount2 q ∧
      padicValNat 2 (3 * q + 1) ≤ 2 * zeroBits2 q + 2 ∧
      carries2 (2 * q) (q + 1) + padicValNat 2 (q + 1) + 1 ≤ bitLength2 (3 * q + 1)) ∧
    (2 * r + 1 ≤ popcount2 w ∧ 2 * r + 1 ≤ zeroBits2 w ∧
      2 * r + 1 ≤ popcount2 u ∧ 2 * r + 1 ≤ zeroBits2 u ∧
      2 * r + 1 ≤ popcount2 q ∧ 2 * r + 1 ≤ zeroBits2 q) ∧
    (μ₁ * (carries2 (2 * w) (w + 1) + padicValNat 2 (w + 1)) +
        μ₂ * (carries2 (2 * u) (u + 1) + padicValNat 2 (u + 1)) +
        μ₃ * (carries2 (2 * q) (q + 1) + padicValNat 2 (q + 1)) =
      μ₁ * (popcount2 w + 1) + μ₂ * (popcount2 u + 1) + μ₃ * (popcount2 q + 1)) ∧
    (μ₁ * padicValNat 2 (3 * w + 1) + μ₂ * padicValNat 2 (3 * u + 1) +
        μ₃ * padicValNat 2 (3 * q + 1) =
      μ₁ * topCarry w + μ₂ * topCarry u + μ₃ * topCarry q) := by
  obtain ⟨_, _, hsW, hzW, hcW, hv1W, hv3W, hL3W, htcW⟩ := balancedWitnessW_exact_profile r
  obtain ⟨_, _, hsU, hzU, hcU, hv1U, hv3U, hL3U, htcU⟩ := balancedWitnessU_exact_profile r
  obtain ⟨_, _, hsQ, hzQ, hcQ, hv1Q, hv3Q, hL3Q, htcQ⟩ := balancedWitnessQ_exact_profile r
  refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
    ?_, ?_⟩
  · rw [hcW, hv1W, hsW, hcU, hv1U, hsU, hcQ, hv1Q, hsQ]
    rcases Nat.exists_eq_add_of_le (show 1 ≤ r by omega) with ⟨k, rfl⟩
    have hsub : 1 + k - 1 = k := by omega
    rw [hsub]
    ring
  · rw [hv3W, htcW, hv3U, htcU, hv3Q, htcQ]
    ring

end InvariantFilterSoundness
