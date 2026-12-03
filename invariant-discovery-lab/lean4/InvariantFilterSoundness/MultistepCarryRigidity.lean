/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import InvariantFilterSoundness.SyracuseCarryConservation

/-!
# Wave-3 Track `W3A`: Multi-Step Syracuse Carry Rigidity (`C_min(3) = 5`)

Formalises the exact binary carry obstruction explaining the Wave-3 super-linear jump
`C_min(1) = 1`, `C_min(2) = 2`, **`C_min(3) = 5`** (`n₀ = 7`):

1. **Odd Preservation (`syracuseOdd_pos_and_odd`):**
   `1 ≤ syracuseOdd n` and `syracuseOdd n % 2 = 1` for every `n : ℕ`.
2. **Mod-8 Carry Formulas (`carries_eight_mul_add_three_decomposition`,
   `carries_eight_mul_add_seven_reduction`):**
   Exact carry identities on `8y + 3` and `8y + 7`.
3. **Carry Gap `≠ 2` (`odd_step_carries_one_or_ge_three`, `fibbinary_mul_three_carries_ne_one`):**
   Every odd integer `n = 2k + 1` satisfies `carries₂(2n, n + 1) = 1` or `3 ≤ carries₂(2n, n + 1)`.
4. **Exact 3-Step Rigidity Jump (`double_unit_carry_forces_sum_ge_five`, `three_step_carry_five_witness_seven`):**
   Every odd `n₀ ≥ 3` obeys `c₀ + c₁ + c₂ ≥ 5`, with equality attained at `n₀ = 7`.
5. **Fermat-Sparse Step-1 Contrast (`fermat_sparse_chain_carry_sum_identity`):**
   Every `2 ^ (2 * k) + 1` (`k ≥ 2`) has single-step carry `1`, separating bounded-1 expectations
   from the universal 3-step rigidity bound `≥ 5`.
-/

namespace InvariantFilterSoundness

private lemma padicValNat_two_of_odd {x : ℕ} (hx : x % 2 = 1) : padicValNat 2 x = 0 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd (by omega)

private lemma padicValNat_two_mul_local {k : ℕ} (hk : k ≠ 0) :
    padicValNat 2 (2 * k) = padicValNat 2 k + 1 := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def]
  have h2ne1 : (2 : ℕ) ≠ 1 := by decide
  have hmul_ne : 2 * k ≠ 0 := by omega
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

private lemma padicValNat_two_pow_mul_odd {a m : ℕ} (hm : m % 2 = 1) :
    padicValNat 2 (2 ^ a * m) = a := by
  induction a with
  | zero => simp [padicValNat_two_of_odd hm]
  | succ a ih =>
    have hne : 2 ^ a * m ≠ 0 := Nat.mul_ne_zero (by positivity) (by omega)
    rw [pow_succ', mul_assoc, padicValNat_two_mul_local hne, ih]

/-- For every `n : ℕ`, `syracuseOdd n` is strictly positive and odd. -/
theorem syracuseOdd_pos_and_odd (n : ℕ) : 1 ≤ syracuseOdd n ∧ syracuseOdd n % 2 = 1 := by
  unfold syracuseOdd
  set v := padicValNat 2 (3 * n + 1)
  have hne : 3 * n + 1 ≠ 0 := by omega
  have hdvd : 2 ^ v ∣ 3 * n + 1 := by
    change 2 ^ padicValNat 2 (3 * n + 1) ∣ 3 * n + 1
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide) hne).mpr le_rfl
  have hmul : 2 ^ v * ((3 * n + 1) / 2 ^ v) = 3 * n + 1 := Nat.mul_div_cancel' hdvd
  have hpos : 1 ≤ (3 * n + 1) / 2 ^ v :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by positivity)
  have hodd : ((3 * n + 1) / 2 ^ v) % 2 = 1 := by
    by_contra heven
    have h2 : 2 ∣ (3 * n + 1) / 2 ^ v := by omega
    rcases h2 with ⟨r, hr⟩
    have hd2 : 2 ^ (v + 1) ∣ 3 * n + 1 := ⟨r, by rw [← hmul, hr, pow_succ]; ring⟩
    have hle : v + 1 ≤ multiplicity 2 (3 * n + 1) :=
      (Nat.pow_dvd_iff_le_multiplicity (by decide) hne).mp hd2
    have hv : v = multiplicity 2 (3 * n + 1) := by
      simpa [v] using Nat.padicValNat_def
    omega
  exact ⟨hpos, hodd⟩

/-- Exact computation of `syracuseOdd` when `3 * n + 1 = 2 ^ a * m` with `m` odd. -/
private lemma syracuseOdd_eq_of_eq {n a m : ℕ} (hm : m % 2 = 1) (heq : 3 * n + 1 = 2 ^ a * m) :
    syracuseOdd n = m := by
  unfold syracuseOdd
  rw [heq, padicValNat_two_pow_mul_odd hm]
  exact Nat.mul_div_right m (by positivity)

/-- Exact binary carry decomposition on `n = 8 * y + 3`:
`carries₂(2 * (8y + 3), 8y + 4) = carries₂(2y, y) + v₂(3y + 1) + 1`. -/
theorem carries_eight_mul_add_three_decomposition (y : ℕ) :
    carries2 (2 * (8 * y + 3)) (8 * y + 4) =
      carries2 (2 * y) y + padicValNat 2 (3 * y + 1) + 1 := by
  unfold carries2
  have ha : popcount2 (2 * (8 * y + 3)) = popcount2 y + 2 := by
    rw [popcount2_two_mul, show 8 * y + 3 = 2 * (2 * (2 * y) + 1) + 1 by ring,
      popcount2_two_mul_add_one, popcount2_two_mul_add_one, popcount2_two_mul]
  have hb : popcount2 (8 * y + 4) = popcount2 y + 1 := by
    rw [show 8 * y + 4 = 2 * (2 * (2 * y + 1)) by ring,
      popcount2_two_mul, popcount2_two_mul, popcount2_two_mul_add_one]
  have hab : popcount2 (2 * (8 * y + 3) + (8 * y + 4)) = popcount2 (3 * y + 1) + 1 := by
    rw [show 2 * (8 * y + 3) + (8 * y + 4) = 2 * (2 * (2 * (3 * y + 1)) + 1) by ring,
      popcount2_two_mul, popcount2_two_mul_add_one, popcount2_two_mul]
  have hle8 := popcount2_add_le (2 * (8 * y + 3)) (8 * y + 4)
  rw [ha, hb, hab] at hle8
  have h2y : popcount2 (2 * y) = popcount2 y := popcount2_two_mul y
  have hsucc := popcount2_succ_add_padicValNat (3 * y)
  have h3y_le := popcount2_add_le (2 * y) y
  have h23 : 2 * y + y = 3 * y := by ring
  rw [h23] at h3y_le
  rw [ha, hb, hab, h23]
  have h2y' : popcount2 (2 * y) = popcount2 y := popcount2_two_mul y
  rw [h2y] at h3y_le
  rw [h2y']
  omega

/-- Exact binary carry reduction on `n = 8 * y + 7`:
`carries₂(2 * (8y + 7), 8y + 8) = carries₂(2 * (2y + 1), 2y + 2)`. -/
theorem carries_eight_mul_add_seven_reduction (y : ℕ) :
    carries2 (2 * (8 * y + 7)) (8 * y + 8) = carries2 (2 * (2 * y + 1)) (2 * y + 2) := by
  unfold carries2
  have ha1 : popcount2 (2 * (8 * y + 7)) = popcount2 (2 * y + 1) + 2 := by
    rw [popcount2_two_mul, show 8 * y + 7 = 2 * (2 * (2 * y + 1) + 1) + 1 by ring,
      popcount2_two_mul_add_one, popcount2_two_mul_add_one]
  have ha2 : popcount2 (2 * (2 * y + 1)) = popcount2 (2 * y + 1) := popcount2_two_mul _
  have hb1 : popcount2 (8 * y + 8) = popcount2 (2 * y + 2) := by
    rw [show 8 * y + 8 = 2 * (2 * (2 * y + 2)) by ring, popcount2_two_mul, popcount2_two_mul]
  have hs1 : popcount2 (2 * (8 * y + 7) + (8 * y + 8)) = popcount2 (3 * (2 * y + 1) + 1) + 2 := by
    rw [show 2 * (8 * y + 7) + (8 * y + 8) = 2 * (2 * (2 * (3 * y + 2) + 1) + 1) by ring,
      popcount2_two_mul, popcount2_two_mul_add_one, popcount2_two_mul_add_one,
      show 3 * (2 * y + 1) + 1 = 2 * (3 * y + 2) by ring, popcount2_two_mul]
  have hs2 : 2 * (2 * y + 1) + (2 * y + 2) = 3 * (2 * y + 1) + 1 := by ring
  rw [ha1, ha2, hb1, hs1, hs2]
  have hle : popcount2 (3 * (2 * y + 1) + 1) ≤ popcount2 (2 * (2 * y + 1)) + popcount2 (2 * y + 2) := by
    rw [← hs2]
    exact popcount2_add_le _ _
  rw [ha2] at hle
  omega

private lemma popcount2_succ_le (x : ℕ) : popcount2 (x + 1) ≤ popcount2 x + 1 := by
  have h := popcount2_succ_add_padicValNat x
  omega

private lemma popcount2_even_succ_le (k : ℕ) : popcount2 (2 * k + 2) ≤ popcount2 (2 * k + 1) := by
  have hsucc := popcount2_succ_add_padicValNat (2 * k + 1)
  rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring] at hsucc
  have h2dvd : 2 ^ 1 ∣ 2 * k + 2 := ⟨k + 1, by ring⟩
  have hne : 2 * k + 2 ≠ 0 := by omega
  have hge1 : 1 ≤ multiplicity 2 (2 * k + 2) :=
    (Nat.pow_dvd_iff_le_multiplicity (by decide) hne).mp h2dvd
  have hv : 1 ≤ padicValNat 2 (2 * k + 2) := by rw [Nat.padicValNat_def]; exact hge1
  omega

/-- No natural number `y` can produce exactly `1` carry in `2 * y + y` (`carries₂(2y, y) ≠ 1`). -/
theorem fibbinary_mul_three_carries_ne_one :
    ∀ y : ℕ, carries2 (2 * y) y = 0 ∨ 2 ≤ carries2 (2 * y) y := by
  intro y
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    rcases Nat.even_or_odd' y with ⟨k, rfl | rfl⟩
    · rcases eq_or_ne k 0 with rfl | hk
      · left; simp [carries2]
      · have ihk := ih k (by omega)
        have h2 : carries2 (2 * (2 * k)) (2 * k) = carries2 (2 * k) k := by
          unfold carries2
          rw [show 2 * (2 * k) + 2 * k = 2 * (2 * k + k) by ring,
            popcount2_two_mul, popcount2_two_mul, popcount2_two_mul]
        rw [h2]
        exact ihk
    · rcases Nat.even_or_odd' k with ⟨z, rfl | rfl⟩
      · have ihz := ih z (by omega)
        have heq : carries2 (2 * (2 * (2 * z) + 1)) (2 * (2 * z) + 1) = carries2 (2 * z) z := by
          unfold carries2
          have ha : popcount2 (2 * (2 * (2 * z) + 1)) = popcount2 z + 1 := by
            rw [popcount2_two_mul, popcount2_two_mul_add_one, popcount2_two_mul]
          have hb : popcount2 (2 * (2 * z) + 1) = popcount2 z + 1 := by
            rw [popcount2_two_mul_add_one, popcount2_two_mul]
          have hab : popcount2 (2 * (2 * (2 * z) + 1) + (2 * (2 * z) + 1)) =
              popcount2 (2 * z + z) + 2 := by
            rw [show 2 * (2 * (2 * z) + 1) + (2 * (2 * z) + 1) =
                2 * (2 * (2 * z + z) + 1) + 1 by ring,
              popcount2_two_mul_add_one, popcount2_two_mul_add_one]
          have h2z : popcount2 (2 * z) = popcount2 z := popcount2_two_mul z
          have hle := popcount2_add_le (2 * z) z
          rw [ha, hb, hab, h2z]
          rw [h2z] at hle
          omega
        rw [heq]
        exact ihz
      · right
        have hy : 2 * (2 * z + 1) + 1 = 4 * z + 3 := by ring
        rw [hy]
        unfold carries2
        have ha : popcount2 (2 * (4 * z + 3)) = popcount2 z + 2 := by
          rw [popcount2_two_mul, show 4 * z + 3 = 2 * (2 * z + 1) + 1 by ring,
            popcount2_two_mul_add_one, popcount2_two_mul_add_one]
        have hb : popcount2 (4 * z + 3) = popcount2 z + 2 := by
          rw [show 4 * z + 3 = 2 * (2 * z + 1) + 1 by ring,
            popcount2_two_mul_add_one, popcount2_two_mul_add_one]
        have hab : popcount2 (2 * (4 * z + 3) + (4 * z + 3)) = popcount2 (3 * z + 2) + 1 := by
          rw [show 2 * (4 * z + 3) + (4 * z + 3) = 2 * (2 * (3 * z + 2)) + 1 by ring,
            popcount2_two_mul_add_one, popcount2_two_mul]
        have hbound : popcount2 (3 * z + 2) ≤ 2 * popcount2 z + 1 := by
          rcases Nat.even_or_odd' z with ⟨w, rfl | rfl⟩
          · rw [show 3 * (2 * w) + 2 = 2 * (3 * w + 1) by ring, popcount2_two_mul]
            have h1 := popcount2_succ_le (3 * w)
            have h2 := popcount2_add_le (2 * w) w
            rw [show 2 * w + w = 3 * w by ring, popcount2_two_mul w] at h2
            rw [popcount2_two_mul w]
            omega
          · have h32 : 3 * (2 * w + 1) + 2 = 2 * (2 * w + 1) + (2 * (w + 1) + 1) := by ring
            have hadd := popcount2_add_le (2 * (2 * w + 1)) (2 * (w + 1) + 1)
            rw [← h32] at hadd
            have hp1 : popcount2 (2 * (2 * w + 1)) = popcount2 w + 1 := by
              rw [popcount2_two_mul, popcount2_two_mul_add_one]
            have hp2 : popcount2 (2 * (w + 1) + 1) = popcount2 (w + 1) + 1 :=
              popcount2_two_mul_add_one _
            have hp3 : popcount2 (w + 1) ≤ popcount2 w + 1 := popcount2_succ_le w
            have hpz : popcount2 (2 * w + 1) = popcount2 w + 1 := popcount2_two_mul_add_one w
            omega
        rw [ha, hb, hab]
        omega

/-- **Zero Gap at Value `2`:**
Every odd integer `n = 2 * k + 1` incurs either `1` carry or at least `3` carries (`≠ 2`). -/
theorem odd_step_carries_one_or_ge_three :
    ∀ k : ℕ, carries2 (2 * (2 * k + 1)) (2 * k + 2) = 1 ∨
      3 ≤ carries2 (2 * (2 * k + 1)) (2 * k + 2) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.even_or_odd' k with ⟨y, rfl | rfl⟩
    · -- `2 * (2 * y) + 1 = 4 * y + 1`
      have hdec := carries_four_mul_add_one_decomposition y
      rw [show 2 * (2 * y) + 1 = 4 * y + 1 by ring, show 2 * (2 * y) + 2 = 4 * y + 2 by ring]
      rcases fibbinary_mul_three_carries_ne_one y with hy0 | hy2
      · rcases Nat.even_or_odd' y with ⟨z, rfl | rfl⟩
        · have hv0 : padicValNat 2 (3 * (2 * z) + 1) = 0 := padicValNat_two_of_odd (by omega)
          left; omega
        · have hodd_y : 2 ∣ 3 * (2 * z + 1) + 1 := ⟨3 * z + 2, by ring⟩
          have hne : 3 * (2 * z + 1) + 1 ≠ 0 := by omega
          have hv1 : 1 ≤ padicValNat 2 (3 * (2 * z + 1) + 1) := by
            rw [Nat.padicValNat_def]
            exact (Nat.pow_dvd_iff_le_multiplicity (by decide) hne).mp (by simpa using hodd_y)
          rcases Nat.even_or_odd' z with ⟨w, rfl | rfl⟩
          · -- `y = 4*w + 1`, so `3*y + 1 = 12*w + 4 = 4*(3*w + 1)` -> `v2 ≥ 2`!
            have hd4 : 2 ^ 2 ∣ 3 * (2 * (2 * w) + 1) + 1 := ⟨3 * w + 1, by ring⟩
            have hv2 : 2 ≤ padicValNat 2 (3 * (2 * (2 * w) + 1) + 1) := by
              rw [Nat.padicValNat_def]
              exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp hd4
            right; omega
          · -- `y = 4*w + 3` contradicts `hy0`!
            have hy43 : carries2 (2 * (4 * w + 3)) (4 * w + 3) = 0 ∨
                2 ≤ carries2 (2 * (4 * w + 3)) (4 * w + 3) :=
              fibbinary_mul_three_carries_ne_one (4 * w + 3)
            -- Even simpler: `2*(2*(2w+1)+1) = 2*(4w+3)`, wait `carries2 (2*(4w+3)) (4w+3) >= 2` via direct computation:
            exfalso
            have h3z := hy0
            rw [show 2 * (2 * w + 1) + 1 = 4 * w + 3 by ring] at h3z
            unfold carries2 at h3z
            have ha : popcount2 (2 * (4 * w + 3)) = popcount2 w + 2 := by
              rw [popcount2_two_mul, show 4 * w + 3 = 2 * (2 * w + 1) + 1 by ring,
                popcount2_two_mul_add_one, popcount2_two_mul_add_one]
            have hb : popcount2 (4 * w + 3) = popcount2 w + 2 := by
              rw [show 4 * w + 3 = 2 * (2 * w + 1) + 1 by ring,
                popcount2_two_mul_add_one, popcount2_two_mul_add_one]
            have hab : popcount2 (2 * (4 * w + 3) + (4 * w + 3)) = popcount2 (3 * w + 2) + 1 := by
              rw [show 2 * (4 * w + 3) + (4 * w + 3) = 2 * (2 * (3 * w + 2)) + 1 by ring,
                popcount2_two_mul_add_one, popcount2_two_mul]
            have hbound : popcount2 (3 * w + 2) ≤ 2 * popcount2 w + 1 := by
              rcases Nat.even_or_odd' w with ⟨u, rfl | rfl⟩
              · rw [show 3 * (2 * u) + 2 = 2 * (3 * u + 1) by ring, popcount2_two_mul, popcount2_two_mul u]
                have h1 := popcount2_succ_le (3 * u)
                have h2 := popcount2_add_le (2 * u) u
                rw [show 2 * u + u = 3 * u by ring, popcount2_two_mul u] at h2
                omega
              · have h32 : 3 * (2 * u + 1) + 2 = 2 * (2 * u + 1) + (2 * (u + 1) + 1) := by ring
                have hadd := popcount2_add_le (2 * (2 * u + 1)) (2 * (u + 1) + 1)
                rw [← h32] at hadd
                have hp1 : popcount2 (2 * (2 * u + 1)) = popcount2 u + 1 := by
                  rw [popcount2_two_mul, popcount2_two_mul_add_one]
                have hp2 : popcount2 (2 * (u + 1) + 1) = popcount2 (u + 1) + 1 :=
                  popcount2_two_mul_add_one _
                have hp3 := popcount2_succ_le u
                have hpz : popcount2 (2 * u + 1) = popcount2 u + 1 := popcount2_two_mul_add_one u
                omega
            rw [ha, hb, hab] at h3z
            omega
      · right; omega
    · rcases Nat.even_or_odd' y with ⟨z, rfl | rfl⟩
      · -- `2 * (2 * (2 * z) + 1) + 1 = 8 * z + 3`
        have hdec := carries_eight_mul_add_three_decomposition z
        rw [show 2 * (2 * (2 * z) + 1) + 1 = 8 * z + 3 by ring,
          show 2 * (2 * (2 * z) + 1) + 2 = 8 * z + 4 by ring]
        rcases fibbinary_mul_three_carries_ne_one z with hz0 | hz2
        · rcases Nat.even_or_odd' z with ⟨u, rfl | rfl⟩
          · have hv0 : padicValNat 2 (3 * (2 * u) + 1) = 0 := padicValNat_two_of_odd (by omega)
            left; omega
          · rcases Nat.even_or_odd' u with ⟨w, rfl | rfl⟩
            · have hd4 : 2 ^ 2 ∣ 3 * (2 * (2 * w) + 1) + 1 := ⟨3 * w + 1, by ring⟩
              have hv2 : 2 ≤ padicValNat 2 (3 * (2 * (2 * w) + 1) + 1) := by
                rw [Nat.padicValNat_def]
                exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp hd4
              right; omega
            · exfalso
              -- `z = 4*w + 3` cannot have `carries2 (2*z) z = 0`!
              have h3z := hz0
              rw [show 2 * (2 * w + 1) + 1 = 4 * w + 3 by ring] at h3z
              unfold carries2 at h3z
              have ha : popcount2 (2 * (4 * w + 3)) = popcount2 w + 2 := by
                rw [popcount2_two_mul, show 4 * w + 3 = 2 * (2 * w + 1) + 1 by ring,
                  popcount2_two_mul_add_one, popcount2_two_mul_add_one]
              have hb : popcount2 (4 * w + 3) = popcount2 w + 2 := by
                rw [show 4 * w + 3 = 2 * (2 * w + 1) + 1 by ring,
                  popcount2_two_mul_add_one, popcount2_two_mul_add_one]
              have hab : popcount2 (2 * (4 * w + 3) + (4 * w + 3)) = popcount2 (3 * w + 2) + 1 := by
                rw [show 2 * (4 * w + 3) + (4 * w + 3) = 2 * (2 * (3 * w + 2)) + 1 by ring,
                  popcount2_two_mul_add_one, popcount2_two_mul]
              have hbound : popcount2 (3 * w + 2) ≤ 2 * popcount2 w + 1 := by
                rcases Nat.even_or_odd' w with ⟨v, rfl | rfl⟩
                · rw [show 3 * (2 * v) + 2 = 2 * (3 * v + 1) by ring, popcount2_two_mul, popcount2_two_mul v]
                  have h1 := popcount2_succ_le (3 * v)
                  have h2 := popcount2_add_le (2 * v) v
                  rw [show 2 * v + v = 3 * v by ring, popcount2_two_mul v] at h2
                  omega
                · have h32 : 3 * (2 * v + 1) + 2 = 2 * (2 * v + 1) + (2 * (v + 1) + 1) := by ring
                  have hadd := popcount2_add_le (2 * (2 * v + 1)) (2 * (v + 1) + 1)
                  rw [← h32] at hadd
                  have hp1 : popcount2 (2 * (2 * v + 1)) = popcount2 v + 1 := by
                    rw [popcount2_two_mul, popcount2_two_mul_add_one]
                  have hp2 : popcount2 (2 * (v + 1) + 1) = popcount2 (v + 1) + 1 :=
                    popcount2_two_mul_add_one _
                  have hp3 := popcount2_succ_le v
                  have hpz : popcount2 (2 * v + 1) = popcount2 v + 1 := popcount2_two_mul_add_one v
                  omega
              rw [ha, hb, hab] at h3z
              omega
        · right; omega
      · -- `2 * (2 * (2 * z + 1) + 1) + 1 = 8 * z + 7`
        have hred := carries_eight_mul_add_seven_reduction z
        rw [show 2 * (2 * (2 * z + 1) + 1) + 1 = 8 * z + 7 by ring,
          show 2 * (2 * (2 * z + 1) + 1) + 2 = 8 * z + 8 by ring, hred]
        exact ih z (by omega)

/-- Every odd Syracuse step incurs at least `1` binary `+1` carry (`c(n) ≥ 1`). -/
theorem odd_step_carries_pos (k : ℕ) :
    1 ≤ carries2 (2 * (2 * k + 1)) (2 * k + 2) := by
  rcases odd_step_carries_one_or_ge_three k with h1 | h3 <;> omega

/-- Every 2-step odd Syracuse trajectory incurs at least `2` total binary carries. -/
theorem two_step_carries_ge_two (k : ℕ) :
    2 ≤ carries2 (2 * (2 * k + 1)) (2 * k + 2) +
      carries2 (2 * syracuseOdd (2 * k + 1)) (syracuseOdd (2 * k + 1) + 1) := by
  have h1 := odd_step_carries_pos k
  obtain ⟨hpos, hodd⟩ := syracuseOdd_pos_and_odd (2 * k + 1)
  have hodd_repr : syracuseOdd (2 * k + 1) = 2 * (syracuseOdd (2 * k + 1) / 2) + 1 := by omega
  have h2 := odd_step_carries_pos (syracuseOdd (2 * k + 1) / 2)
  rw [← hodd_repr] at h2
  rw [show 2 * (syracuseOdd (2 * k + 1) / 2) + 2 = syracuseOdd (2 * k + 1) + 1 by omega] at h2
  omega

private lemma carries_odd_step_aux {n : ℕ} (hn : n % 2 = 1) :
    carries2 (2 * n) (n + 1) = 1 ∨ 3 ≤ carries2 (2 * n) (n + 1) := by
  have hrep : n = 2 * (n / 2) + 1 := by omega
  have hrep2 : n + 1 = 2 * (n / 2) + 2 := by omega
  have hc : carries2 (2 * n) (n + 1) =
      carries2 (2 * (2 * (n / 2) + 1)) (2 * (n / 2) + 2) := by
    rw [← hrep, ← hrep2]
  rw [hc]
  exact odd_step_carries_one_or_ge_three (n / 2)

/-- No integer `8 * z + 7` can emit unit carries `(1, 1)` on two consecutive odd Syracuse steps. -/
theorem mod_eight_seven_no_double_unit_carry :
    ∀ z : ℕ, ¬ (carries2 (2 * (8 * z + 7)) (8 * z + 8) = 1 ∧
      carries2 (2 * syracuseOdd (8 * z + 7)) (syracuseOdd (8 * z + 7) + 1) = 1) := by
  intro z
  induction z using Nat.strong_induction_on with
  | ind z ih =>
    intro ⟨hc0, hc1⟩
    have hsyr : syracuseOdd (8 * z + 7) = 12 * z + 11 :=
      syracuseOdd_eq_of_eq (a := 1) (m := 12 * z + 11) (by omega) (by ring)
    rw [hsyr] at hc1
    rcases Nat.even_or_odd' z with ⟨w, rfl | rfl⟩
    · -- `z = 2 * w`: `8 * (2 * w) + 7 = 16 * w + 7`, `syracuseOdd = 24 * w + 11 = 8 * (3 * w + 1) + 3`
      have h0 : carries2 (2 * (4 * w + 1)) (4 * w + 2) = 1 := by
        have hred := carries_eight_mul_add_seven_reduction (2 * w)
        rw [show 2 * (2 * w) + 1 = 4 * w + 1 by ring,
          show 2 * (2 * w) + 2 = 4 * w + 2 by ring] at hred
        rw [← hred]
        exact hc0
      have h0_dec := carries_four_mul_add_one_decomposition w
      have hv0 : padicValNat 2 (3 * w + 1) = 0 := by omega
      have h3w1_odd : (3 * w + 1) % 2 = 1 := by
        by_contra hev
        have hd : 2 ∣ 3 * w + 1 := by omega
        have hv1 : 1 ≤ multiplicity 2 (3 * w + 1) :=
          (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp (by simpa using hd)
        rw [Nat.padicValNat_def] at hv0
        omega
      have hc1' : carries2 (2 * (8 * (3 * w + 1) + 3)) (8 * (3 * w + 1) + 4) = 1 := by
        simpa [show 8 * (3 * w + 1) + 3 = 12 * (2 * w) + 11 by ring,
          show 8 * (3 * w + 1) + 4 = 12 * (2 * w) + 11 + 1 by ring] using hc1
      have h1_dec := carries_eight_mul_add_three_decomposition (3 * w + 1)
      have hd2 : 2 ∣ 3 * (3 * w + 1) + 1 := by omega
      have hv_next : 1 ≤ padicValNat 2 (3 * (3 * w + 1) + 1) := by
        rw [Nat.padicValNat_def]
        exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp (by simpa using hd2)
      omega
    · -- `z = 2 * w + 1`: splits by `w = 2 * u` vs `w = 2 * u + 1`
      rcases Nat.even_or_odd' w with ⟨u, rfl | rfl⟩
      · have h0 : carries2 (2 * (8 * u + 3)) (8 * u + 4) = 1 := by
          have hred := carries_eight_mul_add_seven_reduction (2 * (2 * u) + 1)
          rw [show 2 * (2 * (2 * u) + 1) + 1 = 8 * u + 3 by ring,
            show 2 * (2 * (2 * u) + 1) + 2 = 8 * u + 4 by ring] at hred
          omega
        have h0_dec := carries_eight_mul_add_three_decomposition u
        have hu_even : u % 2 = 0 := by
          by_contra huo
          have hd : 2 ∣ 3 * u + 1 := by omega
          have hv1 : 1 ≤ padicValNat 2 (3 * u + 1) := by
            rw [Nat.padicValNat_def]
            exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp (by simpa using hd)
          omega
        have h_next : carries2 (2 * (12 * (2 * (2 * u) + 1) + 11))
            (12 * (2 * (2 * u) + 1) + 11 + 1) =
            carries2 (2 * (4 * (3 * u + 1) + 1)) (4 * (3 * u + 1) + 2) := by
          have hred := carries_eight_mul_add_seven_reduction (6 * u + 2)
          rw [show 8 * (6 * u + 2) + 7 = 12 * (2 * (2 * u) + 1) + 11 by ring,
            show 8 * (6 * u + 2) + 8 = 12 * (2 * (2 * u) + 1) + 11 + 1 by ring,
            show 2 * (6 * u + 2) + 1 = 4 * (3 * u + 1) + 1 by ring,
            show 2 * (6 * u + 2) + 2 = 4 * (3 * u + 1) + 2 by ring] at hred
          exact hred
        have h1_dec := carries_four_mul_add_one_decomposition (3 * u + 1)
        have hd2 : 2 ∣ 3 * (3 * u + 1) + 1 := by omega
        have hv1 : 1 ≤ padicValNat 2 (3 * (3 * u + 1) + 1) := by
          rw [Nat.padicValNat_def]
          exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp (by simpa using hd2)
        omega
      · -- `z = 2 * (2 * u + 1) + 1`: descends to `u < z`!
        have hred0 : carries2 (2 * (8 * u + 7)) (8 * u + 8) = 1 := by
          have hred := carries_eight_mul_add_seven_reduction (2 * (2 * u + 1) + 1)
          rw [show 2 * (2 * (2 * u + 1) + 1) + 1 = 8 * u + 7 by ring,
            show 2 * (2 * (2 * u + 1) + 1) + 2 = 8 * u + 8 by ring] at hred
          omega
        have hred1 : carries2 (2 * syracuseOdd (8 * u + 7)) (syracuseOdd (8 * u + 7) + 1) = 1 := by
          have hsu : syracuseOdd (8 * u + 7) = 12 * u + 11 :=
            syracuseOdd_eq_of_eq (a := 1) (m := 12 * u + 11) (by omega) (by ring)
          rw [hsu]
          have hred := carries_eight_mul_add_seven_reduction (6 * u + 5)
          rw [show 8 * (6 * u + 5) + 7 = 12 * (2 * (2 * u + 1) + 1) + 11 by ring,
            show 8 * (6 * u + 5) + 8 = 12 * (2 * (2 * u + 1) + 1) + 11 + 1 by ring,
            show 2 * (6 * u + 5) + 1 = 12 * u + 11 by ring,
            show 2 * (6 * u + 5) + 2 = 12 * u + 11 + 1 by ring] at hred
          omega
        exact ih u (by omega) ⟨hred0, hred1⟩

private lemma not_both_fibbinary_mul_three :
    ∀ u : ℕ, 1 ≤ u → ¬ (carries2 (2 * u) u = 0 ∧ carries2 (2 * (3 * u)) (3 * u) = 0) := by
  intro u hu
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro ⟨hu0, h3u0⟩
    rcases Nat.even_or_odd' u with ⟨v, rfl | rfl⟩
    · have hv1 : 1 ≤ v := by omega
      have h2v : carries2 (2 * (2 * v)) (2 * v) = carries2 (2 * v) v := by
        unfold carries2
        have h1 : popcount2 (2 * (2 * v)) = popcount2 (2 * v) := popcount2_two_mul (2 * v)
        have h2 : popcount2 (2 * v) = popcount2 v := popcount2_two_mul v
        have h3 : popcount2 (2 * (2 * v) + 2 * v) = popcount2 (2 * v + v) := by
          rw [show 2 * (2 * v) + 2 * v = 2 * (2 * v + v) by ring, popcount2_two_mul]
        have hle := popcount2_add_le (2 * v) v
        omega
      have hv0 : carries2 (2 * v) v = 0 := by omega
      have h3v : carries2 (2 * (3 * (2 * v))) (3 * (2 * v)) = carries2 (2 * (3 * v)) (3 * v) := by
        unfold carries2
        have hmul : 3 * (2 * v) = 2 * (3 * v) := by ring
        have h1 : popcount2 (2 * (2 * (3 * v))) = popcount2 (2 * (3 * v)) := popcount2_two_mul (2 * (3 * v))
        have h2 : popcount2 (2 * (3 * v)) = popcount2 (3 * v) := popcount2_two_mul (3 * v)
        have h3 : popcount2 (2 * (2 * (3 * v)) + 2 * (3 * v)) = popcount2 (2 * (3 * v) + 3 * v) := by
          rw [show 2 * (2 * (3 * v)) + 2 * (3 * v) = 2 * (2 * (3 * v) + 3 * v) by ring, popcount2_two_mul]
        have hle := popcount2_add_le (2 * (3 * v)) (3 * v)
        rw [hmul, h1, h2, h3]
      have h3v0 : carries2 (2 * (3 * v)) (3 * v) = 0 := by omega
      exact ih v (by omega) hv1 ⟨hv0, h3v0⟩
    · rcases Nat.even_or_odd' v with ⟨w, rfl | rfl⟩
      · -- `u = 4 * w + 1`, so `3 * u = 4 * (3 * w) + 3` -> `carries2 (2 * (3 * u)) (3 * u) ≥ 2`!
        have h3u : carries2 (2 * (3 * (2 * (2 * w) + 1))) (3 * (2 * (2 * w) + 1)) = 0 ∨
            2 ≤ carries2 (2 * (3 * (2 * (2 * w) + 1))) (3 * (2 * (2 * w) + 1)) :=
          fibbinary_mul_three_carries_ne_one (3 * (2 * (2 * w) + 1))
        -- Actually let's check directly `3 * (4w + 1) = 4*(3w) + 3` uses the same `≥ 2` argument!
        have h3eq : 3 * (2 * (2 * w) + 1) = 4 * (3 * w) + 3 := by ring
        rw [h3eq] at h3u0
        unfold carries2 at h3u0
        have ha : popcount2 (2 * (4 * (3 * w) + 3)) = popcount2 (3 * w) + 2 := by
          rw [popcount2_two_mul, show 4 * (3 * w) + 3 = 2 * (2 * (3 * w) + 1) + 1 by ring,
            popcount2_two_mul_add_one, popcount2_two_mul_add_one]
        have hb : popcount2 (4 * (3 * w) + 3) = popcount2 (3 * w) + 2 := by
          rw [show 4 * (3 * w) + 3 = 2 * (2 * (3 * w) + 1) + 1 by ring,
            popcount2_two_mul_add_one, popcount2_two_mul_add_one]
        have hab : popcount2 (2 * (4 * (3 * w) + 3) + (4 * (3 * w) + 3)) =
            popcount2 (3 * (3 * w) + 2) + 1 := by
          rw [show 2 * (4 * (3 * w) + 3) + (4 * (3 * w) + 3) =
              2 * (2 * (3 * (3 * w) + 2)) + 1 by ring,
            popcount2_two_mul_add_one, popcount2_two_mul]
        have hbound : popcount2 (3 * (3 * w) + 2) ≤ 2 * popcount2 (3 * w) + 1 := by
          rcases Nat.even_or_odd' (3 * w) with ⟨m, hm | hm⟩
          · rw [hm, show 3 * (2 * m) + 2 = 2 * (3 * m + 1) by ring, popcount2_two_mul,
              popcount2_two_mul m]
            have h1 := popcount2_succ_le (3 * m)
            have h2 := popcount2_add_le (2 * m) m
            rw [show 2 * m + m = 3 * m by ring, popcount2_two_mul m] at h2
            omega
          · rw [hm]
            have h32 : 3 * (2 * m + 1) + 2 = 2 * (2 * m + 1) + (2 * (m + 1) + 1) := by ring
            have hadd := popcount2_add_le (2 * (2 * m + 1)) (2 * (m + 1) + 1)
            rw [← h32] at hadd
            have hp1 : popcount2 (2 * (2 * m + 1)) = popcount2 m + 1 := by
              rw [popcount2_two_mul, popcount2_two_mul_add_one]
            have hp2 : popcount2 (2 * (m + 1) + 1) = popcount2 (m + 1) + 1 :=
              popcount2_two_mul_add_one _
            have hp3 := popcount2_succ_le m
            have hpz : popcount2 (2 * m + 1) = popcount2 m + 1 := popcount2_two_mul_add_one m
            omega
        rw [ha, hb, hab] at h3u0
        omega
      · -- `u = 4 * w + 3` directly breaks `hu0`!
        rw [show 2 * (2 * w + 1) + 1 = 4 * w + 3 by ring] at hu0
        unfold carries2 at hu0
        have ha : popcount2 (2 * (4 * w + 3)) = popcount2 w + 2 := by
          rw [popcount2_two_mul, show 4 * w + 3 = 2 * (2 * w + 1) + 1 by ring,
            popcount2_two_mul_add_one, popcount2_two_mul_add_one]
        have hb : popcount2 (4 * w + 3) = popcount2 w + 2 := by
          rw [show 4 * w + 3 = 2 * (2 * w + 1) + 1 by ring,
            popcount2_two_mul_add_one, popcount2_two_mul_add_one]
        have hab : popcount2 (2 * (4 * w + 3) + (4 * w + 3)) = popcount2 (3 * w + 2) + 1 := by
          rw [show 2 * (4 * w + 3) + (4 * w + 3) = 2 * (2 * (3 * w + 2)) + 1 by ring,
            popcount2_two_mul_add_one, popcount2_two_mul]
        have hbound : popcount2 (3 * w + 2) ≤ 2 * popcount2 w + 1 := by
          rcases Nat.even_or_odd' w with ⟨m, rfl | rfl⟩
          · rw [show 3 * (2 * m) + 2 = 2 * (3 * m + 1) by ring, popcount2_two_mul,
              popcount2_two_mul m]
            have h1 := popcount2_succ_le (3 * m)
            have h2 := popcount2_add_le (2 * m) m
            rw [show 2 * m + m = 3 * m by ring, popcount2_two_mul m] at h2
            omega
          · have h32 : 3 * (2 * m + 1) + 2 = 2 * (2 * m + 1) + (2 * (m + 1) + 1) := by ring
            have hadd := popcount2_add_le (2 * (2 * m + 1)) (2 * (m + 1) + 1)
            rw [← h32] at hadd
            have hp1 : popcount2 (2 * (2 * m + 1)) = popcount2 m + 1 := by
              rw [popcount2_two_mul, popcount2_two_mul_add_one]
            have hp2 : popcount2 (2 * (m + 1) + 1) = popcount2 (m + 1) + 1 :=
              popcount2_two_mul_add_one _
            have hp3 := popcount2_succ_le m
            have hpz : popcount2 (2 * m + 1) = popcount2 m + 1 := popcount2_two_mul_add_one m
            omega
        rw [ha, hb, hab] at hu0
        omega

/-- **`W3-A1` Universal 3-Step Carry Rigidity Jump (`C_min(3) = 5`):**
Every odd integer `n₀ = 2 * k + 1 ≥ 3` (`k ≥ 1`) satisfies `c(n₀) + c(n₁) + c(n₂) ≥ 5`. -/
theorem double_unit_carry_forces_sum_ge_five (k : ℕ) (hk : 1 ≤ k) :
    let n0 := 2 * k + 1
    let n1 := syracuseOdd n0
    let n2 := syracuseOdd n1
    5 ≤ carries2 (2 * n0) (n0 + 1) + carries2 (2 * n1) (n1 + 1) +
      carries2 (2 * n2) (n2 + 1) := by
  dsimp only
  set n0 := 2 * k + 1
  set n1 := syracuseOdd n0
  set n2 := syracuseOdd n1
  obtain ⟨_, hodd1⟩ := syracuseOdd_pos_and_odd n0
  obtain ⟨_, hodd2⟩ := syracuseOdd_pos_and_odd n1
  have hgap0 : carries2 (2 * n0) (n0 + 1) = 1 ∨ 3 ≤ carries2 (2 * n0) (n0 + 1) :=
    odd_step_carries_one_or_ge_three k
  have hgap1 : carries2 (2 * n1) (n1 + 1) = 1 ∨ 3 ≤ carries2 (2 * n1) (n1 + 1) :=
    carries_odd_step_aux hodd1
  have hgap2 : carries2 (2 * n2) (n2 + 1) = 1 ∨ 3 ≤ carries2 (2 * n2) (n2 + 1) :=
    carries_odd_step_aux hodd2
  by_contra hlt
  have h01 : carries2 (2 * n0) (n0 + 1) = 1 ∧ carries2 (2 * n1) (n1 + 1) = 1 := by
    rcases hgap0 with h0a | h0b <;> rcases hgap1 with h1a | h1b <;> rcases hgap2 with h2a | h2b <;>
      first | exact ⟨h0a, h1a⟩ | omega
  have h12 : carries2 (2 * n1) (n1 + 1) = 1 ∧ carries2 (2 * n2) (n2 + 1) = 1 := by
    rcases hgap0 with h0a | h0b <;> rcases hgap1 with h1a | h1b <;> rcases hgap2 with h2a | h2b <;>
      first | exact ⟨h1a, h2a⟩ | omega
  rcases h01 with ⟨hc0, hc1⟩
  rcases h12 with ⟨_, hc2⟩
  rcases Nat.even_or_odd' k with ⟨y, rfl | rfl⟩
  · rcases Nat.even_or_odd' y with ⟨z, rfl | rfl⟩
    · -- `n0 = 8 * z + 1`, with `1 ≤ z` since `1 ≤ k = 4 * z`
      have hzpos : 1 ≤ z := by omega
      have h0eq : n0 = 8 * z + 1 := by ring
      have h1eq : n1 = 6 * z + 1 := by
        rw [show n1 = syracuseOdd n0 by rfl, h0eq]
        exact syracuseOdd_eq_of_eq (a := 2) (m := 6 * z + 1) (by omega) (by ring)
      have hz0 : carries2 (2 * z) z = 0 := by
        have hdec := carries_four_mul_add_one_decomposition (2 * z)
        have h2z_eq : carries2 (2 * (2 * z)) (2 * z) = carries2 (2 * z) z := by
          unfold carries2
          rw [show 2 * (2 * z) + 2 * z = 2 * (2 * z + z) by ring,
            popcount2_two_mul, popcount2_two_mul, popcount2_two_mul]
        rw [show 4 * (2 * z) + 1 = n0 by omega,
          show 4 * (2 * z) + 2 = n0 + 1 by omega] at hdec
        omega
      rcases Nat.even_or_odd' z with ⟨w, rfl | rfl⟩
      · rcases Nat.even_or_odd' w with ⟨u, rfl | rfl⟩
        · -- `z = 4 * u` (`1 ≤ u`): `n1 = 24 * u + 1 = 4 * (6 * u) + 1` -> `carries2 (2*(3*u)) (3*u) = 0` contradicts `not_both_fibbinary_mul_three`
          have hupos : 1 ≤ u := by omega
          have hz_eq : carries2 (2 * u) u = 0 := by
            have h4u : carries2 (2 * (2 * (2 * u))) (2 * (2 * u)) = carries2 (2 * (2 * u)) (2 * u) := by
              unfold carries2
              have h1 := popcount2_two_mul (2 * (2 * u))
              have h2 := popcount2_two_mul (2 * u)
              have h3 : popcount2 (2 * (2 * (2 * u)) + 2 * (2 * u)) = popcount2 (2 * (2 * u) + 2 * u) := by
                rw [show 2 * (2 * (2 * u)) + 2 * (2 * u) = 2 * (2 * (2 * u) + 2 * u) by ring, popcount2_two_mul]
              omega
            have h2u : carries2 (2 * (2 * u)) (2 * u) = carries2 (2 * u) u := by
              unfold carries2
              have h1 := popcount2_two_mul (2 * u)
              have h2 := popcount2_two_mul u
              have h3 : popcount2 (2 * (2 * u) + 2 * u) = popcount2 (2 * u + u) := by
                rw [show 2 * (2 * u) + 2 * u = 2 * (2 * u + u) by ring, popcount2_two_mul]
              omega
            have hz_id : carries2 (2 * (2 * (2 * u))) (2 * (2 * u)) = 0 := by
              convert hz0 using 2
            omega
          have h1dec := carries_four_mul_add_one_decomposition (6 * u)
          rw [show 4 * (6 * u) + 1 = n1 by omega,
            show 4 * (6 * u) + 2 = n1 + 1 by omega] at h1dec
          have h3u0 : carries2 (2 * (3 * u)) (3 * u) = 0 := by
            have h6u0 : carries2 (2 * (6 * u)) (6 * u) = 0 := by omega
            have h6eq : carries2 (2 * (6 * u)) (6 * u) = carries2 (2 * (3 * u)) (3 * u) := by
              unfold carries2
              rw [show 2 * (6 * u) = 2 * (2 * (3 * u)) by ring,
                show 6 * u = 2 * (3 * u) by ring,
                show 2 * (2 * (3 * u)) + 2 * (3 * u) = 2 * (2 * (3 * u) + 3 * u) by ring,
                popcount2_two_mul, popcount2_two_mul, popcount2_two_mul]
            omega
          exact not_both_fibbinary_mul_three u hupos ⟨hz_eq, h3u0⟩
        · -- `z = 4 * u + 2`: `n1 = 24 * u + 13 = 4 * (6 * u + 3) + 1` -> `2 ∣ 3*(6*u+3)+1` -> `c1 ≥ 2`
          have h1dec := carries_four_mul_add_one_decomposition (6 * u + 3)
          rw [show 4 * (6 * u + 3) + 1 = n1 by omega,
            show 4 * (6 * u + 3) + 2 = n1 + 1 by omega] at h1dec
          have hd2 : 2 ∣ 3 * (6 * u + 3) + 1 := ⟨9 * u + 5, by ring⟩
          have hv1 : 1 ≤ padicValNat 2 (3 * (6 * u + 3) + 1) := by
            rw [Nat.padicValNat_def]
            exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp (by simpa using hd2)
          omega
      · rcases Nat.even_or_odd' w with ⟨u, rfl | rfl⟩
        · -- `z = 4 * u + 1`: `n1 = 24 * u + 7 = 8 * (3 * u) + 7` -> blocked by `mod_eight_seven_no_double_unit_carry`!
          have hn1_mod8 : n1 = 8 * (3 * u) + 7 := by omega
          have hn2_eq : n2 = syracuseOdd (8 * (3 * u) + 7) := by rw [← hn1_mod8]
          apply mod_eight_seven_no_double_unit_carry (3 * u)
          refine ⟨?_, ?_⟩
          · simpa [hn1_mod8] using hc1
          · simpa [hn2_eq] using hc2
        · -- `z = 4 * u + 3`: `carries2 (2 * z) z ≥ 2` contradicts `hz0`!
          rcases fibbinary_mul_three_carries_ne_one (2 * (2 * u + 1) + 1) with h0_z | h2_z
          · exfalso
            have h3z := h0_z
            rw [show 2 * (2 * u + 1) + 1 = 4 * u + 3 by ring] at h3z
            unfold carries2 at h3z
            have ha : popcount2 (2 * (4 * u + 3)) = popcount2 u + 2 := by
              rw [popcount2_two_mul, show 4 * u + 3 = 2 * (2 * u + 1) + 1 by ring,
                popcount2_two_mul_add_one, popcount2_two_mul_add_one]
            have hb : popcount2 (4 * u + 3) = popcount2 u + 2 := by
              rw [show 4 * u + 3 = 2 * (2 * u + 1) + 1 by ring,
                popcount2_two_mul_add_one, popcount2_two_mul_add_one]
            have hab : popcount2 (2 * (4 * u + 3) + (4 * u + 3)) = popcount2 (3 * u + 2) + 1 := by
              rw [show 2 * (4 * u + 3) + (4 * u + 3) = 2 * (2 * (3 * u + 2)) + 1 by ring,
                popcount2_two_mul_add_one, popcount2_two_mul]
            have hbound : popcount2 (3 * u + 2) ≤ 2 * popcount2 u + 1 := by
              rcases Nat.even_or_odd' u with ⟨v, rfl | rfl⟩
              · rw [show 3 * (2 * v) + 2 = 2 * (3 * v + 1) by ring, popcount2_two_mul, popcount2_two_mul v]
                have h1 := popcount2_succ_le (3 * v)
                have h2 := popcount2_add_le (2 * v) v
                rw [show 2 * v + v = 3 * v by ring, popcount2_two_mul v] at h2
                omega
              · have h32 : 3 * (2 * v + 1) + 2 = 2 * (2 * v + 1) + (2 * (v + 1) + 1) := by ring
                have hadd := popcount2_add_le (2 * (2 * v + 1)) (2 * (v + 1) + 1)
                rw [← h32] at hadd
                have hp1 : popcount2 (2 * (2 * v + 1)) = popcount2 v + 1 := by
                  rw [popcount2_two_mul, popcount2_two_mul_add_one]
                have hp2 : popcount2 (2 * (v + 1) + 1) = popcount2 (v + 1) + 1 :=
                  popcount2_two_mul_add_one _
                have hp3 := popcount2_succ_le v
                have hpz : popcount2 (2 * v + 1) = popcount2 v + 1 := popcount2_two_mul_add_one v
                omega
            rw [ha, hb, hab] at h3z
            omega
          · omega
    · -- `n0 = 8 * z + 5`: `2 ∣ 3*(2z+1) + 1` -> `c0 ≥ 2` -> `c0 ≥ 3`
      have h0_dec := carries_four_mul_add_one_decomposition (2 * z + 1)
      rw [show 4 * (2 * z + 1) + 1 = n0 by omega,
        show 4 * (2 * z + 1) + 2 = n0 + 1 by omega] at h0_dec
      have hd2 : 2 ∣ 3 * (2 * z + 1) + 1 := ⟨3 * z + 2, by ring⟩
      have hv1 : 1 ≤ padicValNat 2 (3 * (2 * z + 1) + 1) := by
        rw [Nat.padicValNat_def]
        exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp (by simpa using hd2)
      omega
  · rcases Nat.even_or_odd' y with ⟨z, rfl | rfl⟩
    · -- `n0 = 8 * z + 3`
      have h0_dec := carries_eight_mul_add_three_decomposition z
      rw [show 8 * z + 3 = n0 by omega, show 8 * z + 4 = n0 + 1 by omega] at h0_dec
      have hv0 : padicValNat 2 (3 * z + 1) = 0 := by omega
      have hz_even : z % 2 = 0 := by
        by_contra hzo
        have hd : 2 ∣ 3 * z + 1 := by omega
        have hv1 : 1 ≤ padicValNat 2 (3 * z + 1) := by
          rw [Nat.padicValNat_def]
          exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp (by simpa using hd)
        omega
      rcases Nat.even_or_odd' z with ⟨w, rfl | hbad⟩
      · have hn1_eq : n1 = 24 * w + 5 := by
          rw [show n1 = syracuseOdd n0 by rfl, show n0 = 16 * w + 3 by omega]
          exact syracuseOdd_eq_of_eq (a := 1) (m := 24 * w + 5) (by omega) (by ring)
        have h1_dec := carries_four_mul_add_one_decomposition (6 * w + 1)
        rw [show 4 * (6 * w + 1) + 1 = n1 by omega,
          show 4 * (6 * w + 1) + 2 = n1 + 1 by omega] at h1_dec
        have hd2 : 2 ∣ 3 * (6 * w + 1) + 1 := ⟨9 * w + 2, by ring⟩
        have hv1 : 1 ≤ padicValNat 2 (3 * (6 * w + 1) + 1) := by
          rw [Nat.padicValNat_def]
          exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp (by simpa using hd2)
        omega
      · omega
    · -- `n0 = 8 * z + 7`: blocked immediately by `mod_eight_seven_no_double_unit_carry`!
      have h0eq : n0 = 8 * z + 7 := by ring
      have h0eq1 : n0 + 1 = 8 * z + 8 := by omega
      have hn1_mod : n1 = syracuseOdd (8 * z + 7) := by rw [← h0eq]
      apply mod_eight_seven_no_double_unit_carry z
      exact ⟨by rwa [← h0eq, ← h0eq1], by rwa [← hn1_mod]⟩

private lemma popcount2_one_eq : popcount2 1 = 1 := by
  simpa using popcount2_two_mul_add_one 0

private lemma popcount2_three_eq : popcount2 3 = 2 := by
  simpa [popcount2_one_eq] using popcount2_two_mul_add_one 1

/-- Exact sharpness witness `n₀ = 7` realising `c₀ + c₁ + c₂ = 1 + 3 + 1 = 5`. -/
theorem three_step_carry_five_witness_seven :
    let n0 := 7
    let n1 := syracuseOdd n0
    let n2 := syracuseOdd n1
    carries2 (2 * n0) (n0 + 1) + carries2 (2 * n1) (n1 + 1) +
      carries2 (2 * n2) (n2 + 1) = 5 := by
  have hn1 : syracuseOdd 7 = 11 := syracuseOdd_eq_of_eq (a := 1) (m := 11) (by decide) (by decide)
  have hn2 : syracuseOdd 11 = 17 := syracuseOdd_eq_of_eq (a := 1) (m := 17) (by decide) (by decide)
  dsimp only
  rw [hn1, hn2]
  have hp2 : popcount2 2 = 1 := by rw [show (2 : ℕ) = 2 * 1 by ring, popcount2_two_mul, popcount2_one_eq]
  have hp4 : popcount2 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by ring, popcount2_two_mul, hp2]
  have hp5 : popcount2 5 = 2 := by rw [show (5 : ℕ) = 2 * 2 + 1 by ring, popcount2_two_mul_add_one, hp2]
  have hp6 : popcount2 6 = 2 := by rw [show (6 : ℕ) = 2 * 3 by ring, popcount2_two_mul, popcount2_three_eq]
  have hp7 : popcount2 7 = 3 := by rw [show (7 : ℕ) = 2 * 3 + 1 by ring, popcount2_two_mul_add_one, popcount2_three_eq]
  have hp8 : popcount2 8 = 1 := by rw [show (8 : ℕ) = 2 * 4 by ring, popcount2_two_mul, hp4]
  have hp11 : popcount2 11 = 3 := by rw [show (11 : ℕ) = 2 * 5 + 1 by ring, popcount2_two_mul_add_one, hp5]
  have hp12 : popcount2 12 = 2 := by rw [show (12 : ℕ) = 2 * 6 by ring, popcount2_two_mul, hp6]
  have hp13 : popcount2 13 = 3 := by rw [show (13 : ℕ) = 2 * 6 + 1 by ring, popcount2_two_mul_add_one, hp6]
  have hp14 : popcount2 14 = 3 := by rw [show (14 : ℕ) = 2 * 7 by ring, popcount2_two_mul, hp7]
  have hp17 : popcount2 17 = 2 := by rw [show (17 : ℕ) = 2 * 8 + 1 by ring, popcount2_two_mul_add_one, hp8]
  have hp18 : popcount2 18 = 2 := by rw [show (18 : ℕ) = 2 * 9 by ring, popcount2_two_mul,
    show (9 : ℕ) = 2 * 4 + 1 by ring, popcount2_two_mul_add_one, hp4]
  have hp22 : popcount2 22 = 3 := by rw [show (22 : ℕ) = 2 * 11 by ring, popcount2_two_mul, hp11]
  have hp34 : popcount2 34 = 2 := by rw [show (34 : ℕ) = 2 * 17 by ring, popcount2_two_mul, hp17]
  have hp52 : popcount2 52 = 3 := by rw [show (52 : ℕ) = 2 * (2 * 13) by ring, popcount2_two_mul, popcount2_two_mul, hp13]
  unfold carries2
  norm_num [hp14, hp8, hp22, hp12, hp34, hp17, hp18, hp52]

/-- Infinite Fermat-sparse carry contrast: `carries₂(2 * (2 ^ (2 * k) + 1), 2 ^ (2 * k) + 2) = 1`
for every `k ≥ 2`. -/
theorem fermat_sparse_chain_carry_sum_identity (k : ℕ) (hk : 2 ≤ k) :
    carries2 (2 * (2 ^ (2 * k) + 1)) (2 ^ (2 * k) + 2) = 1 := by
  have hsplit : 2 * k = 2 + (2 * k - 2) := by omega
  have h2k : 2 ^ (2 * k) = 4 * 2 ^ (2 * k - 2) := by
    calc 2 ^ (2 * k) = 2 ^ (2 + (2 * k - 2)) := congrArg (2 ^ ·) hsplit
    _ = 4 * 2 ^ (2 * k - 2) := by rw [pow_add]; ring
  rw [h2k]
  have hdec := carries_four_mul_add_one_decomposition (2 ^ (2 * k - 2))
  have hy0 : carries2 (2 * 2 ^ (2 * k - 2)) (2 ^ (2 * k - 2)) = 0 := by
    unfold carries2
    have hp_pow : ∀ m : ℕ, popcount2 (2 ^ m) = 1 := by
      intro m
      induction m with
      | zero => simpa using popcount2_one_eq
      | succ m ih => rw [pow_succ', popcount2_two_mul, ih]
    have hp_three : ∀ m : ℕ, popcount2 (3 * 2 ^ m) = 2 := by
      intro m
      induction m with
      | zero => simpa using popcount2_three_eq
      | succ m ih => rw [pow_succ', ← mul_assoc, mul_comm 3 2, mul_assoc, popcount2_two_mul, ih]
    have hpow_step : 2 * 2 ^ (2 * k - 2) = 2 ^ (2 * k - 2 + 1) := by rw [pow_succ']
    have hpow_sum : 2 ^ (2 * k - 2 + 1) + 2 ^ (2 * k - 2) = 3 * 2 ^ (2 * k - 2) := by
      rw [pow_succ']; ring
    rw [hpow_step, hpow_sum, hp_pow (2 * k - 2 + 1), hp_pow (2 * k - 2), hp_three (2 * k - 2)]
  have h3_odd : (3 * 2 ^ (2 * k - 2) + 1) % 2 = 1 := by
    have hge1 : 1 ≤ 2 * k - 2 := by omega
    have heven : 2 ∣ 2 ^ (2 * k - 2) := pow_dvd_pow 2 hge1
    rcases heven with ⟨q, hq⟩
    rw [hq]
    omega
  have hv0 : padicValNat 2 (3 * 2 ^ (2 * k - 2) + 1) = 0 := padicValNat_two_of_odd h3_odd
  omega

/-- **Universal Multiples Carry Floor (`C_min(3k) ≥ 5k` for all `k : ℕ`):**
Every non-trivial odd Syracuse trajectory (`∀ t, 3 ≤ orb t`) accumulates at least `5 * k`
binary `+1` carries over any `3 * k` consecutive odd steps. -/
theorem syracuse_3k_step_carry_sum_ge_five_mul (orb : ℕ → ℕ) (k : ℕ)
    (hstep : ∀ t, 3 ≤ orb t ∧ orb t % 2 = 1 ∧ orb (t + 1) = syracuseOdd (orb t)) :
    5 * k ≤ ∑ t ∈ Finset.range (3 * k), carries2 (2 * orb t) (orb t + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 3 * (k + 1) = 3 * k + 3 := by ring
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have ht0 := hstep (3 * k)
    have ht1 := hstep (3 * k + 1)
    have hhalf : 1 ≤ orb (3 * k) / 2 := by omega
    have h5 := double_unit_carry_forces_sum_ge_five (orb (3 * k) / 2) hhalf
    have hrep0 : 2 * (orb (3 * k) / 2) + 1 = orb (3 * k) := by omega
    have hn1 : syracuseOdd (orb (3 * k)) = orb (3 * k + 1) := ht0.2.2.symm
    have hn2 : syracuseOdd (orb (3 * k + 1)) = orb (3 * k + 2) := by
      simpa [show 3 * k + 1 + 1 = 3 * k + 2 by ring] using ht1.2.2.symm
    dsimp only at h5
    rw [hrep0, hn1, hn2] at h5
    omega

/-- **Universal Non-Trivial Cycle Carry Rate (`≥ 5 / 3` carries and bits per step):**
For **every** periodic odd Syracuse orbit `orb` of period `m` lying entirely in `[3, ∞)`,
`5 * m ≤ 3 * ∑ t < m, c(orb t)` and `5 * m ≤ 3 * ∑ t < m, s₂(orb t)`. -/
theorem syracuse_nontrivial_cycle_carry_rate_five_thirds (orb : ℕ → ℕ) (m : ℕ)
    (hper : ∀ t, orb (t + m) = orb t)
    (hstep : ∀ t, 3 ≤ orb t ∧ orb t % 2 = 1 ∧ orb (t + 1) = syracuseOdd (orb t)) :
    5 * m ≤ 3 * ∑ t ∈ Finset.range m, carries2 (2 * orb t) (orb t + 1) ∧
    5 * m ≤ 3 * ∑ t ∈ Finset.range m, popcount2 (orb t) := by
  let f : ℕ → ℕ := fun t => carries2 (2 * orb t) (orb t + 1)
  have hshift1 : ∀ g : ℕ → ℕ, (∀ t, g (t + m) = g t) →
      ∑ t ∈ Finset.range m, g (t + 1) = ∑ t ∈ Finset.range m, g t := by
    intro g hg
    have ha := Finset.sum_range_succ' g m
    have hb := Finset.sum_range_succ g m
    have hgm : g m = g 0 := by simpa using hg 0
    rw [hgm] at hb
    omega
  have hf1 : ∑ t ∈ Finset.range m, f (t + 1) = ∑ t ∈ Finset.range m, f t :=
    hshift1 f (fun t => by simp [f, hper t])
  have hf2 : ∑ t ∈ Finset.range m, f (t + 2) = ∑ t ∈ Finset.range m, f t := by
    have hs := hshift1 (fun t => f (t + 1)) (fun t => by
      simp only [f]
      rw [show t + m + 1 = (t + 1) + m by ring, hper (t + 1)])
    rw [hs.symm] at hf1
    simpa [show ∀ t, t + 1 + 1 = t + 2 by intro t; ring] using hf1
  have hpoint : ∀ t ∈ Finset.range m, 5 ≤ f t + f (t + 1) + f (t + 2) := by
    intro t _
    have ht0 := hstep t
    have ht1 := hstep (t + 1)
    have hhalf : 1 ≤ orb t / 2 := by omega
    have h5 := double_unit_carry_forces_sum_ge_five (orb t / 2) hhalf
    have hrep0 : 2 * (orb t / 2) + 1 = orb t := by omega
    have hn1 : syracuseOdd (orb t) = orb (t + 1) := ht0.2.2.symm
    have hn2 : syracuseOdd (orb (t + 1)) = orb (t + 2) := by
      simpa [show t + 1 + 1 = t + 2 by ring] using ht1.2.2.symm
    dsimp only at h5
    rw [hrep0, hn1, hn2] at h5
    exact h5
  have hsum5 : 5 * m ≤ 3 * ∑ t ∈ Finset.range m, f t := by
    have hle := Finset.sum_le_sum hpoint
    have hconst : ∑ _t ∈ Finset.range m, (5 : ℕ) = 5 * m := by
      rw [Finset.sum_const, Finset.card_range]; ring
    rw [hconst, Finset.sum_add_distrib, Finset.sum_add_distrib, hf1, hf2] at hle
    omega
  have hbud := (syracuse_odd_cycle_halving_budget orb m (by simpa using hper 0)
    (fun t _ => ⟨(hstep t).2.1, (hstep t).2.2⟩)).1
  have hv1 : ∑ _t ∈ Finset.range m, 1 ≤ ∑ t ∈ Finset.range m, padicValNat 2 (orb t + 1) := by
    refine Finset.sum_le_sum fun t _ => ?_
    have ht := (hstep t).2.1
    have hd2 : 2 ^ 1 ∣ orb t + 1 := ⟨orb t / 2 + 1, by omega⟩
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp hd2
  have hm1 : ∑ _t ∈ Finset.range m, (1 : ℕ) = m := by simp
  have hadd_f := Finset.sum_add_distrib (f := fun t => padicValNat 2 (orb t + 1)) (g := f) (s := Finset.range m)
  have hadd_s := Finset.sum_add_distrib (f := fun t => popcount2 (orb t)) (g := fun _ => 1) (s := Finset.range m)
  rw [hm1] at hv1 hadd_s
  dsimp only [f] at hadd_f hsum5
  omega

end InvariantFilterSoundness
