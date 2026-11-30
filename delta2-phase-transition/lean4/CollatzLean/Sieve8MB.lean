import CollatzLean.Sieve8MA
import CollatzLean.Sieve4MB

namespace CollatzLean

/-!
# Phase 19A (Part 2): Full `8,388,608 = 2^23` Verification & Global Minimum Cycle Period `p ≥ 26,576`

Completes the depth-18 Mod-262,144 binary `DropTree` sieve over `q ∈ [16, 32)` (subtrees `(64, 31)`
and `(64, 63)`), stitched with `collatz_verified_up_to_4194304` (`Sieve4MB.lean`) to prove
unconditionally:

1. **`collatz_verified_up_to_8388608`:** every integer `1 ≤ n ≤ 8,388,608 = 2^23` reaches `1`.
2. **`nontrivial_cycle_all_ge_8388609`:** every element along any nontrivial Collatz cycle satisfies `n ≥ 8,388,609`.
3. **`nontrivial_cycle_min_period_26576`:** combining `eliahou_cycle_sandwich 8388609` with
   Stern–Brocot `(665, 1054)` (`Q = 14,270`) and `D = 1` envelope checks (`k < 15`) forces:
   **`10,281 ≤ oddSteps p n ∧ 16,295 ≤ evenSteps p n ∧ 26,576 ≤ p`**.
4. **`lyapunov_8m_implies_collatz`:** reduces global `CollatzConjecture` to `CarryLyapunovAt 8388608`.
-/

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_31_a : checkSubtreeQRange 12 45 300 64 16 2 31 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_31_b : checkSubtreeQRange 12 45 300 64 18 2 31 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_31_c : checkSubtreeQRange 12 45 300 64 20 2 31 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_31_d : checkSubtreeQRange 12 45 300 64 22 2 31 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_31_e : checkSubtreeQRange 12 45 300 64 24 2 31 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_31_f : checkSubtreeQRange 12 45 300 64 26 2 31 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_31_g : checkSubtreeQRange 12 45 300 64 28 2 31 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_31_h : checkSubtreeQRange 12 45 300 64 30 2 31 = true := by decide

/-- Certified descent for `m ≡ 31 (mod 64)` across `q = m / 262144 ∈ [16, 32)`. -/
theorem sieve8M_sub_64_31 (m : Nat) (hm2 : 2 ≤ m) (hmod : m % 64 = 31)
    (hq1 : 16 ≤ m / 262144) (hq2 : m / 262144 < 32) :
    ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  have h262 : (2 ^ 12 * 64 : Nat) = 262144 := rfl
  rcases Nat.lt_or_ge (m / 262144) 18 with h0 | h0
  · exact checkSubtreeQRange_sound 12 45 300 64 16 2 31 m sub8m_64_31_a (by decide) hm2 (by decide) hmod
      (by rw [h262]; omega) (by rw [h262]; omega)
  · rcases Nat.lt_or_ge (m / 262144) 20 with h1 | h1
    · exact checkSubtreeQRange_sound 12 45 300 64 18 2 31 m sub8m_64_31_b (by decide) hm2 (by decide) hmod
        (by rw [h262]; omega) (by rw [h262]; omega)
    · rcases Nat.lt_or_ge (m / 262144) 22 with h2 | h2
      · exact checkSubtreeQRange_sound 12 45 300 64 20 2 31 m sub8m_64_31_c (by decide) hm2 (by decide) hmod
          (by rw [h262]; omega) (by rw [h262]; omega)
      · rcases Nat.lt_or_ge (m / 262144) 24 with h3 | h3
        · exact checkSubtreeQRange_sound 12 45 300 64 22 2 31 m sub8m_64_31_d (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
        · rcases Nat.lt_or_ge (m / 262144) 26 with h4 | h4
          · exact checkSubtreeQRange_sound 12 45 300 64 24 2 31 m sub8m_64_31_e (by decide) hm2 (by decide) hmod
              (by rw [h262]; omega) (by rw [h262]; omega)
          · rcases Nat.lt_or_ge (m / 262144) 28 with h5 | h5
            · exact checkSubtreeQRange_sound 12 45 300 64 26 2 31 m sub8m_64_31_f (by decide) hm2 (by decide) hmod
                (by rw [h262]; omega) (by rw [h262]; omega)
            · rcases Nat.lt_or_ge (m / 262144) 30 with h6 | h6
              · exact checkSubtreeQRange_sound 12 45 300 64 28 2 31 m sub8m_64_31_g (by decide) hm2 (by decide) hmod
                  (by rw [h262]; omega) (by rw [h262]; omega)
              · exact checkSubtreeQRange_sound 12 45 300 64 30 2 31 m sub8m_64_31_h (by decide) hm2 (by decide) hmod
                  (by rw [h262]; omega) (by rw [h262]; omega)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_00 : checkSubtreeQRange 12 45 300 64 16 1 63 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_01 : checkSubtreeQRange 12 45 300 64 17 1 63 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_02 : checkSubtreeQRange 12 45 300 64 18 1 63 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_03 : checkSubtreeQRange 12 45 300 64 19 1 63 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_04 : checkSubtreeQRange 12 45 300 64 20 1 63 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_05 : checkSubtreeQRange 12 45 300 64 21 1 63 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_06 : checkSubtreeQRange 12 45 300 64 22 1 63 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_07 : checkSubtreeQRange 12 45 300 64 23 1 63 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_08 : checkSubtreeQRange 12 45 300 64 24 1 63 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_09 : checkSubtreeQRange 12 45 300 64 25 1 63 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_10 : checkSubtreeQRange 12 45 300 64 26 1 63 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_11 : checkSubtreeQRange 12 45 300 64 27 1 63 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_12 : checkSubtreeQRange 12 45 300 64 28 1 63 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_13 : checkSubtreeQRange 12 45 300 64 29 1 63 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_14 : checkSubtreeQRange 12 45 300 64 30 1 63 = true := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
private theorem sub8m_64_63_15 : checkSubtreeQRange 12 45 300 64 31 1 63 = true := by decide

/-- Certified descent for `m ≡ 63 (mod 64)` across `q = m / 262144 ∈ [16, 32)`. -/
theorem sieve8M_sub_64_63 (m : Nat) (hm2 : 2 ≤ m) (hmod : m % 64 = 63)
    (hq1 : 16 ≤ m / 262144) (hq2 : m / 262144 < 32) :
    ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  have h262 : (2 ^ 12 * 64 : Nat) = 262144 := rfl
  rcases Nat.lt_or_ge (m / 262144) 24 with hlo | hhi
  · rcases Nat.lt_or_ge (m / 262144) 20 with h0 | h1
    · rcases Nat.lt_or_ge (m / 262144) 18 with ha | hb
      · rcases Nat.lt_or_ge (m / 262144) 17 with hx | hy
        · exact checkSubtreeQRange_sound 12 45 300 64 16 1 63 m sub8m_64_63_00 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
        · exact checkSubtreeQRange_sound 12 45 300 64 17 1 63 m sub8m_64_63_01 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
      · rcases Nat.lt_or_ge (m / 262144) 19 with hx | hy
        · exact checkSubtreeQRange_sound 12 45 300 64 18 1 63 m sub8m_64_63_02 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
        · exact checkSubtreeQRange_sound 12 45 300 64 19 1 63 m sub8m_64_63_03 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
    · rcases Nat.lt_or_ge (m / 262144) 22 with ha | hb
      · rcases Nat.lt_or_ge (m / 262144) 21 with hx | hy
        · exact checkSubtreeQRange_sound 12 45 300 64 20 1 63 m sub8m_64_63_04 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
        · exact checkSubtreeQRange_sound 12 45 300 64 21 1 63 m sub8m_64_63_05 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
      · rcases Nat.lt_or_ge (m / 262144) 23 with hx | hy
        · exact checkSubtreeQRange_sound 12 45 300 64 22 1 63 m sub8m_64_63_06 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
        · exact checkSubtreeQRange_sound 12 45 300 64 23 1 63 m sub8m_64_63_07 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
  · rcases Nat.lt_or_ge (m / 262144) 28 with h0 | h1
    · rcases Nat.lt_or_ge (m / 262144) 26 with ha | hb
      · rcases Nat.lt_or_ge (m / 262144) 25 with hx | hy
        · exact checkSubtreeQRange_sound 12 45 300 64 24 1 63 m sub8m_64_63_08 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
        · exact checkSubtreeQRange_sound 12 45 300 64 25 1 63 m sub8m_64_63_09 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
      · rcases Nat.lt_or_ge (m / 262144) 27 with hx | hy
        · exact checkSubtreeQRange_sound 12 45 300 64 26 1 63 m sub8m_64_63_10 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
        · exact checkSubtreeQRange_sound 12 45 300 64 27 1 63 m sub8m_64_63_11 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
    · rcases Nat.lt_or_ge (m / 262144) 30 with ha | hb
      · rcases Nat.lt_or_ge (m / 262144) 29 with hx | hy
        · exact checkSubtreeQRange_sound 12 45 300 64 28 1 63 m sub8m_64_63_12 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
        · exact checkSubtreeQRange_sound 12 45 300 64 29 1 63 m sub8m_64_63_13 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
      · rcases Nat.lt_or_ge (m / 262144) 31 with hx | hy
        · exact checkSubtreeQRange_sound 12 45 300 64 30 1 63 m sub8m_64_63_14 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)
        · exact checkSubtreeQRange_sound 12 45 300 64 31 1 63 m sub8m_64_63_15 (by decide) hm2 (by decide) hmod
            (by rw [h262]; omega) (by rw [h262]; omega)

private theorem nodeDrops_16_3_8m : nodeDrops 45 16 3 = true := by
  decide

/-- Machine-checked bounded convergence up to `8,388,608 = 2^23` via pure kernel `decide`. -/
theorem collatz_verified_up_to_8388608 :
    ∀ n, 1 ≤ n → n ≤ 8388608 → CollatzReachesOne n := by
  refine stopping_time_implies_bounded 8388608 ?_
  intro m hm2 hm_le
  rcases Nat.lt_or_ge m 4194305 with hm_low | hm_high
  · obtain ⟨k, hk⟩ := collatz_verified_up_to_4194304 m (by omega) (by omega)
    exact ⟨k, by rw [hk]; omega, by rw [hk]; omega⟩
  · rcases Nat.eq_or_lt_of_le hm_le with rfl | hm_lt
    · exact ⟨1, iterCollatz_pos 1 8388608 (by omega), even_drops_in_one 8388608 (by omega) rfl⟩
    · have hq1 : 16 ≤ m / 262144 := by omega
      have hq2 : m / 262144 < 32 := by omega
      rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
      · exact ⟨1, iterCollatz_pos 1 m (by omega), even_drops_in_one m hm2 hm0⟩
      · by_cases h4 : m % 4 = 1
        · exact ⟨3, iterCollatz_pos 3 m (by omega), mod4_eq_one_drops_in_three m (by omega) h4⟩
        · by_cases h16_3 : m % 16 = 3
          · have hnd : nodeDrops 45 16 (m % 16) = true := by rw [h16_3]; exact nodeDrops_16_3_8m
            exact nodeDrops_sound_2m 45 16 m (by decide) hm2 hnd
          · by_cases h16_7 : m % 16 = 7
            · exact sieve8M_sub_16_7 m hm2 h16_7 hq1 hq2
            · by_cases h16_11 : m % 16 = 11
              · exact sieve8M_sub_16_11 m hm2 h16_11 hq1 hq2
              · by_cases h32_15 : m % 32 = 15
                · exact sieve8M_sub_32_15 m hm2 h32_15 hq1 hq2
                · by_cases h64_31 : m % 64 = 31
                  · exact sieve8M_sub_64_31 m hm2 h64_31 hq1 hq2
                  · have h64_63 : m % 64 = 63 := by omega
                    exact sieve8M_sub_64_63 m hm2 h64_63 hq1 hq2

/-- No integer `n ∈ [1, 8,388,608]` can belong to a nontrivial Collatz cycle. -/
theorem no_nontrivial_cycle_up_to_8388608 :
    ∀ n p, 1 ≤ n → n ≤ 8388608 → 1 ≤ p → iterCollatz p n = n →
      n = 1 ∨ n = 2 ∨ n = 4 := by
  intro n p hn1 hn_le hp hcyc
  exact periodic_reaches_one_in_trivial_cycle n p hp hcyc
    (collatz_verified_up_to_8388608 n hn1 hn_le)

/-- Every element visited along any nontrivial Collatz cycle satisfies `8,388,609 ≤ iterCollatz j n`. -/
theorem nontrivial_cycle_all_ge_8388609 (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∀ j, 8388609 ≤ iterCollatz j n := by
  intro j
  rcases Nat.lt_or_ge (iterCollatz j n) 8388609 with hj_lt | hj_ge
  · exfalso
    have hj_pos : 1 ≤ iterCollatz j n := iterCollatz_pos j n hn
    obtain ⟨k, hk⟩ := collatz_verified_up_to_8388608 (iterCollatz j n) hj_pos (by omega)
    have hreach_n : CollatzReachesOne n := ⟨j + k, by rw [iterCollatz_add]; exact hk⟩
    exact hnontriv (periodic_reaches_one_in_trivial_cycle n p hp hcyc hreach_n)
  · exact hj_ge

private theorem lyapunov_reaches_core_8m (E : Nat → Nat) (K : Nat → Nat)
    (hdrop : ∀ n, 8388608 < n → 1 ≤ K n ∧ E (iterCollatz (K n) n) < E n) :
    ∀ n, 1 ≤ n → ∃ k, 1 ≤ iterCollatz k n ∧ iterCollatz k n ≤ 8388608 := by
  intro n hn
  have aux : ∀ e m, 1 ≤ m → E m ≤ e →
      ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m ≤ 8388608 := by
    intro e
    refine Nat.strongRecOn (motive := fun e => ∀ m, 1 ≤ m → E m ≤ e →
      ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m ≤ 8388608) e ?_
    intro e ih m hm he
    rcases Nat.lt_or_ge 8388608 m with hm_gt | hm_le
    · obtain ⟨hk_pos, hEd⟩ := hdrop m hm_gt
      have hm'_pos : 1 ≤ iterCollatz (K m) m := iterCollatz_pos (K m) m hm
      obtain ⟨k', hk1, hk2⟩ := ih (E (iterCollatz (K m) m)) (by omega)
        (iterCollatz (K m) m) hm'_pos (Nat.le_refl _)
      exact ⟨K m + k', by rw [iterCollatz_add]; exact hk1, by rw [iterCollatz_add]; exact hk2⟩
    · exact ⟨0, hm, hm_le⟩
  exact aux (E n) n hn (Nat.le_refl _)

/-- Conditional Core Completion Theorem at `M = 8,388,608 = 2^23`:
    any strict Carry-Lyapunov potential reducing all integers above `8,388,608` implies
    the unconditional global `CollatzConjecture`. -/
theorem lyapunov_8m_implies_collatz (hL : CarryLyapunovAt 8388608) : CollatzConjecture := by
  obtain ⟨E, K, hdrop⟩ := hL
  intro n hn
  obtain ⟨k1, hk1_pos, hk1_le⟩ := lyapunov_reaches_core_8m E K hdrop n hn
  obtain ⟨k2, hk2⟩ := collatz_verified_up_to_8388608 (iterCollatz k1 n) hk1_pos hk1_le
  exact ⟨k1 + k2, by rw [iterCollatz_add]; exact hk2⟩

set_option exponentiation.threshold 16384 in
private theorem conv_665_1054_8m : 2 ^ 1054 < 3 ^ 665 := by decide

set_option exponentiation.threshold 32768 in
private theorem sb_8388609_Q :
    (3 * 8388609 + 1) ^ 665 * (14270 - 1) ≤ 2 ^ 1054 * 8388609 ^ 665 * 14270 := by
  decide

set_option exponentiation.threshold 65536 in
private theorem d1_8m_all_check :
    ((List.range 15).all (fun k =>
      decide ((3 * 8388609 + 1) ^ (306 + 665 * k) <
        2 ^ (485 + 1054 * k) * 8388609 ^ (306 + 665 * k)))) = true := by
  decide

private theorem d2_8m_num_contra :
    14270 * 14270 < 4 * (9130 * 9130) := by
  decide

private theorem d1_8m_cases (o e : Nat) (ho1 : 1 ≤ o) (ho_lt : o < 10281)
    (hdiv : 665 * e = 1054 * o + 1) :
    ∃ k, k < 15 ∧ o = 306 + 665 * k ∧ e = 485 + 1054 * k := by
  have hmul : 665 * (359 * e) = 665 * (569 * o) + (o + 359) := by
    have h359 : 359 * 1054 = 665 * 569 + 1 := by decide
    calc
      665 * (359 * e) = 359 * (665 * e) := Nat.mul_left_comm _ _ _
      _ = 359 * (1054 * o + 1) := by rw [hdiv]
      _ = (359 * 1054) * o + 359 := by rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
      _ = (665 * 569 + 1) * o + 359 := by rw [h359]
      _ = 665 * (569 * o) + (o + 359) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.add_assoc]
  have h569_lt : 569 * o < 359 * e := by
    apply Nat.lt_of_mul_lt_mul_left (a := 665)
    omega
  let q := 359 * e - 569 * o
  have hq_pos : 1 ≤ q := Nat.sub_pos_of_lt h569_lt
  have ho359 : o + 359 = 665 * q := by
    have hsub := Nat.mul_sub 665 (359 * e) (569 * o)
    omega
  let k := q - 1
  have ho_eq : o = 306 + 665 * k := by omega
  have hk_lt : k < 15 := by omega
  have he_eq : e = 485 + 1054 * k := by
    have h306 : 1054 * 306 + 1 = 665 * 485 := by decide
    omega
  exact ⟨k, hk_lt, ho_eq, he_eq⟩

private theorem eliahou_8388609_excl (o e : Nat) (ho1 : 1 ≤ o) (ho_lt : o < 10281)
    (hratio : 3 ^ o < 2 ^ e) (hsand : 2 ^ e * 8388609 ^ o ≤ (3 * 8388609 + 1) ^ o) :
    False := by
  have hgap : 1054 * o + 1 ≤ 665 * e :=
    stern_brocot_lower_conv_step 665 1054 o e ho1 conv_665_1054_8m hratio
  have hsb := stern_brocot_eliahou_ineq 8388609 14270 665 1054 o e ho1 (by decide) (by decide)
    (by decide) conv_665_1054_8m hratio hsand sb_8388609_Q
  have hD_cases : 665 * e - 1054 * o = 1 ∨ 2 ≤ 665 * e - 1054 * o := by
    clear hsand hsb hratio
    omega
  rcases hD_cases with hD1 | hD2
  · have hdiv : 665 * e = 1054 * o + 1 := by
      clear hsand hsb hratio
      omega
    obtain ⟨k, hk15, ho_eq, he_eq⟩ := d1_8m_cases o e ho1 ho_lt hdiv
    have hchk := List.all_eq_true.mp d1_8m_all_check k (List.mem_range.mpr hk15)
    have hstrict := of_decide_eq_true hchk
    rw [← ho_eq, ← he_eq] at hstrict
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hsand hstrict))
  · have h4 : 4 ≤ 2 ^ (665 * e - 1054 * o) := by
      have : 2 ^ 2 ≤ 2 ^ (665 * e - 1054 * o) := two_pow_mono_le hD2
      have h22 : (2 : Nat) ^ 2 = 4 := rfl
      omega
    have h4_mul : 4 * (14270 - 1) ^ o ≤ 14270 ^ o :=
      Nat.le_trans (Nat.mul_le_mul_right ((14270 - 1) ^ o) h4) hsb
    have hbern := bernoulli_nat_pow_sq 14270 o (by clear hsand hsb hratio h4_mul h4; omega)
    have h_low1 : 9130 ≤ 14270 - o / 2 := by
      clear hsand hsb hratio h4_mul h4 hbern
      omega
    have h_low2 : 9130 ≤ 14270 - (o - o / 2) := by
      clear hsand hsb hratio h4_mul h4 hbern
      omega
    have h_prod : 9130 * 9130 ≤ (14270 - o / 2) * (14270 - (o - o / 2)) :=
      Nat.mul_le_mul h_low1 h_low2
    have hbern' : 14270 ^ o * (9130 * 9130) ≤ 14270 * 14270 * (14270 - 1) ^ o :=
      Nat.le_trans (Nat.mul_le_mul_left (14270 ^ o) h_prod) hbern
    have hm1 : 4 * (14270 ^ o * (9130 * 9130)) ≤ 4 * (14270 * 14270 * (14270 - 1) ^ o) :=
      Nat.mul_le_mul_left 4 hbern'
    have hm2 : 4 * (14270 * 14270 * (14270 - 1) ^ o) = (14270 * 14270) * (4 * (14270 - 1) ^ o) :=
      Nat.mul_left_comm 4 (14270 * 14270) ((14270 - 1) ^ o)
    have hm3 : (14270 * 14270) * (4 * (14270 - 1) ^ o) ≤ (14270 * 14270) * 14270 ^ o :=
      Nat.mul_le_mul_left (14270 * 14270) h4_mul
    have hcomb := Nat.le_trans hm1 (by rw [hm2]; exact hm3)
    have hreord : 4 * (14270 ^ o * (9130 * 9130)) = (4 * (9130 * 9130)) * 14270 ^ o := by
      calc
        4 * (14270 ^ o * (9130 * 9130)) = 4 * ((9130 * 9130) * 14270 ^ o) := by
          rw [Nat.mul_comm (14270 ^ o) (9130 * 9130)]
        _ = (4 * (9130 * 9130)) * 14270 ^ o := (Nat.mul_assoc 4 (9130 * 9130) (14270 ^ o)).symm
    rw [hreord] at hcomb
    have hfin := Nat.le_of_mul_le_mul_right hcomb (one_le_pow_pos 14270 o (by decide))
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le d2_8m_num_contra hfin))

/-- Global Minimum Cycle Period Theorem at `2^23` (`p ≥ 26,576`):
    combining `nontrivial_cycle_all_ge_8388609` with `eliahou_cycle_sandwich` and `(665, 1054)`,
    every nontrivial Collatz cycle in `ℕ` must satisfy **`10,281 ≤ oddSteps p n`**,
    **`16,295 ≤ evenSteps p n`**, and total period **`26,576 ≤ p`**. -/
theorem nontrivial_cycle_min_period_26576 (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    10281 ≤ oddSteps p n ∧ 16295 ≤ evenSteps p n ∧ 26576 ≤ p := by
  have hge := nontrivial_cycle_all_ge_8388609 n p hn hp hcyc hnontriv
  have ⟨hratio, hsand⟩ := eliahou_cycle_sandwich 8388609 n p hn hp hcyc (fun j _ _ => hge j)
  have hodd_pos : 1 ≤ oddSteps p n := cycle_has_odd_step n p hn hp hcyc
  have hgap : 1054 * oddSteps p n + 1 ≤ 665 * evenSteps p n :=
    stern_brocot_lower_conv_step 665 1054 (oddSteps p n) (evenSteps p n)
      hodd_pos conv_665_1054_8m hratio
  have hodd_ge : 10281 ≤ oddSteps p n := by
    rcases Nat.lt_or_ge (oddSteps p n) 10281 with hlt | hge_o
    · exact False.elim (eliahou_8388609_excl (oddSteps p n) (evenSteps p n) hodd_pos hlt hratio hsand)
    · exact hge_o
  have heven_ge : 16295 ≤ evenSteps p n := by
    clear hge hratio hsand
    have : 1054 * 10281 + 1 ≤ 665 * evenSteps p n := by
      have hm := Nat.mul_le_mul_left 1054 hodd_ge
      omega
    omega
  have hsum := evenSteps_add_oddSteps p n
  exact ⟨hodd_ge, heven_ge, by omega⟩

end CollatzLean
