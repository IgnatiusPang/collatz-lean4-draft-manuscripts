import CollatzLean.Sieve4MA
import CollatzLean.Sieve2MB
import CollatzLean.InverseTreeLyapunov

namespace CollatzLean

/-!
# Phase 17A (Part 2): Full `4,194,304 = 2^22` Verification & Global Minimum Cycle Period `p ≥ 19,700`

Completes the Mod-65,536 binary `DropTree` sieve over `q ∈ [32, 64)` (subtrees `(64, 31)` and `(64, 63)`),
stitched with `collatz_verified_up_to_2097152` (`Sieve2MB.lean`) to prove unconditionally:

1. **`collatz_verified_up_to_4194304`:** every integer `1 ≤ n ≤ 4,194,304 = 2^22` reaches `1`.
2. **`nontrivial_cycle_all_ge_4194305`:** every element along any nontrivial Collatz cycle satisfies `n ≥ 4,194,305`.
3. **`nontrivial_cycle_min_period_19700`:** combining `eliahou_cycle_sandwich 4194305` with
   Stern–Brocot `(665, 1054)` (`Q = 10,362`) and `D = 1` envelope checks (`k < 11`) forces:
   **`7,621 ≤ oddSteps p n ∧ 12,079 ≤ evenSteps p n ∧ 19,700 ≤ p`**.
4. **`lyapunov_4m_implies_collatz`:** reduces global `CollatzConjecture` to `CarryLyapunovAt 4194304`.
-/

set_option maxRecDepth 40000 in
private theorem sub4m_64_31_a : checkSubtreeQRange 10 18 350 64 32 4 31 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_31_b : checkSubtreeQRange 10 18 350 64 36 4 31 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_31_c : checkSubtreeQRange 10 18 350 64 40 4 31 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_31_d : checkSubtreeQRange 10 18 350 64 44 4 31 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_31_e : checkSubtreeQRange 10 18 350 64 48 4 31 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_31_f : checkSubtreeQRange 10 18 350 64 52 4 31 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_31_g : checkSubtreeQRange 10 18 350 64 56 4 31 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_31_h : checkSubtreeQRange 10 18 350 64 60 4 31 = true := by decide

theorem sieve4M_sub_64_31 (m : Nat) (hm2 : 2 ≤ m) (hmod : m % 64 = 31)
    (hq1 : 32 ≤ m / 65536) (hq2 : m / 65536 < 64) :
    ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  have h65 : (2 ^ 10 * 64 : Nat) = 65536 := rfl
  rcases Nat.lt_or_ge (m / 65536) 36 with h0 | h0
  · exact checkSubtreeQRange_sound 10 18 350 64 32 4 31 m sub4m_64_31_a (by decide) hm2 (by decide) hmod
      (by rw [h65]; omega) (by rw [h65]; omega)
  · rcases Nat.lt_or_ge (m / 65536) 40 with h1 | h1
    · exact checkSubtreeQRange_sound 10 18 350 64 36 4 31 m sub4m_64_31_b (by decide) hm2 (by decide) hmod
        (by rw [h65]; omega) (by rw [h65]; omega)
    · rcases Nat.lt_or_ge (m / 65536) 44 with h2 | h2
      · exact checkSubtreeQRange_sound 10 18 350 64 40 4 31 m sub4m_64_31_c (by decide) hm2 (by decide) hmod
          (by rw [h65]; omega) (by rw [h65]; omega)
      · rcases Nat.lt_or_ge (m / 65536) 48 with h3 | h3
        · exact checkSubtreeQRange_sound 10 18 350 64 44 4 31 m sub4m_64_31_d (by decide) hm2 (by decide) hmod
            (by rw [h65]; omega) (by rw [h65]; omega)
        · rcases Nat.lt_or_ge (m / 65536) 52 with h4 | h4
          · exact checkSubtreeQRange_sound 10 18 350 64 48 4 31 m sub4m_64_31_e (by decide) hm2 (by decide) hmod
              (by rw [h65]; omega) (by rw [h65]; omega)
          · rcases Nat.lt_or_ge (m / 65536) 56 with h5 | h5
            · exact checkSubtreeQRange_sound 10 18 350 64 52 4 31 m sub4m_64_31_f (by decide) hm2 (by decide) hmod
                (by rw [h65]; omega) (by rw [h65]; omega)
            · rcases Nat.lt_or_ge (m / 65536) 60 with h6 | h6
              · exact checkSubtreeQRange_sound 10 18 350 64 56 4 31 m sub4m_64_31_g (by decide) hm2 (by decide) hmod
                  (by rw [h65]; omega) (by rw [h65]; omega)
              · exact checkSubtreeQRange_sound 10 18 350 64 60 4 31 m sub4m_64_31_h (by decide) hm2 (by decide) hmod
                  (by rw [h65]; omega) (by rw [h65]; omega)

set_option maxRecDepth 40000 in
private theorem sub4m_64_63_a : checkSubtreeQRange 10 18 350 64 32 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_63_b : checkSubtreeQRange 10 18 350 64 35 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_63_c : checkSubtreeQRange 10 18 350 64 38 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_63_d : checkSubtreeQRange 10 18 350 64 41 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_63_e : checkSubtreeQRange 10 18 350 64 44 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_63_f : checkSubtreeQRange 10 18 350 64 47 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_63_g : checkSubtreeQRange 10 18 350 64 50 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_63_h : checkSubtreeQRange 10 18 350 64 53 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_63_i : checkSubtreeQRange 10 18 350 64 56 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_63_j : checkSubtreeQRange 10 18 350 64 59 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub4m_64_63_k : checkSubtreeQRange 10 18 350 64 62 2 63 = true := by decide

theorem sieve4M_sub_64_63 (m : Nat) (hm2 : 2 ≤ m) (hmod : m % 64 = 63)
    (hq1 : 32 ≤ m / 65536) (hq2 : m / 65536 < 64) :
    ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  have h65 : (2 ^ 10 * 64 : Nat) = 65536 := rfl
  rcases Nat.lt_or_ge (m / 65536) 35 with h0 | h0
  · exact checkSubtreeQRange_sound 10 18 350 64 32 3 63 m sub4m_64_63_a (by decide) hm2 (by decide) hmod
      (by rw [h65]; omega) (by rw [h65]; omega)
  · rcases Nat.lt_or_ge (m / 65536) 38 with h1 | h1
    · exact checkSubtreeQRange_sound 10 18 350 64 35 3 63 m sub4m_64_63_b (by decide) hm2 (by decide) hmod
        (by rw [h65]; omega) (by rw [h65]; omega)
    · rcases Nat.lt_or_ge (m / 65536) 41 with h2 | h2
      · exact checkSubtreeQRange_sound 10 18 350 64 38 3 63 m sub4m_64_63_c (by decide) hm2 (by decide) hmod
          (by rw [h65]; omega) (by rw [h65]; omega)
      · rcases Nat.lt_or_ge (m / 65536) 44 with h3 | h3
        · exact checkSubtreeQRange_sound 10 18 350 64 41 3 63 m sub4m_64_63_d (by decide) hm2 (by decide) hmod
            (by rw [h65]; omega) (by rw [h65]; omega)
        · rcases Nat.lt_or_ge (m / 65536) 47 with h4 | h4
          · exact checkSubtreeQRange_sound 10 18 350 64 44 3 63 m sub4m_64_63_e (by decide) hm2 (by decide) hmod
              (by rw [h65]; omega) (by rw [h65]; omega)
          · rcases Nat.lt_or_ge (m / 65536) 50 with h5 | h5
            · exact checkSubtreeQRange_sound 10 18 350 64 47 3 63 m sub4m_64_63_f (by decide) hm2 (by decide) hmod
                (by rw [h65]; omega) (by rw [h65]; omega)
            · rcases Nat.lt_or_ge (m / 65536) 53 with h6 | h6
              · exact checkSubtreeQRange_sound 10 18 350 64 50 3 63 m sub4m_64_63_g (by decide) hm2 (by decide) hmod
                  (by rw [h65]; omega) (by rw [h65]; omega)
              · rcases Nat.lt_or_ge (m / 65536) 56 with h7 | h7
                · exact checkSubtreeQRange_sound 10 18 350 64 53 3 63 m sub4m_64_63_h (by decide) hm2 (by decide) hmod
                    (by rw [h65]; omega) (by rw [h65]; omega)
                · rcases Nat.lt_or_ge (m / 65536) 59 with h8 | h8
                  · exact checkSubtreeQRange_sound 10 18 350 64 56 3 63 m sub4m_64_63_i (by decide) hm2 (by decide) hmod
                      (by rw [h65]; omega) (by rw [h65]; omega)
                  · rcases Nat.lt_or_ge (m / 65536) 62 with h9 | h9
                    · exact checkSubtreeQRange_sound 10 18 350 64 59 3 63 m sub4m_64_63_j (by decide) hm2 (by decide) hmod
                        (by rw [h65]; omega) (by rw [h65]; omega)
                    · exact checkSubtreeQRange_sound 10 18 350 64 62 2 63 m sub4m_64_63_k (by decide) hm2 (by decide) hmod
                        (by rw [h65]; omega) (by rw [h65]; omega)

private theorem nodeDrops_16_3_4m : nodeDrops 18 16 3 = true := by
  decide

/-- Machine-checked bounded convergence up to `4,194,304 = 2^22` via pure kernel `decide`. -/
theorem collatz_verified_up_to_4194304 :
    ∀ n, 1 ≤ n → n ≤ 4194304 → CollatzReachesOne n := by
  refine stopping_time_implies_bounded 4194304 ?_
  intro m hm2 hm_le
  rcases Nat.lt_or_ge m 2097153 with hm_low | hm_high
  · obtain ⟨k, hk⟩ := collatz_verified_up_to_2097152 m (by omega) (by omega)
    exact ⟨k, by rw [hk]; omega, by rw [hk]; omega⟩
  · rcases Nat.eq_or_lt_of_le hm_le with rfl | hm_lt
    · exact ⟨1, iterCollatz_pos 1 4194304 (by omega), even_drops_in_one 4194304 (by omega) rfl⟩
    · have hq1 : 32 ≤ m / 65536 := by omega
      have hq2 : m / 65536 < 64 := by omega
      rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
      · exact ⟨1, iterCollatz_pos 1 m (by omega), even_drops_in_one m hm2 hm0⟩
      · by_cases h4 : m % 4 = 1
        · exact ⟨3, iterCollatz_pos 3 m (by omega), mod4_eq_one_drops_in_three m (by omega) h4⟩
        · by_cases h16_3 : m % 16 = 3
          · have hnd : nodeDrops 18 16 (m % 16) = true := by rw [h16_3]; exact nodeDrops_16_3_4m
            exact nodeDrops_sound_2m 18 16 m (by decide) hm2 hnd
          · by_cases h16_7 : m % 16 = 7
            · exact sieve4M_sub_16_7 m hm2 h16_7 hq1 hq2
            · by_cases h16_11 : m % 16 = 11
              · exact sieve4M_sub_16_11 m hm2 h16_11 hq1 hq2
              · by_cases h32_15 : m % 32 = 15
                · exact sieve4M_sub_32_15 m hm2 h32_15 hq1 hq2
                · by_cases h64_31 : m % 64 = 31
                  · exact sieve4M_sub_64_31 m hm2 h64_31 hq1 hq2
                  · have h64_63 : m % 64 = 63 := by omega
                    exact sieve4M_sub_64_63 m hm2 h64_63 hq1 hq2

/-- No integer `n ∈ [1, 4,194,304]` can belong to a nontrivial Collatz cycle. -/
theorem no_nontrivial_cycle_up_to_4194304 :
    ∀ n p, 1 ≤ n → n ≤ 4194304 → 1 ≤ p → iterCollatz p n = n →
      n = 1 ∨ n = 2 ∨ n = 4 := by
  intro n p hn1 hn_le hp hcyc
  exact periodic_reaches_one_in_trivial_cycle n p hp hcyc
    (collatz_verified_up_to_4194304 n hn1 hn_le)

/-- Every element visited along any nontrivial Collatz cycle satisfies `4,194,305 ≤ iterCollatz j n`. -/
theorem nontrivial_cycle_all_ge_4194305 (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∀ j, 4194305 ≤ iterCollatz j n := by
  intro j
  rcases Nat.lt_or_ge (iterCollatz j n) 4194305 with hj_lt | hj_ge
  · exfalso
    have hj_pos : 1 ≤ iterCollatz j n := iterCollatz_pos j n hn
    obtain ⟨k, hk⟩ := collatz_verified_up_to_4194304 (iterCollatz j n) hj_pos (by omega)
    have hreach_n : CollatzReachesOne n := ⟨j + k, by rw [iterCollatz_add]; exact hk⟩
    exact hnontriv (periodic_reaches_one_in_trivial_cycle n p hp hcyc hreach_n)
  · exact hj_ge

private theorem lyapunov_reaches_core_4m (E : Nat → Nat) (K : Nat → Nat)
    (hdrop : ∀ n, 4194304 < n → 1 ≤ K n ∧ E (iterCollatz (K n) n) < E n) :
    ∀ n, 1 ≤ n → ∃ k, 1 ≤ iterCollatz k n ∧ iterCollatz k n ≤ 4194304 := by
  intro n hn
  have aux : ∀ e m, 1 ≤ m → E m ≤ e →
      ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m ≤ 4194304 := by
    intro e
    refine Nat.strongRecOn (motive := fun e => ∀ m, 1 ≤ m → E m ≤ e →
      ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m ≤ 4194304) e ?_
    intro e ih m hm he
    rcases Nat.lt_or_ge 4194304 m with hm_gt | hm_le
    · obtain ⟨hk_pos, hEd⟩ := hdrop m hm_gt
      have hm'_pos : 1 ≤ iterCollatz (K m) m := iterCollatz_pos (K m) m hm
      obtain ⟨k', hk1, hk2⟩ := ih (E (iterCollatz (K m) m)) (by omega)
        (iterCollatz (K m) m) hm'_pos (Nat.le_refl _)
      exact ⟨K m + k', by rw [iterCollatz_add]; exact hk1, by rw [iterCollatz_add]; exact hk2⟩
    · exact ⟨0, hm, hm_le⟩
  exact aux (E n) n hn (Nat.le_refl _)

/-- Conditional Core Completion Theorem at `M = 4,194,304 = 2^22`:
    any strict Carry-Lyapunov potential reducing all integers above `4,194,304` implies
    the unconditional global `CollatzConjecture`. -/
theorem lyapunov_4m_implies_collatz (hL : CarryLyapunovAt 4194304) : CollatzConjecture := by
  obtain ⟨E, K, hdrop⟩ := hL
  intro n hn
  obtain ⟨k1, hk1_pos, hk1_le⟩ := lyapunov_reaches_core_4m E K hdrop n hn
  obtain ⟨k2, hk2⟩ := collatz_verified_up_to_4194304 (iterCollatz k1 n) hk1_pos hk1_le
  exact ⟨k1 + k2, by rw [iterCollatz_add]; exact hk2⟩

set_option exponentiation.threshold 16384 in
private theorem conv_665_1054_4m : 2 ^ 1054 < 3 ^ 665 := by decide

set_option exponentiation.threshold 16384 in
private theorem sb_4194305_Q :
    (3 * 4194305 + 1) ^ 665 * (10362 - 1) ≤ 2 ^ 1054 * 4194305 ^ 665 * 10362 := by
  decide

set_option exponentiation.threshold 32768 in
private theorem d1_4m_all_check :
    ((List.range 11).all (fun k =>
      decide ((3 * 4194305 + 1) ^ (306 + 665 * k) <
        2 ^ (485 + 1054 * k) * 4194305 ^ (306 + 665 * k)))) = true := by
  decide

private theorem d2_4m_num_contra :
    10362 * 10362 < 4 * (6551 * 6551) := by
  decide

private theorem d1_4m_cases (o e : Nat) (ho1 : 1 ≤ o) (ho_lt : o < 7621)
    (hdiv : 665 * e = 1054 * o + 1) :
    ∃ k, k < 11 ∧ o = 306 + 665 * k ∧ e = 485 + 1054 * k := by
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
  have hk_lt : k < 11 := by omega
  have he_eq : e = 485 + 1054 * k := by
    have h306 : 1054 * 306 + 1 = 665 * 485 := by decide
    omega
  exact ⟨k, hk_lt, ho_eq, he_eq⟩

private theorem eliahou_4194305_excl (o e : Nat) (ho1 : 1 ≤ o) (ho_lt : o < 7621)
    (hratio : 3 ^ o < 2 ^ e) (hsand : 2 ^ e * 4194305 ^ o ≤ (3 * 4194305 + 1) ^ o) :
    False := by
  have hgap : 1054 * o + 1 ≤ 665 * e :=
    stern_brocot_lower_conv_step 665 1054 o e ho1 conv_665_1054_4m hratio
  have hsb := stern_brocot_eliahou_ineq 4194305 10362 665 1054 o e ho1 (by decide) (by decide)
    (by decide) conv_665_1054_4m hratio hsand sb_4194305_Q
  have hD_cases : 665 * e - 1054 * o = 1 ∨ 2 ≤ 665 * e - 1054 * o := by
    clear hsand hsb hratio
    omega
  rcases hD_cases with hD1 | hD2
  · have hdiv : 665 * e = 1054 * o + 1 := by
      clear hsand hsb hratio
      omega
    obtain ⟨k, hk11, ho_eq, he_eq⟩ := d1_4m_cases o e ho1 ho_lt hdiv
    have hchk := List.all_eq_true.mp d1_4m_all_check k (List.mem_range.mpr hk11)
    have hstrict := of_decide_eq_true hchk
    rw [← ho_eq, ← he_eq] at hstrict
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hsand hstrict))
  · have h4 : 4 ≤ 2 ^ (665 * e - 1054 * o) := by
      have : 2 ^ 2 ≤ 2 ^ (665 * e - 1054 * o) := two_pow_mono_le hD2
      have h22 : (2 : Nat) ^ 2 = 4 := rfl
      omega
    have h4_mul : 4 * (10362 - 1) ^ o ≤ 10362 ^ o :=
      Nat.le_trans (Nat.mul_le_mul_right ((10362 - 1) ^ o) h4) hsb
    have hbern := bernoulli_nat_pow_sq 10362 o (by clear hsand hsb hratio h4_mul h4; omega)
    have h_low1 : 6551 ≤ 10362 - o / 2 := by
      clear hsand hsb hratio h4_mul h4 hbern
      omega
    have h_low2 : 6551 ≤ 10362 - (o - o / 2) := by
      clear hsand hsb hratio h4_mul h4 hbern
      omega
    have h_prod : 6551 * 6551 ≤ (10362 - o / 2) * (10362 - (o - o / 2)) :=
      Nat.mul_le_mul h_low1 h_low2
    have hbern' : 10362 ^ o * (6551 * 6551) ≤ 10362 * 10362 * (10362 - 1) ^ o :=
      Nat.le_trans (Nat.mul_le_mul_left (10362 ^ o) h_prod) hbern
    have hm1 : 4 * (10362 ^ o * (6551 * 6551)) ≤ 4 * (10362 * 10362 * (10362 - 1) ^ o) :=
      Nat.mul_le_mul_left 4 hbern'
    have hm2 : 4 * (10362 * 10362 * (10362 - 1) ^ o) = (10362 * 10362) * (4 * (10362 - 1) ^ o) :=
      Nat.mul_left_comm 4 (10362 * 10362) ((10362 - 1) ^ o)
    have hm3 : (10362 * 10362) * (4 * (10362 - 1) ^ o) ≤ (10362 * 10362) * 10362 ^ o :=
      Nat.mul_le_mul_left (10362 * 10362) h4_mul
    have hcomb := Nat.le_trans hm1 (by rw [hm2]; exact hm3)
    have hreord : 4 * (10362 ^ o * (6551 * 6551)) = (4 * (6551 * 6551)) * 10362 ^ o := by
      calc
        4 * (10362 ^ o * (6551 * 6551)) = 4 * ((6551 * 6551) * 10362 ^ o) := by
          rw [Nat.mul_comm (10362 ^ o) (6551 * 6551)]
        _ = (4 * (6551 * 6551)) * 10362 ^ o := (Nat.mul_assoc 4 (6551 * 6551) (10362 ^ o)).symm
    rw [hreord] at hcomb
    have hfin := Nat.le_of_mul_le_mul_right hcomb (one_le_pow_pos 10362 o (by decide))
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le d2_4m_num_contra hfin))

/-- Global Minimum Cycle Period Theorem at `2^22` (`p ≥ 19,700`):
    combining `nontrivial_cycle_all_ge_4194305` with `eliahou_cycle_sandwich` and `(665, 1054)`,
    every nontrivial Collatz cycle in `ℕ` must satisfy **`7,621 ≤ oddSteps p n`**,
    **`12,079 ≤ evenSteps p n`**, and total period **`19,700 ≤ p`**. -/
theorem nontrivial_cycle_min_period_19700 (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    7621 ≤ oddSteps p n ∧ 12079 ≤ evenSteps p n ∧ 19700 ≤ p := by
  have hge := nontrivial_cycle_all_ge_4194305 n p hn hp hcyc hnontriv
  have ⟨hratio, hsand⟩ := eliahou_cycle_sandwich 4194305 n p hn hp hcyc (fun j _ _ => hge j)
  have hodd_pos : 1 ≤ oddSteps p n := cycle_has_odd_step n p hn hp hcyc
  have hgap : 1054 * oddSteps p n + 1 ≤ 665 * evenSteps p n :=
    stern_brocot_lower_conv_step 665 1054 (oddSteps p n) (evenSteps p n)
      hodd_pos conv_665_1054_4m hratio
  have hodd_ge : 7621 ≤ oddSteps p n := by
    rcases Nat.lt_or_ge (oddSteps p n) 7621 with hlt | hge_o
    · exact False.elim (eliahou_4194305_excl (oddSteps p n) (evenSteps p n) hodd_pos hlt hratio hsand)
    · exact hge_o
  have heven_ge : 12079 ≤ evenSteps p n := by
    clear hge hratio hsand
    have : 1054 * 7621 + 1 ≤ 665 * evenSteps p n := by
      have hm := Nat.mul_le_mul_left 1054 hodd_ge
      omega
    omega
  have hsum := evenSteps_add_oddSteps p n
  exact ⟨hodd_ge, heven_ge, by omega⟩

end CollatzLean
