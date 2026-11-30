import CollatzLean.Sieve2MA

namespace CollatzLean

/-!
# Phase 14A (Part 2): Full `2,097,152 = 2^21` Verification & Global Minimum Cycle Period `p ≥ 12,824`

Completes the Mod-65,536 binary `DropTree` sieve over `q ∈ [7, 32)` (subtrees `(64, 31)` and `(64, 63)`),
stitched with `collatz_verified_up_to_500000` (`SternBrocotEliahou.lean`) to prove unconditionally:

1. `collatz_verified_up_to_2097152`: every integer `1 ≤ n ≤ 2,097,152 = 2^21` reaches `1` via pure kernel `decide`.
2. `no_nontrivial_cycle_up_to_2097152` & `nontrivial_cycle_all_ge_2097153`: every element of any nontrivial
   Collatz cycle must satisfy `2,097,153 ≤ iterCollatz j n`.
3. `nontrivial_cycle_min_period_12824`: combining `eliahou_cycle_sandwich 2097153` with Stern–Brocot
   `(665, 1054)` (`Q = 6,470`) and rational `D = 1` envelopes pushes the global minimum Collatz cycle
   period more than `3×` beyond Phase 11 (`4,229` → **`12,824`**):
   **`4,961 ≤ oddSteps p n ∧ 7,863 ≤ evenSteps p n ∧ 12,824 ≤ p`**.
-/

set_option maxRecDepth 40000 in
private theorem sub_64_31_a : checkSubtreeQRange 10 18 350 64 7 5 31 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_64_31_b : checkSubtreeQRange 10 18 350 64 12 5 31 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_64_31_c : checkSubtreeQRange 10 18 350 64 17 5 31 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_64_31_d : checkSubtreeQRange 10 18 350 64 22 5 31 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_64_31_e : checkSubtreeQRange 10 18 350 64 27 5 31 = true := by decide

theorem sieve2M_sub_64_31 (m : Nat) (hm2 : 2 ≤ m) (hmod : m % 64 = 31)
    (hq1 : 7 ≤ m / 65536) (hq2 : m / 65536 < 32) :
    ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  have h65 : (2 ^ 10 * 64 : Nat) = 65536 := rfl
  rcases Nat.lt_or_ge (m / 65536) 12 with h0 | h0
  · exact checkSubtreeQRange_sound 10 18 350 64 7 5 31 m sub_64_31_a (by omega) hm2 (by omega) hmod
      (by rw [h65]; omega) (by rw [h65]; omega)
  · rcases Nat.lt_or_ge (m / 65536) 17 with h1 | h1
    · exact checkSubtreeQRange_sound 10 18 350 64 12 5 31 m sub_64_31_b (by omega) hm2 (by omega) hmod
        (by rw [h65]; omega) (by rw [h65]; omega)
    · rcases Nat.lt_or_ge (m / 65536) 22 with h2 | h2
      · exact checkSubtreeQRange_sound 10 18 350 64 17 5 31 m sub_64_31_c (by omega) hm2 (by omega) hmod
          (by rw [h65]; omega) (by rw [h65]; omega)
      · rcases Nat.lt_or_ge (m / 65536) 27 with h3 | h3
        · exact checkSubtreeQRange_sound 10 18 350 64 22 5 31 m sub_64_31_d (by omega) hm2 (by omega) hmod
            (by rw [h65]; omega) (by rw [h65]; omega)
        · exact checkSubtreeQRange_sound 10 18 350 64 27 5 31 m sub_64_31_e (by omega) hm2 (by omega) hmod
            (by rw [h65]; omega) (by rw [h65]; omega)

set_option maxRecDepth 40000 in
private theorem sub_64_63_a : checkSubtreeQRange 10 18 350 64 7 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_64_63_b : checkSubtreeQRange 10 18 350 64 10 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_64_63_c : checkSubtreeQRange 10 18 350 64 13 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_64_63_d : checkSubtreeQRange 10 18 350 64 16 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_64_63_e : checkSubtreeQRange 10 18 350 64 19 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_64_63_f : checkSubtreeQRange 10 18 350 64 22 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_64_63_g : checkSubtreeQRange 10 18 350 64 25 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_64_63_h : checkSubtreeQRange 10 18 350 64 28 3 63 = true := by decide

set_option maxRecDepth 40000 in
private theorem sub_64_63_i : checkSubtreeQRange 10 18 350 64 31 1 63 = true := by decide

theorem sieve2M_sub_64_63 (m : Nat) (hm2 : 2 ≤ m) (hmod : m % 64 = 63)
    (hq1 : 7 ≤ m / 65536) (hq2 : m / 65536 < 32) :
    ∃ k, 1 ≤ iterCollatz k m ∧ iterCollatz k m < m := by
  have h65 : (2 ^ 10 * 64 : Nat) = 65536 := rfl
  rcases Nat.lt_or_ge (m / 65536) 10 with h0 | h0
  · exact checkSubtreeQRange_sound 10 18 350 64 7 3 63 m sub_64_63_a (by omega) hm2 (by omega) hmod
      (by rw [h65]; omega) (by rw [h65]; omega)
  · rcases Nat.lt_or_ge (m / 65536) 13 with h1 | h1
    · exact checkSubtreeQRange_sound 10 18 350 64 10 3 63 m sub_64_63_b (by omega) hm2 (by omega) hmod
        (by rw [h65]; omega) (by rw [h65]; omega)
    · rcases Nat.lt_or_ge (m / 65536) 16 with h2 | h2
      · exact checkSubtreeQRange_sound 10 18 350 64 13 3 63 m sub_64_63_c (by omega) hm2 (by omega) hmod
          (by rw [h65]; omega) (by rw [h65]; omega)
      · rcases Nat.lt_or_ge (m / 65536) 19 with h3 | h3
        · exact checkSubtreeQRange_sound 10 18 350 64 16 3 63 m sub_64_63_d (by omega) hm2 (by omega) hmod
            (by rw [h65]; omega) (by rw [h65]; omega)
        · rcases Nat.lt_or_ge (m / 65536) 22 with h4 | h4
          · exact checkSubtreeQRange_sound 10 18 350 64 19 3 63 m sub_64_63_e (by omega) hm2 (by omega) hmod
              (by rw [h65]; omega) (by rw [h65]; omega)
          · rcases Nat.lt_or_ge (m / 65536) 25 with h5 | h5
            · exact checkSubtreeQRange_sound 10 18 350 64 22 3 63 m sub_64_63_f (by omega) hm2 (by omega) hmod
                (by rw [h65]; omega) (by rw [h65]; omega)
            · rcases Nat.lt_or_ge (m / 65536) 28 with h6 | h6
              · exact checkSubtreeQRange_sound 10 18 350 64 25 3 63 m sub_64_63_g (by omega) hm2 (by omega) hmod
                  (by rw [h65]; omega) (by rw [h65]; omega)
              · rcases Nat.lt_or_ge (m / 65536) 31 with h7 | h7
                · exact checkSubtreeQRange_sound 10 18 350 64 28 3 63 m sub_64_63_h (by omega) hm2 (by omega) hmod
                    (by rw [h65]; omega) (by rw [h65]; omega)
                · exact checkSubtreeQRange_sound 10 18 350 64 31 1 63 m sub_64_63_i (by omega) hm2 (by omega) hmod
                    (by rw [h65]; omega) (by rw [h65]; omega)

private theorem nodeDrops_16_3 : nodeDrops 18 16 3 = true := by
  decide

/-- Machine-checked bounded convergence up to `2,097,152 = 2^21` via pure kernel `decide`. -/
theorem collatz_verified_up_to_2097152 :
    ∀ n, 1 ≤ n → n ≤ 2097152 → CollatzReachesOne n := by
  refine stopping_time_implies_bounded 2097152 ?_
  intro m hm2 hm_le
  rcases Nat.lt_or_ge m 500001 with hm_low | hm_high
  · obtain ⟨k, hk⟩ := collatz_verified_up_to_500000 m (by omega) (by omega)
    exact ⟨k, by rw [hk]; omega, by rw [hk]; omega⟩
  · rcases Nat.eq_or_lt_of_le hm_le with rfl | hm_lt
    · exact ⟨1, iterCollatz_pos 1 2097152 (by omega), even_drops_in_one 2097152 (by omega) rfl⟩
    · have hq1 : 7 ≤ m / 65536 := by omega
      have hq2 : m / 65536 < 32 := by omega
      rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
      · exact ⟨1, iterCollatz_pos 1 m (by omega), even_drops_in_one m hm2 hm0⟩
      · by_cases h4 : m % 4 = 1
        · exact ⟨3, iterCollatz_pos 3 m (by omega), mod4_eq_one_drops_in_three m (by omega) h4⟩
        · by_cases h16_3 : m % 16 = 3
          · have hnd : nodeDrops 18 16 (m % 16) = true := by rw [h16_3]; exact nodeDrops_16_3
            exact nodeDrops_sound_2m 18 16 m (by omega) hm2 hnd
          · by_cases h16_7 : m % 16 = 7
            · exact sieve2M_sub_16_7 m hm2 h16_7 hq1 hq2
            · by_cases h16_11 : m % 16 = 11
              · exact sieve2M_sub_16_11 m hm2 h16_11 hq1 hq2
              · by_cases h32_15 : m % 32 = 15
                · exact sieve2M_sub_32_15 m hm2 h32_15 hq1 hq2
                · by_cases h64_31 : m % 64 = 31
                  · exact sieve2M_sub_64_31 m hm2 h64_31 hq1 hq2
                  · have h64_63 : m % 64 = 63 := by omega
                    exact sieve2M_sub_64_63 m hm2 h64_63 hq1 hq2

/-- No integer `n ∈ [1, 2,097,152]` can belong to a nontrivial Collatz cycle. -/
theorem no_nontrivial_cycle_up_to_2097152 :
    ∀ n p, 1 ≤ n → n ≤ 2097152 → 1 ≤ p → iterCollatz p n = n →
      n = 1 ∨ n = 2 ∨ n = 4 := by
  intro n p hn1 hn_le hp hcyc
  exact periodic_reaches_one_in_trivial_cycle n p hp hcyc
    (collatz_verified_up_to_2097152 n hn1 hn_le)

/-- Every element visited along any nontrivial Collatz cycle satisfies `2,097,153 ≤ iterCollatz j n`. -/
theorem nontrivial_cycle_all_ge_2097153 (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    ∀ j, 2097153 ≤ iterCollatz j n := by
  intro j
  rcases Nat.lt_or_ge (iterCollatz j n) 2097153 with hj_lt | hj_ge
  · exfalso
    have hj_pos : 1 ≤ iterCollatz j n := iterCollatz_pos j n hn
    obtain ⟨k, hk⟩ := collatz_verified_up_to_2097152 (iterCollatz j n) hj_pos (by omega)
    have hreach_n : CollatzReachesOne n := ⟨j + k, by rw [iterCollatz_add]; exact hk⟩
    exact hnontriv (periodic_reaches_one_in_trivial_cycle n p hp hcyc hreach_n)
  · exact hj_ge

private theorem pow_le_pow_left_2m {a b m : Nat} (h : a ≤ b) : a ^ m ≤ b ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

set_option exponentiation.threshold 4096 in
private theorem conv_665_1054_2m :
    2 ^ 1054 < 3 ^ 665 ∧
    3 ^ 306 * 979 ≤ 2 ^ 485 * 978 ∧
    3 ^ 665 * 22906 ≤ 2 ^ 1054 * 22907 := by
  decide

set_option exponentiation.threshold 4096 in
private theorem sb_2097153_Q :
    (3 * 2097153 + 1) ^ 665 * 6469 ≤ 2 ^ 1054 * 2097153 ^ 665 * 6470 := by
  decide

private theorem d1_2m_num_contra :
    978 * 22907 ^ 6 * 6291460 < 979 * 22906 ^ 6 * 6287164 := by
  decide

private theorem d2_2m_num_contra :
    6470 * 6470 < 4 * (3990 * 3990) := by
  decide

private theorem pow_ratio_mono_2m (a b k N : Nat) (hab : a ≤ b) (hk : k ≤ N) :
    a ^ N * b ^ k ≤ b ^ N * a ^ k := by
  have hsplit : N = k + (N - k) := by omega
  rw [hsplit, Nat.pow_add, Nat.pow_add]
  have h1 : a ^ (N - k) ≤ b ^ (N - k) := pow_le_pow_left_2m hab
  have hm := Nat.mul_le_mul_left (a ^ k * b ^ k) h1
  have hL : (a ^ k * b ^ k) * a ^ (N - k) = (a ^ k * a ^ (N - k)) * b ^ k := by
    rw [Nat.mul_right_comm]
  have hR : (a ^ k * b ^ k) * b ^ (N - k) = (b ^ k * b ^ (N - k)) * a ^ k := by
    rw [Nat.mul_comm (a ^ k) (b ^ k), Nat.mul_right_comm]
  rw [hL, hR] at hm
  exact hm

set_option exponentiation.threshold 4096 in
private theorem eliahou_d1_2m_excl (k : Nat) (hk : k ≤ 6)
    (hsand : 2 ^ (485 + 1054 * k) * 2097153 ^ (306 + 665 * k) ≤
      (3 * 2097153 + 1) ^ (306 + 665 * k)) : False := by
  let o := 306 + 665 * k
  let e := 485 + 1054 * k
  have ho_le : o ≤ 4296 := by omega
  have h3o_mul : 2 ^ e * 6291459 ^ o ≤ 3 ^ o * 6291460 ^ o := by
    have hmul := Nat.mul_le_mul_right (3 ^ o) hsand
    have h629 : 2097153 * 3 = 6291459 := rfl
    have h630 : 3 * 2097153 + 1 = 6291460 := rfl
    rw [h630] at hmul
    have hL : 2 ^ e * 6291459 ^ o = 2 ^ e * 2097153 ^ o * 3 ^ o := by
      rw [← h629, Nat.mul_pow, Nat.mul_assoc]
    rw [hL, Nat.mul_comm (3 ^ o)]
    exact hmul
  have hbern := bernoulli_nat_pow 6291460 o (by omega)
  have hsub1 : 6291460 - 1 = 6291459 := rfl
  have hlow : 6287164 ≤ 6291460 - o := by omega
  rw [hsub1] at hbern
  have hbern' : 6291460 ^ o * 6287164 ≤ 6291460 * 6291459 ^ o :=
    Nat.le_trans (Nat.mul_le_mul_left (6291460 ^ o) hlow) hbern
  have hlin : 2 ^ e * 6287164 ≤ 3 ^ o * 6291460 := by
    have hm1 := Nat.mul_le_mul_right 6287164 h3o_mul
    have hm2 := Nat.mul_le_mul_left (3 ^ o) hbern'
    have hcomb : 2 ^ e * 6291459 ^ o * 6287164 ≤ 3 ^ o * (6291460 * 6291459 ^ o) := by
      calc
        2 ^ e * 6291459 ^ o * 6287164 ≤ (3 ^ o * 6291460 ^ o) * 6287164 := hm1
        _ = 3 ^ o * (6291460 ^ o * 6287164) := Nat.mul_assoc _ _ _
        _ ≤ 3 ^ o * (6291460 * 6291459 ^ o) := hm2
    have hL : 2 ^ e * 6291459 ^ o * 6287164 = (2 ^ e * 6287164) * 6291459 ^ o :=
      Nat.mul_right_comm _ _ _
    have hR : 3 ^ o * (6291460 * 6291459 ^ o) = (3 ^ o * 6291460) * 6291459 ^ o :=
      (Nat.mul_assoc _ _ _).symm
    rw [hL, hR] at hcomb
    exact Nat.le_of_mul_le_mul_right hcomb (one_le_pow_pos 6291459 o (by omega))
  have hlow_k : (3 ^ 665 * 22906) ^ k ≤ (2 ^ 1054 * 22907) ^ k :=
    pow_le_pow_left_2m conv_665_1054_2m.2.2
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hlow_k
  have hprod_k := Nat.mul_le_mul conv_665_1054_2m.2.1 hlow_k
  have hL_o : (3 ^ 306 * 979) * (3 ^ (665 * k) * 22906 ^ k) =
      3 ^ o * (979 * 22906 ^ k) := by
    dsimp [o]
    rw [Nat.pow_add]
    calc
      (3 ^ 306 * 979) * (3 ^ (665 * k) * 22906 ^ k)
          = 3 ^ 306 * (979 * (3 ^ (665 * k) * 22906 ^ k)) := Nat.mul_assoc _ _ _
      _ = 3 ^ 306 * (3 ^ (665 * k) * (979 * 22906 ^ k)) := by rw [Nat.mul_left_comm 979]
      _ = (3 ^ 306 * 3 ^ (665 * k)) * (979 * 22906 ^ k) := (Nat.mul_assoc _ _ _).symm
  have hR_e : (2 ^ 485 * 978) * (2 ^ (1054 * k) * 22907 ^ k) =
      2 ^ e * (978 * 22907 ^ k) := by
    dsimp [e]
    rw [Nat.pow_add]
    calc
      (2 ^ 485 * 978) * (2 ^ (1054 * k) * 22907 ^ k)
          = 2 ^ 485 * (978 * (2 ^ (1054 * k) * 22907 ^ k)) := Nat.mul_assoc _ _ _
      _ = 2 ^ 485 * (2 ^ (1054 * k) * (978 * 22907 ^ k)) := by rw [Nat.mul_left_comm 978]
      _ = (2 ^ 485 * 2 ^ (1054 * k)) * (978 * 22907 ^ k) := (Nat.mul_assoc _ _ _).symm
  rw [hL_o, hR_e] at hprod_k
  have hmono := pow_ratio_mono_2m 22906 22907 k 6 (by decide) hk
  have hbound6 : 3 ^ o * (979 * 22906 ^ 6) ≤ 2 ^ e * (978 * 22907 ^ 6) := by
    have hm1 := Nat.mul_le_mul_right (22907 ^ 6) hprod_k
    have hm2 := Nat.mul_le_mul_left (3 ^ o * 979) hmono
    have hstep1 :
        3 ^ o * (979 * 22906 ^ 6) * 22907 ^ k ≤ 3 ^ o * (979 * 22906 ^ k) * 22907 ^ 6 := by
      have hl : 3 ^ o * (979 * 22906 ^ 6) * 22907 ^ k =
          (3 ^ o * 979) * (22906 ^ 6 * 22907 ^ k) := by
        rw [← Nat.mul_assoc (3 ^ o) 979 (22906 ^ 6), Nat.mul_assoc (3 ^ o * 979)]
      have hr : 3 ^ o * (979 * 22906 ^ k) * 22907 ^ 6 =
          (3 ^ o * 979) * (22907 ^ 6 * 22906 ^ k) := by
        rw [← Nat.mul_assoc (3 ^ o) 979 (22906 ^ k), Nat.mul_assoc (3 ^ o * 979),
            Nat.mul_comm (22906 ^ k)]
      rw [hl, hr]
      exact hm2
    have hstep2 := Nat.le_trans hstep1 hm1
    have hr_swap : 2 ^ e * (978 * 22907 ^ k) * 22907 ^ 6 =
        2 ^ e * (978 * 22907 ^ 6) * 22907 ^ k := by
      calc
        2 ^ e * (978 * 22907 ^ k) * 22907 ^ 6
            = (2 ^ e * 978) * 22907 ^ k * 22907 ^ 6 := by
                rw [← Nat.mul_assoc (2 ^ e) 978 (22907 ^ k)]
        _ = (2 ^ e * 978) * (22907 ^ k * 22907 ^ 6) := Nat.mul_assoc _ _ _
        _ = (2 ^ e * 978) * (22907 ^ 6 * 22907 ^ k) := by
                rw [Nat.mul_comm (22907 ^ k) (22907 ^ 6)]
        _ = (2 ^ e * 978) * 22907 ^ 6 * 22907 ^ k := (Nat.mul_assoc _ _ _).symm
        _ = 2 ^ e * (978 * 22907 ^ 6) * 22907 ^ k := by
                rw [Nat.mul_assoc (2 ^ e) 978 (22907 ^ 6)]
    rw [hr_swap] at hstep2
    exact Nat.le_of_mul_le_mul_right hstep2 (one_le_pow_pos 22907 k (by omega))
  have hcomb := Nat.mul_le_mul hbound6 hlin
  have hL_fin :
      (3 ^ o * (979 * 22906 ^ 6)) * (2 ^ e * 6287164) =
        (3 ^ o * 2 ^ e) * (979 * 22906 ^ 6 * 6287164) := by
    calc
      (3 ^ o * (979 * 22906 ^ 6)) * (2 ^ e * 6287164)
          = 3 ^ o * ((979 * 22906 ^ 6) * (2 ^ e * 6287164)) := Nat.mul_assoc _ _ _
      _ = 3 ^ o * (2 ^ e * (979 * 22906 ^ 6 * 6287164)) := by
            rw [Nat.mul_left_comm (979 * 22906 ^ 6)]
      _ = (3 ^ o * 2 ^ e) * (979 * 22906 ^ 6 * 6287164) := (Nat.mul_assoc _ _ _).symm
  have hR_fin :
      (2 ^ e * (978 * 22907 ^ 6)) * (3 ^ o * 6291460) =
        (3 ^ o * 2 ^ e) * (978 * 22907 ^ 6 * 6291460) := by
    calc
      (2 ^ e * (978 * 22907 ^ 6)) * (3 ^ o * 6291460)
          = 2 ^ e * ((978 * 22907 ^ 6) * (3 ^ o * 6291460)) := Nat.mul_assoc _ _ _
      _ = 2 ^ e * (3 ^ o * (978 * 22907 ^ 6 * 6291460)) := by
            rw [Nat.mul_left_comm (978 * 22907 ^ 6)]
      _ = (3 ^ o * 2 ^ e) * (978 * 22907 ^ 6 * 6291460) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ e) (3 ^ o)]
  rw [hL_fin, hR_fin] at hcomb
  have hpos : 0 < 3 ^ o * 2 ^ e :=
    Nat.mul_pos (one_le_pow_pos 3 o (by omega)) (one_le_pow_pos 2 e (by omega))
  have hfin := Nat.le_of_mul_le_mul_left hcomb hpos
  exact Nat.not_le_of_lt d1_2m_num_contra hfin

private theorem d1_2m_cases (o e : Nat) (ho1 : 1 ≤ o) (ho_lt : o < 4961)
    (hdiv : 665 * e = 1054 * o + 1) :
    ∃ k, k ≤ 6 ∧ o = 306 + 665 * k ∧ e = 485 + 1054 * k := by
  have hmul : 665 * (359 * e) = 665 * (569 * o) + (o + 359) := by
    calc
      665 * (359 * e) = 359 * (665 * e) := Nat.mul_left_comm _ _ _
      _ = 359 * (1054 * o + 1) := by rw [hdiv]
      _ = 378386 * o + 359 := by omega
      _ = 665 * (569 * o) + (o + 359) := by omega
  have hgt : 665 * (569 * o) < 665 * (359 * e) := by omega
  have h569_lt : 569 * o < 359 * e := by
    rcases Nat.lt_or_ge (569 * o) (359 * e) with hlt | hge
    · exact hlt
    · have : 665 * (359 * e) ≤ 665 * (569 * o) := Nat.mul_le_mul_left 665 hge
      omega
  let q := 359 * e - 569 * o
  have hq_pos : 1 ≤ q := by omega
  have ho359 : o + 359 = 665 * q := by omega
  let k := q - 1
  have ho_eq : o = 306 + 665 * k := by omega
  have hk_le : k ≤ 6 := by omega
  have he_eq : e = 485 + 1054 * k := by
    have h306 : 1054 * 306 + 1 = 665 * 485 := rfl
    omega
  exact ⟨k, hk_le, ho_eq, he_eq⟩

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 4096 in
private theorem eliahou_2097153_excl (o e : Nat) (ho1 : 1 ≤ o) (ho_lt : o < 4961)
    (hratio : 3 ^ o < 2 ^ e) (hsand : 2 ^ e * 2097153 ^ o ≤ (3 * 2097153 + 1) ^ o) :
    False := by
  have hgap : 1054 * o + 1 ≤ 665 * e :=
    stern_brocot_lower_conv_step 665 1054 o e ho1 conv_665_1054_2m.1 hratio
  have hsb := stern_brocot_eliahou_ineq 2097153 6470 665 1054 o e ho1 (by omega) (by omega)
    (by omega) conv_665_1054_2m.1 hratio hsand sb_2097153_Q
  have hD_cases : 665 * e - 1054 * o = 1 ∨ 2 ≤ 665 * e - 1054 * o := by omega
  rcases hD_cases with hD1 | hD2
  · obtain ⟨k, hk6, rfl, rfl⟩ := d1_2m_cases o e ho1 ho_lt (by omega)
    exact eliahou_d1_2m_excl k hk6 hsand
  · have h4 : 4 ≤ 2 ^ (665 * e - 1054 * o) := by
      have : 2 ^ 2 ≤ 2 ^ (665 * e - 1054 * o) := two_pow_mono_le hD2
      have h22 : 2 ^ 2 = 4 := rfl
      omega
    have h4_mul : 4 * 6469 ^ o ≤ 6470 ^ o := by
      have hm := Nat.mul_le_mul_right (6469 ^ o) h4
      have h6469 : 6470 - 1 = 6469 := rfl
      rw [h6469] at hsb
      exact Nat.le_trans hm hsb
    have hbern := bernoulli_nat_pow_sq 6470 o (by omega)
    have h_low1 : 3990 ≤ 6470 - o / 2 := by omega
    have h_low2 : 3990 ≤ 6470 - (o - o / 2) := by omega
    have h_prod : 3990 * 3990 ≤ (6470 - o / 2) * (6470 - (o - o / 2)) :=
      Nat.mul_le_mul h_low1 h_low2
    have hbern' : 6470 ^ o * (3990 * 3990) ≤ 6470 * 6470 * 6469 ^ o := by
      have hl := Nat.mul_le_mul_left (6470 ^ o) h_prod
      exact Nat.le_trans hl (by rw [Nat.mul_assoc 6470 6470] at hbern ⊢; exact hbern)
    have hm1 : 4 * (6470 ^ o * (3990 * 3990)) ≤ 4 * (6470 * 6470 * 6469 ^ o) :=
      Nat.mul_le_mul_left 4 hbern'
    have hm2 : 4 * (6470 * 6470 * 6469 ^ o) = (6470 * 6470) * (4 * 6469 ^ o) := by
      rw [Nat.mul_left_comm 4 (6470 * 6470)]
    have hm3 : (6470 * 6470) * (4 * 6469 ^ o) ≤ (6470 * 6470) * 6470 ^ o :=
      Nat.mul_le_mul_left (6470 * 6470) h4_mul
    have hcomb := Nat.le_trans hm1 (by rw [hm2]; exact hm3)
    have hreord : 4 * (6470 ^ o * (3990 * 3990)) = (4 * (3990 * 3990)) * 6470 ^ o := by
      calc
        4 * (6470 ^ o * (3990 * 3990)) = 4 * ((3990 * 3990) * 6470 ^ o) := by
          rw [Nat.mul_comm (6470 ^ o) (3990 * 3990)]
        _ = (4 * (3990 * 3990)) * 6470 ^ o := (Nat.mul_assoc 4 (3990 * 3990) (6470 ^ o)).symm
    rw [hreord] at hcomb
    have hfin := Nat.le_of_mul_le_mul_right hcomb (one_le_pow_pos 6470 o (by omega))
    exact Nat.not_le_of_lt d2_2m_num_contra hfin

/-- Global Minimum Cycle Period Theorem (`p ≥ 12,824`):
    combining `nontrivial_cycle_all_ge_2097153` with `eliahou_cycle_sandwich` and `(665, 1054)`,
    every nontrivial Collatz cycle in `ℕ` must satisfy **`4,961 ≤ oddSteps p n`**,
    **`7,863 ≤ evenSteps p n`**, and total period **`12,824 ≤ p`**. -/
theorem nontrivial_cycle_min_period_12824 (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hcyc : iterCollatz p n = n) (hnontriv : ¬ (n = 1 ∨ n = 2 ∨ n = 4)) :
    4961 ≤ oddSteps p n ∧ 7863 ≤ evenSteps p n ∧ 12824 ≤ p := by
  have hge := nontrivial_cycle_all_ge_2097153 n p hn hp hcyc hnontriv
  have ⟨hratio, hsand⟩ := eliahou_cycle_sandwich 2097153 n p hn hp hcyc (fun j _ _ => hge j)
  have hodd_pos : 1 ≤ oddSteps p n := cycle_has_odd_step n p hn hp hcyc
  have hgap : 1054 * oddSteps p n + 1 ≤ 665 * evenSteps p n :=
    stern_brocot_lower_conv_step 665 1054 (oddSteps p n) (evenSteps p n)
      hodd_pos conv_665_1054_2m.1 hratio
  have hodd_ge : 4961 ≤ oddSteps p n := by
    rcases Nat.lt_or_ge (oddSteps p n) 4961 with hlt | hge_o
    · exact False.elim (eliahou_2097153_excl (oddSteps p n) (evenSteps p n) hodd_pos hlt hratio hsand)
    · exact hge_o
  have heven_ge : 7863 ≤ evenSteps p n := by omega
  have hsum := evenSteps_add_oddSteps p n
  exact ⟨hodd_ge, heven_ge, by omega⟩

end CollatzLean
