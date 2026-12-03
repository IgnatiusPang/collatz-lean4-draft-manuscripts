/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import InvariantFilterSoundness.ArchimedeanCarryIslands

/-!
# Wave-5 Sharp `(2k - 1)` Carry-Island Ceiling & Injective Hamming-Ball Pinch (`InjectiveHammingCarryPinch`)

Completes the structural synthesis uncovered across the `25,057` certified refutations and
`ArchimedeanCarryIslands.lean` by pairing binary coordinates `(L₂, s₂, z₂, c)` with
**orbit injectivity** (`Set.InjOn orb (Finset.range m)`) along any minimal periodic odd
Syracuse cycle:

1. **Sharp `(2k - 1)` `00`-Island Carry Ceiling (`Side A`):**
   Proves `carries₂(2q, q) + 2 ≤ L₂(3q)` for all `q ≥ 1` (`carries_mul_three_add_two_le_bitLength2`),
   lifts `00`-barrier carry splitting inductively to any `k`-island odd integer `n`
   (`k_island_archimedean_carry_ceiling`: `c(n) + v₂(n + 1) + (2k - 1) ≤ L₂(3n + 1)`), and
   constructs the recursive `(1001)` witness family achieving exact equality for every `k ≥ 1`
   (`k_island_carry_ceiling_is_sharp`).
2. **Orbit-Injective Dyadic Prefix Growth (`L̄₂ → ∞` as `m → ∞`):**
   Bounds odd integers of bounded bit-length (`card_odd_bitLength2_le_pow`: `≤ 2 ^ B`) and deduces
   `(B + 2) * (m - 2 ^ B) ≤ ∑ t < m, L₂(orb t)` (`injective_cycle_bitLength2_sum_lower_bound`).
3. **Exact Hamming-Ball & Dyadic Zero-Bit Shell Bounds + Baker-Window Pinch:**
   Proves `card_lt_two_pow_popcount2_le_sum_choose` and `card_dyadic_shell_zeroBits2_le_sum_choose`
   by pure parity induction (`Nat.choose_succ_succ`), and combines them with `W2-B1` halving-budget
   conservation to prove `injective_cycle_hamming_carry_pinch` — forcing `s₂`, `z₂`, and `c + v₂`
   cycle sums to diverge (`ω(1)`) inside Baker-bounded windows as `m → ∞`.
4. **Formal `F3` Rational Dyadic-Shell Mirage Barrier (`Side B`):**
   Proves `f3_rational_dyadic_shell_telescoping_barrier`, demonstrating why `#{τ = 2} + m = S`
   holds automatically for *every* positive rational `F3` ghost (`wEvader37`: `14 + 23 = 37`) and
   cannot constrain `{11010, 110}` shifts across `ℚ_odd`.
-/

namespace InvariantFilterSoundness

open scoped BigOperators

private lemma padicValNat_two_odd_loc (k : ℕ) : padicValNat 2 (2 * k + 1) = 0 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd (by omega)

private lemma padicValNat_two_mul_loc {k : ℕ} (hk : k ≠ 0) :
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

private lemma two_mul_popcount2_add_two_le_three_mul {q : ℕ} (hq : 1 ≤ q) :
    2 * popcount2 q + 2 ≤ bitLength2 (3 * q) + popcount2 (3 * q) := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    rcases Nat.even_or_odd' q with ⟨k, rfl | rfl⟩
    · have hk1 : 1 ≤ k := by omega
      have h3k0 : 3 * k ≠ 0 := by omega
      rw [show 3 * (2 * k) = 2 * (3 * k) by ring, popcount2_two_mul,
        popcount2_two_mul, bitLength2_two_mul h3k0]
      have ihk := ih k (by omega) hk1
      omega
    · rw [show 3 * (2 * k + 1) = 2 * (3 * k + 1) + 1 by ring,
        popcount2_two_mul_add_one, popcount2_two_mul_add_one, bitLength2_two_mul_add_one]
      have hdual := (popcount2_add_le_bitLength2_add_popcount2 (2 * k) k).2
      rw [popcount2_two_mul, show 2 * k + k + 1 = 3 * k + 1 by ring] at hdual
      omega

/-- **Base Multiplicative Carry Ceiling:**
For every positive integer `q ≥ 1`, adding `2q + q` consumes at least two fewer carries than the
bit-length of `3q`: `carries₂(2q, q) + 2 ≤ L₂(3q)`. -/
theorem carries_mul_three_add_two_le_bitLength2 {q : ℕ} (hq : 1 ≤ q) :
    carries2 (2 * q) q + 2 ≤ bitLength2 (3 * q) := by
  have hbound := two_mul_popcount2_add_two_le_three_mul hq
  have hsub : popcount2 (3 * q) ≤ popcount2 q + popcount2 q := by
    rw [show 3 * q = 2 * q + q by ring]
    simpa [popcount2_two_mul] using popcount2_add_le (2 * q) q
  unfold carries2
  rw [show 2 * q + q = 3 * q by ring, popcount2_two_mul]
  omega

/-- Inductive characterisation of odd integers whose binary expansion splits across `k - 1`
`00`-gaps into `k ≥ 1` non-empty carry islands. -/
inductive HasKCarryIslands : ℕ → ℕ → Prop where
  | single (j : ℕ) : HasKCarryIslands 1 (2 * j + 1)
  | split {k m q r : ℕ} (hm : 3 ≤ m) (hq : 1 ≤ q) (hr_lt : r < 2 ^ (m - 2))
      (hr : HasKCarryIslands k r) : HasKCarryIslands (k + 1) (2 ^ m * q + r)

private lemma bitLength2_le_of_lt_two_pow {x m : ℕ} (hx : x < 2 ^ m) : bitLength2 x ≤ m := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · obtain ⟨hlo, _⟩ := bitLength2_bounds (Nat.pos_of_ne_zero hx0)
    by_contra hgt
    have hm_le : m ≤ bitLength2 x - 1 := by omega
    have hpow : 2 ^ m ≤ 2 ^ (bitLength2 x - 1) := Nat.pow_le_pow_right (by decide) hm_le
    omega

private lemma bitLength2_shift_add_eq {m a b : ℕ} (ha : 1 ≤ a) (hb : b < 2 ^ m) :
    bitLength2 (2 ^ m * a + b) = m + bitLength2 a := by
  obtain ⟨hlo, hhi⟩ := bitLength2_bounds ha
  have hLa_pos : 0 < bitLength2 a := bitLength2_pos_of_ne_zero (by omega)
  have hexp : (bitLength2 a - 1) + 1 = bitLength2 a := by omega
  have hpow_lo : 2 ^ (m + bitLength2 a - 1) = 2 ^ m * 2 ^ (bitLength2 a - 1) := by
    rw [show m + bitLength2 a - 1 = m + (bitLength2 a - 1) by omega, pow_add]
  have hpow_hi : 2 ^ (m + bitLength2 a) = 2 ^ m * 2 ^ bitLength2 a := by
    rw [pow_add]
  have h1 : 2 ^ m * 2 ^ (bitLength2 a - 1) ≤ 2 ^ m * a + b := by
    have hm1 : 2 ^ m * 2 ^ (bitLength2 a - 1) ≤ 2 ^ m * a := Nat.mul_le_mul_left _ hlo
    omega
  have h2 : 2 ^ m * a + b < 2 ^ m * 2 ^ bitLength2 a := by
    have ha_le : a + 1 ≤ 2 ^ bitLength2 a := hhi
    have hm1 : 2 ^ m * (a + 1) ≤ 2 ^ m * 2 ^ bitLength2 a := Nat.mul_le_mul_left _ ha_le
    rw [mul_add, mul_one] at hm1
    omega
  refine bitLength2_eq_of_bounds ?_ ?_ ?_ (by omega)
  · have hp : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
    exact Nat.lt_of_lt_of_le (Nat.mul_pos hp (by omega)) (Nat.le_add_right _ _)
  · rw [hpow_lo]; exact h1
  · rw [hpow_hi]; exact h2

private lemma padicValNat_two_shift_add {m q s : ℕ} (hs0 : 0 < s) (hs_lt : s < 2 ^ m) :
    padicValNat 2 (2 ^ m * q + s) = padicValNat 2 s := by
  induction m using Nat.strongRecOn generalizing q s with
  | ind m ih =>
    rcases Nat.even_or_odd' s with ⟨u, rfl | rfl⟩
    · have hu0 : 0 < u := by omega
      have hm2 : 2 ≤ m := by
        by_contra hlt
        have hm1 : m ≤ 1 := by omega
        have hp : 2 ^ m ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hm1
        omega
      have hm_eq : (m - 1) + 1 = m := by omega
      have hp_eq : 2 ^ m = 2 * 2 ^ (m - 1) := by
        calc 2 ^ m = 2 ^ ((m - 1) + 1) := congrArg (2 ^ ·) hm_eq.symm
        _ = 2 * 2 ^ (m - 1) := by rw [pow_succ']
      have hu_lt : u < 2 ^ (m - 1) := by omega
      rw [show 2 ^ m * q + 2 * u = 2 * (2 ^ (m - 1) * q + u) by rw [hp_eq]; ring]
      rw [padicValNat_two_mul_loc (by omega), padicValNat_two_mul_loc (by omega)]
      rw [ih (m - 1) (by omega) hu0 hu_lt]
    · have hm1 : 1 ≤ m := by
        by_contra hlt
        have hm0 : m = 0 := by omega
        subst hm0
        simp at hs_lt
      have hp_even : ∃ p, 2 ^ m = 2 * p := by
        refine ⟨2 ^ (m - 1), ?_⟩
        calc 2 ^ m = 2 ^ ((m - 1) + 1) := congrArg (2 ^ ·) (by omega)
        _ = 2 * 2 ^ (m - 1) := by rw [pow_succ']
      obtain ⟨p, hp⟩ := hp_even
      rw [show 2 ^ m * q + (2 * u + 1) = 2 * (p * q + u) + 1 by rw [hp]; ring]
      rw [padicValNat_two_odd_loc, padicValNat_two_odd_loc]

/-- **Universal Sharp `(2k - 1)` Carry-Island Ceiling (`Side A`):**
Every odd integer `n` partitioned by `k - 1` binary `00`-gaps into `k` carry islands satisfies
`carries₂(2n, n + 1) + v₂(n + 1) + (2 * k - 1) ≤ L₂(3n + 1)`. -/
theorem k_island_archimedean_carry_ceiling {k n : ℕ} (h : HasKCarryIslands k n) :
    1 ≤ k ∧ n % 2 = 1 ∧
      carries2 (2 * n) (n + 1) + padicValNat 2 (n + 1) + (2 * k - 1) ≤
        bitLength2 (3 * n + 1) := by
  induction h with
  | single j =>
    refine ⟨le_rfl, by omega, syracuse_archimedean_carry_ceiling j⟩
  | @split k m q r hm hq hr_lt hr ih =>
    obtain ⟨hk1, hr_odd, hceil_r⟩ := ih
    have hm_eq : 2 + (m - 2) = m := by omega
    have hp4 : 2 ^ m = 4 * 2 ^ (m - 2) := by
      calc 2 ^ m = 2 ^ (2 + (m - 2)) := congrArg (2 ^ ·) hm_eq.symm
      _ = 4 * 2 ^ (m - 2) := by rw [pow_add]; ring
    have hr1_lt : r + 1 < 2 ^ m := by
      have hp1 : 1 ≤ 2 ^ (m - 2) := Nat.one_le_pow _ _ (by decide)
      omega
    have h3r1_lt : 3 * r + 1 < 2 ^ m := by omega
    have hn_odd : (2 ^ m * q + r) % 2 = 1 := by
      have hm1 : 1 ≤ m := by omega
      have hp2 : 2 ∣ 2 ^ m := by
        rw [show m = (m - 1) + 1 by omega, pow_succ']
        exact dvd_mul_right 2 _
      obtain ⟨p, hp⟩ := hp2
      rw [hp, mul_assoc]
      omega
    have hsplit := (double_zero_barrier_splits_syracuse_carries m q r hm hr_lt).2
    have hv_eq : padicValNat 2 (2 ^ m * q + r + 1) = padicValNat 2 (r + 1) := by
      rw [show 2 ^ m * q + r + 1 = 2 ^ m * q + (r + 1) by ring]
      exact padicValNat_two_shift_add (by omega) hr1_lt
    have hL_eq : bitLength2 (3 * (2 ^ m * q + r) + 1) = m + bitLength2 (3 * q) := by
      rw [show 3 * (2 ^ m * q + r) + 1 = 2 ^ m * (3 * q) + (3 * r + 1) by ring]
      exact bitLength2_shift_add_eq (by omega) h3r1_lt
    have hLr_le : bitLength2 (3 * r + 1) ≤ m := bitLength2_le_of_lt_two_pow h3r1_lt
    have hcq := carries_mul_three_add_two_le_bitLength2 hq
    refine ⟨by omega, hn_odd, ?_⟩
    rw [hsplit, hv_eq, hL_eq]
    omega

/-- Recursive `(1001)` island witness family `u₀ = 1`, `u_{k+1} = 3 · 2^{4k+3} + u_k`
(`1₂, 11001₂, 10011001₂, ...`) achieving **exact** equality in the `(2k - 1)` ceiling. -/
def islandSharpWitness : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ (4 * k + 3) * 3 + islandSharpWitness k

private lemma popcount2_one_loc : popcount2 1 = 1 := by
  rw [show (1 : ℕ) = 2 * 0 + 1 by decide, popcount2_two_mul_add_one, popcount2_zero]

private lemma popcount2_two_loc : popcount2 2 = 1 := by
  rw [show (2 : ℕ) = 2 * 1 by decide, popcount2_two_mul, popcount2_one_loc]

private lemma popcount2_three_loc : popcount2 3 = 2 := by
  rw [show (3 : ℕ) = 2 * 1 + 1 by decide, popcount2_two_mul_add_one, popcount2_one_loc]

private lemma popcount2_four_loc : popcount2 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, popcount2_two_mul, popcount2_two_loc]

private lemma popcount2_six_loc : popcount2 6 = 2 := by
  rw [show (6 : ℕ) = 2 * 3 by decide, popcount2_two_mul, popcount2_three_loc]

private lemma popcount2_nine_loc : popcount2 9 = 2 := by
  rw [show (9 : ℕ) = 2 * 4 + 1 by decide, popcount2_two_mul_add_one, popcount2_four_loc]

private lemma carries2_two_two : carries2 2 2 = 1 := by
  unfold carries2
  rw [show (2 : ℕ) + 2 = 4 by decide, popcount2_two_loc, popcount2_four_loc]

private lemma carries2_six_three : carries2 6 3 = 2 := by
  unfold carries2
  rw [show (6 : ℕ) + 3 = 9 by decide, popcount2_six_loc, popcount2_three_loc, popcount2_nine_loc]

private lemma bitLength2_four : bitLength2 4 = 3 :=
  bitLength2_eq_of_bounds (by decide) (by norm_num) (by norm_num) (by decide)

private lemma bitLength2_nine : bitLength2 9 = 4 :=
  bitLength2_eq_of_bounds (by decide) (by norm_num) (by norm_num) (by decide)

/-- **Universal Sharpness of the `(2k - 1)` Carry-Island Ceiling:**
For every `k : ℕ`, `islandSharpWitness k` has `k + 1` carry islands and hits **exact equality**
`carries₂(2 u_k, u_k + 1) + v₂(u_k + 1) + (2(k + 1) - 1) = L₂(3 u_k + 1) = 4k + 3`. -/
theorem k_island_carry_ceiling_is_sharp (k : ℕ) :
    HasKCarryIslands (k + 1) (islandSharpWitness k) ∧
      islandSharpWitness k < 2 ^ (4 * k + 1) ∧
      bitLength2 (3 * islandSharpWitness k + 1) = 4 * k + 3 ∧
      carries2 (2 * islandSharpWitness k) (islandSharpWitness k + 1) +
        padicValNat 2 (islandSharpWitness k + 1) + (2 * (k + 1) - 1) =
          bitLength2 (3 * islandSharpWitness k + 1) := by
  induction k with
  | zero =>
    have hv2 : padicValNat 2 2 = 1 := by
      rw [show (2 : ℕ) = 2 * 1 by decide, padicValNat_two_mul_loc (by decide),
        show (1 : ℕ) = 2 * 0 + 1 by decide, padicValNat_two_odd_loc]
    refine ⟨HasKCarryIslands.single 0, by simp [islandSharpWitness], ?_, ?_⟩
    · simp [islandSharpWitness, bitLength2_four]
    · simp only [islandSharpWitness, Nat.zero_add]
      rw [carries2_two_two, hv2, bitLength2_four]
  | succ k ih =>
    obtain ⟨hisl, hlt, hLprev, heq⟩ := ih
    set m := 4 * k + 3
    have hm : 3 ≤ m := by omega
    have hm_sub : m - 2 = 4 * k + 1 := by omega
    have hr_lt : islandSharpWitness k < 2 ^ (m - 2) := by
      rw [hm_sub]; exact hlt
    have hsplit_isl : HasKCarryIslands (k + 2) (islandSharpWitness (k + 1)) := by
      simpa [islandSharpWitness, m] using HasKCarryIslands.split hm (by omega : 1 ≤ 3) hr_lt hisl
    have hbound_next : islandSharpWitness (k + 1) < 2 ^ (4 * (k + 1) + 1) := by
      have hp1 : 2 ^ (4 * k + 3) = 4 * 2 ^ (4 * k + 1) := by
        rw [show 4 * k + 3 = (4 * k + 1) + 2 by ring, pow_add]; ring
      have hp2 : 2 ^ (4 * (k + 1) + 1) = 16 * 2 ^ (4 * k + 1) := by
        rw [show 4 * (k + 1) + 1 = (4 * k + 1) + 4 by ring, pow_add]; ring
      change 2 ^ (4 * k + 3) * 3 + islandSharpWitness k < 2 ^ (4 * (k + 1) + 1)
      omega
    have hm_eq : 2 + (m - 2) = m := by omega
    have hp4 : 2 ^ m = 4 * 2 ^ (m - 2) := by
      calc 2 ^ m = 2 ^ (2 + (m - 2)) := congrArg (2 ^ ·) hm_eq.symm
      _ = 4 * 2 ^ (m - 2) := by rw [pow_add]; ring
    have hr1_lt : islandSharpWitness k + 1 < 2 ^ m := by
      have hp1 : 1 ≤ 2 ^ (m - 2) := Nat.one_le_pow _ _ (by decide)
      omega
    have h3r1_lt : 3 * islandSharpWitness k + 1 < 2 ^ m := by omega
    have hLnext : bitLength2 (3 * islandSharpWitness (k + 1) + 1) = 4 * (k + 1) + 3 := by
      rw [show islandSharpWitness (k + 1) = 2 ^ m * 3 + islandSharpWitness k by rfl]
      rw [show 3 * (2 ^ m * 3 + islandSharpWitness k) + 1 =
          2 ^ m * (3 * 3) + (3 * islandSharpWitness k + 1) by ring]
      rw [bitLength2_shift_add_eq (by decide) h3r1_lt, show 3 * 3 = 9 by decide, bitLength2_nine]
      omega
    have hcar_split :
        carries2 (2 * islandSharpWitness (k + 1)) (islandSharpWitness (k + 1) + 1) =
          carries2 (2 * 3) 3 + carries2 (2 * islandSharpWitness k) (islandSharpWitness k + 1) := by
      rw [show islandSharpWitness (k + 1) = 2 ^ m * 3 + islandSharpWitness k by rfl]
      exact (double_zero_barrier_splits_syracuse_carries m 3 (islandSharpWitness k) hm hr_lt).2
    have hv_eq :
        padicValNat 2 (islandSharpWitness (k + 1) + 1) =
          padicValNat 2 (islandSharpWitness k + 1) := by
      rw [show islandSharpWitness (k + 1) = 2 ^ m * 3 + islandSharpWitness k by rfl,
        show 2 ^ m * 3 + islandSharpWitness k + 1 = 2 ^ m * 3 + (islandSharpWitness k + 1) by ring]
      exact padicValNat_two_shift_add (by omega) hr1_lt
    refine ⟨hsplit_isl, hbound_next, hLnext, ?_⟩
    rw [hcar_split, hv_eq, hLnext, show 2 * 3 = 6 by decide, carries2_six_three]
    omega

/-- **Dyadic Odd Prefix Counting Bound:**
Any finite set `S` of odd integers satisfying `bitLength2 x ≤ B + 1` has at most `2 ^ B` elements. -/
theorem card_odd_bitLength2_le_pow (S : Finset ℕ) (B : ℕ)
    (hodd : ∀ x ∈ S, x % 2 = 1) (hlen : ∀ x ∈ S, bitLength2 x ≤ B + 1) :
    S.card ≤ 2 ^ B := by
  have himg : S.image (· / 2) ⊆ Finset.range (2 ^ B) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hxS, rfl⟩
    rw [Finset.mem_range]
    rcases eq_or_ne (x / 2) 0 with hq0 | hq_ne
    · rw [hq0]
      exact Nat.pos_of_ne_zero (pow_ne_zero B (by decide))
    · have hxo := hodd x hxS
      have hxb := hlen x hxS
      have hx_eq : x = 2 * (x / 2) + 1 := by omega
      rw [hx_eq, bitLength2_two_mul_add_one] at hxb
      have hb_le : bitLength2 (x / 2) ≤ B := by omega
      obtain ⟨_, hhi⟩ := bitLength2_bounds (Nat.pos_of_ne_zero hq_ne)
      have hpow : 2 ^ bitLength2 (x / 2) ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hb_le
      omega
  have hinj : Set.InjOn (· / 2) (S : Set ℕ) := by
    intro x hx y hy hdiv
    have hxo := hodd x hx
    have hyo := hodd y hy
    dsimp only at hdiv
    omega
  calc S.card = (S.image (· / 2)).card := (Finset.card_image_of_injOn hinj).symm
  _ ≤ (Finset.range (2 ^ B)).card := Finset.card_le_card himg
  _ = 2 ^ B := Finset.card_range (2 ^ B)

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun a => ¬ p a)).card = s.card := by
  simpa using Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))

/-- **Logarithmic Orbit-Injective Bit-Length Growth (`L̄₂ → ∞` as `m → ∞`):**
For every odd injective cycle / orbit segment `orb` of length `m` (`Set.InjOn orb (Finset.range m)`),
and every bit-length threshold `B : ℕ`, at least `m - 2 ^ B` indices satisfy `B + 2 ≤ L₂(orb t)`,
forcing `(B + 2) * (m - 2 ^ B) ≤ ∑ t < m, L₂(orb t)`. -/
theorem injective_cycle_bitLength2_sum_lower_bound (orb : ℕ → ℕ) (m B : ℕ)
    (hinj : Set.InjOn orb (Finset.range m))
    (hodd : ∀ t < m, orb t % 2 = 1) :
    (B + 2) * (m - 2 ^ B) ≤ ∑ t ∈ Finset.range m, bitLength2 (orb t) := by
  let p : ℕ → Prop := fun t => bitLength2 (orb t) ≤ B + 1
  let low := (Finset.range m).filter p
  let high := (Finset.range m).filter (fun t => ¬ p t)
  have hsplit := card_filter_add_not (Finset.range m) p
  rw [Finset.card_range] at hsplit
  change low.card + high.card = m at hsplit
  have hinj_low : Set.InjOn orb (low : Set ℕ) :=
    hinj.mono (by intro t ht; exact (Finset.mem_filter.mp ht).1)
  have hlow_le : low.card ≤ 2 ^ B := by
    rw [← Finset.card_image_of_injOn hinj_low]
    refine card_odd_bitLength2_le_pow (low.image orb) B ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      exact hodd t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      exact (Finset.mem_filter.mp ht).2
  have hhigh_ge : m - 2 ^ B ≤ high.card := by omega
  have hpt : ∀ t ∈ high, B + 2 ≤ bitLength2 (orb t) := by
    intro t ht
    have hnot : ¬ (bitLength2 (orb t) ≤ B + 1) := (Finset.mem_filter.mp ht).2
    omega
  have hsum_high : (B + 2) * high.card ≤ ∑ t ∈ high, bitLength2 (orb t) := by
    calc (B + 2) * high.card = ∑ _t ∈ high, (B + 2) := by simp [Nat.mul_comm]
    _ ≤ ∑ t ∈ high, bitLength2 (orb t) := Finset.sum_le_sum hpt
  have hsub : high ⊆ Finset.range m := Finset.filter_subset _ _
  have hsum_le : ∑ t ∈ high, bitLength2 (orb t) ≤ ∑ t ∈ Finset.range m, bitLength2 (orb t) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hmul_le : (B + 2) * (m - 2 ^ B) ≤ (B + 2) * high.card := Nat.mul_le_mul_left _ hhigh_ge
  exact le_trans hmul_le (le_trans hsum_high hsum_le)

private lemma sum_choose_pascal (L K : ℕ) :
    (∑ j ∈ Finset.range (K + 2), L.choose j) +
      (∑ j ∈ Finset.range (K + 1), L.choose j) =
        ∑ j ∈ Finset.range (K + 2), (L + 1).choose j := by
  have hsucc : ∑ j ∈ Finset.range (K + 2), (L + 1).choose j =
      (∑ j ∈ Finset.range (K + 1), (L.choose (j + 1) + L.choose j)) + 1 := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.choose_succ_succ]
    refine congrArg (· + 1) ?_
    refine Finset.sum_congr rfl fun j _ => by ring
  have hL : ∑ j ∈ Finset.range (K + 2), L.choose j =
      (∑ j ∈ Finset.range (K + 1), L.choose (j + 1)) + 1 := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right]
  rw [hsucc, hL, Finset.sum_add_distrib]
  ring

/-- **Exact Hamming-Ball Cardinality Bound:**
At most `∑_{j=0}^K C(L, j)` integers `< 2 ^ L` have binary Hamming weight `popcount2 n ≤ K`. -/
theorem card_lt_two_pow_popcount2_le_sum_choose (L K : ℕ) :
    ((Finset.range (2 ^ L)).filter (fun n => popcount2 n ≤ K)).card ≤
      ∑ j ∈ Finset.range (K + 1), L.choose j := by
  induction L generalizing K with
  | zero =>
    have hcard : ((Finset.range (2 ^ 0)).filter (fun n => popcount2 n ≤ K)).card ≤ 1 := by
      calc ((Finset.range (2 ^ 0)).filter (fun n => popcount2 n ≤ K)).card
          ≤ (Finset.range (2 ^ 0)).card := Finset.card_filter_le _ _
      _ = 1 := by simp
    have h0 : 0 ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
    have hrhs : 1 ≤ ∑ j ∈ Finset.range (K + 1), (0 : ℕ).choose j := by
      calc 1 = (0 : ℕ).choose 0 := by simp
      _ ≤ ∑ j ∈ Finset.range (K + 1), (0 : ℕ).choose j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
    exact le_trans hcard hrhs
  | succ L ih =>
    let A := (Finset.range (2 ^ (L + 1))).filter (fun n => popcount2 n ≤ K)
    let isEven : ℕ → Prop := fun n => n % 2 = 0
    let A_even := A.filter isEven
    let A_odd := A.filter (fun n => ¬ isEven n)
    have hsplit := card_filter_add_not A isEven
    have heven_img : A_even.image (· / 2) ⊆ (Finset.range (2 ^ L)).filter (fun m => popcount2 m ≤ K) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
      have hnA := (Finset.mem_filter.mp hn).1
      have hne := (Finset.mem_filter.mp hn).2
      have hn_lt := Finset.mem_range.mp (Finset.mem_filter.mp hnA).1
      have hn_pop := (Finset.mem_filter.mp hnA).2
      have hn_eq : n = 2 * (n / 2) := by omega
      rw [pow_succ'] at hn_lt
      rw [hn_eq, popcount2_two_mul] at hn_pop
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn_pop⟩
    have hinj_even : Set.InjOn (· / 2) (A_even : Set ℕ) := by
      intro x hx y hy hdiv
      have hxe : x % 2 = 0 := (Finset.mem_filter.mp hx).2
      have hye : y % 2 = 0 := (Finset.mem_filter.mp hy).2
      dsimp only at hdiv
      omega
    have hcard_even : A_even.card ≤ ∑ j ∈ Finset.range (K + 1), L.choose j := by
      calc A_even.card = (A_even.image (· / 2)).card := (Finset.card_image_of_injOn hinj_even).symm
      _ ≤ ((Finset.range (2 ^ L)).filter (fun m => popcount2 m ≤ K)).card :=
        Finset.card_le_card heven_img
      _ ≤ ∑ j ∈ Finset.range (K + 1), L.choose j := ih K
    cases K with
    | zero =>
      have hodd_empty : A_odd = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro n hn
        have hnA := (Finset.mem_filter.mp hn).1
        have hno : ¬ (n % 2 = 0) := (Finset.mem_filter.mp hn).2
        have hn_pop : popcount2 n ≤ 0 := (Finset.mem_filter.mp hnA).2
        have hn_eq : n = 2 * (n / 2) + 1 := by omega
        rw [hn_eq, popcount2_two_mul_add_one] at hn_pop
        omega
      change A_even.card + A_odd.card = A.card at hsplit
      rw [hodd_empty, Finset.card_empty, add_zero] at hsplit
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right] at hcard_even ⊢
      change A.card ≤ 1
      omega
    | succ K' =>
      have hodd_img : A_odd.image (· / 2) ⊆
          (Finset.range (2 ^ L)).filter (fun m => popcount2 m ≤ K') := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
        have hnA := (Finset.mem_filter.mp hn).1
        have hno : ¬ (n % 2 = 0) := (Finset.mem_filter.mp hn).2
        have hn_lt := Finset.mem_range.mp (Finset.mem_filter.mp hnA).1
        have hn_pop := (Finset.mem_filter.mp hnA).2
        have hn_eq : n = 2 * (n / 2) + 1 := by omega
        rw [pow_succ'] at hn_lt
        rw [hn_eq, popcount2_two_mul_add_one] at hn_pop
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
      have hinj_odd : Set.InjOn (· / 2) (A_odd : Set ℕ) := by
        intro x hx y hy hdiv
        have hxo : ¬ (x % 2 = 0) := (Finset.mem_filter.mp hx).2
        have hyo : ¬ (y % 2 = 0) := (Finset.mem_filter.mp hy).2
        dsimp only at hdiv
        omega
      have hcard_odd : A_odd.card ≤ ∑ j ∈ Finset.range (K' + 1), L.choose j := by
        calc A_odd.card = (A_odd.image (· / 2)).card := (Finset.card_image_of_injOn hinj_odd).symm
        _ ≤ ((Finset.range (2 ^ L)).filter (fun m => popcount2 m ≤ K')).card :=
          Finset.card_le_card hodd_img
        _ ≤ ∑ j ∈ Finset.range (K' + 1), L.choose j := ih K'
      have hpas := sum_choose_pascal L K'
      rw [show K' + 1 + 1 = K' + 2 by ring] at hcard_even
      change A_even.card + A_odd.card = A.card at hsplit
      change A.card ≤ ∑ j ∈ Finset.range (K' + 2), (L + 1).choose j
      omega

/-- **Exact Dyadic-Shell Zero-Bit Hamming-Ball Bound:**
On the dyadic shell `[2 ^ L, 2 ^ (L + 1))` (bit-length `L + 1`, `L` non-MSB positions), at most
`∑_{j=0}^K C(L, j)` integers have `zeroBits2 n ≤ K`. -/
theorem card_dyadic_shell_zeroBits2_le_sum_choose (L K : ℕ) :
    ((Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter (fun n => zeroBits2 n ≤ K)).card ≤
      ∑ j ∈ Finset.range (K + 1), L.choose j := by
  induction L generalizing K with
  | zero =>
    have hcard : ((Finset.Ico (2 ^ 0) (2 ^ 1)).filter (fun n => zeroBits2 n ≤ K)).card ≤ 1 := by
      calc ((Finset.Ico (2 ^ 0) (2 ^ 1)).filter (fun n => zeroBits2 n ≤ K)).card
          ≤ (Finset.Ico (2 ^ 0) (2 ^ 1)).card := Finset.card_filter_le _ _
      _ = 1 := by simp
    have h0 : 0 ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
    have hrhs : 1 ≤ ∑ j ∈ Finset.range (K + 1), (0 : ℕ).choose j := by
      calc 1 = (0 : ℕ).choose 0 := by simp
      _ ≤ ∑ j ∈ Finset.range (K + 1), (0 : ℕ).choose j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
    exact le_trans hcard hrhs
  | succ L ih =>
    let B := (Finset.Ico (2 ^ (L + 1)) (2 ^ (L + 2))).filter (fun n => zeroBits2 n ≤ K)
    let isOdd : ℕ → Prop := fun n => n % 2 = 1
    let B_odd := B.filter isOdd
    let B_even := B.filter (fun n => ¬ isOdd n)
    have hsplit := card_filter_add_not B isOdd
    have hodd_img : B_odd.image (· / 2) ⊆
        (Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter (fun m => zeroBits2 m ≤ K) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
      have hnB := (Finset.mem_filter.mp hn).1
      have hno := (Finset.mem_filter.mp hn).2
      have hn_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hnB).1
      have hn_z := (Finset.mem_filter.mp hnB).2
      have hn_eq : n = 2 * (n / 2) + 1 := by omega
      have hpL : 1 ≤ 2 ^ L := Nat.one_le_pow _ _ (by decide)
      have hm_lo : 2 ^ L ≤ n / 2 := by rw [pow_succ'] at hn_ico; omega
      have hm_hi : n / 2 < 2 ^ (L + 1) := by
        rw [show 2 ^ (L + 2) = 2 * 2 ^ (L + 1) by rw [pow_succ']] at hn_ico
        omega
      have hpop_le := popcount2_le_bitLength2 (n / 2)
      have hz_eq : zeroBits2 n = zeroBits2 (n / 2) := by
        unfold zeroBits2
        conv_lhs => rw [hn_eq, bitLength2_two_mul_add_one, popcount2_two_mul_add_one]
        omega
      rw [hz_eq] at hn_z
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm_lo, hm_hi⟩, hn_z⟩
    have hinj_odd : Set.InjOn (· / 2) (B_odd : Set ℕ) := by
      intro x hx y hy hdiv
      have hxo : x % 2 = 1 := (Finset.mem_filter.mp hx).2
      have hyo : y % 2 = 1 := (Finset.mem_filter.mp hy).2
      dsimp only at hdiv
      omega
    have hcard_odd : B_odd.card ≤ ∑ j ∈ Finset.range (K + 1), L.choose j := by
      calc B_odd.card = (B_odd.image (· / 2)).card := (Finset.card_image_of_injOn hinj_odd).symm
      _ ≤ ((Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter (fun m => zeroBits2 m ≤ K)).card :=
        Finset.card_le_card hodd_img
      _ ≤ ∑ j ∈ Finset.range (K + 1), L.choose j := ih K
    cases K with
    | zero =>
      have heven_empty : B_even = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro n hn
        have hnB := (Finset.mem_filter.mp hn).1
        have hne : ¬ (n % 2 = 1) := (Finset.mem_filter.mp hn).2
        have hn_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hnB).1
        have hn_z : zeroBits2 n ≤ 0 := (Finset.mem_filter.mp hnB).2
        have hpL : 1 ≤ 2 ^ (L + 1) := Nat.one_le_pow _ _ (by decide)
        have hq0 : n / 2 ≠ 0 := by omega
        have hn_eq : n = 2 * (n / 2) := by omega
        have hpop_le := popcount2_le_bitLength2 (n / 2)
        unfold zeroBits2 at hn_z
        rw [hn_eq, bitLength2_two_mul hq0, popcount2_two_mul] at hn_z
        omega
      change B_odd.card + B_even.card = B.card at hsplit
      rw [heven_empty, Finset.card_empty, add_zero] at hsplit
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right] at hcard_odd ⊢
      change B.card ≤ 1
      omega
    | succ K' =>
      have heven_img : B_even.image (· / 2) ⊆
          (Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter (fun m => zeroBits2 m ≤ K') := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
        have hnB := (Finset.mem_filter.mp hn).1
        have hne : ¬ (n % 2 = 1) := (Finset.mem_filter.mp hn).2
        have hn_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hnB).1
        have hn_z := (Finset.mem_filter.mp hnB).2
        have hpL : 1 ≤ 2 ^ L := Nat.one_le_pow _ _ (by decide)
        have hm_lo : 2 ^ L ≤ n / 2 := by rw [pow_succ'] at hn_ico; omega
        have hm_hi : n / 2 < 2 ^ (L + 1) := by
          rw [show 2 ^ (L + 2) = 2 * 2 ^ (L + 1) by rw [pow_succ']] at hn_ico
          omega
        have hq0 : n / 2 ≠ 0 := by omega
        have hn_eq : n = 2 * (n / 2) := by omega
        have hpop_le := popcount2_le_bitLength2 (n / 2)
        have hz_eq : zeroBits2 n = zeroBits2 (n / 2) + 1 := by
          unfold zeroBits2
          conv_lhs => rw [hn_eq, bitLength2_two_mul hq0, popcount2_two_mul]
          omega
        rw [hz_eq] at hn_z
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm_lo, hm_hi⟩, by omega⟩
      have hinj_even : Set.InjOn (· / 2) (B_even : Set ℕ) := by
        intro x hx y hy hdiv
        have hxe : ¬ (x % 2 = 1) := (Finset.mem_filter.mp hx).2
        have hye : ¬ (y % 2 = 1) := (Finset.mem_filter.mp hy).2
        dsimp only at hdiv
        omega
      have hcard_even : B_even.card ≤ ∑ j ∈ Finset.range (K' + 1), L.choose j := by
        calc B_even.card = (B_even.image (· / 2)).card := (Finset.card_image_of_injOn hinj_even).symm
        _ ≤ ((Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter (fun m => zeroBits2 m ≤ K')).card :=
          Finset.card_le_card heven_img
        _ ≤ ∑ j ∈ Finset.range (K' + 1), L.choose j := ih K'
      have hpas := sum_choose_pascal L K'
      rw [show K' + 1 + 1 = K' + 2 by ring] at hcard_odd
      change B_odd.card + B_even.card = B.card at hsplit
      change B.card ≤ ∑ j ∈ Finset.range (K' + 2), (L + 1).choose j
      omega

private lemma card_pos_lt_two_pow_zeroBits2_le (L K : ℕ) :
    ((Finset.Ico 1 (2 ^ L)).filter (fun n => zeroBits2 n ≤ K)).card ≤
      L * ∑ j ∈ Finset.range (K + 1), L.choose j := by
  induction L with
  | zero =>
    simp
  | succ L ih =>
    have hsub : (Finset.Ico 1 (2 ^ (L + 1))).filter (fun n => zeroBits2 n ≤ K) ⊆
        (Finset.Ico 1 (2 ^ L)).filter (fun n => zeroBits2 n ≤ K) ∪
          (Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter (fun n => zeroBits2 n ≤ K) := by
      intro n hn
      have hn1 := (Finset.mem_filter.mp hn).1
      have hnz := (Finset.mem_filter.mp hn).2
      have hico := Finset.mem_Ico.mp hn1
      rw [Finset.mem_union]
      by_cases hlt : n < 2 ^ L
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hico.1, hlt⟩, hnz⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hico.2⟩, hnz⟩)
    have hsum_mono : ∑ j ∈ Finset.range (K + 1), L.choose j ≤
        ∑ j ∈ Finset.range (K + 1), (L + 1).choose j := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact Nat.choose_le_succ L j
    have hshell := card_dyadic_shell_zeroBits2_le_sum_choose L K
    have hcard_u : ((Finset.Ico 1 (2 ^ (L + 1))).filter (fun n => zeroBits2 n ≤ K)).card ≤
        ((Finset.Ico 1 (2 ^ L)).filter (fun n => zeroBits2 n ≤ K)).card +
          ((Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter (fun n => zeroBits2 n ≤ K)).card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    calc ((Finset.Ico 1 (2 ^ (L + 1))).filter (fun n => zeroBits2 n ≤ K)).card
        ≤ L * (∑ j ∈ Finset.range (K + 1), L.choose j) +
            ∑ j ∈ Finset.range (K + 1), L.choose j := by omega
    _ = (L + 1) * ∑ j ∈ Finset.range (K + 1), L.choose j := by ring
    _ ≤ (L + 1) * ∑ j ∈ Finset.range (K + 1), (L + 1).choose j :=
      Nat.mul_le_mul_left (L + 1) hsum_mono

/-- **Injective Minimal-Cycle Hamming–Carry Window Pinch (`m → ∞`):**
In *any* odd injective cycle `orb` of period `m` bounded by `bitLength2 (orb t) ≤ L` (e.g. a
Baker-bounded bit-length window `L ≤ C log₂ m`), the finite Hamming-ball ceiling `∑_{j ≤ K} C(L, j)`
forces `1`-bits `s₂`, Syracuse `c + v₂` carry-run budget, and `0`-bits `z₂` to diverge (`ω(1)`)
across the orbit as soon as `∑_{j ≤ K} C(L, j) < m`. -/
theorem injective_cycle_hamming_carry_pinch (orb : ℕ → ℕ) (m L K : ℕ)
    (hodd : ∀ t, orb t % 2 = 1)
    (hstep : ∀ t, orb (t + 1) = syracuseOdd (orb t))
    (hper : orb m = orb 0)
    (hinj : Set.InjOn orb (Finset.range m))
    (hlen : ∀ t < m, bitLength2 (orb t) ≤ L) :
    (K + 1) * (m - ∑ j ∈ Finset.range (K + 1), L.choose j) ≤
        ∑ t ∈ Finset.range m, popcount2 (orb t) ∧
      (K + 1) * (m - ∑ j ∈ Finset.range (K + 1), L.choose j) + m ≤
        ∑ t ∈ Finset.range m,
          (padicValNat 2 (orb t + 1) + carries2 (2 * orb t) (orb t + 1)) ∧
      (K + 1) * (m - L * ∑ j ∈ Finset.range (K + 1), L.choose j) ≤
        ∑ t ∈ Finset.range m, zeroBits2 (orb t) := by
  have horb_ico : ∀ t < m, orb t ∈ Finset.Ico 1 (2 ^ L) := by
    intro t ht
    have hto := hodd t
    have hpos : 0 < orb t := by omega
    obtain ⟨_, hhi⟩ := bitLength2_bounds hpos
    have htl := hlen t ht
    have hpow : 2 ^ bitLength2 (orb t) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) htl
    exact Finset.mem_Ico.mpr ⟨by omega, lt_of_lt_of_le hhi hpow⟩
  -- Part 1: popcount2 lower bound
  let ps : ℕ → Prop := fun t => popcount2 (orb t) ≤ K
  let lowS := (Finset.range m).filter ps
  let highS := (Finset.range m).filter (fun t => ¬ ps t)
  have hsplitS := card_filter_add_not (Finset.range m) ps
  rw [Finset.card_range] at hsplitS
  change lowS.card + highS.card = m at hsplitS
  have hinjS : Set.InjOn orb (lowS : Set ℕ) :=
    hinj.mono (by intro t ht; exact (Finset.mem_filter.mp ht).1)
  have himgS : lowS.image orb ⊆ (Finset.range (2 ^ L)).filter (fun n => popcount2 n ≤ K) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨t, ht, rfl⟩
    have htR := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    have hpop := (Finset.mem_filter.mp ht).2
    have hlt : orb t < 2 ^ L := (Finset.mem_Ico.mp (horb_ico t htR)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hpop⟩
  have hlowS_le : lowS.card ≤ ∑ j ∈ Finset.range (K + 1), L.choose j := by
    calc lowS.card = (lowS.image orb).card := (Finset.card_image_of_injOn hinjS).symm
    _ ≤ ((Finset.range (2 ^ L)).filter (fun n => popcount2 n ≤ K)).card :=
      Finset.card_le_card himgS
    _ ≤ ∑ j ∈ Finset.range (K + 1), L.choose j := card_lt_two_pow_popcount2_le_sum_choose L K
  have hhighS_ge : m - ∑ j ∈ Finset.range (K + 1), L.choose j ≤ highS.card := by omega
  have hS_bound :
      (K + 1) * (m - ∑ j ∈ Finset.range (K + 1), L.choose j) ≤
        ∑ t ∈ Finset.range m, popcount2 (orb t) := by
    have hpt : ∀ t ∈ highS, K + 1 ≤ popcount2 (orb t) := by
      intro t ht
      have hnot : ¬ (popcount2 (orb t) ≤ K) := (Finset.mem_filter.mp ht).2
      omega
    have hsum_high : (K + 1) * highS.card ≤ ∑ t ∈ highS, popcount2 (orb t) := by
      calc (K + 1) * highS.card = ∑ _t ∈ highS, (K + 1) := by simp [Nat.mul_comm]
      _ ≤ ∑ t ∈ highS, popcount2 (orb t) := Finset.sum_le_sum hpt
    have hsum_le : ∑ t ∈ highS, popcount2 (orb t) ≤ ∑ t ∈ Finset.range m, popcount2 (orb t) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    exact le_trans (Nat.mul_le_mul_left _ hhighS_ge) (le_trans hsum_high hsum_le)
  -- Part 2: W2-B1 halving-budget conservation
  have hbud := (syracuse_odd_cycle_halving_budget orb m hper (fun t _ => ⟨hodd t, hstep t⟩)).1
  have hsplit_m : ∑ t ∈ Finset.range m, (popcount2 (orb t) + 1) =
      (∑ t ∈ Finset.range m, popcount2 (orb t)) + m := by
    rw [Finset.sum_add_distrib]
    simp
  have hC_bound :
      (K + 1) * (m - ∑ j ∈ Finset.range (K + 1), L.choose j) + m ≤
        ∑ t ∈ Finset.range m, (padicValNat 2 (orb t + 1) + carries2 (2 * orb t) (orb t + 1)) := by
    rw [hbud, hsplit_m]
    omega
  -- Part 3: zeroBits2 lower bound
  let pz : ℕ → Prop := fun t => zeroBits2 (orb t) ≤ K
  let lowZ := (Finset.range m).filter pz
  let highZ := (Finset.range m).filter (fun t => ¬ pz t)
  have hsplitZ := card_filter_add_not (Finset.range m) pz
  rw [Finset.card_range] at hsplitZ
  change lowZ.card + highZ.card = m at hsplitZ
  have hinjZ : Set.InjOn orb (lowZ : Set ℕ) :=
    hinj.mono (by intro t ht; exact (Finset.mem_filter.mp ht).1)
  have himgZ : lowZ.image orb ⊆ (Finset.Ico 1 (2 ^ L)).filter (fun n => zeroBits2 n ≤ K) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨t, ht, rfl⟩
    have htR := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    have hz := (Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨horb_ico t htR, hz⟩
  have hlowZ_le : lowZ.card ≤ L * ∑ j ∈ Finset.range (K + 1), L.choose j := by
    calc lowZ.card = (lowZ.image orb).card := (Finset.card_image_of_injOn hinjZ).symm
    _ ≤ ((Finset.Ico 1 (2 ^ L)).filter (fun n => zeroBits2 n ≤ K)).card :=
      Finset.card_le_card himgZ
    _ ≤ L * ∑ j ∈ Finset.range (K + 1), L.choose j := card_pos_lt_two_pow_zeroBits2_le L K
  have hhighZ_ge : m - L * ∑ j ∈ Finset.range (K + 1), L.choose j ≤ highZ.card := by omega
  have hZ_bound :
      (K + 1) * (m - L * ∑ j ∈ Finset.range (K + 1), L.choose j) ≤
        ∑ t ∈ Finset.range m, zeroBits2 (orb t) := by
    have hpt : ∀ t ∈ highZ, K + 1 ≤ zeroBits2 (orb t) := by
      intro t ht
      have hnot : ¬ (zeroBits2 (orb t) ≤ K) := (Finset.mem_filter.mp ht).2
      omega
    have hsum_high : (K + 1) * highZ.card ≤ ∑ t ∈ highZ, zeroBits2 (orb t) := by
      calc (K + 1) * highZ.card = ∑ _t ∈ highZ, (K + 1) := by simp [Nat.mul_comm]
      _ ≤ ∑ t ∈ highZ, zeroBits2 (orb t) := Finset.sum_le_sum hpt
    have hsum_le : ∑ t ∈ highZ, zeroBits2 (orb t) ≤ ∑ t ∈ Finset.range m, zeroBits2 (orb t) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    exact le_trans (Nat.mul_le_mul_left _ hhighZ_ge) (le_trans hsum_high hsum_le)
  exact ⟨hS_bound, hC_bound, hZ_bound⟩

private lemma sum_range_sub_shift (f : ℕ → ℤ) (m : ℕ) :
    ∑ t ∈ Finset.range m, (f (t + 1) - f t) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- **Formal `F3` Rational Dyadic-Shell Telescoping Barrier (`Side B`):**
For *any* periodic rational `F3` sequence `x : ℕ → ℚ` (`x m = x 0`) and *any* shell-valuation
function `fl : ℚ → ℤ` satisfying `fl (3 * x t + 1) = v t + fl (x (t + 1))` with binary
top-overflow `τ_Q(t) := fl (3 * x t + 1) - fl (x t) ∈ {1, 2}`, telescoping automatically forces
`#{t < m | τ_Q(t) = 2} + m = ∑ t < m, v t` — proving why `# {τ = 2} = S - m` passes all `F3`
ghosts (`wEvader37`: `14 + 23 = 37`) and cannot rule out `{11010, 110}` shifts across `ℚ_odd`. -/
theorem f3_rational_dyadic_shell_telescoping_barrier
    (x : ℕ → ℚ) (v : ℕ → ℕ) (fl : ℚ → ℤ) (m : ℕ)
    (hper : x m = x 0)
    (hstep : ∀ t < m, fl (3 * x t + 1) = (v t : ℤ) + fl (x (t + 1)))
    (hbin : ∀ t < m, fl (3 * x t + 1) - fl (x t) = 1 ∨ fl (3 * x t + 1) - fl (x t) = 2) :
    (∑ t ∈ Finset.range m, (fl (3 * x t + 1) - fl (x t)) =
        ∑ t ∈ Finset.range m, (v t : ℤ)) ∧
      (((Finset.range m).filter (fun t => fl (3 * x t + 1) - fl (x t) = 2)).card + m =
        ∑ t ∈ Finset.range m, v t) := by
  have hpt : ∀ t ∈ Finset.range m,
      fl (3 * x t + 1) - fl (x t) = (v t : ℤ) + (fl (x (t + 1)) - fl (x t)) := by
    intro t ht
    have hs := hstep t (Finset.mem_range.mp ht)
    omega
  have hsum_tel :
      ∑ t ∈ Finset.range m, (fl (3 * x t + 1) - fl (x t)) = ∑ t ∈ Finset.range m, (v t : ℤ) := by
    calc ∑ t ∈ Finset.range m, (fl (3 * x t + 1) - fl (x t))
        = ∑ t ∈ Finset.range m, ((v t : ℤ) + (fl (x (t + 1)) - fl (x t))) :=
          Finset.sum_congr rfl hpt
    _ = (∑ t ∈ Finset.range m, (v t : ℤ)) +
          ∑ t ∈ Finset.range m, (fl (x (t + 1)) - fl (x t)) := Finset.sum_add_distrib
    _ = (∑ t ∈ Finset.range m, (v t : ℤ)) + (fl (x m) - fl (x 0)) := by
        rw [sum_range_sub_shift (fun t => fl (x t)) m]
    _ = ∑ t ∈ Finset.range m, (v t : ℤ) := by rw [hper, sub_self, add_zero]
  let p : ℕ → Prop := fun t => fl (3 * x t + 1) - fl (x t) = 2
  let s2 := (Finset.range m).filter p
  let s1 := (Finset.range m).filter (fun t => ¬ p t)
  have hpart := card_filter_add_not (Finset.range m) p
  rw [Finset.card_range] at hpart
  change s2.card + s1.card = m at hpart
  have hsplit_sum :
      ∑ t ∈ Finset.range m, (fl (3 * x t + 1) - fl (x t)) =
        (∑ t ∈ s2, (fl (3 * x t + 1) - fl (x t))) +
          ∑ t ∈ s1, (fl (3 * x t + 1) - fl (x t)) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range m) p
      (fun t => fl (3 * x t + 1) - fl (x t))).symm
  have hs2_val : ∑ t ∈ s2, (fl (3 * x t + 1) - fl (x t)) = 2 * (s2.card : ℤ) := by
    calc ∑ t ∈ s2, (fl (3 * x t + 1) - fl (x t))
        = ∑ _t ∈ s2, (2 : ℤ) := Finset.sum_congr rfl (fun t ht => (Finset.mem_filter.mp ht).2)
    _ = 2 * (s2.card : ℤ) := by simp [mul_comm]
  have hs1_val : ∑ t ∈ s1, (fl (3 * x t + 1) - fl (x t)) = (s1.card : ℤ) := by
    calc ∑ t ∈ s1, (fl (3 * x t + 1) - fl (x t))
        = ∑ _t ∈ s1, (1 : ℤ) := by
          refine Finset.sum_congr rfl fun t ht => ?_
          have hmem := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
          have hnot : ¬ (fl (3 * x t + 1) - fl (x t) = 2) := (Finset.mem_filter.mp ht).2
          rcases hbin t hmem with h1 | h2
          · exact h1
          · exact absurd h2 hnot
    _ = (s1.card : ℤ) := by simp
  have hsum_nat_eq : ((s2.card + m : ℕ) : ℤ) = ((∑ t ∈ Finset.range m, v t : ℕ) : ℤ) := by
    have hz : 2 * (s2.card : ℤ) + (s1.card : ℤ) = ((s2.card + m : ℕ) : ℤ) := by
      have hpz : (s2.card : ℤ) + (s1.card : ℤ) = (m : ℤ) := by exact_mod_cast hpart
      push_cast
      omega
    have hv_cast : ∑ t ∈ Finset.range m, (v t : ℤ) = ((∑ t ∈ Finset.range m, v t : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hsplit_sum, hs2_val, hs1_val, hz, hv_cast] at hsum_tel
    exact hsum_tel
  refine ⟨hsum_tel, Int.ofNat.inj hsum_nat_eq⟩

end InvariantFilterSoundness
