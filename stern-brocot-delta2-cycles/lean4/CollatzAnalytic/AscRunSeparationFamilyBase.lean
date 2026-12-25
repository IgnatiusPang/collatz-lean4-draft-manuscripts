/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ConstantValSuperBlockCounterBase

/-!
# `ascRunCount` Definition, Domination, & Infinite Regime-B Separation Family (`#635` Base)

Defines `ascRunCount` (counting maximal `11`-starts, collapsing EVERY `u = 1` glide of every
valuation `v ≥ 2` simultaneously) and proves unconditionally (`0` axioms):
1. `ascRunCount_le_superBlockCount`: `ascRunCount L w ≤ superBlockCount L w ≤ 2 * altRunCount L w`.
2. `regime_b_infinite_family_linear_superblock_const_ascRun`: explicit infinite strict-ballot
   family `1^(4M) (10 100)^M` (`L = 9M`, `∀ M ≥ 1`) with `altRunCount = 4M`,
   `superBlockCount = 2M + 1`, and `ascRunCount = 1`.
-/

namespace CollatzAnalytic.AscRunSeparationFamilyBase

noncomputable section

open scoped BigOperators Classical
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.UnconditionalBlockCountWuFloorCore
open CollatzAnalytic.ConstantValSuperBlockCounterBase

/-- Count of maximal `11`-starts on `[0, L)`. Collapses EVERY `u = 1` glide (`1 0^(v-1)`,
`∀ v ≥ 2`) simultaneously. -/
def ascRunCount (L : ℕ) (w : ℕ → Bool) : ℕ :=
  ((Finset.range (L - 1)).filter (fun t =>
    w t = true ∧ w (t + 1) = true ∧ (t = 0 ∨ w (t - 1) = false))).card

/-- Universal domination `ascRunCount L w ≤ superBlockCount L w ≤ 2 * altRunCount L w`. -/
theorem ascRunCount_le_superBlockCount (L : ℕ) (w : ℕ → Bool) :
    ascRunCount L w ≤ superBlockCount L w ∧
      superBlockCount L w ≤ 2 * altRunCount L w := by
  refine ⟨?_, superBlockCount_le_two_mul_altRunCount L w⟩
  unfold ascRunCount superBlockCount
  by_cases hL : L = 0
  · simp [hL]
  · simp only [hL, ↓reduceIte]
    set S_asc := (Finset.range (L - 1)).filter (fun t =>
      w t = true ∧ w (t + 1) = true ∧ (t = 0 ∨ w (t - 1) = false))
    set S_def := (Finset.range (L - 2)).filter (fun t => w (t + 2) ≠ w t)
    have hsplit : S_asc ⊆ {0} ∪ (S_asc.erase 0) := by
      intro t ht; by_cases h0 : t = 0
      · subst h0; exact Finset.mem_union_left _ (Finset.mem_singleton_self 0)
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h0, ht⟩)
    have hcard_er : (S_asc.erase 0).card ≤ S_def.card := by
      refine Finset.card_le_card_of_injOn (fun t => t - 1) ?_ ?_
      · intro t ht
        rcases Finset.mem_erase.mp ht with ⟨ht0, ht_in⟩
        rcases Finset.mem_filter.mp ht_in with ⟨htr, _, ht1, hpre⟩
        have hprev : w (t - 1) = false := hpre.resolve_left ht0
        have hlt : t < L - 1 := Finset.mem_range.mp htr
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        refine ⟨by dsimp only; omega, ?_⟩
        rw [show t - 1 + 2 = t + 1 by omega, ht1, hprev]; decide
      · intro a ha b hb heq
        have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
        have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
        dsimp only at heq; omega
    calc S_asc.card ≤ ({0} ∪ S_asc.erase 0).card := Finset.card_le_card hsplit
      _ ≤ ({0} : Finset ℕ).card + (S_asc.erase 0).card := Finset.card_union_le _ _
      _ ≤ 1 + S_def.card := by simp only [Finset.card_singleton]; omega

private lemma iterShortcut_ones_step_loc (k u q : ℕ) (hk : k ≤ u) (hq : 1 ≤ q) :
    iterShortcut k (2 ^ u * q - 1) = 2 ^ (u - k) * (3 ^ k * q) - 1 := by
  induction k generalizing u q with
  | zero => simp [iterShortcut]
  | succ k ih =>
      have h2 : 2 ^ u * q = 2 * (2 ^ (u - 1) * q) := by
        calc 2 ^ u * q = 2 ^ ((u - 1) + 1) * q := by congr 2; omega
          _ = 2 * (2 ^ (u - 1) * q) := by rw [pow_succ']; ring
      have hp : 1 ≤ 2 ^ (u - 1) * q := Nat.mul_pos Nat.one_le_two_pow hq
      have hst : shortcutStep (2 ^ u * q - 1) = 2 ^ (u - 1) * (3 * q) - 1 := by
        have hne : (2 * (2 ^ (u - 1) * q) - 1) % 2 ≠ 0 := by omega
        simp only [shortcutStep, h2, hne, ↓reduceIte]
        rw [show 2 ^ (u - 1) * (3 * q) = 3 * (2 ^ (u - 1) * q) by ring]; omega
      rw [show k + 1 = 1 + k by omega, iterShortcut_add]
      change iterShortcut k (shortcutStep (2 ^ u * q - 1)) = _
      rw [hst, ih (u - 1) (3 * q) (by omega) (by omega)]
      rw [show u - 1 - k = u - (1 + k) by omega,
        show 3 ^ k * (3 * q) = 3 ^ (1 + k) * q by rw [pow_add, pow_one]; ring]

private lemma block_10100_chain_parity (m r : ℕ) (hr : (23 * r) % (32 ^ m) = 7 % (32 ^ m)) :
    ∀ j < m,
      shortcutParityWord r (5 * j) = true ∧
      shortcutParityWord r (5 * j + 1) = false ∧
      shortcutParityWord r (5 * j + 2) = true ∧
      shortcutParityWord r (5 * j + 3) = false ∧
      shortcutParityWord r (5 * j + 4) = false := by
  induction m generalizing r with
  | zero => intro _ h; omega
  | succ m ih =>
      have h32 : 32 ∣ 32 ^ (m + 1) := by rw [pow_succ']; exact dvd_mul_right 32 _
      have hr32 : (23 * r) % 32 = 7 := by
        have h1 : ((23 * r) % (32 ^ (m + 1))) % 32 = (7 % (32 ^ (m + 1))) % 32 :=
          congrArg (· % 32) hr
        rwa [Nat.mod_mod_of_dvd _ h32, Nat.mod_mod_of_dvd _ h32] at h1
      set d : ℕ := r / 32
      have hr_eq : r = 32 * d + 17 := by omega
      have hs0 : shortcutStep r = 48 * d + 26 := by
        rw [hr_eq]; simp only [shortcutStep, show (32 * d + 17) % 2 ≠ 0 by omega, ↓reduceIte]; omega
      have hs1 : shortcutStep (48 * d + 26) = 24 * d + 13 := by
        simp only [shortcutStep, show (48 * d + 26) % 2 = 0 by omega, ↓reduceIte]; omega
      have hs2 : shortcutStep (24 * d + 13) = 36 * d + 20 := by
        simp only [shortcutStep, show (24 * d + 13) % 2 ≠ 0 by omega, ↓reduceIte]; omega
      have hs3 : shortcutStep (36 * d + 20) = 18 * d + 10 := by
        simp only [shortcutStep, show (36 * d + 20) % 2 = 0 by omega, ↓reduceIte]; omega
      have hs4 : shortcutStep (18 * d + 10) = 9 * d + 5 := by
        simp only [shortcutStep, show (18 * d + 10) % 2 = 0 by omega, ↓reduceIte]; omega
      have hnext_mod : (23 * (9 * d + 5)) % (32 ^ m) = 7 % (32 ^ m) := by
        set K := 23 * r / 32 ^ (m + 1)
        have hdiv : 23 * r = 32 ^ (m + 1) * K + 7 := by
          have h := Nat.div_add_mod (23 * r) (32 ^ (m + 1))
          have h7 : 7 % 32 ^ (m + 1) = 7 := Nat.mod_eq_of_lt (by
            have : 32 ≤ 32 ^ (m + 1) := by
              calc 32 = 32 ^ 1 := by norm_num
                _ ≤ 32 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega)
          rw [hr, h7] at h; exact h.symm
        have h23 : 32 * (23 * (9 * d + 5)) = 32 * (32 ^ m * (9 * K) + 7) := by
          have h1 : 32 * (23 * (9 * d + 5)) = 9 * (23 * r) + 161 := by rw [hr_eq]; ring
          calc 32 * (23 * (9 * d + 5)) = 9 * (23 * r) + 161 := h1
            _ = 9 * (32 ^ (m + 1) * K + 7) + 161 := by rw [hdiv]
            _ = 32 * (32 ^ m * (9 * K) + 7) := by rw [pow_succ']; ring
        rw [Nat.eq_of_mul_eq_mul_left (by decide : 0 < 32) h23, Nat.mul_add_mod]
      intro j hj
      cases j with
      | zero =>
          unfold shortcutParityWord
          have h1 : iterShortcut 1 r = 48 * d + 26 := hs0
          have h2 : iterShortcut 2 r = 24 * d + 13 := by
            rw [show (2 : ℕ) = 1 + 1 from rfl, iterShortcut_add]
            change shortcutStep (iterShortcut 1 r) = _; rw [h1]; exact hs1
          have h3 : iterShortcut 3 r = 36 * d + 20 := by
            rw [show (3 : ℕ) = 1 + 2 from rfl, iterShortcut_add]
            change shortcutStep (iterShortcut 2 r) = _; rw [h2]; exact hs2
          have h4 : iterShortcut 4 r = 18 * d + 10 := by
            rw [show (4 : ℕ) = 1 + 3 from rfl, iterShortcut_add]
            change shortcutStep (iterShortcut 3 r) = _; rw [h3]; exact hs3
          simp only [mul_zero, zero_add, h1, h2, h3, h4]
          have h0 : iterShortcut 0 r = r := rfl
          rw [h0, hr_eq]
          simp [show (32 * d + 17) % 2 = 1 by omega, show (48 * d + 26) % 2 = 0 by omega,
                show (24 * d + 13) % 2 = 1 by omega, show (36 * d + 20) % 2 = 0 by omega,
                show (18 * d + 10) % 2 = 0 by omega]
      | succ i =>
          have h5 : iterShortcut 5 r = 9 * d + 5 := by
            rw [show (5 : ℕ) = 1 + (1 + (1 + (1 + 1))) from rfl,
              iterShortcut_add, iterShortcut_add, iterShortcut_add, iterShortcut_add]
            change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep r)))) = _
            rw [hs0, hs1, hs2, hs3, hs4]
          have hih := ih (9 * d + 5) hnext_mod i (by omega)
          have hsh : ∀ a : ℕ, shortcutParityWord r (5 + a) = shortcutParityWord (9 * d + 5) a := fun a => by
            unfold shortcutParityWord; rw [iterShortcut_add, h5]
          refine ⟨by rw [show 5 * (i + 1) = 5 + 5 * i by omega, hsh]; exact hih.1,
                  by rw [show 5 * (i + 1) + 1 = 5 + (5 * i + 1) by omega, hsh]; exact hih.2.1,
                  by rw [show 5 * (i + 1) + 2 = 5 + (5 * i + 2) by omega, hsh]; exact hih.2.2.1,
                  by rw [show 5 * (i + 1) + 3 = 5 + (5 * i + 3) by omega, hsh]; exact hih.2.2.2.1,
                  by rw [show 5 * (i + 1) + 4 = 5 + (5 * i + 4) by omega, hsh]; exact hih.2.2.2.2⟩

/-- **Explicit Infinite Regime-B Separation (`∀ M ≥ 1`):**
Constructs odd `x₀(M)` emitting `1^(4M) (10 100)^M` (`L = 9M`): strict ballot, linear
`altRunCount = 4M`, linear `superBlockCount = 2M + 1`, and constant `ascRunCount = 1`. -/
theorem regime_b_infinite_family_linear_superblock_const_ascRun (M : ℕ) (hM : 1 ≤ M) :
    ∃ x₀ : ℕ, 1 ≤ x₀ ∧ x₀ % 2 = 1 ∧
      IsStrictBallotWord (9 * M) (shortcutParityWord x₀) ∧
      altRunCount (9 * M) (shortcutParityWord x₀) = 4 * M ∧
      superBlockCount (9 * M) (shortcutParityWord x₀) = 2 * M + 1 ∧
      ascRunCount (9 * M) (shortcutParityWord x₀) = 1 := by
  set mod : ℕ := 32 ^ M
  have hmod_ge32 : 32 ≤ mod := by
    calc 32 = 32 ^ 1 := by norm_num
      _ ≤ 32 ^ M := Nat.pow_le_pow_right (by decide) hM
  have hcop23 : Nat.Coprime 23 mod := (show Nat.Coprime 23 32 by decide).pow_right M
  have hinv23 : (23 : ℤ) * Nat.gcdA 23 mod + (mod : ℤ) * Nat.gcdB 23 mod = 1 := by
    have h := Nat.gcd_eq_gcd_ab 23 mod; rw [hcop23.gcd_eq_one] at h; simpa using h.symm
  set r_z : ℤ := (7 * Nat.gcdA 23 mod) % (mod : ℤ)
  have hr_nn : 0 ≤ r_z := Int.emod_nonneg _ (by omega)
  set r_M : ℕ := r_z.toNat
  have hr_mod : (23 * r_M) % mod = 7 := by
    have hz : ((23 * r_M : ℕ) : ℤ) % (mod : ℤ) = 7 := by
      have hrm : (r_M : ℤ) = r_z := Int.toNat_of_nonneg hr_nn
      calc ((23 * r_M : ℕ) : ℤ) % (mod : ℤ)
          = (23 * ((7 * Nat.gcdA 23 mod) % (mod : ℤ))) % (mod : ℤ) := by push_cast; rw [hrm]
        _ = (7 * (23 * Nat.gcdA 23 mod)) % (mod : ℤ) := by
            rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]; ring_nf
        _ = (7 * (1 - (mod : ℤ) * Nat.gcdB 23 mod)) % (mod : ℤ) := by congr 2; linarith
        _ = 7 % (mod : ℤ) := by
            rw [mul_sub, mul_one,
              show 7 * ((mod : ℤ) * Nat.gcdB 23 mod) = (mod : ℤ) * (7 * Nat.gcdB 23 mod) by ring,
              Int.sub_mul_emod_self_left]
        _ = 7 := Int.emod_eq_of_lt (by norm_num) (by omega)
    exact_mod_cast hz
  have hr_odd : r_M % 2 = 1 := by
    have h32 : 32 ∣ mod := by dsimp [mod]; rw [show M = (M - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 32 _
    have h := congrArg (· % 32) hr_mod; rw [Nat.mod_mod_of_dvd _ h32] at h; omega
  set rhs : ℕ := (r_M + 1) / 2
  have hcop3 : Nat.Coprime (3 ^ (4 * M)) mod :=
    ((show Nat.Coprime 3 32 by decide).pow_left _).pow_right M
  have hinv3 : ((3 ^ (4 * M) : ℕ) : ℤ) * Nat.gcdA (3 ^ (4 * M)) mod +
      (mod : ℤ) * Nat.gcdB (3 ^ (4 * M)) mod = 1 := by
    have h := Nat.gcd_eq_gcd_ab (3 ^ (4 * M)) mod; rw [hcop3.gcd_eq_one] at h; simpa using h.symm
  set q_z : ℤ := ((rhs : ℤ) * Nat.gcdA (3 ^ (4 * M)) mod) % (mod : ℤ)
  have hq_nn : 0 ≤ q_z := Int.emod_nonneg _ (by omega)
  set q0 : ℕ := q_z.toNat
  set q : ℕ := if q0 = 0 then mod else q0
  have hq_pos : 1 ≤ q := by dsimp [q]; split_ifs <;> omega
  have h3q_mod : (3 ^ (4 * M) * q) % mod = rhs % mod := by
    have hz : ((3 ^ (4 * M) * q : ℕ) : ℤ) % (mod : ℤ) = (rhs : ℤ) % (mod : ℤ) := by
      have hqm : (q : ℤ) % (mod : ℤ) = ((rhs : ℤ) * Nat.gcdA (3 ^ (4 * M)) mod) % (mod : ℤ) := by
        dsimp [q, q0]; split_ifs with h0
        · rw [Int.emod_self]; exact (show q_z = 0 by omega).symm
        · rw [Int.toNat_of_nonneg hq_nn, Int.emod_emod]
      calc ((3 ^ (4 * M) * q : ℕ) : ℤ) % (mod : ℤ)
          = (((3 ^ (4 * M) : ℕ) : ℤ) % (mod : ℤ) * ((q : ℤ) % (mod : ℤ))) % (mod : ℤ) := by
              push_cast; rw [Int.mul_emod]
        _ = ((rhs : ℤ) * (((3 ^ (4 * M) : ℕ) : ℤ) * Nat.gcdA (3 ^ (4 * M)) mod)) % (mod : ℤ) := by
              rw [hqm, ← Int.mul_emod]; ring_nf
        _ = ((rhs : ℤ) * (1 - (mod : ℤ) * Nat.gcdB (3 ^ (4 * M)) mod)) % (mod : ℤ) := by
              congr 2; linarith
        _ = (rhs : ℤ) % (mod : ℤ) := by
              rw [mul_sub, mul_one,
                show (rhs : ℤ) * ((mod : ℤ) * Nat.gcdB (3 ^ (4 * M)) mod) =
                  (mod : ℤ) * ((rhs : ℤ) * Nat.gcdB (3 ^ (4 * M)) mod) by ring,
                Int.sub_mul_emod_self_left]
    exact_mod_cast hz
  set x₀ : ℕ := 2 ^ (4 * M + 1) * q - 1
  have hx0_pos : 1 ≤ x₀ := by
    have : 2 ^ (4 * M + 1) * q = 2 * (2 ^ (4 * M) * q) := by rw [pow_succ']; ring
    have : 1 ≤ 2 ^ (4 * M) * q := Nat.mul_pos Nat.one_le_two_pow hq_pos
    dsimp [x₀]; omega
  have hx0_odd : x₀ % 2 = 1 := by
    have : 2 ^ (4 * M + 1) * q = 2 * (2 ^ (4 * M) * q) := by rw [pow_succ']; ring
    have : 1 ≤ 2 ^ (4 * M) * q := Nat.mul_pos Nat.one_le_two_pow hq_pos
    dsimp [x₀]; omega
  have hw_lo : ∀ t < 4 * M, shortcutParityWord x₀ t = true := fun t ht => by
    unfold shortcutParityWord
    rw [show x₀ = 2 ^ (4 * M + 1) * q - 1 from rfl,
      iterShortcut_ones_step_loc t (4 * M + 1) q (by omega) hq_pos]
    have h2 : 2 ^ (4 * M + 1 - t) = 2 * 2 ^ (4 * M - t) := by rw [← pow_succ']; congr 1; omega
    have hp : 1 ≤ 2 ^ (4 * M - t) * (3 ^ t * q) :=
      Nat.mul_pos Nat.one_le_two_pow (Nat.mul_pos (Nat.one_le_pow _ 3 (by decide)) hq_pos)
    rw [h2, mul_assoc]; simp; omega
  have hx_mid : iterShortcut (4 * M) x₀ = 2 * (3 ^ (4 * M) * q) - 1 := by
    rw [show x₀ = 2 ^ (4 * M + 1) * q - 1 from rfl,
      iterShortcut_ones_step_loc (4 * M) (4 * M + 1) q (by omega) hq_pos,
      show 4 * M + 1 - 4 * M = 1 by omega, pow_one]
  have hmid_mod : (23 * iterShortcut (4 * M) x₀) % mod = 7 % mod := by
    have hr_lt : r_M < mod := by
      have := Int.emod_lt_of_pos (7 * Nat.gcdA 23 mod) (by omega : (0 : ℤ) < (mod : ℤ))
      dsimp [r_M, r_z]; omega
    have hdiv : 3 ^ (4 * M) * q = mod * (3 ^ (4 * M) * q / mod) + rhs := by
      have h := Nat.div_add_mod (3 ^ (4 * M) * q) mod
      rw [h3q_mod, Nat.mod_eq_of_lt (by omega : rhs < mod)] at h; exact h.symm
    have h2q : iterShortcut (4 * M) x₀ % mod = r_M % mod := by
      have hpos_q : 1 ≤ 3 ^ (4 * M) * q := Nat.mul_pos (Nat.one_le_pow _ 3 (by decide)) hq_pos
      have hrhs : 2 * rhs = r_M + 1 := by dsimp [rhs]; omega
      have h2div : 2 * (3 ^ (4 * M) * q) = mod * (2 * (3 ^ (4 * M) * q / mod)) + (r_M + 1) := by
        calc 2 * (3 ^ (4 * M) * q)
            = 2 * (mod * (3 ^ (4 * M) * q / mod) + rhs) := by rw [← hdiv]
          _ = mod * (2 * (3 ^ (4 * M) * q / mod)) + 2 * rhs := by ring
          _ = mod * (2 * (3 ^ (4 * M) * q / mod)) + (r_M + 1) := by rw [hrhs]
      have h1 : 2 * (3 ^ (4 * M) * q) - 1 = mod * (2 * (3 ^ (4 * M) * q / mod)) + r_M := by
        omega
      rw [hx_mid, h1, Nat.mul_add_mod]
    rw [Nat.mul_mod, h2q, ← Nat.mul_mod, hr_mod, Nat.mod_eq_of_lt (by omega : 7 < mod)]
  have hw_hi_blk : ∀ j < M,
      shortcutParityWord x₀ (4 * M + 5 * j) = true ∧
      shortcutParityWord x₀ (4 * M + 5 * j + 1) = false ∧
      shortcutParityWord x₀ (4 * M + 5 * j + 2) = true ∧
      shortcutParityWord x₀ (4 * M + 5 * j + 3) = false ∧
      shortcutParityWord x₀ (4 * M + 5 * j + 4) = false := by
    intro j hj
    have h := block_10100_chain_parity M (iterShortcut (4 * M) x₀) hmid_mod j hj
    have hsh : ∀ a : ℕ, shortcutParityWord x₀ (4 * M + a) =
        shortcutParityWord (iterShortcut (4 * M) x₀) a := fun a => by
      unfold shortcutParityWord; rw [iterShortcut_add]
    have hsh2 : ∀ a : ℕ, shortcutParityWord x₀ (a + 4 * M) =
        shortcutParityWord (iterShortcut (4 * M) x₀) a := fun a => by
      unfold shortcutParityWord; rw [show a + 4 * M = 4 * M + a by omega, iterShortcut_add]
    exact ⟨by rw [hsh]; exact h.1,
           by rw [show 4 * M + 5 * j + 1 = (5 * j + 1) + 4 * M by omega, hsh2]; exact h.2.1,
           by rw [show 4 * M + 5 * j + 2 = (5 * j + 2) + 4 * M by omega, hsh2]; exact h.2.2.1,
           by rw [show 4 * M + 5 * j + 3 = (5 * j + 3) + 4 * M by omega, hsh2]; exact h.2.2.2.1,
           by rw [show 4 * M + 5 * j + 4 = (5 * j + 4) + 4 * M by omega, hsh2]; exact h.2.2.2.2⟩
  have hw_hi_pat : ∀ s < 5 * M,
      shortcutParityWord x₀ (4 * M + s) = decide (s % 5 = 0 ∨ s % 5 = 2) := by
    intro s hs
    have h := hw_hi_blk (s / 5) (by omega)
    have hdm : s = 5 * (s / 5) + s % 5 := by omega
    have hmod5 : s % 5 = 0 ∨ s % 5 = 1 ∨ s % 5 = 2 ∨ s % 5 = 3 ∨ s % 5 = 4 := by omega
    rcases hmod5 with hm | hm | hm | hm | hm
    · rw [hdm, hm, add_zero]; simpa using h.1
    · rw [show 4 * M + s = 4 * M + 5 * (s / 5) + 1 by omega, h.2.1, hm]; decide
    · rw [show 4 * M + s = 4 * M + 5 * (s / 5) + 2 by omega, h.2.2.1, hm]; decide
    · rw [show 4 * M + s = 4 * M + 5 * (s / 5) + 3 by omega, h.2.2.2.1, hm]; decide
    · rw [show 4 * M + s = 4 * M + 5 * (s / 5) + 4 by omega, h.2.2.2.2, hm]; decide
  have hones_lo : ∀ t ≤ 4 * M, onesTotal t (shortcutParityWord x₀) = t := by
    intro t ht; induction t with
    | zero => simp [onesTotal]
    | succ t ih => rw [onesTotal_succ_eq, ih (by omega), hw_lo t (by omega)]; simp
  have hones_blk : ∀ j ≤ M, onesTotal (4 * M + 5 * j) (shortcutParityWord x₀) = 4 * M + 2 * j := by
    intro j hj; induction j with
    | zero => simpa using hones_lo (4 * M) le_rfl
    | succ j ih =>
        have hb := hw_hi_blk j (by omega)
        rw [show 4 * M + 5 * (j + 1) = (4 * M + 5 * j + 4) + 1 by omega, onesTotal_succ_eq, hb.2.2.2.2,
            show 4 * M + 5 * j + 4 = (4 * M + 5 * j + 3) + 1 by omega, onesTotal_succ_eq, hb.2.2.2.1,
            show 4 * M + 5 * j + 3 = (4 * M + 5 * j + 2) + 1 by omega, onesTotal_succ_eq, hb.2.2.1,
            show 4 * M + 5 * j + 2 = (4 * M + 5 * j + 1) + 1 by omega, onesTotal_succ_eq, hb.2.1,
            show 4 * M + 5 * j + 1 = (4 * M + 5 * j) + 1 by omega, onesTotal_succ_eq, hb.1,
            ih (by omega)]
        simp; omega
  have hbal : IsStrictBallotWord (9 * M) (shortcutParityWord x₀) := by
    intro t ht1 htL
    by_cases hle : t ≤ 4 * M
    · rw [hones_lo t hle]; exact Nat.pow_lt_pow_left (by decide) (by omega)
    · set s := t - 4 * M; set j := s / 5; set i := s % 5
      have ht_eq : t = 4 * M + 5 * j + i := by omega
      have hcore : ∀ (a b : ℕ), 2 ^ a < 3 ^ b →
          2 ^ (4 * (M - j) + 9 * j + a) < 3 ^ (4 * (M - j) + 6 * j + b) := fun a b hab => by
        have h1 : 2 ^ (4 * (M - j) + 9 * j) ≤ 3 ^ (4 * (M - j) + 6 * j) := by
          rw [pow_add, pow_add, pow_mul, pow_mul, pow_mul, pow_mul]
          exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2 ^ 4 ≤ 3 ^ 4) _)
            (Nat.pow_le_pow_left (by decide : 2 ^ 9 ≤ 3 ^ 6) _)
        rw [pow_add 2 (4 * (M - j) + 9 * j) a, pow_add 3 (4 * (M - j) + 6 * j) b]
        exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h1)
          (Nat.mul_lt_mul_of_pos_left hab (pow_pos (by decide : 0 < 3) (4 * (M - j) + 6 * j)))
      have hcore_gap : ∀ (a b : ℕ), j + 1 ≤ M → 16 * 2 ^ a < 81 * 3 ^ b →
          2 ^ (4 * (M - j) + 9 * j + a) < 3 ^ (4 * (M - j) + 6 * j + b) := fun a b hj1 hab => by
        have hm1 : 4 * (M - j) = 4 + 4 * (M - j - 1) := by omega
        rw [hm1, show 4 + 4 * (M - j - 1) + 9 * j + a = (4 * (M - j - 1) + 9 * j) + (4 + a) by omega,
            show 4 + 4 * (M - j - 1) + 6 * j + b = (4 * (M - j - 1) + 6 * j) + (4 + b) by omega,
            pow_add 2 (4 * (M - j - 1) + 9 * j) (4 + a), pow_add 3 (4 * (M - j - 1) + 6 * j) (4 + b)]
        have h1 : 2 ^ (4 * (M - j - 1) + 9 * j) ≤ 3 ^ (4 * (M - j - 1) + 6 * j) := by
          rw [pow_add, pow_add, pow_mul, pow_mul, pow_mul, pow_mul]
          exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2 ^ 4 ≤ 3 ^ 4) _)
            (Nat.pow_le_pow_left (by decide : 2 ^ 9 ≤ 3 ^ 6) _)
        have h2 : 2 ^ (4 + a) < 3 ^ (4 + b) := by rw [pow_add, pow_add]; simpa using hab
        exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h1)
          (Nat.mul_lt_mul_of_pos_left h2 (pow_pos (by decide : 0 < 3) (4 * (M - j - 1) + 6 * j)))
      have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases hi_cases with hi | hi | hi | hi | hi
      · rw [ht_eq, hi, add_zero, hones_blk j (by omega)]
        rw [show 4 * M + 5 * j = 4 * (M - j) + 9 * j by omega,
            show 4 * M + 2 * j = 4 * (M - j) + 6 * j by omega]
        by_cases hj0 : j = 0
        · rw [hj0]; simp; exact Nat.pow_lt_pow_left (by decide) (by omega)
        · have : 2 ^ (9 * j) < 3 ^ (6 * j) := by
            rw [pow_mul, pow_mul]; exact Nat.pow_lt_pow_left (by decide : 2 ^ 9 < 3 ^ 6) (by omega)
          rw [pow_add, pow_add]
          exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by
              rw [pow_mul, pow_mul]; exact Nat.pow_le_pow_left (by decide : 2 ^ 4 ≤ 3 ^ 4) _))
            (Nat.mul_lt_mul_of_pos_left this (pow_pos (by decide : 0 < 3) _))
      · have hb := hw_hi_blk j (by omega)
        rw [ht_eq, hi, onesTotal_succ_eq, hones_blk j (by omega), hb.1, ite_eq_left rfl]
        rw [show 4 * M + 5 * j + 1 = 4 * (M - j) + 9 * j + 1 by omega,
            show 4 * M + 2 * j + 1 = 4 * (M - j) + 6 * j + 1 by omega]
        exact hcore 1 1 (by decide)
      · have hb := hw_hi_blk j (by omega)
        rw [ht_eq, hi, show 4 * M + 5 * j + 2 = (4 * M + 5 * j + 1) + 1 by omega,
            onesTotal_succ_eq, hb.2.1, onesTotal_succ_eq, hones_blk j (by omega), hb.1]
        simp only [↓reduceIte, Bool.false_eq_true, add_zero]
        rw [show 4 * M + 5 * j + 1 + 1 = 4 * (M - j) + 9 * j + 2 by omega,
            show 4 * M + 2 * j + 1 = 4 * (M - j) + 6 * j + 1 by omega]
        exact hcore_gap 2 1 (by omega) (by decide)
      · have hb := hw_hi_blk j (by omega)
        rw [ht_eq, hi, show 4 * M + 5 * j + 3 = (4 * M + 5 * j + 2) + 1 by omega,
            onesTotal_succ_eq, hb.2.2.1, onesTotal_succ_eq, hb.2.1,
            onesTotal_succ_eq, hones_blk j (by omega), hb.1]
        simp only [↓reduceIte, Bool.false_eq_true, add_zero]
        rw [show 4 * M + 5 * j + 2 + 1 = 4 * (M - j) + 9 * j + 3 by omega,
            show 4 * M + 2 * j + 1 + 1 = 4 * (M - j) + 6 * j + 2 by omega]
        exact hcore 3 2 (by decide)
      · have hb := hw_hi_blk j (by omega)
        rw [ht_eq, hi, show 4 * M + 5 * j + 4 = (4 * M + 5 * j + 3) + 1 by omega,
            onesTotal_succ_eq, hb.2.2.2.1, onesTotal_succ_eq, hb.2.2.1,
            onesTotal_succ_eq, hb.2.1, onesTotal_succ_eq, hones_blk j (by omega), hb.1]
        simp only [↓reduceIte, Bool.false_eq_true, add_zero]
        rw [show 4 * M + 5 * j + 3 + 1 = 4 * (M - j) + 9 * j + 4 by omega,
            show 4 * M + 2 * j + 1 + 1 = 4 * (M - j) + 6 * j + 2 by omega]
        exact hcore_gap 4 2 (by omega) (by decide)
  have hrc : altRunCount (9 * M) (shortcutParityWord x₀) = 4 * M := by
    unfold altRunCount; rw [ite_eq_right (by omega : 9 * M ≠ 0)]
    have hflt : (Finset.range (9 * M - 1)).filter
        (fun t => shortcutParityWord x₀ (t + 1) ≠ shortcutParityWord x₀ t) =
        ((Finset.range (5 * M - 1)).filter (fun s => s % 5 ≠ 3)).image (· + 4 * M) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨ht, hne⟩
        by_cases hlt : t < 4 * M
        · exfalso
          by_cases hlast : t + 1 = 4 * M
          · rw [hw_lo t hlt, hlast, show 4 * M = 4 * M + 0 by omega, hw_hi_pat 0 (by omega)] at hne
            exact hne (by decide)
          · rw [hw_lo t hlt, hw_lo (t + 1) (by omega)] at hne; exact hne rfl
        · refine ⟨t - 4 * M, ⟨by omega, ?_⟩, by omega⟩
          intro h3
          rw [show t = 4 * M + (t - 4 * M) by omega,
              show 4 * M + (t - 4 * M) + 1 = 4 * M + (t - 4 * M + 1) by omega,
              hw_hi_pat (t - 4 * M) (by omega), hw_hi_pat (t - 4 * M + 1) (by omega)] at hne
          exact hne (by simp [h3, show (t - 4 * M + 1) % 5 = 4 by omega])
      · rintro ⟨s, ⟨hs, h3⟩, rfl⟩; refine ⟨by omega, ?_⟩
        rw [show s + 4 * M = 4 * M + s by omega, show 4 * M + s + 1 = 4 * M + (s + 1) by omega,
            hw_hi_pat s (by omega), hw_hi_pat (s + 1) (by omega)]
        have : s % 5 = 0 ∨ s % 5 = 1 ∨ s % 5 = 2 ∨ s % 5 = 4 := by omega
        rcases this with hm | hm | hm | hm <;>
          simp [hm, show (s + 1) % 5 = (s % 5 + 1) % 5 by omega]
    have hbad : ((Finset.range (5 * M - 1)).filter (fun s => s % 5 = 3)).card = M := by
      have hbi : (Finset.range (5 * M - 1)).filter (fun s => s % 5 = 3) =
          (Finset.range M).image (fun j => 5 * j + 3) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        exact ⟨fun ⟨hs, h3⟩ => ⟨s / 5, by omega, by omega⟩, fun ⟨j, hj, hs⟩ => ⟨by omega, by omega⟩⟩
      rw [hbi, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range (5 * M - 1))
      (p := fun s => s % 5 = 3)
    rw [Finset.card_range, hbad] at hsum
    have hflt_eq : ((Finset.range (5 * M - 1)).filter (fun s => s % 5 ≠ 3)).card =
        ((Finset.range (5 * M - 1)).filter (fun s => ¬s % 5 = 3)).card := rfl
    rw [hflt, Finset.card_image_of_injective _ (fun a b h => by omega), hflt_eq]; omega
  have hsbc : superBlockCount (9 * M) (shortcutParityWord x₀) = 2 * M + 1 := by
    unfold superBlockCount; rw [ite_eq_right (by omega : 9 * M ≠ 0)]
    have hflt : (Finset.range (9 * M - 2)).filter
        (fun t => shortcutParityWord x₀ (t + 2) ≠ shortcutParityWord x₀ t) =
        {4 * M - 1} ∪ ((Finset.range (5 * M - 2)).filter (fun s => s % 5 = 2 ∨ s % 5 = 3)).image (· + 4 * M) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro ⟨ht, hne⟩
        by_cases hlt : t < 4 * M - 1
        · exfalso
          by_cases hlast : t + 2 = 4 * M
          · rw [hw_lo t (by omega), hlast, show 4 * M = 4 * M + 0 by omega, hw_hi_pat 0 (by omega)] at hne
            exact hne (by decide)
          · rw [hw_lo t (by omega), hw_lo (t + 2) (by omega)] at hne; exact hne rfl
        · by_cases heq : t = 4 * M - 1
          · left; exact heq
          · right; refine ⟨t - 4 * M, ⟨by omega, ?_⟩, by omega⟩
            rw [show t = 4 * M + (t - 4 * M) by omega,
                show 4 * M + (t - 4 * M) + 2 = 4 * M + (t - 4 * M + 2) by omega,
                hw_hi_pat (t - 4 * M) (by omega), hw_hi_pat (t - 4 * M + 2) (by omega)] at hne
            have h5 : (t - 4 * M) % 5 = 0 ∨ (t - 4 * M) % 5 = 1 ∨ (t - 4 * M) % 5 = 2 ∨
                (t - 4 * M) % 5 = 3 ∨ (t - 4 * M) % 5 = 4 := by omega
            rcases h5 with hm | hm | hm | hm | hm
            · exfalso; exact hne (by simp [hm, show (t - 4 * M + 2) % 5 = 2 by omega])
            · exfalso; exact hne (by simp [hm, show (t - 4 * M + 2) % 5 = 3 by omega])
            · left; exact hm
            · right; exact hm
            · exfalso; exact hne (by simp [hm, show (t - 4 * M + 2) % 5 = 1 by omega])
      · rintro (rfl | ⟨s, ⟨hs, h23⟩, rfl⟩)
        · refine ⟨by omega, ?_⟩
          rw [hw_lo (4 * M - 1) (by omega), show 4 * M - 1 + 2 = 4 * M + 1 by omega, hw_hi_pat 1 (by omega)]
          decide
        · refine ⟨by omega, ?_⟩
          rw [show s + 4 * M = 4 * M + s by omega, show 4 * M + s + 2 = 4 * M + (s + 2) by omega,
              hw_hi_pat s (by omega), hw_hi_pat (s + 2) (by omega)]
          rcases h23 with hm | hm <;> simp [hm, show (s + 2) % 5 = (s % 5 + 2) % 5 by omega]
    have hdisj : Disjoint ({4 * M - 1} : Finset ℕ)
        (((Finset.range (5 * M - 2)).filter (fun s => s % 5 = 2 ∨ s % 5 = 3)).image (· + 4 * M)) := by
      rw [Finset.disjoint_left]; intro t ht1 ht2
      rw [Finset.mem_singleton] at ht1; rw [Finset.mem_image] at ht2
      rcases ht2 with ⟨s, _, hs⟩; omega
    have hcard_hi : ((Finset.range (5 * M - 2)).filter (fun s => s % 5 = 2 ∨ s % 5 = 3)).card = 2 * M - 1 := by
      have hbi : (Finset.range (5 * M - 2)).filter (fun s => s % 5 = 2 ∨ s % 5 = 3) =
          ((Finset.range M).image (fun j => 5 * j + 2)) ∪
          ((Finset.range (M - 1)).image (fun j => 5 * j + 3)) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hs, h2 | h3⟩
          · left; exact ⟨s / 5, by omega, by omega⟩
          · right; exact ⟨s / 5, by omega, by omega⟩
        · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
          · exact ⟨by omega, Or.inl (by omega)⟩
          · exact ⟨by omega, Or.inr (by omega)⟩
      have hd : Disjoint ((Finset.range M).image (fun j => 5 * j + 2))
          ((Finset.range (M - 1)).image (fun j => 5 * j + 3)) := by
        rw [Finset.disjoint_left]; intro s h1 h2
        rw [Finset.mem_image] at h1 h2; rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; omega
      rw [hbi, Finset.card_union_of_disjoint hd,
        Finset.card_image_of_injective _ (fun a b h => by omega),
        Finset.card_image_of_injective _ (fun a b h => by omega),
        Finset.card_range, Finset.card_range]; omega
    rw [hflt, Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
        Finset.card_image_of_injective _ (fun a b h => by omega), hcard_hi]; omega
  have hasc : ascRunCount (9 * M) (shortcutParityWord x₀) = 1 := by
    unfold ascRunCount
    have hflt : (Finset.range (9 * M - 1)).filter (fun t =>
        shortcutParityWord x₀ t = true ∧ shortcutParityWord x₀ (t + 1) = true ∧
          (t = 0 ∨ shortcutParityWord x₀ (t - 1) = false)) = {0} := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨ht, ht0, ht1, hpre⟩
        by_contra hne0
        have hprev : shortcutParityWord x₀ (t - 1) = false := hpre.resolve_left hne0
        by_cases hlt : t - 1 < 4 * M
        · rw [hw_lo (t - 1) hlt] at hprev; exact Bool.noConfusion hprev
        · have ht_ge : 4 * M ≤ t := by omega
          rw [show t = 4 * M + (t - 4 * M) by omega, hw_hi_pat (t - 4 * M) (by omega)] at ht0
          rw [show t + 1 = 4 * M + (t - 4 * M + 1) by omega, hw_hi_pat (t - 4 * M + 1) (by omega)] at ht1
          simp only [decide_eq_true_eq] at ht0 ht1; omega
      · rintro rfl; refine ⟨by omega, hw_lo 0 (by omega), hw_lo 1 (by omega), Or.inl rfl⟩
    rw [hflt, Finset.card_singleton]
  exact ⟨x₀, hx0_pos, hx0_odd, hbal, hrc, hsbc, hasc⟩

end

end CollatzAnalytic.AscRunSeparationFamilyBase

/- APAF Bioinformatics | AscRunSeparationFamilyBase.lean | Approved | 2026-12-24 -/
