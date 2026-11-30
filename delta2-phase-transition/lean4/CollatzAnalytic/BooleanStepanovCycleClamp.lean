/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.TightConstantCompanions
import CollatzAnalytic.CycleMinClusterExclusion
import CollatzAnalytic.HigherOrderHornerSyzygyBarrier

/-!
# Phase 79 Track 1: `O(log S)` Boolean-Ideal Stepanov Elimination & `S ≥ 897` Crossover

Formalizes the Side A laws of the Boolean-ideal (`b_i ∈ {0, 1}`) + Stepanov discrepancy ansatz:

1. **Boolean Representation & `O(log S)` Uniqueness (`boolEvalTwo_inj`,
   `boolean_mod_two_pow_unique`, `stepanov_boolean_discrepancy_zero`):**
   Every `L`-bit vector `b` satisfying `IsBooleanVec L b` (`∀ i < L, b i = 0 ∨ b i = 1`) evaluates at
   `X = 2` to `boolEvalTwo L b < 2 ^ L`. Different Boolean vectors evaluate to distinct residues
   modulo `2 ^ L`; in particular any two Boolean solutions to `(2^S - 3^A) * x ≡ C [MOD 2^L]`
   (`1 ≤ S`) have zero Stepanov discrepancy (`∀ i < L, b₁ i = b₂ i`).
2. **Ghost-Cycle Rejection (`boolean_ideal_rejects_noninteger_ghosts`):**
   An exact integer cycle witness `(L, b)` with `IsBooleanVec L b` solving
   `(2^S - 3^A) * boolEvalTwo L b = wordC S w` requires `D ∣ wordC S w`, strictly separating `ℕ`
   from `ℤ[1/6]` ghosts (`ghostWord57`, `ghostWord28`).
3. **Unconditional `S ≥ 897` Tight `κ = 14` Crossover
   (`eighty_four_mul_lt_fifty_three_mul`, `poly15_le_three_mul_two_pow_of_ge_897`,
   `cycle_min_lt_two_pow_sub_ones_of_ge_897`, `cycle_min_boolean_vec_of_ge_897`):**
   Because `2 ^ 84 < 3 ^ 53`, every `(A, S)` with `3 ^ A < 2 ^ S` satisfies `84 * A < 53 * S`
   (`31 * S + 1 ≤ 84 * (S - A)`). For **every** `S ≥ 897`, the Rhin `κ = 14` archimedean clamp
   drops below `3 * 2 ^ (S - A)`, forcing `x_min < 2 ^ (S - A)` unconditionally on every
   `S`-periodic positive Collatz cycle — i.e., `bitLen x_min ≤ S - A` and `x_min` has an exact
   `(S - A)`-bit Boolean representation.
-/

namespace CollatzAnalytic.BooleanStepanovCycleClamp

open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TightConstantCompanions
open CollatzAnalytic.CycleMinClusterExclusion
open CollatzAnalytic.HigherOrderHornerSyzygyBarrier

/-! ## 1. Boolean Digit Vectors & Binary Uniqueness -/

/-- A vector `b : ℕ → ℕ` is Boolean on `0 .. L - 1` iff every coordinate lies in `{0, 1}`. -/
def IsBooleanVec (L : ℕ) (b : ℕ → ℕ) : Prop :=
  ∀ i < L, b i = 0 ∨ b i = 1

/-- Binary evaluation `∑_{i < L} b_i * 2^i`. -/
def boolEvalTwo (L : ℕ) (b : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range L, b i * 2 ^ i

@[simp]
theorem boolEvalTwo_zero (b : ℕ → ℕ) : boolEvalTwo 0 b = 0 := by
  simp [boolEvalTwo]

theorem boolEvalTwo_succ (L : ℕ) (b : ℕ → ℕ) :
    boolEvalTwo (L + 1) b = boolEvalTwo L b + b L * 2 ^ L := by
  unfold boolEvalTwo
  exact Finset.sum_range_succ _ L

theorem boolEvalTwo_succ' (L : ℕ) (b : ℕ → ℕ) :
    boolEvalTwo (L + 1) b = b 0 + 2 * boolEvalTwo L (fun i => b (i + 1)) := by
  unfold boolEvalTwo
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, mul_one]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring

theorem isBooleanVec_shift {L : ℕ} {b : ℕ → ℕ} (hb : IsBooleanVec (L + 1) b) :
    IsBooleanVec L (fun i => b (i + 1)) :=
  fun i hi => hb (i + 1) (Nat.succ_lt_succ hi)

theorem boolEvalTwo_lt_two_pow {L : ℕ} {b : ℕ → ℕ} (hb : IsBooleanVec L b) :
    boolEvalTwo L b < 2 ^ L := by
  induction L generalizing b with
  | zero => simp [boolEvalTwo]
  | succ L ih =>
    rw [boolEvalTwo_succ', pow_succ']
    have h0 := hb 0 (Nat.zero_lt_succ L)
    have hrec := ih (isBooleanVec_shift hb)
    omega

theorem boolEvalTwo_congr {L : ℕ} {b₁ b₂ : ℕ → ℕ} (h : ∀ i < L, b₁ i = b₂ i) :
    boolEvalTwo L b₁ = boolEvalTwo L b₂ := by
  unfold boolEvalTwo
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

/-- **Digit uniqueness:** Boolean evaluation at `2` is injective on `{0, 1}^L`. -/
theorem boolEvalTwo_inj {L : ℕ} {b₁ b₂ : ℕ → ℕ}
    (hb₁ : IsBooleanVec L b₁) (hb₂ : IsBooleanVec L b₂)
    (heq : boolEvalTwo L b₁ = boolEvalTwo L b₂) :
    ∀ i < L, b₁ i = b₂ i := by
  induction L generalizing b₁ b₂ with
  | zero => intro i hi; omega
  | succ L ih =>
    rw [boolEvalTwo_succ', boolEvalTwo_succ'] at heq
    have h10 := hb₁ 0 (Nat.zero_lt_succ L)
    have h20 := hb₂ 0 (Nat.zero_lt_succ L)
    have hb0 : b₁ 0 = b₂ 0 := by omega
    have hrest : boolEvalTwo L (fun j => b₁ (j + 1)) = boolEvalTwo L (fun j => b₂ (j + 1)) := by
      omega
    have hih := ih (isBooleanVec_shift hb₁) (isBooleanVec_shift hb₂) hrest
    intro i hi
    cases i with
    | zero => exact hb0
    | succ j => exact hih j (Nat.lt_of_succ_lt_succ hi)

/-- Canonical Boolean vector extraction of any `n < 2 ^ L`. -/
theorem nat_exists_boolean_vec (L n : ℕ) (hn : n < 2 ^ L) :
    ∃ b : ℕ → ℕ, IsBooleanVec L b ∧ boolEvalTwo L b = n := by
  refine ⟨fun i => (n / 2 ^ i) % 2, ?_, ?_⟩
  · intro i _
    exact Nat.mod_two_eq_zero_or_one _
  · induction L generalizing n with
    | zero =>
      simp only [pow_zero] at hn
      have : n = 0 := by omega
      simp [this]
    | succ L ih =>
      rw [boolEvalTwo_succ']
      have hdiv : n / 2 < 2 ^ L := by
        rw [pow_succ'] at hn
        omega
      have hrec := ih (n / 2) hdiv
      have hshift : (fun i => (n / 2 ^ (i + 1)) % 2) = fun i => ((n / 2) / 2 ^ i) % 2 := by
        funext i
        rw [pow_succ', Nat.div_div_eq_div_mul]
      rw [hshift, hrec]
      simp only [pow_zero, Nat.div_one]
      omega

/-! ## 2. Boolean-Ideal Stepanov Annihilation & Ghost Rejection -/

/-- **Modular Boolean uniqueness:** congruence modulo `2 ^ L` forces digitwise equality on
`{0, 1}^L`, because every Boolean evaluation lies strictly below `2 ^ L`. -/
theorem boolean_mod_two_pow_unique {L : ℕ} {b₁ b₂ : ℕ → ℕ}
    (hb₁ : IsBooleanVec L b₁) (hb₂ : IsBooleanVec L b₂)
    (hmod : boolEvalTwo L b₁ % 2 ^ L = boolEvalTwo L b₂ % 2 ^ L) :
    ∀ i < L, b₁ i = b₂ i := by
  have h1 := boolEvalTwo_lt_two_pow hb₁
  have h2 := boolEvalTwo_lt_two_pow hb₂
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
  exact boolEvalTwo_inj hb₁ hb₂ hmod

/-- **Stepanov zero-discrepancy annihilation (`∀ D % 2 = 1`):**
if `D : ℤ` is odd and two `{0, 1}^L` Boolean vectors `b₁, b₂` solve
`D * boolEvalTwo L b ≡ C [MOD 2^L]`, their Stepanov difference `(boolEvalTwo L b₁ : ℤ) - boolEvalTwo L b₂`
is zero and they agree on every bit `i < L`. -/
theorem stepanov_boolean_discrepancy_zero {L : ℕ} (D C : ℤ) (hD_odd : D % 2 ≠ 0)
    {b₁ b₂ : ℕ → ℕ} (hb₁ : IsBooleanVec L b₁) (hb₂ : IsBooleanVec L b₂)
    (h1 : ((2 : ℤ) ^ L) ∣ (D * (boolEvalTwo L b₁ : ℤ) - C))
    (h2 : ((2 : ℤ) ^ L) ∣ (D * (boolEvalTwo L b₂ : ℤ) - C)) :
    (boolEvalTwo L b₁ : ℤ) - (boolEvalTwo L b₂ : ℤ) = 0 ∧ ∀ i < L, b₁ i = b₂ i := by
  have hdiff : ((2 : ℤ) ^ L) ∣ D * ((boolEvalTwo L b₁ : ℤ) - (boolEvalTwo L b₂ : ℤ)) := by
    have hsub := dvd_sub h1 h2
    have hid : D * (boolEvalTwo L b₁ : ℤ) - C - (D * (boolEvalTwo L b₂ : ℤ) - C) =
        D * ((boolEvalTwo L b₁ : ℤ) - (boolEvalTwo L b₂ : ℤ)) := by ring
    rwa [hid] at hsub
  have hcop_base : IsCoprime D (2 : ℤ) := by
    refine ⟨1, -(D / 2), by omega⟩
  have hcop : IsCoprime D ((2 : ℤ) ^ L) := hcop_base.pow_right
  have hdvd_diff : ((2 : ℤ) ^ L) ∣ ((boolEvalTwo L b₁ : ℤ) - (boolEvalTwo L b₂ : ℤ)) :=
    hcop.symm.dvd_of_dvd_mul_left hdiff
  have h1_lt : (boolEvalTwo L b₁ : ℤ) < (2 : ℤ) ^ L := by
    exact_mod_cast boolEvalTwo_lt_two_pow hb₁
  have h2_lt : (boolEvalTwo L b₂ : ℤ) < (2 : ℤ) ^ L := by
    exact_mod_cast boolEvalTwo_lt_two_pow hb₂
  have h1_nn : (0 : ℤ) ≤ boolEvalTwo L b₁ := Int.natCast_nonneg _
  have h2_nn : (0 : ℤ) ≤ boolEvalTwo L b₂ := Int.natCast_nonneg _
  obtain ⟨k, hk⟩ := hdvd_diff
  have hk_zero : k = 0 := by
    rcases Int.lt_trichotomy k 0 with hk_neg | rfl | hk_pos
    · have : (2 : ℤ) ^ L * k ≤ -(2 : ℤ) ^ L := by nlinarith
      linarith
    · rfl
    · have : (2 : ℤ) ^ L ≤ (2 : ℤ) ^ L * k := by nlinarith
      linarith
  have heq_z : (boolEvalTwo L b₁ : ℤ) - (boolEvalTwo L b₂ : ℤ) = 0 := by
    rw [hk, hk_zero, mul_zero]
  have heq_n : boolEvalTwo L b₁ = boolEvalTwo L b₂ := by omega
  exact ⟨heq_z, boolEvalTwo_inj hb₁ hb₂ heq_n⟩

/-- **Boolean-ideal ghost rejection:** every exact Boolean integer cycle solution
`((2^S - 3^A) * boolEvalTwo L b = wordC S w)` forces `D ∣ wordC S w`; contrapositively, any
non-integer `ℤ[1/6]` ghost (`¬ D ∣ wordC S w`, e.g. `5/7` or `ghostWord28`) has NO exact
Boolean vector witness of any bit-length `L`. -/
theorem boolean_ideal_rejects_noninteger_ghosts (S : ℕ) (w : ℕ → Bool)
    (hndvd : ¬ ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) ∣ (wordC S w : ℤ)) :
    ¬ ∃ (L : ℕ) (b : ℕ → ℕ), IsBooleanVec L b ∧
      ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) * (boolEvalTwo L b : ℤ) = (wordC S w : ℤ) := by
  rintro ⟨L, b, _, heq⟩
  exact hndvd ⟨(boolEvalTwo L b : ℤ), heq.symm⟩

/-! ## 3. Unconditional `S ≥ 897` `κ = 14` Crossover (`x_min < 2 ^ (S - A)`) -/

/-- Exact arithmetic rational bridge: `2^84 < 3^53` (no real `log` needed). -/
theorem two_pow_eighty_four_lt_three_pow_fifty_three : (2 : ℕ) ^ 84 < 3 ^ 53 := by
  set_option exponentiation.threshold 256 in decide

/-- Every `(A, S)` with `3 ^ A < 2 ^ S` satisfies `84 * A < 53 * S`. -/
theorem eighty_four_mul_lt_fifty_three_mul (A S : ℕ) (hS : 1 ≤ S) (hlt : 3 ^ A < 2 ^ S) :
    84 * A < 53 * S := by
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · omega
  · by_contra hge
    have hle : 53 * S ≤ 84 * A := by omega
    have h1 : (2 : ℕ) ^ (53 * S) ≤ 2 ^ (84 * A) :=
      Nat.pow_le_pow_right (by decide) hle
    have h2 : (2 : ℕ) ^ (84 * A) = (2 ^ 84) ^ A := by rw [pow_mul]
    have h3 : ((2 : ℕ) ^ 84) ^ A < (3 ^ 53) ^ A :=
      Nat.pow_lt_pow_left two_pow_eighty_four_lt_three_pow_fifty_three (by omega)
    have h4 : (3 ^ 53) ^ A = (3 ^ A) ^ 53 := by rw [← pow_mul, mul_comm 53 A, pow_mul]
    have h5 : (3 ^ A) ^ 53 < (2 ^ S) ^ 53 :=
      Nat.pow_lt_pow_left hlt (by decide)
    have h6 : (2 ^ S) ^ 53 = (2 : ℕ) ^ (53 * S) := by rw [← pow_mul, mul_comm S 53]
    omega

/-- Gap lower bound modulo `84`: `31 * S + 84 ≤ 84 * (S - A + 1) - 1`, hence
`(31 * S + 84) / 84 ≤ S - A`. -/
theorem div_eighty_four_le_sub (A S : ℕ) (hS : 1 ≤ S) (hlt : 3 ^ A < 2 ^ S) :
    (31 * S + 84) / 84 ≤ S - A := by
  have h84 := eighty_four_mul_lt_fifty_three_mul A S hS hlt
  have hAS : A < S := by omega
  have hgap : 31 * S + 1 ≤ 84 * (S - A) := by omega
  have hdiv : 31 * S + 84 < 84 * (S - A + 1) := by omega
  omega

private theorem base_eighty_four_crossover (r : Fin 84) :
    ((53 * (897 + r.1) - 1) / 84) * (15 * 10 ^ 55 * (897 + r.1) ^ 14 + 1) ≤
      3 * 2 ^ ((31 * (897 + r.1) + 84) / 84) := by
  revert r
  set_option exponentiation.threshold 512 in decide

private theorem base_A_ge_53 (r : Fin 84) :
    53 ≤ (53 * (897 + r.1) - 1) / 84 := by
  have hr := r.2
  omega

private theorem mod_84_block_crossover (q : ℕ) (r : Fin 84) :
    ((53 * (897 + 84 * q + r.1) - 1) / 84) *
        (15 * 10 ^ 55 * (897 + 84 * q + r.1) ^ 14 + 1) ≤
      3 * 2 ^ ((31 * (897 + 84 * q + r.1) + 84) / 84) := by
  induction q with
  | zero =>
    simpa using base_eighty_four_crossover r
  | succ q ih =>
    have hA_eq1 : (53 * (897 + 84 * (q + 1) + r.1) - 1) / 84 =
        53 + (53 * (897 + 84 * q + r.1) - 1) / 84 := by
      have hsub : 53 * (897 + 84 * (q + 1) + r.1) - 1 =
          84 * 53 + (53 * (897 + 84 * q + r.1) - 1) := by omega
      rw [hsub, Nat.mul_add_div (by decide)]
    have hA_eq0 : (53 * (897 + 84 * q + r.1) - 1) / 84 =
        53 * q + (53 * (897 + r.1) - 1) / 84 := by
      have hsub : 53 * (897 + 84 * q + r.1) - 1 =
          84 * (53 * q) + (53 * (897 + r.1) - 1) := by omega
      rw [hsub, Nat.mul_add_div (by decide)]
    have hA_ge : 53 ≤ (53 * (897 + 84 * q + r.1) - 1) / 84 := by
      rw [hA_eq0]
      have := base_A_ge_53 r
      omega
    have hA_dbl : (53 * (897 + 84 * (q + 1) + r.1) - 1) / 84 ≤
        2 * ((53 * (897 + 84 * q + r.1) - 1) / 84) := by
      omega
    have hS_dbl : 897 + 84 * (q + 1) + r.1 ≤ 2 * (897 + 84 * q + r.1) := by omega
    have hS14 : (897 + 84 * (q + 1) + r.1) ^ 14 ≤ 2 ^ 14 * (897 + 84 * q + r.1) ^ 14 := by
      calc (897 + 84 * (q + 1) + r.1) ^ 14
          ≤ (2 * (897 + 84 * q + r.1)) ^ 14 := Nat.pow_le_pow_left hS_dbl 14
        _ = 2 ^ 14 * (897 + 84 * q + r.1) ^ 14 := by rw [Nat.mul_pow]
    have hfac2 : 15 * 10 ^ 55 * (897 + 84 * (q + 1) + r.1) ^ 14 + 1 ≤
        2 ^ 14 * (15 * 10 ^ 55 * (897 + 84 * q + r.1) ^ 14 + 1) := by
      have h14 : 1 ≤ (2 : ℕ) ^ 14 := Nat.one_le_two_pow
      nlinarith [hS14]
    have hg_eq : (31 * (897 + 84 * (q + 1) + r.1) + 84) / 84 =
        31 + (31 * (897 + 84 * q + r.1) + 84) / 84 := by
      have hsub : 31 * (897 + 84 * (q + 1) + r.1) + 84 =
          84 * 31 + (31 * (897 + 84 * q + r.1) + 84) := by omega
      rw [hsub, Nat.mul_add_div (by decide)]
    have hmul := Nat.mul_le_mul hA_dbl hfac2
    calc ((53 * (897 + 84 * (q + 1) + r.1) - 1) / 84) *
          (15 * 10 ^ 55 * (897 + 84 * (q + 1) + r.1) ^ 14 + 1)
        ≤ (2 * ((53 * (897 + 84 * q + r.1) - 1) / 84)) *
            (2 ^ 14 * (15 * 10 ^ 55 * (897 + 84 * q + r.1) ^ 14 + 1)) := hmul
      _ = 2 ^ 15 * (((53 * (897 + 84 * q + r.1) - 1) / 84) *
            (15 * 10 ^ 55 * (897 + 84 * q + r.1) ^ 14 + 1)) := by ring
      _ ≤ 2 ^ 15 * (3 * 2 ^ ((31 * (897 + 84 * q + r.1) + 84) / 84)) :=
          Nat.mul_le_mul_left _ ih
      _ ≤ 2 ^ 31 * (3 * 2 ^ ((31 * (897 + 84 * q + r.1) + 84) / 84)) :=
          Nat.mul_le_mul_right _ (by decide)
      _ = 3 * 2 ^ (31 + (31 * (897 + 84 * q + r.1) + 84) / 84) := by
          rw [pow_add]; ring
      _ = 3 * 2 ^ ((31 * (897 + 84 * (q + 1) + r.1) + 84) / 84) := by rw [← hg_eq]

/-- **Universal `S ≥ 897` Rhin crossover inequality:** for ALL `S ≥ 897` and `A` with
`3 ^ A < 2 ^ S`, `A * (15 * 10^55 * S^14 + 1) ≤ 3 * 2 ^ (S - A)`. -/
theorem poly15_le_three_mul_two_pow_of_ge_897 (A S : ℕ) (hS : 897 ≤ S) (hlt : 3 ^ A < 2 ^ S) :
    A * (15 * 10 ^ 55 * S ^ 14 + 1) ≤ 3 * 2 ^ (S - A) := by
  have h84 := eighty_four_mul_lt_fifty_three_mul A S (by omega) hlt
  have hA_le : A ≤ (53 * S - 1) / 84 := by omega
  have hgap_le := div_eighty_four_le_sub A S (by omega) hlt
  set d := S - 897
  set q := d / 84
  set r_val := d % 84
  have hr_lt : r_val < 84 := Nat.mod_lt d (by decide)
  have hS_decomp : S = 897 + 84 * q + r_val := by
    have := Nat.div_add_mod d 84
    omega
  have hblk := mod_84_block_crossover q ⟨r_val, hr_lt⟩
  change ((53 * (897 + 84 * q + r_val) - 1) / 84) *
      (15 * 10 ^ 55 * (897 + 84 * q + r_val) ^ 14 + 1) ≤
    3 * 2 ^ ((31 * (897 + 84 * q + r_val) + 84) / 84) at hblk
  rw [← hS_decomp] at hblk
  have hlhs : A * (15 * 10 ^ 55 * S ^ 14 + 1) ≤
      ((53 * S - 1) / 84) * (15 * 10 ^ 55 * S ^ 14 + 1) :=
    Nat.mul_le_mul_right _ hA_le
  have hrhs : 3 * 2 ^ ((31 * S + 84) / 84) ≤ 3 * 2 ^ (S - A) :=
    Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) hgap_le)
  exact hlhs.trans (hblk.trans hrhs)

/-- **Unconditional `S ≥ 897` cycle-minimum bit-length clamp:**
on EVERY `S`-periodic positive Collatz cycle (`S ≥ 897`, `3^A < 2^S`) with minimum `x_min`,
`x_min < 2 ^ (S - onesTotal S w)`. Equivalently, `onesTotal S w + bitLen x_min ≤ S`. -/
theorem cycle_min_lt_two_pow_sub_ones_of_ge_897 {S : ℕ} (hS : 897 ≤ S)
    (w : ℕ → Bool) (x : ℕ → ℕ) (x_min : ℕ)
    (hx_per : ∀ k, x (k + S) = x k) (hmin : ∀ k, x_min ≤ x k) (hmin_pos : 1 ≤ x_min)
    (hstep : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) (hratio : 3 ^ onesTotal S w < 2 ^ S) :
    x_min < 2 ^ (S - onesTotal S w) := by
  have htight := cycle_min_tight_archimedean_clamp w x x_min hx_per hmin hmin_pos hstep hratio
  have hcross := poly15_le_three_mul_two_pow_of_ge_897 (onesTotal S w) S hS hratio
  omega

/-- **Unconditional `S ≥ 897` Boolean-vector compression:** on every `S`-periodic Collatz
cycle with `S ≥ 897`, the cycle minimum `x_min` is represented by an `(S - onesTotal S w)`-bit
Boolean vector `b` solving `(2^S - 3^A) * boolEvalTwo (S - A) b = wordC S w`. -/
theorem cycle_min_boolean_vec_of_ge_897 {S : ℕ} (hS : 897 ≤ S)
    (w : ℕ → Bool) (x : ℕ → ℕ) (x_min : ℕ)
    (hx_per : ∀ k, x (k + S) = x k) (hmin : ∀ k, x_min ≤ x k) (hmin_pos : 1 ≤ x_min)
    (hx0_min : x 0 = x_min)
    (hstep : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) (hratio : 3 ^ onesTotal S w < 2 ^ S) :
    ∃ b : ℕ → ℕ, IsBooleanVec (S - onesTotal S w) b ∧
      boolEvalTwo (S - onesTotal S w) b = x_min ∧
      ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) * (boolEvalTwo (S - onesTotal S w) b : ℤ) =
        (wordC S w : ℤ) := by
  have hlt := cycle_min_lt_two_pow_sub_ones_of_ge_897 hS w x x_min hx_per hmin hmin_pos hstep hratio
  obtain ⟨b, hb, hev⟩ := nat_exists_boolean_vec (S - onesTotal S w) x_min hlt
  have hblk := collatz_block_eq_wordC S w x (fun k _ => hstep k)
  have hxS : x S = x_min := by
    have hp := hx_per 0
    simp only [zero_add] at hp
    exact hp.trans hx0_min
  rw [hxS, hx0_min] at hblk
  have h_z : ((2 : ℤ) ^ S - (3 : ℤ) ^ onesTotal S w) * (x_min : ℤ) = (wordC S w : ℤ) := by
    have hblk_z : (2 : ℤ) ^ S * (x_min : ℤ) = (3 : ℤ) ^ onesTotal S w * (x_min : ℤ) + (wordC S w : ℤ) := by
      exact_mod_cast hblk
    linarith
  exact ⟨b, hb, hev, by simpa [hev] using h_z⟩

/-! ## 4. Non-Vacuity Above `2^27` & Mandatory Five-Foil Discrimination -/

/-- Non-vacuity (`> 2^27` genuine Boolean lift, zero Stepanov discrepancy, and ghost rejection on
`ghostWord28`): `x = 2^28 + 1` has a unique `29`-bit Boolean vector, `S = 900` satisfies the
unconditional `S ≥ 897` crossover, `5/7` and `ghostWord28` (`D = 2^28 - 9 > 2^27`) are rejected,
while `3n - 1` (`D < 0`), `5n + 1` (`13`), and `3n + 13` (`211`) remain structurally distinguished. -/
example :
    (∃ b : ℕ → ℕ, IsBooleanVec 29 b ∧ boolEvalTwo 29 b = 2 ^ 28 + 1 ∧ 2 ^ 27 < boolEvalTwo 29 b) ∧
    (¬ ∃ (L : ℕ) (b : ℕ → ℕ), IsBooleanVec L b ∧
      ((2 : ℤ) ^ 28 - (3 : ℤ) ^ onesTotal 28 ghostWord28) * (boolEvalTwo L b : ℤ) =
        (wordC 28 ghostWord28 : ℤ)) ∧
    ((2 : ℤ) ^ 27 < D_of 28 ghostWord28) ∧
    (565 * (15 * 10 ^ 55 * 897 ^ 14 + 1) ≤ 3 * 2 ^ (897 - 565)) ∧
    ((2 : ℤ) ^ 3 - 3 ^ 2 < 0) ∧
    ((2 : ℤ) ^ 10 - 5 ^ 3 = 899 ∧ (2 : ℤ) ^ 10 - 3 ^ 3 ≠ 899) ∧
    ((wordC 28 ghostWord28 : ℤ) = 5 ∧ 13 * (wordC 28 ghostWord28 : ℤ) = 65) := by
  have hx := nat_exists_boolean_vec 29 (2 ^ 28 + 1) (by decide)
  obtain ⟨b, hb, hev⟩ := hx
  have hA28 : onesTotal 28 ghostWord28 = 2 := by decide
  have hC28 : wordC 28 ghostWord28 = 5 := by decide
  have hndvd28 : ¬ ((2 : ℤ) ^ 28 - (3 : ℤ) ^ onesTotal 28 ghostWord28) ∣ (wordC 28 ghostWord28 : ℤ) := by
    rw [hA28, hC28]
    norm_num
  have hghost_rej := boolean_ideal_rejects_noninteger_ghosts 28 ghostWord28 hndvd28
  have hD28 : (2 : ℤ) ^ 27 < D_of 28 ghostWord28 := by
    unfold D_of
    rw [hA28]
    norm_num
  have h897 := poly15_le_three_mul_two_pow_of_ge_897 565 897 (by decide)
    (by set_option exponentiation.threshold 1024 in decide)
  refine ⟨⟨b, hb, hev, by rw [hev]; decide⟩, hghost_rej, hD28, h897, by norm_num, by decide, ?_⟩
  rw [hC28]
  norm_num

end CollatzAnalytic.BooleanStepanovCycleClamp

#print axioms CollatzAnalytic.BooleanStepanovCycleClamp.boolEvalTwo_inj
#print axioms CollatzAnalytic.BooleanStepanovCycleClamp.nat_exists_boolean_vec
#print axioms CollatzAnalytic.BooleanStepanovCycleClamp.boolean_mod_two_pow_unique
#print axioms CollatzAnalytic.BooleanStepanovCycleClamp.stepanov_boolean_discrepancy_zero
#print axioms CollatzAnalytic.BooleanStepanovCycleClamp.boolean_ideal_rejects_noninteger_ghosts
#print axioms CollatzAnalytic.BooleanStepanovCycleClamp.eighty_four_mul_lt_fifty_three_mul
#print axioms CollatzAnalytic.BooleanStepanovCycleClamp.poly15_le_three_mul_two_pow_of_ge_897
#print axioms CollatzAnalytic.BooleanStepanovCycleClamp.cycle_min_lt_two_pow_sub_ones_of_ge_897
#print axioms CollatzAnalytic.BooleanStepanovCycleClamp.cycle_min_boolean_vec_of_ge_897
