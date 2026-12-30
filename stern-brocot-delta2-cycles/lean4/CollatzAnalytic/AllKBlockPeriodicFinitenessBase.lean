/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.GeneralPeriodicBlockCentreBase
import CollatzAnalytic.TwoLogWuPadeKappa9
import CollatzAnalytic.CyclePeriodAscRunFloorBase
import CollatzAnalytic.ZeroZeroFreeMimNoSchlickeweiBase

/-!
# Unconditional `0`-Axiom All-`k`-Block Periodic Cycle Finiteness (`W88-C2`)

Generalises `GeneralPeriodicBlockCentreBase` (`SB #633`, `k = 2`) to arbitrary non-empty lists of
parity blocks `blocks : List (List Bool)` with `∀ P ∈ blocks, 1 ≤ P.length` (including pure-zero
blocks `P = [false]` with `m = 0, D_P = 1, C_P = 0`) and arbitrary `c ≥ 1` (zero axioms, zero
`sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides):

1. `block_denom_odd_and_ne_zero`: `blockDenom P % 2 = 1 ∧ blockDenom P ≠ 0`.
2. `block_iter_2adic_peeling_and_int_8_5_bound`: exact `2`-adic peeling, pure-integer `8/5`
   ascending envelope (`3^5 = 243 < 256 = 2^8`), and descending max bound.
3. `interior_min_rotation_split_bound`: exit bound `x_next ≤ 3^|P| * (x_star + c)` for a suffix
   split `P.drop r`.
4. `all_kBlock_nondegen_pos_cycles_finite_unconditional`: explicit `0`-axiom finiteness `(S_star, X_star)`
   for every `k ≥ 1`, every `c ≥ 1`, and every non-degenerate `k`-block cycle.
-/

namespace CollatzAnalytic.AllKBlockPeriodicFinitenessBase

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.GeneralPeriodicBlockCentreBase
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.CyclePeriodAscRunFloorBase
open CollatzAnalytic.ZeroZeroFreeMimNoSchlickeweiBase

/-! ## 1. Block Parity, `2`-Adic Peeling, and Pure-Integer `8/5` Bound -/

/-- Every non-empty shortcut parity block has odd, non-zero denominator `2^p - 3^m`. -/
theorem block_denom_odd_and_ne_zero {P : List Bool} (hP : 1 ≤ P.length) :
    blockDenom P % 2 = 1 ∧ blockDenom P ≠ 0 := by
  have h2ev : ((2 : ℤ) ^ P.length) % 2 = 0 := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : P.length ≠ 0)
    rw [hn, pow_succ']; omega
  have h3odd : ((3 : ℤ) ^ blockOnes P) % 2 = 1 := by
    induction blockOnes P with
    | zero => norm_num
    | succ n ih => rw [pow_succ']; omega
  have hodd : blockDenom P % 2 = 1 := by unfold blockDenom; omega
  exact ⟨hodd, by omega⟩

private lemma blockOnes_le_length : ∀ P : List Bool, blockOnes P ≤ P.length
  | [] => le_rfl
  | b :: bs => by
      have ih := blockOnes_le_length bs
      unfold blockOnes; simp only [List.length_cons]
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

private lemma blockCarry_le_two_mul_three_pow : ∀ P : List Bool,
    blockCarry P ≤ (2 : ℤ) ^ P.length * (3 : ℤ) ^ blockOnes P
  | [] => by simp [blockCarry, blockOnes]
  | false :: bs => by
      have ih := blockCarry_le_two_mul_three_pow bs
      have h2p : (2 : ℤ) ^ (bs.length + 1) = 2 * (2 : ℤ) ^ bs.length := by rw [pow_succ']
      simp only [blockCarry, Bool.false_eq_true, ↓reduceIte, add_zero, List.length_cons,
        blockOnes, zero_add, h2p]
      linarith
  | true :: bs => by
      have ih := blockCarry_le_two_mul_three_pow bs
      have h2nn : (1 : ℤ) ≤ (2 : ℤ) ^ bs.length := one_le_pow₀ (by norm_num)
      have h3nn : (1 : ℤ) ≤ (3 : ℤ) ^ blockOnes bs := one_le_pow₀ (by norm_num)
      have h2p : (2 : ℤ) ^ (bs.length + 1) = 2 * (2 : ℤ) ^ bs.length := by rw [pow_succ']
      have h3p : (3 : ℤ) ^ (1 + blockOnes bs) = 3 * (3 : ℤ) ^ blockOnes bs := by rw [pow_add, pow_one]
      simp only [blockCarry, ↓reduceIte, List.length_cons, blockOnes, h2p, h3p]
      nlinarith [ih, h2nn, h3nn]

private lemma int_dvd_abs_of_dvd {a b : ℤ} (h : a ∣ b) : a ∣ |b| := by
  rcases abs_cases b with ⟨hb, _⟩ | ⟨hb, _⟩ <;> rw [hb]
  · exact h
  · exact h.neg_right

/-- Exact `2`-adic peeling, pure-integer `(8/5)` ascending envelope (`3^5 = 243 < 256 = 2^8`),
and descending maximum bound for any non-empty block `P` (including pure-zero `P = [false]`). -/
theorem block_iter_2adic_peeling_and_int_8_5_bound
    {c : ℤ} (hc : 1 ≤ c) {P : List Bool} (hP : 1 ≤ P.length) {L : ℕ} (hL : 1 ≤ L)
    {x y : ℤ} (hx : 1 ≤ x)
    (hrec : (2 : ℤ) ^ (P.length * L) * (blockDenom P * y - c * blockCarry P) =
      (3 : ℤ) ^ (blockOnes P * L) * (blockDenom P * x - c * blockCarry P))
    (hnd : blockDenom P * x ≠ c * blockCarry P) :
    ((2 : ℤ) ^ (P.length * L)) ∣ (blockDenom P * x - c * blockCarry P) ∧
    (2 : ℤ) ^ (P.length * L) ≤ |blockDenom P * x - c * blockCarry P| ∧
    (blockDenom P < 0 →
      ((-blockDenom P) * y + c * blockCarry P) ^ (5 : ℕ) <
        ((-blockDenom P) * x + c * blockCarry P) ^ (8 : ℕ)) ∧
    (0 < blockDenom P →
      (y : ℝ) ≤ max (x : ℝ) ((c * blockCarry P : ℝ) / (blockDenom P : ℝ))) := by
  have h3odd : ((3 : ℤ) ^ (blockOnes P * L)) % 2 = 1 := by
    induction (blockOnes P * L) with
    | zero => norm_num
    | succ n ih => rw [pow_succ']; omega
  have hcop : IsCoprime ((2 : ℤ) ^ (P.length * L)) ((3 : ℤ) ^ (blockOnes P * L)) :=
    coprime_pow2_int_odd (P.length * L) h3odd
  have hdvd : ((2 : ℤ) ^ (P.length * L)) ∣ (blockDenom P * x - c * blockCarry P) :=
    hcop.dvd_of_dvd_mul_left ⟨blockDenom P * y - c * blockCarry P, by linarith⟩
  have h2_le_abs : (2 : ℤ) ^ (P.length * L) ≤ |blockDenom P * x - c * blockCarry P| :=
    Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hnd)) (int_dvd_abs_of_dvd hdvd)
  refine ⟨hdvd, h2_le_abs, ?_, ?_⟩
  · intro hDneg
    set E := -blockDenom P
    have hE_pos : 0 < E := by dsimp [E]; omega
    have hC_nn : 0 ≤ blockCarry P := blockCarry_nonneg P
    have hEx_pos : 0 < E * x + c * blockCarry P := by nlinarith
    have hEx_eq : E * x + c * blockCarry P = -(blockDenom P * x - c * blockCarry P) := by
      dsimp [E]; ring
    have hEy_eq : E * y + c * blockCarry P = -(blockDenom P * y - c * blockCarry P) := by
      dsimp [E]; ring
    have h2_le_Ex : (2 : ℤ) ^ (P.length * L) ≤ E * x + c * blockCarry P := by
      have habs : |blockDenom P * x - c * blockCarry P| = E * x + c * blockCarry P := by
        rw [abs_of_neg (by linarith)]; exact hEx_eq.symm
      rwa [habs] at h2_le_abs
    have hrecE : (2 : ℤ) ^ (P.length * L) * (E * y + c * blockCarry P) =
        (3 : ℤ) ^ (blockOnes P * L) * (E * x + c * blockCarry P) := by
      rw [hEy_eq, hEx_eq]; linarith
    have hm_le_p : blockOnes P * L ≤ P.length * L := Nat.mul_le_mul_right L (blockOnes_le_length P)
    have h3_le : (3 : ℤ) ^ (5 * (blockOnes P * L)) ≤ (3 : ℤ) ^ (5 * (P.length * L)) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 5 hm_le_p)
    have h243_lt : ((3 : ℤ) ^ (5 : ℕ)) ^ (P.length * L) < ((2 : ℤ) ^ (8 : ℕ)) ^ (P.length * L) :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) (Nat.mul_pos hP hL).ne'
    have h243_eq : ((3 : ℤ) ^ (5 : ℕ)) ^ (P.length * L) = (3 : ℤ) ^ (5 * (P.length * L)) := by
      rw [← pow_mul]
    have h256_eq : ((2 : ℤ) ^ (8 : ℕ)) ^ (P.length * L) = (2 : ℤ) ^ (8 * (P.length * L)) := by
      rw [← pow_mul]
    rw [h243_eq, h256_eq] at h243_lt
    have h5 : (2 : ℤ) ^ (5 * (P.length * L)) * (E * y + c * blockCarry P) ^ (5 : ℕ) =
        (3 : ℤ) ^ (5 * (blockOnes P * L)) * (E * x + c * blockCarry P) ^ (5 : ℕ) := by
      have hp := congrArg (fun z : ℤ => z ^ (5 : ℕ)) hrecE
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul,
          show P.length * L * 5 = 5 * (P.length * L) by ring,
          show blockOnes P * L * 5 = 5 * (blockOnes P * L) by ring] at hp
      exact hp
    have hEx5_pos : 0 < (E * x + c * blockCarry P) ^ (5 : ℕ) := pow_pos hEx_pos 5
    have hsplit : (2 : ℤ) ^ (8 * (P.length * L)) =
        (2 : ℤ) ^ (5 * (P.length * L)) * ((2 : ℤ) ^ (P.length * L)) ^ (3 : ℕ) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have hpow3 : ((2 : ℤ) ^ (P.length * L)) ^ (3 : ℕ) ≤ (E * x + c * blockCarry P) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (by positivity) h2_le_Ex 3
    have hlt5 : (2 : ℤ) ^ (5 * (P.length * L)) * (E * y + c * blockCarry P) ^ (5 : ℕ) <
        (2 : ℤ) ^ (5 * (P.length * L)) * (E * x + c * blockCarry P) ^ (8 : ℕ) :=
      calc (2 : ℤ) ^ (5 * (P.length * L)) * (E * y + c * blockCarry P) ^ (5 : ℕ)
          = (3 : ℤ) ^ (5 * (blockOnes P * L)) * (E * x + c * blockCarry P) ^ (5 : ℕ) := h5
        _ ≤ (3 : ℤ) ^ (5 * (P.length * L)) * (E * x + c * blockCarry P) ^ (5 : ℕ) :=
            mul_le_mul_of_nonneg_right h3_le hEx5_pos.le
        _ < (2 : ℤ) ^ (8 * (P.length * L)) * (E * x + c * blockCarry P) ^ (5 : ℕ) :=
            mul_lt_mul_of_pos_right h243_lt hEx5_pos
        _ = (2 : ℤ) ^ (5 * (P.length * L)) *
              (((2 : ℤ) ^ (P.length * L)) ^ (3 : ℕ) * (E * x + c * blockCarry P) ^ (5 : ℕ)) := by
            rw [hsplit]; ring
        _ ≤ (2 : ℤ) ^ (5 * (P.length * L)) *
              ((E * x + c * blockCarry P) ^ (3 : ℕ) * (E * x + c * blockCarry P) ^ (5 : ℕ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow3 hEx5_pos.le) (by positivity)
        _ = (2 : ℤ) ^ (5 * (P.length * L)) * (E * x + c * blockCarry P) ^ (8 : ℕ) := by
            rw [← pow_add]
    exact lt_of_mul_lt_mul_left hlt5 (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ (5 * (P.length * L)))
  · intro hDpos
    have hD_posR : (0 : ℝ) < (blockDenom P : ℝ) := by exact_mod_cast hDpos
    have h3_le_2 : (3 : ℤ) ^ (blockOnes P * L) ≤ (2 : ℤ) ^ (P.length * L) := by
      rw [pow_mul, pow_mul]
      have h1 : (3 : ℤ) ^ blockOnes P < (2 : ℤ) ^ P.length := by unfold blockDenom at hDpos; linarith
      exact pow_le_pow_left₀ (by positivity) h1.le L
    by_cases hsign : blockDenom P * x ≤ c * blockCarry P
    · have hy_le : blockDenom P * y ≤ c * blockCarry P := by
        have hnonpos : (2 : ℤ) ^ (P.length * L) * (blockDenom P * y - c * blockCarry P) ≤ 0 := by
          rw [hrec]
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
        have := nonpos_of_mul_nonpos_right hnonpos (by positivity : (0 : ℤ) < (2 : ℤ) ^ (P.length * L))
        linarith
      have hdiv : (y : ℝ) ≤ (c * blockCarry P : ℝ) / (blockDenom P : ℝ) :=
        (le_div_iff₀ hD_posR).mpr (by exact_mod_cast (by linarith : y * blockDenom P ≤ c * blockCarry P))
      exact hdiv.trans (le_max_right _ _)
    · push Not at hsign
      have hy_le_x : blockDenom P * y - c * blockCarry P ≤ blockDenom P * x - c * blockCarry P :=
        le_of_mul_le_mul_left
          (by rw [hrec]; exact mul_le_mul_of_nonneg_right h3_le_2 (by linarith))
          (by positivity : (0 : ℤ) < (2 : ℤ) ^ (P.length * L))
      have hyx : (y : ℝ) ≤ (x : ℝ) := by
        exact_mod_cast le_of_mul_le_mul_left (by linarith : blockDenom P * y ≤ blockDenom P * x) hDpos
      exact hyx.trans (le_max_left _ _)

/-- Exit bound when rotating a cycle at an interior global minimum inside block `P` at offset `r`. -/
theorem interior_min_rotation_split_bound
    {c : ℤ} (hc : 1 ≤ c) (P : List Bool) (r : ℕ) (hr : r < P.length)
    (x_star x_next : ℤ) (hx : 1 ≤ x_star)
    (hstep : (2 : ℤ) ^ (P.length - r) * x_next =
      (3 : ℤ) ^ (blockOnes (P.drop r)) * x_star + c * blockCarry (P.drop r)) :
    x_next ≤ (3 : ℤ) ^ P.length * (x_star + c) := by
  set Q := P.drop r
  have hQlen : Q.length = P.length - r := List.length_drop
  have hm_le : blockOnes Q ≤ P.length := (blockOnes_le_length Q).trans (by rw [hQlen]; omega)
  have hcarry := blockCarry_le_two_mul_three_pow Q
  rw [hQlen] at hcarry
  have h2_ge1 : (1 : ℤ) ≤ (2 : ℤ) ^ (P.length - r) := one_le_pow₀ (by norm_num)
  have h3_le : (3 : ℤ) ^ blockOnes Q ≤ (3 : ℤ) ^ P.length := pow_le_pow_right₀ (by norm_num) hm_le
  have hmul : (2 : ℤ) ^ (P.length - r) * x_next ≤
      (2 : ℤ) ^ (P.length - r) * ((3 : ℤ) ^ P.length * (x_star + c)) := by
    have h1 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ blockOnes Q) h2_ge1) (by omega : 0 ≤ x_star)
    calc (2 : ℤ) ^ (P.length - r) * x_next
        = (3 : ℤ) ^ blockOnes Q * x_star + c * blockCarry Q := hstep
      _ ≤ (2 : ℤ) ^ (P.length - r) * (3 : ℤ) ^ blockOnes Q * x_star +
            c * ((2 : ℤ) ^ (P.length - r) * (3 : ℤ) ^ blockOnes Q) :=
          add_le_add h1 (mul_le_mul_of_nonneg_left hcarry (by omega))
      _ = (2 : ℤ) ^ (P.length - r) * ((3 : ℤ) ^ blockOnes Q * (x_star + c)) := by ring
      _ ≤ (2 : ℤ) ^ (P.length - r) * ((3 : ℤ) ^ P.length * (x_star + c)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3_le (by omega)) (by positivity)
  exact le_of_mul_le_mul_left hmul (by positivity : (0 : ℤ) < (2 : ℤ) ^ (P.length - r))

/-! ## 2. Carry Repetition & Opaque-Parameter Step Helper -/

/-- Accumulated carry of repeating block `P` exactly `L` times. -/
def carryRep (P : List Bool) : ℕ → ℤ
  | 0 => 0
  | L + 1 => (2 : ℤ) ^ P.length * carryRep P L + (3 : ℤ) ^ (blockOnes P * L) * blockCarry P

private lemma carryRep_nonneg (P : List Bool) : ∀ L : ℕ, 0 ≤ carryRep P L
  | 0 => le_rfl
  | L + 1 => by
      have ih := carryRep_nonneg P L
      have hc := blockCarry_nonneg P
      unfold carryRep; positivity

private lemma carryRep_denom_eq (P : List Bool) : ∀ L : ℕ,
    blockDenom P * carryRep P L =
      blockCarry P * ((2 : ℤ) ^ (P.length * L) - (3 : ℤ) ^ (blockOnes P * L))
  | 0 => by simp [carryRep]
  | L + 1 => by
      have ih := carryRep_denom_eq P L
      have h1 : blockDenom P * ((2 : ℤ) ^ P.length * carryRep P L) =
          (2 : ℤ) ^ P.length * (blockDenom P * carryRep P L) := by ring
      unfold carryRep
      rw [mul_add, h1, ih,
          show P.length * (L + 1) = P.length * L + P.length by ring, pow_add,
          show blockOnes P * (L + 1) = blockOnes P * L + blockOnes P by ring, pow_add]
      unfold blockDenom; ring

private lemma carryRep_affine_of_centre {c : ℤ} {P : List Bool} (hP : 1 ≤ P.length) {L : ℕ}
    {x y : ℤ}
    (hrec : (2 : ℤ) ^ (P.length * L) * (blockDenom P * y - c * blockCarry P) =
      (3 : ℤ) ^ (blockOnes P * L) * (blockDenom P * x - c * blockCarry P)) :
    (2 : ℤ) ^ (P.length * L) * y = (3 : ℤ) ^ (blockOnes P * L) * x + c * carryRep P L := by
  apply mul_left_cancel₀ (block_denom_odd_and_ne_zero hP).2
  have hcd := carryRep_denom_eq P L
  rw [mul_add, mul_left_comm (blockDenom P) c, hcd]
  linarith [hrec]

private lemma carryRep_upper_mixed (P : List Bool) : ∀ L : ℕ,
    carryRep P L ≤ (L : ℤ) * blockCarry P *
      max ((2 : ℤ) ^ (P.length * L)) ((3 : ℤ) ^ (blockOnes P * L))
  | 0 => by simp [carryRep]
  | L + 1 => by
      have ih := carryRep_upper_mixed P L
      have hC_nn : 0 ≤ blockCarry P := blockCarry_nonneg P
      have hpL : (2 : ℤ) ^ (P.length * (L + 1)) = (2 : ℤ) ^ P.length * (2 : ℤ) ^ (P.length * L) := by
        rw [show P.length * (L + 1) = P.length + P.length * L by ring, pow_add]
      have hmL : (3 : ℤ) ^ (blockOnes P * (L + 1)) = (3 : ℤ) ^ blockOnes P * (3 : ℤ) ^ (blockOnes P * L) := by
        rw [show blockOnes P * (L + 1) = blockOnes P + blockOnes P * L by ring, pow_add]
      set M_next := max ((2 : ℤ) ^ (P.length * (L + 1))) ((3 : ℤ) ^ (blockOnes P * (L + 1)))
      have hprev : (2 : ℤ) ^ P.length * max ((2 : ℤ) ^ (P.length * L)) ((3 : ℤ) ^ (blockOnes P * L)) ≤ M_next := by
        by_cases hcmp : (2 : ℤ) ^ P.length ≤ (3 : ℤ) ^ blockOnes P
        · have hmaxL : max ((2 : ℤ) ^ (P.length * L)) ((3 : ℤ) ^ (blockOnes P * L)) = (3 : ℤ) ^ (blockOnes P * L) :=
            max_eq_right (by rw [pow_mul, pow_mul]; exact pow_le_pow_left₀ (by positivity) hcmp L)
          rw [hmaxL]
          exact (mul_le_mul_of_nonneg_right hcmp (by positivity)).trans (hmL ▸ le_max_right _ _)
        · push Not at hcmp
          have hmaxL : max ((2 : ℤ) ^ (P.length * L)) ((3 : ℤ) ^ (blockOnes P * L)) = (2 : ℤ) ^ (P.length * L) :=
            max_eq_left (by rw [pow_mul, pow_mul]; exact pow_le_pow_left₀ (by positivity) hcmp.le L)
          rw [hmaxL, ← hpL]; exact le_max_left _ _
      have hterm2 : (3 : ℤ) ^ (blockOnes P * L) ≤ M_next := by
        have h3_ge1 : (1 : ℤ) ≤ (3 : ℤ) ^ blockOnes P := one_le_pow₀ (by norm_num)
        exact (le_mul_of_one_le_left (by positivity) h3_ge1).trans (hmL ▸ le_max_right _ _)
      unfold carryRep; push_cast
      have h1 := mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ P.length)
      have h2 := mul_le_mul_of_nonneg_left hprev (mul_nonneg (Nat.cast_nonneg L) hC_nn)
      have h3 := mul_le_mul_of_nonneg_left hterm2 hC_nn
      calc (2 : ℤ) ^ P.length * carryRep P L + (3 : ℤ) ^ (blockOnes P * L) * blockCarry P
          ≤ (L : ℤ) * blockCarry P * ((2 : ℤ) ^ P.length * max ((2 : ℤ) ^ (P.length * L)) ((3 : ℤ) ^ (blockOnes P * L))) +
              blockCarry P * (3 : ℤ) ^ (blockOnes P * L) := by linarith
        _ ≤ (L : ℤ) * blockCarry P * M_next + blockCarry P * M_next := add_le_add h2 h3
        _ = ((L : ℤ) + 1) * blockCarry P * M_next := by ring

/-- Opaque-parameter single-block log-growth step (prevents `whnf` unfolding). -/
private lemma block_step_log_growth_aux
    {c : ℤ} (hc : 1 ≤ c) {P : List Bool} (hP : 1 ≤ P.length) {L : ℕ} (hL : 1 ≤ L)
    {x y B_blk : ℤ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hB_ge1 : 1 ≤ B_blk)
    (hB_P : |blockDenom P| + c * blockCarry P ≤ B_blk)
    (hrec : (2 : ℤ) ^ (P.length * L) * (blockDenom P * y - c * blockCarry P) =
      (3 : ℤ) ^ (blockOnes P * L) * (blockDenom P * x - c * blockCarry P))
    (hnd : blockDenom P * x ≠ c * blockCarry P) :
    let κ : ℝ := 2 * Real.log ((B_blk : ℝ) + 2) / Real.log 2
    Real.log ((y : ℝ) + 1) / Real.log 2 ≤ 2 * (Real.log ((x : ℝ) + 1) / Real.log 2) + κ ∧
    ((P.length * L : ℕ) : ℝ) ≤ Real.log ((x : ℝ) + 1) / Real.log 2 + κ := by
  intro κ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpeel := block_iter_2adic_peeling_and_int_8_5_bound hc hP hL hx hrec hnd
  have hx1_pos : (0 : ℝ) < (x : ℝ) + 1 := by exact_mod_cast (by omega : 0 < x + 1)
  have hy1_pos : (0 : ℝ) < (y : ℝ) + 1 := by exact_mod_cast (by omega : 0 < y + 1)
  have hB_pos : (0 : ℝ) < (B_blk : ℝ) := by exact_mod_cast (by omega : 0 < B_blk)
  have hB2_pos : (0 : ℝ) < (B_blk : ℝ) + 2 := by linarith
  have hlogB2_nn : 0 ≤ Real.log ((B_blk : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hdx_le : |blockDenom P * x - c * blockCarry P| ≤ B_blk * (x + 1) := by
    have htri := abs_add_le (blockDenom P * x) (-(c * blockCarry P))
    have hcC_nn : 0 ≤ c * blockCarry P := mul_nonneg (by omega) (blockCarry_nonneg P)
    rw [← sub_eq_add_neg, abs_neg, abs_mul, abs_of_pos (by omega : 0 < x), abs_of_nonneg hcC_nn] at htri
    nlinarith [htri, hB_P, hcC_nn, abs_nonneg (blockDenom P)]
  have hlen_bd : ((P.length * L : ℕ) : ℝ) ≤ Real.log ((x : ℝ) + 1) / Real.log 2 + κ := by
    have h2_le : (2 : ℝ) ^ (P.length * L) ≤ (B_blk : ℝ) * ((x : ℝ) + 1) := by
      exact_mod_cast hpeel.2.1.trans hdx_le
    have hl := Real.log_le_log (by positivity) h2_le
    rw [Real.log_pow, Real.log_mul hB_pos.ne' hx1_pos.ne'] at hl
    have hdiv := div_le_div_of_nonneg_right hl hlog2.le
    rw [mul_div_cancel_right₀ _ hlog2.ne', add_div] at hdiv
    have hlogB_le : Real.log (B_blk : ℝ) / Real.log 2 ≤ κ := by
      dsimp [κ]
      have h1 := Real.log_le_log hB_pos (by linarith : (B_blk : ℝ) ≤ (B_blk : ℝ) + 2)
      exact div_le_div_of_nonneg_right (by linarith) hlog2.le
    linarith
  refine ⟨?_, hlen_bd⟩
  rcases lt_or_gt_of_ne (block_denom_odd_and_ne_zero hP).2 with hDneg | hDpos
  · have h85 := hpeel.2.2.1 hDneg
    set E := -blockDenom P
    have hE_ge1 : 1 ≤ E := by dsimp [E]; omega
    have hC_nn : 0 ≤ blockCarry P := blockCarry_nonneg P
    have hcC_nn : 0 ≤ c * blockCarry P := mul_nonneg (by omega) hC_nn
    have hEy_ge : y ≤ E * y + c * blockCarry P := by nlinarith [hE_ge1, hy, hcC_nn]
    have hEx_le : E * x + c * blockCarry P ≤ B_blk * (x + 1) := by
      have hEa : E = |blockDenom P| := by dsimp [E]; rw [abs_of_neg hDneg]
      rw [hEa]; nlinarith [hB_P, hx, abs_nonneg (blockDenom P), hcC_nn]
    have hEx_nn : 0 ≤ E * x + c * blockCarry P := add_nonneg (mul_nonneg (by omega) (by omega)) hcC_nn
    have h5_le : y ^ (5 : ℕ) ≤ ((B_blk * (x + 1)) ^ (2 : ℕ)) ^ (5 : ℕ) :=
      (pow_le_pow_left₀ (by omega) hEy_ge 5).trans
        (h85.le.trans ((pow_le_pow_left₀ hEx_nn hEx_le 8).trans
          (by rw [← pow_mul]; exact pow_le_pow_right₀ (by nlinarith) (by norm_num))))
    have hle_sq : y ≤ (B_blk * (x + 1)) ^ (2 : ℕ) :=
      le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by positivity) h5_le
    have hy_le_sq : y + 1 ≤ ((B_blk + 2) * (x + 1)) ^ (2 : ℕ) := by nlinarith [hle_sq, hB_ge1, hx]
    have hl := Real.log_le_log hy1_pos
      (by exact_mod_cast hy_le_sq : (y : ℝ) + 1 ≤ (((B_blk : ℝ) + 2) * ((x : ℝ) + 1)) ^ (2 : ℕ))
    rw [Real.log_pow, Real.log_mul hB2_pos.ne' hx1_pos.ne'] at hl
    have hdiv := div_le_div_of_nonneg_right hl hlog2.le
    rw [show ((2 : ℕ) : ℝ) * (Real.log ((B_blk : ℝ) + 2) + Real.log ((x : ℝ) + 1)) / Real.log 2 =
        2 * (Real.log ((x : ℝ) + 1) / Real.log 2) + 2 * Real.log ((B_blk : ℝ) + 2) / Real.log 2 by
      push_cast; ring] at hdiv
    dsimp [κ]; exact hdiv
  · have hdesc := hpeel.2.2.2 hDpos
    have hfrac : (c * blockCarry P : ℝ) / (blockDenom P : ℝ) ≤ (B_blk : ℝ) :=
      (div_le_self (by exact_mod_cast mul_nonneg (by omega) (blockCarry_nonneg P))
        (by exact_mod_cast (by omega : 1 ≤ blockDenom P))).trans
        (by exact_mod_cast (by linarith [abs_nonneg (blockDenom P)] : c * blockCarry P ≤ B_blk))
    have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hBR : (1 : ℝ) ≤ (B_blk : ℝ) := by exact_mod_cast hB_ge1
    have hy_le : (y : ℝ) + 1 ≤ ((B_blk : ℝ) + 2) * ((x : ℝ) + 1) := by
      have hm : max (x : ℝ) ((c * blockCarry P : ℝ) / (blockDenom P : ℝ)) ≤
          max (x : ℝ) (B_blk : ℝ) := max_le_max_left _ hfrac
      have hmax_le : max (x : ℝ) (B_blk : ℝ) + 1 ≤ ((B_blk : ℝ) + 2) * ((x : ℝ) + 1) := by
        rcases le_total (x : ℝ) (B_blk : ℝ) with h | h
        · rw [max_eq_right h]; nlinarith [hxR, hBR]
        · rw [max_eq_left h]; nlinarith [hxR, hBR]
      linarith
    have hl := Real.log_le_log hy1_pos hy_le
    rw [Real.log_mul hB2_pos.ne' hx1_pos.ne'] at hl
    have hdiv := div_le_div_of_nonneg_right hl hlog2.le
    rw [add_div] at hdiv
    have hu_nn : 0 ≤ Real.log ((x : ℝ) + 1) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x + 1))) hlog2.le
    have hκ_ge : Real.log ((B_blk : ℝ) + 2) / Real.log 2 ≤ κ := by
      dsimp [κ]; exact div_le_div_of_nonneg_right (by linarith) hlog2.le
    linarith

/-! ## 3. Universal `0`-Axiom `k`-Block Effective Finiteness (`W88-C2`) -/

/-- **Unconditional `0`-Axiom All-`k`-Block Effective Finiteness (`W88-C2`).**
Covers every non-empty block list `blocks` with `P.length ≥ 1` (including pure-zero blocks
`P = [false]`), every `c ≥ 1`, and every non-degenerate cycle (without requiring `x 0 = x_min`). -/
theorem all_kBlock_nondegen_pos_cycles_finite_unconditional
    (c : ℤ) (hc : 1 ≤ c) (blocks : List (List Bool)) (hne : blocks ≠ [])
    (hpos : ∀ P ∈ blocks, 1 ≤ P.length) :
    ∃ (S_star X_star : ℕ),
      ∀ (L : Fin blocks.length → ℕ) (x : Fin (blocks.length + 1) → ℤ),
        (∀ j, 1 ≤ L j) → (∀ j, 1 ≤ x j) →
        x ⟨blocks.length, Nat.lt_succ_self _⟩ = x ⟨0, Nat.pos_of_ne_zero (by simpa using hne)⟩ →
        (∀ j : Fin blocks.length,
          let P := blocks.get j
          (2 : ℤ) ^ (P.length * L j) * (blockDenom P * x ⟨j.1 + 1, by omega⟩ - c * blockCarry P) =
            (3 : ℤ) ^ (blockOnes P * L j) * (blockDenom P * x ⟨j.1, by omega⟩ - c * blockCarry P)) →
        (∀ j : Fin blocks.length,
          let P := blocks.get j
          blockDenom P * x ⟨j.1, by omega⟩ ≠ c * blockCarry P) →
        (∑ j : Fin blocks.length, (blocks.get j).length * L j) ≤ S_star ∧
        (∀ j, x j ≤ (X_star : ℤ)) := by
  obtain ⟨C₉, _, hC9_pos, hmeas⟩ := linear_form_two_log_kappa9_unconditional
  set k := blocks.length
  have hk_pos : 0 < k := List.length_pos_of_ne_nil hne
  set K_max : ℤ := max 1 (∑ j : Fin k, blockCarry (blocks.get j))
  set B_blk : ℤ := max 1 (∑ j : Fin k, (|blockDenom (blocks.get j)| + c * blockCarry (blocks.get j)))
  have hK_ge1 : 1 ≤ K_max := le_max_left _ _
  have hB_ge1 : 1 ≤ B_blk := le_max_left _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C_wu_b : ℝ := (c : ℝ) * (K_max : ℝ) * max 2 (2 * C₉)
  have hCwu_pos : 0 < C_wu_b := by dsimp [C_wu_b]; positivity
  set κ : ℝ := 2 * Real.log ((B_blk : ℝ) + 2) / Real.log 2
  have hκ_pos : 0 < κ :=
    div_pos (mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast (by omega : 1 < B_blk + 2)))) hlog2
  set M_fac : ℝ := (k : ℝ) * ((2 : ℝ) ^ k + 1)
  have hM_pos : 0 < M_fac := by dsimp [M_fac]; positivity
  set A_c : ℝ := M_fac * (Real.log (C_wu_b + 1) / Real.log 2 + κ)
  set B_c : ℝ := max 1 (10 * M_fac / Real.log 2)
  have hAc_nn : 0 ≤ A_c :=
    mul_nonneg hM_pos.le (add_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hlog2.le) hκ_pos.le)
  have hBc_ge1 : 1 ≤ B_c := le_max_left _ _
  set S_star : ℕ := Nat.ceil (2 * A_c + 1 + 2 * B_c * Real.log (2 * B_c))
  set U_star : ℝ := (2 : ℝ) ^ k * (Real.log (C_wu_b * ((S_star + 1 : ℕ) : ℝ) ^ (10 : ℕ) + 1) / Real.log 2 + κ)
  set X_star : ℕ := Nat.ceil (Real.exp (U_star * Real.log 2))
  refine ⟨S_star, X_star, fun L x hL hx hcyc hrec hnd => ?_⟩
  have hne_fin : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hj0_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin k))
    (fun j => x ⟨j.1, by omega⟩) hne_fin
  let idx : ℕ → Fin k := fun t => ⟨(j₀.1 + t) % k, Nat.mod_lt _ hk_pos⟩
  let P_r : ℕ → List Bool := fun t => blocks.get (idx t)
  let L_r : ℕ → ℕ := fun t => L (idx t)
  let x_r : ℕ → ℤ := fun t => x ⟨(j₀.1 + t) % k, Nat.lt_trans (Nat.mod_lt _ hk_pos) (Nat.lt_succ_self k)⟩
  have hxr_cyc : x_r k = x_r 0 := by
    dsimp [x_r]; exact congrArg x (Fin.ext (Nat.add_mod_right j₀.1 k))
  have hxr_min : ∀ t, x_r 0 ≤ x_r t := fun t => by
    have h := hj0_min (idx t) (Finset.mem_univ _)
    have heq : x_r 0 = x ⟨j₀.1, by omega⟩ :=
      congrArg x (Fin.ext (by change (j₀.1 + 0) % k = j₀.1; rw [Nat.add_zero, Nat.mod_eq_of_lt j₀.2]))
    rw [heq]; exact h
  have hxr_pos : ∀ t, 1 ≤ x_r t := fun t => hx _
  have hxr_rec : ∀ t,
      (2 : ℤ) ^ ((P_r t).length * L_r t) * (blockDenom (P_r t) * x_r (t + 1) - c * blockCarry (P_r t)) =
      (3 : ℤ) ^ (blockOnes (P_r t) * L_r t) * (blockDenom (P_r t) * x_r t - c * blockCarry (P_r t)) := by
    intro t
    have hstep := hrec (idx t)
    have hidx_eq : x ⟨(idx t).1 + 1, by omega⟩ = x_r (t + 1) := by
      dsimp [x_r, idx]
      set m : ℕ := (j₀.1 + t) % k
      have hm_lt : m < k := Nat.mod_lt _ hk_pos
      have hm1 : (j₀.1 + (t + 1)) % k = (m + 1) % k := by
        rw [show j₀.1 + (t + 1) = (j₀.1 + t) + 1 by omega, Nat.add_mod (j₀.1 + t) 1 k,
            Nat.add_mod m 1 k, show m % k = m from Nat.mod_eq_of_lt hm_lt]
      by_cases hw : m + 1 = k
      · have hm0 : (j₀.1 + (t + 1)) % k = 0 := by rw [hm1, hw, Nat.mod_self]
        have hL' : (⟨m + 1, by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hw
        have hR' : (⟨(j₀.1 + (t + 1)) % k, by omega⟩ : Fin (k + 1)) = ⟨0, Nat.succ_pos k⟩ := Fin.ext hm0
        rw [hL', hR']; exact hcyc
      · have hlt : m + 1 < k := by omega
        have hm' : (j₀.1 + (t + 1)) % k = m + 1 := by rw [hm1, Nat.mod_eq_of_lt hlt]
        exact congrArg x (Fin.ext hm'.symm)
    rw [hidx_eq] at hstep; exact hstep
  have hxr_aff : ∀ t,
      (2 : ℤ) ^ ((P_r t).length * L_r t) * x_r (t + 1) =
        (3 : ℤ) ^ (blockOnes (P_r t) * L_r t) * x_r t + c * carryRep (P_r t) (L_r t) :=
    fun t => carryRep_affine_of_centre (hpos _ (List.get_mem _ _)) (hxr_rec t)
  let Sc : ℕ → ℕ := fun m => ∑ t ∈ Finset.range m, (P_r t).length * L_r t
  let Ac : ℕ → ℕ := fun m => ∑ t ∈ Finset.range m, blockOnes (P_r t) * L_r t
  set S := Sc k; set A := Ac k
  have hS_eq : S = ∑ j : Fin k, (blocks.get j).length * L j := by
    dsimp [S, Sc, P_r, L_r]
    rw [← Fin.sum_univ_eq_sum_range]
    have hinj : Function.Injective (fun t : Fin k => idx t.1) := fun a b hab => by
      have h := congrArg Fin.val hab; dsimp [idx] at h
      have h1 : (a.1 + k) % k = a.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
      have h2 : (b.1 + k) % k = b.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt b.2]
      have h3 : (j₀.1 + a.1) % k = (j₀.1 + b.1) % k := h
      have h4 : (k - j₀.1 + (j₀.1 + a.1)) % k = (k - j₀.1 + (j₀.1 + b.1)) % k := by
        rw [Nat.add_mod, h3, ← Nat.add_mod]
      rw [show k - j₀.1 + (j₀.1 + a.1) = a.1 + k by omega,
          show k - j₀.1 + (j₀.1 + b.1) = b.1 + k by omega, h1, h2] at h4
      exact Fin.ext h4
    exact Fintype.sum_equiv (Equiv.ofBijective _ ⟨hinj, Finite.surjective_of_injective hinj⟩) _ _ (fun _ => rfl)
  -- Suffix telescoping for Wu κ = 9 bound on x_r 0
  have htel_suf : ∀ m ≤ k,
      (2 : ℤ) ^ (S - Sc m) * x_r k =
        (3 : ℤ) ^ (A - Ac m) * x_r m +
          c * ∑ t ∈ Finset.Ico m k,
            (3 : ℤ) ^ (A - Ac (t + 1)) * (2 : ℤ) ^ (Sc t - Sc m) * carryRep (P_r t) (L_r t) := by
    have hdown : ∀ r ≤ k,
        (2 : ℤ) ^ (S - Sc (k - r)) * x_r k =
          (3 : ℤ) ^ (A - Ac (k - r)) * x_r (k - r) +
            c * ∑ t ∈ Finset.Ico (k - r) k,
              (3 : ℤ) ^ (A - Ac (t + 1)) * (2 : ℤ) ^ (Sc t - Sc (k - r)) * carryRep (P_r t) (L_r t) := by
      intro r; induction r with
      | zero => intro _; simp [S, A]
      | succ r ih =>
          intro hr
          set m := k - (r + 1)
          have hm1 : m + 1 = k - r := by dsimp [m]; omega
          have hmlt : m < k := by dsimp [m]; omega
          have hih := ih (by omega); rw [← hm1] at hih
          have hs1 : Sc (m + 1) = Sc m + (P_r m).length * L_r m := Finset.sum_range_succ _ m
          have ha1 : Ac (m + 1) = Ac m + blockOnes (P_r m) * L_r m := Finset.sum_range_succ _ m
          have hs2 : Sc (m + 1) ≤ S := Finset.sum_le_sum_of_subset (Finset.range_mono hmlt)
          have ha2 : Ac (m + 1) ≤ A := Finset.sum_le_sum_of_subset (Finset.range_mono hmlt)
          have hmul := congrArg ((2 : ℤ) ^ ((P_r m).length * L_r m) * ·) hih
          rw [← mul_assoc, ← pow_add, show (P_r m).length * L_r m + (S - Sc (m + 1)) = S - Sc m by omega] at hmul
          rw [Finset.sum_eq_sum_Ico_succ_bot hmlt, Nat.sub_self, pow_zero, mul_one, hmul, mul_add]
          rw [show (2 : ℤ) ^ ((P_r m).length * L_r m) * ((3 : ℤ) ^ (A - Ac (m + 1)) * x_r (m + 1)) =
              (3 : ℤ) ^ (A - Ac (m + 1)) * ((2 : ℤ) ^ ((P_r m).length * L_r m) * x_r (m + 1)) by ring,
            hxr_aff m, mul_add, ← mul_assoc, ← pow_add,
            show A - Ac (m + 1) + blockOnes (P_r m) * L_r m = A - Ac m by omega, add_assoc]
          congr 1
          rw [mul_add, show (2 : ℤ) ^ ((P_r m).length * L_r m) *
              (c * ∑ t ∈ Finset.Ico (m + 1) k,
                (3 : ℤ) ^ (A - Ac (t + 1)) * (2 : ℤ) ^ (Sc t - Sc (m + 1)) * carryRep (P_r t) (L_r t)) =
              c * ∑ t ∈ Finset.Ico (m + 1) k,
                (3 : ℤ) ^ (A - Ac (t + 1)) * ((2 : ℤ) ^ ((P_r m).length * L_r m) * (2 : ℤ) ^ (Sc t - Sc (m + 1))) *
                  carryRep (P_r t) (L_r t) by
            rw [mul_left_comm, Finset.mul_sum]; congr 1
            exact Finset.sum_congr rfl fun t _ => by ring]
          have hsum_eq : ∑ t ∈ Finset.Ico (m + 1) k,
              (3 : ℤ) ^ (A - Ac (t + 1)) * ((2 : ℤ) ^ ((P_r m).length * L_r m) * (2 : ℤ) ^ (Sc t - Sc (m + 1))) *
                carryRep (P_r t) (L_r t) =
              ∑ t ∈ Finset.Ico (m + 1) k,
                (3 : ℤ) ^ (A - Ac (t + 1)) * (2 : ℤ) ^ (Sc t - Sc m) * carryRep (P_r t) (L_r t) :=
            Finset.sum_congr rfl fun t ht => by
              have hle_t : Sc (m + 1) ≤ Sc t := Finset.sum_le_sum_of_subset (Finset.range_mono (Finset.mem_Ico.mp ht).1)
              rw [← pow_add, show (P_r m).length * L_r m + (Sc t - Sc (m + 1)) = Sc t - Sc m by omega]
          rw [hsum_eq]; ring
    intro m hm; simpa [show k - (k - m) = m by omega] using hdown (k - m) (by omega)
  have h3_le_2 : ∀ m ≤ k, (3 : ℤ) ^ (A - Ac m) ≤ (2 : ℤ) ^ (S - Sc m) := fun m hm => by
    have htel := htel_suf m hm; rw [hxr_cyc] at htel
    have hnn : 0 ≤ c * ∑ t ∈ Finset.Ico m k,
        (3 : ℤ) ^ (A - Ac (t + 1)) * (2 : ℤ) ^ (Sc t - Sc m) * carryRep (P_r t) (L_r t) :=
      mul_nonneg (by omega) (Finset.sum_nonneg fun t _ => mul_nonneg (by positivity) (carryRep_nonneg _ _))
    exact le_of_mul_le_mul_right
      (by nlinarith [hxr_min m, pow_pos (by norm_num : (0 : ℤ) < 3) (A - Ac m)] :
        (3 : ℤ) ^ (A - Ac m) * x_r 0 ≤ (2 : ℤ) ^ (S - Sc m) * x_r 0)
      (by have := hxr_pos 0; omega)
  have hfull := htel_suf 0 (Nat.zero_le k)
  simp only [show Sc 0 = 0 by simp [Sc], show Ac 0 = 0 by simp [Ac], Nat.sub_zero,
    show Finset.Ico 0 k = Finset.range k by ext; simp] at hfull
  rw [hxr_cyc] at hfull
  have hS_ge1 : 1 ≤ S := by
    have h0 := Finset.single_le_sum (f := fun t => (P_r t).length * L_r t)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk_pos)
    exact Nat.le_trans (Nat.mul_pos (hpos (P_r 0) (List.get_mem blocks (idx 0))) (hL (idx 0))) h0
  have hA_le_S : A ≤ S := Finset.sum_le_sum fun t _ => Nat.mul_le_mul_right _ (blockOnes_le_length _)
  have hlt_SA : (3 : ℤ) ^ A < (2 : ℤ) ^ S := by
    by_cases hsum0 : ∑ t ∈ Finset.range k,
        (3 : ℤ) ^ (A - Ac (t + 1)) * (2 : ℤ) ^ Sc t * carryRep (P_r t) (L_r t) = 0
    · have hA0 : A = 0 := Finset.sum_eq_zero fun t ht => by
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
          mul_nonneg (by positivity) (carryRep_nonneg _ _))).mp hsum0 t ht
        have hc0 := (mul_eq_zero.mp hterm0).resolve_left (by positivity)
        obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hL (idx t)))
        change carryRep (P_r t) (L (idx t)) = 0 at hc0
        rw [hl, carryRep] at hc0
        have hnn1 : 0 ≤ (2 : ℤ) ^ (P_r t).length * carryRep (P_r t) l :=
          mul_nonneg (by positivity) (carryRep_nonneg _ _)
        have hnn2 : 0 ≤ (3 : ℤ) ^ (blockOnes (P_r t) * l) * blockCarry (P_r t) :=
          mul_nonneg (by positivity) (blockCarry_nonneg _)
        have hC0 := (mul_eq_zero.mp (by linarith : (3 : ℤ) ^ (blockOnes (P_r t) * l) * blockCarry (P_r t) = 0)).resolve_left (by positivity)
        have hm0 : blockOnes (P_r t) = 0 := by
          by_contra hne0
          have := blockCarry_pos_of_ones_pos (Nat.pos_of_ne_zero hne0); omega
        simp [hm0]
      rw [hA0, pow_zero]
      have h2_ge : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ S := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hS_ge1
      rw [pow_one] at h2_ge; omega
    · have hsum_pos : 0 < ∑ t ∈ Finset.range k,
          (3 : ℤ) ^ (A - Ac (t + 1)) * (2 : ℤ) ^ Sc t * carryRep (P_r t) (L_r t) :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (carryRep_nonneg _ _))
          (Ne.symm hsum0)
      exact lt_of_mul_lt_mul_right (by nlinarith [hfull, hsum_pos, hc] :
        (3 : ℤ) ^ A * x_r 0 < (2 : ℤ) ^ S * x_r 0) (by have := hxr_pos 0; omega)
  have hcarry_sum_le : (∑ t ∈ Finset.range k,
      (3 : ℤ) ^ (A - Ac (t + 1)) * (2 : ℤ) ^ Sc t * carryRep (P_r t) (L_r t)) ≤
      K_max * (S : ℤ) * (2 : ℤ) ^ S := by
    calc _ ≤ ∑ t ∈ Finset.range k, (K_max * (L_r t : ℤ) * (2 : ℤ) ^ S) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have htlt : t < k := Finset.mem_range.mp ht
          have hCu := carryRep_upper_mixed (P_r t) (L_r t)
          have hC_le : blockCarry (P_r t) ≤ K_max :=
            (Finset.single_le_sum (f := fun j : Fin k => blockCarry (blocks.get j))
              (fun _ _ => blockCarry_nonneg _) (Finset.mem_univ (idx t))).trans (le_max_right _ _)
          have hmax_bd : (3 : ℤ) ^ (A - Ac (t + 1)) * (2 : ℤ) ^ Sc t *
              max ((2 : ℤ) ^ ((P_r t).length * L_r t)) ((3 : ℤ) ^ (blockOnes (P_r t) * L_r t)) ≤ (2 : ℤ) ^ S := by
            have hs1 : Sc (t + 1) = Sc t + (P_r t).length * L_r t := Finset.sum_range_succ _ t
            have ha1 : Ac (t + 1) = Ac t + blockOnes (P_r t) * L_r t := Finset.sum_range_succ _ t
            have hs2 : Sc (t + 1) ≤ S := Finset.sum_le_sum_of_subset (Finset.range_mono htlt)
            have ha2 : Ac (t + 1) ≤ A := Finset.sum_le_sum_of_subset (Finset.range_mono htlt)
            by_cases hcmp : (2 : ℤ) ^ ((P_r t).length * L_r t) ≤ (3 : ℤ) ^ (blockOnes (P_r t) * L_r t)
            · rw [max_eq_right hcmp]
              calc (3 : ℤ) ^ (A - Ac (t + 1)) * (2 : ℤ) ^ Sc t * (3 : ℤ) ^ (blockOnes (P_r t) * L_r t)
                  = (2 : ℤ) ^ Sc t * ((3 : ℤ) ^ (A - Ac (t + 1)) * (3 : ℤ) ^ (blockOnes (P_r t) * L_r t)) := by ring
                _ = (2 : ℤ) ^ Sc t * (3 : ℤ) ^ (A - Ac t) := by
                    rw [← pow_add, show A - Ac (t + 1) + blockOnes (P_r t) * L_r t = A - Ac t by omega]
                _ ≤ (2 : ℤ) ^ Sc t * (2 : ℤ) ^ (S - Sc t) :=
                    mul_le_mul_of_nonneg_left (h3_le_2 t (by omega)) (by positivity)
                _ = (2 : ℤ) ^ S := by rw [← pow_add, show Sc t + (S - Sc t) = S by omega]
            · push Not at hcmp
              rw [max_eq_left hcmp.le]
              calc (3 : ℤ) ^ (A - Ac (t + 1)) * (2 : ℤ) ^ Sc t * (2 : ℤ) ^ ((P_r t).length * L_r t)
                  = (3 : ℤ) ^ (A - Ac (t + 1)) * (2 : ℤ) ^ Sc (t + 1) := by rw [mul_assoc, ← pow_add, ← hs1]
                _ ≤ (2 : ℤ) ^ (S - Sc (t + 1)) * (2 : ℤ) ^ Sc (t + 1) :=
                    mul_le_mul_of_nonneg_right (h3_le_2 (t + 1) (by omega)) (by positivity)
                _ = (2 : ℤ) ^ S := by rw [← pow_add, show S - Sc (t + 1) + Sc (t + 1) = S by omega]
          have hmul_u := mul_le_mul_of_nonneg_left hCu (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (A - Ac (t + 1)) * (2 : ℤ) ^ Sc t)
          have hmul_m := mul_le_mul (mul_le_mul_of_nonneg_left hC_le (Nat.cast_nonneg (L_r t))) hmax_bd (by positivity) (mul_nonneg (Nat.cast_nonneg (L_r t)) (by omega))
          have h1 : (3 : ℤ) ^ (A - Ac (t + 1)) * (2 : ℤ) ^ Sc t * carryRep (P_r t) (L_r t) ≤
              (L_r t : ℤ) * blockCarry (P_r t) *
                ((3 : ℤ) ^ (A - Ac (t + 1)) * (2 : ℤ) ^ Sc t *
                  max ((2 : ℤ) ^ ((P_r t).length * L_r t)) ((3 : ℤ) ^ (blockOnes (P_r t) * L_r t))) := by
            linarith [hmul_u]
          have h2 : (L_r t : ℤ) * blockCarry (P_r t) *
                ((3 : ℤ) ^ (A - Ac (t + 1)) * (2 : ℤ) ^ Sc t *
                  max ((2 : ℤ) ^ ((P_r t).length * L_r t)) ((3 : ℤ) ^ (blockOnes (P_r t) * L_r t))) ≤
              (L_r t : ℤ) * K_max * (2 : ℤ) ^ S := hmul_m
          linarith
      _ = K_max * (∑ t ∈ Finset.range k, (L_r t : ℤ)) * (2 : ℤ) ^ S := by rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ K_max * (S : ℤ) * (2 : ℤ) ^ S := by
          have hLS : ∑ t ∈ Finset.range k, (L_r t : ℤ) ≤ (S : ℤ) := by
            exact_mod_cast Finset.sum_le_sum fun t _ => Nat.le_mul_of_pos_left _ (hpos _ (List.get_mem _ _))
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLS (by omega)) (by positivity)
  have hwu_xr0 : (x_r 0 : ℝ) ≤ C_wu_b * ((S + 1 : ℕ) : ℝ) ^ (10 : ℕ) := by
    have hgap := wu_kappa9_two_pow_sub_three_pow_shared hC9_pos hmeas hS_ge1 hA_le_S hlt_SA
    have hubR : ((2 : ℝ) ^ S - (3 : ℝ) ^ A) * (x_r 0 : ℝ) ≤ (c : ℝ) * (K_max : ℝ) * (S : ℝ) * (2 : ℝ) ^ S := by
      exact_mod_cast (by
        have := mul_le_mul_of_nonneg_left hcarry_sum_le (by omega : (0 : ℤ) ≤ c)
        linarith : ((2 : ℤ) ^ S - (3 : ℤ) ^ A) * x_r 0 ≤ c * K_max * (S : ℤ) * (2 : ℤ) ^ S)
    have h1 := (mul_le_mul_of_nonneg_right hgap (by exact_mod_cast (by have := hxr_pos 0; omega : 0 ≤ x_r 0))).trans hubR
    have hden_pos : 0 < max 2 (2 * C₉) * (S : ℝ) ^ (9 : ℕ) := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1 hden_pos.le
    rw [show max 2 (2 * C₉) * (S : ℝ) ^ (9 : ℕ) *
        ((2 : ℝ) ^ S / (max 2 (2 * C₉) * (S : ℝ) ^ (9 : ℕ)) * (x_r 0 : ℝ)) =
        (2 : ℝ) ^ S * (x_r 0 : ℝ) by field_simp [hden_pos.ne']] at h2
    have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
    have hsimp : (x_r 0 : ℝ) ≤ C_wu_b * (S : ℝ) ^ (10 : ℕ) := by
      dsimp [C_wu_b]
      have : (2 : ℝ) ^ S * (x_r 0 : ℝ) ≤ (2 : ℝ) ^ S * ((c : ℝ) * (K_max : ℝ) * max 2 (2 * C₉) * (S : ℝ) ^ (10 : ℕ)) := by
        rw [show (S : ℝ) ^ (10 : ℕ) = (S : ℝ) * (S : ℝ) ^ (9 : ℕ) by rw [pow_succ']]; linarith
      nlinarith
    exact hsimp.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg S) (by exact_mod_cast Nat.le_succ S) 10) hCwu_pos.le)
  -- Forward log-growth propagation via opaque-parameter helper
  let u : ℕ → ℝ := fun t => Real.log ((x_r t : ℝ) + 1) / Real.log 2
  have hu_nn : ∀ t, 0 ≤ u t := fun t =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (by have := hxr_pos t; omega : 1 ≤ x_r t + 1))) hlog2.le
  have hstep_u : ∀ t, u (t + 1) ≤ 2 * u t + κ ∧ (((P_r t).length * L_r t : ℕ) : ℝ) ≤ u t + κ := fun t =>
    block_step_log_growth_aux hc (hpos _ (List.get_mem _ _)) (hL (idx t))
      (hxr_pos t) (hxr_pos (t + 1)) hB_ge1
      ((Finset.single_le_sum (f := fun j : Fin k => |blockDenom (blocks.get j)| + c * blockCarry (blocks.get j))
        (fun _ _ => add_nonneg (abs_nonneg _) (mul_nonneg (by omega) (blockCarry_nonneg _)))
        (Finset.mem_univ (idx t))).trans (le_max_right _ _))
      (hxr_rec t) (hnd (idx t))
  have hu_iter : ∀ t ≤ k, u t ≤ (2 : ℝ) ^ k * (u 0 + κ) := by
    have hpow : ∀ t, u t ≤ (2 : ℝ) ^ t * (u 0 + κ) - κ := fun t => by
      induction t with
      | zero => simp
      | succ t ih => rw [pow_succ']; nlinarith [(hstep_u t).1, ih, hκ_pos]
    intro t ht
    exact (by linarith [hpow t, hκ_pos] : u t ≤ (2 : ℝ) ^ t * (u 0 + κ)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht) (by linarith [hu_nn 0, hκ_pos]))
  have hS_le_u0 : (S : ℝ) ≤ M_fac * (u 0 + κ) := by
    dsimp [S, Sc]; push_cast
    calc ∑ t ∈ Finset.range k, ((P_r t).length : ℝ) * (L_r t : ℝ)
        ≤ ∑ _t ∈ Finset.range k, (((2 : ℝ) ^ k + 1) * (u 0 + κ)) :=
          Finset.sum_le_sum fun t ht => by
            have hst := (hstep_u t).2; push_cast at hst
            linarith [hst, hu_iter t (by have := Finset.mem_range.mp ht; omega), hu_nn 0, hκ_pos]
      _ = M_fac * (u 0 + κ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp [M_fac]; ring
  have hu0_le : u 0 ≤ Real.log (C_wu_b + 1) / Real.log 2 + 10 * Real.log ((S + 1 : ℕ) : ℝ) / Real.log 2 := by
    have hS10 : (1 : ℝ) ≤ ((S + 1 : ℕ) : ℝ) ^ (10 : ℕ) := one_le_pow₀ (by exact_mod_cast (Nat.succ_pos S))
    have hl := Real.log_le_log (by exact_mod_cast (by have := hxr_pos 0; omega : 0 < x_r 0 + 1))
      (by nlinarith [hwu_xr0, hS10] : (x_r 0 : ℝ) + 1 ≤ (C_wu_b + 1) * ((S + 1 : ℕ) : ℝ) ^ (10 : ℕ))
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at hl
    dsimp [u]; rw [← add_div]; exact div_le_div_of_nonneg_right hl hlog2.le
  have hS_lin : (S : ℝ) ≤ A_c + B_c * Real.log ((S + 1 : ℕ) : ℝ) := by
    have hlogS_nn : 0 ≤ Real.log ((S + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (Nat.succ_pos S))
    have h1 := hS_le_u0.trans (mul_le_mul_of_nonneg_left (add_le_add_left hu0_le κ) hM_pos.le)
    have hB_le : 10 * M_fac / Real.log 2 ≤ B_c := le_max_right _ _
    dsimp [A_c]
    nlinarith [h1, hB_le, hlogS_nn,
      show M_fac * (10 * Real.log ((S + 1 : ℕ) : ℝ) / Real.log 2) =
        (10 * M_fac / Real.log 2) * Real.log ((S + 1 : ℕ) : ℝ) by ring]
  have hS_le : S ≤ S_star := by
    exact_mod_cast (nat_le_explicit_of_log_bound hAc_nn hBc_ge1 hS_lin).trans (Nat.le_ceil _)
  refine ⟨by rwa [← hS_eq], fun j => ?_⟩
  set t := (j.1 + k - j₀.1) % k
  have ht_lt : t < k := Nat.mod_lt _ hk_pos
  have hxj_eq : x j = x_r t := by
    dsimp [x_r]
    by_cases hjk : j.1 = k
    · have : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjk
      rw [this, hcyc]
      have ht0 : (j₀.1 + t) % k = 0 := by
        dsimp [t]; rw [hjk, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show j₀.1 + (k + k - j₀.1) = 2 * k by omega, Nat.mul_mod_left]
      exact congrArg x (Fin.ext ht0.symm)
    · have hjlt : j.1 < k := by omega
      have hmod : (j₀.1 + t) % k = j.1 := by
        dsimp [t]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show j₀.1 + (j.1 + k - j₀.1) = j.1 + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
      exact congrArg x (Fin.ext hmod.symm)
  rw [hxj_eq]
  have hu0_star : u 0 ≤ Real.log (C_wu_b * ((S_star + 1 : ℕ) : ℝ) ^ (10 : ℕ) + 1) / Real.log 2 := by
    have hSp : ((S + 1 : ℕ) : ℝ) ≤ ((S_star + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : S + 1 ≤ S_star + 1)
    have hxr_star : (x_r 0 : ℝ) + 1 ≤ C_wu_b * ((S_star + 1 : ℕ) : ℝ) ^ (10 : ℕ) + 1 := by
      linarith [hwu_xr0.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hSp 10) hCwu_pos.le)]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast (by have := hxr_pos 0; omega : 0 < x_r 0 + 1)) hxr_star) hlog2.le
  have hut_star : u t ≤ U_star := by
    have h1 := hu_iter t (by omega)
    dsimp [U_star]; nlinarith [h1, hu0_star, pow_pos (by norm_num : (0 : ℝ) < 2) k]
  have hexp_bd : (x_r t : ℝ) + 1 ≤ Real.exp (U_star * Real.log 2) := by
    have h := Real.exp_le_exp.mpr ((div_le_iff₀ hlog2).mp hut_star)
    rwa [Real.exp_log (by exact_mod_cast (by have := hxr_pos t; omega : 0 < x_r t + 1))] at h
  exact_mod_cast (by linarith [hexp_bd, Nat.le_ceil (Real.exp (U_star * Real.log 2))] : (x_r t : ℝ) ≤ (X_star : ℝ))

end

end CollatzAnalytic.AllKBlockPeriodicFinitenessBase

/- APAF Bioinformatics | AllKBlockPeriodicFinitenessBase.lean | Approved | 2026-12-30 -/
