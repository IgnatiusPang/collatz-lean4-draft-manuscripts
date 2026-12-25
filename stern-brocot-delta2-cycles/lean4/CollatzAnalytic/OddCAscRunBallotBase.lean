/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.CyclePeriodAscRunFloorBase

/-!
# Odd-`c` Shortcut Cycles, Exact Block Algebra, Wu `κ = 9` Height Bound, & Ballot Asymmetry (`#644` Base)

Generalises `#542` and `#640`'s base layer unconditionally (`0` axioms; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; `collatz_conjecture_closed = false`) to
every odd `c ≥ 1`:

1. **`shortcutStepC`, `iterShortcutC`, `shortcutParityWordC`, `OddCShortcutCycleWitness c`:**
   Clean odd-`c` shortcut map definitions and cycle witness structure.
2. **`iterShortcutC_block_eq_wordC` & `odd_c_cycle_wordC_le_S_mul_two_pow`:**
   Exact block identity `2 ^ n * iterShortcutC c n x = 3 ^ onesTotal n w * x + c * wordC n w`
   and universal bound `wordC W.S w ≤ W.S * 2 ^ W.S`.
3. **`odd_c_cycle_wu_kappa9_height_bound`:**
   `(W.x_min : ℝ) ≤ C_wu * (c : ℝ) * ((W.S + 1 : ℕ) : ℝ) ^ 10` (reusing
   `wu_kappa9_two_pow_sub_three_pow_shared`).
4. **`odd_c_cycle_two_sided_ballot_and_wu_repulsion`:**
   Backward strict ballot `3 ^ m_back < 2 ^ L` for all `1 ≤ L ≤ W.S`, forward strict ballot
   `2 ^ L < 3 ^ m_fwd`, and forward repulsion
   `(W.x_min : ℝ) / (C_rep * L ^ 9) < (iterShortcutC c L W.x_min : ℝ) - (W.x_min : ℝ)` across
   `C_wu * c * L ^ 10 < 3 * W.x_min`.
5. **`odd_c_cycle_half_elements_gt_half_S`:**
   Elementary `0`-axiom half-cycle altitude floor from cycle distinctness.
-/

namespace CollatzAnalytic.OddCAscRunBallotBase

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.CyclePeriodAscRunFloorBase

/-! ## 1. Odd-`c` Shortcut Map & Cycle Witness -/

/-- Odd-`c` shortcut map `x ↦ x / 2` (even) or `(3 * x + c) / 2` (odd). -/
def shortcutStepC (c x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (3 * x + c) / 2

/-- `n`-fold iterate of `shortcutStepC c`. -/
def iterShortcutC (c : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | n + 1, x => iterShortcutC c n (shortcutStepC c x)

/-- Parity bit sequence `t ↦ (iterShortcutC c t x % 2 == 1)`. -/
def shortcutParityWordC (c x : ℕ) (t : ℕ) : Bool :=
  iterShortcutC c t x % 2 == 1

lemma iterShortcutC_add (c a b x : ℕ) :
    iterShortcutC c (a + b) x = iterShortcutC c b (iterShortcutC c a x) := by
  induction a generalizing x with
  | zero => simp [iterShortcutC]
  | succ a ih =>
      rw [show a + 1 + b = (a + b) + 1 by omega]
      exact ih (shortcutStepC c x)

lemma iterShortcutC_succ_right (c n x : ℕ) :
    iterShortcutC c (n + 1) x = shortcutStepC c (iterShortcutC c n x) := by
  rw [iterShortcutC_add]; rfl

lemma shortcutStepC_pos {c x : ℕ} (hx : 1 ≤ x) : 1 ≤ shortcutStepC c x := by
  unfold shortcutStepC; split_ifs <;> omega

lemma iterShortcutC_pos (c n : ℕ) {x : ℕ} (hx : 1 ≤ x) : 1 ≤ iterShortcutC c n x := by
  induction n generalizing x with
  | zero => simpa [iterShortcutC] using hx
  | succ n ih => exact ih (shortcutStepC_pos hx)

/-- Minimal positive odd-`c` primitive shortcut cycle witness. -/
structure OddCShortcutCycleWitness (c : ℕ) where
  /-- Primitive period `S ≥ 1`. -/
  S : ℕ
  /-- Global minimum cycle element `x_min ≥ 3`. -/
  x_min : ℕ
  hS : 1 ≤ S
  hx_ge3 : 3 ≤ x_min
  hx_odd : x_min % 2 = 1
  hcyc : iterShortcutC c S x_min = x_min
  hmin : ∀ t : ℕ, x_min ≤ iterShortcutC c t x_min
  hprim : ∀ t : ℕ, 0 < t → t < S → iterShortcutC c t x_min ≠ x_min
  hballot : 3 ^ onesTotal S (shortcutParityWordC c x_min) < 2 ^ S

/-! ## 2. Exact Odd-`c` Block Identity & `wordC` Bound -/

/-- Exact odd-`c` block identity:
`2 ^ n * iterShortcutC c n x = 3 ^ onesTotal n w * x + c * wordC n w`. -/
theorem iterShortcutC_block_eq_wordC {c : ℕ} (hc_odd : c % 2 = 1) (n x : ℕ) :
    2 ^ n * iterShortcutC c n x =
      3 ^ onesTotal n (shortcutParityWordC c x) * x + c * wordC n (shortcutParityWordC c x) := by
  induction n generalizing x with
  | zero => simp [iterShortcutC, onesTotal, wordC]
  | succ n ih =>
      have hsub := ih (shortcutStepC c x)
      have hword : shortcutParityWordC c (shortcutStepC c x) =
          fun k => shortcutParityWordC c x (k + 1) := by
        ext k; unfold shortcutParityWordC
        rw [show k + 1 = 1 + k by omega, iterShortcutC_add]; rfl
      rw [hword] at hsub
      have hstep : 2 * shortcutStepC c x =
          (if shortcutParityWordC c x 0 then 3 else 1) * x +
            (if shortcutParityWordC c x 0 then c else 0) := by
        unfold shortcutStepC shortcutParityWordC
        change 2 * (if x % 2 = 0 then x / 2 else (3 * x + c) / 2) =
          (if (x % 2 == 1) = true then 3 else 1) * x + (if (x % 2 == 1) = true then c else 0)
        by_cases he : x % 2 = 0
        · simp [he]; omega
        · have ho : x % 2 = 1 := by omega
          simp [ho]; omega
      have hones := onesTotal_append 1 n (shortcutParityWordC c x)
      have hwc := wordC_append 1 n (shortcutParityWordC c x)
      rw [Nat.add_comm 1 n] at hones hwc
      rw [show iterShortcutC c (n + 1) x = iterShortcutC c n (shortcutStepC c x) from rfl,
        hones, hwc,
        show onesTotal 1 (shortcutParityWordC c x) = if shortcutParityWordC c x 0 then 1 else 0 by
          cases h : shortcutParityWordC c x 0
          · simp [onesTotal, h]
          · simp [onesTotal, Finset.filter_singleton, h],
        show wordC 1 (shortcutParityWordC c x) = if shortcutParityWordC c x 0 then 1 else 0 by
          cases h : shortcutParityWordC c x 0
          · simp [wordC, h]
          · simp [wordC, onesAfter, h]; intro x1 hx1 hx0; omega]
      cases hw : shortcutParityWordC c x 0 with
      | false =>
          simp only [hw, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero, one_mul, pow_one, mul_zero] at hstep ⊢
          calc 2 ^ (n + 1) * iterShortcutC c n (shortcutStepC c x)
              = 2 * (2 ^ n * iterShortcutC c n (shortcutStepC c x)) := by rw [pow_succ']; ring
            _ = 2 * (3 ^ onesTotal n (fun k => shortcutParityWordC c x (k + 1)) * shortcutStepC c x +
                  c * wordC n (fun k => shortcutParityWordC c x (k + 1))) := by rw [hsub]
            _ = 3 ^ onesTotal n (fun k => shortcutParityWordC c x (k + 1)) * (2 * shortcutStepC c x) +
                  c * (2 * wordC n (fun k => shortcutParityWordC c x (k + 1))) := by ring
            _ = 3 ^ onesTotal n (fun k => shortcutParityWordC c x (k + 1)) * x +
                  c * (2 * wordC n (fun k => shortcutParityWordC c x (k + 1))) := by rw [hstep]
      | true =>
          simp only [hw, ↓reduceIte, pow_one] at hstep ⊢
          calc 2 ^ (n + 1) * iterShortcutC c n (shortcutStepC c x)
              = 2 * (2 ^ n * iterShortcutC c n (shortcutStepC c x)) := by rw [pow_succ']; ring
            _ = 2 * (3 ^ onesTotal n (fun k => shortcutParityWordC c x (k + 1)) * shortcutStepC c x +
                  c * wordC n (fun k => shortcutParityWordC c x (k + 1))) := by rw [hsub]
            _ = 3 ^ onesTotal n (fun k => shortcutParityWordC c x (k + 1)) * (2 * shortcutStepC c x) +
                  c * (2 * wordC n (fun k => shortcutParityWordC c x (k + 1))) := by ring
            _ = 3 ^ onesTotal n (fun k => shortcutParityWordC c x (k + 1)) * (3 * x + c) +
                  c * (2 * wordC n (fun k => shortcutParityWordC c x (k + 1))) := by rw [hstep]
            _ = 3 ^ (1 + onesTotal n (fun k => shortcutParityWordC c x (k + 1))) * x +
                  c * (3 ^ onesTotal n (fun k => shortcutParityWordC c x (k + 1)) * 1 +
                    2 * wordC n (fun k => shortcutParityWordC c x (k + 1))) := by
                  rw [Nat.add_comm 1 _, pow_succ]; ring

/-- Along any `OddCShortcutCycleWitness c`, `wordC W.S w ≤ W.S * 2 ^ W.S`. -/
theorem odd_c_cycle_wordC_le_S_mul_two_pow {c : ℕ} (hc_odd : c % 2 = 1)
    (W : OddCShortcutCycleWitness c) :
    wordC W.S (shortcutParityWordC c W.x_min) ≤ W.S * 2 ^ W.S := by
  let w := shortcutParityWordC c W.x_min
  unfold wordC
  calc ∑ k ∈ Finset.range W.S, (if w k then 3 ^ onesAfter W.S w k * 2 ^ k else 0)
      ≤ ∑ _k ∈ Finset.range W.S, 2 ^ W.S := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_lt : k < W.S := Finset.mem_range.mp hk
        split_ifs
        · have hshift : onesAfter W.S w k =
              onesTotal (W.S - (k + 1)) (shortcutParityWordC c (iterShortcutC c (k + 1) W.x_min)) := by
            unfold onesAfter onesTotal
            have hbi : Finset.Ioo k W.S = (Finset.range (W.S - (k + 1))).image (fun j => j + (k + 1)) := by
              ext i; simp only [Finset.mem_Ioo, Finset.mem_image, Finset.mem_range]
              constructor
              · intro hi; exact ⟨i - (k + 1), by omega, by omega⟩
              · rintro ⟨j, hj, rfl⟩; omega
            rw [hbi, Finset.filter_image,
              Finset.card_image_of_injective _ (fun _ _ h => by omega)]
            congr 1; ext j
            simp only [Finset.mem_filter, and_congr_right_iff]
            intro _
            dsimp only [w, shortcutParityWordC]
            rw [Nat.add_comm j (k + 1), iterShortcutC_add]
          have hblk := iterShortcutC_block_eq_wordC hc_odd (W.S - (k + 1)) (iterShortcutC c (k + 1) W.x_min)
          rw [← iterShortcutC_add, show (k + 1) + (W.S - (k + 1)) = W.S by omega, W.hcyc] at hblk
          have h3_le_2 : 3 ^ onesAfter W.S w k ≤ 2 ^ (W.S - (k + 1)) := by
            rw [hshift]
            have hmul : 3 ^ onesTotal (W.S - (k + 1))
                (shortcutParityWordC c (iterShortcutC c (k + 1) W.x_min)) * W.x_min ≤
                2 ^ (W.S - (k + 1)) * W.x_min :=
              (Nat.mul_le_mul_left _ (W.hmin (k + 1))).trans ((Nat.le_add_right _ _).trans hblk.symm.le)
            exact Nat.le_of_mul_le_mul_right hmul (by have := W.hx_ge3; omega)
          calc 3 ^ onesAfter W.S w k * 2 ^ k
              ≤ 2 ^ (W.S - (k + 1)) * 2 ^ k := Nat.mul_le_mul_right _ h3_le_2
            _ = 2 ^ (W.S - 1) := by rw [← pow_add, show W.S - (k + 1) + k = W.S - 1 by omega]
            _ ≤ 2 ^ W.S := Nat.pow_le_pow_right (by decide) (by omega)
        · exact Nat.zero_le _
    _ = W.S * 2 ^ W.S := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Universal `0`-axiom Wu `κ = 9` height bound for every `OddCShortcutCycleWitness c`. -/
theorem odd_c_cycle_wu_kappa9_height_bound :
    ∃ C_wu : ℝ, 0 < C_wu ∧ ∀ {c : ℕ}, c % 2 = 1 → ∀ W : OddCShortcutCycleWitness c,
      (W.x_min : ℝ) ≤ C_wu * (c : ℝ) * ((W.S + 1 : ℕ) : ℝ) ^ (10 : ℕ) := by
  obtain ⟨C₉, _, hC9_pos, hmeas⟩ := linear_form_two_log_kappa9_unconditional
  refine ⟨max 2 (2 * C₉), by positivity, fun {c} hc_odd W => ?_⟩
  let w := shortcutParityWordC c W.x_min
  set N := onesTotal W.S w
  have hNS : N ≤ W.S := (Finset.card_filter_le _ _).trans_eq (Finset.card_range W.S)
  have hgap := wu_kappa9_two_pow_sub_three_pow_shared hC9_pos hmeas W.hS hNS
    (by exact_mod_cast W.hballot)
  have hblk := iterShortcutC_block_eq_wordC hc_odd W.S W.x_min
  rw [W.hcyc] at hblk
  have hwc := odd_c_cycle_wordC_le_S_mul_two_pow hc_odd W
  have heqR : ((2 : ℝ) ^ W.S - (3 : ℝ) ^ N) * (W.x_min : ℝ) = (c : ℝ) * (wordC W.S w : ℝ) := by
    have hR : (2 : ℝ) ^ W.S * (W.x_min : ℝ) = (3 : ℝ) ^ N * (W.x_min : ℝ) + (c : ℝ) * (wordC W.S w : ℝ) := by
      exact_mod_cast hblk
    linarith
  have hprod : ((2 : ℝ) ^ W.S / (max 2 (2 * C₉) * (W.S : ℝ) ^ (9 : ℕ))) * (W.x_min : ℝ) ≤
      (c : ℝ) * ((W.S : ℝ) * (2 : ℝ) ^ W.S) := by
    calc _ ≤ ((2 : ℝ) ^ W.S - (3 : ℝ) ^ N) * (W.x_min : ℝ) :=
          mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg _)
      _ = (c : ℝ) * (wordC W.S w : ℝ) := heqR
      _ ≤ (c : ℝ) * ((W.S : ℝ) * (2 : ℝ) ^ W.S) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hwc) (Nat.cast_nonneg _)
  have h2p : (0 : ℝ) < (2 : ℝ) ^ W.S := by positivity
  have hden_pos : (0 : ℝ) < max 2 (2 * C₉) * (W.S : ℝ) ^ (9 : ℕ) := by
    have : (0 : ℝ) < (W.S : ℝ) := by exact_mod_cast W.hS
    positivity
  have hxm : (W.x_min : ℝ) ≤ max 2 (2 * C₉) * (c : ℝ) * (W.S : ℝ) ^ (10 : ℕ) := by
    have h1 := (div_mul_eq_mul_div _ _ _).symm.trans_le hprod
    have h2 := (div_le_iff₀ hden_pos).mp h1
    have h3 : (2 : ℝ) ^ W.S * (W.x_min : ℝ) ≤ (2 : ℝ) ^ W.S * (max 2 (2 * C₉) * (c : ℝ) * (W.S : ℝ) ^ (10 : ℕ)) := by
      nlinarith [pow_succ (W.S : ℝ) 9]
    exact le_of_mul_le_mul_left h3 h2p
  have hS1 : (W.S : ℝ) ^ (10 : ℕ) ≤ ((W.S + 1 : ℕ) : ℝ) ^ (10 : ℕ) :=
    pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 10
  exact hxm.trans (mul_le_mul_of_nonneg_left hS1 (by positivity))

/-! ## 3. Two-Sided Ballot Asymmetry, Forward Wu Repulsion, & Elementary Median Floor -/

/-- **Global Backward Strict Ballot (`0` Axioms):** Every trailing length-`L` block (`1 ≤ L ≤ W.S`)
ending at `W.x_min` satisfies `3 ^ m_back < 2 ^ L`. -/
theorem odd_c_cycle_backward_ballot_strict {c : ℕ} (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1)
    (W : OddCShortcutCycleWitness c) {L : ℕ} (hL1 : 1 ≤ L) (hLS : L ≤ W.S) :
    3 ^ onesTotal L (shortcutParityWordC c (iterShortcutC c (W.S - L) W.x_min)) < 2 ^ L := by
  set y := iterShortcutC c (W.S - L) W.x_min
  have hblk := iterShortcutC_block_eq_wordC hc_odd L y
  rw [← iterShortcutC_add, show (W.S - L) + L = W.S by omega, W.hcyc] at hblk
  have hwc_pos : 0 < c * wordC L (shortcutParityWordC c y) ∨ onesTotal L (shortcutParityWordC c y) = 0 := by
    by_cases h0 : onesTotal L (shortcutParityWordC c y) = 0
    · right; exact h0
    · left
      have hne : ∃ k ∈ Finset.range L, shortcutParityWordC c y k = true := by
        by_contra hall; push Not at hall
        apply h0; unfold onesTotal
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k hk => ?_)
        have := hall k hk; simp [this]
      rcases hne with ⟨k, hk, hwk⟩
      have hpos : 0 < wordC L (shortcutParityWordC c y) := by
        unfold wordC
        let f : ℕ → ℕ := fun i => if shortcutParityWordC c y i then
          3 ^ onesAfter L (shortcutParityWordC c y) i * 2 ^ i else 0
        have h1 : 1 ≤ f k := by
          dsimp only [f]; simp only [hwk, ↓reduceIte]
          exact Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)
        exact lt_of_lt_of_le (by omega : 0 < 1) (h1.trans (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hk))
      exact Nat.mul_pos hc_pos hpos
  rcases hwc_pos with hw | hz
  · have hmul : 3 ^ onesTotal L (shortcutParityWordC c y) * W.x_min < 2 ^ L * W.x_min := by
      have hle : 3 ^ onesTotal L (shortcutParityWordC c y) * W.x_min ≤
          3 ^ onesTotal L (shortcutParityWordC c y) * y :=
        Nat.mul_le_mul_left _ (W.hmin (W.S - L))
      omega
    exact lt_of_mul_lt_mul_right hmul (Nat.zero_le _)
  · rw [hz, pow_zero]
    exact lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_self_pow (by omega) 2)

/-- Exact forward carry-product inequality along any odd-`c` orbit staying `≥ x_min`. -/
private lemma odd_c_forward_log_telescope {c : ℕ} (hc_odd : c % 2 = 1) (W : OddCShortcutCycleWitness c)
    (L : ℕ) :
    0 ≤ (Real.log ((iterShortcutC c L W.x_min : ℝ) / (W.x_min : ℝ)) -
        ((onesTotal L (shortcutParityWordC c W.x_min) : ℝ) * Real.log 3 - (L : ℝ) * Real.log 2)) ∧
    (L : ℝ) * Real.log 2 - (onesTotal L (shortcutParityWordC c W.x_min) : ℝ) * Real.log 3 +
        Real.log ((iterShortcutC c L W.x_min : ℝ) / (W.x_min : ℝ)) ≤
      ((c : ℝ) * (L : ℝ)) / (3 * (W.x_min : ℝ)) := by
  have hprod_id : ∀ n : ℕ,
      (iterShortcutC c n W.x_min : ℝ) =
        (W.x_min : ℝ) * ((3 : ℝ) ^ onesTotal n (shortcutParityWordC c W.x_min) / (2 : ℝ) ^ n) *
          ∏ t ∈ Finset.range n,
            (if shortcutParityWordC c W.x_min t then
              1 + (c : ℝ) / (3 * (iterShortcutC c t W.x_min : ℝ)) else 1) := by
    intro n; induction n with
    | zero => simp [iterShortcutC, onesTotal]
    | succ n ih =>
        have hxt_pos : (0 : ℝ) < (iterShortcutC c n W.x_min : ℝ) := by
          exact_mod_cast (by have := W.hmin n; have := W.hx_ge3; omega : 0 < iterShortcutC c n W.x_min)
        have hones : onesTotal (n + 1) (shortcutParityWordC c W.x_min) =
            onesTotal n (shortcutParityWordC c W.x_min) +
              if shortcutParityWordC c W.x_min n then 1 else 0 := by
          unfold onesTotal
          rw [Finset.range_add_one, Finset.filter_insert]
          by_cases h : shortcutParityWordC c W.x_min n <;> simp [h]
        rw [iterShortcutC_succ_right, hones, Finset.prod_range_succ]
        by_cases hodd_n : shortcutParityWordC c W.x_min n = true
        · have hmod : iterShortcutC c n W.x_min % 2 = 1 := by
            unfold shortcutParityWordC at hodd_n; simpa using hodd_n
          have hstep : 2 * shortcutStepC c (iterShortcutC c n W.x_min) =
              3 * iterShortcutC c n W.x_min + c := by
            unfold shortcutStepC; simp only [show iterShortcutC c n W.x_min % 2 ≠ 0 by omega, ↓reduceIte]; omega
          have hstepR : (shortcutStepC c (iterShortcutC c n W.x_min) : ℝ) =
              (iterShortcutC c n W.x_min : ℝ) * ((3 / 2) *
                (1 + (c : ℝ) / (3 * (iterShortcutC c n W.x_min : ℝ)))) := by
            have : 2 * (shortcutStepC c (iterShortcutC c n W.x_min) : ℝ) =
                3 * (iterShortcutC c n W.x_min : ℝ) + (c : ℝ) := by exact_mod_cast hstep
            field_simp [hxt_pos.ne']; linarith
          rw [hstepR, show (iterShortcutC c n W.x_min : ℝ) * ((3 / 2) *
                (1 + (c : ℝ) / (3 * (iterShortcutC c n W.x_min : ℝ)))) =
              ((W.x_min : ℝ) * ((3 : ℝ) ^ onesTotal n (shortcutParityWordC c W.x_min) / (2 : ℝ) ^ n) *
                ∏ t ∈ Finset.range n, (if shortcutParityWordC c W.x_min t then
                  1 + (c : ℝ) / (3 * (iterShortcutC c t W.x_min : ℝ)) else 1)) *
              ((3 / 2) * (1 + (c : ℝ) / (3 * (iterShortcutC c n W.x_min : ℝ)))) by
                exact congrArg (· * _) ih]
          simp only [hodd_n, ↓reduceIte, pow_succ]; ring
        · have hev : iterShortcutC c n W.x_min % 2 = 0 := by
            unfold shortcutParityWordC at hodd_n
            have : iterShortcutC c n W.x_min % 2 ≠ 1 := by simpa using hodd_n
            omega
          have hstep : 2 * shortcutStepC c (iterShortcutC c n W.x_min) = iterShortcutC c n W.x_min := by
            unfold shortcutStepC; simp only [hev, ↓reduceIte]; omega
          have hstepR : (shortcutStepC c (iterShortcutC c n W.x_min) : ℝ) =
              (iterShortcutC c n W.x_min : ℝ) / 2 := by
            have : 2 * (shortcutStepC c (iterShortcutC c n W.x_min) : ℝ) =
                (iterShortcutC c n W.x_min : ℝ) := by exact_mod_cast hstep
            linarith
          rw [hstepR, ih]; simp only [hodd_n, Bool.false_eq_true, ↓reduceIte, add_zero, mul_one, pow_succ]; ring
  have hxm_pos : (0 : ℝ) < (W.x_min : ℝ) := by exact_mod_cast (by have := W.hx_ge3; omega : 0 < W.x_min)
  have hpf : ∀ t ∈ Finset.range L, 1 ≤ (if shortcutParityWordC c W.x_min t then
      1 + (c : ℝ) / (3 * (iterShortcutC c t W.x_min : ℝ)) else 1) := fun t _ => by
    split_ifs
    · have : (0 : ℝ) < (iterShortcutC c t W.x_min : ℝ) := by
        exact_mod_cast (by have := W.hmin t; have := W.hx_ge3; omega : 0 < iterShortcutC c t W.x_min)
      have : 0 ≤ (c : ℝ) / (3 * (iterShortcutC c t W.x_min : ℝ)) := by positivity
      linarith
    · exact le_rfl
  have hprod_ge1 : 1 ≤ ∏ t ∈ Finset.range L, (if shortcutParityWordC c W.x_min t then
      1 + (c : ℝ) / (3 * (iterShortcutC c t W.x_min : ℝ)) else 1) := by
    have hge : ∀ n : ℕ, (1 : ℝ) ≤ ∏ t ∈ Finset.range n, (if shortcutParityWordC c W.x_min t then
        1 + (c : ℝ) / (3 * (iterShortcutC c t W.x_min : ℝ)) else 1) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
          rw [Finset.prod_range_succ]
          have h1' : 1 ≤ (if shortcutParityWordC c W.x_min n then
              1 + (c : ℝ) / (3 * (iterShortcutC c n W.x_min : ℝ)) else 1) := by
            split_ifs
            · have : (0 : ℝ) < (iterShortcutC c n W.x_min : ℝ) := by
                exact_mod_cast (by have := W.hmin n; have := W.hx_ge3; omega : 0 < iterShortcutC c n W.x_min)
              have : 0 ≤ (c : ℝ) / (3 * (iterShortcutC c n W.x_min : ℝ)) := by positivity
              linarith
            · exact le_rfl
          nlinarith
    exact hge L
  have hprod_pos : 0 < ∏ t ∈ Finset.range L, (if shortcutParityWordC c W.x_min t then
      1 + (c : ℝ) / (3 * (iterShortcutC c t W.x_min : ℝ)) else 1) := lt_of_lt_of_le one_pos hprod_ge1
  have hrat : (iterShortcutC c L W.x_min : ℝ) / (W.x_min : ℝ) =
      ((3 : ℝ) ^ onesTotal L (shortcutParityWordC c W.x_min) / (2 : ℝ) ^ L) *
        ∏ t ∈ Finset.range L, (if shortcutParityWordC c W.x_min t then
          1 + (c : ℝ) / (3 * (iterShortcutC c t W.x_min : ℝ)) else 1) := by
    rw [hprod_id L]; field_simp [hxm_pos.ne']
  have hlog_eq : Real.log ((iterShortcutC c L W.x_min : ℝ) / (W.x_min : ℝ)) =
      (onesTotal L (shortcutParityWordC c W.x_min) : ℝ) * Real.log 3 - (L : ℝ) * Real.log 2 +
        ∑ t ∈ Finset.range L, Real.log (if shortcutParityWordC c W.x_min t then
          1 + (c : ℝ) / (3 * (iterShortcutC c t W.x_min : ℝ)) else 1) := by
    rw [hrat, Real.log_mul (by positivity) hprod_pos.ne',
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_prod (fun t ht => (lt_of_lt_of_le one_pos (hpf t ht)).ne')]
  have hsum_nn : 0 ≤ ∑ t ∈ Finset.range L, Real.log (if shortcutParityWordC c W.x_min t then
      1 + (c : ℝ) / (3 * (iterShortcutC c t W.x_min : ℝ)) else 1) :=
    Finset.sum_nonneg fun t ht => Real.log_nonneg (hpf t ht)
  have hsum_le : ∑ t ∈ Finset.range L, Real.log (if shortcutParityWordC c W.x_min t then
      1 + (c : ℝ) / (3 * (iterShortcutC c t W.x_min : ℝ)) else 1) ≤
      ((c : ℝ) * (L : ℝ)) / (3 * (W.x_min : ℝ)) := by
    calc _ ≤ ∑ _t ∈ Finset.range L, (c : ℝ) / (3 * (W.x_min : ℝ)) := by
          refine Finset.sum_le_sum fun t ht => ?_
          split_ifs
          · have hxt_ge : (W.x_min : ℝ) ≤ (iterShortcutC c t W.x_min : ℝ) := by exact_mod_cast W.hmin t
            have hfrac_nn : 0 ≤ (c : ℝ) / (3 * (iterShortcutC c t W.x_min : ℝ)) := by positivity
            have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + (c : ℝ) / (3 * (iterShortcutC c t W.x_min : ℝ)))
            have h2 : (c : ℝ) / (3 * (iterShortcutC c t W.x_min : ℝ)) ≤ (c : ℝ) / (3 * (W.x_min : ℝ)) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg c) (by positivity) (by linarith)
            linarith
          · simp only [Real.log_one]; positivity
      _ = ((c : ℝ) * (L : ℝ)) / (3 * (W.x_min : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  exact ⟨by linarith, by linarith⟩

/-- **Forward Ballot Cone & Wu `κ = 9` Repulsion (`0` Axioms).** -/
theorem odd_c_cycle_forward_ballot_and_wu_repulsion :
    ∃ (C_wu C_rep : ℝ), 0 < C_wu ∧ 0 < C_rep ∧
      ∀ {c : ℕ}, 1 ≤ c → c % 2 = 1 → ∀ W : OddCShortcutCycleWitness c,
        ∀ {L : ℕ}, 1 ≤ L → L ≤ W.S →
          C_wu * (c : ℝ) * (L : ℝ) ^ (10 : ℕ) < 3 * (W.x_min : ℝ) →
          2 ^ L < 3 ^ onesTotal L (shortcutParityWordC c W.x_min) ∧
            (W.x_min : ℝ) / (C_rep * (L : ℝ) ^ (9 : ℕ)) <
              (iterShortcutC c L W.x_min : ℝ) - (W.x_min : ℝ) := by
  obtain ⟨C₉, _, hC9_pos, hmeas⟩ := linear_form_two_log_kappa9_unconditional
  refine ⟨C₉, 4 * C₉, hC9_pos, by positivity, ?_⟩
  intro c hc_pos hc_odd W L hL1 _hLS hbig
  set m := onesTotal L (shortcutParityWordC c W.x_min)
  have hmL : m ≤ L := (Finset.card_filter_le _ _).trans_eq (Finset.card_range L)
  have hmeas_Lm : (1 : ℝ) ≤ |(L : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3| *
      (C₉ * (L : ℝ) ^ (9 : ℕ)) := by
    have h := hmeas L m hL1 hmL
    rwa [show (L : ℝ) ^ (9 : ℝ) = (L : ℝ) ^ (9 : ℕ) by simp] at h
  have hgap_lb : 1 / (C₉ * (L : ℝ) ^ (9 : ℕ)) ≤ |(L : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3| :=
    (div_le_iff₀ (by positivity)).mpr hmeas_Lm
  have htel := odd_c_forward_log_telescope hc_odd W L
  have hxm_pos : (0 : ℝ) < (W.x_min : ℝ) := by exact_mod_cast (by have := W.hx_ge3; omega : 0 < W.x_min)
  have hxL_pos : (0 : ℝ) < (iterShortcutC c L W.x_min : ℝ) := by
    exact_mod_cast (by have := W.hmin L; have := W.hx_ge3; omega : 0 < iterShortcutC c L W.x_min)
  have hlog_nn : 0 ≤ Real.log ((iterShortcutC c L W.x_min : ℝ) / (W.x_min : ℝ)) :=
    Real.log_nonneg ((one_le_div hxm_pos).mpr (by exact_mod_cast W.hmin L))
  have hdrop_lt : ((c : ℝ) * (L : ℝ)) / (3 * (W.x_min : ℝ)) < 1 / (C₉ * (L : ℝ) ^ (9 : ℕ)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_succ (L : ℝ) 9]
  have h2lt3 : 2 ^ L < 3 ^ m := by
    by_contra hge; push Not at hge
    have hdiff_nn : 0 ≤ (L : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
      have hl := Real.log_le_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ m)
        (by exact_mod_cast hge : (3 : ℝ) ^ m ≤ (2 : ℝ) ^ L)
      rw [Real.log_pow, Real.log_pow] at hl; linarith
    have hlb := hgap_lb; rw [abs_of_nonneg hdiff_nn] at hlb
    linarith [htel.2]
  have hneg : (L : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 < 0 := by
    have hl := Real.log_lt_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ L)
      (by exact_mod_cast h2lt3 : (2 : ℝ) ^ L < (3 : ℝ) ^ m)
    rw [Real.log_pow, Real.log_pow] at hl; linarith
  have hlog_rat_lb : 1 / (C₉ * (L : ℝ) ^ (9 : ℕ)) ≤
      Real.log ((iterShortcutC c L W.x_min : ℝ) / (W.x_min : ℝ)) := by
    have hlb := hgap_lb; rw [abs_of_neg hneg] at hlb
    linarith [htel.1]
  have hrep : (W.x_min : ℝ) / (4 * C₉ * (L : ℝ) ^ (9 : ℕ)) <
      (iterShortcutC c L W.x_min : ℝ) - (W.x_min : ℝ) := by
    have h1 : Real.exp (1 / (C₉ * (L : ℝ) ^ (9 : ℕ))) ≤
        (iterShortcutC c L W.x_min : ℝ) / (W.x_min : ℝ) := by
      have := Real.exp_le_exp.mpr hlog_rat_lb
      rwa [Real.exp_log (div_pos hxL_pos hxm_pos)] at this
    have h2 : 1 + 1 / (C₉ * (L : ℝ) ^ (9 : ℕ)) < Real.exp (1 / (C₉ * (L : ℝ) ^ (9 : ℕ))) := by
      have hne : (1 / (C₉ * (L : ℝ) ^ (9 : ℕ)) : ℝ) ≠ 0 := by positivity
      linarith [Real.add_one_lt_exp hne]
    have h3 : (W.x_min : ℝ) + (W.x_min : ℝ) / (C₉ * (L : ℝ) ^ (9 : ℕ)) <
        (iterShortcutC c L W.x_min : ℝ) := by
      have hm := (lt_div_iff₀ hxm_pos).mp (h2.trans_le h1)
      have hr : (1 + 1 / (C₉ * (L : ℝ) ^ (9 : ℕ))) * (W.x_min : ℝ) =
          (W.x_min : ℝ) + (W.x_min : ℝ) / (C₉ * (L : ℝ) ^ (9 : ℕ)) := by ring
      linarith
    have hcmp : (W.x_min : ℝ) / (4 * C₉ * (L : ℝ) ^ (9 : ℕ)) ≤ (W.x_min : ℝ) / (C₉ * (L : ℝ) ^ (9 : ℕ)) :=
      div_le_div_of_nonneg_left hxm_pos.le (by positivity)
        (by nlinarith [pow_pos (by exact_mod_cast hL1 : (0 : ℝ) < (L : ℝ)) 9, hC9_pos])
    linarith
  exact ⟨h2lt3, hrep⟩

/-- **Elementary `0`-Axiom Half-Cycle Altitude Floor:**
Because the `S` cycle elements are pairwise distinct positive integers, at least `S / 2` of them
strictly exceed `S / 2`. -/
theorem odd_c_cycle_half_elements_gt_half_S {c : ℕ} (W : OddCShortcutCycleWitness c) :
    W.S / 2 ≤ ((Finset.range W.S).filter (fun t => W.S / 2 < iterShortcutC c t W.x_min)).card := by
  have hinj : Set.InjOn (fun t => iterShortcutC c t W.x_min) (Finset.range W.S) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this hb ha hab.symm (Ne.symm hne) (by omega)
    have hshift : iterShortcutC c (b - a) W.x_min = W.x_min := by
      have hab' : iterShortcutC c a W.x_min = iterShortcutC c b W.x_min := hab
      have h1 : iterShortcutC c (W.S - b) (iterShortcutC c b W.x_min) = W.x_min := by
        rw [← iterShortcutC_add, show b + (W.S - b) = W.S by omega, W.hcyc]
      have h2 : iterShortcutC c (W.S - b) (iterShortcutC c a W.x_min) =
          iterShortcutC c (W.S - (b - a)) W.x_min := by
        rw [← iterShortcutC_add, show a + (W.S - b) = W.S - (b - a) by omega]
      rw [← hab', h2] at h1
      have h3 := congrArg (iterShortcutC c (b - a)) h1
      rw [← iterShortcutC_add, show (W.S - (b - a)) + (b - a) = W.S by omega, W.hcyc] at h3
      exact h3.symm
    exact W.hprim (b - a) (by omega) (by omega) hshift
  let lo := (Finset.range W.S).filter (fun t => iterShortcutC c t W.x_min ≤ W.S / 2)
  let hi := (Finset.range W.S).filter (fun t => W.S / 2 < iterShortcutC c t W.x_min)
  have hlo_card : lo.card ≤ W.S / 2 := by
    have himg_sub : lo.image (fun t => iterShortcutC c t W.x_min) ⊆ Finset.Icc 1 (W.S / 2) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      rw [Finset.mem_filter] at ht
      exact Finset.mem_Icc.mpr ⟨by have := W.hmin t; have := W.hx_ge3; omega, ht.2⟩
    have hc := Finset.card_le_card himg_sub
    rw [Finset.card_image_of_injOn (hinj.mono (by intro t ht; exact Finset.mem_coe.mpr (Finset.mem_filter.mp ht).1)),
      Nat.card_Icc] at hc
    omega
  have hsum : hi.card + lo.card = W.S := by
    have hs := Finset.card_filter_add_card_filter_not (s := Finset.range W.S)
      (p := fun t => W.S / 2 < iterShortcutC c t W.x_min)
    rw [Finset.card_range] at hs
    simpa only [hi, lo, not_lt] using hs
  change W.S / 2 ≤ hi.card; omega

end

end CollatzAnalytic.OddCAscRunBallotBase

/- APAF Bioinformatics | OddCAscRunBallotBase.lean | Approved | 2026-12-24 -/
