/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.CycleWordFoundations
import CollatzAnalytic.TwoSwapCutRotation
import CollatzAnalytic.TwoLogPadeBeukersSharp
import CollatzAnalytic.Tier3CNoSkippingValleyLadder
import CollatzAnalytic.SubExponentialSqrtValleySparsity

/-!
# Exponential-Horizon Ballot Lock, Cycle-Free Shell Surplus Divergence, & `Foil F2` Contrast

Formalises the infinite-horizon `IsUnboundedStrictValley` laws of Direction 3 (`Tier 3C`):

1. **`exponential_horizon_strict_valley_ballot_lock`:**
   Extends Campaign 18C's `t ≤ K^2` ballot lock to the exponential horizon `1 ≤ t ≤ 2 ^ (K / 15)`
   for every strict forever-valley seed in `[2^K, 2^(K+1))` (`K ≥ K₀`) via Beukers–Rhin `κ = 13`.
2. **`unbounded_valley_cycle_free_shell_carry_and_surplus_divergence`:**
   Uses cycle-free orbit injectivity and pure-`ℕ` cubed odd-shell product telescoping
   (`∏ (3n + 1)^3 < 2 * ∏ (27 n^3)`) to prove that at first passage `2^(K + ΔJ) ≤ iterShortcut t_* y₀`
   from `[2^K, 2^(K+1))`, `2^(2 * ΔJ) * 2^(3 * t_*) ≤ 8 * 3^(3 * onesTotal t_* w)`, forcing
   `limsup_{t → ∞} 3^(A_t) / 2^t = +∞` (`∀ M : ℕ, ∃ t ≥ 1, M * 2^t < 3^(onesTotal t w)`).
3. **`foil_f2_three_x_plus_five_bounded_strict_valley_surplus_cap`:**
   Proves that the Foil `F2` (`3x + 5`) strict forever-valley seed `y₀ = 259 ∈ [2^8, 2^9)`
   enters a bounded period-`27` cycle `[347 .. 5098]` (`17` odd steps, `3^17 < 2^27`), remaining
   strictly `> 259` forever while satisfying `3^(onesTotal5 t 259) ≤ 3^32 * 2^t` for all `t`.
-/

namespace CollatzAnalytic.UnboundedValleySurplusAndExpLock

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.LinearDefectPolyBoxExclusion
open CollatzAnalytic.Tier3CNoSkippingValleyLadder
open CollatzAnalytic.SubExponentialSqrtValleySparsity

/-! ## 1. Exponential-Horizon Strict-Valley Ballot Lock (`1 ≤ t ≤ 2^(K/15)`) -/

theorem exponential_horizon_strict_valley_ballot_lock :
    ∃ K₀ : ℕ, 15 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      ∀ y₀ : ℕ, 2 ^ K ≤ y₀ → y₀ < 2 ^ (K + 1) → IsStrictForeverValley y₀ →
        ∀ t : ℕ, 1 ≤ t → t ≤ 2 ^ (K / 15) →
          2 ^ t < 3 ^ onesTotal t (fun k => iterShortcut k y₀ % 2 == 1) := by
  rcases linear_form_two_log_kappa13_unconditional with ⟨C₁₃, hC₁₃⟩
  have hC13_pos : 0 < C₁₃ := hC₁₃.2.1
  have h13_meas := hC₁₃.2.2
  let K₀ : ℕ := 15 * (Nat.log 2 (Nat.ceil C₁₃ + 2) + 1)
  have hK₀15 : 15 ≤ K₀ := by dsimp [K₀]; omega
  refine ⟨K₀, hK₀15, fun K hK y₀ hlo _hhi hval t ht1 ht_exp => ?_⟩
  have hy_ge1 : 1 ≤ y₀ := le_trans (Nat.one_le_pow K 2 (by decide)) hlo
  rcases lt_or_ge t 3 with ht_lt3 | ht3
  · have hmod4 := (unbounded_orbit_tends_to_atTop_and_valley_mod4.2 y₀ hy_ge1 hval).2.1
    have h0 : iterShortcut 0 y₀ % 2 = 1 := by simp [iterShortcut]; omega
    have h1 : iterShortcut 1 y₀ = (3 * y₀ + 1) / 2 := by
      simp [iterShortcut, shortcutStep, show y₀ % 2 ≠ 0 by omega]
    have h1mod : iterShortcut 1 y₀ % 2 = 1 := by omega
    rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
    · have ho1 : onesTotal 1 (fun k => iterShortcut k y₀ % 2 == 1) = 1 := by
        rw [onesTotal, Finset.range_one, Finset.filter_singleton]; simp [h0]
      rw [ho1]; decide
    · have ho2 : onesTotal 2 (fun k => iterShortcut k y₀ % 2 == 1) = 2 := by
        rw [onesTotal, show Finset.range 2 = {0, 1} by rfl, Finset.filter_insert, Finset.filter_singleton]
        simp [h0, h1mod]
      rw [ho2]; decide
  · by_contra hnot
    have hle32 : 3 ^ onesTotal t (fun k => iterShortcut k y₀ % 2 == 1) ≤ 2 ^ t := Nat.not_lt.mp hnot
    let w : ℕ → Bool := fun k => iterShortcut k y₀ % 2 == 1
    let A : ℕ := onesTotal t w
    have hA_le_t : A ≤ t := by
      unfold A onesTotal; exact le_trans (Finset.card_filter_le _ _) (by simp)
    have hnondrop : ∀ s ≤ t, 2 ^ K ≤ iterShortcut s y₀ := fun s _ => by
      cases s with
      | zero => exact hlo
      | succ m => exact le_trans hlo (Nat.le_of_lt (hval (m + 1) (by omega)))
    have hprod := valley_growth_floor_bound (2 ^ K) t y₀ (Nat.one_le_pow K 2 (by decide)) hnondrop
    push_cast at hprod
    have hy_pos : (0 : ℝ) < (y₀ : ℝ) := by exact_mod_cast hy_ge1
    set u : ℝ := 1 / (3 * (2 : ℝ) ^ K)
    have hu_nonneg : 0 ≤ u := by positivity
    have h2t_lt : (2 : ℝ) ^ t < (3 : ℝ) ^ A * (1 + u) ^ A := by
      have hlt_mul := mul_lt_mul_of_pos_left (by exact_mod_cast hval t (by omega) : (y₀ : ℝ) < (iterShortcut t y₀ : ℝ))
        (by positivity : (0 : ℝ) < (2 : ℝ) ^ t)
      have hlt_rew : (2 : ℝ) ^ t * (y₀ : ℝ) < ((3 : ℝ) ^ A * (1 + u) ^ A) * (y₀ : ℝ) := by
        have := lt_of_lt_of_le hlt_mul hprod; dsimp [u]; linarith
      exact lt_of_mul_lt_mul_right hlt_rew hy_pos.le
    have hpow_exp : (1 + u) ^ A ≤ Real.exp ((A : ℝ) * u) := by
      calc (1 + u) ^ A ≤ (Real.exp u) ^ A := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp u]) A
        _ = Real.exp ((A : ℝ) * u) := (Real.exp_nat_mul u A).symm
    have h3A_pos : (0 : ℝ) < (3 : ℝ) ^ A := by positivity
    have hdiv_lt : (2 : ℝ) ^ t / (3 : ℝ) ^ A < Real.exp ((A : ℝ) * u) := by
      rw [div_lt_iff₀ h3A_pos, mul_comm (Real.exp _) ((3 : ℝ) ^ A)]
      exact lt_of_lt_of_le h2t_lt (mul_le_mul_of_nonneg_left hpow_exp h3A_pos.le)
    have hne32 : 3 ^ A ≠ 2 ^ t := by
      intro heq
      have h2 : 2 ^ t % 2 = 0 := by
        rcases t with _ | t'
        · omega
        · rw [pow_succ]; simp
      have h3 : 3 ^ A % 2 = 1 := by
        clear heq h2t_lt hdiv_lt hprod hnot hle32
        induction A with
        | zero => simp
        | succ n ih => rw [pow_succ]; omega
      have hm := congrArg (· % 2) heq; omega
    have hlt32 : (3 : ℝ) ^ A < (2 : ℝ) ^ t := by exact_mod_cast lt_of_le_of_ne hle32 hne32
    have hdiff_pos : 0 < (t : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 := by
      have hl := Real.log_lt_log h3A_pos hlt32; rw [Real.log_pow, Real.log_pow] at hl; linarith
    have hdiff_lt_Au : (t : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 < (A : ℝ) * u := by
      have hl := Real.log_lt_log (div_pos (by positivity) h3A_pos) hdiv_lt
      rwa [Real.log_div (by positivity) h3A_pos.ne', Real.log_pow, Real.log_pow, Real.log_exp] at hl
    have hm := h13_meas t A (by omega) hA_le_t
    rw [abs_of_pos hdiff_pos] at hm
    have hq_exp : t ^ 14 * 2 ^ (K / 15) ≤ 2 ^ K := by
      calc t ^ 14 * 2 ^ (K / 15) ≤ (2 ^ (K / 15)) ^ 14 * 2 ^ (K / 15) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht_exp 14)
        _ = 2 ^ (15 * (K / 15)) := by rw [← pow_mul, ← pow_add]; congr 1; omega
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 15 * (K / 15) ≤ K)
    have hC13_lt : C₁₃ + 1 < (2 : ℝ) ^ (K / 15) := by
      have hlog_le : Nat.log 2 (Nat.ceil C₁₃ + 2) + 1 ≤ K / 15 := by dsimp [K₀] at hK; omega
      have h1 : (Nat.ceil C₁₃ + 2 : ℝ) ≤ (2 : ℝ) ^ (K / 15) := by
        exact_mod_cast le_trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.ceil C₁₃ + 2)).le
          (Nat.pow_le_pow_right (by decide : 0 < 2) hlog_le)
      linarith [Nat.le_ceil C₁₃]
    have ht14_r : (t : ℝ) ^ 14 * (2 : ℝ) ^ (K / 15) ≤ (2 : ℝ) ^ K := by exact_mod_cast hq_exp
    have hAt : (A : ℝ) ≤ (t : ℝ) := by exact_mod_cast hA_le_t
    have hcontr1 : 1 < C₁₃ * ((t : ℝ) ^ 14 / (3 * (2 : ℝ) ^ K)) := by
      have hAu : (A : ℝ) * u ≤ (t : ℝ) / (3 * (2 : ℝ) ^ K) := by
        dsimp [u]; calc (A : ℝ) * (1 / (3 * (2 : ℝ) ^ K)) ≤ (t : ℝ) * (1 / (3 * (2 : ℝ) ^ K)) :=
            mul_le_mul_of_nonneg_right hAt (by positivity)
          _ = (t : ℝ) / (3 * (2 : ℝ) ^ K) := by ring
      have hmul := mul_lt_mul_of_pos_right (lt_of_lt_of_le hdiff_lt_Au hAu)
        (mul_pos hC13_pos (by positivity : (0 : ℝ) < (t : ℝ) ^ 13))
      have hrew : ((t : ℝ) / (3 * (2 : ℝ) ^ K)) * (C₁₃ * (t : ℝ) ^ 13) =
          C₁₃ * ((t : ℝ) ^ 14 / (3 * (2 : ℝ) ^ K)) := by ring
      rw [hrew] at hmul; exact lt_of_le_of_lt (by simpa using hm) hmul
    have hcontr2 : C₁₃ * ((t : ℝ) ^ 14 / (3 * (2 : ℝ) ^ K)) < 1 := by
      have hdiv_le : (t : ℝ) ^ 14 / (3 * (2 : ℝ) ^ K) ≤ 1 / (2 : ℝ) ^ (K / 15) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ K by positivity]
      calc C₁₃ * ((t : ℝ) ^ 14 / (3 * (2 : ℝ) ^ K))
          ≤ C₁₃ * (1 / (2 : ℝ) ^ (K / 15)) := mul_le_mul_of_nonneg_left hdiv_le hC13_pos.le
        _ < C₁₃ * (1 / (C₁₃ + 1)) := by
            refine mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt (by positivity) hC13_lt) hC13_pos
        _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
    linarith

/-! ## 2. Cycle-Free Cubed Odd-Shell Product & `IsUnboundedStrictValley` Surplus Divergence -/

private lemma unbounded_orbit_injective {y₀ : ℕ} (hy₀ : 1 ≤ y₀)
    (hunb : ∀ B : ℕ, ∃ t : ℕ, B < iterShortcut t y₀) :
    Function.Injective (fun t => iterShortcut t y₀) := by
  intro a b hab
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this hab.symm (Ne.symm hne) (lt_of_le_of_ne (Nat.not_lt.mp hlt) (Ne.symm hne))
  let S := b - a
  have hS : 1 ≤ S := by omega
  have hcyc : iterShortcut S (iterShortcut a y₀) = iterShortcut a y₀ := by
    rw [← iterShortcut_add, show a + S = b by dsimp [S]; omega]; exact hab.symm
  let Bmax : ℕ := (∑ s ∈ Finset.range (a + 1), iterShortcut s y₀) +
    ∑ r ∈ Finset.range S, iterShortcut (a + r) y₀
  rcases hunb Bmax with ⟨t, ht⟩
  have hle : iterShortcut t y₀ ≤ Bmax := by
    rcases le_or_gt t a with hta | hta
    · have hs := Finset.single_le_sum (f := fun s => iterShortcut s y₀) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hta))
      exact le_trans hs (Nat.le_add_right _ _)
    · have hper := iterShortcut_periodic_mod hcyc (t - a)
      have htail : iterShortcut t y₀ = iterShortcut (a + (t - a) % S) y₀ := by
        calc iterShortcut t y₀ = iterShortcut (a + (t - a)) y₀ := by rw [Nat.add_sub_of_le hta.le]
          _ = iterShortcut (t - a) (iterShortcut a y₀) := iterShortcut_add _ _ _
          _ = iterShortcut ((t - a) % S) (iterShortcut a y₀) := hper
          _ = iterShortcut (a + (t - a) % S) y₀ := (iterShortcut_add _ _ _).symm
      rw [htail]
      have hs := Finset.single_le_sum (f := fun r => iterShortcut (a + r) y₀) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.mod_lt (t - a) hS))
      exact le_trans hs (Nat.le_add_left _ _)
  omega

/-- Finset of odd step indices `< t` along the shortcut orbit of `y₀`. -/
def oddStepSet (y₀ t : ℕ) : Finset ℕ :=
  (Finset.range t).filter (fun s => iterShortcut s y₀ % 2 == 1)

private lemma oddStepSet_card_eq (y₀ t : ℕ) :
    (oddStepSet y₀ t).card = onesTotal t (fun k => iterShortcut k y₀ % 2 == 1) := rfl

private lemma orbit_cubed_product_eq (y₀ t : ℕ) :
    2 ^ (3 * t) * (iterShortcut t y₀) ^ 3 * ∏ s ∈ oddStepSet y₀ t, (iterShortcut s y₀) ^ 3 =
      y₀ ^ 3 * ∏ s ∈ oddStepSet y₀ t, (3 * iterShortcut s y₀ + 1) ^ 3 := by
  induction t with
  | zero => simp [oddStepSet, iterShortcut]
  | succ t ih =>
      rw [iterShortcut_succ_right]
      by_cases hodd : iterShortcut t y₀ % 2 = 1
      · have hset : oddStepSet y₀ (t + 1) = insert t (oddStepSet y₀ t) := by
          ext s; simp only [oddStepSet, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
          constructor
          · rintro ⟨hs, hmod⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h | rfl
            · exact Or.inr ⟨h, hmod⟩
            · exact Or.inl rfl
          · rintro (rfl | ⟨hs, hmod⟩)
            · exact ⟨Nat.lt_succ_self _, by simp [hodd]⟩
            · exact ⟨Nat.lt_succ_of_lt hs, hmod⟩
        have htnot : t ∉ oddStepSet y₀ t := by
          simp only [oddStepSet, Finset.mem_filter, Finset.mem_range]; omega
        have hstep : 2 * shortcutStep (iterShortcut t y₀) = 3 * iterShortcut t y₀ + 1 := by
          unfold shortcutStep; have : iterShortcut t y₀ % 2 ≠ 0 := by omega
          simp only [this, ↓reduceIte]; omega
        rw [hset, Finset.prod_insert htnot, Finset.prod_insert htnot]
        have hstep3 : 8 * (shortcutStep (iterShortcut t y₀)) ^ 3 = (3 * iterShortcut t y₀ + 1) ^ 3 := by
          have : (2 * shortcutStep (iterShortcut t y₀)) ^ 3 = (3 * iterShortcut t y₀ + 1) ^ 3 := by rw [hstep]
          linarith
        calc 2 ^ (3 * (t + 1)) * (shortcutStep (iterShortcut t y₀)) ^ 3 *
              ((iterShortcut t y₀) ^ 3 * ∏ s ∈ oddStepSet y₀ t, (iterShortcut s y₀) ^ 3)
            = (8 * (shortcutStep (iterShortcut t y₀)) ^ 3) *
                (2 ^ (3 * t) * (iterShortcut t y₀) ^ 3 * ∏ s ∈ oddStepSet y₀ t, (iterShortcut s y₀) ^ 3) := by
                rw [Nat.mul_add, Nat.mul_one, pow_add]; ring
          _ = (3 * iterShortcut t y₀ + 1) ^ 3 *
                (y₀ ^ 3 * ∏ s ∈ oddStepSet y₀ t, (3 * iterShortcut s y₀ + 1) ^ 3) := by rw [hstep3, ih]
          _ = y₀ ^ 3 * ((3 * iterShortcut t y₀ + 1) ^ 3 *
                ∏ s ∈ oddStepSet y₀ t, (3 * iterShortcut s y₀ + 1) ^ 3) := by ring
      · have heven : iterShortcut t y₀ % 2 = 0 := by omega
        have hset : oddStepSet y₀ (t + 1) = oddStepSet y₀ t := by
          ext s; simp only [oddStepSet, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hs, hmod⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h | rfl
            · exact ⟨h, hmod⟩
            · simp [heven] at hmod
          · rintro ⟨hs, hmod⟩; exact ⟨Nat.lt_succ_of_lt hs, hmod⟩
        have hstep : 2 * shortcutStep (iterShortcut t y₀) = iterShortcut t y₀ := by
          unfold shortcutStep; simp only [heven, ↓reduceIte]; omega
        have hstep3 : 8 * (shortcutStep (iterShortcut t y₀)) ^ 3 = (iterShortcut t y₀) ^ 3 := by
          have : (2 * shortcutStep (iterShortcut t y₀)) ^ 3 = (iterShortcut t y₀) ^ 3 := by rw [hstep]
          linarith
        rw [hset]
        calc 2 ^ (3 * (t + 1)) * (shortcutStep (iterShortcut t y₀)) ^ 3 *
              ∏ s ∈ oddStepSet y₀ t, (iterShortcut s y₀) ^ 3
            = 2 ^ (3 * t) * (8 * (shortcutStep (iterShortcut t y₀)) ^ 3) *
                ∏ s ∈ oddStepSet y₀ t, (iterShortcut s y₀) ^ 3 := by
                rw [Nat.mul_add, Nat.mul_one, pow_add]; ring
          _ = 2 ^ (3 * t) * (iterShortcut t y₀) ^ 3 * ∏ s ∈ oddStepSet y₀ t, (iterShortcut s y₀) ^ 3 := by
                rw [hstep3]
          _ = y₀ ^ 3 * ∏ s ∈ oddStepSet y₀ t, (3 * iterShortcut s y₀ + 1) ^ 3 := ih

private lemma oddShell_prod_add_two_le (J : ℕ) (hJ : 1 ≤ J) :
    let shellJ := (Finset.Ico (2 ^ (J - 1)) (2 ^ J)).image (fun m => 2 * m + 1)
    ∏ n ∈ shellJ, (n + 2) ≤ 2 * ∏ n ∈ shellJ, n := by
  intro shellJ
  let a := 2 ^ (J - 1)
  let b := 2 ^ J
  have ha_pos : 1 ≤ a := Nat.one_le_pow _ 2 (by decide)
  have hb_eq : b = 2 * a := by
    dsimp [a, b]; conv_lhs => rw [show J = (J - 1) + 1 by omega, pow_succ']
  have hab : a < b := by omega
  have hb2 : 2 ≤ b := by omega
  have h1 : ∏ n ∈ shellJ, (n + 2) = ∏ m ∈ Finset.Ico a b, (2 * m + 3) := by
    dsimp [shellJ, a, b]; rw [Finset.prod_image]; intro m₁ _ m₂ _ h; dsimp only at h; omega
  have h2 : ∏ n ∈ shellJ, n = ∏ m ∈ Finset.Ico a b, (2 * m + 1) := by
    dsimp [shellJ, a, b]; rw [Finset.prod_image]; intro m₁ _ m₂ _ h; dsimp only at h; omega
  rw [h1, h2]
  have hL : ∏ m ∈ Finset.Ico a b, (2 * m + 3) =
      (2 * b + 1) * ∏ m ∈ Finset.Ico (a + 1) b, (2 * m + 1) := by
    have hsplit : Finset.Ico a b = insert (b - 1) (Finset.Ico a (b - 1)) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : b - 1 ∉ Finset.Ico a (b - 1) := by simp
    have hR : ∏ m ∈ Finset.Ico a (b - 1), (2 * m + 3) =
        ∏ m ∈ Finset.Ico (a + 1) b, (2 * m + 1) := by
      refine Finset.prod_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Ico] at hm ⊢; omega
      · intro m₁ _ m₂ _ h; omega
      · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; exact ⟨k - 1, by omega, by omega⟩
      · intro m _; ring
    rw [hsplit, Finset.prod_insert hnot, show 2 * (b - 1) + 3 = 2 * b + 1 by omega, hR]
  have hR : ∏ m ∈ Finset.Ico a b, (2 * m + 1) =
      (2 * a + 1) * ∏ m ∈ Finset.Ico (a + 1) b, (2 * m + 1) := by
    have hsplit : Finset.Ico a b = insert a (Finset.Ico (a + 1) b) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp)]
  rw [hL, hR]
  calc (2 * b + 1) * ∏ m ∈ Finset.Ico (a + 1) b, (2 * m + 1)
      ≤ 2 * (2 * a + 1) * ∏ m ∈ Finset.Ico (a + 1) b, (2 * m + 1) :=
        Nat.mul_le_mul_right _ (by omega)
    _ = 2 * ((2 * a + 1) * ∏ m ∈ Finset.Ico (a + 1) b, (2 * m + 1)) := by ring

theorem unbounded_valley_cycle_free_shell_carry_and_surplus_divergence :
    (∀ y₀ : ℕ, 1 ≤ y₀ → IsUnboundedStrictValley y₀ → ∀ K ΔJ : ℕ, 1 ≤ K → 1 ≤ ΔJ →
      2 ^ K ≤ y₀ → y₀ < 2 ^ (K + 1) →
      ∃ t_star : ℕ, 1 ≤ t_star ∧ 2 ^ (K + ΔJ) ≤ iterShortcut t_star y₀ ∧
        2 ^ (2 * ΔJ) * 2 ^ (3 * t_star) ≤
          8 * 3 ^ (3 * onesTotal t_star (fun k => iterShortcut k y₀ % 2 == 1))) ∧
    (∀ y₀ : ℕ, 1 ≤ y₀ → IsUnboundedStrictValley y₀ →
      ∀ M : ℕ, ∃ t : ℕ, 1 ≤ t ∧
        M * 2 ^ t < 3 ^ onesTotal t (fun k => iterShortcut k y₀ % 2 == 1)) := by
  have hfirst : ∀ y₀ K ΔJ : ℕ, 1 ≤ y₀ → IsUnboundedStrictValley y₀ → 1 ≤ K → 1 ≤ ΔJ →
      2 ^ K ≤ y₀ → y₀ < 2 ^ (K + 1) →
      ∃ t_star : ℕ, 1 ≤ t_star ∧ 2 ^ (K + ΔJ) ≤ iterShortcut t_star y₀ ∧
        2 ^ (2 * ΔJ) * 2 ^ (3 * t_star) ≤
          8 * 3 ^ (3 * onesTotal t_star (fun k => iterShortcut k y₀ % 2 == 1)) := by
    intro y₀ K ΔJ hy₀ hy_val hK hΔJ hlo hhi
    have hunb : ∀ B : ℕ, ∃ t : ℕ, B < iterShortcut t y₀ := hy_val.2.2.2
    have hinj := unbounded_orbit_injective hy₀ hunb
    have hex : ∃ t : ℕ, 2 ^ (K + ΔJ) ≤ iterShortcut t y₀ := by
      rcases hunb (2 ^ (K + ΔJ)) with ⟨t, ht⟩; exact ⟨t, ht.le⟩
    let t_star := Nat.find hex
    have ht_spec : 2 ^ (K + ΔJ) ≤ iterShortcut t_star y₀ := Nat.find_spec hex
    have ht_pos : 1 ≤ t_star := by
      by_contra h0
      have htz : t_star = 0 := by omega
      have : iterShortcut t_star y₀ = y₀ := by rw [htz]; simp [iterShortcut]
      have hpow : 2 ^ (K + 1) ≤ 2 ^ (K + ΔJ) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega
    let S_img := (oddStepSet y₀ t_star).image (fun s => iterShortcut s y₀)
    let oddShell : ℕ → Finset ℕ := fun J =>
      (Finset.Ico (2 ^ (J - 1)) (2 ^ J)).image (fun m => 2 * m + 1)
    let T_shell := (Finset.Ico K (K + ΔJ)).biUnion oddShell
    have hS_sub : S_img ⊆ T_shell := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨s, hs, rfl⟩
      simp only [oddStepSet, Finset.mem_filter, Finset.mem_range] at hs
      have hs_lt_hi : iterShortcut s y₀ < 2 ^ (K + ΔJ) := Nat.find_min hex hs.1 |> Nat.lt_of_not_ge
      have hs_ge_lo : 2 ^ K ≤ iterShortcut s y₀ := by
        cases s with
        | zero => exact hlo
        | succ s' => exact le_trans hlo (hy_val.2.2.1 (s' + 1) (by omega)).le
      let J := Nat.log 2 (iterShortcut s y₀)
      have hJ_lo : K ≤ J := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hs_ge_lo
      have hJ_hi : J < K + ΔJ := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr hs_lt_hi
      have h2J_le : 2 ^ J ≤ iterShortcut s y₀ := Nat.pow_log_le_self 2 (by omega)
      have hlt_2J1 : iterShortcut s y₀ < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
      have hodd_s : iterShortcut s y₀ % 2 = 1 := by simpa using hs.2
      have hpow_J : 2 ^ J = 2 * 2 ^ (J - 1) := by
        conv_lhs => rw [show J = (J - 1) + 1 by omega, pow_succ']
      have hpow_J1 : 2 ^ (J + 1) = 2 * 2 ^ J := pow_succ' 2 J
      refine Finset.mem_biUnion.mpr ⟨J, Finset.mem_Ico.mpr ⟨hJ_lo, hJ_hi⟩, Finset.mem_image.mpr
        ⟨iterShortcut s y₀ / 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩⟩
    have hT_prod : ∏ n ∈ T_shell, (n + 2) ≤ 2 ^ ΔJ * ∏ n ∈ T_shell, n := by
      have hdisj : Set.PairwiseDisjoint (Finset.Ico K (K + ΔJ) : Set ℕ) oddShell := by
        intro J₁ hJ₁ J₂ hJ₂ hne
        change Disjoint (oddShell J₁) (oddShell J₂)
        rw [Finset.disjoint_left]; intro n hn₁ hn₂
        rcases Finset.mem_image.mp hn₁ with ⟨m₁, hm₁, rfl⟩
        rcases Finset.mem_image.mp hn₂ with ⟨m₂, hm₂, heq⟩
        simp only [Finset.mem_coe, Finset.mem_Ico] at hJ₁ hJ₂
        simp only [Finset.mem_Ico] at hm₁ hm₂
        have h1 : 2 ^ J₁ = 2 * 2 ^ (J₁ - 1) := by
          conv_lhs => rw [show J₁ = (J₁ - 1) + 1 by omega, pow_succ']
        have h2 : 2 ^ J₂ = 2 * 2 ^ (J₂ - 1) := by
          conv_lhs => rw [show J₂ = (J₂ - 1) + 1 by omega, pow_succ']
        have hm_eq : m₁ = m₂ := by omega
        subst hm_eq
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hp : 2 ^ J₁ ≤ 2 ^ (J₂ - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          omega
        · have hp : 2 ^ J₂ ≤ 2 ^ (J₁ - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          omega
      rw [Finset.prod_biUnion hdisj, Finset.prod_biUnion hdisj]
      calc ∏ J ∈ Finset.Ico K (K + ΔJ), ∏ n ∈ oddShell J, (n + 2)
          ≤ ∏ J ∈ Finset.Ico K (K + ΔJ), (2 * ∏ n ∈ oddShell J, n) :=
            Finset.prod_le_prod fun J hJ =>
              oddShell_prod_add_two_le J (by have := (Finset.mem_Ico.mp hJ).1; omega)
        _ = (∏ _J ∈ Finset.Ico K (K + ΔJ), 2) * ∏ J ∈ Finset.Ico K (K + ΔJ), ∏ n ∈ oddShell J, n :=
            Finset.prod_mul_distrib
        _ = 2 ^ ΔJ * ∏ J ∈ Finset.Ico K (K + ΔJ), ∏ n ∈ oddShell J, n := by
            rw [Finset.prod_const, Nat.card_Ico, show K + ΔJ - K = ΔJ by omega]
    have hS_prod : ∏ n ∈ S_img, (n + 2) ≤ 2 ^ ΔJ * ∏ n ∈ S_img, n := by
      have hpos_rem : 0 < ∏ n ∈ T_shell \ S_img, n := Finset.prod_pos fun n hn => by
        have hmem := (Finset.mem_sdiff.mp hn).1
        rcases Finset.mem_biUnion.mp hmem with ⟨J, _, hJ⟩
        rcases Finset.mem_image.mp hJ with ⟨m, _, rfl⟩; omega
      have hmul_le : (∏ n ∈ T_shell \ S_img, n) * (∏ n ∈ S_img, (n + 2)) ≤
          (∏ n ∈ T_shell \ S_img, n) * (2 ^ ΔJ * ∏ n ∈ S_img, n) := by
        calc (∏ n ∈ T_shell \ S_img, n) * (∏ n ∈ S_img, (n + 2))
            ≤ (∏ n ∈ T_shell \ S_img, (n + 2)) * (∏ n ∈ S_img, (n + 2)) :=
              Nat.mul_le_mul_right _ (Finset.prod_le_prod fun n _ => Nat.le_add_right n 2)
          _ = ∏ n ∈ T_shell, (n + 2) := Finset.prod_sdiff hS_sub
          _ ≤ 2 ^ ΔJ * ∏ n ∈ T_shell, n := hT_prod
          _ = 2 ^ ΔJ * ((∏ n ∈ T_shell \ S_img, n) * (∏ n ∈ S_img, n)) := by rw [← Finset.prod_sdiff hS_sub]
          _ = (∏ n ∈ T_shell \ S_img, n) * (2 ^ ΔJ * ∏ n ∈ S_img, n) := by ring
      exact Nat.le_of_mul_le_mul_left hmul_le hpos_rem
    have himg_eq1 : ∏ s ∈ oddStepSet y₀ t_star, (iterShortcut s y₀ + 2) = ∏ n ∈ S_img, (n + 2) := by
      dsimp [S_img]; rw [Finset.prod_image]; intro s₁ _ s₂ _ h; exact hinj h
    have himg_eq2 : ∏ s ∈ oddStepSet y₀ t_star, iterShortcut s y₀ = ∏ n ∈ S_img, n := by
      dsimp [S_img]; rw [Finset.prod_image]; intro s₁ _ s₂ _ h; exact hinj h
    have hstep_n : ∀ s ∈ oddStepSet y₀ t_star,
        (3 * iterShortcut s y₀ + 1) ^ 3 ≤ 27 * (iterShortcut s y₀) ^ 2 * (iterShortcut s y₀ + 2) := by
      intro s hs
      have hs1 : 1 ≤ iterShortcut s y₀ := iterShortcut_pos hy₀ s
      nlinarith
    have hprod_3 : ∏ s ∈ oddStepSet y₀ t_star, (3 * iterShortcut s y₀ + 1) ^ 3 ≤
        3 ^ (3 * (oddStepSet y₀ t_star).card) * 2 ^ ΔJ *
          ∏ s ∈ oddStepSet y₀ t_star, (iterShortcut s y₀) ^ 3 := by
      calc ∏ s ∈ oddStepSet y₀ t_star, (3 * iterShortcut s y₀ + 1) ^ 3
          ≤ ∏ s ∈ oddStepSet y₀ t_star, (27 * (iterShortcut s y₀) ^ 2 * (iterShortcut s y₀ + 2)) :=
            Finset.prod_le_prod hstep_n
        _ = 27 ^ (oddStepSet y₀ t_star).card * (∏ s ∈ oddStepSet y₀ t_star, (iterShortcut s y₀) ^ 2) *
              (∏ s ∈ oddStepSet y₀ t_star, (iterShortcut s y₀ + 2)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const]
        _ ≤ 27 ^ (oddStepSet y₀ t_star).card * (∏ s ∈ oddStepSet y₀ t_star, (iterShortcut s y₀) ^ 2) *
              (2 ^ ΔJ * ∏ s ∈ oddStepSet y₀ t_star, iterShortcut s y₀) := by
            rw [himg_eq1, himg_eq2]; exact Nat.mul_le_mul_left _ hS_prod
        _ = 3 ^ (3 * (oddStepSet y₀ t_star).card) * 2 ^ ΔJ *
              ∏ s ∈ oddStepSet y₀ t_star, (iterShortcut s y₀) ^ 3 := by
            have h27 : 27 ^ (oddStepSet y₀ t_star).card = 3 ^ (3 * (oddStepSet y₀ t_star).card) := by
              rw [show (27 : ℕ) = 3 ^ 3 by decide, ← pow_mul]
            have hcub : (∏ s ∈ oddStepSet y₀ t_star, (iterShortcut s y₀) ^ 2) *
                (∏ s ∈ oddStepSet y₀ t_star, iterShortcut s y₀) =
                ∏ s ∈ oddStepSet y₀ t_star, (iterShortcut s y₀) ^ 3 := by
              rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun s _ => by ring
            rw [h27]; calc 3 ^ (3 * (oddStepSet y₀ t_star).card) *
                  (∏ s ∈ oddStepSet y₀ t_star, (iterShortcut s y₀) ^ 2) *
                  (2 ^ ΔJ * ∏ s ∈ oddStepSet y₀ t_star, iterShortcut s y₀)
                = 3 ^ (3 * (oddStepSet y₀ t_star).card) * 2 ^ ΔJ *
                    ((∏ s ∈ oddStepSet y₀ t_star, (iterShortcut s y₀) ^ 2) *
                      (∏ s ∈ oddStepSet y₀ t_star, iterShortcut s y₀)) := by ring
              _ = _ := by rw [hcub]
    have horb := orbit_cubed_product_eq y₀ t_star
    have hpos_p : 0 < ∏ s ∈ oddStepSet y₀ t_star, (iterShortcut s y₀) ^ 3 :=
      Finset.prod_pos fun s _ => pow_pos (iterShortcut_pos hy₀ s) 3
    have hmain_nat : 2 ^ (3 * t_star) * (iterShortcut t_star y₀) ^ 3 ≤
        y₀ ^ 3 * 3 ^ (3 * (oddStepSet y₀ t_star).card) * 2 ^ ΔJ := by
      have h1 : (2 ^ (3 * t_star) * (iterShortcut t_star y₀) ^ 3) *
            (∏ s ∈ oddStepSet y₀ t_star, (iterShortcut s y₀) ^ 3) ≤
          (y₀ ^ 3 * 3 ^ (3 * (oddStepSet y₀ t_star).card) * 2 ^ ΔJ) *
            (∏ s ∈ oddStepSet y₀ t_star, (iterShortcut s y₀) ^ 3) := by
        rw [horb]; exact le_trans (Nat.mul_le_mul_left _ hprod_3) (by ring_nf; exact le_refl _)
      exact Nat.le_of_mul_le_mul_right h1 hpos_p
    have ht3_lo : 2 ^ (3 * K + 3 * ΔJ) ≤ (iterShortcut t_star y₀) ^ 3 := by
      calc 2 ^ (3 * K + 3 * ΔJ) = (2 ^ (K + ΔJ)) ^ 3 := by rw [← pow_mul]; congr 1; ring
        _ ≤ (iterShortcut t_star y₀) ^ 3 := Nat.pow_le_pow_left ht_spec 3
    have hy3_lt : y₀ ^ 3 < 8 * 2 ^ (3 * K) := by
      calc y₀ ^ 3 < (2 ^ (K + 1)) ^ 3 := Nat.pow_lt_pow_left hhi (by decide)
        _ = 8 * 2 ^ (3 * K) := by rw [← pow_mul, show (K + 1) * 3 = 3 + 3 * K by ring, pow_add]; norm_num
    have hpow_split : 2 ^ (3 * K + ΔJ) * (2 ^ (2 * ΔJ) * 2 ^ (3 * t_star)) =
        2 ^ (3 * t_star) * 2 ^ (3 * K + 3 * ΔJ) := by
      have hp : 2 ^ (3 * K + ΔJ) * 2 ^ (2 * ΔJ) = 2 ^ (3 * K + 3 * ΔJ) := by
        rw [← pow_add]; congr 1; omega
      calc 2 ^ (3 * K + ΔJ) * (2 ^ (2 * ΔJ) * 2 ^ (3 * t_star))
          = (2 ^ (3 * K + ΔJ) * 2 ^ (2 * ΔJ)) * 2 ^ (3 * t_star) := by ring
        _ = 2 ^ (3 * t_star) * 2 ^ (3 * K + 3 * ΔJ) := by rw [hp]; ring
    have hmul_2K : 2 ^ (3 * K + ΔJ) * (2 ^ (2 * ΔJ) * 2 ^ (3 * t_star)) ≤
        2 ^ (3 * K + ΔJ) * (8 * 3 ^ (3 * (oddStepSet y₀ t_star).card)) := by
      calc 2 ^ (3 * K + ΔJ) * (2 ^ (2 * ΔJ) * 2 ^ (3 * t_star))
          = 2 ^ (3 * t_star) * 2 ^ (3 * K + 3 * ΔJ) := hpow_split
        _ ≤ 2 ^ (3 * t_star) * (iterShortcut t_star y₀) ^ 3 := Nat.mul_le_mul_left _ ht3_lo
        _ ≤ y₀ ^ 3 * 3 ^ (3 * (oddStepSet y₀ t_star).card) * 2 ^ ΔJ := hmain_nat
        _ ≤ (8 * 2 ^ (3 * K)) * 3 ^ (3 * (oddStepSet y₀ t_star).card) * 2 ^ ΔJ :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hy3_lt.le)
        _ = 2 ^ (3 * K + ΔJ) * (8 * 3 ^ (3 * (oddStepSet y₀ t_star).card)) := by
            rw [pow_add]; ring
    refine ⟨t_star, ht_pos, ht_spec, ?_⟩
    rw [← oddStepSet_card_eq]
    exact Nat.le_of_mul_le_mul_left hmul_2K (pow_pos (by decide : 0 < 2) (3 * K + ΔJ))
  refine ⟨fun y₀ hy₀ hy_val K ΔJ hK hΔJ hlo hhi => hfirst y₀ K ΔJ hy₀ hy_val hK hΔJ hlo hhi, ?_⟩
  intro y₀ hy₀ hy_val M
  have hlog_ge : 3 ≤ y₀ := (unbounded_orbit_tends_to_atTop_and_valley_mod4.2 y₀ hy₀ hy_val.2.2.1).1
  let K := Nat.log 2 y₀
  have hK1 : 1 ≤ K := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr (by omega)
  let ΔJ := 2 * (Nat.log 2 (M + 2) + 2) + 2
  rcases hfirst y₀ K ΔJ hy₀ hy_val hK1 (by omega) (Nat.pow_log_le_self 2 (by omega))
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) y₀) with ⟨t, ht1, _, hbound⟩
  refine ⟨t, ht1, ?_⟩
  have hM3 : 8 * M ^ 3 < 2 ^ (2 * ΔJ) := by
    have hM_lt : M + 2 < 2 ^ (Nat.log 2 (M + 2) + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
    have hpow : 8 * M ^ 3 < 2 ^ (4 * (Nat.log 2 (M + 2) + 2)) := by
      calc 8 * M ^ 3 < 8 * (2 ^ (Nat.log 2 (M + 2) + 1)) ^ 3 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega) (by decide)) (by decide)
        _ = 2 ^ (3 * Nat.log 2 (M + 2) + 6) := by
            rw [← pow_mul, show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]; congr 1; omega
        _ ≤ 2 ^ (4 * (Nat.log 2 (M + 2) + 2)) :=
            Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    exact lt_of_lt_of_le hpow (Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp [ΔJ]; omega))
  have h8lt : 8 * (M * 2 ^ t) ^ 3 <
      8 * (3 ^ onesTotal t (fun k => iterShortcut k y₀ % 2 == 1)) ^ 3 := by
    calc 8 * (M * 2 ^ t) ^ 3
        = (8 * M ^ 3) * 2 ^ (3 * t) := by rw [mul_pow, ← pow_mul]; ring_nf
      _ < 2 ^ (2 * ΔJ) * 2 ^ (3 * t) :=
          Nat.mul_lt_mul_of_pos_right hM3 (pow_pos (by decide : 0 < 2) (3 * t))
      _ ≤ 8 * 3 ^ (3 * onesTotal t (fun k => iterShortcut k y₀ % 2 == 1)) := hbound
      _ = 8 * (3 ^ onesTotal t (fun k => iterShortcut k y₀ % 2 == 1)) ^ 3 := by
          rw [← pow_mul, mul_comm 3 _]
  have h3M : (M * 2 ^ t) ^ 3 < (3 ^ onesTotal t (fun k => iterShortcut k y₀ % 2 == 1)) ^ 3 :=
    Nat.lt_of_mul_lt_mul_left h8lt
  by_contra hnot
  exact absurd h3M (Nat.not_lt.mpr (Nat.pow_le_pow_left (Nat.not_lt.mp hnot) 3))

/-! ## 3. Foil `F2` (`3x + 5`) Bounded Strict-Valley Contrast (`y₀ = 259`) -/

/-- One compressed shortcut step for the `3x + 5` map (`Foil F2`). -/
def shortcutStep5 (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 5) / 2

/-- Iterated `3x + 5` shortcut orbit starting from `n`. -/
def iterShortcut5 : ℕ → ℕ → ℕ
  | 0, n => n
  | t + 1, n => shortcutStep5 (iterShortcut5 t n)

/-- Count of odd steps `< t` along the `3x + 5` shortcut orbit of `y`. -/
def onesTotal5 (t y : ℕ) : ℕ :=
  ((Finset.range t).filter (fun k => iterShortcut5 k y % 2 == 1)).card

/-- Strict forever-valley property for the `3x + 5` shortcut orbit of `y₀`. -/
def IsStrictForeverValley5 (y₀ : ℕ) : Prop :=
  ∀ t : ℕ, 1 ≤ t → y₀ < iterShortcut5 t y₀

private lemma iterShortcut5_add (a b y : ℕ) :
    iterShortcut5 (a + b) y = iterShortcut5 a (iterShortcut5 b y) := by
  induction a with
  | zero => simp [iterShortcut5]
  | succ a ih => rw [Nat.succ_add, iterShortcut5, iterShortcut5, ih]

private lemma onesTotal5_add (a b y : ℕ) :
    onesTotal5 (b + a) y = onesTotal5 b y + onesTotal5 a (iterShortcut5 b y) := by
  unfold onesTotal5
  simp only [Finset.card_filter]
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [add_comm b k, iterShortcut5_add]

private lemma iterShortcut5_period667 (q r : ℕ) :
    iterShortcut5 (27 * q + r) 667 = iterShortcut5 r 667 := by
  have h27 : iterShortcut5 27 667 = 667 := by decide
  induction q generalizing r with
  | zero => simp
  | succ q ih =>
      rw [show 27 * (q + 1) + r = (27 * q + r) + 27 by ring, iterShortcut5_add, h27, ih r]

private lemma onesTotal5_period667 (q r : ℕ) :
    onesTotal5 (27 * q + r) 667 = 17 * q + onesTotal5 r 667 := by
  have h27 : iterShortcut5 27 667 = 667 := by decide
  have ho27 : onesTotal5 27 667 = 17 := by decide
  induction q with
  | zero => simp
  | succ q ih =>
      rw [show 27 * (q + 1) + r = 27 + (27 * q + r) by ring,
        onesTotal5_add (27 * q + r) 27 667, ho27, h27, ih]; ring

theorem foil_f2_three_x_plus_five_bounded_strict_valley_surplus_cap :
    2 ^ 8 ≤ 259 ∧ 259 < 2 ^ 9 ∧
    IsStrictForeverValley5 259 ∧
    (∀ t : ℕ, 1 ≤ t → 347 ≤ iterShortcut5 t 259 ∧ iterShortcut5 t 259 ≤ 5098) ∧
    iterShortcut5 5 259 = 667 ∧ iterShortcut5 27 667 = 667 ∧ onesTotal5 27 667 = 17 ∧
    (∀ t : ℕ, 3 ^ onesTotal5 t 259 ≤ 3 ^ 32 * 2 ^ t) := by
  have h5_eq : iterShortcut5 5 259 = 667 := by decide
  have h27_eq : iterShortcut5 27 667 = 667 := by decide
  have ho5_eq : onesTotal5 5 259 = 4 := by decide
  have ho27_eq : onesTotal5 27 667 = 17 := by decide
  have h3_17 : 3 ^ 17 < 2 ^ 27 := by decide
  have hpre_bd : ∀ t ∈ Finset.Icc 1 4, 347 ≤ iterShortcut5 t 259 ∧ iterShortcut5 t 259 ≤ 5098 := by decide
  have hcyc_bd : ∀ r ∈ Finset.range 27, 347 ≤ iterShortcut5 r 667 ∧ iterShortcut5 r 667 ≤ 5098 := by decide
  have hopre_bd : ∀ t ∈ Finset.range 5, onesTotal5 t 259 ≤ 32 := by decide
  have hocyc_bd : ∀ r ∈ Finset.range 27, onesTotal5 r 667 ≤ 27 := by decide
  have horb_bd : ∀ t : ℕ, 1 ≤ t → 347 ≤ iterShortcut5 t 259 ∧ iterShortcut5 t 259 ≤ 5098 := by
    intro t ht1
    rcases lt_or_ge t 5 with ht5 | ht5
    · exact hpre_bd t (Finset.mem_Icc.mpr ⟨ht1, by omega⟩)
    · let q := (t - 5) / 27
      let r := (t - 5) % 27
      have hr : r < 27 := Nat.mod_lt _ (by decide)
      have hdiv : t = (27 * q + r) + 5 := by
        have := Nat.div_add_mod (t - 5) 27; dsimp [q, r]; omega
      rw [hdiv, iterShortcut5_add, h5_eq, iterShortcut5_period667]
      exact hcyc_bd r (Finset.mem_range.mpr hr)
  refine ⟨by decide, by decide, fun t ht1 => by linarith [(horb_bd t ht1).1],
    horb_bd, h5_eq, h27_eq, ho27_eq, fun t => ?_⟩
  rcases lt_or_ge t 5 with ht5 | ht5
  · have hle32 := hopre_bd t (Finset.mem_range.mpr ht5)
    calc 3 ^ onesTotal5 t 259 ≤ 3 ^ 32 := Nat.pow_le_pow_right (by decide : 0 < 3) hle32
      _ ≤ 3 ^ 32 * 2 ^ t := Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < 2) t)
  · let q := (t - 5) / 27
    let r := (t - 5) % 27
    have hr : r < 27 := Nat.mod_lt _ (by decide)
    have hdiv : t = 5 + (27 * q + r) := by
      have := Nat.div_add_mod (t - 5) 27; dsimp [q, r]; omega
    have ho_eq : onesTotal5 t 259 = 4 + (17 * q + onesTotal5 r 667) := by
      rw [hdiv, onesTotal5_add, h5_eq, ho5_eq, onesTotal5_period667]
    have hrc := hocyc_bd r (Finset.mem_range.mpr hr)
    have ho_le : onesTotal5 t 259 ≤ 32 + 17 * q := by rw [ho_eq]; omega
    have hpow_q : (3 ^ 17) ^ q ≤ (2 ^ 27) ^ q := Nat.pow_le_pow_left h3_17.le q
    calc 3 ^ onesTotal5 t 259
        ≤ 3 ^ (32 + 17 * q) := Nat.pow_le_pow_right (by decide : 0 < 3) ho_le
      _ = 3 ^ 32 * (3 ^ 17) ^ q := by rw [pow_add, pow_mul]
      _ ≤ 3 ^ 32 * (2 ^ 27) ^ q := Nat.mul_le_mul_left _ hpow_q
      _ = 3 ^ 32 * 2 ^ (27 * q) := by rw [← pow_mul]
      _ ≤ 3 ^ 32 * 2 ^ t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

end CollatzAnalytic.UnboundedValleySurplusAndExpLock
