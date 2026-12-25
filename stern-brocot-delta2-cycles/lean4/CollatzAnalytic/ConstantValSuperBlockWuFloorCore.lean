/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.OnePairPillaiFinitenessBase
import CollatzAnalytic.ConstantValSuperBlockContractionBase

/-!
# Constant-Valuation Super-Block Upgrade of `#622` & All-`(L, M)` `1`-Pair Finiteness (`#632`)

Combines:
1. **Pillar 1 (`OnePairPillaiFinitenessBase`):** Unconditional effective finiteness of all
   `(1^L, 2^M)` `1`-pair `00`-free positive cycles for every `c ≥ 1` (contrasted with
   `3x + 5@23` and `3x - 1@5`).
2. **Pillar 2 (`superBlockCount`):** Upgrades `#622`'s `0`-axiom Wu-floor eliminations from
   shortcut run count `altRunCount` to period-2-collapsing `superBlockCount` (`≤ K`,
   `≤ c₀ log L / (log log L)^2`, `≤ c log L` for `c < 2 / log gammaSuper`), eliminating an
   explicit infinite Regime-B family (`L = 4M`, `altRunCount = 2M`, `superBlockCount = 2`).

Honest scope: still blocked at linear super-block count (`DE-0340` / `#622` steady-state
adversary floor); `collatz_conjecture_closed = false`.
-/

namespace CollatzAnalytic.ConstantValSuperBlockWuFloorCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.IterShortcutRunPairExtractionBase
open CollatzAnalytic.AperiodicReductionAndArbitraryKTelescopingCore
open CollatzAnalytic.BugeaudLaurentTwoAdicRatioBase
open CollatzAnalytic.BidirectionalTwoLogAltitudeContractionBase
open CollatzAnalytic.UnconditionalBlockCountWuFloorCore
open CollatzAnalytic.OnePairPillaiFinitenessBase
open CollatzAnalytic.ConstantValSuperBlockCounterBase
open CollatzAnalytic.ConstantValSuperBlockContractionBase

/-- **Unconditional Wu-Floor `superBlockCount` Lower Bound (`0` Axioms).** -/
theorem unconditional_wu_floor_superblock_lower_bound (C₉ : ℝ) (_hC9 : 0 < C₉) :
    ∃ L_wu : ℕ, 4 ≤ L_wu ∧ ∀ L : ℕ, L_wu ≤ L → ∀ x₀ : ℕ,
      3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
      IsStrictBallotWord L (shortcutParityWord x₀) →
      (2 / Real.log gammaSuper) *
          (Real.log (L : ℝ) -
            Real.log (42 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12))) - 5 ≤
        (superBlockCount L (shortcutParityWord x₀) : ℝ) := by
  set L_wu : ℕ := max 4 (Nat.ceil (C₉ / 3 + 2))
  refine ⟨L_wu, le_max_left _ _, fun L hL x₀ hwu hbal => ?_⟩
  obtain ⟨hx3, hx_odd, hu0⟩ := strict_ballot_seed_ge_three_and_u0_ge_two (by omega : 4 ≤ L) hbal
  have hx1 : 1 ≤ x₀ := by omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_g : 0 < Real.log gammaSuper := Real.log_pos (by linarith [gammaSuper_bounds.1])
  obtain ⟨k, hk_lo, hk_hi, _, _⟩ := run_pair_count_sandwich_altRunCount hx1 hx_odd (by omega : 1 ≤ L)
  have hmono_t : ∀ i j : ℕ, i ≤ j → valleyTime x₀ i ≤ valleyTime x₀ j := by
    intro i j hij; induction hij with
    | refl => rfl
    | @step m _ iht =>
        have hvt : valleyTime x₀ (m + 1) = valleyTime x₀ m + orbitRunU x₀ m + orbitRunR x₀ m := rfl
        exact iht.trans (by rw [hvt]; omega)
  have h3_le : ∀ m ≤ k, 3 ≤ valleyState x₀ m := fun m hm =>
    hx3.trans (strict_ballot_valleyState_ge_seed hx1 hx_odd hbal ((hmono_t m k hm).trans hk_lo))
  have hA0_le : orbitLogAlt x₀ 0 ≤ 11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) := by
    have hL_c : C₉ / 3 + 2 ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (C₉ / 3 + 2) ≤ L))
    have hx_bd : ((x₀ + 1 : ℕ) : ℝ) ≤ ((L + 2 : ℕ) : ℝ) ^ (11 : ℕ) := by
      have h1 : ((x₀ + 1 : ℕ) : ℝ) ≤ (C₉ / 3 + 1) * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) := by
        have h10 : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L + 1))
        push_cast at hwu h10 ⊢; rw [add_mul, one_mul]; linarith
      have h2 : (C₉ / 3 + 1) ≤ ((L + 2 : ℕ) : ℝ) := by push_cast; linarith
      have h3 : ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) ≤ ((L + 2 : ℕ) : ℝ) ^ (10 : ℕ) :=
        pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 10
      rw [show (11 : ℕ) = 1 + 10 by rfl, pow_add, pow_one]
      exact h1.trans (mul_le_mul h2 h3 (by positivity) (by positivity))
    unfold orbitLogAlt; change Real.log ((x₀ + 1 : ℕ) : ℝ) / Real.log 2 ≤ _
    have hlg := Real.log_le_log (by positivity) hx_bd
    rw [Real.log_pow, show ((11 : ℕ) : ℝ) = 11 by norm_num] at hlg
    rw [show 11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) = (11 * Real.log ((L + 2 : ℕ) : ℝ)) / Real.log 2 by ring]
    exact div_le_div_of_nonneg_right hlg hlog2_pos.le
  set M := (countAsc x₀ (k + 1) + 1) / 2
  have htb := time_from_asc_bound_upto_k hx1 hx_odd h3_le (k + 1) 0 (by omega) (by omega) hu0
  simp only [show valleyTime x₀ 0 = 0 from rfl, tsub_zero, show countAsc x₀ 0 = 0 from rfl] at htb
  set A0_bd : ℝ := 11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12
  have hA0_bd_pos : 0 < A0_bd := by
    have : 0 ≤ Real.log ((L + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L + 2))
    dsimp only [A0_bd]; positivity
  have hL_le : (L : ℝ) ≤ 42 * A0_bd * gammaSuper ^ (2 * M) := by
    have h1 : (L : ℝ) ≤ (valleyTime x₀ (k + 1) : ℝ) := by exact_mod_cast hk_hi.le
    have hgp_nn : 0 ≤ gammaSuper ^ (2 * M) := pow_nonneg (by linarith [gammaSuper_bounds.1]) _
    have htb' : (valleyTime x₀ (k + 1) : ℝ) ≤ 42 * (gammaSuper ^ (2 * M) - 1) * (orbitLogAlt x₀ 0 + 12) := htb
    have hgp1 : (1 : ℝ) ≤ gammaSuper ^ (2 * M) := one_le_pow₀ (by linarith [gammaSuper_bounds.1])
    nlinarith only [h1, htb', hA0_le, hA0_bd_pos, hgp_nn, hgp1]
  have hlg := Real.log_le_log (by exact_mod_cast (by omega : 0 < L)) hL_le
  rw [Real.log_mul (by positivity) (pow_ne_zero _ (by linarith [gammaSuper_bounds.1])), Real.log_pow] at hlg
  have hsand := (two_mul_countAsc_le_superBlockCount hx1 hx_odd (by omega : 4 ≤ L) hk_lo).2
  have h2M_half : ((2 * M : ℕ) : ℝ) ≤ (superBlockCount L (shortcutParityWord x₀) : ℝ) / 2 + 5 / 2 := by
    have hnat : 2 * (2 * M) ≤ superBlockCount L (shortcutParityWord x₀) + 5 := by dsimp only [M]; omega
    have hr : (2 : ℝ) * ((2 * M : ℕ) : ℝ) ≤ (superBlockCount L (shortcutParityWord x₀) : ℝ) + 5 := by exact_mod_cast hnat
    linarith
  have hlog_div : (Real.log (L : ℝ) - Real.log (42 * A0_bd)) / Real.log gammaSuper ≤ ((2 * M : ℕ) : ℝ) := by
    rw [div_le_iff₀ hlog_g]; linarith
  have hmul2 := mul_le_mul_of_nonneg_left (hlog_div.trans h2M_half) (by norm_num : (0 : ℝ) ≤ 2)
  rw [show 2 * ((Real.log (L : ℝ) - Real.log (42 * A0_bd)) / Real.log gammaSuper) =
      (2 / Real.log gammaSuper) * (Real.log (L : ℝ) - Real.log (42 * A0_bd)) by ring] at hmul2
  linarith

private lemma log_wu_super_overhead_le_delta_log {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      Real.log (42 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12)) + (5 / 2) * Real.log gammaSuper ≤
        δ * Real.log (L : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_g_le1 : Real.log gammaSuper ≤ 1 := by
    have : gammaSuper ≤ 2 := by linarith [gammaSuper_bounds.2.2.1, log2_3_tight_bounds_bi.2]
    exact (Real.log_le_log (by linarith [gammaSuper_bounds.1]) this).trans (by linarith [Real.log_two_lt_d9])
  set T : ℝ := max 4 ((112 / δ) ^ 2)
  set L₀ : ℕ := max 4 (Nat.ceil (Real.exp T))
  refine ⟨L₀, le_max_left _ _, fun L hL => ?_⟩
  have hL_ge : Real.exp T ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (Real.exp T) ≤ L))
  have ht_ge : T ≤ Real.log (L : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hL_ge; rwa [Real.log_exp] at this
  set t := Real.log (L : ℝ)
  have ht4 : 4 ≤ t := (le_max_left _ _).trans ht_ge
  have harg_le : 42 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12) ≤ 2500 * t := by
    have hL4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 4 ≤ L)
    have hlogL2 : Real.log ((L + 2 : ℕ) : ℝ) ≤ 2 * t := by
      have := Real.log_le_log (by positivity) (by push_cast; nlinarith : ((L + 2 : ℕ) : ℝ) ≤ (L : ℝ) ^ 2)
      rwa [Real.log_pow] at this
    have : Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2 ≤ 4 * t := by
      rw [div_le_iff₀ hlog2_pos]; nlinarith [Real.log_two_gt_d9]
    nlinarith
  have hlog_bd : Real.log (42 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12)) ≤ 100 * Real.sqrt t := by
    have hp : 0 < 42 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12) := by
      have : 0 ≤ Real.log ((L + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L + 2))
      positivity
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
    have h2 : Real.log (42 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12)) =
        2 * Real.log (Real.sqrt (42 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12))) := by
      have hsq := Real.sq_sqrt hp.le
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow]; congr 1; push_cast at hsq ⊢; exact hsq.symm
    have h3 : Real.sqrt (42 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12)) ≤ 50 * Real.sqrt t := by
      rw [show 50 * Real.sqrt t = Real.sqrt (2500 * t) by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 2500 = 50 by
          rw [show (2500 : ℝ) = 50 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
      exact Real.sqrt_le_sqrt harg_le
    linarith
  have hst_ge1 : 1 ≤ Real.sqrt t := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have h112 : 112 / δ ≤ Real.sqrt t := by
    rw [Real.le_sqrt (by positivity) (by linarith)]; exact (le_max_right _ _).trans ht_ge
  have hmul : 112 * Real.sqrt t ≤ δ * t := by
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀' hδ).mp h112) (Real.sqrt_nonneg t)
    rwa [mul_assoc, show Real.sqrt t * Real.sqrt t = t from Real.mul_self_sqrt (by linarith)] at h
  linarith

/-- **Super-Block Elimination Corollary 1 (`0` Axioms):** `superBlockCount ≤ c * log L`. -/
theorem unconditional_log_superblock_elimination_below_2_over_log_gammaSuper
    (C₉ : ℝ) (hC9 : 0 < C₉) (c : ℝ) (hc : c < 2 / Real.log gammaSuper) :
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ x₀ : ℕ,
      3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
      IsStrictBallotWord L (shortcutParityWord x₀) →
      ¬ ((superBlockCount L (shortcutParityWord x₀) : ℝ) ≤ c * Real.log (L : ℝ)) := by
  have hlog_g : 0 < Real.log gammaSuper := Real.log_pos (by linarith [gammaSuper_bounds.1])
  set δ : ℝ := (2 / Real.log gammaSuper - c) * Real.log gammaSuper / 4
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨L_wu, _, hwu_bd⟩ := unconditional_wu_floor_superblock_lower_bound C₉ hC9
  obtain ⟨L_ov, _, hov_bd⟩ := log_wu_super_overhead_le_delta_log hδ
  refine ⟨max L_wu L_ov, by omega, fun L hL x₀ hwu hbal hle => ?_⟩
  have h1 := hwu_bd L (le_trans (le_max_left _ _) hL) x₀ hwu hbal
  have h2 := hov_bd L (le_trans (le_max_right _ _) hL)
  have h3 := mul_le_mul_of_nonneg_left h2 (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hlog_g.le)
  have h4 : (2 / Real.log gammaSuper) * (δ * Real.log (L : ℝ)) =
      (2 / Real.log gammaSuper - c) * Real.log (L : ℝ) / 2 := by
    dsimp only [δ]; field_simp [hlog_g.ne']; ring
  have h5 : (2 / Real.log gammaSuper) * ((5 / 2) * Real.log gammaSuper) = 5 := by
    field_simp [hlog_g.ne']
  have hpos_logL : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  have hstrict : 0 < (2 / Real.log gammaSuper - c) * Real.log (L : ℝ) := mul_pos (sub_pos.mpr hc) hpos_logL
  rw [mul_sub] at h1; rw [mul_add, h5] at h3; rw [sub_mul] at h4 hstrict
  linarith [h1, h3, h4, hle, hstrict]

/-- **Super-Block Elimination Corollary 2 (`0` Axioms):** `superBlockCount ≤ c₀ log L / (log log L)^2`. -/
theorem unconditional_sublog_superblock_elimination_c0
    (C₉ : ℝ) (hC9 : 0 < C₉) (c₀ : ℝ) (hc0 : 0 < c₀) :
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ x₀ : ℕ,
      3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
      IsStrictBallotWord L (shortcutParityWord x₀) →
      ¬ ((superBlockCount L (shortcutParityWord x₀) : ℝ) ≤
          c₀ * Real.log (L : ℝ) / (Real.log (Real.log (L : ℝ))) ^ 2) := by
  obtain ⟨L_log, _, hlog_el⟩ :=
    unconditional_log_superblock_elimination_below_2_over_log_gammaSuper C₉ hC9 1 (by
      have hlg_lt : Real.log gammaSuper < 1 := by
        have : gammaSuper ≤ 2 := by linarith [gammaSuper_bounds.2.2.1, log2_3_tight_bounds_bi.2]
        exact lt_of_le_of_lt (Real.log_le_log (by linarith [gammaSuper_bounds.1]) this) (by linarith [Real.log_two_lt_d9])
      rw [lt_div_iff₀ (Real.log_pos (by linarith [gammaSuper_bounds.1]))]; linarith)
  set L₀ : ℕ := max L_log (Nat.ceil (Real.exp (Real.exp (Real.sqrt c₀ + 1))))
  refine ⟨L₀, by omega, fun L hL x₀ hwu hbal hle => ?_⟩
  have hL_ge : Real.exp (Real.exp (Real.sqrt c₀ + 1)) ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil _ ≤ L))
  have hll : Real.sqrt c₀ + 1 ≤ Real.log (Real.log (L : ℝ)) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hL_ge; rw [Real.log_exp] at h1
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hc0_le : c₀ ≤ (Real.log (Real.log (L : ℝ))) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith : Real.sqrt c₀ ≤ Real.log (Real.log (L : ℝ))) 2
    rwa [Real.sq_sqrt hc0.le] at this
  have hlog_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hfrac : c₀ * Real.log (L : ℝ) / (Real.log (Real.log (L : ℝ))) ^ 2 ≤ 1 * Real.log (L : ℝ) := by
    rw [div_le_iff₀ (by nlinarith [Real.sqrt_nonneg c₀])]; nlinarith
  exact hlog_el L (le_trans (le_max_left _ _) hL) x₀ hwu hbal (hle.trans hfrac)

/-- **Super-Block Elimination Corollary 3 (`0` Axioms):** `superBlockCount ≤ K`. -/
theorem unconditional_bounded_superblock_elimination
    (C₉ : ℝ) (hC9 : 0 < C₉) (K : ℕ) :
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ x₀ : ℕ,
      3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
      IsStrictBallotWord L (shortcutParityWord x₀) →
      ¬ (superBlockCount L (shortcutParityWord x₀) ≤ K) := by
  obtain ⟨L_log, _, hlog_el⟩ :=
    unconditional_log_superblock_elimination_below_2_over_log_gammaSuper C₉ hC9 1 (by
      have hlg_lt : Real.log gammaSuper < 1 := by
        have : gammaSuper ≤ 2 := by linarith [gammaSuper_bounds.2.2.1, log2_3_tight_bounds_bi.2]
        exact lt_of_le_of_lt (Real.log_le_log (by linarith [gammaSuper_bounds.1]) this) (by linarith [Real.log_two_lt_d9])
      rw [lt_div_iff₀ (Real.log_pos (by linarith [gammaSuper_bounds.1]))]; linarith)
  set L₀ : ℕ := max L_log (Nat.ceil (Real.exp (K : ℝ)))
  refine ⟨L₀, by omega, fun L hL x₀ hwu hbal hle => ?_⟩
  have hK_le : (K : ℝ) ≤ 1 * Real.log (L : ℝ) := by
    have h1 : Real.exp (K : ℝ) ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil _ ≤ L))
    have := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at this; linarith
  exact hlog_el L (le_trans (le_max_left _ _) hL) x₀ hwu hbal
    ((by exact_mod_cast hle : (superBlockCount L (shortcutParityWord x₀) : ℝ) ≤ (K : ℝ)).trans hK_le)

/-- **Principal `#632` Bundle (`0` Axioms, Honest Non-Closure):**
All-`(L, M)` `1`-pair `00`-free positive cycle effective finiteness for all `c ≥ 1`, paired with
the constant-valuation `superBlockCount` upgrade of `#622` (eliminating an infinite Regime-B
family with `altRunCount = 2M` and `superBlockCount = 2`), `#622`'s steady-state adversary floor,
and explicit `collatz_conjecture_closed = false`. -/
theorem one_pair_pillai_finiteness_and_constant_val_superblock_wu_floor_core :
    ((∀ c : ℤ, 1 ≤ c → {p : ℕ × ℕ × ℤ | IsPosOnePairZeroZeroFreeCycle c p}.Finite) ∧
      IsPosOnePairZeroZeroFreeCycle 5 (1, 2, 23) ∧
      IsPosOnePairZeroZeroFreeCycle (-1) (1, 1, 5)) ∧
    (∀ L w, superBlockCount L w ≤ 2 * altRunCount L w) ∧
    (∀ M : ℕ, 1 ≤ M → ∃ x₀ : ℕ, 1 ≤ x₀ ∧ x₀ % 2 = 1 ∧
      IsStrictBallotWord (4 * M) (shortcutParityWord x₀) ∧
      altRunCount (4 * M) (shortcutParityWord x₀) = 2 * M ∧
      superBlockCount (4 * M) (shortcutParityWord x₀) = 2) ∧
    ((3 / 2 : ℝ) < gammaSuper ∧ gammaSuper < Real.log 3 / Real.log 2 ∧
      2 / Real.log (Real.log 3 / Real.log 2) < 2 / Real.log gammaSuper) ∧
    (∃ C₉ : ℝ, 0 < C₉ ∧
      (∀ c : ℝ, c < 2 / Real.log gammaSuper → ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ x₀ : ℕ,
        3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
        IsStrictBallotWord L (shortcutParityWord x₀) →
        ¬ ((superBlockCount L (shortcutParityWord x₀) : ℝ) ≤ c * Real.log (L : ℝ))) ∧
      (∀ c₀ : ℝ, 0 < c₀ → ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ x₀ : ℕ,
        3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
        IsStrictBallotWord L (shortcutParityWord x₀) →
        ¬ ((superBlockCount L (shortcutParityWord x₀) : ℝ) ≤
            c₀ * Real.log (L : ℝ) / (Real.log (Real.log (L : ℝ))) ^ 2)) ∧
      (∀ K : ℕ, ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ x₀ : ℕ,
        3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
        IsStrictBallotWord L (shortcutParityWord x₀) →
        ¬ (superBlockCount L (shortcutParityWord x₀) ≤ K))) ∧
    (let α : ℝ := Real.log 3 / Real.log 2
     let η_ss : ℝ := 16 / 1000000000
     let γ_ss : ℝ := α - (α - 1) * η_ss
     (3 / 2 : ℝ) < γ_ss ∧ γ_ss < α ∧
     ∀ A₀ : ℝ, 0 < A₀ → ∀ j : ℕ,
       let A_j : ℝ := γ_ss ^ j * A₀
       let A_n : ℝ := γ_ss ^ (j + 1) * A₀
       let u_j : ℝ := (1 - η_ss) * A_j
       let u_n : ℝ := (1 - η_ss) * A_n
       let H₂ : ℝ := η_ss * A_j
       let H₃ : ℝ := (η_ss / α) * A_n
       u_n ≤ (C_BL : ℝ) * H₂ * (Real.log (max (u_j / H₂) 4)) ^ 2 ∧
       u_j ≤ H₃ + (CollatzAnalytic.BugeaudLaurentThreeAdicRatioBase.C_BL3 : ℝ) * H₃ *
         (Real.log (max (u_n / H₃) 4)) ^ 2) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  obtain ⟨C₉, hC9, _⟩ := wu_horizon_aperiodic_strict_ballot_collatz_reduction
  have ⟨h1, _, h3, _, h5⟩ := gammaSuper_bounds
  exact ⟨all_onePair_zeroZeroFree_pos_cycles_finite_and_sharp,
    superBlockCount_le_two_mul_altRunCount,
    regime_b_infinite_family_linear_altRun_const_superBlock,
    ⟨h1, h3, h5⟩,
    ⟨C₉, hC9,
      unconditional_log_superblock_elimination_below_2_over_log_gammaSuper C₉ hC9,
      unconditional_sublog_superblock_elimination_c0 C₉ hC9,
      unconditional_bounded_superblock_elimination C₉ hC9⟩,
    side_b_pairwise_two_log_steady_state_adversary_floor,
    ⟨false, rfl⟩⟩

end

end CollatzAnalytic.ConstantValSuperBlockWuFloorCore

/- APAF Bioinformatics | ConstantValSuperBlockWuFloorCore.lean | Approved | 2026-12-24 -/
