/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AscRunSeparationFamilyBase
import CollatzAnalytic.ConstantValSuperBlockWuFloorCore
import CollatzAnalytic.PeriodicPairFinitenessAndWall2BridgeCore

/-!
# All-`u=1`-Glide `ascRunCount` Wu-Floor Upgrade & Wall-2 `#541` Bridge (`#635`)

Combines `AscRunSeparationFamilyBase` (`ascRunCount`, domination, and infinite separation family
`1^(4M) (10 100)^M`) with `#632`'s `time_from_asc_bound_upto_k` and `#541`/`#633`'s Wall-2
strict-ballot suffix-minimum cone (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides; `collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.AscRunAllGlideWuFloorAndWall2Core

noncomputable section

open scoped BigOperators Classical
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.IterShortcutRunPairExtractionBase
open CollatzAnalytic.AperiodicReductionAndArbitraryKTelescopingCore
open CollatzAnalytic.BugeaudLaurentTwoAdicRatioBase
open CollatzAnalytic.BidirectionalTwoLogAltitudeContractionBase
open CollatzAnalytic.UnconditionalBlockCountWuFloorCore
open CollatzAnalytic.ConstantValSuperBlockCounterBase
open CollatzAnalytic.ConstantValSuperBlockContractionBase
open CollatzAnalytic.ConstantValSuperBlockWuFloorCore
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.SupercriticalConeSeriesSandwichAndParityFreeABCCore
open CollatzAnalytic.ExponentialBallotHorizonAndSuffixRepulsionCore
open CollatzAnalytic.PeriodicPairFinitenessAndWall2BridgeCore
open CollatzAnalytic.AscRunSeparationFamilyBase

/-! ## 1. Ascending-Valley Injection (`countAsc ≤ ascRunCount + 1`) -/

private lemma parity_at_valley_time {x₀ j : ℕ} (hx₀_pos : 1 ≤ x₀) (hx₀_odd : x₀ % 2 = 1) :
    shortcutParityWord x₀ (valleyTime x₀ j) = true ∧
    shortcutParityWord x₀ (valleyTime x₀ j + 1) = decide (2 ≤ orbitRunU x₀ j) ∧
    (valleyTime x₀ j = 0 ∨ shortcutParityWord x₀ (valleyTime x₀ j - 1) = false) := by
  have hsp := valleyState_spec hx₀_pos hx₀_odd j
  have hv_odd : valleyState x₀ j % 2 = 1 := hsp.2.1
  have hvt_eq : iterShortcut (valleyTime x₀ j) x₀ = valleyState x₀ j := hsp.2.2.1
  have hu_ge1 : 1 ≤ orbitRunU x₀ j := hsp.2.2.2.2.1
  have hr_ge1 : 1 ≤ orbitRunR x₀ j := hsp.2.2.2.2.2.1
  have hq_ge1 : 1 ≤ orbitRunQ x₀ j := hsp.2.2.2.2.2.2.1
  have hq_odd : orbitRunQ x₀ j % 2 = 1 := hsp.2.2.2.2.2.2.2.1
  have hq_eq : valleyState x₀ j + 1 = 2 ^ orbitRunU x₀ j * orbitRunQ x₀ j :=
    hsp.2.2.2.2.2.2.2.2.1
  have hw0 : shortcutParityWord x₀ (valleyTime x₀ j) = true := by
    unfold shortcutParityWord; rw [hvt_eq]; simp [hv_odd]
  have hw1 : shortcutParityWord x₀ (valleyTime x₀ j + 1) = decide (2 ≤ orbitRunU x₀ j) := by
    unfold shortcutParityWord
    rw [iterShortcut_add, hvt_eq]
    change (shortcutStep (valleyState x₀ j) % 2 == 1) = _
    have hsc : shortcutStep (valleyState x₀ j) =
        3 * 2 ^ (orbitRunU x₀ j - 1) * orbitRunQ x₀ j - 1 := by
      have hne : valleyState x₀ j % 2 ≠ 0 := by omega
      simp only [shortcutStep, hne, ↓reduceIte]
      have h2 : 2 ^ orbitRunU x₀ j = 2 * 2 ^ (orbitRunU x₀ j - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hu_ge1]
      have h1 : 1 ≤ 2 ^ (orbitRunU x₀ j - 1) * orbitRunQ x₀ j :=
        Nat.mul_pos Nat.one_le_two_pow hq_ge1
      rw [h2, mul_assoc] at hq_eq
      have hx_eq : valleyState x₀ j = 2 * (2 ^ (orbitRunU x₀ j - 1) * orbitRunQ x₀ j) - 1 := by omega
      have h3m : 3 * (2 ^ (orbitRunU x₀ j - 1) * orbitRunQ x₀ j) =
          3 * 2 ^ (orbitRunU x₀ j - 1) * orbitRunQ x₀ j := by ring
      rw [hx_eq]; omega
    rw [hsc]
    by_cases hu2 : 2 ≤ orbitRunU x₀ j
    · simp only [hu2, decide_true]
      rcases dvd_pow_self 2 (by omega : orbitRunU x₀ j - 1 ≠ 0) with ⟨m, hm⟩
      have hm_pos : 1 ≤ m * orbitRunQ x₀ j :=
        Nat.mul_pos (by have : 1 ≤ 2 ^ (orbitRunU x₀ j - 1) := Nat.one_le_two_pow; omega) hq_ge1
      rw [hm]; simp only [beq_iff_eq]
      rw [show 3 * (2 * m) * orbitRunQ x₀ j = 2 * (3 * (m * orbitRunQ x₀ j)) by ring]
      omega
    · simp only [hu2, decide_false]
      have hu1 : orbitRunU x₀ j = 1 := by omega
      rw [hu1, Nat.sub_self, pow_zero, mul_one]; simp only [beq_eq_false_iff_ne, ne_eq]; omega
  refine ⟨hw0, hw1, ?_⟩
  cases j with
  | zero => left; rfl
  | succ i =>
      right
      have hvt : valleyTime x₀ (i + 1) = valleyTime x₀ i + orbitRunU x₀ i + orbitRunR x₀ i := rfl
      have hsp_i := valleyState_spec hx₀_pos hx₀_odd i
      have hvt_i : iterShortcut (valleyTime x₀ i) x₀ = valleyState x₀ i := hsp_i.2.2.1
      have hr_i : 1 ≤ orbitRunR x₀ i := hsp_i.2.2.2.2.2.1
      have hst := runPair_step_spec hsp_i.1 hsp_i.2.1
      have hfull : iterShortcut (orbitRunU x₀ i + orbitRunR x₀ i) (valleyState x₀ i) =
          valleyState x₀ (i + 1) := hst.2.2.2.2.2.2.2.2.1
      have hlast_odd : iterShortcut (orbitRunU x₀ i) (valleyState x₀ i) =
          2 ^ orbitRunR x₀ i * valleyState x₀ (i + 1) := by
        have hstep_ones : ∀ (k v w : ℕ), k ≤ v → 1 ≤ w →
            iterShortcut k (2 ^ v * w - 1) = 2 ^ (v - k) * (3 ^ k * w) - 1 := by
          intro k; induction k with
          | zero => intro v w _ _; simp [iterShortcut]
          | succ k ih =>
              intro v w hk hw
              have h2 : 2 ^ v * w = 2 * (2 ^ (v - 1) * w) := by
                calc 2 ^ v * w = 2 ^ ((v - 1) + 1) * w := by congr 2; omega
                  _ = 2 * (2 ^ (v - 1) * w) := by rw [pow_succ']; ring
              have hp : 1 ≤ 2 ^ (v - 1) * w := Nat.mul_pos Nat.one_le_two_pow hw
              have hsc : shortcutStep (2 ^ v * w - 1) = 2 ^ (v - 1) * (3 * w) - 1 := by
                simp only [shortcutStep, h2, show (2 * (2 ^ (v - 1) * w) - 1) % 2 ≠ 0 by omega, ↓reduceIte]
                rw [show 2 ^ (v - 1) * (3 * w) = 3 * (2 ^ (v - 1) * w) by ring]; omega
              rw [show k + 1 = 1 + k by omega, iterShortcut_add]
              change iterShortcut k (shortcutStep (2 ^ v * w - 1)) = _
              rw [hsc, ih (v - 1) (3 * w) (by omega) (by omega)]
              rw [show 1 + k = k + 1 by omega, show v - 1 - k = v - (k + 1) by omega,
                  show 3 ^ k * (3 * w) = 3 ^ (k + 1) * w by rw [pow_succ']; ring]
        have hq_i : valleyState x₀ i + 1 = 2 ^ orbitRunU x₀ i * orbitRunQ x₀ i :=
          hsp_i.2.2.2.2.2.2.2.2.1
        have hv_eq : valleyState x₀ i = 2 ^ orbitRunU x₀ i * orbitRunQ x₀ i - 1 := by omega
        rw [hv_eq, hstep_ones _ _ _ le_rfl hsp_i.2.2.2.2.2.2.1, Nat.sub_self, pow_zero, one_mul]
        exact hst.2.2.2.2.2.2.2.1
      have hiter2 : ∀ a b y : ℕ, a ≤ b → iterShortcut a (2 ^ b * y) = 2 ^ (b - a) * y := by
        intro a b y hab; induction a with
        | zero => simp [iterShortcut]
        | succ a ih =>
            rw [iterShortcut_succ_right, ih (by omega)]
            have hev : (2 ^ (b - a) * y) % 2 = 0 :=
              Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) y)
            unfold shortcutStep; simp only [hev, ↓reduceIte]
            rw [show 2 ^ (b - a) = 2 ^ (b - (a + 1)) * 2 by
              rw [← pow_succ, show b - (a + 1) + 1 = b - a by omega],
              mul_right_comm, Nat.mul_div_cancel _ (by decide)]
      have hstep_prev : iterShortcut (valleyTime x₀ (i + 1) - 1) x₀ =
          2 * valleyState x₀ (i + 1) := by
        have heq_t : valleyTime x₀ (i + 1) - 1 =
            (valleyTime x₀ i + orbitRunU x₀ i) + (orbitRunR x₀ i - 1) := by rw [hvt]; omega
        rw [heq_t, iterShortcut_add, iterShortcut_add, hvt_i, hlast_odd,
          hiter2 (orbitRunR x₀ i - 1) (orbitRunR x₀ i) (valleyState x₀ (i + 1)) (by omega),
          show orbitRunR x₀ i - (orbitRunR x₀ i - 1) = 1 by omega, pow_one]
      unfold shortcutParityWord; rw [hstep_prev]; simp

/-- **Exact Ascending-Valley Bound (`countAsc ≤ ascRunCount + 1`, `0` Axioms).** -/
theorem countAsc_le_ascRunCount_add_one {x₀ L k : ℕ}
    (hx₀_pos : 1 ≤ x₀) (hx₀_odd : x₀ % 2 = 1) (hk_lo : valleyTime x₀ k ≤ L) :
    countAsc x₀ (k + 1) ≤ ascRunCount L (shortcutParityWord x₀) + 1 := by
  have hmono : StrictMono (valleyTime x₀) := strictMono_nat_of_lt_succ fun j => by
    have hsp := valleyState_spec hx₀_pos hx₀_odd j
    have hvt : valleyTime x₀ (j + 1) = valleyTime x₀ j + orbitRunU x₀ j + orbitRunR x₀ j := rfl
    have := hsp.2.2.2.2.1; have := hsp.2.2.2.2.2.1; omega
  have hsplit : countAsc x₀ (k + 1) ≤ countAsc x₀ k + 1 := by
    unfold countAsc
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs <;> simp [Finset.card_insert_of_notMem] <;> omega
  have hinj : countAsc x₀ k ≤ ascRunCount L (shortcutParityWord x₀) := by
    unfold countAsc ascRunCount
    refine Finset.card_le_card_of_injOn (fun j => valleyTime x₀ j) ?_ ?_
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
      have hsp := valleyState_spec hx₀_pos hx₀_odd j
      have hvt_le : valleyTime x₀ (j + 1) ≤ L := (hmono.monotone (by omega : j + 1 ≤ k)).trans hk_lo
      have hvt_eq : valleyTime x₀ (j + 1) = valleyTime x₀ j + orbitRunU x₀ j + orbitRunR x₀ j := rfl
      have hpar := parity_at_valley_time hx₀_pos hx₀_odd (j := j)
      have hu2 : 2 ≤ orbitRunU x₀ j := hj.2
      have hr1 : 1 ≤ orbitRunR x₀ j := hsp.2.2.2.2.2.1
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      refine ⟨by dsimp only; omega, hpar.1, ?_, hpar.2.2⟩
      rw [hpar.2.1]; simp [hu2]
    · intro a _ b _ heq; exact hmono.injective heq
  omega

/-! ## 2. Unconditional `0`-Axiom Wu-Floor `ascRunCount` Elimination & Wall-2 `#541` Bridge -/

/-- **Unconditional Wu-Floor `ascRunCount` Lower Bound (`0` Axioms).** -/
theorem unconditional_wu_floor_ascRun_lower_bound (C₉ : ℝ) (_hC9 : 0 < C₉) :
    ∃ L_wu : ℕ, 4 ≤ L_wu ∧ ∀ L : ℕ, L_wu ≤ L → ∀ x₀ : ℕ,
      3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
      IsStrictBallotWord L (shortcutParityWord x₀) →
      (1 / Real.log gammaSuper) *
          (Real.log (L : ℝ) -
            Real.log (42 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12))) - 3 ≤
        (ascRunCount L (shortcutParityWord x₀) : ℝ) := by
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
        have h10 : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) :=
          one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L + 1))
        push_cast at hwu h10 ⊢; rw [add_mul, one_mul]; linarith
      have h2 : C₉ / 3 + 1 ≤ ((L + 2 : ℕ) : ℝ) := by push_cast; linarith
      have h3 : ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) ≤ ((L + 2 : ℕ) : ℝ) ^ (10 : ℕ) :=
        pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 10
      rw [show (11 : ℕ) = 1 + 10 by rfl, pow_add, pow_one]
      exact h1.trans (mul_le_mul h2 h3 (by positivity) (by positivity))
    unfold orbitLogAlt; change Real.log ((x₀ + 1 : ℕ) : ℝ) / Real.log 2 ≤ _
    have hlg := Real.log_le_log (by positivity) hx_bd
    rw [Real.log_pow, show ((11 : ℕ) : ℝ) = 11 by norm_num] at hlg
    rw [show 11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) =
      (11 * Real.log ((L + 2 : ℕ) : ℝ)) / Real.log 2 by ring]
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
    have hgp1 : (1 : ℝ) ≤ gammaSuper ^ (2 * M) := one_le_pow₀ (by linarith [gammaSuper_bounds.1])
    nlinarith only [h1, htb, hA0_le, hA0_bd_pos, hgp_nn, hgp1]
  have hlg := Real.log_le_log (by exact_mod_cast (by omega : 0 < L)) hL_le
  rw [Real.log_mul (by positivity) (pow_ne_zero _ (by linarith [gammaSuper_bounds.1])), Real.log_pow] at hlg
  have h2M_le : ((2 * M : ℕ) : ℝ) ≤ (ascRunCount L (shortcutParityWord x₀) : ℝ) + 2 := by
    have hcnt := countAsc_le_ascRunCount_add_one hx1 hx_odd hk_lo
    have hnat : 2 * M ≤ ascRunCount L (shortcutParityWord x₀) + 2 := by dsimp only [M]; omega
    exact_mod_cast hnat
  have hlog_div : (1 / Real.log gammaSuper) * (Real.log (L : ℝ) - Real.log (42 * A0_bd)) ≤ ((2 * M : ℕ) : ℝ) := by
    rw [one_div_mul_eq_div, div_le_iff₀ hlog_g]; linarith
  linarith

/-- **Unconditional Log `ascRunCount` Elimination Below `1 / log gammaSuper` (`0` Axioms).** -/
theorem unconditional_log_ascRun_elimination_below_one_over_log_gammaSuper (C₉ : ℝ) (hC9 : 0 < C₉)
    (c : ℝ) (hc : c < 1 / Real.log gammaSuper) :
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ x₀ : ℕ,
      3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
      IsStrictBallotWord L (shortcutParityWord x₀) →
      ¬ ((ascRunCount L (shortcutParityWord x₀) : ℝ) ≤ c * Real.log (L : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_g_pos : 0 < Real.log gammaSuper := Real.log_pos (by linarith [gammaSuper_bounds.1])
  have hlog_g_le1 : Real.log gammaSuper ≤ 1 := by
    have : gammaSuper ≤ 2 := by linarith [gammaSuper_bounds.2.2.1, log2_3_tight_bounds_bi.2]
    exact (Real.log_le_log (by linarith [gammaSuper_bounds.1]) this).trans (by linarith [Real.log_two_lt_d9])
  obtain ⟨L_wu, _, hlb⟩ := unconditional_wu_floor_ascRun_lower_bound C₉ hC9
  set δ : ℝ := (1 / Real.log gammaSuper - c) * Real.log gammaSuper / 2
  have hδ : 0 < δ := div_pos (mul_pos (sub_pos.mpr hc) hlog_g_pos) (by norm_num)
  set T : ℝ := max 4 ((112 / δ) ^ 2)
  set L₀ : ℕ := max L_wu (Nat.ceil (Real.exp T))
  refine ⟨L₀, by omega, fun L hL x₀ hwu hbal hle => ?_⟩
  have hL_ge : Real.exp T ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (Real.exp T) ≤ L))
  set t := Real.log (L : ℝ)
  have ht_ge : T ≤ t := by
    have := Real.log_le_log (Real.exp_pos _) hL_ge; rwa [Real.log_exp] at this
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
      conv_lhs => rw [← hsq]
      rw [Real.log_pow, show ((2 : ℕ) : ℝ) = 2 by norm_num]
    have h3 : Real.sqrt (42 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12)) ≤ 50 * Real.sqrt t := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 50), ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hsqrt_le : 112 * Real.sqrt t ≤ δ * t := by
    have hs : 112 / δ ≤ Real.sqrt t := by
      rw [Real.le_sqrt (by positivity) (by linarith)]; exact (le_max_right _ _).trans ht_ge
    have hm := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg t)
    rw [Real.mul_self_sqrt (by linarith)] at hm
    have hm2 := mul_le_mul_of_nonneg_left hm hδ.le
    rw [← mul_assoc, mul_div_cancel₀ _ hδ.ne'] at hm2; linarith
  have hoh : Real.log (42 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12)) +
      3 * Real.log gammaSuper ≤ δ * t := by
    have : 3 * Real.log gammaSuper ≤ 12 * Real.sqrt t := by
      have : 1 ≤ Real.sqrt t := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      nlinarith
    linarith
  have hlow := hlb L (by omega) x₀ hwu hbal
  have hgap : (1 / Real.log gammaSuper - c) * t = 2 * (δ / Real.log gammaSuper) * t := by
    dsimp [δ]; field_simp [hlog_g_pos.ne']
  have hoh_div : (1 / Real.log gammaSuper) *
      Real.log (42 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12)) + 3 ≤
      (δ / Real.log gammaSuper) * t := by
    have hd := div_le_div_of_nonneg_right hoh hlog_g_pos.le
    rw [add_div, mul_div_cancel_right₀ _ hlog_g_pos.ne'] at hd
    have h1 : (1 / Real.log gammaSuper) *
        Real.log (42 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12)) =
        Real.log (42 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12)) / Real.log gammaSuper := by ring
    have h2 : δ * t / Real.log gammaSuper = (δ / Real.log gammaSuper) * t := by ring
    linarith [hd, h1, h2]
  have hpos_d : 0 < (δ / Real.log gammaSuper) * t := mul_pos (div_pos hδ hlog_g_pos) (by linarith)
  have hlow' : (1 / Real.log gammaSuper) * t -
      (1 / Real.log gammaSuper) * Real.log (42 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 12)) - 3 ≤
      (ascRunCount L (shortcutParityWord x₀) : ℝ) := by
    rw [← mul_sub]; exact hlow
  linarith [hgap, hoh_div, hlow', hle, hpos_d]

/-- **Unconditional Wall-2 Suffix-Minimum `ascRunCount` Lower Bound (`0` Axioms).** -/
theorem wall2_suffix_min_forces_log_ascRun :
    ∃ (C_wu : ℝ) (M₀ : ℕ), 0 < C_wu ∧ 4 ≤ M₀ ∧
      ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ),
        M₀ ≤ u N → (∀ M : ℕ, N < M → u N + 2 ≤ u M) →
        ∃ K : ℕ, 1 ≤ K ∧ C_wu * (K : ℝ) ^ (10 : ℕ) < (u N : ℝ) ∧
          let L := syrDeltaS hu N K
          IsStrictBallotWord L (shortcutParityWord (u N)) ∧
          (1 / 40 : ℝ) * Real.log (u N : ℝ) ≤ (ascRunCount L (shortcutParityWord (u N)) : ℝ) := by
  obtain ⟨C_wu, _, hCwu_pos, _, h541⟩ := unconditional_wu_exponential_ballot_horizon_and_repulsion
  set C₉ : ℝ := 6 * C_wu
  have hC9_pos : 0 < C₉ := by dsimp [C₉]; positivity
  have hlg_lt1 : Real.log gammaSuper < 1 := by
    have : gammaSuper ≤ 2 := by linarith [gammaSuper_bounds.2.2.1, log2_3_tight_bounds_bi.2]
    exact lt_of_le_of_lt (Real.log_le_log (by linarith [gammaSuper_bounds.1]) this)
      (by linarith [Real.log_two_lt_d9])
  have hc_lt : (1 : ℝ) < 1 / Real.log gammaSuper := by
    rw [lt_div_iff₀ (Real.log_pos (by linarith [gammaSuper_bounds.1]))]; linarith
  obtain ⟨L_asc, _, h_el⟩ :=
    unconditional_log_ascRun_elimination_below_one_over_log_gammaSuper C₉ hC9_pos 1 hc_lt
  set L_req : ℕ := max L_asc 4
  set M₀ : ℕ := max 4 (max (Nat.ceil (2 * C_wu * ((L_req : ℝ) ^ (10 : ℕ))))
    (Nat.ceil ((2 * C_wu) ^ (2 : ℕ))))
  refine ⟨C_wu, M₀, hCwu_pos, le_max_left _ _, fun {u} hu N hM₀ hrec => ?_⟩
  have huN_pos : (0 : ℝ) < (u N : ℝ) := by exact_mod_cast (hu.1 N).1
  have huN_ge_Lreq : 2 * C_wu * ((L_req : ℝ) ^ (10 : ℕ)) ≤ (u N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hM₀)))
  have huN_ge_sq : (2 * C_wu) ^ (2 : ℕ) ≤ (u N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hM₀)))
  set rK : ℝ := ((u N : ℝ) / (2 * C_wu)) ^ ((1 : ℝ) / 10)
  have hrK_ge_Lreq : (L_req : ℝ) ≤ rK := by
    have hd : (L_req : ℝ) ^ (10 : ℕ) ≤ (u N : ℝ) / (2 * C_wu) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hp := Real.rpow_le_rpow (by positivity) hd (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rwa [← Real.rpow_natCast _ 10, ← Real.rpow_mul (by positivity),
      show ((10 : ℕ) : ℝ) * (1 / 10 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
  set K : ℕ := Nat.floor rK
  have hK_ge_Lreq : L_req ≤ K := Nat.le_floor hrK_ge_Lreq
  have hK1 : 1 ≤ K := by omega
  have hK_rpow : (K : ℝ) ^ (10 : ℕ) ≤ (u N : ℝ) / (2 * C_wu) := by
    have hfl := Nat.floor_le (by positivity : 0 ≤ rK)
    have hp := Real.rpow_le_rpow (Nat.cast_nonneg K) hfl (by norm_num : (0 : ℝ) ≤ 10)
    have hrp : rK ^ (10 : ℝ) = (u N : ℝ) / (2 * C_wu) := by
      dsimp [rK]; rw [← Real.rpow_mul (by positivity), show (1 / 10 : ℝ) * 10 = 1 by norm_num, Real.rpow_one]
    rwa [hrp, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hp
  have hK_big : C_wu * (K : ℝ) ^ (10 : ℕ) < (u N : ℝ) := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C_wu)).mp hK_rpow; linarith
  have hcones : ∀ j : ℕ, 1 ≤ j → j ≤ K → 2 ^ syrDeltaS hu N j < 3 ^ j := fun j hj1 hjK => by
    have hj_big : C_wu * (j : ℝ) ^ (10 : ℕ) < (u N : ℝ) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg j) (by exact_mod_cast hjK) 10) hCwu_pos.le) hK_big
    exact (h541 hu hj1 hrec hj_big).1
  set L : ℕ := syrDeltaS hu N K
  have hbal : IsStrictBallotWord L (shortcutParityWord (u N)) :=
    wall2_strict_ballot_from_syr_cones hu N K hcones
  have hKL : K ≤ L := syrDeltaS_ge_steps hu N K
  have hK1_pow : (u N : ℝ) / (2 * C_wu) ≤ ((K + 1 : ℕ) : ℝ) ^ (10 : ℕ) := by
    have hlt : rK < ((K + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one rK
    have hp := Real.rpow_le_rpow (by positivity) hlt.le (by norm_num : (0 : ℝ) ≤ 10)
    have hrp : rK ^ (10 : ℝ) = (u N : ℝ) / (2 * C_wu) := by
      dsimp [rK]; rw [← Real.rpow_mul (by positivity), show (1 / 10 : ℝ) * 10 = 1 by norm_num, Real.rpow_one]
    rwa [hrp, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hp
  have hwu_uN : 3 * (u N : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) := by
    have hu_le : (u N : ℝ) ≤ 2 * C_wu * ((K + 1 : ℕ) : ℝ) ^ (10 : ℕ) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * C_wu)).mp hK1_pow; linarith
    have hL1 : ((K + 1 : ℕ) : ℝ) ^ (10 : ℕ) ≤ ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : K + 1 ≤ L + 1)) 10
    dsimp only [C₉]; nlinarith
  have hasc_gt : 1 * Real.log (L : ℝ) < (ascRunCount L (shortcutParityWord (u N)) : ℝ) := by
    by_contra hle; exact h_el L (by omega) (u N) hwu_uN hbal (not_lt.mp hle)
  have hlogL_lb : (1 / 40 : ℝ) * Real.log (u N : ℝ) ≤ Real.log (L : ℝ) := by
    have h2K_ge : ((K + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (by omega : K + 1 ≤ 2 * K)
    have h2L : (u N : ℝ) / (2 * C_wu) ≤ (2 * (L : ℝ)) ^ (10 : ℕ) :=
      hK1_pow.trans (pow_le_pow_left₀ (by positivity)
        (h2K_ge.trans (by exact_mod_cast (by omega : 2 * K ≤ 2 * L))) 10)
    have hsqrt_le : Real.sqrt (u N : ℝ) ≤ (u N : ℝ) / (2 * C_wu) := by
      have hs : 2 * C_wu ≤ Real.sqrt (u N : ℝ) := by
        rw [Real.le_sqrt (by positivity) huN_pos.le]; exact huN_ge_sq
      rw [le_div_iff₀ (by positivity)]
      have hm := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (u N : ℝ))
      rw [Real.mul_self_sqrt huN_pos.le] at hm; linarith
    have h20 : (u N : ℝ) ≤ (2 * (L : ℝ)) ^ (20 : ℕ) := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hsqrt_le.trans h2L) 2
      rwa [Real.sq_sqrt huN_pos.le, ← pow_mul] at hsq
    have hlg := Real.log_le_log huN_pos h20
    rw [Real.log_pow, show ((20 : ℕ) : ℝ) = 20 by norm_num] at hlg
    have hL_sq : 2 * (L : ℝ) ≤ (L : ℝ) ^ (2 : ℕ) := by
      have : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 4 ≤ L)
      nlinarith
    have hlog_2L : Real.log (2 * (L : ℝ)) ≤ 2 * Real.log (L : ℝ) := by
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      have h := Real.log_le_log (by linarith) hL_sq
      rwa [Real.log_pow, show ((2 : ℕ) : ℝ) = 2 by norm_num] at h
    linarith
  exact ⟨K, hK1, hK_big, hbal, by linarith⟩

/-- **Principal `#635` Bundle (`0` Axioms, Honest Scope).** -/
theorem asc_run_all_glide_wu_floor_separation_and_wall2_bridge_core :
    (∀ L : ℕ, ∀ w : ℕ → Bool,
      ascRunCount L w ≤ superBlockCount L w ∧ superBlockCount L w ≤ 2 * altRunCount L w) ∧
    (∀ M : ℕ, 1 ≤ M → ∃ x₀ : ℕ, 1 ≤ x₀ ∧ x₀ % 2 = 1 ∧
      IsStrictBallotWord (9 * M) (shortcutParityWord x₀) ∧
      altRunCount (9 * M) (shortcutParityWord x₀) = 4 * M ∧
      superBlockCount (9 * M) (shortcutParityWord x₀) = 2 * M + 1 ∧
      ascRunCount (9 * M) (shortcutParityWord x₀) = 1) ∧
    (∀ C₉ : ℝ, 0 < C₉ → ∀ c : ℝ, c < 1 / Real.log gammaSuper →
      ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ x₀ : ℕ,
        3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
        IsStrictBallotWord L (shortcutParityWord x₀) →
        ¬ ((ascRunCount L (shortcutParityWord x₀) : ℝ) ≤ c * Real.log (L : ℝ))) ∧
    (∃ (C_wu : ℝ) (M₀ : ℕ), 0 < C_wu ∧ 4 ≤ M₀ ∧
      ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ),
        M₀ ≤ u N → (∀ M : ℕ, N < M → u N + 2 ≤ u M) →
        ∃ K : ℕ, 1 ≤ K ∧ C_wu * (K : ℝ) ^ (10 : ℕ) < (u N : ℝ) ∧
          let L := syrDeltaS hu N K
          IsStrictBallotWord L (shortcutParityWord (u N)) ∧
          (1 / 40 : ℝ) * Real.log (u N : ℝ) ≤ (ascRunCount L (shortcutParityWord (u N)) : ℝ)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨ascRunCount_le_superBlockCount,
   regime_b_infinite_family_linear_superblock_const_ascRun,
   unconditional_log_ascRun_elimination_below_one_over_log_gammaSuper,
   wall2_suffix_min_forces_log_ascRun,
   ⟨false, rfl⟩⟩

end

end CollatzAnalytic.AscRunAllGlideWuFloorAndWall2Core

/- APAF Bioinformatics | AscRunAllGlideWuFloorAndWall2Core.lean | Approved | 2026-12-24 -/
