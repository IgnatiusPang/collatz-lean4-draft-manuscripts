/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.H2GlideEpochContractionBase
import CollatzAnalytic.ChristoffelCarrySupremumAndBiRadixLockBase

/-!
# Unconditional `0`-Axiom `h_min = 2` Macro-Epoch Wu Floor & Christoffel Bi-Radix Core (`SB #761`)

Bundles the three unconditional Wall 1C frontier advances (`0` custom axioms, zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides; `collatz_conjecture_closed = false`,
`wall3_q1_closed = false`):

1. `unconditional_wu_floor_h2GlideAsc_lower_bound` & `unconditional_log_h2GlideAsc_elimination`:
   eliminates every strict-ballot word in `3 * x₀ ≤ C₉ * (L + 1)^10` with
   `h2GlideAscCount L w ≤ c * log L` for all `c < 1 / Real.log gammaH2`, strictly dominating
   `SB #635`'s `ascRunCount` via the `111`-free separation family.
2. `wall2_suffix_min_forces_log_h2GlideAsc`: upgrades `SB #635`'s unconditional Wall-2
   suffix-minimum lower bound from `ascRunCount` to `h2GlideAscCount`.
3. `unconditional_hasTwoLogMeasure9_midpoint_biradix_lock`: combines
   `TwoLogWuPadeKappa9.linear_form_two_log_kappa9_unconditional` (`0` axioms) with
   `christoffel_minimax_carry_supremum` and `(9 / 8)^(m / 2)` exponential contraction to lock
   every sufficiently large carry-rotation-minimal positive `3x + c` cycle at its midpoint
   `0 < x_j < min(3^(m/2), 2^(S - j))` with zero Regime-I polynomial-box premise.
-/

namespace CollatzAnalytic.H2GlideWuFloorAndChristoffelBiRadixCore

noncomputable section

open scoped BigOperators Classical
open CollatzLean
open CollatzAnalytic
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
open CollatzAnalytic.AscRunSeparationFamilyBase
open CollatzAnalytic.AscRunAllGlideWuFloorAndWall2Core
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.SupercriticalConeSeriesSandwichAndParityFreeABCCore
open CollatzAnalytic.ExponentialBallotHorizonAndSuffixRepulsionCore
open CollatzAnalytic.PeriodicPairFinitenessAndWall2BridgeCore
open CollatzAnalytic.GeneralPeriodicBlockCentreBase
open CollatzAnalytic.CompositePrimitiveInjectivityAndZeroHypSB742
open CollatzAnalytic.CoprimeRotMinAndEliahouBase
open CollatzAnalytic.FloorAlphaRotMinTwoCutCramerAndSB751Core
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.H2GlideEpochSeparationBase
open CollatzAnalytic.H2GlideEpochContractionBase
open CollatzAnalytic.ChristoffelCarrySupremumAndBiRadixLockBase

/-! ## 1. Unconditional `0`-Axiom Wu-Floor `h2GlideAscCount` Lower Bound & Elimination -/

/-- **Unconditional Wu-Floor `h2GlideAscCount` Lower Bound (`0` Axioms).** -/
theorem unconditional_wu_floor_h2GlideAsc_lower_bound (C₉ : ℝ) (_hC9 : 0 < C₉) :
    ∃ L_wu : ℕ, 4 ≤ L_wu ∧ ∀ L : ℕ, L_wu ≤ L → ∀ x₀ : ℕ,
      3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
      IsStrictBallotWord L (shortcutParityWord x₀) →
      (1 / Real.log gammaH2) *
          (Real.log (L : ℝ) -
            Real.log (32 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 16))) - 1 ≤
        (h2GlideAscCount L (shortcutParityWord x₀) : ℝ) := by
  set L_wu : ℕ := max 4 (Nat.ceil (C₉ / 3 + 2))
  refine ⟨L_wu, le_max_left _ _, fun L hL x₀ hwu hbal => ?_⟩
  obtain ⟨hx3, hx_odd, hu0⟩ := strict_ballot_seed_ge_three_and_u0_ge_two (by omega : 4 ≤ L) hbal
  have hx1 : 1 ≤ x₀ := by omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ⟨hgh2_lo, _, hlog_g, _⟩ := gammaH2_bounds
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
  set M := countH2Epoch x₀ (k + 1)
  have htb := time_from_h2Epoch_bound_upto_k hx1 hx_odd h3_le (k + 1) 0 (by omega) (by omega)
    ⟨hu0, Or.inl rfl⟩
  simp only [show valleyTime x₀ 0 = 0 from rfl, tsub_zero,
    show countH2Epoch x₀ 0 = 0 by simp [countH2Epoch]] at htb
  set A0_bd : ℝ := 11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 16
  have hA0_bd_pos : 0 < A0_bd := by
    have : 0 ≤ Real.log ((L + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L + 2))
    dsimp only [A0_bd]; positivity
  have hL_le : (L : ℝ) ≤ 32 * A0_bd * gammaH2 ^ M := by
    have h1 : (L : ℝ) ≤ (valleyTime x₀ (k + 1) : ℝ) := by exact_mod_cast hk_hi.le
    have hgp_nn : 0 ≤ gammaH2 ^ M := pow_nonneg (by linarith) _
    have hgp1 : (1 : ℝ) ≤ gammaH2 ^ M := one_le_pow₀ (by linarith)
    nlinarith only [h1, htb, hA0_le, hA0_bd_pos, hgp_nn, hgp1]
  have hlg := Real.log_le_log (by exact_mod_cast (by omega : 0 < L)) hL_le
  rw [Real.log_mul (by positivity) (pow_ne_zero _ (by linarith)), Real.log_pow] at hlg
  have hM_le : (M : ℝ) ≤ (h2GlideAscCount L (shortcutParityWord x₀) : ℝ) + 1 := by
    exact_mod_cast countH2Epoch_le_h2GlideAscCount_add_one hx1 hx_odd hk_lo
  have hlog_div : (1 / Real.log gammaH2) * (Real.log (L : ℝ) - Real.log (32 * A0_bd)) ≤ (M : ℝ) := by
    rw [one_div_mul_eq_div, div_le_iff₀ hlog_g]; linarith
  linarith

/-- **Unconditional Log `h2GlideAscCount` Elimination Below `1 / log gammaH2` (`0` Axioms).** -/
theorem unconditional_log_h2GlideAsc_elimination (C₉ : ℝ) (hC9 : 0 < C₉)
    (c : ℝ) (hc : c < 1 / Real.log gammaH2) :
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ x₀ : ℕ,
      3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
      IsStrictBallotWord L (shortcutParityWord x₀) →
      ¬ ((h2GlideAscCount L (shortcutParityWord x₀) : ℝ) ≤ c * Real.log (L : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ⟨hgh2_lo, _, hlog_g_pos, hlog_g_lt1⟩ := gammaH2_bounds
  obtain ⟨L_wu, _, hlb⟩ := unconditional_wu_floor_h2GlideAsc_lower_bound C₉ hC9
  set δ : ℝ := (1 / Real.log gammaH2 - c) * Real.log gammaH2 / 2
  have hδ : 0 < δ := div_pos (mul_pos (sub_pos.mpr hc) hlog_g_pos) (by norm_num)
  set T : ℝ := max 4 ((104 / δ) ^ 2)
  set L₀ : ℕ := max L_wu (Nat.ceil (Real.exp T))
  refine ⟨L₀, by omega, fun L hL x₀ hwu hbal hle => ?_⟩
  have hL_ge : Real.exp T ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (Real.exp T) ≤ L))
  set t := Real.log (L : ℝ)
  have ht_ge : T ≤ t := by
    have := Real.log_le_log (Real.exp_pos _) hL_ge; rwa [Real.log_exp] at this
  have ht4 : 4 ≤ t := (le_max_left _ _).trans ht_ge
  have harg_le : 32 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 16) ≤ 2500 * t := by
    have hL4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 4 ≤ L)
    have hlogL2 : Real.log ((L + 2 : ℕ) : ℝ) ≤ 2 * t := by
      have := Real.log_le_log (by positivity) (by push_cast; nlinarith : ((L + 2 : ℕ) : ℝ) ≤ (L : ℝ) ^ 2)
      rwa [Real.log_pow] at this
    have : Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2 ≤ 4 * t := by
      rw [div_le_iff₀ hlog2_pos]; nlinarith [Real.log_two_gt_d9]
    nlinarith
  have hlog_bd : Real.log (32 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 16)) ≤ 100 * Real.sqrt t := by
    have hp : 0 < 32 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 16) := by
      have : 0 ≤ Real.log ((L + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L + 2))
      positivity
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
    have h2 : Real.log (32 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 16)) =
        2 * Real.log (Real.sqrt (32 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 16))) := by
      have hsq := Real.sq_sqrt hp.le
      conv_lhs => rw [← hsq]
      rw [Real.log_pow, show ((2 : ℕ) : ℝ) = 2 by norm_num]
    have h3 : Real.sqrt (32 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 16)) ≤ 50 * Real.sqrt t := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 50), ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hsqrt_le : 104 * Real.sqrt t ≤ δ * t := by
    have hs : 104 / δ ≤ Real.sqrt t := by
      rw [Real.le_sqrt (by positivity) (by linarith)]; exact (le_max_right _ _).trans ht_ge
    have hm := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg t)
    rw [Real.mul_self_sqrt (by linarith)] at hm
    have hm2 := mul_le_mul_of_nonneg_left hm hδ.le
    rw [← mul_assoc, mul_div_cancel₀ _ hδ.ne'] at hm2; linarith
  have hoh : Real.log (32 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 16)) +
      Real.log gammaH2 ≤ δ * t := by
    have : 1 ≤ Real.sqrt t := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    linarith
  have hlow := hlb L (by omega) x₀ hwu hbal
  have hgap : (1 / Real.log gammaH2 - c) * t = 2 * (δ / Real.log gammaH2) * t := by
    dsimp [δ]; field_simp [hlog_g_pos.ne']
  have hoh_div : (1 / Real.log gammaH2) *
      Real.log (32 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 16)) + 1 ≤
      (δ / Real.log gammaH2) * t := by
    have hd := div_le_div_of_nonneg_right hoh hlog_g_pos.le
    rw [add_div, div_self hlog_g_pos.ne'] at hd
    have h1 : (1 / Real.log gammaH2) *
        Real.log (32 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 16)) =
        Real.log (32 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 16)) / Real.log gammaH2 := by ring
    have h2 : δ * t / Real.log gammaH2 = (δ / Real.log gammaH2) * t := by ring
    linarith [hd, h1, h2]
  have hpos_d : 0 < (δ / Real.log gammaH2) * t := mul_pos (div_pos hδ hlog_g_pos) (by linarith)
  have hlow' : (1 / Real.log gammaH2) * t -
      (1 / Real.log gammaH2) * Real.log (32 * (11 * (Real.log ((L + 2 : ℕ) : ℝ) / Real.log 2) + 16)) - 1 ≤
      (h2GlideAscCount L (shortcutParityWord x₀) : ℝ) := by
    rw [← mul_sub]; exact hlow
  linarith [hgap, hoh_div, hlow', hle, hpos_d]

/-! ## 2. Unconditional Wall-2 Suffix-Minimum `h2GlideAscCount` Lower Bound (`0` Axioms) -/

/-- **Unconditional Wall-2 Suffix-Minimum `h2GlideAscCount` Lower Bound (`0` Axioms).** -/
theorem wall2_suffix_min_forces_log_h2GlideAsc :
    ∃ (C_wu : ℝ) (M₀ : ℕ), 0 < C_wu ∧ 4 ≤ M₀ ∧
      ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ),
        M₀ ≤ u N → (∀ M : ℕ, N < M → u N + 2 ≤ u M) →
        ∃ K : ℕ, 1 ≤ K ∧ C_wu * (K : ℝ) ^ (10 : ℕ) < (u N : ℝ) ∧
          let L := syrDeltaS hu N K
          IsStrictBallotWord L (shortcutParityWord (u N)) ∧
          (1 / 40 : ℝ) * Real.log (u N : ℝ) ≤ (h2GlideAscCount L (shortcutParityWord (u N)) : ℝ) := by
  obtain ⟨C_wu, _, hCwu_pos, _, h541⟩ := unconditional_wu_exponential_ballot_horizon_and_repulsion
  set C₉ : ℝ := 6 * C_wu
  have hC9_pos : 0 < C₉ := by dsimp [C₉]; positivity
  have ⟨_, _, hlg_pos, hlg_lt1⟩ := gammaH2_bounds
  have hc_lt : (1 : ℝ) < 1 / Real.log gammaH2 := by
    rw [lt_div_iff₀ hlg_pos]; linarith
  obtain ⟨L_h2, _, h_el⟩ := unconditional_log_h2GlideAsc_elimination C₉ hC9_pos 1 hc_lt
  set L_req : ℕ := max L_h2 4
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
  have hh2_gt : 1 * Real.log (L : ℝ) < (h2GlideAscCount L (shortcutParityWord (u N)) : ℝ) := by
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

/-! ## 3. Unconditional `TwoLogWuPadeKappa9` Midpoint Bi-Radix Lock (`0` Axioms) -/

/-- **Unconditional `0`-Axiom `TwoLogWuPadeKappa9` Midpoint Bi-Radix Lock:**
For every `c ≥ 1`, there exists `M₀ ≥ 2` such that every carry-rotation-minimal positive
`3x + c` cycle of weight `m ≥ M₀` and `2^S ≤ 2 * 3^m` (`0 < blockDenom w`, `1 ≤ xs 0`)
admits an interior midpoint cut `j < S` with `blockOnes (w.take j) = m / 2` and
`0 < xs j < min(3^(m/2), 2^(S - j))` with zero Regime-I polynomial-box premise. -/
theorem unconditional_hasTwoLogMeasure9_midpoint_biradix_lock (c : ℤ) (hc : 1 ≤ c) :
    ∃ M₀ : ℕ, 2 ≤ M₀ ∧
      ∀ {w : List Bool} (xs : ℕ → ℤ),
        M₀ ≤ blockOnes w → 0 < blockDenom w → (2 : ℤ) ^ w.length ≤ 2 * (3 : ℤ) ^ blockOnes w →
        IsRotMinWord w → 1 ≤ xs 0 →
        (∀ j ≤ w.length, blockDenom w * xs j = c * blockCarry (wordRot w j)) →
        ∃ j < w.length, blockOnes (w.take j) = blockOnes w / 2 ∧
          0 < xs j ∧ xs j < (3 : ℤ) ^ (blockOnes w / 2) ∧
          xs j < (2 : ℤ) ^ (w.length - j) := by
  obtain ⟨C₉, _, hC9_pos, hmeas⟩ := linear_form_two_log_kappa9_unconditional
  have hlog98 : 0 < Real.log (9 / 8 : ℝ) := Real.log_pos (by norm_num)
  have hdom_ex : ∃ M₀ : ℕ, 2 ≤ M₀ ∧
      ∀ m : ℕ, M₀ ≤ m →
        4 * (c : ℝ) * C₉ * (m : ℝ) * ((2 * m : ℕ) : ℝ) ^ (9 : ℕ) ≤
          ((9 / 8 : ℝ) ^ (m / 2)) := by
    have htend : Filter.Tendsto (fun k : ℕ =>
        (4 * (c : ℝ) * C₉ * (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ (9 : ℕ)) / (9 / 8 : ℝ) ^ k)
        Filter.atTop (nhds 0) := by
      have hsub : Filter.Tendsto (fun k : ℕ => (k : ℝ) ^ (10 : ℕ) / (9 / 8 : ℝ) ^ k)
          Filter.atTop (nhds 0) :=
        tendsto_pow_const_div_const_pow_of_one_lt 10 (by norm_num : (1 : ℝ) < 9 / 8)
      refine squeeze_zero_norm' (a := fun k : ℕ =>
        (4 * (c : ℝ) * C₉ * 3 * 6 ^ 9) * ((k : ℝ) ^ (10 : ℕ) / (9 / 8 : ℝ) ^ k)) ?_
        (by simpa using hsub.const_mul (4 * (c : ℝ) * C₉ * 3 * 6 ^ 9))
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hnn : 0 ≤ (4 * (c : ℝ) * C₉ * (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ (9 : ℕ)) /
          (9 / 8 : ℝ) ^ k := by positivity
      rw [Real.norm_of_nonneg hnn]
      have hp1 : 2 * (k : ℝ) + 1 ≤ 3 * (k : ℝ) := by linarith
      have hp2 : (4 * (k : ℝ) + 2) ^ (9 : ℕ) ≤ (6 * (k : ℝ)) ^ (9 : ℕ) :=
        pow_le_pow_left₀ (by positivity) (by linarith) 9
      have hnum : 4 * (c : ℝ) * C₉ * (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ (9 : ℕ) ≤
          4 * (c : ℝ) * C₉ * 3 * 6 ^ 9 * (k : ℝ) ^ (10 : ℕ) := by
        calc 4 * (c : ℝ) * C₉ * (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ (9 : ℕ)
            ≤ 4 * (c : ℝ) * C₉ * (3 * (k : ℝ)) * (6 * (k : ℝ)) ^ (9 : ℕ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hp1 (by positivity)) hp2 (by positivity) (by positivity)
          _ = 4 * (c : ℝ) * C₉ * 3 * 6 ^ 9 * (k : ℝ) ^ (10 : ℕ) := by rw [mul_pow]; ring
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hnum (by positivity)
    obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp htend 1 (by norm_num))
    refine ⟨max 2 (2 * K₀), le_max_left _ _, fun m hm => ?_⟩
    set k := m / 2
    have hk_ge : K₀ ≤ k := by omega
    have hlt := hK₀ k hk_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    have hm_le : (m : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast (by omega : m ≤ 2 * k + 1)
    have h2m_le : ((2 * m : ℕ) : ℝ) ≤ 4 * (k : ℝ) + 2 := by exact_mod_cast (by omega : 2 * m ≤ 4 * k + 2)
    have hle_num : 4 * (c : ℝ) * C₉ * (m : ℝ) * ((2 * m : ℕ) : ℝ) ^ (9 : ℕ) ≤
        4 * (c : ℝ) * C₉ * (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ (9 : ℕ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm_le (by positivity))
        (pow_le_pow_left₀ (by positivity) h2m_le 9) (by positivity) (by positivity)
    have hbd := (div_lt_one (by positivity : (0 : ℝ) < (9 / 8 : ℝ) ^ k)).mp hlt
    linarith
  obtain ⟨M₀, hM₀2, hM₀⟩ := hdom_ex
  refine ⟨M₀, hM₀2, fun {w} xs hmw hD hslope hrm hx0 hcyc => ?_⟩
  set S := w.length
  set m := blockOnes w
  have hm2 : 2 ≤ m := by omega
  have hS_ge_m : m ≤ S := by
    have h1 : ∀ v : List Bool, blockOnes v ≤ v.length := fun v => by
      induction v with | nil => simp [blockOnes] | cons b bs ih => cases b <;> simp [blockOnes] <;> omega
    exact h1 w
  have hS_le_2m : S ≤ 2 * m := by
    have h3 : (3 : ℤ) ^ m < (2 : ℤ) ^ (2 * m) := by
      rw [pow_mul]; norm_num; exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    by_contra hgt; push Not at hgt
    have : 2 * (3 : ℤ) ^ m < (2 : ℤ) ^ S := by
      have h1 : (2 : ℤ) ^ (2 * m + 1) ≤ (2 : ℤ) ^ S := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ'] at h1; linarith
    linarith
  have hcarry_le : blockCarry w ≤ christoffelCarryRhs S m :=
    (christoffel_minimax_carry_supremum (by omega) (by omega)).2 hrm
  have hchr_le : christoffelCarryRhs S m ≤ (m : ℤ) * (2 : ℤ) ^ S := by
    unfold christoffelCarryRhs
    calc ∑ n ∈ Finset.range m, (3 : ℤ) ^ (m - 1 - n) * (2 : ℤ) ^ ((n * S) / m)
        ≤ ∑ _n ∈ Finset.range m, (2 : ℤ) ^ S := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnm := Finset.mem_range.mp hn
          have hD_nat : 3 ^ m < 2 ^ S := by
            have : (0 : ℤ) < (2 : ℤ) ^ S - (3 : ℤ) ^ m := hD
            exact_mod_cast (by linarith : (3 : ℤ) ^ m < (2 : ℤ) ^ S)
          have h3_le : (3 : ℤ) ^ (m - 1 - n) * (2 : ℤ) ^ ((n * S) / m) ≤ (2 : ℤ) ^ S := by
            have h1 := (christoffel_carry_dominates_sb751_floorAlpha_and_beatty_iff (by omega) hD_nat).1
            by_cases hn0 : n = 0
            · subst hn0; simp only [Nat.zero_mul, Nat.zero_div, pow_zero, mul_one]
              exact (pow_le_pow_right₀ (by norm_num) (by omega : m - 1 ≤ m)).trans (by exact_mod_cast hD_nat.le)
            · have hb := h1 n (Finset.mem_Ico.mpr ⟨by omega, hnm⟩)
              have h2l : (2 : ℤ) ^ Nat.log 2 (3 ^ (m - n)) ≤ (3 : ℤ) ^ (m - n) := by
                exact_mod_cast Nat.pow_log_le_self 2 (by positivity)
              have hpow_m : (3 : ℤ) ^ (m - n) * (2 : ℤ) ^ ((n * S) / m) < (2 : ℤ) ^ S := by
                have hgt_n : (3 ^ (m - n)) ^ m < (2 ^ (S - (n * S) / m)) ^ m := by
                  have ha : 3 ^ (m * (m - n)) < 2 ^ (S * (m - n)) := by
                    rw [pow_mul, pow_mul]; exact Nat.pow_lt_pow_left hD_nat (by omega)
                  have hqm := Nat.div_mul_le_self (n * S) m
                  have hq_le : (n * S) / m ≤ S := Nat.le_of_mul_le_mul_right (hqm.trans (by nlinarith)) (by omega)
                  have he : S * (m - n) ≤ (S - (n * S) / m) * m := by
                    have h1' : S * (m - n) + n * S = S * m := by zify [hnm.le]; ring
                    have h2' : (S - (n * S) / m) * m + (n * S) / m * m = S * m := by zify [hq_le]; ring
                    omega
                  calc (3 ^ (m - n)) ^ m = 3 ^ (m * (m - n)) := by rw [← pow_mul, mul_comm]
                    _ < 2 ^ (S * (m - n)) := ha
                    _ ≤ 2 ^ ((S - (n * S) / m) * m) := Nat.pow_le_pow_right (by decide) he
                    _ = (2 ^ (S - (n * S) / m)) ^ m := by rw [← pow_mul, mul_comm]
                have hlt1 : 3 ^ (m - n) < 2 ^ (S - (n * S) / m) := by
                  by_contra hge; push Not at hge
                  exact not_lt_of_ge (Nat.pow_le_pow_left hge m) hgt_n
                have hq_le : (n * S) / m ≤ S := Nat.le_of_mul_le_mul_right
                  ((Nat.div_mul_le_self (n * S) m).trans (by nlinarith)) (by omega)
                have hnat : 3 ^ (m - n) * 2 ^ ((n * S) / m) < 2 ^ S := by
                  calc 3 ^ (m - n) * 2 ^ ((n * S) / m) < 2 ^ (S - (n * S) / m) * 2 ^ ((n * S) / m) :=
                        Nat.mul_lt_mul_of_pos_right hlt1 (by positivity)
                    _ = 2 ^ S := by rw [← pow_add, Nat.sub_add_cancel hq_le]
                exact_mod_cast hnat
              have h3sub : (3 : ℤ) ^ (m - 1 - n) ≤ (3 : ℤ) ^ (m - n) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              exact (mul_le_mul_of_nonneg_right h3sub (by positivity)).trans hpow_m.le
          exact h3_le
      _ = (m : ℤ) * (2 : ℤ) ^ S := by simp
  have hwu_bd : (blockDenom w : ℝ) ≥ (2 : ℝ) ^ S / (2 * C₉ * (S : ℝ) ^ (9 : ℕ)) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hlog := hmeas S m (by omega) (by omega)
    have hSlog : 0 < (S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
      have h1 : (3 : ℝ) ^ m < (2 : ℝ) ^ S := by
        have : (0 : ℤ) < (2 : ℤ) ^ S - (3 : ℤ) ^ m := hD
        exact_mod_cast (by linarith : (3 : ℤ) ^ m < (2 : ℤ) ^ S)
      have hl := Real.log_lt_log (by positivity) h1
      rw [Real.log_pow, Real.log_pow] at hl; linarith
    have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
    have hgap_lb : 1 / (C₉ * (S : ℝ) ^ (9 : ℕ)) ≤ (S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
      have ha : |(S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3| =
          (S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := abs_of_pos hSlog
      rw [ha, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hlog
      exact (div_le_iff₀ (mul_pos hC9_pos (pow_pos hS_pos 9))).mpr hlog
    set δ := (S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3
    have hrat : (3 : ℝ) ^ m / (2 : ℝ) ^ S = Real.exp (-δ) := by
      rw [Real.exp_neg, show δ = Real.log ((2 : ℝ) ^ S) - Real.log ((3 : ℝ) ^ m) by
        rw [Real.log_pow, Real.log_pow], Real.exp_sub, Real.exp_log (by positivity),
        Real.exp_log (by positivity), inv_div]
    have hD_eq : (blockDenom w : ℝ) = (2 : ℝ) ^ S * (1 - Real.exp (-δ)) := by
      rw [← hrat]; unfold blockDenom; dsimp only [S, m]; push_cast; field_simp
    have h1_sub : δ / 2 ≤ 1 - Real.exp (-δ) := by
      have hdelta_le1 : δ ≤ 1 := by
        have : (2 : ℝ) ^ S ≤ 2 * (3 : ℝ) ^ m := by exact_mod_cast hslope
        have hl := Real.log_le_log (by positivity) this
        rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl
        linarith [Real.log_two_lt_d9]
      have he1 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg]
        exact (inv_le_iff_one_le_mul₀ (Real.exp_pos 1)).mpr (by linarith [Real.exp_one_gt_d9])
      have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
        (by linarith : 0 ≤ 1 - δ) hSlog.le (by ring : (1 - δ) + δ = 1)
      simp only [smul_eq_mul, mul_zero, mul_neg, mul_one, zero_add, Real.exp_zero] at hconv
      nlinarith [hSlog, he1, hconv]
    have hrat_lb : 1 / (2 * C₉ * (S : ℝ) ^ (9 : ℕ)) ≤ 1 - Real.exp (-δ) := by
      have : 1 / (2 * C₉ * (S : ℝ) ^ (9 : ℕ)) ≤ δ / 2 := by
        have := div_le_div_of_nonneg_right hgap_lb (by norm_num : (0 : ℝ) ≤ 2)
        have hrew : 1 / (C₉ * (S : ℝ) ^ (9 : ℕ)) / 2 = 1 / (2 * C₉ * (S : ℝ) ^ (9 : ℕ)) := by ring
        linarith
      exact this.trans h1_sub
    rw [hD_eq]
    calc (2 : ℝ) ^ S / (2 * C₉ * (S : ℝ) ^ (9 : ℕ))
        = (2 : ℝ) ^ S * (1 / (2 * C₉ * (S : ℝ) ^ (9 : ℕ))) := by ring
      _ ≤ (2 : ℝ) ^ S * (1 - Real.exp (-δ)) := mul_le_mul_of_nonneg_left hrat_lb (by positivity)
  have hx0_le_r : (xs 0 : ℝ) ≤ 2 * (c : ℝ) * C₉ * (m : ℝ) * ((2 * m : ℕ) : ℝ) ^ (9 : ℕ) := by
    have hcyc0 : blockDenom w * xs 0 = c * blockCarry w := by
      have := hcyc 0 (Nat.zero_le _)
      have hr0 : wordRot w 0 = w := by unfold wordRot; simp
      rwa [hr0] at this
    have hnum_le : (blockDenom w * xs 0 : ℝ) ≤ (c : ℝ) * (m : ℝ) * (2 : ℝ) ^ S := by
      have h1 : blockDenom w * xs 0 ≤ c * ((m : ℤ) * (2 : ℤ) ^ S) := by
        rw [hcyc0]; exact mul_le_mul_of_nonneg_left (hcarry_le.trans hchr_le) (by linarith)
      have h2 : (blockDenom w * xs 0 : ℝ) ≤ (c : ℝ) * ((m : ℝ) * (2 : ℝ) ^ S) := by exact_mod_cast h1
      linarith
    have hS_pow : (S : ℝ) ^ (9 : ℕ) ≤ ((2 * m : ℕ) : ℝ) ^ (9 : ℕ) :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hS_le_2m) 9
    have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
    have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
    have hden_pos : (0 : ℝ) < 2 * C₉ * (S : ℝ) ^ (9 : ℕ) := mul_pos (by positivity) (pow_pos hS_pos 9)
    have hxs0_le_S : (xs 0 : ℝ) ≤ 2 * (c : ℝ) * C₉ * (m : ℝ) * (S : ℝ) ^ (9 : ℕ) := by
      have hmul := mul_le_mul_of_nonneg_right hwu_bd (by exact_mod_cast (by linarith : 0 ≤ xs 0) : (0 : ℝ) ≤ xs 0)
      have h1 : (2 : ℝ) ^ S / (2 * C₉ * (S : ℝ) ^ (9 : ℕ)) * (xs 0 : ℝ) ≤ (c : ℝ) * (m : ℝ) * (2 : ℝ) ^ S :=
        hmul.trans hnum_le
      have h2 := mul_le_mul_of_nonneg_right h1 hden_pos.le
      have hL : (2 : ℝ) ^ S / (2 * C₉ * (S : ℝ) ^ (9 : ℕ)) * (xs 0 : ℝ) * (2 * C₉ * (S : ℝ) ^ (9 : ℕ)) =
          (2 : ℝ) ^ S * (xs 0 : ℝ) := by
        calc (2 : ℝ) ^ S / (2 * C₉ * (S : ℝ) ^ (9 : ℕ)) * (xs 0 : ℝ) * (2 * C₉ * (S : ℝ) ^ (9 : ℕ))
            = ((2 : ℝ) ^ S / (2 * C₉ * (S : ℝ) ^ (9 : ℕ)) * (2 * C₉ * (S : ℝ) ^ (9 : ℕ))) * (xs 0 : ℝ) := by ring
          _ = (2 : ℝ) ^ S * (xs 0 : ℝ) := by rw [div_mul_cancel₀ _ hden_pos.ne']
      have hR : (c : ℝ) * (m : ℝ) * (2 : ℝ) ^ S * (2 * C₉ * (S : ℝ) ^ (9 : ℕ)) =
          (2 : ℝ) ^ S * (2 * (c : ℝ) * C₉ * (m : ℝ) * (S : ℝ) ^ (9 : ℕ)) := by ring
      rw [hL, hR] at h2
      exact le_of_mul_le_mul_left h2 h2S_pos
    exact hxs0_le_S.trans (mul_le_mul_of_nonneg_left hS_pow (by positivity))
  have hx0_exp : (2 : ℝ) * (8 : ℝ) ^ (m / 2) * (xs 0 : ℝ) ≤ (9 : ℝ) ^ (m / 2) := by
    have hdom := hM₀ m hmw
    have h2x : (2 : ℝ) * (xs 0 : ℝ) ≤ (9 / 8 : ℝ) ^ (m / 2) := by linarith [hx0_le_r, hdom]
    have hmul := mul_le_mul_of_nonneg_right h2x (by positivity : (0 : ℝ) ≤ (8 : ℝ) ^ (m / 2))
    rw [div_pow, div_mul_cancel₀ _ (by positivity)] at hmul; linarith
  have hlock := regime_ii_free_bulk_and_midpoint_biradix_lock (by omega : 2 ≤ S) hm2 hc xs hD hx0 hcyc
  obtain ⟨j, hj, htj, _⟩ := hlock.2.1
  have hmid := (hlock.2.2 hslope j hj htj).2
  exact ⟨j, hj, htj, hmid (by exact_mod_cast hx0_exp)⟩

/-- **Principal Bundled `SB #761` Theorem (`0` Axioms, Honest Scope).** -/
theorem h2_glide_wu_floor_christoffel_supremum_and_regime2_free_biradix_core :
    ((8 / 5 : ℝ) < gammaH2 ∧ gammaH2 < 2 ∧ 0 < Real.log gammaH2 ∧ Real.log gammaH2 < 1) ∧
    (∀ L : ℕ, ∀ w : ℕ → Bool,
      h2GlideAscCount L w ≤ ascRunCount L w ∧
        ascRunCount L w ≤ superBlockCount L w ∧
        superBlockCount L w ≤ 2 * altRunCount L w) ∧
    (∀ M : ℕ, 1 ≤ M → ∃ x₀ : ℕ, 1 ≤ x₀ ∧ x₀ % 2 = 1 ∧
      IsStrictBallotWord (38 * M) (shortcutParityWord x₀) ∧
      (∀ t : ℕ, t + 2 < 38 * M →
        ¬ (shortcutParityWord x₀ t = true ∧ shortcutParityWord x₀ (t + 1) = true ∧
           shortcutParityWord x₀ (t + 2) = true)) ∧
      ascRunCount (38 * M) (shortcutParityWord x₀) = 11 * M ∧
      h2GlideAscCount (38 * M) (shortcutParityWord x₀) = 1) ∧
    (∀ L : ℕ, 1 ≤ L → IsStrictBallotWord L (shortcutParityWordNeg1 5)) ∧
    (∀ L : ℕ, h2GlideAscCount L (shortcutParityWordNeg1 5) ≤ 1) ∧
    (∀ C₉ : ℝ, 0 < C₉ → ∀ c : ℝ, c < 1 / Real.log gammaH2 →
      ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ x₀ : ℕ,
        3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
        IsStrictBallotWord L (shortcutParityWord x₀) →
        ¬ ((h2GlideAscCount L (shortcutParityWord x₀) : ℝ) ≤ c * Real.log (L : ℝ))) ∧
    (∃ (C_wu : ℝ) (M₀ : ℕ), 0 < C_wu ∧ 4 ≤ M₀ ∧
      ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ),
        M₀ ≤ u N → (∀ M : ℕ, N < M → u N + 2 ≤ u M) →
        ∃ K : ℕ, 1 ≤ K ∧ C_wu * (K : ℝ) ^ (10 : ℕ) < (u N : ℝ) ∧
          let L := syrDeltaS hu N K
          IsStrictBallotWord L (shortcutParityWord (u N)) ∧
          (1 / 40 : ℝ) * Real.log (u N : ℝ) ≤ (h2GlideAscCount L (shortcutParityWord (u N)) : ℝ)) ∧
    (christoffelCarryRhs 7 4 = 101 ∧ floorAlphaRotMinRhs 7 4 = 357 ∧
      3 * christoffelCarryRhs 7 4 < floorAlphaRotMinRhs 7 4 ∧
      christoffelCarryRhs 8 5 = 319 ∧ floorAlphaRotMinRhs 8 5 = 957 ∧
      3 * christoffelCarryRhs 8 5 = floorAlphaRotMinRhs 8 5) ∧
    (∀ {S m : ℕ}, 1 ≤ m → 2 * m < S → christoffelCarryRhs S m < (2 : ℤ) ^ S - (3 : ℤ) ^ m) ∧
    (∀ {c : ℤ}, 1 ≤ c → ∃ M₀ : ℕ, 2 ≤ M₀ ∧
      ∀ {w : List Bool} (xs : ℕ → ℤ),
        M₀ ≤ blockOnes w → 0 < blockDenom w → (2 : ℤ) ^ w.length ≤ 2 * (3 : ℤ) ^ blockOnes w →
        IsRotMinWord w → 1 ≤ xs 0 →
        (∀ j ≤ w.length, blockDenom w * xs j = c * blockCarry (wordRot w j)) →
        ∃ j < w.length, blockOnes (w.take j) = blockOnes w / 2 ∧
          0 < xs j ∧ xs j < (3 : ℤ) ^ (blockOnes w / 2) ∧
          xs j < (2 : ℤ) ^ (w.length - j)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨gammaH2_bounds,
   h2GlideAscCount_domination_chain,
   regime_b_111free_infinite_family_linear_ascRun_const_h2Glide,
   foil1a_neg1_at_five_h2Glide_const.2.1,
   foil1a_neg1_at_five_h2Glide_const.2.2.1,
   unconditional_log_h2GlideAsc_elimination,
   wall2_suffix_min_forces_log_h2GlideAsc,
   christoffel_vs_sb751_witnesses,
   fun hm hS => christoffelCarryRhs_lt_denom_of_two_mul_lt hm hS,
   fun hc => unconditional_hasTwoLogMeasure9_midpoint_biradix_lock _ hc,
   ⟨false, rfl⟩⟩

end

end CollatzAnalytic.H2GlideWuFloorAndChristoffelBiRadixCore

/- APAF Bioinformatics | H2GlideWuFloorAndChristoffelBiRadixCore.lean | Approved | 2026-12-30 -/
