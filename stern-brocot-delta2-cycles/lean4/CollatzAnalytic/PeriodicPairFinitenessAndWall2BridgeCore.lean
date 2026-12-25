/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.GeneralPeriodicBlockCentreBase
import CollatzAnalytic.ExponentialBallotHorizonAndSuffixRepulsionCore
import CollatzAnalytic.ConstantValSuperBlockWuFloorCore

/-!
# Arbitrary-Period Cycle Finiteness, All-`v` Recurrence, & Wall-2 Suffix-Minimum Bridge (`#633`)

Unifies three unconditional `0`-axiom Side-A results (zero `sorryAx`, zero `Lean.ofReduceBool`,
zero `maxHeartbeats` overrides; `collatz_conjecture_closed = false`):

1. **Pillar 1 (`GeneralPeriodicBlockCentreBase`):** Universal rational-centre homogeneous law,
   generalised Pillai dual divisibility lock, and Wu `κ = 9` effective finiteness of all positive
   `(P₁^L, P₂^M)` two-block cycles for every `c ≥ 1` and every ascending/descending pair
   `(P₁, P₂)` (contrasted with `3x + 5@19`, `3x + 5@23`, and `3x - 1@5`).
2. **Pillar 2 (`const_val_all_v_iter_centre_eq`):** Universal constant-valuation `v`-run
   (`∀ v ≥ 1`) shifted recurrence `2^(v * k) * ((2^v - 3) * x_k - c) = 3^k * ((2^v - 3) * x_0 - c)`,
   generalising `#630`'s `v ∈ {1, 2}` cases to all `v`.
3. **Pillar 3 (`wall2_suffix_min_forces_log_altRun_and_superBlock`):** Chains `#541`'s
   unconditional Wu `κ = 9` suffix-minimum ballot horizon with `#622` and `#632` to prove that
   every hypothetical non-periodic `3x + 1` Syracuse orbit `u` has strict-ballot shortcut word
   of length `L = syrDeltaS hu N K` at every sufficiently large strict suffix minimum `u N`,
   forcing BOTH `altRunCount L (shortcutParityWord (u N)) ≥ (1 / 40) * log (u N)` and
   `superBlockCount L (shortcutParityWord (u N)) ≥ (1 / 40) * log (u N)`.
-/

namespace CollatzAnalytic.PeriodicPairFinitenessAndWall2BridgeCore

noncomputable section

open scoped BigOperators Classical
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.SupercriticalConeSeriesSandwichAndParityFreeABCCore
open CollatzAnalytic.ExponentialBallotHorizonAndSuffixRepulsionCore
open CollatzAnalytic.BidirectionalTwoLogAltitudeContractionBase
open CollatzAnalytic.UnconditionalBlockCountWuFloorCore
open CollatzAnalytic.ConstantValSuperBlockCounterBase
open CollatzAnalytic.ConstantValSuperBlockContractionBase
open CollatzAnalytic.ConstantValSuperBlockWuFloorCore
open CollatzAnalytic.GeneralPeriodicBlockCentreBase

/-! ## 1. Pillar 2: Universal Constant-Valuation `v`-Run Recurrence (`∀ v ≥ 1`) -/

/-- **Universal All-`v` Constant-Valuation Recurrence (`0` Axioms).**
Generalises `#630`'s `v = 1, 2` shifted recurrences to every `v ≥ 1` and every `c : ℤ`. -/
theorem const_val_all_v_iter_centre_eq (v : ℕ) (c : ℤ) (x : ℕ → ℤ)
    (hrec : ∀ t : ℕ, (2 : ℤ) ^ v * x (t + 1) = 3 * x t + c) :
    ∀ k : ℕ,
      (2 : ℤ) ^ (v * k) * (((2 : ℤ) ^ v - 3) * x k - c) =
        (3 : ℤ) ^ k * (((2 : ℤ) ^ v - 3) * x 0 - c)
  | 0 => by simp
  | k + 1 => by
      have ih := const_val_all_v_iter_centre_eq v c x hrec k
      have h1 := block_one_step_centre_eq v 1 c 1 (x k) (x (k + 1)) (by simpa using hrec k)
      dsimp only at h1
      simp only [pow_one, mul_one] at h1
      rw [show v * (k + 1) = v * k + v by ring, pow_add, mul_assoc, h1,
        show (2 : ℤ) ^ (v * k) * (3 * (((2 : ℤ) ^ v - 3) * x k - c)) =
          3 * ((2 : ℤ) ^ (v * k) * (((2 : ℤ) ^ v - 3) * x k - c)) by ring,
        ih, pow_succ']
      ring

/-! ## 2. Pillar 3: Wall-2 `#541` Suffix-Minimum Bridge onto `#622` and `#632` -/

private lemma wall2_iter_pow2_mul (y k : ℕ) :
    ∀ j : ℕ, j ≤ k → iterShortcut j (2 ^ k * y) = 2 ^ (k - j) * y
  | 0, _ => by simp [iterShortcut]
  | j + 1, hj => by
      rw [iterShortcut_succ_right, wall2_iter_pow2_mul y k j (by omega)]
      have hdiv2 : 2 ∣ 2 ^ (k - j) := dvd_pow_self 2 (by omega)
      have hev : (2 ^ (k - j) * y) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left hdiv2 y)
      unfold shortcutStep; simp only [hev, ↓reduceIte]
      rw [show 2 ^ (k - j) = 2 ^ (k - (j + 1)) * 2 by
        rw [← pow_succ, show k - (j + 1) + 1 = k - j by omega]]
      rw [mul_right_comm, Nat.mul_div_cancel _ (by decide)]

private lemma wall2_iter_syrDeltaS {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ) :
    ∀ j : ℕ, iterShortcut (syrDeltaS hu N j) (u N) = u (N + j)
  | 0 => by simp [syrDeltaS, iterShortcut]
  | j + 1 => by
      have ih := wall2_iter_syrDeltaS hu N j
      have hsp : syrDeltaS hu N (j + 1) = syrDeltaS hu N j + syrExp u hu (N + j) := by
        unfold syrDeltaS; exact Finset.sum_range_succ _ j
      have hspec := (hu.2.2 (N + j)).choose_spec
      set a := syrExp u hu (N + j)
      have ha1 : 1 ≤ a := hspec.1
      have ha_eq : 2 ^ a * u (N + j + 1) = 3 * u (N + j) + 1 := hspec.2
      have hodd : u (N + j) % 2 = 1 := (hu.1 (N + j)).2
      rw [hsp, iterShortcut_add, ih, show a = 1 + (a - 1) by omega, iterShortcut_add]
      have hsc : iterShortcut 1 (u (N + j)) = 2 ^ (a - 1) * u (N + j + 1) := by
        change shortcutStep (u (N + j)) = _
        unfold shortcutStep; simp only [show u (N + j) % 2 ≠ 0 by omega, ↓reduceIte]
        have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha1]
        rw [← ha_eq, hpow, mul_assoc, Nat.mul_div_right _ (by decide)]
      rw [hsc, wall2_iter_pow2_mul (u (N + j + 1)) (a - 1) (a - 1) le_rfl]
      simp [show N + (j + 1) = N + j + 1 by omega]

private lemma wall2_syr_step_parity {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N j i : ℕ)
    (hi : i < syrExp u hu (N + j)) :
    shortcutParityWord (u N) (syrDeltaS hu N j + i) = decide (i = 0) := by
  have hit := wall2_iter_syrDeltaS hu N j
  have hspec := (hu.2.2 (N + j)).choose_spec
  set a := syrExp u hu (N + j)
  have ha1 : 1 ≤ a := hspec.1
  have ha_eq : 2 ^ a * u (N + j + 1) = 3 * u (N + j) + 1 := hspec.2
  have hodd : u (N + j) % 2 = 1 := (hu.1 (N + j)).2
  unfold shortcutParityWord
  rw [iterShortcut_add, hit]
  cases i with
  | zero => simp [iterShortcut, hodd]
  | succ r =>
      have hsc : iterShortcut 1 (u (N + j)) = 2 ^ (a - 1) * u (N + j + 1) := by
        change shortcutStep (u (N + j)) = _
        unfold shortcutStep; simp only [show u (N + j) % 2 ≠ 0 by omega, ↓reduceIte]
        have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha1]
        rw [← ha_eq, hpow, mul_assoc, Nat.mul_div_right _ (by decide)]
      rw [show r + 1 = 1 + r by omega, iterShortcut_add, hsc,
        wall2_iter_pow2_mul (u (N + j + 1)) (a - 1) r (by omega)]
      have hdiv2 : 2 ∣ 2 ^ (a - 1 - r) := dvd_pow_self 2 (by omega)
      have hev : (2 ^ (a - 1 - r) * u (N + j + 1)) % 2 = 0 :=
        Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left hdiv2 _)
      simp [hev]

private lemma wall2_onesTotal_interval {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ) :
    ∀ j : ℕ,
      onesTotal (syrDeltaS hu N j) (shortcutParityWord (u N)) = j ∧
      ∀ t : ℕ, syrDeltaS hu N j < t → t ≤ syrDeltaS hu N (j + 1) →
        onesTotal t (shortcutParityWord (u N)) = j + 1
  | 0 => by
      have hbase : onesTotal 0 (shortcutParityWord (u N)) = 0 := rfl
      refine ⟨by simpa [syrDeltaS] using hbase, fun t ht_lo ht_hi => ?_⟩
      have hs0 : syrDeltaS hu N 0 = 0 := by simp [syrDeltaS]
      have hs1 : syrDeltaS hu N 1 = syrExp u hu N := by simp [syrDeltaS]
      rw [hs0] at ht_lo; rw [hs1] at ht_hi
      have hinc : ∀ i : ℕ, 1 ≤ i → i ≤ syrExp u hu N →
          onesTotal i (shortcutParityWord (u N)) = 1 := by
        intro i hi1 hi2
        induction i with
        | zero => omega
        | succ r ih =>
            rw [onesTotal_succ_eq]
            have hp := wall2_syr_step_parity hu N 0 r (by simpa using hi2)
            rw [hs0, zero_add] at hp
            cases r with
            | zero => simp [hbase, hp]
            | succ r' =>
                rw [ih (by omega) (by omega), hp]; simp
      exact hinc t ht_lo ht_hi
  | j + 1 => by
      have ih := wall2_onesTotal_interval hu N j
      have hs_j1 : syrDeltaS hu N (j + 1) = syrDeltaS hu N j + syrExp u hu (N + j) := by
        unfold syrDeltaS; exact Finset.sum_range_succ _ j
      have ha_pos : 1 ≤ syrExp u hu (N + j) := (hu.2.2 (N + j)).choose_spec.1
      have hat_eq : onesTotal (syrDeltaS hu N (j + 1)) (shortcutParityWord (u N)) = j + 1 :=
        ih.2 (syrDeltaS hu N (j + 1)) (by omega) le_rfl
      refine ⟨hat_eq, fun t ht_lo ht_hi => ?_⟩
      have hs_j2 : syrDeltaS hu N (j + 2) = syrDeltaS hu N (j + 1) + syrExp u hu (N + (j + 1)) := by
        unfold syrDeltaS; exact Finset.sum_range_succ _ (j + 1)
      have hinc : ∀ i : ℕ, 1 ≤ i → i ≤ syrExp u hu (N + (j + 1)) →
          onesTotal (syrDeltaS hu N (j + 1) + i) (shortcutParityWord (u N)) = j + 2 := by
        intro i hi1 hi2
        induction i with
        | zero => omega
        | succ r ih_i =>
            rw [show syrDeltaS hu N (j + 1) + (r + 1) = (syrDeltaS hu N (j + 1) + r) + 1 by omega,
              onesTotal_succ_eq]
            have hp := wall2_syr_step_parity hu N (j + 1) r (by omega)
            cases r with
            | zero =>
                rw [add_zero] at hp
                simp [hat_eq, hp]
            | succ r' => rw [ih_i (by omega) (by omega), hp]; simp
      have ht_hi' : t ≤ syrDeltaS hu N (j + 2) := by simpa [show j + 1 + 1 = j + 2 by omega] using ht_hi
      simpa [show syrDeltaS hu N (j + 1) + (t - syrDeltaS hu N (j + 1)) = t by omega] using
        hinc (t - syrDeltaS hu N (j + 1)) (by omega) (by omega)

private lemma wall2_syrDeltaS_strictMono {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ) :
    StrictMono (syrDeltaS hu N) :=
  strictMono_nat_of_lt_succ fun j => by
    have hs : syrDeltaS hu N (j + 1) = syrDeltaS hu N j + syrExp u hu (N + j) := by
      unfold syrDeltaS; exact Finset.sum_range_succ _ j
    have ha : 1 ≤ syrExp u hu (N + j) := (hu.2.2 (N + j)).choose_spec.1
    omega

lemma wall2_strict_ballot_from_syr_cones {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    (N K : ℕ) (hcones : ∀ j : ℕ, 1 ≤ j → j ≤ K → 2 ^ syrDeltaS hu N j < 3 ^ j) :
    IsStrictBallotWord (syrDeltaS hu N K) (shortcutParityWord (u N)) := by
  intro t ht1 htL
  have hmono := wall2_syrDeltaS_strictMono hu N
  have hex : ∃ j : ℕ, t ≤ syrDeltaS hu N (j + 1) := ⟨K, le_trans htL (hmono (by omega : K < K + 1)).le⟩
  set j := Nat.find hex
  have hj_hi : t ≤ syrDeltaS hu N (j + 1) := Nat.find_spec hex
  have hj_lo : syrDeltaS hu N j < t := by
    by_cases h0 : j = 0
    · rw [h0]; simp [syrDeltaS]; omega
    · have hnot := Nat.find_min hex (show j - 1 < j by omega)
      rw [show j - 1 + 1 = j by omega] at hnot; omega
  have hj_lt_K : j < K := by
    by_contra hge
    have : syrDeltaS hu N K ≤ syrDeltaS hu N j := hmono.monotone (by omega)
    omega
  have ho := (wall2_onesTotal_interval hu N j).2 t hj_lo hj_hi
  rw [ho]
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hj_hi)
    (hcones (j + 1) (by omega) (by omega))

/-- **Unconditional Wall-2 Suffix-Minimum `altRunCount` & `superBlockCount` Lower Bound (`0` Axioms).**
Chains `#541` with `#622` and `#632`: every sufficiently large strict suffix minimum `u N` of any
non-periodic `3x + 1` Syracuse orbit emits a strict-ballot shortcut word of length `L = syrDeltaS hu N K`
satisfying both `altRunCount L w ≥ (1 / 40) * log (u N)` and `superBlockCount L w ≥ (1 / 40) * log (u N)`. -/
theorem wall2_suffix_min_forces_log_altRun_and_superBlock :
    ∃ (C_wu : ℝ) (M₀ : ℕ), 0 < C_wu ∧ 4 ≤ M₀ ∧
      ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ),
        M₀ ≤ u N → (∀ M : ℕ, N < M → u N + 2 ≤ u M) →
        ∃ K : ℕ, 1 ≤ K ∧ C_wu * (K : ℝ) ^ (10 : ℕ) < (u N : ℝ) ∧
          let L := syrDeltaS hu N K
          IsStrictBallotWord L (shortcutParityWord (u N)) ∧
          (1 / 40 : ℝ) * Real.log (u N : ℝ) ≤ (altRunCount L (shortcutParityWord (u N)) : ℝ) ∧
          (1 / 40 : ℝ) * Real.log (u N : ℝ) ≤ (superBlockCount L (shortcutParityWord (u N)) : ℝ) := by
  obtain ⟨C_wu, _, hCwu_pos, _, h541⟩ := unconditional_wu_exponential_ballot_horizon_and_repulsion
  set C₉ : ℝ := 6 * C_wu
  have hC9_pos : 0 < C₉ := by dsimp [C₉]; positivity
  have hlg_lt1 : Real.log gammaSuper < 1 := by
    have : gammaSuper ≤ 2 := by linarith [gammaSuper_bounds.2.2.1, log2_3_tight_bounds_bi.2]
    exact lt_of_le_of_lt (Real.log_le_log (by linarith [gammaSuper_bounds.1]) this)
      (by linarith [Real.log_two_lt_d9])
  have hc_sup : (1 : ℝ) < 2 / Real.log gammaSuper := by
    rw [lt_div_iff₀ (Real.log_pos (by linarith [gammaSuper_bounds.1]))]; linarith
  have hc_bi : (1 : ℝ) < 2 / Real.log gammaBi := by
    have hlog_bi : 0 < Real.log gammaBi := Real.log_pos (by linarith [gammaSuper_bounds.1, gammaBi_lt_gammaBL_lt_log2_3.1])
    have hlt_s : Real.log gammaBi < Real.log gammaSuper :=
      Real.log_lt_log (by linarith [gammaBi_lt_gammaBL_lt_log2_3.1]) gammaSuper_bounds.2.1
    exact lt_trans hc_sup (div_lt_div_of_pos_left (by norm_num) hlog_bi hlt_s)
  obtain ⟨L_bi, _, hbi_el⟩ := unconditional_log_alt_run_elimination_below_2_over_log_gammaBi C₉ hC9_pos 1 hc_bi
  obtain ⟨L_sup, _, hsup_el⟩ := unconditional_log_superblock_elimination_below_2_over_log_gammaSuper C₉ hC9_pos 1 hc_sup
  set L_req : ℕ := max (max L_bi L_sup) 4
  set M₀ : ℕ := max 4 (max (Nat.ceil (2 * C_wu * ((L_req : ℝ) ^ (10 : ℕ))))
    (Nat.ceil ((2 * C_wu) ^ (2 : ℕ))))
  refine ⟨C_wu, M₀, hCwu_pos, le_max_left _ _, fun {u} hu N hM₀ hrec => ?_⟩
  have huN_pos : (0 : ℝ) < (u N : ℝ) := by exact_mod_cast (hu.1 N).1
  have huN_ge_Lreq : 2 * C_wu * ((L_req : ℝ) ^ (10 : ℕ)) ≤ (u N : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hM₀)))
  have huN_ge_sq : (2 * C_wu) ^ (2 : ℕ) ≤ (u N : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hM₀)))
  set rK : ℝ := ((u N : ℝ) / (2 * C_wu)) ^ ((1 : ℝ) / 10)
  have hrK_ge_Lreq : (L_req : ℝ) ≤ rK := by
    have hdiv : (L_req : ℝ) ^ (10 : ℕ) ≤ (u N : ℝ) / (2 * C_wu) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hpow := Real.rpow_le_rpow (by positivity) hdiv (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rwa [← Real.rpow_natCast (L_req : ℝ) 10, ← Real.rpow_mul (by positivity),
      show ((10 : ℕ) : ℝ) * (1 / 10 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
  set K : ℕ := Nat.floor rK
  have hK_ge_Lreq : L_req ≤ K := Nat.le_floor hrK_ge_Lreq
  have hK1 : 1 ≤ K := by omega
  have hK_rpow : (K : ℝ) ^ (10 : ℕ) ≤ (u N : ℝ) / (2 * C_wu) := by
    have hK_le : (K : ℝ) ≤ rK := Nat.floor_le (by positivity)
    have hp := Real.rpow_le_rpow (Nat.cast_nonneg K) hK_le (by norm_num : (0 : ℝ) ≤ 10)
    have hrp : rK ^ (10 : ℝ) = (u N : ℝ) / (2 * C_wu) := by
      dsimp only [rK]; rw [← Real.rpow_mul (by positivity),
        show (1 / 10 : ℝ) * 10 = 1 by norm_num, Real.rpow_one]
    rwa [hrp, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hp
  have hK_big : C_wu * (K : ℝ) ^ (10 : ℕ) < (u N : ℝ) := by
    have hle := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C_wu)).mp hK_rpow
    linarith
  have hcones : ∀ j : ℕ, 1 ≤ j → j ≤ K → 2 ^ syrDeltaS hu N j < 3 ^ j := by
    intro j hj1 hjK
    have hj_big : C_wu * (j : ℝ) ^ (10 : ℕ) < (u N : ℝ) := by
      have hp : (j : ℝ) ^ (10 : ℕ) ≤ (K : ℝ) ^ (10 : ℕ) :=
        pow_le_pow_left₀ (Nat.cast_nonneg j) (by exact_mod_cast hjK) 10
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hp hCwu_pos.le) hK_big
    exact (h541 hu hj1 hrec hj_big).1
  set L : ℕ := syrDeltaS hu N K
  have hbal : IsStrictBallotWord L (shortcutParityWord (u N)) :=
    wall2_strict_ballot_from_syr_cones hu N K hcones
  have hKL : K ≤ L := syrDeltaS_ge_steps hu N K
  have hK1_pow : (u N : ℝ) / (2 * C_wu) ≤ ((K + 1 : ℕ) : ℝ) ^ (10 : ℕ) := by
    have hlt : rK < ((K + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one rK
    have hp := Real.rpow_le_rpow (by positivity) hlt.le (by norm_num : (0 : ℝ) ≤ 10)
    have hrp : rK ^ (10 : ℝ) = (u N : ℝ) / (2 * C_wu) := by
      dsimp only [rK]; rw [← Real.rpow_mul (by positivity),
        show (1 / 10 : ℝ) * 10 = 1 by norm_num, Real.rpow_one]
    rwa [hrp, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hp
  have hwu_uN : 3 * (u N : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) := by
    have hu_le_K1 : (u N : ℝ) ≤ 2 * C_wu * ((K + 1 : ℕ) : ℝ) ^ (10 : ℕ) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * C_wu)).mp hK1_pow; linarith
    have hL1 : ((K + 1 : ℕ) : ℝ) ^ (10 : ℕ) ≤ ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : K + 1 ≤ L + 1)) 10
    dsimp only [C₉]; nlinarith
  have hL_bi : L_bi ≤ L := by omega
  have hL_sup : L_sup ≤ L := by omega
  have hbi_gt : 1 * Real.log (L : ℝ) < (altRunCount L (shortcutParityWord (u N)) : ℝ) := by
    by_contra hle; exact hbi_el L hL_bi (u N) hwu_uN hbal (not_lt.mp hle)
  have hsup_gt : 1 * Real.log (L : ℝ) < (superBlockCount L (shortcutParityWord (u N)) : ℝ) := by
    by_contra hle; exact hsup_el L hL_sup (u N) hwu_uN hbal (not_lt.mp hle)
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
      rw [Real.mul_self_sqrt huN_pos.le] at hm
      linarith
    have h20 : (u N : ℝ) ≤ (2 * (L : ℝ)) ^ (20 : ℕ) := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hsqrt_le.trans h2L) 2
      rwa [Real.sq_sqrt huN_pos.le, ← pow_mul] at hsq
    have hlg := Real.log_le_log huN_pos h20
    rw [Real.log_pow, show ((20 : ℕ) : ℝ) = 20 by norm_num] at hlg
    have hL4 : 4 ≤ L := by omega
    have hL_sq : 2 * (L : ℝ) ≤ (L : ℝ) ^ (2 : ℕ) := by
      have : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL4
      nlinarith
    have hlog_2L : Real.log (2 * (L : ℝ)) ≤ 2 * Real.log (L : ℝ) := by
      have h := Real.log_le_log (by positivity) hL_sq
      rwa [Real.log_pow, show ((2 : ℕ) : ℝ) = 2 by norm_num] at h
    linarith
  exact ⟨K, hK1, hK_big, hbal, by linarith, by linarith⟩

/-- **Principal `#633` Bundle (`0` Axioms, Honest Non-Closure).** -/
theorem general_periodic_pair_finiteness_and_wall2_suffix_min_blockcount_core :
    ((∀ (c : ℤ), 1 ≤ c → ∀ (P₁ P₂ : List Bool),
        IsAscendingBlock P₁ → IsDescendingBlock P₂ →
        {p : ℕ × ℕ × ℤ | IsPosGeneralTwoBlockCycle c P₁ P₂ p}.Finite) ∧
      IsPosGeneralTwoBlockCycle 5 [true] [true, false, false] (2, 1, 19) ∧
      IsPosGeneralTwoBlockCycle 5 [true] [true, false] (1, 2, 23) ∧
      IsPosGeneralTwoBlockCycle (-1) [true] [true, false] (1, 1, 5)) ∧
    (∀ (v : ℕ) (c : ℤ) (x : ℕ → ℤ),
      (∀ t : ℕ, (2 : ℤ) ^ v * x (t + 1) = 3 * x t + c) →
      ∀ k : ℕ, (2 : ℤ) ^ (v * k) * (((2 : ℤ) ^ v - 3) * x k - c) =
        (3 : ℤ) ^ k * (((2 : ℤ) ^ v - 3) * x 0 - c)) ∧
    (∃ (C_wu : ℝ) (M₀ : ℕ), 0 < C_wu ∧ 4 ≤ M₀ ∧
      ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ),
        M₀ ≤ u N → (∀ M : ℕ, N < M → u N + 2 ≤ u M) →
        ∃ K : ℕ, 1 ≤ K ∧ C_wu * (K : ℝ) ^ (10 : ℕ) < (u N : ℝ) ∧
          let L := syrDeltaS hu N K
          IsStrictBallotWord L (shortcutParityWord (u N)) ∧
          (1 / 40 : ℝ) * Real.log (u N : ℝ) ≤ (altRunCount L (shortcutParityWord (u N)) : ℝ) ∧
          (1 / 40 : ℝ) * Real.log (u N : ℝ) ≤ (superBlockCount L (shortcutParityWord (u N)) : ℝ)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨all_general_twoBlock_pos_cycles_finite_and_sharp,
    const_val_all_v_iter_centre_eq,
    wall2_suffix_min_forces_log_altRun_and_superBlock,
    ⟨false, rfl⟩⟩

end

end CollatzAnalytic.PeriodicPairFinitenessAndWall2BridgeCore

/- APAF Bioinformatics | PeriodicPairFinitenessAndWall2BridgeCore.lean | Approved | 2026-12-24 -/
