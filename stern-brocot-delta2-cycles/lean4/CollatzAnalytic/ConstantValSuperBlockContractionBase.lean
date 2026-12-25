/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ConstantValSuperBlockCounterBase

/-!
# `u = 1` Glide Telescoping & Sub-`(log₂ 3)²` Super-Block Contraction (`#632` Base)

Proves unconditionally (`0` axioms) that every two consecutive ascending (`u ≥ 2`) valleys
separated by any number of `u = 1` glide valleys satisfy `A_c + 12 ≤ gammaSuper ^ 2 * (A_a + 12)`
with `gammaSuper < log 3 / log 2`, yielding `time_from_asc_bound` requiring `3 ≤ v_m` only for
`m ≤ k` (avoiding any edge case at the exit valley `k + 1`).
-/

namespace CollatzAnalytic.ConstantValSuperBlockContractionBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.IterShortcutRunPairExtractionBase
open CollatzAnalytic.BugeaudLaurentTwoAdicRatioBase
open CollatzAnalytic.UnconditionalSubLog23RunPairAltitudeBase
open CollatzAnalytic.BidirectionalTwoLogAltitudeContractionBase
open CollatzAnalytic.UnconditionalBlockCountWuFloorCore
open CollatzAnalytic.ConstantValSuperBlockCounterBase

/-- Explicit height-fraction threshold for super-block contraction `η_super = 1 / 10^10`. -/
def etaSuperBL : ℝ := 1 / 10000000000

/-- Explicit strict sub-`(log₂ 3)²` saving `ε_super = 5 / 10^11`. -/
def epsSuper : ℝ := 5 / 100000000000

/-- Unconditional two-ascending-valley super-block growth base `gammaSuper < log₂ 3`. -/
noncomputable def gammaSuper : ℝ := Real.sqrt ((Real.log 3 / Real.log 2) ^ 2 - epsSuper)

lemma gammaSuper_sq_eq : gammaSuper ^ 2 = (Real.log 3 / Real.log 2) ^ 2 - epsSuper := by
  unfold gammaSuper; exact Real.sq_sqrt (by unfold epsSuper; nlinarith [log2_3_tight_bounds_bi.1])

lemma gammaSuper_bounds :
    (3 / 2 : ℝ) < gammaSuper ∧ gammaBi < gammaSuper ∧ gammaSuper < Real.log 3 / Real.log 2 ∧
    (2 : ℝ) < gammaSuper ^ 2 ∧
    2 / Real.log (Real.log 3 / Real.log 2) < 2 / Real.log gammaSuper := by
  have hα := log2_3_tight_bounds_bi.1
  have hsq := gammaSuper_sq_eq
  have hsq_bi := gammaBi_sq_eq
  have hnn : 0 ≤ gammaSuper := Real.sqrt_nonneg _
  have hnn_bi : 0 ≤ gammaBi := Real.sqrt_nonneg _
  have he : epsSuper < epsRunBi := by unfold epsSuper epsRunBi; norm_num
  have hgt_32 : (3 / 2 : ℝ) < gammaSuper := by unfold epsSuper at hsq; nlinarith
  have hgt_bi : gammaBi < gammaSuper := by nlinarith
  have hlt_a : gammaSuper < Real.log 3 / Real.log 2 := by unfold epsSuper at hsq; nlinarith
  have hgt2 : (2 : ℝ) < gammaSuper ^ 2 := by unfold epsSuper at hsq; nlinarith
  have hlog_g : 0 < Real.log gammaSuper := Real.log_pos (by linarith)
  have hlog_lt : Real.log gammaSuper < Real.log (Real.log 3 / Real.log 2) :=
    Real.log_lt_log (by linarith) hlt_a
  exact ⟨hgt_32, hgt_bi, hlt_a, hgt2, div_lt_div_of_pos_left (by norm_num) hlog_g hlog_lt⟩

private lemma cbl_etaSuperBL_six_bound :
    6 * (C_BL : ℝ) * etaSuperBL * (Real.log (1 / etaSuperBL)) ^ 2 ≤ 1 / 2 := by
  have hlog : Real.log (1 / etaSuperBL) ≤ 34 * Real.log 2 := by
    have h1 : 1 / etaSuperBL ≤ (2 : ℝ) ^ (34 : ℕ) := by unfold etaSuperBL; norm_num
    have h2 := Real.log_le_log (by unfold etaSuperBL; norm_num) h1
    rw [Real.log_pow] at h2; push_cast at h2; exact h2
  have hnn : 0 ≤ Real.log (1 / etaSuperBL) := Real.log_nonneg (by unfold etaSuperBL; norm_num)
  have hsq : (Real.log (1 / etaSuperBL)) ^ 2 ≤ (34 * 0.694 : ℝ) ^ 2 := by
    have : Real.log (1 / etaSuperBL) ≤ 34 * 0.694 := hlog.trans (by linarith [Real.log_two_lt_d9])
    nlinarith only [hnn, this]
  calc 6 * (C_BL : ℝ) * etaSuperBL * (Real.log (1 / etaSuperBL)) ^ 2
      ≤ 6 * (C_BL : ℝ) * etaSuperBL * (34 * 0.694 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by unfold C_BL etaSuperBL; positivity)
    _ ≤ 1 / 2 := by unfold C_BL etaSuperBL; norm_num

lemma strict_ballot_seed_ge_three_and_u0_ge_two {x₀ L : ℕ} (hL : 4 ≤ L)
    (hbal : IsStrictBallotWord L (shortcutParityWord x₀)) :
    3 ≤ x₀ ∧ x₀ % 2 = 1 ∧ 2 ≤ orbitRunU x₀ 0 := by
  have h1 := hbal 1 le_rfl (by omega)
  have h2 := hbal 2 (by omega) (by omega)
  have ho1 : onesTotal 1 (shortcutParityWord x₀) = if shortcutParityWord x₀ 0 = true then 1 else 0 := by
    rw [onesTotal_succ_eq, show onesTotal 0 (shortcutParityWord x₀) = 0 by simp [onesTotal], zero_add]
  have ho2 : onesTotal 2 (shortcutParityWord x₀) =
      onesTotal 1 (shortcutParityWord x₀) + if shortcutParityWord x₀ 1 = true then 1 else 0 :=
    onesTotal_succ_eq 1 _
  have hw0 : shortcutParityWord x₀ 0 = true := by
    by_contra h; simp [h] at ho1; rw [ho1] at h1; norm_num at h1
  have hw1 : shortcutParityWord x₀ 1 = true := by
    by_contra h
    have hw0t : shortcutParityWord x₀ 0 = true := hw0
    rw [hw0t, if_pos rfl] at ho1
    rw [ho1, if_neg h, add_zero] at ho2
    rw [ho2] at h2; norm_num at h2
  have hx_odd : x₀ % 2 = 1 := by
    simp only [shortcutParityWord, iterShortcut, beq_iff_eq] at hw0; exact hw0
  have hx1_odd : shortcutStep x₀ % 2 = 1 := by
    simp only [shortcutParityWord, iterShortcut, beq_iff_eq] at hw1; exact hw1
  have hx_mod4 : x₀ % 4 = 3 := by
    have : shortcutStep x₀ = (3 * x₀ + 1) / 2 := by
      simp only [shortcutStep, show x₀ % 2 ≠ 0 by omega, ↓reduceIte]
    rw [this] at hx1_odd; omega
  have hu0 : 2 ≤ orbitRunU x₀ 0 := by
    have h4 : 2 ^ 2 ∣ x₀ + 1 := by omega
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) (by omega : x₀ + 1 ≠ 0)).mp h4
  exact ⟨by omega, hx_odd, hu0⟩

/-- Total shortcut steps across `M` consecutive `u = 1` glide valleys starting at `a + 1`. -/
noncomputable def glideTime (x₀ a M : ℕ) : ℕ :=
  ∑ j ∈ Finset.range M, (1 + orbitRunR x₀ (a + 1 + j))

private lemma u_eq_one_step_identities {x₀ m : ℕ}
    (hx₀_pos : 1 ≤ x₀) (hx₀_odd : x₀ % 2 = 1) (hu1 : orbitRunU x₀ m = 1) :
    2 ^ (1 + orbitRunR x₀ m) * valleyState x₀ (m + 1) = 3 * valleyState x₀ m + 1 ∧
    2 ^ (1 + orbitRunR x₀ m) * (valleyState x₀ (m + 1) + 1) =
      3 * (valleyState x₀ m + 1) + 2 * (2 ^ orbitRunR x₀ m - 1) ∧
    valleyState x₀ (m + 1) ≤ valleyState x₀ m ∧
    (3 ≤ valleyState x₀ m →
      2 ^ (1 + orbitRunR x₀ m) * (valleyState x₀ (m + 1) - 1) ≤ 3 * (valleyState x₀ m - 1)) := by
  have hsp := valleyState_spec hx₀_pos hx₀_odd m
  have hst := runPair_step_spec hsp.1 hsp.2.1
  dsimp only at hst
  have hq : valleyState x₀ m + 1 = 2 * orbitRunQ x₀ m := by
    have := hsp.2.2.2.2.2.2.2.2.1; rw [hu1, pow_one] at this; exact this
  have hrm : 3 * orbitRunQ x₀ m - 1 = 2 ^ orbitRunR x₀ m * valleyState x₀ (m + 1) := by
    have hh := hst.2.2.2.2.2.2.2.1
    change 3 ^ runPairU (valleyState x₀ m) * runPairQ (valleyState x₀ m) - 1 =
      2 ^ runPairR (valleyState x₀ m) * runPairNext (valleyState x₀ m) at hh
    change 3 ^ orbitRunU x₀ m * orbitRunQ x₀ m - 1 =
      2 ^ orbitRunR x₀ m * valleyState x₀ (m + 1) at hh
    rwa [hu1, pow_one] at hh
  have h2r_pos : 1 ≤ 2 ^ orbitRunR x₀ m := Nat.one_le_two_pow
  have h2r_ge2 : 2 ≤ 2 ^ orbitRunR x₀ m := Nat.le_self_pow (by omega : orbitRunR x₀ m ≠ 0) 2
  have hmul : 2 ^ (1 + orbitRunR x₀ m) * valleyState x₀ (m + 1) = 3 * valleyState x₀ m + 1 := by
    rw [pow_add, pow_one, mul_assoc, ← hrm]
    have : 1 ≤ 3 * orbitRunQ x₀ m := by have := hsp.2.2.2.2.2.2.1; omega
    omega
  have hmul1 : 2 ^ (1 + orbitRunR x₀ m) * (valleyState x₀ (m + 1) + 1) =
      3 * (valleyState x₀ m + 1) + 2 * (2 ^ orbitRunR x₀ m - 1) := by
    rw [mul_add, mul_one, hmul, pow_add, pow_one]; omega
  have hle : valleyState x₀ (m + 1) ≤ valleyState x₀ m := by
    have h4 : 4 ≤ 2 ^ (1 + orbitRunR x₀ m) := by rw [pow_add, pow_one]; omega
    have h1 : 4 * valleyState x₀ (m + 1) ≤ 3 * valleyState x₀ m + 1 := by
      calc 4 * valleyState x₀ (m + 1) ≤ 2 ^ (1 + orbitRunR x₀ m) * valleyState x₀ (m + 1) :=
            Nat.mul_le_mul_right _ h4
        _ = 3 * valleyState x₀ m + 1 := hmul
    omega
  have hsub : 3 ≤ valleyState x₀ m →
      2 ^ (1 + orbitRunR x₀ m) * (valleyState x₀ (m + 1) - 1) ≤ 3 * (valleyState x₀ m - 1) := by
    intro h3
    have h4 : 4 ≤ 2 ^ (1 + orbitRunR x₀ m) := by rw [pow_add, pow_one]; omega
    have hv1 : 1 ≤ valleyState x₀ (m + 1) := (valleyState_spec hx₀_pos hx₀_odd (m + 1)).1
    zify [hv1, (by omega : 1 ≤ valleyState x₀ m)] at hmul ⊢
    have h4z : (4 : ℤ) ≤ (2 : ℤ) ^ (1 + orbitRunR x₀ m) := by exact_mod_cast h4
    linarith
  exact ⟨hmul, hmul1, hle, hsub⟩

private lemma glide_telescope_spec {x₀ a : ℕ}
    (hx₀_pos : 1 ≤ x₀) (hx₀_odd : x₀ % 2 = 1) :
    ∀ M : ℕ,
      (∀ j < M, orbitRunU x₀ (a + 1 + j) = 1 ∧ 3 ≤ valleyState x₀ (a + 1 + j)) →
      2 * M ≤ glideTime x₀ a M ∧
      2 ^ glideTime x₀ a M * (valleyState x₀ (a + 1 + M) - 1) ≤
        3 ^ M * (valleyState x₀ (a + 1) - 1) ∧
      (∃ D_M : ℕ, Odd D_M ∧ D_M < 2 ^ (orbitRunR x₀ a + 2 * glideTime x₀ a M) ∧
        2 ^ (orbitRunR x₀ a + glideTime x₀ a M) * (valleyState x₀ (a + 1 + M) + 1) =
          3 ^ (orbitRunU x₀ a + M) * orbitRunQ x₀ a + D_M) := by
  intro M; induction M with
  | zero =>
      intro _
      have hsp := valleyState_spec hx₀_pos hx₀_odd a
      have hsp1 := valleyState_spec hx₀_pos hx₀_odd (a + 1)
      have h2r_pos : 1 ≤ 2 ^ orbitRunR x₀ a := Nat.one_le_two_pow
      have h2r_ge2 : 2 ≤ 2 ^ orbitRunR x₀ a := Nat.le_self_pow (by omega : orbitRunR x₀ a ≠ 0) 2
      have hoddD : Odd (2 ^ orbitRunR x₀ a - 1) := by
        have hev : Even (2 ^ orbitRunR x₀ a) := ⟨2 ^ (orbitRunR x₀ a - 1), by
          have : 2 ^ orbitRunR x₀ a = 2 * 2 ^ (orbitRunR x₀ a - 1) := by
            calc 2 ^ orbitRunR x₀ a = 2 ^ ((orbitRunR x₀ a - 1) + 1) := by congr 1; omega
              _ = 2 * 2 ^ (orbitRunR x₀ a - 1) := pow_succ' 2 _
          omega⟩
        rcases hev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      have heq0 : 2 ^ orbitRunR x₀ a * (valleyState x₀ (a + 1) + 1) =
          3 ^ orbitRunU x₀ a * orbitRunQ x₀ a + (2 ^ orbitRunR x₀ a - 1) := by
        have hz := hsp.2.2.2.2.2.2.2.2.2
        have hnat : 2 ^ (orbitRunR x₀ a + orbitRunU x₀ (a + 1)) * orbitRunQ x₀ (a + 1) =
            3 ^ orbitRunU x₀ a * orbitRunQ x₀ a + (2 ^ orbitRunR x₀ a - 1) := by
          zify [h2r_pos]; linarith
        rwa [pow_add, mul_assoc, ← hsp1.2.2.2.2.2.2.2.2.1] at hnat
      exact ⟨by simp [glideTime], by simp [glideTime],
        ⟨2 ^ orbitRunR x₀ a - 1, hoddD, by simp [glideTime], by simpa [glideTime] using heq0⟩⟩
  | succ M ih =>
      intro hgl
      obtain ⟨h2M, hdrop, ⟨D_M, hoddD, hD_lt, heqD⟩⟩ := ih (fun j hj => hgl j (by omega))
      obtain ⟨hu1, h3v⟩ := hgl M (by omega)
      set m := a + 1 + M
      set g' := 1 + orbitRunR x₀ m
      have hsp_m := valleyState_spec hx₀_pos hx₀_odd m
      have hg'_ge2 : 2 ≤ g' := by dsimp only [g']; omega
      have ⟨_, hmul1, _, hsub⟩ := u_eq_one_step_identities hx₀_pos hx₀_odd hu1
      have hgt_succ : glideTime x₀ a (M + 1) = glideTime x₀ a M + g' := by
        unfold glideTime; rw [Finset.sum_range_succ]
      have hdrop' : 2 ^ glideTime x₀ a (M + 1) * (valleyState x₀ (a + 1 + (M + 1)) - 1) ≤
          3 ^ (M + 1) * (valleyState x₀ (a + 1) - 1) := by
        rw [hgt_succ, pow_add, show a + 1 + (M + 1) = m + 1 by omega]
        calc 2 ^ glideTime x₀ a M * 2 ^ g' * (valleyState x₀ (m + 1) - 1)
            = 2 ^ glideTime x₀ a M * (2 ^ g' * (valleyState x₀ (m + 1) - 1)) := by ring
          _ ≤ 2 ^ glideTime x₀ a M * (3 * (valleyState x₀ m - 1)) := Nat.mul_le_mul_left _ (hsub h3v)
          _ = 3 * (2 ^ glideTime x₀ a M * (valleyState x₀ m - 1)) := by ring
          _ ≤ 3 * (3 ^ M * (valleyState x₀ (a + 1) - 1)) := Nat.mul_le_mul_left 3 hdrop
          _ = 3 ^ (M + 1) * (valleyState x₀ (a + 1) - 1) := by rw [pow_succ']; ring
      set R := glideTime x₀ a M
      set r_a := orbitRunR x₀ a
      set D_next := 3 * D_M + 2 ^ (r_a + R + 1) * (2 ^ orbitRunR x₀ m - 1)
      have hodd_next : Odd D_next := by
        rcases hoddD with ⟨k, hk⟩
        rcases dvd_pow_self 2 (by omega : r_a + R + 1 ≠ 0) with ⟨t, ht⟩
        exact ⟨3 * k + 1 + t * (2 ^ orbitRunR x₀ m - 1), by dsimp only [D_next]; rw [hk, ht]; ring⟩
      have hD_next_lt : D_next < 2 ^ (r_a + 2 * (R + g')) := by
        have h1 : 3 * D_M < 2 ^ (r_a + 2 * R + 2 * g' - 1) := by
          calc 3 * D_M < 4 * 2 ^ (r_a + 2 * R) := by omega
            _ = 2 ^ (r_a + 2 * R + 2) := by rw [pow_add]; norm_num; ring
            _ ≤ 2 ^ (r_a + 2 * R + 2 * g' - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 2 ^ (r_a + R + 1) * (2 ^ orbitRunR x₀ m - 1) < 2 ^ (r_a + 2 * R + 2 * g' - 1) := by
          have hsub_lt : 2 ^ orbitRunR x₀ m - 1 < 2 ^ orbitRunR x₀ m := by
            have := Nat.one_le_two_pow (n := orbitRunR x₀ m); omega
          calc 2 ^ (r_a + R + 1) * (2 ^ orbitRunR x₀ m - 1)
              < 2 ^ (r_a + R + 1) * 2 ^ orbitRunR x₀ m := Nat.mul_lt_mul_of_pos_left hsub_lt Nat.one_le_two_pow
            _ = 2 ^ (r_a + R + g') := by rw [← pow_add]; congr 1; dsimp only [g']; omega
            _ ≤ 2 ^ (r_a + 2 * R + 2 * g' - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hsum_eq : 2 ^ (r_a + 2 * R + 2 * g' - 1) + 2 ^ (r_a + 2 * R + 2 * g' - 1) =
            2 ^ (r_a + 2 * (R + g')) := by
          rw [← two_mul, ← pow_succ', show r_a + 2 * R + 2 * g' - 1 + 1 = r_a + 2 * (R + g') by omega]
        dsimp only [D_next]; omega
      have heq_next : 2 ^ (r_a + (R + g')) * (valleyState x₀ (a + 1 + (M + 1)) + 1) =
          3 ^ (orbitRunU x₀ a + (M + 1)) * orbitRunQ x₀ a + D_next := by
        rw [show a + 1 + (M + 1) = m + 1 by omega,
          show r_a + (R + g') = (r_a + R) + g' by omega, pow_add]
        calc 2 ^ (r_a + R) * 2 ^ g' * (valleyState x₀ (m + 1) + 1)
            = 2 ^ (r_a + R) * (2 ^ g' * (valleyState x₀ (m + 1) + 1)) := by ring
          _ = 2 ^ (r_a + R) * (3 * (valleyState x₀ m + 1) + 2 * (2 ^ orbitRunR x₀ m - 1)) := by rw [hmul1]
          _ = 3 * (2 ^ (r_a + R) * (valleyState x₀ m + 1)) +
                2 ^ (r_a + R + 1) * (2 ^ orbitRunR x₀ m - 1) := by rw [pow_succ]; ring
          _ = 3 * (3 ^ (orbitRunU x₀ a + M) * orbitRunQ x₀ a + D_M) +
                2 ^ (r_a + R + 1) * (2 ^ orbitRunR x₀ m - 1) := by rw [heqD]
          _ = 3 ^ (orbitRunU x₀ a + (M + 1)) * orbitRunQ x₀ a + D_next := by
              dsimp only [D_next]
              rw [show orbitRunU x₀ a + (M + 1) = (orbitRunU x₀ a + M) + 1 by omega, pow_succ']; ring
      exact ⟨by omega, hdrop', ⟨D_next, hodd_next, by rwa [hgt_succ], by rwa [hgt_succ]⟩⟩

private lemma orbit_one_step_alt_bound {x₀ n : ℕ} (hx₀_pos : 1 ≤ x₀) (hx₀_odd : x₀ % 2 = 1) :
    let α : ℝ := Real.log 3 / Real.log 2
    orbitLogAlt x₀ (n + 1) ≤
      α * orbitLogAlt x₀ n - (α - 1) * (orbitLogAlt x₀ n - (orbitRunU x₀ n : ℝ)) -
        (orbitRunR x₀ n : ℝ) + 1 := by
  have hsp := valleyState_spec hx₀_pos hx₀_odd n
  have hsp1 := valleyState_spec hx₀_pos hx₀_odd (n + 1)
  have hq : Odd (orbitRunQ x₀ n) := ⟨orbitRunQ x₀ n / 2, by have := hsp.2.2.2.2.2.2.2.1; omega⟩
  have hq1 : Odd (orbitRunQ x₀ (n + 1)) := ⟨orbitRunQ x₀ (n + 1) / 2, by have := hsp1.2.2.2.2.2.2.2.1; omega⟩
  have hrec : 2 ^ (orbitRunR x₀ n + orbitRunU x₀ (n + 1)) * orbitRunQ x₀ (n + 1) =
      3 ^ orbitRunU x₀ n * orbitRunQ x₀ n + (2 ^ orbitRunR x₀ n - 1) := by
    have hz := hsp.2.2.2.2.2.2.2.2.2
    have h2r : 1 ≤ 2 ^ orbitRunR x₀ n := Nat.one_le_two_pow
    zify [h2r]; linarith
  have hs := one_step_altitude_bound hsp.2.2.2.2.1 hsp.2.2.2.2.2.1 hq hq1 hrec
  dsimp only at hs ⊢
  unfold orbitLogAlt
  rw [hsp.2.2.2.2.2.2.2.2.1, hsp1.2.2.2.2.2.2.2.2.1]
  exact hs

private lemma orbit_two_step_bidir_alt_bound {x₀ n : ℕ} (hx₀_pos : 1 ≤ x₀) (hx₀_odd : x₀ % 2 = 1) :
    orbitLogAlt x₀ (n + 2) ≤ gammaBi ^ 2 * orbitLogAlt x₀ n + 6 := by
  have h0 := valleyState_spec hx₀_pos hx₀_odd n
  have h1 := valleyState_spec hx₀_pos hx₀_odd (n + 1)
  have h2 := valleyState_spec hx₀_pos hx₀_odd (n + 2)
  have hq0 : Odd (orbitRunQ x₀ n) := ⟨orbitRunQ x₀ n / 2, by have := h0.2.2.2.2.2.2.2.1; omega⟩
  have hq1 : Odd (orbitRunQ x₀ (n + 1)) := ⟨orbitRunQ x₀ (n + 1) / 2, by have := h1.2.2.2.2.2.2.2.1; omega⟩
  have hq2 : Odd (orbitRunQ x₀ (n + 2)) := ⟨orbitRunQ x₀ (n + 2) / 2, by have := h2.2.2.2.2.2.2.1; omega⟩
  have hr0 : 2 ^ (orbitRunR x₀ n + orbitRunU x₀ (n + 1)) * orbitRunQ x₀ (n + 1) =
      3 ^ orbitRunU x₀ n * orbitRunQ x₀ n + (2 ^ orbitRunR x₀ n - 1) := by
    have hz := h0.2.2.2.2.2.2.2.2.2; have hp : 1 ≤ 2 ^ orbitRunR x₀ n := Nat.one_le_two_pow; zify [hp]; linarith
  have hr1 : 2 ^ (orbitRunR x₀ (n + 1) + orbitRunU x₀ (n + 2)) * orbitRunQ x₀ (n + 2) =
      3 ^ orbitRunU x₀ (n + 1) * orbitRunQ x₀ (n + 1) + (2 ^ orbitRunR x₀ (n + 1) - 1) := by
    have hz := h1.2.2.2.2.2.2.2.2.2; have hp : 1 ≤ 2 ^ orbitRunR x₀ (n + 1) := Nat.one_le_two_pow; zify [hp]; linarith
  have hbi := unconditional_bidir_two_step_altitude_contraction
    h0.2.2.2.2.1 h1.2.2.2.2.1 h2.2.2.2.2.1 h0.2.2.2.2.2.1 h1.2.2.2.2.2.1 hq0 hq1 hq2 hr0 hr1
  dsimp only at hbi
  unfold orbitLogAlt
  rw [h0.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1]
  exact hbi

private lemma orbitLogAlt_le_of_u1_chain {x₀ s : ℕ} (hx₀_pos : 1 ≤ x₀) (hx₀_odd : x₀ % 2 = 1) :
    ∀ d : ℕ, (∀ j < d, orbitRunU x₀ (s + j) = 1) → orbitLogAlt x₀ (s + d) ≤ orbitLogAlt x₀ s := by
  intro d; induction d with
  | zero => intro _; rfl
  | succ d ih =>
      intro hu
      have h1 := (u_eq_one_step_identities hx₀_pos hx₀_odd (hu d (by omega))).2.2.1
      have hlg : orbitLogAlt x₀ (s + d + 1) ≤ orbitLogAlt x₀ (s + d) := by
        unfold orbitLogAlt
        exact div_le_div_of_nonneg_right
          (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right h1 1))
          (Real.log_pos (by norm_num)).le
      have hlg' : orbitLogAlt x₀ (s + (d + 1)) ≤ orbitLogAlt x₀ (s + d) := by
        simpa [Nat.add_assoc] using hlg
      exact hlg'.trans (ih (fun j hj => hu j (by omega)))

private lemma glide_log_bounds {x₀ a M : ℕ}
    (hx₀_pos : 1 ≤ x₀) (hx₀_odd : x₀ % 2 = 1)
    (hgl : ∀ j < M, orbitRunU x₀ (a + 1 + j) = 1 ∧ 3 ≤ valleyState x₀ (a + 1 + j))
    (h3b : 3 ≤ valleyState x₀ (a + 1 + M)) :
    let α : ℝ := Real.log 3 / Real.log 2
    let R := glideTime x₀ a M
    orbitLogAlt x₀ (a + 1 + M) ≤ orbitLogAlt x₀ (a + 1) - (1 - α / 2) * (R : ℝ) + 1 ∧
    (R : ℝ) ≤ 5 * orbitLogAlt x₀ (a + 1) ∧
    (M : ℝ) ≤ 4 * orbitLogAlt x₀ a + 3 := by
  dsimp only
  set α : ℝ := Real.log 3 / Real.log 2
  set R := glideTime x₀ a M
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ⟨hα_lo, hα_hi⟩ := log2_3_tight_bounds_bi
  obtain ⟨h2M, hdrop, _⟩ := glide_telescope_spec hx₀_pos hx₀_odd M hgl
  have hspa := valleyState_spec hx₀_pos hx₀_odd a
  have hsp1 := valleyState_spec hx₀_pos hx₀_odd (a + 1)
  have hnat_bd : 2 ^ R * (valleyState x₀ (a + 1 + M) + 1) ≤ 2 * 3 ^ M * (valleyState x₀ (a + 1) + 1) := by
    have hv1 : valleyState x₀ (a + 1 + M) + 1 ≤ 2 * (valleyState x₀ (a + 1 + M) - 1) := by omega
    have hv2 : valleyState x₀ (a + 1) - 1 ≤ valleyState x₀ (a + 1) + 1 := by omega
    calc 2 ^ R * (valleyState x₀ (a + 1 + M) + 1)
        ≤ 2 ^ R * (2 * (valleyState x₀ (a + 1 + M) - 1)) := Nat.mul_le_mul_left _ hv1
      _ = 2 * (2 ^ R * (valleyState x₀ (a + 1 + M) - 1)) := by ring
      _ ≤ 2 * (3 ^ M * (valleyState x₀ (a + 1) - 1)) := Nat.mul_le_mul_left 2 hdrop
      _ = 2 * 3 ^ M * (valleyState x₀ (a + 1) - 1) := by ring
      _ ≤ 2 * 3 ^ M * (valleyState x₀ (a + 1) + 1) := Nat.mul_le_mul_left (2 * 3 ^ M) hv2
  have hlg := Real.log_le_log (by positivity) (by exact_mod_cast hnat_bd :
    (2 : ℝ) ^ R * ((valleyState x₀ (a + 1 + M) + 1 : ℕ) : ℝ) ≤
      2 * (3 : ℝ) ^ M * ((valleyState x₀ (a + 1) + 1 : ℕ) : ℝ))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at hlg
  have hdiv := (div_le_div_iff_of_pos_right hlog2_pos).mpr hlg
  have hlg_eq : (R : ℝ) + orbitLogAlt x₀ (a + 1 + M) ≤ 1 + α * (M : ℝ) + orbitLogAlt x₀ (a + 1) := by
    unfold orbitLogAlt; dsimp only [α]
    have e1 : ((R : ℝ) * Real.log 2 + Real.log ((valleyState x₀ (a + 1 + M) + 1 : ℕ) : ℝ)) / Real.log 2 =
        (R : ℝ) + Real.log ((valleyState x₀ (a + 1 + M) + 1 : ℕ) : ℝ) / Real.log 2 := by
      field_simp [hlog2_pos.ne']
    have e2 : (Real.log 2 + (M : ℝ) * Real.log 3 + Real.log ((valleyState x₀ (a + 1) + 1 : ℕ) : ℝ)) / Real.log 2 =
        1 + (Real.log 3 / Real.log 2) * (M : ℝ) + Real.log ((valleyState x₀ (a + 1) + 1 : ℕ) : ℝ) / Real.log 2 := by
      field_simp [hlog2_pos.ne']
    linarith [hdiv, e1, e2]
  have hM_le_half : (M : ℝ) ≤ (R : ℝ) / 2 := by
    have : (2 : ℝ) * (M : ℝ) ≤ (R : ℝ) := by exact_mod_cast h2M
    linarith
  have hdrop_A : orbitLogAlt x₀ (a + 1 + M) ≤ orbitLogAlt x₀ (a + 1) - (1 - α / 2) * (R : ℝ) + 1 := by
    nlinarith only [hlg_eq, hM_le_half, hα_lo]
  have hnat_R : 2 ^ R ≤ 3 ^ M * (valleyState x₀ (a + 1) + 1) := by
    calc 2 ^ R ≤ 2 ^ R * (valleyState x₀ (a + 1 + M) - 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ 3 ^ M * (valleyState x₀ (a + 1) - 1) := hdrop
      _ ≤ 3 ^ M * (valleyState x₀ (a + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
  have hlgR := Real.log_le_log (by positivity) (by exact_mod_cast hnat_R :
    (2 : ℝ) ^ R ≤ (3 : ℝ) ^ M * ((valleyState x₀ (a + 1) + 1 : ℕ) : ℝ))
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlgR
  have hdivR := (div_le_div_iff_of_pos_right hlog2_pos).mpr hlgR
  have hR_le_A : (R : ℝ) ≤ α * (M : ℝ) + orbitLogAlt x₀ (a + 1) := by
    unfold orbitLogAlt; dsimp only [α]
    have e1 : (R : ℝ) * Real.log 2 / Real.log 2 = (R : ℝ) := by field_simp [hlog2_pos.ne']
    have e2 : ((M : ℝ) * Real.log 3 + Real.log ((valleyState x₀ (a + 1) + 1 : ℕ) : ℝ)) / Real.log 2 =
        (Real.log 3 / Real.log 2) * (M : ℝ) + Real.log ((valleyState x₀ (a + 1) + 1 : ℕ) : ℝ) / Real.log 2 := by
      field_simp [hlog2_pos.ne']
    linarith [hdivR, e1, e2]
  have hR_le_5 : (R : ℝ) ≤ 5 * orbitLogAlt x₀ (a + 1) := by
    nlinarith only [hR_le_A, hM_le_half, hα_hi, show (0 : ℝ) ≤ (R : ℝ) by positivity]
  have hA1_le : orbitLogAlt x₀ (a + 1) ≤ α * orbitLogAlt x₀ a + 1 := by
    have hs := orbit_one_step_alt_bound hx₀_pos hx₀_odd (n := a)
    dsimp only at hs
    have hdrift := valley_log_altitude_drift_bounds hx₀_pos hx₀_odd a
    nlinarith only [hs, hα_lo, hdrift.2.1, show (0 : ℝ) ≤ (orbitRunR x₀ a : ℝ) by positivity]
  have hM_le_4 : (M : ℝ) ≤ 4 * orbitLogAlt x₀ a + 3 := by
    nlinarith only [hM_le_half, hR_le_5, hA1_le, hα_hi, (valley_log_altitude_drift_bounds hx₀_pos hx₀_odd a).1]
  exact ⟨hdrop_A, hR_le_5, hM_le_4⟩

private lemma two_asc_step_contraction {x₀ a b c : ℕ}
    (hx₀_pos : 1 ≤ x₀) (hx₀_odd : x₀ % 2 = 1)
    (hab : a < b) (hbc : b < c)
    (h3 : ∀ m ≤ c, 3 ≤ valleyState x₀ m)
    (hmid_ab : ∀ j, a < j → j < b → orbitRunU x₀ j = 1)
    (hmid_bc : ∀ j, b < j → j < c → orbitRunU x₀ j = 1) :
    orbitLogAlt x₀ c + 12 ≤ gammaSuper ^ 2 * (orbitLogAlt x₀ a + 12) := by
  have hmono_bc : orbitLogAlt x₀ c ≤ orbitLogAlt x₀ (b + 1) := by
    have := orbitLogAlt_le_of_u1_chain hx₀_pos hx₀_odd (s := b + 1) (c - (b + 1))
      (fun j hj => hmid_bc (b + 1 + j) (by omega) (by omega))
    rwa [show b + 1 + (c - (b + 1)) = c by omega] at this
  have hcore : orbitLogAlt x₀ (b + 1) ≤ gammaSuper ^ 2 * orbitLogAlt x₀ a + 6 := by
    have hspa := valleyState_spec hx₀_pos hx₀_odd a
    have hspb := valleyState_spec hx₀_pos hx₀_odd b
    have hspb1 := valleyState_spec hx₀_pos hx₀_odd (b + 1)
    by_cases hM0 : b = a + 1
    · rw [hM0]
      have hbi := orbit_two_step_bidir_alt_bound hx₀_pos hx₀_odd (n := a)
      have hle_g : gammaBi ^ 2 ≤ gammaSuper ^ 2 := by
        have := gammaSuper_bounds.2.1; have := gammaBi_lt_gammaBL_lt_log2_3.1; nlinarith
      nlinarith only [hbi, hle_g, (valley_log_altitude_drift_bounds hx₀_pos hx₀_odd a).1]
    · set M := b - a - 1
      have hM_eq : a + 1 + M = b := by omega
      have hgl : ∀ j < M, orbitRunU x₀ (a + 1 + j) = 1 ∧ 3 ≤ valleyState x₀ (a + 1 + j) :=
        fun j hj => ⟨hmid_ab (a + 1 + j) (by omega) (by omega), h3 (a + 1 + j) (by omega)⟩
      set R := glideTime x₀ a M
      obtain ⟨_, _, ⟨D_M, hoddD, hD_lt, heqD⟩⟩ := glide_telescope_spec hx₀_pos hx₀_odd M hgl
      rw [hM_eq] at heqD
      have ⟨hdrop_A, _, hM_le_4⟩ := glide_log_bounds hx₀_pos hx₀_odd hgl (by rw [hM_eq]; exact h3 b (by omega))
      rw [hM_eq] at hdrop_A
      set α : ℝ := Real.log 3 / Real.log 2
      have ⟨hα_lo, hα_hi⟩ : (158 / 100 : ℝ) < α ∧ α < (159 / 100 : ℝ) := log2_3_tight_bounds_bi
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hA_a_nn : 0 ≤ orbitLogAlt x₀ a := (valley_log_altitude_drift_bounds hx₀_pos hx₀_odd a).1
      have hq_a_nn : 0 ≤ orbitLogAlt x₀ a - (orbitRunU x₀ a : ℝ) := by
        linarith [(valley_log_altitude_drift_bounds hx₀_pos hx₀_odd a).2.1]
      have hq_b_nn : 0 ≤ orbitLogAlt x₀ b - (orbitRunU x₀ b : ℝ) := by
        linarith [(valley_log_altitude_drift_bounds hx₀_pos hx₀_odd b).2.1]
      have hs_a := orbit_one_step_alt_bound hx₀_pos hx₀_odd (n := a)
      have hs_b := orbit_one_step_alt_bound hx₀_pos hx₀_odd (n := b)
      change orbitLogAlt x₀ (a + 1) ≤
        α * orbitLogAlt x₀ a - (α - 1) * (orbitLogAlt x₀ a - (orbitRunU x₀ a : ℝ)) -
          (orbitRunR x₀ a : ℝ) + 1 at hs_a
      change orbitLogAlt x₀ (b + 1) ≤
        α * orbitLogAlt x₀ b - (α - 1) * (orbitLogAlt x₀ b - (orbitRunU x₀ b : ℝ)) -
          (orbitRunR x₀ b : ℝ) + 1 at hs_b
      have hAb_comb : orbitLogAlt x₀ b ≤
          α * orbitLogAlt x₀ a - (α - 1) * (orbitLogAlt x₀ a - (orbitRunU x₀ a : ℝ)) -
            (orbitRunR x₀ a : ℝ) - (1 - α / 2) * (R : ℝ) + 2 := by linarith [hs_a, hdrop_A]
      have hAb_plain : orbitLogAlt x₀ b ≤ α * orbitLogAlt x₀ a + 2 := by
        nlinarith only [hAb_comb, hα_lo, hα_hi, hq_a_nn,
          show (0 : ℝ) ≤ (orbitRunR x₀ a : ℝ) by positivity, show (0 : ℝ) ≤ (R : ℝ) by positivity]
      set H : ℕ := max (Nat.log 2 (orbitRunQ x₀ a) + 1) (orbitRunR x₀ a + 2 * R)
      have hH1 : 1 ≤ H := by dsimp only [H]; omega
      rw [gammaSuper_sq_eq]
      by_cases hH_big : 6 * etaSuperBL * orbitLogAlt x₀ a ≤ (H : ℝ)
      · have hloss : (6 * etaSuperBL / 10) * orbitLogAlt x₀ a - 1 ≤
            (α - 1) * (orbitLogAlt x₀ a - (orbitRunU x₀ a : ℝ)) + (orbitRunR x₀ a : ℝ) +
              (1 - α / 2) * (R : ℝ) := by
          by_cases hleft : H = Nat.log 2 (orbitRunQ x₀ a) + 1
          · have hql : (Nat.log 2 (orbitRunQ x₀ a) : ℝ) ≤ orbitLogAlt x₀ a - (orbitRunU x₀ a : ℝ) := by
              have hp := Nat.pow_log_le_self 2 (by have := hspa.2.2.2.2.2.2.1; omega : orbitRunQ x₀ a ≠ 0)
              have hm : (2 : ℝ) ^ (orbitRunU x₀ a + Nat.log 2 (orbitRunQ x₀ a)) ≤ ((valleyState x₀ a + 1 : ℕ) : ℝ) := by
                rw [hspa.2.2.2.2.2.2.2.2.1]; exact_mod_cast (by rw [pow_add]; exact Nat.mul_le_mul_left _ hp)
              have hl := Real.log_le_log (by positivity) hm; rw [Real.log_pow] at hl
              have hd := (le_div_iff₀ hlog2_pos).mpr hl; push_cast at hd
              unfold orbitLogAlt; push_cast; linarith
            rw [hleft] at hH_big; push_cast at hH_big
            have hα_lo_a : (158 / 100 : ℝ) < α := hα_lo
            have hα_hi_a : α < (159 / 100 : ℝ) := hα_hi
            have h1_term : (α - 1) * (6 * etaSuperBL * orbitLogAlt x₀ a - 1) ≤
                (α - 1) * (orbitLogAlt x₀ a - (orbitRunU x₀ a : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by linarith only [hα_lo_a])
            have hpos_r : (0 : ℝ) ≤ (orbitRunR x₀ a : ℝ) := by positivity
            have hpos_R : (0 : ℝ) ≤ (R : ℝ) := by positivity
            have hpos_eta : (0 : ℝ) < etaSuperBL := by unfold etaSuperBL; norm_num
            have hprod_nn : 0 ≤ etaSuperBL * orbitLogAlt x₀ a := mul_nonneg hpos_eta.le hA_a_nn
            have h1_sub : (6 * etaSuperBL / 10) * orbitLogAlt x₀ a - 1 ≤
                (α - 1) * (6 * etaSuperBL * orbitLogAlt x₀ a - 1) := by
              nlinarith only [hα_lo_a, hα_hi_a, hprod_nn]
            have h2_nn : (0 : ℝ) ≤ (1 - α / 2) * (R : ℝ) :=
              mul_nonneg (by linarith only [hα_hi_a]) hpos_R
            linarith only [h1_sub, h1_term, hpos_r, h2_nn]
          · have hright : H = orbitRunR x₀ a + 2 * R := by
              dsimp only [H] at hleft ⊢; exact (max_choice _ _).resolve_left hleft
            rw [hright] at hH_big; push_cast at hH_big
            nlinarith only [hH_big, hα_lo, hα_hi, hq_a_nn,
              show (0 : ℝ) ≤ (orbitRunR x₀ a : ℝ) by positivity,
              show (0 : ℝ) ≤ (R : ℝ) by positivity, show (0 : ℝ) < etaSuperBL by unfold etaSuperBL; norm_num, hA_a_nn]
        have hAb_sm : orbitLogAlt x₀ b ≤ (α - 6 * etaSuperBL / 10) * orbitLogAlt x₀ a + 3 := by linarith [hAb_comb, hloss]
        have hAb1_sm : orbitLogAlt x₀ (b + 1) ≤ α * orbitLogAlt x₀ b + 1 := by
          nlinarith only [hs_b, hα_lo, hq_b_nn, show (0 : ℝ) ≤ (orbitRunR x₀ b : ℝ) by positivity]
        have hcoeff : epsSuper ≤ α * (6 * etaSuperBL / 10) := by
          unfold epsSuper etaSuperBL; nlinarith only [hα_lo]
        nlinarith only [hAb1_sm, hAb_sm, hcoeff, hα_lo, hα_hi, hA_a_nn]
      · push Not at hH_big
        have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
        have hA_big : 10 ≤ orbitLogAlt x₀ a := by
          have : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
          unfold etaSuperBL at hH_big; linarith
        have hru_ge : orbitRunR x₀ a + R + orbitRunU x₀ b ≤
            padicValNat 2 (3 ^ (orbitRunU x₀ a + M) * orbitRunQ x₀ a + D_M) := by
          have hfact : 2 ^ (orbitRunR x₀ a + R + orbitRunU x₀ b) * orbitRunQ x₀ b =
              3 ^ (orbitRunU x₀ a + M) * orbitRunQ x₀ a + D_M := by
            rw [pow_add, mul_assoc, ← hspb.2.2.2.2.2.2.2.2.1]; exact heqD
          rw [← hfact, Nat.padicValNat_def]
          exact (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1)
            (Nat.ne_of_gt (Nat.mul_pos Nat.one_le_two_pow hspb.2.2.2.2.2.2.1))).mp (dvd_mul_right _ _)
        have hq_a_lt : orbitRunQ x₀ a < 2 ^ H :=
          lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
            (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
        have hD_lt_H : D_M < 2 ^ H :=
          lt_of_lt_of_le hD_lt (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
        have hq_a_odd : Odd (orbitRunQ x₀ a) := ⟨orbitRunQ x₀ a / 2, by have := hspa.2.2.2.2.2.2.2.1; omega⟩
        have hsub_eq : ((3 : ℤ) ^ (orbitRunU x₀ a + M) * (-(orbitRunQ x₀ a : ℤ)) - (D_M : ℤ)).natAbs =
            3 ^ (orbitRunU x₀ a + M) * orbitRunQ x₀ a + D_M := by
          have : (3 : ℤ) ^ (orbitRunU x₀ a + M) * (-(orbitRunQ x₀ a : ℤ)) - (D_M : ℤ) =
              -((3 ^ (orbitRunU x₀ a + M) * orbitRunQ x₀ a + D_M : ℕ) : ℤ) := by push_cast; ring
          rw [this, Int.natAbs_neg, Int.natAbs_natCast]
        have hne : (3 : ℤ) ^ (orbitRunU x₀ a + M) * (-(orbitRunQ x₀ a : ℤ)) ≠ (D_M : ℤ) := by
          intro heq
          have : 3 ^ (orbitRunU x₀ a + M) * orbitRunQ x₀ a + D_M = 0 := by rw [← hsub_eq, heq, sub_self, Int.natAbs_zero]
          have := Nat.mul_pos (Nat.one_le_pow (orbitRunU x₀ a + M) 3 (by decide)) hspa.2.2.2.2.2.2.1
          omega
        have hbl := unconditional_bugeaud_laurent_two_adic_ratio_bound (e := orbitRunU x₀ a + M) (H := H)
          (r := D_M) (b := -(orbitRunQ x₀ a : ℤ)) (Odd.neg (by exact_mod_cast hq_a_odd)) hoddD hH1
          (by simpa [Int.natAbs_neg, Int.natAbs_natCast] using hq_a_lt) hD_lt_H hne
        rw [hsub_eq] at hbl
        have he_le_6A : ((orbitRunU x₀ a + M : ℕ) : ℝ) ≤ 6 * orbitLogAlt x₀ a := by
          push_cast; linarith [(valley_log_altitude_drift_bounds hx₀_pos hx₀_odd a).2.1, hM_le_4, hA_big]
        have hru_le_half : ((orbitRunR x₀ a + R + orbitRunU x₀ b : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * orbitLogAlt x₀ a := by
          set x : ℝ := (H : ℝ) / (6 * orbitLogAlt x₀ a)
          have hx_pos : 0 < x := div_pos hH_pos (by linarith)
          have hx_le : x ≤ etaSuperBL := (div_le_iff₀ (by linarith)).mpr (by linarith)
          have hmono := mul_log_inv_sq_mono hx_pos hx_le (by unfold etaSuperBL; norm_num)
          have hfx : (Real.log (max (((orbitRunU x₀ a + M : ℕ) : ℝ) / (H : ℝ)) 4)) ^ 2 ≤ (Real.log (1 / x)) ^ 2 := by
            refine pow_le_pow_left₀ (Real.log_nonneg (by linarith [le_max_right (((orbitRunU x₀ a + M : ℕ) : ℝ) / (H : ℝ)) 4]))
              (Real.log_le_log (by linarith [le_max_right (((orbitRunU x₀ a + M : ℕ) : ℝ) / (H : ℝ)) 4]) (max_le ?_ ?_)) 2
            · dsimp only [x]; rw [one_div_div]; exact div_le_div_of_nonneg_right he_le_6A hH_pos.le
            · exact (by unfold etaSuperBL; norm_num : (4 : ℝ) ≤ 1 / etaSuperBL).trans (one_div_le_one_div_of_le hx_pos hx_le)
          have hx_eq : (H : ℝ) = x * (6 * orbitLogAlt x₀ a) := by
            dsimp only [x]; field_simp [(by linarith : 6 * orbitLogAlt x₀ a ≠ 0)]
          calc ((orbitRunR x₀ a + R + orbitRunU x₀ b : ℕ) : ℝ)
              ≤ (C_BL : ℝ) * (H : ℝ) * (Real.log (1 / x)) ^ 2 :=
                ((by exact_mod_cast hru_ge : ((orbitRunR x₀ a + R + orbitRunU x₀ b : ℕ) : ℝ) ≤ _).trans hbl).trans
                  (mul_le_mul_of_nonneg_left hfx (by unfold C_BL; positivity))
            _ = (6 * (C_BL : ℝ) * x * (Real.log (1 / x)) ^ 2) * orbitLogAlt x₀ a := by rw [hx_eq]; ring
            _ ≤ (6 * (C_BL : ℝ) * etaSuperBL * (Real.log (1 / etaSuperBL)) ^ 2) * orbitLogAlt x₀ a :=
                mul_le_mul_of_nonneg_right (by nlinarith only [hmono, show (0 : ℝ) ≤ (C_BL : ℝ) by positivity]) hA_a_nn
            _ ≤ (1 / 2 : ℝ) * orbitLogAlt x₀ a := mul_le_mul_of_nonneg_right cbl_etaSuperBL_six_bound hA_a_nn
        have hub_le : (orbitRunU x₀ b : ℝ) ≤ (1 / 2 : ℝ) * orbitLogAlt x₀ a :=
          (by exact_mod_cast Nat.le_add_left (orbitRunU x₀ b) (orbitRunR x₀ a + R) : (orbitRunU x₀ b : ℝ) ≤ _).trans hru_le_half
        have hcoef : α + (α - 1) * (1 / 2 : ℝ) ≤ α ^ 2 - epsSuper := by
          unfold epsSuper; nlinarith only [hα_lo, hα_hi]
        have hsm : orbitLogAlt x₀ (b + 1) ≤ orbitLogAlt x₀ b + (α - 1) * (orbitRunU x₀ b : ℝ) + 1 := by
          linarith [hs_b, show (0 : ℝ) ≤ (orbitRunR x₀ b : ℝ) by positivity]
        nlinarith only [hsm, hAb_plain, hub_le, hα_lo, hα_hi, hcoef, hA_a_nn]
  have hgs2 : (2 : ℝ) < gammaSuper ^ 2 := gammaSuper_bounds.2.2.2.1
  nlinarith only [hmono_bc, hcore, hgs2]

lemma single_step_time_le_three_alt {x₀ n : ℕ} (hx₀_pos : 1 ≤ x₀) (hx₀_odd : x₀ % 2 = 1) :
    ((orbitRunU x₀ n + orbitRunR x₀ n : ℕ) : ℝ) ≤ 3 * orbitLogAlt x₀ n := by
  have hsp := valleyState_spec hx₀_pos hx₀_odd n
  have hdrift := valley_log_altitude_drift_bounds hx₀_pos hx₀_odd n
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα_hi := log2_3_tight_bounds_bi.2
  have h2r : 2 ^ orbitRunR x₀ n ≤ 3 ^ orbitRunU x₀ n * orbitRunQ x₀ n := by
    have hnat : 2 ^ orbitRunR x₀ n * valleyState x₀ (n + 1) = 3 ^ orbitRunU x₀ n * orbitRunQ x₀ n - 1 := by
      have hst := runPair_step_spec hsp.1 hsp.2.1; dsimp only at hst
      exact hst.2.2.2.2.2.2.2.1.symm
    have hv1 := (valleyState_spec hx₀_pos hx₀_odd (n + 1)).1
    calc 2 ^ orbitRunR x₀ n ≤ 2 ^ orbitRunR x₀ n * valleyState x₀ (n + 1) := Nat.le_mul_of_pos_right _ hv1
      _ = 3 ^ orbitRunU x₀ n * orbitRunQ x₀ n - 1 := hnat
      _ ≤ 3 ^ orbitRunU x₀ n * orbitRunQ x₀ n := Nat.sub_le _ _
  have hlg := Real.log_le_log (by positivity) (by exact_mod_cast h2r :
    (2 : ℝ) ^ orbitRunR x₀ n ≤ (3 : ℝ) ^ orbitRunU x₀ n * (orbitRunQ x₀ n : ℝ))
  have hqn_pos : (0 : ℝ) < (orbitRunQ x₀ n : ℝ) := by exact_mod_cast hsp.2.2.2.2.2.2.1
  rw [Real.log_pow, Real.log_mul (by positivity) hqn_pos.ne', Real.log_pow] at hlg
  have hA_eq : orbitLogAlt x₀ n = (orbitRunU x₀ n : ℝ) + Real.log (orbitRunQ x₀ n : ℝ) / Real.log 2 := by
    unfold orbitLogAlt; rw [hsp.2.2.2.2.2.2.2.2.1]; push_cast
    rw [Real.log_mul (by positivity) hqn_pos.ne', Real.log_pow]
    field_simp [hlog2_pos.ne']
  have hdiv := (div_le_div_iff_of_pos_right hlog2_pos).mpr hlg
  have hq_nn : 0 ≤ Real.log (orbitRunQ x₀ n : ℝ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hsp.2.2.2.2.2.2.1)) hlog2_pos.le
  have e1 : (orbitRunR x₀ n : ℝ) * Real.log 2 / Real.log 2 = (orbitRunR x₀ n : ℝ) := by field_simp [hlog2_pos.ne']
  have e2 : ((orbitRunU x₀ n : ℝ) * Real.log 3 + Real.log (orbitRunQ x₀ n : ℝ)) / Real.log 2 =
      (Real.log 3 / Real.log 2) * (orbitRunU x₀ n : ℝ) + Real.log (orbitRunQ x₀ n : ℝ) / Real.log 2 := by
    field_simp [hlog2_pos.ne']
  push_cast
  nlinarith only [hdiv, e1, e2, hA_eq, hq_nn, hα_hi, hdrift.2.1]

private lemma gap_time_bound {x₀ a b : ℕ}
    (hx₀_pos : 1 ≤ x₀) (hx₀_odd : x₀ % 2 = 1) (hab : a < b)
    (h3 : ∀ m ≤ b, 3 ≤ valleyState x₀ m)
    (hmid : ∀ j, a < j → j < b → orbitRunU x₀ j = 1) :
    ((valleyTime x₀ b - valleyTime x₀ a : ℕ) : ℝ) ≤ 12 * (orbitLogAlt x₀ a + 12) ∧
    orbitLogAlt x₀ b ≤ (Real.log 3 / Real.log 2) * orbitLogAlt x₀ a + 2 := by
  set M := b - a - 1
  have hM_eq : a + 1 + M = b := by omega
  have hgl : ∀ j < M, orbitRunU x₀ (a + 1 + j) = 1 ∧ 3 ≤ valleyState x₀ (a + 1 + j) :=
    fun j hj => ⟨hmid (a + 1 + j) (by omega) (by omega), h3 (a + 1 + j) (by omega)⟩
  have ⟨_, hR_le, _⟩ := glide_log_bounds hx₀_pos hx₀_odd hgl (by rw [hM_eq]; exact h3 b le_rfl)
  have hspa := valleyState_spec hx₀_pos hx₀_odd a
  have hsp1 := valleyState_spec hx₀_pos hx₀_odd (a + 1)
  have hvt_eq : valleyTime x₀ b - valleyTime x₀ a =
      orbitRunU x₀ a + orbitRunR x₀ a + glideTime x₀ a M := by
    have htel : ∀ d : ℕ, d ≤ M → valleyTime x₀ (a + 1 + d) =
        valleyTime x₀ a + orbitRunU x₀ a + orbitRunR x₀ a + glideTime x₀ a d := by
      intro d; induction d with
      | zero => intro _; simp [glideTime]; rfl
      | succ d ih =>
          intro hd
          have hu1 := hmid (a + 1 + d) (by omega) (by omega)
          have hvt : valleyTime x₀ (a + 1 + (d + 1)) =
              valleyTime x₀ (a + 1 + d) + orbitRunU x₀ (a + 1 + d) + orbitRunR x₀ (a + 1 + d) := by
            rw [show a + 1 + (d + 1) = (a + 1 + d) + 1 by omega]; rfl
          have ih' := ih (by omega)
          unfold glideTime at ih' ⊢; rw [Finset.sum_range_succ, hvt, ih', hu1]; omega
    have := htel M le_rfl; rw [hM_eq] at this; omega
  have ⟨hα_lo, hα_hi⟩ := log2_3_tight_bounds_bi
  have hdrift := valley_log_altitude_drift_bounds hx₀_pos hx₀_odd a
  have hA1_le : orbitLogAlt x₀ (a + 1) ≤ (Real.log 3 / Real.log 2) * orbitLogAlt x₀ a + 1 := by
    have hs := orbit_one_step_alt_bound hx₀_pos hx₀_odd (n := a)
    dsimp only at hs
    nlinarith only [hs, hα_lo, hdrift.2.1, show (0 : ℝ) ≤ (orbitRunR x₀ a : ℝ) by positivity]
  have hAb_le : orbitLogAlt x₀ b ≤ (Real.log 3 / Real.log 2) * orbitLogAlt x₀ a + 2 := by
    have hmono : orbitLogAlt x₀ b ≤ orbitLogAlt x₀ (a + 1) := by
      have := orbitLogAlt_le_of_u1_chain hx₀_pos hx₀_odd (s := a + 1) M (fun j hj => (hgl j hj).1)
      rwa [hM_eq] at this
    linarith [hmono, hA1_le]
  have hst := single_step_time_le_three_alt hx₀_pos hx₀_odd (n := a)
  rw [hvt_eq]; push_cast at hst ⊢
  exact ⟨by nlinarith only [hdrift.1, hst, hR_le, hA1_le, hα_hi], hAb_le⟩

/-- **Backward-Telescoping Total Time Bound (`0` Axioms, requires `3 ≤ v_m` only for `m ≤ k`).** -/
theorem time_from_asc_bound_upto_k {x₀ k : ℕ}
    (hx₀_pos : 1 ≤ x₀) (hx₀_odd : x₀ % 2 = 1) (h3 : ∀ m ≤ k, 3 ≤ valleyState x₀ m) :
    ∀ d a : ℕ, k + 1 - a = d → a ≤ k → 2 ≤ orbitRunU x₀ a →
      ((valleyTime x₀ (k + 1) - valleyTime x₀ a : ℕ) : ℝ) ≤
        42 * (gammaSuper ^ (2 * ((countAsc x₀ (k + 1) - countAsc x₀ a + 1) / 2)) - 1) *
          (orbitLogAlt x₀ a + 12) := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro a hd hak hua
      have hgs2 : (2 : ℝ) < gammaSuper ^ 2 := gammaSuper_bounds.2.2.2.1
      have hA_nn : 0 ≤ orbitLogAlt x₀ a := (valley_log_altitude_drift_bounds hx₀_pos hx₀_odd a).1
      have hmono_t : ∀ i j : ℕ, i ≤ j → valleyTime x₀ i ≤ valleyTime x₀ j := by
        intro i j hij; induction hij with
        | refl => rfl
        | @step m _ iht =>
            have hvt : valleyTime x₀ (m + 1) = valleyTime x₀ m + orbitRunU x₀ m + orbitRunR x₀ m := rfl
            exact iht.trans (by rw [hvt]; omega)
      have hca_split : ∀ i j : ℕ, i ≤ j → countAsc x₀ j = countAsc x₀ i +
          ((Finset.Ico i j).filter (fun n => 2 ≤ orbitRunU x₀ n)).card := by
        intro i j hij; unfold countAsc
        have hu : Finset.range j = Finset.range i ∪ Finset.Ico i j := by ext t; simp; omega
        have hd' : Disjoint (Finset.range i) (Finset.Ico i j) :=
          Finset.disjoint_left.mpr fun t h1 h2 => by simp at h1 h2; omega
        rw [hu, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd')]
      have htail_from_k : ∀ s : ℕ, s ≤ k →
          (∀ j, s < j → j < k → orbitRunU x₀ j = 1) →
          ((valleyTime x₀ (k + 1) - valleyTime x₀ s : ℕ) : ℝ) ≤ 18 * (orbitLogAlt x₀ s + 12) := by
        intro s hsk hmid_sk
        have hstep_k := single_step_time_le_three_alt hx₀_pos hx₀_odd (n := k)
        have hvt_k : valleyTime x₀ (k + 1) = valleyTime x₀ k + (orbitRunU x₀ k + orbitRunR x₀ k) := by
          change valleyTime x₀ k + orbitRunU x₀ k + orbitRunR x₀ k = _; omega
        by_cases heq : s = k
        · subst heq; rw [hvt_k, Nat.add_sub_cancel_left]
          have := (valley_log_altitude_drift_bounds hx₀_pos hx₀_odd s).1
          push_cast at hstep_k ⊢; linarith
        · have ⟨ht_sk, hAk_le⟩ := gap_time_bound hx₀_pos hx₀_odd (by omega : s < k) (fun m hm => h3 m (by omega)) hmid_sk
          have htsum : valleyTime x₀ (k + 1) - valleyTime x₀ s =
              (valleyTime x₀ k - valleyTime x₀ s) + (orbitRunU x₀ k + orbitRunR x₀ k) := by
            have := hmono_t s k hsk; omega
          have hα_hi := log2_3_tight_bounds_bi.2
          have hAs_nn := (valley_log_altitude_drift_bounds hx₀_pos hx₀_odd s).1
          rw [htsum]; push_cast at hstep_k ⊢
          nlinarith only [ht_sk, hstep_k, hAk_le, hα_hi, hAs_nn]
      by_cases hnext_b : ∃ j : ℕ, a < j ∧ j ≤ k ∧ 2 ≤ orbitRunU x₀ j
      · set b := Nat.find hnext_b
        have hb := Nat.find_spec hnext_b
        have hmid_ab : ∀ j, a < j → j < b → orbitRunU x₀ j = 1 := fun j h1 h2 => by
          have hsp := valleyState_spec hx₀_pos hx₀_odd j
          have hnot := Nat.find_min hnext_b h2; push Not at hnot
          have := hnot h1 (by omega); omega
        have ⟨ht_ab, hAb_le⟩ := gap_time_bound hx₀_pos hx₀_odd hb.1 (fun m hm => h3 m (by omega)) hmid_ab
        by_cases hnext_c : ∃ j : ℕ, b < j ∧ j ≤ k ∧ 2 ≤ orbitRunU x₀ j
        · set c := Nat.find hnext_c
          have hc := Nat.find_spec hnext_c
          have hmid_bc : ∀ j, b < j → j < c → orbitRunU x₀ j = 1 := fun j h1 h2 => by
            have hsp := valleyState_spec hx₀_pos hx₀_odd j
            have hnot := Nat.find_min hnext_c h2; push Not at hnot
            have := hnot h1 (by omega); omega
          have ⟨ht_bc, _⟩ := gap_time_bound hx₀_pos hx₀_odd hc.1 (fun m hm => h3 m (by omega)) hmid_bc
          have hcontr := two_asc_step_contraction hx₀_pos hx₀_odd hb.1 hc.1 (fun m hm => h3 m (by omega)) hmid_ab hmid_bc
          have hih := ih (k + 1 - c) (by omega) c rfl hc.2.1 hc.2.2
          have hca_ac : countAsc x₀ c = countAsc x₀ a + 2 := by
            rw [hca_split a c (by omega)]
            have hflt : (Finset.Ico a c).filter (fun n => 2 ≤ orbitRunU x₀ n) = {a, b} := by
              ext n; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨⟨hlo, hhi⟩, _⟩; by_contra hne; push Not at hne
                by_cases hlt_b : n < b
                · have := hmid_ab n (by omega) hlt_b; omega
                · have := hmid_bc n (by omega) hhi; omega
              · rintro (rfl | rfl)
                · exact ⟨⟨le_rfl, by omega⟩, hua⟩
                · exact ⟨⟨hb.1.le, hc.1⟩, hb.2.2⟩
            rw [hflt, Finset.card_pair (by omega)]
          have hca_ge : countAsc x₀ c ≤ countAsc x₀ (k + 1) :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
          set m' := (countAsc x₀ (k + 1) - countAsc x₀ c + 1) / 2
          have hm_eq : (countAsc x₀ (k + 1) - countAsc x₀ a + 1) / 2 = m' + 1 := by omega
          have htsum : valleyTime x₀ (k + 1) - valleyTime x₀ a =
              (valleyTime x₀ b - valleyTime x₀ a) + (valleyTime x₀ c - valleyTime x₀ b) +
              (valleyTime x₀ (k + 1) - valleyTime x₀ c) := by
            have := hmono_t a b hb.1.le; have := hmono_t b c hc.1.le; have := hmono_t c (k + 1) (by omega); omega
          have hgp1 : (1 : ℝ) ≤ gammaSuper ^ (2 * m') := one_le_pow₀ (by linarith [gammaSuper_bounds.1])
          have hα_hi := log2_3_tight_bounds_bi.2
          have hbc_a : ((valleyTime x₀ c - valleyTime x₀ b : ℕ) : ℝ) ≤ 20 * (orbitLogAlt x₀ a + 12) := by
            nlinarith only [ht_bc, hAb_le, hα_hi, hA_nn]
          have htail : ((valleyTime x₀ (k + 1) - valleyTime x₀ c : ℕ) : ℝ) ≤
              42 * (gammaSuper ^ (2 * m') - 1) * (gammaSuper ^ 2 * (orbitLogAlt x₀ a + 12)) :=
            hih.trans (mul_le_mul_of_nonneg_left hcontr (by linarith))
          rw [htsum]; push_cast; rw [hm_eq, show 2 * (m' + 1) = 2 * m' + 2 by omega, pow_add]
          nlinarith only [ht_ab, hbc_a, htail, hgs2, hgp1, hA_nn]
        · have hmid_bk : ∀ j, b < j → j < k → orbitRunU x₀ j = 1 := fun j h1 h2 => by
            have hsp := valleyState_spec hx₀_pos hx₀_odd j
            by_contra hne; exact hnext_c ⟨j, h1, by omega, by omega⟩
          have ht_bk := htail_from_k b hb.2.1 hmid_bk
          have hca_ge2 : countAsc x₀ a + 2 ≤ countAsc x₀ (k + 1) := by
            rw [hca_split a (k + 1) (by omega)]
            have hsub : ({a, b} : Finset ℕ) ⊆ (Finset.Ico a (k + 1)).filter (fun n => 2 ≤ orbitRunU x₀ n) := by
              intro n hn; rcases Finset.mem_insert.mp hn with rfl | hb'
              · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hua⟩
              · rw [Finset.mem_singleton.mp hb']
                exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hb.1.le, by omega⟩, hb.2.2⟩
            have hc2 := Finset.card_le_card hsub; rw [Finset.card_pair (by omega)] at hc2; omega
          have hm1 : 1 ≤ (countAsc x₀ (k + 1) - countAsc x₀ a + 1) / 2 := by omega
          have hgp : gammaSuper ^ 2 ≤ gammaSuper ^ (2 * ((countAsc x₀ (k + 1) - countAsc x₀ a + 1) / 2)) :=
            pow_le_pow_right₀ (by linarith [gammaSuper_bounds.1]) (by omega)
          have htsum : valleyTime x₀ (k + 1) - valleyTime x₀ a =
              (valleyTime x₀ b - valleyTime x₀ a) + (valleyTime x₀ (k + 1) - valleyTime x₀ b) := by
            have := hmono_t a b hb.1.le; have := hmono_t b (k + 1) (by omega); omega
          have hα_hi := log2_3_tight_bounds_bi.2
          rw [htsum]; push_cast
          nlinarith only [ht_ab, ht_bk, hAb_le, hα_hi, hA_nn, hgs2, hgp]
      · have hmid_ak : ∀ j, a < j → j < k → orbitRunU x₀ j = 1 := fun j h1 h2 => by
          have hsp := valleyState_spec hx₀_pos hx₀_odd j
          by_contra hne; exact hnext_b ⟨j, h1, by omega, by omega⟩
        have ht_ak := htail_from_k a hak hmid_ak
        have hca_ge1 : countAsc x₀ a + 1 ≤ countAsc x₀ (k + 1) := by
          rw [hca_split a (k + 1) (by omega)]
          have hsub : ({a} : Finset ℕ) ⊆ (Finset.Ico a (k + 1)).filter (fun n => 2 ≤ orbitRunU x₀ n) := by
            intro n hn; rw [Finset.mem_singleton.mp hn]
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hua⟩
          simpa using Finset.card_le_card hsub
        have hm1 : 1 ≤ (countAsc x₀ (k + 1) - countAsc x₀ a + 1) / 2 := by omega
        have hgp : gammaSuper ^ 2 ≤ gammaSuper ^ (2 * ((countAsc x₀ (k + 1) - countAsc x₀ a + 1) / 2)) :=
          pow_le_pow_right₀ (by linarith [gammaSuper_bounds.1]) (by omega)
        nlinarith only [ht_ak, hA_nn, hgs2, hgp]

end

end CollatzAnalytic.ConstantValSuperBlockContractionBase

/- APAF Bioinformatics | ConstantValSuperBlockContractionBase.lean | Approved | 2026-12-24 -/
