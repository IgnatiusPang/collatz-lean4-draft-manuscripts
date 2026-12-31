/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.H2GlideEpochSeparationBase

/-!
# `h_min = 2` `(110)^M` Macro-Epoch Injection & Contraction (`SB #761` File 1B)

Proves unconditionally (`0` axioms):
1. `countH2Epoch_le_h2GlideAscCount_add_one`: valley-level macro-epoch injection.
2. `u2r1_chain_bounds`: exact `8 * (v_{n+1} + 5) = 9 * (v_n + 5)` telescoping & `8^M ∣ (v_a + 5)`.
3. `time_from_h2Epoch_bound_upto_k`: backward-telescoping total valley-time bound with base `gammaH2`.

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed = false`.
-/

namespace CollatzAnalytic.H2GlideEpochContractionBase

noncomputable section

open scoped BigOperators Classical
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.IterShortcutRunPairExtractionBase
open CollatzAnalytic.BugeaudLaurentTwoAdicRatioBase
open CollatzAnalytic.BidirectionalTwoLogAltitudeContractionBase
open CollatzAnalytic.UnconditionalBlockCountWuFloorCore
open CollatzAnalytic.ConstantValSuperBlockCounterBase
open CollatzAnalytic.ConstantValSuperBlockContractionBase
open CollatzAnalytic.AscRunSeparationFamilyBase
open CollatzAnalytic.AscRunAllGlideWuFloorAndWall2Core
open CollatzAnalytic.H2GlideEpochSeparationBase

/-! ## 4. Macro-Epoch Valley Injection & Exact `u = 2, r = 1` Chain Contraction -/

/-- Valley `n` starts a new `h_min = 2` `(110)`-collapsed macro-epoch. -/
def isH2EpochValley (x₀ n : ℕ) : Prop :=
  2 ≤ orbitRunU x₀ n ∧ (n = 0 ∨ ¬ (orbitRunU x₀ (n - 1) = 2 ∧ orbitRunR x₀ (n - 1) = 1))

/-- Number of macro-epoch valleys in `[0, k)`. -/
def countH2Epoch (x₀ k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun n => isH2EpochValley x₀ n)).card

/-- **Exact Macro-Epoch Valley Injection (`countH2Epoch ≤ h2GlideAscCount + 1`, `0` Axioms).** -/
theorem countH2Epoch_le_h2GlideAscCount_add_one {x₀ L k : ℕ}
    (hx₀_pos : 1 ≤ x₀) (hx₀_odd : x₀ % 2 = 1) (hk_lo : valleyTime x₀ k ≤ L) :
    countH2Epoch x₀ (k + 1) ≤ h2GlideAscCount L (shortcutParityWord x₀) + 1 := by
  have hmono : StrictMono (valleyTime x₀) := strictMono_nat_of_lt_succ fun j => by
    have hsp := valleyState_spec hx₀_pos hx₀_odd j
    have hvt : valleyTime x₀ (j + 1) = valleyTime x₀ j + orbitRunU x₀ j + orbitRunR x₀ j := rfl
    have := hsp.2.2.2.2.1; have := hsp.2.2.2.2.2.1; omega
  have hsplit : countH2Epoch x₀ (k + 1) ≤ countH2Epoch x₀ k + 1 := by
    unfold countH2Epoch
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs <;> simp [Finset.card_insert_of_notMem]
  have hinj : countH2Epoch x₀ k ≤ h2GlideAscCount L (shortcutParityWord x₀) := by
    unfold countH2Epoch h2GlideAscCount
    refine Finset.card_le_card_of_injOn (fun j => valleyTime x₀ j) ?_ ?_
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
      have hsp := valleyState_spec hx₀_pos hx₀_odd j
      have hvt_le : valleyTime x₀ (j + 1) ≤ L := (hmono.monotone (by omega : j + 1 ≤ k)).trans hk_lo
      have hvt_eq : valleyTime x₀ (j + 1) = valleyTime x₀ j + orbitRunU x₀ j + orbitRunR x₀ j := rfl
      have hpar := parity_at_valley_time hx₀_pos hx₀_odd (j := j)
      have hu2 : 2 ≤ orbitRunU x₀ j := hj.2.1
      have hr1 : 1 ≤ orbitRunR x₀ j := hsp.2.2.2.2.2.1
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      refine ⟨by dsimp only; omega, ⟨hpar.1, by rw [hpar.2.1]; simp [hu2], hpar.2.2⟩, ?_⟩
      intro hprev110
      rcases hj.2.2 with rfl | hne
      · have := hprev110.1; change 3 ≤ 0 at this; omega
      · have hj0 : j ≠ 0 := fun h0 => by
          subst h0; have := hprev110.1; change 3 ≤ 0 at this; omega
        have hprev_eq : valleyTime x₀ j = valleyTime x₀ (j - 1) + orbitRunU x₀ (j - 1) + orbitRunR x₀ (j - 1) := by
          conv_lhs => rw [show j = (j - 1) + 1 by omega]
          rfl
        have hspp := valleyState_spec hx₀_pos hx₀_odd (j - 1)
        have hup := hspp.2.2.2.2.1; have hrp := hspp.2.2.2.2.2.1
        have ⟨h1p, h0p⟩ := valley_interval_parity hx₀_pos hx₀_odd (j - 1)
        set t := valleyTime x₀ j
        have ht_ge3 : 3 ≤ t := hprev110.1
        have hm1 : shortcutParityWord x₀ (t - 1) = false := hprev110.2.2.2.2
        have hm2 : shortcutParityWord x₀ (t - 2) = true := hprev110.2.2.2.1
        have hm3 : shortcutParityWord x₀ (t - 3) = true := hprev110.2.2.1
        have hm4 : t = 3 ∨ shortcutParityWord x₀ (t - 4) = false := hprev110.2.1
        have hr_eq1 : orbitRunR x₀ (j - 1) = 1 := by
          by_contra hne_r
          have : shortcutParityWord x₀ (t - 2) = false := by
            have := h0p (orbitRunR x₀ (j - 1) - 2) (by omega)
            rwa [show valleyTime x₀ (j - 1) + orbitRunU x₀ (j - 1) + (orbitRunR x₀ (j - 1) - 2) = t - 2 by omega] at this
          rw [this] at hm2; exact Bool.false_ne_true hm2
        have hu_ge2 : 2 ≤ orbitRunU x₀ (j - 1) := by
          by_contra hlt_u
          have hu_eq1 : orbitRunU x₀ (j - 1) = 1 := by omega
          have hparp := parity_at_valley_time hx₀_pos hx₀_odd (j := j - 1)
          have hpos_m3 : valleyTime x₀ (j - 1) = t - 2 := by omega
          have hm3_f : valleyTime x₀ (j - 1) = 0 ∨ shortcutParityWord x₀ (valleyTime x₀ (j - 1) - 1) = false := hparp.2.2
          rcases hm3_f with hz | hf
          · omega
          · rw [show valleyTime x₀ (j - 1) - 1 = t - 3 by omega] at hf
            rw [hf] at hm3; exact Bool.false_ne_true hm3
        have hu_eq2 : orbitRunU x₀ (j - 1) = 2 := by
          by_contra hne_u
          have hu_ge3 : 3 ≤ orbitRunU x₀ (j - 1) := by omega
          have : shortcutParityWord x₀ (t - 4) = true := by
            have := h1p (orbitRunU x₀ (j - 1) - 3) (by omega)
            rwa [show valleyTime x₀ (j - 1) + (orbitRunU x₀ (j - 1) - 3) = t - 4 by omega] at this
          rcases hm4 with h3 | hf
          · omega
          · rw [this] at hf; cases hf
        exact hne ⟨hu_eq2, hr_eq1⟩
    · intro a _ b _ heq; exact hmono.injective heq
  omega

/-- **Exact `u = 2, r = 1` `(110)^M` Chain Bounds (`0` Axioms).** -/
lemma u2r1_chain_bounds {x₀ a M : ℕ}
    (hx₀_pos : 1 ≤ x₀) (hx₀_odd : x₀ % 2 = 1)
    (hchain : ∀ j < M, orbitRunU x₀ (a + j) = 2 ∧ orbitRunR x₀ (a + j) = 1) :
    8 ^ M * (valleyState x₀ (a + M) + 5) = 9 ^ M * (valleyState x₀ a + 5) ∧
    8 ^ M ∣ (valleyState x₀ a + 5) ∧
    (3 * M : ℝ) ≤ orbitLogAlt x₀ a + 2 ∧
    valleyTime x₀ (a + M) = valleyTime x₀ a + 3 * M ∧
    orbitLogAlt x₀ (a + M) ≤ (2 / 3 : ℝ) * (Real.log 3 / Real.log 2) * (orbitLogAlt x₀ a + 2) := by
  have hstep : ∀ n : ℕ, orbitRunU x₀ n = 2 → orbitRunR x₀ n = 1 →
      8 * (valleyState x₀ (n + 1) + 5) = 9 * (valleyState x₀ n + 5) := fun n hu hr => by
    have hsp := valleyState_spec hx₀_pos hx₀_odd n
    have hst := runPair_step_spec hsp.1 hsp.2.1
    dsimp only at hst
    have hq : valleyState x₀ n + 1 = 4 * orbitRunQ x₀ n := by
      have := hsp.2.2.2.2.2.2.2.2.1; rw [hu] at this; norm_num at this; exact this
    have hn : 9 * orbitRunQ x₀ n - 1 = 2 * valleyState x₀ (n + 1) := by
      have hh := hst.2.2.2.2.2.2.2.1
      change 3 ^ orbitRunU x₀ n * orbitRunQ x₀ n - 1 = 2 ^ orbitRunR x₀ n * valleyState x₀ (n + 1) at hh
      rw [hu, hr] at hh; norm_num at hh; exact hh
    have hq1 : 1 ≤ orbitRunQ x₀ n := hsp.2.2.2.2.2.2.1
    omega
  have htel : ∀ d ≤ M, 8 ^ d * (valleyState x₀ (a + d) + 5) = 9 ^ d * (valleyState x₀ a + 5) ∧
      valleyTime x₀ (a + d) = valleyTime x₀ a + 3 * d := by
    intro d hd; induction d with
    | zero => simp
    | succ d ih =>
        obtain ⟨hi, ht⟩ := ih (by omega)
        obtain ⟨hu, hr⟩ := hchain d (by omega)
        have hs := hstep (a + d) hu hr
        have heq_idx : a + (d + 1) = (a + d) + 1 := by omega
        have hvt : valleyTime x₀ (a + (d + 1)) = valleyTime x₀ (a + d) + orbitRunU x₀ (a + d) + orbitRunR x₀ (a + d) := by
          rw [heq_idx]; rfl
        refine ⟨?_, by rw [hvt, ht, hu, hr]; omega⟩
        rw [heq_idx, show 8 ^ (d + 1) = 8 ^ d * 8 by rw [pow_succ], mul_assoc, hs,
          show 8 ^ d * (9 * (valleyState x₀ (a + d) + 5)) = 9 * (8 ^ d * (valleyState x₀ (a + d) + 5)) by ring,
          hi, show 9 ^ (d + 1) = 9 * 9 ^ d by rw [pow_succ']]; ring
  obtain ⟨hpow, htime⟩ := htel M le_rfl
  have hcop : Nat.Coprime (8 ^ M) (9 ^ M) := (by decide : Nat.Coprime 8 9).pow M M
  have hdvd : 8 ^ M ∣ (valleyState x₀ a + 5) :=
    hcop.dvd_of_dvd_mul_left ⟨valleyState x₀ (a + M) + 5, hpow.symm⟩
  have h8_le : 8 ^ M ≤ valleyState x₀ a + 5 := Nat.le_of_dvd (by omega) hdvd
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h5_le : ((valleyState x₀ a + 5 : ℕ) : ℝ) ≤ 4 * ((valleyState x₀ a + 1 : ℕ) : ℝ) := by
    have hv1 : (1 : ℝ) ≤ (valleyState x₀ a : ℝ) := by exact_mod_cast (valleyState_spec hx₀_pos hx₀_odd a).1
    push_cast; linarith
  have hlog_v5 : Real.log ((valleyState x₀ a + 5 : ℕ) : ℝ) / Real.log 2 ≤ orbitLogAlt x₀ a + 2 := by
    unfold orbitLogAlt
    have h1 := Real.log_le_log (by positivity) h5_le
    rw [Real.log_mul (by norm_num) (by positivity), show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
      Real.log_pow, show ((2 : ℕ) : ℝ) = 2 by norm_num] at h1
    have hdiv := div_le_div_of_nonneg_right h1 hlog2_pos.le
    rw [add_div, mul_div_cancel_right₀ _ hlog2_pos.ne'] at hdiv; linarith
  have h3M_le : (3 * M : ℝ) ≤ orbitLogAlt x₀ a + 2 := by
    have hlg := Real.log_le_log (by positivity) (by exact_mod_cast h8_le : (8 : ℝ) ^ M ≤ ((valleyState x₀ a + 5 : ℕ) : ℝ))
    rw [Real.log_pow, show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow] at hlg
    have hdiv := div_le_div_of_nonneg_right hlg hlog2_pos.le
    have hsimp : (M : ℝ) * ((3 : ℕ) * Real.log 2) / Real.log 2 = 3 * (M : ℝ) := by field_simp [hlog2_pos.ne']; ring
    linarith [hsimp, hlog_v5]
  have hAb_le : orbitLogAlt x₀ (a + M) ≤ (2 / 3 : ℝ) * (Real.log 3 / Real.log 2) * (orbitLogAlt x₀ a + 2) := by
    have hv_le : ((valleyState x₀ (a + M) + 1 : ℕ) : ℝ) ≤ ((valleyState x₀ (a + M) + 5 : ℕ) : ℝ) := by push_cast; linarith
    have hpow_r : (8 : ℝ) ^ M * ((valleyState x₀ (a + M) + 5 : ℕ) : ℝ) = (9 : ℝ) ^ M * ((valleyState x₀ a + 5 : ℕ) : ℝ) := by
      exact_mod_cast hpow
    have hlg := Real.log_le_log (by positivity) (by linarith [mul_le_mul_of_nonneg_left hv_le (by positivity : (0 : ℝ) ≤ (8 : ℝ) ^ M)] :
      (8 : ℝ) ^ M * ((valleyState x₀ (a + M) + 1 : ℕ) : ℝ) ≤ (9 : ℝ) ^ M * ((valleyState x₀ a + 5 : ℕ) : ℝ))
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num,
      show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow, Real.log_pow,
      show ((3 : ℕ) : ℝ) = 3 by norm_num, show ((2 : ℕ) : ℝ) = 2 by norm_num] at hlg
    have hdiv := div_le_div_of_nonneg_right hlg hlog2_pos.le
    have hA_eq : orbitLogAlt x₀ (a + M) = Real.log ((valleyState x₀ (a + M) + 1 : ℕ) : ℝ) / Real.log 2 := rfl
    have hgap : orbitLogAlt x₀ (a + M) ≤
        (orbitLogAlt x₀ a + 2) + (2 * (Real.log 3 / Real.log 2) - 3) * (M : ℝ) := by
      have hdiv' : 3 * (M : ℝ) + orbitLogAlt x₀ (a + M) ≤
          2 * (Real.log 3 / Real.log 2) * (M : ℝ) + Real.log ((valleyState x₀ a + 5 : ℕ) : ℝ) / Real.log 2 := by
        rw [hA_eq]; rw [add_div, add_div] at hdiv
        have hL : (M : ℝ) * (3 * Real.log 2) / Real.log 2 = 3 * (M : ℝ) := by
          field_simp [hlog2_pos.ne']
        have hR : (M : ℝ) * (2 * Real.log 3) / Real.log 2 = 2 * (Real.log 3 / Real.log 2) * (M : ℝ) := by
          field_simp [hlog2_pos.ne']
        linarith
      linarith [hdiv', hlog_v5]
    have hα_hi := log2_3_tight_bounds_bi.2
    have hα_lo := log2_3_tight_bounds_bi.1
    nlinarith only [hgap, h3M_le, hα_hi, hα_lo]
  exact ⟨hpow, hdvd, h3M_le, htime, hAb_le⟩

/-- **Backward-Telescoping Total Time Bound Over `h_min = 2` `(110)`-Collapsed Epochs (`0` Axioms).** -/
theorem time_from_h2Epoch_bound_upto_k {x₀ k : ℕ}
    (hx₀_pos : 1 ≤ x₀) (hx₀_odd : x₀ % 2 = 1) (h3 : ∀ m ≤ k, 3 ≤ valleyState x₀ m) :
    ∀ d a : ℕ, k + 1 - a = d → a ≤ k → isH2EpochValley x₀ a →
      ((valleyTime x₀ (k + 1) - valleyTime x₀ a : ℕ) : ℝ) ≤
        32 * (gammaH2 ^ (countH2Epoch x₀ (k + 1) - countH2Epoch x₀ a) - 1) *
          (orbitLogAlt x₀ a + 16) := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro a hd hak hep_a
      have hua : 2 ≤ orbitRunU x₀ a := hep_a.1
      have ⟨hgh2_lo, _, _, _⟩ := gammaH2_bounds
      have ⟨hα_lo, hα_hi⟩ := log2_3_tight_bounds_bi
      have hA_nn : 0 ≤ orbitLogAlt x₀ a := (valley_log_altitude_drift_bounds hx₀_pos hx₀_odd a).1
      have hmono_t : ∀ i j : ℕ, i ≤ j → valleyTime x₀ i ≤ valleyTime x₀ j := by
        intro i j hij; induction hij with
        | refl => rfl
        | @step m _ iht =>
            have hvt : valleyTime x₀ (m + 1) = valleyTime x₀ m + orbitRunU x₀ m + orbitRunR x₀ m := rfl
            exact iht.trans (by rw [hvt]; omega)
      have hce_split : ∀ i j : ℕ, i ≤ j → countH2Epoch x₀ j = countH2Epoch x₀ i +
          ((Finset.Ico i j).filter (fun n => isH2EpochValley x₀ n)).card := by
        intro i j hij; unfold countH2Epoch
        have hu : Finset.range j = Finset.range i ∪ Finset.Ico i j := by ext t; simp; omega
        have hd' : Disjoint (Finset.range i) (Finset.Ico i j) :=
          Finset.disjoint_left.mpr fun t h1 h2 => by simp at h1 h2; omega
        rw [hu, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd')]
      by_cases hnext_ep : ∃ b : ℕ, a < b ∧ b ≤ k ∧ isH2EpochValley x₀ b
      · set b := Nat.find hnext_ep
        have hb := Nat.find_spec hnext_ep
        have hno_ab : ∀ m, a < m → m < b → ¬ isH2EpochValley x₀ m := fun m h1 h2 hep =>
          Nat.find_min hnext_ep h2 ⟨h1, by omega, hep⟩
        have hne_ml : ((Finset.Ico a b).filter (fun m => 2 ≤ orbitRunU x₀ m)).Nonempty :=
          ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hb.1⟩, hua⟩⟩
        set m_last := ((Finset.Ico a b).filter (fun m => 2 ≤ orbitRunU x₀ m)).max' hne_ml
        have hml_mem := Finset.mem_filter.mp (Finset.max'_mem _ hne_ml)
        have hml_ico := Finset.mem_Ico.mp hml_mem.1
        have hchain_rev : ∀ r : ℕ, r < m_last - a →
            orbitRunU x₀ (m_last - 1 - r) = 2 ∧ orbitRunR x₀ (m_last - 1 - r) = 1 := by
          intro r; induction r with
          | zero =>
              intro hr
              have hne_ep := hno_ab m_last (by omega) hml_ico.2
              unfold isH2EpochValley at hne_ep; push Not at hne_ep
              exact (hne_ep hml_mem.2).2
          | succ r ihr =>
              intro hr
              have hnext := ihr (by omega)
              set s := m_last - 1 - r
              have hne_ep := hno_ab s (by omega) (by omega)
              unfold isH2EpochValley at hne_ep; push Not at hne_ep
              have := (hne_ep (by omega)).2
              rwa [show s - 1 = m_last - 1 - (r + 1) by omega] at this
        have hchain : ∀ j < m_last - a, orbitRunU x₀ (a + j) = 2 ∧ orbitRunR x₀ (a + j) = 1 :=
          fun j hj => by
            have := hchain_rev (m_last - a - 1 - j) (by omega)
            rwa [show m_last - 1 - (m_last - a - 1 - j) = a + j by omega] at this
        have hmid_mb : ∀ j, m_last < j → j < b → orbitRunU x₀ j = 1 := fun j h1 h2 => by
          have hsp := valleyState_spec hx₀_pos hx₀_odd j
          by_contra hne_u
          have hle_max : j ≤ m_last := Finset.le_max' _ j
            (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, h2⟩, by omega⟩)
          omega
        obtain ⟨_, _, h3M_le, ht_am, hA_ml⟩ := u2r1_chain_bounds hx₀_pos hx₀_odd hchain
        rw [show a + (m_last - a) = m_last by omega] at ht_am hA_ml
        have ⟨ht_mb, hA_b⟩ := gap_time_bound hx₀_pos hx₀_odd hml_ico.2 (fun m hm => h3 m (by omega)) hmid_mb
        have hcontr : orbitLogAlt x₀ b + 16 ≤ gammaH2 * (orbitLogAlt x₀ a + 16) := by
          unfold gammaH2; nlinarith only [hA_b, hA_ml, hα_lo, hα_hi, hA_nn]
        have hgap_t : ((valleyTime x₀ b - valleyTime x₀ a : ℕ) : ℝ) ≤ 16 * (orbitLogAlt x₀ a + 16) := by
          have htsum : valleyTime x₀ b - valleyTime x₀ a =
              3 * (m_last - a) + (valleyTime x₀ b - valleyTime x₀ m_last) := by
            have := hmono_t m_last b hml_ico.2.le; omega
          rw [htsum]; push_cast
          nlinarith only [ht_mb, hA_ml, h3M_le, hα_hi, hA_nn]
        have hih := ih (k + 1 - b) (by omega) b rfl hb.2.1 hb.2.2
        have hce_ge : countH2Epoch x₀ b + 1 ≤ countH2Epoch x₀ (k + 1) := by
          rw [hce_split b (k + 1) (by omega)]
          have hsub : ({b} : Finset ℕ) ⊆ (Finset.Ico b (k + 1)).filter (fun n => isH2EpochValley x₀ n) := by
            intro n hn; rw [Finset.mem_singleton.mp hn]
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hb.2.2⟩
          have hc := Finset.card_le_card hsub; simp only [Finset.card_singleton] at hc; omega
        have hce_step : countH2Epoch x₀ b ≤ countH2Epoch x₀ a + 1 := by
          rw [hce_split a b hb.1.le]
          have hsub : (Finset.Ico a b).filter (fun n => isH2EpochValley x₀ n) ⊆ {a} := by
            intro n hn; rw [Finset.mem_filter] at hn
            rw [Finset.mem_singleton]; by_contra hne
            have hlt_n : a < n := by have := (Finset.mem_Ico.mp hn.1).1; omega
            exact hno_ab n hlt_n (Finset.mem_Ico.mp hn.1).2 hn.2
          have hc := Finset.card_le_card hsub; simp only [Finset.card_singleton] at hc; omega
        set m' := countH2Epoch x₀ (k + 1) - countH2Epoch x₀ b with hm'_def
        have hce_inc : countH2Epoch x₀ a + 1 ≤ countH2Epoch x₀ b := by
          rw [hce_split a b hb.1.le]
          have hsub : ({a} : Finset ℕ) ⊆ (Finset.Ico a b).filter (fun n => isH2EpochValley x₀ n) := by
            intro n hn; rw [Finset.mem_singleton.mp hn]
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hb.1⟩, hep_a⟩
          have hc := Finset.card_le_card hsub; simp only [Finset.card_singleton] at hc; omega
        have hm_ge : m' + 1 ≤ countH2Epoch x₀ (k + 1) - countH2Epoch x₀ a := by
          rw [hm'_def]; omega
        have hgp_le : gammaH2 ^ (m' + 1) ≤ gammaH2 ^ (countH2Epoch x₀ (k + 1) - countH2Epoch x₀ a) :=
          pow_le_pow_right₀ (by linarith) hm_ge
        have hgp1 : (1 : ℝ) ≤ gammaH2 ^ m' := one_le_pow₀ (by linarith)
        have htail : ((valleyTime x₀ (k + 1) - valleyTime x₀ b : ℕ) : ℝ) ≤
            32 * (gammaH2 ^ m' - 1) * (gammaH2 * (orbitLogAlt x₀ a + 16)) :=
          hih.trans (mul_le_mul_of_nonneg_left hcontr (by linarith))
        have htsum : valleyTime x₀ (k + 1) - valleyTime x₀ a =
            (valleyTime x₀ b - valleyTime x₀ a) + (valleyTime x₀ (k + 1) - valleyTime x₀ b) := by
          have := hmono_t a b hb.1.le; have := hmono_t b (k + 1) (by omega); omega
        rw [htsum]; push_cast; rw [pow_succ'] at hgp_le
        nlinarith only [hgap_t, htail, hgp_le, hgp1, hgh2_lo, hA_nn]
      · have hno_ak : ∀ m, a < m → m ≤ k → ¬ isH2EpochValley x₀ m := fun m h1 h2 hep =>
          hnext_ep ⟨m, h1, h2, hep⟩
        have hne_ml : ((Finset.Ico a (k + 1)).filter (fun m => 2 ≤ orbitRunU x₀ m)).Nonempty :=
          ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hua⟩⟩
        set m_last := ((Finset.Ico a (k + 1)).filter (fun m => 2 ≤ orbitRunU x₀ m)).max' hne_ml
        have hml_mem := Finset.mem_filter.mp (Finset.max'_mem _ hne_ml)
        have hml_ico := Finset.mem_Ico.mp hml_mem.1
        have hchain_rev : ∀ r : ℕ, r < m_last - a →
            orbitRunU x₀ (m_last - 1 - r) = 2 ∧ orbitRunR x₀ (m_last - 1 - r) = 1 := by
          intro r; induction r with
          | zero =>
              intro hr
              have hne_ep := hno_ak m_last (by omega) (by omega)
              unfold isH2EpochValley at hne_ep; push Not at hne_ep
              exact (hne_ep hml_mem.2).2
          | succ r ihr =>
              intro hr
              have hnext := ihr (by omega)
              set s := m_last - 1 - r
              have hne_ep := hno_ak s (by omega) (by omega)
              unfold isH2EpochValley at hne_ep; push Not at hne_ep
              have := (hne_ep (by omega)).2
              rwa [show s - 1 = m_last - 1 - (r + 1) by omega] at this
        have hchain : ∀ j < m_last - a, orbitRunU x₀ (a + j) = 2 ∧ orbitRunR x₀ (a + j) = 1 :=
          fun j hj => by
            have := hchain_rev (m_last - a - 1 - j) (by omega)
            rwa [show m_last - 1 - (m_last - a - 1 - j) = a + j by omega] at this
        have hmid_mk : ∀ j, m_last < j → j < k → orbitRunU x₀ j = 1 := fun j h1 h2 => by
          have hsp := valleyState_spec hx₀_pos hx₀_odd j
          by_contra hne_u
          have hle_max : j ≤ m_last := Finset.le_max' _ j
            (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
          omega
        obtain ⟨_, _, h3M_le, ht_am, hA_ml⟩ := u2r1_chain_bounds hx₀_pos hx₀_odd hchain
        rw [show a + (m_last - a) = m_last by omega] at ht_am hA_ml
        have htail_mk : ((valleyTime x₀ (k + 1) - valleyTime x₀ m_last : ℕ) : ℝ) ≤
            18 * (orbitLogAlt x₀ m_last + 12) := by
          have hstep_k := single_step_time_le_three_alt hx₀_pos hx₀_odd (n := k)
          have hvt_k : valleyTime x₀ (k + 1) = valleyTime x₀ k + (orbitRunU x₀ k + orbitRunR x₀ k) := by
            change valleyTime x₀ k + orbitRunU x₀ k + orbitRunR x₀ k = _; omega
          by_cases heq : m_last = k
          · rw [heq, hvt_k, Nat.add_sub_cancel_left]
            have := (valley_log_altitude_drift_bounds hx₀_pos hx₀_odd k).1
            push_cast at hstep_k ⊢; linarith
          · have ⟨ht_sk, hAk_le⟩ := gap_time_bound hx₀_pos hx₀_odd (by omega : m_last < k)
              (fun m hm => h3 m (by omega)) hmid_mk
            have htsum : valleyTime x₀ (k + 1) - valleyTime x₀ m_last =
                (valleyTime x₀ k - valleyTime x₀ m_last) + (orbitRunU x₀ k + orbitRunR x₀ k) := by
              have := hmono_t m_last k (by omega); omega
            have hAs_nn := (valley_log_altitude_drift_bounds hx₀_pos hx₀_odd m_last).1
            rw [htsum]; push_cast at hstep_k ⊢
            nlinarith only [ht_sk, hstep_k, hAk_le, hα_hi, hAs_nn]
        have htot_le : ((valleyTime x₀ (k + 1) - valleyTime x₀ a : ℕ) : ℝ) ≤
            21 * (orbitLogAlt x₀ a + 16) := by
          have htsum : valleyTime x₀ (k + 1) - valleyTime x₀ a =
              3 * (m_last - a) + (valleyTime x₀ (k + 1) - valleyTime x₀ m_last) := by
            have := hmono_t m_last (k + 1) (by omega); omega
          rw [htsum]; push_cast
          nlinarith only [htail_mk, hA_ml, h3M_le, hα_hi, hA_nn]
        have hce_ge1 : countH2Epoch x₀ a + 1 ≤ countH2Epoch x₀ (k + 1) := by
          rw [hce_split a (k + 1) (by omega)]
          have hsub : ({a} : Finset ℕ) ⊆ (Finset.Ico a (k + 1)).filter (fun n => isH2EpochValley x₀ n) := by
            intro n hn; rw [Finset.mem_singleton.mp hn]
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hep_a⟩
          have hc := Finset.card_le_card hsub; simp only [Finset.card_singleton] at hc; omega
        have hgp : gammaH2 ≤ gammaH2 ^ (countH2Epoch x₀ (k + 1) - countH2Epoch x₀ a) := by
          calc gammaH2 = gammaH2 ^ 1 := (pow_one _).symm
            _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
        have hgh2_tight : (166 / 100 : ℝ) < gammaH2 := by
          unfold gammaH2; nlinarith only [hα_lo]
        nlinarith only [htot_le, hgh2_tight, hgp, hA_nn]

end

end CollatzAnalytic.H2GlideEpochContractionBase

/- APAF Bioinformatics | H2GlideEpochContractionBase.lean | Approved | 2026-12-30 -/
