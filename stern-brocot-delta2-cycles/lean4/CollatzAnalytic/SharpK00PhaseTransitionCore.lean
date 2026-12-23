/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SharpK00SubcriticalDecayBase

/-!
# Sharp Two-Sided `k_00` Phase Transition at `ρ* ≈ 0.0956425` (`#620`)

Upgrades `#616` (`BoundedAndLinearZeroZeroDecayCore`, `k_00 ≤ L / 100`) unconditionally (`0` extra
axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides) to the exact
closed-form critical `00`-pair density threshold on actual unweighted `C_L`:

1. **`k00_subcritical_sharp_band_and_fourier_exp_decay` (`Side A`, re-exported from base).**
2. **`k00_supercritical_boundary_density_and_pruned_spike_converse` (`Side A` / `Side B`).**
3. **`sharp_k00_phase_transition_subcritical_and_converse` (`#620`, Principal Bundle).**

Honest scope: resolves the exact `k_00` phase boundary on unweighted `C_L`; does **not** exclude
`000`-free or general `C_L^{aper}` survivors and does **not** close the Collatz conjecture.
-/

namespace CollatzAnalytic.SharpK00PhaseTransitionCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.SturmianFreeDepthDiamondSupermartingaleBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.PrunedBoundaryRigidityBase
open CollatzAnalytic.BoundedZeroZeroStarsAndBarsBase
open CollatzAnalytic.BoundedAndLinearZeroZeroDecayCore
open CollatzAnalytic.K00CyclicShiftAndBinomLowerBase
open CollatzAnalytic.SharpK00PhaseTransitionBase
open CollatzAnalytic.SharpK00SubcriticalDecayBase

private lemma supercritical_ballot_card_upper {L K : ℕ} {a₀ r₀ α x₀ y₀ C_up : ℝ}
    (hL1 : 1 ≤ L) (hL_pos : (0 : ℝ) < (L : ℝ))
    (ha₀_0 : 0 < a₀) (ha₀_1 : a₀ < 1) (ha₀_eq : a₀ = alphaBallot)
    (hr₀_pos : 0 < r₀) (hr₀_le_α : r₀ ≤ α) (hα1 : α ≤ 1)
    (ha_pos : 0 < 1 - a₀ - r₀) (hb_pos : 0 < 2 * a₀ - 1 + r₀)
    (hx₀_eq : x₀ = (1 - a₀ - r₀) / (2 * a₀ - 1 + r₀))
    (hy₀_eq : y₀ = r₀ / (1 - a₀ - r₀))
    (hdm_log : Real.log (x₀ * (1 + x₀) / (1 + y₀)) ≤ 0)
    (hdr_log : 0 ≤ Real.log (x₀ / y₀))
    (hdr_zero_if : r₀ < α → Real.log (x₀ / y₀) = 0)
    (hC_up_eq : C_up = max ((1 + x₀) / (1 + y₀)) 1)
    (hsr_nn : 0 ≤ sliceRate a₀ r₀)
    (hK_eq : K = ⌊α * (L : ℝ)⌋₊) :
    ((k00BallotFinset L K).card : ℝ) ≤
      (L + 1 : ℝ) ^ 2 * C_up * Real.exp ((L : ℝ) * sliceRate a₀ r₀) := by
  have hx₀ : 0 < x₀ := by rw [hx₀_eq]; exact div_pos ha_pos hb_pos
  have hy₀ : 0 < y₀ := by rw [hy₀_eq]; exact div_pos hr₀_pos ha_pos
  have hC_up_pos : 0 < C_up := by rw [hC_up_eq]; positivity
  have hsub2 : k00BallotFinset L K ⊆ (Finset.range (L + 1)).biUnion
      (fun m => (Finset.range (K + 1)).biUnion (fun k =>
        if ballotMinM L ≤ m then k00Slice L m k else ∅)) := by
    intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwb, hwk⟩
    have hml : finOnes L w ≤ L := by
      change (Finset.filter (fun j => extWord L w j = true) (Finset.range L)).card ≤ L
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range L)
    have hge : ballotMinM L ≤ finOnes L w := ballotMinM_le_of_lt (by
      have := (Finset.mem_filter.mp hwb).2 ⟨L - 1, by omega⟩
      simpa [finOnes, zero_add, show L - 1 + 1 = L by omega] using this)
    exact Finset.mem_biUnion.mpr ⟨finOnes L w, Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨countZeroZero L w, Finset.mem_range.mpr (by omega),
        by rw [ite_eq_left hge]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩⟩
  have hcard_le : ((k00BallotFinset L K).card : ℝ) ≤
      ∑ m ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (K + 1),
        ((if ballotMinM L ≤ m then k00Slice L m k else ∅).card : ℝ) := by
    have h1 := Finset.card_le_card hsub2
    have h2 := Finset.card_biUnion_le (s := Finset.range (L + 1))
      (t := fun m => (Finset.range (K + 1)).biUnion (fun k => if ballotMinM L ≤ m then k00Slice L m k else ∅))
    have h3 : ∑ m ∈ Finset.range (L + 1),
          ((Finset.range (K + 1)).biUnion (fun k => if ballotMinM L ≤ m then k00Slice L m k else ∅)).card ≤
        ∑ m ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (K + 1),
          (if ballotMinM L ≤ m then k00Slice L m k else ∅).card :=
      Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
    exact_mod_cast h1.trans (h2.trans h3)
  have hterm : ∀ m ∈ Finset.range (L + 1), ∀ k ∈ Finset.range (K + 1),
      ((if ballotMinM L ≤ m then k00Slice L m k else ∅).card : ℝ) ≤
        C_up * Real.exp ((L : ℝ) * sliceRate a₀ r₀) := by
    intro m hm k hk
    by_cases hge : ballotMinM L ≤ m
    · rw [ite_eq_left hge]
      have hm' : m ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
      have hk' : k ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      by_cases hmlt : m < L
      · by_cases hkle : k ≤ L - m - 1
        · refine (k00Slice_card_le_exp_gfVal hL1 hmlt hkle hx₀ hy₀).trans ?_
          have hgf := gfVal_affine_diff ((m : ℝ) / (L : ℝ)) ((k : ℝ) / (L : ℝ)) a₀ r₀ x₀ y₀ hx₀ hy₀
          have hsd : gfVal a₀ r₀ x₀ y₀ = sliceRate a₀ r₀ := by
            rw [hx₀_eq, hy₀_eq]; exact sliceRate_eq_saddle_gf ha₀_0 ha₀_1 hr₀_pos ha_pos hb_pos
          have hm_ge : a₀ ≤ (m : ℝ) / (L : ℝ) := by
            have hbm : a₀ * (L : ℝ) < (ballotMinM L : ℝ) := by rw [ha₀_eq]; exact (ballotMinM_real_approx hL1).1
            exact (le_div_iff₀ hL_pos).mpr (hbm.le.trans (by exact_mod_cast hge))
          have hdm_t := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ (m : ℝ) / (L : ℝ) - a₀) hdm_log
          have hdr_t : ((k : ℝ) / (L : ℝ) - r₀) * Real.log (x₀ / y₀) ≤ 0 := by
            by_cases heq : r₀ = α
            · have hK_hi : (K : ℝ) ≤ α * (L : ℝ) := by
                rw [hK_eq]; exact Nat.floor_le (mul_nonneg (by linarith) hL_pos.le)
              have hk_le : (k : ℝ) / (L : ℝ) ≤ r₀ := by
                rw [heq]; exact (div_le_iff₀ hL_pos).mpr ((Nat.cast_le.mpr hk').trans hK_hi)
              exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hdr_log
            · rw [hdr_zero_if (lt_of_le_of_ne hr₀_le_α heq), mul_zero]
          have hgf_le : gfVal ((m : ℝ) / (L : ℝ)) ((k : ℝ) / (L : ℝ)) x₀ y₀ ≤ sliceRate a₀ r₀ := by
            rw [hgf, hsd]; linarith
          exact mul_le_mul (by rw [hC_up_eq]; exact le_max_left _ _)
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgf_le hL_pos.le))
            (Real.exp_pos _).le hC_up_pos.le
        · rw [exact_k00_slice_card_eq_choose_mul L m k hmlt,
            Nat.choose_eq_zero_of_lt (by omega : L - m - 1 < k)]; simp; positivity
      · have hc1 : ((k00Slice L m k).card : ℝ) ≤ 1 := by exact_mod_cast card_k00Slice_le_one_of_ge (by omega)
        have h1e : 1 ≤ Real.exp ((L : ℝ) * sliceRate a₀ r₀) :=
          Real.one_le_exp_iff.mpr (mul_nonneg hL_pos.le hsr_nn)
        have h1c : 1 ≤ C_up := by rw [hC_up_eq]; exact le_max_right _ _
        exact hc1.trans (by nlinarith)
    · rw [ite_eq_right hge]; simp; positivity
  have hK_le : (K + 1 : ℝ) ≤ (L + 1 : ℝ) := by
    have hK_hi : (K : ℝ) ≤ α * (L : ℝ) := by
      rw [hK_eq]; exact Nat.floor_le (mul_nonneg (by linarith) hL_pos.le)
    have : K ≤ L := by
      have : (K : ℝ) ≤ (L : ℝ) := by nlinarith
      exact_mod_cast this
    exact_mod_cast (by omega : K + 1 ≤ L + 1)
  calc ((k00BallotFinset L K).card : ℝ)
      ≤ ∑ _m ∈ Finset.range (L + 1), ∑ _k ∈ Finset.range (K + 1),
          (C_up * Real.exp ((L : ℝ) * sliceRate a₀ r₀)) :=
        hcard_le.trans (Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun k hk => hterm m hm k hk)
    _ = (L + 1 : ℝ) * (K + 1 : ℝ) * (C_up * Real.exp ((L : ℝ) * sliceRate a₀ r₀)) := by simp; ring
    _ ≤ (L + 1 : ℝ) * (L + 1 : ℝ) * (C_up * Real.exp ((L : ℝ) * sliceRate a₀ r₀)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le (by positivity))
          (mul_nonneg hC_up_pos.le (Real.exp_pos _).le)
    _ = (L + 1 : ℝ) ^ 2 * C_up * Real.exp ((L : ℝ) * sliceRate a₀ r₀) := by ring

private lemma nat_simplex_bounds {L m k : ℕ} {a₀ r₀ δ : ℝ}
    (hL_pos : (0 : ℝ) < (L : ℝ)) (hr₀_nn : 0 ≤ r₀) (hδ_pos : 0 < δ)
    (hδ_1 : δ ≤ (1 - a₀ - r₀) / 2) (hδ_2 : δ ≤ (2 * a₀ - 1 + r₀) / 2)
    (h16d_L : 16 / (L : ℝ) ≤ δ)
    (hm_err : |(m : ℝ) / (L : ℝ) - a₀| ≤ 2 / (L : ℝ))
    (hk_err : |(k : ℝ) / (L : ℝ) - r₀| ≤ 4 / (L : ℝ)) :
    m < L ∧ 1 ≤ L - m - k ∧ 1 ≤ 2 * m + k - L ∧ L - m - k < m := by
  have h16 : 16 ≤ δ * (L : ℝ) := (div_le_iff₀ hL_pos).mp h16d_L
  have hm_lo : a₀ * (L : ℝ) - 2 ≤ (m : ℝ) := by
    have := (div_le_iff₀' hL_pos).mp (show (-2) / (L : ℝ) ≤ (m : ℝ) / (L : ℝ) - a₀ by
      have := (abs_le.mp hm_err).1; rwa [show -(2 / (L : ℝ)) = (-2) / (L : ℝ) by ring] at this)
    rw [mul_sub, mul_div_cancel₀ _ hL_pos.ne'] at this; linarith
  have hm_hi : (m : ℝ) ≤ a₀ * (L : ℝ) + 2 := by
    have h1 : (m : ℝ) / (L : ℝ) ≤ a₀ + 2 / (L : ℝ) := by linarith [(abs_le.mp hm_err).2]
    have h2 := (div_le_iff₀ hL_pos).mp h1
    rw [add_mul, div_mul_cancel₀ _ hL_pos.ne'] at h2; linarith
  have hk_lo : r₀ * (L : ℝ) - 4 ≤ (k : ℝ) := by
    have := (div_le_iff₀' hL_pos).mp (show (-4) / (L : ℝ) ≤ (k : ℝ) / (L : ℝ) - r₀ by
      have := (abs_le.mp hk_err).1; rwa [show -(4 / (L : ℝ)) = (-4) / (L : ℝ) by ring] at this)
    rw [mul_sub, mul_div_cancel₀ _ hL_pos.ne'] at this; linarith
  have hk_hi : (k : ℝ) ≤ r₀ * (L : ℝ) + 4 := by
    have h1 : (k : ℝ) / (L : ℝ) ≤ r₀ + 4 / (L : ℝ) := by linarith [(abs_le.mp hk_err).2]
    have h2 := (div_le_iff₀ hL_pos).mp h1
    rw [add_mul, div_mul_cancel₀ _ hL_pos.ne'] at h2; linarith
  have hm_lt : m < L := by
    have hr : (m : ℝ) < (L : ℝ) := by nlinarith
    exact_mod_cast hr
  have hk_le : k ≤ L - m := by
    have hr : (k : ℝ) ≤ ((L - m : ℕ) : ℝ) := by rw [Nat.cast_sub hm_lt.le]; nlinarith
    exact_mod_cast hr
  have hLmK : 1 ≤ L - m - k := by
    have hr : (1 : ℝ) ≤ ((L - m - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk_le, Nat.cast_sub hm_lt.le]; nlinarith
    exact_mod_cast hr
  have hle_L : L ≤ 2 * m + k := by
    have hr : (L : ℝ) ≤ 2 * (m : ℝ) + (k : ℝ) := by nlinarith
    exact_mod_cast hr
  have hbN : 1 ≤ 2 * m + k - L := by
    have hr : (1 : ℝ) ≤ ((2 * m + k - L : ℕ) : ℝ) := by
      rw [Nat.cast_sub hle_L]; push_cast; nlinarith
    exact_mod_cast hr
  have hsum : L - m - k < m := by
    have hr : ((L - m - k : ℕ) : ℝ) < (m : ℝ) := by
      rw [Nat.cast_sub hk_le, Nat.cast_sub hm_lt.le]; nlinarith
    exact_mod_cast hr
  exact ⟨hm_lt, hLmK, hbN, hsum⟩

private lemma pruned_slice_geom_bounds {L K0 : ℕ} {a₀ r₀ δ : ℝ}
    (hL8 : 8 ≤ L) (hL_pos : (0 : ℝ) < (L : ℝ))
    (ha₀_0 : 0 < a₀) (ha₀_1 : a₀ < 1) (ha₀_half : 1 / 2 < a₀) (ha₀_eq : a₀ = alphaBallot)
    (hr₀_pos : 0 < r₀) (hr₀_le_sq : r₀ ≤ (1 - a₀) ^ 2)
    (hδ_pos : 0 < δ) (hδ_r : δ ≤ r₀ / 2) (hδ_a : δ ≤ a₀ / 2)
    (hδ_1 : δ ≤ (1 - a₀ - r₀) / 2) (hδ_2 : δ ≤ (2 * a₀ - 1 + r₀) / 2)
    (h16d_L : 16 / (L : ℝ) ≤ δ) (hK0_ge2 : 2 ≤ K0)
    (hK0_lo : r₀ * (L : ℝ) - 1 < (K0 : ℝ)) (hK0_hi : (K0 : ℝ) ≤ r₀ * (L : ℝ)) :
    let L' := L - 1
    let m' := ballotMinM L - 1
    let kL := K0 - 1
    (0 : ℝ) < (L' : ℝ) ∧ (L' : ℝ) = (L : ℝ) - 1 ∧
    |(m' : ℝ) / (L' : ℝ) - a₀| ≤ 2 / (L' : ℝ) ∧
    |(kL : ℝ) / (L' : ℝ) - r₀| ≤ 4 / (L' : ℝ) ∧
    6 / (L' : ℝ) ≤ δ / 2 ∧
    8 / (L' : ℝ) ≤ δ ∧
    m' < L' ∧ 1 ≤ L' - m' - kL ∧ 1 ≤ 2 * m' + kL - L' ∧ L' - m' - kL < m' := by
  intro L' m' kL
  have hkL_r : (kL : ℝ) = (K0 : ℝ) - 1 := by
    dsimp only [kL]; rw [Nat.cast_sub (by omega : 1 ≤ K0), Nat.cast_one]
  have hL'_pos : (0 : ℝ) < (L' : ℝ) := by exact_mod_cast (by omega : 0 < L')
  have hL'_r : (L' : ℝ) = (L : ℝ) - 1 := by dsimp only [L']; rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
  have hbm_ap : a₀ * (L : ℝ) < (ballotMinM L : ℝ) ∧ (ballotMinM L : ℝ) ≤ a₀ * (L : ℝ) + 1 := by
    rw [ha₀_eq]; exact ballotMinM_real_approx (by omega : 1 ≤ L)
  have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 2 ≤ L)
  have hbm_pos : 1 ≤ ballotMinM L := by
    have hr : (1 : ℝ) ≤ (ballotMinM L : ℝ) := by linarith [hbm_ap.1, mul_le_mul_of_nonneg_right ha₀_half.le hL_pos.le]
    exact_mod_cast hr
  have hm'_r : (m' : ℝ) = (ballotMinM L : ℝ) - 1 := by
    dsimp only [m']; rw [Nat.cast_sub hbm_pos, Nat.cast_one]
  have hL'_half : (L : ℝ) / 2 ≤ (L' : ℝ) := by linarith
  have hm'_diff : |(m' : ℝ) / (L' : ℝ) - a₀| ≤ 2 / (L' : ℝ) := by
    rw [hm'_r, abs_le]; constructor
    · rw [show -(2 / (L' : ℝ)) = (-2) / (L' : ℝ) by ring, div_le_iff₀' hL'_pos, mul_sub, mul_div_cancel₀ _ hL'_pos.ne']
      nlinarith [hbm_ap.1, ha₀_1]
    · rw [sub_le_iff_le_add, div_le_iff₀ hL'_pos, add_mul, div_mul_cancel₀ _ hL'_pos.ne']
      nlinarith [hbm_ap.2, ha₀_0]
  have hk'_diff : |(kL : ℝ) / (L' : ℝ) - r₀| ≤ 4 / (L' : ℝ) := by
    rw [hkL_r, abs_le]; constructor
    · rw [show -(4 / (L' : ℝ)) = (-4) / (L' : ℝ) by ring, div_le_iff₀' hL'_pos, mul_sub, mul_div_cancel₀ _ hL'_pos.ne']
      nlinarith [hK0_lo, hr₀_pos]
    · rw [sub_le_iff_le_add, div_le_iff₀ hL'_pos, add_mul, div_mul_cancel₀ _ hL'_pos.ne']
      nlinarith [hK0_hi, hr₀_pos, hr₀_le_sq, ha₀_half]
  have h16_p : 16 ≤ δ * (L : ℝ) := (div_le_iff₀ hL_pos).mp h16d_L
  have h6d : 6 / (L' : ℝ) ≤ δ / 2 := by rw [div_le_iff₀ hL'_pos]; nlinarith
  have h8d_L' : 8 / (L' : ℝ) ≤ δ := by
    have h12 : 12 / (L' : ℝ) ≤ δ := by linarith [show 2 * (6 / (L' : ℝ)) = 12 / (L' : ℝ) by ring]
    have h812 : 8 / (L' : ℝ) ≤ 12 / (L' : ℝ) := div_le_div_of_nonneg_right (by norm_num) hL'_pos.le
    linarith
  have h2d' : 2 / (L' : ℝ) ≤ 6 / (L' : ℝ) := div_le_div_of_nonneg_right (by norm_num) hL'_pos.le
  have h4d' : 4 / (L' : ℝ) ≤ 6 / (L' : ℝ) := div_le_div_of_nonneg_right (by norm_num) hL'_pos.le
  have hm'_r2 := abs_le.mp hm'_diff
  have hk'_r2 := abs_le.mp hk'_diff
  have hm'_lt : m' < L' := by
    have hkpos : (1 : ℝ) ≤ (kL : ℝ) := by exact_mod_cast (by omega : 1 ≤ kL)
    have h1 : (m' : ℝ) / (L' : ℝ) + (kL : ℝ) / (L' : ℝ) < 1 := by
      linarith [show 2 / (L' : ℝ) + 4 / (L' : ℝ) = 6 / (L' : ℝ) by ring]
    have hmlt : (m' : ℝ) < (L' : ℝ) := (div_lt_one hL'_pos).mp
      (by linarith [div_pos (by linarith : (0 : ℝ) < (kL : ℝ)) hL'_pos])
    exact_mod_cast hmlt
  have hLmK' : 1 ≤ L' - m' - kL := by
    have hsum_le : (m' : ℝ) / (L' : ℝ) + (kL : ℝ) / (L' : ℝ) ≤ 1 - δ := by
      linarith [show 2 / (L' : ℝ) + 4 / (L' : ℝ) = 6 / (L' : ℝ) by ring]
    have hmul := mul_le_mul_of_nonneg_right hsum_le hL'_pos.le
    rw [add_mul, div_mul_cancel₀ _ hL'_pos.ne', div_mul_cancel₀ _ hL'_pos.ne'] at hmul
    have hdl : 1 ≤ δ * (L' : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hL'_half hδ_pos.le, h16_p]
    have hkl : kL ≤ L' - m' := by
      have : (kL : ℝ) ≤ ((L' - m' : ℕ) : ℝ) := by rw [Nat.cast_sub hm'_lt.le]; linarith
      exact_mod_cast this
    have hr : (1 : ℝ) ≤ ((L' - m' - kL : ℕ) : ℝ) := by rw [Nat.cast_sub hkl, Nat.cast_sub hm'_lt.le]; linarith
    exact_mod_cast hr
  have hbN' : 1 ≤ 2 * m' + kL - L' := by
    have h1 : δ ≤ 2 * ((m' : ℝ) / (L' : ℝ)) - 1 + (kL : ℝ) / (L' : ℝ) := by
      linarith [show 2 * (2 / (L' : ℝ)) + 4 / (L' : ℝ) = 8 / (L' : ℝ) by ring]
    have hmul := mul_le_mul_of_nonneg_right h1 hL'_pos.le
    have hlhs : (2 * ((m' : ℝ) / (L' : ℝ)) - 1 + (kL : ℝ) / (L' : ℝ)) * (L' : ℝ) =
        2 * (m' : ℝ) - (L' : ℝ) + (kL : ℝ) := by
      rw [add_mul, sub_mul, mul_assoc, div_mul_cancel₀ _ hL'_pos.ne', one_mul,
        div_mul_cancel₀ _ hL'_pos.ne']
    rw [hlhs] at hmul
    have hdl : 1 ≤ δ * (L' : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hL'_half hδ_pos.le, h16_p]
    have hle : L' ≤ 2 * m' + kL := by exact_mod_cast (by linarith : (L' : ℝ) ≤ 2 * (m' : ℝ) + (kL : ℝ))
    have hr : (1 : ℝ) ≤ ((2 * m' + kL - L' : ℕ) : ℝ) := by rw [Nat.cast_sub hle]; push_cast; linarith
    exact_mod_cast hr
  have hsum' : L' - m' - kL < m' := by omega
  exact ⟨hL'_pos, hL'_r, hm'_diff, hk'_diff, h6d, h8d_L', hm'_lt, hLmK', hbN', hsum'⟩

private lemma supercritical_pruned_card_lower {L K K0 : ℕ} {a₀ r₀ δ Lip : ℝ}
    (hL8 : 8 ≤ L) (hL_pos : (0 : ℝ) < (L : ℝ))
    (ha₀_0 : 0 < a₀) (ha₀_1 : a₀ < 1) (ha₀_half : 1 / 2 < a₀) (ha₀_eq : a₀ = alphaBallot)
    (hr₀_pos : 0 < r₀) (hr₀_le_sq : r₀ ≤ (1 - a₀) ^ 2)
    (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    (hδ_r : δ ≤ r₀ / 2) (hδ_a : δ ≤ a₀ / 2)
    (hδ_1 : δ ≤ (1 - a₀ - r₀) / 2) (hδ_2 : δ ≤ (2 * a₀ - 1 + r₀) / 2)
    (hLip_nn : 0 ≤ Lip) (hLip_eq : Lip = 12 * (|Real.log δ| + 1))
    (h16d_L : 16 / (L : ℝ) ≤ δ)
    (hsr_hi : sliceRate a₀ r₀ ≤ 2)
    (hK0_le_K : K0 ≤ K) (hK0_ge2 : 2 ≤ K0)
    (hK0_lo : r₀ * (L : ℝ) - 1 < (K0 : ℝ)) (hK0_hi : (K0 : ℝ) ≤ r₀ * (L : ℝ))
    (hpruned : isFreeDepth (L - 1) = false) :
    Real.exp (-Lip * 6 - 2) * Real.exp ((L : ℝ) * sliceRate a₀ r₀) / ((L + 1 : ℝ) ^ 4) ≤
      (((prunedBoundaryFinset L).filter (fun w => countZeroZero L w ≤ K)).card : ℝ) := by
  set S := (prunedBoundaryFinset L).filter (fun w => countZeroZero L w ≤ K)
  set kL := K0 - 1
  set L' := L - 1
  set m' := ballotMinM L - 1
  have hsubS : (prunedBoundaryFinset L).filter (fun w => countZeroZero L w ≤ K0) ⊆ S :=
    fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.trans hK0_le_K⟩
  have hran := raney_k00PrunedBoundary_lower_bound (by omega : 2 ≤ L) (by omega : 1 ≤ K0) hpruned
  have ⟨hL'_pos, hL'_r, hm'_diff, hk'_diff, h6d, h8d_L', hm'_lt, hLmK', hbN', hsum'⟩ :=
    pruned_slice_geom_bounds hL8 hL_pos ha₀_0 ha₀_1 ha₀_half ha₀_eq hr₀_pos hr₀_le_sq
      hδ_pos hδ_r hδ_a hδ_1 hδ_2 h16d_L hK0_ge2 hK0_lo hK0_hi
  have h2d' : 2 / (L' : ℝ) ≤ 6 / (L' : ℝ) := div_le_div_of_nonneg_right (by norm_num) hL'_pos.le
  have h4d' : 4 / (L' : ℝ) ≤ 6 / (L' : ℝ) := div_le_div_of_nonneg_right (by norm_num) hL'_pos.le
  have hm'_r2 := abs_le.mp hm'_diff
  have hk'_r2 := abs_le.mp hk'_diff
  have hbox := sliceRate_lipschitz_box (m₁ := (m' : ℝ) / (L' : ℝ)) (r₁ := (kL : ℝ) / (L' : ℝ))
    (m₂ := a₀) (r₂ := r₀) hδ_pos hδ_le1
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (by linarith [show 2 / (L' : ℝ) + 4 / (L' : ℝ) = 6 / (L' : ℝ) by ring])
    (by linarith [show 2 * (2 / (L' : ℝ)) + 4 / (L' : ℝ) = 8 / (L' : ℝ) by ring])
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith)
  have hlip_e : -Lip * 6 - 2 + (L : ℝ) * sliceRate a₀ r₀ ≤
      (L' : ℝ) * sliceRate ((m' : ℝ) / (L' : ℝ)) ((kL : ℝ) / (L' : ℝ)) := by
    have hsum6 : |(m' : ℝ) / (L' : ℝ) - a₀| + |(kL : ℝ) / (L' : ℝ) - r₀| ≤ 6 / (L' : ℝ) := by
      linarith [hm'_diff, hk'_diff, show 2 / (L' : ℝ) + 4 / (L' : ℝ) = 6 / (L' : ℝ) by ring]
    rw [← hLip_eq] at hbox
    have hm := mul_le_mul_of_nonneg_left (abs_le.mp (hbox.trans (mul_le_mul_of_nonneg_left hsum6 hLip_nn))).1 hL'_pos.le
    have hrw : (L' : ℝ) * -(Lip * (6 / (L' : ℝ))) = -Lip * 6 := by
      rw [mul_neg, ← mul_assoc, mul_comm (L' : ℝ) Lip, mul_assoc, mul_div_cancel₀ _ hL'_pos.ne']; ring
    have hm' : (L' : ℝ) * -(Lip * (6 / (L' : ℝ))) ≤
        (L' : ℝ) * (sliceRate ((m' : ℝ) / (L' : ℝ)) ((kL : ℝ) / (L' : ℝ)) - sliceRate a₀ r₀) := hm
    have hsub_mul : (L' : ℝ) * (sliceRate ((m' : ℝ) / (L' : ℝ)) ((kL : ℝ) / (L' : ℝ)) - sliceRate a₀ r₀) =
        (L' : ℝ) * sliceRate ((m' : ℝ) / (L' : ℝ)) ((kL : ℝ) / (L' : ℝ)) - (L' : ℝ) * sliceRate a₀ r₀ :=
      mul_sub _ _ _
    have hL'_sr : (L' : ℝ) * sliceRate a₀ r₀ = (L : ℝ) * sliceRate a₀ r₀ - sliceRate a₀ r₀ := by
      rw [hL'_r]; ring
    linarith [hm', hrw, hsub_mul, hL'_sr, hsr_hi]
  have hslice' := k00_slice_card_ge_exp_sliceRate (L := L') (m := m') (k := kL)
    (by omega) hm'_lt (by omega) hLmK' hbN' hsum'
  have hran_r : ((k00Slice L' m' kL).card : ℝ) / (L + 1 : ℝ) ≤ (S.card : ℝ) := by
    rw [div_le_iff₀' (by positivity)]
    exact_mod_cast (hran.trans (Nat.mul_le_mul_left L' (Finset.card_le_card hsubS))).trans
      (Nat.mul_le_mul_right _ (by omega : L' ≤ L + 1))
  have hden3 : ((L' + 1 : ℝ) ^ 3) ≤ ((L + 1 : ℝ) ^ 3) :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : L' + 1 ≤ L + 1)) 3
  calc Real.exp (-Lip * 6 - 2) * Real.exp ((L : ℝ) * sliceRate a₀ r₀) / ((L + 1 : ℝ) ^ 4)
      = (Real.exp (-Lip * 6 - 2 + (L : ℝ) * sliceRate a₀ r₀) / ((L + 1 : ℝ) ^ 3)) / (L + 1 : ℝ) := by
        rw [Real.exp_add]; field_simp
    _ ≤ (Real.exp ((L' : ℝ) * sliceRate ((m' : ℝ) / (L' : ℝ)) ((kL : ℝ) / (L' : ℝ))) / ((L' + 1 : ℝ) ^ 3)) /
          (L + 1 : ℝ) :=
        div_le_div_of_nonneg_right
          (div_le_div₀ (by positivity) (Real.exp_le_exp.mpr hlip_e) (by positivity) hden3) (by positivity)
    _ ≤ ((k00Slice L' m' kL).card : ℝ) / (L + 1 : ℝ) := div_le_div_of_nonneg_right hslice' (by positivity)
    _ ≤ (S.card : ℝ) := hran_r

/-- **Theorem 2 (`0` Axioms, `Side A` / `Side B`):** For every `α ∈ [rhoCritK00, 1]`, the
boundary-slice density and pruned-depth `mod 9` Fourier spike norm are bounded below by
`c / (L + 1)^6`, ruling out exponential decay across the entire supercritical regime. -/
theorem k00_supercritical_boundary_density_and_pruned_spike_converse (α : ℝ)
    (hαge : rhoCritK00 ≤ α) (hα1 : α ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      (c / ((L + 1 : ℝ) ^ 6) ≤
        ((k00BoundaryFinset L ⌊α * (L : ℝ)⌋₊).card : ℝ) /
          ((k00BallotFinset L ⌊α * (L : ℝ)⌋₊).card : ℝ)) ∧
      (isFreeDepth (L - 1) = false →
        c / (2 * ((L + 1 : ℝ) ^ 6)) ≤
          ‖(∑ w ∈ (prunedBoundaryFinset L).filter (fun w => countZeroZero L w ≤ ⌊α * (L : ℝ)⌋₊),
              eReal ((z3Output L w : ℝ) / 9)) /
            ((k00BallotFinset L ⌊α * (L : ℝ)⌋₊).card : ℂ)‖) := by
  set a₀ := alphaBallot
  have ha₀_0 : 0 < a₀ := alphaBallot_pos
  have ha₀_1 : a₀ < 1 := alphaBallot_lt_one
  have ha₀_half : 1 / 2 < a₀ := alphaBallot_gt_half
  set r₀ := min α ((1 - a₀) ^ 2)
  have hr₀_pos : 0 < r₀ := lt_min
    (lt_of_lt_of_le (lt_trans (by norm_num) rhoCritK00_decimal_bracket.1) hαge) (by positivity)
  have hr₀_le_sq : r₀ ≤ (1 - a₀) ^ 2 := min_le_right _ _
  have hr₀_le_α : r₀ ≤ α := min_le_left _ _
  have hr₀_ge_crit : rhoCritK00 ≤ r₀ := le_min hαge rhoCritK00_lt_sq_one_sub.le
  have ha_pos : 0 < 1 - a₀ - r₀ := by nlinarith
  have hb_pos : 0 < 2 * a₀ - 1 + r₀ := by linarith
  set x₀ := (1 - a₀ - r₀) / (2 * a₀ - 1 + r₀)
  set y₀ := r₀ / (1 - a₀ - r₀)
  have hx₀ : 0 < x₀ := div_pos ha_pos hb_pos
  have hy₀ : 0 < y₀ := div_pos hr₀_pos ha_pos
  have hdm_le1 : x₀ * (1 + x₀) / (1 + y₀) ≤ 1 := by
    rw [saddle_dm_factor_eq ha₀_1 ha_pos hb_pos, div_le_one (by positivity)]
    exact (rhoCritK00_le_iff hr₀_pos.le (by linarith)).mp hr₀_ge_crit
  have hdr_ge1 : 1 ≤ x₀ / y₀ := by
    rw [saddle_dr_factor_eq hr₀_pos ha_pos, one_le_div (by positivity)]
    have := saddle_dr_num_sub_den a₀ r₀; nlinarith
  have hdm_log : Real.log (x₀ * (1 + x₀) / (1 + y₀)) ≤ 0 := Real.log_nonpos (by positivity) hdm_le1
  have hdr_log : 0 ≤ Real.log (x₀ / y₀) := Real.log_nonneg hdr_ge1
  have hdr_zero_if : r₀ < α → Real.log (x₀ / y₀) = 0 := fun hlt => by
    have heq : r₀ = (1 - a₀) ^ 2 :=
      min_eq_right (by by_contra hc; push Not at hc; exact hlt.ne (min_eq_left hc.le))
    have : x₀ / y₀ = 1 := by
      rw [saddle_dr_factor_eq hr₀_pos ha_pos, div_eq_one_iff_eq (by positivity)]
      have := saddle_dr_num_sub_den a₀ r₀; linarith
    rw [this, Real.log_one]
  set δ : ℝ := min (min r₀ a₀) (min (1 - a₀ - r₀) (2 * a₀ - 1 + r₀)) / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := by
    have : δ ≤ a₀ / 2 := div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
    linarith
  set Lip := 12 * (|Real.log δ| + 1)
  have hLip_nn : 0 ≤ Lip := by positivity
  set C_up : ℝ := max ((1 + x₀) / (1 + y₀)) 1
  have hC_up_pos : 0 < C_up := by positivity
  set c : ℝ := Real.exp (-Lip * 6 - 2) / C_up
  have hc_pos : 0 < c := by positivity
  have hsr_bounds := sliceRate_bounds_in_simplex ha₀_0 ha₀_1 hr₀_pos ha_pos hb_pos
  set L₀ : ℕ := max 8 (Nat.ceil (16 / δ) + Nat.ceil (4 / r₀) + Nat.ceil (4 / (1 - a₀ - r₀)) + 4)
  refine ⟨c, hc_pos, L₀, by omega, fun L hL => ?_⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL_16d : 16 / δ ≤ (L : ℝ) :=
    (Nat.le_ceil (16 / δ)).trans (by exact_mod_cast (by omega : Nat.ceil (16 / δ) ≤ L))
  have hL_4r : 4 / r₀ ≤ (L : ℝ) :=
    (Nat.le_ceil (4 / r₀)).trans (by exact_mod_cast (by omega : Nat.ceil (4 / r₀) ≤ L))
  have hL_4a : 4 / (1 - a₀ - r₀) ≤ (L : ℝ) :=
    (Nat.le_ceil (4 / (1 - a₀ - r₀))).trans (by exact_mod_cast (by omega : Nat.ceil (4 / (1 - a₀ - r₀)) ≤ L))
  set K := ⌊α * (L : ℝ)⌋₊
  set K0 := ⌊r₀ * (L : ℝ)⌋₊
  have hK0_le_K : K0 ≤ K := Nat.floor_mono (mul_le_mul_of_nonneg_right hr₀_le_α hL_pos.le)
  have hK0_ge2 : 2 ≤ K0 := by
    have : 4 ≤ r₀ * (L : ℝ) := (div_le_iff₀' hr₀_pos).mp hL_4r
    exact Nat.le_floor (by norm_num; linarith)
  set kL := K0 - 1
  have hK0_lo : r₀ * (L : ℝ) - 1 < (K0 : ℝ) := by have := Nat.lt_floor_add_one (r₀ * (L : ℝ)); linarith
  have hK0_hi : (K0 : ℝ) ≤ r₀ * (L : ℝ) := Nat.floor_le (mul_nonneg hr₀_pos.le hL_pos.le)
  have hkL_r : (kL : ℝ) = (K0 : ℝ) - 1 := by
    dsimp only [kL]; rw [Nat.cast_sub (by omega : 1 ≤ K0), Nat.cast_one]
  -- Shared upper bound on |k00BallotFinset L K|
  have hup_tot : ((k00BallotFinset L K).card : ℝ) ≤
      (L + 1 : ℝ) ^ 2 * C_up * Real.exp ((L : ℝ) * sliceRate a₀ r₀) :=
    supercritical_ballot_card_upper (by omega) hL_pos ha₀_0 ha₀_1 rfl hr₀_pos hr₀_le_α hα1
      ha_pos hb_pos rfl rfl hdm_log hdr_log hdr_zero_if rfl hsr_bounds.1 rfl
  -- Shared box geometry
  have hδ_r : δ ≤ r₀ / 2 := div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
  have hδ_a : δ ≤ a₀ / 2 := div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
  have hδ_1 : δ ≤ (1 - a₀ - r₀) / 2 := div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  have hδ_2 : δ ≤ (2 * a₀ - 1 + r₀) / 2 := div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  have h16d_L : 16 / (L : ℝ) ≤ δ :=
    (div_le_iff₀ hL_pos).mpr ((div_le_iff₀' hδ_pos).mp hL_16d)
  have hbm_ap := ballotMinM_real_approx (by omega : 1 ≤ L)
  have h4_1ar : 4 ≤ (1 - a₀ - r₀) * (L : ℝ) := (div_le_iff₀' ha_pos).mp hL_4a
  have h1_4_r : 4 ≤ r₀ * (L : ℝ) := (div_le_iff₀' hr₀_pos).mp hL_4r
  have hcard_pos_r : (0 : ℝ) < ((k00BallotFinset L K).card : ℝ) := by
    exact_mod_cast k00BallotFinset_card_pos L K
  -- Part 1: boundary density ≥ c / (L + 1)^6
  have hbd_lo : Real.exp (-Lip * 6 - 2) * Real.exp ((L : ℝ) * sliceRate a₀ r₀) / ((L + 1 : ℝ) ^ 4) ≤
      ((k00BoundaryFinset L K).card : ℝ) := by
    have hm0_diff : |(ballotMinM L : ℝ) / (L : ℝ) - a₀| ≤ 2 / (L : ℝ) := by
      rw [abs_le]; constructor
      · rw [show -(2 / (L : ℝ)) = (-2) / (L : ℝ) by ring, div_le_iff₀' hL_pos, mul_sub, mul_div_cancel₀ _ hL_pos.ne']; linarith
      · rw [sub_le_iff_le_add, div_le_iff₀ hL_pos, add_mul, div_mul_cancel₀ _ hL_pos.ne']; linarith
    have hk_diff : |(kL : ℝ) / (L : ℝ) - r₀| ≤ 2 / (L : ℝ) := by
      rw [hkL_r, abs_le]; constructor
      · rw [show -(2 / (L : ℝ)) = (-2) / (L : ℝ) by ring, div_le_iff₀' hL_pos, mul_sub, mul_div_cancel₀ _ hL_pos.ne']; linarith
      · rw [sub_le_iff_le_add, div_le_iff₀ hL_pos, add_mul, div_mul_cancel₀ _ hL_pos.ne']; linarith
    have hm_r := abs_le.mp hm0_diff
    have hk_r := abs_le.mp hk_diff
    have h2d_L : 2 / (L : ℝ) ≤ δ / 2 := by
      have h := div_le_div_of_nonneg_right h16d_L (by norm_num : (0 : ℝ) ≤ 8)
      linarith [show 16 / (L : ℝ) / 8 = 2 / (L : ℝ) by ring, show δ / 8 ≤ δ / 2 by linarith]
    have h6d_L : 6 / (L : ℝ) ≤ δ := by
      have h := div_le_div_of_nonneg_right (show 6 / (L : ℝ) ≤ 16 / (L : ℝ) from
        div_le_div_of_nonneg_right (by norm_num) hL_pos.le) (by norm_num : (0 : ℝ) ≤ 1)
      linarith
    have hbox := sliceRate_lipschitz_box (m₁ := (ballotMinM L : ℝ) / (L : ℝ)) (r₁ := (kL : ℝ) / (L : ℝ))
      (m₂ := a₀) (r₂ := r₀) hδ_pos hδ_le1
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith [show 2 / (L : ℝ) + 2 / (L : ℝ) ≤ 6 / (L : ℝ) from
        by have := div_le_div_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 6) hL_pos.le; linarith [show 2 / (L : ℝ) + 2 / (L : ℝ) = 4 / (L : ℝ) by ring]])
      (by linarith [show 2 * (2 / (L : ℝ)) + 2 / (L : ℝ) = 6 / (L : ℝ) by ring])
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith)
    have hlip_e : -Lip * 6 - 2 + (L : ℝ) * sliceRate a₀ r₀ ≤
        (L : ℝ) * sliceRate ((ballotMinM L : ℝ) / (L : ℝ)) ((kL : ℝ) / (L : ℝ)) := by
      have hsum4 : |(ballotMinM L : ℝ) / (L : ℝ) - a₀| + |(kL : ℝ) / (L : ℝ) - r₀| ≤ 4 / (L : ℝ) := by
        linarith [hm0_diff, hk_diff, show 2 / (L : ℝ) + 2 / (L : ℝ) = 4 / (L : ℝ) by ring]
      have hm := mul_le_mul_of_nonneg_left (abs_le.mp (hbox.trans (mul_le_mul_of_nonneg_left hsum4 hLip_nn))).1 hL_pos.le
      have hrw : (L : ℝ) * -(Lip * (4 / (L : ℝ))) = -Lip * 4 := by field_simp [hL_pos.ne']
      linarith
    have hk_err4 : |(kL : ℝ) / (L : ℝ) - r₀| ≤ 4 / (L : ℝ) :=
      hk_diff.trans (div_le_div_of_nonneg_right (by norm_num) hL_pos.le)
    have ⟨hm0_lt, hLmK0, hbN0, hsum0⟩ :=
      nat_simplex_bounds (L := L) (m := ballotMinM L) (k := kL)
        hL_pos hr₀_pos.le hδ_pos hδ_1 hδ_2 h16d_L hm0_diff hk_err4
    have hslice := k00_slice_card_ge_exp_sliceRate (by omega : 1 ≤ L) hm0_lt (by omega : 1 ≤ kL) hLmK0 hbN0 hsum0
    have hsub : k00BoundaryFinset L K0 ⊆ k00BoundaryFinset L K := fun w hw => by
      rcases Finset.mem_filter.mp hw with ⟨hwb, hwm⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hwb).1,
        (Finset.mem_filter.mp hwb).2.trans hK0_le_K⟩, hwm⟩
    have hran := raney_k00BoundaryFinset_lower_bound (by omega : 1 ≤ L) (by omega : 1 ≤ K0)
    have hran_r : ((k00Slice L (ballotMinM L) kL).card : ℝ) / (L + 1 : ℝ) ≤
        ((k00BoundaryFinset L K).card : ℝ) := by
      rw [div_le_iff₀' (by positivity)]
      exact_mod_cast (hran.trans (Nat.mul_le_mul_left L (Finset.card_le_card hsub))).trans
        (Nat.mul_le_mul_right _ (by omega : L ≤ L + 1))
    calc Real.exp (-Lip * 6 - 2) * Real.exp ((L : ℝ) * sliceRate a₀ r₀) / ((L + 1 : ℝ) ^ 4)
        = (Real.exp (-Lip * 6 - 2 + (L : ℝ) * sliceRate a₀ r₀) / ((L + 1 : ℝ) ^ 3)) / (L + 1 : ℝ) := by
          rw [Real.exp_add]; field_simp
      _ ≤ ((k00Slice L (ballotMinM L) kL).card : ℝ) / (L + 1 : ℝ) :=
          div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hlip_e) (by positivity)).trans hslice)
            (by positivity)
      _ ≤ ((k00BoundaryFinset L K).card : ℝ) := hran_r
  have hpart1 : c / ((L + 1 : ℝ) ^ 6) ≤
      ((k00BoundaryFinset L K).card : ℝ) / ((k00BallotFinset L K).card : ℝ) := by
    calc c / ((L + 1 : ℝ) ^ 6)
        = (Real.exp (-Lip * 6 - 2) * Real.exp ((L : ℝ) * sliceRate a₀ r₀) / ((L + 1 : ℝ) ^ 4)) /
            ((L + 1 : ℝ) ^ 2 * C_up * Real.exp ((L : ℝ) * sliceRate a₀ r₀)) := by
          dsimp only [c]; field_simp
      _ ≤ ((k00BoundaryFinset L K).card : ℝ) / ((k00BallotFinset L K).card : ℝ) :=
          div_le_div₀ (by positivity) hbd_lo hcard_pos_r hup_tot
  refine ⟨hpart1, fun hpruned => ?_⟩
  -- Part 2: pruned boundary slice mod-9 spike converse ≥ c / (2 * (L + 1)^6)
  set S := (prunedBoundaryFinset L).filter (fun w => countZeroZero L w ≤ K)
  have hS_lo : Real.exp (-Lip * 6 - 2) * Real.exp ((L : ℝ) * sliceRate a₀ r₀) / ((L + 1 : ℝ) ^ 4) ≤ (S.card : ℝ) :=
    supercritical_pruned_card_lower (by omega) hL_pos ha₀_0 ha₀_1 ha₀_half rfl hr₀_pos hr₀_le_sq
      hδ_pos hδ_le1 hδ_r hδ_a hδ_1 hδ_2 hLip_nn rfl h16d_L hsr_bounds.2 hK0_le_K hK0_ge2
      hK0_lo hK0_hi hpruned
  have ⟨_, hmod, _, _⟩ := pruned_boundary_slice_mod3_mod9_rigidity_and_spike_identity (by omega : 2 ≤ L) hpruned
  have hrot : ∀ w ∈ S, (1 : ℝ) / 2 ≤ (eReal (-1 / 18) * eReal ((z3Output L w : ℝ) / 9)).re := by
    intro w hw
    have h9 := (hmod w (Finset.mem_filter.mp hw).1).2 (by omega)
    rw [← eReal_add]
    have hcos_eq : ∀ x : ℝ, (eReal x).re = Real.cos (2 * Real.pi * x) := fun x => by
      unfold eReal
      rw [show (2 * Real.pi * Complex.I * (x : ℂ) : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I]
      rw [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    rcases h9 with h2 | h8
    · set q := z3Output L w / 9
      have harg : (-1 : ℝ) / 18 + (z3Output L w : ℝ) / 9 = (1 : ℝ) / 6 + ((q : ℤ) : ℝ) := by
        rw [show z3Output L w = 9 * q + 2 by omega]; push_cast; ring
      rw [harg, eReal_add_int, hcos_eq, show 2 * Real.pi * (1 / 6) = Real.pi / 3 by ring, Real.cos_pi_div_three]
    · set q := z3Output L w / 9
      have harg : (-1 : ℝ) / 18 + (z3Output L w : ℝ) / 9 = (5 : ℝ) / 6 + ((q : ℤ) : ℝ) := by
        rw [show z3Output L w = 9 * q + 8 by omega]; push_cast; ring
      rw [harg, eReal_add_int, hcos_eq, show 2 * Real.pi * (5 / 6) = 2 * Real.pi - Real.pi / 3 by ring,
        Real.cos_two_pi_sub, Real.cos_pi_div_three]
  have hnorm_ge : (S.card : ℝ) / 2 ≤ ‖∑ w ∈ S, eReal ((z3Output L w : ℝ) / 9)‖ := by
    calc (S.card : ℝ) / 2
        = ∑ _w ∈ S, ((1 : ℝ) / 2) := by simp; ring
      _ ≤ ∑ w ∈ S, (eReal (-1 / 18) * eReal ((z3Output L w : ℝ) / 9)).re := Finset.sum_le_sum hrot
      _ = (eReal (-1 / 18) * ∑ w ∈ S, eReal ((z3Output L w : ℝ) / 9)).re := by
          rw [Finset.mul_sum, Complex.re_sum]
      _ ≤ ‖eReal (-1 / 18) * ∑ w ∈ S, eReal ((z3Output L w : ℝ) / 9)‖ := Complex.re_le_norm _
      _ = ‖∑ w ∈ S, eReal ((z3Output L w : ℝ) / 9)‖ := by rw [norm_mul, norm_eReal, one_mul]
  rw [norm_div, Complex.norm_natCast]
  calc c / (2 * ((L + 1 : ℝ) ^ 6))
      = (Real.exp (-Lip * 6 - 2) * Real.exp ((L : ℝ) * sliceRate a₀ r₀) / ((L + 1 : ℝ) ^ 4) / 2) /
          ((L + 1 : ℝ) ^ 2 * C_up * Real.exp ((L : ℝ) * sliceRate a₀ r₀)) := by
        dsimp only [c]; field_simp
    _ ≤ (S.card : ℝ) / 2 / ((k00BallotFinset L K).card : ℝ) :=
        div_le_div₀ (by positivity) (by linarith [hS_lo]) hcard_pos_r hup_tot
    _ ≤ ‖∑ w ∈ S, eReal ((z3Output L w : ℝ) / 9)‖ / ((k00BallotFinset L K).card : ℝ) :=
        div_le_div_of_nonneg_right hnorm_ge (by positivity)

/-- **Principal `#620` Bundle (`0` Axioms, `Side A` / `Side B`):**
Exact closed-form `k_00` phase transition at `ρ* ≈ 0.0956425305` on actual unweighted `C_L`,
with explicit non-closure declaration (`collatz_conjecture_closed = false`). -/
theorem sharp_k00_phase_transition_subcritical_and_converse :
    ((95642 / 1000000 : ℝ) < rhoCritK00 ∧ rhoCritK00 < (95643 / 1000000 : ℝ)) ∧
    (∀ r : ℝ, 0 ≤ r → r < 1 - alphaBallot →
      (r < rhoCritK00 ↔
        (1 - alphaBallot) * (2 * alphaBallot - 1 + r) ^ 2 <
          alphaBallot * (1 - alphaBallot - r) ^ 2)) ∧
    (∀ α : ℝ, 0 ≤ α → α < rhoCritK00 →
      ∃ ε : ℝ, 0 < ε ∧ ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L →
        ((((k00BallotFinset L ⌊α * (L : ℝ)⌋₊).filter
            (fun w => finOnes L w ≤ ballotMinM L + ⌊ε * (L : ℝ)⌋₊)).card : ℝ) /
          ((k00BallotFinset L ⌊α * (L : ℝ)⌋₊).card : ℝ) ≤ C * (1 - η) ^ L) ∧
        (∀ r : ZMod (2 ^ L),
          ‖(∑ w ∈ k00BoundaryFinset L ⌊α * (L : ℝ)⌋₊, addCharB L (r * zPreimage L w)) /
            ((k00BallotFinset L ⌊α * (L : ℝ)⌋₊).card : ℂ)‖ ≤ C * (1 - η) ^ L)) ∧
    (∀ α : ℝ, rhoCritK00 ≤ α → α ≤ 1 →
      ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        (c / ((L + 1 : ℝ) ^ 6) ≤
          ((k00BoundaryFinset L ⌊α * (L : ℝ)⌋₊).card : ℝ) /
            ((k00BallotFinset L ⌊α * (L : ℝ)⌋₊).card : ℝ)) ∧
        (isFreeDepth (L - 1) = false →
          c / (2 * ((L + 1 : ℝ) ^ 6)) ≤
            ‖(∑ w ∈ (prunedBoundaryFinset L).filter (fun w => countZeroZero L w ≤ ⌊α * (L : ℝ)⌋₊),
                eReal ((z3Output L w : ℝ) / 9)) /
              ((k00BallotFinset L ⌊α * (L : ℝ)⌋₊).card : ℂ)‖)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨rhoCritK00_decimal_bracket,
    fun _ hr0 hr1 => rho_lt_rhoCritK00_iff hr0 hr1,
    k00_subcritical_sharp_band_and_fourier_exp_decay,
    k00_supercritical_boundary_density_and_pruned_spike_converse,
    ⟨false, rfl⟩⟩

end

end CollatzAnalytic.SharpK00PhaseTransitionCore

/- APAF Bioinformatics | SharpK00PhaseTransitionCore.lean | Approved | 2026-12-23 -/
