/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.No000SubcriticalDecayBase
import CollatzAnalytic.ClumpedWedgeSubcriticalBase
import CollatzAnalytic.SharpK00PhaseTransitionCore

/-!
# Sharp 2D `(k_00, k_000)` Phase-Transition Frontier Past `#620` (`#621`)

Upgrades `#620` (`SharpK00PhaseTransitionCore`, `ρ* ≈ 0.0956425305`) unconditionally (`0` extra
axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides) on actual
unweighted `C_L`:

1. Exact 3-binomial stars-and-bars identities (`general`, `000`-free, and `slice2DEnd1`).
2. Exact 6-digit brackets for `rhoCritNo000` (`≈ 0.08770024`) and `rhoCritClumpMax`
   (`≈ 0.12807653`, exceeding `1.33 * rhoCritK00`).
3. Full two-sided `000`-free phase transition: subcritical (`α ∈ [0, rhoCritNo000)`) exponential
   linear-band & uniform all-frequency Fourier decay, and supercritical (`α ∈ [rhoCritNo000, 1]`)
   polynomial `c / (L + 1)^5` boundary-density & pruned-depth `mod 9` spike converse.
4. Clumped 2D wedge subcritical exponential decay strictly past `#620` (explicit witness
   `(ρ₂, ρ₃) = (11 / 100, 9 / 100)` with `rhoCritK00 < 11 / 100` and `gammaStar2D > 0`).

Honest scope: resolves the 2D `(k_00, k_000)` phase boundary on unweighted `C_L`; does **not**
exclude general `C_L^{aper}` survivors and does **not** close the Collatz conjecture.
-/

namespace CollatzAnalytic.Sharp2DK00K000PhaseTransitionCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.SturmianFreeDepthDiamondSupermartingaleBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.PrunedBoundaryRigidityBase
open CollatzAnalytic.BoundedZeroZeroStarsAndBarsBase
open CollatzAnalytic.SharpK00PhaseTransitionBase
open CollatzAnalytic.K00K000StarsAndBarsBase
open CollatzAnalytic.K00K000RaneyAndGfBase
open CollatzAnalytic.Sharp2DK00K000PhaseTransitionBase
open CollatzAnalytic.No000SubcriticalDecayBase
open CollatzAnalytic.ClumpedWedgeSubcriticalBase

private lemma no000_supercrit_ballot_upper {L K : ℕ} {a₀ r₀ α x₁ x₂ C_up : ℝ}
    (hL1 : 1 ≤ L) (hL_pos : (0 : ℝ) < (L : ℝ)) (ha₀_0 : 0 < a₀) (ha₀_eq : a₀ = alphaBallot)
    (hr₀_pos : 0 < r₀) (hr₀_le_α : r₀ ≤ α) (hα1 : α ≤ 1)
    (ha_pos : 0 < 1 - a₀ - 2 * r₀) (hb_pos : 0 < 2 * a₀ - 1 + r₀)
    (hx₁_eq : x₁ = (1 - a₀ - r₀) / (2 * a₀ - 1 + r₀))
    (hx₂_eq : x₂ = r₀ / (1 - a₀ - 2 * r₀))
    (hdm_log : Real.log (x₁ * (1 + x₁) / (1 + x₂)) ≤ 0)
    (hdr_log : 0 ≤ Real.log (x₁ / (x₂ * (1 + x₂))))
    (hdr_zero : r₀ < α → Real.log (x₁ / (x₂ * (1 + x₂))) = 0)
    (hC_up_eq : C_up = max (1 + x₁) 1)
    (hsr_nn : 0 ≤ sliceRateNo000 a₀ r₀)
    (hK_eq : K = ⌊α * (L : ℝ)⌋₊) :
    ((no000BallotFinset L K).card : ℝ) ≤
      (L + 1 : ℝ) ^ 2 * C_up * Real.exp ((L : ℝ) * sliceRateNo000 a₀ r₀) := by
  have hx₁ : 0 < x₁ := by rw [hx₁_eq]; exact div_pos (by linarith) hb_pos
  have hx₂ : 0 < x₂ := by rw [hx₂_eq]; exact div_pos hr₀_pos ha_pos
  have hC_pos : 0 < C_up := by rw [hC_up_eq]; positivity
  have hsub : no000BallotFinset L K ⊆ (Finset.range (L + 1)).biUnion (fun m =>
      (Finset.range (K + 1)).biUnion (fun k =>
        if ballotMinM L ≤ m then k00k000Slice L m k 0 else ∅)) := by
    intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwb, h3, h2⟩
    have hml : finOnes L w ≤ L := by
      change (Finset.filter (fun j => extWord L w j = true) (Finset.range L)).card ≤ L
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range L)
    have hge : ballotMinM L ≤ finOnes L w := ballotMinM_le_of_lt (by
      have := (Finset.mem_filter.mp hwb).2 ⟨L - 1, by omega⟩
      simpa [finOnes, zero_add, show L - 1 + 1 = L by omega] using this)
    exact Finset.mem_biUnion.mpr ⟨finOnes L w, Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨countZeroZero L w, Finset.mem_range.mpr (by omega),
        by rw [ite_eq_left hge]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl, h3⟩⟩⟩
  have hcard_le : ((no000BallotFinset L K).card : ℝ) ≤
      ∑ m ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (K + 1),
        ((if ballotMinM L ≤ m then k00k000Slice L m k 0 else ∅).card : ℝ) := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le (s := Finset.range (L + 1))
      (t := fun m => (Finset.range (K + 1)).biUnion (fun k =>
        if ballotMinM L ≤ m then k00k000Slice L m k 0 else ∅))
    have h3 : ∑ m ∈ Finset.range (L + 1),
          ((Finset.range (K + 1)).biUnion (fun k =>
            if ballotMinM L ≤ m then k00k000Slice L m k 0 else ∅)).card ≤
        ∑ m ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (K + 1),
          (if ballotMinM L ≤ m then k00k000Slice L m k 0 else ∅).card :=
      Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
    exact_mod_cast h1.trans (h2.trans h3)
  have hterm : ∀ m ∈ Finset.range (L + 1), ∀ k ∈ Finset.range (K + 1),
      ((if ballotMinM L ≤ m then k00k000Slice L m k 0 else ∅).card : ℝ) ≤
        C_up * Real.exp ((L : ℝ) * sliceRateNo000 a₀ r₀) := by
    intro m hm k hk
    by_cases hge : ballotMinM L ≤ m
    · rw [ite_eq_left hge]
      have hm' : m ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
      have hk' : k ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      by_cases hmlt : m < L
      · refine (no000_slice_card_le_exp_gfVal hL1 hmlt hx₁ hx₂).trans ?_
        have hsd : gfValNo000 a₀ r₀ x₁ x₂ = sliceRateNo000 a₀ r₀ := by
          rw [hx₁_eq, hx₂_eq]; exact sliceRateNo000_eq_saddle_gf ha₀_0 hr₀_pos ha_pos hb_pos
        have hm_ge : a₀ ≤ (m : ℝ) / (L : ℝ) := by
          have hbm : a₀ * (L : ℝ) < (ballotMinM L : ℝ) := by rw [ha₀_eq]; exact (ballotMinM_real_approx hL1).1
          exact (le_div_iff₀ hL_pos).mpr (hbm.le.trans (by exact_mod_cast hge))
        have hdm_t := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ (m : ℝ) / (L : ℝ) - a₀) hdm_log
        have hdr_t : ((k : ℝ) / (L : ℝ) - r₀) * Real.log (x₁ / (x₂ * (1 + x₂))) ≤ 0 := by
          by_cases heq : r₀ = α
          · have hK_hi : (K : ℝ) ≤ α * (L : ℝ) := by
              rw [hK_eq]; exact Nat.floor_le (mul_nonneg (by linarith) hL_pos.le)
            have hk_le : (k : ℝ) / (L : ℝ) ≤ r₀ := by
              rw [heq]; exact (div_le_iff₀ hL_pos).mpr ((Nat.cast_le.mpr hk').trans hK_hi)
            exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hdr_log
          · rw [hdr_zero (lt_of_le_of_ne hr₀_le_α heq), mul_zero]
        have hgf_le : gfValNo000 ((m : ℝ) / (L : ℝ)) ((k : ℝ) / (L : ℝ)) x₁ x₂ ≤ sliceRateNo000 a₀ r₀ := by
          rw [gfValNo000_affine_diff _ _ a₀ r₀ x₁ x₂ hx₁ hx₂, hsd]; linarith
        exact mul_le_mul (by rw [hC_up_eq]; exact le_max_left _ _)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgf_le hL_pos.le))
          (Real.exp_pos _).le hC_pos.le
      · have hsub_s : k00k000Slice L m k 0 ⊆ k00Slice L m k := fun w hw => by
          rcases Finset.mem_filter.mp hw with ⟨_, ho, h2, _⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, h2⟩
        have hc1 : ((k00k000Slice L m k 0).card : ℝ) ≤ 1 := by
          exact_mod_cast (Finset.card_le_card hsub_s).trans (card_k00Slice_le_one_of_ge (by omega))
        have h1e : 1 ≤ Real.exp ((L : ℝ) * sliceRateNo000 a₀ r₀) := Real.one_le_exp_iff.mpr (by positivity)
        have h1c : 1 ≤ C_up := by rw [hC_up_eq]; exact le_max_right _ _
        exact hc1.trans (by nlinarith)
    · rw [ite_eq_right hge]; simp; positivity
  have hK_le : (K + 1 : ℝ) ≤ (L + 1 : ℝ) := by
    have hK_hi : (K : ℝ) ≤ α * (L : ℝ) := by rw [hK_eq]; exact Nat.floor_le (mul_nonneg (by linarith) hL_pos.le)
    exact_mod_cast (show K + 1 ≤ L + 1 by exact_mod_cast (by nlinarith : (K + 1 : ℝ) ≤ (L + 1 : ℝ)))
  calc ((no000BallotFinset L K).card : ℝ)
      ≤ ∑ _m ∈ Finset.range (L + 1), ∑ _k ∈ Finset.range (K + 1),
          (C_up * Real.exp ((L : ℝ) * sliceRateNo000 a₀ r₀)) :=
        hcard_le.trans (Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun k hk => hterm m hm k hk)
    _ = (L + 1 : ℝ) * (K + 1 : ℝ) * (C_up * Real.exp ((L : ℝ) * sliceRateNo000 a₀ r₀)) := by simp; ring
    _ ≤ (L + 1 : ℝ) ^ 2 * C_up * Real.exp ((L : ℝ) * sliceRateNo000 a₀ r₀) := by
        have := mul_le_mul_of_nonneg_left hK_le (by positivity : (0 : ℝ) ≤ L + 1)
        nlinarith [this, show 0 ≤ C_up * Real.exp ((L : ℝ) * sliceRateNo000 a₀ r₀) by positivity]

private lemma no000_slice_lower_from_box {L m k : ℕ} {a₀ r₀ δ Lip : ℝ}
    (hL1 : 1 ≤ L) (hL_pos : (0 : ℝ) < (L : ℝ)) (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    (hδ_r : δ ≤ r₀ / 2) (hδ_a : δ ≤ a₀ / 2)
    (hδ_1 : δ ≤ (1 - a₀ - 2 * r₀) / 2) (hδ_2 : δ ≤ (2 * a₀ - 1 + r₀) / 2)
    (hLip_nn : 0 ≤ Lip) (hLip_eq : Lip = 12 * (|Real.log δ| + 1))
    (h16d_L : 16 / (L : ℝ) ≤ δ) (hm_err : |(m : ℝ) / (L : ℝ) - a₀| ≤ 2 / (L : ℝ))
    (hk_err : |(k : ℝ) / (L : ℝ) - r₀| ≤ 2 / (L : ℝ)) (hk1 : 1 ≤ k) :
    Real.exp (-Lip * 4) * Real.exp ((L : ℝ) * sliceRateNo000 a₀ r₀) / ((L + 1 : ℝ) ^ 2) ≤
      ((slice2DEnd1 L m k 0).card : ℝ) := by
  have h16 : 16 ≤ δ * (L : ℝ) := (div_le_iff₀ hL_pos).mp h16d_L
  have h2d : 2 / (L : ℝ) ≤ δ / 4 := by
    have := div_le_div_of_nonneg_right h16d_L (by norm_num : (0 : ℝ) ≤ 8)
    linarith [show 16 / (L : ℝ) / 8 = 2 / (L : ℝ) by ring, show δ / 8 ≤ δ / 4 by linarith]
  have hmr := abs_le.mp hm_err; have hkr := abs_le.mp hk_err
  have hmlt : m < L := by
    have : (m : ℝ) / (L : ℝ) < 1 := by linarith
    exact_mod_cast (div_lt_one hL_pos).mp this
  have h2k_le : 2 * k ≤ L - m := by
    have h1 : (m : ℝ) / (L : ℝ) + 2 * ((k : ℝ) / (L : ℝ)) ≤ 1 := by linarith
    have hm' := mul_le_mul_of_nonneg_right h1 hL_pos.le
    rw [add_mul, div_mul_cancel₀ _ hL_pos.ne', mul_assoc, div_mul_cancel₀ _ hL_pos.ne', one_mul] at hm'
    exact_mod_cast (by rw [Nat.cast_sub hmlt.le]; push_cast; linarith : (2 * k : ℝ) ≤ ((L - m : ℕ) : ℝ))
  have ha_n : 1 ≤ L - m - 2 * k := by
    have h1 : δ / 4 ≤ 1 - (m : ℝ) / (L : ℝ) - 2 * ((k : ℝ) / (L : ℝ)) := by linarith
    have hm' := mul_le_mul_of_nonneg_right h1 hL_pos.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hL_pos.ne', mul_assoc, div_mul_cancel₀ _ hL_pos.ne', one_mul] at hm'
    exact_mod_cast (by rw [Nat.cast_sub h2k_le, Nat.cast_sub hmlt.le]; push_cast; linarith : (1 : ℝ) ≤ ((L - m - 2 * k : ℕ) : ℝ))
  have hb_n : 1 ≤ 2 * m + k - L := by
    have h1 : δ / 4 ≤ 2 * ((m : ℝ) / (L : ℝ)) - 1 + (k : ℝ) / (L : ℝ) := by linarith
    have hm' := mul_le_mul_of_nonneg_right h1 hL_pos.le
    rw [add_mul, sub_mul, mul_assoc, div_mul_cancel₀ _ hL_pos.ne', one_mul, div_mul_cancel₀ _ hL_pos.ne'] at hm'
    have hleL : L ≤ 2 * m + k := by exact_mod_cast (by linarith : (L : ℝ) ≤ 2 * (m : ℝ) + (k : ℝ))
    exact_mod_cast (by rw [Nat.cast_sub hleL]; push_cast; linarith : (1 : ℝ) ≤ ((2 * m + k - L : ℕ) : ℝ))
  have hlip := sliceRateNo000_lipschitz_box
    (m₁ := (m : ℝ) / (L : ℝ)) (r₁ := (k : ℝ) / (L : ℝ)) (m₂ := a₀) (r₂ := r₀)
    hδ_pos hδ_le1
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith)
  rw [← hLip_eq] at hlip
  have hsum4 : |(m : ℝ) / (L : ℝ) - a₀| + |(k : ℝ) / (L : ℝ) - r₀| ≤ 4 / (L : ℝ) := by
    linarith [hm_err, hk_err, show 2 / (L : ℝ) + 2 / (L : ℝ) = 4 / (L : ℝ) by ring]
  have hle_e := mul_le_mul_of_nonneg_left (abs_le.mp (hlip.trans (mul_le_mul_of_nonneg_left hsum4 hLip_nn))).1 hL_pos.le
  have hrw : (L : ℝ) * -(Lip * (4 / (L : ℝ))) = -Lip * 4 := by field_simp [hL_pos.ne']
  have hlip_e : -Lip * 4 + (L : ℝ) * sliceRateNo000 a₀ r₀ ≤
      (L : ℝ) * sliceRateNo000 ((m : ℝ) / (L : ℝ)) ((k : ℝ) / (L : ℝ)) := by linarith
  calc Real.exp (-Lip * 4) * Real.exp ((L : ℝ) * sliceRateNo000 a₀ r₀) / ((L + 1 : ℝ) ^ 2)
      = Real.exp (-Lip * 4 + (L : ℝ) * sliceRateNo000 a₀ r₀) / ((L + 1 : ℝ) ^ 2) := by rw [Real.exp_add]
    _ ≤ Real.exp ((L : ℝ) * sliceRateNo000 ((m : ℝ) / (L : ℝ)) ((k : ℝ) / (L : ℝ))) / ((L + 1 : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hlip_e) (by positivity)
    _ ≤ _ := no000_slice_end1_card_ge_exp_sliceRate hL1 hmlt hk1 ha_n hb_n

/-- **Theorem 3 of `#621` (`0` Axioms, `Side A` / `Side B`):** For every `α ∈ [rhoCritNo000, 1]`,
both boundary-slice density and pruned-depth `mod 9` spike norm on `no000BallotFinset L ⌊α L⌋₊`
are bounded below by `c / (L + 1)^5`. -/
theorem no000_supercritical_boundary_density_and_pruned_spike_converse (α : ℝ)
    (hαge : rhoCritNo000 ≤ α) (hα1 : α ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      (c / ((L + 1 : ℝ) ^ 5) ≤
        ((no000BoundaryFinset L ⌊α * (L : ℝ)⌋₊).card : ℝ) /
          ((no000BallotFinset L ⌊α * (L : ℝ)⌋₊).card : ℝ)) ∧
      (isFreeDepth (L - 1) = false →
        c / (2 * ((L + 1 : ℝ) ^ 5)) ≤
          ‖(∑ w ∈ (prunedBoundaryFinset L).filter
                (fun w => countZeroZeroZero L w = 0 ∧ countZeroZero L w ≤ ⌊α * (L : ℝ)⌋₊),
              eReal ((z3Output L w : ℝ) / 9)) /
            ((no000BallotFinset L ⌊α * (L : ℝ)⌋₊).card : ℂ)‖) := by
  set a₀ := alphaBallot
  have ha₀_0 : 0 < a₀ := alphaBallot_pos
  have ha₀_1 : a₀ < 1 := alphaBallot_lt_one
  have ha₀_half : 1 / 2 < a₀ := alphaBallot_gt_half
  set r₀ := min α rhoPeakNo000
  have hr₀_pos : 0 < r₀ := lt_min
    (lt_of_lt_of_le (lt_trans (by norm_num) rhoCritNo000_decimal_bracket.1) hαge)
    (lt_trans (lt_trans (by norm_num) rhoCritNo000_decimal_bracket.1) rhoPeakNo000_spec.1)
  have hr₀_le_α : r₀ ≤ α := min_le_left _ _
  have hr₀_le_pk : r₀ ≤ rhoPeakNo000 := min_le_right _ _
  have hr₀_ge_crit : rhoCritNo000 ≤ r₀ := le_min hαge rhoPeakNo000_spec.1.le
  have ha_pos : 0 < 1 - a₀ - 2 * r₀ := by
    have := alphaBallot_bracket.2; have := hr₀_le_pk.trans_lt rhoPeakNo000_spec.2.1; linarith
  have hb_pos : 0 < 2 * a₀ - 1 + r₀ := by linarith
  set x₁ := (1 - a₀ - r₀) / (2 * a₀ - 1 + r₀)
  set x₂ := r₀ / (1 - a₀ - 2 * r₀)
  have hx₁ : 0 < x₁ := div_pos (by linarith) hb_pos
  have hx₂ : 0 < x₂ := div_pos hr₀_pos ha_pos
  have hdm_le1 : x₁ * (1 + x₁) / (1 + x₂) ≤ 1 := by
    rw [no000_saddle_dm_factor_eq ha_pos hb_pos, div_le_one (by positivity)]
    have hnot : ¬ (0 < gammaStar2D r₀ 0) :=
      fun hp => not_lt.mpr hr₀_ge_crit ((gammaStar2D_no000_pos_iff hr₀_pos.le).mp hp)
    unfold gammaStar2D at hnot; linarith
  have hdr_ge1 : 1 ≤ x₁ / (x₂ * (1 + x₂)) := by
    rw [no000_saddle_dr_factor_eq hr₀_pos ha_pos hb_pos, one_le_div (by positivity)]
    exact rhoPeakNo000_spec.2.2.2 r₀ hr₀_pos.le hr₀_le_pk
  have hdm_log : Real.log (x₁ * (1 + x₁) / (1 + x₂)) ≤ 0 := Real.log_nonpos (by positivity) hdm_le1
  have hdr_log : 0 ≤ Real.log (x₁ / (x₂ * (1 + x₂))) := Real.log_nonneg hdr_ge1
  have hdr_zero : r₀ < α → Real.log (x₁ / (x₂ * (1 + x₂))) = 0 := fun hlt => by
    have heq : r₀ = rhoPeakNo000 :=
      min_eq_right (by by_contra hc; push Not at hc; exact hlt.ne (min_eq_left hc.le))
    have : x₁ / (x₂ * (1 + x₂)) = 1 := by
      rw [no000_saddle_dr_factor_eq hr₀_pos ha_pos hb_pos, div_eq_one_iff_eq (by positivity), heq]
      exact rhoPeakNo000_spec.2.2.1
    rw [this, Real.log_one]
  set δ : ℝ := min (min r₀ a₀) (min (1 - a₀ - 2 * r₀) (2 * a₀ - 1 + r₀)) / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := by
    have : δ ≤ a₀ / 2 := div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
    linarith
  set Lip := 12 * (|Real.log δ| + 1)
  have hLip_nn : 0 ≤ Lip := by positivity
  set C_up : ℝ := max (1 + x₁) 1
  have hC_pos : 0 < C_up := by positivity
  set c : ℝ := Real.exp (-Lip * 4 - 2) / C_up
  have hc_pos : 0 < c := by positivity
  have hsr_bd := sliceRateNo000_bounds_in_simplex ha₀_0 hr₀_pos ha_pos hb_pos
  set L₀ : ℕ := max 8 (Nat.ceil (32 / δ) + Nat.ceil (4 / r₀) + 4)
  refine ⟨c, hc_pos, L₀, by omega, fun L hL => ?_⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have h32d_L : 32 / (L : ℝ) ≤ δ := (div_le_iff₀ hL_pos).mpr ((div_le_iff₀' hδ_pos).mp
    ((Nat.le_ceil (32 / δ)).trans (by exact_mod_cast (by omega : Nat.ceil (32 / δ) ≤ L))))
  have h16d_L : 16 / (L : ℝ) ≤ δ :=
    (div_le_div_of_nonneg_right (by norm_num) hL_pos.le).trans h32d_L
  have h4r : 4 ≤ r₀ * (L : ℝ) := (div_le_iff₀' hr₀_pos).mp
    ((Nat.le_ceil (4 / r₀)).trans (by exact_mod_cast (by omega : Nat.ceil (4 / r₀) ≤ L)))
  set K := ⌊α * (L : ℝ)⌋₊
  set K0 := ⌊r₀ * (L : ℝ)⌋₊
  have hK0_le_K : K0 ≤ K := Nat.floor_mono (mul_le_mul_of_nonneg_right hr₀_le_α hL_pos.le)
  have hK0_ge1 : 1 ≤ K0 := Nat.le_floor (by norm_num; linarith)
  have hup_tot := no000_supercrit_ballot_upper (by omega) hL_pos ha₀_0 rfl hr₀_pos hr₀_le_α hα1
    ha_pos hb_pos rfl rfl hdm_log hdr_log hdr_zero rfl hsr_bd.1 rfl
  have hδ_r : δ ≤ r₀ / 2 := div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
  have hδ_a : δ ≤ a₀ / 2 := div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
  have hδ_1 : δ ≤ (1 - a₀ - 2 * r₀) / 2 := div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  have hδ_2 : δ ≤ (2 * a₀ - 1 + r₀) / 2 := div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  have hcard_pos_r : (0 : ℝ) < ((no000BallotFinset L K).card : ℝ) := by
    exact_mod_cast no000BallotFinset_card_pos L K
  have hbm_ap := ballotMinM_real_approx (by omega : 1 ≤ L)
  have hm0_err : |(ballotMinM L : ℝ) / (L : ℝ) - a₀| ≤ 2 / (L : ℝ) := by
    rw [abs_le]; constructor
    · rw [show -(2 / (L : ℝ)) = (-2) / (L : ℝ) by ring, div_le_iff₀' hL_pos, mul_sub, mul_div_cancel₀ _ hL_pos.ne']; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hL_pos, add_mul, div_mul_cancel₀ _ hL_pos.ne']; linarith
  have hK0_err : |(K0 : ℝ) / (L : ℝ) - r₀| ≤ 2 / (L : ℝ) :=
    (CollatzAnalytic.SharpK00SubcriticalDecayBase.abs_floor_div_sub_le (L := L) r₀ hr₀_pos.le (by omega)).trans
      (div_le_div_of_nonneg_right (by norm_num) hL_pos.le)
  have hbd_lo : Real.exp (-Lip * 4 - 2) * Real.exp ((L : ℝ) * sliceRateNo000 a₀ r₀) / ((L + 1 : ℝ) ^ 3) ≤
      ((no000BoundaryFinset L K).card : ℝ) := by
    have hs := no000_slice_lower_from_box (by omega) hL_pos hδ_pos hδ_le1 hδ_r hδ_a hδ_1 hδ_2
      hLip_nn rfl h16d_L hm0_err hK0_err hK0_ge1
    have hran := raney_no000BoundaryFinset_lower_bound (by omega : 1 ≤ L) hK0_le_K
    have hran_r : ((slice2DEnd1 L (ballotMinM L) K0 0).card : ℝ) / (L + 1 : ℝ) ≤ ((no000BoundaryFinset L K).card : ℝ) := by
      rw [div_le_iff₀' (by positivity)]
      exact_mod_cast hran.trans (Nat.mul_le_mul_right _ (by omega : L ≤ L + 1))
    calc Real.exp (-Lip * 4 - 2) * Real.exp ((L : ℝ) * sliceRateNo000 a₀ r₀) / ((L + 1 : ℝ) ^ 3)
        ≤ (Real.exp (-Lip * 4) * Real.exp ((L : ℝ) * sliceRateNo000 a₀ r₀) / ((L + 1 : ℝ) ^ 2)) / (L + 1 : ℝ) := by
          rw [show Real.exp (-Lip * 4 - 2) = Real.exp (-2) * Real.exp (-Lip * 4) by rw [← Real.exp_add]; congr 1; ring]
          have he2 : Real.exp (-2 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
          rw [div_div, ← pow_succ]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hmul := mul_le_mul_of_nonneg_right he2
            (mul_nonneg (Real.exp_pos (-Lip * 4)).le (Real.exp_pos ((L : ℝ) * sliceRateNo000 a₀ r₀)).le)
          linarith
      _ ≤ _ := (div_le_div_of_nonneg_right hs (by positivity)).trans hran_r
  have hpart1 : c / ((L + 1 : ℝ) ^ 5) ≤
      ((no000BoundaryFinset L K).card : ℝ) / ((no000BallotFinset L K).card : ℝ) := by
    calc c / ((L + 1 : ℝ) ^ 5)
        = (Real.exp (-Lip * 4 - 2) * Real.exp ((L : ℝ) * sliceRateNo000 a₀ r₀) / ((L + 1 : ℝ) ^ 3)) /
            ((L + 1 : ℝ) ^ 2 * C_up * Real.exp ((L : ℝ) * sliceRateNo000 a₀ r₀)) := by
          dsimp only [c]; field_simp
      _ ≤ _ := div_le_div₀ (by positivity) hbd_lo hcard_pos_r hup_tot
  refine ⟨hpart1, fun hpruned => ?_⟩
  set S := (prunedBoundaryFinset L).filter (fun w => countZeroZeroZero L w = 0 ∧ countZeroZero L w ≤ K)
  set L' := L - 1
  set m' := ballotMinM L - 1
  have hL'_pos : (0 : ℝ) < (L' : ℝ) := by exact_mod_cast (by omega : 0 < L')
  have hL'_r : (L' : ℝ) = (L : ℝ) - 1 := by dsimp only [L']; rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
  have hL_ge2r : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 2 ≤ L)
  have hbm_pos : 1 ≤ ballotMinM L := by
    have : (1 : ℝ) ≤ (ballotMinM L : ℝ) := by nlinarith only [hbm_ap.1, ha₀_half, hL_ge2r]
    exact_mod_cast this
  have hm'_r : (m' : ℝ) = (ballotMinM L : ℝ) - 1 := by dsimp only [m']; rw [Nat.cast_sub hbm_pos, Nat.cast_one]
  have h16d_L' : 16 / (L' : ℝ) ≤ δ := by
    have h32 := (div_le_iff₀ hL_pos).mp h32d_L
    have hL2 : (L : ℝ) / 2 ≤ (L' : ℝ) := by linarith only [hL'_r, hL_ge2r]
    rw [div_le_iff₀ hL'_pos]; nlinarith only [h32, hL2, hδ_pos]
  have hm'_err : |(m' : ℝ) / (L' : ℝ) - a₀| ≤ 2 / (L' : ℝ) := by
    rw [hm'_r, abs_le]; constructor
    · rw [show -(2 / (L' : ℝ)) = (-2) / (L' : ℝ) by ring, div_le_iff₀' hL'_pos, mul_sub,
        mul_div_cancel₀ _ hL'_pos.ne', hL'_r, sub_mul, one_mul, mul_comm (L : ℝ) a₀]
      dsimp only [a₀] at *; linarith only [hbm_ap.1, ha₀_0]
    · rw [sub_le_iff_le_add, div_le_iff₀ hL'_pos, add_mul, div_mul_cancel₀ _ hL'_pos.ne',
        hL'_r, mul_sub, mul_one]
      dsimp only [a₀] at *; linarith only [hbm_ap.2, ha₀_1]
  have hK0_err' : |(K0 : ℝ) / (L' : ℝ) - r₀| ≤ 2 / (L' : ℝ) := by
    have hK0_lo : r₀ * (L : ℝ) - 1 < (K0 : ℝ) := by linarith [Nat.lt_floor_add_one (r₀ * (L : ℝ))]
    have hK0_hi : (K0 : ℝ) ≤ r₀ * (L : ℝ) := Nat.floor_le (by positivity)
    have hr0_lt1 : r₀ < 1 := by linarith only [hr₀_le_pk.trans_lt rhoPeakNo000_spec.2.1]
    rw [abs_le]; constructor
    · rw [show -(2 / (L' : ℝ)) = (-2) / (L' : ℝ) by ring, div_le_iff₀' hL'_pos, mul_sub, mul_div_cancel₀ _ hL'_pos.ne']
      rw [hL'_r]; linarith only [hK0_lo, hr₀_pos]
    · rw [sub_le_iff_le_add, div_le_iff₀ hL'_pos, add_mul, div_mul_cancel₀ _ hL'_pos.ne']
      rw [hL'_r]; linarith only [hK0_hi, hr0_lt1]
  have hs' := no000_slice_lower_from_box (L := L') (m := m') (k := K0)
    (by omega) hL'_pos hδ_pos hδ_le1 hδ_r hδ_a hδ_1 hδ_2 hLip_nn rfl h16d_L' hm'_err hK0_err' hK0_ge1
  have hran' := raney_no000PrunedBoundary_lower_bound (by omega : 2 ≤ L) hK0_le_K hpruned
  have hS_lo : Real.exp (-Lip * 4 - 2) * Real.exp ((L : ℝ) * sliceRateNo000 a₀ r₀) / ((L + 1 : ℝ) ^ 3) ≤ (S.card : ℝ) := by
    have hsr_e : -2 + (L : ℝ) * sliceRateNo000 a₀ r₀ ≤ (L' : ℝ) * sliceRateNo000 a₀ r₀ := by
      rw [hL'_r]; linarith [hsr_bd.2]
    have hden : (L' + 1 : ℝ) ^ 2 ≤ (L + 1 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : L' + 1 ≤ L + 1)) 2
    have hran_r : ((slice2DEnd1 L' m' K0 0).card : ℝ) / (L + 1 : ℝ) ≤ (S.card : ℝ) := by
      rw [div_le_iff₀' (by positivity)]
      exact_mod_cast hran'.trans (Nat.mul_le_mul_right _ (by omega : L' ≤ L + 1))
    calc Real.exp (-Lip * 4 - 2) * Real.exp ((L : ℝ) * sliceRateNo000 a₀ r₀) / ((L + 1 : ℝ) ^ 3)
        = (Real.exp (-Lip * 4) * Real.exp (-2 + (L : ℝ) * sliceRateNo000 a₀ r₀) / ((L + 1 : ℝ) ^ 2)) / (L + 1 : ℝ) := by
          rw [show -Lip * 4 - 2 = -Lip * 4 + -2 by ring, Real.exp_add, Real.exp_add, div_div, ← pow_succ]; ring
      _ ≤ (Real.exp (-Lip * 4) * Real.exp ((L' : ℝ) * sliceRateNo000 a₀ r₀) / ((L' + 1 : ℝ) ^ 2)) / (L + 1 : ℝ) :=
          div_le_div_of_nonneg_right
            (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsr_e) (by positivity))
              (by positivity) hden) (by positivity)
      _ ≤ _ := (div_le_div_of_nonneg_right hs' (by positivity)).trans hran_r
  have ⟨_, hmod, _, _⟩ := pruned_boundary_slice_mod3_mod9_rigidity_and_spike_identity (by omega : 2 ≤ L) hpruned
  have hrot : ∀ w ∈ S, (1 : ℝ) / 2 ≤ (eReal (-1 / 18) * eReal ((z3Output L w : ℝ) / 9)).re := by
    intro w hw
    have h9 := (hmod w (Finset.mem_filter.mp hw).1).2 (by omega)
    rw [← eReal_add]
    have hcos : ∀ x : ℝ, (eReal x).re = Real.cos (2 * Real.pi * x) := fun x => by
      unfold eReal
      rw [show (2 * Real.pi * Complex.I * (x : ℂ) : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    rcases h9 with h2 | h8
    · set q := z3Output L w / 9
      rw [show (-1 : ℝ) / 18 + (z3Output L w : ℝ) / 9 = 1 / 6 + ((q : ℤ) : ℝ) by
            rw [show z3Output L w = 9 * q + 2 by omega]; push_cast; ring,
        eReal_add_int, hcos, show 2 * Real.pi * (1 / 6) = Real.pi / 3 by ring, Real.cos_pi_div_three]
    · set q := z3Output L w / 9
      rw [show (-1 : ℝ) / 18 + (z3Output L w : ℝ) / 9 = 5 / 6 + ((q : ℤ) : ℝ) by
            rw [show z3Output L w = 9 * q + 8 by omega]; push_cast; ring,
        eReal_add_int, hcos, show 2 * Real.pi * (5 / 6) = 2 * Real.pi - Real.pi / 3 by ring,
        Real.cos_two_pi_sub, Real.cos_pi_div_three]
  have hnorm_ge : (S.card : ℝ) / 2 ≤ ‖∑ w ∈ S, eReal ((z3Output L w : ℝ) / 9)‖ := by
    calc (S.card : ℝ) / 2 = ∑ _w ∈ S, ((1 : ℝ) / 2) := by simp; ring
      _ ≤ ∑ w ∈ S, (eReal (-1 / 18) * eReal ((z3Output L w : ℝ) / 9)).re := Finset.sum_le_sum hrot
      _ = (eReal (-1 / 18) * ∑ w ∈ S, eReal ((z3Output L w : ℝ) / 9)).re := by rw [Finset.mul_sum, Complex.re_sum]
      _ ≤ ‖eReal (-1 / 18) * ∑ w ∈ S, eReal ((z3Output L w : ℝ) / 9)‖ := Complex.re_le_norm _
      _ = ‖∑ w ∈ S, eReal ((z3Output L w : ℝ) / 9)‖ := by rw [norm_mul, norm_eReal, one_mul]
  rw [norm_div, Complex.norm_natCast]
  calc c / (2 * ((L + 1 : ℝ) ^ 5))
      = (Real.exp (-Lip * 4 - 2) * Real.exp ((L : ℝ) * sliceRateNo000 a₀ r₀) / ((L + 1 : ℝ) ^ 3) / 2) /
          ((L + 1 : ℝ) ^ 2 * C_up * Real.exp ((L : ℝ) * sliceRateNo000 a₀ r₀)) := by
        dsimp only [c]; field_simp
    _ ≤ (S.card : ℝ) / 2 / ((no000BallotFinset L K).card : ℝ) :=
        div_le_div₀ (by positivity) (by linarith [hS_lo]) hcard_pos_r hup_tot
    _ ≤ _ := div_le_div_of_nonneg_right hnorm_ge (by positivity)

/-- **Concrete witness strictly past `#620`:** at `(ρ₂, ρ₃) = (11 / 100, 9 / 100)`,
`rhoCritK00 < 11 / 100`, yet `gammaStar2D (11 / 100) (9 / 100) > 0`, giving exponential
boundary-band and uniform all-frequency Fourier decay strictly past `#620`. -/
theorem k00k000_clumped_past620_witness :
    rhoCritK00 < (11 / 100 : ℝ) ∧
    0 < gammaStar2D (11 / 100 : ℝ) (9 / 100 : ℝ) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, 2 ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L →
        0 < (k00k000WedgeBallotFinset L ⌊(11 / 100 : ℝ) * (L : ℝ)⌋₊ ⌈(9 / 100 : ℝ) * (L : ℝ)⌉₊).card ∧
        ((((k00k000WedgeBallotFinset L ⌊(11 / 100 : ℝ) * (L : ℝ)⌋₊ ⌈(9 / 100 : ℝ) * (L : ℝ)⌉₊).filter
            (fun w => finOnes L w ≤ ballotMinM L + ⌊ε * (L : ℝ)⌋₊)).card : ℝ) /
          ((k00k000WedgeBallotFinset L ⌊(11 / 100 : ℝ) * (L : ℝ)⌋₊ ⌈(9 / 100 : ℝ) * (L : ℝ)⌉₊).card : ℝ) ≤
            C * (1 - η) ^ L) ∧
        (∀ r : ZMod (2 ^ L),
          ‖(∑ w ∈ k00k000WedgeBoundaryFinset L ⌊(11 / 100 : ℝ) * (L : ℝ)⌋₊ ⌈(9 / 100 : ℝ) * (L : ℝ)⌉₊,
              addCharB L (r * zPreimage L w)) /
            ((k00k000WedgeBallotFinset L ⌊(11 / 100 : ℝ) * (L : ℝ)⌋₊ ⌈(9 / 100 : ℝ) * (L : ℝ)⌉₊).card : ℂ)‖ ≤
              C * (1 - η) ^ L) := by
  have ⟨hlo, hhi⟩ := alphaBallot_bracket
  have hgt620 : rhoCritK00 < (11 / 100 : ℝ) := lt_trans rhoCritK00_decimal_bracket.2 (by norm_num)
  have hg_pos : 0 < gammaStar2D (11 / 100 : ℝ) (9 / 100 : ℝ) := by unfold gammaStar2D; nlinarith
  have hge_1d : (11 / 100 : ℝ) ^ 2 / (1 - alphaBallot) ≤ (9 / 100 : ℝ) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  exact ⟨hgt620, hg_pos, k00k000_clumped_wedge_subcritical_exp_decay
    (by norm_num) (by norm_num) (by nlinarith) (by linarith) hge_1d hg_pos⟩

/-- **Principal `#621` Bundle (`0` Axioms, `Side A` / `Side B`):**
Exact 2D `(k_00, k_000)` phase-transition frontier `Γ*(ρ₂, ρ₃) = 0` on actual unweighted `C_L`,
upgrading `#620` with the clumped wedge strictly past `ρ*`, paired with an explicit non-closure
declaration (`collatz_conjecture_closed = false`). -/
theorem sharp_2d_k00_k000_phase_transition_subcritical_and_converse :
    (∀ L m k₂ k₃ : ℕ, 1 ≤ L → m < L →
      (k00k000Slice L m k₂ k₃).card =
        if k₂ = 0 then (if k₃ = 0 then Nat.choose (m + 1) (L - m) else 0)
        else Nat.choose (m + 1) (L - m - k₂) * Nat.choose (L - m - k₂) (k₂ - k₃) * Nat.choose (k₂ - 1) k₃) ∧
    (∀ L m k₂ : ℕ, 1 ≤ L → m < L →
      (k00k000Slice L m k₂ 0).card = Nat.choose (m + 1) (L - m - k₂) * Nat.choose (L - m - k₂) k₂) ∧
    ((87700 / 1000000 : ℝ) < rhoCritNo000 ∧ rhoCritNo000 < (87701 / 1000000 : ℝ)) ∧
    ((128076 / 1000000 : ℝ) < rhoCritClumpMax ∧ rhoCritClumpMax < (128077 / 1000000 : ℝ) ∧
      (133 / 100 : ℝ) * rhoCritK00 < rhoCritClumpMax ∧
      gammaStar2D rhoCritClumpMax rhoCritClumpMax = 0) ∧
    (∀ r₂ r₃ : ℝ, 0 < gammaStar2D r₂ r₃ ↔ rho3CritCurve r₂ < r₃) ∧
    (∀ r₂ : ℝ, 0 ≤ r₂ → (0 < gammaStar2D r₂ 0 ↔ r₂ < rhoCritNo000)) ∧
    (∀ α : ℝ, 0 ≤ α → α < rhoCritNo000 →
      ∃ ε : ℝ, 0 < ε ∧ ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L →
        ((((no000BallotFinset L ⌊α * (L : ℝ)⌋₊).filter
            (fun w => finOnes L w ≤ ballotMinM L + ⌊ε * (L : ℝ)⌋₊)).card : ℝ) /
          ((no000BallotFinset L ⌊α * (L : ℝ)⌋₊).card : ℝ) ≤ C * (1 - η) ^ L) ∧
        (∀ r : ZMod (2 ^ L),
          ‖(∑ w ∈ no000BoundaryFinset L ⌊α * (L : ℝ)⌋₊, addCharB L (r * zPreimage L w)) /
            ((no000BallotFinset L ⌊α * (L : ℝ)⌋₊).card : ℂ)‖ ≤ C * (1 - η) ^ L)) ∧
    (∀ α : ℝ, rhoCritNo000 ≤ α → α ≤ 1 →
      ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        (c / ((L + 1 : ℝ) ^ 5) ≤
          ((no000BoundaryFinset L ⌊α * (L : ℝ)⌋₊).card : ℝ) /
            ((no000BallotFinset L ⌊α * (L : ℝ)⌋₊).card : ℝ)) ∧
        (isFreeDepth (L - 1) = false →
          c / (2 * ((L + 1 : ℝ) ^ 5)) ≤
            ‖(∑ w ∈ (prunedBoundaryFinset L).filter
                  (fun w => countZeroZeroZero L w = 0 ∧ countZeroZero L w ≤ ⌊α * (L : ℝ)⌋₊),
                eReal ((z3Output L w : ℝ) / 9)) /
              ((no000BallotFinset L ⌊α * (L : ℝ)⌋₊).card : ℂ)‖)) ∧
    (rhoCritK00 < (11 / 100 : ℝ) ∧ 0 < gammaStar2D (11 / 100 : ℝ) (9 / 100 : ℝ) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, 2 ≤ L₀ ∧
        ∀ L : ℕ, L₀ ≤ L →
          0 < (k00k000WedgeBallotFinset L ⌊(11 / 100 : ℝ) * (L : ℝ)⌋₊ ⌈(9 / 100 : ℝ) * (L : ℝ)⌉₊).card ∧
          ((((k00k000WedgeBallotFinset L ⌊(11 / 100 : ℝ) * (L : ℝ)⌋₊ ⌈(9 / 100 : ℝ) * (L : ℝ)⌉₊).filter
              (fun w => finOnes L w ≤ ballotMinM L + ⌊ε * (L : ℝ)⌋₊)).card : ℝ) /
            ((k00k000WedgeBallotFinset L ⌊(11 / 100 : ℝ) * (L : ℝ)⌋₊ ⌈(9 / 100 : ℝ) * (L : ℝ)⌉₊).card : ℝ) ≤
              C * (1 - η) ^ L) ∧
          (∀ r : ZMod (2 ^ L),
            ‖(∑ w ∈ k00k000WedgeBoundaryFinset L ⌊(11 / 100 : ℝ) * (L : ℝ)⌋₊ ⌈(9 / 100 : ℝ) * (L : ℝ)⌉₊,
                addCharB L (r * zPreimage L w)) /
              ((k00k000WedgeBallotFinset L ⌊(11 / 100 : ℝ) * (L : ℝ)⌋₊ ⌈(9 / 100 : ℝ) * (L : ℝ)⌉₊).card : ℂ)‖ ≤
                C * (1 - η) ^ L)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun _ _ _ _ hL hm => exact_k00k000_slice_card hL hm,
    fun _ _ _ hL hm => exact_no000_slice_card hL hm,
    rhoCritNo000_decimal_bracket,
    rhoCritClumpMax_decimal_bracket,
    gammaStar2D_pos_iff_rho3CritCurve,
    fun _ hr => gammaStar2D_no000_pos_iff hr,
    no000_subcritical_sharp_band_and_fourier_exp_decay,
    no000_supercritical_boundary_density_and_pruned_spike_converse,
    k00k000_clumped_past620_witness,
    ⟨false, rfl⟩⟩

end

end CollatzAnalytic.Sharp2DK00K000PhaseTransitionCore

/- APAF Bioinformatics | Sharp2DK00K000PhaseTransitionCore.lean | Approved | 2026-12-23 -/
