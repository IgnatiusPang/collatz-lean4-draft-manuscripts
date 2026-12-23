/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SharpK00PhaseTransitionBase

/-!
# Subcritical Sharp `k_00` Linear-Band & Fourier Exponential Decay (`#620` Base 2)

Proves Theorem 1 of `#620`: for every `α ∈ [0, rhoCritK00)`, both the linear boundary band
(`finOnes L w ≤ ballotMinM L + ⌊ε L⌋₊`) density and uniform all-frequency boundary-slice
Fourier contribution inside `k00BallotFinset L ⌊α L⌋₊` decay exponentially.

Honest scope: subcritical half of `#620`; does **not** close the Collatz conjecture.
-/

namespace CollatzAnalytic.SharpK00SubcriticalDecayBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.SturmianFreeDepthDiamondSupermartingaleBase
open CollatzAnalytic.BoundedZeroZeroStarsAndBarsBase
open CollatzAnalytic.BoundedAndLinearZeroZeroDecayCore
open CollatzAnalytic.K00CyclicShiftAndBinomLowerBase
open CollatzAnalytic.SharpK00PhaseTransitionBase


lemma hasDerivAt_mul_log_lin (a b x : ℝ) (hpos : a * x + b ≠ 0) :
    HasDerivAt (fun t : ℝ => (a * t + b) * Real.log (a * t + b))
      (a * (Real.log (a * x + b) + 1)) x := by
  have hid : HasDerivAt (fun t : ℝ => a * t + b) a x := by
    have h := ((hasDerivAt_id x).const_mul a).add_const b
    rwa [mul_one] at h
  refine (hid.mul (hid.log hpos)).congr_deriv ?_
  field_simp [hpos]

private lemma exists_interior_m_gt_alphaBallot {α : ℝ} (hαp : 0 < α) (hαlt : α < rhoCritK00) :
    ∃ m₁ : ℝ, alphaBallot < m₁ ∧ m₁ < 1 - α ∧ sliceRate alphaBallot α < sliceRate m₁ α := by
  set a₀ := alphaBallot
  have ha₀_0 : 0 < a₀ := alphaBallot_pos
  have ha₀_1 : a₀ < 1 := alphaBallot_lt_one
  have hα_lt_sq : α < (1 - a₀) ^ 2 := hαlt.trans rhoCritK00_lt_sq_one_sub
  have ha_pos : 0 < 1 - a₀ - α := by nlinarith [alphaBallot_gt_half]
  have hb_pos : 0 < 2 * a₀ - 1 + α := by linarith [alphaBallot_gt_half]
  set x₀ := (1 - a₀ - α) / (2 * a₀ - 1 + α)
  set y₀ := α / (1 - a₀ - α)
  have hdm_gt1 : 1 < x₀ * (1 + x₀) / (1 + y₀) := by
    rw [saddle_dm_factor_eq ha₀_1 ha_pos hb_pos, one_lt_div (by positivity)]
    exact (rho_lt_rhoCritK00_iff hαp.le (by linarith)).mp hαlt
  have hdm_log : 0 < Real.log (x₀ * (1 + x₀) / (1 + y₀)) := Real.log_pos hdm_gt1
  have hderiv_at : HasDerivAt (fun m : ℝ => sliceRate m α)
      (Real.log (x₀ * (1 + x₀) / (1 + y₀))) a₀ := by
    have h1 : HasDerivAt (fun m : ℝ => m * Real.log m) (Real.log a₀ + 1) a₀ :=
      Real.hasDerivAt_mul_log ha₀_0.ne'
    have h2 : HasDerivAt (fun m : ℝ => (1 - m) * Real.log (1 - m))
        (-(Real.log (1 - a₀) + 1)) a₀ := by
      have hc := hasDerivAt_mul_log_lin (-1) 1 a₀ (by linarith)
      exact (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by ring_nf)).congr_deriv
        (by ring_nf)
    have h3 : HasDerivAt (fun m : ℝ => 2 * ((1 - m - α) * Real.log (1 - m - α)))
        (-2 * (Real.log (1 - a₀ - α) + 1)) a₀ := by
      have hc := (hasDerivAt_mul_log_lin (-1) (1 - α) a₀ (by linarith)).const_mul 2
      exact (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by ring_nf)).congr_deriv
        (by ring_nf)
    have h4 : HasDerivAt (fun m : ℝ => (2 * m - 1 + α) * Real.log (2 * m - 1 + α))
        (2 * (Real.log (2 * a₀ - 1 + α) + 1)) a₀ := by
      have hc := hasDerivAt_mul_log_lin 2 (α - 1) a₀ (by linarith)
      exact (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by ring_nf)).congr_deriv
        (by ring_nf)
    have h5 : HasDerivAt (fun _ : ℝ => α * Real.log α) 0 a₀ := hasDerivAt_const a₀ _
    have hsum := (((h1.add h2).sub h3).sub h4).sub h5
    have hval : (Real.log a₀ + 1) + -(Real.log (1 - a₀) + 1) -
        (-2 * (Real.log (1 - a₀ - α) + 1)) - 2 * (Real.log (2 * a₀ - 1 + α) + 1) - 0 =
        Real.log (x₀ * (1 + x₀) / (1 + y₀)) := by
      rw [saddle_dm_factor_eq ha₀_1 ha_pos hb_pos,
        Real.log_div (by positivity) (by positivity),
        Real.log_mul ha₀_0.ne' (by positivity),
        Real.log_mul (by linarith : 1 - a₀ ≠ 0) (by positivity),
        Real.log_pow, Real.log_pow]
      push_cast; ring
    have hfun : (fun m : ℝ => sliceRate m α) =
        fun m => m * Real.log m + (1 - m) * Real.log (1 - m) -
          2 * ((1 - m - α) * Real.log (1 - m - α)) -
          (2 * m - 1 + α) * Real.log (2 * m - 1 + α) - α * Real.log α := by
      ext m; unfold sliceRate; ring
    rw [hfun]
    exact hsum.congr_deriv hval
  have ht : Filter.Tendsto (fun s : ℝ => (sliceRate (a₀ + s) α - sliceRate a₀ α) / s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (x₀ * (1 + x₀) / (1 + y₀)))) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using hderiv_at.tendsto_slope_zero_right
  have hev := ht.eventually (lt_mem_nhds hdm_log)
  have hsm : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < s ∧ s < 1 - a₀ - α := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ha_pos)] with s hs1 hs2
    exact ⟨hs1, hs2⟩
  obtain ⟨s, hspos, hs1, hs2⟩ := (hev.and hsm).exists
  have hinc : 0 < sliceRate (a₀ + s) α - sliceRate a₀ α :=
    (div_pos_iff_of_pos_right hs1).mp hspos
  exact ⟨a₀ + s, lt_add_of_pos_right a₀ hs1, by linarith, sub_pos.mp hinc⟩

lemma abs_floor_div_sub_le (x : ℝ) {L : ℕ} (hx : 0 ≤ x) (hL : 0 < L) :
    |(⌊x * (L : ℝ)⌋₊ : ℝ) / (L : ℝ) - x| ≤ 1 / (L : ℝ) := by
  have hLp : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hlo : x * (L : ℝ) - 1 < (⌊x * (L : ℝ)⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (x * (L : ℝ))]
  have hhi : (⌊x * (L : ℝ)⌋₊ : ℝ) ≤ x * (L : ℝ) := Nat.floor_le (mul_nonneg hx hLp.le)
  rw [abs_le]; constructor
  · rw [show -(1 / (L : ℝ)) = (-1) / (L : ℝ) by ring, div_le_iff₀' hLp, mul_sub,
      mul_div_cancel₀ _ hLp.ne']
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hLp, add_mul, div_mul_cancel₀ _ hLp.ne']
    linarith

private lemma abs_floor_pred_div_sub_le (x : ℝ) {L : ℕ} (hx : 0 ≤ x) (hL : 0 < L)
    (hK1 : 1 ≤ ⌊x * (L : ℝ)⌋₊) :
    |((⌊x * (L : ℝ)⌋₊ - 1 : ℕ) : ℝ) / (L : ℝ) - x| ≤ 2 / (L : ℝ) := by
  have hLp : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hlo : x * (L : ℝ) - 1 < (⌊x * (L : ℝ)⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (x * (L : ℝ))]
  have hhi : (⌊x * (L : ℝ)⌋₊ : ℝ) ≤ x * (L : ℝ) := Nat.floor_le (mul_nonneg hx hLp.le)
  have hsub : ((⌊x * (L : ℝ)⌋₊ - 1 : ℕ) : ℝ) = (⌊x * (L : ℝ)⌋₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hK1, Nat.cast_one]
  rw [hsub, abs_le]; constructor
  · rw [show -(2 / (L : ℝ)) = (-2) / (L : ℝ) by ring, div_le_iff₀' hLp, mul_sub,
      mul_div_cancel₀ _ hLp.ne']
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hLp, add_mul, div_mul_cancel₀ _ hLp.ne']
    linarith

private lemma subcritical_nat_bounds {L : ℕ} {m₁ α δ : ℝ}
    (hm₁_p : 0 < m₁) (hαp : 0 < α) (hδ_pos : 0 < δ)
    (hδ_a : δ ≤ α / 2) (_hδ_m : δ ≤ m₁ / 2)
    (hδ_1 : δ ≤ (1 - m₁ - α) / 2) (hδ_2 : δ ≤ (2 * m₁ - 1 + α) / 2)
    (h4d_L : 4 / (L : ℝ) ≤ δ) (hL_pos : (0 : ℝ) < (L : ℝ))
    (hK_ge2 : 2 ≤ ⌊α * (L : ℝ)⌋₊) :
    let mL := ⌊m₁ * (L : ℝ)⌋₊
    let kL := ⌊α * (L : ℝ)⌋₊ - 1
    mL < L ∧ 1 ≤ L - mL - kL ∧ 1 ≤ 2 * mL + kL - L ∧ L - mL - kL < mL := by
  intro mL kL
  have hL_4d : 4 ≤ δ * (L : ℝ) := (div_le_iff₀ hL_pos).mp h4d_L
  have hK_lo : α * (L : ℝ) - 1 < (⌊α * (L : ℝ)⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (α * (L : ℝ))]
  have hK_hi : (⌊α * (L : ℝ)⌋₊ : ℝ) ≤ α * (L : ℝ) := Nat.floor_le (mul_nonneg hαp.le hL_pos.le)
  have hkL_r : (kL : ℝ) = (⌊α * (L : ℝ)⌋₊ : ℝ) - 1 := by
    dsimp only [kL]; rw [Nat.cast_sub (by omega : 1 ≤ ⌊α * (L : ℝ)⌋₊), Nat.cast_one]
  have hmL_lo : m₁ * (L : ℝ) - 1 < (mL : ℝ) := by linarith [Nat.lt_floor_add_one (m₁ * (L : ℝ))]
  have hmL_hi : (mL : ℝ) ≤ m₁ * (L : ℝ) := Nat.floor_le (mul_nonneg hm₁_p.le hL_pos.le)
  have hmL_lt_L : mL < L := by
    have hr : (mL : ℝ) < (L : ℝ) := by nlinarith
    exact_mod_cast hr
  have hk_le : kL ≤ L - mL := by
    have hr : (kL : ℝ) ≤ ((L - mL : ℕ) : ℝ) := by rw [Nat.cast_sub hmL_lt_L.le]; nlinarith
    exact_mod_cast hr
  have hLmK_ge1 : 1 ≤ L - mL - kL := by
    have hr : (1 : ℝ) ≤ ((L - mL - kL : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk_le, Nat.cast_sub hmL_lt_L.le]; nlinarith
    exact_mod_cast hr
  have hle_L : L ≤ 2 * mL + kL := by
    have hr : (L : ℝ) ≤ 2 * (mL : ℝ) + (kL : ℝ) := by nlinarith
    exact_mod_cast hr
  have hbN_ge1 : 1 ≤ 2 * mL + kL - L := by
    have hr : (1 : ℝ) ≤ ((2 * mL + kL - L : ℕ) : ℝ) := by
      rw [Nat.cast_sub hle_L]; push_cast; nlinarith
    exact_mod_cast hr
  have hsum_lt : L - mL - kL < mL := by
    have hr : ((L - mL - kL : ℕ) : ℝ) < (mL : ℝ) := by
      rw [Nat.cast_sub hk_le, Nat.cast_sub hmL_lt_L.le]; nlinarith
    exact_mod_cast hr
  exact ⟨hmL_lt_L, hLmK_ge1, hbN_ge1, hsum_lt⟩

private lemma subcritical_band_slice_upper {L m k : ℕ} {a₀ α x₀ y₀ ε gap C_up : ℝ}
    (hL_pos : (0 : ℝ) < (L : ℝ)) (hL1 : 1 ≤ L) (hαp : 0 < α) (ha₀_0 : 0 < a₀) (ha₀_1 : a₀ < 1)
    (ha₀_eq : a₀ = alphaBallot)
    (ha_pos : 0 < 1 - a₀ - α) (hb_pos : 0 < 2 * a₀ - 1 + α)
    (hx₀ : x₀ = (1 - a₀ - α) / (2 * a₀ - 1 + α))
    (hy₀ : y₀ = α / (1 - a₀ - α))
    (hdm_log : 0 < Real.log (x₀ * (1 + x₀) / (1 + y₀)))
    (hdr_log : 0 < Real.log (x₀ / y₀))
    (hε_le_gap : ε * Real.log (x₀ * (1 + x₀) / (1 + y₀)) ≤ gap / 4)
    (hsr_nn : 0 ≤ sliceRate a₀ α) (hgap : 0 < gap)
    (hC_up : C_up = max ((1 + x₀) / (1 + y₀) * (x₀ * (1 + x₀) / (1 + y₀))) 1)
    (hm' : m ≤ ballotMinM L + ⌊ε * (L : ℝ)⌋₊) (hk' : k ≤ ⌊α * (L : ℝ)⌋₊) (hε_nn : 0 ≤ ε) :
    ((k00Slice L m k).card : ℝ) ≤ C_up * Real.exp ((L : ℝ) * (sliceRate a₀ α + gap / 4)) := by
  have hx₀_p : 0 < x₀ := by rw [hx₀]; exact div_pos ha_pos hb_pos
  have hy₀_p : 0 < y₀ := by rw [hy₀]; exact div_pos hαp ha_pos
  have hsd : gfVal a₀ α x₀ y₀ = sliceRate a₀ α := by
    rw [hx₀, hy₀]; exact sliceRate_eq_saddle_gf ha₀_0 ha₀_1 hαp ha_pos hb_pos
  by_cases hmlt : m < L
  · by_cases hkle : k ≤ L - m - 1
    · refine (k00Slice_card_le_exp_gfVal hL1 hmlt hkle hx₀_p hy₀_p).trans ?_
      have hgf := gfVal_affine_diff ((m : ℝ) / (L : ℝ)) ((k : ℝ) / (L : ℝ)) a₀ α x₀ y₀ hx₀_p hy₀_p
      have hm_ub : (m : ℝ) / (L : ℝ) - a₀ ≤ ε + 1 / (L : ℝ) := by
        have hbm : (ballotMinM L : ℝ) ≤ a₀ * (L : ℝ) + 1 := by
          rw [ha₀_eq]; exact (ballotMinM_real_approx hL1).2
        have hfl : (⌊ε * (L : ℝ)⌋₊ : ℝ) ≤ ε * (L : ℝ) := Nat.floor_le (mul_nonneg hε_nn hL_pos.le)
        have hm_r : (m : ℝ) ≤ (ballotMinM L : ℝ) + (⌊ε * (L : ℝ)⌋₊ : ℝ) := by exact_mod_cast hm'
        rw [sub_le_iff_le_add, div_le_iff₀ hL_pos, add_mul, add_mul, one_div_mul_cancel hL_pos.ne']
        linarith
      have hr_ub : (k : ℝ) / (L : ℝ) - α ≤ 0 := by
        have hK_hi : (⌊α * (L : ℝ)⌋₊ : ℝ) ≤ α * (L : ℝ) := Nat.floor_le (mul_nonneg hαp.le hL_pos.le)
        have : (k : ℝ) / (L : ℝ) ≤ α := (div_le_iff₀ hL_pos).mpr ((Nat.cast_le.mpr hk').trans hK_hi)
        linarith
      have hmul_ub : (L : ℝ) * gfVal ((m : ℝ) / (L : ℝ)) ((k : ℝ) / (L : ℝ)) x₀ y₀ ≤
          Real.log (x₀ * (1 + x₀) / (1 + y₀)) + (L : ℝ) * (sliceRate a₀ α + gap / 4) := by
        rw [hgf, hsd]
        have h1' := mul_le_mul_of_nonneg_right hm_ub hdm_log.le
        have h2' := mul_nonpos_of_nonpos_of_nonneg hr_ub hdr_log.le
        have h3' := mul_le_mul_of_nonneg_left (by linarith :
          sliceRate a₀ α + ((m : ℝ) / (L : ℝ) - a₀) * Real.log (x₀ * (1 + x₀) / (1 + y₀)) +
            ((k : ℝ) / (L : ℝ) - α) * Real.log (x₀ / y₀) ≤
          sliceRate a₀ α + (ε + 1 / (L : ℝ)) * Real.log (x₀ * (1 + x₀) / (1 + y₀))) hL_pos.le
        have h4' : (L : ℝ) * ((ε + 1 / (L : ℝ)) * Real.log (x₀ * (1 + x₀) / (1 + y₀))) =
            Real.log (x₀ * (1 + x₀) / (1 + y₀)) + (L : ℝ) * (ε * Real.log (x₀ * (1 + x₀) / (1 + y₀))) := by
          field_simp [hL_pos.ne']; ring
        have h5' := mul_le_mul_of_nonneg_left hε_le_gap hL_pos.le
        linarith
      calc ((1 + x₀) / (1 + y₀)) * Real.exp ((L : ℝ) * gfVal ((m : ℝ) / (L : ℝ)) ((k : ℝ) / (L : ℝ)) x₀ y₀)
          ≤ ((1 + x₀) / (1 + y₀)) * Real.exp (Real.log (x₀ * (1 + x₀) / (1 + y₀)) +
              (L : ℝ) * (sliceRate a₀ α + gap / 4)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul_ub) (by positivity)
        _ = ((1 + x₀) / (1 + y₀) * (x₀ * (1 + x₀) / (1 + y₀))) *
              Real.exp ((L : ℝ) * (sliceRate a₀ α + gap / 4)) := by
            rw [Real.exp_add, Real.exp_log (by positivity)]; ring
        _ ≤ C_up * Real.exp ((L : ℝ) * (sliceRate a₀ α + gap / 4)) := by
            rw [hC_up]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · rw [exact_k00_slice_card_eq_choose_mul L m k hmlt,
        Nat.choose_eq_zero_of_lt (by omega : L - m - 1 < k)]; simp; rw [hC_up]; positivity
  · have hc1 : ((k00Slice L m k).card : ℝ) ≤ 1 := by exact_mod_cast card_k00Slice_le_one_of_ge (by omega)
    have h1e : 1 ≤ Real.exp ((L : ℝ) * (sliceRate a₀ α + gap / 4)) :=
      Real.one_le_exp_iff.mpr (by positivity)
    have h1c : 1 ≤ C_up := by rw [hC_up]; exact le_max_right _ _
    exact hc1.trans (by nlinarith)

private lemma subcritical_band_card_upper {L : ℕ} {a₀ α x₀ y₀ ε gap C_up : ℝ}
    (hL_pos : (0 : ℝ) < (L : ℝ)) (hL1 : 1 ≤ L) (hαp : 0 < α) (ha₀_0 : 0 < a₀) (ha₀_1 : a₀ < 1)
    (ha₀_eq : a₀ = alphaBallot)
    (ha_pos : 0 < 1 - a₀ - α) (hb_pos : 0 < 2 * a₀ - 1 + α)
    (hx₀ : x₀ = (1 - a₀ - α) / (2 * a₀ - 1 + α))
    (hy₀ : y₀ = α / (1 - a₀ - α))
    (hdm_log : 0 < Real.log (x₀ * (1 + x₀) / (1 + y₀)))
    (hdr_log : 0 < Real.log (x₀ / y₀))
    (hε_pos : 0 < ε) (hε_lt_1ma : ε ≤ (1 - a₀ - α) / 2)
    (hε_le_gap : ε * Real.log (x₀ * (1 + x₀) / (1 + y₀)) ≤ gap / 4)
    (hsr_nn : 0 ≤ sliceRate a₀ α) (hgap : 0 < gap)
    (hC_up : C_up = max ((1 + x₀) / (1 + y₀) * (x₀ * (1 + x₀) / (1 + y₀))) 1)
    (h1_4 : 4 ≤ (1 - a₀ - α) * (L : ℝ)) :
    let K := ⌊α * (L : ℝ)⌋₊
    let M := ballotMinM L + ⌊ε * (L : ℝ)⌋₊
    let band := (k00BallotFinset L K).filter (fun w => finOnes L w ≤ M)
    (band.card : ℝ) ≤ ((L + 1 : ℝ) ^ 2) * C_up * Real.exp ((L : ℝ) * (sliceRate a₀ α + gap / 4)) := by
  intro K M band
  have hsub : band ⊆ (Finset.range (M + 1)).biUnion
      (fun m => (Finset.range (K + 1)).biUnion (fun k => k00Slice L m k)) := by
    intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwb, hwm⟩
    exact Finset.mem_biUnion.mpr ⟨finOnes L w, Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨countZeroZero L w,
        Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hwb).2; omega),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩⟩
  have hcard_le : (band.card : ℝ) ≤
      ∑ m ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (K + 1), ((k00Slice L m k).card : ℝ) := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le (s := Finset.range (M + 1))
      (t := fun m => (Finset.range (K + 1)).biUnion (fun k => k00Slice L m k))
    have h3 : ∑ m ∈ Finset.range (M + 1),
          ((Finset.range (K + 1)).biUnion (fun k => k00Slice L m k)).card ≤
        ∑ m ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (K + 1), (k00Slice L m k).card :=
      Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
    exact_mod_cast h1.trans (h2.trans h3)
  have hterm : ∀ m ∈ Finset.range (M + 1), ∀ k ∈ Finset.range (K + 1),
      ((k00Slice L m k).card : ℝ) ≤ C_up * Real.exp ((L : ℝ) * (sliceRate a₀ α + gap / 4)) :=
    fun m hm k hk => subcritical_band_slice_upper hL_pos hL1 hαp ha₀_0 ha₀_1 ha₀_eq ha_pos hb_pos
      hx₀ hy₀ hdm_log hdr_log hε_le_gap hsr_nn hgap hC_up
      (Nat.le_of_lt_succ (Finset.mem_range.mp hm))
      (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hε_pos.le
  have hM_le : (M + 1 : ℝ) ≤ (L + 1 : ℝ) := by
    have : M ≤ L := by
      have hbm : (ballotMinM L : ℝ) ≤ a₀ * (L : ℝ) + 1 := by
        rw [ha₀_eq]; exact (ballotMinM_real_approx hL1).2
      have hfl : (⌊ε * (L : ℝ)⌋₊ : ℝ) ≤ ε * (L : ℝ) := Nat.floor_le (mul_nonneg hε_pos.le hL_pos.le)
      have hM_r : (M : ℝ) = (ballotMinM L : ℝ) + (⌊ε * (L : ℝ)⌋₊ : ℝ) := by exact_mod_cast rfl
      have hr : (M : ℝ) ≤ (L : ℝ) := by nlinarith
      exact_mod_cast hr
    exact_mod_cast (by omega : M + 1 ≤ L + 1)
  have hK_le : (K + 1 : ℝ) ≤ (L + 1 : ℝ) := by
    have hK_hi : (K : ℝ) ≤ α * (L : ℝ) := Nat.floor_le (mul_nonneg hαp.le hL_pos.le)
    have : K ≤ L := by
      have : (K : ℝ) ≤ (L : ℝ) := by nlinarith
      exact_mod_cast this
    exact_mod_cast (by omega : K + 1 ≤ L + 1)
  have hC_nn : 0 ≤ C_up := by rw [hC_up]; positivity
  calc (band.card : ℝ)
      ≤ ∑ _m ∈ Finset.range (M + 1), ∑ _k ∈ Finset.range (K + 1),
          (C_up * Real.exp ((L : ℝ) * (sliceRate a₀ α + gap / 4))) :=
        hcard_le.trans (Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun k hk => hterm m hm k hk)
    _ = (M + 1 : ℝ) * (K + 1 : ℝ) * (C_up * Real.exp ((L : ℝ) * (sliceRate a₀ α + gap / 4))) := by simp; ring
    _ ≤ (L + 1 : ℝ) * (L + 1 : ℝ) * (C_up * Real.exp ((L : ℝ) * (sliceRate a₀ α + gap / 4))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hM_le hK_le (by positivity) (by positivity))
          (mul_nonneg hC_nn (Real.exp_pos _).le)
    _ = (L + 1 : ℝ) ^ 2 * C_up * Real.exp ((L : ℝ) * (sliceRate a₀ α + gap / 4)) := by ring

private lemma subcritical_fourier_from_band {L K : ℕ} {ε B : ℝ}
    (hband : (((k00BallotFinset L K).filter
        (fun w => finOnes L w ≤ ballotMinM L + ⌊ε * (L : ℝ)⌋₊)).card : ℝ) /
      ((k00BallotFinset L K).card : ℝ) ≤ B) (r : ZMod (2 ^ L)) :
    ‖(∑ w ∈ k00BoundaryFinset L K, addCharB L (r * zPreimage L w)) /
      ((k00BallotFinset L K).card : ℂ)‖ ≤ B := by
  have hsub : k00BoundaryFinset L K ⊆
      (k00BallotFinset L K).filter (fun w => finOnes L w ≤ ballotMinM L + ⌊ε * (L : ℝ)⌋₊) := by
    intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwb, hwm⟩
    exact Finset.mem_filter.mpr ⟨hwb, by omega⟩
  have htri : ‖∑ w ∈ k00BoundaryFinset L K, addCharB L (r * zPreimage L w)‖ ≤
      ((k00BoundaryFinset L K).card : ℝ) := by
    calc _ ≤ ∑ w ∈ k00BoundaryFinset L K, ‖addCharB L (r * zPreimage L w)‖ := norm_sum_le _ _
      _ = ∑ _w ∈ k00BoundaryFinset L K, (1 : ℝ) :=
          Finset.sum_congr rfl fun _ _ => norm_addCharB _ _
      _ = _ := by simp
  rw [norm_div, Complex.norm_natCast]
  exact ((div_le_div_of_nonneg_right htri (Nat.cast_nonneg _)).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
      (Nat.cast_nonneg _))).trans hband

/-- **Theorem 1 (`0` Axioms, `Side A`):** For every `α ∈ [0, rhoCritK00)`, both the linear
boundary band (`finOnes L w ≤ ballotMinM L + ⌊ε L⌋₊`) density and the uniform all-frequency
boundary-slice Fourier contribution inside `k00BallotFinset L ⌊α L⌋₊` decay exponentially. -/
theorem k00_subcritical_sharp_band_and_fourier_exp_decay (α : ℝ)
    (hα0 : 0 ≤ α) (hαlt : α < rhoCritK00) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 2 ≤ L →
      ((((k00BallotFinset L ⌊α * (L : ℝ)⌋₊).filter
          (fun w => finOnes L w ≤ ballotMinM L + ⌊ε * (L : ℝ)⌋₊)).card : ℝ) /
        ((k00BallotFinset L ⌊α * (L : ℝ)⌋₊).card : ℝ) ≤ C * (1 - η) ^ L) ∧
      (∀ r : ZMod (2 ^ L),
        ‖(∑ w ∈ k00BoundaryFinset L ⌊α * (L : ℝ)⌋₊, addCharB L (r * zPreimage L w)) /
          ((k00BallotFinset L ⌊α * (L : ℝ)⌋₊).card : ℂ)‖ ≤ C * (1 - η) ^ L) := by
  by_cases hαz : α = 0
  · subst hαz
    obtain ⟨C₁, hC₁, h1⟩ := k00_bounded_linear_band_exponential_vanishing 0
    obtain ⟨C₂, hC₂, h2⟩ := k00_bounded_boundary_fourier_uniform_exponential_vanishing 0
    refine ⟨1 / 100, by norm_num, 1 / 40, by norm_num, by norm_num, max C₁ C₂, by positivity, fun L hL => ?_⟩
    have hf0 : ⌊(0 : ℝ) * (L : ℝ)⌋₊ = 0 := by simp
    have hε0 : ⌊(1 / 100 : ℝ) * (L : ℝ)⌋₊ = L / 100 := by
      rw [Nat.floor_eq_iff (by positivity)]; constructor
      · have hmul : 100 * (L / 100) ≤ L := by have := Nat.div_mul_le_self L 100; omega
        have : (100 : ℝ) * ((L / 100 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hmul
        linarith
      · have : L < 100 * (L / 100 + 1) := by
          have := Nat.div_add_mod L 100; have := Nat.mod_lt L (by decide : 0 < 100); omega
        have : (L : ℝ) < (100 : ℝ) * (((L / 100 : ℕ) : ℝ) + 1) := by exact_mod_cast this
        linarith
    rw [hf0, hε0, show (1 - (1 / 40 : ℝ)) = 39 / 40 by norm_num]
    exact ⟨(h1 L hL).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      fun r => (h2 L hL r).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  have hαp : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
  set a₀ := alphaBallot
  have ha₀_0 : 0 < a₀ := alphaBallot_pos
  have ha₀_1 : a₀ < 1 := alphaBallot_lt_one
  have hα_lt_sq : α < (1 - a₀) ^ 2 := hαlt.trans rhoCritK00_lt_sq_one_sub
  have ha_pos : 0 < 1 - a₀ - α := by nlinarith [alphaBallot_gt_half]
  have hb_pos : 0 < 2 * a₀ - 1 + α := by linarith [alphaBallot_gt_half]
  set x₀ := (1 - a₀ - α) / (2 * a₀ - 1 + α)
  set y₀ := α / (1 - a₀ - α)
  have hx₀ : 0 < x₀ := div_pos ha_pos hb_pos
  have hy₀ : 0 < y₀ := div_pos hαp ha_pos
  have hdm_gt1 : 1 < x₀ * (1 + x₀) / (1 + y₀) := by
    rw [saddle_dm_factor_eq ha₀_1 ha_pos hb_pos, one_lt_div (by positivity)]
    exact (rho_lt_rhoCritK00_iff hαp.le (by linarith)).mp hαlt
  have hdr_gt1 : 1 < x₀ / y₀ := by
    rw [saddle_dr_factor_eq hαp ha_pos, one_lt_div (by positivity)]
    have := saddle_dr_num_sub_den a₀ α; nlinarith
  have hdm_log : 0 < Real.log (x₀ * (1 + x₀) / (1 + y₀)) := Real.log_pos hdm_gt1
  have hdr_log : 0 < Real.log (x₀ / y₀) := Real.log_pos hdr_gt1
  obtain ⟨m₁, hm₁_gt, hm₁_lt, hgap_pos⟩ := exists_interior_m_gt_alphaBallot hαp hαlt
  set gap := sliceRate m₁ α - sliceRate a₀ α
  have hgap : 0 < gap := sub_pos.mpr hgap_pos
  set ε : ℝ := min (gap / (4 * Real.log (x₀ * (1 + x₀) / (1 + y₀)))) ((1 - a₀ - α) / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (by linarith)
  have hε_le_gap : ε * Real.log (x₀ * (1 + x₀) / (1 + y₀)) ≤ gap / 4 := by
    have := mul_le_mul_of_nonneg_right
      (min_le_left (gap / (4 * Real.log (x₀ * (1 + x₀) / (1 + y₀)))) ((1 - a₀ - α) / 2)) hdm_log.le
    field_simp [hdm_log.ne'] at this; linarith
  have hε_lt_1ma : ε ≤ (1 - a₀ - α) / 2 := min_le_right _ _
  set γ : ℝ := gap / 4
  have hγ_pos : 0 < γ := by positivity
  set η : ℝ := 1 - Real.exp (-γ)
  have hη_pos : 0 < η := by linarith [Real.exp_lt_one_iff.mpr (by linarith : -γ < 0)]
  have hη_lt1 : η < 1 := by linarith [Real.exp_pos (-γ)]
  have h1mη : 1 - η = Real.exp (-γ) := by ring
  set δ : ℝ := min (min α m₁) (min (1 - m₁ - α) (2 * m₁ - 1 + α)) / 2
  have hδ_pos : 0 < δ := by
    have hm1p : 0 < m₁ := lt_trans ha₀_0 hm₁_gt
    have ha1p : 0 < 1 - m₁ - α := by linarith
    have hb1p : 0 < 2 * m₁ - 1 + α := by linarith [alphaBallot_gt_half]
    positivity
  have hδ_le1 : δ ≤ 1 := by
    have : δ ≤ α / 2 := div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
    linarith [alphaBallot_lt_one]
  set Lip := 12 * (|Real.log δ| + 1)
  have hLip_nn : 0 ≤ Lip := by positivity
  set L₀ : ℕ := max 8 (Nat.ceil (4 / δ) + Nat.ceil (4 / α) + Nat.ceil (2 / (m₁ - a₀)) +
    Nat.ceil (4 / (1 - m₁ - α)) + 4)
  set C_up : ℝ := max ((1 + x₀) / (1 + y₀) * (x₀ * (1 + x₀) / (1 + y₀))) 1
  have hC_up_pos : 0 < C_up := by positivity
  set C_asym : ℝ := C_up * Real.exp (Lip * 3)
  have hC_asym_pos : 0 < C_asym := by positivity
  obtain ⟨Cp, hCp_pos, hpoly⟩ := poly_mul_pow_le_const_pow 6
    (r := Real.exp (-3 * γ)) (s := Real.exp (-γ)) (Real.exp_pos _) (Real.exp_lt_exp.mpr (by linarith))
  set C_big : ℝ := max (C_asym * Cp) ((1 - η) ^ L₀)⁻¹
  have hC_big_pos : 0 < C_big := by positivity
  have hsr_nn : 0 ≤ sliceRate a₀ α := (sliceRate_bounds_in_simplex ha₀_0 ha₀_1 hαp ha_pos hb_pos).1
  have hmain : ∀ L : ℕ, 2 ≤ L →
      (((k00BallotFinset L ⌊α * (L : ℝ)⌋₊).filter
          (fun w => finOnes L w ≤ ballotMinM L + ⌊ε * (L : ℝ)⌋₊)).card : ℝ) /
        ((k00BallotFinset L ⌊α * (L : ℝ)⌋₊).card : ℝ) ≤ C_big * (1 - η) ^ L := by
    intro L hL
    have hcard_pos := k00BallotFinset_card_pos L ⌊α * (L : ℝ)⌋₊
    by_cases hsmall : L < L₀
    · have hle1 : (((k00BallotFinset L ⌊α * (L : ℝ)⌋₊).filter
          (fun w => finOnes L w ≤ ballotMinM L + ⌊ε * (L : ℝ)⌋₊)).card : ℝ) /
          ((k00BallotFinset L ⌊α * (L : ℝ)⌋₊).card : ℝ) ≤ 1 :=
        (div_le_one (by exact_mod_cast hcard_pos)).mpr (by exact_mod_cast Finset.card_filter_le _ _)
      have hpow_ge : (1 - η) ^ L₀ ≤ (1 - η) ^ L :=
        pow_le_pow_of_le_one (by linarith) (by linarith) hsmall.le
      calc _ ≤ 1 := hle1
        _ = ((1 - η) ^ L₀)⁻¹ * (1 - η) ^ L₀ := by field_simp [show (1 - η) ^ L₀ ≠ 0 by positivity]
        _ ≤ C_big * (1 - η) ^ L := mul_le_mul (le_max_right _ _) hpow_ge (by positivity) hC_big_pos.le
    have hL_ge : L₀ ≤ L := by omega
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hL_4d : 4 / δ ≤ (L : ℝ) :=
      (Nat.le_ceil (4 / δ)).trans (by exact_mod_cast (by omega : Nat.ceil (4 / δ) ≤ L))
    have hL_4a : 4 / α ≤ (L : ℝ) :=
      (Nat.le_ceil (4 / α)).trans (by exact_mod_cast (by omega : Nat.ceil (4 / α) ≤ L))
    have hL_m1 : 2 / (m₁ - a₀) ≤ (L : ℝ) :=
      (Nat.le_ceil (2 / (m₁ - a₀))).trans (by exact_mod_cast (by omega : Nat.ceil (2 / (m₁ - a₀)) ≤ L))
    have hL_a1 : 4 / (1 - m₁ - α) ≤ (L : ℝ) :=
      (Nat.le_ceil (4 / (1 - m₁ - α))).trans (by exact_mod_cast (by omega : Nat.ceil (4 / (1 - m₁ - α)) ≤ L))
    set K := ⌊α * (L : ℝ)⌋₊
    set mL := ⌊m₁ * (L : ℝ)⌋₊
    have hK_ge2 : 2 ≤ K := by
      have h1 : 4 ≤ α * (L : ℝ) := (div_le_iff₀' hαp).mp hL_4a
      exact Nat.le_floor (by norm_num; linarith)
    set kL := K - 1
    have hK_hi : (K : ℝ) ≤ α * (L : ℝ) := Nat.floor_le (mul_nonneg hαp.le hL_pos.le)
    have h4d_L : 4 / (L : ℝ) ≤ δ :=
      (div_le_iff₀ hL_pos).mpr ((div_le_iff₀' hδ_pos).mp hL_4d)
    have hδ_a : δ ≤ α / 2 := div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
    have hδ_m : δ ≤ m₁ / 2 := div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
    have hδ_1 : δ ≤ (1 - m₁ - α) / 2 := div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
    have hδ_2 : δ ≤ (2 * m₁ - 1 + α) / 2 := div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
    have h1_4_a1 : 4 ≤ (1 - m₁ - α) * (L : ℝ) := (div_le_iff₀' (by linarith : 0 < 1 - m₁ - α)).mp hL_a1
    have hmL_lo : m₁ * (L : ℝ) - 1 < (mL : ℝ) := by linarith [Nat.lt_floor_add_one (m₁ * (L : ℝ))]
    have hmL_gt_ballot : 2 ^ L < 3 ^ mL := by
      have h1 : 2 ≤ (m₁ - a₀) * (L : ℝ) := (div_le_iff₀' (by linarith : 0 < m₁ - a₀)).mp hL_m1
      have ha_m : a₀ * (L : ℝ) < (mL : ℝ) := by linarith
      have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have hl : (L : ℝ) * Real.log 2 < (mL : ℝ) * Real.log 3 := by
        dsimp only [a₀, alphaBallot] at ha_m
        rw [div_mul_eq_mul_div, div_lt_iff₀ hlog3] at ha_m; linarith
      have : (2 : ℝ) ^ L < (3 : ℝ) ^ mL := by
        rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]; exact hl
      exact_mod_cast this
    have ⟨hmL_lt_L, hLmK_ge1, hbN_ge1, hsum_lt⟩ :=
      subcritical_nat_bounds (lt_trans ha₀_0 hm₁_gt) hαp hδ_pos hδ_a hδ_m hδ_1 hδ_2 h4d_L hL_pos hK_ge2
    have hmL_diff : |(mL : ℝ) / (L : ℝ) - m₁| ≤ 1 / (L : ℝ) :=
      abs_floor_div_sub_le m₁ (lt_trans ha₀_0 hm₁_gt).le (by omega)
    have hkL_diff : |(kL : ℝ) / (L : ℝ) - α| ≤ 2 / (L : ℝ) :=
      abs_floor_pred_div_sub_le α hαp.le (by omega) (by omega)
    have hlip_bd : |sliceRate ((mL : ℝ) / (L : ℝ)) ((kL : ℝ) / (L : ℝ)) - sliceRate m₁ α| ≤
        Lip * (3 / (L : ℝ)) := by
      have ha_r := abs_le.mp hmL_diff
      have hb_r := abs_le.mp hkL_diff
      have h1d : 1 / (L : ℝ) ≤ δ / 4 := by
        have h := div_le_div_of_nonneg_right h4d_L (by norm_num : (0 : ℝ) ≤ 4)
        linarith [show 4 / (L : ℝ) / 4 = 1 / (L : ℝ) by ring]
      have h2d : 2 / (L : ℝ) ≤ δ / 2 := by
        have h := div_le_div_of_nonneg_right h4d_L (by norm_num : (0 : ℝ) ≤ 2)
        linarith [show 4 / (L : ℝ) / 2 = 2 / (L : ℝ) by ring]
      have hl := sliceRate_lipschitz_box (m₁ := (mL : ℝ) / (L : ℝ)) (r₁ := (kL : ℝ) / (L : ℝ))
        (m₂ := m₁) (r₂ := α) hδ_pos hδ_le1
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith)
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith)
      exact hl.trans (mul_le_mul_of_nonneg_left
        (by linarith [hmL_diff, hkL_diff, show 1 / (L : ℝ) + 2 / (L : ℝ) = 3 / (L : ℝ) by ring]) hLip_nn)
    have hlo_ballot : Real.exp (-Lip * 3) * Real.exp ((L : ℝ) * sliceRate m₁ α) / ((L + 1 : ℝ) ^ 4) ≤
        ((k00BallotFinset L K).card : ℝ) := by
      have hran := raney_k00BallotFinset_lower_bound (by omega : 1 ≤ L) (by omega : 1 ≤ K) hmL_gt_ballot
      have hslice := k00_slice_card_ge_exp_sliceRate (by omega : 1 ≤ L) hmL_lt_L (by omega : 1 ≤ kL)
        hLmK_ge1 hbN_ge1 hsum_lt
      have hlip_e : -Lip * 3 + (L : ℝ) * sliceRate m₁ α ≤
          (L : ℝ) * sliceRate ((mL : ℝ) / (L : ℝ)) ((kL : ℝ) / (L : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left (abs_le.mp hlip_bd).1 hL_pos.le
        have hrw : (L : ℝ) * -(Lip * (3 / (L : ℝ))) = -Lip * 3 := by field_simp [hL_pos.ne']
        linarith
      have hran_r : ((k00Slice L mL kL).card : ℝ) / (L + 1 : ℝ) ≤ ((k00BallotFinset L K).card : ℝ) := by
        rw [div_le_iff₀' (by positivity)]
        exact_mod_cast hran.trans (Nat.mul_le_mul_right _ (by omega : L ≤ L + 1))
      calc Real.exp (-Lip * 3) * Real.exp ((L : ℝ) * sliceRate m₁ α) / ((L + 1 : ℝ) ^ 4)
          = Real.exp (-Lip * 3 + (L : ℝ) * sliceRate m₁ α) / ((L + 1 : ℝ) ^ 3) / (L + 1 : ℝ) := by
            rw [Real.exp_add]; field_simp
        _ ≤ Real.exp ((L : ℝ) * sliceRate ((mL : ℝ) / (L : ℝ)) ((kL : ℝ) / (L : ℝ))) /
              ((L + 1 : ℝ) ^ 3) / (L + 1 : ℝ) :=
            div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hlip_e) (by positivity))
              (by positivity)
        _ ≤ ((k00Slice L mL kL).card : ℝ) / (L + 1 : ℝ) := div_le_div_of_nonneg_right hslice (by positivity)
        _ ≤ ((k00BallotFinset L K).card : ℝ) := hran_r
    set M := ballotMinM L + ⌊ε * (L : ℝ)⌋₊
    set band := (k00BallotFinset L K).filter (fun w => finOnes L w ≤ M)
    have hup_band : (band.card : ℝ) ≤
        ((L + 1 : ℝ) ^ 2) * C_up * Real.exp ((L : ℝ) * (sliceRate a₀ α + gap / 4)) :=
      subcritical_band_card_upper hL_pos (by omega) hαp ha₀_0 ha₀_1 rfl ha_pos hb_pos
        rfl rfl hdm_log hdr_log hε_pos hε_lt_1ma hε_le_gap hsr_nn hgap rfl
        (h1_4_a1.trans (mul_le_mul_of_nonneg_right (by linarith [hm₁_gt]) hL_pos.le))
    have hexp_ratio : Real.exp ((L : ℝ) * (sliceRate a₀ α + gap / 4)) /
        (Real.exp (-Lip * 3) * Real.exp ((L : ℝ) * sliceRate m₁ α)) =
        Real.exp (Lip * 3) * (Real.exp (-3 * γ)) ^ L := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
      congr 1; dsimp only [γ, gap]; ring
    calc (band.card : ℝ) / ((k00BallotFinset L K).card : ℝ)
        ≤ ((L + 1 : ℝ) ^ 2 * C_up * Real.exp ((L : ℝ) * (sliceRate a₀ α + gap / 4))) /
            (Real.exp (-Lip * 3) * Real.exp ((L : ℝ) * sliceRate m₁ α) / ((L + 1 : ℝ) ^ 4)) :=
          div_le_div₀ (by positivity) hup_band (by positivity) hlo_ballot
      _ = C_asym * ((L + 1 : ℝ) ^ 6 * (Real.exp (-3 * γ)) ^ L) := by
          rw [div_div_eq_mul_div,
            show ((L + 1 : ℝ) ^ 2 * C_up * Real.exp ((L : ℝ) * (sliceRate a₀ α + gap / 4)) * (L + 1 : ℝ) ^ 4) /
                (Real.exp (-Lip * 3) * Real.exp ((L : ℝ) * sliceRate m₁ α)) =
              C_up * (L + 1 : ℝ) ^ 6 *
                (Real.exp ((L : ℝ) * (sliceRate a₀ α + gap / 4)) /
                  (Real.exp (-Lip * 3) * Real.exp ((L : ℝ) * sliceRate m₁ α))) by ring,
            hexp_ratio]; dsimp only [C_asym]; ring
      _ ≤ C_asym * (Cp * (Real.exp (-γ)) ^ L) := mul_le_mul_of_nonneg_left (hpoly L) hC_asym_pos.le
      _ = (C_asym * Cp) * (1 - η) ^ L := by rw [h1mη]; ring
      _ ≤ C_big * (1 - η) ^ L := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  exact ⟨ε, hε_pos, η, hη_pos, hη_lt1, C_big, hC_big_pos, fun L hL =>
    ⟨hmain L hL, fun r => subcritical_fourier_from_band (hmain L hL) r⟩⟩

/-! ## 2. Theorem 2: Supercritical Converse (`α ∈ [rhoCritK00, 1]`) & Principal Bundle `#620` -/

end

end CollatzAnalytic.SharpK00SubcriticalDecayBase

/- APAF Bioinformatics | SharpK00SubcriticalDecayBase.lean | Approved | 2026-12-23 -/
