/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.BugeaudLaurentTwoAdicRatioBase
import CollatzAnalytic.MultiStreakIntervalPeelingAndMinLoudBase
import CollatzAnalytic.UnconditionalMinLoudAndSubexpBase
import CollatzAnalytic.UnconditionalMinLoudRatioBase

/-!
# Unconditional Sublinear Vanishing & Linear-`δ` Spectral Gap on `C_L` (`#606` Base B2, `0` Axioms)

Imports `UnconditionalMinLoudRatioBase` (Theorem 2 & `norm_ballotNu_le_exp_ratio_bound`) and
proves Theorems 3A, 3B, and 3C directly on the actual unweighted Collatz strict-ballot tree `C_L`:
- **Theorem 3A:** `unconditional_all_sublinear_ballot_fourier_decay` (`K(L) = o(L)`)
- **Theorem 3B:** `unconditional_linear_delta_ballot_spectral_gap` (`0 < δ ≤ deltaBL`)
- **Theorem 3C:** `unconditional_linear_delta_shifted_ballot_spectral_gap` (fixed odd `c ≠ 0`)
-/

namespace CollatzAnalytic.UnconditionalLinearDeltaSpectralGapBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdaptiveBallotSupermartingaleBase
open CollatzAnalytic.TruncatedBallotSupermartingaleBase
open CollatzAnalytic.MultiStreakIntervalPeelingAndMinLoudBase
open CollatzAnalytic.BugeaudLaurentTwoAdicRatioBase
open CollatzAnalytic.UnconditionalMinLoudAndSubexpBase
open CollatzAnalytic.UnconditionalMinLoudRatioBase

/-! ## 3. Theorems 3A, 3B, & 3C: Sublinear Vanishing & Linear-`δ` Spectral Gap (`0` Axioms) -/

private lemma ratio_fn_lower_of_loglog {Q : ℝ} (hQ_ge : Real.exp (Real.exp 17) ≤ Q) :
    (1 / 4 : ℝ) * (Real.log Q / Real.log (Real.log Q)) ≤
      Real.log Q / (Real.log (6 * (C_BL : ℝ)) + 2 * Real.log (Real.log (16 * Q))) - 2 := by
  have hlogQ_ge : Real.exp 17 ≤ Real.log Q := by
    have := Real.log_le_log (Real.exp_pos _) hQ_ge; rwa [Real.log_exp] at this
  have hll17 : 17 ≤ Real.log (Real.log Q) := by
    have := Real.log_le_log (Real.exp_pos _) hlogQ_ge; rwa [Real.log_exp] at this
  have hQ16 : 16 ≤ Q := by
    have he17 : (16 : ℝ) ≤ Real.exp 17 := by
      have := Real.add_one_le_exp (17 : ℝ); linarith
    have he2 : Real.exp 17 ≤ Real.exp (Real.exp 17) :=
      Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp (17 : ℝ)])
    linarith
  have h16_le : 16 * Q ≤ Q ^ 2 := by nlinarith
  have hlogQ_pos : 0 < Real.log Q := lt_of_lt_of_le (Real.exp_pos 17) hlogQ_ge
  have hll16 : Real.log (Real.log (16 * Q)) ≤ 1 + Real.log (Real.log Q) := by
    have h1 := Real.log_le_log (by positivity) h16_le
    rw [Real.log_pow] at h1; push_cast at h1
    have h2 := Real.log_le_log (Real.log_pos (by linarith : 1 < 16 * Q)) h1
    rw [Real.log_mul (by norm_num) hlogQ_pos.ne'] at h2
    linarith [Real.log_two_lt_d9]
  have hden_le : Real.log (6 * (C_BL : ℝ)) + 2 * Real.log (Real.log (16 * Q)) ≤
      3 * Real.log (Real.log Q) := by linarith [log_six_C_BL_lt_fifteen]
  have hden_pos : 0 < Real.log (6 * (C_BL : ℝ)) + 2 * Real.log (Real.log (16 * Q)) := by
    have h1 := log_six_C_BL_gt_two
    have h2 : 0 ≤ Real.log (Real.log (16 * Q)) :=
      Real.log_nonneg (log_four_gt_one_real.le.trans (Real.log_le_log (by norm_num) (by linarith)))
    linarith
  have hq : Real.log Q / (3 * Real.log (Real.log Q)) ≤
      Real.log Q / (Real.log (6 * (C_BL : ℝ)) + 2 * Real.log (Real.log (16 * Q))) :=
    div_le_div₀ hlogQ_pos.le le_rfl hden_pos hden_le
  have hbig : 24 ≤ Real.log Q / Real.log (Real.log Q) := by
    rw [le_div_iff₀ (by linarith : 0 < Real.log (Real.log Q))]
    have ht := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ Real.log (Real.log Q)) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at ht
    have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    rw [hfac3] at ht
    have h2 : 24 * Real.log (Real.log Q) ≤ Real.exp (Real.log (Real.log Q)) := by
      have hll_sq : (17 : ℝ) ^ 2 ≤ (Real.log (Real.log Q)) ^ 2 := by nlinarith only [hll17]
      have hterm3 : 0 ≤ (Real.log (Real.log Q)) ^ 3 / 6 := by
        exact div_nonneg (pow_nonneg (by linarith) 3) (by norm_num)
      nlinarith only [ht, hll17, hll_sq, hterm3]
    rwa [Real.exp_log hlogQ_pos] at h2
  have hgap : (1 / 4 : ℝ) * (Real.log Q / Real.log (Real.log Q)) + 2 ≤
      Real.log Q / (3 * Real.log (Real.log Q)) := by
    have : Real.log Q / (3 * Real.log (Real.log Q)) =
        (1 / 3 : ℝ) * (Real.log Q / Real.log (Real.log Q)) := by ring
    linarith
  linarith

/-- **Theorem 3A (`0` Axioms, Full Sublinear `K(L) = o(L)` Uniform Vanishing):**
Completely removes `#603`'s `VariableRSchlickeweiProp` assumption on actual `C_L`. -/
theorem unconditional_all_sublinear_ballot_fourier_decay
    (K : ℕ → ℕ) (hK1 : ∀ L, 1 ≤ K L)
    (hsub : Filter.Tendsto (fun L : ℕ => (K L : ℝ) / (L : ℝ)) Filter.atTop (nhds 0)) :
    (∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ r : ℤ,
      1 ≤ r.natAbs → r.natAbs < 2 ^ (K L) →
      ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ ≤
        Real.exp (-cRatioBL *
          (Real.log ((L : ℝ) / ((K L : ℝ) + 1)) /
            Real.log (Real.log ((L : ℝ) / ((K L : ℝ) + 1)))))) ∧
    (∀ η : ℝ, 0 < η → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ r : ℤ,
      1 ≤ r.natAbs → r.natAbs < 2 ^ (K L) →
      ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ < η) := by
  set T₀ : ℝ := Real.exp (Real.exp 18)
  have hrat_top : ∀ M : ℝ, 0 < M → ∀ᶠ L : ℕ in Filter.atTop,
      M ≤ (L : ℝ) / ((K L : ℝ) + 1) := fun M hM => by
    have hlt := (Metric.tendsto_atTop.mp hsub) (1 / (2 * M)) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (2 * M) + 1),
      Filter.eventually_atTop.mpr hlt] with L hL hdist
    have hL_pos : (0 : ℝ) < (L : ℝ) := by
      have hc_nn : 0 ≤ Nat.ceil (2 * M) := Nat.zero_le _
      exact_mod_cast (by omega : 0 < L)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    have h1 : (K L : ℝ) / (L : ℝ) < 1 / (2 * M) := hdist
    have hK_bd : (K L : ℝ) < (L : ℝ) / (2 * M) := by
      have := (div_lt_iff₀ hL_pos).mp h1
      calc (K L : ℝ) < 1 / (2 * M) * (L : ℝ) := this
        _ = (L : ℝ) / (2 * M) := by ring
    have h1_bd : (1 : ℝ) ≤ (L : ℝ) / (2 * M) := by
      rw [one_le_div (by positivity)]
      have hc : 2 * M ≤ (Nat.ceil (2 * M) : ℝ) := Nat.le_ceil _
      have hL_r : (Nat.ceil (2 * M) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hL
      linarith
    have hsum : (K L : ℝ) + 1 ≤ (L : ℝ) / M := by
      linarith [show (L : ℝ) / (2 * M) + (L : ℝ) / (2 * M) = (L : ℝ) / M by ring]
    rw [le_div_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_left hsum hM.le
    rwa [mul_div_cancel₀ _ hM.ne'] at hm
  have hev : ∀ᶠ L : ℕ in Filter.atTop,
      200 ≤ L ∧ 8 * T₀ ≤ (L : ℝ) / ((K L : ℝ) + 1) := by
    filter_upwards [Filter.eventually_ge_atTop 200, hrat_top (8 * T₀) (by positivity)] with L h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  have hmain : ∀ L : ℕ, L₀ ≤ L → ∀ r : ℤ,
      1 ≤ r.natAbs → r.natAbs < 2 ^ (K L) →
      ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ ≤
        Real.exp (-cRatioBL *
          (Real.log ((L : ℝ) / ((K L : ℝ) + 1)) /
            Real.log (Real.log ((L : ℝ) / ((K L : ℝ) + 1))))) := by
    intro L hL r hr1 hr_lt
    obtain ⟨hL200, hR_big⟩ := hL₀ L hL
    set R0 : ℝ := (L : ℝ) / ((K L : ℝ) + 1)
    set Q0 : ℝ := ((L - K L - 4 : ℕ) : ℝ) / ((K L : ℝ) + 37)
    have hT0_ge100 : (100 : ℝ) ≤ T₀ := by
      have h1 : (18 : ℝ) ≤ Real.exp 18 := by linarith [Real.add_one_le_exp (18 : ℝ)]
      have h2 : (100 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
      have h3 : (100 : ℝ) ≤ Real.exp 18 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 18) 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_ofNat] at this
        linarith
      exact h3.trans (Real.exp_le_exp.mpr h1)
    have hmul_big : 800 * ((K L : ℝ) + 1) ≤ (L : ℝ) := by
      have := (le_div_iff₀ (by positivity)).mp hR_big; nlinarith
    have h2K : 2 * K L + 42 ≤ L := by exact_mod_cast (by linarith : (2 * K L + 42 : ℝ) ≤ (L : ℝ))
    have hQ0_ge : R0 / 80 ≤ Q0 := by
      have hsub : ((L - K L - 4 : ℕ) : ℝ) = (L : ℝ) - (K L : ℝ) - 4 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      have hnum : (L : ℝ) / 2 ≤ ((L - K L - 4 : ℕ) : ℝ) := by linarith
      have hden : (K L : ℝ) + 37 ≤ 40 * ((K L : ℝ) + 1) := by
        have : (1 : ℝ) ≤ (K L : ℝ) := by exact_mod_cast hK1 L
        linarith
      calc R0 / 80 = ((L : ℝ) / 2) / (40 * ((K L : ℝ) + 1)) := by
              dsimp only [R0]; field_simp [(by positivity : (K L : ℝ) + 1 ≠ 0)]; ring
        _ ≤ Q0 := div_le_div₀ (by positivity) hnum (by positivity) hden
    have hR0_ge_sq : Real.exp (Real.exp 17) ≤ R0 / 80 := by
      have h1 : 80 * Real.exp (Real.exp 17) ≤ 8 * T₀ := by
        have he17 : (17 : ℝ) ≤ Real.exp 17 := by linarith [Real.add_one_le_exp (17 : ℝ)]
        have hdiff : Real.exp 17 + 10 ≤ Real.exp 18 := by
          rw [show (18 : ℝ) = 17 + 1 by norm_num, Real.exp_add]
          have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have he17 : (17 : ℝ) ≤ Real.exp 17 := by linarith [Real.add_one_le_exp (17 : ℝ)]
          nlinarith
        have he10 : (10 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
        have hexp_d : Real.exp 10 * Real.exp (Real.exp 17) ≤ T₀ := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        nlinarith [Real.exp_pos (Real.exp 17)]
      linarith
    have hQ0_ge_e17 : Real.exp (Real.exp 17) ≤ Q0 := hR0_ge_sq.trans hQ0_ge
    have hQ0_ge4 : (4 : ℝ) ≤ Q0 := by
      have h1 : (4 : ℝ) ≤ Real.exp 17 := by linarith [Real.add_one_le_exp (17 : ℝ)]
      exact h1.trans ((Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp (17 : ℝ)] : (17 : ℝ) ≤ Real.exp 17)).trans hQ0_ge_e17)
    have hbase := norm_ballotNu_le_exp_ratio_bound (hK1 L) h2K (by omega) hr1 hr_lt hQ0_ge4
    have hq_lo := ratio_fn_lower_of_loglog hQ0_ge_e17
    have hlogQ_ge_half : (1 / 2 : ℝ) * Real.log R0 ≤ Real.log Q0 := by
      have hR0_80 : (80 : ℝ) ^ 2 ≤ R0 := by
        have h1 : (80 : ℝ) ^ 2 ≤ T₀ := by
          have ht := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 18) 4
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
            Nat.factorial_two, Nat.cast_ofNat] at ht
          have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
          rw [hfac3] at ht
          have h2 : (1000 : ℝ) ≤ Real.exp 18 := by norm_num at ht; linarith
          have h3 := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ Real.exp 18) 3
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
            Nat.factorial_two, Nat.cast_ofNat] at h3
          nlinarith only [h2, h3]
        linarith
      have hR0_pos : 0 < R0 := lt_of_lt_of_le (by norm_num) hR0_80
      have hl1 := Real.log_le_log (by linarith : (0 : ℝ) < R0 / 80) hQ0_ge
      rw [Real.log_div hR0_pos.ne' (by norm_num)] at hl1
      have hl2 := Real.log_le_log (by norm_num : (0 : ℝ) < (80 : ℝ) ^ 2) hR0_80
      rw [Real.log_pow] at hl2; push_cast at hl2
      linarith
    have hR0_pos : 0 < R0 := by linarith
    have hll_le : Real.log (Real.log Q0) ≤ Real.log (Real.log R0) := by
      have hQR : Q0 ≤ R0 := div_le_div₀ (by positivity)
        (by exact_mod_cast (Nat.sub_le (L - K L) 4).trans (Nat.sub_le L (K L)))
        (by positivity) (by linarith)
      have hlogQ_pos : 0 < Real.log Q0 := Real.log_pos (by linarith)
      exact Real.log_le_log hlogQ_pos (Real.log_le_log (by linarith) hQR)
    have hlogR_pos : 0 < Real.log R0 := Real.log_pos (by linarith)
    have hllQ_pos : 0 < Real.log (Real.log Q0) := by
      have := Real.log_le_log (Real.exp_pos _) hQ0_ge_e17; rw [Real.log_exp] at this
      have h2 := Real.log_le_log (Real.exp_pos _) this; rw [Real.log_exp] at h2; linarith
    have hcomb : (1 / 8 : ℝ) * (Real.log R0 / Real.log (Real.log R0)) ≤
        (1 / 4 : ℝ) * (Real.log Q0 / Real.log (Real.log Q0)) := by
      have hQ0_log_nn : 0 ≤ (1 / 2 : ℝ) * Real.log R0 := by positivity
      have hllR_pos : 0 < Real.log (Real.log R0) := lt_of_lt_of_le hllQ_pos hll_le
      have hdiv_step : ((1 / 2 : ℝ) * Real.log R0) / Real.log (Real.log R0) ≤
          Real.log Q0 / Real.log (Real.log Q0) :=
        (div_le_div_of_nonneg_right hlogQ_ge_half hllR_pos.le).trans
          (div_le_div_of_nonneg_left (Real.log_pos (by linarith : 1 < Q0)).le hllQ_pos hll_le)
      have hrw : (1 / 2 : ℝ) * Real.log R0 / Real.log (Real.log R0) =
          (1 / 2 : ℝ) * (Real.log R0 / Real.log (Real.log R0)) := by ring
      linarith
    have hlog_lam_pos : 0 < Real.log (1 / lamBal) :=
      Real.log_pos (one_lt_one_div lamBal_pos lamBal_lt_one)
    refine hbase.trans (Real.exp_le_exp.mpr ?_)
    unfold cRatioBL; nlinarith only [hlog_lam_pos, hq_lo, hcomb]
  refine ⟨⟨L₀, hmain⟩, fun η hη => ?_⟩
  let M_t : ℝ := max (Real.exp (Real.exp 1)) (Real.exp (Real.exp 1))
  have hdiv_top : ∀ B : ℝ, ∀ᶠ L : ℕ in Filter.atTop,
      B ≤ Real.log ((L : ℝ) / ((K L : ℝ) + 1)) / Real.log (Real.log ((L : ℝ) / ((K L : ℝ) + 1))) := by
    intro B
    let U : ℝ := max 1 (4 * max B 1)
    have hU : 1 ≤ U := le_max_left _ _
    filter_upwards [hrat_top (Real.exp (Real.exp U)) (Real.exp_pos _)] with L hL
    set R0 : ℝ := (L : ℝ) / ((K L : ℝ) + 1)
    have hl : Real.exp U ≤ Real.log R0 := by
      have := Real.log_le_log (Real.exp_pos _) hL; rwa [Real.log_exp] at this
    have hll : U ≤ Real.log (Real.log R0) := by
      have := Real.log_le_log (Real.exp_pos _) hl; rwa [Real.log_exp] at this
    have h1 : Real.log (Real.log R0) ^ 2 / 2 ≤ Real.log R0 := by
      have ht := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ Real.log (Real.log R0)) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at ht
      have he : Real.exp (Real.log (Real.log R0)) = Real.log R0 :=
        Real.exp_log (lt_of_lt_of_le (Real.exp_pos _) hl)
      rw [he] at ht; linarith
    rw [le_div_iff₀ (by linarith : 0 < Real.log (Real.log R0))]
    have hBU : 2 * max B 1 ≤ Real.log (Real.log R0) := by
      have : 4 * max B 1 ≤ U := le_max_right _ _; linarith
    nlinarith [le_max_left B 1, le_max_right B 1]
  have hB : ∃ B : ℝ, 0 < B ∧ Real.exp (-cRatioBL * B) < η := by
    let B := max 1 ((Real.log (1 / η) + 1) / cRatioBL)
    refine ⟨B, by positivity, ?_⟩
    have hc := cRatioBL_pos
    have h1 : Real.log (1 / η) + 1 ≤ cRatioBL * B := by
      have := (div_le_iff₀ hc).mp (le_max_right 1 ((Real.log (1 / η) + 1) / cRatioBL))
      linarith
    rw [one_div, Real.log_inv] at h1
    exact (Real.exp_lt_exp.mpr (by linarith : -cRatioBL * B < Real.log η)).trans_eq (Real.exp_log hη)
  obtain ⟨B, _hB_pos, hB_lt⟩ := hB
  obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.mp ((Filter.eventually_ge_atTop L₀).and (hdiv_top B))
  refine ⟨L₁, fun L hL r hr1 hr_lt => ?_⟩
  obtain ⟨hLL0, hB_le⟩ := hL₁ L hL
  exact ((hmain L hLL0 r hr1 hr_lt).trans
    (Real.exp_le_exp.mpr (by have := cRatioBL_pos; nlinarith))).trans_lt hB_lt

/-- **Theorem 3B (`0` Axioms, First Unconditional Linear-`δ` `L^∞` Spectral Gap `< 1` on `C_L`):**
For every `0 < δ ≤ deltaBL`, `sup_{1 ≤ |r| < 2^{⌊δ L⌋}} ‖ballotNu 0 0 L r‖ ≤ exp(-cRatioBL * log(1/δ) / log(log(1/δ))) < 1`. -/
theorem unconditional_linear_delta_ballot_spectral_gap :
    ∀ δ : ℝ, 0 < δ → δ ≤ deltaBL →
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ r : ℤ,
        1 ≤ r.natAbs → r.natAbs < 2 ^ Nat.floor (δ * (L : ℝ)) →
        ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ ≤
          Real.exp (-cRatioBL * (Real.log (1 / δ) / Real.log (Real.log (1 / δ)))) := by
  intro δ hδ0 hδ_le
  have hinv_ge : Real.exp (Real.exp 18) ≤ 1 / δ := by
    have h1 : δ ≤ Real.exp (-Real.exp 18) := hδ_le
    rw [Real.exp_neg] at h1
    rw [le_div_iff₀ hδ0]
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (Real.exp 18)).le
    rwa [mul_inv_cancel₀ (Real.exp_pos _).ne'] at this
  have hδ_lt_quarter : δ ≤ 1 / 4 := by
    have h1 : (4 : ℝ) ≤ Real.exp 18 := by linarith [Real.add_one_le_exp (18 : ℝ)]
    have h2 : (4 : ℝ) ≤ 1 / δ := h1.trans ((Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp (18 : ℝ)])).trans hinv_ge)
    rw [le_div_iff₀ hδ0] at h2
    linarith
  have hQ_target_ge : Real.exp (Real.exp 17) ≤ 1 / (4 * δ) := by
    have hdiff : Real.exp 17 + 2 ≤ Real.exp 18 := by
      rw [show (18 : ℝ) = 17 + 1 by norm_num, Real.exp_add]
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he17 : (17 : ℝ) ≤ Real.exp 17 := by linarith [Real.add_one_le_exp (17 : ℝ)]
      nlinarith
    have h4_le : 4 * Real.exp (Real.exp 17) ≤ Real.exp (Real.exp 18) := by
      have he2 : (4 : ℝ) ≤ Real.exp 2 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_ofNat] at this
        linarith
      calc 4 * Real.exp (Real.exp 17) ≤ Real.exp 2 * Real.exp (Real.exp 17) :=
            mul_le_mul_of_nonneg_right he2 (Real.exp_pos _).le
        _ = Real.exp (Real.exp 17 + 2) := by rw [← Real.exp_add, add_comm]
        _ ≤ Real.exp (Real.exp 18) := Real.exp_le_exp.mpr hdiff
    have hthis : 4 * Real.exp (Real.exp 17) ≤ 1 / δ := h4_le.trans hinv_ge
    rw [le_div_iff₀ (by positivity)]; rw [le_div_iff₀ hδ0] at hthis; linarith
  let L₀ : ℕ := max 200 (Nat.ceil (200 / δ))
  refine ⟨L₀, fun L hL r hr1 hr_lt => ?_⟩
  have hL200 : 200 ≤ L := le_trans (le_max_left _ _) hL
  have hδL : 200 ≤ δ * (L : ℝ) := by
    have h1 : 200 / δ ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hL)
    linarith [(div_le_iff₀ hδ0).mp h1]
  let K : ℕ := Nat.floor (δ * (L : ℝ))
  have hK1 : 1 ≤ K := Nat.floor_pos.mpr (by linarith)
  have hK_le : (K : ℝ) ≤ δ * (L : ℝ) := Nat.floor_le (by positivity)
  have h2K : 2 * K + 42 ≤ L := by exact_mod_cast (by nlinarith : (2 * K + 42 : ℝ) ≤ (L : ℝ))
  set Q0 : ℝ := ((L - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)
  have hQ0_ge : 1 / (4 * δ) ≤ Q0 := by
    have hsub : ((L - K - 4 : ℕ) : ℝ) = (L : ℝ) - (K : ℝ) - 4 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hnum : (L : ℝ) / 2 ≤ ((L - K - 4 : ℕ) : ℝ) := by nlinarith
    have hden : (K : ℝ) + 37 ≤ 2 * δ * (L : ℝ) := by linarith
    calc 1 / (4 * δ) = ((L : ℝ) / 2) / (2 * δ * (L : ℝ)) := by
            field_simp [hδ0.ne', (by positivity : (L : ℝ) ≠ 0)]; ring
      _ ≤ Q0 := div_le_div₀ (by positivity) hnum (by positivity) hden
  have hQ0_e17 : Real.exp (Real.exp 17) ≤ Q0 := hQ_target_ge.trans hQ0_ge
  have hQ0_4 : (4 : ℝ) ≤ Q0 :=
    (by linarith [Real.add_one_le_exp (17 : ℝ)] : (4 : ℝ) ≤ Real.exp 17).trans
      ((Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp (17 : ℝ)] : (17 : ℝ) ≤ Real.exp 17)).trans hQ0_e17)
  have hbase := norm_ballotNu_le_exp_ratio_bound hK1 h2K (by omega) hr1 hr_lt hQ0_4
  have hq_lo := ratio_fn_lower_of_loglog hQ0_e17
  have hlogQ_ge : (1 / 2 : ℝ) * Real.log (1 / δ) ≤ Real.log Q0 := by
    have h1d_pos : 0 < 1 / δ := one_div_pos.mpr hδ0
    have hl1 := Real.log_le_log (by positivity : (0 : ℝ) < 1 / (4 * δ)) hQ0_ge
    rw [show 1 / (4 * δ) = (1 / δ) / 4 by ring, Real.log_div h1d_pos.ne' (by norm_num)] at hl1
    have h16 : (4 : ℝ) ^ 2 ≤ 1 / δ := by
      have h1 : (16 : ℝ) ≤ Real.exp 18 := by linarith [Real.add_one_le_exp (18 : ℝ)]
      have h2 : (16 : ℝ) ≤ 1 / δ := h1.trans ((Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp (18 : ℝ)])).trans hinv_ge)
      rw [show (4 : ℝ) ^ 2 = 16 by norm_num]; exact h2
    have hl2 := Real.log_le_log (by norm_num : (0 : ℝ) < (4 : ℝ) ^ 2) h16
    rw [Real.log_pow] at hl2; push_cast at hl2
    linarith
  have hQ_le_1d : Q0 ≤ 1 / δ := by
    have hK_ge : (K : ℝ) + 1 ≥ δ * (L : ℝ) := by linarith [(Nat.sub_one_lt_floor (δ * (L : ℝ))).le]
    have hden_ge : δ * (L : ℝ) ≤ (K : ℝ) + 37 := by linarith
    calc Q0 ≤ (L : ℝ) / (δ * (L : ℝ)) :=
          div_le_div₀ (by positivity) (by exact_mod_cast (Nat.sub_le (L - K) 4).trans (Nat.sub_le L K))
            (by positivity) hden_ge
      _ = 1 / δ := by field_simp [hδ0.ne', (by positivity : (L : ℝ) ≠ 0)]
  have hll_le : Real.log (Real.log Q0) ≤ Real.log (Real.log (1 / δ)) := by
    have hlogQ_pos : 0 < Real.log Q0 := Real.log_pos (by linarith)
    exact Real.log_le_log hlogQ_pos (Real.log_le_log (by linarith) hQ_le_1d)
  have hllQ_pos : 0 < Real.log (Real.log Q0) := by
    have := Real.log_le_log (Real.exp_pos _) hQ0_e17; rw [Real.log_exp] at this
    have h2 := Real.log_le_log (Real.exp_pos _) this; rw [Real.log_exp] at h2; linarith
  have hcomb : (1 / 8 : ℝ) * (Real.log (1 / δ) / Real.log (Real.log (1 / δ))) ≤
      (1 / 4 : ℝ) * (Real.log Q0 / Real.log (Real.log Q0)) := by
    have hll1d_pos : 0 < Real.log (Real.log (1 / δ)) := lt_of_lt_of_le hllQ_pos hll_le
    have hdiv_step : ((1 / 2 : ℝ) * Real.log (1 / δ)) / Real.log (Real.log (1 / δ)) ≤
        Real.log Q0 / Real.log (Real.log Q0) :=
      (div_le_div_of_nonneg_right hlogQ_ge hll1d_pos.le).trans
        (div_le_div_of_nonneg_left (Real.log_pos (by linarith : 1 < Q0)).le hllQ_pos hll_le)
    have hrw : (1 / 2 : ℝ) * Real.log (1 / δ) / Real.log (Real.log (1 / δ)) =
        (1 / 2 : ℝ) * (Real.log (1 / δ) / Real.log (Real.log (1 / δ))) := by ring
    linarith
  have hlog_lam_pos : 0 < Real.log (1 / lamBal) :=
    Real.log_pos (one_lt_one_div lamBal_pos lamBal_lt_one)
  refine hbase.trans (Real.exp_le_exp.mpr ?_)
  unfold cRatioBL; nlinarith only [hlog_lam_pos, hq_lo, hcomb]

/-- **Theorem 3C (`0` Axioms, Shifted Fixed-`c` Linear-`δ` Spectral Gap on `C_L`):** -/
theorem unconditional_linear_delta_shifted_ballot_spectral_gap
    {c : ℤ} (hc : c ≠ 0) :
    ∀ δ : ℝ, 0 < δ → δ ≤ deltaBL / 2 →
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ r : ℤ,
        1 ≤ r.natAbs → r.natAbs < 2 ^ Nat.floor (δ * (L : ℝ)) →
        ‖ballotNu 0 0 L ((c * r : ℤ) : ZMod (2 ^ L))‖ ≤
          Real.exp (-cRatioBL * (Real.log (1 / (2 * δ)) / Real.log (Real.log (1 / (2 * δ))))) := by
  intro δ hδ0 hδ_le
  obtain ⟨L₁, hL₁⟩ := unconditional_linear_delta_ballot_spectral_gap (2 * δ) (by linarith) (by linarith)
  let L₀ : ℕ := max L₁ (Nat.ceil ((Nat.clog 2 (c.natAbs + 1) + 2 : ℕ) / δ))
  refine ⟨L₀, fun L hL r hr1 hr_lt => ?_⟩
  have hLL1 : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hpad : (Nat.clog 2 (c.natAbs + 1) + 2 : ℝ) ≤ δ * (L : ℝ) := by
    have h1 : (((Nat.clog 2 (c.natAbs + 1) + 2 : ℕ) : ℝ)) / δ ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hL)
    push_cast at h1
    linarith [(div_le_iff₀ hδ0).mp h1]
  have hc_lt : c.natAbs < 2 ^ Nat.clog 2 (c.natAbs + 1) := by
    have := Nat.le_pow_clog (by decide : 1 < 2) (c.natAbs + 1); omega
  have hcr1 : 1 ≤ (c * r).natAbs := by
    rw [Int.natAbs_mul]; exact Nat.mul_pos (Int.natAbs_pos.mpr hc) hr1
  have hfl_le : Nat.clog 2 (c.natAbs + 1) + Nat.floor (δ * (L : ℝ)) ≤ Nat.floor (2 * δ * (L : ℝ)) :=
    Nat.le_floor (by
      push_cast
      have hf : (Nat.floor (δ * (L : ℝ)) : ℝ) ≤ δ * (L : ℝ) := Nat.floor_le (by positivity)
      linarith)
  have hcr_lt : (c * r).natAbs < 2 ^ Nat.floor (2 * δ * (L : ℝ)) := by
    rw [Int.natAbs_mul]
    calc c.natAbs * r.natAbs
        < 2 ^ Nat.clog 2 (c.natAbs + 1) * 2 ^ Nat.floor (δ * (L : ℝ)) :=
          Nat.mul_lt_mul_of_lt_of_lt hc_lt hr_lt
      _ = 2 ^ (Nat.clog 2 (c.natAbs + 1) + Nat.floor (δ * (L : ℝ))) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ Nat.floor (2 * δ * (L : ℝ)) := Nat.pow_le_pow_right (by decide) hfl_le
  exact hL₁ L hLL1 (c * r) hcr1 hcr_lt

end

end CollatzAnalytic.UnconditionalLinearDeltaSpectralGapBase

/- APAF Bioinformatics | UnconditionalLinearDeltaSpectralGapBase.lean | Approved | 2026-12-20 -/
