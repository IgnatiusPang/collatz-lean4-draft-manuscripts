/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzSynthesis.SubDoubleExpStepAbsorption

/-!
# `CollatzSynthesis.SubDoubleExpStationaryChi2`

Unconditional, non-closing Category `L-B` upgrade (`SB #726`;
`collatz_conjecture_closed = false`, `wall3_q1_closed = false`):
1. `twisted_liftDiffC_l1_subdouble_exp_decay`: direct log-domain absorption giving
   `exp(c₁ * p_deg^(5/2)) / (j + 1)^p_deg` (`c₁ = 243 * c₀ + 50`), retiring `40^9 + 205`.
2. `p3_a1_l1_and_nu_chi2_stretched_log_decay`: unconditional stretched-logarithmic decay
   `C * exp(-c_s * (log(M + 2))^(5/3))` for both Haar `L¹` step error and `ν_M`-weighted
   tangent `χ²` (exact `H_M * H_M⁻¹ = 1` cancellation) across all `3 ∤ c`.
3. `p3_a1_warm_gibbs_chi2_and_delta_stretched_log_decay`: unconditional stretched-logarithmic
   decay for `warmGibbsChi2` (`β ≥ 0, B > 0`) and `gibbsDelta` (`0 < β < q₀`, given uniform
   `gibbsZ ≤ C₀`), plus the exact conditional reduction of untruncated `E_Haar[χ²_M]` to
   `Haar(coldSet 3 c 1 M B)`.
4. Exact untruncated-`E_Haar[χ²_M]` foil/scope-limit witness and non-vacuity witnesses,
   bundled into `subdoubleexp_prop117_and_stationary_chi2_core`.

Zero `MeasureTheory`, zero `sorryAx`, zero `native_decide`, zero `maxHeartbeats`,
and zero direct legacy hub imports (`#613`/`#614`/`#689`).
-/

namespace CollatzSynthesis.SubDoubleExpStationaryChi2

noncomputable section

open scoped BigOperators Classical
open Complex Real CollatzLean CollatzAnalytic CollatzSynthesis
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovAllAlphaTreeDoublingBase
open CollatzAnalytic.KrasikovMultistepTreeDoublingAndWarmGibbsBase
open CollatzAnalytic.KrasikovMultistepTreeDoublingAndWarmGibbsCore
open CollatzAnalytic.KrasikovOperatorL2SandwichAndDoobKLConvergenceCore
open CollatzAnalytic.KrasikovUltrametricTreeDoublingAndConvexDominationBase
open CollatzSynthesis.Tier3BClosure
open CollatzSynthesis.SubDoubleExpStepAbsorption

/-- Direct log-domain absorption for twisted `liftDiffC` step differences:
`c₁ = 243 * c₀ + 50`, completely removing `DoubleExpStationaryLp.lean`'s `40^9 + 205` floor. -/
theorem twisted_liftDiffC_l1_subdouble_exp_decay (hdec : SubDoubleExpTwistedFourierDecay) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ p_deg : ℕ, 1 ≤ p_deg → ∀ (θ : ℝ) (j : ℕ),
      ∑ w : ZMod (3 ^ (j + 1)),
        ‖syrTwistedDist (j + 1) θ w -
          (1 / 3 : ℂ) * twistedStepChar θ *
            syrTwistedDist j θ (projMod3Pow (j + 1) j (Nat.le_succ j) w)‖ ≤
        Real.exp (c₁ * (p_deg : ℝ) ^ ((5 : ℝ) / 2)) / (((j + 1 : ℕ) : ℝ) ^ p_deg) :=
  twisted_liftDiffC_l1_subdouble_exp_decay_aux hdec

/-- **Headline Theorem 5 (`p3_a1_l1_and_nu_chi2_stretched_log_decay`):**
Unconditional stretched-logarithmic decay `C * exp(-c_s * (log(M + 2))^(5/3))` for both
the Haar `L¹` step error and `ν_M`-weighted tangent `χ²` across all `3 ∤ c`. -/
theorem p3_a1_l1_and_nu_chi2_stretched_log_decay {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) :
    ∃ C c_s : ℝ, 0 < C ∧ 0 < c_s ∧ ∀ M : ℕ,
      (∑ x₀ ∈ coprimeModP 3 (1 + M), ∑ j ∈ Finset.range 3,
        |statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) -
          statSyracuseDensity 3 c 1 M x₀|) /
        ((coprimeModP 3 (1 + (M + 1))).card : ℝ) ≤
        C * Real.exp (-c_s * (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3)) ∧
      (∑ x₀ ∈ coprimeModP 3 (1 + M),
        statSyracuseDensity 3 c 1 M x₀ * tangentChi2 3 c 1 M x₀) /
        ((coprimeModP 3 (1 + M)).card : ℝ) ≤
        (5 / 7 : ℝ) * C * Real.exp (-c_s * (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3)) := by
  obtain ⟨c₁, hc1_pos, hl1⟩ := sde_p3_step_l1_subde
  obtain ⟨C, c_s, hC_pos, hc_s_pos, hsaddle⟩ := sde_saddle_bound hc1_pos
  have hp : Nat.Prime 3 := by decide
  refine ⟨C, c_s, hC_pos, hc_s_pos, fun M => ?_⟩
  have h1 : (∑ x₀ ∈ coprimeModP 3 (1 + M), ∑ j ∈ Finset.range 3,
        |statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) -
          statSyracuseDensity 3 c 1 M x₀|) /
        ((coprimeModP 3 (1 + (M + 1))).card : ℝ) ≤
      C * Real.exp (-c_s * (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3)) :=
    hsaddle M _ (fun p_deg hp1 => hl1 p_deg hp1 hc M)
  have h2 : (∑ x₀ ∈ coprimeModP 3 (1 + M),
        statSyracuseDensity 3 c 1 M x₀ * tangentChi2 3 c 1 M x₀) /
        ((coprimeModP 3 (1 + M)).card : ℝ) ≤
      (5 / 7 : ℝ) * ((∑ x₀ ∈ coprimeModP 3 (1 + M), ∑ j ∈ Finset.range 3,
        |statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) -
          statSyracuseDensity 3 c 1 M x₀|) /
        ((coprimeModP 3 (1 + (M + 1))).card : ℝ)) := by
    have hpt : ∀ x₀ ∈ coprimeModP 3 (1 + M),
        statSyracuseDensity 3 c 1 M x₀ * tangentChi2 3 c 1 M x₀ ≤
          (5 / 7 : ℝ) * ((∑ j ∈ Finset.range 3,
            |statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) -
              statSyracuseDensity 3 c 1 M x₀|) / 3) := fun x₀ hx₀ => by
      have hx_pos := statSyracuseDensity_three_one_pos hc hx₀
      have hb := mul_le_mul_of_nonneg_left (sde_tangentChi2_bounds hc M x₀ hx₀).1 hx_pos.le
      refine hb.trans_eq ?_
      rw [← mul_assoc, ← mul_assoc, mul_comm (statSyracuseDensity 3 c 1 M x₀) (5 / 7 : ℝ),
        mul_assoc (5 / 7 : ℝ), mul_inv_cancel₀ hx_pos.ne', mul_one]
    have hs := div_le_div_of_nonneg_right (Finset.sum_le_sum hpt)
      (Nat.cast_nonneg (coprimeModP 3 (1 + M)).card)
    rw [← Finset.mul_sum, ← Finset.sum_div, mul_div_assoc, div_div,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      ← coprimeModP_card_succ_eq hp (by omega : 1 ≤ 1 + M),
      show 1 + M + 1 = 1 + (M + 1) by omega] at hs
    exact hs
  exact ⟨h1, h2.trans ((mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq (by ring))⟩

private lemma sde_gibbsZ_ge_one {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) (M : ℕ) {β : ℝ} (hβ : 0 < β) :
    1 ≤ gibbsZ 3 c 1 M β := by
  have hp : Nat.Prime 3 := by decide
  have hcard_pos : (0 : ℝ) < ((coprimeModP 3 (1 + M)).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp (by omega : 1 ≤ 1 + M)).card_pos
  have hj := (statSyracuseDensity_convex_domination_family.2.1 β hβ).map_sum_le
    (t := coprimeModP 3 (1 + M)) (w := fun _ => ((coprimeModP 3 (1 + M)).card : ℝ)⁻¹)
    (p := statSyracuseDensity 3 c 1 M) (fun _ _ => inv_nonneg.mpr hcard_pos.le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'])
    (fun r hr => statSyracuseDensity_three_one_pos hc hr)
  simp only [smul_eq_mul, inv_mul_eq_div] at hj
  rw [← Finset.sum_div, statSyracuseDensity_avg_eq_one hp (by decide) hc one_pos M,
    div_self hcard_pos.ne', Real.one_rpow] at hj
  unfold gibbsZ; rwa [Finset.sum_div]

/-- **Headline Theorem 6 (`p3_a1_warm_gibbs_chi2_and_delta_stretched_log_decay`):**
Unconditional stretched-logarithmic decay for `warmGibbsChi2` (`β ≥ 0, B > 0`) and
`gibbsDelta` (`0 < β < q₀`, given uniform `gibbsZ ≤ C₀`), plus the exact conditional
reduction of untruncated `E_Haar[χ²_M]` to `Haar(coldSet 3 c 1 M B)`. -/
theorem p3_a1_warm_gibbs_chi2_and_delta_stretched_log_decay {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) :
    (∀ β B : ℝ, 0 ≤ β → 0 < B → ∃ C c_s : ℝ, 0 < C ∧ 0 < c_s ∧ ∀ M : ℕ, 1 ≤ M →
      warmGibbsChi2 3 c 1 M β B ≤
        C * Real.exp (-c_s * (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3))) ∧
    (∀ β q₀ C₀ : ℝ, 0 < β → β < q₀ → 0 < C₀ →
      (∀ M : ℕ, 1 ≤ M → gibbsZ 3 c 1 M q₀ ≤ C₀) →
      ∃ C c_s : ℝ, 0 < C ∧ 0 < c_s ∧ ∀ M : ℕ, 1 ≤ M →
        gibbsDelta 3 c 1 M β ≤
          C * Real.exp (-c_s * (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3))) ∧
    (∀ B : ℝ, 0 < B → ∃ C c_s : ℝ, 0 < C ∧ 0 < c_s ∧ ∀ M : ℕ, 1 ≤ M →
      (∑ x₀ ∈ coprimeModP 3 (1 + M), tangentChi2 3 c 1 M x₀) /
        ((coprimeModP 3 (1 + M)).card : ℝ) ≤
        C * Real.exp (-c_s * (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3)) +
        (25 / 49 : ℝ) * ((coldSet 3 c 1 M B).card : ℝ) / ((coprimeModP 3 (1 + M)).card : ℝ)) := by
  have hp : Nat.Prime 3 := by decide
  obtain ⟨C_l1, c_s0, hCl1_pos, hc_s0_pos, hl1_all⟩ := p3_a1_l1_and_nu_chi2_stretched_log_decay hc
  have hwarm_pt : ∀ (M : ℕ) (β B : ℝ), 0 ≤ β → 0 < B →
      warmGibbsChi2 3 c 1 M β B ≤
        (5 / 7 : ℝ) * C_l1 *
          Real.exp (B * (β + 1) * Real.log ((M + 2 : ℕ) : ℝ) -
            c_s0 * (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3)) := by
    intro M β B hβ hB
    have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    have hcard_pos : (0 : ℝ) < ((coprimeModP 3 (1 + M)).card : ℝ) := by
      exact_mod_cast (coprimeModP_nonempty hp (by omega : 1 ≤ 1 + M)).card_pos
    have hterm : ∀ x₀ ∈ warmSet 3 c 1 M B,
        (statSyracuseDensity 3 c 1 M x₀) ^ (-β) * tangentChi2 3 c 1 M x₀ ≤
          (5 / 7 : ℝ) * ((M + 1 : ℕ) : ℝ) ^ (B * (β + 1)) *
            ((∑ j ∈ Finset.range 3, |statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) -
              statSyracuseDensity 3 c 1 M x₀|) / 3) := fun x₀ hx₀ => by
      rcases Finset.mem_filter.mp hx₀ with ⟨hrm, hge⟩
      have hx_pos := statSyracuseDensity_three_one_pos hc hrm
      have hpow_le : (statSyracuseDensity 3 c 1 M x₀) ^ (-β) * (statSyracuseDensity 3 c 1 M x₀)⁻¹ ≤
          ((M + 1 : ℕ) : ℝ) ^ (B * (β + 1)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hx_pos, show -β + -1 = -(β + 1) by ring]
        exact (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hM1_pos _) hge (by linarith)).trans_eq
          (by rw [← Real.rpow_mul hM1_pos.le]; congr 1; ring)
      calc (statSyracuseDensity 3 c 1 M x₀) ^ (-β) * tangentChi2 3 c 1 M x₀
          ≤ (statSyracuseDensity 3 c 1 M x₀) ^ (-β) *
              ((5 / 7 : ℝ) * (statSyracuseDensity 3 c 1 M x₀)⁻¹ *
                ((∑ j ∈ Finset.range 3, |statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) -
                  statSyracuseDensity 3 c 1 M x₀|) / 3)) :=
              mul_le_mul_of_nonneg_left (sde_tangentChi2_bounds hc M x₀ hrm).1 (Real.rpow_nonneg hx_pos.le _)
        _ = (5 / 7 : ℝ) * ((statSyracuseDensity 3 c 1 M x₀) ^ (-β) * (statSyracuseDensity 3 c 1 M x₀)⁻¹) *
              ((∑ j ∈ Finset.range 3, |statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) -
                statSyracuseDensity 3 c 1 M x₀|) / 3) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num))
              (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))
    have hs : warmGibbsChi2 3 c 1 M β B ≤
        (5 / 7 : ℝ) * ((M + 1 : ℕ) : ℝ) ^ (B * (β + 1)) *
          (C_l1 * Real.exp (-c_s0 * (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3))) := by
      unfold warmGibbsChi2
      refine (div_le_div_of_nonneg_right ((Finset.sum_le_sum hterm).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity))
        hcard_pos.le).trans ?_
      rw [← Finset.mul_sum, ← Finset.sum_div, mul_div_assoc, div_div,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        ← coprimeModP_card_succ_eq hp (by omega : 1 ≤ 1 + M),
        show 1 + M + 1 = 1 + (M + 1) by omega]
      exact mul_le_mul_of_nonneg_left (hl1_all M).1 (by positivity)
    have hpow_exp : ((M + 1 : ℕ) : ℝ) ^ (B * (β + 1)) ≤
        Real.exp (B * (β + 1) * Real.log ((M + 2 : ℕ) : ℝ)) := by
      rw [Real.rpow_def_of_pos hM1_pos]
      refine Real.exp_le_exp.mpr ?_
      rw [mul_comm (Real.log _)]
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log hM1_pos (by exact_mod_cast (by omega : M + 1 ≤ M + 2)))
        (mul_nonneg hB.le (by linarith))
    calc _ ≤ (5 / 7 : ℝ) * Real.exp (B * (β + 1) * Real.log ((M + 2 : ℕ) : ℝ)) *
            (C_l1 * Real.exp (-c_s0 * (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3))) := by
          exact hs.trans (by gcongr)
      _ = (5 / 7 : ℝ) * C_l1 *
            Real.exp (B * (β + 1) * Real.log ((M + 2 : ℕ) : ℝ) -
              c_s0 * (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3)) := by
          rw [Real.exp_sub, show -c_s0 * (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3) =
            -(c_s0 * (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3)) by ring, Real.exp_neg, div_eq_mul_inv]
          ring
  have hwarm_fixed : ∀ β B : ℝ, 0 ≤ β → 0 < B → ∃ C c_s : ℝ, 0 < C ∧ 0 < c_s ∧ ∀ M : ℕ, 1 ≤ M →
      warmGibbsChi2 3 c 1 M β B ≤
        C * Real.exp (-c_s * (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3)) := by
    intro β B hβ hB
    let u_cut : ℝ := (2 * B * (β + 1) / c_s0) ^ ((3 : ℝ) / 2)
    let C : ℝ := (5 / 7 : ℝ) * C_l1 * Real.exp (B * (β + 1) * u_cut)
    refine ⟨C, c_s0 / 2, by dsimp [C]; positivity, by positivity, fun M _ => ?_⟩
    let u : ℝ := Real.log ((M + 2 : ℕ) : ℝ)
    have hu_nn : 0 ≤ u := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M + 2))
    refine (hwarm_pt M β B hβ hB).trans ?_
    by_cases hu_ge : u_cut ≤ u
    · have hu23 : 2 * B * (β + 1) / c_s0 ≤ u ^ ((2 : ℝ) / 3) := by
        calc 2 * B * (β + 1) / c_s0 = u_cut ^ ((2 : ℝ) / 3) := by
              dsimp [u_cut]; rw [← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ u ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hu_ge (by norm_num)
      have hmul : B * (β + 1) * u ≤ (c_s0 / 2) * u ^ ((5 : ℝ) / 3) := by
        have h1 : 2 * B * (β + 1) ≤ c_s0 * u ^ ((2 : ℝ) / 3) :=
          ((div_le_iff₀ hc_s0_pos).mp hu23).trans_eq (mul_comm _ _)
        have h2 := mul_le_mul_of_nonneg_right h1 hu_nn
        have h53 : u ^ ((2 : ℝ) / 3) * u = u ^ ((5 : ℝ) / 3) := by
          by_cases hu0 : u = 0
          · rw [hu0]; simp
          · rw [← Real.rpow_add_one hu0]; congr 1; norm_num
        rw [mul_assoc c_s0, h53] at h2; linarith
      calc (5 / 7 : ℝ) * C_l1 * Real.exp (B * (β + 1) * u - c_s0 * u ^ ((5 : ℝ) / 3))
          ≤ (5 / 7 : ℝ) * C_l1 * Real.exp (-(c_s0 / 2) * u ^ ((5 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
        _ ≤ C * Real.exp (-(c_s0 / 2) * u ^ ((5 : ℝ) / 3)) := by
            dsimp [C]; exact mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))) (Real.exp_pos _).le
    · have hu_lt : u < u_cut := lt_of_not_ge hu_ge
      calc (5 / 7 : ℝ) * C_l1 * Real.exp (B * (β + 1) * u - c_s0 * u ^ ((5 : ℝ) / 3))
          ≤ (5 / 7 : ℝ) * C_l1 * Real.exp (B * (β + 1) * u_cut - (c_s0 / 2) * u ^ ((5 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
              have h1 : B * (β + 1) * u ≤ B * (β + 1) * u_cut :=
                mul_le_mul_of_nonneg_left hu_lt.le (mul_nonneg hB.le (by linarith))
              have h2 : 0 ≤ (c_s0 / 2) * u ^ ((5 : ℝ) / 3) :=
                mul_nonneg (by positivity) (Real.rpow_nonneg hu_nn _)
              linarith)) (by positivity)
        _ = C * Real.exp (-(c_s0 / 2) * u ^ ((5 : ℝ) / 3)) := by
            dsimp [C]
            rw [Real.exp_sub, div_eq_mul_inv,
              show -(c_s0 / 2) * u ^ ((5 : ℝ) / 3) = -(c_s0 / 2 * u ^ ((5 : ℝ) / 3)) by ring,
              Real.exp_neg]
            ring
  refine ⟨hwarm_fixed, ?_, ?_⟩
  · intro β q₀ C₀ hβ hβq hC₀ hZ0
    let κ : ℝ := (2 / 7 : ℝ) ^ (-(β + 2)) * (β * (β + 1) / 2)
    let c_s' : ℝ := min (c_s0 / 2) (c_s0 * (q₀ - β) / (4 * (β + 1)))
    have hc_s'_pos : 0 < c_s' := lt_min (by positivity) (div_pos (mul_pos hc_s0_pos (sub_pos.mpr hβq)) (by positivity))
    refine ⟨κ * ((5 / 7 : ℝ) * C_l1 + C₀), c_s', by dsimp [κ]; positivity, hc_s'_pos, fun M hM => ?_⟩
    let u : ℝ := Real.log ((M + 2 : ℕ) : ℝ)
    have hu_pos : 0 < u := Real.log_pos (by exact_mod_cast (by omega : 1 < M + 2))
    let B_M : ℝ := (c_s0 / (2 * (β + 1))) * u ^ ((2 : ℝ) / 3)
    have hBM_pos : 0 < B_M := by dsimp [B_M]; positivity
    have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    have hwarm_M : warmGibbsChi2 3 c 1 M β B_M ≤
        (5 / 7 : ℝ) * C_l1 * Real.exp (-c_s' * u ^ ((5 : ℝ) / 3)) := by
      have hBM_u : B_M * (β + 1) * u = (c_s0 / 2) * u ^ ((5 : ℝ) / 3) := by
        dsimp [B_M]
        rw [show c_s0 / (2 * (β + 1)) * u ^ ((2 : ℝ) / 3) * (β + 1) * u =
          (c_s0 / 2) * (u ^ ((2 : ℝ) / 3) * u) by field_simp [show β + 1 ≠ 0 by linarith],
          ← Real.rpow_add_one hu_pos.ne']
        congr 1; norm_num
      have hsub : B_M * (β + 1) * u - c_s0 * u ^ ((5 : ℝ) / 3) ≤ -c_s' * u ^ ((5 : ℝ) / 3) := by
        rw [hBM_u]
        have := min_le_left (c_s0 / 2) (c_s0 * (q₀ - β) / (4 * (β + 1)))
        nlinarith [Real.rpow_pos_of_pos hu_pos ((5 : ℝ) / 3)]
      exact (hwarm_pt M β B_M hβ.le hBM_pos).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsub) (by positivity))
    have hcold_M : coldGibbsChi2 3 c 1 M β B_M ≤
        C₀ * Real.exp (-c_s' * u ^ ((5 : ℝ) / 3)) := by
      have hlog_half : u / 2 ≤ Real.log ((M + 1 : ℕ) : ℝ) := by
        have hsq : ((M + 2 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := by
          exact_mod_cast (by nlinarith : M + 2 ≤ (M + 1) ^ 2)
        have hl := Real.log_le_log (by positivity) hsq
        rw [Real.log_pow] at hl; dsimp [u]; push_cast at hl ⊢; linarith
      have hBM_exp : ((M + 1 : ℕ) : ℝ) ^ (-B_M * (q₀ - β)) ≤
          Real.exp (-c_s' * u ^ ((5 : ℝ) / 3)) := by
        rw [Real.rpow_def_of_pos hM1_pos]; refine Real.exp_le_exp.mpr ?_
        have h1 : B_M * (q₀ - β) * (u / 2) =
            (c_s0 * (q₀ - β) / (4 * (β + 1))) * u ^ ((5 : ℝ) / 3) := by
          dsimp [B_M]
          rw [show c_s0 / (2 * (β + 1)) * u ^ ((2 : ℝ) / 3) * (q₀ - β) * (u / 2) =
            (c_s0 * (q₀ - β) / (4 * (β + 1))) * (u ^ ((2 : ℝ) / 3) * u) by
              field_simp [show β + 1 ≠ 0 by linarith]; ring,
            ← Real.rpow_add_one hu_pos.ne']
          congr 1; norm_num
        have h2 := mul_le_mul_of_nonneg_left hlog_half (mul_nonneg hBM_pos.le (sub_pos.mpr hβq).le)
        have h3 := min_le_right (c_s0 / 2) (c_s0 * (q₀ - β) / (4 * (β + 1)))
        nlinarith [Real.rpow_pos_of_pos hu_pos ((5 : ℝ) / 3)]
      unfold coldGibbsChi2
      have hterm : ∀ x₀ ∈ coldSet 3 c 1 M B_M,
          (statSyracuseDensity 3 c 1 M x₀) ^ (-β) * tangentChi2 3 c 1 M x₀ ≤
            ((M + 1 : ℕ) : ℝ) ^ (-B_M * (q₀ - β)) * (statSyracuseDensity 3 c 1 M x₀) ^ (-q₀) := by
        intro x₀ hx₀; rcases Finset.mem_filter.mp hx₀ with ⟨hrm, hlt⟩
        have hx_pos := statSyracuseDensity_three_one_pos hc hrm
        have hch1 : tangentChi2 3 c 1 M x₀ ≤ 1 := (sde_tangentChi2_bounds hc M x₀ hrm).2.trans (by norm_num)
        calc (statSyracuseDensity 3 c 1 M x₀) ^ (-β) * tangentChi2 3 c 1 M x₀
            ≤ (statSyracuseDensity 3 c 1 M x₀) ^ (q₀ - β) * (statSyracuseDensity 3 c 1 M x₀) ^ (-q₀) := by
              have : (statSyracuseDensity 3 c 1 M x₀) ^ (-β) =
                (statSyracuseDensity 3 c 1 M x₀) ^ (q₀ - β) * (statSyracuseDensity 3 c 1 M x₀) ^ (-q₀) := by
                rw [← Real.rpow_add hx_pos]; congr 1; ring
              rw [← this]; nlinarith [Real.rpow_pos_of_pos hx_pos (-β), hch1]
          _ ≤ (((M + 1 : ℕ) : ℝ) ^ (-B_M)) ^ (q₀ - β) * (statSyracuseDensity 3 c 1 M x₀) ^ (-q₀) :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx_pos.le hlt.le (sub_pos.mpr hβq).le)
                (Real.rpow_nonneg hx_pos.le _)
          _ = ((M + 1 : ℕ) : ℝ) ^ (-B_M * (q₀ - β)) * (statSyracuseDensity 3 c 1 M x₀) ^ (-q₀) := by
              rw [← Real.rpow_mul hM1_pos.le]
      have hs := (Finset.sum_le_sum hterm).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ hr _ =>
          mul_nonneg (Real.rpow_nonneg hM1_pos.le _) (Real.rpow_nonneg (statSyracuseDensity_three_one_pos hc hr).le _))
      rw [← Finset.mul_sum] at hs
      calc _ ≤ ((M + 1 : ℕ) : ℝ) ^ (-B_M * (q₀ - β)) * gibbsZ 3 c 1 M q₀ := by
              unfold gibbsZ; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)
        _ ≤ Real.exp (-c_s' * u ^ ((5 : ℝ) / 3)) * C₀ :=
            mul_le_mul hBM_exp (hZ0 M hM) (by
              unfold gibbsZ; exact div_nonneg (Finset.sum_nonneg fun _ hr =>
                Real.rpow_nonneg (statSyracuseDensity_three_one_pos hc hr).le _) (Nat.cast_nonneg _))
              (Real.exp_pos _).le
        _ = C₀ * Real.exp (-c_s' * u ^ ((5 : ℝ) / 3)) := mul_comm _ _
    have hZ_ge1 := sde_gibbsZ_ge_one hc M hβ
    have hsplit : gibbsZ 3 c 1 M β * vTilted 3 c 1 M β =
        warmGibbsChi2 3 c 1 M β B_M + coldGibbsChi2 3 c 1 M β B_M := by
      unfold vTilted warmGibbsChi2 coldGibbsChi2 warmSet coldSet
      rw [mul_div_cancel₀ _ (by linarith), ← add_div]; congr 1
      rw [← Finset.sum_filter_add_sum_filter_not (coprimeModP 3 (1 + M))
        (fun x₀ => ((M + 1 : ℕ) : ℝ) ^ (-B_M) ≤ statSyracuseDensity 3 c 1 M x₀)]
      congr 1; congr 1; ext x₀; simp [not_le]
    have hv_nn : 0 ≤ vTilted 3 c 1 M β := div_nonneg (div_nonneg (Finset.sum_nonneg fun x₀ hx₀ =>
      mul_nonneg (Real.rpow_nonneg (statSyracuseDensity_three_one_pos hc hx₀).le _)
        (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)))
      (Nat.cast_nonneg _)) (by linarith)
    have hv_bd : vTilted 3 c 1 M β ≤
        ((5 / 7 : ℝ) * C_l1 + C₀) * Real.exp (-c_s' * u ^ ((5 : ℝ) / 3)) := by
      have hp_sum : gibbsZ 3 c 1 M β * vTilted 3 c 1 M β ≤
          ((5 / 7 : ℝ) * C_l1 + C₀) * Real.exp (-c_s' * u ^ ((5 : ℝ) / 3)) := by
        rw [hsplit]; linarith
      nlinarith
    exact ((gibbs_delta_taylor_tree_doubling_sandwich (p := 3) (M := M) (c := c) (α := 1) (β := β)
      (c_lo := 2 / 7) (c_hi := 11 / 7) hp (by decide) hc one_pos hβ (by norm_num)
      (fun r hr => statSyracuseDensity_three_one_pos hc hr)
      (fun r hr => by simpa [show 1 + (M + 1) = 1 + M + 1 by omega] using
        statSyracuseDensity_three_one_tree_doubling_sandwich hc M r hr)).2).trans
      ((mul_le_mul_of_nonneg_left hv_bd (by positivity)).trans_eq (by ring))
  · intro B hB
    obtain ⟨C, c_s, hC_pos, hc_s_pos, hwb⟩ := hwarm_fixed 0 B le_rfl hB
    refine ⟨C, c_s, hC_pos, hc_s_pos, fun M hM => ?_⟩
    have hsplit : ∑ x₀ ∈ coprimeModP 3 (1 + M), tangentChi2 3 c 1 M x₀ =
        (∑ x₀ ∈ warmSet 3 c 1 M B, tangentChi2 3 c 1 M x₀) +
        (∑ x₀ ∈ coldSet 3 c 1 M B, tangentChi2 3 c 1 M x₀) := by
      unfold warmSet coldSet
      rw [← Finset.sum_filter_add_sum_filter_not (coprimeModP 3 (1 + M))
        (fun x₀ => ((M + 1 : ℕ) : ℝ) ^ (-B) ≤ statSyracuseDensity 3 c 1 M x₀)]
      congr 1; congr 1; ext x₀; simp [not_le]
    rw [hsplit, add_div]
    have h1 : (∑ x₀ ∈ warmSet 3 c 1 M B, tangentChi2 3 c 1 M x₀) /
        ((coprimeModP 3 (1 + M)).card : ℝ) = warmGibbsChi2 3 c 1 M 0 B := by
      unfold warmGibbsChi2; simp
    have h2 : (∑ x₀ ∈ coldSet 3 c 1 M B, tangentChi2 3 c 1 M x₀) /
        ((coprimeModP 3 (1 + M)).card : ℝ) ≤
        (25 / 49 : ℝ) * ((coldSet 3 c 1 M B).card : ℝ) / ((coprimeModP 3 (1 + M)).card : ℝ) := by
      have hs : ∑ x₀ ∈ coldSet 3 c 1 M B, tangentChi2 3 c 1 M x₀ ≤
          ∑ _x₀ ∈ coldSet 3 c 1 M B, (25 / 49 : ℝ) :=
        Finset.sum_le_sum fun x₀ hx₀ => (sde_tangentChi2_bounds hc M x₀ (Finset.mem_filter.mp hx₀).1).2
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hs
      exact div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)
    rw [h1]; exact add_le_add (hwb M hM) h2

/-! ## Exact Untruncated-`E_Haar[χ²_M]` Foil Witness & Non-Vacuity Witnesses -/

/-- Exact 6-residue foil proving that exact Haar mean `1`, exact fiber conservation,
and the `SB #669` `[2/7, 11/7]` Tree-Doubling sandwich do **not** bound untruncated
`E_Haar[χ²_M]` from `E_Haar[|H_{M+1} - H_M|]` or `E_{ν_M}[χ²_M]` alone. -/
theorem untruncated_haar_chi2_foil_witness (ε : ℝ) (hε0 : 0 < ε) (_hε1 : ε < 1) :
    let h : Fin 6 → ℝ := fun i => if i = 0 then ε else (6 - ε) / 5
    let r : Fin 6 → Fin 3 → ℝ := fun i j =>
      if i = 0 then
        match j with
        | ⟨0, _⟩ => 2 / 7
        | ⟨1, _⟩ => 10 / 7
        | ⟨2, _⟩ => 9 / 7
      else 1
    let chi2 : Fin 6 → ℝ := fun i => (∑ j : Fin 3, (r i j - 1) ^ 2) / 3
    let e_haar_l1 : ℝ := (∑ i : Fin 6, (∑ j : Fin 3, |h i * (r i j - 1)|) / 3) / 6
    let e_nu_chi2 : ℝ := (∑ i : Fin 6, h i * chi2 i) / 6
    let e_haar_chi2 : ℝ := (∑ i : Fin 6, chi2 i) / 6
    (∑ i : Fin 6, h i) / 6 = 1 ∧
    (∀ i : Fin 6, (∑ j : Fin 3, h i * r i j) / 3 = h i) ∧
    (∀ i : Fin 6, ∀ j : Fin 3, (2 / 7 : ℝ) ≤ r i j ∧ r i j ≤ 11 / 7) ∧
    e_haar_l1 = (5 / 63 : ℝ) * ε ∧
    e_nu_chi2 = (19 / 441 : ℝ) * ε ∧
    e_haar_chi2 = (19 / 441 : ℝ) := by
  intro h r chi2 e_haar_l1 e_nu_chi2 e_haar_chi2
  have hmean : (∑ i : Fin 6, h i) / 6 = 1 := by simp [Fin.sum_univ_six, h]; ring
  have hcons : ∀ i : Fin 6, (∑ j : Fin 3, h i * r i j) / 3 = h i := by
    intro i; fin_cases i <;> simp [Fin.sum_univ_three, h, r]
    ring
  have hsb : ∀ i : Fin 6, ∀ j : Fin 3, (2 / 7 : ℝ) ≤ r i j ∧ r i j ≤ 11 / 7 := by
    intro i j; fin_cases i <;> fin_cases j <;> (simp [r]; norm_num)
  have hl1 : e_haar_l1 = (5 / 63 : ℝ) * ε := by
    simp [e_haar_l1, Fin.sum_univ_six, Fin.sum_univ_three, h, r, abs_of_pos hε0]; ring
  have hnu : e_nu_chi2 = (19 / 441 : ℝ) * ε := by
    simp [e_nu_chi2, chi2, Fin.sum_univ_six, Fin.sum_univ_three, h, r]; ring
  have hhaar : e_haar_chi2 = (19 / 441 : ℝ) := by
    simp [e_haar_chi2, chi2, Fin.sum_univ_six, Fin.sum_univ_three, r]; norm_num
  exact ⟨hmean, hcons, hsb, hl1, hnu, hhaar⟩

/-- Explicit non-vacuity and scope-limit witness for `c = 1`, `c = -1`, `c = 5`, plus the
arbitrarily-small-`ε` separation of untruncated `E_Haar[χ²]` from `L¹` and `E_ν[χ²]`. -/
theorem subdoubleexp_nonvacuity_and_scope_witness :
    (¬ ((3 : ℤ) ∣ 1) ∧ ¬ ((3 : ℤ) ∣ (-1)) ∧ ¬ ((3 : ℤ) ∣ 5)) ∧
    (∃ C c_s : ℝ, 0 < C ∧ 0 < c_s ∧ ∀ M : ℕ,
      (∑ x₀ ∈ coprimeModP 3 (1 + M), ∑ j ∈ Finset.range 3,
        |statSyracuseDensity 3 1 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) -
          statSyracuseDensity 3 1 1 M x₀|) /
        ((coprimeModP 3 (1 + (M + 1))).card : ℝ) ≤
        C * Real.exp (-c_s * (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3)) ∧
      (∑ x₀ ∈ coprimeModP 3 (1 + M),
        statSyracuseDensity 3 1 1 M x₀ * tangentChi2 3 1 1 M x₀) /
        ((coprimeModP 3 (1 + M)).card : ℝ) ≤
        (5 / 7 : ℝ) * C * Real.exp (-c_s * (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3))) ∧
    (∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      (5 / 63 : ℝ) * ε < δ ∧ (19 / 441 : ℝ) * ε < δ) := by
  refine ⟨⟨by decide, by decide, by decide⟩,
    p3_a1_l1_and_nu_chi2_stretched_log_decay (c := 1) (by decide), ?_⟩
  intro δ hδ
  refine ⟨min (1 / 2) δ, lt_min (by norm_num) hδ, lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_, ?_⟩
  · have := min_le_right (1 / 2 : ℝ) δ; linarith
  · have := min_le_right (1 / 2 : ℝ) δ; linarith

/-- **Principal bundled declaration (`SB #726`):**
Sub-doubly-exponential twisted Proposition 1.17 (`exp(c₀ A^(5/2))`), slack-free
`L¹` step absorption (`c₁ = 243 c₀ + 50`, retiring `40^9 + 205`), unconditional
stretched-logarithmic decay `C exp(-c_s (log(M + 2))^(5/3))` for `E_Haar[|H_{M+1} - H_M|]`,
`E_{ν_M}[χ²_M]`, `warmGibbsChi2` (`β ≥ 0, B > 0`), and `gibbsDelta` (`0 < β < q₀`),
and exact conditional reduction of untruncated `E_Haar[χ²_M]` to `Haar(coldSet)`.

Scope limit: `collatz_conjecture_closed = false`, `wall3_q1_closed = false`. -/
theorem subdoubleexp_prop117_and_stationary_chi2_core :
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ A : ℕ, 1 ≤ A → ∀ N m : ℕ, 1 ≤ N →
      m ≤ N → N - m ≤ stageK N ((Nat.log 2 N) / 16) →
      ∀ ξ : ZMod (3 ^ N), ¬ 3 ∣ ξ.val → ∀ θ : ℝ,
        ‖syracTwistedCharAt θ N m ξ‖ ≤
          Real.exp (c₀ * (A : ℝ) ^ ((5 : ℝ) / 2)) * (N : ℝ) ^ (-(A : ℝ))) ∧
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ p_deg : ℕ, 1 ≤ p_deg → ∀ (θ : ℝ) (j : ℕ),
      ∑ w : ZMod (3 ^ (j + 1)),
        ‖syrTwistedDist (j + 1) θ w -
          (1 / 3 : ℂ) * twistedStepChar θ *
            syrTwistedDist j θ (projMod3Pow (j + 1) j (Nat.le_succ j) w)‖ ≤
        Real.exp (c₁ * (p_deg : ℝ) ^ ((5 : ℝ) / 2)) / (((j + 1 : ℕ) : ℝ) ^ p_deg)) ∧
    (∀ {c : ℤ}, ¬ ((3 : ℤ) ∣ c) →
      ∃ C c_s : ℝ, 0 < C ∧ 0 < c_s ∧ ∀ M : ℕ,
        (∑ x₀ ∈ coprimeModP 3 (1 + M), ∑ j ∈ Finset.range 3,
          |statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) -
            statSyracuseDensity 3 c 1 M x₀|) /
          ((coprimeModP 3 (1 + (M + 1))).card : ℝ) ≤
          C * Real.exp (-c_s * (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3)) ∧
        (∑ x₀ ∈ coprimeModP 3 (1 + M),
          statSyracuseDensity 3 c 1 M x₀ * tangentChi2 3 c 1 M x₀) /
          ((coprimeModP 3 (1 + M)).card : ℝ) ≤
          (5 / 7 : ℝ) * C * Real.exp (-c_s * (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3))) ∧
    (∀ {c : ℤ}, ¬ ((3 : ℤ) ∣ c) →
      (∀ β B : ℝ, 0 ≤ β → 0 < B → ∃ C c_s : ℝ, 0 < C ∧ 0 < c_s ∧ ∀ M : ℕ, 1 ≤ M →
        warmGibbsChi2 3 c 1 M β B ≤
          C * Real.exp (-c_s * (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3))) ∧
      (∀ β q₀ C₀ : ℝ, 0 < β → β < q₀ → 0 < C₀ →
        (∀ M : ℕ, 1 ≤ M → gibbsZ 3 c 1 M q₀ ≤ C₀) →
        ∃ C c_s : ℝ, 0 < C ∧ 0 < c_s ∧ ∀ M : ℕ, 1 ≤ M →
          gibbsDelta 3 c 1 M β ≤
            C * Real.exp (-c_s * (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3))) ∧
      (∀ B : ℝ, 0 < B → ∃ C c_s : ℝ, 0 < C ∧ 0 < c_s ∧ ∀ M : ℕ, 1 ≤ M →
        (∑ x₀ ∈ coprimeModP 3 (1 + M), tangentChi2 3 c 1 M x₀) /
          ((coprimeModP 3 (1 + M)).card : ℝ) ≤
          C * Real.exp (-c_s * (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3)) +
          (25 / 49 : ℝ) * ((coldSet 3 c 1 M B).card : ℝ) / ((coprimeModP 3 (1 + M)).card : ℝ))) :=
  ⟨by obtain ⟨c₀, hc₀, h⟩ := CollatzAnalytic.tao_twisted_proposition_1_17_subdouble_exp_subgap
      exact ⟨c₀, hc₀, fun A hA N m hN _hm hNm ξ hξ θ => h A hA N m hN hNm ξ hξ θ⟩,
   twisted_liftDiffC_l1_subdouble_exp_decay CollatzAnalytic.tao_twisted_proposition_1_17_subdouble_exp,
   fun hc => p3_a1_l1_and_nu_chi2_stretched_log_decay hc,
   fun hc => p3_a1_warm_gibbs_chi2_and_delta_stretched_log_decay hc⟩

end
end CollatzSynthesis.SubDoubleExpStationaryChi2

/- APAF Bioinformatics | SubDoubleExpStationaryChi2.lean | Approved | 2026-12-28 -/
