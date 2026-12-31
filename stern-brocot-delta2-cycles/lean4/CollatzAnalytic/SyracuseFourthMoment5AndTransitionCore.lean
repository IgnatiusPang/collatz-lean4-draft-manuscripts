/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseMinEntropy5TransitionBase
import CollatzAnalytic.SyracuseFiveFibreOscillationBase
import CollatzAnalytic.SyracuseFourthMoment5Base
import CollatzAnalytic.SyracusePrimitive5AliasingAndCosetBase
import CollatzAnalytic.SyracusePrimitive5PlancherelBase
import CollatzAnalytic.SyracuseFourthMomentBase
import CollatzAnalytic.TwinRootElementaryBoundsBase
import Mathlib.Tactic

/-!
# 5-Adic Syracuse Min-Entropy, Fourth Moment, and Fibre Oscillation Core (`SB #757`)

Unconditional, kernel-clean umbrella bundle uniting Wave 135 (`SB #757`):
1. **Pillar 1 (`SyracuseMinEntropy5TransitionBase`):** 5-adic min-entropy critical transition
   at `α_crit^(5) = log_2(5/4)`, subcritical contraction on `(0, 1/4]`, exact `r_k = -1/3 mod 5^k`
   fixed-point growth with `j = 4` feeder weight `256/625`, secondary `j = 1` fixed point
   `r = 5^(1+M) - 1`, supercritical blowup, and Fekete upper boundedness.
2. **Pillar 2 (`SyracuseFourthMoment5Base`):** exact finite-`M` primitive 5-adic fourth-moment
   identity matching `SB #756`'s aliasing factor `(2 + t - t^3 - 2t^4) / (2 Φ_5(t))`, strict
   fourth- and third-moment bounds, asymptotic limit `E_4(2^{-α})`, and pure-kernel rational
   `k_0 = 2` closure certificate at `α = 1/200`, `K_3 = 30`.
3. **Pillar 3 (`SyracuseFiveFibreOscillationBase`):** exact five-element fibre oscillation
   constant `2` (sharp at `(1, 1, 0, -1, -1)`), exact finite-`M` `k = 1` formula (`u = 8`
   termwise dominance across all 20 units mod 25), and universal all-`k` lower bound via
   `SB #755`'s polynomial `P_5(z) = 1 + z^7 + z^9 + z^{14}`.
4. **Multi-foil separation and concrete non-vacuity witnesses:** 10-point exponent chain
   `0 < 1/4 < α_crit^(5) < α_-^(5) < 1/2 < α_crit^(3) < s_*(5) < 1 < α_+^(5) < 2`, `p = 5` vs
   `p = 3` vs `p = 7` separation, exact `M = 1, r_2 = 8` density, feeder `r_0 = 6`, `u = 8`
   `k = 1` witness, `α = 1/200` certificate, and literal integer cycle foils.

Attribution: explicitly credits `rStation` `collatz_489` and `collatz_491` (`cassian_mahler`)
for the prose `5x + 1` Kontorovich-Lagarias lower exponent `≥ s_*(5)`.
Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`.
-/

namespace CollatzAnalytic

open Finset Filter Topology
open scoped BigOperators
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.TwinRootElementaryBoundsBase

/-! ## Section 1: Multi-Foil Separation (`p = 5` vs `p = 3` vs `p = 7`) -/

/-- Exact 10-point exponent ordering, `p = 5` vs `p = 3` critical threshold, oscillation
constant (`2` vs `1`), and `j = 1` window separation, plus `p = 7` dead-coset separation. -/
theorem sb757_foil_p5_vs_p3_critical_and_oscillation :
    let αm5 : ℝ := -Real.log ((5 + Real.sqrt 5) / 10) / Real.log 2
    let αp5 : ℝ := -Real.log ((5 - Real.sqrt 5) / 10) / Real.log 2
    -- Exact 10-point exponent ordering
    ((0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < syracuseAlphaCrit5 ∧ syracuseAlphaCrit5 < αm5 ∧
      αm5 < 1 / 2 ∧ (1 / 2 : ℝ) < syracuseAlphaCrit ∧ syracuseAlphaCrit < twinRootS 5 ∧
      twinRootS 5 < 1 ∧ 1 < αp5 ∧ αp5 < 2) ∧
    -- p = 5 vs p = 3 critical threshold, gamma, and oscillation constant separation
    (syracuseAlphaCrit5 < syracuseAlphaCrit ∧
      syracuseGamma5 syracuseAlphaCrit5 = 5 ∧ syracuseGamma syracuseAlphaCrit = 3 ∧
      (1 : ℝ) < 2) ∧
    -- p = 5 secondary j = 1 fixed-point multiplier separation (4/5 < 1 vs 5/4 > 1)
    (5 * (2 : ℝ) ^ (-syracuseAlphaCrit5) * (1 - (2 : ℝ) ^ (-syracuseAlphaCrit5)) = 4 / 5 ∧
      5 * (2 : ℝ) ^ (-(1 : ℝ)) * (1 - (2 : ℝ) ^ (-(1 : ℝ))) = 5 / 4 ∧
      (∀ M : ℕ, oddChildModP 5 1 (2 + M) (5 ^ (1 + M) - 1) ≠ 5 ^ (2 + M) - 1) ∧
      1 < 5 * (2 : ℝ) ^ (-twinRootS 5) * (1 - (2 : ℝ) ^ (-twinRootS 5))) ∧
    -- p = 7 dead coset separation
    (minSyracuseDensity 7 1 (twinRootS 5) 1 = 0 ∧
      feketeKrasikovFloor 7 (twinRootS 5) = 0) := by
  dsimp only
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5_sq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq5_gt2 : 2 < Real.sqrt 5 := by nlinarith
  have hsq5_lt52 : Real.sqrt 5 < 5 / 2 := by nlinarith
  have hsq5_lt3 : Real.sqrt 5 < 3 := by linarith
  have hzm_pos : 0 < (5 + Real.sqrt 5) / 10 := by linarith
  have hzp_pos : 0 < (5 - Real.sqrt 5) / 10 := by linarith
  have hrp_m : (2 : ℝ) ^ (-(-Real.log ((5 + Real.sqrt 5) / 10) / Real.log 2)) =
      (5 + Real.sqrt 5) / 10 := by
    rw [neg_div, neg_neg, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel₀ _ hlog2.ne', Real.exp_log hzm_pos]
  have hrp_p : (2 : ℝ) ^ (-(-Real.log ((5 - Real.sqrt 5) / 10) / Real.log 2)) =
      (5 - Real.sqrt 5) / 10 := by
    rw [neg_div, neg_neg, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel₀ _ hlog2.ne', Real.exp_log hzp_pos]
  have h_ac5_lt_am : syracuseAlphaCrit5 < -Real.log ((5 + Real.sqrt 5) / 10) / Real.log 2 := by
    by_contra h; push Not at h
    have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show -syracuseAlphaCrit5 ≤ -(-Real.log ((5 + Real.sqrt 5) / 10) / Real.log 2) by linarith)
    rw [hrp_m, syracuseAlphaCrit5_two_rpow] at hle; linarith
  have h_am_lt_half : -Real.log ((5 + Real.sqrt 5) / 10) / Real.log 2 < 1 / 2 := by
    by_contra h; push Not at h
    have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show -(-Real.log ((5 + Real.sqrt 5) / 10) / Real.log 2) ≤ -(1 / 2 : ℝ) by linarith)
    rw [hrp_m] at hle
    have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ (5 + Real.sqrt 5) / 10) hle 2
    have h2h : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [h2h] at hsq; nlinarith
  have hz_br := p5_twin_z_star_bracket
  unfold twinWeightW at hz_br
  have h_ac3_lt_s5 : syracuseAlphaCrit < twinRootS 5 :=
    two_rpow_neg_lt_two_thirds_iff.mp (lt_trans hz_br.2 (by norm_num))
  have h_one_lt_ap : 1 < -Real.log ((5 - Real.sqrt 5) / 10) / Real.log 2 := by
    by_contra h; push Not at h
    have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show -(1 : ℝ) ≤ -(-Real.log ((5 - Real.sqrt 5) / 10) / Real.log 2) by linarith)
    rw [hrp_p, Real.rpow_neg_one] at hle; linarith
  have h_ap_lt_two : -Real.log ((5 - Real.sqrt 5) / 10) / Real.log 2 < 2 := by
    by_contra h; push Not at h
    have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show -(-Real.log ((5 - Real.sqrt 5) / 10) / Real.log 2) ≤ -(2 : ℝ) by linarith)
    rw [hrp_p, show (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; norm_num] at hle; linarith
  have hwin := syracuse_neg_one_j1_window5
  have htwin_win : 1 < 5 * (2 : ℝ) ^ (-twinRootS 5) * (1 - (2 : ℝ) ^ (-twinRootS 5)) :=
    (hwin.1 _).mpr ⟨by linarith [hz_br.1, hsq5_gt2], by linarith [hz_br.2, hsq5_gt2]⟩
  have hsep := p5_four_regime_and_p7_separation
  exact ⟨⟨by norm_num, (subcritical_quarter_band5 (1 / 4) (by norm_num) le_rfl).1,
      h_ac5_lt_am, h_am_lt_half, (subcritical_half_band (1 / 2) (by norm_num) le_rfl).1,
      h_ac3_lt_s5, (twinRoot_spec (p := 5) (by decide)).2.1, h_one_lt_ap, h_ap_lt_two⟩,
    ⟨syracuseAlphaCrit5_lt_syracuseAlphaCrit,
      critical_point_identities5.2.2.2.1, critical_point_identities.2.2.2.1, by norm_num⟩,
    ⟨hwin.2.1, hwin.2.2.1,
      fun M => (syracuse_neg_one_j1_recurrence5 1 (by norm_num) M).2.1, htwin_win⟩,
    ⟨hsep.2.2.2.1, hsep.2.2.2.2⟩⟩

/-! ## Section 2: Concrete Non-Vacuity Witnesses -/

/-- Concrete exact and numerical non-vacuity witnesses across all three `SB #757` pillars
plus literal integer cycle foils (`5x+1`, `5x+3`, `5x-1`, `3x+1`, `3x+5`, `3x-1`). -/
theorem sb757_nonvacuity_witnesses :
    -- Pillar 1: M = 1, r_2 = 8 exact critical density and j = 4 feeder r_0 = 6
    (syracuseNegThird5 2 = 8 ∧
      normalizedSyracuseDensity 5 1 syracuseAlphaCrit5 1 8 =
        156983531640625 / 94267920012849 ∧
      (1 : ℝ) < normalizedSyracuseDensity 5 1 syracuseAlphaCrit5 1 8 ∧
      syracuseNegThird5 2 - 2 = 6 ∧
      5 * (6 : ℕ) + 1 = 31) ∧
    -- Pillar 2: pure-kernel rational k_0 = 2 certificate at α = 1/200, K_3 = 30
    ((49827 / 50000 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 200 : ℝ)) ∧
      (2 : ℝ) ^ (-(1 / 200 : ℝ)) ≤ (996541 / 1000000 : ℝ) ∧
      (5 : ℝ) ^ 6 * 30 * (eTwo ((2 : ℝ) ^ (-(1 / 200 : ℝ))) * eFour ((2 : ℝ) ^ (-(1 / 200 : ℝ)))) ≤
        (9437 / 10000 : ℝ) ^ 6 ∧
      (7719 / 10000 : ℝ) ≤
        (9877 / 10000 - (9437 / 10000) * (123 / 10000) / (1 - 9437 / 10000)) / (10123 / 10000)) ∧
    -- Pillar 3: sharp 5-element oscillation witness and exact k = 1, M = 2 identity at α = 1/2
    ((let a : Fin 5 → ℝ := ![1, 1, 0, -1, -1];
        ∑ i, a i = 0 ∧ (∀ i : Fin 5, |a i| ≤ 1) ∧ ∑ i, max (a i) 0 = 2 * 1) ∧
      syracuseFibreOscTheta5 1 2 (1 / 2) =
        (1 - ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 80) /
          (1 + ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 20 + ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 40 +
            ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 60 + ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 80) *
          syracuseMaxRowSumS2b5 (1 / 2) ∧
      8 ∈ coprimeModP 5 2) ∧
    -- Literal integer cycle foils (5x+1, 5x+3, 5x-1, 3x+1, 3x+5, 3x-1)
    ((¬ ((5 : ℤ) ∣ 1) ∧
        5 * (1 : ℤ) + 1 = 2 ^ 1 * 3 ∧ 5 * (3 : ℤ) + 1 = 2 ^ 4 * 1 ∧
        5 * (13 : ℤ) + 1 = 2 ^ 1 * 33 ∧ 5 * (33 : ℤ) + 1 = 2 ^ 1 * 83 ∧
        5 * (83 : ℤ) + 1 = 2 ^ 5 * 13) ∧
      (¬ ((5 : ℤ) ∣ 3) ∧
        5 * (1 : ℤ) + 3 = 2 ^ 3 * 1 ∧
        5 * (3 : ℤ) + 3 = 2 ^ 1 * 9 ∧ 5 * (9 : ℤ) + 3 = 2 ^ 4 * 3) ∧
      (¬ ((5 : ℤ) ∣ -1) ∧ 5 * (1 : ℤ) - 1 = 2 ^ 2 * 1) ∧
      (¬ ((3 : ℤ) ∣ 1) ∧ 3 * (1 : ℤ) + 1 = 2 ^ 2 * 1) ∧
      (¬ ((3 : ℤ) ∣ 5) ∧ 3 * (1 : ℤ) + 5 = 2 ^ 3 * 1 ∧ 3 * (5 : ℤ) + 5 = 2 ^ 2 * 5) ∧
      (¬ ((3 : ℤ) ∣ -1) ∧
        3 * (5 : ℤ) - 1 = 2 ^ 1 * 7 ∧ 3 * (7 : ℤ) - 1 = 2 ^ 2 * 5 ∧
        3 * (17 : ℤ) - 1 = 2 ^ 1 * 25 ∧ 3 * (25 : ℤ) - 1 = 2 ^ 1 * 37 ∧
        3 * (37 : ℤ) - 1 = 2 ^ 1 * 55 ∧ 3 * (55 : ℤ) - 1 = 2 ^ 2 * 41 ∧
        3 * (41 : ℤ) - 1 = 2 ^ 1 * 61 ∧ 3 * (61 : ℤ) - 1 = 2 ^ 1 * 91 ∧
        3 * (91 : ℤ) - 1 = 2 ^ 4 * 17)) := by
  have hgr := critical_syracuse_neg_one_third_growth5
  have hcert := z200_rational_k0_2_cert5
  have hosc := five_elem_fibre_oscillation_exact
  have hk1 := k1_exact_finite_M_oscillation5 2 le_rfl (by norm_num : (0 : ℝ) < 1 / 2)
  dsimp only at hk1
  have h8_mem : 8 ∈ coprimeModP 5 2 := by
    simp only [coprimeModP, Finset.mem_filter, Finset.mem_range]; decide
  refine ⟨⟨by decide, hgr.2.1,
      by rw [hgr.2.1]; norm_num, by decide, by norm_num⟩,
    ⟨hcert.1, hcert.2.1, hcert.2.2.2.1, hcert.2.2.2.2.2⟩,
    ⟨hosc.2.2.2.1,
      by simpa [show (4 * 5 ^ (2 - 1) : ℕ) = 20 by norm_num,
          ← pow_mul, show (20 : ℕ) * 4 = 80 by norm_num,
          show (4 : ℕ) * 20 = 80 by norm_num,
          show (2 : ℕ) * 20 = 40 by norm_num,
          show (3 : ℕ) * 20 = 60 by norm_num] using hk1,
      h8_mem⟩,
    ⟨⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
      ⟨by decide, by norm_num, by norm_num, by norm_num⟩,
      ⟨by decide, by norm_num⟩,
      ⟨by decide, by norm_num⟩,
      ⟨by decide, by norm_num, by norm_num⟩,
      ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩⟩

/-! ## Section 3: Principal Bundle Theorem (`SB #757`) -/

/-- Principal `SB #757` bundle theorem uniting:
1. Pillar 1 (`SyracuseMinEntropy5TransitionBase`): 5-adic min-entropy critical transition at
   `α_crit^(5) = log_2(5/4)`, subcritical contraction on `(0, 1/4]`, exact `r_k = -1/3 mod 5^k`
   critical growth, `j = 1` fixed-point recurrence, supercritical blowup, and Fekete upper bound;
2. Pillar 2 (`SyracuseFourthMoment5Base`): exact finite-`M` primitive 5-adic fourth-moment
   identity, strict third/fourth-moment bounds, asymptotic limit `E_4(2^{-α})`, and pure-kernel
   rational `k_0 = 2` certificate (`α = 1/200`, `K_3 = 30`);
3. Pillar 3 (`SyracuseFiveFibreOscillationBase`): exact five-element fibre oscillation constant
   `2`, exact finite-`M` `k = 1` oscillation formula, and universal all-`k` lower bound via
   `P_5(z) = 1 + z^7 + z^9 + z^{14}`;
4. Multi-foil separation (10-point exponent chain, `p = 5` vs `p = 3` vs `p = 7`) and concrete
   non-vacuity witnesses.

Attribution: explicitly credits `rStation` `collatz_489` and `collatz_491` (`cassian_mahler`)
for the prose `5x + 1` Kontorovich-Lagarias lower exponent `≥ s_*(5)`.
Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`. -/
theorem sb757_p5_min_entropy_fourth_moment_and_oscillation_core :
    -- Pillar 1: 5-adic min-entropy critical transition at α = log_2(5/4)
    (0 < syracuseAlphaCrit5 ∧ syracuseAlphaCrit5 < 1 ∧
      (2 : ℝ) ^ (-syracuseAlphaCrit5) = 4 / 5 ∧
      syracuseGamma5 syracuseAlphaCrit5 = 5 ∧
      syracuseMinEntropy syracuseAlphaCrit5 = Real.log 5) ∧
    (∀ α : ℝ, 0 < α → α < syracuseAlphaCrit5 →
      5 < syracuseGamma5 α ∧ Real.log 5 < syracuseMinEntropy α ∧
        (∀ L : ℕ, 1 ≤ L → ∀ a : Fin L → ℕ, (∀ i, 1 ≤ a i) →
          (5 : ℝ) ^ L * syracuseWordWeight α a ≤ (5 / syracuseGamma5 α) ^ L ∧
            (5 / syracuseGamma5 α) ^ L < 1) ∧
        Tendsto (fun L : ℕ =>
          ∑ t : Fin L, (5 : ℝ) ^ L * syracuseWordWeight α (fun i => if i = t then 2 else 1))
          atTop (nhds 0)) ∧
    ((∀ L : ℕ, (5 : ℝ) ^ L * syracuseWordWeight syracuseAlphaCrit5 (L := L) (fun _ => 1) = 1) ∧
      (∀ L : ℕ, ∑ t : Fin L,
          (5 : ℝ) ^ L * syracuseWordWeight syracuseAlphaCrit5 (fun i => if i = t then 2 else 1) =
        (4 / 5 : ℝ) * (L : ℝ)) ∧
      (∀ M : ℕ, 1 ≤ normalizedSyracuseDensity 5 1 syracuseAlphaCrit5 M (syracuseNegThird5 (1 + M))) ∧
      normalizedSyracuseDensity 5 1 syracuseAlphaCrit5 1 8 = 156983531640625 / 94267920012849 ∧
      (∀ M : ℕ, 1 ≤ M →
        156983531640625 / 94267920012849 ≤
          normalizedSyracuseDensity 5 1 syracuseAlphaCrit5 M (syracuseNegThird5 (1 + M))) ∧
      (∀ c₀ : ℝ, 0 < c₀ →
        (∀ M : ℕ, 2 ≤ M →
          c₀ ≤ normalizedSyracuseDensity 5 1 syracuseAlphaCrit5 M (syracuseNegThird5 (1 + M) - 2)) →
        ∀ M : ℕ, 2 ≤ M →
          1 + (256 / 625 : ℝ) * c₀ * ((M - 2 : ℕ) : ℝ) ≤
            normalizedSyracuseDensity 5 1 syracuseAlphaCrit5 M (syracuseNegThird5 (1 + M)))) ∧
    (∀ α : ℝ, syracuseAlphaCrit5 < α →
      1 < 5 / syracuseGamma5 α ∧
        (∀ M : ℕ, (5 / syracuseGamma5 α) ^ M ≤
          normalizedSyracuseDensity 5 1 α M (syracuseNegThird5 (1 + M))) ∧
        Tendsto (fun M : ℕ => normalizedSyracuseDensity 5 1 α M (syracuseNegThird5 (1 + M)))
          atTop atTop) ∧
    (∀ α : ℝ, 0 < α → ∀ M : ℕ,
      oddChildModP 5 1 (2 + M) (5 ^ (1 + M) - 1) ≠ 5 ^ (2 + M) - 1 ∧
      5 * (2 : ℝ) ^ (-α) * (1 - (2 : ℝ) ^ (-α)) /
          (1 - ((2 : ℝ) ^ (-α)) ^ (4 * 5 ^ (M + 1))) *
          normalizedSyracuseDensity 5 1 α M (5 ^ (1 + M) - 1) ≤
        normalizedSyracuseDensity 5 1 α (M + 1) (5 ^ (2 + M) - 1)) ∧
    (∀ α : ℝ, 0 < α →
      BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
        (minSyracuseDensity 5 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ)))) ∧
    -- Pillar 2: exact finite-M 5-adic fourth moment, strict bounds, limit, and k_0 = 2 cert
    (∀ M : ℕ, 1 ≤ M → ∀ α : ℝ, 0 < α →
      let z : ℝ := (2 : ℝ) ^ (-α)
      let n : ℕ := 4 * 5 ^ (M - 1)
      let t : ℝ := qM5 M α
      let phi5 : ℝ := 1 + t + t ^ 2 + t ^ 3 + t ^ 4
      primMeanLam4_5 M α = eFour z *
        ((2 + t - t ^ 3 - 2 * t ^ 4) / (2 * phi5) -
          ((n : ℝ) / 2) * ((1 - z ^ 2) / (1 + z ^ 2)) *
            (t * (1 + 4 * t + 10 * t ^ 2 + 20 * t ^ 3 + 10 * t ^ 4 + 4 * t ^ 5 + t ^ 6) / phi5 ^ 2))) ∧
    (∀ α : ℝ, 0 < α →
      (∀ M : ℕ, 1 ≤ M → primMeanLam4_5 M α < eFour ((2 : ℝ) ^ (-α))) ∧
      (∀ M : ℕ, 1 ≤ M → primMeanLam3_5 M α < Real.sqrt (eTwo ((2 : ℝ) ^ (-α)) * eFour ((2 : ℝ) ^ (-α)))) ∧
      Tendsto (fun M : ℕ => primMeanLam4_5 M α) atTop (nhds (eFour ((2 : ℝ) ^ (-α))))) ∧
    ((49827 / 50000 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 200 : ℝ)) ∧
      (2 : ℝ) ^ (-(1 / 200 : ℝ)) ≤ (996541 / 1000000 : ℝ) ∧
      (5 : ℝ) ^ 6 * 30 * (eTwo ((2 : ℝ) ^ (-(1 / 200 : ℝ))) * eFour ((2 : ℝ) ^ (-(1 / 200 : ℝ)))) ≤
        (9437 / 10000 : ℝ) ^ 6 ∧
      (7719 / 10000 : ℝ) ≤
        (9877 / 10000 - (9437 / 10000) * (123 / 10000) / (1 - 9437 / 10000)) / (10123 / 10000)) ∧
    -- Pillar 3: five-element fibre oscillation, exact k = 1, and universal all-k limit > 1
    ((∀ (a : Fin 5 → ℝ) (B : ℝ),
        ∑ i, a i = 0 → (∀ i : Fin 5, |a i| ≤ B) → ∑ i, max (a i) 0 ≤ 2 * B) ∧
      (∀ M : ℕ, 2 ≤ M → ∀ α : ℝ, 0 < α →
        let z := (2 : ℝ) ^ (-α); let n := 4 * 5 ^ (M - 1)
        syracuseFibreOscTheta5 1 M α =
          (1 - z ^ (4 * n)) / (1 + z ^ n + z ^ (2 * n) + z ^ (3 * n) + z ^ (4 * n)) *
            syracuseMaxRowSumS2b5 α) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ α : ℝ, 0 < α →
        (∀ M : ℕ, 2 ≤ M → syracuseFibreOscTheta5 k M α ≤ maxSyracuseDensity5 k α) ∧
        Tendsto (fun M : ℕ => syracuseFibreOscTheta5 k M α) atTop (nhds (maxSyracuseDensity5 k α)) ∧
        (k = 1 → maxSyracuseDensity5 1 α = syracuseMaxRowSumS2b5 α ∧
          4 / (1 + (2 : ℝ) ^ (-α) + ((2 : ℝ) ^ (-α)) ^ 2 + ((2 : ℝ) ^ (-α)) ^ 3) <
            syracuseMaxRowSumS2b5 α) ∧
        (2 ≤ k → syracuseMod25LowerBound5 α ≤ maxSyracuseDensity5 k α ∧
          4 / (1 + (2 : ℝ) ^ (-α) + ((2 : ℝ) ^ (-α)) ^ 2 + ((2 : ℝ) ^ (-α)) ^ 3) <
            syracuseMod25LowerBound5 α) ∧
        1 < 4 / (1 + (2 : ℝ) ^ (-α) + ((2 : ℝ) ^ (-α)) ^ 2 + ((2 : ℝ) ^ (-α)) ^ 3))) ∧
    -- Multi-foil separation and concrete non-vacuity
    (syracuseAlphaCrit5 < syracuseAlphaCrit ∧
      syracuseAlphaCrit < twinRootS 5 ∧ twinRootS 5 < 1 ∧
      1 < 5 * (2 : ℝ) ^ (-twinRootS 5) * (1 - (2 : ℝ) ^ (-twinRootS 5)) ∧
      feketeKrasikovFloor 7 (twinRootS 5) = 0 ∧
      8 ∈ coprimeModP 5 2) := by
  have hcert := z200_rational_k0_2_cert5
  have hfoil := sb757_foil_p5_vs_p3_critical_and_oscillation
  have hnw := sb757_nonvacuity_witnesses
  exact ⟨critical_point_identities5,
    fun α hα hcrit =>
      let hsc := subcritical_strict_contraction5 α hα hcrit
      ⟨hsc.1, hsc.2.1, hsc.2.2, subcritical_one_defect_tendsto_zero5 α hα hcrit⟩,
    ⟨critical_all_one_word_eq_one5, critical_one_defect_word_sum_eq5,
      critical_syracuse_neg_one_third_growth5.1,
      critical_syracuse_neg_one_third_growth5.2.1,
      critical_syracuse_neg_one_third_growth5.2.2.1,
      critical_syracuse_neg_one_third_growth5.2.2.2⟩,
    fun α hcrit => supercritical_exponential_blowup5 α hcrit,
    fun α hα M =>
      let hj := syracuse_neg_one_j1_recurrence5 α hα M
      ⟨hj.2.1, hj.2.2⟩,
    fun α hα => p5_fekete_bddAbove hα,
    fun M hM α hα => exact_finite_M_fourth_moment5 M hM hα,
    fun α hα => strict_fourth_and_third_moment_bounds5 hα,
    ⟨hcert.1, hcert.2.1, hcert.2.2.2.1, hcert.2.2.2.2.2⟩,
    ⟨five_elem_fibre_oscillation_exact.1,
      fun M hM α hα => k1_exact_finite_M_oscillation5 M hM hα,
      fun k hk α hα => universal_all_k_oscillation_limit_gt_one5 k hk hα⟩,
    ⟨hfoil.2.1.1, hfoil.1.2.2.2.2.2.1, hfoil.1.2.2.2.2.2.2.1,
      hfoil.2.2.1.2.2.2, hfoil.2.2.2.2, hnw.2.2.1.2.2⟩⟩

end CollatzAnalytic

/-!
APAF Bioinformatics | SyracuseFourthMoment5AndTransitionCore.lean | Approved | 2026-12-31
-/
