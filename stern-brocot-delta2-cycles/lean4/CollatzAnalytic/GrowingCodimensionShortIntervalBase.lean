/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CollatzAnalytic.SubexpOddRationalRayVanishingBase
import CollatzAnalytic.ActualBallotShortIntervalVarianceBase
import CollatzAnalytic.UnconditionalOddProfiniteBallotEquidistBase

/-!
# Growing-Codimension & Growing-Odd-Modulus Equidistribution on Actual `C_L` (`#614` Base 1)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides) directly on the actual unweighted Collatz strict-ballot tree `C_L`:

1. **`unconditional_growing_codimension_short_interval_equidist`:**
   Explicit `c₁ > 0` with `K(L) = ⌊c₁ log L / log log L⌋₊ → ∞` giving
   `ballotWindowRelVar L (K L) → 0` and `(1 - ε) * 2^L` shrinking-window translate
   equidistribution directly on `C_L`.
2. **`unconditional_growing_odd_modulus_uniform_equidist`:**
   Explicit `c₂ > 0` with `Q(L) = ⌊exp(c₂ log L / log log L)⌋₊ → ∞` giving uniform
   relative-error equidistribution `q * |freq(z_L % q = c) - q⁻¹| < ε` over all odd
   `1 ≤ q ≤ Q(L)` and `c < q`.
-/

namespace CollatzAnalytic.GrowingCodimensionShortIntervalBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.UnconditionalMinLoudAndSubexpBase
open CollatzAnalytic.TwoAdicTwoLogTheoremBase
open CollatzAnalytic.AdaptiveBallotSupermartingaleBase
open CollatzAnalytic.UnconditionalTwoAdicTwoLogAndBallotEquidistributionCore
open CollatzAnalytic.TentCutoffAndFourierInversionBase
open CollatzAnalytic.UnconditionalCrossAdelicThreeAdicEquidistBase
open CollatzAnalytic.SubexpOddRationalRayVanishingBase
open CollatzAnalytic.ActualBallotShortIntervalVarianceBase
open CollatzAnalytic.UnconditionalOddProfiniteBallotEquidistBase

/-! ## 1. Auxiliary Parseval Window-Energy & Log-Growth Lemmas -/

private lemma sum_normWindowHat_sq_eq {L K : ℕ} (hKL : K ≤ L) :
    ∑ r : ZMod (2 ^ L), ‖normWindowHat L (2 ^ (L - K)) r‖ ^ 2 = (2 : ℝ) ^ K := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  set W : ℕ := 2 ^ (L - K)
  have hW_pos : (0 : ℝ) < (W : ℝ) := by positivity
  have hc : ((∑ r : ZMod (2 ^ L), ‖normWindowHat L W r‖ ^ 2 : ℝ) : ℂ) =
      ((2 ^ K : ℕ) : ℂ) := by
    rw [Complex.ofReal_sum]
    have hterm : ∀ r : ZMod (2 ^ L),
        ((‖normWindowHat L W r‖ ^ 2 : ℝ) : ℂ) =
          (∑ j ∈ Finset.range W, ∑ k ∈ Finset.range W,
            addCharB L (r * ((j : ZMod (2 ^ L)) - (k : ZMod (2 ^ L))))) /
          ((W : ℝ) : ℂ) ^ 2 := fun r => by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      unfold normWindowHat
      rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← sq, map_sum, Finset.sum_mul]
      refine congrArg (· / ((W : ℝ) : ℂ) ^ 2) (Finset.sum_congr rfl fun j _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← addCharB_neg_eq_conj, ← addCharB_add]
      congr 1; ring
    rw [Finset.sum_congr rfl fun r _ => hterm r, ← Finset.sum_div, Finset.sum_comm]
    have hswap : ∀ j ∈ Finset.range W,
        ∑ r : ZMod (2 ^ L), ∑ k ∈ Finset.range W,
          addCharB L (r * ((j : ZMod (2 ^ L)) - (k : ZMod (2 ^ L)))) =
        ((2 ^ L : ℕ) : ℂ) := fun j hj => by
      rw [Finset.sum_comm]
      have hin : ∀ k ∈ Finset.range W,
          ∑ r : ZMod (2 ^ L), addCharB L (r * ((j : ZMod (2 ^ L)) - (k : ZMod (2 ^ L)))) =
          if k = j then ((2 ^ L : ℕ) : ℂ) else 0 := fun k hk => by
        rw [sum_addCharB_zmod_eq L]
        by_cases hkj : k = j
        · subst hkj; simp
        · have hne : (j : ZMod (2 ^ L)) - (k : ZMod (2 ^ L)) ≠ 0 := by
            intro h0
            have hjk : (j : ZMod (2 ^ L)) = (k : ZMod (2 ^ L)) := sub_eq_zero.mp h0
            have hv := congrArg ZMod.val hjk
            have hWL : W ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (Nat.sub_le L K)
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) hWL),
                ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hk) hWL)] at hv
            exact hkj hv.symm
          simp [hne, hkj]
      rw [Finset.sum_congr rfl hin, Finset.sum_ite_eq' (Finset.range W) j]
      simp [hj]
    rw [Finset.sum_congr rfl hswap, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hpow : (2 : ℂ) ^ L = (W : ℂ) * (2 : ℂ) ^ K := by
      dsimp only [W]; push_cast; rw [← pow_add, Nat.sub_add_cancel hKL]
    have hW_ne : ((W : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hW_pos.ne'
    have hW_ne' : (W : ℂ) ≠ 0 := by exact_mod_cast (by positivity : W ≠ 0)
    push_cast at hpow ⊢; rw [hpow]; field_simp [hW_ne, hW_ne']
  exact_mod_cast hc

private lemma ll_le_two_ll : ∀ᶠ L : ℕ in Filter.atTop,
    Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + 4 : ℕ) : ℝ)) ≤
      8 * Real.log (Real.log (L : ℝ)) := by
  have hll_ev : ∀ᶠ L : ℕ in Filter.atTop,
      Real.log (6 * (C_2log : ℝ)) ≤ 2 * Real.log (Real.log ((L + 4 : ℕ) : ℝ)) :=
    ((tendsto_log_log_atTop.comp (Filter.tendsto_add_atTop_nat 4)).eventually_ge_atTop
      (Real.log (6 * (C_2log : ℝ)) / 2)).mono fun L hL => by
        dsimp only [Function.comp_apply] at hL; linarith
  have hll_pos : ∀ᶠ L : ℕ in Filter.atTop, 0 < Real.log (Real.log (L : ℝ)) :=
    tendsto_log_log_atTop.eventually_gt_atTop 0
  filter_upwards [Filter.eventually_ge_atTop 64, hll_ev, hll_pos] with L hL hll hlp
  have hsq_ge : (L + 4 : ℕ) ≤ L ^ 2 := by nlinarith
  have hlogL_ge : (4 : ℝ) ≤ Real.log (L : ℝ) := by
    have h1 : Real.log (64 : ℝ) ≤ Real.log (L : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hL)
    have h64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  have h1 : Real.log ((L + 4 : ℕ) : ℝ) ≤ 2 * Real.log (L : ℝ) := by
    calc Real.log ((L + 4 : ℕ) : ℝ)
        ≤ Real.log (((L ^ 2 : ℕ) : ℝ)) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < L + 4)) (by exact_mod_cast hsq_ge)
      _ = 2 * Real.log (L : ℝ) := by push_cast; rw [Real.log_pow]; norm_num
  have h2 : Real.log (Real.log ((L + 4 : ℕ) : ℝ)) ≤ Real.log (2 * Real.log (L : ℝ)) :=
    Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < L + 4))) h1
  have h3 : Real.log (2 * Real.log (L : ℝ)) = Real.log 2 + Real.log (Real.log (L : ℝ)) :=
    Real.log_mul (by norm_num) (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log (Real.log (L : ℝ)) :=
    Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith)
  linarith

lemma odd_ray_exp_bound_linear_c :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ L : ℕ in Filter.atTop,
      ∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ Real.sqrt (L : ℝ) →
        ∀ q : ℕ, Odd q → q < 2 ^ K →
        ∀ b : ℤ, b ≠ 0 → b.natAbs < 2 ^ K →
        ∀ r : ZMod (2 ^ L), (q : ZMod (2 ^ L)) * r = (b : ZMod (2 ^ L)) →
          ‖ballotNu 0 0 L r‖ ≤
            Real.exp (-c₀ * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) := by
  have hlog_inv_pos : 0 < Real.log (1 / lamBal) :=
    Real.log_pos (one_lt_one_div lamBal_pos lamBal_lt_one)
  refine ⟨Real.log (1 / lamBal) / 64, by positivity, ?_⟩
  have hsqrt_top : Filter.Tendsto (fun L : ℕ => Real.sqrt (L : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hll_pos : ∀ᶠ L : ℕ in Filter.atTop, 0 < Real.log (Real.log (L : ℝ)) :=
    tendsto_log_log_atTop.eventually_gt_atTop 0
  have hratio_top : ∀ᶠ L : ℕ in Filter.atTop,
      (128 : ℝ) ≤ Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) :=
    tendsto_log_div_log_log_atTop.eventually_ge_atTop 128
  have hll_ge1 : ∀ᶠ L : ℕ in Filter.atTop, (1 : ℝ) ≤ Real.log (Real.log (L : ℝ)) :=
    tendsto_log_log_atTop.eventually_ge_atTop 1
  have hL_sq : ∀ᶠ L : ℕ in Filter.atTop, 2 * Real.sqrt (L : ℝ) + 46 ≤ (L : ℝ) / 2 := by
    filter_upwards [Filter.eventually_ge_atTop 200] with L hL
    have h1 : (L : ℝ) ≥ 200 := by exact_mod_cast hL
    have hsq : Real.sqrt (L : ℝ) ^ 2 = (L : ℝ) := Real.sq_sqrt (by linarith)
    nlinarith only [h1, hsq, Real.sqrt_nonneg (L : ℝ)]
  have hL_root : ∀ᶠ L : ℕ in Filter.atTop, (L : ℝ) ^ (1 / 4 : ℝ) ≤ ((L : ℝ) / 2) / (37 * (Real.sqrt (L : ℝ) + 1)) := by
    filter_upwards [Filter.eventually_ge_atTop (10 ^ 12)] with L hL
    have hLr : (10 ^ 12 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hLp : (0 : ℝ) < (L : ℝ) := by linarith
    have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (L : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hLp.le]; linarith
    have hden_le : 37 * (Real.sqrt (L : ℝ) + 1) ≤ 74 * Real.sqrt (L : ℝ) := by linarith
    have hfrac : (L : ℝ) / (148 * Real.sqrt (L : ℝ)) ≤ ((L : ℝ) / 2) / (37 * (Real.sqrt (L : ℝ) + 1)) := by
      rw [show (L : ℝ) / (148 * Real.sqrt (L : ℝ)) = ((L : ℝ) / 2) / (74 * Real.sqrt (L : ℝ)) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    have h148 : 148 ≤ (L : ℝ) ^ (1 / 4 : ℝ) := by
      have : (148 : ℝ) ^ 4 ≤ (L : ℝ) := by norm_num; linarith
      calc (148 : ℝ) = ((148 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (L : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) this (by norm_num)
    have hmul : (L : ℝ) ^ (1 / 4 : ℝ) * (148 * Real.sqrt (L : ℝ)) ≤ (L : ℝ) := by
      have hpow : (L : ℝ) ^ (1 / 4 : ℝ) * (L : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hLp, ← Real.rpow_add hLp]
        norm_num
      nlinarith only [h148, hpow, Real.rpow_nonneg hLp.le (1 / 4 : ℝ), Real.sqrt_nonneg (L : ℝ)]
    have hle : (L : ℝ) ^ (1 / 4 : ℝ) ≤ (L : ℝ) / (148 * Real.sqrt (L : ℝ)) :=
      (le_div_iff₀ (by positivity)).mpr hmul
    exact hle.trans hfrac
  filter_upwards [Filter.eventually_ge_atTop 200, ll_le_two_ll, hll_pos, hll_ge1, hratio_top, hL_sq, hL_root]
    with L hL hden_le hllp hll1 hrat hsq_le hroot K hK1 hKsq q hq hq_lt b hb hb_lt r hreq
  have hKL : 2 * K + 42 ≤ L := by
    have : 2 * (K : ℝ) + 46 ≤ (L : ℝ) := by linarith
    have hnat : 2 * K + 46 ≤ L := by exact_mod_cast this
    omega
  have hbd := norm_ballotNu_odd_rational_le_exp hK1 hKL (by omega) hq hq_lt (Int.natAbs_pos.mpr hb) hb_lt hreq
  refine hbd.trans (Real.exp_le_exp.mpr ?_)
  have hnum_ge : (1 / 4 : ℝ) * Real.log (L : ℝ) ≤
      Real.log (((L - 2 * K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) := by
    have hL_half : (L : ℝ) / 2 ≤ ((L - 2 * K - 4 : ℕ) : ℝ) := by
      have : (2 : ℝ) * ((K : ℝ) + 2) ≤ (L : ℝ) / 2 := by linarith
      have : ((L - 2 * K - 4 : ℕ) : ℝ) = (L : ℝ) - 2 * (K : ℝ) - 4 := by
        rw [Nat.cast_sub (by omega : 4 ≤ L - 2 * K), Nat.cast_sub (by omega : 2 * K ≤ L)]
        push_cast; ring
      linarith
    have hK_den : (K : ℝ) + 37 ≤ 37 * (Real.sqrt (L : ℝ) + 1) := by
      have : (K : ℝ) ≤ Real.sqrt (L : ℝ) := hKsq
      linarith
    have hfrac : (L : ℝ) ^ (1 / 4 : ℝ) ≤ ((L - 2 * K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37) :=
      hroot.trans (div_le_div₀ (by positivity) hL_half (by positivity) hK_den)
    have hl := Real.log_le_log (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < L)) _) hfrac
    rwa [Real.log_rpow (by exact_mod_cast (by omega : 0 < L))] at hl
  have hden_pos : 0 < Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + 4 : ℕ) : ℝ)) := by
    have hl4 : Real.log (Real.log (L : ℝ)) ≤ Real.log (Real.log ((L + 4 : ℕ) : ℝ)) :=
      Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < L)))
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < L)) (by exact_mod_cast (by omega : L ≤ L + 4)))
    linarith [Real.log_pos (by unfold C_2log; norm_num : (1 : ℝ) < 6 * (C_2log : ℝ))]
  have hq_ge : (1 / 32 : ℝ) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) ≤
      Real.log (((L - 2 * K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) /
        (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + 4 : ℕ) : ℝ))) := by
    have h1 := div_le_div₀ (by linarith [Real.log_pos (by exact_mod_cast (by omega : 1 < L) : (1 : ℝ) < (L : ℝ))])
      hnum_ge hden_pos hden_le
    refine le_trans ?_ h1; ring_nf; exact le_rfl
  have hsub_ge : (1 / 64 : ℝ) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) ≤
      Real.log (((L - 2 * K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) /
        (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log ((L + 4 : ℕ) : ℝ))) - 2 := by
    linarith [hq_ge, hrat]
  nlinarith only [hlog_inv_pos, hsub_ge]

/-! ## 2. Theorem 1A: Growing-Codimension Short-Interval Equidistribution on `C_L` -/

/-- **Theorem 1A (`0` Axioms):** Unconditional growing codimension `K(L) → ∞` short-interval
relative variance vanishing and `(1 - ε)`-almost-all translate equidistribution on actual `C_L`. -/
theorem unconditional_growing_codimension_short_interval_equidist :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      let K : ℕ → ℕ := fun L => ⌊c₁ * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))⌋₊
      Filter.Tendsto K Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun L : ℕ => ballotWindowRelVar L (K L)) Filter.atTop (nhds 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in Filter.atTop,
        (1 - ε) * (2 : ℝ) ^ L ≤
          (((Finset.univ : Finset (ZMod (2 ^ L))).filter (fun a =>
            |(ballotWindowCount L (2 ^ (L - K L)) a : ℝ) / (ballotCount 0 0 L : ℝ) -
              (2 : ℝ) ^ (-(K L : ℤ))| ≤ ε * (2 : ℝ) ^ (-(K L : ℤ)))).card : ℝ) := by
  obtain ⟨c₀, hc₀_pos, hray⟩ := odd_ray_exp_bound_linear_c
  set c₁ : ℝ := c₀ / (4 * Real.log 2)
  have hc₁_pos : 0 < c₁ := by positivity
  let K : ℕ → ℕ := fun L => ⌊c₁ * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))⌋₊
  have hK_top : Filter.Tendsto K Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun n => by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        ((tendsto_log_div_log_log_atTop.const_mul_atTop hc₁_pos).eventually_ge_atTop (n : ℝ))
      exact ⟨N, fun L hL => Nat.le_floor (hN L hL)⟩
  have hK_le_sqrt : ∀ᶠ L : ℕ in Filter.atTop, 3 * K L + 1 ≤ Nat.floor (Real.sqrt (L : ℝ)) := by
    have hlog_ll : ∀ᶠ L : ℕ in Filter.atTop,
        (3 * c₁) * Real.log (L : ℝ) + 2 ≤ Real.sqrt (L : ℝ) := by
      have h1 := isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)
      have h2 := h1.bound (by positivity : (0 : ℝ) < 1 / (6 * c₁ + 1))
      filter_upwards [tendsto_natCast_atTop_atTop.eventually h2, Filter.eventually_ge_atTop 16,
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4] with L hb hL hsq4
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))),
          Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _), ← Real.sqrt_eq_rpow] at hb
      have hmul : (3 * c₁) * Real.log (L : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt (L : ℝ) := by
        have hfrac_le : (3 * c₁) / (6 * c₁ + 1) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have hstep : (3 * c₁) * Real.log (L : ℝ) ≤ (3 * c₁) * (1 / (6 * c₁ + 1) * Real.sqrt (L : ℝ)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
        have hrew : (3 * c₁) * (1 / (6 * c₁ + 1) * Real.sqrt (L : ℝ)) =
            ((3 * c₁) / (6 * c₁ + 1)) * Real.sqrt (L : ℝ) := by ring
        rw [hrew] at hstep
        exact hstep.trans (mul_le_mul_of_nonneg_right hfrac_le (Real.sqrt_nonneg _))
      have hsq4' : (4 : ℝ) ≤ Real.sqrt (L : ℝ) := hsq4
      linarith
    filter_upwards [hlog_ll, Filter.eventually_ge_atTop 16,
      tendsto_log_log_atTop.eventually_ge_atTop (1 : ℝ)] with L hl hL16 hll1
    have hlog_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
    refine Nat.le_floor ?_
    have hKL : (K L : ℝ) ≤ c₁ * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) :=
      Nat.floor_le (by positivity)
    have hdiv : Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) ≤ Real.log (L : ℝ) :=
      div_le_self hlog_nn hll1
    have h3 : ((3 * K L + 1 : ℕ) : ℝ) ≤ 3 * c₁ * Real.log (L : ℝ) + 1 := by
      push_cast; nlinarith only [hKL, hdiv, hc₁_pos]
    exact h3.trans (by linarith)
  have hvar_zero : Filter.Tendsto (fun L : ℕ => ballotWindowRelVar L (K L)) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro η hη
    have h2K_inv : Filter.Tendsto (fun L : ℕ => 4 * ((2 : ℝ) ^ (K L))⁻¹) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
      simpa using (h1.comp hK_top).const_mul 4
    have hhead_zero : Filter.Tendsto
        (fun L : ℕ => (2 : ℝ) ^ (K L) *
          Real.exp (-2 * c₀ * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))))
        Filter.atTop (nhds 0) := by
      have hle : ∀ᶠ L : ℕ in Filter.atTop,
          (2 : ℝ) ^ (K L) * Real.exp (-2 * c₀ * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) ≤
            Real.exp (-c₀ * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) := by
        filter_upwards [Filter.eventually_ge_atTop 16, tendsto_log_log_atTop.eventually_gt_atTop 0]
          with L hL hllp
        have hKL_le : (K L : ℝ) ≤ c₁ * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) :=
          Nat.floor_le (by
            have := Real.log_pos (by exact_mod_cast (by omega : 1 < L) : (1 : ℝ) < (L : ℝ))
            positivity)
        have h2e : (2 : ℝ) ^ (K L) = Real.exp ((K L : ℝ) * Real.log 2) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
        rw [h2e, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hkl2 : (K L : ℝ) * Real.log 2 ≤ (c₀ / 4) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by
          have hl2 := Real.log_two_gt_d9
          calc (K L : ℝ) * Real.log 2
              ≤ (c₁ * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) * Real.log 2 :=
                mul_le_mul_of_nonneg_right hKL_le (by linarith)
            _ = (c₀ / 4) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by
                dsimp only [c₁]; field_simp [show Real.log 2 ≠ 0 by linarith]
        have hpos_r : 0 < Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) :=
          div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < L))) hllp
        nlinarith only [hkl2, hpos_r, hc₀_pos]
      have hbot : Filter.Tendsto
          (fun L : ℕ => -c₀ * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))))
          Filter.atTop Filter.atBot :=
        tendsto_log_div_log_log_atTop.const_mul_atTop_of_neg (by linarith)
      exact squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) hle
        (Real.tendsto_exp_atBot.comp hbot)
    refine Filter.eventually_atTop.mp ?_
    filter_upwards [Filter.eventually_ge_atTop 200, hK_top.eventually_ge_atTop 2, hK_le_sqrt, hray,
      h2K_inv.eventually (gt_mem_nhds (by linarith : 0 < η / 2)),
      hhead_zero.eventually (gt_mem_nhds (by linarith : 0 < η / 2))]
      with L hL hK2 hKsq hrayL htail_lt hhead_lt
    have hKL_le_L : 3 * K L + 1 ≤ L := by
      have hsq : Real.sqrt (L : ℝ) ≤ (L : ℝ) := by
        rw [Real.sqrt_le_iff]; exact ⟨by positivity, by
          have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
          nlinarith⟩
      have : ((3 * K L + 1 : ℕ) : ℝ) ≤ (L : ℝ) :=
        (Nat.cast_le.mpr hKsq).trans ((Nat.floor_le (Real.sqrt_nonneg _)).trans hsq)
      exact_mod_cast this
    have hpar := (ballotWindowRelVar_eq_parseval_and_shell_annihilation (by omega : 1 ≤ K L) (by omega : K L ≤ L)).1
    have hnn_v : 0 ≤ ballotWindowRelVar L (K L) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_v, hpar]
    set R : ℕ := 2 ^ (3 * K L)
    have hR1 : 1 ≤ R := Nat.one_le_two_pow
    have hR_half : R ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    set lowSet : Finset (ZMod (2 ^ L)) :=
      (Finset.Icc 1 R).image (fun s : ℕ => (s : ZMod (2 ^ L))) ∪
      (Finset.Icc 1 R).image (fun s : ℕ => (-(s : ℤ) : ZMod (2 ^ L)))
    have hlow_sub : lowSet ⊆ Finset.univ.erase (0 : ZMod (2 ^ L)) := by
      intro r hr; refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rcases Finset.mem_union.mp hr with hp | hn
      · rcases Finset.mem_image.mp hp with ⟨s, hs, rfl⟩
        have hs' := Finset.mem_Icc.mp hs; intro hz
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff s (2 ^ L)).mp hz)
        have : 2 ^ (L - 1) < 2 ^ L := Nat.pow_lt_pow_right (by decide) (by omega); omega
      · rcases Finset.mem_image.mp hn with ⟨s, hs, rfl⟩
        have hs' := Finset.mem_Icc.mp hs; intro hz
        have hz' : (s : ZMod (2 ^ L)) = 0 := by simpa using congrArg Neg.neg hz
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff s (2 ^ L)).mp hz')
        have : 2 ^ (L - 1) < 2 ^ L := Nat.pow_lt_pow_right (by decide) (by omega); omega
    have hsplit : ∑ r ∈ Finset.univ.erase (0 : ZMod (2 ^ L)),
          ‖normWindowHat L (2 ^ (L - K L)) r‖ ^ 2 * ‖ballotNu 0 0 L r‖ ^ 2 =
        (∑ r ∈ lowSet, ‖normWindowHat L (2 ^ (L - K L)) r‖ ^ 2 * ‖ballotNu 0 0 L r‖ ^ 2) +
        (∑ r ∈ (Finset.univ.erase (0 : ZMod (2 ^ L))) \ lowSet,
          ‖normWindowHat L (2 ^ (L - K L)) r‖ ^ 2 * ‖ballotNu 0 0 L r‖ ^ 2) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hlow_sub]
    rw [hsplit]
    have hnu_low : ∀ r ∈ lowSet, ‖ballotNu 0 0 L r‖ ^ 2 ≤
        Real.exp (-2 * c₀ * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) := by
      intro r hr
      set K' : ℕ := 3 * K L + 1
      have hK'_sq : (K' : ℝ) ≤ Real.sqrt (L : ℝ) := (Nat.cast_le.mpr hKsq).trans (Nat.floor_le (Real.sqrt_nonneg _))
      have hnu_le : ‖ballotNu 0 0 L r‖ ≤ Real.exp (-c₀ * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) := by
        rcases Finset.mem_union.mp hr with hp | hn
        · rcases Finset.mem_image.mp hp with ⟨s, hs, rfl⟩
          have hs' := Finset.mem_Icc.mp hs
          exact hrayL K' (by omega) hK'_sq 1 odd_one (by dsimp only [K']; exact Nat.one_lt_pow (by omega) (by decide))
            (s : ℤ) (by omega) (by
              rw [Int.natAbs_natCast]
              exact hs'.2.trans_lt (Nat.pow_lt_pow_right (by decide) (by dsimp only [K']; omega)))
            (s : ZMod (2 ^ L)) (by simp)
        · rcases Finset.mem_image.mp hn with ⟨s, hs, rfl⟩
          have hs' := Finset.mem_Icc.mp hs
          exact hrayL K' (by omega) hK'_sq 1 odd_one (by dsimp only [K']; exact Nat.one_lt_pow (by omega) (by decide))
            (-(s : ℤ)) (by omega) (by
              rw [Int.natAbs_neg, Int.natAbs_natCast]
              exact hs'.2.trans_lt (Nat.pow_lt_pow_right (by decide) (by dsimp only [K']; omega)))
            ((-(s : ℤ)) : ZMod (2 ^ L)) (by simp)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnu_le 2
      rw [← Real.exp_nat_mul] at hsq
      push_cast at hsq
      exact hsq.trans_eq (congrArg Real.exp (by ring))
    have hlow_bd : ∑ r ∈ lowSet, ‖normWindowHat L (2 ^ (L - K L)) r‖ ^ 2 * ‖ballotNu 0 0 L r‖ ^ 2 ≤
        (2 : ℝ) ^ (K L) * Real.exp (-2 * c₀ * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) := by
      calc _ ≤ ∑ r ∈ lowSet, ‖normWindowHat L (2 ^ (L - K L)) r‖ ^ 2 *
                Real.exp (-2 * c₀ * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) :=
              Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hnu_low r hr) (sq_nonneg _)
        _ = (∑ r ∈ lowSet, ‖normWindowHat L (2 ^ (L - K L)) r‖ ^ 2) *
              Real.exp (-2 * c₀ * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) :=
              (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ r : ZMod (2 ^ L), ‖normWindowHat L (2 ^ (L - K L)) r‖ ^ 2) *
              Real.exp (-2 * c₀ * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) :=
              mul_le_mul_of_nonneg_right
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _))
                (by positivity)
        _ = _ := by rw [sum_normWindowHat_sq_eq (by omega : K L ≤ L)]
    have htail_bd : ∑ r ∈ (Finset.univ.erase (0 : ZMod (2 ^ L))) \ lowSet,
          ‖normWindowHat L (2 ^ (L - K L)) r‖ ^ 2 * ‖ballotNu 0 0 L r‖ ^ 2 ≤
        4 * ((2 : ℝ) ^ (K L))⁻¹ := by
      have hsub_t : (Finset.univ.erase (0 : ZMod (2 ^ L))) \ lowSet ⊆
          (Finset.Icc (R + 1) (2 ^ (L - 1))).image (fun s : ℕ => (s : ZMod (2 ^ L))) ∪
          (Finset.Icc (R + 1) (2 ^ (L - 1))).image (fun s : ℕ => (-(s : ℤ) : ZMod (2 ^ L))) := by
        intro r hr; rcases Finset.mem_sdiff.mp hr with ⟨hr0, hrn⟩
        have hv_pos : 1 ≤ r.val := Nat.pos_of_ne_zero fun h0 =>
          (Finset.mem_erase.mp hr0).1 (ZMod.val_injective _ (by simpa using h0))
        have hv_lt : r.val < 2 ^ L := ZMod.val_lt r
        by_cases hh : r.val ≤ 2 ^ (L - 1)
        · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r.val, Finset.mem_Icc.mpr ⟨?_, hh⟩, ZMod.natCast_zmod_val r⟩)
          by_contra hlt; push Not at hlt
          exact hrn (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r.val, Finset.mem_Icc.mpr ⟨hv_pos, by omega⟩, ZMod.natCast_zmod_val r⟩))
        · push Not at hh; set s := 2 ^ L - r.val
          have hs_le : s ≤ 2 ^ (L - 1) := by
            have h2L : 2 ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ', show L - 1 + 1 = L by omega]
            dsimp only [s]; omega
          have hreq : ((-(s : ℤ)) : ZMod (2 ^ L)) = r := by
            push_cast; dsimp only [s]; rw [Nat.cast_sub hv_lt.le, ZMod.natCast_self, ZMod.natCast_zmod_val]; ring
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, Finset.mem_Icc.mpr ⟨?_, hs_le⟩, hreq⟩)
          by_contra hlt; push Not at hlt
          exact hrn (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hreq⟩))
      have h4R : (4 : ℝ) ^ (K L) / (R : ℝ) = ((2 : ℝ) ^ (K L))⁻¹ := by
        dsimp only [R]
        rw [show (4 : ℝ) ^ K L = (2 : ℝ) ^ (2 * K L) by rw [pow_mul]; norm_num,
            Nat.cast_pow, Nat.cast_ofNat, show (2 : ℝ) ^ (3 * K L) = (2 : ℝ) ^ (2 * K L) * (2 : ℝ) ^ (K L) by
              rw [← pow_add, show 2 * K L + K L = 3 * K L by omega]]
        field_simp
      calc _ ≤ 2 * ∑ s ∈ Finset.Icc (R + 1) (2 ^ (L - 1)), ‖normWindowHat L (2 ^ (L - K L)) (s : ZMod (2 ^ L))‖ ^ 2 := by
              have h0 := Finset.sum_le_sum_of_subset_of_nonneg hsub_t
                (f := fun r : ZMod (2 ^ L) => ‖normWindowHat L (2 ^ (L - K L)) r‖ ^ 2 * ‖ballotNu 0 0 L r‖ ^ 2)
                (fun _ _ _ => by positivity)
              have hU := Finset.sum_union_inter
                (s₁ := (Finset.Icc (R + 1) (2 ^ (L - 1))).image (fun s : ℕ => (s : ZMod (2 ^ L))))
                (s₂ := (Finset.Icc (R + 1) (2 ^ (L - 1))).image (fun s : ℕ => (-(s : ℤ) : ZMod (2 ^ L))))
                (f := fun r : ZMod (2 ^ L) => ‖normWindowHat L (2 ^ (L - K L)) r‖ ^ 2 * ‖ballotNu 0 0 L r‖ ^ 2)
              have hnn_i : 0 ≤ ∑ r ∈ (Finset.Icc (R + 1) (2 ^ (L - 1))).image (fun s : ℕ => (s : ZMod (2 ^ L))) ∩
                  (Finset.Icc (R + 1) (2 ^ (L - 1))).image (fun s : ℕ => (-(s : ℤ) : ZMod (2 ^ L))),
                  ‖normWindowHat L (2 ^ (L - K L)) r‖ ^ 2 * ‖ballotNu 0 0 L r‖ ^ 2 :=
                Finset.sum_nonneg fun _ _ => by positivity
              have h2 := Finset.sum_image_le_of_nonneg (s := Finset.Icc (R + 1) (2 ^ (L - 1)))
                (g := fun s : ℕ => (s : ZMod (2 ^ L)))
                (f := fun r : ZMod (2 ^ L) => ‖normWindowHat L (2 ^ (L - K L)) r‖ ^ 2 * ‖ballotNu 0 0 L r‖ ^ 2)
                (fun _ _ => by positivity)
              have h3 := Finset.sum_image_le_of_nonneg (s := Finset.Icc (R + 1) (2 ^ (L - 1)))
                (g := fun s : ℕ => (-(s : ℤ) : ZMod (2 ^ L)))
                (f := fun r : ZMod (2 ^ L) => ‖normWindowHat L (2 ^ (L - K L)) r‖ ^ 2 * ‖ballotNu 0 0 L r‖ ^ 2)
                (fun _ _ => by positivity)
              have h4 : ∑ s ∈ Finset.Icc (R + 1) (2 ^ (L - 1)),
                  ‖normWindowHat L (2 ^ (L - K L)) (s : ZMod (2 ^ L))‖ ^ 2 * ‖ballotNu 0 0 L (s : ZMod (2 ^ L))‖ ^ 2 ≤
                  ∑ s ∈ Finset.Icc (R + 1) (2 ^ (L - 1)), ‖normWindowHat L (2 ^ (L - K L)) (s : ZMod (2 ^ L))‖ ^ 2 :=
                Finset.sum_le_sum fun s _ => mul_le_of_le_one_right (sq_nonneg _) (norm_ballotNu_sq_le_one L _)
              have h5 : ∑ s ∈ Finset.Icc (R + 1) (2 ^ (L - 1)),
                  ‖normWindowHat L (2 ^ (L - K L)) ((-(s : ℤ)) : ZMod (2 ^ L))‖ ^ 2 *
                    ‖ballotNu 0 0 L ((-(s : ℤ)) : ZMod (2 ^ L))‖ ^ 2 ≤
                  ∑ s ∈ Finset.Icc (R + 1) (2 ^ (L - 1)), ‖normWindowHat L (2 ^ (L - K L)) (s : ZMod (2 ^ L))‖ ^ 2 :=
                Finset.sum_le_sum fun s _ => by
                  rw [normWindowHat_neg_eq]; exact mul_le_of_le_one_right (sq_nonneg _) (norm_ballotNu_sq_le_one L _)
              linarith
        _ ≤ 2 * ∑ s ∈ Finset.Icc (R + 1) (2 ^ (L - 1)), ((4 : ℝ) ^ (K L) / (4 * (s : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs =>
                normWindowHat_sq_le_of_le_half (by omega) (by omega)
                  (by have := (Finset.mem_Icc.mp hs).1; omega) (Finset.mem_Icc.mp hs).2) (by norm_num)
        _ = ((4 : ℝ) ^ (K L) / 2) * ∑ s ∈ Finset.Icc (R + 1) (2 ^ (L - 1)), (1 : ℝ) / (s : ℝ) ^ 2 := by
              rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ((4 : ℝ) ^ (K L) / 2) * (1 / (R : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le hR1 hR_half) (by positivity)
        _ ≤ 4 * ((4 : ℝ) ^ (K L) / (R : ℝ)) := by
              have : (0 : ℝ) ≤ (4 : ℝ) ^ (K L) / (R : ℝ) := by positivity
              have heq : ((4 : ℝ) ^ (K L) / 2) * (1 / (R : ℝ)) = (1 / 2) * ((4 : ℝ) ^ (K L) / (R : ℝ)) := by ring
              linarith
        _ = 4 * ((2 : ℝ) ^ (K L))⁻¹ := by rw [h4R]
    linarith
  refine ⟨c₁, hc₁_pos, hK_top, hvar_zero, fun ε hε => ?_⟩
  filter_upwards [hvar_zero.eventually (gt_mem_nhds (by positivity : 0 < ε ^ 3)),
    Filter.eventually_ge_atTop 200, hK_le_sqrt] with L hvar_lt hL hKsq
  have hK_le_L : K L ≤ L := by
    have : (K L : ℝ) ≤ Real.sqrt (L : ℝ) := by
      have h1 : (K L : ℝ) ≤ ((3 * K L + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K L ≤ 3 * K L + 1)
      exact h1.trans ((Nat.cast_le.mpr hKsq).trans (Nat.floor_le (Real.sqrt_nonneg _)))
    have hsq : Real.sqrt (L : ℝ) ≤ (L : ℝ) := by
      rw [Real.sqrt_le_iff]; exact ⟨by positivity, by
        have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
        nlinarith⟩
    exact_mod_cast this.trans hsq
  set bad := (Finset.univ : Finset (ZMod (2 ^ L))).filter (fun a =>
    ε * (2 : ℝ) ^ (-(K L : ℤ)) <
      |(ballotWindowCount L (2 ^ (L - K L)) a : ℝ) / (ballotCount 0 0 L : ℝ) - (2 : ℝ) ^ (-(K L : ℤ))|)
  have hbad_le : (bad.card : ℝ) * ε ^ 2 ≤ (2 : ℝ) ^ L * ballotWindowRelVar L (K L) := by
    have hterm : ∀ a ∈ bad, ε ^ 2 ≤
        ((ballotWindowCount L (2 ^ (L - K L)) a : ℝ) / ((ballotCount 0 0 L : ℝ) / (2 : ℝ) ^ K L) - 1) ^ 2 := by
      intro a ha; have hgt := (Finset.mem_filter.mp ha).2
      have h2K : (2 : ℝ) ^ (-(K L : ℤ)) = ((2 : ℝ) ^ K L)⁻¹ := by rw [zpow_neg, zpow_natCast]
      have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K L := by positivity
      have hscaled : ε < |(ballotWindowCount L (2 ^ (L - K L)) a : ℝ) /
          ((ballotCount 0 0 L : ℝ) / (2 : ℝ) ^ K L) - 1| := by
        rw [h2K] at hgt
        have hmul := mul_lt_mul_of_pos_right hgt h2K_pos
        have hl : ε * ((2 : ℝ) ^ K L)⁻¹ * (2 : ℝ) ^ K L = ε := by field_simp
        have hinner : ((ballotWindowCount L (2 ^ (L - K L)) a : ℝ) / (ballotCount 0 0 L : ℝ) - ((2 : ℝ) ^ K L)⁻¹) *
            (2 : ℝ) ^ K L = (ballotWindowCount L (2 ^ (L - K L)) a : ℝ) /
              ((ballotCount 0 0 L : ℝ) / (2 : ℝ) ^ K L) - 1 := by
          rw [sub_mul, inv_mul_cancel₀ h2K_pos.ne', div_div_eq_mul_div, mul_div_right_comm]
        have hr : |(ballotWindowCount L (2 ^ (L - K L)) a : ℝ) / (ballotCount 0 0 L : ℝ) - ((2 : ℝ) ^ K L)⁻¹| *
            (2 : ℝ) ^ K L = |(ballotWindowCount L (2 ^ (L - K L)) a : ℝ) /
              ((ballotCount 0 0 L : ℝ) / (2 : ℝ) ^ K L) - 1| := by
          calc _ = |(ballotWindowCount L (2 ^ (L - K L)) a : ℝ) / (ballotCount 0 0 L : ℝ) - ((2 : ℝ) ^ K L)⁻¹| *
                  |(2 : ℝ) ^ K L| := by rw [abs_of_pos h2K_pos]
            _ = |((ballotWindowCount L (2 ^ (L - K L)) a : ℝ) / (ballotCount 0 0 L : ℝ) - ((2 : ℝ) ^ K L)⁻¹) *
                  (2 : ℝ) ^ K L| := (abs_mul _ _).symm
            _ = _ := by rw [hinner]
        linarith
      rw [← sq_abs ((ballotWindowCount L (2 ^ (L - K L)) a : ℝ) / ((ballotCount 0 0 L : ℝ) / (2 : ℝ) ^ K L) - 1)]
      exact pow_le_pow_left₀ hε.le hscaled.le 2
    calc (bad.card : ℝ) * ε ^ 2
        = ∑ _a ∈ bad, ε ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ bad, ((ballotWindowCount L (2 ^ (L - K L)) a : ℝ) /
            ((ballotCount 0 0 L : ℝ) / (2 : ℝ) ^ K L) - 1) ^ 2 := Finset.sum_le_sum hterm
      _ ≤ ∑ a : ZMod (2 ^ L), ((ballotWindowCount L (2 ^ (L - K L)) a : ℝ) /
            ((ballotCount 0 0 L : ℝ) / (2 : ℝ) ^ K L) - 1) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ = (2 : ℝ) ^ L * ballotWindowRelVar L (K L) := by
          unfold ballotWindowRelVar; exact (mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ L ≠ 0)).symm
  have hbad_lt : (bad.card : ℝ) ≤ ε * (2 : ℝ) ^ L := by
    have hε2 : 0 < ε ^ 2 := by positivity
    nlinarith [hbad_le, hvar_lt, (by positivity : (0 : ℝ) < (2 : ℝ) ^ L)]
  have hcompl : (bad.card : ℝ) +
      (((Finset.univ : Finset (ZMod (2 ^ L))).filter (fun a =>
        |(ballotWindowCount L (2 ^ (L - K L)) a : ℝ) / (ballotCount 0 0 L : ℝ) -
          (2 : ℝ) ^ (-(K L : ℤ))| ≤ ε * (2 : ℝ) ^ (-(K L : ℤ)))).card : ℝ) = (2 : ℝ) ^ L := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod (2 ^ L))))
      (p := fun a => |(ballotWindowCount L (2 ^ (L - K L)) a : ℝ) / (ballotCount 0 0 L : ℝ) -
        (2 : ℝ) ^ (-(K L : ℤ))| ≤ ε * (2 : ℝ) ^ (-(K L : ℤ)))
    have hb_eq : (Finset.univ : Finset (ZMod (2 ^ L))).filter (fun a =>
        ¬ (|(ballotWindowCount L (2 ^ (L - K L)) a : ℝ) / (ballotCount 0 0 L : ℝ) -
          (2 : ℝ) ^ (-(K L : ℤ))| ≤ ε * (2 : ℝ) ^ (-(K L : ℤ)))) = bad := by
      ext a; simp [bad, not_le]
    rw [hb_eq, Finset.card_univ, ZMod.card] at h
    exact_mod_cast (by linarith : bad.card + _ = 2 ^ L)
  linarith

end

end CollatzAnalytic.GrowingCodimensionShortIntervalBase

/- APAF Bioinformatics | GrowingCodimensionShortIntervalBase.lean | Approved | 2026-12-20 -/
