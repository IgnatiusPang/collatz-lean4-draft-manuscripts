/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.UnconditionalMinLoud3RatioBase

/-!
# Unconditional High-Ray Ballot Vanishing & Linear-Cofactor Spectral Gap Past `0.50 L` (`#607` Base 4B)

Imports `UnconditionalMinLoud3RatioBase` (Theorem 3 & `norm_ballotNu_smooth_ray_le_exp`) and
proves Theorems 4A, 4B, and 4C unconditionally (`0` extra axioms, zero `sorryAx`, zero
`Lean.ofReduceBool`) on the actual unweighted Collatz strict-ballot tree `C_L`:
- **Theorem 4A (`unconditional_smooth_ray_sublinear_cofactor_vanishing`):** uniform `o(1)`
  vanishing of `‖ballotNu 0 0 L (± 2^u * a * 3^v)‖` up to `(1 - ε) L` for `a < 3^{K(L)}`, `K = o(L)`.
- **Theorem 4B (`unconditional_smooth_ray_linear_cofactor_spectral_gap`):** uniform spectral
  gap `< 1` up to `(1 - ε) L` for `0 < δ₃ ≤ ε^2 * deltaBL3`, `a < 3^{⌊δ₃ L⌋}`.
- **Theorem 4C (`unconditional_smooth_ray_shifted_vanishing_and_gap`):** fixed nonzero shift `c * r`.
-/

namespace CollatzAnalytic.UnconditionalHighRayBallotVanishingBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.BugeaudLaurentThreeAdicRatioBase
open CollatzAnalytic.ThreeAdicBallotTransferAndForcingBase
open CollatzAnalytic.ThreeAdicBallotSupermartingaleAndStreaksBase
open CollatzAnalytic.UnconditionalMinLoudAndSubexpBase
open CollatzAnalytic.UnconditionalMinLoud3RatioBase

/-! ## 4. Theorems 4A, 4B, & 4C: Smooth-Ray Vanishing & Spectral Gap Past `0.50 L` (`0` Axioms) -/

/-- Helper extracting `u ≤ L`, `3^v ≤ 2^L`, and `3^(v + D_3 + 11) ≤ 2^(L - u)` from
`2^u * a * 3^v ≤ 2^{(1 - ε) L}` with `1 ≤ a`. -/
private lemma smooth_ray_depth_extract {L u v a D_3 : ℕ} {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (ha_pos : 1 ≤ a)
    (hr_bd : ((2 ^ u * a * 3 ^ v : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((1 - ε) * (L : ℝ)))
    (hD_bd : (D_3 : ℝ) + 11 ≤ ε * (L : ℝ) / 2) :
    u ≤ L ∧ 3 ^ v ≤ 2 ^ L ∧ 3 ^ (v + D_3 + 11) ≤ 2 ^ (L - u) := by
  have h2u_le : (2 : ℝ) ^ u ≤ (2 : ℝ) ^ ((1 - ε) * (L : ℝ)) := by
    have h1 : (2 ^ u : ℕ) ≤ 2 ^ u * a * 3 ^ v := by
      calc 2 ^ u ≤ 2 ^ u * a := Nat.le_mul_of_pos_right _ ha_pos
        _ ≤ 2 ^ u * a * 3 ^ v := Nat.le_mul_of_pos_right _ (by positivity)
    exact (by exact_mod_cast h1 : (2 : ℝ) ^ u ≤ _).trans hr_bd
  have hu_le : u ≤ L := by
    have h1 : (2 : ℝ) ^ u ≤ (2 : ℝ) ^ L :=
      h2u_le.trans (by
        rw [← Real.rpow_natCast (2 : ℝ) L]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by exact_mod_cast h1)
  have h3v_le_2L : 3 ^ v ≤ 2 ^ L := by
    have h1 : (3 ^ v : ℕ) ≤ 2 ^ u * a * 3 ^ v := by
      calc 3 ^ v = 1 * 3 ^ v := (one_mul _).symm
        _ ≤ (2 ^ u * a) * 3 ^ v := Nat.mul_le_mul_right _ (Nat.mul_pos (by positivity) ha_pos)
    have h2 : (3 : ℝ) ^ v ≤ (2 : ℝ) ^ ((1 - ε) * (L : ℝ)) :=
      (by exact_mod_cast h1 : (3 : ℝ) ^ v ≤ _).trans hr_bd
    have h3 : (3 : ℝ) ^ v ≤ (2 : ℝ) ^ L :=
      h2.trans (by
        rw [← Real.rpow_natCast (2 : ℝ) L]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))
    exact_mod_cast h3
  have hdepth : 3 ^ (v + D_3 + 11) ≤ 2 ^ (L - u) := by
    have h3_le_4 : (3 : ℝ) ^ (D_3 + 11) ≤ (2 : ℝ) ^ (ε * (L : ℝ)) := by
      calc (3 : ℝ) ^ (D_3 + 11)
          ≤ (4 : ℝ) ^ (D_3 + 11) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ = (2 : ℝ) ^ (2 * ((D_3 : ℝ) + 11)) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, ← Real.rpow_natCast]
            push_cast; rfl
        _ ≤ (2 : ℝ) ^ (ε * (L : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2u3v : (2 : ℝ) ^ u * (3 : ℝ) ^ v ≤ (2 : ℝ) ^ ((1 - ε) * (L : ℝ)) := by
      have h1 : 2 ^ u * 3 ^ v ≤ 2 ^ u * a * 3 ^ v :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ ha_pos)
      exact (by exact_mod_cast h1 : (2 : ℝ) ^ u * (3 : ℝ) ^ v ≤ _).trans hr_bd
    have hmul : (2 : ℝ) ^ u * (3 : ℝ) ^ (v + D_3 + 11) ≤ (2 : ℝ) ^ L := by
      calc (2 : ℝ) ^ u * (3 : ℝ) ^ (v + D_3 + 11)
          = ((2 : ℝ) ^ u * (3 : ℝ) ^ v) * (3 : ℝ) ^ (D_3 + 11) := by
              rw [show v + D_3 + 11 = v + (D_3 + 11) by omega, pow_add]; ring
        _ ≤ (2 : ℝ) ^ ((1 - ε) * (L : ℝ)) * (2 : ℝ) ^ (ε * (L : ℝ)) :=
            mul_le_mul h2u3v h3_le_4 (by positivity) (by positivity)
        _ = (2 : ℝ) ^ L := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              show (1 - ε) * (L : ℝ) + ε * (L : ℝ) = (L : ℝ) by ring, Real.rpow_natCast]
    have hnat : 2 ^ u * 3 ^ (v + D_3 + 11) ≤ 2 ^ u * 2 ^ (L - u) := by
      rw [← pow_add, show u + (L - u) = L by omega]; exact_mod_cast hmul
    exact Nat.le_of_mul_le_mul_left hnat (by positivity)
  exact ⟨hu_le, h3v_le_2L, hdepth⟩

lemma tail_err_lt_half {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ L : ℕ in Filter.atTop,
      2 * Real.pi * (L : ℝ) / (3 * (2 : ℝ) ^ (ε * (L : ℝ))) < η := by
  have hpi : 2 * Real.pi / 3 ≤ (3 : ℝ) := by linarith [Real.pi_le_four]
  have h1 : ∀ᶠ L : ℕ in Filter.atTop, (3 * (L : ℝ)) / (2 : ℝ) ^ (ε * (L : ℝ)) < η := by
    have hL2 : 0 < ε * Real.log 2 := mul_pos hε (Real.log_pos (by norm_num))
    let M : ℝ := 6 / (η * ε * Real.log 2) + 1
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (M / (ε * Real.log 2)) + 1)] with L hL
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    set x : ℝ := ε * Real.log 2 * (L : ℝ)
    have hx_pos : 0 < x := by positivity
    have h2e : (2 : ℝ) ^ (ε * (L : ℝ)) = Real.exp x := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; dsimp only [x]; ring
    have hexp_ge : x ^ 2 / 2 ≤ Real.exp x := by
      have ht := Real.sum_le_exp_of_nonneg hx_pos.le 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at ht
      linarith
    have hx_gt : M < x := by
      have hc : M / (ε * Real.log 2) ≤ (Nat.ceil (M / (ε * Real.log 2)) : ℝ) := Nat.le_ceil _
      have hLr : (Nat.ceil (M / (ε * Real.log 2)) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hL
      have := (div_lt_iff₀ hL2).mp (hc.trans_lt (by linarith : (Nat.ceil (M / (ε * Real.log 2)) : ℝ) < (L : ℝ)))
      dsimp only [x]; linarith
    have h6 : 6 < η * (ε * Real.log 2) * x := by
      have hM_gt : 6 / (η * (ε * Real.log 2)) < x := by
        rw [show η * (ε * Real.log 2) = η * ε * Real.log 2 by ring]
        dsimp only [M] at hx_gt; linarith
      have := (div_lt_iff₀ (mul_pos hη hL2)).mp hM_gt
      linarith
    rw [h2e, div_lt_iff₀ (Real.exp_pos x)]
    have hmul : 6 * (L : ℝ) < η * x ^ 2 := by
      calc 6 * (L : ℝ) < (η * (ε * Real.log 2) * x) * (L : ℝ) :=
            mul_lt_mul_of_pos_right h6 hL_pos
        _ = η * x ^ 2 := by dsimp only [x]; ring
    nlinarith only [hmul, hexp_ge, hη]
  filter_upwards [h1] with L hL
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
  have hnum : 2 * Real.pi * (L : ℝ) / (3 * (2 : ℝ) ^ (ε * (L : ℝ))) ≤
      (3 * (L : ℝ)) / (2 : ℝ) ^ (ε * (L : ℝ)) := by
    rw [show 2 * Real.pi * (L : ℝ) / (3 * (2 : ℝ) ^ (ε * (L : ℝ))) =
      ((2 * Real.pi / 3) * (L : ℝ)) / (2 : ℝ) ^ (ε * (L : ℝ)) by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpi hL_nn) (by positivity)
  exact hnum.trans_lt hL

/-- **Theorem 4A (`0` Axioms, Sublinear-Cofactor High-Ray Vanishing Up to `(1 - ε) L`):**
For every `0 < ε ≤ 1 / 2` and every `K(L) = o(L)`, `‖ballotNu 0 0 L (r : ZMod (2^L))‖ → 0`
uniformly over all `{2, 3}`-smooth composite rays `r = ± 2^u * a * 3^v` with `Odd a`,
`¬ (3 ∣ a)`, `a < 3^{K(L)}`, and `|r| ≤ 2^{(1 - ε) L}`. -/
theorem unconditional_smooth_ray_sublinear_cofactor_vanishing
    (ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (K : ℕ → ℕ) (_hK1 : ∀ L, 1 ≤ K L)
    (hsub : Filter.Tendsto (fun L : ℕ => (K L : ℝ) / (L : ℝ)) Filter.atTop (nhds 0)) :
    ∀ η : ℝ, 0 < η → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ (u v a : ℕ) (r : ℤ),
        r.natAbs = 2 ^ u * a * 3 ^ v →
        (r.natAbs : ℝ) ≤ (2 : ℝ) ^ ((1 - ε) * (L : ℝ)) →
        Odd a → ¬ (3 ∣ a) → a < 3 ^ (K L) →
        ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ < η := by
  intro η hη
  let U : ℝ := max 18 (4 * max (Real.log (2 / η) / cRatioBL3) 1)
  let T : ℝ := max (Real.exp (Real.exp U)) (4 / ε)
  have hL_rat : ∀ᶠ L : ℕ in Filter.atTop,
      (8 * T / ε) * ((K L : ℝ) + 37) ≤ (L : ℝ) ∧
      48 ≤ ε * (L : ℝ) ∧
      2 * Real.pi * (L : ℝ) / (3 * (2 : ℝ) ^ (ε * (L : ℝ))) < η / 2 := by
    have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
    have hK_small : ∀ᶠ L : ℕ in Filter.atTop, (K L : ℝ) / (L : ℝ) < ε / (16 * T) := by
      have hlt := (Metric.tendsto_atTop.mp hsub) (ε / (16 * T)) (by positivity)
      filter_upwards [Filter.eventually_atTop.mpr hlt] with L hL
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hL
      exact hL
    filter_upwards [hK_small,
      Filter.eventually_ge_atTop (Nat.ceil (600 * T / ε) + 48),
      tail_err_lt_half hε_pos (half_pos hη)] with L hKs hLbig htail
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hT_ge1 : (1 : ℝ) ≤ T := (Real.one_le_exp (Real.exp_pos U).le).trans (le_max_left _ _)
    have hLr : 600 * T / ε ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (600 * T / ε) ≤ L))
    have hK_bd : (K L : ℝ) < (ε / (16 * T)) * (L : ℝ) := (div_lt_iff₀ hL_pos).mp hKs
    have h37_bd : (37 : ℝ) ≤ (ε / (16 * T)) * (L : ℝ) := by
      have h1 : 600 * T ≤ ε * (L : ℝ) := by linarith [(div_le_iff₀ hε_pos).mp hLr]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    have hsum : (8 * T / ε) * ((K L : ℝ) + 37) ≤ (L : ℝ) := by
      have : (K L : ℝ) + 37 ≤ (ε / (8 * T)) * (L : ℝ) := by
        have h2 : ε / (16 * T) * (L : ℝ) + ε / (16 * T) * (L : ℝ) = ε / (8 * T) * (L : ℝ) := by ring
        linarith
      calc (8 * T / ε) * ((K L : ℝ) + 37)
          ≤ (8 * T / ε) * ((ε / (8 * T)) * (L : ℝ)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = (L : ℝ) := by field_simp [hε_pos.ne', hT_pos.ne']
    refine ⟨hsum, ?_, htail⟩
    have := (div_le_iff₀ hε_pos).mp hLr; nlinarith
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hL_rat
  refine ⟨L₀, fun L hL u v a r hr_eq hr_bd ha_odd ha3 ha_lt => ?_⟩
  obtain ⟨hsum, h48, htail⟩ := hL₀ L hL
  have ha_pos : 1 ≤ a := by rcases ha_odd with ⟨t, rfl⟩; omega
  let D_3 : ℕ := Nat.floor (ε * (L : ℝ) / 4)
  have hD_lb : ε * (L : ℝ) / 4 - 1 ≤ (D_3 : ℝ) := (Nat.sub_one_lt_floor _).le
  have hD_ub : (D_3 : ℝ) ≤ ε * (L : ℝ) / 4 := Nat.floor_le (by positivity)
  have hD5 : 5 ≤ D_3 := by
    exact_mod_cast (by linarith : (5 : ℝ) ≤ (D_3 : ℝ))
  have hD_bd : (D_3 : ℝ) + 11 ≤ ε * (L : ℝ) / 2 := by linarith
  have ⟨hu_le, hv_le, hdepth⟩ := smooth_ray_depth_extract hε_pos hε_le ha_pos (hr_eq ▸ hr_bd) hD_bd
  set Q : ℝ := (D_3 : ℝ) / ((K L : ℝ) + 37)
  have hD_half : ε * (L : ℝ) / 8 ≤ (D_3 : ℝ) := by linarith
  have hQ_ge_T : T ≤ Q := by
    dsimp only [Q]
    rw [le_div_iff₀ (by positivity)]
    have h1 : T * ((K L : ℝ) + 37) ≤ (ε / 8) * (L : ℝ) := by
      have := mul_le_mul_of_nonneg_left hsum (div_nonneg hε_pos.le (by norm_num : (0 : ℝ) ≤ 8))
      have heq : (ε / 8) * ((8 * T / ε) * ((K L : ℝ) + 37)) = T * ((K L : ℝ) + 37) := by
        field_simp [hε_pos.ne']
      linarith
    linarith
  have hQ_ge_eU : Real.exp (Real.exp U) ≤ Q := (le_max_left _ _).trans hQ_ge_T
  have hT_ge17 : Real.exp (Real.exp 17) ≤ Real.exp (Real.exp U) :=
    Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by linarith [le_max_left 18 (4 * max (Real.log (2 / η) / cRatioBL3) 1)]))
  have hQ_ge17 : Real.exp (Real.exp 17) ≤ Q := hT_ge17.trans hQ_ge_eU
  set M_ratio : ℝ := 8 / ε
  have hMR_pos : 1 ≤ M_ratio := by dsimp only [M_ratio]; rw [one_le_div hε_pos]; linarith
  have htD : ((L - u : ℕ) : ℝ) ≤ M_ratio * (D_3 : ℝ) := by
    have h1 : ((L - u : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L u
    calc ((L - u : ℕ) : ℝ) ≤ (L : ℝ) := h1
      _ = (8 / ε) * (ε * (L : ℝ) / 8) := by field_simp [hε_pos.ne']
      _ ≤ M_ratio * (D_3 : ℝ) := mul_le_mul_of_nonneg_left hD_half (by positivity)
  have hMR_le : 8 * M_ratio * Q ≤ 16 * Q ^ 2 := by
    have hinv_le_Q : 4 / ε ≤ Q := (le_max_right _ _).trans hQ_ge_T
    have hQ_nn : 0 ≤ Q := by linarith [Real.exp_pos (Real.exp U)]
    have heq : 8 * M_ratio * Q = 16 * (4 / ε) * Q := by dsimp only [M_ratio]; ring
    rw [heq]; nlinarith
  have hL1 : 1 ≤ L := by
    by_contra h0; push Not at h0
    have hL0 : L = 0 := by omega
    subst hL0; norm_num at h48
  have hbd := norm_ballotNu_smooth_ray_le_exp hL1 hε_pos hr_eq hr_bd
    ha_odd ha3 ha_lt hu_le hv_le hD5 hdepth hMR_pos htD hQ_ge17 hMR_le
  dsimp only at hbd
  have hlogQ_ge : Real.exp U ≤ Real.log Q := by
    have := Real.log_le_log (Real.exp_pos _) hQ_ge_eU; rwa [Real.log_exp] at this
  have hll_ge : U ≤ Real.log (Real.log Q) := by
    have := Real.log_le_log (Real.exp_pos _) hlogQ_ge; rwa [Real.log_exp] at this
  have hlogQ_pos : 0 < Real.log Q := lt_of_lt_of_le (Real.exp_pos U) hlogQ_ge
  have hU_ge18 : 18 ≤ U := le_max_left _ _
  have hll_pos : 0 < Real.log (Real.log Q) := by linarith
  have hrat_ge : U / 2 ≤ Real.log Q / Real.log (Real.log Q) := by
    rw [div_le_div_iff₀ (by norm_num) hll_pos]
    have ht := Real.sum_le_exp_of_nonneg hll_pos.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at ht
    have hlog_ge_sq : Real.log (Real.log Q) ^ 2 / 2 ≤ Real.log Q := by
      have := Real.exp_log hlogQ_pos; linarith
    nlinarith
  have hexp_lt : Real.exp (-(2 * cRatioBL3) * (Real.log Q / Real.log (Real.log Q))) < η / 2 := by
    have hU_big : Real.log (2 / η) / cRatioBL3 < U / 2 := by
      have h1 : 4 * max (Real.log (2 / η) / cRatioBL3) 1 ≤ U := le_max_right _ _
      have h2 := le_max_left (Real.log (2 / η) / cRatioBL3) 1
      have h3 := le_max_right (Real.log (2 / η) / cRatioBL3) 1
      linarith
    have harg : -(2 * cRatioBL3) * (Real.log Q / Real.log (Real.log Q)) < -Real.log (2 / η) := by
      have hcp := cRatioBL3_pos
      have hmul := (div_lt_iff₀ hcp).mp (hU_big.trans_le hrat_ge)
      have hnn : 0 < Real.log Q / Real.log (Real.log Q) := div_pos hlogQ_pos hll_pos
      nlinarith only [hmul, hcp, hnn]
    calc Real.exp (-(2 * cRatioBL3) * (Real.log Q / Real.log (Real.log Q)))
        < Real.exp (-Real.log (2 / η)) := Real.exp_lt_exp.mpr harg
      _ = (2 / η)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = η / 2 := by field_simp [hη.ne']
  exact hbd.trans_lt (by linarith)

/-- Elementary factorization `n = 2^u * a * 3^v` with `Odd a` and `¬ (3 ∣ a)` for `n ≥ 1`. -/
private lemma nat_factor_two_three_smooth (n : ℕ) (hn : 1 ≤ n) :
    ∃ u v a : ℕ, n = 2 ^ u * a * 3 ^ v ∧ Odd a ∧ ¬ (3 ∣ a) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases h2 : 2 ∣ n
      · obtain ⟨m, rfl⟩ := h2
        obtain ⟨u, v, a, hm, ho, h3⟩ := ih m (by omega) (by omega)
        exact ⟨u + 1, v, a, by rw [hm, pow_succ']; ring, ho, h3⟩
      · by_cases h3 : 3 ∣ n
        · obtain ⟨m, rfl⟩ := h3
          obtain ⟨u, v, a, hm, ho, h3'⟩ := ih m (by omega) (by omega)
          exact ⟨u, v + 1, a, by rw [hm, pow_succ']; ring, ho, h3'⟩
        · exact ⟨0, 0, n, by simp, Nat.not_even_iff_odd.mp fun ⟨t, ht⟩ => h2 ⟨t, by omega⟩, h3⟩

/-- **Theorem 4B (`0` Axioms, Linear-Cofactor High-Ray Spectral Gap Up to `(1 - ε) L`):**
For every `0 < ε ≤ 1 / 2` and `0 < δ₃ ≤ ε ^ 2 * deltaBL3`, there exists `L₀` such that
`‖ballotNu 0 0 L (r : ZMod (2^L))‖ ≤ (1 + exp(-cRatioBL3 * log(1 / (ε * deltaBL3)) / log log(1 / (ε * deltaBL3)))) / 2 < 1`
uniformly for all `r = ± 2^u * a * 3^v` with `Odd a`, `¬ (3 ∣ a)`, `a < 3^{⌊δ₃ L⌋}`, and `|r| ≤ 2^{(1 - ε) L}`. -/
theorem unconditional_smooth_ray_linear_cofactor_spectral_gap
    (ε δ₃ : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (hδ_pos : 0 < δ₃) (hδ_le : δ₃ ≤ ε ^ 2 * deltaBL3) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ (u v a : ℕ) (r : ℤ),
        r.natAbs = 2 ^ u * a * 3 ^ v →
        (r.natAbs : ℝ) ≤ (2 : ℝ) ^ ((1 - ε) * (L : ℝ)) →
        Odd a → ¬ (3 ∣ a) → a < 3 ^ Nat.floor (δ₃ * (L : ℝ)) →
        ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ ≤
          (1 + Real.exp (-cRatioBL3 *
            (Real.log (1 / (ε * deltaBL3)) / Real.log (Real.log (1 / (ε * deltaBL3)))))) / 2 := by
  set Q₀ : ℝ := 1 / (ε * deltaBL3)
  set G : ℝ := Real.exp (-cRatioBL3 * (Real.log Q₀ / Real.log (Real.log Q₀)))
  have hQ0_ge : Real.exp (Real.exp 19) ≤ Q₀ := by
    dsimp only [Q₀, deltaBL3]
    rw [show 1 / (ε * Real.exp (-Real.exp 19)) = (1 / ε) * Real.exp (Real.exp 19) by
      rw [Real.exp_neg]; field_simp [hε_pos.ne']]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (by rw [one_le_div hε_pos]; linarith)
  have hlogQ0_ge : Real.exp 19 ≤ Real.log Q₀ := by
    have := Real.log_le_log (Real.exp_pos _) hQ0_ge; rwa [Real.log_exp] at this
  have hllQ0_ge : 19 ≤ Real.log (Real.log Q₀) := by
    have := Real.log_le_log (Real.exp_pos _) hlogQ0_ge; rwa [Real.log_exp] at this
  have hQ0_pos : 0 < Q₀ := lt_of_lt_of_le (Real.exp_pos _) hQ0_ge
  have hlogQ0_pos : 0 < Real.log Q₀ := lt_of_lt_of_le (Real.exp_pos _) hlogQ0_ge
  have hG_pos : 0 < G := Real.exp_pos _
  have hG_lt_one : G < 1 := by
    dsimp only [G]
    exact Real.exp_lt_one_iff.mpr (by
      have := mul_pos cRatioBL3_pos (div_pos hlogQ0_pos (by linarith : 0 < Real.log (Real.log Q₀)))
      linarith)
  have hev : ∀ᶠ L : ℕ in Filter.atTop,
      48 ≤ ε * (L : ℝ) ∧ 37 ≤ δ₃ * (L : ℝ) ∧
      2 * Real.pi * (L : ℝ) / (3 * (2 : ℝ) ^ (ε * (L : ℝ))) < (1 - G) / 2 := by
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (max (48 / ε) (37 / δ₃)) + 1),
      tail_err_lt_half hε_pos (half_pos (sub_pos.mpr hG_lt_one))] with L hL htail
    have hLr : max (48 / ε) (37 / δ₃) ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (max (48 / ε) (37 / δ₃)) ≤ L))
    refine ⟨by linarith [(div_le_iff₀ hε_pos).mp ((le_max_left _ _).trans hLr)],
      by linarith [(div_le_iff₀ hδ_pos).mp ((le_max_right _ _).trans hLr)], htail⟩
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨L₀, fun L hL u v a r hr_eq hr_bd ha_odd ha3 ha_lt => ?_⟩
  obtain ⟨h48, h37, htail⟩ := hL₀ L hL
  have ha_pos : 1 ≤ a := by rcases ha_odd with ⟨t, rfl⟩; omega
  let D_3 : ℕ := Nat.floor (ε * (L : ℝ) / 4)
  let K_a : ℕ := Nat.floor (δ₃ * (L : ℝ))
  have hD_lb : ε * (L : ℝ) / 4 - 1 ≤ (D_3 : ℝ) := (Nat.sub_one_lt_floor _).le
  have hD_ub : (D_3 : ℝ) ≤ ε * (L : ℝ) / 4 := Nat.floor_le (by positivity)
  have hD5 : 5 ≤ D_3 := by exact_mod_cast (by linarith : (5 : ℝ) ≤ (D_3 : ℝ))
  have hD_half : ε * (L : ℝ) / 8 ≤ (D_3 : ℝ) := by linarith
  have hD_bd : (D_3 : ℝ) + 11 ≤ ε * (L : ℝ) / 2 := by linarith
  have ⟨hu_le, hv_le, hdepth⟩ := smooth_ray_depth_extract hε_pos hε_le ha_pos (hr_eq ▸ hr_bd) hD_bd
  have hK_ub : (K_a : ℝ) + 37 ≤ 2 * δ₃ * (L : ℝ) := by
    have : (K_a : ℝ) ≤ δ₃ * (L : ℝ) := Nat.floor_le (by positivity)
    linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have : 0 < ε * (L : ℝ) := by linarith
    exact pos_of_mul_pos_right this hε_pos.le
  set Q : ℝ := (D_3 : ℝ) / ((K_a : ℝ) + 37)
  have hQ_ge_Q0_div : Q₀ / 16 ≤ Q := by
    dsimp only [Q, Q₀]
    calc 1 / (ε * deltaBL3) / 16
        = (ε * (L : ℝ) / 8) / (2 * (ε ^ 2 * deltaBL3) * (L : ℝ)) := by
            field_simp [hε_pos.ne', deltaBL3_pos.ne', hL_pos.ne']; ring
      _ ≤ (D_3 : ℝ) / ((K_a : ℝ) + 37) :=
            div_le_div₀ (by positivity) hD_half (by positivity) (by nlinarith)
  have hQ_ge17 : Real.exp (Real.exp 17) ≤ Q := by
    have he19 : 16 * Real.exp (Real.exp 17) ≤ Real.exp (Real.exp 19) := by
      have h17 : (17 : ℝ) ≤ Real.exp 17 := by linarith [Real.add_one_le_exp (17 : ℝ)]
      have h19 : Real.exp 17 + 16 ≤ Real.exp 19 := by
        rw [show (19 : ℝ) = 17 + 2 by norm_num, Real.exp_add]
        have he2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        nlinarith
      have he16 : (16 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
      calc 16 * Real.exp (Real.exp 17)
          ≤ Real.exp 16 * Real.exp (Real.exp 17) := mul_le_mul_of_nonneg_right he16 (Real.exp_pos _).le
        _ = Real.exp (16 + Real.exp 17) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (Real.exp 19) := Real.exp_le_exp.mpr (by linarith)
    linarith
  set M_ratio : ℝ := 8 / ε
  have hMR_pos : 1 ≤ M_ratio := by dsimp only [M_ratio]; rw [one_le_div hε_pos]; linarith
  have htD : ((L - u : ℕ) : ℝ) ≤ M_ratio * (D_3 : ℝ) := by
    have h1 : ((L - u : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L u
    calc ((L - u : ℕ) : ℝ) ≤ (L : ℝ) := h1
      _ = (8 / ε) * (ε * (L : ℝ) / 8) := by field_simp [hε_pos.ne']
      _ ≤ M_ratio * (D_3 : ℝ) := mul_le_mul_of_nonneg_left hD_half (by positivity)
  have hinv_le_Q : 4 / ε ≤ Q := by
    have hdb_small : 64 * deltaBL3 ≤ 1 := by
      unfold deltaBL3
      have h1 : (64 : ℝ) ≤ Real.exp 19 := by
        have ht := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 19) 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_ofNat] at ht
        linarith
      have h2 : (64 : ℝ) ≤ Real.exp (Real.exp 19) := h1.trans (by linarith [Real.add_one_le_exp (Real.exp 19)])
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
    have : 4 / ε ≤ Q₀ / 16 := by
      dsimp only [Q₀]
      rw [div_div, div_le_div_iff₀ hε_pos (mul_pos (mul_pos hε_pos deltaBL3_pos) (by norm_num))]
      nlinarith
    exact this.trans hQ_ge_Q0_div
  have hMR_le : 8 * M_ratio * Q ≤ 16 * Q ^ 2 := by
    have hQ_nn : 0 ≤ Q := by linarith [Real.exp_pos (Real.exp 17)]
    have heq : 8 * M_ratio * Q = 16 * (4 / ε) * Q := by dsimp only [M_ratio]; ring
    rw [heq]; nlinarith
  have hL1 : 1 ≤ L := by
    by_contra h0; push Not at h0
    have hL0 : L = 0 := by omega
    subst hL0; norm_num at h48
  have hbd := norm_ballotNu_smooth_ray_le_exp hL1 hε_pos hr_eq hr_bd
    ha_odd ha3 ha_lt hu_le hv_le hD5 hdepth hMR_pos htD hQ_ge17 hMR_le
  dsimp only at hbd
  -- Monotonicity of x ↦ log x / log log x for x ≥ exp(exp 1):
  have hrat_mono : ∀ {x y : ℝ}, Real.exp (Real.exp 1) ≤ x → x ≤ y →
      Real.log x / Real.log (Real.log x) ≤ Real.log y / Real.log (Real.log y) := by
    intro x y hx hxy
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
    have hlu : Real.exp 1 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hx; rwa [Real.log_exp] at this
    have hlu_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 1) hlu
    have hlv : Real.log x ≤ Real.log y := Real.log_le_log hx_pos hxy
    have hlv_pos : 0 < Real.log y := lt_of_lt_of_le hlu_pos hlv
    have hllu : 1 ≤ Real.log (Real.log x) := by
      have := Real.log_le_log (Real.exp_pos 1) hlu; rwa [Real.log_exp] at this
    have hllv : Real.log (Real.log x) ≤ Real.log (Real.log y) := Real.log_le_log hlu_pos hlv
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hd : Real.log (Real.log y) - Real.log (Real.log x) ≤
        (Real.log y - Real.log x) / Real.log x := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hlv_pos hlu_pos)
      rw [Real.log_div hlv_pos.ne' hlu_pos.ne'] at h1
      have h2 : Real.log y / Real.log x - 1 = (Real.log y - Real.log x) / Real.log x := by
        field_simp [hlu_pos.ne']
      linarith
    have hmul := mul_le_mul_of_nonneg_left hd hlu_pos.le
    rw [mul_div_cancel₀ _ hlu_pos.ne'] at hmul
    nlinarith only [hmul, hllu, hlv, hlu_pos]
  have hQ0d_ge_e1 : Real.exp (Real.exp 1) ≤ Q₀ / 16 := by
    have h1 : 16 * Real.exp (Real.exp 1) ≤ Real.exp (Real.exp 19) := by
      have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have he19 : (19 : ℝ) ≤ Real.exp 19 := by linarith [Real.add_one_le_exp (19 : ℝ)]
      have he16 : (16 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
      calc 16 * Real.exp (Real.exp 1)
          ≤ Real.exp 16 * Real.exp 3 := mul_le_mul he16 (Real.exp_le_exp.mpr he1) (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp 19 := by rw [← Real.exp_add]; norm_num
        _ ≤ Real.exp (Real.exp 19) := Real.exp_le_exp.mpr he19
    linarith
  have hlog_Q0d : (1 / 2 : ℝ) * (Real.log Q₀ / Real.log (Real.log Q₀)) ≤
      Real.log (Q₀ / 16) / Real.log (Real.log (Q₀ / 16)) := by
    have h16 : Real.log 16 < 3 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
    have hlQ0d_ge : Real.exp 1 ≤ Real.log (Q₀ / 16) := by
      have := Real.log_le_log (Real.exp_pos _) hQ0d_ge_e1; rwa [Real.log_exp] at this
    have hlQ0d_pos : 0 < Real.log (Q₀ / 16) := lt_of_lt_of_le (Real.exp_pos 1) hlQ0d_ge
    have hll_pos : 0 < Real.log (Real.log (Q₀ / 16)) := by
      have := Real.log_le_log (Real.exp_pos 1) hlQ0d_ge; rw [Real.log_exp] at this; linarith
    have hll_le : Real.log (Real.log (Q₀ / 16)) ≤ Real.log (Real.log Q₀) :=
      Real.log_le_log hlQ0d_pos (Real.log_le_log (by positivity) (by linarith))
    have hnum : (1 / 2 : ℝ) * Real.log Q₀ ≤ Real.log (Q₀ / 16) := by
      rw [Real.log_div hQ0_pos.ne' (by norm_num)]
      have : (6 : ℝ) ≤ Real.log Q₀ := by linarith [Real.add_one_le_exp (19 : ℝ)]
      linarith
    have hllQ0_pos : 0 < Real.log (Real.log Q₀) := by linarith
    have hrw1 : (1 / 2 : ℝ) * (Real.log Q₀ / Real.log (Real.log Q₀)) =
        ((1 / 2 : ℝ) * Real.log Q₀) / Real.log (Real.log Q₀) := by ring
    rw [hrw1]
    exact (div_le_div_of_nonneg_right hnum hllQ0_pos.le).trans
      (div_le_div_of_nonneg_left hlQ0d_pos.le hll_pos hll_le)
  have hQ_rat : (1 / 2 : ℝ) * (Real.log Q₀ / Real.log (Real.log Q₀)) ≤
      Real.log Q / Real.log (Real.log Q) := hlog_Q0d.trans (hrat_mono hQ0d_ge_e1 hQ_ge_Q0_div)
  have hexp_le : Real.exp (-(2 * cRatioBL3) * (Real.log Q / Real.log (Real.log Q))) ≤ G := by
    dsimp only [G]
    exact Real.exp_le_exp.mpr (by nlinarith only [cRatioBL3_pos, hQ_rat])
  have hmid : (1 - G) / 2 + G = (1 + G) / 2 := by ring
  exact hbd.trans (by linarith only [htail, hexp_le, hmid])

/-- **Theorem 4C (`0` Axioms, Fixed-Shift Extension of Theorems 4A & 4B):**
Extends both sublinear vanishing and linear-cofactor spectral gap up to `(1 - ε) L` to every
fixed nonzero integer shift `c * r`. -/
theorem unconditional_smooth_ray_shifted_vanishing_and_gap
    (c : ℤ) (hc : c ≠ 0) (ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 2) :
    (∀ (K : ℕ → ℕ), (∀ L, 1 ≤ K L) →
      Filter.Tendsto (fun L : ℕ => (K L : ℝ) / (L : ℝ)) Filter.atTop (nhds 0) →
      ∀ η : ℝ, 0 < η → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
        ∀ (u v a : ℕ) (r : ℤ),
          r.natAbs = 2 ^ u * a * 3 ^ v →
          (r.natAbs : ℝ) ≤ (2 : ℝ) ^ ((1 - ε) * (L : ℝ)) →
          Odd a → ¬ (3 ∣ a) → a < 3 ^ (K L) →
          ‖ballotNu 0 0 L (((c * r : ℤ) : ZMod (2 ^ L)))‖ < η) ∧
    (∀ δ₃ : ℝ, 0 < δ₃ → δ₃ ≤ ε ^ 2 * deltaBL3 / 8 →
      ∃ (γ : ℝ) (L₀ : ℕ), γ < 1 ∧ ∀ L : ℕ, L₀ ≤ L →
        ∀ (u v a : ℕ) (r : ℤ),
          r.natAbs = 2 ^ u * a * 3 ^ v →
          (r.natAbs : ℝ) ≤ (2 : ℝ) ^ ((1 - ε) * (L : ℝ)) →
          Odd a → ¬ (3 ∣ a) → a < 3 ^ Nat.floor (δ₃ * (L : ℝ)) →
          ‖ballotNu 0 0 L (((c * r : ℤ) : ZMod (2 ^ L)))‖ ≤ γ) := by
  have hc_pos : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc
  obtain ⟨u_c, v_c, a_c, hc_fac, ha_c_odd, ha_c_3⟩ := nat_factor_two_three_smooth c.natAbs hc_pos
  set K_c : ℕ := Nat.log 3 a_c + 1
  have ha_c_lt : a_c < 3 ^ K_c := Nat.lt_pow_succ_log_self (by decide : 1 < 3) a_c
  have hc_pow : ∃ L_c : ℕ, ∀ L : ℕ, L_c ≤ L → (c.natAbs : ℝ) ≤ (2 : ℝ) ^ ((ε / 2) * (L : ℝ)) := by
    refine ⟨Nat.ceil (2 * (Nat.log 2 c.natAbs + 1 : ℝ) / ε), fun L hL => ?_⟩
    have hc_le : (c.natAbs : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 c.natAbs + 1 : ℝ) := by
      rw [show (Nat.log 2 c.natAbs + 1 : ℝ) = ((Nat.log 2 c.natAbs + 1 : ℕ) : ℝ) by push_cast; rfl,
        Real.rpow_natCast]
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) c.natAbs).le
    refine hc_le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hLr : 2 * (Nat.log 2 c.natAbs + 1 : ℝ) / ε ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hL)
    have := (div_le_iff₀ hε_pos).mp hLr; linarith
  obtain ⟨L_c, hL_c⟩ := hc_pow
  constructor
  · intro K hK1 hsub η hη
    let K' : ℕ → ℕ := fun L => K L + K_c
    have hsub' : Filter.Tendsto (fun L : ℕ => (K' L : ℝ) / (L : ℝ)) Filter.atTop (nhds 0) := by
      have hconst : Filter.Tendsto (fun L : ℕ => (K_c : ℝ) / (L : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have heq : (fun L : ℕ => (K' L : ℝ) / (L : ℝ)) =
          fun L : ℕ => (K L : ℝ) / (L : ℝ) + (K_c : ℝ) / (L : ℝ) := by
        funext L; dsimp only [K']; push_cast; ring
      rw [heq]; simpa using hsub.add hconst
    obtain ⟨L₀, hL₀⟩ := unconditional_smooth_ray_sublinear_cofactor_vanishing
      (ε / 2) (by linarith) (by linarith) K' (fun L => by dsimp only [K']; omega) hsub' η hη
    refine ⟨max L₀ L_c, fun L hL u v a r hr_eq hr_bd ha_odd ha3 ha_lt => ?_⟩
    have hcr_eq : (c * r).natAbs = 2 ^ (u + u_c) * (a * a_c) * 3 ^ (v + v_c) := by
      rw [Int.natAbs_mul, hc_fac, hr_eq, pow_add, pow_add]; ring
    have hcr_bd : ((c * r).natAbs : ℝ) ≤ (2 : ℝ) ^ ((1 - ε / 2) * (L : ℝ)) := by
      rw [Int.natAbs_mul, Nat.cast_mul]
      calc (c.natAbs : ℝ) * (r.natAbs : ℝ)
          ≤ (2 : ℝ) ^ ((ε / 2) * (L : ℝ)) * (2 : ℝ) ^ ((1 - ε) * (L : ℝ)) :=
            mul_le_mul (hL_c L (le_trans (le_max_right _ _) hL)) hr_bd (by positivity) (by positivity)
        _ = (2 : ℝ) ^ ((1 - ε / 2) * (L : ℝ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    have ha_mul_3 : ¬ (3 ∣ a * a_c) := fun hd =>
      (Nat.prime_three.dvd_mul.mp hd).elim ha3 ha_c_3
    have ha_mul_lt : a * a_c < 3 ^ K' L := by
      dsimp only [K']; rw [pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt ha_lt ha_c_lt
    exact hL₀ L (le_trans (le_max_left _ _) hL) (u + u_c) (v + v_c) (a * a_c) (c * r)
      hcr_eq hcr_bd (ha_odd.mul ha_c_odd) ha_mul_3 ha_mul_lt
  · intro δ₃ hδ_pos hδ_le
    have h2δ_le : 2 * δ₃ ≤ (ε / 2) ^ 2 * deltaBL3 := by linarith
    obtain ⟨L₀, hL₀⟩ := unconditional_smooth_ray_linear_cofactor_spectral_gap
      (ε / 2) (2 * δ₃) (by linarith) (by linarith) (by linarith) h2δ_le
    set Q₀ : ℝ := 1 / ((ε / 2) * deltaBL3)
    set γ : ℝ := (1 + Real.exp (-cRatioBL3 * (Real.log Q₀ / Real.log (Real.log Q₀)))) / 2
    have hγ_lt : γ < 1 := by
      have hQ0_ge : Real.exp (Real.exp 19) ≤ Q₀ := by
        dsimp only [Q₀, deltaBL3]
        rw [show 1 / ((ε / 2) * Real.exp (-Real.exp 19)) = (2 / ε) * Real.exp (Real.exp 19) by
          rw [Real.exp_neg]; field_simp [hε_pos.ne']]
        exact le_mul_of_one_le_left (Real.exp_pos _).le (by rw [one_le_div (by linarith)]; linarith)
      have hl : Real.exp 19 ≤ Real.log Q₀ := by
        have := Real.log_le_log (Real.exp_pos _) hQ0_ge; rwa [Real.log_exp] at this
      have hll : 19 ≤ Real.log (Real.log Q₀) := by
        have := Real.log_le_log (Real.exp_pos _) hl; rwa [Real.log_exp] at this
      have hneg : -cRatioBL3 * (Real.log Q₀ / Real.log (Real.log Q₀)) < 0 := by
        have := mul_pos cRatioBL3_pos (div_pos (lt_of_lt_of_le (Real.exp_pos 19) hl) (by linarith))
        linarith
      dsimp only [γ]; linarith [Real.exp_lt_one_iff.mpr hneg]
    refine ⟨γ, max (max L₀ L_c) (Nat.ceil ((K_c + 1 : ℝ) / δ₃)), hγ_lt,
      fun L hL u v a r hr_eq hr_bd ha_odd ha3 ha_lt => ?_⟩
    have hcr_eq : (c * r).natAbs = 2 ^ (u + u_c) * (a * a_c) * 3 ^ (v + v_c) := by
      rw [Int.natAbs_mul, hc_fac, hr_eq, pow_add, pow_add]; ring
    have hcr_bd : ((c * r).natAbs : ℝ) ≤ (2 : ℝ) ^ ((1 - ε / 2) * (L : ℝ)) := by
      rw [Int.natAbs_mul, Nat.cast_mul]
      calc (c.natAbs : ℝ) * (r.natAbs : ℝ)
          ≤ (2 : ℝ) ^ ((ε / 2) * (L : ℝ)) * (2 : ℝ) ^ ((1 - ε) * (L : ℝ)) :=
            mul_le_mul (hL_c L (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL))
              hr_bd (by positivity) (by positivity)
        _ = (2 : ℝ) ^ ((1 - ε / 2) * (L : ℝ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    have ha_mul_3 : ¬ (3 ∣ a * a_c) := fun hd =>
      (Nat.prime_three.dvd_mul.mp hd).elim ha3 ha_c_3
    have hfl_le : Nat.floor (δ₃ * (L : ℝ)) + K_c ≤ Nat.floor ((2 * δ₃) * (L : ℝ)) := by
      have hLr : (K_c + 1 : ℝ) / δ₃ ≤ (L : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hL))
      have hK_bd : (K_c + 1 : ℝ) ≤ δ₃ * (L : ℝ) := by linarith [(div_le_iff₀ hδ_pos).mp hLr]
      have hf1 : (Nat.floor (δ₃ * (L : ℝ)) : ℝ) ≤ δ₃ * (L : ℝ) := Nat.floor_le (by positivity)
      exact Nat.le_floor (by push_cast; linarith)
    have ha_mul_lt : a * a_c < 3 ^ Nat.floor ((2 * δ₃) * (L : ℝ)) := by
      refine (Nat.mul_lt_mul_of_lt_of_lt ha_lt ha_c_lt).trans_le ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) hfl_le
    exact hL₀ L (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL)
      (u + u_c) (v + v_c) (a * a_c) (c * r)
      hcr_eq hcr_bd (ha_odd.mul ha_c_odd) ha_mul_3 ha_mul_lt

end

end CollatzAnalytic.UnconditionalHighRayBallotVanishingBase

/- APAF Bioinformatics | UnconditionalHighRayBallotVanishingBase.lean | Approved | 2026-12-20 -/
