/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.UnconditionalFullDimensionPerturbedRayBase

/-!
# Linear-Cofactor Spectral Gap & Zero-Collision Full-Dimension Witness (`#608` Base 4B)

Proves Theorems 4B and 4C unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`)
on the actual unweighted Collatz strict-ballot tree `C_L`:
- **Theorem 4B (`unconditional_perturbed_smooth_ray_linear_cofactor_gap`)**
- **Theorem 4C (`unconditional_full_dimension_zero_collision_ballot_vanishing`)**
-/

namespace CollatzAnalytic.UnconditionalFullDimensionLinearGapAndWitnessBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.BallotSlackConcentrationBase
open CollatzAnalytic.UnconditionalMinLoud3RatioBase
open CollatzAnalytic.UnconditionalHighRayBallotVanishingBase
open CollatzAnalytic.UnconditionalFullDimensionPerturbedRayBase

theorem unconditional_perturbed_smooth_ray_linear_cofactor_gap
    (ε δ₃ : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (hδ_pos : 0 < δ₃) (hδ_le : δ₃ ≤ ε ^ 2 * deltaBL3 / 32) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ (t₀ u v a : ℕ) (r_base b : ℤ),
        t₀ ≤ Nat.floor ((1 - ε) * (L : ℝ)) →
        u ≤ Nat.floor (ε * (L : ℝ) / 4) →
        r_base.natAbs = 2 ^ u * a * 3 ^ v →
        (r_base.natAbs : ℝ) ≤ (2 : ℝ) ^ ((1 - ε / 2) * (L : ℝ)) →
        Odd a → ¬ (3 ∣ a) → a < 3 ^ Nat.floor (δ₃ * (L : ℝ)) →
        ballotMinM t₀ ≤ v + Nat.floor (δ₃ * (L : ℝ)) →
        ‖ballotNu 0 0 L (((r_base + (2 : ℤ) ^ (L - t₀) * b : ℤ) : ZMod (2 ^ L)))‖ ≤
          (1 + Real.exp (-cRatioBL3 *
            (Real.log (1 / (ε * deltaBL3)) / Real.log (Real.log (1 / (ε * deltaBL3)))))) / 2 := by
  set Q₀ : ℝ := 1 / (ε * deltaBL3)
  set γ₀ : ℝ := Real.exp (-cRatioBL3 * (Real.log Q₀ / Real.log (Real.log Q₀)))
  have hQ₀_ge19 : Real.exp (Real.exp 19) ≤ Q₀ := by
    dsimp only [Q₀, deltaBL3]
    rw [show 1 / (ε * Real.exp (-Real.exp 19)) = (1 / ε) * Real.exp (Real.exp 19) by
      rw [Real.exp_neg]; field_simp [hε_pos.ne']]
    have h1e : 1 ≤ 1 / ε := (one_le_div hε_pos).mpr (by linarith)
    nlinarith [Real.exp_pos (Real.exp 19)]
  have hγ₀_pos : 0 < γ₀ := Real.exp_pos _
  have hγ₀_lt1 : γ₀ < 1 := by
    dsimp only [γ₀]
    rw [Real.exp_lt_one_iff]
    have hlogQ_ge : Real.exp 19 ≤ Real.log Q₀ := by
      have := Real.log_le_log (Real.exp_pos _) hQ₀_ge19; rwa [Real.log_exp] at this
    have hll_ge : 19 ≤ Real.log (Real.log Q₀) := by
      have := Real.log_le_log (Real.exp_pos _) hlogQ_ge; rwa [Real.log_exp] at this
    have hdiv_pos : 0 < Real.log Q₀ / Real.log (Real.log Q₀) :=
      div_pos (lt_of_lt_of_le (Real.exp_pos 19) hlogQ_ge) (by linarith)
    nlinarith only [cRatioBL3_pos, hdiv_pos]
  set η_gap : ℝ := (1 - γ₀) / 4
  have hη_pos : 0 < η_gap := by dsimp only [η_gap]; linarith
  have htr_ev := tail_err_lt_half (ε := ε / 2) (η := η_gap) (by positivity) hη_pos
  have hsl_ev := slack_tail_lt_of_rpow23 (η := η_gap) hη_pos
  have hL23_le_lin : ∀ᶠ L : ℕ in Filter.atTop,
      (L : ℝ) ^ (2 / 3 : ℝ) + 1 ≤ δ₃ * (L : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ((2 / δ₃) ^ 3) + 1)] with L hL
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have h1 : (2 / δ₃) ^ 3 ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil _ ≤ L))
    have hL13 : 2 / δ₃ ≤ (L : ℝ) ^ (1 / 3 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 / δ₃),
        show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h
      exact h
    have hmul : (L : ℝ) ^ (2 / 3 : ℝ) * (L : ℝ) ^ (1 / 3 : ℝ) = (L : ℝ) := by
      rw [← Real.rpow_add hL_pos]; norm_num
    have h2 : (L : ℝ) ^ (2 / 3 : ℝ) ≤ (δ₃ / 2) * (L : ℝ) := by
      have h3 := mul_le_mul_of_nonneg_left hL13 (Real.rpow_nonneg hL_pos.le (2 / 3 : ℝ))
      rw [hmul] at h3
      have hcancel : (δ₃ / 2) * (2 / δ₃) = 1 := by field_simp [hδ_pos.ne']
      calc (L : ℝ) ^ (2 / 3 : ℝ)
          = (L : ℝ) ^ (2 / 3 : ℝ) * (2 / δ₃) * (δ₃ / 2) := by
              rw [mul_assoc, mul_comm (2 / δ₃), hcancel, mul_one]
        _ ≤ (L : ℝ) * (δ₃ / 2) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = (δ₃ / 2) * (L : ℝ) := by ring
    have h4 : 1 ≤ (δ₃ / 2) * (L : ℝ) := by
      have hgt1 : 1 ≤ 2 / δ₃ := by
        rw [one_le_div hδ_pos]
        have hd_lt : deltaBL3 < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.exp_pos 19])
        nlinarith only [hδ_le, hε_le, hd_lt, hε_pos]
      have h2d : 2 / δ₃ ≤ (L : ℝ) := by
        have hcube : 2 / δ₃ ≤ (2 / δ₃) ^ 3 := by
          have hs : 2 / δ₃ ≤ (2 / δ₃) * (2 / δ₃) := by nlinarith only [hgt1]
          have hc : (2 / δ₃) * (2 / δ₃) ≤ (2 / δ₃) * (2 / δ₃) * (2 / δ₃) := by
            nlinarith only [hgt1, hs]
          nlinarith only [hs, hc]
        linarith
      have hmul2 : 2 ≤ (L : ℝ) * δ₃ := (div_le_iff₀ hδ_pos).mp h2d
      linarith
    linarith
  have hall : ∀ᶠ L : ℕ in Filter.atTop,
      ∀ (t₀ u v a : ℕ) (r_base b : ℤ),
        t₀ ≤ Nat.floor ((1 - ε) * (L : ℝ)) →
        u ≤ Nat.floor (ε * (L : ℝ) / 4) →
        r_base.natAbs = 2 ^ u * a * 3 ^ v →
        (r_base.natAbs : ℝ) ≤ (2 : ℝ) ^ ((1 - ε / 2) * (L : ℝ)) →
        Odd a → ¬ (3 ∣ a) → a < 3 ^ Nat.floor (δ₃ * (L : ℝ)) →
        ballotMinM t₀ ≤ v + Nat.floor (δ₃ * (L : ℝ)) →
        ‖ballotNu 0 0 L (((r_base + (2 : ℤ) ^ (L - t₀) * b : ℤ) : ZMod (2 ^ L)))‖ ≤
          (1 + Real.exp (-cRatioBL3 *
            (Real.log (1 / (ε * deltaBL3)) / Real.log (Real.log (1 / (ε * deltaBL3)))))) / 2 := by
    filter_upwards [htr_ev, hsl_ev, hL23_le_lin,
      Filter.eventually_ge_atTop (max 64 (max (Nat.ceil (240 / ε) + 1) (Nat.ceil (37 / δ₃) + 1)))]
      with L htr hsl h23 hLbig
    intro t₀ u v a r_base b ht₀_fl hu_fl hr_eq hr_bd ha_odd ha3 ha_lt hv_lo
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hL_ge240 : 240 / ε ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (240 / ε) ≤ L))
    have heL_ge : 240 ≤ ε * (L : ℝ) := by
      have := (div_le_iff₀ hε_pos).mp hL_ge240; linarith
    have hL_ge37 : 37 / δ₃ ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (37 / δ₃) ≤ L))
    have hdL_ge37 : 37 ≤ δ₃ * (L : ℝ) := by
      have := (div_le_iff₀ hδ_pos).mp hL_ge37; linarith
    set D_3 : ℕ := Nat.floor (ε * (L : ℝ) / 4 - 11)
    have hD_le : (D_3 : ℝ) + 11 ≤ ε * (L : ℝ) / 4 := by linarith [Nat.floor_le (by linarith : 0 ≤ ε * (L : ℝ) / 4 - 11)]
    have hD_ge : ε * (L : ℝ) / 5 ≤ (D_3 : ℝ) := by
      have : ε * (L : ℝ) / 4 - 12 < (D_3 : ℝ) := by linarith [Nat.lt_floor_add_one (ε * (L : ℝ) / 4 - 11)]
      linarith
    have hD5 : 5 ≤ D_3 := by
      have : (5 : ℝ) ≤ (D_3 : ℝ) := by linarith
      exact_mod_cast this
    have ha_pos : 1 ≤ a := by rcases ha_odd with ⟨q, rfl⟩; omega
    have hr_bd' : ((2 ^ u * a * 3 ^ v : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((1 - ε / 2) * (L : ℝ)) := by rwa [← hr_eq]
    obtain ⟨hu_le, hv_le, hdepth⟩ := smooth_ray_depth_extract_half hε_pos hε_le ha_pos hr_bd' hD_le
    have ht₀_r : (t₀ : ℝ) ≤ (1 - ε) * (L : ℝ) := by
      have hf : (t₀ : ℝ) ≤ (Nat.floor ((1 - ε) * (L : ℝ)) : ℝ) := by exact_mod_cast ht₀_fl
      exact hf.trans (Nat.floor_le (by nlinarith only [hε_le, hL_pos]))
    have hu_r : (u : ℝ) ≤ ε * (L : ℝ) / 4 := by
      have hf : (u : ℝ) ≤ (Nat.floor (ε * (L : ℝ) / 4) : ℝ) := by exact_mod_cast hu_fl
      exact hf.trans (Nat.floor_le (by positivity))
    have ht₀_le : t₀ ≤ L := by exact_mod_cast (by nlinarith : (t₀ : ℝ) ≤ (L : ℝ))
    have ht₀_stop : t₀ ≤ L - u := by
      have : t₀ + u ≤ L := by exact_mod_cast (by nlinarith : (t₀ : ℝ) + (u : ℝ) ≤ (L : ℝ))
      omega
    set G : ℕ := Nat.floor (δ₃ * (L : ℝ))
    have hG8 : 8 ≤ G := by
      have : 36 < (G : ℝ) := by linarith [Nat.lt_floor_add_one (δ₃ * (L : ℝ))]
      have : 8 ≤ G := by exact_mod_cast (by linarith : (8 : ℝ) ≤ (G : ℝ))
      exact this
    have hG_ge23 : Nat.ceil ((L : ℝ) ^ (2 / 3 : ℝ)) ≤ G := by
      have hc : (Nat.ceil ((L : ℝ) ^ (2 / 3 : ℝ)) : ℝ) ≤ (L : ℝ) ^ (2 / 3 : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have := Nat.le_floor (hc.trans h23)
      exact this
    have hG_le : (G : ℝ) ≤ δ₃ * (L : ℝ) := Nat.floor_le (by positivity)
    set Q : ℝ := (D_3 : ℝ) / ((G : ℝ) + 4 * (G : ℝ) + 37)
    have hQ_ge_Q0 : Q₀ ≤ Q := by
      have hden_le : (G : ℝ) + 4 * (G : ℝ) + 37 ≤ 6 * δ₃ * (L : ℝ) := by linarith
      have h30 : Q₀ * (6 * δ₃ * (L : ℝ)) ≤ ε * (L : ℝ) / 5 := by
        have hmul : Q₀ * (6 * δ₃ * (L : ℝ)) = (6 * δ₃ / (ε * deltaBL3)) * (L : ℝ) := by
          dsimp only [Q₀]; ring
        rw [hmul]
        have hfrac : 6 * δ₃ / (ε * deltaBL3) ≤ ε / 5 := by
          rw [div_le_div_iff₀ (mul_pos hε_pos deltaBL3_pos) (by norm_num)]
          have hpos_p : 0 < ε ^ 2 * deltaBL3 := mul_pos (pow_pos hε_pos 2) deltaBL3_pos
          linarith
        nlinarith only [hfrac, hL_pos]
      dsimp only [Q]
      have hQ₀_pos : 0 < Q₀ := lt_of_lt_of_le (Real.exp_pos _) hQ₀_ge19
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [hden_le, h30, hD_ge, hQ₀_pos]
    have hQ_ge17 : Real.exp (Real.exp 17) ≤ Q :=
      (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by norm_num : (17 : ℝ) ≤ 19))).trans (hQ₀_ge19.trans hQ_ge_Q0)
    set M_ratio : ℝ := 6 / ε
    have hMR_pos : 1 ≤ M_ratio := by dsimp only [M_ratio]; rw [one_le_div hε_pos]; linarith
    have htD : ((L - u : ℕ) : ℝ) ≤ M_ratio * (D_3 : ℝ) := by
      have : ((L - u : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L u
      have hM_mul : M_ratio * (ε * (L : ℝ) / 5) = (6 / 5 : ℝ) * (L : ℝ) := by
        dsimp only [M_ratio]; field_simp [hε_pos.ne']
      nlinarith only [this, hD_ge, hM_mul, show (0 : ℝ) < M_ratio by positivity]
    have hMR_le : 8 * M_ratio * Q ≤ 16 * Q ^ 2 := by
      have hQ_3e : 3 / ε ≤ Q := by
        have hd_lt : deltaBL3 ≤ 1 / 3 := by
          have h1 : (3 : ℝ) ≤ Real.exp 19 := by linarith [Real.add_one_le_exp (19 : ℝ)]
          have h2 : (3 : ℝ) ≤ Real.exp (Real.exp 19) := by linarith [Real.add_one_le_exp (Real.exp 19)]
          dsimp only [deltaBL3]; rw [Real.exp_neg, le_div_iff₀ (by norm_num)]
          have := inv_anti₀ (by norm_num : (0 : ℝ) < 3) h2
          linarith
        have : 3 / ε ≤ Q₀ := by
          dsimp only [Q₀]; rw [div_le_div_iff₀ hε_pos (mul_pos hε_pos deltaBL3_pos)]
          nlinarith only [hd_lt, hε_pos]
        exact this.trans hQ_ge_Q0
      have hQ_pos : 0 < Q := lt_of_lt_of_le (by positivity) hQ_3e
      have : 8 * M_ratio = 16 * (3 / ε) := by dsimp only [M_ratio]; ring
      nlinarith only [this, hQ_3e, hQ_pos]
    have hsplit := norm_ballotNu_perturbed_split_bound (L := L) (t₀ := t₀) (u := u) (v := v) (a := a)
      (K_a := G) (G := G) (D_3 := D_3) (r_base := r_base) (b := b) (ε := ε) (M_ratio := M_ratio)
      (η_tilt := min 1 ((G : ℝ) / (L : ℝ))) (by omega) ht₀_le hu_le ht₀_stop hv_le hr_eq hr_bd
      hε_pos ha_odd ha3 ha_lt hG8 hv_lo hD5 hdepth hMR_pos htD hQ_ge17 hMR_le
      (le_min (by norm_num) (by positivity)) (min_le_left _ _)
    have hmono_exp : Real.exp (-(2 * cRatioBL3) * (Real.log Q / Real.log (Real.log Q))) ≤ γ₀ := by
      dsimp only [γ₀]
      apply Real.exp_le_exp.mpr
      have hlogQ0_ge : Real.exp 19 ≤ Real.log Q₀ := by
        have := Real.log_le_log (Real.exp_pos _) hQ₀_ge19; rwa [Real.log_exp] at this
      have hlogQ_ge : Real.log Q₀ ≤ Real.log Q :=
        Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hQ₀_ge19) hQ_ge_Q0
      have hll0_ge : 19 ≤ Real.log (Real.log Q₀) := by
        have := Real.log_le_log (Real.exp_pos _) hlogQ0_ge; rwa [Real.log_exp] at this
      have hmono_f : Real.log Q₀ / Real.log (Real.log Q₀) ≤ Real.log Q / Real.log (Real.log Q) := by
        set a0 := Real.log Q₀; set a1 := Real.log Q
        have ha0_pos : 0 < a0 := lt_of_lt_of_le (Real.exp_pos 19) hlogQ0_ge
        have ha1_pos : 0 < a1 := lt_of_lt_of_le ha0_pos hlogQ_ge
        have hll_pos : 0 < Real.log a1 := lt_of_lt_of_le (by linarith) (Real.log_le_log ha0_pos hlogQ_ge)
        rw [div_le_div_iff₀ (by linarith) hll_pos]
        have hlog_sub : Real.log a1 - Real.log a0 ≤ (a1 - a0) / a0 := by
          have := Real.log_le_sub_one_of_pos (div_pos ha1_pos ha0_pos)
          rw [Real.log_div ha1_pos.ne' ha0_pos.ne'] at this
          have hrw : a1 / a0 - 1 = (a1 - a0) / a0 := by field_simp [ha0_pos.ne']
          linarith
        have hstep : a0 * (Real.log a1 - Real.log a0) ≤ a1 - a0 := by
          have := (le_div_iff₀ ha0_pos).mp hlog_sub; linarith
        have hstep2 : (a1 - a0) ≤ (a1 - a0) * Real.log a0 := by nlinarith only [hlogQ_ge, hll0_ge]
        nlinarith only [hstep, hstep2]
      have hdiv_nn : 0 ≤ Real.log Q / Real.log (Real.log Q) :=
        div_nonneg (lt_of_lt_of_le (Real.exp_pos 19) (hlogQ0_ge.trans hlogQ_ge)).le
          (lt_of_lt_of_le (by linarith) (Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 19) hlogQ0_ge) hlogQ_ge)).le
      nlinarith only [cRatioBL3_pos, hmono_f, hdiv_nn]
    have hsl_L := hsl t₀ G ht₀_le hG_ge23
    dsimp only [η_gap] at htr hsl_L
    linarith
  exact Filter.eventually_atTop.mp hall

/-- **Theorem 4C (`0` Axioms, Explicit Zero-Collision Full-Dimension `2^{\lfloor (1 - ε) L \rfloor}` Family):**
For every `0 < ε ≤ 1 / 2`, every `η > 0`, and every fixed nonzero `c : ℤ`, there exists `L₀` such
that for all `L ≥ L₀` there is an explicit zero-collision `Finset (ZMod (2^L))` of cardinality
`2^{\lfloor (1 - ε) L \rfloor}` on which `‖ballotNu 0 0 L r‖ < η` (and `‖ballotNu 0 0 L (c * r)‖ < η`). -/
theorem unconditional_full_dimension_zero_collision_ballot_vanishing
    (ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 2) (η : ℝ) (hη : 0 < η) :
    (∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∃ F : Finset (ZMod (2 ^ L)),
        F.card = 2 ^ Nat.floor ((1 - ε) * (L : ℝ)) ∧
        ∀ r ∈ F, ‖ballotNu 0 0 L r‖ < η) ∧
    (∀ c : ℤ, c ≠ 0 → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∃ F : Finset (ZMod (2 ^ L)),
        F.card = 2 ^ Nat.floor ((1 - ε) * (L : ℝ)) ∧
        ∀ r ∈ F, ‖ballotNu 0 0 L ((c : ZMod (2 ^ L)) * r)‖ < η) := by
  have hcard_coset : ∀ (L t₀ r0 : ℕ), t₀ ≤ L →
      ((Finset.range (2 ^ t₀)).image
        (fun b : ℕ => ((r0 + 2 ^ (L - t₀) * b : ℕ) : ZMod (2 ^ L)))).card = 2 ^ t₀ := by
    intro L t₀ r0 ht₀
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range _
    · intro b₁ hb₁ b₂ hb₂ heq
      have h1 : b₁ < 2 ^ t₀ := Finset.mem_range.mp hb₁
      have h2 : b₂ < 2 ^ t₀ := Finset.mem_range.mp hb₂
      have hsub : ((((r0 + 2 ^ (L - t₀) * b₁ : ℕ) : ℤ) - ((r0 + 2 ^ (L - t₀) * b₂ : ℕ) : ℤ) : ℤ) : ZMod (2 ^ L)) = 0 := by
        push_cast
        have h1' : ((r0 : ZMod (2 ^ L)) + (2 : ZMod (2 ^ L)) ^ (L - t₀) * (b₁ : ZMod (2 ^ L))) =
            ((r0 : ZMod (2 ^ L)) + (2 : ZMod (2 ^ L)) ^ (L - t₀) * (b₂ : ZMod (2 ^ L))) := by
          simpa using heq
        rw [h1', sub_self]
      have hdvd : (2 : ℤ) ^ L ∣ (2 : ℤ) ^ (L - t₀) * ((b₁ : ℤ) - (b₂ : ℤ)) := by
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ L)).mp hsub
        have heq_z : ((r0 + 2 ^ (L - t₀) * b₁ : ℕ) : ℤ) - ((r0 + 2 ^ (L - t₀) * b₂ : ℕ) : ℤ) =
            (2 : ℤ) ^ (L - t₀) * ((b₁ : ℤ) - (b₂ : ℤ)) := by push_cast; ring
        rw [heq_z] at h
        exact_mod_cast h
      have h2L : (2 : ℤ) ^ L = (2 : ℤ) ^ (L - t₀) * (2 : ℤ) ^ t₀ := by
        rw [← pow_add, show L - t₀ + t₀ = L by omega]
      rw [h2L] at hdvd
      have hd_t0 : (2 : ℤ) ^ t₀ ∣ ((b₁ : ℤ) - (b₂ : ℤ)) :=
        (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ (L - t₀) ≠ 0)).mp hdvd
      have hlt : ((b₁ : ℤ) - (b₂ : ℤ)).natAbs < ((2 : ℤ) ^ t₀).natAbs := by
        have h1z : (b₁ : ℤ) < (2 : ℤ) ^ t₀ := by exact_mod_cast h1
        have h2z : (b₂ : ℤ) < (2 : ℤ) ^ t₀ := by exact_mod_cast h2
        have habs : |(b₁ : ℤ) - (b₂ : ℤ)| < (2 : ℤ) ^ t₀ := by
          rw [abs_lt]; constructor <;> omega
        have hnat : (((b₁ : ℤ) - (b₂ : ℤ)).natAbs : ℤ) < (((2 : ℤ) ^ t₀).natAbs : ℤ) := by
          rw [Int.natCast_natAbs, Int.natCast_natAbs,
            abs_of_pos (pow_pos (by norm_num : (0 : ℤ) < 2) t₀)]
          exact habs
        exact_mod_cast hnat
      have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd_t0 hlt
      omega
  have hfac_exists : ∀ n : ℕ, 0 < n → ∃ u v a : ℕ, n = 2 ^ u * a * 3 ^ v ∧ Odd a ∧ ¬ (3 ∣ a) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro hn
        by_cases h2 : 2 ∣ n
        · obtain ⟨k, rfl⟩ := h2
          obtain ⟨u, v, a, hkeq, hodd, hn3⟩ := ih k (by omega) (by omega)
          refine ⟨u + 1, v, a, ?_, hodd, hn3⟩
          rw [pow_succ, hkeq]; ring
        · by_cases h3 : 3 ∣ n
          · obtain ⟨k, rfl⟩ := h3
            obtain ⟨u, v, a, hkeq, hodd, hn3⟩ := ih k (by omega) (by omega)
            refine ⟨u, v + 1, a, ?_, hodd, hn3⟩
            rw [pow_succ, hkeq]; ring
          · exact ⟨0, 0, n, by simp, Nat.not_even_iff_odd.mp (fun he => h2 he.two_dvd), h3⟩
  have hbuild : ∀ (c : ℤ), c ≠ 0 → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∃ F : Finset (ZMod (2 ^ L)),
        F.card = 2 ^ Nat.floor ((1 - ε) * (L : ℝ)) ∧
        ∀ r ∈ F, ‖ballotNu 0 0 L ((c : ZMod (2 ^ L)) * r)‖ < η := by
    intro c hc
    have hcn_pos : 0 < c.natAbs := Int.natAbs_pos.mpr hc
    obtain ⟨u_c, v_c, a_c, hfac_c, ha_c_odd, ha_c_n3⟩ := hfac_exists c.natAbs hcn_pos
    let K_const : ℕ := a_c + 1
    have hK_sub : Filter.Tendsto (fun L : ℕ => ((fun _ : ℕ => K_const) L : ℝ) / (L : ℝ))
        Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    obtain ⟨L₀, hL₀⟩ := unconditional_perturbed_smooth_ray_sublinear_vanishing
      ε hε_pos hε_le (fun _ => K_const) (fun _ => by dsimp only [K_const]; omega) hK_sub η hη
    let L_u : ℕ := Nat.ceil (4 * (u_c : ℝ) / ε) + 1
    let L_sz : ℕ := Nat.ceil (2 * ((3 * c.natAbs : ℕ) : ℝ) / (ε * Real.log 2)) + 1
    refine ⟨max L₀ (max L_u L_sz), fun L hL => ?_⟩
    set t₀ : ℕ := Nat.floor ((1 - ε) * (L : ℝ))
    have ht₀_le : t₀ ≤ L := by
      have : (t₀ : ℝ) ≤ (1 - ε) * (L : ℝ) := Nat.floor_le (by nlinarith)
      exact_mod_cast (by nlinarith : (t₀ : ℝ) ≤ (L : ℝ))
    set v₀ : ℕ := ballotMinM t₀
    refine ⟨(Finset.range (2 ^ t₀)).image (fun b : ℕ => ((3 ^ v₀ + 2 ^ (L - t₀) * b : ℕ) : ZMod (2 ^ L))),
      hcard_coset L t₀ (3 ^ v₀) ht₀_le, ?_⟩
    intro r hr
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hr
    have hu_fl : u_c ≤ Nat.floor (ε * (L : ℝ) / 4) := by
      refine Nat.le_floor ?_
      have hc1 : 4 * (u_c : ℝ) / ε ≤ (Nat.ceil (4 * (u_c : ℝ) / ε) : ℝ) := Nat.le_ceil _
      have hLr : (Nat.ceil (4 * (u_c : ℝ) / ε) : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (4 * (u_c : ℝ) / ε) ≤ L)
      have := (div_le_iff₀ hε_pos).mp (hc1.trans hLr); linarith
    have hr_base_eq : (c * ((3 ^ v₀ : ℕ) : ℤ)).natAbs = 2 ^ u_c * a_c * 3 ^ (v₀ + v_c) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, hfac_c, pow_add]; ring
    have hr_bd : ((c * ((3 ^ v₀ : ℕ) : ℤ)).natAbs : ℝ) ≤ (2 : ℝ) ^ ((1 - ε / 2) * (L : ℝ)) := by
      have h3v : (3 : ℝ) ^ v₀ ≤ 3 * (2 : ℝ) ^ ((1 - ε) * (L : ℝ)) := by
        have hp := three_pow_pred_ballotMinM_le_two_pow t₀
        have hv1 : 1 ≤ v₀ := ballotMinM_pos t₀
        have hnat : 3 ^ v₀ ≤ 3 * 2 ^ t₀ := by
          calc 3 ^ v₀ = 3 * 3 ^ (v₀ - 1) := by conv_lhs => rw [show v₀ = (v₀ - 1) + 1 by omega, pow_succ']
            _ ≤ 3 * 2 ^ t₀ := Nat.mul_le_mul_left 3 hp
        have h2t : (2 : ℝ) ^ t₀ ≤ (2 : ℝ) ^ ((1 - ε) * (L : ℝ)) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by nlinarith))
        calc (3 : ℝ) ^ v₀ ≤ 3 * (2 : ℝ) ^ t₀ := by exact_mod_cast hnat
          _ ≤ 3 * (2 : ℝ) ^ ((1 - ε) * (L : ℝ)) := by linarith
      have h3c_le : ((3 * c.natAbs : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((ε / 2) * (L : ℝ)) := by
        have hL_sz : Nat.ceil (2 * ((3 * c.natAbs : ℕ) : ℝ) / (ε * Real.log 2)) ≤ L := by
          have : L_sz ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL)
          dsimp only [L_sz] at this; omega
        have hc1 : 2 * ((3 * c.natAbs : ℕ) : ℝ) / (ε * Real.log 2) ≤ (L : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hL_sz)
        have hmul := (div_le_iff₀ (mul_pos hε_pos (Real.log_pos (by norm_num)))).mp hc1
        have hlog : Real.log ((3 * c.natAbs : ℕ) : ℝ) ≤ ((ε / 2) * (L : ℝ)) * Real.log 2 := by
          have h1 : Real.log ((3 * c.natAbs : ℕ) : ℝ) ≤ ((3 * c.natAbs : ℕ) : ℝ) := by
            linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((3 * c.natAbs : ℕ) : ℝ))]
          linarith
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hpos : (0 : ℝ) < ((3 * c.natAbs : ℕ) : ℝ) := by positivity
        rw [← Real.exp_log hpos]
        exact Real.exp_le_exp.mpr (by linarith)
      rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      calc (c.natAbs : ℝ) * (3 : ℝ) ^ v₀
          ≤ (c.natAbs : ℝ) * (3 * (2 : ℝ) ^ ((1 - ε) * (L : ℝ))) :=
              mul_le_mul_of_nonneg_left h3v (Nat.cast_nonneg _)
        _ = ((3 * c.natAbs : ℕ) : ℝ) * (2 : ℝ) ^ ((1 - ε) * (L : ℝ)) := by push_cast; ring
        _ ≤ (2 : ℝ) ^ ((ε / 2) * (L : ℝ)) * (2 : ℝ) ^ ((1 - ε) * (L : ℝ)) :=
              mul_le_mul_of_nonneg_right h3c_le (by positivity)
        _ = (2 : ℝ) ^ ((1 - ε / 2) * (L : ℝ)) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 1; ring
    have ha_lt_K : a_c < 3 ^ K_const := by
      dsimp only [K_const]
      have : ∀ n : ℕ, n < 3 ^ (n + 1) := fun n => by
        induction n with
        | zero => decide
        | succ n ih => rw [pow_succ]; omega
      exact this a_c
    have hcast : (c : ZMod (2 ^ L)) * ((3 ^ v₀ + 2 ^ (L - t₀) * b : ℕ) : ZMod (2 ^ L)) =
        (((c * ((3 ^ v₀ : ℕ) : ℤ) + (2 : ℤ) ^ (L - t₀) * (c * (b : ℤ)) : ℤ) : ZMod (2 ^ L))) := by
      push_cast; ring
    rw [hcast]
    exact hL₀ L (by omega) t₀ u_c (v₀ + v_c) a_c (c * ((3 ^ v₀ : ℕ) : ℤ)) (c * (b : ℤ))
      le_rfl hu_fl hr_base_eq hr_bd ha_c_odd ha_c_n3 ha_lt_K (by dsimp only [v₀]; omega)
  refine ⟨?_, hbuild⟩
  obtain ⟨L₀, hL₀⟩ := hbuild 1 one_ne_zero
  exact ⟨L₀, fun L hL => by
    obtain ⟨F, hcard, hall⟩ := hL₀ L hL
    exact ⟨F, hcard, fun r hr => by simpa using hall r hr⟩⟩

end

end CollatzAnalytic.UnconditionalFullDimensionLinearGapAndWitnessBase

/- APAF Bioinformatics | UnconditionalFullDimensionLinearGapAndWitnessBase.lean | Approved | 2026-12-20 -/
