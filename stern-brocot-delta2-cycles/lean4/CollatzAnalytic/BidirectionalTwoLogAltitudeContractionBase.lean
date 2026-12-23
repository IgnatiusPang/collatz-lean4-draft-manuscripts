/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.BugeaudLaurentTwoAdicRatioBase
import CollatzAnalytic.UnconditionalSubLog23RunPairAltitudeBase
import CollatzAnalytic.ThreeAdicLteAndAllRBackwardCapBase

/-!
# Bidirectional `2`-Adic + `3`-Adic Two-Log Altitude Contraction (`#622` Base 2)

Pairs `#606`'s forward `2`-adic Bugeaud-Laurent cap (`C_BL = 345,600`) with `#622` Base 1's
universal `∀ r ≥ 1` backward `3`-adic cap (`C_BL3 = 345,600`) to prove unconditionally
(`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`):

1. **`log2_3_tight_bounds_bi`:** `158/100 < log₂ 3 < 159/100` from `2^158 < 3^100 < 2^159`.
2. **`gammaBi_lt_gammaBL_lt_log2_3`:** `epsRunBi = 14/10^9` (`9.3333x` sharper than `#606`'s
   `1.5e-9`), giving `3/2 < gammaBi < gammaBL < log₂ 3` and strictly larger `2 / log gammaBi`.
3. **`unconditional_bidir_two_step_altitude_contraction`:** exact 4-case proof yielding
   `A₂ ≤ gammaBi ^ 2 * A₀ + 6` for every two consecutive positive `3x + 1` run-pairs.
4. **`unconditional_bidir_run_pair_chain_bounds`:** iterated `2m`-pair bounds on `A (2m)` and `S (2m)`.
5. **`side_b_pairwise_two_log_steady_state_adversary_floor`:** explicit constant-`η` adversary
   (`η_ss = 16 / 10^9`, `γ_ss = α - (α - 1) * η_ss > 3/2`) simultaneously satisfying both `C_BL`
   and `C_BL3` at every step.

Honest scope: sharpens `#606`'s constant `9.3333x` unconditionally; does **not** break past
`R(w) = Θ(log L)` or close the Collatz conjecture.
-/

namespace CollatzAnalytic.BidirectionalTwoLogAltitudeContractionBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.BugeaudLaurentTwoAdicRatioBase
open CollatzAnalytic.BugeaudLaurentThreeAdicRatioBase
open CollatzAnalytic.UnconditionalSubLog23RunPairAltitudeBase
open CollatzAnalytic.ThreeAdicLteAndAllRBackwardCapBase

/-! ## 1. Exact Constants & Tight `log₂ 3` Certificate -/

/-- Forward `2`-adic height-fraction threshold `η_fwd = 1 / 10^8`. -/
def etaFwdBi : ℝ := 1 / 100000000

/-- Backward `3`-adic height-fraction threshold `η_bwd = 1 / 160,000,000`. -/
def etaBwdBi : ℝ := 1 / 160000000

/-- Bidirectional `2`-step saving `ε_bi = 14 / 10^9` (`9.3333x` larger than `#606`'s `1.5e-9`). -/
def epsRunBi : ℝ := 14 / 1000000000

/-- Sharpened unconditional two-step growth base `gammaBi < gammaBL < log₂ 3`. -/
noncomputable def gammaBi : ℝ := Real.sqrt ((Real.log 3 / Real.log 2) ^ 2 - epsRunBi)

lemma log2_3_tight_bounds_bi :
    (158 / 100 : ℝ) < Real.log 3 / Real.log 2 ∧ Real.log 3 / Real.log 2 < (159 / 100 : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hlog2_pos]
    have h := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ (158 : ℕ) < (3 : ℝ) ^ (100 : ℕ))
    rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith
  · rw [div_lt_div_iff₀ hlog2_pos (by norm_num)]
    have h := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ (100 : ℕ) < (2 : ℝ) ^ (159 : ℕ))
    rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith

lemma gammaBi_sq_eq : gammaBi ^ 2 = (Real.log 3 / Real.log 2) ^ 2 - epsRunBi := by
  unfold gammaBi; exact Real.sq_sqrt (by unfold epsRunBi; nlinarith [log2_3_tight_bounds_bi.1])

lemma gammaBi_lt_gammaBL_lt_log2_3 :
    (3 / 2 : ℝ) < gammaBi ∧ gammaBi < gammaBL ∧ gammaBL < Real.log 3 / Real.log 2 ∧
    (2 : ℝ) < gammaBi ^ 2 ∧
    2 / Real.log (Real.log 3 / Real.log 2) < 2 / Real.log gammaBi := by
  have hα := log2_3_tight_bounds_bi.1
  have hsq1 := gammaBi_sq_eq
  have hsq2 := gammaBL_sq_eq
  have hnn1 : 0 ≤ gammaBi := Real.sqrt_nonneg _
  have hnn2 : 0 ≤ gammaBL := Real.sqrt_nonneg _
  have he : epsRunBL < epsRunBi := by unfold epsRunBL epsRunBi; norm_num
  have hgt_32 : (3 / 2 : ℝ) < gammaBi := by unfold epsRunBi at hsq1; nlinarith
  have hlt_bl : gammaBi < gammaBL := by nlinarith
  have hbl_lt : gammaBL < Real.log 3 / Real.log 2 := gammaBL_bounds.2
  have hgt2 : (2 : ℝ) < gammaBi ^ 2 := by unfold epsRunBi at hsq1; nlinarith
  have hlog_g : 0 < Real.log gammaBi := Real.log_pos (by linarith)
  have hlog_lt : Real.log gammaBi < Real.log (Real.log 3 / Real.log 2) :=
    Real.log_lt_log (by linarith) (hlt_bl.trans hbl_lt)
  exact ⟨hgt_32, hlt_bl, hbl_lt, hgt2, div_lt_div_of_pos_left (by norm_num) hlog_g hlog_lt⟩

private lemma cbl_etaFwdBi_bound :
    (C_BL : ℝ) * etaFwdBi * (Real.log (1 / etaFwdBi)) ^ 2 ≤ 5 / 4 := by
  have hlog : Real.log (1 / etaFwdBi) ≤ 27 * Real.log 2 := by
    have h1 : 1 / etaFwdBi ≤ (2 : ℝ) ^ (27 : ℕ) := by unfold etaFwdBi; norm_num
    have h2 := Real.log_le_log (by unfold etaFwdBi; norm_num) h1
    rw [Real.log_pow] at h2; push_cast at h2; exact h2
  have hnn : 0 ≤ Real.log (1 / etaFwdBi) := Real.log_nonneg (by unfold etaFwdBi; norm_num)
  have hsq : (Real.log (1 / etaFwdBi)) ^ 2 ≤ (27 * 0.694 : ℝ) ^ 2 := by
    have : Real.log (1 / etaFwdBi) ≤ 27 * 0.694 := hlog.trans (by linarith [Real.log_two_lt_d9])
    nlinarith only [hnn, this]
  calc (C_BL : ℝ) * etaFwdBi * (Real.log (1 / etaFwdBi)) ^ 2
      ≤ (C_BL : ℝ) * etaFwdBi * (27 * 0.694 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by unfold C_BL etaFwdBi; positivity)
    _ ≤ 5 / 4 := by unfold C_BL etaFwdBi; norm_num

private lemma cbl3_etaBwdBi_bound :
    etaBwdBi + (C_BL3 : ℝ) * etaBwdBi * (Real.log (2 / etaBwdBi)) ^ 2 ≤ 9 / 10 := by
  have hlog : Real.log (2 / etaBwdBi) ≤ 29 * Real.log 2 := by
    have h1 : 2 / etaBwdBi ≤ (2 : ℝ) ^ (29 : ℕ) := by unfold etaBwdBi; norm_num
    have h2 := Real.log_le_log (by unfold etaBwdBi; norm_num) h1
    rw [Real.log_pow] at h2; push_cast at h2; exact h2
  have hnn : 0 ≤ Real.log (2 / etaBwdBi) := Real.log_nonneg (by unfold etaBwdBi; norm_num)
  have hsq : (Real.log (2 / etaBwdBi)) ^ 2 ≤ (29 * 0.694 : ℝ) ^ 2 := by
    have : Real.log (2 / etaBwdBi) ≤ 29 * 0.694 := hlog.trans (by linarith [Real.log_two_lt_d9])
    nlinarith only [hnn, this]
  calc etaBwdBi + (C_BL3 : ℝ) * etaBwdBi * (Real.log (2 / etaBwdBi)) ^ 2
      ≤ etaBwdBi + (C_BL3 : ℝ) * etaBwdBi * (29 * 0.694 : ℝ) ^ 2 :=
        add_le_add_right (mul_le_mul_of_nonneg_left hsq (by unfold C_BL3 etaBwdBi; positivity)) _
    _ ≤ 9 / 10 := by unfold C_BL3 etaBwdBi; norm_num

/-! ## 2. Exact 4-Case Bidirectional Two-Step Contraction (`0` Axioms) -/

/-- **Theorem 2A (`0` Axioms, Bidirectional Two-Step Altitude Contraction):**
For every two consecutive positive `3x + 1` run-pair transitions, `A₂ ≤ gammaBi ^ 2 * A₀ + 6`,
with `epsRunBi = 14 / 10^9` (`9.3333x` sharper than `#606`). -/
theorem unconditional_bidir_two_step_altitude_contraction
    {u₀ u₁ u₂ r₀ r₁ q₀ q₁ q₂ : ℕ}
    (hu₀ : 1 ≤ u₀) (hu₁ : 1 ≤ u₁) (_hu₂ : 1 ≤ u₂)
    (hr₀ : 1 ≤ r₀) (hr₁ : 1 ≤ r₁)
    (hq₀ : Odd q₀) (hq₁ : Odd q₁) (hq₂ : Odd q₂)
    (hrec₀ : 2 ^ (r₀ + u₁) * q₁ = 3 ^ u₀ * q₀ + (2 ^ r₀ - 1))
    (hrec₁ : 2 ^ (r₁ + u₂) * q₂ = 3 ^ u₁ * q₁ + (2 ^ r₁ - 1)) :
    let A₀ : ℝ := Real.log ((2 ^ u₀ * q₀ : ℕ) : ℝ) / Real.log 2
    let A₂ : ℝ := Real.log ((2 ^ u₂ * q₂ : ℕ) : ℝ) / Real.log 2
    A₂ ≤ gammaBi ^ 2 * A₀ + 6 := by
  dsimp only
  set A₀ : ℝ := Real.log ((2 ^ u₀ * q₀ : ℕ) : ℝ) / Real.log 2
  set A₁ : ℝ := Real.log ((2 ^ u₁ * q₁ : ℕ) : ℝ) / Real.log 2
  set A₂ : ℝ := Real.log ((2 ^ u₂ * q₂ : ℕ) : ℝ) / Real.log 2
  set α : ℝ := Real.log 3 / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have ⟨hα_lo, hα_hi⟩ := log2_3_tight_bounds_bi
  have hq0_pos : 1 ≤ q₀ := by rcases hq₀ with ⟨k, rfl⟩; omega
  have hq1_pos : 1 ≤ q₁ := by rcases hq₁ with ⟨k, rfl⟩; omega
  have hA0_nn : 0 ≤ A₀ := div_nonneg (Real.log_nonneg (by
    exact_mod_cast (by nlinarith [Nat.one_le_two_pow (n := u₀)] : 1 ≤ 2 ^ u₀ * q₀))) hlog2_pos.le
  have hs0 : A₁ ≤ α * A₀ - (α - 1) * (A₀ - (u₀ : ℝ)) - (r₀ : ℝ) + 1 :=
    one_step_altitude_bound hu₀ hr₀ hq₀ hq₁ hrec₀
  have hs1 : A₂ ≤ α * A₁ - (α - 1) * (A₁ - (u₁ : ℝ)) - (r₁ : ℝ) + 1 :=
    one_step_altitude_bound hu₁ hr₁ hq₁ hq₂ hrec₁
  have hq0_nn : (0 : ℝ) ≤ A₀ - (u₀ : ℝ) := by
    have hm : (2 : ℝ) ^ u₀ ≤ ((2 ^ u₀ * q₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right _ hq0_pos
    have hl := Real.log_le_log (by positivity) hm; rw [Real.log_pow] at hl
    linarith [(le_div_iff₀ hlog2_pos).mpr hl]
  have hq1_nn : (0 : ℝ) ≤ A₁ - (u₁ : ℝ) := by
    have hm : (2 : ℝ) ^ u₁ ≤ ((2 ^ u₁ * q₁ : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right _ hq1_pos
    have hl := Real.log_le_log (by positivity) hm; rw [Real.log_pow] at hl
    linarith [(le_div_iff₀ hlog2_pos).mpr hl]
  have hA1_plain : A₁ ≤ α * A₀ + 1 := by
    nlinarith only [hs0, hα_lo, hq0_nn, show (0 : ℝ) ≤ (r₀ : ℝ) by positivity]
  have hA2_plain : A₂ ≤ α * A₁ + 1 := by
    nlinarith only [hs1, hα_lo, hq1_nn, show (0 : ℝ) ≤ (r₁ : ℝ) by positivity]
  set H₂ : ℕ := max (Nat.log 2 q₀ + 1) r₀
  set H₃ : ℕ := max (Nat.log 3 q₁ + 1) (Nat.log 3 (2 ^ r₀) + 1)
  have hH₂_1 : 1 ≤ H₂ := by dsimp only [H₂]; omega
  have hH₃_1 : 1 ≤ H₃ := by dsimp only [H₃]; omega
  have hq0_log : (Nat.log 2 q₀ : ℝ) ≤ A₀ - (u₀ : ℝ) := by
    have hp := Nat.pow_log_le_self 2 (by omega : q₀ ≠ 0)
    have hm : (2 : ℝ) ^ (u₀ + Nat.log 2 q₀) ≤ ((2 ^ u₀ * q₀ : ℕ) : ℝ) := by
      exact_mod_cast (by rw [pow_add]; exact Nat.mul_le_mul_left _ hp : 2 ^ (u₀ + Nat.log 2 q₀) ≤ 2 ^ u₀ * q₀)
    have hl := Real.log_le_log (by positivity) hm; rw [Real.log_pow] at hl
    have hdiv := (le_div_iff₀ hlog2_pos).mpr hl
    push_cast at hdiv
    dsimp only [A₀]; push_cast; linarith
  have hq1_log3 : (Nat.log 3 q₁ : ℝ) * α ≤ A₁ - (u₁ : ℝ) := by
    have hp := Nat.pow_log_le_self 3 (by omega : q₁ ≠ 0)
    have hm : (2 : ℝ) ^ u₁ * (3 : ℝ) ^ Nat.log 3 q₁ ≤ ((2 ^ u₁ * q₁ : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left (2 ^ u₁) hp
    have hl := Real.log_le_log (by positivity) hm
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
    have hd := (div_le_div_iff_of_pos_right hlog2_pos).mpr hl
    rw [show ((u₁ : ℝ) * Real.log 2 + (Nat.log 3 q₁ : ℝ) * Real.log 3) / Real.log 2 =
        (u₁ : ℝ) + (Nat.log 3 q₁ : ℝ) * α by dsimp only [α]; field_simp [hlog2_pos.ne']] at hd
    linarith
  have hr0_log3 : (Nat.log 3 (2 ^ r₀) : ℝ) * α ≤ (r₀ : ℝ) := by
    have hp := Nat.pow_log_le_self 3 (by positivity : 2 ^ r₀ ≠ 0)
    have hl := Real.log_le_log (by positivity) (by exact_mod_cast hp : (3 : ℝ) ^ Nat.log 3 (2 ^ r₀) ≤ (2 : ℝ) ^ r₀)
    rw [Real.log_pow, Real.log_pow] at hl
    have hd := (div_le_div_iff_of_pos_right hlog2_pos).mpr hl
    rw [show (Nat.log 3 (2 ^ r₀) : ℝ) * Real.log 3 / Real.log 2 = (Nat.log 3 (2 ^ r₀) : ℝ) * α by
        dsimp only [α]; ring,
      show (r₀ : ℝ) * Real.log 2 / Real.log 2 = (r₀ : ℝ) by field_simp [hlog2_pos.ne']] at hd
    exact hd
  rw [gammaBi_sq_eq]
  -- Case 1: H₂ < etaFwdBi * A₀ (forward 2-adic Bugeaud-Laurent)
  by_cases h1 : (H₂ : ℝ) < etaFwdBi * A₀
  · have hH₂_pos : (0 : ℝ) < (H₂ : ℝ) := by exact_mod_cast hH₂_1
    have hA0_pos : 0 < A₀ := by
      have : (1 : ℝ) ≤ (H₂ : ℝ) := by exact_mod_cast hH₂_1
      have : (0 : ℝ) < etaFwdBi := by unfold etaFwdBi; norm_num
      nlinarith
    have hru_ge : r₀ + u₁ ≤ padicValNat 2 (3 ^ u₀ * q₀ + (2 ^ r₀ - 1)) := by
      rw [← hrec₀, Nat.padicValNat_def]
      exact (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1)
        (Nat.ne_of_gt (Nat.mul_pos (by positivity) hq1_pos))).mp (dvd_mul_right _ _)
    have hru_bd := (by exact_mod_cast hru_ge : ((r₀ + u₁ : ℕ) : ℝ) ≤ _).trans
      (unconditional_bugeaud_laurent_run_pair_cap (u := u₀) (r := r₀) (H := H₂)
        hq₀ hH₂_1 (lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q₀)
          (Nat.pow_le_pow_right (by decide) (le_max_left _ _))) (le_max_right _ _))
    have hru_le : ((r₀ + u₁ : ℕ) : ℝ) ≤ (5 / 4 : ℝ) * A₀ := by
      set x : ℝ := (H₂ : ℝ) / A₀
      have hx_pos : 0 < x := div_pos hH₂_pos hA0_pos
      have hx_le : x ≤ etaFwdBi := (div_le_iff₀ hA0_pos).mpr h1.le
      have hmono := mul_log_inv_sq_mono hx_pos hx_le (by unfold etaFwdBi; norm_num)
      have hfx : (Real.log (max ((u₀ : ℝ) / (H₂ : ℝ)) 4)) ^ 2 ≤ (Real.log (1 / x)) ^ 2 := by
        refine pow_le_pow_left₀ (Real.log_nonneg (by linarith [le_max_right ((u₀ : ℝ) / (H₂ : ℝ)) 4]))
          (Real.log_le_log (by linarith [le_max_right ((u₀ : ℝ) / (H₂ : ℝ)) 4]) (max_le ?_ ?_)) 2
        · dsimp only [x]; rw [one_div_div]; exact div_le_div_of_nonneg_right (by linarith) hH₂_pos.le
        · have : 4 ≤ 1 / etaFwdBi := by unfold etaFwdBi; norm_num
          exact this.trans (one_div_le_one_div_of_le hx_pos hx_le)
      have hx_eq : (H₂ : ℝ) = x * A₀ := by dsimp only [x]; field_simp [hA0_pos.ne']
      calc ((r₀ + u₁ : ℕ) : ℝ) ≤ (C_BL : ℝ) * (H₂ : ℝ) * (Real.log (1 / x)) ^ 2 :=
            hru_bd.trans (mul_le_mul_of_nonneg_left hfx (by unfold C_BL; positivity))
        _ = ((C_BL : ℝ) * x * (Real.log (1 / x)) ^ 2) * A₀ := by rw [hx_eq]; ring
        _ ≤ ((C_BL : ℝ) * etaFwdBi * (Real.log (1 / etaFwdBi)) ^ 2) * A₀ :=
            mul_le_mul_of_nonneg_right (by nlinarith [hmono, show (0 : ℝ) ≤ (C_BL : ℝ) by positivity]) hA0_nn
        _ ≤ (5 / 4 : ℝ) * A₀ := mul_le_mul_of_nonneg_right cbl_etaFwdBi_bound hA0_nn
    have hu1_le : (u₁ : ℝ) ≤ (5 / 4 : ℝ) * A₀ :=
      (by exact_mod_cast Nat.le_add_left u₁ r₀ : (u₁ : ℝ) ≤ _).trans hru_le
    have hcoeff : α + (α - 1) * (5 / 4 : ℝ) ≤ α ^ 2 - epsRunBi := by
      unfold epsRunBi; nlinarith only [hα_lo, hα_hi]
    have hsm : A₂ ≤ A₁ + (α - 1) * (u₁ : ℝ) + 1 := by
      linarith [hs1, show (0 : ℝ) ≤ (r₁ : ℝ) by positivity]
    nlinarith only [hsm, hA1_plain, hu1_le, hα_lo, hα_hi, hcoeff, hA0_nn]
  push Not at h1
  -- Case 2: H₃ < etaBwdBi * A₀ (backward 3-adic Bugeaud-Laurent for ALL r₀ ≥ 1)
  by_cases h2 : (H₃ : ℝ) < etaBwdBi * A₀
  · have hH₃_pos : (0 : ℝ) < (H₃ : ℝ) := by exact_mod_cast hH₃_1
    have hA0_pos : 0 < A₀ := by
      have : (1 : ℝ) ≤ (H₃ : ℝ) := by exact_mod_cast hH₃_1
      have : (0 : ℝ) < etaBwdBi := by unfold etaBwdBi; norm_num
      nlinarith
    have hu0_bd := run_pair_all_r_backward_three_adic_cap hu₀ hr₀ hq₀ hq₁ hrec₀ hH₃_1
      (lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 3) q₁)
        (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
      (lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 3) (2 ^ r₀))
        (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
    have hru_le2 : ((r₀ + u₁ : ℕ) : ℝ) ≤ 2 * A₀ := by
      have hu1_le_A1 : (u₁ : ℝ) ≤ A₁ := by linarith
      have hA0_gt10 : (10 : ℝ) ≤ A₀ := by
        have : (1 : ℝ) ≤ (H₃ : ℝ) := by exact_mod_cast hH₃_1
        have : (0 : ℝ) < etaBwdBi := by unfold etaBwdBi; norm_num
        unfold etaBwdBi at h2; linarith
      push_cast; nlinarith only [hs0, hu1_le_A1, hq0_nn, hα_lo, hα_hi, hA0_gt10]
    have hu0_le : (u₀ : ℝ) ≤ (9 / 10 : ℝ) * A₀ := by
      set x : ℝ := (H₃ : ℝ) / A₀
      have hx_pos : 0 < x := div_pos hH₃_pos hA0_pos
      have hx_le : x ≤ etaBwdBi := (div_le_iff₀ hA0_pos).mpr h2.le
      have hmono := mul_log_inv_sq_mono (by positivity : 0 < x / 2)
        (div_le_div_of_nonneg_right hx_le (by norm_num)) (by unfold etaBwdBi; norm_num)
      have hfx : (Real.log (max (((r₀ + u₁ : ℕ) : ℝ) / (H₃ : ℝ)) 4)) ^ 2 ≤ (Real.log (2 / x)) ^ 2 := by
        refine pow_le_pow_left₀ (Real.log_nonneg (by linarith [le_max_right (((r₀ + u₁ : ℕ) : ℝ) / (H₃ : ℝ)) 4]))
          (Real.log_le_log (by linarith [le_max_right (((r₀ + u₁ : ℕ) : ℝ) / (H₃ : ℝ)) 4]) (max_le ?_ ?_)) 2
        · have : 2 / x = (2 * A₀) / (H₃ : ℝ) := by dsimp only [x]; field_simp [hH₃_pos.ne', hA0_pos.ne']
          rw [this]; exact div_le_div_of_nonneg_right hru_le2 hH₃_pos.le
        · have : 4 ≤ 2 / etaBwdBi := by unfold etaBwdBi; norm_num
          exact this.trans (div_le_div_of_nonneg_left (by norm_num) hx_pos hx_le)
      have hx_eq : (H₃ : ℝ) = x * A₀ := by dsimp only [x]; field_simp [hA0_pos.ne']
      have hmono' : x * (Real.log (2 / x)) ^ 2 ≤ etaBwdBi * (Real.log (2 / etaBwdBi)) ^ 2 := by
        have hr1 : 1 / (x / 2) = 2 / x := by field_simp [hx_pos.ne']
        have hr2 : 1 / (etaBwdBi / 2) = 2 / etaBwdBi := by unfold etaBwdBi; norm_num
        rw [hr1, hr2] at hmono; linarith
      calc (u₀ : ℝ) ≤ (H₃ : ℝ) + (C_BL3 : ℝ) * (H₃ : ℝ) * (Real.log (2 / x)) ^ 2 :=
            hu0_bd.trans (add_le_add_right (mul_le_mul_of_nonneg_left hfx
              (by positivity : 0 ≤ (C_BL3 : ℝ) * (H₃ : ℝ))) _)
        _ = (x + (C_BL3 : ℝ) * (x * (Real.log (2 / x)) ^ 2)) * A₀ := by rw [hx_eq]; ring
        _ ≤ (etaBwdBi + (C_BL3 : ℝ) * etaBwdBi * (Real.log (2 / etaBwdBi)) ^ 2) * A₀ :=
            mul_le_mul_of_nonneg_right
              (by nlinarith only [hmono', hx_le, show (0 : ℝ) ≤ (C_BL3 : ℝ) by positivity]) hA0_nn
        _ ≤ (9 / 10 : ℝ) * A₀ := mul_le_mul_of_nonneg_right cbl3_etaBwdBi_bound hA0_nn
    have hA1_sm : A₁ ≤ (1 + (α - 1) * (9 / 10 : ℝ)) * A₀ + 1 := by
      have : A₁ ≤ A₀ + (α - 1) * (u₀ : ℝ) + 1 := by linarith [hs0, show (0 : ℝ) ≤ (r₀ : ℝ) by positivity]
      nlinarith only [this, hu0_le, hα_lo, hα_hi]
    have hcoef : α * (1 + (α - 1) * (9 / 10 : ℝ)) ≤ α ^ 2 - epsRunBi := by
      unfold epsRunBi; nlinarith only [hα_lo, hα_hi]
    nlinarith only [hA2_plain, hA1_sm, hcoef, hα_lo, hα_hi, hA0_nn]
  push Not at h2
  -- Case 3: Both H₂ ≥ etaFwdBi * A₀ and H₃ ≥ etaBwdBi * A₀
  by_cases h3r : etaFwdBi * A₀ ≤ (r₀ : ℝ)
  · have hA1_sm : A₁ ≤ α * A₀ - etaFwdBi * A₀ + 1 := by
      nlinarith only [hs0, hq0_nn, hα_lo, h3r]
    have hcoef : epsRunBi ≤ α * etaFwdBi := by unfold epsRunBi etaFwdBi; nlinarith only [hα_lo]
    nlinarith only [hA2_plain, hA1_sm, hcoef, hα_lo, hα_hi, hA0_nn]
  push Not at h3r
  have hq0_big : etaFwdBi * A₀ - 1 ≤ A₀ - (u₀ : ℝ) := by
    have : H₂ = Nat.log 2 q₀ + 1 := by
      dsimp only [H₂]; apply max_eq_left
      by_contra hlt; push Not at hlt
      have : (H₂ : ℝ) = (r₀ : ℝ) := by dsimp only [H₂]; exact_mod_cast max_eq_right hlt.le
      linarith
    rw [this] at h1; push_cast at h1; linarith
  by_cases h3a : etaBwdBi * A₀ ≤ (r₀ : ℝ)
  · have hA1_sm : A₁ ≤ α * A₀ - (α - 1) * (etaFwdBi * A₀ - 1) - etaBwdBi * A₀ + 1 := by
      nlinarith only [hs0, hq0_big, hα_lo, h3a]
    have hcoef : epsRunBi ≤ α * ((α - 1) * etaFwdBi + etaBwdBi) := by
      unfold epsRunBi etaFwdBi etaBwdBi; nlinarith only [hα_lo]
    have hadd_bd : α * (α - 1) + α + 1 ≤ 6 := by nlinarith only [hα_lo, hα_hi]
    nlinarith only [hA2_plain, hA1_sm, hcoef, hadd_bd, hα_lo, hα_hi, hA0_nn]
  push Not at h3a
  -- Case 3b: r₀ < etaBwdBi * A₀, so BOTH q₀ and q₁ are large
  have hq1_big : α * (etaBwdBi * A₀ - 1) ≤ A₁ - (u₁ : ℝ) := by
    have hH3_eq : H₃ = Nat.log 3 q₁ + 1 := by
      dsimp only [H₃]; apply max_eq_left
      by_contra hlt; push Not at hlt
      have : (H₃ : ℝ) = (Nat.log 3 (2 ^ r₀) : ℝ) + 1 := by dsimp only [H₃]; exact_mod_cast max_eq_right hlt.le
      have hlog_lt_r : Nat.log 3 (2 ^ r₀) + 1 ≤ r₀ := by
        have hp : 2 ^ r₀ < 3 ^ r₀ := Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega : r₀ ≠ 0)
        have h3l : 3 ^ Nat.log 3 (2 ^ r₀) ≤ 2 ^ r₀ := Nat.pow_log_le_self 3 (by positivity)
        have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (lt_of_le_of_lt h3l hp)
        omega
      have : (H₃ : ℝ) ≤ (r₀ : ℝ) := by rw [this]; exact_mod_cast hlog_lt_r
      linarith
    rw [hH3_eq] at h2; push_cast at h2
    have hsub : etaBwdBi * A₀ - 1 ≤ (Nat.log 3 q₁ : ℝ) := by linarith
    nlinarith only [hq1_log3, hsub, hα_lo]
  have hs0' : A₁ ≤ α * A₀ - (α - 1) * (etaFwdBi * A₀ - 1) + 1 := by
    nlinarith only [hs0, hq0_big, hα_lo, show (0 : ℝ) ≤ (r₀ : ℝ) by positivity]
  have hs1' : A₂ ≤ α * A₁ - (α - 1) * α * (etaBwdBi * A₀ - 1) + 1 := by
    nlinarith only [hs1, hq1_big, hα_lo, show (0 : ℝ) ≤ (r₁ : ℝ) by positivity]
  have hcoef : epsRunBi ≤ α * (α - 1) * (etaFwdBi + etaBwdBi) := by
    unfold epsRunBi etaFwdBi etaBwdBi; nlinarith only [hα_lo]
  have hadd_bd : α * (α - 1) + α + (α - 1) * α + 1 ≤ 6 := by nlinarith only [hα_lo, hα_hi]
  have hstep_comb : A₂ ≤ (α ^ 2 - α * (α - 1) * (etaFwdBi + etaBwdBi)) * A₀ +
      (α * (α - 1) + α + (α - 1) * α + 1) := by
    nlinarith only [hs0', hs1', hα_lo, hα_hi]
  nlinarith only [hstep_comb, hcoef, hadd_bd, hA0_nn]

/-! ## 3. Iterated `2m`-Pair Chain & Side-B Sharpness Adversary (`0` Axioms) -/

/-- Iterated `2m`-pair bounds using `gammaBi` (`9.3333x` sharper than `#606`). -/
theorem unconditional_bidir_run_pair_chain_bounds
    {u r q : ℕ → ℕ}
    (hu : ∀ j : ℕ, 1 ≤ u j) (hr : ∀ j : ℕ, 1 ≤ r j) (hq : ∀ j : ℕ, Odd (q j))
    (hrec : ∀ j : ℕ, 2 ^ (r j + u (j + 1)) * q (j + 1) = 3 ^ u j * q j + (2 ^ r j - 1)) :
    let A : ℕ → ℝ := fun j => Real.log ((2 ^ u j * q j : ℕ) : ℝ) / Real.log 2
    (∀ m : ℕ, A (2 * m) ≤ gammaBi ^ (2 * m) * (A 0 + 12)) ∧
    (∀ m : ℕ,
      (∑ j ∈ Finset.range (2 * m), ((r j + u (j + 1) : ℕ) : ℝ)) ≤
        12 * gammaBi ^ (2 * m) * (A 0 + 12)) := by
  dsimp only
  set A : ℕ → ℝ := fun j => Real.log ((2 ^ u j * q j : ℕ) : ℝ) / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ⟨hα_lo, hα_hi⟩ := log2_3_tight_bounds_bi
  have ⟨hg_32, _, _, hg_sq2, _⟩ := gammaBi_lt_gammaBL_lt_log2_3
  have hA_nn : ∀ j : ℕ, 0 ≤ A j := fun j => div_nonneg (Real.log_nonneg (by
    have hqj : 1 ≤ q j := by rcases hq j with ⟨k, hk⟩; omega
    exact_mod_cast (by nlinarith [Nat.one_le_two_pow (n := u j)] : 1 ≤ 2 ^ u j * q j))) hlog2_pos.le
  have hstep1 : ∀ j : ℕ, (r j + u (j + 1) : ℝ) ≤ 2 * A j + 1 := fun j => by
    have hs := one_step_altitude_bound (hu j) (hr j) (hq j) (hq (j + 1)) (hrec j)
    have hqj : 1 ≤ q j := by rcases hq j with ⟨k, hk⟩; omega
    have hqj1 : 1 ≤ q (j + 1) := by rcases hq (j + 1) with ⟨k, hk⟩; omega
    have hq_nn : 0 ≤ A j - (u j : ℝ) := by
      have hm : (2 : ℝ) ^ u j ≤ ((2 ^ u j * q j : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right _ hqj
      have hl := Real.log_le_log (by positivity) hm; rw [Real.log_pow] at hl
      linarith [(le_div_iff₀ hlog2_pos).mpr hl]
    have hu1_le : (u (j + 1) : ℝ) ≤ A (j + 1) := by
      have hm : (2 : ℝ) ^ u (j + 1) ≤ ((2 ^ u (j + 1) * q (j + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_right _ hqj1
      have hl := Real.log_le_log (by positivity) hm; rw [Real.log_pow] at hl
      exact (le_div_iff₀ hlog2_pos).mpr hl
    nlinarith [hs, hu1_le, hq_nn, hα_lo, hα_hi]
  have hA1_bd : ∀ j : ℕ, A (j + 1) ≤ 2 * A j + 1 := fun j => by
    have hs := one_step_altitude_bound (hu j) (hr j) (hq j) (hq (j + 1)) (hrec j)
    have hqj : 1 ≤ q j := by rcases hq j with ⟨k, hk⟩; omega
    have hq_nn : 0 ≤ A j - (u j : ℝ) := by
      have hm : (2 : ℝ) ^ u j ≤ ((2 ^ u j * q j : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right _ hqj
      have hl := Real.log_le_log (by positivity) hm; rw [Real.log_pow] at hl
      linarith [(le_div_iff₀ hlog2_pos).mpr hl]
    nlinarith [hs, hq_nn, hα_lo, hα_hi, show (0 : ℝ) ≤ (r j : ℝ) by positivity]
  have hA_even : ∀ m : ℕ, A (2 * m) ≤ gammaBi ^ (2 * m) * (A 0 + 6) - 6 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
        have h2 := unconditional_bidir_two_step_altitude_contraction
          (hu (2 * m)) (hu (2 * m + 1)) (hu (2 * m + 2))
          (hr (2 * m)) (hr (2 * m + 1)) (hq (2 * m)) (hq (2 * m + 1)) (hq (2 * m + 2))
          (hrec (2 * m)) (hrec (2 * m + 1))
        change A (2 * m + 2) ≤ gammaBi ^ 2 * A (2 * m) + 6 at h2
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; nlinarith [h2, ih, hg_sq2]
  have hA_even_le : ∀ m : ℕ, A (2 * m) ≤ gammaBi ^ (2 * m) * (A 0 + 12) := fun m => by
    have hp : (1 : ℝ) ≤ gammaBi ^ (2 * m) := one_le_pow₀ (by linarith)
    nlinarith [hA_even m, hp]
  refine ⟨hA_even_le, fun m => ?_⟩
  induction m with
  | zero => simp only [mul_zero, Finset.range_zero, Finset.sum_empty]; positivity
  | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
      have hs0 : ((r (2 * m) + u (2 * m + 1) : ℕ) : ℝ) ≤ 2 * A (2 * m) + 1 := by push_cast; exact hstep1 (2 * m)
      have hs1 : ((r (2 * m + 1) + u (2 * m + 2) : ℕ) : ℝ) ≤ 2 * A (2 * m + 1) + 1 := by push_cast; exact hstep1 (2 * m + 1)
      have ha1 := hA1_bd (2 * m)
      have hev := hA_even_le m
      have hp1 : (1 : ℝ) ≤ gammaBi ^ (2 * m) := one_le_pow₀ (by linarith)
      rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, pow_add]
      have hmid : (∑ x ∈ Finset.range (2 * m), ((r x + u (x + 1) : ℕ) : ℝ)) +
          ((r (2 * m) + u (2 * m + 1) : ℕ) : ℝ) + ((r (2 * m + 1) + u (2 * m + 2) : ℕ) : ℝ) ≤
          24 * gammaBi ^ (2 * m) * (A 0 + 12) := by nlinarith [ih, hs0, hs1, ha1, hev, hp1, hA_nn 0]
      exact hmid.trans (mul_le_mul_of_nonneg_right (by nlinarith [hg_sq2, hp1]) (by linarith [hA_nn 0]))

/-- **`Side B` Sharpness Floor (`0` Axioms):** Constant-`η` exponential adversary
(`η_ss = 16 / 10^9`, `γ_ss = α - (α - 1) * η_ss > 3/2`) simultaneously satisfies both the
forward `2`-adic (`C_BL`) and backward `3`-adic (`C_BL3`) Bugeaud-Laurent inequalities at every
step, showing pairwise two-logarithm inequalities alone cannot push `R(w) / log L → ∞`. -/
theorem side_b_pairwise_two_log_steady_state_adversary_floor :
    let α : ℝ := Real.log 3 / Real.log 2
    let η_ss : ℝ := 16 / 1000000000
    let γ_ss : ℝ := α - (α - 1) * η_ss
    (3 / 2 : ℝ) < γ_ss ∧ γ_ss < α ∧
    ∀ A₀ : ℝ, 0 < A₀ → ∀ j : ℕ,
      let A_j : ℝ := γ_ss ^ j * A₀
      let A_n : ℝ := γ_ss ^ (j + 1) * A₀
      let u_j : ℝ := (1 - η_ss) * A_j
      let u_n : ℝ := (1 - η_ss) * A_n
      let H₂ : ℝ := η_ss * A_j
      let H₃ : ℝ := (η_ss / α) * A_n
      u_n ≤ (C_BL : ℝ) * H₂ * (Real.log (max (u_j / H₂) 4)) ^ 2 ∧
      u_j ≤ H₃ + (C_BL3 : ℝ) * H₃ * (Real.log (max (u_n / H₃) 4)) ^ 2 := by
  intro α η_ss γ_ss
  have ⟨hα_lo, hα_hi⟩ := log2_3_tight_bounds_bi
  have hγ_lo : (3 / 2 : ℝ) < γ_ss := by dsimp only [γ_ss, η_ss]; nlinarith
  have hγ_hi : γ_ss < α := by dsimp only [γ_ss, η_ss]; nlinarith
  refine ⟨hγ_lo, hγ_hi, fun A₀ hA₀ j => ?_⟩
  intro A_j A_n u_j u_n H₂ H₃
  have hAj_pos : 0 < A_j := mul_pos (pow_pos (by linarith) j) hA₀
  have hAn_eq : A_n = γ_ss * A_j := by dsimp only [A_n, A_j]; rw [pow_succ']; ring
  have hrat2 : (2 : ℝ) ^ (25 : ℕ) ≤ u_j / H₂ := by
    have : u_j / H₂ = (1 - η_ss) / η_ss := by
      dsimp only [u_j, H₂]; field_simp [hAj_pos.ne', (show η_ss ≠ 0 by dsimp only [η_ss]; norm_num)]
    rw [this]; dsimp only [η_ss]; norm_num
  have hl2 : (25 * 0.693 : ℝ) ≤ Real.log (max (u_j / H₂) 4) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (25 : ℕ))
      (hrat2.trans (le_max_left (u_j / H₂) 4))
    rw [Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_gt_d9]
  have hrat3 : (2 : ℝ) ^ (26 : ℕ) ≤ u_n / H₃ := by
    have hAn_pos : 0 < A_n := mul_pos (pow_pos (by linarith) (j + 1)) hA₀
    have : u_n / H₃ = α * (1 - η_ss) / η_ss := by
      dsimp only [u_n, H₃]; field_simp [hAn_pos.ne', (show η_ss ≠ 0 by dsimp only [η_ss]; norm_num),
        (show α ≠ 0 by linarith)]
    rw [this]; dsimp only [η_ss]; nlinarith
  have hl3 : (26 * 0.693 : ℝ) ≤ Real.log (max (u_n / H₃) 4) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (26 : ℕ))
      (hrat3.trans (le_max_left (u_n / H₃) 4))
    rw [Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_gt_d9]
  constructor
  · have hsq : (25 * 0.693 : ℝ) ^ 2 ≤ (Real.log (max (u_j / H₂) 4)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hl2 2
    have hcoef : (1 - η_ss) * γ_ss ≤ (C_BL : ℝ) * η_ss * (25 * 0.693 : ℝ) ^ 2 := by
      unfold C_BL; dsimp only [η_ss]; nlinarith
    have hrhs : (C_BL : ℝ) * η_ss * (25 * 0.693 : ℝ) ^ 2 * A_j ≤
        (C_BL : ℝ) * H₂ * (Real.log (max (u_j / H₂) 4)) ^ 2 := by
      dsimp only [H₂]
      calc (C_BL : ℝ) * η_ss * (25 * 0.693 : ℝ) ^ 2 * A_j
          = (C_BL : ℝ) * (η_ss * A_j) * (25 * 0.693 : ℝ) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by unfold C_BL; dsimp only [η_ss]; positivity)
    calc u_n = ((1 - η_ss) * γ_ss) * A_j := by dsimp only [u_n]; rw [hAn_eq]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hcoef hAj_pos.le).trans hrhs
  · have hsq : (26 * 0.693 : ℝ) ^ 2 ≤ (Real.log (max (u_n / H₃) 4)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hl3 2
    have hcoef : 1 - η_ss ≤ (C_BL3 : ℝ) * (η_ss / α * γ_ss) * (26 * 0.693 : ℝ) ^ 2 := by
      unfold C_BL3; dsimp only [η_ss]
      have : (η_ss / α * γ_ss) = (16 / 1000000000) * (γ_ss / α) := by dsimp only [η_ss]; ring
      rw [show (16 / 1000000000 : ℝ) / α * γ_ss = (16 / 1000000000) * (γ_ss / α) by ring]
      have hga : (15 / 16 : ℝ) ≤ γ_ss / α := by rw [le_div_iff₀ (by linarith)]; nlinarith
      nlinarith
    have hH3_eq : H₃ = (η_ss / α * γ_ss) * A_j := by dsimp only [H₃]; rw [hAn_eq]; ring
    have hH3_nn : 0 ≤ H₃ := by rw [hH3_eq]; dsimp only [η_ss]; positivity
    have hbd := mul_le_mul_of_nonneg_left hsq (by unfold C_BL3; positivity : 0 ≤ (C_BL3 : ℝ) * H₃)
    calc u_j = (1 - η_ss) * A_j := rfl
      _ ≤ ((C_BL3 : ℝ) * (η_ss / α * γ_ss) * (26 * 0.693 : ℝ) ^ 2) * A_j :=
          mul_le_mul_of_nonneg_right hcoef hAj_pos.le
      _ = (C_BL3 : ℝ) * H₃ * (26 * 0.693 : ℝ) ^ 2 := by rw [hH3_eq]; ring
      _ ≤ H₃ + (C_BL3 : ℝ) * H₃ * (Real.log (max (u_n / H₃) 4)) ^ 2 := by linarith

end

end CollatzAnalytic.BidirectionalTwoLogAltitudeContractionBase

/- APAF Bioinformatics | BidirectionalTwoLogAltitudeContractionBase.lean | Approved | 2026-12-23 -/
