/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib
import PostTaoBridge.DoubleExpStationaryLp
import PostTaoBridge.SharpCriticalLpTransfer

/-!
# Track A5 (Module 2b): Critical `p = 2` Sub-Polynomial Natural-Density Endpoint

Completes Track A5 by propagating the double-exponential `exp(exp(c * / (2 - p)))` bound
through `TwistedDifferenceLpEnvelope`, `NarrowSlice` / `SharpCriticalLpTransfer`, and
optimising `p = 2 - ε_p(δ)` near `2⁻`:
1. `twisted_slice_diff_lp_envelope_double_exp`: `C_env(p) ≤ exp(exp(c_env / (2 - p)))`.
2. `double_exp_critical_lp_asymptotic_explicit`: asymptotic dyadic-shell transfer
   `exp(exp(c_tr / (2 - p))) * δ^(1 - 1/p) + ε` across all `p ∈ [3/2, 2)`.
3. **`critical_l2_subpoly_asymptotic_shell_density_bound`**: optimises `p = 2 - ε_p(δ)`
   to obtain the unconditional critical `p = 2` sub-polynomial endpoint
   `C_0 * δ^(1/2) * exp(C_1 * log(2 + δ⁻¹) / log(2 + log(2 + δ⁻¹))) + ε`.
-/

namespace PostTaoBridge.CriticalL2SubpolyEndpoint

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.UnconditionalPolynomialNaturalDensity
open PostTaoBridge.TwistedMultiscaleDiffL1
open PostTaoBridge.TwistedDifferenceLpEnvelope
open PostTaoBridge.NegBinGaussianWindow
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.SharpCriticalLpTransfer
open PostTaoBridge.DoubleExpStationaryLp
open PostTaoBridge.OrliczGreenTauberianBridge

noncomputable section

private lemma one_div_sqrt_eta_le (p : ℝ) (hp32 : 3 / 2 ≤ p) (hp2 : p < 2) :
    1 / Real.sqrt ((2 - p) / (4 * p ^ 2)) ≤ 4 / (2 - p) := by
  have hp_pos : 0 < p := by linarith
  have h2mp_pos : 0 < 2 - p := sub_pos.mpr hp2
  have hsq_eq : Real.sqrt ((2 - p) / (4 * p ^ 2)) = Real.sqrt (2 - p) / (2 * p) := by
    rw [Real.sqrt_div h2mp_pos.le, show (4 : ℝ) * p ^ 2 = (2 * p) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [hsq_eq, one_div_div]
  have hsqrt_inv : (2 - p) / Real.sqrt (2 - p) = Real.sqrt (2 - p) := by
    have hsq := Real.mul_self_sqrt h2mp_pos.le
    calc (2 - p) / Real.sqrt (2 - p)
        = (Real.sqrt (2 - p) * Real.sqrt (2 - p)) / Real.sqrt (2 - p) := by rw [hsq]
      _ = Real.sqrt (2 - p) := by field_simp [(Real.sqrt_pos.mpr h2mp_pos).ne']
  have hsqrt_le : Real.sqrt (2 - p) ≤ 1 :=
    Real.sqrt_le_one.mpr (by linarith)
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr h2mp_pos) h2mp_pos]
  calc 2 * p * (2 - p) = 2 * p * (Real.sqrt (2 - p) * Real.sqrt (2 - p)) := by
        rw [Real.mul_self_sqrt h2mp_pos.le]
    _ ≤ 4 * (1 * Real.sqrt (2 - p)) := by
        have : 2 * p ≤ 4 := by linarith
        have : 0 ≤ Real.sqrt (2 - p) := Real.sqrt_nonneg _
        nlinarith
    _ = 4 * Real.sqrt (2 - p) := by ring

private lemma de_env_combine_bound (c₁ c₂ x M_p β C_g C_exp C_stp c₀ η : ℝ)
    (A : ℕ) (hA1 : 1 ≤ A) (hc1_pos : 0 < c₁) (hc2_pos : 0 < c₂) (hx1 : 1 ≤ x)
    (h4η_le1 : 4 * η ≤ 1) (hA_le : (A : ℝ) ≤ 18 * x)
    (hMp_le : M_p ^ β ≤ Real.exp (Real.exp (2 * c₂ * x + 1)))
    (_hMp_nn : 0 ≤ M_p ^ β) (hCexp_nn : 0 ≤ C_exp) (hCstp_nn : 0 ≤ C_stp)
    (hCg_nn : 0 ≤ (2 / Real.sqrt (c₀ / 2)) ^ (4 * η) * C_g)
    (hCexp_bd : C_exp ≤ 2850 * x)
    (hgauss_bd : (2 / Real.sqrt (c₀ / 2)) ^ (4 * η) * C_g ≤ 408 * x)
    (hCstp_eq : C_stp = (4 * Real.exp (Real.exp (c₁ * (A : ℝ))) * (2 : ℝ) ^ (A - 2)) ^ (4 * η)) :
    let c_stp : ℝ := 18 * c₁ + 75
    let c_env : ℝ := max (2 * c₂ + 1) (max c_stp 3300) + 4
    M_p ^ β * (C_exp + (2 / Real.sqrt (c₀ / 2)) ^ (4 * η) * C_g + C_stp) ≤
      Real.exp (Real.exp (c_env * x)) := by
  intro c_stp c_env
  have hx_pos : 0 < x := by linarith
  set C_A : ℝ := Real.exp (Real.exp (c₁ * (A : ℝ)))
  have hCstp_bd : C_stp ≤ Real.exp (Real.exp (c_stp * x)) := by
    have h4CA : 1 ≤ 4 * C_A * (2 : ℝ) ^ (A - 2) := by
      have h1 : 1 ≤ C_A := Real.one_le_exp (Real.exp_nonneg _)
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (A - 2) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      nlinarith
    have hstp_le1 : C_stp ≤ 4 * C_A * (2 : ℝ) ^ A := by
      rw [hCstp_eq]
      calc (4 * C_A * (2 : ℝ) ^ (A - 2)) ^ (4 * η)
          ≤ (4 * C_A * (2 : ℝ) ^ (A - 2)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h4CA h4η_le1
        _ = 4 * C_A * (2 : ℝ) ^ (A - 2) := Real.rpow_one _
        _ ≤ 4 * C_A * (2 : ℝ) ^ A :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le A 2))
              (by positivity)
    have h4CA_bd : 4 * C_A ≤ Real.exp (Real.exp (c₁ * (A : ℝ) + 2)) := by
      calc 4 * C_A = 2 * (2 * Real.exp (Real.exp (c₁ * (A : ℝ)))) := by ring
        _ ≤ 2 * Real.exp (Real.exp (c₁ * (A : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (de_two_mul_exp_le (by positivity)) (by norm_num)
        _ ≤ Real.exp (Real.exp (c₁ * (A : ℝ) + 1 + 1)) := de_two_mul_exp_le (by positivity)
        _ ≤ Real.exp (Real.exp (c₁ * (A : ℝ) + 2)) := de_mono (by linarith)
    have h2A_bd : (2 : ℝ) ^ A ≤ Real.exp (Real.exp (4 * (A : ℝ))) :=
      (de_const_pow_le (B := 2) (by norm_num) A hA1).trans (de_mono (by linarith))
    have hcA_bd : max (c₁ * (A : ℝ) + 2) (4 * (A : ℝ)) + 1 ≤ c_stp * x := by
      have hc1A : c₁ * (A : ℝ) ≤ c₁ * (18 * x) := mul_le_mul_of_nonneg_left hA_le hc1_pos.le
      have hA1R : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
      have hx118 : 1 ≤ 18 * x := by linarith
      have hc1_3 : c₁ * (A : ℝ) + 3 ≤ c_stp * x := by dsimp [c_stp]; nlinarith
      have h4_1 : 4 * (A : ℝ) + 1 ≤ c_stp * x := by dsimp [c_stp]; nlinarith
      rcases max_cases (c₁ * (A : ℝ) + 2) (4 * (A : ℝ)) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    calc C_stp ≤ 4 * C_A * (2 : ℝ) ^ A := hstp_le1
      _ ≤ Real.exp (Real.exp (c₁ * (A : ℝ) + 2)) * Real.exp (Real.exp (4 * (A : ℝ))) :=
          mul_le_mul h4CA_bd h2A_bd (by positivity) (by positivity)
      _ ≤ Real.exp (Real.exp (max (c₁ * (A : ℝ) + 2) (4 * (A : ℝ)) + 1)) :=
          de_mul_le (by positivity) (by positivity)
      _ ≤ Real.exp (Real.exp (c_stp * x)) := de_mono hcA_bd
  have hsum_lin : C_exp + (2 / Real.sqrt (c₀ / 2)) ^ (4 * η) * C_g ≤
      Real.exp (Real.exp (3300 * x)) :=
    (by linarith : C_exp + (2 / Real.sqrt (c₀ / 2)) ^ (4 * η) * C_g ≤ 3300 * x).trans
      (de_const_le_self (by positivity))
  have hM_pos : 0 ≤ max c_stp 3300 * x := by dsimp [c_stp]; positivity
  have hsum3 : C_exp + (2 / Real.sqrt (c₀ / 2)) ^ (4 * η) * C_g + C_stp ≤
      Real.exp (Real.exp (max c_stp 3300 * x + 1)) := by
    have h1 : Real.exp (Real.exp (3300 * x)) ≤ Real.exp (Real.exp (max c_stp 3300 * x)) :=
      de_mono (mul_le_mul_of_nonneg_right (le_max_right c_stp 3300) hx_pos.le)
    have h2 : Real.exp (Real.exp (c_stp * x)) ≤ Real.exp (Real.exp (max c_stp 3300 * x)) :=
      de_mono (mul_le_mul_of_nonneg_right (le_max_left c_stp 3300) hx_pos.le)
    calc C_exp + (2 / Real.sqrt (c₀ / 2)) ^ (4 * η) * C_g + C_stp
        ≤ Real.exp (Real.exp (max c_stp 3300 * x)) + Real.exp (Real.exp (max c_stp 3300 * x)) :=
          add_le_add (hsum_lin.trans h1) (hCstp_bd.trans h2)
      _ = 2 * Real.exp (Real.exp (max c_stp 3300 * x)) := by ring
      _ ≤ Real.exp (Real.exp (max c_stp 3300 * x + 1)) := de_two_mul_exp_le hM_pos
  calc M_p ^ β * (C_exp + (2 / Real.sqrt (c₀ / 2)) ^ (4 * η) * C_g + C_stp)
      ≤ Real.exp (Real.exp (2 * c₂ * x + 1)) * Real.exp (Real.exp (max c_stp 3300 * x + 1)) :=
        mul_le_mul hMp_le hsum3 (by positivity) (by positivity)
    _ ≤ Real.exp (Real.exp (max (2 * c₂ * x + 1) (max c_stp 3300 * x + 1) + 1)) :=
        de_mul_le (by positivity) (by positivity)
    _ ≤ Real.exp (Real.exp (c_env * x)) := by
        apply de_mono
        have h1 : 2 * c₂ * x + 1 + 1 ≤ c_env * x := by
          have := mul_le_mul_of_nonneg_right (le_max_left (2 * c₂ + 1) (max c_stp 3300)) hx_pos.le
          dsimp [c_env]; nlinarith
        have h2 : max c_stp 3300 * x + 1 + 1 ≤ c_env * x := by
          have hle := mul_le_mul_of_nonneg_right
            (le_max_right (2 * c₂ + 1) (max c_stp 3300)) hx_pos.le
          have hc_eq : c_env * x = max (2 * c₂ + 1) (max c_stp 3300) * x + 4 * x := by
            dsimp [c_env]; ring
          linarith
        rcases max_cases (2 * c₂ * x + 1) (max c_stp 3300 * x + 1) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

theorem twisted_slice_diff_lp_envelope_double_exp
    (hdec2 : DoubleExpTwistedFourierDecay) :
    ∃ c_env : ℝ, 0 < c_env ∧ ∀ p : ℝ, 3 / 2 ≤ p → p < 2 →
      let η : ℝ := (2 - p) / (4 * p ^ 2)
      ∀ s : ℕ, 16 ≤ s →
        ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
          ((3 : ℝ) ^ s * syrSliceDiffEnvelope s w) ^ p) ^ (1 / p) ≤
          Real.exp (Real.exp (c_env / (2 - p))) * (s : ℝ) ^ (-(1 / 2 : ℝ) - η) := by
  obtain ⟨c₁, hc1_pos, hstep_de⟩ := twisted_liftDiffC_l1_double_exp_decay hdec2
  obtain ⟨c₂, hc2_pos, hstat_de⟩ := stationary_lp_uniform_double_exp hdec2
  let c_stp : ℝ := 18 * c₁ + 75
  let c_env : ℝ := max (2 * c₂ + 1) (max c_stp 3300) + 4
  refine ⟨c_env, by positivity, fun p hp32 hp2 s hs16 => ?_⟩
  let η : ℝ := (2 - p) / (4 * p ^ 2)
  have hp1 : 1 < p := by linarith
  have hp_pos : 0 < p := by positivity
  have h2mp_pos : 0 < 2 - p := sub_pos.mpr hp2
  let x : ℝ := 1 / (2 - p)
  have hx2 : 2 ≤ x := by dsimp [x]; rw [le_div_iff₀ h2mp_pos]; linarith
  have hx1 : 1 ≤ x := by linarith
  have hη0 : 0 < η := div_pos h2mp_pos (by positivity)
  have hη14 : η < 1 / 4 := by
    dsimp [η]; rw [div_lt_iff₀ (by positivity)]
    have : 1 < p ^ 2 := by nlinarith
    nlinarith
  have h4η_nn : 0 ≤ 4 * η := by positivity
  have h4η_le1 : 4 * η ≤ 1 := by linarith
  let q₂ : ℝ := (p + 2) / 2
  have hq2_lo : 3 / 2 ≤ q₂ := by dsimp [q₂]; linarith
  have hq2_hi : q₂ < 2 := by dsimp [q₂]; linarith
  have h2mq2 : 2 - q₂ = (2 - p) / 2 := by dsimp [q₂]; ring
  let C_stat2 : ℝ := Real.exp (Real.exp (c₂ * (2 * x)))
  have hCs2_ge1 : 1 ≤ C_stat2 := Real.one_le_exp (Real.exp_nonneg _)
  have h_stat2 : ∀ t : ℕ, 1 ≤ t →
      (1 / (3 : ℝ) ^ t) * ∑ w : ZMod (3 ^ t),
        ((3 : ℝ) ^ t * stationarySyracuseMeasure t w) ^ q₂ ≤ C_stat2 := fun t ht => by
    have h1 := hstat_de q₂ hq2_lo hq2_hi t ht
    refine h1.trans (de_mono (le_of_eq ?_))
    rw [h2mq2]; dsimp [x]; field_simp [h2mp_pos.ne']
  let A : ℕ := Nat.ceil (1 / η) + 2
  have hA2 : 2 ≤ A := by omega
  have hA_le : (A : ℝ) ≤ 18 * x := by
    have h1η : 1 / η ≤ 16 * x := by
      dsimp [η, x]
      rw [one_div_div, mul_one_div]
      exact div_le_div_of_nonneg_right (by nlinarith) h2mp_pos.le
    have hc : (Nat.ceil (1 / η) : ℝ) < 1 / η + 1 := Nat.ceil_lt_add_one (by positivity)
    dsimp [A]; push_cast; linarith
  let C_A : ℝ := Real.exp (Real.exp (c₁ * (A : ℝ)))
  have h_l1_diff : ∀ t : ℕ, 16 ≤ t → ∀ θ : ℝ, |θ| ≤ Real.pi →
      let j₀ : ℕ := max 1 (Nat.sqrt (Nat.sqrt t))
      ∑ w : ZMod (3 ^ t),
        ‖syrTwistedDist t θ w - (twistedStepChar θ) ^ t * (stationarySyracuseMeasure t w : ℂ)‖ ≤
        4 * (j₀ : ℝ) * |θ| * Real.exp (-(2 * (t : ℝ) / (9 * Real.pi ^ 2) * θ ^ 2)) +
          4 * C_A / ((j₀ : ℝ) ^ (A - 2)) :=
    twisted_diff_multiscale_l1_of_step_bound A hA2 C_A (by positivity)
      (fun θ j => hstep_de A (by omega) θ j)
  let c₀ : ℝ := 2 / (9 * Real.pi ^ 2)
  let C_g : ℝ := (4 / Real.sqrt (2 * η * c₀ * Real.pi ^ 2 / 4) + 4) / 3
  let C_exp : ℝ := 6 ^ (4 * η) * (5 * ((Nat.ceil (1 / (4 * η)) + 1 : ℕ) : ℝ) / Real.log (19 / 18))
  let C_stp : ℝ := (4 * C_A * (2 : ℝ) ^ (A - 2)) ^ (4 * η)
  have hCg_pos : 0 < C_g := by positivity
  have hCexp_pos : 0 < C_exp :=
    mul_pos (by positivity) (div_pos (by positivity) (Real.log_pos (by norm_num)))
  have hCstp_pos : 0 < C_stp := by positivity
  have hmain := twisted_slice_diff_lp_envelope_of_bounds p hp1 hp2 C_stat2 (by positivity) h_stat2
    C_A (by positivity) h_l1_diff C_g hCg_pos
    (fun t ht => dft_gaussian_rate_sum_explicit (2 * η * c₀) (by positivity) t ht)
    C_exp hCexp_pos (fun t ht => exp_neg_decay_rpow_explicit η hη0 hη14 t ht)
    C_stp hCstp_pos (fun t ht => step_factor_rpow_explicit C_A η (by positivity) hη0 hη14 t ht)
    s hs16
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  let M_p : ℝ := 2 * C_stat2 ^ (1 / q₂)
  let β : ℝ := q₂ * (p - 1) / (p * (q₂ - 1))
  have hβ_nn : 0 ≤ β := by
    have : 0 < q₂ - 1 := by linarith
    dsimp [β]; positivity
  have hβ_le1 : β ≤ 1 := by
    have hq2m1 : 0 < q₂ - 1 := by linarith
    dsimp [β, q₂]; rw [div_le_one (by positivity)]; nlinarith
  have hMp_ge1 : 1 ≤ M_p := by
    have : 1 ≤ C_stat2 ^ (1 / q₂) := Real.one_le_rpow hCs2_ge1 (by positivity)
    dsimp [M_p]; linarith
  have hMp_le : M_p ^ β ≤ Real.exp (Real.exp (2 * c₂ * x + 1)) := by
    have h1 : C_stat2 ^ (1 / q₂) ≤ C_stat2 :=
      (Real.rpow_le_rpow_of_exponent_le hCs2_ge1 ((div_le_one (by positivity : 0 < q₂)).mpr (by linarith))).trans_eq
        (Real.rpow_one _)
    have h2 : M_p ^ β ≤ M_p :=
      (Real.rpow_le_rpow_of_exponent_le hMp_ge1 hβ_le1).trans_eq (Real.rpow_one _)
    have h3 : 2 * C_stat2 ≤ Real.exp (Real.exp (c₂ * (2 * x) + 1)) :=
      de_two_mul_exp_le (by positivity)
    calc M_p ^ β ≤ 2 * C_stat2 ^ (1 / q₂) := h2
      _ ≤ 2 * C_stat2 := by gcongr
      _ ≤ Real.exp (Real.exp (2 * c₂ * x + 1)) := h3.trans (de_mono (by linarith))
  have hCexp_bd : C_exp ≤ 2850 * x := by
    let α : ℝ := Real.log (19 / 18)
    have hα_pos : 0 < α := Real.log_pos (by norm_num)
    have hα_lb : 1 / 19 ≤ α := by
      have h := Real.add_one_le_exp (-α)
      rw [Real.exp_neg, Real.exp_log (by norm_num)] at h
      linarith
    have h6_bd : (6 : ℝ) ^ (4 * η) ≤ 6 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) h4η_le1).trans_eq (Real.rpow_one _)
    have hn_bd : ((Nat.ceil (1 / (4 * η)) + 1 : ℕ) : ℝ) ≤ 5 * x := by
      have h14η : 1 / (4 * η) ≤ 4 * x := by
        have h4η_eq : 4 * η = (2 - p) / p ^ 2 := by dsimp [η]; ring
        rw [h4η_eq, one_div_div, show 4 * x = 4 / (2 - p) by dsimp [x]; ring]
        exact div_le_div_of_nonneg_right (by nlinarith) h2mp_pos.le
      have hc : (Nat.ceil (1 / (4 * η)) : ℝ) < 1 / (4 * η) + 1 := Nat.ceil_lt_add_one (by positivity)
      push_cast; linarith
    have hfrac : 5 * ((Nat.ceil (1 / (4 * η)) + 1 : ℕ) : ℝ) / α ≤ 475 * x := by
      rw [div_le_iff₀ hα_pos]
      calc 5 * ((Nat.ceil (1 / (4 * η)) + 1 : ℕ) : ℝ) ≤ 25 * x := by linarith
        _ = (475 * x) * (1 / 19) := by ring
        _ ≤ (475 * x) * α := mul_le_mul_of_nonneg_left hα_lb (by positivity)
    calc C_exp = 6 ^ (4 * η) * (5 * ((Nat.ceil (1 / (4 * η)) + 1 : ℕ) : ℝ) / α) := rfl
      _ ≤ 6 * (475 * x) := mul_le_mul h6_bd hfrac (by positivity) (by norm_num)
      _ = 2850 * x := by ring
  have hgauss_bd : (2 / Real.sqrt (c₀ / 2)) ^ (4 * η) * C_g ≤ 408 * x := by
    have hπ_pos : 0 < Real.pi := Real.pi_pos
    have hc0_eq : 2 / Real.sqrt (c₀ / 2) = 6 * Real.pi := by
      have hsq : Real.sqrt (c₀ / 2) = 1 / (3 * Real.pi) := by
        rw [show c₀ / 2 = (1 / (3 * Real.pi)) ^ 2 by dsimp [c₀]; field_simp [hπ_pos.ne']; ring,
          Real.sqrt_sq (by positivity)]
      rw [hsq]; field_simp [hπ_pos.ne']; ring
    have hbase_ge1 : 1 ≤ 6 * Real.pi := by nlinarith [Real.two_le_pi]
    have hpow_le24 : (2 / Real.sqrt (c₀ / 2)) ^ (4 * η) ≤ 24 := by
      rw [hc0_eq]
      calc (6 * Real.pi) ^ (4 * η) ≤ (6 * Real.pi) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hbase_ge1 h4η_le1
        _ = 6 * Real.pi := Real.rpow_one _
        _ ≤ 24 := by linarith [Real.pi_lt_four]
    have hCg_bd : C_g ≤ 17 * x := by
      have hμ_eq : 2 * η * c₀ * Real.pi ^ 2 / 4 = η / 9 := by
        dsimp [c₀]; field_simp [hπ_pos.ne']; ring
      have hsq_eq : Real.sqrt (η / 9) = Real.sqrt η / 3 := by
        rw [Real.sqrt_div hη0.le, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hCg_eq : C_g = 4 / Real.sqrt η + 4 / 3 := by
        dsimp [C_g]; rw [hμ_eq, hsq_eq]; field_simp [(Real.sqrt_pos.mpr hη0).ne']
      have hinv_sqrt : 1 / Real.sqrt η ≤ 4 * x := by
        have h1 := one_div_sqrt_eta_le p hp32 hp2
        have hx_eq : 4 / (2 - p) = 4 * x := by dsimp [x]; ring
        have hη_eq : (2 - p) / (4 * p ^ 2) = η := rfl
        rw [hη_eq, hx_eq] at h1
        exact h1
      have h4sqrt : 4 / Real.sqrt η ≤ 16 * x := by
        rw [show 4 / Real.sqrt η = 4 * (1 / Real.sqrt η) by ring]
        linarith
      rw [hCg_eq]; linarith
    calc (2 / Real.sqrt (c₀ / 2)) ^ (4 * η) * C_g ≤ 24 * (17 * x) :=
          mul_le_mul hpow_le24 hCg_bd hCg_pos.le (by norm_num)
      _ = 408 * x := by ring
  refine (de_env_combine_bound c₁ c₂ x M_p β C_g C_exp C_stp c₀ η A (by omega) hc1_pos hc2_pos hx1
    h4η_le1 hA_le hMp_le (by positivity) hCexp_pos.le hCstp_pos.le (by positivity)
    hCexp_bd hgauss_bd rfl).trans_eq ?_
  dsimp [c_env, c_stp, x]; ring_nf

theorem double_exp_critical_lp_asymptotic_explicit
    (hdec2 : DoubleExpTwistedFourierDecay) :
    ∃ c_tr : ℝ, 0 < c_tr ∧ ∀ p : ℝ, 3 / 2 ≤ p → p < 2 →
      ∀ (f : ℕ → ℝ) (δ ε : ℝ), 0 < δ → 0 < ε →
        (∀ᶠ N in Filter.atTop, logDensityAt (collatzExceptionalSet (monoNatEnvelope f)) N ≤ δ) →
        ∀ᶠ K in Filter.atTop, dyadicShellDensity (collatzExceptionalSet f) K ≤
          Real.exp (Real.exp (c_tr / (2 - p))) * δ ^ (1 - 1 / p) + ε := by
  obtain ⟨c₂, hc2_pos, hstat_de⟩ := stationary_lp_uniform_double_exp hdec2
  obtain ⟨c_env, hcenv_pos, henv_de⟩ := twisted_slice_diff_lp_envelope_double_exp hdec2
  let M_b : ℝ := max c₂ c_env
  let K_tr : ℝ := (2 : ℝ) ^ 22
  let c_tr : ℝ := M_b + K_tr + 40
  refine ⟨c_tr, by positivity, fun p hp32 hp2 f δ ε hδ hε hlog => ?_⟩
  have hp1 : 1 < p := by linarith
  have hp_pos : 0 < p := by positivity
  have h2mp_pos : 0 < 2 - p := sub_pos.mpr hp2
  let x : ℝ := 1 / (2 - p)
  have hx2 : 2 ≤ x := by dsimp [x]; rw [le_div_iff₀ h2mp_pos]; linarith
  let C_stat : ℝ := Real.exp (Real.exp (c₂ * x))
  let C_env : ℝ := Real.exp (Real.exp (c_env * x))
  obtain ⟨s₀, hs0_256, C_nb, hCnb_pos, h_narrow⟩ :=
    narrow_slice_uniform_lp_and_tail_of_bounds p hp1 hp2
      C_stat (by positivity) (fun s hs => (hstat_de p hp32 hp2 s hs).trans_eq (by dsimp [C_stat, x]; ring_nf))
      C_env (by positivity) (fun s hs => (henv_de p hp32 hp2 s hs).trans_eq (by dsimp [C_env, x]; ring_nf))
  obtain ⟨_, hfull⟩ := critical_lp_full_dyadic_shell_of_narrow p hp1 hp2
    s₀ ((C_stat ^ (1 / p) + 30 * C_env) ^ p) C_nb (by positivity) hCnb_pos h_narrow
  let C_p : ℝ := 1 + (2 : ℝ) ^ p * (12 * (30000 : ℝ) ^ (p - 1) * (C_stat ^ (1 / p) + 30 * C_env) ^ p)
  let C_tail : ℝ := 24 * C_nb * (20 : ℝ) ^ ((2 - p) / (4 * p ^ 2) / 32)
  let K₀ : ℕ := max 2000 (10 * s₀)
  have hasym := critical_lp_asymptotic_of_full_dyadic_shell p hp1 hp2 K₀ C_p C_tail
    (by positivity) (by positivity) hfull f δ ε hδ hε hlog
  have hCp_bd : 2 * C_p ≤ Real.exp (Real.exp (c_tr / (2 - p))) := by
    have hCs_ge1 : 1 ≤ C_stat := Real.one_le_exp (Real.exp_nonneg _)
    have hCe_ge1 : 1 ≤ C_env := Real.one_le_exp (Real.exp_nonneg _)
    have hCs_p : C_stat ^ (1 / p) ≤ C_stat :=
      (Real.rpow_le_rpow_of_exponent_le hCs_ge1 ((div_le_one hp_pos).mpr hp1.le)).trans_eq
        (Real.rpow_one _)
    have hMb_c2 : c₂ ≤ M_b := le_max_left _ _
    have hMb_env : c_env ≤ M_b := le_max_right _ _
    have h30_bd : 30 * C_env ≤ Real.exp (Real.exp (M_b * x + 31)) :=
      (de_mul_const_le (K := 30) (by norm_num) (by positivity)).trans
        (de_mono (by have := mul_le_mul_of_nonneg_right hMb_env (by positivity : 0 ≤ x); linarith))
    have hCs_bd : C_stat ^ (1 / p) ≤ Real.exp (Real.exp (M_b * x + 31)) :=
      hCs_p.trans (de_mono (by have := mul_le_mul_of_nonneg_right hMb_c2 (by positivity : 0 ≤ x); linarith))
    have hsum_le : C_stat ^ (1 / p) + 30 * C_env ≤ Real.exp (Real.exp (M_b * x + 32)) :=
      (add_le_add hCs_bd h30_bd).trans
        ((de_add_le (by positivity) (by positivity)).trans (de_mono (by simp only [max_self]; linarith)))
    have hpow_le : (C_stat ^ (1 / p) + 30 * C_env) ^ p ≤ Real.exp (Real.exp (M_b * x + 33)) := by
      have hge1 : 1 ≤ C_stat ^ (1 / p) + 30 * C_env := by
        linarith [hCe_ge1, show (0 : ℝ) ≤ C_stat ^ (1 / p) by positivity]
      calc (C_stat ^ (1 / p) + 30 * C_env) ^ p
          ≤ (C_stat ^ (1 / p) + 30 * C_env) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 hp2.le
        _ = (C_stat ^ (1 / p) + 30 * C_env) ^ 2 := Real.rpow_two _
        _ = (C_stat ^ (1 / p) + 30 * C_env) * (C_stat ^ (1 / p) + 30 * C_env) := sq _
        _ ≤ Real.exp (Real.exp (M_b * x + 32)) * Real.exp (Real.exp (M_b * x + 32)) :=
            mul_le_mul hsum_le hsum_le (by positivity) (by positivity)
        _ ≤ Real.exp (Real.exp (M_b * x + 32 + 1)) :=
            (de_mul_le (by positivity) (by positivity)).trans_eq (by simp only [max_self])
        _ ≤ Real.exp (Real.exp (M_b * x + 33)) := de_mono (by linarith)
    have h2p_le : (2 : ℝ) ^ p ≤ 4 := by
      calc (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2.le
        _ = 4 := by norm_num
    have h30k_le : (30000 : ℝ) ^ (p - 1) ≤ 30000 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one _)
    have h2Cp_le : 2 * C_p ≤ K_tr * Real.exp (Real.exp (M_b * x + 33)) := by
      have h1exp : 1 ≤ Real.exp (Real.exp (M_b * x + 33)) := Real.one_le_exp (Real.exp_nonneg _)
      have hmul : 2 * ((2 : ℝ) ^ p * (12 * (30000 : ℝ) ^ (p - 1) * (C_stat ^ (1 / p) + 30 * C_env) ^ p)) ≤
          2880000 * Real.exp (Real.exp (M_b * x + 33)) := by
        have hcoeff : 2 * ((2 : ℝ) ^ p * (12 * (30000 : ℝ) ^ (p - 1))) ≤ 2880000 := by
          have : 0 ≤ (2 : ℝ) ^ p := by positivity
          have : 0 ≤ (30000 : ℝ) ^ (p - 1) := by positivity
          nlinarith
        calc 2 * ((2 : ℝ) ^ p * (12 * (30000 : ℝ) ^ (p - 1) * (C_stat ^ (1 / p) + 30 * C_env) ^ p))
            = (2 * ((2 : ℝ) ^ p * (12 * (30000 : ℝ) ^ (p - 1)))) * (C_stat ^ (1 / p) + 30 * C_env) ^ p := by ring
          _ ≤ 2880000 * Real.exp (Real.exp (M_b * x + 33)) :=
              mul_le_mul hcoeff hpow_le (by positivity) (by norm_num)
      dsimp [C_p, K_tr]; linarith
    have hKtr_ge1 : 1 ≤ K_tr := by dsimp [K_tr]; norm_num
    calc 2 * C_p ≤ K_tr * Real.exp (Real.exp (M_b * x + 33)) := h2Cp_le
      _ ≤ Real.exp (Real.exp (M_b * x + 33 + K_tr + 1)) := de_mul_const_le hKtr_ge1 (by positivity)
      _ ≤ Real.exp (Real.exp (c_tr / (2 - p))) := by
          apply de_mono
          have hc_eq : c_tr / (2 - p) = c_tr * x := by dsimp [x]; ring
          have hMb_nn : 0 ≤ M_b := le_trans hc2_pos.le hMb_c2
          have hMx : M_b ≤ M_b * x := le_mul_of_one_le_right hMb_nn (by linarith)
          rw [hc_eq]; dsimp [c_tr]; nlinarith
  refine hasym.mono fun K hK => hK.trans (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_right hCp_bd (by positivity)

/-- **Principal Declaration (`critical_l2_subpoly_asymptotic_shell_density_bound`):**
    Under `DoubleExpTwistedFourierDecay`, optimising `p = 2 - ε_p(δ)` near `2⁻` upgrades
    polynomial transfer `O_p(δ^(1 - 1/p))` to the unconditional critical `p = 2` sub-polynomial
    endpoint `C_0 * δ^(1/2) * exp(C_1 * log(2 + δ⁻¹) / log(2 + log(2 + δ⁻¹))) + ε`. -/
theorem critical_l2_subpoly_asymptotic_shell_density_bound
    (hdec2 : DoubleExpTwistedFourierDecay) :
    ∃ C_0 C_1 : ℝ, 0 < C_0 ∧ 0 < C_1 ∧
      ∀ (f : ℕ → ℝ) (δ ε : ℝ), 0 < δ → δ ≤ 1 → 0 < ε →
        (∀ᶠ N in Filter.atTop, logDensityAt (collatzExceptionalSet (monoNatEnvelope f)) N ≤ δ) →
        ∀ᶠ K in Filter.atTop, dyadicShellDensity (collatzExceptionalSet f) K ≤
          C_0 * δ ^ (1 / 2 : ℝ) *
            Real.exp (C_1 * Real.log (2 + δ⁻¹) / Real.log (2 + Real.log (2 + δ⁻¹))) + ε := by
  obtain ⟨c_tr, hctr_pos, htr⟩ := double_exp_critical_lp_asymptotic_explicit hdec2
  let C_0 : ℝ := Real.exp (Real.exp (4 * c_tr))
  let C_1 : ℝ := 6 + 2 * c_tr / 3
  refine ⟨C_0, C_1, by positivity, by positivity, fun f δ ε hδ hδ1 hε hlog => ?_⟩
  let L : ℝ := Real.log (2 + δ⁻¹)
  have h1_dinv : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1
  have h3_le : (3 : ℝ) ≤ 2 + δ⁻¹ := by linarith
  have hL_gt1 : 1 < L := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) he3
      _ ≤ L := Real.log_le_log (by norm_num) h3_le
  let LL : ℝ := Real.log (2 + L)
  have hLL_gt1 : 1 < LL := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) he3
      _ ≤ LL := Real.log_le_log (by norm_num) (by linarith)
  let ε_p : ℝ := min (1 / 4) (2 * c_tr / LL)
  have hεp_pos : 0 < ε_p := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hεp_le14 : ε_p ≤ 1 / 4 := min_le_left _ _
  have hεp_leLL : ε_p ≤ 2 * c_tr / LL := min_le_right _ _
  let p : ℝ := 2 - ε_p
  have hp32 : 3 / 2 ≤ p := by dsimp [p]; linarith
  have hp2 : p < 2 := by dsimp [p]; linarith
  have hp_pos : 0 < p := by positivity
  have h2mp_eq : 2 - p = ε_p := by dsimp [p]; ring
  have hhas := htr p hp32 hp2 f δ ε hδ hε hlog
  have hδ_split : δ ^ (1 - 1 / p) ≤ δ ^ (1 / 2 : ℝ) * Real.exp (L * (ε_p / 3)) := by
    have hsub : 1 - 1 / p = (1 / 2 : ℝ) - ε_p / (2 * p) := by
      have : ε_p = 2 - p := h2mp_eq.symm
      rw [this]; field_simp [hp_pos.ne']; ring
    have hpow_sub : δ ^ (1 - 1 / p) = δ ^ (1 / 2 : ℝ) * (δ⁻¹) ^ (ε_p / (2 * p)) := by
      rw [hsub, Real.rpow_sub hδ, div_eq_mul_inv, Real.inv_rpow hδ.le]
    have h_exp_L : δ⁻¹ ≤ Real.exp L := by
      dsimp [L]; rw [Real.exp_log (by linarith)]; linarith
    have hexp_le : ε_p / (2 * p) ≤ ε_p / 3 := by
      have h3_2p : 3 ≤ 2 * p := by dsimp [p]; linarith
      exact div_le_div_of_nonneg_left hεp_pos.le (by norm_num) h3_2p
    have h_dinv_bd : (δ⁻¹) ^ (ε_p / (2 * p)) ≤ Real.exp (L * (ε_p / 3)) := by
      calc (δ⁻¹) ^ (ε_p / (2 * p)) ≤ (δ⁻¹) ^ (ε_p / 3) :=
            Real.rpow_le_rpow_of_exponent_le h1_dinv hexp_le
        _ ≤ (Real.exp L) ^ (ε_p / 3) :=
            Real.rpow_le_rpow (by positivity) h_exp_L (by positivity)
        _ = Real.exp (L * (ε_p / 3)) := by
            rw [Real.rpow_def_of_pos (Real.exp_pos L), Real.log_exp]
    rw [hpow_sub]; exact mul_le_mul_of_nonneg_left h_dinv_bd (by positivity)
  have hL_eps : L * (ε_p / 3) ≤ (2 * c_tr / 3) * L / LL := by
    calc L * (ε_p / 3) ≤ L * ((2 * c_tr / LL) / 3) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hεp_leLL (by norm_num)) (by linarith)
      _ = (2 * c_tr / 3) * L / LL := by ring
  have hprod_bd : Real.exp (Real.exp (c_tr / (2 - p))) * δ ^ (1 - 1 / p) ≤
      C_0 * δ ^ (1 / 2 : ℝ) * Real.exp (C_1 * L / LL) := by
    by_cases hcase : 2 * c_tr / LL ≤ 1 / 4
    · have hεp_eq : ε_p = 2 * c_tr / LL := min_eq_right hcase
      have hratio : c_tr / (2 - p) = LL / 2 := by
        rw [h2mp_eq, hεp_eq]; field_simp [hctr_pos.ne', (by linarith : (0 : ℝ) < LL)]
      have hexp_sq : Real.exp (c_tr / (2 - p)) = Real.sqrt (2 + L) := by
        rw [hratio, show LL / 2 = (1 / 2 : ℝ) * Real.log (2 + L) by dsimp [LL]; ring,
          ← Real.log_rpow (by linarith), Real.exp_log (by positivity), Real.sqrt_eq_rpow]
      have hsqrt_le : Real.sqrt (2 + L) ≤ 6 * L / LL := by
        have hs_pos : 0 < Real.sqrt (2 + L) := Real.sqrt_pos.mpr (by linarith)
        have hlog_sq : LL = 2 * Real.log (Real.sqrt (2 + L)) := by
          dsimp [LL]; rw [Real.sqrt_eq_rpow, Real.log_rpow (by linarith)]; ring
        have hlog_le : Real.log (Real.sqrt (2 + L)) ≤ Real.sqrt (2 + L) :=
          (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith)
        have hmul_le : Real.sqrt (2 + L) * LL ≤ 6 * L := by
          calc Real.sqrt (2 + L) * LL = 2 * (Real.sqrt (2 + L) * Real.log (Real.sqrt (2 + L))) := by
                rw [hlog_sq]; ring
            _ ≤ 2 * (Real.sqrt (2 + L) * Real.sqrt (2 + L)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le hs_pos.le) (by norm_num)
            _ = 2 * (2 + L) := by rw [Real.mul_self_sqrt (by linarith)]
            _ ≤ 6 * L := by linarith
        exact (le_div_iff₀ (by linarith)).mpr hmul_le
      have hC0_ge1 : 1 ≤ C_0 := Real.one_le_exp (Real.exp_nonneg _)
      calc Real.exp (Real.exp (c_tr / (2 - p))) * δ ^ (1 - 1 / p)
          ≤ Real.exp (6 * L / LL) * (δ ^ (1 / 2 : ℝ) * Real.exp (L * (ε_p / 3))) := by
            gcongr; exact hexp_sq.trans_le hsqrt_le
        _ ≤ δ ^ (1 / 2 : ℝ) * (Real.exp (6 * L / LL) * Real.exp ((2 * c_tr / 3) * L / LL)) := by
            rw [mul_left_comm]; gcongr
        _ = δ ^ (1 / 2 : ℝ) * Real.exp (C_1 * L / LL) := by
            rw [← Real.exp_add]; congr 2; dsimp [C_1]; ring
        _ ≤ C_0 * δ ^ (1 / 2 : ℝ) * Real.exp (C_1 * L / LL) := by
            have h1 : δ ^ (1 / 2 : ℝ) ≤ C_0 * δ ^ (1 / 2 : ℝ) :=
              le_mul_of_one_le_left (by positivity) hC0_ge1
            calc δ ^ (1 / 2 : ℝ) * Real.exp (C_1 * L / LL)
                ≤ (C_0 * δ ^ (1 / 2 : ℝ)) * Real.exp (C_1 * L / LL) :=
                  mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
              _ = C_0 * δ ^ (1 / 2 : ℝ) * Real.exp (C_1 * L / LL) := by ring
    · have hcase' : 1 / 4 ≤ 2 * c_tr / LL := le_of_not_ge hcase
      have hεp_eq : ε_p = 1 / 4 := min_eq_left hcase'
      have hratio : c_tr / (2 - p) = 4 * c_tr := by rw [h2mp_eq, hεp_eq]; ring
      have hC1_ge : (2 * c_tr / 3) * L / LL ≤ C_1 * L / LL := by
        have h6 : 2 * c_tr / 3 ≤ C_1 := by dsimp [C_1]; linarith
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h6 (by linarith)) (by positivity)
      calc Real.exp (Real.exp (c_tr / (2 - p))) * δ ^ (1 - 1 / p)
          ≤ C_0 * (δ ^ (1 / 2 : ℝ) * Real.exp (L * (ε_p / 3))) := by
            rw [hratio]; exact mul_le_mul_of_nonneg_left hδ_split (by positivity)
        _ ≤ C_0 * δ ^ (1 / 2 : ℝ) * Real.exp (C_1 * L / LL) := by
            rw [mul_assoc]; gcongr; exact hL_eps.trans hC1_ge
  refine hhas.mono fun K hK => hK.trans (add_le_add hprod_bd le_rfl)

end
end PostTaoBridge.CriticalL2SubpolyEndpoint

/- APAF Bioinformatics | CriticalL2SubpolyEndpoint.lean | Approved | 2026-12-10 -/
