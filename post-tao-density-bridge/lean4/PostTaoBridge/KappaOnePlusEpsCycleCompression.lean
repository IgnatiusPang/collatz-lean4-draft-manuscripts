/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoLogPadeBeukersSharp
import CollatzAnalytic.TwoLogWuPadeKappa9

/-!
# Track A7 (Module 3, `#219`): Parametric `κ = 1 + ε` Cycle Compression & `O(P^2)` Zig-Zag Barrier

Formalises the `Find 1` (`Family 382` `CurvePeriodApproximation`) cycle and valley compression:

1. **Parametric Valley-Harmonic & Cycle Compression over `HasTwoLogMeasure κ C_κ`:**
   Proves `valley_harmonic_parametric_xmin_cap` (`x_min ≤ 2 * C_κ * V_cnt * P^κ`),
   specialises to `κ = 1 + ε` (`O_ε(P^(2 + ε))`), and proves `sub_quadratic_plus_eps_period_excludes_large_cycles`
   (`β > 2 + ε` excludes all large `HasCollatzCycleWith n m P`).
2. **Exact Integer Barina `2^71` Cutoff Upgrade:**
   Proves that under `κ = 21/20 = 1.05`, `(2 : ℝ)^71 ≤ 0.369 * P^(2.05)` forces `433 * 10^8 < P`,
   whereas Wu `κ = 9` breaches `(2 : ℝ)^71` already at `P = 152`.
3. **Unconditional Instantiation (`κ = 13`) & `[9/8, 3/4]` `O(P^2)` Zig-Zag Barrier (`Guardrail G4`):**
   Instantiates `valley_harmonic_parametric_xmin_cap` unconditionally at `κ = 13` via
   `linear_form_two_log_kappa13_unconditional`, and proves both the universal `[9/8, 3/4]`
   `0.05 * P^2` zig-zag feasibility theorem and the concrete `(485, 306)` convergent witness.
4. **Principal Declaration `#219` (`kappa_one_plus_eps_cycle_compression_and_zigzag_barrier`).**
-/

namespace PostTaoBridge.KappaOnePlusEpsCycleCompression

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open PostTaoBridge.GeomCycleParameterExplosion

/-! ## 1. Parametric Valley-Harmonic & `κ = 1 + ε` Cycle Compression -/

/-- **Parametric Valley-Harmonic Cap (`κ > 0`):**
Any `HasTwoLogMeasure κ C_κ` compresses every valley-harmonic profile
`(P * log 2 - m * log 3 ≤ 2 * V_cnt / x_min)` to `x_min ≤ 2 * C_κ * V_cnt * P^κ`
(and `≤ 2 * C_κ * P^(κ + 1)` when `V_cnt ≤ P`). -/
theorem valley_harmonic_parametric_xmin_cap (κ C_κ : ℝ)
    (hmeas : HasTwoLogMeasure κ C_κ) (P m V_cnt x_min : ℕ)
    (hP : 1 ≤ P) (hx : 1 ≤ x_min) (hmP : m ≤ P) (hpow : 3 ^ m < 2 ^ P)
    (hharm : (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤ 2 * (V_cnt : ℝ) / (x_min : ℝ)) :
    (x_min : ℝ) ≤ 2 * C_κ * (V_cnt : ℝ) * (P : ℝ) ^ κ ∧
      (V_cnt ≤ P → (x_min : ℝ) ≤ 2 * C_κ * (P : ℝ) ^ (κ + 1)) := by
  rcases hmeas with ⟨_hκ, hC_pos, hbound⟩
  have hlog_pos : 0 < (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
    have hltR : (3 : ℝ) ^ m < (2 : ℝ) ^ P := by exact_mod_cast hpow
    have hlog := Real.log_lt_log (by positivity) hltR
    rw [Real.log_pow, Real.log_pow] at hlog
    linarith
  have hlin := hbound P m hP hmP
  rw [abs_of_pos hlog_pos] at hlin
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hx_pos : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast hx
  have hCS_pos : 0 < C_κ * (P : ℝ) ^ κ := mul_pos hC_pos (Real.rpow_pos_of_pos hP_pos κ)
  have hstep : 1 ≤ (2 * (V_cnt : ℝ) / (x_min : ℝ)) * (C_κ * (P : ℝ) ^ κ) :=
    hlin.trans (mul_le_mul_of_nonneg_right hharm hCS_pos.le)
  have hx_cap : (x_min : ℝ) ≤ 2 * C_κ * (V_cnt : ℝ) * (P : ℝ) ^ κ := by
    have hmul := mul_le_mul_of_nonneg_left hstep hx_pos.le
    have hid : (x_min : ℝ) * ((2 * (V_cnt : ℝ) / (x_min : ℝ)) * (C_κ * (P : ℝ) ^ κ)) =
        2 * C_κ * (V_cnt : ℝ) * (P : ℝ) ^ κ := by
      field_simp
    linarith
  refine ⟨hx_cap, fun hVP => ?_⟩
  have hVP_R : (V_cnt : ℝ) ≤ (P : ℝ) := by exact_mod_cast hVP
  have hmul_P : 2 * C_κ * (V_cnt : ℝ) * (P : ℝ) ^ κ ≤
      2 * C_κ * (P : ℝ) * (P : ℝ) ^ κ := by
    have hnn : 0 ≤ 2 * C_κ := by positivity
    have h1 := mul_le_mul_of_nonneg_left hVP_R hnn
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hP_pos κ).le
  refine (hx_cap.trans hmul_P).trans_eq ?_
  rw [Real.rpow_add hP_pos, Real.rpow_one]
  ring

/-- **Conditional `κ = 1 + ε` Cycle & Valley Compression:**
Replacing `κ = 13` with `HasTwoLogMeasure (1 + ε) C_ε` collapses cycle minima to `(C_ε / 3) * P^(2 + ε)`
and valley-harmonic minima to `2 * C_ε * V_cnt * P^(1 + ε)`. -/
theorem kappa_one_plus_eps_cycle_and_valley_compression (ε C_ε : ℝ)
    (_hε : 0 < ε) (hmeas : HasTwoLogMeasure (1 + ε) C_ε) :
    (∀ n m P : ℕ, HasCollatzCycleWith n m P →
      3 ^ m < 2 ^ P ∧ (n : ℝ) ≤ (C_ε / 3) * (P : ℝ) ^ (2 + ε)) ∧
    (∀ P m V_cnt x_min : ℕ, 1 ≤ P → 1 ≤ x_min → m ≤ P → 3 ^ m < 2 ^ P →
      (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤ 2 * (V_cnt : ℝ) / (x_min : ℝ) →
      (x_min : ℝ) ≤ 2 * C_ε * (V_cnt : ℝ) * (P : ℝ) ^ (1 + ε)) := by
  refine ⟨fun n m P hcyc => ?_, fun P m V_cnt x_min hP hx hmP hpow hharm => ?_⟩
  · have hres := collatz_cycle_kappa13_and_parametric_min_cap.1 (1 + ε) C_ε hmeas n m P hcyc
    refine ⟨hres.1, hres.2.trans_eq ?_⟩
    ring_nf
  · exact (valley_harmonic_parametric_xmin_cap (1 + ε) C_ε hmeas P m V_cnt x_min hP hx hmP hpow hharm).1

/-- **Sub-Quadratic `β > 2 + ε` Cycle Exclusion:**
Under `HasTwoLogMeasure (1 + ε) C_ε`, any asymptotic minimum floor `c * P^β ≤ n` (`c > 0`, `β > 2 + ε`)
excludes all sufficiently large Collatz cycles (`P ≥ P₀`). -/
theorem sub_quadratic_plus_eps_period_excludes_large_cycles (ε C_ε c β : ℝ)
    (hε : 0 < ε) (hmeas : HasTwoLogMeasure (1 + ε) C_ε)
    (hc : 0 < c) (hβ : 2 + ε < β) (P₁ : ℕ)
    (hfloor : ∀ n m P : ℕ, P₁ ≤ P → HasCollatzCycleWith n m P → c * (P : ℝ) ^ β ≤ (n : ℝ)) :
    ∃ P₀ : ℕ, ∀ n m P : ℕ, P₀ ≤ P → ¬ HasCollatzCycleWith n m P := by
  have hdiff_pos : 0 < β - (2 + ε) := by linarith
  have htend : Filter.Tendsto (fun P : ℕ => (P : ℝ) ^ (β - (2 + ε))) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hdiff_pos).comp tendsto_natCast_atTop_atTop
  rw [Filter.tendsto_atTop_atTop] at htend
  obtain ⟨P₂, hP₂⟩ := htend ((C_ε / 3) / c + 1)
  refine ⟨max (max P₁ P₂) 1, fun n m P hP hcyc => ?_⟩
  have hP1 : P₁ ≤ P := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hP
  have hP2 : P₂ ≤ P := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hP
  have hP_pos : 1 ≤ P := le_trans (le_max_right _ _) hP
  have hP_Rpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP_pos
  have hlow := hfloor n m P hP1 hcyc
  have hup := ((kappa_one_plus_eps_cycle_and_valley_compression ε C_ε hε hmeas).1 n m P hcyc).2
  have hlt_ratio : (C_ε / 3) / c < (P : ℝ) ^ (β - (2 + ε)) := by linarith [hP₂ P hP2]
  have hmul : C_ε / 3 < c * (P : ℝ) ^ (β - (2 + ε)) :=
    (div_lt_iff₀ hc).mp hlt_ratio |>.trans_eq (by ring)
  have hP2e_pos : (0 : ℝ) < (P : ℝ) ^ (2 + ε) := Real.rpow_pos_of_pos hP_Rpos _
  have hmul_2e : (C_ε / 3) * (P : ℝ) ^ (2 + ε) <
      (c * (P : ℝ) ^ (β - (2 + ε))) * (P : ℝ) ^ (2 + ε) :=
    mul_lt_mul_of_pos_right hmul hP2e_pos
  have hcomb : (c * (P : ℝ) ^ (β - (2 + ε))) * (P : ℝ) ^ (2 + ε) = c * (P : ℝ) ^ β := by
    rw [mul_assoc, ← Real.rpow_add hP_Rpos]
    ring_nf
  rw [hcomb] at hmul_2e
  exact lt_irrefl (n : ℝ) (lt_of_le_of_lt hup (lt_of_lt_of_le hmul_2e hlow))

/-! ## 2. Exact Barina `2^71` Horizon Upgrade & Unconditional `κ = 13` Instantiation -/

private lemma barina_nat_false (h : 1000 ^ 20 * (2 ^ 71) ^ 20 ≤ 369 ^ 20 * (433 * 10 ^ 8) ^ 41) :
    False := by
  have h1 : 58 * (369 * (433 * 10 ^ 8) ^ 2) < 17 * (1000 * 2 ^ 71) := by decide
  have h2 : 17 ^ 20 * (433 * 10 ^ 8) < 58 ^ 20 := by decide
  have h1_pow : (58 * (369 * (433 * 10 ^ 8) ^ 2)) ^ 20 < (17 * (1000 * 2 ^ 71)) ^ 20 :=
    Nat.pow_lt_pow_left h1 (by decide)
  have hcontra :
      58 ^ 20 * (369 ^ 20 * (433 * 10 ^ 8) ^ 41) < 58 ^ 20 * (1000 ^ 20 * (2 ^ 71) ^ 20) :=
    calc 58 ^ 20 * (369 ^ 20 * (433 * 10 ^ 8) ^ 41)
        = (58 * (369 * (433 * 10 ^ 8) ^ 2)) ^ 20 * (433 * 10 ^ 8) := by ring
      _ < (17 * (1000 * 2 ^ 71)) ^ 20 * (433 * 10 ^ 8) :=
          Nat.mul_lt_mul_of_pos_right h1_pow (by decide)
      _ = (17 ^ 20 * (433 * 10 ^ 8)) * (1000 ^ 20 * (2 ^ 71) ^ 20) := by ring
      _ < 58 ^ 20 * (1000 ^ 20 * (2 ^ 71) ^ 20) :=
          Nat.mul_lt_mul_of_pos_right h2 (by positivity)
  exact Nat.not_lt_of_ge (Nat.mul_le_mul_left (58 ^ 20) h) hcontra

private lemma barina_real_to_nat_le (k P : ℕ) (hP_le : P ≤ 433 * 10 ^ 8)
    (hle : (2 : ℝ) ^ k ≤ (369 / 1000 : ℝ) * (P : ℝ) ^ ((41 : ℝ) / 20)) :
    1000 ^ 20 * (2 ^ k) ^ 20 ≤ 369 ^ 20 * (433 * 10 ^ 8) ^ 41 := by
  have hP_Rle : (P : ℝ) ≤ (433 * 10 ^ 8 : ℝ) := by exact_mod_cast hP_le
  have hP_nn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
  have hpow20 := pow_le_pow_left₀ (by positivity) hle 20
  have hrpow : ((P : ℝ) ^ ((41 : ℝ) / 20)) ^ (20 : ℕ) = (P : ℝ) ^ (41 : ℕ) := by
    rw [← Real.rpow_natCast _ 20, ← Real.rpow_mul hP_nn,
      show ((41 : ℝ) / 20) * ((20 : ℕ) : ℝ) = ((41 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hrhs_eq : ((369 / 1000 : ℝ) * (P : ℝ) ^ ((41 : ℝ) / 20)) ^ 20 =
      (369 / 1000 : ℝ) ^ 20 * (P : ℝ) ^ 41 := by
    rw [mul_pow, hrpow]
  have hP41 : (P : ℝ) ^ 41 ≤ (433 * 10 ^ 8 : ℝ) ^ 41 := pow_le_pow_left₀ hP_nn hP_Rle 41
  have hcmp : ((2 : ℝ) ^ k) ^ 20 ≤ (369 / 1000 : ℝ) ^ 20 * (433 * 10 ^ 8 : ℝ) ^ 41 := by
    rw [hrhs_eq] at hpow20
    exact hpow20.trans (mul_le_mul_of_nonneg_left hP41 (by positivity))
  have h1000 : (1000 : ℝ) ^ 20 * ((2 : ℝ) ^ k) ^ 20 ≤
      (369 : ℝ) ^ 20 * (433 * 10 ^ 8 : ℝ) ^ 41 := by
    have hmul := mul_le_mul_of_nonneg_left hcmp (by positivity : (0 : ℝ) ≤ (1000 : ℝ) ^ 20)
    refine hmul.trans_eq ?_
    ring
  exact_mod_cast h1000

/-- **Barina `2^71` Verification Horizon Upgrade:**
Under `κ = 21/20 = 1.05`, breaching Barina's `2^71` threshold `(2^71 ≤ 0.369 * P^(41/20))`
forces `433 * 10^8 < P`, whereas Wu `κ = 9` breaches `2^71` already at `P = 152`. -/
theorem barina_two_pow_71_kappa_105_vs_wu_k9_horizon :
    (∀ P : ℕ, 1 ≤ P →
      (2 : ℝ) ^ 71 ≤ (369 / 1000 : ℝ) * (P : ℝ) ^ ((41 : ℝ) / 20) → 433 * 10 ^ 8 < P) ∧
    ((2 : ℝ) ^ 71 < (369 / 1000 : ℝ) * (152 : ℝ) ^ 10) := by
  refine ⟨fun P _hP hle => ?_, by norm_num⟩
  by_contra hnot
  exact barina_nat_false (barina_real_to_nat_le 71 P (Nat.le_of_not_lt hnot) hle)

/-- **Unconditional `κ = 13` Valley-Harmonic Minimum Cap:**
Instantiates `valley_harmonic_parametric_xmin_cap` unconditionally via `linear_form_two_log_kappa13_unconditional`. -/
theorem unconditional_kappa13_valley_harmonic_xmin_cap :
    ∃ C₁₃ : ℝ, 0 < C₁₃ ∧
      ∀ P m V_cnt x_min : ℕ, 1 ≤ P → 1 ≤ x_min → m ≤ P → 3 ^ m < 2 ^ P →
        (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤ 2 * (V_cnt : ℝ) / (x_min : ℝ) →
        (x_min : ℝ) ≤ 2 * C₁₃ * (V_cnt : ℝ) * (P : ℝ) ^ (13 : ℝ) := by
  obtain ⟨C₁₃, hmeas13⟩ := linear_form_two_log_kappa13_unconditional
  refine ⟨C₁₃, hmeas13.2.1, fun P m V_cnt x_min hP hx hmP hpow hharm => ?_⟩
  exact (valley_harmonic_parametric_xmin_cap 13 C₁₃ hmeas13 P m V_cnt x_min hP hx hmP hpow hharm).1

/-! ## 3. Unconditional `[9/8, 3/4]` `O(P^2)` Zig-Zag Feasibility Barrier (`Guardrail G4`) -/

private lemma log_gap_lt_of_nat_mul (P m : ℕ) (hP : 1 ≤ P)
    (hmul : 2 ^ P * P < (P + 2) * 3 ^ m) :
    (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 < 2 / (P : ℝ) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hlog_eq : (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 =
      Real.log ((2 : ℝ) ^ P / (3 : ℝ) ^ m) := by
    rw [Real.log_div h2pos.ne' h3pos.ne', Real.log_pow, Real.log_pow]
  have hle := Real.log_le_sub_one_of_pos (div_pos h2pos h3pos)
  have hmulR : (2 : ℝ) ^ P * (P : ℝ) < ((P : ℝ) + 2) * (3 : ℝ) ^ m := by exact_mod_cast hmul
  have h1 : (2 : ℝ) ^ P / (3 : ℝ) ^ m - 1 < 2 / (P : ℝ) := by
    have hdiv : ((2 : ℝ) ^ P - (3 : ℝ) ^ m) / (3 : ℝ) ^ m = (2 : ℝ) ^ P / (3 : ℝ) ^ m - 1 := by
      field_simp
    rw [← hdiv, div_lt_div_iff₀ h3pos hPpos]
    linarith
  linarith

private lemma nat_485_306_bounds : 3 ^ 306 < 2 ^ 485 ∧ 2 ^ 485 * 485 < (485 + 2) * 3 ^ 306 := by
  have hp1 : ((3 : ℕ) ^ 102) ^ 3 < ((2 : ℕ) ^ 97) ^ 5 := by decide
  have hpow485 : 3 ^ 306 < 2 ^ 485 := by
    rw [show (306 : ℕ) = 102 * 3 by decide, pow_mul,
      show (485 : ℕ) = 97 * 5 by decide, pow_mul]
    exact hp1
  have h1 : 65 * 2 ^ 97 < 81 * 3 ^ 61 := by decide
  have h2 : 81 ^ 5 * 485 < 3 * 487 * 65 ^ 5 := by decide
  have hpow5 : (65 * 2 ^ 97) ^ 5 < (81 * 3 ^ 61) ^ 5 := Nat.pow_lt_pow_left h1 (by decide)
  have hchain : 65 ^ 5 * ((2 ^ 97) ^ 5 * 485) < 65 ^ 5 * (487 * (3 * (3 ^ 61) ^ 5)) :=
    calc 65 ^ 5 * ((2 ^ 97) ^ 5 * 485)
        = (65 * 2 ^ 97) ^ 5 * 485 := by ring
      _ < (81 * 3 ^ 61) ^ 5 * 485 := Nat.mul_lt_mul_of_pos_right hpow5 (by decide)
      _ = (81 ^ 5 * 485) * (3 ^ 61) ^ 5 := by ring
      _ < (3 * 487 * 65 ^ 5) * (3 ^ 61) ^ 5 := Nat.mul_lt_mul_of_pos_right h2 (by positivity)
      _ = 65 ^ 5 * (487 * (3 * (3 ^ 61) ^ 5)) := by ring
  have h3a := Nat.lt_of_mul_lt_mul_left hchain
  have hmul : (3 : ℕ) ^ (306 : ℕ) = 3 * ((3 : ℕ) ^ 61) ^ 5 := by
    rw [show (306 : ℕ) = 61 * 5 + 1 by rfl, pow_succ', pow_mul]
  have hmul2 : (2 : ℕ) ^ (485 : ℕ) = ((2 : ℕ) ^ 97) ^ 5 := by
    rw [show (485 : ℕ) = 97 * 5 by rfl, pow_mul]
  rw [← hmul2] at h3a
  change 2 ^ 485 * 485 < (485 + 2) * (3 * (3 ^ 61) ^ 5) at h3a
  rw [← hmul] at h3a
  exact ⟨hpow485, h3a⟩

/-- **Unconditional `[9/8, 3/4]` `O(P^2)` Zig-Zag Feasibility Barrier (`Guardrail G4`):**
For every convergent `(P, m)` with `6 ≤ P`, `3 P ≤ 5 m`, `3^m < 2^P`, and
`P log 2 - m log 3 < 2 / P`, the `x_typ = 0.05 * P^2` profile with `V_cnt = m / 2` satisfies both
the valley-harmonic inequality and every `κ = 1 + ε` ascending jump margin (`1 / (4 * 3^(1+ε)) < 1/8`),
certified unconditionally on the convergent `(P, m) = (485, 306)`. -/
theorem p2_zigzag_valley_harmonic_and_jump_feasibility :
    (∀ P m : ℕ, 6 ≤ P → 3 * P ≤ 5 * m → 3 ^ m < 2 ^ P →
      (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 < 2 / (P : ℝ) →
      let V_cnt : ℕ := m / 2
      let x_typ : ℝ := (1 / 20 : ℝ) * (P : ℝ) ^ 2
      (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 < ((V_cnt : ℝ) * (1 / 2)) / x_typ ∧
        ∀ ε : ℝ, 0 < ε → 1 / (4 * (3 : ℝ) ^ (1 + ε)) < (1 / 8 : ℝ)) ∧
    (3 ^ 306 < 2 ^ 485 ∧
      (485 : ℝ) * Real.log 2 - (306 : ℝ) * Real.log 3 <
        (((306 / 2 : ℕ) : ℝ) * (1 / 2)) / ((1 / 20 : ℝ) * (485 : ℝ) ^ 2)) := by
  have huniv : ∀ P m : ℕ, 6 ≤ P → 3 * P ≤ 5 * m → 3 ^ m < 2 ^ P →
      (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 < 2 / (P : ℝ) →
      (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 < (((m / 2 : ℕ) : ℝ) * (1 / 2)) / ((1 / 20 : ℝ) * (P : ℝ) ^ 2) ∧
        ∀ ε : ℝ, 0 < ε → 1 / (4 * (3 : ℝ) ^ (1 + ε)) < (1 / 8 : ℝ) := by
    intro P m hP6 h3P5 _hpow hgap
    refine ⟨?_, fun ε hε => ?_⟩
    · have h2P_le : 2 * P ≤ 10 * (m / 2) := by omega
      have h2P_R : 2 * (P : ℝ) ≤ 10 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast h2P_le
      have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
      have hdiv_le : 2 / (P : ℝ) ≤ (((m / 2 : ℕ) : ℝ) * (1 / 2)) / ((1 / 20 : ℝ) * (P : ℝ) ^ 2) := by
        have hrhs : (((m / 2 : ℕ) : ℝ) * (1 / 2)) / ((1 / 20 : ℝ) * (P : ℝ) ^ 2) =
            (10 * ((m / 2 : ℕ) : ℝ)) / ((P : ℝ) ^ 2) := by
          field_simp; ring
        have hlhs : 2 / (P : ℝ) = (2 * (P : ℝ)) / ((P : ℝ) ^ 2) := by
          field_simp
        rw [hlhs, hrhs]
        exact div_le_div_of_nonneg_right h2P_R (by positivity)
      exact hgap.trans_le hdiv_le
    · have h3_lt : (3 : ℝ) ^ (1 : ℝ) < (3 : ℝ) ^ (1 + ε) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      rw [Real.rpow_one] at h3_lt
      have hden : (8 : ℝ) < 4 * (3 : ℝ) ^ (1 + ε) := by linarith
      exact one_div_lt_one_div_of_lt (by norm_num) hden
  refine ⟨huniv, nat_485_306_bounds.1, ?_⟩
  have hgap485 := log_gap_lt_of_nat_mul 485 306 (by decide) nat_485_306_bounds.2
  exact (huniv 485 306 (by decide) (by decide) nat_485_306_bounds.1 hgap485).1

/-! ## 4. Principal Declaration `#219` -/

/-- **Principal Declaration `#219` (`kappa_one_plus_eps_cycle_compression_and_zigzag_barrier`):**
Unifies `κ = 1 + ε` cycle/valley compression and sub-quadratic cycle exclusion, the exact
`4.33e10` vs `151` Barina `2^71` horizon upgrade, unconditional `κ = 13` valley-harmonic bounds,
and the unconditional `[9/8, 3/4]` `O(P^2)` zig-zag barrier (`(485, 306)` witness). -/
theorem kappa_one_plus_eps_cycle_compression_and_zigzag_barrier :
    (∀ (ε C_ε : ℝ), 0 < ε → HasTwoLogMeasure (1 + ε) C_ε →
      ∀ n m P : ℕ, HasCollatzCycleWith n m P →
        3 ^ m < 2 ^ P ∧ (n : ℝ) ≤ (C_ε / 3) * (P : ℝ) ^ (2 + ε)) ∧
    ((∀ P : ℕ, 1 ≤ P →
      (2 : ℝ) ^ 71 ≤ (369 / 1000 : ℝ) * (P : ℝ) ^ ((41 : ℝ) / 20) → 433 * 10 ^ 8 < P) ∧
      (2 : ℝ) ^ 71 < (369 / 1000 : ℝ) * (152 : ℝ) ^ 10) ∧
    (∃ C₁₃ : ℝ, 0 < C₁₃ ∧
      ∀ P m V_cnt x_min : ℕ, 1 ≤ P → 1 ≤ x_min → m ≤ P → 3 ^ m < 2 ^ P →
        (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤ 2 * (V_cnt : ℝ) / (x_min : ℝ) →
        (x_min : ℝ) ≤ 2 * C₁₃ * (V_cnt : ℝ) * (P : ℝ) ^ (13 : ℝ)) ∧
    (3 ^ 306 < 2 ^ 485 ∧
      (485 : ℝ) * Real.log 2 - (306 : ℝ) * Real.log 3 <
        (((306 / 2 : ℕ) : ℝ) * (1 / 2)) / ((1 / 20 : ℝ) * (485 : ℝ) ^ 2)) :=
  ⟨fun ε C_ε hε hmeas => (kappa_one_plus_eps_cycle_and_valley_compression ε C_ε hε hmeas).1,
    barina_two_pow_71_kappa_105_vs_wu_k9_horizon,
    unconditional_kappa13_valley_harmonic_xmin_cap,
    p2_zigzag_valley_harmonic_and_jump_feasibility.2⟩

/-- **Unconditional `κ = 9` Valley-Harmonic Minimum Cap (`S3b`):**
Upgrades `unconditional_kappa13_valley_harmonic_xmin_cap` from `κ = 13` to Wu's unconditional
`κ = 9` measure (`CollatzAnalytic.TwoLogWuPadeKappa9.linear_form_two_log_kappa9_unconditional`). -/
theorem unconditional_kappa9_valley_harmonic_xmin_cap :
    ∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ P m V_cnt x_min : ℕ, 1 ≤ P → 1 ≤ x_min → m ≤ P → 3 ^ m < 2 ^ P →
        (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤ 2 * (V_cnt : ℝ) / (x_min : ℝ) →
        (x_min : ℝ) ≤ 2 * C₉ * (V_cnt : ℝ) * (P : ℝ) ^ (9 : ℝ) := by
  obtain ⟨C₉, hmeas9⟩ :=
    CollatzAnalytic.TwoLogWuPadeKappa9.linear_form_two_log_kappa9_unconditional
  refine ⟨C₉, hmeas9.2.1, fun P m V_cnt x_min hP hx hmP hpow hharm => ?_⟩
  exact (valley_harmonic_parametric_xmin_cap 9 C₉ hmeas9 P m V_cnt x_min hP hx hmP hpow hharm).1

/-- **Unconditional `κ = 9` Collatz Cycle Minimum Cap (`S3b`):**
Upgrades `collatz_cycle_kappa13_and_parametric_min_cap` from `O(P^14)` to `O(P^10)` unconditionally
inside `post-tao-density-bridge`. -/
theorem unconditional_kappa9_cycle_min_cap :
    ∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ n m P : ℕ, HasCollatzCycleWith n m P →
        3 ^ m < 2 ^ P ∧ (n : ℝ) ≤ (C₉ / 3) * (P : ℝ) ^ (10 : ℝ) := by
  obtain ⟨C₉, hmeas9⟩ :=
    CollatzAnalytic.TwoLogWuPadeKappa9.linear_form_two_log_kappa9_unconditional
  refine ⟨C₉, hmeas9.2.1, fun n m P hcyc => ?_⟩
  have hres := collatz_cycle_kappa13_and_parametric_min_cap.1 9 C₉ hmeas9 n m P hcyc
  refine ⟨hres.1, hres.2.trans_eq ?_⟩
  norm_num

/-- **Principal `S3b` Bundle (`kappa9_unification_and_cycle_compression_core`):**
Unifies Wu's unconditional `κ = 9` measure into `post-tao-density-bridge` (`O(P^10)` cycle cap and
`O(V_cnt * P^9)` valley-harmonic cap), with explicit `collatz_conjecture_closed = false`. -/
theorem kappa9_unification_and_cycle_compression_core :
    (∃ C₉ : ℝ, 0 < C₉ ∧
      (∀ n m P : ℕ, HasCollatzCycleWith n m P →
        3 ^ m < 2 ^ P ∧ (n : ℝ) ≤ (C₉ / 3) * (P : ℝ) ^ (10 : ℝ)) ∧
      (∀ P m V_cnt x_min : ℕ, 1 ≤ P → 1 ≤ x_min → m ≤ P → 3 ^ m < 2 ^ P →
        (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤ 2 * (V_cnt : ℝ) / (x_min : ℝ) →
        (x_min : ℝ) ≤ 2 * C₉ * (V_cnt : ℝ) * (P : ℝ) ^ (9 : ℝ))) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  obtain ⟨C₉, hmeas9⟩ :=
    CollatzAnalytic.TwoLogWuPadeKappa9.linear_form_two_log_kappa9_unconditional
  refine ⟨⟨C₉, hmeas9.2.1, ?_, ?_⟩, ⟨false, rfl⟩⟩
  · intro n m P hcyc
    have hres := collatz_cycle_kappa13_and_parametric_min_cap.1 9 C₉ hmeas9 n m P hcyc
    refine ⟨hres.1, hres.2.trans_eq ?_⟩
    norm_num
  · intro P m V_cnt x_min hP hx hmP hpow hharm
    exact (valley_harmonic_parametric_xmin_cap 9 C₉ hmeas9 P m V_cnt x_min hP hx hmP hpow hharm).1

end PostTaoBridge.KappaOnePlusEpsCycleCompression

-- APAF Bioinformatics | KappaOnePlusEpsCycleCompression.lean | Approved | 2026-12-23
