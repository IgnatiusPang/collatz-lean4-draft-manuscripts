/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ExactRValleyProductIdentityAndOneCircuitFinitenessCore
import CollatzAnalytic.ValleyCarryProductDualArcAndF2SteinerSeparationCore
import CollatzAnalytic.ArbitrarySpreadWeightLockAndBandSplitHarmonicBase

/-!
# Rising-Run Peak Identity & Unconditional `P / log P` Valley Multiplicity (`Track 53A-I` Part 1)

Formalises the peak-shifted rising-run valley equation and unconditional `P / log P` valley floor
across scale-matched primitive affine `3x + c` cycles (`∀ t, c < x t`):

1. **`rising_run_valley_peak_identity`:** Pairs `ExactRValleyProductIdentityAndOneCircuitFinitenessCore`
   with `ValleyCarryProductDualArcAndF2SteinerSeparationCore` to lock every valley `v ∈ cycleValleys hm a`
   to its rising-run peak `peakIdx v = ⟨(v.1 + (h v - 1)) % m, _⟩` satisfying
   `x (peakIdx v) + c = 2 * 3 ^ (h v - 1) * u v`.
2. **`f2_c5_rising_run_peak_witness`:** Certified `F2` witness `c = 5, x = ![19, 31, 49], a = ![1, 1, 3]`,
   where `x_peak + c = 54 = 2 * 3 ^ (3 - 1) * 3` and `m ≤ |V| * 4`.
3. **`scale_matched_cycle_length_le_valleys_mul_log3_peak`:** Forces
   `m ≤ |V| * (log₃ ((x_max + c) / 2) + 1)` across every primitive scale-matched `3x + c` cycle.
4. **`unconditional_poly_spread_valley_multiplicity_p_div_log_p`:** Couples `x_max ≤ C_sp P^D x_min`
   with unconditional Wu `κ = 9` (`x_min ≤ 2 C₉ P^10`) to prove `|V| ≥ c₀(D, C_sp) * P / log P`
   without any unproven `κ = 1 + ε` hypothesis.
-/

namespace CollatzAnalytic.RisingRunPeakAndUnconditionalPolyValleyMultiplicityBase

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ExactRValleyProductIdentityAndOneCircuitFinitenessCore
open CollatzAnalytic.ValleyCarryProductDualArcAndF2SteinerSeparationCore
open CollatzAnalytic.ArbitrarySpreadWeightLockAndBandSplitHarmonicBase

/-! ## 1. Rising-Run Peak Identity & Certified `F2` (`c = 5`) Witness -/

private lemma shift_sub_exists {m : ℕ} (hm : 1 ≤ m) (v₁ v₂ : Fin m) :
    ∃ s < m, (⟨(v₁.1 + s) % m, Nat.mod_lt _ hm⟩ : Fin m) = v₂ := by
  refine ⟨(v₂.1 + m - v₁.1) % m, Nat.mod_lt _ hm, Fin.ext ?_⟩
  have hv1 : v₁.1 < m := v₁.2
  have hv2 : v₂.1 < m := v₂.2
  change (v₁.1 + (v₂.1 + m - v₁.1) % m) % m = v₂.1
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    show v₁.1 + (v₂.1 + m - v₁.1) = v₂.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hv2]

private lemma eq_of_two_pow_mul_odd_eq {a b u₁ u₂ : ℕ}
    (h1 : u₁ % 2 = 1) (h2 : u₂ % 2 = 1) (heq : 2 ^ a * u₁ = 2 ^ b * u₂) :
    a = b ∧ u₁ = u₂ := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exfalso
    rw [show b = a + (b - a) by omega, pow_add, mul_assoc] at heq
    have hmul := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) a) heq
    rcases (dvd_pow_self 2 (by omega) : 2 ∣ 2 ^ (b - a)) with ⟨q, hq⟩
    rw [hq, mul_assoc] at hmul; omega
  · exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) a) heq⟩
  · exfalso
    rw [show a = b + (a - b) by omega, pow_add, mul_assoc] at heq
    have hmul := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) b) heq
    rcases (dvd_pow_self 2 (by omega) : 2 ∣ 2 ^ (a - b)) with ⟨q, hq⟩
    rw [hq, mul_assoc] at hmul; omega

/-- **Rising-Run Valley Peak Identity (`Track 53A-I`):**
Along every primitive scale-matched `3x + c` cycle (`∀ t, c < x t`), each valley `v ∈ cycleValleys hm a`
reaches its rising-run peak `peakIdx v = ⟨(v.1 + (h v - 1)) % m, _⟩` obeying
`x (peakIdx v) + c = 2 * 3 ^ (h v - 1) * u v`. -/
theorem rising_run_valley_peak_identity
    {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a)
    (hgt : ∀ t : Fin m, c < x t) :
    let hm := hp.2.2.2.1
    let V := cycleValleys hm a
    let P := ∑ t : Fin m, a t
    ∃ h d u : Fin m → ℕ, ∃ peakIdx nextV : Fin m → Fin m,
      Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
      (∑ v ∈ V, h v = m) ∧
      (∑ v ∈ V, (h v + d v) = P) ∧
      (∀ v ∈ V,
        1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
        peakIdx v = ⟨(v.1 + (h v - 1)) % m, Nat.mod_lt _ hm⟩ ∧
        x v + c = 2 ^ h v * u v ∧
        x (peakIdx v) + c = 2 * 3 ^ (h v - 1) * u v ∧
        2 ^ d v * x (nextV v) + c = 3 ^ h v * u v) := by
  intro hm V P
  rcases primitive_r_valley_exact_product_identity_and_two_pow_m_floor x a hp hgt with
    ⟨h, d, u, nextV, hbij, hsum_h, hsum_hd, hv_spec, _, _, _, _⟩
  let peakIdx : Fin m → Fin m := fun v => ⟨(v.1 + (h v - 1)) % m, Nat.mod_lt _ hm⟩
  refine ⟨h, d, u, peakIdx, nextV, hbij, hsum_h, hsum_hd, fun v hv => ?_⟩
  have hs := hv_spec v hv
  have hv_mem := Finset.mem_filter.mp hv
  let prevV : Fin m := ⟨(v.1 + m - 1) % m, Nat.mod_lt _ hm⟩
  have ha_prev : 2 ≤ a prevV := hv_mem.2
  have hex_k : ∃ k : ℕ, 2 ≤ a ⟨(v.1 + k) % m, Nat.mod_lt _ hm⟩ := by
    rcases shift_sub_exists hm v prevV with ⟨s, _, hs_eq⟩
    exact ⟨s, by rw [hs_eq]; exact ha_prev⟩
  classical
  let k₀ : ℕ := Nat.find hex_k
  have hk_peak : 2 ≤ a ⟨(v.1 + k₀) % m, Nat.mod_lt _ hm⟩ := Nat.find_spec hex_k
  have hk_ones : ∀ j < k₀, a ⟨(v.1 + j) % m, Nat.mod_lt _ hm⟩ = 1 := fun j hj => by
    have hlt2 := Nat.find_min hex_k hj
    have hj1 := (hp.2.2.2.2.2.1 ⟨(v.1 + j) % m, Nat.mod_lt _ hm⟩).1
    omega
  have hr := rising_run_valley_two_pow_succ_divisibility hm x a hp.1 hp.2.1
    (fun t => (hp.2.2.2.2.2.1 t).2.1)
    hp.2.2.2.2.2.2
    v k₀ hk_ones hk_peak
  have heq_hu := eq_of_two_pow_mul_odd_eq hs.2.2.2.1 hr.2.2.2.1 (hs.2.2.2.2.1.symm.trans hr.2.2.2.2.2.1)
  have hk_eq : k₀ = h v - 1 := by omega
  have hu_eq : (x v + c) / 2 ^ (k₀ + 1) = u v := heq_hu.2.symm
  have hpeak_val : x (peakIdx v) + c = 2 * 3 ^ (h v - 1) * u v := by
    have hpk_raw : x ⟨(v.1 + k₀) % m, Nat.mod_lt _ hm⟩ + c = 2 * 3 ^ k₀ * ((x v + c) / 2 ^ (k₀ + 1)) :=
      hr.2.2.2.2.2.2.1
    change x ⟨(v.1 + (h v - 1)) % m, Nat.mod_lt _ hm⟩ + c = 2 * 3 ^ (h v - 1) * u v
    rw [← hk_eq, ← hu_eq]
    exact hpk_raw
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, rfl, hs.2.2.2.2.1, hpeak_val, hs.2.2.2.2.2.1⟩

/-- **Certified `F2` (`c = 5`) Rising-Run Peak Identity Witness (`Track 53A-I`):**
On `[19, 31, 49]` (`a = [1, 1, 3]`, `m = 3`), `V = {0}`, `h 0 = 3`, `u 0 = 3`, `peakIdx 0 = 2`,
and `x 2 + 5 = 54 = 2 * 3 ^ (3 - 1) * 3` with `m ≤ V.card * 4`. -/
theorem f2_c5_rising_run_peak_witness :
    let x : Fin 3 → ℕ := ![19, 31, 49]
    let a : Fin 3 → ℕ := ![1, 1, 3]
    let V := cycleValleys (by decide : 1 ≤ 3) a
    IsPrimitiveAffineSyracuseCycle 5 3 x a ∧
    (∀ t : Fin 3, 5 < x t) ∧
    V = {⟨0, by decide⟩} ∧
    x ⟨(0 + (3 - 1)) % 3, by decide⟩ + 5 = 2 * 3 ^ (3 - 1) * 3 ∧
    3 ≤ V.card * 4 := by
  dsimp only
  refine ⟨⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩, ?_, ?_, by decide, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro t; fin_cases t <;> decide
  · intro t; fin_cases t <;> decide
  · intro t; fin_cases t <;> decide
  · ext t; fin_cases t <;> decide
  · decide

/-! ## 2. Valley Multiplicity Bound & Unconditional Polynomial-Spread `P / log P` Floor -/

/-- **Cycle Length vs Rising-Run Peak Log Ceiling (`Track 53A-I`):**
For every primitive scale-matched `3x + c` cycle bounded above by `x_max`,
`(m : ℝ) ≤ |V| * (log (((x_max : ℝ) + c) / 2) / log 3 + 1)`. -/
theorem scale_matched_cycle_length_le_valleys_mul_log3_peak
    {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a)
    (hgt : ∀ t : Fin m, c < x t) {x_max : ℕ} (hmax : ∀ t : Fin m, x t ≤ x_max) :
    let hm := hp.2.2.2.1
    let V := cycleValleys hm a
    (m : ℝ) ≤ (V.card : ℝ) * (Real.log (((x_max : ℝ) + (c : ℝ)) / 2) / Real.log 3 + 1) := by
  intro hm V
  obtain ⟨h, _, u, peakIdx, _, _, hsum_h, _, hv_spec⟩ := rising_run_valley_peak_identity x a hp hgt
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hterm : ∀ v ∈ V, (h v : ℝ) ≤ Real.log (((x_max : ℝ) + (c : ℝ)) / 2) / Real.log 3 + 1 := by
    intro v hv
    have hs := hv_spec v hv
    have h3_le : (3 : ℝ) ^ (h v - 1) ≤ ((x_max : ℝ) + (c : ℝ)) / 2 := by
      have hu1 : 1 ≤ u v := hs.2.2.1
      have hpeak_le : 2 * 3 ^ (h v - 1) ≤ x_max + c := by
        calc 2 * 3 ^ (h v - 1) ≤ 2 * 3 ^ (h v - 1) * u v := Nat.le_mul_of_pos_right _ (by omega)
          _ = x (peakIdx v) + c := hs.2.2.2.2.2.2.1.symm
          _ ≤ x_max + c := Nat.add_le_add_right (hmax (peakIdx v)) c
      have hcast : (2 : ℝ) * (3 : ℝ) ^ (h v - 1) ≤ (x_max : ℝ) + (c : ℝ) := by exact_mod_cast hpeak_le
      linarith
    have hl := Real.log_le_log (by positivity) h3_le
    rw [Real.log_pow] at hl
    have hdiv : ((h v - 1 : ℕ) : ℝ) ≤ Real.log (((x_max : ℝ) + (c : ℝ)) / 2) / Real.log 3 :=
      (le_div_iff₀ hlog3_pos).mpr hl
    have hhv1 : 1 ≤ h v := hs.1
    have hsub_cast : ((h v - 1 : ℕ) : ℝ) = (h v : ℝ) - 1 := by rw [Nat.cast_sub hhv1]; norm_num
    linarith
  calc (m : ℝ) = ((∑ v ∈ V, h v : ℕ) : ℝ) := by rw [hsum_h]
    _ = ∑ v ∈ V, (h v : ℝ) := by rw [Nat.cast_sum]
    _ ≤ ∑ _v ∈ V, (Real.log (((x_max : ℝ) + (c : ℝ)) / 2) / Real.log 3 + 1) :=
        Finset.sum_le_sum hterm
    _ = (V.card : ℝ) * (Real.log (((x_max : ℝ) + (c : ℝ)) / 2) / Real.log 3 + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]

private lemma primitive_c1_cycle_p_ge_three
    {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a)
    (hgt : ∀ t : Fin m, 1 < x t) : 3 ≤ ∑ t : Fin m, a t := by
  have hm1 : 1 ≤ m := hp.2.2.2.1
  have hxa : ∀ t : Fin m, 1 ≤ x t ∧ 1 ≤ a t := fun t => ⟨by have := hgt t; omega, (hp.2.2.2.2.2.1 t).1⟩
  have hm_lt_P := ((affine_syracuse_trapping_basin_and_product_drift_dichotomy.2 hm1 x a le_rfl hxa
    (fun t => hp.2.2.2.2.2.2 t)).2.1 hgt).2.2.1
  by_contra hlt3
  have hm_eq : m = 1 := by omega
  subst hm_eq
  have hst := hp.2.2.2.2.2.2 ⟨0, by decide⟩
  have hnext : (⟨(0 + 1) % 1, Nat.mod_lt _ (by decide)⟩ : Fin 1) = ⟨0, by decide⟩ := by ext; decide
  rw [hnext] at hst
  have ha2 : 2 ≤ a (0 : Fin 1) := by
    have : 1 < ∑ t : Fin 1, a t := hm_lt_P
    rw [Fin.sum_univ_one] at this
    exact this
  have h4_le : 4 * x (0 : Fin 1) ≤ 2 ^ a (0 : Fin 1) * x (0 : Fin 1) :=
    Nat.mul_le_mul_right _ (le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) ha2))
  have hx1 := hgt (0 : Fin 1)
  have hst0 := hst
  change 2 ^ a (0 : Fin 1) * x (0 : Fin 1) = 3 * x (0 : Fin 1) + 1 at hst0
  omega

/-- **Unconditional Polynomial-Spread `P / log P` Valley Multiplicity (`Track 53A-I`):**
For every degree `D : ℕ` and constant `C_sp ≥ 1`, there exists `c₀ > 0` (requiring zero `κ = 1 + ε`
hypothesis) such that every primitive scale-matched `c = 1` cycle (`∀ t, 1 < x t`) of polynomial
spread `x_max ≤ C_sp * P^D * x v_min` has at least `c₀ * (P / log P)` valleys. -/
theorem unconditional_poly_spread_valley_multiplicity_p_div_log_p
    (D : ℕ) (C_sp : ℝ) (hCsp : 1 ≤ C_sp) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a),
        (∀ t : Fin m, 1 < x t) →
        let hm := hp.2.2.2.1
        let V := cycleValleys hm a
        let P := ∑ t : Fin m, a t
        ∀ v_min : Fin m, (∀ t : Fin m, x v_min ≤ x t) →
        ∀ x_max : ℕ, (∀ t : Fin m, x t ≤ x_max) →
          (x_max : ℝ) ≤ C_sp * (P : ℝ) ^ D * (x v_min : ℝ) →
          c₀ * ((P : ℝ) / Real.log (P : ℝ)) ≤ (V.card : ℝ) := by
  obtain ⟨C₉, _, hC9_pos, hC9_bound⟩ := linear_form_two_log_kappa9_unconditional
  have hC9_meas : HasTwoLogMeasure 9 C₉ := ⟨by norm_num, hC9_pos, hC9_bound⟩
  let M_const : ℝ := 2 * C_sp * C₉ + 1
  have hM_gt1 : 1 < M_const := by dsimp [M_const]; nlinarith
  have hM_pos : 0 < M_const := by linarith
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let K_den : ℝ := 2 * (Real.log M_const / Real.log 3 + 1 + ((D + 10 : ℕ) : ℝ))
  have hK_pos : 0 < K_den := by
    have h1 : 0 < Real.log M_const := Real.log_pos hM_gt1
    dsimp [K_den]; positivity
  let c₀ : ℝ := 1 / K_den
  refine ⟨c₀, by positivity, fun {m} x a hp hgt => ?_⟩
  dsimp only
  intro v_min hmin_all x_max hmax_all hsp
  let hm := hp.2.2.2.1
  let V := cycleValleys hm a
  let P := ∑ t : Fin m, a t
  have hP3 : 3 ≤ P := primitive_c1_cycle_p_ge_three x a hp hgt
  have hP1 : 1 ≤ P := by omega
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  have hlogP_gt1 : 1 < Real.log (P : ℝ) := by
    have hlog3_gt1 : 1 < Real.log 3 := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hl := Real.log_lt_log (Real.exp_pos 1) he
      rwa [Real.log_exp] at hl
    exact lt_of_lt_of_le hlog3_gt1 (Real.log_le_log (by norm_num) (by exact_mod_cast hP3))
  have hlogP_pos : 0 < Real.log (P : ℝ) := by linarith
  have hvinV : v_min ∈ V := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    set prev : Fin m := ⟨(v_min.1 + m - 1) % m, Nat.mod_lt _ hm⟩
    have hstep := hp.2.2.2.2.2.2 prev
    have hnext : (⟨(prev.1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = v_min := by
      ext; dsimp [prev]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : v_min.1 + m - 1 + 1 = v_min.1 + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt v_min.isLt]
    rw [hnext] at hstep
    have hge := hmin_all prev
    by_contra hlt2
    have ha1 : a prev = 1 := by have := (hp.2.2.2.2.2.1 prev).1; omega
    rw [ha1, pow_one] at hstep; omega
  have hband := band_split_valley_harmonic_xmin_bound x a hp hgt hC9_meas P hP1
    v_min hvinV (fun v _ => hmin_all v)
  have hV_le_P : V.card ≤ P := by
    obtain ⟨h, _, _, _, _, hsum_h, hsum_hd, hv_spec, _, _, _, _⟩ :=
      primitive_r_valley_exact_product_identity_and_two_pow_m_floor x a hp hgt
    have hm_le_P : m ≤ P := by
      calc m = ∑ _t : Fin m, 1 := by simp
        _ ≤ ∑ t : Fin m, a t := Finset.sum_le_sum fun t _ => (hp.2.2.2.2.2.1 t).1
    calc V.card = ∑ _v ∈ V, 1 := by simp
      _ ≤ ∑ v ∈ V, h v := Finset.sum_le_sum fun v hv => (hv_spec v hv).1
      _ = m := hsum_h
      _ ≤ P := hm_le_P
  have hxmin_ub : (x v_min : ℝ) ≤ 2 * C₉ * (P : ℝ) ^ 10 := by
    have hPdiv : (P : ℝ) / (P : ℝ) = 1 := div_self hP_pos.ne'
    have hV_r : ((V.filter (fun v => x v ≤ P * x v_min)).card : ℝ) ≤ (P : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans hV_le_P
    rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hband
    calc (x v_min : ℝ)
        ≤ (1 : ℕ) * C₉ * (((V.filter (fun v => x v ≤ P * x v_min)).card : ℝ) + (P : ℝ) / (P : ℝ)) * (P : ℝ) ^ 9 := hband
      _ ≤ C₉ * ((P : ℝ) + 1) * (P : ℝ) ^ 9 := by
          rw [Nat.cast_one, one_mul, hPdiv]
          have hmul1 : ((V.filter (fun v => x v ≤ P * x v_min)).card : ℝ) + 1 ≤ (P : ℝ) + 1 := by linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul1 hC9_pos.le)
            (by positivity : 0 ≤ (P : ℝ) ^ (9 : ℕ))
      _ ≤ C₉ * (2 * (P : ℝ)) * (P : ℝ) ^ 9 := by
          have hP_ge1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP1
          have hmul2 : (P : ℝ) + 1 ≤ 2 * (P : ℝ) := by linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul2 hC9_pos.le)
            (by positivity : 0 ≤ (P : ℝ) ^ (9 : ℕ))
      _ = 2 * C₉ * (P : ℝ) ^ 10 := by rw [pow_succ']; ring
  have hxmax1_ub : (x_max : ℝ) + 1 ≤ M_const * (P : ℝ) ^ (D + 10) := by
    have hPD10_ge1 : (1 : ℝ) ≤ (P : ℝ) ^ (D + 10) := by exact_mod_cast Nat.one_le_pow (D + 10) P hP1
    calc (x_max : ℝ) + 1
        ≤ C_sp * (P : ℝ) ^ D * (2 * C₉ * (P : ℝ) ^ 10) + 1 :=
            add_le_add (hsp.trans (mul_le_mul_of_nonneg_left hxmin_ub (by positivity))) le_rfl
      _ = 2 * C_sp * C₉ * (P : ℝ) ^ (D + 10) + 1 := by rw [pow_add]; ring
      _ ≤ 2 * C_sp * C₉ * (P : ℝ) ^ (D + 10) + (P : ℝ) ^ (D + 10) := by linarith
      _ = M_const * (P : ℝ) ^ (D + 10) := by dsimp [M_const]; ring
  have hlog_peak_le :
      Real.log (((x_max : ℝ) + ((1 : ℕ) : ℝ)) / 2) / Real.log 3 + 1 ≤
        (K_den / 2) * Real.log (P : ℝ) := by
    have harg_le : ((x_max : ℝ) + ((1 : ℕ) : ℝ)) / 2 ≤ M_const * (P : ℝ) ^ (D + 10) := by
      have hnn : 0 ≤ (x_max : ℝ) := Nat.cast_nonneg x_max
      have hhalf : ((x_max : ℝ) + ((1 : ℕ) : ℝ)) / 2 ≤ (x_max : ℝ) + 1 := by
        rw [Nat.cast_one]; linarith
      exact hhalf.trans hxmax1_ub
    have hl := Real.log_le_log (by positivity) harg_le
    rw [Real.log_mul hM_pos.ne' (pow_ne_zero (D + 10) hP_pos.ne'), Real.log_pow] at hl
    have hdiv := div_le_div_of_nonneg_right hl hlog3_pos.le
    have hlogM_le : (Real.log M_const / Real.log 3 + 1) ≤ (Real.log M_const / Real.log 3 + 1) * Real.log (P : ℝ) :=
      le_mul_of_one_le_right (by have := Real.log_pos hM_gt1; positivity) hlogP_gt1.le
    have hD_le : ((D + 10 : ℕ) : ℝ) ≤ ((D + 10 : ℕ) : ℝ) * Real.log (P : ℝ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hlogP_gt1.le
    have hl3_ge1 : (1 : ℝ) ≤ Real.log 3 := by
      have he : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      simpa using Real.log_le_log (Real.exp_pos 1) he
    have h_part : (((D + 10 : ℕ) : ℝ) * Real.log (P : ℝ)) / Real.log 3 ≤
        ((D + 10 : ℕ) : ℝ) * Real.log (P : ℝ) :=
      div_le_self (by positivity) hl3_ge1
    calc Real.log (((x_max : ℝ) + ((1 : ℕ) : ℝ)) / 2) / Real.log 3 + 1
        ≤ (Real.log M_const + ((D + 10 : ℕ) : ℝ) * Real.log (P : ℝ)) / Real.log 3 + 1 := by linarith
      _ = (Real.log M_const / Real.log 3 + 1) + (((D + 10 : ℕ) : ℝ) * Real.log (P : ℝ)) / Real.log 3 := by ring
      _ ≤ (Real.log M_const / Real.log 3 + 1) * Real.log (P : ℝ) + ((D + 10 : ℕ) : ℝ) * Real.log (P : ℝ) := by
          linarith
      _ = (K_den / 2) * Real.log (P : ℝ) := by dsimp [K_den]; ring
  have hm_le_V := scale_matched_cycle_length_le_valleys_mul_log3_peak x a hp hgt hmax_all
  have hxa : ∀ t : Fin m, 1 ≤ x t ∧ 1 ≤ a t := fun t => ⟨by have := hgt t; omega, (hp.2.2.2.2.2.1 t).1⟩
  have hP_lt_2m : (P : ℝ) ≤ 2 * (m : ℝ) := by
    have h2m := ((affine_syracuse_trapping_basin_and_product_drift_dichotomy.2 hm x a le_rfl hxa
      (fun t => hp.2.2.2.2.2.2 t)).2.1 hgt).2.2.2.1
    exact_mod_cast h2m.le
  have hP_mul : (P : ℝ) ≤ (V.card : ℝ) * (K_den * Real.log (P : ℝ)) := calc
    (P : ℝ) ≤ 2 * (m : ℝ) := hP_lt_2m
    _ ≤ 2 * ((V.card : ℝ) * (Real.log (((x_max : ℝ) + (1 : ℕ)) / 2) / Real.log 3 + 1)) := by linarith [hm_le_V]
    _ ≤ 2 * ((V.card : ℝ) * ((K_den / 2) * Real.log (P : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_peak_le (Nat.cast_nonneg _)) (by norm_num)
    _ = (V.card : ℝ) * (K_den * Real.log (P : ℝ)) := by ring
  have hc0_eq : c₀ * ((P : ℝ) / Real.log (P : ℝ)) = (P : ℝ) / (K_den * Real.log (P : ℝ)) := by
    dsimp [c₀]; field_simp [hK_pos.ne', hlogP_pos.ne']
  rw [hc0_eq]
  exact (div_le_iff₀ (mul_pos hK_pos hlogP_pos)).mpr hP_mul

end CollatzAnalytic.RisingRunPeakAndUnconditionalPolyValleyMultiplicityBase

-- APAF Bioinformatics | RisingRunPeakAndUnconditionalPolyValleyMultiplicityBase.lean | Approved | 2026-12-14
