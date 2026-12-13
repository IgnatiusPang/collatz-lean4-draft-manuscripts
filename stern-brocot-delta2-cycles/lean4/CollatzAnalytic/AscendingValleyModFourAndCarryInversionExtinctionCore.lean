/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ExactDualRValleyIdentityAndMersenneExtinctionCore
import CollatzAnalytic.TwoSidedValleyHarmonicSandwichAndSuperCeilingExtinctionCore

/-!
# Scale-Matched Ascending Valley `mod 4` Lock & Wu–Baker Carry-Inversion Extinction (`Track 48C`)

Advances Track 41C and Track 47C along scale-matched primitive affine `3x + c` cycles
(`∀ t, c < x t`):

1. **`scale_matched_odd_core_eliminated_valley_law_and_single_step_drop`:**
   Eliminates the odd core `u_v` to give `3^(h_v) (x_v + c) = 2^(h_v + d_v) x_(nextV v) + c · 2^(h_v)`
   and proves that every `h_v = 1` valley strictly drops (`x_(nextV v) < x_v`). Hence any
   ascending valley (`x_v ≤ x_(nextV v)`) forces `2 ≤ h_v` and `4 ∣ x_v + c`.
2. **`c1_ascending_valley_mod_four_and_valuation_cap`:**
   Specialised to `c = 1`, proves every ascending valley satisfies `x_v % 4 = 3`,
   `2^(h_v + d_v - 1) < 3^(h_v)`, and `d_v ≤ h_v` (including the global cycle minimum `v_min`).
3. **`c1_ascending_valley_carry_inversion_extinction`:**
   Combines `x_v + 1 = 2^(h_v) u_v` with Wu's unconditional `κ = 9` linear form in `log 2` and
   `log 3` to produce an absolute `(m, P)`-independent threshold `X_inv : ℕ` above which no
   ascending `c = 1` valley can suffer a carry inversion `3^(h_v) ≤ 2^(h_v + d_v)`.
-/

namespace CollatzAnalytic.AscendingValleyModFourAndCarryInversionExtinctionCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ExactRValleyProductIdentityAndOneCircuitFinitenessCore
open CollatzAnalytic.UniversalRCircuitCascadeAndLogValleyGrowthCore
open CollatzAnalytic.ExactDualRValleyIdentityAndMersenneExtinctionCore
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.TwoSidedValleyHarmonicSandwichAndSuperCeilingExtinctionCore

/-! ## 1. Odd-Core-Eliminated Valley Law & Strict Drop at `h v = 1` -/

/-- **Scale-Matched Odd-Core-Eliminated Valley Law & Single-Step Drop (`Track 48C`):**
On every scale-matched primitive affine `3x + c` cycle (`∀ t, c < x t`), eliminating `u v`
yields `3^(h v) * (x v + c) = 2^(h v + d v) * x (nextV v) + c * 2^(h v)`, forces strict
valley drop `x (nextV v) < x v` whenever `h v = 1`, and locks every ascending valley
(`x v ≤ x (nextV v)`) into `2 ≤ h v` and `4 ∣ x v + c`. -/
theorem scale_matched_odd_core_eliminated_valley_law_and_single_step_drop {c m : ℕ}
    (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t) :
    let hm := hp.2.2.2.1
    let V := cycleValleys hm a
    ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
      Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
      V.Nonempty ∧
      (∑ v ∈ V, h v = m) ∧
      (∑ v ∈ V, (h v + d v) = ∑ t : Fin m, a t) ∧
      (∀ v ∈ V,
        1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
        x v + c = 2 ^ h v * u v ∧
        3 ^ h v * (x v + c) = 2 ^ (h v + d v) * x (nextV v) + c * 2 ^ h v ∧
        (h v = 1 → x (nextV v) < x v) ∧
        (x v ≤ x (nextV v) → 2 ≤ h v ∧ 4 ∣ x v + c)) := by
  intro hm V
  rcases exact_valley_two_adic_factorisation_and_peak_coupling x a hp hgt with
    ⟨h, d, u, nextV, hbij, hne, hsum_h, hsum_hd, hv_all, _, _, _⟩
  refine ⟨h, d, u, nextV, hbij, hne, hsum_h, hsum_hd, fun v hv => ?_⟩
  rcases hv_all v hv with ⟨hh1, hd1, hu1, hu_odd, _, hx_eq, _, hlin⟩
  have hlaw : 3 ^ h v * (x v + c) = 2 ^ (h v + d v) * x (nextV v) + c * 2 ^ h v := hlin.symm
  have hdrop : h v = 1 → x (nextV v) < x v := fun hh_eq => by
    have hlaw1 := hlaw
    rw [hh_eq, pow_one, pow_one] at hlaw1
    have h2pow : 4 ≤ 2 ^ (1 + d v) := by
      exact_mod_cast le_trans (by decide : 4 ≤ 2 ^ (1 + 1))
        (Nat.pow_le_pow_right (by decide) (by omega : 1 + 1 ≤ 1 + d v))
    have hmul : 4 * x (nextV v) ≤ 2 ^ (1 + d v) * x (nextV v) := Nat.mul_le_mul_right _ h2pow
    have hcx := hgt v
    omega
  have hasc : x v ≤ x (nextV v) → 2 ≤ h v ∧ 4 ∣ x v + c := fun hle => by
    have hh2 : 2 ≤ h v := by
      by_contra hlt
      have hh_eq : h v = 1 := by omega
      exact absurd (hdrop hh_eq) (not_lt.mpr hle)
    have h4d : 4 ∣ x v + c := ⟨2 ^ (h v - 2) * u v, by
      have hex : 2 + (h v - 2) = h v := by omega
      calc x v + c = 2 ^ h v * u v := hx_eq
        _ = 2 ^ (2 + (h v - 2)) * u v := by rw [hex]
        _ = 4 * (2 ^ (h v - 2) * u v) := by rw [pow_add]; ring⟩
    exact ⟨hh2, h4d⟩
  exact ⟨hh1, hd1, hu1, hu_odd, hx_eq, hlaw, hdrop, hasc⟩

/-! ## 2. Ascending `c = 1` Valley `mod 4 = 3` Lock & `d v ≤ h v` Cap -/

/-- **Ascending `c = 1` Valley `mod 4 = 3` & Valuation Cap (`Track 48C`):**
On every primitive `c = 1` cycle (`∀ t, 1 < x t`), every ascending valley (`x v ≤ x (nextV v)`)
satisfies `2 ≤ h v`, `x v % 4 = 3`, `2^(h v + d v - 1) < 3^(h v)`, and `d v ≤ h v`, with an
explicit witness at the global cycle minimum `v_min`. -/
theorem c1_ascending_valley_mod_four_and_valuation_cap {m : ℕ}
    (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a) (hgt : ∀ t : Fin m, 1 < x t) :
    let hm := hp.2.2.2.1
    let V := cycleValleys hm a
    ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
      Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
      V.Nonempty ∧
      (∀ v ∈ V,
        1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
        x v + 1 = 2 ^ h v * u v ∧
        3 ^ h v * (x v + 1) = 2 ^ (h v + d v) * x (nextV v) + 2 ^ h v) ∧
      (∀ v ∈ V, x v ≤ x (nextV v) →
        2 ≤ h v ∧ x v % 4 = 3 ∧ 2 ^ (h v + d v - 1) < 3 ^ h v ∧ d v ≤ h v) ∧
      (∃ v_min ∈ V, (∀ t : Fin m, x v_min ≤ x t) ∧
        2 ≤ h v_min ∧ x v_min % 4 = 3 ∧ 2 ^ (h v_min + d v_min - 1) < 3 ^ h v_min ∧
        d v_min ≤ h v_min) := by
  intro hm V
  rcases scale_matched_odd_core_eliminated_valley_law_and_single_step_drop x a hp hgt with
    ⟨h, d, u, nextV, hbij, hne, _, _, hv_all⟩
  have hasc_c1 : ∀ v ∈ V, x v ≤ x (nextV v) →
      2 ≤ h v ∧ x v % 4 = 3 ∧ 2 ^ (h v + d v - 1) < 3 ^ h v ∧ d v ≤ h v := fun v hv hle => by
    rcases hv_all v hv with ⟨hh1, hd1, hu1, _, hx_eq, hlaw, _, hasc⟩
    rcases hasc hle with ⟨hh2, ⟨k, hk⟩⟩
    have hmod4 : x v % 4 = 3 := by omega
    have h1_lt : x v + 1 < 2 * x (nextV v) := by
      have hx1 := hgt v
      omega
    have hpow_split : 2 ^ (h v + d v) = 2 ^ (h v + d v - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [one_mul] at hlaw
    have hmul_lt : 2 ^ (h v + d v - 1) * (x v + 1) < 3 ^ h v * (x v + 1) := calc
      2 ^ (h v + d v - 1) * (x v + 1)
          < 2 ^ (h v + d v - 1) * (2 * x (nextV v)) := Nat.mul_lt_mul_of_pos_left h1_lt (by positivity)
      _ = 2 ^ (h v + d v) * x (nextV v) := by rw [hpow_split]; ring
      _ < 2 ^ (h v + d v) * x (nextV v) + 2 ^ h v := Nat.lt_add_of_pos_right (by positivity)
      _ = 3 ^ h v * (x v + 1) := hlaw.symm
    have hcap_pow : 2 ^ (h v + d v - 1) < 3 ^ h v :=
      Nat.lt_of_mul_lt_mul_right hmul_lt
    have h3_4 : 3 ^ h v < 2 ^ (2 * h v) := by
      have h4_eq : (2 : ℕ) ^ (2 * h v) = 4 ^ h v := by rw [pow_mul]; norm_num
      rw [h4_eq]
      exact Nat.pow_lt_pow_left (by decide : 3 < 4) (by omega : h v ≠ 0)
    have h2lt : 2 ^ (h v + d v - 1) < 2 ^ (2 * h v) := hcap_pow.trans h3_4
    have hexp_lt : h v + d v - 1 < 2 * h v := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2lt
    have hd_le : d v ≤ h v := by omega
    exact ⟨hh2, hmod4, hcap_pow, hd_le⟩
  rcases Finset.exists_min_image Finset.univ x ⟨⟨0, hm⟩, Finset.mem_univ _⟩ with ⟨v_min, _, hvmin⟩
  have hvmin_mem : v_min ∈ V :=
    min_elem_mem_cycleValleys x a hp hgt v_min (fun t => hvmin t (Finset.mem_univ _))
  have hvmin_asc := hasc_c1 v_min hvmin_mem (hvmin (nextV v_min) (Finset.mem_univ _))
  refine ⟨h, d, u, nextV, hbij, hne, fun v hv => ?_, hasc_c1,
    ⟨v_min, hvmin_mem, fun t => hvmin t (Finset.mem_univ _), hvmin_asc⟩⟩
  rcases hv_all v hv with ⟨hh1, hd1, hu1, hu_odd, hx_eq, hlaw, _, _⟩
  rw [one_mul] at hlaw
  exact ⟨hh1, hd1, hu1, hu_odd, hx_eq, hlaw⟩

/-! ## 3. Universal `(m, P)`-Independent Carry-Inversion Extinction via Wu (`κ = 9`) -/

private lemma avci_two_pow_beats_ninth_power (A : ℝ) (hA : 0 < A) :
    ∃ H_max : ℕ, 1 ≤ H_max ∧ ∀ H : ℕ, H_max ≤ H → A * (H : ℝ) ^ 9 + 1 < (2 : ℝ) ^ H := by
  let k₀ : ℕ := Nat.ceil ((10 : ℝ) ^ 9 * (A + 2)) + 1
  have hk0_pos : 1 ≤ k₀ := by dsimp [k₀]; omega
  refine ⟨10 * k₀, by omega, fun H hH => ?_⟩
  let k : ℕ := H / 10
  have hk_ge : k₀ ≤ k := by dsimp [k]; omega
  have hk1 : 1 ≤ k := le_trans hk0_pos hk_ge
  have hk_pow : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  have hH_lt : H < 10 * 2 ^ k := calc
    H < 10 * (k + 1) := by dsimp [k]; omega
    _ ≤ 10 * 2 ^ k := Nat.mul_le_mul_left 10 hk_pow
  have hHr_pow9 : (H : ℝ) ^ 9 ≤ (10 : ℝ) ^ 9 * (2 : ℝ) ^ (9 * k) := by
    have hH_le_R : (H : ℝ) ≤ 10 * (2 : ℝ) ^ k := by exact_mod_cast hH_lt.le
    calc (H : ℝ) ^ 9 ≤ (10 * (2 : ℝ) ^ k) ^ 9 := pow_le_pow_left₀ (Nat.cast_nonneg H) hH_le_R 9
      _ = (10 : ℝ) ^ 9 * ((2 : ℝ) ^ k) ^ 9 := by ring
      _ = (10 : ℝ) ^ 9 * (2 : ℝ) ^ (9 * k) := by rw [← pow_mul, mul_comm k 9]
  have h2k_gt : (10 : ℝ) ^ 9 * A + 1 < (2 : ℝ) ^ k := by
    have hk_ceil : (10 : ℝ) ^ 9 * (A + 2) ≤ (k₀ : ℝ) := by
      have hc := Nat.le_ceil ((10 : ℝ) ^ 9 * (A + 2))
      dsimp [k₀]; push_cast; linarith only [hc]
    have hk_real : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
    have hk_lt2 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self : k < 2 ^ k)
    have h1_lt : (1 : ℝ) < (10 : ℝ) ^ 9 * 2 := by norm_num
    linarith only [hk_ceil, hk_real, hk_lt2, h1_lt]
  have h2_9k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (9 * k) := by exact_mod_cast Nat.one_le_pow (9 * k) 2 (by decide)
  have h2_H_ge : (2 : ℝ) ^ (10 * k) ≤ (2 : ℝ) ^ H := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by dsimp [k]; omega : 10 * k ≤ H)
  calc A * (H : ℝ) ^ 9 + 1
      ≤ A * ((10 : ℝ) ^ 9 * (2 : ℝ) ^ (9 * k)) + 1 := by linarith [mul_le_mul_of_nonneg_left hHr_pow9 hA.le]
    _ ≤ ((10 : ℝ) ^ 9 * A + 1) * (2 : ℝ) ^ (9 * k) := by nlinarith only [h2_9k_ge1]
    _ < (2 : ℝ) ^ k * (2 : ℝ) ^ (9 * k) := mul_lt_mul_of_pos_right h2k_gt (by positivity)
    _ = (2 : ℝ) ^ (10 * k) := by rw [← pow_add, show k + 9 * k = 10 * k by omega]
    _ ≤ (2 : ℝ) ^ H := h2_H_ge

/-- **Universal Carry-Inversion Extinction on Ascending `c = 1` Valleys (`Track 48C`):**
Unconditionally proves an absolute `(m, P, V.card)`-independent threshold `X_inv ≥ 1` such
that on EVERY primitive `c = 1` cycle (`∀ t, 1 < x t`), no ascending valley (`x v ≤ x (nextV v)`)
with `X_inv ≤ x v` can exhibit a carry inversion (`2^(h v + d v) < 3^(h v)`). -/
theorem c1_ascending_valley_carry_inversion_extinction :
    ∃ X_inv : ℕ, 1 ≤ X_inv ∧
      ∀ {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a),
        (∀ t : Fin m, 1 < x t) →
        let hm := hp.2.2.2.1
        let V := cycleValleys hm a
        ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
          Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
          V.Nonempty ∧
          (∀ v ∈ V,
            1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
            x v + 1 = 2 ^ h v * u v ∧
            3 ^ h v * (x v + 1) = 2 ^ (h v + d v) * x (nextV v) + 2 ^ h v) ∧
          (∀ v ∈ V, x v ≤ x (nextV v) →
            2 ≤ h v ∧ x v % 4 = 3 ∧ 2 ^ (h v + d v - 1) < 3 ^ h v ∧ d v ≤ h v) ∧
          (∀ v ∈ V, x v ≤ x (nextV v) → X_inv ≤ x v → 2 ^ (h v + d v) < 3 ^ h v) := by
  obtain ⟨C₉, _, hC9_pos, hC9_meas⟩ := linear_form_two_log_kappa9_unconditional
  obtain ⟨H_max, _, hbeat⟩ := avci_two_pow_beats_ninth_power (512 * C₉) (by positivity)
  let X_inv : ℕ := Nat.ceil (512 * C₉ * (H_max : ℝ) ^ 9) + 1
  refine ⟨X_inv, by dsimp [X_inv]; omega, fun {m} x a hp hgt => ?_⟩
  intro hm V
  rcases c1_ascending_valley_mod_four_and_valuation_cap x a hp hgt with
    ⟨h, d, u, nextV, hbij, hne, hv_law, hasc, _⟩
  refine ⟨h, d, u, nextV, hbij, hne, hv_law, hasc, fun v hv hle hX => ?_⟩
  by_contra hnot
  have hge3 : 3 ^ h v ≤ 2 ^ (h v + d v) := Nat.le_of_not_lt hnot
  rcases hv_law v hv with ⟨hh1, _, hu1, _, hx_eq, hlaw⟩
  rcases hasc v hv hle with ⟨hh2, _, _, hd_le⟩
  have h3_lt_2 : 3 ^ h v < 2 ^ (h v + d v) := by
    rcases eq_or_lt_of_le hge3 with heq | hlt
    · exfalso
      have h3odd : 3 ^ h v % 2 = 1 := by
        induction h v with | zero => simp | succ t iht => rw [pow_succ, Nat.mul_mod, iht]
      have h2ev : 2 ^ (h v + d v) % 2 = 0 := by
        rw [show h v + d v = (h v + d v - 1) + 1 by omega, pow_succ]; omega
      omega
    · exact hlt
  have hx_pos_nat : 0 < x v := lt_trans Nat.zero_lt_one (hgt v)
  have hxm_lt : 2 ^ (h v + d v) * x v < 3 ^ h v * (x v + 1) := by
    have hmul : 2 ^ (h v + d v) * x v ≤ 2 ^ (h v + d v) * x (nextV v) := Nat.mul_le_mul_left _ hle
    have h2_pos : 0 < 2 ^ h v := by positivity
    omega
  have hx_real_pos : (0 : ℝ) < (x v : ℝ) := by exact_mod_cast hx_pos_nat
  have h2R_pos : (0 : ℝ) < (2 : ℝ) ^ (h v + d v) := by positivity
  have h3R_pos : (0 : ℝ) < (3 : ℝ) ^ h v := by positivity
  have hratio_gt1 : 1 < (2 : ℝ) ^ (h v + d v) / (3 : ℝ) ^ h v :=
    (one_lt_div h3R_pos).mpr (by exact_mod_cast h3_lt_2)
  have hratio_lt : (2 : ℝ) ^ (h v + d v) / (3 : ℝ) ^ h v < 1 + 1 / (x v : ℝ) := by
    have hmul_R : (2 : ℝ) ^ (h v + d v) * (x v : ℝ) < (3 : ℝ) ^ h v * ((x v : ℝ) + 1) := by
      exact_mod_cast hxm_lt
    have h1x : 1 + 1 / (x v : ℝ) = ((x v : ℝ) + 1) / (x v : ℝ) := by
      field_simp [hx_real_pos.ne']
    rw [h1x, div_lt_div_iff₀ h3R_pos hx_real_pos]
    linarith only [hmul_R]
  have hlog_pos : 0 < ((h v + d v : ℕ) : ℝ) * Real.log 2 - (h v : ℝ) * Real.log 3 := by
    have hln := Real.log_pos hratio_gt1
    rw [Real.log_div h2R_pos.ne' h3R_pos.ne', Real.log_pow, Real.log_pow] at hln
    push_cast at hln ⊢
    exact hln
  have hlog_lt : ((h v + d v : ℕ) : ℝ) * Real.log 2 - (h v : ℝ) * Real.log 3 < 1 / (x v : ℝ) := by
    have hln := Real.log_lt_log (by positivity) hratio_lt
    rw [Real.log_div h2R_pos.ne' h3R_pos.ne', Real.log_pow, Real.log_pow] at hln
    have hlog1 : Real.log (1 + 1 / (x v : ℝ)) ≤ 1 / (x v : ℝ) := by
      simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (x v : ℝ))
    push_cast at hln ⊢
    linarith only [hln, hlog1]
  have hmeas := hC9_meas (h v + d v) (h v) (by omega) (by omega)
  rw [abs_of_pos hlog_pos] at hmeas
  have hS_le : ((h v + d v : ℕ) : ℝ) ^ (9 : ℝ) ≤ 512 * (h v : ℝ) ^ 9 := by
    have hnat : (h v + d v : ℝ) ≤ 2 * (h v : ℝ) := by exact_mod_cast (by omega : h v + d v ≤ 2 * h v)
    have hrpow : ((h v + d v : ℕ) : ℝ) ^ (9 : ℝ) = ((h v + d v : ℕ) : ℝ) ^ (9 : ℕ) := Real.rpow_natCast _ 9
    rw [hrpow]
    calc ((h v + d v : ℕ) : ℝ) ^ 9 ≤ (2 * (h v : ℝ)) ^ 9 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast at hnat ⊢; exact hnat) 9
      _ = 512 * (h v : ℝ) ^ 9 := by ring
  have hden_pos : 0 < 512 * C₉ * (h v : ℝ) ^ 9 := by
    have hh_pos : (0 : ℝ) < (h v : ℝ) := by exact_mod_cast hh1
    positivity
  have hcomb : 1 < (1 / (x v : ℝ)) * (512 * C₉ * (h v : ℝ) ^ 9) := by
    have hprod1 : (((h v + d v : ℕ) : ℝ) * Real.log 2 - (h v : ℝ) * Real.log 3) * (C₉ * ((h v + d v : ℕ) : ℝ) ^ (9 : ℝ)) ≤
        (((h v + d v : ℕ) : ℝ) * Real.log 2 - (h v : ℝ) * Real.log 3) * (512 * C₉ * (h v : ℝ) ^ 9) := by
      refine mul_le_mul_of_nonneg_left ?_ hlog_pos.le
      nlinarith only [hC9_pos, hS_le]
    have hprod2 : (((h v + d v : ℕ) : ℝ) * Real.log 2 - (h v : ℝ) * Real.log 3) * (512 * C₉ * (h v : ℝ) ^ 9) <
        (1 / (x v : ℝ)) * (512 * C₉ * (h v : ℝ) ^ 9) :=
      mul_lt_mul_of_pos_right hlog_lt hden_pos
    linarith only [hmeas, hprod1, hprod2]
  have hx_lt_512 : (x v : ℝ) < 512 * C₉ * (h v : ℝ) ^ 9 := by
    rw [one_div] at hcomb
    have hm : 1 < (512 * C₉ * (h v : ℝ) ^ 9) / (x v : ℝ) := by
      rw [div_eq_inv_mul]; exact hcomb
    exact (one_lt_div hx_real_pos).mp hm
  have hx_add1_ge : (2 : ℝ) ^ (h v) ≤ (x v : ℝ) + 1 := by
    have hnat_ge : 2 ^ h v ≤ x v + 1 := by
      rw [hx_eq]; exact Nat.le_mul_of_pos_right (2 ^ h v) hu1
    exact_mod_cast hnat_ge
  have hH_lt_max : h v < H_max := by
    by_contra hnot_H
    have hge_H : H_max ≤ h v := Nat.le_of_not_lt hnot_H
    have hb := hbeat (h v) hge_H
    linarith only [hx_lt_512, hx_add1_ge, hb]
  have hX_le : (X_inv : ℝ) ≤ (x v : ℝ) := by exact_mod_cast hX
  have hX_gt : 512 * C₉ * (H_max : ℝ) ^ 9 < (X_inv : ℝ) := by
    have hc := Nat.le_ceil (512 * C₉ * (H_max : ℝ) ^ 9)
    dsimp [X_inv]; push_cast; linarith only [hc]
  have hH_le_9 : (h v : ℝ) ^ 9 ≤ (H_max : ℝ) ^ 9 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hH_lt_max.le) 9
  have h512_le : 512 * C₉ * (h v : ℝ) ^ 9 ≤ 512 * C₉ * (H_max : ℝ) ^ 9 :=
    mul_le_mul_of_nonneg_left hH_le_9 (by positivity)
  linarith only [hx_lt_512, h512_le, hX_gt, hX_le]

end CollatzAnalytic.AscendingValleyModFourAndCarryInversionExtinctionCore

-- APAF Bioinformatics | AscendingValleyModFourAndCarryInversionExtinctionCore.lean | Approved | 2026-12-13
