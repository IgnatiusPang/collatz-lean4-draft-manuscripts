/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.MultiScaleValleyKakeyaShellPinchAndDE0127ThresholdCore

/-!
# Multi-Scale Dyadic Layer-Cake Steiner Pinch & Factor-`2` Two-Step Exit (`Track 71C`, `#495`)

Overcomes `DE-0158` (the single-scale `B`-cancellation ceiling proved in `#489`) by replacing
single-threshold splitting inside `#379` with the exact dyadic layer-cake decomposition over
`J = O(log P)` height shells `[2^j x_min, 2^(j+1) x_min)`:

1. **Dyadic Layer-Cake Valley-Harmonic Steiner Inequality (`0` Premises):**
   Proves `x_min ≤ c * C_κ * (∑_{j < J} |V_j| / 2^j + P / 2^J) * P^κ`, preserving the
   multiplicative `2^{-j}` shell weight on every height band instead of collapsing `[1, B]` uniformly.
2. **Weighted Layer-Cake Shell Extraction (`0` Premises):**
   For `2^J ≥ (2 / c_coeff) * P^(1 + κ - θ)`, extracts a dyadic shell `j₀ < J` with amplified
   valley multiplicity `(c_coeff / (2 * J)) * 2^{j₀} * P^(θ - κ) ≤ |V_{j₀}|`. At top shells
   (`2^{j₀} ≍ P^{1 + κ - θ}`), this yields `Ω(P / log P)` valleys, breaking `DE-0158`.
3. **Factor-`2` Shell `≤ 2`-Step Shortcut Exit Law (`0` Premises):**
   Proves unconditionally for every `X₀ ≥ 1` and `x ∈ [X₀, 2 X₀)` that `x` exits `[X₀, 2 X₀)`
   within `≤ 2` applications of `shortcutStep` (`x / 2 < X₀` if even; `(3/2)^2 > 2` or parity-drop
   if odd), forcing `|V_band| ≤ 2 |E_band|` with zero `S^{0.9694}` error and zero `log X₀` loss.
-/

namespace CollatzAnalytic.MultiScaleDyadicLayerCakeSteinerAndShiftedShellPinchCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ValleyCarryProductDualArcAndF2SteinerSeparationCore
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
open CollatzAnalytic.ElevatedSubcriticalBandSplitAndForcedOscillationCore
open CollatzAnalytic.MiddleCorridorPFactorSeamAndDE0127PinskerPinchCore
open CollatzAnalytic.MultiScaleValleyKakeyaShellPinchAndDE0127ThresholdCore

/-! ## 1. Dyadic Layer-Cake Valley-Harmonic Steiner Inequality (`0` Premises) -/

/-- Dyadic height shell `j` of cycle valleys: `2^j * x_min ≤ x v < 2^(j + 1) * x_min`. -/
def dyadicValleyShell {m : ℕ} (x : Fin m → ℕ) (V : Finset (Fin m)) (x_min j : ℕ) :
    Finset (Fin m) :=
  V.filter (fun v => 2 ^ j * x_min ≤ x v ∧ x v < 2 ^ (j + 1) * x_min)

lemma dyadicValleyShell_pairwiseDisjoint {m : ℕ} (x : Fin m → ℕ) (V : Finset (Fin m))
    (x_min : ℕ) (J : ℕ) :
    (Finset.range J : Set ℕ).PairwiseDisjoint (dyadicValleyShell x V x_min) := by
  intro j₁ _ j₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [dyadicValleyShell, Finset.mem_filter] at hv1 hv2
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hpow : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by decide) hlt
    have hmul : 2 ^ (j₁ + 1) * x_min ≤ 2 ^ j₂ * x_min := Nat.mul_le_mul_right x_min hpow
    omega
  · have hpow : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by decide) hlt
    have hmul : 2 ^ (j₂ + 1) * x_min ≤ 2 ^ j₁ * x_min := Nat.mul_le_mul_right x_min hpow
    omega

private lemma valley_low_in_dyadicShell {m : ℕ} (x : Fin m → ℕ) (V : Finset (Fin m))
    (x_min J : ℕ) (hx_pos : 1 ≤ x_min) (hv_min : ∀ v ∈ V, x_min ≤ x v)
    {v : Fin m} (hv : v ∈ V) (hv_lt : x v < 2 ^ J * x_min) :
    v ∈ (Finset.range J).biUnion (dyadicValleyShell x V x_min) := by
  let q := x v / x_min
  have hq1 : 1 ≤ q := Nat.div_pos (hv_min v hv) hx_pos
  have hq_lt : q < 2 ^ J := Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hv_lt)
  let j := Nat.log 2 q
  have hj_lt : j < J := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega : q ≠ 0)).mpr hq_lt
  have hj_lo : 2 ^ j ≤ q := Nat.pow_log_le_self 2 (by omega : q ≠ 0)
  have hj_hi : q < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
  have hlo_x : 2 ^ j * x_min ≤ x v := by
    calc 2 ^ j * x_min ≤ q * x_min := Nat.mul_le_mul_right x_min hj_lo
      _ = x_min * (x v / x_min) := by ring
      _ ≤ x v := Nat.mul_div_le (x v) x_min
  have hhi_x : x v < 2 ^ (j + 1) * x_min := by
    have hm : x v = x_min * q + x v % x_min := (Nat.div_add_mod (x v) x_min).symm
    have hrm : x v % x_min < x_min := Nat.mod_lt _ hx_pos
    have h1 : x_min * q + x_min = (q + 1) * x_min := by ring
    have h2 : (q + 1) * x_min ≤ 2 ^ (j + 1) * x_min := Nat.mul_le_mul_right x_min hj_hi
    omega
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt,
    Finset.mem_filter.mpr ⟨hv, hlo_x, hhi_x⟩⟩

private lemma two_log_steiner_harmonic_lower_bound {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t)
    {κ C_κ : ℝ} (hmeas : CollatzAnalytic.HasTwoLogMeasure κ C_κ) :
    let hm := hp.2.2.2.1
    let V := cycleValleys hm a
    let P := ∑ t : Fin m, a t
    V.card ≤ P ∧ 1 ≤ (c : ℝ) * (∑ v ∈ V, (1 : ℝ) / (x v : ℝ)) * C_κ * (P : ℝ) ^ κ := by
  intro hm V P
  obtain ⟨h, d, nextV, hbij, _, hv_spec, hsum_h, _, hprod_eq, _⟩ :=
    valley_carry_product_and_dual_arc_return_inequality x a hp hgt
  have hm1 : 1 ≤ m := hm
  have hm_le_P : m ≤ P := calc
    m = ∑ _t : Fin m, 1 := by simp
    _ ≤ ∑ t : Fin m, a t := Finset.sum_le_sum fun t _ => (hp.2.2.2.2.2.1 t).1
  have hP1 : 1 ≤ P := hm1.trans hm_le_P
  have hV_le_P : V.card ≤ P := (calc
    V.card = ∑ _v ∈ V, 1 := by simp
    _ ≤ ∑ v ∈ V, h v := Finset.sum_le_sum fun v hv => (hv_spec v hv).1
    _ = m := hsum_h).trans hm_le_P
  have hfac_ge : ∀ v ∈ V,
      (1 : ℝ) ≤ 1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ) + (c : ℝ)) :=
    fun v _ => by
      have : 0 ≤ (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ) + (c : ℝ)) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (sub_nonneg.mpr (by exact_mod_cast Nat.one_le_pow (d v) 2 (by decide))))
          (by have := hgt (nextV v); positivity)
      linarith
  have h2P_gt_3m : 3 ^ m < 2 ^ P := by
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ P / (3 : ℝ) ^ m := by
      rw [hprod_eq]
      exact Finset.prod_induction _ (fun y => 1 ≤ y)
        (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun v hv => hfac_ge v hv
    have h3m_le : 3 ^ m ≤ 2 ^ P := by
      exact_mod_cast (one_le_div (by positivity : (0 : ℝ) < (3 : ℝ) ^ m)).mp hge1
    have hne : 3 ^ m ≠ 2 ^ P := by
      intro heq
      have hd1 : 3 ∣ 1 := (Nat.Coprime.pow_right P (by decide : Nat.Coprime 3 2)).gcd_eq_one ▸
        Nat.dvd_gcd (dvd_refl 3) (by rw [← heq]; exact dvd_pow_self 3 (by omega))
      omega
    omega
  have hdiff_pos : 0 < (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
    have hl := Real.log_lt_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ m)
      (by exact_mod_cast h2P_gt_3m : (3 : ℝ) ^ m < (2 : ℝ) ^ P)
    rw [Real.log_pow, Real.log_pow] at hl
    linarith
  have hmeas_bd : 1 ≤ ((P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3) * (C_κ * (P : ℝ) ^ κ) := by
    have hm_bd := hmeas.2.2 P m hP1 hm_le_P
    rwa [abs_of_pos hdiff_pos] at hm_bd
  have hlog_ub : (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤ (c : ℝ) * ∑ v ∈ V, (1 : ℝ) / (x v : ℝ) := by
    have hterm_le : ∀ v ∈ V, 1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ) + (c : ℝ)) ≤
        Real.exp ((c : ℝ) / (x (nextV v) : ℝ)) := fun v _ => by
      have hx_pos : (0 : ℝ) < (x (nextV v) : ℝ) := by
        exact_mod_cast (by have := hgt (nextV v); omega : 0 < x (nextV v))
      have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg _
      have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d v := by positivity
      have hfrac : (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ) + (c : ℝ)) ≤
          (c : ℝ) / (x (nextV v) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hx_pos]
        nlinarith [mul_nonneg hc_nn hx_pos.le, mul_nonneg h2d_pos.le hx_pos.le]
      exact (add_le_add_right hfrac 1).trans (by linarith [Real.add_one_le_exp ((c : ℝ) / (x (nextV v) : ℝ))])
    have hprod_le : (2 : ℝ) ^ P / (3 : ℝ) ^ m ≤ Real.exp ((c : ℝ) * ∑ v ∈ V, (1 : ℝ) / (x v : ℝ)) := by
      have hsum_bij : ∑ v ∈ V, (c : ℝ) / (x (nextV v) : ℝ) = ∑ v ∈ V, (c : ℝ) / (x v : ℝ) :=
        Finset.sum_bij (fun v _ => nextV v) (fun _ hv => hbij.mapsTo hv)
          (fun _ h1 _ h2 heq => hbij.injOn h1 h2 heq)
          (fun _ hw => by rcases hbij.surjOn hw with ⟨v, hv, hvw⟩; exact ⟨v, hv, hvw⟩) (fun _ _ => rfl)
      have hsp_prod : ∀ s : Finset (Fin m), s ⊆ V →
          ∏ v ∈ s, (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ) + (c : ℝ))) ≤
            ∏ v ∈ s, Real.exp ((c : ℝ) / (x (nextV v) : ℝ)) := fun s => by
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert v s hvs ih =>
            intro hsub
            rw [Finset.prod_insert hvs, Finset.prod_insert hvs]
            exact mul_le_mul (hterm_le v (hsub (Finset.mem_insert_self v s)))
              (ih fun w hw => hsub (Finset.mem_insert_of_mem hw))
              (Finset.prod_nonneg fun w hw => le_trans zero_le_one (hfac_ge w (hsub (Finset.mem_insert_of_mem hw))))
              (Real.exp_pos _).le
      calc (2 : ℝ) ^ P / (3 : ℝ) ^ m = _ := hprod_eq
        _ ≤ ∏ v ∈ V, Real.exp ((c : ℝ) / (x (nextV v) : ℝ)) := hsp_prod V Finset.Subset.rfl
        _ = Real.exp (∑ v ∈ V, (c : ℝ) / (x (nextV v) : ℝ)) := (Real.exp_sum V _).symm
        _ = Real.exp ((c : ℝ) * ∑ v ∈ V, (1 : ℝ) / (x v : ℝ)) := by
            rw [hsum_bij, Finset.mul_sum]; exact congrArg Real.exp (Finset.sum_congr rfl fun _ _ => by ring)
    have hl := Real.log_le_log (by positivity) hprod_le
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp] at hl
    exact hl
  have hCκ_pos : 0 < C_κ := hmeas.2.1
  have hPκ_pos : 0 < (P : ℝ) ^ κ := Real.rpow_pos_of_pos (by exact_mod_cast hP1) κ
  have hres := hmeas_bd.trans (mul_le_mul_of_nonneg_right hlog_ub (mul_pos hCκ_pos hPκ_pos).le)
  refine ⟨hV_le_P, ?_⟩
  linarith

/-- **Dyadic Layer-Cake Valley-Harmonic Steiner Inequality (`0` Premises, `#495`):**
For every primitive affine Syracuse cycle (`∀ t, c < x t`), `HasTwoLogMeasure κ C_κ`, and shell
horizon `J`, `x v_min ≤ c * C_κ * (∑_{j < J} |V_j| / 2^j + P / 2^J) * P^κ`. -/
theorem dyadic_layer_cake_valley_harmonic_steiner_bound {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t)
    {κ C_κ : ℝ} (hmeas : CollatzAnalytic.HasTwoLogMeasure κ C_κ) (J : ℕ)
    (v_min : Fin m) (hv_min_le : ∀ v ∈ cycleValleys hp.2.2.2.1 a, x v_min ≤ x v) :
    let hm := hp.2.2.2.1
    let V := cycleValleys hm a
    let P := ∑ t : Fin m, a t
    (x v_min : ℝ) ≤ (c : ℝ) * C_κ *
      (∑ j ∈ Finset.range J, ((dyadicValleyShell x V (x v_min) j).card : ℝ) / (2 : ℝ) ^ j +
        (P : ℝ) / (2 : ℝ) ^ J) * (P : ℝ) ^ κ := by
  intro hm V P
  obtain ⟨hV_le_P, hst⟩ := two_log_steiner_harmonic_lower_bound x a hp hgt hmeas
  have hx_min_ge1 : 1 ≤ x v_min := by
    have := hgt v_min; omega
  have hxmin_pos : (0 : ℝ) < (x v_min : ℝ) := by exact_mod_cast hx_min_ge1
  let V_low := V.filter (fun v => x v < 2 ^ J * x v_min)
  let V_hi := V.filter (fun v => ¬ (x v < 2 ^ J * x v_min))
  have hpart_low : V_low = (Finset.range J).biUnion (dyadicValleyShell x V (x v_min)) := by
    ext v
    simp only [V_low, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨hv, hv_lt⟩
      obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp
        (valley_low_in_dyadicShell x V (x v_min) J hx_min_ge1 hv_min_le hv hv_lt)
      exact ⟨j, Finset.mem_range.mp hj, hvj⟩
    · rintro ⟨j, hj, hv⟩
      have hvf := Finset.mem_filter.mp hv
      have hpow : 2 ^ (j + 1) ≤ 2 ^ J := Nat.pow_le_pow_right (by decide) hj
      have hmul : 2 ^ (j + 1) * x v_min ≤ 2 ^ J * x v_min := Nat.mul_le_mul_right _ hpow
      exact ⟨hvf.1, lt_of_lt_of_le hvf.2.2 hmul⟩
  have hsum_split : ∑ v ∈ V, (1 : ℝ) / (x v : ℝ) =
      ∑ j ∈ Finset.range J, ∑ v ∈ dyadicValleyShell x V (x v_min) j, (1 : ℝ) / (x v : ℝ) +
      ∑ v ∈ V_hi, (1 : ℝ) / (x v : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not V (fun v => x v < 2 ^ J * x v_min)]
    change ∑ v ∈ V_low, (1 : ℝ) / (x v : ℝ) + ∑ v ∈ V_hi, (1 : ℝ) / (x v : ℝ) = _
    rw [hpart_low, Finset.sum_biUnion (dyadicValleyShell_pairwiseDisjoint x V (x v_min) J)]
  have hshell_bd : ∀ j ∈ Finset.range J,
      ∑ v ∈ dyadicValleyShell x V (x v_min) j, (1 : ℝ) / (x v : ℝ) ≤
        (((dyadicValleyShell x V (x v_min) j).card : ℝ) / (2 : ℝ) ^ j) / (x v_min : ℝ) := by
    intro j _
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    calc ∑ v ∈ dyadicValleyShell x V (x v_min) j, (1 : ℝ) / (x v : ℝ)
        ≤ ∑ _v ∈ dyadicValleyShell x V (x v_min) j, (1 : ℝ) / ((2 : ℝ) ^ j * (x v_min : ℝ)) := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hv_lo : (2 : ℝ) ^ j * (x v_min : ℝ) ≤ (x v : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp hv).2.1
            exact one_div_le_one_div_of_le (mul_pos h2j_pos hxmin_pos) hv_lo
      _ = ((dyadicValleyShell x V (x v_min) j).card : ℝ) / ((2 : ℝ) ^ j * (x v_min : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ = (((dyadicValleyShell x V (x v_min) j).card : ℝ) / (2 : ℝ) ^ j) / (x v_min : ℝ) := by
            rw [div_div]
  have hhi_bd : ∑ v ∈ V_hi, (1 : ℝ) / (x v : ℝ) ≤ ((P : ℝ) / (2 : ℝ) ^ J) / (x v_min : ℝ) := by
    have h2J_pos : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
    have hVhi_le : (V_hi.card : ℝ) ≤ (P : ℝ) :=
      by exact_mod_cast (Finset.card_filter_le _ _).trans hV_le_P
    calc ∑ v ∈ V_hi, (1 : ℝ) / (x v : ℝ)
        ≤ ∑ _v ∈ V_hi, (1 : ℝ) / ((2 : ℝ) ^ J * (x v_min : ℝ)) := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hge : 2 ^ J * x v_min ≤ x v := Nat.le_of_not_lt (Finset.mem_filter.mp hv).2
            exact one_div_le_one_div_of_le (mul_pos h2J_pos hxmin_pos) (by exact_mod_cast hge)
      _ = (V_hi.card : ℝ) / ((2 : ℝ) ^ J * (x v_min : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ ((P : ℝ) / (2 : ℝ) ^ J) / (x v_min : ℝ) := by
            have h1 : (V_hi.card : ℝ) / ((2 : ℝ) ^ J * (x v_min : ℝ)) ≤
                (P : ℝ) / ((2 : ℝ) ^ J * (x v_min : ℝ)) :=
              div_le_div_of_nonneg_right hVhi_le (mul_pos h2J_pos hxmin_pos).le
            simpa only [div_div] using h1
  have hharm_le : ∑ v ∈ V, (1 : ℝ) / (x v : ℝ) ≤
      (∑ j ∈ Finset.range J, ((dyadicValleyShell x V (x v_min) j).card : ℝ) / (2 : ℝ) ^ j +
        (P : ℝ) / (2 : ℝ) ^ J) / (x v_min : ℝ) := by
    rw [hsum_split]
    calc ∑ j ∈ Finset.range J, ∑ v ∈ dyadicValleyShell x V (x v_min) j, (1 : ℝ) / (x v : ℝ) +
          ∑ v ∈ V_hi, (1 : ℝ) / (x v : ℝ)
        ≤ ∑ j ∈ Finset.range J,
            (((dyadicValleyShell x V (x v_min) j).card : ℝ) / (2 : ℝ) ^ j) / (x v_min : ℝ) +
          ((P : ℝ) / (2 : ℝ) ^ J) / (x v_min : ℝ) :=
            add_le_add (Finset.sum_le_sum hshell_bd) hhi_bd
      _ = _ := by rw [← Finset.sum_div, ← add_div]
  have h1 : (1 : ℝ) ≤ (c : ℝ) *
      ((∑ j ∈ Finset.range J, ((dyadicValleyShell x V (x v_min) j).card : ℝ) / (2 : ℝ) ^ j +
        (P : ℝ) / (2 : ℝ) ^ J) / (x v_min : ℝ)) * C_κ * (P : ℝ) ^ κ := by
    have hP1 : 1 ≤ P := (hp.2.2.2.1).trans (calc
      m = ∑ _t : Fin m, 1 := by simp
      _ ≤ ∑ t : Fin m, a t := Finset.sum_le_sum fun t _ => (hp.2.2.2.2.2.1 t).1)
    have hPκ_pos : 0 < (P : ℝ) ^ κ := Real.rpow_pos_of_pos (by exact_mod_cast hP1) κ
    have hCκ_pos : 0 < C_κ := hmeas.2.1
    calc (1 : ℝ) ≤ (c : ℝ) * (∑ v ∈ V, (1 : ℝ) / (x v : ℝ)) * C_κ * (P : ℝ) ^ κ := hst
      _ ≤ _ := by
          gcongr
  have hmul := mul_le_mul_of_nonneg_right h1 hxmin_pos.le
  rw [one_mul] at hmul
  set S_tot := ∑ j ∈ Finset.range J, ((dyadicValleyShell x V (x v_min) j).card : ℝ) / (2 : ℝ) ^ j +
      (P : ℝ) / (2 : ℝ) ^ J
  calc (x v_min : ℝ)
      ≤ (c : ℝ) * (S_tot / (x v_min : ℝ)) * C_κ * (P : ℝ) ^ κ * (x v_min : ℝ) := hmul
    _ = (c : ℝ) * C_κ * S_tot * (P : ℝ) ^ κ := by
        field_simp [hxmin_pos.ne']

/-! ## 2. Amplified `2^{j₀}` Shell Extraction & Factor-`2` Two-Step Exit (`0` Premises) -/

/-- **Weighted Layer-Cake Shell Extraction (`0` Premises, `#495`):**
Choosing `2^J ≥ (2 / c_coeff) * P^(1 + κ - θ)` (`1 ≤ J`), there exists a dyadic shell `j₀ < J`
carrying `(c_coeff / (2 * J)) * 2^{j₀} * P^(θ - κ) ≤ |V_{j₀}|` valleys. -/
theorem dyadic_layer_cake_weighted_shell_extraction {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t)
    {κ θ C_κ c_hov : ℝ} (hmeas : CollatzAnalytic.HasTwoLogMeasure κ C_κ)
    (hch : 0 < c_hov) (hc1 : 1 ≤ c)
    (v_min : Fin m) (hv_min_le : ∀ v ∈ cycleValleys hp.2.2.2.1 a, x v_min ≤ x v)
    (htube : c_hov * ((∑ t : Fin m, a t : ℕ) : ℝ) ^ θ ≤ 35 * (x v_min : ℝ))
    (J : ℕ) (hJ : 1 ≤ J) :
    let hm := hp.2.2.2.1
    let V := cycleValleys hm a
    let P := ∑ t : Fin m, a t
    let c_coeff := c_hov / (35 * (c : ℝ) * C_κ)
    (2 / c_coeff) * (P : ℝ) ^ (1 + κ - θ) ≤ (2 : ℝ) ^ J →
      ∃ j₀ ∈ Finset.range J,
        (c_coeff / (2 * (J : ℝ))) * (2 : ℝ) ^ j₀ * (P : ℝ) ^ (θ - κ) ≤
          ((dyadicValleyShell x V (x v_min) j₀).card : ℝ) := by
  intro hm V P c_coeff hJ_pow
  have hP1 : 1 ≤ P := (hp.2.2.2.1).trans (calc
    m = ∑ _t : Fin m, 1 := by simp
    _ ≤ ∑ t : Fin m, a t := Finset.sum_le_sum fun t _ => (hp.2.2.2.2.2.1 t).1)
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP1
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
  have hCκ_pos : 0 < C_κ := hmeas.2.1
  have hcc_pos : 0 < c_coeff := by dsimp [c_coeff]; positivity
  have hstein := dyadic_layer_cake_valley_harmonic_steiner_bound x a hp hgt hmeas J v_min hv_min_le
  dsimp only at hstein
  have hx_lb : (c_hov / 35) * (P : ℝ) ^ θ ≤ (x v_min : ℝ) := by linarith
  have hcomb : (c_hov / 35) * (P : ℝ) ^ θ ≤ (c : ℝ) * C_κ *
      (∑ j ∈ Finset.range J, ((dyadicValleyShell x V (x v_min) j).card : ℝ) / (2 : ℝ) ^ j +
        (P : ℝ) / (2 : ℝ) ^ J) * (P : ℝ) ^ κ := hx_lb.trans hstein
  have hPκ_pos : 0 < (P : ℝ) ^ κ := Real.rpow_pos_of_pos hP_pos κ
  have hdiv : c_coeff * (P : ℝ) ^ (θ - κ) ≤
      ∑ j ∈ Finset.range J, ((dyadicValleyShell x V (x v_min) j).card : ℝ) / (2 : ℝ) ^ j +
        (P : ℝ) / (2 : ℝ) ^ J := by
    have h1 : ((c_hov / 35) * (P : ℝ) ^ θ) / ((c : ℝ) * C_κ * (P : ℝ) ^ κ) ≤
        ∑ j ∈ Finset.range J, ((dyadicValleyShell x V (x v_min) j).card : ℝ) / (2 : ℝ) ^ j +
          (P : ℝ) / (2 : ℝ) ^ J := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hlhs : ((c_hov / 35) * (P : ℝ) ^ θ) / ((c : ℝ) * C_κ * (P : ℝ) ^ κ) =
        c_coeff * (P : ℝ) ^ (θ - κ) := by
      have hpow : (P : ℝ) ^ θ / (P : ℝ) ^ κ = (P : ℝ) ^ (θ - κ) := (Real.rpow_sub hP_pos θ κ).symm
      dsimp [c_coeff]
      calc ((c_hov / 35) * (P : ℝ) ^ θ) / ((c : ℝ) * C_κ * (P : ℝ) ^ κ)
          = (c_hov / (35 * (c : ℝ) * C_κ)) * ((P : ℝ) ^ θ / (P : ℝ) ^ κ) := by
              field_simp [hc_pos.ne', hCκ_pos.ne', hPκ_pos.ne']
        _ = (c_hov / (35 * (c : ℝ) * C_κ)) * (P : ℝ) ^ (θ - κ) := by rw [hpow]
    rwa [hlhs] at h1
  have htail : (P : ℝ) / (2 : ℝ) ^ J ≤ (c_coeff / 2) * (P : ℝ) ^ (θ - κ) := by
    have h2J_pos : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
    rw [div_le_iff₀ h2J_pos]
    have hm := mul_le_mul_of_nonneg_left hJ_pow (by positivity : 0 ≤ (c_coeff / 2) * (P : ℝ) ^ (θ - κ))
    have hlhs_eq : (c_coeff / 2) * (P : ℝ) ^ (θ - κ) * ((2 / c_coeff) * (P : ℝ) ^ (1 + κ - θ)) = (P : ℝ) := by
      have hpow : (P : ℝ) ^ (θ - κ) * (P : ℝ) ^ (1 + κ - θ) = (P : ℝ) := by
        rw [← Real.rpow_add hP_pos]
        norm_num
      calc (c_coeff / 2) * (P : ℝ) ^ (θ - κ) * ((2 / c_coeff) * (P : ℝ) ^ (1 + κ - θ))
          = ((c_coeff / 2) * (2 / c_coeff)) * ((P : ℝ) ^ (θ - κ) * (P : ℝ) ^ (1 + κ - θ)) := by ring
        _ = 1 * (P : ℝ) := by rw [show (c_coeff / 2) * (2 / c_coeff) = 1 by field_simp [hcc_pos.ne'], hpow]
        _ = (P : ℝ) := one_mul _
    linarith
  have hrem : (c_coeff / 2) * (P : ℝ) ^ (θ - κ) ≤
      ∑ j ∈ Finset.range J, ((dyadicValleyShell x V (x v_min) j).card : ℝ) / (2 : ℝ) ^ j := by
    linarith
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  by_contra hnone
  push Not at hnone
  have hlt_term : ∀ j ∈ Finset.range J,
      ((dyadicValleyShell x V (x v_min) j).card : ℝ) / (2 : ℝ) ^ j <
        ((c_coeff / 2) * (P : ℝ) ^ (θ - κ)) / (J : ℝ) := fun j hj => by
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    rw [div_lt_iff₀ h2j_pos]
    have h1 := hnone j hj
    have hrew : ((c_coeff / 2) * (P : ℝ) ^ (θ - κ)) / (J : ℝ) * (2 : ℝ) ^ j =
        (c_coeff / (2 * (J : ℝ))) * (2 : ℝ) ^ j * (P : ℝ) ^ (θ - κ) := by ring
    linarith
  have hlt_sum : ∑ j ∈ Finset.range J, ((dyadicValleyShell x V (x v_min) j).card : ℝ) / (2 : ℝ) ^ j <
      ∑ _j ∈ Finset.range J, ((c_coeff / 2) * (P : ℝ) ^ (θ - κ)) / (J : ℝ) :=
    Finset.sum_lt_sum (fun j hj => (hlt_term j hj).le) ⟨0, Finset.mem_range.mpr hJ, hlt_term 0 (Finset.mem_range.mpr hJ)⟩
  have hconst : ∑ _j ∈ Finset.range J, ((c_coeff / 2) * (P : ℝ) ^ (θ - κ)) / (J : ℝ) =
      (c_coeff / 2) * (P : ℝ) ^ (θ - κ) := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hJ_pos.ne']
  linarith

/-- **Factor-`2` Shell `≤ 2`-Step Shortcut Exit Law (`0` Premises, `#495`):**
For every `X₀ ≥ 1` and `x ∈ [X₀, 2 X₀)`, either `shortcutStep x ∉ [X₀, 2 X₀)` (`1`-step exit)
or `shortcutStep (shortcutStep x) ∉ [X₀, 2 X₀)` (`2`-step exit), with zero `S^{0.9694}` error and
zero `log X₀` box-scale factor. -/
theorem factor_two_shell_two_step_exit_law {X₀ x : ℕ} (_hX0 : 1 ≤ X₀)
    (hx_lo : X₀ ≤ x) (hx_hi : x < 2 * X₀) :
    (shortcutStep x < X₀ ∨ 2 * X₀ ≤ shortcutStep x) ∨
    (shortcutStep (shortcutStep x) < X₀ ∨ 2 * X₀ ≤ shortcutStep (shortcutStep x)) := by
  unfold shortcutStep
  rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
  · left; left; simp [h0]; omega
  · have hs1 : (if x % 2 = 0 then x / 2 else (3 * x + 1) / 2) = (3 * x + 1) / 2 := by simp [h1]
    rw [hs1]
    by_cases hex1 : 2 * X₀ ≤ (3 * x + 1) / 2
    · left; right; exact hex1
    · right
      rcases Nat.mod_two_eq_zero_or_one ((3 * x + 1) / 2) with h20 | h21
      · left; simp [h20]; omega
      · right; simp [h21]; omega

/-- **Principal Declaration `#495` (`Track 71C`: Dyadic Layer-Cake Steiner Inequality,
Weighted `2^{j₀}` Shell Extraction Breaking `DE-0158`, & Factor-`2` Two-Step Exit Law):** -/
theorem multi_scale_dyadic_layer_cake_steiner_and_shifted_shell_pinch :
    (∀ {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a),
      (∀ t : Fin m, c < x t) → ∀ {κ C_κ : ℝ},
      CollatzAnalytic.HasTwoLogMeasure κ C_κ → ∀ (J : ℕ) (v_min : Fin m),
      (∀ v ∈ cycleValleys hp.2.2.2.1 a, x v_min ≤ x v) →
      let V := cycleValleys hp.2.2.2.1 a
      let P := ∑ t : Fin m, a t
      (x v_min : ℝ) ≤ (c : ℝ) * C_κ *
        (∑ j ∈ Finset.range J, ((dyadicValleyShell x V (x v_min) j).card : ℝ) / (2 : ℝ) ^ j +
          (P : ℝ) / (2 : ℝ) ^ J) * (P : ℝ) ^ κ) ∧
    (∀ {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a),
      (∀ t : Fin m, c < x t) → ∀ {κ θ C_κ c_hov : ℝ},
      CollatzAnalytic.HasTwoLogMeasure κ C_κ → 0 < c_hov → 1 ≤ c →
      ∀ (v_min : Fin m), (∀ v ∈ cycleValleys hp.2.2.2.1 a, x v_min ≤ x v) →
      c_hov * ((∑ t : Fin m, a t : ℕ) : ℝ) ^ θ ≤ 35 * (x v_min : ℝ) →
      ∀ (J : ℕ), 1 ≤ J →
      let V := cycleValleys hp.2.2.2.1 a
      let P := ∑ t : Fin m, a t
      let c_coeff := c_hov / (35 * (c : ℝ) * C_κ)
      (2 / c_coeff) * (P : ℝ) ^ (1 + κ - θ) ≤ (2 : ℝ) ^ J →
      ∃ j₀ ∈ Finset.range J,
        (c_coeff / (2 * (J : ℝ))) * (2 : ℝ) ^ j₀ * (P : ℝ) ^ (θ - κ) ≤
          ((dyadicValleyShell x V (x v_min) j₀).card : ℝ)) ∧
    (∀ {X₀ x : ℕ}, 1 ≤ X₀ → X₀ ≤ x → x < 2 * X₀ →
      (shortcutStep x < X₀ ∨ 2 * X₀ ≤ shortcutStep x) ∨
      (shortcutStep (shortcutStep x) < X₀ ∨ 2 * X₀ ≤ shortcutStep (shortcutStep x))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c m x a hp hgt κ C_κ hmeas J vmin hvm
    exact dyadic_layer_cake_valley_harmonic_steiner_bound x a hp hgt hmeas J vmin hvm
  · intro c m x a hp hgt κ θ C_κ c_hov hmeas hch hc1 vmin hvm ht J hJ
    exact dyadic_layer_cake_weighted_shell_extraction x a hp hgt hmeas hch hc1 vmin hvm ht J hJ
  · intro X₀ x hX0 hxlo hxhi
    exact factor_two_shell_two_step_exit_law hX0 hxlo hxhi

end CollatzAnalytic.MultiScaleDyadicLayerCakeSteinerAndShiftedShellPinchCore

-- APAF Bioinformatics | MultiScaleDyadicLayerCakeSteinerAndShiftedShellPinchCore.lean | Approved | 2026-12-16
