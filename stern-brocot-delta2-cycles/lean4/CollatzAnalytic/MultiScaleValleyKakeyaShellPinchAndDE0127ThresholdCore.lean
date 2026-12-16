/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.MiddleCorridorPFactorSeamAndDE0127PinskerPinchCore

/-!
# Multi-Scale Kakeya Shell Pinch & Sharp `DE-0158` Single-Scale Barrier (`Track 70C`, `#489`)

Extends `#482`'s fixed `B = P^{3/10}` Steiner-vs-Tube pinch via `OAI/MeasureTheory/Kakeya/MaximalDiscrete`
and certifies the exact structural barrier (`DE-0158`) explaining why single-scale `B`-cancellation
with `θ - κ < 1` stalls below `P / log P`:

1. **Clean-Room `OAI/MeasureTheory/Kakeya/MaximalDiscrete` (`0` Premises):**
   Defines finite coordinate-independent power-sup `kakeya_finite_power_sup_le` and discrete `ℓ^p`
   shell moment duality `kakeya_normalized_finite_moment_le`.
2. **General `(κ, θ)` Critical `B_*` Steiner-vs-Tube Pinch (`#379` → `#489`):**
   Replaces `#482`'s fixed `B = P^{3/10}` with the exact optimal balance threshold
   `B_* = (2 / c_coeff) * P^(1 + κ - θ)`, proving `1 ≤ B_*` and `(c_coeff / 2) * P^(θ - κ) ≤ |V_{≤ B_*}|`
   above `(c_coeff / 2)^(1 / (1 + κ - θ)) ≤ P` (`B_* = O(P^{0.2783 + ε})`, `|V_{≤ B_*}| = Ω(P^{0.7217 - ε})`).
3. **Dyadic Kakeya Shell Pigeonhole Concentration:**
   Partitions `V_{≤ B_*}` across `J` dyadic height shells `[2^j x_min, 2^{j+1} x_min)` to force
   a single factor-`2` band to hold `|V_{≤ B_*}| / J = Ω(P^{0.7217 - ε} / log P)` valleys.
4. **Sharp `DE-0158` Single-Scale `B`-Cancellation Barrier (`0` Premises):**
   Proves that whenever `δ := θ - κ < 1`, no single-scale choice `B ≥ 1` inside
   `c * B * P^δ ≤ B * |V| + P` can imply `|V| ≥ c_lin * P / log P` asymptotically.
-/

namespace CollatzAnalytic.MultiScaleValleyKakeyaShellPinchAndDE0127ThresholdCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
open CollatzAnalytic.ElevatedSubcriticalBandSplitAndForcedOscillationCore
open CollatzAnalytic.MiddleCorridorPFactorSeamAndDE0127PinskerPinchCore

/-! ## 1. Clean-Room `OAI/MeasureTheory/Kakeya/MaximalDiscrete` (`0` Premises) -/

/-- **Finite Independent-Direction Power-Supremum (`OAI/MeasureTheory/Kakeya/MaximalDiscrete`):** -/
theorem kakeya_finite_power_sup_le {m : ℕ} {X : Type*} [Fintype X] [Nonempty X]
    (F : Fin m → X → ℝ) {p B : ℝ}
    (hbd : ∀ x : Fin m → X, ∑ i : Fin m, (F i (x i)) ^ p ≤ B) :
    ∑ i : Fin m, Finset.univ.sup' Finset.univ_nonempty (fun y => (F i y) ^ p) ≤ B := by
  have hex : ∀ i : Fin m, ∃ y : X,
      (F i y) ^ p = Finset.univ.sup' Finset.univ_nonempty (fun z => (F i z) ^ p) := fun i => by
    obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun z => (F i z) ^ p)
    exact ⟨y, hy.symm⟩
  choose x0 hx0 using hex
  have heq : ∑ i : Fin m, Finset.univ.sup' Finset.univ_nonempty (fun y => (F i y) ^ p) =
      ∑ i : Fin m, (F i (x0 i)) ^ p :=
    Finset.sum_congr rfl fun i _ => (hx0 i).symm
  rw [heq]
  exact hbd x0

/-- **Normalized Discrete `ℓ^p` Shell Moment Bound (`OAI/MeasureTheory/Kakeya/MaximalDiscrete`):**
If `0 ≤ I i`, `0 ≤ J i ≤ I i / k` (`0 < k`), and `(∑ i, I i ^ p) ^ (1 / p) ≤ B` (`0 < p`, `0 ≤ B`),
then `∑ i, J i ^ p ≤ (B / k) ^ p`. -/
theorem kakeya_normalized_finite_moment_le {m : ℕ} (I J : Fin m → ℝ) {p k B : ℝ}
    (hp : 0 < p) (hk : 0 < k) (hB : 0 ≤ B)
    (hI : ∀ i, 0 ≤ I i) (hJ_nn : ∀ i, 0 ≤ J i) (hJ : ∀ i, J i ≤ I i / k)
    (hbound : (∑ i : Fin m, I i ^ p) ^ (1 / p) ≤ B) :
    ∑ i : Fin m, J i ^ p ≤ (B / k) ^ p := by
  have hsum_nn : 0 ≤ ∑ i : Fin m, I i ^ p := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hI i) p
  have hs : ∑ i : Fin m, I i ^ p ≤ B ^ p := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn (1 / p)) hbound hp.le
    simpa only [← Real.rpow_mul hsum_nn, one_div_mul_cancel hp.ne', Real.rpow_one] using h1
  calc ∑ i : Fin m, J i ^ p
      ≤ ∑ i : Fin m, (I i / k) ^ p :=
        Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (hJ_nn i) (hJ i) hp.le
    _ = (∑ i : Fin m, I i ^ p) / k ^ p := by
        simp_rw [Real.div_rpow (hI _) hk.le, Finset.sum_div]
    _ ≤ B ^ p / k ^ p := div_le_div_of_nonneg_right hs (Real.rpow_nonneg hk.le p)
    _ = (B / k) ^ p := by rw [← Real.div_rpow hB hk.le]

/-! ## 2. General `(κ, θ)` Critical `B_*` Steiner-vs-Tube Pinch & Dyadic Shell Concentration -/

/-- **General `(κ, θ)` Critical-Threshold `B_*` Steiner-vs-Tube Pinch (`#379` → `#489`):**
For every `HasTwoLogMeasure κ C_κ` (`κ > 0`) and tube bound `c_hov * P^θ ≤ 35 * x_min`
(`κ < θ < 1 + κ`), choosing `B_* = (2 / c_coeff) * P^(1 + κ - θ)` gives `1 ≤ B_*` and
`(c_coeff / 2) * P^(θ - κ) ≤ |V_{≤ B_*}|` whenever `(c_coeff / 2) ^ (1 / (1 + κ - θ)) ≤ P`. -/
theorem critical_bstar_steiner_vs_tube_pinch {c m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle c m x a) (hgt : ∀ t : Fin m, c < x t)
    {κ θ C_κ c_hov : ℝ} (hmeas : CollatzAnalytic.HasTwoLogMeasure κ C_κ)
    (_hκ_lt_θ : κ < θ) (hθ_lt : θ < 1 + κ) (hch : 0 < c_hov) (hc1 : 1 ≤ c)
    (v_min : Fin m) (hv_min : v_min ∈ cycleValleys hp.2.2.2.1 a)
    (hv_min_le : ∀ v ∈ cycleValleys hp.2.2.2.1 a, x v_min ≤ x v)
    (htube : c_hov * ((∑ t : Fin m, a t : ℕ) : ℝ) ^ θ ≤ 35 * (x v_min : ℝ)) :
    let hm := hp.2.2.2.1
    let V := cycleValleys hm a
    let P := ∑ t : Fin m, a t
    let c_coeff := c_hov / (35 * (c : ℝ) * C_κ)
    let B_star : ℝ := (2 / c_coeff) * (P : ℝ) ^ (1 + κ - θ)
    let V_le_B := V.filter (fun v => (x v : ℝ) ≤ B_star * (x v_min : ℝ))
    (c_coeff / 2) ^ (1 / (1 + κ - θ)) ≤ (P : ℝ) →
      1 ≤ B_star ∧ (c_coeff / 2) * (P : ℝ) ^ (θ - κ) ≤ (V_le_B.card : ℝ) := by
  intro hm V P c_coeff B_star V_le_B hP_large
  have hP1 : 1 ≤ P := calc
    1 ≤ m := hm
    _ = ∑ _t : Fin m, 1 := by simp
    _ ≤ ∑ t : Fin m, a t := Finset.sum_le_sum fun t _ => (hp.2.2.2.2.2.1 t).1
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP1
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
  have hCκ_pos : 0 < C_κ := hmeas.2.1
  have hcc_pos : 0 < c_coeff := by dsimp [c_coeff]; positivity
  have hexp_pos : 0 < 1 + κ - θ := by linarith
  have hcc_le_P : c_coeff / 2 ≤ (P : ℝ) ^ (1 + κ - θ) := by
    have hr := Real.rpow_le_rpow (by positivity) hP_large hexp_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp_pos.ne', Real.rpow_one] at hr
    exact hr
  have hB1 : 1 ≤ B_star := by
    dsimp [B_star]
    have hm := mul_le_mul_of_nonneg_left hcc_le_P (by positivity : (0 : ℝ) ≤ 2 / c_coeff)
    have h1 : (2 / c_coeff) * (c_coeff / 2) = 1 := by field_simp [hcc_pos.ne']
    linarith
  have hB_pos : 0 < B_star := by linarith
  have hstein := elevated_b_cancelling_valley_harmonic_steiner_bound x a hp hgt hmeas hB1
    v_min hv_min hv_min_le
  dsimp only at hstein
  have hBx : (c_hov / 35) * B_star * (P : ℝ) ^ θ ≤ B_star * (x v_min : ℝ) := by
    have h1 : (c_hov / 35) * (P : ℝ) ^ θ ≤ (x v_min : ℝ) := by linarith
    calc (c_hov / 35) * B_star * (P : ℝ) ^ θ
        = B_star * ((c_hov / 35) * (P : ℝ) ^ θ) := by ring
      _ ≤ B_star * (x v_min : ℝ) := mul_le_mul_of_nonneg_left h1 hB_pos.le
  have hcomb : (c_hov / 35) * B_star * (P : ℝ) ^ θ ≤
      (c : ℝ) * C_κ * (B_star * (V_le_B.card : ℝ) + (P : ℝ)) * (P : ℝ) ^ κ :=
    hBx.trans hstein
  have hPκ_pos : 0 < (P : ℝ) ^ κ := Real.rpow_pos_of_pos hP_pos κ
  have hdiv : ((c_hov / 35) * B_star * (P : ℝ) ^ θ) / ((c : ℝ) * C_κ * (P : ℝ) ^ κ) ≤
      B_star * (V_le_B.card : ℝ) + (P : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hlhs_eq : ((c_hov / 35) * B_star * (P : ℝ) ^ θ) / ((c : ℝ) * C_κ * (P : ℝ) ^ κ) =
      c_coeff * B_star * (P : ℝ) ^ (θ - κ) := by
    have hpow : (P : ℝ) ^ θ / (P : ℝ) ^ κ = (P : ℝ) ^ (θ - κ) := (Real.rpow_sub hP_pos θ κ).symm
    dsimp [c_coeff]
    calc ((c_hov / 35) * B_star * (P : ℝ) ^ θ) / ((c : ℝ) * C_κ * (P : ℝ) ^ κ)
        = (c_hov / (35 * (c : ℝ) * C_κ)) * B_star * ((P : ℝ) ^ θ / (P : ℝ) ^ κ) := by
            field_simp [hc_pos.ne', hCκ_pos.ne', hPκ_pos.ne']
      _ = (c_hov / (35 * (c : ℝ) * C_κ)) * B_star * (P : ℝ) ^ (θ - κ) := by rw [hpow]
  rw [hlhs_eq] at hdiv
  have hP_eq : (P : ℝ) = (c_coeff / 2) * B_star * (P : ℝ) ^ (θ - κ) := by
    dsimp [B_star]
    have hmul : (c_coeff / 2) * (2 / c_coeff) = 1 := by field_simp [hcc_pos.ne']
    calc (P : ℝ) = (P : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ = (P : ℝ) ^ ((1 + κ - θ) + (θ - κ)) := by congr 1; ring
      _ = (P : ℝ) ^ (1 + κ - θ) * (P : ℝ) ^ (θ - κ) := Real.rpow_add hP_pos _ _
      _ = ((c_coeff / 2) * (2 / c_coeff)) * ((P : ℝ) ^ (1 + κ - θ) * (P : ℝ) ^ (θ - κ)) := by
            rw [hmul, one_mul]
      _ = (c_coeff / 2) * ((2 / c_coeff) * (P : ℝ) ^ (1 + κ - θ)) * (P : ℝ) ^ (θ - κ) := by ring
  have hfin : (c_coeff / 2) * B_star * (P : ℝ) ^ (θ - κ) ≤ B_star * (V_le_B.card : ℝ) := by
    linarith [hdiv, hP_eq]
  have hrew : (c_coeff / 2) * B_star * (P : ℝ) ^ (θ - κ) =
      B_star * ((c_coeff / 2) * (P : ℝ) ^ (θ - κ)) := by ring
  rw [hrew] at hfin
  exact ⟨hB1, le_of_mul_le_mul_left hfin hB_pos⟩

/-- **Dyadic Kakeya Shell Pigeonhole Concentration (`0` Premises):**
Any finite set `V_le_B` partitioned into `J` dyadic height shells `[2^j x_min, 2^{j+1} x_min)`
(`1 ≤ J`) concentrates at least `|V_le_B| / J` elements into a single factor-`2` shell `j₀ < J`. -/
theorem dyadic_shell_pigeonhole_concentration {α : Type*} (V_le_B : Finset α)
    (J : ℕ) (hJ : 1 ≤ J) (shell : ℕ → Finset α)
    (hcov : V_le_B ⊆ (Finset.range J).biUnion shell) :
    ∃ j₀ ∈ Finset.range J, (V_le_B.card : ℝ) / (J : ℝ) ≤ ((shell j₀).card : ℝ) := by
  have hsum_ge : (V_le_B.card : ℝ) ≤ ∑ j ∈ Finset.range J, ((shell j).card : ℝ) := by
    have hnat : V_le_B.card ≤ ∑ j ∈ Finset.range J, (shell j).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hne : (Finset.range J).Nonempty := ⟨0, Finset.mem_range.mpr hJ⟩
  by_contra hnone
  push Not at hnone
  have hlt : ∑ j ∈ Finset.range J, ((shell j).card : ℝ) <
      ∑ _j ∈ Finset.range J, (V_le_B.card : ℝ) / (J : ℝ) :=
    Finset.sum_lt_sum (fun j hj => (hnone j hj).le) ⟨0, Finset.mem_range.mpr hJ, hnone 0 (Finset.mem_range.mpr hJ)⟩
  have hconst : ∑ _j ∈ Finset.range J, (V_le_B.card : ℝ) / (J : ℝ) = (V_le_B.card : ℝ) := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hJ_pos.ne']
  linarith

/-! ## 3. Sharp `DE-0158` Single-Scale `B`-Cancellation Barrier (`0` Premises) -/

/-- **Sharp `DE-0158` Single-Scale `B`-Cancellation Barrier (`0` Premises):**
For every `c > 0`, sub-linear exponent `δ < 1` (representing `θ - κ < 1`, e.g. `0.7217`),
and `c_lin > 0`, setting `V(P) := Nat.ceil (c * P^δ)` satisfies `c * B * P^δ ≤ B * V(P) + P`
for **every** single-scale threshold `B ≥ 1` and every `P ≥ 1`, yet falls strictly below
`c_lin * P / log P` for all sufficiently large `P`. -/
theorem de0158_single_scale_b_cancellation_barrier {c δ c_lin : ℝ} (hc : 0 < c)
    (hδ1 : δ < 1) (hclin : 0 < c_lin) :
    (∀ P : ℕ, 1 ≤ P → ∀ B : ℝ, 1 ≤ B →
      c * B * (P : ℝ) ^ δ ≤ B * ((Nat.ceil (c * (P : ℝ) ^ δ) : ℕ) : ℝ) + (P : ℝ)) ∧
    (∃ P₀ : ℕ, 2 ≤ P₀ ∧ ∀ P : ℕ, P₀ ≤ P →
      ((Nat.ceil (c * (P : ℝ) ^ δ) : ℕ) : ℝ) < c_lin * (P : ℝ) / Real.log (P : ℝ)) := by
  refine ⟨fun P hP1 B hB1 => ?_, ?_⟩
  · have hceil : c * (P : ℝ) ^ δ ≤ ((Nat.ceil (c * (P : ℝ) ^ δ) : ℕ) : ℝ) := Nat.le_ceil _
    have hm := mul_le_mul_of_nonneg_left hceil (by positivity : 0 ≤ B)
    have hP_nn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
    linarith [show c * B * (P : ℝ) ^ δ = B * (c * (P : ℝ) ^ δ) by ring]
  · let δp : ℝ := max 0 δ
    have hδp0 : 0 ≤ δp := le_max_left 0 δ
    have hδp1 : δp < 1 := max_lt zero_lt_one hδ1
    let ε : ℝ := (1 - δp) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hlog_bound : ∀ y : ℝ, 1 ≤ y → Real.log y ≤ y ^ ε / ε := fun y hy => by
      have hy_pos : 0 < y := by linarith
      have hyε_pos : 0 < y ^ ε := Real.rpow_pos_of_pos hy_pos ε
      have hl := Real.log_le_sub_one_of_pos hyε_pos
      have hleq : Real.log (y ^ ε) = ε * Real.log y := Real.log_rpow hy_pos ε
      rw [hleq] at hl
      have h1 : ε * Real.log y ≤ y ^ ε := by linarith
      exact (le_div_iff₀' hε).mpr h1
    let C_req : ℝ := (c + 1) / (ε * c_lin) + 1
    have hC_pos : 0 < C_req := by dsimp [C_req]; positivity
    obtain ⟨N0, hN0⟩ := exists_nat_gt (C_req ^ (1 / ε))
    refine ⟨max 2 (N0 + 1), le_max_left _ _, fun P hP => ?_⟩
    have hP2 : 2 ≤ P := le_trans (le_max_left 2 (N0 + 1)) hP
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1 ≤ P)
    have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
    have hC_lt : C_req < (P : ℝ) ^ ε := by
      have hlt : C_req ^ (1 / ε) < (P : ℝ) := hN0.trans (by exact_mod_cast (by omega : N0 < P))
      have hr := Real.rpow_lt_rpow (by positivity) hlt hε
      rwa [← Real.rpow_mul hC_pos.le, one_div_mul_cancel hε.ne', Real.rpow_one] at hr
    have hceil_lt : ((Nat.ceil (c * (P : ℝ) ^ δ) : ℕ) : ℝ) < (c + 1) * (P : ℝ) ^ δp := by
      have h1 : ((Nat.ceil (c * (P : ℝ) ^ δ) : ℕ) : ℝ) < c * (P : ℝ) ^ δ + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hPδ_le : (P : ℝ) ^ δ ≤ (P : ℝ) ^ δp := Real.rpow_le_rpow_of_exponent_le hP1 (le_max_right 0 δ)
      have hPδp_ge1 : (1 : ℝ) ≤ (P : ℝ) ^ δp := Real.one_le_rpow hP1 hδp0
      nlinarith
    have hlog_bd := hlog_bound (P : ℝ) hP1
    have hprod_lt : (c + 1) * (P : ℝ) ^ δp * Real.log (P : ℝ) < c_lin * (P : ℝ) := by
      have h1 : (c + 1) * (P : ℝ) ^ δp * Real.log (P : ℝ) ≤
          ((c + 1) / ε) * ((P : ℝ) ^ δp * (P : ℝ) ^ ε) := by
        have hm := mul_le_mul_of_nonneg_left hlog_bd (by positivity : 0 ≤ (c + 1) * (P : ℝ) ^ δp)
        linarith [show (c + 1) * (P : ℝ) ^ δp * ((P : ℝ) ^ ε / ε) =
          ((c + 1) / ε) * ((P : ℝ) ^ δp * (P : ℝ) ^ ε) by ring]
      have h2 : (c + 1) / ε < c_lin * (P : ℝ) ^ ε := by
        have hlt1 : (c + 1) / (ε * c_lin) < (P : ℝ) ^ ε := by linarith [show (c + 1) / (ε * c_lin) < C_req by dsimp [C_req]; linarith]
        have hm := mul_lt_mul_of_pos_left hlt1 hclin
        have hrew : c_lin * ((c + 1) / (ε * c_lin)) = (c + 1) / ε := by field_simp [hε.ne', hclin.ne']
        linarith
      have h3 : ((c + 1) / ε) * ((P : ℝ) ^ δp * (P : ℝ) ^ ε) <
          (c_lin * (P : ℝ) ^ ε) * ((P : ℝ) ^ δp * (P : ℝ) ^ ε) :=
        mul_lt_mul_of_pos_right h2 (by positivity)
      have h4 : (c_lin * (P : ℝ) ^ ε) * ((P : ℝ) ^ δp * (P : ℝ) ^ ε) = c_lin * (P : ℝ) := by
        have hexp : δp + ε + ε = 1 := by dsimp [ε]; ring
        calc (c_lin * (P : ℝ) ^ ε) * ((P : ℝ) ^ δp * (P : ℝ) ^ ε)
            = c_lin * ((P : ℝ) ^ δp * (P : ℝ) ^ ε * (P : ℝ) ^ ε) := by ring
          _ = c_lin * (P : ℝ) ^ (δp + ε + ε) := by
              rw [Real.rpow_add hP_pos, Real.rpow_add hP_pos]
          _ = c_lin * (P : ℝ) := by rw [hexp, Real.rpow_one]
      exact h1.trans_lt (h3.trans_eq h4)
    have hmul_lt := mul_lt_mul_of_pos_right hceil_lt hlog_pos
    exact (lt_div_iff₀ hlog_pos).mpr (hmul_lt.trans hprod_lt)

/-- **Principal Declaration `#489` (`Track 70C`: Discrete Kakeya Shell-Moment Duality,
General `(κ, θ)` Critical `B_*` Pinch, Dyadic Shell Concentration, & `DE-0158` Barrier):** -/
theorem multi_scale_valley_kakeya_shell_pinch_and_de0127_threshold :
    (∀ {m : ℕ} {X : Type*} [Fintype X] [Nonempty X] (F : Fin m → X → ℝ) {B : ℝ} {p : ℝ},
      (∀ x : Fin m → X, ∑ i : Fin m, (F i (x i)) ^ p ≤ B) →
      ∑ i : Fin m, Finset.univ.sup' Finset.univ_nonempty (fun y => (F i y) ^ p) ≤ B) ∧
    (∀ {m : ℕ} (I J : Fin m → ℝ) {p k B : ℝ}, 0 < p → 0 < k → 0 ≤ B →
      (∀ i, 0 ≤ I i) → (∀ i, 0 ≤ J i) → (∀ i, J i ≤ I i / k) →
      (∑ i : Fin m, I i ^ p) ^ (1 / p) ≤ B → ∑ i : Fin m, J i ^ p ≤ (B / k) ^ p) ∧
    (∀ {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a),
      (∀ t : Fin m, c < x t) → ∀ {κ θ C_κ c_hov : ℝ},
      CollatzAnalytic.HasTwoLogMeasure κ C_κ → κ < θ → θ < 1 + κ → 0 < c_hov → 1 ≤ c →
      ∀ (v_min : Fin m), v_min ∈ cycleValleys hp.2.2.2.1 a →
      (∀ v ∈ cycleValleys hp.2.2.2.1 a, x v_min ≤ x v) →
      c_hov * ((∑ t : Fin m, a t : ℕ) : ℝ) ^ θ ≤ 35 * (x v_min : ℝ) →
      let P := ∑ t : Fin m, a t
      let c_coeff := c_hov / (35 * (c : ℝ) * C_κ)
      let B_star : ℝ := (2 / c_coeff) * (P : ℝ) ^ (1 + κ - θ)
      let V_le_B := (cycleValleys hp.2.2.2.1 a).filter (fun v => (x v : ℝ) ≤ B_star * (x v_min : ℝ))
      (c_coeff / 2) ^ (1 / (1 + κ - θ)) ≤ (P : ℝ) →
      1 ≤ B_star ∧ (c_coeff / 2) * (P : ℝ) ^ (θ - κ) ≤ (V_le_B.card : ℝ)) ∧
    (∀ {c δ c_lin : ℝ}, 0 < c → δ < 1 → 0 < c_lin →
      (∀ P : ℕ, 1 ≤ P → ∀ B : ℝ, 1 ≤ B →
        c * B * (P : ℝ) ^ δ ≤ B * ((Nat.ceil (c * (P : ℝ) ^ δ) : ℕ) : ℝ) + (P : ℝ)) ∧
      (∃ P₀ : ℕ, 2 ≤ P₀ ∧ ∀ P : ℕ, P₀ ≤ P →
        ((Nat.ceil (c * (P : ℝ) ^ δ) : ℕ) : ℝ) < c_lin * (P : ℝ) / Real.log (P : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m X _ _ F B p hbd
    exact kakeya_finite_power_sup_le F hbd
  · intro m I J p k B hp hk hB hI hJnn hJ hb
    exact kakeya_normalized_finite_moment_le I J hp hk hB hI hJnn hJ hb
  · intro c m x a hp hgt κ θ C_κ c_hov hmeas hklt hlt hch hc1 vmin hvm hvmle ht
    exact critical_bstar_steiner_vs_tube_pinch x a hp hgt hmeas hklt hlt hch hc1 vmin hvm hvmle ht
  · intro c δ c_lin hc hd hclin
    exact de0158_single_scale_b_cancellation_barrier hc hd hclin

end CollatzAnalytic.MultiScaleValleyKakeyaShellPinchAndDE0127ThresholdCore

-- APAF Bioinformatics | MultiScaleValleyKakeyaShellPinchAndDE0127ThresholdCore.lean | Approved | 2026-12-16
