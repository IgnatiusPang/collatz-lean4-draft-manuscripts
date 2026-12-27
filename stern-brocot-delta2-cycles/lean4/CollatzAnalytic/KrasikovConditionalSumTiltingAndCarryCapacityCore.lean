/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovConditionalSumTiltingAndCarryCapacityBase
import CollatzAnalytic.KrasikovSingleSpeedHolderReductionCore
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-!
# Conditional Sum Tilting, Carry Capacity, & Two-Map `L^q` Recursion (`SB #713` Core)

Unconditional, non-closing Side-A Stage 2 `T0` + `T1` theorems powering `SB #712`'s
Single-Speed Hölder Reduction (`collatz_conjecture_closed = false`; pure `Finset`/`Real`/`ZMod`,
zero `MeasureTheory`, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides,
zero legacy `#613`/`#614`/`#686`/`#689` hub imports, zero private helper clones):

1. **Exact `T0` carry Rényi-`q` disintegration, pushforward monotonicity, & mean-sum capacity
   ceiling** (`renyi_q_disintegration`, `renyi_q_pushforward_ge`,
   `carry_renyi_q_mean_sum_lower_bound`, `carry_renyi_q_sTop_lower_bound`).
2. **Exact unwindowed word `ℓ^q`-energy & windowed `q = 2` slack recovery at `p = 3, α = 1`:**
   - Exact truncated word `ℓ^q`-energy identity (`unwindowed_word_renyi_eq`) and universal lower
     bound against `SB #712`'s `renyiCap` (`unwindowed_word_renyi_lower_bound`),
   - Windowed `q = 2` slack recovery (`windowed_q2_slack_recovery`):
     `∑_{w : 2b - J ≤ S_w} (2^{-S_w})^2 ≤ 2^J * (1/4)^b = 2^J * 3^{-(log_3 4) b}` with
     `log_3 4 - 1 > 0` exact!
3. **Exact `T0` two-map `L^q` recursion on `SB #710`/`#711`/`#712` `syrNu`**
   (`syrNu_twomap_lq_ineq`) and exact leading-coefficient phase dichotomy
   (`twomap_lq_leading_lt_one_iff`: `p^{q-1} (1 - q0)^q / (1 - q0^q) < 1 ↔ 1 < renyiCap p α q`),
   instantiated across all four regimes `(3, 1, 3/2)`, `(3, 1, 2)`, `(3, 2, 3/2)`, `(5, 1, 3/2)`.
4. **`SB #677` zero-carry contrast, non-vacuity witnesses, and principal theorem `SB #713`.**
-/

namespace CollatzAnalytic.KrasikovConditionalSumTiltingAndCarryCapacityCore

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovReversibleStationaryChainCheegerCore
open CollatzAnalytic.KrasikovMultiStepForwardKernelDoeblinBase
open CollatzAnalytic.KrasikovMultiStepForwardKernelDoeblinCore
open CollatzAnalytic.KrasikovSingleSpeedHolderReductionBase
open CollatzAnalytic.KrasikovSingleSpeedHolderReductionCore
open CollatzAnalytic.KrasikovConditionalSumTiltingAndCarryCapacityBase

/-! ## 1. Carry Rényi-`q` Disintegration, Pushforward Monotonicity, & Mean-Sum Ceiling -/

/-- **Exact Rényi-`q` disintegration identity** for any non-negative joint law `p : κ × γ → ℝ`
and `q > 0`: `∑ x, ν(x)^q * ∑ c, μ_x(c)^q = ∑ y, p(y)^q`. -/
theorem renyi_q_disintegration {κ γ : Type*} [Fintype κ] [Fintype γ]
    {p : κ × γ → ℝ} (hp : ∀ y, 0 ≤ p y) {q : ℝ} (hq : 0 < q) :
    let ν : κ → ℝ := fun x => ∑ c : γ, p (x, c)
    let μ : κ → γ → ℝ := fun x c => p (x, c) / ν x
    ∑ x : κ, (ν x) ^ q * ∑ c : γ, (μ x c) ^ q = ∑ y : κ × γ, (p y) ^ q := by
  intro ν μ
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hν_nn : 0 ≤ ν x := Finset.sum_nonneg fun c _ => hp (x, c)
  by_cases hν : ν x = 0
  · have hzero : ∀ c : γ, p (x, c) = 0 := fun c =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun c' _ => hp (x, c'))).mp hν c (Finset.mem_univ c)
    simp [hν, hzero, Real.zero_rpow hq.ne']
  · have hν_pos : 0 < ν x := lt_of_le_of_ne hν_nn (Ne.symm hν)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only [μ]
    rw [Real.div_rpow (hp (x, c)) hν_pos.le,
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos hν_pos q).ne']

/-- Superadditivity of `x ↦ x ^ q` on a finite sum for `q ≥ 1` and non-negative terms. -/
theorem sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {q : ℝ} (hq : 1 ≤ q) :
    ∑ i ∈ s, (f i) ^ q ≤ (∑ i ∈ s, f i) ^ q := by
  set S := ∑ i ∈ s, f i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg hf
  by_cases hS : S = 0
  · have hz : ∀ i ∈ s, f i = 0 := fun i hi =>
      (Finset.sum_eq_zero_iff_of_nonneg hf).mp hS i hi
    have hq0 : q ≠ 0 := by linarith
    simp only [hS, Real.zero_rpow hq0]
    exact (Finset.sum_eq_zero fun i hi => by simp [hz i hi, Real.zero_rpow hq0]).le
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS)
    have hstep : ∑ i ∈ s, (f i / S) ^ q ≤ ∑ i ∈ s, f i / S :=
      Finset.sum_le_sum fun i hi =>
        Real.rpow_le_self_of_le_one (div_nonneg (hf i hi) hS_pos.le)
          ((div_le_one hS_pos).mpr (Finset.single_le_sum hf hi)) hq
    have hsum1 : ∑ i ∈ s, f i / S = 1 := by
      rw [← Finset.sum_div]; exact div_self hS_pos.ne'
    have hpull : ∑ i ∈ s, (f i / S) ^ q = (∑ i ∈ s, (f i) ^ q) / S ^ q := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i hi => Real.div_rpow (hf i hi) hS_pos.le q
    rw [hsum1, hpull] at hstep
    exact (div_le_one (Real.rpow_pos_of_pos hS_pos q)).mp hstep

/-- **Exact pushforward monotonicity of Rényi-`q` energy** (`q ≥ 1`). -/
theorem renyi_q_pushforward_ge {W γ : Type*} [Fintype γ]
    (WI : Finset W) {π : W → ℝ} (hπ : ∀ w ∈ WI, 0 ≤ π w) (c : W → γ) {q : ℝ} (hq : 1 ≤ q) :
    ∑ w ∈ WI, (π w) ^ q ≤ ∑ g : γ, (∑ w ∈ WI.filter (fun w => c w = g), π w) ^ q := by
  calc ∑ w ∈ WI, (π w) ^ q
      = ∑ g : γ, ∑ w ∈ WI.filter (fun w => c w = g), (π w) ^ q := by
          rw [Finset.sum_fiberwise_of_maps_to (fun w _ => Finset.mem_univ (c w))]
    _ ≤ ∑ g : γ, (∑ w ∈ WI.filter (fun w => c w = g), π w) ^ q :=
          Finset.sum_le_sum fun g _ =>
            sum_rpow_le_rpow_sum _ (fun w hw => hπ w (Finset.mem_filter.mp hw).1) hq

/-- **Exact Mean-Sum Jensen Capacity Ceiling** (`carry_renyi_q_mean_sum_lower_bound`):
For `q > 1`, `0 < q0 < 1`, parent mass `νx > 0`, subset `WI` with conditional mass `lam > 0`,
exact mass `∑_{w ∈ WI} wProb w = νx * lam`, and mean sum `sBar`, the conditional carry law
satisfies `∑ g, (μI g)^q ≥ (((1 - q0)^b * q0^(sBar - b)) / (νx * lam))^(q - 1)`. -/
theorem carry_renyi_q_mean_sum_lower_bound {W γ : Type*} [Fintype γ]
    (WI : Finset W) (S : W → ℕ) (c : W → γ) {b : ℕ} {q q0 νx lam sBar : ℝ}
    (hq : 1 < q) (hq0 : 0 < q0) (hq1 : q0 < 1) (hνx : 0 < νx) (hlam : 0 < lam)
    (hSb : ∀ w ∈ WI, b ≤ S w)
    (hmass : ∑ w ∈ WI, (1 - q0) ^ b * q0 ^ (S w - b) = νx * lam)
    (hmean : (∑ w ∈ WI, ((1 - q0) ^ b * q0 ^ (S w - b)) * (S w : ℝ)) / (νx * lam) = sBar) :
    let wProb : W → ℝ := fun w => (1 - q0) ^ b * q0 ^ (S w - b)
    let μI : γ → ℝ := fun g => (∑ w ∈ WI.filter (fun w => c w = g), wProb w) / (νx * lam)
    (((1 - q0) ^ b * q0 ^ (sBar - (b : ℝ))) / (νx * lam)) ^ (q - 1) ≤ ∑ g : γ, (μI g) ^ q := by
  intro wProb μI
  have hden : 0 < νx * lam := mul_pos hνx hlam
  have hq1_pos : 0 < q - 1 := by linarith
  let p : W → ℝ := fun w => wProb w / (νx * lam)
  have hp_nn : ∀ w ∈ WI, 0 ≤ p w := fun w _ =>
    div_nonneg (mul_nonneg (pow_nonneg (by linarith) b) (pow_nonneg hq0.le _)) hden.le
  have hp_sum : ∑ w ∈ WI, p w = 1 := by
    dsimp only [p]; rw [← Finset.sum_div, hmass, div_self hden.ne']
  have hpush : ∑ w ∈ WI, (p w) ^ q ≤ ∑ g : γ, (μI g) ^ q := by
    have hμ_eq : ∀ g : γ, μI g = ∑ w ∈ WI.filter (fun w => c w = g), p w := fun g => by
      dsimp only [μI, p]; rw [Finset.sum_div]
    simp_rw [hμ_eq]
    exact renyi_q_pushforward_ge WI hp_nn c hq.le
  have hbase_pos : 0 < (1 - q0) ^ b / (νx * lam) := div_pos (pow_pos (by linarith) b) hden
  have hfactor : ∀ w ∈ WI, (p w) ^ q =
      ((1 - q0) ^ b / (νx * lam)) ^ (q - 1) *
        (p w * Real.exp ((q - 1) * Real.log q0 * ((S w : ℝ) - (b : ℝ)))) := by
    intro w hw
    have hpw_pos : 0 < p w := div_pos (mul_pos (pow_pos (by linarith) b) (pow_pos hq0 _)) hden
    have hsplit : (p w) ^ q = p w * (p w) ^ (q - 1) := by
      conv_lhs => rw [show q = 1 + (q - 1) by ring]
      rw [Real.rpow_add hpw_pos, Real.rpow_one]
    have hpow_exp : q0 ^ (S w - b) = Real.exp (Real.log q0 * ((S w : ℝ) - (b : ℝ))) := by
      have hsub : ((S w - b : ℕ) : ℝ) = (S w : ℝ) - (b : ℝ) := Nat.cast_sub (hSb w hw)
      rw [← hsub, ← Real.rpow_natCast q0 (S w - b), Real.rpow_def_of_pos hq0]
    have hpw_eq : p w = ((1 - q0) ^ b / (νx * lam)) * q0 ^ (S w - b) := by
      dsimp only [p, wProb]; ring
    rw [hsplit]
    conv_lhs => rhs; rw [hpw_eq]
    rw [Real.mul_rpow hbase_pos.le (pow_nonneg hq0.le _), hpow_exp, ← Real.exp_mul]
    rw [show Real.log q0 * ((S w : ℝ) - (b : ℝ)) * (q - 1) =
        (q - 1) * Real.log q0 * ((S w : ℝ) - (b : ℝ)) by ring]; ring
  have hjensen : Real.exp (∑ w ∈ WI, p w * ((q - 1) * Real.log q0 * ((S w : ℝ) - (b : ℝ)))) ≤
      ∑ w ∈ WI, p w * Real.exp ((q - 1) * Real.log q0 * ((S w : ℝ) - (b : ℝ))) :=
    convexOn_exp.map_sum_le hp_nn hp_sum (fun _ _ => Set.mem_univ _)
  have hmean_arg : ∑ w ∈ WI, p w * ((q - 1) * Real.log q0 * ((S w : ℝ) - (b : ℝ))) =
      (q - 1) * Real.log q0 * (sBar - (b : ℝ)) := by
    calc ∑ w ∈ WI, p w * ((q - 1) * Real.log q0 * ((S w : ℝ) - (b : ℝ)))
        = (q - 1) * Real.log q0 * ∑ w ∈ WI, p w * ((S w : ℝ) - (b : ℝ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = (q - 1) * Real.log q0 * ((∑ w ∈ WI, p w * (S w : ℝ)) - (∑ w ∈ WI, p w) * (b : ℝ)) := by
          congr 1; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = (q - 1) * Real.log q0 * (sBar - (b : ℝ)) := by
          rw [hp_sum, one_mul]; congr 2
          calc ∑ w ∈ WI, p w * (S w : ℝ)
              = (∑ w ∈ WI, wProb w * (S w : ℝ)) / (νx * lam) := by
                dsimp only [p]; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = sBar := hmean
  have hlhs_eq : (((1 - q0) ^ b * q0 ^ (sBar - (b : ℝ))) / (νx * lam)) ^ (q - 1) =
      ((1 - q0) ^ b / (νx * lam)) ^ (q - 1) *
        Real.exp ((q - 1) * Real.log q0 * (sBar - (b : ℝ))) := by
    rw [show ((1 - q0) ^ b * q0 ^ (sBar - (b : ℝ))) / (νx * lam) =
        ((1 - q0) ^ b / (νx * lam)) * q0 ^ (sBar - (b : ℝ)) by ring,
      Real.mul_rpow hbase_pos.le (Real.rpow_nonneg hq0.le _),
      Real.rpow_def_of_pos hq0, ← Real.exp_mul]
    congr 2; ring
  rw [hlhs_eq]
  rw [hmean_arg] at hjensen
  calc ((1 - q0) ^ b / (νx * lam)) ^ (q - 1) *
          Real.exp ((q - 1) * Real.log q0 * (sBar - (b : ℝ)))
      ≤ ((1 - q0) ^ b / (νx * lam)) ^ (q - 1) *
          ∑ w ∈ WI, p w * Real.exp ((q - 1) * Real.log q0 * ((S w : ℝ) - (b : ℝ))) :=
        mul_le_mul_of_nonneg_left hjensen (Real.rpow_nonneg hbase_pos.le _)
    _ = ∑ w ∈ WI, (p w) ^ q := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w hw => (hfactor w hw).symm
    _ ≤ ∑ g : γ, (μI g) ^ q := hpush

/-- **`S_top` corollary** of `carry_renyi_q_mean_sum_lower_bound`. -/
theorem carry_renyi_q_sTop_lower_bound {W γ : Type*} [Fintype γ]
    (WI : Finset W) (S : W → ℕ) (c : W → γ) {b : ℕ} {q q0 νx lam sTop : ℝ}
    (hq : 1 < q) (hq0 : 0 < q0) (hq1 : q0 < 1) (hνx : 0 < νx) (hlam : 0 < lam)
    (hSb : ∀ w ∈ WI, b ≤ S w) (hSTop : ∀ w ∈ WI, (S w : ℝ) ≤ sTop)
    (hmass : ∑ w ∈ WI, (1 - q0) ^ b * q0 ^ (S w - b) = νx * lam) :
    let wProb : W → ℝ := fun w => (1 - q0) ^ b * q0 ^ (S w - b)
    let μI : γ → ℝ := fun g => (∑ w ∈ WI.filter (fun w => c w = g), wProb w) / (νx * lam)
    (((1 - q0) ^ b * q0 ^ (sTop - (b : ℝ))) / (νx * lam)) ^ (q - 1) ≤ ∑ g : γ, (μI g) ^ q := by
  intro wProb μI
  set sBar := (∑ w ∈ WI, wProb w * (S w : ℝ)) / (νx * lam)
  have hden : 0 < νx * lam := mul_pos hνx hlam
  have hsBar_le : sBar ≤ sTop := by
    dsimp only [sBar]
    rw [div_le_iff₀ hden]
    calc ∑ w ∈ WI, wProb w * (S w : ℝ)
        ≤ ∑ w ∈ WI, wProb w * sTop :=
          Finset.sum_le_sum fun w hw =>
            mul_le_mul_of_nonneg_left (hSTop w hw)
              (mul_nonneg (pow_nonneg (by linarith) b) (pow_nonneg hq0.le _))
      _ = (∑ w ∈ WI, wProb w) * sTop := (Finset.sum_mul ..).symm
      _ = sTop * (νx * lam) := by rw [hmass]; ring
  have hq0_le : q0 ^ (sTop - (b : ℝ)) ≤ q0 ^ (sBar - (b : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (by linarith)
  have hbase : (((1 - q0) ^ b * q0 ^ (sTop - (b : ℝ))) / (νx * lam)) ^ (q - 1) ≤
      (((1 - q0) ^ b * q0 ^ (sBar - (b : ℝ))) / (νx * lam)) ^ (q - 1) :=
    Real.rpow_le_rpow
      (div_nonneg (mul_nonneg (pow_nonneg (by linarith) b) (Real.rpow_nonneg hq0.le _)) hden.le)
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hq0_le (pow_nonneg (by linarith) b)) hden.le)
      (by linarith)
  exact hbase.trans (carry_renyi_q_mean_sum_lower_bound WI S c hq hq0 hq1 hνx hlam hSb hmass rfl)

/-! ## 2. Exact Unwindowed Word `ℓ^q`-Energy & Windowed `q = 2` Slack Recovery -/

/-- Exact bridge between `(1 - q0)^q / (1 - q0^q)` and `SB #712`'s `renyiCap p α q`. -/
theorem geom_lq_factor_eq_renyiCap {p : ℕ} (hp : 2 ≤ p) {α q : ℝ} (hα : 0 < α) (hq : 1 < q) :
    let q0 := (2 : ℝ) ^ (-α)
    (1 - q0) ^ q / (1 - q0 ^ q) = (p : ℝ) ^ (-(q - 1) * renyiCap p α q) := by
  intro q0
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hlogp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < p))).ne'
  have hq0_pos : 0 < q0 := Real.rpow_pos_of_pos (by norm_num) (-α)
  have hq0_lt1 : q0 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1q0 : 0 < 1 - q0 := by linarith
  have hq0q_eq : q0 ^ q = (2 : ℝ) ^ (-α * q) := by
    dsimp only [q0]; exact (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (-α) q).symm
  have h1q0q : 0 < 1 - q0 ^ q :=
    sub_pos.mpr (Real.rpow_lt_one hq0_pos.le hq0_lt1 (by linarith))
  have hlhs_pos : 0 < (1 - q0) ^ q / (1 - q0 ^ q) := div_pos (Real.rpow_pos_of_pos h1q0 q) h1q0q
  rw [← Real.exp_log hlhs_pos, Real.rpow_def_of_pos hp_pos]
  congr 1
  rw [Real.log_div (Real.rpow_pos_of_pos h1q0 q).ne' h1q0q.ne', Real.log_rpow h1q0, hq0q_eq]
  unfold renyiCap
  have hq1 : q - 1 ≠ 0 := by linarith
  field_simp [hq1, hlogp]
  ring

/-- **Exact truncated word `ℓ^q`-energy formula:**
`∑_w (geomWordProb q0 K w)^q = (((1 - q0) / (1 - q0^K))^q * (1 - q0^(q * K)) / (1 - q0^q))^b`. -/
theorem unwindowed_word_renyi_eq {q0 q : ℝ} {K b : ℕ}
    (hq0 : 0 < q0) (hq1 : q0 < 1) (hq : 1 < q) (hK : 1 ≤ K) :
    ∑ w : Fin b → Fin K, (geomWordProb q0 K w) ^ q =
      (((1 - q0) / (1 - q0 ^ K)) ^ q * (1 - q0 ^ (q * (K : ℝ))) / (1 - q0 ^ q)) ^ b := by
  have hprod_rpow : ∀ (s : Finset (Fin b)) (f : Fin b → ℝ),
      (∀ i ∈ s, 0 ≤ f i) → (∏ i ∈ s, f i) ^ q = ∏ i ∈ s, (f i) ^ q := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp [Real.one_rpow]
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (hf a (Finset.mem_insert_self a s))
            (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
          ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
  have hstep : ∀ w : Fin b → Fin K,
      (geomWordProb q0 K w) ^ q = ∏ i : Fin b, (geomStepProb q0 K (w i)) ^ q := fun w => by
    rw [geomWordProb_eq_prod]
    exact hprod_rpow _ _ (fun i _ => geomStepProb_nonneg hq0 hq1 hK (w i))
  simp_rw [hstep]
  rw [← Fintype.prod_sum (fun _ k => (geomStepProb q0 K k) ^ q)]
  have hq0q_lt1 : q0 ^ q < 1 := Real.rpow_lt_one hq0.le hq1 (by linarith)
  have h1q0q_ne : 1 - q0 ^ q ≠ 0 := (sub_pos.mpr hq0q_lt1).ne'
  have hpowK : (q0 ^ q) ^ K = q0 ^ (q * (K : ℝ)) := by
    rw [← Real.rpow_natCast (q0 ^ q) K, ← Real.rpow_mul hq0.le]
  have hsingle : ∑ k : Fin K, (geomStepProb q0 K k) ^ q =
      ((1 - q0) / (1 - q0 ^ K)) ^ q * (1 - q0 ^ (q * (K : ℝ))) / (1 - q0 ^ q) := by
    have hc_nn : 0 ≤ (1 - q0) / (1 - q0 ^ K) :=
      div_nonneg (by linarith) (one_sub_pow_pos hq0 hq1 (by omega)).le
    have hterm : ∀ k : Fin K, (geomStepProb q0 K k) ^ q =
        (((1 - q0) / (1 - q0 ^ K)) ^ q / (1 - q0 ^ q)) * ((1 - q0 ^ q) * (q0 ^ q) ^ k.val) :=
      fun k => by
        unfold geomStepProb
        rw [Real.mul_rpow hc_nn (pow_nonneg hq0.le _)]
        have hp : (q0 ^ k.val) ^ q = (q0 ^ q) ^ k.val := by
          rw [← Real.rpow_natCast q0 k.val, ← Real.rpow_mul hq0.le, mul_comm,
            Real.rpow_mul hq0.le, Real.rpow_natCast]
        rw [hp]; field_simp [h1q0q_ne]
    calc ∑ k : Fin K, (geomStepProb q0 K k) ^ q
        = (((1 - q0) / (1 - q0 ^ K)) ^ q / (1 - q0 ^ q)) *
            ∑ k : Fin K, (1 - q0 ^ q) * (q0 ^ q) ^ k.val := by
          simp_rw [hterm]; rw [← Finset.mul_sum]
      _ = ((1 - q0) / (1 - q0 ^ K)) ^ q * (1 - q0 ^ (q * (K : ℝ))) / (1 - q0 ^ q) := by
          rw [geom_fin_sum_eq hq0q_lt1.ne K, hpowK]; ring
  simp [hsingle, div_pow]

/-- **Universal lower bound on truncated word `ℓ^q`-energy** against `SB #712`'s `renyiCap`:
for all `K ≥ 1, b ≥ 1, p ≥ 2, α > 0, q > 1`, `p^{-(q-1) s_q(p,α) b} ≤ ∑_w (geomWordProb w)^q`. -/
theorem unwindowed_word_renyi_lower_bound {p K b : ℕ} (hp : 2 ≤ p) {α q : ℝ}
    (hα : 0 < α) (hq : 1 < q) (hK : 1 ≤ K) :
    let q0 := (2 : ℝ) ^ (-α)
    ((p : ℝ) ^ (-(q - 1) * renyiCap p α q)) ^ b ≤
      ∑ w : Fin b → Fin K, (geomWordProb q0 K w) ^ q := by
  intro q0
  have hq0_pos : 0 < q0 := Real.rpow_pos_of_pos (by norm_num) (-α)
  have hq0_lt1 : q0 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  rw [unwindowed_word_renyi_eq hq0_pos hq0_lt1 hq hK, ← geom_lq_factor_eq_renyiCap hp hα hq]
  have h1q0 : 0 < 1 - q0 := by linarith
  have h1q0K : 0 < 1 - q0 ^ K := one_sub_pow_pos hq0_pos hq0_lt1 (by omega)
  have h1q0q : 0 < 1 - q0 ^ q := sub_pos.mpr (Real.rpow_lt_one hq0_pos.le hq0_lt1 (by linarith))
  have htrunc_ge1 : (1 - q0 ^ K) ^ q ≤ 1 - q0 ^ (q * (K : ℝ)) := by
    have h1 : (1 - q0 ^ K) ^ q ≤ 1 - q0 ^ K :=
      Real.rpow_le_self_of_le_one h1q0K.le (by linarith [pow_pos hq0_pos K]) hq.le
    have h2 : q0 ^ (q * (K : ℝ)) ≤ q0 ^ K := by
      rw [← Real.rpow_natCast q0 K]
      exact Real.rpow_le_rpow_of_exponent_ge hq0_pos hq0_lt1.le (by nlinarith [Nat.cast_nonneg (α := ℝ) K])
    linarith
  refine pow_le_pow_left₀ (div_nonneg (Real.rpow_nonneg h1q0.le q) h1q0q.le) ?_ b
  rw [Real.div_rpow h1q0.le h1q0K.le]
  calc (1 - q0) ^ q / (1 - q0 ^ q)
      = (1 - q0) ^ q / (1 - q0 ^ q) * 1 := (mul_one _).symm
    _ ≤ (1 - q0) ^ q / (1 - q0 ^ q) * ((1 - q0 ^ (q * (K : ℝ))) / (1 - q0 ^ K) ^ q) :=
        mul_le_mul_of_nonneg_left
          ((one_le_div (Real.rpow_pos_of_pos h1q0K q)).mpr htrunc_ge1)
          (div_nonneg (Real.rpow_nonneg h1q0.le q) h1q0q.le)
    _ = (1 - q0) ^ q / (1 - q0 ^ K) ^ q * (1 - q0 ^ (q * (K : ℝ))) / (1 - q0 ^ q) := by ring

/-- **Windowed `q = 2` Slack Recovery at `p = 3, α = 1`:**
While unwindowed `renyiCap 3 1 2 = 1` (zero `L^2` slack), excising short-sum hot-pole words
to keep `2b - J ≤ S_w` yields `∑ (2^{-S_w})^2 ≤ 2^J * (1/4)^b = 2^J * 3^{-(log_3 4) b}`
with exact positive exponential slack `log_3 4 - 1 > 0`! -/
theorem windowed_q2_slack_recovery (K b : ℕ) (hK : 1 ≤ K) (J : ℝ) :
    ∑ w ∈ Finset.univ.filter (fun w : Fin b → Fin K => 2 * (b : ℝ) - J ≤ (wordSum w : ℝ)),
      ((2 : ℝ) ^ (-(wordSum w : ℝ))) ^ 2 ≤ (2 : ℝ) ^ J * (1 / 4 : ℝ) ^ b ∧
    (1 / 4 : ℝ) ^ b = (3 : ℝ) ^ (-(Real.log 4 / Real.log 3) * (b : ℝ)) ∧
    1 < Real.log 4 / Real.log 3 := by
  have hwt_sum_le : ∑ w : Fin b → Fin K, (2 : ℝ) ^ (-(wordSum w : ℝ)) ≤ 1 := by
    have heq : ∀ w : Fin b → Fin K,
        (2 : ℝ) ^ (-(wordSum w : ℝ)) =
          (1 - (1 / 2 : ℝ) ^ K) ^ b * geomWordProb (1 / 2 : ℝ) K w := fun w => by
      unfold geomWordProb
      have h1 : (1 - (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ) ^ K) * (1 - (1 / 2 : ℝ) ^ K) = (1 / 2 : ℝ) := by
        have hne : 1 - (1 / 2 : ℝ) ^ K ≠ 0 :=
          (one_sub_pow_pos (by norm_num) (by norm_num) (by omega)).ne'
        field_simp [hne]; norm_num
      have hsum : (wordSum w : ℝ) = (b : ℝ) + ((wordSum w - b : ℕ) : ℝ) := by
        exact_mod_cast (Nat.add_sub_of_le (wordSum_ge_b w)).symm
      calc (2 : ℝ) ^ (-(wordSum w : ℝ))
          = (1 / 2 : ℝ) ^ b * (1 / 2 : ℝ) ^ (wordSum w - b) := by
            rw [hsum, neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
              Real.rpow_natCast, Real.rpow_natCast, one_div_pow, one_div_pow]
            ring
        _ = ((1 - (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ) ^ K) * (1 - (1 / 2 : ℝ) ^ K)) ^ b *
              (1 / 2 : ℝ) ^ (wordSum w - b) := by rw [h1]
        _ = (1 - (1 / 2 : ℝ) ^ K) ^ b *
              (((1 - (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ) ^ K)) ^ b * (1 / 2 : ℝ) ^ (wordSum w - b)) := by
            rw [mul_pow]; ring
    simp_rw [heq, ← Finset.mul_sum,
      geomWordProb_sum_eq_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hK,
      mul_one]
    exact pow_le_one₀ (one_sub_pow_pos (by norm_num) (by norm_num) (by omega)).le
      (by linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) K])
  refine ⟨?_, ?_, ?_⟩
  · calc ∑ w ∈ Finset.univ.filter (fun w : Fin b → Fin K => 2 * (b : ℝ) - J ≤ (wordSum w : ℝ)),
            ((2 : ℝ) ^ (-(wordSum w : ℝ))) ^ 2
        ≤ ∑ w ∈ Finset.univ.filter (fun w : Fin b → Fin K => 2 * (b : ℝ) - J ≤ (wordSum w : ℝ)),
            ((2 : ℝ) ^ J * (1 / 4 : ℝ) ^ b) * (2 : ℝ) ^ (-(wordSum w : ℝ)) :=
          Finset.sum_le_sum fun w hw => by
            have hge := (Finset.mem_filter.mp hw).2
            have hpt : (2 : ℝ) ^ (-(wordSum w : ℝ)) ≤ (2 : ℝ) ^ J * (1 / 4 : ℝ) ^ b := by
              have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
                (show -(wordSum w : ℝ) ≤ J + -(2 * (b : ℝ)) by linarith)
              rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at h1
              have h2 : (2 : ℝ) ^ (-(2 * (b : ℝ))) = (1 / 4 : ℝ) ^ b := by
                rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
                  show (2 * (b : ℝ)) = ((2 * b : ℕ) : ℝ) by push_cast; ring,
                  Real.rpow_natCast, pow_mul]
                norm_num [one_div_pow]
              rwa [h2] at h1
            rw [sq]; exact mul_le_mul_of_nonneg_right hpt (Real.rpow_nonneg (by norm_num) _)
      _ = ((2 : ℝ) ^ J * (1 / 4 : ℝ) ^ b) *
            ∑ w ∈ Finset.univ.filter (fun w : Fin b → Fin K => 2 * (b : ℝ) - J ≤ (wordSum w : ℝ)),
              (2 : ℝ) ^ (-(wordSum w : ℝ)) := (Finset.mul_sum ..).symm
      _ ≤ ((2 : ℝ) ^ J * (1 / 4 : ℝ) ^ b) * 1 :=
          mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => Real.rpow_nonneg (by norm_num) _).trans hwt_sum_le)
            (mul_nonneg (Real.rpow_nonneg (by norm_num) J) (pow_nonneg (by norm_num) b))
      _ = (2 : ℝ) ^ J * (1 / 4 : ℝ) ^ b := mul_one _
  · have hlog3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
      show Real.log 3 * (-(Real.log 4 / Real.log 3) * (b : ℝ)) = (b : ℝ) * (-Real.log 4) by
        field_simp [hlog3],
      Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    norm_num
  · rw [one_lt_div (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)

/-! ## 3. Exact `T0` Two-Map `L^q` Recursion on `SB #710`/`#711`/`#712` `syrNu` & Phase Dichotomy -/

/-- Injectivity of `syrNextLift p l : (ZMod (p ^ (l + 1)))ˣ → (ZMod (p ^ (l + 2)))ˣ`. -/
lemma syrNextLift_injective (p : ℕ) [Fact p.Prime] (l : ℕ) :
    Function.Injective (syrNextLift p l) := by
  intro v₁ v₂ h
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hlt : ∀ v : (ZMod (p ^ (l + 1)))ˣ, p * v.val.val + 1 < p ^ (l + 2) := fun v => by
    have hv : v.val.val + 1 ≤ p ^ (l + 1) := v.val.val_lt
    have : p ^ (l + 2) = p * p ^ (l + 1) := by ring
    nlinarith
  have hval := congrArg (fun u : (ZMod (p ^ (l + 2)))ˣ => (u : ZMod (p ^ (l + 2))).val) h
  change (((p * v₁.val.val + 1 : ℕ) : ZMod (p ^ (l + 2)))).val =
    (((p * v₂.val.val + 1 : ℕ) : ZMod (p ^ (l + 2)))).val at hval
  rw [ZMod.val_natCast_of_lt (hlt v₁), ZMod.val_natCast_of_lt (hlt v₂)] at hval
  have hv_eq : v₁.val.val = v₂.val.val := by
    have : p * v₁.val.val = p * v₂.val.val := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  exact Units.ext (ZMod.val_injective (p ^ (l + 1)) hv_eq)

/-- **Exact `T0` two-map `L^q` recursion on `SB #710`/`#711`/`#712` `syrNu` (`q ∈ (1, 2]`):**
`(1 - q0^q) ∑_y syrNu(l+1, y)^q ≤ (1 - q0)^q ∑_v syrNu(l, v)^q + q q0^{q-1} (1 - q0) ∑_y syrNu(l+1, y)^{q-1} lift(y)`. -/
theorem syrNu_twomap_lq_ineq (p : ℕ) [Fact p.Prime] {hp2 : p ≠ 2} {q0 q : ℝ}
    (hq0 : 0 < q0) (hq1 : q0 < 1) (hq_lo : 1 < q) (hq_hi : q ≤ 2) (l : ℕ) :
    let liftTerm : (ZMod (p ^ (l + 2)))ˣ → ℝ := fun y =>
      ∑ v : (ZMod (p ^ (l + 1)))ˣ, if y = syrNextLift p l v then syrNu p hp2 q0 l v else 0
    (1 - q0 ^ q) * ∑ y : (ZMod (p ^ (l + 2)))ˣ, (syrNu p hp2 q0 (l + 1) y) ^ q ≤
      (1 - q0) ^ q * ∑ v : (ZMod (p ^ (l + 1)))ˣ, (syrNu p hp2 q0 l v) ^ q +
      q * q0 ^ (q - 1) * (1 - q0) *
        ∑ y : (ZMod (p ^ (l + 2)))ˣ, (syrNu p hp2 q0 (l + 1) y) ^ (q - 1) * liftTerm y := by
  intro liftTerm
  have hpt : ∀ y : (ZMod (p ^ (l + 2)))ˣ,
      (syrNu p hp2 q0 (l + 1) ((twoUnit p (l + 2) hp2)⁻¹ * y)) ^ q ≤
        q0 ^ q * (syrNu p hp2 q0 (l + 1) y) ^ q +
        (1 - q0) ^ q * (liftTerm y) ^ q +
        q * q0 ^ (q - 1) * (1 - q0) * (syrNu p hp2 q0 (l + 1) y) ^ (q - 1) * liftTerm y := by
    intro y
    have hhalv := syrNu_halving_eq p (hp2 := hp2) hq0 hq1 l y
    have hpull : ∑ v : (ZMod (p ^ (l + 1)))ˣ,
        (if y = syrNextLift p l v then (1 - q0) * syrNu p hp2 q0 l v else 0) =
        (1 - q0) * liftTerm y := by
      dsimp only [liftTerm]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [hpull] at hhalv
    have hu_nn : 0 ≤ q0 * syrNu p hp2 q0 (l + 1) y :=
      mul_nonneg hq0.le (syrNu_nonneg p hq0 hq1 (l + 1) y)
    have hl_nn : 0 ≤ liftTerm y := Finset.sum_nonneg fun v _ => by
      split_ifs; exact syrNu_nonneg p hq0 hq1 l v; exact le_rfl
    have hv_nn : 0 ≤ (1 - q0) * liftTerm y := mul_nonneg (by linarith) hl_nn
    rw [hhalv]
    refine (rpow_add_le_of_one_lt_le_two hu_nn hv_nn hq_lo hq_hi).trans_eq ?_
    rw [Real.mul_rpow hq0.le (syrNu_nonneg p hq0 hq1 (l + 1) y),
      Real.mul_rpow (by linarith : 0 ≤ 1 - q0) hl_nn,
      Real.mul_rpow hq0.le (syrNu_nonneg p hq0 hq1 (l + 1) y)]
    ring
  have hsum_le := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpt y
  have hlhs_reindex : ∑ y : (ZMod (p ^ (l + 2)))ˣ,
      (syrNu p hp2 q0 (l + 1) ((twoUnit p (l + 2) hp2)⁻¹ * y)) ^ q =
      ∑ y : (ZMod (p ^ (l + 2)))ˣ, (syrNu p hp2 q0 (l + 1) y) ^ q :=
    Fintype.sum_equiv (Equiv.mulLeft (twoUnit p (l + 2) hp2)⁻¹) _ _ (fun _ => rfl)
  have hlift_sum : ∑ y : (ZMod (p ^ (l + 2)))ˣ, (liftTerm y) ^ q =
      ∑ v : (ZMod (p ^ (l + 1)))ˣ, (syrNu p hp2 q0 l v) ^ q := by
    have hpow : ∀ y : (ZMod (p ^ (l + 2)))ˣ, (liftTerm y) ^ q =
        ∑ v : (ZMod (p ^ (l + 1)))ˣ,
          if y = syrNextLift p l v then (syrNu p hp2 q0 l v) ^ q else 0 := by
      intro y
      by_cases hex : ∃ v₀ : (ZMod (p ^ (l + 1)))ˣ, y = syrNextLift p l v₀
      · rcases hex with ⟨v₀, hv₀⟩
        have huniq : ∀ v : (ZMod (p ^ (l + 1)))ˣ, y = syrNextLift p l v ↔ v = v₀ := fun v =>
          ⟨fun h => syrNextLift_injective p l (h.symm.trans hv₀), fun h => by rw [h, hv₀]⟩
        simp [liftTerm, huniq]
      · push Not at hex
        simp [liftTerm, hex, Real.zero_rpow (by linarith : q ≠ 0)]
    simp_rw [hpow]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => by simp
  rw [hlhs_reindex, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hlift_sum] at hsum_le
  have hcross : ∑ y : (ZMod (p ^ (l + 2)))ˣ,
      q * q0 ^ (q - 1) * (1 - q0) * (syrNu p hp2 q0 (l + 1) y) ^ (q - 1) * liftTerm y =
      q * q0 ^ (q - 1) * (1 - q0) *
        ∑ y : (ZMod (p ^ (l + 2)))ˣ, (syrNu p hp2 q0 (l + 1) y) ^ (q - 1) * liftTerm y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hcross] at hsum_le
  linarith

/-- **Exact leading-coefficient phase dichotomy:**
`p^(q - 1) * ((1 - q0)^q / (1 - q0^q)) < 1 ↔ 1 < renyiCap p α q` (`q0 = 2^{-α}`). -/
theorem twomap_lq_leading_lt_one_iff {p : ℕ} (hp : 2 ≤ p) {α q : ℝ} (hα : 0 < α) (hq : 1 < q) :
    let q0 := (2 : ℝ) ^ (-α)
    (p : ℝ) ^ (q - 1) * ((1 - q0) ^ q / (1 - q0 ^ q)) < 1 ↔ 1 < renyiCap p α q := by
  intro q0
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hfac : 0 < Real.log p * (q - 1) :=
    mul_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < p))) (by linarith)
  rw [geom_lq_factor_eq_renyiCap hp hα hq, ← Real.rpow_add hp_pos, Real.rpow_def_of_pos hp_pos,
    Real.exp_lt_one_iff,
    show Real.log p * (q - 1 + -(q - 1) * renyiCap p α q) =
      Real.log p * (q - 1) * (1 - renyiCap p α q) by ring]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

theorem twomap_lq_leading_eq_one_iff {p : ℕ} (hp : 2 ≤ p) {α q : ℝ} (hα : 0 < α) (hq : 1 < q) :
    let q0 := (2 : ℝ) ^ (-α)
    (p : ℝ) ^ (q - 1) * ((1 - q0) ^ q / (1 - q0 ^ q)) = 1 ↔ renyiCap p α q = 1 := by
  intro q0
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hfac : Real.log p * (q - 1) ≠ 0 :=
    (mul_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < p))) (by linarith)).ne'
  rw [geom_lq_factor_eq_renyiCap hp hα hq, ← Real.rpow_add hp_pos, Real.rpow_def_of_pos hp_pos,
    Real.exp_eq_one_iff,
    show Real.log p * (q - 1 + -(q - 1) * renyiCap p α q) =
      Real.log p * (q - 1) * (1 - renyiCap p α q) by ring,
    mul_eq_zero, or_iff_right hfac, sub_eq_zero, eq_comm]

/-- **Four-regime phase discrimination of the two-map `L^q` leading coefficient:**
1. `(3, 1, 3/2)`: `< 1` (unfrozen, positive `L^{3/2}` slack),
2. `(3, 1, 2)`: `= 1` (exact `L^2` boundary),
3. `(3, 2, 3/2)`: `= 9/7 > 1` (frozen control),
4. `(5, 1, 3/2)`: `> 1` (frozen control). -/
theorem twomap_lq_four_regime_discrimination :
    let c (p : ℕ) (α q : ℝ) :=
      let q0 := (2 : ℝ) ^ (-α)
      (p : ℝ) ^ (q - 1) * ((1 - q0) ^ q / (1 - q0 ^ q))
    c 3 1 (3 / 2) < 1 ∧ c 3 1 2 = 1 ∧ c 3 2 (3 / 2) = 9 / 7 ∧ 1 < c 3 2 (3 / 2) ∧
    1 < c 5 1 (3 / 2) := by
  intro c
  have h2_32 : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have h2_32_pos : 0 < (2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hsqrt3_sq : ((3 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hsqrt3_pos : 0 < (3 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hsqrt5_sq : ((5 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
  have hsqrt5_pos : 0 < (5 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hden_eq : (1 - (2 : ℝ) ^ (-(1 : ℝ))) ^ (3 / 2 : ℝ) /
      (1 - ((2 : ℝ) ^ (-(1 : ℝ))) ^ (3 / 2 : ℝ)) = 1 / ((2 : ℝ) ^ (3 / 2 : ℝ) - 1) := by
    have hq : (2 : ℝ) ^ (-(1 : ℝ)) = (2 : ℝ)⁻¹ := by norm_num
    rw [hq, show (1 - (2 : ℝ)⁻¹ : ℝ) = (2 : ℝ)⁻¹ by norm_num,
      Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
      show (1 - ((2 : ℝ) ^ (3 / 2 : ℝ))⁻¹) = ((2 : ℝ) ^ (3 / 2 : ℝ) - 1) / (2 : ℝ) ^ (3 / 2 : ℝ) by
        field_simp [h2_32_pos.ne']]
    field_simp [h2_32_pos.ne']
  have h2_32_gt1 : 1 < (2 : ℝ) ^ (3 / 2 : ℝ) := by nlinarith
  have hc32 : c 3 2 (3 / 2) = 9 / 7 := by
    dsimp only [c]
    have h1 : (2 : ℝ) ^ (-(2 : ℝ)) = (1 / 4 : ℝ) := by norm_num
    rw [h1, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
      show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num,
      show (3 / 4 : ℝ) ^ (3 / 2 : ℝ) = (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ (1 / 2 : ℝ) by
        conv_lhs => rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 4), Real.rpow_one],
      show (1 / 4 : ℝ) ^ (3 / 2 : ℝ) = 1 / 8 by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        norm_num]
    have hmul : (3 : ℝ) ^ (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ (1 / 2 : ℝ) = 3 / 2 := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 3 / 4),
        show (3 : ℝ) * (3 / 4) = (3 / 2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      norm_num
    have : (3 : ℝ) ^ (1 / 2 : ℝ) * ((3 / 4 : ℝ) * (3 / 4 : ℝ) ^ (1 / 2 : ℝ) / (1 - 1 / 8)) =
        ((3 : ℝ) ^ (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ (1 / 2 : ℝ)) * (3 / 4) / (7 / 8) := by ring
    push_cast; rw [this, hmul]; norm_num
  refine ⟨?_, ?_, hc32, by linarith, ?_⟩
  · dsimp only [c]; push_cast
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, hden_eq, mul_one_div,
      div_lt_one (by linarith)]
    have h2_32_gt : (28 / 10 : ℝ) < (2 : ℝ) ^ (3 / 2 : ℝ) := by nlinarith
    have hsqrt3_lt : (3 : ℝ) ^ (1 / 2 : ℝ) < 18 / 10 := by nlinarith
    linarith
  · dsimp only [c]; norm_num
  · dsimp only [c]; push_cast
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, hden_eq, mul_one_div,
      one_lt_div (by linarith)]
    have h2_32_lt : (2 : ℝ) ^ (3 / 2 : ℝ) < 3 := by nlinarith
    have hsqrt5_gt : 2 < (5 : ℝ) ^ (1 / 2 : ℝ) := by nlinarith
    linarith

/-! ## 4. Non-Vacuity Witnesses (`example : ∃ ...`) -/

/-- Non-vacuity witness for exact conditional exponential tilting & Chernoff bound
on `Fin 2 → Fin 3` (`q0 = 1/2`, `t = 1/4`, full fibre `F = Finset.univ`). -/
example :
    ∃ (q0 t : ℝ) (F : Finset (Fin 2 → Fin 3)),
      0 < q0 ∧ q0 < 1 ∧ 0 < t ∧ q0 * Real.exp t < 1 ∧ 0 < fibreProb q0 3 F ∧
      condWordExpTilt q0 3 F t =
        truncNegBinMGF q0 3 2 t * (fibreProb (q0 * Real.exp t) 3 F / fibreProb q0 3 F) := by
  have hqt : (1 / 2 : ℝ) * Real.exp (1 / 4 : ℝ) < 1 := by
    have h1 := Real.exp_bound' (x := (1 / 4 : ℝ)) (n := 2) (by norm_num) (by norm_num) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h1
    linarith
  have hF : 0 < fibreProb (1 / 2 : ℝ) 3 (Finset.univ : Finset (Fin 2 → Fin 3)) := by
    unfold fibreProb
    rw [geomWordProb_sum_eq_one (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  exact ⟨1 / 2, 1 / 4, Finset.univ, by norm_num, by norm_num, by norm_num, hqt, hF,
    condWordExpTilt_eq_mgf_ratio (by norm_num) (by norm_num) hqt (by norm_num) Finset.univ⟩

/-- Non-vacuity witness for `typical_parent_window_concentration_W` and `geomWord_wordSum_var_le_two_b`
at `b = 2, K = 2, q0 = 1/2`. -/
example :
    0 < globalVar (geomWordProb (1 / 2 : ℝ) 2) (fun w : Fin 2 → Fin 2 => (wordSum w : ℝ)) ∧
    globalVar (geomWordProb (1 / 2 : ℝ) 2) (fun w : Fin 2 → Fin 2 => (wordSum w : ℝ)) ≤ 4 := by
  have hup := geomWord_wordSum_var_le_two_b (K := 2) (b := 2) (by norm_num)
  refine ⟨?_, by linarith⟩
  set m := globalMean (geomWordProb (1 / 2 : ℝ) 2) (fun w' : Fin 2 → Fin 2 => (wordSum w' : ℝ))
  have hnn : ∀ w : Fin 2 → Fin 2, 0 ≤ geomWordProb (1 / 2 : ℝ) 2 w * ((wordSum w : ℝ) - m) ^ 2 :=
    fun w => mul_nonneg (geomWordProb_nonneg (by norm_num) (by norm_num) (by norm_num) w) (sq_nonneg _)
  let w0 : Fin 2 → Fin 2 := fun _ => ⟨0, by norm_num⟩
  let w1 : Fin 2 → Fin 2 := fun _ => ⟨1, by norm_num⟩
  have hw0 : wordSum w0 = 2 := by decide
  have hw1 : wordSum w1 = 4 := by decide
  have hne : (2 - m) ≠ 0 ∨ (4 - m) ≠ 0 := by by_contra h; push Not at h; linarith
  rcases hne with h0 | h1
  · exact lt_of_lt_of_le
      (mul_pos (geomWordProb_pos (by norm_num) (by norm_num) (by norm_num) w0)
        (by rw [hw0]; exact sq_pos_of_ne_zero (by push_cast; exact h0)))
      (Finset.single_le_sum (fun w _ => hnn w) (Finset.mem_univ w0))
  · exact lt_of_lt_of_le
      (mul_pos (geomWordProb_pos (by norm_num) (by norm_num) (by norm_num) w1)
        (by rw [hw1]; exact sq_pos_of_ne_zero (by push_cast; exact h1)))
      (Finset.single_le_sum (fun w _ => hnn w) (Finset.mem_univ w1))

/-- Non-vacuity witness for `syrNu_twomap_lq_ineq` at `p = 3, q0 = 1/2, q = 3/2, l = 0`. -/
example :
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ∃ (liftTerm : (ZMod (3 ^ 2))ˣ → ℝ),
      (1 - (1 / 2 : ℝ) ^ (3 / 2 : ℝ)) *
          ∑ y : (ZMod (3 ^ 2))ˣ, (syrNu 3 (by decide) (1 / 2) 1 y) ^ (3 / 2 : ℝ) ≤
        (1 - (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) *
          ∑ v : (ZMod (3 ^ 1))ˣ, (syrNu 3 (by decide) (1 / 2) 0 v) ^ (3 / 2 : ℝ) +
        (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ ((3 / 2 : ℝ) - 1) * (1 - (1 / 2 : ℝ)) *
          ∑ y : (ZMod (3 ^ 2))ˣ, (syrNu 3 (by decide) (1 / 2) 1 y) ^ ((3 / 2 : ℝ) - 1) * liftTerm y := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨_, syrNu_twomap_lq_ineq 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0⟩

/-! ## 5. Principal Theorem (`SB #713`) -/

/-- **Principal Theorem (`SB #713`, `KrasikovConditionalSumTiltingAndCarryCapacityCore`):**
Unconditional, non-closing Side-A Stage 2 `T0` + `T1` synthesis
(`collatz_conjecture_closed = false`; strictly zero circular `(CE) ⇒ Q1` bridges) packaging:
1. Exact conditional exponential-tilting MGF identity & upper/lower Chernoff tail bounds
   (`condWordExpTilt_eq_mgf_ratio`, `condWordSum_chernoff_upper`, `condWordSum_chernoff_lower`),
2. Exact Law of Total Variance, truncated-geometric `Var(S_b) ≤ 2 b` at `q0 = 1/2`, and
   unconditional typical-parent window concentration `(W)` (`typical_parent_window_concentration_W`),
3. Sharp concave-derivative two-map `L^q` inequality (`rpow_add_le_of_one_lt_le_two`, `q ∈ (1, 2]`),
4. Exact carry Rényi-`q` disintegration, pushforward monotonicity, and mean-sum Jensen ceiling
   (`renyi_q_disintegration`, `renyi_q_pushforward_ge`, `carry_renyi_q_mean_sum_lower_bound`),
5. Exact unwindowed word `ℓ^q`-energy lower bound vs. `SB #712` `renyiCap` & windowed `q = 2`
   slack recovery at `p = 3, α = 1` (`2^J * (1/4)^b`, `log_3 4 > 1`),
6. Exact two-map `L^q` recursion on `syrNu` (`syrNu_twomap_lq_ineq`), leading-coefficient phase
   dichotomy (`twomap_lq_leading_lt_one_iff`), and four-regime discrimination
   (`(3, 1, 3/2) < 1`, `(3, 1, 2) = 1`, `(3, 2, 3/2) = 9/7 > 1`, `(5, 1, 3/2) > 1`), and
7. `SB #677` zero-carry Dirac and disjoint-support contrast. -/
theorem krasikov_conditional_sum_tilting_and_carry_capacity_core :
    (∀ (q0 t : ℝ) (K b : ℕ) (F : Finset (Fin b → Fin K)),
      0 < q0 → q0 < 1 → q0 * Real.exp t < 1 → 1 ≤ K →
      condWordExpTilt q0 K F t =
        truncNegBinMGF q0 K b t * (fibreProb (q0 * Real.exp t) K F / fibreProb q0 K F)) ∧
    (∀ (K b : ℕ), 1 ≤ K →
      globalVar (geomWordProb (1 / 2 : ℝ) K) (fun w : Fin b → Fin K => (wordSum w : ℝ)) ≤
        2 * (b : ℝ)) ∧
    (∀ (u v q : ℝ), 0 ≤ u → 0 ≤ v → 1 < q → q ≤ 2 →
      (u + v) ^ q ≤ u ^ q + v ^ q + q * u ^ (q - 1) * v) ∧
    (∀ (p K b : ℕ), 2 ≤ p → 1 ≤ K → ∀ (α q : ℝ), 0 < α → 1 < q →
      ((p : ℝ) ^ (-(q - 1) * renyiCap p α q)) ^ b ≤
        ∑ w : Fin b → Fin K, (geomWordProb ((2 : ℝ) ^ (-α)) K w) ^ q) ∧
    (∀ (K b : ℕ), 1 ≤ K → ∀ (J : ℝ),
      ∑ w ∈ Finset.univ.filter (fun w : Fin b → Fin K => 2 * (b : ℝ) - J ≤ (wordSum w : ℝ)),
        ((2 : ℝ) ^ (-(wordSum w : ℝ))) ^ 2 ≤ (2 : ℝ) ^ J * (1 / 4 : ℝ) ^ b ∧
      1 < Real.log 4 / Real.log 3) ∧
    (∀ (p : ℕ), 2 ≤ p → ∀ (α q : ℝ), 0 < α → 1 < q →
      ((p : ℝ) ^ (q - 1) *
          ((1 - (2 : ℝ) ^ (-α)) ^ q / (1 - ((2 : ℝ) ^ (-α)) ^ q)) < 1 ↔
        1 < renyiCap p α q)) ∧
    (let c (p : ℕ) (α q : ℝ) :=
      let q0 := (2 : ℝ) ^ (-α)
      (p : ℝ) ^ (q - 1) * ((1 - q0) ^ q / (1 - q0 ^ q))
     c 3 1 (3 / 2) < 1 ∧ c 3 1 2 = 1 ∧ c 3 2 (3 / 2) = 9 / 7 ∧ 1 < c 5 1 (3 / 2)) ∧
    (∀ (p d0 k : ℕ) (hp : 2 ≤ p) (w : Fin p → Fin p → ℝ) (π : Fin p → ℝ),
      (∀ a d, 0 < w a d) → (∀ a, ∑ d : Fin p, w a d = 1) → (∀ d, 0 < π d) →
      let _ : Nonempty (Fin (p ^ (d0 + 1))) := ⟨⟨0, pow_pos (by omega) _⟩⟩
      let _ : Nonempty (Fin (p ^ (d0 + k + 2))) := ⟨⟨0, pow_pos (by omega) _⟩⟩
      let νd := treeShiftNu p (by omega) w π d0
      let νM := treeShiftNu p (by omega) w π (d0 + k + 1)
      let r := fun a y => treeShiftR p (by omega) w d0 a (k + 1) y
      sigma2Sq νd νM r = 1 ∧ doeblinFloor νM r = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q0 t K b F hq0 hq1 hqt hK; exact condWordExpTilt_eq_mgf_ratio hq0 hq1 hqt hK F
  · intro K b hK; exact geomWord_wordSum_var_le_two_b hK
  · intro u v q hu hv hq1 hq2; exact rpow_add_le_of_one_lt_le_two hu hv hq1 hq2
  · intro p K b hp hK α q hα hq; exact unwindowed_word_renyi_lower_bound hp hα hq hK
  · intro K b hK J; exact ⟨(windowed_q2_slack_recovery K b hK J).1, (windowed_q2_slack_recovery K b hK J).2.2⟩
  · intro p hp α q hα hq; exact twomap_lq_leading_lt_one_iff hp hα hq
  · exact ⟨twomap_lq_four_regime_discrimination.1, twomap_lq_four_regime_discrimination.2.1,
      twomap_lq_four_regime_discrimination.2.2.1, twomap_lq_four_regime_discrimination.2.2.2.2⟩
  · intro p d0 k hp w π hw hrow hπ _ _ νd νM r
    have h := sb677_zero_carry_escape_fails (d0 := d0) (k := k) hp w π hw hrow hπ
    exact ⟨h.2.1, h.2.2.1⟩

end CollatzAnalytic.KrasikovConditionalSumTiltingAndCarryCapacityCore

/- APAF Bioinformatics | KrasikovConditionalSumTiltingAndCarryCapacityCore.lean | Approved | 2026-12-28 -/
