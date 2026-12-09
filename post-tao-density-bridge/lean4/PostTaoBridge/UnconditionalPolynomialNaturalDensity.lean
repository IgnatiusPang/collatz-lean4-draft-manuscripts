/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib
import PostTaoBridge.StationaryLpBucketBound
import PostTaoBridge.SuperOrliczStepDecay
import PostTaoBridge.SuperOrliczStationaryBound
import PostTaoBridge.GreenLpPolynomialBridge
import PostTaoBridge.OrliczGreenTauberianBridge

/-!
# Track A3: Unconditional Stationary `L^{q₁}` Bound & Polynomial Natural-Density Transfer

Combines `StationaryLpBucketBound.stationary_lp_poly_bound` (`O((s + 1)^2)` stationary `L^{p₁}` growth
for any `p₁ ∈ (1, 2)`), `SuperOrliczStepDecay.twisted_liftDiffC_l1_inv_pow_decay` (arbitrary-degree
polynomial `L¹` lift decay from `AllLevelTwistedFourierDecay` alone), Hölder `L¹`–`L^{p₁}` interpolation,
and finite-measure Minkowski telescoping to establish an **unconditional** uniform stationary `L^{q₁}`
moment bound (`1 < q₁ < 2`), then discharges `GreenLpPolynomialBridge` into unconditional polynomial
logarithmic-to-natural density transfer `O(δ^(1 - 1/p))` for every `p ∈ (1, 5/4)`:

1. **`stationary_lp_uniform_bound_of_twisted_fourier`:**
   Under `AllLevelTwistedFourierDecay` alone, for every `q₁ ∈ (1, 2)` there exists `C_stat > 0`
   such that `(1 / 3^s) ∑_{w : ZMod (3^s)} (3^s * π_s(w))^q₁ ≤ C_stat` for all `s ≥ 1`.
2. **`unconditional_polynomial_full_dyadic_shell_transfer_bound`:**
   Under `AllLevelTwistedFourierDecay` alone, for every `p ∈ (1, 5/4)` there exists `C_Green_p > 0`
   delivering full dyadic-shell decay `O(K^2 / 2^((K-v)/2000) + (C_Green_p + 1) * δ^(1 - 1/p) + 2^(-v))`
   for every monotone `g : ℕ → ℝ` and every arbitrary diverging threshold `f : ℕ → ℝ` via `monoNatEnvelope`.
-/

namespace PostTaoBridge.UnconditionalPolynomialNaturalDensity

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.SubcriticalLpGreenTauberianBridge
open PostTaoBridge.OrliczGreenTauberianBridge
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.PreExhaustionOrliczShellBridge
open PostTaoBridge.UnifiedSyracuseFrontierBridge
open PostTaoBridge.SliceLpRatioCancellation
open PostTaoBridge.GreenLpPolynomialBridge
open PostTaoBridge.SuperOrliczStepDecay
open PostTaoBridge.SuperOrliczStationaryBound
open PostTaoBridge.StationaryLpBucketBound

noncomputable section

theorem finset_lp_holder_interp_l1_lp {α : Type*} (J : Finset α) (hJ : J.Nonempty)
    (f : α → ℝ) (hf : ∀ x ∈ J, 0 ≤ f x) (q₁ p₁ M₁ M_p : ℝ)
    (hq1 : 1 < q₁) (hqp : q₁ < p₁) (hM1_pos : 0 < M₁) (hMp_pos : 0 < M_p)
    (h1 : (1 / (J.card : ℝ)) * ∑ x ∈ J, f x ≤ M₁)
    (hp : (1 / (J.card : ℝ)) * ∑ x ∈ J, (f x) ^ p₁ ≤ M_p ^ p₁) :
    ((1 / (J.card : ℝ)) * ∑ x ∈ J, (f x) ^ q₁) ^ (1 / q₁) ≤
      M_p ^ (p₁ * (q₁ - 1) / (q₁ * (p₁ - 1))) *
        M₁ ^ ((p₁ - q₁) / (q₁ * (p₁ - 1))) := by
  have hp1_gt1 : 1 < p₁ := hq1.trans hqp
  have hp1_pos : 0 < p₁ := by linarith
  have hq1_pos : 0 < q₁ := by linarith
  have hJ_pos : (0 : ℝ) < (J.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hJ
  let θ : ℝ := (q₁ - 1) / (p₁ - 1)
  have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1mθ : 1 - θ = (p₁ - q₁) / (p₁ - 1) := by
    dsimp [θ]; field_simp [show p₁ - 1 ≠ 0 by linarith]; ring
  let P : ℝ := M_p ^ p₁
  have hP_pos : 0 < P := Real.rpow_pos_of_pos hMp_pos p₁
  have hden_pos : 0 < P ^ θ * M₁ ^ (1 - θ) :=
    mul_pos (Real.rpow_pos_of_pos hP_pos θ) (Real.rpow_pos_of_pos hM1_pos (1 - θ))
  have hpt : ∀ x ∈ J,
      (f x) ^ q₁ / (P ^ θ * M₁ ^ (1 - θ)) ≤
        θ * ((f x) ^ p₁ / P) + (1 - θ) * (f x / M₁) := by
    intro x hx
    have hfx := hf x hx
    by_cases hfx0 : f x = 0
    · rw [hfx0, Real.zero_rpow hq1_pos.ne', zero_div, Real.zero_rpow hp1_pos.ne',
        zero_div, mul_zero, zero_div, mul_zero, add_zero]
    · have hfx_pos : 0 < f x := lt_of_le_of_ne hfx (Ne.symm hfx0)
      have h_young := sliceLp_rpow_weighted_young
        (div_nonneg (Real.rpow_nonneg hfx p₁) hP_pos.le)
        (div_nonneg hfx hM1_pos.le) hθ0 hθ1
      have hlhs : ((f x) ^ p₁ / P) ^ θ * (f x / M₁) ^ (1 - θ) =
          (f x) ^ q₁ / (P ^ θ * M₁ ^ (1 - θ)) := by
        rw [Real.div_rpow (Real.rpow_nonneg hfx p₁) hP_pos.le,
          Real.div_rpow hfx hM1_pos.le,
          ← Real.rpow_mul hfx p₁ θ]
        have hexp : p₁ * θ + (1 - θ) = q₁ := by
          dsimp [θ]; field_simp [show p₁ - 1 ≠ 0 by linarith]; ring
        calc ((f x) ^ (p₁ * θ) / P ^ θ) * ((f x) ^ (1 - θ) / M₁ ^ (1 - θ))
            = ((f x) ^ (p₁ * θ) * (f x) ^ (1 - θ)) / (P ^ θ * M₁ ^ (1 - θ)) := by ring
          _ = (f x) ^ (p₁ * θ + (1 - θ)) / (P ^ θ * M₁ ^ (1 - θ)) := by
                rw [← Real.rpow_add hfx_pos]
          _ = (f x) ^ q₁ / (P ^ θ * M₁ ^ (1 - θ)) := by rw [hexp]
      exact hlhs ▸ h_young
  have hsum_pt := Finset.sum_le_sum hpt
  have havg_div :
      ((1 / (J.card : ℝ)) * ∑ x ∈ J, (f x) ^ q₁) / (P ^ θ * M₁ ^ (1 - θ)) ≤ 1 := by
    have hL : ((1 / (J.card : ℝ)) * ∑ x ∈ J, (f x) ^ q₁) / (P ^ θ * M₁ ^ (1 - θ)) =
        (1 / (J.card : ℝ)) * ∑ x ∈ J, (f x) ^ q₁ / (P ^ θ * M₁ ^ (1 - θ)) := by
      rw [← Finset.sum_div]; ring
    have hR : (1 / (J.card : ℝ)) *
          ∑ x ∈ J, (θ * ((f x) ^ p₁ / P) + (1 - θ) * (f x / M₁)) =
        θ * (((1 / (J.card : ℝ)) * ∑ x ∈ J, (f x) ^ p₁) / P) +
          (1 - θ) * (((1 / (J.card : ℝ)) * ∑ x ∈ J, f x) / M₁) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.sum_div, ← Finset.sum_div]
      ring
    have hbd1 : ((1 / (J.card : ℝ)) * ∑ x ∈ J, (f x) ^ p₁) / P ≤ 1 :=
      (div_le_one hP_pos).mpr hp
    have hbd2 : ((1 / (J.card : ℝ)) * ∑ x ∈ J, f x) / M₁ ≤ 1 :=
      (div_le_one hM1_pos).mpr h1
    calc ((1 / (J.card : ℝ)) * ∑ x ∈ J, (f x) ^ q₁) / (P ^ θ * M₁ ^ (1 - θ))
        = (1 / (J.card : ℝ)) * ∑ x ∈ J, (f x) ^ q₁ / (P ^ θ * M₁ ^ (1 - θ)) := hL
      _ ≤ (1 / (J.card : ℝ)) *
            ∑ x ∈ J, (θ * ((f x) ^ p₁ / P) + (1 - θ) * (f x / M₁)) :=
            mul_le_mul_of_nonneg_left hsum_pt (by positivity)
      _ = θ * (((1 / (J.card : ℝ)) * ∑ x ∈ J, (f x) ^ p₁) / P) +
            (1 - θ) * (((1 / (J.card : ℝ)) * ∑ x ∈ J, f x) / M₁) := hR
      _ ≤ θ * 1 + (1 - θ) * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hbd1 hθ0.le)
              (mul_le_mul_of_nonneg_left hbd2 (sub_nonneg.mpr hθ1.le))
      _ = 1 := by ring
  have hmom_le : (1 / (J.card : ℝ)) * ∑ x ∈ J, (f x) ^ q₁ ≤ P ^ θ * M₁ ^ (1 - θ) :=
    (div_le_one hden_pos).mp havg_div
  have hmom_nn : 0 ≤ (1 / (J.card : ℝ)) * ∑ x ∈ J, (f x) ^ q₁ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun x hx => Real.rpow_nonneg (hf x hx) q₁)
  calc ((1 / (J.card : ℝ)) * ∑ x ∈ J, (f x) ^ q₁) ^ (1 / q₁)
      ≤ (P ^ θ * M₁ ^ (1 - θ)) ^ (1 / q₁) :=
        Real.rpow_le_rpow hmom_nn hmom_le (by positivity)
    _ = (P ^ θ) ^ (1 / q₁) * (M₁ ^ (1 - θ)) ^ (1 / q₁) :=
        Real.mul_rpow (Real.rpow_nonneg hP_pos.le θ) (Real.rpow_nonneg hM1_pos.le (1 - θ))
    _ = M_p ^ (p₁ * (q₁ - 1) / (q₁ * (p₁ - 1))) *
          M₁ ^ ((p₁ - q₁) / (q₁ * (p₁ - 1))) := by
        dsimp [P]
        rw [← Real.rpow_mul hMp_pos.le p₁ θ, ← Real.rpow_mul hMp_pos.le (p₁ * θ) (1 / q₁),
          ← Real.rpow_mul hM1_pos.le (1 - θ) (1 / q₁)]
        have hexp1 : p₁ * θ * (1 / q₁) = p₁ * (q₁ - 1) / (q₁ * (p₁ - 1)) := by
          dsimp [θ]; field_simp [hq1_pos.ne', show p₁ - 1 ≠ 0 by linarith]
        have hexp2 : (1 - θ) * (1 / q₁) = (p₁ - q₁) / (q₁ * (p₁ - 1)) := by
          rw [h1mθ]; field_simp [hq1_pos.ne', show p₁ - 1 ≠ 0 by linarith]
        rw [hexp1, hexp2]

private lemma projMod3Pow_succ_fiber_sum_one (k : ℕ) (u : ZMod (3 ^ k)) :
    (∑ w : ZMod (3 ^ (k + 1)),
      if projMod3Pow (k + 1) k (Nat.le_succ k) w = u then (1 : ℝ) else 0) = 3 := by
  have := neZero_three_pow k
  have := neZero_three_pow (k + 1)
  let w₀ : ZMod (3 ^ (k + 1)) := (u.val : ZMod (3 ^ (k + 1)))
  have hw₀ : projMod3Pow (k + 1) k (Nat.le_succ k) w₀ = u := by
    dsimp [w₀]
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hfib := sum_fiber_eq_marginal3C k (fun _ : ZMod (3 ^ (k + 1)) => (1 : ℂ)) w₀
  rw [hw₀] at hfib
  unfold marginal3C at hfib
  have hre := congr_arg Complex.re hfib
  have hlhs : (∑ _r ∈ Finset.range 3, (1 : ℂ)).re = 3 := by simp
  have hrhs :
      (∑ x : ZMod (3 ^ (k + 1)),
        if projMod3Pow (k + 1) k (Nat.le_succ k) x = u then (1 : ℂ) else 0).re =
      ∑ x : ZMod (3 ^ (k + 1)),
        if projMod3Pow (k + 1) k (Nat.le_succ k) x = u then (1 : ℝ) else 0 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  linarith

theorem projMod3Pow_succ_avg (k : ℕ) (H : ZMod (3 ^ k) → ℝ) :
    (1 / (3 : ℝ) ^ (k + 1)) *
        ∑ w : ZMod (3 ^ (k + 1)), H (projMod3Pow (k + 1) k (Nat.le_succ k) w) =
      (1 / (3 : ℝ) ^ k) * ∑ u : ZMod (3 ^ k), H u := by
  have hfib_sum :
      ∑ w : ZMod (3 ^ (k + 1)), H (projMod3Pow (k + 1) k (Nat.le_succ k) w) =
        3 * ∑ u : ZMod (3 ^ k), H u := by
    calc ∑ w : ZMod (3 ^ (k + 1)), H (projMod3Pow (k + 1) k (Nat.le_succ k) w)
        = ∑ u : ZMod (3 ^ k),
            ∑ w ∈ Finset.univ.filter (fun x : ZMod (3 ^ (k + 1)) =>
              projMod3Pow (k + 1) k (Nat.le_succ k) x = u),
              H (projMod3Pow (k + 1) k (Nat.le_succ k) w) := by
          rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := projMod3Pow (k + 1) k (Nat.le_succ k)) (fun _ _ => Finset.mem_univ _)]
      _ = ∑ u : ZMod (3 ^ k),
            ∑ _w ∈ Finset.univ.filter (fun x : ZMod (3 ^ (k + 1)) =>
              projMod3Pow (k + 1) k (Nat.le_succ k) x = u), H u := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w hw => ?_
          rw [(Finset.mem_filter.mp hw).2]
      _ = ∑ u : ZMod (3 ^ k),
            (∑ w : ZMod (3 ^ (k + 1)),
              if projMod3Pow (k + 1) k (Nat.le_succ k) w = u then (1 : ℝ) else 0) * H u := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          congr 1
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ u : ZMod (3 ^ k), 3 * H u := by
          refine Finset.sum_congr rfl fun u _ => by rw [projMod3Pow_succ_fiber_sum_one k u]
      _ = 3 * ∑ u : ZMod (3 ^ k), H u := (Finset.mul_sum _ _ _).symm
  rw [hfib_sum, pow_succ]
  field_simp [show (3 : ℝ) ^ k ≠ 0 by positivity]

private lemma stationary_lp_norm_base_le (q₁ : ℝ) (hq1 : 1 < q₁) :
    ((1 / (3 : ℝ) ^ 1) * ∑ w : ZMod (3 ^ 1),
      ((3 : ℝ) ^ 1 * stationarySyracuseMeasure 1 w) ^ q₁) ^ (1 / q₁) ≤ 3 := by
  have := neZero_three_pow 1
  rcases stationarySyracuseMeasure_prob 1 with ⟨hnn, hsum⟩
  have hq1_pos : 0 < q₁ := by linarith
  have hpt : ∀ w : ZMod (3 ^ 1),
      ((3 : ℝ) ^ 1 * stationarySyracuseMeasure 1 w) ^ q₁ ≤ (3 : ℝ) ^ q₁ := by
    intro w
    have hw1 : stationarySyracuseMeasure 1 w ≤ 1 := by
      rw [← hsum]; exact Finset.single_le_sum (fun x _ => hnn x) (Finset.mem_univ w)
    have hmul : (3 : ℝ) ^ 1 * stationarySyracuseMeasure 1 w ≤ 3 := by
      calc (3 : ℝ) ^ 1 * stationarySyracuseMeasure 1 w ≤ (3 : ℝ) ^ 1 * 1 :=
            mul_le_mul_of_nonneg_left hw1 (by positivity)
        _ = 3 := by norm_num
    exact Real.rpow_le_rpow (mul_nonneg (by positivity) (hnn w)) hmul hq1_pos.le
  have hcard : (Finset.univ : Finset (ZMod (3 ^ 1))).card = 3 := by
    rw [Finset.card_univ, ZMod.card]; norm_num
  have hsum_le : (1 / (3 : ℝ) ^ 1) * ∑ w : ZMod (3 ^ 1),
      ((3 : ℝ) ^ 1 * stationarySyracuseMeasure 1 w) ^ q₁ ≤ (3 : ℝ) ^ q₁ := by
    calc (1 / (3 : ℝ) ^ 1) * ∑ w : ZMod (3 ^ 1),
          ((3 : ℝ) ^ 1 * stationarySyracuseMeasure 1 w) ^ q₁
        ≤ (1 / (3 : ℝ) ^ 1) * ∑ _w : ZMod (3 ^ 1), (3 : ℝ) ^ q₁ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hpt w) (by positivity)
      _ = (1 / (3 : ℝ) ^ 1) * (((Finset.univ : Finset (ZMod (3 ^ 1))).card : ℝ) * (3 : ℝ) ^ q₁) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (3 : ℝ) ^ q₁ := by
          rw [hcard]; norm_num; ring
  have hnn_avg : 0 ≤ (1 / (3 : ℝ) ^ 1) * ∑ w : ZMod (3 ^ 1),
      ((3 : ℝ) ^ 1 * stationarySyracuseMeasure 1 w) ^ q₁ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ =>
      Real.rpow_nonneg (mul_nonneg (by positivity) (hnn w)) q₁)
  calc ((1 / (3 : ℝ) ^ 1) * ∑ w : ZMod (3 ^ 1),
        ((3 : ℝ) ^ 1 * stationarySyracuseMeasure 1 w) ^ q₁) ^ (1 / q₁)
      ≤ ((3 : ℝ) ^ q₁) ^ (1 / q₁) :=
        Real.rpow_le_rpow hnn_avg hsum_le (by positivity)
    _ = 3 := by
        rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hq1_pos.ne', Real.rpow_one]

private lemma step_interp_decay_bound (C_poly C_step β : ℝ) (A k : ℕ)
    (hCp_pos : 0 < C_poly) (hCs_pos : 0 < C_step)
    (hexp : 2 * β - (A : ℝ) * (1 - β) ≤ -2) :
    (8 * C_poly * ((k + 1 : ℕ) : ℝ) ^ 2) ^ β *
        (C_step / (((k + 1 : ℕ) : ℝ) ^ A)) ^ (1 - β) ≤
      ((8 * C_poly) ^ β * C_step ^ (1 - β)) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hk1_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hpow2 : ((k + 1 : ℕ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) ^ (2 : ℝ) := by norm_cast
  have hpowA : (((k + 1 : ℕ) : ℝ) ^ A : ℝ) = ((k + 1 : ℕ) : ℝ) ^ (A : ℝ) := by norm_cast
  have hsplit :
      (8 * C_poly * ((k + 1 : ℕ) : ℝ) ^ 2) ^ β *
          (C_step / (((k + 1 : ℕ) : ℝ) ^ A)) ^ (1 - β) =
        ((8 * C_poly) ^ β * C_step ^ (1 - β)) *
          ((k + 1 : ℕ) : ℝ) ^ (2 * β - (A : ℝ) * (1 - β)) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.div_rpow hCs_pos.le (by positivity),
      hpow2, hpowA,
      ← Real.rpow_mul hk1_pos.le (2 : ℝ) β,
      ← Real.rpow_mul hk1_pos.le (A : ℝ) (1 - β),
      Real.rpow_sub hk1_pos (2 * β) ((A : ℝ) * (1 - β))]
    ring
  have hpow_le : ((k + 1 : ℕ) : ℝ) ^ (2 * β - (A : ℝ) * (1 - β)) ≤
      ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hk1_ge1 hexp
  have hinv_sq : ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    rw [Real.rpow_neg hk1_pos.le, one_div]; norm_cast
  calc (8 * C_poly * ((k + 1 : ℕ) : ℝ) ^ 2) ^ β *
          (C_step / (((k + 1 : ℕ) : ℝ) ^ A)) ^ (1 - β)
      = ((8 * C_poly) ^ β * C_step ^ (1 - β)) *
          ((k + 1 : ℕ) : ℝ) ^ (2 * β - (A : ℝ) * (1 - β)) := hsplit
    _ ≤ ((8 * C_poly) ^ β * C_step ^ (1 - β)) * ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = ((8 * C_poly) ^ β * C_step ^ (1 - β)) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
        rw [hinv_sq]; ring

private lemma stationary_lp_succ_step_bound
    (hdec_all : AllLevelTwistedFourierDecay) (q₁ : ℝ) (hq1 : 1 < q₁) (hq2 : q₁ < 2) :
    ∃ C_diff : ℝ, 0 < C_diff ∧ ∀ k : ℕ, 1 ≤ k →
      ((1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)),
        ((3 : ℝ) ^ (k + 1) * stationarySyracuseMeasure (k + 1) w) ^ q₁) ^ (1 / q₁) ≤
        ((1 / (3 : ℝ) ^ k) * ∑ u : ZMod (3 ^ k),
          ((3 : ℝ) ^ k * stationarySyracuseMeasure k u) ^ q₁) ^ (1 / q₁) +
          C_diff / ((k + 1 : ℕ) : ℝ) ^ 2 := by
  let p₁ : ℝ := (q₁ + 2) / 2
  have hqp : q₁ < p₁ := by dsimp [p₁]; linarith
  have hp1_gt1 : 1 < p₁ := hq1.trans hqp
  have hp1_lt2 : p₁ < 2 := by dsimp [p₁]; linarith
  have hp1_ge1 : 1 ≤ p₁ := hp1_gt1.le
  have hq1_ge1 : 1 ≤ q₁ := hq1.le
  let β : ℝ := p₁ * (q₁ - 1) / (q₁ * (p₁ - 1))
  have hq_pos : 0 < q₁ := by linarith
  have hpm1_pos : 0 < p₁ - 1 := by linarith
  have hden_pos : 0 < q₁ * (p₁ - 1) := mul_pos hq_pos hpm1_pos
  have hβ_pos : 0 < β := div_pos (mul_pos (by linarith) (by linarith)) hden_pos
  have h1mβ : 1 - β = (p₁ - q₁) / (q₁ * (p₁ - 1)) := by
    dsimp [β]; field_simp [hden_pos.ne']; ring
  have h1mβ_pos : 0 < 1 - β := by
    rw [h1mβ]; exact div_pos (by linarith) hden_pos
  have hβ_lt1 : β < 1 := by linarith
  let A : ℕ := Nat.ceil (2 * (1 + β) / (1 - β)) + 1
  have hA_ge : 2 * (1 + β) / (1 - β) ≤ (A : ℝ) := by
    have hceil : 2 * (1 + β) / (1 - β) ≤ (Nat.ceil (2 * (1 + β) / (1 - β)) : ℝ) :=
      Nat.le_ceil _
    dsimp [A]; push_cast; linarith
  have hexp_le : 2 * β - (A : ℝ) * (1 - β) ≤ -2 := by
    have hmul : 2 * (1 + β) ≤ (A : ℝ) * (1 - β) := (div_le_iff₀ h1mβ_pos).mp hA_ge
    linarith
  obtain ⟨C_poly, hCp_pos, hCp⟩ := stationary_lp_poly_bound p₁ hp1_gt1 hp1_lt2
  obtain ⟨C_step, hCs_pos, hstep⟩ := twisted_liftDiffC_l1_inv_pow_decay hdec_all A
  let C_diff : ℝ := (8 * C_poly) ^ β * C_step ^ (1 - β)
  refine ⟨C_diff, by positivity, fun k hk => ?_⟩
  have := neZero_three_pow (k + 1)
  have := neZero_three_pow k
  rcases stationarySyracuseMeasure_prob (k + 1) with ⟨hk1_nn, _⟩
  rcases stationarySyracuseMeasure_prob k with ⟨hk_nn, _⟩
  let u : ZMod (3 ^ (k + 1)) → ℝ := fun w =>
    (3 : ℝ) ^ (k + 1) * stationarySyracuseMeasure (k + 1) w
  let v : ZMod (3 ^ (k + 1)) → ℝ := fun w =>
    (3 : ℝ) ^ k * stationarySyracuseMeasure k (projMod3Pow (k + 1) k (Nat.le_succ k) w)
  let Δ : ZMod (3 ^ (k + 1)) → ℝ := fun w => |u w - v w|
  have hu_nn : ∀ w, 0 ≤ u w := fun w => mul_nonneg (by positivity) (hk1_nn w)
  have hv_nn : ∀ w, 0 ≤ v w := fun w => mul_nonneg (by positivity) (hk_nn _)
  have hΔ_nn : ∀ w, 0 ≤ Δ w := fun w => abs_nonneg _
  have hL1 : (1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)), Δ w ≤
      C_step / (((k + 1 : ℕ) : ℝ) ^ A) := by
    have h0 := hstep 0 k
    rw [twistedStepChar_zero, mul_one] at h0
    have hpt : ∀ w : ZMod (3 ^ (k + 1)),
        (1 / (3 : ℝ) ^ (k + 1)) * Δ w =
          ‖syrTwistedDist (k + 1) 0 w -
            (1 / 3 : ℂ) * syrTwistedDist k 0 (projMod3Pow (k + 1) k (Nat.le_succ k) w)‖ := by
      intro w
      rw [syrTwistedDist_zero_eq_stationarySyracuseMeasure (k + 1) (by omega) w,
        syrTwistedDist_zero_eq_stationarySyracuseMeasure k hk _]
      have hreal : (stationarySyracuseMeasure (k + 1) w : ℂ) -
          (1 / 3 : ℂ) *
            (stationarySyracuseMeasure k (projMod3Pow (k + 1) k (Nat.le_succ k) w) : ℂ) =
          (((stationarySyracuseMeasure (k + 1) w -
            (1 / 3 : ℝ) * stationarySyracuseMeasure k
              (projMod3Pow (k + 1) k (Nat.le_succ k) w) : ℝ) : ℂ)) := by
        push_cast; rfl
      rw [hreal, Complex.norm_real, Real.norm_eq_abs]
      have heq_in : (1 / (3 : ℝ) ^ (k + 1)) * (u w - v w) =
          stationarySyracuseMeasure (k + 1) w -
            (1 / 3 : ℝ) * stationarySyracuseMeasure k
              (projMod3Pow (k + 1) k (Nat.le_succ k) w) := by
        dsimp [u, v]
        rw [pow_succ]
        field_simp [show (3 : ℝ) ^ k ≠ 0 by positivity]
      rw [← heq_in, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / (3 : ℝ) ^ (k + 1) by positivity)]
    rw [Finset.mul_sum]
    calc ∑ w : ZMod (3 ^ (k + 1)), (1 / (3 : ℝ) ^ (k + 1)) * Δ w
        = ∑ w : ZMod (3 ^ (k + 1)),
            ‖syrTwistedDist (k + 1) 0 w -
              (1 / 3 : ℂ) * syrTwistedDist k 0 (projMod3Pow (k + 1) k (Nat.le_succ k) w)‖ :=
          Finset.sum_congr rfl fun w _ => hpt w
      _ ≤ C_step / (((k + 1 : ℕ) : ℝ) ^ A) := h0
  have hnorm_scale : ∀ (p : ℝ) (f : ZMod (3 ^ (k + 1)) → ℝ), (∀ w, 0 ≤ f w) →
      ((1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)), (f w) ^ p) ^ (1 / p) =
        (1 / (3 : ℝ) ^ (k + 1)) ^ (1 / p) *
          (∑ w : ZMod (3 ^ (k + 1)), (f w) ^ p) ^ (1 / p) :=
    fun p f hf => Real.mul_rpow (by positivity)
      (Finset.sum_nonneg fun w _ => Real.rpow_nonneg (hf w) p)
  have hLp_u : ((1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)), (u w) ^ p₁) ^ (1 / p₁) ≤
      C_poly * ((k + 2 : ℕ) : ℝ) ^ 2 := hCp (k + 1) (by omega)
  have hLp_v : ((1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)), (v w) ^ p₁) ^ (1 / p₁) ≤
      C_poly * ((k + 1 : ℕ) : ℝ) ^ 2 := by
    have havg : (1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)), (v w) ^ p₁ =
        (1 / (3 : ℝ) ^ k) * ∑ x : ZMod (3 ^ k), ((3 : ℝ) ^ k * stationarySyracuseMeasure k x) ^ p₁ :=
      projMod3Pow_succ_avg k (fun x => ((3 : ℝ) ^ k * stationarySyracuseMeasure k x) ^ p₁)
    rw [havg]
    exact hCp k hk
  have hΔ_le_uv : ∀ w : ZMod (3 ^ (k + 1)), Δ w ≤ u w + v w := fun w => by
    calc Δ w = |u w - v w| := rfl
      _ ≤ |u w| + |v w| := abs_sub _ _
      _ = u w + v w := by rw [abs_of_nonneg (hu_nn w), abs_of_nonneg (hv_nn w)]
  have hLp_Δ_norm :
      ((1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)), (Δ w) ^ p₁) ^ (1 / p₁) ≤
        8 * C_poly * ((k + 1 : ℕ) : ℝ) ^ 2 := by
    have hsum_Δ_uv : ∑ w : ZMod (3 ^ (k + 1)), (Δ w) ^ p₁ ≤
        ∑ w : ZMod (3 ^ (k + 1)), (u w + v w) ^ p₁ :=
      Finset.sum_le_sum fun w _ =>
        Real.rpow_le_rpow (hΔ_nn w) (hΔ_le_uv w) (by positivity)
    have hmink := finset_lp_minkowski_add (Finset.univ : Finset (ZMod (3 ^ (k + 1))))
      u v p₁ hp1_ge1 (fun w _ => hu_nn w) (fun w _ => hv_nn w)
    have hpow_Δ : (∑ w : ZMod (3 ^ (k + 1)), (Δ w) ^ p₁) ^ (1 / p₁) ≤
        (∑ w : ZMod (3 ^ (k + 1)), (u w) ^ p₁) ^ (1 / p₁) +
          (∑ w : ZMod (3 ^ (k + 1)), (v w) ^ p₁) ^ (1 / p₁) :=
      (Real.rpow_le_rpow (Finset.sum_nonneg fun w _ => Real.rpow_nonneg (hΔ_nn w) p₁)
        hsum_Δ_uv (by positivity)).trans hmink
    have hscaled :
        ((1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)), (Δ w) ^ p₁) ^ (1 / p₁) ≤
          ((1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)), (u w) ^ p₁) ^ (1 / p₁) +
            ((1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)), (v w) ^ p₁) ^ (1 / p₁) := by
      rw [hnorm_scale p₁ Δ hΔ_nn, hnorm_scale p₁ u hu_nn, hnorm_scale p₁ v hv_nn, ← mul_add]
      exact mul_le_mul_of_nonneg_left hpow_Δ (by positivity)
    have hk2_le : ((k + 2 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hk2_sq : ((k + 2 : ℕ) : ℝ) ^ 2 ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hk1_sq : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    calc ((1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)), (Δ w) ^ p₁) ^ (1 / p₁)
        ≤ C_poly * ((k + 2 : ℕ) : ℝ) ^ 2 + C_poly * ((k + 1 : ℕ) : ℝ) ^ 2 :=
          hscaled.trans (add_le_add hLp_u hLp_v)
      _ ≤ C_poly * (4 * ((k + 1 : ℕ) : ℝ) ^ 2) + C_poly * (4 * ((k + 1 : ℕ) : ℝ) ^ 2) := by
          gcongr
      _ = 8 * C_poly * ((k + 1 : ℕ) : ℝ) ^ 2 := by ring
  let M_p : ℝ := 8 * C_poly * ((k + 1 : ℕ) : ℝ) ^ 2
  have hMp_pos : 0 < M_p := by positivity
  have hLp_Δ : (1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)), (Δ w) ^ p₁ ≤ M_p ^ p₁ := by
    have havg_nn : 0 ≤ (1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)), (Δ w) ^ p₁ :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => Real.rpow_nonneg (hΔ_nn w) p₁)
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg havg_nn (1 / p₁)) hLp_Δ_norm (by positivity : 0 ≤ p₁)
    rwa [← Real.rpow_mul havg_nn (1 / p₁) p₁, one_div_mul_cancel (by linarith), Real.rpow_one] at hr
  let M₁ : ℝ := C_step / (((k + 1 : ℕ) : ℝ) ^ A)
  have hM1_pos : 0 < M₁ := by positivity
  have hJ_card : ((Finset.univ : Finset (ZMod (3 ^ (k + 1)))).card : ℝ) = (3 : ℝ) ^ (k + 1) := by
    rw [Finset.card_univ, ZMod.card]; push_cast; rfl
  have hinterp := finset_lp_holder_interp_l1_lp (Finset.univ : Finset (ZMod (3 ^ (k + 1))))
    Finset.univ_nonempty Δ (fun w _ => hΔ_nn w) q₁ p₁ M₁ M_p hq1 hqp hM1_pos hMp_pos
    (by rw [hJ_card]; exact hL1) (by rw [hJ_card]; exact hLp_Δ)
  have hLq_Δ :
      ((1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)), (Δ w) ^ q₁) ^ (1 / q₁) ≤
        C_diff / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    rw [hJ_card] at hinterp
    have hbd := step_interp_decay_bound C_poly C_step β A k hCp_pos hCs_pos hexp_le
    have hinterp' :
        ((1 / (3 : ℝ) ^ (k + 1)) * ∑ x : ZMod (3 ^ (k + 1)), (Δ x) ^ q₁) ^ (1 / q₁) ≤
          (8 * C_poly * ((k + 1 : ℕ) : ℝ) ^ 2) ^ β *
            (C_step / (((k + 1 : ℕ) : ℝ) ^ A)) ^ (1 - β) := by
      rw [h1mβ]; exact hinterp
    exact hinterp'.trans hbd
  have hu_le_vΔ : ∀ w : ZMod (3 ^ (k + 1)), u w ≤ v w + Δ w := fun w => by
    have h1 : u w - v w ≤ Δ w := le_abs_self _
    linarith
  have hsum_u_vΔ : ∑ w : ZMod (3 ^ (k + 1)), (u w) ^ q₁ ≤
      ∑ w : ZMod (3 ^ (k + 1)), (v w + Δ w) ^ q₁ :=
    Finset.sum_le_sum fun w _ => Real.rpow_le_rpow (hu_nn w) (hu_le_vΔ w) (by positivity)
  have hmink_q := finset_lp_minkowski_add (Finset.univ : Finset (ZMod (3 ^ (k + 1))))
    v Δ q₁ hq1_ge1 (fun w _ => hv_nn w) (fun w _ => hΔ_nn w)
  have hpow_u : (∑ w : ZMod (3 ^ (k + 1)), (u w) ^ q₁) ^ (1 / q₁) ≤
      (∑ w : ZMod (3 ^ (k + 1)), (v w) ^ q₁) ^ (1 / q₁) +
        (∑ w : ZMod (3 ^ (k + 1)), (Δ w) ^ q₁) ^ (1 / q₁) :=
    (Real.rpow_le_rpow (Finset.sum_nonneg fun w _ => Real.rpow_nonneg (hu_nn w) q₁)
      hsum_u_vΔ (by positivity)).trans hmink_q
  have hscaled_u :
      ((1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)), (u w) ^ q₁) ^ (1 / q₁) ≤
        ((1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)), (v w) ^ q₁) ^ (1 / q₁) +
          ((1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)), (Δ w) ^ q₁) ^ (1 / q₁) := by
    rw [hnorm_scale q₁ u hu_nn, hnorm_scale q₁ v hv_nn, hnorm_scale q₁ Δ hΔ_nn, ← mul_add]
    exact mul_le_mul_of_nonneg_left hpow_u (by positivity)
  have hv_avg : (1 / (3 : ℝ) ^ (k + 1)) * ∑ w : ZMod (3 ^ (k + 1)), (v w) ^ q₁ =
      (1 / (3 : ℝ) ^ k) * ∑ x : ZMod (3 ^ k), ((3 : ℝ) ^ k * stationarySyracuseMeasure k x) ^ q₁ :=
    projMod3Pow_succ_avg k (fun x => ((3 : ℝ) ^ k * stationarySyracuseMeasure k x) ^ q₁)
  rw [hv_avg] at hscaled_u
  exact hscaled_u.trans (add_le_add le_rfl hLq_Δ)

/-- **Principal Declaration 1 (`stationary_lp_uniform_bound_of_twisted_fourier`):**
    Under `AllLevelTwistedFourierDecay` alone (zero new hypotheses), for every `q₁ ∈ (1, 2)`
    there exists `C_stat > 0` such that `(1 / 3^s) ∑_{w : ZMod (3^s)} (3^s * π_s(w))^q₁ ≤ C_stat`
    uniformly across all levels `s ≥ 1`. -/
theorem stationary_lp_uniform_bound_of_twisted_fourier
    (hdec_all : AllLevelTwistedFourierDecay)
    (q₁ : ℝ) (hq1 : 1 < q₁) (hq2 : q₁ < 2) :
    ∃ C_stat : ℝ, 0 < C_stat ∧ ∀ s : ℕ, 1 ≤ s →
      (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
        ((3 : ℝ) ^ s * stationarySyracuseMeasure s w) ^ q₁ ≤ C_stat := by
  obtain ⟨C_diff, hCd_pos, hstep⟩ := stationary_lp_succ_step_bound hdec_all q₁ hq1 hq2
  let Φ : ℕ → ℝ := fun s =>
    ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
      ((3 : ℝ) ^ s * stationarySyracuseMeasure s w) ^ q₁) ^ (1 / q₁)
  have htele : ∀ s : ℕ, 1 ≤ s →
      Φ s ≤ 3 + C_diff * ∑ k ∈ Finset.Ico 1 s, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    intro s hs
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hs
    induction d with
    | zero =>
      simp only [Nat.zero_add, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero]
      exact stationary_lp_norm_base_le q₁ hq1
    | succ d ih =>
      have hd1 : 1 ≤ d + 1 := Nat.succ_pos d
      have hih := ih hd1
      have hsplit : Finset.Ico 1 (d + 1 + 1) = insert (d + 1) (Finset.Ico 1 (d + 1)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), mul_add]
      have hst : Φ (d + 1 + 1) ≤ Φ (d + 1) + C_diff * ((1 : ℝ) / ((d + 1 + 1 : ℕ) : ℝ) ^ 2) := by
        rw [← div_eq_mul_one_div]
        simpa [Φ] using hstep (d + 1) hd1
      linarith
  let C_norm : ℝ := 3 + 2 * C_diff
  have hCn_pos : 0 < C_norm := by positivity
  have hnorm_bd : ∀ s : ℕ, 1 ≤ s → Φ s ≤ C_norm := by
    intro s hs
    have hsum_inv : ∑ k ∈ Finset.Ico 1 s, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 2 := by
      have hle : ∀ k ∈ Finset.Ico 1 s,
          (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (1 : ℝ) / (k : ℝ) ^ 2 := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hsq : (k : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
          have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
          exact pow_le_pow_left₀ hk_pos.le this 2
        exact one_div_le_one_div_of_le (pow_pos hk_pos 2) hsq
      exact (Finset.sum_le_sum hle).trans (stepPow_sum_inv_sq_ico_le_two s)
    calc Φ s ≤ 3 + C_diff * ∑ k ∈ Finset.Ico 1 s, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := htele s hs
      _ ≤ 3 + C_diff * 2 := by gcongr
      _ = C_norm := by dsimp [C_norm]; ring
  let C_stat : ℝ := C_norm ^ q₁
  refine ⟨C_stat, Real.rpow_pos_of_pos hCn_pos q₁, fun s hs => ?_⟩
  have havg_nn : 0 ≤ (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
      ((3 : ℝ) ^ s * stationarySyracuseMeasure s w) ^ q₁ := by
    have hnn := (stationarySyracuseMeasure_prob s).1
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun w _ => Real.rpow_nonneg (mul_nonneg (by positivity) (hnn w)) q₁)
  have hq1_pos : 0 < q₁ := by linarith
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg havg_nn (1 / q₁)) (hnorm_bd s hs) hq1_pos.le
  rwa [← Real.rpow_mul havg_nn (1 / q₁) q₁, one_div_mul_cancel hq1_pos.ne', Real.rpow_one] at hr

/-- **Principal Declaration 2 (`unconditional_polynomial_full_dyadic_shell_transfer_bound`):**
    Under `AllLevelTwistedFourierDecay` alone (zero new hypotheses), for every `p ∈ (1, 5/4)`
    there exists `C_Green_p > 0` delivering unconditional polynomial logarithmic-to-natural density
    transfer `O(δ^(1 - 1/p))` on dyadic shells for every monotone `g : ℕ → ℝ` and every arbitrary
    diverging threshold `f : ℕ → ℝ` via `monoNatEnvelope`. -/
theorem unconditional_polynomial_full_dyadic_shell_transfer_bound
    (hdec_all : AllLevelTwistedFourierDecay)
    (p : ℝ) (hp1 : 1 < p) (hp54 : p < 5 / 4) :
    ∃ C_Green_p : ℝ, 0 < C_Green_p ∧
      (∀ (g : ℕ → ℝ), Monotone g → ∀ (K v : ℕ), 1 ≤ v → 2000 + v ≤ K →
        ∀ (δ : ℝ), 0 < δ →
          (∀ a < v, logDensityAt (collatzExceptionalSet g) (2 ^ (K - a + 1) - 1) ≤ δ) →
          dyadicShellDensity (collatzExceptionalSet g) K ≤
            2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
              (C_Green_p + 1) * δ ^ (1 - 1 / p)) + 2 / (2 : ℝ) ^ v) ∧
      (∀ (f : ℕ → ℝ) (K v : ℕ), 1 ≤ v → 2000 + v ≤ K →
        ∀ (δ : ℝ), 0 < δ →
          (∀ a < v,
            logDensityAt (collatzExceptionalSet (monoNatEnvelope f)) (2 ^ (K - a + 1) - 1) ≤ δ) →
          dyadicShellDensity (collatzExceptionalSet f) K ≤
            2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
              (C_Green_p + 1) * δ ^ (1 - 1 / p)) + 2 / (2 : ℝ) ^ v) := by
  have hden_pos : 0 < 4 - 3 * p := by linarith
  let q₁ : ℝ := 1 + (p - 1) / (4 - 3 * p)
  have hq1 : 1 < q₁ := by
    dsimp [q₁]; linarith [div_pos (by linarith : 0 < p - 1) hden_pos]
  have hq2 : q₁ < 2 := by
    dsimp [q₁]
    have hlt : (p - 1) / (4 - 3 * p) < 1 := (div_lt_one hden_pos).mpr (by linarith)
    linarith
  have hp_eq : 1 + ((q₁ - 1) / 3) / ((q₁ - 1) + 1 / 3) = p := by
    have hqm1 : q₁ - 1 = (p - 1) / (4 - 3 * p) := by dsimp [q₁]; ring
    have hfrac : ((p - 1) / (4 - 3 * p) / 3) / ((p - 1) / (4 - 3 * p) + 1 / 3) = p - 1 := by
      have hden3 : (p - 1) / (4 - 3 * p) + 1 / 3 = 1 / (3 * (4 - 3 * p)) := by
        rw [div_add_div _ _ hden_pos.ne' (by norm_num : (3 : ℝ) ≠ 0)]
        have hnum1 : (p - 1) * 3 + (4 - 3 * p) * 1 = 1 := by ring
        rw [hnum1, mul_comm (4 - 3 * p) 3]
      rw [hden3]
      have hnum : (p - 1) / (4 - 3 * p) / 3 = (p - 1) * (1 / (3 * (4 - 3 * p))) := by
        rw [div_div, mul_comm (4 - 3 * p) 3, mul_one_div]
      rw [hnum, mul_div_cancel_right₀ _ (by positivity)]
    rw [hqm1, hfrac]
    ring
  obtain ⟨C_stat, hCs_pos, h_stat⟩ :=
    stationary_lp_uniform_bound_of_twisted_fourier hdec_all q₁ hq1 hq2
  have hbridge := stationary_lp_implies_green_lp_and_polynomial_transfer
    hdec_all q₁ C_stat hq1 hCs_pos h_stat
  rw [hp_eq] at hbridge
  rcases hbridge with ⟨_, _, C_Green_p, hCg_pos, _, hmono_bd⟩
  refine ⟨C_Green_p, hCg_pos, hmono_bd, fun f K v hv1 hKv δ hδ hlog_all => ?_⟩
  obtain ⟨hmono_env, hsub_env, _⟩ := monoNatEnvelope_monotone_and_exceptional_subset f
  have hsub_shell : dyadicShellDensity (collatzExceptionalSet f) K ≤
      dyadicShellDensity (collatzExceptionalSet (monoNatEnvelope f)) K := by
    unfold dyadicShellDensity dyadicShell
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Finset.card_le_card fun x hx => by
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hsub_env hx.2⟩
  exact hsub_shell.trans (hmono_bd (monoNatEnvelope f) hmono_env K v hv1 hKv δ hδ hlog_all)

end
end PostTaoBridge.UnconditionalPolynomialNaturalDensity

/- APAF Bioinformatics | UnconditionalPolynomialNaturalDensity.lean | Approved | 2026-12-09 -/
