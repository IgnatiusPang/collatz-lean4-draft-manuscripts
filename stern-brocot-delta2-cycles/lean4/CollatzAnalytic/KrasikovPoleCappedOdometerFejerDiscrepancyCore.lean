/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovPoleCappedOdometerFejerDiscrepancyBase
import CollatzAnalytic.KrasikovFullPeriodOdometerColdRunEscapeCore

/-!
# 1-Step Pole-Capped `T_d`-Odometer Fejer Discrepancy & Conditional `SB #676` Bridge (`SB #708` Core)

Unconditional, non-closing Side-A theorems (`collatz_conjecture_closed = false`; zero
`sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides; reusing
`CollatzAnalytic.KrasikovPoleCappedOdometerFejerDiscrepancyBase` (`SB #708` Base),
`CollatzAnalytic.KrasikovFullPeriodOdometerColdRunEscapeCore` (`SB #707`), and
`CollatzAnalytic.KrasikovSubexpMinToQ1Bridge` (`SB #676`) cleanly without duplicating helpers
or importing legacy `#613`/`#614`/`#689`/`#686` hubs):

1. **1-step pole-capped odometer signal & geometric convolution lower bound:**
   - Defines `poleCapSignal H_tilde tau n := min (H_tilde n) tau`, proving
     `0 ≤ poleCapSignal`, `poleCapSignal ≤ tau`, and `poleCapSignal ≤ H_tilde`.
   - Defines `geomCausalConv N q f n₀ := (1 - q ^ N)⁻¹ * ∑_{j < N} q ^ j * f (n₀ + j)` and
     connects `SB #707`'s periodic `T_d`-odometer cycle sum directly to `geomCausalConv`.
   - Proves the exact 1-step pole-capped geometric lower bound on `H_{M+1}` and the exact
     Fejer-to-geometric lower bound with exponent `q_d ^ (2 * J - 2) * J`.
2. **Fejer discrepancy, Cauchy-Schwarz, & geometric Wiener lower bounds on `H_{M+1}`:**
   - `pole_capped_odometer_fejer_lower_bound`:
     `p * (2^α - 1) * q_d ^ (2 * J - 1) * J * (1 - D_M(τ, J)) * μ(f_{M, τ}) ≤ H_next`.
   - `pole_capped_odometer_fejer_CS_lower_bound`: Cauchy-Schwarz corollary using `D_M^{(2)}`.
   - `pole_capped_odometer_wiener_lower_bound`:
     `p * (2^α - 1) * (q_d / (1 - q_d)) * (1 - W_M(τ)) * μ(f_{M, τ}) ≤ H_next`.
3. **Conditional `SB #676` `Q1` bridge (`collatz_conjecture_closed = false`):**
   - `fejer_discrepancy_implies_subexp_min`: `c₀ > 0`, `J_M = o(M)`, `μ_M ≥ p^{-o(M)}`, and
     `D_M(τ_M, J_M) ≤ 1 - c₀` eventually imply `EventuallySubexpMin`.
   - `fejer_discrepancy_implies_fekete_floor_one`: discharges `SB #676`
     (`fekete_floor_one_iff_eventually_subexp_min_stat`) via `SB #707` to conclude
     `feketeKrasikovFloor p α = 1`.
   - `p3_one_fejer_discrepancy_implies_fekete_floor_one`: hypothesis-free positivity corollary.
   - `p7_no_fejer_discrepancy_hypothesis`: dead-coset falsifier at `p = 7`.
4. **Principal declaration (`SB #708`):**
   - `krasikov_pole_capped_odometer_fejer_discrepancy_core`.
-/

namespace CollatzAnalytic.KrasikovPoleCappedOdometerFejerDiscrepancyCore

noncomputable section

open scoped BigOperators Classical
open Filter Topology
open CollatzAnalytic.KrasikovConductorFourierCocycleBase
open CollatzAnalytic.KrasikovAdditiveBlockConvolutionAndMultiFactorQ1Base
open CollatzAnalytic.KrasikovPoleCappedOdometerFejerDiscrepancyBase
open CollatzAnalytic.KrasikovFullPeriodOdometerColdRunEscapeBase
open CollatzAnalytic.KrasikovFullPeriodOdometerColdRunEscapeCore
open CollatzAnalytic.KrasikovSubexpMinToQ1Bridge
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase

/-! ## 1. 1-Step Pole-Capped Signal & Causal Geometric Convolution -/

/-- 1-step pole-capped signal `f_{M, τ}(n) := min (H̃(n), τ)`. -/
def poleCapSignal {ι : Type*} (Htilde : ι → ℝ) (tau : ℝ) (n : ι) : ℝ :=
  min (Htilde n) tau

lemma poleCapSignal_nonneg {ι : Type*} {Htilde : ι → ℝ} {tau : ℝ}
    (hH : ∀ n, 0 ≤ Htilde n) (hτ : 0 ≤ tau) (n : ι) :
    0 ≤ poleCapSignal Htilde tau n :=
  le_min (hH n) hτ

lemma poleCapSignal_le_cap {ι : Type*} (Htilde : ι → ℝ) (tau : ℝ) (n : ι) :
    poleCapSignal Htilde tau n ≤ tau :=
  min_le_right _ _

lemma poleCapSignal_le_orig {ι : Type*} (Htilde : ι → ℝ) (tau : ℝ) (n : ι) :
    poleCapSignal Htilde tau n ≤ Htilde n :=
  min_le_left _ _

/-- Causal periodic geometric convolution `(1 - q ^ N)⁻¹ * ∑_{j < N} q ^ j * f(n₀ + j)`. -/
def geomCausalConv (N : ℕ) [NeZero N] (q : ℝ) (f : ZMod N → ℝ) (n₀ : ZMod N) : ℝ :=
  (1 - q ^ N)⁻¹ * ∑ j ∈ Finset.range N, q ^ j * f (n₀ + (j : ZMod N))

lemma geomCausalConv_mono {N : ℕ} [NeZero N] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {f g : ZMod N → ℝ} (hfg : ∀ n, f n ≤ g n) (n₀ : ZMod N) :
    geomCausalConv N q f n₀ ≤ geomCausalConv N q g n₀ := by
  have hden : 0 ≤ (1 - q ^ N)⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr (pow_lt_one₀ hq0 hq1 (NeZero.ne N)).le)
  unfold geomCausalConv
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hfg _) (pow_nonneg hq0 j)) hden

/-- Exact bridge from `geomCausalConv` to the reversed normalised `geomKernel` convolution. -/
lemma mul_geomCausalConv_eq_realConv_rev {N : ℕ} [NeZero N] {q : ℝ}
    (f : ZMod N → ℝ) (n₀ : ZMod N) :
    (1 - q) * geomCausalConv N q f n₀ = realConv N (revKernel N (geomKernel N q)) f n₀ := by
  unfold geomCausalConv realConv revKernel geomKernel
  have hrev : ∑ m : ZMod N, ((1 - q) * q ^ (-m).val / (1 - q ^ N)) * f (n₀ - m) =
      ∑ m : ZMod N, ((1 - q) * q ^ m.val / (1 - q ^ N)) * f (n₀ + m) := by
    refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun m => ?_
    simp [sub_eq_add_neg]
  rw [hrev]
  have hbij : ∑ m : ZMod N, ((1 - q) * q ^ m.val / (1 - q ^ N)) * f (n₀ + m) =
      ∑ j ∈ Finset.range N, ((1 - q) * q ^ j / (1 - q ^ N)) * f (n₀ + (j : ZMod N)) :=
    Finset.sum_bij (fun m _ => m.val)
      (fun m _ => Finset.mem_range.mpr (ZMod.val_lt m))
      (fun _ _ _ _ h => ZMod.val_injective N h)
      (fun j hj => ⟨(j : ZMod N), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩)
      (fun m _ => by rw [ZMod.natCast_zmod_val])
  rw [hbij, ← mul_assoc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Exact Wiener lower bound on the causal periodic geometric convolution `geomCausalConv`. -/
theorem geomCausalConv_wiener_lower_bound {N : ℕ} [NeZero N] (f : ZMod N → ℝ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hμ : 0 < zmodMean N f) (n₀ : ZMod N) :
    ((1 - geomWienerRatio N f q) / (1 - q)) * zmodMean N f ≤ geomCausalConv N q f n₀ := by
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hrev_sum : ∑ m : ZMod N, revKernel N (geomKernel N q) m = 1 := by
    have heq : ∑ m : ZMod N, revKernel N (geomKernel N q) m = ∑ m : ZMod N, geomKernel N q m :=
      Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun m => rfl
    rw [heq]
    exact geomKernel_sum_eq_one hq0 hq1
  have h := realConv_fourier_lower_bound (revKernel N (geomKernel N q)) f hrev_sum n₀
  have hrev_ft : ∀ r : ZMod N,
      ‖probAddFT N (fun m => (revKernel N (geomKernel N q) m : ℂ)) r‖ =
        (1 - q) / ‖1 - (q : ℂ) * addCharNeg N r‖ := by
    intro r
    rw [probAddFT_revKernel, norm_star, probAddFT_geomKernel_eq hq0 hq1 r, norm_div]
    have hnum : ‖(1 : ℂ) - (q : ℂ)‖ = 1 - q := by
      rw [show (1 : ℂ) - (q : ℂ) = ((1 - q : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg h1q_pos.le]
    rw [hnum]
  simp_rw [hrev_ft] at h
  rw [← mul_geomCausalConv_eq_realConv_rev] at h
  rw [← geomWienerRatio_mul_eq f q hμ] at h
  rw [show ((1 - geomWienerRatio N f q) / (1 - q)) * zmodMean N f =
        ((1 - geomWienerRatio N f q) * zmodMean N f) / (1 - q) by ring]
  exact (div_le_iff₀' h1q_pos).mpr h

/-- Exact bridge from `SB #707`'s periodic `T_d`-odometer infinite cycle sum
`∑' j, q ^ j * H̃(T_d^[j](T_d^[n₀.val] 0))` to `geomCausalConv` on `ZMod (p ^ M)`. -/
theorem td_odometer_tsum_eq_geomCausalConv {p M d : ℕ} [NeZero (p ^ M)]
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 1 ≤ M)
    (hΔ : p ∣ 2 ^ d - 1) (hnW : ¬ p ^ 2 ∣ 2 ^ d - 1)
    (Htilde : ZMod (p ^ M) → ℝ) (n₀ : ZMod (p ^ M))
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' j : ℕ, q ^ j * Htilde ((odometerStep p M d)^[j] ((odometerStep p M d)^[n₀.val] 0)) =
      geomCausalConv (p ^ M) q (fun n => Htilde ((odometerStep p M d)^[n.val] 0)) n₀ := by
  have hP : 1 ≤ p ^ M := Nat.one_le_pow M p hp.pos
  have hper0 : (odometerStep p M d)^[p ^ M] 0 = 0 :=
    (odometerStep_full_period_bijective hp hp_odd hM hΔ hnW 0).2
  have hper : (odometerStep p M d)^[p ^ M] ((odometerStep p M d)^[n₀.val] 0) =
      (odometerStep p M d)^[n₀.val] 0 :=
    (odometerStep_full_period_bijective hp hp_odd hM hΔ hnW _).2
  rw [← td_odometer_cycle_sum_eq_tsum hP _ hper Htilde hq0 hq1]
  unfold geomCausalConv
  rw [div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  rw [← Function.iterate_add_apply]
  have hmod : (n₀ + (j : ZMod (p ^ M))).val = (n₀.val + j) % p ^ M := by
    rw [show n₀ + (j : ZMod (p ^ M)) = ((n₀.val + j : ℕ) : ZMod (p ^ M)) by
      rw [Nat.cast_add, ZMod.natCast_zmod_val], ZMod.val_natCast]
  rw [hmod]
  have hiter_mod : ∀ a : ℕ, (odometerStep p M d)^[a] 0 = (odometerStep p M d)^[a % p ^ M] 0 := by
    intro a
    have hdm := Nat.div_add_mod a (p ^ M)
    have hmul : ∀ t : ℕ, (odometerStep p M d)^[p ^ M * t] 0 = 0 := by
      intro t; induction t with
      | zero => simp
      | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply, hper0, ih]
    conv_lhs => rw [show a = a % p ^ M + p ^ M * (a / p ^ M) by omega]
    rw [Function.iterate_add_apply, hmul]
  exact hiter_mod (j + n₀.val) |>.trans (by rw [add_comm])

/-! ## 2. 1-Step Pole-Capped Fejer & Wiener Lower Bounds on `H_{M+1}` -/

/-- Exact 1-step pole-capped geometric lower bound on `H_next`. -/
theorem pole_capped_odometer_geom_lower_bound {p M d k₀ : ℕ} [NeZero (p ^ M)]
    {α tau H_next : ℝ} {n₀ : ZMod (p ^ M)} {Htilde : ZMod (p ^ M) → ℝ}
    (hα : 0 < α) (hd : 1 ≤ d) (hk₀ : k₀ ≤ d)
    (hrec : (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (k₀ : ℝ)) *
      geomCausalConv (p ^ M) ((2 : ℝ) ^ (-α * (d : ℝ))) Htilde n₀ ≤ H_next)
    (hH_nn : ∀ n, 0 ≤ Htilde n) :
    (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (d : ℝ)) *
      geomCausalConv (p ^ M) ((2 : ℝ) ^ (-α * (d : ℝ))) (poleCapSignal Htilde tau) n₀ ≤
      H_next := by
  set q : ℝ := (2 : ℝ) ^ (-α * (d : ℝ))
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (by have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd; nlinarith)
  have h2α : 0 ≤ (2 : ℝ) ^ α - 1 := sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hα.le)
  have hpref : 0 ≤ (p : ℝ) * ((2 : ℝ) ^ α - 1) := mul_nonneg (Nat.cast_nonneg p) h2α
  have hpow_k : q ≤ (2 : ℝ) ^ (-α * (k₀ : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by have : (k₀ : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hk₀; nlinarith)
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (p ^ M), q ^ j * Htilde (n₀ + (j : ZMod (p ^ M))) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg hq0 j) (hH_nn _)
  have hgc_nn : 0 ≤ geomCausalConv (p ^ M) q Htilde n₀ :=
    mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (pow_lt_one₀ hq0 hq1 (NeZero.ne _)).le)) hsum_nn
  have hmono := geomCausalConv_mono hq0 hq1 (fun n => poleCapSignal_le_orig Htilde tau n) n₀
  have h1 := mul_le_mul_of_nonneg_left hmono (mul_nonneg hpref hq0)
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_k hpref) hgc_nn
  exact (h1.trans h2).trans hrec

/-- Exact Fejer-to-geometric causal convolution lower bound:
`q ^ (2 * J - 2) * J * ∑_{j=0}^{2J-2} K_J^{causal}(j) * f(n₀ + j) ≤ geomCausalConv N q f n₀`. -/
theorem fejer_causal_le_geomCausalConv {N J : ℕ} [NeZero N]
    (hJ1 : 1 ≤ J) (hJN : 2 * J - 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {f : ZMod N → ℝ} (hf_nn : ∀ n, 0 ≤ f n) (n₀ : ZMod N) :
    q ^ (2 * J - 2) * (J : ℝ) *
      ∑ j ∈ Finset.range (2 * J - 1), fejerKernelCausal J j * f (n₀ + (j : ZMod N)) ≤
      geomCausalConv N q f n₀ := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ1
  have hden_ge1 : 1 ≤ (1 - q ^ N)⁻¹ := by
    have hqN_lt : q ^ N < 1 := pow_lt_one₀ hq0 hq1 (NeZero.ne N)
    have hpos : 0 < 1 - q ^ N := sub_pos.mpr hqN_lt
    exact (one_le_inv₀ hpos).mpr (by linarith [pow_nonneg hq0 N])
  have hJK_le1 : ∀ j : ℕ, (J : ℝ) * fejerKernelCausal J j ≤ 1 := fun j => by
    unfold fejerKernelCausal
    have hmin_le : (min (j + 1) (2 * J - 1 - j) : ℕ) ≤ J := by omega
    have hmin_r : ((min (j + 1) (2 * J - 1 - j) : ℕ) : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr hmin_le
    calc (J : ℝ) * (((min (j + 1) (2 * J - 1 - j) : ℕ) : ℝ) / (J : ℝ) ^ 2)
        = ((min (j + 1) (2 * J - 1 - j) : ℕ) : ℝ) / (J : ℝ) := by field_simp [hJ_pos.ne']
      _ ≤ (J : ℝ) / (J : ℝ) := div_le_div_of_nonneg_right hmin_r hJ_pos.le
      _ = 1 := div_self hJ_pos.ne'
  have hterm : ∀ j ∈ Finset.range (2 * J - 1),
      q ^ (2 * J - 2) * (J : ℝ) * (fejerKernelCausal J j * f (n₀ + (j : ZMod N))) ≤
        q ^ j * f (n₀ + (j : ZMod N)) := fun j hj => by
    have hj_le : j ≤ 2 * J - 2 := by have := Finset.mem_range.mp hj; omega
    have hqj : q ^ (2 * J - 2) ≤ q ^ j := pow_le_pow_of_le_one hq0 hq1.le hj_le
    have hcoeff : q ^ (2 * J - 2) * ((J : ℝ) * fejerKernelCausal J j) ≤ q ^ j * 1 :=
      mul_le_mul hqj (hJK_le1 j)
        (mul_nonneg hJ_pos.le (by unfold fejerKernelCausal; positivity)) (pow_nonneg hq0 j)
    calc q ^ (2 * J - 2) * (J : ℝ) * (fejerKernelCausal J j * f (n₀ + (j : ZMod N)))
        = (q ^ (2 * J - 2) * ((J : ℝ) * fejerKernelCausal J j)) * f (n₀ + (j : ZMod N)) := by ring
      _ ≤ (q ^ j * 1) * f (n₀ + (j : ZMod N)) := mul_le_mul_of_nonneg_right hcoeff (hf_nn _)
      _ = q ^ j * f (n₀ + (j : ZMod N)) := by ring
  have hsum_le : q ^ (2 * J - 2) * (J : ℝ) *
      ∑ j ∈ Finset.range (2 * J - 1), fejerKernelCausal J j * f (n₀ + (j : ZMod N)) ≤
      ∑ j ∈ Finset.range N, q ^ j * f (n₀ + (j : ZMod N)) := by
    calc q ^ (2 * J - 2) * (J : ℝ) *
            ∑ j ∈ Finset.range (2 * J - 1), fejerKernelCausal J j * f (n₀ + (j : ZMod N))
        = ∑ j ∈ Finset.range (2 * J - 1),
            q ^ (2 * J - 2) * (J : ℝ) * (fejerKernelCausal J j * f (n₀ + (j : ZMod N))) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ Finset.range (2 * J - 1), q ^ j * f (n₀ + (j : ZMod N)) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ j ∈ Finset.range N, q ^ j * f (n₀ + (j : ZMod N)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hJN)
            fun j _ _ => mul_nonneg (pow_nonneg hq0 j) (hf_nn _)
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, q ^ j * f (n₀ + (j : ZMod N)) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg hq0 j) (hf_nn _)
  unfold geomCausalConv
  calc q ^ (2 * J - 2) * (J : ℝ) *
          ∑ j ∈ Finset.range (2 * J - 1), fejerKernelCausal J j * f (n₀ + (j : ZMod N))
      ≤ ∑ j ∈ Finset.range N, q ^ j * f (n₀ + (j : ZMod N)) := hsum_le
    _ = 1 * ∑ j ∈ Finset.range N, q ^ j * f (n₀ + (j : ZMod N)) := (one_mul _).symm
    _ ≤ (1 - q ^ N)⁻¹ * ∑ j ∈ Finset.range N, q ^ j * f (n₀ + (j : ZMod N)) :=
        mul_le_mul_of_nonneg_right hden_ge1 hsum_nn

/-- **Exact 1-step pole-capped Fejer-discrepancy lower bound on `H_next`:**
`p * (2^α - 1) * q_d ^ (2 * J - 1) * J * (1 - D_M(τ, J)) * μ(f_{M, τ}) ≤ H_next`. -/
theorem pole_capped_odometer_fejer_lower_bound {p M d J k₀ : ℕ} [NeZero (p ^ M)]
    {α tau H_next : ℝ} {n₀ : ZMod (p ^ M)} {Htilde : ZMod (p ^ M) → ℝ}
    (hα : 0 < α) (hd : 1 ≤ d) (hJ1 : 1 ≤ J) (hJN : 2 * J - 1 ≤ p ^ M) (hk₀ : k₀ ≤ d)
    (hτ : 0 ≤ tau) (hH_nn : ∀ n, 0 ≤ Htilde n)
    (hμ : 0 < zmodMean (p ^ M) (poleCapSignal Htilde tau))
    (hrec : (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (k₀ : ℝ)) *
      geomCausalConv (p ^ M) ((2 : ℝ) ^ (-α * (d : ℝ))) Htilde n₀ ≤ H_next) :
    let q_d : ℝ := (2 : ℝ) ^ (-α * (d : ℝ))
    let f_tau : ZMod (p ^ M) → ℝ := poleCapSignal Htilde tau
    (p : ℝ) * ((2 : ℝ) ^ α - 1) * q_d ^ (2 * J - 1) * (J : ℝ) *
      (1 - fejerDiscrepancy (p ^ M) f_tau J) * zmodMean (p ^ M) f_tau ≤ H_next := by
  intro q_d f_tau
  have hq0 : 0 ≤ q_d := Real.rpow_nonneg (by norm_num) _
  have hq1 : q_d < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (by have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd; nlinarith)
  have h2α : 0 ≤ (2 : ℝ) ^ α - 1 := sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hα.le)
  have hpref : 0 ≤ (p : ℝ) * ((2 : ℝ) ^ α - 1) := mul_nonneg (Nat.cast_nonneg p) h2α
  have hgeom := pole_capped_odometer_geom_lower_bound (tau := tau) hα hd hk₀ hrec hH_nn
  have hfc := fejer_causal_le_geomCausalConv hJ1 hJN hq0 hq1
    (fun n => poleCapSignal_nonneg hH_nn hτ n) n₀
  have hshift := fejer_causal_eq_sym_conv hJ1 hJN f_tau n₀
  have hdisc := fejerConv_discrepancy_lower_bound f_tau hJ1 hJN hμ
    (n₀ + ((J - 1 : ℕ) : ZMod (p ^ M)))
  have hq_pow : q_d ^ (2 * J - 1) = q_d * q_d ^ (2 * J - 2) := by
    rw [show 2 * J - 1 = (2 * J - 2) + 1 by omega, pow_succ]; ring
  calc (p : ℝ) * ((2 : ℝ) ^ α - 1) * q_d ^ (2 * J - 1) * (J : ℝ) *
        (1 - fejerDiscrepancy (p ^ M) f_tau J) * zmodMean (p ^ M) f_tau
      = (p : ℝ) * ((2 : ℝ) ^ α - 1) * q_d *
          (q_d ^ (2 * J - 2) * (J : ℝ) *
            ((1 - fejerDiscrepancy (p ^ M) f_tau J) * zmodMean (p ^ M) f_tau)) := by
          rw [hq_pow]; ring
    _ ≤ (p : ℝ) * ((2 : ℝ) ^ α - 1) * q_d *
          (q_d ^ (2 * J - 2) * (J : ℝ) *
            realConv (p ^ M) (fejerKernel (p ^ M) J) f_tau
              (n₀ + ((J - 1 : ℕ) : ZMod (p ^ M)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hdisc (mul_nonneg (pow_nonneg hq0 _) (Nat.cast_nonneg J)))
          (mul_nonneg hpref hq0)
    _ = (p : ℝ) * ((2 : ℝ) ^ α - 1) * q_d *
          (q_d ^ (2 * J - 2) * (J : ℝ) *
            ∑ j ∈ Finset.range (2 * J - 1), fejerKernelCausal J j * f_tau (n₀ + (j : ZMod (p ^ M)))) := by
        rw [← hshift]
    _ ≤ (p : ℝ) * ((2 : ℝ) ^ α - 1) * q_d * geomCausalConv (p ^ M) q_d f_tau n₀ :=
        mul_le_mul_of_nonneg_left hfc (mul_nonneg hpref hq0)
    _ ≤ H_next := hgeom

/-- Cauchy-Schwarz corollary using `D_M^{(2)}(τ, J)` (`fejerDiscrepancyCS`). -/
theorem pole_capped_odometer_fejer_CS_lower_bound {p M d J k₀ : ℕ} [NeZero (p ^ M)]
    {α tau H_next : ℝ} {n₀ : ZMod (p ^ M)} {Htilde : ZMod (p ^ M) → ℝ}
    (hα : 0 < α) (hd : 1 ≤ d) (hJ1 : 1 ≤ J) (hJN : 2 * J - 1 ≤ p ^ M) (hk₀ : k₀ ≤ d)
    (hτ : 0 ≤ tau) (hH_nn : ∀ n, 0 ≤ Htilde n)
    (hμ : 0 < zmodMean (p ^ M) (poleCapSignal Htilde tau))
    (hrec : (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (k₀ : ℝ)) *
      geomCausalConv (p ^ M) ((2 : ℝ) ^ (-α * (d : ℝ))) Htilde n₀ ≤ H_next) :
    let q_d : ℝ := (2 : ℝ) ^ (-α * (d : ℝ))
    let f_tau : ZMod (p ^ M) → ℝ := poleCapSignal Htilde tau
    (p : ℝ) * ((2 : ℝ) ^ α - 1) * q_d ^ (2 * J - 1) * (J : ℝ) *
      (1 - fejerDiscrepancyCS (p ^ M) f_tau J) * zmodMean (p ^ M) f_tau ≤ H_next := by
  intro q_d f_tau
  have hq0 : 0 ≤ q_d := Real.rpow_nonneg (by norm_num) _
  have h2α : 0 ≤ (2 : ℝ) ^ α - 1 := sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hα.le)
  have hcs := fejerDiscrepancy_le_CS (J := J) f_tau hμ
  have hstep := pole_capped_odometer_fejer_lower_bound hα hd hJ1 hJN hk₀ hτ hH_nn hμ hrec
  have hfac_nn : 0 ≤ (p : ℝ) * ((2 : ℝ) ^ α - 1) * q_d ^ (2 * J - 1) * (J : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg p) h2α) (pow_nonneg hq0 _))
      (Nat.cast_nonneg J)
  have hcmp : (1 - fejerDiscrepancyCS (p ^ M) f_tau J) * zmodMean (p ^ M) f_tau ≤
      (1 - fejerDiscrepancy (p ^ M) f_tau J) * zmodMean (p ^ M) f_tau :=
    mul_le_mul_of_nonneg_right (by linarith) hμ.le
  calc (p : ℝ) * ((2 : ℝ) ^ α - 1) * q_d ^ (2 * J - 1) * (J : ℝ) *
        (1 - fejerDiscrepancyCS (p ^ M) f_tau J) * zmodMean (p ^ M) f_tau
      = (p : ℝ) * ((2 : ℝ) ^ α - 1) * q_d ^ (2 * J - 1) * (J : ℝ) *
          ((1 - fejerDiscrepancyCS (p ^ M) f_tau J) * zmodMean (p ^ M) f_tau) := by ring
    _ ≤ (p : ℝ) * ((2 : ℝ) ^ α - 1) * q_d ^ (2 * J - 1) * (J : ℝ) *
          ((1 - fejerDiscrepancy (p ^ M) f_tau J) * zmodMean (p ^ M) f_tau) :=
        mul_le_mul_of_nonneg_left hcmp hfac_nn
    _ ≤ H_next := by simpa only [mul_assoc] using hstep

/-- **Exact geometric Wiener lower bound on `H_next`:**
`p * (2^α - 1) * (q_d / (1 - q_d)) * (1 - W_M(τ)) * μ(f_{M, τ}) ≤ H_next`. -/
theorem pole_capped_odometer_wiener_lower_bound {p M d k₀ : ℕ} [NeZero (p ^ M)]
    {α tau H_next : ℝ} {n₀ : ZMod (p ^ M)} {Htilde : ZMod (p ^ M) → ℝ}
    (hα : 0 < α) (hd : 1 ≤ d) (hk₀ : k₀ ≤ d) (hH_nn : ∀ n, 0 ≤ Htilde n)
    (hμ : 0 < zmodMean (p ^ M) (poleCapSignal Htilde tau))
    (hrec : (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (k₀ : ℝ)) *
      geomCausalConv (p ^ M) ((2 : ℝ) ^ (-α * (d : ℝ))) Htilde n₀ ≤ H_next) :
    let q_d : ℝ := (2 : ℝ) ^ (-α * (d : ℝ))
    let f_tau : ZMod (p ^ M) → ℝ := poleCapSignal Htilde tau
    (p : ℝ) * ((2 : ℝ) ^ α - 1) * (q_d / (1 - q_d)) *
      (1 - geomWienerRatio (p ^ M) f_tau q_d) * zmodMean (p ^ M) f_tau ≤ H_next := by
  intro q_d f_tau
  have hq0 : 0 ≤ q_d := Real.rpow_nonneg (by norm_num) _
  have hq1 : q_d < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (by have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd; nlinarith)
  have h2α : 0 ≤ (2 : ℝ) ^ α - 1 := sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hα.le)
  have hpref : 0 ≤ (p : ℝ) * ((2 : ℝ) ^ α - 1) := mul_nonneg (Nat.cast_nonneg p) h2α
  have hgeom := pole_capped_odometer_geom_lower_bound (tau := tau) hα hd hk₀ hrec hH_nn
  have hw := geomCausalConv_wiener_lower_bound f_tau hq0 hq1 hμ n₀
  calc (p : ℝ) * ((2 : ℝ) ^ α - 1) * (q_d / (1 - q_d)) *
        (1 - geomWienerRatio (p ^ M) f_tau q_d) * zmodMean (p ^ M) f_tau
      = (p : ℝ) * ((2 : ℝ) ^ α - 1) * q_d *
          (((1 - geomWienerRatio (p ^ M) f_tau q_d) / (1 - q_d)) * zmodMean (p ^ M) f_tau) := by
          ring
    _ ≤ (p : ℝ) * ((2 : ℝ) ^ α - 1) * q_d * geomCausalConv (p ^ M) q_d f_tau n₀ :=
        mul_le_mul_of_nonneg_left hw (mul_nonneg hpref hq0)
    _ ≤ H_next := hgeom

/-! ## 3. Conditional `SB #676` `Q1` Bridge (`collatz_conjecture_closed = false`) -/

/-- Helper reducing a Fejer-discrepancy uniform hypothesis to `SB #707`'s escape hypothesis. -/
lemma fejer_discrepancy_to_sb707_escape {p d : ℕ} [NeZero p] {α c₀ : ℝ}
    {tau : ℕ → ℝ} {J : ℕ → ℕ} {Htilde : ∀ M : ℕ, ZMod (p ^ M) → ℝ}
    {H : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hα : 0 < α) (hd : 1 ≤ d) (hc₀ : 0 < c₀)
    (hJ_bounds : ∀ᶠ M : ℕ in atTop, 1 ≤ J M ∧ 2 * J M - 1 ≤ p ^ M)
    (hJ_lim : Tendsto (fun M : ℕ => (J M : ℝ) / (M : ℝ)) atTop (nhds 0))
    (hτ_nn : ∀ᶠ M : ℕ in atTop, 0 ≤ tau M)
    (hH_nn : ∀ᶠ M : ℕ in atTop, ∀ n, 0 ≤ Htilde M n)
    (hμ_subexp : ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop,
      (p : ℝ) ^ (-ε * (M : ℝ)) ≤ zmodMean (p ^ M) (poleCapSignal (Htilde M) (tau M)))
    (hD_le : ∀ᶠ M : ℕ in atTop,
      fejerDiscrepancy (p ^ M) (poleCapSignal (Htilde M) (tau M)) (J M) ≤ 1 - c₀)
    (hrec : ∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + (M + 1)),
      ∃ (k₀ : ℕ) (n₀ : ZMod (p ^ M)), k₀ ≤ d ∧
        (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (k₀ : ℝ)) *
          geomCausalConv (p ^ M) ((2 : ℝ) ^ (-α * (d : ℝ))) (Htilde M) n₀ ≤ H (M + 1) r) :
    ∀ ε : ℝ, 0 < ε → ∃ (τ' : ℕ → ℝ) (J' : ℕ → ℕ),
      (∀ᶠ M : ℕ in atTop, (p : ℝ) ^ (-ε * (M : ℝ)) ≤ τ' M) ∧
      Tendsto (fun M : ℕ => (J' M : ℝ) / (M : ℝ)) atTop (nhds 0) ∧
      (∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + M),
        (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (d : ℝ)) * τ' M *
          (2 : ℝ) ^ (-α * (d : ℝ) * (J' M : ℝ)) ≤ H M r) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have h2α_pos : 0 < (2 : ℝ) ^ α - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hα)
  intro ε hε
  let τ' : ℕ → ℝ := fun k => match k with
    | 0 => 0
    | M + 1 => c₀ * zmodMean (p ^ M) (poleCapSignal (Htilde M) (tau M))
  let J' : ℕ → ℕ := fun k => match k with
    | 0 => 0
    | M + 1 => 2 * J M
  refine ⟨τ', J', ?_, ?_, ?_⟩
  · have hμ_ev := hμ_subexp (ε / 2) (by linarith)
    have hlog_ev : ∀ᶠ M : ℕ in atTop,
        -(ε / 2 * Real.log (p : ℝ)) ≤ (Real.log c₀ - ε * Real.log (p : ℝ)) / (M : ℝ) := by
      have hlim : Tendsto (fun M : ℕ => (Real.log c₀ - ε * Real.log (p : ℝ)) / (M : ℝ))
          atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      exact hlim.eventually (le_mem_nhds (by nlinarith))
    have hshift : ∀ᶠ M : ℕ in atTop, (p : ℝ) ^ (-ε * ((M + 1 : ℕ) : ℝ)) ≤ τ' (M + 1) := by
      filter_upwards [eventually_ge_atTop 1, hμ_ev, hlog_ev] with M hM1 hμM hlogM
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
      have hmul := mul_le_mul_of_nonneg_right hlogM hM_pos.le
      rw [div_mul_cancel₀ _ hM_pos.ne'] at hmul
      have hpow_le : (p : ℝ) ^ (-ε * ((M + 1 : ℕ) : ℝ)) ≤
          c₀ * (p : ℝ) ^ (-(ε / 2) * (M : ℝ)) := by
        refine (Real.log_le_log_iff (Real.rpow_pos_of_pos hp_pos _)
          (mul_pos hc₀ (Real.rpow_pos_of_pos hp_pos _))).mp ?_
        rw [Real.log_rpow hp_pos, Real.log_mul hc₀.ne' (Real.rpow_pos_of_pos hp_pos _).ne',
            Real.log_rpow hp_pos, Nat.cast_add, Nat.cast_one]
        nlinarith [hmul]
      exact hpow_le.trans (mul_le_mul_of_nonneg_left hμM hc₀.le)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hshift
    exact eventually_atTop.mpr ⟨N + 1, fun k hk => by
      cases k with
      | zero => omega
      | succ M => exact hN M (by omega)⟩
  · have hscaled : Tendsto (fun M : ℕ => 2 * ((J M : ℝ) / (M : ℝ))) atTop (nhds 0) := by
      simpa [mul_zero] using hJ_lim.const_mul 2
    have hshift_lim : Tendsto (fun M : ℕ => (J' (M + 1) : ℝ) / ((M + 1 : ℕ) : ℝ))
        atTop (nhds 0) := by
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ hscaled
      filter_upwards [eventually_ge_atTop 1] with M hM1
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
      simp only [J', Nat.cast_mul, Nat.cast_ofNat]
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hM_pos (by push_cast; linarith))
        (by norm_num)
    exact (tendsto_add_atTop_iff_nat 1).mp hshift_lim
  · have hμ_pos_ev : ∀ᶠ M : ℕ in atTop,
        0 < zmodMean (p ^ M) (poleCapSignal (Htilde M) (tau M)) :=
      (hμ_subexp 1 one_pos).mono fun M hM => lt_of_lt_of_le (Real.rpow_pos_of_pos hp_pos _) hM
    have hshift : ∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + (M + 1)),
        (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (d : ℝ)) * τ' (M + 1) *
          (2 : ℝ) ^ (-α * (d : ℝ) * (J' (M + 1) : ℝ)) ≤ H (M + 1) r := by
      filter_upwards [hJ_bounds, hτ_nn, hH_nn, hμ_pos_ev, hD_le, hrec]
        with M ⟨hJ1, hJN⟩ hτM hHM hμM hDM hrecM r hr
      rcases hrecM r hr with ⟨k₀, n₀, hk₀, hre⟩
      have hf := pole_capped_odometer_fejer_lower_bound hα hd hJ1 hJN hk₀ hτM hHM hμM hre
      set q_d : ℝ := (2 : ℝ) ^ (-α * (d : ℝ))
      have hq0 : 0 ≤ q_d := Real.rpow_nonneg (by norm_num) _
      have hq_exp : (2 : ℝ) ^ (-α * (d : ℝ) * (J' (M + 1) : ℝ)) ≤ q_d ^ (2 * J M - 2) := by
        rw [show q_d ^ (2 * J M - 2) = (2 : ℝ) ^ (-α * (d : ℝ) * ((2 * J M - 2 : ℕ) : ℝ)) by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
        have hle : ((2 * J M - 2 : ℕ) : ℝ) ≤ (J' (M + 1) : ℝ) := by
          exact_mod_cast (show 2 * J M - 2 ≤ 2 * J M by omega)
        have : 0 ≤ α * (d : ℝ) := mul_nonneg hα.le (Nat.cast_nonneg d)
        nlinarith
      have hq_pow : q_d ^ (2 * J M - 1) = q_d * q_d ^ (2 * J M - 2) := by
        rw [show 2 * J M - 1 = (2 * J M - 2) + 1 by omega, pow_succ]; ring
      have hJ_ge1 : (1 : ℝ) ≤ (J M : ℝ) := by exact_mod_cast hJ1
      have hc_le : c₀ ≤ 1 - fejerDiscrepancy (p ^ M) (poleCapSignal (Htilde M) (tau M)) (J M) := by
        linarith
      have hpref : 0 ≤ (p : ℝ) * ((2 : ℝ) ^ α - 1) * q_d :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg p) h2α_pos.le) hq0
      have hmid : q_d ^ (2 * J M - 2) * c₀ ≤
          q_d ^ (2 * J M - 2) * (J M : ℝ) *
            (1 - fejerDiscrepancy (p ^ M) (poleCapSignal (Htilde M) (tau M)) (J M)) := by
        calc q_d ^ (2 * J M - 2) * c₀
            = q_d ^ (2 * J M - 2) * 1 * c₀ := by ring
          _ ≤ q_d ^ (2 * J M - 2) * (J M : ℝ) *
                (1 - fejerDiscrepancy (p ^ M) (poleCapSignal (Htilde M) (tau M)) (J M)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hJ_ge1 (pow_nonneg hq0 _)) hc_le hc₀.le
                (mul_nonneg (pow_nonneg hq0 _) (Nat.cast_nonneg _))
      calc (p : ℝ) * ((2 : ℝ) ^ α - 1) * q_d * τ' (M + 1) *
            (2 : ℝ) ^ (-α * (d : ℝ) * (J' (M + 1) : ℝ))
          = (p : ℝ) * ((2 : ℝ) ^ α - 1) * q_d *
              ((2 : ℝ) ^ (-α * (d : ℝ) * (J' (M + 1) : ℝ)) * c₀ *
                zmodMean (p ^ M) (poleCapSignal (Htilde M) (tau M))) := by
              show _ = _ * (_ * c₀ * _); ring
        _ ≤ (p : ℝ) * ((2 : ℝ) ^ α - 1) * q_d *
              (q_d ^ (2 * J M - 2) * c₀ *
                zmodMean (p ^ M) (poleCapSignal (Htilde M) (tau M))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq_exp hc₀.le) hμM.le) hpref
        _ ≤ (p : ℝ) * ((2 : ℝ) ^ α - 1) * q_d *
              (q_d ^ (2 * J M - 2) * (J M : ℝ) *
                (1 - fejerDiscrepancy (p ^ M) (poleCapSignal (Htilde M) (tau M)) (J M)) *
                zmodMean (p ^ M) (poleCapSignal (Htilde M) (tau M))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmid hμM.le) hpref
        _ = (p : ℝ) * ((2 : ℝ) ^ α - 1) * q_d ^ (2 * J M - 1) * (J M : ℝ) *
              (1 - fejerDiscrepancy (p ^ M) (poleCapSignal (Htilde M) (tau M)) (J M)) *
              zmodMean (p ^ M) (poleCapSignal (Htilde M) (tau M)) := by rw [hq_pow]; ring
        _ ≤ H (M + 1) r := hf
    obtain ⟨N, hN⟩ := eventually_atTop.mp hshift
    exact eventually_atTop.mpr ⟨N + 1, fun k hk => by
      cases k with
      | zero => omega
      | succ M => exact hN M (by omega)⟩

/-- **Conditional `EventuallySubexpMin` deduction from uniform Fejer discrepancy `< 1`.** -/
theorem fejer_discrepancy_implies_subexp_min {p d : ℕ} [NeZero p] {α c₀ : ℝ}
    {tau : ℕ → ℝ} {J : ℕ → ℕ} {Htilde : ∀ M : ℕ, ZMod (p ^ M) → ℝ}
    {H : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hα : 0 < α) (hd : 1 ≤ d) (hc₀ : 0 < c₀)
    (hJ_bounds : ∀ᶠ M : ℕ in atTop, 1 ≤ J M ∧ 2 * J M - 1 ≤ p ^ M)
    (hJ_lim : Tendsto (fun M : ℕ => (J M : ℝ) / (M : ℝ)) atTop (nhds 0))
    (hτ_nn : ∀ᶠ M : ℕ in atTop, 0 ≤ tau M)
    (hH_nn : ∀ᶠ M : ℕ in atTop, ∀ n, 0 ≤ Htilde M n)
    (hμ_subexp : ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop,
      (p : ℝ) ^ (-ε * (M : ℝ)) ≤ zmodMean (p ^ M) (poleCapSignal (Htilde M) (tau M)))
    (hD_le : ∀ᶠ M : ℕ in atTop,
      fejerDiscrepancy (p ^ M) (poleCapSignal (Htilde M) (tau M)) (J M) ≤ 1 - c₀)
    (hrec : ∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + (M + 1)),
      ∃ (k₀ : ℕ) (n₀ : ZMod (p ^ M)), k₀ ≤ d ∧
        (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (k₀ : ℝ)) *
          geomCausalConv (p ^ M) ((2 : ℝ) ^ (-α * (d : ℝ))) (Htilde M) n₀ ≤ H (M + 1) r) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + M),
      (p : ℝ) ^ (-δ * (M : ℝ)) ≤ H M r :=
  escape_subexp_min_of_forall_eps hp hα
    (fejer_discrepancy_to_sb707_escape hp hα hd hc₀ hJ_bounds hJ_lim hτ_nn hH_nn
      hμ_subexp hD_le hrec)

/-- **Conditional `SB #676` `Q1` bridge (`fekete_floor_one_iff_eventually_subexp_min_stat`):**
If for some `c₀ > 0` there exist `J_M = o(M)`, `τ_M ≥ 0`, and `μ(f_{M, τ_M}) ≥ p^{-o(M)}`
with `D_M(τ_M, J_M) ≤ 1 - c₀` eventually, then `feketeKrasikovFloor p α = 1`. -/
theorem fejer_discrepancy_implies_fekete_floor_one {p d : ℕ} [NeZero p] {α c₀ : ℝ}
    {tau : ℕ → ℝ} {J : ℕ → ℕ} {Htilde : ∀ M : ℕ, ZMod (p ^ M) → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) (hd : 1 ≤ d) (hc₀ : 0 < c₀)
    (hpos : ∀ M : ℕ, 1 ≤ M → 0 < minSyracuseDensity p 1 α M)
    (hJ_bounds : ∀ᶠ M : ℕ in atTop, 1 ≤ J M ∧ 2 * J M - 1 ≤ p ^ M)
    (hJ_lim : Tendsto (fun M : ℕ => (J M : ℝ) / (M : ℝ)) atTop (nhds 0))
    (hτ_nn : ∀ᶠ M : ℕ in atTop, 0 ≤ tau M)
    (hH_nn : ∀ᶠ M : ℕ in atTop, ∀ n, 0 ≤ Htilde M n)
    (hμ_subexp : ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop,
      (p : ℝ) ^ (-ε * (M : ℝ)) ≤ zmodMean (p ^ M) (poleCapSignal (Htilde M) (tau M)))
    (hD_le : ∀ᶠ M : ℕ in atTop,
      fejerDiscrepancy (p ^ M) (poleCapSignal (Htilde M) (tau M)) (J M) ≤ 1 - c₀)
    (hrec : ∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + (M + 1)),
      ∃ (k₀ : ℕ) (n₀ : ZMod (p ^ M)), k₀ ≤ d ∧
        (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (k₀ : ℝ)) *
          geomCausalConv (p ^ M) ((2 : ℝ) ^ (-α * (d : ℝ))) (Htilde M) n₀ ≤
            statSyracuseDensity p 1 α (M + 1) r) :
    feketeKrasikovFloor p α = 1 :=
  escape_subexp_implies_fekete_floor_one hp hp_odd hα hpos
    (fejer_discrepancy_to_sb707_escape hp hα hd hc₀ hJ_bounds hJ_lim hτ_nn hH_nn
      hμ_subexp hD_le hrec)

/-- **Hypothesis-free positivity corollary at `p = 3, α = 1`** (discharging `hpos` via `SB #676`). -/
theorem p3_one_fejer_discrepancy_implies_fekete_floor_one {c₀ : ℝ}
    {tau : ℕ → ℝ} {J : ℕ → ℕ} {Htilde : ∀ M : ℕ, ZMod (3 ^ M) → ℝ}
    (hc₀ : 0 < c₀)
    (hJ_bounds : ∀ᶠ M : ℕ in atTop, 1 ≤ J M ∧ 2 * J M - 1 ≤ 3 ^ M)
    (hJ_lim : Tendsto (fun M : ℕ => (J M : ℝ) / (M : ℝ)) atTop (nhds 0))
    (hτ_nn : ∀ᶠ M : ℕ in atTop, 0 ≤ tau M)
    (hH_nn : ∀ᶠ M : ℕ in atTop, ∀ n, 0 ≤ Htilde M n)
    (hμ_subexp : ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop,
      (3 : ℝ) ^ (-ε * (M : ℝ)) ≤ zmodMean (3 ^ M) (poleCapSignal (Htilde M) (tau M)))
    (hD_le : ∀ᶠ M : ℕ in atTop,
      fejerDiscrepancy (3 ^ M) (poleCapSignal (Htilde M) (tau M)) (J M) ≤ 1 - c₀)
    (hrec : ∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP 3 (1 + (M + 1)),
      ∃ (k₀ : ℕ) (n₀ : ZMod (3 ^ M)), k₀ ≤ 2 ∧
        (3 : ℝ) * ((2 : ℝ) ^ (1 : ℝ) - 1) * (2 : ℝ) ^ (-(1 : ℝ) * (k₀ : ℝ)) *
          geomCausalConv (3 ^ M) ((2 : ℝ) ^ (-(1 : ℝ) * (2 : ℝ))) (Htilde M) n₀ ≤
            statSyracuseDensity 3 1 1 (M + 1) r) :
    feketeKrasikovFloor 3 1 = 1 :=
  fejer_discrepancy_implies_fekete_floor_one (p := 3) (d := 2) (α := 1)
    (by decide) (by decide) one_pos (by omega) hc₀
    p3_one_seed_sandwich_and_pos_nonvacuous.2
    hJ_bounds hJ_lim hτ_nn hH_nn hμ_subexp hD_le hrec

/-- **Dead-coset falsifier (`p = 7`):** the pole-capped Fejer-discrepancy hypothesis is provably
false on `statSyracuseDensity 7 1 α` for every `α > 0` (via `SB #707` & `SB #676`). -/
theorem p7_no_fejer_discrepancy_hypothesis {d : ℕ} {α c₀ : ℝ}
    {tau : ℕ → ℝ} {J : ℕ → ℕ} {Htilde : ∀ M : ℕ, ZMod (7 ^ M) → ℝ}
    (hα : 0 < α) (hd : 1 ≤ d) (hc₀ : 0 < c₀)
    (hJ_bounds : ∀ᶠ M : ℕ in atTop, 1 ≤ J M ∧ 2 * J M - 1 ≤ 7 ^ M)
    (hJ_lim : Tendsto (fun M : ℕ => (J M : ℝ) / (M : ℝ)) atTop (nhds 0))
    (hτ_nn : ∀ᶠ M : ℕ in atTop, 0 ≤ tau M)
    (hH_nn : ∀ᶠ M : ℕ in atTop, ∀ n, 0 ≤ Htilde M n)
    (hμ_subexp : ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop,
      (7 : ℝ) ^ (-ε * (M : ℝ)) ≤ zmodMean (7 ^ M) (poleCapSignal (Htilde M) (tau M)))
    (hD_le : ∀ᶠ M : ℕ in atTop,
      fejerDiscrepancy (7 ^ M) (poleCapSignal (Htilde M) (tau M)) (J M) ≤ 1 - c₀) :
    ¬ (∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP 7 (1 + (M + 1)),
        ∃ (k₀ : ℕ) (n₀ : ZMod (7 ^ M)), k₀ ≤ d ∧
          (7 : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (k₀ : ℝ)) *
            geomCausalConv (7 ^ M) ((2 : ℝ) ^ (-α * (d : ℝ))) (Htilde M) n₀ ≤
              statSyracuseDensity 7 1 α (M + 1) r) := by
  intro hrec
  exact p7_no_escape_subexp_hypothesis (d := d) hα
    (fejer_discrepancy_to_sb707_escape (p := 7) (d := d) (by decide) hα hd hc₀
      hJ_bounds hJ_lim hτ_nn hH_nn hμ_subexp hD_le hrec)

/-! ## 4. Principal Declaration (`SB #708`) -/

/-- **Principal Declaration (`SB #708`: `krasikov_pole_capped_odometer_fejer_discrepancy_core`):**
Unconditional, non-closing Side-A theorem bundle (`collatz_conjecture_closed = false`):
symmetric triangular Fejer kernel identities (`K_J ≥ 0`, `∑ K_J = 1`, exact `L²` norm
`(2 J² + 1) / (3 J³)`, explicit triangular formula, exact non-negative DFT `K̂_J = ‖B̂_J‖² ≥ 0`),
exact Parseval, causal-to-symmetric shift, Fejer discrepancy & Cauchy-Schwarz bounds, geometric
Wiener bound, 1-step pole-capped `T_d`-odometer lower bounds on `H_{M+1}`, certified exact
rational checks (`(N, J) ∈ {(9, 2), (9, 3), (9, 4), (25, 2), (25, 3)}`), and conditional
`SB #676` `Q1` bridge with `p = 7` dead-coset falsifier. -/
theorem krasikov_pole_capped_odometer_fejer_discrepancy_core :
    -- (1) Symmetric triangular Fejer kernel exact identities & non-negative DFT
    (∀ {N J : ℕ} [NeZero N], 1 ≤ J → 2 * J - 1 ≤ N →
      (∀ m : ZMod N, 0 ≤ fejerKernel N J m ∧
        fejerKernel N J m = max (0 : ℝ) ((J : ℝ) - (cycDist N m : ℝ)) / (J : ℝ) ^ 2) ∧
      ∑ m : ZMod N, fejerKernel N J m = 1 ∧
      ∑ m : ZMod N, (fejerKernel N J m) ^ 2 = (2 * (J : ℝ) ^ 2 + 1) / (3 * (J : ℝ) ^ 3) ∧
      (∀ r : ZMod N, probAddFT N (fun m => (fejerKernel N J m : ℂ)) r = (fejerHat N J r : ℂ) ∧
        0 ≤ fejerHat N J r) ∧
      fejerHat N J 0 = 1) ∧
    -- (2) Exact Parseval, Fejer DFT L² identity, & causal-to-symmetric shift
    (∀ {N J : ℕ} [NeZero N], 1 ≤ J → 2 * J - 1 ≤ N → ∀ f : ZMod N → ℝ,
      ∑ r : ZMod N, ‖realAddDFT N f r‖ ^ 2 = (N : ℝ)⁻¹ * ∑ n : ZMod N, (f n) ^ 2 ∧
      ∑ r ∈ Finset.univ.erase (0 : ZMod N), (fejerHat N J r) ^ 2 =
        (N : ℝ) * ((2 * (J : ℝ) ^ 2 + 1) / (3 * (J : ℝ) ^ 3)) - 1 ∧
      ∀ n₀ : ZMod N,
        ∑ j ∈ Finset.range (2 * J - 1), fejerKernelCausal J j * f (n₀ + (j : ZMod N)) =
          realConv N (fejerKernel N J) f (n₀ + ((J - 1 : ℕ) : ZMod N))) ∧
    -- (3) Certified exact rational checks matching Wave L28's Fraction oracle
    ((∑ m : ZMod 9, (fejerKernelQ 9 2 m) ^ 2 = 3 / 8) ∧
     (∑ m : ZMod 9, (fejerKernelQ 9 3 m) ^ 2 = 19 / 81) ∧
     (∑ m : ZMod 9, (fejerKernelQ 9 4 m) ^ 2 = 11 / 64) ∧
     (∑ m : ZMod 25, (fejerKernelQ 25 2 m) ^ 2 = 3 / 8) ∧
     (∑ m : ZMod 25, (fejerKernelQ 25 3 m) ^ 2 = 19 / 81)) ∧
    -- (4) Exact 1-step pole-capped Fejer & Wiener lower bounds on H_next
    (∀ {p M d J k₀ : ℕ} [NeZero (p ^ M)] {α tau H_next : ℝ} {n₀ : ZMod (p ^ M)}
      {Htilde : ZMod (p ^ M) → ℝ},
      0 < α → 1 ≤ d → 1 ≤ J → 2 * J - 1 ≤ p ^ M → k₀ ≤ d → 0 ≤ tau →
      (∀ n, 0 ≤ Htilde n) → 0 < zmodMean (p ^ M) (poleCapSignal Htilde tau) →
      (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-α * (k₀ : ℝ)) *
        geomCausalConv (p ^ M) ((2 : ℝ) ^ (-α * (d : ℝ))) Htilde n₀ ≤ H_next →
      let q_d : ℝ := (2 : ℝ) ^ (-α * (d : ℝ))
      let f_tau : ZMod (p ^ M) → ℝ := poleCapSignal Htilde tau
      (p : ℝ) * ((2 : ℝ) ^ α - 1) * q_d ^ (2 * J - 1) * (J : ℝ) *
        (1 - fejerDiscrepancy (p ^ M) f_tau J) * zmodMean (p ^ M) f_tau ≤ H_next ∧
      (p : ℝ) * ((2 : ℝ) ^ α - 1) * q_d ^ (2 * J - 1) * (J : ℝ) *
        (1 - fejerDiscrepancyCS (p ^ M) f_tau J) * zmodMean (p ^ M) f_tau ≤ H_next ∧
      (p : ℝ) * ((2 : ℝ) ^ α - 1) * (q_d / (1 - q_d)) *
        (1 - geomWienerRatio (p ^ M) f_tau q_d) * zmodMean (p ^ M) f_tau ≤ H_next) ∧
    -- (5) Conditional SB #676 Q1 bridge at p = 3, α = 1
    (∀ {c₀ : ℝ} {tau : ℕ → ℝ} {J : ℕ → ℕ} {Htilde : ∀ M : ℕ, ZMod (3 ^ M) → ℝ},
      0 < c₀ →
      (∀ᶠ M : ℕ in atTop, 1 ≤ J M ∧ 2 * J M - 1 ≤ 3 ^ M) →
      Tendsto (fun M : ℕ => (J M : ℝ) / (M : ℝ)) atTop (nhds 0) →
      (∀ᶠ M : ℕ in atTop, 0 ≤ tau M) →
      (∀ᶠ M : ℕ in atTop, ∀ n, 0 ≤ Htilde M n) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop,
        (3 : ℝ) ^ (-ε * (M : ℝ)) ≤ zmodMean (3 ^ M) (poleCapSignal (Htilde M) (tau M))) →
      (∀ᶠ M : ℕ in atTop,
        fejerDiscrepancy (3 ^ M) (poleCapSignal (Htilde M) (tau M)) (J M) ≤ 1 - c₀) →
      (∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP 3 (1 + (M + 1)),
        ∃ (k₀ : ℕ) (n₀ : ZMod (3 ^ M)), k₀ ≤ 2 ∧
          (3 : ℝ) * ((2 : ℝ) ^ (1 : ℝ) - 1) * (2 : ℝ) ^ (-(1 : ℝ) * (k₀ : ℝ)) *
            geomCausalConv (3 ^ M) ((2 : ℝ) ^ (-(1 : ℝ) * (2 : ℝ))) (Htilde M) n₀ ≤
              statSyracuseDensity 3 1 1 (M + 1) r) →
      feketeKrasikovFloor 3 1 = 1) :=
  ⟨fun hJ1 hJN =>
    ⟨fun m => ⟨fejerKernel_nonneg m, fejerKernel_eq_triangular hJ1 hJN m⟩,
     fejerKernel_sum_eq_one hJ1 hJN,
     fejerKernel_sum_sq_eq hJ1 hJN,
     fun r => ⟨probAddFT_fejerKernel_eq_norm_sq r, fejerHat_nonneg r⟩,
     fejerHat_zero hJ1 (by omega)⟩,
   fun hJ1 hJN f =>
    ⟨parseval_realAddDFT f,
     sum_fejerHat_sq_erase_zero hJ1 hJN,
     fun n₀ => fejer_causal_eq_sym_conv hJ1 hJN f n₀⟩,
   ⟨certified_fejer_rational_checks.1.2,
    certified_fejer_rational_checks.2.1.2,
    certified_fejer_rational_checks.2.2.1.2,
    certified_fejer_rational_checks.2.2.2.1.2,
    certified_fejer_rational_checks.2.2.2.2.2⟩,
   fun hα hd hJ1 hJN hk₀ hτ hH hμ hrec =>
    ⟨pole_capped_odometer_fejer_lower_bound hα hd hJ1 hJN hk₀ hτ hH hμ hrec,
     pole_capped_odometer_fejer_CS_lower_bound hα hd hJ1 hJN hk₀ hτ hH hμ hrec,
     pole_capped_odometer_wiener_lower_bound hα hd hk₀ hH hμ hrec⟩,
   fun hc₀ hJb hJl hτ hH hμ hD hrec =>
    p3_one_fejer_discrepancy_implies_fekete_floor_one hc₀ hJb hJl hτ hH hμ hD hrec⟩

end

end CollatzAnalytic.KrasikovPoleCappedOdometerFejerDiscrepancyCore

-- APAF Bioinformatics | KrasikovPoleCappedOdometerFejerDiscrepancyCore.lean | Approved | 2026-12-27
