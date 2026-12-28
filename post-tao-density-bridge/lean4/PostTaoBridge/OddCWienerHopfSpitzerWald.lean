/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import PostTaoBridge.OddCWienerHopfSpitzerBase

/-!
# Exact `p = 3` Wald Mean, Second-Moment, & Variance Brackets (`PT #320` Wald)

Builds directly on `OddCWienerHopfSpitzerBase` (zero `MeasureTheory`, zero `PT #298`,
zero legacy hubs, zero finite `decide` certificate tables):

- Exact finite-horizon truncated Wald recursions (`walkTauM1`, `walkTauM2From`, `waldZ1`,
  `waldDiff3`, `walkMartM2From`) on the `p = 3` `Geom_1(1/2)` walk;
- Pure algebraic Wald first and second identities passing `K → ∞` via
  `walkSurvProb 3 1 K ≤ (18 / 19)^K`;
- Principal theorem `p3_wald_mean_second_moment_and_variance_brackets`:
  `12 / 5 < waldMeanTau3 < 5`, `waldSecondMomentTau3 < 375 / 4`, and `waldVarTau3 < 88`.
-/

namespace PostTaoBridge.OddCWienerHopfSpitzerWald

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.OddCLundbergRuinBase
open PostTaoBridge.OddCTwoBarrierOvershootBase
open PostTaoBridge.OddCWienerHopfBase
open PostTaoBridge.OddCWienerHopfCramerSharpening
open PostTaoBridge.OddCWienerHopfSpitzerBase

/-- Exact expected truncated stopping time `E[τ_- ∧ K]` starting at ratio `r` (`p = 3`). -/
noncomputable def walkTauM1 (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | K + 1 =>
      let ks := kLo 3 r 1
      1 + ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) * walkTauM1 (r * 3 / (2 : ℝ) ^ v) K

/-- Exact expected squared time `E[(e + (τ_- ∧ K))^2]` starting at ratio `r` (`p = 3`). -/
noncomputable def walkTauM2From (e r : ℝ) : ℕ → ℝ
  | 0 => e ^ 2
  | K + 1 =>
      let ks := kLo 3 r 1
      (1 / (2 : ℝ) ^ (ks - 1)) * (e + 1) ^ 2 +
        ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) * walkTauM2From (e + 1) (r * 3 / (2 : ℝ) ^ v) K

/-- Exact infinite-horizon Wald mean `E[τ_-]` on the `p = 3` `Geom_1(1/2)` walk. -/
noncomputable def waldMeanTau3 : ℝ := ∑' t : ℕ, walkSurvProb 3 1 t

/-- Exact infinite-horizon Wald second moment `E[τ_-^2]` on the `p = 3` `Geom_1(1/2)` walk. -/
noncomputable def waldSecondMomentTau3 : ℝ := ∑' t : ℕ, (2 * (t : ℝ) + 1) * walkSurvProb 3 1 t

/-- Exact infinite-horizon Wald variance `Var(τ_-)` on the `p = 3` `Geom_1(1/2)` walk. -/
noncomputable def waldVarTau3 : ℝ := waldSecondMomentTau3 - waldMeanTau3 ^ 2

private lemma walkSurvProb_p3_le_rho_pow :
    ∀ (K : ℕ) (r : ℝ), 1 ≤ r → walkSurvProb 3 r K ≤ r ^ (thetaStarP 3) * (rhoStarP 3) ^ K
  | 0, r, hr => by
      simp only [walkSurvProb, not_lt.mpr (by linarith : 1 ≤ r), ↓reduceIte, pow_zero, mul_one]
      exact Real.one_le_rpow hr ((thetaStarP_sign_dichotomy (by decide)).1 rfl).le
  | K + 1, r, hr => by
      have hθ := thetaStarP_basic (p := 3) (by decide)
      have hk := kLo_one_spec (p := 3) (by decide) hr
      simp only [walkSurvProb, not_lt.mpr hr, ↓reduceIte]
      have hsum : ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1),
          (1 / (2 : ℝ) ^ v) * walkSurvProb 3 (r * (3 : ℝ) / (2 : ℝ) ^ v) K ≤
          ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1),
            (1 / (2 : ℝ) ^ v) * ((r * (3 : ℝ) / (2 : ℝ) ^ v) ^ (thetaStarP 3) * (rhoStarP 3) ^ K) :=
        Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
          (walkSurvProb_p3_le_rho_pow K (r * 3 / (2 : ℝ) ^ v)
            (by have hv_lt : v < kLo 3 r 1 := by have := (Finset.mem_Icc.mp hv).2; have := hk.1; omega
                exact_mod_cast (hk.2.2.2 v (Finset.mem_Icc.mp hv).1 hv_lt).le))
          (by positivity : 0 ≤ (1 : ℝ) / (2 : ℝ) ^ v)
      have hrew : ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1),
          (1 / (2 : ℝ) ^ v) * ((r * 3 / (2 : ℝ) ^ v) ^ (thetaStarP 3) * (rhoStarP 3) ^ K) =
          r ^ (thetaStarP 3) * (rhoStarP 3) ^ K *
            ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1),
              (1 / (2 : ℝ) ^ v) * ((3 : ℝ) / (2 : ℝ) ^ v) ^ (thetaStarP 3) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
        rw [show r * 3 / (2 : ℝ) ^ v = r * (3 / (2 : ℝ) ^ v) by ring,
          Real.mul_rpow (by linarith) (by positivity)]; ring
      have hfi := finite_phiUp_sum_id (p := 3) (kLo 3 r 1 - 1) hθ.1
      push_cast at hfi
      rw [hrew, hfi] at hsum
      have hle : phiUp 3 (thetaStarP 3) * (1 - (2 : ℝ) ^ (-(thetaStarP 3 + 1) * ((kLo 3 r 1 - 1 : ℕ) : ℝ))) ≤
          rhoStarP 3 := by
        change _ ≤ phiUp 3 (thetaStarP 3)
        nlinarith [show 0 < phiUp 3 (thetaStarP 3) from hθ.2.2.2.2.1,
          show 0 ≤ (2 : ℝ) ^ (-(thetaStarP 3 + 1) * ((kLo 3 r 1 - 1 : ℕ) : ℝ)) by positivity]
      calc ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1), (1 / (2 : ℝ) ^ v) * walkSurvProb 3 (r * ↑3 / (2 : ℝ) ^ v) K
            = ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1), (1 / (2 : ℝ) ^ v) * walkSurvProb 3 (r * (3 : ℝ) / (2 : ℝ) ^ v) K := by
              rfl
        _ ≤ r ^ (thetaStarP 3) * (rhoStarP 3) ^ K * rhoStarP 3 :=
            le_trans hsum (mul_le_mul_of_nonneg_left hle
              (mul_nonneg (Real.rpow_nonneg (by linarith) _) (pow_nonneg hθ.2.2.2.2.1.le K)))
        _ = r ^ (thetaStarP 3) * (rhoStarP 3) ^ (K + 1) := by rw [pow_succ]; ring

private lemma walk_geom1_moments (m : ℝ) :
    (∑' v : ℕ, (1 / (2 : ℝ) ^ (v + 1)) * (m + ((v + 1 : ℕ) : ℝ) - 2) ^ 2) = m ^ 2 + 2 := by
  have hex := descending_ladder_geom0_excess_truncation
  have h1 : (fun v : ℕ => (1 / (2 : ℝ) ^ (v + 1)) * (m + ((v + 1 : ℕ) : ℝ) - 2) ^ 2) =
      fun v : ℕ => ((1 / (2 : ℝ) ^ (v + 1)) * ((v : ℝ) - 1) ^ 2 +
        2 * m * ((1 / (2 : ℝ) ^ (v + 1)) * ((v : ℝ) - 1))) +
        m ^ 2 * (1 / (2 : ℝ) ^ (v + 1)) := funext fun v => by push_cast; ring
  have hs0 : Summable (fun v : ℕ => (1 : ℝ) / (2 : ℝ) ^ (v + 1)) := by
    rw [show (fun v : ℕ => (1 : ℝ) / (2 : ℝ) ^ (v + 1)) = fun v : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ v from
      funext fun v => by rw [pow_succ', one_div_pow]; ring]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hs1 : Summable (fun v : ℕ => ((1 : ℝ) / (2 : ℝ) ^ (v + 1)) * (v : ℝ)) := by
    rw [show (fun v : ℕ => ((1 : ℝ) / (2 : ℝ) ^ (v + 1)) * (v : ℝ)) =
      fun v : ℕ => (1 / 2 : ℝ) * ((v : ℝ) * (1 / 2 : ℝ) ^ v) from
        funext fun v => by rw [pow_succ', one_div_pow]; ring]
    have hq : Summable (fun v : ℕ => (v : ℝ) * (1 / 2 : ℝ) ^ v) := by
      simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    exact hq.mul_left _
  have hs2 : Summable (fun v : ℕ => ((1 : ℝ) / (2 : ℝ) ^ (v + 1)) * (v : ℝ) ^ 2) := by
    rw [show (fun v : ℕ => ((1 : ℝ) / (2 : ℝ) ^ (v + 1)) * (v : ℝ) ^ 2) =
      fun v : ℕ => (1 / 2 : ℝ) * ((v : ℝ) ^ 2 * (1 / 2 : ℝ) ^ v) from
        funext fun v => by rw [pow_succ', one_div_pow]; ring]
    exact (summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left _
  have hs_v1 : Summable (fun v : ℕ => (1 / (2 : ℝ) ^ (v + 1)) * ((v : ℝ) - 1)) := by
    have : (fun v : ℕ => (1 / (2 : ℝ) ^ (v + 1)) * ((v : ℝ) - 1)) =
        fun v : ℕ => (1 / (2 : ℝ) ^ (v + 1)) * (v : ℝ) - (1 / (2 : ℝ) ^ (v + 1)) := funext fun v => by ring
    rw [this]; exact hs1.sub hs0
  have hs_v2 : Summable (fun v : ℕ => (1 / (2 : ℝ) ^ (v + 1)) * ((v : ℝ) - 1) ^ 2) := by
    have : (fun v : ℕ => (1 / (2 : ℝ) ^ (v + 1)) * ((v : ℝ) - 1) ^ 2) =
        fun v : ℕ => ((1 / (2 : ℝ) ^ (v + 1)) * (v : ℝ) ^ 2 - 2 * ((1 / (2 : ℝ) ^ (v + 1)) * (v : ℝ))) +
          (1 / (2 : ℝ) ^ (v + 1)) := funext fun v => by ring
    rw [this]; exact (hs2.sub (hs1.mul_left 2)).add hs0
  have hsum0 : (∑' v : ℕ, (1 : ℝ) / (2 : ℝ) ^ (v + 1)) = 1 := geom0_mass_value_and_log_tsum.1
  have hzero : (∑' v : ℕ, (1 / (2 : ℝ) ^ (v + 1)) * ((v : ℝ) - 1)) = 0 := by
    have : (fun v : ℕ => (1 / (2 : ℝ) ^ (v + 1)) * ((v : ℝ) - 1)) =
        fun v : ℕ => (1 / (2 : ℝ) ^ (v + 1)) * (v : ℝ) - (1 / (2 : ℝ) ^ (v + 1)) := funext fun v => by ring
    rw [this, hs1.tsum_sub hs0, hex.2.1, hsum0, sub_self]
  rw [h1, (hs_v2.add (hs_v1.mul_left (2 * m))).tsum_add (hs0.mul_left (m ^ 2)),
    hs_v2.tsum_add (hs_v1.mul_left (2 * m)), tsum_mul_left, tsum_mul_left, hex.2.2.2.1, hzero, hsum0]
  ring

private lemma walkTauM1_eq_sum_surv : ∀ (K : ℕ) (r : ℝ), 1 ≤ r →
    walkTauM1 r K = ∑ t ∈ Finset.range K, walkSurvProb 3 r t
  | 0, _, _ => by simp [walkTauM1]
  | K + 1, r, hr => by
      have hk := kLo_one_spec (p := 3) (by decide) hr
      simp only [walkTauM1, Finset.sum_range_succ', walkSurvProb, not_lt.mpr hr, ↓reduceIte]
      rw [add_comm _ 1, Finset.sum_congr rfl fun v hv => by
        have hv_lt : v < kLo 3 r 1 := by have := (Finset.mem_Icc.mp hv).2; have := hk.1; omega
        have hge : 1 ≤ r * 3 / (2 : ℝ) ^ v := by simpa using (hk.2.2.2 v (Finset.mem_Icc.mp hv).1 hv_lt).le
        rw [walkTauM1_eq_sum_surv K (r * 3 / (2 : ℝ) ^ v) hge]]
      rw [show (∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1),
          (1 / (2 : ℝ) ^ v) * ∑ t ∈ Finset.range K, walkSurvProb 3 (r * 3 / (2 : ℝ) ^ v) t) =
          ∑ t ∈ Finset.range K, ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1),
            (1 / (2 : ℝ) ^ v) * walkSurvProb 3 (r * 3 / (2 : ℝ) ^ v) t by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm]
      push_cast; rfl

private lemma walkTauM2_eq_sum_surv : ∀ (K : ℕ) (r : ℝ), 1 ≤ r →
    walkTauM2From 0 r K = ∑ t ∈ Finset.range K, (2 * (t : ℝ) + 1) * walkSurvProb 3 r t := by
  have hshift : ∀ (K : ℕ) (e r : ℝ), 1 ≤ r →
      walkTauM2From e r K = e ^ 2 + 2 * e * walkTauM1 r K + walkTauM2From 0 r K := fun K => by
    induction K with
    | zero => intro e r _; simp [walkTauM2From, walkTauM1]
    | succ K ih =>
        intro e r hr; have hk := kLo_one_spec (p := 3) (by decide) hr
        have hstep_sum : (1 / (2 : ℝ) ^ (kLo 3 r 1 - 1)) +
            ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1), (1 / (2 : ℝ) ^ v) = 1 := by
          have := geom_half_tail_sum (a := 0) (R := kLo 3 r 1 - 1) (Nat.zero_le _)
          simp only [Nat.reduceAdd, pow_zero, div_one] at this; linarith
        have hstep_sq : (1 / (2 : ℝ) ^ (kLo 3 r 1 - 1)) * (e + 1) ^ 2 +
            (∑ i ∈ Finset.Icc 1 (kLo 3 r 1 - 1), (1 / (2 : ℝ) ^ i)) * (e + 1) ^ 2 = (e + 1) ^ 2 := by
          rw [← add_mul, hstep_sum, one_mul]
        have hstep_1 : (1 / (2 : ℝ) ^ (kLo 3 r 1 - 1)) * 1 ^ 2 +
            (∑ i ∈ Finset.Icc 1 (kLo 3 r 1 - 1), (1 / (2 : ℝ) ^ i)) * 1 ^ 2 = 1 := by
          rw [← add_mul, hstep_sum, one_mul]; norm_num
        simp only [walkTauM2From, walkTauM1, zero_add]
        have hL_rw : ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1),
            (1 / (2 : ℝ) ^ v) * walkTauM2From (e + 1) (r * 3 / (2 : ℝ) ^ v) K =
            ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1), (1 / (2 : ℝ) ^ v) *
              ((e + 1) ^ 2 + 2 * (e + 1) * walkTauM1 (r * 3 / (2 : ℝ) ^ v) K +
                walkTauM2From 0 (r * 3 / (2 : ℝ) ^ v) K) :=
          Finset.sum_congr rfl fun v hv => by
            have hv_lt : v < kLo 3 r 1 := by have := (Finset.mem_Icc.mp hv).2; have := hk.1; omega
            have hge : 1 ≤ r * 3 / (2 : ℝ) ^ v := by simpa using (hk.2.2.2 v (Finset.mem_Icc.mp hv).1 hv_lt).le
            rw [ih (e + 1) (r * 3 / (2 : ℝ) ^ v) hge]
        have hR_rw : ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1),
            (1 / (2 : ℝ) ^ v) * walkTauM2From 1 (r * 3 / (2 : ℝ) ^ v) K =
            ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1), (1 / (2 : ℝ) ^ v) *
              (1 ^ 2 + 2 * 1 * walkTauM1 (r * 3 / (2 : ℝ) ^ v) K +
                walkTauM2From 0 (r * 3 / (2 : ℝ) ^ v) K) :=
          Finset.sum_congr rfl fun v hv => by
            have hv_lt : v < kLo 3 r 1 := by have := (Finset.mem_Icc.mp hv).2; have := hk.1; omega
            have hge : 1 ≤ r * 3 / (2 : ℝ) ^ v := by simpa using (hk.2.2.2 v (Finset.mem_Icc.mp hv).1 hv_lt).le
            rw [ih 1 (r * 3 / (2 : ℝ) ^ v) hge]
        rw [hL_rw, hR_rw]
        have hpull : ∀ (c : ℝ) (f : ℕ → ℝ), ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1),
            (1 / (2 : ℝ) ^ v) * (c * f v) = c * ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1), (1 / (2 : ℝ) ^ v) * f v :=
          fun c f => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hpull]
        linarith [hstep_sq, hstep_1]
  intro K; induction K with
  | zero => intro _ _; simp [walkTauM2From]
  | succ K ih =>
      intro r hr; have hk := kLo_one_spec (p := 3) (by decide) hr
      have hstep_sum : (1 / (2 : ℝ) ^ (kLo 3 r 1 - 1)) +
          ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1), (1 / (2 : ℝ) ^ v) = 1 := by
        have := geom_half_tail_sum (a := 0) (R := kLo 3 r 1 - 1) (Nat.zero_le _)
        simp only [Nat.reduceAdd, pow_zero, div_one] at this; linarith
      simp only [walkTauM2From, zero_add, one_pow, mul_one, Finset.sum_range_succ',
        walkSurvProb, not_lt.mpr hr, ↓reduceIte, Nat.cast_zero, mul_zero, zero_add]
      rw [Finset.sum_congr rfl fun v hv => by
        have hv_lt : v < kLo 3 r 1 := by have := (Finset.mem_Icc.mp hv).2; have := hk.1; omega
        have hge : 1 ≤ r * 3 / (2 : ℝ) ^ v := by simpa using (hk.2.2.2 v (Finset.mem_Icc.mp hv).1 hv_lt).le
        rw [hshift K 1 (r * 3 / (2 : ℝ) ^ v) hge, walkTauM1_eq_sum_surv K (r * 3 / (2 : ℝ) ^ v) hge, ih (r * 3 / (2 : ℝ) ^ v) hge]]
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hrew : (∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1), (1 / (2 : ℝ) ^ v) * 1 ^ 2) +
          (∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1), (1 / (2 : ℝ) ^ v) * (2 * 1 * ∑ t ∈ Finset.range K, walkSurvProb 3 (r * 3 / (2 : ℝ) ^ v) t)) +
          (∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1), (1 / (2 : ℝ) ^ v) * ∑ t ∈ Finset.range K, (2 * (t : ℝ) + 1) * walkSurvProb 3 (r * 3 / (2 : ℝ) ^ v) t) +
          (1 / (2 : ℝ) ^ (kLo 3 r 1 - 1)) =
          1 + ∑ t ∈ Finset.range K, (2 * ((t + 1 : ℕ) : ℝ) + 1) *
            ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1), (1 / (2 : ℝ) ^ v) * walkSurvProb 3 (r * 3 / (2 : ℝ) ^ v) t := by
        have hsq1 : ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1), (1 / (2 : ℝ) ^ v) * (1 : ℝ) ^ 2 =
            ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1), (1 / (2 : ℝ) ^ v) := by norm_num
        simp_rw [mul_one, Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_comm (s := Finset.Icc 1 _)]
        have hcomb : ∑ t ∈ Finset.range K, ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1),
            (1 / (2 : ℝ) ^ v) * (2 * walkSurvProb 3 (r * 3 / (2 : ℝ) ^ v) t) +
            ∑ t ∈ Finset.range K, ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1),
            (1 / (2 : ℝ) ^ v) * ((2 * (t : ℝ) + 1) * walkSurvProb 3 (r * 3 / (2 : ℝ) ^ v) t) =
            ∑ t ∈ Finset.range K, ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1),
              (2 * ((t + 1 : ℕ) : ℝ) + 1) * ((1 / (2 : ℝ) ^ v) * walkSurvProb 3 (r * 3 / (2 : ℝ) ^ v) t) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ => ?_
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by push_cast; ring
        rw [hsq1]; linarith [hstep_sum, hcomb]
      linarith

private noncomputable def waldZ1 (r : ℝ) : ℕ → ℝ
  | 0 => -Real.logb 2 r
  | K + 1 =>
      let ks := kLo 3 r 1
      let u := Real.logb 2 (1 / (r * 3 / (2 : ℝ) ^ ks))
      (1 / (2 : ℝ) ^ (ks - 1)) * (1 + u) +
        ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) * waldZ1 (r * 3 / (2 : ℝ) ^ v) K

private noncomputable def waldDiff3 (e r : ℝ) : ℕ → ℝ
  | 0 => (-Real.logb 2 r) * (2 * negMu3 * e + Real.logb 2 r)
  | K + 1 =>
      let ks := kLo 3 r 1
      let u := Real.logb 2 (1 / (r * 3 / (2 : ℝ) ^ ks))
      (1 / (2 : ℝ) ^ (ks - 1)) * (2 * negMu3 * (1 + u) * (e + 1) - (3 + 2 * u + u ^ 2)) +
        ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) * waldDiff3 (e + 1) (r * 3 / (2 : ℝ) ^ v) K

private noncomputable def walkMartM2From (m r : ℝ) : ℕ → ℝ
  | 0 => m ^ 2
  | K + 1 =>
      let ks := kLo 3 r 1
      (1 / (2 : ℝ) ^ (ks - 1)) * ((m + (ks : ℝ) - 1) ^ 2 + 2) +
        ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) * walkMartM2From (m + (v : ℝ) - 2) (r * 3 / (2 : ℝ) ^ v) K

private lemma wald1_id_and_bounds :
    (∀ (K : ℕ) (r : ℝ), 1 ≤ r → negMu3 * walkTauM1 r K = Real.logb 2 r + waldZ1 r K) ∧
    (∀ (K : ℕ) (r : ℝ), 1 ≤ r → waldZ1 r K ≤ 2) ∧
    (∀ (K : ℕ) (r : ℝ), 1 ≤ r → 1 - (1 + Real.logb 2 r + (K : ℝ) * Real.logb 2 3) * walkSurvProb 3 r K ≤ waldZ1 r K) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hstep_sum : ∀ r, 1 ≤ r → (1 / (2 : ℝ) ^ (kLo 3 r 1 - 1)) +
      ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1), (1 / (2 : ℝ) ^ v) = 1 := fun r _ => by
    have := geom_half_tail_sum (a := 0) (R := kLo 3 r 1 - 1) (Nat.zero_le _)
    simp only [Nat.reduceAdd, pow_zero, div_one] at this; linarith
  have hlog_step : ∀ (r : ℝ) (v : ℕ), 1 ≤ r →
      Real.logb 2 (r * 3 / (2 : ℝ) ^ v) = Real.logb 2 r + Real.logb 2 3 - (v : ℝ) := fun r v hr => by
    rw [Real.logb_div (by positivity) (by positivity), Real.logb_mul (by linarith) (by norm_num),
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hid : ∀ K r, 1 ≤ r → negMu3 * walkTauM1 r K = Real.logb 2 r + waldZ1 r K := fun K => by
    induction K with
    | zero => intro r _; simp [walkTauM1, waldZ1]
    | succ K ih =>
        intro r hr; have hk := kLo_one_spec (p := 3) (by decide) hr
        set ks := kLo 3 r 1
        have hdrop_u : Real.logb 2 (1 / (r * 3 / (2 : ℝ) ^ ks)) = (ks : ℝ) - Real.logb 2 r - Real.logb 2 3 := by
          rw [one_div, Real.logb_inv, hlog_step r ks hr]; ring
        simp only [walkTauM1, waldZ1]
        have htail_ev : (1 / (2 : ℝ) ^ (ks - 1)) * (ks : ℝ) +
            ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) * (v : ℝ) =
            2 - (1 / (2 : ℝ) ^ (ks - 1)) := by
          have h := descending_ladder_geom0_excess_truncation.1 (ks - 1) (by omega)
          have hsum_v : ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) * (v : ℝ) =
              ∑ w ∈ Finset.range (ks - 1), (1 / (2 : ℝ) ^ (w + 1)) * ((w : ℝ) + 1) := by
            refine Finset.sum_bij (fun v _ => v - 1)
              (fun v hv => by simp only [Finset.mem_Icc, Finset.mem_range] at hv ⊢; omega)
              (fun _ h1 _ h2 _ => by simp only [Finset.mem_Icc] at h1 h2; omega)
              (fun w hw => ⟨w + 1, by simp only [Finset.mem_Icc, Finset.mem_range] at hw ⊢; omega, by omega⟩)
              (fun v hv => by have := (Finset.mem_Icc.mp hv).1; rw [Nat.sub_add_cancel this, Nat.cast_sub this, Nat.cast_one]; ring)
          rw [hsum_v]; simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
          rw [h.1, h.2.1, Nat.cast_sub (by omega : 1 ≤ ks), Nat.cast_one]; ring
        have hih_s := Finset.sum_congr rfl fun v (hv : v ∈ Finset.Icc 1 (ks - 1)) => by
          have hv_lt : v < ks := by have := (Finset.mem_Icc.mp hv).2; have := hk.1; omega
          have hge : 1 ≤ r * 3 / (2 : ℝ) ^ v := by simpa using (hk.2.2.2 v (Finset.mem_Icc.mp hv).1 hv_lt).le
          exact congrArg (fun x => (1 / (2 : ℝ) ^ v) * x) (ih (r * 3 / (2 : ℝ) ^ v) hge)
        have hl : negMu3 * ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) * walkTauM1 (r * 3 / (2 : ℝ) ^ v) K =
            ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) * (Real.logb 2 (r * 3 / (2 : ℝ) ^ v) + waldZ1 (r * 3 / (2 : ℝ) ^ v) K) := by
          rw [Finset.mul_sum]; refine (Finset.sum_congr rfl fun v hv => ?_).trans hih_s; ring
        rw [mul_add, mul_one, hl, hdrop_u]
        have hrhs_v : ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) * (Real.logb 2 (r * 3 / (2 : ℝ) ^ v) + waldZ1 (r * 3 / (2 : ℝ) ^ v) K) =
            (∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v)) * (Real.logb 2 r + Real.logb 2 3) -
            (∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) * (v : ℝ)) +
            ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) * waldZ1 (r * 3 / (2 : ℝ) ^ v) K := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ => by rw [hlog_step r v hr]; ring
        rw [hrhs_v]; unfold negMu3 at *
        have hs : 1 / (2 : ℝ) ^ (ks - 1) + ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) = 1 := hstep_sum r hr
        have hmul_s : (1 / (2 : ℝ) ^ (ks - 1) + ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v)) * (Real.logb 2 r + Real.logb 2 3) = Real.logb 2 r + Real.logb 2 3 := by rw [hs, one_mul]
        linarith
  have hub : ∀ (K : ℕ) (r : ℝ), 1 ≤ r → waldZ1 r K ≤ 2 := fun K => by
    induction K with
    | zero => intro r hr; unfold waldZ1; linarith [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hr]
    | succ K ih =>
        intro r hr; have hk := kLo_one_spec (p := 3) (by decide) hr; unfold waldZ1
        have hu_le : Real.logb 2 (1 / (r * 3 / (2 : ℝ) ^ kLo 3 r 1)) ≤ 1 := by
          have h1 : 1 / (r * 3 / (2 : ℝ) ^ kLo 3 r 1) ≤ 2 := by
            rw [div_le_iff₀ (by linarith [hk.2.2.1])]; linarith [hk.2.2.1]
          simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using
            Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
        have hsum : ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1),
            (1 / (2 : ℝ) ^ v) * waldZ1 (r * 3 / (2 : ℝ) ^ v) K ≤
            ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1), (1 / (2 : ℝ) ^ v) * 2 :=
          Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
            (ih (r * 3 / (2 : ℝ) ^ v) (by
              have hv_lt : v < kLo 3 r 1 := by have := (Finset.mem_Icc.mp hv).2; have := hk.1; omega
              simpa using (hk.2.2.2 v (Finset.mem_Icc.mp hv).1 hv_lt).le))
            (by positivity : 0 ≤ (1 : ℝ) / (2 : ℝ) ^ v)
        rw [← Finset.sum_mul] at hsum; dsimp only; nlinarith [hstep_sum r hr, show (0 : ℝ) < 1 / (2 : ℝ) ^ (kLo 3 r 1 - 1) by positivity]
  have hlb : ∀ (K : ℕ) (r : ℝ), 1 ≤ r → 1 - (1 + Real.logb 2 r + (K : ℝ) * Real.logb 2 3) * walkSurvProb 3 r K ≤ waldZ1 r K := fun K => by
    induction K with
    | zero => intro r hr; simp only [waldZ1, walkSurvProb, not_lt.mpr hr, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero, mul_one]; linarith
    | succ K ih =>
        intro r hr; have hk := kLo_one_spec (p := 3) (by decide) hr
        simp only [waldZ1, walkSurvProb, not_lt.mpr hr, ↓reduceIte]
        have hu_nn : 0 ≤ Real.logb 2 (1 / (r * 3 / (2 : ℝ) ^ kLo 3 r 1)) :=
          Real.logb_nonneg (by norm_num) ((one_le_div (by linarith [hk.2.2.1])).mpr hk.2.1)
        have hsum : ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1),
              (1 / (2 : ℝ) ^ v) * (1 - (1 + Real.logb 2 r + ((K + 1 : ℕ) : ℝ) * Real.logb 2 3) *
                walkSurvProb 3 (r * 3 / (2 : ℝ) ^ v) K) ≤
            ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1), (1 / (2 : ℝ) ^ v) * waldZ1 (r * 3 / (2 : ℝ) ^ v) K :=
          Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
            (le_trans (show 1 - (1 + Real.logb 2 r + ((K + 1 : ℕ) : ℝ) * Real.logb 2 3) * walkSurvProb 3 (r * 3 / (2 : ℝ) ^ v) K ≤ 1 - (1 + Real.logb 2 (r * 3 / (2 : ℝ) ^ v) + (K : ℝ) * Real.logb 2 3) * walkSurvProb 3 (r * 3 / (2 : ℝ) ^ v) K by
              have hle_l : Real.logb 2 (r * 3 / (2 : ℝ) ^ v) ≤ Real.logb 2 r + Real.logb 2 3 := by
                rw [hlog_step r v hr]; linarith [Nat.cast_nonneg (α := ℝ) v]
              have hs_nn := (walkSurvProb_le_one 3 K (r * 3 / (2 : ℝ) ^ v)).1
              push_cast; nlinarith)
              (ih (r * 3 / (2 : ℝ) ^ v) (by
                have hv_lt : v < kLo 3 r 1 := by have := (Finset.mem_Icc.mp hv).2; have := hk.1; omega
                simpa using (hk.2.2.2 v (Finset.mem_Icc.mp hv).1 hv_lt).le)))
            (by positivity : 0 ≤ (1 : ℝ) / (2 : ℝ) ^ v)
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib] at hsum
        rw [show (∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1), (1 / (2 : ℝ) ^ v) * walkSurvProb 3 (r * ((3 : ℕ) : ℝ) / (2 : ℝ) ^ v) K) =
            ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1), (1 / (2 : ℝ) ^ v) * walkSurvProb 3 (r * (3 : ℝ) / (2 : ℝ) ^ v) K by
          norm_num]
        have hsum_cast : (1 + Real.logb 2 r + ((K + 1 : ℕ) : ℝ) * Real.logb 2 3) *
            ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1), (1 / (2 : ℝ) ^ v) * walkSurvProb 3 (r * 3 / (2 : ℝ) ^ v) K =
            ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1), (1 / (2 : ℝ) ^ v) *
              ((1 + Real.logb 2 r + ((K + 1 : ℕ) : ℝ) * Real.logb 2 3) * walkSurvProb 3 (r * 3 / (2 : ℝ) ^ v) K) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        nlinarith [hstep_sum r hr, show (0 : ℝ) < 1 / (2 : ℝ) ^ (kLo 3 r 1 - 1) by positivity, hsum_cast]
  exact ⟨hid, hub, hlb⟩

private lemma wald2_diff_id_and_bounds :
    (∀ K m r, 1 ≤ r → walkMartM2From m r K = m ^ 2 + 2 * walkTauM1 r K) ∧
    (∀ K e r, 1 ≤ r →
      negMu3 ^ 2 * walkTauM2From e r K - walkMartM2From (-Real.logb 2 r - negMu3 * e) r K =
        waldDiff3 e r K) ∧
    (∀ K e r, 0 ≤ e → 1 ≤ r →
      waldDiff3 e r K ≤ 4 * negMu3 * (e * (1 - walkSurvProb 3 r K) + walkTauM1 r K) -
        3 * (1 - walkSurvProb 3 r K)) := by
  have hlog_step : ∀ (r : ℝ) (v : ℕ), 1 ≤ r →
      Real.logb 2 (r * 3 / (2 : ℝ) ^ v) = Real.logb 2 r + Real.logb 2 3 - (v : ℝ) := fun r v hr => by
    rw [Real.logb_div (by positivity) (by positivity), Real.logb_mul (by linarith) (by norm_num),
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hm2_id : ∀ (K : ℕ) (m r : ℝ), 1 ≤ r → walkMartM2From m r K = m ^ 2 + 2 * walkTauM1 r K := fun K => by
    induction K with
    | zero => intro m r _; simp [walkMartM2From, walkTauM1]
    | succ K ih =>
        intro m r hr; have hk := kLo_one_spec (p := 3) (by decide) hr
        set ks := kLo 3 r 1
        simp only [walkMartM2From, walkTauM1]
        rw [Finset.sum_congr rfl fun v hv => by
          have hv_lt : v < ks := by have := (Finset.mem_Icc.mp hv).2; have := hk.1; omega
          have hge : 1 ≤ r * 3 / (2 : ℝ) ^ v := by simpa using (hk.2.2.2 v (Finset.mem_Icc.mp hv).1 hv_lt).le
          rw [ih (m + (v : ℝ) - 2) (r * 3 / (2 : ℝ) ^ v) hge]]
        simp_rw [mul_add, Finset.sum_add_distrib]
        have hdrop_eq : (1 / (2 : ℝ) ^ (ks - 1)) * ((m + (ks : ℝ) - 1) ^ 2 + 2) =
            ∑' w : ℕ, (1 / (2 : ℝ) ^ (ks + w)) * (m + ((ks + w : ℕ) : ℝ) - 2) ^ 2 := by
          have hex := descending_ladder_geom0_excess_truncation
          have hterm : (fun w : ℕ => (1 / (2 : ℝ) ^ (ks + w)) * (m + ((ks + w : ℕ) : ℝ) - 2) ^ 2) =
              fun w : ℕ => (1 / (2 : ℝ) ^ (ks - 1)) *
                (((1 / (2 : ℝ) ^ (w + 1)) * (w : ℝ) ^ 2 +
                  2 * (m + (ks : ℝ) - 2) * ((1 / (2 : ℝ) ^ (w + 1)) * (w : ℝ))) +
                  (m + (ks : ℝ) - 2) ^ 2 * (1 / (2 : ℝ) ^ (w + 1))) := funext fun w => by
            have h2p : (2 : ℝ) ^ (ks + w) = (2 : ℝ) ^ (ks - 1) * (2 : ℝ) ^ (w + 1) := by
              rw [← pow_add]; congr 1; omega
            rw [h2p]; push_cast; field_simp [(by positivity : (2 : ℝ) ^ (ks - 1) ≠ 0), (by positivity : (2 : ℝ) ^ (w + 1) ≠ 0)]; ring
          have hs0 : Summable (fun w : ℕ => (1 : ℝ) / (2 : ℝ) ^ (w + 1)) := by
            rw [show (fun w : ℕ => (1 : ℝ) / (2 : ℝ) ^ (w + 1)) = fun w : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ w from
              funext fun w => by rw [pow_succ', one_div_pow]; ring]
            exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
          have hs1 : Summable (fun w : ℕ => ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * (w : ℝ)) := by
            rw [show (fun w : ℕ => ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * (w : ℝ)) =
              fun w : ℕ => (1 / 2 : ℝ) * ((w : ℝ) * (1 / 2 : ℝ) ^ w) from
                funext fun w => by rw [pow_succ', one_div_pow]; ring]
            have hq : Summable (fun w : ℕ => (w : ℝ) * (1 / 2 : ℝ) ^ w) := by
              simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
            exact hq.mul_left _
          have hs2 : Summable (fun w : ℕ => ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * (w : ℝ) ^ 2) := by
            rw [show (fun w : ℕ => ((1 : ℝ) / (2 : ℝ) ^ (w + 1)) * (w : ℝ) ^ 2) =
              fun w : ℕ => (1 / 2 : ℝ) * ((w : ℝ) ^ 2 * (1 / 2 : ℝ) ^ w) from
                funext fun w => by rw [pow_succ', one_div_pow]; ring]
            exact (summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left _
          rw [hterm, tsum_mul_left,
            (hs2.add (hs1.mul_left _)).tsum_add (hs0.mul_left _),
            hs2.tsum_add (hs1.mul_left _), tsum_mul_left, tsum_mul_left,
            hex.2.2.1, hex.2.1, geom0_mass_value_and_log_tsum.1]; ring
        have hfull : (∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) * (m + (v : ℝ) - 2) ^ 2) +
            (∑' w : ℕ, (1 / (2 : ℝ) ^ (ks + w)) * (m + ((ks + w : ℕ) : ℝ) - 2) ^ 2) = m ^ 2 + 2 := by
          have hs_all : Summable (fun v : ℕ => (1 / (2 : ℝ) ^ (v + 1)) * (m + ((v + 1 : ℕ) : ℝ) - 2) ^ 2) := by
            have heq : (fun v : ℕ => (1 / (2 : ℝ) ^ (v + 1)) * (m + ((v + 1 : ℕ) : ℝ) - 2) ^ 2) =
                fun v : ℕ => (1 / 2 : ℝ) * ((v : ℝ) ^ 2 * (1 / 2 : ℝ) ^ v) +
                  ((m - 1) * ((v : ℝ) * (1 / 2 : ℝ) ^ v) + ((m - 1) ^ 2 / 2) * (1 / 2 : ℝ) ^ v) :=
              funext fun v => by rw [pow_succ', one_div_pow]; push_cast; ring
            have hq1 : Summable (fun v : ℕ => (v : ℝ) * (1 / 2 : ℝ) ^ v) := by
              simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
            rw [heq]
            exact ((summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left _).add
              ((hq1.mul_left _).add ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _))
          have hsp := hs_all.sum_add_tsum_nat_add (ks - 1)
          rw [walk_geom1_moments m] at hsp
          have hL : ∑ i ∈ Finset.range (ks - 1), (1 / (2 : ℝ) ^ (i + 1)) * (m + ((i + 1 : ℕ) : ℝ) - 2) ^ 2 =
              ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) * (m + (v : ℝ) - 2) ^ 2 := by
            refine Finset.sum_bij (fun i _ => i + 1)
              (fun i hi => by simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega)
              (fun _ _ _ _ heq => by omega)
              (fun v hv => ⟨v - 1, by simp only [Finset.mem_range, Finset.mem_Icc] at hv ⊢; omega, by have := (Finset.mem_Icc.mp hv).1; omega⟩)
              (fun _ _ => rfl)
          have hR : (∑' i : ℕ, (1 / (2 : ℝ) ^ (i + (ks - 1) + 1)) * (m + ((i + (ks - 1) + 1 : ℕ) : ℝ) - 2) ^ 2) =
              ∑' w : ℕ, (1 / (2 : ℝ) ^ (ks + w)) * (m + ((ks + w : ℕ) : ℝ) - 2) ^ 2 :=
            tsum_congr fun w => by rw [show w + (ks - 1) + 1 = ks + w by omega]
          rw [← hL, ← hR]; exact hsp
        have hpull : ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) * (2 * walkTauM1 (r * 3 / (2 : ℝ) ^ v) K) =
            2 * ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) * walkTauM1 (r * 3 / (2 : ℝ) ^ v) K := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        linarith
  have hdiff_id : ∀ (K : ℕ) (e r : ℝ), 1 ≤ r →
      negMu3 ^ 2 * walkTauM2From e r K - walkMartM2From (-Real.logb 2 r - negMu3 * e) r K =
        waldDiff3 e r K := fun K => by
    induction K with
    | zero => intro e r _; simp [walkTauM2From, walkMartM2From, waldDiff3]; ring
    | succ K ih =>
        intro e r hr; have hk := kLo_one_spec (p := 3) (by decide) hr
        set ks := kLo 3 r 1
        set u := Real.logb 2 (1 / (r * 3 / (2 : ℝ) ^ ks))
        have hu_eq : u = (ks : ℝ) - Real.logb 2 r - Real.logb 2 3 := by
          dsimp [u]; rw [one_div, Real.logb_inv, hlog_step r ks hr]; ring
        have hm_shift : ∀ v : ℕ, -Real.logb 2 r - negMu3 * e + (v : ℝ) - 2 =
            -Real.logb 2 (r * 3 / (2 : ℝ) ^ v) - negMu3 * (e + 1) := fun v => by
          rw [hlog_step r v hr]; unfold negMu3; ring
        have hd_eq : negMu3 ^ 2 * (e + 1) ^ 2 - ((-Real.logb 2 r - negMu3 * e + (ks : ℝ) - 1) ^ 2 + 2) =
            2 * negMu3 * (1 + u) * (e + 1) - (3 + 2 * u + u ^ 2) := by
          rw [hu_eq]; unfold negMu3; ring
        simp only [walkTauM2From, walkMartM2From, waldDiff3]
        rw [mul_add, Finset.mul_sum, show ∀ a b c d : ℝ, (a + b) - (c + d) = (a - c) + (b - d) by intros; ring,
          show negMu3 ^ 2 * (1 / (2 : ℝ) ^ (ks - 1) * (e + 1) ^ 2) -
            1 / (2 : ℝ) ^ (ks - 1) * ((-Real.logb 2 r - negMu3 * e + (ks : ℝ) - 1) ^ 2 + 2) =
            1 / (2 : ℝ) ^ (ks - 1) * (negMu3 ^ 2 * (e + 1) ^ 2 - ((-Real.logb 2 r - negMu3 * e + (ks : ℝ) - 1) ^ 2 + 2)) by ring,
          hd_eq, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun v hv => ?_
        have hv_lt : v < ks := by have := (Finset.mem_Icc.mp hv).2; have := hk.1; omega
        have hge : 1 ≤ r * 3 / (2 : ℝ) ^ v := by simpa using (hk.2.2.2 v (Finset.mem_Icc.mp hv).1 hv_lt).le
        rw [hm_shift v, show negMu3 ^ 2 * (1 / (2 : ℝ) ^ v * walkTauM2From (e + 1) (r * 3 / (2 : ℝ) ^ v) K) -
          1 / (2 : ℝ) ^ v * walkMartM2From (-Real.logb 2 (r * 3 / (2 : ℝ) ^ v) - negMu3 * (e + 1)) (r * 3 / (2 : ℝ) ^ v) K =
          1 / (2 : ℝ) ^ v * (negMu3 ^ 2 * walkTauM2From (e + 1) (r * 3 / (2 : ℝ) ^ v) K -
            walkMartM2From (-Real.logb 2 (r * 3 / (2 : ℝ) ^ v) - negMu3 * (e + 1)) (r * 3 / (2 : ℝ) ^ v) K) by ring,
          ih (e + 1) _ hge]
  have hdiff_ub : ∀ (K : ℕ) (e r : ℝ), 0 ≤ e → 1 ≤ r →
      waldDiff3 e r K ≤ 4 * negMu3 * (e * (1 - walkSurvProb 3 r K) + walkTauM1 r K) -
        3 * (1 - walkSurvProb 3 r K) := fun K => by
    induction K with
    | zero =>
        intro e r he hr; simp only [waldDiff3, walkSurvProb, not_lt.mpr hr, ↓reduceIte, sub_self,
          mul_zero, walkTauM1, add_zero]
        have hl : 0 ≤ Real.logb 2 r := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hr
        linarith [mul_nonneg hl (by linarith [mul_nonneg negMu3_pos.le he] : 0 ≤ 2 * negMu3 * e + Real.logb 2 r)]
    | succ K ih =>
        intro e r he hr; have hk := kLo_one_spec (p := 3) (by decide) hr
        set ks := kLo 3 r 1
        set u := Real.logb 2 (1 / (r * 3 / (2 : ℝ) ^ ks))
        have hu0 : 0 ≤ u := Real.logb_nonneg (by norm_num) ((one_le_div (by linarith [hk.2.2.1])).mpr hk.2.1)
        have hu1 : u ≤ 1 := by
          have h1 : 1 / (r * 3 / (2 : ℝ) ^ ks) ≤ 2 := by
            rw [div_le_iff₀ (by linarith [hk.2.2.1])]; linarith [hk.2.2.1]
          have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (div_pos one_pos (by linarith [hk.2.2.1])) h1
          rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hl; exact hl
        have hdrop : 2 * negMu3 * (1 + u) * (e + 1) - (3 + 2 * u + u ^ 2) ≤ 4 * negMu3 * (e + 1) - 3 := by
          have h1 : 2 * negMu3 * (1 + u) * (e + 1) ≤ 4 * negMu3 * (e + 1) := by
            have := mul_le_mul_of_nonneg_right (by linarith : 1 + u ≤ 2) (mul_nonneg negMu3_pos.le (by linarith : 0 ≤ e + 1))
            linarith
          nlinarith [sq_nonneg u]
        simp only [waldDiff3, walkSurvProb, not_lt.mpr hr, ↓reduceIte, walkTauM1]
        have hstep_sum : (1 / (2 : ℝ) ^ (ks - 1)) + ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) = 1 := by
          have := geom_half_tail_sum (a := 0) (R := ks - 1) (Nat.zero_le _)
          simp only [Nat.reduceAdd, pow_zero, div_one] at this; linarith
        have hsum : ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) * waldDiff3 (e + 1) (r * 3 / (2 : ℝ) ^ v) K ≤
            4 * negMu3 * e * ((∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v)) -
              ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) * walkSurvProb 3 (r * 3 / (2 : ℝ) ^ v) K) +
            4 * negMu3 * ((∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v)) +
              ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) * walkTauM1 (r * 3 / (2 : ℝ) ^ v) K) -
            3 * ((∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v)) -
              ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) * walkSurvProb 3 (r * 3 / (2 : ℝ) ^ v) K) := by
          have h1 : ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) * waldDiff3 (e + 1) (r * 3 / (2 : ℝ) ^ v) K ≤
              ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) *
                (4 * negMu3 * (e * (1 - walkSurvProb 3 (r * 3 / (2 : ℝ) ^ v) K)) +
                  4 * negMu3 * (1 + walkTauM1 (r * 3 / (2 : ℝ) ^ v) K) -
                  3 * (1 - walkSurvProb 3 (r * 3 / (2 : ℝ) ^ v) K)) :=
            Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
              (le_trans (ih (e + 1) (r * 3 / (2 : ℝ) ^ v) (by linarith) (by
                have hv_lt : v < ks := by have := (Finset.mem_Icc.mp hv).2; have := hk.1; omega
                simpa using (hk.2.2.2 v (Finset.mem_Icc.mp hv).1 hv_lt).le))
                (by
                  have hsp := (walkSurvProb_le_one 3 K (r * 3 / (2 : ℝ) ^ v)).1
                  have hm := mul_le_mul_of_nonneg_left
                    (show 1 - walkSurvProb 3 (r * 3 / (2 : ℝ) ^ v) K ≤ 1 by linarith)
                    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) negMu3_pos.le)
                  linarith))
              (by positivity : 0 ≤ (1 : ℝ) / (2 : ℝ) ^ v)
          have hrew_r : ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) *
              (4 * negMu3 * (e * (1 - walkSurvProb 3 (r * 3 / (2 : ℝ) ^ v) K)) +
                4 * negMu3 * (1 + walkTauM1 (r * 3 / (2 : ℝ) ^ v) K) -
                3 * (1 - walkSurvProb 3 (r * 3 / (2 : ℝ) ^ v) K)) =
              4 * negMu3 * e * ((∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v)) -
                ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) * walkSurvProb 3 (r * 3 / (2 : ℝ) ^ v) K) +
              4 * negMu3 * ((∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v)) +
                ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) * walkTauM1 (r * 3 / (2 : ℝ) ^ v) K) -
              3 * ((∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v)) -
                ∑ v ∈ Finset.Icc 1 (ks - 1), (1 / (2 : ℝ) ^ v) * walkSurvProb 3 (r * 3 / (2 : ℝ) ^ v) K) := by
            simp only [mul_sub, mul_add, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
          exact hrew_r ▸ h1
        have hmul_drop := mul_le_mul_of_nonneg_left hdrop (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (ks - 1))
        push_cast; dsimp only [ks, u] at hsum hmul_drop hstep_sum
        have hs_eq : ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1), (1 / (2 : ℝ) ^ v) =
            1 - 1 / (2 : ℝ) ^ (kLo 3 r 1 - 1) := by linarith [hstep_sum]
        rw [hs_eq] at hsum
        set Sv := ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1), (1 / (2 : ℝ) ^ v) * walkSurvProb 3 (r * 3 / (2 : ℝ) ^ v) K
        set Tm := ∑ v ∈ Finset.Icc 1 (kLo 3 r 1 - 1), (1 / (2 : ℝ) ^ v) * walkTauM1 (r * 3 / (2 : ℝ) ^ v) K
        set pw := (1 : ℝ) / (2 : ℝ) ^ (kLo 3 r 1 - 1)
        linarith [hsum, hmul_drop]
  exact ⟨hm2_id, hdiff_id, hdiff_ub⟩

/-- Exact Wald mean, second-moment, and variance brackets on the `p = 3` `Geom_1(1/2)` walk:
`12 / 5 < E[τ_-] < 5`, `E[τ_-^2] < 375 / 4`, and `Var(τ_-) < 88`. -/
theorem p3_wald_mean_second_moment_and_variance_brackets :
    (12 : ℝ) / 5 < waldMeanTau3 ∧ waldMeanTau3 < 5 ∧
    waldSecondMomentTau3 < 375 / 4 ∧ waldVarTau3 < 88 := by
  have hμ := p3_neg_mu_rational_bracket
  have hρ_lt : rhoStarP 3 < 18 / 19 := p3_rho_star_lt_eighteen_nineteenths.1
  have hρ_pos : 0 < rhoStarP 3 := (thetaStarP_basic (p := 3) (by decide)).2.2.2.2.1
  have hs_le : ∀ t : ℕ, walkSurvProb 3 1 t ≤ (18 / 19 : ℝ) ^ t := fun t => by
    have := walkSurvProb_p3_le_rho_pow t 1 le_rfl; rw [Real.one_rpow, one_mul] at this
    exact le_trans this (pow_le_pow_left₀ hρ_pos.le hρ_lt.le t)
  have hsum1 : Summable (walkSurvProb 3 1) :=
    Summable.of_nonneg_of_le (fun t => (walkSurvProb_le_one 3 t 1).1) hs_le
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hsum2 : Summable (fun t : ℕ => (2 * (t : ℝ) + 1) * walkSurvProb 3 1 t) := by
    refine Summable.of_nonneg_of_le (fun t => mul_nonneg (by positivity) (walkSurvProb_le_one 3 t 1).1)
      (fun t => mul_le_mul_of_nonneg_left (hs_le t) (by positivity)) ?_
    have heq : (fun t : ℕ => (2 * (t : ℝ) + 1) * (18 / 19 : ℝ) ^ t) =
        fun t : ℕ => 2 * ((t : ℝ) * (18 / 19 : ℝ) ^ t) + (18 / 19 : ℝ) ^ t := funext fun _ => by ring
    have hq1 : Summable (fun t : ℕ => (t : ℝ) * (18 / 19 : ℝ) ^ t) := by
      simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(18 / 19 : ℝ)‖ < 1)
    rw [heq]; exact (hq1.mul_left 2).add (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hlim1 : Tendsto (fun K : ℕ => walkTauM1 1 K) atTop (nhds waldMeanTau3) := by
    have heq : (fun K : ℕ => walkTauM1 1 K) = fun K : ℕ => ∑ t ∈ Finset.range K, walkSurvProb 3 1 t :=
      funext fun K => walkTauM1_eq_sum_surv K 1 le_rfl
    rw [heq]; exact hsum1.hasSum.tendsto_sum_nat
  have hlim2 : Tendsto (fun K : ℕ => walkTauM2From 0 1 K) atTop (nhds waldSecondMomentTau3) := by
    have heq : (fun K : ℕ => walkTauM2From 0 1 K) =
        fun K : ℕ => ∑ t ∈ Finset.range K, (2 * (t : ℝ) + 1) * walkSurvProb 3 1 t :=
      funext fun K => walkTauM2_eq_sum_surv K 1 le_rfl
    rw [heq]; exact hsum2.hasSum.tendsto_sum_nat
  have hlim_surv : Tendsto (fun K : ℕ => walkSurvProb 3 1 K) atTop (nhds 0) :=
    squeeze_zero (fun K => (walkSurvProb_le_one 3 K 1).1) hs_le
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hlim_k_surv : Tendsto (fun K : ℕ => (K : ℝ) * walkSurvProb 3 1 K) atTop (nhds 0) :=
    squeeze_zero (fun K => mul_nonneg (Nat.cast_nonneg K) (walkSurvProb_le_one 3 K 1).1)
      (fun K => mul_le_mul_of_nonneg_left (hs_le K) (Nat.cast_nonneg K))
      (by simpa only [pow_one] using tendsto_pow_const_mul_const_pow_of_lt_one 1 (by norm_num : (0 : ℝ) ≤ 18 / 19) (by norm_num : (18 / 19 : ℝ) < 1))
  have hmean_ub : negMu3 * waldMeanTau3 ≤ 2 :=
    le_of_tendsto (hlim1.const_mul negMu3) (Eventually.of_forall fun K => by
      have h := wald1_id_and_bounds.1 K 1 le_rfl; rw [Real.logb_one, zero_add] at h
      linarith [wald1_id_and_bounds.2.1 K 1 le_rfl])
  have hmean_lb : 1 ≤ negMu3 * waldMeanTau3 := by
    have hlim_lo : Tendsto (fun K : ℕ => 1 - (walkSurvProb 3 1 K + Real.logb 2 3 * ((K : ℝ) * walkSurvProb 3 1 K)))
        atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hlim_surv.add (hlim_k_surv.const_mul (Real.logb 2 3)))
    exact le_of_tendsto_of_tendsto hlim_lo (hlim1.const_mul negMu3) (Eventually.of_forall fun K => by
      have h := wald1_id_and_bounds.1 K 1 le_rfl; rw [Real.logb_one, zero_add] at h
      have hlb := wald1_id_and_bounds.2.2 K 1 le_rfl; rw [Real.logb_one, add_zero] at hlb
      have hrew : (1 + (K : ℝ) * Real.logb 2 3) * walkSurvProb 3 1 K =
          walkSurvProb 3 1 K + Real.logb 2 3 * ((K : ℝ) * walkSurvProb 3 1 K) := by ring
      linarith)
  have hmean_lo : (12 : ℝ) / 5 < waldMeanTau3 := by
    have : 1 / negMu3 ≤ waldMeanTau3 := (div_le_iff₀' negMu3_pos).mpr hmean_lb
    have : (12 : ℝ) / 5 < 1 / negMu3 := by rw [lt_div_iff₀ negMu3_pos]; linarith [hμ.2]
    linarith
  have hmean_hi : waldMeanTau3 < 5 := by
    have : waldMeanTau3 ≤ 2 / negMu3 := (le_div_iff₀' negMu3_pos).mpr hmean_ub
    have : 2 / negMu3 < 5 := by rw [div_lt_iff₀ negMu3_pos]; linarith [hμ.1]
    linarith
  have hm2_rel : negMu3 ^ 2 * waldSecondMomentTau3 ≤ (2 + 4 * negMu3) * waldMeanTau3 - 3 := by
    have hlim_r : Tendsto (fun K : ℕ => (2 + 4 * negMu3) * walkTauM1 1 K - 3 * (1 - walkSurvProb 3 1 K))
        atTop (nhds ((2 + 4 * negMu3) * waldMeanTau3 - 3)) := by
      simpa using (hlim1.const_mul (2 + 4 * negMu3)).sub (((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_surv).const_mul 3)
    exact le_of_tendsto_of_tendsto (hlim2.const_mul (negMu3 ^ 2)) hlim_r (Eventually.of_forall fun K => by
      have hm := wald2_diff_id_and_bounds.1 K 0 1 le_rfl
      have hd := wald2_diff_id_and_bounds.2.1 K 0 1 le_rfl
      have hu := wald2_diff_id_and_bounds.2.2 K 0 1 le_rfl le_rfl
      simp only [Real.logb_one, neg_zero, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_add, zero_mul] at hm hd hu
      linarith)
  have hm2_bd : waldSecondMomentTau3 ≤ 4 / negMu3 ^ 3 + 5 / negMu3 ^ 2 := by
    have hμp : 0 < negMu3 := negMu3_pos
    have h1 : negMu3 ^ 2 * waldSecondMomentTau3 ≤ 4 / negMu3 + 5 := by
      have : (2 + 4 * negMu3) * waldMeanTau3 ≤ (2 + 4 * negMu3) * (2 / negMu3) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀' hμp).mpr hmean_ub) (by linarith)
      have heq : (2 + 4 * negMu3) * (2 / negMu3) - 3 = 4 / negMu3 + 5 := by field_simp [hμp.ne']; ring
      linarith
    have hdiv := (le_div_iff₀' (pow_pos hμp 2)).mpr h1
    rw [show (4 / negMu3 + 5) / negMu3 ^ 2 = 4 / negMu3 ^ 3 + 5 / negMu3 ^ 2 by field_simp [hμp.ne']] at hdiv
    exact hdiv
  have hm2_lt : waldSecondMomentTau3 < 375 / 4 := by
    have h1 : 4 / negMu3 ^ 3 < 4 / (2 / 5 : ℝ) ^ 3 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (pow_lt_pow_left₀ hμ.1 (by norm_num) (by decide))
    have h2 : 5 / negMu3 ^ 2 < 5 / (2 / 5 : ℝ) ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (pow_lt_pow_left₀ hμ.1 (by norm_num) (by decide))
    norm_num at h1 h2; linarith
  have hvar_lt : waldVarTau3 < 88 := by
    unfold waldVarTau3
    have hsq_lb : 1 / negMu3 ^ 2 ≤ waldMeanTau3 ^ 2 := by
      have h1 : 1 / negMu3 ≤ waldMeanTau3 := (div_le_iff₀' negMu3_pos).mpr hmean_lb
      rw [show (1 : ℝ) / negMu3 ^ 2 = (1 / negMu3) ^ 2 by ring]
      exact pow_le_pow_left₀ (div_nonneg zero_le_one negMu3_pos.le) h1 2
    have h1 : 4 / negMu3 ^ 3 < 4 / (2 / 5 : ℝ) ^ 3 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (pow_lt_pow_left₀ hμ.1 (by norm_num) (by decide))
    have h2 : 4 / negMu3 ^ 2 < 4 / (2 / 5 : ℝ) ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (pow_lt_pow_left₀ hμ.1 (by norm_num) (by decide))
    norm_num at h1 h2; linarith [show 5 / negMu3 ^ 2 - 1 / negMu3 ^ 2 = 4 / negMu3 ^ 2 by ring]
  exact ⟨hmean_lo, hmean_hi, hm2_lt, hvar_lt⟩


end PostTaoBridge.OddCWienerHopfSpitzerWald

/- APAF Bioinformatics | OddCWienerHopfSpitzerWald.lean | Approved | 2026-12-28 -/
