/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovOperatorL2SandwichBase

/-!
# Doob Exact Conditional Variance, `L¹(π)` Slack & `L^s(π)` Dirichlet-Harmonic Energy

Theorem 4 helper module for Wall 3 Milestone `#664` (`KrasikovDoobRankOneMixingAndDirichletEnergyCore`),
split from `KrasikovDoobRankOneMixingBase.lean` to keep every Lean module well under `750` lines
(zero `sorry`, zero `maxHeartbeats`, `collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.KrasikovDoobDirichletEnergyBase

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovStrictSubadditivityDefectBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanDoobQuotientBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientAndL2EnergyCore
open CollatzAnalytic.KrasikovOperatorL2SandwichBase

/-! ## 4. Theorem 4: Exact Conditional Variance, `L¹(π)` Slack & `L^s(π)` Dirichlet Energy -/

/-- **Theorem 4a (`doobStatMarkovOp_exact_cond_var_identity`):**
Exact law of total variance `E_π[f²] - E_π[(P_B f)²] = E_π[P_B(f²) - (P_B f)²] ≥ 0`. -/
theorem doobStatMarkovOp_exact_cond_var_identity {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (f : ℕ → ℝ) :
    statPiMean p c α (B - 1) (fun u => (f u) ^ 2) -
        statPiMean p c α B (fun r => (doobStatMarkovOp p c B α f r) ^ 2) =
      statPiMean p c α B (fun r =>
        doobStatMarkovOp p c B α (fun u => (f u) ^ 2) r -
          (doobStatMarkovOp p c B α f r) ^ 2) ∧
    0 ≤ statPiMean p c α B (fun r =>
        doobStatMarkovOp p c B α (fun u => (f u) ^ 2) r -
          (doobStatMarkovOp p c B α f r) ^ 2) := by
  have hmp := doobStatMarkovOp_pi_measure_preserving (f := fun u => (f u) ^ 2) hp hp_odd hc hB hα
  have hcontr := doobStatMarkovOp_l2_contraction (f := f) hp hp_odd hc hB hα
  have hsub : statPiMean p c α B (doobStatMarkovOp p c B α (fun u => (f u) ^ 2)) -
        statPiMean p c α B (fun r => (doobStatMarkovOp p c B α f r) ^ 2) =
      statPiMean p c α B (fun r =>
        doobStatMarkovOp p c B α (fun u => (f u) ^ 2) r -
          (doobStatMarkovOp p c B α f r) ^ 2) := by
    unfold statPiMean; rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun r _ => by ring
  exact ⟨by rw [← hmp, hsub], by linarith⟩

/-- **Theorem 4b (`bellman_l1_pi_slack_identity`):**
Exact `L¹(π)` Bellman slack identity for every exact level-`B` Bellman eigenpair. -/
theorem bellman_l1_pi_slack_identity {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (he : IsExactBellmanEigenpair p c B α μ v) :
    (1 - μ / kirchhoffLamP p α) *
        statPiMean p c α (B - 1) (bellmanStatQuotient p c B α v) =
      statPiMean p c α (B - 1) (fun u =>
        (1 / (p : ℝ)) * ∑ r ∈ liftFiber p B u,
          (statStepRatio p c α B 1 r * doobStatMarkovOp p c B α (bellmanStatQuotient p c B α v) r -
            (μ / kirchhoffLamP p α) * bellmanStatQuotient p c B α v u)) := by
  have hB1 : 1 ≤ B := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hcpos : (0 : ℝ) < ((coprimeModP p B).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp hB1).card_pos
  have hmp := doobStatMarkovOp_pi_measure_preserving (f := bellmanStatQuotient p c B α v) hp hp_odd hc hB1 hα
  have havg : statPiMean p c α B (doobStatMarkovOp p c B α (bellmanStatQuotient p c B α v)) =
      statPiMean p c α (B - 1) (fun u => (1 / (p : ℝ)) * ∑ r ∈ liftFiber p B u,
        statStepRatio p c α B 1 r * doobStatMarkovOp p c B α (bellmanStatQuotient p c B α v) r) := by
    unfold statPiMean
    rw [show 1 + B = B + 1 by omega, show 1 + (B - 1) = B by omega,
        liftFiber_sum_eq hp hB1, coprimeModP_card_succ_eq hp hB1]
    have hinner : ∀ u ∈ coprimeModP p B,
        ∑ r ∈ liftFiber p B u, statSyracuseDensity p c α B r *
            doobStatMarkovOp p c B α (bellmanStatQuotient p c B α v) r =
        statSyracuseDensity p c α (B - 1) u * ∑ r ∈ liftFiber p B u,
            statStepRatio p c α B 1 r *
              doobStatMarkovOp p c B α (bellmanStatQuotient p c B α v) r := fun u hu => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr => ?_
      by_cases hz : statSyracuseDensity p c α (B - 1) u = 0
      · have hm := statSyracuseDensity_martingale (M := B - 1) hp hp_odd hc hα
          (by simpa [show 1 + (B - 1) = B by omega] using hu)
        rw [show 1 + (B - 1) = B by omega, show B - 1 + 1 = B by omega, hz] at hm
        have hsum0 : ∑ x ∈ liftFiber p B u, statSyracuseDensity p c α B x = 0 := by
          have := congrArg (fun x => (p : ℝ) * x) hm; field_simp [hp_pos.ne'] at this; linarith
        have hhr0 : statSyracuseDensity p c α B r = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun x hx =>
            statSyracuseDensity_nonneg_on hp hα (by
              have hx1 := (mem_liftFiber_iff.mp hx).1; simpa [add_comm] using hx1)).mp hsum0 r hr
        rw [hz, hhr0, zero_mul, zero_mul]
      · unfold statStepRatio; rw [show B + 1 - 1 = B by omega, (mem_liftFiber_iff.mp hr).2]
        field_simp [hz]
    rw [Finset.sum_congr rfl hinner]
    have hpull : ∑ u ∈ coprimeModP p B, statSyracuseDensity p c α (B - 1) u *
          ((1 / (p : ℝ)) * ∑ r ∈ liftFiber p B u,
            statStepRatio p c α B 1 r *
              doobStatMarkovOp p c B α (bellmanStatQuotient p c B α v) r) =
        (1 / (p : ℝ)) * ∑ u ∈ coprimeModP p B, statSyracuseDensity p c α (B - 1) u *
          ∑ r ∈ liftFiber p B u,
            statStepRatio p c α B 1 r *
              doobStatMarkovOp p c B α (bellmanStatQuotient p c B α v) r := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
    rw [hpull]; field_simp [hp_pos.ne', hcpos.ne']
  have havg' : statPiMean p c α (B - 1) (bellmanStatQuotient p c B α v) =
      statPiMean p c α (B - 1) (fun u => (1 / (p : ℝ)) * ∑ r ∈ liftFiber p B u,
        statStepRatio p c α B 1 r * doobStatMarkovOp p c B α (bellmanStatQuotient p c B α v) r) := by
    rwa [hmp] at havg
  have hsub : statPiMean p c α (B - 1) (fun u =>
        (1 / (p : ℝ)) * ∑ r ∈ liftFiber p B u,
          (statStepRatio p c α B 1 r * doobStatMarkovOp p c B α (bellmanStatQuotient p c B α v) r -
            (μ / kirchhoffLamP p α) * bellmanStatQuotient p c B α v u)) =
      statPiMean p c α (B - 1) (fun u => (1 / (p : ℝ)) * ∑ r ∈ liftFiber p B u,
        statStepRatio p c α B 1 r * doobStatMarkovOp p c B α (bellmanStatQuotient p c B α v) r) -
      (μ / kirchhoffLamP p α) * statPiMean p c α (B - 1) (bellmanStatQuotient p c B α v) := by
    unfold statPiMean; rw [show 1 + (B - 1) = B by omega, ← mul_div_assoc, ← sub_div]
    congr 1; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    dsimp only
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, liftFiber_card_eq hp hB1 hu]
    field_simp [hp_pos.ne']
  rw [hsub, ← havg']; ring

/-- **Theorem 4c (`bellman_ls_pi_harmonic_contraction`):**
Universal `L^s(π)` Doob-harmonic contraction for every real `s ≥ 1` whenever `h_B > 0`. -/
theorem bellman_ls_pi_harmonic_contraction {p B : ℕ} {c : ℤ} {α μ s : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (hs : 1 ≤ s) (he : IsExactBellmanEigenpair p c B α μ v)
    (hposB : ∀ r ∈ coprimeModP p (B + 1), 0 < statSyracuseDensity p c α B r) :
    let q := bellmanStatQuotient p c B α v
    let ρ := μ / kirchhoffLamP p α
    ρ ^ s * statPiMean p c α (B - 1) (fun u =>
        (q u) ^ s * ((1 / (p : ℝ)) * ∑ r ∈ liftFiber p B u, (statStepRatio p c α B 1 r) ^ (1 - s))) ≤
      statPiMean p c α B (fun r => (doobStatMarkovOp p c B α q r) ^ s) ∧
    statPiMean p c α B (fun r => (doobStatMarkovOp p c B α q r) ^ s) ≤
      statPiMean p c α (B - 1) (fun u => (q u) ^ s) := by
  have hB1 : 1 ≤ B := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hρ_pos : 0 < μ / kirchhoffLamP p α := div_pos he.1 hlam_pos
  have hcpos : (0 : ℝ) < ((coprimeModP p B).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp hB1).card_pos
  have hposB1 : ∀ u ∈ coprimeModP p B, 0 < statSyracuseDensity p c α (B - 1) u := fun u hu => by
    have hm := statSyracuseDensity_martingale (M := B - 1) hp hp_odd hc hα
      (by simpa [show 1 + (B - 1) = B by omega] using hu)
    rw [show 1 + (B - 1) = B by omega, show B - 1 + 1 = B by omega] at hm
    rw [← hm]; exact mul_pos (div_pos one_pos hp_pos)
      (Finset.sum_pos (fun r hr => hposB r (mem_liftFiber_iff.mp hr).1) (liftFiber_nonempty hp hB1 hu))
  have hdb := (stat_doob_h_transform_bellman_eq hp hp_odd hc hB hα he).1
  constructor
  · unfold statPiMean
    rw [show 1 + (B - 1) = B by omega, show 1 + B = B + 1 by omega,
        liftFiber_sum_eq hp hB1, coprimeModP_card_succ_eq hp hB1, ← mul_div_assoc, Finset.mul_sum]
    have hsum_le : (p : ℝ) * ∑ u ∈ coprimeModP p B,
          (μ / kirchhoffLamP p α) ^ s * (statSyracuseDensity p c α (B - 1) u *
            ((bellmanStatQuotient p c B α v u) ^ s *
              ((1 / (p : ℝ)) * ∑ r ∈ liftFiber p B u, (statStepRatio p c α B 1 r) ^ (1 - s)))) ≤
        ∑ u ∈ coprimeModP p B, ∑ r ∈ liftFiber p B u,
          statSyracuseDensity p c α B r * (doobStatMarkovOp p c B α (bellmanStatQuotient p c B α v) r) ^ s := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u hu => ?_
      have hhu := hposB1 u hu
      have hq_pos : 0 < bellmanStatQuotient p c B α v u := div_pos (he.2.1 u hu) hhu
      have hlhs : (p : ℝ) * ((μ / kirchhoffLamP p α) ^ s * (statSyracuseDensity p c α (B - 1) u *
            ((bellmanStatQuotient p c B α v u) ^ s *
              ((1 / (p : ℝ)) * ∑ r ∈ liftFiber p B u, (statStepRatio p c α B 1 r) ^ (1 - s))))) =
          ∑ r ∈ liftFiber p B u,
            statSyracuseDensity p c α (B - 1) u *
              ((μ / kirchhoffLamP p α) ^ s * (bellmanStatQuotient p c B α v u) ^ s *
                (statStepRatio p c α B 1 r) ^ (1 - s)) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]; field_simp [hp_pos.ne']
      rw [hlhs]; refine Finset.sum_le_sum fun r hr => ?_
      have hhr := hposB r (mem_liftFiber_iff.mp hr).1
      have hsr : statStepRatio p c α B 1 r =
          statSyracuseDensity p c α B r / statSyracuseDensity p c α (B - 1) u := by
        unfold statStepRatio; rw [show B + 1 - 1 = B by omega, (mem_liftFiber_iff.mp hr).2]
      have hγ_pos : 0 < statStepRatio p c α B 1 r := by rw [hsr]; exact div_pos hhr hhu
      have hstep_r : (μ / kirchhoffLamP p α) * bellmanStatQuotient p c B α v u ≤
          doobStatMarkovOp p c B α (bellmanStatQuotient p c B α v) r * statStepRatio p c α B 1 r := by
        simpa [mul_comm] using hdb u hu r hr
      have hpow_le := Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hγ_pos).mpr hstep_r) (by linarith : 0 ≤ s)
      rw [Real.div_rpow (by positivity) hγ_pos.le, Real.mul_rpow hρ_pos.le hq_pos.le] at hpow_le
      have hγ_eq : statSyracuseDensity p c α B r / (statStepRatio p c α B 1 r) ^ s =
          statSyracuseDensity p c α (B - 1) u * (statStepRatio p c α B 1 r) ^ (1 - s) := by
        have h1 : statSyracuseDensity p c α B r =
            statSyracuseDensity p c α (B - 1) u * statStepRatio p c α B 1 r := by
          rw [hsr]; field_simp [hhu.ne']
        rw [h1, mul_div_assoc, Real.rpow_sub hγ_pos, Real.rpow_one]
      have hmul := mul_le_mul_of_nonneg_left hpow_le hhr.le
      have hlhs_r : statSyracuseDensity p c α B r *
          (((μ / kirchhoffLamP p α) ^ s * bellmanStatQuotient p c B α v u ^ s) /
            statStepRatio p c α B 1 r ^ s) =
          statSyracuseDensity p c α (B - 1) u *
            ((μ / kirchhoffLamP p α) ^ s * bellmanStatQuotient p c B α v u ^ s *
              statStepRatio p c α B 1 r ^ (1 - s)) := by
        rw [show statSyracuseDensity p c α B r *
            (((μ / kirchhoffLamP p α) ^ s * bellmanStatQuotient p c B α v u ^ s) /
              statStepRatio p c α B 1 r ^ s) =
            (statSyracuseDensity p c α B r / statStepRatio p c α B 1 r ^ s) *
              ((μ / kirchhoffLamP p α) ^ s * bellmanStatQuotient p c B α v u ^ s) by ring, hγ_eq]
        ring
      rw [hlhs_r] at hmul; exact hmul
    rw [div_le_div_iff₀ hcpos (mul_pos hp_pos hcpos)]
    nlinarith [hsum_le, hcpos]
  · have hrow : ∀ r ∈ coprimeModP p (B + 1),
        (doobStatMarkovOp p c B α (bellmanStatQuotient p c B α v) r) ^ s ≤
          doobStatMarkovOp p c B α (fun u => (bellmanStatQuotient p c B α v u) ^ s) r := fun r hr => by
      have hhr := hposB r hr
      let wt : ℕ → ℝ := fun w =>
        klMatrixCoeff p c (B + 1) α r w * statSyracuseDensity p c α (B - 1) w /
          (kirchhoffLamP p α * statSyracuseDensity p c α B r)
      have hwt_nn : ∀ w ∈ coprimeModP p B, 0 ≤ wt w := fun w hw =>
        div_nonneg (mul_nonneg (klMatrixCoeff_nonneg hp hα r w) (hposB1 w hw).le) (by positivity)
      have hwt_sum : ∑ w ∈ coprimeModP p B, wt w = 1 := by
        dsimp only [wt]; rw [← Finset.sum_div]
        have hkl := klCycleSum_eq_sum_klMatrixCoeff p c (B + 1) α (statSyracuseDensity p c α (B - 1)) r
        rw [show B + 1 - 1 = B by omega] at hkl
        have hs' := statSyracuseDensity_succ (p := p) (c := c) (α := α) (M := B - 1) (r := r)
        rw [show 1 + (B - 1) + 1 = B + 1 by omega, show B - 1 + 1 = B by omega] at hs'
        rw [← hkl, hs', mul_div_cancel₀ _ hlam_pos.ne',
            div_self (by intro hz; rw [hz, zero_div] at hs'; exact hhr.ne' hs')]
      have hj := (convexOn_rpow hs).map_sum_le hwt_nn hwt_sum (fun w hw =>
        Set.mem_Ici.mpr (div_pos (he.2.1 w hw) (hposB1 w hw)).le)
      have hlin : ∀ f : ℕ → ℝ, ∑ w ∈ coprimeModP p B, wt w * f w = doobStatMarkovOp p c B α f r :=
        fun f => by
          unfold doobStatMarkovOp
          rw [klCycleSum_eq_sum_klMatrixCoeff, show B + 1 - 1 = B by omega, Finset.sum_div]
          exact Finset.sum_congr rfl fun w _ => by dsimp only [wt]; ring
      change (∑ w ∈ coprimeModP p B, wt w * bellmanStatQuotient p c B α v w) ^ s ≤
        ∑ w ∈ coprimeModP p B, wt w * (bellmanStatQuotient p c B α v w) ^ s at hj
      rwa [hlin, hlin] at hj
    have hle : statPiMean p c α B (fun r => (doobStatMarkovOp p c B α (bellmanStatQuotient p c B α v) r) ^ s) ≤
        statPiMean p c α B (doobStatMarkovOp p c B α (fun u => (bellmanStatQuotient p c B α v u) ^ s)) := by
      unfold statPiMean
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun r hr =>
        mul_le_mul_of_nonneg_left (hrow r (by simpa [add_comm] using hr))
          (statSyracuseDensity_nonneg_on hp hα hr)) (by positivity)
    exact hle.trans_eq (doobStatMarkovOp_pi_measure_preserving (p := p) (B := B) (c := c) (α := α)
      (f := fun u => (bellmanStatQuotient p c B α v u) ^ s) hp hp_odd hc hB1 hα)

/-- **Theorem 4d (`bellman_l2_pi_dirichlet_harmonic_decomposition`):**
Exact `L²(π)` Dirichlet-harmonic energy inequality combining Theorem 4a and Theorem 4c (`s = 2`). -/
theorem bellman_l2_pi_dirichlet_harmonic_decomposition {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (he : IsExactBellmanEigenpair p c B α μ v)
    (hposB : ∀ r ∈ coprimeModP p (B + 1), 0 < statSyracuseDensity p c α B r) :
    let q := bellmanStatQuotient p c B α v
    let ρ := μ / kirchhoffLamP p α
    ρ ^ 2 * statPiMean p c α (B - 1) (fun u =>
        (q u) ^ 2 * (((1 / (p : ℝ)) * ∑ r ∈ liftFiber p B u, (statStepRatio p c α B 1 r)⁻¹) - 1)) +
      statPiMean p c α B (fun r =>
        doobStatMarkovOp p c B α (fun u => (q u) ^ 2) r - (doobStatMarkovOp p c B α q r) ^ 2) ≤
      (1 - ρ ^ 2) * statPiMean p c α (B - 1) (fun u => (q u) ^ 2) := by
  have h2 := (bellman_ls_pi_harmonic_contraction (s := 2) hp hp_odd hc hB hα (by norm_num) he hposB).1
  have hvar := (doobStatMarkovOp_exact_cond_var_identity (p := p) (B := B) (c := c) (α := α)
    hp hp_odd hc (by omega) hα (bellmanStatQuotient p c B α v)).1
  have hrew : statPiMean p c α (B - 1) (fun u =>
        (bellmanStatQuotient p c B α v u) ^ 2 *
          ((1 / (p : ℝ)) * ∑ r ∈ liftFiber p B u, (statStepRatio p c α B 1 r) ^ (1 - (2 : ℝ)))) =
      statPiMean p c α (B - 1) (fun u =>
        (bellmanStatQuotient p c B α v u) ^ 2 *
          (((1 / (p : ℝ)) * ∑ r ∈ liftFiber p B u, (statStepRatio p c α B 1 r)⁻¹) - 1)) +
      statPiMean p c α (B - 1) (fun u => (bellmanStatQuotient p c B α v u) ^ 2) := by
    unfold statPiMean; rw [← add_div, ← Finset.sum_add_distrib]; congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    have hinv : ∀ r : ℝ, r ^ (1 - (2 : ℝ)) = r⁻¹ := fun r => by
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    simp_rw [hinv]; ring
  have h2' : (μ / kirchhoffLamP p α) ^ 2 *
      (statPiMean p c α (B - 1) (fun u =>
        (bellmanStatQuotient p c B α v u) ^ 2 *
          (((1 / (p : ℝ)) * ∑ r ∈ liftFiber p B u, (statStepRatio p c α B 1 r)⁻¹) - 1)) +
      statPiMean p c α (B - 1) (fun u => (bellmanStatQuotient p c B α v u) ^ 2)) ≤
      statPiMean p c α B (fun r => (doobStatMarkovOp p c B α (bellmanStatQuotient p c B α v) r) ^ 2) := by
    rw [← hrew]
    have hpow2 : ∀ x : ℝ, x ^ (2 : ℝ) = x ^ 2 := fun x => by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simpa [hpow2] using h2
  linarith [h2', hvar]

end

end CollatzAnalytic.KrasikovDoobDirichletEnergyBase

-- APAF Bioinformatics | KrasikovDoobDirichletEnergyBase.lean | Approved | 2026-12-25
