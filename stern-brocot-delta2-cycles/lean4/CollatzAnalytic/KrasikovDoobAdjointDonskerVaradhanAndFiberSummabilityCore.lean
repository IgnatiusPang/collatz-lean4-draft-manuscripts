/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovDoobDonskerVaradhanBase
import CollatzAnalytic.KrasikovDoobTowerNilpotencyAndPolicyKLCore

/-!
# Doob Adjoint, Donsker-Varadhan Zero-Gap Principle & All-Policy Fiber Summability (`#666`)

Principal Wall 3 Milestone `#666` module containing Theorem 5 (all-policy Pinsker `L²(π)` bound,
unconditional `p = 3, α = 1` all-policy `L²(π)`-summability with `E_{π_B}[3 Z_{σ_{B+1}}] → 1`,
and sharp `p = 3` vs. `∀ p ≥ 5` Foil-2 dichotomy at `α = 1`) and principal declaration
`krasikov_doob_adjoint_donsker_varadhan_and_fiber_summability_core`
(`collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.KrasikovDoobAdjointDonskerVaradhanAndFiberSummabilityCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovStrictSubadditivityDefectBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovGeneralWeightLogRatioBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanDoobQuotientBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientAndL2EnergyCore
open CollatzAnalytic.KrasikovOperatorL2SandwichBase
open CollatzAnalytic.KrasikovOperatorL2SandwichAndDoobKLConvergenceCore
open CollatzAnalytic.KrasikovDoobRankOneMixingBase
open CollatzAnalytic.KrasikovDoobRankOneMixingAndDirichletEnergyCore
open CollatzAnalytic.KrasikovDoobTowerNilpotencyBase
open CollatzAnalytic.KrasikovDoobPolicyReversedKLBase
open CollatzAnalytic.KrasikovDoobTowerNilpotencyAndPolicyKLCore
open CollatzAnalytic.KrasikovDoobAdjointRevProjBase
open CollatzAnalytic.KrasikovDoobDonskerVaradhanBase

/-! ## 1. Helper: Exact `statHaarKL` Mean & Increment Decomposition -/

private lemma statHaarKL_nonneg {p M : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) :
    0 ≤ statHaarKL p c α M := by
  have hcpos : (0 : ℝ) < ((coprimeModP p (1 + M)).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp (by omega)).card_pos
  have hmean := statSyracuseDensity_mean_eq_one hp hp_odd hc hα M
  have hsum_eq : ∑ u ∈ coprimeModP p (1 + M), statSyracuseDensity p c α M u =
      ((coprimeModP p (1 + M)).card : ℝ) :=
    ((div_eq_iff hcpos.ne').mp hmean).trans (one_mul _)
  have hnn : 0 ≤ ∑ u ∈ coprimeModP p (1 + M),
      (statSyracuseDensity p c α M u * Real.log (statSyracuseDensity p c α M u) -
        statSyracuseDensity p c α M u + 1) :=
    Finset.sum_nonneg fun u hu => by
      have hx := statSyracuseDensity_nonneg_on (c := c) (α := α) (M := M) hp hα hu
      have hp_aux := mul_log_sub_add_one_pinsker_aux hx
      have hden_pos : 0 < 2 * statSyracuseDensity p c α M u + 4 := by linarith
      nlinarith [sq_nonneg (statSyracuseDensity p c α M u - 1)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_eq,
      Finset.sum_const, nsmul_eq_mul, mul_one] at hnn
  unfold statHaarKL; exact div_nonneg (by linarith) hcpos.le

private lemma stat_kl_increment_fiber_eq {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) :
    statHaarKL p c α B - statHaarKL p c α (B - 1) =
      (∑ u ∈ coprimeModP p B,
        (1 / (p : ℝ)) * ∑ r ∈ liftFiber p B u,
          if statSyracuseDensity p c α (B - 1) u = 0 then 0
          else statSyracuseDensity p c α (B - 1) u *
            (statStepRatio p c α B 1 r * Real.log (statStepRatio p c α B 1 r) -
              statStepRatio p c α B 1 r + 1)) /
      ((coprimeModP p B).card : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hcpos : (0 : ℝ) < ((coprimeModP p B).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp hB).card_pos
  have hfib : ∀ u ∈ coprimeModP p B,
      (1 / (p : ℝ)) * ∑ r ∈ liftFiber p B u,
          (if statSyracuseDensity p c α (B - 1) u = 0 then 0
           else statSyracuseDensity p c α (B - 1) u *
             (statStepRatio p c α B 1 r * Real.log (statStepRatio p c α B 1 r) -
               statStepRatio p c α B 1 r + 1)) =
        (1 / (p : ℝ)) * (∑ r ∈ liftFiber p B u,
            statSyracuseDensity p c α B r * Real.log (statSyracuseDensity p c α B r)) -
          statSyracuseDensity p c α (B - 1) u * Real.log (statSyracuseDensity p c α (B - 1) u) := by
    intro u hu
    have hm := statSyracuseDensity_martingale (M := B - 1) hp hp_odd hc hα
      (by simpa [show 1 + (B - 1) = B by omega] using hu)
    rw [show 1 + (B - 1) = B by omega, show B - 1 + 1 = B by omega] at hm
    have hsum_h : ∑ r ∈ liftFiber p B u, statSyracuseDensity p c α B r =
        (p : ℝ) * statSyracuseDensity p c α (B - 1) u := by
      have := congrArg (fun x => (p : ℝ) * x) hm; field_simp [hp_pos.ne'] at this; linarith
    by_cases hz : statSyracuseDensity p c α (B - 1) u = 0
    · rw [hz, zero_mul, sub_zero]
      have hsum0 : ∑ r ∈ liftFiber p B u,
          statSyracuseDensity p c α B r * Real.log (statSyracuseDensity p c α B r) = 0 :=
        Finset.sum_eq_zero fun r hr => by
          rw [statSyracuseDensity_lift_zero_of_zero hp hp_odd hc hB hα hu hz hr, zero_mul]
      rw [hsum0, mul_zero]; exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ => ite_eq_left rfl)
    · have hhu : 0 < statSyracuseDensity p c α (B - 1) u :=
        lt_of_le_of_ne (statSyracuseDensity_nonneg_on hp hα
          (by rwa [show 1 + (B - 1) = B by omega])) (Ne.symm hz)
      have hterm : ∀ r ∈ liftFiber p B u,
          (if statSyracuseDensity p c α (B - 1) u = 0 then 0
           else statSyracuseDensity p c α (B - 1) u *
             (statStepRatio p c α B 1 r * Real.log (statStepRatio p c α B 1 r) -
               statStepRatio p c α B 1 r + 1)) =
            statSyracuseDensity p c α B r * Real.log (statSyracuseDensity p c α B r) -
            statSyracuseDensity p c α B r * Real.log (statSyracuseDensity p c α (B - 1) u) -
            statSyracuseDensity p c α B r + statSyracuseDensity p c α (B - 1) u := by
        intro r hr
        rw [ite_eq_right hz]
        have hsr : statStepRatio p c α B 1 r =
            statSyracuseDensity p c α B r / statSyracuseDensity p c α (B - 1) u := by
          unfold statStepRatio; rw [show B + 1 - 1 = B by omega, (mem_liftFiber_iff.mp hr).2]
        rw [hsr]
        by_cases hr0 : statSyracuseDensity p c α B r = 0
        · rw [hr0]; simp
        · have hhr : 0 < statSyracuseDensity p c α B r :=
            lt_of_le_of_ne (statSyracuseDensity_nonneg_on hp hα
              (by simpa [add_comm] using (mem_liftFiber_iff.mp hr).1)) (Ne.symm hr0)
          rw [Real.log_div hhr.ne' hhu.ne']; field_simp [hhu.ne']
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_h, Finset.sum_const]
      have hcard_fib : (liftFiber p B u).card = p := by
        rw [liftFiber_eq_image hp hB hu, Finset.card_image_of_injOn
          (fun j₁ _ j₂ _ h => Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos B) (Nat.add_left_cancel h)),
          Finset.card_range]
      rw [hcard_fib, nsmul_eq_mul]; field_simp [hp_pos.ne']; ring
  unfold statHaarKL
  rw [show 1 + B = B + 1 by omega, show 1 + (B - 1) = B by omega,
      liftFiber_sum_eq hp hB, coprimeModP_card_succ_eq hp hB,
      Finset.sum_congr rfl hfib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  field_simp [hp_pos.ne', hcpos.ne']

/-! ## 2. Theorem 5: All-Policy Pinsker Bound, `p = 3` Summability & Foil-2 Dichotomy -/

/-- **Theorem 5a (`stat_kl_increment_ge_all_policy_sq`):**
For all odd primes `p ≥ 3`, `p ∤ c`, `α > 0`, `B ≥ 1`, and EVERY lift policy `σ`:
`(1 / (2 p²)) E_{π_{B-1}}[(γ_B(σ) - 1)²] ≤ statHaarKL B - statHaarKL (B - 1)`. -/
theorem stat_kl_increment_ge_all_policy_sq {p B : ℕ} {c : ℤ} {α : ℝ} {σ : ℕ → ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hpol : IsLiftPolicy p B σ) :
    (1 / (2 * (p : ℝ) ^ 2)) *
        statPiMean p c α (B - 1) (fun u => (statStepRatio p c α B 1 (σ u) - 1) ^ 2) ≤
      statHaarKL p c α B - statHaarKL p c α (B - 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by
    have : 3 ≤ p := by
      have h2 := hp.two_le
      omega
    exact_mod_cast this
  have hcpos : (0 : ℝ) < ((coprimeModP p B).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp hB).card_pos
  rw [stat_kl_increment_fiber_eq hp hp_odd hc hB hα]
  unfold statPiMean; rw [show 1 + (B - 1) = B by omega]
  rw [mul_div_assoc', Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun u hu => ?_) hcpos.le
  by_cases hz : statSyracuseDensity p c α (B - 1) u = 0
  · rw [hz, zero_mul, mul_zero]; exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => by rw [ite_eq_left rfl])
  · have hhu : 0 < statSyracuseDensity p c α (B - 1) u :=
      lt_of_le_of_ne (statSyracuseDensity_nonneg_on hp hα
        (by rwa [show 1 + (B - 1) = B by omega])) (Ne.symm hz)
    have hnn_term : ∀ r ∈ liftFiber p B u,
        0 ≤ statSyracuseDensity p c α (B - 1) u *
          (statStepRatio p c α B 1 r * Real.log (statStepRatio p c α B 1 r) -
            statStepRatio p c α B 1 r + 1) := fun r hr => by
      have hsr_nn : 0 ≤ statStepRatio p c α B 1 r := by
        unfold statStepRatio; rw [show B + 1 - 1 = B by omega, (mem_liftFiber_iff.mp hr).2]
        exact div_nonneg (statSyracuseDensity_nonneg_on hp hα
          (by simpa [add_comm] using (mem_liftFiber_iff.mp hr).1)) hhu.le
      have haux := mul_log_sub_add_one_pinsker_aux hsr_nn
      have hden_pos : 0 < 2 * statStepRatio p c α B 1 r + 4 := by linarith
      exact mul_nonneg hhu.le (by nlinarith [sq_nonneg (statStepRatio p c α B 1 r - 1)])
    have hle_single : statSyracuseDensity p c α (B - 1) u *
          (statStepRatio p c α B 1 (σ u) * Real.log (statStepRatio p c α B 1 (σ u)) -
            statStepRatio p c α B 1 (σ u) + 1) ≤
        ∑ r ∈ liftFiber p B u,
          if statSyracuseDensity p c α (B - 1) u = 0 then 0
          else statSyracuseDensity p c α (B - 1) u *
            (statStepRatio p c α B 1 r * Real.log (statStepRatio p c α B 1 r) -
              statStepRatio p c α B 1 r + 1) := by
      simp_rw [ite_eq_right hz]
      exact Finset.single_le_sum hnn_term (hpol u hu)
    have hm := statSyracuseDensity_martingale (M := B - 1) hp hp_odd hc hα
      (by simpa [show 1 + (B - 1) = B by omega] using hu)
    rw [show 1 + (B - 1) = B by omega, show B - 1 + 1 = B by omega] at hm
    have hsr_le_p : statStepRatio p c α B 1 (σ u) ≤ (p : ℝ) := by
      unfold statStepRatio; rw [show B + 1 - 1 = B by omega, (mem_liftFiber_iff.mp (hpol u hu)).2]
      have h1 : statSyracuseDensity p c α B (σ u) ≤
          ∑ r ∈ liftFiber p B u, statSyracuseDensity p c α B r :=
        Finset.single_le_sum (fun r hr =>
          statSyracuseDensity_nonneg_on hp hα (by simpa [add_comm] using (mem_liftFiber_iff.mp hr).1))
          (hpol u hu)
      have hsum_eq : ∑ r ∈ liftFiber p B u, statSyracuseDensity p c α B r =
          (p : ℝ) * statSyracuseDensity p c α (B - 1) u := by
        have := congrArg (fun x => (p : ℝ) * x) hm; field_simp [hp_pos.ne'] at this; linarith
      exact (div_le_iff₀ hhu).mpr (h1.trans_eq hsum_eq)
    have hsr_nn : 0 ≤ statStepRatio p c α B 1 (σ u) := by
      unfold statStepRatio; rw [show B + 1 - 1 = B by omega, (mem_liftFiber_iff.mp (hpol u hu)).2]
      exact div_nonneg (statSyracuseDensity_nonneg_on hp hα
        (by simpa [add_comm] using (mem_liftFiber_iff.mp (hpol u hu)).1)) hhu.le
    have hpin := mul_log_sub_add_one_pinsker_aux hsr_nn
    have hkl_nn : 0 ≤ statStepRatio p c α B 1 (σ u) * Real.log (statStepRatio p c α B 1 (σ u)) -
        statStepRatio p c α B 1 (σ u) + 1 := by
      have hden_pos : 0 < 2 * statStepRatio p c α B 1 (σ u) + 4 := by linarith
      nlinarith [sq_nonneg (statStepRatio p c α B 1 (σ u) - 1)]
    have h2p4 : 2 * statStepRatio p c α B 1 (σ u) + 4 ≤ 6 * (p : ℝ) := by linarith
    have hstep : (1 / (2 * (p : ℝ))) * (statStepRatio p c α B 1 (σ u) - 1) ^ 2 ≤
        statStepRatio p c α B 1 (σ u) * Real.log (statStepRatio p c α B 1 (σ u)) -
          statStepRatio p c α B 1 (σ u) + 1 := by
      have hmul : 3 * (statStepRatio p c α B 1 (σ u) - 1) ^ 2 ≤
          6 * (p : ℝ) * (statStepRatio p c α B 1 (σ u) * Real.log (statStepRatio p c α B 1 (σ u)) -
            statStepRatio p c α B 1 (σ u) + 1) :=
        hpin.trans (mul_le_mul_of_nonneg_right h2p4 hkl_nn)
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 6 * (p : ℝ))
      field_simp [hp_pos.ne'] at hdiv ⊢; linarith
    have hfin := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep hhu.le)
      (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
    have hrew : (1 / (2 * (p : ℝ) ^ 2)) *
          (statSyracuseDensity p c α (B - 1) u * (statStepRatio p c α B 1 (σ u) - 1) ^ 2) =
        (1 / (p : ℝ)) * (statSyracuseDensity p c α (B - 1) u *
          ((1 / (2 * (p : ℝ))) * (statStepRatio p c α B 1 (σ u) - 1) ^ 2)) := by
      field_simp [hp_pos.ne']
    rw [hrew]
    exact hfin.trans (mul_le_mul_of_nonneg_left hle_single (by positivity))

/-- **Theorem 5b (`p3_alpha1_all_policy_l2_summable_and_section_mass_tendsto_one`):**
At `p = 3, α = 1`, for every `3 ∤ c` and EVERY lift-policy sequence `σ`,
`E_{π_B}[(γ_{B+1}(σ_{B+1}) - 1)²]` is summable, tends to `0`, and `E_{π_B}[3 Z_{σ_{B+1}}] → 1`. -/
theorem p3_alpha1_all_policy_l2_summable_and_section_mass_tendsto_one {c : ℤ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (σ : ℕ → ℕ → ℕ)
    (hpol : ∀ B : ℕ, IsLiftPolicy 3 (B + 1) (σ (B + 1))) :
    let d : ℕ → ℝ := fun B =>
      statPiMean 3 c 1 B (fun u => (statStepRatio 3 c 1 (B + 1) 1 (σ (B + 1) u) - 1) ^ 2)
    Summable d ∧
    Tendsto d atTop (nhds 0) ∧
    Tendsto (fun B : ℕ =>
        statPiMean 3 c 1 B (fun w => (3 : ℝ) * policySectionMass 3 c 1 (B + 1) (σ (B + 1)) w))
      atTop (nhds 1) := by
  intro d
  obtain ⟨C_KL, _, hKL_bd⟩ := statSyracuseDensity_three_one_l2_lp_orlicz_bounds.2.2
  have hp : Nat.Prime 3 := by decide
  have hp_odd : (3 : ℕ) % 2 = 1 := by decide
  have hd_nn : ∀ B : ℕ, 0 ≤ d B := fun B => by
    unfold d statPiMean
    exact div_nonneg (Finset.sum_nonneg fun u hu =>
      mul_nonneg (statSyracuseDensity_nonneg_on hp one_pos hu) (sq_nonneg _)) (by positivity)
  have hsum_le : ∀ N : ℕ, ∑ B ∈ Finset.range N, d B ≤ 18 * C_KL := fun N => by
    have htel : ∑ B ∈ Finset.range N, (statHaarKL 3 c 1 (B + 1) - statHaarKL 3 c 1 B) =
        statHaarKL 3 c 1 N - statHaarKL 3 c 1 0 := Finset.sum_range_sub (statHaarKL 3 c 1) N
    have hbd_step : ∑ B ∈ Finset.range N, (1 / 18 : ℝ) * d B ≤
        ∑ B ∈ Finset.range N, (statHaarKL 3 c 1 (B + 1) - statHaarKL 3 c 1 B) :=
      Finset.sum_le_sum fun B _ => by
        have h := stat_kl_increment_ge_all_policy_sq (p := 3) (B := B + 1) (c := c) (α := 1)
          hp hp_odd hc (by omega) one_pos (hpol B)
        simp only [Nat.add_sub_cancel] at h
        have hc18 : (1 / (2 * ((3 : ℕ) : ℝ) ^ 2)) = (1 / 18 : ℝ) := by norm_num
        rw [hc18] at h; exact h
    rw [← Finset.mul_sum, htel] at hbd_step
    have hkl0 := statHaarKL_nonneg (p := 3) (M := 0) (c := c) (α := 1) hp hp_odd hc one_pos
    have hklN := hKL_bd (c := c) (M := N) hc
    linarith
  have hsum : Summable d := summable_of_sum_range_le hd_nn hsum_le
  have htend0 : Tendsto d atTop (nhds 0) := hsum.tendsto_atTop_zero
  have htend1 : Tendsto (fun B : ℕ =>
      statPiMean 3 c 1 B (fun w => (3 : ℝ) * policySectionMass 3 c 1 (B + 1) (σ (B + 1)) w))
      atTop (nhds 1) := by
    have hrew : (fun B : ℕ =>
          statPiMean 3 c 1 B (fun w => (3 : ℝ) * policySectionMass 3 c 1 (B + 1) (σ (B + 1)) w)) =
        fun B : ℕ =>
          statPiMean 3 c 1 B (fun u => statStepRatio 3 c 1 (B + 1) 1 (σ (B + 1) u)) := by
      funext B
      have h2a := (policySectionMass_pi_mean_eq_haar_lift_density (p := 3) (B := B + 1)
        (c := c) (α := 1) hp (by omega) one_pos (hpol B)).2
      simp only [Nat.add_sub_cancel] at h2a
      exact h2a fun u hu => statSyracuseDensity_three_one_pos hc (by simpa [add_comm] using hu)
    rw [hrew]
    have hsq_le : ∀ B : ℕ,
        (statPiMean 3 c 1 B (fun u => statStepRatio 3 c 1 (B + 1) 1 (σ (B + 1) u)) - 1) ^ 2 ≤ d B := by
      intro B
      have hcpos : (0 : ℝ) < ((coprimeModP 3 (1 + B)).card : ℝ) := by
        exact_mod_cast (coprimeModP_nonempty hp (by omega)).card_pos
      have hmean1 := statSyracuseDensity_mean_eq_one hp hp_odd hc one_pos B
      have hsub : statPiMean 3 c 1 B (fun u => statStepRatio 3 c 1 (B + 1) 1 (σ (B + 1) u)) - 1 =
          statPiMean 3 c 1 B (fun u => statStepRatio 3 c 1 (B + 1) 1 (σ (B + 1) u) - 1) := by
        unfold statPiMean
        simp_rw [mul_sub, mul_one]; rw [Finset.sum_sub_distrib, sub_div, hmean1]
      rw [hsub]; unfold d statPiMean
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (coprimeModP 3 (1 + B))
        (fun u => Real.sqrt (statSyracuseDensity 3 c 1 B u))
        (fun u => Real.sqrt (statSyracuseDensity 3 c 1 B u) *
          (statStepRatio 3 c 1 (B + 1) 1 (σ (B + 1) u) - 1))
      have hsum_s : ∑ u ∈ coprimeModP 3 (1 + B),
            (Real.sqrt (statSyracuseDensity 3 c 1 B u)) ^ 2 =
          ((coprimeModP 3 (1 + B)).card : ℝ) := by
        have hcg : ∑ u ∈ coprimeModP 3 (1 + B),
              (Real.sqrt (statSyracuseDensity 3 c 1 B u)) ^ 2 =
            ∑ u ∈ coprimeModP 3 (1 + B), statSyracuseDensity 3 c 1 B u :=
          Finset.sum_congr rfl fun u hu =>
            Real.sq_sqrt (statSyracuseDensity_nonneg_on (c := c) (α := 1) (M := B) hp one_pos hu)
        rw [hcg]; exact ((div_eq_iff hcpos.ne').mp hmean1).trans (one_mul _)
      have hsum_l : ∑ u ∈ coprimeModP 3 (1 + B),
            Real.sqrt (statSyracuseDensity 3 c 1 B u) *
              (Real.sqrt (statSyracuseDensity 3 c 1 B u) *
                (statStepRatio 3 c 1 (B + 1) 1 (σ (B + 1) u) - 1)) =
          ∑ u ∈ coprimeModP 3 (1 + B),
            statSyracuseDensity 3 c 1 B u *
              (statStepRatio 3 c 1 (B + 1) 1 (σ (B + 1) u) - 1) :=
        Finset.sum_congr rfl fun u hu => by
          rw [← mul_assoc, Real.mul_self_sqrt (statSyracuseDensity_nonneg_on hp one_pos hu)]
      have hsum_r : ∑ u ∈ coprimeModP 3 (1 + B),
            (Real.sqrt (statSyracuseDensity 3 c 1 B u) *
              (statStepRatio 3 c 1 (B + 1) 1 (σ (B + 1) u) - 1)) ^ 2 =
          ∑ u ∈ coprimeModP 3 (1 + B),
            statSyracuseDensity 3 c 1 B u *
              (statStepRatio 3 c 1 (B + 1) 1 (σ (B + 1) u) - 1) ^ 2 :=
        Finset.sum_congr rfl fun u hu => by
          rw [mul_pow, Real.sq_sqrt (statSyracuseDensity_nonneg_on hp one_pos hu)]
      rw [hsum_s, hsum_l, hsum_r] at hcs
      rw [div_pow]
      exact (div_le_div_iff₀ (pow_pos hcpos 2) hcpos).mpr (by nlinarith)
    have hsq_tend : Tendsto (fun B : ℕ =>
        (statPiMean 3 c 1 B (fun u => statStepRatio 3 c 1 (B + 1) 1 (σ (B + 1) u)) - 1) ^ 2)
        atTop (nhds 0) :=
      squeeze_zero (fun _ => sq_nonneg _) hsq_le htend0
    have habs_tend : Tendsto (fun B : ℕ =>
        |statPiMean 3 c 1 B (fun u => statStepRatio 3 c 1 (B + 1) 1 (σ (B + 1) u)) - 1|)
        atTop (nhds 0) := by
      have hs := hsq_tend.sqrt
      simp only [Real.sqrt_zero, Real.sqrt_sq_eq_abs] at hs; exact hs
    have hdiff_tend : Tendsto (fun B : ℕ =>
        statPiMean 3 c 1 B (fun u => statStepRatio 3 c 1 (B + 1) 1 (σ (B + 1) u)) - 1)
        atTop (nhds 0) := tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Real.norm_eq_abs] using habs_tend)
    simpa using hdiff_tend.add_const (1 : ℝ)
  exact ⟨hsum, htend0, htend1⟩

/-- **Theorem 5c (`p3_vs_pge5_alpha1_dv_and_policy_section_dichotomy`):**
Sharp Foil-2 dichotomy at `α = 1` separating `p = 3` from every odd prime `p ≥ 5`. -/
theorem p3_vs_pge5_alpha1_dv_and_policy_section_dichotomy :
    (∀ {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) (σ : ℕ → ℕ → ℕ),
      (∀ B : ℕ, IsLiftPolicy 3 (B + 1) (σ (B + 1))) →
      Summable (fun B : ℕ =>
        statPiMean 3 c 1 B (fun u => (statStepRatio 3 c 1 (B + 1) 1 (σ (B + 1) u) - 1) ^ 2)) ∧
      Tendsto (fun B : ℕ =>
          statPiMean 3 c 1 B (fun w => (3 : ℝ) * policySectionMass 3 c 1 (B + 1) (σ (B + 1)) w))
        atTop (nhds 1)) ∧
    (∀ {c : ℤ} {B : ℕ} {μ : ℝ} {σ : ℕ → ℕ} {v ν : ℕ → ℝ},
      ¬ ((3 : ℤ) ∣ c) → 1 ≤ B →
      IsExactBellmanEigenpair 3 c B 1 μ v →
      IsOptimalBellmanPolicy 3 B c 1 μ v σ →
      IsPolicyBiEigenpair 3 B c 1 μ σ ν →
      chainStepKL (coprimeModP 3 B) (doobTwistedMeasure 3 B ν v)
          (doobTwistedRevKernel 3 B c 1 μ σ ν)
          (fun w u => doobTimeReversedKernel 3 c 1 B w (σ u)) =
        Real.log ((3 : ℝ) / (μ / kirchhoffLamP 3 1))) ∧
    (∀ {p B : ℕ} {c : ℤ} {μ : ℝ} {σ : ℕ → ℕ} {v ν η : ℕ → ℝ} {R : ℕ → ℕ → ℝ},
      p.Prime → 5 ≤ p → ¬ ((p : ℤ) ∣ c) → 2 ≤ B →
      IsExactBellmanEigenpair p c B 1 μ v →
      (∀ w ∈ coprimeModP p B, 0 < ν w) →
      (∀ w ∈ coprimeModP p B,
        ∑ u ∈ coprimeModP p B, (p : ℝ) * doobTimeReversedKernel p c 1 B w (σ u) * ν u ≤
          (μ / kirchhoffLamP p 1) * ν w) →
      (IsRevChainStationary (coprimeModP p B) η R →
        (∀ w ∈ coprimeModP p B, ∀ u ∈ coprimeModP p B,
          0 < η w * R w u → 0 < doobTimeReversedKernel p c 1 B w (σ u)) →
        Real.log (p : ℝ) + Real.log (40 / 39 : ℝ) ≤
          chainStepKL (coprimeModP p B) η R
            (fun w u => doobTimeReversedKernel p c 1 B w (σ u))) ∧
      (IsRevChainStationary (coprimeModP p B) η (normalizedSectionKernel p B c 1 σ) →
        ∑ w ∈ coprimeModP p B, η w * Real.log ((p : ℝ) * policySectionMass p c 1 B σ w) ≤
          Real.log (39 / 40 : ℝ))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc σ hpol
    have h := p3_alpha1_all_policy_l2_summable_and_section_mass_tendsto_one hc σ hpol
    exact ⟨h.1, h.2.2⟩
  · intro c B μ σ v ν hc hB he hopt hbi
    have hposB : ∀ r ∈ coprimeModP 3 (B + 1), 0 < statSyracuseDensity 3 c 1 B r :=
      fun r hr => statSyracuseDensity_three_one_pos hc (by simpa [add_comm] using hr)
    have hstat_t := doobTwisted_chain_stationary (by decide) (by decide) hc hB one_pos he hposB hopt hbi
    exact bellman_doob_twisted_zero_gap_kl_identity (by decide) (by decide) hc hB one_pos he hposB hopt hbi hstat_t
  · intro p B c μ σ v ν η R hp hp5 hc hB he hν_pos hsup
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hlam1 : kirchhoffLamP p 1 = 1 := by unfold kirchhoffLamP; norm_num
    have hμ_lt : μ < 39 / 40 :=
      ((p3_vs_pge5_alpha1_rank1_ceiling_dichotomy.2.1 hp hp5 hc (by omega)).2.2 he).1
    have hρ_pos : 0 < μ / kirchhoffLamP p 1 := by rw [hlam1, div_one]; exact he.1
    have hρ_lt : μ / kirchhoffLamP p 1 < 39 / 40 := by rwa [hlam1, div_one]
    constructor
    · intro hstat hsupp
      have hdv := donsker_varadhan_policy_kl_ge_log_p_div_rho hp one_pos hρ_pos hν_pos hsup hstat hsupp
      rw [Real.log_div hp_pos.ne' hρ_pos.ne'] at hdv
      have hlog_lt := Real.log_le_log hρ_pos hρ_lt.le
      have hinv : Real.log (40 / 39 : ℝ) = -Real.log (39 / 40 : ℝ) := by
        rw [show (40 / 39 : ℝ) = (39 / 40 : ℝ)⁻¹ by norm_num, Real.log_inv]
      linarith
    · intro hstat
      have hbd := normalized_section_chain_log_rho_ge_mean_log_pZ hp one_pos hρ_pos hν_pos hsup hstat
      exact hbd.trans (Real.log_le_log hρ_pos hρ_lt.le)

/-! ## 3. Principal Declaration `#666` -/

/-- **Principal Declaration `#666` (`krasikov_doob_adjoint_donsker_varadhan_and_fiber_summability_core`):**
Bundles the parameter-free adjoint reverse-projection chain `M_B^{rev}` (exact `L²(π_{B-1})`
adjointness to `A_B`, stationarity, and universal `B`-step rank-1 nilpotency including dead
cosets), policy-section conservation (`E_π[p Z_σ] = E_Haar[h_B(σ)]`, `E_Haar[p Z_σ] = 1` for
`B ≥ 2`), the zero-Jensen-gap Donsker-Varadhan variational principle, the two exact non-negative
KL splits and `B`-step data-processing ceiling, all-policy Pinsker `L²(π)`-summability at
`p = 3, α = 1`, and the sharp `p = 3` vs. `∀ p ≥ 5` Foil-2 dichotomy
(`collatz_conjecture_closed = false`). -/
theorem krasikov_doob_adjoint_donsker_varadhan_and_fiber_summability_core :
    (∀ {p B : ℕ} {c : ℤ} {α : ℝ} (f g : ℕ → ℝ),
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 0 < α →
      statPiMean p c α (B - 1) (fun u => doobFiberAvgOp p c α B f u * g u) =
        statPiMean p c α (B - 1) (fun w => f w * doobRevProjOp p c α B g w)) ∧
    (∀ {p B K w u : ℕ} {c : ℤ} {α : ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → B ≤ K → 0 < α →
      w ∈ coprimeModP p B → u ∈ coprimeModP p B →
      doobRevProjMatrixIter p c α B K w u =
        statSyracuseDensity p c α (B - 1) u / ((coprimeModP p B).card : ℝ)) ∧
    (∀ {p B : ℕ} {c : ℤ} {α : ℝ} {σ : ℕ → ℕ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 2 ≤ B → 0 < α → IsLiftPolicy p B σ →
      (∑ w ∈ coprimeModP p B, (p : ℝ) * policySectionMass p c α B σ w) /
        ((coprimeModP p B).card : ℝ) = 1 ∧
      statPiMean p c α (B - 1) (fun w => (p : ℝ) * policySectionMass p c α B σ w) =
        (∑ u ∈ coprimeModP p B, statSyracuseDensity p c α B (σ u)) /
          ((coprimeModP p B).card : ℝ)) ∧
    (∀ {p B : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ} {v ν : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 0 < α →
      IsExactBellmanEigenpair p c B α μ v →
      (∀ r ∈ coprimeModP p (B + 1), 0 < statSyracuseDensity p c α B r) →
      IsOptimalBellmanPolicy p B c α μ v σ →
      IsPolicyBiEigenpair p B c α μ σ ν →
      chainStepKL (coprimeModP p B) (doobTwistedMeasure p B ν v)
          (doobTwistedRevKernel p B c α μ σ ν)
          (fun w u => doobTimeReversedKernel p c α B w (σ u)) =
        Real.log ((p : ℝ) / (μ / kirchhoffLamP p α)) ∧
      (1 / (B : ℝ)) * stateDistKL (coprimeModP p B) (doobTwistedMeasure p B ν v)
          (fun u => statSyracuseDensity p c α (B - 1) u / ((coprimeModP p B).card : ℝ)) +
        ∑ w ∈ coprimeModP p B, ∑ u ∈ coprimeModP p B,
          (doobTwistedMeasure p B ν v w * doobTwistedRevKernel p B c α μ σ ν w u) *
            Real.log (1 / policyFiberShare p c α B σ w u) ≤
        Real.log ((p : ℝ) / (μ / kirchhoffLamP p α))) ∧
    (∀ {p B : ℕ} {c : ℤ} {α : ℝ} {σ : ℕ → ℕ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 0 < α → IsLiftPolicy p B σ →
      (1 / (2 * (p : ℝ) ^ 2)) *
          statPiMean p c α (B - 1) (fun u => (statStepRatio p c α B 1 (σ u) - 1) ^ 2) ≤
        statHaarKL p c α B - statHaarKL p c α (B - 1)) ∧
    (∀ {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) (σ : ℕ → ℕ → ℕ),
      (∀ B : ℕ, IsLiftPolicy 3 (B + 1) (σ (B + 1))) →
      Summable (fun B : ℕ =>
        statPiMean 3 c 1 B (fun u => (statStepRatio 3 c 1 (B + 1) 1 (σ (B + 1) u) - 1) ^ 2)) ∧
      Tendsto (fun B : ℕ =>
          statPiMean 3 c 1 B (fun w => (3 : ℝ) * policySectionMass 3 c 1 (B + 1) (σ (B + 1)) w))
        atTop (nhds 1)) :=
  ⟨fun f g hp ho hc hB hα => doobFiberAvgOp_adjoint_doobRevProjOp hp ho hc hB hα f g,
   fun hp ho hc hB hBK hα hw hu => doobRevProjMatrixIter_rank_one_nilpotent hp ho hc hB hBK hα hw hu,
   fun hp ho hc hB hα hpol =>
     ⟨policySectionMass_haar_mean_eq_one hp ho hc hB hα hpol,
      (policySectionMass_pi_mean_eq_haar_lift_density hp (by omega) hα hpol).1⟩,
   fun hp ho hc hB hα he hposB hopt hbi =>
     let hstat_t := doobTwisted_chain_stationary hp ho hc hB hα he hposB hopt hbi
     ⟨bellman_doob_twisted_zero_gap_kl_identity hp ho hc hB hα he hposB hopt hbi hstat_t,
      bellman_doob_twisted_kl_data_processing_ceiling hp ho hc hB hα he hposB hopt hbi⟩,
   fun hp ho hc hB hα hpol => stat_kl_increment_ge_all_policy_sq hp ho hc hB hα hpol,
   fun hc σ hpol => p3_vs_pge5_alpha1_dv_and_policy_section_dichotomy.1 hc σ hpol⟩

end

end CollatzAnalytic.KrasikovDoobAdjointDonskerVaradhanAndFiberSummabilityCore

-- APAF Bioinformatics | KrasikovDoobAdjointDonskerVaradhanAndFiberSummabilityCore.lean | Approved | 2026-12-25