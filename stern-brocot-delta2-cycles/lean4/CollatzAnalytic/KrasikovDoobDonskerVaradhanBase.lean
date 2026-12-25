/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovDoobAdjointRevProjBase

/-!
# Zero-Gap Donsker-Varadhan Principle, KL Splits & `B`-Step Data-Processing Ceiling

Theorems 3--4 for Wall 3 Milestone `#666`
(`KrasikovDoobAdjointDonskerVaradhanAndFiberSummabilityCore`), proving unconditionally across
all odd primes `p ≥ 3`, `p ∤ c`, `α > 0` (zero `orderOf`, zero `sorry`, zero `maxHeartbeats`,
`collatz_conjecture_closed = false`):
1. **Theorem 3:** Zero-Jensen-gap Donsker-Varadhan variational principle
   `log(p / ρ) ≤ chainStepKL η R Q_σ`, exact equality at the Doob-twisted bi-eigenpair chain
   `(tmu, tQ)` (even if `ν` has zeros), and normalised-section lower bound
   `E_η[log(p Z_σ)] ≤ log ρ`.
2. **Theorem 4:** Exact non-negative section-mass Pythagorean split, exact non-negative
   `M_B^{rev}` + lift-share `θ_σ` split, 1-step log-sum pushforward inequality, and `B`-step
   data-processing ceiling `(1 / B) KL(tmu || π_{B-1}) + E[-log θ_σ] ≤ log(p / ρ)`.
-/

namespace CollatzAnalytic.KrasikovDoobDonskerVaradhanBase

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
open CollatzAnalytic.KrasikovDoobRankOneMixingBase
open CollatzAnalytic.KrasikovDoobTowerNilpotencyBase
open CollatzAnalytic.KrasikovDoobPolicyReversedKLBase
open CollatzAnalytic.KrasikovDoobAdjointRevProjBase

/-! ## 1. Definitions: Stationary Chains, Bi-Eigenpairs, Doob-Twisted Chain & KL -/

/-- Non-negative non-trivial left eigenpair `(μ / λ_p, ν)` of `p Q_σ` (`∑_u p Q_B(w, σ u) ν u = ρ ν w`). -/
def IsPolicyBiEigenpair (p B : ℕ) (c : ℤ) (α μ : ℝ) (σ : ℕ → ℕ) (ν : ℕ → ℝ) : Prop :=
  (∀ w ∈ coprimeModP p B, 0 ≤ ν w) ∧
  (∃ w ∈ coprimeModP p B, 0 < ν w) ∧
  ∀ w ∈ coprimeModP p B,
    ∑ u ∈ coprimeModP p B, (p : ℝ) * doobTimeReversedKernel p c α B w (σ u) * ν u =
      (μ / kirchhoffLamP p α) * ν w

/-- Doob-twisted stationary measure `tmu(u) = ν u * v u / ∑_z ν z * v z`. -/
def doobTwistedMeasure (p B : ℕ) (ν v : ℕ → ℝ) (u : ℕ) : ℝ :=
  ν u * v u / ∑ z ∈ coprimeModP p B, ν z * v z

/-- Doob-twisted transition kernel `tQ(w, u) = p Q_B(w, σ u) ν u / (ρ ν w)` (`0` if `ν w = 0`). -/
def doobTwistedRevKernel (p B : ℕ) (c : ℤ) (α μ : ℝ) (σ : ℕ → ℕ) (ν : ℕ → ℝ) (w u : ℕ) : ℝ :=
  if ν w = 0 then 0
  else (p : ℝ) * doobTimeReversedKernel p c α B w (σ u) * ν u /
    ((μ / kirchhoffLamP p α) * ν w)

/-- Normalised section kernel `Q_hat_σ(w, u) = Q_B(w, σ u) / Z_σ(w)` (`0` if `Z_σ w = 0`). -/
def normalizedSectionKernel (p B : ℕ) (c : ℤ) (α : ℝ) (σ : ℕ → ℕ) (w u : ℕ) : ℝ :=
  if policySectionMass p c α B σ w = 0 then 0
  else doobTimeReversedKernel p c α B w (σ u) / policySectionMass p c α B σ w

/-! ## 2. Theorem 3: Zero-Gap Donsker-Varadhan Principle -/

/-- **Theorem 3a (`donsker_varadhan_policy_kl_ge_log_p_div_rho`):**
For every positive super-eigenvector `p Q_σ ν ≤ ρ ν` and every stationary chain `(η, R)`
supported on `supp(Q_σ)`, `log(p / ρ) ≤ chainStepKL η R Q_σ`. -/
theorem donsker_varadhan_policy_kl_ge_log_p_div_rho {p B : ℕ} {c : ℤ} {α ρ : ℝ}
    {σ : ℕ → ℕ} {ν η : ℕ → ℝ} {R : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hα : 0 < α) (hρ : 0 < ρ)
    (hν_pos : ∀ w ∈ coprimeModP p B, 0 < ν w)
    (hsup : ∀ w ∈ coprimeModP p B,
      ∑ u ∈ coprimeModP p B, (p : ℝ) * doobTimeReversedKernel p c α B w (σ u) * ν u ≤ ρ * ν w)
    (hstat : IsRevChainStationary (coprimeModP p B) η R)
    (hsupp : ∀ w ∈ coprimeModP p B, ∀ u ∈ coprimeModP p B,
      0 < η w * R w u → 0 < doobTimeReversedKernel p c α B w (σ u)) :
    Real.log ((p : ℝ) / ρ) ≤
      chainStepKL (coprimeModP p B) η R (fun w u => doobTimeReversedKernel p c α B w (σ u)) := by
  set S := coprimeModP p B
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hrow : ∀ w ∈ S, 0 < η w →
      Real.log ((p : ℝ) / ρ) + (∑ u ∈ S, R w u * Real.log (ν u) - Real.log (ν w)) ≤
        ∑ u ∈ S, R w u * Real.log (R w u / doobTimeReversedKernel p c α B w (σ u)) := by
    intro w hw hw_pos
    let b : ℕ → ℝ := fun u => (p : ℝ) * doobTimeReversedKernel p c α B w (σ u) * ν u / (ρ * ν w)
    have hb_nn : ∀ u ∈ S, 0 ≤ b u := fun u hu =>
      div_nonneg (mul_nonneg (mul_nonneg hp_pos.le (doobTimeReversedKernel_nonneg hp hα))
        (hν_pos u hu).le) (mul_pos hρ (hν_pos w hw)).le
    have hb_le : ∑ u ∈ S, b u ≤ 1 := by
      dsimp only [b]; rw [← Finset.sum_div]
      exact (div_le_one (mul_pos hρ (hν_pos w hw))).mpr (hsup w hw)
    have hlog := sum_mul_log_div_ge_sub S (fun u => R w u) b
      (fun u hu => hstat.2.1.1 w hw u hu) hb_nn
      (fun u hu hRu => div_pos (mul_pos (mul_pos hp_pos (hsupp w hw u hu (mul_pos hw_pos hRu)))
        (hν_pos u hu)) (mul_pos hρ (hν_pos w hw)))
    have hsumR := hstat.2.1.2 w hw hw_pos
    have hsplit : ∑ u ∈ S, R w u * Real.log (R w u / b u) =
        (∑ u ∈ S, R w u * Real.log (R w u / doobTimeReversedKernel p c α B w (σ u))) -
        Real.log ((p : ℝ) / ρ) + (Real.log (ν w) - ∑ u ∈ S, R w u * Real.log (ν u)) := by
      have hterm : ∀ u ∈ S, R w u * Real.log (R w u / b u) =
          R w u * Real.log (R w u / doobTimeReversedKernel p c α B w (σ u)) -
          R w u * Real.log ((p : ℝ) / ρ) + R w u * Real.log (ν w) - R w u * Real.log (ν u) := by
        intro u hu
        by_cases h0 : R w u = 0
        · simp [h0]
        · have hRu : 0 < R w u := lt_of_le_of_ne (hstat.2.1.1 w hw u hu) (Ne.symm h0)
          have hQu := hsupp w hw u hu (mul_pos hw_pos hRu)
          have hνu := hν_pos u hu; have hνw := hν_pos w hw
          have hf : R w u / b u =
              (R w u / doobTimeReversedKernel p c α B w (σ u)) *
              (((p : ℝ) / ρ)⁻¹ * (ν w * (ν u)⁻¹)) := by
            dsimp only [b]; field_simp [hp_pos.ne', hρ.ne', hQu.ne', hνu.ne', hνw.ne']
          rw [hf, Real.log_mul (div_pos hRu hQu).ne' (by positivity),
              Real.log_mul (by positivity) (by positivity),
              Real.log_mul hνw.ne' (inv_pos.mpr hνu).ne',
              Real.log_inv, Real.log_inv]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hsumR, one_mul, one_mul]
      ring
    linarith
  have htel : ∑ w ∈ S, η w * (∑ u ∈ S, R w u * Real.log (ν u) - Real.log (ν w)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have h2 : ∑ w ∈ S, ∑ u ∈ S, η w * (R w u * Real.log (ν u)) =
        ∑ u ∈ S, η u * Real.log (ν u) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u hu => ?_
      rw [← hstat.2.2 u hu, Finset.sum_mul]; exact Finset.sum_congr rfl fun w _ => by ring
    linarith
  have hsum : ∑ w ∈ S, η w * (Real.log ((p : ℝ) / ρ) +
        (∑ u ∈ S, R w u * Real.log (ν u) - Real.log (ν w))) ≤
      ∑ w ∈ S, η w * ∑ u ∈ S, R w u * Real.log (R w u / doobTimeReversedKernel p c α B w (σ u)) :=
    Finset.sum_le_sum fun w hw => by
      by_cases h0 : η w = 0
      · rw [h0, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hrow w hw (lt_of_le_of_ne (hstat.1.1 w hw) (Ne.symm h0)))
          (hstat.1.1 w hw)
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hstat.1.2, one_mul, htel, add_zero] at hsum
  refine hsum.trans_eq ?_
  unfold chainStepKL; refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring

/-- **Theorem 3b (`doobTwisted_chain_stationary`):**
The Doob-twisted bi-eigenpair chain `(tmu, tQ)` is stationary on `coprimeModP p B`
(even if `ν` vanishes on some cosets). -/
theorem doobTwisted_chain_stationary {p B : ℕ} {c : ℤ} {α μ : ℝ}
    {σ : ℕ → ℕ} {v ν : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α)
    (he : IsExactBellmanEigenpair p c B α μ v)
    (hposB : ∀ r ∈ coprimeModP p (B + 1), 0 < statSyracuseDensity p c α B r)
    (hopt : IsOptimalBellmanPolicy p B c α μ v σ)
    (hbi : IsPolicyBiEigenpair p B c α μ σ ν) :
    IsRevChainStationary (coprimeModP p B)
      (doobTwistedMeasure p B ν v)
      (doobTwistedRevKernel p B c α μ σ ν) := by
  set S := coprimeModP p B
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hρ_pos : 0 < μ / kirchhoffLamP p α := div_pos he.1 hlam_pos
  have hposB1 : ∀ u ∈ S, 0 < statSyracuseDensity p c α (B - 1) u :=
    fun _ hu => statSyracuseDensity_prev_pos_of_succ_pos hp hp_odd hc hB hα hposB hu
  set Z : ℝ := ∑ z ∈ S, ν z * v z
  have hZ_pos : 0 < Z := by
    obtain ⟨w₀, hw₀, hνw₀⟩ := hbi.2.1
    exact lt_of_lt_of_le (mul_pos hνw₀ (he.2.1 w₀ hw₀))
      (Finset.single_le_sum (fun z hz => mul_nonneg (hbi.1 z hz) (he.2.1 z hz).le) hw₀)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro u hu; exact div_nonneg (mul_nonneg (hbi.1 u hu) (he.2.1 u hu).le) hZ_pos.le
  · unfold doobTwistedMeasure; rw [← Finset.sum_div]; exact div_self hZ_pos.ne'
  · intro w hw u hu
    unfold doobTwistedRevKernel; split_ifs with hz
    · exact le_rfl
    · have hνw : 0 < ν w := lt_of_le_of_ne (hbi.1 w hw) (Ne.symm hz)
      exact div_nonneg (mul_nonneg (mul_nonneg hp_pos.le (doobTimeReversedKernel_nonneg hp hα))
        (hbi.1 u hu)) (mul_pos hρ_pos hνw).le
  · intro w hw hmu_pos
    have hνw_ne : ν w ≠ 0 := by
      intro hz; unfold doobTwistedMeasure at hmu_pos; rw [hz, zero_mul, zero_div] at hmu_pos
      exact lt_irrefl 0 hmu_pos
    have hνw : 0 < ν w := lt_of_le_of_ne (hbi.1 w hw) (Ne.symm hνw_ne)
    unfold doobTwistedRevKernel
    simp_rw [ite_eq_right hνw_ne]; rw [← Finset.sum_div, hbi.2.2 w hw, div_self (mul_pos hρ_pos hνw).ne']
  · intro u hu
    have hv_eig : ∑ w ∈ S, (p : ℝ) * doobTimeReversedKernel p c α B w (σ u) * v w =
        (μ / kirchhoffLamP p α) * v u := by
      have ho := hopt.2 u hu
      have hhu := hposB1 u hu
      have hhr := hposB _ (mem_liftFiber_iff.mp (hopt.1 u hu)).1
      unfold bellmanStatQuotient statStepRatio doobStatMarkovOp at ho
      rw [show B + 1 - 1 = B by omega, (mem_liftFiber_iff.mp (hopt.1 u hu)).2] at ho
      have hkl : klCycleSum p c (B + 1) α
            (fun w => v w / statSyracuseDensity p c α (B - 1) w * statSyracuseDensity p c α (B - 1) w) (σ u) =
          klCycleSum p c (B + 1) α v (σ u) :=
        klCycleSum_congr_on (fun w hw => div_mul_cancel₀ _ (hposB1 w (by simpa using hw)).ne') (σ u)
      rw [hkl, klCycleSum_eq_sum_klMatrixCoeff, show B + 1 - 1 = B by omega] at ho
      have hmul : (μ / kirchhoffLamP p α) * v u =
          (∑ w ∈ S, klMatrixCoeff p c (B + 1) α (σ u) w * v w) / kirchhoffLamP p α := by
        have := congrArg (· * statSyracuseDensity p c α (B - 1) u) ho
        field_simp [hhu.ne', hhr.ne', hlam_pos.ne'] at this ⊢; linarith
      rw [hmul, Finset.sum_div]; refine Finset.sum_congr rfl fun w _ => ?_
      unfold doobTimeReversedKernel; field_simp [hp_pos.ne', hlam_pos.ne']
    have hsum : ∑ w ∈ S, doobTwistedMeasure p B ν v w * doobTwistedRevKernel p B c α μ σ ν w u =
        (ν u / ((μ / kirchhoffLamP p α) * Z)) *
          ∑ w ∈ S, (p : ℝ) * doobTimeReversedKernel p c α B w (σ u) * v w := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w hw => ?_
      unfold doobTwistedMeasure doobTwistedRevKernel
      split_ifs with hz
      · by_cases hνu : ν u = 0
        · simp [hz, hνu]
        · have hνu_pos : 0 < ν u := lt_of_le_of_ne (hbi.1 u hu) (Ne.symm hνu)
          have heig := hbi.2.2 w hw; rw [hz, mul_zero] at heig
          have ht := (Finset.sum_eq_zero_iff_of_nonneg fun x hx =>
            mul_nonneg (mul_nonneg hp_pos.le (doobTimeReversedKernel_nonneg hp hα)) (hbi.1 x hx)).mp
            heig u hu
          have hq0 : doobTimeReversedKernel p c α B w (σ u) = 0 :=
            (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right hνu_pos.ne')).resolve_left hp_pos.ne'
          simp [hz, hq0]
      · change ν w * v w / Z * ((p : ℝ) * doobTimeReversedKernel p c α B w (σ u) * ν u /
            ((μ / kirchhoffLamP p α) * ν w)) = _
        field_simp [hZ_pos.ne', hρ_pos.ne', he.1.ne', hlam_pos.ne', hz]
    rw [hsum, hv_eig]; unfold doobTwistedMeasure
    change ν u / ((μ / kirchhoffLamP p α) * Z) * ((μ / kirchhoffLamP p α) * v u) = ν u * v u / Z
    field_simp [hZ_pos.ne', hρ_pos.ne', he.1.ne', hlam_pos.ne']

/-- **Theorem 3c (`bellman_doob_twisted_zero_gap_kl_identity`):**
Exact zero-Jensen-gap Donsker-Varadhan equality
`chainStepKL tmu tQ Q_σ = log(p / ρ)` (even if `ν` vanishes on some cosets). -/
theorem bellman_doob_twisted_zero_gap_kl_identity {p B : ℕ} {c : ℤ} {α μ : ℝ}
    {σ : ℕ → ℕ} {v ν : ℕ → ℝ}
    (hp : p.Prime) (_hp_odd : p % 2 = 1) (_hc : ¬ ((p : ℤ) ∣ c))
    (_hB : 1 ≤ B) (hα : 0 < α)
    (he : IsExactBellmanEigenpair p c B α μ v)
    (_hposB : ∀ r ∈ coprimeModP p (B + 1), 0 < statSyracuseDensity p c α B r)
    (_hopt : IsOptimalBellmanPolicy p B c α μ v σ)
    (hbi : IsPolicyBiEigenpair p B c α μ σ ν)
    (hstat_t : IsRevChainStationary (coprimeModP p B)
      (doobTwistedMeasure p B ν v) (doobTwistedRevKernel p B c α μ σ ν)) :
    chainStepKL (coprimeModP p B) (doobTwistedMeasure p B ν v)
        (doobTwistedRevKernel p B c α μ σ ν)
        (fun w u => doobTimeReversedKernel p c α B w (σ u)) =
      Real.log ((p : ℝ) / (μ / kirchhoffLamP p α)) := by
  set S := coprimeModP p B
  set tmu := doobTwistedMeasure p B ν v
  set tQ := doobTwistedRevKernel p B c α μ σ ν
  set ρ := μ / kirchhoffLamP p α
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hρ_pos : 0 < ρ := div_pos he.1 (kirchhoffLamP_pos hp hα)
  have hterm : ∀ w ∈ S, ∀ u ∈ S,
      (tmu w * tQ w u) * Real.log (tQ w u / doobTimeReversedKernel p c α B w (σ u)) =
        (tmu w * tQ w u) * (Real.log ((p : ℝ) / ρ) + (Real.log (ν u) - Real.log (ν w))) := by
    intro w hw u hu
    by_cases h0 : tmu w * tQ w u = 0
    · rw [h0, zero_mul, zero_mul]
    · have htmu_pos : 0 < tmu w := lt_of_le_of_ne (hstat_t.1.1 w hw) (Ne.symm (left_ne_zero_of_mul h0))
      have htQ_pos : 0 < tQ w u := lt_of_le_of_ne (hstat_t.2.1.1 w hw u hu) (Ne.symm (right_ne_zero_of_mul h0))
      have hνw_ne : ν w ≠ 0 := by
        intro hz; have : tQ w u = 0 := by unfold tQ doobTwistedRevKernel; exact ite_eq_left hz
        exact htQ_pos.ne' this
      have hνw : 0 < ν w := lt_of_le_of_ne (hbi.1 w hw) (Ne.symm hνw_ne)
      have hQu_pos : 0 < doobTimeReversedKernel p c α B w (σ u) := by
        by_contra hle; push Not at hle
        have hqz := le_antisymm hle (doobTimeReversedKernel_nonneg hp hα)
        have : tQ w u = 0 := by
          unfold tQ doobTwistedRevKernel; rw [ite_eq_right hνw_ne, hqz]; simp
        exact htQ_pos.ne' this
      have hνu_pos : 0 < ν u := by
        by_contra hle; push Not at hle
        have hnz := le_antisymm hle (hbi.1 u hu)
        have : tQ w u = 0 := by
          unfold tQ doobTwistedRevKernel; rw [ite_eq_right hνw_ne, hnz]; simp
        exact htQ_pos.ne' this
      have hfrac : tQ w u / doobTimeReversedKernel p c α B w (σ u) =
          ((p : ℝ) / ρ) * (ν u / ν w) := by
        unfold tQ doobTwistedRevKernel; rw [ite_eq_right hνw_ne]
        change (p : ℝ) * doobTimeReversedKernel p c α B w (σ u) * ν u / (ρ * ν w) /
            doobTimeReversedKernel p c α B w (σ u) = ((p : ℝ) / ρ) * (ν u / ν w)
        field_simp [hQu_pos.ne', hρ_pos.ne', hνw.ne', hp_pos.ne']
      congr 1; rw [hfrac, Real.log_mul (div_pos hp_pos hρ_pos).ne' (div_pos hνu_pos hνw).ne',
                   Real.log_div hνu_pos.ne' hνw.ne']
  have htel : ∑ w ∈ S, ∑ u ∈ S, (tmu w * tQ w u) * (Real.log (ν u) - Real.log (ν w)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ w ∈ S, ∑ u ∈ S, (tmu w * tQ w u) * Real.log (ν u) =
        ∑ u ∈ S, tmu u * Real.log (ν u) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u hu => by
        rw [← Finset.sum_mul, hstat_t.2.2 u hu]
    have h2 : ∑ w ∈ S, ∑ u ∈ S, (tmu w * tQ w u) * Real.log (ν w) =
        ∑ w ∈ S, tmu w * Real.log (ν w) :=
      Finset.sum_congr rfl fun w hw => by
        by_cases h0 : tmu w = 0
        · simp [h0]
        · rw [← Finset.sum_mul, ← Finset.mul_sum,
              hstat_t.2.1.2 w hw (lt_of_le_of_ne (hstat_t.1.1 w hw) (Ne.symm h0)), mul_one]
    rw [h1, h2, sub_self]
  unfold chainStepKL
  rw [Finset.sum_congr rfl fun w hw => Finset.sum_congr rfl fun u hu => hterm w hw u hu]
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [htel, add_zero]
  calc ∑ w ∈ S, ∑ u ∈ S, (tmu w * tQ w u) * Real.log ((p : ℝ) / ρ)
      = ∑ w ∈ S, tmu w * Real.log ((p : ℝ) / ρ) := Finset.sum_congr rfl fun w hw => by
          by_cases h0 : tmu w = 0
          · simp [h0]
          · rw [← Finset.sum_mul, ← Finset.mul_sum,
                hstat_t.2.1.2 w hw (lt_of_le_of_ne (hstat_t.1.1 w hw) (Ne.symm h0)), mul_one]
    _ = Real.log ((p : ℝ) / ρ) := by rw [← Finset.sum_mul, hstat_t.1.2, one_mul]

/-! ## 4. Theorem 4: Exact Two-Way KL Splits & `B`-Step Data-Processing Ceiling -/

/-- **Theorem 4a (`policy_kl_section_mass_pythagorean_split`):**
Exact non-negative Pythagorean split
`chainStepKL η R Q_σ = chainStepKL η R Q_hat_σ + ∑_w η w * log(1 / Z_σ w)`. -/
theorem policy_kl_section_mass_pythagorean_split {p B : ℕ} {c : ℤ} {α : ℝ}
    {σ : ℕ → ℕ} {η : ℕ → ℝ} {R : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hα : 0 < α)
    (hstat : IsRevChainStationary (coprimeModP p B) η R)
    (hsupp : ∀ w ∈ coprimeModP p B, ∀ u ∈ coprimeModP p B,
      0 < η w * R w u → 0 < doobTimeReversedKernel p c α B w (σ u)) :
    chainStepKL (coprimeModP p B) η R (fun w u => doobTimeReversedKernel p c α B w (σ u)) =
      chainStepKL (coprimeModP p B) η R (normalizedSectionKernel p B c α σ) +
      ∑ w ∈ coprimeModP p B, η w * Real.log (1 / policySectionMass p c α B σ w) ∧
    0 ≤ chainStepKL (coprimeModP p B) η R (normalizedSectionKernel p B c α σ) := by
  set S := coprimeModP p B
  have hZ_nn : ∀ w, 0 ≤ policySectionMass p c α B σ w :=
    fun _ => Finset.sum_nonneg fun _ _ => doobTimeReversedKernel_nonneg hp hα
  have hQhat_nn : ∀ w ∈ S, ∀ u ∈ S, 0 ≤ normalizedSectionKernel p B c α σ w u := by
    intro w _ u _; unfold normalizedSectionKernel; split_ifs
    · exact le_rfl
    · exact div_nonneg (doobTimeReversedKernel_nonneg hp hα) (hZ_nn w)
  have hQhat_le : ∀ w ∈ S, ∑ u ∈ S, normalizedSectionKernel p B c α σ w u ≤ 1 := by
    intro w _; unfold normalizedSectionKernel; split_ifs with hz
    · simp
    · rw [← Finset.sum_div]; exact (div_self hz).le
  have hZ_pos_of : ∀ w ∈ S, ∀ u ∈ S, 0 < η w * R w u → 0 < policySectionMass p c α B σ w :=
    fun w _ u hu hp_t => lt_of_lt_of_le (hsupp w ‹_› u hu hp_t)
      (Finset.single_le_sum (fun _ _ => doobTimeReversedKernel_nonneg hp hα) hu)
  constructor
  · have hsum_Z : ∑ w ∈ S, η w * Real.log (1 / policySectionMass p c α B σ w) =
        ∑ w ∈ S, ∑ u ∈ S, (η w * R w u) * Real.log (1 / policySectionMass p c α B σ w) :=
      Finset.sum_congr rfl fun w hw => by
        by_cases h0 : η w = 0
        · simp [h0]
        · rw [← Finset.sum_mul, ← Finset.mul_sum,
              hstat.2.1.2 w hw (lt_of_le_of_ne (hstat.1.1 w hw) (Ne.symm h0)), mul_one]
    rw [hsum_Z]; unfold chainStepKL
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    by_cases h0 : η w * R w u = 0
    · simp [h0]
    · have hp_t : 0 < η w * R w u :=
        lt_of_le_of_ne (mul_nonneg (hstat.1.1 w hw) (hstat.2.1.1 w hw u hu)) (Ne.symm h0)
      have hR_pos : 0 < R w u := pos_of_mul_pos_right hp_t (hstat.1.1 w hw)
      have hQ_pos := hsupp w hw u hu hp_t
      have hZ_pos := hZ_pos_of w hw u hu hp_t
      rw [← mul_add]; congr 1
      unfold normalizedSectionKernel; rw [ite_eq_right hZ_pos.ne']
      rw [← Real.log_mul (div_pos hR_pos (div_pos hQ_pos hZ_pos)).ne' (div_pos one_pos hZ_pos).ne']
      congr 1; field_simp [hQ_pos.ne', hZ_pos.ne']
  · exact chainStepKL_nonneg_of_subprob S η R _ hstat hQhat_nn hQhat_le fun w hw u hu hp_t => by
      have hZ_pos := hZ_pos_of w hw u hu hp_t
      unfold normalizedSectionKernel; rw [ite_eq_right hZ_pos.ne']
      exact div_pos (hsupp w hw u hu hp_t) hZ_pos

/-- **Theorem 3d (`normalized_section_chain_log_rho_ge_mean_log_pZ`):**
For any stationary chain `(η, Q_hat_σ)` supported on `Q_σ`, `E_η[log(p Z_σ)] ≤ log ρ`. -/
theorem normalized_section_chain_log_rho_ge_mean_log_pZ {p B : ℕ} {c : ℤ} {α ρ : ℝ}
    {σ : ℕ → ℕ} {ν η : ℕ → ℝ}
    (hp : p.Prime) (hα : 0 < α) (hρ : 0 < ρ)
    (hν_pos : ∀ w ∈ coprimeModP p B, 0 < ν w)
    (hsup : ∀ w ∈ coprimeModP p B,
      ∑ u ∈ coprimeModP p B, (p : ℝ) * doobTimeReversedKernel p c α B w (σ u) * ν u ≤ ρ * ν w)
    (hstat : IsRevChainStationary (coprimeModP p B) η (normalizedSectionKernel p B c α σ)) :
    ∑ w ∈ coprimeModP p B, η w * Real.log ((p : ℝ) * policySectionMass p c α B σ w) ≤
      Real.log ρ := by
  set S := coprimeModP p B
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hsupp : ∀ w ∈ S, ∀ u ∈ S,
      0 < η w * normalizedSectionKernel p B c α σ w u →
      0 < doobTimeReversedKernel p c α B w (σ u) := by
    intro w hw u _ hpos
    have hq_pos : 0 < normalizedSectionKernel p B c α σ w u :=
      pos_of_mul_pos_right hpos (hstat.1.1 w hw)
    unfold normalizedSectionKernel at hq_pos; split_ifs at hq_pos with hz
    · exact absurd hq_pos (lt_irrefl 0)
    · have hZ_pos : 0 < policySectionMass p c α B σ w :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => doobTimeReversedKernel_nonneg hp hα) (Ne.symm hz)
      exact (div_pos_iff_of_pos_right hZ_pos).mp hq_pos
  have hdv := donsker_varadhan_policy_kl_ge_log_p_div_rho hp hα hρ hν_pos hsup hstat hsupp
  have hsp := (policy_kl_section_mass_pythagorean_split hp hα hstat hsupp).1
  have hself : chainStepKL S η (normalizedSectionKernel p B c α σ)
      (normalizedSectionKernel p B c α σ) = 0 := by
    unfold chainStepKL; refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun u _ => ?_
    by_cases h0 : normalizedSectionKernel p B c α σ w u = 0
    · simp [h0]
    · rw [div_self h0, Real.log_one, mul_zero]
  rw [hself, zero_add] at hsp
  have hlog_eq : ∑ w ∈ S, η w * Real.log ((p : ℝ) * policySectionMass p c α B σ w) =
      Real.log (p : ℝ) - ∑ w ∈ S, η w * Real.log (1 / policySectionMass p c α B σ w) := by
    have h1 : Real.log (p : ℝ) = ∑ w ∈ S, η w * Real.log (p : ℝ) := by
      rw [← Finset.sum_mul, hstat.1.2, one_mul]
    rw [h1, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun w hw => ?_
    by_cases h0 : η w = 0
    · simp [h0]
    · have hw_pos : 0 < η w := lt_of_le_of_ne (hstat.1.1 w hw) (Ne.symm h0)
      have hZ_pos : 0 < policySectionMass p c α B σ w := by
        by_contra hle; push Not at hle
        have hz := le_antisymm hle (Finset.sum_nonneg fun _ _ => doobTimeReversedKernel_nonneg hp hα)
        have hsum0 : ∑ u ∈ S, normalizedSectionKernel p B c α σ w u = 0 :=
          Finset.sum_eq_zero fun _ _ => by unfold normalizedSectionKernel; exact ite_eq_left hz
        have := hstat.2.1.2 w hw hw_pos; linarith
      rw [← mul_sub, Real.log_mul hp_pos.ne' hZ_pos.ne', one_div, Real.log_inv]; ring
  rw [Real.log_div hp_pos.ne' hρ.ne'] at hdv
  linarith

/-- **Theorem 4b (`policy_kl_rev_proj_and_fiber_share_split`):**
Exact non-negative lift-share decomposition
`chainStepKL η R Q_σ = chainStepKL η R M_B^{rev} + E_{η ⊗ R}[log(1 / θ_σ)]`. -/
theorem policy_kl_rev_proj_and_fiber_share_split {p B : ℕ} {c : ℤ} {α : ℝ}
    {σ : ℕ → ℕ} {η : ℕ → ℝ} {R : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hpol : IsLiftPolicy p B σ)
    (hstat : IsRevChainStationary (coprimeModP p B) η R)
    (hsupp : ∀ w ∈ coprimeModP p B, ∀ u ∈ coprimeModP p B,
      0 < η w * R w u → 0 < doobTimeReversedKernel p c α B w (σ u)) :
    chainStepKL (coprimeModP p B) η R (fun w u => doobTimeReversedKernel p c α B w (σ u)) =
      chainStepKL (coprimeModP p B) η R (doobRevProjKernel p c α B) +
      ∑ w ∈ coprimeModP p B, ∑ u ∈ coprimeModP p B,
        (η w * R w u) * Real.log (1 / policyFiberShare p c α B σ w u) ∧
    0 ≤ chainStepKL (coprimeModP p B) η R (doobRevProjKernel p c α B) ∧
    0 ≤ ∑ w ∈ coprimeModP p B, ∑ u ∈ coprimeModP p B,
        (η w * R w u) * Real.log (1 / policyFiberShare p c α B σ w u) := by
  set S := coprimeModP p B
  have hM_pos_of : ∀ w ∈ S, ∀ u ∈ S, 0 < η w * R w u → 0 < doobRevProjKernel p c α B w u :=
    fun w hw u hu hp_t => lt_of_lt_of_le (hsupp w hw u hu hp_t)
      (Finset.single_le_sum (fun _ _ => doobTimeReversedKernel_nonneg hp hα) (hpol u hu))
  refine ⟨?_, ?_, ?_⟩
  · unfold chainStepKL; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w hw => ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    by_cases h0 : η w * R w u = 0
    · simp [h0]
    · have hp_t : 0 < η w * R w u :=
        lt_of_le_of_ne (mul_nonneg (hstat.1.1 w hw) (hstat.2.1.1 w hw u hu)) (Ne.symm h0)
      have hR_pos : 0 < R w u := pos_of_mul_pos_right hp_t (hstat.1.1 w hw)
      have hQ_pos := hsupp w hw u hu hp_t
      have hM_pos := hM_pos_of w hw u hu hp_t
      rw [← mul_add]; congr 1
      unfold policyFiberShare; rw [ite_eq_right hM_pos.ne']
      rw [← Real.log_mul (div_pos hR_pos hM_pos).ne' (div_pos one_pos (div_pos hQ_pos hM_pos)).ne']
      congr 1; field_simp [hQ_pos.ne', hM_pos.ne']
  · exact chainStepKL_nonneg_of_subprob S η R (doobRevProjKernel p c α B) hstat
      (fun _ _ _ _ => doobRevProjKernel_nonneg hp hα)
      (fun w hw => (doobRevProjKernel_row_sum_one hp hp_odd hc hB hα hw).le) hM_pos_of
  · refine Finset.sum_nonneg fun w hw => Finset.sum_nonneg fun u hu => ?_
    by_cases h0 : η w * R w u = 0
    · simp [h0]
    · have hp_t : 0 < η w * R w u :=
        lt_of_le_of_ne (mul_nonneg (hstat.1.1 w hw) (hstat.2.1.1 w hw u hu)) (Ne.symm h0)
      have hQ_pos := hsupp w hw u hu hp_t
      have hM_pos := hM_pos_of w hw u hu hp_t
      have hth_bd := policyFiberShare_nonneg_and_le_one (c := c) (α := α) (w := w) hp hα hpol hu
      have hth_pos : 0 < policyFiberShare p c α B σ w u := by
        unfold policyFiberShare; rw [ite_eq_right hM_pos.ne']; exact div_pos hQ_pos hM_pos
      exact mul_nonneg hp_t.le (Real.log_nonneg ((one_le_div hth_pos).mpr hth_bd.2))

/-- **Theorem 4c (`stateDistKL_pushforward_le`):**
One-step log-sum pushforward inequality `KL(a R || b M) ≤ KL(a || b) + chainStepKL a R M`. -/
theorem stateDistKL_pushforward_le (S : Finset ℕ) (a b : ℕ → ℝ) (R M : ℕ → ℕ → ℝ)
    (ha : ∀ w ∈ S, 0 ≤ a w) (hb : ∀ w ∈ S, 0 ≤ b w)
    (hR : ∀ w ∈ S, ∀ u ∈ S, 0 ≤ R w u) (hM : ∀ w ∈ S, ∀ u ∈ S, 0 ≤ M w u)
    (hR_sum : ∀ w ∈ S, 0 < a w → ∑ u ∈ S, R w u = 1)
    (hsupp : ∀ w ∈ S, ∀ u ∈ S, 0 < a w * R w u → 0 < b w * M w u) :
    stateDistKL S (pushDist S a R) (pushDist S b M) ≤
      stateDistKL S a b + chainStepKL S a R M := by
  have hlog_sum : ∀ u ∈ S,
      pushDist S a R u * Real.log (pushDist S a R u / pushDist S b M u) ≤
        ∑ w ∈ S, (a w * R w u) * Real.log ((a w * R w u) / (b w * M w u)) := fun u hu =>
    log_sum_ineq_on S (fun w => a w * R w u) (fun w => b w * M w u)
      (fun w hw => mul_nonneg (ha w hw) (hR w hw u hu))
      (fun w hw => mul_nonneg (hb w hw) (hM w hw u hu))
      (fun w hw hp => hsupp w hw u hu hp)
  have hrhs_eq : ∑ u ∈ S, ∑ w ∈ S, (a w * R w u) * Real.log ((a w * R w u) / (b w * M w u)) =
      stateDistKL S a b + chainStepKL S a R M := by
    rw [Finset.sum_comm]
    have hsplit : ∑ w ∈ S, ∑ u ∈ S, (a w * R w u) * Real.log ((a w * R w u) / (b w * M w u)) =
        ∑ w ∈ S, (a w * Real.log (a w / b w) +
          ∑ u ∈ S, (a w * R w u) * Real.log (R w u / M w u)) :=
      Finset.sum_congr rfl fun w hw => by
        by_cases h0 : a w = 0
        · simp [h0]
        · have haw : 0 < a w := lt_of_le_of_ne (ha w hw) (Ne.symm h0)
          have hterm : ∀ u ∈ S,
              (a w * R w u) * Real.log ((a w * R w u) / (b w * M w u)) =
                (a w * R w u) * Real.log (a w / b w) +
                (a w * R w u) * Real.log (R w u / M w u) := fun u hu => by
            by_cases hr0 : R w u = 0
            · simp [hr0]
            · have hRu : 0 < R w u := lt_of_le_of_ne (hR w hw u hu) (Ne.symm hr0)
              have hq := hsupp w hw u hu (mul_pos haw hRu)
              have hbw : 0 < b w := pos_of_mul_pos_left hq (hM w hw u hu)
              have hMu : 0 < M w u := pos_of_mul_pos_right hq (hb w hw)
              rw [← mul_add]; congr 1
              rw [show (a w * R w u) / (b w * M w u) = (a w / b w) * (R w u / M w u) by
                    field_simp [hbw.ne', hMu.ne'],
                  Real.log_mul (div_pos haw hbw).ne' (div_pos hRu hMu).ne']
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
          congr 1; rw [← Finset.sum_mul, ← Finset.mul_sum, hR_sum w hw haw, mul_one]
    rw [hsplit, Finset.sum_add_distrib]; rfl
  exact (Finset.sum_le_sum hlog_sum).trans_eq hrhs_eq

/-- **Theorem 4d (`kl_stationary_le_B_mul_step_kl_Mrev`):**
`B`-step data-processing ceiling `KL(η || π_{B-1}) ≤ B * chainStepKL η R M_B^{rev}`
for every stationary chain `(η, R)` supported on `M_B^{rev}` (handles dead cosets!). -/
theorem kl_stationary_le_B_mul_step_kl_Mrev {p B : ℕ} {c : ℤ} {α : ℝ}
    {η : ℕ → ℝ} {R : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α)
    (hstat : IsRevChainStationary (coprimeModP p B) η R)
    (hsupp : ∀ w ∈ coprimeModP p B, ∀ u ∈ coprimeModP p B,
      0 < η w * R w u → 0 < doobRevProjKernel p c α B w u) :
    stateDistKL (coprimeModP p B) η
        (fun u => statSyracuseDensity p c α (B - 1) u / ((coprimeModP p B).card : ℝ)) ≤
      (B : ℝ) * chainStepKL (coprimeModP p B) η R (doobRevProjKernel p c α B) := by
  set S := coprimeModP p B
  set M := doobRevProjKernel p c α B
  have hM_nn : ∀ w ∈ S, ∀ u ∈ S, 0 ≤ M w u := fun _ _ _ _ => doobRevProjKernel_nonneg hp hα
  have hMeq : ∀ K w u, matIterOn S M K w u = doobRevProjMatrixIter p c α B K w u := by
    intro K; induction K with
    | zero => intro _ _; rfl
    | succ K ih =>
        intro w u; unfold matIterOn doobRevProjMatrixIter
        exact Finset.sum_congr rfl fun x _ => by rw [ih]
  have hind : ∀ K : ℕ,
      ∑ w ∈ S, η w * stateDistKL S (fun u => matIterOn S R K w u) (fun u => matIterOn S M K w u) ≤
        (K : ℝ) * chainStepKL S η R M := by
    intro K; induction K with
    | zero =>
        simp only [Nat.cast_zero, zero_mul]
        refine le_of_eq (Finset.sum_eq_zero fun w _ => ?_)
        have hz : stateDistKL S (fun u => matIterOn S R 0 w u) (fun u => matIterOn S M 0 w u) = 0 := by
          unfold stateDistKL matIterOn; refine Finset.sum_eq_zero fun u _ => ?_
          dsimp only; by_cases h : w = u <;> simp [h]
        rw [hz, mul_zero]
    | succ K ih =>
        have hstep : ∑ w ∈ S, η w *
              stateDistKL S (fun u => matIterOn S R (K + 1) w u) (fun u => matIterOn S M (K + 1) w u) ≤
            (∑ w ∈ S, η w * stateDistKL S (fun u => matIterOn S R K w u) (fun u => matIterOn S M K w u)) +
            ∑ w ∈ S, η w * chainStepKL S (fun x => matIterOn S R K w x) R M := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun w hw => ?_
          by_cases h0 : η w = 0
          · simp [h0]
          · have hw_pos : 0 < η w := lt_of_le_of_ne (hstat.1.1 w hw) (Ne.symm h0)
            rw [← mul_add]
            refine mul_le_mul_of_nonneg_left ?_ hw_pos.le
            exact stateDistKL_pushforward_le S (fun x => matIterOn S R K w x)
              (fun x => matIterOn S M K w x) R M
              (fun x hx => matIterOn_nonneg S R hstat.2.1.1 K w hw x hx)
              (fun x hx => matIterOn_nonneg S M hM_nn K w hw x hx)
              hstat.2.1.1 hM_nn
              (fun x hx hRK_pos => by
                have hx_pos : 0 < η x := by
                  rw [← matIterOn_stat_eta S η R hstat K x hx]
                  exact lt_of_lt_of_le (mul_pos hw_pos hRK_pos)
                    (Finset.single_le_sum (fun z hz =>
                      mul_nonneg (hstat.1.1 z hz) (matIterOn_nonneg S R hstat.2.1.1 K z hz x hx)) hw)
                exact hstat.2.1.2 x hx hx_pos)
              (fun x hx u hu hp_t => by
                have hRK_pos : 0 < matIterOn S R K w x := pos_of_mul_pos_left hp_t (hstat.2.1.1 x hx u hu)
                have hRx_pos : 0 < R x u := pos_of_mul_pos_right hp_t (matIterOn_nonneg S R hstat.2.1.1 K w hw x hx)
                have hx_pos : 0 < η x := by
                  rw [← matIterOn_stat_eta S η R hstat K x hx]
                  exact lt_of_lt_of_le (mul_pos hw_pos hRK_pos)
                    (Finset.single_le_sum (fun z hz =>
                      mul_nonneg (hstat.1.1 z hz) (matIterOn_nonneg S R hstat.2.1.1 K z hz x hx)) hw)
                exact mul_pos (matIterOn_supp S η R M hstat hM_nn hsupp K w hw hw_pos x hx hRK_pos)
                  (hsupp x hx u hu (mul_pos hx_pos hRx_pos)))
        have hch : ∑ w ∈ S, η w * chainStepKL S (fun x => matIterOn S R K w x) R M =
            chainStepKL S η R M := by
          unfold chainStepKL; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x hx => ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← matIterOn_stat_eta S η R hstat K x hx, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun w _ => by ring
        rw [hch] at hstep; push_cast; linarith
  have hB_nilp : ∀ w ∈ S, ∀ u ∈ S, matIterOn S M B w u =
      statSyracuseDensity p c α (B - 1) u / ((coprimeModP p B).card : ℝ) := fun w hw u hu => by
    rw [hMeq]; exact doobRevProjMatrixIter_rank_one_nilpotent hp hp_odd hc hB le_rfl hα hw hu
  have hconv := stateDistKL_avg_convex S η
    (fun u => statSyracuseDensity p c α (B - 1) u / ((coprimeModP p B).card : ℝ))
    (fun w u => matIterOn S R B w u) hstat.1
    (fun u hu => div_nonneg (statSyracuseDensity_nonneg_on hp hα
      (by rwa [show 1 + (B - 1) = B by omega])) (by positivity))
    (fun w hw u hu => matIterOn_nonneg S R hstat.2.1.1 B w hw u hu)
    (fun w hw hw_pos u hu hpos => by
      rw [← hB_nilp w hw u hu]
      exact matIterOn_supp S η R M hstat hM_nn hsupp B w hw hw_pos u hu hpos)
  have hB_eq : ∑ w ∈ S, η w * stateDistKL S (fun u => matIterOn S R B w u)
        (fun u => statSyracuseDensity p c α (B - 1) u / ((coprimeModP p B).card : ℝ)) =
      ∑ w ∈ S, η w * stateDistKL S (fun u => matIterOn S R B w u) (fun u => matIterOn S M B w u) :=
    Finset.sum_congr rfl fun w hw => congrArg (η w * ·) (Finset.sum_congr rfl fun u hu => by
      dsimp only; rw [hB_nilp w hw u hu])
  have hlhs_eq : stateDistKL S η
        (fun u => statSyracuseDensity p c α (B - 1) u / ((coprimeModP p B).card : ℝ)) =
      stateDistKL S (fun u => ∑ w ∈ S, η w * matIterOn S R B w u)
        (fun u => statSyracuseDensity p c α (B - 1) u / ((coprimeModP p B).card : ℝ)) :=
    Finset.sum_congr rfl fun u hu => by dsimp only; rw [matIterOn_stat_eta S η R hstat B u hu]
  linarith [hlhs_eq, hconv, hB_eq, hind B]

/-- **Theorem 4e (`bellman_doob_twisted_kl_data_processing_ceiling`):**
`(1 / B) KL(tmu || π_{B-1}) + E_{tmu ⊗ tQ}[-log θ_σ] ≤ log(p / ρ)`. -/
theorem bellman_doob_twisted_kl_data_processing_ceiling {p B : ℕ} {c : ℤ} {α μ : ℝ}
    {σ : ℕ → ℕ} {v ν : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α)
    (he : IsExactBellmanEigenpair p c B α μ v)
    (hposB : ∀ r ∈ coprimeModP p (B + 1), 0 < statSyracuseDensity p c α B r)
    (hopt : IsOptimalBellmanPolicy p B c α μ v σ)
    (hbi : IsPolicyBiEigenpair p B c α μ σ ν) :
    let S := coprimeModP p B
    let tmu := doobTwistedMeasure p B ν v
    let tQ := doobTwistedRevKernel p B c α μ σ ν
    (1 / (B : ℝ)) * stateDistKL S tmu
        (fun u => statSyracuseDensity p c α (B - 1) u / (S.card : ℝ)) +
      ∑ w ∈ S, ∑ u ∈ S, (tmu w * tQ w u) * Real.log (1 / policyFiberShare p c α B σ w u) ≤
      Real.log ((p : ℝ) / (μ / kirchhoffLamP p α)) := by
  have hstat_t := doobTwisted_chain_stationary hp hp_odd hc hB hα he hposB hopt hbi
  have hsupp_Q : ∀ w ∈ coprimeModP p B, ∀ u ∈ coprimeModP p B,
      0 < doobTwistedMeasure p B ν v w * doobTwistedRevKernel p B c α μ σ ν w u →
      0 < doobTimeReversedKernel p c α B w (σ u) := by
    intro w hw u hu hpos
    have htQ_pos : 0 < doobTwistedRevKernel p B c α μ σ ν w u :=
      pos_of_mul_pos_right hpos (hstat_t.1.1 w hw)
    by_contra hle; push Not at hle
    have hqz := le_antisymm hle (doobTimeReversedKernel_nonneg hp hα)
    unfold doobTwistedRevKernel at htQ_pos; split_ifs at htQ_pos <;> simp [hqz] at htQ_pos
  have hsupp_M : ∀ w ∈ coprimeModP p B, ∀ u ∈ coprimeModP p B,
      0 < doobTwistedMeasure p B ν v w * doobTwistedRevKernel p B c α μ σ ν w u →
      0 < doobRevProjKernel p c α B w u := fun w hw u hu hp_t =>
    lt_of_lt_of_le (hsupp_Q w hw u hu hp_t)
      (Finset.single_le_sum (fun _ _ => doobTimeReversedKernel_nonneg hp hα) (hopt.1 u hu))
  have hzero := bellman_doob_twisted_zero_gap_kl_identity hp hp_odd hc hB hα he hposB hopt hbi hstat_t
  have hsplit := (policy_kl_rev_proj_and_fiber_share_split hp hp_odd hc hB hα hopt.1 hstat_t hsupp_Q).1
  have hdp := kl_stationary_le_B_mul_step_kl_Mrev hp hp_odd hc hB hα hstat_t hsupp_M
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hdiv : (1 / (B : ℝ)) * stateDistKL (coprimeModP p B) (doobTwistedMeasure p B ν v)
        (fun u => statSyracuseDensity p c α (B - 1) u / ((coprimeModP p B).card : ℝ)) ≤
      chainStepKL (coprimeModP p B) (doobTwistedMeasure p B ν v)
        (doobTwistedRevKernel p B c α μ σ ν) (doobRevProjKernel p c α B) := by
    rw [one_div, inv_mul_le_iff₀ hB_pos]; exact hdp
  dsimp only; linarith

end

end CollatzAnalytic.KrasikovDoobDonskerVaradhanBase

-- APAF Bioinformatics | KrasikovDoobDonskerVaradhanBase.lean | Approved | 2026-12-25