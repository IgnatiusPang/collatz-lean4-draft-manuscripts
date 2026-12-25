/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovDoobTowerNilpotencyBase

/-!
# Doob Policy Log-Laplace Identity & Parameter-Free Time-Reversed Kernel KL Chain Rule

Theorems 4--5 for Wall 3 Milestone `#665` (`KrasikovDoobTowerNilpotencyAndPolicyKLCore`),
proving unconditionally across all odd primes `p ≥ 3`, `p ∤ c`, `α > 0`, `B ≥ 2` (zero `orderOf`
assumptions, zero `sorry`, zero `maxHeartbeats`, `collatz_conjecture_closed = false`):
1. **Theorem 4 (`bellman_policy_log_laplace_identity`,
   `bellman_log_rho_ge_policy_mean_log_step_ratio`):**
   Exact optimal-policy log-Laplace identity
   `log ρ = E_{μ_σ}[log γ_B(σ)] + E_{μ_σ}[log(P_σ q) - P_σ log q]` with non-negative
   Jensen cumulant gap.
2. **Theorem 5 (`doobTimeReversedKernel_detailed_balance`,
   `doobTimeReversedKernel_sum_one`, `bellman_policy_reversed_kl_chain_rule`,
   `bellman_policy_reversed_kl_ge_neg_log_section_mass`,
   `bellman_log_inv_rho_exact_reversed_kl_formula`):**
   Exact parameter-free time-reversed kernel `Q_B(w, r) = klMatrixCoeff / (p * λ_p(α))`,
   exact cancellation of `KL(μ_σ || π_{B-1})` yielding `policyReversedKL = log p - E_{μ_σ}[log γ]`,
   and section-mass lower bound.
-/

namespace CollatzAnalytic.KrasikovDoobPolicyReversedKLBase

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

/-! ## 1. Definitions: Doob Policy Kernel & Time-Reversed Kernel `Q_B` -/

/-- Matrix entry `P_B(r, w)` of `doobStatMarkovOp` (zero on dead cosets). -/
def doobMarkovEntry (p : ℕ) (c : ℤ) (α : ℝ) (B r w : ℕ) : ℝ :=
  if statSyracuseDensity p c α B r = 0 then 0
  else klMatrixCoeff p c (B + 1) α r w * statSyracuseDensity p c α (B - 1) w /
    (kirchhoffLamP p α * statSyracuseDensity p c α B r)

/-- Policy-induced Markov transition kernel `P_σ(u, w) = P_B(σ u, w)`. -/
def doobPolicyKernel (p : ℕ) (c : ℤ) (α : ℝ) (B : ℕ) (σ : ℕ → ℕ) (u w : ℕ) : ℝ :=
  doobMarkovEntry p c α B (σ u) w

/-- Lift-policy predicate: `σ u ∈ liftFiber p B u` for all `u ∈ (ℤ/p^Bℤ)ˣ`. -/
def IsLiftPolicy (p B : ℕ) (σ : ℕ → ℕ) : Prop :=
  ∀ u ∈ coprimeModP p B, σ u ∈ liftFiber p B u

/-- Optimal Bellman lift policy achieving equality at every `u ∈ (ℤ/p^Bℤ)ˣ`. -/
def IsOptimalBellmanPolicy (p B : ℕ) (c : ℤ) (α μ : ℝ) (v : ℕ → ℝ) (σ : ℕ → ℕ) : Prop :=
  IsLiftPolicy p B σ ∧
  ∀ u ∈ coprimeModP p B,
    (μ / kirchhoffLamP p α) * bellmanStatQuotient p c B α v u =
      statStepRatio p c α B 1 (σ u) *
        doobStatMarkovOp p c B α (bellmanStatQuotient p c B α v) (σ u)

/-- Stationary probability distribution `μ_σ` of `P_σ` on `(ℤ/p^Bℤ)ˣ`. -/
def IsPolicyStationaryProb (p B : ℕ) (c : ℤ) (α : ℝ) (σ : ℕ → ℕ) (μ_σ : ℕ → ℝ) : Prop :=
  (∀ u ∈ coprimeModP p B, 0 ≤ μ_σ u) ∧
  (∑ u ∈ coprimeModP p B, μ_σ u = 1) ∧
  (∀ w ∈ coprimeModP p B,
    ∑ u ∈ coprimeModP p B, μ_σ u * doobPolicyKernel p c α B σ u w = μ_σ w)

/-- Parameter-free time-reversed kernel `Q_B(w, r) = klMatrixCoeff(r, w) / (p * λ_p(α))`. -/
def doobTimeReversedKernel (p : ℕ) (c : ℤ) (α : ℝ) (B w r : ℕ) : ℝ :=
  klMatrixCoeff p c (B + 1) α r w / ((p : ℝ) * kirchhoffLamP p α)

/-- Marginal section mass `Z_σ(w) = ∑_{u ∈ C_B} Q_B(w, σ u) ≤ 1`. -/
def policySectionMass (p : ℕ) (c : ℤ) (α : ℝ) (B : ℕ) (σ : ℕ → ℕ) (w : ℕ) : ℝ :=
  ∑ u ∈ coprimeModP p B, doobTimeReversedKernel p c α B w (σ u)

/-- Time-reversed conditional relative entropy for a lift policy `σ` and stationary `μ_σ`. -/
def policyReversedKL (p : ℕ) (c : ℤ) (α : ℝ) (B : ℕ) (σ : ℕ → ℕ) (μ_σ : ℕ → ℝ) : ℝ :=
  ∑ u ∈ coprimeModP p B, ∑ w ∈ coprimeModP p B,
    (μ_σ u * doobPolicyKernel p c α B σ u w) *
      Real.log ((μ_σ u * doobPolicyKernel p c α B σ u w) /
        (μ_σ w * doobTimeReversedKernel p c α B w (σ u)))

/-- Jensen cumulant gap `E_{μ_σ}[log(P_σ q) - P_σ log q] ≥ 0`. -/
def policyJensenGap (p : ℕ) (c : ℤ) (α : ℝ) (B : ℕ) (σ : ℕ → ℕ) (μ_σ q : ℕ → ℝ) : ℝ :=
  ∑ u ∈ coprimeModP p B, μ_σ u *
    (Real.log (doobStatMarkovOp p c B α q (σ u)) -
      ∑ w ∈ coprimeModP p B, doobPolicyKernel p c α B σ u w * Real.log (q w))

lemma doobMarkovEntry_nonneg {p B r w : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hB : 1 ≤ B) (hα : 0 < α) (hw : w ∈ coprimeModP p B) :
    0 ≤ doobMarkovEntry p c α B r w := by
  unfold doobMarkovEntry; split_ifs with hz
  · exact le_rfl
  · have hr_nn : 0 ≤ statSyracuseDensity p c α B r := by
      have hs := statSyracuseDensity_succ (p := p) (c := c) (α := α) (M := B - 1) (r := r)
      rw [show 1 + (B - 1) + 1 = B + 1 by omega, show B - 1 + 1 = B by omega] at hs
      rw [hs]; refine div_nonneg ?_ (kirchhoffLamP_pos hp hα).le
      have hkl := klCycleSum_mono (p := p) (c := c) (k := B + 1) (α := α) hp hα
        (f := fun _ => 0) (g := statSyracuseDensity p c α (B - 1))
        (fun z hz => statSyracuseDensity_nonneg_on hp hα (by rwa [show 1 + (B - 1) = B by omega])) r
      rw [show (fun _ : ℕ => (0 : ℝ)) = (fun z => (0 : ℝ) * (fun _ => (1 : ℝ)) z) by funext; simp,
          klCycleSum_const_mul, zero_mul] at hkl
      exact hkl
    exact div_nonneg
      (mul_nonneg (klMatrixCoeff_nonneg hp hα r w)
        (statSyracuseDensity_nonneg_on hp hα (by rwa [show 1 + (B - 1) = B by omega])))
      (mul_nonneg (kirchhoffLamP_pos hp hα).le hr_nn)

lemma doobStatMarkovOp_eq_sum_doobMarkovEntry {p B r : ℕ} {c : ℤ} {α : ℝ}
    (hB : 1 ≤ B) (f : ℕ → ℝ) (hr : statSyracuseDensity p c α B r ≠ 0) :
    doobStatMarkovOp p c B α f r =
      ∑ w ∈ coprimeModP p B, doobMarkovEntry p c α B r w * f w := by
  unfold doobStatMarkovOp doobMarkovEntry
  rw [klCycleSum_eq_sum_klMatrixCoeff, show B + 1 - 1 = B by omega, Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ite_eq_right hr]; ring

lemma doobMarkovEntry_row_sum_one {p B r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hB : 1 ≤ B) (hα : 0 < α) (hr : 0 < statSyracuseDensity p c α B r) :
    ∑ w ∈ coprimeModP p B, doobMarkovEntry p c α B r w = 1 := by
  have hlam_pos := kirchhoffLamP_pos hp hα
  have h1 : ∑ w ∈ coprimeModP p B, doobMarkovEntry p c α B r w =
      doobStatMarkovOp p c B α (fun _ => 1) r := by
    simpa [mul_one] using (doobStatMarkovOp_eq_sum_doobMarkovEntry hB (fun _ => 1) hr.ne').symm
  rw [h1]; unfold doobStatMarkovOp; simp only [one_mul]
  have hs := statSyracuseDensity_succ (p := p) (c := c) (α := α) (M := B - 1) (r := r)
  rw [show 1 + (B - 1) + 1 = B + 1 by omega, show B - 1 + 1 = B by omega] at hs
  rw [← div_div, ← hs, div_self hr.ne']

lemma statSyracuseDensity_prev_pos_of_succ_pos {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α)
    (hposB : ∀ r ∈ coprimeModP p (B + 1), 0 < statSyracuseDensity p c α B r)
    {u : ℕ} (hu : u ∈ coprimeModP p B) :
    0 < statSyracuseDensity p c α (B - 1) u := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hm := statSyracuseDensity_martingale (M := B - 1) hp hp_odd hc hα
    (by simpa [show 1 + (B - 1) = B by omega] using hu)
  rw [show 1 + (B - 1) = B by omega, show B - 1 + 1 = B by omega] at hm
  rw [← hm]; exact mul_pos (div_pos one_pos hp_pos)
    (Finset.sum_pos (fun r hr => hposB r (mem_liftFiber_iff.mp hr).1) (liftFiber_nonempty hp hB hu))

/-! ## 2. Theorem 5a–b: Detailed Balance & Column Sum of `Q_B` -/

/-- **Theorem 5a (`doobTimeReversedKernel_detailed_balance`):**
Exact detailed balance `π_B(r) P_B(r, w) = π_{B-1}(w) Q_B(w, r)` with `Q_B` independent of `h`. -/
theorem doobTimeReversedKernel_detailed_balance {p B r w : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hB : 1 ≤ B) (hα : 0 < α) (hr : 0 < statSyracuseDensity p c α B r) :
    (statSyracuseDensity p c α B r / ((coprimeModP p (B + 1)).card : ℝ)) *
        doobMarkovEntry p c α B r w =
      (statSyracuseDensity p c α (B - 1) w / ((coprimeModP p B).card : ℝ)) *
        doobTimeReversedKernel p c α B w r := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hcpos : (0 : ℝ) < ((coprimeModP p B).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp hB).card_pos
  have hlam_pos := kirchhoffLamP_pos hp hα
  unfold doobMarkovEntry doobTimeReversedKernel
  rw [if_neg hr.ne', coprimeModP_card_succ_eq hp hB]
  field_simp [hp_pos.ne', hcpos.ne', hlam_pos.ne', hr.ne']

/-- **Theorem 5b (`doobTimeReversedKernel_sum_one`):**
Exact probability-column normalisation `∑_{r ∈ C_{B+1}} Q_B(w, r) = 1`. -/
theorem doobTimeReversedKernel_sum_one {p B w : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hw : w ∈ coprimeModP p B) :
    ∑ r ∈ coprimeModP p (B + 1), doobTimeReversedKernel p c α B w r = 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlam_pos := kirchhoffLamP_pos hp hα
  unfold doobTimeReversedKernel
  rw [← Finset.sum_div, klMatrixCoeff_col_sum hp hp_odd hc hB hα hw]
  exact div_self (mul_pos hp_pos hlam_pos).ne'

/-! ## 3. Theorem 4: Exact Optimal-Policy Log-Laplace Identity -/

/-- **Theorem 4a (`bellman_policy_log_laplace_identity`):**
For every exact level-`B` Bellman eigenpair, optimal policy `σ`, and stationary `μ_σ`,
`log ρ = E_{μ_σ}[log γ_B(σ)] + policyJensenGap`. -/
theorem bellman_policy_log_laplace_identity {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (he : IsExactBellmanEigenpair p c B α μ v)
    (hposB : ∀ r ∈ coprimeModP p (B + 1), 0 < statSyracuseDensity p c α B r)
    {σ_pol : ℕ → ℕ} {μ_pol : ℕ → ℝ}
    (hopt : IsOptimalBellmanPolicy p B c α μ v σ_pol)
    (hstat : IsPolicyStationaryProb p B c α σ_pol μ_pol) :
    let q := bellmanStatQuotient p c B α v
    let ρ := μ / kirchhoffLamP p α
    Real.log ρ =
      (∑ u ∈ coprimeModP p B, μ_pol u * Real.log (statStepRatio p c α B 1 (σ_pol u))) +
      policyJensenGap p c α B σ_pol μ_pol q := by
  have hB1 : 1 ≤ B := by omega
  have hρ_pos : 0 < μ / kirchhoffLamP p α := div_pos he.1 (kirchhoffLamP_pos hp hα)
  have hposB1 : ∀ u ∈ coprimeModP p B, 0 < statSyracuseDensity p c α (B - 1) u :=
    fun _ hu => statSyracuseDensity_prev_pos_of_succ_pos hp hp_odd hc hB1 hα hposB hu
  have hq_pos : ∀ u ∈ coprimeModP p B, 0 < bellmanStatQuotient p c B α v u :=
    fun u hu => div_pos (he.2.1 u hu) (hposB1 u hu)
  have hstep : ∀ u ∈ coprimeModP p B,
      Real.log (μ / kirchhoffLamP p α) + Real.log (bellmanStatQuotient p c B α v u) =
        Real.log (statStepRatio p c α B 1 (σ_pol u)) +
        Real.log (doobStatMarkovOp p c B α (bellmanStatQuotient p c B α v) (σ_pol u)) :=
    fun u hu => by
      have hsr_pos : 0 < statStepRatio p c α B 1 (σ_pol u) := by
        unfold statStepRatio; rw [show B + 1 - 1 = B by omega, (mem_liftFiber_iff.mp (hopt.1 u hu)).2]
        exact div_pos (hposB _ (mem_liftFiber_iff.mp (hopt.1 u hu)).1) (hposB1 u hu)
      have heq := hopt.2 u hu
      have hpq_pos : 0 < doobStatMarkovOp p c B α (bellmanStatQuotient p c B α v) (σ_pol u) := by
        have : 0 < (μ / kirchhoffLamP p α) * bellmanStatQuotient p c B α v u :=
          mul_pos hρ_pos (hq_pos u hu)
        rw [heq] at this; exact pos_of_mul_pos_right this hsr_pos.le
      rw [← Real.log_mul hρ_pos.ne' (hq_pos u hu).ne', heq,
          Real.log_mul hsr_pos.ne' hpq_pos.ne']
  have hsum_stat : ∑ u ∈ coprimeModP p B, μ_pol u * Real.log (bellmanStatQuotient p c B α v u) =
      ∑ u ∈ coprimeModP p B, μ_pol u *
        ∑ w ∈ coprimeModP p B, doobPolicyKernel p c α B σ_pol u w *
          Real.log (bellmanStatQuotient p c B α v w) := by
    calc ∑ u ∈ coprimeModP p B, μ_pol u * Real.log (bellmanStatQuotient p c B α v u)
        = ∑ w ∈ coprimeModP p B, (∑ u ∈ coprimeModP p B,
            μ_pol u * doobPolicyKernel p c α B σ_pol u w) *
            Real.log (bellmanStatQuotient p c B α v w) :=
            Finset.sum_congr rfl fun w hw => by rw [hstat.2.2 w hw]
      _ = ∑ u ∈ coprimeModP p B, ∑ w ∈ coprimeModP p B,
            μ_pol u * (doobPolicyKernel p c α B σ_pol u w *
              Real.log (bellmanStatQuotient p c B α v w)) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  have htot := Finset.sum_congr rfl fun u hu => congrArg (μ_pol u * ·) (hstep u hu)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hstat.2.1, one_mul] at htot
  unfold policyJensenGap
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith [htot, hsum_stat]

/-- **Theorem 4b (`policyJensenGap_nonneg`):**
Elementary proof of `0 ≤ policyJensenGap` via `log(x) ≤ x - 1` (zero `ConcaveOn` friction). -/
theorem policyJensenGap_nonneg {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α)
    (hposB : ∀ r ∈ coprimeModP p (B + 1), 0 < statSyracuseDensity p c α B r)
    {σ_pol : ℕ → ℕ} {μ_pol q : ℕ → ℝ}
    (hpol : IsLiftPolicy p B σ_pol) (hstat : IsPolicyStationaryProb p B c α σ_pol μ_pol)
    (hq_pos : ∀ w ∈ coprimeModP p B, 0 < q w) :
    0 ≤ policyJensenGap p c α B σ_pol μ_pol q := by
  unfold policyJensenGap
  refine Finset.sum_nonneg fun u hu => mul_nonneg (hstat.1 u hu) ?_
  have hhr := hposB _ (mem_liftFiber_iff.mp (hpol u hu)).1
  have hrow := doobMarkovEntry_row_sum_one (c := c) (α := α) hp hB hα hhr
  have hpq_eq := doobStatMarkovOp_eq_sum_doobMarkovEntry (c := c) (α := α) hB q hhr.ne'
  have hpq_pos : 0 < doobStatMarkovOp p c B α q (σ_pol u) := by
    rw [hpq_eq]; exact Finset.sum_pos'
      (fun w hw => mul_nonneg (doobMarkovEntry_nonneg hp hB hα hw) (hq_pos w hw).le)
      (by
        by_contra hall; push Not at hall
        have h0 : ∑ w ∈ coprimeModP p B, doobMarkovEntry p c α B (σ_pol u) w * q w = 0 :=
          le_antisymm (Finset.sum_nonpos fun w hw => hall w hw)
            (Finset.sum_nonneg fun w hw => mul_nonneg (doobMarkovEntry_nonneg hp hB hα hw) (hq_pos w hw).le)
        have hent0 := (Finset.sum_eq_zero_iff_of_nonneg fun w hw =>
          mul_nonneg (doobMarkovEntry_nonneg hp hB hα hw) (hq_pos w hw).le).mp h0
        have hrow0 : ∑ w ∈ coprimeModP p B, doobMarkovEntry p c α B (σ_pol u) w = 0 :=
          Finset.sum_eq_zero fun w hw => (mul_eq_zero.mp (hent0 w hw)).resolve_right (hq_pos w hw).ne'
        linarith)
  have hdiff : ∑ w ∈ coprimeModP p B,
        doobPolicyKernel p c α B σ_pol u w *
          (Real.log (q w) - Real.log (doobStatMarkovOp p c B α q (σ_pol u))) ≤ 0 := by
    calc ∑ w ∈ coprimeModP p B,
            doobPolicyKernel p c α B σ_pol u w *
              (Real.log (q w) - Real.log (doobStatMarkovOp p c B α q (σ_pol u)))
        = ∑ w ∈ coprimeModP p B,
            doobMarkovEntry p c α B (σ_pol u) w *
              Real.log (q w / doobStatMarkovOp p c B α q (σ_pol u)) :=
            Finset.sum_congr rfl fun w hw => by
              rw [Real.log_div (hq_pos w hw).ne' hpq_pos.ne']; rfl
      _ ≤ ∑ w ∈ coprimeModP p B,
            doobMarkovEntry p c α B (σ_pol u) w *
              (q w / doobStatMarkovOp p c B α q (σ_pol u) - 1) :=
            Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
              (Real.log_le_sub_one_of_pos (div_pos (hq_pos w hw) hpq_pos))
              (doobMarkovEntry_nonneg hp hB hα hw)
      _ = (∑ w ∈ coprimeModP p B, doobMarkovEntry p c α B (σ_pol u) w * q w) /
            doobStatMarkovOp p c B α q (σ_pol u) -
          ∑ w ∈ coprimeModP p B, doobMarkovEntry p c α B (σ_pol u) w := by
            simp_rw [mul_sub, mul_one]; rw [Finset.sum_sub_distrib, Finset.sum_div]
            congr 1; exact Finset.sum_congr rfl fun w _ => by ring
      _ = 0 := by rw [← hpq_eq, div_self hpq_pos.ne', hrow, sub_self]
  simp_rw [mul_sub] at hdiff
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hdiff
  change (∑ w ∈ coprimeModP p B, doobMarkovEntry p c α B (σ_pol u) w * Real.log (q w)) -
      (∑ w ∈ coprimeModP p B, doobMarkovEntry p c α B (σ_pol u) w) *
        Real.log (doobStatMarkovOp p c B α q (σ_pol u)) ≤ 0 at hdiff
  rw [hrow, one_mul] at hdiff
  change 0 ≤ Real.log (doobStatMarkovOp p c B α q (σ_pol u)) -
    ∑ w ∈ coprimeModP p B, doobMarkovEntry p c α B (σ_pol u) w * Real.log (q w)
  linarith

/-! ## 4. Theorem 5c–e: Exact Reversed-Kernel KL Chain Rule & Section-Mass Bound -/

private lemma policy_entry_pos_bundle {p B u w : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α)
    (hposB : ∀ r ∈ coprimeModP p (B + 1), 0 < statSyracuseDensity p c α B r)
    {σ_pol : ℕ → ℕ} {μ_pol : ℕ → ℝ}
    (hpol : IsLiftPolicy p B σ_pol) (hstat : IsPolicyStationaryProb p B c α σ_pol μ_pol)
    (hu : u ∈ coprimeModP p B) (hw : w ∈ coprimeModP p B)
    (hne : μ_pol u * doobPolicyKernel p c α B σ_pol u w ≠ 0) :
    0 < μ_pol u ∧ 0 < doobPolicyKernel p c α B σ_pol u w ∧ 0 < μ_pol w ∧
    0 < klMatrixCoeff p c (B + 1) α (σ_pol u) w ∧
    0 < doobTimeReversedKernel p c α B w (σ_pol u) ∧
    0 < policySectionMass p c α B σ_pol w := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hmu_pos : 0 < μ_pol u := lt_of_le_of_ne (hstat.1 u hu) (Ne.symm (left_ne_zero_of_mul hne))
  have hP_pos : 0 < doobPolicyKernel p c α B σ_pol u w :=
    lt_of_le_of_ne (doobMarkovEntry_nonneg hp hB hα hw) (Ne.symm (right_ne_zero_of_mul hne))
  have hhr : 0 < statSyracuseDensity p c α B (σ_pol u) :=
    hposB (σ_pol u) (mem_liftFiber_iff.mp (hpol u hu)).1
  have hhw : 0 < statSyracuseDensity p c α (B - 1) w :=
    statSyracuseDensity_prev_pos_of_succ_pos hp hp_odd hc hB hα hposB hw
  have hmw_pos : 0 < μ_pol w := by
    rw [← hstat.2.2 w hw]
    exact lt_of_lt_of_le (mul_pos hmu_pos hP_pos)
      (Finset.single_le_sum (f := fun x => μ_pol x * doobPolicyKernel p c α B σ_pol x w)
        (fun x hx => mul_nonneg (hstat.1 x hx) (doobMarkovEntry_nonneg hp hB hα hw)) hu)
  have hK_pos : 0 < klMatrixCoeff p c (B + 1) α (σ_pol u) w := by
    have hP' : 0 < klMatrixCoeff p c (B + 1) α (σ_pol u) w *
        statSyracuseDensity p c α (B - 1) w / (kirchhoffLamP p α * statSyracuseDensity p c α B (σ_pol u)) := by
      simpa only [doobPolicyKernel, doobMarkovEntry, ite_eq_right hhr.ne'] using hP_pos
    have hmul : 0 < klMatrixCoeff p c (B + 1) α (σ_pol u) w * statSyracuseDensity p c α (B - 1) w :=
      (div_pos_iff_of_pos_right (mul_pos hlam_pos hhr)).mp hP'
    exact pos_of_mul_pos_left hmul hhw.le
  have hQ_nn : ∀ x ∈ coprimeModP p B, 0 ≤ doobTimeReversedKernel p c α B w (σ_pol x) :=
    fun _ _ => div_nonneg (klMatrixCoeff_nonneg hp hα _ w) (mul_pos hp_pos hlam_pos).le
  have hQ_pos : 0 < doobTimeReversedKernel p c α B w (σ_pol u) :=
    div_pos hK_pos (mul_pos hp_pos hlam_pos)
  have hZ_pos : 0 < policySectionMass p c α B σ_pol w :=
    lt_of_lt_of_le hQ_pos (Finset.single_le_sum hQ_nn hu)
  exact ⟨hmu_pos, hP_pos, hmw_pos, hK_pos, hQ_pos, hZ_pos⟩

/-- **Theorem 5c (`bellman_policy_reversed_kl_chain_rule`):**
Exact cancellation of `KL(μ_σ || π_{B-1})`, yielding `policyReversedKL = log p - E_{μ_σ}[log γ]`
and `0 ≤ policyReversedKL` for every lift policy `σ` and stationary `μ_σ` (no strict positivity
assumption on `μ_σ` required!). -/
theorem bellman_policy_reversed_kl_chain_rule {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α)
    (hposB : ∀ r ∈ coprimeModP p (B + 1), 0 < statSyracuseDensity p c α B r)
    {σ_pol : ℕ → ℕ} {μ_pol : ℕ → ℝ}
    (hpol : IsLiftPolicy p B σ_pol) (hstat : IsPolicyStationaryProb p B c α σ_pol μ_pol) :
    policyReversedKL p c α B σ_pol μ_pol =
      Real.log (p : ℝ) -
        ∑ u ∈ coprimeModP p B, μ_pol u * Real.log (statStepRatio p c α B 1 (σ_pol u)) ∧
    0 ≤ policyReversedKL p c α B σ_pol μ_pol := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hposB1 : ∀ u ∈ coprimeModP p B, 0 < statSyracuseDensity p c α (B - 1) u :=
    fun _ hu => statSyracuseDensity_prev_pos_of_succ_pos hp hp_odd hc hB hα hposB hu
  have hratio_eq : ∀ u ∈ coprimeModP p B, ∀ w ∈ coprimeModP p B,
      (μ_pol u * doobPolicyKernel p c α B σ_pol u w) *
          Real.log ((μ_pol u * doobPolicyKernel p c α B σ_pol u w) /
            (μ_pol w * doobTimeReversedKernel p c α B w (σ_pol u))) =
        (μ_pol u * doobPolicyKernel p c α B σ_pol u w) *
          (Real.log (p : ℝ) - Real.log (statStepRatio p c α B 1 (σ_pol u)) +
            (Real.log (μ_pol u) - Real.log (μ_pol w)) +
            (Real.log (statSyracuseDensity p c α (B - 1) w) -
              Real.log (statSyracuseDensity p c α (B - 1) u))) := fun u hu w hw => by
    by_cases h0 : μ_pol u * doobPolicyKernel p c α B σ_pol u w = 0
    · rw [h0, zero_mul, zero_mul]
    · obtain ⟨hmu_pos, _, hmw_pos, hK_pos, _, _⟩ :=
        policy_entry_pos_bundle hp hp_odd hc hB hα hposB hpol hstat hu hw h0
      have hhr := hposB _ (mem_liftFiber_iff.mp (hpol u hu)).1
      have hhu := hposB1 u hu
      have hhw := hposB1 w hw
      have hsr_eq : statStepRatio p c α B 1 (σ_pol u) =
          statSyracuseDensity p c α B (σ_pol u) / statSyracuseDensity p c α (B - 1) u := by
        unfold statStepRatio; rw [show B + 1 - 1 = B by omega, (mem_liftFiber_iff.mp (hpol u hu)).2]
      have hsr_pos : 0 < statStepRatio p c α B 1 (σ_pol u) := by
        rw [hsr_eq]; exact div_pos hhr hhu
      have hfrac : (μ_pol u * doobPolicyKernel p c α B σ_pol u w) /
            (μ_pol w * doobTimeReversedKernel p c α B w (σ_pol u)) =
          ((p : ℝ) / statStepRatio p c α B 1 (σ_pol u)) *
            (μ_pol u / μ_pol w) *
            (statSyracuseDensity p c α (B - 1) w / statSyracuseDensity p c α (B - 1) u) := by
        unfold doobPolicyKernel doobMarkovEntry doobTimeReversedKernel
        rw [ite_eq_right hhr.ne', hsr_eq]
        field_simp [hmu_pos.ne', hmw_pos.ne', hK_pos.ne', hhr.ne', hhu.ne', hhw.ne',
                    hp_pos.ne', hlam_pos.ne']
      congr 1; rw [hfrac, Real.log_mul (mul_pos (div_pos hp_pos hsr_pos) (div_pos hmu_pos hmw_pos)).ne'
                     (div_pos hhw hhu).ne',
                   Real.log_mul (div_pos hp_pos hsr_pos).ne' (div_pos hmu_pos hmw_pos).ne',
                   Real.log_div hp_pos.ne' hsr_pos.ne',
                   Real.log_div hmu_pos.ne' hmw_pos.ne',
                   Real.log_div hhw.ne' hhu.ne']
  have hcancel : ∀ g : ℕ → ℝ,
      ∑ u ∈ coprimeModP p B, ∑ w ∈ coprimeModP p B,
        (μ_pol u * doobPolicyKernel p c α B σ_pol u w) * (g u - g w) = 0 := fun g => by
    have h1 : ∑ u ∈ coprimeModP p B, ∑ w ∈ coprimeModP p B,
          (μ_pol u * doobPolicyKernel p c α B σ_pol u w) * g u =
        ∑ u ∈ coprimeModP p B, μ_pol u * g u :=
      Finset.sum_congr rfl fun u hu => by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        unfold doobPolicyKernel
        rw [doobMarkovEntry_row_sum_one hp hB hα (hposB _ (mem_liftFiber_iff.mp (hpol u hu)).1),
            mul_one]
    have h2 : ∑ u ∈ coprimeModP p B, ∑ w ∈ coprimeModP p B,
          (μ_pol u * doobPolicyKernel p c α B σ_pol u w) * g w =
        ∑ w ∈ coprimeModP p B, μ_pol w * g w := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w hw => ?_
      rw [← Finset.sum_mul, hstat.2.2 w hw]
    simp_rw [mul_sub, Finset.sum_sub_distrib]; rw [h1, h2, sub_self]
  have hid : policyReversedKL p c α B σ_pol μ_pol =
      Real.log (p : ℝ) -
        ∑ u ∈ coprimeModP p B, μ_pol u * Real.log (statStepRatio p c α B 1 (σ_pol u)) := by
    unfold policyReversedKL
    rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun w hw => hratio_eq u hu w hw]
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [show (∑ u ∈ coprimeModP p B, ∑ w ∈ coprimeModP p B,
          (μ_pol u * doobPolicyKernel p c α B σ_pol u w) *
            (Real.log (μ_pol u) - Real.log (μ_pol w))) = 0 by exact hcancel (fun z => Real.log (μ_pol z))]
    rw [show (∑ u ∈ coprimeModP p B, ∑ w ∈ coprimeModP p B,
          (μ_pol u * doobPolicyKernel p c α B σ_pol u w) *
            (Real.log (statSyracuseDensity p c α (B - 1) w) -
              Real.log (statSyracuseDensity p c α (B - 1) u))) = 0 by
          have := hcancel (fun z => -Real.log (statSyracuseDensity p c α (B - 1) z))
          simpa [sub_eq_add_neg, add_comm] using this]
    simp only [add_zero]
    calc ∑ u ∈ coprimeModP p B, ∑ w ∈ coprimeModP p B,
            (μ_pol u * doobPolicyKernel p c α B σ_pol u w) *
              (Real.log (p : ℝ) - Real.log (statStepRatio p c α B 1 (σ_pol u)))
        = ∑ u ∈ coprimeModP p B, μ_pol u *
            (Real.log (p : ℝ) - Real.log (statStepRatio p c α B 1 (σ_pol u))) :=
            Finset.sum_congr rfl fun u hu => by
              rw [← Finset.sum_mul, ← Finset.mul_sum]; unfold doobPolicyKernel
              rw [doobMarkovEntry_row_sum_one hp hB hα (hposB _ (mem_liftFiber_iff.mp (hpol u hu)).1),
                  mul_one]
      _ = Real.log (p : ℝ) - ∑ u ∈ coprimeModP p B,
            μ_pol u * Real.log (statStepRatio p c α B 1 (σ_pol u)) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hstat.2.1, one_mul]
  refine ⟨hid, ?_⟩
  -- Non-negativity via Gibbs inequality against Q_B(w, σ u) (whose sum over u is Z_σ(w) ≤ 1)
  have hQ_sum_le : ∀ w ∈ coprimeModP p B, policySectionMass p c α B σ_pol w ≤ 1 := fun w hw => by
    have hinj : Set.InjOn σ_pol (coprimeModP p B : Set ℕ) := fun u₁ hu₁ u₂ hu₂ h => by
      have h1 := (mem_liftFiber_iff.mp (hpol u₁ hu₁)).2
      have h2 := (mem_liftFiber_iff.mp (hpol u₂ hu₂)).2
      rw [← h1, ← h2, h]
    have hsub : (coprimeModP p B).image σ_pol ⊆ coprimeModP p (B + 1) := by
      intro r hr; rcases Finset.mem_image.mp hr with ⟨u, hu, rfl⟩
      exact (mem_liftFiber_iff.mp (hpol u hu)).1
    unfold policySectionMass
    rw [← Finset.sum_image hinj]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ =>
      div_nonneg (klMatrixCoeff_nonneg hp hα r w) (mul_pos hp_pos hlam_pos).le).trans_eq
      (doobTimeReversedKernel_sum_one hp hp_odd hc hB hα hw)
  have hgibbs : ∑ u ∈ coprimeModP p B, ∑ w ∈ coprimeModP p B,
      (μ_pol u * doobPolicyKernel p c α B σ_pol u w) *
        Real.log ((μ_pol w * doobTimeReversedKernel p c α B w (σ_pol u)) /
          (μ_pol u * doobPolicyKernel p c α B σ_pol u w)) ≤ 0 := by
    calc _ ≤ ∑ u ∈ coprimeModP p B, ∑ w ∈ coprimeModP p B,
              (μ_pol w * doobTimeReversedKernel p c α B w (σ_pol u) -
                μ_pol u * doobPolicyKernel p c α B σ_pol u w) :=
            Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun w hw => by
              by_cases h0 : μ_pol u * doobPolicyKernel p c α B σ_pol u w = 0
              · rw [h0, zero_mul, sub_zero]
                exact mul_nonneg (by
                  rw [← hstat.2.2 w hw]
                  exact Finset.sum_nonneg fun x hx => mul_nonneg (hstat.1 x hx)
                    (doobMarkovEntry_nonneg hp hB hα hw))
                  (div_nonneg (klMatrixCoeff_nonneg hp hα _ w) (mul_pos hp_pos hlam_pos).le)
              · obtain ⟨hmu_pos, hP_pos, hmw_pos, _, hQ_pos, _⟩ :=
                  policy_entry_pos_bundle hp hp_odd hc hB hα hposB hpol hstat hu hw h0
                have hp_pos_t := mul_pos hmu_pos hP_pos
                have hq_pos_t := mul_pos hmw_pos hQ_pos
                have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq_pos_t hp_pos_t)) hp_pos_t.le
                rw [mul_sub, mul_one, mul_div_cancel₀ _ hp_pos_t.ne'] at hl; exact hl
      _ = (∑ w ∈ coprimeModP p B, μ_pol w * policySectionMass p c α B σ_pol w) - 1 := by
            simp_rw [Finset.sum_sub_distrib]
            have hleft : ∑ u ∈ coprimeModP p B, ∑ w ∈ coprimeModP p B,
                  μ_pol w * doobTimeReversedKernel p c α B w (σ_pol u) =
                ∑ w ∈ coprimeModP p B, μ_pol w * policySectionMass p c α B σ_pol w := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
            have hright : ∑ u ∈ coprimeModP p B, ∑ w ∈ coprimeModP p B,
                  μ_pol u * doobPolicyKernel p c α B σ_pol u w = 1 := by
              calc _ = ∑ u ∈ coprimeModP p B, μ_pol u := Finset.sum_congr rfl fun u hu => by
                      rw [← Finset.mul_sum]; unfold doobPolicyKernel
                      rw [doobMarkovEntry_row_sum_one hp hB hα (hposB _ (mem_liftFiber_iff.mp (hpol u hu)).1),
                          mul_one]
                _ = 1 := hstat.2.1
            rw [hleft, hright]
      _ ≤ 0 := by
            have := Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (hQ_sum_le w hw) (hstat.1 w hw)
            simp_rw [mul_one] at this; linarith [hstat.2.1]
  have hneg : policyReversedKL p c α B σ_pol μ_pol =
      -(∑ u ∈ coprimeModP p B, ∑ w ∈ coprimeModP p B,
        (μ_pol u * doobPolicyKernel p c α B σ_pol u w) *
          Real.log ((μ_pol w * doobTimeReversedKernel p c α B w (σ_pol u)) /
            (μ_pol u * doobPolicyKernel p c α B σ_pol u w))) := by
    unfold policyReversedKL; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← mul_neg, ← Real.log_inv, inv_div]
  linarith

/-- **Theorem 5d (`bellman_policy_reversed_kl_ge_neg_log_section_mass`):**
Section-mass lower bound `∑_w μ_σ(w) (-log Z_σ(w)) ≤ policyReversedKL`. -/
theorem bellman_policy_reversed_kl_ge_neg_log_section_mass {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α)
    (hposB : ∀ r ∈ coprimeModP p (B + 1), 0 < statSyracuseDensity p c α B r)
    {σ_pol : ℕ → ℕ} {μ_pol : ℕ → ℝ}
    (hpol : IsLiftPolicy p B σ_pol) (hstat : IsPolicyStationaryProb p B c α σ_pol μ_pol) :
    ∑ w ∈ coprimeModP p B, μ_pol w * (-Real.log (policySectionMass p c α B σ_pol w)) ≤
      policyReversedKL p c α B σ_pol μ_pol := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hposB1 : ∀ u ∈ coprimeModP p B, 0 < statSyracuseDensity p c α (B - 1) u :=
    fun _ hu => statSyracuseDensity_prev_pos_of_succ_pos hp hp_odd hc hB hα hposB hu
  have hdiff : ∑ u ∈ coprimeModP p B, ∑ w ∈ coprimeModP p B,
      (μ_pol u * doobPolicyKernel p c α B σ_pol u w) *
        Real.log ((μ_pol w * (doobTimeReversedKernel p c α B w (σ_pol u) /
            policySectionMass p c α B σ_pol w)) /
          (μ_pol u * doobPolicyKernel p c α B σ_pol u w)) ≤ 0 := by
    calc _ ≤ ∑ u ∈ coprimeModP p B, ∑ w ∈ coprimeModP p B,
              (μ_pol w * (doobTimeReversedKernel p c α B w (σ_pol u) /
                  policySectionMass p c α B σ_pol w) -
                μ_pol u * doobPolicyKernel p c α B σ_pol u w) :=
            Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun w hw => by
              by_cases h0 : μ_pol u * doobPolicyKernel p c α B σ_pol u w = 0
              · rw [h0, zero_mul, sub_zero]
                exact mul_nonneg (hstat.1 w hw) (div_nonneg
                  (div_nonneg (klMatrixCoeff_nonneg hp hα _ w) (mul_pos hp_pos hlam_pos).le)
                  (Finset.sum_nonneg fun x _ => div_nonneg (klMatrixCoeff_nonneg hp hα _ w) (mul_pos hp_pos hlam_pos).le))
              · obtain ⟨hmu_pos, hP_pos, hmw_pos, _, hQ_pos, hZ_pos⟩ :=
                  policy_entry_pos_bundle hp hp_odd hc hB hα hposB hpol hstat hu hw h0
                have hp_t := mul_pos hmu_pos hP_pos
                have hq_t := mul_pos hmw_pos (div_pos hQ_pos hZ_pos)
                have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq_t hp_t)) hp_t.le
                rw [mul_sub, mul_one, mul_div_cancel₀ _ hp_t.ne'] at hl; exact hl
      _ ≤ 0 := by
            simp_rw [Finset.sum_sub_distrib]
            have hleft : ∑ u ∈ coprimeModP p B, ∑ w ∈ coprimeModP p B,
                  μ_pol w * (doobTimeReversedKernel p c α B w (σ_pol u) /
                    policySectionMass p c α B σ_pol w) ≤ 1 := by
              rw [Finset.sum_comm]
              calc _ = ∑ w ∈ coprimeModP p B, μ_pol w *
                      (policySectionMass p c α B σ_pol w / policySectionMass p c α B σ_pol w) :=
                      Finset.sum_congr rfl fun w _ => by
                        rw [← Finset.mul_sum, ← Finset.sum_div]; rfl
                _ ≤ ∑ w ∈ coprimeModP p B, μ_pol w := Finset.sum_le_sum fun w hw => by
                      by_cases hz : policySectionMass p c α B σ_pol w = 0
                      · rw [hz, zero_div, mul_zero]; exact hstat.1 w hw
                      · rw [div_self hz, mul_one]
                _ = 1 := hstat.2.1
            have hright : ∑ u ∈ coprimeModP p B, ∑ w ∈ coprimeModP p B,
                  μ_pol u * doobPolicyKernel p c α B σ_pol u w = 1 := by
              calc _ = ∑ u ∈ coprimeModP p B, μ_pol u := Finset.sum_congr rfl fun u hu => by
                      rw [← Finset.mul_sum]; unfold doobPolicyKernel
                      rw [doobMarkovEntry_row_sum_one hp hB hα (hposB _ (mem_liftFiber_iff.mp (hpol u hu)).1),
                          mul_one]
                _ = 1 := hstat.2.1
            linarith
  have hsplit : policyReversedKL p c α B σ_pol μ_pol -
        ∑ w ∈ coprimeModP p B, μ_pol w * (-Real.log (policySectionMass p c α B σ_pol w)) =
      -(∑ u ∈ coprimeModP p B, ∑ w ∈ coprimeModP p B,
        (μ_pol u * doobPolicyKernel p c α B σ_pol u w) *
          Real.log ((μ_pol w * (doobTimeReversedKernel p c α B w (σ_pol u) /
              policySectionMass p c α B σ_pol w)) /
            (μ_pol u * doobPolicyKernel p c α B σ_pol u w))) := by
    have hZ_sum : ∑ w ∈ coprimeModP p B, μ_pol w * (-Real.log (policySectionMass p c α B σ_pol w)) =
        ∑ u ∈ coprimeModP p B, ∑ w ∈ coprimeModP p B,
          (μ_pol u * doobPolicyKernel p c α B σ_pol u w) *
            (-Real.log (policySectionMass p c α B σ_pol w)) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun w hw => by
        rw [← Finset.sum_mul, hstat.2.2 w hw]
    rw [hZ_sum]; unfold policyReversedKL
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w hw => ?_
    by_cases h0 : μ_pol u * doobPolicyKernel p c α B σ_pol u w = 0
    · simp [h0]
    · obtain ⟨hmu_pos, hP_pos, hmw_pos, _, hQ_pos, hZ_pos⟩ :=
        policy_entry_pos_bundle hp hp_odd hc hB hα hposB hpol hstat hu hw h0
      have hp_t := mul_pos hmu_pos hP_pos
      have hlog_eq :
          Real.log (μ_pol u * doobPolicyKernel p c α B σ_pol u w /
              (μ_pol w * doobTimeReversedKernel p c α B w (σ_pol u))) -
            (-Real.log (policySectionMass p c α B σ_pol w)) =
          -Real.log (μ_pol w * (doobTimeReversedKernel p c α B w (σ_pol u) /
              policySectionMass p c α B σ_pol w) /
            (μ_pol u * doobPolicyKernel p c α B σ_pol u w)) := by
        symm
        rw [← Real.log_inv, inv_div,
            show μ_pol u * doobPolicyKernel p c α B σ_pol u w /
                (μ_pol w * (doobTimeReversedKernel p c α B w (σ_pol u) /
                  policySectionMass p c α B σ_pol w)) =
              (μ_pol u * doobPolicyKernel p c α B σ_pol u w /
                (μ_pol w * doobTimeReversedKernel p c α B w (σ_pol u))) *
                policySectionMass p c α B σ_pol w by
              field_simp [hmw_pos.ne', hQ_pos.ne', hZ_pos.ne'],
            Real.log_mul (div_pos hp_t (mul_pos hmw_pos hQ_pos)).ne' hZ_pos.ne']
        ring
      rw [← mul_sub, ← mul_neg, hlog_eq]
  linarith

/-- **Theorem 5e (`bellman_log_inv_rho_exact_reversed_kl_formula`):**
Exact combination of Theorems 4 and 5: `log(ρ⁻¹) = (policyReversedKL - log p) - policyJensenGap`. -/
theorem bellman_log_inv_rho_exact_reversed_kl_formula {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (he : IsExactBellmanEigenpair p c B α μ v)
    (hposB : ∀ r ∈ coprimeModP p (B + 1), 0 < statSyracuseDensity p c α B r)
    {σ_pol : ℕ → ℕ} {μ_pol : ℕ → ℝ}
    (hopt : IsOptimalBellmanPolicy p B c α μ v σ_pol)
    (hstat : IsPolicyStationaryProb p B c α σ_pol μ_pol) :
    let q := bellmanStatQuotient p c B α v
    let ρ := μ / kirchhoffLamP p α
    Real.log (ρ⁻¹) =
      (policyReversedKL p c α B σ_pol μ_pol - Real.log (p : ℝ)) -
      policyJensenGap p c α B σ_pol μ_pol q ∧
    0 ≤ policyJensenGap p c α B σ_pol μ_pol q ∧
    ∑ u ∈ coprimeModP p B, μ_pol u * Real.log (statStepRatio p c α B 1 (σ_pol u)) ≤ Real.log ρ := by
  have hll := bellman_policy_log_laplace_identity hp hp_odd hc hB hα he hposB hopt hstat
  have hkl := (bellman_policy_reversed_kl_chain_rule hp hp_odd hc (by omega) hα hposB hopt.1 hstat).1
  have hposB1 : ∀ u ∈ coprimeModP p B, 0 < statSyracuseDensity p c α (B - 1) u :=
    fun _ hu => statSyracuseDensity_prev_pos_of_succ_pos hp hp_odd hc (by omega) hα hposB hu
  have hj := policyJensenGap_nonneg hp hp_odd hc (by omega) hα hposB hopt.1 hstat
    (fun w hw => div_pos (he.2.1 w hw) (hposB1 w hw))
  have hj' : 0 ≤ policyJensenGap p c α B σ_pol μ_pol (bellmanStatQuotient p c B α v) := hj
  dsimp only; rw [Real.log_inv]; exact ⟨by linarith, hj', by linarith⟩

end

end CollatzAnalytic.KrasikovDoobPolicyReversedKLBase

-- APAF Bioinformatics | KrasikovDoobPolicyReversedKLBase.lean | Approved | 2026-12-25
