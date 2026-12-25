/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovDoobGeometricKernelBase

/-!
# Thermodynamic Syracuse Free-Energy Principle & Wrapped-Lift Decay (`#667` Base 2)

Theorems 2--4 for Wall 3 Milestone `#667`
(`KrasikovDoobGeometricKernelAndThermodynamicFreeEnergyCore`), proving unconditionally across
all odd primes `p ≥ 3`, `p ∤ c`, `α > 0`, `B ≥ 1` (zero `sorryAx`, zero `Lean.ofReduceBool`,
zero `maxHeartbeats`, `collatz_conjecture_closed = false`):
1. **Theorem 2:** Exact KL-to-thermodynamic-free-energy identity for any stationary chain `(η, R)`
   supported on `Q_σ`.
2. **Theorem 3:** Zero-gap variational thermodynamic pressure principle
   `α (log p - v_bar log 2) + H_rate ≤ log μ + log(1 - 2^{-d_{B+1} α})`, with exact equality at
   the `#666` Doob-twisted bi-eigenpair chain `(tmu, tQ)`.
3. **Theorem 4:** Finite-`d_{B+1}` geometric entropy ceiling (no calculus or concavity),
   algebraic binary-KL Pinsker floor `2 v (1/v - (1 - 2^{-α}))^2 ≤ φ_α(v)`, exact two-term
   non-negative split, and Markov decay ceiling on wrapped lifts.
-/

namespace CollatzAnalytic.KrasikovDoobThermodynamicFreeEnergyBase

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovMultiplicativeConvolutionBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovDoobTowerNilpotencyBase
open CollatzAnalytic.KrasikovDoobPolicyReversedKLBase
open CollatzAnalytic.KrasikovDoobTowerNilpotencyAndPolicyKLCore
open CollatzAnalytic.KrasikovDoobRankOneMixingAndDirichletEnergyCore
open CollatzAnalytic.KrasikovDoobAdjointRevProjBase
open CollatzAnalytic.KrasikovDoobDonskerVaradhanBase
open CollatzAnalytic.KrasikovDoobGeometricKernelBase

/-! ## 1. Definitions: Mean Valuation, Entropy Rate, `maxGeomEntropy`, `valuationTiltKL`, Wrapped Probability -/

/-- Expected step index `E_{η ⊗ R}[doobStepIndex(w, σ u)]` for a chain `(η, R)` on `(ℤ/p^Bℤ)ˣ`. -/
def chainMeanStepIndex (p B : ℕ) (c : ℤ) (σ : ℕ → ℕ) (η : ℕ → ℝ) (R : ℕ → ℕ → ℝ) : ℝ :=
  ∑ w ∈ coprimeModP p B, ∑ u ∈ coprimeModP p B,
    (η w * R w u) * (doobStepIndex p c (B + 1) w (σ u) : ℝ)

/-- Mean Syracuse valuation `v_bar = 1 + E_{η ⊗ R}[doobStepIndex] ≥ 1`. -/
def chainMeanVal (p B : ℕ) (c : ℤ) (σ : ℕ → ℕ) (η : ℕ → ℝ) (R : ℕ → ℕ → ℝ) : ℝ :=
  1 + chainMeanStepIndex p B c σ η R

/-- Markov chain entropy rate `H_rate(η, R) = ∑_w η(w) ∑_u negMulLog(R(w, u))`. -/
def chainEntropyRate (S : Finset ℕ) (η : ℕ → ℝ) (R : ℕ → ℕ → ℝ) : ℝ :=
  ∑ w ∈ S, η w * ∑ u ∈ S, Real.negMulLog (R w u)

/-- Maximum entropy of a geometric law with mean `v ≥ 1`: `v log v - (v - 1) log(v - 1)`. -/
def maxGeomEntropy (v : ℝ) : ℝ :=
  v * Real.log v - (v - 1) * Real.log (v - 1)

/-- Valuation-tilt KL discrepancy `φ_α(v) = (α log 2) v - log(2^α - 1) - maxGeomEntropy v`. -/
def valuationTiltKL (α v : ℝ) : ℝ :=
  (α * Real.log 2) * v - Real.log ((2 : ℝ) ^ α - 1) - maxGeomEntropy v

/-- Total transition probability on wrapped lifts (`doobStepIndex ≥ twoOrderP p B`). -/
def chainWrappedLiftProb (p B : ℕ) (c : ℤ) (σ : ℕ → ℕ) (η : ℕ → ℝ) (R : ℕ → ℕ → ℝ) : ℝ :=
  ∑ w ∈ coprimeModP p B, ∑ u ∈ coprimeModP p B,
    if twoOrderP p B ≤ doobStepIndex p c (B + 1) w (σ u) then η w * R w u else 0

lemma chainMeanStepIndex_nonneg {p B : ℕ} {c : ℤ} {σ : ℕ → ℕ} {η : ℕ → ℝ} {R : ℕ → ℕ → ℝ}
    (hstat : IsRevChainStationary (coprimeModP p B) η R) :
    0 ≤ chainMeanStepIndex p B c σ η R :=
  Finset.sum_nonneg fun w hw => Finset.sum_nonneg fun u hu =>
    mul_nonneg (mul_nonneg (hstat.1.1 w hw) (hstat.2.1.1 w hw u hu)) (Nat.cast_nonneg _)

lemma one_le_chainMeanVal {p B : ℕ} {c : ℤ} {σ : ℕ → ℕ} {η : ℕ → ℝ} {R : ℕ → ℕ → ℝ}
    (hstat : IsRevChainStationary (coprimeModP p B) η R) :
    1 ≤ chainMeanVal p B c σ η R := by
  unfold chainMeanVal; linarith [chainMeanStepIndex_nonneg (c := c) (σ := σ) hstat]

private lemma chain_double_sum_const (S : Finset ℕ) (η : ℕ → ℝ) (R : ℕ → ℕ → ℝ)
    (hstat : IsRevChainStationary S η R) (a : ℝ) :
    ∑ w ∈ S, ∑ u ∈ S, (η w * R w u) * a = a := by
  calc ∑ w ∈ S, ∑ u ∈ S, (η w * R w u) * a
      = ∑ w ∈ S, η w * a := Finset.sum_congr rfl fun w hw => by
          by_cases h0 : η w = 0
          · simp [h0]
          · have hwp : 0 < η w := lt_of_le_of_ne (hstat.1.1 w hw) (Ne.symm h0)
            rw [← Finset.sum_mul, ← Finset.mul_sum, hstat.2.1.2 w hw hwp, mul_one]
    _ = a := by rw [← Finset.sum_mul, hstat.1.2, one_mul]

/-! ## 2. Theorem 2: Exact KL-to-Thermodynamic-Free-Energy Identity -/

/-- **Theorem 2 (`chainStepKL_eq_thermodynamic_free_energy_defect`):**
Exact identity linking `chainStepKL η R Q_σ`, `chainMeanStepIndex`, and `chainEntropyRate`. -/
theorem chainStepKL_eq_thermodynamic_free_energy_defect {p B : ℕ} {c : ℤ} {α : ℝ}
    {σ : ℕ → ℕ} {η : ℕ → ℝ} {R : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hpol : IsLiftPolicy p B σ)
    (hstat : IsRevChainStationary (coprimeModP p B) η R)
    (hsupp : ∀ w ∈ coprimeModP p B, ∀ u ∈ coprimeModP p B,
      0 < η w * R w u → 0 < doobTimeReversedKernel p c α B w (σ u)) :
    chainStepKL (coprimeModP p B) η R (fun w u => doobTimeReversedKernel p c α B w (σ u)) =
      Real.log ((1 - (2 : ℝ) ^ (-(twoOrderP p (B + 1) : ℝ) * α)) / (1 - (2 : ℝ) ^ (-α))) +
        (α * Real.log 2) * chainMeanStepIndex p B c σ η R -
        chainEntropyRate (coprimeModP p B) η R := by
  set S := coprimeModP p B
  set d := twoOrderP p (B + 1)
  set C_log : ℝ := Real.log ((1 - (2 : ℝ) ^ (-(d : ℝ) * α)) / (1 - (2 : ℝ) ^ (-α)))
  have h1q_pos : 0 < 1 - (2 : ℝ) ^ (-α) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have h1qd_pos : 0 < 1 - (2 : ℝ) ^ (-(d : ℝ) * α) := by
    rw [rpow_neg_nat_mul_eq_pow]
    exact sub_pos.mpr (pow_lt_one₀ (Real.rpow_pos_of_pos (by norm_num) _).le
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
      (by have := twoOrderP_pos hp hp_odd (p := p) (k := B + 1) (by omega); omega))
  have hterm : ∀ w ∈ S, ∀ u ∈ S,
      (η w * R w u) * Real.log (R w u / doobTimeReversedKernel p c α B w (σ u)) =
        (η w * R w u) * C_log +
          (α * Real.log 2) * ((η w * R w u) * (doobStepIndex p c (B + 1) w (σ u) : ℝ)) -
          η w * Real.negMulLog (R w u) := by
    intro w hw u hu
    by_cases h0 : η w * R w u = 0
    · by_cases hw0 : η w = 0
      · simp [hw0]
      · have hR0 : R w u = 0 := (mul_eq_zero.mp h0).resolve_left hw0
        simp [hR0, Real.negMulLog_zero]
    · have hp_t : 0 < η w * R w u :=
        lt_of_le_of_ne (mul_nonneg (hstat.1.1 w hw) (hstat.2.1.1 w hw u hu)) (Ne.symm h0)
      have hR_pos : 0 < R w u := pos_of_mul_pos_right hp_t (hstat.1.1 w hw)
      have hQ_pos := hsupp w hw u hu hp_t
      have hσ_mem := (mem_liftFiber_iff.mp (hpol u hu)).1
      have hQ_eq := (doobTimeReversedKernel_pos_imp_geomKernelP hp hp_odd hc hB hα hσ_mem hQ_pos).2.2
      rw [hQ_eq, Real.log_div hR_pos.ne' (geomKernelP_pos hp hp_odd (by omega) hα _).ne']
      unfold geomKernelP
      rw [Real.log_mul (div_pos h1q_pos h1qd_pos).ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
          Real.log_rpow (by norm_num)]
      have hinv_log : -Real.log ((1 - (2 : ℝ) ^ (-α)) / (1 - (2 : ℝ) ^ (-(d : ℝ) * α))) = C_log := by
        dsimp only [C_log]; rw [← Real.log_inv, inv_div]
      unfold Real.negMulLog
      linarith [mul_eq_mul_left_iff.mpr (Or.inl hinv_log :
        -Real.log ((1 - (2 : ℝ) ^ (-α)) / (1 - (2 : ℝ) ^ (-(d : ℝ) * α))) = C_log ∨ η w * R w u = 0)]
  unfold chainStepKL
  rw [Finset.sum_congr rfl fun w hw => Finset.sum_congr rfl fun u hu => hterm w hw u hu]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [chain_double_sum_const S η R hstat C_log]
  rfl

/-! ## 3. Theorem 3: Zero-Gap Variational Thermodynamic Pressure Principle -/

private lemma log_p_div_rho_sub_Clog {p B : ℕ} {α μ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 1 ≤ B) (hα : 0 < α) (hμ : 0 < μ) :
    Real.log ((p : ℝ) / (μ / kirchhoffLamP p α)) -
        Real.log ((1 - (2 : ℝ) ^ (-(twoOrderP p (B + 1) : ℝ) * α)) / (1 - (2 : ℝ) ^ (-α))) =
      α * Real.log (p : ℝ) - Real.log μ -
        Real.log (1 - (2 : ℝ) ^ (-(twoOrderP p (B + 1) : ℝ) * α)) - α * Real.log 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h2a_gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ α := by linarith
  have h1q_pos : 0 < 1 - (2 : ℝ) ^ (-α) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have h1qd_pos : 0 < 1 - (2 : ℝ) ^ (-(twoOrderP p (B + 1) : ℝ) * α) := by
    rw [rpow_neg_nat_mul_eq_pow]
    exact sub_pos.mpr (pow_lt_one₀ (Real.rpow_pos_of_pos (by norm_num) _).le
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
      (by have := twoOrderP_pos hp hp_odd (p := p) (k := B + 1) (by omega); omega))
  have hlam_pos := kirchhoffLamP_pos hp hα
  have h1q_eq : 1 - (2 : ℝ) ^ (-α) = ((2 : ℝ) ^ α - 1) / (2 : ℝ) ^ α := by
    rw [Real.rpow_neg (by norm_num)]; field_simp [h2a_pos.ne']
  rw [Real.log_div hp_pos.ne' (div_pos hμ hlam_pos).ne',
      Real.log_div hμ.ne' hlam_pos.ne',
      Real.log_div h1qd_pos.ne' h1q_pos.ne']
  unfold kirchhoffLamP
  rw [Real.log_div (Real.rpow_pos_of_pos hp_pos _).ne' (sub_pos.mpr h2a_gt1).ne',
      Real.log_rpow hp_pos, h1q_eq,
      Real.log_div (sub_pos.mpr h2a_gt1).ne' h2a_pos.ne',
      Real.log_rpow (by norm_num)]
  ring

/-- **Theorem 3a (`variational_thermodynamic_pressure_le_log_mu`):**
Variational pressure lower bound for every stationary chain supported on `Q_σ`. -/
theorem variational_thermodynamic_pressure_le_log_mu {p B : ℕ} {c : ℤ} {α μ : ℝ}
    {σ : ℕ → ℕ} {ν η : ℕ → ℝ} {R : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hμ : 0 < μ) (hpol : IsLiftPolicy p B σ)
    (hν_pos : ∀ w ∈ coprimeModP p B, 0 < ν w)
    (hsup : ∀ w ∈ coprimeModP p B,
      ∑ u ∈ coprimeModP p B, (p : ℝ) * doobTimeReversedKernel p c α B w (σ u) * ν u ≤
        (μ / kirchhoffLamP p α) * ν w)
    (hstat : IsRevChainStationary (coprimeModP p B) η R)
    (hsupp : ∀ w ∈ coprimeModP p B, ∀ u ∈ coprimeModP p B,
      0 < η w * R w u → 0 < doobTimeReversedKernel p c α B w (σ u)) :
    α * (Real.log (p : ℝ) - chainMeanVal p B c σ η R * Real.log 2) +
        chainEntropyRate (coprimeModP p B) η R ≤
      Real.log μ + Real.log (1 - (2 : ℝ) ^ (-(twoOrderP p (B + 1) : ℝ) * α)) := by
  have hdv := donsker_varadhan_policy_kl_ge_log_p_div_rho hp hα
    (div_pos hμ (kirchhoffLamP_pos hp hα)) hν_pos hsup hstat hsupp
  have hfe := chainStepKL_eq_thermodynamic_free_energy_defect hp hp_odd hc hB hα hpol hstat hsupp
  have hlog := log_p_div_rho_sub_Clog hp hp_odd hB hα hμ
  unfold chainMeanVal; linarith

/-- **Theorem 3b (`bellman_doob_twisted_exact_free_energy_identity`):**
Exact zero-gap thermodynamic free-energy identity at the `#666` Doob-twisted chain `(tmu, tQ)`. -/
theorem bellman_doob_twisted_exact_free_energy_identity {p B : ℕ} {c : ℤ} {α μ : ℝ}
    {σ : ℕ → ℕ} {v ν : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α)
    (he : IsExactBellmanEigenpair p c B α μ v)
    (hposB : ∀ r ∈ coprimeModP p (B + 1), 0 < statSyracuseDensity p c α B r)
    (hopt : IsOptimalBellmanPolicy p B c α μ v σ)
    (hbi : IsPolicyBiEigenpair p B c α μ σ ν) :
    let tmu := doobTwistedMeasure p B ν v
    let tQ := doobTwistedRevKernel p B c α μ σ ν
    Real.log μ + Real.log (1 - (2 : ℝ) ^ (-(twoOrderP p (B + 1) : ℝ) * α)) =
      α * (Real.log (p : ℝ) - chainMeanVal p B c σ tmu tQ * Real.log 2) +
        chainEntropyRate (coprimeModP p B) tmu tQ := by
  intro tmu tQ
  have hstat_t := doobTwisted_chain_stationary hp hp_odd hc hB hα he hposB hopt hbi
  have hsupp_Q : ∀ w ∈ coprimeModP p B, ∀ u ∈ coprimeModP p B,
      0 < tmu w * tQ w u → 0 < doobTimeReversedKernel p c α B w (σ u) := by
    intro w hw u _ hpos
    have htQ_pos : 0 < tQ w u := pos_of_mul_pos_right hpos (hstat_t.1.1 w hw)
    by_contra hle; push Not at hle
    have hqz := le_antisymm hle (doobTimeReversedKernel_nonneg hp hα)
    unfold tQ doobTwistedRevKernel at htQ_pos; split_ifs at htQ_pos <;> simp [hqz] at htQ_pos
  have hzero := bellman_doob_twisted_zero_gap_kl_identity hp hp_odd hc hB hα he hposB hopt hbi hstat_t
  have hfe := chainStepKL_eq_thermodynamic_free_energy_defect hp hp_odd hc hB hα hopt.1 hstat_t hsupp_Q
  have hlog := log_p_div_rho_sub_Clog hp hp_odd hB hα he.1
  unfold chainMeanVal; linarith

/-! ## 4. Theorem 4: Finite-`d_{B+1}` Entropy Ceiling, Binary Pinsker & Wrapped-Lift Decay -/

/-- **Theorem 4a (`chainEntropyRate_le_finite_maxGeomEntropy`):**
Calculus-free finite-`d_{B+1}` geometric entropy ceiling via a single constant geometric law. -/
theorem chainEntropyRate_le_finite_maxGeomEntropy {p B : ℕ} {c : ℤ} {α : ℝ}
    {σ : ℕ → ℕ} {η : ℕ → ℝ} {R : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hpol : IsLiftPolicy p B σ)
    (hstat : IsRevChainStationary (coprimeModP p B) η R)
    (hsupp : ∀ w ∈ coprimeModP p B, ∀ u ∈ coprimeModP p B,
      0 < η w * R w u → 0 < doobTimeReversedKernel p c α B w (σ u)) :
    let v_bar := chainMeanVal p B c σ η R
    let d := twoOrderP p (B + 1)
    chainEntropyRate (coprimeModP p B) η R ≤
      maxGeomEntropy v_bar + Real.log (1 - ((v_bar - 1) / v_bar) ^ d) ∧
    chainEntropyRate (coprimeModP p B) η R ≤ maxGeomEntropy v_bar := by
  intro v_bar d
  set S := coprimeModP p B
  have hv_ge1 : 1 ≤ v_bar := one_le_chainMeanVal hstat
  have hd_pos : 1 ≤ d := twoOrderP_pos hp hp_odd (by omega)
  by_cases hv1 : v_bar = 1
  · have hmean0 : chainMeanStepIndex p B c σ η R = 0 := by
      unfold v_bar chainMeanVal at hv1; linarith
    have hi_zero : ∀ w ∈ S, ∀ u ∈ S, 0 < η w * R w u → doobStepIndex p c (B + 1) w (σ u) = 0 := by
      intro w hw u hu hp_t
      have hterm0 : (η w * R w u) * (doobStepIndex p c (B + 1) w (σ u) : ℝ) = 0 := by
        have houter := (Finset.sum_eq_zero_iff_of_nonneg fun x hx =>
          Finset.sum_nonneg fun y hy =>
            mul_nonneg (mul_nonneg (hstat.1.1 x hx) (hstat.2.1.1 x hx y hy)) (Nat.cast_nonneg _)).mp
          hmean0 w hw
        exact (Finset.sum_eq_zero_iff_of_nonneg fun y hy =>
          mul_nonneg (mul_nonneg (hstat.1.1 w hw) (hstat.2.1.1 w hw y hy)) (Nat.cast_nonneg _)).mp
          houter u hu
      exact_mod_cast (mul_eq_zero.mp hterm0).resolve_left hp_t.ne'
    have hH0 : chainEntropyRate S η R = 0 := by
      unfold chainEntropyRate
      refine Finset.sum_eq_zero fun w hw => ?_
      by_cases hw0 : η w = 0
      · simp [hw0]
      · have hwp : 0 < η w := lt_of_le_of_ne (hstat.1.1 w hw) (Ne.symm hw0)
        have hsumR := hstat.2.1.2 w hw hwp
        have hex : ∃ u₀ ∈ S, 0 < R w u₀ := by
          by_contra hall; push Not at hall; linarith [Finset.sum_nonpos hall]
        obtain ⟨u₀, hu₀, hRu₀⟩ := hex
        have huniq : ∀ u ∈ S, u ≠ u₀ → R w u = 0 := by
          intro u hu hne
          by_contra hnz
          have hRu : 0 < R w u := lt_of_le_of_ne (hstat.2.1.1 w hw u hu) (Ne.symm hnz)
          have h0_1 := hi_zero w hw u hu (mul_pos hwp hRu)
          have h0_2 := hi_zero w hw u₀ hu₀ (mul_pos hwp hRu₀)
          have hQ1 := (doobTimeReversedKernel_pos_imp_geomKernelP hp hp_odd hc hB hα
            (mem_liftFiber_iff.mp (hpol u hu)).1 (hsupp w hw u hu (mul_pos hwp hRu))).2.1
          have hQ2 := (doobTimeReversedKernel_pos_imp_geomKernelP hp hp_odd hc hB hα
            (mem_liftFiber_iff.mp (hpol u₀ hu₀)).1 (hsupp w hw u₀ hu₀ (mul_pos hwp hRu₀))).2.1
          rw [h0_1] at hQ1; rw [h0_2] at hQ2
          have hσeq : σ u = σ u₀ := hQ1.symm.trans hQ2
          have hu_eq : u = u₀ := by
            have := congrArg (· % p ^ B) hσeq
            rwa [(mem_liftFiber_iff.mp (hpol u hu)).2, (mem_liftFiber_iff.mp (hpol u₀ hu₀)).2] at this
          exact hne hu_eq
        have hRu₀_one : R w u₀ = 1 := by
          rw [← hsumR, Finset.sum_eq_single u₀ (fun u hu hne => huniq u hu hne) (fun h => absurd hu₀ h)]
        rw [Finset.sum_eq_single u₀ (fun u hu hne => by rw [huniq u hu hne, Real.negMulLog_zero])
              (fun h => absurd hu₀ h), hRu₀_one, Real.negMulLog_one, mul_zero]
    have hmax0 : maxGeomEntropy v_bar = 0 := by
      rw [hv1]; unfold maxGeomEntropy; simp
    have hlog0 : Real.log (1 - ((v_bar - 1) / v_bar) ^ d) = 0 := by
      rw [hv1, sub_self, zero_div, zero_pow (by omega), sub_zero, Real.log_one]
    rw [hH0, hmax0, hlog0]; norm_num
  · have hv_gt1 : 1 < v_bar := lt_of_le_of_ne hv_ge1 (Ne.symm hv1)
    have hv_pos : 0 < v_bar := by linarith
    set q : ℝ := (v_bar - 1) / v_bar
    have hq_pos : 0 < q := div_pos (sub_pos.mpr hv_gt1) hv_pos
    have hq_lt1 : q < 1 := (div_lt_one hv_pos).mpr (by linarith)
    have h1q_eq : 1 - q = 1 / v_bar := by dsimp only [q]; field_simp [hv_pos.ne']; ring
    have h1qd_pos : 0 < 1 - q ^ d := sub_pos.mpr (pow_lt_one₀ hq_pos.le hq_lt1 (by omega))
    have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
    have hC_pos : 0 < (1 - q) / (1 - q ^ d) := div_pos h1q_pos h1qd_pos
    have hrow : ∀ w ∈ S, 0 < η w →
        0 ≤ ∑ u ∈ S, R w u * Real.log (R w u) -
          Real.log ((1 - q) / (1 - q ^ d)) -
          Real.log q * ∑ u ∈ S, R w u * (doobStepIndex p c (B + 1) w (σ u) : ℝ) := by
      intro w hw hwp
      let b : ℕ → ℝ := fun u =>
        if 0 < doobTimeReversedKernel p c α B w (σ u)
        then ((1 - q) / (1 - q ^ d)) * q ^ (doobStepIndex p c (B + 1) w (σ u))
        else 0
      have hb_nn : ∀ u ∈ S, 0 ≤ b u := fun u _ => by
        dsimp only [b]; split_ifs
        · exact mul_nonneg hC_pos.le (pow_nonneg hq_pos.le _)
        · exact le_rfl
      have hidx_inj : Set.InjOn (fun u => doobStepIndex p c (B + 1) w (σ u))
          ((S.filter (fun u => 0 < doobTimeReversedKernel p c α B w (σ u))) : Set ℕ) := by
        intro u₁ hu₁ u₂ hu₂ heq
        have hu₁m := (Finset.mem_filter.mp hu₁).1
        have hu₂m := (Finset.mem_filter.mp hu₂).1
        have hp₁ := (Finset.mem_filter.mp hu₁).2
        have hp₂ := (Finset.mem_filter.mp hu₂).2
        have h1 := (doobTimeReversedKernel_pos_imp_geomKernelP hp hp_odd hc hB hα
          (mem_liftFiber_iff.mp (hpol u₁ hu₁m)).1 hp₁).2.1
        have h2 := (doobTimeReversedKernel_pos_imp_geomKernelP hp hp_odd hc hB hα
          (mem_liftFiber_iff.mp (hpol u₂ hu₂m)).1 hp₂).2.1
        change doobStepIndex p c (B + 1) w (σ u₁) = doobStepIndex p c (B + 1) w (σ u₂) at heq
        rw [heq] at h1
        have hσeq : σ u₁ = σ u₂ := h1.symm.trans h2
        have := congrArg (· % p ^ B) hσeq
        rwa [(mem_liftFiber_iff.mp (hpol u₁ hu₁m)).2, (mem_liftFiber_iff.mp (hpol u₂ hu₂m)).2] at this
      have hb_sum_le : ∑ u ∈ S, b u ≤ 1 := by
        set A := S.filter (fun u => 0 < doobTimeReversedKernel p c α B w (σ u))
        have heq_f : ∑ u ∈ S, b u = ∑ u ∈ A,
            ((1 - q) / (1 - q ^ d)) * q ^ (doobStepIndex p c (B + 1) w (σ u)) := by
          dsimp only [b, A]; rw [Finset.sum_filter]
        rw [heq_f, ← Finset.sum_image (f := fun i => ((1 - q) / (1 - q ^ d)) * q ^ i) hidx_inj]
        calc ∑ i ∈ A.image (fun u => doobStepIndex p c (B + 1) w (σ u)),
              ((1 - q) / (1 - q ^ d)) * q ^ i
            ≤ ∑ i ∈ Finset.range d, ((1 - q) / (1 - q ^ d)) * q ^ i := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
                  mul_nonneg hC_pos.le (pow_nonneg hq_pos.le _))
                intro i hi
                rcases Finset.mem_image.mp hi with ⟨u, hu, rfl⟩
                exact Finset.mem_range.mpr
                  (doobTimeReversedKernel_pos_imp_geomKernelP hp hp_odd hc hB hα
                    (mem_liftFiber_iff.mp (hpol u (Finset.mem_filter.mp hu).1)).1
                    (Finset.mem_filter.mp hu).2).1
          _ = ((1 - q) / (1 - q ^ d)) * ((q ^ d - 1) / (q - 1)) := by
                rw [← Finset.mul_sum, geom_sum_eq hq_lt1.ne]
          _ = 1 := by field_simp [h1q_pos.ne', h1qd_pos.ne', (show q - 1 ≠ 0 by linarith)]; ring
      have hkl := sum_mul_log_div_ge_sub S (fun u => R w u) b
        (fun u hu => hstat.2.1.1 w hw u hu) hb_nn
        (fun u hu hRu => by
          have hQp := hsupp w hw u hu (mul_pos hwp hRu)
          dsimp only [b]; rw [ite_eq_left hQp]; exact mul_pos hC_pos (pow_pos hq_pos _))
      have hsumR := hstat.2.1.2 w hw hwp
      have hexp : ∑ u ∈ S, R w u * Real.log (R w u / b u) =
          ∑ u ∈ S, R w u * Real.log (R w u) -
            Real.log ((1 - q) / (1 - q ^ d)) -
            Real.log q * ∑ u ∈ S, R w u * (doobStepIndex p c (B + 1) w (σ u) : ℝ) := by
        have ht : ∀ u ∈ S, R w u * Real.log (R w u / b u) =
            R w u * Real.log (R w u) - R w u * Real.log ((1 - q) / (1 - q ^ d)) -
              Real.log q * (R w u * (doobStepIndex p c (B + 1) w (σ u) : ℝ)) := by
          intro u hu
          by_cases hR0 : R w u = 0
          · simp [hR0]
          · have hRu : 0 < R w u := lt_of_le_of_ne (hstat.2.1.1 w hw u hu) (Ne.symm hR0)
            have hQp := hsupp w hw u hu (mul_pos hwp hRu)
            have hbu : b u = ((1 - q) / (1 - q ^ d)) * q ^ (doobStepIndex p c (B + 1) w (σ u)) := by
              dsimp only [b]; exact ite_eq_left hQp
            rw [hbu, Real.log_div hRu.ne' (mul_pos hC_pos (pow_pos hq_pos _)).ne',
                Real.log_mul hC_pos.ne' (pow_pos hq_pos _).ne', Real.log_pow]
            ring
        rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
            ← Finset.sum_mul, ← Finset.mul_sum, hsumR, one_mul]
      linarith
    have hagg : 0 ≤ ∑ w ∈ S, η w * (∑ u ∈ S, R w u * Real.log (R w u) -
          Real.log ((1 - q) / (1 - q ^ d)) -
          Real.log q * ∑ u ∈ S, R w u * (doobStepIndex p c (B + 1) w (σ u) : ℝ)) :=
      Finset.sum_nonneg fun w hw => by
        by_cases h0 : η w = 0
        · rw [h0, zero_mul]
        · exact mul_nonneg (hstat.1.1 w hw) (hrow w hw (lt_of_le_of_ne (hstat.1.1 w hw) (Ne.symm h0)))
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hstat.1.2, one_mul] at hagg
    have hH_eq : ∑ w ∈ S, η w * ∑ u ∈ S, R w u * Real.log (R w u) = -chainEntropyRate S η R := by
      unfold chainEntropyRate; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← mul_neg]; congr 1; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by unfold Real.negMulLog; ring
    have hI_eq : ∑ w ∈ S, η w * (Real.log q * ∑ u ∈ S, R w u * (doobStepIndex p c (B + 1) w (σ u) : ℝ)) =
        Real.log q * chainMeanStepIndex p B c σ η R := by
      unfold chainMeanStepIndex; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hH_eq, hI_eq] at hagg
    have hmean_sub : chainMeanStepIndex p B c σ η R = v_bar - 1 := by unfold v_bar chainMeanVal; ring
    rw [hmean_sub, Real.log_div h1q_pos.ne' h1qd_pos.ne', h1q_eq, one_div, Real.log_inv] at hagg
    have hlogq : Real.log q = Real.log (v_bar - 1) - Real.log v_bar :=
      Real.log_div (sub_pos.mpr hv_gt1).ne' hv_pos.ne'
    rw [hlogq] at hagg
    have hbound1 : chainEntropyRate S η R ≤ maxGeomEntropy v_bar + Real.log (1 - q ^ d) := by
      unfold maxGeomEntropy; linarith
    have hlog_neg : Real.log (1 - q ^ d) ≤ 0 :=
      Real.log_nonpos h1qd_pos.le (by linarith [pow_pos hq_pos d])
    exact ⟨hbound1, by linarith⟩

/-- Algebraic binary Pinsker inequality `2 (x - y)^2 ≤ KL(Bern(x) || Bern(y))` via `#663`'s
`mul_log_sub_add_one_pinsker_aux` and the harmonic-mean inequality (zero calculus). -/
lemma binary_kl_ge_two_mul_sq {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 < y) (hy1 : y < 1) :
    2 * (x - y) ^ 2 ≤
      x * Real.log (x / y) + (1 - x) * Real.log ((1 - x) / (1 - y)) := by
  have h1y_pos : 0 < 1 - y := sub_pos.mpr hy1
  have h1x_nn : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hterm : ∀ u w : ℝ, 0 ≤ u → 0 < w →
      3 * (u - w) ^ 2 / (2 * u + 4 * w) ≤ u * Real.log (u / w) - u + w := by
    intro u w hu hw
    have haux := mul_log_sub_add_one_pinsker_aux (div_nonneg hu hw.le)
    have hden_pos : 0 < 2 * u + 4 * w := by linarith
    have hmul := mul_le_mul_of_nonneg_left haux hw.le
    have h1 : w * (3 * (u / w - 1) ^ 2) = 3 * (u - w) ^ 2 / w := by field_simp [hw.ne']
    have h2 : w * ((2 * (u / w) + 4) * (u / w * Real.log (u / w) - u / w + 1)) =
        (2 * u + 4 * w) / w * (u * Real.log (u / w) - u + w) := by field_simp [hw.ne']
    rw [h1, h2] at hmul
    have hdiv := div_le_div_of_nonneg_right hmul (div_pos hden_pos hw).le
    have hlhs : 3 * (u - w) ^ 2 / w / ((2 * u + 4 * w) / w) = 3 * (u - w) ^ 2 / (2 * u + 4 * w) := by
      field_simp [hw.ne', hden_pos.ne']
    have hrhs : (2 * u + 4 * w) / w * (u * Real.log (u / w) - u + w) / ((2 * u + 4 * w) / w) =
        u * Real.log (u / w) - u + w := by field_simp [hw.ne', hden_pos.ne']
    rwa [hlhs, hrhs] at hdiv
  have ht1 := hterm x y hx0 hy0
  have ht2 := hterm (1 - x) (1 - y) h1x_nn h1y_pos
  have ha_pos : 0 < 2 * x + 4 * y := by linarith
  have hb_pos : 0 < 2 * (1 - x) + 4 * (1 - y) := by linarith
  have hhm : (2 / 3 : ℝ) ≤ 1 / (2 * x + 4 * y) + 1 / (2 * (1 - x) + 4 * (1 - y)) := by
    have hsum6 : (2 * x + 4 * y) + (2 * (1 - x) + 4 * (1 - y)) = 6 := by ring
    have hsq : 0 ≤ ((2 * x + 4 * y) - (2 * (1 - x) + 4 * (1 - y))) ^ 2 := sq_nonneg _
    field_simp [ha_pos.ne', hb_pos.ne']; nlinarith
  have hmul := mul_le_mul_of_nonneg_left hhm (by positivity : 0 ≤ 3 * (x - y) ^ 2)
  have hcomb : 3 * (x - y) ^ 2 / (2 * x + 4 * y) +
      3 * ((1 - x) - (1 - y)) ^ 2 / (2 * (1 - x) + 4 * (1 - y)) =
      3 * (x - y) ^ 2 * (1 / (2 * x + 4 * y) + 1 / (2 * (1 - x) + 4 * (1 - y))) := by ring
  linarith

/-- **Theorem 4b (`valuationTiltKL_nonneg_and_pinsker`):**
Exact binary-KL identity and Pinsker lower floor `2 v (1/v - (1 - 2^{-α}))^2 ≤ φ_α(v)` for all
`α > 0` and `1 ≤ v`. -/
theorem valuationTiltKL_nonneg_and_pinsker {α v : ℝ} (hα : 0 < α) (hv : 1 ≤ v) :
    2 * v * (1 / v - (1 - (2 : ℝ) ^ (-α))) ^ 2 ≤ valuationTiltKL α v ∧
    0 ≤ valuationTiltKL α v := by
  have hv_pos : 0 < v := by linarith
  have h2a_gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ α := by linarith
  set r : ℝ := (2 : ℝ) ^ (-α)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  have hkl_eq : valuationTiltKL α v =
      v * ((1 / v) * Real.log ((1 / v) / (1 - r)) +
        (1 - 1 / v) * Real.log ((1 - 1 / v) / r)) := by
    have hlog_1r : Real.log (1 - r) = Real.log ((2 : ℝ) ^ α - 1) - α * Real.log 2 := by
      have heq : 1 - r = ((2 : ℝ) ^ α - 1) / (2 : ℝ) ^ α := by
        dsimp only [r]; rw [Real.rpow_neg (by norm_num)]; field_simp [h2a_pos.ne']
      rw [heq, Real.log_div (sub_pos.mpr h2a_gt1).ne' h2a_pos.ne', Real.log_rpow (by norm_num)]
    have hlog_r : Real.log r = -(α * Real.log 2) := by
      dsimp only [r]; rw [Real.log_rpow (by norm_num)]; ring
    unfold valuationTiltKL maxGeomEntropy
    by_cases hv1 : v = 1
    · rw [hv1]; simp [hlog_1r]
    · have hv_gt1 : 1 < v := lt_of_le_of_ne hv (Ne.symm hv1)
      have hv1_pos : 0 < v - 1 := sub_pos.mpr hv_gt1
      have h1v : 1 - 1 / v = (v - 1) / v := by field_simp [hv_pos.ne']
      rw [h1v, Real.log_div (div_pos one_pos hv_pos).ne' h1r_pos.ne',
          Real.log_div hv1_pos.ne' hv_pos.ne' |> fun _ =>
            Real.log_div (div_pos hv1_pos hv_pos).ne' hr_pos.ne',
          Real.log_div one_pos.ne' hv_pos.ne', Real.log_one,
          Real.log_div hv1_pos.ne' hv_pos.ne', hlog_1r, hlog_r]
      field_simp [hv_pos.ne']; ring
  have hpin := binary_kl_ge_two_mul_sq (x := 1 / v) (y := 1 - r)
    (div_nonneg zero_le_one hv_pos.le) ((div_le_one hv_pos).mpr hv) h1r_pos (by linarith)
  rw [show 1 - (1 - r) = r by ring] at hpin
  have hmul := mul_le_mul_of_nonneg_left hpin hv_pos.le
  rw [← hkl_eq] at hmul
  have hbound : 2 * v * (1 / v - (1 - r)) ^ 2 ≤ valuationTiltKL α v := by linarith
  exact ⟨hbound, le_trans (by positivity) hbound⟩

/-- **Theorem 4c (`bellman_doob_twisted_two_term_nonneg_split`):**
Exact non-negative decomposition of `log(p / ρ) - log(1 - 2^{-d_{B+1} α})` at `(tmu, tQ)`. -/
theorem bellman_doob_twisted_two_term_nonneg_split {p B : ℕ} {c : ℤ} {α μ : ℝ}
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
    let v_bar := chainMeanVal p B c σ tmu tQ
    let H_rate := chainEntropyRate S tmu tQ
    let d := twoOrderP p (B + 1)
    Real.log ((p : ℝ) / (μ / kirchhoffLamP p α)) -
        Real.log (1 - (2 : ℝ) ^ (-(d : ℝ) * α)) =
      (maxGeomEntropy v_bar - H_rate) + valuationTiltKL α v_bar ∧
    0 ≤ maxGeomEntropy v_bar + Real.log (1 - ((v_bar - 1) / v_bar) ^ d) - H_rate ∧
    0 ≤ maxGeomEntropy v_bar - H_rate ∧
    2 * v_bar * (1 / v_bar - (1 - (2 : ℝ) ^ (-α))) ^ 2 ≤ valuationTiltKL α v_bar := by
  intro S tmu tQ v_bar H_rate d
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h2a_gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hstat_t := doobTwisted_chain_stationary hp hp_odd hc hB hα he hposB hopt hbi
  have hsupp_Q : ∀ w ∈ S, ∀ u ∈ S,
      0 < tmu w * tQ w u → 0 < doobTimeReversedKernel p c α B w (σ u) := by
    intro w hw u _ hpos
    have htQ_pos : 0 < tQ w u := pos_of_mul_pos_right hpos (hstat_t.1.1 w hw)
    by_contra hle; push Not at hle
    have hqz := le_antisymm hle (doobTimeReversedKernel_nonneg hp hα)
    unfold tQ doobTwistedRevKernel at htQ_pos; split_ifs at htQ_pos <;> simp [hqz] at htQ_pos
  have hfe := bellman_doob_twisted_exact_free_energy_identity hp hp_odd hc hB hα he hposB hopt hbi
  have hent := chainEntropyRate_le_finite_maxGeomEntropy hp hp_odd hc hB hα hopt.1 hstat_t hsupp_Q
  have hpin := (valuationTiltKL_nonneg_and_pinsker hα (one_le_chainMeanVal (c := c) (σ := σ) hstat_t)).1
  have hlog_lhs : Real.log ((p : ℝ) / (μ / kirchhoffLamP p α)) =
      α * Real.log (p : ℝ) - Real.log ((2 : ℝ) ^ α - 1) - Real.log μ := by
    rw [Real.log_div hp_pos.ne' (div_pos he.1 hlam_pos).ne', Real.log_div he.1.ne' hlam_pos.ne']
    unfold kirchhoffLamP
    rw [Real.log_div (Real.rpow_pos_of_pos hp_pos _).ne' (sub_pos.mpr h2a_gt1).ne',
        Real.log_rpow hp_pos]
    ring
  refine ⟨?_, by linarith [hent.1], by linarith [hent.2], hpin⟩
  unfold valuationTiltKL; linarith

/-- **Theorem 4d (`chainWrappedLiftProb_le_markov`):**
Markov decay ceiling on wrapped lifts from `#666`'s `B`-step data-processing ceiling. -/
theorem chainWrappedLiftProb_le_markov {p B : ℕ} {c : ℤ} {α μ : ℝ}
    {σ : ℕ → ℕ} {v ν : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α)
    (he : IsExactBellmanEigenpair p c B α μ v)
    (hposB : ∀ r ∈ coprimeModP p (B + 1), 0 < statSyracuseDensity p c α B r)
    (hopt : IsOptimalBellmanPolicy p B c α μ v σ)
    (hbi : IsPolicyBiEigenpair p B c α μ σ ν) :
    let tmu := doobTwistedMeasure p B ν v
    let tQ := doobTwistedRevKernel p B c α μ σ ν
    chainWrappedLiftProb p B c σ tmu tQ ≤
      Real.log ((p : ℝ) / (μ / kirchhoffLamP p α)) /
        ((twoOrderP p B : ℝ) * α * Real.log 2) := by
  intro tmu tQ
  set S := coprimeModP p B
  set dB := twoOrderP p B
  have hstat_t := doobTwisted_chain_stationary hp hp_odd hc hB hα he hposB hopt hbi
  have hdp := bellman_doob_twisted_kl_data_processing_ceiling hp hp_odd hc hB hα he hposB hopt hbi
  have hkl_nn : 0 ≤ stateDistKL S tmu
      (fun u => statSyracuseDensity p c α (B - 1) u / (S.card : ℝ)) := by
    have hsub := sum_mul_log_div_ge_sub S tmu
      (fun u => statSyracuseDensity p c α (B - 1) u / (S.card : ℝ))
      hstat_t.1.1
      (fun u hu => div_nonneg (statSyracuseDensity_nonneg_on hp hα
        (by rwa [show 1 + (B - 1) = B by omega])) (by positivity))
      (fun u hu hmu_pos => by
        have hpos_u := statSyracuseDensity_prev_pos_of_succ_pos hp hp_odd hc hB hα hposB hu
        have hcpos : (0 : ℝ) < (S.card : ℝ) := by
          exact_mod_cast (coprimeModP_nonempty hp hB).card_pos
        exact div_pos hpos_u hcpos)
    have hsum_pi : ∑ u ∈ S, statSyracuseDensity p c α (B - 1) u / (S.card : ℝ) = 1 := by
      rw [← Finset.sum_div]
      simpa [show 1 + (B - 1) = B by omega] using
        statSyracuseDensity_mean_eq_one hp hp_odd hc hα (B - 1)
    rw [hstat_t.1.2, hsum_pi, sub_self] at hsub
    exact hsub
  have hfib_le : ∑ w ∈ S, ∑ u ∈ S,
        (tmu w * tQ w u) * Real.log (1 / policyFiberShare p c α B σ w u) ≤
      Real.log ((p : ℝ) / (μ / kirchhoffLamP p α)) := by
    have hB_nn : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
    dsimp only at hdp; nlinarith
  have hmarkov : ((dB : ℝ) * α * Real.log 2) * chainWrappedLiftProb p B c σ tmu tQ ≤
      ∑ w ∈ S, ∑ u ∈ S, (tmu w * tQ w u) * Real.log (1 / policyFiberShare p c α B σ w u) := by
    unfold chainWrappedLiftProb
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    by_cases h0 : tmu w * tQ w u = 0
    · split_ifs <;> simp [h0]
    · have hp_t : 0 < tmu w * tQ w u :=
        lt_of_le_of_ne (mul_nonneg (hstat_t.1.1 w hw) (hstat_t.2.1.1 w hw u hu)) (Ne.symm h0)
      have hQ_pos : 0 < doobTimeReversedKernel p c α B w (σ u) := by
        have htQ_pos : 0 < tQ w u := pos_of_mul_pos_right hp_t (hstat_t.1.1 w hw)
        by_contra hle; push Not at hle
        have hqz := le_antisymm hle (doobTimeReversedKernel_nonneg hp hα)
        unfold tQ doobTwistedRevKernel at htQ_pos; split_ifs at htQ_pos <;> simp [hqz] at htQ_pos
      have hM_pos : 0 < doobRevProjKernel p c α B w u :=
        lt_of_lt_of_le hQ_pos
          (Finset.single_le_sum (fun _ _ => doobTimeReversedKernel_nonneg hp hα) (hopt.1 u hu))
      have hth_bd := policyFiberShare_nonneg_and_le_one (c := c) (α := α) (w := w) hp hα hopt.1 hu
      have hth_pos : 0 < policyFiberShare p c α B σ w u := by
        unfold policyFiberShare; rw [ite_eq_right hM_pos.ne']; exact div_pos hQ_pos hM_pos
      split_ifs with hwrap
      · have hfl := wrapped_lift_neg_log_fiberShare_ge hp hp_odd hc hB hα hopt.1 hu hQ_pos hwrap
        nlinarith
      · rw [mul_zero]
        exact mul_nonneg hp_t.le (Real.log_nonneg ((one_le_div hth_pos).mpr hth_bd.2))
  have hden_pos : 0 < (dB : ℝ) * α * Real.log 2 := by
    have hd_pos : (0 : ℝ) < (dB : ℝ) := by exact_mod_cast twoOrderP_pos hp hp_odd hB
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  exact (le_div_iff₀' hden_pos).mpr (hmarkov.trans hfib_le)

end

end CollatzAnalytic.KrasikovDoobThermodynamicFreeEnergyBase

-- APAF Bioinformatics | KrasikovDoobThermodynamicFreeEnergyBase.lean | Approved | 2026-12-25
