/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovDoobThermodynamicFreeEnergyBase
import CollatzAnalytic.KrasikovHenselAndPositivityBase

/-!
# Truncated-Geometric Kernel Laws & Thermodynamic Free-Energy Core (`#667`)

Principal Wall 3 Milestone `#667` module containing Theorem 5 (sharp Foil-2 dichotomy at `α = 1`
separating `p = 3` from every odd prime `p ≥ 5` via exact row entropy `H(M_B^{rev})`, `O(3^{-B})`
wrapped-lift decay, and the `log p + log(40 / 39)` free-energy excess floor) and principal
declaration `krasikov_doob_geometric_kernel_and_thermodynamic_free_energy_core`
(`collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.KrasikovDoobGeometricKernelAndThermodynamicFreeEnergyCore

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovHenselAndPositivityBase
open CollatzAnalytic.KrasikovMultiplicativeConvolutionBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovOperatorL2SandwichAndDoobKLConvergenceCore
open CollatzAnalytic.KrasikovDoobTowerNilpotencyBase
open CollatzAnalytic.KrasikovDoobPolicyReversedKLBase
open CollatzAnalytic.KrasikovDoobTowerNilpotencyAndPolicyKLCore
open CollatzAnalytic.KrasikovDoobAdjointRevProjBase
open CollatzAnalytic.KrasikovDoobDonskerVaradhanBase
open CollatzAnalytic.KrasikovDoobAdjointDonskerVaradhanAndFiberSummabilityCore
open CollatzAnalytic.KrasikovDoobGeometricKernelBase
open CollatzAnalytic.KrasikovDoobThermodynamicFreeEnergyBase

/-! ## 1. Elementary Helpers: `twoOrderP 3 B`, `geomInfEntropy 1`, & `d / 2^d` Decay -/

lemma twoOrderP_three_eq {B : ℕ} (hB : 1 ≤ B) :
    twoOrderP 3 B = 2 * 3 ^ (B - 1) := by
  have hord9 : orderOf (2 : ZMod (3 ^ 2)) = 3 * (3 - 1) := by
    have hdvd : orderOf (2 : ZMod (3 ^ 2)) ∣ 6 :=
      orderOf_dvd_of_pow_eq_one (by decide : (2 : ZMod (3 ^ 2)) ^ 6 = 1)
    have hpos : 0 < orderOf (2 : ZMod (3 ^ 2)) := Nat.pos_of_dvd_of_pos hdvd (by decide)
    have hle6 : orderOf (2 : ZMod (3 ^ 2)) ≤ 6 := Nat.le_of_dvd (by decide) hdvd
    have hne1 : orderOf (2 : ZMod (3 ^ 2)) ≠ 1 := fun h => by
      have hp := pow_orderOf_eq_one (2 : ZMod (3 ^ 2)); rw [h] at hp; revert hp; decide
    have hne2 : orderOf (2 : ZMod (3 ^ 2)) ≠ 2 := fun h => by
      have hp := pow_orderOf_eq_one (2 : ZMod (3 ^ 2)); rw [h] at hp; revert hp; decide
    have hne3 : orderOf (2 : ZMod (3 ^ 2)) ≠ 3 := fun h => by
      have hp := pow_orderOf_eq_one (2 : ZMod (3 ^ 2)); rw [h] at hp; revert hp; decide
    have hcases : orderOf (2 : ZMod (3 ^ 2)) = 6 := by
      interval_cases orderOf (2 : ZMod (3 ^ 2))
      · exact absurd rfl hne1
      · exact absurd rfl hne2
      · exact absurd rfl hne3
      · exfalso; revert hdvd; decide
      · exfalso; revert hdvd; decide
      · rfl
    omega
  unfold twoOrderP
  rw [orderOf_two_mod_p_pow_eq_totient_of_sq (p := 3) (by decide) (by decide) hord9 B hB,
      Nat.totient_prime_pow (by decide : Nat.Prime 3) (by omega : 0 < B)]
  ring

lemma geomInfEntropy_one_eq : geomInfEntropy 1 = 2 * Real.log 2 := by
  unfold geomInfEntropy
  have h2m1 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
  rw [h2m1, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_mul,
      show (1 / 2 : ℝ) * Real.log 2 / (1 / 2) = Real.log 2 by ring,
      one_div, Real.log_inv]
  ring

private lemma nat_div_two_pow_le_six (d : ℕ) (hd : 6 ≤ d) :
    (d : ℝ) / (2 : ℝ) ^ d ≤ 3 / 32 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  induction m with
  | zero => norm_num
  | succ m ih =>
      have hstep : ((6 + (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (6 + (m + 1)) ≤
          ((6 + m : ℕ) : ℝ) / (2 : ℝ) ^ (6 + m) := by
        rw [show 6 + (m + 1) = (6 + m) + 1 by omega, pow_succ]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (6 + m) := pow_pos (by norm_num) _
        rw [div_le_div_iff₀ (mul_pos hpos (by norm_num)) hpos]
        push_cast; nlinarith
      exact hstep.trans (ih (by omega))

private lemma p3_entropy_floor_numeric :
    Real.log 3 < (40 / 21 : ℝ) * Real.log 2 + Real.log (63 / 64 : ℝ) := by
  have h21 : (21 : ℝ) * Real.log 3 <
      (21 : ℝ) * ((40 / 21 : ℝ) * Real.log 2 + Real.log (63 / 64 : ℝ)) := by
    have hl : (21 : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ (21 : ℕ)) := by
      rw [Real.log_pow]; norm_num
    have hr : (21 : ℝ) * ((40 / 21 : ℝ) * Real.log 2 + Real.log (63 / 64 : ℝ)) =
        Real.log ((2 : ℝ) ^ (40 : ℕ) * (63 / 64 : ℝ) ^ (21 : ℕ)) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [hl, hr]
    exact Real.log_lt_log (by positivity) (by norm_num)
  linarith

/-! ## 2. Theorem 5: Sharp `p = 3` vs. `∀ p ≥ 5` Foil-2 Dichotomy at `α = 1` -/

/-- **Theorem 5 (`p3_vs_pge5_alpha1_geometric_entropy_and_free_energy_dichotomy`):**
Sharp Foil-2 dichotomy at `α = 1` separating `p = 3` (`H(M_B^{rev}) > log 3` for `B ≥ 2` and
`O(3^{-B})` wrapped-lift decay) from every odd prime `p ≥ 5` (`H(M_B^{rev}) < 2 log 2 < log p`
for `B ≥ 1` and free-energy excess floor `log p + log(40 / 39)` for `B ≥ 2`). -/
theorem p3_vs_pge5_alpha1_geometric_entropy_and_free_energy_dichotomy :
    (∀ {c : ℤ} {B w : ℕ}, ¬ ((3 : ℤ) ∣ c) → 2 ≤ B →
      Real.log 3 < doobRevProjRowEntropy 3 c 1 B w) ∧
    (∀ {c : ℤ} {B : ℕ} {μ : ℝ} {σ : ℕ → ℕ} {v ν : ℕ → ℝ},
      ¬ ((3 : ℤ) ∣ c) → 1 ≤ B →
      IsExactBellmanEigenpair 3 c B 1 μ v →
      IsOptimalBellmanPolicy 3 B c 1 μ v σ →
      IsPolicyBiEigenpair 3 B c 1 μ σ ν →
      chainWrappedLiftProb 3 B c σ (doobTwistedMeasure 3 B ν v)
          (doobTwistedRevKernel 3 B c 1 μ σ ν) ≤
        Real.log ((3 : ℝ) / μ) / (2 * (3 : ℝ) ^ (B - 1) * Real.log 2)) ∧
    (∀ {p B w : ℕ} {c : ℤ}, p.Prime → 5 ≤ p → ¬ ((p : ℤ) ∣ c) → 1 ≤ B →
      doobRevProjRowEntropy p c 1 B w < 2 * Real.log 2 ∧
      2 * Real.log 2 < Real.log (p : ℝ)) ∧
    (∀ {p B : ℕ} {c : ℤ} {μ : ℝ} {σ : ℕ → ℕ} {v ν η : ℕ → ℝ} {R : ℕ → ℕ → ℝ},
      p.Prime → 5 ≤ p → ¬ ((p : ℤ) ∣ c) → 2 ≤ B →
      IsExactBellmanEigenpair p c B 1 μ v →
      IsLiftPolicy p B σ →
      (∀ w ∈ coprimeModP p B, 0 < ν w) →
      (∀ w ∈ coprimeModP p B,
        ∑ u ∈ coprimeModP p B, (p : ℝ) * doobTimeReversedKernel p c 1 B w (σ u) * ν u ≤
          (μ / kirchhoffLamP p 1) * ν w) →
      IsRevChainStationary (coprimeModP p B) η R →
      (∀ w ∈ coprimeModP p B, ∀ u ∈ coprimeModP p B,
        0 < η w * R w u → 0 < doobTimeReversedKernel p c 1 B w (σ u)) →
      Real.log (p : ℝ) + Real.log (40 / 39 : ℝ) ≤
        (maxGeomEntropy (chainMeanVal p B c σ η R) - chainEntropyRate (coprimeModP p B) η R) +
          valuationTiltKL 1 (chainMeanVal p B c σ η R)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c B w hc hB
    rw [doobRevProjRowEntropy_eq_geomKernelEntropy (by decide) (by decide) hc (by omega) one_pos,
        geomKernelEntropy_closed_form (by decide) (by decide) (by omega) one_pos,
        geomInfEntropy_one_eq]
    set d := twoOrderP 3 B
    have hd_eq : d = 2 * 3 ^ (B - 1) := twoOrderP_three_eq (by omega)
    have hd_ge6 : 6 ≤ d := by
      rw [hd_eq]
      have h3 : 3 ≤ 3 ^ (B - 1) := by
        simpa [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ B - 1)
      omega
    have hx_eq : (2 : ℝ) ^ (-(d : ℝ) * 1) = 1 / (2 : ℝ) ^ d := by
      rw [mul_one, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
    rw [hx_eq, one_mul]
    have hx_le : 1 / (2 : ℝ) ^ d ≤ 1 / 64 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have : (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
      rw [this]; exact pow_le_pow_right₀ (by norm_num) hd_ge6
    have h1x_ge : (63 / 64 : ℝ) ≤ 1 - 1 / (2 : ℝ) ^ d := by linarith
    have hlog_ge : Real.log (63 / 64 : ℝ) ≤ Real.log (1 - 1 / (2 : ℝ) ^ d) :=
      Real.log_le_log (by norm_num) h1x_ge
    have htail_le : (d : ℝ) * (1 / (2 : ℝ) ^ d) / (1 - 1 / (2 : ℝ) ^ d) ≤ 2 / 21 := by
      have hnum : (d : ℝ) * (1 / (2 : ℝ) ^ d) ≤ 3 / 32 := by
        rw [mul_one_div]; exact nat_div_two_pow_le_six d hd_ge6
      have hdiv := div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 63 / 64) h1x_ge
      norm_num at hdiv; simpa [one_div] using hdiv
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hmul_le : ((d : ℝ) * (1 / (2 : ℝ) ^ d) / (1 - 1 / (2 : ℝ) ^ d)) * Real.log 2 ≤
        (2 / 21 : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right htail_le hlog2_pos.le
    linarith [p3_entropy_floor_numeric]
  · intro c B μ σ v ν hc hB he hopt hbi
    have hposB : ∀ r ∈ coprimeModP 3 (B + 1), 0 < statSyracuseDensity 3 c 1 B r :=
      fun r hr => statSyracuseDensity_three_one_pos hc (by simpa [add_comm] using hr)
    have hmk := chainWrappedLiftProb_le_markov (p := 3) (B := B) (c := c) (α := 1) (μ := μ)
      (by decide) (by decide) hc hB one_pos he hposB hopt hbi
    have hlam1 : kirchhoffLamP 3 1 = 1 := by unfold kirchhoffLamP; norm_num
    have hd_cast : ((twoOrderP 3 B : ℕ) : ℝ) = 2 * (3 : ℝ) ^ (B - 1) := by
      rw [twoOrderP_three_eq hB]; push_cast; ring
    rw [hlam1, div_one, hd_cast, mul_one] at hmk
    exact hmk
  · intro p B w c hp hp5 hc hB
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd <;> omega
    constructor
    · rw [doobRevProjRowEntropy_eq_geomKernelEntropy hp hp_odd hc hB one_pos, ← geomInfEntropy_one_eq]
      exact geomKernelEntropy_lt_geomInfEntropy hp hp_odd hB one_pos
    · have hl : 2 * Real.log 2 = Real.log (4 : ℝ) := by
        have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [this, Real.log_pow]; norm_num
      rw [hl]
      exact Real.log_lt_log (by norm_num) (by exact_mod_cast (by omega : 4 < p))
  · intro p B c μ σ v ν η R hp hp5 hc hB he hpol hν_pos hsup hstat hsupp
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd <;> omega
    have hlam1 : kirchhoffLamP p 1 = 1 := by unfold kirchhoffLamP; norm_num
    have hdv := (p3_vs_pge5_alpha1_dv_and_policy_section_dichotomy.2.2 hp hp5 hc hB he hν_pos hsup).1 hstat hsupp
    have hfe := chainStepKL_eq_thermodynamic_free_energy_defect hp hp_odd hc (by omega) one_pos hpol hstat hsupp
    have h1q_half : 1 - (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
    have h1qd_lt1 : 1 - (2 : ℝ) ^ (-(twoOrderP p (B + 1) : ℝ) * 1) < 1 := by
      linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(twoOrderP p (B + 1) : ℝ) * 1)]
    have h1qd_pos : 0 < 1 - (2 : ℝ) ^ (-(twoOrderP p (B + 1) : ℝ) * 1) := by
      rw [rpow_neg_nat_mul_eq_pow]
      exact sub_pos.mpr (pow_lt_one₀ (Real.rpow_pos_of_pos (by norm_num) _).le
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
        (by have := twoOrderP_pos hp hp_odd (p := p) (k := B + 1) (by omega); omega))
    have hlog_neg : Real.log (1 - (2 : ℝ) ^ (-(twoOrderP p (B + 1) : ℝ) * 1)) < 0 :=
      Real.log_neg h1qd_pos h1qd_lt1
    have hlog_div : Real.log ((1 - (2 : ℝ) ^ (-(twoOrderP p (B + 1) : ℝ) * 1)) / (1 - (2 : ℝ) ^ (-(1 : ℝ)))) =
        Real.log (1 - (2 : ℝ) ^ (-(twoOrderP p (B + 1) : ℝ) * 1)) + Real.log 2 := by
      rw [h1q_half, Real.log_div h1qd_pos.ne' (by norm_num), one_div, Real.log_inv]
      ring
    have hlog_two_m1 : Real.log ((2 : ℝ) ^ (1 : ℝ) - 1) = 0 := by norm_num
    unfold valuationTiltKL chainMeanVal
    rw [hlog_two_m1, sub_zero]
    rw [hlog_div] at hfe
    linarith

/-! ## 3. Principal Declaration `#667` -/

/-- **Principal Declaration `#667` (`krasikov_doob_geometric_kernel_and_thermodynamic_free_energy_core`):**
Bundles exact truncated-geometric kernel formulas for `Q_B`, `M_B^{rev}`, and `θ_σ` (including
dead cosets and Wieferich primes), closed-form row entropy `H(M_B^{rev}) < H_∞(α)`, the exact
KL-to-thermodynamic-free-energy identity, the zero-gap variational pressure principle at
`(tmu, tQ)`, the finite-`d_{B+1}` geometric entropy ceiling, algebraic binary-KL Pinsker floor
on `φ_α(v)`, exact two-term non-negative split, wrapped-lift Markov decay, and the sharp
`p = 3` vs. `∀ p ≥ 5` Foil-2 dichotomy at `α = 1` (`collatz_conjecture_closed = false`). -/
theorem krasikov_doob_geometric_kernel_and_thermodynamic_free_energy_core :
    (∀ {p B w r : ℕ} {c : ℤ} {α : ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 0 < α → r ∈ coprimeModP p (B + 1) →
      doobTimeReversedKernel p c α B w r =
        if ∃ i < twoOrderP p (B + 1), div2PowP p (B + 1) i (oddChildModP p c (B + 1) w) = r
        then geomKernelP p (B + 1) α (doobStepIndex p c (B + 1) w r)
        else 0) ∧
    (∀ {p B w u : ℕ} {c : ℤ} {α : ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 0 < α → u ∈ coprimeModP p B →
      doobRevProjKernel p c α B w u =
        ∑ j ∈ Finset.range (twoOrderP p B),
          if div2PowP p B j (oddChildModP p c (B + 1) w % p ^ B) = u
          then geomKernelP p B α j else 0) ∧
    (∀ {p B w : ℕ} {c : ℤ} {α : ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 0 < α →
      doobRevProjRowEntropy p c α B w = geomKernelEntropy p B α ∧
      geomKernelEntropy p B α < geomInfEntropy α) ∧
    (∀ {p B : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ} {v ν : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 0 < α →
      IsExactBellmanEigenpair p c B α μ v →
      (∀ r ∈ coprimeModP p (B + 1), 0 < statSyracuseDensity p c α B r) →
      IsOptimalBellmanPolicy p B c α μ v σ →
      IsPolicyBiEigenpair p B c α μ σ ν →
      let tmu := doobTwistedMeasure p B ν v
      let tQ := doobTwistedRevKernel p B c α μ σ ν
      let v_bar := chainMeanVal p B c σ tmu tQ
      let H_rate := chainEntropyRate (coprimeModP p B) tmu tQ
      Real.log μ + Real.log (1 - (2 : ℝ) ^ (-(twoOrderP p (B + 1) : ℝ) * α)) =
        α * (Real.log (p : ℝ) - v_bar * Real.log 2) + H_rate ∧
      0 ≤ maxGeomEntropy v_bar +
        Real.log (1 - ((v_bar - 1) / v_bar) ^ (twoOrderP p (B + 1))) - H_rate ∧
      2 * v_bar * (1 / v_bar - (1 - (2 : ℝ) ^ (-α))) ^ 2 ≤ valuationTiltKL α v_bar ∧
      chainWrappedLiftProb p B c σ tmu tQ ≤
        Real.log ((p : ℝ) / (μ / kirchhoffLamP p α)) /
          ((twoOrderP p B : ℝ) * α * Real.log 2)) ∧
    (∀ {c : ℤ} {B w : ℕ}, ¬ ((3 : ℤ) ∣ c) → 2 ≤ B →
      Real.log 3 < doobRevProjRowEntropy 3 c 1 B w) ∧
    (∀ {p B w : ℕ} {c : ℤ}, p.Prime → 5 ≤ p → ¬ ((p : ℤ) ∣ c) → 1 ≤ B →
      doobRevProjRowEntropy p c 1 B w < 2 * Real.log 2 ∧
      2 * Real.log 2 < Real.log (p : ℝ)) :=
  ⟨fun hp ho hc hB hα hr => doobTimeReversedKernel_eq_geomKernelP hp ho hc hB hα hr,
   fun hp ho hc hB hα hu => doobRevProjKernel_eq_geomKernelP hp ho hc hB hα hu,
   fun hp ho hc hB hα =>
     ⟨doobRevProjRowEntropy_eq_geomKernelEntropy hp ho hc hB hα,
      geomKernelEntropy_lt_geomInfEntropy hp ho hB hα⟩,
   fun hp ho hc hB hα he hposB hopt hbi =>
     let hsp := bellman_doob_twisted_two_term_nonneg_split hp ho hc hB hα he hposB hopt hbi
     ⟨bellman_doob_twisted_exact_free_energy_identity hp ho hc hB hα he hposB hopt hbi,
      hsp.2.1, hsp.2.2.2,
      chainWrappedLiftProb_le_markov hp ho hc hB hα he hposB hopt hbi⟩,
   fun hc hB => p3_vs_pge5_alpha1_geometric_entropy_and_free_energy_dichotomy.1 hc hB,
   fun hp hp5 hc hB => p3_vs_pge5_alpha1_geometric_entropy_and_free_energy_dichotomy.2.2.1 hp hp5 hc hB⟩

end

end CollatzAnalytic.KrasikovDoobGeometricKernelAndThermodynamicFreeEnergyCore

-- APAF Bioinformatics | KrasikovDoobGeometricKernelAndThermodynamicFreeEnergyCore.lean | Approved | 2026-12-25
