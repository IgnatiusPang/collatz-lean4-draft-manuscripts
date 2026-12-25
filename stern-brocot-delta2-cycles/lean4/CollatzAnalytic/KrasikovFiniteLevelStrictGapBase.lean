/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovStrictSubadditivityDefectBase

/-!
# Finite-Level Policy + Subadditivity Defect Decomposition (`#655` Base)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) structural identities pairing `#645`
finite-level primal measures with `#654` subadditivity defect conservation:

1. `rpowDefectPhi_strictMonoOn`, `rpowDefectPhi_zero`, `rpowDefectPhi_lt_one`, and
   `rpowDefect_eq_mul_phi_ratio`: dimensionless strictly increasing defect kernel reusing
   `rpowDefectPhi` from `KrasikovStrictSubadditivityDefectBase`.
2. `oddChildDefectRatio_eq_psi_weighted_avg`: exact `(p / 2)^{α₁}`-cancelled representation
   of `#654`'s `oddChildDefectRatio`.
3. `finite_level_nu_rpow_defect_master_identity`: exact zero-loss identity expressing
   `∑ r ∈ R_{B+1}, ν (B+1) r * h r ^ t` via `profiniteNuToSigma_sub_div2` and
   `profiniteNuToSigma_oddChild_eq` (`#647`).
4. `finite_level_primal_policy_defect_identity` (`=`) and
   `finite_level_subeigen_policy_defect_le` (`≤` for every Farkas sub-eigenmeasure `#645`).
-/

namespace CollatzAnalytic.KrasikovFiniteLevelStrictGapBase

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovBellmanPowerScalingBase
open CollatzAnalytic.KrasikovStrictSubadditivityDefectBase

/-! ## 1. Dimensionless Defect Kernel `rpowDefectPhi` Properties -/

lemma rpowDefectPhi_zero {t : ℝ} (ht0 : 0 < t) : rpowDefectPhi t 0 = 0 := by
  unfold rpowDefectPhi
  rw [Real.zero_rpow ht0.ne', add_zero, Real.one_rpow, sub_self]

lemma rpowDefectPhi_lt_one {t x : ℝ} (ht0 : 0 < t) (hx : 0 ≤ x) : rpowDefectPhi t x < 1 := by
  unfold rpowDefectPhi
  have hlt : x ^ t < (1 + x) ^ t := Real.rpow_lt_rpow hx (by linarith) ht0
  linarith

lemma rpowDefectPhi_nonneg {t x : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hx : 0 ≤ x) :
    0 ≤ rpowDefectPhi t x := by
  have h := rpowDefect_nonneg ht0 ht1 hx zero_le_one
  rw [rpowDefect_eq_mul_phi hx zero_lt_one, Real.one_rpow, one_mul, div_one] at h
  exact h

lemma rpowDefectPhi_strictMonoOn {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    StrictMonoOn (rpowDefectPhi t) (Ici 0) := by
  have hd : ∀ y : ℝ, 0 < y →
      HasDerivAt (rpowDefectPhi t) (t * (y ^ (t - 1) - (1 + y) ^ (t - 1))) y :=
    fun y hy => by
      have h1 := (Real.hasDerivAt_rpow_const (p := t) (Or.inl hy.ne')).const_add 1
      have h2 := ((hasDerivAt_id y).const_add 1).rpow_const (p := t)
        (Or.inl (by change 1 + y ≠ 0; linarith))
      exact (h1.sub h2).congr_deriv (by change t * y ^ (t - 1) - 1 * t * (1 + y) ^ (t - 1) = _; ring)
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
  · intro y hy
    unfold rpowDefectPhi
    have hc1 : ContinuousAt (fun z : ℝ => z ^ t) y := Real.continuousAt_rpow_const y t (Or.inr ht0.le)
    have hc2 : ContinuousAt (fun z : ℝ => (1 + z) ^ t) y :=
      (continuous_const.add continuous_id).continuousAt.rpow_const
        (Or.inl (by change 1 + y ≠ 0; linarith [Set.mem_Ici.mp hy]))
    exact ((continuousAt_const.add hc1).sub hc2).continuousWithinAt
  · intro y hy
    have hy0 : 0 < y := by rwa [interior_Ici] at hy
    rw [(hd y hy0).deriv]
    have hlt_pow : (1 + y) ^ (t - 1) < y ^ (t - 1) := by
      rw [show t - 1 = -(1 - t) by ring, Real.rpow_neg (by linarith), Real.rpow_neg hy0.le]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos hy0 _)
        (Real.rpow_lt_rpow hy0.le (by linarith) (by linarith))
    exact mul_pos ht0 (sub_pos.mpr hlt_pow)

/-- Exact dimensionless `(p / 2)^{α₁}`-cancelled representation of `#654`'s `oddChildDefectRatio`. -/
theorem oddChildDefectRatio_eq_psi_weighted_avg {p m : ℕ} {c : ℤ} {α₁ α₂ : ℝ}
    {σ : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (hp : p.Prime) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hg_pos : ∀ u ∈ coprimeModP p (1 + m), 0 < g u) :
    oddChildDefectRatio p c α₁ α₂ σ m g =
      (∑ u ∈ coprimeModP p (1 + m),
        σ (2 + m) (oddChildModP p c (2 + m) u) * (g u) ^ (α₁ / α₂) *
          rpowDefectPhi (α₁ / α₂)
            (klCycleSum p c (2 + m) α₂ g
                (mul2PowP p (2 + m) 1 (oddChildModP p c (2 + m) u)) /
              ((p : ℝ) ^ α₂ * g u))) /
        oddChildLiftMoment p c σ (α₁ / α₂) m g := by
  set t : ℝ := α₁ / α₂
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpd_pos : (0 : ℝ) < (p : ℝ) / 2 := by linarith
  have hwo1_pos : (0 : ℝ) < ((p : ℝ) / 2) ^ α₁ := Real.rpow_pos_of_pos hpd_pos α₁
  have hwo2_pos : (0 : ℝ) < ((p : ℝ) / 2) ^ α₂ := Real.rpow_pos_of_pos hpd_pos α₂
  unfold oddChildDefectRatio oddChildDefectSum
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hgu : 0 < g u := hg_pos u hu
  have hgu_nn : ∀ v ∈ coprimeModP p (2 + m - 1), 0 ≤ g v := fun v hv =>
    (hg_pos v (by simpa [show 2 + m - 1 = 1 + m by omega] using hv)).le
  set hval : ℝ := klCycleSum p c (2 + m) α₂ g
    (mul2PowP p (2 + m) 1 (oddChildModP p c (2 + m) u))
  have hh_nn : 0 ≤ hval := klCycleSum_nonneg hp hα₂ hgu_nn _
  have ha_nn : 0 ≤ (2 : ℝ) ^ (-α₂) * hval := mul_nonneg (Real.rpow_nonneg (by norm_num) _) hh_nn
  have hb_pos : 0 < ((p : ℝ) / 2) ^ α₂ * g u := mul_pos hwo2_pos hgu
  rw [rpowDefect_eq_mul_phi ha_nn hb_pos]
  have hbt : (((p : ℝ) / 2) ^ α₂ * g u) ^ t = ((p : ℝ) / 2) ^ α₁ * (g u) ^ t := by
    rw [Real.mul_rpow hwo2_pos.le hgu.le, ← Real.rpow_mul hpd_pos.le]
    have hmul : α₂ * t = α₁ := by dsimp [t]; field_simp [hα₂.ne']
    rw [hmul]
  have hrat : (2 : ℝ) ^ (-α₂) * hval / (((p : ℝ) / 2) ^ α₂ * g u) =
      hval / ((p : ℝ) ^ α₂ * g u) := by
    have h2n : (2 : ℝ) ^ (-α₂) = ((2 : ℝ) ^ α₂)⁻¹ := Real.rpow_neg (by norm_num) α₂
    have hdiv : ((p : ℝ) / 2) ^ α₂ = (p : ℝ) ^ α₂ / (2 : ℝ) ^ α₂ :=
      Real.div_rpow hp_pos.le (by norm_num) α₂
    have h2p : (2 : ℝ) ^ α₂ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) α₂).ne'
    have hpp : (p : ℝ) ^ α₂ ≠ 0 := (Real.rpow_pos_of_pos hp_pos α₂).ne'
    rw [h2n, hdiv]; field_simp [h2p, hpp, hgu.ne']
  rw [hbt, hrat]
  field_simp [hwo1_pos.ne']
  rfl

/-! ## 2. Exact Finite-Level Policy + Subadditivity Defect Conservation Law -/

/-- Weighted normaliser `Z_B = ∑ u ∈ R_B, ν B u * v u ^ t`. -/
def finiteLevelWeightSum (p B : ℕ) (t : ℝ) (ν : ℕ → ℕ → ℝ) (v : ℕ → ℝ) : ℝ :=
  ∑ u ∈ coprimeModP p B, ν B u * (v u) ^ t

/-- Policy slack `∑ r ∈ R_{B+1}, ν (B+1) r * (h r ^ t - μ₂ ^ t * v (r mod p^B) ^ t)`. -/
def finiteLevelPolicyGap (p : ℕ) (c : ℤ) (B : ℕ) (α₂ t μ₂ : ℝ)
    (ν : ℕ → ℕ → ℝ) (v : ℕ → ℝ) : ℝ :=
  ∑ r ∈ coprimeModP p (B + 1),
    ν (B + 1) r * ((klCycleSum p c (B + 1) α₂ v r) ^ t - μ₂ ^ t * (v (r % p ^ B)) ^ t)

/-- Subadditivity defect `∑ u ∈ R_B, ν B u * v u ^ t * ψ_t(h(2 * oddChild u) / (p^α₂ * v u))`. -/
def finiteLevelDefectGap (p : ℕ) (c : ℤ) (B : ℕ) (α₂ t : ℝ)
    (ν : ℕ → ℕ → ℝ) (v : ℕ → ℝ) : ℝ :=
  ∑ u ∈ coprimeModP p B,
    ν B u * (v u) ^ t *
      rpowDefectPhi t
        (klCycleSum p c (B + 1) α₂ v (mul2PowP p (B + 1) 1 (oddChildModP p c (B + 1) u)) /
          ((p : ℝ) ^ α₂ * v u))

private lemma dualCP_eq_of_mem_oddChild_loc {p k u : ℕ} {c : ℤ} {g : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) (hu : u ∈ coprimeModP p k) :
    dualCP p c (k + 1) g (oddChildModP p c (k + 1) u) = g u := by
  unfold dualCP
  rw [show k + 1 - 1 = k by omega, Finset.sum_eq_single u]
  · simp
  · intro u' hu' hne
    have hnc : oddChildModP p c (k + 1) u' ≠ oddChildModP p c (k + 1) u :=
      fun heq => hne (oddChildModP_injOn hp hp_odd hk hu' hu heq)
    simp [hnc]
  · intro hn; exact absurd hu hn

private lemma dualCP_eq_zero_of_not_shell_loc {p k r : ℕ} {c : ℤ} {g : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 1 ≤ k)
    (hr : r ∉ oddChildLevel2Shell p c k) :
    dualCP p c (k + 1) g r = 0 := by
  unfold dualCP; rw [show k + 1 - 1 = k by omega]
  refine Finset.sum_eq_zero fun u hu => ?_
  have hnc : oddChildModP p c (k + 1) u ≠ r := fun heq => by
    apply hr; rw [← heq, ← (oddChildModP_image_eq_level2_shell hp hp_odd hc hk).1]
    exact Finset.mem_image_of_mem _ hu
  simp [hnc]

private lemma sum_mul2_reindex {p k : ℕ} {F : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) :
    ∑ r ∈ coprimeModP p k, F (mul2PowP p k 1 r) = ∑ r ∈ coprimeModP p k, F r := by
  refine Finset.sum_bij (fun r _ => mul2PowP p k 1 r) ?_ ?_ ?_ ?_
  · intro r hr; exact mul2PowP_mem hp hp_odd hk hr
  · intro r₁ hr₁ r₂ hr₂ heq
    have h := congrArg (div2PowP p k 1) heq
    rwa [div2PowP_mul2PowP hp hp_odd hr₁, div2PowP_mul2PowP hp hp_odd hr₂] at h
  · intro r hr
    exact ⟨div2PowP p k 1 r, div2PowP_mem hp hp_odd hk hr, mul2PowP_div2PowP hp hp_odd hr⟩
  · intro _ _; rfl

/-- **Exact Finite-Level Master Identity (`0` Axioms, No Eigen-Hypothesis Needed):**
Relates any level-`(B+1)` weight `ν` to `h = klCycleSum p c (B + 1) α₂ v` via `profiniteNuToSigma`
with zero inequality loss. -/
theorem finite_level_nu_rpow_defect_master_identity {p B : ℕ} {c : ℤ} {α₁ α₂ : ℝ}
    {ν : ℕ → ℕ → ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα₁ : 0 < α₁) (h12 : α₁ < α₂)
    (hv_pos : ∀ u ∈ coprimeModP p B, 0 < v u) :
    let t := α₁ / α₂
    let h := klCycleSum p c (B + 1) α₂ v
    ∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * (h r) ^ t =
      ∑ u ∈ coprimeModP p B,
        (∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * klMatrixCoeff p c (B + 1) α₁ r u) *
        (v u) ^ t *
        (1 - rpowDefectPhi t
          (h (mul2PowP p (B + 1) 1 (oddChildModP p c (B + 1) u)) / ((p : ℝ) ^ α₂ * v u))) := by
  have hα₂ : 0 < α₂ := hα₁.trans h12
  set t : ℝ := α₁ / α₂
  set k : ℕ := B + 1
  have hk1 : 1 ≤ k := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpd_pos : (0 : ℝ) < (p : ℝ) / 2 := by linarith
  have hwo2_pos : (0 : ℝ) < ((p : ℝ) / 2) ^ α₂ := Real.rpow_pos_of_pos hpd_pos α₂
  have h1q_pos : 0 < 1 - (2 : ℝ) ^ (-α₁) := by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -α₁ < 0)]
  set h : ℕ → ℝ := klCycleSum p c k α₂ v
  set σ : ℕ → ℕ → ℝ := profiniteNuToSigma p α₁ ν
  have hmul_a : ∀ r : ℕ, ((2 : ℝ) ^ (-α₂) * h (mul2PowP p k 1 r)) ^ t =
      (2 : ℝ) ^ (-α₁) * (h (mul2PowP p k 1 r)) ^ t := fun r => by
    have hh_nn : 0 ≤ h (mul2PowP p k 1 r) :=
      klCycleSum_nonneg hp hα₂ (fun u hu => (hv_pos u (by simpa [k] using hu)).le) _
    rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) hh_nn, ← Real.rpow_mul (by norm_num)]
    congr 2; dsimp [t]; field_simp [hα₂.ne']
  have hL : (1 - (2 : ℝ) ^ (-α₁)) * ∑ r ∈ coprimeModP p k, ν k r * (h r) ^ t =
      ∑ r ∈ coprimeModP p k,
        σ k r * ((h r) ^ t - (2 : ℝ) ^ (-α₁) * (h (mul2PowP p k 1 r)) ^ t) := by
    calc (1 - (2 : ℝ) ^ (-α₁)) * ∑ r ∈ coprimeModP p k, ν k r * (h r) ^ t
        = ∑ r ∈ coprimeModP p k, ((1 - (2 : ℝ) ^ (-α₁)) * ν k r) * (h r) ^ t := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ r ∈ coprimeModP p k,
            (σ k r - (2 : ℝ) ^ (-α₁) * σ k (div2ModP p k r)) * (h r) ^ t :=
            Finset.sum_congr rfl fun r hr => by
              rw [profiniteNuToSigma_sub_div2 hp hp_odd hα₁ hk1 hr]
      _ = (∑ r ∈ coprimeModP p k, σ k r * (h r) ^ t) -
            (2 : ℝ) ^ (-α₁) * ∑ r ∈ coprimeModP p k, σ k (div2ModP p k r) * (h r) ^ t := by
            simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = (∑ r ∈ coprimeModP p k, σ k r * (h r) ^ t) -
            (2 : ℝ) ^ (-α₁) * ∑ r ∈ coprimeModP p k, σ k r * (h (mul2PowP p k 1 r)) ^ t := by
            congr 2
            rw [← sum_mul2_reindex (F := fun r => σ k (div2ModP p k r) * (h r) ^ t) hp hp_odd hk1]
            exact Finset.sum_congr rfl fun r hr => by
              rw [← div2PowP_one, div2PowP_mul2PowP hp hp_odd hr]
      _ = _ := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
  have hzero_off : ∀ r ∈ coprimeModP p k, r ∉ oddChildLevel2Shell p c B →
      σ k r * ((h r) ^ t - (2 : ℝ) ^ (-α₁) * (h (mul2PowP p k 1 r)) ^ t) = 0 := fun r hr hns => by
    have hrec := klCycleSum_two_map_recurrence (c := c) (f := v) hp hp_odd hk1 hα₂ hr
    rw [dualCP_eq_zero_of_not_shell_loc hp hp_odd hc hB hns, mul_zero, add_zero] at hrec
    have hd : (h r) ^ t = (2 : ℝ) ^ (-α₁) * (h (mul2PowP p k 1 r)) ^ t := by
      dsimp [h] at hrec ⊢; rw [hrec, hmul_a r]
    rw [hd, sub_self, mul_zero]
  have hshell_sub : oddChildLevel2Shell p c B ⊆ coprimeModP p k := by
    rw [← (oddChildModP_image_eq_level2_shell hp hp_odd hc hB).1]
    intro r hr; rcases Finset.mem_image.mp hr with ⟨u, _, rfl⟩
    exact oddChildModP_mem_loc hp hp_odd hc hk1
  have hR : ∑ r ∈ coprimeModP p k,
        σ k r * ((h r) ^ t - (2 : ℝ) ^ (-α₁) * (h (mul2PowP p k 1 r)) ^ t) =
      (1 - (2 : ℝ) ^ (-α₁)) * ∑ u ∈ coprimeModP p B,
        (∑ r ∈ coprimeModP p k, ν k r * klMatrixCoeff p c k α₁ r u) *
        (v u) ^ t *
        (1 - rpowDefectPhi t (h (mul2PowP p k 1 (oddChildModP p c k u)) / ((p : ℝ) ^ α₂ * v u))) := by
    rw [← Finset.sum_subset hshell_sub hzero_off,
        ← (oddChildModP_image_eq_level2_shell hp hp_odd hc hB).1,
        Finset.sum_image (oddChildModP_injOn hp hp_odd hB), Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    set r0 : ℕ := oddChildModP p c k u
    have hr0 : r0 ∈ coprimeModP p k := oddChildModP_mem_loc hp hp_odd hc hk1
    have hrec := klCycleSum_two_map_recurrence (c := c) (f := v) hp hp_odd hk1 hα₂ hr0
    rw [dualCP_eq_of_mem_oddChild_loc hp hp_odd hB hu] at hrec
    have hh_nn : 0 ≤ h (mul2PowP p k 1 r0) :=
      klCycleSum_nonneg hp hα₂ (fun w hw => (hv_pos w (by simpa [k] using hw)).le) _
    have ha_nn : 0 ≤ (2 : ℝ) ^ (-α₂) * h (mul2PowP p k 1 r0) :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) hh_nn
    have hb_pos : 0 < ((p : ℝ) / 2) ^ α₂ * v u := mul_pos hwo2_pos (hv_pos u hu)
    have hbt : (((p : ℝ) / 2) ^ α₂ * v u) ^ t = ((p : ℝ) / 2) ^ α₁ * (v u) ^ t := by
      rw [Real.mul_rpow hwo2_pos.le (hv_pos u hu).le, ← Real.rpow_mul hpd_pos.le]
      congr 2; dsimp [t]; field_simp [hα₂.ne']
    have hrat : (2 : ℝ) ^ (-α₂) * h (mul2PowP p k 1 r0) / (((p : ℝ) / 2) ^ α₂ * v u) =
        h (mul2PowP p k 1 r0) / ((p : ℝ) ^ α₂ * v u) := by
      have h2n : (2 : ℝ) ^ (-α₂) = ((2 : ℝ) ^ α₂)⁻¹ := Real.rpow_neg (by norm_num) α₂
      have hdiv : ((p : ℝ) / 2) ^ α₂ = (p : ℝ) ^ α₂ / (2 : ℝ) ^ α₂ :=
        Real.div_rpow hp_pos.le (by norm_num) α₂
      have h2p : (2 : ℝ) ^ α₂ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) α₂).ne'
      have hpp : (p : ℝ) ^ α₂ ≠ 0 := (Real.rpow_pos_of_pos hp_pos α₂).ne'
      rw [h2n, hdiv]; field_simp [h2p, hpp, (hv_pos u hu).ne']
    have hdef := rpowDefect_eq_mul_phi (t := t) ha_nn hb_pos
    unfold rpowDefect at hdef
    have hdiff : (h r0) ^ t - (2 : ℝ) ^ (-α₁) * (h (mul2PowP p k 1 r0)) ^ t =
        ((p : ℝ) / 2) ^ α₁ * (v u) ^ t *
          (1 - rpowDefectPhi t (h (mul2PowP p k 1 r0) / ((p : ℝ) ^ α₂ * v u))) := by
      have hrec' : (2 : ℝ) ^ (-α₂) * h (mul2PowP p k 1 r0) + ((p : ℝ) / 2) ^ α₂ * v u = h r0 :=
        hrec.symm
      rw [hrec', hbt, hrat] at hdef
      have ha_eq := hmul_a r0
      linarith [hdef, ha_eq]
    rw [hdiff]
    have hodd := profiniteNuToSigma_oddChild_eq (c := c) (α := α₁) (ν := ν) hp hp_odd hc hB hu
    calc σ k r0 * (((p : ℝ) / 2) ^ α₁ * (v u) ^ t *
            (1 - rpowDefectPhi t (h (mul2PowP p k 1 r0) / ((p : ℝ) ^ α₂ * v u))))
        = (((p : ℝ) / 2) ^ α₁ * σ k r0) * (v u) ^ t *
            (1 - rpowDefectPhi t (h (mul2PowP p k 1 r0) / ((p : ℝ) ^ α₂ * v u))) := by ring
      _ = _ := by rw [hodd]; ring
  exact (mul_left_cancel₀ h1q_pos.ne') (hL.trans hR)

private lemma proj_sum_eq_weightSum {p B : ℕ} {t : ℝ} {ν : ℕ → ℕ → ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hB : 1 ≤ B)
    (hproj : ∀ u ∈ coprimeModP p B,
      ∑ r ∈ (coprimeModP p (B + 1)).filter (fun r => r % p ^ B = u), ν (B + 1) r = ν B u) :
    ∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * (v (r % p ^ B)) ^ t =
      finiteLevelWeightSum p B t ν v := by
  unfold finiteLevelWeightSum
  have hmaps : ∀ r ∈ coprimeModP p (B + 1), r % p ^ B ∈ coprimeModP p B := fun r hr => by
    have hrm := coprimeModP_mem_iff.mp hr
    refine coprimeModP_mem_iff.mpr ⟨Nat.mod_lt r (pow_pos hp.pos B), ?_⟩
    rw [Nat.mod_mod_of_dvd r (dvd_pow_self p (by omega : B ≠ 0))]; exact hrm.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun u hu => ?_
  calc ∑ r ∈ (coprimeModP p (B + 1)).filter (fun r => r % p ^ B = u),
          ν (B + 1) r * (v (r % p ^ B)) ^ t
      = ∑ r ∈ (coprimeModP p (B + 1)).filter (fun r => r % p ^ B = u),
          ν (B + 1) r * (v u) ^ t :=
          Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
    _ = (∑ r ∈ (coprimeModP p (B + 1)).filter (fun r => r % p ^ B = u), ν (B + 1) r) * (v u) ^ t :=
          (Finset.sum_mul _ _ _).symm
    _ = ν B u * (v u) ^ t := by rw [hproj u hu]

/-- **Exact Finite-`B` Policy + Subadditivity Defect Identity (`0` Axioms).** -/
theorem finite_level_primal_policy_defect_identity {p B : ℕ} {c : ℤ} {α₁ α₂ μ₁ μ₂ : ℝ}
    {ν : ℕ → ℕ → ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα₁ : 0 < α₁) (h12 : α₁ < α₂)
    (hv_pos : ∀ u ∈ coprimeModP p B, 0 < v u)
    (hproj : ∀ u ∈ coprimeModP p B,
      ∑ r ∈ (coprimeModP p (B + 1)).filter (fun r => r % p ^ B = u), ν (B + 1) r = ν B u)
    (heig : ∀ u ∈ coprimeModP p B,
      ∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * klMatrixCoeff p c (B + 1) α₁ r u = μ₁ * ν B u) :
    (μ₁ - μ₂ ^ (α₁ / α₂)) * finiteLevelWeightSum p B (α₁ / α₂) ν v =
      finiteLevelPolicyGap p c B α₂ (α₁ / α₂) μ₂ ν v +
        μ₁ * finiteLevelDefectGap p c B α₂ (α₁ / α₂) ν v := by
  have hmast := finite_level_nu_rpow_defect_master_identity (ν := ν) hp hp_odd hc hB hα₁ h12 hv_pos
  dsimp only at hmast
  have hrew : ∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * (klCycleSum p c (B + 1) α₂ v r) ^ (α₁ / α₂) =
      μ₁ * finiteLevelWeightSum p B (α₁ / α₂) ν v -
        μ₁ * finiteLevelDefectGap p c B α₂ (α₁ / α₂) ν v := by
    rw [hmast]; unfold finiteLevelWeightSum finiteLevelDefectGap
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [heig u hu]; ring
  have hpol : finiteLevelPolicyGap p c B α₂ (α₁ / α₂) μ₂ ν v =
      (∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * (klCycleSum p c (B + 1) α₂ v r) ^ (α₁ / α₂)) -
        μ₂ ^ (α₁ / α₂) * finiteLevelWeightSum p B (α₁ / α₂) ν v := by
    unfold finiteLevelPolicyGap
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [← proj_sum_eq_weightSum (ν := ν) (v := v) (t := α₁ / α₂) hp hB hproj, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  linarith [hrew, hpol]

/-- **Exact Finite-`B` Farkas Sub-Eigenmeasure Inequality (`0` Axioms).** -/
theorem finite_level_subeigen_policy_defect_le {p B : ℕ} {c : ℤ} {α₁ α₂ μ₁ μ₂ : ℝ}
    {ν : ℕ → ℕ → ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα₁ : 0 < α₁) (h12 : α₁ < α₂)
    (hv_pos : ∀ u ∈ coprimeModP p B, 0 < v u)
    (hproj : ∀ u ∈ coprimeModP p B,
      ∑ r ∈ (coprimeModP p (B + 1)).filter (fun r => r % p ^ B = u), ν (B + 1) r = ν B u)
    (hsub : ∀ u ∈ coprimeModP p B,
      ∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * klMatrixCoeff p c (B + 1) α₁ r u ≤ μ₁ * ν B u) :
    finiteLevelPolicyGap p c B α₂ (α₁ / α₂) μ₂ ν v +
        μ₁ * finiteLevelDefectGap p c B α₂ (α₁ / α₂) ν v ≤
      (μ₁ - μ₂ ^ (α₁ / α₂)) * finiteLevelWeightSum p B (α₁ / α₂) ν v := by
  have hα₂ : 0 < α₂ := hα₁.trans h12
  have ht0 : 0 < α₁ / α₂ := div_pos hα₁ hα₂
  have hmast := finite_level_nu_rpow_defect_master_identity (ν := ν) hp hp_odd hc hB hα₁ h12 hv_pos
  dsimp only at hmast
  have hle : ∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * (klCycleSum p c (B + 1) α₂ v r) ^ (α₁ / α₂) ≤
      μ₁ * finiteLevelWeightSum p B (α₁ / α₂) ν v -
        μ₁ * finiteLevelDefectGap p c B α₂ (α₁ / α₂) ν v := by
    rw [hmast]; unfold finiteLevelWeightSum finiteLevelDefectGap
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun u hu => ?_
    have hh_nn : 0 ≤ klCycleSum p c (B + 1) α₂ v
        (mul2PowP p (B + 1) 1 (oddChildModP p c (B + 1) u)) :=
      klCycleSum_nonneg hp hα₂ (fun w hw => (hv_pos w (by simpa using hw)).le) _
    have hpsi_lt1 : rpowDefectPhi (α₁ / α₂)
        (klCycleSum p c (B + 1) α₂ v (mul2PowP p (B + 1) 1 (oddChildModP p c (B + 1) u)) /
          ((p : ℝ) ^ α₂ * v u)) < 1 :=
      rpowDefectPhi_lt_one ht0 (div_nonneg hh_nn (mul_nonneg (Real.rpow_nonneg (by positivity) _) (hv_pos u hu).le))
    have hwt_nn : 0 ≤ (v u) ^ (α₁ / α₂) * (1 - rpowDefectPhi (α₁ / α₂)
        (klCycleSum p c (B + 1) α₂ v (mul2PowP p (B + 1) 1 (oddChildModP p c (B + 1) u)) /
          ((p : ℝ) ^ α₂ * v u))) :=
      mul_nonneg (Real.rpow_nonneg (hv_pos u hu).le _) (by linarith)
    calc (∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * klMatrixCoeff p c (B + 1) α₁ r u) *
            (v u) ^ (α₁ / α₂) * (1 - rpowDefectPhi (α₁ / α₂) _)
        = (∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * klMatrixCoeff p c (B + 1) α₁ r u) *
            ((v u) ^ (α₁ / α₂) * (1 - rpowDefectPhi (α₁ / α₂) _)) := by ring
      _ ≤ (μ₁ * ν B u) * ((v u) ^ (α₁ / α₂) * (1 - rpowDefectPhi (α₁ / α₂) _)) :=
            mul_le_mul_of_nonneg_right (hsub u hu) hwt_nn
      _ = _ := by ring
  have hpol : finiteLevelPolicyGap p c B α₂ (α₁ / α₂) μ₂ ν v =
      (∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * (klCycleSum p c (B + 1) α₂ v r) ^ (α₁ / α₂)) -
        μ₂ ^ (α₁ / α₂) * finiteLevelWeightSum p B (α₁ / α₂) ν v := by
    unfold finiteLevelPolicyGap
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [← proj_sum_eq_weightSum (ν := ν) (v := v) (t := α₁ / α₂) hp hB hproj, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  linarith [hle, hpol]

end

end CollatzAnalytic.KrasikovFiniteLevelStrictGapBase

/- APAF Bioinformatics | KrasikovFiniteLevelStrictGapBase.lean | Approved | 2026-12-25 -/
