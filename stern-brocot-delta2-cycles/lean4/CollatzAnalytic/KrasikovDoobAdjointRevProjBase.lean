/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovDoobPolicyReversedKLBase

/-!
# Parameter-Free Adjoint Reverse-Projection Chain `M_B^{rev}` & Policy-Section Conservation

Theorems 1--2 for Wall 3 Milestone `#666`
(`KrasikovDoobAdjointDonskerVaradhanAndFiberSummabilityCore`), proving unconditionally across
all odd primes `p ≥ 3`, `p ∤ c`, `α > 0` (zero `orderOf`, zero `sorry`, zero `maxHeartbeats`,
`collatz_conjecture_closed = false`):
1. **Theorem 1:** `doobRevProjKernel` (`M_B^{rev}`) is non-negative, row-stochastic, the exact
   `L²(π_{B-1})` adjoint of `doobFiberAvgOp` (`A_B = Π_B ∘ P_B`), `π_{B-1}`-stationary, and
   `B`-step rank-1 nilpotent to `π_{B-1}` on ALL states (including dead cosets).
2. **Theorem 2:** Policy-section conservation `E_{π_{B-1}}[p Z_σ] = E_Haar[h_B(σ)]` (`B ≥ 1`,
   equalling `E_{π_{B-1}}[γ_B(σ)]` when `h_{B-1} > 0`), `E_Haar[p Z_σ] = 1` (`B ≥ 2`), and exact
   `D_π` matrix similarity between `γ_B(σ) P_σ` and `p Q_σ^T`.
-/

namespace CollatzAnalytic.KrasikovDoobAdjointRevProjBase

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

/-! ## 1. Definitions: `doobRevProjKernel`, `doobRevProjOp`, `doobRevProjMatrixIter`, `policyFiberShare` -/

/-- Parameter-free reverse-projection kernel `M_B^{rev}(w, u) = ∑_{r ∈ liftFiber(u)} Q_B(w, r)`. -/
def doobRevProjKernel (p : ℕ) (c : ℤ) (α : ℝ) (B w u : ℕ) : ℝ :=
  ∑ r ∈ liftFiber p B u, doobTimeReversedKernel p c α B w r

/-- Linear action `(M_B^{rev} g)(w) = ∑_{u ∈ C_B} M_B^{rev}(w, u) * g u`. -/
def doobRevProjOp (p : ℕ) (c : ℤ) (α : ℝ) (B : ℕ) (g : ℕ → ℝ) (w : ℕ) : ℝ :=
  ∑ u ∈ coprimeModP p B, doobRevProjKernel p c α B w u * g u

/-- `K`-step matrix power `(M_B^{rev})^K(w, u)` on `(ℤ/p^Bℤ)ˣ`. -/
def doobRevProjMatrixIter (p : ℕ) (c : ℤ) (α : ℝ) (B : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, w, u => if w = u then 1 else 0
  | K + 1, w, u =>
      ∑ x ∈ coprimeModP p B,
        doobRevProjMatrixIter p c α B K w x * doobRevProjKernel p c α B x u

/-- Fiber share `θ_σ(w, u) = Q_B(w, σ u) / M_B^{rev}(w, u) ∈ [0, 1]` (zero when denominator is `0`). -/
def policyFiberShare (p : ℕ) (c : ℤ) (α : ℝ) (B : ℕ) (σ : ℕ → ℕ) (w u : ℕ) : ℝ :=
  if doobRevProjKernel p c α B w u = 0 then 0
  else doobTimeReversedKernel p c α B w (σ u) / doobRevProjKernel p c α B w u

/-! ## 2. Basic Properties & Theorem 1: Adjointness, Stationarity & Rank-1 Nilpotency -/

lemma doobTimeReversedKernel_nonneg {p B w r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hα : 0 < α) :
    0 ≤ doobTimeReversedKernel p c α B w r := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  exact div_nonneg (klMatrixCoeff_nonneg hp hα r w) (mul_pos hp_pos (kirchhoffLamP_pos hp hα)).le

lemma doobRevProjKernel_nonneg {p B w u : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hα : 0 < α) :
    0 ≤ doobRevProjKernel p c α B w u :=
  Finset.sum_nonneg fun _ _ => doobTimeReversedKernel_nonneg hp hα

lemma policyFiberShare_nonneg_and_le_one {p B w u : ℕ} {c : ℤ} {α : ℝ} {σ : ℕ → ℕ}
    (hp : p.Prime) (hα : 0 < α) (hpol : IsLiftPolicy p B σ) (hu : u ∈ coprimeModP p B) :
    0 ≤ policyFiberShare p c α B σ w u ∧ policyFiberShare p c α B σ w u ≤ 1 := by
  unfold policyFiberShare; split_ifs with hz
  · exact ⟨le_rfl, zero_le_one⟩
  · have hM_pos : 0 < doobRevProjKernel p c α B w u :=
      lt_of_le_of_ne (doobRevProjKernel_nonneg hp hα) (Ne.symm hz)
    have hQ_nn : 0 ≤ doobTimeReversedKernel p c α B w (σ u) := doobTimeReversedKernel_nonneg hp hα
    have hQ_le : doobTimeReversedKernel p c α B w (σ u) ≤ doobRevProjKernel p c α B w u :=
      Finset.single_le_sum (fun _ _ => doobTimeReversedKernel_nonneg hp hα) (hpol u hu)
    exact ⟨div_nonneg hQ_nn hM_pos.le, (div_le_one hM_pos).mpr hQ_le⟩

/-- **Theorem 1a (`doobRevProjKernel_row_sum_one`):**
`M_B^{rev}` is row-stochastic across all `w ∈ (ℤ/p^Bℤ)ˣ`. -/
theorem doobRevProjKernel_row_sum_one {p B w : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hw : w ∈ coprimeModP p B) :
    ∑ u ∈ coprimeModP p B, doobRevProjKernel p c α B w u = 1 := by
  unfold doobRevProjKernel
  rw [← liftFiber_sum_eq hp hB (fun r => doobTimeReversedKernel p c α B w r)]
  exact doobTimeReversedKernel_sum_one hp hp_odd hc hB hα hw

private lemma doobRevProjKernel_eq_fiberAvg {p B w u : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hB : 1 ≤ B) (hα : 0 < α) (hu : u ∈ coprimeModP p B) :
    doobRevProjKernel p c α B w u =
      fiberAvgIter p B 1 (fun r => klMatrixCoeff p c (B + 1) α r w / kirchhoffLamP p α) u := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlam_pos := kirchhoffLamP_pos hp hα
  unfold doobRevProjKernel doobTimeReversedKernel
  rw [liftFiber_eq_image hp hB hu, Finset.sum_image (fun j₁ _ j₂ _ h =>
        Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos B) (Nat.add_left_cancel h)),
      fiberAvgIter_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp [hp_pos.ne', hlam_pos.ne']

private lemma sum_mul_doobRevProjKernel_eq_fiberAvg {p B u : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hB : 1 ≤ B) (hα : 0 < α) (f : ℕ → ℝ) (hu : u ∈ coprimeModP p B) :
    ∑ w ∈ coprimeModP p B, f w * doobRevProjKernel p c α B w u =
      fiberAvgIter p B 1 (fun r => klCycleSum p c (B + 1) α f r / kirchhoffLamP p α) u := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hrew : ∑ w ∈ coprimeModP p B, f w * doobRevProjKernel p c α B w u =
      ∑ w ∈ coprimeModP p B, ∑ j ∈ Finset.range p,
        (1 / (p : ℝ)) * (klMatrixCoeff p c (B + 1) α (u + j * p ^ B) w * f w / kirchhoffLamP p α) :=
    Finset.sum_congr rfl fun w _ => by
      rw [doobRevProjKernel_eq_fiberAvg hp hB hα hu, fiberAvgIter_one,
          Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
  rw [hrew, Finset.sum_comm, fiberAvgIter_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]; congr 1
  rw [← Finset.sum_div, klCycleSum_eq_sum_klMatrixCoeff, show B + 1 - 1 = B by omega]

/-- **Theorem 1b (`doobFiberAvgOp_adjoint_doobRevProjOp`):**
Exact `L²(π_{B-1})` adjointness `E_{π_{B-1}}[(A_B f) * g] = E_{π_{B-1}}[f * (M_B^{rev} g)]`
for arbitrary signed `f, g` (valid even on dead cosets). -/
theorem doobFiberAvgOp_adjoint_doobRevProjOp {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (f g : ℕ → ℝ) :
    statPiMean p c α (B - 1) (fun u => doobFiberAvgOp p c α B f u * g u) =
      statPiMean p c α (B - 1) (fun w => f w * doobRevProjOp p c α B g w) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlam_pos := kirchhoffLamP_pos hp hα
  unfold statPiMean
  rw [show 1 + (B - 1) = B by omega]
  congr 1
  calc ∑ u ∈ coprimeModP p B,
          statSyracuseDensity p c α (B - 1) u * (doobFiberAvgOp p c α B f u * g u)
      = ∑ u ∈ coprimeModP p B,
          (statSyracuseDensity p c α (B - 1) u * doobFiberAvgOp p c α B f u) * g u :=
          Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ u ∈ coprimeModP p B,
          (∑ w ∈ coprimeModP p B,
            (statSyracuseDensity p c α (B - 1) w * f w) * doobRevProjKernel p c α B w u) * g u :=
          Finset.sum_congr rfl fun u hu => by
            congr 1
            have h1 := doobFiberAvgOpIter_mul_stat_eq hp hp_odd hc hB hα f 1 u hu
            simp only [doobFiberAvgOpIter, pow_one, klLiftIter] at h1
            rw [h1, sum_mul_doobRevProjKernel_eq_fiberAvg hp hB hα _ hu]
            exact fiberAvgIter_congr_on hp hB hu fun r _ => by
              congr 1; exact klCycleSum_congr_on (fun w _ => mul_comm _ _) r
    _ = ∑ w ∈ coprimeModP p B,
          statSyracuseDensity p c α (B - 1) w * (f w * doobRevProjOp p c α B g w) := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          unfold doobRevProjOp; rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => by ring

/-- **Theorem 1c (`doobRevProjKernel_stat_pi`):**
`π_{B-1}` is stationary for `M_B^{rev}` across all odd primes (including dead cosets). -/
theorem doobRevProjKernel_stat_pi {p B u : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hu : u ∈ coprimeModP p B) :
    ∑ w ∈ coprimeModP p B,
        (statSyracuseDensity p c α (B - 1) w / ((coprimeModP p B).card : ℝ)) *
          doobRevProjKernel p c α B w u =
      statSyracuseDensity p c α (B - 1) u / ((coprimeModP p B).card : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hcpos : (0 : ℝ) < ((coprimeModP p B).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp hB).card_pos
  have h1 : ∑ w ∈ coprimeModP p B,
        statSyracuseDensity p c α (B - 1) w * doobRevProjKernel p c α B w u =
      statSyracuseDensity p c α (B - 1) u := by
    rw [sum_mul_doobRevProjKernel_eq_fiberAvg hp hB hα _ hu, fiberAvgIter_one]
    have hcongr : ∑ j ∈ Finset.range p,
          klCycleSum p c (B + 1) α (statSyracuseDensity p c α (B - 1)) (u + j * p ^ B) /
            kirchhoffLamP p α =
        ∑ j ∈ Finset.range p, statSyracuseDensity p c α B (u + j * p ^ B) :=
      Finset.sum_congr rfl fun j _ => by
        have hs := statSyracuseDensity_succ (p := p) (c := c) (α := α) (M := B - 1)
          (r := u + j * p ^ B)
        rw [show 1 + (B - 1) + 1 = B + 1 by omega, show B - 1 + 1 = B by omega] at hs
        exact hs.symm
    rw [hcongr]
    have hm := statSyracuseDensity_martingale (M := B - 1) hp hp_odd hc hα
      (by simpa [show 1 + (B - 1) = B by omega] using hu)
    rw [show 1 + (B - 1) = B by omega, show B - 1 + 1 = B by omega,
        liftFiber_eq_image hp hB hu, Finset.sum_image (fun j₁ _ j₂ _ h =>
          Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos B) (Nat.add_left_cancel h))] at hm
    exact hm
  have hrew : ∑ w ∈ coprimeModP p B,
        (statSyracuseDensity p c α (B - 1) w / ((coprimeModP p B).card : ℝ)) *
          doobRevProjKernel p c α B w u =
      (∑ w ∈ coprimeModP p B,
        statSyracuseDensity p c α (B - 1) w * doobRevProjKernel p c α B w u) /
      ((coprimeModP p B).card : ℝ) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hrew, h1]

/-- **Theorem 1d (`doobRevProjMatrixIter_transpose_eq_fiberAvg`):**
Transposed action of `(M_B^{rev})^K` equals the `K`-step fiber average of `klLiftIter / λ^K`. -/
theorem doobRevProjMatrixIter_transpose_eq_fiberAvg {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (f : ℕ → ℝ) :
    ∀ K : ℕ, ∀ u ∈ coprimeModP p B,
      ∑ w ∈ coprimeModP p B, f w * doobRevProjMatrixIter p c α B K w u =
        fiberAvgIter p B K (fun r => klLiftIter p c α B f K r / (kirchhoffLamP p α) ^ K) u
  | 0, u, hu => by
      simp only [doobRevProjMatrixIter, fiberAvgIter_zero, klLiftIter, pow_zero, div_one]
      rw [Finset.sum_eq_single u (fun w _ hne => by rw [ite_eq_right hne, mul_zero])
            (fun h => absurd hu h), ite_eq_left rfl, mul_one]
  | K + 1, u, hu => by
      have hlam_pos := kirchhoffLamP_pos hp hα
      have hswap : ∑ w ∈ coprimeModP p B, f w * doobRevProjMatrixIter p c α B (K + 1) w u =
          ∑ x ∈ coprimeModP p B,
            (∑ w ∈ coprimeModP p B, f w * doobRevProjMatrixIter p c α B K w x) *
              doobRevProjKernel p c α B x u := by
        change ∑ w ∈ coprimeModP p B,
            f w * ∑ x ∈ coprimeModP p B,
              doobRevProjMatrixIter p c α B K w x * doobRevProjKernel p c α B x u = _
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun w _ => by ring
      rw [hswap]
      have hcongr : ∑ x ∈ coprimeModP p B,
            (∑ w ∈ coprimeModP p B, f w * doobRevProjMatrixIter p c α B K w x) *
              doobRevProjKernel p c α B x u =
          ∑ x ∈ coprimeModP p B,
            fiberAvgIter p B K (fun r => klLiftIter p c α B f K r / (kirchhoffLamP p α) ^ K) x *
              doobRevProjKernel p c α B x u :=
        Finset.sum_congr rfl fun x hx => by
          rw [doobRevProjMatrixIter_transpose_eq_fiberAvg hp hp_odd hc hB hα f K x hx]
      rw [hcongr, sum_mul_doobRevProjKernel_eq_fiberAvg hp hB hα _ hu]
      have h3 : fiberAvgIter p B 1 (fun r =>
            klCycleSum p c (B + 1) α
              (fiberAvgIter p B K (fun z => klLiftIter p c α B f K z / (kirchhoffLamP p α) ^ K)) r /
              kirchhoffLamP p α) u =
          fiberAvgIter p B 1 (fun r =>
            fiberAvgIter p (B + 1) K
              (klCycleSum p c (B + 1 + K) α
                (fun z => klLiftIter p c α B f K z / (kirchhoffLamP p α) ^ K)) r /
              kirchhoffLamP p α) u :=
        fiberAvgIter_congr_on hp hB hu fun r hr => by
          congr 1
          exact (fiberAvgIter_klCycleSum_eq hp hp_odd hc (by omega : 2 ≤ B + 1) hα _ hr).symm
      rw [h3, fiberAvgIter_div_const, ← fiberAvgIter_succ_left hp,
          show (kirchhoffLamP p α) ^ (K + 1) = (kirchhoffLamP p α) ^ K * kirchhoffLamP p α by rw [pow_succ]]
      simp_rw [← div_div]
      rw [← fiberAvgIter_div_const]
      refine fiberAvgIter_congr_on hp hB hu fun r _ => ?_
      rw [show B + 1 + K = B + K + 1 by omega]
      congr 1
      change klCycleSum p c (B + K + 1) α
          (fun z => klLiftIter p c α B f K z / (kirchhoffLamP p α) ^ K) r =
        klCycleSum p c (B + K + 1) α (klLiftIter p c α B f K) r / (kirchhoffLamP p α) ^ K
      rw [show (fun z => klLiftIter p c α B f K z / (kirchhoffLamP p α) ^ K) =
          (fun z => ((kirchhoffLamP p α) ^ K)⁻¹ * klLiftIter p c α B f K z) by funext z; ring,
          klCycleSum_const_mul]
      ring

/-- **Theorem 1e (`doobRevProjMatrixIter_rank_one_nilpotent`):**
Universal `B`-step rank-1 nilpotency `(M_B^{rev})^K(w, u) = π_{B-1}(u)` for all `K ≥ B`
and ALL `w, u ∈ (ℤ/p^Bℤ)ˣ` (including dead cosets!). -/
theorem doobRevProjMatrixIter_rank_one_nilpotent {p B K : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hBK : B ≤ K) (hα : 0 < α)
    {w u : ℕ} (hw : w ∈ coprimeModP p B) (hu : u ∈ coprimeModP p B) :
    doobRevProjMatrixIter p c α B K w u =
      statSyracuseDensity p c α (B - 1) u / ((coprimeModP p B).card : ℝ) := by
  let δw : ℕ → ℝ := fun z => if z = w then 1 else 0
  have h1 := doobRevProjMatrixIter_transpose_eq_fiberAvg hp hp_odd hc hB hα δw K u hu
  have hlhs : ∑ z ∈ coprimeModP p B, δw z * doobRevProjMatrixIter p c α B K z u =
      doobRevProjMatrixIter p c α B K w u := by
    rw [Finset.sum_eq_single w (fun z _ hne => by dsimp only [δw]; rw [ite_eq_right hne, zero_mul])
          (fun h => absurd hw h)]
    dsimp only [δw]; rw [ite_eq_left rfl, one_mul]
  rw [hlhs, fiberAvgIter_klLiftIter_rank_one hp hp_odd hc hα B hB K hBK δw hu] at h1
  have hsum : ∑ z ∈ coprimeModP p B, δw z = 1 := by
    rw [Finset.sum_eq_single w (fun z _ hne => by dsimp only [δw]; rw [ite_eq_right hne])
          (fun h => absurd hw h)]
    dsimp only [δw]; exact ite_eq_left rfl
  rw [hsum] at h1; simpa [div_eq_mul_inv] using h1

/-! ## 3. Theorem 2: Policy-Section Conservation & Exact `D_π` Similarity -/

/-- **Theorem 2a (`policySectionMass_pi_mean_eq_haar_lift_density`):**
For every `B ≥ 1` and lift policy `σ`, `E_{π_{B-1}}[p Z_σ] = E_Haar[h_B(σ)]` (and equals
`E_{π_{B-1}}[γ_B(σ)]` whenever `h_{B-1} > 0`). -/
theorem policySectionMass_pi_mean_eq_haar_lift_density {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hB : 1 ≤ B) (hα : 0 < α) {σ : ℕ → ℕ} (hpol : IsLiftPolicy p B σ) :
    statPiMean p c α (B - 1) (fun w => (p : ℝ) * policySectionMass p c α B σ w) =
      (∑ u ∈ coprimeModP p B, statSyracuseDensity p c α B (σ u)) /
        ((coprimeModP p B).card : ℝ) ∧
    ((∀ u ∈ coprimeModP p B, 0 < statSyracuseDensity p c α (B - 1) u) →
      statPiMean p c α (B - 1) (fun w => (p : ℝ) * policySectionMass p c α B σ w) =
        statPiMean p c α (B - 1) (fun u => statStepRatio p c α B 1 (σ u))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlam_pos := kirchhoffLamP_pos hp hα
  have h1 : statPiMean p c α (B - 1) (fun w => (p : ℝ) * policySectionMass p c α B σ w) =
      (∑ u ∈ coprimeModP p B, statSyracuseDensity p c α B (σ u)) /
        ((coprimeModP p B).card : ℝ) := by
    unfold statPiMean policySectionMass doobTimeReversedKernel
    rw [show 1 + (B - 1) = B by omega]
    congr 1
    calc ∑ w ∈ coprimeModP p B,
            statSyracuseDensity p c α (B - 1) w *
              ((p : ℝ) * ∑ u ∈ coprimeModP p B,
                klMatrixCoeff p c (B + 1) α (σ u) w / ((p : ℝ) * kirchhoffLamP p α))
        = ∑ u ∈ coprimeModP p B,
            (∑ w ∈ coprimeModP p B,
              klMatrixCoeff p c (B + 1) α (σ u) w * statSyracuseDensity p c α (B - 1) w) /
            kirchhoffLamP p α := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun w _ => by
              field_simp [hp_pos.ne', hlam_pos.ne']
      _ = ∑ u ∈ coprimeModP p B, statSyracuseDensity p c α B (σ u) :=
            Finset.sum_congr rfl fun u _ => by
              have hkl := (klCycleSum_eq_sum_klMatrixCoeff p c (B + 1) α
                (statSyracuseDensity p c α (B - 1)) (σ u)).symm
              rw [show B + 1 - 1 = B by omega] at hkl
              rw [hkl]
              have hs := statSyracuseDensity_succ (p := p) (c := c) (α := α) (M := B - 1) (r := σ u)
              rw [show 1 + (B - 1) + 1 = B + 1 by omega, show B - 1 + 1 = B by omega] at hs
              exact hs.symm
  refine ⟨h1, fun hpos => ?_⟩
  rw [h1]; unfold statPiMean; rw [show 1 + (B - 1) = B by omega]
  congr 1; refine Finset.sum_congr rfl fun u hu => ?_
  dsimp only; unfold statStepRatio
  rw [show B + 1 - 1 = B by omega, (mem_liftFiber_iff.mp (hpol u hu)).2,
      mul_div_cancel₀ _ (hpos u hu).ne']

/-- **Theorem 2b (`policySectionMass_haar_mean_eq_one`):**
Exact Haar conservation `(∑_{w ∈ C_B} p Z_σ(w)) / |C_B| = 1` for all `B ≥ 2` and every lift
policy `σ` (sharp threshold: fails at `B = 1`). -/
theorem policySectionMass_haar_mean_eq_one {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) {σ : ℕ → ℕ} (hpol : IsLiftPolicy p B σ) :
    (∑ w ∈ coprimeModP p B, (p : ℝ) * policySectionMass p c α B σ w) /
      ((coprimeModP p B).card : ℝ) = 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hBm1 : 1 ≤ B - 1 := by omega
  have hlt : B - 1 + 1 < B + 1 := by omega
  have h1 : ∑ w ∈ coprimeModP p B, (p : ℝ) * policySectionMass p c α B σ w =
      (∑ u ∈ coprimeModP p B,
        ∑ w ∈ coprimeModP p B, klMatrixCoeff p c (B + 1) α (σ u) w) / kirchhoffLamP p α := by
    unfold policySectionMass doobTimeReversedKernel
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun w _ => by field_simp [hp_pos.ne', hlam_pos.ne']
  have h2 : ∑ u ∈ coprimeModP p B,
        ∑ w ∈ coprimeModP p B, klMatrixCoeff p c (B + 1) α (σ u) w =
      ∑ u ∈ coprimeModP p B, klCycleSum p c B α (fun _ => 1) u := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have hkl := (klCycleSum_eq_sum_klMatrixCoeff p c (B + 1) α (fun _ => 1) (σ u)).symm
    rw [show B + 1 - 1 = B by omega] at hkl
    have hkl' : ∑ w ∈ coprimeModP p B, klMatrixCoeff p c (B + 1) α (σ u) w =
        klCycleSum p c (B + 1) α (fun _ => 1) (σ u) := by
      simpa only [mul_one] using hkl
    have hcmp := klCycleSum_lift_compat (p := p) (c := c) (m := B - 1) (k := B + 1) (α := α)
      hp hp_odd hc hBm1 hlt hα (fun _ => 1) (mem_liftFiber_iff.mp (hpol u hu)).1
    rw [show B - 1 + 1 = B by omega, (mem_liftFiber_iff.mp (hpol u hu)).2] at hcmp
    exact hkl'.trans hcmp
  have h3 : (∑ u ∈ coprimeModP p B, klCycleSum p c B α (fun _ => 1) u) / kirchhoffLamP p α =
      ((coprimeModP p B).card : ℝ) := by
    have hsum := klCycleSum_sum_eq_mul_lam (p := p) (c := c) (B := B - 1) (α := α)
      (v := fun _ => 1) hp hp_odd hc hBm1 hα
    rw [show B - 1 + 1 = B by omega] at hsum
    rw [hsum]; field_simp [hlam_pos.ne']
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard := coprimeModP_card_succ_eq hp hBm1
    rw [show B - 1 + 1 = B by omega] at hcard; exact hcard.symm
  rw [h1, h2, h3]
  have hne : ((coprimeModP p B).card : ℝ) ≠ 0 := by
    exact_mod_cast (coprimeModP_nonempty hp (by omega)).card_pos.ne'
  exact div_self hne

/-- **Theorem 2c (`policy_bellman_matrix_similarity_rev_kernel`):**
Exact `D_π` similarity `π_{B-1}(u) * (γ_B(σ u) * P_B(σ u, w)) = π_{B-1}(w) * (p * Q_B(w, σ u))`
on every active state `u` and lift `σ u`. -/
theorem policy_bellman_matrix_similarity_rev_kernel {p B u w : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hB : 1 ≤ B) (hα : 0 < α) {σ : ℕ → ℕ}
    (hpol : IsLiftPolicy p B σ) (hu : u ∈ coprimeModP p B)
    (hhu : 0 < statSyracuseDensity p c α (B - 1) u)
    (hhr : 0 < statSyracuseDensity p c α B (σ u)) :
    (statSyracuseDensity p c α (B - 1) u / ((coprimeModP p B).card : ℝ)) *
        (statStepRatio p c α B 1 (σ u) * doobPolicyKernel p c α B σ u w) =
      (statSyracuseDensity p c α (B - 1) w / ((coprimeModP p B).card : ℝ)) *
        ((p : ℝ) * doobTimeReversedKernel p c α B w (σ u)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hcard_pos : (0 : ℝ) < ((coprimeModP p B).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp hB).card_pos
  unfold statStepRatio doobPolicyKernel doobMarkovEntry doobTimeReversedKernel
  rw [show B + 1 - 1 = B by omega, (mem_liftFiber_iff.mp (hpol u hu)).2, ite_eq_right hhr.ne']
  field_simp [hp_pos.ne', hlam_pos.ne', hhu.ne', hhr.ne', hcard_pos.ne']

/-! ## 4. Generic Finite-Set KL, Log-Sum & Matrix-Power Helpers (Shared by `#666` Base/Core) -/

/-- Probability distribution on a finite set `S`. -/
def IsProbDistOn (S : Finset ℕ) (η : ℕ → ℝ) : Prop :=
  (∀ w ∈ S, 0 ≤ η w) ∧ ∑ w ∈ S, η w = 1

/-- Row-stochastic transition matrix on `S` (allowing zero rows outside support `η > 0`). -/
def IsActiveRowStochOn (S : Finset ℕ) (η : ℕ → ℝ) (R : ℕ → ℕ → ℝ) : Prop :=
  (∀ w ∈ S, ∀ u ∈ S, 0 ≤ R w u) ∧ ∀ w ∈ S, 0 < η w → ∑ u ∈ S, R w u = 1

/-- Stationary Markov chain `(η, R)` on `S` (handles zero-probability states cleanly). -/
def IsRevChainStationary (S : Finset ℕ) (η : ℕ → ℝ) (R : ℕ → ℕ → ℝ) : Prop :=
  IsProbDistOn S η ∧ IsActiveRowStochOn S η R ∧
  ∀ u ∈ S, ∑ w ∈ S, η w * R w u = η u

/-- One-step transition relative entropy `∑_{w, u ∈ S} η w * R w u * log(R w u / Q w u)`. -/
def chainStepKL (S : Finset ℕ) (η : ℕ → ℝ) (R Q : ℕ → ℕ → ℝ) : ℝ :=
  ∑ w ∈ S, ∑ u ∈ S, (η w * R w u) * Real.log (R w u / Q w u)

/-- State distribution relative entropy `∑_{u ∈ S} a u * log(a u / b u)`. -/
def stateDistKL (S : Finset ℕ) (a b : ℕ → ℝ) : ℝ :=
  ∑ u ∈ S, a u * Real.log (a u / b u)

/-- Matrix pushforward `(a R)(u) = ∑_{w ∈ S} a w * R w u`. -/
def pushDist (S : Finset ℕ) (a : ℕ → ℝ) (R : ℕ → ℕ → ℝ) (u : ℕ) : ℝ :=
  ∑ w ∈ S, a w * R w u

/-- `K`-step matrix power of `R` on `S`. -/
def matIterOn (S : Finset ℕ) (R : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, w, u => if w = u then 1 else 0
  | K + 1, w, u => ∑ x ∈ S, matIterOn S R K w x * R x u

lemma sum_mul_log_div_ge_sub (S : Finset ℕ) (a b : ℕ → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hsupp : ∀ i ∈ S, 0 < a i → 0 < b i) :
    (∑ i ∈ S, a i) - (∑ i ∈ S, b i) ≤ ∑ i ∈ S, a i * Real.log (a i / b i) := by
  have h1 : ∑ i ∈ S, a i * Real.log (b i / a i) ≤ ∑ i ∈ S, (b i - a i) :=
    Finset.sum_le_sum fun i hi => by
      by_cases h0 : a i = 0
      · rw [h0, zero_mul, sub_zero]; exact hb i hi
      · have hai : 0 < a i := lt_of_le_of_ne (ha i hi) (Ne.symm h0)
        have hbi : 0 < b i := hsupp i hi hai
        have hl := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos hbi hai)) hai.le
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hai.ne'] at hl; exact hl
  have hneg : ∑ i ∈ S, a i * Real.log (a i / b i) =
      -(∑ i ∈ S, a i * Real.log (b i / a i)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_neg, ← Real.log_inv, inv_div]
  rw [Finset.sum_sub_distrib] at h1; linarith

lemma log_sum_ineq_on (S : Finset ℕ) (a b : ℕ → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hsupp : ∀ i ∈ S, 0 < a i → 0 < b i) :
    (∑ i ∈ S, a i) * Real.log ((∑ i ∈ S, a i) / (∑ i ∈ S, b i)) ≤
      ∑ i ∈ S, a i * Real.log (a i / b i) := by
  set A := ∑ i ∈ S, a i; set Bm := ∑ i ∈ S, b i
  by_cases hA0 : A = 0
  · rw [hA0, zero_mul]; refine le_of_eq (Finset.sum_eq_zero fun i hi => ?_).symm
    rw [(Finset.sum_eq_zero_iff_of_nonneg ha).mp hA0 i hi, zero_mul]
  · have hA : 0 < A := lt_of_le_of_ne (Finset.sum_nonneg ha) (Ne.symm hA0)
    have hBm : 0 < Bm := by
      have hex : ∃ i ∈ S, 0 < a i := by
        by_contra h; push Not at h; linarith [Finset.sum_nonpos h]
      rcases hex with ⟨i₀, hi₀, hi⟩
      exact lt_of_lt_of_le (hsupp i₀ hi₀ hi) (Finset.single_le_sum hb hi₀)
    have hsub := sum_mul_log_div_ge_sub S (fun i => a i / A) (fun i => b i / Bm)
      (fun i hi => div_nonneg (ha i hi) hA.le) (fun i hi => div_nonneg (hb i hi) hBm.le)
      (fun i hi hp => div_pos (hsupp i hi (pos_of_mul_pos_left
        (by simpa [div_eq_mul_inv] using hp) (inv_nonneg.mpr hA.le))) hBm)
    rw [← Finset.sum_div, ← Finset.sum_div, div_self hA.ne', div_self hBm.ne', sub_self] at hsub
    have hmul := mul_le_mul_of_nonneg_left hsub hA.le
    rw [mul_zero, Finset.mul_sum] at hmul
    have hrew : ∑ i ∈ S, A * (a i / A * Real.log (a i / A / (b i / Bm))) =
        (∑ i ∈ S, a i * Real.log (a i / b i)) - A * Real.log (A / Bm) := by
      rw [show A * Real.log (A / Bm) = ∑ i ∈ S, a i * Real.log (A / Bm) from Finset.sum_mul S a (Real.log (A / Bm)),
          ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      by_cases h0 : a i = 0
      · simp [h0]
      · have hai : 0 < a i := lt_of_le_of_ne (ha i hi) (Ne.symm h0)
        have hbi : 0 < b i := hsupp i hi hai
        rw [← mul_assoc, mul_div_cancel₀ _ hA.ne', ← mul_sub]; congr 1
        rw [show a i / A / (b i / Bm) = (a i / b i) / (A / Bm) by
              field_simp [hA.ne', hBm.ne', hbi.ne'],
            Real.log_div (div_pos hai hbi).ne' (div_pos hA hBm).ne']
    linarith

lemma chainStepKL_nonneg_of_subprob (S : Finset ℕ) (η : ℕ → ℝ) (R Q : ℕ → ℕ → ℝ)
    (hstat : IsRevChainStationary S η R)
    (hQ_nn : ∀ w ∈ S, ∀ u ∈ S, 0 ≤ Q w u)
    (hQ_le : ∀ w ∈ S, ∑ u ∈ S, Q w u ≤ 1)
    (hsupp : ∀ w ∈ S, ∀ u ∈ S, 0 < η w * R w u → 0 < Q w u) :
    0 ≤ chainStepKL S η R Q := by
  unfold chainStepKL
  refine Finset.sum_nonneg fun w hw => ?_
  by_cases h0 : η w = 0
  · exact le_of_eq (Finset.sum_eq_zero fun u _ => by simp [h0]).symm
  · have hw_pos : 0 < η w := lt_of_le_of_ne (hstat.1.1 w hw) (Ne.symm h0)
    have hlog := sum_mul_log_div_ge_sub S (fun u => R w u) (fun u => Q w u)
      (fun u hu => hstat.2.1.1 w hw u hu) (fun u hu => hQ_nn w hw u hu)
      (fun u hu hRu => hsupp w hw u hu (mul_pos hw_pos hRu))
    have hsumR := hstat.2.1.2 w hw hw_pos
    have hsumQ := hQ_le w hw
    have hrow_nn : 0 ≤ ∑ u ∈ S, R w u * Real.log (R w u / Q w u) := by linarith
    have heq : ∑ u ∈ S, (η w * R w u) * Real.log (R w u / Q w u) =
        η w * ∑ u ∈ S, R w u * Real.log (R w u / Q w u) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
    rw [heq]; exact mul_nonneg hw_pos.le hrow_nn

lemma matIterOn_nonneg (S : Finset ℕ) (R : ℕ → ℕ → ℝ)
    (hR : ∀ w ∈ S, ∀ u ∈ S, 0 ≤ R w u) :
    ∀ K : ℕ, ∀ w ∈ S, ∀ u ∈ S, 0 ≤ matIterOn S R K w u
  | 0, _, _, _, _ => by unfold matIterOn; split_ifs <;> linarith
  | K + 1, w, hw, u, hu =>
      Finset.sum_nonneg fun x hx => mul_nonneg (matIterOn_nonneg S R hR K w hw x hx) (hR x hx u hu)

lemma matIterOn_stat_eta (S : Finset ℕ) (η : ℕ → ℝ) (R : ℕ → ℕ → ℝ)
    (hstat : IsRevChainStationary S η R) :
    ∀ K : ℕ, ∀ u ∈ S, ∑ w ∈ S, η w * matIterOn S R K w u = η u
  | 0, u, hu => by
      simp only [matIterOn]
      rw [Finset.sum_eq_single u (fun w _ hne => by rw [ite_eq_right hne, mul_zero])
            (fun h => absurd hu h), ite_eq_left rfl, mul_one]
  | K + 1, u, hu => by
      unfold matIterOn; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have h1 : ∀ x ∈ S, ∑ w ∈ S, η w * (matIterOn S R K w x * R x u) = η x * R x u := fun x hx => by
        calc ∑ w ∈ S, η w * (matIterOn S R K w x * R x u)
            = (∑ w ∈ S, η w * matIterOn S R K w x) * R x u := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun w _ => by ring
          _ = η x * R x u := by rw [matIterOn_stat_eta S η R hstat K x hx]
      rw [Finset.sum_congr rfl h1, hstat.2.2 u hu]

lemma matIterOn_supp (S : Finset ℕ) (η : ℕ → ℝ) (R M : ℕ → ℕ → ℝ)
    (hstat : IsRevChainStationary S η R) (hM : ∀ w ∈ S, ∀ u ∈ S, 0 ≤ M w u)
    (hsupp : ∀ w ∈ S, ∀ u ∈ S, 0 < η w * R w u → 0 < M w u) :
    ∀ K : ℕ, ∀ w ∈ S, 0 < η w → ∀ u ∈ S, 0 < matIterOn S R K w u → 0 < matIterOn S M K w u
  | 0, w, _, _, u, _, hpos => by unfold matIterOn at hpos ⊢; split_ifs at hpos ⊢ <;> linarith
  | K + 1, w, hw, hw_pos, u, hu, hpos => by
      unfold matIterOn at hpos ⊢
      have hex : ∃ x ∈ S, 0 < matIterOn S R K w x * R x u := by
        by_contra hall; push Not at hall; linarith [Finset.sum_nonpos fun x hx => hall x hx]
      rcases hex with ⟨x₀, hx₀, hp0⟩
      have hRK_nn := matIterOn_nonneg S R hstat.2.1.1 K w hw x₀ hx₀
      have hRx_pos : 0 < R x₀ u := pos_of_mul_pos_right hp0 hRK_nn
      have hRK_pos : 0 < matIterOn S R K w x₀ := pos_of_mul_pos_left hp0 (hstat.2.1.1 x₀ hx₀ u hu)
      have hx_pos : 0 < η x₀ := by
        rw [← matIterOn_stat_eta S η R hstat K x₀ hx₀]
        exact lt_of_lt_of_le (mul_pos hw_pos hRK_pos)
          (Finset.single_le_sum (fun z hz =>
            mul_nonneg (hstat.1.1 z hz) (matIterOn_nonneg S R hstat.2.1.1 K z hz x₀ hx₀)) hw)
      have hMK_pos := matIterOn_supp S η R M hstat hM hsupp K w hw hw_pos x₀ hx₀ hRK_pos
      have hMx_pos := hsupp x₀ hx₀ u hu (mul_pos hx_pos hRx_pos)
      exact lt_of_lt_of_le (mul_pos hMK_pos hMx_pos)
        (Finset.single_le_sum (fun x hx => mul_nonneg (matIterOn_nonneg S M hM K w hw x hx) (hM x hx u hu)) hx₀)

lemma stateDistKL_avg_convex (S : Finset ℕ) (η b : ℕ → ℝ) (F : ℕ → ℕ → ℝ)
    (hη : IsProbDistOn S η) (hb : ∀ u ∈ S, 0 ≤ b u) (hF : ∀ w ∈ S, ∀ u ∈ S, 0 ≤ F w u)
    (hsupp : ∀ w ∈ S, 0 < η w → ∀ u ∈ S, 0 < F w u → 0 < b u) :
    stateDistKL S (fun u => ∑ w ∈ S, η w * F w u) b ≤
      ∑ w ∈ S, η w * stateDistKL S (fun u => F w u) b := by
  unfold stateDistKL
  have hpt : ∀ u ∈ S,
      (∑ w ∈ S, η w * F w u) * Real.log ((∑ w ∈ S, η w * F w u) / b u) ≤
        ∑ w ∈ S, η w * (F w u * Real.log (F w u / b u)) := fun u hu => by
    have h := log_sum_ineq_on S (fun w => η w * F w u) (fun w => η w * b u)
      (fun w hw => mul_nonneg (hη.1 w hw) (hF w hw u hu))
      (fun w hw => mul_nonneg (hη.1 w hw) (hb u hu))
      (fun w hw hp => mul_pos (pos_of_mul_pos_left hp (hF w hw u hu))
        (hsupp w hw (pos_of_mul_pos_left hp (hF w hw u hu)) u hu
          (pos_of_mul_pos_right hp (hη.1 w hw))))
    rw [show ∑ w ∈ S, η w * b u = b u by rw [← Finset.sum_mul, hη.2, one_mul]] at h
    refine h.trans_eq (Finset.sum_congr rfl fun w hw => ?_)
    by_cases hw0 : η w = 0
    · simp [hw0]
    · have hw_pos : 0 < η w := lt_of_le_of_ne (hη.1 w hw) (Ne.symm hw0)
      rw [mul_div_mul_left _ _ hw_pos.ne', mul_assoc]
  refine (Finset.sum_le_sum hpt).trans_eq ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm

end

end CollatzAnalytic.KrasikovDoobAdjointRevProjBase

-- APAF Bioinformatics | KrasikovDoobAdjointRevProjBase.lean | Approved | 2026-12-25