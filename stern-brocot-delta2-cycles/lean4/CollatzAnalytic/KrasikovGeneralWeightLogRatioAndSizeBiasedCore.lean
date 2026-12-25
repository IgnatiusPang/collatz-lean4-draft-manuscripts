/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovGeneralWeightLogRatioBase

/-!
# Zero-TV Eigenmeasure Defect Floor & Size-Biased `π₁` Log-Jensen Core (`#657` Core)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) theorems bypassing `DE-0385`:

1. `klCycleSum_nu_log_master_recovers_haar`: recovers `#656`'s exact Haar identity at constant `ν`.
2. `eigenmeasure_log_shift_cap_implies_nu_defect_floor`: zero-TV log-ratio cap, Jensen mean,
   and Markov-to-defect floor for any sub-eigenmeasure `(ν, μ₁)` obeying
   `nuLogShiftDefect p B c α₁ α₂ ν v ≤ M`.
3. `sizeBiased_pi1_log_jensen_lower`: unconditional lower bound
   `log (kirchhoffLamP p α) + KL(π₁ || μ_Haar) ≤ E_{π₁}[log h] - mean(log v)`.
4. Principal declaration `#657`: `krasikov_general_weight_log_ratio_and_size_biased_core`.
-/

namespace CollatzAnalytic.KrasikovGeneralWeightLogRatioAndSizeBiasedCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovHenselAndPositivityBase
open CollatzAnalytic.KrasikovStrictSubadditivityDefectBase
open CollatzAnalytic.KrasikovFiniteLevelStrictGapBase
open CollatzAnalytic.KrasikovHaarLogRatioConservationBase
open CollatzAnalytic.KrasikovGeneralWeightLogRatioBase

/-! ## 1. Local Helpers -/

private lemma coprimeModP_card_succ_gw {p B : ℕ} (hp : p.Prime) (hB : 1 ≤ B) :
    (coprimeModP p (B + 1)).card = p * (coprimeModP p B).card := by
  have hc : ∀ k, 1 ≤ k → (coprimeModP p k).card = Nat.totient (p ^ k) := fun k hk => by
    rw [Nat.totient_eq_card_coprime]
    congr 1; ext u; simp only [coprimeModP_mem_iff, Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun _ => ?_
    rw [Nat.coprime_pow_left_iff (by omega : 0 < k), hp.coprime_iff_not_dvd]
    exact ⟨fun hne hd => hne (Nat.mod_eq_zero_of_dvd hd), fun hnd hz => hnd (Nat.dvd_of_mod_eq_zero hz)⟩
  rw [hc (B + 1) (by omega), hc B hB,
      Nat.totient_prime_pow hp (by omega : 0 < B + 1),
      Nat.totient_prime_pow hp (by omega : 0 < B)]
  have hpow : p ^ (B + 1 - 1) = p * p ^ (B - 1) := by
    rw [show B + 1 - 1 = (B - 1) + 1 by omega, pow_succ']
  rw [hpow]; ring

private lemma convexOn_log_one_add_exp_neg_gw :
    ConvexOn ℝ Set.univ (fun y : ℝ => Real.log (1 + Real.exp (-y))) := by
  let g : ℝ → ℝ := fun y => Real.log (1 + Real.exp (-y))
  let g' : ℝ → ℝ := fun y => -(1 + Real.exp y)⁻¹
  have hd1 : ∀ y : ℝ, HasDerivAt g (g' y) y := fun y => by
    have h1 : HasDerivAt (fun z : ℝ => 1 + Real.exp (-z)) (-Real.exp (-y)) y := by
      simpa using ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)).const_add 1
    have hpos : 1 + Real.exp (-y) ≠ 0 := by linarith [Real.exp_pos (-y)]
    exact (h1.log hpos).congr_deriv (by
      dsimp [g']
      have hmul : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      field_simp [hpos, (by linarith [Real.exp_pos y] : 1 + Real.exp y ≠ 0)]
      nlinarith [hmul])
  have hd2 : ∀ y : ℝ, HasDerivAt g' (Real.exp y / (1 + Real.exp y) ^ 2) y := fun y => by
    have h1 : HasDerivAt (fun z : ℝ => 1 + Real.exp z) (Real.exp y) y :=
      (Real.hasDerivAt_exp y).const_add 1
    have hpos : 1 + Real.exp y ≠ 0 := by linarith [Real.exp_pos y]
    exact (h1.inv hpos).neg.congr_deriv (by field_simp [hpos])
  refine convexOn_of_deriv2_nonneg convex_univ
    (continuous_iff_continuousAt.mpr fun y => (hd1 y).continuousAt).continuousOn
    (fun y _ => (hd1 y).differentiableAt.differentiableWithinAt)
    (fun y _ => by
      have heq : deriv g = g' := funext fun z => (hd1 z).deriv
      rw [heq]; exact (hd2 y).differentiableAt.differentiableWithinAt)
    (fun y _ => by
      have heq : deriv g = g' := funext fun z => (hd1 z).deriv
      rw [Function.iterate_succ_apply', Function.iterate_one, heq, (hd2 y).deriv]
      positivity)

/-! ## 2. Recovery of `#656` Haar Conservation at Constant `ν` -/

theorem klCycleSum_nu_log_master_recovers_haar {p B : ℕ} {c : ℤ} {α₁ α₂ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (hB : 1 ≤ B) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hv_pos : ∀ u ∈ coprimeModP p B, 0 < v u) :
    ((coprimeModP p B).card : ℝ)⁻¹ *
      ∑ u ∈ coprimeModP p B, Real.log (1 + (klChildRatio p c B α₂ v u)⁻¹) =
      (p : ℝ) * α₂ * Real.log 2 := by
  set C := coprimeModP p B
  set a : ℝ := ((coprimeModP p (B + 1)).card : ℝ)⁻¹
  have hh_pos : ∀ r ∈ coprimeModP p (B + 1), 0 < klCycleSum p c (B + 1) α₂ v r := fun r hr =>
    klCycleSum_pos_of_orderOf_eq_totient hp hp_odd hc hord2 hB hα₂ hv_pos hr
  have hm := klCycleSum_nu_log_one_add_inv_ratio_master_identity
    (ν := fun _ _ => a) hp hp_odd hc hB hα₁ hα₂ hv_pos hh_pos
  have hdl_zero : nuLogShiftDefect p B c α₁ α₂ (fun _ _ => a) v = 0 := by
    unfold nuLogShiftDefect; dsimp only
    have hconst : ∀ r ∈ coprimeModP p (B + 1),
        profiniteNuToSigma p α₁ (fun _ _ => a) (B + 1) r = a := fun r _ =>
      profiniteNuToSigma_const_eq hp hα₁ r
    have hsig_sum : ∑ r ∈ coprimeModP p (B + 1),
          profiniteNuToSigma p α₁ (fun _ _ => a) (B + 1) r *
            Real.log (klCycleSum p c (B + 1) α₂ v (mul2PowP p (B + 1) 1 r)) =
        a * ∑ r ∈ coprimeModP p (B + 1),
          Real.log (klCycleSum p c (B + 1) α₂ v (mul2PowP p (B + 1) 1 r)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r hr => by rw [hconst r hr]
    have hreidx : ∑ r ∈ coprimeModP p (B + 1),
          Real.log (klCycleSum p c (B + 1) α₂ v (mul2PowP p (B + 1) 1 r)) =
        ∑ r ∈ coprimeModP p (B + 1), Real.log (klCycleSum p c (B + 1) α₂ v r) :=
      Finset.sum_nbij (mul2PowP p (B + 1) 1)
        (fun _ hr => mul2PowP_mem hp hp_odd (by omega) hr)
        (fun _ hr₁ _ hr₂ heq => by
          have h := congrArg (div2PowP p (B + 1) 1) heq
          rwa [div2PowP_mul2PowP hp hp_odd hr₁, div2PowP_mul2PowP hp hp_odd hr₂] at h)
        (fun r hr => ⟨div2PowP p (B + 1) 1 r, div2PowP_mem hp hp_odd (by omega) hr,
          mul2PowP_div2PowP hp hp_odd hr⟩)
        (fun _ _ => rfl)
    rw [hsig_sum, ← Finset.mul_sum, hreidx, sub_self]
  have hcard1_pos : (0 : ℝ) < ((coprimeModP p (B + 1)).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp (by omega)).card_pos
  have hsum_nu : ∑ _r ∈ coprimeModP p (B + 1), a = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard1_pos.ne']
  have hcol : ∀ u ∈ C,
      ∑ r ∈ coprimeModP p (B + 1), a * klMatrixCoeff p c (B + 1) α₁ r u =
      kirchhoffLamP p α₁ * (C.card : ℝ)⁻¹ := fun u hu => by
    rw [← Finset.mul_sum, klMatrixCoeff_col_sum hp hp_odd hc hB hα₁ hu]
    dsimp [a]; rw [coprimeModP_card_succ_gw hp hB, Nat.cast_mul]
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp [hp_ne]; rfl
  rw [hdl_zero, mul_zero, add_zero, hsum_nu, mul_one,
      Finset.sum_congr rfl fun u hu => by rw [hcol u hu],
      show ∑ u ∈ C, kirchhoffLamP p α₁ * (C.card : ℝ)⁻¹ * Real.log (1 + (klChildRatio p c B α₂ v u)⁻¹) =
        kirchhoffLamP p α₁ * ((C.card : ℝ)⁻¹ * ∑ u ∈ C, Real.log (1 + (klChildRatio p c B α₂ v u)⁻¹)) by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring] at hm
  have hlam_pos := kirchhoffLamP_pos hp hα₁
  nlinarith [hm, hlam_pos]

/-! ## 3. Zero-TV Eigenmeasure Jensen-Mean & Markov-to-Defect Floor -/

/-- **Zero-TV Eigenmeasure Log-Ratio, Jensen-Mean, and Markov-to-Defect Floor (`0` Axioms):**
Replaces `#656`'s `TV ≤ 1 - δ` hypothesis (blocked by `DE-0385`) with any log-shift cap
`nuLogShiftDefect p B c α₁ α₂ ν v ≤ M`. -/
theorem eigenmeasure_log_shift_cap_implies_nu_defect_floor
    {p B : ℕ} {c : ℤ} {α₁ α₂ t μ₁ M : ℝ} {ν : ℕ → ℕ → ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (hB : 1 ≤ B) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (ht0 : 0 < t) (ht1 : t < 1) (hμ₁ : 0 < μ₁)
    (hv_pos : ∀ u ∈ coprimeModP p B, 0 < v u)
    (hν_nn : ∀ u ∈ coprimeModP p B, 0 ≤ ν B u)
    (hν_sum : ∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r = 1)
    (hproj : ∀ u ∈ coprimeModP p B,
      ∑ r ∈ (coprimeModP p (B + 1)).filter (fun r => r % p ^ B = u), ν (B + 1) r = ν B u)
    (hsup : ∀ u ∈ coprimeModP p B,
      μ₁ * ν B u ≤ ∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * klMatrixCoeff p c (B + 1) α₁ r u)
    (hcap : nuLogShiftDefect p B c α₁ α₂ ν v ≤ M)
    (hC_pos : 0 < ((p : ℝ) * kirchhoffLamP p α₁ * (α₂ * Real.log 2) + ((p : ℝ) / 2) ^ α₁ * M) / μ₁) :
    let C := ((p : ℝ) * kirchhoffLamP p α₁ * (α₂ * Real.log 2) + ((p : ℝ) / 2) ^ α₁ * M) / μ₁
    (∑ u ∈ coprimeModP p B, ν B u * Real.log (1 + (klChildRatio p c B α₂ v u)⁻¹) ≤ C) ∧
    ((Real.exp C - 1)⁻¹ ≤ ∑ u ∈ coprimeModP p B, ν B u * klChildRatio p c B α₂ v u) ∧
    (∀ θ : ℝ, 1 < θ →
      (1 - θ⁻¹) * rpowDefectPhi t ((Real.exp (θ * C) - 1)⁻¹) ≤
        ∑ u ∈ coprimeModP p B, ν B u * rpowDefectPhi t (klChildRatio p c B α₂ v u)) := by
  set C := ((p : ℝ) * kirchhoffLamP p α₁ * (α₂ * Real.log 2) + ((p : ℝ) / 2) ^ α₁ * M) / μ₁
  set S := coprimeModP p B
  have hh_pos : ∀ r ∈ coprimeModP p (B + 1), 0 < klCycleSum p c (B + 1) α₂ v r := fun r hr =>
    klCycleSum_pos_of_orderOf_eq_totient hp hp_odd hc hord2 hB hα₂ hv_pos hr
  have hR_pos : ∀ u ∈ S, 0 < klChildRatio p c B α₂ v u := fun u hu =>
    div_pos (hh_pos _ (mul2PowP_mem hp hp_odd (by omega) (oddChildModP_mem_loc hp hp_odd hc (by omega))))
      (mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) α₂) (hv_pos u hu))
  have hνB_sum : ∑ u ∈ S, ν B u = 1 := by
    have hmaps : ∀ r ∈ coprimeModP p (B + 1), r % p ^ B ∈ S := fun r hr => by
      have hrm := coprimeModP_mem_iff.mp hr
      refine coprimeModP_mem_iff.mpr ⟨Nat.mod_lt r (pow_pos hp.pos B), ?_⟩
      rw [Nat.mod_mod_of_dvd r (dvd_pow_self p (by omega : B ≠ 0))]; exact hrm.2
    rw [← Finset.sum_congr rfl hproj, Finset.sum_fiberwise_of_maps_to hmaps, hν_sum]
  have hm := klCycleSum_nu_log_one_add_inv_ratio_master_identity
    (ν := ν) hp hp_odd hc hB hα₁ hα₂ hv_pos hh_pos
  have hlog_nn : ∀ u ∈ S, 0 ≤ Real.log (1 + (klChildRatio p c B α₂ v u)⁻¹) := fun u hu =>
    Real.log_nonneg (by linarith [inv_pos.mpr (hR_pos u hu)])
  have h1 : ∑ u ∈ S, ν B u * Real.log (1 + (klChildRatio p c B α₂ v u)⁻¹) ≤ C := by
    have hle_lhs : μ₁ * ∑ u ∈ S, ν B u * Real.log (1 + (klChildRatio p c B α₂ v u)⁻¹) ≤
        ∑ u ∈ S, (∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * klMatrixCoeff p c (B + 1) α₁ r u) *
          Real.log (1 + (klChildRatio p c B α₂ v u)⁻¹) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun u hu => by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hsup u hu) (hlog_nn u hu)
    have hwo_nn : 0 ≤ ((p : ℝ) / 2) ^ α₁ := Real.rpow_nonneg (by positivity) _
    rw [hm, hν_sum, mul_one] at hle_lhs
    have hup : μ₁ * ∑ u ∈ S, ν B u * Real.log (1 + (klChildRatio p c B α₂ v u)⁻¹) ≤
        (p : ℝ) * kirchhoffLamP p α₁ * (α₂ * Real.log 2) + ((p : ℝ) / 2) ^ α₁ * M :=
      hle_lhs.trans (by linarith [mul_le_mul_of_nonneg_left hcap hwo_nn])
    exact (le_div_iff₀' hμ₁).mpr hup
  have h2 : (Real.exp C - 1)⁻¹ ≤ ∑ u ∈ S, ν B u * klChildRatio p c B α₂ v u := by
    set ybar : ℝ := ∑ u ∈ S, ν B u * Real.log (klChildRatio p c B α₂ v u)
    have hj1 := convexOn_log_one_add_exp_neg_gw.map_sum_le hν_nn hνB_sum
      (fun u _ => Set.mem_univ (Real.log (klChildRatio p c B α₂ v u)))
    simp only [smul_eq_mul] at hj1
    have hsimp1 : ∑ u ∈ S, ν B u * Real.log (1 + Real.exp (-Real.log (klChildRatio p c B α₂ v u))) =
        ∑ u ∈ S, ν B u * Real.log (1 + (klChildRatio p c B α₂ v u)⁻¹) :=
      Finset.sum_congr rfl fun u hu => by rw [Real.exp_neg, Real.exp_log (hR_pos u hu)]
    have hexp_le : 1 + Real.exp (-ybar) ≤ Real.exp C :=
      (Real.log_le_log_iff (by linarith [Real.exp_pos (-ybar)]) (Real.exp_pos C)).mp
        (by rw [Real.log_exp]; linarith [hj1, hsimp1, h1])
    have hlb : (Real.exp C - 1)⁻¹ ≤ Real.exp ybar := by
      rw [Real.exp_neg] at hexp_le
      have hinv := inv_anti₀ (inv_pos.mpr (Real.exp_pos ybar)) (by linarith : (Real.exp ybar)⁻¹ ≤ Real.exp C - 1)
      rwa [inv_inv] at hinv
    have hj2 := convexOn_exp.map_sum_le hν_nn hνB_sum
      (fun u _ => Set.mem_univ (Real.log (klChildRatio p c B α₂ v u)))
    simp only [smul_eq_mul] at hj2
    have hsimp2 : ∑ u ∈ S, ν B u * Real.exp (Real.log (klChildRatio p c B α₂ v u)) =
        ∑ u ∈ S, ν B u * klChildRatio p c B α₂ v u :=
      Finset.sum_congr rfl fun u hu => by rw [Real.exp_log (hR_pos u hu)]
    exact hlb.trans (hj2.trans_eq hsimp2)
  have h3 : ∀ θ : ℝ, 1 < θ →
      (1 - θ⁻¹) * rpowDefectPhi t ((Real.exp (θ * C) - 1)⁻¹) ≤
        ∑ u ∈ S, ν B u * rpowDefectPhi t (klChildRatio p c B α₂ v u) := fun θ hθ => by
    have hθ0 : 0 < θ := by linarith
    set r_cut : ℝ := (Real.exp (θ * C) - 1)⁻¹
    set E := S.filter (fun u => r_cut ≤ klChildRatio p c B α₂ v u)
    set F := S.filter (fun u => ¬ (r_cut ≤ klChildRatio p c B α₂ v u))
    have hrcut_pos : 0 < r_cut := inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hθ0 hC_pos)))
    have hpsi_nn : 0 ≤ rpowDefectPhi t r_cut := (rpowDefectPhi_pos ht0 ht1 hrcut_pos).le
    have hF_lb : ∀ u ∈ F, θ * C ≤ Real.log (1 + (klChildRatio p c B α₂ v u)⁻¹) := fun u hu => by
      rcases Finset.mem_filter.mp hu with ⟨huS, hlt⟩
      push Not at hlt
      have hinv := inv_anti₀ (hR_pos u huS) hlt.le
      rw [inv_inv] at hinv
      have hlg := Real.log_le_log (Real.exp_pos (θ * C)) (by linarith : Real.exp (θ * C) ≤ 1 + (klChildRatio p c B α₂ v u)⁻¹)
      rwa [Real.log_exp] at hlg
    have hF_mass_mul : (∑ u ∈ F, ν B u) * (θ * C) ≤ C :=
      calc (∑ u ∈ F, ν B u) * (θ * C)
          = ∑ u ∈ F, ν B u * (θ * C) := Finset.sum_mul _ _ _
        _ ≤ ∑ u ∈ F, ν B u * Real.log (1 + (klChildRatio p c B α₂ v u)⁻¹) :=
              Finset.sum_le_sum fun u hu =>
                mul_le_mul_of_nonneg_left (hF_lb u hu) (hν_nn u (Finset.filter_subset _ _ hu))
        _ ≤ ∑ u ∈ S, ν B u * Real.log (1 + (klChildRatio p c B α₂ v u)⁻¹) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u hu _ =>
                mul_nonneg (hν_nn u hu) (hlog_nn u hu)
        _ ≤ C := h1
    have hF_mass : ∑ u ∈ F, ν B u ≤ θ⁻¹ := by
      have hmul : (∑ u ∈ F, ν B u) * θ ≤ 1 := by nlinarith [hF_mass_mul, hC_pos]
      have h2' := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hθ0.le)
      rwa [mul_assoc, mul_inv_cancel₀ hθ0.ne', mul_one, one_mul] at h2'
    have hpart : (∑ u ∈ E, ν B u) + (∑ u ∈ F, ν B u) = ∑ u ∈ S, ν B u :=
      Finset.sum_filter_add_sum_filter_not S (fun u => r_cut ≤ klChildRatio p c B α₂ v u) (ν B)
    have hE_mass : 1 - θ⁻¹ ≤ ∑ u ∈ E, ν B u := by linarith [hF_mass, hpart, hνB_sum]
    calc (1 - θ⁻¹) * rpowDefectPhi t r_cut
        ≤ (∑ u ∈ E, ν B u) * rpowDefectPhi t r_cut := mul_le_mul_of_nonneg_right hE_mass hpsi_nn
      _ = ∑ u ∈ E, ν B u * rpowDefectPhi t r_cut := Finset.sum_mul _ _ _
      _ ≤ ∑ u ∈ E, ν B u * rpowDefectPhi t (klChildRatio p c B α₂ v u) :=
            Finset.sum_le_sum fun u hu =>
              mul_le_mul_of_nonneg_left
                ((rpowDefectPhi_strictMonoOn ht0 ht1).monotoneOn
                  (Set.mem_Ici.mpr hrcut_pos.le)
                  (Set.mem_Ici.mpr (hrcut_pos.le.trans (Finset.mem_filter.mp hu).2))
                  (Finset.mem_filter.mp hu).2)
                (hν_nn u (Finset.filter_subset _ _ hu))
      _ ≤ ∑ u ∈ S, ν B u * rpowDefectPhi t (klChildRatio p c B α₂ v u) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u hu _ =>
              mul_nonneg (hν_nn u hu) (rpowDefectPhi_nonneg ht0 ht1.le (hR_pos u hu).le)
  exact ⟨h1, h2, h3⟩

/-! ## 4. Unconditional Size-Biased `π₁` Log-Jensen Lower Bound -/

/-- **Unconditional Size-Biased `π₁` Log-Jensen Lower Bound (`0` Axioms):**
With `S_r = klCycleSum p c (B + 1) α 1 r` and `π₁ r = S_r / ∑_s S_s`, concavity of `log` yields
`log (kirchhoffLamP p α) + KL(π₁ || μ_Haar) ≤ E_{π₁}[log h] - mean(log v)`. -/
theorem sizeBiased_pi1_log_jensen_lower {p B : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (hB : 1 ≤ B) (hα : 0 < α) (hv_pos : ∀ u ∈ coprimeModP p B, 0 < v u) :
    let R := coprimeModP p (B + 1)
    let S := fun r => klCycleSum p c (B + 1) α (fun _ => 1) r
    let Z := ∑ s ∈ R, S s
    let π₁ := fun r => S r / Z
    Real.log (kirchhoffLamP p α) + finsetKLHaar R π₁ ≤
      (∑ r ∈ R, π₁ r * Real.log (klCycleSum p c (B + 1) α v r)) -
        ((coprimeModP p B).card : ℝ)⁻¹ * ∑ u ∈ coprimeModP p B, Real.log (v u) := by
  set R := coprimeModP p (B + 1)
  set U := coprimeModP p B
  set S := fun r => klCycleSum p c (B + 1) α (fun _ => 1) r
  set Z := ∑ s ∈ R, S s
  set π₁ := fun r => S r / Z
  have hS_pos : ∀ r ∈ R, 0 < S r := fun r hr =>
    klCycleSum_pos_of_orderOf_eq_totient hp hp_odd hc hord2 hB hα (fun _ _ => one_pos) hr
  have hcardU_pos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (coprimeModP_nonempty hp hB).card_pos
  have hZ_eq : Z = (p : ℝ) * kirchhoffLamP p α * (U.card : ℝ) := by
    have h := klCycleSum_sum_eq_mul_lam (c := c) (v := fun _ => 1) hp hp_odd hc hB hα
    simpa [Z, S, R, U, Finset.sum_const, nsmul_eq_mul] using h
  have hZ_eq_cardR : Z = kirchhoffLamP p α * (R.card : ℝ) := by
    rw [hZ_eq, coprimeModP_card_succ_gw hp hB, Nat.cast_mul]; ring
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hcardR_pos : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast (coprimeModP_nonempty hp (by omega)).card_pos
  have hZ_pos : 0 < Z := by rw [hZ_eq_cardR]; exact mul_pos hlam_pos hcardR_pos
  have hπ_pos : ∀ r ∈ R, 0 < π₁ r := fun r hr => div_pos (hS_pos r hr) hZ_pos
  have hlog_lhs : Real.log (kirchhoffLamP p α) + finsetKLHaar R π₁ =
      ∑ r ∈ R, π₁ r * Real.log (S r) := by
    have hπ_sum : ∑ r ∈ R, π₁ r = 1 := by
      dsimp [π₁]; rw [← Finset.sum_div]; exact div_self hZ_pos.ne'
    unfold finsetKLHaar
    calc Real.log (kirchhoffLamP p α) + ∑ r ∈ R, π₁ r * Real.log ((R.card : ℝ) * π₁ r)
        = (∑ r ∈ R, π₁ r * Real.log (kirchhoffLamP p α)) +
            ∑ r ∈ R, π₁ r * Real.log ((R.card : ℝ) * π₁ r) := by
            rw [← Finset.sum_mul, hπ_sum, one_mul]
      _ = ∑ r ∈ R, π₁ r * (Real.log (kirchhoffLamP p α) + Real.log ((R.card : ℝ) * π₁ r)) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ r ∈ R, π₁ r * Real.log (S r) := by
            refine Finset.sum_congr rfl fun r hr => ?_
            rw [← Real.log_mul hlam_pos.ne' (mul_pos hcardR_pos (hπ_pos r hr)).ne']
            congr 2; dsimp [π₁]; rw [hZ_eq_cardR]; field_simp [hlam_pos.ne', hcardR_pos.ne']
  have hsum_pt : ∑ r ∈ R, π₁ r * (Real.log (klCycleSum p c (B + 1) α v r) - Real.log (S r)) ≥
      (U.card : ℝ)⁻¹ * ∑ u ∈ U, Real.log (v u) := by
    have hpt2 : ∀ r ∈ R,
        (S r)⁻¹ * ∑ u ∈ U, klMatrixCoeff p c (B + 1) α r u * Real.log (v u) ≤
          Real.log (klCycleSum p c (B + 1) α v r) - Real.log (S r) := fun r hr => by
      have hord_k := orderOf_two_mod_p_pow_eq_totient_of_sq hp hp_odd hord2 (B + 1) (by omega)
      have hS_eq : S r = ∑ u ∈ U, klMatrixCoeff p c (B + 1) α r u := by
        dsimp [S]; rw [klCycleSum_eq_sum_klMatrixCoeff, show B + 1 - 1 = B by omega]
        exact Finset.sum_congr rfl fun _ _ => mul_one _
      have hw_nn : ∀ u ∈ U, 0 ≤ klMatrixCoeff p c (B + 1) α r u / S r := fun u hu =>
        div_nonneg (klMatrixCoeff_pos_of_orderOf_eq_totient hp hp_odd hc (by omega) hα hord_k hr (by simpa using hu)).le
          (hS_pos r hr).le
      have hw_sum : ∑ u ∈ U, klMatrixCoeff p c (B + 1) α r u / S r = 1 := by
        rw [← Finset.sum_div, ← hS_eq, div_self (hS_pos r hr).ne']
      have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum hw_nn hw_sum (fun u hu => hv_pos u hu)
      simp only [smul_eq_mul] at hj
      have hL : ∑ u ∈ U, (klMatrixCoeff p c (B + 1) α r u / S r) * Real.log (v u) =
          (S r)⁻¹ * ∑ u ∈ U, klMatrixCoeff p c (B + 1) α r u * Real.log (v u) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hR : ∑ u ∈ U, (klMatrixCoeff p c (B + 1) α r u / S r) * v u =
          (S r)⁻¹ * klCycleSum p c (B + 1) α v r := by
        rw [klCycleSum_eq_sum_klMatrixCoeff, show B + 1 - 1 = B by omega, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hL, hR, Real.log_mul (inv_pos.mpr (hS_pos r hr)).ne'
            (klCycleSum_pos_of_orderOf_eq_totient hp hp_odd hc hord2 hB hα hv_pos hr).ne',
          Real.log_inv] at hj
      linarith [hj]
    have hmul_sum := Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hpt2 r hr) (hπ_pos r hr).le
    have hL_eq : ∑ r ∈ R, π₁ r * ((S r)⁻¹ * ∑ u ∈ U, klMatrixCoeff p c (B + 1) α r u * Real.log (v u)) =
        (U.card : ℝ)⁻¹ * ∑ u ∈ U, Real.log (v u) := by
      calc _ = Z⁻¹ * ∑ r ∈ R, ∑ u ∈ U, klMatrixCoeff p c (B + 1) α r u * Real.log (v u) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr => ?_
              dsimp [π₁]; field_simp [hZ_pos.ne', (hS_pos r hr).ne']
        _ = Z⁻¹ * ∑ u ∈ U, (∑ r ∈ R, klMatrixCoeff p c (B + 1) α r u) * Real.log (v u) := by
              congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
        _ = Z⁻¹ * ∑ u ∈ U, ((p : ℝ) * kirchhoffLamP p α) * Real.log (v u) := by
              congr 1; exact Finset.sum_congr rfl fun u hu => by rw [klMatrixCoeff_col_sum hp hp_odd hc hB hα hu]
        _ = (U.card : ℝ)⁻¹ * ∑ u ∈ U, Real.log (v u) := by
              rw [← Finset.mul_sum, ← mul_assoc, hZ_eq]
              have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
              field_simp [hp_ne, hlam_pos.ne', hcardU_pos.ne']
    rw [hL_eq] at hmul_sum; exact hmul_sum
  have hsub_eq : ∑ r ∈ R, π₁ r * (Real.log (klCycleSum p c (B + 1) α v r) - Real.log (S r)) =
      (∑ r ∈ R, π₁ r * Real.log (klCycleSum p c (B + 1) α v r)) -
      (∑ r ∈ R, π₁ r * Real.log (S r)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith [hlog_lhs, hsum_pt, hsub_eq]

/-! ## 5. Principal Declaration `#657` -/

/-- **Principal Declaration `#657` (`krasikov_general_weight_log_ratio_and_size_biased_core`):**
Unconditional (`0` axioms; zero `maxHeartbeats`; `collatz_conjecture_closed = false`) bundle:
(1) exact general-weight log-ratio master identity (for any `ν` and `v > 0`),
(2) exact Bellman slack cancellation of `log μ₂` in `nuLogShiftDefect`,
(3) zero-TV eigenmeasure Jensen-mean and Markov-to-defect floor under any cap `nuLogShiftDefect ≤ M`, and
(4) unconditional size-biased `π₁` log-Jensen lower bound `log λ_p(α) + KL(π₁ || μ_Haar)`. -/
theorem krasikov_general_weight_log_ratio_and_size_biased_core :
    (∀ {p B : ℕ} {c : ℤ} {α₁ α₂ : ℝ} {ν : ℕ → ℕ → ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 0 < α₁ → 0 < α₂ →
      (∀ u ∈ coprimeModP p B, 0 < v u) →
      (∀ r ∈ coprimeModP p (B + 1), 0 < klCycleSum p c (B + 1) α₂ v r) →
      ∑ u ∈ coprimeModP p B,
        (∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * klMatrixCoeff p c (B + 1) α₁ r u) *
          Real.log (1 + (klChildRatio p c B α₂ v u)⁻¹) =
        (p : ℝ) * kirchhoffLamP p α₁ * (α₂ * Real.log 2) *
            (∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r) +
          ((p : ℝ) / 2) ^ α₁ * nuLogShiftDefect p B c α₁ α₂ ν v) ∧
    (∀ {p B : ℕ} {c : ℤ} {α₁ α₂ μ₂ : ℝ} {ν : ℕ → ℕ → ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → 1 ≤ B → 0 < α₁ → 0 < μ₂ →
      (∀ u ∈ coprimeModP p B, 0 < v u) →
      (∀ r ∈ coprimeModP p (B + 1), 0 < klCycleSum p c (B + 1) α₂ v r) →
      nuLogShiftDefect p B c α₁ α₂ ν v =
        bellmanNuSlack p B c α₂ μ₂ ν v -
          bellmanSigSlack p B c α₁ α₂ μ₂ ν v +
          bellmanPotentialLogShift p B α₁ ν v) ∧
    (∀ {p B : ℕ} {c : ℤ} {α₁ α₂ t μ₁ M : ℝ} {ν : ℕ → ℕ → ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) →
      orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) →
      1 ≤ B → 0 < α₁ → 0 < α₂ → 0 < t → t < 1 → 0 < μ₁ →
      (∀ u ∈ coprimeModP p B, 0 < v u) →
      (∀ u ∈ coprimeModP p B, 0 ≤ ν B u) →
      ∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r = 1 →
      (∀ u ∈ coprimeModP p B,
        ∑ r ∈ (coprimeModP p (B + 1)).filter (fun r => r % p ^ B = u), ν (B + 1) r = ν B u) →
      (∀ u ∈ coprimeModP p B,
        μ₁ * ν B u ≤ ∑ r ∈ coprimeModP p (B + 1), ν (B + 1) r * klMatrixCoeff p c (B + 1) α₁ r u) →
      nuLogShiftDefect p B c α₁ α₂ ν v ≤ M →
      0 < ((p : ℝ) * kirchhoffLamP p α₁ * (α₂ * Real.log 2) + ((p : ℝ) / 2) ^ α₁ * M) / μ₁ →
      let C := ((p : ℝ) * kirchhoffLamP p α₁ * (α₂ * Real.log 2) + ((p : ℝ) / 2) ^ α₁ * M) / μ₁
      (∑ u ∈ coprimeModP p B, ν B u * Real.log (1 + (klChildRatio p c B α₂ v u)⁻¹) ≤ C) ∧
      ((Real.exp C - 1)⁻¹ ≤ ∑ u ∈ coprimeModP p B, ν B u * klChildRatio p c B α₂ v u) ∧
      (∀ θ : ℝ, 1 < θ →
        (1 - θ⁻¹) * rpowDefectPhi t ((Real.exp (θ * C) - 1)⁻¹) ≤
          ∑ u ∈ coprimeModP p B, ν B u * rpowDefectPhi t (klChildRatio p c B α₂ v u))) ∧
    (∀ {p B : ℕ} {c : ℤ} {α : ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) →
      orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) →
      1 ≤ B → 0 < α → (∀ u ∈ coprimeModP p B, 0 < v u) →
      let R := coprimeModP p (B + 1)
      let S := fun r => klCycleSum p c (B + 1) α (fun _ => 1) r
      let Z := ∑ s ∈ R, S s
      let π₁ := fun r => S r / Z
      Real.log (kirchhoffLamP p α) + finsetKLHaar R π₁ ≤
        (∑ r ∈ R, π₁ r * Real.log (klCycleSum p c (B + 1) α v r)) -
          ((coprimeModP p B).card : ℝ)⁻¹ * ∑ u ∈ coprimeModP p B, Real.log (v u)) :=
  ⟨fun hp ho hc hB hα₁ hα₂ hv hh =>
     klCycleSum_nu_log_one_add_inv_ratio_master_identity hp ho hc hB hα₁ hα₂ hv hh,
   fun hp ho hB hα₁ hμ₂ hv hh =>
     nuLogShiftDefect_bellman_slack_decomp hp ho hB hα₁ hμ₂ hv hh,
   fun hp ho hc hord hB hα₁ hα₂ ht0 ht1 hμ₁ hv hν hsum hpr hsup hcap hC =>
     eigenmeasure_log_shift_cap_implies_nu_defect_floor
       hp ho hc hord hB hα₁ hα₂ ht0 ht1 hμ₁ hv hν hsum hpr hsup hcap hC,
   fun hp ho hc hord hB hα hv =>
     sizeBiased_pi1_log_jensen_lower hp ho hc hord hB hα hv⟩

end

end CollatzAnalytic.KrasikovGeneralWeightLogRatioAndSizeBiasedCore

/- APAF Bioinformatics | KrasikovGeneralWeightLogRatioAndSizeBiasedCore.lean | Approved | 2026-12-25 -/
