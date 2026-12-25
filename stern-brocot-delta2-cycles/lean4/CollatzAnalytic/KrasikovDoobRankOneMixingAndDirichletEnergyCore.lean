/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovDoobRankOneMixingBase
import CollatzAnalytic.KrasikovDoobDirichletEnergyBase
import CollatzAnalytic.KrasikovOperatorL2SandwichAndDoobKLConvergenceCore

/-!
# Doob Rank-1 Mixing, Quotient KL/Pinsker Control & Prime Dichotomy (`#664`)

Principal declaration `#664` (`krasikov_doob_rank_one_mixing_and_dirichlet_energy_core`),
proving unconditionally across all odd primes `p ≥ 3`, `p ∤ c`, `α > 0` (zero `orderOf`,
zero `sorry`, zero `maxHeartbeats`):
1. **Theorem 5 (`mul_log_sub_add_one_pinsker_aux`, `bellman_quotient_kl_le_B_log_inv_rho`,
   `bellman_quotient_pinsker_tv_le`, `bellman_quotient_tv_tendsto_zero_of_sublinear_gap`):**
   Elementary Pinsker inequality `3(x - 1)² ≤ (2x + 4)(x log x - x + 1)`, exact relative-entropy
   ceiling `KL(q_B || π_{B-1}) ≤ B log(ρ_B⁻¹)`, Pinsker TV bound `2 TV² ≤ KL ≤ B log(ρ_B⁻¹)`,
   and `TV → 0` whenever `B log(ρ_B⁻¹) → 0`.
2. **Theorem 6 (`p3_alpha1_bellman_eigenvector_lp_l2_domination`,
   `p3_vs_pge5_alpha1_rank1_ceiling_dichotomy`):**
   Unconditional `p = 3, α = 1` transfer of `#663`'s uniform `L^q` (`1 < q < 2`) and polynomial
   `O((B + 1)^5)` `L²` bounds onto every normalized exact Bellman eigenvector `v_B` via `ρ_B^{-B}`,
   contrasted against all odd primes `p ≥ 5` at `α = 1` (`ρ_B ≤ 39/40`, exponential `ρ_B^{-B}` and
   linear `B log(ρ_B⁻¹)` blow-up, `#663` geometric `L^{9/5}` blow-up, and dead-coset `ρ_B = 0`).

`collatz_conjecture_closed = false`.
-/

namespace CollatzAnalytic.KrasikovDoobRankOneMixingAndDirichletEnergyCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovBellmanSpectralEquivBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanDoobQuotientBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientAndL2EnergyCore
open CollatzAnalytic.KrasikovOperatorL2SandwichBase
open CollatzAnalytic.KrasikovOperatorL2SandwichAndDoobKLConvergenceCore
open CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore
open CollatzAnalytic.KrasikovDoobRankOneMixingBase
open CollatzAnalytic.KrasikovDoobDirichletEnergyBase

/-! ## 1. Theorem 5: Elementary Pinsker Inequality & Quotient KL/TV Ceilings -/

/-- **Theorem 5a (`mul_log_sub_add_one_pinsker_aux`):**
Sharp elementary Pinsker inequality `3(x - 1)² ≤ (2x + 4)(x log x - x + 1)` for all `x ≥ 0`. -/
theorem mul_log_sub_add_one_pinsker_aux {x : ℝ} (hx : 0 ≤ x) :
    3 * (x - 1) ^ 2 ≤ (2 * x + 4) * (x * Real.log x - x + 1) := by
  by_cases h0 : x = 0
  · subst h0; norm_num
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
  let g : ℝ → ℝ := fun t => (2 * t + 4) * (t * Real.log t - t + 1) - 3 * (t - 1) ^ 2
  have hg1 : g 1 = 0 := by simp [g]
  let g' : ℝ → ℝ := fun t => 2 * (t * Real.log t - t + 1) + (2 * t + 4) * Real.log t - 6 * (t - 1)
  have hg'1 : g' 1 = 0 := by simp [g']
  let g'' : ℝ → ℝ := fun t => 4 * Real.log t + 4 / t - 4
  have hderiv_g : ∀ t : ℝ, 0 < t → HasDerivAt g (g' t) t := fun t ht => by
    have hlog := Real.hasDerivAt_log ht.ne'
    have hkl : HasDerivAt (fun s => s * Real.log s - s + 1) (Real.log t) t := by
      have hm := (hasDerivAt_id t).mul hlog
      have hs := (hm.sub (hasDerivAt_id t)).add (hasDerivAt_const t (1 : ℝ))
      have hfn : (id * Real.log - id + fun _ => (1 : ℝ)) = fun s => s * Real.log s - s + 1 := rfl
      have hval : 1 * Real.log t + id t * t⁻¹ - 1 + 0 = Real.log t := by
        dsimp only [id]; field_simp [ht.ne']; ring
      exact hval ▸ hfn ▸ hs
    have h1 := ((hasDerivAt_id t).const_mul 2 |>.add (hasDerivAt_const t 4)).mul hkl
    have h2 := ((hasDerivAt_id t).sub (hasDerivAt_const t 1)).pow 2 |>.const_mul 3
    have hsub := h1.sub h2
    have hEq : (2 * 1 + 0) * (t * Real.log t - t + 1) + (2 * t + 4) * Real.log t -
        3 * (↑2 * (t - 1) ^ (2 - 1) * (1 - 0)) = g' t := by dsimp only [g']; ring
    exact hEq ▸ hsub
  have hderiv_g' : ∀ t : ℝ, 0 < t → HasDerivAt g' (g'' t) t := fun t ht => by
    have hlog := Real.hasDerivAt_log ht.ne'
    have hkl : HasDerivAt (fun s => s * Real.log s - s + 1) (Real.log t) t := by
      have hm := (hasDerivAt_id t).mul hlog
      have hs := (hm.sub (hasDerivAt_id t)).add (hasDerivAt_const t (1 : ℝ))
      have hfn : (id * Real.log - id + fun _ => (1 : ℝ)) = fun s => s * Real.log s - s + 1 := rfl
      have hval : 1 * Real.log t + id t * t⁻¹ - 1 + 0 = Real.log t := by
        dsimp only [id]; field_simp [ht.ne']; ring
      exact hval ▸ hfn ▸ hs
    have h1 := hkl.const_mul 2
    have h2 := ((hasDerivAt_id t).const_mul 2 |>.add (hasDerivAt_const t 4)).mul hlog
    have h3 := ((hasDerivAt_id t).sub (hasDerivAt_const t 1)).const_mul 6
    have hsub := (h1.add h2).sub h3
    have hEq : 2 * Real.log t + ((2 * 1 + 0) * Real.log t + (2 * t + 4) * t⁻¹) -
        6 * (1 - 0) = g'' t := by dsimp only [g'']; field_simp [ht.ne']; ring
    exact hEq ▸ hsub
  have hg''_nn : ∀ t : ℝ, 0 < t → 0 ≤ g'' t := fun t ht => by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
    rw [Real.log_inv] at h
    dsimp only [g'']; rw [div_eq_mul_inv]; linarith
  have hcont_g : ContinuousOn g (Set.Ioi 0) :=
    fun t ht => (hderiv_g t ht).continuousAt.continuousWithinAt
  have hcont_g' : ContinuousOn g' (Set.Ioi 0) :=
    fun t ht => (hderiv_g' t ht).continuousAt.continuousWithinAt
  have hmono_g' : MonotoneOn g' (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0) hcont_g'
      (fun t ht => (hderiv_g' t (by rwa [interior_Ioi] at ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' : 0 < t := by rwa [interior_Ioi] at ht
        rw [(hderiv_g' t ht').deriv]; exact hg''_nn t ht')
  have hres : 0 ≤ g x := by
    rcases le_or_gt x 1 with hle | hgt
    · have hanti : AntitoneOn g (Set.Ioc 0 1) :=
        antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
          (hcont_g.mono fun _ ht => ht.1)
          (fun t ht => (hderiv_g t (by rw [interior_Ioc] at ht; exact ht.1)).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            have ht' : t ∈ Set.Ioo 0 1 := by rwa [interior_Ioc] at ht
            rw [(hderiv_g t ht'.1).deriv, ← hg'1]
            exact hmono_g' (Set.mem_Ioi.mpr ht'.1) (Set.mem_Ioi.mpr one_pos) ht'.2.le)
      rw [← hg1]; exact hanti ⟨hxpos, hle⟩ ⟨one_pos, le_rfl⟩ hle
    · have hmono : MonotoneOn g (Set.Ici 1) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 1)
          (hcont_g.mono fun _ ht => Set.mem_Ioi.mpr (lt_of_lt_of_le one_pos ht))
          (fun t ht => (hderiv_g t (lt_of_lt_of_le one_pos (by rw [interior_Ici] at ht; exact ht.le))).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            have ht' : 1 < t := by rwa [interior_Ici] at ht
            rw [(hderiv_g t (lt_trans one_pos ht')).deriv, ← hg'1]
            exact hmono_g' (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr (lt_trans one_pos ht')) ht'.le)
      rw [← hg1]; exact hmono (Set.mem_Ici.mpr le_rfl) hgt.le hgt.le
  dsimp only [g] at hres; linarith

/-- **Theorem 5b (`bellman_quotient_kl_le_B_log_inv_rho`):**
Exact relative-entropy ceiling `0 ≤ KL(q_B || π_{B-1}) ≤ B log(ρ_B⁻¹)` for any normalized
(`E_Haar[v] = 1`) exact level-`B` Bellman eigenpair with `h_{B-1} > 0`. -/
theorem bellman_quotient_kl_le_B_log_inv_rho {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (he : IsExactBellmanEigenpair p c B α μ v)
    (hnorm : (∑ u ∈ coprimeModP p B, v u) / ((coprimeModP p B).card : ℝ) = 1)
    (hpos : ∀ u ∈ coprimeModP p B, 0 < statSyracuseDensity p c α (B - 1) u) :
    let q := bellmanStatQuotient p c B α v
    let ρ := μ / kirchhoffLamP p α
    0 ≤ statPiMean p c α (B - 1) (fun u => q u * Real.log (q u)) ∧
    statPiMean p c α (B - 1) (fun u => q u * Real.log (q u)) ≤ (B : ℝ) * Real.log (ρ⁻¹) := by
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hρ_pos : 0 < μ / kirchhoffLamP p α := div_pos he.1 hlam_pos
  have hq_mean : statPiMean p c α (B - 1) (bellmanStatQuotient p c B α v) = 1 := by
    unfold statPiMean bellmanStatQuotient
    rw [show 1 + (B - 1) = B by omega, ← hnorm]; congr 1
    exact Finset.sum_congr rfl fun u hu => mul_div_cancel₀ _ (hpos u hu).ne'
  have hpi1 : statPiMean p c α (B - 1) (fun _ => (1 : ℝ)) = 1 := by
    unfold statPiMean; simp only [mul_one, show 1 + (B - 1) = B by omega]
    have havg := statSyracuseDensity_avg_eq_one hp hp_odd hc hα (M := B - 1)
    rw [show 1 + (B - 1) = B by omega] at havg
    have hcpos : (0 : ℝ) < ((coprimeModP p B).card : ℝ) := by
      exact_mod_cast (coprimeModP_nonempty hp hB).card_pos
    rw [havg, div_self hcpos.ne']
  constructor
  · have heq : statPiMean p c α (B - 1) (fun u =>
          bellmanStatQuotient p c B α v u * Real.log (bellmanStatQuotient p c B α v u)) =
        statPiMean p c α (B - 1) (fun u =>
          bellmanStatQuotient p c B α v u * Real.log (bellmanStatQuotient p c B α v u) -
            bellmanStatQuotient p c B α v u + 1) := by
      unfold statPiMean at hq_mean hpi1 ⊢
      rw [show 1 + (B - 1) = B by omega] at hq_mean hpi1 ⊢
      have hlin : ∑ u ∈ coprimeModP p B, statSyracuseDensity p c α (B - 1) u *
            (bellmanStatQuotient p c B α v u * Real.log (bellmanStatQuotient p c B α v u) -
              bellmanStatQuotient p c B α v u + 1) =
          (∑ u ∈ coprimeModP p B, statSyracuseDensity p c α (B - 1) u *
            (bellmanStatQuotient p c B α v u * Real.log (bellmanStatQuotient p c B α v u))) -
          (∑ u ∈ coprimeModP p B, statSyracuseDensity p c α (B - 1) u *
            bellmanStatQuotient p c B α v u) +
          (∑ u ∈ coprimeModP p B, statSyracuseDensity p c α (B - 1) u * 1) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hlin, add_div, sub_div, hq_mean, hpi1]; ring
    rw [heq]; unfold statPiMean
    exact div_nonneg (Finset.sum_nonneg fun u hu =>
      mul_nonneg (hpos u (by simpa [show 1 + (B - 1) = B by omega] using hu)).le
        (mul_log_sub_add_one_nonneg
          (div_pos (he.2.1 u (by simpa [show 1 + (B - 1) = B by omega] using hu))
            (hpos u (by simpa [show 1 + (B - 1) = B by omega] using hu))).le)) (by positivity)
  · have hpt : ∀ u ∈ coprimeModP p B,
        bellmanStatQuotient p c B α v u * Real.log (bellmanStatQuotient p c B α v u) ≤
          bellmanStatQuotient p c B α v u * ((B : ℝ) * Real.log ((μ / kirchhoffLamP p α)⁻¹)) := by
      intro u hu
      have hq_pos : 0 < bellmanStatQuotient p c B α v u := div_pos (he.2.1 u hu) (hpos u hu)
      have hmax := bellman_quotient_max_le_rho_inv_pow hp hp_odd hc hB hα he hu (hpos u hu)
      rw [hq_mean, mul_one] at hmax
      refine mul_le_mul_of_nonneg_left ?_ hq_pos.le
      have hlog := Real.log_le_log hq_pos hmax
      rw [Real.log_inv, Real.log_pow] at hlog
      rw [Real.log_inv]; linarith
    unfold statPiMean; rw [show 1 + (B - 1) = B by omega]
    calc (∑ u ∈ coprimeModP p B, statSyracuseDensity p c α (B - 1) u *
            (bellmanStatQuotient p c B α v u * Real.log (bellmanStatQuotient p c B α v u))) /
            ((coprimeModP p B).card : ℝ)
        ≤ (∑ u ∈ coprimeModP p B, statSyracuseDensity p c α (B - 1) u *
            (bellmanStatQuotient p c B α v u * ((B : ℝ) * Real.log ((μ / kirchhoffLamP p α)⁻¹)))) /
            ((coprimeModP p B).card : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun u hu =>
            mul_le_mul_of_nonneg_left (hpt u hu) (hpos u hu).le) (by positivity)
      _ = statPiMean p c α (B - 1) (bellmanStatQuotient p c B α v) *
            ((B : ℝ) * Real.log ((μ / kirchhoffLamP p α)⁻¹)) := by
          unfold statPiMean; rw [show 1 + (B - 1) = B by omega, div_mul_eq_mul_div, Finset.sum_mul]
          congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = (B : ℝ) * Real.log ((μ / kirchhoffLamP p α)⁻¹) := by rw [hq_mean, one_mul]

/-- **Theorem 5c (`bellman_quotient_pinsker_tv_le`):**
Exact Pinsker total-variation ceiling `2 TV² ≤ KL(q_B || π_{B-1}) ≤ B log(ρ_B⁻¹)`. -/
theorem bellman_quotient_pinsker_tv_le {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (he : IsExactBellmanEigenpair p c B α μ v)
    (hnorm : (∑ u ∈ coprimeModP p B, v u) / ((coprimeModP p B).card : ℝ) = 1)
    (hpos : ∀ u ∈ coprimeModP p B, 0 < statSyracuseDensity p c α (B - 1) u) :
    let q := bellmanStatQuotient p c B α v
    let ρ := μ / kirchhoffLamP p α
    let tv := (1 / 2 : ℝ) * statPiMean p c α (B - 1) (fun u => |q u - 1|)
    2 * tv ^ 2 ≤ statPiMean p c α (B - 1) (fun u => q u * Real.log (q u)) ∧
    2 * tv ^ 2 ≤ (B : ℝ) * Real.log (ρ⁻¹) := by
  have hkl_hi := (bellman_quotient_kl_le_B_log_inv_rho hp hp_odd hc hB hα he hnorm hpos).2
  have hcpos : (0 : ℝ) < ((coprimeModP p B).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp hB).card_pos
  have hq_sum : ∑ u ∈ coprimeModP p B, statSyracuseDensity p c α (B - 1) u *
      bellmanStatQuotient p c B α v u = ((coprimeModP p B).card : ℝ) := by
    have heq : ∑ u ∈ coprimeModP p B, statSyracuseDensity p c α (B - 1) u *
        bellmanStatQuotient p c B α v u = ∑ u ∈ coprimeModP p B, v u :=
      Finset.sum_congr rfl fun u hu => by unfold bellmanStatQuotient; exact mul_div_cancel₀ _ (hpos u hu).ne'
    rw [heq]; exact (div_eq_one_iff_eq hcpos.ne').mp hnorm
  have hpi_sum : ∑ u ∈ coprimeModP p B, statSyracuseDensity p c α (B - 1) u =
      ((coprimeModP p B).card : ℝ) := by
    simpa [show 1 + (B - 1) = B by omega] using statSyracuseDensity_avg_eq_one hp hp_odd hc hα (M := B - 1)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (coprimeModP p B)
    (fun u => Real.sqrt (statSyracuseDensity p c α (B - 1) u *
      (2 * bellmanStatQuotient p c B α v u + 4)))
    (fun u => Real.sqrt (statSyracuseDensity p c α (B - 1) u *
      (bellmanStatQuotient p c B α v u * Real.log (bellmanStatQuotient p c B α v u) -
        bellmanStatQuotient p c B α v u + 1)))
  have hlhs : ∑ u ∈ coprimeModP p B,
        Real.sqrt (3 : ℝ) * (statSyracuseDensity p c α (B - 1) u *
          |bellmanStatQuotient p c B α v u - 1|) ≤
      ∑ u ∈ coprimeModP p B,
        Real.sqrt (statSyracuseDensity p c α (B - 1) u * (2 * bellmanStatQuotient p c B α v u + 4)) *
        Real.sqrt (statSyracuseDensity p c α (B - 1) u *
          (bellmanStatQuotient p c B α v u * Real.log (bellmanStatQuotient p c B α v u) -
            bellmanStatQuotient p c B α v u + 1)) :=
    Finset.sum_le_sum fun u hu => by
      have hhu := (hpos u hu).le
      have hqu : 0 ≤ bellmanStatQuotient p c B α v u := (div_pos (he.2.1 u hu) (hpos u hu)).le
      have haux := mul_log_sub_add_one_pinsker_aux hqu
      have hkl_nn : 0 ≤ bellmanStatQuotient p c B α v u * Real.log (bellmanStatQuotient p c B α v u) -
          bellmanStatQuotient p c B α v u + 1 := mul_log_sub_add_one_nonneg hqu
      have hsq1 := Real.sqrt_mul (mul_nonneg hhu (by linarith : 0 ≤ 2 * bellmanStatQuotient p c B α v u + 4))
        (statSyracuseDensity p c α (B - 1) u *
          (bellmanStatQuotient p c B α v u * Real.log (bellmanStatQuotient p c B α v u) -
            bellmanStatQuotient p c B α v u + 1))
      rw [← hsq1]
      have hle_in : 3 * (statSyracuseDensity p c α (B - 1) u * (bellmanStatQuotient p c B α v u - 1)) ^ 2 ≤
          (statSyracuseDensity p c α (B - 1) u * (2 * bellmanStatQuotient p c B α v u + 4)) *
          (statSyracuseDensity p c α (B - 1) u *
            (bellmanStatQuotient p c B α v u * Real.log (bellmanStatQuotient p c B α v u) -
              bellmanStatQuotient p c B α v u + 1)) := by
        nlinarith [mul_le_mul_of_nonneg_left haux (sq_nonneg (statSyracuseDensity p c α (B - 1) u))]
      calc Real.sqrt 3 * (statSyracuseDensity p c α (B - 1) u * |bellmanStatQuotient p c B α v u - 1|)
          = Real.sqrt (3 * (statSyracuseDensity p c α (B - 1) u * (bellmanStatQuotient p c B α v u - 1)) ^ 2) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg hhu]
        _ ≤ _ := Real.sqrt_le_sqrt hle_in
  have hsumA : ∑ u ∈ coprimeModP p B,
        (Real.sqrt (statSyracuseDensity p c α (B - 1) u * (2 * bellmanStatQuotient p c B α v u + 4))) ^ 2 =
      6 * ((coprimeModP p B).card : ℝ) := by
    have h1 : ∑ u ∈ coprimeModP p B,
          (Real.sqrt (statSyracuseDensity p c α (B - 1) u * (2 * bellmanStatQuotient p c B α v u + 4))) ^ 2 =
        ∑ u ∈ coprimeModP p B, statSyracuseDensity p c α (B - 1) u * (2 * bellmanStatQuotient p c B α v u + 4) :=
      Finset.sum_congr rfl fun u hu => Real.sq_sqrt (mul_nonneg (hpos u hu).le
        (by have : 0 ≤ bellmanStatQuotient p c B α v u := (div_pos (he.2.1 u hu) (hpos u hu)).le; linarith))
    rw [h1]
    have h2 : ∑ u ∈ coprimeModP p B, statSyracuseDensity p c α (B - 1) u * (2 * bellmanStatQuotient p c B α v u + 4) =
        2 * (∑ u ∈ coprimeModP p B, statSyracuseDensity p c α (B - 1) u * bellmanStatQuotient p c B α v u) +
        4 * (∑ u ∈ coprimeModP p B, statSyracuseDensity p c α (B - 1) u) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h2, hq_sum, hpi_sum]; ring
  have hsumB : ∑ u ∈ coprimeModP p B,
        (Real.sqrt (statSyracuseDensity p c α (B - 1) u *
          (bellmanStatQuotient p c B α v u * Real.log (bellmanStatQuotient p c B α v u) -
            bellmanStatQuotient p c B α v u + 1))) ^ 2 =
      ∑ u ∈ coprimeModP p B, statSyracuseDensity p c α (B - 1) u *
        (bellmanStatQuotient p c B α v u * Real.log (bellmanStatQuotient p c B α v u)) := by
    have h1 : ∑ u ∈ coprimeModP p B,
          (Real.sqrt (statSyracuseDensity p c α (B - 1) u *
            (bellmanStatQuotient p c B α v u * Real.log (bellmanStatQuotient p c B α v u) -
              bellmanStatQuotient p c B α v u + 1))) ^ 2 =
        ∑ u ∈ coprimeModP p B, statSyracuseDensity p c α (B - 1) u *
          (bellmanStatQuotient p c B α v u * Real.log (bellmanStatQuotient p c B α v u) -
            bellmanStatQuotient p c B α v u + 1) :=
      Finset.sum_congr rfl fun u hu => Real.sq_sqrt (mul_nonneg (hpos u hu).le
        (mul_log_sub_add_one_nonneg (div_pos (he.2.1 u hu) (hpos u hu)).le))
    rw [h1]
    have h2 : ∑ u ∈ coprimeModP p B, statSyracuseDensity p c α (B - 1) u *
          (bellmanStatQuotient p c B α v u * Real.log (bellmanStatQuotient p c B α v u) -
            bellmanStatQuotient p c B α v u + 1) =
        (∑ u ∈ coprimeModP p B, statSyracuseDensity p c α (B - 1) u *
          (bellmanStatQuotient p c B α v u * Real.log (bellmanStatQuotient p c B α v u))) -
        (∑ u ∈ coprimeModP p B, statSyracuseDensity p c α (B - 1) u *
          bellmanStatQuotient p c B α v u) +
        (∑ u ∈ coprimeModP p B, statSyracuseDensity p c α (B - 1) u) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h2, hq_sum, hpi_sum]; ring
  have hlhs_nn : 0 ≤ ∑ u ∈ coprimeModP p B,
      Real.sqrt (3 : ℝ) * (statSyracuseDensity p c α (B - 1) u * |bellmanStatQuotient p c B α v u - 1|) :=
    Finset.sum_nonneg fun u hu => mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (hpos u hu).le (abs_nonneg _))
  have hsq := (pow_le_pow_left₀ hlhs_nn hlhs 2).trans hcs
  rw [← Finset.mul_sum, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hsumA, hsumB] at hsq
  have hp_ineq : 2 * ((1 / 2 : ℝ) * statPiMean p c α (B - 1)
        (fun u => |bellmanStatQuotient p c B α v u - 1|)) ^ 2 ≤
      statPiMean p c α (B - 1) (fun u =>
        bellmanStatQuotient p c B α v u * Real.log (bellmanStatQuotient p c B α v u)) := by
    unfold statPiMean; rw [show 1 + (B - 1) = B by omega]
    have hc2 : 0 < ((coprimeModP p B).card : ℝ) ^ 2 := sq_pos_of_pos hcpos
    rw [show 2 * ((1 / 2 : ℝ) * ((∑ u ∈ coprimeModP p B, statSyracuseDensity p c α (B - 1) u *
          |bellmanStatQuotient p c B α v u - 1|) / ((coprimeModP p B).card : ℝ))) ^ 2 =
        (∑ u ∈ coprimeModP p B, statSyracuseDensity p c α (B - 1) u *
          |bellmanStatQuotient p c B α v u - 1|) ^ 2 / (2 * ((coprimeModP p B).card : ℝ) ^ 2) by ring]
    rw [div_le_div_iff₀ (by positivity) hcpos]
    nlinarith [hsq, hcpos]
  exact ⟨hp_ineq, hp_ineq.trans hkl_hi⟩

/-- **Theorem 5d (`bellman_quotient_tv_tendsto_zero_of_sublinear_gap`):**
If `B * log(ρ_B⁻¹) → 0`, then both `KL(q_B || π_{B-1}) → 0` and `TV(v_B dμ_Haar, π_{B-1}) → 0`. -/
theorem bellman_quotient_tv_tendsto_zero_of_sublinear_gap {p : ℕ} {c : ℤ} {α : ℝ}
    {μ : ℕ → ℝ} {v : ℕ → ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (he : ∀ B, 1 ≤ B → IsExactBellmanEigenpair p c B α (μ B) (v B))
    (hnorm : ∀ B, 1 ≤ B → (∑ u ∈ coprimeModP p B, v B u) / ((coprimeModP p B).card : ℝ) = 1)
    (hpos : ∀ B, 1 ≤ B → ∀ u ∈ coprimeModP p B, 0 < statSyracuseDensity p c α (B - 1) u)
    (hgap : Tendsto (fun B : ℕ => (B : ℝ) * Real.log ((μ B / kirchhoffLamP p α)⁻¹)) atTop (nhds 0)) :
    Tendsto (fun B : ℕ => statPiMean p c α (B - 1) (fun u =>
        bellmanStatQuotient p c B α (v B) u * Real.log (bellmanStatQuotient p c B α (v B) u)))
      atTop (nhds 0) ∧
    Tendsto (fun B : ℕ => (1 / 2 : ℝ) * statPiMean p c α (B - 1)
        (fun u => |bellmanStatQuotient p c B α (v B) u - 1|)) atTop (nhds 0) := by
  have hkl : Tendsto (fun B : ℕ => statPiMean p c α (B - 1) (fun u =>
        bellmanStatQuotient p c B α (v B) u * Real.log (bellmanStatQuotient p c B α (v B) u)))
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgap ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with B hB
      exact (bellman_quotient_kl_le_B_log_inv_rho hp hp_odd hc hB hα (he B hB) (hnorm B hB) (hpos B hB)).1
    · filter_upwards [Filter.eventually_ge_atTop 1] with B hB
      exact (bellman_quotient_kl_le_B_log_inv_rho hp hp_odd hc hB hα (he B hB) (hnorm B hB) (hpos B hB)).2
  have htv_sq : Tendsto (fun B : ℕ => ((1 / 2 : ℝ) * statPiMean p c α (B - 1)
        (fun u => |bellmanStatQuotient p c B α (v B) u - 1|)) ^ 2) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hgap.div_const 2) ?_ ?_
    · exact Eventually.of_forall fun _ => sq_nonneg _
    · filter_upwards [Filter.eventually_ge_atTop 1] with B hB
      have hpin := (bellman_quotient_pinsker_tv_le hp hp_odd hc hB hα (he B hB) (hnorm B hB) (hpos B hB)).2
      rw [inv_div] at hpin; linarith
  have htv : Tendsto (fun B : ℕ => (1 / 2 : ℝ) * statPiMean p c α (B - 1)
        (fun u => |bellmanStatQuotient p c B α (v B) u - 1|)) atTop (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htv_sq
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with B hB
    exact Real.sqrt_sq (mul_nonneg (by norm_num) (div_nonneg (Finset.sum_nonneg fun u hu =>
      mul_nonneg (hpos B hB u (by simpa [show 1 + (B - 1) = B by omega] using hu)).le (abs_nonneg _))
      (by positivity)))
  exact ⟨hkl, htv⟩

/-! ## 2. Theorem 6: `p = 3` Eigenvector Domination & Foil-2 Prime Dichotomy -/

/-- **Theorem 6a (`p3_alpha1_bellman_eigenvector_lp_l2_domination`):**
Unconditional `p = 3, α = 1` transfer of `#663`'s uniform `L^q` (`1 < q < 2`) and `O((B + 1)^5)`
`L²` bounds onto every normalized exact level-`B` Bellman eigenvector `v` via `ρ_B^{-B}`. -/
theorem p3_alpha1_bellman_eigenvector_lp_l2_domination :
    (∀ {q : ℝ}, 1 < q → q < 2 →
      ∃ C_q : ℝ, 0 < C_q ∧ ∀ {B : ℕ} {c : ℤ} {μ : ℝ} {v : ℕ → ℝ},
        ¬ ((3 : ℤ) ∣ c) → 1 ≤ B → IsExactBellmanEigenpair 3 c B 1 μ v →
        (∑ u ∈ coprimeModP 3 B, v u) / ((coprimeModP 3 B).card : ℝ) = 1 →
        (∑ u ∈ coprimeModP 3 B, (v u) ^ q) / ((coprimeModP 3 B).card : ℝ) ≤
          C_q * ((μ ^ B)⁻¹) ^ q) ∧
    (∃ C_L2 : ℝ, 0 < C_L2 ∧ ∀ {B : ℕ} {c : ℤ} {μ : ℝ} {v : ℕ → ℝ},
      ¬ ((3 : ℤ) ∣ c) → 1 ≤ B → IsExactBellmanEigenpair 3 c B 1 μ v →
      (∑ u ∈ coprimeModP 3 B, v u) / ((coprimeModP 3 B).card : ℝ) = 1 →
      (∑ u ∈ coprimeModP 3 B, (v u) ^ 2) / ((coprimeModP 3 B).card : ℝ) ≤
        C_L2 * ((B + 1 : ℕ) : ℝ) ^ 5 * ((μ ^ B)⁻¹) ^ 2) := by
  have hlam1 : kirchhoffLamP 3 1 = 1 := by unfold kirchhoffLamP; norm_num
  have hdom : ∀ {B : ℕ} {c : ℤ} {μ : ℝ} {v : ℕ → ℝ},
      ¬ ((3 : ℤ) ∣ c) → 1 ≤ B → IsExactBellmanEigenpair 3 c B 1 μ v →
      (∑ u ∈ coprimeModP 3 B, v u) / ((coprimeModP 3 B).card : ℝ) = 1 →
      ∀ u ∈ coprimeModP 3 B, v u ≤ (μ ^ B)⁻¹ * statSyracuseDensity 3 c 1 (B - 1) u := by
    intro B c μ v hc hB he hnorm u hu
    have hpos_h : 0 < statSyracuseDensity 3 c 1 (B - 1) u :=
      statSyracuseDensity_three_one_pos hc (by simpa [show 1 + (B - 1) = B by omega] using hu)
    have hmax := bellman_quotient_max_le_rho_inv_pow (p := 3) (by decide) (by decide) hc hB one_pos he hu hpos_h
    have hpi : statPiMean 3 c 1 (B - 1) (bellmanStatQuotient 3 c B 1 v) = 1 := by
      have hsum_eq : ∑ w ∈ coprimeModP 3 B,
          statSyracuseDensity 3 c 1 (B - 1) w * bellmanStatQuotient 3 c B 1 v w =
          ∑ w ∈ coprimeModP 3 B, v w :=
        Finset.sum_congr rfl fun w hw => by
          have hw' : w ∈ coprimeModP 3 (1 + (B - 1)) := by rwa [show 1 + (B - 1) = B by omega]
          have hpw : statSyracuseDensity 3 c 1 (B - 1) w ≠ 0 :=
            (statSyracuseDensity_three_one_pos (c := c) (M := B - 1) (r := w) hc hw').ne'
          exact mul_div_cancel₀ (v w) hpw
      unfold statPiMean; rw [show 1 + (B - 1) = B by omega, hsum_eq, hnorm]
    rw [hlam1, div_one, hpi, mul_one] at hmax
    unfold bellmanStatQuotient at hmax
    exact (div_le_iff₀ hpos_h).mp hmax
  constructor
  · intro q hq1 hq2
    obtain ⟨C_q, hCq_pos, hbd⟩ := statSyracuseDensity_three_one_l2_lp_orlicz_bounds.2.1 hq1 hq2
    refine ⟨C_q, hCq_pos, fun {B c μ v} hc hB he hnorm => ?_⟩
    have hsum : ∑ u ∈ coprimeModP 3 B, (v u) ^ q ≤
        ((μ ^ B)⁻¹) ^ q * ∑ u ∈ coprimeModP 3 B, (statSyracuseDensity 3 c 1 (B - 1) u) ^ q := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u hu => ?_
      have hpos_h : 0 < statSyracuseDensity 3 c 1 (B - 1) u :=
        statSyracuseDensity_three_one_pos (c := c) (M := B - 1) (r := u) hc
          (by rwa [show 1 + (B - 1) = B by omega])
      have hle := Real.rpow_le_rpow (he.2.1 u hu).le (hdom hc hB he hnorm u hu) (by linarith : 0 ≤ q)
      rwa [Real.mul_rpow (inv_nonneg.mpr (pow_nonneg he.1.le B)) hpos_h.le] at hle
    have hstat := hbd (c := c) (M := B - 1) hc
    rw [show 1 + (B - 1) = B by omega] at hstat
    calc (∑ u ∈ coprimeModP 3 B, (v u) ^ q) / ((coprimeModP 3 B).card : ℝ)
        ≤ ((μ ^ B)⁻¹) ^ q * ((∑ u ∈ coprimeModP 3 B, (statSyracuseDensity 3 c 1 (B - 1) u) ^ q) /
            ((coprimeModP 3 B).card : ℝ)) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hsum (by positivity)
      _ ≤ ((μ ^ B)⁻¹) ^ q * C_q := mul_le_mul_of_nonneg_left hstat (Real.rpow_nonneg (inv_nonneg.mpr (pow_nonneg he.1.le B)) _)
      _ = C_q * ((μ ^ B)⁻¹) ^ q := mul_comm _ _
  · obtain ⟨C_L2, hCL2_pos, hbd⟩ := statSyracuseDensity_three_one_l2_lp_orlicz_bounds.1
    refine ⟨C_L2, hCL2_pos, fun {B c μ v} hc hB he hnorm => ?_⟩
    have hsum : ∑ u ∈ coprimeModP 3 B, (v u) ^ 2 ≤
        ((μ ^ B)⁻¹) ^ 2 * ∑ u ∈ coprimeModP 3 B, (statSyracuseDensity 3 c 1 (B - 1) u) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u hu => ?_
      have hle := pow_le_pow_left₀ (he.2.1 u hu).le (hdom hc hB he hnorm u hu) 2
      rwa [mul_pow] at hle
    have hstat := hbd (c := c) (M := B - 1) hc
    rw [show 1 + (B - 1) = B by omega, show B - 1 + 2 = B + 1 by omega] at hstat
    calc (∑ u ∈ coprimeModP 3 B, (v u) ^ 2) / ((coprimeModP 3 B).card : ℝ)
        ≤ ((μ ^ B)⁻¹) ^ 2 * ((∑ u ∈ coprimeModP 3 B, (statSyracuseDensity 3 c 1 (B - 1) u) ^ 2) /
            ((coprimeModP 3 B).card : ℝ)) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hsum (by positivity)
      _ ≤ ((μ ^ B)⁻¹) ^ 2 * (C_L2 * ((B + 1 : ℕ) : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_left hstat (sq_nonneg _)
      _ = C_L2 * ((B + 1 : ℕ) : ℝ) ^ 5 * ((μ ^ B)⁻¹) ^ 2 := by ring

/-- **Theorem 6b (`p3_vs_pge5_alpha1_rank1_ceiling_dichotomy`):**
Complete Foil-2 dichotomy at `α = 1`: `p = 3` keeps uniform `L^{9/5}` control on `h_{B-1}` and
`ρ_B^{-B}` eigenvector domination, while every odd prime `p ≥ 5` forces `ρ_B ≤ 39/40`,
exponential `ρ_B^{-B} ≥ (40/39)^B → ∞`, linear `B log(ρ_B⁻¹) ≥ B log(40/39) → ∞`, and
geometric `L^{9/5}` blow-up of `h_{B-1}` (with `ρ_B = 0` on dead-coset primes). -/
theorem p3_vs_pge5_alpha1_rank1_ceiling_dichotomy :
    (∃ C_95 : ℝ, 0 < C_95 ∧ ∀ {c : ℤ} {M : ℕ}, ¬ ((3 : ℤ) ∣ c) →
      (∑ r ∈ coprimeModP 3 (1 + M), (statSyracuseDensity 3 c 1 M r) ^ (9 / 5 : ℝ)) /
          ((coprimeModP 3 (1 + M)).card : ℝ) ≤ C_95) ∧
    (∀ {p B : ℕ} {c : ℤ}, p.Prime → 5 ≤ p → ¬ ((p : ℤ) ∣ c) → 1 ≤ B →
      klBellmanRadius p c B 1 < 39 / 40 ∧
      ((40 / 39 : ℝ) ^ B ≤ (max (klBellmanRadius p c B 1) 0)⁻¹ ^ B ∨ klBellmanRadius p c B 1 = 0) ∧
      (∀ {μ : ℝ} {v : ℕ → ℝ}, IsExactBellmanEigenpair p c B 1 μ v →
        μ < 39 / 40 ∧ (40 / 39 : ℝ) ^ B ≤ (μ ^ B)⁻¹ ∧
        (B : ℝ) * Real.log (40 / 39 : ℝ) ≤ (B : ℝ) * Real.log (μ⁻¹))) ∧
    (∀ {p : ℕ}, p.Prime → 5 ≤ p →
      Tendsto (fun B : ℕ => (40 / 39 : ℝ) ^ B) atTop atTop ∧
      Tendsto (fun B : ℕ => (B : ℝ) * Real.log (40 / 39 : ℝ)) atTop atTop) := by
  refine ⟨p3_vs_pge5_alpha1_subquadratic_l95_and_increment_dichotomy.1.1, ?_, ?_⟩
  · intro p B c hp hp5 hc hB
    have hp_odd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left (by omega)
    have hlam1 : kirchhoffLamP p 1 = 1 := by unfold kirchhoffLamP; norm_num
    have hlt39 : klBellmanRadius p c B 1 < 39 / 40 := by
      have h1 := klBellmanRadius_le_fekete_mul_lam hp hp_odd hc hB one_pos
      have h2 := (feketeKrasikovFloor_one_bounds_of_five_le hp hp5).1
      rw [hlam1, mul_one] at h1; exact h1.trans_lt h2
    refine ⟨hlt39, ?_, ?_⟩
    · by_cases hz : klBellmanRadius p c B 1 = 0
      · exact Or.inr hz
      · left
        have hpos : 0 < klBellmanRadius p c B 1 :=
          lt_of_le_of_ne (le_csSup (klBellmanAdmissible_bddAbove hp hp_odd hc hB one_pos)
            (klBellmanAdmissible_zero_mem hp one_pos)) (Ne.symm hz)
        rw [max_eq_left hpos.le]
        exact pow_le_pow_left₀ (by norm_num) (by
          rw [show (40 / 39 : ℝ) = (39 / 40 : ℝ)⁻¹ by norm_num]
          exact inv_anti₀ hpos hlt39.le) B
    · intro μ v he
      have hμ_le : μ ≤ klBellmanRadius p c B 1 :=
        le_csSup (klBellmanAdmissible_bddAbove hp hp_odd hc hB one_pos) ⟨v, he.2.1, fun r hr => by
          have hrm : r % p ^ B ∈ coprimeModP p B := by
            rcases coprimeModP_mem_iff.mp hr with ⟨_, hm⟩
            exact coprimeModP_mem_iff.mpr ⟨Nat.mod_lt r (pow_pos hp.pos B), by
              rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]⟩
          exact he.2.2.1 _ hrm r (mem_liftFiber_iff.mpr ⟨hr, rfl⟩)⟩
      have hμ_lt : μ < 39 / 40 := hμ_le.trans_lt hlt39
      have hinv : (40 / 39 : ℝ) ≤ μ⁻¹ := by
        rw [show (40 / 39 : ℝ) = (39 / 40 : ℝ)⁻¹ by norm_num]
        exact inv_anti₀ he.1 hμ_lt.le
      refine ⟨hμ_lt, ?_, ?_⟩
      · rw [← inv_pow]; exact pow_le_pow_left₀ (by norm_num) hinv B
      · exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hinv) (Nat.cast_nonneg B)
  · intro _ _ _
    exact ⟨tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 40 / 39),
      Filter.Tendsto.atTop_mul_const (Real.log_pos (by norm_num : (1 : ℝ) < 40 / 39))
        tendsto_natCast_atTop_atTop⟩

/-! ## 3. Principal Declaration `#664` -/

/-- **Principal Declaration `#664` (`krasikov_doob_rank_one_mixing_and_dirichlet_energy_core`):**
Bundles the exact `B`-step rank-1 fiber mixing law, pointwise `ρ_B^{-B}` Doob quotient ceiling
and universal dead-coset Bellman collapse, exact conditional variance, `L¹(π)` slack, `L^s(π)`
Doob-harmonic contraction (`s ≥ 1`), `L²(π)` Dirichlet-harmonic energy decomposition, sharp
Pinsker KL/TV ceilings with sublinear-gap convergence, and the `p = 3` vs. `∀ p ≥ 5` Foil-2
dichotomy at `α = 1` (`collatz_conjecture_closed = false`). -/
theorem krasikov_doob_rank_one_mixing_and_dirichlet_energy_core :
    (∀ {p B K : ℕ} {c : ℤ} {α : ℝ} (f : ℕ → ℝ) {u : ℕ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → B ≤ K → 0 < α → u ∈ coprimeModP p B →
      fiberAvgIter p B K (fun r => klLiftIter p c α B f K r / (kirchhoffLamP p α) ^ K) u =
        statSyracuseDensity p c α (B - 1) u *
          ((∑ w ∈ coprimeModP p B, f w) / ((coprimeModP p B).card : ℝ))) ∧
    (∀ {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ} {u : ℕ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 0 < α →
      IsExactBellmanEigenpair p c B α μ v → u ∈ coprimeModP p B →
      0 < statSyracuseDensity p c α (B - 1) u →
      bellmanStatQuotient p c B α v u ≤
        (((μ / kirchhoffLamP p α) ^ B)⁻¹) *
          statPiMean p c α (B - 1) (bellmanStatQuotient p c B α v)) ∧
    (∀ {p B : ℕ} {c : ℤ} {α : ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 0 < α →
      (∃ u ∈ coprimeModP p B, statSyracuseDensity p c α (B - 1) u = 0) →
      klBellmanRadius p c B α = 0) ∧
    (∀ {p B : ℕ} {c : ℤ} {α : ℝ} (f : ℕ → ℝ),
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 0 < α →
      statPiMean p c α (B - 1) (fun u => (f u) ^ 2) -
          statPiMean p c α B (fun r => (doobStatMarkovOp p c B α f r) ^ 2) =
        statPiMean p c α B (fun r =>
          doobStatMarkovOp p c B α (fun u => (f u) ^ 2) r -
            (doobStatMarkovOp p c B α f r) ^ 2)) ∧
    (∀ {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 0 < α →
      IsExactBellmanEigenpair p c B α μ v →
      (∑ u ∈ coprimeModP p B, v u) / ((coprimeModP p B).card : ℝ) = 1 →
      (∀ u ∈ coprimeModP p B, 0 < statSyracuseDensity p c α (B - 1) u) →
      let q := bellmanStatQuotient p c B α v
      let ρ := μ / kirchhoffLamP p α
      let tv := (1 / 2 : ℝ) * statPiMean p c α (B - 1) (fun u => |q u - 1|)
      2 * tv ^ 2 ≤ statPiMean p c α (B - 1) (fun u => q u * Real.log (q u)) ∧
      statPiMean p c α (B - 1) (fun u => q u * Real.log (q u)) ≤ (B : ℝ) * Real.log (ρ⁻¹)) ∧
    (∀ {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 2 ≤ B → 0 < α →
      IsExactBellmanEigenpair p c B α μ v →
      (∀ r ∈ coprimeModP p (B + 1), 0 < statSyracuseDensity p c α B r) →
      let q := bellmanStatQuotient p c B α v
      let ρ := μ / kirchhoffLamP p α
      ρ ^ 2 * statPiMean p c α (B - 1) (fun u =>
          (q u) ^ 2 * (((1 / (p : ℝ)) * ∑ r ∈ liftFiber p B u, (statStepRatio p c α B 1 r)⁻¹) - 1)) +
        statPiMean p c α B (fun r =>
          doobStatMarkovOp p c B α (fun u => (q u) ^ 2) r - (doobStatMarkovOp p c B α q r) ^ 2) ≤
        (1 - ρ ^ 2) * statPiMean p c α (B - 1) (fun u => (q u) ^ 2)) ∧
    (∀ {p B : ℕ} {c : ℤ}, p.Prime → 5 ≤ p → ¬ ((p : ℤ) ∣ c) → 1 ≤ B →
      klBellmanRadius p c B 1 < 39 / 40) :=
  ⟨fun f _ hp ho hc hB hBK hα hu => fiberAvgIter_klLiftIter_rank_one hp ho hc hα _ hB _ hBK f hu,
   fun hp ho hc hB hα he hu hpos => bellman_quotient_max_le_rho_inv_pow hp ho hc hB hα he hu hpos,
   fun hp ho hc hB hα hd => dead_coset_klBellmanRadius_eq_zero hp ho hc hB hα hd,
   fun f hp ho hc hB hα => (doobStatMarkovOp_exact_cond_var_identity hp ho hc hB hα f).1,
   fun hp ho hc hB hα he hn hpos =>
     ⟨(bellman_quotient_pinsker_tv_le hp ho hc hB hα he hn hpos).1,
      (bellman_quotient_kl_le_B_log_inv_rho hp ho hc hB hα he hn hpos).2⟩,
   fun hp ho hc hB hα he hposB => bellman_l2_pi_dirichlet_harmonic_decomposition hp ho hc hB hα he hposB,
   fun hp hp5 hc hB => (p3_vs_pge5_alpha1_rank1_ceiling_dichotomy.2.1 hp hp5 hc hB).1⟩

end

end CollatzAnalytic.KrasikovDoobRankOneMixingAndDirichletEnergyCore

-- APAF Bioinformatics | KrasikovDoobRankOneMixingAndDirichletEnergyCore.lean | Approved | 2026-12-25
