/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovBellmanKakutaniCornerBase

/-!
# Unconditional Kakutani Spread Explosion (`DE-0377`) & Syracuse Quotient Sharpness (`#660` Core)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) theorems across **all** odd primes `p ≥ 3`,
`p ∤ c`, `B ≥ 2`, and `α > 0` (zero `orderOf` hypothesis):

1. `bellman_eigenvector_kakutani_spread_lower`, `p3_alpha1_bellman_spread_ge_three_halves_pow`,
   and `bellman_eigenvector_spread_tendsto_atTop`: **unconditional proof of `DE-0377`**.
2. `bellman_syracuse_extremal_pinch`: exact pinch between `v` and `normalizedSyracuseDensity`.
3. `syracuse_quotient_spread_sandwich`: exact `v / h_{B-1}` quotient-spread lower bound.
4. `subexponential_quotient_spread_iff_mean_div_min_rate`: proves `#659`'s sub-exponential
   `mean / min` criterion is sharp whenever `v / h_{B-1}` has sub-exponential spread.
5. Principal declaration `#660`:
   `krasikov_bellman_kakutani_corner_explosion_and_syracuse_ratio_core`.
-/

namespace CollatzAnalytic.KrasikovBellmanKakutaniCornerExplosionAndSyracuseRatioCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovBellmanSpectralEquivBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanMultiScaleTowerAndSpreadExponentCore
open CollatzAnalytic.KrasikovBellmanKakutaniCornerBase

/-! ## 1. Theorem 3: Unconditional Proof of `DE-0377` (Kakutani Spread Explosion) -/

/-- **Theorem 3a (`bellman_eigenvector_kakutani_spread_lower`):**
Unconditional exponential spread lower bound at the Kakutani corner `y_*(p, c, B)` across
all odd primes `p ≥ 3`, `p ∤ c`, `B ≥ 2`, and `α > 0`. -/
theorem bellman_eigenvector_kakutani_spread_lower
    {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v) :
    let hneB := coprimeModP_nonempty hp (by omega : 1 ≤ B)
    let minV := (coprimeModP p B).inf' hneB v
    let maxV := (coprimeModP p B).sup' hneB v
    let base := (p : ℝ) * (1 - (2 : ℝ) ^ (-α))
    let rho := μ / kirchhoffLamP p α
    base ^ (B - 1) ≤ (base / rho) ^ (B - 1) ∧
    (base / rho) ^ (B - 1) ≤ v (kakutaniCornerModP p c B) / minV ∧
    v (kakutaniCornerModP p c B) / minV ≤ maxV / minV := by
  intro hneB minV maxV base rho
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hrho_pos : 0 < rho := div_pos heig.1 hlam_pos
  have hmin_pos : 0 < minV := (Finset.lt_inf'_iff hneB).mpr fun u hu => heig.2.1 u hu
  have hbase_pos : 0 < base := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have h1q : 0 < 1 - (2 : ℝ) ^ (-α) := by
      linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -α < 0)]
    exact mul_pos hp_pos h1q
  have hrho_le_one : rho ≤ 1 := by
    have hmu_adm : μ ∈ klBellmanAdmissible p c B α :=
      ⟨v, heig.2.1, fun r hr =>
        heig.2.2.1 (r % p ^ B)
          (by simpa [show B + 1 - 1 = B by omega] using
            mod_pred_mem_coprimeModP hp (k := B + 1) (by omega) hr)
          r (mem_liftFiber_iff.mpr ⟨hr, rfl⟩)⟩
    have hmu_le_lam := klBellmanAdmissible_le_kirchhoff hp hp_odd hc (by omega : 1 ≤ B) hα hmu_adm
    exact (div_le_one hlam_pos).mpr hmu_le_lam
  have hy_mem : kakutaniCornerModP p c B ∈ coprimeModP p B :=
    kakutaniCornerModP_mem hp hp_odd hc (by omega)
  have hsw := (normalizedSyracuseDensity_bellman_eigenvector_sandwich hp hp_odd hc hB hα heig hy_mem).1
  have hcor := normalizedSyracuseDensity_kakutaniCorner_ge hp hp_odd hc hα (B - 1)
  rw [show B - 1 + 1 = B by omega] at hcor
  refine ⟨pow_le_pow_left₀ hbase_pos.le (by exact le_div_self hbase_pos.le hrho_pos hrho_le_one) (B - 1), ?_,
    div_le_div_of_nonneg_right (Finset.le_sup' v hy_mem) hmin_pos.le⟩
  rw [div_pow, div_le_div_iff₀ (pow_pos hrho_pos (B - 1)) hmin_pos]
  calc base ^ (B - 1) * minV
      = minV * base ^ (B - 1) := by ring
    _ ≤ minV * normalizedSyracuseDensity p c α (B - 1) (kakutaniCornerModP p c B) :=
        mul_le_mul_of_nonneg_left hcor hmin_pos.le
    _ ≤ rho ^ (B - 1) * v (kakutaniCornerModP p c B) := hsw
    _ = v (kakutaniCornerModP p c B) * rho ^ (B - 1) := by ring

/-- **Theorem 3b (`p3_alpha1_bellman_spread_ge_three_halves_pow`):**
Concrete Collatz `p = 3, α = 1` proof of `DE-0377`: `(3 / 2) ^ (B - 1) ≤ max(v) / min(v)`. -/
theorem p3_alpha1_bellman_spread_ge_three_halves_pow
    {B : ℕ} {c : ℤ} {μ : ℝ} {v : ℕ → ℝ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hB : 2 ≤ B)
    (heig : IsExactBellmanEigenpair 3 c B 1 μ v) :
    let hneB := coprimeModP_nonempty (by norm_num : Nat.Prime 3) (by omega : 1 ≤ B)
    ((3 : ℝ) / 2) ^ (B - 1) ≤ (coprimeModP 3 B).sup' hneB v / (coprimeModP 3 B).inf' hneB v := by
  intro hneB
  rcases bellman_eigenvector_kakutani_spread_lower (by norm_num : Nat.Prime 3) (by norm_num) hc hB
    (by norm_num : (0 : ℝ) < 1) heig with ⟨h1, h2, h3⟩
  have hbase : ((3 : ℕ) : ℝ) * (1 - (2 : ℝ) ^ (-(1 : ℝ))) = (3 : ℝ) / 2 := by
    rw [Real.rpow_neg_one]; norm_num
  rw [← hbase]
  exact h1.trans (h2.trans h3)

/-- **Theorem 3c (`bellman_eigenvector_spread_tendsto_atTop`):**
For every odd prime `p ≥ 3`, `p ∤ c`, and `α > log_2(p / (p - 1))`, the global Bellman
eigenvector spread `max(v_n) / min(v_n) → +∞` exponentially. -/
theorem bellman_eigenvector_spread_tendsto_atTop
    {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α)
    (hgt : Real.log ((p : ℝ) / ((p : ℝ) - 1)) / Real.log 2 < α)
    (Bseq : ℕ → ℕ) (μseq : ℕ → ℝ) (vseq : ℕ → ℕ → ℝ)
    (hB : ∀ n, 2 ≤ Bseq n) (hBtend : Tendsto Bseq atTop atTop)
    (heig : ∀ n, IsExactBellmanEigenpair p c (Bseq n) α (μseq n) (vseq n)) :
    Tendsto (fun n =>
      let hne := coprimeModP_nonempty hp (by have := hB n; omega : 1 ≤ Bseq n)
      (coprimeModP p (Bseq n)).sup' hne (vseq n) / (coprimeModP p (Bseq n)).inf' hne (vseq n))
      atTop atTop := by
  have hbase_gt1 : 1 < (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) :=
    (kakutani_growth_base_gt_one_iff hp hp_odd).mpr hgt
  have hsub_tend : Tendsto (fun n => Bseq n - 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_refl _) (by
      rw [tendsto_atTop_atTop] at hBtend ⊢
      intro b; rcases hBtend (b + 1) with ⟨N, hN⟩
      exact ⟨N, fun n hn => by have := hN n hn; omega⟩)
  have hpow_tend : Tendsto (fun n => ((p : ℝ) * (1 - (2 : ℝ) ^ (-α))) ^ (Bseq n - 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hbase_gt1).comp hsub_tend
  refine tendsto_atTop_mono (fun n => ?_) hpow_tend
  rcases bellman_eigenvector_kakutani_spread_lower hp hp_odd hc (hB n) hα (heig n) with ⟨h1, h2, h3⟩
  exact h1.trans (h2.trans h3)

/-! ## 2. Theorems 4–6: Extremal Pinch, `v / h_{B-1}` Quotient Sandwich & Sharpness -/

/-- **Theorem 4 (`bellman_syracuse_extremal_pinch`):**
At any minimiser `u_min` and maximiser `u_max` of `v` on `coprimeModP p B`,
`minSyracuseDensity ≤ h_{B-1}(u_min) ≤ (μ / λ_p(α))^{B-1} ≤ h_{B-1}(u_max)`. -/
theorem bellman_syracuse_extremal_pinch
    {p B u_min u_max : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v)
    (humin : u_min ∈ coprimeModP p B) (humax : u_max ∈ coprimeModP p B)
    (hmin_eq : v u_min = (coprimeModP p B).inf' (coprimeModP_nonempty hp (by omega)) v)
    (hmax_eq : v u_max = (coprimeModP p B).sup' (coprimeModP_nonempty hp (by omega)) v) :
    minSyracuseDensity p c α (B - 1) ≤ normalizedSyracuseDensity p c α (B - 1) u_min ∧
    normalizedSyracuseDensity p c α (B - 1) u_min ≤ (μ / kirchhoffLamP p α) ^ (B - 1) ∧
    (μ / kirchhoffLamP p α) ^ (B - 1) ≤ normalizedSyracuseDensity p c α (B - 1) u_max := by
  have h1 := minSyracuseDensity_le (c := c) (α := α) (M := B - 1) hp
    (by simpa [show 1 + (B - 1) = B by omega] using humin)
  have hsw_min := (normalizedSyracuseDensity_bellman_eigenvector_sandwich hp hp_odd hc hB hα heig humin).1
  have hsw_max := (normalizedSyracuseDensity_bellman_eigenvector_sandwich hp hp_odd hc hB hα heig humax).2
  rw [← hmin_eq] at hsw_min
  rw [← hmax_eq] at hsw_max
  exact ⟨h1, le_of_mul_le_mul_left (by linarith [hsw_min]) (heig.2.1 u_min humin),
    le_of_mul_le_mul_left (by linarith [hsw_max]) (heig.2.1 u_max humax)⟩

/-- **Theorem 5 (`syracuse_quotient_spread_sandwich`):**
Any two-sided multiplicative comparison `q_min * h_{B-1} ≤ v ≤ q_max * h_{B-1}` on `C_B`
directly bounds `(min v / mean v)^{1/(B-1)}` from below via `minSyracuseDensity`. -/
theorem syracuse_quotient_spread_sandwich
    {p B : ℕ} {c : ℤ} {α μ q_min q_max : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v)
    (hq_min_pos : 0 < q_min) (hq_le : q_min ≤ q_max)
    (hbound : ∀ u ∈ coprimeModP p B,
      q_min * normalizedSyracuseDensity p c α (B - 1) u ≤ v u ∧
      v u ≤ q_max * normalizedSyracuseDensity p c α (B - 1) u) :
    let hneB := coprimeModP_nonempty hp (by omega : 1 ≤ B)
    let meanV := (∑ u ∈ coprimeModP p B, v u) / ((coprimeModP p B).card : ℝ)
    let minV := (coprimeModP p B).inf' hneB v
    q_min ≤ meanV ∧ meanV ≤ q_max ∧
    (q_min / q_max) ^ (1 / ((B - 1 : ℕ) : ℝ)) *
        (minSyracuseDensity p c α (B - 1)) ^ (1 / ((B - 1 : ℕ) : ℝ)) ≤
      (minV / meanV) ^ (1 / ((B - 1 : ℕ) : ℝ)) ∧
    (minV / meanV) ^ (1 / ((B - 1 : ℕ) : ℝ)) ≤ μ / kirchhoffLamP p α ∧
    μ / kirchhoffLamP p α ≤ feketeKrasikovFloor p α := by
  intro hneB meanV minV
  have hcardB_pos : (0 : ℝ) < ((coprimeModP p B).card : ℝ) := by exact_mod_cast hneB.card_pos
  have hq_max_pos : 0 < q_max := lt_of_lt_of_le hq_min_pos hq_le
  have havg : ∑ u ∈ coprimeModP p B, normalizedSyracuseDensity p c α (B - 1) u =
      ((coprimeModP p B).card : ℝ) := by
    have h := normalizedSyracuseDensity_avg_eq_one hp hp_odd hc hα (M := B - 1)
    rwa [show 1 + (B - 1) = B by omega] at h
  have hmean_lo : q_min ≤ meanV := by
    dsimp [meanV]; rw [le_div_iff₀ hcardB_pos, ← havg, Finset.mul_sum]
    exact Finset.sum_le_sum fun u hu => (hbound u hu).1
  have hmean_hi : meanV ≤ q_max := by
    dsimp [meanV]; rw [div_le_iff₀ hcardB_pos, ← havg, Finset.mul_sum]
    exact Finset.sum_le_sum fun u hu => (hbound u hu).2
  have hmin_ge : q_min * minSyracuseDensity p c α (B - 1) ≤ minV := by
    refine Finset.le_inf' hneB v fun u hu => ?_
    have hm := minSyracuseDensity_le (c := c) (α := α) (M := B - 1) hp
      (by simpa [show 1 + (B - 1) = B by omega] using hu)
    exact (mul_le_mul_of_nonneg_left hm hq_min_pos.le).trans (hbound u hu).1
  have hdiv_ge : (q_min / q_max) * minSyracuseDensity p c α (B - 1) ≤ minV / meanV := by
    have hmean_pos : 0 < meanV := lt_of_lt_of_le hq_min_pos hmean_lo
    rw [show (q_min / q_max) * minSyracuseDensity p c α (B - 1) =
        (q_min * minSyracuseDensity p c α (B - 1)) / q_max by ring]
    have hminS_nn : 0 ≤ minSyracuseDensity p c α (B - 1) := minSyracuseDensity_nonneg hp hα
    exact (div_le_div_of_nonneg_right hmin_ge hq_max_pos.le).trans
      (div_le_div_of_nonneg_left (le_trans (mul_nonneg hq_min_pos.le hminS_nn) hmin_ge) hmean_pos hmean_hi)
  have hpow : (q_min / q_max) ^ (1 / ((B - 1 : ℕ) : ℝ)) *
        (minSyracuseDensity p c α (B - 1)) ^ (1 / ((B - 1 : ℕ) : ℝ)) ≤
      (minV / meanV) ^ (1 / ((B - 1 : ℕ) : ℝ)) := by
    rw [← Real.mul_rpow (div_nonneg hq_min_pos.le hq_max_pos.le) (minSyracuseDensity_nonneg hp hα)]
    exact Real.rpow_le_rpow
      (mul_nonneg (div_nonneg hq_min_pos.le hq_max_pos.le) (minSyracuseDensity_nonneg hp hα))
      hdiv_ge (show (0 : ℝ) ≤ 1 / ((B - 1 : ℕ) : ℝ) by positivity)
  rcases min_div_mean_root_le_fekete hp hp_odd hc hB hα heig with ⟨hroot, hfek⟩
  exact ⟨hmean_lo, hmean_hi, hpow, hroot, hfek⟩

/-- **Theorem 6 (`subexponential_quotient_spread_iff_mean_div_min_rate`):**
Exact sharpness equivalence: whenever `v_n / h_{B_n - 1}` has sub-exponential spread and
`(minSyracuseDensity)^{1/(B_n - 1)} → feketeKrasikovFloor p α`, `#659`'s sub-exponential
`mean / min` criterion is **both necessary and sufficient** for `feketeKrasikovFloor p α = 1`. -/
theorem subexponential_quotient_spread_iff_mean_div_min_rate
    {p : ℕ} {c : ℤ} {α : ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hα : 0 < α) (Bseq : ℕ → ℕ) (μseq qmin qmax : ℕ → ℝ) (vseq : ℕ → ℕ → ℝ)
    (hB : ∀ n, 2 ≤ Bseq n)
    (heig : ∀ n, IsExactBellmanEigenpair p c (Bseq n) α (μseq n) (vseq n))
    (hq_pos : ∀ n, 0 < qmin n) (hq_le : ∀ n, qmin n ≤ qmax n)
    (hbound : ∀ n, ∀ u ∈ coprimeModP p (Bseq n),
      qmin n * normalizedSyracuseDensity p c α (Bseq n - 1) u ≤ vseq n u ∧
      vseq n u ≤ qmax n * normalizedSyracuseDensity p c α (Bseq n - 1) u)
    (hq_tend : Tendsto (fun n => Real.log (qmax n / qmin n) / ((Bseq n - 1 : ℕ) : ℝ))
      atTop (nhds 0))
    (hmin_tend : Tendsto (fun n => (minSyracuseDensity p c α (Bseq n - 1)) ^
        (1 / ((Bseq n - 1 : ℕ) : ℝ))) atTop (nhds (feketeKrasikovFloor p α))) :
    Tendsto (fun n =>
      let hne := coprimeModP_nonempty hp (by have := hB n; omega : 1 ≤ Bseq n)
      let meanV := (∑ u ∈ coprimeModP p (Bseq n), vseq n u) / ((coprimeModP p (Bseq n)).card : ℝ)
      let minV := (coprimeModP p (Bseq n)).inf' hne (vseq n)
      Real.log (meanV / minV) / ((Bseq n - 1 : ℕ) : ℝ)) atTop (nhds 0) ↔
      feketeKrasikovFloor p α = 1 := by
  constructor
  · exact subexponential_mean_div_min_implies_fekete_eq_one hp hp_odd hc hα Bseq μseq vseq hB heig
  · intro hfek1
    have hq_exp : Tendsto (fun n => (qmin n / qmax n) ^ (1 / ((Bseq n - 1 : ℕ) : ℝ)))
        atTop (nhds 1) := by
      have hcomp := (Real.continuous_exp.tendsto 0).comp hq_tend.neg
      rw [Real.exp_zero] at hcomp
      refine hcomp.congr fun n => ?_
      dsimp [Function.comp_def]
      have hqm : 0 < qmax n := lt_of_lt_of_le (hq_pos n) (hq_le n)
      rw [Real.rpow_def_of_pos (div_pos (hq_pos n) hqm),
          show Real.log (qmin n / qmax n) = -Real.log (qmax n / qmin n) by
            rw [← Real.log_inv, inv_div]]
      congr 1; ring
    have hlhs_tend : Tendsto (fun n =>
        (qmin n / qmax n) ^ (1 / ((Bseq n - 1 : ℕ) : ℝ)) *
          (minSyracuseDensity p c α (Bseq n - 1)) ^ (1 / ((Bseq n - 1 : ℕ) : ℝ)))
        atTop (nhds 1) := by
      rw [hfek1] at hmin_tend
      simpa using hq_exp.mul hmin_tend
    have hroot_tend : Tendsto (fun n =>
        let hne := coprimeModP_nonempty hp (by have := hB n; omega : 1 ≤ Bseq n)
        let meanV := (∑ u ∈ coprimeModP p (Bseq n), vseq n u) / ((coprimeModP p (Bseq n)).card : ℝ)
        let minV := (coprimeModP p (Bseq n)).inf' hne (vseq n)
        (minV / meanV) ^ (1 / ((Bseq n - 1 : ℕ) : ℝ))) atTop (nhds 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlhs_tend tendsto_const_nhds
        (fun n => (syracuse_quotient_spread_sandwich hp hp_odd hc (hB n) hα (heig n)
          (hq_pos n) (hq_le n) (hbound n)).2.2.1)
        (fun n => by
          rcases min_div_mean_root_le_fekete hp hp_odd hc (hB n) hα (heig n) with ⟨h1, h2⟩
          exact h1.trans (h2.trans_eq hfek1))
    have hlog_tend : Tendsto (fun n =>
        -Real.log (let hne := coprimeModP_nonempty hp (by have := hB n; omega : 1 ≤ Bseq n)
          let meanV := (∑ u ∈ coprimeModP p (Bseq n), vseq n u) / ((coprimeModP p (Bseq n)).card : ℝ)
          let minV := (coprimeModP p (Bseq n)).inf' hne (vseq n)
          (minV / meanV) ^ (1 / ((Bseq n - 1 : ℕ) : ℝ)))) atTop (nhds 0) := by
      have hc := ((Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hroot_tend).neg
      simpa [Real.log_one] using hc
    refine hlog_tend.congr fun n => ?_
    dsimp only
    have hne := coprimeModP_nonempty hp (by have := hB n; omega : 1 ≤ Bseq n)
    have hcard_pos : (0 : ℝ) < ((coprimeModP p (Bseq n)).card : ℝ) := by exact_mod_cast hne.card_pos
    have hv_pos : 0 < ∑ u ∈ coprimeModP p (Bseq n), vseq n u :=
      Finset.sum_pos (fun u hu => (heig n).2.1 u hu) hne
    have hmin_pos : 0 < (coprimeModP p (Bseq n)).inf' hne (vseq n) :=
      (Finset.lt_inf'_iff hne).mpr fun u hu => (heig n).2.1 u hu
    have hmean_pos : 0 < (∑ u ∈ coprimeModP p (Bseq n), vseq n u) / ((coprimeModP p (Bseq n)).card : ℝ) :=
      div_pos hv_pos hcard_pos
    rw [Real.log_rpow (div_pos hmin_pos hmean_pos),
        show Real.log ((coprimeModP p (Bseq n)).inf' hne (vseq n) /
            ((∑ u ∈ coprimeModP p (Bseq n), vseq n u) / ((coprimeModP p (Bseq n)).card : ℝ))) =
          -Real.log (((∑ u ∈ coprimeModP p (Bseq n), vseq n u) / ((coprimeModP p (Bseq n)).card : ℝ)) /
            (coprimeModP p (Bseq n)).inf' hne (vseq n)) by
          rw [← Real.log_inv, inv_div]]
    ring

/-! ## 3. Principal Declaration `#660` -/

/-- **Principal Declaration `#660` (`krasikov_bellman_kakutani_corner_explosion_and_syracuse_ratio_core`):**
Bundles the unconditional all-odd-prime (`p ≥ 3, p ∤ c, B ≥ 2, α > 0`, zero `orderOf` hypothesis)
profinite Kakutani corner fixed-point lift, linear Syracuse density corner growth and exact
`log_2(p / (p - 1))` threshold, unconditional proof of `DE-0377` (exponential Bellman spread
divergence above `s_sing(p)` and concrete `(3/2)^(B-1)` at `p = 3, α = 1`), extremal pinch,
`v / h_{B-1}` quotient-spread sandwich, and sharpness equivalence (`collatz_conjecture_closed = false`). -/
theorem krasikov_bellman_kakutani_corner_explosion_and_syracuse_ratio_core :
    (∀ {p k : ℕ} {c : ℤ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ k →
      oddChildModP p c (k + 1) (kakutaniCornerModP p c k) = kakutaniCornerModP p c (k + 1)) ∧
    (∀ {p M : ℕ} {c : ℤ} {α : ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α →
      ((p : ℝ) * (1 - (2 : ℝ) ^ (-α))) ^ M ≤
        normalizedSyracuseDensity p c α M (kakutaniCornerModP p c (M + 1))) ∧
    (∀ {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
      (hp : p.Prime), p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → (hB : 2 ≤ B) → 0 < α →
      IsExactBellmanEigenpair p c B α μ v →
      let hneB := coprimeModP_nonempty hp (by omega : 1 ≤ B)
      ((p : ℝ) * (1 - (2 : ℝ) ^ (-α))) ^ (B - 1) ≤
        (coprimeModP p B).sup' hneB v / (coprimeModP p B).inf' hneB v) ∧
    (∀ {B : ℕ} {c : ℤ} {μ : ℝ} {v : ℕ → ℝ},
      ¬ ((3 : ℤ) ∣ c) → ∀ (hB : 2 ≤ B), IsExactBellmanEigenpair 3 c B 1 μ v →
      let hneB := coprimeModP_nonempty (by norm_num : Nat.Prime 3) (by omega : 1 ≤ B)
      ((3 : ℝ) / 2) ^ (B - 1) ≤ (coprimeModP 3 B).sup' hneB v / (coprimeModP 3 B).inf' hneB v) ∧
    (∀ {p : ℕ} {c : ℤ} {α : ℝ}
      (hp : p.Prime), p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α →
      Real.log ((p : ℝ) / ((p : ℝ) - 1)) / Real.log 2 < α →
      ∀ (Bseq : ℕ → ℕ) (μseq : ℕ → ℝ) (vseq : ℕ → ℕ → ℝ) (hB : ∀ n, 2 ≤ Bseq n),
      Tendsto Bseq atTop atTop →
      (∀ n, IsExactBellmanEigenpair p c (Bseq n) α (μseq n) (vseq n)) →
      Tendsto (fun n =>
        let hne := coprimeModP_nonempty hp (by have := hB n; omega : 1 ≤ Bseq n)
        (coprimeModP p (Bseq n)).sup' hne (vseq n) / (coprimeModP p (Bseq n)).inf' hne (vseq n))
        atTop atTop) ∧
    (∀ {p : ℕ} {c : ℤ} {α : ℝ}
      (hp : p.Prime), p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α →
      ∀ (Bseq : ℕ → ℕ) (μseq qmin qmax : ℕ → ℝ) (vseq : ℕ → ℕ → ℝ) (hB : ∀ n, 2 ≤ Bseq n),
      (∀ n, IsExactBellmanEigenpair p c (Bseq n) α (μseq n) (vseq n)) →
      (∀ n, 0 < qmin n) → (∀ n, qmin n ≤ qmax n) →
      (∀ n, ∀ u ∈ coprimeModP p (Bseq n),
        qmin n * normalizedSyracuseDensity p c α (Bseq n - 1) u ≤ vseq n u ∧
        vseq n u ≤ qmax n * normalizedSyracuseDensity p c α (Bseq n - 1) u) →
      Tendsto (fun n => Real.log (qmax n / qmin n) / ((Bseq n - 1 : ℕ) : ℝ)) atTop (nhds 0) →
      Tendsto (fun n => (minSyracuseDensity p c α (Bseq n - 1)) ^
          (1 / ((Bseq n - 1 : ℕ) : ℝ))) atTop (nhds (feketeKrasikovFloor p α)) →
      (Tendsto (fun n =>
        let hne := coprimeModP_nonempty hp (by have := hB n; omega : 1 ≤ Bseq n)
        let meanV := (∑ u ∈ coprimeModP p (Bseq n), vseq n u) / ((coprimeModP p (Bseq n)).card : ℝ)
        let minV := (coprimeModP p (Bseq n)).inf' hne (vseq n)
        Real.log (meanV / minV) / ((Bseq n - 1 : ℕ) : ℝ)) atTop (nhds 0) ↔
        feketeKrasikovFloor p α = 1)) :=
  ⟨fun hp ho hc hk => oddChildModP_kakutaniCornerModP_eq hp ho hc hk,
   fun hp ho hc hα => normalizedSyracuseDensity_kakutaniCorner_ge hp ho hc hα _,
   fun hp ho hc hB hα he => by
      rcases bellman_eigenvector_kakutani_spread_lower hp ho hc hB hα he with ⟨h1, h2, h3⟩
      exact h1.trans (h2.trans h3),
   fun hc hB he => p3_alpha1_bellman_spread_ge_three_halves_pow hc hB he,
   fun hp ho hc hα hgt Bseq μseq vseq hB hBt he =>
      bellman_eigenvector_spread_tendsto_atTop hp ho hc hα hgt Bseq μseq vseq hB hBt he,
   fun hp ho hc hα Bseq μseq qmin qmax vseq hB he hqp hql hb hqt hmt =>
      subexponential_quotient_spread_iff_mean_div_min_rate hp ho hc hα Bseq μseq qmin qmax vseq hB he hqp hql hb hqt hmt⟩

end

end CollatzAnalytic.KrasikovBellmanKakutaniCornerExplosionAndSyracuseRatioCore

-- APAF Bioinformatics | KrasikovBellmanKakutaniCornerExplosionAndSyracuseRatioCore.lean | Approved | 2026-12-25
