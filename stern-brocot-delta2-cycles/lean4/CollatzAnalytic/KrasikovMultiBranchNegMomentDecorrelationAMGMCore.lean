/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovMultiBranchNegMomentDecorrelationAMGMBase
import CollatzAnalytic.KrasikovColdSublevelLegendreAndSB677BinomialCore
import CollatzAnalytic.KrasikovUltrametricMuckenhouptAndOdometerCv0Core

/-!
# `SB #677` Cascade Blow-Up, Conditional `SB #669` Bridge & Principal `SB #706` Core

Unconditional, non-closing Side-A theorems (`collatz_conjecture_closed = false`; zero
`sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides; reusing `SB #704` and
`SB #669` cleanly, zero legacy `#613`/`#614`/`#689` or `#686` imports):

1. **Part B.1 (Exact `SB #677` shared-parent multiplicative cascade identity):**
   - `shared_parent_kappa_gt_one_of_nonconst`: strict `κ > 1` for any non-constant positive
     weight vector and any probability vector `p_i > 0` with `r ≥ 2`, `q > 0`.
   - `sb677Kappa_eq_base_pow`: `κ_{M, r}(q) = (E[w^{-q}] / ∏_i E[w^{-q p_i}])^{M - 1}`
     (directly via `SB #704`'s `sb677_negMomentAvg_eq`).
   - `sb677BaseKappa_gt_one`, `sb677Kappa_gt_one`, `sb677Kappa_strictMono`, and
     `sb677Kappa_tendsto_atTop`: unconditional exponential blow-up for all `p ≥ 2`, `0 < c < 1`,
     `r ≥ 2`, `q > 0`.
   - `sb677_certified_base_kappa_witnesses`: exact rational values matching Wave L26's stdlib
     `Fraction` oracle at `(p, c, r) = (3, 1/100, 2), (3, 1/4, 2), (3, 1/100, 3),
     (5, 1/100, 2), (5, 1/100, 5)`.
2. **Part B.2 (Exact conditional `SB #669` `Q1` bridge, `θ = 0`):**
   - `uniform_kappa_pair_implies_helev_zero`: abstract `θ = 0` negative-moment elevation bound.
   - `p3_uniform_kappa_implies_fekete_floor_one`: discharges `SB #669`'s
     `p3_helev_only_implies_fekete_floor_one` directly to yield `feketeKrasikovFloor 3 1 = 1`.
   - `p3_concrete_cover_uniform_kappa_implies_fekete_floor_one`: instantiates directly on
     `SB #669`'s concrete `2`-branch cover (`p3_concrete_two_branch_cover`, `W₂ = 3 / 32`).
3. **Principal declaration (`SB #706`):**
   - `krasikov_multi_branch_neg_moment_decorrelation_amgm_core`.
-/

namespace CollatzAnalytic.KrasikovMultiBranchNegMomentDecorrelationAMGMCore

noncomputable section

open scoped BigOperators Classical
open Filter
open CollatzAnalytic.KrasikovMultiBranchNegMomentDecorrelationAMGMBase
open CollatzAnalytic.KrasikovColdSublevelLegendreAndSB677BinomialCore
open CollatzAnalytic.KrasikovUltrametricMuckenhouptAndOdometerCv0Core
open CollatzAnalytic.KrasikovNegativeMomentElevationAndBootstrapCore
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovBellmanDoobQuotientBase
open CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore
open CollatzAnalytic.KrasikovOperatorL2SandwichAndDoobKLConvergenceCore
open CollatzAnalytic.KrasikovDoobOdometerIsometryAndMartingaleOrthogonalityBase
open CollatzAnalytic.KrasikovUltrametricConvexDominationAndCoifmanFeffermanBase

/-! ## 1. Strict Negative-Moment Sub-Multiplicativity for Non-Constant Weights -/

/-- Strict negative-moment Hölder bound for any positive non-constant weight `w` on a finite
non-empty type: for all `0 < t < q`, `E[w^{-t}] < (E[w^{-q}])^{t / q}`. -/
theorem avgOver_neg_rpow_lt_of_nonconst {U : Type*} [Fintype U] [Nonempty U]
    {w : U → ℝ} (hw : ∀ u, 0 < w u) (hnc : ∃ u₁ u₂ : U, w u₁ ≠ w u₂)
    {t q : ℝ} (ht : 0 < t) (htq : t < q) :
    avgOver (fun u : U => (w u) ^ (-t)) <
      (avgOver (fun u : U => (w u) ^ (-q))) ^ (t / q) := by
  have hq : 0 < q := lt_trans ht htq
  set θ : ℝ := t / q
  have hθ0 : 0 < θ := div_pos ht hq
  have hθ1 : θ < 1 := (div_lt_one hq).mpr htq
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  set E : ℝ := avgOver (fun u : U => (w u) ^ (-q))
  have hE : 0 < E := avgOver_pos fun u => Real.rpow_pos_of_pos (hw u) _
  let a : U → ℝ := fun u => (w u) ^ (-q) / E
  have ha_pos : ∀ u, 0 < a u := fun u => div_pos (Real.rpow_pos_of_pos (hw u) _) hE
  -- Since `w` is non-constant and `q > 0`, `a` cannot be identically `1`.
  have hne1 : ∃ u₀ : U, a u₀ ≠ 1 := by
    rcases hnc with ⟨u₁, u₂, hne⟩
    by_contra hall
    push Not at hall
    have heq1 : (w u₁) ^ (-q) = E := (div_eq_one_iff_eq hE.ne').mp (hall u₁)
    have heq2 : (w u₂) ^ (-q) = E := (div_eq_one_iff_eq hE.ne').mp (hall u₂)
    have hlog := congrArg Real.log (heq1.trans heq2.symm)
    rw [Real.log_rpow (hw u₁), Real.log_rpow (hw u₂)] at hlog
    have hlogw : Real.log (w u₁) = Real.log (w u₂) :=
      mul_left_cancel₀ (by linarith : -q ≠ 0) hlog
    exact hne (Real.log_injOn_pos (hw u₁) (hw u₂) hlogw)
  have hpt_le : ∀ u : U, (a u) ^ θ ≤ θ * a u + (1 - θ) := fun u => by
    have h := Real.geom_mean_le_arith_mean2_weighted hθ0.le h1θ.le (ha_pos u).le zero_le_one
      (by ring : θ + (1 - θ) = 1)
    simpa [Real.one_rpow] using h
  have hpt_lt : ∃ u₀ : U, (a u₀) ^ θ < θ * a u₀ + (1 - θ) := by
    rcases hne1 with ⟨u₀, hu₀⟩
    refine ⟨u₀, ?_⟩
    have hlog_ne : Real.log (a u₀) ≠ 0 := fun h0 =>
      hu₀ (Real.log_injOn_pos (ha_pos u₀) (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by rw [Real.log_one]; exact h0))
    have hs := strictConvexOn_exp.2 (Set.mem_univ (Real.log (a u₀))) (Set.mem_univ (0 : ℝ))
      hlog_ne hθ0 h1θ (by ring : θ + (1 - θ) = 1)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one,
      Real.exp_log (ha_pos u₀)] at hs
    rwa [mul_comm θ (Real.log (a u₀)), ← Real.rpow_def_of_pos (ha_pos u₀)] at hs
  have hsum_lt : ∑ u : U, (a u) ^ θ < ∑ u : U, (θ * a u + (1 - θ)) :=
    Finset.sum_lt_sum (fun u _ => hpt_le u) (let ⟨u₀, hu₀⟩ := hpt_lt; ⟨u₀, Finset.mem_univ u₀, hu₀⟩)
  have hc_pos : (0 : ℝ) < (Fintype.card U : ℝ) := by exact_mod_cast Fintype.card_pos (α := U)
  have havg_lt : avgOver (fun u : U => (a u) ^ θ) < 1 := by
    have hrhs : avgOver (fun u : U => θ * a u + (1 - θ)) = 1 := by
      unfold avgOver
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
          Finset.card_univ, add_div, mul_div_assoc]
      have hEa : (∑ u : U, a u) / (Fintype.card U : ℝ) = 1 := by
        dsimp [a]; rw [← Finset.sum_div, div_right_comm]
        exact div_self hE.ne'
      rw [hEa, mul_div_cancel_left₀ _ hc_pos.ne']; ring
    rw [← hrhs]; unfold avgOver
    exact div_lt_div_of_pos_right hsum_lt hc_pos
  have hrew : (fun u : U => (w u) ^ (-t)) = (fun u : U => E ^ θ * (a u) ^ θ) := funext fun u => by
    dsimp [a]
    rw [Real.div_rpow (Real.rpow_pos_of_pos (hw u) _).le hE.le,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos hE θ).ne',
        ← Real.rpow_mul (hw u).le]
    congr 1; dsimp [θ]; field_simp [hq.ne']
  rw [hrew, avgOver_const_mul]
  calc E ^ θ * avgOver (fun u : U => (a u) ^ θ) < E ^ θ * 1 :=
        mul_lt_mul_of_pos_left havg_lt (Real.rpow_pos_of_pos hE θ)
    _ = E ^ θ := mul_one _

/-- Shared-parent decorrelation factor is strictly greater than `1` for every non-constant
positive weight `w`, every `r ≥ 2`, every probability vector `p_i > 0`, and every `q > 0`. -/
theorem shared_parent_kappa_gt_one_of_nonconst {U : Type*} [Fintype U] [Nonempty U]
    {w : U → ℝ} (hw : ∀ u, 0 < w u) (hnc : ∃ u₁ u₂ : U, w u₁ ≠ w u₂)
    {r : ℕ} (hr : 2 ≤ r) {pvec : Fin r → ℝ}
    (hp_pos : ∀ i, 0 < pvec i) (hp_sum : ∑ i : Fin r, pvec i = 1)
    {q : ℝ} (hq : 0 < q) :
    1 < kappaFactor w (fun _ u => u) pvec q := by
  have hp_lt1 : ∀ i : Fin r, pvec i < 1 := fun i => by
    have hj : ∃ j : Fin r, j ≠ i := by
      have : i.val = 0 ∨ i.val ≠ 0 := em _
      rcases this with h0 | hne
      · exact ⟨⟨1, by omega⟩, fun he => by have := congrArg Fin.val he; simp [h0] at this⟩
      · exact ⟨⟨0, by omega⟩, fun he => hne (congrArg Fin.val he).symm⟩
    rcases hj with ⟨j, hji⟩
    have hpair : pvec i + pvec j ≤ ∑ k : Fin r, pvec k := by
      have hsub : ({i, j} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => (hp_pos k).le)
      rwa [Finset.sum_pair hji.symm] at this
    linarith [hp_pos j]
  have hnum : avgOver (fun u : U => ∏ i : Fin r, (w u) ^ (-q * pvec i)) =
      avgOver (fun u : U => (w u) ^ (-q)) := by
    congr 1; funext u
    rw [← Real.rpow_sum_of_pos (hw u)]
    congr 1
    rw [← Finset.mul_sum, hp_sum, mul_one]
  set E : ℝ := avgOver (fun u : U => (w u) ^ (-q))
  have hE : 0 < E := avgOver_pos fun u => Real.rpow_pos_of_pos (hw u) _
  have hden_pos : 0 < ∏ i : Fin r, avgOver (fun u : U => (w u) ^ (-q * pvec i)) :=
    Finset.prod_pos fun i _ => avgOver_pos fun u => Real.rpow_pos_of_pos (hw u) _
  have hfac_lt : ∀ i : Fin r,
      avgOver (fun u : U => (w u) ^ (-q * pvec i)) < E ^ (pvec i) := fun i => by
    have hlt := avgOver_neg_rpow_lt_of_nonconst hw hnc
      (t := q * pvec i) (q := q) (mul_pos hq (hp_pos i))
      (by nlinarith [hp_lt1 i])
    have heq1 : (fun u : U => (w u) ^ (-(q * pvec i))) = (fun u : U => (w u) ^ (-q * pvec i)) := by
      funext u; congr 1; ring
    have heq2 : q * pvec i / q = pvec i := mul_div_cancel_left₀ _ hq.ne'
    rwa [heq1, heq2] at hlt
  have hprod_lt : ∏ i : Fin r, avgOver (fun u : U => (w u) ^ (-q * pvec i)) <
      ∏ i : Fin r, E ^ (pvec i) := by
    have hsum_log : ∑ i : Fin r, Real.log (avgOver (fun u : U => (w u) ^ (-q * pvec i))) <
        ∑ i : Fin r, Real.log (E ^ (pvec i)) :=
      Finset.sum_lt_sum
        (fun i _ => (Real.log_lt_log (avgOver_pos fun u => Real.rpow_pos_of_pos (hw u) _) (hfac_lt i)).le)
        ⟨⟨0, by omega⟩, Finset.mem_univ _,
          Real.log_lt_log (avgOver_pos fun u => Real.rpow_pos_of_pos (hw u) _) (hfac_lt _)⟩
    rw [← Real.log_prod (fun i _ => (avgOver_pos fun u => Real.rpow_pos_of_pos (hw u) _).ne'),
        ← Real.log_prod (fun i _ => (Real.rpow_pos_of_pos hE _).ne')] at hsum_log
    exact (Real.log_lt_log_iff hden_pos (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos hE _)).mp hsum_log
  have hprod_eq : ∏ i : Fin r, E ^ (pvec i) = E := by
    rw [← Real.rpow_sum_of_pos hE, hp_sum, Real.rpow_one]
  rw [hprod_eq] at hprod_lt
  unfold kappaFactor kappaCross
  rw [hnum, one_lt_div hden_pos]
  exact hprod_lt

/-! ## 2. Part B.1: Exact `SB #677` Shared-Parent Multiplicative Cascade Identity -/

/-- Single-step `SB #677` decorrelation base
`E[w^{-q}] / ∏_i E[w^{-q * p_i}]` over `Fin p`. -/
def sb677BaseKappa (p : ℕ) (c : ℝ) {r : ℕ} (pvec : Fin r → ℝ) (q : ℝ) : ℝ :=
  avgOver (fun d : Fin p => (sb677StepWeight p c d) ^ (-q)) /
    ∏ i : Fin r, avgOver (fun d : Fin p => (sb677StepWeight p c d) ^ (-q * pvec i))

/-- `M`-level `SB #677` shared-parent cascade decorrelation factor on `Fin (M - 1) → Fin p`. -/
def sb677Kappa (p M : ℕ) (c : ℝ) {r : ℕ} (pvec : Fin r → ℝ) (q : ℝ) : ℝ :=
  kappaFactor (sb677ProdWeight p (M - 1) c) (fun _ u => u) pvec q

/-- Bridge between `avgOver` and `SB #704`'s `negMomentAvg`. -/
lemma avgOver_neg_rpow_eq_negMomentAvg {U : Type*} [Fintype U] (H : U → ℝ) (q : ℝ) :
    avgOver (fun u : U => (H u) ^ (-q)) = negMomentAvg H q := rfl

/-- Exact `SB #677` single-step negative-moment formula. -/
lemma sb677_step_avg_eq {p : ℕ} (hp : 2 ≤ p) (c q : ℝ) :
    avgOver (fun d : Fin p => (sb677StepWeight p c d) ^ (-q)) =
      (c ^ (-q) + ((p : ℝ) - 1) * (sb677WHi p c) ^ (-q)) / (p : ℝ) := by
  let d0 : Fin p := ⟨0, by omega⟩
  have hset0 : Finset.univ.filter (fun d : Fin p => d.val = 0) = {d0} := by
    ext d; simp [d0, Fin.ext_iff]
  have hcard : (Finset.univ.filter fun d : Fin p => ¬d.val = 0).card = p - 1 := by
    have hset : Finset.univ.filter (fun d : Fin p => ¬d.val = 0) = Finset.univ.erase d0 := by
      ext d; simp [d0, Fin.ext_iff]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  unfold avgOver
  rw [Fintype.card_fin]
  congr 1
  have hrew : ∀ d : Fin p, (sb677StepWeight p c d) ^ (-q) =
      if d.val = 0 then c ^ (-q) else (sb677WHi p c) ^ (-q) := fun d => by
    unfold sb677StepWeight; split_ifs <;> rfl
  simp_rw [hrew]
  rw [Finset.sum_ite, hset0, Finset.sum_singleton, Finset.sum_const, hcard, nsmul_eq_mul,
      Nat.cast_sub (by omega), Nat.cast_one]

/-- **Part B.1 (Exact `SB #677` shared-parent cascade identity):**
`κ_{M, r}(q) = (E[w^{-q}] / ∏_i E[w^{-q * p_i}])^{M - 1}` for all `p ≥ 2`, `0 < c < 1`,
`M ≥ 1`, `∑_i p_i = 1`, and `q : ℝ`. -/
theorem sb677Kappa_eq_base_pow {p M : ℕ} (hp : 2 ≤ p) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {r : ℕ} {pvec : Fin r → ℝ} (hp_sum : ∑ i : Fin r, pvec i = 1) (q : ℝ) :
    sb677Kappa p M c pvec q = (sb677BaseKappa p c pvec q) ^ (M - 1) := by
  have hpos_prod : ∀ u : Fin (M - 1) → Fin p, 0 < sb677ProdWeight p (M - 1) c u := fun u =>
    Finset.prod_pos fun i _ => sb677StepWeight_pos hp hc0 hc1 (u i)
  have hnum : avgOver (fun u : Fin (M - 1) → Fin p =>
      ∏ i : Fin r, (sb677ProdWeight p (M - 1) c u) ^ (-q * pvec i)) =
      (avgOver (fun d : Fin p => (sb677StepWeight p c d) ^ (-q))) ^ (M - 1) := by
    have hsimp : (fun u : Fin (M - 1) → Fin p =>
        ∏ i : Fin r, (sb677ProdWeight p (M - 1) c u) ^ (-q * pvec i)) =
        (fun u : Fin (M - 1) → Fin p => (sb677ProdWeight p (M - 1) c u) ^ (-q)) := funext fun u => by
      rw [← Real.rpow_sum_of_pos (hpos_prod u)]
      congr 1; rw [← Finset.mul_sum, hp_sum, mul_one]
    rw [hsimp, avgOver_neg_rpow_eq_negMomentAvg, sb677_negMomentAvg_eq hp hc0 hc1 q,
        sb677_step_avg_eq hp c q]
  have hden : (∏ i : Fin r, avgOver (fun u : Fin (M - 1) → Fin p =>
      (sb677ProdWeight p (M - 1) c u) ^ (-q * pvec i))) =
      (∏ i : Fin r, avgOver (fun d : Fin p => (sb677StepWeight p c d) ^ (-q * pvec i))) ^ (M - 1) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    have heq : -q * pvec i = -(q * pvec i) := by ring
    simp_rw [heq]
    rw [avgOver_neg_rpow_eq_negMomentAvg, sb677_negMomentAvg_eq hp hc0 hc1 (q * pvec i),
        sb677_step_avg_eq hp c (q * pvec i)]
  unfold sb677Kappa kappaFactor kappaCross sb677BaseKappa
  rw [hnum, hden, div_pow]

/-- Unconditional strict positivity and exponential blow-up of `sb677Kappa` for every
`p ≥ 2`, `0 < c < 1`, `r ≥ 2`, `p_i > 0`, `∑_i p_i = 1`, and `q > 0`. -/
theorem sb677Kappa_exp_blowup {p : ℕ} (hp : 2 ≤ p) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {r : ℕ} (hr : 2 ≤ r) {pvec : Fin r → ℝ}
    (hp_pos : ∀ i, 0 < pvec i) (hp_sum : ∑ i : Fin r, pvec i = 1)
    {q : ℝ} (hq : 0 < q) :
    1 < sb677BaseKappa p c pvec q ∧
      (∀ M : ℕ, 2 ≤ M → 1 < sb677Kappa p M c pvec q) ∧
      (∀ M₁ M₂ : ℕ, 1 ≤ M₁ → M₁ < M₂ →
        sb677Kappa p M₁ c pvec q < sb677Kappa p M₂ c pvec q) ∧
      Tendsto (fun M : ℕ => sb677Kappa p M c pvec q) atTop atTop := by
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  have hnc : ∃ d₁ d₂ : Fin p, sb677StepWeight p c d₁ ≠ sb677StepWeight p c d₂ := by
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
    simp only [sb677StepWeight, ↓reduceIte, (by decide : (1 : ℕ) ≠ 0)]
    linarith [sb677WHi_gt_one hp hc1]
  have hbase_eq : sb677BaseKappa p c pvec q =
      kappaFactor (sb677StepWeight p c) (fun _ d => d) pvec q := by
    unfold sb677BaseKappa kappaFactor kappaCross
    congr 1; congr 1; funext d
    rw [← Real.rpow_sum_of_pos (sb677StepWeight_pos hp hc0 hc1 d)]
    congr 1; rw [← Finset.mul_sum, hp_sum, mul_one]
  have hbase_gt1 : 1 < sb677BaseKappa p c pvec q := by
    rw [hbase_eq]
    exact shared_parent_kappa_gt_one_of_nonconst
      (sb677StepWeight_pos hp hc0 hc1) hnc hr hp_pos hp_sum hq
  refine ⟨hbase_gt1, ?_, ?_, ?_⟩
  · intro M hM
    rw [sb677Kappa_eq_base_pow hp hc0 hc1 hp_sum q]
    exact one_lt_pow₀ hbase_gt1 (by omega)
  · intro M₁ M₂ h1 h12
    rw [sb677Kappa_eq_base_pow hp hc0 hc1 hp_sum q,
        sb677Kappa_eq_base_pow hp hc0 hc1 hp_sum q]
    exact pow_lt_pow_right₀ hbase_gt1 (by omega)
  · have hfun : (fun M : ℕ => sb677Kappa p M c pvec q) =
        (fun M : ℕ => (sb677BaseKappa p c pvec q) ^ (M - 1)) :=
      funext fun M => sb677Kappa_eq_base_pow hp hc0 hc1 hp_sum q
    rw [hfun]
    exact (tendsto_pow_atTop_atTop_of_one_lt hbase_gt1).comp (tendsto_sub_atTop_nat 1)

/-- Certified exact rational `SB #677` base-`κ` witnesses matching Wave L26's stdlib
`Fraction` oracle (`exact_decorr_verify.json`) for `(p, c, r = q)`:
`(3, 1/100, 2) → 29803/10201`, `(3, 1/4, 2) → 43/25`, `(3, 1/100, 3) → 8910305/1030301`,
`(5, 1/100, 2) → 49813/10609`, `(5, 1/100, 5) → 6187749501319/11592740743`. -/
theorem sb677_certified_base_kappa_witnesses :
    sb677BaseKappa 3 (1 / 100 : ℝ) (fun _ : Fin 2 => (1 / 2 : ℝ)) 2 = 29803 / 10201 ∧
    sb677BaseKappa 3 (1 / 4 : ℝ) (fun _ : Fin 2 => (1 / 2 : ℝ)) 2 = 43 / 25 ∧
    sb677BaseKappa 3 (1 / 100 : ℝ) (fun _ : Fin 3 => (1 / 3 : ℝ)) 3 = 8910305 / 1030301 ∧
    sb677BaseKappa 5 (1 / 100 : ℝ) (fun _ : Fin 2 => (1 / 2 : ℝ)) 2 = 49813 / 10609 ∧
    sb677BaseKappa 5 (1 / 100 : ℝ) (fun _ : Fin 5 => (1 / 5 : ℝ)) 5 =
      6187749501319 / 11592740743 := by
  have heval : ∀ (p r : ℕ) (hp : 2 ≤ p) (c : ℝ),
      sb677BaseKappa p c (fun _ : Fin r => (1 / (r : ℝ))) (r : ℝ) =
        ((c ^ (-(r : ℤ)) + ((p : ℝ) - 1) * (sb677WHi p c) ^ (-(r : ℤ))) / (p : ℝ)) /
          (((c ^ (-1 : ℤ) + ((p : ℝ) - 1) * (sb677WHi p c) ^ (-1 : ℤ)) / (p : ℝ)) ^ r) := by
    intro p r hp c
    unfold sb677BaseKappa
    rw [sb677_step_avg_eq hp c (r : ℝ)]
    have hprod : ∏ _i : Fin r, avgOver (fun d : Fin p =>
        (sb677StepWeight p c d) ^ (-(r : ℝ) * (1 / (r : ℝ)))) =
        (avgOver (fun d : Fin p => (sb677StepWeight p c d) ^ (-1 : ℝ))) ^ r := by
      by_cases hr : r = 0
      · subst hr; simp
      · have hne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
        have harg : -(r : ℝ) * (1 / (r : ℝ)) = -1 := by field_simp [hne]
        simp_rw [harg, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod, sb677_step_avg_eq hp c 1]
    simp only [← Real.rpow_intCast]; norm_cast
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := heval 3 2 (by decide) (1 / 100 : ℝ); push_cast at h; rw [h]; unfold sb677WHi; norm_num
  · have h := heval 3 2 (by decide) (1 / 4 : ℝ); push_cast at h; rw [h]; unfold sb677WHi; norm_num
  · have h := heval 3 3 (by decide) (1 / 100 : ℝ); push_cast at h; rw [h]; unfold sb677WHi; norm_num
  · have h := heval 5 2 (by decide) (1 / 100 : ℝ); push_cast at h; rw [h]; unfold sb677WHi; norm_num
  · have h := heval 5 5 (by decide) (1 / 100 : ℝ); push_cast at h; rw [h]; unfold sb677WHi; norm_num

/-! ## 3. Part B.2: Exact Conditional `SB #669` `Q1` Bridge (`θ = 0`) -/

/-- Exact bridge from `avgOver` on the subtype `{ r : ℕ // r ∈ coprimeModP p (1 + M) }` to
`negMomentSyracuse p c α M q`. -/
lemma avgOver_coprimeModP_eq_negMomentSyracuse (p : ℕ) (c : ℤ) (α : ℝ) (M : ℕ) (q : ℝ) :
    avgOver (fun r : { x : ℕ // x ∈ coprimeModP p (1 + M) } =>
      (normalizedSyracuseDensity p c α M r.val) ^ (-q)) =
      negMomentSyracuse p c α M q := by
  unfold avgOver negMomentSyracuse
  rw [Fintype.card_coe, Finset.sum_coe_sort (coprimeModP p (1 + M))
    (fun r => (normalizedSyracuseDensity p c α M r) ^ (-q))]
  ring

/-- Abstract `θ = 0` elevation reduction: if a family of positive densities satisfies the `r = 2`
equal-weight AM-GM decorrelation bound with `W₂ > 0` and uniform `κ_{M, 2}(q) ≤ C_q`, then
`E[H_{M+1}^{-q}] ≤ (W₂^{-q} * C_q) * (E[H_M^{-q/2}])^2 + 0 * E[H_M^{-q}]`. -/
theorem uniform_kappa_pair_implies_helev_zero
    (U : ℕ → Type*) [∀ M, Fintype (U M)] [∀ M, Nonempty (U M)]
    (H : ∀ M, U M → ℝ) (hH : ∀ M, 1 ≤ M → ∀ u, 0 < H M u)
    (g₁ g₂ : ∀ M, U (M + 1) → U M) {W₂ q C_q : ℝ}
    (hW₂ : 0 < W₂) (hq : 0 < q)
    (hstep : ∀ M, 1 ≤ M → ∀ u : U (M + 1),
      (W₂ / 2) * (H M (g₁ M u) + H M (g₂ M u)) ≤ H (M + 1) u)
    (hkap : ∀ M, 1 ≤ M → kappaPairEqCross (H M) (g₁ M) (g₂ M) q ≤ C_q) :
    ∀ M, 1 ≤ M →
      avgOver (fun u : U (M + 1) => (H (M + 1) u) ^ (-q)) ≤
        (W₂ ^ (-q) * C_q) * (avgOver (fun v : U M => (H M v) ^ (-(q / 2)))) ^ 2 +
          0 * avgOver (fun v : U M => (H M v) ^ (-q)) := by
  intro M hM
  rw [zero_mul, add_zero]
  have ham := amgm_pair_eq_neg_moment_bound (hH M hM) hW₂ hq (hstep M hM)
  have hWq : 0 ≤ W₂ ^ (-q) := (Real.rpow_pos_of_pos hW₂ _).le
  have hsq : 0 ≤ (avgOver (fun v : U M => (H M v) ^ (-(q / 2)))) ^ 2 := sq_nonneg _
  exact ham.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hkap M hM) hWq) hsq)

/-- **Part B.2 (Conditional `SB #669` `Q1` bridge):**
If `normalizedSyracuseDensity 3 1 1` satisfies an `r = 2`, equal-weight AM-GM lower bound with
`W₂ > 0` and uniform decorrelation bound `κ_{M, 2}(q) ≤ C_q` for all `q > 0` and all `M ≥ 1`,
then `SB #669`'s `p3_helev_only_implies_fekete_floor_one` directly yields
`feketeKrasikovFloor 3 1 = 1`. -/
theorem p3_uniform_kappa_implies_fekete_floor_one
    (g₁ g₂ : ∀ M : ℕ,
      { r : ℕ // r ∈ coprimeModP 3 (1 + (M + 1)) } →
      { r : ℕ // r ∈ coprimeModP 3 (1 + M) })
    {W₂ : ℝ} (hW₂ : 0 < W₂)
    (hstep : ∀ M : ℕ, 1 ≤ M → ∀ u : { r : ℕ // r ∈ coprimeModP 3 (1 + (M + 1)) },
      (W₂ / 2) * (normalizedSyracuseDensity 3 1 1 M (g₁ M u).val +
        normalizedSyracuseDensity 3 1 1 M (g₂ M u).val) ≤
        normalizedSyracuseDensity 3 1 1 (M + 1) u.val)
    (hkap : ∀ q : ℝ, 0 < q → ∃ C_q : ℝ, 0 ≤ C_q ∧ ∀ M : ℕ, 1 ≤ M →
      kappaPairEqCross (fun v : { r : ℕ // r ∈ coprimeModP 3 (1 + M) } =>
        normalizedSyracuseDensity 3 1 1 M v.val) (g₁ M) (g₂ M) q ≤ C_q) :
    feketeKrasikovFloor 3 1 = 1 := by
  have : ∀ M : ℕ, Nonempty { r : ℕ // r ∈ coprimeModP 3 (1 + M) } := fun M =>
    let ⟨r, hr⟩ := coprimeModP_nonempty (p := 3) (k := 1 + M) (by decide) (by omega)
    ⟨⟨r, hr⟩⟩
  have hpos : ∀ M : ℕ, 1 ≤ M →
      ∀ v : { r : ℕ // r ∈ coprimeModP 3 (1 + M) },
        0 < normalizedSyracuseDensity 3 1 1 M v.val := by
    intro M _ v
    have hc1 : ¬ ((3 : ℤ) ∣ (1 : ℤ)) := by decide
    have hsd := (p3_normalizedSyracuseDensity_sandwich_kirchhoffWeight hc1 M v.val v.property).1
    rw [← statSyracuseDensity_three_one_eq_kirchhoffWeight hc1 v.property] at hsd
    linarith [statSyracuseDensity_three_one_pos hc1 v.property]
  refine p3_helev_only_implies_fekete_floor_one fun q hq => ?_
  obtain ⟨C_q, hCq, hκ⟩ := hkap q hq
  refine ⟨W₂ ^ (-q) * C_q, 0, by positivity, le_rfl, zero_lt_one, ?_⟩
  intro M hM
  have hlev := uniform_kappa_pair_implies_helev_zero
    (U := fun k => { r : ℕ // r ∈ coprimeModP 3 (1 + k) })
    (H := fun k v => normalizedSyracuseDensity 3 1 1 k v.val)
    hpos g₁ g₂ hW₂ hq hstep hκ M hM
  simpa only [avgOver_coprimeModP_eq_negMomentSyracuse] using hlev

/-- Concrete corollary anchored directly to `SB #669`'s `p3_concrete_two_branch_cover`
(`W₂ = 3 / 32`): there exist concrete branch maps `g₁, g₂` (hitting `1 mod 3` and `2 mod 3`
respectively) such that uniform `κ_{M, 2}(q) ≤ C_q` on `(g₁, g₂)` alone implies
`feketeKrasikovFloor 3 1 = 1`. -/
theorem p3_concrete_cover_uniform_kappa_implies_fekete_floor_one :
    ∃ (g₁ g₂ : ∀ M : ℕ,
        { r : ℕ // r ∈ coprimeModP 3 (1 + (M + 1)) } →
        { r : ℕ // r ∈ coprimeModP 3 (1 + M) }),
      (∀ M u, (g₁ M u).val % 3 = 1 ∧ (g₂ M u).val % 3 = 2) ∧
      ((∀ q : ℝ, 0 < q → ∃ C_q : ℝ, 0 ≤ C_q ∧ ∀ M : ℕ, 1 ≤ M →
          kappaPairEqCross (fun v : { r : ℕ // r ∈ coprimeModP 3 (1 + M) } =>
            normalizedSyracuseDensity 3 1 1 M v.val) (g₁ M) (g₂ M) q ≤ C_q) →
        feketeKrasikovFloor 3 1 = 1) := by
  have hex : ∀ (M : ℕ) (u : { r : ℕ // r ∈ coprimeModP 3 (1 + (M + 1)) }),
      ∃ w₁ w₂ : { x : ℕ // x ∈ coprimeModP 3 (1 + M) },
        w₁.val % 3 = 1 ∧ w₂.val % 3 = 2 ∧
        ((3 / 32 : ℝ) / 2) * (normalizedSyracuseDensity 3 1 1 M w₁.val +
          normalizedSyracuseDensity 3 1 1 M w₂.val) ≤
          normalizedSyracuseDensity 3 1 1 (M + 1) u.val := by
    intro M u
    have hu : u.val ∈ coprimeModP 3 (2 + M) := by
      convert u.property using 2; omega
    obtain ⟨w₁, w₂, hw₁, hw₂, h1, h2, hbd⟩ := p3_concrete_two_branch_cover hu
    exact ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩, h1, h2, by linarith⟩
  choose g₁ g₂ hmod₁ hmod₂ hbd using hex
  exact ⟨g₁, g₂, fun M u => ⟨hmod₁ M u, hmod₂ M u⟩,
    fun hkap => p3_uniform_kappa_implies_fekete_floor_one g₁ g₂ (by norm_num)
      (fun M _ u => hbd M u) hkap⟩

/-! ## 4. Principal Declaration (`SB #706`) -/

/-- Principal `SB #706` theorem (`collatz_conjecture_closed = false`):
packages Part A (universal finite weighted AM-GM negative-moment decorrelation bound and
geometric-mean equality, exact `r = 2` equal-weight participation-ratio identity, and exact
Haar-marginal affine-shift bijectivity with `mod p` / `mod p^2` non-Wieferich disjointness and
certified `p = 3, 5` witnesses) and Part B (`SB #677` shared-parent cascade identity, strict
exponential blow-up with certified Wave L26 exact rational witnesses, and exact conditional
`SB #669` `p3_helev_only_implies_fekete_floor_one` bridge). -/
theorem krasikov_multi_branch_neg_moment_decorrelation_amgm_core :
    -- (A1) Finite weighted AM-GM negative-moment decorrelation bound & equality
    (∀ {U_prev U_next : Type} [Fintype U_prev] [Fintype U_next] [Nonempty U_prev]
      {r : ℕ}, 0 < r → ∀ {H : U_prev → ℝ}, (∀ v, 0 < H v) →
      ∀ {H_next : U_next → ℝ} {g : Fin r → U_next → U_prev} {w : Fin r → ℝ},
      (∀ i, 0 < w i) → ∀ {q : ℝ}, 0 < q →
      (∀ u : U_next, ∑ i : Fin r, w i * H (g i u) ≤ H_next u) →
        avgOver (fun u : U_next => (H_next u) ^ (-q)) ≤
          (branchWeightSum w) ^ (-q) * kappaCross H g (branchProb w) q *
            ∏ i : Fin r, avgOver (fun v : U_prev => (H v) ^ (-q * branchProb w i))) ∧
    -- (A2) Exact `r = 2` equal-weight participation-ratio identity
    (∀ {U : Type} [Fintype U] [Nonempty U] {H : U → ℝ}, (∀ u, 0 < H u) →
      ∀ (g₁ g₂ : U → U) {q : ℝ}, 0 < q →
        Real.log (kappaPairEq H g₁ g₂ q) =
          Real.log (Fintype.card U : ℝ) +
            (Real.log (nEffPair H g₁ g₂ q) - 2 * Real.log (nEffSingle H q)) -
            q * pairGap H g₁ g₂) ∧
    -- (A3) Exact affine-shift bijectivity & non-Wieferich `mod p^2` disjointness + `p = 3, 5`
    (∀ {p M Δ : ℕ}, p.Prime → p % 2 = 1 →
      Function.Bijective (affineShiftMod p M Δ) ∧
      (∀ (hM : 2 ≤ M), p ∣ 2 ^ Δ - 1 → ¬ p ^ 2 ∣ 2 ^ Δ - 1 → ∀ v : ZMod (p ^ M),
        ZMod.castHom (dvd_pow_self p (by omega : M ≠ 0)) (ZMod p) (affineShiftMod p M (p * Δ) v) =
          ZMod.castHom (dvd_pow_self p (by omega : M ≠ 0)) (ZMod p) v ∧
        ZMod.castHom (Nat.pow_dvd_pow p hM) (ZMod (p ^ 2)) (affineShiftMod p M (p * Δ) v) ≠
          ZMod.castHom (Nat.pow_dvd_pow p hM) (ZMod (p ^ 2)) v)) ∧
    -- (A3 witnesses) Certified `p = 3` (`Δ = 2, 6`) and `p = 5` (`Δ = 4, 20`)
    ((orderOf (2 : ZMod 3) = 2 ∧ 3 ∣ 2 ^ 2 - 1 ∧ ¬ 3 ^ 2 ∣ 2 ^ 2 - 1 ∧
        ∀ v : ZMod 9, affineShiftMod 3 2 6 v ≠ v ∧ ¬ (v = 7 ∧ affineShiftMod 3 2 6 v = 7)) ∧
     (orderOf (2 : ZMod 5) = 4 ∧ 5 ∣ 2 ^ 4 - 1 ∧ ¬ 5 ^ 2 ∣ 2 ^ 4 - 1 ∧
        ∀ v : ZMod 25, affineShiftMod 5 2 20 v ≠ v)) ∧
    -- (B1) Exact `SB #677` shared-parent cascade identity & strict exponential blow-up
    (∀ {p M r : ℕ}, 2 ≤ p → 2 ≤ r → ∀ {c q : ℝ}, 0 < c → c < 1 → 0 < q →
      ∀ {pvec : Fin r → ℝ}, (∀ i, 0 < pvec i) → ∑ i : Fin r, pvec i = 1 →
        sb677Kappa p M c pvec q = (sb677BaseKappa p c pvec q) ^ (M - 1) ∧
        1 < sb677BaseKappa p c pvec q ∧
        (2 ≤ M → 1 < sb677Kappa p M c pvec q)) ∧
    -- (B1 witnesses) Exact Wave L26 `Fraction` oracle values
    (sb677BaseKappa 3 (1 / 100 : ℝ) (fun _ : Fin 2 => (1 / 2 : ℝ)) 2 = 29803 / 10201 ∧
     sb677BaseKappa 3 (1 / 4 : ℝ) (fun _ : Fin 2 => (1 / 2 : ℝ)) 2 = 43 / 25 ∧
     sb677BaseKappa 3 (1 / 100 : ℝ) (fun _ : Fin 3 => (1 / 3 : ℝ)) 3 = 8910305 / 1030301 ∧
     sb677BaseKappa 5 (1 / 100 : ℝ) (fun _ : Fin 2 => (1 / 2 : ℝ)) 2 = 49813 / 10609 ∧
     sb677BaseKappa 5 (1 / 100 : ℝ) (fun _ : Fin 5 => (1 / 5 : ℝ)) 5 =
       6187749501319 / 11592740743) ∧
    -- (B2) Conditional `SB #669` `Q1` bridge (`feketeKrasikovFloor 3 1 = 1`)
    (∃ (g₁ g₂ : ∀ M : ℕ,
        { r : ℕ // r ∈ coprimeModP 3 (1 + (M + 1)) } →
        { r : ℕ // r ∈ coprimeModP 3 (1 + M) }),
      (∀ M u, (g₁ M u).val % 3 = 1 ∧ (g₂ M u).val % 3 = 2) ∧
      ((∀ q : ℝ, 0 < q → ∃ C_q : ℝ, 0 ≤ C_q ∧ ∀ M : ℕ, 1 ≤ M →
          kappaPairEqCross (fun v : { r : ℕ // r ∈ coprimeModP 3 (1 + M) } =>
            normalizedSyracuseDensity 3 1 1 M v.val) (g₁ M) (g₂ M) q ≤ C_q) →
        feketeKrasikovFloor 3 1 = 1)) := by
  obtain ⟨⟨ho3, hd3, hnw3, hw3⟩, ⟨ho5, hd5, hnw5, hw5⟩⟩ := certified_p3_p5_affine_shift_witnesses
  refine ⟨?_, ?_, ?_, ?_, ?_, sb677_certified_base_kappa_witnesses,
    p3_concrete_cover_uniform_kappa_implies_fekete_floor_one⟩
  · intro U_prev U_next _ _ _ r hr H hH H_next g w hw q hq hstep
    exact weighted_amgm_neg_moment_bound hr hH hw hq hstep
  · intro U _ _ H hH g₁ g₂ q hq
    exact log_kappaPairEq_decomp hH g₁ g₂ hq
  · intro p M Δ hp hp_odd
    exact ⟨affineShiftMod_bijective hp hp_odd, fun hM hΔ hnW v =>
      let h := affineShiftMod_nonwieferich_mod_p2_disjoint hp hp_odd hM hΔ hnW v
      ⟨h.1, h.2.1⟩⟩
  · exact ⟨⟨ho3, hd3, hnw3, fun v => ⟨(hw3 v).1, (hw3 v).2.1⟩⟩,
           ⟨ho5, hd5, hnw5, fun v => (hw5 v).1⟩⟩
  · intro p M r hp hr c q hc0 hc1 hq pvec hp_pos hp_sum
    obtain ⟨hb, hgt, _, _⟩ := sb677Kappa_exp_blowup hp hc0 hc1 hr hp_pos hp_sum hq
    exact ⟨sb677Kappa_eq_base_pow hp hc0 hc1 hp_sum q, hb, hgt M⟩

end

end CollatzAnalytic.KrasikovMultiBranchNegMomentDecorrelationAMGMCore

-- APAF Bioinformatics | KrasikovMultiBranchNegMomentDecorrelationAMGMCore.lean | Approved | 2026-12-27
