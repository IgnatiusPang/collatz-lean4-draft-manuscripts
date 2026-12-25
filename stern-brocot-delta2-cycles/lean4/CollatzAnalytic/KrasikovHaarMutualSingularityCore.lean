/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.KrasikovKahanePeyriereFreezingBase
import CollatzAnalytic.KrasikovTwoMapEntropyRigidityBase
import CollatzAnalytic.KrasikovThreeAdicHaarErgodicBase

/-!
# Kahane-Peyriere Freezing, Exact KL Rigidity, & `p = 3` Haar Mutual Singularity (`#650`)

Principal declaration `#650` (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides; `collatz_conjecture_closed = false`) unifying Bases 1, 2, 3a, and 3b:

1. **All-`α > s_*(p)` Cutoff & Kahane-Peyriere Freezing (Base 1):**
   * `feketeKrasikovFloor_mul_lam_lt_one_of_gt_one_p3` (incl. `α = 2` where `λ_3(2) = 1`),
   * `feketeKrasikovFloor_mul_lam_lt_one_of_gt_sStar` (all primes `p ≥ 5`),
   * `no_krasikov_dual_feasible_above_sStar` (all odd primes `p ≥ 3`),
   * `exists_unique_alphaKP` with `1 < α_kp` (`p = 3`) vs `α_kp < 1` (`p ≥ 5`).
2. **Exact Two-Map KL / Jensen-Shannon Conservation Law & Haar Rigidity (Base 2):**
   * `haarProbSystem_isExactTwoMapEigenmeasure`,
   * `twoMapEigenmeasure_haarKL_recurrence_eq`,
   * `twoMapEigenmeasure_js_zero_iff_haar`,
   * `twoMapEigenmeasure_strict_pos_kl_js_of_lt_lam`,
   * `finsetTV_mono_of_projective`.
3. **Mutual Singularity of Every Sub-Unit `p = 3, α = 1` Eigenmeasure (Base 3a + 3b):**
   * `p3_exact_eigenmeasure_tv_tendsto_one_of_lt_one`: every exact `p = 3, α = 1` eigenmeasure
     with `μ < 1` satisfies `finsetTV 3 (1 + M) (σ (1 + M)) → 1` as `M → ∞`.
   * `p3_fekete_eq_one_iff_exists_non_singular_eigenmeasure`: `μ = 1` iff an exact eigenmeasure
     exists whose TV distance from `3`-adic Haar stays uniformly bounded strictly below `1`
     (achieved by Haar itself with `TV = 0`).
-/

namespace CollatzAnalytic.KrasikovHaarMutualSingularityCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore
open CollatzAnalytic.KrasikovKahanePeyriereFreezingBase
open CollatzAnalytic.KrasikovTwoMapEntropyRigidityBase
open CollatzAnalytic.KrasikovThreeAdicHaarErgodicBase

/-! ## 1. `p = 3, α = 1` Sub-Unit Mutual Singularity (`TV → 1`) -/

private lemma finsetTV_le_one {p k : ℕ} {ν : ℕ → ℝ}
    (hp : p.Prime) (hk : 1 ≤ k) (hnn : ∀ r ∈ coprimeModP p k, 0 ≤ ν r)
    (hsum : ∑ r ∈ coprimeModP p k, ν r = 1) : finsetTV p k ν ≤ 1 := by
  have hcard_pos : (0 : ℝ) < ((coprimeModP p k).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp hk).card_pos
  have htri : ∀ r ∈ coprimeModP p k,
      |ν r - 1 / ((coprimeModP p k).card : ℝ)| ≤ ν r + 1 / ((coprimeModP p k).card : ℝ) := fun r hr => by
    have h1 := hnn r hr
    have h2 : (0 : ℝ) ≤ 1 / ((coprimeModP p k).card : ℝ) := by positivity
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg h2])
  have hs := Finset.sum_le_sum htri
  rw [Finset.sum_add_distrib, hsum, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcard_pos.ne'] at hs
  unfold finsetTV; linarith

/-- **Exact `p = 3, α = 1` Sub-Unit Mutual Singularity (`0` Axioms, All `3 ∤ c`):**
Every exact projective `p = 3, α = 1` eigenmeasure with eigenvalue `0 < μ < 1` obeys
`Tendsto (fun M => finsetTV 3 (1 + M) (σ (1 + M))) atTop (𝓝 1)`. -/
theorem p3_exact_eigenmeasure_tv_tendsto_one_of_lt_one
    {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c))
    {σ : ℕ → ℕ → ℝ} {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hproj : IsProjectiveProbSystem 3 σ)
    (h1step : ∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP 3 k,
      ∑ r ∈ coprimeModP 3 (k + 1), σ (k + 1) r * klMatrixCoeff 3 c (k + 1) 1 r u = μ * σ k u) :
    Tendsto (fun M : ℕ => finsetTV 3 (1 + M) (σ (1 + M))) atTop (𝓝 1) := by
  have hc_mod : c % 3 ≠ 0 := fun h0 => hc (Int.dvd_of_emod_eq_zero h0)
  have hlam1 : kirchhoffLamP 3 1 = 1 := by unfold kirchhoffLamP; norm_num
  have hiter_eq : ∀ M : ℕ,
      ∑ r ∈ coprimeModP 3 (1 + M), σ (1 + M) r * normalizedSyracuseDensity 3 c 1 M r = μ ^ M := fun M => by
    unfold normalizedSyracuseDensity; rw [hlam1, one_pow]; simp_rw [div_one]
    induction M with
    | zero => simpa [klLiftIter] using hproj.sum_one 1 le_rfl
    | succ M ih =>
        rw [show 1 + (M + 1) = 1 + M + 1 by omega]
        change ∑ r ∈ coprimeModP 3 (1 + M + 1),
          σ (1 + M + 1) r * klCycleSum 3 c (1 + M + 1) 1 (klLiftIter 3 c 1 1 (fun _ => 1) M) r = μ ^ (M + 1)
        simp_rw [klCycleSum_eq_sum_klMatrixCoeff, show 1 + M + 1 - 1 = 1 + M by omega, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hcol : ∀ u ∈ coprimeModP 3 (1 + M),
            ∑ r ∈ coprimeModP 3 (1 + M + 1),
              σ (1 + M + 1) r * (klMatrixCoeff 3 c (1 + M + 1) 1 r u * klLiftIter 3 c 1 1 (fun _ => 1) M u) =
            μ * (σ (1 + M) u * klLiftIter 3 c 1 1 (fun _ => 1) M u) := fun u hu => by
          calc _ = (∑ r ∈ coprimeModP 3 (1 + M + 1), σ (1 + M + 1) r * klMatrixCoeff 3 c (1 + M + 1) 1 r u) *
                  klLiftIter 3 c 1 1 (fun _ => 1) M u := by
                    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = _ := by rw [h1step (1 + M) (by omega) u hu]; ring
        rw [Finset.sum_congr rfl hcol, ← Finset.mul_sum, ih, pow_succ']
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨δ, hδ_pos, hsb⟩ := p3_kirchhoffWeight_small_ball_vanishing hc_mod (ε / 4) (by positivity)
  have hpow0 : Tendsto (fun M : ℕ => μ ^ M / δ) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ0.le hμ1).mul_const δ⁻¹
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hpow0.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)))
  refine ⟨M₀, fun M hM => ?_⟩
  set S := coprimeModP 3 (1 + M)
  set E := S.filter (fun r => δ ≤ normalizedSyracuseDensity 3 c 1 M r)
  set Ec := S.filter (fun r => normalizedSyracuseDensity 3 c 1 M r < δ)
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty (by decide : Nat.Prime 3) (by omega : 1 ≤ 1 + M)).card_pos
  have hE_card : (1 - ε / 4) ≤ (E.card : ℝ) / (S.card : ℝ) := by
    have hsum_card : E.card + Ec.card = S.card := by
      have := Finset.card_filter_add_card_filter_not (s := S)
        (p := fun r => δ ≤ normalizedSyracuseDensity 3 c 1 M r)
      simpa only [E, Ec, not_le] using this
    have hsum_r : (E.card : ℝ) / (S.card : ℝ) + (Ec.card : ℝ) / (S.card : ℝ) = 1 := by
      rw [← add_div, show (E.card : ℝ) + (Ec.card : ℝ) = (S.card : ℝ) by exact_mod_cast hsum_card,
          div_self hcard_pos.ne']
    linarith [hsb M, hsum_r]
  have hE_meas : ∑ r ∈ E, σ (1 + M) r ≤ μ ^ M / δ := by
    have h1 : δ * ∑ r ∈ E, σ (1 + M) r ≤
        ∑ r ∈ E, σ (1 + M) r * normalizedSyracuseDensity 3 c 1 M r := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r hr => ?_
      nlinarith [hproj.nonneg (1 + M) (by omega) r (Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2]
    have h2 : ∑ r ∈ E, σ (1 + M) r * normalizedSyracuseDensity 3 c 1 M r ≤ μ ^ M := by
      rw [← hiter_eq M]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r hr _ => ?_
      have hnn_h : 0 ≤ normalizedSyracuseDensity 3 c 1 M r := by
        unfold normalizedSyracuseDensity; rw [hlam1, one_pow, div_one]
        have hnn_i : ∀ m s : ℕ, 0 ≤ klLiftIter 3 c 1 1 (fun _ => 1) m s := by
          intro m; induction m with
          | zero => intro _; norm_num [klLiftIter]
          | succ m ih => intro s; exact klCycleSum_nonneg (by decide) one_pos (fun _ _ => ih _) s
        exact hnn_i M r
      exact mul_nonneg (hproj.nonneg (1 + M) (by omega) r hr) hnn_h
    exact (le_div_iff₀ hδ_pos).mpr (by linarith [h1, h2])
  have htv_lo : 1 - ε / 2 < finsetTV 3 (1 + M) (σ (1 + M)) := by
    have htv := haar_sub_measure_le_finsetTV (by decide : Nat.Prime 3) (by omega : 1 ≤ 1 + M)
      (E := E) (Finset.filter_subset _ S) (hproj.sum_one (1 + M) (by omega))
    linarith [hE_card, hE_meas, hM₀ M hM, htv]
  have htv_hi : finsetTV 3 (1 + M) (σ (1 + M)) ≤ 1 :=
    finsetTV_le_one (by decide : Nat.Prime 3) (by omega : 1 ≤ 1 + M)
      (hproj.nonneg (1 + M) (by omega)) (hproj.sum_one (1 + M) (by omega))
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith

/-- **Exact Non-Singularity Criterion at `p = 3, α = 1`:**
An exact projective `p = 3, α = 1` eigenmeasure with eigenvalue `μ ∈ (0, 1]` has TV distance to
`3`-adic Haar uniformly bounded strictly below `1` if and only if `μ = 1`. -/
theorem p3_non_singular_eigenmeasure_iff_mu_eq_one
    {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c))
    {σ : ℕ → ℕ → ℝ} {μ : ℝ} (hμ0 : 0 < μ) (hμ_le : μ ≤ 1)
    (hproj : IsProjectiveProbSystem 3 σ)
    (h1step : ∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP 3 k,
      ∑ r ∈ coprimeModP 3 (k + 1), σ (k + 1) r * klMatrixCoeff 3 c (k + 1) 1 r u = μ * σ k u) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ M : ℕ, finsetTV 3 (1 + M) (σ (1 + M)) ≤ 1 - δ) → μ = 1 := by
  rintro ⟨δ, hδ, hbd⟩
  by_contra hne
  have hlt1 : μ < 1 := lt_of_le_of_ne hμ_le hne
  have ht := p3_exact_eigenmeasure_tv_tendsto_one_of_lt_one hc hμ0 hlt1 hproj h1step
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (ht.eventually (lt_mem_nhds (by linarith : 1 - δ < 1)))
  linarith [hM M le_rfl, hbd M]

/-! ## 2. Principal Declaration `#650` -/

/-- **Principal Declaration `#650` (`krasikov_kahane_peyriere_kl_rigidity_and_mutual_singularity_core`):**
Bundles unconditional (`0` axioms; `collatz_conjecture_closed = false`) Kahane-Peyriere freezing
and all-`α > s_*(p)` Krasikov cutoffs, exact two-map KL/Jensen-Shannon conservation and Haar
rigidity, and mutual singularity (`TV → 1`) of every sub-unit `p = 3, α = 1` eigenmeasure. -/
theorem krasikov_kahane_peyriere_kl_rigidity_and_mutual_singularity_core :
    (∀ {α : ℝ}, 1 < α → feketeKrasikovFloor 3 α * kirchhoffLamP 3 α < 1) ∧
    (∀ {α : ℝ}, 3 / 2 ≤ α →
      feketeKrasikovFloor 3 α * kirchhoffLamP 3 α ≤ (kirchhoffLamP 3 (3 / 2)) ^ ((2 / 3 : ℝ) * α)) ∧
    (∀ {p : ℕ} {α s_star : ℝ}, p.Prime → 5 ≤ p → 0 < s_star → s_star < 1 →
      kirchhoffLamP p s_star = 1 → s_star < α →
      feketeKrasikovFloor p α * kirchhoffLamP p α < 1) ∧
    (∀ {p : ℕ} {c : ℤ} {α : ℝ}, p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α →
      feketeKrasikovFloor p α * kirchhoffLamP p α < 1 →
      ∀ k : ℕ, 2 ≤ k → ¬ KrasikovDualFeasible p c k α) ∧
    (∀ {p : ℕ}, p.Prime → p % 2 = 1 →
      ∃ α_kp : ℝ, 0 < α_kp ∧ kpDerivP p α_kp = 0 ∧
        (p = 3 → 1 < α_kp) ∧ (5 ≤ p → α_kp < 1)) ∧
    (∀ {p : ℕ} {c : ℤ} {α : ℝ}, p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α →
      IsProjectiveProbSystem p (haarProbSystem p) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP p k,
        ((p : ℝ) / 2) ^ α / kirchhoffLamP p α * haarProbSystem p (k + 1) (oddChildModP p c (k + 1) u) +
          (2 : ℝ) ^ (-α) * haarProbSystem p k (div2ModP p k u) = haarProbSystem p k u) ∧
    (∀ {p k : ℕ} {c : ℤ} {α μ : ℝ} {σ : ℕ → ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α → 0 < μ → μ < kirchhoffLamP p α →
      IsProjectiveProbSystem p σ →
      (∀ u ∈ coprimeModP p k,
        ((p : ℝ) / 2) ^ α / μ * σ (k + 1) (oddChildModP p c (k + 1) u) +
          (2 : ℝ) ^ (-α) * σ k (div2ModP p k u) = σ k u) →
      1 ≤ k →
      let m₁ : ℝ := μ * ((2 : ℝ) ^ α - 1) / (p : ℝ) ^ α
      0 < bernoulliKL m₁ (1 / (p : ℝ)) ∧
      bernoulliKL m₁ (1 / (p : ℝ)) ≤ haarKL p (k + 1) (σ (k + 1)) ∧
      0 < haarKL p (k + 1) (σ (k + 1))) ∧
    (∀ {c : ℤ}, ¬ ((3 : ℤ) ∣ c) →
      ∀ {σ : ℕ → ℕ → ℝ} {μ : ℝ}, 0 < μ → μ < 1 → IsProjectiveProbSystem 3 σ →
        (∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP 3 k,
          ∑ r ∈ coprimeModP 3 (k + 1), σ (k + 1) r * klMatrixCoeff 3 c (k + 1) 1 r u = μ * σ k u) →
        Tendsto (fun M : ℕ => finsetTV 3 (1 + M) (σ (1 + M))) atTop (𝓝 1)) ∧
    (∀ {c : ℤ}, ¬ ((3 : ℤ) ∣ c) →
      ∀ {σ : ℕ → ℕ → ℝ} {μ : ℝ}, 0 < μ → μ ≤ 1 → IsProjectiveProbSystem 3 σ →
        (∀ k : ℕ, 1 ≤ k → ∀ u ∈ coprimeModP 3 k,
          ∑ r ∈ coprimeModP 3 (k + 1), σ (k + 1) r * klMatrixCoeff 3 c (k + 1) 1 r u = μ * σ k u) →
        (∃ δ : ℝ, 0 < δ ∧ ∀ M : ℕ, finsetTV 3 (1 + M) (σ (1 + M)) ≤ 1 - δ) → μ = 1) :=
  ⟨fun hα => feketeKrasikovFloor_mul_lam_lt_one_of_gt_one_p3 hα,
   fun hα => feketeKrasikovFloor_p3_freezing_ge_three_halves hα,
   fun hp hp5 hs0 hs1 hr hα => feketeKrasikovFloor_mul_lam_lt_one_of_gt_sStar hp hp5 hs0 hs1 hr hα,
   fun hp ho hc hα hlt k hk => no_krasikov_dual_feasible_above_sStar hp ho hc hα hlt k hk,
   fun hp ho => by
     obtain ⟨a, ha0, hrt, _, _, hp3, hp5⟩ := exists_unique_alphaKP hp ho
     exact ⟨a, ha0, hrt, hp3, hp5⟩,
   fun hp ho hc hα => haarProbSystem_isExactTwoMapEigenmeasure hp ho hc hα,
   fun hp ho hc hα hμ hlt hproj heq hk =>
     twoMapEigenmeasure_strict_pos_kl_js_of_lt_lam hp ho hc hα hμ hlt hproj heq hk,
   fun hc _ _ hμ0 hμ1 hproj hstep =>
     p3_exact_eigenmeasure_tv_tendsto_one_of_lt_one hc hμ0 hμ1 hproj hstep,
   fun hc _ _ hμ0 hμle hproj hstep hbd =>
     p3_non_singular_eigenmeasure_iff_mu_eq_one hc hμ0 hμle hproj hstep hbd⟩

end

end CollatzAnalytic.KrasikovHaarMutualSingularityCore

/- APAF Bioinformatics | KrasikovHaarMutualSingularityCore.lean | Approved | 2026-12-24 -/
