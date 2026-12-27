/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovRank1ProductMeasureRStepDVBoundBase
import CollatzAnalytic.KrasikovUniformTwistedNilpotencyAndUntiltedJensenCore

/-!
# Syracuse `SB #701` `r ≥ B - 2` Product-Measure DV Bounds & `SB #677` Zero-Entry Contrast (`SB #705` Core)

Unconditional, non-closing Side-A theorems (`collatz_conjecture_closed = false`; zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub
imports; zero private helper clones), extending `SB #705` Base and reusing `SB #698`
(`entryBand_rowSum_mean_eq_one`, `modP2RowSum_pos`) and `SB #701`
(`twistedUnifMat_pow_rank1_collapse`, `pUnifRow_pow_eq_haar`, `sb677Det1LUnifMat`,
`sb677Det1Weight`, `entryKernelPolicy`):

1. **Part B.1 (All `r ≥ B - 2` Rank-`1` Collapse & Product-Measure DV Bounds for Every Syracuse Policy `σ`):**
   - `twistedUnifMat_pow_rank1_ge`: for all `r ≥ B - 2`,
     `(M_w ^ r)(u, u') = μ_w^r * v_w(u) / |E_{B-1}|`.
   - `entryKernelUnifMat_pow_rank1_ge` & `entryUnif_doobKernel_pow_eq_prod`:
     since `μ_S = haarMeanW p (modP2RowSum p w_e) = 1`, for all `r ≥ B - 2`,
     `(L_{unif, B} ^ r)(u, u') = v_{unif}(u) / |E|` and
     `(P_{unif, Doob} ^ r)(u, u') = π_{unif}(u')` (exact product-measure collapse!).
   - `entryBand_policy_rstep_dv_bounds`: for EVERY policy `σ`, every `r ≥ B - 2`, and every
     positive right eigenpair `(ρ, v)` of `L_{σ, B}`:
     - Coboundary-cancelled reference-Doob equals exact uniform-PF product-measure form
       (both with denominator `v_{unif}(u')` and with `v_{unif}(u)` via zero coboundary!),
     - Exact non-circular `r`-step uniform-PF product-measure lower bound `≤ log ρ`,
     - Exact pure-Haar `r`-step lower bound `≤ log ρ`,
     - Exact `r → ∞` Perron-Frobenius KL asymptote matching `DE-0385` eigenmeasure singularity.
   - `entryBand_policy_bm2_dv_bounds`: direct `r = B - 2` specialisation.
2. **Part B.2 (Certified `SB #677` Zero-Entry Contrast at `p = 3, B = 4`):**
   - Deterministic `SB #677` `det1` policy matrix `sb677Det1PolicyMat c σ` over `Fin 9`:
     for EVERY deterministic policy `σ : Fin 9 → Fin 3` and every `c : ℝ`, every row `u` of
     `(sb677Det1PolicyMat c σ) ^ 2` has AT LEAST `8` strictly zero off-tree entries
     (`≥ 72` zeros out of `81` entries = `8 / 9`), and explicit witness `(c = 1/100, σ = 0)`
     gives `(L_0 ^ 2) 0 1 = 0`, breaking strict positivity of the product-measure log integral!
   - Also reuses `SB #701`'s `sb677Det1LUnifMat` at `c = 0` to certify zero entries even in
     the uniform-lift operator (`(sb677Det1LUnifMat 0 ^ 2) 0 0 = 0`).
3. **Principal Declaration:** `krasikov_rank1_product_measure_rstep_dv_bound_core`.
-/

namespace CollatzAnalytic.KrasikovRank1ProductMeasureRStepDVBoundCore

noncomputable section

open scoped BigOperators
open Filter Real Topology
open CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumBase
open CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumCore
open CollatzAnalytic.KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleDlog
open CollatzAnalytic.KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleCore
open CollatzAnalytic.KrasikovUniformTwistedNilpotencyAndUntiltedJensenBase
open CollatzAnalytic.KrasikovUniformTwistedNilpotencyAndUntiltedJensenCore
open CollatzAnalytic.KrasikovRank1ProductMeasureRStepDVBoundBase

/-! ## 1. All `r ≥ B - 2` Rank-`1` Collapse of `M_w` and `L_{unif, B}` -/

/-- Exact matrix form of the uniform-lift Syracuse operator `L_{unif, B}`. -/
def entryKernelUnifMat (p B : ℕ) (w_e : ℝ) :
    Matrix (Fin (p ^ (B - 2))) (Fin (p ^ (B - 2))) ℝ :=
  Matrix.of (entryKernelUnif p B w_e)

/-- Exact matrix form of a policy Syracuse operator `L_{σ, B}`. -/
def entryKernelPolicyMat (p B : ℕ) (w_e : ℝ) (σ : Fin (p ^ (B - 2)) → Fin p) :
    Matrix (Fin (p ^ (B - 2))) (Fin (p ^ (B - 2))) ℝ :=
  Matrix.of (entryKernelPolicy p B w_e σ)

/-- Canonical right Perron vector `v_{unif}` of `L_{unif, B}`. -/
def entryUnifRightVec (p B : ℕ) (hp : 0 < p) (w_e : ℝ) : Fin (p ^ (B - 2)) → ℝ :=
  twistedRightVec p B hp w_e (modP2RowSum p w_e)

/-- Canonical stationary probability `π_{unif}(u) = v_{unif}(u) / |E_{B-1}|` of `P_{unif, Doob}`. -/
def entryUnifProb (p B : ℕ) (hp : 0 < p) (w_e : ℝ) (u : Fin (p ^ (B - 2))) : ℝ :=
  entryUnifRightVec p B hp w_e u / ((p ^ (B - 2) : ℕ) : ℝ)

/-- **All `r ≥ B - 2` Rank-`1` Collapse for Every Twisted Operator `M_w`:**
extends `SB #701`'s `twistedUnifMat_pow_rank1_collapse` from `r = B - 2` to ALL `r ≥ B - 2`. -/
theorem twistedUnifMat_pow_rank1_ge {p B r : ℕ} {w_e : ℝ} (w : Fin p → ℝ)
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hB : 3 ≤ B) (hr : B - 2 ≤ r) (hw0 : 0 < w_e) (hw1 : w_e < 1) (hw : ∀ s, 0 < w s) :
    let M := twistedUnifMat p B hp.pos w_e w
    let μ := haarMeanW p w
    let vw := twistedRightVec p B hp.pos w_e w
    let N : ℝ := ((p ^ (B - 2) : ℕ) : ℝ)
    ∀ u u' : Fin (p ^ (B - 2)), (M ^ r) u u' = μ ^ r * vw u * N⁻¹ := by
  intro M μ vw N
  have hcol := twistedUnifMat_pow_rank1_collapse w hp hp_odd hprim hnw hB hw0 hw1 hw
  have hleft : ∀ u' : Fin (p ^ (B - 2)), ∑ v : Fin (p ^ (B - 2)), M v u' = μ := fun u' =>
    twistedUnifOp_left_eigenvector w hp hp_odd hprim hnw hB hw0 hw1 u'
  have hstep : ∀ k : ℕ, ∀ u u' : Fin (p ^ (B - 2)),
      (M ^ (B - 2 + k)) u u' = μ ^ (B - 2 + k) * vw u * N⁻¹ := by
    intro k; induction k with
    | zero => intro u u'; have h := hcol.2.2.1 u u'; dsimp only [M, μ, vw, N]; simpa [Nat.add_zero, Nat.cast_pow] using h
    | succ k ih =>
      intro u u'
      rw [show B - 2 + (k + 1) = (B - 2 + k) + 1 by omega, pow_succ, Matrix.mul_apply]
      calc ∑ v : Fin (p ^ (B - 2)), (M ^ (B - 2 + k)) u v * M v u'
          = ∑ v : Fin (p ^ (B - 2)), (μ ^ (B - 2 + k) * vw u * N⁻¹) * M v u' :=
              Finset.sum_congr rfl fun v _ => by rw [ih u v]
        _ = (μ ^ (B - 2 + k) * vw u * N⁻¹) * ∑ v : Fin (p ^ (B - 2)), M v u' :=
              (Finset.mul_sum ..).symm
        _ = (μ ^ (B - 2 + k) * vw u * N⁻¹) * μ := by rw [hleft u']
        _ = μ ^ (B - 2 + k + 1) * vw u * N⁻¹ := by rw [pow_succ]; ring
  intro u u'
  simpa [Nat.add_sub_cancel' hr] using hstep (r - (B - 2)) u u'

/-- `entryKernelUnifMat` equals `twistedUnifMat` at `w = modP2RowSum p w_e`. -/
lemma entryKernelUnifMat_eq_twisted {p B : ℕ} {w_e : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hw0 : 0 < w_e) (hw1 : w_e < 1) :
    entryKernelUnifMat p B w_e = twistedUnifMat p B hp.pos w_e (modP2RowSum p w_e) := by
  ext u u'
  exact (twistedUnifOp_instantiations (β := 1) hp hp_odd hprim hnw hw0 hw1 u u').2.1.symm

/-- Exact Haar mean `μ_S = 1` of the `mod p^2` entry-band row sums (via `SB #698`). -/
lemma haarMeanW_modP2RowSum_eq_one {p : ℕ} {w_e : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hw0 : 0 < w_e) (hw1 : w_e < 1) :
    haarMeanW p (modP2RowSum p w_e) = 1 :=
  entryBand_rowSum_mean_eq_one hp hp_odd hprim hnw hw0 hw1

/-- Exact `r ≥ B - 2` rank-`1` collapse of `L_{unif, B}` and product-measure collapse of
`P_{unif, Doob}^r(u, u') = π_{unif}(u')`. -/
theorem entryUnif_rank1_and_doob_product_collapse {p B r : ℕ} {w_e : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hB : 3 ≤ B) (hr : B - 2 ≤ r) (hw0 : 0 < w_e) (hw1 : w_e < 1) :
    let L_u := entryKernelUnifMat p B w_e
    let v_u := entryUnifRightVec p B hp.pos w_e
    let pi_u := entryUnifProb p B hp.pos w_e
    let N : ℝ := ((p ^ (B - 2) : ℕ) : ℝ)
    (∀ u, 0 < v_u u) ∧
    (∑ u : Fin (p ^ (B - 2)), v_u u = N) ∧
    (L_u.mulVec v_u = v_u) ∧
    (∀ u u', (L_u ^ r) u u' = v_u u * N⁻¹) ∧
    (∀ u u', (doobKernelMat L_u 1 v_u ^ r) u u' = pi_u u') := by
  intro L_u v_u pi_u N
  have hw_pos : ∀ s : Fin p, 0 < modP2RowSum p w_e s := fun s =>
    modP2RowSum_pos s hp hp_odd hprim hnw hw0 hw1
  have hμ := haarMeanW_modP2RowSum_eq_one hp hp_odd hprim hnw hw0 hw1
  have hLu_eq := entryKernelUnifMat_eq_twisted (B := B) hp hp_odd hprim hnw hw0 hw1
  have hcol := twistedUnifMat_pow_rank1_collapse (modP2RowSum p w_e)
    hp hp_odd hprim hnw hB hw0 hw1 hw_pos
  have hN_pos : 0 < N := Nat.cast_pos.mpr (pow_pos hp.pos (B - 2))
  have hv_pos : ∀ u, 0 < v_u u := hcol.1
  have hv_sum : ∑ u : Fin (p ^ (B - 2)), v_u u = N := by
    have h := hcol.2.1
    change N⁻¹ * ∑ u : Fin (p ^ (B - 2)), v_u u = 1 at h
    have := congrArg (N * ·) h
    rw [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul, mul_one] at this
    exact this
  have hv_eig : L_u.mulVec v_u = v_u := by
    dsimp only [L_u]; rw [hLu_eq]
    have h := hcol.2.2.2.2.1
    change (twistedUnifMat p B hp.pos w_e (modP2RowSum p w_e)).mulVec v_u =
      haarMeanW p (modP2RowSum p w_e) • v_u at h
    rw [hμ, one_smul] at h; exact h
  have hpow : ∀ u u', (L_u ^ r) u u' = v_u u * N⁻¹ := fun u u' => by
    dsimp only [L_u]; rw [hLu_eq]
    have h := twistedUnifMat_pow_rank1_ge (modP2RowSum p w_e)
      hp hp_odd hprim hnw hB hr hw0 hw1 hw_pos u u'
    rw [hμ, one_pow, one_mul] at h; exact h
  have hdoob : ∀ u u', (doobKernelMat L_u 1 v_u ^ r) u u' = pi_u u' := fun u u' => by
    rw [doobKernelMat_pow one_pos hv_pos r u u']
    unfold doobKernel
    dsimp only
    rw [hpow u u', one_pow, one_mul]
    dsimp only [pi_u]
    change v_u u * N⁻¹ * v_u u' / v_u u = v_u u' / N
    field_simp [(hv_pos u).ne', hN_pos.ne']
  exact ⟨hv_pos, hv_sum, hv_eig, hpow, hdoob⟩

/-! ## 2. Part B.1: Non-Circular Syracuse `r ≥ B - 2` Product-Measure & Haar DV Lower Bounds -/

/-- Every entry of `L_{σ, B}` is strictly positive for non-Wieferich primitive-root odd primes. -/
lemma entryKernelPolicyMat_pos {p B : ℕ} {w_e : ℝ}
    (hp : p.Prime) (hw0 : 0 < w_e) (hw1 : w_e < 1)
    (σ : Fin (p ^ (B - 2)) → Fin p) (u u' : Fin (p ^ (B - 2))) :
    0 < entryKernelPolicyMat p B w_e σ u u' :=
  entryKernelInf_pos hp hw0 hw1 _ _

/-- **Part B.1 (`r ≥ B - 2` Syracuse Product-Measure, Reference-Doob & Haar DV Bounds):**
Instantiates Part A to EVERY Syracuse policy `σ : Fin (p ^ (B - 2)) → Fin p` for ALL `r ≥ B - 2`:
1. Reference-Doob objective equals the exact uniform-PF product-measure objective with either
   denominator `v_{unif}(u')` or `v_{unif}(u)` (coboundary vanishes identically under `π_{unif} ⊗ π_{unif}`),
2. Both are `≤ Real.log ρ` for every positive right eigenpair `(ρ, v)` of `L_{σ, B}`,
3. Pure-Haar `r`-step lower bound `(1 / r) (1 / |E|^2) ∑_{u, u'} log(|E| L_{σ, B}^r(u, u')) ≤ log ρ`,
4. Exact `r → ∞` Perron-Frobenius KL asymptote matching `DE-0385` eigenmeasure singularity. -/
theorem entryBand_policy_rstep_dv_bounds {p B r : ℕ} {w_e ρ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hB : 3 ≤ B) (hr : B - 2 ≤ r) (hw0 : 0 < w_e) (hw1 : w_e < 1)
    (σ : Fin (p ^ (B - 2)) → Fin p) (v : Fin (p ^ (B - 2)) → ℝ)
    (hρ : 0 < ρ) (hv : ∀ u, 0 < v u)
    (hRv : ∀ u, ∑ u' : Fin (p ^ (B - 2)), entryKernelPolicy p B w_e σ u u' * v u' = ρ * v u) :
    let L_σ := entryKernelPolicyMat p B w_e σ
    let L_u := entryKernelUnifMat p B w_e
    let v_u := entryUnifRightVec p B hp.pos w_e
    let pi_u := entryUnifProb p B hp.pos w_e
    let N : ℝ := ((p ^ (B - 2) : ℕ) : ℝ)
    let Q := fun u u' => (doobKernelMat L_u 1 v_u ^ r) u u'
    (∀ u u', Q u u' = pi_u u') ∧
    (dvRefDoobObj L_σ L_u pi_u Q r = dvProductObj L_σ pi_u r) ∧
    (dvProductObj L_σ pi_u r =
      (r : ℝ)⁻¹ * ∑ u : Fin (p ^ (B - 2)), ∑ u' : Fin (p ^ (B - 2)),
        pi_u u * pi_u u' * Real.log (N * (L_σ ^ r) u u' / v_u u)) ∧
    ((r : ℝ)⁻¹ * ∑ u : Fin (p ^ (B - 2)), ∑ u' : Fin (p ^ (B - 2)),
        pi_u u * pi_u u' * Real.log (N * (L_σ ^ r) u u' / v_u u) ≤ Real.log ρ) ∧
    (dvHaarObj L_σ r ≤ Real.log ρ) ∧
    (∀ (nu : Fin (p ^ (B - 2)) → ℝ), (∀ u, 0 < nu u) →
      (∀ u u', Tendsto (fun m : ℕ => (L_σ ^ m) u u' / ρ ^ m) atTop (nhds (v u * nu u'))) →
      Tendsto (fun m : ℕ => (m : ℝ) *
          (Real.log ρ - dvRefDoobObj L_σ L_u pi_u (fun a b => (doobKernelMat L_u 1 v_u ^ m) a b) m))
        atTop (nhds (vecKL pi_u nu - ∑ u : Fin (p ^ (B - 2)), pi_u u * Real.log (v u)))) := by
  intro L_σ L_u v_u pi_u N Q
  have hn : 0 < p ^ (B - 2) := pow_pos hp.pos _
  have hN_pos : 0 < N := Nat.cast_pos.mpr hn
  have hr1 : 1 ≤ r := by omega
  have hcol_u := entryUnif_rank1_and_doob_product_collapse hp hp_odd hprim hnw hB hr hw0 hw1
  have hLσ_pos : ∀ u u', 0 < L_σ u u' := entryKernelPolicyMat_pos hp hw0 hw1 σ
  have hLu_pos : ∀ u u', 0 < L_u u u' := by
    intro u u'
    change 0 < entryKernelUnif p B w_e u u'
    rw [← (twistedUnifOp_instantiations (β := 1) hp hp_odd hprim hnw hw0 hw1 u u').2.1]
    exact twistedUnifOp_pos hp hp_odd hprim hnw hw0 hw1
      (fun s => modP2RowSum_pos s hp hp_odd hprim hnw hw0 hw1) u u'
  have hpi_pos : ∀ u, 0 < pi_u u := fun u => div_pos (hcol_u.1 u) hN_pos
  have hpi_sum : ∑ u : Fin (p ^ (B - 2)), pi_u u = 1 := by
    change ∑ u : Fin (p ^ (B - 2)), v_u u / N = 1
    rw [← Finset.sum_div, hcol_u.2.1, div_self hN_pos.ne']
  have hleft_u : ∀ u', ∑ u : Fin (p ^ (B - 2)), L_u u u' = 1 := fun u' => by
    have h := twistedUnifOp_left_eigenvector (modP2RowSum p w_e) hp hp_odd hprim hnw hB hw0 hw1 u'
    rw [haarMeanW_modP2RowSum_eq_one hp hp_odd hprim hnw hw0 hw1] at h
    calc ∑ u : Fin (p ^ (B - 2)), L_u u u'
        = ∑ u : Fin (p ^ (B - 2)), twistedUnifOp p B hp.pos w_e (modP2RowSum p w_e) u u' :=
            Finset.sum_congr rfl fun u _ =>
              (twistedUnifOp_instantiations (β := 1) hp hp_odd hprim hnw hw0 hw1 u u').2.1.symm
      _ = 1 := h
  have hpi_stat : ∀ u', ∑ u : Fin (p ^ (B - 2)), pi_u u * doobKernelMat L_u 1 v_u u u' = pi_u u' :=
    fun u' => by
      have hpi_eq : pi_u = biorthProb v_u (fun _ => N⁻¹) := funext fun u => by
        dsimp only [pi_u, entryUnifProb, biorthProb]; rw [div_eq_inv_mul]
      rw [hpi_eq]
      exact biorthProb_stationary one_pos hcol_u.1
        (fun k => by
          change ∑ i : Fin (p ^ (B - 2)), N⁻¹ * L_u i k = 1 * N⁻¹
          rw [← Finset.mul_sum, hleft_u k, mul_one, one_mul]) u'
  have hRv_u : ∀ u, ∑ u' : Fin (p ^ (B - 2)), L_u u u' * v_u u' = v_u u := fun u =>
    congrFun hcol_u.2.2.1 u
  have href := dv_rstep_ref_doob_lower_bound hn hr1 hLσ_pos hLu_pos hρ hv hcol_u.1
    hRv hRv_u (fun u => (hpi_pos u).le) hpi_sum hpi_stat
  have hprod_eq_ref : dvRefDoobObj L_σ L_u pi_u Q r = dvProductObj L_σ pi_u r := by
    have href1 : dvRefDoobObj L_σ L_u pi_u Q r = dvRStepObj L_σ pi_u Q r := href.1
    have hQ_fun : (fun i j => (doobKernelMat L_u 1 v_u ^ r) i j) = fun _ u' => pi_u u' :=
      funext fun u => funext (hcol_u.2.2.2.2 u)
    rw [href1, show Q = fun _ u' => pi_u u' from hQ_fun]
    exact dvRStepObj_rank1_eq_dvProductObj hn hr1 hLσ_pos hpi_pos
  have hswap_eq : dvProductObj L_σ pi_u r =
      (r : ℝ)⁻¹ * ∑ u : Fin (p ^ (B - 2)), ∑ u' : Fin (p ^ (B - 2)),
        pi_u u * pi_u u' * Real.log (N * (L_σ ^ r) u u' / v_u u) := by
    have hcob := stationary_coboundary_zero (pi := pi_u) (P := fun _ u' => pi_u u')
      (fun _ => hpi_sum) (fun u' => by rw [← Finset.sum_mul, hpi_sum, one_mul])
      (fun u => Real.log (v_u u))
    unfold dvProductObj
    congr 1
    have hpt : ∀ u u' : Fin (p ^ (B - 2)),
        Real.log (N * (L_σ ^ r) u u' / v_u u) =
          Real.log ((L_σ ^ r) u u' / pi_u u') + (Real.log (v_u u') - Real.log (v_u u)) :=
      fun u u' => by
        have hAr := matPow_pos hn hLσ_pos hr1 u u'
        have hrat : N * (L_σ ^ r) u u' / v_u u =
            ((L_σ ^ r) u u' / pi_u u') * (v_u u' / v_u u) := by
          change N * (L_σ ^ r) u u' / v_u u = ((L_σ ^ r) u u' / (v_u u' / N)) * (v_u u' / v_u u)
          have hvu : v_u u ≠ 0 := (hcol_u.1 u).ne'
          have hvu' : v_u u' ≠ 0 := (hcol_u.1 u').ne'
          have h1 : (L_σ ^ r) u u' / (v_u u' / N) * (v_u u' / v_u u) =
              N * (L_σ ^ r) u u' / v_u u := by
            field_simp [hvu, hvu', hN_pos.ne']
          exact h1.symm
        rw [hrat, Real.log_mul (div_pos hAr (hpi_pos u')).ne'
              (div_pos (hcol_u.1 u') (hcol_u.1 u)).ne',
            Real.log_div (hcol_u.1 u').ne' (hcol_u.1 u).ne']
    have hsum_eq : ∑ u : Fin (p ^ (B - 2)), ∑ u' : Fin (p ^ (B - 2)),
          pi_u u * pi_u u' * Real.log (N * (L_σ ^ r) u u' / v_u u) =
        (∑ u : Fin (p ^ (B - 2)), ∑ u' : Fin (p ^ (B - 2)),
          pi_u u * pi_u u' * Real.log ((L_σ ^ r) u u' / pi_u u')) +
        ∑ u : Fin (p ^ (B - 2)), ∑ u' : Fin (p ^ (B - 2)),
          edgeMeas pi_u (fun _ u' => pi_u u') u u' * (Real.log (v_u u') - Real.log (v_u u)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u' _ => ?_
      rw [hpt u u']; unfold edgeMeas; ring
    rw [hsum_eq, hcob, add_zero]
  have hprod_le : dvProductObj L_σ pi_u r ≤ Real.log ρ :=
    dv_rstep_product_measure_lower_bound hn hr1 hLσ_pos hρ hv hRv hpi_pos hpi_sum
  have hhaar_le : dvHaarObj L_σ r ≤ Real.log ρ :=
    dv_rstep_haar_lower_bound hn hr1 hLσ_pos hρ hv hRv
  have hasymp : ∀ (nu : Fin (p ^ (B - 2)) → ℝ), (∀ u, 0 < nu u) →
      (∀ u u', Tendsto (fun m : ℕ => (L_σ ^ m) u u' / ρ ^ m) atTop (nhds (v u * nu u'))) →
      Tendsto (fun m : ℕ => (m : ℝ) *
          (Real.log ρ - dvRefDoobObj L_σ L_u pi_u (fun a b => (doobKernelMat L_u 1 v_u ^ m) a b) m))
        atTop (nhds (vecKL pi_u nu - ∑ u : Fin (p ^ (B - 2)), pi_u u * Real.log (v u))) := by
    intro nu hnu hlim
    have hr1_ev : ∀ᶠ m : ℕ in atTop, ∀ u u' : Fin (p ^ (B - 2)), (L_u ^ m) u u' = v_u u * N⁻¹ := by
      filter_upwards [eventually_ge_atTop (B - 2)] with m hm
      exact (entryUnif_rank1_and_doob_product_collapse hp hp_odd hprim hnw hB hm hw0 hw1).2.2.2.1
    exact dv_rstep_ref_doob_asymptote hn hLσ_pos hρ hv hnu hcol_u.1 hcol_u.2.1 hr1_ev hlim
  exact ⟨hcol_u.2.2.2.2, hprod_eq_ref, hswap_eq, hswap_eq ▸ hprod_le, hhaar_le, hasymp⟩

/-! ## 3. Part B.2: Certified `SB #677` Zero-Entry Contrast (`p = 3, B = 4`) -/

/-- Deterministic `SB #677` `det1` policy matrix at `p = 3, B = 4` (`N = 9`):
from state `u`, policy `σ` transitions solely to `u' = u / 3 + 3 * σ(u)`. -/
def sb677Det1PolicyMat (c : ℝ) (σ : Fin 9 → Fin 3) : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun u u' =>
    if u'.val = u.val / 3 + 3 * (σ u).val then
      sb677Det1Weight c (σ u) ⟨u.val / 3, by omega⟩
    else 0

/-- Exact single-transition collapse of `(sb677Det1PolicyMat c σ)^2`:
each row `u` lands on a single destination `u* = step(step(u))`, leaving all other `8` entries `0`. -/
lemma sb677Det1PolicyMat_sq_entry (c : ℝ) (σ : Fin 9 → Fin 3) (u u' : Fin 9) :
    let u1 : Fin 9 := ⟨u.val / 3 + 3 * (σ u).val, by omega⟩
    let u2 : Fin 9 := ⟨u1.val / 3 + 3 * (σ u1).val, by omega⟩
    (sb677Det1PolicyMat c σ ^ 2) u u' =
      if u' = u2 then
        sb677Det1Weight c (σ u) ⟨u.val / 3, by omega⟩ *
          sb677Det1Weight c (σ u1) ⟨u1.val / 3, by omega⟩
      else 0 := by
  intro u1 u2
  rw [sq, Matrix.mul_apply, Finset.sum_eq_single u1]
  · simp only [sb677Det1PolicyMat, Matrix.of_apply]
    have hu1_eq : u1.val = u.val / 3 + 3 * (σ u).val := rfl
    rw [ite_eq_left hu1_eq]
    have hiff : (u'.val = u1.val / 3 + 3 * (σ u1).val) ↔ (u' = u2) :=
      ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
    by_cases h : u' = u2
    · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mp h), mul_zero]
  · intro m _ hne
    have hm : ¬ (m.val = u.val / 3 + 3 * (σ u).val) := fun h => hne (Fin.ext h)
    simp [sb677Det1PolicyMat, hm]
  · intro h; exact (h (Finset.mem_univ u1)).elim

/-- **Certified `SB #677` Zero-Entry Contrast (`p = 3, B = 4`, `r = B - 2 = 2`):**
1. For EVERY deterministic policy `σ : Fin 9 → Fin 3` and every weight `c : ℝ`, every row `u`
   of `(sb677Det1PolicyMat c σ)^2` has at least `8` strictly zero off-tree entries (hence at
   least `72 / 81` zero entries globally!),
2. Explicit witness `(c = 1/100, σ = 0)` gives `(L_0^2)(0, 1) = 0`, breaking strict positivity
   of the product-measure log integral,
3. Even in the uniform-lift operator `sb677Det1LUnifMat` (reused from `SB #701`), `c = 0` yields
   `(sb677Det1LUnifMat 0 ^ 2) 0 0 = 0` (and `c = 1/100` already fails rank `1` by `SB #701`). -/
theorem sb677_det1_zero_entry_contrast :
    (∀ (c : ℝ) (σ : Fin 9 → Fin 3) (u : Fin 9),
      8 ≤ (Finset.univ.filter fun u' : Fin 9 => (sb677Det1PolicyMat c σ ^ 2) u u' = 0).card) ∧
    (∀ (c : ℝ) (σ : Fin 9 → Fin 3),
      72 ≤ (Finset.univ.filter fun p : Fin 9 × Fin 9 =>
        (sb677Det1PolicyMat c σ ^ 2) p.1 p.2 = 0).card) ∧
    ((sb677Det1PolicyMat (1 / 100) (fun _ => 0) ^ 2) 0 1 = 0) ∧
    (¬ ∀ u u' : Fin 9, 0 < (sb677Det1PolicyMat (1 / 100) (fun _ => 0) ^ 2) u u') ∧
    ((sb677Det1LUnifMat 0 ^ 2) 0 0 = 0) := by
  have hrow_card : ∀ (c : ℝ) (σ : Fin 9 → Fin 3) (u : Fin 9),
      8 ≤ (Finset.univ.filter fun u' : Fin 9 => (sb677Det1PolicyMat c σ ^ 2) u u' = 0).card := by
    intro c σ u
    let u1 : Fin 9 := ⟨u.val / 3 + 3 * (σ u).val, by omega⟩
    let u2 : Fin 9 := ⟨u1.val / 3 + 3 * (σ u1).val, by omega⟩
    have hsub : Finset.univ.erase u2 ⊆
        Finset.univ.filter fun u' : Fin 9 => (sb677Det1PolicyMat c σ ^ 2) u u' = 0 := by
      intro u' hu'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [sb677Det1PolicyMat_sq_entry]
      exact ite_eq_right (Finset.ne_of_mem_erase hu')
    have hc : (Finset.univ.erase u2).card = 8 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u2), Finset.card_univ, Fintype.card_fin]
    exact hc ▸ Finset.card_le_card hsub
  have htot_card : ∀ (c : ℝ) (σ : Fin 9 → Fin 3),
      72 ≤ (Finset.univ.filter fun p : Fin 9 × Fin 9 =>
        (sb677Det1PolicyMat c σ ^ 2) p.1 p.2 = 0).card := by
    intro c σ
    have hsum : (Finset.univ.filter fun p : Fin 9 × Fin 9 =>
          (sb677Det1PolicyMat c σ ^ 2) p.1 p.2 = 0).card =
        ∑ u : Fin 9, (Finset.univ.filter fun u' : Fin 9 =>
          (sb677Det1PolicyMat c σ ^ 2) u u' = 0).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun u _ => (Finset.card_filter _ _).symm
    rw [hsum]
    calc 72 = ∑ _u : Fin 9, 8 := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∑ u : Fin 9, (Finset.univ.filter fun u' : Fin 9 =>
            (sb677Det1PolicyMat c σ ^ 2) u u' = 0).card :=
          Finset.sum_le_sum fun u _ => hrow_card c σ u
  have hw01 : (sb677Det1PolicyMat (1 / 100) (fun _ => 0) ^ 2) 0 1 = 0 := by
    rw [sb677Det1PolicyMat_sq_entry]
    norm_num
  have hnot_pos : ¬ ∀ u u' : Fin 9, 0 < (sb677Det1PolicyMat (1 / 100) (fun _ => 0) ^ 2) u u' := by
    intro hall
    have := hall 0 1
    rw [hw01] at this
    linarith
  have hunif_zero : (sb677Det1LUnifMat 0 ^ 2) 0 0 = 0 := by
    have h := sb677Det1_shift_sq
      (fun a b => (1 / 3 : ℝ) * sb677Det1Weight 0 ⟨b.val / 3, by omega⟩ ⟨a.val / 3, by omega⟩) 0 0
    rw [sq, Matrix.mul_apply]
    change ∑ v : Fin 9,
      (if v.val % 3 = (0 : Fin 9).val / 3 then
        (1 / 3 : ℝ) * sb677Det1Weight 0 ⟨v.val / 3, by omega⟩ ⟨(0 : Fin 9).val / 3, by omega⟩ else 0) *
      (if (0 : Fin 9).val % 3 = v.val / 3 then
        (1 / 3 : ℝ) * sb677Det1Weight 0 ⟨(0 : Fin 9).val / 3, by omega⟩ ⟨v.val / 3, by omega⟩ else 0) = 0
    rw [h]
    norm_num [sb677Det1Weight]
  exact ⟨hrow_card, htot_card, hw01, hnot_pos, hunif_zero⟩

/-! ## 4. Principal Bundled Theorem (`SB #705`) -/

/-- **Principal Declaration (`SB #705`, `collatz_conjecture_closed = false`).**
Unconditional Wave L27 Side-A theorem bundling:
1. Universal finite-state `r`-step DV lower bound (`dv_rstep_lower_bound`), exact rank-`1`
   product-measure simplification (`dv_rstep_product_measure_lower_bound`) and uniform Haar
   specialisation (`dv_rstep_haar_lower_bound`),
2. Exact coboundary-cancelled reference-Doob lower bound (`dv_rstep_ref_doob_lower_bound`) and
   exact `r → ∞` Perron-Frobenius KL asymptote (`dv_rstep_perron_asymptote`,
   `dv_rstep_ref_doob_asymptote`),
3. Syracuse `SB #701` `r ≥ B - 2` instantiation (`entryBand_policy_rstep_dv_bounds`) giving exact
   product-measure collapse, non-circular `(B - 2)`-step and `r`-step uniform-PF / Haar DV lower
   bounds for EVERY policy `σ`, and the `r → ∞` asymptote,
4. Certified `SB #677` `det1` (`p = 3, B = 4`) zero-entry contrast (`sb677_det1_zero_entry_contrast`). -/
theorem krasikov_rank1_product_measure_rstep_dv_bound_core :
    (∀ {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} {v pi : Fin n → ℝ},
      0 < n → 1 ≤ r → (∀ i j, 0 < A i j) → 0 < ρ → (∀ i, 0 < v i) →
      (∀ i, ∑ j, A i j * v j = ρ * v i) → (∀ i, 0 < pi i) → (∑ i, pi i = 1) →
      dvProductObj A pi r ≤ Real.log ρ ∧ dvHaarObj A r ≤ Real.log ρ) ∧
    (∀ {n r : ℕ} {A L_ref : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} {v v_ref : Fin n → ℝ},
      0 < n → 1 ≤ r → (∀ i j, 0 < A i j) → (∀ i j, 0 < L_ref i j) →
      0 < ρ → (∀ i, 0 < v i) → (∀ i, 0 < v_ref i) →
      (∀ i, ∑ j, A i j * v j = ρ * v i) → (∀ i, ∑ j, L_ref i j * v_ref j = v_ref i) →
      (∀ j, ∑ i, L_ref i j = 1) → (∑ i, v_ref i = (n : ℝ)) →
      dvRefDoobObj A L_ref (fun i => v_ref i / (n : ℝ))
        (fun i j => (doobKernelMat L_ref 1 v_ref ^ r) i j) r ≤ Real.log ρ) ∧
    (∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} {v nu pi : Fin n → ℝ},
      0 < n → (∀ i j, 0 < A i j) → 0 < ρ → (∀ i, 0 < v i) → (∀ i, 0 < nu i) →
      (∀ i, 0 < pi i) → (∑ i, pi i = 1) →
      (∀ i j, Tendsto (fun r : ℕ => (A ^ r) i j / ρ ^ r) atTop (nhds (v i * nu j))) →
      Tendsto (fun r : ℕ => (r : ℝ) * (Real.log ρ - dvProductObj A pi r))
        atTop (nhds (vecKL pi nu - ∑ i, pi i * Real.log (v i)))) ∧
    (∀ {p B : ℕ} {w_e ρ : ℝ} (hp : p.Prime), p % 2 = 1 →
      orderOf (2 : ZMod p) = p - 1 → 2 ^ (p - 1) % p ^ 2 ≠ 1 → 3 ≤ B → 0 < w_e → w_e < 1 →
      ∀ (σ : Fin (p ^ (B - 2)) → Fin p) (v : Fin (p ^ (B - 2)) → ℝ),
      0 < ρ → (∀ u, 0 < v u) →
      (∀ u, ∑ u', entryKernelPolicy p B w_e σ u u' * v u' = ρ * v u) →
      let L_σ := entryKernelPolicyMat p B w_e σ
      let L_u := entryKernelUnifMat p B w_e
      let v_u := entryUnifRightVec p B hp.pos w_e
      let pi_u := entryUnifProb p B hp.pos w_e
      let N : ℝ := ((p ^ (B - 2) : ℕ) : ℝ)
      (∀ u u', (doobKernelMat L_u 1 v_u ^ (B - 2)) u u' = pi_u u') ∧
      (((B - 2 : ℕ) : ℝ)⁻¹ * ∑ u, ∑ u',
          pi_u u * pi_u u' * Real.log (N * (L_σ ^ (B - 2)) u u' / v_u u) ≤ Real.log ρ) ∧
      (dvHaarObj L_σ (B - 2) ≤ Real.log ρ)) ∧
    ((∀ (c : ℝ) (σ : Fin 9 → Fin 3),
      72 ≤ (Finset.univ.filter fun p : Fin 9 × Fin 9 =>
        (sb677Det1PolicyMat c σ ^ 2) p.1 p.2 = 0).card) ∧
      ((sb677Det1PolicyMat (1 / 100) (fun _ => 0) ^ 2) 0 1 = 0) ∧
      ((sb677Det1LUnifMat 0 ^ 2) 0 0 = 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n r A ρ v pi hn hr hA hρ hv hRv hpi hpi_sum
    exact ⟨dv_rstep_product_measure_lower_bound hn hr hA hρ hv hRv hpi hpi_sum,
      dv_rstep_haar_lower_bound hn hr hA hρ hv hRv⟩
  · intro n r A L_ref ρ v v_ref hn hr hA hLref hρ hv hvref hRv hRv_ref hLleft hvref_sum
    exact dv_rstep_ref_doob_unit_left_lower_bound hn hr hA hLref hρ hv hvref hRv hRv_ref hLleft hvref_sum
  · intro n A ρ v nu pi hn hA hρ hv hnu hpi hpi_sum hlim
    exact dv_rstep_perron_asymptote hn hA hρ hv hnu hpi hpi_sum hlim
  · intro p B w_e ρ hp hp_odd hprim hnw hB hw0 hw1 σ v hρ hv hRv
    have h := entryBand_policy_rstep_dv_bounds hp hp_odd hprim hnw hB le_rfl hw0 hw1 σ v hρ hv hRv
    exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.1⟩
  · have h := sb677_det1_zero_entry_contrast
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩

end

end CollatzAnalytic.KrasikovRank1ProductMeasureRStepDVBoundCore

-- APAF Bioinformatics | KrasikovRank1ProductMeasureRStepDVBoundCore.lean | Approved | 2026-12-27
