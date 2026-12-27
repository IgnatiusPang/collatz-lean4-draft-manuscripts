/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Mul
import CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumBase

/-!
# Universal Finite-State `r`-Step Product-Measure & Reference-Doob DV Bounds (`SB #705` Base)

Unconditional, non-closing Side-A finite-state operator theorems (`collatz_conjecture_closed = false`;
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy
`#613`/`#614`/`#689` hub imports; zero private helper clones), reusing `SB #698`
(`doob_dv_variational_le`, `stationary_coboundary_zero`, `doobKernel`, `edgeMeas`, `ksEntropy`,
`edgeKL`):

1. Reusable finite-matrix power helpers (`matPow_pos`, `matPow_mulVec_eig`, `matPow_row_stochastic`,
   `matPow_stationary`, `doobKernelMat`, `doobKernelMat_pow`).
2. **Part A.1:** Universal `r`-step Donsker-Varadhan lower bound `dv_rstep_lower_bound`.
3. **Part A.2:** Exact product-measure simplification (`Q(i, j) = π(j)`)
   `dv_rstep_product_measure_lower_bound` and uniform Haar specialisation `dv_rstep_haar_lower_bound`.
4. **Part A.3:** Exact coboundary-cancelled reference-Doob lower bound
   `dv_rstep_ref_doob_lower_bound` and unit-left-eigenvector specialisation (`π_ref = v_ref / n`)
   `dv_rstep_ref_doob_unit_left_lower_bound`.
5. **Part A.4:** Exact `r → ∞` Perron-Frobenius KL asymptote
   `dv_rstep_perron_asymptote`:
   `r * (log ρ - L_prod^(r)) → KL(π ‖ ν) - ∑ i, π(i) log v(i)`,
   plus the reference-Doob version `dv_rstep_ref_doob_asymptote` when `L_ref^r` collapses to
   rank `1` eventually (explaining why fixed-`B` `r → ∞` re-enters `DE-0385` eigenmeasure
   singularity).

Scope note: Side-A unconditional algebraic/information-theoretic identities on finite positive
matrices; does not prove `Q1` or close Collatz (`collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.KrasikovRank1ProductMeasureRStepDVBoundBase

noncomputable section

open scoped BigOperators
open Filter Real Topology
open CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumBase

/-! ## 1. Core Definitions -/

/-- Matrix form of the Doob `h`-transform kernel `P_Doob(i, j) = L(i, j) v(j) / (ρ v(i))`. -/
def doobKernelMat {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) (v : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (doobKernel (fun i j => L i j) ρ v)

/-- Vector Kullback-Leibler divergence `KL(π ‖ ν) = ∑_j π(j) * log (π(j) / ν(j))`. -/
def vecKL {n : ℕ} (pi nu : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, pi j * Real.log (pi j / nu j)

/-- General `r`-step Donsker-Varadhan objective functional. -/
def dvRStepObj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (pi : Fin n → ℝ)
    (Q : Fin n → Fin n → ℝ) (r : ℕ) : ℝ :=
  (r : ℝ)⁻¹ * (ksEntropy pi Q + ∑ i : Fin n, ∑ j : Fin n, edgeMeas pi Q i j * Real.log ((A ^ r) i j))

/-- Product-measure (`Q(i, j) = π(j)`) `r`-step Donsker-Varadhan objective functional. -/
def dvProductObj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (pi : Fin n → ℝ) (r : ℕ) : ℝ :=
  (r : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, pi i * pi j * Real.log ((A ^ r) i j / pi j)

/-- Pure uniform Haar (`π(i) = 1 / n`) `r`-step Donsker-Varadhan objective functional. -/
def dvHaarObj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) : ℝ :=
  (r : ℝ)⁻¹ * ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, Real.log ((n : ℝ) * (A ^ r) i j)

/-- Coboundary-cancelled reference-Doob `r`-step Donsker-Varadhan objective functional. -/
def dvRefDoobObj {n : ℕ} (A L_ref : Matrix (Fin n) (Fin n) ℝ) (pi_ref : Fin n → ℝ)
    (Q : Fin n → Fin n → ℝ) (r : ℕ) : ℝ :=
  (r : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
    edgeMeas pi_ref Q i j * Real.log ((A ^ r) i j / (L_ref ^ r) i j)

/-! ## 2. Reusable Matrix-Power Helpers -/

/-- Every positive power `r ≥ 1` of a strictly positive finite matrix is strictly positive. -/
lemma matPow_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hn : 0 < n)
    (hA : ∀ i j : Fin n, 0 < A i j) {r : ℕ} (hr : 1 ≤ r) (i j : Fin n) :
    0 < (A ^ r) i j := by
  induction r generalizing i j with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simpa using hA i j
    · rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos (fun m _ => mul_pos (ih (by omega) i m) (hA m j))
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- Iterated right eigenvector identity: `(A^r v)(i) = ρ^r v(i)`. -/
lemma matPow_mulVec_eig {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} {v : Fin n → ℝ}
    (hRv : ∀ i : Fin n, ∑ j : Fin n, A i j * v j = ρ * v i) (r : ℕ) (i : Fin n) :
    ∑ j : Fin n, (A ^ r) i j * v j = ρ ^ r * v i := by
  induction r generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ']
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ m : Fin n, ∑ j : Fin n, A i m * (A ^ k) m j * v j
        = ∑ m : Fin n, A i m * ∑ j : Fin n, (A ^ k) m j * v j :=
            Finset.sum_congr rfl fun m _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ m : Fin n, A i m * (ρ ^ k * v m) :=
            Finset.sum_congr rfl fun m _ => by rw [ih m]
      _ = ρ ^ k * ∑ m : Fin n, A i m * v m := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
      _ = ρ ^ k * (ρ * v i) := by rw [hRv i]
      _ = ρ ^ (k + 1) * v i := by rw [pow_succ]; ring

/-- Every power of a row-stochastic matrix is row-stochastic. -/
lemma matPow_row_stochastic {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hrow : ∀ i : Fin n, ∑ j : Fin n, P i j = 1) (r : ℕ) (i : Fin n) :
    ∑ j : Fin n, (P ^ r) i j = 1 := by
  simpa using matPow_mulVec_eig (A := P) (ρ := 1) (v := fun _ => 1)
    (fun m => by simpa using hrow m) r i

/-- Any stationary distribution for `P` is stationary for every power `P^r`. -/
lemma matPow_stationary {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {pi : Fin n → ℝ}
    (hstat : ∀ j : Fin n, ∑ i : Fin n, pi i * P i j = pi j) (r : ℕ) (j : Fin n) :
    ∑ i : Fin n, pi i * (P ^ r) i j = pi j := by
  induction r generalizing j with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ]
    simp_rw [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ m : Fin n, ∑ i : Fin n, pi i * ((P ^ k) i m * P m j)
        = ∑ m : Fin n, (∑ i : Fin n, pi i * (P ^ k) i m) * P m j :=
            Finset.sum_congr rfl fun m _ => by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ m : Fin n, pi m * P m j := Finset.sum_congr rfl fun m _ => by rw [ih m]
      _ = pi j := hstat j

/-- Exact power functoriality of the Doob `h`-transform: `(P_Doob(L, ρ, v))^r = P_Doob(L^r, ρ^r, v)`. -/
lemma doobKernelMat_pow {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} {v : Fin n → ℝ}
    (hρ : 0 < ρ) (hv : ∀ i : Fin n, 0 < v i) (r : ℕ) (i j : Fin n) :
    (doobKernelMat L ρ v ^ r) i j =
      doobKernel (fun a b => (L ^ r) a b) (ρ ^ r) v i j := by
  induction r generalizing i j with
  | zero =>
    unfold doobKernel
    simp only [pow_zero, Matrix.one_apply, one_mul]
    split_ifs with h
    · subst h; rw [one_mul, div_self (hv i).ne']
    · simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, pow_succ]
    have hrew : ∀ m : Fin n,
        (doobKernelMat L ρ v ^ k) i m * doobKernelMat L ρ v m j =
          ((L ^ k) i m * L m j) * (v j / (ρ ^ (k + 1) * v i)) := fun m => by
      rw [ih i m]
      change ((L ^ k) i m * v m / (ρ ^ k * v i)) * (L m j * v j / (ρ * v m)) = _
      have hρk : ρ ^ k ≠ 0 := (pow_pos hρ k).ne'
      field_simp [hρk, hρ.ne', (hv i).ne', (hv m).ne']
      ring
    simp_rw [hrew, ← Finset.sum_mul]
    unfold doobKernel
    dsimp only
    rw [Matrix.mul_apply]
    ring

/-- Non-negativity of vector KL divergence `KL(π ‖ ν) ≥ 0`. -/
lemma vecKL_nonneg {n : ℕ} {pi nu : Fin n → ℝ}
    (hpi : ∀ i : Fin n, 0 < pi i) (hnu : ∀ i : Fin n, 0 < nu i)
    (hpi_sum : ∑ i : Fin n, pi i = 1) (hnu_sum : ∑ i : Fin n, nu i = 1) :
    0 ≤ vecKL pi nu := by
  have hneg : -vecKL pi nu ≤ 0 := by
    unfold vecKL
    rw [← Finset.sum_neg_distrib]
    calc ∑ j : Fin n, -(pi j * Real.log (pi j / nu j))
        = ∑ j : Fin n, pi j * Real.log (nu j / pi j) :=
            Finset.sum_congr rfl fun j _ => by rw [← mul_neg, ← Real.log_inv, inv_div]
      _ ≤ ∑ j : Fin n, pi j * (nu j / pi j - 1) :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left
                (Real.log_le_sub_one_of_pos (div_pos (hnu j) (hpi j))) (hpi j).le
      _ = ∑ j : Fin n, (nu j - pi j) :=
            Finset.sum_congr rfl fun j _ => by field_simp [(hpi j).ne']
      _ = (∑ j : Fin n, nu j) - ∑ j : Fin n, pi j := Finset.sum_sub_distrib _ _
      _ = 0 := by rw [hnu_sum, hpi_sum, sub_self]
  linarith

/-! ## 3. Part A: Universal `r`-Step Product-Measure, Reference-Doob & Asymptotic Theorems -/

/-- **Part A.1 (Universal `r`-Step DV Lower Bound):**
for every strictly positive matrix `A` with positive right eigenpair `(ρ, v)`, every `r ≥ 1`,
and every strictly positive row-stochastic kernel `Q` stationary for probability `π`. -/
theorem dv_rstep_lower_bound {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {ρ : ℝ} {v pi : Fin n → ℝ} {Q : Fin n → Fin n → ℝ}
    (hn : 0 < n) (hr : 1 ≤ r)
    (hA : ∀ i j : Fin n, 0 < A i j) (hρ : 0 < ρ) (hv : ∀ i : Fin n, 0 < v i)
    (hRv : ∀ i : Fin n, ∑ j : Fin n, A i j * v j = ρ * v i)
    (hpi : ∀ i : Fin n, 0 ≤ pi i) (hpi_sum : ∑ i : Fin n, pi i = 1)
    (hQ_pos : ∀ i j : Fin n, 0 < Q i j) (hQ_row : ∀ i : Fin n, ∑ j : Fin n, Q i j = 1)
    (hQ_stat : ∀ j : Fin n, ∑ i : Fin n, pi i * Q i j = pi j) :
    dvRStepObj A pi Q r ≤ Real.log ρ := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hdv := doob_dv_variational_le (L := fun i j => (A ^ r) i j) (P := Q)
    (ρ := ρ ^ r) (v := v) (pi := pi)
    (matPow_pos hn hA hr) (pow_pos hρ r) hv (matPow_mulVec_eig hRv r)
    hpi hpi_sum hQ_pos hQ_row hQ_stat
  rw [Real.log_pow] at hdv
  unfold dvRStepObj
  calc (r : ℝ)⁻¹ * (ksEntropy pi Q +
        ∑ i : Fin n, ∑ j : Fin n, edgeMeas pi Q i j * Real.log ((A ^ r) i j))
      ≤ (r : ℝ)⁻¹ * ((r : ℝ) * Real.log ρ) :=
        mul_le_mul_of_nonneg_left hdv (inv_nonneg.mpr hr_pos.le)
    _ = Real.log ρ := inv_mul_cancel_left₀ hr_pos.ne' _

/-- Exact equality between `dvRStepObj` at the rank-`1` kernel `Q(i, j) = π(j)` and `dvProductObj`. -/
lemma dvRStepObj_rank1_eq_dvProductObj {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {pi : Fin n → ℝ} (hn : 0 < n) (hr : 1 ≤ r)
    (hA : ∀ i j : Fin n, 0 < A i j) (hpi : ∀ i : Fin n, 0 < pi i) :
    dvRStepObj A pi (fun _ j => pi j) r = dvProductObj A pi r := by
  unfold dvRStepObj dvProductObj ksEntropy
  congr 1
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold edgeMeas
  rw [Real.log_div (matPow_pos hn hA hr i j).ne' (hpi j).ne']
  ring

/-- **Part A.2a (Rank-`1` Product-Measure `r`-Step DV Lower Bound):**
setting `Q(i, j) = π(j)` yields `(1 / r) ∑_{i, j} π(i) π(j) log((A^r)(i, j) / π(j)) ≤ log ρ`. -/
theorem dv_rstep_product_measure_lower_bound {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {ρ : ℝ} {v pi : Fin n → ℝ}
    (hn : 0 < n) (hr : 1 ≤ r)
    (hA : ∀ i j : Fin n, 0 < A i j) (hρ : 0 < ρ) (hv : ∀ i : Fin n, 0 < v i)
    (hRv : ∀ i : Fin n, ∑ j : Fin n, A i j * v j = ρ * v i)
    (hpi : ∀ i : Fin n, 0 < pi i) (hpi_sum : ∑ i : Fin n, pi i = 1) :
    dvProductObj A pi r ≤ Real.log ρ := by
  rw [← dvRStepObj_rank1_eq_dvProductObj hn hr hA hpi]
  exact dv_rstep_lower_bound hn hr hA hρ hv hRv (fun i => (hpi i).le) hpi_sum
    (fun _ j => hpi j) (fun _ => hpi_sum) (fun j => by rw [← Finset.sum_mul, hpi_sum, one_mul])

/-- Exact equality between `dvProductObj` at uniform Haar `π(i) = 1 / n` and `dvHaarObj`. -/
lemma dvProductObj_haar_eq_dvHaarObj {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    dvProductObj A (fun _ => (n : ℝ)⁻¹) r = dvHaarObj A r := by
  unfold dvProductObj dvHaarObj
  have hrew : ∀ i j : Fin n,
      (n : ℝ)⁻¹ * (n : ℝ)⁻¹ * Real.log ((A ^ r) i j / (n : ℝ)⁻¹) =
        ((n : ℝ) ^ 2)⁻¹ * Real.log ((n : ℝ) * (A ^ r) i j) := fun i j => by
    rw [div_inv_eq_mul, mul_comm ((A ^ r) i j) (n : ℝ), ← sq, ← inv_pow]
  simp_rw [hrew, ← Finset.mul_sum]
  ring

/-- **Part A.2b (Uniform Haar `r`-Step DV Lower Bound):**
`(1 / r) (1 / n^2) ∑_{i, j} log(n * (A^r)(i, j)) ≤ log ρ`. -/
theorem dv_rstep_haar_lower_bound {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {ρ : ℝ} {v : Fin n → ℝ}
    (hn : 0 < n) (hr : 1 ≤ r)
    (hA : ∀ i j : Fin n, 0 < A i j) (hρ : 0 < ρ) (hv : ∀ i : Fin n, 0 < v i)
    (hRv : ∀ i : Fin n, ∑ j : Fin n, A i j * v j = ρ * v i) :
    dvHaarObj A r ≤ Real.log ρ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [← dvProductObj_haar_eq_dvHaarObj A]
  exact dv_rstep_product_measure_lower_bound hn hr hA hρ hv hRv
    (fun _ => inv_pos.mpr hn_pos) (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hn_pos.ne')

/-- **Part A.3a (Coboundary-Cancelled Reference-Doob `r`-Step DV Lower Bound):**
for any strictly positive unit-eigenvalue matrix `L_ref` (`L_ref v_ref = v_ref`, `v_ref > 0`),
`Q = (P_ref_Doob)^r`, and any probability `π_ref` stationary for `P_ref_Doob`:
`dvRefDoobObj A L_ref π_ref Q r = dvRStepObj A π_ref Q r ≤ log ρ`. -/
theorem dv_rstep_ref_doob_lower_bound {n r : ℕ}
    {A L_ref : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} {v v_ref pi_ref : Fin n → ℝ}
    (hn : 0 < n) (hr : 1 ≤ r)
    (hA : ∀ i j : Fin n, 0 < A i j) (hLref : ∀ i j : Fin n, 0 < L_ref i j)
    (hρ : 0 < ρ) (hv : ∀ i : Fin n, 0 < v i) (hvref : ∀ i : Fin n, 0 < v_ref i)
    (hRv : ∀ i : Fin n, ∑ j : Fin n, A i j * v j = ρ * v i)
    (hRv_ref : ∀ i : Fin n, ∑ j : Fin n, L_ref i j * v_ref j = v_ref i)
    (hpi : ∀ i : Fin n, 0 ≤ pi_ref i) (hpi_sum : ∑ i : Fin n, pi_ref i = 1)
    (hpi_stat : ∀ j : Fin n, ∑ i : Fin n, pi_ref i * doobKernelMat L_ref 1 v_ref i j = pi_ref j) :
    let Q := fun i j => (doobKernelMat L_ref 1 v_ref ^ r) i j
    dvRefDoobObj A L_ref pi_ref Q r = dvRStepObj A pi_ref Q r ∧
    dvRefDoobObj A L_ref pi_ref Q r ≤ Real.log ρ := by
  intro Q
  have hP_pos : ∀ i j : Fin n, 0 < doobKernelMat L_ref 1 v_ref i j :=
    doobKernel_pos hLref one_pos hvref
  have hP_row : ∀ i : Fin n, ∑ j : Fin n, doobKernelMat L_ref 1 v_ref i j = 1 :=
    fun i => doobKernel_row_stochastic (L := fun a b => L_ref a b) (ρ := (1 : ℝ)) (v := v_ref)
      one_pos hvref (fun m => by rw [one_mul]; exact hRv_ref m) i
  have hQ_pos : ∀ i j : Fin n, 0 < Q i j := matPow_pos hn hP_pos hr
  have hQ_row : ∀ i : Fin n, ∑ j : Fin n, Q i j = 1 := matPow_row_stochastic hP_row r
  have hQ_stat : ∀ j : Fin n, ∑ i : Fin n, pi_ref i * Q i j = pi_ref j :=
    matPow_stationary hpi_stat r
  have hcob := stationary_coboundary_zero hQ_row hQ_stat (fun i => Real.log (v_ref i))
  have heq : dvRefDoobObj A L_ref pi_ref Q r = dvRStepObj A pi_ref Q r := by
    unfold dvRefDoobObj dvRStepObj ksEntropy
    congr 1
    have hpt : ∀ i j : Fin n,
        Real.log ((A ^ r) i j / (L_ref ^ r) i j) =
          (-Real.log (Q i j) + Real.log ((A ^ r) i j)) +
            (Real.log (v_ref j) - Real.log (v_ref i)) := fun i j => by
      have hQ_val : Q i j = (L_ref ^ r) i j * v_ref j / v_ref i := by
        dsimp only [Q]
        rw [doobKernelMat_pow one_pos hvref r i j]
        unfold doobKernel
        simp
      have hAr_pos := matPow_pos hn hA hr i j
      have hLr_pos := matPow_pos hn hLref hr i j
      rw [hQ_val, Real.log_div hAr_pos.ne' hLr_pos.ne',
          Real.log_div (mul_pos hLr_pos (hvref j)).ne' (hvref i).ne',
          Real.log_mul hLr_pos.ne' (hvref j).ne']
      ring
    calc ∑ i : Fin n, ∑ j : Fin n, edgeMeas pi_ref Q i j * Real.log ((A ^ r) i j / (L_ref ^ r) i j)
        = (∑ i : Fin n, ∑ j : Fin n,
              edgeMeas pi_ref Q i j * (-Real.log (Q i j) + Real.log ((A ^ r) i j))) +
            ∑ i : Fin n, ∑ j : Fin n,
              edgeMeas pi_ref Q i j * (Real.log (v_ref j) - Real.log (v_ref i)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hpt i j]; ring
      _ = (-(∑ i : Fin n, ∑ j : Fin n, edgeMeas pi_ref Q i j * Real.log (Q i j))) +
            ∑ i : Fin n, ∑ j : Fin n, edgeMeas pi_ref Q i j * Real.log ((A ^ r) i j) := by
          rw [hcob, add_zero, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
  exact ⟨heq, heq.symm ▸ dv_rstep_lower_bound hn hr hA hρ hv hRv hpi hpi_sum hQ_pos hQ_row hQ_stat⟩

/-- **Part A.3b (Unit-Left-Eigenvector Specialisation, `π_ref = v_ref / n`):**
when `1^T L_ref = 1^T`, `L_ref v_ref = v_ref`, `v_ref > 0`, and `∑ v_ref = n`. -/
theorem dv_rstep_ref_doob_unit_left_lower_bound {n r : ℕ}
    {A L_ref : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} {v v_ref : Fin n → ℝ}
    (hn : 0 < n) (hr : 1 ≤ r)
    (hA : ∀ i j : Fin n, 0 < A i j) (hLref : ∀ i j : Fin n, 0 < L_ref i j)
    (hρ : 0 < ρ) (hv : ∀ i : Fin n, 0 < v i) (hvref : ∀ i : Fin n, 0 < v_ref i)
    (hRv : ∀ i : Fin n, ∑ j : Fin n, A i j * v j = ρ * v i)
    (hRv_ref : ∀ i : Fin n, ∑ j : Fin n, L_ref i j * v_ref j = v_ref i)
    (hLleft : ∀ j : Fin n, ∑ i : Fin n, L_ref i j = 1)
    (hvref_sum : ∑ i : Fin n, v_ref i = (n : ℝ)) :
    let pi_ref : Fin n → ℝ := fun i => v_ref i / (n : ℝ)
    let Q := fun i j => (doobKernelMat L_ref 1 v_ref ^ r) i j
    dvRefDoobObj A L_ref pi_ref Q r ≤ Real.log ρ := by
  intro pi_ref Q
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpi_eq : pi_ref = biorthProb v_ref (fun _ => (n : ℝ)⁻¹) := funext fun i => by
    simp [pi_ref, biorthProb, div_eq_inv_mul]
  have hpi_sum : ∑ i : Fin n, pi_ref i = 1 := by
    change ∑ i : Fin n, v_ref i / (n : ℝ) = 1
    rw [← Finset.sum_div, hvref_sum, div_self hn_pos.ne']
  have hpi_stat : ∀ j : Fin n,
      ∑ i : Fin n, pi_ref i * doobKernelMat L_ref 1 v_ref i j = pi_ref j := fun j => by
    rw [hpi_eq]
    exact biorthProb_stationary one_pos hvref
      (fun k => by rw [← Finset.mul_sum, hLleft k, mul_one, one_mul]) j
  exact (dv_rstep_ref_doob_lower_bound hn hr hA hLref hρ hv hvref hRv hRv_ref
    (fun i => (div_pos (hvref i) hn_pos).le) hpi_sum hpi_stat).2

/-- **Part A.4a (Exact `r → ∞` Perron-Frobenius KL Asymptote for Product-Measure Objective):**
If `(A^r)(i, j) / ρ^r → v(i) ν(j)` with `v, ν, π > 0` and `∑ π = 1`, then
`r * (log ρ - dvProductObj A π r) → KL(π ‖ ν) - ∑ i, π(i) log v(i)`. -/
theorem dv_rstep_perron_asymptote {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {ρ : ℝ} {v nu pi : Fin n → ℝ}
    (hn : 0 < n) (hA : ∀ i j : Fin n, 0 < A i j)
    (hρ : 0 < ρ) (hv : ∀ i : Fin n, 0 < v i) (hnu : ∀ i : Fin n, 0 < nu i)
    (hpi : ∀ i : Fin n, 0 < pi i) (hpi_sum : ∑ i : Fin n, pi i = 1)
    (hlim : ∀ i j : Fin n,
      Tendsto (fun r : ℕ => (A ^ r) i j / ρ ^ r) atTop (nhds (v i * nu j))) :
    Tendsto (fun r : ℕ => (r : ℝ) * (Real.log ρ - dvProductObj A pi r))
      atTop (nhds (vecKL pi nu - ∑ i : Fin n, pi i * Real.log (v i))) := by
  have hev_eq : (fun r : ℕ => (r : ℝ) * (Real.log ρ - dvProductObj A pi r)) =ᶠ[atTop]
      (fun r : ℕ => ∑ i : Fin n, ∑ j : Fin n,
        pi i * pi j * Real.log (pi j / ((A ^ r) i j / ρ ^ r))) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    unfold dvProductObj
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
    have hlog_ρ : (r : ℝ) * Real.log ρ =
        ∑ i : Fin n, ∑ j : Fin n, pi i * pi j * Real.log (ρ ^ r) := by
      have hmass : ∑ i : Fin n, ∑ j : Fin n, pi i * pi j = 1 := by
        simp_rw [← Finset.mul_sum, hpi_sum, mul_one]; exact hpi_sum
      have : ∑ i : Fin n, ∑ j : Fin n, pi i * pi j * Real.log (ρ ^ r) =
          (∑ i : Fin n, ∑ j : Fin n, pi i * pi j) * Real.log (ρ ^ r) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul ..).symm
      rw [this, hmass, one_mul, Real.log_pow]
    rw [hlog_ρ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hAr_pos := matPow_pos hn hA hr i j
    have hρr_pos := pow_pos hρ r
    rw [← mul_sub, ← Real.log_div hρr_pos.ne' (div_pos hAr_pos (hpi j)).ne']
    congr 2
    field_simp [hAr_pos.ne', hρr_pos.ne', (hpi j).ne']
  have hlim_sum : Tendsto
      (fun r : ℕ => ∑ i : Fin n, ∑ j : Fin n,
        pi i * pi j * Real.log (pi j / ((A ^ r) i j / ρ ^ r)))
      atTop
      (nhds (∑ i : Fin n, ∑ j : Fin n,
        pi i * pi j * Real.log (pi j / (v i * nu j)))) := by
    have hpt_lim : ∀ i j : Fin n,
        Tendsto (fun r : ℕ => pi i * pi j * Real.log (pi j / ((A ^ r) i j / ρ ^ r)))
          atTop (nhds (pi i * pi j * Real.log (pi j / (v i * nu j)))) := fun i j => by
      refine Tendsto.const_mul _ ?_
      have hdiv : Tendsto (fun r : ℕ => pi j / ((A ^ r) i j / ρ ^ r))
          atTop (nhds (pi j / (v i * nu j))) :=
        tendsto_const_nhds.div (hlim i j) (mul_pos (hv i) (hnu j)).ne'
      exact (Real.continuousAt_log (div_pos (hpi j) (mul_pos (hv i) (hnu j))).ne').tendsto.comp hdiv
    have hsum_t : ∀ (s : Finset (Fin n)) (f : Fin n → ℕ → ℝ) (g : Fin n → ℝ),
        (∀ x ∈ s, Tendsto (f x) atTop (nhds (g x))) →
        Tendsto (fun r => ∑ x ∈ s, f x r) atTop (nhds (∑ x ∈ s, g x)) := fun s f g h => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (h a (Finset.mem_insert_self a s)).add
          (ih fun x hx => h x (Finset.mem_insert_of_mem hx))
    exact hsum_t _ _ _ fun i _ => hsum_t _ _ _ fun j _ => hpt_lim i j
  have htarget_eq : ∑ i : Fin n, ∑ j : Fin n,
        pi i * pi j * Real.log (pi j / (v i * nu j)) =
      vecKL pi nu - ∑ i : Fin n, pi i * Real.log (v i) := by
    have hpt : ∀ i j : Fin n,
        pi i * pi j * Real.log (pi j / (v i * nu j)) =
          pi i * (pi j * Real.log (pi j / nu j)) - pi j * (pi i * Real.log (v i)) := fun i j => by
      have : pi j / (v i * nu j) = (pi j / nu j) / v i := by field_simp [(hv i).ne', (hnu j).ne']
      rw [this, Real.log_div (div_pos (hpi j) (hnu j)).ne' (hv i).ne']
      ring
    simp_rw [hpt, Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin n, ∑ j : Fin n, pi i * (pi j * Real.log (pi j / nu j)) = vecKL pi nu := by
      simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, hpi_sum, one_mul]; rfl
    have h2 : ∑ i : Fin n, ∑ j : Fin n, pi j * (pi i * Real.log (v i)) =
        ∑ i : Fin n, pi i * Real.log (v i) := by
      simp_rw [← Finset.sum_mul, hpi_sum, one_mul]
    rw [h1, h2]
  rw [htarget_eq] at hlim_sum
  exact hlim_sum.congr' hev_eq.symm

/-- **Part A.4b (Reference-Doob `r → ∞` Asymptote under Eventually Rank-`1` `L_ref^r`):**
if `(L_ref^r)(i, j) = v_ref(i) / n` eventually, then `dvRefDoobObj = dvProductObj` eventually
and `r * (log ρ - dvRefDoobObj) → KL(π_ref ‖ ν) - ∑ i, π_ref(i) log v(i)`. -/
theorem dv_rstep_ref_doob_asymptote {n : ℕ} {A L_ref : Matrix (Fin n) (Fin n) ℝ}
    {ρ : ℝ} {v nu v_ref : Fin n → ℝ}
    (hn : 0 < n) (hA : ∀ i j : Fin n, 0 < A i j)
    (hρ : 0 < ρ) (hv : ∀ i : Fin n, 0 < v i) (hnu : ∀ i : Fin n, 0 < nu i)
    (hvref : ∀ i : Fin n, 0 < v_ref i) (hvref_sum : ∑ i : Fin n, v_ref i = (n : ℝ))
    (hrank1 : ∀ᶠ r : ℕ in atTop, ∀ i j : Fin n, (L_ref ^ r) i j = v_ref i * (n : ℝ)⁻¹)
    (hlim : ∀ i j : Fin n,
      Tendsto (fun r : ℕ => (A ^ r) i j / ρ ^ r) atTop (nhds (v i * nu j))) :
    let pi_ref : Fin n → ℝ := fun i => v_ref i / (n : ℝ)
    let Q := fun r i j => (doobKernelMat L_ref 1 v_ref ^ r) i j
    Tendsto (fun r : ℕ => (r : ℝ) * (Real.log ρ - dvRefDoobObj A L_ref pi_ref (Q r) r))
      atTop (nhds (vecKL pi_ref nu - ∑ i : Fin n, pi_ref i * Real.log (v i))) := by
  intro pi_ref Q
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpi_pos : ∀ i : Fin n, 0 < pi_ref i := fun i => div_pos (hvref i) hn_pos
  have hpi_sum : ∑ i : Fin n, pi_ref i = 1 := by
    change ∑ i : Fin n, v_ref i / (n : ℝ) = 1
    rw [← Finset.sum_div, hvref_sum, div_self hn_pos.ne']
  have hev_eq : (fun r : ℕ => (r : ℝ) * (Real.log ρ - dvRefDoobObj A L_ref pi_ref (Q r) r)) =ᶠ[atTop]
      (fun r : ℕ => (r : ℝ) * (Real.log ρ - dvProductObj A pi_ref r)) := by
    filter_upwards [hrank1, eventually_ge_atTop (1 : ℕ)] with r hr1 hr
    congr 2
    have hQ_eq : ∀ i j : Fin n, Q r i j = pi_ref j := fun i j => by
      dsimp only [Q, pi_ref]
      rw [doobKernelMat_pow one_pos hvref r i j]
      unfold doobKernel
      dsimp only
      rw [hr1 i j, one_pow, one_mul]
      field_simp [(hvref i).ne', hn_pos.ne']
    have hcob := stationary_coboundary_zero (pi := pi_ref) (P := fun _ j => pi_ref j)
      (fun _ => hpi_sum) (fun j => by rw [← Finset.sum_mul, hpi_sum, one_mul])
      (fun i => Real.log (v_ref i))
    unfold dvRefDoobObj dvProductObj
    congr 1
    have hpt : ∀ i j : Fin n,
        Real.log ((A ^ r) i j / (L_ref ^ r) i j) =
          Real.log ((A ^ r) i j / pi_ref j) + (Real.log (v_ref j) - Real.log (v_ref i)) :=
      fun i j => by
        have hAr_pos := matPow_pos hn hA hr i j
        have hrat : (A ^ r) i j / (L_ref ^ r) i j =
            ((A ^ r) i j / pi_ref j) * (v_ref j / v_ref i) := by
          rw [hr1 i j]; dsimp only [pi_ref]
          field_simp [(hvref i).ne', (hvref j).ne', hn_pos.ne']
        rw [hrat, Real.log_mul (div_pos hAr_pos (hpi_pos j)).ne'
              (div_pos (hvref j) (hvref i)).ne',
            Real.log_div (hvref j).ne' (hvref i).ne']
    calc ∑ i : Fin n, ∑ j : Fin n,
            edgeMeas pi_ref (Q r) i j * Real.log ((A ^ r) i j / (L_ref ^ r) i j)
        = (∑ i : Fin n, ∑ j : Fin n,
              edgeMeas pi_ref (fun _ j => pi_ref j) i j * Real.log ((A ^ r) i j / pi_ref j)) +
            ∑ i : Fin n, ∑ j : Fin n,
              edgeMeas pi_ref (fun _ j => pi_ref j) i j * (Real.log (v_ref j) - Real.log (v_ref i)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold edgeMeas; rw [hQ_eq i j, hpt i j]; ring
      _ = ∑ i : Fin n, ∑ j : Fin n, pi_ref i * pi_ref j * Real.log ((A ^ r) i j / pi_ref j) := by
          rw [hcob, add_zero]; rfl
  exact (dv_rstep_perron_asymptote hn hA hρ hv hnu hpi_pos hpi_sum hlim).congr' hev_eq.symm

end

end CollatzAnalytic.KrasikovRank1ProductMeasureRStepDVBoundBase

-- APAF Bioinformatics | KrasikovRank1ProductMeasureRStepDVBoundBase.lean | Approved | 2026-12-27
