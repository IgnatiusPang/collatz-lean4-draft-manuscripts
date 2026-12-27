/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-!
# Doob Gibbs, Donsker-Varadhan, KS Entropy & Entropy-Production Identities (`SB #698` Base)

Unconditional, non-closing Side-A finite-state operator theorems (`collatz_conjecture_closed = false`;
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy
`#613`/`#614`/`#689` hub imports; pure Mathlib):

1. Core definitions for any strictly positive finite kernel `L : Fin n → Fin n → ℝ`:
   `doobKernel`, `biorthProb`, `edgeMeas`, `revKernel`, `shannonEntropy`, `ksEntropy`, `edgeKL`,
   and `entropyProd`.
2. **Part A:** Doob Markov stochasticity and biorthogonal stationarity, stationary coboundary
   cancellation, non-negativity of edge KL divergence, exact Doob Gibbs-KS identity, Donsker-Varadhan
   reference and row-sum identities, `log ρ ≤ E_pi[log S]`, DV variational inequality with equality
   at `(pi_Doob, P_Doob)`, time-reversal invariance of KS entropy, coboundary-free entropy production
   identity (independent of `v` and `ρ`), `ksEntropy ≤ shannonEntropy`, and pointwise-domination
   KL upper bound `edgeKL pi_Doob P_Doob P_ref_Doob ≤ log C - log ρ`.
3. **Part C:** Explicit `3 × 3` non-reversible twisted cyclic rational witness with `ρ = 6`,
   exact row sums `(11, 7, 11/3)`, and strictly positive entropy production `EP = (1/3) * log 3 > 0`.

Scope note: Side-A unconditional algebraic/information-theoretic identities on finite positive
kernels; does not prove `Q1` or close Collatz (`collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumBase

noncomputable section

open scoped BigOperators
open Real

/-! ## 1. Core Definitions -/

/-- Doob `h`-transform Markov kernel `P_Doob(i, j) = L(i, j) * v(j) / (ρ * v(i))`. -/
def doobKernel {n : ℕ} (L : Fin n → Fin n → ℝ) (ρ : ℝ) (v : Fin n → ℝ) (i j : Fin n) : ℝ :=
  L i j * v j / (ρ * v i)

/-- Biorthogonal probability vector `π_Doob(i) = ν(i) * v(i)`. -/
def biorthProb {n : ℕ} (v ν : Fin n → ℝ) (i : Fin n) : ℝ :=
  ν i * v i

/-- Edge measure `μ(i, j) = π(i) * P(i, j)`. -/
def edgeMeas {n : ℕ} (pi : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  pi i * P i j

/-- Time-reversed Markov kernel `P^*(j, i) = π(i) * P(i, j) / π(j)`. -/
def revKernel {n : ℕ} (pi : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (j i : Fin n) : ℝ :=
  pi i * P i j / pi j

/-- Shannon entropy `H(π) = - ∑_i π(i) * log π(i)`. -/
def shannonEntropy {n : ℕ} (pi : Fin n → ℝ) : ℝ :=
  - ∑ i : Fin n, pi i * Real.log (pi i)

/-- Kolmogorov-Sinai entropy `h_KS(π, P) = - ∑_{i, j} π(i) * P(i, j) * log P(i, j)`. -/
def ksEntropy {n : ℕ} (pi : Fin n → ℝ) (P : Fin n → Fin n → ℝ) : ℝ :=
  - ∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j * Real.log (P i j)

/-- Edge-measure KL divergence `KL(π ⊗ P ‖ π ⊗ Q) = ∑_{i, j} π(i) * P(i, j) * log(P(i, j) / Q(i, j))`. -/
def edgeKL {n : ℕ} (pi : Fin n → ℝ) (P Q : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j * Real.log (P i j / Q i j)

/-- Entropy production rate `EP(π, P) = KL(π ⊗ P ‖ π ⊗ P^*)`. -/
def entropyProd {n : ℕ} (pi : Fin n → ℝ) (P : Fin n → Fin n → ℝ) : ℝ :=
  edgeKL pi P (revKernel pi P)

/-! ## 2. Part A: Finite-State Doob Gibbs, DV, KS & Entropy-Production Theorems -/

lemma doobKernel_pos {n : ℕ} {L : Fin n → Fin n → ℝ} {ρ : ℝ} {v : Fin n → ℝ}
    (hL : ∀ i j, 0 < L i j) (hρ : 0 < ρ) (hv : ∀ i, 0 < v i) (i j : Fin n) :
    0 < doobKernel L ρ v i j :=
  div_pos (mul_pos (hL i j) (hv j)) (mul_pos hρ (hv i))

lemma doobKernel_row_stochastic {n : ℕ} {L : Fin n → Fin n → ℝ} {ρ : ℝ} {v : Fin n → ℝ}
    (hρ : 0 < ρ) (hv : ∀ i, 0 < v i)
    (hRv : ∀ i, ∑ j : Fin n, L i j * v j = ρ * v i) (i : Fin n) :
    ∑ j : Fin n, doobKernel L ρ v i j = 1 := by
  unfold doobKernel
  rw [← Finset.sum_div, hRv i, div_self (mul_pos hρ (hv i)).ne']

lemma biorthProb_pos {n : ℕ} {v ν : Fin n → ℝ}
    (hv : ∀ i, 0 < v i) (hν : ∀ i, 0 < ν i) (i : Fin n) :
    0 < biorthProb v ν i :=
  mul_pos (hν i) (hv i)

lemma biorthProb_stationary {n : ℕ} {L : Fin n → Fin n → ℝ} {ρ : ℝ} {v ν : Fin n → ℝ}
    (hρ : 0 < ρ) (hv : ∀ i, 0 < v i)
    (hLν : ∀ j, ∑ i : Fin n, ν i * L i j = ρ * ν j) (j : Fin n) :
    ∑ i : Fin n, biorthProb v ν i * doobKernel L ρ v i j = biorthProb v ν j := by
  unfold biorthProb doobKernel
  have hrew : ∀ i : Fin n,
      ν i * v i * (L i j * v j / (ρ * v i)) = (ν i * L i j) * (v j / ρ) := fun i => by
    field_simp [hρ.ne', (hv i).ne']
  simp_rw [hrew, ← Finset.sum_mul, hLν j]
  field_simp [hρ.ne']

lemma edgeMeas_doob_eq {n : ℕ} {L : Fin n → Fin n → ℝ} {ρ : ℝ} {v ν : Fin n → ℝ}
    (hρ : 0 < ρ) (hv : ∀ i, 0 < v i) (i j : Fin n) :
    edgeMeas (biorthProb v ν) (doobKernel L ρ v) i j = ν i * L i j * v j / ρ := by
  unfold edgeMeas biorthProb doobKernel
  field_simp [hρ.ne', (hv i).ne']

/-- Stationary coboundary cancellation: `∑_{i, j} π(i) P(i, j) (φ(j) - φ(i)) = 0`. -/
theorem stationary_coboundary_zero {n : ℕ} {pi : Fin n → ℝ} {P : Fin n → Fin n → ℝ}
    (hrow : ∀ i, ∑ j : Fin n, P i j = 1)
    (hstat : ∀ j, ∑ i : Fin n, pi i * P i j = pi j) (φ : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j * (φ j - φ i) = 0 := by
  have hsplit : ∀ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j * (φ j - φ i) =
      (∑ j : Fin n, pi i * P i j * φ j) - (∑ j : Fin n, pi i * P i j * φ i) := fun i => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by unfold edgeMeas; ring
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have h1 : ∑ i : Fin n, ∑ j : Fin n, pi i * P i j * φ j = ∑ j : Fin n, pi j * φ j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hstat j]
  have h2 : ∑ i : Fin n, ∑ j : Fin n, pi i * P i j * φ i = ∑ i : Fin n, pi i * φ i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hrow i, mul_one]
  rw [h1, h2, sub_self]

/-- Non-negativity of edge KL divergence via `log(x) ≤ x - 1`. -/
theorem edgeKL_nonneg {n : ℕ} {pi : Fin n → ℝ} {P Q : Fin n → Fin n → ℝ}
    (hpi : ∀ i, 0 ≤ pi i)
    (hP_pos : ∀ i j, 0 < P i j) (hQ_pos : ∀ i j, 0 < Q i j)
    (hP_row : ∀ i, ∑ j : Fin n, P i j = 1) (hQ_row : ∀ i, ∑ j : Fin n, Q i j = 1) :
    0 ≤ edgeKL pi P Q := by
  have hneg : - edgeKL pi P Q ≤ 0 := by
    unfold edgeKL edgeMeas
    rw [← Finset.sum_neg_distrib]
    calc ∑ i : Fin n, - ∑ j : Fin n, pi i * P i j * Real.log (P i j / Q i j)
        = ∑ i : Fin n, ∑ j : Fin n, pi i * P i j * Real.log (Q i j / P i j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← mul_neg, ← Real.log_inv, inv_div]
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, pi i * P i j * (Q i j / P i j - 1) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left
                (Real.log_le_sub_one_of_pos (div_pos (hQ_pos i j) (hP_pos i j)))
                (mul_nonneg (hpi i) (hP_pos i j).le)
      _ = ∑ i : Fin n, pi i * (∑ j : Fin n, Q i j - ∑ j : Fin n, P i j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hr : ∀ j : Fin n, pi i * P i j * (Q i j / P i j - 1) =
                pi i * (Q i j - P i j) := fun j => by
              field_simp [(hP_pos i j).ne']
            simp_rw [hr, ← Finset.mul_sum, Finset.sum_sub_distrib]
      _ = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [hQ_row i, hP_row i, sub_self, mul_zero]
  linarith

/-- Total mass of an edge measure for a row-stochastic probability pair equals `1`. -/
lemma edgeMeas_sum_one {n : ℕ} {pi : Fin n → ℝ} {P : Fin n → Fin n → ℝ}
    (hpi_sum : ∑ i : Fin n, pi i = 1) (hP_row : ∀ i, ∑ j : Fin n, P i j = 1) :
    ∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j = 1 := by
  unfold edgeMeas
  have : ∀ i : Fin n, ∑ j : Fin n, pi i * P i j = pi i := fun i => by
    rw [← Finset.mul_sum, hP_row i, mul_one]
  simp_rw [this]
  exact hpi_sum

/-- **Doob Gibbs-KS Identity:** `log ρ = h_KS(π_D, P_D) + E_{π_D ⊗ P_D}[log L]`. -/
theorem doob_gibbs_ks_identity {n : ℕ} {L : Fin n → Fin n → ℝ} {ρ : ℝ} {v ν : Fin n → ℝ}
    (hL : ∀ i j, 0 < L i j) (hρ : 0 < ρ) (hv : ∀ i, 0 < v i)
    (hRv : ∀ i, ∑ j : Fin n, L i j * v j = ρ * v i)
    (hLν : ∀ j, ∑ i : Fin n, ν i * L i j = ρ * ν j)
    (hNorm : ∑ i : Fin n, ν i * v i = 1) :
    Real.log ρ =
      ksEntropy (biorthProb v ν) (doobKernel L ρ v) +
        ∑ i : Fin n, ∑ j : Fin n,
          edgeMeas (biorthProb v ν) (doobKernel L ρ v) i j * Real.log (L i j) := by
  set pi := biorthProb v ν
  set P := doobKernel L ρ v
  have hrow := doobKernel_row_stochastic hρ hv hRv
  have hstat := biorthProb_stationary hρ hv hLν
  have hcob := stationary_coboundary_zero hrow hstat (fun i => Real.log (v i))
  have hlog : ∀ i j : Fin n,
      Real.log (L i j) - Real.log (P i j) = Real.log ρ - (Real.log (v j) - Real.log (v i)) := by
    intro i j
    unfold P doobKernel
    rw [Real.log_div (mul_pos (hL i j) (hv j)).ne' (mul_pos hρ (hv i)).ne',
        Real.log_mul (hL i j).ne' (hv j).ne', Real.log_mul hρ.ne' (hv i).ne']
    ring
  have hcomb : ksEntropy pi P + ∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j * Real.log (L i j) =
      ∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j * (Real.log ρ - (Real.log (v j) - Real.log (v i))) := by
    unfold ksEntropy
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hlog i j]; ring
  rw [hcomb]
  have hsplit : ∑ i : Fin n, ∑ j : Fin n,
        edgeMeas pi P i j * (Real.log ρ - (Real.log (v j) - Real.log (v i))) =
      (∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j * Real.log ρ) -
        ∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j * (Real.log (v j) - Real.log (v i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit, hcob, sub_zero]
  have hconst : ∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j * Real.log ρ =
      (∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j) * Real.log ρ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul ..).symm
  rw [hconst, edgeMeas_sum_one (show ∑ i, biorthProb v ν i = 1 from hNorm) hrow, one_mul]

/-- **Donsker-Varadhan Reference Identity:** for any strictly positive reference kernel `P_ref`. -/
theorem doob_dv_reference_identity {n : ℕ} {L P_ref : Fin n → Fin n → ℝ} {ρ : ℝ} {v ν : Fin n → ℝ}
    (hL : ∀ i j, 0 < L i j) (hRef : ∀ i j, 0 < P_ref i j) (hρ : 0 < ρ) (hv : ∀ i, 0 < v i)
    (hRv : ∀ i, ∑ j : Fin n, L i j * v j = ρ * v i)
    (hLν : ∀ j, ∑ i : Fin n, ν i * L i j = ρ * ν j)
    (hNorm : ∑ i : Fin n, ν i * v i = 1) :
    Real.log ρ =
      (∑ i : Fin n, ∑ j : Fin n,
        edgeMeas (biorthProb v ν) (doobKernel L ρ v) i j * Real.log (L i j / P_ref i j)) -
      edgeKL (biorthProb v ν) (doobKernel L ρ v) P_ref := by
  set pi := biorthProb v ν
  set P := doobKernel L ρ v
  have hP := doobKernel_pos hL hρ hv
  rw [doob_gibbs_ks_identity hL hρ hv hRv hLν hNorm]
  unfold ksEntropy edgeKL
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.log_div (hL i j).ne' (hRef i j).ne', Real.log_div (hP i j).ne' (hRef i j).ne']
  ring

/-- **Doob DV Row-Sum Identity:** `log ρ = E_{π_D}[log S] - KL(π_D ⊗ P_D ‖ π_D ⊗ P_raw)`. -/
theorem doob_dv_rowsum_identity {n : ℕ} {L : Fin n → Fin n → ℝ} {ρ : ℝ} {v ν : Fin n → ℝ}
    (hL : ∀ i j, 0 < L i j) (hρ : 0 < ρ) (hv : ∀ i, 0 < v i)
    (hRv : ∀ i, ∑ j : Fin n, L i j * v j = ρ * v i)
    (hLν : ∀ j, ∑ i : Fin n, ν i * L i j = ρ * ν j)
    (hNorm : ∑ i : Fin n, ν i * v i = 1) :
    Real.log ρ =
      (∑ i : Fin n, biorthProb v ν i * Real.log (∑ j : Fin n, L i j)) -
      edgeKL (biorthProb v ν) (doobKernel L ρ v) (fun i j => L i j / ∑ k : Fin n, L i k) := by
  have hS_pos : ∀ i : Fin n, 0 < ∑ k : Fin n, L i k := fun i =>
    Finset.sum_pos (fun k _ => hL i k) ⟨i, Finset.mem_univ i⟩
  have hRef : ∀ i j : Fin n, 0 < L i j / ∑ k : Fin n, L i k := fun i j =>
    div_pos (hL i j) (hS_pos i)
  rw [doob_dv_reference_identity hL hRef hρ hv hRv hLν hNorm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr : ∀ j : Fin n, L i j / (L i j / ∑ k : Fin n, L i k) = ∑ k : Fin n, L i k := fun j => by
    field_simp [(hL i j).ne', (hS_pos i).ne']
  simp_rw [hr, ← Finset.sum_mul]
  unfold edgeMeas
  rw [← Finset.mul_sum, doobKernel_row_stochastic hρ hv hRv i, mul_one]

/-- **Row-Sum Log-Average Ceiling:** `log ρ ≤ E_{π_D}[log S]`. -/
theorem doob_log_rho_le_expected_log_rowsum {n : ℕ} {L : Fin n → Fin n → ℝ} {ρ : ℝ} {v ν : Fin n → ℝ}
    (hL : ∀ i j, 0 < L i j) (hρ : 0 < ρ) (hv : ∀ i, 0 < v i) (hν : ∀ i, 0 < ν i)
    (hRv : ∀ i, ∑ j : Fin n, L i j * v j = ρ * v i)
    (hLν : ∀ j, ∑ i : Fin n, ν i * L i j = ρ * ν j)
    (hNorm : ∑ i : Fin n, ν i * v i = 1) :
    Real.log ρ ≤ ∑ i : Fin n, biorthProb v ν i * Real.log (∑ j : Fin n, L i j) := by
  have hS_pos : ∀ i : Fin n, 0 < ∑ k : Fin n, L i k := fun i =>
    Finset.sum_pos (fun k _ => hL i k) ⟨i, Finset.mem_univ i⟩
  have hraw_row : ∀ i : Fin n, ∑ j : Fin n, L i j / ∑ k : Fin n, L i k = 1 := fun i => by
    rw [← Finset.sum_div, div_self (hS_pos i).ne']
  have hkl := edgeKL_nonneg (fun i => (biorthProb_pos hv hν i).le)
    (doobKernel_pos hL hρ hv) (fun i j => div_pos (hL i j) (hS_pos i))
    (doobKernel_row_stochastic hρ hv hRv) hraw_row
  linarith [doob_dv_rowsum_identity hL hρ hv hRv hLν hNorm]

/-- **Donsker-Varadhan Variational Inequality:** for every strictly positive row-stochastic `P`
with stationary probability `pi`, `h_KS(pi, P) + E_{pi ⊗ P}[log L] ≤ log ρ`. -/
theorem doob_dv_variational_le {n : ℕ} {L P : Fin n → Fin n → ℝ} {ρ : ℝ} {v pi : Fin n → ℝ}
    (hL : ∀ i j, 0 < L i j) (hρ : 0 < ρ) (hv : ∀ i, 0 < v i)
    (hRv : ∀ i, ∑ j : Fin n, L i j * v j = ρ * v i)
    (hpi : ∀ i, 0 ≤ pi i) (hpi_sum : ∑ i : Fin n, pi i = 1)
    (hP_pos : ∀ i j, 0 < P i j) (hP_row : ∀ i, ∑ j : Fin n, P i j = 1)
    (hP_stat : ∀ j, ∑ i : Fin n, pi i * P i j = pi j) :
    ksEntropy pi P + ∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j * Real.log (L i j) ≤ Real.log ρ := by
  set P_D := doobKernel L ρ v
  have hD_pos := doobKernel_pos hL hρ hv
  have hD_row := doobKernel_row_stochastic hρ hv hRv
  have hcob := stationary_coboundary_zero hP_row hP_stat (fun i => Real.log (v i))
  have hkl := edgeKL_nonneg hpi hP_pos hD_pos hP_row hD_row
  have hid : ksEntropy pi P + ∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j * Real.log (L i j) =
      Real.log ρ - edgeKL pi P P_D -
        ∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j * (Real.log (v j) - Real.log (v i)) := by
    have hpt : ∀ i j : Fin n,
        Real.log (L i j) - Real.log (P i j) =
          Real.log ρ - Real.log (P i j / P_D i j) - (Real.log (v j) - Real.log (v i)) := by
      intro i j
      rw [Real.log_div (hP_pos i j).ne' (hD_pos i j).ne']
      unfold doobKernel
      rw [Real.log_div (mul_pos (hL i j) (hv j)).ne' (mul_pos hρ (hv i)).ne',
          Real.log_mul (hL i j).ne' (hv j).ne', Real.log_mul hρ.ne' (hv i).ne']
      ring
    unfold ksEntropy edgeKL
    have hlog_sum : ∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j * Real.log ρ = Real.log ρ := by
      have : ∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j * Real.log ρ =
          (∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j) * Real.log ρ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul ..).symm
      rw [this, edgeMeas_sum_one hpi_sum hP_row, one_mul]
    rw [← hlog_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrArg (edgeMeas pi P i j * ·) (hpt i j)
    linarith
  linarith

/-- Variational equality attained at `(π_Doob, P_Doob)`. -/
theorem doob_dv_variational_eq {n : ℕ} {L : Fin n → Fin n → ℝ} {ρ : ℝ} {v ν : Fin n → ℝ}
    (hL : ∀ i j, 0 < L i j) (hρ : 0 < ρ) (hv : ∀ i, 0 < v i)
    (hRv : ∀ i, ∑ j : Fin n, L i j * v j = ρ * v i)
    (hLν : ∀ j, ∑ i : Fin n, ν i * L i j = ρ * ν j)
    (hNorm : ∑ i : Fin n, ν i * v i = 1) :
    ksEntropy (biorthProb v ν) (doobKernel L ρ v) +
      ∑ i : Fin n, ∑ j : Fin n,
        edgeMeas (biorthProb v ν) (doobKernel L ρ v) i j * Real.log (L i j) = Real.log ρ :=
  (doob_gibbs_ks_identity hL hρ hv hRv hLν hNorm).symm

lemma revKernel_pos {n : ℕ} {pi : Fin n → ℝ} {P : Fin n → Fin n → ℝ}
    (hpi : ∀ i, 0 < pi i) (hP : ∀ i j, 0 < P i j) (j i : Fin n) :
    0 < revKernel pi P j i :=
  div_pos (mul_pos (hpi i) (hP i j)) (hpi j)

lemma revKernel_row_stochastic {n : ℕ} {pi : Fin n → ℝ} {P : Fin n → Fin n → ℝ}
    (hpi : ∀ i, 0 < pi i) (hstat : ∀ j, ∑ i : Fin n, pi i * P i j = pi j) (j : Fin n) :
    ∑ i : Fin n, revKernel pi P j i = 1 := by
  unfold revKernel
  rw [← Finset.sum_div, hstat j, div_self (hpi j).ne']

/-- **Time-Reversal Invariance of KS Entropy:** `h_KS(π, P^*) = h_KS(π, P)`. -/
theorem ksEntropy_time_reversal_eq {n : ℕ} {pi : Fin n → ℝ} {P : Fin n → Fin n → ℝ}
    (hpi : ∀ i, 0 < pi i) (hP : ∀ i j, 0 < P i j)
    (hrow : ∀ i, ∑ j : Fin n, P i j = 1)
    (hstat : ∀ j, ∑ i : Fin n, pi i * P i j = pi j) :
    ksEntropy pi (revKernel pi P) = ksEntropy pi P := by
  have hcob := stationary_coboundary_zero hrow hstat (fun i => Real.log (pi i))
  unfold ksEntropy
  congr 1
  rw [Finset.sum_comm]
  have hrew : ∀ i j : Fin n,
      edgeMeas pi (revKernel pi P) j i * Real.log (revKernel pi P j i) =
        edgeMeas pi P i j * Real.log (P i j) -
          edgeMeas pi P i j * (Real.log (pi j) - Real.log (pi i)) := fun i j => by
    have he : edgeMeas pi (revKernel pi P) j i = edgeMeas pi P i j := by
      unfold edgeMeas revKernel; field_simp [(hpi j).ne']
    rw [he]
    unfold revKernel
    rw [Real.log_div (mul_pos (hpi i) (hP i j)).ne' (hpi j).ne',
        Real.log_mul (hpi i).ne' (hP i j).ne']
    ring
  simp_rw [hrew, Finset.sum_sub_distrib]
  rw [hcob, sub_zero]

/-- **Coboundary-Free Entropy Production Identity:**
`EP(pi_D, P_D) = ∑_{i, j} μ_D(i, j) * log(L(i, j) / L(j, i)) ≥ 0`, independent of `v` and `ρ`. -/
theorem doob_entropy_production_coboundary_free {n : ℕ} {L : Fin n → Fin n → ℝ} {ρ : ℝ}
    {v ν : Fin n → ℝ}
    (hL : ∀ i j, 0 < L i j) (hρ : 0 < ρ) (hv : ∀ i, 0 < v i) (hν : ∀ i, 0 < ν i)
    (hRv : ∀ i, ∑ j : Fin n, L i j * v j = ρ * v i)
    (hLν : ∀ j, ∑ i : Fin n, ν i * L i j = ρ * ν j) :
    entropyProd (biorthProb v ν) (doobKernel L ρ v) =
      ∑ i : Fin n, ∑ j : Fin n,
        edgeMeas (biorthProb v ν) (doobKernel L ρ v) i j * Real.log (L i j / L j i) ∧
    0 ≤ entropyProd (biorthProb v ν) (doobKernel L ρ v) := by
  set pi := biorthProb v ν
  set P := doobKernel L ρ v
  have hpi := biorthProb_pos hv hν
  have hP := doobKernel_pos hL hρ hv
  have hrow := doobKernel_row_stochastic hρ hv hRv
  have hstat := biorthProb_stationary hρ hv hLν
  have hcob := stationary_coboundary_zero hrow hstat (fun i => Real.log (ν i / v i))
  have hid : entropyProd pi P =
      ∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j * Real.log (L i j / L j i) := by
    unfold entropyProd edgeKL
    have hpt : ∀ i j : Fin n,
        Real.log (P i j / revKernel pi P i j) =
          Real.log (L i j / L j i) -
            (Real.log (ν j / v j) - Real.log (ν i / v i)) := fun i j => by
      have hrat : P i j / revKernel pi P i j =
          (L i j / L j i) * ((ν i / v i) / (ν j / v j)) := by
        unfold revKernel pi biorthProb P doobKernel
        field_simp [hρ.ne', (hv i).ne', (hv j).ne', (hν i).ne', (hν j).ne', (hL j i).ne']
      rw [hrat, Real.log_mul (div_pos (hL i j) (hL j i)).ne'
            (div_pos (div_pos (hν i) (hv i)) (div_pos (hν j) (hv j))).ne',
          Real.log_div (div_pos (hν i) (hv i)).ne' (div_pos (hν j) (hv j)).ne']
      ring
    have hsum : ∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j * Real.log (P i j / revKernel pi P i j) =
        (∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j * Real.log (L i j / L j i)) -
          ∑ i : Fin n, ∑ j : Fin n,
            edgeMeas pi P i j * (Real.log (ν j / v j) - Real.log (ν i / v i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hpt i j]; ring
    rw [hsum, hcob, sub_zero]
  have hnn : 0 ≤ entropyProd pi P :=
    edgeKL_nonneg (fun i => (hpi i).le) hP (revKernel_pos hpi hP) hrow
      (revKernel_row_stochastic hpi hstat)
  exact ⟨hid, hnn⟩

/-- **KS Entropy ≤ Shannon Entropy:** `h_KS(π, P) ≤ H(π)` for any positive stationary `(π, P)`. -/
theorem ksEntropy_le_shannonEntropy {n : ℕ} {pi : Fin n → ℝ} {P : Fin n → Fin n → ℝ}
    (hpi : ∀ i, 0 < pi i) (hpi_sum : ∑ i : Fin n, pi i = 1)
    (hP : ∀ i j, 0 < P i j) (hrow : ∀ i, ∑ j : Fin n, P i j = 1)
    (hstat : ∀ j, ∑ i : Fin n, pi i * P i j = pi j) :
    ksEntropy pi P ≤ shannonEntropy pi := by
  have hkl := edgeKL_nonneg (fun i => (hpi i).le) hP (fun _ j => hpi j) hrow (fun _ => hpi_sum)
  have hdiff : edgeKL pi P (fun _ j => pi j) = shannonEntropy pi - ksEntropy pi P := by
    unfold edgeKL shannonEntropy ksEntropy
    have hlog_pi : ∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j * Real.log (pi j) =
        ∑ j : Fin n, pi j * Real.log (pi j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold edgeMeas; rw [← Finset.sum_mul, hstat j]
    have hsplit : ∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j * Real.log (P i j / pi j) =
        (∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j * Real.log (P i j)) -
          ∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j * Real.log (pi j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.log_div (hP i j).ne' (hpi j).ne']; ring
    rw [hsplit, hlog_pi]; ring
  linarith

/-- **Pointwise-Domination KL Bound:** If `L(i, j) ≤ C * L_ref(i, j)` with `L_ref v_ref = v_ref`,
then `KL(pi_Doob ⊗ P_Doob ‖ pi_Doob ⊗ P_ref_Doob) ≤ log C - log ρ`. -/
theorem doob_edgeKL_le_of_pointwise_dom {n : ℕ}
    {L L_ref : Fin n → Fin n → ℝ} {ρ C : ℝ} {v ν v_ref : Fin n → ℝ}
    (hL : ∀ i j, 0 < L i j) (hLref : ∀ i j, 0 < L_ref i j)
    (hρ : 0 < ρ) (hv : ∀ i, 0 < v i) (hν : ∀ i, 0 < ν i)
    (hvref : ∀ i, 0 < v_ref i)
    (hRv : ∀ i, ∑ j : Fin n, L i j * v j = ρ * v i)
    (hLν : ∀ j, ∑ i : Fin n, ν i * L i j = ρ * ν j)
    (hNorm : ∑ i : Fin n, ν i * v i = 1)
    (hdom : ∀ i j, L i j ≤ C * L_ref i j) :
    edgeKL (biorthProb v ν) (doobKernel L ρ v) (doobKernel L_ref 1 v_ref) ≤
      Real.log C - Real.log ρ := by
  set pi := biorthProb v ν
  set P := doobKernel L ρ v
  set P_ref := doobKernel L_ref 1 v_ref
  have hRef_pos : ∀ i j, 0 < P_ref i j := doobKernel_pos hLref one_pos hvref
  have hdv := doob_dv_reference_identity hL hRef_pos hρ hv hRv hLν hNorm
  have hrow := doobKernel_row_stochastic hρ hv hRv
  have hstat := biorthProb_stationary hρ hv hLν
  have hcob := stationary_coboundary_zero hrow hstat (fun i => Real.log (v_ref i))
  have hupper : ∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j * Real.log (L i j / P_ref i j) ≤
      Real.log C := by
    have hsplit : ∀ i j : Fin n,
        Real.log (L i j / P_ref i j) =
          Real.log (L i j / L_ref i j) - (Real.log (v_ref j) - Real.log (v_ref i)) := fun i j => by
      have hrat : L i j / P_ref i j = (L i j / L_ref i j) * (v_ref i / v_ref j) := by
        unfold P_ref doobKernel; field_simp [(hvref i).ne', (hvref j).ne', (hLref i j).ne']
      rw [hrat, Real.log_mul (div_pos (hL i j) (hLref i j)).ne' (div_pos (hvref i) (hvref j)).ne',
          Real.log_div (hvref i).ne' (hvref j).ne']
      ring
    have hsum : ∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j * Real.log (L i j / P_ref i j) =
        ∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j * Real.log (L i j / L_ref i j) := by
      have hrew : ∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j * Real.log (L i j / P_ref i j) =
          (∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j * Real.log (L i j / L_ref i j)) -
            ∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j * (Real.log (v_ref j) - Real.log (v_ref i)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [hsplit i j]; ring
      rw [hrew, hcob, sub_zero]
    rw [hsum]
    calc ∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j * Real.log (L i j / L_ref i j)
        ≤ ∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j * Real.log C :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left
                (Real.log_le_log (div_pos (hL i j) (hLref i j))
                  ((div_le_iff₀ (hLref i j)).mpr (hdom i j)))
                (mul_nonneg (biorthProb_pos hv hν i).le (doobKernel_pos hL hρ hv i j).le)
      _ = (∑ i : Fin n, ∑ j : Fin n, edgeMeas pi P i j) * Real.log C := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul ..).symm
      _ = Real.log C := by rw [edgeMeas_sum_one (show ∑ i, biorthProb v ν i = 1 from hNorm) hrow, one_mul]
  linarith

/-! ## 3. Part C: Explicit `3 × 3` Non-Reversible Twisted Cyclic Witness -/

/-- Base cyclic positive matrix `[[2, 3, 1], [1, 2, 3], [3, 1, 2]]`. -/
def twistedL0 : Fin 3 → Fin 3 → ℝ :=
  ![![2, 3, 1], ![1, 2, 3], ![3, 1, 2]]

/-- Diagonal twist `d = (1, 2, 3)`. -/
def twistedD : Fin 3 → ℝ :=
  ![1, 2, 3]

/-- Twisted positive kernel `L = diag(d)⁻¹ L₀ diag(d)`. -/
def twistedL (i j : Fin 3) : ℝ :=
  twistedL0 i j * twistedD j / twistedD i

/-- Right Perron eigenvector `v = (1, 1/2, 1/3)` with `ρ = 6`. -/
def twistedV (i : Fin 3) : ℝ :=
  1 / twistedD i

/-- Left Perron eigenvector `ν = (1/3, 2/3, 1)` with `ρ = 6`. -/
def twistedNu (i : Fin 3) : ℝ :=
  twistedD i / 3

/-- **`twisted_witness_doob_and_ep`:** Exact non-vacuity witness for Part A (`3 × 3`, `ρ = 6`,
`pi = (1/3, 1/3, 1/3)`, `S = (11, 7, 11/3)`, and `EP = (1/3) * log 3 > 0`). -/
theorem twisted_witness_doob_and_ep :
    (∀ i j, 0 < twistedL i j) ∧
    (∀ i, ∑ j : Fin 3, twistedL i j * twistedV j = 6 * twistedV i) ∧
    (∀ j, ∑ i : Fin 3, twistedNu i * twistedL i j = 6 * twistedNu j) ∧
    (∑ i : Fin 3, twistedNu i * twistedV i = 1) ∧
    (∀ i, biorthProb twistedV twistedNu i = 1 / 3) ∧
    (∑ j : Fin 3, twistedL 0 j = 11 ∧
      ∑ j : Fin 3, twistedL 1 j = 7 ∧
      ∑ j : Fin 3, twistedL 2 j = 11 / 3) ∧
    Real.log 6 =
      ksEntropy (biorthProb twistedV twistedNu) (doobKernel twistedL 6 twistedV) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          edgeMeas (biorthProb twistedV twistedNu) (doobKernel twistedL 6 twistedV) i j *
            Real.log (twistedL i j) ∧
    entropyProd (biorthProb twistedV twistedNu) (doobKernel twistedL 6 twistedV) =
      Real.log 3 / 3 ∧
    0 < entropyProd (biorthProb twistedV twistedNu) (doobKernel twistedL 6 twistedV) := by
  have hL_pos : ∀ i j : Fin 3, 0 < twistedL i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [twistedL, twistedL0, twistedD]
  have hv_pos : ∀ i : Fin 3, 0 < twistedV i := by
    intro i; fin_cases i <;> norm_num [twistedV, twistedD]
  have hν_pos : ∀ i : Fin 3, 0 < twistedNu i := by
    intro i; fin_cases i <;> norm_num [twistedNu, twistedD]
  have hRv : ∀ i : Fin 3, ∑ j : Fin 3, twistedL i j * twistedV j = 6 * twistedV i := by
    intro i; fin_cases i <;>
      simp [Fin.sum_univ_three, twistedL, twistedL0, twistedD, twistedV] <;> norm_num
  have hLν : ∀ j : Fin 3, ∑ i : Fin 3, twistedNu i * twistedL i j = 6 * twistedNu j := by
    intro j; fin_cases j <;>
      simp [Fin.sum_univ_three, twistedL, twistedL0, twistedD, twistedNu] <;> norm_num
  have hNorm : ∑ i : Fin 3, twistedNu i * twistedV i = 1 := by
    simp [Fin.sum_univ_three, twistedNu, twistedV, twistedD]; norm_num
  have hpi_eq : ∀ i : Fin 3, biorthProb twistedV twistedNu i = 1 / 3 := by
    intro i; fin_cases i <;> norm_num [biorthProb, twistedV, twistedNu, twistedD]
  have hS0 : ∑ j : Fin 3, twistedL 0 j = 11 := by
    simp [Fin.sum_univ_three, twistedL, twistedL0, twistedD]; norm_num
  have hS1 : ∑ j : Fin 3, twistedL 1 j = 7 := by
    simp [Fin.sum_univ_three, twistedL, twistedL0, twistedD]; norm_num
  have hS2 : ∑ j : Fin 3, twistedL 2 j = 11 / 3 := by
    simp [Fin.sum_univ_three, twistedL, twistedL0, twistedD]; norm_num
  have hgibbs := doob_gibbs_ks_identity hL_pos (by norm_num) hv_pos hRv hLν hNorm
  have hep_id := (doob_entropy_production_coboundary_free hL_pos (by norm_num) hv_pos hν_pos
    hRv hLν).1
  have hep_val : entropyProd (biorthProb twistedV twistedNu) (doobKernel twistedL 6 twistedV) =
      Real.log 3 / 3 := by
    rw [hep_id]
    have hsum_log : Real.log (12 : ℝ) + Real.log (27 / 4) - Real.log 3 = 3 * Real.log 3 := by
      rw [← Real.log_mul (by norm_num) (by norm_num),
          ← Real.log_div (by norm_num) (by norm_num),
          show (12 : ℝ) * (27 / 4) / 3 = (3 : ℝ) ^ 3 by norm_num, Real.log_pow]
      ring
    simp [Fin.sum_univ_three, edgeMeas, biorthProb, doobKernel, twistedL, twistedL0, twistedD,
      twistedV, twistedNu]
    norm_num
    rw [show Real.log (1 / 12 : ℝ) = - Real.log 12 by rw [one_div, Real.log_inv],
        show Real.log (4 / 27 : ℝ) = - Real.log (27 / 4) by rw [← Real.log_inv, inv_div]]
    linarith [hsum_log]
  exact ⟨hL_pos, hRv, hLν, hNorm, hpi_eq, ⟨hS0, hS1, hS2⟩, hgibbs, hep_val, by
    rw [hep_val]; exact div_pos (Real.log_pos (by norm_num)) (by norm_num)⟩

end

end CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumBase

-- APAF Bioinformatics | KrasikovDoobDVKSAndModP2RowSumBase.lean | Approved | 2026-12-27
