/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Hellmann-Feynman, Green-Kubo, Poisson-Martingale, & Odometer Conservation (`SB #672`)

Unconditional, non-closing Side-A structural bundle (`collatz_conjecture_closed = false`).
Does **not** prove `Q1` (`rho_*(3, 1) = 1`) or close the Collatz conjecture. Zero legacy hub
imports (`TwoSwapCycles`, `NoChristoffelCycles`, `ChristoffelCycles`), zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides. Covers odd primes `p ≥ 3`,
levels `B ≥ 1` / `k ≥ 1`, and `α > 0`:
1. Hellmann-Feynman first derivatives of `log R_σ(α)` and `log ρ_σ(α)`.
2. Green-Kubo & Kipnis-Varadhan Poisson-martingale variance identity for `d²/dα² log R_σ(α)`.
3. Exact Haar conservation `E_Haar[L_{p, α}^{(k)} 1] = 1` of the rank-1 odometer operator.
4. Exact `ord_p(2)`-periodic residue decomposition of 1-step Doob mass `P_Doob(k = m)`.
5. Exact mod-`p^k` finite wrapping identity and finite-`k` overshoot guardrail.
-/

namespace CollatzAnalytic.BellmanHellmannFeynmanGreenKubo
noncomputable section
open scoped BigOperators Classical Topology
open Filter Real

/-- Explicit non-closing status indicator for `SB #672`. -/
def collatz_conjecture_closed : Bool := false

/-! ## 1. Core Definitions -/

/-- Residues in `{0, ..., p^B - 1}` coprime to `p`. -/
def coprimeModP (p B : ℕ) : Finset ℕ := (Finset.range (p ^ B)).filter (fun u => u % p ≠ 0)
/-- Multiplicative inverse of `2` modulo `p^k` for odd `p`. -/
def inv2Mod (p k : ℕ) : ℕ := (p ^ k + 1) / 2
/-- Lifted odd-branch destination `((p * w + c) * 2⁻¹) mod p^k`. -/
def oddChildDest (p : ℕ) (c : ℤ) (k w : ℕ) : ℕ := (((p : ℤ) * (w : ℤ) + c) * (inv2Mod p k : ℤ) % ((p ^ k : ℕ) : ℤ)).toNat
/-- Real transition indicator `1_{dest(w) = 2^m σ(u) mod p^{B+1}}`. -/
def branchInd (p : ℕ) (c : ℤ) (B : ℕ) (σ : ℕ → ℕ) (u w m : ℕ) : ℝ := if oddChildDest p c (B + 1) w = (2 ^ m * σ u) % p ^ (B + 1) then 1 else 0
/-- Lift policy `σ : (ℤ / p^B ℤ)× → ℤ / p^{B+1} ℤ`. -/
def IsPolicyLift (p B : ℕ) (σ : ℕ → ℕ) : Prop := ∀ u ∈ coprimeModP p B, σ u < p ^ (B + 1) ∧ σ u % p ^ B = u
/-- Wrapped geometric branch weight `p^α 2^{-(1+m)α} / (1 - 2^{-Dα})`. -/
def branchWeight (p D m : ℕ) (α : ℝ) : ℝ := (p : ℝ) ^ α * (2 : ℝ) ^ (-((1 + m : ℕ) : ℝ) * α) / (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))
/-- Conditional mean `E[k | k ≡ m (mod D)]`. -/
def condMeanK (D m : ℕ) (α : ℝ) : ℝ := (m : ℝ) + (D : ℝ) * (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) / (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))
/-- Conditional variance `Var(k | k ≡ m (mod D))`. -/
def condVarK (D : ℕ) (α : ℝ) : ℝ := (D : ℝ) ^ 2 * (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) / (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α)) ^ 2
/-- Kirchhoff normalising eigenvalue `λ_p(α) = p^α / (2^α - 1)`. -/
def kirchhoffLam (p : ℕ) (α : ℝ) : ℝ := (p : ℝ) ^ α / ((2 : ℝ) ^ α - 1)
/-- Fixed-policy Bellman transfer matrix `M_σ(α)_{u, w}`. -/
def bellmanPolicyMatrix (p : ℕ) (c : ℤ) (B D : ℕ) (σ : ℕ → ℕ) (α : ℝ) (u w : ℕ) : ℝ := ∑ m ∈ Finset.range D, branchInd p c B σ u w m * branchWeight p D m α
/-- Exact `α`-derivative of `bellmanPolicyMatrix`. -/
def bellmanPolicyMatrixDeriv (p : ℕ) (c : ℤ) (B D : ℕ) (σ : ℕ → ℕ) (α : ℝ) (u w : ℕ) : ℝ := ∑ m ∈ Finset.range D, branchInd p c B σ u w m * (branchWeight p D m α * (Real.log p - (1 + condMeanK D m α) * Real.log 2))
/-- Joint stationary Doob probability weight on `(u, w, m)`. -/
def doobBranchProb (p : ℕ) (c : ℤ) (B D : ℕ) (σ : ℕ → ℕ) (ν v : ℕ → ℝ) (R α : ℝ) (u w m : ℕ) : ℝ := branchInd p c B σ u w m * (ν u * branchWeight p D m α * v w / R)
/-- Doob-transformed Markov kernel `P_Doob(u, w) = M_σ(α)_{u, w} v(w) / (R v(u))`. -/
def doobMarkov (p : ℕ) (c : ℤ) (B D : ℕ) (σ : ℕ → ℕ) (v : ℕ → ℝ) (R α : ℝ) (u w : ℕ) : ℝ := bellmanPolicyMatrix p c B D σ α u w * v w / (R * v u)
/-- Finite Markov operator action on `s`. -/
def markovApply (s : Finset ℕ) (P : ℕ → ℕ → ℝ) (f : ℕ → ℝ) (u : ℕ) : ℝ := ∑ w ∈ s, P u w * f w
/-- `j`-fold iterate `P^j f` on `s`. -/
def markovPow (s : Finset ℕ) (P : ℕ → ℕ → ℝ) : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, f => f | j + 1, f => markovApply s P (markovPow s P j f)
/-- Conditional mean `m₁(u) = E_Doob[k₀ | U₀ = u]`. -/
def doobCondMean1 (p : ℕ) (c : ℤ) (B D : ℕ) (σ : ℕ → ℕ) (v : ℕ → ℝ) (R α : ℝ) (u : ℕ) : ℝ := (R * v u)⁻¹ * ∑ w ∈ coprimeModP p B, ∑ m ∈ Finset.range D, branchInd p c B σ u w m * (branchWeight p D m α * v w * condMeanK D m α)
/-- Stationary mean `μ_k = E_{Doob, σ}[k₀]`. -/
def doobMeanK (p : ℕ) (c : ℤ) (B D : ℕ) (σ : ℕ → ℕ) (ν v : ℕ → ℝ) (R α : ℝ) : ℝ := ∑ u ∈ coprimeModP p B, ∑ w ∈ coprimeModP p B, ∑ m ∈ Finset.range D, doobBranchProb p c B D σ ν v R α u w m * condMeanK D m α
/-- Exact 1-step variance `Var_π(k₀)` via the law of total variance. -/
def doobVarK (p : ℕ) (c : ℤ) (B D : ℕ) (σ : ℕ → ℕ) (ν v : ℕ → ℝ) (R α : ℝ) : ℝ := condVarK D α + ∑ u ∈ coprimeModP p B, ∑ w ∈ coprimeModP p B, ∑ m ∈ Finset.range D, doobBranchProb p c B D σ ν v R α u w m * (condMeanK D m α - doobMeanK p c B D σ ν v R α) ^ 2
/-- Cross-covariance `E_π[(k₀ - μ_k) g(U₁)]`. -/
def doobCrossCov (p : ℕ) (c : ℤ) (B D : ℕ) (σ : ℕ → ℕ) (ν v g : ℕ → ℝ) (R α : ℝ) : ℝ := ∑ u ∈ coprimeModP p B, ∑ w ∈ coprimeModP p B, ∑ m ∈ Finset.range D, doobBranchProb p c B D σ ν v R α u w m * (condMeanK D m α - doobMeanK p c B D σ ν v R α) * g w
/-- Kipnis-Varadhan martingale-difference variance `E_π[(k₀ - μ_k + g(U₁) - g(U₀))²]`. -/
def doobMartingaleVar (p : ℕ) (c : ℤ) (B D : ℕ) (σ : ℕ → ℕ) (ν v g : ℕ → ℝ) (R α : ℝ) : ℝ := condVarK D α + ∑ u ∈ coprimeModP p B, ∑ w ∈ coprimeModP p B, ∑ m ∈ Finset.range D, doobBranchProb p c B D σ ν v R α u w m * (condMeanK D m α - doobMeanK p c B D σ ν v R α + g w - g u) ^ 2
/-- Lag-`(j + 1)` autocovariance `Cov_π(k₀, k_{j+1})`. -/
def doobCovLagNext (p : ℕ) (c : ℤ) (B D : ℕ) (σ : ℕ → ℕ) (ν v : ℕ → ℝ) (R α : ℝ) (j : ℕ) : ℝ := doobCrossCov p c B D σ ν v (markovPow (coprimeModP p B) (doobMarkov p c B D σ v R α) j (fun u => doobCondMean1 p c B D σ v R α u - doobMeanK p c B D σ ν v R α)) R α
/-- Normalised positive Perron eigenpair of `bellmanPolicyMatrix` with `⟨ν, v⟩ = 1`. -/
structure IsPerronEigenpair (p : ℕ) (c : ℤ) (B D : ℕ) (σ : ℕ → ℕ) (α : ℝ) (ν v : ℕ → ℝ) (R : ℝ) : Prop where
  r_pos : 0 < R
  ν_pos : ∀ u ∈ coprimeModP p B, 0 < ν u
  v_pos : ∀ u ∈ coprimeModP p B, 0 < v u
  norm_eq : ∑ u ∈ coprimeModP p B, ν u * v u = 1
  right_eig : ∀ u ∈ coprimeModP p B, ∑ w ∈ coprimeModP p B, bellmanPolicyMatrix p c B D σ α u w * v w = R * v u
  left_eig : ∀ w ∈ coprimeModP p B, ∑ u ∈ coprimeModP p B, ν u * bellmanPolicyMatrix p c B D σ α u w = R * ν w
/-- Wrapped 1-step Doob probability mass `P_Doob(k ≡ m (mod D))`. -/
def doobMassWrap (p : ℕ) (c : ℤ) (B D : ℕ) (σ : ℕ → ℕ) (ν v : ℕ → ℝ) (R α : ℝ) (m : ℕ) : ℝ := (branchWeight p D m α / R) * ∑ u ∈ coprimeModP p B, ∑ w ∈ coprimeModP p B, branchInd p c B σ u w m * (ν u * v w)
/-- Unwrapped 1-step Doob probability mass `P_Doob(k = k₀)`. -/
def doobMassExact (p : ℕ) (c : ℤ) (B : ℕ) (σ : ℕ → ℕ) (ν v : ℕ → ℝ) (R α : ℝ) (k : ℕ) : ℝ := ((p : ℝ) ^ α * (2 : ℝ) ^ (-((1 + k : ℕ) : ℝ) * α) / R) * ∑ u ∈ coprimeModP p B, ∑ w ∈ coprimeModP p B, branchInd p c B σ u w k * (ν u * v w)
/-- Odometer generator `b = 2^(p - 1)`. -/
def odoBase (p : ℕ) : ℕ := 2 ^ (p - 1)
/-- Leading Hensel digit `κ_p = ((2^(p - 1) - 1) / p) % p`. -/
def odoKap (p : ℕ) : ℕ := ((odoBase p - 1) / p) % p
/-- Level-1 `p`-adic quotient `γ_p(v) = ((b^{v % p} - 1) / p) % p`. -/
def odoGamma1 (p v : ℕ) : ℕ := (((odoBase p) ^ (v % p) - 1) / p) % p
/-- Phase index `r₀(v) ∈ {1, ..., p - 1}` solving `2^{r₀} γ_p(v) ≡ 1 (mod p)`. -/
def odoR0 (p v : ℕ) : ℕ := if h : ∃ r₀ ∈ Finset.Icc 1 (p - 1), (2 ^ r₀ * odoGamma1 p v) % p = 1 then Classical.choose h else 1
/-- Rank-1 prefactor `c_{r₀}(p, α) = p (2^α - 1) 2^{-r₀ α}`. -/
def rank1Weight (p : ℕ) (α : ℝ) (r₀ : ℕ) : ℝ := (p : ℝ) * ((2 : ℝ) ^ α - 1) * (2 : ℝ) ^ (-((r₀ : ℕ) : ℝ) * α)
/-- Exact cyclic resolvent `((I - q S)⁻¹ src)(u)` on `ℤ / n ℤ`. -/
def cyclicResolvent (n : ℕ) (q : ℝ) (src : ℕ → ℝ) (u : ℕ) : ℝ := (1 - q ^ n)⁻¹ * ∑ m ∈ Finset.range n, q ^ m * src ((u + m) % n)
/-- Mod-`p^k` truncated rank-1 odometer transfer operator `L_{p, α}^{(k)}`. -/
def odoTruncStep (p : ℕ) (α : ℝ) (k : ℕ) (g : ℕ → ℕ) (f : ℕ → ℝ) (u : ℕ) : ℝ := cyclicResolvent (p ^ k) ((2 : ℝ) ^ (-((p - 1 : ℕ) : ℝ) * α)) (fun v => if v % p ≠ 0 then rank1Weight p α (odoR0 p v) * f (g v % p ^ k) else 0) u

private abbrev tsum3 (S : Finset ℕ) (D : ℕ) (F : ℕ → ℕ → ℕ → ℝ) : ℝ := ∑ u ∈ S, ∑ w ∈ S, ∑ m ∈ Finset.range D, F u w m
private lemma tsum3_congr {S : Finset ℕ} {D : ℕ} {F G : ℕ → ℕ → ℕ → ℝ} (h : ∀ u ∈ S, ∀ w ∈ S, ∀ m ∈ Finset.range D, F u w m = G u w m) : tsum3 S D F = tsum3 S D G :=
  Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun w hw => Finset.sum_congr rfl fun m hm => h u hu w hw m hm
private lemma tsum3_add {S : Finset ℕ} {D : ℕ} (F G : ℕ → ℕ → ℕ → ℝ) : tsum3 S D (fun u w m => F u w m + G u w m) = tsum3 S D F + tsum3 S D G := by simp only [tsum3, Finset.sum_add_distrib]
private lemma tsum3_sub {S : Finset ℕ} {D : ℕ} (F G : ℕ → ℕ → ℕ → ℝ) : tsum3 S D (fun u w m => F u w m - G u w m) = tsum3 S D F - tsum3 S D G := by simp only [tsum3, Finset.sum_sub_distrib]
private lemma tsum3_mul_left {S : Finset ℕ} {D : ℕ} (a : ℝ) (F : ℕ → ℕ → ℕ → ℝ) : a * tsum3 S D F = tsum3 S D (fun u w m => a * F u w m) := by simp only [tsum3, Finset.mul_sum]
private lemma tsum3_mul_right {S : Finset ℕ} {D : ℕ} (F : ℕ → ℕ → ℕ → ℝ) (a : ℝ) : tsum3 S D F * a = tsum3 S D (fun u w m => F u w m * a) := by simp only [tsum3, Finset.sum_mul]
private lemma tsum3_hasDerivAt {S : Finset ℕ} {D : ℕ} {F : ℝ → ℕ → ℕ → ℕ → ℝ} {F' : ℕ → ℕ → ℕ → ℝ} {α : ℝ}
    (h : ∀ u ∈ S, ∀ w ∈ S, ∀ m ∈ Finset.range D, HasDerivAt (fun x => F x u w m) (F' u w m) α) : HasDerivAt (fun x => tsum3 S D (F x)) (tsum3 S D F') α :=
  HasDerivAt.fun_sum fun u hu => HasDerivAt.fun_sum fun w hw => HasDerivAt.fun_sum fun m hm => h u hu w hw m hm

/-! ## 2. Geometric Branch Calculus & Exact `tsum` Moments -/

private lemma two_rpow_neg_lt_one {D : ℕ} {α : ℝ} (hD : 1 ≤ D) (hα : 0 < α) : (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by have : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega); nlinarith)
private lemma hasDerivAt_rpow_lin {a : ℝ} (ha : 0 < a) (c α : ℝ) : HasDerivAt (fun x => a ^ (c * x)) (a ^ (c * α) * (c * Real.log a)) α := by
  have h := ((hasDerivAt_id α).const_mul c).const_rpow (a := a) ha; simp only [id_eq] at h; exact h.congr_deriv (by ring)

lemma hasDerivAt_branchWeight {p D m : ℕ} {α : ℝ} (hp : 0 < p) (hD : 1 ≤ D) (hα : 0 < α) :
    HasDerivAt (branchWeight p D m) (branchWeight p D m α * (Real.log p - (1 + condMeanK D m α) * Real.log 2)) α := by
  set q := (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α); have hden : 0 < 1 - q := sub_pos.mpr (two_rpow_neg_lt_one hD hα)
  have h1 : HasDerivAt (fun x => (p : ℝ) ^ x) ((p : ℝ) ^ α * Real.log p) α := by simpa [one_mul] using hasDerivAt_rpow_lin (Nat.cast_pos.mpr hp) 1 α
  have h3 : HasDerivAt (fun x => 1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * x)) (q * ((D : ℝ) * Real.log 2)) α := ((hasDerivAt_rpow_lin (by norm_num : (0 : ℝ) < 2) (-(D : ℝ)) α).const_sub 1).congr_deriv (by dsimp [q]; ring)
  refine ((h1.mul (hasDerivAt_rpow_lin (by norm_num : (0 : ℝ) < 2) (-((1 + m : ℕ) : ℝ)) α)).div h3 hden.ne').congr_deriv ?_
  dsimp only [Pi.mul_apply]; unfold branchWeight condMeanK; set w := (p : ℝ) ^ α * (2 : ℝ) ^ (-((1 + m : ℕ) : ℝ) * α)
  have h1m : ((1 + m : ℕ) : ℝ) = 1 + (m : ℝ) := by push_cast; ring
  have hqeq : (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) = q := rfl
  rw [hqeq, show (p : ℝ) ^ α * Real.log p * (2 : ℝ) ^ (-((1 + m : ℕ) : ℝ) * α) + (p : ℝ) ^ α * ((2 : ℝ) ^ (-((1 + m : ℕ) : ℝ) * α) * (-((1 + m : ℕ) : ℝ) * Real.log 2)) =
    w * (Real.log p - (1 + (m : ℝ)) * Real.log 2) by dsimp [w]; rw [h1m]; ring]; field_simp [hden.ne']; ring

lemma hasDerivAt_condMeanK {D m : ℕ} {α : ℝ} (hD : 1 ≤ D) (hα : 0 < α) : HasDerivAt (condMeanK D m) (-(Real.log 2) * condVarK D α) α := by
  set q := (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α); have hden : 0 < 1 - q := sub_pos.mpr (two_rpow_neg_lt_one hD hα)
  have hq := hasDerivAt_rpow_lin (by norm_num : (0 : ℝ) < 2) (-(D : ℝ)) α
  refine (((hq.const_mul (D : ℝ)).div (hq.const_sub 1) hden.ne').const_add (m : ℝ)).congr_deriv ?_
  unfold condVarK; change _ = -(Real.log 2) * ((D : ℝ) ^ 2 * q / (1 - q) ^ 2); dsimp [q]; field_simp [hden.ne']; ring

lemma hasDerivAt_log_kirchhoffLam {p : ℕ} {α : ℝ} (hp : 0 < p) (hα : 0 < α) :
    HasDerivAt (fun x => Real.log (kirchhoffLam p x)) (Real.log p - (1 + 1 / ((2 : ℝ) ^ α - 1)) * Real.log 2) α := by
  have h2gt : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα; have hp_pos : (0 : ℝ) < (p : ℝ) ^ α := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp) α
  have h1 : HasDerivAt (fun x => (p : ℝ) ^ x) ((p : ℝ) ^ α * Real.log p) α := by simpa [one_mul] using hasDerivAt_rpow_lin (Nat.cast_pos.mpr hp) 1 α
  have h2 : HasDerivAt (fun x => (2 : ℝ) ^ x - 1) ((2 : ℝ) ^ α * Real.log 2) α := by simpa [one_mul] using (hasDerivAt_rpow_lin (by norm_num : (0 : ℝ) < 2) 1 α).sub_const 1
  refine ((h1.div h2 (sub_pos.mpr h2gt).ne').log (div_pos hp_pos (sub_pos.mpr h2gt)).ne').congr_deriv ?_
  dsimp only [Pi.div_apply]; field_simp [hp_pos.ne', (sub_pos.mpr h2gt).ne']; ring

/-- Exact `tsum` identification of `condMeanK` with `E[m + D T]` (`T ~ Geom(1 - 2^{-Dα})`). -/
lemma hasSum_condMeanK {D m : ℕ} {α : ℝ} (hD : 1 ≤ D) (hα : 0 < α) :
    let qD := (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α); HasSum (fun t : ℕ => ((m + t * D : ℕ) : ℝ) * (1 - qD) * qD ^ t) (condMeanK D m α) := by
  intro qD; have hqp : 0 < qD := Real.rpow_pos_of_pos (by norm_num) _; have hql := two_rpow_neg_lt_one hD hα; have hden : 1 - qD ≠ 0 := (sub_pos.mpr hql).ne'
  have h := ((hasSum_geometric_of_lt_one hqp.le hql).mul_left ((m : ℝ) * (1 - qD))).add ((hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hqp.le])).mul_left ((D : ℝ) * (1 - qD)))
  have hval : (m : ℝ) * (1 - qD) * (1 - qD)⁻¹ + (D : ℝ) * (1 - qD) * (qD / (1 - qD) ^ 2) = condMeanK D m α := by unfold condMeanK; change _ = (m : ℝ) + (D : ℝ) * qD / (1 - qD); field_simp [hden]
  rw [← hval]; exact h.congr_fun fun t => by push_cast; ring

/-- Exact `tsum` identification of `condVarK` with `Var(m + D T)` (`T ~ Geom(1 - 2^{-Dα})`). -/
lemma hasSum_condVarK_centred {D m : ℕ} {α μ : ℝ} (hD : 1 ≤ D) (hα : 0 < α) :
    let qD := (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α); HasSum (fun t : ℕ => (((m + t * D : ℕ) : ℝ) - μ) ^ 2 * (1 - qD) * qD ^ t) (condVarK D α + (condMeanK D m α - μ) ^ 2) := by
  intro qD; have hqp : 0 < qD := Real.rpow_pos_of_pos (by norm_num) _; have hql := two_rpow_neg_lt_one hD hα
  have hden : 1 - qD ≠ 0 := (sub_pos.mpr hql).ne'; have hqn : ‖qD‖ < 1 := by rwa [Real.norm_of_nonneg hqp.le]
  have h2_shift : HasSum (fun t : ℕ => ((t + 2 : ℕ) : ℝ) * ((t + 2 : ℕ) - 1 : ℝ) * qD ^ (t + 2)) (2 * qD ^ 2 * (1 / (1 - qD) ^ 3)) :=
    ((hasSum_choose_mul_geometric_of_norm_lt_one 2 hqn).mul_left (2 * qD ^ 2)).congr_fun fun t => by
      have hm : 2 * Nat.choose (t + 2) 2 = (t + 2) * (t + 1) := by
        have := Nat.div_mul_cancel (Nat.even_mul_pred_self (t + 2)).two_dvd; rw [← Nat.choose_two_right (t + 2), show t + 2 - 1 = t + 1 by omega] at this; linarith
      have hc : (2 : ℝ) * (Nat.choose (t + 2) 2 : ℝ) = ((t : ℝ) + 2) * ((t : ℝ) + 1) := by exact_mod_cast hm
      rw [pow_add qD t 2]; push_cast; linear_combination -(qD ^ t * qD ^ 2) * hc
  have h2_base : HasSum (fun t : ℕ => (t : ℝ) * ((t : ℝ) - 1) * qD ^ t) (2 * qD ^ 2 * (1 / (1 - qD) ^ 3)) := by rw [← hasSum_nat_add_iff' 2]; simpa [Finset.sum_range_succ] using h2_shift
  have h := (((hasSum_geometric_of_lt_one hqp.le hql).mul_left (((m : ℝ) - μ) ^ 2 * (1 - qD))).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one hqn).mul_left ((2 * ((m : ℝ) - μ) * (D : ℝ) + (D : ℝ) ^ 2) * (1 - qD)))).add (h2_base.mul_left ((D : ℝ) ^ 2 * (1 - qD)))
  have hval : ((m : ℝ) - μ) ^ 2 * (1 - qD) * (1 - qD)⁻¹ + (2 * ((m : ℝ) - μ) * (D : ℝ) + (D : ℝ) ^ 2) * (1 - qD) * (qD / (1 - qD) ^ 2) +
      (D : ℝ) ^ 2 * (1 - qD) * (2 * qD ^ 2 * (1 / (1 - qD) ^ 3)) = condVarK D α + (condMeanK D m α - μ) ^ 2 := by
    unfold condVarK condMeanK; change _ = (D : ℝ) ^ 2 * qD / (1 - qD) ^ 2 + ((m : ℝ) + (D : ℝ) * qD / (1 - qD) - μ) ^ 2; field_simp [hden]; ring
  rw [← hval]; exact h.congr_fun fun t => by push_cast; ring

/-! ## 3. Shared Doob Identities & Theorem 1: Hellmann-Feynman (`DE-0431`) -/

private lemma hasDerivAt_policyMatrix {p B D : ℕ} {c : ℤ} {σ : ℕ → ℕ} {α : ℝ} (hp : 0 < p) (hD : 1 ≤ D) (hα : 0 < α) (u w : ℕ) :
    HasDerivAt (fun x => bellmanPolicyMatrix p c B D σ x u w) (bellmanPolicyMatrixDeriv p c B D σ α u w) α :=
  HasDerivAt.fun_sum fun m _ => (hasDerivAt_branchWeight hp hD hα).const_mul (branchInd p c B σ u w m)
private lemma doob_sum_m_eq_P {p B D : ℕ} {c : ℤ} {σ : ℕ → ℕ} {α R : ℝ} {ν v : ℕ → ℝ} (heig : IsPerronEigenpair p c B D σ α ν v R) {u : ℕ} (hu : u ∈ coprimeModP p B) (w : ℕ) :
    ∑ m ∈ Finset.range D, doobBranchProb p c B D σ ν v R α u w m = ν u * v u * doobMarkov p c B D σ v R α u w := by
  unfold doobBranchProb doobMarkov bellmanPolicyMatrix; rw [Finset.sum_mul, Finset.sum_div, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by field_simp [heig.r_pos.ne', (heig.v_pos u hu).ne']
private lemma doob_sum_wm_eq_pi {p B D : ℕ} {c : ℤ} {σ : ℕ → ℕ} {α R : ℝ} {ν v : ℕ → ℝ} (heig : IsPerronEigenpair p c B D σ α ν v R) {u : ℕ} (hu : u ∈ coprimeModP p B) :
    ∑ w ∈ coprimeModP p B, ∑ m ∈ Finset.range D, doobBranchProb p c B D σ ν v R α u w m = ν u * v u := by
  rw [Finset.sum_congr rfl fun w _ => doob_sum_m_eq_P heig hu w, ← Finset.mul_sum]; unfold doobMarkov; rw [← Finset.sum_div, heig.right_eig u hu]; field_simp [heig.r_pos.ne', (heig.v_pos u hu).ne']
private lemma doob_sum_um_eq_pi {p B D : ℕ} {c : ℤ} {σ : ℕ → ℕ} {α R : ℝ} {ν v : ℕ → ℝ} (heig : IsPerronEigenpair p c B D σ α ν v R) {w : ℕ} (hw : w ∈ coprimeModP p B) :
    ∑ u ∈ coprimeModP p B, ∑ m ∈ Finset.range D, doobBranchProb p c B D σ ν v R α u w m = ν w * v w := by
  calc _ = (∑ u ∈ coprimeModP p B, ν u * bellmanPolicyMatrix p c B D σ α u w) * v w / R := by
        rw [Finset.sum_mul, Finset.sum_div]; exact Finset.sum_congr rfl fun u _ => by unfold doobBranchProb bellmanPolicyMatrix; rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ν w * v w := by rw [heig.left_eig w hw]; field_simp [heig.r_pos.ne']
lemma doobBranchProb_sum_eq_one {p B D : ℕ} {c : ℤ} {σ : ℕ → ℕ} {α R : ℝ} {ν v : ℕ → ℝ} (heig : IsPerronEigenpair p c B D σ α ν v R) :
    tsum3 (coprimeModP p B) D (doobBranchProb p c B D σ ν v R α) = 1 := by rw [tsum3, Finset.sum_congr rfl fun u hu => doob_sum_wm_eq_pi heig hu, heig.norm_eq]
private lemma doob_sum_wm_condMean_eq {p B D : ℕ} {c : ℤ} {σ : ℕ → ℕ} {α R : ℝ} {ν v : ℕ → ℝ} (heig : IsPerronEigenpair p c B D σ α ν v R) {u : ℕ} (hu : u ∈ coprimeModP p B) :
    ∑ w ∈ coprimeModP p B, ∑ m ∈ Finset.range D, doobBranchProb p c B D σ ν v R α u w m * condMeanK D m α = ν u * v u * doobCondMean1 p c B D σ v R α u := by
  unfold doobBranchProb doobCondMean1
  rw [show ν u * v u * ((R * v u)⁻¹ * ∑ w ∈ coprimeModP p B, ∑ m ∈ Finset.range D, branchInd p c B σ u w m * (branchWeight p D m α * v w * condMeanK D m α)) =
    (ν u / R) * ∑ w ∈ coprimeModP p B, ∑ m ∈ Finset.range D, branchInd p c B σ u w m * (branchWeight p D m α * v w * condMeanK D m α) by field_simp [heig.r_pos.ne', (heig.v_pos u hu).ne'], Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
private lemma policyMatrixDeriv_mul_v {p B D : ℕ} {c : ℤ} {σ : ℕ → ℕ} {α R : ℝ} {ν v : ℕ → ℝ} (heig : IsPerronEigenpair p c B D σ α ν v R) {u : ℕ} (hu : u ∈ coprimeModP p B) :
    ∑ w ∈ coprimeModP p B, bellmanPolicyMatrixDeriv p c B D σ α u w * v w = R * v u * (Real.log p - (1 + doobCondMean1 p c B D σ v R α u) * Real.log 2) := by
  have h1 : ∑ w ∈ coprimeModP p B, ∑ m ∈ Finset.range D, branchInd p c B σ u w m * (branchWeight p D m α * v w) = R * v u := by
    rw [← heig.right_eig u hu]; exact Finset.sum_congr rfl fun _ _ => by unfold bellmanPolicyMatrix; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ w ∈ coprimeModP p B, ∑ m ∈ Finset.range D, branchInd p c B σ u w m * (branchWeight p D m α * v w * condMeanK D m α) = R * v u * doobCondMean1 p c B D σ v R α u := by
    unfold doobCondMean1; field_simp [heig.r_pos.ne', (heig.v_pos u hu).ne']
  unfold bellmanPolicyMatrixDeriv
  calc _ = (Real.log p - Real.log 2) * (∑ w ∈ coprimeModP p B, ∑ m ∈ Finset.range D, branchInd p c B σ u w m * (branchWeight p D m α * v w)) -
        Real.log 2 * (∑ w ∈ coprimeModP p B, ∑ m ∈ Finset.range D, branchInd p c B σ u w m * (branchWeight p D m α * v w * condMeanK D m α)) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [h1, h2]; ring
private lemma sum_left_M_v {S : Finset ℕ} {M : ℕ → ℕ → ℝ} {a v : ℕ → ℝ} {R : ℝ} (hr : ∀ u ∈ S, ∑ w ∈ S, M u w * v w = R * v u) :
    ∑ u ∈ S, ∑ w ∈ S, a u * M u w * v w = R * ∑ u ∈ S, a u * v u := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu => ?_
  rw [show ∑ w ∈ S, a u * M u w * v w = a u * ∑ w ∈ S, M u w * v w by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, hr u hu]; ring

/-- **Theorem 1 (`hellmann_feynman_first_deriv`):** Policy-fixed Hellmann-Feynman first derivatives of `log R_σ(α)` and `log ρ_σ(α)`. -/
theorem hellmann_feynman_first_deriv {p B D : ℕ} {c : ℤ} {σ : ℕ → ℕ} {α : ℝ} {ν v : ℝ → ℕ → ℝ} {R : ℝ → ℝ} {ν' v' : ℕ → ℝ} {R' : ℝ}
    (hp : p.Prime) (hD : 1 ≤ D) (hα : 0 < α) (heig_ev : ∀ᶠ x in 𝓝 α, IsPerronEigenpair p c B D σ x (ν x) (v x) (R x))
    (hν_d : ∀ u ∈ coprimeModP p B, HasDerivAt (fun x => ν x u) (ν' u) α)
    (hv_d : ∀ u ∈ coprimeModP p B, HasDerivAt (fun x => v x u) (v' u) α) (hR_d : HasDerivAt R R' α) :
    HasDerivAt (fun x => Real.log (R x)) (Real.log p - (1 + doobMeanK p c B D σ (ν α) (v α) (R α) α) * Real.log 2) α ∧
    HasDerivAt (fun x => Real.log (R x / kirchhoffLam p x)) (-(doobMeanK p c B D σ (ν α) (v α) (R α) α - 1 / ((2 : ℝ) ^ α - 1)) * Real.log 2) α := by
  set S := coprimeModP p B; have heig := heig_ev.self_of_nhds
  have hnorm_d : ∑ u ∈ S, (ν' u * v α u + ν α u * v' u) = 0 := ((HasDerivAt.fun_sum fun u hu => (hν_d u hu).mul (hv_d u hu)).congr_of_eventuallyEq (heig_ev.mono fun _ hx => hx.norm_eq.symm)).unique (hasDerivAt_const α 1)
  have hbilin_d : HasDerivAt (fun x => ∑ u ∈ S, ∑ w ∈ S, ν x u * bellmanPolicyMatrix p c B D σ x u w * v x w)
      (∑ u ∈ S, ∑ w ∈ S, ((ν' u * bellmanPolicyMatrix p c B D σ α u w + ν α u * bellmanPolicyMatrixDeriv p c B D σ α u w) * v α w + ν α u * bellmanPolicyMatrix p c B D σ α u w * v' w)) α :=
    HasDerivAt.fun_sum fun u hu => HasDerivAt.fun_sum fun w hw => ((hν_d u hu).mul (hasDerivAt_policyMatrix hp.pos hD hα u w)).mul (hv_d w hw)
  have hR'_raw := (hbilin_d.congr_of_eventuallyEq (heig_ev.mono fun x hx => by dsimp only; rw [sum_left_M_v hx.right_eig, hx.norm_eq, mul_one])).unique hR_d
  have hν_t := sum_left_M_v (a := ν') heig.right_eig
  have hv_t : ∑ u ∈ S, ∑ w ∈ S, ν α u * bellmanPolicyMatrix p c B D σ α u w * v' w = R α * ∑ w ∈ S, ν α w * v' w := by
    rw [Finset.sum_comm, Finset.mul_sum]; exact Finset.sum_congr rfl fun w hw => by rw [← Finset.sum_mul, heig.left_eig w hw]; ring
  have hM'_t : ∑ u ∈ S, ∑ w ∈ S, ν α u * bellmanPolicyMatrixDeriv p c B D σ α u w * v α w = R α * (Real.log p - (1 + doobMeanK p c B D σ (ν α) (v α) (R α) α) * Real.log 2) := by
    rw [show ∑ u ∈ S, ∑ w ∈ S, ν α u * bellmanPolicyMatrixDeriv p c B D σ α u w * v α w = R α * ∑ u ∈ S, ν α u * v α u * (Real.log p - (1 + doobCondMean1 p c B D σ (v α) (R α) α u) * Real.log 2) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu => ?_
      rw [show ∑ w ∈ S, ν α u * bellmanPolicyMatrixDeriv p c B D σ α u w * v α w = ν α u * ∑ w ∈ S, bellmanPolicyMatrixDeriv p c B D σ α u w * v α w by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, policyMatrixDeriv_mul_v heig hu]; ring]; congr 1
    have hmu : ∑ u ∈ S, ν α u * v α u * doobCondMean1 p c B D σ (v α) (R α) α u = doobMeanK p c B D σ (ν α) (v α) (R α) α := Finset.sum_congr rfl fun u hu => (doob_sum_wm_condMean_eq heig hu).symm
    calc _ = (Real.log p - Real.log 2) * (∑ u ∈ S, ν α u * v α u) - Real.log 2 * (∑ u ∈ S, ν α u * v α u * doobCondMean1 p c B D σ (v α) (R α) α u) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [heig.norm_eq, hmu]; ring
  have hR'_eq : R' = R α * (Real.log p - (1 + doobMeanK p c B D σ (ν α) (v α) (R α) α) * Real.log 2) := by
    have hsp : R' = R α * (∑ u ∈ S, (ν' u * v α u + ν α u * v' u)) + ∑ u ∈ S, ∑ w ∈ S, ν α u * bellmanPolicyMatrixDeriv p c B D σ α u w * v α w := by
      rw [← hR'_raw, Finset.sum_add_distrib, mul_add, ← hν_t, ← hv_t]; simp_rw [add_mul, Finset.sum_add_distrib]; ring
    rw [hnorm_d, mul_zero, zero_add, hM'_t] at hsp; exact hsp
  have hd_logR : HasDerivAt (fun x => Real.log (R x)) (Real.log p - (1 + doobMeanK p c B D σ (ν α) (v α) (R α) α) * Real.log 2) α := (show R' / R α = _ by rw [hR'_eq, mul_div_cancel_left₀ _ heig.r_pos.ne']) ▸ hR_d.log heig.r_pos.ne'
  refine ⟨hd_logR, ((hd_logR.sub (hasDerivAt_log_kirchhoffLam hp.pos hα)).congr_of_eventuallyEq ((heig_ev.and (Ioi_mem_nhds hα)).mono fun x ⟨hx, hxα⟩ => Real.log_div hx.r_pos.ne' (div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) x) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hxα))).ne')).congr_deriv (by ring)⟩

/-! ## 4. Theorem 2: Green-Kubo & Kipnis-Varadhan Poisson-Martingale Variance -/

/-- **Kipnis-Varadhan Martingale Variance Identity:** For `(I - P_Doob) g = m₁ - μ_k`, `E_π[(k₀ - μ_k + g(U₁) - g(U₀))²] = Var_π(k₀) + 2 E_π[(k₀ - μ_k) g(U₁)]`. -/
theorem kipnis_varadhan_martingale_variance_eq {p B D : ℕ} {c : ℤ} {σ : ℕ → ℕ} {α R : ℝ} {ν v g : ℕ → ℝ} (heig : IsPerronEigenpair p c B D σ α ν v R)
    (hpois : ∀ u ∈ coprimeModP p B, g u - markovApply (coprimeModP p B) (doobMarkov p c B D σ v R α) g u = doobCondMean1 p c B D σ v R α u - doobMeanK p c B D σ ν v R α) :
    doobMartingaleVar p c B D σ ν v g R α = doobVarK p c B D σ ν v R α + 2 * doobCrossCov p c B D σ ν v g R α := by
  set S := coprimeModP p B; set μ := doobMeanK p c B D σ ν v R α; set P := doobMarkov p c B D σ v R α; set br := doobBranchProb p c B D σ ν v R α
  have h1 : tsum3 S D (fun u w m => br u w m * g w ^ 2) = ∑ w ∈ S, ν w * v w * g w ^ 2 := by rw [tsum3, Finset.sum_comm]; exact Finset.sum_congr rfl fun w hw => by simp_rw [← Finset.sum_mul]; rw [doob_sum_um_eq_pi heig hw]
  have h2 : tsum3 S D (fun u w m => br u w m * g u ^ 2) = ∑ u ∈ S, ν u * v u * g u ^ 2 := Finset.sum_congr rfl fun u hu => by simp_rw [← Finset.sum_mul]; rw [doob_sum_wm_eq_pi heig hu]
  have h3 : tsum3 S D (fun u w m => br u w m * (g w * g u)) = ∑ u ∈ S, ν u * v u * g u * markovApply S P g u := Finset.sum_congr rfl fun u hu => by
    unfold markovApply; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_mul, doob_sum_m_eq_P heig hu _]; ring
  have hdiff : tsum3 S D (fun u w m => br u w m * (g w - g u) ^ 2) = 2 * ∑ u ∈ S, ν u * v u * g u * (doobCondMean1 p c B D σ v R α u - μ) := by
    have hex : tsum3 S D (fun u w m => br u w m * (g w - g u) ^ 2) = tsum3 S D (fun u w m => br u w m * g w ^ 2) + tsum3 S D (fun u w m => br u w m * g u ^ 2) - 2 * tsum3 S D (fun u w m => br u w m * (g w * g u)) := by
      rw [tsum3_mul_left, ← tsum3_add, ← tsum3_sub]; exact tsum3_congr fun _ _ _ _ _ _ => by ring
    rw [hex, h1, h2, h3, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun u hu => by rw [← hpois u hu]; ring
  have hcu : tsum3 S D (fun u w m => br u w m * (condMeanK D m α - μ) * g u) = ∑ u ∈ S, ν u * v u * g u * (doobCondMean1 p c B D σ v R α u - μ) := Finset.sum_congr rfl fun u hu => by
    simp_rw [← Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; rw [doob_sum_wm_eq_pi heig hu, doob_sum_wm_condMean_eq heig hu]; ring
  have hexp : tsum3 S D (fun u w m => br u w m * (condMeanK D m α - μ + g w - g u) ^ 2) = tsum3 S D (fun u w m => br u w m * (condMeanK D m α - μ) ^ 2) +
      2 * tsum3 S D (fun u w m => br u w m * (condMeanK D m α - μ) * g w) - 2 * tsum3 S D (fun u w m => br u w m * (condMeanK D m α - μ) * g u) + tsum3 S D (fun u w m => br u w m * (g w - g u) ^ 2) := by
    rw [tsum3_mul_left, tsum3_mul_left, ← tsum3_add, ← tsum3_sub, ← tsum3_add]; exact tsum3_congr fun _ _ _ _ _ _ => by ring
  unfold doobMartingaleVar doobVarK doobCrossCov; linarith [hexp, hdiff, hcu]

/-- Exact finite-lag Green-Kubo telescoping identity for any `N : ℕ`. -/
theorem green_kubo_finite_lag_telescope {p B D : ℕ} {c : ℤ} {σ : ℕ → ℕ} {α R : ℝ} {ν v g : ℕ → ℝ} (heig : IsPerronEigenpair p c B D σ α ν v R)
    (hpois : ∀ u ∈ coprimeModP p B, g u - markovApply (coprimeModP p B) (doobMarkov p c B D σ v R α) g u = doobCondMean1 p c B D σ v R α u - doobMeanK p c B D σ ν v R α) (N : ℕ) :
    doobVarK p c B D σ ν v R α + 2 * (∑ j ∈ Finset.range N, doobCovLagNext p c B D σ ν v R α j) + 2 * doobCrossCov p c B D σ ν v (markovPow (coprimeModP p B) (doobMarkov p c B D σ v R α) N g) R α = doobMartingaleVar p c B D σ ν v g R α := by
  set S := coprimeModP p B; set P := doobMarkov p c B D σ v R α; set m1c := fun u => doobCondMean1 p c B D σ v R α u - doobMeanK p c B D σ ν v R α
  have hstep : ∀ j u, u ∈ S → markovPow S P j g u - markovPow S P (j + 1) g u = markovPow S P j m1c u := fun j => by
    induction j with | zero => exact hpois | succ j ih => intro u _; change ∑ w ∈ S, P u w * markovPow S P j g w - ∑ w ∈ S, P u w * markovPow S P (j + 1) g w = ∑ w ∈ S, P u w * markovPow S P j m1c w; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun w hw => by rw [← mul_sub, ih w hw]
  have hsum : ∀ u ∈ S, (∑ j ∈ Finset.range N, markovPow S P j m1c u) + markovPow S P N g u = g u := fun u hu => by induction N with | zero => simp [markovPow] | succ n ih => rw [Finset.sum_range_succ, add_assoc]; linarith [hstep n u hu]
  have hlin : ∑ j ∈ Finset.range N, doobCovLagNext p c B D σ ν v R α j + doobCrossCov p c B D σ ν v (markovPow S P N g) R α = doobCrossCov p c B D σ ν v g R α := by
    unfold doobCovLagNext doobCrossCov; rw [Finset.sum_comm, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun w hw => ?_
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.mul_sum, ← mul_add, hsum w hw]
  linarith [kipnis_varadhan_martingale_variance_eq heig hpois, hlin]

/-- Partial-sum Green-Kubo convergence under pointwise mixing `P_Doob^N g → 0`. -/
theorem green_kubo_partial_sums_tendsto {p B D : ℕ} {c : ℤ} {σ : ℕ → ℕ} {α R : ℝ} {ν v g : ℕ → ℝ} (heig : IsPerronEigenpair p c B D σ α ν v R)
    (hpois : ∀ u ∈ coprimeModP p B, g u - markovApply (coprimeModP p B) (doobMarkov p c B D σ v R α) g u = doobCondMean1 p c B D σ v R α u - doobMeanK p c B D σ ν v R α)
    (hmix : ∀ u ∈ coprimeModP p B, Tendsto (fun N => markovPow (coprimeModP p B) (doobMarkov p c B D σ v R α) N g u) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ j ∈ Finset.range N, doobCovLagNext p c B D σ ν v R α j) atTop (𝓝 (doobCrossCov p c B D σ ν v g R α)) := by
  set S := coprimeModP p B; set P := doobMarkov p c B D σ v R α
  have hst : ∀ (t : Finset ℕ) (f : ℕ → ℕ → ℝ), (∀ i ∈ t, Tendsto (f i) atTop (𝓝 0)) → Tendsto (fun N => ∑ i ∈ t, f i N) atTop (𝓝 0) := fun t f hf => by
    induction t using Finset.cons_induction with | empty => simp | cons a s ha ih =>
      have h := (hf a (Finset.mem_cons_self a s)).add (ih fun i hi => hf i (Finset.mem_cons_of_mem hi)); rw [add_zero] at h; simpa only [Finset.sum_cons] using h
  have hrem : Tendsto (fun N => doobCrossCov p c B D σ ν v (markovPow S P N g) R α) atTop (𝓝 0) := hst S _ fun u _ => hst S _ fun w hw => hst (Finset.range D) _ fun m _ => by
    simpa using (hmix w hw).const_mul (doobBranchProb p c B D σ ν v R α u w m * (condMeanK D m α - doobMeanK p c B D σ ν v R α))
  rw [show (fun N => ∑ j ∈ Finset.range N, doobCovLagNext p c B D σ ν v R α j) = fun N => doobCrossCov p c B D σ ν v g R α - doobCrossCov p c B D σ ν v (markovPow S P N g) R α from
    funext fun N => by linarith [green_kubo_finite_lag_telescope heig hpois N, kipnis_varadhan_martingale_variance_eq heig hpois]]; simpa using tendsto_const_nhds.sub hrem

/-- Unconditional Green-Kubo `HasSum` convergence under geometric mixing `|P_Doob^N g u| ≤ C ρ^N`. -/
theorem green_kubo_hasSum_of_geometric_mixing {p B D : ℕ} {c : ℤ} {σ : ℕ → ℕ} {α R C ρ : ℝ} {ν v g : ℕ → ℝ} (heig : IsPerronEigenpair p c B D σ α ν v R)
    (hpois : ∀ u ∈ coprimeModP p B, g u - markovApply (coprimeModP p B) (doobMarkov p c B D σ v R α) g u = doobCondMean1 p c B D σ v R α u - doobMeanK p c B D σ ν v R α)
    (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hgeom : ∀ N, ∀ u ∈ coprimeModP p B, |markovPow (coprimeModP p B) (doobMarkov p c B D σ v R α) N g u| ≤ C * ρ ^ N) :
    HasSum (fun j => doobCovLagNext p c B D σ ν v R α j) (doobCrossCov p c B D σ ν v g R α) := by
  set S := coprimeModP p B; set P := doobMarkov p c B D σ v R α
  set K : ℝ := tsum3 S D fun u w m => |doobBranchProb p c B D σ ν v R α u w m * (condMeanK D m α - doobMeanK p c B D σ ν v R α)|
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hbd : ∀ N, |doobCrossCov p c B D σ ν v (markovPow S P N g) R α| ≤ K * (C * ρ ^ N) := fun N => by
    unfold doobCrossCov; rw [show K * (C * ρ ^ N) = tsum3 S D (fun u w m => |doobBranchProb p c B D σ ν v R α u w m * (condMeanK D m α - doobMeanK p c B D σ ν v R α)| * (C * ρ ^ N)) from tsum3_mul_right _ _]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun _ _ => (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun w hw =>
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun _ _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hgeom N w hw) (abs_nonneg _)
  have hsumm : Summable (fun j => doobCovLagNext p c B D σ ν v R α j) := Summable.of_norm_bounded (g := fun j => (2 * K * C) * ρ ^ j) ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (2 * K * C)) fun j => by
    have hdiff : doobCovLagNext p c B D σ ν v R α j = doobCrossCov p c B D σ ν v (markovPow S P j g) R α - doobCrossCov p c B D σ ν v (markovPow S P (j + 1) g) R α := by
      have h1 := green_kubo_finite_lag_telescope heig hpois j; have h2 := green_kubo_finite_lag_telescope heig hpois (j + 1); rw [Finset.sum_range_succ] at h2; linarith
    have hρp : ρ ^ (j + 1) ≤ ρ ^ j := by rw [pow_succ]; nlinarith [pow_nonneg hρ0 j]
    have h12 := (abs_sub _ _).trans (add_le_add (hbd j) (hbd (j + 1)))
    rw [Real.norm_eq_abs, hdiff]; linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρp hC) hK]
  exact hsumm.hasSum_iff_tendsto_nat.mpr <| green_kubo_partial_sums_tendsto heig hpois fun u hu =>
    squeeze_zero_norm (fun N => by simpa [Real.norm_eq_abs] using hgeom N u hu) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C)

/-- **Theorem 2 (`second_deriv_log_R_green_kubo_poisson`):** Second derivative of `log R_σ(α)` via the centred Poisson potential `g = -(log 2)⁻¹ v'/v - c₀`, giving Kipnis-Varadhan equality and strict log-convexity. -/
theorem second_deriv_log_R_green_kubo_poisson {p B D : ℕ} {c : ℤ} {σ : ℕ → ℕ} {α : ℝ} {ν v : ℝ → ℕ → ℝ} {R : ℝ → ℝ} {ν' v' : ℕ → ℝ} {R' : ℝ}
    (hp : p.Prime) (hD : 1 ≤ D) (hα : 0 < α) (heig_ev : ∀ᶠ x in 𝓝 α, IsPerronEigenpair p c B D σ x (ν x) (v x) (R x))
    (hν_d : ∀ u ∈ coprimeModP p B, HasDerivAt (fun x => ν x u) (ν' u) α) (hv_d : ∀ u ∈ coprimeModP p B, HasDerivAt (fun x => v x u) (v' u) α) (hR_d : HasDerivAt R R' α) :
    ∃ g : ℕ → ℝ, (∑ u ∈ coprimeModP p B, ν α u * v α u * g u = 0) ∧
      (∀ u ∈ coprimeModP p B, g u - markovApply (coprimeModP p B) (doobMarkov p c B D σ (v α) (R α) α) g u = doobCondMean1 p c B D σ (v α) (R α) α u - doobMeanK p c B D σ (ν α) (v α) (R α) α) ∧
      HasDerivAt (fun x => Real.log p - (1 + doobMeanK p c B D σ (ν x) (v x) (R x) x) * Real.log 2) ((Real.log 2) ^ 2 * doobMartingaleVar p c B D σ (ν α) (v α) g (R α) α) α ∧
      doobMartingaleVar p c B D σ (ν α) (v α) g (R α) α = doobVarK p c B D σ (ν α) (v α) (R α) α + 2 * doobCrossCov p c B D σ (ν α) (v α) g (R α) α ∧
      0 < (Real.log 2) ^ 2 * doobMartingaleVar p c B D σ (ν α) (v α) g (R α) α := by
  set S := coprimeModP p B; have heig := heig_ev.self_of_nhds; have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set μ := doobMeanK p c B D σ (ν α) (v α) (R α) α; set br := doobBranchProb p c B D σ (ν α) (v α) (R α) α
  set χ := branchInd p c B σ; set bw := branchWeight p D; set M := bellmanPolicyMatrix p c B D σ α; set M' := bellmanPolicyMatrixDeriv p c B D σ α
  have hR'_eq : R' / R α = Real.log p - (1 + μ) * Real.log 2 := (hR_d.log heig.r_pos.ne').unique (hellmann_feynman_first_deriv hp hD hα heig_ev hν_d hv_d hR_d).1
  set hraw : ℕ → ℝ := fun u => -(v' u / (Real.log 2 * v α u)); set c0 : ℝ := ∑ u ∈ S, ν α u * v α u * hraw u; set g : ℕ → ℝ := fun u => hraw u - c0
  have hg_cent : ∑ u ∈ S, ν α u * v α u * g u = 0 := by simp_rw [g, mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, heig.norm_eq, one_mul, sub_self]
  have hpois : ∀ u ∈ S, g u - markovApply S (doobMarkov p c B D σ (v α) (R α) α) g u = doobCondMean1 p c B D σ (v α) (R α) α u - μ := fun u hu => by
    set Sv := ∑ w ∈ S, M u w * v' w
    have hrow : ∑ w ∈ S, doobMarkov p c B D σ (v α) (R α) α u w = 1 := by unfold doobMarkov; rw [← Finset.sum_div, heig.right_eig u hu]; exact div_self (mul_pos heig.r_pos (heig.v_pos u hu)).ne'
    have hre_d := ((HasDerivAt.fun_sum fun w hw => (hasDerivAt_policyMatrix hp.pos hD hα u w).mul (hv_d w hw)).congr_of_eventuallyEq (heig_ev.mono fun _ hx => (hx.right_eig u hu).symm)).unique (hR_d.mul (hv_d u hu))
    rw [Finset.sum_add_distrib, policyMatrixDeriv_mul_v heig hu] at hre_d
    have hPv' : markovApply S (doobMarkov p c B D σ (v α) (R α) α) hraw u = -(Sv / (Real.log 2 * R α * v α u)) := by
      unfold markovApply doobMarkov hraw; rw [Finset.sum_div, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun w hw => by field_simp [hlog2.ne', heig.r_pos.ne', (heig.v_pos u hu).ne', (heig.v_pos w hw).ne']; dsimp [M]; ring
    have hPsub : markovApply S (doobMarkov p c B D σ (v α) (R α) α) g u = markovApply S (doobMarkov p c B D σ (v α) (R α) α) hraw u - c0 := by unfold markovApply g; simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hrow, one_mul]
    have hden : Real.log 2 * R α * v α u ≠ 0 := mul_ne_zero (mul_ne_zero hlog2.ne' heig.r_pos.ne') (heig.v_pos u hu).ne'
    have hR'_m : R' = R α * (Real.log p - (1 + μ) * Real.log 2) := by field_simp [heig.r_pos.ne'] at hR'_eq; linarith
    have hSv : Sv - R α * v' u = Real.log 2 * R α * v α u * (doobCondMean1 p c B D σ (v α) (R α) α u - μ) := by change (∑ w ∈ S, M u w * v' w) - R α * v' u = _; rw [hR'_m] at hre_d; linarith
    rw [hPsub, hPv']; dsimp [g, hraw]; rw [show -(v' u / (Real.log 2 * v α u)) - c0 - (-(Sv / (Real.log 2 * R α * v α u)) - c0) = (Sv - R α * v' u) / (Real.log 2 * R α * v α u) by field_simp [hden, hlog2.ne', heig.r_pos.ne', (heig.v_pos u hu).ne']; ring, hSv, mul_div_cancel_left₀ _ hden]
  let dbr (u w m : ℕ) : ℝ := χ u w m * (ν' u * bw m α * v α w / R α + ν α u * bw m α * v' w / R α) + br u w m * (Real.log p - (1 + condMeanK D m α) * Real.log 2 - R' / R α)
  have hbr_d : ∀ u ∈ S, ∀ w ∈ S, ∀ m ∈ Finset.range D, HasDerivAt (fun x => doobBranchProb p c B D σ (ν x) (v x) (R x) x u w m) (dbr u w m) α := fun u hu w hw m _ => by
    unfold doobBranchProb; refine (((((hν_d u hu).mul (hasDerivAt_branchWeight hp.pos hD hα)).mul (hv_d w hw)).div hR_d heig.r_pos.ne').const_mul (χ u w m)).congr_deriv ?_; dsimp [dbr, br, doobBranchProb, χ, bw]; field_simp [heig.r_pos.ne']; ring
  have hdbr0 : tsum3 S D dbr = 0 := ((tsum3_hasDerivAt hbr_d).congr_of_eventuallyEq (heig_ev.mono fun _ hx => (doobBranchProb_sum_eq_one hx).symm)).unique (hasDerivAt_const α 1)
  have hd_mu_raw : HasDerivAt (fun x => doobMeanK p c B D σ (ν x) (v x) (R x) x) (tsum3 S D (fun u w m => dbr u w m * (condMeanK D m α - μ)) - Real.log 2 * condVarK D α) α := by
    refine (tsum3_hasDerivAt fun u hu w hw m hm => (hbr_d u hu w hw m hm).mul (hasDerivAt_condMeanK hD hα)).congr_deriv ?_
    have hcv : tsum3 S D (fun u w m => br u w m * (-(Real.log 2) * condVarK D α)) = -(Real.log 2 * condVarK D α) := by rw [← tsum3_mul_right, doobBranchProb_sum_eq_one heig]; ring
    have h0 : tsum3 S D (fun u w m => dbr u w m * μ) = 0 := by rw [← tsum3_mul_right, hdbr0, zero_mul]
    have hsub : tsum3 S D (fun u w m => dbr u w m * (condMeanK D m α - μ)) = tsum3 S D (fun u w m => dbr u w m * condMeanK D m α) := by
      have : tsum3 S D (fun u w m => dbr u w m * (condMeanK D m α - μ)) + tsum3 S D (fun u w m => dbr u w m * μ) = tsum3 S D (fun u w m => dbr u w m * condMeanK D m α) := by rw [← tsum3_add]; exact tsum3_congr fun _ _ _ _ _ _ => by ring
      linarith
    rw [sub_eq_add_neg, ← hcv, hsub, ← tsum3_add]
  have hν'_t : tsum3 S D (fun u w m => χ u w m * (ν' u * bw m α * v α w / R α) * (condMeanK D m α - μ)) = -(Real.log 2) * doobCrossCov p c B D σ (ν α) (v α) g (R α) α := by
    have h1 : ∀ u ∈ S, ∑ w ∈ S, ∑ m ∈ Finset.range D, χ u w m * (ν' u * bw m α * v α w / R α) * (condMeanK D m α - μ) = ν' u * v α u * (doobCondMean1 p c B D σ (v α) (R α) α u - μ) := fun u hu => by
      have ha : ∑ w ∈ S, ∑ m ∈ Finset.range D, χ u w m * (ν' u * bw m α * v α w / R α) = ν' u * v α u := by
        rw [show ∑ w ∈ S, ∑ m ∈ Finset.range D, χ u w m * (ν' u * bw m α * v α w / R α) = ν' u * (∑ w ∈ S, M u w * v α w) / R α by
          rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by unfold M bellmanPolicyMatrix; rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring, heig.right_eig u hu]; field_simp [heig.r_pos.ne']
      have hb : ∑ w ∈ S, ∑ m ∈ Finset.range D, χ u w m * (ν' u * bw m α * v α w / R α) * condMeanK D m α = ν' u * v α u * doobCondMean1 p c B D σ (v α) (R α) α u := by
        unfold doobCondMean1; rw [show ν' u * v α u * ((R α * v α u)⁻¹ * ∑ w ∈ S, ∑ m ∈ Finset.range D, χ u w m * (bw m α * v α w * condMeanK D m α)) = (ν' u / R α) * ∑ w ∈ S, ∑ m ∈ Finset.range D, χ u w m * (bw m α * v α w * condMeanK D m α) by field_simp [heig.r_pos.ne', (heig.v_pos u hu).ne'], Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [mul_sub]; simp only [Finset.sum_sub_distrib, ← Finset.sum_mul]; rw [ha, hb]
    have hleft_d : ∀ w ∈ S, ∑ u ∈ S, ν' u * M u w - R α * ν' w = R' * ν α w - ∑ u ∈ S, ν α u * M' u w := fun w hw => by
      have hd := ((HasDerivAt.fun_sum fun u hu => (hν_d u hu).mul (hasDerivAt_policyMatrix hp.pos hD hα u w)).congr_of_eventuallyEq (heig_ev.mono fun _ hx => (hx.left_eig w hw).symm)).unique (hR_d.mul (hν_d w hw)); rw [Finset.sum_add_distrib] at hd; linarith
    have hadj : ∑ u ∈ S, ν' u * v α u * (g u - markovApply S (doobMarkov p c B D σ (v α) (R α) α) g u) = ∑ w ∈ S, (∑ u ∈ S, ν' u * M u w - R α * ν' w) * (-v α w * g w / R α) := by
      have hm : ∑ u ∈ S, ν' u * v α u * markovApply S (doobMarkov p c B D σ (v α) (R α) α) g u = ∑ w ∈ S, (∑ u ∈ S, ν' u * M u w) * (v α w * g w / R α) := by
        unfold markovApply doobMarkov; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u hu => by field_simp [heig.r_pos.ne', (heig.v_pos u hu).ne']; dsimp [M]; ring
      simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, hm, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by field_simp [heig.r_pos.ne']; ring
    have hM'_g : ∑ w ∈ S, (∑ u ∈ S, ν α u * M' u w) * (v α w * g w / R α) = -(Real.log 2) * doobCrossCov p c B D σ (ν α) (v α) g (R α) α := by
      have hgw : tsum3 S D (fun u w m => br u w m * g w) = 0 := by rw [tsum3, Finset.sum_comm, Finset.sum_congr rfl fun w hw => by simp_rw [← Finset.sum_mul]; rw [doob_sum_um_eq_pi heig hw], hg_cent]
      unfold doobCrossCov; rw [show -(Real.log 2) * tsum3 S D (fun u w m => br u w m * (condMeanK D m α - μ) * g w) = (Real.log p - (1 + μ) * Real.log 2) * tsum3 S D (fun u w m => br u w m * g w) - Real.log 2 * tsum3 S D (fun u w m => br u w m * (condMeanK D m α - μ) * g w) by rw [hgw, mul_zero, zero_sub]; ring, tsum3_mul_left, tsum3_mul_left, ← tsum3_sub, tsum3, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [M', bellmanPolicyMatrixDeriv]
      rw [show (ν α u * ∑ m ∈ Finset.range D, branchInd p c B σ u w m * (branchWeight p D m α * (Real.log p - (1 + condMeanK D m α) * Real.log 2))) * (v α w * g w / R α) =
        ∑ m ∈ Finset.range D, ν α u * (branchInd p c B σ u w m * (branchWeight p D m α * (Real.log p - (1 + condMeanK D m α) * Real.log 2))) * (v α w * g w / R α) by rw [Finset.mul_sum, Finset.sum_mul]]
      exact Finset.sum_congr rfl fun _ _ => by dsimp [br, doobBranchProb]; ring
    rw [tsum3, Finset.sum_congr rfl h1, Finset.sum_congr rfl fun u hu => by rw [← hpois u hu], hadj, Finset.sum_congr rfl fun w hw => by rw [hleft_d w hw]]
    have hR0 : ∑ w ∈ S, R' * ν α w * (-v α w * g w / R α) = 0 := by rw [show ∑ w ∈ S, R' * ν α w * (-v α w * g w / R α) = -(R' / R α) * ∑ w ∈ S, ν α w * v α w * g w by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, hg_cent, mul_zero]
    simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, hR0, zero_sub, show ∑ w ∈ S, (∑ u ∈ S, ν α u * M' u w) * (-v α w * g w / R α) = -(∑ w ∈ S, (∑ u ∈ S, ν α u * M' u w) * (v α w * g w / R α)) by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring, neg_neg, hM'_g]
  have hv'_t : tsum3 S D (fun u w m => χ u w m * (ν α u * bw m α * v' w / R α) * (condMeanK D m α - μ)) = -(Real.log 2) * doobCrossCov p c B D σ (ν α) (v α) g (R α) α := by
    have hcm0 : tsum3 S D (fun u w m => br u w m * (condMeanK D m α - μ)) = 0 := by
      have : tsum3 S D (fun u w m => br u w m * (condMeanK D m α - μ)) = tsum3 S D (fun u w m => br u w m * condMeanK D m α) - tsum3 S D (fun u w m => br u w m * μ) := by rw [← tsum3_sub]; exact tsum3_congr fun _ _ _ _ _ _ => by ring
      rw [this, ← tsum3_mul_right, doobBranchProb_sum_eq_one heig, one_mul]; exact sub_self μ
    have hv'eq : ∀ w ∈ S, v' w = -(Real.log 2) * v α w * (g w + c0) := fun w hw => by dsimp [g, hraw]; field_simp [hlog2.ne', (heig.v_pos w hw).ne']; ring
    have hvrew : tsum3 S D (fun u w m => χ u w m * (ν α u * bw m α * v' w / R α) * (condMeanK D m α - μ)) = -(Real.log 2) * doobCrossCov p c B D σ (ν α) (v α) g (R α) α - Real.log 2 * c0 * tsum3 S D (fun u w m => br u w m * (condMeanK D m α - μ)) := by
      unfold doobCrossCov; rw [tsum3_mul_left, tsum3_mul_left, ← tsum3_sub]; exact tsum3_congr fun _ _ w hw _ _ => by rw [hv'eq w hw]; dsimp [br, doobBranchProb, χ, bw]; ring
    rw [hvrew, hcm0, mul_zero, sub_zero]
  have hd_mu : HasDerivAt (fun x => doobMeanK p c B D σ (ν x) (v x) (R x) x) (-(Real.log 2) * doobMartingaleVar p c B D σ (ν α) (v α) g (R α) α) α := by
    refine hd_mu_raw.congr_deriv ?_
    have hsp : tsum3 S D (fun u w m => dbr u w m * (condMeanK D m α - μ)) = tsum3 S D (fun u w m => χ u w m * (ν' u * bw m α * v α w / R α) * (condMeanK D m α - μ)) +
        tsum3 S D (fun u w m => χ u w m * (ν α u * bw m α * v' w / R α) * (condMeanK D m α - μ)) - Real.log 2 * tsum3 S D (fun u w m => br u w m * (condMeanK D m α - μ) ^ 2) := by
      rw [tsum3_mul_left, ← tsum3_add, ← tsum3_sub]; exact tsum3_congr fun _ _ _ _ _ _ => by dsimp [dbr]; rw [hR'_eq]; ring
    rw [hsp, hν'_t, hv'_t, kipnis_varadhan_martingale_variance_eq heig hpois]; unfold doobVarK; ring
  have hmart_pos : 0 < doobMartingaleVar p c B D σ (ν α) (v α) g (R α) α := by
    have hcv : 0 < condVarK D α := by unfold condVarK; exact div_pos (mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr (by omega : 0 < D))) (Real.rpow_pos_of_pos (by norm_num) _)) (sq_pos_of_pos (sub_pos.mpr (two_rpow_neg_lt_one hD hα)))
    have hnn : 0 ≤ tsum3 S D (fun u w m => br u w m * (condMeanK D m α - μ + g w - g u) ^ 2) := Finset.sum_nonneg fun u hu => Finset.sum_nonneg fun w hw => Finset.sum_nonneg fun _ _ => mul_nonneg (by
      dsimp [br, doobBranchProb]; unfold branchInd; split_ifs
      · rw [one_mul]; exact div_nonneg (mul_nonneg (mul_nonneg (heig.ν_pos u hu).le (div_pos (mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) α) (Real.rpow_pos_of_pos (by norm_num) _)) (sub_pos.mpr (two_rpow_neg_lt_one hD hα))).le) (heig.v_pos w hw).le) heig.r_pos.le
      · simp) (sq_nonneg _)
    unfold doobMartingaleVar; linarith
  exact ⟨g, hg_cent, hpois, (((hd_mu.const_add 1).mul_const (Real.log 2)).const_sub (Real.log p)).congr_deriv (by ring), kipnis_varadhan_martingale_variance_eq heig hpois, mul_pos (sq_pos_of_pos hlog2) hmart_pos⟩

/-! ## 5. Theorems 3 & 5: Odometer Haar Conservation & Mod-`p^k` Wrapping Identity -/

/-- Exact cyclic resolvent Haar-sum identity on `ℤ / n ℤ`. -/
lemma cyclicResolvent_sum {n : ℕ} {q : ℝ} {src : ℕ → ℝ} (hn : 1 ≤ n) (hq1 : q ≠ 1) (hqn : q ^ n ≠ 1) :
    ∑ u ∈ Finset.range n, cyclicResolvent n q src u = (1 - q)⁻¹ * ∑ v ∈ Finset.range n, src v := by
  unfold cyclicResolvent; rw [← Finset.mul_sum, Finset.sum_comm]
  have hshift : ∀ m ∈ Finset.range n, ∑ u ∈ Finset.range n, src ((u + m) % n) = ∑ v ∈ Finset.range n, src v := fun m hm => by
    refine Finset.sum_bij (fun u _ => (u + m) % n) (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hn)) ?_ ?_ (fun _ _ => rfl)
    · intro u₁ hu₁ u₂ hu₂ h; have h' : u₁ ≡ u₂ [MOD n] := Nat.ModEq.add_right_cancel' m h; rwa [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hu₁), Nat.mod_eq_of_lt (Finset.mem_range.mp hu₂)] at h'
    · intro v hv; exact ⟨(v + n - m) % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), by rw [Nat.mod_add_mod, show v + n - m + m = v + n by have := Finset.mem_range.mp hm; omega, Nat.add_mod_right, Nat.mod_eq_of_lt (Finset.mem_range.mp hv)]⟩
  calc _ = (1 - q ^ n)⁻¹ * (∑ m ∈ Finset.range n, q ^ m) * ∑ v ∈ Finset.range n, src v := by rw [mul_assoc, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun m hm => by rw [← Finset.mul_sum, hshift m hm]
    _ = _ := by rw [geom_sum_eq hq1]; field_simp [sub_ne_zero.mpr hq1, sub_ne_zero.mpr hqn, sub_ne_zero.mpr hq1.symm, sub_ne_zero.mpr hqn.symm]; ring

/-- Exact cyclic resolvent fixed-point identity `(I - q S)(cyclicResolvent n q src) = src`. -/
lemma cyclicResolvent_resolvent_eq {n : ℕ} {q : ℝ} {src : ℕ → ℝ} (hn : 1 ≤ n) (hqn : q ^ n ≠ 1) (u : ℕ) :
    cyclicResolvent n q src u - q * cyclicResolvent n q src ((u + 1) % n) = src (u % n) := by
  unfold cyclicResolvent; cases n with
  | zero => omega
  | succ k =>
      have h1 : ∑ m ∈ Finset.range (k + 1), q ^ m * src ((u + m) % (k + 1)) = src (u % (k + 1)) + ∑ m ∈ Finset.range k, q ^ (m + 1) * src ((u + 1 + m) % (k + 1)) := by
        rw [Finset.sum_range_succ']; simp only [pow_zero, one_mul, add_zero]; rw [add_comm]; congr 1; exact Finset.sum_congr rfl fun m _ => by rw [show u + (m + 1) = u + 1 + m by omega]
      have h2 : q * ∑ m ∈ Finset.range (k + 1), q ^ m * src (((u + 1) % (k + 1) + m) % (k + 1)) = (∑ m ∈ Finset.range k, q ^ (m + 1) * src ((u + 1 + m) % (k + 1))) + q ^ (k + 1) * src (u % (k + 1)) := by
        rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]; congr 1
        · exact Finset.sum_congr rfl fun _ _ => by rw [Nat.mod_add_mod, pow_succ']; ring
        · rw [Nat.mod_add_mod, show u + 1 + k = u + (k + 1) by omega, Nat.add_mod_right, pow_succ']; ring
      rw [show q * ((1 - q ^ (k + 1))⁻¹ * ∑ m ∈ Finset.range (k + 1), q ^ m * src (((u + 1) % (k + 1) + m) % (k + 1))) = (1 - q ^ (k + 1))⁻¹ * (q * ∑ m ∈ Finset.range (k + 1), q ^ m * src (((u + 1) % (k + 1) + m) % (k + 1))) by ring, ← mul_sub, h1, h2]; field_simp [sub_ne_zero.mpr hqn.symm]; ring

private lemma two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) : (2 : ZMod p) ≠ 0 := fun hz => by
  have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)); have := hp.two_le; omega
private lemma eq_of_pow_eq_of_lt_orderOf {p d₀ a b : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hord : orderOf (2 : ZMod p) = d₀) (ha : a < d₀) (hb : b < d₀) (heq : (2 : ZMod p) ^ a = (2 : ZMod p) ^ b) : a = b := by
  have : Fact p.Prime := ⟨hp⟩; have h2ne := two_ne_zero_zmod hp hp_odd
  have hle : ∀ x y, x ≤ y → y < d₀ → (2 : ZMod p) ^ x = (2 : ZMod p) ^ y → x = y := fun x y hxy hy he => by
    have hpow1 : (2 : ZMod p) ^ (y - x) = 1 := mul_left_cancel₀ (pow_ne_zero x h2ne) (by rw [← pow_add, Nat.add_sub_cancel' hxy, mul_one, he])
    have hd : d₀ ∣ y - x := by rw [← hord]; exact orderOf_dvd_of_pow_eq_one hpow1
    by_contra hne; have := Nat.le_of_dvd (by omega : 0 < y - x) hd; omega
  exact (le_total a b).elim (fun h => hle a b h hb heq) (fun h => (hle b a h ha heq.symm).symm)
private lemma odd_of_orderOf_sq {p : ℕ} (hp : p.Prime) (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) : p % 2 = 1 := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · exfalso; norm_num at hord2
    have : orderOf (2 : ZMod 4) = 0 := orderOf_eq_zero_iff.mpr fun ⟨k, hk0, hke⟩ => by
      rw [Function.IsPeriodicPt, Function.IsFixedPt] at hke
      have hiter : ∀ n : ℕ, (fun x : ZMod 4 => 2 * x)^[n] 1 = (2 : ZMod 4) ^ n := fun n => by induction n with | zero => simp | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ']
      rw [hiter] at hke; have h2 : (2 : ZMod 4) ^ 2 = 0 := by decide
      cases k with | zero => omega | succ n => cases n with
        | zero => exact absurd hke (by decide)
        | succ m => rw [show m + 1 + 1 = 2 + m by omega, pow_add, h2, zero_mul] at hke; exact absurd hke (by decide)
    omega
  · exact hodd
private lemma odoBase_mod_p_eq_one {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) : odoBase p % p = 1 := by
  have h := Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; have := hp.two_le; omega).symm
  rw [Nat.totient_prime hp] at h; change odoBase p % p = 1 % p at h; rwa [Nat.mod_eq_of_lt hp.one_lt] at h
private lemma odoKap_ne_zero {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) : odoKap p ≠ 0 := fun hz => by
  have hdvd : p ∣ odoBase p - 1 := by have := Nat.mod_add_div (odoBase p) p; rw [odoBase_mod_p_eq_one hp hp_odd] at this; exact ⟨odoBase p / p, by omega⟩
  rcases Nat.dvd_of_mod_eq_zero hz with ⟨t, ht⟩; have hge1 : 1 ≤ odoBase p := Nat.one_le_two_pow
  have hsub : odoBase p - 1 = t * p ^ 2 := by rw [(Nat.mul_div_cancel' hdvd).symm, ht]; ring
  have heq : odoBase p = 1 + t * p ^ 2 := by omega
  have hpow : (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 := by simpa [odoBase, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using (congrArg Nat.cast heq : ((odoBase p : ℕ) : ZMod (p ^ 2)) = ((1 + t * p ^ 2 : ℕ) : ZMod (p ^ 2)))
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (hord2 ▸ orderOf_dvd_of_pow_eq_one hpow); have := lt_mul_of_one_lt_left (Nat.sub_pos_of_lt hp.one_lt) hp.one_lt; omega
private lemma orderOf_two_mod_p_eq {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) : orderOf (2 : ZMod p) = p - 1 := by
  have : Fact p.Prime := ⟨hp⟩; set d := orderOf (2 : ZMod p)
  have hd_dvd : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (two_ne_zero_zmod hp hp_odd))
  have hpow_p : p ∣ 2 ^ d - 1 := (ZMod.natCast_eq_zero_iff _ _).mp <| by rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, pow_orderOf_eq_one (2 : ZMod p), Nat.cast_one, sub_self]
  rcases hpow_p with ⟨t, ht⟩; have h2d : 2 ^ d = 1 + t * p := by have := Nat.one_le_two_pow (n := d); rw [mul_comm]; omega
  have hsq : (2 : ZMod (p ^ 2)) ^ (d * p) = 1 := by
    have hcast : (2 : ZMod (p ^ 2)) ^ d = 1 + (t : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using (congrArg Nat.cast h2d : ((2 ^ d : ℕ) : ZMod (p ^ 2)) = ((1 + t * p : ℕ) : ZMod (p ^ 2)))
    rw [pow_mul, hcast, add_comm 1, add_pow]; have hsp := Finset.sum_range_add (fun i => ((t : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) ^ i * 1 ^ (p - i) * (p.choose i : ZMod (p ^ 2))) 2 (p - 1)
    rw [show 2 + (p - 1) = p + 1 by have := hp.two_le; omega] at hsp; rw [hsp, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, pow_one, Nat.choose_one_right]
    have hp2z : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [show (t : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 by rw [mul_assoc, ← sq, hp2z, mul_zero],
      Finset.sum_eq_zero fun i _ => by rw [mul_pow, pow_add (p : ZMod (p ^ 2)) 2 i, hp2z, zero_mul, mul_zero, zero_mul], add_zero, add_zero]
  exact Nat.dvd_antisymm hd_dvd ((Nat.mul_dvd_mul_iff_left hp.pos).mp (by rw [← hord2, mul_comm p d]; exact orderOf_dvd_of_pow_eq_one hsq))
private lemma odoGamma1_eq_mul_kap {p j : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hj : j < p) : odoGamma1 p j = (j * odoKap p) % p := by
  have hdvd : p ∣ odoBase p - 1 := by have := Nat.mod_add_div (odoBase p) p; rw [odoBase_mod_p_eq_one hp hp_odd] at this; exact ⟨odoBase p / p, by omega⟩
  set m := (odoBase p - 1) / p; have hbm : odoBase p = 1 + p * m := by have : p * m = odoBase p - 1 := Nat.mul_div_cancel' hdvd; have : 1 ≤ odoBase p := Nat.one_le_two_pow; omega
  have hexp : ∀ n : ℕ, ∃ q : ℕ, (1 + p * m) ^ n = 1 + p * (n * m + q * p) := fun n => by induction n with | zero => exact ⟨0, by simp⟩ | succ n ih => rcases ih with ⟨q, hq⟩; exact ⟨n * m ^ 2 + q + q * p * m, by rw [pow_succ, hq]; ring⟩
  rcases hexp j with ⟨q, hq⟩; unfold odoGamma1 odoKap
  rw [Nat.mod_eq_of_lt hj, hbm, hq, show 1 + p * (j * m + q * p) - 1 = p * (j * m + q * p) by omega, show 1 + p * m - 1 = p * m by omega,
    Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel_left _ hp.pos, Nat.add_mul_mod_self_right, Nat.mul_mod j m p, Nat.mul_mod j (m % p) p, Nat.mod_mod]
private lemma odoR0_bijOn {p : ℕ} (hp : p.Prime) (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) : Set.BijOn (odoR0 p) (Finset.Icc 1 (p - 1) : Set ℕ) (Finset.Icc 1 (p - 1) : Set ℕ) := by
  have : Fact p.Prime := ⟨hp⟩; have hp_odd := odd_of_orderOf_sq hp hord2; have hp2 := hp.two_le
  have hordp := orderOf_two_mod_p_eq hp hp_odd hord2; have hkap := odoKap_ne_zero hp hp_odd hord2; have h2ne := two_ne_zero_zmod hp hp_odd
  have hkn : (odoKap p : ZMod p) ≠ 0 := fun hz => hkap (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hz) (Nat.mod_lt _ hp.pos))
  have h2inj : Set.InjOn (fun r => (2 : ZMod p) ^ r) (Finset.Icc 1 (p - 1) : Set ℕ) := fun a ha b hb he => by
    have ha' := Finset.mem_Icc.mp ha; have hb' := Finset.mem_Icc.mp hb
    have := eq_of_pow_eq_of_lt_orderOf hp hp_odd hordp (a := a - 1) (b := b - 1) (by omega) (by omega) (mul_left_cancel₀ h2ne (by dsimp only at he; rw [show (2 : ZMod p) * 2 ^ (a - 1) = 2 ^ a by rw [← pow_succ', show a - 1 + 1 = a by omega], show (2 : ZMod p) * 2 ^ (b - 1) = 2 ^ b by rw [← pow_succ', show b - 1 + 1 = b by omega], he])); omega
  have hspec : ∀ j ∈ Finset.Icc 1 (p - 1), odoR0 p j ∈ Finset.Icc 1 (p - 1) ∧ (2 ^ odoR0 p j * odoGamma1 p j) % p = 1 := fun j hj => by
    have hj' := Finset.mem_Icc.mp hj
    have hex : ∃ r₀ ∈ Finset.Icc 1 (p - 1), (2 ^ r₀ * odoGamma1 p j) % p = 1 := by
      have hg_ne : (odoGamma1 p j : ZMod p) ≠ 0 := by rw [odoGamma1_eq_mul_kap hp hp_odd (by omega), ZMod.natCast_mod, Nat.cast_mul]; exact mul_ne_zero (fun hz => by have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff j p).mp hz); omega) hkn
      have himg : (Finset.Icc 1 (p - 1)).image (fun r => (2 : ZMod p) ^ r) = Finset.univ.erase 0 := Finset.eq_of_subset_of_card_le (fun _ hx => by rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩; exact Finset.mem_erase.mpr ⟨pow_ne_zero r h2ne, Finset.mem_univ _⟩) (by rw [Finset.card_image_of_injOn h2inj, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, Nat.card_Icc]; omega)
      rcases Finset.mem_image.mp (himg.symm ▸ Finset.mem_erase.mpr ⟨inv_ne_zero hg_ne, Finset.mem_univ _⟩) with ⟨r₀, hr₀, hreq⟩
      exact ⟨r₀, hr₀, by have hv := congrArg ZMod.val (show ((2 ^ r₀ * odoGamma1 p j : ℕ) : ZMod p) = 1 by rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hreq, inv_mul_cancel₀ hg_ne]); rwa [ZMod.val_natCast, ZMod.val_one] at hv⟩
    unfold odoR0; rw [dite_eq_left hex]; exact Classical.choose_spec hex
  have hinj : Set.InjOn (odoR0 p) (Finset.Icc 1 (p - 1) : Set ℕ) := fun j₁ hj₁ j₂ hj₂ heq => by
    have hs1 := (hspec j₁ hj₁).2; have hs2 := (hspec j₂ hj₂).2; rw [heq] at hs1; have h1 := Finset.mem_Icc.mp hj₁; have h2 := Finset.mem_Icc.mp hj₂
    have hz : ∀ j, (2 ^ odoR0 p j₂ * odoGamma1 p j) % p = 1 → (2 : ZMod p) ^ odoR0 p j₂ * (odoGamma1 p j : ZMod p) = 1 := fun j h => by simpa [Nat.cast_mul, Nat.cast_pow] using (show ((2 ^ odoR0 p j₂ * odoGamma1 p j : ℕ) : ZMod p) = 1 by rw [← ZMod.natCast_mod, h, Nat.cast_one])
    have hg_eq := mul_left_cancel₀ (pow_ne_zero (odoR0 p j₂) h2ne) ((hz j₁ hs1).trans (hz j₂ hs2).symm)
    rw [odoGamma1_eq_mul_kap hp hp_odd (by omega), odoGamma1_eq_mul_kap hp hp_odd (by omega), ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul] at hg_eq
    simpa [ZMod.val_natCast_of_lt (by omega : j₁ < p), ZMod.val_natCast_of_lt (by omega : j₂ < p)] using congrArg ZMod.val (mul_right_cancel₀ hkn hg_eq)
  refine ⟨fun j hj => (hspec j hj).1, hinj, fun x hx => ?_⟩
  have himg : (Finset.Icc 1 (p - 1)).image (odoR0 p) = Finset.Icc 1 (p - 1) := Finset.eq_of_subset_of_card_le (fun _ hy => by rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩; exact (hspec j hj).1) (by rw [Finset.card_image_of_injOn hinj])
  rcases Finset.mem_image.mp (himg.symm ▸ hx) with ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

/-- **Theorem 3 (`odoTruncStep_haar_conservation`):** Exact Haar conservation `E_Haar[L_{p, α}^{(k)} 1] = 1`. -/
theorem odoTruncStep_haar_conservation {p k : ℕ} {α : ℝ} {g : ℕ → ℕ} (hp : p.Prime) (hord2 : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hk : 1 ≤ k) (hα : 0 < α) :
    ((p ^ k : ℕ) : ℝ)⁻¹ * ∑ u ∈ Finset.range (p ^ k), odoTruncStep p α k g (fun _ => 1) u = 1 := by
  set qodo := (2 : ℝ) ^ (-((p - 1 : ℕ) : ℝ) * α); have hp2 := hp.two_le; have hqodo_lt1 : qodo < 1 := two_rpow_neg_lt_one (by omega) hα
  have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos; have hqn_ne : qodo ^ p ^ k ≠ 1 := (pow_lt_one₀ (Real.rpow_pos_of_pos (by norm_num) _).le hqodo_lt1 (by omega)).ne
  unfold odoTruncStep; rw [cyclicResolvent_sum hpk_pos hqodo_lt1.ne hqn_ne]
  have hpk_sp : p ^ k = p * p ^ (k - 1) := by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hsrc : ∑ v ∈ Finset.range (p ^ k), (if v % p ≠ 0 then rank1Weight p α (odoR0 p v) * 1 else 0) = ((p ^ (k - 1) : ℕ) : ℝ) * ∑ j ∈ Finset.Icc 1 (p - 1), rank1Weight p α (odoR0 p j) := by
    have hmaps : ∀ v ∈ (Finset.range (p ^ k)).filter (fun v => v % p ≠ 0), v % p ∈ Finset.Icc 1 (p - 1) := fun v hv => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_filter.mp hv).2; omega, by have := Nat.mod_lt v hp.pos; omega⟩
    rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
    have hjl := Finset.mem_Icc.mp hj
    have hfilt : ((Finset.range (p ^ k)).filter (fun v => v % p ≠ 0)).filter (fun v => v % p = j) = (Finset.range (p ^ k)).filter (fun v => v % p = j) := by ext v; simp only [Finset.mem_filter]; exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, by omega⟩, h3⟩⟩
    have hcard : ((Finset.range (p ^ k)).filter (fun v => v % p = j)).card = p ^ (k - 1) := (Finset.card_bij (fun v _ => v / p) (fun v hv => Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (hpk_sp ▸ Finset.mem_range.mp (Finset.mem_filter.mp hv).1)))
      (fun v₁ hv₁ v₂ hv₂ heq => by rw [← Nat.div_add_mod v₁ p, ← Nat.div_add_mod v₂ p, heq, (Finset.mem_filter.mp hv₁).2, (Finset.mem_filter.mp hv₂).2])
      (fun q hq => ⟨p * q + j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hpk_sp]; calc p * q + j < p * q + p := by omega
        _ = p * (q + 1) := by ring
        _ ≤ p * p ^ (k - 1) := Nat.mul_le_mul_left p (Finset.mem_range.mp hq)), by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]⟩, by rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]⟩)).trans (Finset.card_range _)
    rw [hfilt, Finset.sum_congr rfl fun v hv => show rank1Weight p α (odoR0 p v) * 1 = rank1Weight p α (odoR0 p j) by rw [mul_one]; congr 1; unfold odoR0 odoGamma1; rw [(Finset.mem_filter.mp hv).2, Nat.mod_eq_of_lt (by omega : j < p)], Finset.sum_const, hcard, nsmul_eq_mul]
  have hbij := odoR0_bijOn hp hord2
  have hsum_r : ∑ j ∈ Finset.Icc 1 (p - 1), rank1Weight p α (odoR0 p j) = (p : ℝ) * (1 - qodo) := by
    rw [Finset.sum_bij (fun j _ => odoR0 p j) (fun _ hj => hbij.mapsTo hj) (fun _ h1 _ h2 h => hbij.injOn h1 h2 h) (fun _ hr => by rcases hbij.surjOn hr with ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩) (fun _ _ => rfl)]
    unfold rank1Weight; rw [← Finset.mul_sum]; set q := (2 : ℝ) ^ (-α); have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hidx : ∑ r ∈ Finset.Icc 1 (p - 1), (2 : ℝ) ^ (-((r : ℕ) : ℝ) * α) = ∑ t ∈ Finset.range (p - 1), q * q ^ t :=
      Finset.sum_bij (fun r _ => r - 1) (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega)) (fun _ h1 _ h2 h => by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
        (fun t ht => ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩, by omega⟩) (fun r hr => by have h1 := (Finset.mem_Icc.mp hr).1; rw [← pow_succ', show r - 1 + 1 = r by omega]; dsimp [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring)
    have h2a : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα; have hq_eq : q = ((2 : ℝ) ^ α)⁻¹ := Real.rpow_neg (by norm_num) α
    rw [hidx, ← Finset.mul_sum, geom_sum_eq hq_lt1.ne, show q ^ (p - 1) = qodo by dsimp [q, qodo]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring,
      show q * ((qodo - 1) / (q - 1)) = q * ((1 - qodo) / (1 - q)) by rw [← neg_div_neg_eq (qodo - 1) (q - 1), neg_sub, neg_sub]]
    have h1 : ((2 : ℝ) ^ α - 1) * q = 1 - q := by rw [hq_eq, sub_mul, mul_inv_cancel₀ (by linarith), one_mul]
    rw [mul_assoc, ← mul_assoc ((2 : ℝ) ^ α - 1) q, h1, mul_div_cancel₀ _ (sub_pos.mpr hq_lt1).ne']
  rw [hsrc, hsum_r]; have hpk_r : ((p ^ (k - 1) : ℕ) : ℝ) * (p : ℝ) = ((p ^ k : ℕ) : ℝ) := by exact_mod_cast (by linarith [hpk_sp] : p ^ (k - 1) * p = p ^ k)
  rw [show ((p ^ k : ℕ) : ℝ)⁻¹ * ((1 - qodo)⁻¹ * (((p ^ (k - 1) : ℕ) : ℝ) * ((p : ℝ) * (1 - qodo)))) = ((p ^ k : ℕ) : ℝ)⁻¹ * ((1 - qodo)⁻¹ * ((((p ^ (k - 1) : ℕ) : ℝ) * (p : ℝ)) * (1 - qodo))) by ring, hpk_r]
  field_simp [(Nat.cast_pos.mpr (by omega : 0 < p ^ k)).ne', (sub_pos.mpr hqodo_lt1).ne']

/-- **Theorem 5 (`odoTruncStep_mod_wrapping_identity`):** Mod-`p^k` wrapping invariance, resolvent equation, and finite-`k` eigenvalue Haar-mean guardrail. -/
theorem odoTruncStep_mod_wrapping_identity {p k : ℕ} {α : ℝ} {g : ℕ → ℕ} {f : ℕ → ℝ} (hp : p.Prime) (hα : 0 < α) :
    let qodo := (2 : ℝ) ^ (-((p - 1 : ℕ) : ℝ) * α)
    (∀ u : ℕ, odoTruncStep p α k g f (u % p ^ k) = odoTruncStep p α k g f u) ∧
    (∀ u : ℕ, odoTruncStep p α k g (fun w => f (w % p ^ k)) u = odoTruncStep p α k g f u) ∧
    (∀ u : ℕ, odoTruncStep p α k g f u - qodo * odoTruncStep p α k g f ((u + 1) % p ^ k) = if u % p ^ k % p ≠ 0 then rank1Weight p α (odoR0 p (u % p ^ k)) * f (g (u % p ^ k) % p ^ k) else 0) ∧
    (∀ lam : ℝ, (∀ u ∈ Finset.range (p ^ k), odoTruncStep p α k g f u = lam * f u) → lam * (((p ^ k : ℕ) : ℝ)⁻¹ * ∑ u ∈ Finset.range (p ^ k), f u) = ((p ^ k : ℕ) : ℝ)⁻¹ * (1 - qodo)⁻¹ * ∑ v ∈ Finset.range (p ^ k), if v % p ≠ 0 then rank1Weight p α (odoR0 p v) * f (g v % p ^ k) else 0) := by
  intro qodo; have hp2 := hp.two_le; have hqodo_lt1 : qodo < 1 := two_rpow_neg_lt_one (by omega) hα
  have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos; have hqn_ne : qodo ^ p ^ k ≠ 1 := (pow_lt_one₀ (Real.rpow_pos_of_pos (by norm_num) _).le hqodo_lt1 (by omega)).ne
  refine ⟨fun _ => by unfold odoTruncStep cyclicResolvent; congr 1; exact Finset.sum_congr rfl fun _ _ => by rw [Nat.mod_add_mod],
    fun _ => by unfold odoTruncStep cyclicResolvent; congr 1; exact Finset.sum_congr rfl fun _ _ => by simp only [Nat.mod_mod],
    fun u => cyclicResolvent_resolvent_eq hpk_pos hqn_ne u, fun lam heig => ?_⟩
  have hmean := congrArg (((p ^ k : ℕ) : ℝ)⁻¹ * ·) ((Finset.sum_congr rfl heig).trans (Finset.mul_sum ..).symm); unfold odoTruncStep at hmean; rw [cyclicResolvent_sum hpk_pos hqodo_lt1.ne hqn_ne] at hmean; linarith

/-! ## 6. Theorem 4: Exact `ord_p(2)`-Periodic Residue Decomposition (`DE-0437`) -/

private lemma oddChildDest_mul2_mod_p {p B : ℕ} {c : ℤ} {σ : ℕ → ℕ} {u w m : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 1 ≤ B) (hpol : IsPolicyLift p B σ)
    (hu : u ∈ coprimeModP p B) (hmatch : oddChildDest p c (B + 1) w = (2 ^ m * σ u) % p ^ (B + 1)) : ((2 : ℤ) ^ (m + 1) * (u : ℤ)) ≡ c [ZMOD (p : ℤ)] := by
  have hcast : ((oddChildDest p c (B + 1) w : ℕ) : ℤ) = ((p : ℤ) * (w : ℤ) + c) * (inv2Mod p (B + 1) : ℤ) % ((p ^ (B + 1) : ℕ) : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (pow_pos hp.pos (B + 1)).ne'))
  have h2inv : (2 : ℤ) * (inv2Mod p (B + 1) : ℤ) = ((p ^ (B + 1) : ℕ) : ℤ) + 1 := by
    have hodd : ∀ n : ℕ, p ^ n % 2 = 1 := fun n => by induction n with | zero => simp | succ n ih => rw [pow_succ, Nat.mul_mod, ih, hp_odd]
    exact_mod_cast (show 2 * inv2Mod p (B + 1) = p ^ (B + 1) + 1 by unfold inv2Mod; have := hodd (B + 1); omega)
  have h1 : (2 : ℤ) * ((oddChildDest p c (B + 1) w : ℕ) : ℤ) ≡ ((p : ℤ) * (w : ℤ) + c) * ((2 : ℤ) * (inv2Mod p (B + 1) : ℤ)) [ZMOD ((p ^ (B + 1) : ℕ) : ℤ)] := by rw [hcast, Int.ModEq, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]; congr 1; ring
  have h2 : ((p : ℤ) * (w : ℤ) + c) * ((2 : ℤ) * (inv2Mod p (B + 1) : ℤ)) ≡ (p : ℤ) * (w : ℤ) + c [ZMOD ((p ^ (B + 1) : ℕ) : ℤ)] := by rw [h2inv, Int.ModEq]; simp [Int.mul_add, Int.add_emod, Int.mul_emod]
  have h4 : ((2 * ((2 ^ m * σ u) % p ^ (B + 1)) : ℕ) : ℤ) ≡ (2 : ℤ) ^ (m + 1) * (σ u : ℤ) [ZMOD ((p ^ (B + 1) : ℕ) : ℤ)] := by rw [Int.ModEq, show (2 : ℤ) ^ (m + 1) * (σ u : ℤ) = (2 : ℤ) * ((2 ^ m * σ u : ℕ) : ℤ) by push_cast; ring]; push_cast; rw [Int.mul_emod 2 (_ % _), Int.emod_emod, ← Int.mul_emod]
  have hσ_p : (σ u : ℤ) ≡ (u : ℤ) [ZMOD (p : ℤ)] := by exact_mod_cast (show σ u ≡ u [MOD p] from by change σ u % p = u % p; rw [← Nat.mod_mod_of_dvd (σ u) (dvd_pow_self p (by omega : B ≠ 0)), (hpol u hu).2])
  exact ((Int.ModEq.refl ((2 : ℤ) ^ (m + 1))).mul hσ_p).symm.trans (((h4.symm.trans ((show (2 : ℤ) * ((oddChildDest p c (B + 1) w : ℕ) : ℤ) = ((2 * ((2 ^ m * σ u) % p ^ (B + 1)) : ℕ) : ℤ) by rw [hmatch]; push_cast; ring) ▸ (h1.trans h2))).of_dvd (by exact_mod_cast dvd_pow_self p (by omega : B + 1 ≠ 0))).trans (by rw [Int.ModEq]; simp [Int.add_emod]))

/-- **Theorem 4 (`doob_mass_ord_p_two_residue_decomp`):** Exact `tsum` geometric wrap, total mass `1`, and `d₀ = orderOf (2 : ZMod p)`-periodic residue decomposition of `P_Doob(k = m)`. -/
theorem doob_mass_ord_p_two_residue_decomp {p B D d₀ Q : ℕ} {c : ℤ} {σ : ℕ → ℕ} {α R : ℝ} {ν v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hB : 1 ≤ B) (hD_eq : D = d₀ * Q) (hd₀ : 1 ≤ d₀) (hQ : 1 ≤ Q) (hα : 0 < α)
    (hordp : orderOf (2 : ZMod p) = d₀) (hpowD : 2 ^ D % p ^ (B + 1) = 1 % p ^ (B + 1)) (hpol : IsPolicyLift p B σ) (heig : IsPerronEigenpair p c B D σ α ν v R) :
    (∀ m < D, HasSum (fun t : ℕ => doobMassExact p c B σ ν v R α (m + t * D)) (doobMassWrap p c B D σ ν v R α m)) ∧
    (∑ m ∈ Finset.range D, doobMassWrap p c B D σ ν v R α m = 1) ∧
    (∀ r ∈ Finset.range d₀, ∑ s ∈ Finset.range Q, doobMassWrap p c B D σ ν v R α (r + s * d₀) = ∑ u ∈ (coprimeModP p B).filter (fun u : ℕ => ((2 : ℤ) ^ (r + 1) * (u : ℤ)) ≡ c [ZMOD (p : ℤ)]), ν u * v u) := by
  have : Fact p.Prime := ⟨hp⟩; have hD_pos : 1 ≤ D := hD_eq ▸ Nat.mul_pos hd₀ hQ
  have hswap : ∀ (M : Finset ℕ), ∑ m ∈ M, doobMassWrap p c B D σ ν v R α m = ∑ u ∈ coprimeModP p B, ∑ w ∈ coprimeModP p B, ∑ m ∈ M, doobBranchProb p c B D σ ν v R α u w m := fun M => by
    unfold doobMassWrap doobBranchProb; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨fun m _ => ?_, (hswap _).trans (doobBranchProb_sum_eq_one heig), fun r hr => ?_⟩
  · set qD := (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α); set coef : ℝ := (p : ℝ) ^ α * (2 : ℝ) ^ (-((1 + m : ℕ) : ℝ) * α) / R * ∑ u ∈ coprimeModP p B, ∑ w ∈ coprimeModP p B, branchInd p c B σ u w m * (ν u * v w)
    have hgeom := (hasSum_geometric_of_lt_one (Real.rpow_pos_of_pos (by norm_num) _).le (two_rpow_neg_lt_one hD_pos hα)).mul_left coef
    have hwrap : coef * (1 - qD)⁻¹ = doobMassWrap p c B D σ ν v R α m := by dsimp only [coef, qD]; unfold doobMassWrap branchWeight; ring
    rw [← hwrap]; refine hgeom.congr_fun fun t => ?_; dsimp only [coef, qD]; unfold doobMassExact branchInd
    have hpm : ∀ u : ℕ, (2 ^ (m + t * D) * σ u) % p ^ (B + 1) = (2 ^ m * σ u) % p ^ (B + 1) := fun u => ((by rw [show m + t * D = m + D * t by ring, pow_add 2 m (D * t), pow_mul 2 D t]; simpa using (Nat.ModEq.refl (2 ^ m)).mul ((show 2 ^ D ≡ 1 [MOD p ^ (B + 1)] from hpowD).pow t) : 2 ^ (m + t * D) ≡ 2 ^ m [MOD p ^ (B + 1)])).mul_right (σ u)
    simp_rw [hpm]; rw [show (2 : ℝ) ^ (-((1 + (m + t * D) : ℕ) : ℝ) * α) = (2 : ℝ) ^ (-((1 + m : ℕ) : ℝ) * α) * ((2 : ℝ) ^ (-((D : ℕ) : ℝ) * α)) ^ t by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring]; ring
  · have h2d0 : ((2 : ℤ) ^ d₀) ≡ 1 [ZMOD (p : ℤ)] := by have hv := congrArg ZMod.val (show ((2 ^ d₀ : ℕ) : ZMod p) = 1 by rw [← hordp]; simp [Nat.cast_pow]); simp only [ZMod.val_natCast, ZMod.val_one] at hv; exact_mod_cast (show 2 ^ d₀ ≡ 1 [MOD p] by rw [Nat.ModEq, hv, Nat.mod_eq_of_lt hp.one_lt])
    have hclass : ∀ u ∈ coprimeModP p B, ∀ w m, oddChildDest p c (B + 1) w = (2 ^ m * σ u) % p ^ (B + 1) → (m % d₀ = r ↔ ((2 : ℤ) ^ (r + 1) * (u : ℤ)) ≡ c [ZMOD (p : ℤ)]) := fun u hu w m hm => by
      have hcong := oddChildDest_mul2_mod_p hp hp_odd hB hpol hu hm
      have hmp : (2 : ℤ) ^ (m + 1) ≡ (2 : ℤ) ^ (m % d₀ + 1) [ZMOD (p : ℤ)] := by
        calc _ = ((2 : ℤ) ^ d₀) ^ (m / d₀) * (2 : ℤ) ^ (m % d₀ + 1) := by rw [← pow_mul, ← pow_add]; congr 1; have := Nat.div_add_mod m d₀; omega
          _ ≡ 1 ^ (m / d₀) * (2 : ℤ) ^ (m % d₀ + 1) [ZMOD (p : ℤ)] := (h2d0.pow _).mul (Int.ModEq.refl _)
          _ = _ := by simp
      have hcong' := (hmp.mul (Int.ModEq.refl (u : ℤ))).symm.trans hcong
      refine ⟨fun hmr => hmr ▸ hcong', fun hrc => ?_⟩
      have hune : (u : ZMod p) ≠ 0 := fun hz => (Finset.mem_filter.mp hu).2 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff u p).mp hz))
      have h1 := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hcong'; have h2 := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hrc; push_cast at h1 h2; rw [pow_succ, pow_succ] at *
      exact eq_of_pow_eq_of_lt_orderOf hp hp_odd hordp (Nat.mod_lt m hd₀) (Finset.mem_range.mp hr) (mul_right_cancel₀ (two_ne_zero_zmod hp hp_odd) (mul_right_cancel₀ hune (h1.trans h2.symm)))
    have hset : (Finset.range Q).image (fun s => r + s * d₀) = (Finset.range D).filter (fun m => m % d₀ = r) := by
      ext m; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun ⟨s, hs, h⟩ => h ▸ ⟨by rw [hD_eq]; have := Finset.mem_range.mp hr; nlinarith, by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]⟩,
             fun ⟨hmD, hmr⟩ => ⟨m / d₀, (Nat.div_lt_iff_lt_mul hd₀).mpr (by rw [hD_eq] at hmD; linarith [mul_comm d₀ Q]), by have := Nat.div_add_mod m d₀; rw [hmr, mul_comm d₀] at this; omega⟩⟩
    rw [← Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hd₀ (Nat.add_left_cancel h)), hset, hswap, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u hu => ?_
    by_cases huc : ((2 : ℤ) ^ (r + 1) * (u : ℤ)) ≡ c [ZMOD (p : ℤ)]
    · simp only [huc, ↓reduceIte]; rw [← doob_sum_wm_eq_pi heig hu]; exact Finset.sum_congr rfl fun w _ => by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun m _ => by
          by_cases hmr : m % d₀ = r
          · simp only [hmr, ↓reduceIte]
          · simp only [hmr, ↓reduceIte]; unfold doobBranchProb branchInd; split_ifs with hm
            · exfalso; exact hmr ((hclass u hu w m hm).mpr huc)
            · simp
    · simp only [huc, ↓reduceIte]; exact Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun m hm => by
        unfold doobBranchProb branchInd; split_ifs with hmatch
        · exfalso; exact huc ((hclass u hu w m hmatch).mp (Finset.mem_filter.mp hm).2)
        · simp

/-! ## 7. Non-Vacuity Witnesses & Bundled Flagship Theorem (`SB #672`) -/

private lemma orderOf_two_mod_eq_of_pair {n m a b : ℕ} (hm : 0 < m) (hdvd : orderOf (2 : ZMod n) ∣ m) (h1 : (2 : ZMod n) ^ a ≠ 1) (h2 : (2 : ZMod n) ^ b ≠ 1)
    (hsub : ∀ k ∈ Finset.range (m + 1), 0 < k → k ∣ m → k ≠ m → k ∣ a ∨ k ∣ b) : orderOf (2 : ZMod n) = m := by
  have hle := Nat.le_of_dvd hm hdvd; have hpos := Nat.pos_of_dvd_of_pos hdvd hm; by_contra hne
  rcases hsub _ (Finset.mem_range.mpr (by omega)) hpos hdvd hne with ⟨q, hq⟩ | ⟨q, hq⟩ <;> [exact h1 (by rw [hq, pow_mul, pow_orderOf_eq_one, one_pow]); exact h2 (by rw [hq, pow_mul, pow_orderOf_eq_one, one_pow])]
/-- Non-vacuity witness: `p = 3` satisfies `orderOf (2 : ZMod (3 ^ 2)) = 3 * (3 - 1)`. -/
lemma orderOf_two_mod_three_sq : orderOf (2 : ZMod (3 ^ 2)) = 3 * (3 - 1) := orderOf_two_mod_eq_of_pair (n := 9) (m := 6) (a := 2) (b := 3) (by decide) (orderOf_dvd_of_pow_eq_one (by decide)) (by decide) (by decide) (by decide)
/-- Non-vacuity witness: `p = 5` satisfies `orderOf (2 : ZMod (5 ^ 2)) = 5 * (5 - 1)`. -/
lemma orderOf_two_mod_five_sq : orderOf (2 : ZMod (5 ^ 2)) = 5 * (5 - 1) := orderOf_two_mod_eq_of_pair (n := 25) (m := 20) (a := 4) (b := 10) (by decide) (orderOf_dvd_of_pow_eq_one (by decide)) (by decide) (by decide) (by decide)

/-- **Bundled Flagship Theorem (`bellman_hellmann_feynman_green_kubo_poisson_core`, `SB #672`):** Combines all 5 unconditional non-closing Side-A theorems (`collatz_conjecture_closed = false`). -/
theorem bellman_hellmann_feynman_green_kubo_poisson_core :
    (∀ {p B D : ℕ} {c : ℤ} {σ : ℕ → ℕ} {α : ℝ} {ν v : ℝ → ℕ → ℝ} {R : ℝ → ℝ} {ν' v' : ℕ → ℝ} {R' : ℝ}, p.Prime → 1 ≤ D → 0 < α → (∀ᶠ x in 𝓝 α, IsPerronEigenpair p c B D σ x (ν x) (v x) (R x)) → (∀ u ∈ coprimeModP p B, HasDerivAt (fun x => ν x u) (ν' u) α) → (∀ u ∈ coprimeModP p B, HasDerivAt (fun x => v x u) (v' u) α) → HasDerivAt R R' α →
      HasDerivAt (fun x => Real.log (R x)) (Real.log p - (1 + doobMeanK p c B D σ (ν α) (v α) (R α) α) * Real.log 2) α ∧ HasDerivAt (fun x => Real.log (R x / kirchhoffLam p x)) (-(doobMeanK p c B D σ (ν α) (v α) (R α) α - 1 / ((2 : ℝ) ^ α - 1)) * Real.log 2) α) ∧
    (∀ {p B D : ℕ} {c : ℤ} {σ : ℕ → ℕ} {α : ℝ} {ν v : ℝ → ℕ → ℝ} {R : ℝ → ℝ} {ν' v' : ℕ → ℝ} {R' : ℝ}, p.Prime → 1 ≤ D → 0 < α → (∀ᶠ x in 𝓝 α, IsPerronEigenpair p c B D σ x (ν x) (v x) (R x)) → (∀ u ∈ coprimeModP p B, HasDerivAt (fun x => ν x u) (ν' u) α) → (∀ u ∈ coprimeModP p B, HasDerivAt (fun x => v x u) (v' u) α) → HasDerivAt R R' α →
      ∃ g : ℕ → ℝ, (∑ u ∈ coprimeModP p B, ν α u * v α u * g u = 0) ∧ (∀ u ∈ coprimeModP p B, g u - markovApply (coprimeModP p B) (doobMarkov p c B D σ (v α) (R α) α) g u = doobCondMean1 p c B D σ (v α) (R α) α u - doobMeanK p c B D σ (ν α) (v α) (R α) α) ∧ HasDerivAt (fun x => Real.log p - (1 + doobMeanK p c B D σ (ν x) (v x) (R x) x) * Real.log 2) ((Real.log 2) ^ 2 * doobMartingaleVar p c B D σ (ν α) (v α) g (R α) α) α ∧ doobMartingaleVar p c B D σ (ν α) (v α) g (R α) α = doobVarK p c B D σ (ν α) (v α) (R α) α + 2 * doobCrossCov p c B D σ (ν α) (v α) g (R α) α ∧ 0 < (Real.log 2) ^ 2 * doobMartingaleVar p c B D σ (ν α) (v α) g (R α) α) ∧
    (∀ {p B D : ℕ} {c : ℤ} {σ : ℕ → ℕ} {α R C ρ : ℝ} {ν v g : ℕ → ℝ}, IsPerronEigenpair p c B D σ α ν v R → (∀ u ∈ coprimeModP p B, g u - markovApply (coprimeModP p B) (doobMarkov p c B D σ v R α) g u = doobCondMean1 p c B D σ v R α u - doobMeanK p c B D σ ν v R α) → 0 ≤ C → 0 ≤ ρ → ρ < 1 → (∀ N, ∀ u ∈ coprimeModP p B, |markovPow (coprimeModP p B) (doobMarkov p c B D σ v R α) N g u| ≤ C * ρ ^ N) → HasSum (fun j => doobCovLagNext p c B D σ ν v R α j) (doobCrossCov p c B D σ ν v g R α)) ∧
    (∀ {p k : ℕ} {α : ℝ} {g : ℕ → ℕ}, p.Prime → orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) → 1 ≤ k → 0 < α → ((p ^ k : ℕ) : ℝ)⁻¹ * ∑ u ∈ Finset.range (p ^ k), odoTruncStep p α k g (fun _ => 1) u = 1) ∧
    (∀ {p B D d₀ Q : ℕ} {c : ℤ} {σ : ℕ → ℕ} {α R : ℝ} {ν v : ℕ → ℝ}, p.Prime → p % 2 = 1 → 1 ≤ B → D = d₀ * Q → 1 ≤ d₀ → 1 ≤ Q → 0 < α → orderOf (2 : ZMod p) = d₀ → 2 ^ D % p ^ (B + 1) = 1 % p ^ (B + 1) → IsPolicyLift p B σ → IsPerronEigenpair p c B D σ α ν v R →
      (∀ m < D, HasSum (fun t : ℕ => doobMassExact p c B σ ν v R α (m + t * D)) (doobMassWrap p c B D σ ν v R α m)) ∧ (∑ m ∈ Finset.range D, doobMassWrap p c B D σ ν v R α m = 1) ∧ (∀ r ∈ Finset.range d₀, ∑ s ∈ Finset.range Q, doobMassWrap p c B D σ ν v R α (r + s * d₀) = ∑ u ∈ (coprimeModP p B).filter (fun u : ℕ => ((2 : ℤ) ^ (r + 1) * (u : ℤ)) ≡ c [ZMOD (p : ℤ)]), ν u * v u)) ∧
    (∀ {p k : ℕ} {α : ℝ} {g : ℕ → ℕ} {f : ℕ → ℝ}, p.Prime → 0 < α → let qodo := (2 : ℝ) ^ (-((p - 1 : ℕ) : ℝ) * α)
      (∀ u : ℕ, odoTruncStep p α k g f (u % p ^ k) = odoTruncStep p α k g f u) ∧ (∀ u : ℕ, odoTruncStep p α k g (fun w => f (w % p ^ k)) u = odoTruncStep p α k g f u) ∧ (∀ u : ℕ, odoTruncStep p α k g f u - qodo * odoTruncStep p α k g f ((u + 1) % p ^ k) = if u % p ^ k % p ≠ 0 then rank1Weight p α (odoR0 p (u % p ^ k)) * f (g (u % p ^ k) % p ^ k) else 0) ∧ (∀ lam : ℝ, (∀ u ∈ Finset.range (p ^ k), odoTruncStep p α k g f u = lam * f u) → lam * (((p ^ k : ℕ) : ℝ)⁻¹ * ∑ u ∈ Finset.range (p ^ k), f u) = ((p ^ k : ℕ) : ℝ)⁻¹ * (1 - qodo)⁻¹ * ∑ v ∈ Finset.range (p ^ k), if v % p ≠ 0 then rank1Weight p α (odoR0 p v) * f (g v % p ^ k) else 0)) :=
  ⟨fun hp hD hα heig hν hv hR => hellmann_feynman_first_deriv hp hD hα heig hν hv hR, fun hp hD hα heig hν hv hR => second_deriv_log_R_green_kubo_poisson hp hD hα heig hν hv hR, fun heig hpois hC hρ0 hρ1 hgeom => green_kubo_hasSum_of_geometric_mixing heig hpois hC hρ0 hρ1 hgeom, fun hp hord hk hα => odoTruncStep_haar_conservation hp hord hk hα, fun hp ho hB hDeq hd₀ hQ hα hord hpowD hpol heig => doob_mass_ord_p_two_residue_decomp hp ho hB hDeq hd₀ hQ hα hord hpowD hpol heig, fun hp hα => odoTruncStep_mod_wrapping_identity hp hα⟩

end
end CollatzAnalytic.BellmanHellmannFeynmanGreenKubo
/- APAF Bioinformatics | BellmanHellmannFeynmanGreenKubo.lean | Approved | 2026-12-26 -/
