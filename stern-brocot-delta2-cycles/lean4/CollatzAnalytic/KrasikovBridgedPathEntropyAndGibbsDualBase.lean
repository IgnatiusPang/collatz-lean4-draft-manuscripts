/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumBase
import CollatzAnalytic.KrasikovColdSublevelLegendreAndSB677BinomialCore

/-!
# Bridged-Path Gibbs Equality, Local Dimension Split, & `SB #677` Zero-Entropy Contrast (`SB #709` Base)

Unconditional, non-closing Side-A information-theoretic and variational identities
(`collatz_conjecture_closed = false`; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; zero legacy `#613`/`#614`/`#689`/`#686` hub imports; zero private helper clones):

1. **Part A.1 (Exact Bridged-Path Gibbs Equality & Local Dimension Split):**
   For any finite non-empty fibre `F : Finset α`, positive action weights
   `P(w) = C * exp(-β * S(w))` (`C > 0`), total mass `Z = ∑_{w ∈ F} P(w) > 0`, and posterior
   `p(w) = P(w) / Z`: exact Gibbs equality `log Z = H(p) + log C - β * E_p[S]`, exact Gibbs
   variational identity `H(q) + log C - β * E_q[S] = log Z - KL(q ‖ p)` with strict equality iff
   `q = p` on `F`, and exact local dimension decomposition `d_M(F) = E_M(F) - h_path(F)`
   (plus the Syracuse specialisation `C = (2^α - 1)^M`, `β = α * log 2`).
2. **Part A.2 (Exact 1-Step Forward Mixture Recursions & Geometric Tail Folding):**
   Chain rule `H(mixture) = H(branch) + ∑_k p_k H(child_k)`, additive energy recursion
   `E_S(mixture) = ∑_k p_k (step_k + E_S(child_k))`, and exact geometric-tail `HasSum` mean,
   entropy, and Gibbs identity matching Wave L32's exact cyclic-scan folding oracle.
3. **Part A.3 (`SB #677` Singleton-Fibre Zero-Entropy Contrast & Certified `p = 3, 5` Witnesses):**
   Whenever every residue fibre has cardinality `1` (as on the `SB #677` `det1` base-`p` tree),
   `H(p) = 0`, `h_path = 0`, and `d_M = E_M` identically, with certified `p = 3, M = 4` and
   `p = 5, M = 3` witnesses at `c = 1/100`.

Scope note: Side-A unconditional identities on finite path fibres; does not prove `Q1` or close
Collatz (`collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.KrasikovBridgedPathEntropyAndGibbsDualBase

noncomputable section

open scoped BigOperators
open Real
open CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumBase
open CollatzAnalytic.KrasikovColdSublevelLegendreAndSB677BinomialCore

/-! ## 1. Finite-Fibre Entropy, Expectation, KL Divergence, & Gibbs Weights -/

/-- Shannon entropy on a finite set `F`: `H_F(p) = - ∑_{w ∈ F} p(w) * log p(w)`. -/
def finShannon {α : Type*} (F : Finset α) (p : α → ℝ) : ℝ :=
  - ∑ w ∈ F, p w * Real.log (p w)

/-- Finite expectation on `F`: `E_F[p; f] = ∑_{w ∈ F} p(w) * f(w)`. -/
def finExpect {α : Type*} (F : Finset α) (p f : α → ℝ) : ℝ :=
  ∑ w ∈ F, p w * f w

/-- Finite-set KL divergence `KL_F(q ‖ p) = ∑_{w ∈ F} q(w) * log(q(w) / p(w))`. -/
def finKL {α : Type*} (F : Finset α) (q p : α → ℝ) : ℝ :=
  ∑ w ∈ F, q w * Real.log (q w / p w)

/-- Gibbs path weight `P(w) = C * exp(-β * S(w))`. -/
def gibbsWeight {α : Type*} (C β : ℝ) (S : α → ℝ) (w : α) : ℝ :=
  C * Real.exp (-β * S w)

/-- Partition function (fibre mass) `Z_F = ∑_{w ∈ F} C * exp(-β * S(w))`. -/
def gibbsZ {α : Type*} (F : Finset α) (C β : ℝ) (S : α → ℝ) : ℝ :=
  ∑ w ∈ F, gibbsWeight C β S w

/-- Posterior distribution `p_F(w) = P(w) / Z_F` on fibre `F`. -/
def gibbsPost {α : Type*} (F : Finset α) (C β : ℝ) (S : α → ℝ) (w : α) : ℝ :=
  gibbsWeight C β S w / gibbsZ F C β S

/-- Local dimension of a fibre mass `Z` at base `p` and depth `M`: `1 - log Z / (M * log p)`. -/
def localDimOfMass (p M : ℕ) (Z : ℝ) : ℝ :=
  1 - Real.log Z / ((M : ℝ) * Real.log (p : ℝ))

/-- Normalised bridged-path entropy rate `h_path = H / (M * log p)`. -/
def pathEntropyRate (p M : ℕ) (H : ℝ) : ℝ :=
  H / ((M : ℝ) * Real.log (p : ℝ))

/-- Energetic cost dimension `E_M = 1 - (log C - β * E_S) / (M * log p)`. -/
def energyCostDim (p M : ℕ) (C β E_S : ℝ) : ℝ :=
  1 - (Real.log C - β * E_S) / ((M : ℝ) * Real.log (p : ℝ))

/-- Exact compatibility bridge to `SB #698`'s `shannonEntropy` on `Fin n`. -/
theorem finShannon_univ_eq_shannonEntropy {n : ℕ} (p : Fin n → ℝ) :
    finShannon Finset.univ p = shannonEntropy p := by
  unfold finShannon shannonEntropy
  rfl

/-- Pointwise Gibbs inequality term: for `q ≥ 0` and `p > 0`, `q * log(p / q) ≤ p - q`,
with strict inequality whenever `q ≠ p`. -/
lemma mul_log_div_le_sub {q p : ℝ} (hq : 0 ≤ q) (hp : 0 < p) :
    q * Real.log (p / q) ≤ p - q := by
  rcases hq.eq_or_lt with rfl | hq_pos
  · simp [hp.le]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hp hq_pos)
    have hmul := mul_le_mul_of_nonneg_left hlog hq_pos.le
    have hrhs : q * (p / q - 1) = p - q := by field_simp [hq_pos.ne']
    linarith

lemma mul_log_div_lt_sub_of_ne {q p : ℝ} (hq : 0 ≤ q) (hp : 0 < p) (hne : q ≠ p) :
    q * Real.log (p / q) < p - q := by
  rcases hq.eq_or_lt with rfl | hq_pos
  · simp [hp]
  · have hdiv_ne : p / q ≠ 1 := fun h1 => hne ((div_eq_one_iff_eq hq_pos.ne').mp h1).symm
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hp hq_pos) hdiv_ne
    have hmul := mul_lt_mul_of_pos_left hlog hq_pos
    have hrhs : q * (p / q - 1) = p - q := by field_simp [hq_pos.ne']
    linarith

/-- Non-negativity of `finKL` for any probability distribution `q ≥ 0` and strictly positive
probability distribution `p > 0` on `F`. -/
theorem finKL_nonneg {α : Type*} {F : Finset α} {q p : α → ℝ}
    (hq : ∀ w ∈ F, 0 ≤ q w) (hp : ∀ w ∈ F, 0 < p w)
    (hq_sum : ∑ w ∈ F, q w = 1) (hp_sum : ∑ w ∈ F, p w = 1) :
    0 ≤ finKL F q p := by
  have hneg : -finKL F q p ≤ 0 := by
    unfold finKL
    rw [← Finset.sum_neg_distrib]
    calc ∑ w ∈ F, -(q w * Real.log (q w / p w))
        = ∑ w ∈ F, q w * Real.log (p w / q w) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [← mul_neg, ← Real.log_inv, inv_div]
      _ ≤ ∑ w ∈ F, (p w - q w) :=
            Finset.sum_le_sum fun w hw => mul_log_div_le_sub (hq w hw) (hp w hw)
      _ = (∑ w ∈ F, p w) - ∑ w ∈ F, q w := Finset.sum_sub_distrib _ _
      _ = 0 := by rw [hp_sum, hq_sum, sub_self]
  linarith

/-- Strict equality characterisation for `finKL`: `KL_F(q ‖ p) = 0 ↔ ∀ w ∈ F, q w = p w`. -/
theorem finKL_eq_zero_iff {α : Type*} {F : Finset α} {q p : α → ℝ}
    (hq : ∀ w ∈ F, 0 ≤ q w) (hp : ∀ w ∈ F, 0 < p w)
    (hq_sum : ∑ w ∈ F, q w = 1) (hp_sum : ∑ w ∈ F, p w = 1) :
    finKL F q p = 0 ↔ ∀ w ∈ F, q w = p w := by
  constructor
  · intro hzero w hw
    by_contra hne
    have hsum_lt : ∑ x ∈ F, q x * Real.log (p x / q x) < ∑ x ∈ F, (p x - q x) :=
      Finset.sum_lt_sum (fun x hx => mul_log_div_le_sub (hq x hx) (hp x hx))
        ⟨w, hw, mul_log_div_lt_sub_of_ne (hq w hw) (hp w hw) hne⟩
    have hlhs : ∑ x ∈ F, q x * Real.log (p x / q x) = -finKL F q p := by
      unfold finKL
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [← mul_neg, ← Real.log_inv, inv_div]
    rw [hlhs, Finset.sum_sub_distrib, hp_sum, hq_sum, sub_self, hzero, neg_zero] at hsum_lt
    exact lt_irrefl 0 hsum_lt
  · intro heq
    unfold finKL
    refine Finset.sum_eq_zero fun w hw => ?_
    rw [heq w hw, div_self (hp w hw).ne', Real.log_one, mul_zero]

/-- Non-negativity of Shannon entropy for any probability distribution `q ≥ 0` summing to `1`. -/
theorem finShannon_nonneg {α : Type*} {F : Finset α} {q : α → ℝ}
    (hq : ∀ w ∈ F, 0 ≤ q w) (hq_sum : ∑ w ∈ F, q w = 1) :
    0 ≤ finShannon F q := by
  unfold finShannon
  have hle : ∑ w ∈ F, q w * Real.log (q w) ≤ 0 := by
    refine Finset.sum_nonpos fun w hw => ?_
    have hq_le1 : q w ≤ 1 := by
      calc q w ≤ ∑ x ∈ F, q x := Finset.single_le_sum hq hw
        _ = 1 := hq_sum
    exact mul_nonpos_of_nonneg_of_nonpos (hq w hw) (Real.log_nonpos (hq w hw) hq_le1)
  linarith

lemma gibbsWeight_pos {α : Type*} {C : ℝ} (hC : 0 < C) (β : ℝ) (S : α → ℝ) (w : α) :
    0 < gibbsWeight C β S w :=
  mul_pos hC (Real.exp_pos _)

lemma gibbsZ_pos {α : Type*} {F : Finset α} (hF : F.Nonempty) {C : ℝ} (hC : 0 < C)
    (β : ℝ) (S : α → ℝ) :
    0 < gibbsZ F C β S :=
  Finset.sum_pos (fun w _ => gibbsWeight_pos hC β S w) hF

lemma gibbsPost_pos {α : Type*} {F : Finset α} (hF : F.Nonempty) {C : ℝ} (hC : 0 < C)
    (β : ℝ) (S : α → ℝ) (w : α) :
    0 < gibbsPost F C β S w :=
  div_pos (gibbsWeight_pos hC β S w) (gibbsZ_pos hF hC β S)

lemma gibbsPost_sum_one {α : Type*} {F : Finset α} (hF : F.Nonempty) {C : ℝ} (hC : 0 < C)
    (β : ℝ) (S : α → ℝ) :
    ∑ w ∈ F, gibbsPost F C β S w = 1 := by
  unfold gibbsPost
  rw [← Finset.sum_div]
  exact div_self (gibbsZ_pos hF hC β S).ne'

lemma log_gibbsPost {α : Type*} {F : Finset α} (hF : F.Nonempty) {C : ℝ} (hC : 0 < C)
    (β : ℝ) (S : α → ℝ) (w : α) :
    Real.log (gibbsPost F C β S w) = Real.log C - β * S w - Real.log (gibbsZ F C β S) := by
  unfold gibbsPost gibbsWeight
  rw [Real.log_div (mul_pos hC (Real.exp_pos _)).ne' (gibbsZ_pos hF hC β S).ne',
      Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-! ## 2. Exact Bridged-Path Gibbs Equality, Variational Principle, & Local Dimension Split -/

/-- **Exact Gibbs Variational Identity:** for any probability distribution `q ≥ 0` on `F`,
`H_F(q) + log C - β * E_q[S] = log Z_F - KL_F(q ‖ p_F)`. -/
theorem bridged_path_gibbs_variational_eq {α : Type*} {F : Finset α} (hF : F.Nonempty)
    {C : ℝ} (hC : 0 < C) (β : ℝ) (S : α → ℝ) {q : α → ℝ}
    (hq_sum : ∑ w ∈ F, q w = 1) :
    finShannon F q + Real.log C - β * finExpect F q S =
      Real.log (gibbsZ F C β S) - finKL F q (gibbsPost F C β S) := by
  have hp_pos : ∀ w, 0 < gibbsPost F C β S w := gibbsPost_pos hF hC β S
  have hlog_pt : ∀ w ∈ F,
      q w * Real.log (q w / gibbsPost F C β S w) =
        q w * Real.log (q w) - q w * Real.log C + β * (q w * S w) +
          q w * Real.log (gibbsZ F C β S) := fun w _ => by
    rcases eq_or_ne (q w) 0 with h0 | hne
    · simp [h0]
    · rw [Real.log_div hne (hp_pos w).ne', log_gibbsPost hF hC β S w]
      ring
  have hkl : finKL F q (gibbsPost F C β S) =
      -finShannon F q - Real.log C + β * finExpect F q S + Real.log (gibbsZ F C β S) := by
    unfold finKL finShannon finExpect
    rw [Finset.sum_congr rfl hlog_pt,
        Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, hq_sum, one_mul, one_mul]
    ring
  linarith

/-- **Exact Bridged-Path Gibbs Equality:**
`log Z_F = H_F(p_F) + log C - β * E_{p_F}[S]`. -/
theorem bridged_path_gibbs_identity {α : Type*} {F : Finset α} (hF : F.Nonempty)
    {C : ℝ} (hC : 0 < C) (β : ℝ) (S : α → ℝ) :
    Real.log (gibbsZ F C β S) =
      finShannon F (gibbsPost F C β S) + Real.log C -
        β * finExpect F (gibbsPost F C β S) S := by
  have hp_sum := gibbsPost_sum_one hF hC β S
  have hvar := bridged_path_gibbs_variational_eq hF hC β S hp_sum
  have hkl0 : finKL F (gibbsPost F C β S) (gibbsPost F C β S) = 0 :=
    (finKL_eq_zero_iff (fun w _ => (gibbsPost_pos hF hC β S w).le)
      (fun w _ => gibbsPost_pos hF hC β S w) hp_sum hp_sum).mpr fun _ _ => rfl
  linarith

/-- **Gibbs Variational Inequality:** for every probability distribution `q ≥ 0` on `F`,
`H_F(q) + log C - β * E_q[S] ≤ log Z_F`. -/
theorem bridged_path_gibbs_variational_le {α : Type*} {F : Finset α} (hF : F.Nonempty)
    {C : ℝ} (hC : 0 < C) (β : ℝ) (S : α → ℝ) {q : α → ℝ}
    (hq : ∀ w ∈ F, 0 ≤ q w) (hq_sum : ∑ w ∈ F, q w = 1) :
    finShannon F q + Real.log C - β * finExpect F q S ≤ Real.log (gibbsZ F C β S) := by
  have hvar := bridged_path_gibbs_variational_eq hF hC β S hq_sum
  have hkl := finKL_nonneg hq (fun w _ => gibbsPost_pos hF hC β S w) hq_sum
    (gibbsPost_sum_one hF hC β S)
  linarith

/-- **Gibbs Variational Equality Characterisation:** equality holds iff `q = p_F` on `F`. -/
theorem bridged_path_gibbs_variational_eq_iff {α : Type*} {F : Finset α} (hF : F.Nonempty)
    {C : ℝ} (hC : 0 < C) (β : ℝ) (S : α → ℝ) {q : α → ℝ}
    (hq : ∀ w ∈ F, 0 ≤ q w) (hq_sum : ∑ w ∈ F, q w = 1) :
    finShannon F q + Real.log C - β * finExpect F q S = Real.log (gibbsZ F C β S) ↔
      ∀ w ∈ F, q w = gibbsPost F C β S w := by
  have hvar := bridged_path_gibbs_variational_eq hF hC β S hq_sum
  have hkl_iff := finKL_eq_zero_iff hq (fun w _ => gibbsPost_pos hF hC β S w) hq_sum
    (gibbsPost_sum_one hF hC β S)
  constructor
  · intro heq; exact hkl_iff.mp (by linarith)
  · intro hpt; linarith [hkl_iff.mpr hpt]

/-- **Exact Local Dimension Split:** `d_M(F) = E_M(F) - h_path(F)`. -/
theorem bridged_path_local_dim_split {α : Type*} {F : Finset α} (hF : F.Nonempty)
    {p M : ℕ} (hp : 1 < p) (hM : 0 < M) {C : ℝ} (hC : 0 < C) (β : ℝ) (S : α → ℝ) :
    localDimOfMass p M (gibbsZ F C β S) =
      energyCostDim p M C β (finExpect F (gibbsPost F C β S) S) -
        pathEntropyRate p M (finShannon F (gibbsPost F C β S)) := by
  have hden : 0 < (M : ℝ) * Real.log (p : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hM) (Real.log_pos (by exact_mod_cast hp))
  unfold localDimOfMass energyCostDim pathEntropyRate
  rw [bridged_path_gibbs_identity hF hC β S]
  field_simp [hden.ne']
  ring

/-- **Syracuse Specialisation (`C = (2^α - 1)^M`, `β = α * log 2`):** matches Wave L32's exact
`log ν_M(u) = H_path(M, u) + M * log(2^α - 1) - α * (log 2) * E_S(M, u)` and `d_M = E_M - h_path`. -/
theorem syracuse_gibbs_and_local_dim_split {α : Type*} {F : Finset α} (hF : F.Nonempty)
    {p M : ℕ} (hp : 1 < p) (hM : 0 < M) {a : ℝ} (ha : 0 < a) (S : α → ℝ) :
    let C := ((2 : ℝ) ^ a - 1) ^ M
    let β := a * Real.log 2
    Real.log (gibbsZ F C β S) =
      finShannon F (gibbsPost F C β S) + (M : ℝ) * Real.log ((2 : ℝ) ^ a - 1) -
        a * Real.log 2 * finExpect F (gibbsPost F C β S) S ∧
    localDimOfMass p M (gibbsZ F C β S) =
      energyCostDim p M C β (finExpect F (gibbsPost F C β S) S) -
        pathEntropyRate p M (finShannon F (gibbsPost F C β S)) := by
  have h2a_gt1 : (1 : ℝ) < (2 : ℝ) ^ a := Real.one_lt_rpow one_lt_two ha
  have hC : 0 < ((2 : ℝ) ^ a - 1) ^ M := pow_pos (sub_pos.mpr h2a_gt1) M
  refine ⟨?_, bridged_path_local_dim_split hF hp hM hC (a * Real.log 2) S⟩
  rw [bridged_path_gibbs_identity hF hC (a * Real.log 2) S, Real.log_pow]

/-! ## 3. Exact 1-Step Forward Mixture Recursions & Geometric Tail Folding -/

/-- **Mixture Chain Rule for Shannon Entropy:**
`H(mixture) = H(branch) + ∑_{k ∈ B} p_k * H(child_k)`. -/
theorem finShannon_mixture_chain_rule {ι γ : Type*} [DecidableEq ι] [DecidableEq γ]
    (B : Finset ι) (F_c : ι → Finset γ) (p_b : ι → ℝ) (p_c : ι → γ → ℝ)
    (hp_c_pos : ∀ k ∈ B, ∀ w ∈ F_c k, 0 < p_c k w)
    (hp_c_sum : ∀ k ∈ B, ∑ w ∈ F_c k, p_c k w = 1) :
    finShannon (B.sigma F_c) (fun x => p_b x.1 * p_c x.1 x.2) =
      finShannon B p_b + ∑ k ∈ B, p_b k * finShannon (F_c k) (p_c k) := by
  have hinner : ∀ k ∈ B,
      -(∑ w ∈ F_c k, (p_b k * p_c k w) * Real.log (p_b k * p_c k w)) =
        -(p_b k * Real.log (p_b k)) + p_b k * finShannon (F_c k) (p_c k) := fun k hk => by
    rcases eq_or_ne (p_b k) 0 with h0 | hne
    · simp [h0]
    · have hpt : ∀ w ∈ F_c k,
          (p_b k * p_c k w) * Real.log (p_b k * p_c k w) =
            (p_b k * Real.log (p_b k)) * p_c k w +
              p_b k * (p_c k w * Real.log (p_c k w)) := fun w hw => by
        rw [Real.log_mul hne (hp_c_pos k hk w hw).ne']
        ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, hp_c_sum k hk, mul_one]
      unfold finShannon
      ring
  unfold finShannon
  rw [Finset.sum_sigma, ← Finset.sum_neg_distrib, Finset.sum_congr rfl hinner,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rfl

/-- **Mixture Recursion for Expected Action:**
`E_S(mixture) = ∑_{k ∈ B} p_k * (step_k + E_S(child_k))`. -/
theorem finExpect_mixture_eq {ι γ : Type*} [DecidableEq ι] [DecidableEq γ]
    (B : Finset ι) (F_c : ι → Finset γ) (p_b : ι → ℝ) (p_c : ι → γ → ℝ)
    (step_c : ι → ℝ) (S_c : ι → γ → ℝ)
    (hp_c_sum : ∀ k ∈ B, ∑ w ∈ F_c k, p_c k w = 1) :
    finExpect (B.sigma F_c) (fun x => p_b x.1 * p_c x.1 x.2)
      (fun x => step_c x.1 + S_c x.1 x.2) =
      ∑ k ∈ B, p_b k * (step_c k + finExpect (F_c k) (p_c k) (S_c k)) := by
  unfold finExpect
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hpt : ∀ w ∈ F_c k,
      p_b k * p_c k w * (step_c k + S_c k w) =
        p_b k * (step_c k * p_c k w) + p_b k * (p_c k w * S_c k w) := fun w _ => by ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, hp_c_sum k hk, mul_one]
  ring

/-- Mean of a folded geometric tail with stride `m` and ratio `r`: `m * r / (1 - r)`. -/
def geomTailMean (m : ℕ) (r : ℝ) : ℝ :=
  (m : ℝ) * r / (1 - r)

/-- Shannon entropy of a geometric distribution `Geom(1 - r)`:
`-log(1 - r) - r * log(r) / (1 - r)`. -/
def geomTailEntropy (r : ℝ) : ℝ :=
  -Real.log (1 - r) - r * Real.log r / (1 - r)

/-- Total mass of the geometric tail equals `1`. -/
theorem geomTail_hasSum_prob {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun j : ℕ => (1 - r) * r ^ j) 1 := by
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (1 - r)
  have h1 : (1 - r) * (1 - r)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  simpa only [h1] using h

/-- Exact mean of the folded geometric tail with stride `m`: `∑' j, (1 - r) r^j (j m) = m r / (1 - r)`. -/
theorem geomTail_hasSum_mean (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun j : ℕ => (1 - r) * r ^ j * ((j : ℝ) * (m : ℝ))) (geomTailMean m r) := by
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact hr1
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left ((1 - r) * (m : ℝ))
  have hval : (1 - r) * (m : ℝ) * (r / (1 - r) ^ 2) = geomTailMean m r := by
    unfold geomTailMean
    have hne : 1 - r ≠ 0 := by linarith
    field_simp [hne]
  rw [hval] at h
  refine h.congr_fun fun j => by ring

/-- Exact Shannon entropy of the folded geometric tail:
`∑' j, -((1 - r) r^j) log((1 - r) r^j) = -log(1 - r) - r log r / (1 - r)`. -/
theorem geomTail_hasSum_entropy {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasSum (fun j : ℕ => -((1 - r) * r ^ j) * Real.log ((1 - r) * r ^ j))
      (geomTailEntropy r) := by
  have h1r : 0 < 1 - r := by linarith
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0.le]; exact hr1
  have hA := (geomTail_hasSum_prob hr0.le hr1).mul_left (-Real.log (1 - r))
  have hB := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left (-(1 - r) * Real.log r)
  have hsum := hA.add hB
  have hval : -Real.log (1 - r) * 1 + -(1 - r) * Real.log r * (r / (1 - r) ^ 2) =
      geomTailEntropy r := by
    unfold geomTailEntropy
    field_simp [h1r.ne']
    ring
  rw [hval] at hsum
  refine hsum.congr_fun fun j => ?_
  rw [Real.log_mul h1r.ne' (pow_pos hr0 j).ne', Real.log_pow]
  ring

/-- **Exact Geometric Tail Gibbs Identity:** for `r = q ^ m` (`0 < q < 1`, `m ≥ 1`),
`log(1 / (1 - r)) = H_geom(r) + (log q) * E_geom(m, r)`. -/
theorem geomTail_gibbs_identity {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let r := q ^ m
    Real.log (1 / (1 - r)) = geomTailEntropy r + Real.log q * geomTailMean m r := by
  intro r
  have hr1 : 1 - r ≠ 0 := by
    have : q ^ m < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
    linarith
  unfold geomTailEntropy geomTailMean
  rw [show r = q ^ m from rfl, Real.log_pow, one_div, Real.log_inv]
  field_simp [hr1]
  ring

/-- **Folded 1-Step Gibbs Mixture Recursion:** combines the branch mixture chain rule with
the exact folded geometric tail `(geomTailMean m (q ^ m), geomTailEntropy (q ^ m))`. -/
theorem folded_mixture_gibbs_step {ι γ : Type*} [DecidableEq ι] [DecidableEq γ]
    (B : Finset ι) (F_c : ι → Finset γ) (p_b : ι → ℝ) (p_c : ι → γ → ℝ)
    (b_step : ι → ℝ) (S_c : ι → γ → ℝ) (m : ℕ) (q : ℝ)
    (hp_b_sum : ∑ k ∈ B, p_b k = 1)
    (hp_c_pos : ∀ k ∈ B, ∀ w ∈ F_c k, 0 < p_c k w)
    (hp_c_sum : ∀ k ∈ B, ∑ w ∈ F_c k, p_c k w = 1) :
    let r := q ^ m
    finShannon (B.sigma F_c) (fun x => p_b x.1 * p_c x.1 x.2) + geomTailEntropy r =
      ∑ k ∈ B, p_b k * (-Real.log (p_b k) + geomTailEntropy r + finShannon (F_c k) (p_c k)) ∧
    finExpect (B.sigma F_c) (fun x => p_b x.1 * p_c x.1 x.2)
      (fun x => b_step x.1 + geomTailMean m r + S_c x.1 x.2) =
      ∑ k ∈ B, p_b k * (b_step k + geomTailMean m r + finExpect (F_c k) (p_c k) (S_c k)) := by
  intro r
  constructor
  · rw [finShannon_mixture_chain_rule B F_c p_b p_c hp_c_pos hp_c_sum]
    unfold finShannon
    have hrhs : ∑ k ∈ B, p_b k * (-Real.log (p_b k) + geomTailEntropy r +
        -(∑ w ∈ F_c k, p_c k w * Real.log (p_c k w))) =
      -(∑ k ∈ B, p_b k * Real.log (p_b k)) +
        (∑ k ∈ B, p_b k) * geomTailEntropy r +
        ∑ k ∈ B, p_b k * -(∑ w ∈ F_c k, p_c k w * Real.log (p_c k w)) := by
      have hpt : ∀ k ∈ B, p_b k * (-Real.log (p_b k) + geomTailEntropy r +
          -(∑ w ∈ F_c k, p_c k w * Real.log (p_c k w))) =
        -(p_b k * Real.log (p_b k)) + p_b k * geomTailEntropy r +
          p_b k * -(∑ w ∈ F_c k, p_c k w * Real.log (p_c k w)) := fun k _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_neg_distrib, ← Finset.sum_mul]
    rw [hrhs, hp_b_sum, one_mul]
    ring
  · exact finExpect_mixture_eq B F_c p_b p_c (fun k => b_step k + geomTailMean m r) S_c hp_c_sum

/-! ## 4. Exact `SB #677` Singleton-Fibre Zero-Entropy Contrast & Certified Witnesses -/

/-- A singleton probability distribution has identically zero Shannon entropy. -/
theorem finShannon_singleton {α : Type*} (w₀ : α) {q : α → ℝ} (hq : q w₀ = 1) :
    finShannon {w₀} q = 0 := by
  unfold finShannon
  simp [hq]

/-- On any singleton fibre `F = {w₀}`, the Gibbs posterior is identically `1`, the bridged-path
entropy vanishes (`H_F = 0`, `h_path = 0`), and `d_M = E_M` identically. -/
theorem gibbs_singleton_fibre_zero_entropy {α : Type*} (w₀ : α)
    {p M : ℕ} (hp : 1 < p) (hM : 0 < M) {C : ℝ} (hC : 0 < C) (β : ℝ) (S : α → ℝ) :
    gibbsPost {w₀} C β S w₀ = 1 ∧
    finShannon {w₀} (gibbsPost {w₀} C β S) = 0 ∧
    pathEntropyRate p M (finShannon {w₀} (gibbsPost {w₀} C β S)) = 0 ∧
    localDimOfMass p M (gibbsZ {w₀} C β S) =
      energyCostDim p M C β (finExpect {w₀} (gibbsPost {w₀} C β S) S) := by
  have hpost : gibbsPost {w₀} C β S w₀ = 1 := by
    unfold gibbsPost gibbsZ
    simp [div_self (gibbsWeight_pos hC β S w₀).ne']
  have hH : finShannon {w₀} (gibbsPost {w₀} C β S) = 0 := finShannon_singleton w₀ hpost
  have hrate : pathEntropyRate p M (finShannon {w₀} (gibbsPost {w₀} C β S)) = 0 := by
    unfold pathEntropyRate; rw [hH, zero_div]
  have hsplit := bridged_path_local_dim_split (Finset.singleton_nonempty w₀) hp hM hC β S
  rw [hrate, sub_zero] at hsplit
  exact ⟨hpost, hH, hrate, hsplit⟩

/-- **`SB #677` `det1` Singleton-Fibre Zero-Entropy Theorem:** reusing `SB #704`
`sb677ProdWeight` and `sb677_mean_eq_one`, the normalised weights `ν_M(u) = H_M(u) / p^M` sum to `1`
and every unique-path fibre `{u}` has `h_path(u) = 0` and `d_M(u) = E_M(u)` identically. -/
theorem sb677_singleton_fibre_zero_entropy {p M : ℕ} (hp : 2 ≤ p) (hM : 0 < M)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (∑ u : Fin M → Fin p, sb677ProdWeight p M c u / ((p : ℝ) ^ M) = 1) ∧
    (∀ u : Fin M → Fin p,
      let S : (Fin M → Fin p) → ℝ := fun v => -Real.log (sb677ProdWeight p M c v)
      gibbsPost {u} 1 1 S u = 1 ∧
      finShannon {u} (gibbsPost {u} 1 1 S) = 0 ∧
      pathEntropyRate p M (finShannon {u} (gibbsPost {u} 1 1 S)) = 0 ∧
      localDimOfMass p M (sb677ProdWeight p M c u) =
        energyCostDim p M 1 1 (finExpect {u} (gibbsPost {u} 1 1 S) S)) := by
  constructor
  · have hmean := sb677_mean_eq_one (M := M) hp c
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hmean
    rw [← Finset.sum_div]
    simpa using hmean
  · intro u
    let S : (Fin M → Fin p) → ℝ := fun v => -Real.log (sb677ProdWeight p M c v)
    have hsing := gibbs_singleton_fibre_zero_entropy u (by omega : 1 < p) hM one_pos 1 S
    have hZ : gibbsZ {u} 1 1 S = sb677ProdWeight p M c u := by
      unfold gibbsZ gibbsWeight
      simp only [Finset.sum_singleton, one_mul, neg_mul, S, neg_neg]
      exact Real.exp_log (sb677ProdWeight_pos hp hc0 hc1 u)
    rw [hZ] at hsing
    exact hsing

/-- **Certified `SB #677` Zero-Entropy Witnesses (`p = 3, M = 4` and `p = 5, M = 3`, `c = 1/100`):**
matches Wave L32's `exact_gibbs_verify.json` (`sum_nu_err = 0`, `max_abs_h_path = 0`,
`w_hi = 299/200` and `499/400`). -/
theorem sb677_certified_zero_entropy_p3_p5 :
    sb677WHi 3 (1 / 100 : ℝ) = 299 / 200 ∧
    sb677WHi 5 (1 / 100 : ℝ) = 499 / 400 ∧
    (∑ u : Fin 4 → Fin 3, sb677ProdWeight 3 4 (1 / 100 : ℝ) u / (3 : ℝ) ^ 4 = 1) ∧
    (∀ u : Fin 4 → Fin 3,
      let S : (Fin 4 → Fin 3) → ℝ := fun v => -Real.log (sb677ProdWeight 3 4 (1 / 100 : ℝ) v)
      pathEntropyRate 3 4 (finShannon {u} (gibbsPost {u} 1 1 S)) = 0) ∧
    (∑ u : Fin 3 → Fin 5, sb677ProdWeight 5 3 (1 / 100 : ℝ) u / (5 : ℝ) ^ 3 = 1) ∧
    (∀ u : Fin 3 → Fin 5,
      let S : (Fin 3 → Fin 5) → ℝ := fun v => -Real.log (sb677ProdWeight 5 3 (1 / 100 : ℝ) v)
      pathEntropyRate 5 3 (finShannon {u} (gibbsPost {u} 1 1 S)) = 0) := by
  have h3 := sb677_singleton_fibre_zero_entropy (p := 3) (M := 4) (c := 1 / 100)
    (by decide) (by decide) (by norm_num) (by norm_num)
  have h5 := sb677_singleton_fibre_zero_entropy (p := 5) (M := 3) (c := 1 / 100)
    (by decide) (by decide) (by norm_num) (by norm_num)
  exact ⟨by unfold sb677WHi; norm_num, by unfold sb677WHi; norm_num,
    h3.1, fun u => (h3.2 u).2.2.1, h5.1, fun u => (h5.2 u).2.2.1⟩

end

end CollatzAnalytic.KrasikovBridgedPathEntropyAndGibbsDualBase

-- APAF Bioinformatics | KrasikovBridgedPathEntropyAndGibbsDualBase.lean | Approved | 2026-12-27