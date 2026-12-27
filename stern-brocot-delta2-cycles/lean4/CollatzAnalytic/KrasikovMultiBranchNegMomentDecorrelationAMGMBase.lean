/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Multi-Branch Negative-Moment Decorrelation, Participation Ratio & Affine Shift (`SB #706` Base)

Unconditional, non-closing Side-A foundations (`collatz_conjecture_closed = false`; zero
`sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides; pure Mathlib, zero legacy
`#613`/`#614`/`#689` or `#686` imports):

1. **Part A.1 (Weighted AM-GM negative-moment decorrelation):**
   - Finite cross-space weighted AM-GM bound `weighted_amgm_neg_moment_bound` for any finite
     `U_prev`, `U_next`, positive `H : U_prev → ℝ`, branch maps `g : Fin r → U_next → U_prev`,
     positive weights `w : Fin r → ℝ` (`W = ∑ i, w i`, `p_i = w_i / W`), and `q > 0`.
   - Exact equality `weighted_amgm_neg_moment_eq_of_geom_mean` when `H_next` equals the weighted
     geometric mean `W * ∏ i, H(g i u) ^ p_i`.
   - `r = 2`, equal-weight (`p₁ = p₂ = 1/2`) specialisation `amgm_pair_eq_neg_moment_bound`
     and exact rational-weight `q = 2` form `amgm_pair_q2_rational_bound`.
2. **Part A.2 (Exact `r = 2` equal-weight participation-ratio identity):**
   - `log_kappaPairEq_decomp`:
     `log κ = log |U_prev| + (log N_eff_pair - 2 * log N_eff_single) - q * pairGap`
     with exact bounds `1 ≤ N_eff_single ≤ |U_prev|`, `1 ≤ N_eff_pair ≤ |U_next|`,
     `0 ≤ pairGap`, and the resulting large-`q` collapse lower bound.
3. **Part A.3 (Exact Haar-marginal affine shift `A_Δ(v) = 2^Δ v + (2^Δ - 1)/p`):**
   - Bijectivity on `ZMod (p ^ M)` for every odd prime `p`, all `M ≥ 1`, and all `Δ`.
   - Exact branch-shift identity `branchG p M (k + Δ) u = A_Δ (branchG p M k u)`.
   - `100%` `mod p` disjointness at `Δ = ord_p(2)` (plus skipping `0 mod p` for `p ≥ 3`).
   - `100%` `mod p^2` disjointness and anti-adjacency (while preserving `mod p` and Haar
     coprimality) at `Δ = p * ord_p(2)` for every non-Wieferich odd prime `p`.
   - Certified `p = 3` (`Δ = 2, 6`, `7 mod 9` anti-adjacency) and `p = 5` (`Δ = 4, 20`) witnesses.
-/

namespace CollatzAnalytic.KrasikovMultiBranchNegMomentDecorrelationAMGMBase

noncomputable section

open scoped BigOperators Classical

/-! ## 1. Part A.1: Finite Weighted AM-GM Negative-Moment Decorrelation -/

/-- Sum of positive branch weights `W = ∑ i : Fin r, w i`. -/
def branchWeightSum {r : ℕ} (w : Fin r → ℝ) : ℝ := ∑ i : Fin r, w i

/-- Normalised branch probability vector `p_i = w_i / W`. -/
def branchProb {r : ℕ} (w : Fin r → ℝ) (i : Fin r) : ℝ := w i / branchWeightSum w

/-- Uniform finite-set average `|U|⁻¹ ∑ u : U, f u`. -/
def avgOver {U : Type*} [Fintype U] (f : U → ℝ) : ℝ :=
  (∑ u : U, f u) / (Fintype.card U : ℝ)

/-- Cross-space negative-moment decorrelation factor
`κ = E_{u ∈ U_next}[∏_i H(g_i u)^(-q p_i)] / ∏_i E_{v ∈ U_prev}[H(v)^(-q p_i)]`. -/
def kappaCross {U_prev U_next : Type*} [Fintype U_prev] [Fintype U_next]
    {r : ℕ} (H : U_prev → ℝ) (g : Fin r → U_next → U_prev)
    (pvec : Fin r → ℝ) (q : ℝ) : ℝ :=
  avgOver (fun u : U_next => ∏ i : Fin r, (H (g i u)) ^ (-q * pvec i)) /
    ∏ i : Fin r, avgOver (fun v : U_prev => (H v) ^ (-q * pvec i))

/-- Same-space decorrelation factor `κ` (specialising `kappaCross` to `U_prev = U_next`). -/
def kappaFactor {U : Type*} [Fintype U] {r : ℕ}
    (H : U → ℝ) (g : Fin r → U → U) (pvec : Fin r → ℝ) (q : ℝ) : ℝ :=
  kappaCross H g pvec q

/-- Equal-weight `r = 2` cross-space decorrelation factor at exponent `q`. -/
def kappaPairEqCross {U_prev U_next : Type*} [Fintype U_prev] [Fintype U_next]
    (H : U_prev → ℝ) (g₁ g₂ : U_next → U_prev) (q : ℝ) : ℝ :=
  avgOver (fun u : U_next => (H (g₁ u) * H (g₂ u)) ^ (-(q / 2))) /
    (avgOver (fun v : U_prev => (H v) ^ (-(q / 2)))) ^ 2

/-- Equal-weight `r = 2` same-space decorrelation factor at exponent `q`. -/
def kappaPairEq {U : Type*} [Fintype U] (H : U → ℝ) (g₁ g₂ : U → U) (q : ℝ) : ℝ :=
  kappaPairEqCross H g₁ g₂ q

lemma branchWeightSum_pos {r : ℕ} (hr : 0 < r) {w : Fin r → ℝ} (hw : ∀ i, 0 < w i) :
    0 < branchWeightSum w :=
  Finset.sum_pos (fun i _ => hw i) ⟨⟨0, hr⟩, Finset.mem_univ _⟩

lemma branchProb_pos {r : ℕ} (hr : 0 < r) {w : Fin r → ℝ} (hw : ∀ i, 0 < w i) (i : Fin r) :
    0 < branchProb w i := div_pos (hw i) (branchWeightSum_pos hr hw)

lemma branchProb_sum_eq_one {r : ℕ} (hr : 0 < r) {w : Fin r → ℝ} (hw : ∀ i, 0 < w i) :
    ∑ i : Fin r, branchProb w i = 1 := by
  unfold branchProb branchWeightSum; rw [← Finset.sum_div]
  exact div_self (branchWeightSum_pos hr hw).ne'

lemma avgOver_pos {U : Type*} [Fintype U] [Nonempty U] {f : U → ℝ} (hf : ∀ u, 0 < f u) :
    0 < avgOver f :=
  div_pos (Finset.sum_pos (fun u _ => hf u) Finset.univ_nonempty)
    (by exact_mod_cast Fintype.card_pos (α := U))

lemma avgOver_le_avgOver {U : Type*} [Fintype U] {f g : U → ℝ} (h : ∀ u, f u ≤ g u) :
    avgOver f ≤ avgOver g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => h u) (Nat.cast_nonneg _)

lemma avgOver_const_mul {U : Type*} [Fintype U] (c : ℝ) (f : U → ℝ) :
    avgOver (fun u => c * f u) = c * avgOver f := by
  unfold avgOver; rw [← Finset.mul_sum, mul_div_assoc]

lemma prod_rpow_eq_rpow_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (a : ℝ) : (∏ i ∈ s, f i) ^ a = ∏ i ∈ s, (f i) ^ a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx,
        Real.mul_rpow (hf x (Finset.mem_insert_self _ _))
          (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Pointwise weighted AM-GM lower bound: `W * ∏ i, z_i ^ p_i ≤ ∑ i, w_i * z_i`. -/
lemma weighted_geom_mean_le_weighted_sum {r : ℕ} (hr : 0 < r)
    {w z : Fin r → ℝ} (hw : ∀ i, 0 < w i) (hz : ∀ i, 0 < z i) :
    branchWeightSum w * ∏ i : Fin r, (z i) ^ (branchProb w i) ≤ ∑ i : Fin r, w i * z i := by
  have hW : 0 < branchWeightSum w := branchWeightSum_pos hr hw
  have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ (branchProb w) z
    (fun i _ => (branchProb_pos hr hw i).le) (branchProb_sum_eq_one hr hw) (fun i _ => (hz i).le)
  calc branchWeightSum w * ∏ i : Fin r, (z i) ^ (branchProb w i)
      ≤ branchWeightSum w * ∑ i : Fin r, branchProb w i * z i :=
          mul_le_mul_of_nonneg_left ham hW.le
    _ = ∑ i : Fin r, branchWeightSum w * (branchProb w i * z i) := Finset.mul_sum _ _ _
    _ = ∑ i : Fin r, w i * z i := Finset.sum_congr rfl fun i _ => by
          unfold branchProb; field_simp [hW.ne']

/-- Pointwise weighted AM-GM negative-moment bound:
`(H_next u)^(-q) ≤ W^(-q) * ∏ i, H(g_i u)^(-q * p_i)`. -/
lemma weighted_amgm_pointwise_neg_rpow {U_prev U_next : Type*} {r : ℕ} (hr : 0 < r)
    {H : U_prev → ℝ} (hH : ∀ v, 0 < H v) {H_next : U_next → ℝ}
    {g : Fin r → U_next → U_prev} {w : Fin r → ℝ} (hw : ∀ i, 0 < w i)
    {q : ℝ} (hq : 0 < q) (u : U_next)
    (hstep : ∑ i : Fin r, w i * H (g i u) ≤ H_next u) :
    (H_next u) ^ (-q) ≤
      (branchWeightSum w) ^ (-q) * ∏ i : Fin r, (H (g i u)) ^ (-q * branchProb w i) := by
  have hW : 0 < branchWeightSum w := branchWeightSum_pos hr hw
  have hgp : 0 < branchWeightSum w * ∏ i : Fin r, (H (g i u)) ^ (branchProb w i) :=
    mul_pos hW (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hH (g i u)) _)
  have hpow := Real.rpow_le_rpow_of_nonpos hgp
    ((weighted_geom_mean_le_weighted_sum hr hw (fun i => hH (g i u))).trans hstep)
    (neg_nonpos.mpr hq.le)
  rw [Real.mul_rpow hW.le (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (hH (g i u)) _).le),
      prod_rpow_eq_rpow_prod Finset.univ
        (fun i _ => (Real.rpow_pos_of_pos (hH (g i u)) _).le)] at hpow
  refine hpow.trans_eq (congrArg _ (Finset.prod_congr rfl fun i _ => ?_))
  rw [← Real.rpow_mul (hH (g i u)).le, mul_comm]

/-- **Part A.1 (Main weighted AM-GM negative-moment decorrelation bound):**
`∑_i w_i H(g_i u) ≤ H_next u` implies
`E[H_next^(-q)] ≤ W^(-q) * κ * ∏_i E[H^(-q * p_i)]`. -/
theorem weighted_amgm_neg_moment_bound {U_prev U_next : Type*}
    [Fintype U_prev] [Fintype U_next] [Nonempty U_prev]
    {r : ℕ} (hr : 0 < r) {H : U_prev → ℝ} (hH : ∀ v, 0 < H v) {H_next : U_next → ℝ}
    {g : Fin r → U_next → U_prev} {w : Fin r → ℝ} (hw : ∀ i, 0 < w i)
    {q : ℝ} (hq : 0 < q) (hstep : ∀ u : U_next, ∑ i : Fin r, w i * H (g i u) ≤ H_next u) :
    avgOver (fun u : U_next => (H_next u) ^ (-q)) ≤
      (branchWeightSum w) ^ (-q) * kappaCross H g (branchProb w) q *
        ∏ i : Fin r, avgOver (fun v : U_prev => (H v) ^ (-q * branchProb w i)) := by
  have hden_ne : (∏ i : Fin r, avgOver (fun v : U_prev => (H v) ^ (-q * branchProb w i))) ≠ 0 :=
    (Finset.prod_pos fun i _ => avgOver_pos fun v => Real.rpow_pos_of_pos (hH v) _).ne'
  have havg : avgOver (fun u : U_next => (H_next u) ^ (-q)) ≤
      (branchWeightSum w) ^ (-q) *
        avgOver (fun u : U_next => ∏ i : Fin r, (H (g i u)) ^ (-q * branchProb w i)) := by
    rw [← avgOver_const_mul]
    exact avgOver_le_avgOver fun u => weighted_amgm_pointwise_neg_rpow hr hH hw hq u (hstep u)
  refine havg.trans_eq ?_
  unfold kappaCross
  rw [mul_assoc, div_mul_cancel₀ _ hden_ne]

/-- Exact equality when `H_next u` equals the weighted geometric mean `W * ∏_i H(g_i u)^p_i`. -/
theorem weighted_amgm_neg_moment_eq_of_geom_mean {U_prev U_next : Type*}
    [Fintype U_prev] [Fintype U_next] [Nonempty U_prev]
    {r : ℕ} (hr : 0 < r) {H : U_prev → ℝ} (hH : ∀ v, 0 < H v)
    {g : Fin r → U_next → U_prev} {w : Fin r → ℝ} (hw : ∀ i, 0 < w i) (q : ℝ) :
    avgOver (fun u : U_next =>
      (branchWeightSum w * ∏ i : Fin r, (H (g i u)) ^ (branchProb w i)) ^ (-q)) =
      (branchWeightSum w) ^ (-q) * kappaCross H g (branchProb w) q *
        ∏ i : Fin r, avgOver (fun v : U_prev => (H v) ^ (-q * branchProb w i)) := by
  have hW : 0 < branchWeightSum w := branchWeightSum_pos hr hw
  have hden_ne : (∏ i : Fin r, avgOver (fun v : U_prev => (H v) ^ (-q * branchProb w i))) ≠ 0 :=
    (Finset.prod_pos fun i _ => avgOver_pos fun v => Real.rpow_pos_of_pos (hH v) _).ne'
  have hrew : (fun u : U_next =>
      (branchWeightSum w * ∏ i : Fin r, (H (g i u)) ^ (branchProb w i)) ^ (-q)) =
      (fun u : U_next => (branchWeightSum w) ^ (-q) *
        ∏ i : Fin r, (H (g i u)) ^ (-q * branchProb w i)) := funext fun u => by
    rw [Real.mul_rpow hW.le (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (hH (g i u)) _).le),
        prod_rpow_eq_rpow_prod Finset.univ (fun i _ => (Real.rpow_pos_of_pos (hH (g i u)) _).le)]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => by rw [← Real.rpow_mul (hH (g i u)).le, mul_comm])
  rw [hrew, avgOver_const_mul]
  unfold kappaCross
  rw [mul_assoc, div_mul_cancel₀ _ hden_ne]

/-- Exact equivalence between `kappaPairEqCross` and `kappaCross` for `r = 2`, `p = ![1/2, 1/2]`. -/
lemma kappaPairEqCross_eq_kappaCross {U_prev U_next : Type*} [Fintype U_prev] [Fintype U_next]
    {H : U_prev → ℝ} (hH : ∀ v, 0 < H v) (g₁ g₂ : U_next → U_prev) (q : ℝ) :
    kappaPairEqCross H g₁ g₂ q =
      kappaCross H ![g₁, g₂] ![((1 : ℝ) / 2), ((1 : ℝ) / 2)] q := by
  unfold kappaPairEqCross kappaCross; congr 1
  · congr 1; funext u; rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show -q * ((1 : ℝ) / 2) = -(q / 2) by ring, Real.mul_rpow (hH (g₁ u)).le (hH (g₂ u)).le]
  · rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show -q * ((1 : ℝ) / 2) = -(q / 2) by ring, sq]

/-- Equal-weight `r = 2` specialisation of `weighted_amgm_neg_moment_bound`. -/
theorem amgm_pair_eq_neg_moment_bound {U_prev U_next : Type*}
    [Fintype U_prev] [Fintype U_next] [Nonempty U_prev]
    {H : U_prev → ℝ} (hH : ∀ v, 0 < H v) {H_next : U_next → ℝ}
    {g₁ g₂ : U_next → U_prev} {W₂ q : ℝ} (hW₂ : 0 < W₂) (hq : 0 < q)
    (hstep : ∀ u : U_next, (W₂ / 2) * (H (g₁ u) + H (g₂ u)) ≤ H_next u) :
    avgOver (fun u : U_next => (H_next u) ^ (-q)) ≤
      W₂ ^ (-q) * kappaPairEqCross H g₁ g₂ q *
        (avgOver (fun v : U_prev => (H v) ^ (-(q / 2)))) ^ 2 := by
  let w : Fin 2 → ℝ := ![W₂ / 2, W₂ / 2]
  have hw : ∀ i, 0 < w i := fun i => by fin_cases i <;> dsimp [w] <;> linarith
  have hsum : branchWeightSum w = W₂ := by
    unfold branchWeightSum; rw [Fin.sum_univ_two]; dsimp [w]; ring
  have hprob : branchProb w = ![((1 : ℝ) / 2), ((1 : ℝ) / 2)] := by
    funext i; unfold branchProb; rw [hsum]
    fin_cases i <;> simp [w] <;> field_simp [hW₂.ne']
  have hbound := weighted_amgm_neg_moment_bound (by decide : 0 < 2) hH hw hq
    (g := ![g₁, g₂]) (H_next := H_next) fun u => by
      rw [Fin.sum_univ_two]; simpa [w, mul_add] using hstep u
  rw [hsum, hprob, ← kappaPairEqCross_eq_kappaCross hH g₁ g₂ q] at hbound
  refine hbound.trans_eq ?_
  rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show -q * ((1 : ℝ) / 2) = -(q / 2) by ring, sq]

/-- Exact rational-weight `r = 2, q = 2` AM-GM inequality matching `verify_decorr_exact.py`. -/
theorem amgm_pair_q2_rational_bound {w₁ w₂ h₁ h₂ hnext : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hstep : w₁ * h₁ + w₂ * h₂ ≤ hnext) :
    4 * w₁ * w₂ * h₁ * h₂ ≤ hnext ^ 2 ∧
      (hnext ^ 2)⁻¹ ≤ (4 * w₁ * w₂)⁻¹ * (h₁ * h₂)⁻¹ := by
  have hsq : 4 * w₁ * w₂ * h₁ * h₂ ≤ hnext ^ 2 := by
    nlinarith [sq_nonneg (w₁ * h₁ - w₂ * h₂), show 0 ≤ w₁ * h₁ + w₂ * h₂ by positivity]
  refine ⟨hsq, (inv_anti₀ (by positivity) hsq).trans_eq ?_⟩
  rw [show 4 * w₁ * w₂ * h₁ * h₂ = (4 * w₁ * w₂) * (h₁ * h₂) by ring, mul_inv_rev, mul_comm]

/-! ## 2. Part A.2: Exact `r = 2` Equal-Weight Participation-Ratio Identity -/

/-- Generic finite maximum `max_u f u`. -/
def finMax {W : Type*} [Fintype W] [Nonempty W] (f : W → ℝ) : ℝ :=
  (Finset.univ.image f).max' (Finset.univ_nonempty.image f)

/-- Generic finite minimum `min_u f u`. -/
def finMin {W : Type*} [Fintype W] [Nonempty W] (f : W → ℝ) : ℝ :=
  (Finset.univ.image f).min' (Finset.univ_nonempty.image f)

/-- Generic participation ratio `N_eff(f) = |W| * E[f] / max_u f u`. -/
def partRatio {W : Type*} [Fintype W] [Nonempty W] (f : W → ℝ) : ℝ :=
  (Fintype.card W : ℝ) * avgOver f / finMax f

/-- Single-branch effective participation ratio `N_eff_single(H, q)`. -/
def nEffSingle {U : Type*} [Fintype U] [Nonempty U] (H : U → ℝ) (q : ℝ) : ℝ :=
  partRatio (fun u : U => (H u) ^ (-(q / 2)))

/-- Pair effective participation ratio `N_eff_pair(H, g₁, g₂, q)`. -/
def nEffPair {U_prev U_next : Type*} [Fintype U_next] [Nonempty U_next]
    (H : U_prev → ℝ) (g₁ g₂ : U_next → U_prev) (q : ℝ) : ℝ :=
  partRatio (fun u : U_next => (H (g₁ u) * H (g₂ u)) ^ (-(q / 2)))

/-- Pair logarithmic gap `min_u (log H(g₁ u) + log H(g₂ u))/2 - min_v log H(v)`. -/
def pairGap {U_prev U_next : Type*} [Fintype U_prev] [Fintype U_next]
    [Nonempty U_prev] [Nonempty U_next] (H : U_prev → ℝ) (g₁ g₂ : U_next → U_prev) : ℝ :=
  finMin (fun u : U_next => (Real.log (H (g₁ u)) + Real.log (H (g₂ u))) / 2) -
    finMin (fun v : U_prev => Real.log (H v))

lemma finMax_pos {W : Type*} [Fintype W] [Nonempty W] {f : W → ℝ} (hf : ∀ u, 0 < f u) :
    0 < finMax f := by
  have hm := Finset.max'_mem (Finset.univ.image f) (Finset.univ_nonempty.image f)
  rcases Finset.mem_image.mp hm with ⟨u, _, hu⟩
  unfold finMax; rw [← hu]; exact hf u

lemma one_le_partRatio_le_card {W : Type*} [Fintype W] [Nonempty W]
    {f : W → ℝ} (hf : ∀ u, 0 < f u) :
    1 ≤ partRatio f ∧ partRatio f ≤ (Fintype.card W : ℝ) := by
  have hm_pos : 0 < finMax f := finMax_pos hf
  have hc_pos : (0 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos (α := W)
  have hsum_eq : (Fintype.card W : ℝ) * avgOver f = ∑ u : W, f u := by
    unfold avgOver; field_simp [hc_pos.ne']
  unfold partRatio; rw [hsum_eq]
  constructor
  · have hm := Finset.max'_mem (Finset.univ.image f) (Finset.univ_nonempty.image f)
    rcases Finset.mem_image.mp hm with ⟨u₀, _, hu₀⟩
    have hle := Finset.single_le_sum (fun u _ => (hf u).le) (Finset.mem_univ u₀)
    rw [one_le_div hm_pos]; unfold finMax; linarith
  · have hsum_le : ∑ u : W, f u ≤ (Fintype.card W : ℝ) * finMax f := by
      calc ∑ u : W, f u
          ≤ ∑ _u : W, finMax f := Finset.sum_le_sum fun u _ =>
              Finset.le_max' (Finset.univ.image f) (f u) (Finset.mem_image_of_mem f (Finset.mem_univ u))
        _ = (Fintype.card W : ℝ) * finMax f := by rw [Finset.sum_const, nsmul_eq_mul]; rfl
    exact (div_le_iff₀ hm_pos).mpr hsum_le

lemma log_finMax_rpow_neg {W : Type*} [Fintype W] [Nonempty W]
    {ψ : W → ℝ} (hψ : ∀ u, 0 < ψ u) {q : ℝ} (hq : 0 < q) :
    Real.log (finMax (fun u : W => (ψ u) ^ (-q))) = -q * finMin (fun u : W => Real.log (ψ u)) := by
  refine le_antisymm ?_ ?_
  · have hm := Finset.max'_mem (Finset.univ.image (fun u : W => (ψ u) ^ (-q)))
      (Finset.univ_nonempty.image _)
    rcases Finset.mem_image.mp hm with ⟨u, _, hu⟩
    have hlog : Real.log (finMax (fun u : W => (ψ u) ^ (-q))) = -q * Real.log (ψ u) := by
      unfold finMax; rw [← hu, Real.log_rpow (hψ u)]
    have hmin : finMin (fun u : W => Real.log (ψ u)) ≤ Real.log (ψ u) :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))
    nlinarith
  · have hm := Finset.min'_mem (Finset.univ.image (fun u : W => Real.log (ψ u)))
      (Finset.univ_nonempty.image _)
    rcases Finset.mem_image.mp hm with ⟨u, _, hu⟩
    have hle : (ψ u) ^ (-q) ≤ finMax (fun u : W => (ψ u) ^ (-q)) := by
      unfold finMax
      exact Finset.le_max' (Finset.univ.image (fun u : W => (ψ u) ^ (-q))) ((ψ u) ^ (-q))
        (Finset.mem_image_of_mem (fun u : W => (ψ u) ^ (-q)) (Finset.mem_univ u))
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos (hψ u) _) hle
    rw [Real.log_rpow (hψ u)] at hlog
    unfold finMin; rw [← hu]; linarith

lemma pairGap_nonneg {U_prev U_next : Type*} [Fintype U_prev] [Fintype U_next]
    [Nonempty U_prev] [Nonempty U_next] (H : U_prev → ℝ) (g₁ g₂ : U_next → U_prev) :
    0 ≤ pairGap H g₁ g₂ := by
  unfold pairGap
  have hm := Finset.min'_mem
    (Finset.univ.image (fun u : U_next => (Real.log (H (g₁ u)) + Real.log (H (g₂ u))) / 2))
    (Finset.univ_nonempty.image _)
  rcases Finset.mem_image.mp hm with ⟨u, _, hu⟩
  have h1 : finMin (fun v : U_prev => Real.log (H v)) ≤ Real.log (H (g₁ u)) :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ (g₁ u)))
  have h2 : finMin (fun v : U_prev => Real.log (H v)) ≤ Real.log (H (g₂ u)) :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ (g₂ u)))
  have hmin : finMin (fun u : U_next => (Real.log (H (g₁ u)) + Real.log (H (g₂ u))) / 2) =
      (Real.log (H (g₁ u)) + Real.log (H (g₂ u))) / 2 := hu.symm
  linarith

/-- **Part A.2 (Cross-space exact participation-ratio identity):**
`log κ = 2 * log |U_prev| - log |U_next| + (log N_eff_pair - 2 * log N_eff_single) - q * pairGap`. -/
theorem log_kappaPairEqCross_decomp {U_prev U_next : Type*}
    [Fintype U_prev] [Fintype U_next] [Nonempty U_prev] [Nonempty U_next]
    {H : U_prev → ℝ} (hH : ∀ v, 0 < H v) (g₁ g₂ : U_next → U_prev) {q : ℝ} (hq : 0 < q) :
    Real.log (kappaPairEqCross H g₁ g₂ q) =
      2 * Real.log (Fintype.card U_prev : ℝ) - Real.log (Fintype.card U_next : ℝ) +
        (Real.log (nEffPair H g₁ g₂ q) - 2 * Real.log (nEffSingle H q)) -
        q * pairGap H g₁ g₂ := by
  let fs : U_prev → ℝ := fun v => (H v) ^ (-(q / 2))
  let fp : U_next → ℝ := fun u => (H (g₁ u) * H (g₂ u)) ^ (-(q / 2))
  have hfs : ∀ v, 0 < fs v := fun v => Real.rpow_pos_of_pos (hH v) _
  have hfp : ∀ u, 0 < fp u := fun u => Real.rpow_pos_of_pos (mul_pos (hH (g₁ u)) (hH (g₂ u))) _
  have hcP : (0 : ℝ) < (Fintype.card U_prev : ℝ) := by exact_mod_cast Fintype.card_pos (α := U_prev)
  have hcN : (0 : ℝ) < (Fintype.card U_next : ℝ) := by exact_mod_cast Fintype.card_pos (α := U_next)
  have hEs : 0 < avgOver fs := avgOver_pos hfs
  have hEp : 0 < avgOver fp := avgOver_pos hfp
  have hMs : 0 < finMax fs := finMax_pos hfs
  have hMp : 0 < finMax fp := finMax_pos hfp
  have hlogK : Real.log (kappaPairEqCross H g₁ g₂ q) = Real.log (avgOver fp) - 2 * Real.log (avgOver fs) := by
    change Real.log (avgOver fp / (avgOver fs) ^ 2) = _
    rw [Real.log_div hEp.ne' (pow_ne_zero 2 hEs.ne'), Real.log_pow]; push_cast; rfl
  have hlogNs : Real.log (nEffSingle H q) =
      Real.log (Fintype.card U_prev : ℝ) + Real.log (avgOver fs) - Real.log (finMax fs) := by
    change Real.log ((Fintype.card U_prev : ℝ) * avgOver fs / finMax fs) = _
    rw [Real.log_div (mul_pos hcP hEs).ne' hMs.ne', Real.log_mul hcP.ne' hEs.ne']
  have hlogNp : Real.log (nEffPair H g₁ g₂ q) =
      Real.log (Fintype.card U_next : ℝ) + Real.log (avgOver fp) - Real.log (finMax fp) := by
    change Real.log ((Fintype.card U_next : ℝ) * avgOver fp / finMax fp) = _
    rw [Real.log_div (mul_pos hcN hEp).ne' hMp.ne', Real.log_mul hcN.ne' hEp.ne']
  have hmaxS : Real.log (finMax fs) = -(q / 2) * finMin (fun v : U_prev => Real.log (H v)) :=
    log_finMax_rpow_neg hH (by linarith)
  have hmaxP : Real.log (finMax fp) =
      -q * finMin (fun u : U_next => (Real.log (H (g₁ u)) + Real.log (H (g₂ u))) / 2) := by
    let ψ : U_next → ℝ := fun u => Real.sqrt (H (g₁ u) * H (g₂ u))
    have hψ : ∀ u, 0 < ψ u := fun u => Real.sqrt_pos.mpr (mul_pos (hH (g₁ u)) (hH (g₂ u)))
    have hfp_eq : fp = fun u => (ψ u) ^ (-q) := funext fun u => by
      dsimp [fp, ψ]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_pos (hH (g₁ u)) (hH (g₂ u))).le]
      congr 1; ring
    have hlogψ : (fun u : U_next => Real.log (ψ u)) =
        (fun u : U_next => (Real.log (H (g₁ u)) + Real.log (H (g₂ u))) / 2) := funext fun u => by
      dsimp [ψ]; rw [Real.log_sqrt (mul_pos (hH (g₁ u)) (hH (g₂ u))).le,
        Real.log_mul (hH (g₁ u)).ne' (hH (g₂ u)).ne']
    rw [hfp_eq, log_finMax_rpow_neg hψ hq, hlogψ]
  rw [hlogK, hlogNs, hlogNp, hmaxS, hmaxP]; unfold pairGap; ring

/-- **Part A.2 (Exact same-space participation-ratio identity):**
`log κ = log |U| + (log N_eff_pair - 2 * log N_eff_single) - q * pairGap`. -/
theorem log_kappaPairEq_decomp {U : Type*} [Fintype U] [Nonempty U]
    {H : U → ℝ} (hH : ∀ u, 0 < H u) (g₁ g₂ : U → U) {q : ℝ} (hq : 0 < q) :
    Real.log (kappaPairEq H g₁ g₂ q) =
      Real.log (Fintype.card U : ℝ) +
        (Real.log (nEffPair H g₁ g₂ q) - 2 * Real.log (nEffSingle H q)) -
        q * pairGap H g₁ g₂ := by
  unfold kappaPairEq; rw [log_kappaPairEqCross_decomp hH g₁ g₂ hq]; ring

/-- Participation-ratio collapse lower bound:
`log |U| - 2 * log N_eff_single - q * pairGap ≤ log κ`. -/
theorem log_kappaPairEq_ge_collapse {U : Type*} [Fintype U] [Nonempty U]
    {H : U → ℝ} (hH : ∀ u, 0 < H u) (g₁ g₂ : U → U) {q : ℝ} (hq : 0 < q) :
    Real.log (Fintype.card U : ℝ) - 2 * Real.log (nEffSingle H q) - q * pairGap H g₁ g₂ ≤
      Real.log (kappaPairEq H g₁ g₂ q) := by
  rw [log_kappaPairEq_decomp hH g₁ g₂ hq]
  have hNp : 0 ≤ Real.log (nEffPair H g₁ g₂ q) :=
    Real.log_nonneg (one_le_partRatio_le_card
      (fun u : U => Real.rpow_pos_of_pos (mul_pos (hH (g₁ u)) (hH (g₂ u))) _)).1
  linarith

/-! ## 3. Part A.3: Exact Haar-Marginal Affine Shift & `mod p^2` Disjointness -/

/-- Exact affine shift `A_Δ(v) = 2^Δ * v + (2^Δ - 1) / p` on `ZMod (p ^ M)`. -/
def affineShiftMod (p M Δ : ℕ) (v : ZMod (p ^ M)) : ZMod (p ^ M) :=
  (2 : ZMod (p ^ M)) ^ Δ * v + (((2 ^ Δ - 1) / p : ℕ) : ZMod (p ^ M))

/-- Branch map `g_k(u) = ((2^k * u - 1) / p) % p^M` on natural-number representatives `u`. -/
def branchG (p M k u : ℕ) : ℕ := ((2 ^ k * u - 1) / p) % p ^ M

/-- Bijectivity of `affineShiftMod p M Δ` on `ZMod (p ^ M)` for every odd prime `p`. -/
theorem affineShiftMod_bijective {p M Δ : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    Function.Bijective (affineShiftMod p M Δ) := by
  have hcop : Nat.Coprime 2 (p ^ M) := Nat.Coprime.pow_right M
    (hp.coprime_iff_not_dvd.mpr fun hd => by
      have := Nat.le_of_dvd (by decide) hd; have := hp.two_le; omega).symm
  obtain ⟨a, ha⟩ := ((ZMod.isUnit_iff_coprime 2 (p ^ M)).mpr hcop).pow Δ
  let inv : ZMod (p ^ M) → ZMod (p ^ M) :=
    fun w => (a⁻¹ : (ZMod (p ^ M))ˣ) * (w - (((2 ^ Δ - 1) / p : ℕ) : ZMod (p ^ M)))
  refine ⟨Function.LeftInverse.injective (g := inv) fun v => ?_,
          Function.RightInverse.surjective (g := inv) fun w => ?_⟩
  · unfold inv affineShiftMod
    rw [show (2 : ZMod (p ^ M)) ^ Δ = ((2 : ℕ) : ZMod (p ^ M)) ^ Δ by norm_num, ← ha]; simp
  · unfold inv affineShiftMod
    rw [show (2 : ZMod (p ^ M)) ^ Δ = ((2 : ℕ) : ZMod (p ^ M)) ^ Δ by norm_num, ← ha]; simp [← mul_assoc]

/-- Exact subtraction-free branch-shift identity: `g_{k + Δ}(u) = A_Δ(g_k(u))` in `ZMod (p ^ M)`. -/
theorem branchG_shift_eq_affineShiftMod {p M k Δ u : ℕ}
    (hp : p.Prime) (hu : 1 ≤ u) (hk : p ∣ 2 ^ k * u - 1) (hΔ : p ∣ 2 ^ Δ - 1) :
    ((branchG p M (k + Δ) u : ℕ) : ZMod (p ^ M)) =
      affineShiftMod p M Δ ((branchG p M k u : ℕ) : ZMod (p ^ M)) := by
  have hku_pos : 1 ≤ 2 ^ k * u := Nat.mul_pos Nat.one_le_two_pow hu
  have hΔ_pos : 1 ≤ 2 ^ Δ := Nat.one_le_two_pow
  set v : ℕ := (2 ^ k * u - 1) / p
  set c : ℕ := (2 ^ Δ - 1) / p
  have hv_mul : p * v = 2 ^ k * u - 1 := Nat.mul_div_cancel' hk
  have hc_mul : p * c = 2 ^ Δ - 1 := Nat.mul_div_cancel' hΔ
  have hmul : 2 ^ (k + Δ) * u = 1 + p * (2 ^ Δ * v + c) := by
    calc 2 ^ (k + Δ) * u = 2 ^ Δ * (2 ^ k * u) := by rw [pow_add]; ring
      _ = 2 ^ Δ * (1 + p * v) := by congr 1; omega
      _ = 2 ^ Δ + p * (2 ^ Δ * v) := by ring
      _ = (1 + p * c) + p * (2 ^ Δ * v) := by rw [show 2 ^ Δ = 1 + p * c by omega]
      _ = 1 + p * (2 ^ Δ * v + c) := by ring
  have hdiv : (2 ^ (k + Δ) * u - 1) / p = 2 ^ Δ * v + c := by
    rw [show 2 ^ (k + Δ) * u - 1 = p * (2 ^ Δ * v + c) by omega,
        Nat.mul_div_cancel_left _ hp.pos]
  unfold branchG affineShiftMod
  rw [hdiv]; simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rfl

/-- Exact `mod p` disjointness at `Δ` with `p ∣ 2^Δ - 1` and `p^2 ∤ 2^Δ - 1`,
plus `0 mod p`-skipping recovery at `2 * Δ` for every odd prime `p`. -/
theorem affineShiftMod_mod_p_disjoint_and_skip {p M Δ : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 1 ≤ M)
    (hΔ : p ∣ 2 ^ Δ - 1) (hnW : ¬ p ^ 2 ∣ 2 ^ Δ - 1) (v : ZMod (p ^ M)) :
    let v₁ := affineShiftMod p M Δ v
    let v₂ := affineShiftMod p M (2 * Δ) v
    let red : ZMod (p ^ M) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega : M ≠ 0)) (ZMod p)
    red v₁ ≠ red v ∧ (red v₁ = 0 → red v₂ ≠ 0 ∧ red v₂ ≠ red v) := by
  intro v₁ v₂ red
  have : Fact p.Prime := ⟨hp⟩
  have hΔ_pos : 1 ≤ 2 ^ Δ := Nat.one_le_two_pow
  set c : ℕ := (2 ^ Δ - 1) / p
  have hpc : p * c = 2 ^ Δ - 1 := Nat.mul_div_cancel' hΔ
  have hc_eq : 2 ^ Δ = 1 + p * c := by omega
  have hc_ndvd : ¬ p ∣ c := fun ⟨t, ht⟩ => hnW ⟨t, by rw [← hpc, ht]; ring⟩
  have hc_ne0 : (c : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.natCast_eq_zero_iff]
  have h2pow_p : (2 : ZMod p) ^ Δ = 1 := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) hc_eq
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  have hred1 : red v₁ = red v + (c : ZMod p) := by
    change red ((2 : ZMod (p ^ M)) ^ Δ * v + (c : ZMod (p ^ M))) = _
    rw [map_add, map_mul, map_pow, map_ofNat, map_natCast, h2pow_p, one_mul]
  have h2Δ_eq : 2 ^ (2 * Δ) = 1 + p * (2 * c + p * c ^ 2) := by
    calc 2 ^ (2 * Δ) = (2 ^ Δ) ^ 2 := by rw [mul_comm 2 Δ, pow_mul]
      _ = (1 + p * c) ^ 2 := by rw [hc_eq]
      _ = 1 + p * (2 * c + p * c ^ 2) := by ring
  have hdiv2 : (2 ^ (2 * Δ) - 1) / p = 2 * c + p * c ^ 2 := by
    rw [show 2 ^ (2 * Δ) - 1 = p * (2 * c + p * c ^ 2) by omega, Nat.mul_div_cancel_left _ hp.pos]
  have hred2 : red v₂ = red v + 2 * (c : ZMod p) := by
    change red ((2 : ZMod (p ^ M)) ^ (2 * Δ) * v + (((2 ^ (2 * Δ) - 1) / p : ℕ) : ZMod (p ^ M))) = _
    rw [hdiv2, map_add, map_mul, map_pow, map_ofNat, map_natCast,
        show (2 : ZMod p) ^ (2 * Δ) = ((2 : ZMod p) ^ Δ) ^ 2 by rw [mul_comm 2 Δ, pow_mul],
        h2pow_p, one_pow, one_mul]
    simp [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ne_eq, ZMod.natCast_eq_zero_iff]
    intro hd; have := Nat.le_of_dvd (by decide) hd; have := hp.two_le; omega
  refine ⟨fun heq => hc_ne0 (by rw [hred1] at heq; linear_combination heq), fun hz => ?_⟩
  have hrv : red v = -(c : ZMod p) := by rw [hred1] at hz; linear_combination hz
  rw [hred2, hrv]
  refine ⟨by rw [show -(c : ZMod p) + 2 * (c : ZMod p) = (c : ZMod p) by ring]; exact hc_ne0,
          fun heq => ?_⟩
  rcases mul_eq_zero.mp (by linear_combination heq : (2 : ZMod p) * (c : ZMod p) = 0) with h2 | hc
  · exact h2_ne0 h2
  · exact hc_ne0 hc

/-- Binomial congruence for odd primes: `(1 + p * c) ^ p ≡ 1 + p ^ 2 * c [MOD p ^ 3]`. -/
lemma odd_prime_one_add_mul_pow_mod_cube {p c : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    (1 + p * c) ^ p ≡ 1 + p ^ 2 * c [MOD p ^ 3] := by
  have hbin : (1 + p * c) ^ p = ∑ j ∈ Finset.range (p + 1), (p * c) ^ j * Nat.choose p j := by
    simpa [add_comm] using add_pow (p * c) 1 p
  have hsplit : ∑ j ∈ Finset.range (p + 1), (p * c) ^ j * Nat.choose p j =
      1 + p ^ 2 * c + ∑ j ∈ Finset.Ico 2 (p + 1), (p * c) ^ j * Nat.choose p j := by
    have hu : Finset.range 2 ∪ Finset.Ico 2 (p + 1) = Finset.range (p + 1) := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; have := hp.two_le; omega
    have hd : Disjoint (Finset.range 2) (Finset.Ico 2 (p + 1)) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [← hu, Finset.sum_union hd, show Finset.range 2 = {0, 1} by decide, Finset.sum_pair (by decide)]
    simp [Nat.choose_zero_right, Nat.choose_one_right]; ring
  have hdvd_tail : p ^ 3 ∣ ∑ j ∈ Finset.Ico 2 (p + 1), (p * c) ^ j * Nat.choose p j := by
    refine Finset.dvd_sum fun j hj => ?_
    have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
    by_cases hjeq : j = 2
    · subst hjeq
      have hch : 2 * Nat.choose p 2 = p * (p - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (dvd_mul_of_dvd_right (even_iff_two_dvd.mp
          (Nat.even_iff.mpr (by have := hp.two_le; omega))) p)
      have hcop : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun hd => by
        have := Nat.le_of_dvd (by decide) hd; have := hp.two_le; omega
      rcases hcop.dvd_of_dvd_mul_left ⟨p - 1, hch⟩ with ⟨t, ht⟩
      exact ⟨c ^ 2 * t, by rw [ht]; ring⟩
    · rw [mul_pow]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (by omega)) _) _
  rcases hdvd_tail with ⟨m, hm⟩
  rw [Nat.modEq_iff_dvd]
  have hnat : (1 + p * c) ^ p = (1 + p ^ 2 * c) + p ^ 3 * m := by rw [hbin, hsplit, hm]
  exact ⟨-(m : ℤ), by push_cast [hnat]; ring⟩

/-- **Part A.3 (Non-Wieferich `mod p^2` disjointness & Haar-marginal preservation at `Δ₂ = p * Δ`):**
For every odd prime `p`, `M ≥ 2`, and `Δ` with `p ∣ 2^Δ - 1` and `p^2 ∤ 2^Δ - 1`,
`affineShiftMod p M (p * Δ)` preserves `mod p`, is `100%` disjoint `mod p^2`, and forbids
self-adjacency on every residue class `a : ZMod (p ^ 2)`. -/
theorem affineShiftMod_nonwieferich_mod_p2_disjoint {p M Δ : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 2 ≤ M)
    (hΔ : p ∣ 2 ^ Δ - 1) (hnW : ¬ p ^ 2 ∣ 2 ^ Δ - 1) (v : ZMod (p ^ M)) :
    let v' := affineShiftMod p M (p * Δ) v
    let red1 : ZMod (p ^ M) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega : M ≠ 0)) (ZMod p)
    let red2 : ZMod (p ^ M) →+* ZMod (p ^ 2) := ZMod.castHom (Nat.pow_dvd_pow p hM) (ZMod (p ^ 2))
    red1 v' = red1 v ∧ red2 v' ≠ red2 v ∧ ∀ a : ZMod (p ^ 2), ¬ (red2 v = a ∧ red2 v' = a) := by
  intro v' red1 red2
  have hΔ_pos : 1 ≤ 2 ^ Δ := Nat.one_le_two_pow
  set c : ℕ := (2 ^ Δ - 1) / p
  have hpc : p * c = 2 ^ Δ - 1 := Nat.mul_div_cancel' hΔ
  have hc_eq : 2 ^ Δ = 1 + p * c := by omega
  have hc_ndvd : ¬ p ∣ c := fun ⟨t, ht⟩ => hnW ⟨t, by rw [← hpc, ht]; ring⟩
  have hpow_p : 2 ^ (p * Δ) ≡ 1 + p ^ 2 * c [MOD p ^ 3] := by
    rw [mul_comm p Δ, pow_mul, hc_eq]; exact odd_prime_one_add_mul_pow_mod_cube hp hp_odd
  have h2_mod_p2 : 2 ^ (p * Δ) ≡ 1 [MOD p ^ 2] :=
    (hpow_p.of_dvd (Nat.pow_dvd_pow p (by decide : 2 ≤ 3))).trans
      (Nat.modEq_iff_dvd.mpr ⟨-(c : ℤ), by push_cast; ring⟩)
  have hc2_mod : (2 ^ (p * Δ) - 1) / p ≡ p * c [MOD p ^ 2] := by
    have hge1 : 1 ≤ 2 ^ (p * Δ) := Nat.one_le_two_pow
    have hpc2_dvd : p ∣ 2 ^ (p * Δ) - 1 := by
      have hd := Nat.modEq_iff_dvd.mp (h2_mod_p2.symm.of_dvd (dvd_pow_self p (by decide : 2 ≠ 0)))
      exact Int.natCast_dvd_natCast.mp (by push_cast [Nat.cast_sub hge1]; simpa using hd)
    rcases Nat.modEq_iff_dvd.mp hpow_p with ⟨t, ht⟩
    rw [Nat.modEq_iff_dvd]
    refine ⟨t, mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) ?_⟩
    have hcast : ((p * ((2 ^ (p * Δ) - 1) / p) : ℕ) : ℤ) = (2 ^ (p * Δ) : ℤ) - 1 := by
      rw [Nat.mul_div_cancel' hpc2_dvd]; push_cast [Nat.cast_sub hge1]; ring
    push_cast at ht hcast ⊢; linarith
  have hred2 : red2 v' = red2 v + ((p * c : ℕ) : ZMod (p ^ 2)) := by
    change red2 ((2 : ZMod (p ^ M)) ^ (p * Δ) * v + (((2 ^ (p * Δ) - 1) / p : ℕ) : ZMod (p ^ M))) = _
    rw [map_add, map_mul, map_pow, map_ofNat, map_natCast,
        show (2 : ZMod (p ^ 2)) ^ (p * Δ) = 1 by
          simpa [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.natCast_eq_natCast_iff _ _ (p ^ 2)).mpr h2_mod_p2,
        (ZMod.natCast_eq_natCast_iff _ _ (p ^ 2)).mpr hc2_mod, one_mul]
  have hpc_ne0 : ((p * c : ℕ) : ZMod (p ^ 2)) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro ⟨t, ht⟩
    exact hc_ndvd ⟨t, mul_left_cancel₀ hp.ne_zero (by linarith [show p ^ 2 * t = p * (p * t) by ring])⟩
  have hred1 : red1 v' = red1 v := by
    let r21 : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
    have hcomp : r21.comp red2 = red1 := ZMod.castHom_comp (dvd_pow_self p (by decide : 2 ≠ 0)) (Nat.pow_dvd_pow p hM)
    have h := congrArg r21 hred2
    have h0 : r21 ((p * c : ℕ) : ZMod (p ^ 2)) = 0 := by
      rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [map_add, h0, add_zero] at h
    simpa [← hcomp] using h
  have hne2 : red2 v' ≠ red2 v := fun heq => hpc_ne0 (by rw [hred2] at heq; linear_combination heq)
  exact ⟨hred1, hne2, fun a ⟨h1, h2⟩ => hne2 (h2.trans h1.symm)⟩

/-- Certified `p = 3` (`Δ = 2, 6`, `7 mod 9` anti-adjacency) and `p = 5` (`Δ = 4, 20`)
non-Wieferich affine-shift witnesses matching Wave L26's exact `Fraction` oracle. -/
theorem certified_p3_p5_affine_shift_witnesses :
    (orderOf (2 : ZMod 3) = 2 ∧ 3 ∣ 2 ^ 2 - 1 ∧ ¬ 3 ^ 2 ∣ 2 ^ 2 - 1 ∧
      (∀ v : ZMod 9, affineShiftMod 3 2 6 v ≠ v ∧ ¬ (v = 7 ∧ affineShiftMod 3 2 6 v = 7) ∧
        (affineShiftMod 3 2 6 v).val % 3 = v.val % 3)) ∧
    (orderOf (2 : ZMod 5) = 4 ∧ 5 ∣ 2 ^ 4 - 1 ∧ ¬ 5 ^ 2 ∣ 2 ^ 4 - 1 ∧
      (∀ v : ZMod 25, affineShiftMod 5 2 20 v ≠ v ∧ ¬ (v = 11 ∧ affineShiftMod 5 2 20 v = 11) ∧
        (affineShiftMod 5 2 20 v).val % 5 = v.val % 5)) := by
  have hord3 : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
  have hord5 : orderOf (2 : ZMod 5) = 4 := by
    have hd : orderOf (2 : ZMod 5) ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr (by decide)
    have hle : orderOf (2 : ZMod 5) ≤ 4 := Nat.le_of_dvd (by decide) hd
    have hpos : 0 < orderOf (2 : ZMod 5) := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, by decide⟩)
    set o := orderOf (2 : ZMod 5) with ho
    interval_cases o
    · exfalso; have h1 := pow_orderOf_eq_one (2 : ZMod 5); rw [← ho] at h1
      exact absurd h1 (by decide)
    · exfalso; have h2 := pow_orderOf_eq_one (2 : ZMod 5); rw [← ho] at h2
      exact absurd h2 (by decide)
    · exfalso; norm_num at hd
    · rfl
  refine ⟨⟨hord3, by decide, by decide, fun v => ?_⟩, ⟨hord5, by decide, by decide, fun v => ?_⟩⟩
  · have h := affineShiftMod_nonwieferich_mod_p2_disjoint
      (p := 3) (M := 2) (Δ := 2) (by decide) (by decide) le_rfl (by decide) (by decide) v
    have hid : ZMod.castHom (Nat.pow_dvd_pow 3 (le_rfl : 2 ≤ 2)) (ZMod (3 ^ 2)) = RingHom.id _ :=
      Subsingleton.elim _ _
    refine ⟨fun heq => h.2.1 (by simpa [hid] using heq),
            fun ⟨h1, h2⟩ => h.2.2 7 ⟨by simpa [hid] using h1, by simpa [hid] using h2⟩, ?_⟩
    have hv := congrArg ZMod.val h.1
    simp only [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast] at hv
    exact hv
  · have h := affineShiftMod_nonwieferich_mod_p2_disjoint
      (p := 5) (M := 2) (Δ := 4) (by decide) (by decide) le_rfl (by decide) (by decide) v
    have hid : ZMod.castHom (Nat.pow_dvd_pow 5 (le_rfl : 2 ≤ 2)) (ZMod (5 ^ 2)) = RingHom.id _ :=
      Subsingleton.elim _ _
    refine ⟨fun heq => h.2.1 (by simpa [hid] using heq),
            fun ⟨h1, h2⟩ => h.2.2 11 ⟨by simpa [hid] using h1, by simpa [hid] using h2⟩, ?_⟩
    have hv := congrArg ZMod.val h.1
    simp only [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast] at hv
    exact hv

end

end CollatzAnalytic.KrasikovMultiBranchNegMomentDecorrelationAMGMBase

-- APAF Bioinformatics | KrasikovMultiBranchNegMomentDecorrelationAMGMBase.lean | Approved | 2026-12-27
