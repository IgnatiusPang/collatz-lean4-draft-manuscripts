/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovMultistepTreeDoublingAndWarmGibbsBase
import CollatzAnalytic.TowerSyracIterDistEquivalenceAndLpMomentCore

/-!
# Multi-Step Tree-Doubling & Warm-Region Gibbs Truncation (`SB #725` Core)

Unconditional, non-closing Category `L-B` core module (`collatz_conjecture_closed = false`,
`wall3_q1_closed = false`; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides, zero direct `#613`/`#614`/`#689` legacy hub imports, zero `MeasureTheory`):

Re-exports Theorems 1–3 from `KrasikovMultistepTreeDoublingAndWarmGibbsBase` and proves:
4. **Theorem 4 (`gibbs_delta_taylor_tree_doubling_sandwich`):** elementary two-sided
   Taylor-Tree-Doubling equivalence between `gibbsDelta` and `vTilted` under any `[c_lo, c_hi]`
   Tree-Doubling sandwich.
5. **Theorem 5 (`p3_a1_gibbs_warm_truncation_and_cold_tail_gronwall`):** unconditional
   superpolynomial decay of `warmGibbsChi2` for all `β > 0, B > 0, A ≥ 1`, unconditional
   superpolynomial decay of `gibbsDelta` for all `0 < β < q₀` given uniform `gibbsZ ≤ C₀`, and
   discrete Gronwall reduction of `sup_M gibbsZ ≤ C_Z` to summable cold-tail `a M`.
6. **Non-vacuity & 4-regime separation witnesses**, bundled into
   `krasikov_multistep_tree_doubling_and_warm_gibbs_core`.

Honest scope limit: this module does **not** close `Q1` (`α_max = 1`), `A₂` (`q₀ ≥ 1`), or the
Collatz conjecture. The bound `α_max ≤ 1.821173 < 2` is sub-quadratic, and the constant inherited
from `DoubleExpStationaryLp.lean` inside Theorem 5 is doubly exponential.
-/

namespace CollatzAnalytic.KrasikovMultistepTreeDoublingAndWarmGibbsCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology Set
open CollatzAnalytic
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovOperatorL2SandwichAndDoobKLConvergenceCore
open CollatzAnalytic.KrasikovUltrametricTreeDoublingAndConvexDominationBase
open CollatzAnalytic.KrasikovAllAlphaTreeDoublingBase
open CollatzAnalytic.KrasikovMultistepTreeDoublingAndWarmGibbsBase
open CollatzAnalytic.KirchhoffOperatorNilpotencyBase
open CollatzAnalytic.KirchhoffOperatorNilpotencyCore
open CollatzAnalytic.TowerSyracIterDistEquivalenceAndLpMomentCore
open CollatzSynthesis.Tier3BClosure

/-! ## 1. Gibbs Partition Function & Two-Sided Taylor-Tree-Doubling Equivalence -/

/-- Negative-moment Gibbs partition function `Z_M(β) = (1/|R_{1+M}|) ∑ H_M(r)^{-β}`. -/
def gibbsZ (p : ℕ) (c : ℤ) (α : ℝ) (M : ℕ) (β : ℝ) : ℝ :=
  (∑ r ∈ coprimeModP p (1 + M), (statSyracuseDensity p c α M r) ^ (-β)) /
    ((coprimeModP p (1 + M)).card : ℝ)

/-- Relative one-step Gibbs increment `δ_M(β) = Z_{M+1}(β) / Z_M(β) - 1`. -/
def gibbsDelta (p : ℕ) (c : ℤ) (α : ℝ) (M : ℕ) (β : ℝ) : ℝ :=
  gibbsZ p c α (M + 1) β / gibbsZ p c α M β - 1

/-- Local one-step tangent `χ²` at parent `x₀ ∈ R_{1+M}`. -/
def tangentChi2 (p : ℕ) (c : ℤ) (α : ℝ) (M x₀ : ℕ) : ℝ :=
  (∑ j ∈ Finset.range p,
    (statSyracuseDensity p c α (M + 1) (x₀ + j * p ^ (1 + M)) /
      statSyracuseDensity p c α M x₀ - 1) ^ 2) / (p : ℝ)

/-- Gibbs-tilted tangent `χ²`: `Ṽ_M(β) = Z_M(β)^{-1} (1/|R_{1+M}|) ∑ H_M^{-β} χ²`. -/
def vTilted (p : ℕ) (c : ℤ) (α : ℝ) (M : ℕ) (β : ℝ) : ℝ :=
  ((∑ x₀ ∈ coprimeModP p (1 + M),
    (statSyracuseDensity p c α M x₀) ^ (-β) * tangentChi2 p c α M x₀) /
    ((coprimeModP p (1 + M)).card : ℝ)) / gibbsZ p c α M β

private lemma fib_mem_coprimeModP {p M x₀ j : ℕ}
    (hx₀ : x₀ ∈ coprimeModP p (1 + M)) (hj : j < p) :
    x₀ + j * p ^ (1 + M) ∈ coprimeModP p (1 + (M + 1)) := by
  have hx := coprimeModP_mem_iff.mp hx₀
  have hpow : p ^ (1 + (M + 1)) = p * p ^ (1 + M) := by
    rw [show 1 + (M + 1) = (1 + M) + 1 by omega, pow_succ']
  refine coprimeModP_mem_iff.mpr ⟨by
    calc x₀ + j * p ^ (1 + M) < p ^ (1 + M) + j * p ^ (1 + M) := Nat.add_lt_add_right hx.1 _
      _ = (j + 1) * p ^ (1 + M) := by ring
      _ ≤ p * p ^ (1 + M) := Nat.mul_le_mul_right _ hj
      _ = p ^ (1 + (M + 1)) := hpow.symm, ?_⟩
  rw [show x₀ + j * p ^ (1 + M) = x₀ + p * (j * p ^ M) by
    rw [show p ^ (1 + M) = p * p ^ M by rw [show 1 + M = M + 1 by omega, pow_succ']]; ring,
    Nat.add_mul_mod_self_left]
  exact hx.2

private lemma nonneg_of_second_deriv_nonneg {f f' f'' : ℝ → ℝ} {a b x : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (h1b : 1 ≤ b) (hxa : a ≤ x) (hxb : x ≤ b)
    (hf1 : f 1 = 0) (hf'1 : f' 1 = 0)
    (hd1 : ∀ y > 0, HasDerivAt f (f' y) y)
    (hd2 : ∀ y > 0, HasDerivAt f' (f'' y) y)
    (hnn : ∀ y ∈ Set.Icc a b, 0 ≤ f'' y) : 0 ≤ f x := by
  have hmono' : MonotoneOn f' (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun y hy => (hd2 y (ha.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => (hd2 y (ha.trans_le (interior_subset hy).1)).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hd2 y (ha.trans_le (interior_subset hy).1)).deriv]; exact hnn y (interior_subset hy))
  have h1m : (1 : ℝ) ∈ Set.Icc a b := ⟨ha1, h1b⟩
  by_cases hx1 : 1 ≤ x
  · have hm : MonotoneOn f (Set.Icc 1 b) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 1 b)
        (fun y hy => (hd1 y (lt_of_lt_of_le zero_lt_one hy.1)).continuousAt.continuousWithinAt)
        (fun y hy => (hd1 y (lt_of_lt_of_le zero_lt_one (interior_subset hy).1)).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          rw [(hd1 y (lt_of_lt_of_le zero_lt_one (interior_subset hy).1)).deriv, ← hf'1]
          exact hmono' h1m ⟨ha1.trans (interior_subset hy).1, (interior_subset hy).2⟩ (interior_subset hy).1)
    linarith [hm ⟨le_rfl, h1b⟩ ⟨hx1, hxb⟩ hx1]
  · have hm : AntitoneOn f (Set.Icc a 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc a 1)
        (fun y hy => (hd1 y (ha.trans_le hy.1)).continuousAt.continuousWithinAt)
        (fun y hy => (hd1 y (ha.trans_le (interior_subset hy).1)).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          rw [(hd1 y (ha.trans_le (interior_subset hy).1)).deriv, ← hf'1]
          exact hmono' ⟨(interior_subset hy).1, (interior_subset hy).2.trans h1b⟩ h1m (interior_subset hy).2)
    linarith [hm ⟨hxa, le_of_not_ge hx1⟩ ⟨ha1, le_rfl⟩ (le_of_not_ge hx1)]

/-- Elementary two-sided Taylor sandwich for `x ↦ x^{-β}` on `[c_lo, c_hi]` containing `1`. -/
private lemma rpow_neg_taylor_sandwich {β c_lo c_hi x : ℝ}
    (hβ : 0 < β) (hc_lo : 0 < c_lo) (hlo1 : c_lo ≤ 1) (h1hi : 1 ≤ c_hi)
    (hx_lo : c_lo ≤ x) (hx_hi : x ≤ c_hi) :
    c_hi ^ (-(β + 2)) * (β * (β + 1) / 2) * (x - 1) ^ 2 ≤ x ^ (-β) - 1 + β * (x - 1) ∧
    x ^ (-β) - 1 + β * (x - 1) ≤ c_lo ^ (-(β + 2)) * (β * (β + 1) / 2) * (x - 1) ^ 2 := by
  have hd_core : ∀ y > 0, HasDerivAt (fun z : ℝ => z ^ (-β) - 1 + β * (z - 1)) (-β * y ^ (-β - 1) + β) y :=
    fun y hy =>
      (((Real.hasDerivAt_rpow_const (Or.inl hy.ne') (p := -β)).sub_const 1).add
        (((hasDerivAt_id y).sub_const 1).const_mul β)).congr_deriv (by ring)
  have hd_core' : ∀ y > 0, HasDerivAt (fun z : ℝ => -β * z ^ (-β - 1) + β) (β * (β + 1) * y ^ (-(β + 2))) y :=
    fun y hy =>
      (((Real.hasDerivAt_rpow_const (Or.inl hy.ne') (p := -β - 1)).const_mul (-β)).add_const β).congr_deriv (by
        rw [show -β - 1 - 1 = -(β + 2) by ring]; ring)
  have hd_quad : ∀ (k y : ℝ), HasDerivAt (fun z : ℝ => k * (z - 1) ^ 2) (2 * k * (y - 1)) y :=
    fun k y => ((((hasDerivAt_id y).sub_const 1).pow 2).const_mul k).congr_deriv (by simp; ring)
  have hd_lin : ∀ (k y : ℝ), HasDerivAt (fun z : ℝ => k * (z - 1)) k y :=
    fun k y => (((hasDerivAt_id y).sub_const 1).const_mul k).congr_deriv (by ring)
  constructor
  · have h := nonneg_of_second_deriv_nonneg (a := c_lo) (b := c_hi) (x := x)
      (f := fun y => y ^ (-β) - 1 + β * (y - 1) - c_hi ^ (-(β + 2)) * (β * (β + 1) / 2) * (y - 1) ^ 2)
      (f' := fun y => -β * y ^ (-β - 1) + β - c_hi ^ (-(β + 2)) * β * (β + 1) * (y - 1))
      (f'' := fun y => β * (β + 1) * (y ^ (-(β + 2)) - c_hi ^ (-(β + 2))))
      hc_lo hlo1 h1hi hx_lo hx_hi (by simp) (by simp)
      (fun y hy => ((hd_core y hy).sub (hd_quad _ y)).congr_deriv (by ring))
      (fun y hy => ((hd_core' y hy).sub (hd_lin _ y)).congr_deriv (by ring))
      (fun y hy => mul_nonneg (by positivity)
        (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (hc_lo.trans_le hy.1) hy.2 (by linarith))))
    linarith
  · have h := nonneg_of_second_deriv_nonneg (a := c_lo) (b := c_hi) (x := x)
      (f := fun y => c_lo ^ (-(β + 2)) * (β * (β + 1) / 2) * (y - 1) ^ 2 - (y ^ (-β) - 1 + β * (y - 1)))
      (f' := fun y => c_lo ^ (-(β + 2)) * β * (β + 1) * (y - 1) - (-β * y ^ (-β - 1) + β))
      (f'' := fun y => β * (β + 1) * (c_lo ^ (-(β + 2)) - y ^ (-(β + 2))))
      hc_lo hlo1 h1hi hx_lo hx_hi (by simp) (by simp)
      (fun y hy => ((hd_quad _ y).sub (hd_core y hy)).congr_deriv (by ring))
      (fun y hy => ((hd_lin _ y).sub (hd_core' y hy)).congr_deriv (by ring))
      (fun y hy => mul_nonneg (by positivity)
        (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hc_lo hy.1 (by linarith))))
    linarith

private lemma coprimeModP_sum_lift_eq {p M : ℕ} (hp : p.Prime) (f : ℕ → ℝ) :
    ∑ r ∈ coprimeModP p (1 + (M + 1)), f r =
      ∑ x₀ ∈ coprimeModP p (1 + M), ∑ j ∈ Finset.range p, f (x₀ + j * p ^ (1 + M)) := by
  have hpart : coprimeModP p (1 + (M + 1)) =
      (coprimeModP p (1 + M)).biUnion (fun x₀ => (Finset.range p).image (fun j => x₀ + j * p ^ (1 + M))) := by
    ext r; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hr
      have hpow : p ^ (1 + (M + 1)) = p * p ^ (1 + M) := by rw [show 1 + (M + 1) = (1 + M) + 1 by omega, pow_succ']
      exact ⟨r % p ^ (1 + M), mod_pow_mem_coprimeModP hp (by omega) hr, r / p ^ (1 + M),
        (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr (by rw [← hpow]; exact (coprimeModP_mem_iff.mp hr).1),
        by rw [mul_comm, Nat.mod_add_div]⟩
    · rintro ⟨x₀, hx₀, j, hj, rfl⟩; exact fib_mem_coprimeModP hx₀ hj
  have hdisj : Set.PairwiseDisjoint (coprimeModP p (1 + M) : Set ℕ)
      (fun x₀ => (Finset.range p).image (fun j => x₀ + j * p ^ (1 + M))) := fun x₁ hx₁ x₂ hx₂ hne => by
    change Disjoint _ _; rw [Finset.disjoint_left]; intro r h1 h2
    rcases Finset.mem_image.mp h1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j₂, _, heq⟩
    have hm := congrArg (· % p ^ (1 + M)) heq
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hx₁).1, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hx₂).1] at hm
    exact hne hm.symm
  rw [hpart, Finset.sum_biUnion hdisj]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_image fun _ _ _ _ heq =>
    Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) (Nat.add_left_cancel heq)

private lemma coprimeModP_card_three (M : ℕ) :
    ((coprimeModP 3 (1 + M)).card : ℝ) = 2 * (3 : ℝ) ^ M := by
  have hp : Nat.Prime 3 := by decide
  induction M with
  | zero =>
      have : (coprimeModP 3 1).card = 2 := by decide
      simp [this]
  | succ M ih =>
      rw [show 1 + (M + 1) = (1 + M) + 1 by omega,
        coprimeModP_card_succ_eq hp (by omega : 1 ≤ 1 + M), ih, pow_succ']
      norm_num; ring

private lemma gibbsZ_ge_one {p M : ℕ} {c : ℤ} {α β : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) (hβ : 0 < β)
    (hpos : ∀ r ∈ coprimeModP p (1 + M), 0 < statSyracuseDensity p c α M r) :
    1 ≤ gibbsZ p c α M β := by
  have hcard_pos : (0 : ℝ) < ((coprimeModP p (1 + M)).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp (by omega : 1 ≤ 1 + M)).card_pos
  have hj := (statSyracuseDensity_convex_domination_family.2.1 β hβ).map_sum_le
    (t := coprimeModP p (1 + M)) (w := fun _ => ((coprimeModP p (1 + M)).card : ℝ)⁻¹)
    (p := statSyracuseDensity p c α M) (fun _ _ => inv_nonneg.mpr hcard_pos.le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']) (fun r hr => hpos r hr)
  simp only [smul_eq_mul, inv_mul_eq_div] at hj
  rw [← Finset.sum_div, statSyracuseDensity_avg_eq_one hp hp_odd hc hα M,
    div_self hcard_pos.ne', Real.one_rpow] at hj
  unfold gibbsZ; rwa [Finset.sum_div]

/-- **Theorem 4:** Exact two-sided Taylor-Tree-Doubling equivalence between `gibbsDelta` and `vTilted`. -/
theorem gibbs_delta_taylor_tree_doubling_sandwich {p M : ℕ} {c : ℤ} {α β c_lo c_hi : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hα : 0 < α) (hβ : 0 < β) (hc_lo : 0 < c_lo)
    (hpos : ∀ r ∈ coprimeModP p (1 + M), 0 < statSyracuseDensity p c α M r)
    (hTD : ∀ r ∈ coprimeModP p (1 + (M + 1)),
      c_lo * statSyracuseDensity p c α M (r % p ^ (1 + M)) ≤ statSyracuseDensity p c α (M + 1) r ∧
      statSyracuseDensity p c α (M + 1) r ≤ c_hi * statSyracuseDensity p c α M (r % p ^ (1 + M))) :
    c_hi ^ (-(β + 2)) * (β * (β + 1) / 2) * vTilted p c α M β ≤ gibbsDelta p c α M β ∧
    gibbsDelta p c α M β ≤ c_lo ^ (-(β + 2)) * (β * (β + 1) / 2) * vTilted p c α M β := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hne := coprimeModP_nonempty hp (by omega : 1 ≤ 1 + M)
  have hcard_pos : (0 : ℝ) < ((coprimeModP p (1 + M)).card : ℝ) := by exact_mod_cast hne.card_pos
  have hZ_pos : 0 < gibbsZ p c α M β := lt_of_lt_of_le zero_lt_one (gibbsZ_ge_one hp hp_odd hc hα hβ hpos)
  have hmart_fib : ∀ x₀ ∈ coprimeModP p (1 + M),
      (∑ j ∈ Finset.range p, (statSyracuseDensity p c α (M + 1) (x₀ + j * p ^ (1 + M)) /
        statSyracuseDensity p c α M x₀ - 1)) = 0 := fun x₀ hx₀ => by
    have hm := statSyracuseDensity_martingale (M := M) hp hp_odd hc hα hx₀
    have hfib_eq : liftFiber p (1 + M) x₀ = (Finset.range p).image (fun j => x₀ + j * p ^ (1 + M)) := by
      ext r; simp only [mem_liftFiber_iff, Finset.mem_image, Finset.mem_range]
      have hx := coprimeModP_mem_iff.mp hx₀
      have hpow : p ^ (1 + M + 1) = p * p ^ (1 + M) := by rw [pow_succ']
      constructor
      · intro ⟨hr, hrm⟩
        exact ⟨r / p ^ (1 + M), (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr
          (by rw [← hpow]; exact (coprimeModP_mem_iff.mp hr).1), by rw [mul_comm, ← hrm, Nat.mod_add_div]⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨by simpa [show 1 + (M + 1) = 1 + M + 1 by omega] using fib_mem_coprimeModP hx₀ hj,
          by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx.1]⟩
    rw [hfib_eq, Finset.sum_image (fun _ _ _ _ heq =>
      Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) (Nat.add_left_cancel heq))] at hm
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hsum : ∑ j ∈ Finset.range p, statSyracuseDensity p c α (M + 1) (x₀ + j * p ^ (1 + M)) =
        (p : ℝ) * statSyracuseDensity p c α M x₀ := by field_simp [hp_pos.ne'] at hm; linarith
    rw [hsum, mul_div_cancel_right₀ _ (hpos x₀ hx₀).ne', sub_self]
  have h1bounds : c_lo ≤ 1 ∧ 1 ≤ c_hi := by
    obtain ⟨x₀, hx₀⟩ := hne
    have hlo_s := Finset.sum_le_sum fun j hj => (le_div_iff₀ (hpos x₀ hx₀)).mpr (by
      simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hx₀).1] using
        (hTD _ (fib_mem_coprimeModP hx₀ (Finset.mem_range.mp hj))).1)
    have hhi_s := Finset.sum_le_sum fun j hj => (div_le_iff₀ (hpos x₀ hx₀)).mpr (by
      simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hx₀).1] using
        (hTD _ (fib_mem_coprimeModP hx₀ (Finset.mem_range.mp hj))).2)
    have hs1 : ∑ j ∈ Finset.range p, statSyracuseDensity p c α (M + 1) (x₀ + j * p ^ (1 + M)) /
        statSyracuseDensity p c α M x₀ = (p : ℝ) := by
      have := hmart_fib x₀ hx₀; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this; linarith
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hs1] at hlo_s hhi_s
    exact ⟨by nlinarith, by nlinarith⟩
  have hfib_bd : ∀ x₀ ∈ coprimeModP p (1 + M),
      c_hi ^ (-(β + 2)) * (β * (β + 1) / 2) * ((statSyracuseDensity p c α M x₀) ^ (-β) * tangentChi2 p c α M x₀) ≤
        ((∑ j ∈ Finset.range p, (statSyracuseDensity p c α (M + 1) (x₀ + j * p ^ (1 + M))) ^ (-β)) / (p : ℝ)) -
          (statSyracuseDensity p c α M x₀) ^ (-β) ∧
      ((∑ j ∈ Finset.range p, (statSyracuseDensity p c α (M + 1) (x₀ + j * p ^ (1 + M))) ^ (-β)) / (p : ℝ)) -
          (statSyracuseDensity p c α M x₀) ^ (-β) ≤
        c_lo ^ (-(β + 2)) * (β * (β + 1) / 2) * ((statSyracuseDensity p c α M x₀) ^ (-β) * tangentChi2 p c α M x₀) := by
    intro x₀ hx₀; have hx_pos := hpos x₀ hx₀
    have hpt : ∀ j ∈ Finset.range p,
        let r := statSyracuseDensity p c α (M + 1) (x₀ + j * p ^ (1 + M)) / statSyracuseDensity p c α M x₀
        c_hi ^ (-(β + 2)) * (β * (β + 1) / 2) * (r - 1) ^ 2 ≤ r ^ (-β) - 1 + β * (r - 1) ∧
        r ^ (-β) - 1 + β * (r - 1) ≤ c_lo ^ (-(β + 2)) * (β * (β + 1) / 2) * (r - 1) ^ 2 := fun j hj => by
      have ⟨hl, hh⟩ := hTD _ (fib_mem_coprimeModP hx₀ (Finset.mem_range.mp hj))
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hx₀).1] at hl hh
      exact rpow_neg_taylor_sandwich hβ hc_lo h1bounds.1 h1bounds.2 ((le_div_iff₀ hx_pos).mpr hl) ((div_le_iff₀ hx_pos).mpr hh)
    have hmid : (∑ j ∈ Finset.range p, ((statSyracuseDensity p c α (M + 1) (x₀ + j * p ^ (1 + M)) /
        statSyracuseDensity p c α M x₀) ^ (-β) - 1 + β * (statSyracuseDensity p c α (M + 1) (x₀ + j * p ^ (1 + M)) /
        statSyracuseDensity p c α M x₀ - 1))) / (p : ℝ) * (statSyracuseDensity p c α M x₀) ^ (-β) =
      (∑ j ∈ Finset.range p, (statSyracuseDensity p c α (M + 1) (x₀ + j * p ^ (1 + M))) ^ (-β)) / (p : ℝ) -
        (statSyracuseDensity p c α M x₀) ^ (-β) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hmart_fib x₀ hx₀, mul_zero, add_zero,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        sub_div, div_self hp_pos.ne', sub_mul, one_mul, div_mul_eq_mul_div, Finset.sum_mul]
      congr 1; congr 1; refine Finset.sum_congr rfl fun j hj => ?_
      have hl := (hTD _ (fib_mem_coprimeModP hx₀ (Finset.mem_range.mp hj))).1
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hx₀).1] at hl
      rw [Real.div_rpow ((mul_pos hc_lo hx_pos).le.trans hl) hx_pos.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx_pos (-β)).ne']
    have hfac_lo := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Finset.sum_le_sum fun j hj => (hpt j hj).1) hp_pos.le)
      (Real.rpow_pos_of_pos hx_pos (-β)).le
    have hfac_hi := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Finset.sum_le_sum fun j hj => (hpt j hj).2) hp_pos.le)
      (Real.rpow_pos_of_pos hx_pos (-β)).le
    rw [hmid, ← Finset.mul_sum] at hfac_lo hfac_hi
    have hl_eq :
        (c_hi ^ (-(β + 2)) * (β * (β + 1) / 2) *
            ∑ i ∈ Finset.range p,
              (statSyracuseDensity p c α (M + 1) (x₀ + i * p ^ (1 + M)) / statSyracuseDensity p c α M x₀ - 1) ^ 2) /
          (p : ℝ) * (statSyracuseDensity p c α M x₀) ^ (-β) =
        c_hi ^ (-(β + 2)) * (β * (β + 1) / 2) *
          ((statSyracuseDensity p c α M x₀) ^ (-β) * tangentChi2 p c α M x₀) := by
      dsimp [tangentChi2]; ring
    have hh_eq :
        (c_lo ^ (-(β + 2)) * (β * (β + 1) / 2) *
            ∑ i ∈ Finset.range p,
              (statSyracuseDensity p c α (M + 1) (x₀ + i * p ^ (1 + M)) / statSyracuseDensity p c α M x₀ - 1) ^ 2) /
          (p : ℝ) * (statSyracuseDensity p c α M x₀) ^ (-β) =
        c_lo ^ (-(β + 2)) * (β * (β + 1) / 2) *
          ((statSyracuseDensity p c α M x₀) ^ (-β) * tangentChi2 p c α M x₀) := by
      dsimp [tangentChi2]; ring
    rw [hl_eq] at hfac_lo; rw [hh_eq] at hfac_hi
    exact ⟨hfac_lo, hfac_hi⟩
  have hdiff_eq : gibbsZ p c α (M + 1) β - gibbsZ p c α M β =
      (∑ x₀ ∈ coprimeModP p (1 + M),
        ((∑ j ∈ Finset.range p, (statSyracuseDensity p c α (M + 1) (x₀ + j * p ^ (1 + M))) ^ (-β)) / (p : ℝ) -
          (statSyracuseDensity p c α M x₀) ^ (-β))) / ((coprimeModP p (1 + M)).card : ℝ) := by
    unfold gibbsZ
    rw [coprimeModP_sum_lift_eq hp, show 1 + (M + 1) = (1 + M) + 1 by omega,
      coprimeModP_card_succ_eq hp (by omega : 1 ≤ 1 + M),
      Finset.sum_sub_distrib, ← Finset.sum_div, sub_div, div_div, mul_comm (p : ℝ)]
  have hsum_lo := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (Finset.sum_le_sum fun x₀ hx₀ => (hfib_bd x₀ hx₀).1) hcard_pos.le) hZ_pos.le
  have hsum_hi := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (Finset.sum_le_sum fun x₀ hx₀ => (hfib_bd x₀ hx₀).2) hcard_pos.le) hZ_pos.le
  rw [← hdiff_eq, show (gibbsZ p c α (M + 1) β - gibbsZ p c α M β) / gibbsZ p c α M β = gibbsDelta p c α M β by
    unfold gibbsDelta; rw [sub_div, div_self hZ_pos.ne'], ← Finset.mul_sum] at hsum_lo hsum_hi
  exact ⟨by dsimp [vTilted]; rw [mul_div_assoc, mul_div_assoc] at hsum_lo; exact hsum_lo,
    by dsimp [vTilted]; rw [mul_div_assoc, mul_div_assoc] at hsum_hi; exact hsum_hi⟩

/-! ## 2. Warm-Region Superpolynomial Truncation & Cold-Tail Gronwall Reduction (`SB #723`) -/

/-- Warm subset `W_M(B) = {x₀ ∈ R_{1+M} | (M + 1)^{-B} ≤ H_M(x₀)}`. -/
def warmSet (p : ℕ) (c : ℤ) (α : ℝ) (M : ℕ) (B : ℝ) : Finset ℕ :=
  (coprimeModP p (1 + M)).filter (fun x₀ => ((M + 1 : ℕ) : ℝ) ^ (-B) ≤ statSyracuseDensity p c α M x₀)

/-- Cold subset `C_M(B) = {x₀ ∈ R_{1+M} | H_M(x₀) < (M + 1)^{-B}}`. -/
def coldSet (p : ℕ) (c : ℤ) (α : ℝ) (M : ℕ) (B : ℝ) : Finset ℕ :=
  (coprimeModP p (1 + M)).filter (fun x₀ => statSyracuseDensity p c α M x₀ < ((M + 1 : ℕ) : ℝ) ^ (-B))

/-- Warm-region weighted tangent `χ²`. -/
def warmGibbsChi2 (p : ℕ) (c : ℤ) (α : ℝ) (M : ℕ) (β B : ℝ) : ℝ :=
  (∑ x₀ ∈ warmSet p c α M B, (statSyracuseDensity p c α M x₀) ^ (-β) * tangentChi2 p c α M x₀) /
    ((coprimeModP p (1 + M)).card : ℝ)

/-- Cold-region weighted tangent `χ²`. -/
def coldGibbsChi2 (p : ℕ) (c : ℤ) (α : ℝ) (M : ℕ) (β B : ℝ) : ℝ :=
  (∑ x₀ ∈ coldSet p c α M B, (statSyracuseDensity p c α M x₀) ^ (-β) * tangentChi2 p c α M x₀) /
    ((coprimeModP p (1 + M)).card : ℝ)

/-- Cold-region Gibbs mass. -/
def coldGibbsZ (p : ℕ) (c : ℤ) (α : ℝ) (M : ℕ) (β B : ℝ) : ℝ :=
  (∑ x₀ ∈ coldSet p c α M B, (statSyracuseDensity p c α M x₀) ^ (-β)) /
    ((coprimeModP p (1 + M)).card : ℝ)

private lemma statSyracuseDensity_three_one_c1_eq_syracIterDist (M r : ℕ) (hr : r ∈ coprimeModP 3 (1 + M)) :
    statSyracuseDensity 3 1 1 M r =
      ((coprimeModP 3 (1 + M)).card : ℝ) * syracIterDist (1 + M) (1 + M) (r : ZMod (3 ^ (1 + M))) := by
  rw [statSyracuseDensity_three_one_eq_kirchhoffWeight (by decide) hr,
    kirchhoffWeight_pos_one_eq_two_div_21_towerEigVec (1 + M) (by omega) r,
    towerEigVec_eq_seven_mul_three_pow_syracIterDist (by omega) r,
    coprimeModP_card_three M, show 1 + M = M + 1 by omega, pow_succ']; ring

private lemma p3_a1_step_l1_decay (p_deg : ℕ) (hp1 : 1 ≤ p_deg) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℤ}, ¬ ((3 : ℤ) ∣ c) → ∀ M : ℕ,
      (∑ x₀ ∈ coprimeModP 3 (1 + M), ∑ j ∈ Finset.range 3,
        |statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) - statSyracuseDensity 3 c 1 M x₀|) /
        ((coprimeModP 3 (1 + (M + 1))).card : ℝ) ≤ C / ((M + 1 : ℕ) : ℝ) ^ p_deg := by
  obtain ⟨c₁, _, hstep_de⟩ :=
    twisted_liftDiffC_l1_double_exp_decay CollatzAnalytic.tao_twisted_proposition_1_17_double_exp
  refine ⟨Real.exp (Real.exp (c₁ * (p_deg : ℝ))), by positivity, fun {c} hc M => ?_⟩
  have hp : Nat.Prime 3 := by decide
  have hlift_abs : ∑ x₀ ∈ coprimeModP 3 (1 + M), ∑ j ∈ Finset.range 3,
        |statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) - statSyracuseDensity 3 c 1 M x₀| =
      ∑ r ∈ coprimeModP 3 (1 + (M + 1)),
        |statSyracuseDensity 3 c 1 (M + 1) r - statSyracuseDensity 3 c 1 M (r % 3 ^ (1 + M))| := by
    rw [coprimeModP_sum_lift_eq hp]
    refine Finset.sum_congr rfl fun x₀ hx₀ => Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hx₀).1]
  rw [hlift_abs]
  have hsum_c : ∑ r ∈ coprimeModP 3 (1 + (M + 1)),
        |statSyracuseDensity 3 c 1 (M + 1) r - statSyracuseDensity 3 c 1 M (r % 3 ^ (1 + M))| =
      ∑ y ∈ coprimeModP 3 (1 + (M + 1)),
        |statSyracuseDensity 3 1 1 (M + 1) y - statSyracuseDensity 3 1 1 M (y % 3 ^ (1 + M))| := by
    have ⟨hmem, hinj, hsurj⟩ := mulModP_mem_and_bij hp hc (by omega : 1 ≤ 1 + (M + 1))
    have himg : (coprimeModP 3 (1 + (M + 1))).image (mulModP 3 c (1 + (M + 1))) = coprimeModP 3 (1 + (M + 1)) :=
      Finset.eq_of_subset_of_card_le
        (fun _ hx => by rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩; exact hmem y hy)
        (Finset.card_le_card fun r hr => by obtain ⟨y, hy, hmy⟩ := hsurj r hr; exact Finset.mem_image.mpr ⟨y, hy, hmy⟩)
    conv_lhs => rw [← himg]
    rw [Finset.sum_image hinj]; refine Finset.sum_congr rfl fun y hy => ?_
    rw [statSyracuseDensity_mulModP_eq hp (by decide) hc one_pos (M + 1) y hy,
      mulModP_mod_dvd hp (by omega : 1 + M ≤ 1 + (M + 1)),
      statSyracuseDensity_mulModP_eq hp (by decide) hc one_pos M (y % 3 ^ (1 + M)) (mod_pow_mem_coprimeModP hp (by omega) hy)]
  rw [hsum_c]
  have hrew : (∑ y ∈ coprimeModP 3 (1 + (M + 1)),
        |statSyracuseDensity 3 1 1 (M + 1) y - statSyracuseDensity 3 1 1 M (y % 3 ^ (1 + M))|) /
        ((coprimeModP 3 (1 + (M + 1))).card : ℝ) =
      ∑ y ∈ coprimeModP 3 (1 + (M + 1)),
        |syracIterDist (1 + M + 1) (1 + M + 1) (y : ZMod (3 ^ (1 + M + 1))) -
          (1 / 3 : ℝ) * syracIterDist (1 + M) (1 + M) (projMod3Pow (1 + M + 1) (1 + M) (Nat.le_succ _) (y : ZMod (3 ^ (1 + M + 1))))| := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun y hy => ?_
    rw [statSyracuseDensity_three_one_c1_eq_syracIterDist (M + 1) y hy,
      statSyracuseDensity_three_one_c1_eq_syracIterDist M (y % 3 ^ (1 + M)) (mod_pow_mem_coprimeModP hp (by omega) hy),
      show 1 + (M + 1) = (1 + M) + 1 by omega, coprimeModP_card_succ_eq hp (by omega : 1 ≤ 1 + M)]
    have hproj : projMod3Pow (1 + M + 1) (1 + M) (Nat.le_succ _) (y : ZMod (3 ^ (1 + M + 1))) =
        ((y % 3 ^ (1 + M) : ℕ) : ZMod (3 ^ (1 + M))) := by
      rw [map_natCast]; conv_lhs => rw [← Nat.div_add_mod y (3 ^ (1 + M))]
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    rw [hproj]
    have hpos_c : (0 : ℝ) < ((coprimeModP 3 (1 + M)).card : ℝ) := by
      exact_mod_cast (coprimeModP_nonempty hp (by omega : 1 ≤ 1 + M)).card_pos
    rw [show ((3 : ℕ) : ℝ) * ((coprimeModP 3 (1 + M)).card : ℝ) * syracIterDist (1 + M + 1) (1 + M + 1) (y : ZMod (3 ^ (1 + M + 1))) -
        ((coprimeModP 3 (1 + M)).card : ℝ) * syracIterDist (1 + M) (1 + M) ((y % 3 ^ (1 + M) : ℕ) : ZMod (3 ^ (1 + M))) =
      (3 * ((coprimeModP 3 (1 + M)).card : ℝ)) *
        (syracIterDist (1 + M + 1) (1 + M + 1) (y : ZMod (3 ^ (1 + M + 1))) -
          (1 / 3 : ℝ) * syracIterDist (1 + M) (1 + M) ((y % 3 ^ (1 + M) : ℕ) : ZMod (3 ^ (1 + M)))) by push_cast; ring,
      abs_mul, abs_of_pos (by linarith), show ((3 : ℕ) : ℝ) = 3 by norm_num, mul_div_cancel_left₀ _ (by linarith)]
  rw [hrew]
  have hinj_z : Set.InjOn (fun y : ℕ => (y : ZMod (3 ^ (1 + M + 1)))) (coprimeModP 3 (1 + (M + 1)) : Set ℕ) :=
    fun _ h1 _ h2 heq => by
      have hv := congrArg ZMod.val heq
      rwa [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by rw [show 1 + M + 1 = 1 + (M + 1) by omega]; exact (coprimeModP_mem_iff.mp h1).1),
        Nat.mod_eq_of_lt (by rw [show 1 + M + 1 = 1 + (M + 1) by omega]; exact (coprimeModP_mem_iff.mp h2).1)] at hv
  have hle_univ : ∑ y ∈ coprimeModP 3 (1 + (M + 1)),
        |syracIterDist (1 + M + 1) (1 + M + 1) (y : ZMod (3 ^ (1 + M + 1))) -
          (1 / 3 : ℝ) * syracIterDist (1 + M) (1 + M) (projMod3Pow (1 + M + 1) (1 + M) (Nat.le_succ _) (y : ZMod (3 ^ (1 + M + 1))))| ≤
      ∑ w : ZMod (3 ^ (1 + M + 1)),
        |syracIterDist (1 + M + 1) (1 + M + 1) w -
          (1 / 3 : ℝ) * syracIterDist (1 + M) (1 + M) (projMod3Pow (1 + M + 1) (1 + M) (Nat.le_succ _) w)| := by
    let g : ZMod (3 ^ (1 + M + 1)) → ℝ := fun w =>
      |syracIterDist (1 + M + 1) (1 + M + 1) w -
        (1 / 3 : ℝ) * syracIterDist (1 + M) (1 + M) (projMod3Pow (1 + M + 1) (1 + M) (Nat.le_succ _) w)|
    exact (Finset.sum_image (f := g) hinj_z).symm.le.trans (Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _)
  have ht := hstep_de p_deg hp1 0 (1 + M)
  have hsd0 : ∀ k : ℕ, ∀ u : ZMod (3 ^ k), syrTwistedDist k 0 u = (syracIterDist k k u : ℂ) := fun k u => by
    unfold syrTwistedDist syracIterDist
    rw [← geomTupleExpect_ofReal k 1 (by norm_num) _ (fun _ _ _ => by split_ifs <;> norm_num)]
    exact geomTupleExpect_congr_len k _ _ fun _ _ => by split_ifs <;> simp
  simp_rw [show twistedStepChar 0 = 1 by simp [twistedStepChar]; norm_num, mul_one, hsd0] at ht
  simp_rw [show ∀ w : ZMod (3 ^ (1 + M + 1)),
      ‖(syracIterDist (1 + M + 1) (1 + M + 1) w : ℂ) -
        (1 / 3 : ℂ) * (syracIterDist (1 + M) (1 + M) (projMod3Pow (1 + M + 1) (1 + M) (Nat.le_succ _) w) : ℂ)‖ =
      |syracIterDist (1 + M + 1) (1 + M + 1) w -
        (1 / 3 : ℝ) * syracIterDist (1 + M) (1 + M) (projMod3Pow (1 + M + 1) (1 + M) (Nat.le_succ _) w)| from
    fun w => by
      rw [show (syracIterDist (1 + M + 1) (1 + M + 1) w : ℂ) -
          (1 / 3 : ℂ) * (syracIterDist (1 + M) (1 + M) (projMod3Pow (1 + M + 1) (1 + M) (Nat.le_succ _) w) : ℂ) =
        ((syracIterDist (1 + M + 1) (1 + M + 1) w -
          (1 / 3 : ℝ) * syracIterDist (1 + M) (1 + M) (projMod3Pow (1 + M + 1) (1 + M) (Nat.le_succ _) w) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]] at ht
  exact hle_univ.trans (ht.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : M + 1 ≤ 1 + M + 1)) p_deg)))

/-- **Theorem 5:** Unconditional `SB #723` superpolynomial warm-region truncation,
superpolynomial `gibbsDelta` decay for `0 < β < q₀`, and discrete Gronwall cold-tail reduction. -/
theorem p3_a1_gibbs_warm_truncation_and_cold_tail_gronwall {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) :
    (∀ β B : ℝ, 0 < β → 0 < B → ∀ A : ℕ, 1 ≤ A →
      ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
        warmGibbsChi2 3 c 1 M β B ≤ C / ((M + 1 : ℕ) : ℝ) ^ A) ∧
    (∀ β q₀ C₀ : ℝ, 0 < β → β < q₀ → 0 < C₀ →
      (∀ M : ℕ, 1 ≤ M → gibbsZ 3 c 1 M q₀ ≤ C₀) →
      ∀ A : ℕ, 1 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
        gibbsDelta 3 c 1 M β ≤ C / ((M + 1 : ℕ) : ℝ) ^ A) ∧
    (∀ β B : ℝ, 0 < β → 0 < B → ∀ a : ℕ → ℝ,
      (∀ M, 0 ≤ a M) → Summable a →
      (∀ M : ℕ, 1 ≤ M → coldGibbsChi2 3 c 1 M β B ≤ a M * coldGibbsZ 3 c 1 M β B) →
      ∃ C_Z : ℝ, 0 < C_Z ∧ ∀ M : ℕ, 1 ≤ M → gibbsZ 3 c 1 M β ≤ C_Z) := by
  have hp : Nat.Prime 3 := by decide
  have htd := statSyracuseDensity_three_one_tree_doubling_sandwich hc
  have hchi2_bd : ∀ M x₀ : ℕ, x₀ ∈ coprimeModP 3 (1 + M) →
      tangentChi2 3 c 1 M x₀ ≤ (5 / 7 : ℝ) * (statSyracuseDensity 3 c 1 M x₀)⁻¹ *
        ((∑ j ∈ Finset.range 3, |statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) -
          statSyracuseDensity 3 c 1 M x₀|) / 3) ∧
      tangentChi2 3 c 1 M x₀ ≤ (25 / 49 : ℝ) := by
    intro M x₀ hx₀; have hx_pos := statSyracuseDensity_three_one_pos hc hx₀
    have hpt : ∀ j ∈ Finset.range 3,
        |statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) / statSyracuseDensity 3 c 1 M x₀ - 1| ≤ 5 / 7 := fun j hj => by
      have hmem_fib : x₀ + j * 3 ^ (1 + M) ∈ coprimeModP 3 (1 + M + 1) := by
        simpa [show 1 + M + 1 = 1 + (M + 1) by omega] using
          fib_mem_coprimeModP hx₀ (Finset.mem_range.mp hj)
      have hhl := htd M (x₀ + j * 3 ^ (1 + M)) hmem_fib
      have hl := hhl.1
      have hh := hhl.2
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hx₀).1] at hl hh
      exact abs_le.mpr ⟨by linarith [(le_div_iff₀ hx_pos).mpr hl], by linarith [(div_le_iff₀ hx_pos).mpr hh]⟩
    refine ⟨?_, ?_⟩
    · unfold tangentChi2; norm_num
      have hle : ∑ j ∈ Finset.range 3,
          (statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) / statSyracuseDensity 3 c 1 M x₀ - 1) ^ 2 ≤
          ∑ j ∈ Finset.range 3, (5 / 7 : ℝ) * (statSyracuseDensity 3 c 1 M x₀)⁻¹ *
            |statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) - statSyracuseDensity 3 c 1 M x₀| :=
        Finset.sum_le_sum fun j hj => by
          have h := hpt j hj
          have hsq : (statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) / statSyracuseDensity 3 c 1 M x₀ - 1) ^ 2 ≤
              (5 / 7 : ℝ) * |statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) / statSyracuseDensity 3 c 1 M x₀ - 1| := by
            rw [← sq_abs]; nlinarith [abs_nonneg (statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) / statSyracuseDensity 3 c 1 M x₀ - 1)]
          refine hsq.trans_eq ?_
          rw [show statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) / statSyracuseDensity 3 c 1 M x₀ - 1 =
            (statSyracuseDensity 3 c 1 M x₀)⁻¹ * (statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) - statSyracuseDensity 3 c 1 M x₀) by
              field_simp [hx_pos.ne'], abs_mul, abs_of_pos (inv_pos.mpr hx_pos)]; ring
      rw [← Finset.mul_sum] at hle
      have hd := div_le_div_of_nonneg_right hle (by norm_num : (0 : ℝ) ≤ 3)
      rwa [mul_div_assoc] at hd
    · unfold tangentChi2; norm_num
      have hle : ∑ j ∈ Finset.range 3,
          (statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) / statSyracuseDensity 3 c 1 M x₀ - 1) ^ 2 ≤
          ∑ _j ∈ Finset.range 3, (25 / 49 : ℝ) :=
        Finset.sum_le_sum fun j hj => by
          have := hpt j hj; rw [← sq_abs]
          nlinarith [sq_abs (statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) / statSyracuseDensity 3 c 1 M x₀ - 1),
            abs_nonneg (statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) / statSyracuseDensity 3 c 1 M x₀ - 1)]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle; linarith
  have hwarm : ∀ β B : ℝ, 0 < β → 0 < B → ∀ A : ℕ, 1 ≤ A →
      ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
        warmGibbsChi2 3 c 1 M β B ≤ C / ((M + 1 : ℕ) : ℝ) ^ A := by
    intro β B hβ _ A _
    let p_deg : ℕ := Nat.ceil (B * (β + 1) + (A : ℝ)) + 1
    have hp_ge : B * (β + 1) + (A : ℝ) ≤ (p_deg : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    obtain ⟨C1, hC1, hl1⟩ := p3_a1_step_l1_decay p_deg (by omega)
    refine ⟨(5 / 7 : ℝ) * C1, by positivity, fun M _ => ?_⟩
    have hM_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M
    have hcard_pos : (0 : ℝ) < ((coprimeModP 3 (1 + M)).card : ℝ) := by
      exact_mod_cast (coprimeModP_nonempty hp (by omega : 1 ≤ 1 + M)).card_pos
    have hterm : ∀ x₀ ∈ warmSet 3 c 1 M B,
        (statSyracuseDensity 3 c 1 M x₀) ^ (-β) * tangentChi2 3 c 1 M x₀ ≤
          (5 / 7 : ℝ) * ((M + 1 : ℕ) : ℝ) ^ (B * (β + 1)) *
            ((∑ j ∈ Finset.range 3, |statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) -
              statSyracuseDensity 3 c 1 M x₀|) / 3) := fun x₀ hx₀ => by
      rcases Finset.mem_filter.mp hx₀ with ⟨hrm, hge⟩
      have hx_pos := statSyracuseDensity_three_one_pos hc hrm
      have hpow_le : (statSyracuseDensity 3 c 1 M x₀) ^ (-β) * (statSyracuseDensity 3 c 1 M x₀)⁻¹ ≤
          ((M + 1 : ℕ) : ℝ) ^ (B * (β + 1)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hx_pos, show -β + -1 = -(β + 1) by ring]
        exact (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hM_pos _) hge (by linarith)).trans_eq
          (by rw [← Real.rpow_mul hM_pos.le]; congr 1; ring)
      calc (statSyracuseDensity 3 c 1 M x₀) ^ (-β) * tangentChi2 3 c 1 M x₀
          ≤ (statSyracuseDensity 3 c 1 M x₀) ^ (-β) *
              ((5 / 7 : ℝ) * (statSyracuseDensity 3 c 1 M x₀)⁻¹ *
                ((∑ j ∈ Finset.range 3, |statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) -
                  statSyracuseDensity 3 c 1 M x₀|) / 3)) :=
              mul_le_mul_of_nonneg_left (hchi2_bd M x₀ hrm).1 (Real.rpow_nonneg hx_pos.le _)
        _ = (5 / 7 : ℝ) * ((statSyracuseDensity 3 c 1 M x₀) ^ (-β) * (statSyracuseDensity 3 c 1 M x₀)⁻¹) *
              ((∑ j ∈ Finset.range 3, |statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) -
                statSyracuseDensity 3 c 1 M x₀|) / 3) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num))
              (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))
    have hsum_le : warmGibbsChi2 3 c 1 M β B ≤
        (5 / 7 : ℝ) * ((M + 1 : ℕ) : ℝ) ^ (B * (β + 1)) * (C1 / ((M + 1 : ℕ) : ℝ) ^ p_deg) := by
      unfold warmGibbsChi2
      refine (div_le_div_of_nonneg_right ((Finset.sum_le_sum hterm).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)) hcard_pos.le).trans ?_
      rw [← Finset.mul_sum, ← Finset.sum_div, mul_div_assoc, div_div,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        ← coprimeModP_card_succ_eq hp (by omega : 1 ≤ 1 + M)]
      exact mul_le_mul_of_nonneg_left (hl1 hc M) (by positivity)
    refine hsum_le.trans ?_
    have hrew_l : (5 / 7 : ℝ) * ((M + 1 : ℕ) : ℝ) ^ (B * (β + 1)) * (C1 / ((M + 1 : ℕ) : ℝ) ^ p_deg) =
        ((5 / 7 : ℝ) * C1) * (((M + 1 : ℕ) : ℝ) ^ (B * (β + 1) - (p_deg : ℝ))) := by
      rw [Real.rpow_sub hM_pos, Real.rpow_natCast]; ring
    have hrew_r : ((5 / 7 : ℝ) * C1) / ((M + 1 : ℕ) : ℝ) ^ A =
        ((5 / 7 : ℝ) * C1) * (((M + 1 : ℕ) : ℝ) ^ (-(A : ℝ))) := by
      rw [Real.rpow_neg hM_pos.le, Real.rpow_natCast, div_eq_mul_inv]
    rw [hrew_l, hrew_r]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos M) (by linarith)) (by positivity)
  have hsplit : ∀ M : ℕ, ∀ β B : ℝ,
      gibbsZ 3 c 1 M β * vTilted 3 c 1 M β = warmGibbsChi2 3 c 1 M β B + coldGibbsChi2 3 c 1 M β B := fun M β B => by
    have hZ_pos : 0 < gibbsZ 3 c 1 M β := by
      unfold gibbsZ; exact div_pos (Finset.sum_pos (fun r hr => Real.rpow_pos_of_pos (statSyracuseDensity_three_one_pos hc hr) _)
        (coprimeModP_nonempty hp (by omega))) (by exact_mod_cast (coprimeModP_nonempty hp (by omega : 1 ≤ 1 + M)).card_pos)
    unfold vTilted warmGibbsChi2 coldGibbsChi2 warmSet coldSet
    rw [mul_div_cancel₀ _ hZ_pos.ne', ← add_div]; congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (coprimeModP 3 (1 + M))
      (fun x₀ => ((M + 1 : ℕ) : ℝ) ^ (-B) ≤ statSyracuseDensity 3 c 1 M x₀)]
    congr 1; congr 1; ext x₀; simp [not_le]
  refine ⟨hwarm, ?_, ?_⟩
  · intro β q₀ C₀ hβ hβq hC₀ hZ0 A hA1
    let B : ℝ := (A : ℝ) / (q₀ - β)
    obtain ⟨Cw, hCw, hwm⟩ := hwarm β B hβ (div_pos (by exact_mod_cast hA1) (sub_pos.mpr hβq)) A hA1
    let κ : ℝ := (2 / 7 : ℝ) ^ (-(β + 2)) * (β * (β + 1) / 2)
    refine ⟨κ * (Cw + C₀), by positivity, fun M hM => ?_⟩
    have hM_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M
    have hZ_ge1 := gibbsZ_ge_one (M := M) hp (by decide) hc one_pos hβ (fun r hr => statSyracuseDensity_three_one_pos hc hr)
    have hcold_bd : coldGibbsChi2 3 c 1 M β B ≤ C₀ / ((M + 1 : ℕ) : ℝ) ^ A := by
      unfold coldGibbsChi2
      have hterm : ∀ x₀ ∈ coldSet 3 c 1 M B,
          (statSyracuseDensity 3 c 1 M x₀) ^ (-β) * tangentChi2 3 c 1 M x₀ ≤
            ((M + 1 : ℕ) : ℝ) ^ (-(A : ℝ)) * (statSyracuseDensity 3 c 1 M x₀) ^ (-q₀) := fun x₀ hx₀ => by
        rcases Finset.mem_filter.mp hx₀ with ⟨hrm, hlt⟩
        have hx_pos := statSyracuseDensity_three_one_pos hc hrm
        have hch1 : tangentChi2 3 c 1 M x₀ ≤ 1 := (hchi2_bd M x₀ hrm).2.trans (by norm_num)
        calc (statSyracuseDensity 3 c 1 M x₀) ^ (-β) * tangentChi2 3 c 1 M x₀
            ≤ (statSyracuseDensity 3 c 1 M x₀) ^ (q₀ - β) * (statSyracuseDensity 3 c 1 M x₀) ^ (-q₀) := by
              have : (statSyracuseDensity 3 c 1 M x₀) ^ (-β) =
                (statSyracuseDensity 3 c 1 M x₀) ^ (q₀ - β) * (statSyracuseDensity 3 c 1 M x₀) ^ (-q₀) := by
                  rw [← Real.rpow_add hx_pos]; congr 1; ring
              rw [← this]; nlinarith [Real.rpow_pos_of_pos hx_pos (-β), hch1]
          _ ≤ (((M + 1 : ℕ) : ℝ) ^ (-B)) ^ (q₀ - β) * (statSyracuseDensity 3 c 1 M x₀) ^ (-q₀) :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx_pos.le hlt.le (sub_pos.mpr hβq).le)
                (Real.rpow_nonneg hx_pos.le _)
          _ = ((M + 1 : ℕ) : ℝ) ^ (-(A : ℝ)) * (statSyracuseDensity 3 c 1 M x₀) ^ (-q₀) := by
              rw [← Real.rpow_mul hM_pos.le]; congr 2; dsimp [B]; field_simp [(sub_pos.mpr hβq).ne']
      have hs := (Finset.sum_le_sum hterm).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ hr _ =>
        mul_nonneg (Real.rpow_nonneg hM_pos.le _) (Real.rpow_nonneg (statSyracuseDensity_three_one_pos hc hr).le _))
      rw [← Finset.mul_sum] at hs
      calc _ ≤ ((M + 1 : ℕ) : ℝ) ^ (-(A : ℝ)) * gibbsZ 3 c 1 M q₀ := by
              unfold gibbsZ; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)
        _ ≤ ((M + 1 : ℕ) : ℝ) ^ (-(A : ℝ)) * C₀ := mul_le_mul_of_nonneg_left (hZ0 M hM) (Real.rpow_nonneg hM_pos.le _)
        _ = C₀ / ((M + 1 : ℕ) : ℝ) ^ A := by rw [Real.rpow_neg hM_pos.le, Real.rpow_natCast, div_eq_mul_inv, mul_comm]
    have hv_bd : vTilted 3 c 1 M β ≤ (Cw + C₀) / ((M + 1 : ℕ) : ℝ) ^ A := by
      have hv_nn : 0 ≤ vTilted 3 c 1 M β := div_nonneg (div_nonneg (Finset.sum_nonneg fun x₀ hx₀ =>
        mul_nonneg (Real.rpow_nonneg (statSyracuseDensity_three_one_pos hc hx₀).le _)
          (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)))
        (Nat.cast_nonneg _)) (by linarith)
      have hprod : gibbsZ 3 c 1 M β * vTilted 3 c 1 M β ≤ (Cw + C₀) / ((M + 1 : ℕ) : ℝ) ^ A := by
        rw [hsplit M β B, add_div]; exact add_le_add (hwm M hM) hcold_bd
      nlinarith
    exact ((gibbs_delta_taylor_tree_doubling_sandwich (p := 3) (M := M) (c := c) (α := 1) (β := β)
      (c_lo := 2 / 7) (c_hi := 11 / 7) hp (by decide) hc one_pos hβ (by norm_num)
      (fun r hr => statSyracuseDensity_three_one_pos hc hr)
      (fun r hr => by simpa [show 1 + (M + 1) = 1 + M + 1 by omega] using htd M r hr)).2).trans
      ((mul_le_mul_of_nonneg_left hv_bd (by positivity)).trans_eq (by dsimp [κ]; ring))
  · intro β B hβ hB a ha_nn ha_sum hcold_rat
    obtain ⟨Cw, hCw, hwm⟩ := hwarm β B hβ hB 2 (by decide)
    let κ : ℝ := (2 / 7 : ℝ) ^ (-(β + 2)) * (β * (β + 1) / 2)
    let b : ℕ → ℝ := fun M => κ * a M + κ * Cw / ((M + 1 : ℕ) : ℝ) ^ 2
    have hκ_pos : 0 < κ := by dsimp [κ]; positivity
    have hb_nn : ∀ M, 0 ≤ b M := fun M =>
      add_nonneg (mul_nonneg hκ_pos.le (ha_nn M)) (div_nonneg (mul_nonneg hκ_pos.le hCw.le) (sq_nonneg _))
    have hb_sum : Summable b := (ha_sum.mul_left κ).add (by
      have hinv2 := (summable_nat_add_iff 1).mpr ((Real.summable_one_div_nat_pow (p := 2)).mpr (by decide : 1 < 2))
      have heq : (fun M : ℕ => κ * Cw * ((1 : ℝ) / ((M + 1 : ℕ) : ℝ) ^ 2)) =
          (fun M : ℕ => κ * Cw / ((M + 1 : ℕ) : ℝ) ^ 2) := by ext M; ring
      exact heq ▸ hinv2.mul_left (κ * Cw))
    have hstep : ∀ M : ℕ, 1 ≤ M → gibbsZ 3 c 1 (M + 1) β ≤ Real.exp (b M) * gibbsZ 3 c 1 M β := fun M hM => by
      have hZ_ge1 := gibbsZ_ge_one (M := M) hp (by decide) hc one_pos hβ (fun r hr => statSyracuseDensity_three_one_pos hc hr)
      have hcz_le : coldGibbsZ 3 c 1 M β B ≤ gibbsZ 3 c 1 M β :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ hr _ =>
          Real.rpow_nonneg (statSyracuseDensity_three_one_pos hc hr).le _) (Nat.cast_nonneg _)
      have hzv : gibbsZ 3 c 1 M β * vTilted 3 c 1 M β ≤ Cw / ((M + 1 : ℕ) : ℝ) ^ 2 + a M * gibbsZ 3 c 1 M β := by
        rw [hsplit M β B]
        exact add_le_add (hwm M hM) ((hcold_rat M hM).trans (mul_le_mul_of_nonneg_left hcz_le (ha_nn M)))
      have htd_up := (gibbs_delta_taylor_tree_doubling_sandwich (p := 3) (M := M) (c := c) (α := 1) (β := β)
        (c_lo := 2 / 7) (c_hi := 11 / 7) hp (by decide) hc one_pos hβ (by norm_num)
        (fun r hr => statSyracuseDensity_three_one_pos hc hr)
        (fun r hr => by simpa [show 1 + (M + 1) = 1 + M + 1 by omega] using htd M r hr)).2
      have hd_eq : gibbsZ 3 c 1 (M + 1) β - gibbsZ 3 c 1 M β = gibbsZ 3 c 1 M β * gibbsDelta 3 c 1 M β := by
        unfold gibbsDelta; field_simp [(by linarith : gibbsZ 3 c 1 M β ≠ 0)]
      have hinc : gibbsZ 3 c 1 (M + 1) β - gibbsZ 3 c 1 M β ≤ b M * gibbsZ 3 c 1 M β := by
        calc _ ≤ κ * (gibbsZ 3 c 1 M β * vTilted 3 c 1 M β) := by
              rw [hd_eq]; dsimp [κ]
              have h := mul_le_mul_of_nonneg_left htd_up (by linarith : 0 ≤ gibbsZ 3 c 1 M β)
              linarith
          _ ≤ κ * (Cw / ((M + 1 : ℕ) : ℝ) ^ 2 + a M * gibbsZ 3 c 1 M β) := mul_le_mul_of_nonneg_left hzv hκ_pos.le
          _ ≤ b M * gibbsZ 3 c 1 M β := by
              dsimp [b]
              have hterm_nn : 0 ≤ κ * Cw / ((M + 1 : ℕ) : ℝ) ^ 2 :=
                div_nonneg (mul_nonneg hκ_pos.le hCw.le) (sq_nonneg _)
              have hdiff : (κ * a M + κ * Cw / ((M + 1 : ℕ) : ℝ) ^ 2) * gibbsZ 3 c 1 M β -
                  κ * (Cw / ((M + 1 : ℕ) : ℝ) ^ 2 + a M * gibbsZ 3 c 1 M β) =
                (κ * Cw / ((M + 1 : ℕ) : ℝ) ^ 2) * (gibbsZ 3 c 1 M β - 1) := by ring
              linarith [mul_nonneg hterm_nn (by linarith : 0 ≤ gibbsZ 3 c 1 M β - 1)]
      exact (by linarith : gibbsZ 3 c 1 (M + 1) β ≤ (b M + 1) * gibbsZ 3 c 1 M β).trans
        (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (b M)) (by linarith))
    have hgron : ∀ n : ℕ, gibbsZ 3 c 1 (1 + n) β ≤ gibbsZ 3 c 1 1 β * Real.exp (∑ k ∈ Finset.range n, b (1 + k)) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
          rw [show 1 + (n + 1) = (1 + n) + 1 by omega, Finset.sum_range_succ, Real.exp_add]
          exact ((hstep (1 + n) (by omega)).trans (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)).trans_eq (by ring)
    have hZ1_pos : 0 < gibbsZ 3 c 1 1 β :=
      lt_of_lt_of_le zero_lt_one (gibbsZ_ge_one (M := 1) hp (by decide) hc one_pos hβ (fun r hr => statSyracuseDensity_three_one_pos hc hr))
    refine ⟨gibbsZ 3 c 1 1 β * Real.exp (∑' k, b k), by positivity, fun M hM => ?_⟩
    have hsum_le : ∑ k ∈ Finset.range (M - 1), b (1 + k) ≤ ∑' k, b k := by
      calc ∑ k ∈ Finset.range (M - 1), b (1 + k)
          = ∑ k ∈ (Finset.range (M - 1)).image (1 + ·), b k := (Finset.sum_image fun _ _ _ _ h => by omega).symm
        _ ≤ ∑' k, b k := hb_sum.sum_le_tsum _ (fun _ _ => hb_nn _)
    simpa [Nat.add_sub_cancel' hM] using (hgron (M - 1)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_le) hZ1_pos.le)

/-! ## 3. Non-Vacuity, 4-Regime Separation Witnesses, & Principal Bundled Theorem -/

/-- Exact criterion `1 - log r / (k * log p) < 2 ↔ 1 / p ^ k < r` for `p ≥ 2`, `k ≥ 1`, `r > 0`. -/
theorem alpha_max_lt_two_iff {p k : ℕ} {r : ℝ} (hp : 2 ≤ p) (hk : 1 ≤ k) (hr : 0 < r) :
    1 - Real.log r / ((k : ℝ) * Real.log (p : ℝ)) < 2 ↔ (1 : ℝ) / (p : ℝ) ^ k < r := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hden : 0 < (k : ℝ) * Real.log (p : ℝ) := mul_pos (by exact_mod_cast hk) (Real.log_pos (by exact_mod_cast hp))
  have hinv_log : -Real.log r = Real.log r⁻¹ := (Real.log_inv r).symm
  have hpk_log : (k : ℝ) * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ k) := (Real.log_pow _ _).symm
  constructor
  · intro h
    have h1 : -Real.log r < (k : ℝ) * Real.log (p : ℝ) := (div_lt_one hden).mp (by rw [neg_div]; linarith)
    rw [hinv_log, hpk_log] at h1
    rw [one_div]; exact (inv_lt_comm₀ hr (pow_pos hp_pos k)).mp
      ((Real.log_lt_log_iff (inv_pos.mpr hr) (pow_pos hp_pos k)).mp h1)
  · intro h
    have h2 : r⁻¹ < (p : ℝ) ^ k := by rw [one_div] at h; exact (inv_lt_comm₀ (pow_pos hp_pos k) hr).mp h
    have h1 : -Real.log r < (k : ℝ) * Real.log (p : ℝ) := by
      rw [hinv_log, hpk_log]; exact Real.log_lt_log (inv_pos.mpr hr) h2
    have h3 : -Real.log r / ((k : ℝ) * Real.log (p : ℝ)) < 1 := (div_lt_one hden).mpr h1
    rw [neg_div] at h3; linarith

/-- Non-vacuity and 4-regime separation witnesses across `α_max = 2` (exact `p = 3` tower values
plus exact/reference `p = 5` witnesses from `CATEGORY_LB_PAPER_ANALYSIS.md` Table 2.3). -/
theorem krasikov_multistep_nonvacuity_and_four_regime_separation :
    1 - Real.log (feketeKrasikovFloor 3 1) / Real.log 3 < 2 ∧
    (rLo3 4 = (4 / 91 : ℝ) ∧ 2 < 1 - Real.log (rLo3 4) / Real.log 3) ∧
    (1 - Real.log (1598 / 9709 : ℝ) / (2 * Real.log 3) < 2 ∧
     1 - Real.log (344 / 1000 : ℝ) / Real.log 5 < 2 ∧
     2 < 1 - Real.log (4 / 91 : ℝ) / Real.log 3 ∧
     2 < 1 - Real.log (2206 / 13981 : ℝ) / Real.log 5) ∧
    ((11 / 7 : ℝ) ^ (-(3 : ℝ)) * vTilted 3 1 1 0 1 ≤ gibbsDelta 3 1 1 0 1 ∧
     gibbsDelta 3 1 1 0 1 ≤ (2 / 7 : ℝ) ^ (-(3 : ℝ)) * vTilted 3 1 1 0 1) := by
  have hp3 : Nat.Prime 3 := by decide
  have h1 := p3_unit_alpha_mod27_alpha_max_lt_two (c := 1) (α := 1) (by decide) one_pos le_rfl
  have hr4 : rLo3 4 = (4 / 91 : ℝ) := by unfold rLo3 denomD3; norm_num
  have hlt_p5_twin : 1 - Real.log (344 / 1000 : ℝ) / Real.log 5 < 2 := by
    simpa using (alpha_max_lt_two_iff (p := 5) (k := 1) (r := 344 / 1000) (by decide) le_rfl (by norm_num)).mpr (by norm_num)
  have hgt_p3_a2 : 2 < 1 - Real.log (4 / 91 : ℝ) / Real.log 3 := by
    have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 4 / 91) (by norm_num : (4 / 91 : ℝ) < 1 / 3)
    rw [one_div, Real.log_inv] at h
    have hd := div_lt_div_of_pos_right h hlog3
    rw [neg_div, div_self hlog3.ne'] at hd; linarith
  have hgt_p5_a1 : 2 < 1 - Real.log (2206 / 13981 : ℝ) / Real.log 5 := by
    have hlog5 : 0 < Real.log (5 : ℝ) := Real.log_pos (by norm_num)
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2206 / 13981) (by norm_num : (2206 / 13981 : ℝ) < 1 / 5)
    rw [one_div, Real.log_inv] at h
    have hd := div_lt_div_of_pos_right h hlog5
    rw [neg_div, div_self hlog5.ne'] at hd; linarith
  have htd0 := gibbs_delta_taylor_tree_doubling_sandwich (p := 3) (M := 0) (c := 1) (α := 1) (β := 1)
    (c_lo := 2 / 7) (c_hi := 11 / 7) hp3 (by decide) (by decide) one_pos one_pos (by norm_num)
    (fun r hr => statSyracuseDensity_three_one_pos (by decide) hr)
    (fun r hr => by simpa using statSyracuseDensity_three_one_tree_doubling_sandwich (c := 1) (by decide) 0 r hr)
  refine ⟨h1.2.2.1.trans_lt h1.2.2.2, ⟨hr4, hr4 ▸ hgt_p3_a2⟩, ⟨h1.2.2.2, hlt_p5_twin, hgt_p3_a2, hgt_p5_a1⟩, ?_⟩
  simpa [show -((1 : ℝ) + 2) = -(3 : ℝ) by norm_num, show (1 : ℝ) * (1 + 1) / 2 = 1 by norm_num] using htd0

/-- **Principal bundled declaration (`SB #725`):** Universal multi-step Tree-Doubling, mod-`27`
Bernstein-certified all-`α ∈ (0, 1]` bound `α_max < 2`, exact two-sided Gibbs
Taylor-Tree-Doubling equivalence, superpolynomial warm-region truncation / cold-tail Gronwall
reduction, and non-vacuity / 4-regime separation witnesses.

Scope limit: `collatz_conjecture_closed = false`, `wall3_q1_closed = false`. -/
theorem krasikov_multistep_tree_doubling_and_warm_gibbs_core :
    (∀ {p B k : ℕ} {c : ℤ} {α c_lo c_hi : ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 1 ≤ k → 0 < α →
      (∀ w ∈ coprimeModP p (B + k),
        c_lo * statSyracuseDensity p c α (B - 1) (w % p ^ B) ≤ statSyracuseDensity p c α (B + k - 1) w ∧
        statSyracuseDensity p c α (B + k - 1) w ≤ c_hi * statSyracuseDensity p c α (B - 1) (w % p ^ B)) →
      ∀ M : ℕ, B ≤ M → ∀ r ∈ coprimeModP p (M + k),
        c_lo * statSyracuseDensity p c α (M - 1) (r % p ^ M) ≤ statSyracuseDensity p c α (M + k - 1) r ∧
        statSyracuseDensity p c α (M + k - 1) r ≤ c_hi * statSyracuseDensity p c α (M - 1) (r % p ^ M)) ∧
    (∀ {p B k : ℕ} {α c_lo : ℝ},
      p.Prime → p % 2 = 1 → 1 ≤ B → 1 ≤ k → 0 < α → 0 < c_lo →
      (∀ r ∈ coprimeModP p B, 0 < statSyracuseDensity p 1 α (B - 1) r) →
      (∀ w ∈ coprimeModP p (B + k),
        c_lo * statSyracuseDensity p 1 α (B - 1) (w % p ^ B) ≤ statSyracuseDensity p 1 α (B + k - 1) w) →
      c_lo ^ ((1 : ℝ) / (k : ℝ)) ≤ feketeKrasikovFloor p α) ∧
    (∀ {c : ℤ} {α : ℝ}, ¬ ((3 : ℤ) ∣ c) → 0 < α → α ≤ 1 →
      (5240 / 15257 : ℝ) ≤ (coprimeModP 3 3).inf' (by decide)
        (fun r => statSyracuseDensity 3 c α 2 r / statSyracuseDensity 3 c α 1 (r % 9)) ∧
      (1598 / 9709 : ℝ) ≤ (coprimeModP 3 3).inf' (by decide)
        (fun r => statSyracuseDensity 3 c α 2 r / statSyracuseDensity 3 c α 0 (r % 3)) ∧
      1 - Real.log (feketeKrasikovFloor 3 α) / Real.log 3 ≤
        1 - Real.log (1598 / 9709 : ℝ) / (2 * Real.log 3) ∧
      1 - Real.log (1598 / 9709 : ℝ) / (2 * Real.log 3) < 2) ∧
    (∀ {p M : ℕ} {c : ℤ} {α β c_lo c_hi : ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 0 < α → 0 < β → 0 < c_lo →
      (∀ r ∈ coprimeModP p (1 + M), 0 < statSyracuseDensity p c α M r) →
      (∀ r ∈ coprimeModP p (1 + (M + 1)),
        c_lo * statSyracuseDensity p c α M (r % p ^ (1 + M)) ≤ statSyracuseDensity p c α (M + 1) r ∧
        statSyracuseDensity p c α (M + 1) r ≤ c_hi * statSyracuseDensity p c α M (r % p ^ (1 + M))) →
      c_hi ^ (-(β + 2)) * (β * (β + 1) / 2) * vTilted p c α M β ≤ gibbsDelta p c α M β ∧
      gibbsDelta p c α M β ≤ c_lo ^ (-(β + 2)) * (β * (β + 1) / 2) * vTilted p c α M β) ∧
    (∀ {c : ℤ}, ¬ ((3 : ℤ) ∣ c) →
      (∀ β B : ℝ, 0 < β → 0 < B → ∀ A : ℕ, 1 ≤ A →
        ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
          warmGibbsChi2 3 c 1 M β B ≤ C / ((M + 1 : ℕ) : ℝ) ^ A) ∧
      (∀ β q₀ C₀ : ℝ, 0 < β → β < q₀ → 0 < C₀ →
        (∀ M : ℕ, 1 ≤ M → gibbsZ 3 c 1 M q₀ ≤ C₀) →
        ∀ A : ℕ, 1 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
          gibbsDelta 3 c 1 M β ≤ C / ((M + 1 : ℕ) : ℝ) ^ A) ∧
      (∀ β B : ℝ, 0 < β → 0 < B → ∀ a : ℕ → ℝ,
        (∀ M, 0 ≤ a M) → Summable a →
        (∀ M : ℕ, 1 ≤ M → coldGibbsChi2 3 c 1 M β B ≤ a M * coldGibbsZ 3 c 1 M β B) →
        ∃ C_Z : ℝ, 0 < C_Z ∧ ∀ M : ℕ, 1 ≤ M → gibbsZ 3 c 1 M β ≤ C_Z)) :=
  ⟨fun hp hpo hc hB hk hα hbase => statSyracuseDensity_multistep_ratio_mono hp hpo hc hB hk hα hbase,
   fun hp hpo hB hk hα hclo hpos hlo => feketeKrasikovFloor_ge_multistep_rmin_rpow hp hpo hB hk hα hclo hpos hlo,
   fun hc hα0 hα1 => p3_unit_alpha_mod27_alpha_max_lt_two hc hα0 hα1,
   fun hp hpo hc hα hβ hclo hpos htd => gibbs_delta_taylor_tree_doubling_sandwich hp hpo hc hα hβ hclo hpos htd,
   fun hc => p3_a1_gibbs_warm_truncation_and_cold_tail_gronwall hc⟩

end

end CollatzAnalytic.KrasikovMultistepTreeDoublingAndWarmGibbsCore

-- APAF Bioinformatics | KrasikovMultistepTreeDoublingAndWarmGibbsCore.lean | Approved | 2026-12-28
