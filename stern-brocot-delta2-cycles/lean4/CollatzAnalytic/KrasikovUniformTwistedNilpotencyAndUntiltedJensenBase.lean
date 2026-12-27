/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovDelayedControlPercolationAndFeynmanKacCGFCore

/-!
# Universal Twisted Rank-1 Nilpotency (`SB #701` Base, Part A.1-A.2)

Unconditional, non-closing Side-A theorems (`collatz_conjecture_closed = false`; zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub
imports; zero private helper clones), reusing `SB #682`, `SB #698`, `SB #699`, and `SB #700`
(`pUnifRow`, `entryKernelUnif`, `modP2RowSum`, `modP2RowSum_pos`, `dstIdxLevel`,
`dstIdxLevel_mod_pk_eq`, `geom_mod_lift_sum`, `mod_sub_lift_quot_bij`, `gPowMod`,
`gPowMod_mod_pk_iff`, `orderOf_two_pow_pred_mod_pow`, `entryBand_unif_left_mod_p2_marginal`,
`entryBand_unif_row_doubly_stochastic`, `IsCoarseEntry`, `tiltedUnifOp`):

1. General `mod p^2`-measurable weighted operator `M_w(u, u') = w(u mod p) * P_{unif, row, B}(u, u')`
   and Haar mean `mu_w = (1 / p) ∑ r, w r`.
2. Exact left eigenvector `1^T M_w = mu_w 1^T`.
3. Exact adjoint coarsening: for every `1 ≤ k ≤ B - 2`, `M_w^T` maps `(k + 1)`-coarse
   (`mod p^{k+1}`-measurable) vectors into `k`-coarse (`mod p^k`-measurable) vectors.
4. Exact `(B - 2)`-step rank-`1` collapse: for every `v : Fin (p ^ (B - 2)) → ℝ`,
   `(M_w^{B-2} v) u = mu_w^{B-2} * v_w u * ((1 / |E_{B-1}|) * ∑ u', v u')`,
   with `M_w v_w = mu_w v_w`, `(1 / |E_{B-1}|) * ∑ u, v_w u = 1`, and instantiations to
   `w = 1`, `w = modP2RowSum p w_e` (`L_unif`), and `w = modP2RowSum p w_e ^ β` (`SB #700`).
-/

namespace CollatzAnalytic.KrasikovUniformTwistedNilpotencyAndUntiltedJensenBase

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumBase
open CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumCore
open CollatzAnalytic.KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleDlog
open CollatzAnalytic.KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleCore
open CollatzAnalytic.KrasikovDelayedControlPercolationAndFeynmanKacCGFBase
open CollatzAnalytic.KrasikovDelayedControlPercolationAndFeynmanKacCGFCore

/-! ## 1. Weighted Uniform-Lift Operator & Exact Left Eigenvector -/

/-- Haar mean `μ_w = (1 / p) ∑_{r : Fin p} w r` of a `mod p^2`-measurable weight `w`. -/
def haarMeanW (p : ℕ) (w : Fin p → ℝ) : ℝ :=
  (p : ℝ)⁻¹ * ∑ r : Fin p, w r

/-- General `mod p^2`-weighted uniform-lift operator `M_w(u, u') = w(u mod p) * P_{unif, row, B}(u, u')`. -/
def twistedUnifOp (p B : ℕ) (hp : 0 < p) (w_e : ℝ) (w : Fin p → ℝ)
    (u u' : Fin (p ^ (B - 2))) : ℝ :=
  w ⟨u.val % p, Nat.mod_lt _ hp⟩ * pUnifRow p B hp w_e u u'

/-- Matrix form of `twistedUnifOp`. -/
def twistedUnifMat (p B : ℕ) (hp : 0 < p) (w_e : ℝ) (w : Fin p → ℝ) :
    Matrix (Fin (p ^ (B - 2))) (Fin (p ^ (B - 2))) ℝ :=
  Matrix.of (twistedUnifOp p B hp w_e w)

/-- Adjoint application `(M_w^T g)(u') = ∑ u, M_w(u, u') * g(u)`. -/
def applyMwT (p B : ℕ) (hp : 0 < p) (w_e : ℝ) (w : Fin p → ℝ)
    (g : Fin (p ^ (B - 2)) → ℝ) (u' : Fin (p ^ (B - 2))) : ℝ :=
  ∑ u : Fin (p ^ (B - 2)), twistedUnifOp p B hp w_e w u u' * g u

/-- Canonical right Perron vector `v_w(u) = (|E_{B-1}| / μ_w^{B-2}) * (M_w^{B-2}(u, 0))`. -/
def twistedRightVec (p B : ℕ) (hp : 0 < p) (w_e : ℝ) (w : Fin p → ℝ)
    (u : Fin (p ^ (B - 2))) : ℝ :=
  ((p ^ (B - 2) : ℕ) : ℝ) / (haarMeanW p w) ^ (B - 2) *
    (twistedUnifMat p B hp w_e w ^ (B - 2)) u ⟨0, pow_pos hp _⟩

lemma haarMeanW_pos {p : ℕ} {w : Fin p → ℝ} (hp : p.Prime) (hw : ∀ r, 0 < w r) :
    0 < haarMeanW p w :=
  mul_pos (inv_pos.mpr (by exact_mod_cast hp.pos))
    (Finset.sum_pos (fun r _ => hw r) ⟨⟨0, hp.pos⟩, Finset.mem_univ _⟩)

lemma entryGeoWeight_pos {p d n_l : ℕ} {w_e : ℝ} (hp : p.Prime) (hd : 0 < d) (hnl : 0 < n_l)
    (hw0 : 0 < w_e) (hw1 : w_e < 1) (ku dst j : ℕ) :
    0 < entryGeoWeight p d n_l w_e ku dst j := by
  unfold entryGeoWeight
  have hinv : 0 < (1 - w_e ^ (d * n_l))⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (pow_lt_one₀ hw0.le hw1 (Nat.mul_pos hd hnl).ne'))
  exact mul_pos (mul_pos (mul_pos (by exact_mod_cast hp.pos) (sub_pos.mpr hw1)) hinv) (pow_pos hw0 _)

lemma entryKernelInf_pos {p B : ℕ} {w_e : ℝ} (hp : p.Prime) (hw0 : 0 < w_e) (hw1 : w_e < 1)
    (ku u' : ℕ) : 0 < entryKernelInf p B w_e ku u' := by
  have hd : 0 < p - 1 := by have := hp.two_le; omega
  exact Finset.sum_pos (fun j _ => entryGeoWeight_pos hp hd (pow_pos hp.pos _) hw0 hw1 _ _ _)
    ⟨⟨0, hd⟩, Finset.mem_univ _⟩

lemma pUnifRow_pos {p B : ℕ} {w_e : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hw0 : 0 < w_e) (hw1 : w_e < 1) (u u' : Fin (p ^ (B - 2))) :
    0 < pUnifRow p B hp.pos w_e u u' := by
  unfold pUnifRow entryKernelUnif
  refine div_pos (mul_pos (inv_pos.mpr (by exact_mod_cast hp.pos)) ?_)
    (modP2RowSum_pos _ hp hp_odd hprim hnw hw0 hw1)
  exact Finset.sum_pos (fun _ _ => entryKernelInf_pos hp hw0 hw1 _ _) ⟨⟨0, hp.pos⟩, Finset.mem_univ _⟩

lemma twistedUnifOp_pos {p B : ℕ} {w_e : ℝ} {w : Fin p → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hw0 : 0 < w_e) (hw1 : w_e < 1) (hw : ∀ r, 0 < w r) (u u' : Fin (p ^ (B - 2))) :
    0 < twistedUnifOp p B hp.pos w_e w u u' :=
  mul_pos (hw _) (pUnifRow_pos hp hp_odd hprim hnw hw0 hw1 u u')

/-- Exact `mod p^2` fibre left sum: `∑_{u ≡ r (mod p)} M_w(u, u') = w r / p`. -/
lemma twistedUnifOp_left_mod_p2_sum {p B : ℕ} {w_e : ℝ} {w : Fin p → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hB : 3 ≤ B) (hw0 : 0 < w_e) (hw1 : w_e < 1)
    (r : Fin p) (u' : Fin (p ^ (B - 2))) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin (p ^ (B - 2)) => u.val % p = r.val),
      twistedUnifOp p B hp.pos w_e w u u' = w r / (p : ℝ) := by
  have hcon : ∀ u ∈ Finset.univ.filter (fun u : Fin (p ^ (B - 2)) => u.val % p = r.val),
      twistedUnifOp p B hp.pos w_e w u u' =
        w r / modP2RowSum p w_e r * entryKernelUnif p B w_e u u' := fun u hu => by
    unfold twistedUnifOp pUnifRow
    rw [show (⟨u.val % p, Nat.mod_lt _ hp.pos⟩ : Fin p) = r from Fin.ext (Finset.mem_filter.mp hu).2]
    ring
  rw [Finset.sum_congr rfl hcon, ← Finset.mul_sum,
      entryBand_unif_left_mod_p2_marginal hp hp_odd hprim hnw hB hw0 hw1 r u']
  have hS : modP2RowSum p w_e r ≠ 0 := (modP2RowSum_pos r hp hp_odd hprim hnw hw0 hw1).ne'
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp [hS, hp_ne]

/-- **Exact Left Eigenvector Identity (`1^T M_w = μ_w 1^T`):**
holds for ALL `w : Fin p → ℝ`, all non-Wieferich primitive-root odd primes `p`, and all `B ≥ 3`. -/
theorem twistedUnifOp_left_eigenvector {p B : ℕ} {w_e : ℝ} (w : Fin p → ℝ)
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hB : 3 ≤ B) (hw0 : 0 < w_e) (hw1 : w_e < 1)
    (u' : Fin (p ^ (B - 2))) :
    ∑ u : Fin (p ^ (B - 2)), twistedUnifOp p B hp.pos w_e w u u' = haarMeanW p w := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun u : Fin (p ^ (B - 2)) => (⟨u.val % p, Nat.mod_lt _ hp.pos⟩ : Fin p))
      (f := fun u => twistedUnifOp p B hp.pos w_e w u u') (fun _ _ => Finset.mem_univ _)]
  unfold haarMeanW; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hf : Finset.univ.filter (fun u : Fin (p ^ (B - 2)) =>
        (⟨u.val % p, Nat.mod_lt _ hp.pos⟩ : Fin p) = r) =
      Finset.univ.filter (fun u : Fin (p ^ (B - 2)) => u.val % p = r.val) := by
    ext u; simp [Fin.ext_iff]
  rw [hf, twistedUnifOp_left_mod_p2_sum hp hp_odd hprim hnw hB hw0 hw1 r u', div_eq_inv_mul]

/-- Exact instantiation: `M_1 = P_{unif, row}`, `M_S = L_unif`, `M_{S^β} = tiltedUnifOp`. -/
lemma twistedUnifOp_instantiations {p B : ℕ} {w_e β : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hw0 : 0 < w_e) (hw1 : w_e < 1) (u u' : Fin (p ^ (B - 2))) :
    twistedUnifOp p B hp.pos w_e (fun _ => 1) u u' = pUnifRow p B hp.pos w_e u u' ∧
    twistedUnifOp p B hp.pos w_e (modP2RowSum p w_e) u u' = entryKernelUnif p B w_e u u' ∧
    twistedUnifOp p B hp.pos w_e (fun r => (modP2RowSum p w_e r) ^ β) u u' =
      tiltedUnifOp p B hp.pos w_e β u u' := by
  refine ⟨one_mul _, ?_, rfl⟩
  unfold twistedUnifOp pUnifRow
  exact mul_div_cancel₀ _ (modP2RowSum_pos _ hp hp_odd hprim hnw hw0 hw1).ne'

/-! ## 2. Exact Adjoint Coarsening (`M_w^T : C_{k+1} → C_k` for `1 ≤ k ≤ B - 2`) -/

/-- Exact `mod p^k` fibre sum of `L_unif` depends only on `u'.val % p^(k - 1)` (`1 ≤ k ≤ B - 2`). -/
lemma entryBand_unif_left_mod_pk_eval {p B k : ℕ} {w_e : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hk : 1 ≤ k) (hkB : k ≤ B - 2) (hw0 : 0 < w_e) (hw1 : w_e < 1)
    (a : Fin (p ^ k)) (u' : Fin (p ^ (B - 2))) :
    let d := p - 1
    let g_k := gPowMod p k (u'.val % p ^ (k - 1))
    ∑ u ∈ Finset.univ.filter (fun u : Fin (p ^ (B - 2)) => u.val % p ^ k = a.val),
      entryKernelUnif p B w_e u u' =
      (p : ℝ)⁻¹ * ∑ j : Fin d,
        (p : ℝ) * (1 - w_e) * (1 - w_e ^ (d * p ^ k))⁻¹ *
          w_e ^ (d * ((dstIdxLevel p (k + 1) j.val g_k + p ^ k - a.val) % p ^ k) + (d - 1 - j.val)) := by
  intro d g_k
  let n_e := p ^ (B - 2)
  set n_l := p ^ (B - 1)
  set e := B - 1 - k
  have hB3 : 3 ≤ B := by omega
  have hd : 0 < d := by have := hp.two_le; omega
  have hne_pos : 0 < n_e := pow_pos hp.pos _
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hke : k + e = B - 1 := by omega
  have hnl_eq : p ^ (k + e) = n_l := by rw [hke]
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hflat : ∀ j : Fin d,
      ∑ u ∈ Finset.univ.filter (fun u : Fin n_e => u.val % p ^ k = a.val),
        ∑ t : Fin p, entryGeoWeight p d n_l w_e (u.val + t.val * n_e)
          (dstIdxLevel p B j.val (gPowMod p (B - 1) u'.val)) j.val =
      ∑ q ∈ Finset.range (p ^ e), entryGeoWeight p d n_l w_e (a.val + p ^ k * q)
        (dstIdxLevel p B j.val (gPowMod p (B - 1) u'.val)) j.val := fun j => by
    set dst_k := dstIdxLevel p B j.val (gPowMod p (B - 1) u'.val)
    let fib := (Finset.univ.filter fun u : Fin n_e => u.val % p ^ k = a.val) ×ˢ
      (Finset.univ : Finset (Fin p))
    rw [show ∑ u ∈ Finset.univ.filter (fun u : Fin n_e => u.val % p ^ k = a.val),
          ∑ t : Fin p, entryGeoWeight p d n_l w_e (u.val + t.val * n_e) dst_k j.val =
        ∑ ut ∈ fib, entryGeoWeight p d n_l w_e (ut.1.val + ut.2.val * n_e) dst_k j.val from
      (Finset.sum_product _ _ (fun ut : Fin n_e × Fin p =>
        entryGeoWeight p d n_l w_e (ut.1.val + ut.2.val * n_e) dst_k j.val)).symm]
    have hmod_a : ∀ ut ∈ fib, (ut.1.val + ut.2.val * n_e) % p ^ k = a.val := fun ut hut => by
      rcases Nat.pow_dvd_pow p hkB with ⟨s, hs⟩
      rw [show ut.2.val * n_e = p ^ k * (ut.2.val * s) by
            change ut.2.val * p ^ (B - 2) = _; rw [hs]; ring,
          Nat.add_mul_mod_self_left, (Finset.mem_filter.mp (Finset.mem_product.mp hut).1).2]
    have hdiv_mem : ∀ ut ∈ fib, (ut.1.val + ut.2.val * n_e) / p ^ k ∈ Finset.range (p ^ e) :=
      fun ut _ => Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hpk_pos).mpr (by
        have hlt_nl : ut.1.val + ut.2.val * n_e < n_l := by
          have h1 : ut.1.val < n_e := ut.1.isLt
          have h2 : ut.2.val + 1 ≤ p := ut.2.isLt
          have hmul : ut.2.val * n_e + n_e ≤ p * n_e := by nlinarith
          have hpne : p * n_e = n_l := by
            show p * p ^ (B - 2) = p ^ (B - 1)
            rw [show B - 1 = (B - 2) + 1 by omega, pow_succ, mul_comm]
          linarith
        have hmul_e : p ^ e * p ^ k = n_l := by rw [← pow_add, add_comm, hke]
        linarith))
    have hne_div : n_e = p ^ k * p ^ (B - 2 - k) := by
      show p ^ (B - 2) = p ^ k * p ^ (B - 2 - k); rw [← pow_add, Nat.add_sub_cancel' hkB]
    have hcard_fib : fib.card = p ^ e := by
      have hcf : (Finset.univ.filter fun u : Fin n_e => u.val % p ^ k = a.val).card =
          p ^ (B - 2 - k) := by
        rw [← Finset.card_range (p ^ (B - 2 - k))]
        refine Finset.card_bij (fun (u : Fin n_e) _ => u.val / p ^ k) ?_ ?_ ?_
        · intro u _; exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hpk_pos).mpr (by
            rw [mul_comm, ← hne_div]; exact u.isLt))
        · intro u₁ hu₁ u₂ hu₂ hd_eq
          have h1 := Nat.div_add_mod u₁.val (p ^ k)
          have h2 := Nat.div_add_mod u₂.val (p ^ k)
          rw [(Finset.mem_filter.mp hu₁).2, hd_eq] at h1
          rw [(Finset.mem_filter.mp hu₂).2] at h2
          exact Fin.ext (by linarith)
        · intro q hq
          have hq_lt : q < p ^ (B - 2 - k) := Finset.mem_range.mp hq
          have hval_lt : a.val + p ^ k * q < n_e := by
            have := a.isLt; rw [hne_div]; nlinarith
          exact ⟨⟨a.val + p ^ k * q, hval_lt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]⟩,
            by rw [Nat.add_mul_div_left _ _ hpk_pos, Nat.div_eq_of_lt a.isLt, zero_add]⟩
      rw [Finset.card_product, hcf, Finset.card_univ, Fintype.card_fin]
      show p ^ (B - 2 - k) * p = p ^ (B - 1 - k)
      rw [← pow_succ, show B - 2 - k + 1 = B - 1 - k by omega]
    have hinj : ∀ x ∈ fib, ∀ y ∈ fib,
        (x.1.val + x.2.val * n_e) / p ^ k = (y.1.val + y.2.val * n_e) / p ^ k → x = y :=
      fun x hx y hy hdiv => by
        have hval_eq : x.1.val + x.2.val * n_e = y.1.val + y.2.val * n_e := by
          have h1 := Nat.div_add_mod (x.1.val + x.2.val * n_e) (p ^ k)
          have h2 := Nat.div_add_mod (y.1.val + y.2.val * n_e) (p ^ k)
          rw [hdiv, hmod_a x hx] at h1; rw [hmod_a y hy] at h2; linarith
        have ht_eq : x.2 = y.2 := Fin.ext (by
          have := congrArg (· / n_e) hval_eq
          simpa [Nat.add_mul_div_right _ _ hne_pos, Nat.div_eq_of_lt x.1.isLt,
            Nat.div_eq_of_lt y.1.isLt] using this)
        exact Prod.ext (Fin.ext (by rw [ht_eq] at hval_eq; omega)) ht_eq
    refine Finset.sum_nbij (fun ut => (ut.1.val + ut.2.val * n_e) / p ^ k) hdiv_mem hinj ?_ ?_
    · have himg : fib.image (fun ut => (ut.1.val + ut.2.val * n_e) / p ^ k) =
          Finset.range (p ^ e) :=
        Finset.eq_of_subset_of_card_le
          (fun q hq => by rcases Finset.mem_image.mp hq with ⟨ut, hut, rfl⟩; exact hdiv_mem ut hut)
          (by rw [Finset.card_image_of_injOn hinj, hcard_fib, Finset.card_range])
      intro q hq; rw [← himg] at hq; exact Finset.mem_image.mp hq
    · intro ut hut; congr 1
      have := Nat.div_add_mod (ut.1.val + ut.2.val * n_e) (p ^ k)
      rw [hmod_a ut hut] at this; linarith
  have hinner_eval : ∀ j : Fin d,
      ∑ q ∈ Finset.range (p ^ e), entryGeoWeight p d n_l w_e (a.val + p ^ k * q)
        (dstIdxLevel p B j.val (gPowMod p (B - 1) u'.val)) j.val =
      (p : ℝ) * (1 - w_e) * (1 - w_e ^ (d * p ^ k))⁻¹ *
        w_e ^ (d * ((dstIdxLevel p (k + 1) j.val g_k + p ^ k - a.val) % p ^ k) + (d - 1 - j.val)) :=
    fun j => by
      set dst_k := dstIdxLevel p B j.val (gPowMod p (B - 1) u'.val)
      have hgk_mod : gPowMod p (B - 1) u'.val % p ^ k = g_k := by
        unfold g_k gPowMod
        rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega))]
        by_cases hk1 : k = 1
        · subst hk1; simp only [Nat.sub_self, pow_zero, Nat.mod_one, mul_zero, pow_one, pow_zero]
          have : Fact p.Prime := ⟨hp⟩
          have hz : ((2 ^ ((p - 1) * u'.val) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
            push_cast; rw [pow_mul, ZMod.pow_card_sub_one_eq_one fun h0 => by
              have hp2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
              have := hp.two_le; omega, one_pow]
          have hn := (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
          rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at hn
          rw [Nat.mod_eq_of_lt hp.one_lt]; exact hn
        · have hord := orderOf_two_pow_pred_mod_pow (p := p) (k := k) hp hp_odd hnw (by omega)
          have hz : ((2 ^ ((p - 1) * u'.val) : ℕ) : ZMod (p ^ k)) =
              ((2 ^ ((p - 1) * (u'.val % p ^ (k - 1))) : ℕ) : ZMod (p ^ k)) := by
            push_cast; rw [pow_mul, pow_mul, ← hord, pow_mod_orderOf]
          exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
      have hdst_mod : dst_k % p ^ k = dstIdxLevel p (k + 1) j.val g_k := by
        rw [dstIdxLevel_mod_pk_eq hp hp_odd hprim hnw hk (by omega), hgk_mod]
      have hbij_q := mod_sub_lift_quot_bij (p := p) (s := k) (e := e) (a := dst_k) (r := a.val) hp.pos
      have hr0_eq : (dst_k + p ^ k - a.val % p ^ k) % p ^ k =
          (dstIdxLevel p (k + 1) j.val g_k + p ^ k - a.val) % p ^ k := by
        have : NeZero (p ^ k) := ⟨hpk_pos.ne'⟩
        have hz : (((dst_k + p ^ k - a.val % p ^ k) % p ^ k : ℕ) : ZMod (p ^ k)) =
            (((dstIdxLevel p (k + 1) j.val g_k + p ^ k - a.val) % p ^ k : ℕ) : ZMod (p ^ k)) := by
          have hL := mod_sub_zmod_eq (N := p ^ k) (a := dst_k) (b := a.val) hpk_pos
          have hR := mod_sub_zmod_eq (N := p ^ k) (a := dstIdxLevel p (k + 1) j.val g_k) (b := a.val) hpk_pos
          rw [Nat.mod_eq_of_lt a.isLt] at hL hR
          rw [Nat.mod_eq_of_lt a.isLt, hL, hR]
          have hm := congrArg (fun x : ℕ => (x : ZMod (p ^ k))) hdst_mod
          simpa [ZMod.natCast_mod] using hm
        have hn := (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
        change _ % p ^ k = _ % p ^ k at hn; rwa [Nat.mod_mod, Nat.mod_mod] at hn
      set r0 := (dstIdxLevel p (k + 1) j.val g_k + p ^ k - a.val) % p ^ k
      have hsum_w : ∑ q ∈ Finset.range (p ^ e),
          w_e ^ (d * ((dst_k + n_l - (a.val + p ^ k * q) % n_l) % n_l)) =
          ∑ q' ∈ Finset.range (p ^ e), w_e ^ (d * (r0 + p ^ k * q')) := by
        refine Finset.sum_nbij
          (fun q => ((dst_k + n_l - (a.val + p ^ k * q) % n_l) % n_l) / p ^ k)
          (fun q hq => by simpa [hnl_eq] using hbij_q.2.2 q hq)
          (fun q₁ h₁ q₂ h₂ h => by
            simpa [hnl_eq] using hbij_q.2.1 q₁ h₁ q₂ h₂ (by simpa [hnl_eq] using h))
          ?_ ?_
        · have himg : (Finset.range (p ^ e)).image
              (fun q => ((dst_k + n_l - (a.val + p ^ k * q) % n_l) % n_l) / p ^ k) =
              Finset.range (p ^ e) :=
            Finset.eq_of_subset_of_card_le
              (fun q' hq' => by
                rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
                simpa [hnl_eq] using hbij_q.2.2 q hq)
              (by rw [Finset.card_image_of_injOn (fun q₁ h₁ q₂ h₂ h => by
                    simpa [hnl_eq] using hbij_q.2.1 q₁ h₁ q₂ h₂ (by simpa [hnl_eq] using h))])
          intro q' hq'; rw [← himg] at hq'; exact Finset.mem_image.mp hq'
        · intro q _
          have hrem : ((dst_k + n_l - (a.val + p ^ k * q) % n_l) % n_l) % p ^ k = r0 :=
            (show ((dst_k + n_l - (a.val + p ^ k * q) % n_l) % n_l) % p ^ k =
              (dst_k + p ^ k - a.val % p ^ k) % p ^ k by simpa [hnl_eq] using hbij_q.1 q).trans hr0_eq
          congr 2
          have := Nat.div_add_mod ((dst_k + n_l - (a.val + p ^ k * q) % n_l) % n_l) (p ^ k)
          linarith
      unfold entryGeoWeight
      have hfac : ∀ q ∈ Finset.range (p ^ e),
          (p : ℝ) * (1 - w_e) * (1 - w_e ^ (d * n_l))⁻¹ *
            w_e ^ (d * ((dst_k + n_l - (a.val + p ^ k * q) % n_l) % n_l) + (d - 1 - j.val)) =
          ((p : ℝ) * (1 - w_e) * w_e ^ (d - 1 - j.val)) *
            ((1 - w_e ^ (d * n_l))⁻¹ *
              w_e ^ (d * ((dst_k + n_l - (a.val + p ^ k * q) % n_l) % n_l))) := by
        intro _ _; rw [pow_add]; ring
      rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, ← Finset.mul_sum, hsum_w]
      have hgl := geom_mod_lift_sum (p := p) (d := d) (s := k) (e := e) (r₀ := r0) hp.pos hd hw0 hw1
      rw [hnl_eq] at hgl; rw [Finset.mul_sum, hgl, pow_add]; ring
  unfold entryKernelUnif
  rw [← Finset.mul_sum]
  congr 1
  have h1 : ∀ (i : Fin (p ^ (B - 2))) (t : Fin p),
      entryKernelInf p B w_e (i.val + t.val * p ^ (B - 2)) (gPowMod p (B - 1) u'.val) =
      ∑ j : Fin d, entryGeoWeight p d n_l w_e (i.val + t.val * n_e)
        (dstIdxLevel p B j.val (gPowMod p (B - 1) u'.val)) j.val := fun _ _ => rfl
  simp_rw [h1]
  rw [Finset.sum_congr rfl (fun _ _ => Finset.sum_comm), Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => (hflat j).trans (hinner_eval j)

/-- **Exact Adjoint Coarsening (`M_w^T : C_{k+1} → C_k` for ALL `1 ≤ k ≤ B - 2`):**
for ANY `mod p^2`-measurable weight `w : Fin p → ℝ`, `M_w^T` maps every `(k + 1)`-coarse
vector into a `k`-coarse vector! -/
theorem twistedUnifOp_adjoint_coarsen {p B k : ℕ} {w_e : ℝ} (w : Fin p → ℝ)
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hk : 1 ≤ k) (hkB : k ≤ B - 2) (hw0 : 0 < w_e) (hw1 : w_e < 1)
    (g : Fin (p ^ (B - 2)) → ℝ) (hg : IsCoarseEntry p B (k + 1) g) :
    IsCoarseEntry p B k (applyMwT p B hp.pos w_e w g) := by
  have hfib_eq : ∀ u' : Fin (p ^ (B - 2)),
      applyMwT p B hp.pos w_e w g u' =
        ∑ a : Fin (p ^ k),
          (w ⟨a.val % p, Nat.mod_lt _ hp.pos⟩ /
              modP2RowSum p w_e ⟨a.val % p, Nat.mod_lt _ hp.pos⟩ *
            g ⟨a.val, lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right hp.pos hkB)⟩) *
          (∑ u ∈ Finset.univ.filter (fun u : Fin (p ^ (B - 2)) => u.val % p ^ k = a.val),
            entryKernelUnif p B w_e u u') := fun u' => by
    unfold applyMwT
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun u : Fin (p ^ (B - 2)) => (⟨u.val % p ^ k, Nat.mod_lt _ (pow_pos hp.pos k)⟩ : Fin (p ^ k)))
        (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hf : Finset.univ.filter (fun u : Fin (p ^ (B - 2)) =>
          (⟨u.val % p ^ k, Nat.mod_lt _ (pow_pos hp.pos k)⟩ : Fin (p ^ k)) = a) =
        Finset.univ.filter (fun u : Fin (p ^ (B - 2)) => u.val % p ^ k = a.val) := by
      ext u; simp [Fin.ext_iff]
    rw [hf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hmod_k : u.val % p ^ k = a.val := (Finset.mem_filter.mp hu).2
    have hmod_p : u.val % p = a.val % p := by
      rw [← hmod_k, Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]
    have hg_eq : g u = g ⟨a.val, lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right hp.pos hkB)⟩ :=
      hg u ⟨a.val, lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right hp.pos hkB)⟩ (by
        simpa [Nat.add_sub_cancel, hmod_k] using (Nat.mod_eq_of_lt a.isLt).symm)
    unfold twistedUnifOp pUnifRow
    rw [show (⟨u.val % p, Nat.mod_lt _ hp.pos⟩ : Fin p) = ⟨a.val % p, Nat.mod_lt _ hp.pos⟩
          from Fin.ext hmod_p, hg_eq]
    ring
  intro u₁' u₂' heq
  rw [hfib_eq u₁', hfib_eq u₂']
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [entryBand_unif_left_mod_pk_eval hp hp_odd hprim hnw hk hkB hw0 hw1 a u₁',
      entryBand_unif_left_mod_pk_eval hp hp_odd hprim hnw hk hkB hw0 hw1 a u₂', heq]

/-! ## 3. Exact `(B - 2)`-Step Rank-`1` Collapse & Specialisations -/

/-- Iterated transpose action `(M_w^T)^m g` equals matrix-transpose power multiplication. -/
lemma iter_applyMwT_eq_pow_transpose {p B : ℕ} (hp : 0 < p) (w_e : ℝ) (w : Fin p → ℝ)
    (m : ℕ) (g : Fin (p ^ (B - 2)) → ℝ) (u' : Fin (p ^ (B - 2))) :
    (applyMwT p B hp w_e w)^[m] g u' =
      ∑ u : Fin (p ^ (B - 2)), (twistedUnifMat p B hp w_e w ^ m) u u' * g u := by
  induction m generalizing u' with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc ∑ v : Fin (p ^ (B - 2)), twistedUnifOp p B hp w_e w v u' * (applyMwT p B hp w_e w)^[k] g v
        = ∑ v : Fin (p ^ (B - 2)), ∑ u : Fin (p ^ (B - 2)),
            twistedUnifOp p B hp w_e w v u' * ((twistedUnifMat p B hp w_e w ^ k) u v * g u) :=
          Finset.sum_congr rfl fun v _ => by rw [ih v, Finset.mul_sum]
      _ = ∑ u : Fin (p ^ (B - 2)), ∑ v : Fin (p ^ (B - 2)),
            twistedUnifOp p B hp w_e w v u' * ((twistedUnifMat p B hp w_e w ^ k) u v * g u) :=
          Finset.sum_comm
      _ = ∑ u : Fin (p ^ (B - 2)), (twistedUnifMat p B hp w_e w ^ (k + 1)) u u' * g u := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [pow_succ, Matrix.mul_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun v _ => by
            show twistedUnifOp p B hp w_e w v u' * ((twistedUnifMat p B hp w_e w ^ k) u v * g u) =
              (twistedUnifMat p B hp w_e w ^ k) u v * twistedUnifOp p B hp w_e w v u' * g u
            ring

/-- **Exact `(B - 2)`-Step Rank-`1` Collapse Theorem (Part A.2):**
For every non-Wieferich primitive-root odd prime `p`, every `B ≥ 3`, `0 < w_e < 1`, and every
positive `mod p^2`-measurable weight `w : Fin p → ℝ`:
1. Every row of `M_w^{B-2}` is constant (`M_w^{B-2}(u, u') = μ_w^{B-2} * v_w(u) / |E_{B-1}|`),
2. For ALL `v : Fin (p ^ (B - 2)) → ℝ`,
   `(M_w^{B-2} v)(u) = μ_w^{B-2} * v_w(u) * ((1 / |E_{B-1}|) * ∑ u', v u')`,
3. `v_w` is strictly positive, Haar-normalised (`(1 / |E_{B-1}|) * ∑ u, v_w u = 1`), and an
   exact right eigenvector (`M_w v_w = μ_w v_w`),
4. `(M_w - μ_w I) * M_w^{B-2} = 0` and `M_w^{B-2} * (M_w - μ_w I) = 0`. -/
theorem twistedUnifMat_pow_rank1_collapse {p B : ℕ} {w_e : ℝ} (w : Fin p → ℝ)
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hB : 3 ≤ B) (hw0 : 0 < w_e) (hw1 : w_e < 1) (hw : ∀ r, 0 < w r) :
    let M := twistedUnifMat p B hp.pos w_e w
    let μ := haarMeanW p w
    let vw := twistedRightVec p B hp.pos w_e w
    let N : ℝ := ((p ^ (B - 2) : ℕ) : ℝ)
    (∀ u, 0 < vw u) ∧
    (N⁻¹ * ∑ u : Fin (p ^ (B - 2)), vw u = 1) ∧
    (∀ u u', (M ^ (B - 2)) u u' = μ ^ (B - 2) * vw u * N⁻¹) ∧
    (∀ v u, (M ^ (B - 2)).mulVec v u = μ ^ (B - 2) * vw u * (N⁻¹ * ∑ u', v u')) ∧
    (M.mulVec vw = μ • vw) ∧
    ((M - μ • (1 : Matrix (Fin (p ^ (B - 2))) (Fin (p ^ (B - 2))) ℝ)) * M ^ (B - 2) = 0) ∧
    (M ^ (B - 2) * (M - μ • (1 : Matrix (Fin (p ^ (B - 2))) (Fin (p ^ (B - 2))) ℝ)) = 0) := by
  intro M μ vw N
  have hμ_pos : 0 < μ := haarMeanW_pos hp hw
  have hN_pos : 0 < N := Nat.cast_pos.mpr (pow_pos hp.pos (B - 2))
  have hconst_entry : ∀ u u₁' u₂' : Fin (p ^ (B - 2)),
      (M ^ (B - 2)) u u₁' = (M ^ (B - 2)) u u₂' := fun u u₁' u₂' => by
    let e_u : Fin (p ^ (B - 2)) → ℝ := fun x => if x = u then 1 else 0
    have hind : ∀ m : ℕ, m ≤ B - 2 →
        IsCoarseEntry p B (B - 1 - m) ((applyMwT p B hp.pos w_e w)^[m] e_u) := by
      intro m hm; induction m with
      | zero =>
        intro x₁ x₂ heq
        simp only [Function.iterate_zero, id_eq, Nat.sub_zero,
          show B - 1 - 1 = B - 2 by omega] at heq ⊢
        rw [Nat.mod_eq_of_lt x₁.isLt, Nat.mod_eq_of_lt x₂.isLt] at heq
        simp [e_u, Fin.ext heq]
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have hc := ih (by omega)
        have hstep := twistedUnifOp_adjoint_coarsen (p := p) (B := B) (k := B - 1 - (k + 1)) w
          hp hp_odd hprim hnw (by omega) (by omega) hw0 hw1 _
          (by rwa [show B - 1 - (k + 1) + 1 = B - 1 - k by omega])
        exact hstep
    have hc_fin := hind (B - 2) le_rfl
    have heq_it := hc_fin u₁' u₂' (by
      simp [show B - 1 - (B - 2) - 1 = 0 by omega, pow_zero, Nat.mod_one])
    rw [iter_applyMwT_eq_pow_transpose, iter_applyMwT_eq_pow_transpose] at heq_it
    simpa [e_u, M] using heq_it
  have hmat_entry : ∀ u u', (M ^ (B - 2)) u u' = μ ^ (B - 2) * vw u * N⁻¹ := fun u u' => by
    rw [hconst_entry u u' ⟨0, pow_pos hp.pos _⟩]
    unfold vw twistedRightVec
    change (M ^ (B - 2)) u ⟨0, pow_pos hp.pos _⟩ =
      μ ^ (B - 2) * (N / μ ^ (B - 2) * (M ^ (B - 2)) u ⟨0, pow_pos hp.pos _⟩) * N⁻¹
    field_simp [hμ_pos.ne', hN_pos.ne']
  have hleft_pow : ∀ (m : ℕ) (u' : Fin (p ^ (B - 2))),
      ∑ u : Fin (p ^ (B - 2)), (M ^ m) u u' = μ ^ m := by
    intro m; induction m with
    | zero => intro u'; simp [Matrix.one_apply]
    | succ k ih =>
      intro u'; rw [pow_succ]
      simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      calc ∑ v : Fin (p ^ (B - 2)), (∑ u : Fin (p ^ (B - 2)), (M ^ k) u v) * M v u'
          = ∑ v : Fin (p ^ (B - 2)), μ ^ k * M v u' := by
              refine Finset.sum_congr rfl fun v _ => by rw [ih v]
        _ = μ ^ k * ∑ v : Fin (p ^ (B - 2)), M v u' := (Finset.mul_sum ..).symm
        _ = μ ^ k * μ := by
              congr 1; exact twistedUnifOp_left_eigenvector w hp hp_odd hprim hnw hB hw0 hw1 u'
        _ = μ ^ (k + 1) := (pow_succ μ k).symm
  have hvw_norm : N⁻¹ * ∑ u : Fin (p ^ (B - 2)), vw u = 1 := by
    have hsum := hleft_pow (B - 2) ⟨0, pow_pos hp.pos _⟩
    unfold vw twistedRightVec
    rw [← Finset.mul_sum, hsum]
    change N⁻¹ * (N / μ ^ (B - 2) * μ ^ (B - 2)) = 1
    field_simp [hμ_pos.ne', hN_pos.ne']
  have hpos_pow : ∀ (m : ℕ) (u u' : Fin (p ^ (B - 2))), 1 ≤ m → 0 < (M ^ m) u u' := by
    intro m; induction m with
    | zero => intro _ _ h; omega
    | succ k ih =>
      intro u u' _
      by_cases hk0 : k = 0
      · subst hk0; simpa [M, twistedUnifMat] using twistedUnifOp_pos hp hp_odd hprim hnw hw0 hw1 hw u u'
      · rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_pos (fun v _ => mul_pos (ih u v (by omega))
          (twistedUnifOp_pos hp hp_odd hprim hnw hw0 hw1 hw v u'))
          ⟨⟨0, pow_pos hp.pos _⟩, Finset.mem_univ _⟩
  have hvw_pos : ∀ u, 0 < vw u := fun u =>
    mul_pos (div_pos hN_pos (pow_pos hμ_pos _)) (hpos_pow (B - 2) u ⟨0, pow_pos hp.pos _⟩ (by omega))
  have hmulVec : ∀ v u, (M ^ (B - 2)).mulVec v u = μ ^ (B - 2) * vw u * (N⁻¹ * ∑ u', v u') :=
    fun v u => by
      simp only [Matrix.mulVec, dotProduct, hmat_entry u, mul_assoc, ← Finset.mul_sum]
  have hR_ann : M ^ (B - 2) * M = μ • M ^ (B - 2) := by
    ext u u'; rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    calc ∑ v : Fin (p ^ (B - 2)), (M ^ (B - 2)) u v * M v u'
        = ∑ v : Fin (p ^ (B - 2)), (μ ^ (B - 2) * vw u * N⁻¹) * M v u' :=
            Finset.sum_congr rfl fun v _ => by rw [hmat_entry u v]
      _ = (μ ^ (B - 2) * vw u * N⁻¹) * ∑ v : Fin (p ^ (B - 2)), M v u' := (Finset.mul_sum ..).symm
      _ = (μ ^ (B - 2) * vw u * N⁻¹) * μ := by
            congr 1; exact twistedUnifOp_left_eigenvector w hp hp_odd hprim hnw hB hw0 hw1 u'
      _ = μ * (M ^ (B - 2)) u u' := by rw [hmat_entry u u']; ring
  have hL_ann : M * M ^ (B - 2) = μ • M ^ (B - 2) := by
    have hcomm : M * M ^ (B - 2) = M ^ (B - 2) * M := by
      rw [← pow_succ', ← pow_succ]
    rw [hcomm, hR_ann]
  have hvw_eig : M.mulVec vw = μ • vw := funext fun u => by
    let u0 : Fin (p ^ (B - 2)) := ⟨0, pow_pos hp.pos _⟩
    have h := congrFun (congrFun hL_ann u) u0
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
    have hrew : ∀ v, M u v * (M ^ (B - 2)) v u0 = (μ ^ (B - 2) * N⁻¹) * (M u v * vw v) :=
      fun v => by rw [hmat_entry v u0]; ring
    rw [Finset.sum_congr rfl (fun v _ => hrew v), ← Finset.mul_sum, hmat_entry u u0] at h
    have hc_ne : μ ^ (B - 2) * N⁻¹ ≠ 0 := mul_ne_zero (pow_pos hμ_pos _).ne' (inv_pos.mpr hN_pos).ne'
    have h' : (μ ^ (B - 2) * N⁻¹) * (M.mulVec vw u) = (μ ^ (B - 2) * N⁻¹) * (μ * vw u) := by
      rw [Matrix.mulVec, dotProduct, h]; ring
    exact mul_left_cancel₀ hc_ne h'
  have hannL : (M - μ • 1) * M ^ (B - 2) = 0 := by
    rw [sub_mul, Matrix.smul_mul, one_mul, hL_ann, sub_self]
  have hannR : M ^ (B - 2) * (M - μ • 1) = 0 := by
    rw [mul_sub, Matrix.mul_smul, mul_one, hR_ann, sub_self]
  exact ⟨hvw_pos, hvw_norm, hmat_entry, hmulVec, hvw_eig, hannL, hannR⟩

/-- Corollary (`w = 1`): exact `(B - 2)`-step uniform Haar mixing `P_{unif, row}^{B-2} = (1/|E|) 1 1^T`. -/
theorem pUnifRow_pow_eq_haar {p B : ℕ} {w_e : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hB : 3 ≤ B) (hw0 : 0 < w_e) (hw1 : w_e < 1) :
    ∀ u u' : Fin (p ^ (B - 2)),
      (twistedUnifMat p B hp.pos w_e (fun _ => 1) ^ (B - 2)) u u' =
        ((p ^ (B - 2) : ℕ) : ℝ)⁻¹ := by
  have hcol := twistedUnifMat_pow_rank1_collapse (fun _ => 1) hp hp_odd hprim hnw hB hw0 hw1
    (fun _ => zero_lt_one)
  have hμ : haarMeanW p (fun _ => 1) = 1 := by
    unfold haarMeanW
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (by exact_mod_cast hp.ne_zero)
  have hrow1 : ∀ (m : ℕ) (u : Fin (p ^ (B - 2))),
      ∑ u' : Fin (p ^ (B - 2)), (twistedUnifMat p B hp.pos w_e (fun _ => 1) ^ m) u u' = 1 := by
    intro m; induction m with
    | zero => intro u; simp [Matrix.one_apply]
    | succ k ih =>
      intro u; rw [pow_succ']
      simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      calc ∑ v : Fin (p ^ (B - 2)), twistedUnifMat p B hp.pos w_e (fun _ => 1) u v *
              ∑ u' : Fin (p ^ (B - 2)), (twistedUnifMat p B hp.pos w_e (fun _ => 1) ^ k) v u'
          = ∑ v : Fin (p ^ (B - 2)), pUnifRow p B hp.pos w_e u v * 1 :=
              Finset.sum_congr rfl fun v _ => by rw [ih v]; simp [twistedUnifMat, twistedUnifOp]
        _ = 1 := by
              simp_rw [mul_one]
              exact (entryBand_unif_row_doubly_stochastic hp hp_odd hprim hnw hB hw0 hw1).1 u
  intro u u'
  have hsum := hrow1 (B - 2) u
  have hcon : ∀ v : Fin (p ^ (B - 2)),
      (twistedUnifMat p B hp.pos w_e (fun _ => 1) ^ (B - 2)) u v =
        (twistedUnifMat p B hp.pos w_e (fun _ => 1) ^ (B - 2)) u u' := fun v => by
    rw [hcol.2.2.1 u v, hcol.2.2.1 u u']
  rw [Finset.sum_congr rfl (fun v _ => hcon v), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
  have hN_ne : ((p ^ (B - 2) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (pow_pos hp.pos (B - 2)).ne'
  exact (eq_inv_of_mul_eq_one_right hsum)

end

end CollatzAnalytic.KrasikovUniformTwistedNilpotencyAndUntiltedJensenBase

-- APAF Bioinformatics | KrasikovUniformTwistedNilpotencyAndUntiltedJensenBase.lean | Approved | 2026-12-27
