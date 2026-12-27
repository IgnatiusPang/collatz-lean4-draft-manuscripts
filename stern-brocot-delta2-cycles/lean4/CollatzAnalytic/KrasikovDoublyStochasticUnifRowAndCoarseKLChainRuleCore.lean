/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleBase
import CollatzAnalytic.KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleDlog

/-!
# Exact Doubly-Stochastic `P_unif_row` & Rectangular Coarse Kernel (`SB #699` Core, Part B)

Unconditional, non-closing Side-A theorems (`collatz_conjecture_closed = false`; zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub
imports), combining `SB #699` Base (Part A: universal KL data-processing & 2-substep chain rule)
and `SB #699` Dlog (`mod p^k` discrete-log bijection & lift sums):

1. **Exact `mod p^2` preimage marginal** `(L_unif^T 1_{u ≡ r mod p^2})(u') = S_{p, α}(r) / p`
   for all non-Wieferich primitive-root odd primes `p`, all `B ≥ 3`, `0 < w_e < 1`, `r ∈ E_2`,
   and all `u' ∈ E_{B-1}`.
2. **Exact double stochasticity of `P_{unif, row}`** (`P_unif_row 1 = 1` AND `P_unif_row^T 1 = 1`),
   so uniform Haar is its exact stationary measure (`h_row = Haar`).
3. **Exact uniform-lift Perron-Frobenius `mod p^2` marginal** `π_unif(u ≡ r mod p^2) = S_{p, α}(r) / p`
   for all `B ≥ 3`, with certified `(3, 1)` exact marginal `[8/21, 11/21, 2/21]` (`sum = 1`).
4. **Exact rectangular coarse kernel `P_raw^{(k+1 → k)}`** policy-independence & `B`-invariance
   for all `2 ≤ k ≤ B - 2`.
5. **Principal declaration:** `krasikov_doubly_stochastic_unif_row_and_coarse_kl_chain_rule_core`.
-/

namespace CollatzAnalytic.KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleCore

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovHalvingChainEntryBandBase
open CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumBase
open CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumCore
open CollatzAnalytic.KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleBase
open CollatzAnalytic.KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleDlog

/-! ## 1. `L_unif`, `P_unif_row` & `mod p^2` Marginal Definitions -/

/-- Uniform-lift entry-band kernel `L_unif(u, u') = (1 / p) ∑_{t : Fin p} L_∞(u + t * p^(B-2), u')`. -/
def entryKernelUnif (p B : ℕ) (w_e : ℝ) (u u' : Fin (p ^ (B - 2))) : ℝ :=
  (p : ℝ)⁻¹ * ∑ t : Fin p,
    entryKernelInf p B w_e (u.val + t.val * p ^ (B - 2)) (gPowMod p (B - 1) u'.val)

/-- Policy entry-band kernel `L_σ(u, u') = L_∞(u + σ(u) * p^(B-2), u')`. -/
def entryKernelPolicy (p B : ℕ) (w_e : ℝ) (σ : Fin (p ^ (B - 2)) → Fin p)
    (u u' : Fin (p ^ (B - 2))) : ℝ :=
  entryKernelInf p B w_e (u.val + (σ u).val * p ^ (B - 2)) (gPowMod p (B - 1) u'.val)

/-- Row-normalised uniform-lift kernel `P_{unif, row}(u, u') = L_unif(u, u') / S_{p, w_e}(u mod p)`. -/
def pUnifRow (p B : ℕ) (hp : 0 < p) (w_e : ℝ) (u u' : Fin (p ^ (B - 2))) : ℝ :=
  entryKernelUnif p B w_e u u' / modP2RowSum p w_e ⟨u.val % p, Nat.mod_lt _ hp⟩

/-- Shared `Fin (p^(B-2))` to `entryBand p 1 (B-1)` reindexing helper (`1 ≤ k ≤ B - 1`). -/
lemma sum_fin_mod_eq_sum_entryBand {p B k : ℕ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (_hB : 3 ≤ B) (hk : 2 ≤ k) (hkB : k ≤ B - 1) (b_k : Fin (p ^ (k - 1))) :
    ∑ u' ∈ Finset.univ.filter (fun u' : Fin (p ^ (B - 2)) => u'.val % p ^ (k - 1) = b_k.val),
      f (gPowMod p (B - 1) u'.val) =
    ∑ x ∈ (entryBand p 1 (B - 1)).filter (fun x => x % p ^ k = gPowMod p k b_k.val), f x := by
  have hbij := dlog_mod_pk_bij (p := p) (k := B - 1) hp hp_odd hprim hnw (by omega)
  have hpeq : p ^ (B - 1 - 1) = p ^ (B - 2) := by rw [Nat.sub_sub]
  have hred : ∀ m : ℕ, gPowMod p (B - 1) m % p ^ k = gPowMod p k (m % p ^ (k - 1)) := fun m => by
    unfold gPowMod
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p hkB)]
    have hord := orderOf_two_pow_pred_mod_pow (p := p) (k := k) hp hp_odd hnw hk
    have hz : ((2 ^ ((p - 1) * m) : ℕ) : ZMod (p ^ k)) =
        ((2 ^ ((p - 1) * (m % p ^ (k - 1))) : ℕ) : ZMod (p ^ k)) := by
      push_cast; rw [pow_mul, pow_mul, ← hord, pow_mod_orderOf]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
  refine Finset.sum_nbij (fun u' : Fin (p ^ (B - 2)) => gPowMod p (B - 1) u'.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u' hu'
    refine Finset.mem_filter.mpr ⟨hbij.1 ⟨u'.val, lt_of_lt_of_eq u'.isLt hpeq.symm⟩, ?_⟩
    rw [hred, (Finset.mem_filter.mp hu').2]
  · intro a _ b _ h
    exact Fin.ext (congrArg Fin.val
      (hbij.2.1 ⟨a.val, lt_of_lt_of_eq a.isLt hpeq.symm⟩ ⟨b.val, lt_of_lt_of_eq b.isLt hpeq.symm⟩ h))
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hx_eb, hx_m⟩
    rw [← hbij.2.2] at hx_eb; rcases Finset.mem_image.mp hx_eb with ⟨m, _, rfl⟩
    refine ⟨⟨m.val, lt_of_lt_of_eq m.isLt hpeq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    have h_eq : gPowMod p (B - 1) m.val % p ^ k = gPowMod p (B - 1) b_k.val % p ^ k := by
      rw [hx_m, hred b_k.val, Nat.mod_eq_of_lt b_k.isLt]
    have h := (gPowMod_mod_pk_iff (p := p) (k := k) (B := B - 1) hp hp_odd hnw hk hkB).mp h_eq
    rwa [Nat.mod_eq_of_lt b_k.isLt] at h

/-- Shared `Fin (p^(B-2))` sum over all `u'` equals `entryBand p 1 (B-1)` filter `x % p = 1`. -/
lemma sum_fin_all_eq_sum_entryBand {p B : ℕ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1) (hB : 3 ≤ B) :
    ∑ u' : Fin (p ^ (B - 2)), f (gPowMod p (B - 1) u'.val) =
    ∑ x ∈ (entryBand p 1 (B - 1)).filter (fun x => x % p ^ 1 = 1), f x := by
  have hbij := dlog_mod_pk_bij (p := p) (k := B - 1) hp hp_odd hprim hnw (by omega)
  have hpeq : p ^ (B - 1 - 1) = p ^ (B - 2) := by rw [Nat.sub_sub]
  have hfilt : (entryBand p 1 (B - 1)).filter (fun x => x % p ^ 1 = 1) = entryBand p 1 (B - 1) :=
    Finset.filter_true_of_mem fun x hx => by
      have h1 : x % p = 1 % p := by exact_mod_cast (Finset.mem_filter.mp hx).2
      rw [pow_one, h1, Nat.mod_eq_of_lt hp.one_lt]
  rw [hfilt, ← hbij.2.2]
  exact Finset.sum_nbij (fun u' : Fin (p ^ (B - 2)) => gPowMod p (B - 1) u'.val)
    (fun u' _ => Finset.mem_image.mpr ⟨⟨u'.val, lt_of_lt_of_eq u'.isLt hpeq.symm⟩, Finset.mem_univ _, rfl⟩)
    (fun a _ b _ h => Fin.ext (congrArg Fin.val
      (hbij.2.1 ⟨a.val, lt_of_lt_of_eq a.isLt hpeq.symm⟩ ⟨b.val, lt_of_lt_of_eq b.isLt hpeq.symm⟩ h)))
    (fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
      exact ⟨⟨m.val, lt_of_lt_of_eq m.isLt hpeq⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

/-! ## 2. Exact `mod p^2` Preimage Marginal, Double Stochasticity & PF Marginal -/

/-- **Exact `mod p^2` Preimage Marginal Theorem (`B ≥ 3`):**
`(L_unif^T 1_{u ≡ r mod p})(u') = modP2RowSum p w_e r / p` for ALL `u' ∈ E_{B-1}`. -/
theorem entryBand_unif_left_mod_p2_marginal {p B : ℕ} {w_e : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hB : 3 ≤ B) (hw0 : 0 < w_e) (hw1 : w_e < 1)
    (r : Fin p) (u' : Fin (p ^ (B - 2))) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin (p ^ (B - 2)) => u.val % p = r.val),
      entryKernelUnif p B w_e u u' = modP2RowSum p w_e r / (p : ℝ) := by
  set d := p - 1
  let n_e := p ^ (B - 2)
  set n_l := p ^ (B - 1)
  have hd : 0 < d := by have := hp.two_le; omega
  have hne_pos : 0 < n_e := pow_pos hp.pos _
  have hflat : ∀ (j : Fin d),
      ∑ u ∈ Finset.univ.filter (fun u : Fin n_e => u.val % p = r.val),
        ∑ t : Fin p, entryGeoWeight p d n_l w_e (u.val + t.val * n_e)
          (dstIdxLevel p B j.val (gPowMod p (B - 1) u'.val)) j.val =
      ∑ q ∈ Finset.range n_e, entryGeoWeight p d n_l w_e (r.val + p * q)
        (dstIdxLevel p B j.val (gPowMod p (B - 1) u'.val)) j.val := fun j => by
    set dst_k := dstIdxLevel p B j.val (gPowMod p (B - 1) u'.val)
    let fib := (Finset.univ.filter fun u : Fin n_e => u.val % p = r.val) ×ˢ (Finset.univ : Finset (Fin p))
    rw [show ∑ u ∈ Finset.univ.filter (fun u : Fin n_e => u.val % p = r.val),
          ∑ t : Fin p, entryGeoWeight p d n_l w_e (u.val + t.val * n_e) dst_k j.val =
        ∑ ut ∈ fib, entryGeoWeight p d n_l w_e (ut.1.val + ut.2.val * n_e) dst_k j.val from
      (Finset.sum_product _ _ (fun ut : Fin n_e × Fin p =>
        entryGeoWeight p d n_l w_e (ut.1.val + ut.2.val * n_e) dst_k j.val)).symm]
    have hmod_r : ∀ ut ∈ fib, (ut.1.val + ut.2.val * n_e) % p = r.val := fun ut hut => by
      rcases dvd_pow_self p (by omega : B - 2 ≠ 0) with ⟨s, hs⟩
      rw [show ut.2.val * n_e = p * (ut.2.val * s) by change ut.2.val * p ^ (B - 2) = _; rw [hs]; ring,
          Nat.add_mul_mod_self_left, (Finset.mem_filter.mp (Finset.mem_product.mp hut).1).2]
    have hdiv_mem : ∀ ut ∈ fib, (ut.1.val + ut.2.val * n_e) / p ∈ Finset.range n_e := fun ut _ =>
      Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by
        have h1 : ut.1.val < n_e := ut.1.isLt
        have h2 : ut.2.val + 1 ≤ p := ut.2.isLt
        have : ut.2.val * n_e + n_e ≤ p * n_e := by nlinarith
        linarith))
    have hne_div : n_e = p * p ^ (B - 3) := by
      show p ^ (B - 2) = p * p ^ (B - 3)
      rw [show B - 2 = (B - 3) + 1 by omega, pow_succ, mul_comm]
    have hcard_fib : fib.card = n_e := by
      have hcf : (Finset.univ.filter fun u : Fin n_e => u.val % p = r.val).card = p ^ (B - 3) := by
        rw [← Finset.card_range (p ^ (B - 3))]
        refine Finset.card_bij (fun (u : Fin n_e) _ => u.val / p) ?_ ?_ ?_
        · intro u _; exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by
            rw [mul_comm, ← hne_div]; exact u.isLt))
        · intro u₁ hu₁ u₂ hu₂ hd_eq
          have h1 := Nat.div_add_mod u₁.val p; have h2 := Nat.div_add_mod u₂.val p
          rw [(Finset.mem_filter.mp hu₁).2, hd_eq] at h1
          rw [(Finset.mem_filter.mp hu₂).2] at h2
          exact Fin.ext (by linarith)
        · intro q hq
          have hq_lt : q < p ^ (B - 3) := Finset.mem_range.mp hq
          have hval_lt : r.val + p * q < n_e := by
            have := r.isLt; rw [hne_div]; nlinarith
          exact ⟨⟨r.val + p * q, hval_lt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]⟩,
            by rw [Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt r.isLt, zero_add]⟩
      rw [Finset.card_product, hcf, Finset.card_univ, Fintype.card_fin, mul_comm, ← hne_div]
    have hinj : ∀ a ∈ fib, ∀ b ∈ fib,
        (a.1.val + a.2.val * n_e) / p = (b.1.val + b.2.val * n_e) / p → a = b := fun a ha b hb hdiv => by
      have hval_eq : a.1.val + a.2.val * n_e = b.1.val + b.2.val * n_e := by
        have h1 := Nat.div_add_mod (a.1.val + a.2.val * n_e) p
        have h2 := Nat.div_add_mod (b.1.val + b.2.val * n_e) p
        rw [hdiv, hmod_r a ha] at h1; rw [hmod_r b hb] at h2; linarith
      have ht_eq : a.2 = b.2 := Fin.ext (by
        have := congrArg (· / n_e) hval_eq
        simpa [Nat.add_mul_div_right _ _ hne_pos, Nat.div_eq_of_lt a.1.isLt, Nat.div_eq_of_lt b.1.isLt] using this)
      exact Prod.ext (Fin.ext (by rw [ht_eq] at hval_eq; omega)) ht_eq
    refine Finset.sum_nbij (fun ut => (ut.1.val + ut.2.val * n_e) / p) hdiv_mem hinj ?_ ?_
    · have himg : fib.image (fun ut => (ut.1.val + ut.2.val * n_e) / p) = Finset.range n_e :=
        Finset.eq_of_subset_of_card_le
          (fun q hq => by rcases Finset.mem_image.mp hq with ⟨ut, hut, rfl⟩; exact hdiv_mem ut hut)
          (by rw [Finset.card_image_of_injOn hinj, hcard_fib, Finset.card_range])
      intro q hq; rw [← himg] at hq; exact Finset.mem_image.mp hq
    · intro ut hut; congr 1; have := Nat.div_add_mod (ut.1.val + ut.2.val * n_e) p
      rw [hmod_r ut hut] at this; linarith
  have hinner_eval : ∀ j : Fin d,
      ∑ q ∈ Finset.range n_e, entryGeoWeight p d n_l w_e (r.val + p * q)
        (dstIdxLevel p B j.val (gPowMod p (B - 1) u'.val)) j.val =
      (p : ℝ) * (1 - w_e) * (1 - w_e ^ (d * p))⁻¹ *
        w_e ^ (d * ((dstIdxLevel p 2 j.val 1 + p - r.val) % p) + (d - 1 - j.val)) := fun j => by
    set dst_k := dstIdxLevel p B j.val (gPowMod p (B - 1) u'.val)
    have hdst_mod : dst_k % p = dstIdxLevel p 2 j.val 1 := by
      have h1 := dstIdxLevel_mod_pk_eq (p := p) (B := B) (k := 1) (j := j.val)
        (u' := gPowMod p (B - 1) u'.val) hp hp_odd hprim hnw le_rfl (by omega)
      have h2 : gPowMod p (B - 1) u'.val % p = 1 := by
        have hm := (Finset.mem_filter.mp
          ((dlog_mod_pk_bij (p := p) (k := B - 1) hp hp_odd hprim hnw (by omega)).1
            ⟨u'.val, lt_of_lt_of_eq u'.isLt (by rw [Nat.sub_sub])⟩)).2
        have hn : gPowMod p (B - 1) u'.val % p = 1 % p := by exact_mod_cast hm
        rwa [Nat.mod_eq_of_lt hp.one_lt] at hn
      simpa [pow_one, h2] using h1
    have hbij_q := mod_sub_lift_quot_bij (p := p) (s := 1) (e := B - 2) (a := dst_k) (r := r.val) hp.pos
    have hnl_s : p ^ (1 + (B - 2)) = n_l := by show p ^ (1 + (B - 2)) = p ^ (B - 1); congr 1; omega
    have hr0_eq : (dst_k + p ^ 1 - r.val % p ^ 1) % p ^ 1 = (dstIdxLevel p 2 j.val 1 + p - r.val) % p := by
      have : NeZero p := ⟨hp.ne_zero⟩
      simp only [pow_one]
      have h1 : (((dst_k + p - r.val % p) % p : ℕ) : ZMod p) =
          (((dstIdxLevel p 2 j.val 1 + p - r.val) % p : ℕ) : ZMod p) := by
        rw [mod_sub_zmod_eq hp.pos, ZMod.natCast_mod, Nat.cast_sub (by have := r.isLt; omega),
            Nat.cast_add, ZMod.natCast_self, add_zero]
        have hm := congrArg (fun x : ℕ => (x : ZMod p)) hdst_mod
        simpa [ZMod.natCast_mod] using hm
      have hn := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
      change _ % p = _ % p at hn; rwa [Nat.mod_mod, Nat.mod_mod] at hn
    set r0 := (dstIdxLevel p 2 j.val 1 + p - r.val) % p
    have hsum_w : ∑ q ∈ Finset.range n_e,
        w_e ^ (d * ((dst_k + n_l - (r.val + p * q) % n_l) % n_l)) =
        ∑ q' ∈ Finset.range n_e, w_e ^ (d * (r0 + p * q')) := by
      refine Finset.sum_nbij (fun q => ((dst_k + n_l - (r.val + p * q) % n_l) % n_l) / p)
        (fun q hq => by simpa [hnl_s, pow_one] using hbij_q.2.2 q hq)
        (fun q₁ h₁ q₂ h₂ h => by simpa [hnl_s, pow_one] using hbij_q.2.1 q₁ h₁ q₂ h₂ (by simpa [hnl_s, pow_one] using h))
        ?_ ?_
      · have himg : (Finset.range n_e).image
            (fun q => ((dst_k + n_l - (r.val + p * q) % n_l) % n_l) / p) = Finset.range n_e :=
          Finset.eq_of_subset_of_card_le
            (fun q' hq' => by rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩; simpa [hnl_s, pow_one] using hbij_q.2.2 q hq)
            (by rw [Finset.card_image_of_injOn (fun q₁ h₁ q₂ h₂ h => by
                  simpa [hnl_s, pow_one] using hbij_q.2.1 q₁ h₁ q₂ h₂ (by simpa [hnl_s, pow_one] using h))])
        intro q' hq'; rw [← himg] at hq'; exact Finset.mem_image.mp hq'
      · intro q _
        have hrem : ((dst_k + n_l - (r.val + p * q) % n_l) % n_l) % p = r0 := by
          have h1 := hbij_q.1 q
          simp only [hnl_s, pow_one] at h1
          exact h1.trans (by simpa [pow_one] using hr0_eq)
        congr 2; have := Nat.div_add_mod ((dst_k + n_l - (r.val + p * q) % n_l) % n_l) p; linarith
    unfold entryGeoWeight
    have hfac : ∀ q ∈ Finset.range n_e,
        (p : ℝ) * (1 - w_e) * (1 - w_e ^ (d * n_l))⁻¹ *
          w_e ^ (d * ((dst_k + n_l - (r.val + p * q) % n_l) % n_l) + (d - 1 - j.val)) =
        ((p : ℝ) * (1 - w_e) * w_e ^ (d - 1 - j.val)) *
          ((1 - w_e ^ (d * n_l))⁻¹ * w_e ^ (d * ((dst_k + n_l - (r.val + p * q) % n_l) % n_l))) := by
      intro _ _; rw [pow_add]; ring
    rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, ← Finset.mul_sum, hsum_w]
    have hgl := geom_mod_lift_sum (p := p) (d := d) (s := 1) (e := B - 2) (r₀ := r0) hp.pos hd hw0 hw1
    rw [hnl_s, pow_one] at hgl; rw [Finset.mul_sum, hgl, pow_add]; ring
  have hrow_r := entryKernelInf_rowSum_eq (p := p) (B := B) (ku := r.val) hp hp_odd hprim hnw hB hw0 hw1
  have hrow_eval : ∑ u'' : Fin n_e, entryKernelInf p B w_e r.val (gPowMod p (B - 1) u''.val) =
      ∑ j : Fin d, (p : ℝ) * (1 - w_e) * (1 - w_e ^ (d * p))⁻¹ *
        w_e ^ (d * ((dstIdxLevel p 2 j.val 1 + p - r.val) % p) + (d - 1 - j.val)) := by
    have hb1 : 1 ∈ entryBand p 1 1 := Finset.mem_filter.mpr
      ⟨coprimeModP_mem_iff.mpr ⟨by rw [pow_one]; exact hp.one_lt,
        by rw [Nat.mod_eq_of_lt hp.one_lt]; norm_num⟩, Int.ModEq.refl 1⟩
    unfold entryKernelInf; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_fin_all_eq_sum_entryBand
      (f := fun x => entryGeoWeight p (p - 1) (p ^ (B - 1)) w_e r.val (dstIdxLevel p B j.val x) j.val)
      hp hp_odd hprim hnw hB]
    simpa [pow_one, Nat.mod_eq_of_lt r.isLt] using dstIdxLevel_lift_sum_eq (p := p) (B := B)
      (k := 1) (j := j.val) (b_k := 1) (ku := r.val) hp hp_odd hprim hnw le_rfl (by omega) hb1 hw0 hw1
  unfold entryKernelUnif
  rw [← Finset.mul_sum]
  have hsum_lhs : ∑ i ∈ Finset.univ.filter (fun u : Fin (p ^ (B - 2)) => u.val % p = r.val),
        ∑ t : Fin p, entryKernelInf p B w_e (i.val + t.val * p ^ (B - 2)) (gPowMod p (B - 1) u'.val) =
      ∑ j : Fin d, ∑ q ∈ Finset.range n_e, entryGeoWeight p d n_l w_e (r.val + p * q)
        (dstIdxLevel p B j.val (gPowMod p (B - 1) u'.val)) j.val := by
    have h1 : ∀ (i : Fin (p ^ (B - 2))) (t : Fin p),
        entryKernelInf p B w_e (i.val + t.val * p ^ (B - 2)) (gPowMod p (B - 1) u'.val) =
        ∑ j : Fin d, entryGeoWeight p d n_l w_e (i.val + t.val * n_e)
          (dstIdxLevel p B j.val (gPowMod p (B - 1) u'.val)) j.val := fun _ _ => rfl
    simp_rw [h1]
    rw [Finset.sum_congr rfl (fun _ _ => Finset.sum_comm), Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => hflat j
  rw [hsum_lhs]
  simp_rw [hinner_eval]
  rw [← hrow_eval, hrow_r,
      show (⟨r.val % p, Nat.mod_lt _ hp.pos⟩ : Fin p) = r from Fin.ext (Nat.mod_eq_of_lt r.isLt),
      div_eq_inv_mul]

/-- **Exact Double Stochasticity of `P_{unif, row}` (`B ≥ 3`):**
`P_unif_row 1 = 1`, `P_unif_row^T 1 = 1`, and uniform Haar is its exact stationary measure. -/
theorem entryBand_unif_row_doubly_stochastic {p B : ℕ} {w_e : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hB : 3 ≤ B) (hw0 : 0 < w_e) (hw1 : w_e < 1) :
    (∀ u : Fin (p ^ (B - 2)), ∑ u' : Fin (p ^ (B - 2)), pUnifRow p B hp.pos w_e u u' = 1) ∧
    (∀ u' : Fin (p ^ (B - 2)), ∑ u : Fin (p ^ (B - 2)), pUnifRow p B hp.pos w_e u u' = 1) ∧
    (∀ u' : Fin (p ^ (B - 2)),
      ∑ u : Fin (p ^ (B - 2)), ((p ^ (B - 2) : ℕ) : ℝ)⁻¹ * pUnifRow p B hp.pos w_e u u' =
        ((p ^ (B - 2) : ℕ) : ℝ)⁻¹) := by
  have hrow : ∀ u : Fin (p ^ (B - 2)),
      ∑ u' : Fin (p ^ (B - 2)), pUnifRow p B hp.pos w_e u u' = 1 := fun u => by
    unfold pUnifRow; rw [← Finset.sum_div]
    have hsum_unif : ∑ u' : Fin (p ^ (B - 2)), entryKernelUnif p B w_e u u' =
        modP2RowSum p w_e ⟨u.val % p, Nat.mod_lt _ hp.pos⟩ := by
      unfold entryKernelUnif; rw [← Finset.mul_sum, Finset.sum_comm]
      have ht : ∀ t : Fin p,
          ∑ u' : Fin (p ^ (B - 2)), entryKernelInf p B w_e (u.val + t.val * p ^ (B - 2))
            (gPowMod p (B - 1) u'.val) = modP2RowSum p w_e ⟨u.val % p, Nat.mod_lt _ hp.pos⟩ := fun t => by
        have h1 := entryKernelInf_rowSum_eq hp hp_odd hprim hnw hB hw0 hw1
          (ku := u.val + t.val * p ^ (B - 2))
        have hmod : (u.val + t.val * p ^ (B - 2)) % p = u.val % p := by
          rcases dvd_pow_self p (by omega : B - 2 ≠ 0) with ⟨s, hs⟩
          have : t.val * p ^ (B - 2) = p * (t.val * s) := by rw [hs]; ring
          rw [this, Nat.add_mul_mod_self_left]
        rwa [show (⟨(u.val + t.val * p ^ (B - 2)) % p, Nat.mod_lt _ hp.pos⟩ : Fin p) =
          ⟨u.val % p, Nat.mod_lt _ hp.pos⟩ from Fin.ext hmod] at h1
      simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact inv_mul_cancel_left₀ (by exact_mod_cast hp.ne_zero) _
    rw [hsum_unif, div_self (modP2RowSum_pos _ hp hp_odd hprim hnw hw0 hw1).ne']
  have hcol : ∀ u' : Fin (p ^ (B - 2)),
      ∑ u : Fin (p ^ (B - 2)), pUnifRow p B hp.pos w_e u u' = 1 := fun u' => by
    have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun u : Fin (p ^ (B - 2)) => (⟨u.val % p, Nat.mod_lt _ hp.pos⟩ : Fin p))
      (f := fun u => pUnifRow p B hp.pos w_e u u') (fun _ _ => Finset.mem_univ _)
    rw [← hpart]
    have hfib : ∀ r : Fin p,
        ∑ u ∈ Finset.univ.filter (fun u : Fin (p ^ (B - 2)) =>
            (⟨u.val % p, Nat.mod_lt _ hp.pos⟩ : Fin p) = r),
          pUnifRow p B hp.pos w_e u u' = (p : ℝ)⁻¹ := fun r => by
      have hf : (Finset.univ.filter fun u : Fin (p ^ (B - 2)) =>
            (⟨u.val % p, Nat.mod_lt _ hp.pos⟩ : Fin p) = r) =
          Finset.univ.filter (fun u : Fin (p ^ (B - 2)) => u.val % p = r.val) := by
        ext u; simp [Fin.ext_iff]
      rw [hf]
      have hcon : ∀ u ∈ Finset.univ.filter (fun u : Fin (p ^ (B - 2)) => u.val % p = r.val),
          pUnifRow p B hp.pos w_e u u' = entryKernelUnif p B w_e u u' / modP2RowSum p w_e r := by
        intro u hu; unfold pUnifRow
        rw [show (⟨u.val % p, Nat.mod_lt _ hp.pos⟩ : Fin p) = r from Fin.ext (Finset.mem_filter.mp hu).2]
      rw [Finset.sum_congr rfl hcon, ← Finset.sum_div,
          entryBand_unif_left_mod_p2_marginal hp hp_odd hprim hnw hB hw0 hw1 r u']
      field_simp [(modP2RowSum_pos r hp hp_odd hprim hnw hw0 hw1).ne',
        (by exact_mod_cast hp.ne_zero : (p : ℝ) ≠ 0)]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hp.ne_zero)
  exact ⟨hrow, hcol, fun u' => by rw [← Finset.mul_sum, hcol u', mul_one]⟩

/-- **Exact Uniform-Lift Perron-Frobenius `mod p^2` Marginal (`B ≥ 3`):**
For any right eigenvector `v_unif` with `L_unif v_unif = v_unif` and `(1 / n_e) ∑ v_unif = 1`,
`π_unif(u ≡ r mod p^2) = modP2RowSum p w_e r / p`. -/
theorem entryBand_unif_pf_mod_p2_marginal {p B : ℕ} {w_e : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hB : 3 ≤ B) (hw0 : 0 < w_e) (hw1 : w_e < 1)
    (v_unif : Fin (p ^ (B - 2)) → ℝ)
    (hRv : ∀ u, ∑ u' : Fin (p ^ (B - 2)), entryKernelUnif p B w_e u u' * v_unif u' = v_unif u)
    (hnorm : ∑ u' : Fin (p ^ (B - 2)), ((p ^ (B - 2) : ℕ) : ℝ)⁻¹ * v_unif u' = 1)
    (r : Fin p) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin (p ^ (B - 2)) => u.val % p = r.val),
      ((p ^ (B - 2) : ℕ) : ℝ)⁻¹ * v_unif u = modP2RowSum p w_e r / (p : ℝ) := by
  have h1 : ∀ u, ((p ^ (B - 2) : ℕ) : ℝ)⁻¹ * v_unif u =
      ∑ u' : Fin (p ^ (B - 2)),
        ((p ^ (B - 2) : ℕ) : ℝ)⁻¹ * v_unif u' * entryKernelUnif p B w_e u u' := fun u => by
    rw [← hRv u, Finset.mul_sum]; exact Finset.sum_congr rfl fun u' _ => by ring
  have hsw : ∑ u ∈ Finset.univ.filter (fun u : Fin (p ^ (B - 2)) => u.val % p = r.val),
        ((p ^ (B - 2) : ℕ) : ℝ)⁻¹ * v_unif u =
      ∑ u' : Fin (p ^ (B - 2)),
        ∑ u ∈ Finset.univ.filter (fun u : Fin (p ^ (B - 2)) => u.val % p = r.val),
          ((p ^ (B - 2) : ℕ) : ℝ)⁻¹ * v_unif u' * entryKernelUnif p B w_e u u' := by
    rw [Finset.sum_congr rfl (fun u _ => h1 u), Finset.sum_comm]
  rw [hsw]
  have h2 : ∀ u' : Fin (p ^ (B - 2)),
      ∑ u ∈ Finset.univ.filter (fun u : Fin (p ^ (B - 2)) => u.val % p = r.val),
        ((p ^ (B - 2) : ℕ) : ℝ)⁻¹ * v_unif u' * entryKernelUnif p B w_e u u' =
      ((p ^ (B - 2) : ℕ) : ℝ)⁻¹ * v_unif u' * (modP2RowSum p w_e r / (p : ℝ)) := fun u' => by
    rw [← Finset.mul_sum, entryBand_unif_left_mod_p2_marginal hp hp_odd hprim hnw hB hw0 hw1 r u']
  simp_rw [h2, ← Finset.sum_mul, hnorm, one_mul]

/-- Certified exact `(3, 1)` uniform-lift `mod 9` marginal `[8/21, 11/21, 2/21]` (`sum = 1`). -/
theorem entryBand_unif_pf_p3_alpha1_exact :
    modP2RowSum 3 (1 / 2) 0 / 3 = 8 / 21 ∧
    modP2RowSum 3 (1 / 2) 1 / 3 = 11 / 21 ∧
    modP2RowSum 3 (1 / 2) 2 / 3 = 2 / 21 ∧
    modP2RowSum 3 (1 / 2) 0 / 3 + modP2RowSum 3 (1 / 2) 1 / 3 + modP2RowSum 3 (1 / 2) 2 / 3 = 1 := by
  have h := entryBand_rowSum_p3_alpha1_exact
  exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2], by linarith [h.1, h.2.1, h.2.2]⟩

/-! ## 3. Exact Rectangular Coarse Kernel `P_raw^{(k+1 → k)}` Policy-Independence & `B`-Invariance -/

/-- Closed `B`-independent rectangular coarse kernel `P_raw^{(k+1 → k)}(a_{k+1}, b_k)`. -/
def rectCoarseKernel (p k : ℕ) (hp : 0 < p) (w_e : ℝ)
    (a_k1 : Fin (p ^ k)) (b_k : Fin (p ^ (k - 1))) : ℝ :=
  (modP2RowSum p w_e ⟨a_k1.val % p, Nat.mod_lt _ hp⟩)⁻¹ *
    ∑ j : Fin (p - 1),
      (p : ℝ) * (1 - w_e) * (1 - w_e ^ ((p - 1) * p ^ k))⁻¹ *
        w_e ^ ((p - 1) * ((dstIdxLevel p (k + 1) j.val (gPowMod p k b_k.val) + p ^ k - a_k1.val) % p ^ k) +
          (p - 1 - 1 - j.val))

/-- **Exact Rectangular Coarse Kernel Policy-Independence & `B`-Invariance (`2 ≤ k ≤ B - 2`):**
For every non-Wieferich primitive-root odd prime `p`, `2 ≤ k ≤ B - 2`, `0 < w_e < 1`,
every lift policy `σ`, every `u ≡ a_{k+1} (mod p^k)`, and every `b_k ∈ E_k`, the raw rectangular
transition kernel equals the `B`-independent closed form `rectCoarseKernel`. -/
theorem entryBand_coarse_rect_kernel_policy_indep_and_B_inv {p B k : ℕ} {w_e : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hk : 2 ≤ k) (hkB : k ≤ B - 2) (hw0 : 0 < w_e) (hw1 : w_e < 1)
    (σ : Fin (p ^ (B - 2)) → Fin p)
    (a_k1 : Fin (p ^ k)) (b_k : Fin (p ^ (k - 1)))
    (u : Fin (p ^ (B - 2))) (hu_a : u.val % p ^ k = a_k1.val) :
    (modP2RowSum p w_e ⟨a_k1.val % p, Nat.mod_lt _ hp.pos⟩)⁻¹ *
        ∑ u' ∈ Finset.univ.filter (fun u' : Fin (p ^ (B - 2)) => u'.val % p ^ (k - 1) = b_k.val),
          entryKernelPolicy p B w_e σ u u' =
      rectCoarseKernel p k hp.pos w_e a_k1 b_k ∧
    (modP2RowSum p w_e ⟨a_k1.val % p, Nat.mod_lt _ hp.pos⟩)⁻¹ *
        ∑ u' ∈ Finset.univ.filter (fun u' : Fin (p ^ (B - 2)) => u'.val % p ^ (k - 1) = b_k.val),
          entryKernelUnif p B w_e u u' =
      rectCoarseKernel p k hp.pos w_e a_k1 b_k := by
  have hsingle : ∀ ku : ℕ, ku % p ^ k = a_k1.val →
      (modP2RowSum p w_e ⟨a_k1.val % p, Nat.mod_lt _ hp.pos⟩)⁻¹ *
        ∑ u' ∈ Finset.univ.filter (fun u' : Fin (p ^ (B - 2)) => u'.val % p ^ (k - 1) = b_k.val),
          entryKernelInf p B w_e ku (gPowMod p (B - 1) u'.val) =
      rectCoarseKernel p k hp.pos w_e a_k1 b_k := fun ku hku => by
    have hb_mem : gPowMod p k b_k.val ∈ entryBand p 1 k :=
      (dlog_mod_pk_bij (p := p) (k := k) hp hp_odd hprim hnw hk).1 b_k
    unfold entryKernelInf rectCoarseKernel
    rw [Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_fin_mod_eq_sum_entryBand
      (f := fun x => entryGeoWeight p (p - 1) (p ^ (B - 1)) w_e ku (dstIdxLevel p B j.val x) j.val)
      hp hp_odd hprim hnw (by omega) hk (by omega) b_k]
    simpa [hku] using dstIdxLevel_lift_sum_eq (p := p) (B := B) (k := k) (j := j.val)
      (b_k := gPowMod p k b_k.val) (ku := ku) hp hp_odd hprim hnw (by omega) (by omega) hb_mem hw0 hw1
  have hku_mod : ∀ t : ℕ, (u.val + t * p ^ (B - 2)) % p ^ k = a_k1.val := fun t => by
    rcases Nat.pow_dvd_pow p hkB with ⟨q, hq⟩
    have : t * p ^ (B - 2) = p ^ k * (t * q) := by rw [hq]; ring
    rw [this, Nat.add_mul_mod_self_left, hu_a]
  refine ⟨hsingle _ (hku_mod (σ u).val), ?_⟩
  unfold entryKernelUnif
  rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc, mul_comm _ (p : ℝ)⁻¹, mul_assoc]
  have ht : ∀ t : Fin p,
      (modP2RowSum p w_e ⟨a_k1.val % p, Nat.mod_lt _ hp.pos⟩)⁻¹ *
        ∑ u' ∈ Finset.univ.filter (fun u' : Fin (p ^ (B - 2)) => u'.val % p ^ (k - 1) = b_k.val),
          entryKernelInf p B w_e (u.val + t.val * p ^ (B - 2)) (gPowMod p (B - 1) u'.val) =
      rectCoarseKernel p k hp.pos w_e a_k1 b_k := fun t => hsingle _ (hku_mod t.val)
  rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun t _ => ht t), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by exact_mod_cast hp.ne_zero) _

/-! ## 4. Principal Bundled Theorem (`SB #699`) -/

/-- **Principal Declaration (`SB #699`, `collatz_conjecture_closed = false`).** -/
theorem krasikov_doubly_stochastic_unif_row_and_coarse_kl_chain_rule_core :
    (∀ {n m₁ m₂ : ℕ} {L : Fin n → Fin n → ℝ} {ρ : ℝ} {v ν_L : Fin n → ℝ}
      (p_coarse : Fin n → Fin m₁) (p_fine : Fin n → Fin m₂) (refine : Fin m₂ → Fin m₁),
      refine ∘ p_fine = p_coarse →
      Function.Surjective refine → Function.Surjective p_fine →
      (∀ i j, 0 < L i j) → 0 < ρ → (∀ i, 0 < v i) → (∀ i, 0 < ν_L i) →
      (∀ i, ∑ j : Fin n, L i j * v j = ρ * v i) →
      (∀ j, ∑ i : Fin n, ν_L i * L i j = ρ * ν_L j) →
      (∑ i : Fin n, ν_L i * v i = 1) →
      let pi := biorthProb v ν_L
      let μ := edgeMeas pi (doobKernel L ρ v)
      let ν := edgeMeas pi (fun i j => L i j / ∑ k : Fin n, L i k)
      let logS := fun i : Fin n => Real.log (∑ k : Fin n, L i k)
      coarseDelta p_coarse p_coarse μ ν logS ≤ coarseDelta p_fine p_coarse μ ν logS ∧
      coarseDelta p_fine p_coarse μ ν logS ≤ coarseDelta p_fine p_fine μ ν logS ∧
      coarseDelta p_fine p_fine μ ν logS ≤ -Real.log ρ ∧
      coarseDelta id id μ ν logS = -Real.log ρ) ∧
    (∀ {p B : ℕ} {w_e : ℝ} (hp : p.Prime), p % 2 = 1 →
      orderOf (2 : ZMod p) = p - 1 → 2 ^ (p - 1) % p ^ 2 ≠ 1 → 3 ≤ B → 0 < w_e → w_e < 1 →
      (∀ (r : Fin p) (u' : Fin (p ^ (B - 2))),
        ∑ u ∈ Finset.univ.filter (fun u : Fin (p ^ (B - 2)) => u.val % p = r.val),
          entryKernelUnif p B w_e u u' = modP2RowSum p w_e r / (p : ℝ)) ∧
      (∀ u : Fin (p ^ (B - 2)), ∑ u' : Fin (p ^ (B - 2)), pUnifRow p B hp.pos w_e u u' = 1) ∧
      (∀ u' : Fin (p ^ (B - 2)), ∑ u : Fin (p ^ (B - 2)), pUnifRow p B hp.pos w_e u u' = 1) ∧
      (∀ (v_unif : Fin (p ^ (B - 2)) → ℝ),
        (∀ u, ∑ u' : Fin (p ^ (B - 2)), entryKernelUnif p B w_e u u' * v_unif u' = v_unif u) →
        (∑ u' : Fin (p ^ (B - 2)), ((p ^ (B - 2) : ℕ) : ℝ)⁻¹ * v_unif u' = 1) →
        ∀ r : Fin p,
          ∑ u ∈ Finset.univ.filter (fun u : Fin (p ^ (B - 2)) => u.val % p = r.val),
            ((p ^ (B - 2) : ℕ) : ℝ)⁻¹ * v_unif u = modP2RowSum p w_e r / (p : ℝ))) ∧
    (modP2RowSum 3 (1 / 2) 0 / 3 = 8 / 21 ∧
      modP2RowSum 3 (1 / 2) 1 / 3 = 11 / 21 ∧
      modP2RowSum 3 (1 / 2) 2 / 3 = 2 / 21 ∧
      modP2RowSum 3 (1 / 2) 0 / 3 + modP2RowSum 3 (1 / 2) 1 / 3 +
        modP2RowSum 3 (1 / 2) 2 / 3 = 1) ∧
    (∀ {p B k : ℕ} {w_e : ℝ} (hp : p.Prime), p % 2 = 1 →
      orderOf (2 : ZMod p) = p - 1 → 2 ^ (p - 1) % p ^ 2 ≠ 1 →
      2 ≤ k → k ≤ B - 2 → 0 < w_e → w_e < 1 →
      ∀ (σ : Fin (p ^ (B - 2)) → Fin p) (a_k1 : Fin (p ^ k)) (b_k : Fin (p ^ (k - 1)))
        (u : Fin (p ^ (B - 2))), u.val % p ^ k = a_k1.val →
      (modP2RowSum p w_e ⟨a_k1.val % p, Nat.mod_lt _ hp.pos⟩)⁻¹ *
          ∑ u' ∈ Finset.univ.filter (fun u' : Fin (p ^ (B - 2)) => u'.val % p ^ (k - 1) = b_k.val),
            entryKernelPolicy p B w_e σ u u' =
        rectCoarseKernel p k hp.pos w_e a_k1 b_k) := by
  refine ⟨?_, ?_, entryBand_unif_pf_p3_alpha1_exact, ?_⟩
  · intro n m₁ m₂ L ρ v ν_L p_coarse p_fine refine hfac href hfine hL hρ hv hν hRv hLν hNorm
    have h := coarse_kl_two_substep_chain_rule p_coarse p_fine refine hfac href hfine
      hL hρ hv hν hRv hLν hNorm
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2⟩
  · intro p B w_e hp hp_odd hprim hnw hB hw0 hw1
    have hds := entryBand_unif_row_doubly_stochastic hp hp_odd hprim hnw hB hw0 hw1
    exact ⟨fun r u' => entryBand_unif_left_mod_p2_marginal hp hp_odd hprim hnw hB hw0 hw1 r u',
      hds.1, hds.2.1,
      fun v_unif hRv hnorm r => entryBand_unif_pf_mod_p2_marginal hp hp_odd hprim hnw hB hw0 hw1 v_unif hRv hnorm r⟩
  · intro p B k w_e hp hp_odd hprim hnw hk hkB hw0 hw1 σ a_k1 b_k u hu
    exact (entryBand_coarse_rect_kernel_policy_indep_and_B_inv hp hp_odd hprim hnw hk hkB hw0 hw1 σ a_k1 b_k u hu).1

end

end CollatzAnalytic.KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleCore

-- APAF Bioinformatics | KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleCore.lean | Approved | 2026-12-27