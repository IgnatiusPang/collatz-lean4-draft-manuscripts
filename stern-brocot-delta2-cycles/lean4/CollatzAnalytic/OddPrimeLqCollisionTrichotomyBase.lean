/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Odd-Prime `L^q`-Collision Base: Modular Definitions, Haar Conservation, and Diagonal Superadditivity

Standalone pure-Mathlib base module for `SB #731` (zero legacy hub imports, zero `MeasureTheory`,
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`; `collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`).
Exact indexing parity with `SB #662`: `H_M(r) = statSyracuseDensity p c α (M - 1) r` on `coprimeModP p M`.
-/

namespace CollatzAnalytic.OddPrimeLqCollisionTrichotomyBase

noncomputable section

open scoped BigOperators Classical
open Real Set

/-! ## 1. Standalone Definitions Matching `SB #662` and Modular Foundations -/

def coprimeModP (p k : ℕ) : Finset ℕ := (Finset.range (p ^ k)).filter (fun r => r % p ≠ 0)
def mul2ModP (p k r : ℕ) : ℕ := (2 * r) % p ^ k
def mul2PowP (p k j r : ℕ) : ℕ := (2 ^ j * r) % p ^ k
def oddChildModP (p : ℕ) (c : ℤ) (k r₀ : ℕ) : ℕ :=
  ((((p : ℤ) * r₀ + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) % ((p ^ k : ℕ) : ℤ)).toNat
def dualCP (p : ℕ) (c : ℤ) (k : ℕ) (lam : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ r₀ ∈ coprimeModP p (k - 1), if oddChildModP p c k r₀ = s then lam r₀ else 0
def klCycleSum (p : ℕ) (c : ℤ) (k : ℕ) (α : ℝ) (lam : ℕ → ℝ) (r : ℕ) : ℝ :=
  let D := Nat.totient (p ^ k)
  (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))⁻¹ * ∑ j ∈ Finset.range D, (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α * dualCP p c k lam (mul2PowP p k j r)
def kirchhoffLamP (p : ℕ) (α : ℝ) : ℝ := (p : ℝ) ^ (α - 1) / ((2 : ℝ) ^ α - 1)
def klLiftIter (p : ℕ) (c : ℤ) (α : ℝ) (k₀ : ℕ) (g₀ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => g₀ | m + 1 => klCycleSum p c (k₀ + m + 1) α (klLiftIter p c α k₀ g₀ m)
def normalizedSyracuseDensity (p : ℕ) (c : ℤ) (α : ℝ) (M r : ℕ) : ℝ := klLiftIter p c α 1 (fun _ => 1) M r / (kirchhoffLamP p α) ^ M
def statSeedModP (p : ℕ) (c : ℤ) (α : ℝ) (u : ℕ) : ℝ := (1 / (p : ℝ)) * ∑ j ∈ Finset.range p, normalizedSyracuseDensity p c α 1 (u + j * p)
def statSyracuseDensity (p : ℕ) (c : ℤ) (α : ℝ) (M r : ℕ) : ℝ := klLiftIter p c α 1 (statSeedModP p c α) M r / (kirchhoffLamP p α) ^ M
def primeHaarMean (p k : ℕ) (f : ℕ → ℝ) : ℝ := (1 / ((coprimeModP p k).card : ℝ)) * ∑ r ∈ coprimeModP p k, f r
def cQDiag (p α q : ℝ) : ℝ := p ^ (q - 1) * ((2 : ℝ) ^ α - 1) ^ q / ((2 : ℝ) ^ (q * α) - 1)
def gammaAlpha (α : ℝ) : ℝ := (2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1)
def orderOfTwoModP (p : ℕ) : ℕ := orderOf (2 : ZMod p)
def coprimeEval (p k : ℕ) (f : ℕ → ℝ) (w : ℕ) : ℝ := if w ∈ coprimeModP p k then f w else 0
def affineShiftTm (p : ℕ) (c : ℤ) (k m w : ℕ) : ℕ :=
  let d1 := orderOfTwoModP p
  ((((2 ^ (m * d1) : ℕ) : ℤ) * w + (((2 ^ (m * d1) - 1) / p : ℕ) : ℤ) * c) % ((p ^ (k - 1) : ℕ) : ℤ)).toNat
def periodicGeomWt (D j : ℕ) (α : ℝ) : ℝ := ((1 - (2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α)) / (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α))

private lemma odd_pow_mod_two {p : ℕ} (ho : p % 2 = 1) (k : ℕ) : p ^ k % 2 = 1 := by
  induction k with | zero => simp | succ _ ih => rw [pow_succ, Nat.mul_mod, ih, ho]
lemma coprime_two_pow_p_pow {p : ℕ} (ho : p % 2 = 1) (j k : ℕ) : Nat.Coprime (2 ^ j) (p ^ k) :=
  ((Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by omega).pow_left j).pow_right k
lemma two_rpow_neg_lt_one {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ (-x) < 1 := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hx)
private lemma two_rpow_neg_nat_mul {j : ℕ} {α : ℝ} : (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) = ((2 : ℝ) ^ (-α)) ^ j := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
lemma pow_split_succ {p k : ℕ} (hk : 1 ≤ k) : p ^ k = p * p ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
lemma cQDiag_two_eq {p α : ℝ} (hα : 0 < α) : cQDiag p α 2 = p * ((2 : ℝ) ^ α - 1) / ((2 : ℝ) ^ α + 1) := by
  have h2gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα
  unfold cQDiag
  have h2sq : (2 : ℝ) ^ (2 * α) - 1 = ((2 : ℝ) ^ α - 1) * ((2 : ℝ) ^ α + 1) := by
    rw [mul_comm 2 α, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num; ring
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    show ((2 : ℝ) ^ α - 1) ^ (2 : ℝ) = ((2 : ℝ) ^ α - 1) * ((2 : ℝ) ^ α - 1) by norm_num; ring, h2sq]
  field_simp [(by linarith : (2 : ℝ) ^ α - 1 ≠ 0), (by linarith : (2 : ℝ) ^ α + 1 ≠ 0)]

lemma kirchhoffLamP_pos {p : ℕ} {α : ℝ} (hp : p.Prime) (hα : 0 < α) : 0 < kirchhoffLamP p α :=
  div_pos (Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _) (sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα))

lemma card_coprimeModP_eq_totient {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : (coprimeModP p k).card = Nat.totient (p ^ k) := by
  have heq : coprimeModP p k = (Finset.range (p ^ k)).filter (fun r => (p ^ k).Coprime r) := by
    ext r; simp only [coprimeModP, Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
    intro _; rw [Nat.coprime_pow_left_iff hk, hp.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
  rw [heq]; rfl

lemma card_coprimeModP_pos {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : 0 < (coprimeModP p k).card := by
  rw [card_coprimeModP_eq_totient hp hk]; exact Nat.totient_pos.mpr (pow_pos hp.pos k)

lemma card_coprimeModP_succ {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    ((coprimeModP p k).card : ℝ) = (p : ℝ) * ((coprimeModP p (k - 1)).card : ℝ) := by
  have h1 := (card_coprimeModP_eq_totient hp (by omega : 1 ≤ k)).trans (Nat.totient_prime_pow hp (by omega : 0 < k))
  have h2 := (card_coprimeModP_eq_totient hp (by omega : 1 ≤ k - 1)).trans (Nat.totient_prime_pow hp (by omega : 0 < k - 1))
  exact_mod_cast (show (coprimeModP p k).card = p * (coprimeModP p (k - 1)).card by
    rw [h1, h2, pow_split_succ (by omega : 1 ≤ k - 1)]; ring)

lemma oddChildModP_lt {p k r₀ : ℕ} {c : ℤ} (hp : p.Prime) : oddChildModP p c k r₀ < p ^ k := by
  have hpos : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
  have := Int.emod_lt_of_pos (((p : ℤ) * r₀ + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) hpos
  have := Int.emod_nonneg (((p : ℤ) * r₀ + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) hpos.ne'
  unfold oddChildModP; omega

lemma two_mul_oddChildModP_modEq {p k r₀ : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    (2 : ℤ) * (oddChildModP p c k r₀ : ℤ) ≡ (p : ℤ) * r₀ + c [ZMOD ((p ^ k : ℕ) : ℤ)] := by
  have hpos : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
  have hcast : (oddChildModP p c k r₀ : ℤ) = (((p : ℤ) * r₀ + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) % ((p ^ k : ℕ) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  have hinv : 2 * ((p ^ k + 1) / 2) = p ^ k + 1 := by have := odd_pow_mod_two hp_odd k; omega
  rw [hcast]; refine ((Int.mod_modEq _ _).mul_left 2).trans ?_
  rw [show (2 : ℤ) * (((p : ℤ) * r₀ + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) =
      ((p : ℤ) * r₀ + c) * ((2 * ((p ^ k + 1) / 2) : ℕ) : ℤ) by push_cast; ring, hinv]
  push_cast; exact Int.modEq_iff_dvd.mpr ⟨-((p : ℤ) * r₀ + c), by ring⟩

lemma oddChildModP_mem_coprimeModP {p k r₀ : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 1 ≤ k) :
    oddChildModP p c k r₀ ∈ coprimeModP p k := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (oddChildModP_lt hp), fun hmod => hc ?_⟩
  rcases Int.modEq_iff_dvd.mp ((two_mul_oddChildModP_modEq (p := p) (k := k) (r₀ := r₀) (c := c) hp hp_odd).of_dvd
    (show (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) by exact_mod_cast dvd_pow_self p (by omega))) with ⟨q, hq⟩
  rcases (show (p : ℤ) ∣ (oddChildModP p c k r₀ : ℤ) by exact_mod_cast Nat.dvd_of_mod_eq_zero hmod) with ⟨t, ht⟩
  exact ⟨q + 2 * t - r₀, by rw [ht] at hq; linarith⟩

lemma eq_of_oddChildModP_eq {p k w₁ w₂ : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k)
    (h1l : w₁ < p ^ (k - 1)) (h2l : w₂ < p ^ (k - 1)) (heq : oddChildModP p c k w₁ = oddChildModP p c k w₂) : w₁ = w₂ := by
  have h1 := two_mul_oddChildModP_modEq (p := p) (k := k) (r₀ := w₁) (c := c) hp hp_odd
  have h2 := two_mul_oddChildModP_modEq (p := p) (k := k) (r₀ := w₂) (c := c) hp hp_odd
  rw [heq] at h1; rcases Int.modEq_iff_dvd.mp (h1.symm.trans h2) with ⟨q, hq⟩
  have hpk : ((p ^ k : ℕ) : ℤ) = (p : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ) := by exact_mod_cast pow_split_succ hk
  have hd : ((p ^ (k - 1) : ℕ) : ℤ) ∣ ((w₂ : ℤ) - w₁) :=
    ⟨q, mul_left_cancel₀ (by exact_mod_cast hp.pos.ne' : (p : ℤ) ≠ 0) (by rw [hpk] at hq; linarith)⟩
  have hm : w₁ % p ^ (k - 1) = w₂ % p ^ (k - 1) := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hd)
  rwa [Nat.mod_eq_of_lt h1l, Nat.mod_eq_of_lt h2l] at hm

lemma oddChildModP_injOn {p k : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) :
    Set.InjOn (oddChildModP p c k) (coprimeModP p (k - 1)) := fun _ hw₁ _ hw₂ heq =>
  eq_of_oddChildModP_eq hp hp_odd hk (Finset.mem_range.mp (Finset.mem_filter.mp hw₁).1)
    (Finset.mem_range.mp (Finset.mem_filter.mp hw₂).1) heq

lemma dualCP_apply_oddChildModP {p k w : ℕ} {c : ℤ} {f : ℕ → ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k)
    (hw : w ∈ coprimeModP p (k - 1)) : dualCP p c k f (oddChildModP p c k w) = f w := by
  unfold dualCP; rw [Finset.sum_eq_single w]
  · simp
  · intro u hu hne; exact ite_eq_right fun heq => hne (oddChildModP_injOn hp hp_odd hk hu hw heq)
  · intro hn; exact absurd hw hn

lemma sum_coprimeModP_dualCP_mul {p k : ℕ} {c : ℤ} {f ψ : ℕ → ℝ} {φ : ℝ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 1 ≤ k) (hφ0 : φ 0 = 0) :
    ∑ s ∈ coprimeModP p k, ψ s * φ (dualCP p c k f s) = ∑ w ∈ coprimeModP p (k - 1), ψ (oddChildModP p c k w) * φ (f w) := by
  rw [← Finset.sum_subset (show (coprimeModP p (k - 1)).image (oddChildModP p c k) ⊆ coprimeModP p k from
    fun _ hs => by rcases Finset.mem_image.mp hs with ⟨_, _, rfl⟩; exact oddChildModP_mem_coprimeModP hp hp_odd hc hk)]
  · rw [Finset.sum_image (oddChildModP_injOn hp hp_odd hk)]
    exact Finset.sum_congr rfl fun w hw => by rw [dualCP_apply_oddChildModP hp hp_odd hk hw]
  · intro s _ hs; rw [show dualCP p c k f s = 0 from Finset.sum_eq_zero fun u hu =>
      ite_eq_right fun heq => hs (Finset.mem_image.mpr ⟨u, hu, heq⟩), hφ0, mul_zero]

lemma mul2PowP_mem_coprimeModP {p k j r : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k)
    (hr : r ∈ coprimeModP p k) : mul2PowP p k j r ∈ coprimeModP p k := by
  simp only [coprimeModP, Finset.mem_filter, Finset.mem_range, mul2PowP] at hr ⊢
  refine ⟨Nat.mod_lt _ (pow_pos hp.pos k), fun hmod => hr.2 ?_⟩
  exact Nat.mod_eq_zero_of_dvd (((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left j).symm.dvd_of_dvd_mul_left
    ((Nat.dvd_mod_iff (dvd_pow_self p (by omega))).mp (Nat.dvd_of_mod_eq_zero hmod)))

lemma mul2PowP_injOn {p k j : ℕ} (hp_odd : p % 2 = 1) : Set.InjOn (mul2PowP p k j) (coprimeModP p k) := fun r₁ hr₁ r₂ hr₂ heq => by
  have hc : r₁ % p ^ k = r₂ % p ^ k := Nat.ModEq.cancel_left_of_coprime (coprime_two_pow_p_pow hp_odd j k).symm heq
  rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1),
    Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1)] at hc

lemma sum_coprimeModP_mul2PowP {p k j : ℕ} {g : ℕ → ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) :
    ∑ r ∈ coprimeModP p k, g (mul2PowP p k j r) = ∑ r ∈ coprimeModP p k, g r := by
  have himg : (coprimeModP p k).image (mul2PowP p k j) = coprimeModP p k :=
    Finset.eq_of_subset_of_card_le
      (fun _ hs => by rcases Finset.mem_image.mp hs with ⟨_, hr, rfl⟩; exact mul2PowP_mem_coprimeModP hp hp_odd hk hr)
      (by rw [Finset.card_image_of_injOn (mul2PowP_injOn hp_odd)])
  conv_rhs => rw [← himg]
  rw [Finset.sum_image (mul2PowP_injOn hp_odd)]

lemma mul2PowP_totient_eq {p k r : ℕ} (hp_odd : p % 2 = 1) (hr : r ∈ coprimeModP p k) :
    mul2PowP p k (Nat.totient (p ^ k)) r = r := by
  have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
  have heul : 2 ^ Nat.totient (p ^ k) ≡ 1 [MOD p ^ k] := Nat.ModEq.pow_totient (by simpa only [pow_one] using coprime_two_pow_p_pow hp_odd 1 k)
  calc (2 ^ Nat.totient (p ^ k) * r) % p ^ k = (1 * r) % p ^ k := heul.mul_right r
    _ = r := by rw [one_mul, Nat.mod_eq_of_lt hlt]

lemma mul2PowP_add {p k i j r : ℕ} : mul2PowP p k i (mul2PowP p k j r) = mul2PowP p k (i + j) r := by
  unfold mul2PowP; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, ← pow_add]

lemma klCycleSum_div_lam_eq_periodic_sum {p k r : ℕ} {c : ℤ} {α : ℝ} {f : ℕ → ℝ} (hp : p.Prime) (hα : 0 < α) :
    klCycleSum p c k α f r / kirchhoffLamP p α =
      ∑ j ∈ Finset.range (Nat.totient (p ^ k)), periodicGeomWt (Nat.totient (p ^ k)) j α * ((p : ℝ) * dualCP p c k f (mul2PowP p k j r)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h2a_gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα
  have hcoeff : ((p : ℝ) / 2) ^ α / kirchhoffLamP p α = (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) := by
    unfold kirchhoffLamP
    rw [Real.div_rpow hp_pos.le (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_sub hp_pos, Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) α).ne', (Real.rpow_pos_of_pos hp_pos α).ne', sub_ne_zero.mpr h2a_gt1.ne', hp_pos.ne']
  unfold klCycleSum periodicGeomWt; rw [div_eq_mul_inv, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    calc _ = ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) / (1 - (2 : ℝ) ^ (-((Nat.totient (p ^ k) : ℕ) : ℝ) * α))) *
            (((p : ℝ) / 2) ^ α / kirchhoffLamP p α) * dualCP p c k f (mul2PowP p k j r) := by ring
      _ = _ := by rw [hcoeff]; ring

private lemma klCycleSum_div_const {p k r : ℕ} {c : ℤ} {α d : ℝ} {f : ℕ → ℝ} :
    klCycleSum p c k α (fun u => f u / d) r = klCycleSum p c k α f r / d := by
  have hd : ∀ s, dualCP p c k (fun u => f u / d) s = dualCP p c k f s / d := fun s => by
    unfold dualCP; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  unfold klCycleSum; simp_rw [hd]
  rw [show (∑ j ∈ Finset.range (Nat.totient (p ^ k)), (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α * (dualCP p c k f (mul2PowP p k j r) / d)) =
      (∑ j ∈ Finset.range (Nat.totient (p ^ k)), (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((p : ℝ) / 2) ^ α * dualCP p c k f (mul2PowP p k j r)) / d by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring, mul_div_assoc]

private lemma statSyracuseDensity_succ_eq {p n : ℕ} {c : ℤ} {α : ℝ} :
    statSyracuseDensity p c α (n + 1) = fun r => klCycleSum p c (n + 2) α (statSyracuseDensity p c α n) r / kirchhoffLamP p α := by
  funext r; unfold statSyracuseDensity
  rw [klCycleSum_div_const, pow_succ, div_div, klLiftIter, show 1 + n + 1 = n + 2 by omega]

lemma klCycleSum_two_map_recurrence {p k r : ℕ} {c : ℤ} {α : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) (hr : r ∈ coprimeModP p k) :
    let g := fun s => klCycleSum p c k α f s / kirchhoffLamP p α
    g r = (2 : ℝ) ^ (-α) * g (mul2ModP p k r) + (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) * dualCP p c k f r := by
  intro g; set D := Nat.totient (p ^ k); set a := (2 : ℝ) ^ (-α); set b := fun s => (p : ℝ) * (1 - a) * dualCP p c k f s
  have hD_pos : 1 ≤ D := Nat.totient_pos.mpr (pow_pos hp.pos k)
  have h1aD_ne : 1 - a ^ D ≠ 0 := by linarith [pow_lt_one₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-α)).le (two_rpow_neg_lt_one hα) (by omega : D ≠ 0)]
  have hg_eq : ∀ s, g s = (1 - a ^ D)⁻¹ * ∑ j ∈ Finset.range D, a ^ j * b (mul2PowP p k j s) := fun s => by
    dsimp [g]; rw [klCycleSum_div_lam_eq_periodic_sum hp hα, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold periodicGeomWt; rw [two_rpow_neg_nat_mul, two_rpow_neg_nat_mul]; dsimp [b, a, D]; ring
  have h2 : a * ∑ j ∈ Finset.range D, a ^ j * b (mul2PowP p k j (mul2ModP p k r)) =
      ∑ j ∈ Finset.range D, a ^ (j + 1) * b (mul2PowP p k (j + 1) r) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by
      rw [show mul2ModP p k r = mul2PowP p k 1 r by simp [mul2ModP, mul2PowP], mul2PowP_add, pow_succ']; ring
  have htele : (∑ j ∈ Finset.range D, a ^ j * b (mul2PowP p k j r)) -
      a * ∑ j ∈ Finset.range D, a ^ j * b (mul2PowP p k j (mul2ModP p k r)) = (1 - a ^ D) * b r := by
    have hs1 := Finset.sum_range_succ' (fun j => a ^ j * b (mul2PowP p k j r)) D
    have hs2 := Finset.sum_range_succ (fun j => a ^ j * b (mul2PowP p k j r)) D
    rw [pow_zero, one_mul, show mul2PowP p k 0 r = r by simp [mul2PowP, Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)]] at hs1
    rw [mul2PowP_totient_eq hp_odd hr] at hs2; linarith
  rw [hg_eq r, hg_eq (mul2ModP p k r)]
  calc _ = a * ((1 - a ^ D)⁻¹ * ∑ j ∈ Finset.range D, a ^ j * b (mul2PowP p k j (mul2ModP p k r))) +
          (1 - a ^ D)⁻¹ * ((∑ j ∈ Finset.range D, a ^ j * b (mul2PowP p k j r)) -
            a * ∑ j ∈ Finset.range D, a ^ j * b (mul2PowP p k j (mul2ModP p k r))) := by ring
    _ = _ := by rw [htele, inv_mul_cancel_left₀ h1aD_ne]

lemma periodicGeomWt_nonneg {D j : ℕ} {α : ℝ} (hD : 1 ≤ D) (hα : 0 < α) : 0 ≤ periodicGeomWt D j α := by
  unfold periodicGeomWt
  have h1 : 0 < 1 - (2 : ℝ) ^ (-α) := by linarith [two_rpow_neg_lt_one hα]
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2 : 0 < 1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) := by
    rw [show -((D : ℕ) : ℝ) * α = -((D : ℝ) * α) by ring]; linarith [two_rpow_neg_lt_one (mul_pos hDpos hα)]
  exact div_nonneg (mul_nonneg h1.le (Real.rpow_pos_of_pos (by norm_num) _).le) h2.le

lemma sum_periodicGeomWt_eq_one {D : ℕ} {α : ℝ} (hD : 1 ≤ D) (hα : 0 < α) : ∑ j ∈ Finset.range D, periodicGeomWt D j α = 1 := by
  have ha_lt1 : (2 : ℝ) ^ (-α) < 1 := two_rpow_neg_lt_one hα
  have h1a : 1 - (2 : ℝ) ^ (-α) ≠ 0 := by linarith
  have h1aD : 1 - ((2 : ℝ) ^ (-α)) ^ D ≠ 0 := by
    linarith [pow_lt_one₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-α)).le ha_lt1 (by omega : D ≠ 0)]
  unfold periodicGeomWt; simp_rw [two_rpow_neg_nat_mul]
  rw [← Finset.sum_div, ← Finset.mul_sum, geom_sum_eq ha_lt1.ne,
    show (((2 : ℝ) ^ (-α)) ^ D - 1) / ((2 : ℝ) ^ (-α) - 1) = (1 - ((2 : ℝ) ^ (-α)) ^ D) / (1 - (2 : ℝ) ^ (-α)) by
      rw [div_eq_div_iff (by linarith) h1a]; ring]
  field_simp [h1a, h1aD]

lemma primeHaarMean_klCycleSum_div_lam {p k : ℕ} {c : ℤ} {α : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 2 ≤ k) (hα : 0 < α) :
    primeHaarMean p k (fun r => klCycleSum p c k α f r / kirchhoffLamP p α) = primeHaarMean p (k - 1) f := by
  have hsum : ∑ r ∈ coprimeModP p k, klCycleSum p c k α f r / kirchhoffLamP p α = (p : ℝ) * ∑ w ∈ coprimeModP p (k - 1), f w := by
    simp_rw [klCycleSum_div_lam_eq_periodic_sum hp hα]; rw [Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.range (Nat.totient (p ^ k)),
        ∑ r ∈ coprimeModP p k, periodicGeomWt (Nat.totient (p ^ k)) j α * ((p : ℝ) * dualCP p c k f (mul2PowP p k j r)) =
        periodicGeomWt (Nat.totient (p ^ k)) j α * ((p : ℝ) * ∑ w ∈ coprimeModP p (k - 1), f w) := fun j _ => by
      simp_rw [← Finset.mul_sum]; rw [sum_coprimeModP_mul2PowP (g := fun s => dualCP p c k f s) hp hp_odd (by omega)]
      have hd := sum_coprimeModP_dualCP_mul (p := p) (k := k) (c := c) (f := f) (ψ := fun _ => 1) (φ := id) hp hp_odd hc (by omega) rfl
      simp only [one_mul, id] at hd; rw [hd]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, sum_periodicGeomWt_eq_one (Nat.totient_pos.mpr (pow_pos hp.pos k)) hα, one_mul]
  unfold primeHaarMean; rw [hsum, card_coprimeModP_succ hp hk]; field_simp [(by exact_mod_cast hp.pos.ne' : (p : ℝ) ≠ 0)]

lemma klCycleSum_div_lam_nonneg {p k r : ℕ} {c : ℤ} {α : ℝ} {f : ℕ → ℝ} (hp : p.Prime) (hα : 0 < α)
    (hf : ∀ w ∈ coprimeModP p (k - 1), 0 ≤ f w) : 0 ≤ klCycleSum p c k α f r / kirchhoffLamP p α := by
  rw [klCycleSum_div_lam_eq_periodic_sum hp hα]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (periodicGeomWt_nonneg (Nat.totient_pos.mpr (pow_pos hp.pos k)) hα)
    (mul_nonneg (by exact_mod_cast hp.pos.le) (Finset.sum_nonneg fun w hw => by split_ifs <;> [exact hf w hw; exact le_rfl]))

lemma statSyracuseDensity_nonneg_and_mean_one {p : ℕ} {c : ℤ} {α : ℝ} {M : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) (hM : 1 ≤ M) :
    (∀ r ∈ coprimeModP p M, 0 ≤ statSyracuseDensity p c α (M - 1) r) ∧ primeHaarMean p M (statSyracuseDensity p c α (M - 1)) = 1 := by
  have hnorm1_mean : primeHaarMean p 2 (normalizedSyracuseDensity p c α 1) = 1 := by
    rw [show normalizedSyracuseDensity p c α 1 = fun r => klCycleSum p c 2 α (fun _ => 1) r / kirchhoffLamP p α by
      funext r; simp [normalizedSyracuseDensity, klLiftIter, pow_one], primeHaarMean_klCycleSum_div_lam hp hp_odd hc (by decide) hα]
    unfold primeHaarMean; simp [Finset.sum_const, nsmul_eq_mul, (by exact_mod_cast card_coprimeModP_pos hp le_rfl : (0 : ℝ) < (coprimeModP p 1).card).ne']
  have hseed : (∀ u ∈ coprimeModP p 1, 0 ≤ statSyracuseDensity p c α 0 u) ∧ primeHaarMean p 1 (statSyracuseDensity p c α 0) = 1 := by
    rw [show statSyracuseDensity p c α 0 = statSeedModP p c α by funext r; simp [statSyracuseDensity, klLiftIter]]
    refine ⟨fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by
      simpa [normalizedSyracuseDensity, klLiftIter, pow_one] using
        klCycleSum_div_lam_nonneg (p := p) (k := 2) (c := c) (α := α) (f := fun _ => 1) hp hα (fun _ _ => zero_le_one)), ?_⟩
    have hbij : ∑ u ∈ coprimeModP p 1, ∑ j ∈ Finset.range p, normalizedSyracuseDensity p c α 1 (u + j * p) =
        ∑ r ∈ coprimeModP p 2, normalizedSyracuseDensity p c α 1 r := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun x _ => x.1 + x.2 * p)
        (fun ⟨u, j⟩ h => by rcases Finset.mem_product.mp h with ⟨hu, hj⟩; simp only [coprimeModP, Finset.mem_filter, Finset.mem_range, pow_one] at hu ⊢
                            exact ⟨by rw [pow_two]; nlinarith [Finset.mem_range.mp hj], by rw [Nat.add_mul_mod_self_right]; exact hu.2⟩)
        (fun ⟨u₁, _⟩ h₁ ⟨u₂, _⟩ h₂ heq => by
          have hu₁ : u₁ < p := by simpa [pow_one] using Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp h₁).1).1
          have hu₂ : u₂ < p := by simpa [pow_one] using Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp h₂).1).1
          dsimp at heq; ext
          · simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu₁, Nat.mod_eq_of_lt hu₂] using congrArg (· % p) heq
          · have := congrArg (· / p) heq; simp only [Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt hu₁, Nat.div_eq_of_lt hu₂, zero_add] at this; exact this)
        (fun r hr => by simp only [coprimeModP, Finset.mem_filter, Finset.mem_range] at hr
                        exact ⟨(r % p, r / p), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
                          ⟨Finset.mem_range.mpr (by rw [pow_one]; exact Nat.mod_lt r hp.pos), by rw [Nat.mod_mod]; exact hr.2⟩,
                          Finset.mem_range.mpr (by rw [pow_two] at hr; exact Nat.div_lt_of_lt_mul hr.1)⟩, by dsimp; rw [mul_comm, Nat.mod_add_div]⟩)
        (fun _ _ => rfl)
    unfold primeHaarMean statSeedModP; rw [← Finset.mul_sum, hbij]
    unfold primeHaarMean at hnorm1_mean; rw [card_coprimeModP_succ hp (by decide : 2 ≤ 2), show (2 : ℕ) - 1 = 1 by rfl] at hnorm1_mean
    rw [← mul_assoc, show (1 / ((coprimeModP p 1).card : ℝ)) * (1 / (p : ℝ)) = 1 / ((p : ℝ) * ((coprimeModP p 1).card : ℝ)) by
      field_simp [(by exact_mod_cast hp.pos.ne' : (p : ℝ) ≠ 0), (by exact_mod_cast (card_coprimeModP_pos hp le_rfl).ne' : ((coprimeModP p 1).card : ℝ) ≠ 0)]]
    exact hnorm1_mean
  have hstep : ∀ n : ℕ, (∀ r ∈ coprimeModP p (n + 1), 0 ≤ statSyracuseDensity p c α n r) ∧
      primeHaarMean p (n + 1) (statSyracuseDensity p c α n) = 1 := fun n => by
    induction n with
    | zero => exact hseed
    | succ n ih => exact ⟨fun _ _ => by rw [statSyracuseDensity_succ_eq]; exact klCycleSum_div_lam_nonneg hp hα ih.1,
        by rw [statSyracuseDensity_succ_eq, primeHaarMean_klCycleSum_div_lam hp hp_odd hc (by omega) hα]; exact ih.2⟩
  have := hstep (M - 1); rwa [show M - 1 + 1 = M by omega] at this

/-! ## 2. Theorem 1: Exact Unconditional Diagonal `L^q` Superadditivity -/

theorem sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ) (q : ℝ) (hq : 1 ≤ q) (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, (x i) ^ q ≤ (∑ i ∈ s, x i) ^ q := by
  have hq_pos : 0 < q := by linarith
  rcases (Finset.sum_nonneg hx).eq_or_lt with hS0 | hS_pos
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg hx).mp hS0.symm
    rw [← hS0, Real.zero_rpow hq_pos.ne']
    exact (Finset.sum_eq_zero fun i hi => by rw [hz i hi, Real.zero_rpow hq_pos.ne']).le
  · set S := ∑ i ∈ s, x i
    have hsum : ∑ i ∈ s, (x i / S) ^ q ≤ ∑ i ∈ s, x i / S := Finset.sum_le_sum fun i hi => by
      rcases (div_nonneg (hx i hi) hS_pos.le).eq_or_lt with ht0 | ht_pos
      · rw [← ht0, Real.zero_rpow hq_pos.ne']
      · calc (x i / S) ^ q = (x i / S) * (x i / S) ^ (q - 1) := by conv_lhs => rw [show q = 1 + (q - 1) by ring]; rw [Real.rpow_add ht_pos, Real.rpow_one]
          _ ≤ (x i / S) * 1 := mul_le_mul_of_nonneg_left (Real.rpow_le_one ht_pos.le ((div_le_one hS_pos).mpr (Finset.single_le_sum hx hi)) (by linarith)) ht_pos.le
          _ = x i / S := mul_one _
    rw [show ∑ i ∈ s, (x i / S) ^ q = (∑ i ∈ s, (x i) ^ q) / S ^ q by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i hi => Real.div_rpow (hx i hi) hS_pos.le q,
      show ∑ i ∈ s, x i / S = 1 by rw [← Finset.sum_div, div_self hS_pos.ne']] at hsum
    exact (div_le_one (Real.rpow_pos_of_pos hS_pos q)).mp hsum

lemma jensen_rpow_mean_ge {p k : ℕ} {f : ℕ → ℝ} {q : ℝ} (hp : p.Prime) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hf : ∀ r ∈ coprimeModP p k, 0 ≤ f r) : (primeHaarMean p k f) ^ q ≤ primeHaarMean p k (fun r => (f r) ^ q) := by
  have hc_pos : (0 : ℝ) < ((coprimeModP p k).card : ℝ) := by exact_mod_cast card_coprimeModP_pos hp hk
  unfold primeHaarMean
  simpa only [smul_eq_mul, ← Finset.mul_sum] using (convexOn_rpow hq).map_sum_le (fun _ _ => by positivity)
    (show ∑ _ ∈ coprimeModP p k, (1 / ((coprimeModP p k).card : ℝ)) = 1 by simp [Finset.sum_const, nsmul_eq_mul, hc_pos.ne']) hf

theorem periodic_geom_rpow_sum_ge {D : ℕ} {α q : ℝ} (hD : 1 ≤ D) (hα : 0 < α) (hq : 1 ≤ q) :
    ((2 : ℝ) ^ α - 1) ^ q / ((2 : ℝ) ^ (q * α) - 1) ≤ ∑ j ∈ Finset.range D, (periodicGeomWt D j α) ^ q := by
  have hq_pos : 0 < q := by linarith
  have h2a_gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα
  have h2qa_gt1 : (1 : ℝ) < (2 : ℝ) ^ (q * α) := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (mul_pos hq_pos hα)
  set r := (2 : ℝ) ^ (-(q * α)); set u := (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α)
  have hr_lt1 : r < 1 := two_rpow_neg_lt_one (mul_pos hq_pos hα)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by norm_num) _
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu_lt1 : u < 1 := by change (2 : ℝ) ^ (-((D : ℕ) : ℝ) * α) < 1; rw [show -((D : ℕ) : ℝ) * α = -((D : ℝ) * α) by ring]; exact two_rpow_neg_lt_one (mul_pos hDpos hα)
  have h1m2a_pos : 0 < 1 - (2 : ℝ) ^ (-α) := by linarith [two_rpow_neg_lt_one hα]
  have hsum_eq : ∑ j ∈ Finset.range D, (periodicGeomWt D j α) ^ q = ((1 - (2 : ℝ) ^ (-α)) ^ q / (1 - r)) * ((1 - u ^ q) / (1 - u) ^ q) := by
    have ht : ∀ j ∈ Finset.range D, (periodicGeomWt D j α) ^ q = ((1 - (2 : ℝ) ^ (-α)) ^ q / (1 - u) ^ q) * r ^ j := fun j _ => by
      unfold periodicGeomWt
      rw [Real.div_rpow (mul_nonneg h1m2a_pos.le (Real.rpow_pos_of_pos (by norm_num) _).le) (by linarith),
        Real.mul_rpow h1m2a_pos.le (Real.rpow_pos_of_pos (by norm_num) _).le,
        show ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * α)) ^ q = r ^ j by rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf]; ring
    rw [Finset.sum_congr rfl ht, ← Finset.mul_sum, geom_sum_eq hr_lt1.ne,
      show r ^ D = u ^ q by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf,
      show (u ^ q - 1) / (r - 1) = (1 - u ^ q) / (1 - r) by rw [div_eq_div_iff (by linarith) (by linarith)]; ring]
    field_simp [(by linarith : 1 - r ≠ 0), (Real.rpow_pos_of_pos (by linarith : 0 < 1 - u) q).ne']
  have hratio_eq : (1 - (2 : ℝ) ^ (-α)) ^ q / (1 - r) = ((2 : ℝ) ^ α - 1) ^ q / ((2 : ℝ) ^ (q * α) - 1) := by
    have h1 : (1 - (2 : ℝ) ^ (-α)) ^ q * (2 : ℝ) ^ (q * α) = ((2 : ℝ) ^ α - 1) ^ q := by
      rw [mul_comm q α, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.mul_rpow h1m2a_pos.le (Real.rpow_pos_of_pos (by norm_num) α).le,
        sub_mul, one_mul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
    have h2 : (1 - r) * (2 : ℝ) ^ (q * α) = (2 : ℝ) ^ (q * α) - 1 := by
      rw [sub_mul, one_mul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
    rw [← h1, ← h2, mul_div_mul_right _ _ (Real.rpow_pos_of_pos (by norm_num) _).ne']
  have hfac_ge1 : (1 : ℝ) ≤ (1 - u ^ q) / (1 - u) ^ q := by
    rw [one_le_div (Real.rpow_pos_of_pos (by linarith) q)]
    have h2 := sum_rpow_le_rpow_sum ({false, true} : Finset Bool) (fun b => if b then u else 1 - u) q hq (fun b _ => by cases b <;> simp <;> linarith)
    simp only [Finset.sum_pair Bool.false_ne_true, Bool.false_eq_true, ↓reduceIte, show 1 - u + u = 1 by ring, Real.one_rpow] at h2; linarith
  rw [hsum_eq, hratio_eq]; exact le_mul_of_one_le_right (div_nonneg (Real.rpow_pos_of_pos (by linarith) q).le (by linarith)) hfac_ge1

lemma cQDiag_eq_lam_ratio {p : ℕ} {α q : ℝ} (hp : p.Prime) (hα : 0 < α) (hq : 1 ≤ q) :
    cQDiag (p : ℝ) α q = kirchhoffLamP p (q * α) / (kirchhoffLamP p α) ^ q := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h2a_pos : 0 < (2 : ℝ) ^ α - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα)
  have h2qa_pos : 0 < (2 : ℝ) ^ (q * α) - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (mul_pos (by linarith) hα))
  unfold cQDiag kirchhoffLamP
  rw [Real.div_rpow (Real.rpow_pos_of_pos hp_pos _).le h2a_pos.le q, ← Real.rpow_mul hp_pos.le,
    show (p : ℝ) ^ (q * α - 1) = (p : ℝ) ^ (q - 1) * (p : ℝ) ^ ((α - 1) * q) by rw [← Real.rpow_add hp_pos]; congr 1; ring]
  field_simp [(Real.rpow_pos_of_pos hp_pos ((α - 1) * q)).ne', h2qa_pos.ne', (Real.rpow_pos_of_pos h2a_pos q).ne']

theorem klCycleSum_lq_superadditive {p k : ℕ} {c : ℤ} {α q : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hk : 2 ≤ k) (hα : 0 < α) (hq : 1 ≤ q)
    (hf : ∀ w ∈ coprimeModP p (k - 1), 0 ≤ f w) :
    cQDiag (p : ℝ) α q * primeHaarMean p (k - 1) (fun w => (f w) ^ q) ≤
      primeHaarMean p k (fun r => (klCycleSum p c k α f r / kirchhoffLamP p α) ^ q) := by
  have hD_pos : 1 ≤ Nat.totient (p ^ k) := Nat.totient_pos.mpr (pow_pos hp.pos k)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hsum_lb : (∑ j ∈ Finset.range (Nat.totient (p ^ k)), (periodicGeomWt (Nat.totient (p ^ k)) j α) ^ q) *
      ((p : ℝ) ^ q * ∑ w ∈ coprimeModP p (k - 1), (f w) ^ q) ≤ ∑ r ∈ coprimeModP p k, (klCycleSum p c k α f r / kirchhoffLamP p α) ^ q := by
    have hpt : ∀ r ∈ coprimeModP p k, ∑ j ∈ Finset.range (Nat.totient (p ^ k)), (periodicGeomWt (Nat.totient (p ^ k)) j α) ^ q *
        ((p : ℝ) ^ q * (dualCP p c k f (mul2PowP p k j r)) ^ q) ≤ (klCycleSum p c k α f r / kirchhoffLamP p α) ^ q := fun r _ => by
      rw [klCycleSum_div_lam_eq_periodic_sum hp hα]
      refine (Finset.sum_le_sum fun j _ => le_of_eq ?_).trans
        (sum_rpow_le_rpow_sum _ _ q hq fun j _ => mul_nonneg (periodicGeomWt_nonneg hD_pos hα)
          (mul_nonneg hp_pos.le (Finset.sum_nonneg fun w hw => by split_ifs <;> [exact hf w hw; exact le_rfl])))
      have hd_nn : 0 ≤ dualCP p c k f (mul2PowP p k j r) := Finset.sum_nonneg fun w hw => by split_ifs <;> [exact hf w hw; exact le_rfl]
      rw [Real.mul_rpow (periodicGeomWt_nonneg hD_pos hα) (mul_nonneg hp_pos.le hd_nn), Real.mul_rpow hp_pos.le hd_nn]
    have h1 := Finset.sum_le_sum hpt; rw [Finset.sum_comm] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [← Finset.mul_sum]; rw [sum_coprimeModP_mul2PowP (g := fun s => (dualCP p c k f s) ^ q) hp hp_odd (by omega)]
    have hd := sum_coprimeModP_dualCP_mul (p := p) (k := k) (c := c) (f := f) (ψ := fun _ => 1) (φ := fun x => x ^ q) hp hp_odd hc (by omega) (Real.zero_rpow (by linarith))
    simp only [one_mul] at hd; rw [hd]
  unfold primeHaarMean
  calc _ = (1 / ((coprimeModP p k).card : ℝ)) * ((((2 : ℝ) ^ α - 1) ^ q / ((2 : ℝ) ^ (q * α) - 1)) * ((p : ℝ) ^ q * ∑ w ∈ coprimeModP p (k - 1), (f w) ^ q)) := by
          unfold cQDiag; rw [card_coprimeModP_succ hp hk, show (p : ℝ) ^ (q - 1) = (p : ℝ) ^ q / (p : ℝ) by rw [Real.rpow_sub hp_pos, Real.rpow_one]]; field_simp [hp_pos.ne']
    _ ≤ (1 / ((coprimeModP p k).card : ℝ)) * ((∑ j ∈ Finset.range (Nat.totient (p ^ k)), (periodicGeomWt (Nat.totient (p ^ k)) j α) ^ q) * ((p : ℝ) ^ q * ∑ w ∈ coprimeModP p (k - 1), (f w) ^ q)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (periodic_geom_rpow_sum_ge hD_pos hα hq) (mul_nonneg (Real.rpow_pos_of_pos hp_pos q).le (Finset.sum_nonneg fun w hw => Real.rpow_nonneg (hf w hw) q))) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum_lb (by positivity)

theorem statSyracuseDensity_lq_exp_lower_bound {p : ℕ} {c : ℤ} {α q : ℝ} {M : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) (hq : 1 ≤ q) (hM : 1 ≤ M) :
    (cQDiag (p : ℝ) α q) ^ (M - 1) ≤ primeHaarMean p M (fun r => (statSyracuseDensity p c α (M - 1) r) ^ q) := by
  have hcQ_nn : 0 ≤ cQDiag (p : ℝ) α q := by
    rw [cQDiag_eq_lam_ratio hp hα hq]; exact div_nonneg (kirchhoffLamP_pos hp (mul_pos (by linarith) hα)).le (Real.rpow_pos_of_pos (kirchhoffLamP_pos hp hα) q).le
  have hind : ∀ n : ℕ, (cQDiag (p : ℝ) α q) ^ n ≤ primeHaarMean p (n + 1) (fun r => (statSyracuseDensity p c α n r) ^ q) := fun n => by
    induction n with
    | zero =>
      have ⟨hnn, hmean⟩ := statSyracuseDensity_nonneg_and_mean_one (p := p) (c := c) (α := α) (M := 1) hp hp_odd hc hα le_rfl
      have hj := jensen_rpow_mean_ge hp le_rfl hq hnn; rw [hmean, Real.one_rpow] at hj; exact hj
    | succ n ih =>
      have ⟨hnn, _⟩ := statSyracuseDensity_nonneg_and_mean_one (p := p) (c := c) (α := α) (M := n + 1) hp hp_odd hc hα (by omega)
      have hsup := klCycleSum_lq_superadditive (p := p) (k := n + 2) (c := c) (α := α) (q := q)
        (f := statSyracuseDensity p c α n) hp hp_odd hc (by omega) hα hq hnn
      have hfn : (fun r => klCycleSum p c (n + 2) α (statSyracuseDensity p c α n) r / kirchhoffLamP p α) = statSyracuseDensity p c α (n + 1) := statSyracuseDensity_succ_eq.symm
      rw [show n + 2 - 1 = n + 1 by omega] at hsup
      have hstep : cQDiag (p : ℝ) α q * primeHaarMean p (n + 1) (fun w => (statSyracuseDensity p c α n w) ^ q) ≤
          primeHaarMean p (n + 2) (fun r => (statSyracuseDensity p c α (n + 1) r) ^ q) := by simpa only [congrFun hfn] using hsup
      rw [pow_succ']; exact (mul_le_mul_of_nonneg_left ih hcQ_nn).trans hstep
  have h := hind (M - 1); rwa [show M - 1 + 1 = M by omega] at h

end

end CollatzAnalytic.OddPrimeLqCollisionTrichotomyBase
