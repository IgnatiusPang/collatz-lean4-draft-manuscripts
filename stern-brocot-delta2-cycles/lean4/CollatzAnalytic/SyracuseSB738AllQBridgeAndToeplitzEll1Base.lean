/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseP3AllQBernsteinCertBase
import CollatzAnalytic.SyracuseEllSufClosedFormAndR2TelescopingBase

/-!
# Exact All-`q` `SB-738` Rational Linkage and Universal Toeplitz `ℓ_suf ≥ 1` Reduction (`SB-740` Module 1 of 4)

Standalone finite-algebra and discrete-series module (`collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`; zero `MeasureTheory`, zero `Padic`, zero `ChernoffExpTail`,
zero legacy hub imports, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`).

1. Public `List ℤ` discrete-log convolution polynomial builder `dlogConvSqPolyQ`, checker
   `checkDlogTable`, and exact rational linkage `gSum_sq_eq_eval_dlogConvSqPolyQ`.
2. Exact all-`q ∈ (0, 1)` rational identities and strict negativity for `k2ModMFoldedO 3 1 q` and
   `k2ModMFoldedO 3 2 q` (the `(3, 3, 1)` linkage is factored into the companion module
   `CollatzAnalytic.SyracuseSB738K3AllQLinkageBase`).
3. Universal negative-binomial Toeplitz positive-convolution reduction (`DE-0646(a)`-scoped: reduces
   `O_avg(ℓ_suf; s_lo) ≤ 0` unconditionally to `∀ j, O_avg(1; s_lo + j) ≤ 0` without claiming
   universal negativity of `O_avg(1)`).
4. Exact witnesses `spike_s9_k3_d2_q23_cancellation_witness` and
   `cert_213_unreduced_core39_all_q_neg`.
-/

namespace CollatzAnalytic.SyracuseSB738AllQBridgeAndToeplitzEll1Base

noncomputable section

open scoped BigOperators
open CollatzAnalytic.SyracuseX0CInvarianceAndP3P5K2SeparationBase
open CollatzAnalytic.SyracuseEllSufClosedFormAndR2TelescopingBase
open CollatzAnalytic.SyracuseP3AllQBernsteinCertBase

/-! ## 1. Public `List ℤ` Discrete-Log and Geometric Polynomial Helpers -/

/-- Ascending-coefficient polynomial `∑_{j} q^{d1 * ((r + L - c_j) % L) + offset + j}` for one coset row. -/
def dlogRowPolyQ (d1 L r offset : ℕ) : List ℕ → List ℤ
  | [] => [] | c :: cs => polyAddZ (polyShiftZ (d1 * ((r + L - c) % L) + offset) [1]) (dlogRowPolyQ d1 L r (offset + 1) cs)
/-- Sum of squared row polynomials over a list of coset rows `rs`. -/
def dlogConvSqSumList (d1 L : ℕ) (cs rs : List ℕ) : List ℤ :=
  match rs with | [] => [] | r :: rest => let p := dlogRowPolyQ d1 L r 0 cs; polyAddZ (polyMulZ p p) (dlogConvSqSumList d1 L cs rest)
/-- Full discrete-log convolution squared polynomial over `r ∈ {0, ..., L - 1}`. -/
def dlogConvSqPolyQ (d1 L : ℕ) (cs : List ℕ) : List ℤ := dlogConvSqSumList d1 L cs (List.range L)
/-- Boolean checker verifying that `cs` encodes base-`invN^{d1}` discrete logs of `1 + p * invN^{off + j + 1}`. -/
def checkDlogTable (p M invN d1 L : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true | off, c :: cs => decide (c < L ∧ (invN ^ (c * d1)) % M = (1 + p * invN ^ (off + 1)) % M) && checkDlogTable p M invN d1 L (off + 1) cs

/-- Binomial polynomial `1 + q^m` and cyclotomic factors `1 + q^2 + q^4`, `1 + q^6 + q^{12}`, `1 + q^{18} + q^{36}`. -/
def onePlusPowPolyZ (m : ℕ) : List ℤ := polyAddZ [1] (polyShiftZ m [1])
def cyc3Q2PolyZ : List ℤ := [1, 0, 1, 0, 1]
def cyc3Q6PolyZ : List ℤ := polyAddZ [1] (polyAddZ (polyShiftZ 6 [1]) (polyShiftZ 12 [1]))
def cyc3Q18PolyZ : List ℤ := polyAddZ [1] (polyAddZ (polyShiftZ 18 [1]) (polyShiftZ 36 [1]))

lemma eval_onePlusPowPolyZ {R : Type*} [CommRing R] (m : ℕ) (x : R) : evalPolyList (onePlusPowPolyZ m) x = 1 + x ^ m := by
  simp [onePlusPowPolyZ, evalPolyList_polyAddZ, evalPolyList_polyShiftZ]
lemma eval_cyc3Q2PolyZ {R : Type*} [CommRing R] (x : R) : evalPolyList cyc3Q2PolyZ x = 1 + x ^ 2 + x ^ 4 := by
  simp [cyc3Q2PolyZ, evalPolyList_cons]; ring
lemma eval_cyc3Q6PolyZ {R : Type*} [CommRing R] (x : R) : evalPolyList cyc3Q6PolyZ x = 1 + x ^ 6 + x ^ 12 := by
  simp [cyc3Q6PolyZ, evalPolyList_polyAddZ, evalPolyList_polyShiftZ]; ring
lemma eval_cyc3Q18PolyZ {R : Type*} [CommRing R] (x : R) : evalPolyList cyc3Q18PolyZ x = 1 + x ^ 18 + x ^ 36 := by
  simp [cyc3Q18PolyZ, evalPolyList_polyAddZ, evalPolyList_polyShiftZ]; ring

lemma eval_dlogRowPolyQ {R : Type*} [CommRing R] (d1 L r offset : ℕ) (cs : List ℕ) (x : R) :
    evalPolyList (dlogRowPolyQ d1 L r offset cs) x =
      ∑ j ∈ Finset.range cs.length, x ^ (d1 * ((r + L - cs.getD j 0) % L) + (offset + j)) := by
  induction cs generalizing offset with
  | nil => simp [dlogRowPolyQ]
  | cons c cs ih =>
      simp only [dlogRowPolyQ, evalPolyList_polyAddZ, evalPolyList_polyShiftZ, evalPolyList_cons,
        evalPolyList_nil, mul_zero, add_zero, Int.cast_one, mul_one, ih, List.length_cons,
        Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ, add_comm (x ^ _)]
      congr 1; exact Finset.sum_congr rfl fun j _ => by rw [show offset + 1 + j = offset + (j + 1) by omega]

lemma eval_dlogConvSqSumList {R : Type*} [CommRing R] (d1 L : ℕ) (cs rs : List ℕ) (x : R) :
    evalPolyList (dlogConvSqSumList d1 L cs rs) x = (rs.map fun r => (evalPolyList (dlogRowPolyQ d1 L r 0 cs) x) ^ 2).sum := by
  induction rs with
  | nil => simp [dlogConvSqSumList]
  | cons r rest ih => simp [dlogConvSqSumList, evalPolyList_polyAddZ, evalPolyList_polyMulZ, ih, sq]

private lemma checkDlogTable_lookup (p M invN d1 L off : ℕ) (cs : List ℕ)
    (h : checkDlogTable p M invN d1 L off cs = true) (j : ℕ) (hj : j < cs.length) :
    cs.getD j 0 < L ∧ (invN ^ (cs.getD j 0 * d1)) % M = (1 + p * invN ^ (off + j + 1)) % M := by
  induction cs generalizing off j with
  | nil => simp at hj
  | cons c cs ih =>
      simp only [checkDlogTable, Bool.and_eq_true, decide_eq_true_eq] at h
      cases j with
      | zero => simpa using h.1
      | succ j => simpa [show off + 1 + j + 1 = off + (j + 1) + 1 by omega] using ih (off + 1) h.2 j (by simpa using hj)

private lemma two_inv_nat_eq {M invN : ℕ} [NeZero M] (hodd : Nat.Coprime 2 M) (h : (2 * invN) % M = 1 % M) :
    (invN : ZMod M) = (2 : ZMod M)⁻¹ := by
  rcases (ZMod.isUnit_iff_coprime 2 M).2 hodd with ⟨u, hu⟩
  have h2i : (2 : ZMod M) * (2 : ZMod M)⁻¹ = 1 := by
    rw [show (2 : ZMod M) = (u : ZMod M) from hu.symm, ZMod.inv_coe_unit u, Units.mul_inv]
  have h1 : (2 : ZMod M) * (invN : ZMod M) = 1 := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using (ZMod.natCast_eq_natCast_iff (2 * invN) 1 M).2 h
  calc (invN : ZMod M) = (2 : ZMod M)⁻¹ * ((2 : ZMod M) * (invN : ZMod M)) := by rw [← mul_assoc, mul_comm (2 : ZMod M)⁻¹, h2i, one_mul]
    _ = (2 : ZMod M)⁻¹ := by rw [h1, mul_one]

private lemma inv2_pow_step_inj {M d L : ℕ} [NeZero M] (hodd : Nat.Coprime 2 M) (hd : 0 < d)
    (ho : orderOf (2 : ZMod M) = L * d) (k1 k2 : ℕ) (h1 : k1 < L) (h2 : k2 < L)
    (he : ((2 : ZMod M)⁻¹) ^ (k1 * d) = ((2 : ZMod M)⁻¹) ^ (k2 * d)) : k1 = k2 := by
  rcases (ZMod.isUnit_iff_coprime 2 M).2 hodd with ⟨u, hu⟩
  have h2i : (2 : ZMod M) * (2 : ZMod M)⁻¹ = 1 := by
    rw [show (2 : ZMod M) = (u : ZMod M) from hu.symm, ZMod.inv_coe_unit u, Units.mul_inv]
  have aux : ∀ a b, a ≤ b → b < L → ((2 : ZMod M)⁻¹) ^ (a * d) = ((2 : ZMod M)⁻¹) ^ (b * d) → a = b := fun a b hab hb heq => by
    have hm : (2 : ZMod M) ^ (b * d) * ((2 : ZMod M)⁻¹) ^ (a * d) = 1 := by rw [heq, ← mul_pow, h2i, one_pow]
    rw [show b * d = (b - a) * d + a * d by rw [← add_mul, Nat.sub_add_cancel hab],
        pow_add, mul_assoc, ← mul_pow, h2i, one_pow, mul_one] at hm
    rcases (ho ▸ orderOf_dvd_of_pow_eq_one hm) with ⟨c, hc⟩
    have hz := Nat.eq_zero_of_dvd_of_lt (⟨c, Nat.eq_of_mul_eq_mul_right hd (by linarith)⟩ : L ∣ b - a) (by omega)
    omega
  exact (le_total k1 k2).elim (fun h => aux k1 k2 h h2 he) (fun h => (aux k2 k1 h h1 he.symm).symm)

private lemma zmod_indicator_sum_val (M : ℕ) [NeZero M] (a : ZMod M) (val : ℚ) :
    (∑ z ∈ Finset.range M, if a = (z : ZMod M) then val else 0) = val := by
  have hs : (∑ z ∈ Finset.range M, if a = (z : ZMod M) then val else 0) =
      ∑ z ∈ Finset.range M, if z = a.val then val else 0 :=
    Finset.sum_congr rfl fun z hz => if_congr
      ⟨fun h => by rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 hz)],
       fun h => by rw [h, ZMod.natCast_zmod_val]⟩ rfl rfl
  rw [hs, Finset.sum_ite_eq']; simp [ZMod.val_lt a]

private lemma zmod_indicator_sq_of_inj {α : Type*} [DecidableEq α] (s : Finset α)
    (P : α → Prop) [DecidablePred P] (f : α → ℚ)
    (hinj : ∀ a ∈ s, ∀ b ∈ s, P a → P b → a = b) :
    (∑ a ∈ s, if P a then f a else 0) ^ 2 = ∑ a ∈ s, if P a then (f a) ^ 2 else 0 := by
  by_cases hex : ∃ a0 ∈ s, P a0
  · rcases hex with ⟨a0, ha0, hP0⟩
    have hu : ∀ a ∈ s, P a ↔ a = a0 := fun a ha => ⟨fun h => hinj a ha a0 ha0 h hP0, fun h => h ▸ hP0⟩
    have h1 : (∑ a ∈ s, if P a then f a else 0) = f a0 := by
      rw [Finset.sum_congr rfl fun a ha => if_congr (hu a ha) rfl rfl, Finset.sum_ite_eq']; simp [ha0]
    have h2 : (∑ a ∈ s, if P a then (f a) ^ 2 else 0) = (f a0) ^ 2 := by
      rw [Finset.sum_congr rfl fun a ha => if_congr (hu a ha) rfl rfl, Finset.sum_ite_eq']; simp [ha0]
    rw [h1, h2]
  · push Not at hex
    rw [Finset.sum_eq_zero fun a ha => by simp [hex a ha],
        Finset.sum_eq_zero fun a ha => by simp [hex a ha], zero_pow (by decide)]

/-- Exact all-`q` rational discrete-log reduction for the double sum inside `corrFolded_eq_factored`. -/
theorem gSum_sq_eq_eval_dlogConvSqPolyQ (p M invN d1 L Mm : ℕ) [NeZero M] (hL : 0 < L)
    (hodd : Nat.Coprime 2 M) (hinv : (2 * invN) % M = 1 % M)
    (cs : List ℕ) (hlen : cs.length = Mm) (hcs : checkDlogTable p M invN d1 L 0 cs = true)
    (ho : orderOf (2 : ZMod M) = L * d1) (hd1 : 0 < d1) (hpowL : (invN ^ (L * d1)) % M = 1 % M) (q : ℚ) :
    (∑ z ∈ Finset.range M, (∑ u ∈ Finset.range L, ∑ j ∈ Finset.range Mm,
      if ((2 : ZMod M)⁻¹) ^ (u * d1) * (1 + (p : ZMod M) * ((2 : ZMod M)⁻¹) ^ (j + 1)) = (z : ZMod M)
      then q ^ (u * d1 + j) else 0) ^ 2) = evalPolyList (dlogConvSqPolyQ d1 L cs) q := by
  set inv2 : ZMod M := (2 : ZMod M)⁻¹
  have hi : (invN : ZMod M) = inv2 := two_inv_nat_eq hodd hinv
  have hinj := inv2_pow_step_inj hodd hd1 ho
  let g (r : ℕ) : ZMod M := inv2 ^ (r * d1)
  have hcj : ∀ j, j < Mm → cs.getD j 0 < L ∧ inv2 ^ (cs.getD j 0 * d1) = 1 + (p : ZMod M) * inv2 ^ (j + 1) := fun j hj => by
    have hok := checkDlogTable_lookup p M invN d1 L 0 cs hcs j (hlen ▸ hj)
    refine ⟨hok.1, ?_⟩
    have hz := (ZMod.natCast_eq_natCast_iff _ _ M).2
      (show invN ^ (cs.getD j 0 * d1) ≡ 1 + p * invN ^ (j + 1) [MOD M] by change _ % M = _ % M; simpa only [zero_add] using hok.2)
    rw [← hi]; simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hz
  have hg_per : ∀ a, inv2 ^ ((a % L) * d1) = inv2 ^ (a * d1) := fun a => by
    have hpL : inv2 ^ (L * d1) = 1 := by
      rw [← hi]; simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ M).2 hpowL
    conv_rhs => rw [← Nat.div_add_mod a L]
    rw [show (L * (a / L) + a % L) * d1 = a % L * d1 + (L * d1) * (a / L) by ring, pow_add, pow_mul inv2 (L * d1), hpL, one_pow, mul_one]
  have hrow : ∀ z ∈ Finset.range M,
      (∑ u ∈ Finset.range L, ∑ j ∈ Finset.range Mm,
        if inv2 ^ (u * d1) * (1 + (p : ZMod M) * inv2 ^ (j + 1)) = (z : ZMod M) then q ^ (u * d1 + j) else 0) =
      ∑ r ∈ Finset.range L, if g r = (z : ZMod M) then evalPolyList (dlogRowPolyQ d1 L r 0 cs) q else 0 := fun z _ => by
    by_cases hex : ∃ r ∈ Finset.range L, g r = (z : ZMod M)
    · rcases hex with ⟨r0, hr0, hgr0⟩; have hr0_lt := Finset.mem_range.1 hr0
      rw [Finset.sum_congr rfl fun r hr => if_congr (⟨fun h => hinj r r0 (Finset.mem_range.1 hr) hr0_lt (h.trans hgr0.symm), fun h => h ▸ hgr0⟩ : g r = (z : ZMod M) ↔ r = r0) rfl rfl,
          Finset.sum_ite_eq', ite_eq_left hr0, Finset.sum_comm, eval_dlogRowPolyQ, hlen]
      refine Finset.sum_congr rfl fun j hj => ?_
      rcases hcj j (Finset.mem_range.1 hj) with ⟨hcj_lt, hcj_eq⟩
      set cj := cs.getD j 0; set u0 := (r0 + L - cj) % L; have hu0_lt : u0 < L := Nat.mod_lt _ hL
      have hu : ∀ u ∈ Finset.range L, (inv2 ^ (u * d1) * (1 + (p : ZMod M) * inv2 ^ (j + 1)) = (z : ZMod M)) ↔ u = u0 := fun u hu => by
        have hu_lt := Finset.mem_range.1 hu
        rw [← hcj_eq, ← pow_add, show u * d1 + cj * d1 = (u + cj) * d1 by ring, ← hgr0]
        change inv2 ^ ((u + cj) * d1) = inv2 ^ (r0 * d1) ↔ u = u0; rw [← hg_per (u + cj)]
        exact ⟨fun he => by
            have hm : (u + cj + (L - cj)) % L = (r0 + (L - cj)) % L := Nat.ModEq.add_right (L - cj)
              (show (u + cj) % L = r0 % L by rw [hinj _ _ (Nat.mod_lt _ hL) hr0_lt he, Nat.mod_eq_of_lt hr0_lt])
            rwa [show (u + cj + (L - cj)) % L = u by rw [show u + cj + (L - cj) = u + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hu_lt],
                 show (r0 + (L - cj)) % L = u0 by dsimp only [u0]; rw [show r0 + (L - cj) = r0 + L - cj by omega]] at hm,
          fun h => by rw [h, show (u0 + cj) % L = r0 by dsimp only [u0]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show r0 + L - cj + cj = r0 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr0_lt]]⟩
      rw [Finset.sum_congr rfl fun u hu' => if_congr (hu u hu') rfl rfl, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 hu0_lt)]
      simp [u0, cj, mul_comm]
    · push Not at hex
      rw [Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun j hj => by
            rcases hcj j (Finset.mem_range.1 hj) with ⟨_, hcj_eq⟩
            simp [show inv2 ^ (u * d1) * (1 + (p : ZMod M) * inv2 ^ (j + 1)) ≠ (z : ZMod M) from fun he =>
              hex ((u + cs.getD j 0) % L) (Finset.mem_range.2 (Nat.mod_lt _ hL))
                (by dsimp only [g]; rw [hg_per, ← he, ← hcj_eq, ← pow_add, show (u + cs.getD j 0) * d1 = u * d1 + cs.getD j 0 * d1 by ring])],
          Finset.sum_eq_zero fun r hr => by simp [hex r hr]]
  rw [Finset.sum_congr rfl fun z hz => by
        rw [hrow z hz, zmod_indicator_sq_of_inj (Finset.range L) (fun r => g r = (z : ZMod M))
              (fun r => evalPolyList (dlogRowPolyQ d1 L r 0 cs) q)
              fun r1 hr1 r2 hr2 e1 e2 => hinj r1 r2 (Finset.mem_range.1 hr1) (Finset.mem_range.1 hr2) (e1.trans e2.symm)],
      Finset.sum_comm, Finset.sum_congr rfl fun r _ => zmod_indicator_sum_val M (g r) _]
  unfold dlogConvSqPolyQ; rw [eval_dlogConvSqSumList, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

/-! ## 2. Exact All-`q` Linkages for `k2ModMFoldedO 3 1 q` and `k2ModMFoldedO 3 2 q` -/

private lemma ord2_zmod3_eq_2 : orderOf (2 : ZMod 3) = 2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩; exact orderOf_eq_prime (by decide) (by decide)

private lemma ord2_zmod3pow_eq (d : ℕ) : orderOf (2 : ZMod (3 ^ (d + 1))) = 3 ^ d * 2 := by
  rw [ord_two_mod_prime_pow_eq_of_non_wieferich (by decide) (by decide) (by decide) d, ord2_zmod3_eq_2]

private lemma corrFolded_to_poly_quot (M M' md oM Mm invN L : ℕ) [NeZero M] [NeZero M']
    (hM : M = 3 * M') (hodd : Nat.Coprime 2 M) (hodd' : Nat.Coprime 2 M')
    (hmd : 0 < md) (hMm : 0 < Mm) (hoM : 0 < oM) (hoM_eq : orderOf (2 : ZMod M) = oM) (hMm_eq : orderOf (2 : ZMod M') = Mm)
    (hMm_dvd : Mm ∣ md) (hoM_dvd : oM ∣ md) (hoM_L : oM = L * 2) (hL : 0 < L)
    (hinv : (2 * invN) % M = 1 % M) (cs : List ℕ) (hlen : cs.length = Mm)
    (hcs : checkDlogTable 3 M invN 2 L 0 cs = true) (hpowL : (invN ^ (L * 2)) % M = 1 % M)
    {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1) :
    corrFolded 3 M 2 md q =
      ((1 + q) ^ 2 * (1 + q ^ 2) * evalPolyList (dlogConvSqPolyQ 2 L cs) q -
        (1 - q) * (1 + q ^ Mm) * (∑ j ∈ Finset.range oM, q ^ j) ^ 2 * (∑ j ∈ Finset.range Mm, q ^ j)) /
      ((1 + q) ^ 2 * (∑ j ∈ Finset.range oM, q ^ j) ^ 2 * (∑ j ∈ Finset.range Mm, q ^ j) ^ 2) := by
  rw [corrFolded_eq_factored 3 M M' 2 md oM Mm (by decide) hM hodd hodd' (by decide) hmd hMm hoM
        hoM_eq hMm_eq hMm_dvd hoM_dvd ⟨L, by omega⟩ q hq0 hq1,
      show oM / 2 = L by rw [hoM_L, Nat.mul_div_cancel L (by decide)],
      gSum_sq_eq_eval_dlogConvSqPolyQ 3 M invN 2 L Mm hL hodd hinv cs hlen hcs (by rw [hoM_eq, hoM_L]) (by decide) hpowL q]
  have h1mq : 1 - q ≠ 0 := by linarith
  have h1pq : 1 + q ≠ 0 := by linarith
  have hq_oM : 1 - q ^ oM = (1 - q) * ∑ j ∈ Finset.range oM, q ^ j := by have := geom_sum_mul q oM; linarith
  have hq_Mm : 1 - q ^ Mm = (1 - q) * ∑ j ∈ Finset.range Mm, q ^ j := by have := geom_sum_mul q Mm; linarith
  have hgO_ne : ∑ j ∈ Finset.range oM, q ^ j ≠ 0 := (Finset.sum_pos (fun j _ => pow_pos hq0 j) ⟨0, Finset.mem_range.mpr hoM⟩).ne'
  have hgM_ne : ∑ j ∈ Finset.range Mm, q ^ j ≠ 0 := (Finset.sum_pos (fun j _ => pow_pos hq0 j) ⟨0, Finset.mem_range.mpr hMm⟩).ne'
  have h4 : 1 - q ^ (2 * 2) = (1 - q ^ 2) * (1 + q ^ 2) := by ring
  rw [hq_oM, hq_Mm, h4]; field_simp [h1mq, h1pq, show 1 - q ^ 2 ≠ 0 by nlinarith, hgO_ne, hgM_ne]

private def cs321 : List ℕ := [7, 2, 4, 5, 1, 8]
private def cs322 : List ℕ := [16, 20, 22, 5, 10, 8, 7, 2, 13, 14, 1, 17, 25, 11, 4, 23, 19, 26]
private def s9Poly : List ℤ := [1, 0, 1, 2, 1, 2, 1, 2, 1, 0, 1]
private lemma dlog_cs9_eq : dlogConvSqPolyQ 2 3 [1, 2] = s9Poly := by decide
private def core321Div6 : List ℤ := [-2, 0, -10, -2, 2, -4, 6, -4, -2, -6, 4, -8, 2, -8, 0, -4]
private lemma core321_eq_6_mul : polyAllZero (polySubZ core321 (polyScaleZ 6 core321Div6)) = true := by decide

private lemma poly_id_321 :
    let g6 := polyMulZ [1, 1] cyc3Q2PolyZ; let g18 := polyMulZ g6 cyc3Q6PolyZ
    let tA := polyMulZ (polyMulZ [1, 0, 1] (polyMulZ [1, 1] [1, 1]))
      (polySubZ (polyScaleZ 3 (dlogConvSqPolyQ 2 9 cs321))
        (polyMulZ s9Poly (polyMulZ (polyMulZ cyc3Q6PolyZ cyc3Q6PolyZ) (polyMulZ cyc3Q2PolyZ cyc3Q2PolyZ))))
    let tB := polyMulZ [1, -1] (polyMulZ (polyMulZ (polyMulZ g18 g18) g6)
      (polySubZ (polyScaleZ 3 (onePlusPowPolyZ 6)) (polyMulZ [1, 0, 1] cyc3Q2PolyZ)))
    let p1pq4 := polyMulZ (polyMulZ [1, 1] [1, 1]) (polyMulZ [1, 1] [1, 1])
    let d18L := polyMulZ (polyMulZ [1, 1] (polyMulZ cyc3Q2PolyZ cyc3Q2PolyZ)) cyc3Q6PolyZ
    let p1mq3 := polyMulZ (polyMulZ [1, -1] [1, -1]) [1, -1]
    polyAllZero (polySubZ (polySubZ tA tB) (polyMulZ (polyMulZ p1pq4 d18L) (polyShiftZ 3 (polyMulZ p1mq3 core321Div6)))) = true := by decide

/-- Exact all-`q ∈ (0, 1)` rational linkage between `SB-738` `k2ModMFoldedO 3 1 q` and `SB-739` `core321 / d18PolyQ`. -/
theorem k2ModMFoldedO_3_1_eq_core321_div_d18_all_q {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1) :
    k2ModMFoldedO 3 1 q = q ^ 3 * (1 - q) ^ 3 * evalPolyList core321 q / d18PolyQ q := by
  have hd1 := ord2_zmod3_eq_2
  have ho9 : orderOf (2 : ZMod 9) = 6 := ord2_zmod3pow_eq 1
  have ho27 : orderOf (2 : ZMod 27) = 18 := ord2_zmod3pow_eq 2
  unfold k2ModMFoldedO; simp only [show 3 ^ (1 + 2) = 27 by decide, show 3 ^ 2 = 9 by decide, hd1, ho27]
  rw [corrFolded_to_poly_quot 27 9 18 18 6 14 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ho27 ho9 (by decide) (dvd_refl 18) (by decide) (by decide) (by decide) cs321 rfl (by decide) (by decide) hq0 hq1,
      corrFolded_to_poly_quot 9 3 18 6 2 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ho9 hd1 (by decide) (by decide) (by decide) (by decide) (by decide) [1, 2] rfl (by decide) (by decide) hq0 hq1,
      dlog_cs9_eq]
  have hpid := evalPolyList_eq_of_sub_allZero _ _ poly_id_321 q
  have hcore6 := evalPolyList_eq_of_sub_allZero _ _ core321_eq_6_mul q
  simp only [evalPolyList_polySubZ, evalPolyList_polyMulZ, evalPolyList_polyScaleZ, evalPolyList_polyShiftZ,
    eval_onePlusPowPolyZ, eval_cyc3Q2PolyZ, eval_cyc3Q6PolyZ, evalPolyList_cons,
    evalPolyList_nil, mul_zero, add_zero, Int.cast_one, Int.cast_neg, Int.cast_zero, Int.cast_ofNat, mul_one] at hpid hcore6
  have hg2 : (∑ j ∈ Finset.range 2, q ^ j) = 1 + q := by simp [Finset.sum_range_succ]
  have hg6 : (∑ j ∈ Finset.range 6, q ^ j) = (1 + q) * (1 + q ^ 2 + q ^ 4) := by simp [Finset.sum_range_succ]; ring
  have hg18 : (∑ j ∈ Finset.range 18, q ^ j) = (1 + q) * (1 + q ^ 2 + q ^ 4) * (1 + q ^ 6 + q ^ 12) := by
    rw [show (18 : ℕ) = 6 + 6 + 6 by decide, Finset.sum_range_add, Finset.sum_range_add,
        show (∑ x ∈ Finset.range 6, q ^ (6 + x)) = q ^ 6 * ∑ x ∈ Finset.range 6, q ^ x by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => pow_add q 6 x,
        show (∑ x ∈ Finset.range 6, q ^ (6 + 6 + x)) = q ^ 12 * ∑ x ∈ Finset.range 6, q ^ x by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [show 6 + 6 + x = 12 + x by omega, pow_add], hg6]; ring
  rw [hg2, hg6, hg18]
  rw [show d18PolyQ q = (1 + q) * (1 + q ^ 2 + q ^ 4) ^ 2 * (1 + q ^ 6 + q ^ 12) from rfl, hcore6]
  have h1pq_ne : 1 + q ≠ 0 := by linarith
  have hc2_ne : 1 + q ^ 2 + q ^ 4 ≠ 0 := by positivity
  have hc6_ne : 1 + q ^ 6 + q ^ 12 ≠ 0 := by positivity
  have hnorm : ((3 : ℕ) - 1 : ℚ) / (3 : ℕ) *
      ((27 : ℕ) * (((1 + q) ^ 2 * (1 + q ^ 2) * evalPolyList (dlogConvSqPolyQ 2 9 cs321) q -
          (1 - q) * (1 + q ^ 6) * ((1 + q) * (1 + q ^ 2 + q ^ 4) * (1 + q ^ 6 + q ^ 12)) ^ 2 * ((1 + q) * (1 + q ^ 2 + q ^ 4))) /
        ((1 + q) ^ 2 * ((1 + q) * (1 + q ^ 2 + q ^ 4) * (1 + q ^ 6 + q ^ 12)) ^ 2 * ((1 + q) * (1 + q ^ 2 + q ^ 4)) ^ 2)) -
        (9 : ℕ) * (((1 + q) ^ 2 * (1 + q ^ 2) * evalPolyList s9Poly q -
          (1 - q) * (1 + q ^ 2) * ((1 + q) * (1 + q ^ 2 + q ^ 4)) ^ 2 * (1 + q)) /
        ((1 + q) ^ 2 * ((1 + q) * (1 + q ^ 2 + q ^ 4)) ^ 2 * (1 + q) ^ 2))) =
      6 * ((1 + q) ^ 2 * (1 + q ^ 2) * (3 * evalPolyList (dlogConvSqPolyQ 2 9 cs321) q -
          evalPolyList s9Poly q * ((1 + q ^ 6 + q ^ 12) ^ 2 * (1 + q ^ 2 + q ^ 4) ^ 2)) -
        (1 - q) * (((1 + q) * (1 + q ^ 2 + q ^ 4) * (1 + q ^ 6 + q ^ 12)) ^ 2 *
          ((1 + q) * (1 + q ^ 2 + q ^ 4)) * (3 * (1 + q ^ 6) - (1 + q ^ 2) * (1 + q ^ 2 + q ^ 4)))) /
      ((1 + q) ^ 6 * (1 + q ^ 2 + q ^ 4) ^ 4 * (1 + q ^ 6 + q ^ 12) ^ 2) := by
    push_cast; field_simp [h1pq_ne, hc2_ne, hc6_ne]; ring
  rw [hnorm, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination 6 * ((1 + q) * (1 + q ^ 2 + q ^ 4) ^ 2 * (1 + q ^ 6 + q ^ 12)) * hpid

private lemma evalPolyList_ratCast (cs : List ℤ) (q : ℚ) :
    ((evalPolyList cs q : ℚ) : ℝ) = evalPolyList cs (q : ℝ) := by
  induction cs with | nil => simp | cons c cs ih => simp [evalPolyList_cons, ih]

/-- Exact all-`q ∈ (0, 1)` strict negativity of `SB-738` `k2ModMFoldedO 3 1 q`. -/
theorem k2ModMFoldedO_3_1_neg_all_q {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1) : k2ModMFoldedO 3 1 q < 0 := by
  have hR := p3_k2_d1_all_q_neg (by exact_mod_cast hq0 : (0 : ℝ) < (q : ℝ)) (by exact_mod_cast hq1 : (q : ℝ) < 1)
  have hcast : ((k2ModMFoldedO 3 1 q : ℚ) : ℝ) = (q : ℝ) ^ 3 * (1 - (q : ℝ)) ^ 3 * evalPolyList core321 (q : ℝ) / d18Poly (q : ℝ) := by
    rw [k2ModMFoldedO_3_1_eq_core321_div_d18_all_q hq0 hq1]; push_cast; rw [d18PolyQ_cast, evalPolyList_ratCast]
  exact_mod_cast (hcast.symm ▸ hR)

/-! ### Standalone Base-`B` Kronecker `(3, 2, 2)` Linkage -/

private def dlogNorm : List ℤ → ℕ | [] => 0 | c :: cs => c.natAbs + dlogNorm cs
private lemma dlogNorm_coeff {xs : List ℤ} {c : ℤ} (hc : c ∈ xs) : c.natAbs ≤ dlogNorm xs := by
  induction xs with | nil => simp at hc | cons a xs ih =>
    simp only [List.mem_cons] at hc; simp only [dlogNorm]
    exact hc.elim (fun h => h ▸ Nat.le_add_right ..) (fun h => (ih h).trans (Nat.le_add_left ..))
private lemma dlogNorm_add : ∀ (xs ys : List ℤ), dlogNorm (polyAddZ xs ys) ≤ dlogNorm xs + dlogNorm ys
  | [], ys => by simp [polyAddZ, dlogNorm] | _ :: _, [] => by simp [polyAddZ, dlogNorm]
  | a :: xs, b :: ys => by have := dlogNorm_add xs ys; have := Int.natAbs_add_le a b; simp only [polyAddZ, dlogNorm]; omega
private lemma dlogNorm_neg (xs : List ℤ) : dlogNorm (polyNegZ xs) = dlogNorm xs := by
  induction xs with | nil => rfl | cons a xs ih => change (-a).natAbs + dlogNorm (polyNegZ xs) = a.natAbs + dlogNorm xs; rw [Int.natAbs_neg, ih]
private lemma dlogNorm_scale (c : ℤ) (xs : List ℤ) : dlogNorm (polyScaleZ c xs) = c.natAbs * dlogNorm xs := by
  induction xs with | nil => simp [polyScaleZ, dlogNorm] | cons a xs ih =>
    change (c * a).natAbs + dlogNorm (polyScaleZ c xs) = c.natAbs * (a.natAbs + dlogNorm xs); rw [Int.natAbs_mul, ih, mul_add]
private lemma dlogNorm_shift (k : ℕ) (xs : List ℤ) : dlogNorm (polyShiftZ k xs) = dlogNorm xs := by
  induction k with | zero => rfl | succ k ih => simp [polyShiftZ, dlogNorm, ih]
private lemma dlogNorm_mul : ∀ (xs ys : List ℤ), dlogNorm (polyMulZ xs ys) ≤ dlogNorm xs * dlogNorm ys
  | [], _ => by simp [polyMulZ, dlogNorm]
  | a :: xs, ys => by
      have h1 := dlogNorm_add (polyScaleZ a ys) (0 :: polyMulZ xs ys); have h2 := dlogNorm_mul xs ys
      rw [dlogNorm_scale] at h1; simp only [polyMulZ, dlogNorm, Int.natAbs_zero, zero_add] at h1 ⊢; nlinarith
private lemma dlogZero_of_base {B : ℤ} (hB : 0 < B) (xs : List ℤ) (hb : ∀ c ∈ xs, c.natAbs < B.toNat)
    (he : evalPolyList xs B = 0) {R : Type*} [CommRing R] (x : R) : evalPolyList xs x = 0 := by
  induction xs with | nil => rfl | cons c cs ih =>
    simp only [evalPolyList_cons, Int.cast_id] at he ⊢
    have hd : B.toNat ∣ c.natAbs := Int.natCast_dvd_natCast.mp (by
      have h1 : (B.toNat : ℤ) ∣ c := by rw [Int.toNat_of_nonneg hB.le]; exact ⟨-evalPolyList cs B, by linarith⟩
      rwa [← Int.dvd_natAbs] at h1)
    have hc0 : c = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hd (hb c (by simp)))
    have hcs0 : evalPolyList cs B = 0 := by rw [hc0, zero_add] at he; exact (mul_eq_zero.mp he).resolve_left hB.ne'
    simp [hc0, ih (fun d h => hb d (by simp [h])) hcs0]
private lemma dlogEq_of_base {B : ℤ} (hB : 0 < B) (xs ys : List ℤ) (hl : dlogNorm xs + dlogNorm ys < B.toNat)
    (he : evalPolyList xs B = evalPolyList ys B) {R : Type*} [CommRing R] (x : R) : evalPolyList xs x = evalPolyList ys x :=
  sub_eq_zero.mp <| by
    rw [← evalPolyList_polySubZ]; exact dlogZero_of_base hB _ (fun _ hc => ((dlogNorm_coeff hc).trans
      ((dlogNorm_add xs (polyNegZ ys)).trans (by rw [dlogNorm_neg]))).trans_lt hl)
      (by rw [evalPolyList_polyAddZ, evalPolyList_polyNegZ, he, add_neg_cancel]) x
private lemma dlogRow_norm_le (d1 L r off : ℕ) (cs : List ℕ) : dlogNorm (dlogRowPolyQ d1 L r off cs) ≤ cs.length := by
  induction cs generalizing off with | nil => simp [dlogRowPolyQ, dlogNorm] | cons c cs ih =>
    have h1 := dlogNorm_add (polyShiftZ (d1 * ((r + L - c) % L) + off) [1]) (dlogRowPolyQ d1 L r (off + 1) cs)
    rw [dlogNorm_shift] at h1; have := ih (off + 1); have : dlogNorm [1] = 1 := rfl; simp only [dlogRowPolyQ, List.length_cons]; omega
private lemma dlogConvSq_norm_le (d1 L : ℕ) (cs rs : List ℕ) : dlogNorm (dlogConvSqSumList d1 L cs rs) ≤ rs.length * (cs.length * cs.length) := by
  induction rs with | nil => simp [dlogConvSqSumList, dlogNorm] | cons r rest ih =>
    have h1 := dlogNorm_add (polyMulZ (dlogRowPolyQ d1 L r 0 cs) (dlogRowPolyQ d1 L r 0 cs)) (dlogConvSqSumList d1 L cs rest)
    have h2 := (dlogNorm_mul _ _).trans (Nat.mul_le_mul (dlogRow_norm_le d1 L r 0 cs) (dlogRow_norm_le d1 L r 0 cs))
    simp only [dlogConvSqSumList, List.length_cons, Nat.succ_mul]; omega
private def dlogRowInt (d1 L r off : ℕ) (B : ℤ) : List ℕ → ℤ
  | [] => 0 | c :: cs => B ^ (d1 * ((r + L - c) % L) + off) + dlogRowInt d1 L r (off + 1) B cs
private def dlogConvSqInt (d1 L : ℕ) (B : ℤ) (cs rs : List ℕ) : ℤ :=
  match rs with | [] => 0 | r :: rest => let v := dlogRowInt d1 L r 0 B cs; v * v + dlogConvSqInt d1 L B cs rest
private lemma eval_dlogRowInt_eq (d1 L r off : ℕ) (B : ℤ) (cs : List ℕ) : evalPolyList (dlogRowPolyQ d1 L r off cs) B = dlogRowInt d1 L r off B cs := by
  induction cs generalizing off with | nil => simp [dlogRowPolyQ, dlogRowInt] | cons c cs ih => simp [dlogRowPolyQ, dlogRowInt, evalPolyList_polyAddZ, evalPolyList_polyShiftZ, ih]
private lemma eval_dlogConvSqInt_eq (d1 L : ℕ) (B : ℤ) (cs rs : List ℕ) : evalPolyList (dlogConvSqSumList d1 L cs rs) B = dlogConvSqInt d1 L B cs rs := by
  induction rs with | nil => simp [dlogConvSqSumList, dlogConvSqInt] | cons r rest ih => simp [dlogConvSqSumList, dlogConvSqInt, evalPolyList_polyAddZ, evalPolyList_polyMulZ, eval_dlogRowInt_eq, ih]
private def s81_0 : List ℤ := [1, 0, 1, 0, 2, 0, 2, 2, 3, 2, 3, 2, 4, 12, 10, 2, 11, 14, 15, 14, 14, 20, 22, 28, 25, 30, 33, 46, 38, 40, 50, 54, 47, 46, 61, 66]
private def s81_1 : List ℤ := [59, 58, 77, 76, 71, 62, 85, 96, 85, 72, 97, 112, 93, 84, 107, 126, 103, 102, 119, 136, 117, 120, 133, 146, 131, 122, 139, 148, 139, 132, 147, 144, 141, 148, 147, 146]
private def s81_2 : List ℤ := [141, 138, 145, 142, 135, 132, 135, 132, 127, 116, 123, 122, 111, 108, 115, 116, 101, 96, 103, 104, 85, 86, 91, 100, 77, 66, 77, 90, 65, 50, 69, 78, 55, 36, 59, 60]
private def s81_3 : List ℤ := [42, 26, 44, 42, 27, 16, 29, 38, 20, 12, 20, 28, 11, 6, 11, 12, 4, 2, 6, 10, 3, 0, 5, 2, 2, 0, 2, 0, 1, 0, 1]
private def s81Poly : List ℤ := (s81_0 ++ s81_1) ++ (s81_2 ++ s81_3)
private def core322Div6 : List ℤ := core322.map (· / 6)
private lemma core322_eq_6_mul : polyAllZero (polySubZ core322 (polyScaleZ 6 core322Div6)) = true := by decide
private lemma s81Poly_norm_le : dlogNorm s81Poly ≤ 8748 := by decide +kernel
private lemma dlog_cs81_int_eq : dlogConvSqInt 2 27 32768 cs322 (List.range 27) = evalPolyList s81Poly 32768 := by decide +kernel
private lemma dlog_cs81_eq_s81Poly (q : ℚ) : evalPolyList (dlogConvSqPolyQ 2 27 cs322) q = evalPolyList s81Poly q := by
  have h1 := dlogConvSq_norm_le 2 27 cs322 (List.range 27)
  rw [show (List.range 27).length * (cs322.length * cs322.length) = 8748 by decide] at h1
  exact dlogEq_of_base (by norm_num : (0 : ℤ) < 32768) _ _ (by have := s81Poly_norm_le; unfold dlogConvSqPolyQ; omega)
    (by rw [dlogConvSqPolyQ, eval_dlogConvSqInt_eq, dlog_cs81_int_eq]) q

private lemma poly_id_322 :
    let q54_6 := polyMulZ cyc3Q6PolyZ cyc3Q18PolyZ; let q18_2 := polyMulZ cyc3Q2PolyZ cyc3Q6PolyZ
    let g18 := polyMulZ (polyMulZ [1, 1] cyc3Q2PolyZ) cyc3Q6PolyZ; let g54 := polyMulZ g18 cyc3Q18PolyZ
    let tA := polyMulZ (polyMulZ [1, 0, 1] (polyMulZ [1, 1] [1, 1]))
      (polySubZ (polyScaleZ 9 s81Poly) (polyMulZ s9Poly (polyMulZ (polyMulZ q54_6 q54_6) (polyMulZ q18_2 q18_2))))
    let tB := polyMulZ [1, -1] (polyMulZ (polyMulZ (polyMulZ g54 g54) g18)
      (polySubZ (polyScaleZ 9 (onePlusPowPolyZ 18)) (polyMulZ [1, 0, 1] q18_2)))
    let p1pq4 := polyMulZ (polyMulZ [1, 1] [1, 1]) (polyMulZ [1, 1] [1, 1])
    let d54L := polyMulZ (polyMulZ (polyMulZ [1, 1] (polyMulZ cyc3Q2PolyZ cyc3Q2PolyZ)) (polyMulZ cyc3Q6PolyZ cyc3Q6PolyZ)) cyc3Q18PolyZ
    let p1mq3 := polyMulZ (polyMulZ [1, -1] [1, -1]) [1, -1]
    polyAllZero (polySubZ (polySubZ tA tB) (polyMulZ (polyMulZ p1pq4 d54L) (polyShiftZ 3 (polyMulZ p1mq3 core322Div6)))) = true := by decide +kernel

/-- Exact all-`q ∈ (0, 1)` rational linkage between `SB-738` `k2ModMFoldedO 3 2 q` and `SB-739` `core322 / d54PolyQ`. -/
theorem k2ModMFoldedO_3_2_eq_core322_div_d54_all_q {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1) :
    k2ModMFoldedO 3 2 q = q ^ 3 * (1 - q) ^ 3 * evalPolyList core322 q / d54PolyQ q := by
  have hd1 := ord2_zmod3_eq_2
  have ho9 : orderOf (2 : ZMod 9) = 6 := ord2_zmod3pow_eq 1
  have ho27 : orderOf (2 : ZMod 27) = 18 := ord2_zmod3pow_eq 2
  have ho81 : orderOf (2 : ZMod 81) = 54 := ord2_zmod3pow_eq 3
  unfold k2ModMFoldedO; simp only [show 3 ^ (2 + 2) = 81 by decide, show 3 ^ 2 = 9 by decide, hd1, ho81]
  rw [corrFolded_to_poly_quot 81 27 54 54 18 41 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ho81 ho27 (by decide) (dvd_refl 54) (by decide) (by decide) (by decide) cs322 rfl (by decide) (by decide) hq0 hq1,
      corrFolded_to_poly_quot 9 3 54 6 2 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ho9 hd1 (by decide) (by decide) (by decide) (by decide) (by decide) [1, 2] rfl (by decide) (by decide) hq0 hq1,
      dlog_cs81_eq_s81Poly, dlog_cs9_eq]
  have hpid := evalPolyList_eq_of_sub_allZero _ _ poly_id_322 q
  have hcore6 := evalPolyList_eq_of_sub_allZero _ _ core322_eq_6_mul q
  simp only [evalPolyList_polySubZ, evalPolyList_polyMulZ, evalPolyList_polyScaleZ, evalPolyList_polyShiftZ,
    eval_onePlusPowPolyZ, eval_cyc3Q2PolyZ, eval_cyc3Q6PolyZ, eval_cyc3Q18PolyZ,
    evalPolyList_cons, evalPolyList_nil, mul_zero, add_zero, Int.cast_one, Int.cast_neg, Int.cast_zero, Int.cast_ofNat, mul_one] at hpid hcore6
  have hg2 : (∑ j ∈ Finset.range 2, q ^ j) = 1 + q := by simp [Finset.sum_range_succ]
  have hg6 : (∑ j ∈ Finset.range 6, q ^ j) = (1 + q) * (1 + q ^ 2 + q ^ 4) := by simp [Finset.sum_range_succ]; ring
  have hsum_blk : ∀ (n : ℕ), (∑ j ∈ Finset.range (n + n + n), q ^ j) = (∑ j ∈ Finset.range n, q ^ j) * (1 + q ^ n + q ^ (2 * n)) := fun n => by
    rw [Finset.sum_range_add, Finset.sum_range_add,
        show (∑ x ∈ Finset.range n, q ^ (n + x)) = q ^ n * ∑ x ∈ Finset.range n, q ^ x by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => pow_add q n _,
        show (∑ x ∈ Finset.range n, q ^ (n + n + x)) = q ^ (2 * n) * ∑ x ∈ Finset.range n, q ^ x by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [show n + n + x = 2 * n + x by omega, pow_add]]; ring
  have hg18 : (∑ j ∈ Finset.range 18, q ^ j) = (1 + q) * (1 + q ^ 2 + q ^ 4) * (1 + q ^ 6 + q ^ 12) := by
    rw [show (18 : ℕ) = 6 + 6 + 6 by decide, hsum_blk 6, hg6]
  have hg54 : (∑ j ∈ Finset.range 54, q ^ j) = (1 + q) * (1 + q ^ 2 + q ^ 4) * (1 + q ^ 6 + q ^ 12) * (1 + q ^ 18 + q ^ 36) := by
    rw [show (54 : ℕ) = 18 + 18 + 18 by decide, hsum_blk 18, hg18]
  rw [hg2, hg6, hg18, hg54]
  rw [show d54PolyQ q = (1 + q) * (1 + q ^ 2 + q ^ 4) ^ 2 * (1 + q ^ 6 + q ^ 12) ^ 2 * (1 + q ^ 18 + q ^ 36) from rfl, hcore6]
  have h1pq_ne : 1 + q ≠ 0 := by linarith
  have hc2_ne : 1 + q ^ 2 + q ^ 4 ≠ 0 := by positivity
  have hc6_ne : 1 + q ^ 6 + q ^ 12 ≠ 0 := by positivity
  have hc18_ne : 1 + q ^ 18 + q ^ 36 ≠ 0 := by positivity
  set c2 := 1 + q ^ 2 + q ^ 4; set c6 := 1 + q ^ 6 + q ^ 12; set c18 := 1 + q ^ 18 + q ^ 36
  have hnorm : ((3 : ℕ) - 1 : ℚ) / (3 : ℕ) *
      ((81 : ℕ) * (((1 + q) ^ 2 * (1 + q ^ 2) * evalPolyList s81Poly q -
          (1 - q) * (1 + q ^ 18) * ((1 + q) * c2 * c6 * c18) ^ 2 * ((1 + q) * c2 * c6)) /
        ((1 + q) ^ 2 * ((1 + q) * c2 * c6 * c18) ^ 2 * ((1 + q) * c2 * c6) ^ 2)) -
        (9 : ℕ) * (((1 + q) ^ 2 * (1 + q ^ 2) * evalPolyList s9Poly q -
          (1 - q) * (1 + q ^ 2) * ((1 + q) * c2) ^ 2 * (1 + q)) /
        ((1 + q) ^ 2 * ((1 + q) * c2) ^ 2 * (1 + q) ^ 2))) =
      6 * ((1 + q) ^ 2 * (1 + q ^ 2) * (9 * evalPolyList s81Poly q -
          evalPolyList s9Poly q * ((c6 * c18) ^ 2 * (c2 * c6) ^ 2)) -
        (1 - q) * (((1 + q) * c2 * c6 * c18) ^ 2 * ((1 + q) * c2 * c6) * (9 * (1 + q ^ 18) - (1 + q ^ 2) * (c2 * c6)))) /
      ((1 + q) ^ 6 * c2 ^ 4 * c6 ^ 4 * c18 ^ 2) := by
    push_cast; field_simp [h1pq_ne, hc2_ne, hc6_ne, hc18_ne]; ring
  rw [hnorm, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination 6 * ((1 + q) * c2 ^ 2 * c6 ^ 2 * c18) * hpid

/-- Exact all-`q ∈ (0, 1)` strict negativity of `SB-738` `k2ModMFoldedO 3 2 q`. -/
theorem k2ModMFoldedO_3_2_neg_all_q {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1) : k2ModMFoldedO 3 2 q < 0 := by
  have hR := p3_k2_d2_all_q_neg (by exact_mod_cast hq0 : (0 : ℝ) < (q : ℝ)) (by exact_mod_cast hq1 : (q : ℝ) < 1)
  have hcast : ((k2ModMFoldedO 3 2 q : ℚ) : ℝ) = (q : ℝ) ^ 3 * (1 - (q : ℝ)) ^ 3 * evalPolyList core322 (q : ℝ) / d54Poly (q : ℝ) := by
    rw [k2ModMFoldedO_3_2_eq_core322_div_d54_all_q hq0 hq1]; push_cast; rw [d54PolyQ_cast, evalPolyList_ratCast]
  exact_mod_cast (hcast.symm ▸ hR)

/-! ## 3. Universal Toeplitz Negative-Binomial Positive-Convolution Reduction (`DE-0646(a)`-Scoped) -/

/-- Discrete negative-binomial probability mass `P(NB(r, 1 - q) = j)` (`δ_{j, 0}` at `r = 0`). -/
def pNegBinom (j r : ℕ) (q : ℝ) : ℝ :=
  if r = 0 then (if j = 0 then 1 else 0) else (Nat.choose (j + r - 1) j : ℝ) * (1 - q) ^ r * q ^ j

lemma pNegBinom_nonneg {j r : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ pNegBinom j r q := by
  unfold pNegBinom; split_ifs <;> try norm_num
  have : 0 ≤ 1 - q := by linarith
  positivity

/-- Strict positivity of `pNegBinom j r q` for all `r ≥ 1`, `j : ℕ`, and `q ∈ (0, 1)`. -/
theorem pNegBinom_pos {j r : ℕ} {q : ℝ} (hr : 1 ≤ r) (hq0 : 0 < q) (hq1 : q < 1) : 0 < pNegBinom j r q := by
  unfold pNegBinom; rw [ite_eq_right (by omega : r ≠ 0)]
  have hch : 0 < Nat.choose (j + r - 1) j := Nat.choose_pos (by omega)
  have h1mq : 0 < 1 - q := by linarith
  positivity

private lemma hockey_stick_choose (j m : ℕ) :
    ∑ i ∈ Finset.range (j + 1), Nat.choose (j - i + m) (j - i) = Nat.choose (j + m + 1) j := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Finset.sum_range_succ']; simp only [Nat.sub_zero, Nat.succ_sub_succ]
      rw [ih, show j + 1 + m + 1 = (j + m + 1) + 1 by omega, show j + 1 + m = j + m + 1 by omega,
          Nat.choose_succ_succ (j + m + 1) j, add_comm]

/-- Exact Toeplitz convolution identity: `Geom(1 - q) * NB(r - 1, 1 - q) = NB(r, 1 - q)` for all `r ≥ 1`. -/
theorem pNegBinom_conv_geom_eq_succ (j r : ℕ) (q : ℝ) (hr : 1 ≤ r) :
    ∑ i ∈ Finset.range (j + 1), (1 - q) * q ^ i * pNegBinom (j - i) (r - 1) q = pNegBinom j r q := by
  by_cases hr1 : r = 1
  · subst hr1
    have ht : ∀ i ∈ Finset.range (j + 1), (1 - q) * q ^ i * pNegBinom (j - i) 0 q =
        if i = j then (1 - q) * q ^ j else 0 := fun i hi => by
      have hle : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      unfold pNegBinom; by_cases hij : i = j
      · subst hij; simp
      · simp [hij, show j - i ≠ 0 by omega]
    rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq']; simp [pNegBinom]
  · set m := r - 2; rw [show r - 1 = m + 1 by omega, show r = m + 2 by omega]
    rw [Finset.sum_congr rfl fun i hi => show (1 - q) * q ^ i * pNegBinom (j - i) (m + 1) q =
          (Nat.choose (j - i + m) (j - i) : ℝ) * ((1 - q) ^ (m + 2) * q ^ j) by
          have hle : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          unfold pNegBinom; rw [ite_eq_right (by omega : m + 1 ≠ 0), show j - i + (m + 1) - 1 = j - i + m by omega]
          have hpow : q ^ i * q ^ (j - i) = q ^ j := by rw [← pow_add, Nat.add_sub_cancel' hle]
          rw [← hpow, pow_succ (1 - q) (m + 1)]; ring,
        ← Finset.sum_mul, ← Nat.cast_sum, hockey_stick_choose j m]
    unfold pNegBinom; rw [ite_eq_right (by omega : m + 2 ≠ 0), show j + (m + 2) - 1 = j + m + 1 by omega]; ring

/-- Exact finite-truncation negative-binomial partial-sum plus binomial tail complement equals `1`. -/
theorem pNegBinom_partial_sum_add_tail_eq_one (J r : ℕ) (q : ℝ) (hr : 1 ≤ r) :
    (∑ j ∈ Finset.range (J + 1), pNegBinom j r q) +
      ∑ m ∈ Finset.range r, (Nat.choose (J + r) m : ℝ) * (1 - q) ^ m * q ^ (J + r - m) = 1 := by
  induction J with
  | zero =>
      simp only [Finset.range_one, Finset.sum_singleton, zero_add]
      have hnb : pNegBinom 0 r q = (1 - q) ^ r := by unfold pNegBinom; rw [ite_eq_right (by omega : r ≠ 0)]; simp
      have hbin := add_pow (1 - q) q r
      rw [show (1 - q) + q = (1 : ℝ) by ring, one_pow, Finset.sum_range_succ] at hbin
      simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one] at hbin
      have hs : ∑ m ∈ Finset.range r, (Nat.choose r m : ℝ) * (1 - q) ^ m * q ^ (r - m) =
          ∑ m ∈ Finset.range r, (1 - q) ^ m * q ^ (r - m) * (Nat.choose r m : ℝ) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hnb, hs]; linarith
  | succ J ih =>
      rw [Finset.sum_range_succ, add_assoc]
      suffices hstep : pNegBinom (J + 1) r q +
          ∑ m ∈ Finset.range r, (Nat.choose (J + 1 + r) m : ℝ) * (1 - q) ^ m * q ^ (J + 1 + r - m) =
          ∑ m ∈ Finset.range r, (Nat.choose (J + r) m : ℝ) * (1 - q) ^ m * q ^ (J + r - m) by rw [hstep, ih]
      have hpas : ∀ m ∈ Finset.range r, (Nat.choose (J + 1 + r) m : ℝ) * (1 - q) ^ m * q ^ (J + 1 + r - m) =
          (Nat.choose (J + r) m : ℝ) * (1 - q) ^ m * q ^ (J + 1 + r - m) +
          (if m = 0 then 0 else (Nat.choose (J + r) (m - 1) : ℝ) * (1 - q) ^ m * q ^ (J + 1 + r - m)) := fun m _ => by
        cases m with
        | zero => simp
        | succ m =>
            rw [show J + 1 + r = (J + r) + 1 by omega, Nat.choose_succ_succ (J + r) m]
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add]; ring
      rw [Finset.sum_congr rfl hpas, Finset.sum_add_distrib]
      have hshift :
          ∑ m ∈ Finset.range r, (if m = 0 then 0 else (Nat.choose (J + r) (m - 1) : ℝ) * (1 - q) ^ m * q ^ (J + 1 + r - m)) +
            pNegBinom (J + 1) r q =
          ∑ m ∈ Finset.range r, (Nat.choose (J + r) m : ℝ) * (1 - q) ^ (m + 1) * q ^ (J + r - m) := by
        have hch : Nat.choose (J + 1 + r - 1) (J + 1) = Nat.choose (J + r) (r - 1) := by
          rw [show J + 1 + r - 1 = J + r by omega, ← Nat.choose_symm (by omega : J + 1 ≤ J + r), show J + r - (J + 1) = r - 1 by omega]
        have hnb : pNegBinom (J + 1) r q = (Nat.choose (J + r) (r - 1) : ℝ) * (1 - q) ^ r * q ^ (J + 1) := by
          unfold pNegBinom; rw [ite_eq_right (by omega : r ≠ 0), hch]
        have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
        rw [hnb]
        have hL : (∑ m ∈ Finset.range r, if m = 0 then 0 else (Nat.choose (J + r) (m - 1) : ℝ) * (1 - q) ^ m * q ^ (J + 1 + r - m)) =
            ∑ k ∈ Finset.range (r - 1), (Nat.choose (J + r) k : ℝ) * (1 - q) ^ (k + 1) * q ^ (J + r - k) := by
          conv_lhs => rw [hr_eq]
          rw [Finset.sum_range_succ']
          simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
          exact Finset.sum_congr rfl fun k _ => by rw [show J + 1 + (r - 1 + 1) - (k + 1) = J + r - k by omega, ← hr_eq]
        have hR : (∑ m ∈ Finset.range r, (Nat.choose (J + r) m : ℝ) * (1 - q) ^ (m + 1) * q ^ (J + r - m)) =
            (∑ k ∈ Finset.range (r - 1), (Nat.choose (J + r) k : ℝ) * (1 - q) ^ (k + 1) * q ^ (J + r - k)) +
            (Nat.choose (J + r) (r - 1) : ℝ) * (1 - q) ^ r * q ^ (J + 1) := by
          conv_lhs => rw [hr_eq]
          rw [Finset.sum_range_succ, show (r - 1) + 1 = r by omega, show J + r - (r - 1) = J + 1 by omega]
        rw [hL, hR]
      have hmerge :
          ∑ m ∈ Finset.range r, (Nat.choose (J + r) m : ℝ) * (1 - q) ^ m * q ^ (J + 1 + r - m) +
          ∑ m ∈ Finset.range r, (Nat.choose (J + r) m : ℝ) * (1 - q) ^ (m + 1) * q ^ (J + r - m) =
          ∑ m ∈ Finset.range r, (Nat.choose (J + r) m : ℝ) * (1 - q) ^ m * q ^ (J + r - m) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m hm => by
          have : m < r := Finset.mem_range.mp hm
          rw [show J + 1 + r - m = (J + r - m) + 1 by omega, pow_succ', pow_succ (1 - q) m]; ring
      linarith

/-- Summability of `j ↦ pNegBinom j r q * f j` under a uniform bound `∀ j, |f j| ≤ B`. -/
lemma summable_pNegBinom_mul {r : ℕ} {q B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (f : ℕ → ℝ) (hf : ∀ j, |f j| ≤ B) :
    Summable (fun j => pNegBinom j r q * f j) := by
  have hnb_sum : Summable (fun j => pNegBinom j r q) := by
    by_cases hr0 : r = 0
    · subst hr0; exact summable_of_ne_finset_zero (s := {0}) fun j hj => by simp [pNegBinom, show j ≠ 0 from by simpa using hj]
    · exact summable_of_sum_range_le (c := 1) (fun j => pNegBinom_nonneg hq0.le hq1.le) fun n => by
        cases n with
        | zero => simp
        | succ J =>
            have h := pNegBinom_partial_sum_add_tail_eq_one J r q (Nat.pos_of_ne_zero hr0)
            have ht : 0 ≤ ∑ m ∈ Finset.range r, (Nat.choose (J + r) m : ℝ) * (1 - q) ^ m * q ^ (J + r - m) :=
              Finset.sum_nonneg fun m _ => by
                have h1mq : 0 ≤ 1 - q := by linarith
                positivity
            linarith
  exact Summable.of_norm_bounded (g := fun j => pNegBinom j r q * B) (hnb_sum.mul_right B) fun j => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pNegBinom_nonneg hq0.le hq1.le)]
    exact mul_le_mul_of_nonneg_left (hf j) (pNegBinom_nonneg hq0.le hq1.le)

/-- **Universal Toeplitz negative-binomial reduction (`DE-0646(a)`-scoped):**
for any `ℓ_suf ≥ 1` and `q ∈ (0, 1)`, `∀ j, oAvg1 (sLo + j) ≤ 0` implies
`∑' j, pNegBinom j (ℓ_suf - 1) q * oAvg1 (sLo + j) ≤ 0`. Does NOT assert universal negativity of `oAvg1`. -/
theorem toeplitz_oAvg_ell_suf_nonpos_of_ell1_nonpos {ellSuf sLo : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (oAvg1 : ℕ → ℝ) (hnonpos : ∀ j : ℕ, oAvg1 (sLo + j) ≤ 0) :
    ∑' j : ℕ, pNegBinom j (ellSuf - 1) q * oAvg1 (sLo + j) ≤ 0 :=
  tsum_nonpos fun j => mul_nonpos_of_nonneg_of_nonpos (pNegBinom_nonneg hq0.le hq1.le) (hnonpos j)

/-- Exact `ℓ_suf = 2` Toeplitz shift recurrence under a uniform bound `∀ j, |oAvg1 (s + j)| ≤ B`:
`O_avg(2; s) = (1 - q) O_avg(1; s) + q O_avg(2; s + 1)`. -/
theorem toeplitz_oAvg_ell2_shift_recurrence {s : ℕ} {q B : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (oAvg1 : ℕ → ℝ) (hbnd : ∀ j : ℕ, |oAvg1 (s + j)| ≤ B) :
    (∑' j : ℕ, pNegBinom j 1 q * oAvg1 (s + j)) =
      (1 - q) * oAvg1 s + q * (∑' j : ℕ, pNegBinom j 1 q * oAvg1 (s + 1 + j)) := by
  have hs := summable_pNegBinom_mul (r := 1) hq0 hq1 (fun j => oAvg1 (s + j)) hbnd
  rw [hs.tsum_eq_zero_add, show pNegBinom 0 1 q * oAvg1 (s + 0) = (1 - q) * oAvg1 s by simp [pNegBinom]]
  congr 1; rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [show pNegBinom (j + 1) 1 q = q * pNegBinom j 1 q by unfold pNegBinom; simp [pow_succ']; ring,
      show s + (j + 1) = s + 1 + j by omega]; ring

/-! ## 4. Exact Concrete Witnesses: Wave 75/78 Spike `s_lo = 9` and `(2, 1, 3)` Core-39 Factorisation -/

/-- Wave 75/78 spike cancellation witness at `(k = 3, d = 2, s_lo = 9, q = 2/3)`:
`o_pre(8) > 0` is strictly cancelled by `o_pre(3..7) < 0`, yielding `g_pre(8) < 0` and `o_avg(1; 9) < 0`. -/
theorem spike_s9_k3_d2_q23_cancellation_witness :
    let q : ℚ := 2 / 3
    let op3 : ℚ := -226852921273080178808867964204931328407350143338216008564222668893614484384226942024134720253802982752 / 2286762253858953356331046961803386506562580180748293667771962602215665118347163940000237437258160669485
    let op4 : ℚ := -588152419951521675330087999193170894548433425925707343085172471345699083063719230269631974437893625376 / 6860286761576860068993140885410159519687740542244881003315887806646995355041491820000712311774482008455
    let op5 : ℚ := -2832229990947111864905626798511190824623539256981499898987994782406757817130646091314572431857455203584 / 61742580854191740620938267968691435677189664880203929029842990259822958195373426380006410805970338076095
    let op6 : ℚ := -108437707329181942202197306515081392373950930646471228105225252307478620684712695883346427739242636417024 / 5001149049189530990295999705464006289852362855296518251417282211045659613825247536780519275283597384163695
    let op7 : ℚ := -53879431468527701543425525467585239786932013838168609018668233586276061371282285389863975430946757395456 / 45010341442705778912663997349176056608671265697668664262755539899410936524427227831024673477552376457473255
    let op8 : ℚ := 5395915806444818185929452269275454218643811399267527221283864514796223063126896328770728724366989962190848 / 1215279218953056030641927928427753528434124173837053935094399577284095286159535151437666183893914164351777885
    let g8 : ℚ := q ^ 5 * op3 + q ^ 4 * op4 + q ^ 3 * op5 + q ^ 2 * op6 + q * op7 + op8
    0 < op8 ∧ g8 < 0 ∧ (1 - q) * g8 + q ^ 6 * op3 < 0 := by dsimp only; norm_num

/-- Degree-`24` positive common factor `(1 + q)^4 (1 + q^2 + q^4)^2 (1 + q^6 + q^{12}) = (1 + q)^3 D_18(q)`. -/
def factor24Poly : List ℤ :=
  let p1pq := onePlusPowPolyZ 1
  polyMulZ (polyMulZ (polyMulZ p1pq p1pq) (polyMulZ p1pq p1pq))
    (polyMulZ (polyMulZ cyc3Q2PolyZ cyc3Q2PolyZ) cyc3Q6PolyZ)

/-- Wave 78 unreduced degree-`39` `(2, 1, 3)` core polynomial `factor24Poly * core321`. -/
def core213Unreduced : List ℤ := polyMulZ factor24Poly core321

private lemma core213_length_eq : core213Unreduced.length = 40 := by decide

/-- Exact link showing Wave 78's `(2, 1, 3)` degree-`39` certificate equals `SB-739` `core321`
times the strictly positive degree-`24` factor `(1 + q)^3 d18Poly q`. -/
theorem cert_213_unreduced_core39_all_q_neg :
    core213Unreduced.length = 40 ∧
    (∀ q : ℝ, evalPolyList core213Unreduced q = (1 + q) ^ 3 * d18Poly q * evalPolyList core321 q) ∧
    (∀ {q : ℝ}, 0 < q → q < 1 → evalPolyList core213Unreduced q < 0) ∧
    (∀ {q : ℝ}, 0 < q → q < 1 →
      q ^ 3 * (1 - q) ^ 3 * evalPolyList core213Unreduced q / ((1 + q) ^ 3 * d18Poly q ^ 2) =
        q ^ 3 * (1 - q) ^ 3 * evalPolyList core321 q / d18Poly q) := by
  have heq : ∀ q : ℝ, evalPolyList core213Unreduced q = (1 + q) ^ 3 * d18Poly q * evalPolyList core321 q := fun q => by
    unfold core213Unreduced factor24Poly d18Poly
    simp only [evalPolyList_polyMulZ, eval_onePlusPowPolyZ, eval_cyc3Q2PolyZ, eval_cyc3Q6PolyZ]; ring
  refine ⟨core213_length_eq, heq, ?_, ?_⟩
  · intro q hq0 hq1; rw [heq q]
    exact mul_neg_of_pos_of_neg (mul_pos (pow_pos (by linarith) 3) (d18Poly_pos hq0 hq1)) (core321_neg_all_q hq0 hq1)
  · intro q hq0 hq1; rw [heq q]
    field_simp [(pow_pos (by linarith : 0 < 1 + q) 3).ne', (d18Poly_pos hq0 hq1).ne']

end

end CollatzAnalytic.SyracuseSB738AllQBridgeAndToeplitzEll1Base

/- APAF Bioinformatics | SyracuseSB738AllQBridgeAndToeplitzEll1Base.lean | Approved | 2026-12-29 -/
