/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovOdometerShellAndHenselOverlapBase

/-!
# Affine Carry-Rotation Disintegration & `1^L` Kakutani Pole No-Go (`SB #686`)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub imports)
formalisation of the `SB #686` Side-A blueprint (`DE-0515`):

1. `affine_carry_rotation_disintegration`: exact affine disintegration for
   `X_{L+d} = X_L + p^L 2^{-S_L} X'_d (mod p^{L+d})`.
2. `kakutani_pole_word_carry_eq`: exact `1^L` pole carry identity
   `X_L(1^L) ≡ -(p - 2)^{-1} + p^L ((p - 2)^{-1} 2^{-L}) (mod p^{L+d})`,
   canonical decomposition `X_L(1^L) = u_L^* + p^L c_L^*`, and rotation cancellation.
3. `kakutani_pole_unit_prob_and_e2_nogo` & `kakutani_pole_cond_law_nogo`:
   atom mass `w ∈ (0, 1]` at `(c*, r*)` forces `P(unit) ≤ 1 - w` when `p ∣ (y - c*)`
   and `E_2(Z | unit) ≥ w^2 φ(p^d)` when `p ∤ (y - c*)`, plus `p = 3, 5` witnesses.
-/

namespace CollatzAnalytic.KrasikovAffineCarryRotationAndPoleNoGoCore

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovOdometerShellAndHenselOverlapBase

/-! ## 1. Modular Helpers, Totient & Geometric Word Law -/

private lemma eq_of_modEq_lt {m a b : ℕ} (hm : 0 < m) (ha : a < m) (hb : b < m)
    (h : (a : ℤ) ≡ (b : ℤ) [ZMOD (m : ℤ)]) : a = b := by
  rcases Int.modEq_iff_dvd.mp h with ⟨q, hq⟩
  have hlt : |(b : ℤ) - (a : ℤ)| < (m : ℤ) := by rw [abs_lt]; constructor <;> omega
  have hq0 : q = 0 := by
    by_contra hne; have := Int.one_le_abs hne
    rw [hq, abs_mul, abs_of_pos (by exact_mod_cast hm : (0 : ℤ) < m)] at hlt; nlinarith
  subst hq0; omega

private lemma modEq_finset_sum {ι : Type*} (s : Finset ι) {m : ℤ} {f g : ι → ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) : ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD m] := by
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma one_mem_coprimeModP {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : (1 : ℕ) ∈ coprimeModP p k :=
  coprimeModP_mem_iff.mpr ⟨Nat.one_lt_pow (by omega : k ≠ 0) hp.one_lt,
    by rw [Nat.mod_eq_of_lt hp.one_lt]; exact one_ne_zero⟩

private lemma modEq_cancel_two_pow {p k s : ℕ} {a b : ℤ} (hp_odd : p % 2 = 1)
    (h : (2 : ℤ) ^ s * a ≡ (2 : ℤ) ^ s * b [ZMOD (p : ℤ) ^ k]) : a ≡ b [ZMOD (p : ℤ) ^ k] := by
  rcases Int.modEq_iff_dvd.mp h with ⟨q, hq⟩
  have hcop : IsCoprime ((p : ℤ) ^ k) ((2 : ℤ) ^ s) := by
    simpa only [Nat.cast_pow] using coprime_p_pow_two_pow (p := p) (a := k) (b := s) hp_odd
  exact Int.modEq_iff_dvd.mpr (hcop.dvd_of_dvd_mul_left ⟨q, by linarith⟩)

private lemma nat_cast_mod_modEq_pow (n p k : ℕ) : ((n % p ^ k : ℕ) : ℤ) ≡ (n : ℤ) [ZMOD (p : ℤ) ^ k] := by
  simpa only [Nat.cast_pow] using Int.natCast_modEq_iff.mpr (Nat.mod_modEq n (p ^ k))

private lemma div2PowP_mul_modEq_pow {p k j r : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hr : r ∈ coprimeModP p k) : (2 : ℤ) ^ j * (div2PowP p k j r : ℤ) ≡ (r : ℤ) [ZMOD (p : ℤ) ^ k] := by
  simpa only [Nat.cast_pow] using div2PowP_modEq_mul_two_pow hp hp_odd (j := j) hr

private lemma div2PowP_modEq_lower {p M N s r : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hMN : M ≤ N) (hrM : r ∈ coprimeModP p M) (hrN : r ∈ coprimeModP p N) :
    (div2PowP p N s r : ℤ) ≡ (div2PowP p M s r : ℤ) [ZMOD (p : ℤ) ^ M] :=
  modEq_cancel_two_pow hp_odd
    (((div2PowP_mul_modEq_pow hp hp_odd hrN).of_dvd (pow_dvd_pow (p : ℤ) hMN)).trans
      (div2PowP_mul_modEq_pow hp hp_odd hrM).symm)

def totientPPow (p M : ℕ) : ℕ := (p - 1) * p ^ (M - 1)
lemma totientPPow_pos {p M : ℕ} (hp : p.Prime) : 0 < totientPPow p M := mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos _)
lemma totientPPow_eq_totient {p M : ℕ} (hp : p.Prime) (hM : 1 ≤ M) : totientPPow p M = Nat.totient (p ^ M) := by
  unfold totientPPow; rw [Nat.totient_prime_pow hp (by omega : 0 < M), mul_comm]
lemma totientPPow_eq_card_coprimeModP {p M : ℕ} (hp : p.Prime) (hM : 1 ≤ M) : totientPPow p M = (coprimeModP p M).card := by
  rw [totientPPow_eq_totient hp hM, Nat.totient_eq_card_coprime]
  congr 1; ext u; simp only [coprimeModP_mem_iff, Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun _ => ?_
  rw [Nat.coprime_pow_left_iff (by omega : 0 < M), hp.coprime_iff_not_dvd]
  exact ⟨fun hnd hz => hnd (Nat.dvd_of_mod_eq_zero hz), fun hne hd => hne (Nat.mod_eq_zero_of_dvd hd)⟩
lemma totientPPow_add_real {p L d : ℕ} (hp : p.Prime) (hL : 1 ≤ L) (hd : 1 ≤ d) :
    (totientPPow p (L + d) : ℝ) = (totientPPow p L : ℝ) * ((p : ℝ) / ((p : ℝ) - 1)) * (totientPPow p d : ℝ) := by
  have hsub_ne : (p : ℝ) - 1 ≠ 0 := (sub_pos.mpr (by exact_mod_cast hp.one_lt : (1 : ℝ) < p)).ne'
  have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  unfold totientPPow; rw [show L + d - 1 = (L - 1) + (d - 1) + 1 by omega]
  push_cast [hsub]; rw [pow_succ, pow_add]; field_simp [hsub_ne]
lemma two_pow_mod_totientPPow_modEq {p d s : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hd : 1 ≤ d) :
    (2 : ℤ) ^ s ≡ (2 : ℤ) ^ (s % totientPPow p d) [ZMOD (p : ℤ) ^ d] := by
  have hcop : Nat.Coprime 2 (p ^ d) := (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by have := Nat.mod_eq_zero_of_dvd h; omega).pow_right d
  have heuler : (2 : ℤ) ^ (totientPPow p d) ≡ 1 [ZMOD (p : ℤ) ^ d] := by
    rw [totientPPow_eq_totient hp hd]; simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using Int.natCast_modEq_iff.mpr (Nat.ModEq.pow_totient hcop)
  have hpow : (2 : ℤ) ^ (totientPPow p d * (s / totientPPow p d)) ≡ 1 [ZMOD (p : ℤ) ^ d] := by
    rw [pow_mul]; simpa only [one_pow] using heuler.pow (s / totientPPow p d)
  conv_lhs => rw [← Nat.div_add_mod s (totientPPow p d)]
  rw [pow_add]; simpa only [one_mul] using hpow.mul_right ((2 : ℤ) ^ (s % totientPPow p d))

def geomStepWeight (q : ℝ) (k : ℕ) : ℝ := (1 - q) * q ^ k
def wordProb (q : ℝ) {M : ℕ} (v : Fin M → ℕ) : ℝ := ∏ j : Fin M, geomStepWeight q (v j)
def wordSum {M : ℕ} (v : Fin M → ℕ) : ℕ := ∑ j : Fin M, (v j + 1)
def prefSum {M : ℕ} (v : Fin M → ℕ) (j : ℕ) : ℕ := ∑ i : Fin M, if i.val ≤ j then v i + 1 else 0
def rotZ (p d y c r : ℕ) : ℕ := (((2 : ℤ) ^ r * ((y : ℤ) - (c : ℤ))).emod ((p : ℤ) ^ d)).toNat

def finAddSplitEquiv (L d : ℕ) : (Fin (L + d) → ℕ) ≃ (Fin L → ℕ) × (Fin d → ℕ) where
  toFun v := (fun i => v (Fin.castAdd d i), fun j => v (Fin.natAdd L j))
  invFun pr := Fin.append pr.1 pr.2
  left_inv v := funext fun k => Fin.addCases
    (fun _ => by simp [Fin.append_left]) (fun _ => by simp [Fin.append_right]) k
  right_inv _ := Prod.ext (funext fun _ => by simp [Fin.append_left])
    (funext fun _ => by simp [Fin.append_right])

lemma wordProb_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {M : ℕ} (v : Fin M → ℕ) : 0 ≤ wordProb q v :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (sub_nonneg.mpr hq1) (pow_nonneg hq0 _)
lemma wordProb_append (q : ℝ) {L d : ℕ} (vL : Fin L → ℕ) (vd : Fin d → ℕ) :
    wordProb q (Fin.append vL vd) = wordProb q vL * wordProb q vd := by
  unfold wordProb; rw [Fin.prod_univ_add]; congr 1
  · exact Finset.prod_congr rfl fun _ _ => by simp [Fin.append_left]
  · exact Finset.prod_congr rfl fun _ _ => by simp [Fin.append_right]
lemma hasSum_wordProb {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : ∀ M : ℕ, HasSum (wordProb q (M := M)) 1
  | 0 => by
      have hfn : wordProb q (M := 0) = fun v => if v = Fin.elim0 then (1 : ℝ) else 0 := funext fun v => by simp [wordProb, Subsingleton.elim v Fin.elim0]
      rw [hfn]; exact hasSum_ite_eq Fin.elim0 1
  | M + 1 => by
      have ih := hasSum_wordProb hq0 hq1 M
      have hg0 : HasSum (geomStepWeight q) 1 := by
        have h := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (1 - q)
        rwa [mul_inv_cancel₀ (sub_pos.mpr hq1).ne'] at h
      let e : (Fin 1 → ℕ) ≃ ℕ := { toFun := fun v => v 0, invFun := fun n _ => n, left_inv := fun v => funext fun i => by fin_cases i; rfl, right_inv := fun _ => rfl }
      have hg1 : HasSum (wordProb q (M := 1)) 1 := by
        have h := e.hasSum_iff.mpr hg0; rwa [show geomStepWeight q ∘ e = wordProb q (M := 1) from funext fun v => by simp [e, wordProb]] at h
      have hsn : Summable (fun pr : (Fin M → ℕ) × (Fin 1 → ℕ) => wordProb q pr.1 * wordProb q pr.2) :=
        Summable.mul_of_nonneg ih.summable hg1.summable (wordProb_nonneg hq0 hq1.le) (wordProb_nonneg hq0 hq1.le)
      have hmul : HasSum (fun pr : (Fin M → ℕ) × (Fin 1 → ℕ) => wordProb q pr.1 * wordProb q pr.2) 1 := by
        have ht : (∑' pr : (Fin M → ℕ) × (Fin 1 → ℕ), wordProb q pr.1 * wordProb q pr.2) = 1 := by
          rw [← Summable.tsum_mul_tsum ih.summable hg1.summable hsn, ih.tsum_eq, hg1.tsum_eq, mul_one]
        exact ht ▸ hsn.hasSum
      have hcomp := (finAddSplitEquiv M 1).hasSum_iff.mpr hmul
      rwa [show ((fun pr : (Fin M → ℕ) × (Fin 1 → ℕ) => wordProb q pr.1 * wordProb q pr.2) ∘ finAddSplitEquiv M 1) = wordProb q from
        funext fun v => by change wordProb q (finAddSplitEquiv M 1 v).1 * wordProb q (finAddSplitEquiv M 1 v).2 = _
                           rw [← wordProb_append q, show Fin.append (finAddSplitEquiv M 1 v).1 (finAddSplitEquiv M 1 v).2 = v from (finAddSplitEquiv M 1).left_inv v]] at hcomp
lemma summable_wordProb_ite {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {M : ℕ} (P : (Fin M → ℕ) → Prop) [DecidablePred P] :
    Summable (fun v : Fin M → ℕ => if P v then wordProb q v else 0) :=
  Summable.of_nonneg_of_le (fun v => by split_ifs; exact wordProb_nonneg hq0 hq1.le v; exact le_rfl)
    (fun v => by split_ifs; exact le_rfl; exact wordProb_nonneg hq0 hq1.le v) (hasSum_wordProb hq0 hq1 M).summable

private lemma rotZ_spec {p d y c r : ℕ} (hp : p.Prime) :
    rotZ p d y c r < p ^ d ∧ (rotZ p d y c r : ℤ) ≡ (2 : ℤ) ^ r * ((y : ℤ) - (c : ℤ)) [ZMOD (p : ℤ) ^ d] := by
  have hpd : (0 : ℤ) < (p : ℤ) ^ d := pow_pos (by exact_mod_cast hp.pos) d
  have hc : (rotZ p d y c r : ℤ) = ((2 : ℤ) ^ r * ((y : ℤ) - (c : ℤ))).emod ((p : ℤ) ^ d) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpd.ne')
  exact ⟨by exact_mod_cast (by rw [hc]; exact Int.emod_lt_of_pos _ hpd : (rotZ p d y c r : ℤ) < (p ^ d : ℕ)),
    by rw [hc]; exact Int.mod_modEq _ _⟩

/-! ## 2. Syracuse Prefix Map & Exact Affine Carry-Rotation Disintegration -/

def syrPrefixVal (p M k : ℕ) (v : Fin k → ℕ) : ℕ :=
  (∑ j : Fin k, p ^ j.val * div2PowP p M (prefSum v j.val) 1) % p ^ M
def syrProb (p : ℕ) (q : ℝ) (M x : ℕ) : ℝ :=
  ∑' v : Fin M → ℕ, if syrPrefixVal p M M v = x then wordProb q v else 0
def syrDensity (p : ℕ) (q : ℝ) (M x : ℕ) : ℝ := (totientPPow p M : ℝ) * syrProb p q M x
def syrJointProbAt (p : ℕ) (q : ℝ) (L d u₀ c r : ℕ) : ℝ :=
  ∑' v : Fin L → ℕ, if syrPrefixVal p (L + d) L v = u₀ + p ^ L * c ∧ wordSum v % totientPPow p d = r
    then wordProb q v else 0
def carryQuot (p L d : ℕ) (v : Fin L → ℕ) : ℕ := syrPrefixVal p (L + d) L v / p ^ L

lemma syrPrefixVal_lt_pow {p M k : ℕ} (hp : p.Prime) (v : Fin k → ℕ) : syrPrefixVal p M k v < p ^ M := Nat.mod_lt _ (pow_pos hp.pos M)
lemma syrPrefixVal_modEq_sum {p M k : ℕ} (v : Fin k → ℕ) :
    (syrPrefixVal p M k v : ℤ) ≡ ∑ j : Fin k, (p : ℤ) ^ j.val * (div2PowP p M (prefSum v j.val) 1 : ℤ) [ZMOD (p : ℤ) ^ M] := by
  unfold syrPrefixVal; simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using
    nat_cast_mod_modEq_pow (∑ j : Fin k, p ^ j.val * div2PowP p M (prefSum v j.val) 1) p M
lemma syrPrefixVal_mem_coprimeModP {p M k : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 1 ≤ M) (hk : 1 ≤ k) (v : Fin k → ℕ) :
    syrPrefixVal p M k v ∈ coprimeModP p M := by
  refine coprimeModP_mem_iff.mpr ⟨syrPrefixVal_lt_pow hp v, fun hmod0 => ?_⟩
  have hpd : (p : ℤ) ∣ (p : ℤ) ^ M := dvd_pow_self _ (by omega : M ≠ 0)
  have hm := (syrPrefixVal_modEq_sum (p := p) (M := M) v).of_dvd hpd
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Fin.sum_univ_succ] at hm; simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ] at hm
  rcases Finset.dvd_sum (s := (Finset.univ : Finset (Fin k'))) (fun j _ => dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero j.val)) _) with ⟨b, hb⟩
  rcases (show (p : ℤ) ∣ (syrPrefixVal p M (k' + 1) v : ℤ) by exact_mod_cast Nat.dvd_of_mod_eq_zero hmod0) with ⟨a, ha⟩
  rcases Int.modEq_iff_dvd.mp hm with ⟨q, hq⟩
  rcases Int.modEq_iff_dvd.mp ((div2PowP_mul_modEq_pow hp hp_odd (j := prefSum v 0) (one_mem_coprimeModP hp hM)).of_dvd hpd) with ⟨q', hq'⟩
  have h0 : (div2PowP p M (prefSum v 0) 1 : ℤ) = (p : ℤ) * (a + q - b) := by linarith [ha, hq, (hb : ∑ x : Fin k', _ = _)]
  have := Int.le_of_dvd one_pos (⟨(2 : ℤ) ^ prefSum v 0 * (a + q - b) + q', by rw [Nat.cast_one, h0] at hq'; linarith⟩ : (p : ℤ) ∣ 1)
  have := hp.two_le; omega
lemma syrPrefixVal_mod_pow {p L d : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hL : 1 ≤ L) (v : Fin L → ℕ) :
    syrPrefixVal p (L + d) L v % p ^ L = syrPrefixVal p L L v :=
  eq_of_modEq_lt (pow_pos hp.pos L) (Nat.mod_lt _ (pow_pos hp.pos L)) (syrPrefixVal_lt_pow hp v)
    ((nat_cast_mod_modEq_pow _ p L).trans (((syrPrefixVal_modEq_sum (p := p) (M := L + d) v).of_dvd (pow_dvd_pow (p : ℤ) (Nat.le_add_right L d))).trans
      ((modEq_finset_sum Finset.univ fun (j : Fin L) _ => (div2PowP_modEq_lower hp hp_odd (Nat.le_add_right L d)
        (one_mem_coprimeModP hp hL) (one_mem_coprimeModP hp (by omega)) (s := prefSum v j.val)).mul_left ((p : ℤ) ^ j.val)).trans
        (syrPrefixVal_modEq_sum (p := p) (M := L) v).symm)))
lemma syrPrefixVal_split_eq {p L d : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hL : 1 ≤ L) (v : Fin L → ℕ) :
    syrPrefixVal p (L + d) L v = syrPrefixVal p L L v + p ^ L * carryQuot p L d v := by
  unfold carryQuot; have h := Nat.mod_add_div (syrPrefixVal p (L + d) L v) (p ^ L); rw [syrPrefixVal_mod_pow hp hp_odd hL v] at h; exact h.symm
lemma carryQuot_lt {p L d : ℕ} (hp : p.Prime) (v : Fin L → ℕ) : carryQuot p L d v < p ^ d :=
  (Nat.div_lt_iff_lt_mul (pow_pos hp.pos L)).mpr (by rw [← pow_add, Nat.add_comm d L]; exact syrPrefixVal_lt_pow hp v)

private lemma prefSum_append_left {L d : ℕ} (vL : Fin L → ℕ) (vd : Fin d → ℕ) (i : Fin L) :
    prefSum (Fin.append vL vd) i.val = prefSum vL i.val := by
  unfold prefSum; rw [Fin.sum_univ_add]
  have h2 : ∑ j : Fin d, (if (Fin.natAdd L j).val ≤ i.val
      then Fin.append vL vd (Fin.natAdd L j) + 1 else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      simp only [Fin.val_natAdd, show ¬ (L + j.val ≤ i.val) by have := i.isLt; omega, ↓reduceIte]
  rw [h2, add_zero]; exact Finset.sum_congr rfl fun _ _ => by simp [Fin.append_left]

private lemma prefSum_append_right {L d : ℕ} (vL : Fin L → ℕ) (vd : Fin d → ℕ) (j : Fin d) :
    prefSum (Fin.append vL vd) (L + j.val) = wordSum vL + prefSum vd j.val := by
  unfold prefSum wordSum; rw [Fin.sum_univ_add]; congr 1
  · exact Finset.sum_congr rfl fun k _ => by simp [Fin.append_left, show k.val ≤ L + j.val by have := k.isLt; omega]
  · exact Finset.sum_congr rfl fun _ _ => by simp [Fin.append_right]

/-- Exact affine carry-rotation congruence for concatenated words `Fin.append vL vd`. -/
theorem syrPrefixVal_append_modEq {p L d : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hL : 1 ≤ L) (hd : 1 ≤ d) (vL : Fin L → ℕ) (vd : Fin d → ℕ) :
    (syrPrefixVal p (L + d) (L + d) (Fin.append vL vd) : ℤ) ≡
      (syrPrefixVal p (L + d) L vL : ℤ) +
        (p : ℤ) ^ L * (div2PowP p d (wordSum vL % totientPPow p d) (syrPrefixVal p d d vd) : ℤ)
      [ZMOD (p : ℤ) ^ (L + d)] := by
  set SL := wordSum vL; set r := SL % totientPPow p d
  have h1d := one_mem_coprimeModP hp hd; have h1LD := one_mem_coprimeModP hp (by omega : 1 ≤ L + d)
  have hxd_mem := syrPrefixVal_mem_coprimeModP hp hp_odd hd hd vd
  have hterm : ∀ j : Fin d, (2 : ℤ) ^ SL * (div2PowP p (L + d) (SL + prefSum vd j.val) 1 : ℤ) ≡
      (div2PowP p d (prefSum vd j.val) 1 : ℤ) [ZMOD (p : ℤ) ^ d] := fun j =>
    modEq_cancel_two_pow hp_odd (s := prefSum vd j.val) (by
      have h1 := ((div2PowP_modEq_lower hp hp_odd (Nat.le_add_left d L) h1d h1LD
        (s := SL + prefSum vd j.val)).mul_left ((2 : ℤ) ^ SL)).mul_left ((2 : ℤ) ^ prefSum vd j.val)
      rw [show (2 : ℤ) ^ prefSum vd j.val * ((2 : ℤ) ^ SL * (div2PowP p d (SL + prefSum vd j.val) 1 : ℤ)) =
          (2 : ℤ) ^ (SL + prefSum vd j.val) * (div2PowP p d (SL + prefSum vd j.val) 1 : ℤ) by rw [pow_add]; ring] at h1
      exact h1.trans ((div2PowP_mul_modEq_pow hp hp_odd (j := SL + prefSum vd j.val) h1d).trans
        (div2PowP_mul_modEq_pow hp hp_odd (j := prefSum vd j.val) h1d).symm))
  have h2S : (2 : ℤ) ^ SL * ∑ j : Fin d, (p : ℤ) ^ j.val * (div2PowP p (L + d) (SL + prefSum vd j.val) 1 : ℤ) ≡
      (syrPrefixVal p d d vd : ℤ) [ZMOD (p : ℤ) ^ d] := by
    rw [Finset.mul_sum]; refine (modEq_finset_sum Finset.univ fun j _ => ?_).trans
      (syrPrefixVal_modEq_sum (p := p) (M := d) vd).symm
    rw [show (2 : ℤ) ^ SL * ((p : ℤ) ^ j.val * (div2PowP p (L + d) (SL + prefSum vd j.val) 1 : ℤ)) =
        (p : ℤ) ^ j.val * ((2 : ℤ) ^ SL * (div2PowP p (L + d) (SL + prefSum vd j.val) 1 : ℤ)) by ring]
    exact (hterm j).mul_left ((p : ℤ) ^ j.val)
  have htail := modEq_cancel_two_pow hp_odd (s := SL)
    (h2S.trans (((two_pow_mod_totientPPow_modEq hp hp_odd hd (s := SL)).mul_right _).trans
      (div2PowP_mul_modEq_pow hp hp_odd (j := r) hxd_mem)).symm)
  have hbase := syrPrefixVal_modEq_sum (p := p) (M := L + d) (Fin.append vL vd)
  rw [Fin.sum_univ_add,
    show ∑ i : Fin L, (p : ℤ) ^ (Fin.castAdd d i).val *
      (div2PowP p (L + d) (prefSum (Fin.append vL vd) (Fin.castAdd d i).val) 1 : ℤ) =
      ∑ i : Fin L, (p : ℤ) ^ i.val * (div2PowP p (L + d) (prefSum vL i.val) 1 : ℤ) from
      Finset.sum_congr rfl fun _ _ => by simp [prefSum_append_left],
    show ∑ j : Fin d, (p : ℤ) ^ (Fin.natAdd L j).val *
      (div2PowP p (L + d) (prefSum (Fin.append vL vd) (Fin.natAdd L j).val) 1 : ℤ) =
      (p : ℤ) ^ L * ∑ j : Fin d, (p : ℤ) ^ j.val * (div2PowP p (L + d) (SL + prefSum vd j.val) 1 : ℤ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [prefSum_append_right, SL, pow_add]; ring] at hbase
  rcases Int.modEq_iff_dvd.mp htail with ⟨q, hq⟩
  exact hbase.trans ((syrPrefixVal_modEq_sum (p := p) (M := L + d) vL).symm.add
    (Int.modEq_iff_dvd.mpr ⟨q, by rw [pow_add]; linear_combination (p : ℤ) ^ L * hq⟩))

lemma syrPrefixVal_append_eq_iff {p L d u₀ y : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hL : 1 ≤ L) (hd : 1 ≤ d) (hu₀ : u₀ ∈ coprimeModP p L) (hy : y < p ^ d) (vL : Fin L → ℕ) (vd : Fin d → ℕ) :
    syrPrefixVal p (L + d) (L + d) (Fin.append vL vd) = u₀ + p ^ L * y ↔
      syrPrefixVal p L L vL = u₀ ∧ ¬ ((p : ℤ) ∣ ((y : ℤ) - (carryQuot p L d vL : ℤ))) ∧
      syrPrefixVal p d d vd = rotZ p d y (carryQuot p L d vL) (wordSum vL % totientPPow p d) := by
  set c := carryQuot p L d vL; set r := wordSum vL % totientPPow p d
  have hu₀_lt := (coprimeModP_mem_iff.mp hu₀).1
  have htarget_lt : u₀ + p ^ L * y < p ^ (L + d) := by
    calc u₀ + p ^ L * y < p ^ L * (y + 1) := by linarith
      _ ≤ p ^ L * p ^ d := Nat.mul_le_mul_left _ hy
      _ = p ^ (L + d) := (pow_add p L d).symm
  have hmod := syrPrefixVal_append_modEq hp hp_odd hL hd vL vd
  rw [syrPrefixVal_split_eq hp hp_odd hL vL] at hmod
  have hxd_mem := syrPrefixVal_mem_coprimeModP hp hp_odd hd hd vd
  obtain ⟨hz_lt, hz_mod⟩ := rotZ_spec (p := p) (d := d) (y := y) (c := c) (r := r) hp
  constructor
  · intro heq; rw [heq] at hmod
    have hmL : (syrPrefixVal p L L vL : ℤ) ≡ (u₀ : ℤ) [ZMOD (p : ℤ) ^ L] := by
      rcases Int.modEq_iff_dvd.mp (hmod.of_dvd (pow_dvd_pow (p : ℤ) (Nat.le_add_right L d))) with ⟨q, hq⟩
      exact Int.modEq_iff_dvd.mpr
        ⟨-q + (c : ℤ) + (div2PowP p d r (syrPrefixVal p d d vd) : ℤ) - (y : ℤ), by push_cast at hq; linarith⟩
    have hu_eq := eq_of_modEq_lt (pow_pos hp.pos L) (syrPrefixVal_lt_pow hp vL) hu₀_lt
      (by simpa only [Nat.cast_pow] using hmL)
    have hmd : (div2PowP p d r (syrPrefixVal p d d vd) : ℤ) ≡ (y : ℤ) - (c : ℤ) [ZMOD (p : ℤ) ^ d] := by
      rw [hu_eq] at hmod; rcases Int.modEq_iff_dvd.mp hmod with ⟨q, hq⟩; rw [pow_add] at hq
      exact Int.modEq_iff_dvd.mpr ⟨-q,
        mul_left_cancel₀ (pow_ne_zero L (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)) (by push_cast at hq; linarith)⟩
    have hxd_mod := ((div2PowP_mul_modEq_pow hp hp_odd (j := r) hxd_mem).symm.trans
      (hmd.mul_left ((2 : ℤ) ^ r))).trans hz_mod.symm
    have hxd_eq := eq_of_modEq_lt (pow_pos hp.pos d) (syrPrefixVal_lt_pow hp vd) hz_lt
      (by simpa only [Nat.cast_pow] using hxd_mod)
    have hndvd : ¬ ((p : ℤ) ∣ ((y : ℤ) - (c : ℤ))) := fun ⟨t, ht⟩ => by
      rcases Int.modEq_iff_dvd.mp ((hxd_mod.trans hz_mod).of_dvd
        (dvd_pow_self (p : ℤ) (by omega : d ≠ 0))) with ⟨q, hq⟩
      have hpx' : (p : ℤ) ∣ (syrPrefixVal p d d vd : ℤ) := ⟨(2 : ℤ) ^ r * t - q, by rw [ht] at hq; linarith⟩
      exact (coprimeModP_mem_iff.mp hxd_mem).2 (Nat.mod_eq_zero_of_dvd (by exact_mod_cast hpx'))
    exact ⟨hu_eq, hndvd, hxd_eq⟩
  · rintro ⟨hu_eq, _, hxd_eq⟩
    rcases Int.modEq_iff_dvd.mp (modEq_cancel_two_pow hp_odd (s := r)
      ((div2PowP_mul_modEq_pow hp hp_odd (j := r) hxd_mem).trans (by rw [hxd_eq]; exact hz_mod))) with ⟨t, ht⟩
    exact eq_of_modEq_lt (pow_pos hp.pos (L + d)) (syrPrefixVal_lt_pow hp _) htarget_lt
      (by simpa only [Nat.cast_pow] using hmod.trans (by
        rw [hu_eq]; exact Int.modEq_iff_dvd.mpr ⟨t, by push_cast; rw [pow_add]; linear_combination (p : ℤ) ^ L * ht⟩))

/-- Exact marginal recovery: `∑_{c, r} syrJointProbAt p q L d u₀ c r = syrProb p q L u₀`. -/
theorem syrJointProbAt_marginal_eq {p L d u₀ : ℕ} {q : ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hL : 1 ≤ L) (hq0 : 0 ≤ q) (hq1 : q < 1) (hu₀ : u₀ < p ^ L) :
    ∑ c ∈ Finset.range (p ^ d), ∑ r ∈ Finset.range (totientPPow p d), syrJointProbAt p q L d u₀ c r =
      syrProb p q L u₀ := by
  have hsum_r : ∀ c ∈ Finset.range (p ^ d),
      ∑ r ∈ Finset.range (totientPPow p d), syrJointProbAt p q L d u₀ c r =
      ∑' v : Fin L → ℕ, if syrPrefixVal p (L + d) L v = u₀ + p ^ L * c then wordProb q v else 0 := fun c _ => by
    unfold syrJointProbAt
    rw [← Summable.tsum_finsetSum (s := Finset.range (totientPPow p d)) fun r _ =>
      summable_wordProb_ite hq0 hq1 (fun v => syrPrefixVal p (L + d) L v = u₀ + p ^ L * c ∧
        wordSum v % totientPPow p d = r)]
    refine tsum_congr fun v => ?_
    have hr := Nat.mod_lt (wordSum v) (totientPPow_pos (M := d) hp)
    by_cases h1 : syrPrefixVal p (L + d) L v = u₀ + p ^ L * c <;> simp [h1, Finset.mem_range.mpr hr]
  rw [Finset.sum_congr rfl hsum_r]; unfold syrProb
  rw [← Summable.tsum_finsetSum (s := Finset.range (p ^ d)) fun c _ =>
    summable_wordProb_ite hq0 hq1 (fun v => syrPrefixVal p (L + d) L v = u₀ + p ^ L * c)]
  refine tsum_congr fun v => ?_
  have hsp := syrPrefixVal_split_eq hp hp_odd hL v (d := d); have hclt := carryQuot_lt hp v (L := L) (d := d)
  by_cases h1 : syrPrefixVal p L L v = u₀
  · have hu : ∀ c, syrPrefixVal p (L + d) L v = u₀ + p ^ L * c ↔ c = carryQuot p L d v :=
      fun c => by rw [hsp, h1]; exact ⟨fun h => Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos L) (by omega), fun h => by rw [h]⟩
    simp [h1, hu, Finset.mem_range.mpr hclt]
  · rw [ite_eq_right h1]; exact Finset.sum_eq_zero fun c _ => ite_eq_right fun heq => h1 (by
      have := congrArg (· % p ^ L) heq
      rwa [syrPrefixVal_mod_pow hp hp_odd hL v, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu₀] at this)

private lemma syrProb_inner_sum_eq {p L d u₀ y : ℕ} {q : ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hL : 1 ≤ L) (hu₀_lt : u₀ < p ^ L) (vL : Fin L → ℕ) :
    (if syrPrefixVal p L L vL = u₀ then wordProb q vL else 0) *
      (if ¬ ((p : ℤ) ∣ ((y : ℤ) - (carryQuot p L d vL : ℤ)))
       then syrProb p q d (rotZ p d y (carryQuot p L d vL) (wordSum vL % totientPPow p d)) else 0) =
    ∑ c ∈ Finset.range (p ^ d), ∑ r ∈ Finset.range (totientPPow p d),
      (if syrPrefixVal p (L + d) L vL = u₀ + p ^ L * c ∧ wordSum vL % totientPPow p d = r
       then wordProb q vL else 0) *
      (if ¬ ((p : ℤ) ∣ ((y : ℤ) - (c : ℤ))) then syrProb p q d (rotZ p d y c r) else 0) := by
  have hsp := syrPrefixVal_split_eq hp hp_odd hL vL (d := d)
  have hclt := carryQuot_lt hp vL (L := L) (d := d)
  have hrlt := Nat.mod_lt (wordSum vL) (totientPPow_pos (M := d) hp)
  by_cases h1 : syrPrefixVal p L L vL = u₀
  · have hu : ∀ c, syrPrefixVal p (L + d) L vL = u₀ + p ^ L * c ↔ c = carryQuot p L d vL :=
      fun c => by rw [hsp, h1]; exact ⟨fun h => Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos L) (by omega), fun h => by rw [h]⟩
    rw [Finset.sum_eq_single (carryQuot p L d vL)
        (fun c _ hc => Finset.sum_eq_zero fun _ _ => by rw [ite_eq_right (fun h => hc ((hu c).mp h.1)), zero_mul])
        (fun hc => absurd (Finset.mem_range.mpr hclt) hc),
        Finset.sum_eq_single (wordSum vL % totientPPow p d)
        (fun _ _ hr => by rw [ite_eq_right (fun h => hr h.2.symm), zero_mul])
        (fun hr => absurd (Finset.mem_range.mpr hrlt) hr), ite_eq_left h1]
    by_cases h2 : ¬ ((p : ℤ) ∣ ((y : ℤ) - (carryQuot p L d vL : ℤ)))
    · rw [ite_eq_left h2, ite_eq_left ⟨(hu _).mpr rfl, rfl⟩]
    · rw [ite_eq_right h2, mul_zero, mul_zero]
  · rw [ite_eq_right h1, zero_mul]
    exact (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      rw [ite_eq_right (fun h => h1 (by
        have := congrArg (· % p ^ L) h.1
        rwa [syrPrefixVal_mod_pow hp hp_odd hL vL, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu₀_lt] at this)),
        zero_mul]).symm

/-- Exact affine carry-rotation probability identity. -/
theorem syrProb_affine_carry_rotation_eq {p L d u₀ y : ℕ} {q : ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hL : 1 ≤ L) (hd : 1 ≤ d) (hq0 : 0 ≤ q) (hq1 : q < 1) (hu₀ : u₀ ∈ coprimeModP p L) (hy : y < p ^ d) :
    syrProb p q (L + d) (u₀ + p ^ L * y) =
      ∑ c ∈ Finset.range (p ^ d), ∑ r ∈ Finset.range (totientPPow p d),
        syrJointProbAt p q L d u₀ c r *
          if ¬ ((p : ℤ) ∣ ((y : ℤ) - (c : ℤ))) then syrProb p q d (rotZ p d y c r) else 0 := by
  have hu₀_lt := (coprimeModP_mem_iff.mp hu₀).1
  unfold syrProb; rw [← (finAddSplitEquiv L d).symm.tsum_eq]
  have hrew : (fun pr : (Fin L → ℕ) × (Fin d → ℕ) =>
      if syrPrefixVal p (L + d) (L + d) ((finAddSplitEquiv L d).symm pr) = u₀ + p ^ L * y
      then wordProb q ((finAddSplitEquiv L d).symm pr) else 0) =
      fun pr => (if syrPrefixVal p L L pr.1 = u₀ then wordProb q pr.1 else 0) *
        (if ¬ ((p : ℤ) ∣ ((y : ℤ) - (carryQuot p L d pr.1 : ℤ)))
         then if syrPrefixVal p d d pr.2 = rotZ p d y (carryQuot p L d pr.1) (wordSum pr.1 % totientPPow p d)
              then wordProb q pr.2 else 0
         else 0) := funext fun ⟨vL, vd⟩ => by
    have hiff := syrPrefixVal_append_eq_iff hp hp_odd hL hd hu₀ hy vL vd
    change (if syrPrefixVal p (L + d) (L + d) (Fin.append vL vd) = u₀ + p ^ L * y
      then wordProb q (Fin.append vL vd) else 0) = _
    by_cases hA : syrPrefixVal p (L + d) (L + d) (Fin.append vL vd) = u₀ + p ^ L * y
    · rcases hiff.mp hA with ⟨h1, h2, h3⟩
      rw [ite_eq_left hA, ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, wordProb_append]
    · rw [ite_eq_right hA]
      by_cases h1 : syrPrefixVal p L L vL = u₀
      · rw [ite_eq_left h1]
        by_cases h2 : ¬ ((p : ℤ) ∣ ((y : ℤ) - (carryQuot p L d vL : ℤ)))
        · rw [ite_eq_left h2, ite_eq_right (fun h3 => hA (hiff.mpr ⟨h1, h2, h3⟩)), mul_zero]
        · rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  rw [hrew]
  have hs_in : ∀ vL : Fin L → ℕ, Summable (fun vd : Fin d → ℕ =>
      (if syrPrefixVal p L L vL = u₀ then wordProb q vL else 0) *
      (if ¬ ((p : ℤ) ∣ ((y : ℤ) - (carryQuot p L d vL : ℤ)))
       then if syrPrefixVal p d d vd = rotZ p d y (carryQuot p L d vL) (wordSum vL % totientPPow p d)
            then wordProb q vd else 0
       else 0)) := fun vL => by
    by_cases h2 : ¬ ((p : ℤ) ∣ ((y : ℤ) - (carryQuot p L d vL : ℤ)))
    · simpa only [ite_eq_left h2] using
        (summable_wordProb_ite hq0 hq1 (fun vd => syrPrefixVal p d d vd =
          rotZ p d y (carryQuot p L d vL) (wordSum vL % totientPPow p d))).mul_left _
    · simp only [ite_eq_right h2, mul_zero]; exact summable_zero
  have hs_prod : Summable (fun pr : (Fin L → ℕ) × (Fin d → ℕ) =>
      (if syrPrefixVal p L L pr.1 = u₀ then wordProb q pr.1 else 0) *
      (if ¬ ((p : ℤ) ∣ ((y : ℤ) - (carryQuot p L d pr.1 : ℤ)))
       then if syrPrefixVal p d d pr.2 = rotZ p d y (carryQuot p L d pr.1) (wordSum pr.1 % totientPPow p d) then wordProb q pr.2 else 0 else 0)) :=
    Summable.of_nonneg_of_le
      (fun pr => mul_nonneg (by split_ifs <;> first | exact wordProb_nonneg hq0 hq1.le pr.1 | exact le_rfl)
        (by split_ifs <;> first | exact wordProb_nonneg hq0 hq1.le pr.2 | exact le_rfl))
      (fun pr => mul_le_mul (by split_ifs <;> first | exact le_rfl | exact wordProb_nonneg hq0 hq1.le pr.1)
        (by split_ifs <;> first | exact le_rfl | exact wordProb_nonneg hq0 hq1.le pr.2)
        (by split_ifs <;> first | exact wordProb_nonneg hq0 hq1.le pr.2 | exact le_rfl) (wordProb_nonneg hq0 hq1.le pr.1))
      (Summable.mul_of_nonneg (hasSum_wordProb hq0 hq1 L).summable (hasSum_wordProb hq0 hq1 d).summable (wordProb_nonneg hq0 hq1.le) (wordProb_nonneg hq0 hq1.le))
  rw [hs_prod.tsum_prod' hs_in]
  have hstep : ∀ vL : Fin L → ℕ,
      (∑' vd : Fin d → ℕ, (if syrPrefixVal p L L vL = u₀ then wordProb q vL else 0) *
        (if ¬ ((p : ℤ) ∣ ((y : ℤ) - (carryQuot p L d vL : ℤ)))
         then if syrPrefixVal p d d vd = rotZ p d y (carryQuot p L d vL) (wordSum vL % totientPPow p d) then wordProb q vd else 0 else 0)) =
      ∑ c ∈ Finset.range (p ^ d), ∑ r ∈ Finset.range (totientPPow p d),
        (if syrPrefixVal p (L + d) L vL = u₀ + p ^ L * c ∧ wordSum vL % totientPPow p d = r then wordProb q vL else 0) *
        (if ¬ ((p : ℤ) ∣ ((y : ℤ) - (c : ℤ))) then syrProb p q d (rotZ p d y c r) else 0) := fun vL => by
    rw [tsum_mul_left, ← syrProb_inner_sum_eq hp hp_odd hL hu₀_lt vL]; congr 1
    by_cases h2 : ¬ ((p : ℤ) ∣ ((y : ℤ) - (carryQuot p L d vL : ℤ)))
    · simp only [ite_eq_left h2, syrProb]
    · simp only [ite_eq_right h2, tsum_zero]
  simp_rw [hstep]
  have hs_cr : ∀ c r, Summable (fun vL : Fin L → ℕ =>
      (if syrPrefixVal p (L + d) L vL = u₀ + p ^ L * c ∧ wordSum vL % totientPPow p d = r
       then wordProb q vL else 0) *
      (if ¬ ((p : ℤ) ∣ ((y : ℤ) - (c : ℤ))) then syrProb p q d (rotZ p d y c r) else 0)) := fun c r =>
    (summable_wordProb_ite hq0 hq1 (fun vL => syrPrefixVal p (L + d) L vL = u₀ + p ^ L * c ∧
      wordSum vL % totientPPow p d = r)).mul_right _
  rw [Summable.tsum_finsetSum (s := Finset.range (p ^ d)) fun c _ => summable_sum fun r _ => hs_cr c r]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Summable.tsum_finsetSum (s := Finset.range (totientPPow p d)) fun r _ => hs_cr c r]
  exact Finset.sum_congr rfl fun r _ => by rw [tsum_mul_right]; rfl

/-- **Theorem 1 (`affine_carry_rotation_disintegration`, `SB #686`):** -/
theorem affine_carry_rotation_disintegration {p L d u₀ y : ℕ} {q : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hL : 1 ≤ L) (hd : 1 ≤ d)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hu₀ : u₀ ∈ coprimeModP p L) (hy : y < p ^ d) (hpos : 0 < syrProb p q L u₀) :
    syrDensity p q (L + d) (u₀ + p ^ L * y) =
      syrDensity p q L u₀ * ((p : ℝ) / ((p : ℝ) - 1)) *
        ∑ c ∈ Finset.range (p ^ d), ∑ r ∈ Finset.range (totientPPow p d),
          (syrJointProbAt p q L d u₀ c r / syrProb p q L u₀) *
            if ¬ ((p : ℤ) ∣ ((y : ℤ) - (c : ℤ))) then syrDensity p q d (rotZ p d y c r) else 0 := by
  unfold syrDensity; rw [syrProb_affine_carry_rotation_eq hp hp_odd hL hd hq0 hq1 hu₀ hy,
    totientPPow_add_real hp hL hd, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_; rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hnd : ¬ ((p : ℤ) ∣ ((y : ℤ) - (c : ℤ)))
  · rw [ite_eq_left hnd, ite_eq_left hnd]; field_simp [hpos.ne']
  · rw [ite_eq_right hnd, ite_eq_right hnd]; ring

/-- Mean of `syrDensity p q M` over `coprimeModP p M` equals `1`. -/
theorem syrDensity_mean_eq_one {p M : ℕ} {q : ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hM : 1 ≤ M) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑ x ∈ coprimeModP p M, syrDensity p q M x) / (coprimeModP p M).card = 1 := by
  have hsum : ∑ x ∈ coprimeModP p M, syrProb p q M x = 1 := by
    unfold syrProb
    rw [← Summable.tsum_finsetSum (s := coprimeModP p M) fun x _ =>
      summable_wordProb_ite hq0 hq1 (fun v => syrPrefixVal p M M v = x)]
    have hfn : (fun v : Fin M → ℕ => ∑ x ∈ coprimeModP p M,
        if syrPrefixVal p M M v = x then wordProb q v else 0) = wordProb q :=
      funext fun v => by simp [syrPrefixVal_mem_coprimeModP hp hp_odd hM hM v]
    rw [hfn, (hasSum_wordProb hq0 hq1 M).tsum_eq]
  unfold syrDensity; rw [← Finset.mul_sum, hsum, mul_one, ← totientPPow_eq_card_coprimeModP hp hM]
  exact div_self (by exact_mod_cast (totientPPow_pos (M := M) hp).ne')

/-! ## 3. Exact `1^L` Kakutani Pole Carry Identity & Pole Atom Weight -/

def poleWord (L : ℕ) : Fin L → ℕ := fun _ => 0
def poleRes (p L : ℕ) : ℕ := syrPrefixVal p L L (poleWord L)
def poleCarry (p L d : ℕ) : ℕ := carryQuot p L d (poleWord L)
def poleAtomWeight (p : ℕ) (q : ℝ) (L : ℕ) : ℝ := (1 - q) ^ L / syrProb p q L (poleRes p L)

lemma prefSum_poleWord {L : ℕ} (j : Fin L) : prefSum (poleWord L) j.val = j.val + 1 := by
  unfold prefSum poleWord; simp only [zero_add]
  have hcard : (Finset.univ.filter fun i : Fin L => i.val ≤ j.val).card = j.val + 1 := by
    rw [show (Finset.univ.filter fun i : Fin L => i.val ≤ j.val) = Finset.Iic j from by
      ext i; rw [Finset.mem_filter, Finset.mem_Iic]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩,
      Fin.card_Iic]
  rw [Finset.sum_boole]; exact_mod_cast hcard

private lemma geom_telescope_int (p : ℤ) :
    ∀ L : ℕ, (p - 2) * ∑ j ∈ Finset.range L, p ^ j * (2 : ℤ) ^ (L - 1 - j) = p ^ L - (2 : ℤ) ^ L
  | 0 => by simp
  | L + 1 => by
      rw [Finset.sum_range_succ]; simp only [show L + 1 - 1 - L = 0 by omega, pow_zero, mul_one]
      have hpref : ∑ j ∈ Finset.range L, p ^ j * (2 : ℤ) ^ (L + 1 - 1 - j) =
          2 * ∑ j ∈ Finset.range L, p ^ j * (2 : ℤ) ^ (L - 1 - j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
        have := Finset.mem_range.mp hj
        rw [show L + 1 - 1 - j = (L - 1 - j) + 1 by omega, pow_succ]; ring
      rw [hpref]; linarith [geom_telescope_int p L,
        show (p - 2) * (2 * ∑ j ∈ Finset.range L, p ^ j * (2 : ℤ) ^ (L - 1 - j) + p ^ L) =
          2 * ((p - 2) * ∑ j ∈ Finset.range L, p ^ j * (2 : ℤ) ^ (L - 1 - j)) + (p - 2) * p ^ L by ring,
        show 2 * (p ^ L - (2 : ℤ) ^ L) + (p - 2) * p ^ L = p ^ (L + 1) - (2 : ℤ) ^ (L + 1) by ring]

private lemma isCoprime_p_pow_sub_two {p k : ℕ} (hp_odd : p % 2 = 1) :
    IsCoprime ((p : ℤ) ^ k) ((p : ℤ) - 2) := by
  rcases (Int.isCoprime_iff_nat_coprime.mpr (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
      have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd h; omega).symm : IsCoprime (p : ℤ) 2) with ⟨u, v, huv⟩
  have hp2 : IsCoprime (p : ℤ) ((p : ℤ) - 2) := ⟨u + v, -v, by linarith⟩
  exact hp2.pow_left

/-- **Theorem 2 (`kakutani_pole_word_carry_eq`, `SB #686`):** -/
theorem kakutani_pole_word_carry_eq {p L d invPM2 inv2L : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hL : 1 ≤ L) (hd : 1 ≤ d)
    (hinv_pm2 : ((p : ℤ) - 2) * (invPM2 : ℤ) ≡ 1 [ZMOD (p : ℤ) ^ (L + d)])
    (hinv_2L : (2 : ℤ) ^ L * (inv2L : ℤ) ≡ 1 [ZMOD (p : ℤ) ^ d]) :
    (syrPrefixVal p (L + d) L (poleWord L) : ℤ) ≡
      -(invPM2 : ℤ) + (p : ℤ) ^ L * ((invPM2 : ℤ) * (inv2L : ℤ)) [ZMOD (p : ℤ) ^ (L + d)] ∧
    poleRes p L ∈ coprimeModP p L ∧ (poleRes p L : ℤ) ≡ -(invPM2 : ℤ) [ZMOD (p : ℤ) ^ L] ∧
    (∀ kL : ℤ, -(invPM2 : ℤ) ≡ (poleRes p L : ℤ) + (p : ℤ) ^ L * kL [ZMOD (p : ℤ) ^ (L + d)] →
      (poleCarry p L d : ℤ) ≡ kL + (invPM2 : ℤ) * (inv2L : ℤ) [ZMOD (p : ℤ) ^ d] ∧
      ∀ y : ℕ, (2 : ℤ) ^ L * ((y : ℤ) - (poleCarry p L d : ℤ)) ≡
        (2 : ℤ) ^ L * ((y : ℤ) - kL) - (invPM2 : ℤ) [ZMOD (p : ℤ) ^ d]) := by
  have h1LD := one_mem_coprimeModP hp (by omega : 1 ≤ L + d)
  have hmul_eq : ((p : ℤ) - 2) * (2 : ℤ) ^ L * (syrPrefixVal p (L + d) L (poleWord L) : ℤ) ≡
      (p : ℤ) ^ L - (2 : ℤ) ^ L [ZMOD (p : ℤ) ^ (L + d)] := by
    refine ((syrPrefixVal_modEq_sum (p := p) (M := L + d) (poleWord L)).mul_left (((p : ℤ) - 2) * (2 : ℤ) ^ L)).trans ?_
    rw [show ∑ j : Fin L, (p : ℤ) ^ j.val * (div2PowP p (L + d) (prefSum (poleWord L) j.val) 1 : ℤ) =
        ∑ j ∈ Finset.range L, (p : ℤ) ^ j * (div2PowP p (L + d) (j + 1) 1 : ℤ) by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun j _ => by rw [prefSum_poleWord j],
      mul_assoc, Finset.mul_sum]
    refine ((modEq_finset_sum (Finset.range L) fun j hj => ?_).mul_left ((p : ℤ) - 2)).trans (by rw [geom_telescope_int])
    have hlt := Finset.mem_range.mp hj
    rw [show (2 : ℤ) ^ L = (2 : ℤ) ^ (L - 1 - j) * (2 : ℤ) ^ (j + 1) by
        rw [← pow_add, show (L - 1 - j) + (j + 1) = L by omega],
      show (2 : ℤ) ^ (L - 1 - j) * (2 : ℤ) ^ (j + 1) * ((p : ℤ) ^ j * (div2PowP p (L + d) (j + 1) 1 : ℤ)) =
        (p : ℤ) ^ j * (2 : ℤ) ^ (L - 1 - j) * ((2 : ℤ) ^ (j + 1) * (div2PowP p (L + d) (j + 1) 1 : ℤ)) by ring]
    simpa only [Nat.cast_one, mul_one] using
      (div2PowP_mul_modEq_pow hp hp_odd (j := j + 1) h1LD).mul_left ((p : ℤ) ^ j * (2 : ℤ) ^ (L - 1 - j))
  have hrhs_mul : ((p : ℤ) - 2) * (2 : ℤ) ^ L * (-(invPM2 : ℤ) + (p : ℤ) ^ L * ((invPM2 : ℤ) * (inv2L : ℤ))) ≡
      (p : ℤ) ^ L - (2 : ℤ) ^ L [ZMOD (p : ℤ) ^ (L + d)] := by
    have hB : (p : ℤ) ^ L * ((((p : ℤ) - 2) * (invPM2 : ℤ)) * ((2 : ℤ) ^ L * (inv2L : ℤ))) ≡
        (p : ℤ) ^ L [ZMOD (p : ℤ) ^ (L + d)] := by
      rcases Int.modEq_iff_dvd.mp ((hinv_pm2.of_dvd (pow_dvd_pow (p : ℤ) (Nat.le_add_left d L))).mul hinv_2L) with ⟨q, hq⟩
      exact Int.modEq_iff_dvd.mpr ⟨q, by rw [pow_add]; linear_combination (p : ℤ) ^ L * hq⟩
    rw [show ((p : ℤ) - 2) * (2 : ℤ) ^ L * (-(invPM2 : ℤ) + (p : ℤ) ^ L * ((invPM2 : ℤ) * (inv2L : ℤ))) =
        -((2 : ℤ) ^ L * (((p : ℤ) - 2) * (invPM2 : ℤ))) +
        (p : ℤ) ^ L * ((((p : ℤ) - 2) * (invPM2 : ℤ)) * ((2 : ℤ) ^ L * (inv2L : ℤ))) by ring]
    exact (((hinv_pm2.mul_left ((2 : ℤ) ^ L)).neg.trans (by ring_nf; rfl)).add hB).trans (by ring_nf; rfl)
  have hmain : (syrPrefixVal p (L + d) L (poleWord L) : ℤ) ≡
      -(invPM2 : ℤ) + (p : ℤ) ^ L * ((invPM2 : ℤ) * (inv2L : ℤ)) [ZMOD (p : ℤ) ^ (L + d)] := by
    have hcop := (isCoprime_p_pow_sub_two (k := L + d) hp_odd).mul_right
      (by simpa only [Nat.cast_pow] using coprime_p_pow_two_pow (p := p) (a := L + d) (b := L) hp_odd)
    rcases Int.modEq_iff_dvd.mp (hmul_eq.trans hrhs_mul.symm) with ⟨q, hq⟩
    exact Int.modEq_iff_dvd.mpr (hcop.dvd_of_dvd_mul_left ⟨q, by linarith⟩)
  have hres_mod : (poleRes p L : ℤ) ≡ -(invPM2 : ℤ) [ZMOD (p : ℤ) ^ L] := by
    have hlhs : (syrPrefixVal p (L + d) L (poleWord L) : ℤ) ≡ (poleRes p L : ℤ) [ZMOD (p : ℤ) ^ L] := by
      unfold poleRes; rw [syrPrefixVal_split_eq hp hp_odd hL (poleWord L) (d := d)]
      exact Int.modEq_iff_dvd.mpr ⟨-(carryQuot p L d (poleWord L) : ℤ), by push_cast; ring⟩
    exact hlhs.symm.trans ((hmain.of_dvd (pow_dvd_pow (p : ℤ) (Nat.le_add_right L d))).trans
      (Int.modEq_iff_dvd.mpr ⟨-((invPM2 : ℤ) * (inv2L : ℤ)), by ring⟩))
  refine ⟨hmain, syrPrefixVal_mem_coprimeModP hp hp_odd hL hL (poleWord L), hres_mod, fun kL hkL => ?_⟩
  have hcarry_mod : (poleCarry p L d : ℤ) ≡ kL + (invPM2 : ℤ) * (inv2L : ℤ) [ZMOD (p : ℤ) ^ d] := by
    have hsub : (syrPrefixVal p (L + d) L (poleWord L) : ℤ) = (poleRes p L : ℤ) + (p : ℤ) ^ L * (poleCarry p L d : ℤ) := by
      unfold poleRes poleCarry; exact_mod_cast syrPrefixVal_split_eq hp hp_odd hL (poleWord L) (d := d)
    rcases Int.modEq_iff_dvd.mp (by rw [← hsub]; exact hmain.trans ((hkL.add_right _).trans (by ring_nf; rfl)) :
      (poleRes p L : ℤ) + (p : ℤ) ^ L * (poleCarry p L d : ℤ) ≡
      (poleRes p L : ℤ) + (p : ℤ) ^ L * (kL + (invPM2 : ℤ) * (inv2L : ℤ)) [ZMOD (p : ℤ) ^ (L + d)]) with ⟨q, hq⟩
    rw [pow_add] at hq
    exact Int.modEq_iff_dvd.mpr ⟨q, mul_left_cancel₀ (pow_ne_zero L (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)) (by linarith)⟩
  refine ⟨hcarry_mod, fun y => ((hcarry_mod.neg).add_left (y : ℤ)).mul_left ((2 : ℤ) ^ L) |>.trans ?_⟩
  rw [show (y : ℤ) + -(kL + (invPM2 : ℤ) * (inv2L : ℤ)) = (y : ℤ) - (kL + (invPM2 : ℤ) * (inv2L : ℤ)) by ring,
    show (2 : ℤ) ^ L * ((y : ℤ) - (kL + (invPM2 : ℤ) * (inv2L : ℤ))) =
      (2 : ℤ) ^ L * ((y : ℤ) - kL) - (invPM2 : ℤ) * ((2 : ℤ) ^ L * (inv2L : ℤ)) by ring]
  exact ((hinv_2L.mul_left (invPM2 : ℤ)).neg.add_left _).trans (by ring_nf; rfl)

lemma syrJointProbAt_pole_ge {p L d : ℕ} {q : ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hL : 1 ≤ L) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (1 - q) ^ L ≤ syrJointProbAt p q L d (poleRes p L) (poleCarry p L d) (L % totientPPow p d) := by
  unfold syrJointProbAt
  have hcond : syrPrefixVal p (L + d) L (poleWord L) = poleRes p L + p ^ L * poleCarry p L d ∧
      wordSum (poleWord L) % totientPPow p d = L % totientPPow p d := ⟨syrPrefixVal_split_eq hp hp_odd hL (poleWord L), by simp [wordSum, poleWord]⟩
  have hle := Summable.le_tsum (summable_wordProb_ite hq0 hq1 (fun v : Fin L → ℕ =>
      syrPrefixVal p (L + d) L v = poleRes p L + p ^ L * poleCarry p L d ∧ wordSum v % totientPPow p d = L % totientPPow p d))
    (poleWord L) (fun v _ => by split_ifs; exact wordProb_nonneg hq0 hq1.le v; exact le_rfl)
  rw [ite_eq_left hcond] at hle; rwa [show wordProb q (poleWord L) = (1 - q) ^ L by simp [wordProb, poleWord, geomStepWeight]] at hle
lemma syrProb_pole_ge {p L : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : (1 - q) ^ L ≤ syrProb p q L (poleRes p L) := by
  unfold syrProb
  have hle := Summable.le_tsum (summable_wordProb_ite hq0 hq1 (fun v : Fin L → ℕ => syrPrefixVal p L L v = poleRes p L))
    (poleWord L) (fun v _ => by split_ifs; exact wordProb_nonneg hq0 hq1.le v; exact le_rfl)
  rw [show (if syrPrefixVal p L L (poleWord L) = poleRes p L then wordProb q (poleWord L) else 0) = wordProb q (poleWord L) from ite_eq_left rfl] at hle
  rwa [show wordProb q (poleWord L) = (1 - q) ^ L by simp [wordProb, poleWord, geomStepWeight]] at hle
lemma syrDensity_pole_ge {p L : ℕ} {q : ℝ} (hp : p.Prime) (hL : 1 ≤ L) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (((p : ℝ) - 1) / (p : ℝ)) * ((p : ℝ) * (1 - q)) ^ L ≤ syrDensity p q L (poleRes p L) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hphi : (totientPPow p L : ℝ) = (((p : ℝ) - 1) / (p : ℝ)) * (p : ℝ) ^ L := by
    unfold totientPPow; rw [Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one, Nat.cast_pow,
      show (p : ℝ) ^ L = (p : ℝ) * (p : ℝ) ^ (L - 1) by conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']]; field_simp [(by linarith : (p : ℝ) ≠ 0)]
  unfold syrDensity; rw [hphi, mul_assoc, mul_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (syrProb_pole_ge hq0 hq1) (pow_nonneg (by linarith) L)) (div_nonneg (by linarith) (by linarith))
lemma poleAtomWeight_mem_Ioc {p L d : ℕ} {q : ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hL : 1 ≤ L) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 < poleAtomWeight p q L ∧ poleAtomWeight p q L ≤ 1 ∧
      poleAtomWeight p q L ≤ syrJointProbAt p q L d (poleRes p L) (poleCarry p L d) (L % totientPPow p d) / syrProb p q L (poleRes p L) := by
  have hpow_pos := pow_pos (sub_pos.mpr hq1) L; have hprob_ge := syrProb_pole_ge (p := p) (L := L) hq0 hq1
  have hprob_pos := lt_of_lt_of_le hpow_pos hprob_ge
  exact ⟨div_pos hpow_pos hprob_pos, (div_le_one hprob_pos).mpr hprob_ge, div_le_div_of_nonneg_right (syrJointProbAt_pole_ge hp hp_odd hL hq0 hq1) hprob_pos.le⟩

/-! ## 4. Unit-Survival & Exponential `E_2` No-Go (`kakutani_pole_unit_prob_and_e2_nogo`) -/

def unitProb (μ : ℕ → ℕ → ℝ) (p d y : ℕ) : ℝ :=
  ∑ c ∈ Finset.range (p ^ d), ∑ r ∈ Finset.range (totientPPow p d),
    if ¬ ((p : ℤ) ∣ ((y : ℤ) - (c : ℤ))) then μ c r else 0
def zPushMass (μ : ℕ → ℕ → ℝ) (p d y z : ℕ) : ℝ :=
  ∑ c ∈ Finset.range (p ^ d), ∑ r ∈ Finset.range (totientPPow p d),
    if ¬ ((p : ℤ) ∣ ((y : ℤ) - (c : ℤ))) ∧ rotZ p d y c r = z then μ c r else 0
def condE2 (μ : ℕ → ℕ → ℝ) (p d y : ℕ) : ℝ :=
  (totientPPow p d : ℝ) * ∑ z ∈ Finset.range (p ^ d), (zPushMass μ p d y z / unitProb μ p d y) ^ 2

/-- **Theorem 3 (`kakutani_pole_unit_prob_and_e2_nogo`, `SB #686`):** -/
theorem kakutani_pole_unit_prob_and_e2_nogo {p d cStar rStar : ℕ} {μ : ℕ → ℕ → ℝ} {w : ℝ}
    (hp : p.Prime) (hcStar : cStar < p ^ d) (hrStar : rStar < totientPPow p d)
    (hnn : ∀ c ∈ Finset.range (p ^ d), ∀ r ∈ Finset.range (totientPPow p d), 0 ≤ μ c r)
    (hsum1 : ∑ c ∈ Finset.range (p ^ d), ∑ r ∈ Finset.range (totientPPow p d), μ c r = 1)
    (hw_pos : 0 < w) (hatom : w ≤ μ cStar rStar) :
    (∀ y : ℕ, (p : ℤ) ∣ ((y : ℤ) - (cStar : ℤ)) → unitProb μ p d y ≤ 1 - w) ∧
    (∀ y : ℕ, ¬ ((p : ℤ) ∣ ((y : ℤ) - (cStar : ℤ))) → w ^ 2 * (totientPPow p d : ℝ) ≤ condE2 μ p d y) := by
  have hmc := Finset.mem_range.mpr hcStar; have hmr := Finset.mem_range.mpr hrStar
  have hle_dbl : ∀ (P : ℕ → ℕ → Prop) [∀ c r, Decidable (P c r)], P cStar rStar →
      w ≤ ∑ c ∈ Finset.range (p ^ d), ∑ r ∈ Finset.range (totientPPow p d), if P c r then μ c r else 0 :=
    fun P _ hP => by
      calc w ≤ μ cStar rStar := hatom
        _ = (if P cStar rStar then μ cStar rStar else 0) := (ite_eq_left hP).symm
        _ ≤ ∑ r ∈ Finset.range (totientPPow p d), if P cStar r then μ cStar r else 0 :=
            Finset.single_le_sum (f := fun r => if P cStar r then μ cStar r else 0)
              (fun r hr => by split_ifs; exact hnn cStar hmc r hr; exact le_rfl) hmr
        _ ≤ ∑ c ∈ Finset.range (p ^ d), ∑ r ∈ Finset.range (totientPPow p d), if P c r then μ c r else 0 :=
            Finset.single_le_sum (f := fun c => ∑ r ∈ Finset.range (totientPPow p d), if P c r then μ c r else 0)
              (fun c hc => Finset.sum_nonneg fun r hr => by split_ifs; exact hnn c hc r hr; exact le_rfl) hmc
  constructor
  · intro y hdvd; unfold unitProb
    have hsplit : (∑ c ∈ Finset.range (p ^ d), ∑ r ∈ Finset.range (totientPPow p d), if ¬ ((p : ℤ) ∣ ((y : ℤ) - (c : ℤ))) then μ c r else 0) +
        (∑ c ∈ Finset.range (p ^ d), ∑ r ∈ Finset.range (totientPPow p d), if (p : ℤ) ∣ ((y : ℤ) - (c : ℤ)) then μ c r else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← hsum1]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => by by_cases h : (p : ℤ) ∣ ((y : ℤ) - (c : ℤ)) <;> simp [h]
    linarith [hle_dbl (fun c _ => (p : ℤ) ∣ ((y : ℤ) - (c : ℤ))) hdvd]
  · intro y hndvd; set zStar := rotZ p d y cStar rStar
    have hzStar_lt := (rotZ_spec (p := p) (d := d) (y := y) (c := cStar) (r := rStar) hp).1
    have hz_ge : w ≤ zPushMass μ p d y zStar := by
      unfold zPushMass
      exact hle_dbl (fun c r => ¬ ((p : ℤ) ∣ ((y : ℤ) - (c : ℤ))) ∧ rotZ p d y c r = zStar) ⟨hndvd, rfl⟩
    have hup_ge : zPushMass μ p d y zStar ≤ unitProb μ p d y := Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun r hr => by
      by_cases h1 : ¬ ((p : ℤ) ∣ ((y : ℤ) - (c : ℤ)))
      · rw [ite_eq_left h1]; by_cases h2 : rotZ p d y c r = zStar; rw [ite_eq_left ⟨h1, h2⟩]; rw [ite_eq_right (fun h => h2 h.2)]; exact hnn c hc r hr
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]
    have hup_le1 : unitProb μ p d y ≤ 1 := by
      unfold unitProb; rw [← hsum1]; exact Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun r hr => by
        by_cases h1 : ¬ ((p : ℤ) ∣ ((y : ℤ) - (c : ℤ))); rw [ite_eq_left h1]; rw [ite_eq_right h1]; exact hnn c hc r hr
    have hup_pos := lt_of_lt_of_le hw_pos (le_trans hz_ge hup_ge)
    have hratio := (le_div_iff₀ hup_pos).mpr (le_trans (mul_le_of_le_one_right hw_pos.le hup_le1) hz_ge)
    have hsingle := Finset.single_le_sum (f := fun z => (zPushMass μ p d y z / unitProb μ p d y) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr hzStar_lt)
    have hphi_nn : (0 : ℝ) ≤ (totientPPow p d : ℝ) := Nat.cast_nonneg _
    unfold condE2; nlinarith [show w ^ 2 ≤ (zPushMass μ p d y zStar / unitProb μ p d y) ^ 2 by nlinarith]

/-- Instantiation to the `1^L` Kakutani pole conditional law. -/
theorem kakutani_pole_cond_law_nogo {p L d : ℕ} {q c₀ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hL : 1 ≤ L) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hc0_pos : 0 < c₀) (hc0_le : c₀ ≤ poleAtomWeight p q L) :
    let μ := fun c r => syrJointProbAt p q L d (poleRes p L) c r / syrProb p q L (poleRes p L)
    unitProb μ p d (poleCarry p L d) ≤ 1 - c₀ ∧
    (∀ y : ℕ, ¬ ((p : ℤ) ∣ ((y : ℤ) - (poleCarry p L d : ℤ))) →
      c₀ ^ 2 * (totientPPow p d : ℝ) ≤ condE2 μ p d y) := by
  intro μ
  have hp_pos := lt_of_lt_of_le (pow_pos (sub_pos.mpr hq1) L) (syrProb_pole_ge (p := p) hq0 hq1)
  have hnn : ∀ c ∈ Finset.range (p ^ d), ∀ r ∈ Finset.range (totientPPow p d), 0 ≤ μ c r :=
    fun _ _ _ _ => div_nonneg (tsum_nonneg fun v => by split_ifs; exact wordProb_nonneg hq0 hq1.le v; exact le_rfl) hp_pos.le
  have hsum1 : ∑ c ∈ Finset.range (p ^ d), ∑ r ∈ Finset.range (totientPPow p d), μ c r = 1 := by
    have hfac : ∑ c ∈ Finset.range (p ^ d), ∑ r ∈ Finset.range (totientPPow p d), μ c r =
        (∑ c ∈ Finset.range (p ^ d), ∑ r ∈ Finset.range (totientPPow p d),
          syrJointProbAt p q L d (poleRes p L) c r) / syrProb p q L (poleRes p L) := by simp_rw [μ, Finset.sum_div]
    rw [hfac, syrJointProbAt_marginal_eq hp hp_odd hL hq0 hq1
      (by unfold poleRes; exact syrPrefixVal_lt_pow hp (poleWord L)), div_self hp_pos.ne']
  have h := kakutani_pole_unit_prob_and_e2_nogo hp (carryQuot_lt hp (poleWord L))
    (Nat.mod_lt L (totientPPow_pos (M := d) hp)) hnn hsum1 hc0_pos
    (le_trans hc0_le (poleAtomWeight_mem_Ioc hp hp_odd hL hq0 hq1).2.2)
  exact ⟨h.1 (poleCarry p L d) (by dsimp only [poleCarry]; rw [sub_self]; exact dvd_zero _), h.2⟩

/-- Certified `p = 3, L = 2, d = 1` and `p = 5, L = 4, d = 2` witnesses from `kakutani_pole_word_carry_eq`. -/
theorem pole_p3_p5_certified_witnesses :
    (poleRes 3 2 = 8 ∧ poleCarry 3 2 1 = 0 ∧ ((3 : ℝ) * (1 - (1 / 2 : ℝ)) > 1) ∧ (3 : ℝ) / 2 ≤ syrDensity 3 (1 / 2) 2 8) ∧
    (poleRes 5 4 = 208 ∧ poleCarry 5 4 2 = 20 ∧ ((5 : ℝ) * (1 - (1 / 2 : ℝ)) > 1) ∧ ((5 : ℝ) / 2) ^ 4 * (4 / 5) ≤ syrDensity 5 (1 / 2) 4 208) := by
  have h3 := kakutani_pole_word_carry_eq (p := 3) (L := 2) (d := 1) (invPM2 := 1) (inv2L := 1) (by decide) (by decide) (by decide) (by decide) (Int.modEq_iff_dvd.mpr ⟨0, by norm_num⟩) (Int.modEq_iff_dvd.mpr ⟨-1, by norm_num⟩)
  have hp3 : poleRes 3 2 = 8 := eq_of_modEq_lt (by decide) (by unfold poleRes; exact syrPrefixVal_lt_pow (by decide) _) (by decide) (h3.2.2.1.trans (Int.modEq_iff_dvd.mpr ⟨1, by norm_num⟩))
  have hc3 : poleCarry 3 2 1 = 0 := eq_of_modEq_lt (by decide) (carryQuot_lt (by decide) _) (by decide) ((h3.2.2.2 (-1) (by rw [hp3]; exact Int.modEq_iff_dvd.mpr ⟨0, by norm_num⟩)).1.trans (Int.modEq_iff_dvd.mpr ⟨0, by norm_num⟩))
  have h5 := kakutani_pole_word_carry_eq (p := 5) (L := 4) (d := 2) (invPM2 := 10417) (inv2L := 11) (by decide) (by decide) (by decide) (by decide) (Int.modEq_iff_dvd.mpr ⟨-2, by norm_num⟩) (Int.modEq_iff_dvd.mpr ⟨-7, by norm_num⟩)
  have hp5 : poleRes 5 4 = 208 := eq_of_modEq_lt (by decide) (by unfold poleRes; exact syrPrefixVal_lt_pow (by decide) _) (by decide) (h5.2.2.1.trans (Int.modEq_iff_dvd.mpr ⟨17, by norm_num⟩))
  have hc5 : poleCarry 5 4 2 = 20 := eq_of_modEq_lt (by decide) (carryQuot_lt (by decide) _) (by decide) ((h5.2.2.2 (-17) (by rw [hp5]; exact Int.modEq_iff_dvd.mpr ⟨0, by norm_num⟩)).1.trans (Int.modEq_iff_dvd.mpr ⟨-4582, by norm_num⟩))
  refine ⟨⟨hp3, hc3, by norm_num, ?_⟩, ⟨hp5, hc5, by norm_num, ?_⟩⟩
  · have h := syrDensity_pole_ge (p := 3) (L := 2) (q := (1 / 2 : ℝ)) (by decide) (by decide) (by norm_num) (by norm_num); rw [hp3] at h; norm_num at h; linarith
  · have h := syrDensity_pole_ge (p := 5) (L := 4) (q := (1 / 2 : ℝ)) (by decide) (by decide) (by norm_num) (by norm_num); rw [hp5] at h; linarith

/-! ## 5. Principal Declaration (`SB #686`) -/

/-- **Principal Declaration (`SB #686`: `krasikov_affine_carry_rotation_and_pole_nogo_core`):**
Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`) bundle integrating all 3 theorems of `DE-0515` and certified `p = 3, 5` witnesses. -/
theorem krasikov_affine_carry_rotation_and_pole_nogo_core :
    (∀ {p L d u₀ y : ℕ} {q : ℝ}, p.Prime → p % 2 = 1 → 1 ≤ L → 1 ≤ d → 0 ≤ q → q < 1 →
      u₀ ∈ coprimeModP p L → y < p ^ d → 0 < syrProb p q L u₀ →
      syrDensity p q (L + d) (u₀ + p ^ L * y) =
        syrDensity p q L u₀ * ((p : ℝ) / ((p : ℝ) - 1)) *
          ∑ c ∈ Finset.range (p ^ d), ∑ r ∈ Finset.range (totientPPow p d),
            (syrJointProbAt p q L d u₀ c r / syrProb p q L u₀) *
              if ¬ ((p : ℤ) ∣ ((y : ℤ) - (c : ℤ))) then syrDensity p q d (rotZ p d y c r) else 0) ∧
    (∀ {p L d invPM2 inv2L : ℕ}, p.Prime → p % 2 = 1 → 1 ≤ L → 1 ≤ d →
      ((p : ℤ) - 2) * (invPM2 : ℤ) ≡ 1 [ZMOD (p : ℤ) ^ (L + d)] →
      (2 : ℤ) ^ L * (inv2L : ℤ) ≡ 1 [ZMOD (p : ℤ) ^ d] →
      (syrPrefixVal p (L + d) L (poleWord L) : ℤ) ≡
        -(invPM2 : ℤ) + (p : ℤ) ^ L * ((invPM2 : ℤ) * (inv2L : ℤ)) [ZMOD (p : ℤ) ^ (L + d)] ∧
      poleRes p L ∈ coprimeModP p L ∧
      (∀ kL : ℤ, -(invPM2 : ℤ) ≡ (poleRes p L : ℤ) + (p : ℤ) ^ L * kL [ZMOD (p : ℤ) ^ (L + d)] →
        (poleCarry p L d : ℤ) ≡ kL + (invPM2 : ℤ) * (inv2L : ℤ) [ZMOD (p : ℤ) ^ d] ∧
        ∀ y : ℕ, (2 : ℤ) ^ L * ((y : ℤ) - (poleCarry p L d : ℤ)) ≡
          (2 : ℤ) ^ L * ((y : ℤ) - kL) - (invPM2 : ℤ) [ZMOD (p : ℤ) ^ d])) ∧
    (∀ {p L d : ℕ} {q c₀ : ℝ}, p.Prime → p % 2 = 1 → 1 ≤ L → 0 ≤ q → q < 1 →
      0 < c₀ → c₀ ≤ poleAtomWeight p q L →
      let μ := fun c r => syrJointProbAt p q L d (poleRes p L) c r / syrProb p q L (poleRes p L)
      unitProb μ p d (poleCarry p L d) ≤ 1 - c₀ ∧
      (∀ y : ℕ, ¬ ((p : ℤ) ∣ ((y : ℤ) - (poleCarry p L d : ℤ))) →
        c₀ ^ 2 * (totientPPow p d : ℝ) ≤ condE2 μ p d y)) ∧
    (∀ {p L : ℕ} {q : ℝ}, p.Prime → 1 ≤ L → 0 ≤ q → q < 1 →
      (((p : ℝ) - 1) / (p : ℝ)) * ((p : ℝ) * (1 - q)) ^ L ≤ syrDensity p q L (poleRes p L)) ∧
    (poleRes 3 2 = 8 ∧ poleCarry 3 2 1 = 0 ∧ poleRes 5 4 = 208 ∧ poleCarry 5 4 2 = 20) :=
  ⟨fun hp ho hL hd hq0 hq1 hu hy hpos => affine_carry_rotation_disintegration hp ho hL hd hq0 hq1 hu hy hpos,
   fun hp ho hL hd h1 h2 => let h := kakutani_pole_word_carry_eq hp ho hL hd h1 h2; ⟨h.1, h.2.1, h.2.2.2⟩,
   fun hp ho hL hq0 hq1 hc0 hle => kakutani_pole_cond_law_nogo hp ho hL hq0 hq1 hc0 hle,
   fun hp hL hq0 hq1 => syrDensity_pole_ge hp hL hq0 hq1,
   let h := pole_p3_p5_certified_witnesses; ⟨h.1.1, h.1.2.1, h.2.1, h.2.2.1⟩⟩

end

end CollatzAnalytic.KrasikovAffineCarryRotationAndPoleNoGoCore

-- APAF Bioinformatics | KrasikovAffineCarryRotationAndPoleNoGoCore.lean | Approved | 2026-12-27
