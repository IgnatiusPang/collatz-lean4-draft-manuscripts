/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseUniversalHadamardPostnikovBase
import CollatzAnalytic.SyracuseUniversalCosetToeplitzBase
import Mathlib.Tactic

/-!
# Syracuse Universal Odd-Prime Coset Operator Norm and Extremality Base (`SB #759`, File 1b)

Generalises `SyracusePrimitive5CosetExtremalBase` to every Artin-primitive odd prime `p`
(`orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)`):
`cosetPIdx`, `primModesPPow_coset_bijection`, `range_GP_coset_zero_sum_decomp`,
`cosetP_hermitian_toeplitz_quadform`, `cosetPExtremalVec`,
`cosetP_quadform_le_sigmaPlusPSq_and_sharp`, `syracuse_step_operatorP_l2_norm_le_sigmaPlusP`,
and `syracuse_step_operatorP_norm_asymptotic_sharpness`.

Pure `Finset`/`Real`/`Complex` base module for Wave 137 (`SB #759`). Makes no claim that the
Collatz conjecture, Wall 3 (`Q1`), or `p5_twin` is closed.
-/

namespace CollatzAnalytic
open Finset Complex Filter Topology
open scoped BigOperators

private lemma univCN_pow_M_eq (p M : ℕ) (hM : 2 ≤ M) : p ^ M = p * p ^ (M - 1) := by conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
private lemma univCN_fin_dvd_eq {p n : ℕ} (hn : n ≤ p) (a b : Fin n) : (p : ℤ) ∣ ((a.1 : ℤ) - b.1) ↔ a = b :=
  ⟨fun ⟨q, hq⟩ => Fin.ext (by have := a.2; have := b.2; rcases lt_trichotomy q 0 with h | h | h <;> nlinarith), fun h => by subst h; simp⟩
private lemma univCN_eZ_orthog {p : ℕ} (hp : 0 < p) (j k : Fin (p - 1)) : ∑ r : Fin p, eZ p (((j.1 : ℤ) - k.1) * r.1) = if j = k then (p : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun r => eZ p (((j.1 : ℤ) - k.1) * r)) p, eZ_geom_sum hp]; by_cases h : j = k <;> simp [h, univCN_fin_dvd_eq (p := p) (n := p - 1) (by omega) j k]
private lemma univCN_sqrt_inv_sq {p : ℕ} (hp : 0 < p) : (1 / (Real.sqrt (p : ℝ) : ℂ)) * (1 / (Real.sqrt (p : ℝ) : ℂ)) = 1 / (p : ℂ) := by
  have hs : (Real.sqrt (p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast hp)).ne'
  field_simp [hs]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by exact_mod_cast hp.le)]; norm_cast; exact (div_self (by exact_mod_cast hp.ne')).symm
private lemma univCN_pow_mod_pred {p : ℕ} (hp : 2 ≤ p) (k : ℕ) : p ^ k % (p - 1) = 1 % (p - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp1 : p % (p - 1) = 1 % (p - 1) := by have h := Nat.add_mod_right 1 (p - 1); rwa [show 1 + (p - 1) = p by omega] at h
    rw [pow_succ, Nat.mul_mod, ih, hp1, ← Nat.mul_mod, one_mul]
private lemma univCN_fibre_eq {p M w₁ : ℕ} (hp : p.Prime) (hM : 2 ≤ M) (hw₁ : w₁ ∈ unitModPPow p M) :
    (unitModPPow p M).filter (fun w₂ => w₁ % p ^ (M - 1) = w₂ % p ^ (M - 1)) =
      (Finset.range p).image fun k => w₁ % p ^ (M - 1) + k * p ^ (M - 1) := by
  set r := w₁ % p ^ (M - 1); have hpM := univCN_pow_M_eq p M hM; have hr_lt := Nat.mod_lt w₁ (pow_pos hp.pos (M - 1))
  have hr_nd : ¬ (p ∣ r) := fun hd => ((univP_mem_unitModPPow_iff hp).mp hw₁).2 (by
    rw [← Nat.div_add_mod w₁ (p ^ (M - 1))]; exact dvd_add (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _) hd)
  ext w₂; simp only [Finset.mem_filter, univP_mem_unitModPPow_iff hp, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨⟨hlt, _⟩, hm⟩ => ⟨w₂ / p ^ (M - 1), Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← hpM]), by linarith [Nat.div_add_mod w₂ (p ^ (M - 1))]⟩,
    fun ⟨k, hk, h⟩ => h ▸ ⟨⟨lt_of_lt_of_le (Nat.add_lt_add_right hr_lt _) (by rw [hpM]; linarith [Nat.mul_le_mul_right (p ^ (M - 1)) (Nat.succ_le_of_lt hk), show (k + 1) * p ^ (M - 1) = k * p ^ (M - 1) + p ^ (M - 1) by ring]),
      fun hd => hr_nd ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) k)).mp hd)⟩, by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]⟩⟩
private noncomputable def univCN_cInv (p M : ℕ) (hp : p.Prime) (c : ℤ) (hc : ¬ ((p : ℤ) ∣ c)) : ℕ :=
  Classical.choose (univP_exists_inv hp (univP_ndvd_emod_toNat hp (Nat.succ_pos M) c hc) (n := M + 1))
private lemma univCN_cInv_spec {p M : ℕ} (hp : p.Prime) (c : ℤ) (hc : ¬ ((p : ℤ) ∣ c)) :
    (c.emod (p ^ (M + 1) : ℤ)).toNat * univCN_cInv p M hp c hc ≡ 1 [MOD p ^ (M + 1)] := Classical.choose_spec (univP_exists_inv hp (univP_ndvd_emod_toNat hp (Nat.succ_pos M) c hc) (n := M + 1))
private lemma univCN_cInv_ndvd {p M : ℕ} (hp : p.Prime) (c : ℤ) (hc : ¬ ((p : ℤ) ∣ c)) : ¬ (p ∣ univCN_cInv p M hp c hc) := univP_inv_ndvd hp (Nat.succ_pos M) (univCN_cInv_spec hp c hc)
private noncomputable def univCN_uOf (p M : ℕ) (hp : p.Prime) (c : ℤ) (hc : ¬ ((p : ℤ) ∣ c)) (w : ℕ) : ℕ := ((p * (w : ℤ) + c).emod (p ^ (M + 1) : ℤ)).toNat * univCN_cInv p M hp c hc
private lemma univCN_yOf_ndvd {p M : ℕ} (hp : p.Prime) (c : ℤ) (hc : ¬ ((p : ℤ) ∣ c)) (w : ℕ) :
    ¬ (p ∣ ((p * (w : ℤ) + c).emod (p ^ (M + 1) : ℤ)).toNat) := univP_ndvd_emod_toNat hp (Nat.succ_pos M) _ fun hd => hc ((dvd_add_right (dvd_mul_right (p : ℤ) w)).mp hd)
private lemma univCN_uOf_inj {p M : ℕ} (hp : p.Prime) (c : ℤ) (hc : ¬ ((p : ℤ) ∣ c)) :
    Set.InjOn (fun w => univCN_uOf p M hp c hc w % p ^ (M + 1)) (unitModPPow p M : Set ℕ) := by
  have hm : ∀ w, (univCN_uOf p M hp c hc w : ℤ) * ((c.emod (p ^ (M + 1) : ℤ)).toNat : ℤ) ≡
      p * (w : ℤ) + c [ZMOD (p ^ (M + 1) : ℤ)] := fun w => by
    have hcv : ((c.emod (p ^ (M + 1) : ℤ)).toNat : ℤ) * (univCN_cInv p M hp c hc : ℤ) ≡ 1 [ZMOD (p ^ (M + 1) : ℤ)] := by
      exact_mod_cast univCN_cInv_spec hp c hc
    unfold univCN_uOf; rw [Nat.cast_mul]
    calc _ = (((p * (w : ℤ) + c).emod (p ^ (M + 1) : ℤ)).toNat : ℤ) *
            (((c.emod (p ^ (M + 1) : ℤ)).toNat : ℤ) * (univCN_cInv p M hp c hc : ℤ)) := by ring
      _ ≡ (p * (w : ℤ) + c) * 1 [ZMOD (p ^ (M + 1) : ℤ)] := (univP_emod_toNat_modEq hp (M + 1) _).mul hcv
      _ = _ := mul_one _
  intro w₁ hw₁ w₂ hw₂ heq
  rcases Int.modEq_iff_dvd.mp ((hm w₁).symm.trans (((Int.natCast_modEq_iff.mpr heq).mul_right _).trans (hm w₂))) with ⟨k, hk⟩
  have hd : (p : ℤ) ^ (M + 1) ∣ p * ((w₂ : ℤ) - w₁) := ⟨k, by linarith⟩; rw [pow_succ'] at hd
  have hmod : w₁ % p ^ M = w₂ % p ^ M := Int.natCast_modEq_iff.mp
    (Int.modEq_iff_dvd.mpr ((mul_dvd_mul_iff_left (by exact_mod_cast hp.pos.ne' : (p : ℤ) ≠ 0)).mp hd))
  rwa [Nat.mod_eq_of_lt ((univP_mem_unitModPPow_iff hp).mp hw₁).1, Nat.mod_eq_of_lt ((univP_mem_unitModPPow_iff hp).mp hw₂).1] at hmod
private lemma univCN_uOf_props {p M : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hM : 2 ≤ M)
    (c : ℤ) (hc : ¬ ((p : ℤ) ∣ c)) (w : ℕ) (hw : ¬ (p ∣ w)) :
    ¬ (p ∣ univCN_uOf p M hp c hc w) ∧ univCN_uOf p M hp c hc w % p = 1 ∧ univCN_uOf p M hp c hc w % p ^ 2 ≠ 1 ∧
      (p - 1) ∣ dlogPPow p (M + 1) (univCN_uOf p M hp c hc w) ∧ ¬ (p ∣ dlogPPow p (M + 1) (univCN_uOf p M hp c hc w) / (p - 1)) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hnd := univP_ndvd_mul hp (univCN_yOf_ndvd (M := M) hp c hc w) (univCN_cInv_ndvd (M := M) hp c hc)
  have hp2n : p ^ 2 ∣ p ^ (M + 1) := Nat.pow_dvd_pow p (by omega); have hp2z : (p ^ 2 : ℤ) ∣ (p ^ (M + 1) : ℤ) := by exact_mod_cast hp2n
  have hu2 : (univCN_uOf p M hp c hc w : ℤ) ≡ (p : ℤ) * w * univCN_cInv p M hp c hc + 1 [ZMOD (p ^ 2 : ℤ)] := by
    unfold univCN_uOf; rw [Nat.cast_mul]
    calc _ ≡ ((p : ℤ) * w + c) * univCN_cInv p M hp c hc [ZMOD (p ^ 2 : ℤ)] := ((univP_emod_toNat_modEq hp (M + 1) _).of_dvd hp2z).mul_right _
      _ = (p : ℤ) * w * univCN_cInv p M hp c hc + c * univCN_cInv p M hp c hc := by ring
      _ ≡ (p : ℤ) * w * univCN_cInv p M hp c hc + ((c.emod (p ^ (M + 1) : ℤ)).toNat : ℤ) * univCN_cInv p M hp c hc [ZMOD (p ^ 2 : ℤ)] :=
            Int.ModEq.add_left _ (((univP_emod_toNat_modEq hp (M + 1) c).of_dvd hp2z).symm.mul_right _)
      _ ≡ _ [ZMOD (p ^ 2 : ℤ)] := Int.ModEq.add_left _ (Int.natCast_modEq_iff.mpr ((univCN_cInv_spec hp c hc).of_dvd hp2n))
  have hm1 : univCN_uOf p M hp c hc w ≡ 1 [MOD p] := Int.natCast_modEq_iff.mp
    ((hu2.of_dvd (dvd_pow_self (p : ℤ) (by decide))).trans (Int.modEq_iff_dvd.mpr ⟨-(w * univCN_cInv p M hp c hc), by ring⟩))
  have hne2 : univCN_uOf p M hp c hc w % p ^ 2 ≠ 1 := fun h1 => by
    have h1m : univCN_uOf p M hp c hc w ≡ 1 [MOD p ^ 2] := by change _ = 1 % p ^ 2; rw [Nat.mod_eq_of_lt (by nlinarith : 1 < p ^ 2)]; exact h1
    rcases Int.modEq_iff_dvd.mp (hu2.symm.trans (Int.natCast_modEq_iff.mpr h1m)) with ⟨k, hk⟩
    have hd : (p : ℤ) ^ 2 ∣ (p : ℤ) * (w * univCN_cInv p M hp c hc) := ⟨-k, by push_cast at hk; linarith⟩; rw [sq] at hd
    exact univP_ndvd_mul hp hw (univCN_cInv_ndvd hp c hc)
      (Int.natCast_dvd_natCast.mp (by exact_mod_cast (mul_dvd_mul_iff_left (by exact_mod_cast hp.pos.ne' : (p : ℤ) ≠ 0)).mp hd))
  have hpw := (univP_two_pow_dlogPPow hp hp_odd hord (Nat.succ_pos M) hnd).of_dvd hp2n
  change 2 ^ dlogPPow p (M + 1) (univCN_uOf p M hp c hc w) ≡ univCN_uOf p M hp c hc w [MOD p ^ 2] at hpw
  have hdvd_pm1 : (p - 1) ∣ dlogPPow p (M + 1) (univCN_uOf p M hp c hc w) := by
    simpa [pow_zero] using (order_two_mod_p_pow hp hp_odd hord 1 le_rfl _).mp
      (by simpa [pow_one] using (hpw.of_dvd (dvd_pow_self p (by decide))).trans hm1)
  refine ⟨hnd, by change _ = 1 % p at hm1; rwa [Nat.mod_eq_of_lt hp.one_lt] at hm1, hne2, hdvd_pm1, fun hd => hne2 ?_⟩
  have hmul_d : (p - 1) * p ^ (2 - 1) ∣ dlogPPow p (M + 1) (univCN_uOf p M hp c hc w) := by
    rcases hdvd_pm1 with ⟨s, hs⟩; rw [hs] at hd ⊢; rcases hd with ⟨t, ht⟩
    exact ⟨t, by rw [show 2 - 1 = 1 by decide, pow_one, show s = p * t by simpa [Nat.mul_div_cancel_left _ (by omega : 0 < p - 1)] using ht]; ring⟩
  have htr : univCN_uOf p M hp c hc w ≡ 1 [MOD p ^ 2] := hpw.symm.trans ((order_two_mod_p_pow hp hp_odd hord 2 (by decide) _).mpr hmul_d)
  change _ = 1 % p ^ 2 at htr; rwa [Nat.mod_eq_of_lt (by nlinarith : 1 < p ^ 2)] at htr
private lemma univCN_chi_mul_inv_conj {p M : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (c : ℤ) (hc : ¬ ((p : ℤ) ∣ c)) (m' w : ℕ) :
    chiPPow p (M + 1) m' (c.emod (p ^ (M + 1) : ℤ)).toNat *
      starRingEnd ℂ (chiPPow p (M + 1) m' ((p * (w : ℤ) + c).emod (p ^ (M + 1) : ℤ)).toNat) =
      starRingEnd ℂ (chiPPow p (M + 1) m' (univCN_uOf p M hp c hc w)) := by
  have hcn := univP_ndvd_emod_toNat hp (Nat.succ_pos M) c hc; have hvn := univCN_cInv_ndvd (M := M) hp c hc
  have hm := univP_chiPPow_mul hp hp_odd hord (Nat.succ_pos M) (m := m') hcn hvn
  have hone : chiPPow p (M + 1) m' 1 = 1 := by
    have hdl : dlogPPow p (M + 1) 1 = 0 := by
      have h0 := univP_dlogPPow_eq_of_pow_modEq hp hp_odd hord (Nat.succ_pos M) hp.not_dvd_one (j := 0) (by simp [Nat.ModEq])
      change _ % _ = 0 % _ at h0; rwa [Nat.mod_eq_of_lt (univP_dlogPPow_lt hp hp_odd hord (Nat.succ_pos M) hp.not_dvd_one), Nat.zero_mod] at h0
    simp [chiPPow, hdl, eZ_zero]
  rw [univP_chiPPow_mod_eq hp hp_odd hord (Nat.succ_pos M) (univP_ndvd_mul hp hcn hvn) (univCN_cInv_spec hp c hc), hone] at hm
  have h1 : chiPPow p (M + 1) m' (c.emod (p ^ (M + 1) : ℤ)).toNat = starRingEnd ℂ (chiPPow p (M + 1) m' (univCN_cInv p M hp c hc)) := by
    calc _ = chiPPow p (M + 1) m' _ * (chiPPow p (M + 1) m' (univCN_cInv p M hp c hc) * starRingEnd ℂ (chiPPow p (M + 1) m' (univCN_cInv p M hp c hc))) := by rw [univP_chiPPow_mul_conj, mul_one]
      _ = _ := by rw [← mul_assoc, ← hm, one_mul]
  unfold univCN_uOf; rw [h1, ← map_mul, mul_comm (chiPPow p (M + 1) m' _), ← univP_chiPPow_mul hp hp_odd hord (Nat.succ_pos M) (m := m') (univCN_yOf_ndvd (M := M) hp c hc w) hvn]

/-! ## Section 1: `p(p - 1)`-Mode Coset Indexing and Bijection -/

/-- Canonical `p(p - 1)`-mode coset index `m' = (m0 + r * p^(M - 1) + j * p^M) % ((p - 1) * p^M)`. -/
def cosetPIdx (p M m0 : ℕ) (r : Fin p) (j : Fin (p - 1)) : ℕ := (m0 + r.1 * p ^ (M - 1) + j.1 * p ^ M) % ((p - 1) * p ^ M)
private lemma univCN_cosetPIdx_mod_pred {p M m0 : ℕ} (_hp : p.Prime) (_hp_odd : p % 2 = 1) (hM : 2 ≤ M)
    (r : Fin p) (j : Fin (p - 1)) : cosetPIdx p M m0 r j % p ^ (M - 1) = m0 % p ^ (M - 1) := by
  unfold cosetPIdx; have hpM := univCN_pow_M_eq p M hM
  rw [Nat.mod_mod_of_dvd _ ⟨p * (p - 1), by rw [hpM]; ring⟩,
    show m0 + r.1 * p ^ (M - 1) + j.1 * p ^ M = m0 + (r.1 + p * j.1) * p ^ (M - 1) by rw [hpM]; ring, Nat.add_mul_mod_self_right]
private lemma univCN_cosetPIdx_div_pred_mod {p M m0 : ℕ} (hp : p.Prime) (_hp_odd : p % 2 = 1) (hM : 2 ≤ M)
    (hm0 : m0 < p ^ (M - 1)) (r : Fin p) (j : Fin (p - 1)) : (cosetPIdx p M m0 r j / p ^ (M - 1)) % p = r.1 := by
  unfold cosetPIdx; have hpM := univCN_pow_M_eq p M hM
  rw [show m0 + r.1 * p ^ (M - 1) + j.1 * p ^ M = m0 + (r.1 + p * j.1) * p ^ (M - 1) by rw [hpM]; ring,
    show (p - 1) * p ^ M = p ^ (M - 1) * (p * (p - 1)) by rw [hpM]; ring,
    Nat.mod_mul_right_div_self, Nat.add_mul_div_right _ _ (pow_pos hp.pos _), Nat.div_eq_of_lt hm0, zero_add,
    Nat.mod_mod_of_dvd _ (dvd_mul_right p (p - 1)), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
private lemma univCN_cosetPIdx_mod_M {p M m0 : ℕ} (_hp : p.Prime) (hM : 2 ≤ M) (hm0 : m0 < p ^ (M - 1))
    (r : Fin p) (j : Fin (p - 1)) : cosetPIdx p M m0 r j % p ^ M = m0 + r.1 * p ^ (M - 1) := by
  unfold cosetPIdx; have hpM := univCN_pow_M_eq p M hM
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_left _ (p - 1)), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
  have h1 : (r.1 + 1) * p ^ (M - 1) ≤ p * p ^ (M - 1) := Nat.mul_le_mul_right _ r.2
  rw [hpM]; linarith [show (r.1 + 1) * p ^ (M - 1) = r.1 * p ^ (M - 1) + p ^ (M - 1) by ring]
private lemma univCN_cosetPIdx_inj {p M m0 : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 2 ≤ M)
    (hm0 : m0 ∈ unitModPPow p (M - 1)) : Function.Injective (fun q : Fin p × Fin (p - 1) => cosetPIdx p M m0 q.1 q.2) := by
  rintro ⟨r1, j1⟩ ⟨r2, j2⟩ heq; have hm0_lt := ((univP_mem_unitModPPow_iff hp).mp hm0).1
  have hr_eq : r1 = r2 := Fin.ext (by
    have h1 := congrArg (fun x => (x / p ^ (M - 1)) % p) heq; dsimp only at h1
    rwa [univCN_cosetPIdx_div_pred_mod hp hp_odd hM hm0_lt r1 j1, univCN_cosetPIdx_div_pred_mod hp hp_odd hM hm0_lt r2 j2] at h1)
  subst hr_eq; have h1 := congrArg (· % (p - 1)) heq; dsimp only at h1; unfold cosetPIdx at h1
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right (p - 1) _), Nat.mod_mod_of_dvd _ (dvd_mul_right (p - 1) _)] at h1
  have hred : ∀ j : Fin (p - 1), (m0 + r1.1 * p ^ (M - 1) + j.1 * p ^ M) % (p - 1) = (m0 + r1.1 + j.1) % (p - 1) := fun j => by
    rw [Nat.add_mod, Nat.add_mod m0, Nat.mul_mod r1.1, univCN_pow_mod_pred hp.two_le (M - 1), Nat.mul_mod j.1,
      univCN_pow_mod_pred hp.two_le M, ← Nat.mul_mod, mul_one, ← Nat.mul_mod, mul_one]; simp [Nat.add_mod]
  rw [hred j1, hred j2] at h1
  have hj := Nat.ModEq.add_left_cancel' (m0 + r1.1) h1
  rw [Nat.ModEq, Nat.mod_eq_of_lt j1.2, Nat.mod_eq_of_lt j2.2] at hj; exact Prod.ext rfl (Fin.ext hj)
private lemma univCN_cosetP_disjoint {p M : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 2 ≤ M) :
    Set.PairwiseDisjoint (unitModPPow p (M - 1) : Set ℕ) fun m0 =>
      (Finset.univ : Finset (Fin p × Fin (p - 1))).image fun q => cosetPIdx p M m0 q.1 q.2 := by
  intro a ha b hb hab; change Disjoint _ _; rw [Finset.disjoint_left]; intro x hxa hxb
  rcases Finset.mem_image.mp hxa with ⟨⟨r1, j1⟩, _, rfl⟩; rcases Finset.mem_image.mp hxb with ⟨⟨r2, j2⟩, _, heq⟩
  have hm := congrArg (· % p ^ (M - 1)) heq.symm
  rw [univCN_cosetPIdx_mod_pred hp hp_odd hM, univCN_cosetPIdx_mod_pred hp hp_odd hM,
    Nat.mod_eq_of_lt ((univP_mem_unitModPPow_iff hp).mp ha).1, Nat.mod_eq_of_lt ((univP_mem_unitModPPow_iff hp).mp hb).1] at hm; exact hab hm
/-- Exact bijection decomposing `primModesPPow p (M + 1)` into disjoint `p(p - 1)`-mode cosets. -/
theorem primModesPPow_coset_bijection {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (M : ℕ) (hM : 2 ≤ M) :
    primModesPPow p (M + 1) = (unitModPPow p (M - 1)).biUnion fun m0 =>
      (Finset.univ : Finset (Fin p × Fin (p - 1))).image fun q => cosetPIdx p M m0 q.1 q.2 :=
  (Finset.eq_of_subset_of_card_le
    (fun _ hm' => by
      rcases Finset.mem_biUnion.mp hm' with ⟨m0, hm0, hmem⟩; rcases Finset.mem_image.mp hmem with ⟨⟨r, j⟩, _, rfl⟩
      rw [univP_mem_primModesPPow_iff, Nat.add_sub_cancel]
      refine ⟨Nat.mod_lt _ (Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos M)), fun hd => ?_⟩
      have hpd : p ∣ p ^ (M - 1) := dvd_pow_self p (by omega)
      have hm := congrArg (· % p) (univCN_cosetPIdx_mod_pred hp hp_odd hM (m0 := m0) r j)
      rw [Nat.mod_mod_of_dvd _ hpd, Nat.mod_mod_of_dvd _ hpd, Nat.dvd_iff_mod_eq_zero.mp hd] at hm
      exact ((univP_mem_unitModPPow_iff hp).mp hm0).2 (Nat.dvd_of_mod_eq_zero hm.symm))
    (by
      rw [Finset.card_biUnion (univCN_cosetP_disjoint hp hp_odd hM), Finset.sum_congr rfl fun m0 hm0 =>
          show ((Finset.univ : Finset (Fin p × Fin (p - 1))).image fun q => cosetPIdx p M m0 q.1 q.2).card = p * (p - 1) by
            rw [Finset.card_image_of_injective _ (univCN_cosetPIdx_inj hp hp_odd hM hm0)]; simp,
        Finset.sum_const, smul_eq_mul, card_unitModPPow p (M - 1) hp (by omega), card_primModesPPow p (M + 1) hp (by omega),
        show (p - 1) * p ^ (M - 1 - 1) * (p * (p - 1)) = (p - 1) ^ 2 * p ^ (M + 1 - 2) by
          rw [show M + 1 - 2 = (M - 1 - 1) + 1 by omega, pow_succ']; ring])).symm
private lemma univCN_chi_cosetP {p M m0 u : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hM : 2 ≤ M)
    (r : Fin p) (j : Fin (p - 1)) (hd : (p - 1) ∣ dlogPPow p (M + 1) u) :
    chiPPow p (M + 1) (cosetPIdx p M m0 r j) u =
      chiPPow p (M + 1) m0 u * eZ p ((r.1 : ℤ) * (dlogPPow p (M + 1) u / (p - 1) : ℕ)) := by
  unfold chiPPow; simp only [Nat.add_sub_cancel]; set d := dlogPPow p (M + 1) u; set s := d / (p - 1)
  have hmod : (cosetPIdx p M m0 r j : ℤ) * d ≡
      (m0 : ℤ) * d + (((p - 1) * p ^ (M - 1) : ℕ) : ℤ) * ((r.1 : ℤ) * s) [ZMOD (((p - 1) * p ^ M : ℕ) : ℤ)] := by
    refine ((Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)).mul_right d).trans ?_
    rw [show (d : ℤ) = ((p - 1 : ℕ) : ℤ) * s by exact_mod_cast (Nat.mul_div_cancel' hd).symm]
    exact Int.modEq_iff_dvd.mpr ⟨-(j.1 * s), by push_cast; ring⟩
  refine (eZ_modEq (Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos M)) hmod).trans ?_
  rw [eZ_add]; congr 1; rw [show (p - 1) * p ^ M = p * ((p - 1) * p ^ (M - 1)) by rw [univCN_pow_M_eq p M hM]; ring]
  exact eZ_div_mul p ((p - 1) * p ^ (M - 1)) (Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)) _

/-! ## Section 2: Range Zero-Sum Decomposition and Hermitian Toeplitz Reduction -/

/-- Exact range decomposition of `G_{M, c}^{(p)}`: `j`-invariant and zero `r`-sum per coset. -/
theorem range_GP_coset_zero_sum_decomp {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (M : ℕ) (hM : 2 ≤ M) (c : ℤ) (hc : ¬ ((p : ℤ) ∣ c)) (f : ℕ → ℂ) :
    let y : ℕ → ℂ := fun m' => ∑ m ∈ primModesPPow p M, syracuseCouplingGP p M c m' m * f m
    let zvec : ℕ → ℂ := fun m' => chiPPow p (M + 1) m' (c.emod (p ^ (M + 1) : ℤ)).toNat * y m'
    (∀ m', ‖zvec m'‖ = ‖y m'‖) ∧
    (∀ m0 ∈ unitModPPow p (M - 1), ∀ (r : Fin p) (j : Fin (p - 1)), zvec (cosetPIdx p M m0 r j) = zvec (cosetPIdx p M m0 r ⟨0, by have := hp.two_le; omega⟩)) ∧
    (∀ m0 ∈ unitModPPow p (M - 1), ∀ j : Fin (p - 1), ∑ r : Fin p, zvec (cosetPIdx p M m0 r j) = 0) := by
  let y : ℕ → ℂ := fun m' => ∑ m ∈ primModesPPow p M, syracuseCouplingGP p M c m' m * f m
  let zvec : ℕ → ℂ := fun m' => chiPPow p (M + 1) m' (c.emod (p ^ (M + 1) : ℤ)).toNat * y m'
  let qC : ℂ := 1 / (((p - 1) * p ^ (M - 1) : ℕ) : ℂ)
  have hz_rw : ∀ m', zvec m' = qC * ∑ w ∈ unitModPPow p M, (∑ m ∈ primModesPPow p M, chiPPow p M m w * f m) *
      starRingEnd ℂ (chiPPow p (M + 1) m' (univCN_uOf p M hp c hc w)) := fun m' => by
    change chiPPow p (M + 1) m' _ * (∑ m ∈ primModesPPow p M, syracuseCouplingGP p M c m' m * f m) = _
    have hst : ∀ m ∈ primModesPPow p M, chiPPow p (M + 1) m' (c.emod (p ^ (M + 1) : ℤ)).toNat * (syracuseCouplingGP p M c m' m * f m) =
        qC * ∑ w ∈ unitModPPow p M, (chiPPow p M m w * f m) * starRingEnd ℂ (chiPPow p (M + 1) m' (univCN_uOf p M hp c hc w)) := fun m _ => by
      unfold syracuseCouplingGP; change chiPPow p (M + 1) m' _ * (qC * (∑ w ∈ unitModPPow p M, chiPPow p M m w * _) * f m) = _
      rw [show chiPPow p (M + 1) m' (c.emod (p ^ (M + 1) : ℤ)).toNat * (qC * (∑ w ∈ unitModPPow p M, chiPPow p M m w *
              starRingEnd ℂ (chiPPow p (M + 1) m' ((p * (w : ℤ) + c).emod (p ^ (M + 1) : ℤ)).toNat)) * f m) =
          qC * ((chiPPow p (M + 1) m' (c.emod (p ^ (M + 1) : ℤ)).toNat * ∑ w ∈ unitModPPow p M, chiPPow p M m w *
              starRingEnd ℂ (chiPPow p (M + 1) m' ((p * (w : ℤ) + c).emod (p ^ (M + 1) : ℤ)).toNat)) * f m) by ring,
        Finset.mul_sum, Finset.sum_mul]
      exact congrArg (qC * ·) (Finset.sum_congr rfl fun w _ => by rw [← univCN_chi_mul_inv_conj hp hp_odd hord c hc m' w]; ring)
    rw [Finset.mul_sum, Finset.sum_congr rfl hst, ← Finset.mul_sum, Finset.sum_comm]
    exact congrArg (qC * ·) (Finset.sum_congr rfl fun _ _ => (Finset.sum_mul ..).symm)
  exact ⟨fun m' => by change ‖chiPPow p (M + 1) m' _ * y m'‖ = ‖y m'‖; rw [norm_mul, univP_norm_chiPPow, one_mul],
    (fun m0 _ r j => by change zvec _ = zvec _; rw [hz_rw, hz_rw]; exact congrArg _ (Finset.sum_congr rfl fun w hw => by
      have hd := (univCN_uOf_props hp hp_odd hord hM c hc w ((univP_mem_unitModPPow_iff hp).mp hw).2).2.2.2.1
      rw [univCN_chi_cosetP hp hp_odd hM r j hd, univCN_chi_cosetP hp hp_odd hM r ⟨0, by have := hp.two_le; omega⟩ hd])),
    fun m0 _ j => by
      change ∑ r : Fin p, zvec (cosetPIdx p M m0 r j) = 0; simp_rw [hz_rw]; rw [← Finset.mul_sum, Finset.sum_comm]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w hw => ?_)
      obtain ⟨_, _, _, hd, hnd⟩ := univCN_uOf_props hp hp_odd hord hM c hc w ((univP_mem_unitModPPow_iff hp).mp hw).2
      set s := dlogPPow p (M + 1) (univCN_uOf p M hp c hc w) / (p - 1)
      have hnd_z : ¬ ((p : ℤ) ∣ -(s : ℤ)) := fun h => hnd (Int.natCast_dvd_natCast.mp (dvd_neg.mp h))
      rw [Finset.sum_congr rfl fun r _ => show (∑ m ∈ primModesPPow p M, chiPPow p M m w * f m) *
            starRingEnd ℂ (chiPPow p (M + 1) (cosetPIdx p M m0 r j) (univCN_uOf p M hp c hc w)) =
          ((∑ m ∈ primModesPPow p M, chiPPow p M m w * f m) *
            starRingEnd ℂ (chiPPow p (M + 1) m0 (univCN_uOf p M hp c hc w))) * eZ p (-(s : ℤ) * r.1) by
          rw [univCN_chi_cosetP hp hp_odd hM r j hd, map_mul, eZ_conj, mul_assoc, show -(↑↑r * ↑(dlogPPow p (M + 1) (univCN_uOf p M hp c hc w) / (p - 1)) : ℤ) = -(s : ℤ) * r.1 by rw [neg_mul, mul_comm]],
        ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun r => eZ p (-(s : ℤ) * r)) p, eZ_geom_sum hp.pos, ite_eq_right hnd_z, mul_zero]⟩

private lemma univCN_dft_quad_c {p : ℕ} (hp : 0 < p) (x : Fin p → ℂ) (hx : ∑ r : Fin p, x r = 0)
    (w : Fin (p - 1) → ℂ) (hw : ∀ k : Fin (p - 1), w k = (1 / (Real.sqrt (p : ℝ) : ℂ)) * ∑ r : Fin p, eZ p ((k.1 + 1 : ℤ) * r.1) * x r)
    (g : Fin p → ℝ) :
    ((∑ r : Fin p, g r * ‖x r‖ ^ 2 : ℝ) : ℂ) = ∑ j : Fin (p - 1), ∑ k : Fin (p - 1), starRingEnd ℂ (w j) *
      ((1 / (p : ℂ)) * ∑ r : Fin p, (g r : ℂ) * eZ p (((j.1 : ℤ) - k.1) * r.1)) * w k := by
  have hinv_x : ∀ r : Fin p, x r = (1 / (Real.sqrt (p : ℝ) : ℂ)) * ∑ k : Fin (p - 1), eZ p (-((k.1 + 1 : ℤ) * r.1)) * w k := fun r => by
    have hgeom : ∀ s : Fin p, ∑ k ∈ Finset.range (p - 1), eZ p (((k : ℤ) + 1) * ((s.1 : ℤ) - r.1)) = (if s = r then (p : ℂ) else 0) - 1 := fun s => by
      have hg := eZ_geom_sum hp ((s.1 : ℤ) - r.1)
      have hsp : ∑ k ∈ Finset.range p, eZ p (((s.1 : ℤ) - r.1) * k) = 1 + ∑ k ∈ Finset.range (p - 1), eZ p (((k : ℤ) + 1) * ((s.1 : ℤ) - r.1)) := by
        have hp_eq : ∑ k ∈ Finset.range p, eZ p (((s.1 : ℤ) - r.1) * k) = ∑ k ∈ Finset.range ((p - 1) + 1), eZ p (((s.1 : ℤ) - r.1) * k) := by rw [Nat.sub_add_cancel hp]
        rw [hp_eq, Finset.sum_range_succ']; simp only [Nat.cast_zero, mul_zero, eZ_zero, add_comm]
        exact congrArg (1 + ·) (Finset.sum_congr rfl fun k _ => by congr 1; push_cast; ring)
      have hd := univCN_fin_dvd_eq (p := p) (n := p) le_rfl s r; rw [hsp] at hg
      by_cases h : s = r <;> [simp only [h, ↓reduceIte, sub_self, dvd_zero] at hg ⊢; simp only [h, ↓reduceIte, mt hd.mp h] at hg ⊢] <;> linear_combination hg
    have hstep : ∀ k : Fin (p - 1), (1 / (Real.sqrt (p : ℝ) : ℂ)) * (eZ p (-((k.1 + 1 : ℤ) * r.1)) * w k) =
        (1 / (p : ℂ)) * ∑ s : Fin p, x s * eZ p (((k.1 : ℤ) + 1) * ((s.1 : ℤ) - r.1)) := fun k => by
      rw [hw k, mul_left_comm (eZ p _), ← mul_assoc, univCN_sqrt_inv_sq hp]
      refine congrArg ((1 / (p : ℂ)) * ·) ((Finset.mul_sum ..).trans (Finset.sum_congr rfl fun s _ => ?_))
      rw [show eZ p (-((k.1 + 1 : ℤ) * r.1)) * (eZ p ((k.1 + 1 : ℤ) * s.1) * x s) =
        x s * (eZ p (-((k.1 + 1 : ℤ) * r.1)) * eZ p ((k.1 + 1 : ℤ) * s.1)) by ring, ← eZ_add]; congr 2; ring
    rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ => hstep k, ← Finset.mul_sum, Finset.sum_comm,
      Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => eZ p (((k : ℤ) + 1) * ((s.1 : ℤ) - r.1))) (p - 1), hgeom s, mul_sub, mul_one],
      Finset.sum_sub_distrib, hx, sub_zero,
      Finset.sum_congr rfl fun s _ => show x s * (if s = r then (p : ℂ) else 0) = if s = r then x r * p else 0 by by_cases h : s = r <;> simp [h],
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ r)]; field_simp [show (p : ℂ) ≠ 0 by exact_mod_cast hp.ne']
  have hnsq : ∀ r : Fin p, ((‖x r‖ ^ 2 : ℝ) : ℂ) = (1 / (p : ℂ)) * ∑ j : Fin (p - 1), ∑ k : Fin (p - 1),
      starRingEnd ℂ (w j) * w k * eZ p (((j.1 : ℤ) - k.1) * r.1) := fun r => by
    rw [c_norm_sq_eq, hinv_x r, map_mul, map_sum, show starRingEnd ℂ (1 / (Real.sqrt (p : ℝ) : ℂ)) = 1 / (Real.sqrt (p : ℝ) : ℂ) by rw [map_div₀, map_one, Complex.conj_ofReal],
      mul_mul_mul_comm, univCN_sqrt_inv_sq hp, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by
        rw [map_mul, eZ_conj, neg_neg, show eZ p (((j.1 : ℤ) + 1) * r.1) * starRingEnd ℂ (w j) * (eZ p (-(((k.1 : ℤ) + 1) * r.1)) * w k) =
          starRingEnd ℂ (w j) * w k * (eZ p (((j.1 : ℤ) + 1) * r.1) * eZ p (-(((k.1 : ℤ) + 1) * r.1))) by ring, ← eZ_add]; congr 2; ring)
  rw [Complex.ofReal_sum]
  calc _ = ∑ r : Fin p, ∑ j : Fin (p - 1), ∑ k : Fin (p - 1), (1 / (p : ℂ)) * (starRingEnd ℂ (w j) * w k * ((g r : ℂ) * eZ p (((j.1 : ℤ) - k.1) * r.1))) :=
        Finset.sum_congr rfl fun r _ => by
          rw [Complex.ofReal_mul, hnsq r, show (g r : ℂ) * ((1 / (p : ℂ)) * ∑ j : Fin (p - 1), ∑ k : Fin (p - 1),
              starRingEnd ℂ (w j) * w k * eZ p (((j.1 : ℤ) - k.1) * r.1)) =
            ∑ j : Fin (p - 1), (1 / (p : ℂ)) * ((g r : ℂ) * ∑ k : Fin (p - 1), starRingEnd ℂ (w j) * w k * eZ p (((j.1 : ℤ) - k.1) * r.1)) by
              rw [← mul_assoc, mul_comm (g r : ℂ), mul_assoc, Finset.mul_sum, Finset.mul_sum]]
          exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- Exact `(p - 1) × (p - 1)` Hermitian Toeplitz reduction for zero-sum vectors `x : Fin p → ℂ`. -/
theorem cosetP_hermitian_toeplitz_quadform {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (θ₀ : ℝ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (x : Fin p → ℂ) (hx : ∑ r : Fin p, x r = 0) :
    let w : Fin (p - 1) → ℂ := fun k => (1 / (Real.sqrt (p : ℝ) : ℂ)) * ∑ r : Fin p, eZ p ((k.1 + 1 : ℤ) * r.1) * x r
    (∑ r : Fin p, ‖x r‖ ^ 2 = ∑ k : Fin (p - 1), ‖w k‖ ^ 2) ∧ (∑ r : Fin p, cosetAvgP p θ₀ z r.1 * ‖x r‖ ^ 2 =
      (∑ j : Fin (p - 1), ∑ k : Fin (p - 1), starRingEnd ℂ (w j) * toeplitzCoeffP p θ₀ z ((j.1 + p - k.1) % p) * w k).re) := by
  have h1 := univCN_dft_quad_c hp.pos x hx (fun k => (1 / (Real.sqrt (p : ℝ) : ℂ)) * ∑ r : Fin p, eZ p ((k.1 + 1 : ℤ) * r.1) * x r) (fun _ => rfl) (fun _ => 1)
  set w : Fin (p - 1) → ℂ := fun k => (1 / (Real.sqrt (p : ℝ) : ℂ)) * ∑ r : Fin p, eZ p ((k.1 + 1 : ℤ) * r.1) * x r
  simp only [one_mul, Complex.ofReal_one] at h1
  exact ⟨by
    have hdiag : ∑ j : Fin (p - 1), ∑ k : Fin (p - 1), starRingEnd ℂ (w j) *
        ((1 / (p : ℂ)) * ∑ r : Fin p, eZ p (((j.1 : ℤ) - k.1) * r.1)) * w k = ((∑ k : Fin (p - 1), ‖w k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_congr rfl fun k _ => show _ = if k = j then starRingEnd ℂ (w j) * w j else 0 by
        rw [univCN_eZ_orthog hp.pos j k]; by_cases h : k = j <;> [subst h; skip] <;> simp [*, Ne.symm, show (p : ℂ) ≠ 0 by exact_mod_cast hp.pos.ne'],
        Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j), ← c_norm_sq_eq]
    rw [hdiag] at h1; exact_mod_cast h1, by
    have h2 := congrArg Complex.re (univCN_dft_quad_c hp.pos x hx w (fun _ => rfl) (fun r => cosetAvgP p θ₀ z r.1))
    rw [Complex.ofReal_re] at h2; rw [h2]; refine congrArg Complex.re (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_)
    have hcoeff : (1 / (p : ℂ)) * ∑ r : Fin p, ((cosetAvgP p θ₀ z r.1 : ℝ) : ℂ) * eZ p (((j.1 : ℤ) - k.1) * r.1) =
        toeplitzCoeffP p θ₀ z ((j.1 + p - k.1) % p) := by
      set d := (j.1 + p - k.1) % p; rw [← toeplitzCoeffP_dft_eq hp hp_odd θ₀ hz0 hz1 d (Nat.mod_lt _ hp.pos)]; congr 1
      rw [Fin.sum_univ_eq_sum_range (fun r => ((cosetAvgP p θ₀ z r : ℝ) : ℂ) * eZ p (((j.1 : ℤ) - k.1) * r)) p]
      exact Finset.sum_congr rfl fun r _ => congrArg _ (eZ_modEq hp.pos ((
        (Int.natCast_modEq_iff.mpr (Nat.mod_modEq (j.1 + p - k.1) p)).trans
          (Int.modEq_iff_dvd.mpr ⟨-1, by have := k.2; push_cast [Nat.cast_sub (by omega : k.1 ≤ j.1 + p)]; ring⟩)).mul_right r).symm)
    rw [hcoeff]⟩

/-! ## Section 3: Extremal Vector, Quadratic-Form Bound, and Sharpness -/

/-- Exact real secular extremal vector `x_r = (d_r - λ_*)⁻¹` on `Fin p`. -/
noncomputable def cosetPExtremalVec (p : ℕ) (α : ℝ) (r : Fin p) : ℂ := (((secularWeightP p α r.1 - sigmaPlusPSq p α)⁻¹ : ℝ) : ℂ)
private noncomputable def univCN_idftP (p : ℕ) (w0 : Fin (p - 1) → ℂ) : Fin p → ℂ :=
  fun r => (1 / (Real.sqrt (p : ℝ) : ℂ)) * ∑ l : Fin (p - 1), eZ p (-((l.1 + 1 : ℤ) * r.1)) * w0 l
private lemma univCN_idftP_props {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (w0 : Fin (p - 1) → ℂ) :
    (∑ r : Fin p, univCN_idftP p w0 r = 0) ∧
    (∀ k : Fin (p - 1), (1 / (Real.sqrt (p : ℝ) : ℂ)) * ∑ r : Fin p, eZ p ((k.1 + 1 : ℤ) * r.1) * univCN_idftP p w0 r = w0 k) := by
  refine ⟨?_, fun k => ?_⟩
  · unfold univCN_idftP; rw [← Finset.mul_sum, Finset.sum_comm]; refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l _ => ?_)
    have hnd : ¬ ((p : ℤ) ∣ -(l.1 + 1 : ℤ)) := fun h => by have := Int.le_of_dvd (by omega : (0 : ℤ) < l.1 + 1) (dvd_neg.mp h); have := l.2; omega
    have he : ∑ r : Fin p, eZ p (-((l.1 + 1 : ℤ) * r.1)) * w0 l = w0 l * ∑ r ∈ Finset.range p, eZ p (-(l.1 + 1 : ℤ) * r) := by
      rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun r => eZ p (-((l.1 + 1 : ℤ) * r)) * w0 l) p]
      exact Finset.sum_congr rfl fun r _ => by rw [mul_comm]; congr 2
    rw [he, eZ_geom_sum hp.pos, ite_eq_right hnd, mul_zero]
  · have hst : ∀ r : Fin p, (1 / (Real.sqrt (p : ℝ) : ℂ)) * (eZ p ((k.1 + 1 : ℤ) * r.1) * univCN_idftP p w0 r) =
        (1 / (p : ℂ)) * ∑ l : Fin (p - 1), w0 l * eZ p (((k.1 : ℤ) - l.1) * r.1) := fun r => by
      unfold univCN_idftP; rw [mul_left_comm (eZ p _), ← mul_assoc, univCN_sqrt_inv_sq hp.pos]
      refine congrArg ((1 / (p : ℂ)) * ·) ((Finset.mul_sum ..).trans (Finset.sum_congr rfl fun l _ => ?_))
      rw [show eZ p ((k.1 + 1 : ℤ) * r.1) * (eZ p (-((l.1 + 1 : ℤ) * r.1)) * w0 l) =
        w0 l * (eZ p ((k.1 + 1 : ℤ) * r.1) * eZ p (-((l.1 + 1 : ℤ) * r.1))) by ring, ← eZ_add]; congr 2; ring
    rw [Finset.mul_sum, Finset.sum_congr rfl fun r _ => hst r, ← Finset.mul_sum, Finset.sum_comm,
      Finset.sum_congr rfl fun l _ => show _ = if l = k then w0 l * p else 0 by
        rw [← Finset.mul_sum, univCN_eZ_orthog hp.pos k l]; by_cases h : l = k <;> [simp [h]; simp [h, show k ≠ l from fun he => h he.symm]],
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ k)]; field_simp [show (p : ℂ) ≠ 0 by exact_mod_cast hp.pos.ne']

/-- Universal `p`-mode coset quadratic-form bound via DFT domination and Cauchy-Schwarz,
with exact attainment by `cosetPExtremalVec p α` at `θ₀ = 0`. -/
theorem cosetP_quadform_le_sigmaPlusPSq_and_sharp {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) {α : ℝ} (hα : 0 < α) :
    (∀ θ₀ : ℝ, ∀ x : Fin p → ℂ, ∑ r : Fin p, x r = 0 →
      (p : ℝ) * ∑ r : Fin p, cosetAvgP p θ₀ ((2 : ℝ) ^ (-α)) r.1 * ‖x r‖ ^ 2 ≤ sigmaPlusPSq p α * ∑ r : Fin p, ‖x r‖ ^ 2) ∧
    (∑ r : Fin p, cosetPExtremalVec p α r = 0) ∧ (0 < ∑ r : Fin p, ‖cosetPExtremalVec p α r‖ ^ 2) ∧
    ((p : ℝ) * ∑ r : Fin p, cosetAvgP p 0 ((2 : ℝ) ^ (-α)) r.1 * ‖cosetPExtremalVec p α r‖ ^ 2 =
      sigmaPlusPSq p α * ∑ r : Fin p, ‖cosetPExtremalVec p α r‖ ^ 2) := by
  have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα; set z : ℝ := (2 : ℝ) ^ (-α)
  have ⟨_, hl0, hsec, _⟩ := sigmaPlusPSq_secular_spec hp hp_odd hα
  have ⟨_, _, hbd, _⟩ := secularWeightP_strict_max_and_second hp hp_odd hα
  set lam := sigmaPlusPSq p α; set i0 : Fin p := ⟨0, hp.pos⟩
  have hpos_r : ∀ r ∈ Finset.univ.erase i0, 0 < lam - secularWeightP p α r.1 := fun r hr => by linarith [(hbd r.1 (Nat.pos_of_ne_zero fun h0 => (Finset.mem_erase.mp hr).1 (Fin.ext h0)) r.2).2]
  have hsec_fin : (secularWeightP p α 0 - lam)⁻¹ = ∑ r ∈ Finset.univ.erase i0, (lam - secularWeightP p α r.1)⁻¹ := by
    rw [hsec]; exact Finset.sum_nbij (fun r => (⟨r % p, Nat.mod_lt _ hp.pos⟩ : Fin p))
      (fun r hr => Finset.mem_erase.mpr ⟨fun he => by have := Finset.mem_Ico.mp hr; have hv := congrArg Fin.val he; dsimp [i0] at hv; rw [Nat.mod_eq_of_lt this.2] at hv; omega, Finset.mem_univ _⟩)
      (fun a ha b hb h => by have hv := congrArg Fin.val h; dsimp at hv; rwa [Nat.mod_eq_of_lt (Finset.mem_Ico.mp ha).2, Nat.mod_eq_of_lt (Finset.mem_Ico.mp hb).2] at hv)
      (fun y hy => ⟨y.1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun h0 => (Finset.mem_erase.mp hy).1 (Fin.ext h0), y.2⟩), Fin.ext (Nat.mod_eq_of_lt y.2)⟩)
      (fun r hr => by dsimp only; rw [Nat.mod_eq_of_lt (Finset.mem_Ico.mp hr).2])
  have hzero_bound : ∀ y : Fin p → ℂ, ∑ r : Fin p, y r = 0 →
      (p : ℝ) * ∑ r : Fin p, cosetAvgP p 0 z r.1 * ‖y r‖ ^ 2 ≤ lam * ∑ r : Fin p, ‖y r‖ ^ 2 := fun y hy => by
    have hy0 : ‖y i0‖ ≤ ∑ r ∈ Finset.univ.erase i0, ‖y r‖ := by
      rw [show y i0 = -∑ r ∈ Finset.univ.erase i0, y r from eq_neg_of_add_eq_zero_left ((Finset.add_sum_erase Finset.univ y (Finset.mem_univ i0)).trans hy), norm_neg]; exact norm_sum_le _ _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i0) (fun r : Fin p => (Real.sqrt (lam - secularWeightP p α r.1))⁻¹) (fun r : Fin p => Real.sqrt (lam - secularWeightP p α r.1) * ‖y r‖)
    rw [show ∑ r ∈ Finset.univ.erase i0, (Real.sqrt (lam - secularWeightP p α r.1))⁻¹ * (Real.sqrt (lam - secularWeightP p α r.1) * ‖y r‖) = ∑ r ∈ Finset.univ.erase i0, ‖y r‖ from
          Finset.sum_congr rfl fun r hr => by field_simp [(Real.sqrt_pos.mpr (hpos_r r hr)).ne'],
      show ∑ r ∈ Finset.univ.erase i0, ((Real.sqrt (lam - secularWeightP p α r.1))⁻¹) ^ 2 = (secularWeightP p α 0 - lam)⁻¹ by
          rw [hsec_fin]; exact Finset.sum_congr rfl fun r hr => by rw [inv_pow, Real.sq_sqrt (hpos_r r hr).le],
      show ∑ r ∈ Finset.univ.erase i0, (Real.sqrt (lam - secularWeightP p α r.1) * ‖y r‖) ^ 2 = ∑ r ∈ Finset.univ.erase i0, (lam - secularWeightP p α r.1) * ‖y r‖ ^ 2 from
          Finset.sum_congr rfl fun r hr => by rw [mul_pow, Real.sq_sqrt (hpos_r r hr).le]] at hcs
    have hmul := mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hy0 2).trans hcs) (by linarith : 0 ≤ secularWeightP p α 0 - lam)
    rw [← mul_assoc, mul_inv_cancel₀ (by linarith : secularWeightP p α 0 - lam ≠ 0), one_mul] at hmul
    have hsplit := Finset.add_sum_erase Finset.univ (fun r : Fin p => (secularWeightP p α r.1 - lam) * ‖y r‖ ^ 2) (Finset.mem_univ i0)
    have hneg : ∑ r ∈ Finset.univ.erase i0, (secularWeightP p α r.1 - lam) * ‖y r‖ ^ 2 = -∑ r ∈ Finset.univ.erase i0, (lam - secularWeightP p α r.1) * ‖y r‖ ^ 2 := by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hre : ∑ r : Fin p, (secularWeightP p α r.1 - lam) * ‖y r‖ ^ 2 = (p : ℝ) * ∑ r : Fin p, cosetAvgP p 0 z r.1 * ‖y r‖ ^ 2 - lam * ∑ r : Fin p, ‖y r‖ ^ 2 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.mul_sum]; unfold secularWeightP; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    dsimp [i0] at hsplit; linarith
  have hreal_sum : ∑ r : Fin p, (secularWeightP p α r.1 - lam)⁻¹ = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), show ∑ r ∈ Finset.univ.erase i0, (secularWeightP p α r.1 - lam)⁻¹ =
      -∑ r ∈ Finset.univ.erase i0, (lam - secularWeightP p α r.1)⁻¹ by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by rw [← inv_neg]; congr 1; ring, ← hsec_fin]
    exact add_neg_cancel _
  refine ⟨fun θ₀ x hx => ?_, by unfold cosetPExtremalVec; exact_mod_cast hreal_sum,
    lt_of_lt_of_le (by unfold cosetPExtremalVec; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; exact pow_pos (inv_pos.mpr (by linarith : 0 < secularWeightP p α 0 - lam)) 2)
      (Finset.single_le_sum (fun r _ => sq_nonneg _) (Finset.mem_univ i0)), ?_⟩
  · have ⟨hp1, hq1⟩ := cosetP_hermitian_toeplitz_quadform hp hp_odd θ₀ hz0 hz1 x hx
    set w : Fin (p - 1) → ℂ := fun k => (1 / (Real.sqrt (p : ℝ) : ℂ)) * ∑ r : Fin p, eZ p ((k.1 + 1 : ℤ) * r.1) * x r
    set y : Fin p → ℂ := univCN_idftP p (fun k => ((‖w k‖ : ℝ) : ℂ))
    have ⟨hy0, hydft⟩ := univCN_idftP_props hp hp_odd (fun k => ((‖w k‖ : ℝ) : ℂ))
    have ⟨hp2, hq2⟩ := cosetP_hermitian_toeplitz_quadform hp hp_odd 0 hz0 hz1 y hy0
    dsimp only at hp1 hq1 hp2 hq2; dsimp only [y] at hp2 hq2; simp only [hydft] at hp2 hq2
    have hdom : (∑ j : Fin (p - 1), ∑ k : Fin (p - 1), starRingEnd ℂ (w j) * toeplitzCoeffP p θ₀ z ((j.1 + p - k.1) % p) * w k).re ≤
        (∑ j : Fin (p - 1), ∑ k : Fin (p - 1), starRingEnd ℂ ((‖w j‖ : ℂ)) * toeplitzCoeffP p 0 z ((j.1 + p - k.1) % p) * (‖w k‖ : ℂ)).re := by
      refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_); rw [Complex.re_sum]
      refine Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans ?_; rw [Complex.re_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      obtain ⟨hle, _, hreal⟩ := toeplitzCoeffP_domination hp hp_odd θ₀ hz0 hz1 ((j.1 + p - k.1) % p)
      rw [norm_mul, norm_mul, Complex.norm_conj, hreal, Complex.conj_ofReal,
        show ((‖w j‖ : ℝ) : ℂ) * (((toeplitzCoeffP p 0 z ((j.1 + p - k.1) % p)).re : ℝ) : ℂ) * ((‖w k‖ : ℝ) : ℂ) =
          ((‖w j‖ * (toeplitzCoeffP p 0 z ((j.1 + p - k.1) % p)).re * ‖w k‖ : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (norm_nonneg _)) (norm_nonneg _)
    have hnorm_y : ∑ r : Fin p, ‖y r‖ ^ 2 = ∑ r : Fin p, ‖x r‖ ^ 2 := by rw [hp2, hp1]; exact Finset.sum_congr rfl fun k _ => by rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    calc (p : ℝ) * ∑ r : Fin p, cosetAvgP p θ₀ z r.1 * ‖x r‖ ^ 2
        ≤ (p : ℝ) * ∑ r : Fin p, cosetAvgP p 0 z r.1 * ‖y r‖ ^ 2 := by rw [hq1, hq2]; exact mul_le_mul_of_nonneg_left hdom (by exact_mod_cast hp.pos.le)
      _ ≤ lam * ∑ r : Fin p, ‖y r‖ ^ 2 := hzero_bound y hy0
      _ = lam * ∑ r : Fin p, ‖x r‖ ^ 2 := by rw [hnorm_y]
  · have hdiff : (p : ℝ) * ∑ r : Fin p, cosetAvgP p 0 z r.1 * ‖cosetPExtremalVec p α r‖ ^ 2 - lam * ∑ r : Fin p, ‖cosetPExtremalVec p α r‖ ^ 2 =
        ∑ r : Fin p, (secularWeightP p α r.1 - lam)⁻¹ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
      have hne : secularWeightP p α r.1 - lam ≠ 0 := by by_cases h0 : r = i0 <;> [rw [h0]; skip] <;> [linarith; linarith [hpos_r r (Finset.mem_erase.mpr ⟨h0, Finset.mem_univ r⟩)]]
      unfold cosetPExtremalVec; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hsw : cosetAvgP p 0 z r.1 = secularWeightP p α r.1 / (p : ℝ) := by unfold secularWeightP; dsimp [z]; field_simp [show (p : ℝ) ≠ 0 by exact_mod_cast hp.pos.ne']
      rw [hsw]; dsimp [lam]; field_simp [hne, show (p : ℝ) ≠ 0 by exact_mod_cast hp.pos.ne']
    linarith [hdiff, hreal_sum]

/-! ## Section 4: Universal `ℓ²` Operator Norm Bound and Asymptotic Sharpness -/

private lemma univCN_col_iso_parseval {p M : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hM : 2 ≤ M) (c : ℤ) (hc : ¬ ((p : ℤ) ∣ c)) (f : ℕ → ℂ) :
    ∑ m' ∈ primModesPPow p (M + 1), ‖∑ m ∈ primModesPPow p M, syracuseCouplingGP p M c m' m * f m‖ ^ 2 =
      (p : ℝ) * ∑ m ∈ primModesPPow p M, ‖f m‖ ^ 2 := by
  have hiso := (syracuseCouplingGP_column_isometry_and_row_norm hp hp_odd hord M hM c hc).1
  exact_mod_cast (show ((∑ m' ∈ primModesPPow p (M + 1), ‖∑ m ∈ primModesPPow p M, syracuseCouplingGP p M c m' m * f m‖ ^ 2 : ℝ) : ℂ) =
      (((p : ℝ) * ∑ m ∈ primModesPPow p M, ‖f m‖ ^ 2 : ℝ) : ℂ) by
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]; simp_rw [c_norm_sq_eq]
    rw [Finset.sum_congr rfl fun m' _ => show starRingEnd ℂ (∑ m₁ ∈ primModesPPow p M, syracuseCouplingGP p M c m' m₁ * f m₁) *
        (∑ m₂ ∈ primModesPPow p M, syracuseCouplingGP p M c m' m₂ * f m₂) =
        ∑ m₁ ∈ primModesPPow p M, ∑ m₂ ∈ primModesPPow p M, starRingEnd ℂ (f m₁) * f m₂ *
          (starRingEnd ℂ (syracuseCouplingGP p M c m' m₁) * syracuseCouplingGP p M c m' m₂) by
        rw [map_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun m₁ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m₂ _ => by rw [map_mul]; ring,
      Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₁ hm₁ => ?_; rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun m₂ hm₂ => show _ = if m₂ = m₁ then (p : ℂ) * (starRingEnd ℂ (f m₁) * f m₁) else 0 by
      rw [← Finset.mul_sum, hiso m₁ hm₁ m₂ hm₂]; by_cases h : m₂ = m₁ <;> [subst h; skip] <;> simp [*, Ne.symm]; ring).trans
      ((Finset.sum_ite_eq' (primModesPPow p M) m₁ _).trans (by simp [hm₁])))

/-- Universal finite-`M` `ℓ²` operator norm bound for `T_{M, c}^{(p)}` (squared and square-root forms). -/
theorem syracuse_step_operatorP_l2_norm_le_sigmaPlusP {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
    (M : ℕ) (hM : 2 ≤ M) (c : ℤ) (hc : ¬ ((p : ℤ) ∣ c)) {α : ℝ} (hα : 0 < α) (f : ℕ → ℂ) :
    (∑ m' ∈ primModesPPow p (M + 1), ‖∑ m ∈ primModesPPow p M, syracuseStepOperatorMatrixP p M c α m' m * f m‖ ^ 2 ≤
      sigmaPlusPSq p α * ∑ m ∈ primModesPPow p M, ‖f m‖ ^ 2) ∧
    (Real.sqrt (∑ m' ∈ primModesPPow p (M + 1), ‖∑ m ∈ primModesPPow p M, syracuseStepOperatorMatrixP p M c α m' m * f m‖ ^ 2) ≤
      sigmaPlusP p α * Real.sqrt (∑ m ∈ primModesPPow p M, ‖f m‖ ^ 2)) := by
  have hsq : ∑ m' ∈ primModesPPow p (M + 1), ‖∑ m ∈ primModesPPow p M, syracuseStepOperatorMatrixP p M c α m' m * f m‖ ^ 2 ≤
      sigmaPlusPSq p α * ∑ m ∈ primModesPPow p M, ‖f m‖ ^ 2 := by
    let y : ℕ → ℂ := fun m' => ∑ m ∈ primModesPPow p M, syracuseCouplingGP p M c m' m * f m
    let zvec : ℕ → ℂ := fun m' => chiPPow p (M + 1) m' (c.emod (p ^ (M + 1) : ℤ)).toNat * y m'
    have ⟨hzn, hjin, hsum0⟩ := range_GP_coset_zero_sum_decomp hp hp_odd hord M hM c hc f; dsimp only at hzn hjin hsum0
    have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p - 1 by have := hp.two_le; omega)
    have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    rw [Finset.sum_congr rfl fun m' _ => show ‖∑ m ∈ primModesPPow p M, syracuseStepOperatorMatrixP p M c α m' m * f m‖ ^ 2 =
        ‖syracuseDiagLambdaP p (M + 1) m' α‖ ^ 2 * ‖zvec m'‖ ^ 2 by
      unfold syracuseStepOperatorMatrixP
      rw [show ∑ m ∈ primModesPPow p M, syracuseDiagLambdaP p (M + 1) m' α * syracuseCouplingGP p M c m' m * f m =
          syracuseDiagLambdaP p (M + 1) m' α * y m' by dsimp [y]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
        norm_mul, mul_pow, hzn m'],
      primModesPPow_coset_bijection hp hp_odd M hM, Finset.sum_biUnion (univCN_cosetP_disjoint hp hp_odd hM)]
    calc _ ≤ ∑ m0 ∈ unitModPPow p (M - 1), (sigmaPlusPSq p α / (p : ℝ)) *
            ∑ m' ∈ (Finset.univ : Finset (Fin p × Fin (p - 1))).image (fun q => cosetPIdx p M m0 q.1 q.2), ‖zvec m'‖ ^ 2 :=
            Finset.sum_le_sum fun m0 hm0 => by
              rw [Finset.sum_image (fun a _ b _ h => univCN_cosetPIdx_inj hp hp_odd hM hm0 h),
                Finset.sum_image (fun a _ b _ h => univCN_cosetPIdx_inj hp hp_odd hM hm0 h),
                show ∑ q : Fin p × Fin (p - 1), ‖syracuseDiagLambdaP p (M + 1) (cosetPIdx p M m0 q.1 q.2) α‖ ^ 2 * ‖zvec (cosetPIdx p M m0 q.1 q.2)‖ ^ 2 =
                    ((p - 1 : ℕ) : ℝ) * ∑ r : Fin p, cosetAvgP p (2 * Real.pi * (m0 : ℝ) / (((p - 1) * p ^ M : ℕ) : ℝ))
                      ((2 : ℝ) ^ (-α)) r.1 * ‖zvec (cosetPIdx p M m0 r ⟨0, by have := hp.two_le; omega⟩)‖ ^ 2 by
                  rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
                  rw [Finset.sum_congr rfl fun j _ => congrArg (‖syracuseDiagLambdaP p (M + 1) (cosetPIdx p M m0 r j) α‖ ^ 2 * ·)
                        (congrArg (fun t : ℂ => ‖t‖ ^ 2) (hjin m0 hm0 r j)), ← Finset.sum_mul,
                    ← cosetAvgP_eq_mean_diagLambdaP_sq hp hp_odd M m0 r.1 hM hα]; dsimp [cosetPIdx]; field_simp [hp1_pos.ne']; rfl,
                show ∑ q : Fin p × Fin (p - 1), ‖zvec (cosetPIdx p M m0 q.1 q.2)‖ ^ 2 = ((p - 1 : ℕ) : ℝ) * ∑ r : Fin p, ‖zvec (cosetPIdx p M m0 r ⟨0, by have := hp.two_le; omega⟩)‖ ^ 2 by
                  rw [Fintype.sum_prod_type, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by
                    rw [Finset.sum_congr rfl fun j _ => congrArg (fun t : ℂ => ‖t‖ ^ 2) (hjin m0 hm0 r j),
                      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]]
              have hq := (cosetP_quadform_le_sigmaPlusPSq_and_sharp hp hp_odd hα).1
                (2 * Real.pi * (m0 : ℝ) / (((p - 1) * p ^ M : ℕ) : ℝ)) (fun r => zvec (cosetPIdx p M m0 r ⟨0, by have := hp.two_le; omega⟩)) (hsum0 m0 hm0 ⟨0, by have := hp.two_le; omega⟩)
              exact (mul_le_mul_of_nonneg_left (show ∑ r : Fin p, cosetAvgP p (2 * Real.pi * (m0 : ℝ) / (((p - 1) * p ^ M : ℕ) : ℝ)) ((2 : ℝ) ^ (-α)) r.1 *
                ‖zvec (cosetPIdx p M m0 r ⟨0, by have := hp.two_le; omega⟩)‖ ^ 2 ≤ (sigmaPlusPSq p α / (p : ℝ)) *
                ∑ r : Fin p, ‖zvec (cosetPIdx p M m0 r ⟨0, by have := hp.two_le; omega⟩)‖ ^ 2 by rw [div_mul_eq_mul_div, le_div_iff₀ hp_pos_r]; linarith) hp1_pos.le).trans_eq (by ring)
      _ = (sigmaPlusPSq p α / (p : ℝ)) * ∑ m' ∈ primModesPPow p (M + 1), ‖y m'‖ ^ 2 := by
            rw [← Finset.mul_sum, ← Finset.sum_biUnion (univCN_cosetP_disjoint hp hp_odd hM), ← primModesPPow_coset_bijection hp hp_odd M hM]
            exact congrArg _ (Finset.sum_congr rfl fun m' _ => by rw [hzn m'])
      _ = sigmaPlusPSq p α * ∑ m ∈ primModesPPow p M, ‖f m‖ ^ 2 := by rw [univCN_col_iso_parseval hp hp_odd hord hM c hc f]; field_simp [hp_pos_r.ne']
  exact ⟨hsq, by unfold sigmaPlusP; rw [← Real.sqrt_mul (by linarith [(sigmaPlusPSq_universal_bounds hp hp_odd hα).1])]; exact Real.sqrt_le_sqrt hsq⟩

private lemma univCN_subHP_card {p M s : ℕ} (hp : p.Prime) (hs1 : 1 ≤ s) (hsM : s ≤ M + 1) :
    ((unitModPPow p (M + 1)).filter (fun u => u % p ^ s = 1)).card = p ^ (M + 1 - s) := by
  have h1lt : 1 < p ^ s := Nat.one_lt_pow (by omega) hp.one_lt
  have heq : (unitModPPow p (M + 1)).filter (fun u => u % p ^ s = 1) = (Finset.range (p ^ (M + 1 - s))).image fun t => 1 + p ^ s * t := by
    ext u; simp only [Finset.mem_filter, univP_mem_unitModPPow_iff hp, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨⟨hlt, _⟩, hm⟩ => ⟨u / p ^ s, Nat.div_lt_of_lt_mul (by rw [show p ^ s * p ^ (M + 1 - s) = p ^ (M + 1) by rw [← pow_add]; congr 1; omega]; exact hlt),
        by linarith [Nat.div_add_mod u (p ^ s)]⟩,
      fun ⟨t, ht, h⟩ => h ▸ ⟨⟨by have hm := (Nat.mul_le_mul_left (p ^ s) (Nat.succ_le_of_lt ht)).trans_eq (by rw [← pow_add]; congr 1; omega : p ^ s * p ^ (M + 1 - s) = p ^ (M + 1)); linarith [Nat.mul_succ (p ^ s) t, h1lt], univP_ndvd_one_add hp hs1⟩, by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1lt]⟩⟩
  rw [heq, Finset.card_image_of_injective _ fun a b h => Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos s) (Nat.add_left_cancel h), Finset.card_range]
private lemma univCN_subHP_sum_chi {p M s : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hM : 2 ≤ M) (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (m' m'' : ℕ) :
    ∑ u ∈ (unitModPPow p (M + 1)).filter (fun u => u % p ^ s = 1), starRingEnd ℂ (chiPPow p (M + 1) m' u) * chiPPow p (M + 1) m'' u =
      if m' % p ^ (M + 1 - s) = m'' % p ^ (M + 1 - s) then ((p ^ (M + 1 - s) : ℕ) : ℂ) else 0 := by
  let g : ℕ → ℕ := fun j => 2 ^ ((p - 1) * p ^ (s - 1) * j) % p ^ (M + 1)
  have hord_eq : (p - 1) * p ^ M = p ^ (M + 1 - s) * ((p - 1) * p ^ (s - 1)) := by
    rw [show p ^ M = p ^ (M + 1 - s) * p ^ (s - 1) by rw [← pow_add]; congr 1; omega]; ring
  have hq_pos : 0 < (p - 1) * p ^ (s - 1) := Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)
  have hg_inj : Set.InjOn g (Finset.range (p ^ (M + 1 - s)) : Set ℕ) := fun j1 hj1 j2 hj2 heq => by
    have h1 := Finset.mem_range.mp hj1; have h2 := Finset.mem_range.mp hj2
    have hd := (univP_two_pow_modEq_iff_order_dvd hp hp_odd hord (M + 1) (Nat.succ_pos M) _ _).mp heq; rw [Nat.add_sub_cancel, hord_eq] at hd
    have hst : ∀ x y, x ≤ y → y < p ^ (M + 1 - s) → p ^ (M + 1 - s) * ((p - 1) * p ^ (s - 1)) ∣
        (p - 1) * p ^ (s - 1) * y - (p - 1) * p ^ (s - 1) * x → x = y := fun x y hxy hy hdv => by
      have hdv' := (Nat.mul_dvd_mul_iff_left hq_pos).mp (show (p - 1) * p ^ (s - 1) * p ^ (M + 1 - s) ∣
          (p - 1) * p ^ (s - 1) * (y - x) by rw [mul_comm, Nat.mul_sub_left_distrib]; exact hdv)
      by_contra hne; exact absurd (Nat.le_of_dvd (by omega) hdv') (by omega)
    rcases le_total j1 j2 with h | h
    · exact hst j1 j2 h h2 ((Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ h)).mp hd)
    · exact (hst j2 j1 h h1 ((Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ h)).mp hd.symm)).symm
  have h1lt : 1 < p ^ s := Nat.one_lt_pow (by omega) hp.one_lt
  have hfilt : (unitModPPow p (M + 1)).filter (fun u => u % p ^ s = 1) = (Finset.range (p ^ (M + 1 - s))).image g :=
    (Finset.eq_of_subset_of_card_le (fun u hu => by
      rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩; rw [Finset.mem_filter, univP_mem_unitModPPow_iff hp]
      refine ⟨⟨Nat.mod_lt _ (pow_pos hp.pos _), univP_ndvd_mod (Nat.succ_pos M) fun hd => univP_ndvd_two hp hp_odd (hp.dvd_of_dvd_pow hd)⟩, ?_⟩
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega))]
      have := (order_two_mod_p_pow hp hp_odd hord s hs1 ((p - 1) * p ^ (s - 1) * j)).mpr (dvd_mul_right _ _)
      change _ = 1 % p ^ s at this; rwa [Nat.mod_eq_of_lt h1lt] at this)
      (by rw [Finset.card_image_of_injOn hg_inj, Finset.card_range, univCN_subHP_card hp hs1 (by omega)])).symm
  rw [hfilt, Finset.sum_image hg_inj, Finset.sum_congr rfl fun j hj => show
      starRingEnd ℂ (chiPPow p (M + 1) m' (g j)) * chiPPow p (M + 1) m'' (g j) = eZ (p ^ (M + 1 - s)) (((m'' : ℤ) - m') * j) by
    have hj' := Finset.mem_range.mp hj
    have hnd := univP_ndvd_mod (Nat.succ_pos M) (fun hd => univP_ndvd_two hp hp_odd (hp.dvd_of_dvd_pow hd) : ¬ (p ∣ 2 ^ ((p - 1) * p ^ (s - 1) * j)))
    have hdl : dlogPPow p (M + 1) (g j) = (p - 1) * p ^ (s - 1) * j := by
      have hd := (univP_two_pow_modEq_iff_order_dvd hp hp_odd hord (M + 1) (Nat.succ_pos M) _ _).mp
        ((univP_two_pow_dlogPPow hp hp_odd hord (Nat.succ_pos M) hnd).trans (Nat.mod_modEq _ _))
      have hlt := univP_dlogPPow_lt hp hp_odd hord (Nat.succ_pos M) hnd; rw [Nat.succ_sub_one] at hlt; rw [Nat.add_sub_cancel] at hd
      rw [Nat.ModEq, Nat.mod_eq_of_lt hlt] at hd
      exact hd.trans (Nat.mod_eq_of_lt (by rw [hord_eq, mul_comm (p ^ (M + 1 - s))]; exact Nat.mul_lt_mul_of_pos_left hj' hq_pos))
    unfold chiPPow; rw [Nat.add_sub_cancel, hdl, mul_comm, eZ_mul_conj,
      show (m'' : ℤ) * (((p - 1) * p ^ (s - 1) * j : ℕ) : ℤ) - (m' : ℤ) * (((p - 1) * p ^ (s - 1) * j : ℕ) : ℤ) =
        (((p - 1) * p ^ (s - 1) : ℕ) : ℤ) * (((m'' : ℤ) - m') * j) by push_cast; ring, hord_eq]
    exact eZ_div_mul (p ^ (M + 1 - s)) ((p - 1) * p ^ (s - 1)) hq_pos _, eZ_geom_sum (pow_pos hp.pos _)]
  have hiff : ((p ^ (M + 1 - s) : ℕ) : ℤ) ∣ ((m'' : ℤ) - m') ↔ m' % p ^ (M + 1 - s) = m'' % p ^ (M + 1 - s) := by change _ ↔ m' ≡ m'' [MOD p ^ (M + 1 - s)]; rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
  by_cases h : m' % p ^ (M + 1 - s) = m'' % p ^ (M + 1 - s) <;> [rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]; rw [ite_eq_right h, ite_eq_right (hiff.not.mpr h)]]
private lemma univCN_row_gram {p M : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (hM : 2 ≤ M)
    (c : ℤ) (hc : ¬ ((p : ℤ) ∣ c)) (m' m'' : ℕ) (hm'' : m'' ∈ primModesPPow p (M + 1)) :
    ∑ m ∈ primModesPPow p M, syracuseCouplingGP p M c m' m * starRingEnd ℂ (syracuseCouplingGP p M c m'' m) =
      ((p : ℂ) / ((p - 1 : ℕ) : ℂ)) * starRingEnd ℂ (chiPPow p (M + 1) m' (c.emod (p ^ (M + 1) : ℤ)).toNat) *
        chiPPow p (M + 1) m'' (c.emod (p ^ (M + 1) : ℤ)).toNat *
        ((if m' % p ^ M = m'' % p ^ M then 1 else 0) - (1 / (p : ℂ)) * (if m' % p ^ (M - 1) = m'' % p ^ (M - 1) then 1 else 0)) := by
  set q := (p - 1) * p ^ (M - 1); set cn := (c.emod (p ^ (M + 1) : ℤ)).toNat
  let y : ℕ → ℕ := fun w => ((p * (w : ℤ) + c).emod (p ^ (M + 1) : ℤ)).toNat
  have hqc : starRingEnd ℂ (1 / (((p - 1) * p ^ (M - 1) : ℕ) : ℂ)) = 1 / (q : ℂ) := by rw [map_div₀, map_one, map_natCast]
  have hexp : ∑ m ∈ primModesPPow p M, syracuseCouplingGP p M c m' m * starRingEnd ℂ (syracuseCouplingGP p M c m'' m) =
      (1 / ((q : ℂ) * q)) * ∑ w₁ ∈ unitModPPow p M, ∑ w₂ ∈ unitModPPow p M, starRingEnd ℂ (chiPPow p (M + 1) m' (y w₁)) * chiPPow p (M + 1) m'' (y w₂) *
          ((if w₁ = w₂ then (q : ℂ) else 0) - (if w₁ % p ^ (M - 1) = w₂ % p ^ (M - 1) then (((p - 1) * p ^ (M - 2) : ℕ) : ℂ) else 0)) := by
    rw [Finset.sum_congr rfl fun m _ => by unfold syracuseCouplingGP; rw [map_mul, hqc, map_sum, mul_mul_mul_comm, one_div_mul_one_div, Finset.sum_mul_sum],
      ← Finset.mul_sum, Finset.sum_comm]; refine congrArg _ (Finset.sum_congr rfl fun w₁ hw₁ => ?_)
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun w₂ hw₂ => by
      rw [show ∑ x ∈ primModesPPow p M, _ = starRingEnd ℂ (chiPPow p (M + 1) m' (y w₁)) * chiPPow p (M + 1) m'' (y w₂) *
          ∑ x ∈ primModesPPow p M, chiPPow p M x w₁ * starRingEnd ℂ (chiPPow p M x w₂) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; dsimp [y]; ring,
        chiPPow_prim_orthog hp hp_odd hord M w₁ w₂ hM hw₁ hw₂]
  have hT2 : ∑ w₁ ∈ unitModPPow p M, ∑ w₂ ∈ unitModPPow p M, starRingEnd ℂ (chiPPow p (M + 1) m' (y w₁)) * chiPPow p (M + 1) m'' (y w₂) *
        (if w₁ % p ^ (M - 1) = w₂ % p ^ (M - 1) then (((p - 1) * p ^ (M - 2) : ℕ) : ℂ) else 0) = 0 :=
    Finset.sum_eq_zero fun w₁ hw₁ => by
      set r := w₁ % p ^ (M - 1); have hpM := univCN_pow_M_eq p M hM; have hy_nd := univCN_yOf_ndvd (M := M) hp c hc r
      obtain ⟨yinv, hyinv⟩ := univP_exists_inv hp (n := 1) hy_nd
      obtain ⟨vlin, hvlin⟩ := univP_exists_inv hp (n := 1) (two_pow_totient_p_pow_eq hp hp_odd hord (M - 1)).2
      have hvan : ∑ w₂ ∈ (unitModPPow p M).filter (fun w₂ => w₁ % p ^ (M - 1) = w₂ % p ^ (M - 1)), chiPPow p (M + 1) m'' (y w₂) = 0 := by
        rw [univCN_fibre_eq hp hM hw₁, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) (Nat.add_left_cancel h)),
          Finset.sum_congr rfl fun k _ => show chiPPow p (M + 1) m'' (y (r + k * p ^ (M - 1))) = chiPPow p (M + 1) m'' (y r) * eZ p ((m'' : ℤ) * vlin * yinv * k) by
            have hcong : y (r + k * p ^ (M - 1)) ≡ y r * (1 + p ^ M * (yinv * k)) [MOD p ^ (M + 1)] := by
              have h1 : (y (r + k * p ^ (M - 1)) : ℤ) ≡ (y r : ℤ) + p ^ M * k [ZMOD (p ^ (M + 1) : ℤ)] :=
                (univP_emod_toNat_modEq hp (M + 1) _).trans ((Int.modEq_iff_dvd.mpr ⟨0, by push_cast; rw [show (p : ℤ) ^ M = p * p ^ (M - 1) by exact_mod_cast hpM]; ring⟩).trans
                  ((univP_emod_toNat_modEq hp (M + 1) _).symm.add_right (p ^ M * k)))
              have h2 : (y r : ℤ) * (1 + p ^ M * (yinv * k)) ≡ (y r : ℤ) + p ^ M * k [ZMOD (p ^ (M + 1) : ℤ)] := by
                rcases Int.modEq_iff_dvd.mp (show (y r : ℤ) * yinv ≡ 1 [ZMOD p] by exact_mod_cast (by simpa [pow_one] using hyinv : y r * yinv ≡ 1 [MOD p])) with ⟨t, ht⟩
                exact Int.modEq_iff_dvd.mpr ⟨k * t, by rw [pow_succ]; linear_combination (p : ℤ) ^ M * k * ht⟩
              exact Int.natCast_modEq_iff.mp (by exact_mod_cast h1.trans h2.symm)
            rw [univP_chiPPow_mod_eq hp hp_odd hord (Nat.succ_pos M) (univCN_yOf_ndvd hp c hc _) hcong,
              univP_chiPPow_mul hp hp_odd hord (Nat.succ_pos M) hy_nd (univP_ndvd_one_add hp (by omega)),
              chiPPow_one_add_lin hp hp_odd hord M (M + 1) m'' vlin (yinv * k) (by omega) (by omega) (by omega)
                (by simpa [show (M + 1) - M = 1 by omega] using hvlin)]
            simp only [show (M + 1) - M = 1 by omega, pow_one, Nat.cast_mul]; congr 2; ring,
          ← Finset.mul_sum, eZ_geom_sum hp.pos, ite_eq_right fun hd => univP_ndvd_mul hp (univP_ndvd_mul hp (univP_mem_primModesPPow_iff.mp hm'').2
            (univP_inv_ndvd hp le_rfl hvlin)) (univP_inv_ndvd hp le_rfl hyinv) (Int.natCast_dvd_natCast.mp (by simpa [Nat.cast_mul] using hd)), mul_zero]
      rw [show ∑ w₂ ∈ unitModPPow p M, _ = (starRingEnd ℂ (chiPPow p (M + 1) m' (y w₁)) * (((p - 1) * p ^ (M - 2) : ℕ) : ℂ)) *
            ∑ w₂ ∈ (unitModPPow p M).filter (fun w₂ => w₁ % p ^ (M - 1) = w₂ % p ^ (M - 1)), chiPPow p (M + 1) m'' (y w₂) by
        rw [Finset.mul_sum, Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring, hvan, mul_zero]
  have hT1 : ∑ w₁ ∈ unitModPPow p M, ∑ w₂ ∈ unitModPPow p M, starRingEnd ℂ (chiPPow p (M + 1) m' (y w₁)) * chiPPow p (M + 1) m'' (y w₂) * (if w₁ = w₂ then (q : ℂ) else 0) =
      (q : ℂ) * (starRingEnd ℂ (chiPPow p (M + 1) m' cn) * chiPPow p (M + 1) m'' cn) *
        ((if m' % p ^ M = m'' % p ^ M then ((p ^ M : ℕ) : ℂ) else 0) - (if m' % p ^ (M - 1) = m'' % p ^ (M - 1) then ((p ^ (M - 1) : ℕ) : ℂ) else 0)) := by
    have hmul : ∀ m₀ w, starRingEnd ℂ (chiPPow p (M + 1) m₀ (y w)) = starRingEnd ℂ (chiPPow p (M + 1) m₀ cn) * starRingEnd ℂ (chiPPow p (M + 1) m₀ (univCN_uOf p M hp c hc w)) :=
      fun m₀ w => by rw [← univCN_chi_mul_inv_conj hp hp_odd hord c hc m₀ w, ← mul_assoc, mul_comm (starRingEnd ℂ _), univP_chiPPow_mul_conj, one_mul]
    have hdiag : ∑ w₁ ∈ unitModPPow p M, ∑ w₂ ∈ unitModPPow p M, starRingEnd ℂ (chiPPow p (M + 1) m' (y w₁)) * chiPPow p (M + 1) m'' (y w₂) * (if w₁ = w₂ then (q : ℂ) else 0) =
        (q : ℂ) * (starRingEnd ℂ (chiPPow p (M + 1) m' cn) * chiPPow p (M + 1) m'' cn) *
          ∑ w ∈ unitModPPow p M, starRingEnd ℂ (chiPPow p (M + 1) m' (univCN_uOf p M hp c hc w % p ^ (M + 1))) * chiPPow p (M + 1) m'' (univCN_uOf p M hp c hc w % p ^ (M + 1)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w₁ hw₁ => ?_
      rw [Finset.sum_congr rfl fun w₂ _ => show _ = if w₂ = w₁ then (q : ℂ) * (starRingEnd ℂ (chiPPow p (M + 1) m' (y w₁)) * chiPPow p (M + 1) m'' (y w₁)) else 0 by
            by_cases h : w₂ = w₁ <;> [subst h; skip] <;> simp [*, Ne.symm]; ring, Finset.sum_ite_eq', ite_eq_left hw₁]
      have hu := (univCN_uOf_props hp hp_odd hord hM c hc w₁ ((univP_mem_unitModPPow_iff hp).mp hw₁).2).1
      rw [hmul m' w₁, show chiPPow p (M + 1) m'' (y w₁) = chiPPow p (M + 1) m'' cn * chiPPow p (M + 1) m'' (univCN_uOf p M hp c hc w₁) by
          simpa [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] using congrArg (starRingEnd ℂ) (hmul m'' w₁),
        univP_chiPPow_mod_eq hp hp_odd hord (Nat.succ_pos M) hu (Nat.mod_modEq _ _).symm, univP_chiPPow_mod_eq hp hp_odd hord (Nat.succ_pos M) hu (Nat.mod_modEq _ _).symm]; ring
    set H1 := (unitModPPow p (M + 1)).filter fun u => u % p ^ 1 = 1; set H2 := (unitModPPow p (M + 1)).filter fun u => u % p ^ 2 = 1
    have hsub : H2 ⊆ H1 := fun u hu => by
      rw [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, by simpa [pow_one, Nat.mod_eq_of_lt hp.one_lt] using (Nat.mod_mod_of_dvd u (dvd_pow_self p (by decide))).symm.trans (congrArg (· % p) hu.2)⟩
    have himg : (unitModPPow p M).image (fun w => univCN_uOf p M hp c hc w % p ^ (M + 1)) = H1 \ H2 :=
      Finset.eq_of_subset_of_card_le (fun u hu => by
        rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩; obtain ⟨hnd, hm1, hm2, _, _⟩ := univCN_uOf_props hp hp_odd hord hM c hc w ((univP_mem_unitModPPow_iff hp).mp hw).2
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, univP_mem_unitModPPow_iff hp]
        exact ⟨⟨⟨Nat.mod_lt _ (pow_pos hp.pos _), univP_ndvd_mod (Nat.succ_pos M) hnd⟩, by rw [pow_one, Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]; exact hm1⟩,
          fun ⟨_, h⟩ => hm2 (by rwa [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega))] at h)⟩)
        (by rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injOn (univCN_uOf_inj hp c hc), card_unitModPPow p M hp (by omega),
              univCN_subHP_card hp le_rfl (by omega), univCN_subHP_card hp (by decide) (by omega), show M + 1 - 1 = M by omega, show M + 1 - 2 = M - 1 by omega, univCN_pow_M_eq p M hM]
            have : (p - 1) * p ^ (M - 1) + p ^ (M - 1) = p * p ^ (M - 1) := by calc _ = (p - 1 + 1) * p ^ (M - 1) := by ring
              _ = _ := by rw [Nat.sub_add_cancel hp.pos]
            omega)
    rw [hdiag]; congr 1
    rw [← Finset.sum_image (f := fun u => starRingEnd ℂ (chiPPow p (M + 1) m' u) * chiPPow p (M + 1) m'' u) (univCN_uOf_inj hp c hc),
      himg, Finset.sum_sdiff_eq_sub hsub, univCN_subHP_sum_chi hp hp_odd hord hM le_rfl (by decide), univCN_subHP_sum_chi hp hp_odd hord hM (by decide) le_rfl]
    simp [show M + 1 - 1 = M by omega, show M + 1 - 2 = M - 1 by omega]
  rw [hexp]; simp_rw [mul_sub, Finset.sum_sub_distrib]; rw [hT1, hT2, sub_zero]
  have hpM_c : ((p ^ M : ℕ) : ℂ) = (p : ℂ) * ((p ^ (M - 1) : ℕ) : ℂ) := by exact_mod_cast univCN_pow_M_eq p M hM
  rw [hpM_c, show (q : ℂ) = ((p - 1 : ℕ) : ℂ) * ((p ^ (M - 1) : ℕ) : ℂ) by push_cast [q]; rfl]
  split_ifs <;> field_simp [show ((p ^ (M - 1) : ℕ) : ℂ) ≠ 0 by exact_mod_cast (pow_pos hp.pos _).ne',
    show ((p - 1 : ℕ) : ℂ) ≠ 0 by exact_mod_cast (show p - 1 ≠ 0 by have := hp.two_le; omega),
    show (p : ℂ) ≠ 0 by exact_mod_cast hp.pos.ne'] <;> ring

/-- Explicit coset-1 test family showing asymptotic sharpness of `sigmaPlusPSq p α` for every Artin-primitive odd prime `p`. -/
theorem syracuse_step_operatorP_norm_asymptotic_sharpness {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)) (c : ℤ) (hc : ¬ ((p : ℤ) ∣ c)) {α : ℝ} (hα : 0 < α) :
    ∃ f : ℕ → ℕ → ℂ, (∀ M : ℕ, 2 ≤ M → 0 < ∑ m ∈ primModesPPow p M, ‖f M m‖ ^ 2) ∧
      Tendsto (fun M : ℕ => (∑ m' ∈ primModesPPow p (M + 1), ‖∑ m ∈ primModesPPow p M, syracuseStepOperatorMatrixP p M c α m' m * f M m‖ ^ 2) /
        (∑ m ∈ primModesPPow p M, ‖f M m‖ ^ 2)) atTop (nhds (sigmaPlusPSq p α)) := by
  set xStar : Fin p → ℂ := cosetPExtremalVec p α
  have ⟨_, hx0, hx_pos, hx_eq⟩ := cosetP_quadform_le_sigmaPlusPSq_and_sharp hp hp_odd hα
  let wTarget : ℕ → ℕ → ℂ := fun M m' => if m' % p ^ (M - 1) = 1 then
    starRingEnd ℂ (chiPPow p (M + 1) m' (c.emod (p ^ (M + 1) : ℤ)).toNat) * xStar ⟨(m' / p ^ (M - 1)) % p, Nat.mod_lt _ hp.pos⟩ else 0
  let f : ℕ → ℕ → ℂ := fun M m => ∑ m' ∈ primModesPPow p (M + 1), starRingEnd ℂ (syracuseCouplingGP p M c m' m) * wTarget M m'
  have hr_rec : ∀ M, 2 ≤ M → ∀ r : Fin p, ∀ j : Fin (p - 1), (⟨(cosetPIdx p M 1 r j / p ^ (M - 1)) % p, Nat.mod_lt _ hp.pos⟩ : Fin p) = r :=
    fun M hM r j => Fin.ext (univCN_cosetPIdx_div_pred_mod hp hp_odd hM (Nat.one_lt_pow (by omega) hp.one_lt) r j)
  have hw_n : ∀ M, 2 ≤ M → ∀ r : Fin p, ∀ j : Fin (p - 1), ‖wTarget M (cosetPIdx p M 1 r j)‖ ^ 2 = ‖xStar r‖ ^ 2 :=
    fun M hM r j => by dsimp [wTarget]; rw [univCN_cosetPIdx_mod_pred hp hp_odd hM, Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) hp.one_lt),
      ite_eq_left rfl, norm_mul, RingHomIsometric.norm_map, univP_norm_chiPPow, one_mul, hr_rec M hM r j]
  have hG_exact : ∀ M, 2 ≤ M → ∀ m' ∈ primModesPPow p (M + 1), ∑ m ∈ primModesPPow p M, syracuseCouplingGP p M c m' m * f M m = (p : ℂ) * wTarget M m' := by
    intro M hM m' _; have h1lt : 1 < p ^ (M - 1) := Nat.one_lt_pow (by omega) hp.one_lt
    have h1mem : 1 ∈ unitModPPow p (M - 1) := (univP_mem_unitModPPow_iff hp).mpr ⟨h1lt, hp.not_dvd_one⟩
    have hpm1_ne : ((p - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show p - 1 ≠ 0 by have := hp.two_le; omega)
    dsimp only [f]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_congr rfl fun m'' hm'' => by
      rw [show ∑ m ∈ primModesPPow p M, syracuseCouplingGP p M c m' m * (starRingEnd ℂ (syracuseCouplingGP p M c m'' m) * wTarget M m'') =
          (∑ m ∈ primModesPPow p M, syracuseCouplingGP p M c m' m * starRingEnd ℂ (syracuseCouplingGP p M c m'' m)) * wTarget M m'' by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring, univCN_row_gram hp hp_odd hord hM c hc m' m'' hm''],
      primModesPPow_coset_bijection hp hp_odd M hM, Finset.sum_biUnion (univCN_cosetP_disjoint hp hp_odd hM)]
    rw [Finset.sum_congr rfl fun m0 hm0 => show _ = if m0 = 1 then (p : ℂ) * wTarget M m' else 0 by
      rw [Finset.sum_image (fun a _ b _ h => univCN_cosetPIdx_inj hp hp_odd hM hm0 h)]
      by_cases h1 : m0 = 1
      · subst h1; simp only [↓reduceIte]
        rw [Finset.sum_congr rfl fun q _ => show _ = ((p : ℂ) / ((p - 1 : ℕ) : ℂ)) * starRingEnd ℂ (chiPPow p (M + 1) m' (c.emod (p ^ (M + 1) : ℤ)).toNat) *
              ((if m' % p ^ M = cosetPIdx p M 1 q.1 q.2 % p ^ M then xStar q.1 else 0) - (1 / (p : ℂ)) * (if m' % p ^ (M - 1) = 1 then xStar q.1 else 0)) by
          dsimp only [wTarget]; rw [univCN_cosetPIdx_mod_pred hp hp_odd hM, Nat.mod_eq_of_lt h1lt, ite_eq_left rfl, hr_rec M hM]
          have h1c := univP_chiPPow_mul_conj p (M + 1) (cosetPIdx p M 1 q.1 q.2) (c.emod (p ^ (M + 1) : ℤ)).toNat
          calc _ = ((p : ℂ) / ((p - 1 : ℕ) : ℂ)) * starRingEnd ℂ (chiPPow p (M + 1) m' _) *
                  (chiPPow p (M + 1) (cosetPIdx p M 1 q.1 q.2) _ * starRingEnd ℂ (chiPPow p (M + 1) (cosetPIdx p M 1 q.1 q.2) _)) *
                  ((if m' % p ^ M = cosetPIdx p M 1 q.1 q.2 % p ^ M then 1 else 0) - (1 / (p : ℂ)) * (if m' % p ^ (M - 1) = 1 then 1 else 0)) * xStar q.1 := by ring
            _ = _ := by rw [h1c, mul_one]; split_ifs <;> ring, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have ht2 : ∑ x : Fin p × Fin (p - 1), (if m' % p ^ (M - 1) = 1 then xStar x.1 else 0) = 0 := by
          rw [Fintype.sum_prod_type]; simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          by_cases h : m' % p ^ (M - 1) = 1 <;> [simp only [h, ↓reduceIte]; simp only [h, ↓reduceIte, Finset.sum_const_zero, mul_zero]]
          rw [hx0, mul_zero]
        rw [ht2, mul_zero, sub_zero, Fintype.sum_prod_type]
        by_cases h : m' % p ^ (M - 1) = 1
        · set r0 : Fin p := ⟨(m' / p ^ (M - 1)) % p, Nat.mod_lt _ hp.pos⟩
          have hmodM : ∀ r : Fin p, ∀ j : Fin (p - 1), (m' % p ^ M = cosetPIdx p M 1 r j % p ^ M) ↔ r = r0 := fun r j => by
            have hm_eq : m' % p ^ M = 1 + r0.1 * p ^ (M - 1) := by
              have hpM := univCN_pow_M_eq p M hM; have hd1 := Nat.div_add_mod m' (p ^ (M - 1)); rw [h] at hd1; have hd2 := Nat.div_add_mod (m' / p ^ (M - 1)) p
              have hm' : m' = (1 + r0.1 * p ^ (M - 1)) + (m' / p ^ (M - 1) / p) * p ^ M := by dsimp [r0]; rw [hpM]; nlinarith
              calc m' % p ^ M = ((1 + r0.1 * p ^ (M - 1)) + (m' / p ^ (M - 1) / p) * p ^ M) % p ^ M := by rw [← hm']
                _ = (1 + r0.1 * p ^ (M - 1)) % p ^ M := Nat.add_mul_mod_self_right ..
                _ = _ := Nat.mod_eq_of_lt (by have := Nat.mul_le_mul_right (p ^ (M - 1)) r0.2; rw [hpM]; linarith [show (r0.1 + 1) * p ^ (M - 1) = r0.1 * p ^ (M - 1) + p ^ (M - 1) by ring])
            rw [univCN_cosetPIdx_mod_M hp hM h1lt r j, hm_eq]
            exact ⟨fun heq => Fin.ext (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) (Nat.add_left_cancel heq.symm)), fun hr => by rw [hr]⟩
          rw [Finset.sum_congr rfl fun r _ => show ∑ j : Fin (p - 1), (if m' % p ^ M = cosetPIdx p M 1 r j % p ^ M then xStar r else 0) =
              if r = r0 then ((p - 1 : ℕ) : ℂ) * xStar r else 0 by simp_rw [hmodM r]; by_cases hr : r = r0 <;> simp [hr, Finset.sum_const],
            Finset.sum_ite_eq' Finset.univ r0 _, ite_eq_left (Finset.mem_univ r0)]; dsimp only [wTarget]; rw [ite_eq_left h]; field_simp [hpm1_ne]; rfl
        · have hno : ∀ r : Fin p, ∀ j : Fin (p - 1), m' % p ^ M ≠ cosetPIdx p M 1 r j % p ^ M := fun r j heq => h (by
            have := congrArg (· % p ^ (M - 1)) heq
            rwa [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega)), Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega)),
              univCN_cosetPIdx_mod_pred hp hp_odd hM, Nat.mod_eq_of_lt h1lt] at this)
          simp_rw [hno]; simp [wTarget, h]
      · simp only [h1, ↓reduceIte]; exact Finset.sum_eq_zero fun q _ => by
          dsimp only [wTarget]; rw [univCN_cosetPIdx_mod_pred hp hp_odd hM, Nat.mod_eq_of_lt ((univP_mem_unitModPPow_iff hp).mp hm0).1, ite_eq_right h1, mul_zero],
      Finset.sum_ite_eq', ite_eq_left h1mem]
  have hsum_w : ∀ M, 2 ≤ M → ∀ g : ℕ → ℝ, ∑ m' ∈ primModesPPow p (M + 1), (p : ℝ) ^ 2 * g m' * ‖wTarget M m'‖ ^ 2 =
        (p : ℝ) ^ 2 * ((p - 1 : ℕ) : ℝ) * ∑ r : Fin p, (((p - 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (p - 1), g (cosetPIdx p M 1 r j)) * ‖xStar r‖ ^ 2 := fun M hM g => by
    have h1mem : 1 ∈ unitModPPow p (M - 1) := (univP_mem_unitModPPow_iff hp).mpr ⟨Nat.one_lt_pow (by omega) hp.one_lt, hp.not_dvd_one⟩
    have hp1_ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show p - 1 ≠ 0 by have := hp.two_le; omega)
    rw [primModesPPow_coset_bijection hp hp_odd M hM, Finset.sum_biUnion (univCN_cosetP_disjoint hp hp_odd hM), Finset.sum_congr rfl fun m0 hm0 => show _ = if m0 = 1 then
        (p : ℝ) ^ 2 * ((p - 1 : ℕ) : ℝ) * ∑ r : Fin p, (((p - 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (p - 1), g (cosetPIdx p M 1 r j)) * ‖xStar r‖ ^ 2 else 0 by
      rw [Finset.sum_image (fun a _ b _ h => univCN_cosetPIdx_inj hp hp_odd hM hm0 h)]
      by_cases h1 : m0 = 1
      · subst h1; simp only [↓reduceIte, Fintype.sum_prod_type]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_congr rfl fun j _ => by rw [hw_n M hM r j], ← Finset.sum_mul, ← Finset.mul_sum]; field_simp [hp1_ne]
      · simp only [h1, ↓reduceIte]; exact Finset.sum_eq_zero fun q _ => by dsimp [wTarget]; rw [univCN_cosetPIdx_mod_pred hp hp_odd hM, Nat.mod_eq_of_lt ((univP_mem_unitModPPow_iff hp).mp hm0).1, ite_eq_right h1]; simp,
      Finset.sum_ite_eq', ite_eq_left h1mem]
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1_pos_r : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p - 1 by have := hp.two_le; omega)
  have hnorm_eq : ∀ M, 2 ≤ M → ∑ m ∈ primModesPPow p M, ‖f M m‖ ^ 2 = (p : ℝ) * ((p - 1 : ℕ) : ℝ) * ∑ r : Fin p, ‖xStar r‖ ^ 2 := fun M hM => by
    have hiso := univCN_col_iso_parseval hp hp_odd hord hM c hc (f M)
    rw [Finset.sum_congr rfl fun m' hm' => by rw [hG_exact M hM m' hm', norm_mul, mul_pow, Complex.norm_natCast],
      show ∑ m' ∈ primModesPPow p (M + 1), (p : ℝ) ^ 2 * ‖wTarget M m'‖ ^ 2 = ∑ m' ∈ primModesPPow p (M + 1), (p : ℝ) ^ 2 * 1 * ‖wTarget M m'‖ ^ 2 by simp, hsum_w M hM (fun _ => 1)] at hiso
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hp1_pos_r.ne', one_mul] at hiso; nlinarith [hiso]
  refine ⟨f, fun M hM => by rw [hnorm_eq M hM]; positivity, ?_⟩
  have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα
  have hct : ∀ r : Fin p, Continuous (fun θ : ℝ => cosetAvgP p θ ((2 : ℝ) ^ (-α)) r.1 * ‖xStar r‖ ^ 2) := fun r =>
    (continuous_const.mul (continuous_const.div ((continuous_const.sub ((continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).mul continuous_const)).norm.pow 2) fun θ =>
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (ne_one_sub_lt_one (by
        dsimp only [Pi.mul_apply, Function.comp_apply]
        rw [norm_mul, norm_eZ_one, mul_one, norm_mul, show -((p - 1 : ℕ) : ℂ) * Complex.I * θ = ((-((p - 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hz0 _)]; exact pow_lt_one₀ hz0.le hz1 (by have := hp.two_le; omega)))))).mul_const _
  have hsum_c : ∀ s : Finset (Fin p), Continuous (fun θ : ℝ => ∑ r ∈ s, cosetAvgP p θ ((2 : ℝ) ^ (-α)) r.1 * ‖xStar r‖ ^ 2) := fun s => by
    classical induction s using Finset.induction_on with | empty => simp [continuous_const] | @insert a t hat ih => simp_rw [Finset.sum_insert hat]; exact (hct a).add ih
  have hcont := ((hsum_c Finset.univ).const_mul (p : ℝ)).div_const (∑ r : Fin p, ‖xStar r‖ ^ 2)
  have hθ : Tendsto (fun M : ℕ => 2 * Real.pi / (((p - 1) * p ^ M : ℕ) : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (by simpa only [Nat.cast_mul, Nat.cast_pow] using (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp.one_lt : (1 : ℝ) < p)).const_mul_atTop hp1_pos_r)
  have hlim := hcont.continuousAt.tendsto.comp hθ; rw [Function.comp_def, hx_eq, mul_div_cancel_right₀ _ hx_pos.ne'] at hlim
  refine hlim.congr' ?_; filter_upwards [eventually_ge_atTop 2] with M hM
  have hnum : ∑ m' ∈ primModesPPow p (M + 1), ‖∑ m ∈ primModesPPow p M, syracuseStepOperatorMatrixP p M c α m' m * f M m‖ ^ 2 =
      (p : ℝ) ^ 2 * ((p - 1 : ℕ) : ℝ) * ∑ r : Fin p, cosetAvgP p (2 * Real.pi / (((p - 1) * p ^ M : ℕ) : ℝ)) ((2 : ℝ) ^ (-α)) r.1 * ‖xStar r‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun m' hm' => by
      unfold syracuseStepOperatorMatrixP; rw [show ∑ m ∈ primModesPPow p M, syracuseDiagLambdaP p (M + 1) m' α * syracuseCouplingGP p M c m' m * f M m =
          syracuseDiagLambdaP p (M + 1) m' α * ((p : ℂ) * wTarget M m') by rw [← hG_exact M hM m' hm', Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
        norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_natCast],
      show ∑ m' ∈ primModesPPow p (M + 1), ‖syracuseDiagLambdaP p (M + 1) m' α‖ ^ 2 * ((p : ℝ) ^ 2 * ‖wTarget M m'‖ ^ 2) =
          ∑ m' ∈ primModesPPow p (M + 1), (p : ℝ) ^ 2 * ‖syracuseDiagLambdaP p (M + 1) m' α‖ ^ 2 * ‖wTarget M m'‖ ^ 2 from Finset.sum_congr rfl fun _ _ => by ring,
      hsum_w M hM (fun m' => ‖syracuseDiagLambdaP p (M + 1) m' α‖ ^ 2)]
    exact congrArg _ (Finset.sum_congr rfl fun r _ => congrArg (· * ‖xStar r‖ ^ 2) (by simpa [cosetPIdx] using cosetAvgP_eq_mean_diagLambdaP_sq hp hp_odd M 1 r.1 hM hα))
  rw [hnum, hnorm_eq M hM]; field_simp [hp_pos_r.ne', hp1_pos_r.ne', hx_pos.ne']

end CollatzAnalytic
/- APAF Bioinformatics | SyracuseUniversalCosetOperatorNormBase.lean | Approved | 2026-12-31 -/
