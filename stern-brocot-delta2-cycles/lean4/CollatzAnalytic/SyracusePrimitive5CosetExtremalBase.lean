/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracusePrimitive5AliasingAndCosetBase
import Mathlib.Tactic

/-!
# Syracuse 5-Adic 20-Mode Coset Extremality and Asymptotic Sharpness (`SB #756`)
Exports: `primModes5_coset20_bijection`, `range_G5_coset_zero_sum_decomp`, `coset20_hermitian_toeplitz_quadform`, `coset20_quadform_le_sigma_plus5_sq`,
`syracuse_step_operator5_l2_norm_le_sigma_plus5`, `syracuse_step_operator5_norm_asymptotic_sharpness`.
Closure: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`, `p5_twin_q1_closed_ours = false`.
Zero `sorry`, `native_decide`, `maxHeartbeats`, `MeasureTheory`.
-/

namespace CollatzAnalytic
open Finset Complex Filter Topology
open scoped BigOperators

private lemma fin_dvd5_eq {n : ℕ} (hn : n ≤ 5) (a b : Fin n) : (5 : ℤ) ∣ ((a.1 : ℤ) - b.1) ↔ a = b :=
  ⟨fun ⟨q, hq⟩ => Fin.ext (by have := a.2; have := b.2; omega), fun h => by subst h; simp⟩
private lemma eZ5_orthog_fin4 (j k : Fin 4) :
    ∑ r : Fin 5, eZ 5 (((j.1 : ℤ) - k.1) * r.1) = if j = k then 5 else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun r => eZ 5 (((j.1 : ℤ) - k.1) * r)) 5, eZ_geom_sum (by decide : 0 < 5) ((j.1 : ℤ) - k.1)]
  have hd : ((5 : ℕ) : ℤ) ∣ ((j.1 : ℤ) - k.1) ↔ j = k := by exact_mod_cast fin_dvd5_eq (by decide) j k
  by_cases h : j = k
  · simp [h]
  · simp [h, show ¬ ((5 : ℤ) ∣ ((j.1 : ℤ) - k.1)) from mt hd.mp h]
private lemma hs5_inv_sq : (1 / (Real.sqrt 5 : ℂ)) * (1 / (Real.sqrt 5 : ℂ)) = 1 / 5 := by
  have hs5 : (Real.sqrt 5 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs5]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
private lemma fibre5_eq (M w₁ : ℕ) (hM : 2 ≤ M) (hw₁ : w₁ ∈ unitMod5Pow M) :
    (unitMod5Pow M).filter (fun w₂ => w₁ % 5 ^ (M - 1) = w₂ % 5 ^ (M - 1)) = (Finset.range 5).image fun k => w₁ % 5 ^ (M - 1) + k * 5 ^ (M - 1) := by
  set r := w₁ % 5 ^ (M - 1); have h5M := pow5_M_eq M hM; have hr_lt := Nat.mod_lt w₁ (by positivity : 0 < 5 ^ (M - 1))
  have hr_nd : ¬ (5 ∣ r) := fun hd => (mem_unitMod5Pow_iff.mp hw₁).2 (by
    rw [← Nat.div_add_mod w₁ (5 ^ (M - 1))]; exact dvd_add (dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega)) _) hd)
  ext w₂; simp only [Finset.mem_filter, mem_unitMod5Pow_iff, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨⟨hlt, _⟩, hm⟩ => ⟨w₂ / 5 ^ (M - 1), Nat.div_lt_of_lt_mul (by omega), by linarith [Nat.div_add_mod w₂ (5 ^ (M - 1))]⟩,
    fun ⟨k, hk, h⟩ => h ▸ ⟨⟨by
        have h1 : k * 5 ^ (M - 1) + 5 ^ (M - 1) ≤ 5 * 5 ^ (M - 1) := by
          simpa [Nat.succ_mul] using Nat.mul_le_mul_right (5 ^ (M - 1)) hk
        have h2 : r < 5 ^ (M - 1) := hr_lt; rw [h5M]; linarith, fun hd => hr_nd ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) k)).mp hd)⟩,
      by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]⟩⟩

/-! ## Section 1: 20-Mode Coset Indexing & Bijection -/

/-- Canonical 20-mode coset index `m' = (m0 + 4 * r * 5^(M - 1) + j * 5^M) % (4 * 5^M)`. -/
def coset20Idx (M m0 : ℕ) (r : Fin 5) (j : Fin 4) : ℕ := (m0 + 4 * r.1 * 5 ^ (M - 1) + j.1 * 5 ^ M) % (4 * 5 ^ M)
lemma coset20Idx_mod_pred (M m0 : ℕ) (hM : 2 ≤ M) (r : Fin 5) (j : Fin 4) :
    coset20Idx M m0 r j % 5 ^ (M - 1) = m0 % 5 ^ (M - 1) := by
  unfold coset20Idx; have h5p := pow5_M_eq M hM; rw [Nat.mod_mod_of_dvd _ ⟨20, by rw [h5p]; ring⟩,
    show m0 + 4 * r.1 * 5 ^ (M - 1) + j.1 * 5 ^ M = m0 + (4 * r.1 + 5 * j.1) * 5 ^ (M - 1) by rw [h5p]; ring, Nat.add_mul_mod_self_right]
lemma coset20Idx_div_pred_mod5 (M m0 : ℕ) (hM : 2 ≤ M) (hm0 : m0 < 5 ^ (M - 1)) (r : Fin 5) (j : Fin 4) :
    (coset20Idx M m0 r j / 5 ^ (M - 1)) % 5 = (4 * r.1) % 5 := by
  unfold coset20Idx; have h5p := pow5_M_eq M hM; have hpos : 0 < 5 ^ (M - 1) := by positivity
  rw [show m0 + 4 * r.1 * 5 ^ (M - 1) + j.1 * 5 ^ M = m0 + (4 * r.1 + 5 * j.1) * 5 ^ (M - 1) by rw [h5p]; ring,
    show 4 * 5 ^ M = 5 ^ (M - 1) * 20 by rw [h5p]; ring, Nat.mod_mul_right_div_self, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hm0, zero_add]; omega
lemma coset20Idx_mod_M (M m0 : ℕ) (hM : 2 ≤ M) (hm0 : m0 < 5 ^ (M - 1)) (r : Fin 5) (j : Fin 4) :
    coset20Idx M m0 r j % 5 ^ M = m0 + ((4 * r.1) % 5) * 5 ^ (M - 1) := by
  unfold coset20Idx; have h5p := pow5_M_eq M hM
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_left _ 4), show m0 + 4 * r.1 * 5 ^ (M - 1) + j.1 * 5 ^ M = (m0 + ((4 * r.1) % 5) * 5 ^ (M - 1)) +
      (4 * r.1 / 5 + j.1) * 5 ^ M by have := Nat.div_add_mod (4 * r.1) 5; rw [h5p]; nlinarith, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
  have := Nat.mod_lt (4 * r.1) (by decide : 0 < 5); rw [h5p]; nlinarith
lemma coset20Idx_mem_prim (M m0 : ℕ) (hM : 2 ≤ M) (hm0 : m0 ∈ unitMod5Pow (M - 1))
    (r : Fin 5) (j : Fin 4) : coset20Idx M m0 r j ∈ primModes5Pow (M + 1) := by
  rw [mem_primModes5Pow_iff, Nat.add_sub_cancel]; refine ⟨Nat.mod_lt _ (by positivity), fun hd => ?_⟩; have h5d : 5 ∣ 5 ^ (M - 1) := dvd_pow_self 5 (by omega)
  have hm := congrArg (· % 5) (coset20Idx_mod_pred M m0 hM r j)
  rw [Nat.mod_mod_of_dvd _ h5d, Nat.mod_mod_of_dvd _ h5d] at hm; have := (mem_unitMod5Pow_iff.mp hm0).2; omega
lemma coset20Idx_inj (M m0 : ℕ) (hM : 2 ≤ M) (hm0 : m0 ∈ unitMod5Pow (M - 1)) :
    Function.Injective (fun p : Fin 5 × Fin 4 => coset20Idx M m0 p.1 p.2) := by
  rintro ⟨r1, j1⟩ ⟨r2, j2⟩ heq; have hm0_lt := (mem_unitMod5Pow_iff.mp hm0).1
  have hr_eq : r1 = r2 := Fin.ext (by
    have h1 := congrArg (fun x => (x / 5 ^ (M - 1)) % 5) heq; dsimp only at h1
    rw [coset20Idx_div_pred_mod5 M m0 hM hm0_lt r1 j1, coset20Idx_div_pred_mod5 M m0 hM hm0_lt r2 j2] at h1; have := r1.2; have := r2.2; omega)
  subst hr_eq; have h4M : ∀ k : ℕ, 5 ^ k % 4 = 1 := fun k => by induction k with | zero => norm_num | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  have h1 := congrArg (· % 4) heq; dsimp only at h1; unfold coset20Idx at h1
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 4 _), Nat.mod_mod_of_dvd _ (dvd_mul_right 4 _)] at h1
  have h4 : ∀ j : Fin 4, (m0 + 4 * r1.1 * 5 ^ (M - 1) + j.1 * 5 ^ M) % 4 = (m0 + j.1) % 4 := fun j => by
    rw [Nat.add_mod, Nat.add_mod m0, show (4 * r1.1 * 5 ^ (M - 1)) % 4 = 0 by rw [mul_assoc, Nat.mul_mod_right],
      Nat.mul_mod j.1, h4M M]; simp [Nat.add_mod]
  rw [h4 j1, h4 j2] at h1; have hj : j1.1 ≡ j2.1 [MOD 4] := Nat.ModEq.add_left_cancel' m0 h1
  rw [Nat.ModEq, Nat.mod_eq_of_lt j1.2, Nat.mod_eq_of_lt j2.2] at hj; exact Prod.ext rfl (Fin.ext hj)
lemma coset20_disjoint (M : ℕ) (hM : 2 ≤ M) :
    Set.PairwiseDisjoint (unitMod5Pow (M - 1) : Set ℕ) fun m0 => (Finset.univ : Finset (Fin 5 × Fin 4)).image fun p => coset20Idx M m0 p.1 p.2 := by
  intro a ha b hb hab; change Disjoint _ _; rw [Finset.disjoint_left]; intro x hxa hxb
  rcases Finset.mem_image.mp hxa with ⟨⟨r1, j1⟩, _, rfl⟩; rcases Finset.mem_image.mp hxb with ⟨⟨r2, j2⟩, _, heq⟩; have hm := congrArg (· % 5 ^ (M - 1)) heq.symm
  rw [coset20Idx_mod_pred M a hM, coset20Idx_mod_pred M b hM,
    Nat.mod_eq_of_lt (mem_unitMod5Pow_iff.mp ha).1, Nat.mod_eq_of_lt (mem_unitMod5Pow_iff.mp hb).1] at hm; exact hab hm
/-- Exact bijection decomposing `primModes5Pow (M + 1)` into disjoint 20-mode cosets. -/
theorem primModes5_coset20_bijection (M : ℕ) (hM : 2 ≤ M) :
    primModes5Pow (M + 1) = (unitMod5Pow (M - 1)).biUnion fun m0 => (Finset.univ : Finset (Fin 5 × Fin 4)).image fun p => coset20Idx M m0 p.1 p.2 :=
  (Finset.eq_of_subset_of_card_le
    (fun _ hm' => by rcases Finset.mem_biUnion.mp hm' with ⟨m0, hm0, hmem⟩
                     rcases Finset.mem_image.mp hmem with ⟨⟨r, j⟩, _, rfl⟩; exact coset20Idx_mem_prim M m0 hM hm0 r j)
    (by rw [Finset.card_biUnion (coset20_disjoint M hM), Finset.sum_congr rfl fun m0 hm0 =>
            (Finset.card_image_of_injective _ (coset20Idx_inj M m0 hM hm0)).trans (by decide : _ = 20),
          Finset.sum_const, smul_eq_mul, card_unitMod5Pow (M - 1) (by omega), card_primModes5Pow (M + 1) (by omega),
          show M - 1 - 1 = M - 2 by omega, show M + 1 - 2 = M - 1 by omega,
          show 5 ^ (M - 1) = 5 * 5 ^ (M - 2) by conv_lhs => rw [show M - 1 = (M - 2) + 1 by omega, pow_succ']]; omega)).symm

/-! ## Section 2: Modular Inverse `uOf5` & Range Zero-Sum Decomposition -/

noncomputable def cInvMod5 (M : ℕ) (c : ℤ) (hc : ¬ ((5 : ℤ) ∣ c)) : ℕ :=
  Classical.choose (exists_inv5 (ndvd5_emod_toNat (Nat.succ_pos M) c hc) (n := M + 1))
lemma cInvMod5_spec (M : ℕ) (c : ℤ) (hc : ¬ ((5 : ℤ) ∣ c)) :
    (c.emod (5 ^ (M + 1) : ℤ)).toNat * cInvMod5 M c hc ≡ 1 [MOD 5 ^ (M + 1)] :=
  Classical.choose_spec (exists_inv5 (ndvd5_emod_toNat (Nat.succ_pos M) c hc) (n := M + 1))
lemma cInvMod5_ndvd5 (M : ℕ) (c : ℤ) (hc : ¬ ((5 : ℤ) ∣ c)) : ¬ (5 ∣ cInvMod5 M c hc) := inv_ndvd5 (Nat.succ_pos M) (cInvMod5_spec M c hc)
noncomputable def uOf5 (M : ℕ) (c : ℤ) (hc : ¬ ((5 : ℤ) ∣ c)) (w : ℕ) : ℕ := ((5 * (w : ℤ) + c).emod (5 ^ (M + 1) : ℤ)).toNat * cInvMod5 M c hc
lemma yOf5_ndvd5 (M : ℕ) (c : ℤ) (hc : ¬ ((5 : ℤ) ∣ c)) (w : ℕ) :
    ¬ (5 ∣ ((5 * (w : ℤ) + c).emod (5 ^ (M + 1) : ℤ)).toNat) :=
  ndvd5_emod_toNat (Nat.succ_pos M) _ fun hd => hc ((dvd_add_right (dvd_mul_right (5 : ℤ) w)).mp hd)
lemma uOf5_inj (M : ℕ) (c : ℤ) (hc : ¬ ((5 : ℤ) ∣ c)) :
    Set.InjOn (fun w => uOf5 M c hc w % 5 ^ (M + 1)) (unitMod5Pow M : Set ℕ) := by
  have hm : ∀ w, (uOf5 M c hc w : ℤ) * ((c.emod (5 ^ (M + 1) : ℤ)).toNat : ℤ) ≡
      5 * (w : ℤ) + c [ZMOD (5 ^ (M + 1) : ℤ)] := fun w => by
    have hcv : ((c.emod (5 ^ (M + 1) : ℤ)).toNat : ℤ) * (cInvMod5 M c hc : ℤ) ≡ 1 [ZMOD (5 ^ (M + 1) : ℤ)] := by exact_mod_cast cInvMod5_spec M c hc
    unfold uOf5; rw [Nat.cast_mul]
    calc _ = (((5 * (w : ℤ) + c).emod (5 ^ (M + 1) : ℤ)).toNat : ℤ) *
              (((c.emod (5 ^ (M + 1) : ℤ)).toNat : ℤ) * (cInvMod5 M c hc : ℤ)) := by ring
      _ ≡ (5 * (w : ℤ) + c) * 1 [ZMOD (5 ^ (M + 1) : ℤ)] := (emod5_toNat_modEq (M + 1) _).mul hcv
      _ = _ := mul_one _
  intro w₁ hw₁ w₂ hw₂ heq; rcases Int.modEq_iff_dvd.mp ((hm w₁).symm.trans (((Int.natCast_modEq_iff.mpr heq).mul_right _).trans (hm w₂))) with ⟨k, hk⟩
  have h5d : (5 : ℤ) ^ (M + 1) ∣ 5 * ((w₂ : ℤ) - w₁) := ⟨k, by linarith⟩; rw [pow_succ'] at h5d
  have hmod : w₁ % 5 ^ M = w₂ % 5 ^ M := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ((mul_dvd_mul_iff_left (by norm_num : (5 : ℤ) ≠ 0)).mp h5d))
  rwa [Nat.mod_eq_of_lt (mem_unitMod5Pow_iff.mp hw₁).1, Nat.mod_eq_of_lt (mem_unitMod5Pow_iff.mp hw₂).1] at hmod
lemma uOf5_mod25_props (M : ℕ) (hM : 2 ≤ M) (c : ℤ) (hc : ¬ ((5 : ℤ) ∣ c)) (w : ℕ) (hw : ¬ (5 ∣ w)) :
    ¬ (5 ∣ uOf5 M c hc w) ∧ uOf5 M c hc w % 5 = 1 ∧ uOf5 M c hc w % 25 ≠ 1 ∧
      dlog5Pow (M + 1) (uOf5 M c hc w) % 4 = 0 ∧ (dlog5Pow (M + 1) (uOf5 M c hc w) / 4) % 5 ≠ 0 := by
  have hnd := ndvd5_mul (yOf5_ndvd5 M c hc w) (cInvMod5_ndvd5 M c hc)
  have h25n : 25 ∣ 5 ^ (M + 1) := by rw [show (25 : ℕ) = 5 ^ 2 by decide]; exact pow_dvd_pow 5 (by omega)
  have h25z : (25 : ℤ) ∣ (5 ^ (M + 1) : ℤ) := by exact_mod_cast h25n
  have hu25 : (uOf5 M c hc w : ℤ) ≡ 5 * (w : ℤ) * (cInvMod5 M c hc : ℤ) + 1 [ZMOD 25] := by
    unfold uOf5; rw [Nat.cast_mul]
    calc _ ≡ (5 * (w : ℤ) + c) * (cInvMod5 M c hc : ℤ) [ZMOD 25] := ((emod5_toNat_modEq (M + 1) _).of_dvd h25z).mul_right _
      _ = 5 * (w : ℤ) * (cInvMod5 M c hc : ℤ) + c * (cInvMod5 M c hc : ℤ) := by ring
      _ ≡ 5 * (w : ℤ) * (cInvMod5 M c hc : ℤ) + ((c.emod (5 ^ (M + 1) : ℤ)).toNat : ℤ) * (cInvMod5 M c hc : ℤ) [ZMOD 25] :=
            Int.ModEq.add_left _ (((emod5_toNat_modEq (M + 1) c).of_dvd h25z).symm.mul_right _)
      _ ≡ _ [ZMOD 25] := Int.ModEq.add_left _ (Int.natCast_modEq_iff.mpr ((cInvMod5_spec M c hc).of_dvd h25n))
  have hm5m : uOf5 M c hc w ≡ 1 [MOD 5] := Int.natCast_modEq_iff.mp
    ((hu25.of_dvd (by norm_num : (5 : ℤ) ∣ 25)).trans (Int.modEq_iff_dvd.mpr ⟨-(w * cInvMod5 M c hc), by ring⟩))
  have hm25 : uOf5 M c hc w % 25 ≠ 1 := fun h1 => by
    have h1m : uOf5 M c hc w ≡ 1 [MOD 25] := by change _ % 25 = 1 % 25; simpa using h1
    rcases Int.modEq_iff_dvd.mp (hu25.symm.trans (Int.natCast_modEq_iff.mpr h1m)) with ⟨k, hk⟩
    exact ndvd5_mul hw (cInvMod5_ndvd5 M c hc) (Int.natCast_dvd_natCast.mp ⟨-k, by push_cast at hk ⊢; linarith⟩)
  have hpw := (two_pow_dlog5Pow (M := M + 1) (Nat.succ_pos M) hnd).of_dvd h25n; have hdiv4 : dlog5Pow (M + 1) (uOf5 M c hc w) % 4 = 0 := by
    have h0 := (order_two_mod_five_pow 1 (by decide) _).mp (by simpa using (hpw.of_dvd (by decide : 5 ∣ 25)).trans hm5m)
    exact Nat.mod_eq_zero_of_dvd (by simpa [uOf5] using h0)
  refine ⟨hnd, by simpa [Nat.ModEq] using hm5m, hm25, hdiv4, fun h0 => hm25 ?_⟩
  have h125 : 2 ^ dlog5Pow (M + 1) (uOf5 M c hc w) ≡ 1 [MOD 25] := by
    rw [show (25 : ℕ) = 5 ^ 2 by decide]; exact (order_two_mod_five_pow 2 (by decide) _).mpr (by omega)
  have htr : uOf5 M c hc w ≡ 1 [MOD 25] := hpw.symm.trans h125; simpa [Nat.ModEq] using htr
lemma chi5Pow_coset20 (M m0 u : ℕ) (hM : 2 ≤ M) (r : Fin 5) (j : Fin 4)
    (hd4 : dlog5Pow (M + 1) u % 4 = 0) :
    chi5Pow (M + 1) (coset20Idx M m0 r j) u = chi5Pow (M + 1) m0 u * omega5 ^ ((4 * r.1 * (dlog5Pow (M + 1) u / 4)) % 5) := by
  unfold chi5Pow; simp only [Nat.add_sub_cancel]; set d := dlog5Pow (M + 1) u; set s := d / 4
  have hmod : (coset20Idx M m0 r j : ℤ) * (d : ℤ) ≡ (m0 : ℤ) * (d : ℤ) +
      ((4 * 5 ^ (M - 1) : ℕ) : ℤ) * ((4 * r.1 * s : ℕ) : ℤ) [ZMOD ((4 * 5 ^ M : ℕ) : ℤ)] := by
    refine ((Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ (4 * 5 ^ M))).mul_right (d : ℤ)).trans ?_
    rw [show (d : ℤ) = 4 * (s : ℤ) by omega]; exact Int.modEq_iff_dvd.mpr ⟨-(j.1 * s), by push_cast; ring⟩
  refine (eZ_modEq (by positivity) hmod).trans ?_; rw [eZ_add]; congr 1
  rw [show 4 * 5 ^ M = 5 * (4 * 5 ^ (M - 1)) by have := pow5_M_eq M hM; omega,
    eZ_div_mul 5 (4 * 5 ^ (M - 1)) (by positivity), ← omega5_pow_eq_eZ, omega5_pow_mod]
lemma chi5_mul_inv_conj (M : ℕ) (c : ℤ) (hc : ¬ ((5 : ℤ) ∣ c)) (m' w : ℕ) :
    chi5Pow (M + 1) m' (c.emod (5 ^ (M + 1) : ℤ)).toNat * starRingEnd ℂ (chi5Pow (M + 1) m' ((5 * (w : ℤ) + c).emod (5 ^ (M + 1) : ℤ)).toNat) =
    starRingEnd ℂ (chi5Pow (M + 1) m' (uOf5 M c hc w)) := by
  have hcn := ndvd5_emod_toNat (Nat.succ_pos M) c hc; have hvn := cInvMod5_ndvd5 M c hc; have hm := chi5Pow_mul (M := M + 1) (Nat.succ_pos M) (m := m') hcn hvn
  rw [chi5Pow_mod_eq (Nat.succ_pos M) (ndvd5_mul hcn hvn) (cInvMod5_spec M c hc), chi5Pow_one (M + 1) m' (Nat.succ_pos M)] at hm
  have h1 : chi5Pow (M + 1) m' (c.emod (5 ^ (M + 1) : ℤ)).toNat = starRingEnd ℂ (chi5Pow (M + 1) m' (cInvMod5 M c hc)) := by
    calc _ = chi5Pow (M + 1) m' _ * (chi5Pow (M + 1) m' (cInvMod5 M c hc) *
              starRingEnd ℂ (chi5Pow (M + 1) m' (cInvMod5 M c hc))) := by rw [chi5Pow_mul_conj, mul_one]
      _ = _ := by rw [← mul_assoc, ← hm, one_mul]
  rw [h1, ← map_mul, mul_comm (chi5Pow (M + 1) m' (cInvMod5 M c hc)), ← chi5Pow_mul (M := M + 1) (Nat.succ_pos M) (m := m') (yOf5_ndvd5 M c hc w) hvn]; rfl
/-- Exact range decomposition of `G_{M, c}^{(5)}`: `j`-invariant and zero `r`-sum per coset. -/
theorem range_G5_coset_zero_sum_decomp (M : ℕ) (hM : 2 ≤ M) (c : ℤ) (hc : ¬ ((5 : ℤ) ∣ c)) (f : ℕ → ℂ) :
    let y : ℕ → ℂ := fun m' => ∑ m ∈ primModes5Pow M, syracuseCouplingG5 M c m' m * f m
    let zvec : ℕ → ℂ := fun m' => chi5Pow (M + 1) m' (c.emod (5 ^ (M + 1) : ℤ)).toNat * y m'
    (∀ m', ‖zvec m'‖ = ‖y m'‖) ∧ (∀ m0 ∈ unitMod5Pow (M - 1), ∀ (r : Fin 5) (j : Fin 4), zvec (coset20Idx M m0 r j) = zvec (coset20Idx M m0 r 0)) ∧
    (∀ m0 ∈ unitMod5Pow (M - 1), ∀ j : Fin 4, ∑ r : Fin 5, zvec (coset20Idx M m0 r j) = 0) := by
  let y : ℕ → ℂ := fun m' => ∑ m ∈ primModes5Pow M, syracuseCouplingG5 M c m' m * f m
  let zvec : ℕ → ℂ := fun m' => chi5Pow (M + 1) m' (c.emod (5 ^ (M + 1) : ℤ)).toNat * y m'; let qC : ℂ := 1 / ((4 * 5 ^ (M - 1) : ℕ) : ℂ)
  have hz_rw : ∀ m', zvec m' = qC * ∑ w ∈ unitMod5Pow M,
      (∑ m ∈ primModes5Pow M, chi5Pow M m w * f m) * starRingEnd ℂ (chi5Pow (M + 1) m' (uOf5 M c hc w)) := fun m' => by
    change chi5Pow (M + 1) m' (c.emod (5 ^ (M + 1) : ℤ)).toNat * (∑ m ∈ primModes5Pow M, syracuseCouplingG5 M c m' m * f m) = _
    have hst : ∀ m ∈ primModes5Pow M, chi5Pow (M + 1) m' (c.emod (5 ^ (M + 1) : ℤ)).toNat * (syracuseCouplingG5 M c m' m * f m) =
        qC * ∑ w ∈ unitMod5Pow M, (chi5Pow M m w * f m) * starRingEnd ℂ (chi5Pow (M + 1) m' (uOf5 M c hc w)) := fun m _ => by
      unfold syracuseCouplingG5; change chi5Pow (M + 1) m' _ * (qC * (∑ w ∈ unitMod5Pow M, chi5Pow M m w * _) * f m) = _
      rw [show chi5Pow (M + 1) m' (c.emod (5 ^ (M + 1) : ℤ)).toNat * (qC * (∑ w ∈ unitMod5Pow M, chi5Pow M m w *
              starRingEnd ℂ (chi5Pow (M + 1) m' ((5 * (w : ℤ) + c).emod (5 ^ (M + 1) : ℤ)).toNat)) * f m)
          = qC * ((chi5Pow (M + 1) m' (c.emod (5 ^ (M + 1) : ℤ)).toNat * ∑ w ∈ unitMod5Pow M, chi5Pow M m w *
                starRingEnd ℂ (chi5Pow (M + 1) m' ((5 * (w : ℤ) + c).emod (5 ^ (M + 1) : ℤ)).toNat)) * f m) by ring, Finset.mul_sum, Finset.sum_mul]
      exact congrArg (qC * ·) (Finset.sum_congr rfl fun w _ => by rw [← chi5_mul_inv_conj M c hc m' w]; ring)
    rw [Finset.mul_sum, Finset.sum_congr rfl hst, ← Finset.mul_sum, Finset.sum_comm]
    exact congrArg (qC * ·) (Finset.sum_congr rfl fun _ _ => (Finset.sum_mul ..).symm)
  refine ⟨fun m' => by change ‖chi5Pow (M + 1) m' _ * y m'‖ = ‖y m'‖; rw [norm_mul, norm_chi5Pow, one_mul], fun m0 _ r j => by
      change zvec _ = zvec _; rw [hz_rw, hz_rw]; refine congrArg _ (Finset.sum_congr rfl fun w hw => ?_)
      have hd4 := (uOf5_mod25_props M hM c hc w (mem_unitMod5Pow_iff.mp hw).2).2.2.2.1
      rw [chi5Pow_coset20 M m0 _ hM r j hd4, chi5Pow_coset20 M m0 _ hM r 0 hd4], fun m0 _ j => by
      change ∑ r : Fin 5, zvec (coset20Idx M m0 r j) = 0; simp_rw [hz_rw]; rw [← Finset.mul_sum, Finset.sum_comm]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w hw => ?_)
      obtain ⟨_, _, _, hd4, hnd5⟩ := uOf5_mod25_props M hM c hc w (mem_unitMod5Pow_iff.mp hw).2; set s := dlog5Pow (M + 1) (uOf5 M c hc w) / 4
      have hterm : ∀ r : Fin 5, (∑ m ∈ primModes5Pow M, chi5Pow M m w * f m) * starRingEnd ℂ (chi5Pow (M + 1) (coset20Idx M m0 r j) (uOf5 M c hc w)) =
          ((∑ m ∈ primModes5Pow M, chi5Pow M m w * f m) * starRingEnd ℂ (chi5Pow (M + 1) m0 (uOf5 M c hc w))) * eZ 5 (-(4 * (s : ℤ)) * r.1) := fun r => by
        rw [chi5Pow_coset20 M m0 _ hM r j hd4, map_mul, ← omega5_pow_mod, omega5_pow_eq_eZ, eZ_conj,
          show -((4 * r.1 * s : ℕ) : ℤ) = -(4 * (s : ℤ)) * r.1 by push_cast; ring, mul_assoc]
      have hnd : ¬ (((5 : ℕ) : ℤ) ∣ -(4 * (s : ℤ))) := fun hd => hnd5 <| by
        have hd' : 5 ∣ 4 * s := by exact_mod_cast dvd_neg.mp hd
        have := ((by decide : Nat.Prime 5).dvd_mul.mp hd').resolve_left (by decide); omega
      rw [Finset.sum_congr rfl fun r _ => hterm r, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun r => eZ 5 (-(4 * (s : ℤ)) * r)) 5,
        eZ_geom_sum (by decide : 0 < 5), ite_eq_right hnd, mul_zero]⟩

/-! ## Section 3: 5-Point DFT & 4×4 Hermitian Toeplitz Quadratic Form -/

private lemma dft5_quad_c (x : Fin 5 → ℂ) (hx : ∑ r : Fin 5, x r = 0)
    (w : Fin 4 → ℂ) (hw : ∀ k : Fin 4, w k = (1 / (Real.sqrt 5 : ℂ)) * ∑ r : Fin 5, eZ 5 ((k.1 + 1 : ℤ) * r.1) * x r)
    (g : Fin 5 → ℝ) :
    ((∑ r : Fin 5, g r * ‖x r‖ ^ 2 : ℝ) : ℂ) = ∑ j : Fin 4, ∑ k : Fin 4, starRingEnd ℂ (w j) *
      ((1 / 5 : ℂ) * ∑ r : Fin 5, (g r : ℂ) * eZ 5 (((j.1 : ℤ) - k.1) * r.1)) * w k := by
  have hinv_x : ∀ r : Fin 5, x r = (1 / (Real.sqrt 5 : ℂ)) * ∑ k : Fin 4, eZ 5 (-((k.1 + 1 : ℤ) * r.1)) * w k := fun r => by
    have hgeom : ∀ s : Fin 5, ∑ k ∈ Finset.range 4, eZ 5 (((k : ℤ) + 1) * ((s.1 : ℤ) - r.1)) = (if s = r then (5 : ℂ) else 0) - 1 := fun s => by
      have hg := eZ_geom_sum (by decide : 0 < 5) ((s.1 : ℤ) - r.1)
      have hsp : ∑ k ∈ Finset.range 5, eZ 5 (((s.1 : ℤ) - r.1) * k) = 1 + ∑ k ∈ Finset.range 4, eZ 5 (((k : ℤ) + 1) * ((s.1 : ℤ) - r.1)) := by
        rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, mul_zero, eZ_zero, add_comm]
        exact congrArg (1 + ·) (Finset.sum_congr rfl fun k _ => by congr 1; push_cast; ring)
      have hd : ((5 : ℕ) : ℤ) ∣ ((s.1 : ℤ) - r.1) ↔ s = r := by exact_mod_cast fin_dvd5_eq (by decide) s r
      rw [hsp] at hg; by_cases h : s = r
      · simp only [h, ↓reduceIte, sub_self, dvd_zero] at hg ⊢; linear_combination hg
      · have hnd : ¬ (((5 : ℕ) : ℤ) ∣ ((s.1 : ℤ) - r.1)) := mt hd.mp h
        simp only [h, ↓reduceIte, hnd] at hg ⊢; linear_combination hg
    have hstep : ∀ k : Fin 4, (1 / (Real.sqrt 5 : ℂ)) * (eZ 5 (-((k.1 + 1 : ℤ) * r.1)) * w k) =
        (1 / 5 : ℂ) * ∑ s : Fin 5, x s * eZ 5 (((k.1 : ℤ) + 1) * ((s.1 : ℤ) - r.1)) := fun k => by
      rw [hw k, mul_left_comm (eZ 5 _), ← mul_assoc, hs5_inv_sq]; refine congrArg ((1 / 5 : ℂ) * ·) ((Finset.mul_sum ..).trans (Finset.sum_congr rfl fun s _ => ?_))
      rw [show eZ 5 (-((k.1 + 1 : ℤ) * r.1)) * (eZ 5 ((k.1 + 1 : ℤ) * s.1) * x s) =
        x s * (eZ 5 (-((k.1 + 1 : ℤ) * r.1)) * eZ 5 ((k.1 + 1 : ℤ) * s.1)) by ring, ← eZ_add]
      congr 2; ring
    rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ => hstep k, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl fun s _ => by
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => eZ 5 (((k : ℤ) + 1) * ((s.1 : ℤ) - r.1))) 4,
          hgeom s, mul_sub, mul_one], Finset.sum_sub_distrib, hx, sub_zero,
      Finset.sum_congr rfl fun s _ => show x s * (if s = r then (5 : ℂ) else 0) = if s = r then x r * 5 else 0 by
        by_cases h : s = r <;> simp [h], Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ r)]; ring
  have hnsq : ∀ r : Fin 5, ((‖x r‖ ^ 2 : ℝ) : ℂ) = (1 / 5 : ℂ) * ∑ j : Fin 4, ∑ k : Fin 4,
      starRingEnd ℂ (w j) * w k * eZ 5 (((j.1 : ℤ) - k.1) * r.1) := fun r => by
    rw [c_norm_sq_eq, hinv_x r, map_mul, map_sum,
      show starRingEnd ℂ (1 / (Real.sqrt 5 : ℂ)) = 1 / (Real.sqrt 5 : ℂ) by rw [map_div₀, map_one, Complex.conj_ofReal],
      mul_mul_mul_comm, hs5_inv_sq, Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by
        rw [map_mul, eZ_conj, neg_neg, show eZ 5 (((j.1 : ℤ) + 1) * r.1) * starRingEnd ℂ (w j) * (eZ 5 (-(((k.1 : ℤ) + 1) * r.1)) * w k) =
          starRingEnd ℂ (w j) * w k * (eZ 5 (((j.1 : ℤ) + 1) * r.1) * eZ 5 (-(((k.1 : ℤ) + 1) * r.1))) by ring, ← eZ_add]; congr 2; ring)
  rw [Complex.ofReal_sum]
  calc _ = ∑ r : Fin 5, ∑ j : Fin 4, ∑ k : Fin 4,
          (1 / 5 : ℂ) * (starRingEnd ℂ (w j) * w k * ((g r : ℂ) * eZ 5 (((j.1 : ℤ) - k.1) * r.1))) := Finset.sum_congr rfl fun r _ => by
          rw [Complex.ofReal_mul, hnsq r, show (g r : ℂ) * ((1 / 5 : ℂ) * ∑ j : Fin 4, ∑ k : Fin 4,
              starRingEnd ℂ (w j) * w k * eZ 5 (((j.1 : ℤ) - k.1) * r.1)) =
            ∑ j : Fin 4, (1 / 5 : ℂ) * ((g r : ℂ) * ∑ k : Fin 4, starRingEnd ℂ (w j) * w k * eZ 5 (((j.1 : ℤ) - k.1) * r.1)) by
            rw [← mul_assoc, mul_comm (g r : ℂ), mul_assoc, Finset.mul_sum, Finset.mul_sum]]
          refine Finset.sum_congr rfl fun j _ => by
            rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
/-- Exact 4×4 Hermitian Toeplitz reduction of `∑ r : Fin 5, a_r(θ₀) ‖x_r‖^2` for zero-sum `x`. -/
theorem coset20_hermitian_toeplitz_quadform (θ₀ : ℝ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (x : Fin 5 → ℂ) (hx : ∑ r : Fin 5, x r = 0) :
    let w : Fin 4 → ℂ := fun k => (1 / (Real.sqrt 5 : ℂ)) * ∑ r : Fin 5, eZ 5 ((k.1 + 1 : ℤ) * r.1) * x r
    (∑ r : Fin 5, ‖x r‖ ^ 2 = ∑ k : Fin 4, ‖w k‖ ^ 2) ∧ (∑ r : Fin 5, cosetAvg5 θ₀ z r.1 * ‖x r‖ ^ 2 =
      (∑ j : Fin 4, ∑ k : Fin 4, starRingEnd ℂ (w j) * toeplitzCoeff5 θ₀ z ((j.1 + 5 - k.1) % 5) * w k).re) := by
  intro w; refine ⟨?_, ?_⟩
  · have h1 := dft5_quad_c x hx w (fun _ => rfl) (fun _ => 1); simp only [one_mul, Complex.ofReal_one] at h1
    have hdiag : ∑ j : Fin 4, ∑ k : Fin 4, starRingEnd ℂ (w j) * ((1 / 5 : ℂ) * ∑ r : Fin 5, eZ 5 (((j.1 : ℤ) - k.1) * r.1)) * w k =
        ((∑ k : Fin 4, ‖w k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      have hterm : ∀ k : Fin 4, starRingEnd ℂ (w j) * ((1 / 5 : ℂ) * ∑ r : Fin 5, eZ 5 (((j.1 : ℤ) - k.1) * r.1)) * w k =
          if k = j then starRingEnd ℂ (w j) * w j else 0 := fun k => by
        rw [eZ5_orthog_fin4 j k]; by_cases h : k = j
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j), ← c_norm_sq_eq]
    rw [hdiag] at h1; exact_mod_cast h1
  · have h2 := congrArg Complex.re (dft5_quad_c x hx w (fun _ => rfl) (fun r => cosetAvg5 θ₀ z r.1))
    rw [Complex.ofReal_re] at h2; rw [h2]; refine congrArg Complex.re (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_)
    have hcoeff : (1 / 5 : ℂ) * ∑ r : Fin 5, ((cosetAvg5 θ₀ z r.1 : ℝ) : ℂ) * eZ 5 (((j.1 : ℤ) - k.1) * r.1) =
        toeplitzCoeff5 θ₀ z ((j.1 + 5 - k.1) % 5) := by
      set d : ℕ := (j.1 + 5 - k.1) % 5; have hd : d < 5 := Nat.mod_lt _ (by decide); rw [← toeplitzCoeff5_dft_eq θ₀ hz0 hz1 d hd]; congr 1
      rw [Fin.sum_univ_eq_sum_range (fun r => ((cosetAvg5 θ₀ z r : ℝ) : ℂ) * eZ 5 (((j.1 : ℤ) - k.1) * r)) 5]
      refine Finset.sum_congr rfl fun r _ => congrArg _ <| by
        rw [← omega5_pow_mod, omega5_pow_eq_eZ]; refine eZ_modEq (by decide : 0 < 5) ?_
        have hdm : (d : ℤ) ≡ (j.1 : ℤ) - k.1 [ZMOD 5] := by dsimp [d]; have := j.2; have := k.2; rw [Int.ModEq]; omega
        exact (hdm.mul_right r).symm.trans (Int.modEq_iff_dvd.mpr ⟨(4 - (d : ℤ)) * r, by push_cast [Nat.cast_sub hd.le]; ring⟩)
    exact congrArg (fun t => starRingEnd ℂ (w j) * t * w k) hcoeff

/-! ## Section 4: 2×2 Block Bound & Exact Extremality at `θ₀ = 0` -/

private lemma sym2_quad_le (A B D x y : ℝ) :
    A * x ^ 2 + 2 * B * x * y + D * y ^ 2 ≤ ((A + D) / 2 + Real.sqrt (((A - D) / 2) ^ 2 + B ^ 2)) * (x ^ 2 + y ^ 2) := by
  set r : ℝ := Real.sqrt (((A - D) / 2) ^ 2 + B ^ 2); have hcs : ((A - D) / 2 * (x ^ 2 - y ^ 2) + 2 * B * x * y) ^ 2 ≤ (r * (x ^ 2 + y ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg ((A - D) / 2 * (2 * x * y) - B * (x ^ 2 - y ^ 2))]
  linarith [le_of_sq_le_sq hcs (mul_nonneg (Real.sqrt_nonneg _) (by positivity))]
private lemma toeplitz4_real_zero_le (c0 c1 c2 : ℝ) (hc1 : 0 < c1) (hc2 : 0 < c2) (u : Fin 4 → ℝ) :
    ∑ j : Fin 4, ∑ k : Fin 4, u j * (if (j.1 + 5 - k.1) % 5 = 0 then c0
        else if (j.1 + 5 - k.1) % 5 = 1 ∨ (j.1 + 5 - k.1) % 5 = 4 then c1 else c2) * u k ≤
      ((2 * c0 + c1 + c2) / 2 + Real.sqrt (((c1 - c2) / 2) ^ 2 + (c1 + c2) ^ 2)) * ∑ j : Fin 4, (u j) ^ 2 := by
  simp only [Fin.sum_univ_four]; norm_num; set p1 := u 0 + u 3; set p2 := u 1 + u 2; set q1 := u 0 - u 3; set q2 := u 1 - u 2
  have hev := sym2_quad_le (c0 + c2) (c1 + c2) (c0 + c1) p1 p2; have hodd := sym2_quad_le (c0 - c2) (c1 - c2) (c0 - c1) q1 q2
  have hlam : (c0 - c2 + (c0 - c1)) / 2 + Real.sqrt (((c0 - c2 - (c0 - c1)) / 2) ^ 2 + (c1 - c2) ^ 2) ≤
      (2 * c0 + c1 + c2) / 2 + Real.sqrt (((c1 - c2) / 2) ^ 2 + (c1 + c2) ^ 2) := by
    linarith [Real.sqrt_le_sqrt (show ((c0 - c2 - (c0 - c1)) / 2) ^ 2 + (c1 - c2) ^ 2 ≤ ((c1 - c2) / 2) ^ 2 + (c1 + c2) ^ 2 by nlinarith)]
  rw [show (c0 + c2 + (c0 + c1)) / 2 = (2 * c0 + c1 + c2) / 2 by ring, show ((c0 + c2 - (c0 + c1)) / 2) ^ 2 = ((c1 - c2) / 2) ^ 2 by ring] at hev
  nlinarith [hev, hodd, mul_le_mul_of_nonneg_right hlam (by positivity : 0 ≤ q1 ^ 2 + q2 ^ 2),
    show (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 = (p1 ^ 2 + p2 ^ 2 + q1 ^ 2 + q2 ^ 2) / 2 by dsimp [p1, p2, q1, q2]; ring,
    show u 0 * c0 * u 0 + u 0 * c1 * u 1 + u 0 * c2 * u 2 + u 0 * c2 * u 3 + (u 1 * c1 * u 0 + u 1 * c0 * u 1 + u 1 * c1 * u 2 + u 1 * c2 * u 3) +
      (u 2 * c2 * u 0 + u 2 * c1 * u 1 + u 2 * c0 * u 2 + u 2 * c1 * u 3) + (u 3 * c2 * u 0 + u 3 * c2 * u 1 + u 3 * c1 * u 2 + u 3 * c0 * u 3) =
      ((c0 + c2) * p1 ^ 2 + 2 * (c1 + c2) * p1 * p2 + (c0 + c1) * p2 ^ 2 +
       ((c0 - c2) * q1 ^ 2 + 2 * (c1 - c2) * q1 * q2 + (c0 - c1) * q2 ^ 2)) / 2 by dsimp [p1, p2, q1, q2]; ring]
private lemma toeplitz0_re_eq {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (d : ℕ) :
    toeplitzCoeff5 0 z d = ((((1 - z) / (1 + z)) / (1 - z ^ 20) *
      (if d % 5 = 0 then 1 + z ^ 20 else if d % 5 = 1 ∨ d % 5 = 4 then z ^ 4 + z ^ 16 else z ^ 8 + z ^ 12) : ℝ) : ℂ) := by
  rw [toeplitzCoeff5_zero_eq hz0 hz1 d]; congr 1; have : d % 5 = 0 ∨ d % 5 = 1 ∨ d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4 := by omega
  rcases this with h | h | h | h | h <;> simp [h] <;> ring
/-- Universal 20-mode coset quadratic form bound with exact attainment at `θ₀ = 0`. -/
theorem coset20_quadform_le_sigma_plus5_sq (θ₀ : ℝ) {α : ℝ} (hα : 0 < α)
    (x : Fin 5 → ℂ) (hx : ∑ r : Fin 5, x r = 0) :
    5 * ∑ r : Fin 5, cosetAvg5 θ₀ ((2 : ℝ) ^ (-α)) r.1 * ‖x r‖ ^ 2 ≤ sigmaPlus5Sq α * ∑ r : Fin 5, ‖x r‖ ^ 2 := by
  set z : ℝ := (2 : ℝ) ^ (-α); have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα; have ⟨hparsev, hquad⟩ := coset20_hermitian_toeplitz_quadform θ₀ hz0 hz1 x hx
  set w : Fin 4 → ℂ := fun k => (1 / (Real.sqrt 5 : ℂ)) * ∑ r : Fin 5, eZ 5 ((k.1 + 1 : ℤ) * r.1) * x r
  set s0 : ℝ := 1 + z ^ 20; set s1 : ℝ := z ^ 4 + z ^ 16; set s2 : ℝ := z ^ 8 + z ^ 12; set P : ℝ := ((1 - z) / (1 + z)) / (1 - z ^ 20)
  have hP_pos : 0 < P := div_pos (div_pos (sub_pos.mpr hz1) (by linarith)) (sub_pos.mpr (pow_lt_one₀ hz0.le hz1 (by decide)))
  have hdom : (∑ j : Fin 4, ∑ k : Fin 4, starRingEnd ℂ (w j) * toeplitzCoeff5 θ₀ z ((j.1 + 5 - k.1) % 5) * w k).re ≤
      P * ∑ j : Fin 4, ∑ k : Fin 4, ‖w j‖ * (if (j.1 + 5 - k.1) % 5 = 0 then s0
          else if (j.1 + 5 - k.1) % 5 = 1 ∨ (j.1 + 5 - k.1) % 5 = 4 then s1 else s2) * ‖w k‖ := by
    rw [Finset.mul_sum]; refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_); rw [norm_mul, norm_mul, Complex.norm_conj]
    have hle := (coset20_toeplitz_entry_abs_le_zero θ₀ hz0 hz1 ((j.1 + 5 - k.1) % 5)).1; rw [toeplitz0_re_eq hz0 hz1, Complex.ofReal_re, Nat.mod_mod] at hle
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (norm_nonneg (w j))) (norm_nonneg (w k))).trans_eq (by dsimp [P, s0, s1, s2]; ring)
  have hblk := toeplitz4_real_zero_le s0 s1 s2 (by positivity) (by positivity) (fun j => ‖w j‖)
  have hsp : 5 * P * ((2 * s0 + s1 + s2) / 2 + Real.sqrt (((s1 - s2) / 2) ^ 2 + (s1 + s2) ^ 2)) = sigmaPlus5Sq α := by
    unfold sigmaPlus5Sq; dsimp [P, s0, s1, s2]; ring
  rw [hquad, hparsev]
  calc 5 * (∑ j : Fin 4, ∑ k : Fin 4, starRingEnd ℂ (w j) * toeplitzCoeff5 θ₀ z ((j.1 + 5 - k.1) % 5) * w k).re
      ≤ 5 * (P * ∑ j : Fin 4, ∑ k : Fin 4, ‖w j‖ * (if (j.1 + 5 - k.1) % 5 = 0 then s0
          else if (j.1 + 5 - k.1) % 5 = 1 ∨ (j.1 + 5 - k.1) % 5 = 4 then s1 else s2) * ‖w k‖) := by linarith [hdom]
    _ = (5 * P) * ∑ j : Fin 4, ∑ k : Fin 4, ‖w j‖ * (if (j.1 + 5 - k.1) % 5 = 0 then s0
          else if (j.1 + 5 - k.1) % 5 = 1 ∨ (j.1 + 5 - k.1) % 5 = 4 then s1 else s2) * ‖w k‖ := by ring
    _ ≤ (5 * P) * (((2 * s0 + s1 + s2) / 2 + Real.sqrt (((s1 - s2) / 2) ^ 2 + (s1 + s2) ^ 2)) * ∑ j : Fin 4, ‖w j‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hblk (by positivity)
    _ = sigmaPlus5Sq α * ∑ k : Fin 4, ‖w k‖ ^ 2 := by rw [← hsp]; ring
private noncomputable def idft5 (w0 : Fin 4 → ℂ) : Fin 5 → ℂ := fun k => (1 / (Real.sqrt 5 : ℂ)) * ∑ l : Fin 4, eZ 5 (-((l.1 + 1 : ℤ) * k.1)) * w0 l
private lemma idft5_props (w0 : Fin 4 → ℂ) :
    (∑ r : Fin 5, idft5 w0 r = 0) ∧ (∀ k : Fin 4, (1 / (Real.sqrt 5 : ℂ)) * ∑ r : Fin 5, eZ 5 ((k.1 + 1 : ℤ) * r.1) * idft5 w0 r = w0 k) := by
  refine ⟨?_, fun k => ?_⟩
  · unfold idft5; rw [← Finset.mul_sum, Finset.sum_comm]; refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l _ => ?_)
    have hnd : ¬ (((5 : ℕ) : ℤ) ∣ -(l.1 + 1 : ℤ)) := fun h => by
      have := Int.le_of_dvd (by omega : (0 : ℤ) < l.1 + 1) (dvd_neg.mp h); have := l.2; omega
    have he : ∑ r : Fin 5, eZ 5 (-((l.1 + 1 : ℤ) * r.1)) * w0 l = w0 l * ∑ r ∈ Finset.range 5, eZ 5 (-(l.1 + 1 : ℤ) * r) := by
      rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun r => eZ 5 (-((l.1 + 1 : ℤ) * r)) * w0 l) 5]; exact Finset.sum_congr rfl fun r _ => by rw [mul_comm]; congr 2
    rw [he, eZ_geom_sum (by decide : 0 < 5) (-(l.1 + 1 : ℤ)), ite_eq_right hnd, mul_zero]
  · have hst : ∀ r : Fin 5, (1 / (Real.sqrt 5 : ℂ)) * (eZ 5 ((k.1 + 1 : ℤ) * r.1) * idft5 w0 r) =
        (1 / 5 : ℂ) * ∑ l : Fin 4, w0 l * eZ 5 (((k.1 : ℤ) - l.1) * r.1) := fun r => by
      unfold idft5; rw [mul_left_comm (eZ 5 _), ← mul_assoc, hs5_inv_sq]; refine congrArg ((1 / 5 : ℂ) * ·) ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_; rw [show eZ 5 ((k.1 + 1 : ℤ) * r.1) * (eZ 5 (-((l.1 + 1 : ℤ) * r.1)) * w0 l) =
        w0 l * (eZ 5 ((k.1 + 1 : ℤ) * r.1) * eZ 5 (-((l.1 + 1 : ℤ) * r.1))) by ring, ← eZ_add]; congr 2; ring
    have hdiag : ∀ l : Fin 4, w0 l * ∑ r : Fin 5, eZ 5 (((k.1 : ℤ) - l.1) * r.1) = if l = k then w0 l * 5 else 0 := fun l => by
      rw [eZ5_orthog_fin4 k l]; by_cases h : l = k
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [Finset.mul_sum, Finset.sum_congr rfl fun r _ => hst r, ← Finset.mul_sum, Finset.sum_comm,
      Finset.sum_congr rfl fun l _ => by rw [← Finset.mul_sum, hdiag l], Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ k)]; ring
/-- Exact eigenvector on `Fin 5` attaining `sigmaPlus5Sq α` at `θ₀ = 0`. -/
noncomputable def coset20ExtremalVec (α : ℝ) : Fin 5 → ℂ := let z : ℝ := (2 : ℝ) ^ (-α); let s1 : ℝ := z ^ 4 + z ^ 16; let s2 : ℝ := z ^ 8 + z ^ 12
  let u1 : ℝ := s1 + s2; let u2 : ℝ := (s1 - s2) / 2 + Real.sqrt (((s1 - s2) / 2) ^ 2 + (s1 + s2) ^ 2)
  idft5 ![u1, u2, u2, u1]
lemma coset20ExtremalVec_spec {α : ℝ} (hα : 0 < α) :
    let x := coset20ExtremalVec α
    (∑ r : Fin 5, x r = 0) ∧ (0 < ∑ r : Fin 5, ‖x r‖ ^ 2) ∧
    (5 * ∑ r : Fin 5, cosetAvg5 0 ((2 : ℝ) ^ (-α)) r.1 * ‖x r‖ ^ 2 = sigmaPlus5Sq α * ∑ r : Fin 5, ‖x r‖ ^ 2) := by
  set z : ℝ := (2 : ℝ) ^ (-α); have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα; set s0 : ℝ := 1 + z ^ 20; set s1 : ℝ := z ^ 4 + z ^ 16; set s2 : ℝ := z ^ 8 + z ^ 12
  set rad : ℝ := Real.sqrt (((s1 - s2) / 2) ^ 2 + (s1 + s2) ^ 2); set u1 : ℝ := s1 + s2; set u2 : ℝ := (s1 - s2) / 2 + rad; set w0 : Fin 4 → ℂ := ![u1, u2, u2, u1]
  have ⟨hsum0, hdft⟩ := idft5_props w0; change (∑ r : Fin 5, idft5 w0 r = 0) ∧ (0 < ∑ r : Fin 5, ‖idft5 w0 r‖ ^ 2) ∧
    (5 * ∑ r : Fin 5, cosetAvg5 0 z r.1 * ‖idft5 w0 r‖ ^ 2 = sigmaPlus5Sq α * ∑ r : Fin 5, ‖idft5 w0 r‖ ^ 2)
  have ⟨hparsev, hquad⟩ := coset20_hermitian_toeplitz_quadform 0 hz0 hz1 _ hsum0; dsimp only at hparsev hquad; simp_rw [hdft] at hparsev hquad
  have hnorm_eq : ∑ k : Fin 4, ‖w0 k‖ ^ 2 = 2 * (u1 ^ 2 + u2 ^ 2) := by
    rw [Fin.sum_univ_four]; change ‖(u1 : ℂ)‖ ^ 2 + ‖(u2 : ℂ)‖ ^ 2 + ‖(u2 : ℂ)‖ ^ 2 + ‖(u1 : ℂ)‖ ^ 2 = _
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  refine ⟨hsum0, by rw [hparsev, hnorm_eq]; nlinarith [show 0 < u1 by positivity, sq_nonneg u2], ?_⟩
  set P : ℝ := ((1 - z) / (1 + z)) / (1 - z ^ 20)
  have ht : ∀ j k : Fin 4, (starRingEnd ℂ (w0 j) * toeplitzCoeff5 0 z ((j.1 + 5 - k.1) % 5) * w0 k).re =
      (w0 j).re * (P * (if (j.1 + 5 - k.1) % 5 = 0 then s0
        else if (j.1 + 5 - k.1) % 5 = 1 ∨ (j.1 + 5 - k.1) % 5 = 4 then s1 else s2)) * (w0 k).re := fun j k => by
    rw [toeplitz0_re_eq hz0 hz1, Nat.mod_mod]; have him : ∀ k : Fin 4, (w0 k).im = 0 := fun k => by fin_cases k <;> simp [w0]
    rw [Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, him j, him k, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hre_eq : (∑ j : Fin 4, ∑ k : Fin 4, starRingEnd ℂ (w0 j) * toeplitzCoeff5 0 z ((j.1 + 5 - k.1) % 5) * w0 k).re =
      P * (2 * (s0 + s2) * u1 ^ 2 + 4 * (s1 + s2) * u1 * u2 + 2 * (s0 + s1) * u2 ^ 2) := by
    rw [Complex.re_sum]; simp_rw [Complex.re_sum, ht]; simp only [Fin.sum_univ_four]; have h0 : (w0 0).re = u1 := rfl; have h1 : (w0 1).re = u2 := rfl
    have h2 : (w0 2).re = u2 := rfl; have h3 : (w0 3).re = u1 := rfl; rw [h0, h1, h2, h3]; norm_num; ring
  have hr2 : rad ^ 2 = ((s1 - s2) / 2) ^ 2 + (s1 + s2) ^ 2 := Real.sq_sqrt (by positivity); rw [hquad, hparsev, hre_eq, hnorm_eq]; unfold sigmaPlus5Sq
  have h1 : (s0 + s2) * u1 ^ 2 + 2 * (s1 + s2) * u1 * u2 + (s0 + s1) * u2 ^ 2 = ((2 * s0 + s1 + s2) / 2 + rad) * (u1 ^ 2 + u2 ^ 2) := by
    dsimp [u1, u2]; linear_combination -((s1 - s2) / 2 + rad) * hr2
  change 5 * (P * _) = 5 * ((1 - z) / (1 + z)) * ((2 * s0 + s1 + s2) / 2 + rad) / (1 - z ^ 20) * _
  rw [show 5 * ((1 - z) / (1 + z)) * ((2 * s0 + s1 + s2) / 2 + rad) / (1 - z ^ 20) = 5 * P * ((2 * s0 + s1 + s2) / 2 + rad) by dsimp [P]; ring]
  linear_combination 10 * P * h1

/-! ## Section 5: Universal `ℓ²` Norm Bound & Sharpness via Exact Row-Gram Projector -/

lemma col_iso_parseval5 (M : ℕ) (hM : 2 ≤ M) (c : ℤ) (hc : ¬ ((5 : ℤ) ∣ c)) (f : ℕ → ℂ) :
    ∑ m' ∈ primModes5Pow (M + 1), ‖∑ m ∈ primModes5Pow M, syracuseCouplingG5 M c m' m * f m‖ ^ 2 = 5 * ∑ m ∈ primModes5Pow M, ‖f m‖ ^ 2 := by
  have hiso := (syracuseCouplingG5_column_isometry_and_row_norm M hM c hc).1
  have hc_eq : ((∑ m' ∈ primModes5Pow (M + 1), ‖∑ m ∈ primModes5Pow M, syracuseCouplingG5 M c m' m * f m‖ ^ 2 : ℝ) : ℂ) =
      ((5 * ∑ m ∈ primModes5Pow M, ‖f m‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum]; simp_rw [c_norm_sq_eq]
    have hexp : ∀ m', starRingEnd ℂ (∑ m₁ ∈ primModes5Pow M, syracuseCouplingG5 M c m' m₁ * f m₁) *
          (∑ m₂ ∈ primModes5Pow M, syracuseCouplingG5 M c m' m₂ * f m₂) = ∑ m₁ ∈ primModes5Pow M, ∑ m₂ ∈ primModes5Pow M, starRingEnd ℂ (f m₁) * f m₂ *
          (starRingEnd ℂ (syracuseCouplingG5 M c m' m₁) * syracuseCouplingG5 M c m' m₂) := fun m' => by
      rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun m₁ _ => ?_; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m₂ _ => by rw [map_mul]; ring
    rw [Finset.sum_congr rfl fun m' _ => hexp m', Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun m₁ hm₁ => ?_; rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun m₂ hm₂ => ?_).trans
      ((Finset.sum_ite_eq (primModes5Pow M) m₁ (fun m₂ => 5 * (starRingEnd ℂ (f m₁) * f m₂))).trans (by simp [hm₁]))
    rw [← Finset.mul_sum, hiso m₁ hm₁ m₂ hm₂]; by_cases h : m₁ = m₂
    · subst h; simp; ring
    · simp [h]
  exact_mod_cast hc_eq

/-- Universal finite-`M` `ℓ²` operator norm bound for `T_{M, c}^{(5)}`. -/
theorem syracuse_step_operator5_l2_norm_le_sigma_plus5
    (M : ℕ) (hM : 2 ≤ M) (c : ℤ) (hc : ¬ ((5 : ℤ) ∣ c)) {α : ℝ} (hα : 0 < α) (f : ℕ → ℂ) :
    ∑ m' ∈ primModes5Pow (M + 1), ‖∑ m ∈ primModes5Pow M, syracuseStepOperatorMatrix5 M c α m' m * f m‖ ^ 2 ≤
      sigmaPlus5Sq α * ∑ m ∈ primModes5Pow M, ‖f m‖ ^ 2 := by
  let y : ℕ → ℂ := fun m' => ∑ m ∈ primModes5Pow M, syracuseCouplingG5 M c m' m * f m
  let zvec : ℕ → ℂ := fun m' => chi5Pow (M + 1) m' (c.emod (5 ^ (M + 1) : ℤ)).toNat * y m'
  have ⟨hzn, hjin, hsum0⟩ := range_G5_coset_zero_sum_decomp M hM c hc f; dsimp only at hzn hjin hsum0
  simp_rw [show ∀ m', ‖∑ m ∈ primModes5Pow M, syracuseStepOperatorMatrix5 M c α m' m * f m‖ ^ 2 =
      ‖syracuseDiagLambda5 M m' α‖ ^ 2 * ‖zvec m'‖ ^ 2 from fun m' => by
    unfold syracuseStepOperatorMatrix5; rw [show ∑ m ∈ primModes5Pow M, syracuseDiagLambda5 M m' α * syracuseCouplingG5 M c m' m * f m =
      syracuseDiagLambda5 M m' α * y m' by dsimp [y]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, norm_mul, mul_pow, hzn m']]
  rw [primModes5_coset20_bijection M hM, Finset.sum_biUnion (coset20_disjoint M hM)]
  calc _ ≤ ∑ m0 ∈ unitMod5Pow (M - 1), (sigmaPlus5Sq α / 5) *
          ∑ m' ∈ (Finset.univ : Finset (Fin 5 × Fin 4)).image (fun p => coset20Idx M m0 p.1 p.2), ‖zvec m'‖ ^ 2 := Finset.sum_le_sum fun m0 hm0 => by
          rw [Finset.sum_image (fun p _ q _ h => coset20Idx_inj M m0 hM hm0 h), Finset.sum_image (fun p _ q _ h => coset20Idx_inj M m0 hM hm0 h),
            show ∑ p : Fin 5 × Fin 4, ‖syracuseDiagLambda5 M (coset20Idx M m0 p.1 p.2) α‖ ^ 2 * ‖zvec (coset20Idx M m0 p.1 p.2)‖ ^ 2 =
              4 * ∑ r : Fin 5, cosetAvg5 (Real.pi * (m0 : ℝ) / ((2 * 5 ^ M : ℕ) : ℝ))
                ((2 : ℝ) ^ (-α)) r.1 * ‖zvec (coset20Idx M m0 r 0)‖ ^ 2 by
              rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
              have hj_eq : ∀ j : Fin 4, ‖zvec (coset20Idx M m0 r j)‖ ^ 2 = ‖zvec (coset20Idx M m0 r 0)‖ ^ 2 :=
                fun j => congrArg (fun c : ℂ => ‖c‖ ^ 2) (hjin m0 hm0 r j)
              rw [Finset.sum_congr rfl fun j _ => congrArg (‖syracuseDiagLambda5 M (coset20Idx M m0 r j) α‖ ^ 2 * ·) (hj_eq j),
                ← Finset.sum_mul, ← coset20_avg_a_r_eq M m0 r.1 hM hα]; dsimp [coset20Idx]; ring,
            show ∑ p : Fin 5 × Fin 4, ‖zvec (coset20Idx M m0 p.1 p.2)‖ ^ 2 = 4 * ∑ r : Fin 5, ‖zvec (coset20Idx M m0 r 0)‖ ^ 2 by
              rw [Fintype.sum_prod_type, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by
                have hj_eq : ∀ j : Fin 4, ‖zvec (coset20Idx M m0 r j)‖ ^ 2 = ‖zvec (coset20Idx M m0 r 0)‖ ^ 2 :=
                  fun j => congrArg (fun c : ℂ => ‖c‖ ^ 2) (hjin m0 hm0 r j)
                rw [Finset.sum_congr rfl fun j _ => hj_eq j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num]
          linarith [coset20_quadform_le_sigma_plus5_sq (Real.pi * (m0 : ℝ) / ((2 * 5 ^ M : ℕ) : ℝ)) hα
            (fun r => zvec (coset20Idx M m0 r 0)) (hsum0 m0 hm0 0)]
    _ = (sigmaPlus5Sq α / 5) * ∑ m' ∈ primModes5Pow (M + 1), ‖y m'‖ ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.sum_biUnion (coset20_disjoint M hM), ← primModes5_coset20_bijection M hM]
          exact congrArg _ (Finset.sum_congr rfl fun m' _ => by rw [hzn m'])
    _ = _ := by rw [col_iso_parseval5 M hM c hc f]; ring

private lemma subH5_card (M s : ℕ) (hs1 : 1 ≤ s) (hsM : s ≤ M + 1) :
    ((unitMod5Pow (M + 1)).filter (fun u => u % 5 ^ s = 1)).card = 5 ^ (M + 1 - s) := by
  have h1lt : 1 < 5 ^ s := Nat.one_lt_pow (by omega) (by decide)
  have heq : (unitMod5Pow (M + 1)).filter (fun u => u % 5 ^ s = 1) = (Finset.range (5 ^ (M + 1 - s))).image fun t => 1 + 5 ^ s * t := by
    ext u; simp only [Finset.mem_filter, mem_unitMod5Pow_iff, Finset.mem_image, Finset.mem_range]; exact ⟨fun ⟨⟨hlt, _⟩, hm⟩ => ⟨u / 5 ^ s, Nat.div_lt_of_lt_mul (by
        rw [show 5 ^ s * 5 ^ (M + 1 - s) = 5 ^ (M + 1) by rw [← pow_add]; congr 1; omega]; exact hlt), by linarith [Nat.div_add_mod u (5 ^ s)]⟩,
      fun ⟨t, ht, h⟩ => h ▸ ⟨⟨by
          have := (Nat.mul_le_mul_left (5 ^ s) ht).trans_eq (by rw [← pow_add]; congr 1; omega : 5 ^ s * 5 ^ (M + 1 - s) = 5 ^ (M + 1))
          linarith, ndvd5_one_add hs1⟩, by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1lt]⟩⟩
  rw [heq, Finset.card_image_of_injective _ fun a b h => Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 5 ^ s) (Nat.add_left_cancel h), Finset.card_range]
private lemma subH5_sum_chi (M s : ℕ) (hM : 2 ≤ M) (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (m' m'' : ℕ) :
    ∑ u ∈ (unitMod5Pow (M + 1)).filter (fun u => u % 5 ^ s = 1), starRingEnd ℂ (chi5Pow (M + 1) m' u) * chi5Pow (M + 1) m'' u =
    if m' % 5 ^ (M + 1 - s) = m'' % 5 ^ (M + 1 - s) then ((5 ^ (M + 1 - s) : ℕ) : ℂ) else 0 := by
  let g : ℕ → ℕ := fun j => 2 ^ (4 * 5 ^ (s - 1) * j) % 5 ^ (M + 1); have hord : 4 * 5 ^ M = 5 ^ (M + 1 - s) * (4 * 5 ^ (s - 1)) := by
    have : 5 ^ (M + 1 - s) * 5 ^ (s - 1) = 5 ^ M := by rw [← pow_add]; congr 1; omega
    linarith
  have hg_inj : Set.InjOn g (Finset.range (5 ^ (M + 1 - s)) : Set ℕ) := fun j1 hj1 j2 hj2 heq => by
    have h1 := Finset.mem_range.mp hj1; have h2 := Finset.mem_range.mp hj2
    have hd := (two_pow_modEq_iff_order5_dvd (M + 1) (Nat.succ_pos M) _ _).mp heq; rw [Nat.add_sub_cancel, hord] at hd
    have hst : ∀ x y, x ≤ y → y < 5 ^ (M + 1 - s) → 5 ^ (M + 1 - s) * (4 * 5 ^ (s - 1)) ∣
        4 * 5 ^ (s - 1) * y - 4 * 5 ^ (s - 1) * x → x = y := fun x y hxy hy hdv => by
      have hdv' := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 4 * 5 ^ (s - 1))).mp
        (show 4 * 5 ^ (s - 1) * 5 ^ (M + 1 - s) ∣ 4 * 5 ^ (s - 1) * (y - x) by
          rw [mul_comm (4 * 5 ^ (s - 1)) (5 ^ (M + 1 - s)), Nat.mul_sub_left_distrib]; exact hdv)
      by_contra hne; exact absurd (Nat.le_of_dvd (by omega) hdv') (by omega)
    rcases le_total j1 j2 with h | h
    · exact hst j1 j2 h h2 ((Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ h)).mp hd)
    · exact (hst j2 j1 h h1 ((Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ h)).mp hd.symm)).symm
  have h1lt : 1 < 5 ^ s := Nat.one_lt_pow (by omega) (by decide); have hfilt : (unitMod5Pow (M + 1)).filter (fun u => u % 5 ^ s = 1) = (Finset.range (5 ^ (M + 1 - s))).image g :=
    (Finset.eq_of_subset_of_card_le (fun u hu => by
      rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩; rw [Finset.mem_filter, mem_unitMod5Pow_iff]
      refine ⟨⟨Nat.mod_lt _ (by positivity), ndvd5_mod (Nat.succ_pos M) fun hd => by
          have := (by decide : Nat.Prime 5).dvd_of_dvd_pow hd; omega⟩, ?_⟩
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 5 (by omega))]; have := (order_two_mod_five_pow s hs1 (4 * 5 ^ (s - 1) * j)).mpr (dvd_mul_right _ _)
      change _ = 1 % 5 ^ s at this; rwa [Nat.mod_eq_of_lt h1lt] at this)
      (by rw [Finset.card_image_of_injOn hg_inj, Finset.card_range, subH5_card M s hs1 (by omega)])).symm
  rw [hfilt, Finset.sum_image hg_inj, Finset.sum_congr rfl fun j hj => show
      starRingEnd ℂ (chi5Pow (M + 1) m' (g j)) * chi5Pow (M + 1) m'' (g j) = eZ (5 ^ (M + 1 - s)) (((m'' : ℤ) - m') * j) by
    have hj' := Finset.mem_range.mp hj; have hnd0 : ¬ (5 ∣ 2 ^ (4 * 5 ^ (s - 1) * j)) := fun hd => by have := (by decide : Nat.Prime 5).dvd_of_dvd_pow hd; omega
    have hnd : ¬ (5 ∣ g j) := ndvd5_mod (Nat.succ_pos M) hnd0; have hdl : dlog5Pow (M + 1) (g j) = 4 * 5 ^ (s - 1) * j := by
      have hm := (two_pow_dlog5Pow (M := M + 1) (Nat.succ_pos M) hnd).trans (Nat.mod_modEq _ _)
      have hd := (two_pow_modEq_iff_order5_dvd (M + 1) (Nat.succ_pos M) _ _).mp hm
      have hlt := dlog5Pow_lt (M := M + 1) (Nat.succ_pos M) hnd; rw [Nat.add_sub_cancel] at hlt hd
      rw [Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by rw [hord]; nlinarith)] at hd; exact hd
    unfold chi5Pow; rw [Nat.add_sub_cancel, hdl, mul_comm, eZ_mul_conj,
      show (m'' : ℤ) * ((4 * 5 ^ (s - 1) * j : ℕ) : ℤ) - (m' : ℤ) * ((4 * 5 ^ (s - 1) * j : ℕ) : ℤ) =
        ((4 * 5 ^ (s - 1) : ℕ) : ℤ) * (((m'' : ℤ) - m') * j) by push_cast; ring,
      hord, eZ_div_mul (5 ^ (M + 1 - s)) (4 * 5 ^ (s - 1)) (by positivity)], eZ_geom_sum (by positivity)]
  have hiff : ((5 ^ (M + 1 - s) : ℕ) : ℤ) ∣ ((m'' : ℤ) - m') ↔ m' % 5 ^ (M + 1 - s) = m'' % 5 ^ (M + 1 - s) := by
    change _ ↔ m' ≡ m'' [MOD 5 ^ (M + 1 - s)]; rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
  by_cases h : m' % 5 ^ (M + 1 - s) = m'' % 5 ^ (M + 1 - s)
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
lemma syracuseCouplingG5_row_gram (M : ℕ) (hM : 2 ≤ M) (c : ℤ) (hc : ¬ ((5 : ℤ) ∣ c))
    (m' m'' : ℕ) (hm'' : m'' ∈ primModes5Pow (M + 1)) :
    ∑ m ∈ primModes5Pow M, syracuseCouplingG5 M c m' m * starRingEnd ℂ (syracuseCouplingG5 M c m'' m) =
      (5 / 4 : ℂ) * starRingEnd ℂ (chi5Pow (M + 1) m' (c.emod (5 ^ (M + 1) : ℤ)).toNat) * chi5Pow (M + 1) m'' (c.emod (5 ^ (M + 1) : ℤ)).toNat *
        ((if m' % 5 ^ M = m'' % 5 ^ M then 1 else 0) - (1 / 5 : ℂ) * (if m' % 5 ^ (M - 1) = m'' % 5 ^ (M - 1) then 1 else 0)) := by
  set q := 4 * 5 ^ (M - 1); set cn := (c.emod (5 ^ (M + 1) : ℤ)).toNat; let y : ℕ → ℕ := fun w => ((5 * (w : ℤ) + c).emod (5 ^ (M + 1) : ℤ)).toNat
  have hqc : starRingEnd ℂ (1 / ((4 * 5 ^ (M - 1) : ℕ) : ℂ)) = 1 / (q : ℂ) := by rw [map_div₀, map_one, map_natCast]
  have hexp : ∑ m ∈ primModes5Pow M, syracuseCouplingG5 M c m' m * starRingEnd ℂ (syracuseCouplingG5 M c m'' m) =
      (1 / ((q : ℂ) * q)) * ∑ w₁ ∈ unitMod5Pow M, ∑ w₂ ∈ unitMod5Pow M, starRingEnd ℂ (chi5Pow (M + 1) m' (y w₁)) * chi5Pow (M + 1) m'' (y w₂) *
          ((if w₁ = w₂ then (q : ℂ) else 0) - (if w₁ % 5 ^ (M - 1) = w₂ % 5 ^ (M - 1) then ((4 * 5 ^ (M - 2) : ℕ) : ℂ) else 0)) := by
    rw [Finset.sum_congr rfl fun m _ => by
      unfold syracuseCouplingG5; rw [map_mul, hqc, map_sum, mul_mul_mul_comm, one_div_mul_one_div, Finset.sum_mul_sum], ← Finset.mul_sum, Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun w₁ hw₁ => ?_)
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun w₂ hw₂ => by
      have hfactor : ∑ x ∈ primModes5Pow M, chi5Pow M x w₁ * starRingEnd ℂ (chi5Pow (M + 1) m' ((5 * (w₁ : ℤ) + c).emod (5 ^ (M + 1) : ℤ)).toNat) *
              starRingEnd ℂ (chi5Pow M x w₂ * starRingEnd ℂ (chi5Pow (M + 1) m'' ((5 * (w₂ : ℤ) + c).emod (5 ^ (M + 1) : ℤ)).toNat)) =
          starRingEnd ℂ (chi5Pow (M + 1) m' (y w₁)) * chi5Pow (M + 1) m'' (y w₂) *
            ∑ x ∈ primModes5Pow M, chi5Pow M x w₁ * starRingEnd ℂ (chi5Pow M x w₂) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by
          rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; dsimp only [y]; ring
      rw [hfactor, chi5Pow_prim_orthog M w₁ w₂ hM hw₁ hw₂]
  have hT2 : ∑ w₁ ∈ unitMod5Pow M, ∑ w₂ ∈ unitMod5Pow M, starRingEnd ℂ (chi5Pow (M + 1) m' (y w₁)) * chi5Pow (M + 1) m'' (y w₂) *
        (if w₁ % 5 ^ (M - 1) = w₂ % 5 ^ (M - 1) then ((4 * 5 ^ (M - 2) : ℕ) : ℂ) else 0) = 0 := Finset.sum_eq_zero fun w₁ hw₁ => by
      set r := w₁ % 5 ^ (M - 1); have h5M := pow5_M_eq M hM; have hy_nd := yOf5_ndvd5 M c hc r; obtain ⟨yinv, hyinv⟩ := exists_inv5 hy_nd (n := 1)
      have hlin_v : uCoeff5 (M - 1) * 2 ≡ 1 [MOD 5 ^ ((M + 1) - M)] := by
        rw [show (M + 1) - M = 1 by omega, pow_one]; have := (sixteen_pow_five_pow_eq (M - 1)).2; change _ % 5 = _ % 5; omega
      have hvan : ∑ w₂ ∈ (unitMod5Pow M).filter (fun w₂ => w₁ % 5 ^ (M - 1) = w₂ % 5 ^ (M - 1)), chi5Pow (M + 1) m'' (y w₂) = 0 := by
        rw [fibre5_eq M w₁ hM hw₁, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 5 ^ (M - 1)) (Nat.add_left_cancel h)),
          Finset.sum_congr rfl fun k _ => show chi5Pow (M + 1) m'' (y (r + k * 5 ^ (M - 1))) =
              chi5Pow (M + 1) m'' (y r) * eZ 5 ((m'' : ℤ) * 2 * yinv * k) by
            have hcong : y (r + k * 5 ^ (M - 1)) ≡ y r * (1 + 5 ^ M * (yinv * k)) [MOD 5 ^ (M + 1)] := by
              have h1 : (y (r + k * 5 ^ (M - 1)) : ℤ) ≡ (y r : ℤ) + 5 ^ M * k [ZMOD (5 ^ (M + 1) : ℤ)] :=
                (emod5_toNat_modEq (M + 1) (5 * ((r + k * 5 ^ (M - 1) : ℕ) : ℤ) + c)).trans
                  ((Int.modEq_iff_dvd.mpr ⟨0, by push_cast; rw [show (5 : ℤ) ^ M = 5 * 5 ^ (M - 1) by exact_mod_cast h5M]; ring⟩).trans
                    ((emod5_toNat_modEq (M + 1) (5 * (r : ℤ) + c)).symm.add_right (5 ^ M * k)))
              have h2 : (y r : ℤ) * (1 + 5 ^ M * (yinv * k)) ≡ (y r : ℤ) + 5 ^ M * k [ZMOD (5 ^ (M + 1) : ℤ)] := by
                have hy1 : (y r : ℤ) * yinv ≡ 1 [ZMOD 5] := by exact_mod_cast (by simpa [pow_one] using hyinv : y r * yinv ≡ 1 [MOD 5])
                rcases Int.modEq_iff_dvd.mp hy1 with ⟨t, ht⟩; exact Int.modEq_iff_dvd.mpr ⟨k * t, by rw [pow_succ]; linear_combination 5 ^ M * k * ht⟩
              exact Int.natCast_modEq_iff.mp (by exact_mod_cast h1.trans h2.symm)
            rw [chi5Pow_mod_eq (Nat.succ_pos M) (yOf5_ndvd5 M c hc _) hcong, chi5Pow_mul (Nat.succ_pos M) hy_nd (ndvd5_one_add (by omega)),
              chi5Pow_one_add_lin M (M + 1) m'' 2 (yinv * k) (by omega) (by omega) (by omega) hlin_v]
            simp only [show (M + 1) - M = 1 by omega, pow_one, Nat.cast_mul]; congr 2; ring, ← Finset.mul_sum, eZ_geom_sum (by decide : 0 < 5),
          ite_eq_right fun hd => ndvd5_mul (ndvd5_mul (mem_primModes5Pow_iff.mp hm'').2 (by decide : ¬ (5 ∣ 2)))
            (inv_ndvd5 (by decide) hyinv) (Int.natCast_dvd_natCast.mp (by simpa [Nat.cast_mul] using hd)), mul_zero]
      have hpull : ∑ w₂ ∈ unitMod5Pow M, starRingEnd ℂ (chi5Pow (M + 1) m' (y w₁)) * chi5Pow (M + 1) m'' (y w₂) *
            (if w₁ % 5 ^ (M - 1) = w₂ % 5 ^ (M - 1) then ((4 * 5 ^ (M - 2) : ℕ) : ℂ) else 0) =
          (starRingEnd ℂ (chi5Pow (M + 1) m' (y w₁)) * ((4 * 5 ^ (M - 2) : ℕ) : ℂ)) *
            ∑ w₂ ∈ (unitMod5Pow M).filter (fun w₂ => w₁ % 5 ^ (M - 1) = w₂ % 5 ^ (M - 1)), chi5Pow (M + 1) m'' (y w₂) := by
        rw [Finset.mul_sum, Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [hpull, hvan, mul_zero]
  have hT1 : ∑ w₁ ∈ unitMod5Pow M, ∑ w₂ ∈ unitMod5Pow M,
      starRingEnd ℂ (chi5Pow (M + 1) m' (y w₁)) * chi5Pow (M + 1) m'' (y w₂) * (if w₁ = w₂ then (q : ℂ) else 0) =
      (q : ℂ) * (starRingEnd ℂ (chi5Pow (M + 1) m' cn) * chi5Pow (M + 1) m'' cn) * ((if m' % 5 ^ M = m'' % 5 ^ M then ((5 ^ M : ℕ) : ℂ) else 0) -
          (if m' % 5 ^ (M - 1) = m'' % 5 ^ (M - 1) then ((5 ^ (M - 1) : ℕ) : ℂ) else 0)) := by
    have hmul : ∀ m₀ w, starRingEnd ℂ (chi5Pow (M + 1) m₀ (y w)) =
        starRingEnd ℂ (chi5Pow (M + 1) m₀ cn) * starRingEnd ℂ (chi5Pow (M + 1) m₀ (uOf5 M c hc w)) := fun m₀ w => by
      rw [← chi5_mul_inv_conj M c hc m₀ w, ← mul_assoc, mul_comm (starRingEnd ℂ _), chi5Pow_mul_conj, one_mul]
    have hdiag : ∑ w₁ ∈ unitMod5Pow M, ∑ w₂ ∈ unitMod5Pow M,
        starRingEnd ℂ (chi5Pow (M + 1) m' (y w₁)) * chi5Pow (M + 1) m'' (y w₂) * (if w₁ = w₂ then (q : ℂ) else 0) =
        (q : ℂ) * (starRingEnd ℂ (chi5Pow (M + 1) m' cn) * chi5Pow (M + 1) m'' cn) *
          ∑ w ∈ unitMod5Pow M, starRingEnd ℂ (chi5Pow (M + 1) m' (uOf5 M c hc w % 5 ^ (M + 1))) * chi5Pow (M + 1) m'' (uOf5 M c hc w % 5 ^ (M + 1)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w₁ hw₁ => ?_
      rw [Finset.sum_congr rfl fun w₂ _ => show starRingEnd ℂ (chi5Pow (M + 1) m' (y w₁)) * chi5Pow (M + 1) m'' (y w₂) * (if w₁ = w₂ then (q : ℂ) else 0) =
          if w₂ = w₁ then (q : ℂ) * (starRingEnd ℂ (chi5Pow (M + 1) m' (y w₁)) * chi5Pow (M + 1) m'' (y w₁)) else 0 by
            by_cases h : w₂ = w₁
            · subst h; simp; ring
            · simp [h, Ne.symm h], Finset.sum_ite_eq', ite_eq_left hw₁]
      have hu := (uOf5_mod25_props M hM c hc w₁ (mem_unitMod5Pow_iff.mp hw₁).2).1
      rw [hmul m' w₁, show chi5Pow (M + 1) m'' (y w₁) = chi5Pow (M + 1) m'' cn * chi5Pow (M + 1) m'' (uOf5 M c hc w₁) by
          simpa [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] using congrArg (starRingEnd ℂ) (hmul m'' w₁),
        chi5Pow_mod_eq (M := M + 1) (Nat.succ_pos M) hu (Nat.mod_modEq _ _).symm,
        chi5Pow_mod_eq (M := M + 1) (Nat.succ_pos M) hu (Nat.mod_modEq _ _).symm]; ring
    set H1 := (unitMod5Pow (M + 1)).filter fun u => u % 5 ^ 1 = 1; set H2 := (unitMod5Pow (M + 1)).filter fun u => u % 5 ^ 2 = 1
    have hsub : H2 ⊆ H1 := fun u hu => by
      rw [Finset.mem_filter] at hu ⊢; refine ⟨hu.1, ?_⟩; simpa [pow_one] using (Nat.mod_mod_of_dvd u (by decide : 5 ∣ 25)).symm.trans (congrArg (· % 5) hu.2)
    have himg : (unitMod5Pow M).image (fun w => uOf5 M c hc w % 5 ^ (M + 1)) = H1 \ H2 := Finset.eq_of_subset_of_card_le (fun u hu => by
        rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩; obtain ⟨hnd, hm5, hm25, _, _⟩ := uOf5_mod25_props M hM c hc w (mem_unitMod5Pow_iff.mp hw).2
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, mem_unitMod5Pow_iff]; refine ⟨⟨⟨Nat.mod_lt _ (by positivity), ndvd5_mod (Nat.succ_pos M) hnd⟩, by
            rw [pow_one, Nat.mod_mod_of_dvd _ (dvd_pow_self 5 (by omega))]; exact hm5⟩, fun ⟨_, h⟩ => hm25 ?_⟩
        rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 5 (by omega))] at h; simpa [show (5 ^ 2 : ℕ) = 25 by decide] using h)
        (by rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injOn (uOf5_inj M c hc), card_unitMod5Pow M (by omega),
              subH5_card M 1 le_rfl (by omega), subH5_card M 2 (by decide) (by omega),
              show M + 1 - 1 = M by omega, show M + 1 - 2 = M - 1 by omega, pow5_M_eq M hM]; omega)
    rw [hdiag]; congr 1; rw [← Finset.sum_image (f := fun u => starRingEnd ℂ (chi5Pow (M + 1) m' u) * chi5Pow (M + 1) m'' u) (uOf5_inj M c hc),
      himg, Finset.sum_sdiff_eq_sub hsub, subH5_sum_chi M 1 hM le_rfl (by decide), subH5_sum_chi M 2 hM (by decide) le_rfl]
    simp [show M + 1 - 1 = M by omega, show M + 1 - 2 = M - 1 by omega]
  rw [hexp]; simp_rw [mul_sub, Finset.sum_sub_distrib]; rw [hT1, hT2, sub_zero]
  have h5p : ((5 ^ M : ℕ) : ℂ) = 5 * ((5 ^ (M - 1) : ℕ) : ℂ) := by exact_mod_cast pow5_M_eq M hM
  have h5ne : ((5 ^ (M - 1) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < 5 ^ (M - 1)).ne'
  rw [h5p, show (q : ℂ) = 4 * ((5 ^ (M - 1) : ℕ) : ℂ) by push_cast [q]; rfl]; split_ifs <;> field_simp [h5ne] <;> ring

/-- Explicit coset-1 test family showing asymptotic sharpness of `sigmaPlus5Sq α`. -/
theorem syracuse_step_operator5_norm_asymptotic_sharpness (c : ℤ) (hc : ¬ ((5 : ℤ) ∣ c)) {α : ℝ} (hα : 0 < α) :
    ∃ f : ℕ → ℕ → ℂ, (∀ M : ℕ, 2 ≤ M → 0 < ∑ m ∈ primModes5Pow M, ‖f M m‖ ^ 2) ∧ Tendsto (fun M : ℕ => (∑ m' ∈ primModes5Pow (M + 1),
          ‖∑ m ∈ primModes5Pow M, syracuseStepOperatorMatrix5 M c α m' m * f M m‖ ^ 2) /
        (∑ m ∈ primModes5Pow M, ‖f M m‖ ^ 2)) atTop (nhds (sigmaPlus5Sq α)) := by
  set xStar : Fin 5 → ℂ := coset20ExtremalVec α; have ⟨hx0, hx_pos, hx_eq⟩ := coset20ExtremalVec_spec hα
  let wTarget : ℕ → ℕ → ℂ := fun M m' => if m' % 5 ^ (M - 1) = 1 then
      starRingEnd ℂ (chi5Pow (M + 1) m' (c.emod (5 ^ (M + 1) : ℤ)).toNat) * xStar ⟨(4 * (m' / 5 ^ (M - 1))) % 5, Nat.mod_lt _ (by decide)⟩ else 0
  let f : ℕ → ℕ → ℂ := fun M m => ∑ m' ∈ primModes5Pow (M + 1), starRingEnd ℂ (syracuseCouplingG5 M c m' m) * wTarget M m'
  have hr_rec : ∀ M : ℕ, 2 ≤ M → ∀ r : Fin 5, ∀ j : Fin 4, (⟨(4 * (coset20Idx M 1 r j / 5 ^ (M - 1))) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = r :=
    fun M hM r j => Fin.ext (show (4 * (coset20Idx M 1 r j / 5 ^ (M - 1))) % 5 = r.1 by
      rw [Nat.mul_mod 4, coset20Idx_div_pred_mod5 M 1 hM (Nat.one_lt_pow (by omega) (by decide)) r j]; have := r.2; omega)
  have hw_n : ∀ M : ℕ, 2 ≤ M → ∀ r : Fin 5, ∀ j : Fin 4, ‖wTarget M (coset20Idx M 1 r j)‖ ^ 2 = ‖xStar r‖ ^ 2 :=
    fun M hM r j => by dsimp [wTarget]; rw [coset20Idx_mod_pred M 1 hM, Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) (by decide)),
      ite_eq_left rfl, norm_mul, RingHomIsometric.norm_map, norm_chi5Pow, one_mul, hr_rec M hM r j]
  have hG_exact : ∀ M : ℕ, 2 ≤ M → ∀ m' ∈ primModes5Pow (M + 1), ∑ m ∈ primModes5Pow M, syracuseCouplingG5 M c m' m * f M m = 5 * wTarget M m' := by
    intro M hM m' _; have h1lt : 1 < 5 ^ (M - 1) := Nat.one_lt_pow (by omega) (by decide); have h1mem : 1 ∈ unitMod5Pow (M - 1) := mem_unitMod5Pow_iff.mpr ⟨h1lt, by decide⟩
    dsimp only [f]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_congr rfl fun m'' hm'' => by
      rw [show ∑ m ∈ primModes5Pow M, syracuseCouplingG5 M c m' m * (starRingEnd ℂ (syracuseCouplingG5 M c m'' m) * wTarget M m'') =
          (∑ m ∈ primModes5Pow M, syracuseCouplingG5 M c m' m * starRingEnd ℂ (syracuseCouplingG5 M c m'' m)) * wTarget M m'' by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring, syracuseCouplingG5_row_gram M hM c hc m' m'' hm''],
      primModes5_coset20_bijection M hM, Finset.sum_biUnion (coset20_disjoint M hM)]
    have hcos : ∀ m0 ∈ unitMod5Pow (M - 1), ∑ m'' ∈ (Finset.univ : Finset (Fin 5 × Fin 4)).image (fun p => coset20Idx M m0 p.1 p.2),
          (5 / 4 : ℂ) * starRingEnd ℂ (chi5Pow (M + 1) m' (c.emod (5 ^ (M + 1) : ℤ)).toNat) * chi5Pow (M + 1) m'' (c.emod (5 ^ (M + 1) : ℤ)).toNat *
            ((if m' % 5 ^ M = m'' % 5 ^ M then 1 else 0) -
              (1 / 5 : ℂ) * (if m' % 5 ^ (M - 1) = m'' % 5 ^ (M - 1) then 1 else 0)) * wTarget M m'' =
        if m0 = 1 then 5 * wTarget M m' else 0 := fun m0 hm0 => by
      rw [Finset.sum_image (fun p _ q _ h => coset20Idx_inj M m0 hM hm0 h)]; by_cases h1 : m0 = 1
      · subst h1; simp only [↓reduceIte]
        rw [Finset.sum_congr rfl fun p _ => show _ = (5 / 4 : ℂ) * starRingEnd ℂ (chi5Pow (M + 1) m' (c.emod (5 ^ (M + 1) : ℤ)).toNat) *
              ((if m' % 5 ^ M = coset20Idx M 1 p.1 p.2 % 5 ^ M then xStar p.1 else 0) -
                (1 / 5 : ℂ) * (if m' % 5 ^ (M - 1) = 1 then xStar p.1 else 0)) by
          dsimp only [wTarget]; rw [coset20Idx_mod_pred M 1 hM, Nat.mod_eq_of_lt h1lt, ite_eq_left rfl, hr_rec M hM]
          have h1c := chi5Pow_mul_conj (M + 1) (coset20Idx M 1 p.1 p.2) (c.emod (5 ^ (M + 1) : ℤ)).toNat
          calc _ = (5 / 4 : ℂ) * starRingEnd ℂ (chi5Pow (M + 1) m' _) *
                  (chi5Pow (M + 1) (coset20Idx M 1 p.1 p.2) _ * starRingEnd ℂ (chi5Pow (M + 1) (coset20Idx M 1 p.1 p.2) _)) *
                  ((if m' % 5 ^ M = coset20Idx M 1 p.1 p.2 % 5 ^ M then 1 else 0) - (1 / 5 : ℂ) * (if m' % 5 ^ (M - 1) = 1 then 1 else 0)) * xStar p.1 := by ring
            _ = _ := by rw [h1c, mul_one]; split_ifs <;> ring, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have ht2 : ∑ x : Fin 5 × Fin 4, (if m' % 5 ^ (M - 1) = 1 then xStar x.1 else 0) = 0 := by
          rw [Fintype.sum_prod_type]; simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          by_cases h : m' % 5 ^ (M - 1) = 1
          · simp only [h, ↓reduceIte]; exact mul_eq_zero_of_right _ hx0
          · simp [h]
        rw [ht2, mul_zero, sub_zero, Fintype.sum_prod_type]; by_cases h : m' % 5 ^ (M - 1) = 1
        · set r0 : Fin 5 := ⟨(4 * (m' / 5 ^ (M - 1))) % 5, Nat.mod_lt _ (by decide)⟩
          have hmodM : ∀ r : Fin 5, ∀ j : Fin 4, (m' % 5 ^ M = coset20Idx M 1 r j % 5 ^ M) ↔ r = r0 := fun r j => by
            have hm_eq : m' % 5 ^ M = 1 + (m' / 5 ^ (M - 1) % 5) * 5 ^ (M - 1) := by
              have h5p := pow5_M_eq M hM; have hd1 := Nat.div_add_mod m' (5 ^ (M - 1)); rw [h] at hd1; have hd2 := Nat.div_add_mod (m' / 5 ^ (M - 1)) 5
              have hm' : m' = (1 + (m' / 5 ^ (M - 1) % 5) * 5 ^ (M - 1)) + (m' / 5 ^ (M - 1) / 5) * 5 ^ M := by
                rw [h5p]; nlinarith
              calc m' % 5 ^ M = ((1 + (m' / 5 ^ (M - 1) % 5) * 5 ^ (M - 1)) + (m' / 5 ^ (M - 1) / 5) * 5 ^ M) % 5 ^ M := by rw [← hm']
                _ = (1 + (m' / 5 ^ (M - 1) % 5) * 5 ^ (M - 1)) % 5 ^ M := Nat.add_mul_mod_self_right ..
                _ = _ := Nat.mod_eq_of_lt (by have := Nat.mod_lt (m' / 5 ^ (M - 1)) (by decide : 0 < 5); rw [h5p]; nlinarith)
            rw [coset20Idx_mod_M M 1 hM h1lt r j, hm_eq]
            exact ⟨fun heq => Fin.ext (by have := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 5 ^ (M - 1)) (Nat.add_left_cancel heq); dsimp [r0]; have := r.2; omega),
              fun hr => by subst hr; congr 2; dsimp [r0]; omega⟩
          have hsum_r : ∑ r : Fin 5, ∑ j : Fin 4, (if m' % 5 ^ M = coset20Idx M 1 r j % 5 ^ M then xStar r else 0) = 4 * xStar r0 := by
            have hr_eq : ∀ r : Fin 5, ∑ j : Fin 4, (if m' % 5 ^ M = coset20Idx M 1 r j % 5 ^ M then xStar r else 0) =
                if r = r0 then 4 * xStar r else 0 := fun r => by
              simp_rw [hmodM r]; by_cases hr : r = r0 <;> simp [hr, Finset.sum_const]
            rw [Finset.sum_congr rfl fun r _ => hr_eq r, Finset.sum_ite_eq' Finset.univ r0 (fun r => 4 * xStar r), ite_eq_left (Finset.mem_univ r0)]
          rw [hsum_r]; dsimp only [wTarget]; rw [ite_eq_left h]; ring
        · have hno : ∀ r : Fin 5, ∀ j : Fin 4, m' % 5 ^ M ≠ coset20Idx M 1 r j % 5 ^ M := fun r j heq => h <| by
            have := congrArg (· % 5 ^ (M - 1)) heq; rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 5 (by omega)), Nat.mod_mod_of_dvd _ (pow_dvd_pow 5 (by omega)),
              coset20Idx_mod_pred M 1 hM, Nat.mod_eq_of_lt h1lt] at this; exact this
          simp_rw [hno]; simp [wTarget, h]
      · simp only [h1, ↓reduceIte]; exact Finset.sum_eq_zero fun p _ => by
          dsimp only [wTarget]; rw [coset20Idx_mod_pred M m0 hM, Nat.mod_eq_of_lt (mem_unitMod5Pow_iff.mp hm0).1, ite_eq_right h1, mul_zero]
    rw [Finset.sum_congr rfl hcos, Finset.sum_ite_eq', ite_eq_left h1mem]
  have hsum_w : ∀ M : ℕ, 2 ≤ M → ∀ g : ℕ → ℝ, ∑ m' ∈ primModes5Pow (M + 1), 25 * g m' * ‖wTarget M m'‖ ^ 2 =
        100 * ∑ r : Fin 5, ((1 / 4 : ℝ) * ∑ j : Fin 4, g (coset20Idx M 1 r j)) * ‖xStar r‖ ^ 2 := fun M hM g => by
    have h1lt : 1 < 5 ^ (M - 1) := Nat.one_lt_pow (by omega) (by decide); have h1mem : 1 ∈ unitMod5Pow (M - 1) := mem_unitMod5Pow_iff.mpr ⟨h1lt, by decide⟩
    rw [primModes5_coset20_bijection M hM, Finset.sum_biUnion (coset20_disjoint M hM)]
    have hterm : ∀ m0 ∈ unitMod5Pow (M - 1),
        ∑ m' ∈ (Finset.univ : Finset (Fin 5 × Fin 4)).image (fun p => coset20Idx M m0 p.1 p.2), 25 * g m' * ‖wTarget M m'‖ ^ 2 =
          if m0 = 1 then 100 * ∑ r : Fin 5, ((1 / 4 : ℝ) * ∑ j : Fin 4, g (coset20Idx M 1 r j)) * ‖xStar r‖ ^ 2 else 0 := fun m0 hm0 => by
      rw [Finset.sum_image (fun p _ q _ h => coset20Idx_inj M m0 hM hm0 h)]; by_cases h1 : m0 = 1
      · subst h1; simp only [↓reduceIte, Fintype.sum_prod_type]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_congr rfl fun j _ => by rw [hw_n M hM r j], ← Finset.sum_mul, ← Finset.mul_sum]; ring
      · simp only [h1, ↓reduceIte]; exact Finset.sum_eq_zero fun p _ => by
          dsimp [wTarget]; rw [coset20Idx_mod_pred M m0 hM, Nat.mod_eq_of_lt (mem_unitMod5Pow_iff.mp hm0).1, ite_eq_right h1]; simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left h1mem]
  have hnorm_eq : ∀ M : ℕ, 2 ≤ M → ∑ m ∈ primModes5Pow M, ‖f M m‖ ^ 2 = 20 * ∑ r : Fin 5, ‖xStar r‖ ^ 2 := fun M hM => by
    have h5 := col_iso_parseval5 M hM c hc (f M); rw [Finset.sum_congr rfl fun m' hm' => by
      rw [hG_exact M hM m' hm', norm_mul, mul_pow, show ‖(5 : ℂ)‖ ^ 2 = 25 by norm_num],
      show ∑ m' ∈ primModes5Pow (M + 1), (25 : ℝ) * ‖wTarget M m'‖ ^ 2 = ∑ m' ∈ primModes5Pow (M + 1), 25 * 1 * ‖wTarget M m'‖ ^ 2 by simp,
      hsum_w M hM (fun _ => 1)] at h5
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h5; norm_num at h5; linarith
  refine ⟨f, fun M hM => by linarith [hnorm_eq M hM, hx_pos], ?_⟩
  have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα; have hct : ∀ r : Fin 5, Continuous (fun θ : ℝ => cosetAvg5 θ ((2 : ℝ) ^ (-α)) r.1 * ‖xStar r‖ ^ 2) := fun r =>
    (continuous_const.mul (continuous_const.div
      ((continuous_const.sub ((continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).mul continuous_const)).norm.pow 2)
      fun θ => pow_ne_zero 2 (norm_ne_zero_iff.mpr (ne_one_sub_lt_one (by
        dsimp only [Pi.mul_apply, Function.comp_apply]
        rw [norm_mul, omega5_pow_norm, mul_one, norm_mul, show (4 : ℂ) * Complex.I * θ = ((4 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hz0]; exact pow_lt_one₀ hz0.le hz1 (by decide)))))).mul_const _
  have hcont : Continuous (fun θ : ℝ => (5 * ∑ r : Fin 5, cosetAvg5 θ ((2 : ℝ) ^ (-α)) r.1 * ‖xStar r‖ ^ 2) / ∑ r : Fin 5, ‖xStar r‖ ^ 2) := by
    simp_rw [Fin.sum_univ_five]; exact Continuous.div_const (continuous_const.mul ((((hct 0).add (hct 1)).add (hct 2)).add (hct 3) |>.add (hct 4))) _
  have hθ : Tendsto (fun M : ℕ => Real.pi / ((2 * 5 ^ M : ℕ) : ℝ)) atTop (nhds 0) := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
      ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 5)).atTop_mul_const' (by decide : 0 < 2) |>.congr fun M => Nat.mul_comm _ _))
  have hlim := hcont.continuousAt.tendsto.comp hθ; rw [Function.comp_def, hx_eq, mul_div_cancel_right₀ _ hx_pos.ne'] at hlim; refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with M hM
  have hnum : ∑ m' ∈ primModes5Pow (M + 1), ‖∑ m ∈ primModes5Pow M, syracuseStepOperatorMatrix5 M c α m' m * f M m‖ ^ 2 =
      100 * ∑ r : Fin 5, cosetAvg5 (Real.pi / ((2 * 5 ^ M : ℕ) : ℝ)) ((2 : ℝ) ^ (-α)) r.1 * ‖xStar r‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun m' hm' => by
      unfold syracuseStepOperatorMatrix5
      rw [show ∑ m ∈ primModes5Pow M, syracuseDiagLambda5 M m' α * syracuseCouplingG5 M c m' m * f M m = syracuseDiagLambda5 M m' α * (5 * wTarget M m') by
        rw [← hG_exact M hM m' hm', Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
        norm_mul, norm_mul, mul_pow, mul_pow, show ‖(5 : ℂ)‖ ^ 2 = 25 by norm_num],
      show ∑ m' ∈ primModes5Pow (M + 1), ‖syracuseDiagLambda5 M m' α‖ ^ 2 * (25 * ‖wTarget M m'‖ ^ 2) =
          ∑ m' ∈ primModes5Pow (M + 1), 25 * ‖syracuseDiagLambda5 M m' α‖ ^ 2 * ‖wTarget M m'‖ ^ 2 from
        Finset.sum_congr rfl fun _ _ => by ring, hsum_w M hM (fun m' => ‖syracuseDiagLambda5 M m' α‖ ^ 2)]
    exact congrArg (100 * ·) (Finset.sum_congr rfl fun r _ => congrArg (· * ‖xStar r‖ ^ 2)
      (by simpa [coset20Idx] using coset20_avg_a_r_eq M 1 r.1 hM hα))
  rw [hnum, hnorm_eq M hM]; field_simp [hx_pos.ne']; ring

end CollatzAnalytic
/- APAF Bioinformatics | SyracusePrimitive5CosetExtremalBase.lean | Approved | 2026-12-31 -/
