/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracusePrimitiveAliasingAndCosetBase
import Mathlib.Tactic

/-!
# Syracuse Primitive Coset Symmetry and Extremal Evaluation (`SB #752` Base)

Companion to `SyracusePrimitiveHadamardAndPostnikovCore` providing the modular inverse map
`uOf`, `dlog_u_mod6`, coset partition, `col_iso_parseval`, `coset_block_le`, `uOf_sum_coset`,
and `coset1_exact_eval`.

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
Zero `sorry`, zero `native_decide`, zero `maxHeartbeats`, zero `MeasureTheory`, zero `Padic`.
-/

namespace CollatzAnalytic

open Finset Complex Filter Topology
open scoped BigOperators

/-! ## Section 1: Modular Inverse Map `u(w) = (3w + c) c^{-1}` and Coset Symmetry -/

lemma pow3_M_eq (M : ℕ) (hM : 2 ≤ M) : 3 ^ M = 3 * 3 ^ (M - 1) := by
  conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']

lemma pow3_pred_gt1 (M : ℕ) (hM : 2 ≤ M) : 1 < 3 ^ (M - 1) := by
  have := le_self_pow₀ (by decide : 1 ≤ 3) (by omega : M - 1 ≠ 0); omega

noncomputable def cInvMod (M : ℕ) (c : ℤ) (hc : ¬ ((3 : ℤ) ∣ c)) : ℕ :=
  Classical.choose (exists_inv3 (ndvd3_emod_toNat (Nat.succ_pos M) c hc) (n := M + 1))

lemma cInvMod_spec (M : ℕ) (c : ℤ) (hc : ¬ ((3 : ℤ) ∣ c)) :
    (c.emod (3 ^ (M + 1) : ℤ)).toNat * cInvMod M c hc ≡ 1 [MOD 3 ^ (M + 1)] :=
  Classical.choose_spec (exists_inv3 (ndvd3_emod_toNat (Nat.succ_pos M) c hc) (n := M + 1))

lemma cInvMod_ndvd3 (M : ℕ) (c : ℤ) (hc : ¬ ((3 : ℤ) ∣ c)) : ¬ (3 ∣ cInvMod M c hc) :=
  inv_ndvd3 (Nat.succ_pos M) (cInvMod_spec M c hc)

noncomputable def uOf (M : ℕ) (c : ℤ) (hc : ¬ ((3 : ℤ) ∣ c)) (w : ℕ) : ℕ :=
  ((3 * (w : ℤ) + c).emod (3 ^ (M + 1) : ℤ)).toNat * cInvMod M c hc

lemma yOf_ndvd3 (M : ℕ) (c : ℤ) (hc : ¬ ((3 : ℤ) ∣ c)) (w : ℕ) :
    ¬ (3 ∣ ((3 * (w : ℤ) + c).emod (3 ^ (M + 1) : ℤ)).toNat) :=
  ndvd3_emod_toNat (Nat.succ_pos M) _ fun hd => hc ((dvd_add_right (dvd_mul_right (3 : ℤ) w)).mp hd)

lemma uOf_mul_cn_modEq (M : ℕ) (c : ℤ) (hc : ¬ ((3 : ℤ) ∣ c)) (w : ℕ) :
    (uOf M c hc w : ℤ) * ((c.emod (3 ^ (M + 1) : ℤ)).toNat : ℤ) ≡
      3 * (w : ℤ) + c [ZMOD (3 ^ (M + 1) : ℤ)] := by
  have hcv : ((c.emod (3 ^ (M + 1) : ℤ)).toNat : ℤ) * (cInvMod M c hc : ℤ) ≡
      1 [ZMOD (3 ^ (M + 1) : ℤ)] := by exact_mod_cast cInvMod_spec M c hc
  unfold uOf; rw [Nat.cast_mul]
  calc (((3 * (w : ℤ) + c).emod (3 ^ (M + 1) : ℤ)).toNat : ℤ) * (cInvMod M c hc : ℤ) *
          ((c.emod (3 ^ (M + 1) : ℤ)).toNat : ℤ)
      = (((3 * (w : ℤ) + c).emod (3 ^ (M + 1) : ℤ)).toNat : ℤ) *
          (((c.emod (3 ^ (M + 1) : ℤ)).toNat : ℤ) * (cInvMod M c hc : ℤ)) := by ring
    _ ≡ (3 * (w : ℤ) + c) * 1 [ZMOD (3 ^ (M + 1) : ℤ)] := (emod_toNat_modEq (M + 1) _).mul hcv
    _ = 3 * (w : ℤ) + c := mul_one _

lemma uOf_inj (M : ℕ) (c : ℤ) (hc : ¬ ((3 : ℤ) ∣ c)) :
    Set.InjOn (fun w => uOf M c hc w % 3 ^ (M + 1)) (unitMod3Pow M : Set ℕ) := by
  intro w₁ hw₁ w₂ hw₂ heq
  have h1 := mem_unitMod3Pow_iff.mp hw₁; have h2 := mem_unitMod3Pow_iff.mp hw₂
  have hzm : (uOf M c hc w₁ : ℤ) ≡ (uOf M c hc w₂ : ℤ) [ZMOD (3 ^ (M + 1) : ℤ)] :=
    Int.natCast_modEq_iff.mpr heq
  have ha : (3 * (w₁ : ℤ) + c) ≡ (3 * (w₂ : ℤ) + c) [ZMOD (3 ^ (M + 1) : ℤ)] :=
    (uOf_mul_cn_modEq M c hc w₁).symm.trans
      ((hzm.mul_right _).trans (uOf_mul_cn_modEq M c hc w₂))
  have h3d : (3 : ℤ) ^ (M + 1) ∣ 3 * ((w₂ : ℤ) - w₁) := by
    rcases Int.modEq_iff_dvd.mp ha with ⟨k, hk⟩; exact ⟨k, by linarith⟩
  rw [pow_succ'] at h3d
  have hmod : w₁ % 3 ^ M = w₂ % 3 ^ M := Int.natCast_modEq_iff.mp <|
    Int.modEq_iff_dvd.mpr ((mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).mp h3d)
  rwa [Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] at hmod

lemma dlog_u_mod6 (M : ℕ) (hM : 2 ≤ M) (c : ℤ) (hc : ¬ ((3 : ℤ) ∣ c))
    (w : ℕ) (hw : ¬ (3 ∣ w)) :
    ¬ (3 ∣ uOf M c hc w) ∧
      dlog3Pow (M + 1) (uOf M c hc w) % 2 = 0 ∧
      dlog3Pow (M + 1) (uOf M c hc w) % 3 ≠ 0 := by
  have hnd : ¬ (3 ∣ uOf M c hc w) := ndvd3_mul (yOf_ndvd3 M c hc w) (cInvMod_ndvd3 M c hc)
  have h9n : 9 ∣ 3 ^ (M + 1) := by
    rw [show (9 : ℕ) = 3 ^ 2 by decide]; exact pow_dvd_pow 3 (by omega)
  have h9z : (9 : ℤ) ∣ (3 ^ (M + 1) : ℤ) := by exact_mod_cast h9n
  have hcn9 : ((c.emod (3 ^ (M + 1) : ℤ)).toNat : ℤ) ≡ c [ZMOD 9] :=
    (emod_toNat_modEq (M + 1) c).of_dvd h9z
  have hcv9 : ((c.emod (3 ^ (M + 1) : ℤ)).toNat : ℤ) * (cInvMod M c hc : ℤ) ≡ 1 [ZMOD 9] :=
    Int.natCast_modEq_iff.mpr ((cInvMod_spec M c hc).of_dvd h9n)
  have hu9 : (uOf M c hc w : ℤ) ≡ 3 * (w : ℤ) * (cInvMod M c hc : ℤ) + 1 [ZMOD 9] := by
    have h1 := (emod_toNat_modEq (M + 1) (3 * (w : ℤ) + c)).of_dvd h9z
    unfold uOf; rw [Nat.cast_mul]
    calc (((3 * (w : ℤ) + c).emod (3 ^ (M + 1) : ℤ)).toNat : ℤ) * (cInvMod M c hc : ℤ)
        ≡ (3 * (w : ℤ) + c) * (cInvMod M c hc : ℤ) [ZMOD 9] := h1.mul_right _
      _ = 3 * (w : ℤ) * (cInvMod M c hc : ℤ) + c * (cInvMod M c hc : ℤ) := by ring
      _ ≡ 3 * (w : ℤ) * (cInvMod M c hc : ℤ) +
            ((c.emod (3 ^ (M + 1) : ℤ)).toNat : ℤ) * (cInvMod M c hc : ℤ) [ZMOD 9] :=
            Int.ModEq.add_left _ (hcn9.symm.mul_right _)
      _ ≡ 3 * (w : ℤ) * (cInvMod M c hc : ℤ) + 1 [ZMOD 9] := Int.ModEq.add_left _ hcv9
  have hpw : (2 ^ dlog3Pow (M + 1) (uOf M c hc w) : ℤ) ≡ (uOf M c hc w : ℤ) [ZMOD 9] :=
    Int.natCast_modEq_iff.mpr ((two_pow_dlog3Pow (M := M + 1) (Nat.succ_pos M) hnd).of_dvd h9n)
  have hp9 : (2 : ℤ) ^ dlog3Pow (M + 1) (uOf M c hc w) ≡
      3 * (w : ℤ) * (cInvMod M c hc : ℤ) + 1 [ZMOD 9] := by
    simpa [Nat.cast_pow] using hpw.trans hu9
  have hev : dlog3Pow (M + 1) (uOf M c hc w) % 2 = 0 := by
    have h3z : (2 : ℤ) ^ dlog3Pow (M + 1) (uOf M c hc w) ≡ 1 [ZMOD 3] :=
      (hp9.of_dvd (by norm_num : (3 : ℤ) ∣ 9)).trans
        (Int.modEq_iff_dvd.mpr ⟨-(w * cInvMod M c hc), by ring⟩)
    have h3n : 2 ^ dlog3Pow (M + 1) (uOf M c hc w) ≡ 1 [MOD 3] :=
      Int.natCast_modEq_iff.mp (by simpa [Nat.cast_pow] using h3z)
    have := (order_two_mod_three_pow 1 (by decide) _).mp (by simpa using h3n); omega
  refine ⟨hnd, hev, fun h0 => ?_⟩
  have h19n : 2 ^ dlog3Pow (M + 1) (uOf M c hc w) ≡ 1 [MOD 9] := by
    rw [show (9 : ℕ) = 3 ^ 2 by decide]
    exact (order_two_mod_three_pow 2 (by decide) _).mpr (by omega)
  have h19 : (2 : ℤ) ^ dlog3Pow (M + 1) (uOf M c hc w) ≡ 1 [ZMOD 9] := by
    simpa [Nat.cast_pow] using Int.natCast_modEq_iff.mpr h19n
  rcases Int.modEq_iff_dvd.mp (hp9.symm.trans h19).symm with ⟨k, hk⟩
  have h3d : (3 : ℤ) ∣ ((w * cInvMod M c hc : ℕ) : ℤ) := ⟨k, by push_cast; linarith⟩
  exact ndvd3_mul hw (cInvMod_ndvd3 M c hc) (Int.natCast_dvd_natCast.mp h3d)

lemma chi3Pow_shift_r (M m0 r u : ℕ) (hM : 2 ≤ M) (heven : dlog3Pow (M + 1) u % 2 = 0) :
    chi3Pow (M + 1) (m0 + r * 3 ^ (M - 1)) u =
      chi3Pow (M + 1) m0 u * omega3 ^ (r * (dlog3Pow (M + 1) u / 2)) := by
  rw [chi3Pow_eq_eZ, chi3Pow_eq_eZ, Nat.add_sub_cancel]
  set d := dlog3Pow (M + 1) u
  have hq : 2 * 3 ^ M = 3 * (2 * 3 ^ (M - 1)) := by have := pow3_M_eq M hM; omega
  have hexp : ((m0 + r * 3 ^ (M - 1) : ℕ) : ℤ) * (d : ℤ) =
      (m0 : ℤ) * (d : ℤ) + ((2 * 3 ^ (M - 1) : ℕ) : ℤ) * ((r * (d / 2) : ℕ) : ℤ) := by
    have hd : (d : ℤ) = 2 * ((d / 2 : ℕ) : ℤ) := by omega
    rw [hd]; push_cast; ring
  rw [hexp, eZ_add]; congr 1
  rw [hq, eZ_div_mul 3 (2 * 3 ^ (M - 1)) (by positivity)]
  unfold omega3 eZ; rw [← Complex.exp_nat_mul]; congr 1
  simp only [Nat.cast_mul, Int.cast_mul, Int.cast_natCast]; ring

lemma chi_mul_inv_conj (M : ℕ) (c : ℤ) (hc : ¬ ((3 : ℤ) ∣ c)) (m' w : ℕ) :
    chi3Pow (M + 1) m' (c.emod (3 ^ (M + 1) : ℤ)).toNat *
      starRingEnd ℂ (chi3Pow (M + 1) m' ((3 * (w : ℤ) + c).emod (3 ^ (M + 1) : ℤ)).toNat) =
    starRingEnd ℂ (chi3Pow (M + 1) m' (uOf M c hc w)) := by
  have hcn := ndvd3_emod_toNat (Nat.succ_pos M) c hc
  have hvn := cInvMod_ndvd3 M c hc
  have hyn := yOf_ndvd3 M c hc w
  have hnd := ndvd3_mul (yOf_ndvd3 M c hc w) (cInvMod_ndvd3 M c hc)
  have hm := chi3Pow_mul (M := M + 1) (Nat.succ_pos M) (m := m') hcn hvn
  rw [chi3Pow_mod_eq (Nat.succ_pos M) (ndvd3_mul hcn hvn) (cInvMod_spec M c hc),
    chi3Pow_one (M + 1) m' (Nat.succ_pos M)] at hm
  have h1 : chi3Pow (M + 1) m' (c.emod (3 ^ (M + 1) : ℤ)).toNat =
      starRingEnd ℂ (chi3Pow (M + 1) m' (cInvMod M c hc)) := by
    calc chi3Pow (M + 1) m' _
        = chi3Pow (M + 1) m' _ * (chi3Pow (M + 1) m' (cInvMod M c hc) *
            starRingEnd ℂ (chi3Pow (M + 1) m' (cInvMod M c hc))) := by
            rw [chi3Pow_mul_conj, mul_one]
      _ = starRingEnd ℂ (chi3Pow (M + 1) m' (cInvMod M c hc)) := by
            rw [← mul_assoc, ← hm, one_mul]
  rw [h1, ← map_mul, mul_comm (chi3Pow (M + 1) m' (cInvMod M c hc)),
    ← chi3Pow_mul (M := M + 1) (Nat.succ_pos M) (m := m') hyn hvn]; rfl

lemma primModes_coset_bijection (M : ℕ) (hM : 2 ≤ M) :
    primModes3Pow (M + 1) = (unitMod3Pow (M - 1)).biUnion fun m0 =>
      (Finset.range 6).image fun r => m0 + r * 3 ^ (M - 1) := by
  have hpos : 0 < 3 ^ (M - 1) := by positivity
  have h3M := pow3_M_eq M hM
  have h3d : 3 ∣ 3 ^ (M - 1) := dvd_pow_self 3 (by omega)
  ext m'; simp only [mem_primModes3Pow_iff, mem_unitMod3Pow_iff, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_range, Nat.add_sub_cancel]
  exact ⟨fun ⟨hlt, hnd⟩ => ⟨m' % 3 ^ (M - 1), ⟨Nat.mod_lt _ hpos, fun hd => hnd (by
      rw [← Nat.div_add_mod m' (3 ^ (M - 1))]; exact dvd_add (dvd_mul_of_dvd_left h3d _) hd)⟩,
      m' / 3 ^ (M - 1), Nat.div_lt_of_lt_mul (by omega), by linarith [Nat.div_add_mod m' (3 ^ (M - 1))]⟩,
    fun ⟨m0, ⟨hm0_lt, hm0_nd⟩, r, hr, h⟩ =>
      h ▸ ⟨by nlinarith, fun hd => hm0_nd ((Nat.dvd_add_left (dvd_mul_of_dvd_right h3d r)).mp hd)⟩⟩

lemma coset_disjoint (M : ℕ) :
    Set.PairwiseDisjoint (unitMod3Pow (M - 1) : Set ℕ) fun m0 =>
      (Finset.range 6).image fun r => m0 + r * 3 ^ (M - 1) := by
  intro a ha b hb hab; change Disjoint _ _; rw [Finset.disjoint_left]; intro x hxa hxb
  rcases Finset.mem_image.mp hxa with ⟨r1, _, rfl⟩
  rcases Finset.mem_image.mp hxb with ⟨r2, _, heq⟩
  have hm := congrArg (· % 3 ^ (M - 1)) heq.symm
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (mem_unitMod3Pow_iff.mp ha).1,
    Nat.mod_eq_of_lt (mem_unitMod3Pow_iff.mp hb).1] at hm
  exact hab hm

lemma col_iso_parseval (M : ℕ) (hM : 2 ≤ M) (c : ℤ) (hc : ¬ ((3 : ℤ) ∣ c)) (f : ℕ → ℂ) :
    ∑ m' ∈ primModes3Pow (M + 1),
      ‖∑ m ∈ primModes3Pow M, syracuseCouplingG M c m' m * f m‖ ^ 2 =
      3 * ∑ m ∈ primModes3Pow M, ‖f m‖ ^ 2 := by
  have hiso := (syracuseCouplingG_column_isometry_and_row_norm M hM c hc).1
  have hc_eq : ((∑ m' ∈ primModes3Pow (M + 1),
      ‖∑ m ∈ primModes3Pow M, syracuseCouplingG M c m' m * f m‖ ^ 2 : ℝ) : ℂ) =
      ((3 * ∑ m ∈ primModes3Pow M, ‖f m‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum]
    simp_rw [c_norm_sq_eq]
    have hexp : ∀ m',
        starRingEnd ℂ (∑ m₁ ∈ primModes3Pow M, syracuseCouplingG M c m' m₁ * f m₁) *
          (∑ m₂ ∈ primModes3Pow M, syracuseCouplingG M c m' m₂ * f m₂) =
        ∑ m₁ ∈ primModes3Pow M, ∑ m₂ ∈ primModes3Pow M,
          starRingEnd ℂ (f m₁) * f m₂ *
            (starRingEnd ℂ (syracuseCouplingG M c m' m₁) * syracuseCouplingG M c m' m₂) :=
      fun m' => by
        rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m₂ _ => by rw [map_mul]; ring
    rw [Finset.sum_congr rfl fun m' _ => hexp m', Finset.sum_comm]
    calc ∑ m₁ ∈ primModes3Pow M, ∑ m' ∈ primModes3Pow (M + 1),
            ∑ m₂ ∈ primModes3Pow M, starRingEnd ℂ (f m₁) * f m₂ *
              (starRingEnd ℂ (syracuseCouplingG M c m' m₁) * syracuseCouplingG M c m' m₂)
        = ∑ m₁ ∈ primModes3Pow M, 3 * (starRingEnd ℂ (f m₁) * f m₁) :=
            Finset.sum_congr rfl fun m₁ hm₁ => by
              rw [Finset.sum_comm]
              have hstep : ∀ m₂ ∈ primModes3Pow M,
                  ∑ m' ∈ primModes3Pow (M + 1), starRingEnd ℂ (f m₁) * f m₂ *
                    (starRingEnd ℂ (syracuseCouplingG M c m' m₁) * syracuseCouplingG M c m' m₂) =
                  if m₂ = m₁ then 3 * (starRingEnd ℂ (f m₁) * f m₁) else 0 := fun m₂ hm₂ => by
                rw [← Finset.mul_sum, hiso m₁ hm₁ m₂ hm₂]
                by_cases h : m₂ = m₁
                · subst h; simp [mul_comm]
                · simp [h, Ne.symm h]
              rw [Finset.sum_congr rfl hstep, Finset.sum_ite_eq' _ _ _, ite_eq_left hm₁]
      _ = 3 * ∑ m ∈ primModes3Pow M, starRingEnd ℂ (f m) * f m := by rw [← Finset.mul_sum]
  exact_mod_cast hc_eq

/-! ## Section 2: Theorem A3 Universal Finite-`M` Operator Norm Upper Bound -/

lemma coset_block_le (M m0 : ℕ) (hM : 2 ≤ M) (c : ℤ) (hc : ¬ ((3 : ℤ) ∣ c))
    {α : ℝ} (hα : 0 < α) (f : ℕ → ℂ) :
    let y : ℕ → ℂ := fun m' => ∑ m ∈ primModes3Pow M, syracuseCouplingG M c m' m * f m
    ∑ m' ∈ (Finset.range 6).image (fun r => m0 + r * 3 ^ (M - 1)),
      ‖syracuseDiagLambda M m' α‖ ^ 2 * ‖y m'‖ ^ 2 ≤
    (sigmaPlusSq α / 3) *
      ∑ m' ∈ (Finset.range 6).image (fun r => m0 + r * 3 ^ (M - 1)), ‖y m'‖ ^ 2 := by
  dsimp only
  let y : ℕ → ℂ := fun m' => ∑ m ∈ primModes3Pow M, syracuseCouplingG M c m' m * f m
  let zvec : ℕ → ℂ := fun m' => chi3Pow (M + 1) m' (c.emod (3 ^ (M + 1) : ℤ)).toNat * y m'
  have hz_rw : ∀ m', zvec m' = (1 / ((2 * 3 ^ (M - 1) : ℕ) : ℂ)) * ∑ w ∈ unitMod3Pow M,
      (∑ m ∈ primModes3Pow M, chi3Pow M m w * f m) *
        starRingEnd ℂ (chi3Pow (M + 1) m' (uOf M c hc w)) := fun m' => by
    dsimp only [zvec, y]; unfold syracuseCouplingG; rw [Finset.mul_sum]
    have hstep : ∀ m ∈ primModes3Pow M,
        chi3Pow (M + 1) m' (c.emod (3 ^ (M + 1) : ℤ)).toNat *
          ((1 / ((2 * 3 ^ (M - 1) : ℕ) : ℂ)) *
            (∑ w ∈ unitMod3Pow M, chi3Pow M m w *
              starRingEnd ℂ (chi3Pow (M + 1) m'
                ((3 * (w : ℤ) + c).emod (3 ^ (M + 1) : ℤ)).toNat)) * f m) =
        (1 / ((2 * 3 ^ (M - 1) : ℕ) : ℂ)) * ∑ w ∈ unitMod3Pow M,
          (chi3Pow M m w * f m) * starRingEnd ℂ (chi3Pow (M + 1) m' (uOf M c hc w)) :=
      fun m _ => by
        rw [show chi3Pow (M + 1) m' (c.emod (3 ^ (M + 1) : ℤ)).toNat *
              ((1 / ((2 * 3 ^ (M - 1) : ℕ) : ℂ)) * _ * f m) =
            (1 / ((2 * 3 ^ (M - 1) : ℕ) : ℂ)) * (chi3Pow (M + 1) m' (c.emod (3 ^ (M + 1) : ℤ)).toNat *
              (∑ w ∈ unitMod3Pow M, chi3Pow M m w *
                starRingEnd ℂ (chi3Pow (M + 1) m'
                  ((3 * (w : ℤ) + c).emod (3 ^ (M + 1) : ℤ)).toNat)) * f m) by ring]
        rw [Finset.mul_sum, Finset.sum_mul]
        exact congrArg ((1 / ((2 * 3 ^ (M - 1) : ℕ) : ℂ)) * ·)
          (Finset.sum_congr rfl fun w _ => by
            rw [show chi3Pow (M + 1) m' (c.emod (3 ^ (M + 1) : ℤ)).toNat *
                (chi3Pow M m w * starRingEnd ℂ (chi3Pow (M + 1) m'
                  ((3 * (w : ℤ) + c).emod (3 ^ (M + 1) : ℤ)).toNat)) * f m =
              (chi3Pow M m w * f m) *
                (chi3Pow (M + 1) m' (c.emod (3 ^ (M + 1) : ℤ)).toNat *
                  starRingEnd ℂ (chi3Pow (M + 1) m'
                    ((3 * (w : ℤ) + c).emod (3 ^ (M + 1) : ℤ)).toNat)) by ring,
              chi_mul_inv_conj M c hc m' w])
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, Finset.sum_comm]
    exact congrArg ((1 / ((2 * 3 ^ (M - 1) : ℕ) : ℂ)) * ·)
      (Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_mul])
  have hinj : Set.InjOn (fun r => m0 + r * 3 ^ (M - 1)) (Finset.range 6 : Set ℕ) :=
    fun a _ b _ h =>
      Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3 ^ (M - 1)) (Nat.add_left_cancel h)
  have hsh : ∀ r : ℕ, zvec (m0 + (r + 3) * 3 ^ (M - 1)) = zvec (m0 + r * 3 ^ (M - 1)) := fun r => by
    rw [hz_rw, hz_rw]; refine congrArg _ (Finset.sum_congr rfl fun w hw => ?_)
    have ⟨_, hev, _⟩ := dlog_u_mod6 M hM c hc w (mem_unitMod3Pow_iff.mp hw).2
    set u := uOf M c hc w
    rw [chi3Pow_shift_r M m0 (r + 3) u hM hev, chi3Pow_shift_r M m0 r u hM hev,
      add_mul, pow_add, pow_mul omega3 3, omega3_cube, one_pow, mul_one]
  have hsum0 : zvec (m0 + 0 * 3 ^ (M - 1)) + zvec (m0 + 1 * 3 ^ (M - 1)) +
      zvec (m0 + 2 * 3 ^ (M - 1)) = 0 := by
    rw [hz_rw, hz_rw, hz_rw, ← mul_add, ← mul_add, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w hw => ?_)
    have ⟨_, hev, hnd3⟩ := dlog_u_mod6 M hM c hc w (mem_unitMod3Pow_iff.mp hw).2
    set s := dlog3Pow (M + 1) (uOf M c hc w) / 2
    rw [chi3Pow_shift_r M m0 0 _ hM hev, chi3Pow_shift_r M m0 1 _ hM hev,
      chi3Pow_shift_r M m0 2 _ hM hev]
    simp only [zero_mul, pow_zero, mul_one, one_mul, map_mul, ← mul_add]
    have h30 : (1 : ℂ) + starRingEnd ℂ (omega3 ^ s) + starRingEnd ℂ (omega3 ^ (2 * s)) = 0 := by
      rcases (show s % 3 = 1 ∨ s % 3 = 2 by omega) with h1 | h2
      · rw [omega3_pow_mod s, h1, omega3_pow_mod (2 * s), show (2 * s) % 3 = 2 by omega,
          pow_one, omega3_conj, omega3_sq_conj]; linear_combination omega3_sum_zero
      · rw [omega3_pow_mod s, h2, omega3_pow_mod (2 * s), show (2 * s) % 3 = 1 by omega,
          pow_one, omega3_conj, omega3_sq_conj]; linear_combination omega3_sum_zero
    linear_combination (∑ m ∈ primModes3Pow M, chi3Pow M m w * f m) *
      starRingEnd ℂ (chi3Pow (M + 1) m0 (uOf M c hc w)) * h30
  let a : ℕ → ℝ := fun r => (‖syracuseDiagLambda M (m0 + r * 3 ^ (M - 1)) α‖ ^ 2 +
    ‖syracuseDiagLambda M (m0 + (r + 3) * 3 ^ (M - 1)) α‖ ^ 2) / 2
  have ⟨hpars, hquad⟩ := three_point_fourier_eq (a 0) (a 1) (a 2)
    (zvec (m0 + 0 * 3 ^ (M - 1))) (zvec (m0 + 1 * 3 ^ (M - 1)))
    (zvec (m0 + 2 * 3 ^ (M - 1))) hsum0
  set p1 : ℂ := (zvec (m0 + 0 * 3 ^ (M - 1)) + omega3 ^ 2 * zvec (m0 + 1 * 3 ^ (M - 1)) +
    omega3 * zvec (m0 + 2 * 3 ^ (M - 1))) / (Real.sqrt 3 : ℂ)
  set p2 : ℂ := (zvec (m0 + 0 * 3 ^ (M - 1)) + omega3 * zvec (m0 + 1 * 3 ^ (M - 1)) +
    omega3 ^ 2 * zvec (m0 + 2 * 3 ^ (M - 1))) / (Real.sqrt 3 : ℂ)
  set b : ℂ := ((a 0 : ℂ) + (a 1 : ℂ) * omega3 + (a 2 : ℂ) * omega3 ^ 2) / 3
  have hcs : (starRingEnd ℂ p1 * p2 * b).re ≤ ‖p1‖ * ‖p2‖ * ‖b‖ :=
    (Complex.re_le_norm _).trans (by rw [norm_mul, norm_mul, Complex.norm_conj])
  have h3pt : a 0 * ‖zvec (m0 + 0 * 3 ^ (M - 1))‖ ^ 2 +
      a 1 * ‖zvec (m0 + 1 * 3 ^ (M - 1))‖ ^ 2 + a 2 * ‖zvec (m0 + 2 * 3 ^ (M - 1))‖ ^ 2 ≤
      ((a 0 + a 1 + a 2) / 3 + ‖b‖) *
      (‖zvec (m0 + 0 * 3 ^ (M - 1))‖ ^ 2 + ‖zvec (m0 + 1 * 3 ^ (M - 1))‖ ^ 2 +
        ‖zvec (m0 + 2 * 3 ^ (M - 1))‖ ^ 2) := by
    rw [hpars, hquad]; nlinarith [sq_nonneg (‖p1‖ - ‖p2‖), norm_nonneg b]
  have hdb := coset_a_eq_and_bound M m0 hM hα
  have hceil := (syracuse_coset_max_eig_le_sigma_plus_sq
    (Real.pi * (m0 : ℝ) / ((3 ^ M : ℕ) : ℝ)) hα).1
  have hzn : ∀ m', ‖∑ m ∈ primModes3Pow M, syracuseCouplingG M c m' m * f m‖ = ‖zvec m'‖ := fun m' => by
    dsimp only [zvec, y]; rw [norm_mul, norm_chi3Pow, one_mul]
  rw [Finset.sum_image hinj, Finset.sum_image hinj]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hzn]
  rw [show ‖zvec (m0 + 3 * 3 ^ (M - 1))‖ = ‖zvec (m0 + 0 * 3 ^ (M - 1))‖ by
        rw [show 3 = 0 + 3 by decide, hsh 0],
    show ‖zvec (m0 + 4 * 3 ^ (M - 1))‖ = ‖zvec (m0 + 1 * 3 ^ (M - 1))‖ by
        rw [show 4 = 1 + 3 by decide, hsh 1],
    show ‖zvec (m0 + 5 * 3 ^ (M - 1))‖ = ‖zvec (m0 + 2 * 3 ^ (M - 1))‖ by
        rw [show 5 = 2 + 3 by decide, hsh 2]]
  have hnn : 0 ≤ ‖zvec (m0 + 0 * 3 ^ (M - 1))‖ ^ 2 + ‖zvec (m0 + 1 * 3 ^ (M - 1))‖ ^ 2 +
      ‖zvec (m0 + 2 * 3 ^ (M - 1))‖ ^ 2 := by positivity
  dsimp only at hdb
  have hlhs_eq : ‖syracuseDiagLambda M (m0 + 0 * 3 ^ (M - 1)) α‖ ^ 2 *
        ‖zvec (m0 + 0 * 3 ^ (M - 1))‖ ^ 2 +
      ‖syracuseDiagLambda M (m0 + 1 * 3 ^ (M - 1)) α‖ ^ 2 *
        ‖zvec (m0 + 1 * 3 ^ (M - 1))‖ ^ 2 +
      ‖syracuseDiagLambda M (m0 + 2 * 3 ^ (M - 1)) α‖ ^ 2 *
        ‖zvec (m0 + 2 * 3 ^ (M - 1))‖ ^ 2 +
      ‖syracuseDiagLambda M (m0 + 3 * 3 ^ (M - 1)) α‖ ^ 2 *
        ‖zvec (m0 + 0 * 3 ^ (M - 1))‖ ^ 2 +
      ‖syracuseDiagLambda M (m0 + 4 * 3 ^ (M - 1)) α‖ ^ 2 *
        ‖zvec (m0 + 1 * 3 ^ (M - 1))‖ ^ 2 +
      ‖syracuseDiagLambda M (m0 + 5 * 3 ^ (M - 1)) α‖ ^ 2 *
        ‖zvec (m0 + 2 * 3 ^ (M - 1))‖ ^ 2 =
      2 * (a 0 * ‖zvec (m0 + 0 * 3 ^ (M - 1))‖ ^ 2 +
        a 1 * ‖zvec (m0 + 1 * 3 ^ (M - 1))‖ ^ 2 +
        a 2 * ‖zvec (m0 + 2 * 3 ^ (M - 1))‖ ^ 2) := by dsimp [a]; ring
  have hcoeff : (a 0 + a 1 + a 2) / 3 + ‖b‖ ≤ sigmaPlusSq α / 3 := by
    have hdb' : (a 0 + a 1 + a 2) / 3 + ‖b‖ =
        cosetMaxEig (Real.pi * (m0 : ℝ) / ((3 ^ M : ℕ) : ℝ)) ((2 : ℝ) ^ (-α)) / 3 := hdb
    linarith [hdb', hceil]
  have hbound := mul_le_mul_of_nonneg_right hcoeff hnn
  linarith [hlhs_eq, h3pt, hbound]

lemma coset1_filt (M : ℕ) (hM : 2 ≤ M) :
    (primModes3Pow (M + 1)).filter (fun m' => m' % 3 ^ (M - 1) = 1) =
      (Finset.range 6).image (fun r => 1 + r * 3 ^ (M - 1)) := by
  have h1lt := pow3_pred_gt1 M hM; have h3M := pow3_M_eq M hM
  ext m'; simp only [Finset.mem_filter, mem_primModes3Pow_iff, Finset.mem_image,
    Finset.mem_range, Nat.add_sub_cancel]
  exact ⟨fun ⟨⟨hlt, _⟩, hm⟩ => ⟨m' / 3 ^ (M - 1), Nat.div_lt_of_lt_mul (by omega),
      by linarith [Nat.div_add_mod m' (3 ^ (M - 1))]⟩,
    fun ⟨r, hr, h⟩ => h ▸ ⟨⟨by nlinarith, fun hd => by
      have := (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) r)).mp hd
      omega⟩, by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1lt]⟩⟩

lemma two_pow_6j_inj (M r : ℕ) (hM : 2 ≤ M) :
    Set.InjOn (fun j => 2 ^ (6 * j + r) % 3 ^ (M + 1)) (Finset.range (3 ^ (M - 1)) : Set ℕ) := by
  have h3M : 2 * 3 ^ M = 6 * 3 ^ (M - 1) := by have := pow3_M_eq M hM; omega
  intro j₁ hj₁ j₂ hj₂ heq
  have h1 := Finset.mem_range.mp hj₁; have h2 := Finset.mem_range.mp hj₂
  have hd := (two_pow_modEq_iff_order_dvd (M + 1) (Nat.succ_pos M) _ _).mp heq
  rw [Nat.add_sub_cancel, h3M] at hd
  have hstep : ∀ a b : ℕ, a ≤ b → b < 3 ^ (M - 1) →
      6 * 3 ^ (M - 1) ∣ (6 * b + r) - (6 * a + r) → a = b := fun a b hab hb hdv => by
    have : 6 * (b - a) = (6 * b + r) - (6 * a + r) := by omega
    have hdv' : 3 ^ (M - 1) ∣ b - a := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 6)).mp (this ▸ hdv)
    by_contra hne; exact absurd (Nat.le_of_dvd (by omega) hdv') (by omega)
  by_cases hle : j₁ ≤ j₂
  · exact hstep j₁ j₂ hle h2
      ((Nat.modEq_iff_dvd' (by omega : 6 * j₁ + r ≤ 6 * j₂ + r)).mp hd)
  · exact (hstep j₂ j₁ (by omega) h1
      ((Nat.modEq_iff_dvd' (by omega : 6 * j₂ + r ≤ 6 * j₁ + r)).mp hd.symm)).symm

lemma uOf_sum_coset (M : ℕ) (hM : 2 ≤ M) (c : ℤ) (hc : ¬ ((3 : ℤ) ∣ c))
    (m' : ℕ) (v₂ : ℂ) :
    (1 / ((2 * 3 ^ (M - 1) : ℕ) : ℂ)) *
      ∑ w ∈ unitMod3Pow M, starRingEnd ℂ (chi3Pow (M + 1) m' (uOf M c hc w)) *
        (6 * chi3Pow (M + 1) 1 (uOf M c hc w) *
          (if dlog3Pow (M + 1) (uOf M c hc w) % 6 = 2 then v₂ else 1)) =
      if m' % 3 ^ (M - 1) = 1 then
        3 * (omega3 ^ (m' / 3 ^ (M - 1)) + v₂ * omega3 ^ (2 * (m' / 3 ^ (M - 1))))
      else 0 := by
  let F : ℕ → ℂ := fun u => starRingEnd ℂ (chi3Pow (M + 1) m' u) *
    (6 * chi3Pow (M + 1) 1 u * (if dlog3Pow (M + 1) u % 6 = 2 then v₂ else 1))
  set S2 := (Finset.range (3 ^ (M - 1))).image (fun j => 2 ^ (6 * j + 2) % 3 ^ (M + 1))
  set S4 := (Finset.range (3 ^ (M - 1))).image (fun j => 2 ^ (6 * j + 4) % 3 ^ (M + 1))
  have hdlog_p : ∀ j r, j < 3 ^ (M - 1) → (r = 2 ∨ r = 4) →
      dlog3Pow (M + 1) (2 ^ (6 * j + r) % 3 ^ (M + 1)) = 6 * j + r := fun j r hj hr => by
    have h3M := pow3_M_eq M hM
    have hnd := ndvd3_mod (Nat.succ_pos M) (fun hd => by
      have := Nat.Prime.dvd_of_dvd_pow (by decide) hd; omega : ¬ (3 ∣ 2 ^ (6 * j + r)))
    have hlt : 6 * j + r < 2 * 3 ^ ((M + 1) - 1) := by rw [Nat.add_sub_cancel]; omega
    have he := dlog3Pow_eq_of_pow_modEq (M := M + 1) (Nat.succ_pos M) hnd (Nat.mod_modEq _ _).symm
    have hmod_lt : dlog3Pow (M + 1) (2 ^ (6 * j + r) % 3 ^ (M + 1)) < 2 * 3 ^ M := by
      simpa [Nat.add_sub_cancel] using dlog3Pow_lt (M := M + 1) (Nat.succ_pos M) hnd
    have hlt' : 6 * j + r < 2 * 3 ^ M := by simpa [Nat.add_sub_cancel] using hlt
    change dlog3Pow (M + 1) (2 ^ (6 * j + r) % 3 ^ (M + 1)) % (2 * 3 ^ M) = (6 * j + r) % (2 * 3 ^ M) at he
    rwa [Nat.mod_eq_of_lt hmod_lt, Nat.mod_eq_of_lt hlt'] at he
  have hdisj : Disjoint S2 S4 := Finset.disjoint_left.mpr fun u hu2 hu4 => by
    rcases Finset.mem_image.mp hu2 with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_image.mp hu4 with ⟨j₂, hj₂, heq⟩
    have h1 := hdlog_p j₁ 2 (Finset.mem_range.mp hj₁) (Or.inl rfl)
    have h2 := hdlog_p j₂ 4 (Finset.mem_range.mp hj₂) (Or.inr rfl)
    rw [← heq] at h1; omega
  have himg : (unitMod3Pow M).image (fun w => uOf M c hc w % 3 ^ (M + 1)) = S2 ∪ S4 := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro u hu; rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
      have hnd := (dlog_u_mod6 M hM c hc w (mem_unitMod3Pow_iff.mp hw).2).1
      set d := dlog3Pow (M + 1) (uOf M c hc w)
      have hd_lt : d < 2 * 3 ^ M := by
        simpa [Nat.add_sub_cancel] using dlog3Pow_lt (M := M + 1) (Nat.succ_pos M) hnd
      have h3M := pow3_M_eq M hM
      have hcong : uOf M c hc w % 3 ^ (M + 1) = 2 ^ d % 3 ^ (M + 1) :=
        ((two_pow_dlog3Pow (M := M + 1) (Nat.succ_pos M) hnd).symm)
      rw [hcong]; apply Finset.mem_union.mpr
      have ⟨_, hev, hnd3⟩ := dlog_u_mod6 M hM c hc w (mem_unitMod3Pow_iff.mp hw).2
      rcases (show d % 6 = 2 ∨ d % 6 = 4 by omega) with h2 | h4
      · left; exact Finset.mem_image.mpr ⟨d / 6, Finset.mem_range.mpr (by omega), by congr 2; omega⟩
      · right; exact Finset.mem_image.mpr ⟨d / 6, Finset.mem_range.mpr (by omega), by congr 2; omega⟩
    · rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injOn (two_pow_6j_inj M 2 hM),
        Finset.card_image_of_injOn (two_pow_6j_inj M 4 hM), Finset.card_range,
        Finset.card_image_of_injOn (uOf_inj M c hc), card_unitMod3Pow M (by omega)]; omega
  have heval_r : ∀ r : ℕ, r = 2 ∨ r = 4 →
      ∑ j ∈ Finset.range (3 ^ (M - 1)), F (2 ^ (6 * j + r) % 3 ^ (M + 1)) =
      6 * (if r = 2 then v₂ else 1) * eZ (2 * 3 ^ M) ((1 - (m' : ℤ)) * r) *
        (if m' % 3 ^ (M - 1) = 1 then ((3 ^ (M - 1) : ℕ) : ℂ) else 0) := fun r hr => by
    have h3M : 2 * 3 ^ M = 3 ^ (M - 1) * 6 := by have := pow3_M_eq M hM; omega
    have hterm : ∀ j ∈ Finset.range (3 ^ (M - 1)), F (2 ^ (6 * j + r) % 3 ^ (M + 1)) =
        (6 * (if r = 2 then v₂ else 1) * eZ (2 * 3 ^ M) ((1 - (m' : ℤ)) * r)) *
          eZ (3 ^ (M - 1)) ((1 - (m' : ℤ)) * j) := fun j hj => by
      dsimp only [F]; rw [chi3Pow_eq_eZ, chi3Pow_eq_eZ, Nat.add_sub_cancel,
        hdlog_p j r (Finset.mem_range.mp hj) hr, eZ_conj,
        show (6 * j + r) % 6 = r by rcases hr with rfl | rfl <;> omega]
      have hmul : eZ (2 * 3 ^ M) (-((m' : ℤ) * (6 * j + r))) * eZ (2 * 3 ^ M) ((1 : ℤ) * (6 * j + r)) =
          eZ (2 * 3 ^ M) ((1 - (m' : ℤ)) * r) * eZ (3 ^ (M - 1)) ((1 - (m' : ℤ)) * j) := by
        rw [← eZ_add, show -((m' : ℤ) * (6 * j + r)) + (1 : ℤ) * (6 * j + r) =
            (1 - (m' : ℤ)) * r + ((6 : ℕ) : ℤ) * ((1 - (m' : ℤ)) * j) by push_cast; ring,
          eZ_add, h3M, eZ_div_mul (3 ^ (M - 1)) 6 (by decide)]
      calc _ = 6 * (if r = 2 then v₂ else 1) *
            (eZ (2 * 3 ^ M) (-((m' : ℤ) * (6 * j + r))) * eZ (2 * 3 ^ M) ((1 : ℤ) * (6 * j + r))) := by
              push_cast; ring
        _ = _ := by rw [hmul]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, eZ_geom_sum (by positivity) (1 - (m' : ℤ))]
    congr 1; have h1lt := pow3_pred_gt1 M hM
    have hiff : ((3 ^ (M - 1) : ℕ) : ℤ) ∣ (1 - (m' : ℤ)) ↔ m' % 3 ^ (M - 1) = 1 := by
      refine ⟨fun hd => by
          have : m' % 3 ^ (M - 1) = 1 % 3 ^ (M - 1) :=
            Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hd)
          rwa [Nat.mod_eq_of_lt h1lt] at this,
        fun hm => Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (by
          change m' % 3 ^ (M - 1) = 1 % 3 ^ (M - 1); rw [hm, Nat.mod_eq_of_lt h1lt]))⟩
    by_cases h : m' % 3 ^ (M - 1) = 1
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hd => h (hiff.mp hd)), ite_eq_right h]
  have hsum : ∑ w ∈ unitMod3Pow M, F (uOf M c hc w) =
      ∑ j ∈ Finset.range (3 ^ (M - 1)), F (2 ^ (6 * j + 2) % 3 ^ (M + 1)) +
      ∑ j ∈ Finset.range (3 ^ (M - 1)), F (2 ^ (6 * j + 4) % 3 ^ (M + 1)) := by
    have hcongr : ∑ w ∈ unitMod3Pow M, F (uOf M c hc w) =
        ∑ w ∈ unitMod3Pow M, F (uOf M c hc w % 3 ^ (M + 1)) :=
      Finset.sum_congr rfl fun w hw => by
        dsimp only [F]; have hu := (dlog_u_mod6 M hM c hc w (mem_unitMod3Pow_iff.mp hw).2).1
        rw [chi3Pow_mod_eq (Nat.succ_pos M) hu (Nat.mod_modEq _ _).symm,
          chi3Pow_mod_eq (Nat.succ_pos M) hu (Nat.mod_modEq _ _).symm,
          dlog3Pow_mod_eq (Nat.succ_pos M) hu (Nat.mod_modEq _ _).symm]
    rw [hcongr, ← Finset.sum_image (uOf_inj M c hc), himg, Finset.sum_union hdisj,
      Finset.sum_image (two_pow_6j_inj M 2 hM), Finset.sum_image (two_pow_6j_inj M 4 hM)]
  change (1 / ((2 * 3 ^ (M - 1) : ℕ) : ℂ)) * ∑ w ∈ unitMod3Pow M, F (uOf M c hc w) = _
  rw [hsum, heval_r 2 (Or.inl rfl), heval_r 4 (Or.inr rfl)]
  by_cases h1 : m' % 3 ^ (M - 1) = 1
  · simp only [h1, ↓reduceIte, show (4 : ℕ) ≠ 2 by decide]
    set r := m' / 3 ^ (M - 1)
    have hmr : (m' : ℤ) = 1 + (r : ℤ) * 3 ^ (M - 1) := by
      have hm := (Nat.mod_add_div m' (3 ^ (M - 1))).symm; rw [h1, mul_comm] at hm
      exact_mod_cast hm
    have h3M : 2 * 3 ^ M = 3 * (2 * 3 ^ (M - 1)) := by have := pow3_M_eq M hM; omega
    have he2 : eZ (2 * 3 ^ M) ((1 - (m' : ℤ)) * 2) = omega3 ^ (2 * r) := by
      rw [hmr, show (1 - (1 + (r : ℤ) * 3 ^ (M - 1))) * 2 =
          ((2 * 3 ^ (M - 1) : ℕ) : ℤ) * (-(r : ℤ)) by push_cast; ring,
        h3M, eZ_div_mul 3 (2 * 3 ^ (M - 1)) (by positivity),
        eZ_modEq (by decide : 0 < 3) (Int.modEq_iff_dvd.mpr ⟨r, by push_cast; ring⟩ :
          -(r : ℤ) ≡ (2 * r : ℕ) [ZMOD 3])]
      unfold omega3 eZ; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have he4 : eZ (2 * 3 ^ M) ((1 - (m' : ℤ)) * 4) = omega3 ^ r := by
      rw [hmr, show (1 - (1 + (r : ℤ) * 3 ^ (M - 1))) * 4 =
          ((2 * 3 ^ (M - 1) : ℕ) : ℤ) * (-(2 * (r : ℤ))) by push_cast; ring,
        h3M, eZ_div_mul 3 (2 * 3 ^ (M - 1)) (by positivity),
        eZ_modEq (by decide : 0 < 3) (Int.modEq_iff_dvd.mpr ⟨r, by ring⟩ :
          -(2 * (r : ℤ)) ≡ (r : ℕ) [ZMOD 3])]
      unfold omega3 eZ; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [Nat.cast_ofNat, Nat.cast_ofNat, he2, he4]; push_cast
    field_simp [pow_ne_zero (M - 1) (by norm_num : (3 : ℂ) ≠ 0)]; ring
  · simp [h1]

lemma coset1_exact_eval (M : ℕ) (hM : 2 ≤ M) (c : ℤ) (hc : ¬ ((3 : ℤ) ∣ c)) (v₂ : ℂ) :
    let wv : ℕ → ℂ := fun m' =>
      if m' % 3 ^ (M - 1) = 1 then
        starRingEnd ℂ (chi3Pow (M + 1) m' (c.emod (3 ^ (M + 1) : ℤ)).toNat) *
          (omega3 ^ (m' / 3 ^ (M - 1)) + v₂ * omega3 ^ (2 * (m' / 3 ^ (M - 1))))
      else 0
    let f : ℕ → ℂ := fun m =>
      ∑ m' ∈ primModes3Pow (M + 1), starRingEnd ℂ (syracuseCouplingG M c m' m) * wv m'
    ∀ m' ∈ primModes3Pow (M + 1),
      ∑ m ∈ primModes3Pow M, syracuseCouplingG M c m' m * f m = 3 * wv m' := by
  dsimp only
  set cn := (c.emod (3 ^ (M + 1) : ℤ)).toNat; have hvn := cInvMod_ndvd3 M c hc
  let gu : ℕ → ℂ := fun w => 6 * chi3Pow (M + 1) 1 (uOf M c hc w) *
    (if dlog3Pow (M + 1) (uOf M c hc w) % 6 = 2 then v₂ else 1)
  have hgu_eq : ∀ w ∈ unitMod3Pow M,
      ∑ m' ∈ primModes3Pow (M + 1),
        chi3Pow (M + 1) m' ((3 * (w : ℤ) + c).emod (3 ^ (M + 1) : ℤ)).toNat *
          (if m' % 3 ^ (M - 1) = 1 then starRingEnd ℂ (chi3Pow (M + 1) m' cn) *
            (omega3 ^ (m' / 3 ^ (M - 1)) + v₂ * omega3 ^ (2 * (m' / 3 ^ (M - 1)))) else 0) =
      gu w := fun w hw => by
    have ⟨_, hev, hnd3⟩ := dlog_u_mod6 M hM c hc w (mem_unitMod3Pow_iff.mp hw).2
    have hpos : 0 < 3 ^ (M - 1) := by positivity
    have h1lt := pow3_pred_gt1 M hM
    have hinv_u : ∀ m', chi3Pow (M + 1) m' ((3 * (w : ℤ) + c).emod (3 ^ (M + 1) : ℤ)).toNat *
        starRingEnd ℂ (chi3Pow (M + 1) m' cn) = chi3Pow (M + 1) m' (uOf M c hc w) := fun m' => by
      simpa [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm] using
        congrArg (starRingEnd ℂ) (chi_mul_inv_conj M c hc m' w)
    rw [show ∑ m' ∈ primModes3Pow (M + 1), _ =
        ∑ m' ∈ (primModes3Pow (M + 1)).filter (fun m' => m' % 3 ^ (M - 1) = 1),
          chi3Pow (M + 1) m' (uOf M c hc w) *
            (omega3 ^ (m' / 3 ^ (M - 1)) + v₂ * omega3 ^ (2 * (m' / 3 ^ (M - 1)))) by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun m' _ => by
        by_cases h : m' % 3 ^ (M - 1) = 1 <;> simp [h, ← mul_assoc, hinv_u],
      coset1_filt M hM, Finset.sum_image (fun a _ b _ h => by nlinarith)]
    have hsub : ∀ r : ℕ, (1 + r * 3 ^ (M - 1)) / 3 ^ (M - 1) = r := fun r => by
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt h1lt, zero_add]
    simp_rw [hsub, chi3Pow_shift_r M 1 _ (uOf M c hc w) hM hev]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hω2 : omega3 ^ 2 = -1 - omega3 := by linear_combination omega3_sum_zero
    have hω_eval : ∀ k : ℕ, omega3 ^ k =
        if k % 3 = 0 then 1 else if k % 3 = 1 then omega3 else -1 - omega3 := fun k => by
      rw [omega3_pow_mod k]
      have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases this with h | h | h <;> simp [h, hω2]
    dsimp only [gu]
    have hωp : ∀ k m : ℕ, k % 3 = m → omega3 ^ k = omega3 ^ m := fun k m h => by
      rw [omega3_pow_mod k, h]
    rcases (show dlog3Pow (M + 1) (uOf M c hc w) % 6 = 2 ∨
        dlog3Pow (M + 1) (uOf M c hc w) % 6 = 4 by omega) with h2 | h4
    · simp only [h2, ↓reduceIte]; have hs : (dlog3Pow (M + 1) (uOf M c hc w) / 2) % 3 = 1 := by omega
      have hsr : ∀ r : ℕ, omega3 ^ (r * (dlog3Pow (M + 1) (uOf M c hc w) / 2)) = omega3 ^ (r % 3) :=
        fun r => hωp _ _ (by rw [Nat.mul_mod, hs, mul_one, Nat.mod_mod])
      simp_rw [hsr, hω_eval]; norm_num; ring_nf; simp only [hω2]; ring
    · simp only [show dlog3Pow (M + 1) (uOf M c hc w) % 6 ≠ 2 by omega, ↓reduceIte, mul_one]
      have hs : (dlog3Pow (M + 1) (uOf M c hc w) / 2) % 3 = 2 := by omega
      have hsr : ∀ r : ℕ, omega3 ^ (r * (dlog3Pow (M + 1) (uOf M c hc w) / 2)) = omega3 ^ ((2 * r) % 3) :=
        fun r => hωp _ _ (by rw [Nat.mul_mod, hs, Nat.mul_mod 2 r, show 2 % 3 = 2 by decide, mul_comm])
      simp_rw [hsr, hω_eval]; norm_num; ring_nf; simp only [hω2]; ring
  have hgu_lift : ∀ w₁ ∈ unitMod3Pow M,
      ∑ w₂ ∈ (unitMod3Pow M).filter (fun w₂ => w₂ % 3 ^ (M - 1) = w₁ % 3 ^ (M - 1)), gu w₂ = 0 := by
    intro w₁ hw₁; set r := w₁ % 3 ^ (M - 1); have hr_lt : r < 3 ^ (M - 1) := Nat.mod_lt _ (by positivity)
    have hr_nd : ¬ (3 ∣ r) := fun hd => (mem_unitMod3Pow_iff.mp hw₁).2 (by
      rw [← Nat.div_add_mod w₁ (3 ^ (M - 1))]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _) hd)
    have h3M := pow3_M_eq M hM
    have hfilt : (unitMod3Pow M).filter (fun w₂ => w₂ % 3 ^ (M - 1) = r) =
        (Finset.range 3).image (fun k => r + k * 3 ^ (M - 1)) := by
      ext w₂; simp only [Finset.mem_filter, mem_unitMod3Pow_iff, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨⟨hlt, _⟩, hm⟩ => ⟨w₂ / 3 ^ (M - 1), Nat.div_lt_of_lt_mul (by omega),
          by linarith [Nat.div_add_mod w₂ (3 ^ (M - 1))]⟩,
        fun ⟨k, hk, h⟩ => h ▸ ⟨⟨by nlinarith, fun hd => hr_nd ((Nat.dvd_add_left
          (dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) k)).mp hd)⟩,
          by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]⟩⟩
    rw [hfilt, Finset.sum_image (fun a _ b _ h => by
      have hpos3 : 0 < 3 ^ (M - 1) := by positivity
      exact Nat.eq_of_mul_eq_mul_right hpos3 (Nat.add_left_cancel h))]
    set u0 := uOf M c hc r; have hu0_nd := (dlog_u_mod6 M hM c hc r hr_nd).1
    obtain ⟨u0inv, hu0inv⟩ := exists_inv3 hu0_nd (n := M + 1)
    have hnd_rk : ∀ k : ℕ, ¬ (3 ∣ r + k * 3 ^ (M - 1)) := fun k hd =>
      hr_nd ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) k)).mp hd)
    have hu_k : ∀ k : ℕ, uOf M c hc (r + k * 3 ^ (M - 1)) ≡
        u0 * (1 + 3 ^ M * (k * (cInvMod M c hc * u0inv))) [MOD 3 ^ (M + 1)] := fun k => by
      have h1 : (((3 * ((r + k * 3 ^ (M - 1) : ℕ) : ℤ) + c).emod (3 ^ (M + 1) : ℤ)).toNat : ℤ) ≡
          (((3 * (r : ℤ) + c).emod (3 ^ (M + 1) : ℤ)).toNat : ℤ) + k * 3 ^ M
            [ZMOD (3 ^ (M + 1) : ℤ)] :=
        (emod_toNat_modEq (M + 1) _).trans ((Int.modEq_iff_dvd.mpr ⟨0, by
          push_cast; rw [show (3 : ℤ) ^ M = 3 * 3 ^ (M - 1) by exact_mod_cast h3M]; ring⟩).trans
          ((emod_toNat_modEq (M + 1) _).symm.add_right _))
      have h2 : (uOf M c hc (r + k * 3 ^ (M - 1)) : ℤ) ≡
          (u0 : ℤ) + k * cInvMod M c hc * 3 ^ M [ZMOD (3 ^ (M + 1) : ℤ)] := by
        dsimp only [u0]; unfold uOf; rw [Nat.cast_mul, Nat.cast_mul]
        exact (h1.mul_right _).trans (Int.modEq_iff_dvd.mpr ⟨0, by push_cast; ring⟩)
      have h3 : (u0 : ℤ) * u0inv ≡ 1 [ZMOD (3 ^ (M + 1) : ℤ)] := Int.natCast_modEq_iff.mpr hu0inv
      have h4 : (u0 : ℤ) * (1 + 3 ^ M * (k * (cInvMod M c hc * u0inv))) ≡
          u0 + k * cInvMod M c hc * 3 ^ M [ZMOD (3 ^ (M + 1) : ℤ)] := by
        rw [show (u0 : ℤ) * (1 + 3 ^ M * (k * (cInvMod M c hc * u0inv))) =
          u0 + k * cInvMod M c hc * 3 ^ M * (u0 * u0inv) by ring]
        simpa using Int.ModEq.add_left (u0 : ℤ) (h3.mul_left _)
      exact Int.natCast_modEq_iff.mp (by simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] using h2.trans h4.symm)
    have hlin_v : uCoeff (M - 1) * 1 ≡ 1 [MOD 3 ^ ((M + 1) - M)] := by
      rw [show (M + 1) - M = 1 by omega, pow_one, mul_one]; exact (four_pow_three_pow_eq (M - 1)).2
    have hterm : ∀ k : ℕ, gu (r + k * 3 ^ (M - 1)) =
        gu r * eZ 3 ((cInvMod M c hc * u0inv : ℤ) * k) := fun k => by
      have hndk := (dlog_u_mod6 M hM c hc _ (hnd_rk k)).1
      have hmeq : dlog3Pow M (uOf M c hc (r + k * 3 ^ (M - 1))) = dlog3Pow M u0 :=
        dlog3Pow_mod_eq (by omega) hndk
          (((hu_k k).of_dvd (pow_dvd_pow 3 (by omega))).trans (by
            rw [mul_add, mul_one, show u0 * (3 ^ M * (k * (cInvMod M c hc * u0inv))) =
              3 ^ M * (u0 * (k * (cInvMod M c hc * u0inv))) by ring]
            exact modEq_add_dvd (dvd_mul_right _ _)))
      have hd6 : dlog3Pow (M + 1) (uOf M c hc (r + k * 3 ^ (M - 1))) % 6 = dlog3Pow (M + 1) u0 % 6 :=
        ((dlog3Pow_lift_compat M _ (by omega) hndk).trans
          (hmeq ▸ (dlog3Pow_lift_compat M u0 (by omega) hu0_nd).symm)).of_dvd
          (mul_dvd_mul_left 2 (dvd_pow_self 3 (by omega)))
      dsimp only [gu]
      rw [hd6, chi3Pow_mod_eq (Nat.succ_pos M) hndk (hu_k k),
        chi3Pow_mul (M := M + 1) (Nat.succ_pos M) (m := 1) hu0_nd (ndvd3_one_add (by omega)),
        chi3Pow_one_add_lin M (M + 1) 1 1 (k * (cInvMod M c hc * u0inv))
          (by omega) (by omega) (by omega) hlin_v]
      simp only [show (M + 1) - M = 1 by omega, pow_one, Nat.cast_one, Nat.cast_mul, one_mul]
      rw [show (k : ℤ) * ((cInvMod M c hc : ℤ) * u0inv) = (cInvMod M c hc * u0inv : ℤ) * k by ring]
      ring
    rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.mul_sum,
      eZ_geom_sum (by decide : 0 < 3) (cInvMod M c hc * u0inv : ℤ),
      ite_eq_right (fun hd => ndvd3_mul hvn (inv_ndvd3 (Nat.succ_pos M) hu0inv)
        (Int.natCast_dvd_natCast.mp (by simpa [Nat.cast_mul] using hd))), mul_zero]
  intro m' hm'; set q := 2 * 3 ^ (M - 1)
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < q).ne'
  let term : ℕ → ℂ := fun m'' =>
    if m'' % 3 ^ (M - 1) = 1 then starRingEnd ℂ (chi3Pow (M + 1) m'' cn) *
      (omega3 ^ (m'' / 3 ^ (M - 1)) + v₂ * omega3 ^ (2 * (m'' / 3 ^ (M - 1)))) else 0
  have hf_rw : ∀ m, ∑ m'' ∈ primModes3Pow (M + 1), starRingEnd ℂ (syracuseCouplingG M c m'' m) *
      term m'' =
      (1 / (q : ℂ)) * ∑ w ∈ unitMod3Pow M, starRingEnd ℂ (chi3Pow M m w) * gu w := fun m => by
    have hqc : starRingEnd ℂ (1 / ((2 * 3 ^ (M - 1) : ℕ) : ℂ)) = 1 / (q : ℂ) := by
      rw [map_div₀, map_one, map_natCast]
    have hstep : ∀ m'' : ℕ, starRingEnd ℂ (syracuseCouplingG M c m'' m) * term m'' =
        ∑ w ∈ unitMod3Pow M, (1 / (q : ℂ)) * (starRingEnd ℂ (chi3Pow M m w) *
          chi3Pow (M + 1) m'' ((3 * (w : ℤ) + c).emod (3 ^ (M + 1) : ℤ)).toNat * term m'') := by
      intro m''; unfold syracuseCouplingG
      rw [map_mul, hqc, map_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [Finset.sum_congr rfl fun m'' _ => hstep m'', Finset.sum_comm]
    calc ∑ w ∈ unitMod3Pow M, ∑ m'' ∈ primModes3Pow (M + 1),
            (1 / (q : ℂ)) * (starRingEnd ℂ (chi3Pow M m w) *
              chi3Pow (M + 1) m'' ((3 * (w : ℤ) + c).emod (3 ^ (M + 1) : ℤ)).toNat * term m'')
        = (1 / (q : ℂ)) * ∑ w ∈ unitMod3Pow M, starRingEnd ℂ (chi3Pow M m w) *
            ∑ m'' ∈ primModes3Pow (M + 1),
              chi3Pow (M + 1) m'' ((3 * (w : ℤ) + c).emod (3 ^ (M + 1) : ℤ)).toNat * term m'' := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = (1 / (q : ℂ)) * ∑ w ∈ unitMod3Pow M, starRingEnd ℂ (chi3Pow M m w) * gu w :=
          congrArg ((1 / (q : ℂ)) * ·) (Finset.sum_congr rfl fun w hw => by rw [hgu_eq w hw])
  change ∑ m ∈ primModes3Pow M, syracuseCouplingG M c m' m *
      (∑ m'' ∈ primModes3Pow (M + 1), starRingEnd ℂ (syracuseCouplingG M c m'' m) * term m'') =
    3 * term m'
  simp_rw [hf_rw]
  have hinv_f : ∀ w₁ ∈ unitMod3Pow M, ∑ m ∈ primModes3Pow M,
      chi3Pow M m w₁ * ((1 / (q : ℂ)) * ∑ w₂ ∈ unitMod3Pow M,
        starRingEnd ℂ (chi3Pow M m w₂) * gu w₂) = gu w₁ := fun w₁ hw₁ => by
    calc ∑ m ∈ primModes3Pow M, chi3Pow M m w₁ *
            ((1 / (q : ℂ)) * ∑ w₂ ∈ unitMod3Pow M, starRingEnd ℂ (chi3Pow M m w₂) * gu w₂)
        = (1 / (q : ℂ)) * ∑ m ∈ primModes3Pow M, ∑ w₂ ∈ unitMod3Pow M,
            (chi3Pow M m w₁ * starRingEnd ℂ (chi3Pow M m w₂)) * gu w₂ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = (1 / (q : ℂ)) * ∑ w₂ ∈ unitMod3Pow M,
            (∑ m ∈ primModes3Pow M, chi3Pow M m w₁ * starRingEnd ℂ (chi3Pow M m w₂)) * gu w₂ := by
          rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
      _ = gu w₁ := by
          rw [Finset.sum_congr rfl fun w₂ hw₂ => by
                rw [chi3Pow_prim_orthog M w₁ w₂ hM hw₁ hw₂, sub_mul],
            Finset.sum_sub_distrib,
            show ∑ w₂ ∈ unitMod3Pow M, (if w₁ = w₂ then ((2 * 3 ^ (M - 1) : ℕ) : ℂ) else 0) * gu w₂ =
                (q : ℂ) * gu w₁ by
              simp_rw [ite_mul, zero_mul]; rw [Finset.sum_ite_eq, ite_eq_left hw₁],
            show ∑ w₂ ∈ unitMod3Pow M,
                (if w₁ % 3 ^ (M - 1) = w₂ % 3 ^ (M - 1) then ((2 * 3 ^ (M - 2) : ℕ) : ℂ) else 0) * gu w₂ = 0 by
              simp_rw [ite_mul, zero_mul]; rw [← Finset.sum_filter, ← Finset.mul_sum,
                show (unitMod3Pow M).filter (fun w₂ => w₁ % 3 ^ (M - 1) = w₂ % 3 ^ (M - 1)) =
                  (unitMod3Pow M).filter (fun w₂ => w₂ % 3 ^ (M - 1) = w₁ % 3 ^ (M - 1)) by
                  ext w₂; simp [eq_comm],
                hgu_lift w₁ hw₁, mul_zero],
            sub_zero]
          field_simp [hq_ne]
  have hG_rw : ∑ m ∈ primModes3Pow M, syracuseCouplingG M c m' m *
      ((1 / (q : ℂ)) * ∑ w₂ ∈ unitMod3Pow M, starRingEnd ℂ (chi3Pow M m w₂) * gu w₂) =
      starRingEnd ℂ (chi3Pow (M + 1) m' cn) * ((1 / (q : ℂ)) * ∑ w₁ ∈ unitMod3Pow M,
        starRingEnd ℂ (chi3Pow (M + 1) m' (uOf M c hc w₁)) * gu w₁) := by
    unfold syracuseCouplingG
    calc ∑ m ∈ primModes3Pow M, (1 / ((2 * 3 ^ (M - 1) : ℕ) : ℂ)) *
            (∑ w₁ ∈ unitMod3Pow M, chi3Pow M m w₁ *
              starRingEnd ℂ (chi3Pow (M + 1) m' ((3 * (w₁ : ℤ) + c).emod (3 ^ (M + 1) : ℤ)).toNat)) *
            ((1 / (q : ℂ)) * ∑ w₂ ∈ unitMod3Pow M, starRingEnd ℂ (chi3Pow M m w₂) * gu w₂)
        = (1 / (q : ℂ)) * ∑ m ∈ primModes3Pow M, ∑ w₁ ∈ unitMod3Pow M,
            starRingEnd ℂ (chi3Pow (M + 1) m' ((3 * (w₁ : ℤ) + c).emod (3 ^ (M + 1) : ℤ)).toNat) *
            (chi3Pow M m w₁ * ((1 / (q : ℂ)) * ∑ w₂ ∈ unitMod3Pow M, starRingEnd ℂ (chi3Pow M m w₂) * gu w₂)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          conv_rhs => rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by dsimp only [q]; ring
      _ = (1 / (q : ℂ)) * ∑ w₁ ∈ unitMod3Pow M,
            starRingEnd ℂ (chi3Pow (M + 1) m' ((3 * (w₁ : ℤ) + c).emod (3 ^ (M + 1) : ℤ)).toNat) * gu w₁ := by
          rw [Finset.sum_comm]
          exact congrArg ((1 / (q : ℂ)) * ·) (Finset.sum_congr rfl fun w₁ hw₁ => by
            rw [← Finset.mul_sum, hinv_f w₁ hw₁])
      _ = _ := by
          have hc_mul : ∀ w₁ : ℕ, starRingEnd ℂ (chi3Pow (M + 1) m'
              ((3 * (w₁ : ℤ) + c).emod (3 ^ (M + 1) : ℤ)).toNat) =
              starRingEnd ℂ (chi3Pow (M + 1) m' cn) *
                starRingEnd ℂ (chi3Pow (M + 1) m' (uOf M c hc w₁)) := fun w₁ => by
            rw [← chi_mul_inv_conj M c hc m' w₁, ← mul_assoc, mul_comm (starRingEnd ℂ _),
              chi3Pow_mul_conj, one_mul]
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun w₁ _ => by rw [hc_mul w₁]; ring
  rw [hG_rw, uOf_sum_coset M hM c hc m' v₂]
  dsimp only [term]
  by_cases h : m' % 3 ^ (M - 1) = 1 <;> simp [h]; ring

end CollatzAnalytic

/- APAF Bioinformatics | SyracusePrimitiveCosetExtremalBase.lean | Approved | 2026-12-31 -/
