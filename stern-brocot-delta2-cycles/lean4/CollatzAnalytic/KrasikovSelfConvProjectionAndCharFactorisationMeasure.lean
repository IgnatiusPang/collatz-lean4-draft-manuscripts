/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
import CollatzAnalytic.KrasikovSelfConvProjectionAndCharFactorisationBase

/-!
# Syracuse `p`-Adic Geometric Measure & Projectivity (`SB #702` Measure)

Canonical units (`twoUnit`, `oneAddPMulUnit`), exact Syracuse `p`-adic geometric measure
`syracuseNu` (level `M + 1` mod `p^(M+1)`), unit restriction `syracuseNuU`, mass conservation,
and exact `p`-adic projectivity (`syracuseNu_projective`, `syracuseNu_proj_to_base`).
Paired with `KrasikovSelfConvProjectionAndCharFactorisationCore.lean` (`collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.KrasikovSelfConvProjectionAndCharFactorisationMeasure

noncomputable section

open scoped BigOperators
open CollatzAnalytic.KrasikovUnitGroupAdditiveEnergyAndBallCoincidenceCore
open CollatzAnalytic.KrasikovSelfConvProjectionAndCharFactorisationBase

/-! ## 1. Canonical Units, `syracuseNu`, & Projectivity -/

lemma ne_two_of_ge_three {p : ℕ} (hp3 : 3 ≤ p) : p ≠ 2 := by omega

/-- Canonical unit `2` in `(ZMod (p ^ k))ˣ` for an odd prime `p`. -/
def twoUnit {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2) (k : ℕ) : (ZMod (p ^ k))ˣ :=
  ZMod.unitOfCoprime 2 <|
    ((Nat.prime_two.coprime_iff_not_dvd).mpr fun hd =>
      hp_odd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm).pow_right k

@[simp] lemma twoUnit_coe {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2) (k : ℕ) :
    ((twoUnit hp hp_odd k : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) = 2 := rfl

lemma unitModProj_twoUnit {p M k : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2) (hk : k ≤ M) :
    unitModProj p M k hk (twoUnit hp hp_odd M) = twoUnit hp hp_odd k := by
  ext; change (modProj p M k hk) (2 : ZMod (p ^ M)) = 2; exact map_ofNat (modProj p M k hk) 2

/-- Canonical unit `1 + p * u` in `(ZMod (p ^ (M + 2)))ˣ` for any `u : ZMod (p ^ (M + 1))`. -/
def oneAddPMulUnit {p : ℕ} [NeZero p] (hp : p.Prime) (M : ℕ)
    (u : ZMod (p ^ (M + 1))) : (ZMod (p ^ (M + 2)))ˣ :=
  ZMod.unitOfCoprime (1 + p * u.val) <|
    (hp.coprime_iff_not_dvd.mpr fun hd =>
      hp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_right p u.val)).mp hd)).symm.pow_right (M + 2)

@[simp] lemma oneAddPMulUnit_coe {p : ℕ} [NeZero p] (hp : p.Prime) (M : ℕ)
    (u : ZMod (p ^ (M + 1))) :
    ((oneAddPMulUnit hp M u : (ZMod (p ^ (M + 2)))ˣ) : ZMod (p ^ (M + 2))) =
      1 + (p : ZMod (p ^ (M + 2))) * (u.val : ZMod (p ^ (M + 2))) := by
  simp [oneAddPMulUnit]

lemma unitModProj_oneAddPMulUnit_base {p : ℕ} [NeZero p] (hp : p.Prime) (M : ℕ)
    (u : ZMod (p ^ (M + 1))) :
    unitModProj p (M + 2) 1 (by omega) (oneAddPMulUnit hp M u) = 1 := by
  ext
  change (modProj p (M + 2) 1 (by omega))
    ((oneAddPMulUnit hp M u : (ZMod (p ^ (M + 2)))ˣ) : ZMod (p ^ (M + 2))) = 1
  rw [oneAddPMulUnit_coe, map_add, map_one, map_mul, map_natCast,
      show (p : ZMod (p ^ 1)) = 0 by rw [pow_one, ZMod.natCast_self], zero_mul, add_zero]

lemma unitModProj_oneAddPMulUnit_step {p : ℕ} [NeZero p] (hp : p.Prime) (M : ℕ)
    (u : ZMod (p ^ (M + 2))) :
    unitModProj p (M + 3) (M + 2) (by omega) (oneAddPMulUnit hp (M + 1) u) =
      oneAddPMulUnit hp M (modProj p (M + 2) (M + 1) (by omega) u) := by
  ext
  change (modProj p (M + 3) (M + 2) (by omega))
      ((oneAddPMulUnit hp (M + 1) u : (ZMod (p ^ (M + 3)))ˣ) : ZMod (p ^ (M + 3))) =
    ((oneAddPMulUnit hp M (modProj p (M + 2) (M + 1) (by omega) u) : (ZMod (p ^ (M + 2)))ˣ) : ZMod (p ^ (M + 2)))
  rw [oneAddPMulUnit_coe, oneAddPMulUnit_coe, map_add, map_one, map_mul, map_natCast, map_natCast]
  have hval : (modProj p (M + 2) (M + 1) (by omega) u).val = u.val % p ^ (M + 1) := by
    change (ZMod.cast u : ZMod (p ^ (M + 1))).val = _; rw [ZMod.cast_eq_val, ZMod.val_natCast]
  have hd : (p : ZMod (p ^ (M + 2))) * (p ^ (M + 1) : ZMod (p ^ (M + 2))) = 0 := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← pow_succ', ZMod.natCast_self]
  rw [hval]; congr 1
  conv_lhs => rw [(Nat.mod_add_div u.val (p ^ (M + 1))).symm]
  push_cast; rw [mul_add, ← mul_assoc, hd, zero_mul, add_zero]

/-- Exact Syracuse level-`1` measure `U_1 = 2^{-(k+1)} mod p`, `k ~ Geom_0(1 - q)`. -/
def syracuseNuBase {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2) (q : ℝ) :
    ZMod (p ^ 1) → ℝ :=
  fun z => ∑' k : ℕ, if ((twoUnit hp hp_odd 1)⁻¹ ^ (k + 1) : (ZMod (p ^ 1))ˣ).val = z
    then (1 - q) * q ^ k else 0

/-- Exact 1-step Syracuse pushforward `U_{M+2} = 2^{-(k+1)} (1 + p U_{M+1}) mod p^{M+2}`. -/
def syracuseNuStep {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2) (M : ℕ) (q : ℝ)
    (ν : ZMod (p ^ (M + 1)) → ℝ) : ZMod (p ^ (M + 2)) → ℝ :=
  fun z => ∑' k : ℕ, (1 - q) * q ^ k *
    ∑ u : ZMod (p ^ (M + 1)),
      if (((twoUnit hp hp_odd (M + 2))⁻¹ ^ (k + 1) * oneAddPMulUnit hp M u :
          (ZMod (p ^ (M + 2)))ˣ).val) = z then ν u else 0

/-- Exact Syracuse `p`-adic measure `ν_{M+1}` on `ZMod (p ^ (M + 1))` (level `M + 1 ≥ 1`). -/
def syracuseNu {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2) :
    (M : ℕ) → ℝ → ZMod (p ^ (M + 1)) → ℝ
  | 0, q => syracuseNuBase hp hp_odd q
  | M + 1, q => syracuseNuStep hp hp_odd M q (syracuseNu hp hp_odd M q)

/-- Restriction of `syracuseNu` to `(ZMod (p ^ (M + 1)))ˣ`. -/
def syracuseNuU {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2) (M : ℕ) (q : ℝ)
    (u : (ZMod (p ^ (M + 1)))ˣ) : ℝ :=
  syracuseNu hp hp_odd M q u.val

lemma summable_geom_step {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℕ => (1 - q) * q ^ k) :=
  (summable_geometric_of_lt_one hq0 hq1).mul_left (1 - q)

lemma tsum_geom_step {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' k : ℕ, (1 - q) * q ^ k = 1 := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, mul_inv_cancel₀ (sub_pos.mpr hq1).ne']

lemma syracuseNuStep_summable {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (M : ℕ) (ν : ZMod (p ^ (M + 1)) → ℝ)
    (hν : ∀ u, 0 ≤ ν u) (hsum : ∑ u, ν u = 1) (z : ZMod (p ^ (M + 2))) :
    Summable (fun k : ℕ => (1 - q) * q ^ k *
      ∑ u : ZMod (p ^ (M + 1)),
        if (((twoUnit hp hp_odd (M + 2))⁻¹ ^ (k + 1) * oneAddPMulUnit hp M u :
            (ZMod (p ^ (M + 2)))ˣ).val) = z then ν u else 0) :=
  Summable.of_nonneg_of_le
    (fun k => mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) (pow_nonneg hq0 k))
      (Finset.sum_nonneg fun u _ => by split_ifs <;> [exact hν u; exact le_rfl]))
    (fun k => by
      have hle : ∑ u : ZMod (p ^ (M + 1)),
            (if (((twoUnit hp hp_odd (M + 2))⁻¹ ^ (k + 1) * oneAddPMulUnit hp M u :
                (ZMod (p ^ (M + 2)))ˣ).val) = z then ν u else 0) ≤ ∑ u, ν u :=
        Finset.sum_le_sum fun u _ => by split_ifs <;> [exact le_rfl; exact hν u]
      rw [hsum] at hle
      simpa using mul_le_mul_of_nonneg_left hle (mul_nonneg (sub_nonneg.mpr hq1.le) (pow_nonneg hq0 k)))
    (summable_geom_step hq0 hq1)

lemma syracuseNuBase_summable {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (z : ZMod (p ^ 1)) :
    Summable (fun k : ℕ =>
      if ((twoUnit hp hp_odd 1)⁻¹ ^ (k + 1) : (ZMod (p ^ 1))ˣ).val = z
      then (1 - q) * q ^ k else 0) :=
  Summable.of_nonneg_of_le
    (fun k => by split_ifs <;> [exact mul_nonneg (sub_nonneg.mpr hq1.le) (pow_nonneg hq0 k); exact le_rfl])
    (fun k => by split_ifs <;> [exact le_rfl; exact mul_nonneg (sub_nonneg.mpr hq1.le) (pow_nonneg hq0 k)])
    (summable_geom_step hq0 hq1)

private lemma sum_push_indicator {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (π : β → γ) (f : α → β) (ν : α → ℝ) (h : γ) :
    ∑ z : β, (if π z = h then ∑ u : α, (if f u = z then ν u else 0) else 0) =
      ∑ u : α, if π (f u) = h then ν u else 0 := by
  have hr : ∀ z : β, (if π z = h then ∑ u : α, (if f u = z then ν u else 0) else 0) =
      ∑ u : α, if π z = h ∧ f u = z then ν u else 0 := fun z => by split_ifs with hz <;> simp [hz]
  simp_rw [hr]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single (f u)]
  · simp
  · intro z _ hne; exact ite_eq_right fun hc => hne hc.2.symm
  · intro habs; exact absurd (Finset.mem_univ _) habs

private lemma sum_ite_tsum_eq {β : Type*} [Fintype β] (P : β → Prop) [DecidablePred P]
    (t : β → ℕ → ℝ) (hs : ∀ z : β, Summable (t z)) :
    ∑ z : β, (if P z then ∑' k : ℕ, t z k else 0) =
      ∑' k : ℕ, ∑ z : β, if P z then t z k else 0 := by
  have h1 : ∑ z : β, (if P z then ∑' k : ℕ, t z k else 0) =
      ∑ z : β, ∑' k : ℕ, if P z then t z k else 0 :=
    Finset.sum_congr rfl fun z _ => by split_ifs <;> [rfl; exact tsum_zero.symm]
  rw [h1]
  exact (Summable.tsum_finsetSum fun z _ => by split_ifs <;> [exact hs z; exact summable_zero]).symm

lemma syracuseNu_props {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∀ M : ℕ,
      (∀ z : ZMod (p ^ (M + 1)), 0 ≤ syracuseNu hp hp_odd M q z) ∧
      (∀ z : ZMod (p ^ (M + 1)), ¬ IsUnit z → syracuseNu hp hp_odd M q z = 0) ∧
      (∑ z : ZMod (p ^ (M + 1)), syracuseNu hp hp_odd M q z = 1) := by
  intro M; induction M with
  | zero =>
    refine ⟨fun z => tsum_nonneg fun k => by
        split_ifs <;> [exact mul_nonneg (sub_nonneg.mpr hq1.le) (pow_nonneg hq0 k); exact le_rfl],
      fun z hz => by
        unfold syracuseNu syracuseNuBase
        refine (tsum_congr fun k => ?_).trans tsum_zero
        exact ite_eq_right fun heq => hz (by rw [← heq]; exact Units.isUnit _),
      ?_⟩
    unfold syracuseNu syracuseNuBase
    rw [← Summable.tsum_finsetSum fun z _ => syracuseNuBase_summable hp hp_odd hq0 hq1 z]
    simp_rw [show ∀ k : ℕ,
        ∑ z : ZMod (p ^ 1), (if ((twoUnit hp hp_odd 1)⁻¹ ^ (k + 1) : (ZMod (p ^ 1))ˣ).val = z
          then (1 - q) * q ^ k else 0) = (1 - q) * q ^ k from fun _ => by simp]
    exact tsum_geom_step hq0 hq1
  | succ M ih =>
    obtain ⟨hnn, _, hsum⟩ := ih
    refine ⟨fun z => tsum_nonneg fun k =>
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) (pow_nonneg hq0 k))
          (Finset.sum_nonneg fun u _ => by split_ifs <;> [exact hnn u; exact le_rfl]),
      fun z hz => by
        unfold syracuseNu syracuseNuStep
        refine (tsum_congr fun k => ?_).trans tsum_zero
        rw [Finset.sum_eq_zero fun u _ =>
          ite_eq_right fun heq => hz (by rw [← heq]; exact Units.isUnit _), mul_zero],
      ?_⟩
    unfold syracuseNu syracuseNuStep
    rw [← Summable.tsum_finsetSum fun z _ =>
      syracuseNuStep_summable hp hp_odd hq0 hq1 M _ hnn hsum z]
    simp_rw [show ∀ k : ℕ,
        ∑ z : ZMod (p ^ (M + 2)), (1 - q) * q ^ k * ∑ u : ZMod (p ^ (M + 1)),
          (if (((twoUnit hp hp_odd (M + 2))⁻¹ ^ (k + 1) * oneAddPMulUnit hp M u :
              (ZMod (p ^ (M + 2)))ˣ).val) = z then syracuseNu hp hp_odd M q u else 0) =
          (1 - q) * q ^ k from fun k => by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [show ∀ u : ZMod (p ^ (M + 1)), ∑ z : ZMod (p ^ (M + 2)),
            (if (((twoUnit hp hp_odd (M + 2))⁻¹ ^ (k + 1) * oneAddPMulUnit hp M u :
                (ZMod (p ^ (M + 2)))ˣ).val) = z then syracuseNu hp hp_odd M q u else 0) =
            syracuseNu hp hp_odd M q u from fun _ => by simp]
        rw [hsum, mul_one]]
    exact tsum_geom_step hq0 hq1

lemma syracuseNu_nonneg {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (M : ℕ) (z : ZMod (p ^ (M + 1))) :
    0 ≤ syracuseNu hp hp_odd M q z := (syracuseNu_props hp hp_odd hq0 hq1 M).1 z

lemma syracuseNu_eq_zero_of_not_isUnit {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (M : ℕ) {z : ZMod (p ^ (M + 1))} (hz : ¬ IsUnit z) :
    syracuseNu hp hp_odd M q z = 0 := (syracuseNu_props hp hp_odd hq0 hq1 M).2.1 z hz

lemma syracuseNu_sum_eq_one {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (M : ℕ) :
    ∑ z : ZMod (p ^ (M + 1)), syracuseNu hp hp_odd M q z = 1 :=
  (syracuseNu_props hp hp_odd hq0 hq1 M).2.2

lemma syracuseNuU_sum_eq_one {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (M : ℕ) :
    ∑ u : (ZMod (p ^ (M + 1)))ˣ, syracuseNuU hp hp_odd M q u = 1 := by
  rw [← syracuseNu_sum_eq_one hp hp_odd hq0 hq1 M]
  calc ∑ u : (ZMod (p ^ (M + 1)))ˣ, syracuseNuU hp hp_odd M q u
      = ∑ z ∈ Finset.univ.filter (fun z : ZMod (p ^ (M + 1)) => IsUnit z),
          syracuseNu hp hp_odd M q z :=
        Finset.sum_nbij (fun u : (ZMod (p ^ (M + 1)))ˣ => (u : ZMod (p ^ (M + 1))))
          (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩)
          (fun _ _ _ _ h => Units.ext h)
          (fun z hz => ⟨((Finset.mem_filter.mp hz).2).unit, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩)
          (fun _ _ => rfl)
    _ = ∑ z : ZMod (p ^ (M + 1)), syracuseNu hp hp_odd M q z := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : IsUnit z <;>
          simp [hz, syracuseNu_eq_zero_of_not_isUnit hp hp_odd hq0 hq1 M]

/-- **Exact `p`-adic Projectivity:** pushing `ν_{M+2}` down to `ZMod (p^{M+1})` recovers `ν_{M+1}`. -/
theorem syracuseNu_projective {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∀ (M : ℕ) (h : ZMod (p ^ (M + 1))),
      addPushR (modProj p (M + 2) (M + 1) (by omega)).toAddMonoidHom
        (syracuseNu hp hp_odd (M + 1) q) h = syracuseNu hp hp_odd M q h := by
  intro M
  induction M with
  | zero =>
    intro h
    let π := modProj p 2 1 (by omega)
    change ∑ z : ZMod (p ^ 2), (if π z = h then ∑' k : ℕ, (1 - q) * q ^ k *
      ∑ u : ZMod (p ^ 1),
        (if (((twoUnit hp hp_odd 2)⁻¹ ^ (k + 1) * oneAddPMulUnit hp 0 u : (ZMod (p ^ 2))ˣ).val) = z
        then syracuseNu hp hp_odd 0 q u else 0) else 0) =
      ∑' k : ℕ, if ((twoUnit hp hp_odd 1)⁻¹ ^ (k + 1) : (ZMod (p ^ 1))ˣ).val = h
        then (1 - q) * q ^ k else 0
    rw [sum_ite_tsum_eq (fun z => π z = h) _ (syracuseNuStep_summable hp hp_odd hq0 hq1 0 _
      (syracuseNu_nonneg hp hp_odd hq0 hq1 0) (syracuseNu_sum_eq_one hp hp_odd hq0 hq1 0))]
    refine tsum_congr fun k => ?_
    let f : ZMod (p ^ 1) → ZMod (p ^ 2) := fun u =>
      ((twoUnit hp hp_odd 2)⁻¹ ^ (k + 1) * oneAddPMulUnit hp 0 u : (ZMod (p ^ 2))ˣ).val
    rw [show ∑ z : ZMod (p ^ 2), (if π z = h then (1 - q) * q ^ k *
          ∑ u : ZMod (p ^ 1), (if f u = z then syracuseNu hp hp_odd 0 q u else 0) else 0) =
        (1 - q) * q ^ k * ∑ z : ZMod (p ^ 2), (if π z = h then
          ∑ u : ZMod (p ^ 1), (if f u = z then syracuseNu hp hp_odd 0 q u else 0) else 0) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp]
    rw [sum_push_indicator π f _ h]
    have hmap : ∀ u : ZMod (p ^ 1), π (f u) =
        ((twoUnit hp hp_odd 1)⁻¹ ^ (k + 1) : (ZMod (p ^ 1))ˣ).val := fun u =>
      congrArg Units.val (show unitModProj p 2 1 (by omega)
          ((twoUnit hp hp_odd 2)⁻¹ ^ (k + 1) * oneAddPMulUnit hp 0 u) =
          (twoUnit hp hp_odd 1)⁻¹ ^ (k + 1) by
        rw [map_mul, map_pow, map_inv, unitModProj_twoUnit hp hp_odd (by omega),
            unitModProj_oneAddPMulUnit_base hp 0 u, mul_one])
    simp_rw [hmap]
    split_ifs <;> simp [syracuseNu_sum_eq_one hp hp_odd hq0 hq1 0]
  | succ M ih =>
    intro h
    let π := modProj p (M + 3) (M + 2) (by omega)
    let π' := modProj p (M + 2) (M + 1) (by omega)
    change ∑ z : ZMod (p ^ (M + 3)), (if π z = h then ∑' k : ℕ, (1 - q) * q ^ k *
      ∑ u : ZMod (p ^ (M + 2)),
        (if (((twoUnit hp hp_odd (M + 3))⁻¹ ^ (k + 1) * oneAddPMulUnit hp (M + 1) u :
            (ZMod (p ^ (M + 3)))ˣ).val) = z
        then syracuseNu hp hp_odd (M + 1) q u else 0) else 0) =
      ∑' k : ℕ, (1 - q) * q ^ k * ∑ v : ZMod (p ^ (M + 1)),
        (if (((twoUnit hp hp_odd (M + 2))⁻¹ ^ (k + 1) * oneAddPMulUnit hp M v :
            (ZMod (p ^ (M + 2)))ˣ).val) = h then syracuseNu hp hp_odd M q v else 0)
    rw [sum_ite_tsum_eq (fun z => π z = h) _ (syracuseNuStep_summable hp hp_odd hq0 hq1 (M + 1) _
      (syracuseNu_nonneg hp hp_odd hq0 hq1 (M + 1)) (syracuseNu_sum_eq_one hp hp_odd hq0 hq1 (M + 1)))]
    refine tsum_congr fun k => ?_
    let f : ZMod (p ^ (M + 2)) → ZMod (p ^ (M + 3)) := fun u =>
      ((twoUnit hp hp_odd (M + 3))⁻¹ ^ (k + 1) * oneAddPMulUnit hp (M + 1) u : (ZMod (p ^ (M + 3)))ˣ).val
    let g : ZMod (p ^ (M + 1)) → ZMod (p ^ (M + 2)) := fun v =>
      ((twoUnit hp hp_odd (M + 2))⁻¹ ^ (k + 1) * oneAddPMulUnit hp M v : (ZMod (p ^ (M + 2)))ˣ).val
    rw [show ∑ z : ZMod (p ^ (M + 3)), (if π z = h then (1 - q) * q ^ k *
          ∑ u : ZMod (p ^ (M + 2)), (if f u = z then syracuseNu hp hp_odd (M + 1) q u else 0) else 0) =
        (1 - q) * q ^ k * ∑ z : ZMod (p ^ (M + 3)), (if π z = h then
          ∑ u : ZMod (p ^ (M + 2)), (if f u = z then syracuseNu hp hp_odd (M + 1) q u else 0) else 0) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp]
    rw [sum_push_indicator π f _ h]; congr 1
    have hmap : ∀ u : ZMod (p ^ (M + 2)), π (f u) = g (π' u) := fun u =>
      congrArg Units.val (show unitModProj p (M + 3) (M + 2) (by omega)
          ((twoUnit hp hp_odd (M + 3))⁻¹ ^ (k + 1) * oneAddPMulUnit hp (M + 1) u) =
          (twoUnit hp hp_odd (M + 2))⁻¹ ^ (k + 1) * oneAddPMulUnit hp M (π' u) by
        rw [map_mul, map_pow, map_inv, unitModProj_twoUnit hp hp_odd (by omega),
            unitModProj_oneAddPMulUnit_step hp M u])
    simp_rw [hmap]; symm
    rw [show ∑ v : ZMod (p ^ (M + 1)), (if g v = h then syracuseNu hp hp_odd M q v else 0) =
        ∑ v : ZMod (p ^ (M + 1)), (if g v = h then
          ∑ u : ZMod (p ^ (M + 2)), (if π' u = v then syracuseNu hp hp_odd (M + 1) q u else 0) else 0) from
      Finset.sum_congr rfl fun v _ => by rw [← ih v]; rfl]
    exact sum_push_indicator g π' _ h

/-- Pushing `syracuseNu` from any level `M + 1` down to `ZMod (p ^ 1)` recovers `syracuseNuBase`. -/
theorem syracuseNu_proj_to_base {p : ℕ} [NeZero p] (hp : p.Prime) (hp_odd : p ≠ 2) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∀ (M : ℕ) (h : ZMod (p ^ 1)),
      addPushR (modProj p (M + 1) 1 (by omega)).toAddMonoidHom
        (syracuseNu hp hp_odd M q) h = syracuseNu hp hp_odd 0 q h := by
  intro M
  induction M with
  | zero =>
    intro h
    unfold addPushR
    have hid : ∀ g : ZMod (p ^ 1), (modProj p 1 1 (by omega)).toAddMonoidHom g = g := fun g => by
      change (ZMod.castHom (dvd_refl _) (ZMod (p ^ 1))) g = g; simp
    simp_rw [hid]; simp
  | succ M ih =>
    intro h
    let π₁ := modProj p (M + 2) 1 (by omega)
    let π₂ := modProj p (M + 2) (M + 1) (by omega)
    let π₃ := modProj p (M + 1) 1 (by omega)
    have hcomp : ∀ g : ZMod (p ^ (M + 2)), π₃ (π₂ g) = π₁ g := fun g => by
      simp only [π₁, π₂, π₃, modProj]; rw [← RingHom.comp_apply, ZMod.castHom_comp]
    have hstep := sum_push_indicator π₃ π₂ (syracuseNu hp hp_odd (M + 1) q) h
    simp_rw [hcomp] at hstep
    rw [show addPushR π₁.toAddMonoidHom (syracuseNu hp hp_odd (M + 1) q) h =
        ∑ v : ZMod (p ^ (M + 1)), if π₃ v = h then
          addPushR π₂.toAddMonoidHom (syracuseNu hp hp_odd (M + 1) q) v else 0 from hstep.symm]
    have hproj : ∀ v : ZMod (p ^ (M + 1)),
        addPushR π₂.toAddMonoidHom (syracuseNu hp hp_odd (M + 1) q) v =
          syracuseNu hp hp_odd M q v := syracuseNu_projective hp hp_odd hq0 hq1 M
    simp_rw [hproj]
    exact ih h


end

end CollatzAnalytic.KrasikovSelfConvProjectionAndCharFactorisationMeasure

-- APAF Bioinformatics | KrasikovSelfConvProjectionAndCharFactorisationMeasure.lean | Approved | 2026-12-27
