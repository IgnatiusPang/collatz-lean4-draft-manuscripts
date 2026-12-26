/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.GeneralBaseSingleExpOpBase

/-!
# General-Base Disjoint Forests, Spines, Pillai Locks, & `(p, b)` Kirchhoff Operators

Continues `CollatzAnalytic.GeneralBaseDisjointForestAndKirchhoffBase` atop
`GeneralBaseSingleExpOpBase` (keeping all public declarations, namespaces, and types unchanged):
proves `genBaseSingleExpOp_isDigitErasureFamily`, `digitChar_genBaseSingleExpOp`,
`genBaseTruncKirchhoffOp` eigenvalue formulas, dead-coset order dichotomy, base-flip witnesses,
and the general-base Kakutani corner threshold equivalence.
-/

namespace CollatzAnalytic.GeneralBaseDisjointForestAndKirchhoffBase

open scoped BigOperators
open CollatzAnalytic.ProjectiveDigitErasureAlgebraBase

/-- General-base single-exponent operator belongs to the abstract projective digit-erasure algebra. -/
theorem genBaseSingleExpOp_isDigitErasureFamily {p b : ℕ} (hp : Nat.Prime p)
    (hbp : Nat.Coprime b p) (c : ℤ) (a : ℕ) :
    IsDigitErasureFamily (coprimeTowerProj p) p (genBaseSingleExpOp p hp b c a) where
  map_add := fun r f g y => by
    unfold genBaseSingleExpOp; dsimp only
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : ((b : ℤ) ^ a * ((y.1.val : ℤ) + (j : ℤ) * (p : ℤ) ^ (r + 1)) - c) % (p : ℤ) = 0 ∧
        ((((b : ℤ) ^ a * ((y.1.val : ℤ) + (j : ℤ) * (p : ℤ) ^ (r + 1)) - c) / (p : ℤ)).emod
          ((p : ℤ) ^ (r + 1))).toNat % p ≠ 0
    · rw [dif_pos h, dif_pos h, dif_pos h]
    · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
  map_smul := fun r α f y => by
    unfold genBaseSingleExpOp; dsimp only
    rw [← mul_assoc, mul_comm α, mul_assoc]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : ((b : ℤ) ^ a * ((y.1.val : ℤ) + (j : ℤ) * (p : ℤ) ^ (r + 1)) - c) % (p : ℤ) = 0 ∧
        ((((b : ℤ) ^ a * ((y.1.val : ℤ) + (j : ℤ) * (p : ℤ) ^ (r + 1)) - c) / (p : ℤ)).emod
          ((p : ℤ) ^ (r + 1))).toNat % p ≠ 0
    · rw [dif_pos h, dif_pos h]
    · rw [dif_neg h, dif_neg h, mul_zero]
  base_rank_one := fun f y => by
    have : Fact (Nat.Prime p) := ⟨hp⟩
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.pos.ne'
    have hpm1 : ((p - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hp.one_lt).ne'
    by_cases hdiv : ((b : ℤ) ^ a * (y.1.val : ℤ) - c) % (p : ℤ) = 0
    · rw [genBaseSingleExpOp_zero_eval_of_mod_zero hp hbp c a f y hdiv,
        genBaseSingleExpOp_zero_one_of_mod_zero hp hbp c a y hdiv]
      unfold towerMean
      rw [card_coprimeTower p hp 0]
      simp only [pow_zero, mul_one]
      field_simp [hpR, hpm1]
    · rw [genBaseSingleExpOp_zero_of_mod_ne hp c a f y hdiv,
        genBaseSingleExpOp_zero_of_mod_ne hp c a (fun _ => 1) y hdiv, zero_mul]
  top_digit_blind := fun r f y => by
    haveI : Fact (Nat.Prime p) := ⟨hp⟩
    rw [genBaseSingleExpOp_succ_eq_fibreAvg hp hbp c a r f y,
      genBaseSingleExpOp_succ_eq_fibreAvg hp hbp c a r
        (fun z => fibreAvg (coprimeTowerProj p) p r f (coprimeTowerProj p r z)) y]
    split_ifs with h
    · exact (fibreAvg_pullback (coprimeTowerProj p) p (coprimeTower_fiber_card hp) r _ _).symm
    · rfl
  intertwine := fun r f y => by
    haveI : Fact (Nat.Prime p) := ⟨hp⟩
    have hbij : ∑ x ∈ Finset.univ.filter (fun z : CoprimeTower p (r + 1) => coprimeTowerProj p r z = y),
        genBaseSingleExpOp p hp b c a (r + 1) f x =
        ∑ j ∈ Finset.range p,
          let num : ℤ := (b : ℤ) ^ a * ((y.1.val : ℤ) + (j : ℤ) * (p : ℤ) ^ (r + 1)) - c
          if h : num % (p : ℤ) = 0 ∧ ((num / (p : ℤ)).emod ((p : ℤ) ^ (r + 1))).toNat % p ≠ 0 then
            fibreAvg (coprimeTowerProj p) p r f (mkCoprimeTower p hp r (num / (p : ℤ)) h.2)
          else 0 := by
      refine (Finset.sum_bij (s := Finset.range p)
        (t := Finset.univ.filter (fun z : CoprimeTower p (r + 1) => coprimeTowerProj p r z = y))
        (fun j hj => (⟨⟨y.1.val + j * p ^ (r + 1), by
            have h1 : y.1.val < p ^ (r + 1) := y.1.isLt
            have h2 : j < p := Finset.mem_range.mp hj
            have hp_pow : p ^ (r + 1 + 1) = p ^ (r + 1) * p := Nat.pow_succ p (r + 1)
            nlinarith⟩, by
          rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd (dvd_pow_self p (Nat.succ_ne_zero r)),
            mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod]; exact y.2⟩ : CoprimeTower p (r + 1)))
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (Fin.ext (by
          change (y.1.val + j * p ^ (r + 1)) % p ^ (r + 1) = y.1.val
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.1.isLt]))⟩)
        (fun j1 _ j2 _ heq => by
          have hv : y.1.val + j1 * p ^ (r + 1) = y.1.val + j2 * p ^ (r + 1) :=
            congrArg (fun z : CoprimeTower p (r + 1) => z.1.val) heq
          have hsub : j1 * p ^ (r + 1) = j2 * p ^ (r + 1) := Nat.add_left_cancel hv
          exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hsub)
        (fun x hx => by
          have hmod : x.1.val % p ^ (r + 1) = y.1.val :=
            congrArg (fun z : CoprimeTower p r => z.1.val) (Finset.mem_filter.mp hx).2
          have hlt : x.1.val / p ^ (r + 1) < p := by
            rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)]
            have hxlt : x.1.val < p ^ (r + 1 + 1) := x.1.isLt
            have hp_pow : p ^ (r + 1 + 1) = p * p ^ (r + 1) := by rw [Nat.pow_succ, mul_comm]
            omega
          refine ⟨x.1.val / p ^ (r + 1), Finset.mem_range.mpr hlt, Subtype.ext (Fin.ext ?_)⟩
          dsimp only; rw [← hmod, mul_comm, Nat.mod_add_div])
        (fun j _ => by
          change (let num : ℤ := (b : ℤ) ^ a * ((y.1.val : ℤ) + (j : ℤ) * (p : ℤ) ^ (r + 1)) - c
            if h : num % (p : ℤ) = 0 ∧ ((num / (p : ℤ)).emod ((p : ℤ) ^ (r + 1))).toNat % p ≠ 0 then
              fibreAvg (coprimeTowerProj p) p r f (mkCoprimeTower p hp r (num / (p : ℤ)) h.2)
            else 0) =
            genBaseSingleExpOp p hp b c a (r + 1) f ⟨⟨y.1.val + j * p ^ (r + 1), _⟩, _⟩
          rw [genBaseSingleExpOp_succ_eq_fibreAvg hp hbp c a r f]
          push_cast; rfl)).symm
    change (1 / (p : ℝ)) *
        ∑ x ∈ Finset.univ.filter (fun z : CoprimeTower p (r + 1) => coprimeTowerProj p r z = y),
          genBaseSingleExpOp p hp b c a (r + 1) f x =
      genBaseSingleExpOp p hp b c a r (fibreAvg (coprimeTowerProj p) p r f) y
    rw [hbij]; rfl

/-- Character of `genBaseSingleExpOp` equals `1 / p`. -/
theorem digitChar_genBaseSingleExpOp {p b : ℕ} (hp : Nat.Prime p) (hbp : Nat.Coprime b p)
    {c : ℤ} (hc : c % (p : ℤ) ≠ 0) (a : ℕ) :
    digitChar (genBaseSingleExpOp p hp b c a) = 1 / (p : ℝ) := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hpm1 : ((p - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hp.one_lt).ne'
  have hba_unit : IsUnit ((b : ZMod p) ^ a) := ((ZMod.isUnit_iff_coprime b p).mpr hbp).pow a
  let y0Z : ZMod p := ((b : ZMod p) ^ a)⁻¹ * (c : ZMod p)
  have hy0_ne : y0Z.val % p ≠ 0 := by
    rw [Nat.mod_eq_of_lt (ZMod.val_lt y0Z)]
    intro hv0
    have hz0 : y0Z = 0 := by simpa [ZMod.natCast_zmod_val] using congrArg (Nat.cast (R := ZMod p)) hv0
    have hc0 : (c : ZMod p) = 0 := by
      have := congrArg (fun z => ((b : ZMod p) ^ a) * z) hz0
      dsimp only [y0Z] at this
      rw [← mul_assoc, ZMod.mul_inv_of_unit _ hba_unit, one_mul, mul_zero] at this
      exact this
    exact hc (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hc0))
  let y0 : CoprimeTower p 0 := ⟨⟨y0Z.val, by simpa [pow_one] using ZMod.val_lt y0Z⟩, hy0_ne⟩
  have hval_at : ∀ y : CoprimeTower p 0,
      genBaseSingleExpOp p hp b c a 0 (fun _ => 1) y =
        if y = y0 then ((p - 1 : ℕ) : ℝ) / (p : ℝ) else 0 := fun y => by
    have hiff : ((b : ℤ) ^ a * (y.1.val : ℤ) - c) % (p : ℤ) = 0 ↔ y = y0 := by
      constructor
      · intro h0
        have hz : ((b : ZMod p) ^ a) * (y.1.val : ZMod p) = (c : ZMod p) :=
          sub_eq_zero.mp (by
            have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.dvd_of_emod_eq_zero h0)
            push_cast at this; exact this)
        have hyz : (y.1.val : ZMod p) = y0Z := by
          dsimp only [y0Z]
          rw [← hz, ← mul_assoc, ZMod.inv_mul_of_unit _ hba_unit, one_mul]
        apply Subtype.ext; apply Fin.ext
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (by simpa [pow_one] using y.1.isLt)] using congrArg ZMod.val hyz
      · rintro rfl
        have hz : (((b : ℤ) ^ a * (y0Z.val : ℤ) - c : ℤ) : ZMod p) = 0 := by
          push_cast; rw [ZMod.natCast_zmod_val]; dsimp only [y0Z]
          rw [← mul_assoc, ZMod.mul_inv_of_unit _ hba_unit, one_mul, sub_self]
        exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz)
    have hbr := (genBaseSingleExpOp_isDigitErasureFamily hp hbp c a).base_rank_one
    by_cases heq : y = y0
    · simp only [heq, ↓reduceIte]
      have h0 : ((b : ℤ) ^ a * (y0.1.val : ℤ) - c) % (p : ℤ) = 0 := by
        have hz : (((b : ℤ) ^ a * (y0Z.val : ℤ) - c : ℤ) : ZMod p) = 0 := by
          push_cast; rw [ZMod.natCast_zmod_val]; dsimp only [y0Z]
          rw [← mul_assoc, ZMod.mul_inv_of_unit _ hba_unit, one_mul, sub_self]
        exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz)
      exact genBaseSingleExpOp_zero_one_of_mod_zero hp hbp c a y0 h0
    · simp only [heq, ↓reduceIte]
      exact genBaseSingleExpOp_zero_of_mod_ne hp c a (fun _ => 1) y (mt hiff.mp heq)
  unfold digitChar towerMean
  simp_rw [hval_at]
  rw [Finset.sum_ite_eq' Finset.univ y0, ite_eq_left (Finset.mem_univ _),
    card_coprimeTower p hp 0]
  simp only [pow_zero, mul_one]
  field_simp [hpR, hpm1]

/-- General-base truncated `0^A`-free Kirchhoff operator `K_{p, b, r}^{(c, A)}(s)`. -/
noncomputable def genBaseTruncKirchhoffOp (p : ℕ) (hp : Nat.Prime p) (b : ℕ) (c : ℤ)
    (s : ℝ) (A r : ℕ) (f : CoprimeTower p r → ℝ) (y : CoprimeTower p r) : ℝ :=
  ∑ a ∈ Finset.Icc 1 A, ((p : ℝ) ^ s * (b : ℝ) ^ (-(s * (a : ℝ)))) *
    genBaseSingleExpOp p hp b c a r f y

/-- Exact general-base eigenvalue `λ_{p, b}^{(A)}(s) = p^(s - 1) * (1 - b^(-s * A)) / (b^s - 1)`. -/
noncomputable def genBaseTruncEigenval (p b A : ℕ) (s : ℝ) : ℝ :=
  (p : ℝ) ^ (s - 1) * (1 - (b : ℝ) ^ (-(s * (A : ℝ)))) / ((b : ℝ) ^ s - 1)

theorem genBaseTruncKirchhoffOp_isDigitErasureFamily {p b : ℕ} (hp : Nat.Prime p)
    (hbp : Nat.Coprime b p) (c : ℤ) (s : ℝ) (A : ℕ) :
    haveI : Fact (Nat.Prime p) := ⟨hp⟩
    IsDigitErasureFamily (coprimeTowerProj p) p (genBaseTruncKirchhoffOp p hp b c s A) :=
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  IsDigitErasureFamily.finset_sum (coprimeTowerProj p) p (Finset.Icc 1 A)
    (fun a _ => (genBaseSingleExpOp_isDigitErasureFamily hp hbp c a).smul _ _ _)

theorem digitChar_genBaseTruncKirchhoffOp {p b : ℕ} (hp : Nat.Prime p) (hb : 2 ≤ b)
    (hbp : Nat.Coprime b p) {c : ℤ} (hc : c % (p : ℤ) ≠ 0) {s : ℝ} (hs : 0 < s) (A : ℕ) :
    haveI : Fact (Nat.Prime p) := ⟨hp⟩
    digitChar (genBaseTruncKirchhoffOp p hp b c s A) = genBaseTruncEigenval p b A s := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb_gt1 : (1 : ℝ) < (b : ℝ) ^ s :=
    Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < b)) hs
  set q : ℝ := (b : ℝ) ^ (-s)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hb_pos (-s)
  have hq_inv : q = ((b : ℝ) ^ s)⁻¹ := Real.rpow_neg hb_pos.le s
  have hq_lt1 : q < 1 := by
    rw [hq_inv]; exact inv_lt_one_of_one_lt₀ hb_gt1
  have hq_ne1 : q ≠ 1 := ne_of_lt hq_lt1
  have hgeom : ∑ a ∈ Finset.Icc 1 A, q ^ a = q * (1 - q ^ A) / (1 - q) := by
    have hshift : ∑ a ∈ Finset.Icc 1 A, q ^ a = ∑ k ∈ Finset.range A, q * q ^ k := by
      have hico : Finset.Icc 1 A = Finset.Ico 1 (A + 1) := rfl
      rw [hico]
      refine Finset.sum_bij (fun a _ => a - 1)
        (fun a ha => by have := Finset.mem_Ico.mp ha; exact Finset.mem_range.mpr (by omega))
        (fun a1 ha1 a2 ha2 h => by
          have := Finset.mem_Ico.mp ha1; have := Finset.mem_Ico.mp ha2; omega)
        (fun k hk => ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
        (fun a ha => by
          have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha).1
          rw [← pow_succ', Nat.sub_add_cancel ha1])
    rw [hshift, ← Finset.mul_sum, geom_sum_eq hq_ne1]
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq_ne1.symm
    have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq_ne1
    field_simp [h1q, hq1]; ring
  have hchar : digitChar (genBaseTruncKirchhoffOp p hp b c s A) =
      ((p : ℝ) ^ (s - 1)) * ∑ a ∈ Finset.Icc 1 A, q ^ a := by
    change digitChar (sumFamily (Finset.Icc 1 A)
      (fun a => smulFamily ((p : ℝ) ^ s * (b : ℝ) ^ (-(s * (a : ℝ))))
        (genBaseSingleExpOp p hp b c a))) = _
    rw [digitChar_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [digitChar_smul, digitChar_genBaseSingleExpOp hp hbp hc a]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp_pow : (p : ℝ) ^ (s - 1) = (p : ℝ) ^ s * (1 / (p : ℝ)) := by
      rw [Real.rpow_sub hp_pos, Real.rpow_one]; ring
    have hq_pow : q ^ a = (b : ℝ) ^ (-(s * (a : ℝ))) := by
      dsimp only [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le]; congr 1; ring
    rw [hp_pow, hq_pow]; ring
  rw [hchar, hgeom]
  have hq_inv : q = ((b : ℝ) ^ s)⁻¹ := Real.rpow_neg hb_pos.le s
  have hqA : q ^ A = (b : ℝ) ^ (-(s * (A : ℝ))) := by
    dsimp only [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le]; congr 1; ring
  rw [hqA, hq_inv]
  have hb_s_ne : (b : ℝ) ^ s ≠ 0 := by linarith
  have hsub_ne : (b : ℝ) ^ s - 1 ≠ 0 := by linarith
  unfold genBaseTruncEigenval
  field_simp [hb_s_ne, hsub_ne]

/-! ## 4. Dead-Coset Order Dichotomy & General-Base Kakutani Threshold -/

/-- Exact live support cardinality on `CoprimeTower p 0` equals `ord_p(b)` (for `A = ord_p(b)`). -/
theorem genBase_dead_coset_support_eq_order {p b : ℕ} (hp : Nat.Prime p) (hb : 2 ≤ b)
    (hbp : Nat.Coprime b p) {c : ℤ} (hc : c % (p : ℤ) ≠ 0) {s : ℝ} (hs : 0 < s) :
    let d := orderOf (ZMod.unitOfCoprime b hbp)
    (Finset.univ.filter (fun y : CoprimeTower p 0 =>
      0 < genBaseTruncKirchhoffOp p hp b c s d 0 (fun _ => 1) y)).card = d := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  intro d
  let u := ZMod.unitOfCoprime b hbp
  have hpos_wt : ∀ a : ℕ, 0 < (p : ℝ) ^ s * (b : ℝ) ^ (-(s * (a : ℝ))) := fun a =>
    mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) s)
      (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < b)) _)
  let φ : Fin d → CoprimeTower p 0 := fun k =>
    let yZ : ZMod p := ((u ^ (k.val + 1))⁻¹ : (ZMod p)ˣ) * (c : ZMod p)
    ⟨⟨yZ.val, by simpa [pow_one] using ZMod.val_lt yZ⟩, by
      rw [Nat.mod_eq_of_lt (ZMod.val_lt yZ)]
      intro h0
      have hz0 : yZ = 0 := by simpa [ZMod.natCast_zmod_val] using congrArg (Nat.cast (R := ZMod p)) h0
      have hc0 : (c : ZMod p) = 0 := by
        have := congrArg (fun z => ((u ^ (k.val + 1) : (ZMod p)ˣ) : ZMod p) * z) hz0
        dsimp only [yZ] at this
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_zero] at this
        exact this
      exact hc (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hc0))⟩
  have hsupp_eq : Finset.univ.filter (fun y : CoprimeTower p 0 =>
      0 < genBaseTruncKirchhoffOp p hp b c s d 0 (fun _ => 1) y) = Finset.univ.image φ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    have hpos_iff : 0 < genBaseTruncKirchhoffOp p hp b c s d 0 (fun _ => 1) y ↔
        ∃ a ∈ Finset.Icc 1 d, ((b : ZMod p) ^ a) * (y.1.val : ZMod p) = (c : ZMod p) := by
      have hterm_nn : ∀ a, 0 ≤ genBaseSingleExpOp p hp b c a 0 (fun _ => 1) y := fun a => by
        unfold genBaseSingleExpOp; dsimp only
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      constructor
      · intro hp'
        unfold genBaseTruncKirchhoffOp at hp'
        have hex : ∃ a ∈ Finset.Icc 1 d,
            0 < ((p : ℝ) ^ s * (b : ℝ) ^ (-(s * (a : ℝ)))) *
              genBaseSingleExpOp p hp b c a 0 (fun _ => 1) y := by
          by_contra hall; push Not at hall
          have hle := Finset.sum_nonpos hall
          linarith
        obtain ⟨a, ha, hpa⟩ := hex
        refine ⟨a, ha, ?_⟩
        by_contra hne
        have hnd : ((b : ℤ) ^ a * (y.1.val : ℤ) - c) % (p : ℤ) ≠ 0 := by
          intro h0
          have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.dvd_of_emod_eq_zero h0)
          push_cast at hz; exact hne (sub_eq_zero.mp hz)
        have hz0 : genBaseSingleExpOp p hp b c a 0 (fun _ => 1) y = 0 :=
          genBaseSingleExpOp_zero_of_mod_ne hp c a (fun _ => 1) y hnd
        rw [hz0, mul_zero] at hpa; linarith
      · rintro ⟨a, ha, hz⟩
        have h0 : ((b : ℤ) ^ a * (y.1.val : ℤ) - c) % (p : ℤ) = 0 := by
          have : (((b : ℤ) ^ a * (y.1.val : ℤ) - c : ℤ) : ZMod p) = 0 := by
            push_cast; rw [hz, sub_self]
          exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this)
        have hpos_a : 0 < genBaseSingleExpOp p hp b c a 0 (fun _ => 1) y := by
          rw [genBaseSingleExpOp_zero_one_of_mod_zero hp hbp c a y h0]
          exact div_pos (by exact_mod_cast Nat.sub_pos_of_lt hp.one_lt) (by exact_mod_cast hp.pos)
        unfold genBaseTruncKirchhoffOp
        exact lt_of_lt_of_le (mul_pos (hpos_wt a) hpos_a)
          (Finset.single_le_sum (fun a' _ => mul_nonneg (hpos_wt a').le (hterm_nn a')) ha)
    rw [hpos_iff]
    constructor
    · rintro ⟨a, ha, hz⟩
      have ha1 := (Finset.mem_Icc.mp ha).1
      have had := (Finset.mem_Icc.mp ha).2
      refine ⟨⟨a - 1, by omega⟩, ?_⟩
      apply Subtype.ext; apply Fin.ext
      dsimp only [φ]
      have hpow : ((u ^ a : (ZMod p)ˣ) : ZMod p) = (b : ZMod p) ^ a := by
        simp [u, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
      have hyz : (y.1.val : ZMod p) = ((u ^ (a - 1 + 1))⁻¹ : (ZMod p)ˣ) * (c : ZMod p) := by
        rw [Nat.sub_add_cancel ha1, ← hz, ← hpow, ← mul_assoc, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, one_mul]
      have := congrArg ZMod.val hyz
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (by simpa [pow_one] using y.1.isLt)] using this.symm
    · rintro ⟨k, rfl⟩
      refine ⟨k.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      dsimp only [φ]
      rw [ZMod.natCast_zmod_val]
      have hpow : ((u ^ (k.val + 1) : (ZMod p)ˣ) : ZMod p) = (b : ZMod p) ^ (k.val + 1) := by
        simp [u, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
      rw [← hpow, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have hinj : Function.Injective φ := by
    intro k1 k2 h
    have hv := congrArg (fun z => z.1.val) h
    dsimp only [φ] at hv
    have hz : (((u ^ (k1.val + 1))⁻¹ : (ZMod p)ˣ) : ZMod p) * (c : ZMod p) =
        (((u ^ (k2.val + 1))⁻¹ : (ZMod p)ˣ) : ZMod p) * (c : ZMod p) := by
      simpa [ZMod.val_natCast] using congrArg (Nat.cast (R := ZMod p)) hv
    have hc_unit : IsUnit (c : ZMod p) := by
      rw [isUnit_iff_ne_zero]; intro h0
      exact hc (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0))
    have hu_eq : (u ^ (k1.val + 1))⁻¹ = (u ^ (k2.val + 1))⁻¹ :=
      Units.ext (hc_unit.mul_right_cancel hz)
    have hp_eq : u ^ (k1.val + 1) = u ^ (k2.val + 1) := inv_injective hu_eq
    have hmod : (k1.val + 1) ≡ (k2.val + 1) [MOD d] :=
      (pow_eq_pow_iff_modEq.mp hp_eq)
    have hk_mod : k1.val ≡ k2.val [MOD d] := Nat.ModEq.add_right_cancel' 1 hmod
    exact Fin.ext (by
      change k1.val % d = k2.val % d at hk_mod
      rwa [Nat.mod_eq_of_lt k1.isLt, Nat.mod_eq_of_lt k2.isLt] at hk_mod)
  rw [hsupp_eq, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- Concrete dead-coset base-flip witnesses: `p = 7` (`ord 2 = 3` vs `ord 3 = 6`) and
`p = 11` (`ord 2 = 10` vs `ord 3 = 5`). -/
theorem genBase_base_flip_witnesses :
    orderOf (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 7)) = 3 ∧
      orderOf (ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 7)) = 6 ∧
      orderOf (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 11)) = 10 ∧
      orderOf (ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 11)) = 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact orderOf_eq_of_pow_and_pow_div_prime (by decide) (fun q hq hqd => by
      have : q = 3 := by
        have hle := Nat.le_of_dvd (by decide) hqd
        have hge := hq.two_le
        interval_cases q <;> first | rfl | exact absurd hqd (by decide)
      subst this; decide)
  · exact orderOf_eq_of_pow_and_pow_div_prime (by decide) (fun q hq hqd => by
      have hcases : q = 2 ∨ q = 3 := by
        have := Nat.le_of_dvd (by decide) hqd
        have := hq.two_le
        have hnd : ¬ q = 4 := fun h => by subst h; exact absurd hq (by decide)
        have hnd5 : ¬ q = 5 := fun h => by subst h; exact absurd hqd (by decide)
        have hnd6 : ¬ q = 6 := fun h => by subst h; exact absurd hq (by decide)
        omega
      rcases hcases with rfl | rfl <;> decide)
  · exact orderOf_eq_of_pow_and_pow_div_prime (by decide) (fun q hq hqd => by
      have hcases : q = 2 ∨ q = 5 := by
        have := Nat.le_of_dvd (by decide) hqd
        have := hq.two_le
        interval_cases q <;> first | (left; rfl) | (right; rfl) | exact absurd hq (by decide) | exact absurd hqd (by decide)
      rcases hcases with rfl | rfl <;> decide)
  · exact orderOf_eq_of_pow_and_pow_div_prime (by decide) (fun q hq hqd => by
      have : q = 5 := by
        have hle := Nat.le_of_dvd (by decide) hqd
        have hge := hq.two_le
        interval_cases q <;> first | rfl | exact absurd hqd (by decide)
      subst this; decide)

/-- General-base Kakutani corner threshold equivalence:
`1 < p * (1 - b^(-s)) ↔ log(p / (p - 1)) / log b < s`. -/
theorem genBase_kakutani_threshold_iff {p b : ℕ} (hp : 2 ≤ p) (hb : 2 ≤ b) (s : ℝ) :
    1 < (p : ℝ) * (1 - (b : ℝ) ^ (-s)) ↔
      Real.log ((p : ℝ) / ((p : ℝ) - 1)) / Real.log (b : ℝ) < s := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    linarith
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hlogb_pos : 0 < Real.log (b : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hrat_pos : 0 < (p : ℝ) / ((p : ℝ) - 1) := div_pos hp_pos hpm1_pos
  have h1 : 1 < (p : ℝ) * (1 - (b : ℝ) ^ (-s)) ↔ (b : ℝ) ^ (-s) < ((p : ℝ) - 1) / (p : ℝ) := by
    constructor <;> intro h
    · rw [lt_div_iff₀ hp_pos]; linarith
    · rw [lt_div_iff₀ hp_pos] at h; linarith
  have h2 : (b : ℝ) ^ (-s) < ((p : ℝ) - 1) / (p : ℝ) ↔
      (p : ℝ) / ((p : ℝ) - 1) < (b : ℝ) ^ s := by
    rw [Real.rpow_neg hb_pos.le]
    have hinv : ((p : ℝ) - 1) / (p : ℝ) = ((p : ℝ) / ((p : ℝ) - 1))⁻¹ := by
      field_simp [hp_pos.ne', hpm1_pos.ne']
    rw [hinv]
    exact inv_lt_inv₀ (Real.rpow_pos_of_pos hb_pos s) hrat_pos
  have h3 : (p : ℝ) / ((p : ℝ) - 1) < (b : ℝ) ^ s ↔
      Real.log ((p : ℝ) / ((p : ℝ) - 1)) < s * Real.log (b : ℝ) := by
    rw [← Real.log_lt_log_iff hrat_pos (Real.rpow_pos_of_pos hb_pos s),
      Real.log_rpow hb_pos s]
  rw [h1, h2, h3, div_lt_iff₀ hlogb_pos]

end CollatzAnalytic.GeneralBaseDisjointForestAndKirchhoffBase

/- APAF Bioinformatics | GeneralBaseDisjointForestAndKirchhoffBase.lean | Approved | 2026-12-24 -/
