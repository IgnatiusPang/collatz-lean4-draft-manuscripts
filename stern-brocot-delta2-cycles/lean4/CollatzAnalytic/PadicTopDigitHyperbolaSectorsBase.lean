/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.PostAmenableFullSpaceAndLagEnergyBase
import CollatzAnalytic.PadicH1CosetTensorEliminationBase

/-!
# Top-Digit Hyperbola Sectors and Odd-Order Coset Fibre Vanishing (`SB-737` Module 1 of 4)

Unconditional finite-ring transfer-operator structure for all odd primes `p ≥ 3`,
all `c : ℤ` with `p ∤ c`, and all `m ≥ 2` (`collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`; zero `MeasureTheory`, zero `Padic`, zero legacy
`#613`/`#614`/`#689` hub imports, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`).
-/

namespace CollatzAnalytic.PadicTopDigitHyperbolaSectorsBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.PadicMellinFactorisationBase
open CollatzAnalytic.PadicMellinShiftAutocorrBase
open CollatzAnalytic.PadicH1CosetTensorEliminationBase

/-! ## 1. Additive Character mod `p`, Top-Digit Action, and Fibre Fourier Transform -/

/-- Standard additive character `e_p(a) = exp(2πi a.val / p)` on `ZMod p`. -/
def eModP (p : ℕ) [NeZero p] (a : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ))

lemma eModP_zero {p : ℕ} [NeZero p] : eModP p 0 = 1 := by simp [eModP]

lemma eModP_mul_eModP {p : ℕ} [NeZero p] (a b : ZMod p) : eModP p a * eModP p b = eModP p (a + b) := by
  unfold eModP; rw [← Complex.exp_add]
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hdiv : a.val + b.val = p * ((a.val + b.val) / p) + (a + b).val := by
    rw [ZMod.val_add]; exact (Nat.div_add_mod (a.val + b.val) p).symm
  have hcz : (a.val : ℂ) + (b.val : ℂ) - ((a + b).val : ℂ) = (((a.val + b.val) / p : ℕ) : ℂ) * (p : ℂ) := by
    have hz : ((a.val + b.val : ℕ) : ℂ) = (p : ℂ) * (((a.val + b.val) / p : ℕ) : ℂ) + ((a + b).val : ℂ) := by exact_mod_cast hdiv
    push_cast at hz; linear_combination hz
  rw [show 2 * Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ) + 2 * Real.pi * Complex.I * (b.val : ℂ) / (p : ℂ) =
      2 * Real.pi * Complex.I * ((a + b).val : ℂ) / (p : ℂ) + (((a.val + b.val) / p : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by
        calc _ = 2 * Real.pi * Complex.I * ((a + b).val : ℂ) / (p : ℂ) +
              2 * Real.pi * Complex.I * ((a.val : ℂ) + (b.val : ℂ) - ((a + b).val : ℂ)) / (p : ℂ) := by ring
          _ = _ := by rw [hcz]; field_simp [hp_ne],
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma eModP_pow_nat {p : ℕ} [NeZero p] (a : ZMod p) : ∀ n : ℕ, eModP p a ^ n = eModP p ((n : ZMod p) * a)
  | 0 => by simp [eModP_zero]
  | n + 1 => by rw [pow_succ, eModP_pow_nat a n, eModP_mul_eModP]; congr 1; push_cast; ring

lemma star_eModP_eq_neg {p : ℕ} [NeZero p] (a : ZMod p) : star (eModP p a) = eModP p (-a) := by
  have hnorm : ‖eModP p a‖ = 1 := by
    unfold eModP
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (p : ℂ) =
      ((2 * Real.pi * (a.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  refine mul_left_cancel₀ (Complex.exp_ne_zero _ : eModP p a ≠ 0) ?_
  calc eModP p a * star (eModP p a) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
    _ = eModP p a * eModP p (-a) := by rw [eModP_mul_eModP, add_neg_cancel, eModP_zero]

lemma sum_eModP_orthog {p : ℕ} [NeZero p] (k : ZMod p) :
    ∑ j : ZMod p, eModP p (k * j) = if k = 0 then (p : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [eModP_zero, ZMod.card]
  · rw [ite_eq_right hk]
    have hsum : ∑ j : ZMod p, eModP p (k * j) = ∑ n ∈ Finset.range p, eModP p k ^ n :=
      Finset.sum_nbij (fun j : ZMod p => j.val) (fun j _ => Finset.mem_range.mpr (ZMod.val_lt j))
        (fun _ _ _ _ h => ZMod.val_injective p h)
        (fun n hn => ⟨(n : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)⟩)
        (fun j _ => by rw [eModP_pow_nat, ZMod.natCast_zmod_val, mul_comm])
    have hne1 : eModP p k ≠ 1 := fun h1 => by
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
      have hkm : (k.val : ℂ) = (m : ℂ) * (p : ℂ) := by
        have h := congrArg (fun z : ℂ => z * (p : ℂ) / (2 * Real.pi * Complex.I)) hm
        field_simp [hpi, hp_ne] at h; linear_combination h
      have hdvd : p ∣ k.val := Int.natCast_dvd_natCast.mp ⟨m, (by
        have hi : (k.val : ℤ) = m * (p : ℤ) := by exact_mod_cast hkm
        exact hi.trans (mul_comm _ _))⟩
      have hpos : 0 < k.val := Nat.pos_of_ne_zero fun h0 => hk (ZMod.val_injective p (h0.trans (ZMod.val_zero (n := p)).symm))
      exact absurd (Nat.le_of_dvd hpos hdvd) (not_le_of_gt (ZMod.val_lt k))
    rw [hsum, geom_sum_eq hne1, eModP_pow_nat, ZMod.natCast_self, zero_mul, eModP_zero, sub_self, zero_div]

private lemma cast_mul_top {p m : ℕ} (hm : 2 ≤ m) [NeZero (p ^ m)] {a b : ℕ} (h : a ≡ b [MOD p]) :
    ((a * p ^ (m - 1) : ℕ) : ZMod (p ^ m)) = ((b * p ^ (m - 1) : ℕ) : ZMod (p ^ m)) := by
  obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.mp h
  have hd : ((p ^ m : ℕ) : ℤ) ∣ ((b * p ^ (m - 1) : ℕ) : ℤ) - ((a * p ^ (m - 1) : ℕ) : ℤ) :=
    ⟨t, by
      have hpm : (p : ℤ) ^ m = (p : ℤ) * (p : ℤ) ^ (m - 1) := by
        exact_mod_cast (by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)] : p ^ m = p * p ^ (m - 1))
      push_cast; rw [hpm]; linear_combination (p : ℤ) ^ (m - 1) * ht⟩
  exact sub_eq_zero.mp (by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ m)).mpr hd
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h0; exact sub_eq_zero.mpr (sub_eq_zero.mp h0).symm)

private lemma modPCast_val_eq {p m : ℕ} (hm : 1 ≤ m) [NeZero p] [NeZero (p ^ m)] (a : ZMod (p ^ m)) :
    a.val ≡ (modPCast hm a).val [MOD p] :=
  (ZMod.natCast_eq_natCast_iff _ _ p).mp <|
    ((map_natCast (modPCast hm) a.val).symm.trans (by rw [ZMod.natCast_zmod_val])).trans (ZMod.natCast_zmod_val _).symm

private lemma topDigit_add_eq {p m : ℕ} (hm : 2 ≤ m) [NeZero p] [NeZero (p ^ m)] (j₁ j₂ : ZMod p) :
    ((j₁.val * p ^ (m - 1) : ℕ) : ZMod (p ^ m)) + ((j₂.val * p ^ (m - 1) : ℕ) : ZMod (p ^ m)) =
      (((j₁ + j₂).val * p ^ (m - 1) : ℕ) : ZMod (p ^ m)) := by
  rw [← Nat.cast_add, ← add_mul]; exact cast_mul_top hm (by rw [ZMod.val_add]; exact (Nat.mod_modEq _ p).symm)

private lemma topDigit_mul_eq {p m : ℕ} (hm : 2 ≤ m) [NeZero p] [NeZero (p ^ m)] (a : ZMod (p ^ m)) (j : ZMod p) :
    a * ((j.val * p ^ (m - 1) : ℕ) : ZMod (p ^ m)) =
      (((modPCast (by omega : 1 ≤ m) a * j).val * p ^ (m - 1) : ℕ) : ZMod (p ^ m)) :=
  (show a * ((j.val * p ^ (m - 1) : ℕ) : ZMod (p ^ m)) = ((a.val * j.val * p ^ (m - 1) : ℕ) : ZMod (p ^ m)) by
      conv_lhs => rw [← ZMod.natCast_zmod_val a]
      rw [← Nat.cast_mul, mul_assoc]).trans <|
    cast_mul_top hm <| (Nat.ModEq.mul_right j.val (modPCast_val_eq (by omega : 1 ≤ m) a)).trans
      (by rw [ZMod.val_mul]; exact (Nat.mod_modEq _ p).symm)

private lemma isUnit_of_modPCast_isUnit {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) [NeZero p] [NeZero (p ^ m)]
    {z : ZMod (p ^ m)} (hu : IsUnit (modPCast hm z)) : IsUnit z := by
  have : Fact p.Prime := ⟨hp⟩
  have hnd : ¬ p ∣ z.val := fun hd => not_isUnit_zero <| by
    have h0 : modPCast hm z = 0 := by rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff]; exact hd
    rwa [h0] at hu
  rw [← ZMod.natCast_zmod_val z]
  exact (ZMod.isUnit_iff_coprime z.val (p ^ m)).mpr ((hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right m)

private lemma modPCast_topDigit_zero {p m : ℕ} (hm : 2 ≤ m) [NeZero p] [NeZero (p ^ m)] (j : ZMod p) :
    modPCast (by omega : 1 ≤ m) ((j.val * p ^ (m - 1) : ℕ) : ZMod (p ^ m)) = 0 := by
  rw [map_natCast, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_self, zero_pow (by omega : m - 1 ≠ 0), mul_zero]

/-- Top-digit additive shift `y ↦ y + j * p^(m-1)` on `(ZMod (p ^ m))ˣ` for `m ≥ 2`. -/
def addTopDigit {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) [NeZero p] [NeZero (p ^ m)]
    (y : (ZMod (p ^ m))ˣ) (j : ZMod p) : (ZMod (p ^ m))ˣ :=
  (isUnit_of_modPCast_isUnit hp (by omega : 1 ≤ m) (z := (y : ZMod (p ^ m)) + ((j.val * p ^ (m - 1) : ℕ) : ZMod (p ^ m)))
    (by rw [map_add, modPCast_topDigit_zero hm j, add_zero]; exact y.isUnit.map (modPCast (by omega : 1 ≤ m)).toMonoidHom)).unit

lemma addTopDigit_val {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) [NeZero p] [NeZero (p ^ m)] (y : (ZMod (p ^ m))ˣ) (j : ZMod p) :
    ((addTopDigit hp hm y j : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) = (y : ZMod (p ^ m)) + ((j.val * p ^ (m - 1) : ℕ) : ZMod (p ^ m)) :=
  IsUnit.unit_spec _
lemma addTopDigit_zero {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) [NeZero p] [NeZero (p ^ m)] (y : (ZMod (p ^ m))ˣ) :
    addTopDigit hp hm y 0 = y := Units.ext (by simp [addTopDigit_val])
lemma addTopDigit_add {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) [NeZero p] [NeZero (p ^ m)] (y : (ZMod (p ^ m))ˣ) (j₁ j₂ : ZMod p) :
    addTopDigit hp hm (addTopDigit hp hm y j₁) j₂ = addTopDigit hp hm y (j₁ + j₂) :=
  Units.ext (by rw [addTopDigit_val, addTopDigit_val, addTopDigit_val, add_assoc, topDigit_add_eq hm])
lemma modPCast_addTopDigit {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) [NeZero p] [NeZero (p ^ m)] (y : (ZMod (p ^ m))ˣ) (j : ZMod p) :
    modPCast (by omega : 1 ≤ m) ((addTopDigit hp hm y j : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) = modPCast (by omega : 1 ≤ m) (y : ZMod (p ^ m)) := by
  rw [addTopDigit_val, map_add, modPCast_topDigit_zero hm j, add_zero]
lemma mul_addTopDigit {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) [NeZero p] [NeZero (p ^ m)] (u y : (ZMod (p ^ m))ˣ) (j : ZMod p) :
    u * addTopDigit hp hm y j = addTopDigit hp hm (u * y) (modPCast (by omega : 1 ≤ m) (u : ZMod (p ^ m)) * j) :=
  Units.ext (by rw [Units.val_mul, addTopDigit_val, addTopDigit_val, Units.val_mul, mul_add, topDigit_mul_eq hm])

lemma ecEmbed_addTopDigit {p m : ℕ} {c : ℤ} (hp : p.Prime) (hm : 2 ≤ m) (hc : ¬ ((p : ℤ) ∣ c))
    [NeZero p] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] (y : (ZMod (p ^ m))ˣ) (j : ZMod p) :
    ecEmbed p c m hp hc (addTopDigit hp hm y j) = addTopDigit hp (by omega : 2 ≤ m + 1) (ecEmbed p c m hp hc y) j := by
  apply Units.ext
  have h1 := ecEmbed_val p c m hp hc (addTopDigit hp hm y j)
  have h2 : ((addTopDigit hp (by omega : 2 ≤ m + 1) (ecEmbed p c m hp hc y) j : (ZMod (p ^ (m + 1)))ˣ) : ZMod (p ^ (m + 1))) =
      ((c + (p : ℤ) * y.val.val : ℤ) : ZMod (p ^ (m + 1))) + ((j.val * p ^ m : ℕ) : ZMod (p ^ (m + 1))) := by
    rw [addTopDigit_val, ecEmbed_val, show m + 1 - 1 = m by omega]
  rw [h1, h2]
  have hz : (addTopDigit hp hm y j).val.val ≡ y.val.val + j.val * p ^ (m - 1) [MOD p ^ m] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [ZMod.natCast_zmod_val, addTopDigit_val, Nat.cast_add, ZMod.natCast_zmod_val])
  obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.mp hz
  have hd : ((p ^ (m + 1) : ℕ) : ℤ) ∣
      ((p : ℤ) * (y.val.val : ℤ) + (j.val : ℤ) * (p : ℤ) ^ m) - (p : ℤ) * ((addTopDigit hp hm y j).val.val : ℤ) :=
    ⟨t, by
      have hpm : (p : ℤ) ^ m = (p : ℤ) * (p : ℤ) ^ (m - 1) := by
        exact_mod_cast (by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)] : p ^ m = p * p ^ (m - 1))
      have hpm1 : ((p ^ (m + 1) : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) ^ m := by exact_mod_cast pow_succ' p m
      rw [hpm1]; push_cast at ht; linear_combination (p : ℤ) * ht + (j.val : ℤ) * hpm⟩
  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ (m + 1))).mpr hd
  push_cast at h0 ⊢; linear_combination -h0

/-- Top-digit fibre discrete Fourier transform on `ZMod p`. -/
def topDigitFT {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) [NeZero p] [NeZero (p ^ m)]
    (u : (ZMod (p ^ m))ˣ → ℂ) (y : (ZMod (p ^ m))ˣ) (k : ZMod p) : ℂ :=
  (p : ℂ)⁻¹ * ∑ j : ZMod p, u (addTopDigit hp hm y j) * star (eModP p (k * j))

lemma topDigitFT_mul_comp {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) [NeZero p] [NeZero (p ^ m)]
    (g : (ZMod (p ^ m))ˣ → ℂ) (a y : (ZMod (p ^ m))ˣ) (k : ZMod p) :
    topDigitFT hp hm (fun v => g (a * v)) y k =
      topDigitFT hp hm g (a * y) (k * (modPCast (by omega : 1 ≤ m) (a : ZMod (p ^ m)))⁻¹) := by
  have : Fact p.Prime := ⟨hp⟩
  set α : ZMod p := modPCast (by omega : 1 ≤ m) (a : ZMod (p ^ m))
  have hα_ne : α ≠ 0 := (a.isUnit.map (modPCast (by omega : 1 ≤ m)).toMonoidHom).ne_zero
  exact congrArg ((p : ℂ)⁻¹ * ·) <|
    (Finset.sum_congr rfl fun j _ => by
      dsimp only; rw [mul_addTopDigit hp hm a y j, show k * α⁻¹ * (α * j) = k * j by field_simp [hα_ne]]).trans <|
      Fintype.sum_equiv (Equiv.mulLeft₀ α hα_ne)
        (fun j => g (addTopDigit hp hm (a * y) (α * j)) * star (eModP p (k * α⁻¹ * (α * j))))
        (fun i => g (addTopDigit hp hm (a * y) i) * star (eModP p (k * α⁻¹ * i))) (fun _ => rfl)

lemma topDigitFT_ecOp_apply {p m : ℕ} {c : ℤ} (hp : p.Prime) (hm : 2 ≤ m) (hc : ¬ ((p : ℤ) ∣ c))
    [NeZero p] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] (u : (ZMod (p ^ m))ˣ → ℂ) (y : (ZMod (p ^ m))ˣ) (k : ZMod p) :
    topDigitFT hp (by omega : 2 ≤ m + 1) (ecOp p c m hp hc u) (ecEmbed p c m hp hc y) k =
      (Real.sqrt p : ℂ) * topDigitFT hp hm u y k := by
  unfold topDigitFT; rw [mul_left_comm (Real.sqrt p : ℂ)]; congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← ecEmbed_addTopDigit hp hm hc y j, ecOp_apply_embed, mul_assoc]

/-- Exact finite Parseval identity on a single `p ^ (m-1)` top-digit fibre over `ZMod p`. -/
lemma topDigitFT_fibre_parseval {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) [NeZero p] [NeZero (p ^ m)]
    (f g : (ZMod (p ^ m))ˣ → ℂ) (y₁ y₂ : (ZMod (p ^ m))ˣ) :
    (p : ℂ)⁻¹ * ∑ j : ZMod p, f (addTopDigit hp hm y₁ j) * star (g (addTopDigit hp hm y₂ j)) =
      ∑ k : ZMod p, topDigitFT hp hm f y₁ k * star (topDigitFT hp hm g y₂ k) := by
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hrhs : ∑ k : ZMod p, topDigitFT hp hm f y₁ k * star (topDigitFT hp hm g y₂ k) =
      ((p : ℂ)⁻¹ * (p : ℂ)⁻¹) * ∑ j₁ : ZMod p, ∑ j₂ : ZMod p,
        f (addTopDigit hp hm y₁ j₁) * star (g (addTopDigit hp hm y₂ j₂)) * ∑ k : ZMod p, eModP p (k * (j₂ - j₁)) := by
    have hterm : ∀ k : ZMod p, topDigitFT hp hm f y₁ k * star (topDigitFT hp hm g y₂ k) =
        ((p : ℂ)⁻¹ * (p : ℂ)⁻¹) * ∑ j₁ : ZMod p, ∑ j₂ : ZMod p,
          f (addTopDigit hp hm y₁ j₁) * star (g (addTopDigit hp hm y₂ j₂)) * eModP p (k * (j₂ - j₁)) := fun k => by
      unfold topDigitFT
      have hst : star ((p : ℂ)⁻¹ * ∑ j₂ : ZMod p, g (addTopDigit hp hm y₂ j₂) * star (eModP p (k * j₂))) =
          (p : ℂ)⁻¹ * ∑ j₂ : ZMod p, star (g (addTopDigit hp hm y₂ j₂)) * eModP p (k * j₂) := by
        rw [Complex.star_def, map_mul, map_inv₀, Complex.conj_natCast, map_sum]
        exact congrArg ((p : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun j₂ _ => by
          rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm])
      rw [hst, mul_mul_mul_comm, Finset.sum_mul]
      refine congrArg (((p : ℂ)⁻¹ * (p : ℂ)⁻¹) * ·) (Finset.sum_congr rfl fun j₁ _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ => ?_
      rw [star_eModP_eq_neg]
      calc _ = f (addTopDigit hp hm y₁ j₁) * star (g (addTopDigit hp hm y₂ j₂)) *
            (eModP p (k * j₂) * eModP p (-(k * j₁))) := by ring
        _ = _ := by rw [eModP_mul_eModP]; congr 2; ring
    rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j₂ _ => (Finset.mul_sum _ _ _).symm
  rw [hrhs]; symm; rw [mul_assoc]; refine congrArg ((p : ℂ)⁻¹ * ·) ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₁ _ => ?_
  have horth_ne : ∀ j₂ : ZMod p, j₂ ≠ j₁ → ∑ k : ZMod p, eModP p (k * (j₂ - j₁)) = 0 := fun j₂ hne => by
    have h := sum_eModP_orthog (j₂ - j₁); rw [ite_eq_right (sub_ne_zero.mpr hne)] at h
    exact (Finset.sum_congr rfl fun k _ => by congr 1; ring).trans h
  rw [Finset.sum_eq_single j₁ (fun j₂ _ hne => by rw [horth_ne j₂ hne, mul_zero]) (by simp),
    show ∑ k : ZMod p, eModP p (k * (j₁ - j₁)) = (p : ℂ) by simp [eModP_zero, ZMod.card]]
  field_simp [hp_ne]

/-! ## 2. Hyperbola Sectors, Forward Mapping onto `c * H_1`, and `K_p^* K_p` Invariance -/

/-- Pure top-digit frequency sector `V_m^{(k₀)}`: modes supported strictly on `{± k₀}`. -/
def inHyperbolaSector {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) [NeZero p] [NeZero (p ^ m)]
    (k₀ : ZMod p) (u : (ZMod (p ^ m))ˣ → ℂ) : Prop :=
  ∀ (y : (ZMod (p ^ m))ˣ) (k : ZMod p), k ≠ k₀ → k ≠ -k₀ → topDigitFT hp hm u y k = 0

/-- Membership in the coset `c * H_1 ⊆ (ZMod p)ˣ`. -/
def inCMulH1 {p : ℕ} [NeZero p] [NeZero (p ^ 1)] (hp_odd : p % 2 = 1) (c : ℤ) (a : ZMod p) : Prop :=
  ∃ j ∈ Finset.range (ordTwoModPow p 1 hp_odd), a = (c : ZMod p) * (2 : ZMod p) ^ j

private lemma two_pow_inv_mod_p_dvd {p : ℕ} [NeZero p] [NeZero (p ^ 1)] (hp_odd : p % 2 = 1) (a : ℕ) :
    (2 : ZMod p) ^ (a + (ordTwoModPow p 1 hp_odd - a % ordTwoModPow p 1 hp_odd)) = 1 :=
  (two_pow_mod_p_eq_one_iff_ord_dvd hp_odd).mpr ⟨a / ordTwoModPow p 1 hp_odd + 1, by
    have hd := Nat.div_add_mod a (ordTwoModPow p 1 hp_odd)
    have hl := Nat.mod_lt a (ordTwoModPow_pos p 1 hp_odd); rw [mul_add, mul_one]; omega⟩

private lemma topDigitFT_linear_combo {p m : ℕ} {ι : Type*} (hp : p.Prime) (hm : 2 ≤ m) [NeZero p] [NeZero (p ^ m)]
    (s : Finset ι) (C : ℂ) (w : ι → ℂ) (F : ι → (ZMod (p ^ m))ˣ → ℂ) (v : (ZMod (p ^ m))ˣ) (k : ZMod p) :
    topDigitFT hp hm (fun x => C * ∑ n ∈ s, w n * F n x) v k = C * ∑ n ∈ s, w n * topDigitFT hp hm (F n) v k := by
  unfold topDigitFT
  have hswap : ∑ j : ZMod p, (C * ∑ n ∈ s, w n * F n (addTopDigit hp hm v j)) * star (eModP p (k * j)) =
      C * ∑ n ∈ s, w n * ∑ j : ZMod p, F n (addTopDigit hp hm v j) * star (eModP p (k * j)) := by
    calc _ = ∑ j : ZMod p, ∑ n ∈ s, C * (w n * (F n (addTopDigit hp hm v j) * star (eModP p (k * j)))) :=
          Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ n ∈ s, ∑ j : ZMod p, C * (w n * (F n (addTopDigit hp hm v j) * star (eModP p (k * j)))) := Finset.sum_comm
      _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum, Finset.mul_sum]
  rw [hswap, ← mul_assoc, mul_comm (p : ℂ)⁻¹ C, mul_assoc, Finset.mul_sum]
  exact congrArg (C * ·) (Finset.sum_congr rfl fun _ _ => by ring)

lemma kpOp_mem_c_mul_h1_of_ne_zero {p m : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (w : ℝ)
    [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (u : (ZMod (p ^ m))ˣ → ℂ) (v : (ZMod (p ^ (m + 1)))ˣ) (hne : kpOp p c m hp hp_odd hc w u v ≠ 0) :
    inCMulH1 hp_odd c (modPCast (by omega : 1 ≤ m + 1) (v : ZMod (p ^ (m + 1)))) := by
  unfold kpOp mwOp at hne; dsimp only at hne
  obtain ⟨n, _, hn⟩ : ∃ n ∈ Finset.range (ordTwoModPow p (m + 1) hp_odd), ecOp p c m hp hc u (twoUnit p (m + 1) hp_odd ^ (n + 1) * v) ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (by rw [Finset.sum_eq_zero fun n hn => by rw [hall n hn, mul_zero], mul_zero])
  have hmem : twoUnit p (m + 1) hp_odd ^ (n + 1) * v ∈ Finset.univ.image (ecEmbed p c m hp hc) := by
    by_contra hnm; exact hn (ecOp_eq_zero_of_not_mem hp hc u hnm)
  rcases Finset.mem_image.mp hmem with ⟨y, _, hy⟩
  have hmod := congrArg (fun z : (ZMod (p ^ (m + 1)))ˣ => modPCast (by omega : 1 ≤ m + 1) (z : ZMod (p ^ (m + 1)))) hy
  rw [ecEmbed_val, map_intCast, Units.val_mul, map_mul, Units.val_pow_eq_pow_val, map_pow, modPCast_twoUnit (by omega : 1 ≤ m + 1) hp_odd] at hmod
  have hc_eq : (c : ZMod p) = (2 : ZMod p) ^ (n + 1) * modPCast (by omega : 1 ≤ m + 1) (v : ZMod (p ^ (m + 1))) := by
    push_cast at hmod; simp at hmod; exact hmod
  set d₁ := ordTwoModPow p 1 hp_odd; set j := (d₁ - (n + 1) % d₁) % d₁
  have h2d : (2 : ZMod p) ^ (j + (n + 1)) = 1 := by
    by_cases h0 : (n + 1) % d₁ = 0
    · rw [show j = 0 by dsimp [j]; rw [h0, Nat.sub_zero, Nat.mod_self], zero_add]
      exact (two_pow_mod_p_eq_one_iff_ord_dvd hp_odd).mpr (Nat.dvd_of_mod_eq_zero h0)
    · rw [show j = d₁ - (n + 1) % d₁ from Nat.mod_eq_of_lt (by have := Nat.mod_lt (n + 1) (ordTwoModPow_pos p 1 hp_odd); omega), add_comm]
      exact two_pow_inv_mod_p_dvd hp_odd (n + 1)
  exact ⟨j, Finset.mem_range.mpr (Nat.mod_lt _ (ordTwoModPow_pos p 1 hp_odd)), by
    calc modPCast (by omega : 1 ≤ m + 1) (v : ZMod (p ^ (m + 1)))
        = (2 : ZMod p) ^ j * ((2 : ZMod p) ^ (n + 1) * modPCast (by omega : 1 ≤ m + 1) (v : ZMod (p ^ (m + 1)))) := by
            rw [← mul_assoc, ← pow_add, h2d, one_mul]
      _ = (c : ZMod p) * (2 : ZMod p) ^ j := by rw [← hc_eq, mul_comm]⟩

/-- **Pillar 1 (forward hyperbola-sector theorem):** `K_p u` is supported on `c * H_1` with
`p^m`-fibre Fourier modes strictly in `{± k₀ * c * (v mod p)⁻¹}`. -/
theorem kpOp_maps_sector_to_c_mul_h1_and_hyperbola_modes {p m : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hm : 2 ≤ m) (hc : ¬ ((p : ℤ) ∣ c)) (w : ℝ)
    [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (k₀ : ZMod p) {u : (ZMod (p ^ m))ˣ → ℂ} (hu : inHyperbolaSector hp hm k₀ u) :
    (∀ v : (ZMod (p ^ (m + 1)))ˣ, kpOp p c m hp hp_odd hc w u v ≠ 0 →
      inCMulH1 hp_odd c (modPCast (by omega : 1 ≤ m + 1) (v : ZMod (p ^ (m + 1))))) ∧
    (∀ (v : (ZMod (p ^ (m + 1)))ˣ) (k : ZMod p),
      k ≠ k₀ * (c : ZMod p) * (modPCast (by omega : 1 ≤ m + 1) (v : ZMod (p ^ (m + 1))))⁻¹ →
      k ≠ -(k₀ * (c : ZMod p) * (modPCast (by omega : 1 ≤ m + 1) (v : ZMod (p ^ (m + 1))))⁻¹) →
      topDigitFT hp (by omega : 2 ≤ m + 1) (kpOp p c m hp hp_odd hc w u) v k = 0) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun v hne => kpOp_mem_c_mul_h1_of_ne_zero hp hp_odd hc w u v hne, fun v k hne1 hne2 => ?_⟩
  set vp := modPCast (by omega : 1 ≤ m + 1) (v : ZMod (p ^ (m + 1)))
  have hvp_ne : vp ≠ 0 := (v.isUnit.map (modPCast (by omega : 1 ≤ m + 1)).toMonoidHom).ne_zero
  have hc_ne : (c : ZMod p) ≠ 0 := fun h0 => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
  rw [show kpOp p c m hp hp_odd hc w u = fun x =>
    (((Real.sqrt p * (1 - w) / (1 - w ^ ordTwoModPow p (m + 1) hp_odd)) : ℝ) : ℂ) *
      ∑ n ∈ Finset.range (ordTwoModPow p (m + 1) hp_odd), ((w ^ n : ℝ) : ℂ) *
        ecOp p c m hp hc u (twoUnit p (m + 1) hp_odd ^ (n + 1) * x) from rfl,
    topDigitFT_linear_combo hp (by omega : 2 ≤ m + 1), Finset.sum_eq_zero, mul_zero]
  intro n _
  rw [topDigitFT_mul_comp hp (by omega : 2 ≤ m + 1) (ecOp p c m hp hc u) (twoUnit p (m + 1) hp_odd ^ (n + 1)) v k]
  set z := twoUnit p (m + 1) hp_odd ^ (n + 1) * v
  set α : ZMod p := modPCast (by omega : 1 ≤ m + 1) ((twoUnit p (m + 1) hp_odd ^ (n + 1) : (ZMod (p ^ (m + 1)))ˣ) : ZMod (p ^ (m + 1)))
  by_cases hmem : ∃ y : (ZMod (p ^ m))ˣ, ecEmbed p c m hp hc y = z
  · obtain ⟨y, hy⟩ := hmem
    have hα_eq : α = (c : ZMod p) * vp⁻¹ := by
      have hm_eq : α * vp = (c : ZMod p) := (map_mul (modPCast (by omega : 1 ≤ m + 1)) _ _).symm.trans <| by
        change modPCast (by omega : 1 ≤ m + 1) (z : ZMod (p ^ (m + 1))) = _; rw [← hy, ecEmbed_val, map_intCast]; push_cast; simp
      calc α = α * vp * vp⁻¹ := by field_simp [hvp_ne]
        _ = (c : ZMod p) * vp⁻¹ := by rw [hm_eq]
    rw [← hy, topDigitFT_ecOp_apply hp hm hc u y (k * α⁻¹), hu y (k * α⁻¹)
      (fun h => hne1 <| by rw [hα_eq] at h; field_simp [hc_ne, hvp_ne] at h ⊢; linear_combination h)
      (fun h => hne2 <| by rw [hα_eq] at h; field_simp [hc_ne, hvp_ne] at h ⊢; linear_combination h), mul_zero, mul_zero]
  · have hft0 : topDigitFT hp (by omega : 2 ≤ m + 1) (ecOp p c m hp hc u) z (k * α⁻¹) = 0 := by
      unfold topDigitFT; rw [Finset.sum_eq_zero, mul_zero]; intro j _
      rw [ecOp_eq_zero_of_not_mem hp hc u (fun him => by
        rcases Finset.mem_image.mp him with ⟨y, _, hy⟩
        exact hmem ⟨addTopDigit hp hm y (-j), by rw [ecEmbed_addTopDigit hp hm hc y (-j), hy, addTopDigit_add, add_neg_cancel, addTopDigit_zero]⟩), zero_mul]
    rw [hft0, mul_zero]

/-- Explicit Haar-inner-product adjoint `K_p^*` of `kpOp`. -/
def kpAdjOp (p : ℕ) (c : ℤ) (m : ℕ) (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (w : ℝ)
    [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] (g : (ZMod (p ^ (m + 1)))ˣ → ℂ) (x : (ZMod (p ^ m))ˣ) : ℂ :=
  let dCod := ordTwoModPow p (m + 1) hp_odd
  (((1 - w) / (1 - w ^ dCod) : ℝ) : ℂ) *
    ∑ n ∈ Finset.range dCod, ((w ^ n : ℝ) : ℂ) * g ((twoUnit p (m + 1) hp_odd ^ (n + 1))⁻¹ * ecEmbed p c m hp hc x)

/-- Exact Hilbert-space adjoint identity `⟨K_p f, g⟩ = ⟨f, K_p^* g⟩`. -/
theorem haarInner_kpOp_eq_kpAdjOp {p m : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hm : 1 ≤ m) (hc : ¬ ((p : ℤ) ∣ c)) (w : ℝ)
    [NeZero (p ^ m)] [NeZero (p ^ (m + 1))] (f : (ZMod (p ^ m))ˣ → ℂ) (g : (ZMod (p ^ (m + 1)))ˣ → ℂ) :
    haarInner (kpOp p c m hp hp_odd hc w f) g = haarInner f (kpAdjOp p c m hp hp_odd hc w g) := by
  set dCod := ordTwoModPow p (m + 1) hp_odd; set t := twoUnit p (m + 1) hp_odd
  set A : ℂ := (((1 - w) / (1 - w ^ dCod) : ℝ) : ℂ)
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hsqp : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p)]; norm_cast
  have htot : ((p ^ (m + 1)).totient : ℂ) = (p : ℂ) * ((p ^ m).totient : ℂ) := by exact_mod_cast totient_prime_pow_succ_eq hp hm
  have hinner : ∀ n : ℕ, ∑ u : (ZMod (p ^ (m + 1)))ˣ, ecOp p c m hp hc f (t ^ (n + 1) * u) * star (g u) =
      (Real.sqrt p : ℂ) * ∑ x : (ZMod (p ^ m))ˣ, f x * star (g ((t ^ (n + 1))⁻¹ * ecEmbed p c m hp hc x)) := fun n => by
    rw [Fintype.sum_equiv (Equiv.mulLeft (t ^ (n + 1))) _ (fun z => ecOp p c m hp hc f z * star (g ((t ^ (n + 1))⁻¹ * z))) (fun _ => by simp),
      ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (ecEmbed p c m hp hc))) (fun z _ hnz => by rw [ecOp_eq_zero_of_not_mem hp hc f hnz, zero_mul]),
      Finset.sum_image (fun _ _ _ _ h => ecEmbed_injective hp hc h), Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [ecOp_apply_embed, mul_assoc]
  unfold haarInner kpOp mwOp kpAdjOp; dsimp only
  have hlhs : ∑ u : (ZMod (p ^ (m + 1)))ˣ, ((Real.sqrt p * (1 - w) / (1 - w ^ dCod) : ℝ) : ℂ) *
        (∑ n ∈ Finset.range dCod, ((w ^ n : ℝ) : ℂ) * ecOp p c m hp hc f (t ^ (n + 1) * u)) * star (g u) =
      (p : ℂ) * A * ∑ x : (ZMod (p ^ m))ˣ, f x * ∑ n ∈ Finset.range dCod, ((w ^ n : ℝ) : ℂ) * star (g ((t ^ (n + 1))⁻¹ * ecEmbed p c m hp hc x)) := by
    rw [show ((Real.sqrt p * (1 - w) / (1 - w ^ dCod) : ℝ) : ℂ) = (Real.sqrt p : ℂ) * A by dsimp [A]; push_cast; ring]
    have hs1 : ∑ u, (Real.sqrt p : ℂ) * A * (∑ n ∈ Finset.range dCod, ((w ^ n : ℝ) : ℂ) * ecOp p c m hp hc f (t ^ (n + 1) * u)) * star (g u) =
        (Real.sqrt p : ℂ) * A * ∑ n ∈ Finset.range dCod, ((w ^ n : ℝ) : ℂ) * ∑ u, ecOp p c m hp hc f (t ^ (n + 1) * u) * star (g u) := by
      simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hs1]; simp_rw [hinner]
    have hs2 : ∑ n ∈ Finset.range dCod, ((w ^ n : ℝ) : ℂ) * ((Real.sqrt p : ℂ) * ∑ x, f x * star (g ((t ^ (n + 1))⁻¹ * ecEmbed p c m hp hc x))) =
        (Real.sqrt p : ℂ) * ∑ x, f x * ∑ n ∈ Finset.range dCod, ((w ^ n : ℝ) : ℂ) * star (g ((t ^ (n + 1))⁻¹ * ecEmbed p c m hp hc x)) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hs2]; linear_combination (A * ∑ x, f x * ∑ n ∈ Finset.range dCod, ((w ^ n : ℝ) : ℂ) * star (g ((t ^ (n + 1))⁻¹ * ecEmbed p c m hp hc x))) * hsqp
  rw [hlhs, htot, mul_inv]
  simp_rw [star_mul', star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
  change (p : ℂ)⁻¹ * ((p ^ m).totient : ℂ)⁻¹ * ((p : ℂ) * A * _) = ((p ^ m).totient : ℂ)⁻¹ * ∑ x, f x * (A * _)
  rw [show (p : ℂ)⁻¹ * ((p ^ m).totient : ℂ)⁻¹ * ((p : ℂ) * A *
        ∑ x, f x * ∑ n ∈ Finset.range dCod, ((w ^ n : ℝ) : ℂ) * (starRingEnd ℂ) (g ((t ^ (n + 1))⁻¹ * ecEmbed p c m hp hc x))) =
      ((p ^ m).totient : ℂ)⁻¹ * (A * ∑ x, f x * ∑ n ∈ Finset.range dCod,
        ((w ^ n : ℝ) : ℂ) * (starRingEnd ℂ) (g ((t ^ (n + 1))⁻¹ * ecEmbed p c m hp hc x))) by field_simp [hp_ne], Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)

/-- **Pillar 1 (`K_p^* K_p` invariance):** `K_p^* K_p` preserves every hyperbola sector `V_m^{(k₀)}`. -/
theorem kpOp_adjoint_comp_preserves_hyperbola_sector {p m : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hm : 2 ≤ m) (hc : ¬ ((p : ℤ) ∣ c)) (w : ℝ)
    [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (k₀ : ZMod p) {u : (ZMod (p ^ m))ˣ → ℂ} (hu : inHyperbolaSector hp hm k₀ u) :
    inHyperbolaSector hp hm k₀ (kpAdjOp p c m hp hp_odd hc w (kpOp p c m hp hp_odd hc w u)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hmodes := (kpOp_maps_sector_to_c_mul_h1_and_hyperbola_modes hp hp_odd hm hc w k₀ hu).2
  set g := kpOp p c m hp hp_odd hc w u; set t := twoUnit p (m + 1) hp_odd
  intro x k hk1 hk2
  have hlin : topDigitFT hp hm (kpAdjOp p c m hp hp_odd hc w g) x k =
      (((1 - w) / (1 - w ^ ordTwoModPow p (m + 1) hp_odd) : ℝ) : ℂ) *
        ∑ n ∈ Finset.range (ordTwoModPow p (m + 1) hp_odd), ((w ^ n : ℝ) : ℂ) *
          topDigitFT hp (by omega : 2 ≤ m + 1) (fun z => g ((t ^ (n + 1))⁻¹ * z)) (ecEmbed p c m hp hc x) k :=
    (topDigitFT_linear_combo hp hm (Finset.range (ordTwoModPow p (m + 1) hp_odd))
      (((1 - w) / (1 - w ^ ordTwoModPow p (m + 1) hp_odd) : ℝ) : ℂ) (fun n => ((w ^ n : ℝ) : ℂ))
      (fun n y => g ((t ^ (n + 1))⁻¹ * ecEmbed p c m hp hc y)) x k).trans
      (congrArg _ (Finset.sum_congr rfl fun n _ => congrArg _ (congrArg ((p : ℂ)⁻¹ * ·)
        (Finset.sum_congr rfl fun j _ => by dsimp only; rw [ecEmbed_addTopDigit hp hm hc x j]))))
  rw [hlin, Finset.sum_eq_zero, mul_zero]; intro n _
  rw [topDigitFT_mul_comp hp (by omega : 2 ≤ m + 1) g (t ^ (n + 1))⁻¹ (ecEmbed p c m hp hc x) k]
  set v := (t ^ (n + 1))⁻¹ * ecEmbed p c m hp hc x
  set α : ZMod p := modPCast (by omega : 1 ≤ m + 1) (((t ^ (n + 1))⁻¹ : (ZMod (p ^ (m + 1)))ˣ) : ZMod (p ^ (m + 1)))
  have hα_ne : α ≠ 0 := ((t ^ (n + 1))⁻¹.isUnit.map (modPCast (by omega : 1 ≤ m + 1)).toMonoidHom).ne_zero
  have hc_ne : (c : ZMod p) ≠ 0 := fun h0 => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
  have hvp_eq : modPCast (by omega : 1 ≤ m + 1) (v : ZMod (p ^ (m + 1))) = α * (c : ZMod p) :=
    (map_mul (modPCast (by omega : 1 ≤ m + 1)) _ _).trans (by dsimp [α]; rw [ecEmbed_val, map_intCast]; push_cast; simp)
  have htarget : (c : ZMod p) * (modPCast (by omega : 1 ≤ m + 1) (v : ZMod (p ^ (m + 1))))⁻¹ = α⁻¹ := by
    rw [hvp_eq]; field_simp [hα_ne, hc_ne]
  rw [hmodes v (k * α⁻¹) (by rw [mul_assoc, htarget]; exact fun h => hk1 (mul_right_cancel₀ (inv_ne_zero hα_ne) h))
      (by rw [mul_assoc, htarget, ← neg_mul]; exact fun h => hk2 (mul_right_cancel₀ (inv_ne_zero hα_ne) h)), mul_zero]

/-! ## 3. Non-Wieferich Congruence, Universal Zero-Trace, and Fibre Vanishing -/

/-- Exact mod-`p` linearity of the shift quotient: `q_{r d₁} ≡ r * q_{d₁} (mod p)`. -/
theorem shiftQuot_mul_ord_congr_mod_p {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ 2)] (r : ℕ) :
    ((shiftQuot p 1 (r * ordTwoModPow p 1 hp_odd) : ZMod (p ^ 1)).val : ZMod p) =
      (r : ZMod p) * ((shiftQuot p 1 (ordTwoModPow p 1 hp_odd) : ZMod (p ^ 1)).val : ZMod p) := by
  set d₁ := ordTwoModPow p 1 hp_odd; set q1 : ℕ := (2 ^ d₁ - 1) / p; set qr : ℕ := (2 ^ (r * d₁) - 1) / p
  have hdvd_k : ∀ k : ℕ, d₁ ∣ k → 2 ^ k = 1 + p * ((2 ^ k - 1) / p) := fun k hk => by
    have h1 : (twoUnit p 1 hp_odd) ^ k = 1 := by
      obtain ⟨t, rfl⟩ := hk; change (twoUnit p 1 hp_odd) ^ (orderOf (twoUnit p 1 hp_odd) * t) = 1
      rw [pow_mul, pow_orderOf_eq_one, one_pow]
    let φ : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
    have hv : ((2 ^ k : ℕ) : ZMod p) = 1 := by
      have := congrArg (fun u : (ZMod (p ^ 1))ˣ => φ (u : ZMod (p ^ 1))) h1
      rw [Units.val_pow_eq_pow_val, map_pow, show φ (twoUnit p 1 hp_odd : ZMod (p ^ 1)) = (2 : ZMod p) from map_ofNat φ 2,
        Units.val_one, map_one] at this; simpa [Nat.cast_pow] using this
    have hp_dvd : p ∣ 2 ^ k - 1 := (ZMod.natCast_eq_zero_iff (2 ^ k - 1) p).mp
      (by rw [Nat.cast_sub (Nat.one_le_pow k 2 (by decide)), hv, Nat.cast_one, sub_self])
    have := Nat.mul_div_cancel' hp_dvd; have := Nat.one_le_pow k 2 (by decide); omega
  have hbinom : ∀ n : ℕ, ((1 + p * q1 : ℕ) : ZMod (p ^ 2)) ^ n = 1 + (n * p * q1 : ℕ) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
      calc ((1 + p * q1 : ℕ) : ZMod (p ^ 2)) ^ (n + 1) = ((1 + p * q1 : ℕ) : ZMod (p ^ 2)) ^ n * ((1 + p * q1 : ℕ) : ZMod (p ^ 2)) := pow_succ _ n
        _ = 1 + (((n + 1) * p * q1 : ℕ) : ZMod (p ^ 2)) := by
            rw [ih]; push_cast; linear_combination (n : ZMod (p ^ 2)) * (q1 : ZMod (p ^ 2)) * (q1 : ZMod (p ^ 2)) * hp2
  have hz : (1 + p * qr : ℕ) ≡ (1 + r * p * q1 : ℕ) [MOD p ^ 2] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp <| by rw [← hdvd_k (r * d₁) (dvd_mul_left d₁ r), mul_comm r d₁, pow_mul, Nat.cast_pow, hdvd_k d₁ dvd_rfl, hbinom r]; push_cast; rfl
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd).mp hz.symm
  have hp_dvd_diff : (p : ℤ) ∣ (qr : ℤ) - (r : ℤ) * (q1 : ℤ) :=
    ⟨t, mul_left_cancel₀ (by exact_mod_cast hp.pos.ne' : (p : ℤ) ≠ 0) (by rw [sq] at ht; push_cast at ht; linarith)⟩
  have hmod_p : (qr : ZMod p) = (r : ZMod p) * (q1 : ZMod p) :=
    sub_eq_zero.mp (by have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd_diff; push_cast at h0; exact h0)
  have hcast_q : ∀ k : ℕ, ((shiftQuot p 1 k : ZMod (p ^ 1)).val : ZMod p) = (((2 ^ k - 1) / p : ℕ) : ZMod p) := fun k => by
    unfold shiftQuot; rw [ZMod.val_natCast, pow_one, ZMod.natCast_mod]
  rw [hcast_q (r * d₁), hcast_q d₁]; exact hmod_p

/-- Under `¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1)`, `q_{r d₁} ≢ 0 (mod p)` for all `1 ≤ r ≤ p - 1`. -/
theorem shiftQuot_ne_zero_mod_p_of_non_wieferich {p r : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ 2)] (hnw : ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1)) (hr1 : 1 ≤ r) (hr2 : r ≤ p - 1) :
    ((shiftQuot p 1 (r * ordTwoModPow p 1 hp_odd) : ZMod (p ^ 1)).val : ZMod p) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩; rw [shiftQuot_mul_ord_congr_mod_p hp hp_odd r]
  have h2ne : (2 : ZMod p) ≠ 0 := (show IsUnit (2 : ZMod p) by simpa [pow_one] using isUnit_two_pow_mod_p hp_odd 1).ne_zero
  refine mul_ne_zero (fun h0 => absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff r p).mp h0)) (not_le_of_gt (by omega))) fun h0 => ?_
  obtain ⟨t, ht⟩ := (two_pow_mod_p_eq_one_iff_ord_dvd hp_odd).mp (ZMod.pow_card_sub_one_eq_one h2ne)
  have hpm1 : (((2 ^ (p - 1) - 1) / p : ℕ) : ZMod p) = 0 := by
    have h1 := shiftQuot_mul_ord_congr_mod_p hp hp_odd t
    rw [show t * ordTwoModPow p 1 hp_odd = p - 1 by linarith [ht], h0, mul_zero] at h1
    unfold shiftQuot at h1; rwa [ZMod.val_natCast, pow_one, ZMod.natCast_mod] at h1
  obtain ⟨u, hu⟩ := (ZMod.natCast_eq_zero_iff _ p).mp hpm1
  have hp_dvd_sub : p ∣ 2 ^ (p - 1) - 1 := (ZMod.natCast_eq_zero_iff _ p).mp
    (by rw [Nat.cast_sub (Nat.one_le_pow _ 2 (by decide)),
      show ((2 ^ (p - 1) : ℕ) : ZMod p) = 1 by simpa [Nat.cast_pow] using ZMod.pow_card_sub_one_eq_one h2ne, Nat.cast_one, sub_self])
  exact hnw ⟨u, by rw [← Nat.mul_div_cancel' hp_dvd_sub, hu]; ring⟩

/-- **Universal zero-trace theorem for non-Wieferich odd primes.** -/
theorem universal_zero_trace_non_wieferich {p m r : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hm : 1 ≤ m) (hc : ¬ ((p : ℤ) ∣ c))
    [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ 2)] [NeZero (p ^ m)] (hnw : ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1)) (hr1 : 1 ≤ r) (hr2 : r ≤ p - 1) :
    (∀ y : (ZMod (p ^ m))ˣ, shiftArg p c m (r * ordTwoModPow p 1 hp_odd) y ≠ (y : ZMod (p ^ m))) ∧
    (∑ y : (ZMod (p ^ m))ˣ, (if shiftArg p c m (r * ordTwoModPow p 1 hp_odd) y = (y : ZMod (p ^ m)) then (1 : ℂ) else 0)) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hc_ne : (c : ZMod p) ≠ 0 := fun h0 => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
  have hq_ne := shiftQuot_ne_zero_mod_p_of_non_wieferich hp hp_odd hnw hr1 hr2
  have hno_fp : ∀ y : (ZMod (p ^ m))ˣ, shiftArg p c m (r * ordTwoModPow p 1 hp_odd) y ≠ (y : ZMod (p ^ m)) := fun y heq => by
    have hmod := congrArg (modPCast (p := p) hm) heq; unfold shiftArg shiftQuot at hmod
    rw [map_add, map_mul, map_mul, map_natCast, map_intCast, map_pow, modPCast_two hm,
      show (2 : ZMod p) ^ (r * ordTwoModPow p 1 hp_odd) = 1 by rw [mul_comm, pow_mul, two_pow_ordTwoModPow_one_mod_p hp_odd, one_pow], one_mul] at hmod
    rw [show (((2 ^ (r * ordTwoModPow p 1 hp_odd) - 1) / p : ℕ) : ZMod p) =
      ((shiftQuot p 1 (r * ordTwoModPow p 1 hp_odd) : ZMod (p ^ 1)).val : ZMod p) by unfold shiftQuot; rw [ZMod.val_natCast, pow_one, ZMod.natCast_mod]] at hmod
    exact mul_ne_zero hq_ne hc_ne (by linear_combination hmod)
  exact ⟨hno_fp, Finset.sum_eq_zero fun y _ => by simp [hno_fp y]⟩

/-- Fibre inner product at base unit `y` and lag `r * d₁`. -/
def fibreShiftIP {p m : ℕ} {c : ℤ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hm : 2 ≤ m)
    [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ m)] (g : (ZMod (p ^ m))ˣ → ℂ) (y : (ZMod (p ^ m))ˣ) (r : ℕ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ j : ZMod p, g (addTopDigit hp hm y j) * star (shiftedTildeOp p c m (r * ordTwoModPow p 1 hp_odd) g (addTopDigit hp hm y j))

/-- **Pillar 1 (SB-734 affine-shift fibre Parseval orthogonality).** -/
theorem fibre_parseval_vanishes_unless_resonant {p m : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hm : 2 ≤ m) (hc : ¬ ((p : ℤ) ∣ c)) [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ m)]
    (k₀ : ZMod p) (hk₀ : k₀ ≠ 0) (g : (ZMod (p ^ m))ˣ → ℂ)
    (hmodes : ∀ (v : (ZMod (p ^ m))ˣ) (k : ZMod p),
      k ≠ k₀ * (c : ZMod p) * (modPCast (by omega : 1 ≤ m) (v : ZMod (p ^ m)))⁻¹ →
      k ≠ -(k₀ * (c : ZMod p) * (modPCast (by omega : 1 ≤ m) (v : ZMod (p ^ m)))⁻¹) → topDigitFT hp hm g v k = 0)
    (y : (ZMod (p ^ m))ˣ) (r : ℕ)
    (hres : ∀ ys : (ZMod (p ^ m))ˣ, shiftArg p c m (r * ordTwoModPow p 1 hp_odd) y = (ys : ZMod (p ^ m)) →
      modPCast (by omega : 1 ≤ m) (ys : ZMod (p ^ m)) ≠ modPCast (by omega : 1 ≤ m) (y : ZMod (p ^ m)) ∧
      modPCast (by omega : 1 ≤ m) (ys : ZMod (p ^ m)) ≠ -modPCast (by omega : 1 ≤ m) (y : ZMod (p ^ m))) :
    fibreShiftIP (c := c) hp hp_odd hm g y r = 0 := by
  have : Fact p.Prime := ⟨hp⟩; set k := r * ordTwoModPow p 1 hp_odd
  have hshift_digit : ∀ j : ZMod p, shiftArg p c m k (addTopDigit hp hm y j) = shiftArg p c m k y + ((j.val * p ^ (m - 1) : ℕ) : ZMod (p ^ m)) := fun j => by
    unfold shiftArg; rw [addTopDigit_val, mul_add, ← add_assoc, topDigit_mul_eq hm ((2 : ZMod (p ^ m)) ^ k) j,
      show modPCast (by omega : 1 ≤ m) ((2 : ZMod (p ^ m)) ^ k) = 1 by
        rw [map_pow, modPCast_two (by omega : 1 ≤ m)]; dsimp [k]; rw [mul_comm, pow_mul, two_pow_ordTwoModPow_one_mod_p hp_odd, one_pow], one_mul]
  by_cases hu : IsUnit (shiftArg p c m k y)
  · set ys := hu.unit; have hys_val : shiftArg p c m k y = (ys : ZMod (p ^ m)) := hu.unit_spec.symm
    have hst_eq : ∀ j : ZMod p, shiftedTildeOp p c m k g (addTopDigit hp hm y j) = g (addTopDigit hp hm ys j) := fun j => by
      have ha : shiftArg p c m k (addTopDigit hp hm y j) = ((addTopDigit hp hm ys j : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) := by
        rw [hshift_digit j, hys_val, addTopDigit_val]
      unfold shiftedTildeOp; rw [dite_eq_left (ha ▸ (addTopDigit hp hm ys j).isUnit)]; congr 1; exact Units.ext (IsUnit.unit_spec _ |>.trans ha)
    unfold fibreShiftIP; rw [Finset.sum_congr rfl fun j _ => by rw [hst_eq j], topDigitFT_fibre_parseval hp hm g g y ys]
    have ⟨hneq1, hneq2⟩ := hres ys hys_val
    have hc_ne : (c : ZMod p) ≠ 0 := fun h0 => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
    refine Finset.sum_eq_zero fun mode _ => ?_
    set a := modPCast (by omega : 1 ≤ m) (y : ZMod (p ^ m)); set b := modPCast (by omega : 1 ≤ m) (ys : ZMod (p ^ m))
    by_cases hm1 : mode = k₀ * (c : ZMod p) * a⁻¹ ∨ mode = -(k₀ * (c : ZMod p) * a⁻¹)
    · have hbm1 : mode ≠ k₀ * (c : ZMod p) * b⁻¹ := fun hb => by
        rcases hm1 with h | h
        · exact hneq1 (inv_injective (mul_left_cancel₀ (mul_ne_zero hk₀ hc_ne) (hb.symm.trans h)))
        · exact hneq2 (inv_injective (mul_left_cancel₀ (mul_ne_zero hk₀ hc_ne) (by rw [inv_neg]; linear_combination hb.symm.trans h)))
      have hbm2 : mode ≠ -(k₀ * (c : ZMod p) * b⁻¹) := fun hb => by
        rcases hm1 with h | h
        · exact hneq2 (inv_injective (mul_left_cancel₀ (mul_ne_zero hk₀ hc_ne) (by rw [inv_neg]; linear_combination -(hb.symm.trans h))))
        · exact hneq1 (inv_injective (mul_left_cancel₀ (mul_ne_zero hk₀ hc_ne) (by linear_combination -(hb.symm.trans h))))
      rw [hmodes ys mode hbm1 hbm2, star_zero, mul_zero]
    · push Not at hm1; rw [hmodes y mode hm1.1 hm1.2, zero_mul]
  · unfold fibreShiftIP; rw [Finset.sum_eq_zero, mul_zero]; intro j _
    have hnu : ¬ IsUnit (shiftArg p c m k (addTopDigit hp hm y j)) := fun h => hu <|
      isUnit_of_modPCast_isUnit hp (by omega : 1 ≤ m) <|
        (show modPCast (by omega : 1 ≤ m) (shiftArg p c m k y) = modPCast (by omega : 1 ≤ m) (shiftArg p c m k (addTopDigit hp hm y j)) by
          rw [hshift_digit j, map_add, modPCast_topDigit_zero hm j, add_zero]) ▸ h.map (modPCast (by omega : 1 ≤ m)).toMonoidHom
    change g (addTopDigit hp hm y j) * star (shiftedTildeOp p c m k g (addTopDigit hp hm y j)) = 0
    unfold shiftedTildeOp; rw [dite_eq_right hnu, star_zero, mul_zero]

private lemma neg_one_not_in_h1_of_odd_ord {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    [NeZero p] [NeZero (p ^ 1)] (hodd : Odd (ordTwoModPow p 1 hp_odd)) : ∀ j : ℕ, (2 : ZMod p) ^ j ≠ -1 := fun j hj => by
  have : Fact p.Prime := ⟨hp⟩
  have h2j : (2 : ZMod p) ^ (2 * j) = 1 := by rw [show 2 * j = j * 2 by ring, pow_mul, hj]; norm_num
  have hdvd_j : ordTwoModPow p 1 hp_odd ∣ j := (Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left ((two_pow_mod_p_eq_one_iff_ord_dvd hp_odd).mp h2j)
  exact (show IsUnit (2 : ZMod p) by simpa [pow_one] using isUnit_two_pow_mod_p hp_odd 1).ne_zero
    (by linear_combination ((two_pow_mod_p_eq_one_iff_ord_dvd hp_odd).mpr hdvd_j).symm.trans hj)

/-- **Pillar 1 (general odd-order coset fibre vanishing):** exact zero fibre inner product
and zero `shiftAutocorrRho` for every non-Wieferich odd prime with `Odd (ord_p(2))` (e.g. `p = 7, 23`). -/
theorem odd_ord_coset_fibre_vanishing_all_r {p m : ℕ} {c : ℤ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hm : 2 ≤ m) (hc : ¬ ((p : ℤ) ∣ c)) (w : ℝ)
    [NeZero p] [NeZero (p ^ 1)] [NeZero (p ^ 2)] [NeZero (p ^ m)] [NeZero (p ^ (m + 1))]
    (hnw : ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1)) (hodd : Odd (ordTwoModPow p 1 hp_odd))
    (k₀ : ZMod p) (hk₀ : k₀ ≠ 0) {u : (ZMod (p ^ m))ˣ → ℂ} (hu : inHyperbolaSector hp hm k₀ u)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ p - 1) :
    let g := kpOp p c m hp hp_odd hc w u
    (∀ y : (ZMod (p ^ (m + 1)))ˣ, fibreShiftIP (c := c) hp hp_odd (by omega : 2 ≤ m + 1) g y r = 0) ∧
    haarInner g (shiftedTildeOp p c (m + 1) (r * ordTwoModPow p 1 hp_odd) g) = 0 ∧
    shiftAutocorrRho p c (m + 1) (r * ordTwoModPow p 1 hp_odd) g = 0 := by
  have : Fact p.Prime := ⟨hp⟩; intro g
  obtain ⟨hsupp, hmodes⟩ := kpOp_maps_sector_to_c_mul_h1_and_hyperbola_modes hp hp_odd hm hc w k₀ hu
  have hc_ne : (c : ZMod p) ≠ 0 := fun h0 => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
  have hfib : ∀ y : (ZMod (p ^ (m + 1)))ˣ, fibreShiftIP (c := c) hp hp_odd (by omega : 2 ≤ m + 1) g y r = 0 := fun y => by
    set k := r * ordTwoModPow p 1 hp_odd
    by_cases hgy : inCMulH1 hp_odd c (modPCast (by omega : 1 ≤ m + 1) (y : ZMod (p ^ (m + 1))))
    · by_cases hys_ch1 : IsUnit (shiftArg p c (m + 1) k y) ∧ inCMulH1 hp_odd c (modPCast (by omega : 1 ≤ m + 1) (shiftArg p c (m + 1) k y))
      · refine fibre_parseval_vanishes_unless_resonant hp hp_odd (by omega : 2 ≤ m + 1) hc k₀ hk₀ g hmodes y r fun ys hys => ⟨?_, ?_⟩
        · intro hmod
          have hq_ne := shiftQuot_ne_zero_mod_p_of_non_wieferich hp hp_odd hnw hr1 hr2
          have h1 := congrArg (modPCast (by omega : 1 ≤ m + 1)) hys; unfold shiftArg shiftQuot at h1
          rw [map_add, map_mul, map_mul, map_natCast, map_intCast, map_pow, modPCast_two (by omega : 1 ≤ m + 1),
            show (2 : ZMod p) ^ k = 1 by dsimp [k]; rw [mul_comm, pow_mul, two_pow_ordTwoModPow_one_mod_p hp_odd, one_pow], one_mul, hmod] at h1
          rw [show (((2 ^ k - 1) / p : ℕ) : ZMod p) = ((shiftQuot p 1 k : ZMod (p ^ 1)).val : ZMod p) by
            unfold shiftQuot; rw [ZMod.val_natCast, pow_one, ZMod.natCast_mod]] at h1
          exact mul_ne_zero hq_ne hc_ne (by linear_combination h1)
        · intro hneg
          obtain ⟨j₁, _, hj1⟩ := hgy; obtain ⟨j₂, _, hj2⟩ := hys_ch1.2; rw [hys] at hj2; rw [hj1, hj2] at hneg
          have hpow : (2 : ZMod p) ^ j₂ = -(2 : ZMod p) ^ j₁ := mul_left_cancel₀ hc_ne (by linear_combination hneg)
          exact neg_one_not_in_h1_of_odd_ord hp hp_odd hodd (j₂ + (ordTwoModPow p 1 hp_odd - j₁ % ordTwoModPow p 1 hp_odd))
            (by rw [pow_add, hpow, neg_mul, ← pow_add, two_pow_inv_mod_p_dvd hp_odd j₁])
      · unfold fibreShiftIP; rw [Finset.sum_eq_zero, mul_zero]; intro j _
        have hshift_mod : modPCast (by omega : 1 ≤ m + 1) (shiftArg p c (m + 1) k (addTopDigit hp (by omega : 2 ≤ m + 1) y j)) =
            modPCast (by omega : 1 ≤ m + 1) (shiftArg p c (m + 1) k y) := by
          unfold shiftArg; rw [addTopDigit_val, mul_add, ← add_assoc, map_add, map_mul, modPCast_topDigit_zero (by omega : 2 ≤ m + 1) j, mul_zero, add_zero]
        have hst0 : shiftedTildeOp p c (m + 1) k g (addTopDigit hp (by omega : 2 ≤ m + 1) y j) = 0 := by
          unfold shiftedTildeOp; split_ifs with hu_j
          · by_contra hne; have hmem := hsupp hu_j.unit hne; rw [hu_j.unit_spec, hshift_mod] at hmem
            exact hys_ch1 ⟨isUnit_of_modPCast_isUnit hp (by omega : 1 ≤ m + 1) (hshift_mod ▸ hu_j.map (modPCast (by omega : 1 ≤ m + 1)).toMonoidHom), hmem⟩
          · rfl
        change g _ * star (shiftedTildeOp p c (m + 1) k g _) = 0; rw [hst0, star_zero, mul_zero]
    · unfold fibreShiftIP; rw [Finset.sum_eq_zero, mul_zero]; intro j _
      have hg0 : g (addTopDigit hp (by omega : 2 ≤ m + 1) y j) = 0 := by
        by_contra hne; have := hsupp _ hne; rw [modPCast_addTopDigit hp (by omega : 2 ≤ m + 1) y j] at this; exact hgy this
      rw [hg0, zero_mul]
  have hip : haarInner g (shiftedTildeOp p c (m + 1) (r * ordTwoModPow p 1 hp_odd) g) = 0 := by
    have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
    have hsum : ∑ y : (ZMod (p ^ (m + 1)))ˣ, g y * star (shiftedTildeOp p c (m + 1) (r * ordTwoModPow p 1 hp_odd) g y) =
        ∑ y : (ZMod (p ^ (m + 1)))ˣ, fibreShiftIP (c := c) hp hp_odd (by omega : 2 ≤ m + 1) g y r := by
      unfold fibreShiftIP; rw [← Finset.mul_sum, Finset.sum_comm]
      have hinv : ∀ j : ZMod p, ∑ y : (ZMod (p ^ (m + 1)))ˣ,
          g (addTopDigit hp (by omega : 2 ≤ m + 1) y j) * star (shiftedTildeOp p c (m + 1) (r * ordTwoModPow p 1 hp_odd) g (addTopDigit hp (by omega : 2 ≤ m + 1) y j)) =
          ∑ z : (ZMod (p ^ (m + 1)))ˣ, g z * star (shiftedTildeOp p c (m + 1) (r * ordTwoModPow p 1 hp_odd) g z) := fun j =>
        Fintype.sum_equiv { toFun := fun y => addTopDigit hp (by omega : 2 ≤ m + 1) y j
                            invFun := fun z => addTopDigit hp (by omega : 2 ≤ m + 1) z (-j)
                            left_inv := fun y => by dsimp only; rw [addTopDigit_add, add_neg_cancel, addTopDigit_zero]
                            right_inv := fun z => by dsimp only; rw [addTopDigit_add, neg_add_cancel, addTopDigit_zero] } _ _ (fun _ => rfl)
      simp_rw [hinv, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hp_ne, one_mul]
    unfold haarInner; rw [hsum, Finset.sum_eq_zero fun y _ => hfib y, mul_zero]
  have hrho : shiftAutocorrRho p c (m + 1) (r * ordTwoModPow p 1 hp_odd) g = 0 := by
    have hst : star (haarInner g (shiftedTildeOp p c (m + 1) (r * ordTwoModPow p 1 hp_odd) g)) =
        haarInner (shiftedTildeOp p c (m + 1) (r * ordTwoModPow p 1 hp_odd) g) g := by
      unfold haarInner; rw [star_mul', Complex.star_def, map_inv₀, Complex.conj_natCast, map_sum]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ => by rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm])
    unfold shiftAutocorrRho; rw [← hst, hip, star_zero, zero_div]
  exact ⟨hfib, hip, hrho⟩

/-- **Concrete `p = 7` theorem (`d₁ = 3`, odd, non-Wieferich):** exact zero fibre inner product
and zero lag energy across all `7 ∤ c`, all `m ≥ 2`, all `k₀ ≠ 0`, and all `1 ≤ r ≤ 6`. -/
theorem p7_exact_lag_energy_zero_all_sectors_and_m {m : ℕ} {c : ℤ}
    (hm : 2 ≤ m) (hc : ¬ ((7 : ℤ) ∣ c)) (w : ℝ) (k₀ : ZMod 7) (hk₀ : k₀ ≠ 0)
    {u : (ZMod (7 ^ m))ˣ → ℂ} (hu : inHyperbolaSector (by decide) hm k₀ u) :
    let g := kpOp 7 c m (by decide) (by decide) hc w u
    (∀ r ∈ Finset.Ico 1 7, ∀ y : (ZMod (7 ^ (m + 1)))ˣ, fibreShiftIP (c := c) (by decide) (by decide) (by omega : 2 ≤ m + 1) g y r = 0) ∧
    (∑ r ∈ Finset.Ico 1 7, ‖shiftAutocorrRho 7 c (m + 1) (r * ordTwoModPow 7 1 (by decide)) g‖ ^ 2) = 0 := by
  have hd1 : ordTwoModPow 7 1 (by decide) = 3 := by
    have : Fact (1 < 7 ^ 1) := ⟨by decide⟩; exact ordTwoModPow_eq_of_Ioo (by decide) (by decide) (by decide) (by decide)
  have hres := fun r (hr : r ∈ Finset.Ico 1 7) =>
    odd_ord_coset_fibre_vanishing_all_r (p := 7) (by decide) (by decide) hm hc w (by decide)
      (by rw [hd1]; exact ⟨1, rfl⟩) k₀ hk₀ hu (Finset.mem_Ico.mp hr).1 (by have := (Finset.mem_Ico.mp hr).2; omega)
  exact ⟨fun r hr => (hres r hr).1, Finset.sum_eq_zero fun r hr => by rw [(hres r hr).2.2, norm_zero, sq, mul_zero]⟩

end

end CollatzAnalytic.PadicTopDigitHyperbolaSectorsBase

/- APAF Bioinformatics | PadicTopDigitHyperbolaSectorsBase.lean | Approved | 2026-12-29 -/
