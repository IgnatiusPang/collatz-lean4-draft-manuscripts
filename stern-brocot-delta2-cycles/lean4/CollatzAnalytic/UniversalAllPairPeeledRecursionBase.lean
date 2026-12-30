/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.ShiftedPrefixNonMatchAndA1ParityRuleBase

/-!
# Universal All-Pair Peeled Recursion and `c ≡ 2 (mod 3)` Two-Scaling (`SB-737` File 3 of 4)

Unconditional, non-closing finite-ring recursion, exact `c ≡ 2 (mod 3)` two-scaling bijection,
sharpness counterexample at `c = 1`, and infinite residue-proliferation families for `p = 3`
shifted-prefix primitive-frequency sums (`collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`; zero `MeasureTheory`, zero `Padic`, zero legacy hub imports,
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`).
-/

namespace CollatzAnalytic.UniversalAllPairPeeledRecursionBase

noncomputable section

open scoped BigOperators
open CollatzAnalytic.ShiftedPrefixNonMatchAndA1ParityRuleBase

/-! ## 1. `3`-Adic Primitives, Embedding, and Kernel -/
/-- `2` as a unit in `ZMod (3 ^ k)`, reusing `twoUnitPow` from `SB-736`. -/
def twoU3 (k : ℕ) : (ZMod (3 ^ k))ˣ := twoUnitPow 3 k (by decide)
/-- Shifted-prefix pair difference at `p = 3, Δ = 1`: `c + 2^(1 - a₁) - 2^(-a')` in `ZMod (3^k)`. -/
def peeledDiff (k : ℕ) (c : ℤ) (a₁ a' : ℕ) : ZMod (3 ^ k) := shiftedPairDiff 3 k (by decide) c 1 a₁ a'
/-- Next integer shift `Δ_next = 1 + a' - a₁` without `Nat` truncation. -/
def peeledNextShift (a₁ a' : ℕ) : ℤ := (1 : ℤ) + (a' : ℤ) - (a₁ : ℤ)
/-- Effective shifted residue `c_eff` in `ZMod (3 ^ k)` for a parent slice at level `k + 1`. -/
def peeledCEff (k : ℕ) (c_next : ℤ) (a₁ a' : ℕ) : ZMod (3 ^ k) :=
  if 0 ≤ peeledNextShift a₁ a' then ((twoU3 k ^ (a' : ℤ) : (ZMod (3 ^ k))ˣ) : ZMod (3 ^ k)) * (c_next : ZMod (3 ^ k))
  else -(((twoU3 k ^ ((a₁ : ℤ) - 1) : (ZMod (3 ^ k))ˣ) : ZMod (3 ^ k)) * (c_next : ZMod (3 ^ k)))
/-- Downward reduction homomorphism `ZMod (3 ^ (k + 1)) →+* ZMod (3 ^ k)`. -/
def castDown3 (k : ℕ) : ZMod (3 ^ (k + 1)) →+* ZMod (3 ^ k) := ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k))
/-- Multiplication-by-`3` lift `ZMod (3 ^ k) → ZMod (3 ^ (k + 1))`. -/
def mul3Val (k : ℕ) (x : ZMod (3 ^ k)) : ZMod (3 ^ (k + 1)) := ((3 * x.val : ℕ) : ZMod (3 ^ (k + 1)))
/-- Integer primitive-frequency kernel `3^k * [x = 0] - 3^(k - 1) * [3^(k - 1) ∣ x.val]`. -/
def primKernel (k : ℕ) (x : ZMod (3 ^ k)) : ℤ :=
  (if x = 0 then (3 ^ k : ℤ) else 0) - (if 3 ^ (k - 1) ∣ x.val then (3 ^ (k - 1) : ℤ) else 0)
/-- Records the definitional unfolding of `peeledDiff`. -/
private lemma peeledDiff_eq (k : ℕ) (c : ℤ) (a₁ a' : ℕ) :
    peeledDiff k c a₁ a' = (c : ZMod (3 ^ k)) + ((twoU3 k ^ ((1 : ℤ) - (a₁ : ℤ)) : (ZMod (3 ^ k))ˣ) : ZMod (3 ^ k)) -
      ((twoU3 k ^ (-(a' : ℤ)) : (ZMod (3 ^ k))ˣ) : ZMod (3 ^ k)) := rfl
private lemma twoU3_zpow_mul (k : ℕ) (m n : ℤ) :
    ((twoU3 k ^ m : (ZMod (3 ^ k))ˣ) : ZMod (3 ^ k)) * ((twoU3 k ^ n : (ZMod (3 ^ k))ˣ) : ZMod (3 ^ k)) =
      ((twoU3 k ^ (m + n) : (ZMod (3 ^ k))ˣ) : ZMod (3 ^ k)) := by rw [← Units.val_mul, ← zpow_add]
private lemma dvd_val_iff_castHom {N d : ℕ} [NeZero N] (hd : d ∣ N) (y : ZMod N) :
    d ∣ y.val ↔ ZMod.castHom hd (ZMod d) y = 0 := by
  rw [show ZMod.castHom hd (ZMod d) y = ((y.val : ℕ) : ZMod d) by
    conv_lhs => rw [← ZMod.natCast_zmod_val y]; exact map_natCast _ y.val, ZMod.natCast_eq_zero_iff]
private lemma unit_mul_eq_zero_iff {R : Type*} [CommRing R] (u : Rˣ) (x : R) :
    (u : R) * x = 0 ↔ x = 0 :=
  ⟨fun h => by simpa [← mul_assoc] using congrArg ((↑u⁻¹ : R) * ·) h, fun h => by simp [h]⟩
private lemma castHom_twoU3 {k d : ℕ} (hd : d ∣ 3 ^ k) (n : ℤ) :
    ZMod.castHom hd (ZMod d) ((twoU3 k ^ n : (ZMod (3 ^ k))ˣ) : ZMod (3 ^ k)) =
      (((Units.map (ZMod.castHom hd (ZMod d)).toMonoidHom (twoU3 k)) ^ n : (ZMod d)ˣ) : ZMod d) :=
  congrArg (fun v : (ZMod d)ˣ => (v : ZMod d))
    (map_zpow (Units.map (ZMod.castHom hd (ZMod d)).toMonoidHom) (twoU3 k) n)
private lemma castHom3_twoU3 {k : ℕ} (hk : 1 ≤ k) (n : ℤ) :
    ZMod.castHom (dvd_pow_self 3 (by omega : k ≠ 0)) (ZMod 3)
      ((twoU3 k ^ n : (ZMod (3 ^ k))ˣ) : ZMod (3 ^ k)) =
    ((twoUnitModP 3 (by decide) ^ n : (ZMod 3)ˣ) : ZMod 3) := by
  rw [castHom_twoU3, show Units.map (ZMod.castHom (dvd_pow_self 3 (by omega : k ≠ 0)) (ZMod 3)).toMonoidHom
      (twoU3 k) = twoUnitModP 3 (by decide) by ext; exact map_ofNat (ZMod.castHom _ (ZMod 3)) 2]
private lemma twoUnit_inv_zmod {m : ℕ} (u : (ZMod m)ˣ) (v : ZMod m) (h : (u : ZMod m) * v = 1) :
    ((u ^ (-1 : ℤ) : (ZMod m)ˣ) : ZMod m) = v := by
  rw [zpow_neg_one]
  calc ((u⁻¹ : (ZMod m)ˣ) : ZMod m) = ((u⁻¹ : (ZMod m)ˣ) : ZMod m) * ((u : ZMod m) * v) := by rw [h, mul_one]
    _ = v := by rw [← mul_assoc, Units.inv_mul, one_mul]

/-- Exact identification of `primKernel` with the `primFreqs 3 k` Ramanujan exponential sum. -/
theorem ramanujan_primFreqs_three_eq_primKernel {k : ℕ} (hk : 1 ≤ k) (x : ZMod (3 ^ k)) :
    ∑ ξ ∈ primFreqs 3 k, ePrimePow 3 k ((ξ.val : ℤ) * (x.val : ℤ)) = (primKernel k x : ℂ) := by
  have hp : Nat.Prime 3 := by decide
  have hpos : 0 < 3 ^ k := pow_pos hp.pos k
  have : NeZero (3 ^ k) := ⟨hpos.ne'⟩
  have hsplit := sum_prim_add_sum_div hp (k := k) (x.val : ℤ)
  have hfull : ∑ j ∈ Finset.range (3 ^ k),
      Complex.exp (2 * Real.pi * Complex.I * (((j : ℕ) : ℂ) * ((x.val : ℤ) : ℂ)) / ((3 ^ k : ℕ) : ℂ)) =
      if x = 0 then (3 ^ k : ℂ) else 0 := by
    by_cases hx : x = 0
    · subst hx; simp [Finset.sum_const, Finset.card_range]
    · rw [ite_eq_right hx]; exact geom_sum_exp_div_eq_zero hpos (x.val : ℤ) fun hd =>
        hx ((ZMod.val_eq_zero x).mp (Nat.eq_zero_of_dvd_of_lt (by exact_mod_cast hd) x.val_lt))
  have hdiv : ∑ ξ ∈ divFreqs 3 k, ePrimePow 3 k ((ξ.val : ℤ) * (x.val : ℤ)) =
      if 3 ^ (k - 1) ∣ x.val then (3 ^ (k - 1) : ℂ) else 0 := by
    have hpk : 3 ^ k = 3 * 3 ^ (k - 1) := by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hm : 0 < 3 ^ (k - 1) := pow_pos hp.pos (k - 1)
    unfold divFreqs; rw [Finset.sum_image (fun _ ha _ hb hab => by
      have hv := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1),
           ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)] at hv)]
    have hbij : ∑ j ∈ (Finset.range (3 ^ k)).filter (fun j => 3 ∣ j),
        ePrimePow 3 k (((j : ZMod (3 ^ k)).val : ℤ) * (x.val : ℤ)) =
      ∑ m ∈ Finset.range (3 ^ (k - 1)), Complex.exp
        (2 * Real.pi * Complex.I * (((m : ℕ) : ℂ) * ((x.val : ℤ) : ℂ)) / ((3 ^ (k - 1) : ℕ) : ℂ)) :=
      Finset.sum_bij (fun j _ => j / 3)
        (fun j hj => Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr
          (by rw [mul_comm, ← hpk]; exact Finset.mem_range.mp (Finset.mem_filter.mp hj).1)))
        (fun j₁ h₁ j₂ h₂ h => by rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h₁).2,
          ← Nat.mul_div_cancel' (Finset.mem_filter.mp h₂).2, h])
        (fun m hm => ⟨3 * m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
          rw [hpk]; exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hm) hp.pos),
          dvd_mul_right 3 m⟩, Nat.mul_div_cancel_left m hp.pos⟩)
        (fun j hj => by
          have h3 : (j : ℂ) = 3 * ((j / 3 : ℕ) : ℂ) := by exact_mod_cast (Nat.mul_div_cancel' (Finset.mem_filter.mp hj).2).symm
          have hpkc : (3 : ℂ) ^ k = 3 * (3 : ℂ) ^ (k - 1) := by exact_mod_cast hpk
          unfold ePrimePow; rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)]
          push_cast; rw [h3, hpkc]; congr 1; field_simp)
    rw [hbij]; by_cases hd : 3 ^ (k - 1) ∣ x.val
    · rw [ite_eq_left hd]; rcases hd with ⟨q, hq⟩
      rw [Finset.sum_congr rfl fun m _ => by
        have hne : ((3 ^ (k - 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        have hxc : ((x.val : ℤ) : ℂ) = ((3 ^ (k - 1) : ℕ) : ℂ) * (q : ℂ) := by exact_mod_cast hq
        rw [show 2 * Real.pi * Complex.I * (((m : ℕ) : ℂ) * ((x.val : ℤ) : ℂ)) / ((3 ^ (k - 1) : ℕ) : ℂ) =
          ((m * q : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by rw [hxc]; push_cast; field_simp [hne],
          Complex.exp_nat_mul_two_pi_mul_I]]; simp [Finset.sum_const, Finset.card_range]
    · rw [ite_eq_right hd]; exact geom_sum_exp_div_eq_zero hm (x.val : ℤ) fun h => hd (by exact_mod_cast h)
  rw [hfull, hdiv] at hsplit; unfold primKernel; rw [eq_sub_of_add_eq hsplit]; split_ifs <;> simp
lemma castDown3_twoU3 (k : ℕ) (n : ℤ) :
    castDown3 k ((twoU3 (k + 1) ^ n : (ZMod (3 ^ (k + 1)))ˣ) : ZMod (3 ^ (k + 1))) =
      ((twoU3 k ^ n : (ZMod (3 ^ k))ˣ) : ZMod (3 ^ k)) :=
  (castHom_twoU3 (pow_dvd_pow 3 (Nat.le_succ k)) n).trans (by
    rw [show Units.map (ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k))).toMonoidHom
      (twoU3 (k + 1)) = twoU3 k by ext; exact map_ofNat (ZMod.castHom _ (ZMod (3 ^ k))) 2])
lemma mul3Val_castDown {k : ℕ} (y : ZMod (3 ^ (k + 1))) : mul3Val k (castDown3 k y) = 3 * y := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have : NeZero (3 ^ (k + 1)) := ⟨pow_ne_zero (k + 1) (by decide)⟩
  have hcd : (castDown3 k y).val = y.val % 3 ^ k := by
    rw [show castDown3 k y = ((y.val : ℕ) : ZMod (3 ^ k)) by
      conv_lhs => rw [← ZMod.natCast_zmod_val y]; exact map_natCast _ y.val, ZMod.val_natCast]
  have hcalc : 3 * y.val = 3 * (y.val % 3 ^ k) + 3 ^ (k + 1) * (y.val / 3 ^ k) := by
    calc 3 * y.val = 3 * (3 ^ k * (y.val / 3 ^ k) + y.val % 3 ^ k) := by rw [Nat.div_add_mod]
      _ = 3 * (y.val % 3 ^ k) + (3 * 3 ^ k) * (y.val / 3 ^ k) := by ring
      _ = 3 * (y.val % 3 ^ k) + 3 ^ (k + 1) * (y.val / 3 ^ k) := by rw [(pow_succ' 3 k).symm]
  unfold mul3Val; rw [hcd, (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by
    change (3 * (y.val % 3 ^ k)) % 3 ^ (k + 1) = (3 * y.val) % 3 ^ (k + 1)
    rw [hcalc, Nat.add_mul_mod_self_left])]; push_cast; rw [ZMod.natCast_zmod_val]
private lemma mul3Val_add {k : ℕ} (x y : ZMod (3 ^ k)) : mul3Val k (x + y) = mul3Val k x + mul3Val k y := by
  obtain ⟨x', rfl⟩ := ZMod.castHom_surjective (pow_dvd_pow 3 (Nat.le_succ k)) x
  obtain ⟨y', rfl⟩ := ZMod.castHom_surjective (pow_dvd_pow 3 (Nat.le_succ k)) y
  rw [← map_add (ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)))]
  change mul3Val k (castDown3 k (x' + y')) = mul3Val k (castDown3 k x') + mul3Val k (castDown3 k y')
  rw [mul3Val_castDown, mul3Val_castDown, mul3Val_castDown, mul_add]
private lemma mul3Val_sub {k : ℕ} (x y : ZMod (3 ^ k)) : mul3Val k (x - y) = mul3Val k x - mul3Val k y := by
  obtain ⟨x', rfl⟩ := ZMod.castHom_surjective (pow_dvd_pow 3 (Nat.le_succ k)) x
  obtain ⟨y', rfl⟩ := ZMod.castHom_surjective (pow_dvd_pow 3 (Nat.le_succ k)) y
  rw [← map_sub (ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)))]
  change mul3Val k (castDown3 k (x' - y')) = mul3Val k (castDown3 k x') - mul3Val k (castDown3 k y')
  rw [mul3Val_castDown, mul3Val_castDown, mul3Val_castDown, mul_sub]
private lemma mul3Val_intCast {k : ℕ} (z : ℤ) : mul3Val k (z : ZMod (3 ^ k)) = 3 * (z : ZMod (3 ^ (k + 1))) := by
  rw [← show castDown3 k (z : ZMod (3 ^ (k + 1))) = (z : ZMod (3 ^ k)) from map_intCast _ z, mul3Val_castDown]
private lemma mul3Val_natCast {k : ℕ} (n : ℕ) : mul3Val k (n : ZMod (3 ^ k)) = 3 * (n : ZMod (3 ^ (k + 1))) := by
  rw [← show castDown3 k (n : ZMod (3 ^ (k + 1))) = (n : ZMod (3 ^ k)) from map_natCast _ n, mul3Val_castDown]
private lemma mul3Val_twoU3_mul {k : ℕ} (n : ℤ) (x : ZMod (3 ^ k)) :
    mul3Val k (((twoU3 k ^ n : (ZMod (3 ^ k))ˣ) : ZMod (3 ^ k)) * x) =
      ((twoU3 (k + 1) ^ n : (ZMod (3 ^ (k + 1)))ˣ) : ZMod (3 ^ (k + 1))) * mul3Val k x := by
  obtain ⟨x', rfl⟩ := ZMod.castHom_surjective (pow_dvd_pow 3 (Nat.le_succ k)) x
  change mul3Val k (((twoU3 k ^ n : (ZMod (3 ^ k))ˣ) : ZMod (3 ^ k)) * castDown3 k x') =
    ((twoU3 (k + 1) ^ n : (ZMod (3 ^ (k + 1)))ˣ) : ZMod (3 ^ (k + 1))) * mul3Val k (castDown3 k x')
  rw [← castDown3_twoU3 k n, ← map_mul, mul3Val_castDown, mul3Val_castDown]; ring
lemma mul3Val_injective {k : ℕ} : Function.Injective (mul3Val k) := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have : NeZero (3 ^ (k + 1)) := ⟨pow_ne_zero (k + 1) (by decide)⟩
  intro x y hxy; have hv := congrArg ZMod.val (show mul3Val k (x - y) = 0 by rw [mul3Val_sub, hxy, sub_self])
  rw [ZMod.val_zero] at hv; unfold mul3Val at hv
  rw [ZMod.val_natCast_of_lt (by calc 3 * (x - y).val < 3 * 3 ^ k := Nat.mul_lt_mul_of_pos_left (x - y).val_lt (by decide)
    _ = 3 ^ (k + 1) := by rw [pow_succ'])] at hv
  exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp (by omega))
lemma primKernel_mul_unit {k : ℕ} (u : (ZMod (3 ^ k))ˣ) (x : ZMod (3 ^ k)) :
    primKernel k ((u : ZMod (3 ^ k)) * x) = primKernel k x := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have hd : 3 ^ (k - 1) ∣ 3 ^ k := pow_dvd_pow 3 (Nat.sub_le k 1)
  have hdvd : 3 ^ (k - 1) ∣ ((u : ZMod (3 ^ k)) * x).val ↔ 3 ^ (k - 1) ∣ x.val := by
    rw [dvd_val_iff_castHom hd, dvd_val_iff_castHom hd, map_mul]
    exact unit_mul_eq_zero_iff (Units.map (ZMod.castHom hd (ZMod (3 ^ (k - 1)))).toMonoidHom u) _
  unfold primKernel; simp only [unit_mul_eq_zero_iff u x, hdvd]
lemma primKernel_mul3Val {k : ℕ} (hk : 1 ≤ k) (x : ZMod (3 ^ k)) :
    primKernel (k + 1) (mul3Val k x) = 3 * primKernel k x := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have : NeZero (3 ^ (k + 1)) := ⟨pow_ne_zero (k + 1) (by decide)⟩
  have hval : (mul3Val k x).val = 3 * x.val := ZMod.val_natCast_of_lt (by
    calc 3 * x.val < 3 * 3 ^ k := Nat.mul_lt_mul_of_pos_left x.val_lt (by decide)
      _ = 3 ^ (k + 1) := by rw [pow_succ'])
  have h0 : mul3Val k x = 0 ↔ x = 0 := by rw [← ZMod.val_eq_zero, ← ZMod.val_eq_zero, hval]; omega
  have hpow : (3 : ℕ) ^ k = 3 * 3 ^ (k - 1) := by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hpowZ : (3 : ℤ) ^ k = 3 * (3 : ℤ) ^ (k - 1) := by exact_mod_cast hpow
  have hdvd : 3 ^ k ∣ (mul3Val k x).val ↔ 3 ^ (k - 1) ∣ x.val := by
    rw [hval]; exact (⟨fun h => dvd_trans (dvd_of_eq hpow.symm) h, fun h => dvd_trans (dvd_of_eq hpow) h⟩ :
      3 ^ k ∣ 3 * x.val ↔ 3 * 3 ^ (k - 1) ∣ 3 * x.val).trans (Nat.mul_dvd_mul_iff_left (by decide))
  unfold primKernel; rw [show k + 1 - 1 = k by omega]; simp only [h0, hdvd, pow_succ', hpowZ]
  by_cases hx : x = 0 <;> by_cases hd : 3 ^ (k - 1) ∣ x.val <;> simp only [hx, hd, ZMod.val_zero, dvd_zero, ↓reduceIte] <;> ring
lemma primKernel_eq_zero_of_not_dvd_three {k : ℕ} (hk : 2 ≤ k) {x : ZMod (3 ^ k)}
    (hnd : ¬ 3 ∣ x.val) : primKernel k x = 0 := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  unfold primKernel; simp [show x ≠ 0 from fun h => hnd (by rw [h, ZMod.val_zero]; exact dvd_zero 3),
    show ¬ 3 ^ (k - 1) ∣ x.val from fun hd => hnd (dvd_trans (dvd_pow_self 3 (by omega)) hd)]

/-! ## 2. Shifted-Prefix Words, Truncated Weights, and Raw/Normalised Sums -/
/-- All length-`k` lists of positive natural numbers summing to `t`. -/
def validWords : ℕ → ℕ → Finset (List ℕ)
  | 0, 0 => {[]} | 0, _ + 1 => ∅
  | k + 1, t => (Finset.Icc 1 t).biUnion fun a => (validWords k (t - a)).image (fun rest => a :: rest)
private lemma list_len_le_sum {l : List ℕ} (hp : ∀ a ∈ l, 1 ≤ a) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a r ih => have := hp a List.mem_cons_self; have := ih fun x hx => hp x (List.mem_cons_of_mem a hx)
                   simp only [List.length_cons, List.sum_cons]; omega
lemma mem_validWords_iff {k t : ℕ} {l : List ℕ} :
    l ∈ validWords k t ↔ l.length = k ∧ (∀ a ∈ l, 1 ≤ a) ∧ l.sum = t := by
  induction k generalizing t l with
  | zero => cases t with
    | zero => exact ⟨fun h => by simp [validWords] at h; subst h; simp,
        fun ⟨hl, _⟩ => by simp [validWords, List.eq_nil_of_length_eq_zero hl]⟩
    | succ _ => exact ⟨fun h => by simp [validWords] at h,
        fun ⟨hl, _, hs⟩ => by rw [List.eq_nil_of_length_eq_zero hl] at hs; simp at hs⟩
  | succ _ ih =>
    simp only [validWords, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
    exact ⟨fun ⟨a, ⟨ha1, _⟩, rest, hrest, h⟩ => by
      subst h; rcases ih.mp hrest with ⟨hl, hp, hs⟩
      exact ⟨by simp [hl], fun x hx => (List.mem_cons.mp hx).elim (· ▸ ha1) (hp x), by simp [hs]; omega⟩,
      fun ⟨hl, hp, hs⟩ => by cases l with
        | nil => simp at hl
        | cons a rest => simp only [List.length_cons, Nat.succ.injEq, List.sum_cons] at hl hs
                         exact ⟨a, ⟨hp a List.mem_cons_self, by omega⟩, rest,
                           ih.mpr ⟨hl, fun x hx => hp x (List.mem_cons_of_mem a hx), by omega⟩, rfl⟩⟩
lemma validWords_eq_empty_of_lt {k t : ℕ} (h : t < k) : validWords k t = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hl => by
    rcases mem_validWords_iff.mp hl with ⟨_, hp, _⟩; have := list_len_le_sum hp; omega
lemma sum_validWords_succ {α : Type*} [AddCommMonoid α] (k t : ℕ) (f : List ℕ → α) :
    ∑ l ∈ validWords (k + 1) t, f l = ∑ a ∈ Finset.Icc 1 t, ∑ rest ∈ validWords k (t - a), f (a :: rest) := by
  change ∑ l ∈ (Finset.Icc 1 t).biUnion (fun a => (validWords k (t - a)).image (fun rest => a :: rest)), f l = _
  rw [Finset.sum_biUnion (fun _ _ _ _ hab => Finset.disjoint_left.mpr fun _ h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
    exact hab (List.cons.inj h).1.symm)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_image fun _ _ _ _ h => (List.cons.inj h).2
/-- Outer-to-inner `3`-adic shifted-prefix residue `z(a :: rest) = 2^(-a) * (1 + 3 * z(rest))`. -/
def wordZ (k : ℕ) : List ℕ → ZMod (3 ^ k)
  | [] => 0 | a :: rest => ((twoU3 k ^ (-(a : ℤ)) : (ZMod (3 ^ k))ˣ) : ZMod (3 ^ k)) * (1 + 3 * wordZ k rest)
lemma castDown3_wordZ (k : ℕ) (l : List ℕ) : castDown3 k (wordZ (k + 1) l) = wordZ k l := by
  induction l with
  | nil => simp [wordZ] | cons _ _ ih => simp only [wordZ, map_mul, map_add, map_one, map_ofNat, castDown3_twoU3, ih]
lemma three_mul_wordZ (k : ℕ) (l : List ℕ) : 3 * wordZ (k + 1) l = mul3Val k (wordZ k l) := by
  rw [← castDown3_wordZ k l, mul3Val_castDown]
/-- Truncated geometric tail weight `∑_{n = max k s}^{s_cap} w^(n - k)`. -/
def sufW (k : ℕ) (w : ℚ) (s_cap s : ℕ) : ℚ := ∑ n ∈ Finset.Icc (max k s) s_cap, w ^ (n - k)
private lemma sum_Icc_shift_sub {α : Type*} [AddCommMonoid α] (a b m : ℕ) (ha : 1 ≤ a)
    (f g : ℕ → α) (hfg : ∀ n, a + m ≤ n → n ≤ b → f n = g (n - m)) :
    ∑ n ∈ Finset.Icc (a + m) b, f n = ∑ j ∈ Finset.Icc a (b - m), g j :=
  Finset.sum_bij (fun n _ => n - m)
    (fun _ hn => by simp only [Finset.mem_Icc] at hn ⊢; exact ⟨by omega, by omega⟩)
    (fun _ h1 _ h2 h => by simp only [Finset.mem_Icc] at h1 h2; omega)
    (fun j hj => by simp only [Finset.mem_Icc] at hj; exact ⟨j + m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun n hn => by simp only [Finset.mem_Icc] at hn; exact hfg n hn.1 hn.2)
lemma sufW_shift {k s_cap s m : ℕ} (hk : 1 ≤ k) (w : ℚ) (hks : k ≤ s) :
    sufW (k + 1) w s_cap (s + 1 + m) = w ^ m * sufW k w (s_cap - 1 - m) s := by
  unfold sufW; rw [max_eq_right (by omega), max_eq_right hks, Finset.mul_sum,
    show s + 1 + m = s + (1 + m) by omega, show s_cap - 1 - m = s_cap - (1 + m) by omega]
  exact sum_Icc_shift_sub s s_cap (1 + m) (by omega) _ _ fun n _ _ => by
    rw [show n - (k + 1) = m + (n - (1 + m) - k) by omega, pow_add]
/-- Raw primitive-frequency sum `S_{k, δ}^{(s_cap)}(c; w)`. -/
def rawS (k δ : ℕ) (c : ℤ) (w : ℚ) (s_cap : ℕ) : ℚ :=
  ∑ t₂ ∈ Finset.Icc k (s_cap - 1 - δ), sufW k w s_cap (t₂ + 1 + δ) *
    ∑ l₁ ∈ validWords k (t₂ + δ), ∑ l₂ ∈ validWords k t₂,
      (primKernel k ((c : ZMod (3 ^ k)) +
        ((twoU3 k ^ (δ : ℤ) : (ZMod (3 ^ k))ˣ) : ZMod (3 ^ k)) * wordZ k l₁ - wordZ k l₂) : ℚ)
/-- Normalised primitive-frequency sum `(3⁻¹ * (1 - w))^k * rawS k δ c w s_cap`. -/
def normedS (k δ : ℕ) (c : ℤ) (w : ℚ) (s_cap : ℕ) : ℚ := ((3 : ℚ)⁻¹ * (1 - w)) ^ k * rawS k δ c w s_cap
/-- Raw `(a₁, a')` peeled slice of `rawS (k + 1) 1 c w s_cap`. -/
def rawPairQ (k a₁ a' : ℕ) (c : ℤ) (w : ℚ) (s_cap : ℕ) : ℚ :=
  ∑ t₂ ∈ Finset.Icc (k + 1) (s_cap - 2), sufW (k + 1) w s_cap (t₂ + 2) *
    ∑ r₁ ∈ validWords k (t₂ + 1 - a₁), ∑ r₂ ∈ validWords k (t₂ - a'),
      (primKernel (k + 1) ((c : ZMod (3 ^ (k + 1))) +
        ((twoU3 (k + 1) ^ (1 : ℤ) : (ZMod (3 ^ (k + 1)))ˣ) : ZMod (3 ^ (k + 1))) *
          wordZ (k + 1) (a₁ :: r₁) - wordZ (k + 1) (a' :: r₂)) : ℚ)
/-- Normalised `(a₁, a')` peeled slice of `normedS (k + 1) 1 c w s_cap`. -/
def normedPairQ (k a₁ a' : ℕ) (c : ℤ) (w : ℚ) (s_cap : ℕ) : ℚ :=
  ((3 : ℚ)⁻¹ * (1 - w)) ^ (k + 1) * rawPairQ k a₁ a' c w s_cap

/-! ## 3. Universal All-Pair Peeled Recursion (Raw and Normalised) -/
private lemma diff_peel_factor {k a₁ a' : ℕ} {c : ℤ}
    (hdvd : 3 ∣ (peeledDiff (k + 1) c a₁ a').val) (r₁ r₂ : List ℕ) :
    (c : ZMod (3 ^ (k + 1))) + ((twoU3 (k + 1) ^ (1 : ℤ) : (ZMod (3 ^ (k + 1)))ˣ) : ZMod (3 ^ (k + 1))) *
        wordZ (k + 1) (a₁ :: r₁) - wordZ (k + 1) (a' :: r₂) =
    mul3Val k ((((peeledDiff (k + 1) c a₁ a').val / 3 : ℕ) : ZMod (3 ^ k)) +
      ((twoU3 k ^ ((1 : ℤ) - (a₁ : ℤ)) : (ZMod (3 ^ k))ˣ) : ZMod (3 ^ k)) * wordZ k r₁ -
      ((twoU3 k ^ (-(a' : ℤ)) : (ZMod (3 ^ k))ˣ) : ZMod (3 ^ k)) * wordZ k r₂) := by
  have : NeZero (3 ^ (k + 1)) := ⟨pow_ne_zero (k + 1) (by decide)⟩
  set u := twoU3 (k + 1)
  have hdiff_eq : mul3Val k (((peeledDiff (k + 1) c a₁ a').val / 3 : ℕ) : ZMod (3 ^ k)) =
      peeledDiff (k + 1) c a₁ a' := by
    rw [mul3Val_natCast]; conv_rhs =>
      rw [← ZMod.natCast_zmod_val (peeledDiff (k + 1) c a₁ a'), (Nat.mul_div_cancel' hdvd).symm]
    push_cast; rfl
  have hlhs : (c : ZMod (3 ^ (k + 1))) + ((u ^ (1 : ℤ) : (ZMod (3 ^ (k + 1)))ˣ) : ZMod (3 ^ (k + 1))) *
      wordZ (k + 1) (a₁ :: r₁) - wordZ (k + 1) (a' :: r₂) = peeledDiff (k + 1) c a₁ a' +
        ((u ^ ((1 : ℤ) - (a₁ : ℤ)) : (ZMod (3 ^ (k + 1)))ˣ) : ZMod (3 ^ (k + 1))) * (3 * wordZ (k + 1) r₁) -
        ((u ^ (-(a' : ℤ)) : (ZMod (3 ^ (k + 1)))ˣ) : ZMod (3 ^ (k + 1))) * (3 * wordZ (k + 1) r₂) := by
    rw [peeledDiff_eq]; simp only [wordZ]
    have hp := twoU3_zpow_mul (k + 1) 1 (-(a₁ : ℤ))
    rw [show (1 : ℤ) + -(a₁ : ℤ) = 1 - (a₁ : ℤ) by ring] at hp
    rw [show ((u ^ (1 : ℤ) : (ZMod (3 ^ (k + 1)))ˣ) : ZMod (3 ^ (k + 1))) *
        (((u ^ (-(a₁ : ℤ)) : (ZMod (3 ^ (k + 1)))ˣ) : ZMod (3 ^ (k + 1))) * (1 + 3 * wordZ (k + 1) r₁)) =
        ((u ^ ((1 : ℤ) - (a₁ : ℤ)) : (ZMod (3 ^ (k + 1)))ˣ) : ZMod (3 ^ (k + 1))) +
        ((u ^ ((1 : ℤ) - (a₁ : ℤ)) : (ZMod (3 ^ (k + 1)))ˣ) : ZMod (3 ^ (k + 1))) * (3 * wordZ (k + 1) r₁) by
          rw [← mul_assoc, hp, mul_add, mul_one]]; ring
  rw [hlhs, three_mul_wordZ, three_mul_wordZ, mul3Val_sub, mul3Val_add, hdiff_eq,
      mul3Val_twoU3_mul, mul3Val_twoU3_mul]

/-- **Universal All-Pair Peeled Recursion (Raw Primitive Sums).** -/
theorem universal_all_pair_peeled_recursion_raw
    {k a₁ a' : ℕ} (hk : 1 ≤ k) (ha₁ : 1 ≤ a₁) (hap : 1 ≤ a')
    (c : ℤ) (w : ℚ) (s_cap : ℕ) (hdvd : 3 ∣ (peeledDiff (k + 1) c a₁ a').val) :
    rawPairQ k a₁ a' c w s_cap = (3 : ℚ) * w ^ (min (a₁ - 1) a') *
      rawS k (peeledNextShift a₁ a').natAbs
        (peeledCEff k (((peeledDiff (k + 1) c a₁ a').val / 3 : ℕ) : ℤ) a₁ a').val
        w (s_cap - 1 - min (a₁ - 1) a') := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  set c_n : ℕ := (peeledDiff (k + 1) c a₁ a').val / 3
  set m_a : ℕ := min (a₁ - 1) a'
  set d : ℕ := (peeledNextShift a₁ a').natAbs
  have hkern : ∀ r₁ r₂ : List ℕ, primKernel (k + 1) ((c : ZMod (3 ^ (k + 1))) +
        ((twoU3 (k + 1) ^ (1 : ℤ) : (ZMod (3 ^ (k + 1)))ˣ) : ZMod (3 ^ (k + 1))) *
          wordZ (k + 1) (a₁ :: r₁) - wordZ (k + 1) (a' :: r₂)) =
      if 0 ≤ peeledNextShift a₁ a' then 3 * primKernel k (peeledCEff k (c_n : ℤ) a₁ a' +
          ((twoU3 k ^ (d : ℤ) : (ZMod (3 ^ k))ˣ) : ZMod (3 ^ k)) * wordZ k r₁ - wordZ k r₂)
      else 3 * primKernel k (peeledCEff k (c_n : ℤ) a₁ a' +
          ((twoU3 k ^ (d : ℤ) : (ZMod (3 ^ k))ˣ) : ZMod (3 ^ k)) * wordZ k r₂ - wordZ k r₁) := fun r₁ r₂ => by
    rw [diff_peel_factor hdvd r₁ r₂, primKernel_mul3Val hk]
    by_cases hpos : 0 ≤ peeledNextShift a₁ a'
    · rw [ite_eq_left hpos, ← primKernel_mul_unit (twoU3 k ^ (a' : ℤ))]; congr 2
      unfold peeledCEff; rw [ite_eq_left hpos, Int.cast_natCast, mul_sub, mul_add, ← mul_assoc, ← mul_assoc,
        twoU3_zpow_mul, twoU3_zpow_mul, show (a' : ℤ) + (1 - (a₁ : ℤ)) = (d : ℤ) by unfold d peeledNextShift at *; omega,
        add_neg_cancel, zpow_zero, Units.val_one, one_mul]
    · rw [ite_eq_right hpos, ← primKernel_mul_unit (-(twoU3 k ^ ((a₁ : ℤ) - 1)))]; congr 2
      unfold peeledCEff; rw [ite_eq_right hpos, Units.val_neg, Int.cast_natCast, neg_mul, mul_sub, mul_add,
        ← mul_assoc, ← mul_assoc, twoU3_zpow_mul, twoU3_zpow_mul,
        show (a₁ : ℤ) - 1 + (1 - (a₁ : ℤ)) = 0 by ring, zpow_zero, Units.val_one, one_mul,
        show (a₁ : ℤ) - 1 + -(a' : ℤ) = (d : ℤ) by unfold d peeledNextShift at *; omega]; ring
  unfold rawPairQ rawS; rw [Finset.mul_sum]; simp_rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hmax : m_a + d = max (a₁ - 1) a' := by unfold m_a d peeledNextShift; omega
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega : k + 1 ≤ k + (m_a + d)))
    (fun t₂ ht₂ hnt₂ => by
      simp only [Finset.mem_Icc] at ht₂ hnt₂
      by_cases h1 : t₂ + 1 - a₁ < k
      · simp [validWords_eq_empty_of_lt h1]
      · simp [validWords_eq_empty_of_lt (by omega : t₂ - a' < k)]),
    show s_cap - 1 - m_a - 1 - d = (s_cap - 2) - (m_a + d) by omega]
  refine sum_Icc_shift_sub k (s_cap - 2) (m_a + d) hk _ _ fun t₂ ht₂_lo _ => ?_
  rw [show t₂ + 2 = (t₂ - (m_a + d) + 1 + d) + 1 + m_a by omega, sufW_shift hk w (by omega)]
  by_cases hpos : 0 ≤ peeledNextShift a₁ a'
  · rw [show t₂ + 1 - a₁ = t₂ - (m_a + d) + d by unfold m_a d peeledNextShift at *; omega,
        show t₂ - a' = t₂ - (m_a + d) by unfold m_a d peeledNextShift at *; omega]
    simp_rw [hkern, ite_eq_left hpos, Int.cast_mul, Int.cast_ofNat, ← Finset.mul_sum]; ring
  · rw [show t₂ + 1 - a₁ = t₂ - (m_a + d) by unfold m_a d peeledNextShift at *; omega,
        show t₂ - a' = t₂ - (m_a + d) + d by unfold m_a d peeledNextShift at *; omega]
    simp_rw [hkern, ite_eq_right hpos, Int.cast_mul, Int.cast_ofNat]
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]; ring
/-- **Universal All-Pair Peeled Recursion (Normalised Form).** -/
theorem universal_all_pair_peeled_recursion_normed
    {k a₁ a' : ℕ} (hk : 1 ≤ k) (ha₁ : 1 ≤ a₁) (hap : 1 ≤ a')
    (c : ℤ) (w : ℚ) (s_cap : ℕ) (hdvd : 3 ∣ (peeledDiff (k + 1) c a₁ a').val) :
    normedPairQ k a₁ a' c w s_cap = (1 - w) * w ^ (min (a₁ - 1) a') *
      normedS k (peeledNextShift a₁ a').natAbs
        (peeledCEff k (((peeledDiff (k + 1) c a₁ a').val / 3 : ℕ) : ℤ) a₁ a').val
        w (s_cap - 1 - min (a₁ - 1) a') := by
  unfold normedPairQ normedS
  rw [universal_all_pair_peeled_recursion_raw hk ha₁ hap c w s_cap hdvd, pow_succ']; ring
/-! ## 4. Exact `c ≡ 2 (mod 3)` Two-Scaling and `c = 1` Sharpness Counterexample -/
/-- Whenever `c % 3 = 2` and `3 ∣ (peeledDiff k c a₁ a').val`, both `a₁ ≠ 1` and `a' ≠ 1`. -/
theorem c_mod3_eq_two_forbids_a1_one_and_ap_one
    {k a₁ a' : ℕ} (hk : 1 ≤ k) {c : ℤ} (hc : c % 3 = 2)
    (hdvd : 3 ∣ (peeledDiff k c a₁ a').val) : a₁ ≠ 1 ∧ a' ≠ 1 := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have hzero : shiftedPairDiffModP 3 (by decide) c 1 a₁ a' = 0 := by
    rw [← castHom_shiftedPairDiff (p := 3) (k := k) (by decide) hk c 1 a₁ a']
    exact (dvd_val_iff_castHom (dvd_pow_self 3 (by omega : k ≠ 0)) _).mp hdvd
  have hc3 : (c : ZMod 3) = 2 := (ZMod.intCast_eq_intCast_iff c 2 3).mpr (by change c % 3 = 2 % 3; omega)
  have hinv3 := twoUnit_inv_zmod (twoUnitModP 3 (by decide)) 2 (by decide)
  exact ⟨by rintro rfl; unfold shiftedPairDiffModP at hzero; rw [hc3] at hzero
            simp only [Nat.cast_one, sub_self, zpow_zero, Units.val_one] at hzero
            rw [show (2 : ZMod 3) + 1 = 0 by decide, zero_sub, neg_eq_zero] at hzero; exact Units.ne_zero _ hzero,
         by rintro rfl; unfold shiftedPairDiffModP at hzero; rw [hc3, Nat.cast_one, hinv3] at hzero
            rw [show ∀ x : ZMod 3, 2 + x - 2 = x by intro x; ring] at hzero; exact Units.ne_zero _ hzero⟩
private lemma wordZ_cons_succ (k b : ℕ) (r : List ℕ) :
    wordZ k ((b + 1) :: r) = ((twoU3 k ^ (-(1 : ℤ)) : (ZMod (3 ^ k))ˣ) : ZMod (3 ^ k)) * wordZ k (b :: r) := by
  simp only [wordZ]; rw [← mul_assoc, twoU3_zpow_mul]; congr 2; push_cast; ring
/-- **Exact `c ≡ 2 (mod 3)` Two-Scaling Identity (Raw and Normalised).** -/
theorem s_k1_two_scaling_exact_of_c_mod3_eq_two
    {k : ℕ} (hk : 2 ≤ k) {c : ℤ} (hc : c % 3 = 2) (w : ℚ) (s_cap : ℕ) :
    rawS k 1 c w (s_cap + 1) = w * rawS k 1 (2 * c) w s_cap ∧
    normedS k 1 c w (s_cap + 1) = w * normedS k 1 (2 * c) w s_cap := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hraw : rawS (m + 1) 1 c w (s_cap + 1) = w * rawS (m + 1) 1 (2 * c) w s_cap := by
    set u := twoU3 (m + 1)
    have hinv : ((u ^ (1 : ℤ) : (ZMod (3 ^ (m + 1)))ˣ) : ZMod (3 ^ (m + 1))) *
        ((u ^ (-(1 : ℤ)) : (ZMod (3 ^ (m + 1)))ˣ) : ZMod (3 ^ (m + 1))) = 1 := by
      rw [twoU3_zpow_mul, add_neg_cancel, zpow_zero, Units.val_one]
    have htwo : ((u ^ (1 : ℤ) : (ZMod (3 ^ (m + 1)))ˣ) : ZMod (3 ^ (m + 1))) = 2 := by simp [u, twoU3, twoUnitPow]
    have hshift : ∀ (b₁ b' : ℕ) (r₁ r₂ : List ℕ),
        primKernel (m + 1) ((c : ZMod (3 ^ (m + 1))) + (u : ZMod (3 ^ (m + 1))) *
          wordZ (m + 1) ((b₁ + 1) :: r₁) - wordZ (m + 1) ((b' + 1) :: r₂)) =
        primKernel (m + 1) (((2 * c : ℤ) : ZMod (3 ^ (m + 1))) + (u : ZMod (3 ^ (m + 1))) *
          wordZ (m + 1) (b₁ :: r₁) - wordZ (m + 1) (b' :: r₂)) := fun b₁ b' r₁ r₂ => by
      rw [← primKernel_mul_unit (u ^ (1 : ℤ))]; congr 1
      rw [wordZ_cons_succ, wordZ_cons_succ, show (u : ZMod (3 ^ (m + 1))) =
        ((u ^ (1 : ℤ) : (ZMod (3 ^ (m + 1)))ˣ) : ZMod (3 ^ (m + 1))) by simp]; push_cast
      linear_combination (c : ZMod (3 ^ (m + 1))) * htwo +
        (((u ^ (1 : ℤ) : (ZMod (3 ^ (m + 1)))ˣ) : ZMod (3 ^ (m + 1))) * wordZ (m + 1) (b₁ :: r₁) -
          wordZ (m + 1) (b' :: r₂)) * hinv
    have hkill : ∀ (a₁ a' : ℕ) (r₁ r₂ : List ℕ), (a₁ = 1 ∨ a' = 1) →
        primKernel (m + 1) ((c : ZMod (3 ^ (m + 1))) + (u : ZMod (3 ^ (m + 1))) *
          wordZ (m + 1) (a₁ :: r₁) - wordZ (m + 1) (a' :: r₂)) = 0 := fun a₁ a' r₁ r₂ hor =>
      primKernel_eq_zero_of_not_dvd_three hk fun hd3 => by
        have hcd := (dvd_val_iff_castHom (dvd_pow_self 3 (by omega : m + 1 ≠ 0)) _).mp hd3
        have hu1 : ZMod.castHom (dvd_pow_self 3 (by omega : m + 1 ≠ 0)) (ZMod 3) (u : ZMod (3 ^ (m + 1))) =
            ((twoUnitModP 3 (by decide) ^ (1 : ℤ) : (ZMod 3)ˣ) : ZMod 3) := by
          simpa using castHom3_twoU3 (by omega : 1 ≤ m + 1) 1
        simp only [wordZ, map_sub, map_add, map_mul, map_intCast, map_one, map_ofNat, hu1,
          castHom3_twoU3 (by omega : 1 ≤ m + 1)] at hcd
        rw [show (3 : ZMod 3) = 0 by decide, zero_mul, add_zero, zero_mul, add_zero, mul_one,
            ← Units.val_mul, ← zpow_add] at hcd
        have hdvd_p := (dvd_val_iff_castHom (dvd_pow_self 3 (by omega : m + 1 ≠ 0)) (peeledDiff (m + 1) c a₁ a')).mpr
          ((castHom_shiftedPairDiff (p := 3) (k := m + 1) (by decide) (by omega) c 1 a₁ a').trans
            (by simpa [shiftedPairDiffModP, sub_eq_add_neg] using hcd))
        exact hor.elim (c_mod3_eq_two_forbids_a1_one_and_ap_one (by omega) hc hdvd_p).1
          (c_mod3_eq_two_forbids_a1_one_and_ap_one (by omega) hc hdvd_p).2
    have hkill_q : ∀ (a₁ : ℕ) (r₁ r₂ : List ℕ),
        (primKernel (m + 1) ((c : ZMod (3 ^ (m + 1))) + (u : ZMod (3 ^ (m + 1))) *
          wordZ (m + 1) (a₁ :: r₁) - wordZ (m + 1) (1 :: r₂)) : ℚ) = 0 := fun a₁ r₁ r₂ => by
      rw [hkill a₁ 1 r₁ r₂ (Or.inr rfl), Int.cast_zero]
    have hinner : ∀ t₂ : ℕ, ∑ l₁ ∈ validWords (m + 1) (t₂ + 1), ∑ l₂ ∈ validWords (m + 1) t₂,
        (primKernel (m + 1) ((c : ZMod (3 ^ (m + 1))) + (u : ZMod (3 ^ (m + 1))) *
          wordZ (m + 1) l₁ - wordZ (m + 1) l₂) : ℚ) =
      ∑ l₁ ∈ validWords (m + 1) t₂, ∑ l₂ ∈ validWords (m + 1) (t₂ - 1),
        (primKernel (m + 1) (((2 * c : ℤ) : ZMod (3 ^ (m + 1))) + (u : ZMod (3 ^ (m + 1))) *
          wordZ (m + 1) l₁ - wordZ (m + 1) l₂) : ℚ) := fun t₂ => by
      rw [sum_validWords_succ m (t₂ + 1), sum_validWords_succ m t₂,
          ← Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega : 1 ≤ 2)) (fun a₁ ha₁ hna₁ => by
            have : a₁ = 1 := by simp only [Finset.mem_Icc] at ha₁ hna₁; omega
            subst this; exact Finset.sum_eq_zero fun r₁ _ => by
              rw [sum_validWords_succ m t₂]
              exact Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun r₂ _ => by simp [hkill 1 a' r₁ r₂ (Or.inl rfl)])]
      exact sum_Icc_shift_sub 1 (t₂ + 1) 1 le_rfl _ _ fun a₁ _ _ => by
        rw [show t₂ + 1 - a₁ = t₂ - (a₁ - 1) by omega]; refine Finset.sum_congr rfl fun r₁ _ => ?_
        rw [sum_validWords_succ m t₂, sum_validWords_succ m (t₂ - 1),
            ← Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega : 1 ≤ 2)) (fun a' ha' hna' => by
              have : a' = 1 := by simp only [Finset.mem_Icc] at ha' hna'; omega
              subst this; exact Finset.sum_eq_zero fun r₂ _ => hkill_q a₁ r₁ r₂)]
        exact sum_Icc_shift_sub 1 t₂ 1 le_rfl _ _ fun a' _ _ => by
          rw [show t₂ - a' = t₂ - 1 - (a' - 1) by omega]
          exact Finset.sum_congr rfl fun r₂ _ => by
            have h := hshift (a₁ - 1) (a' - 1) r₁ r₂
            rw [show a₁ - 1 + 1 = a₁ by omega, show a' - 1 + 1 = a' by omega] at h; exact_mod_cast h
    unfold rawS; simp only [Nat.cast_one, zpow_one, show s_cap + 1 - 1 - 1 = s_cap - 1 by omega,
      show s_cap - 1 - 1 = s_cap - 2 by omega]
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega : m + 1 ≤ m + 2))
      (fun t₂ ht₂ hnt₂ => by
        have : t₂ = m + 1 := by simp only [Finset.mem_Icc] at ht₂ hnt₂; omega
        subst this; exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l₁ hl₁ => by
          rw [sum_validWords_succ m (m + 1)]; refine Finset.sum_eq_zero fun a' ha' => ?_
          by_cases h1 : a' = 1
          · subst h1; cases l₁ with
            | nil => exact absurd (mem_validWords_iff.mp hl₁).1 (by simp)
            | cons a₁ r₁ => exact Finset.sum_eq_zero fun r₂ _ => hkill_q a₁ r₁ r₂
          · have := (Finset.mem_Icc.mp ha').1; simp [validWords_eq_empty_of_lt (by omega : m + 1 - a' < m)])),
      show s_cap - 2 = (s_cap - 1) - 1 by omega]
    exact sum_Icc_shift_sub (m + 1) (s_cap - 1) 1 (by omega) _ _ fun t₂ _ _ => by
      have hwt : sufW (m + 1) w (s_cap + 1) (t₂ + 2) = w * sufW (m + 1) w s_cap (t₂ - 1 + 2) := by
        unfold sufW; rw [max_eq_right (by omega), max_eq_right (by omega), Finset.mul_sum,
          show t₂ + 2 = (t₂ + 1) + 1 by omega, show t₂ - 1 + 2 = t₂ + 1 by omega]
        exact sum_Icc_shift_sub (t₂ + 1) (s_cap + 1) 1 (by omega) _ _ fun n _ _ => by
          rw [show n - (m + 1) = 1 + (n - 1 - (m + 1)) by omega, pow_add, pow_one]
      rw [show t₂ + 1 + 1 = t₂ + 2 by omega, show t₂ - 1 + 1 + 1 = t₂ - 1 + 2 by omega,
          show t₂ - 1 + 1 = t₂ by omega, hwt, hinner t₂]; ring
  exact ⟨hraw, by unfold normedS; rw [hraw]; ring⟩
private def primK9 (n : ℕ) : ℤ := (if n % 9 = 0 then 9 else 0) - (if n % 3 = 0 then 3 else 0)
private lemma rawS_two_eval_eq (c s_cap : ℕ) :
    rawS 2 1 (c : ℤ) (1 / 2 : ℚ) s_cap =
      ∑ t₂ ∈ Finset.Icc 2 (s_cap - 2), sufW 2 (1 / 2 : ℚ) s_cap (t₂ + 2) *
        ∑ a ∈ Finset.Icc 1 t₂, ∑ b ∈ Finset.Icc 1 (t₂ - 1),
          (primK9 (c + 2 * (5 ^ a * (1 + 3 * 5 ^ (t₂ + 1 - a))) + 8 * (5 ^ b * (1 + 3 * 5 ^ (t₂ - b)))) : ℚ) := by
  have hv1 : ∀ t, validWords 1 t = if 1 ≤ t then {[t]} else ∅ := fun t => by
    cases t with
    | zero => simp [validWords]
    | succ n =>
      ext l; rw [mem_validWords_iff, ite_eq_left (Nat.succ_le_succ (Nat.zero_le n)), Finset.mem_singleton]
      exact ⟨fun ⟨hl, _, hs⟩ => by cases l with
        | nil => simp at hl
        | cons _ r => simp only [List.length_cons, Nat.succ.injEq, List.sum_cons] at hl hs
                      rw [List.eq_nil_of_length_eq_zero hl] at hs ⊢; simp at hs; simp [hs],
        fun h => by subst h; simp⟩
  have hsum2 : ∀ {t : ℕ} (f : List ℕ → ℚ), ∑ l ∈ validWords 2 t, f l = ∑ a ∈ Finset.Icc 1 (t - 1), f [a, t - a] :=
    fun {t} f => by
      rw [sum_validWords_succ 1 t, ← Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sub_le t 1))
        (fun a ha hna => by simp only [Finset.mem_Icc] at ha hna; rw [hv1 (t - a), ite_eq_right (by omega), Finset.sum_empty])]
      exact Finset.sum_congr rfl fun a ha => by
        simp only [Finset.mem_Icc] at ha; rw [hv1 (t - a), ite_eq_left (by omega), Finset.sum_singleton]
  have hz : ∀ a b : ℕ, wordZ 2 [a, b] = ((5 ^ a * (1 + 3 * 5 ^ b) : ℕ) : ZMod 9) := fun a b => by
    have h5 := twoUnit_inv_zmod (twoU3 2) 5 (by change (2 : ZMod 9) * 5 = 1; decide)
    have hpow : ∀ n : ℕ, ((twoU3 2 ^ (-(n : ℤ)) : (ZMod 9)ˣ) : ZMod 9) = (5 : ZMod 9) ^ n := fun n => by
      rw [show -(n : ℤ) = (-1 : ℤ) * (n : ℤ) by ring, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val, h5]
    simp only [wordZ, hpow]; push_cast; ring
  unfold rawS; refine Finset.sum_congr rfl fun t₂ _ => ?_
  rw [hsum2, show t₂ + 1 - 1 = t₂ by omega]; congr 1
  refine Finset.sum_congr rfl fun a _ => ?_; rw [hsum2]; refine Finset.sum_congr rfl fun b _ => ?_
  set n := c + 2 * (5 ^ a * (1 + 3 * 5 ^ (t₂ + 1 - a))) + 8 * (5 ^ b * (1 + 3 * 5 ^ (t₂ - b)))
  have harg : (((c : ℤ) : ZMod 9) + ((twoU3 2 ^ (1 : ℤ) : (ZMod 9)ˣ) : ZMod 9) * wordZ 2 [a, t₂ + 1 - a] -
      wordZ 2 [b, t₂ - b]) = (n : ZMod 9) := by
    rw [hz, hz, show ((twoU3 2 ^ (1 : ℤ) : (ZMod 9)ˣ) : ZMod 9) = 2 by simp [twoU3, twoUnitPow]]
    push_cast [n]; rw [show (8 : ZMod 9) = -1 by decide]; ring
  have hk2 : primKernel 2 (n : ZMod 9) = primK9 n := by
    unfold primKernel primK9
    simp only [show ((n : ZMod 9) = 0) ↔ n % 9 = 0 by rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero],
      show (3 ∣ (n : ZMod 9).val) ↔ n % 3 = 0 by
        rw [ZMod.val_natCast, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd n (by decide : 3 ∣ 9)],
      show (3 ^ 2 : ℤ) = 9 by norm_num, show 2 - 1 = 1 by rfl, pow_one]
  exact_mod_cast (congrArg (primKernel 2) harg).trans hk2

/-- **Sharpness Counterexample at `c = 1 (mod 3)` (`-21/8 ≠ 3/8`).** -/
theorem s_k1_two_scaling_sharpness_counterexample_c1 :
    rawS 2 1 1 (1 / 2 : ℚ) 6 = (-21 / 8 : ℚ) ∧ (1 / 2 : ℚ) * rawS 2 1 2 (1 / 2 : ℚ) 5 = (3 / 8 : ℚ) ∧
    rawS 2 1 1 (1 / 2 : ℚ) 6 ≠ (1 / 2 : ℚ) * rawS 2 1 2 (1 / 2 : ℚ) 5 ∧
    normedS 2 1 1 (1 / 2 : ℚ) 6 ≠ (1 / 2 : ℚ) * normedS 2 1 2 (1 / 2 : ℚ) 5 := by
  have h1 : rawS 2 1 1 (1 / 2 : ℚ) 6 = (-21 / 8 : ℚ) := by simpa using (rawS_two_eval_eq 1 6).trans (by unfold sufW; norm_num [Finset.sum_Icc_succ_top, primK9])
  have h2r : rawS 2 1 2 (1 / 2 : ℚ) 5 = (3 / 4 : ℚ) := by simpa using (rawS_two_eval_eq 2 5).trans (by unfold sufW; norm_num [Finset.sum_Icc_succ_top, primK9])
  have h2 : (1 / 2 : ℚ) * rawS 2 1 2 (1 / 2 : ℚ) 5 = (3 / 8 : ℚ) := by rw [h2r]; norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num, by unfold normedS; rw [h1, h2r]; norm_num⟩

/-! ## 5. Infinite Residue-Proliferation Families (`Q^{(0)}` Non-Closure Witnesses) -/
private lemma v3_one_and_div3_eq_of_unit_mul {k a₁ a' : ℕ} (hk : 1 ≤ k) (e : ℤ) {rhs : ℕ}
    (hmul : ((twoU3 (k + 1) ^ e : (ZMod (3 ^ (k + 1)))ˣ) : ZMod (3 ^ (k + 1))) *
      peeledDiff (k + 1) 1 a₁ a' = (rhs : ZMod (3 ^ (k + 1))))
    (hd3_rhs : 3 ∣ rhs) (hnd9_rhs : ¬ 9 ∣ rhs) :
    3 ∣ (peeledDiff (k + 1) 1 a₁ a').val ∧ ¬ 9 ∣ (peeledDiff (k + 1) 1 a₁ a').val ∧
    ((twoU3 k ^ e : (ZMod (3 ^ k))ˣ) : ZMod (3 ^ k)) *
      ((((peeledDiff (k + 1) 1 a₁ a').val / 3 : ℕ) : ℤ) : ZMod (3 ^ k)) = ((rhs / 3 : ℕ) : ZMod (3 ^ k)) := by
  have : NeZero (3 ^ (k + 1)) := ⟨pow_ne_zero (k + 1) (by decide)⟩
  have hiff : ∀ d, (d = 3 ∨ d = 9) → (d ∣ (peeledDiff (k + 1) 1 a₁ a').val ↔ d ∣ rhs) := fun d hd => by
    have hdv : d ∣ 3 ^ (k + 1) := by rcases hd with rfl | rfl <;> [exact dvd_pow_self 3 (Nat.succ_ne_zero k); exact dvd_trans (by decide : 9 ∣ 3 ^ 2) (pow_dvd_pow 3 (by omega))]
    have hmap := congrArg (ZMod.castHom hdv (ZMod d)) hmul; rw [map_mul, map_natCast] at hmap
    rw [dvd_val_iff_castHom hdv, ← ZMod.natCast_eq_zero_iff, ← hmap]
    exact (unit_mul_eq_zero_iff (Units.map (ZMod.castHom hdv (ZMod d)).toMonoidHom (twoU3 (k + 1) ^ e)) _).symm
  have hd3 := (hiff 3 (Or.inl rfl)).mpr hd3_rhs
  refine ⟨hd3, fun h => hnd9_rhs ((hiff 9 (Or.inr rfl)).mp h), mul3Val_injective ?_⟩
  rw [mul3Val_twoU3_mul, mul3Val_intCast,
      show 3 * ((((peeledDiff (k + 1) 1 a₁ a').val / 3 : ℕ) : ℤ) : ZMod (3 ^ (k + 1))) = peeledDiff (k + 1) 1 a₁ a' by
        conv_rhs => rw [← ZMod.natCast_zmod_val (peeledDiff (k + 1) 1 a₁ a'), (Nat.mul_div_cancel' hd3).symm]
        rw [Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast],
      hmul, mul3Val_natCast]
  conv_lhs => rw [(Nat.mul_div_cancel' hd3_rhs).symm]
  rw [Nat.cast_mul, Nat.cast_ofNat]

/-- **Diagonal Proliferation Family `(a, a)` at `c = 1` (`a ≡ 1, 5 mod 6`).** -/
theorem proliferation_family_diag_a_a_ceff {k a : ℕ} (hk : 1 ≤ k) (ha : a % 6 = 1 ∨ a % 6 = 5) :
    3 ∣ (peeledDiff (k + 1) 1 a a).val ∧ ¬ 9 ∣ (peeledDiff (k + 1) 1 a a).val ∧
    peeledCEff k (((peeledDiff (k + 1) 1 a a).val / 3 : ℕ) : ℤ) a a = (((2 ^ a + 1) / 3 : ℕ) : ZMod (3 ^ k)) := by
  have hmul : ((twoU3 (k + 1) ^ (a : ℤ) : (ZMod (3 ^ (k + 1)))ˣ) : ZMod (3 ^ (k + 1))) *
      peeledDiff (k + 1) 1 a a = ((2 ^ a + 1 : ℕ) : ZMod (3 ^ (k + 1))) := by
    rw [peeledDiff_eq, mul_sub, mul_add, Int.cast_one, mul_one, twoU3_zpow_mul, twoU3_zpow_mul,
        show (a : ℤ) + (1 - (a : ℤ)) = 1 by ring, zpow_one, add_neg_cancel, zpow_zero, Units.val_one,
        zpow_natCast, Units.val_pow_eq_pow_val]; simp [twoU3, twoUnitPow]; ring
  have hmod9 : 2 ^ a % 9 = 2 ∨ 2 ^ a % 9 = 5 := by
    rw [show 2 ^ a % 9 = 2 ^ (a % 6) % 9 by
      conv_lhs => rw [← Nat.div_add_mod a 6, pow_add, pow_mul]
      rw [Nat.mul_mod, Nat.pow_mod]; norm_num]; rcases ha with h | h <;> simp [h]
  rcases v3_one_and_div3_eq_of_unit_mul hk (a : ℤ) hmul
    (Nat.dvd_of_mod_eq_zero (by omega)) (fun h9 => by have := Nat.mod_eq_zero_of_dvd h9; omega) with ⟨hd3, hnd9, hce⟩
  exact ⟨hd3, hnd9, by unfold peeledCEff; rw [ite_eq_left (by unfold peeledNextShift; omega)]; exact hce⟩

/-- **Off-Diagonal Proliferation Family `(2a + 1, 2a - 1)` at `c = 1` (`a ≡ 1, 2 mod 3`).** -/
theorem proliferation_family_offdiag_2a_plus1_2a_minus1_ceff
    {k a : ℕ} (hk : 1 ≤ k) (ha1 : 1 ≤ a) (ha : a % 3 = 1 ∨ a % 3 = 2) :
    3 ∣ (peeledDiff (k + 1) 1 (2 * a + 1) (2 * a - 1)).val ∧
    ¬ 9 ∣ (peeledDiff (k + 1) 1 (2 * a + 1) (2 * a - 1)).val ∧
    peeledCEff k (((peeledDiff (k + 1) 1 (2 * a + 1) (2 * a - 1)).val / 3 : ℕ) : ℤ)
      (2 * a + 1) (2 * a - 1) = -(((2 ^ (2 * a) - 1) / 3 : ℕ) : ZMod (3 ^ k)) := by
  have hmul : ((twoU3 (k + 1) ^ ((2 * a : ℕ) : ℤ) : (ZMod (3 ^ (k + 1)))ˣ) : ZMod (3 ^ (k + 1))) *
      peeledDiff (k + 1) 1 (2 * a + 1) (2 * a - 1) = ((2 ^ (2 * a) - 1 : ℕ) : ZMod (3 ^ (k + 1))) := by
    rw [peeledDiff_eq, mul_sub, mul_add, Int.cast_one, mul_one, twoU3_zpow_mul, twoU3_zpow_mul,
        show ((2 * a : ℕ) : ℤ) + (1 - ((2 * a + 1 : ℕ) : ℤ)) = 0 by push_cast; ring, zpow_zero, Units.val_one,
        show ((2 * a : ℕ) : ℤ) + -((2 * a - 1 : ℕ) : ℤ) = 1 by omega, zpow_one,
        zpow_natCast, Units.val_pow_eq_pow_val, Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
    simp [twoU3, twoUnitPow]; ring
  have hmod9 : 2 ^ (2 * a) % 9 = 4 ∨ 2 ^ (2 * a) % 9 = 7 := by
    rw [show 2 ^ (2 * a) % 9 = 4 ^ (a % 3) % 9 by
      rw [pow_mul, show 2 ^ 2 = 4 by norm_num]
      conv_lhs => rw [← Nat.div_add_mod a 3, pow_add, pow_mul]
      rw [Nat.mul_mod, Nat.pow_mod]; norm_num]; rcases ha with h | h <;> simp [h]
  rcases v3_one_and_div3_eq_of_unit_mul hk ((2 * a : ℕ) : ℤ) hmul
    (Nat.dvd_of_mod_eq_zero (by have := Nat.one_le_pow (2 * a) 2 (by decide); omega))
    (fun h9 => by have := Nat.mod_eq_zero_of_dvd h9; have := Nat.one_le_pow (2 * a) 2 (by decide); omega) with ⟨hd3, hnd9, hce⟩
  exact ⟨hd3, hnd9, by unfold peeledCEff; rw [ite_eq_right (by unfold peeledNextShift; omega), show ((2 * a + 1 : ℕ) : ℤ) - 1 = ((2 * a : ℕ) : ℤ) by push_cast; ring]; exact congrArg Neg.neg hce⟩

end
end CollatzAnalytic.UniversalAllPairPeeledRecursionBase
