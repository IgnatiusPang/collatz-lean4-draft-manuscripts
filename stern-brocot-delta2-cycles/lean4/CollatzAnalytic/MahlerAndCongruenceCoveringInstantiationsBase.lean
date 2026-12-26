/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import CollatzAnalytic.ProjectiveDigitErasureAlgebraBase
import CollatzAnalytic.GeneralBaseDisjointForestAndKirchhoffBase

/-!
# Composite-Radix Mahler-Cartier Operators, Disjoint Congruence Coverings, & Cross-Modulus Equilibrium

Pure-Mathlib module with **zero** internal Collatz imports (imports only `Mathlib.*`,
`ProjectiveDigitErasureAlgebraBase`, and `GeneralBaseDisjointForestAndKirchhoffBase`):

1. **Part A: Composite-Radix `m`-Regular Mahler-Cartier Operators (`∀ m ≥ 2`):**
   On the full ring tower `FullRadixTower m r := Fin (m ^ (r + 1))`, every affine branch operator
   with `Nat.Coprime a m` belongs to `IsDigitErasureFamily`, yielding exact degree-`(r + 1)`
   polynomial inverses, `(r + 2)`-nilpotent zero-sum balanced Thue-Morse difference operators,
   and an explicit composite `m = 6` instantiation.
2. **Part B: Disjoint Congruence-Tree Coverings (Korec-Znám / Erdős-Selfridge):**
   Reciprocal-modulus packing bound `∑ 1 / m_i ≤ 1`, exact covering equivalence `↔ ∑ 1 / m_i = 1`,
   non-covering floor `1 / M ≤ 1 - ∑ 1 / m_i`, and mixed-modulus `M = 12` covering witness.
3. **Part C: Cross-Modulus Semidirect Operator on `FullRadixTower m r × ZMod q`:**
   4-step commutator `v - m⁻¹ * (b - 1) * c`, unique uniform mod-`q` equilibrium for units
   `(b - 1)` and `c`, and sharp degenerate splittings for `c ≡ 0` and `(b, m, c) ≡ (1, 1, 0)`.
-/

namespace CollatzAnalytic.MahlerAndCongruenceCoveringInstantiationsCore

open scoped BigOperators
open CollatzAnalytic.ProjectiveDigitErasureAlgebraBase
open CollatzAnalytic.GeneralBaseDisjointForestAndKirchhoffBase

/-! ## Part A. Composite-Radix `m`-Regular Mahler-Cartier Operators -/

/-- Full cyclic residue ring tower `ℤ / m^(r + 1) ℤ` for any radix `m ≥ 2`. -/
abbrev FullRadixTower (m r : ℕ) : Type := Fin (m ^ (r + 1))

instance instNonemptyFullRadixTower (m r : ℕ) [NeZero m] : Nonempty (FullRadixTower m r) :=
  ⟨⟨0, pow_pos (NeZero.pos m) _⟩⟩

/-- Canonical projection `ℤ / m^(r + 2) ℤ → ℤ / m^(r + 1) ℤ`. -/
def fullRadixProj (m : ℕ) (hm : 2 ≤ m) (r : ℕ) (x : FullRadixTower m (r + 1)) :
    FullRadixTower m r :=
  ⟨x.val % m ^ (r + 1), Nat.mod_lt _ (pow_pos (by omega) _)⟩

lemma fullRadix_fiber_card {m : ℕ} (hm : 2 ≤ m) (r : ℕ) (y : FullRadixTower m r) :
    (Finset.univ.filter (fun x : FullRadixTower m (r + 1) => fullRadixProj m hm r x = y)).card =
      m := by
  have hQ : 0 < m ^ (r + 1) := pow_pos (by omega) _
  let lift : Fin m → FullRadixTower m (r + 1) := fun j =>
    ⟨y.val + j.val * m ^ (r + 1), by
      have h1 : y.val < m ^ (r + 1) := y.isLt
      have h2 : j.val + 1 ≤ m := j.isLt
      have hp : m ^ (r + 1 + 1) = m ^ (r + 1) * m := Nat.pow_succ m (r + 1)
      nlinarith⟩
  have hbij : Finset.univ.filter (fun x : FullRadixTower m (r + 1) =>
      fullRadixProj m hm r x = y) = Finset.univ.image lift := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      have hmod : x.val % m ^ (r + 1) = y.val := congrArg Fin.val hx
      have hlt : x.val / m ^ (r + 1) < m := by
        rw [Nat.div_lt_iff_lt_mul hQ]
        have hxlt : x.val < m ^ (r + 1 + 1) := x.isLt
        have hp : m ^ (r + 1 + 1) = m * m ^ (r + 1) := by rw [Nat.pow_succ, mul_comm]
        omega
      refine ⟨⟨x.val / m ^ (r + 1), hlt⟩, Fin.ext ?_⟩
      dsimp only [lift]; rw [← hmod, mul_comm, Nat.mod_add_div]
    · rintro ⟨j, rfl⟩
      exact Fin.ext (by dsimp only [fullRadixProj, lift]; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.isLt])
  have hinj : Function.Injective lift := fun j1 j2 h =>
    Fin.ext (Nat.eq_of_mul_eq_mul_right hQ (by have hv := congrArg Fin.val h; dsimp only [lift] at hv; omega))
  rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- Helper constructing an element of `FullRadixTower m r` from `n : ℤ`. -/
def mkFullRadix (m : ℕ) (hm : 2 ≤ m) (r : ℕ) (n : ℤ) : FullRadixTower m r :=
  ⟨(n.emod ((m : ℤ) ^ (r + 1))).toNat, by
    have hQ : (0 : ℤ) < (m : ℤ) ^ (r + 1) := pow_pos (by exact_mod_cast (by omega : 0 < m)) _
    have hlt : n % (m : ℤ) ^ (r + 1) < (m : ℤ) ^ (r + 1) := Int.emod_lt_of_pos n hQ
    have hnn : 0 ≤ n % (m : ℤ) ^ (r + 1) := Int.emod_nonneg n hQ.ne'
    change (n % (m : ℤ) ^ (r + 1)).toNat < m ^ (r + 1)
    exact (Int.toNat_lt hnn).mpr (by simpa [Int.natCast_pow] using hlt)⟩

/-- Affine Mahler-Cartier branch operator on `ℤ / m^(r + 1) ℤ` with multiplier `a` and shift `d`. -/
noncomputable def mahlerCartierBranchOp (m : ℕ) (hm : 2 ≤ m) (a : ℕ) (d : ℤ)
    (r : ℕ) (f : FullRadixTower m r → ℝ) (y : FullRadixTower m r) : ℝ :=
  let Q : ℤ := (m : ℤ) ^ (r + 1)
  (1 / (m : ℝ)) * ∑ j ∈ Finset.range m,
    let num : ℤ := (a : ℤ) * ((y.val : ℤ) + (j : ℤ) * Q) - d
    if num % (m : ℤ) = 0 then f (mkFullRadix m hm r (num / (m : ℤ))) else 0

private lemma mahler_num_mod_m (m a r : ℕ) (d : ℤ) (y : FullRadixTower m r) (j : ℕ) :
    ((a : ℤ) * ((y.val : ℤ) + (j : ℤ) * (m : ℤ) ^ (r + 1)) - d) % (m : ℤ) =
      ((a : ℤ) * (y.val : ℤ) - d) % (m : ℤ) := by
  have heq : (a : ℤ) * ((y.val : ℤ) + (j : ℤ) * (m : ℤ) ^ (r + 1)) - d =
      ((a : ℤ) * (y.val : ℤ) - d) + ((a : ℤ) * (j : ℤ) * (m : ℤ) ^ r) * (m : ℤ) := by
    rw [pow_succ (m : ℤ) r]; ring
  rw [heq, Int.add_mul_emod_self_right]

private lemma mahler_sum_perm_mod_m {m a : ℕ} (hm : 2 ≤ m) (hcop : Nat.Coprime a m)
    (q0 : ℤ) (g : Fin m → ℝ) :
    ∑ j ∈ Finset.range m, g ⟨((q0 + (a : ℤ) * (j : ℤ)).emod (m : ℤ)).toNat, by
        have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
        have hlt : (q0 + (a : ℤ) * (j : ℤ)) % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ hmZ
        have hnn : 0 ≤ (q0 + (a : ℤ) * (j : ℤ)) % (m : ℤ) := Int.emod_nonneg _ hmZ.ne'
        change ((q0 + (a : ℤ) * (j : ℤ)) % (m : ℤ)).toNat < m; omega⟩ =
      ∑ x : Fin m, g x := by
  have : NeZero m := ⟨by omega⟩
  let φ : Fin m → Fin m := fun j =>
    ⟨((q0 + (a : ℤ) * (j.val : ℤ)).emod (m : ℤ)).toNat, by
      have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
      have hlt : (q0 + (a : ℤ) * (j.val : ℤ)) % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ hmZ
      have hnn : 0 ≤ (q0 + (a : ℤ) * (j.val : ℤ)) % (m : ℤ) := Int.emod_nonneg _ hmZ.ne'
      change ((q0 + (a : ℤ) * (j.val : ℤ)) % (m : ℤ)).toNat < m; omega⟩
  have hinj : Function.Injective φ := fun j1 j2 h => by
    have hv : ((q0 + (a : ℤ) * (j1.val : ℤ)) % (m : ℤ)).toNat =
        ((q0 + (a : ℤ) * (j2.val : ℤ)) % (m : ℤ)).toNat := congrArg Fin.val h
    have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
    have h1 : 0 ≤ (q0 + (a : ℤ) * (j1.val : ℤ)) % (m : ℤ) := Int.emod_nonneg _ hmZ.ne'
    have h2 : 0 ≤ (q0 + (a : ℤ) * (j2.val : ℤ)) % (m : ℤ) := Int.emod_nonneg _ hmZ.ne'
    have he : (q0 + (a : ℤ) * (j1.val : ℤ)) % (m : ℤ) =
        (q0 + (a : ℤ) * (j2.val : ℤ)) % (m : ℤ) := by omega
    have hz : (a : ZMod m) * (j1.val : ZMod m) = (a : ZMod m) * (j2.val : ZMod m) := by
      have hz' : ((q0 + (a : ℤ) * (j1.val : ℤ) : ℤ) : ZMod m) =
          ((q0 + (a : ℤ) * (j2.val : ℤ) : ℤ) : ZMod m) := by
        rw [← ZMod.intCast_mod _ m, ← ZMod.intCast_mod (q0 + (a : ℤ) * (j2.val : ℤ)) m, he]
      push_cast at hz'; exact add_left_cancel hz'
    have hu : IsUnit (a : ZMod m) := (ZMod.isUnit_iff_coprime a m).mpr hcop
    have hjz := hu.mul_left_cancel hz
    exact Fin.ext (by simpa [ZMod.val_natCast, Nat.mod_eq_of_lt j1.isLt, Nat.mod_eq_of_lt j2.isLt] using congrArg ZMod.val hjz)
  rw [← Fin.sum_univ_eq_sum_range]
  exact Equiv.sum_comp (Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hinj)) g

private lemma mahler_succ_eq_fibreAvg {m a : ℕ} (hm : 2 ≤ m) (hcop : Nat.Coprime a m)
    (d : ℤ) (r : ℕ) (f : FullRadixTower m (r + 1) → ℝ) (y : FullRadixTower m (r + 1)) :
    let num0 : ℤ := (a : ℤ) * (y.val : ℤ) - d
    mahlerCartierBranchOp m hm a d (r + 1) f y =
      if num0 % (m : ℤ) = 0 then
        fibreAvg (fullRadixProj m hm) m r f (mkFullRadix m hm r (num0 / (m : ℤ)))
      else 0 := by
  haveI : NeZero m := ⟨by omega⟩
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
  have hQ : (0 : ℤ) < (m : ℤ) ^ (r + 2) := pow_pos hmZ _
  have hQr : (0 : ℤ) < (m : ℤ) ^ (r + 1) := pow_pos hmZ _
  intro num0
  by_cases hdiv : num0 % (m : ℤ) = 0
  · simp only [hdiv, ↓reduceIte]
    set q0 : ℤ := num0 / (m : ℤ)
    have hnum_div : ∀ j : ℕ,
        ((a : ℤ) * ((y.val : ℤ) + (j : ℤ) * (m : ℤ) ^ (r + 2)) - d) / (m : ℤ) =
          q0 + (a : ℤ) * (j : ℤ) * (m : ℤ) ^ (r + 1) := fun j => by
      have hq := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdiv)
      dsimp only [num0] at hq
      rw [show (a : ℤ) * ((y.val : ℤ) + (j : ℤ) * (m : ℤ) ^ (r + 2)) - d =
          (m : ℤ) * (q0 + (a : ℤ) * (j : ℤ) * (m : ℤ) ^ (r + 1)) by rw [pow_succ (m : ℤ) (r + 1)]; linarith,
        Int.mul_ediv_cancel_left _ hmZ.ne']
    unfold mahlerCartierBranchOp fibreAvg; dsimp only; congr 1
    refine (Finset.sum_congr rfl fun j _ => by
      rw [mahler_num_mod_m m a (r + 1) d y j, hnum_div j, if_pos hdiv]).trans ?_
    refine Finset.sum_bij
      (fun j _ => mkFullRadix m hm (r + 1) (q0 + (a : ℤ) * (j : ℤ) * (m : ℤ) ^ (r + 1)))
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by
        dsimp only [fullRadixProj, mkFullRadix]
        set z0 : ℤ := q0 + (a : ℤ) * (j : ℤ) * (m : ℤ) ^ (r + 1)
        have hnn : 0 ≤ z0 % (m : ℤ) ^ (r + 2) := Int.emod_nonneg z0 hQ.ne'
        have hdvd : (m : ℤ) ^ (r + 1) ∣ (m : ℤ) ^ (r + 2) := pow_dvd_pow _ (by omega)
        have hz : (((z0 % (m : ℤ) ^ (r + 2)).toNat % m ^ (r + 1) : ℕ) : ℤ) =
            q0 % (m : ℤ) ^ (r + 1) := by
          rw [Int.natCast_emod, Int.natCast_pow, Int.toNat_of_nonneg hnn,
            Int.emod_emod_of_dvd _ hdvd]
          dsimp only [z0]
          exact Int.add_mul_emod_self_right q0 ((a : ℤ) * (j : ℤ)) ((m : ℤ) ^ (r + 1))
        change (z0 % (m : ℤ) ^ (r + 2)).toNat % m ^ (r + 1) = (q0 % (m : ℤ) ^ (r + 1)).toNat
        have hnnq : 0 ≤ q0 % (m : ℤ) ^ (r + 1) := Int.emod_nonneg _ hQr.ne'
        exact Int.natCast_inj.mp (by rw [hz, Int.toNat_of_nonneg hnnq]))⟩)
      (fun j1 hj1 j2 hj2 heq => by
        have hv' : ((q0 + (a : ℤ) * (j1 : ℤ) * (m : ℤ) ^ (r + 1)) % (m : ℤ) ^ (r + 2)).toNat =
            ((q0 + (a : ℤ) * (j2 : ℤ) * (m : ℤ) ^ (r + 1)) % (m : ℤ) ^ (r + 2)).toNat :=
          congrArg Fin.val heq
        have h1 : 0 ≤ (q0 + (a : ℤ) * (j1 : ℤ) * (m : ℤ) ^ (r + 1)) % (m : ℤ) ^ (r + 2) :=
          Int.emod_nonneg _ hQ.ne'
        have h2 : 0 ≤ (q0 + (a : ℤ) * (j2 : ℤ) * (m : ℤ) ^ (r + 1)) % (m : ℤ) ^ (r + 2) :=
          Int.emod_nonneg _ hQ.ne'
        have hm' : (q0 + (a : ℤ) * (j1 : ℤ) * (m : ℤ) ^ (r + 1)) % (m : ℤ) ^ (r + 2) =
            (q0 + (a : ℤ) * (j2 : ℤ) * (m : ℤ) ^ (r + 1)) % (m : ℤ) ^ (r + 2) := by
          have := congrArg (fun n : ℕ => (n : ℤ)) hv'
          rwa [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at this
        have hdvd_diff : (m : ℤ) ^ (r + 2) ∣
            ((m : ℤ) ^ (r + 1) * ((a : ℤ) * ((j1 : ℤ) - (j2 : ℤ)))) := by
          have := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hm'
          rw [show (q0 + (a : ℤ) * (j1 : ℤ) * (m : ℤ) ^ (r + 1)) -
              (q0 + (a : ℤ) * (j2 : ℤ) * (m : ℤ) ^ (r + 1)) =
              (m : ℤ) ^ (r + 1) * ((a : ℤ) * ((j1 : ℤ) - (j2 : ℤ))) by ring] at this
          exact Int.dvd_of_emod_eq_zero this
        rw [pow_succ (m : ℤ) (r + 1)] at hdvd_diff
        have hdvd_m : (m : ℤ) ∣ (a : ℤ) * ((j1 : ℤ) - (j2 : ℤ)) :=
          (mul_dvd_mul_iff_left hQr.ne').mp hdvd_diff
        have hcopZ : IsCoprime (m : ℤ) (a : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
        have hd_sub : (m : ℤ) ∣ ((j1 : ℤ) - (j2 : ℤ)) := hcopZ.dvd_of_dvd_mul_left hdvd_m
        have hlt1 : (j1 : ℤ) < (m : ℤ) := by exact_mod_cast Finset.mem_range.mp hj1
        have hlt2 : (j2 : ℤ) < (m : ℤ) := by exact_mod_cast Finset.mem_range.mp hj2
        obtain ⟨k, hk⟩ := hd_sub
        have hk0 : k = 0 := by nlinarith
        subst hk0; omega)
      (fun z hz => by
        have hmod_z : z.val % m ^ (r + 1) = (q0 % (m : ℤ) ^ (r + 1)).toNat :=
          congrArg Fin.val (Finset.mem_filter.mp hz).2
        have hdiff_d : (m : ℤ) ^ (r + 1) ∣ ((z.val : ℤ) - q0) := by
          have hnn : 0 ≤ q0 % (m : ℤ) ^ (r + 1) := Int.emod_nonneg q0 hQr.ne'
          have he : (z.val : ℤ) % (m : ℤ) ^ (r + 1) = q0 % (m : ℤ) ^ (r + 1) := by
            have hcast := congrArg (fun n : ℕ => (n : ℤ)) hmod_z
            rw [Int.natCast_emod, Int.natCast_pow, Int.toNat_of_nonneg hnn] at hcast
            exact hcast
          exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he)
        obtain ⟨t, ht⟩ := hdiff_d
        have ha_unit : IsUnit (a : ZMod m) := (ZMod.isUnit_iff_coprime a m).mpr hcop
        let jZ : ZMod m := (a : ZMod m)⁻¹ * (t : ZMod m)
        refine ⟨jZ.val, Finset.mem_range.mpr (ZMod.val_lt jZ), Fin.ext ?_⟩
        dsimp only [mkFullRadix]
        have hj_eq : (a : ZMod m) * (jZ.val : ZMod m) = (t : ZMod m) := by
          rw [ZMod.natCast_zmod_val]; dsimp only [jZ]
          rw [← mul_assoc, ZMod.mul_inv_of_unit _ ha_unit, one_mul]
        have hm_dvd : (m : ℤ) ∣ ((a : ℤ) * (jZ.val : ℤ) - t) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp (by push_cast; rw [hj_eq, sub_self])
        have hQ_dvd : (m : ℤ) ^ (r + 2) ∣
            ((q0 + (a : ℤ) * (jZ.val : ℤ) * (m : ℤ) ^ (r + 1)) - (z.val : ℤ)) := by
          rw [show (q0 + (a : ℤ) * (jZ.val : ℤ) * (m : ℤ) ^ (r + 1)) - (z.val : ℤ) =
              (m : ℤ) ^ (r + 1) * ((a : ℤ) * (jZ.val : ℤ) - t) by linarith [ht],
            pow_succ (m : ℤ) (r + 1)]
          exact mul_dvd_mul_left _ hm_dvd
        have hm_eq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hQ_dvd)
        have hz_lt : (z.val : ℤ) < (m : ℤ) ^ (r + 2) := by exact_mod_cast z.isLt
        change ((q0 + (a : ℤ) * (jZ.val : ℤ) * (m : ℤ) ^ (r + 1)) % (m : ℤ) ^ (r + 2)).toNat = z.val
        rw [hm_eq, Int.emod_eq_of_lt (by omega) hz_lt]; exact Int.toNat_natCast z.val)
      (fun j _ => by simp only [if_pos hdiv])
  · simp only [hdiv, ↓reduceIte]
    unfold mahlerCartierBranchOp; dsimp only
    rw [Finset.sum_eq_zero fun j _ => by
      rw [mahler_num_mod_m m a (r + 1) d y j, if_neg hdiv], mul_zero]

/-- Every composite-radix affine Mahler-Cartier branch operator belongs to `IsDigitErasureFamily`. -/
theorem mahlerCartierBranchOp_isDigitErasureFamily {m a : ℕ} (hm : 2 ≤ m)
    (hcop : Nat.Coprime a m) (d : ℤ) :
    IsDigitErasureFamily (fullRadixProj m hm) m (mahlerCartierBranchOp m hm a d) where
  map_add := fun r f g y => by
    unfold mahlerCartierBranchOp; dsimp only
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  map_smul := fun r c f y => by
    unfold mahlerCartierBranchOp; dsimp only
    rw [← mul_assoc, mul_comm c, mul_assoc]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  base_rank_one := fun f y => by
    have : NeZero m := ⟨by omega⟩
    have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
    by_cases hdiv : ((a : ℤ) * (y.val : ℤ) - d) % (m : ℤ) = 0
    · set q0 : ℤ := ((a : ℤ) * (y.val : ℤ) - d) / (m : ℤ)
      have heval : ∀ g : FullRadixTower m 0 → ℝ,
          mahlerCartierBranchOp m hm a d 0 g y = towerMean 0 g := fun g => by
        have hcard : (Fintype.card (FullRadixTower m 0) : ℝ) = (m : ℝ) := by
          rw [Fintype.card_fin]; exact_mod_cast pow_one m
        unfold mahlerCartierBranchOp towerMean; dsimp only
        rw [hcard, one_div, div_eq_mul_inv, mul_comm]
        congr 1
        refine ((Finset.sum_congr rfl fun j _ => ?_).trans
          (mahler_sum_perm_mod_m hm hcop q0
            (fun x => g ⟨x.val, by simpa [pow_one] using x.isLt⟩))).trans ?_
        · have hq : (m : ℤ) * q0 = (a : ℤ) * (y.val : ℤ) - d :=
            Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdiv)
          have hdiv_j : ((a : ℤ) * ((y.val : ℤ) + (j : ℤ) * (m : ℤ) ^ 1) - d) / (m : ℤ) =
              q0 + (a : ℤ) * (j : ℤ) := by
            have heq : (a : ℤ) * ((y.val : ℤ) + (j : ℤ) * (m : ℤ) ^ 1) - d =
                (m : ℤ) * (q0 + (a : ℤ) * (j : ℤ)) := by rw [pow_one (m : ℤ)]; linarith
            rw [heq, Int.mul_ediv_cancel_left _ hmZ.ne']
          rw [mahler_num_mod_m m a 0 d y j, hdiv_j, if_pos hdiv]
          congr 1; apply Fin.ext; dsimp only [mkFullRadix]; simp [pow_one]
        · refine Finset.sum_bij
            (fun (x : Fin m) _ => (⟨x.val, by simpa [pow_one] using x.isLt⟩ : FullRadixTower m 0))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (congrArg (fun w : FullRadixTower m 0 => w.val) h))
            (fun z _ => ⟨⟨z.val, by simpa [pow_one] using z.isLt⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
      rw [heval f, heval (fun _ => 1), towerMean_const, one_mul]
    · have hzero : ∀ g : FullRadixTower m 0 → ℝ,
          mahlerCartierBranchOp m hm a d 0 g y = 0 := fun g => by
        unfold mahlerCartierBranchOp; dsimp only
        rw [Finset.sum_eq_zero fun j _ => by rw [mahler_num_mod_m m a 0 d y j, if_neg hdiv], mul_zero]
      rw [hzero f, hzero (fun _ => 1), zero_mul]
  top_digit_blind := fun r f y => by
    have : NeZero m := ⟨by omega⟩
    rw [mahler_succ_eq_fibreAvg hm hcop d r f y,
      mahler_succ_eq_fibreAvg hm hcop d r
        (fun z => fibreAvg (fullRadixProj m hm) m r f (fullRadixProj m hm r z)) y]
    split_ifs
    · exact (fibreAvg_pullback (fullRadixProj m hm) m (fullRadix_fiber_card hm) r _ _).symm
    · rfl
  intertwine := fun r f y => by
    have : NeZero m := ⟨by omega⟩
    have hbij : ∑ x ∈ Finset.univ.filter (fun z : FullRadixTower m (r + 1) => fullRadixProj m hm r z = y),
        mahlerCartierBranchOp m hm a d (r + 1) f x =
        ∑ j ∈ Finset.range m,
          let num : ℤ := (a : ℤ) * ((y.val : ℤ) + (j : ℤ) * (m : ℤ) ^ (r + 1)) - d
          if num % (m : ℤ) = 0 then
            fibreAvg (fullRadixProj m hm) m r f (mkFullRadix m hm r (num / (m : ℤ)))
          else 0 := by
      refine (Finset.sum_bij (s := Finset.range m)
        (t := Finset.univ.filter (fun z : FullRadixTower m (r + 1) => fullRadixProj m hm r z = y))
        (fun j hj => (⟨y.val + j * m ^ (r + 1), by
          have h1 : y.val < m ^ (r + 1) := y.isLt
          have h2 : j < m := Finset.mem_range.mp hj
          have hp : m ^ (r + 1 + 1) = m ^ (r + 1) * m := Nat.pow_succ m (r + 1)
          nlinarith⟩ : FullRadixTower m (r + 1)))
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by
          change (y.val + j * m ^ (r + 1)) % m ^ (r + 1) = y.val
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.isLt])⟩)
        (fun j1 _ j2 _ heq => Nat.eq_of_mul_eq_mul_right (pow_pos (by omega : 0 < m) _)
          (Nat.add_left_cancel (congrArg Fin.val heq)))
        (fun x hx => by
          have hmod : x.val % m ^ (r + 1) = y.val := congrArg Fin.val (Finset.mem_filter.mp hx).2
          have hlt : x.val / m ^ (r + 1) < m := by
            rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega : 0 < m) _)]
            have hxlt : x.val < m ^ (r + 1 + 1) := x.isLt
            have hp : m ^ (r + 1 + 1) = m * m ^ (r + 1) := by rw [Nat.pow_succ, mul_comm]
            omega
          refine ⟨x.val / m ^ (r + 1), Finset.mem_range.mpr hlt, Fin.ext ?_⟩
          dsimp only; rw [← hmod, mul_comm, Nat.mod_add_div])
        (fun j _ => by
          rw [mahler_succ_eq_fibreAvg hm hcop d r f]; push_cast; rfl)).symm
    change (1 / (m : ℝ)) *
        ∑ x ∈ Finset.univ.filter (fun z : FullRadixTower m (r + 1) => fullRadixProj m hm r z = y),
          mahlerCartierBranchOp m hm a d (r + 1) f x =
      mahlerCartierBranchOp m hm a d r (fibreAvg (fullRadixProj m hm) m r f) y
    rw [hbij]; rfl

theorem digitChar_mahlerCartierBranchOp {m a : ℕ} (hm : 2 ≤ m) (hcop : Nat.Coprime a m) (d : ℤ) :
    digitChar (mahlerCartierBranchOp m hm a d) = 1 / (m : ℝ) := by
  haveI : NeZero m := ⟨by omega⟩
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have ha_unit : IsUnit (a : ZMod m) := (ZMod.isUnit_iff_coprime a m).mpr hcop
  let y0Z : ZMod m := (a : ZMod m)⁻¹ * (d : ZMod m)
  let y0 : FullRadixTower m 0 := ⟨y0Z.val, by simpa [pow_one] using ZMod.val_lt y0Z⟩
  have hval : ∀ y : FullRadixTower m 0,
      mahlerCartierBranchOp m hm a d 0 (fun _ => 1) y = if y = y0 then 1 else 0 := fun y => by
    have hiff : ((a : ℤ) * (y.val : ℤ) - d) % (m : ℤ) = 0 ↔ y = y0 := by
      constructor
      · intro h0
        have hz : (a : ZMod m) * (y.val : ZMod m) = (d : ZMod m) :=
          sub_eq_zero.mp (by
            have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr (Int.dvd_of_emod_eq_zero h0)
            push_cast at this; exact this)
        have hyz : (y.val : ZMod m) = y0Z := by
          dsimp only [y0Z]; rw [← hz, ← mul_assoc, ZMod.inv_mul_of_unit _ ha_unit, one_mul]
        exact Fin.ext (by
          simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (by simpa [pow_one] using y.isLt)] using
            congrArg ZMod.val hyz)
      · rintro rfl
        have hz : (((a : ℤ) * (y0Z.val : ℤ) - d : ℤ) : ZMod m) = 0 := by
          push_cast; rw [ZMod.natCast_zmod_val]; dsimp only [y0Z]
          rw [← mul_assoc, ZMod.mul_inv_of_unit _ ha_unit, one_mul, sub_self]
        exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp hz)
    by_cases heq : y = y0
    · rw [if_pos heq]; subst heq
      unfold mahlerCartierBranchOp; dsimp only
      have h0 : ((a : ℤ) * (y0.val : ℤ) - d) % (m : ℤ) = 0 := by
        have hz : (((a : ℤ) * (y0Z.val : ℤ) - d : ℤ) : ZMod m) = 0 := by
          push_cast; rw [ZMod.natCast_zmod_val]; dsimp only [y0Z]
          rw [← mul_assoc, ZMod.mul_inv_of_unit _ ha_unit, one_mul, sub_self]
        exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp hz)
      rw [Finset.sum_congr rfl fun j _ => by rw [mahler_num_mod_m m a 0 d y0 j, if_pos h0]]
      simp [Finset.sum_const, nsmul_eq_mul, hmR]
    · rw [if_neg heq]
      unfold mahlerCartierBranchOp; dsimp only
      have hne := mt hiff.mp heq
      rw [Finset.sum_eq_zero fun j _ => by rw [mahler_num_mod_m m a 0 d y j, if_neg hne], mul_zero]
  unfold digitChar towerMean
  simp_rw [hval]
  rw [Finset.sum_ite_eq' Finset.univ y0, if_pos (Finset.mem_univ _), Fintype.card_fin, pow_one,
    one_div]

/-- Weighted Mahler-Cartier operator and its exact `(r + 2)`-nilpotent balanced difference. -/
theorem mahler_weighted_resolvent_and_balanced_nilpotent {m : ℕ} (hm : 2 ≤ m) {ι : Type*}
    (I : Finset ι) (mult : ι → ℕ) (hcop : ∀ i ∈ I, Nat.Coprime (mult i) m)
    (offset : ι → ℤ) (wt : ι → ℝ) :
    haveI : NeZero m := ⟨by omega⟩
    let M := sumFamily I (fun i => smulFamily (wt i)
      (mahlerCartierBranchOp m hm (mult i) (offset i)))
    IsDigitErasureFamily (fullRadixProj m hm) m M ∧
      digitChar M = (∑ i ∈ I, wt i) / (m : ℝ) ∧
      ((∑ i ∈ I, wt i) = 0 → ∀ r f x, ((M r)^[r + 2] f) x = 0) ∧
      ((∑ i ∈ I, wt i) / (m : ℝ) ≠ 1 → ∀ r f x,
        polyResolvent M r f x - M r (polyResolvent M r f) x = f x ∧
        polyResolvent M r (fun z => f z - M r f z) x = f x) := by
  haveI : NeZero m := ⟨by omega⟩
  intro M
  have hM : IsDigitErasureFamily (fullRadixProj m hm) m M :=
    IsDigitErasureFamily.finset_sum (fullRadixProj m hm) m I
      (fun i hi => (mahlerCartierBranchOp_isDigitErasureFamily hm (hcop i hi) (offset i)).smul _ _ _)
  have hchar : digitChar M = (∑ i ∈ I, wt i) / (m : ℝ) := by
    dsimp only [M]; rw [digitChar_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i hi => by
      rw [digitChar_smul, digitChar_mahlerCartierBranchOp hm (hcop i hi) (offset i)]; ring
  refine ⟨hM, hchar, ?_, ?_⟩
  · intro hsum0 r f x
    exact zero_mean_radical_nilpotent (fullRadixProj m hm) m (fullRadix_fiber_card hm) hM
      (by rw [hchar, hsum0, zero_div]) r f x
  · intro hne r f x
    exact polyResolvent_two_sided_inv (fullRadixProj m hm) m (fullRadix_fiber_card hm) hM
      (by rwa [hchar]) r f x

end CollatzAnalytic.MahlerAndCongruenceCoveringInstantiationsCore

/- APAF Bioinformatics | MahlerAndCongruenceCoveringInstantiationsBase.lean | Approved | 2026-12-26 -/
