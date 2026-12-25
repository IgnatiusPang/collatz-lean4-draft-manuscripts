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

1. **Part A — Composite-Radix `m`-Regular Mahler-Cartier Operators (`∀ m ≥ 2`):**
   On the full ring tower `FullRadixTower m r := Fin (m ^ (r + 1))`, every affine branch operator
   with `Nat.Coprime a m` belongs to `IsDigitErasureFamily`, yielding exact degree-`(r + 1)`
   polynomial inverses, `(r + 2)`-nilpotent zero-sum balanced Thue-Morse difference operators,
   and an explicit composite `m = 6` instantiation.
2. **Part B — Disjoint Congruence-Tree Coverings (Korec-Znám / Erdős-Selfridge):**
   Reciprocal-modulus packing bound `∑ 1 / m_i ≤ 1`, exact covering equivalence `↔ ∑ 1 / m_i = 1`,
   non-covering floor `1 / M ≤ 1 - ∑ 1 / m_i`, and mixed-modulus `M = 12` covering witness.
3. **Part C — Cross-Modulus Semidirect Operator on `FullRadixTower m r × ZMod q`:**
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

/-! ## Part B. Disjoint Congruence-Tree Coverings (Korec-Znám / Erdős-Selfridge) -/

/-- Congruence class `{n : ℕ | n % mod = rem % mod}`. -/
def congrClass (rem mod : ℕ) : Set ℕ := {n : ℕ | n % mod = rem % mod}

private lemma card_filter_congrClass_range {M mod rem : ℕ} (hmod : 1 ≤ mod) (hdvd : mod ∣ M) :
    ((Finset.range M).filter (fun n => n % mod = rem % mod)).card = M / mod := by
  obtain ⟨q, rfl⟩ := hdvd
  have hdiv : mod * q / mod = q := Nat.mul_div_cancel_left q (by omega)
  rw [hdiv]
  let φ : Fin q → ℕ := fun k => rem % mod + k.val * mod
  have heq : (Finset.range (mod * q)).filter (fun n => n % mod = rem % mod) =
      Finset.univ.image φ := by
    ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hrm⟩
      have hk : n / mod < q := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith
      refine ⟨⟨n / mod, hk⟩, ?_⟩
      dsimp only [φ]; rw [← hrm, mul_comm, Nat.mod_add_div]
    · rintro ⟨k, rfl⟩
      have hrlt : rem % mod < mod := Nat.mod_lt rem (by omega)
      refine ⟨by dsimp only [φ]; have hk : k.val + 1 ≤ q := k.isLt; nlinarith, ?_⟩
      dsimp only [φ]; rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
  have hinj : Function.Injective φ := fun k1 k2 h =>
    Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < mod) (by dsimp only [φ] at h; omega))
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- Universal Korec-Znám / Erdős-Selfridge packing bound, exact-covering iff, and `1/M` floor. -/
theorem disjoint_congr_packing_and_exact_cover {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (rem mod : ι → ℕ) (M : ℕ) (hM : 1 ≤ M)
    (hmod : ∀ i ∈ I, 1 ≤ mod i ∧ mod i ∣ M)
    (hdisj : (I : Set ι).PairwiseDisjoint (fun i => congrClass (rem i) (mod i))) :
    ∑ i ∈ I, (1 / (mod i : ℝ)) ≤ 1 ∧
      ((⋃ i ∈ I, congrClass (rem i) (mod i)) = Set.univ ↔ ∑ i ∈ I, (1 / (mod i : ℝ)) = 1) ∧
      (∑ i ∈ I, (1 / (mod i : ℝ)) < 1 → 1 / (M : ℝ) ≤ 1 - ∑ i ∈ I, (1 / (mod i : ℝ))) := by
  classical
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let S : ι → Finset ℕ := fun i => (Finset.range M).filter (fun n => n % mod i = rem i % mod i)
  have hS_disj : (I : Set ι).PairwiseDisjoint S := fun i hi j hj hne => by
    change Disjoint (S i) (S j)
    rw [Finset.disjoint_left]; intro n hni hnj
    exact Set.disjoint_left.mp (hdisj hi hj hne)
      (Finset.mem_filter.mp hni).2 (Finset.mem_filter.mp hnj).2
  have hcard_union : (I.biUnion S).card = ∑ i ∈ I, M / mod i := by
    rw [Finset.card_biUnion hS_disj]
    exact Finset.sum_congr rfl fun i hi =>
      card_filter_congrClass_range (hmod i hi).1 (hmod i hi).2
  have hsub_range : I.biUnion S ⊆ Finset.range M :=
    Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _
  have hcard_le : ∑ i ∈ I, M / mod i ≤ M := by
    rw [← hcard_union]; exact (Finset.card_le_card hsub_range).trans (by simp)
  have hsum_eq : (∑ i ∈ I, (M / mod i : ℕ) : ℝ) = (M : ℝ) * ∑ i ∈ I, (1 / (mod i : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by
      have hm_ne : (mod i : ℝ) ≠ 0 := by exact_mod_cast (by have := (hmod i hi).1; omega : mod i ≠ 0)
      have hcast : ((M / mod i : ℕ) : ℝ) = (M : ℝ) / (mod i : ℝ) :=
        Nat.cast_div (hmod i hi).2 hm_ne
      rw [hcast]; ring
  have hpack : ∑ i ∈ I, (1 / (mod i : ℝ)) ≤ 1 := by
    have : (M : ℝ) * ∑ i ∈ I, (1 / (mod i : ℝ)) ≤ (M : ℝ) * 1 := by
      rw [← hsum_eq, mul_one]; exact_mod_cast hcard_le
    exact le_of_mul_le_mul_left this hMR
  have hiff : (⋃ i ∈ I, congrClass (rem i) (mod i)) = Set.univ ↔ ∑ i ∈ I, (1 / (mod i : ℝ)) = 1 := by
    constructor
    · intro huniv
      have hfull : I.biUnion S = Finset.range M := by
        apply Finset.Subset.antisymm hsub_range
        intro n hn
        have hmem : n ∈ ⋃ i ∈ I, congrClass (rem i) (mod i) := by rw [huniv]; trivial
        obtain ⟨i, hi, hni⟩ := Set.mem_iUnion₂.mp hmem
        exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hn, hni⟩⟩
      have hce : ∑ i ∈ I, M / mod i = M := by rw [← hcard_union, hfull, Finset.card_range]
      have : (M : ℝ) * ∑ i ∈ I, (1 / (mod i : ℝ)) = (M : ℝ) * 1 := by
        rw [← hsum_eq, mul_one]; exact_mod_cast hce
      exact mul_left_cancel₀ hMR.ne' this
    · intro hsum1
      have hce : (∑ i ∈ I, M / mod i : ℕ) = M := by
        have : (∑ i ∈ I, (M / mod i : ℕ) : ℝ) = (M : ℝ) := by rw [hsum_eq, hsum1, mul_one]
        exact_mod_cast this
      have hfull : I.biUnion S = Finset.range M :=
        Finset.eq_of_subset_of_card_le hsub_range (by rw [hcard_union, hce, Finset.card_range])
      ext n; simp only [Set.mem_univ, iff_true]
      have hrm : n % M ∈ Finset.range M := Finset.mem_range.mpr (Nat.mod_lt n (by omega))
      rw [← hfull] at hrm
      obtain ⟨i, hi, hni⟩ := Finset.mem_biUnion.mp hrm
      have hmod_eq : (n % M) % mod i = rem i % mod i := (Finset.mem_filter.mp hni).2
      rw [Nat.mod_mod_of_dvd n (hmod i hi).2] at hmod_eq
      exact Set.mem_iUnion₂.mpr ⟨i, hi, hmod_eq⟩
  have hfloor : ∑ i ∈ I, (1 / (mod i : ℝ)) < 1 → 1 / (M : ℝ) ≤ 1 - ∑ i ∈ I, (1 / (mod i : ℝ)) := by
    intro hlt
    have hlt_nat : ∑ i ∈ I, M / mod i < M := by
      have : ((∑ i ∈ I, M / mod i : ℕ) : ℝ) < (M : ℝ) := by
        rw [Nat.cast_sum, hsum_eq]; nlinarith
      exact_mod_cast this
    have hstep : ((∑ i ∈ I, M / mod i : ℕ) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hlt_nat
    rw [Nat.cast_sum, hsum_eq] at hstep
    rw [div_le_iff₀ hMR]; linarith
  exact ⟨hpack, hiff, hfloor⟩

/-- Mixed-modulus pairwise-disjoint covering witness `{(0, 2), (1, 6), (5, 6), (3, 12), (9, 12)}`. -/
theorem korec_znam_mod12_covering_witness :
    let pairs : Finset (ℕ × ℕ) := {(0, 2), (1, 6), (5, 6), (3, 12), (9, 12)}
    (pairs : Set (ℕ × ℕ)).PairwiseDisjoint (fun p => congrClass p.1 p.2) ∧
      (⋃ p ∈ pairs, congrClass p.1 p.2) = Set.univ ∧
      ∑ p ∈ pairs, (1 / (p.2 : ℝ)) = 1 := by
  intro pairs
  have hdisj : (pairs : Set (ℕ × ℕ)).PairwiseDisjoint (fun p => congrClass p.1 p.2) := by
    intro p hp q hq hne
    change Disjoint (congrClass p.1 p.2) (congrClass q.1 q.2)
    rw [Set.disjoint_left]; intro n hnp hnq
    simp only [pairs, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
    dsimp only [congrClass, Set.mem_setOf_eq] at hnp hnq
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      first | exact hne rfl | (norm_num at hnp hnq; omega)
  have hsum : ∑ p ∈ pairs, (1 / (p.2 : ℝ)) = 1 := by
    simp only [pairs]; norm_num
  have huniv := (disjoint_congr_packing_and_exact_cover pairs Prod.fst Prod.snd 12 (by decide)
    (by intro p hp; simp only [pairs, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide) hdisj).2.1.mpr hsum
  exact ⟨hdisj, huniv, hsum⟩

/-! ## Part C. Cross-Modulus Semidirect Operator & Commutator Equilibrium -/

/-- Bijective affine backward permutation `v ↦ m⁻¹ (b^a v - c)` on `ZMod q`. -/
def genModQPerm (m q : ℕ) (hmq : Nat.Coprime m q) {b : ℕ} (hbq : Nat.Coprime b q)
    (c : ℤ) (a : ℕ) : Equiv.Perm (ZMod q) :=
  let mInv : ZMod q := ↑((ZMod.unitOfCoprime m hmq)⁻¹)
  let baInv : ZMod q := ↑(((ZMod.unitOfCoprime b hbq) ^ a)⁻¹)
  { toFun := fun v => mInv * ((b : ZMod q) ^ a * v - (c : ZMod q))
    invFun := fun w => baInv * ((m : ZMod q) * w + (c : ZMod q))
    left_inv := fun v => by
      have hm1 : (m : ZMod q) * mInv = 1 := by simp [mInv, ZMod.coe_unitOfCoprime]
      have hb1 : baInv * (b : ZMod q) ^ a = 1 := by
        change (((ZMod.unitOfCoprime b hbq) ^ a)⁻¹ : (ZMod q)ˣ).val *
          ((ZMod.unitOfCoprime b hbq : (ZMod q)ˣ).val) ^ a = 1
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      calc baInv * ((m : ZMod q) * (mInv * ((b : ZMod q) ^ a * v - (c : ZMod q))) + (c : ZMod q))
          = baInv * (((m : ZMod q) * mInv) * ((b : ZMod q) ^ a * v - (c : ZMod q)) + (c : ZMod q)) := by ring
        _ = (baInv * (b : ZMod q) ^ a) * v := by rw [hm1]; ring
        _ = v := by rw [hb1, one_mul]
    right_inv := fun w => by
      have hm1 : mInv * (m : ZMod q) = 1 := by simp [mInv, ZMod.coe_unitOfCoprime]
      have hb1 : (b : ZMod q) ^ a * baInv = 1 := by
        change ((ZMod.unitOfCoprime b hbq : (ZMod q)ˣ).val) ^ a *
          (((ZMod.unitOfCoprime b hbq) ^ a)⁻¹ : (ZMod q)ˣ).val = 1
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc mInv * ((b : ZMod q) ^ a * (baInv * ((m : ZMod q) * w + (c : ZMod q))) - (c : ZMod q))
          = mInv * (((b : ZMod q) ^ a * baInv) * ((m : ZMod q) * w + (c : ZMod q)) - (c : ZMod q)) := by ring
        _ = (mInv * (m : ZMod q)) * w := by rw [hb1]; ring
        _ = w := by rw [hm1, one_mul] }

/-- Universal 4-step commutator law: `(τ_1⁻¹ τ_2 τ_1 τ_2⁻¹)(v) = v - m⁻¹ (b - 1) c`. -/
theorem genModQ_four_step_commutator (m q b : ℕ) (hmq : Nat.Coprime m q)
    (hbq : Nat.Coprime b q) (c : ℤ) (v : ZMod q) :
    ((genModQPerm m q hmq hbq c 1)⁻¹ * genModQPerm m q hmq hbq c 2 *
      genModQPerm m q hmq hbq c 1 * (genModQPerm m q hmq hbq c 2)⁻¹) v =
      v - (↑((ZMod.unitOfCoprime m hmq)⁻¹) : ZMod q) * ((b : ZMod q) - 1) * (c : ZMod q) := by
  let mInv : ZMod q := ↑((ZMod.unitOfCoprime m hmq)⁻¹)
  let bInv1 : ZMod q := ↑(((ZMod.unitOfCoprime b hbq) ^ 1)⁻¹)
  let bInv2 : ZMod q := ↑(((ZMod.unitOfCoprime b hbq) ^ 2)⁻¹)
  have hm1 : mInv * (m : ZMod q) = 1 := by simp [mInv, ZMod.coe_unitOfCoprime]
  have hm2 : (m : ZMod q) * mInv = 1 := by simp [mInv, ZMod.coe_unitOfCoprime]
  have hb1 : bInv1 * (b : ZMod q) = 1 := by
    change (((ZMod.unitOfCoprime b hbq) ^ 1)⁻¹ : (ZMod q)ˣ).val *
      (ZMod.unitOfCoprime b hbq : (ZMod q)ˣ).val = 1
    rw [pow_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hb2 : (b : ZMod q) ^ 2 * bInv2 = 1 := by
    change ((ZMod.unitOfCoprime b hbq : (ZMod q)ˣ).val) ^ 2 *
      (((ZMod.unitOfCoprime b hbq) ^ 2)⁻¹ : (ZMod q)ˣ).val = 1
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  change bInv1 * ((m : ZMod q) *
    (mInv * ((b : ZMod q) ^ 2 *
      (mInv * ((b : ZMod q) ^ 1 *
        (bInv2 * ((m : ZMod q) * v + (c : ZMod q))) - (c : ZMod q))) - (c : ZMod q))) + (c : ZMod q)) =
    v - mInv * ((b : ZMod q) - 1) * (c : ZMod q)
  rw [pow_one]
  calc bInv1 * ((m : ZMod q) *
        (mInv * ((b : ZMod q) ^ 2 *
          (mInv * ((b : ZMod q) * (bInv2 * ((m : ZMod q) * v + (c : ZMod q))) - (c : ZMod q))) - (c : ZMod q))) + (c : ZMod q))
      = bInv1 * (((m : ZMod q) * mInv) *
          (mInv * (((b : ZMod q) ^ 2 * bInv2) * (b : ZMod q) * ((m : ZMod q) * v + (c : ZMod q)) -
            (b : ZMod q) ^ 2 * (c : ZMod q)) - (c : ZMod q)) + (c : ZMod q)) := by ring
    _ = bInv1 * (mInv * ((b : ZMod q) * ((m : ZMod q) * v + (c : ZMod q)) -
          (b : ZMod q) ^ 2 * (c : ZMod q)) - (c : ZMod q) + (c : ZMod q)) := by rw [hm2, hb2]; ring
    _ = (bInv1 * (b : ZMod q)) * ((mInv * (m : ZMod q)) * v - mInv * ((b : ZMod q) - 1) * (c : ZMod q)) := by ring
    _ = v - mInv * ((b : ZMod q) - 1) * (c : ZMod q) := by rw [hb1, hm1]; ring

/-- Explicit composite `m = 6` balanced zero-sum Mahler-Cartier instantiation (`5` vs `1`). -/
theorem mahler_composite_mod6_instantiation :
    let hm6 : 2 ≤ 6 := by decide
    let I : Finset Bool := Finset.univ
    let mult : Bool → ℕ := fun flag => if flag then 5 else 1
    let offset : Bool → ℤ := fun flag => if flag then 1 else 0
    let wt : Bool → ℝ := fun flag => if flag then 1 else -1
    let M6 := sumFamily I (fun i => smulFamily (wt i)
      (mahlerCartierBranchOp 6 hm6 (mult i) (offset i)))
    IsDigitErasureFamily (fullRadixProj 6 hm6) 6 M6 ∧
      digitChar M6 = 0 ∧
      (∀ r f x, ((M6 r)^[r + 2] f) x = 0) ∧
      (∀ r f x,
        polyResolvent M6 r f x - M6 r (polyResolvent M6 r f) x = f x ∧
        polyResolvent M6 r (fun z => f z - M6 r f z) x = f x) := by
  have hm6 : 2 ≤ 6 := by decide
  have hcop : ∀ i ∈ (Finset.univ : Finset Bool), Nat.Coprime (if i then 5 else 1) 6 := by
    intro i _; cases i <;> decide
  have h := mahler_weighted_resolvent_and_balanced_nilpotent hm6
    (Finset.univ : Finset Bool) (fun i => if i then 5 else 1) hcop
    (fun i => if i then 1 else 0) (fun i => if i then 1 else -1)
  have hsum0 : ∑ i : Bool, (if i then (1 : ℝ) else -1) = 0 := by simp
  have hdiv0 : (∑ i : Bool, (if i then (1 : ℝ) else -1)) / ((6 : ℕ) : ℝ) = 0 := by
    rw [hsum0, zero_div]
  refine ⟨h.1, by rw [h.2.1, hdiv0], h.2.2.1 hsum0, h.2.2.2 (by rw [hdiv0]; norm_num)⟩

/-- Law 5 instantiation on `FullRadixTower m r × ZMod q`: unique uniform mod-`q` equilibrium
when `(b - 1)` and `c` are units in `ZMod q`, plus both sharp degenerate splittings. -/
theorem genModQ_semidirect_equilibrium_and_splittings {m q b : ℕ} (hm : 2 ≤ m)
    [NeZero q] (hmq : Nat.Coprime m q) (hbq : Nat.Coprime b q) (c : ℤ) :
    let hm_ne : NeZero m := ⟨by omega⟩
    let S : Fin 2 → ∀ r, (FullRadixTower m r → ℝ) → (FullRadixTower m r → ℝ) :=
      fun _ => smulFamily ((m : ℝ) / 2) (mahlerCartierBranchOp m hm 1 0)
    let τ : Fin 2 → Equiv.Perm (ZMod q) :=
      fun i => genModQPerm m q hmq hbq c (if i = 0 then 1 else 2)
    (IsUnit ((b : ZMod q) - 1) → IsUnit (c : ZMod q) →
      ∀ (r : ℕ) (f : FullRadixTower m r × ZMod q → ℝ),
        (∀ xy, semidirectOp (Finset.univ : Finset (Fin 2)) S τ r f xy = f xy) →
        ∀ xy : FullRadixTower m r × ZMod q,
          f xy = towerMean r (fun x' => f (x', 0)) *
            ((sumXOp (Finset.univ : Finset (Fin 2)) S r)^[r + 1] (fun _ => 1) xy.1)) ∧
    ((c : ZMod q) = 0 →
      ∀ (r : ℕ) (g : FullRadixTower m r → ℝ) (xy : FullRadixTower m r × ZMod q),
        semidirectOp (Finset.univ : Finset (Fin 2)) S τ r
          (fun p => if p.2 = 0 then g p.1 else 0) xy =
          (if xy.2 = 0 then sumXOp (Finset.univ : Finset (Fin 2)) S r g xy.1 else 0) ∧
        semidirectOp (Finset.univ : Finset (Fin 2)) S τ r
          (fun p => if p.2 ≠ 0 then g p.1 else 0) xy =
          (if xy.2 ≠ 0 then sumXOp (Finset.univ : Finset (Fin 2)) S r g xy.1 else 0)) ∧
    ((b : ZMod q) = 1 → (m : ZMod q) = 1 → (c : ZMod q) = 0 →
      ∀ (r : ℕ) (y₀ : ZMod q) (g : FullRadixTower m r → ℝ) (xy : FullRadixTower m r × ZMod q),
        semidirectOp (Finset.univ : Finset (Fin 2)) S τ r
          (fun p => if p.2 = y₀ then g p.1 else 0) xy =
          (if xy.2 = y₀ then sumXOp (Finset.univ : Finset (Fin 2)) S r g xy.1 else 0)) := by
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  intro hm_ne S τ
  have hS : ∀ i ∈ (Finset.univ : Finset (Fin 2)), IsDigitErasureFamily (fullRadixProj m hm) m (S i) :=
    fun _ _ => (mahlerCartierBranchOp_isDigitErasureFamily hm (Nat.coprime_one_left m) 0).smul _ _ _
  have hchar_i : ∀ i : Fin 2, digitChar (S i) = 1 / 2 := fun _ => by
    dsimp only [S]
    rw [digitChar_smul, digitChar_mahlerCartierBranchOp hm (Nat.coprime_one_left m) 0]
    field_simp [hmR_pos.ne']
  have hpos : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < digitChar (S i) := fun i _ => by
    rw [hchar_i i]; norm_num
  have hsum1 : ∑ i ∈ (Finset.univ : Finset (Fin 2)), digitChar (S i) = 1 := by
    simp_rw [hchar_i]; norm_num
  have hS_zero : ∀ (i : Fin 2) (r : ℕ) (x : FullRadixTower m r), S i r (fun _ => 0) x = 0 :=
    fun i r x => by
      have hsm := (hS i (Finset.mem_univ _)).map_smul r 0 (fun _ => 0) x
      simpa using hsm
  refine ⟨?_, ?_, ?_⟩
  · intro hb_u hc_u r f hfix xy
    let mInvU : (ZMod q)ˣ := (ZMod.unitOfCoprime m hmq)⁻¹
    let δ : ZMod q := (mInvU : ZMod q) * ((b : ZMod q) - 1) * (c : ZMod q)
    have hδ_u : IsUnit δ := ((mInvU.isUnit).mul hb_u).mul hc_u
    set γ : Equiv.Perm (ZMod q) := (τ 0)⁻¹ * τ 1 * τ 0 * (τ 1)⁻¹
    have hγ_step : ∀ v : ZMod q, γ v = v - δ := fun v => by
      have := genModQ_four_step_commutator m q b hmq hbq c v
      simpa [γ, τ, δ, mInvU] using this
    have hγ_iter : ∀ (k : ℕ) (v : ZMod q), (γ^[k]) v = v - (k : ZMod q) * δ := fun k => by
      induction k with
      | zero => intro v; simp
      | succ k ih =>
          intro v; rw [Function.iterate_succ_apply', ih v, hγ_step]
          push_cast; ring
    have htrans : ∀ y : ZMod q, ∃ k : ℕ, (γ^[k]) 0 = y := fun y => by
      let δInv : ZMod q := ↑(hδ_u.unit⁻¹)
      let kZ : ZMod q := -(δInv * y)
      refine ⟨kZ.val, ?_⟩
      rw [hγ_iter, ZMod.natCast_zmod_val]; dsimp only [kZ]
      have hmul : δInv * δ = 1 := by simp [δInv, hδ_u.unit_spec]
      calc 0 - -(δInv * y) * δ = (δInv * δ) * y := by ring
        _ = y := by rw [hmul, one_mul]
    exact semidirect_commutator_equilibrium (fullRadixProj m hm) m (Finset.univ : Finset (Fin 2))
      S τ (fullRadix_fiber_card hm) hS hpos hsum1 (Finset.mem_univ (0 : Fin 2))
      (Finset.mem_univ (1 : Fin 2)) 0 htrans r f hfix xy
  · intro hc0 r g xy
    have hτ0 : ∀ i : Fin 2, τ i 0 = 0 := fun i => by
      dsimp only [τ, genModQPerm]
      simp [hc0]
    have hτ_iff : ∀ i : Fin 2, τ i xy.2 = 0 ↔ xy.2 = 0 := fun i => by
      constructor
      · intro h; exact (τ i).injective (h.trans (hτ0 i).symm)
      · intro h; rw [h, hτ0 i]
    constructor
    · unfold semidirectOp sumXOp
      by_cases hy : xy.2 = 0
      · simp only [hy, ↓reduceIte]
        exact Finset.sum_congr rfl fun i _ => by
          have hi : τ i 0 = 0 := hτ0 i
          simp only [hi, ↓reduceIte]
      · simp only [hy, ↓reduceIte]
        exact Finset.sum_eq_zero fun i _ => by
          have hne : τ i xy.2 ≠ 0 := mt (hτ_iff i).mp hy
          simp only [hne, ↓reduceIte]; exact hS_zero i r xy.1
    · unfold semidirectOp sumXOp
      by_cases hy : xy.2 = 0
      · simp only [ne_eq, hy, not_true_eq_false, ↓reduceIte]
        exact Finset.sum_eq_zero fun i _ => by
          have hi : τ i 0 = 0 := hτ0 i
          simp only [hi, not_true_eq_false, ↓reduceIte]; exact hS_zero i r xy.1
      · simp only [ne_eq, hy, not_false_eq_true, ↓reduceIte]
        exact Finset.sum_congr rfl fun i _ => by
          have hne : τ i xy.2 ≠ 0 := mt (hτ_iff i).mp hy
          simp only [hne, not_false_eq_true, ↓reduceIte]
  · intro hb1 hm1 hc0 r y₀ g xy
    have hτ_id : ∀ (i : Fin 2) (v : ZMod q), τ i v = v := fun i v => by
      have hmInv1 : (↑((ZMod.unitOfCoprime m hmq)⁻¹) : ZMod q) = 1 := by
        have := ZMod.mul_inv_of_unit (m : ZMod q) (by rw [hm1]; exact isUnit_one)
        have hm_eq : (↑((ZMod.unitOfCoprime m hmq)⁻¹) : ZMod q) * (m : ZMod q) = 1 := by
          simp [ZMod.coe_unitOfCoprime]
        rw [hm1, mul_one] at hm_eq; exact hm_eq
      dsimp only [τ, genModQPerm]
      simp [hb1, hc0, hmInv1]
    unfold semidirectOp sumXOp
    by_cases hy : xy.2 = y₀
    · simp only [hy, ↓reduceIte]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [hτ_id i y₀, ↓reduceIte]
    · simp only [hy, ↓reduceIte]
      exact Finset.sum_eq_zero fun i _ => by
        simp only [hτ_id i xy.2, hy, ↓reduceIte]; exact hS_zero i r xy.1

/-- **Principal `#642` Bundle (Standalone Pure Mathlib, Zero Collatz Imports):**
Combines all three pillars: (1) axiomatic projective digit-erasure algebra laws,
(2) abstract forest antichains, arbitrary-base spines/Pillai locks, & `(p, b)` Kirchhoff
base-flip/Kakutani threshold, and (3) composite-radix Mahler-Cartier operators (including
explicit `m = 6`), Korec-Znám/Erdős-Selfridge disjoint congruence coverings, & cross-modulus
commutator equilibrium with both degenerate splittings. -/
theorem projective_digit_erasure_general_base_mahler_and_covering_core :
    (∀ (m : ℕ) (hm : 2 ≤ m),
      haveI : NeZero m := ⟨by omega⟩
      ∀ {ι : Type*} (I : Finset ι) (mult : ι → ℕ) (hcop : ∀ i ∈ I, Nat.Coprime (mult i) m)
        (offset : ι → ℤ) (wt : ι → ℝ),
        let M := sumFamily I (fun i => smulFamily (wt i)
          (mahlerCartierBranchOp m hm (mult i) (offset i)))
        IsDigitErasureFamily (fullRadixProj m hm) m M ∧
        digitChar M = (∑ i ∈ I, wt i) / (m : ℝ) ∧
        ((∑ i ∈ I, wt i) = 0 → ∀ r f x, ((M r)^[r + 2] f) x = 0)) ∧
    (let hm6 : 2 ≤ 6 := by decide;
      let M6 := sumFamily (Finset.univ : Finset Bool) (fun i =>
        smulFamily (if i then (1 : ℝ) else -1)
          (mahlerCartierBranchOp 6 hm6 (if i then 5 else 1) (if i then 1 else 0)));
      IsDigitErasureFamily (fullRadixProj 6 hm6) 6 M6 ∧
      digitChar M6 = 0 ∧
      (∀ r f x, ((M6 r)^[r + 2] f) x = 0)) ∧
    (∀ {α : Type*} {T : α → α} {W : Set α},
      W.PairwiseDisjoint (reachesSet T) ↔ ∀ u ∈ W, ∀ v ∈ W, reaches T v u → u = v) ∧
    (∀ (m b_v c : ℤ) (x : ℕ → ℤ) (L : ℕ),
      (∀ k < L, m * x k + c = b_v * x (k + 1)) →
      b_v ^ L * ((m - b_v) * x L + c) = m ^ L * ((m - b_v) * x 0 + c)) ∧
    (orderOf (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 7)) = 3 ∧
      orderOf (ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 7)) = 6 ∧
      orderOf (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 11)) = 10 ∧
      orderOf (ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 11)) = 5) ∧
    (∀ {p b : ℕ}, 2 ≤ p → 2 ≤ b → ∀ s : ℝ,
      1 < (p : ℝ) * (1 - (b : ℝ) ^ (-s)) ↔
        Real.log ((p : ℝ) / ((p : ℝ) - 1)) / Real.log (b : ℝ) < s) ∧
    (let pairs : Finset (ℕ × ℕ) := {(0, 2), (1, 6), (5, 6), (3, 12), (9, 12)};
      (pairs : Set (ℕ × ℕ)).PairwiseDisjoint (fun p => congrClass p.1 p.2) ∧
      (⋃ p ∈ pairs, congrClass p.1 p.2) = Set.univ ∧
      ∑ p ∈ pairs, (1 / (p.2 : ℝ)) = 1) ∧
    (∀ (m q b : ℕ) (hmq : Nat.Coprime m q) (hbq : Nat.Coprime b q) (c : ℤ) (v : ZMod q),
      ((genModQPerm m q hmq hbq c 1)⁻¹ * genModQPerm m q hmq hbq c 2 *
        genModQPerm m q hmq hbq c 1 * (genModQPerm m q hmq hbq c 2)⁻¹) v =
        v - (↑((ZMod.unitOfCoprime m hmq)⁻¹) : ZMod q) * ((b : ZMod q) - 1) * (c : ZMod q)) ∧
    (∀ (m q b : ℕ) (hm : 2 ≤ m) [NeZero q] (hmq : Nat.Coprime m q) (hbq : Nat.Coprime b q)
        (c : ℤ),
      haveI : NeZero m := ⟨by omega⟩
      let S : Fin 2 → ∀ r, (FullRadixTower m r → ℝ) → (FullRadixTower m r → ℝ) :=
        fun _ => smulFamily ((m : ℝ) / 2) (mahlerCartierBranchOp m hm 1 0)
      let τ : Fin 2 → Equiv.Perm (ZMod q) :=
        fun i => genModQPerm m q hmq hbq c (if i = 0 then 1 else 2)
      IsUnit ((b : ZMod q) - 1) → IsUnit (c : ZMod q) →
        ∀ (r : ℕ) (f : FullRadixTower m r × ZMod q → ℝ),
          (∀ xy, semidirectOp (Finset.univ : Finset (Fin 2)) S τ r f xy = f xy) →
          ∀ xy : FullRadixTower m r × ZMod q,
            f xy = towerMean r (fun x' => f (x', 0)) *
              ((sumXOp (Finset.univ : Finset (Fin 2)) S r)^[r + 1] (fun _ => 1) xy.1)) :=
  ⟨fun _ hm _ I mult hcop offset wt => by
      have h := mahler_weighted_resolvent_and_balanced_nilpotent hm I mult hcop offset wt
      exact ⟨h.1, h.2.1, h.2.2.1⟩,
    by
      have h6 := mahler_composite_mod6_instantiation
      exact ⟨h6.1, h6.2.1, h6.2.2.1⟩,
    pairwiseDisjoint_reachesSet_iff_antichain,
    const_val_rational_centre_identity,
    genBase_base_flip_witnesses,
    fun hp hb s => genBase_kakutani_threshold_iff hp hb s,
    korec_znam_mod12_covering_witness,
    genModQ_four_step_commutator,
    fun _ _ _ hm _ hmq hbq c => (genModQ_semidirect_equilibrium_and_splittings hm hmq hbq c).1⟩

end CollatzAnalytic.MahlerAndCongruenceCoveringInstantiationsCore

/- APAF Bioinformatics | MahlerAndCongruenceCoveringInstantiationsCore.lean | Approved | 2026-12-24 -/
