/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCSection7PairCombinatorsCore

/-!
# Odd-`c` Section 7 Point Coordinates, Same-Wall Preservation, & Vertical Concentration (`PT #288` Base)

Foundational odd-`c` (`c % 3 ≠ 0`) point coordinates (`oddPartNat`, `symRepAtC`, `pointVal2C`,
`oddPartAtC`, `sgnUnitAtC`, `pointWallC`), arbitrary-jump same-wall preservation, canonical wall
preservation, and vertical concentration after a shared wall supporting
`OddCSection7LargeTrianglesCore` (`PT #288`).

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCSection7WallCoordinatesBase

open scoped BigOperators
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCSyracuseValuationCylindersCore
open PostTaoBridge.ThreeAdicEntropyCalculusBase
open PostTaoBridge.OddCSection7TriangleGeometryBase
open PostTaoBridge.OddCSection7PairExpectationBase
open PostTaoBridge.OddCSection7WhiteContractionCore
open PostTaoBridge.OddCSection7PairCombinatorsBase
open PostTaoBridge.OddCSection7PairCombinatorsCore

noncomputable section
open Classical

/-! ## 1. Odd-`c` Point Coordinates & Same-Wall Preservation -/

/-- Odd part `n / 2 ^ v2 n` built directly on `TwoThreeAdicCosetCore.v2`. -/
def oddPartNat (n : ℕ) : ℕ :=
  n / 2 ^ v2 n

theorem two_pow_v2_mul_oddPartNat {n : ℕ} (hn : 0 < n) : 2 ^ v2 n * oddPartNat n = n :=
  Nat.mul_div_cancel' (two_pow_v2_dvd hn)

theorem oddPartNat_odd {n : ℕ} (hn : 0 < n) : oddPartNat n % 2 = 1 :=
  div_two_pow_v2_odd hn

/-- Centered symmetric representative at odd-`c` level `k` and shift `l` (`0` if `k > n`). -/
def symRepAtC (c : ℤ) (n k l : ℕ) (ξ : ZMod (3 ^ n)) : ℤ :=
  if hk : k ≤ n then
    symRep (3 ^ k) (projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ l))
  else 0

/-- `2`-adic valuation `d_x = v₂(|symRepAtC|)` at odd-`c` point `(k, l)`. -/
def pointVal2C (c : ℤ) (n k l : ℕ) (ξ : ZMod (3 ^ n)) : ℕ :=
  v2 (symRepAtC c n k l ξ).natAbs

/-- Odd part of `|symRepAtC|` at odd-`c` point `(k, l)`. -/
def oddPartAtC (c : ℤ) (n k l : ℕ) (ξ : ZMod (3 ^ n)) : ℕ :=
  oddPartNat (symRepAtC c n k l ξ).natAbs

/-- Signed odd unit `sgn(r) * oddPartNat(|r|)` at odd-`c` point `(k, l)`. -/
def sgnUnitAtC (c : ℤ) (n k l : ℕ) (ξ : ZMod (3 ^ n)) : ℤ :=
  let r := symRepAtC c n k l ξ
  if 0 ≤ r then (oddPartAtC c n k l ξ : ℤ) else -(oddPartAtC c n k l ξ : ℤ)

/-- Canonical right wall `l + pointVal2C` of odd-`c` point `(k, l)`. -/
def pointWallC (c : ℤ) (n k l : ℕ) (ξ : ZMod (3 ^ n)) : ℕ :=
  l + pointVal2C c n k l ξ

theorem isBlackC_iff_symRepAtC (c : ℤ) {n k l : ℕ} (ξ : ZMod (3 ^ n)) :
    isBlackC c n k l ξ ↔ k ≤ n ∧ 13 ≤ k ∧ |symRepAtC c n k l ξ| < (3 : ℤ) ^ (k - 12) := by
  constructor
  · rintro ⟨hk, hk13, hlt⟩
    exact ⟨hk, hk13, by simpa [symRepAtC, hk] using hlt⟩
  · rintro ⟨hk, hk13, hlt⟩
    exact ⟨hk, hk13, by simpa [symRepAtC, hk] using hlt⟩

theorem three_pow_le_two_pow_of_eight_le {a b : ℕ} (hab : 8 * a ≤ 5 * b) :
    3 ^ a ≤ 2 ^ b := by
  have h : (3 ^ a) ^ 5 ≤ (2 ^ b) ^ 5 := by
    calc (3 ^ a) ^ 5 = (3 ^ 5) ^ a := by rw [← pow_mul, mul_comm a 5, pow_mul]
      _ ≤ (2 ^ 8) ^ a := Nat.pow_le_pow_left (by decide : 3 ^ 5 ≤ 2 ^ 8) a
      _ = 2 ^ (8 * a) := by rw [← pow_mul]
      _ ≤ 2 ^ (5 * b) := Nat.pow_le_pow_right (by decide) hab
      _ = (2 ^ b) ^ 5 := by rw [← pow_mul, mul_comm b 5]
  exact (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp h

theorem black_pointVal2C_five_lt_eight_k {c : ℤ} {n k l : ℕ} (hk13 : 13 ≤ k) (hk : k ≤ n)
    (hc : c % 3 ≠ 0) {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) (hb : isBlackC c n k l ξ) :
    5 * pointVal2C c n k l ξ < 8 * k := by
  have hb_sym := (isBlackC_iff_symRepAtC c ξ).mp hb |>.2.2
  set r := symRepAtC c n k l ξ
  have hr_ne : r ≠ 0 := by
    dsimp [r, symRepAtC]; rw [dif_pos hk]
    exact symRep_unit_ne_zero_c (by omega) hk hc hξ
  have h2d_le : 2 ^ pointVal2C c n k l ξ ≤ r.natAbs := by
    have hf := two_pow_v2_mul_oddPartNat (Int.natAbs_pos.mpr hr_ne)
    have hu_pos : 1 ≤ oddPartNat r.natAbs := Nat.pos_of_ne_zero fun h0 => by
      have : oddPartNat r.natAbs % 2 = 1 := oddPartNat_odd (Int.natAbs_pos.mpr hr_ne)
      omega
    change 2 ^ v2 r.natAbs ≤ r.natAbs
    calc 2 ^ v2 r.natAbs = 2 ^ v2 r.natAbs * 1 := (mul_one _).symm
      _ ≤ 2 ^ v2 r.natAbs * oddPartNat r.natAbs := Nat.mul_le_mul_left _ hu_pos
      _ = r.natAbs := hf
  have hlt3 : (2 : ℤ) ^ pointVal2C c n k l ξ < (3 : ℤ) ^ k := by
    have h2z : (2 : ℤ) ^ pointVal2C c n k l ξ ≤ |r| := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast h2d_le
    exact lt_of_lt_of_le (lt_of_le_of_lt h2z hb_sym) (pow_le_pow_right₀ (by norm_num) (by omega))
  by_contra hnot
  have hge : (3 : ℤ) ^ k ≤ (2 : ℤ) ^ pointVal2C c n k l ξ := by
    exact_mod_cast three_pow_le_two_pow_of_eight_le (by omega)
  omega

/-- Arbitrary-jump same-wall preservation for odd-`c` black points (`j ≤ pointVal2C`). -/
theorem symRep_same_wall_of_le_val2_c {c : ℤ} {n k l j : ℕ} (hk15 : 15 ≤ k) (hk : k ≤ n)
    (hc : c % 3 ≠ 0) {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) (hb : isBlackC c n k l ξ)
    (hj : j ≤ pointVal2C c n k l ξ) :
    symRepAtC c n (k - 2) (l + j) ξ =
        (2 : ℤ) ^ (pointVal2C c n k l ξ - j) * sgnUnitAtC c n k l ξ ∧
      pointWallC c n (k - 2) (l + j) ξ = pointWallC c n k l ξ ∧
      oddPartAtC c n (k - 2) (l + j) ξ = oddPartAtC c n k l ξ := by
  have hk2_le : k - 2 ≤ n := by omega
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩
  have : NeZero (3 ^ (k - 2)) := ⟨pow_ne_zero (k - 2) (by norm_num)⟩
  set ζ : ZMod (3 ^ n) := ξ * (c : ZMod (3 ^ n))
  set r := symRepAtC c n k l ξ
  have hr_eq : r = symRep (3 ^ k) (projMod3Pow n k hk (ζ * (halfMod3Pow n) ^ l)) := by
    simp [r, symRepAtC, hk, ζ]
  have hr_ne : r ≠ 0 := by rw [hr_eq]; exact symRep_unit_ne_zero_c (by omega) hk hc hξ
  have hr_pos : 0 < r.natAbs := Int.natAbs_pos.mpr hr_ne
  set d := pointVal2C c n k l ξ
  set u := oddPartAtC c n k l ξ
  have hfact : 2 ^ d * u = r.natAbs := two_pow_v2_mul_oddPartNat hr_pos
  have hu_odd : u % 2 = 1 := oddPartNat_odd hr_pos
  set sgnU := sgnUnitAtC c n k l ξ
  have hsgn_mul : (2 : ℤ) ^ d * sgnU = r := by
    have hnat : ((2 ^ d * u : ℕ) : ℤ) = (r.natAbs : ℤ) := congrArg Nat.cast hfact
    change (2 : ℤ) ^ d * (if 0 ≤ r then (u : ℤ) else -(u : ℤ)) = r
    split_ifs with hr0
    · rw [Int.natAbs_of_nonneg hr0] at hnat; push_cast at hnat ⊢; exact hnat
    · have hneg : (r.natAbs : ℤ) = -r := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hr0)
      rw [hneg] at hnat; push_cast at hnat; linarith
  set r' : ℤ := (2 : ℤ) ^ (d - j) * sgnU
  have hr_split : (2 : ℤ) ^ j * r' = r := by
    calc (2 : ℤ) ^ j * ((2 : ℤ) ^ (d - j) * sgnU)
        = (2 : ℤ) ^ (j + (d - j)) * sgnU := by rw [pow_add]; ring
      _ = (2 : ℤ) ^ d * sgnU := by rw [Nat.add_sub_cancel' hj]
      _ = r := hsgn_mul
  have hz_eq : (r' : ZMod (3 ^ (k - 2))) =
      projMod3Pow n (k - 2) hk2_le (ζ * (halfMod3Pow n) ^ (l + j)) := by
    let ψ : ZMod (3 ^ k) →+* ZMod (3 ^ (k - 2)) := projMod3Pow k (k - 2) (by omega)
    have hrz : (r : ZMod (3 ^ (k - 2))) =
        projMod3Pow n (k - 2) hk2_le (ζ * (halfMod3Pow n) ^ l) := by
      have h1 := congrArg ψ (symRep_zmod (3 ^ k) (projMod3Pow n k hk (ζ * (halfMod3Pow n) ^ l)))
      rw [projMod3Pow_comp (by omega) hk, map_intCast, ← hr_eq] at h1
      exact h1
    have hmul_z : (2 : ZMod (3 ^ (k - 2))) ^ j * (r' : ZMod (3 ^ (k - 2))) =
        (r : ZMod (3 ^ (k - 2))) := by
      have h := congrArg (Int.cast : ℤ → ZMod (3 ^ (k - 2))) hr_split
      push_cast at h; exact h
    have hhalf := projMod3Pow_halfMod3Pow n (k - 2) hk2_le
    have hinv : (halfMod3Pow (k - 2)) ^ j * (2 : ZMod (3 ^ (k - 2))) ^ j = 1 := by
      rw [← mul_pow, mul_comm, two_mul_halfMod3Pow, one_pow]
    calc (r' : ZMod (3 ^ (k - 2)))
        = ((halfMod3Pow (k - 2)) ^ j * (2 : ZMod (3 ^ (k - 2))) ^ j) * (r' : ZMod (3 ^ (k - 2))) := by
            rw [hinv, one_mul]
      _ = (halfMod3Pow (k - 2)) ^ j * ((2 : ZMod (3 ^ (k - 2))) ^ j * (r' : ZMod (3 ^ (k - 2)))) :=
            mul_assoc _ _ _
      _ = (halfMod3Pow (k - 2)) ^ j * projMod3Pow n (k - 2) hk2_le (ζ * (halfMod3Pow n) ^ l) := by
            rw [hmul_z, hrz]
      _ = (halfMod3Pow (k - 2)) ^ j * (projMod3Pow n (k - 2) hk2_le ζ * (halfMod3Pow (k - 2)) ^ l) := by
            rw [map_mul, map_pow, hhalf]
      _ = projMod3Pow n (k - 2) hk2_le ζ * (halfMod3Pow (k - 2)) ^ (l + j) := by rw [pow_add]; ring
      _ = projMod3Pow n (k - 2) hk2_le (ζ * (halfMod3Pow n) ^ (l + j)) := by
            rw [map_mul (projMod3Pow n (k - 2) hk2_le) ζ, map_pow, hhalf]
  have h2small : 2 * |r'| < (3 ^ (k - 2) : ℤ) := by
    have hr_lt : |r| < (3 : ℤ) ^ (k - 12) := (isBlackC_iff_symRepAtC c ξ).mp hb |>.2.2
    have h2j : (1 : ℤ) ≤ (2 : ℤ) ^ j := one_le_pow₀ (by norm_num)
    have hr'_le : |r'| ≤ |r| := by
      have habs : |r| = (2 : ℤ) ^ j * |r'| := by
        rw [← hr_split, abs_mul, abs_of_nonneg (by positivity)]
      nlinarith [abs_nonneg r']
    have hk_eq : (3 : ℤ) ^ (k - 2) = 3 ^ 10 * (3 : ℤ) ^ (k - 12) := by
      rw [← pow_add, show 10 + (k - 12) = k - 2 by omega]
    nlinarith [pow_pos (by norm_num : (0 : ℤ) < 3) (k - 12)]
  have hr'_eq : symRepAtC c n (k - 2) (l + j) ξ = r' := by
    simp only [symRepAtC, hk2_le, ↓reduceDIte, show ξ * (c : ZMod (3 ^ n)) = ζ from rfl]
    rw [← hz_eq]
    exact symRep_eq_of_abs_lt (3 ^ (k - 2)) r' h2small
  have hnat_abs : r'.natAbs = 2 ^ (d - j) * u := by
    have habs_sgn : sgnU.natAbs = u := by
      change (if 0 ≤ r then (u : ℤ) else -(u : ℤ)).natAbs = u
      split_ifs <;> simp
    calc r'.natAbs = ((2 : ℤ) ^ (d - j)).natAbs * sgnU.natAbs := Int.natAbs_mul _ _
      _ = 2 ^ (d - j) * u := by rw [habs_sgn]; norm_cast
  have hv2_eq : v2 r'.natAbs = d - j := by
    rw [hnat_abs]
    have hmul : 2 ^ (d - j) * u = 2 ^ (d - j) * u := rfl
    exact v2_pow_two_mul_odd (d - j) u hu_odd
  have hodd_eq : oddPartNat r'.natAbs = u := by
    unfold oddPartNat; rw [hv2_eq, hnat_abs, Nat.mul_div_right _ (Nat.pow_pos (by decide))]
  refine ⟨hr'_eq, ?_, ?_⟩
  · unfold pointWallC pointVal2C
    rw [hr'_eq, hv2_eq]
    have hjd : j ≤ d := hj
    change l + j + (d - j) = l + d
    omega
  · unfold oddPartAtC; rw [hr'_eq, hodd_eq]

/-- Preservation of `sgnUnitAtC` on the canonical right wall `pointWallC` at reduced levels `k_x - 2 * j`. -/
theorem wall_symRep_preserved_c {c : ℤ} {n k_x l_x j : ℕ} (hk15 : 15 ≤ k_x - 2 * j) (hk : k_x ≤ n)
    (hc : c % 3 ≠ 0) {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) (hb : isBlackC c n k_x l_x ξ)
    (hj_dx : 16 * j ≤ 5 * pointVal2C c n k_x l_x ξ) :
    symRepAtC c n (k_x - 2 * j) (pointWallC c n k_x l_x ξ) ξ = sgnUnitAtC c n k_x l_x ξ ∧
      (symRepAtC c n (k_x - 2 * j) (pointWallC c n k_x l_x ξ) ξ).natAbs % 2 = 1 ∧
      |symRepAtC c n (k_x - 2 * j) (pointWallC c n k_x l_x ξ) ξ| < (3 : ℤ) ^ (k_x - 2 * j - 12) := by
  set d_x := pointVal2C c n k_x l_x ξ
  set l_wall := pointWallC c n k_x l_x ξ
  set r := symRepAtC c n k_x l_x ξ
  set sgnU := sgnUnitAtC c n k_x l_x ξ
  have hr_ne : r ≠ 0 := by
    simp only [r, symRepAtC, hk, ↓reduceDIte]
    exact symRep_unit_ne_zero_c (by omega) hk hc hξ
  have hr_pos : 0 < r.natAbs := Int.natAbs_pos.mpr hr_ne
  have hfact : 2 ^ d_x * oddPartAtC c n k_x l_x ξ = r.natAbs := two_pow_v2_mul_oddPartNat hr_pos
  have hu_odd : oddPartAtC c n k_x l_x ξ % 2 = 1 := oddPartNat_odd hr_pos
  have hsgn_mul : (2 : ℤ) ^ d_x * sgnU = r := by
    have hnat : ((2 ^ d_x * oddPartAtC c n k_x l_x ξ : ℕ) : ℤ) = (r.natAbs : ℤ) :=
      congrArg Nat.cast hfact
    change (2 : ℤ) ^ d_x * (if 0 ≤ r then (oddPartAtC c n k_x l_x ξ : ℤ)
      else -(oddPartAtC c n k_x l_x ξ : ℤ)) = r
    split_ifs with hr0
    · rw [Int.natAbs_of_nonneg hr0] at hnat; push_cast at hnat ⊢; exact hnat
    · have hneg : (r.natAbs : ℤ) = -r := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hr0)
      rw [hneg] at hnat; push_cast at hnat; linarith
  have hk_sub_le : k_x - 2 * j ≤ n := by omega
  have : NeZero (3 ^ k_x) := ⟨pow_ne_zero k_x (by norm_num)⟩
  have : NeZero (3 ^ (k_x - 2 * j)) := ⟨pow_ne_zero (k_x - 2 * j) (by norm_num)⟩
  set ζ : ZMod (3 ^ n) := ξ * (c : ZMod (3 ^ n))
  have hz_eq : (sgnU : ZMod (3 ^ (k_x - 2 * j))) =
      projMod3Pow n (k_x - 2 * j) hk_sub_le (ζ * (halfMod3Pow n) ^ l_wall) := by
    let ψ : ZMod (3 ^ k_x) →+* ZMod (3 ^ (k_x - 2 * j)) :=
      projMod3Pow k_x (k_x - 2 * j) (by omega)
    have hrz : (r : ZMod (3 ^ (k_x - 2 * j))) =
        projMod3Pow n (k_x - 2 * j) hk_sub_le (ζ * (halfMod3Pow n) ^ l_x) := by
      have h1 := congrArg ψ (symRep_zmod (3 ^ k_x) (projMod3Pow n k_x hk (ζ * (halfMod3Pow n) ^ l_x)))
      rw [projMod3Pow_comp (by omega) hk, map_intCast] at h1
      simpa [r, symRepAtC, hk, ζ] using h1
    have hmul_z : (2 : ZMod (3 ^ (k_x - 2 * j))) ^ d_x * (sgnU : ZMod (3 ^ (k_x - 2 * j))) =
        (r : ZMod (3 ^ (k_x - 2 * j))) := by
      have h := congrArg (Int.cast : ℤ → ZMod (3 ^ (k_x - 2 * j))) hsgn_mul
      push_cast at h; exact h
    have hhalf := projMod3Pow_halfMod3Pow n (k_x - 2 * j) hk_sub_le
    have hinv : (halfMod3Pow (k_x - 2 * j)) ^ d_x * (2 : ZMod (3 ^ (k_x - 2 * j))) ^ d_x = 1 := by
      rw [← mul_pow, mul_comm (halfMod3Pow (k_x - 2 * j)) 2, two_mul_halfMod3Pow, one_pow]
    calc (sgnU : ZMod (3 ^ (k_x - 2 * j)))
        = ((halfMod3Pow (k_x - 2 * j)) ^ d_x * (2 : ZMod (3 ^ (k_x - 2 * j))) ^ d_x) *
            (sgnU : ZMod (3 ^ (k_x - 2 * j))) := by rw [hinv, one_mul]
      _ = (halfMod3Pow (k_x - 2 * j)) ^ d_x *
            ((2 : ZMod (3 ^ (k_x - 2 * j))) ^ d_x * (sgnU : ZMod (3 ^ (k_x - 2 * j)))) := mul_assoc _ _ _
      _ = (halfMod3Pow (k_x - 2 * j)) ^ d_x *
            projMod3Pow n (k_x - 2 * j) hk_sub_le (ζ * (halfMod3Pow n) ^ l_x) := by rw [hmul_z, hrz]
      _ = projMod3Pow n (k_x - 2 * j) hk_sub_le (ζ * (halfMod3Pow n) ^ (l_x + d_x)) := by
            rw [map_mul (projMod3Pow n (k_x - 2 * j) hk_sub_le) ζ, map_pow, hhalf,
              map_mul (projMod3Pow n (k_x - 2 * j) hk_sub_le) ζ, map_pow, hhalf, pow_add]; ring
  have hsgn_abs_nat : sgnU.natAbs = oddPartAtC c n k_x l_x ξ := by
    change (if 0 ≤ r then (oddPartAtC c n k_x l_x ξ : ℤ)
      else -(oddPartAtC c n k_x l_x ξ : ℤ)).natAbs = _
    split_ifs <;> simp
  have hsgn_lt : |sgnU| < (3 : ℤ) ^ (k_x - 2 * j - 12) := by
    have hr_lt : |r| < (3 : ℤ) ^ (k_x - 12) := (isBlackC_iff_symRepAtC c ξ).mp hb |>.2.2
    have hmul_abs : (2 : ℤ) ^ d_x * |sgnU| = |r| := by
      have h := congrArg abs hsgn_mul
      rwa [abs_mul, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) d_x)] at h
    have h3_lt_2 : (3 : ℤ) ^ (2 * j) ≤ (2 : ℤ) ^ d_x := by
      have h16 : 8 * (2 * j) ≤ 5 * d_x := by omega
      exact_mod_cast three_pow_le_two_pow_of_eight_le h16
    have hsplit : (3 : ℤ) ^ (k_x - 12) = (3 : ℤ) ^ (2 * j) * (3 : ℤ) ^ (k_x - 2 * j - 12) := by
      rw [← pow_add, show 2 * j + (k_x - 2 * j - 12) = k_x - 12 by omega]
    rw [hsplit] at hr_lt
    have hpos3 : (0 : ℤ) < (3 : ℤ) ^ (2 * j) := by positivity
    nlinarith [abs_nonneg sgnU]
  have h2small : 2 * |sgnU| < (3 ^ (k_x - 2 * j) : ℤ) := by
    have hsplit : (3 : ℤ) ^ (k_x - 2 * j) = 3 ^ 12 * (3 : ℤ) ^ (k_x - 2 * j - 12) := by
      rw [← pow_add, show 12 + (k_x - 2 * j - 12) = k_x - 2 * j by omega]
    nlinarith [pow_pos (by norm_num : (0 : ℤ) < 3) (k_x - 2 * j - 12)]
  have hsym_eq : symRepAtC c n (k_x - 2 * j) l_wall ξ = sgnU := by
    simp only [symRepAtC, hk_sub_le, ↓reduceDIte, show ξ * (c : ZMod (3 ^ n)) = ζ from rfl]
    rw [← hz_eq]
    exact symRep_eq_of_abs_lt (3 ^ (k_x - 2 * j)) sgnU h2small
  exact ⟨hsym_eq, by rw [hsym_eq, hsgn_abs_nat]; exact hu_odd, by rw [hsym_eq]; exact hsgn_lt⟩


/-- Exact `2 ^ t` shift congruence on `symRepAtC`. -/
theorem two_pow_shift_symRepAtC_zmod (c : ℤ) {n k l t : ℕ} (hk : k ≤ n) (ξ : ZMod (3 ^ n)) :
    (2 : ZMod (3 ^ k)) ^ t * (symRepAtC c n k (l + t) ξ : ZMod (3 ^ k)) =
      (symRepAtC c n k l ξ : ZMod (3 ^ k)) := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩
  simp only [symRepAtC, hk, ↓reduceDIte, symRep_zmod]
  have hhalf := projMod3Pow_halfMod3Pow n k hk
  have hinv : (2 : ZMod (3 ^ k)) ^ t * (halfMod3Pow k) ^ t = 1 := by
    rw [← mul_pow, two_mul_halfMod3Pow, one_pow]
  rw [pow_add, ← mul_assoc, map_mul, map_pow, hhalf]
  calc (2 : ZMod (3 ^ k)) ^ t *
          (projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ l) * (halfMod3Pow k) ^ t)
      = ((2 : ZMod (3 ^ k)) ^ t * (halfMod3Pow k) ^ t) *
          projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ l) := by ring
    _ = projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ l) := by rw [hinv, one_mul]

/-- Vertical concentration after a shared odd-`c` canonical wall (`k₂ - k₁ < T`). -/
theorem vertical_concentration_after_wall_c {c : ℤ} {n k₁ k₂ l_wall t₁ t₂ T S H : ℕ}
    (hc : c % 3 ≠ 0) (hk₁15 : 15 ≤ k₁) (hk₁₂ : k₁ ≤ k₂) (hk₂n : k₂ ≤ n) (hH : k₂ - k₁ ≤ H)
    (ht₁T : t₁ ≤ T) (ht₂T : t₂ ≤ T) (hS_cond : T + 2 * H ≤ S)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val)
    (hb₁ : isBlackC c n k₁ (l_wall + t₁) ξ) (hb₂ : isBlackC c n k₂ (l_wall + t₂) ξ)
    (hS₁ : S ≤ pointVal2C c n k₁ (l_wall + t₁) ξ) (hS₂ : S ≤ pointVal2C c n k₂ (l_wall + t₂) ξ)
    (ht₁1 : 1 ≤ t₁) (hu_odd : (symRepAtC c n k₁ l_wall ξ).natAbs % 2 = 1)
    (hu_eq : symRepAtC c n k₁ l_wall ξ = symRepAtC c n k₂ l_wall ξ)
    (hu_bd : |symRepAtC c n k₁ l_wall ξ| < (3 : ℤ) ^ (k₁ - 12)) :
    k₂ - k₁ < T := by
  have : NeZero (3 ^ k₁) := ⟨pow_ne_zero k₁ (by norm_num)⟩
  have : NeZero (3 ^ k₂) := ⟨pow_ne_zero k₂ (by norm_num)⟩
  set u := symRepAtC c n k₁ l_wall ξ
  set r₁ := symRepAtC c n k₁ (l_wall + t₁) ξ
  set r₂ := symRepAtC c n k₂ (l_wall + t₂) ξ
  have hk₁n : k₁ ≤ n := le_trans hk₁₂ hk₂n
  have hmod1 := two_pow_shift_symRepAtC_zmod c hk₁n ξ (l := l_wall) (t := t₁)
  have hmod2 := two_pow_shift_symRepAtC_zmod c hk₂n ξ (l := l_wall) (t := t₂)
  rw [← hu_eq] at hmod2
  have hdvd1 : (3 : ℤ) ^ k₁ ∣ (2 : ℤ) ^ t₁ * r₁ - u := by
    have hz : (((2 : ℤ) ^ t₁ * r₁ - u : ℤ) : ZMod (3 ^ k₁)) = 0 := by
      push_cast; exact sub_eq_zero.mpr hmod1
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ((2 : ℤ) ^ t₁ * r₁ - u) (3 ^ k₁)).mp hz
  have hdvd2 : (3 : ℤ) ^ k₂ ∣ (2 : ℤ) ^ t₂ * r₂ - u := by
    have hz : (((2 : ℤ) ^ t₂ * r₂ - u : ℤ) : ZMod (3 ^ k₂)) = 0 := by
      push_cast; exact sub_eq_zero.mpr hmod2
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ((2 : ℤ) ^ t₂ * r₂ - u) (3 ^ k₂)).mp hz
  have h2S_dvd : ∀ {k l : ℕ}, 1 ≤ k → k ≤ n → S ≤ pointVal2C c n k l ξ →
      (2 : ℤ) ^ S ∣ symRepAtC c n k l ξ := by
    intro k l hk1 hkn hSk
    have hr_ne : symRepAtC c n k l ξ ≠ 0 := by
      simp only [symRepAtC, hkn, ↓reduceDIte]; exact symRep_unit_ne_zero_c hk1 hkn hc hξ
    have hf := two_pow_v2_mul_oddPartNat (Int.natAbs_pos.mpr hr_ne)
    exact Int.natCast_dvd.mpr ⟨2 ^ (pointVal2C c n k l ξ - S) * oddPartAtC c n k l ξ, by
      calc (symRepAtC c n k l ξ).natAbs
          = 2 ^ pointVal2C c n k l ξ * oddPartAtC c n k l ξ := hf.symm
        _ = 2 ^ (S + (pointVal2C c n k l ξ - S)) * oddPartAtC c n k l ξ := by
            rw [Nat.add_sub_cancel' hSk]
        _ = 2 ^ S * (2 ^ (pointVal2C c n k l ξ - S) * oddPartAtC c n k l ξ) := by
            rw [pow_add]; ring⟩
  have hdvd3_diff : (3 : ℤ) ^ k₁ ∣ (2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂ := by
    have hsub := dvd_sub hdvd1 (dvd_trans (pow_dvd_pow (3 : ℤ) hk₁₂) hdvd2)
    rwa [show ((2 : ℤ) ^ t₁ * r₁ - u) - ((2 : ℤ) ^ t₂ * r₂ - u) =
      (2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂ by ring] at hsub
  have hdvd2_diff : (2 : ℤ) ^ S ∣ (2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂ :=
    dvd_sub (dvd_mul_of_dvd_right (h2S_dvd (by omega) hk₁n hS₁) _)
      (dvd_mul_of_dvd_right (h2S_dvd (by omega) hk₂n hS₂) _)
  have hdvd_prod : (2 : ℤ) ^ S * (3 : ℤ) ^ k₁ ∣ (2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂ :=
    ((by decide : IsCoprime (2 : ℤ) 3).pow).mul_dvd hdvd2_diff hdvd3_diff
  have hr1_bd := (isBlackC_iff_symRepAtC c ξ).mp hb₁ |>.2.2
  have hr2_bd := (isBlackC_iff_symRepAtC c ξ).mp hb₂ |>.2.2
  have h3_12 : (2 : ℤ) * (3 : ℤ) ^ (k₁ - 12) < (3 : ℤ) ^ k₁ := by
    rw [show (3 : ℤ) ^ k₁ = (3 : ℤ) ^ 12 * (3 : ℤ) ^ (k₁ - 12) by
      rw [← pow_add, show 12 + (k₁ - 12) = k₁ by omega]]
    nlinarith [pow_pos (by norm_num : (0 : ℤ) < 3) (k₁ - 12), show (2 : ℤ) < (3 : ℤ) ^ 12 by norm_num]
  have hdiff_lt : |(2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂| < (2 : ℤ) ^ S * (3 : ℤ) ^ k₁ := by
    have h1 : |(2 : ℤ) ^ t₁ * r₁| ≤ (2 : ℤ) ^ T * |r₁| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht₁T) (abs_nonneg _)
    have h2 : |(2 : ℤ) ^ t₂ * r₂| ≤ (2 : ℤ) ^ T * |r₂| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht₂T) (abs_nonneg _)
    have h3_le : (3 : ℤ) ^ (k₂ - 12) ≤ (2 : ℤ) ^ (2 * H) * (3 : ℤ) ^ (k₁ - 12) := by
      rw [show k₂ - 12 = (k₂ - k₁) + (k₁ - 12) by omega, pow_add]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (3 : ℤ) ^ (k₂ - k₁) ≤ (4 : ℤ) ^ (k₂ - k₁) := pow_le_pow_left₀ (by positivity) (by norm_num) _
        _ = (2 : ℤ) ^ (2 * (k₂ - k₁)) := by rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
        _ ≤ (2 : ℤ) ^ (2 * H) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow_2H : (2 : ℤ) ^ T * (1 + (2 : ℤ) ^ (2 * H)) ≤ 2 * (2 : ℤ) ^ S := by
      have h1_le : (1 : ℤ) ≤ (2 : ℤ) ^ (2 * H) := one_le_pow₀ (by norm_num)
      calc (2 : ℤ) ^ T * (1 + (2 : ℤ) ^ (2 * H))
          ≤ (2 : ℤ) ^ T * (2 * (2 : ℤ) ^ (2 * H)) := by nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) T]
        _ = 2 * (2 : ℤ) ^ (T + 2 * H) := by rw [pow_add]; ring
        _ ≤ 2 * (2 : ℤ) ^ S := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hS_cond) (by norm_num)
    have hsum_lt : |(2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂| <
        (2 : ℤ) ^ T * (1 + (2 : ℤ) ^ (2 * H)) * (3 : ℤ) ^ (k₁ - 12) := by
      nlinarith [abs_sub ((2 : ℤ) ^ t₁ * r₁) ((2 : ℤ) ^ t₂ * r₂), pow_pos (by norm_num : (0 : ℤ) < 2) T]
    calc |(2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂|
        < (2 : ℤ) ^ T * (1 + (2 : ℤ) ^ (2 * H)) * (3 : ℤ) ^ (k₁ - 12) := hsum_lt
      _ ≤ (2 * (2 : ℤ) ^ S) * (3 : ℤ) ^ (k₁ - 12) := mul_le_mul_of_nonneg_right hpow_2H (by positivity)
      _ = (2 : ℤ) ^ S * (2 * (3 : ℤ) ^ (k₁ - 12)) := by ring
      _ < (2 : ℤ) ^ S * (3 : ℤ) ^ k₁ := mul_lt_mul_of_pos_left h3_12 (by positivity)
  have heq_sides : (2 : ℤ) ^ t₁ * r₁ = (2 : ℤ) ^ t₂ * r₂ := by
    refine sub_eq_zero.mp ?_
    by_contra hne
    have hdvd_abs : (2 : ℤ) ^ S * (3 : ℤ) ^ k₁ ∣ |(2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂| := by
      rcases abs_choice ((2 : ℤ) ^ t₁ * r₁ - (2 : ℤ) ^ t₂ * r₂) with hpos | hneg
      · exact hpos.symm ▸ hdvd_prod
      · exact hneg.symm ▸ hdvd_prod.neg_right
    have := Int.le_of_dvd (abs_pos.mpr hne) hdvd_abs
    omega
  obtain ⟨a₁, ha₁⟩ := hdvd1
  obtain ⟨a₂, ha₂⟩ := hdvd2
  have ha12 : a₁ = a₂ * (3 : ℤ) ^ (k₂ - k₁) := by
    have hk_eq : (3 : ℤ) ^ k₂ = (3 : ℤ) ^ k₁ * (3 : ℤ) ^ (k₂ - k₁) := by
      rw [← pow_add, Nat.add_sub_cancel' hk₁₂]
    refine mul_left_cancel₀ (by positivity : (3 : ℤ) ^ k₁ ≠ 0) ?_
    calc (3 : ℤ) ^ k₁ * a₁ = (2 : ℤ) ^ t₁ * r₁ - u := ha₁.symm
      _ = (2 : ℤ) ^ t₂ * r₂ - u := by rw [heq_sides]
      _ = (3 : ℤ) ^ k₂ * a₂ := ha₂
      _ = (3 : ℤ) ^ k₁ * (a₂ * (3 : ℤ) ^ (k₂ - k₁)) := by rw [hk_eq]; ring
  have ha1_ne : a₁ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at ha₁
    have heven : ((2 : ℤ) ^ t₁ * r₁).natAbs % 2 = 0 := by
      obtain ⟨q, hq⟩ := dvd_mul_of_dvd_left (dvd_pow_self (2 : ℤ) (by omega : t₁ ≠ 0)) r₁
      have : ((2 : ℤ) ^ t₁ * r₁).natAbs = 2 * q.natAbs := by rw [hq, Int.natAbs_mul]; norm_num
      omega
    have hu_eq' : u = (2 : ℤ) ^ t₁ * r₁ := by linarith
    rw [hu_eq'] at hu_odd; omega
  have h3_le_a1 : (3 : ℤ) ^ (k₂ - k₁) ≤ |a₁| := by
    have ha2_ne : a₂ ≠ 0 := fun h0 => ha1_ne (by rw [ha12, h0, zero_mul])
    rw [ha12, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (k₂ - k₁))]
    nlinarith [Int.one_le_abs ha2_ne, pow_pos (by norm_num : (0 : ℤ) < 3) (k₂ - k₁)]
  have ha1_lt : |a₁| < (2 : ℤ) ^ T := by
    have hmul_eq : (3 : ℤ) ^ k₁ * |a₁| = |(2 : ℤ) ^ t₁ * r₁ - u| := by
      have h := congrArg abs ha₁
      rw [abs_mul, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℤ) ≤ 3) k₁)] at h
      exact h.symm
    have h1 : |(2 : ℤ) ^ t₁ * r₁| ≤ (2 : ℤ) ^ T * |r₁| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht₁T) (abs_nonneg _)
    have h2 : (2 : ℤ) ^ T + 1 ≤ 2 * (2 : ℤ) ^ T := by linarith [one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2) (n := T)]
    have hbound : (3 : ℤ) ^ k₁ * |a₁| < (3 : ℤ) ^ k₁ * (2 : ℤ) ^ T := by
      calc (3 : ℤ) ^ k₁ * |a₁| ≤ |(2 : ℤ) ^ t₁ * r₁| + |u| := hmul_eq ▸ abs_sub _ _
        _ < ((2 : ℤ) ^ T + 1) * (3 : ℤ) ^ (k₁ - 12) := by
            nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) T]
        _ ≤ (2 * (2 : ℤ) ^ T) * (3 : ℤ) ^ (k₁ - 12) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (2 : ℤ) * (3 : ℤ) ^ (k₁ - 12) * (2 : ℤ) ^ T := by ring
        _ < (3 : ℤ) ^ k₁ * (2 : ℤ) ^ T := mul_lt_mul_of_pos_right h3_12 (by positivity)
    exact lt_of_mul_lt_mul_left hbound (by positivity)
  by_contra hnot
  have hge : (3 : ℤ) ^ T ≤ (3 : ℤ) ^ (k₂ - k₁) := pow_le_pow_right₀ (by norm_num) (Nat.le_of_not_lt hnot)
  have h23 : (2 : ℤ) ^ T ≤ (3 : ℤ) ^ T := pow_le_pow_left₀ (by norm_num) (by norm_num) T
  omega

end

end PostTaoBridge.OddCSection7WallCoordinatesBase

/- APAF Bioinformatics | OddCSection7WallCoordinatesBase.lean | Approved | 2026-12-26 -/
