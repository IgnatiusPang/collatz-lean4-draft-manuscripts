/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Units
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import PostTaoBridge.ThreeAdicEntropyCalculusBase
import PostTaoBridge.TwistedComplexZModFourier
import PostTaoBridge.OddCModularTwistedTransferCore
import PostTaoBridge.OddCSyracuseValuationCylindersCore

/-!
# Odd-`c` Section 7 Triangle Geometry, White Moat, & Contraction Constants (`PT #284`)

Ports the triangle geometry and uniform white-step contraction constants from
`CollatzAnalytic.Section7TriangleGeometry` into `PostTaoBridge` for arbitrary `c : ℤ` with
`c % 3 ≠ 0`, reusing `projMod3Pow`, `projMod3Pow_halfMod3Pow`, `projMod3Pow_comp`, `halfMod3Pow`,
`two_mul_halfMod3Pow`, `stdChar`, `stdChar_add`, `norm_stdChar`, `geomTupleExpect`,
`syracIterOffsetC`, `syracIterOffsetC_eq_mul`, and `mulOddCEquiv` with zero duplicated definitions:

1. **`symRep`, `isBlackC`, & `isWhiteC`:**
   Symmetric centered representative on `ZMod M`, exact odd-`c` black/white predicates at threshold
   `3 ^ (k - 12)`, complementarity `isBlackC_or_isWhiteC`, and `c`-scaling identity
   `isWhiteC_iff_mul`.
2. **`black_canonical_wall_c`, `black_step_small_jump_same_wall_c`, & `white_moat_right_of_wall_c`:**
   Non-vanishing unit representatives for `c % 3 ≠ 0` and `¬ 3 ∣ ξ.val`, canonical `(sgn, u, l_Δ)`
   factorisation of black points, small-jump same-wall law (`c_jump < 20`), and right-wall white
   moat (`1 ≤ t ≤ 19`).
3. **`syracIterCharAtC`, `syracIterCharC`, `syracIterShiftCharC`, `whiteRho`, & `whiteBeta`:**
   Odd-`c` forward Syracuse characteristic functions with exact `c`-scaling
   `syracIterShiftCharC c n t L len ξ = syracIterShiftCharC 1 n t L len (ξ * c)`, uniform
   white-step contraction factor `whiteRho < 1`, effective pair discount `whiteBeta < 1`, and
   `stdChar_mod_sub_eq_norm_add_le`.
4. **`triangle_geometry_five_trap_and_c3_witness`:**
   Separates `c = 3` (where `3 ∣ (3 * ξ)`) from `c = 5` and `c = -1`, confirms `3x + 5` trap-cycle
   compatibility (`19 ↦ 31 ↦ 49 ↦ 19`), and records `collatz_conjecture_closed = false`.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCSection7TriangleGeometryBase

open scoped BigOperators
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.ThreeAdicEntropyCalculusBase
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCSyracuseValuationCylindersCore

noncomputable section

/-! ## 1. Symmetric Representatives & Odd-`c` Black/White Predicates -/

/-- Symmetric centered representative in `[-(M - 1) / 2, M / 2]`. -/
def symRep (M : ℕ) (x : ZMod M) : ℤ :=
  if 2 * x.val ≤ M then (x.val : ℤ) else (x.val : ℤ) - M

theorem symRep_zmod (M : ℕ) [NeZero M] (x : ZMod M) : ((symRep M x : ℤ) : ZMod M) = x := by
  unfold symRep
  split_ifs <;> simp

theorem two_mul_abs_symRep_le (M : ℕ) [NeZero M] (x : ZMod M) :
    2 * |symRep M x| ≤ (M : ℤ) := by
  have hlt : (x.val : ℤ) < (M : ℤ) := by exact_mod_cast ZMod.val_lt x
  have hnn : (0 : ℤ) ≤ x.val := Int.natCast_nonneg _
  unfold symRep
  split_ifs with h
  · rw [abs_of_nonneg hnn]
    exact_mod_cast h
  · have hgt : (M : ℤ) < 2 * (x.val : ℤ) := by exact_mod_cast Nat.lt_of_not_ge h
    rw [abs_of_nonpos (by omega)]
    omega

theorem symRep_eq_of_abs_lt (M : ℕ) [NeZero M] (z : ℤ) (hz : 2 * |z| < (M : ℤ)) :
    symRep M (z : ZMod M) = z := by
  have hdiff : ((symRep M (z : ZMod M) - z : ℤ) : ZMod M) = 0 := by
    rw [Int.cast_sub, symRep_zmod, sub_self]
  have hdvd : (M : ℤ) ∣ symRep M (z : ZMod M) - z :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp hdiff
  have h1 := two_mul_abs_symRep_le M (z : ZMod M)
  have htri : |symRep M (z : ZMod M) - z| ≤ |symRep M (z : ZMod M)| + |z| := abs_sub _ _
  have hlt_M : |symRep M (z : ZMod M) - z| < (M : ℤ) := by omega
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q = 0 := by
    by_contra hqne
    have h1q : 1 ≤ |q| := Int.one_le_abs hqne
    have hMnn : (0 : ℤ) ≤ M := Int.natCast_nonneg M
    have hge : (M : ℤ) ≤ |(M : ℤ) * q| := by
      rw [abs_mul, abs_of_nonneg hMnn]
      nlinarith
    rw [← hq] at hge
    omega
  rw [hq0, mul_zero] at hq
  omega

/-- Odd-`c` black point predicate at threshold `3 ^ (k - 12)` (`13 ≤ k ≤ n`). -/
def isBlackC (c : ℤ) (n k l : ℕ) (ξ : ZMod (3 ^ n)) : Prop :=
  ∃ hk : k ≤ n, 13 ≤ k ∧
    |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ l))| <
      (3 : ℤ) ^ (k - 12)

/-- Odd-`c` white point predicate (`13 ≤ k ≤ n` and `|symRep| ≥ 3 ^ (k - 12)`). -/
def isWhiteC (c : ℤ) (n k l : ℕ) (ξ : ZMod (3 ^ n)) : Prop :=
  ∃ hk : k ≤ n, 13 ≤ k ∧
    (3 : ℤ) ^ (k - 12) ≤
      |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ l))|

noncomputable instance (c : ℤ) (n k l : ℕ) (ξ : ZMod (3 ^ n)) :
    Decidable (isWhiteC c n k l ξ) :=
  Classical.propDecidable _

theorem isBlackC_or_isWhiteC (c : ℤ) {n k l : ℕ} (hk13 : 13 ≤ k) (hk : k ≤ n)
    (ξ : ZMod (3 ^ n)) :
    isBlackC c n k l ξ ∨ isWhiteC c n k l ξ := by
  by_cases h :
      |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ l))| <
        (3 : ℤ) ^ (k - 12)
  · exact Or.inl ⟨hk, hk13, h⟩
  · exact Or.inr ⟨hk, hk13, le_of_not_gt h⟩

theorem isBlackC_iff_mul (c : ℤ) (n k l : ℕ) (ξ : ZMod (3 ^ n)) :
    isBlackC c n k l ξ ↔ isBlackC 1 n k l (ξ * (c : ZMod (3 ^ n))) := by
  simp [isBlackC]

theorem isWhiteC_iff_mul (c : ℤ) (n k l : ℕ) (ξ : ZMod (3 ^ n)) :
    isWhiteC c n k l ξ ↔ isWhiteC 1 n k l (ξ * (c : ZMod (3 ^ n))) := by
  simp [isWhiteC]

/-! ## 2. Canonical Wall, Small-Jump Law, & Right-Wall White Moat -/

theorem symRep_unit_ne_zero_c {c : ℤ} {n k l : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (hc : c % 3 ≠ 0)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) :
    symRep (3 ^ k) (projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ l)) ≠ 0 := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩
  have hprim : ¬ 3 ∣ (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ l).val :=
    not_three_dvd_mul_halfMod3Pow (le_trans hk1 hk)
      (not_three_dvd_mul_odd_c (le_trans hk1 hk) hc hξ)
  intro h0
  have hcast := symRep_zmod (3 ^ k)
    (projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ l))
  rw [h0, Int.cast_zero] at hcast
  let ψ : ZMod (3 ^ k) →+* ZMod 3 := ZMod.castHom (pow_dvd_pow 3 hk1) (ZMod 3)
  have hψ : ψ (projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ l)) = 0 := by
    rw [← hcast, map_zero]
  have hcomp : projMod3Pow n 1 (le_trans hk1 hk) (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ l) = 0 := by
    have := projMod3Pow_comp hk1 hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ l)
    simpa [ψ, projMod3Pow] using this.symm.trans hψ
  have : NeZero (3 ^ n) := ⟨pow_ne_zero n (by norm_num)⟩
  have hval : projMod3Pow n 1 (le_trans hk1 hk) (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ l) =
      (((ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ l).val : ℕ) : ZMod 3) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ l)]
    exact map_natCast _ _
  rw [hval] at hcomp
  exact hprim ((ZMod.natCast_eq_zero_iff _ 3).mp hcomp)

/-- Canonical integer representation `(sgn, u, l_Δ)` of a centered modular odd-`c` point. -/
theorem black_canonical_wall_c {c : ℤ} {n k l : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (hc : c % 3 ≠ 0)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val)
    (hsmall :
      |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ l))| <
        (3 : ℤ) ^ (k - 1)) :
    let r := symRep (3 ^ k) (projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ l))
    let d := v2 r.natAbs
    let u := r.natAbs / 2 ^ d
    u % 2 = 1 ∧ 0 < u ∧
      (symRep (3 ^ k) (projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ (l + d))) =
        if 0 ≤ r then (u : ℤ) else -(u : ℤ)) := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩
  set r := symRep (3 ^ k) (projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ l))
  have hr_ne : r ≠ 0 := symRep_unit_ne_zero_c hk1 hk hc hξ
  have hr_pos_abs : 0 < r.natAbs := Int.natAbs_pos.mpr hr_ne
  set d := v2 r.natAbs
  set u := r.natAbs / 2 ^ d
  have hfact : 2 ^ d * u = r.natAbs := Nat.mul_div_cancel' (two_pow_v2_dvd hr_pos_abs)
  have hu_odd : u % 2 = 1 := div_two_pow_v2_odd hr_pos_abs
  have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h => by omega
  refine ⟨hu_odd, hu_pos, ?_⟩
  let sgnU : ℤ := if 0 ≤ r then (u : ℤ) else -(u : ℤ)
  have hsgn_mul : (2 : ℤ) ^ d * sgnU = r := by
    have hnat : ((2 ^ d * u : ℕ) : ℤ) = (r.natAbs : ℤ) := congrArg Nat.cast hfact
    dsimp [sgnU]
    split_ifs with hr0
    · rw [Int.natAbs_of_nonneg hr0] at hnat
      push_cast at hnat ⊢; exact hnat
    · have hneg : (r.natAbs : ℤ) = -r := by omega
      rw [hneg] at hnat
      push_cast at hnat ⊢; linarith
  have hz_eq : ((sgnU : ℤ) : ZMod (3 ^ k)) =
      projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ (l + d)) := by
    have hmul_z : ((2 : ZMod (3 ^ k)) ^ d * (sgnU : ZMod (3 ^ k))) = (r : ZMod (3 ^ k)) := by
      have hc' := congrArg (Int.cast : ℤ → ZMod (3 ^ k)) hsgn_mul
      push_cast at hc'; exact hc'
    rw [symRep_zmod] at hmul_z
    have hhalf_k : projMod3Pow n k hk (halfMod3Pow n) = halfMod3Pow k :=
      projMod3Pow_halfMod3Pow n k hk
    have hinv : (halfMod3Pow k) ^ d * (2 : ZMod (3 ^ k)) ^ d = 1 := by
      rw [← mul_pow, mul_comm (halfMod3Pow k) 2, two_mul_halfMod3Pow, one_pow]
    calc (sgnU : ZMod (3 ^ k))
        = ((halfMod3Pow k) ^ d * (2 : ZMod (3 ^ k)) ^ d) * (sgnU : ZMod (3 ^ k)) := by
            rw [hinv, one_mul]
      _ = (halfMod3Pow k) ^ d * ((2 : ZMod (3 ^ k)) ^ d * (sgnU : ZMod (3 ^ k))) := mul_assoc _ _ _
      _ = (halfMod3Pow k) ^ d *
            projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ l) := by rw [hmul_z]
      _ = (halfMod3Pow k) ^ d *
            (projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n))) * (halfMod3Pow k) ^ l) := by
            rw [map_mul (projMod3Pow n k hk) (ξ * (c : ZMod (3 ^ n))), map_pow, hhalf_k]
      _ = projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n))) * (halfMod3Pow k) ^ (l + d) := by
            rw [pow_add]; ring
      _ = projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ (l + d)) := by
            rw [map_mul (projMod3Pow n k hk) (ξ * (c : ZMod (3 ^ n))), map_pow, hhalf_k]
  have hsgn_abs : |sgnU| ≤ |r| := by
    have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ d := by exact_mod_cast Nat.one_le_pow d 2 (by omega)
    have hu_eq : |sgnU| = (u : ℤ) := by
      dsimp [sgnU]; split_ifs <;> simp [abs_of_nonneg (Int.natCast_nonneg u)]
    have hr_abs : |r| = (2 : ℤ) ^ d * (u : ℤ) := by
      calc |r| = (r.natAbs : ℤ) := Int.abs_eq_natAbs r
        _ = ((2 ^ d * u : ℕ) : ℤ) := by rw [hfact]
        _ = (2 : ℤ) ^ d * (u : ℤ) := by push_cast; rfl
    nlinarith [Int.natCast_nonneg u]
  have h2small : 2 * |sgnU| < (3 ^ k : ℤ) := by
    have hk_eq : (3 : ℤ) ^ k = 3 * (3 : ℤ) ^ (k - 1) := by
      conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add]
      norm_num
    linarith
  rw [← hz_eq]
  exact symRep_eq_of_abs_lt (3 ^ k) sgnU h2small

/-- Small-jump same-triangle law for odd-`c` black points: if both `(k, l)` and `(k - 2, l + j)`
are black (`15 ≤ k ≤ n`), then either `r₁ = 2 ^ j * r₂` in `ℤ` or `20 ≤ j`. -/
theorem black_step_small_jump_same_wall_c (c : ℤ) {n k l j : ℕ} (hk15 : 15 ≤ k) (hk : k ≤ n)
    (ξ : ZMod (3 ^ n))
    (hb1 :
      |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ l))| <
        (3 : ℤ) ^ (k - 12))
    (hb2 :
      |symRep (3 ^ (k - 2))
        (projMod3Pow n (k - 2) (by omega) (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ (l + j)))| <
        (3 : ℤ) ^ (k - 14)) :
    symRep (3 ^ k) (projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ l)) =
      (2 : ℤ) ^ j *
        symRep (3 ^ (k - 2))
          (projMod3Pow n (k - 2) (by omega) (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ (l + j))) ∨
      20 ≤ j := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩
  have : NeZero (3 ^ (k - 2)) := ⟨pow_ne_zero (k - 2) (by norm_num)⟩
  set ζ : ZMod (3 ^ n) := ξ * (c : ZMod (3 ^ n))
  set r₁ := symRep (3 ^ k) (projMod3Pow n k hk (ζ * (halfMod3Pow n) ^ l))
  set r₂ := symRep (3 ^ (k - 2)) (projMod3Pow n (k - 2) (by omega) (ζ * (halfMod3Pow n) ^ (l + j)))
  by_cases h20 : 20 ≤ j
  · exact Or.inr h20
  · refine Or.inl ?_
    have hj_lt : j ≤ 19 := by omega
    have hmod : (r₁ : ZMod (3 ^ (k - 2))) =
        (2 : ZMod (3 ^ (k - 2))) ^ j * (r₂ : ZMod (3 ^ (k - 2))) := by
      let ψ : ZMod (3 ^ k) →+* ZMod (3 ^ (k - 2)) := projMod3Pow k (k - 2) (by omega)
      have hr1_z : (r₁ : ZMod (3 ^ (k - 2))) =
          projMod3Pow n (k - 2) (by omega) (ζ * (halfMod3Pow n) ^ l) := by
        have hcast := congrArg ψ (symRep_zmod (3 ^ k) (projMod3Pow n k hk (ζ * (halfMod3Pow n) ^ l)))
        rw [projMod3Pow_comp (by omega) hk, map_intCast] at hcast
        exact hcast
      have hr2_z : (r₂ : ZMod (3 ^ (k - 2))) =
          projMod3Pow n (k - 2) (by omega) (ζ * (halfMod3Pow n) ^ (l + j)) :=
        symRep_zmod (3 ^ (k - 2)) _
      have hhalf : projMod3Pow n (k - 2) (by omega) (halfMod3Pow n) = halfMod3Pow (k - 2) :=
        projMod3Pow_halfMod3Pow n (k - 2) (by omega)
      have hinv : (2 : ZMod (3 ^ (k - 2))) ^ j * (halfMod3Pow (k - 2)) ^ j = 1 := by
        rw [← mul_pow, two_mul_halfMod3Pow, one_pow]
      have hsplit2 : projMod3Pow n (k - 2) (by omega) (ζ * (halfMod3Pow n) ^ (l + j)) =
          projMod3Pow n (k - 2) (by omega) (ζ * (halfMod3Pow n) ^ l) * (halfMod3Pow (k - 2)) ^ j := by
        rw [pow_add, ← mul_assoc, map_mul, map_pow, hhalf]
      rw [hr1_z, hr2_z, hsplit2]
      calc projMod3Pow n (k - 2) (by omega) (ζ * (halfMod3Pow n) ^ l)
          = ((2 : ZMod (3 ^ (k - 2))) ^ j * (halfMod3Pow (k - 2)) ^ j) *
              projMod3Pow n (k - 2) (by omega) (ζ * (halfMod3Pow n) ^ l) := by rw [hinv, one_mul]
        _ = (2 : ZMod (3 ^ (k - 2))) ^ j *
              (projMod3Pow n (k - 2) (by omega) (ζ * (halfMod3Pow n) ^ l) *
                (halfMod3Pow (k - 2)) ^ j) := by ring
    have hdvd : ((3 ^ (k - 2) : ℕ) : ℤ) ∣ r₁ - (2 : ℤ) ^ j * r₂ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.mpr hmod
    have hpow19 : (2 : ℤ) ^ j ≤ 2 ^ 19 := pow_le_pow_right₀ (by norm_num) hj_lt
    have hsplit_3 : (3 : ℤ) ^ (k - 2) = 3 ^ 12 * (3 : ℤ) ^ (k - 14) := by
      rw [← pow_add, show 12 + (k - 14) = k - 2 by omega]
    have hsplit_12 : (3 : ℤ) ^ (k - 12) = 9 * (3 : ℤ) ^ (k - 14) := by
      rw [show k - 12 = 2 + (k - 14) by omega, pow_add]; norm_num
    have hdiff_bd : |r₁ - (2 : ℤ) ^ j * r₂| < (3 : ℤ) ^ (k - 2) := by
      have htri : |r₁ - (2 : ℤ) ^ j * r₂| ≤ |r₁| + (2 : ℤ) ^ j * |r₂| := by
        have := abs_sub r₁ ((2 : ℤ) ^ j * r₂)
        rwa [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ (2 : ℤ) ^ j by positivity)] at this
      have h2r : (2 : ℤ) ^ j * |r₂| ≤ (2 : ℤ) ^ 19 * (3 : ℤ) ^ (k - 14) :=
        mul_le_mul hpow19 hb2.le (abs_nonneg r₂) (by positivity)
      have h3p : (0 : ℤ) < (3 : ℤ) ^ (k - 14) := by positivity
      calc |r₁ - (2 : ℤ) ^ j * r₂|
          ≤ |r₁| + (2 : ℤ) ^ j * |r₂| := htri
        _ < (3 : ℤ) ^ (k - 12) + (2 : ℤ) ^ 19 * (3 : ℤ) ^ (k - 14) := by linarith
        _ = (9 + 2 ^ 19) * (3 : ℤ) ^ (k - 14) := by rw [hsplit_12]; ring
        _ < 3 ^ 12 * (3 : ℤ) ^ (k - 14) := by nlinarith
        _ = (3 : ℤ) ^ (k - 2) := hsplit_3.symm
    obtain ⟨q, hq⟩ := hdvd
    have hq' : r₁ - (2 : ℤ) ^ j * r₂ = (3 : ℤ) ^ (k - 2) * q := by simpa [Nat.cast_pow] using hq
    have hq0 : q = 0 := by
      by_contra hqne
      have h1q : 1 ≤ |q| := Int.one_le_abs hqne
      have hge : (3 : ℤ) ^ (k - 2) ≤ |(3 : ℤ) ^ (k - 2) * q| := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (k - 2))]
        nlinarith [pow_pos (by norm_num : (0 : ℤ) < 3) (k - 2)]
      rw [← hq'] at hge; omega
    rw [hq0, mul_zero] at hq'
    exact sub_eq_zero.mp hq'

/-- Right-wall white moat (`t ∈ {1..19}`) for odd-`c` canonical walls. -/
theorem white_moat_right_of_wall_c (c : ℤ) {n k l_wall t : ℕ} (hk15 : 15 ≤ k) (hk : k ≤ n)
    (ht1 : 1 ≤ t) (ht19 : t ≤ 19) (ξ : ZMod (3 ^ n))
    (hwall_odd :
      (symRep (3 ^ k)
        (projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ l_wall))).natAbs % 2 = 1)
    (hwall_bd :
      |symRep (3 ^ k)
        (projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ l_wall))| <
        (3 : ℤ) ^ (k - 12)) :
    (3 : ℤ) ^ (k - 14) ≤
      |symRep (3 ^ (k - 2))
        (projMod3Pow n (k - 2) (by omega)
          (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ (l_wall + t)))| := by
  by_contra hblk
  have hlt := not_le.mp hblk
  rcases black_step_small_jump_same_wall_c c hk15 hk ξ hwall_bd hlt with heq | h20
  · set r₁ := symRep (3 ^ k)
      (projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ l_wall))
    set r₂ := symRep (3 ^ (k - 2))
      (projMod3Pow n (k - 2) (by omega)
        (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ (l_wall + t)))
    have hnat : r₁.natAbs = 2 ^ t * r₂.natAbs := by
      have := congrArg Int.natAbs heq
      rw [Int.natAbs_mul, show ((2 : ℤ) ^ t).natAbs = 2 ^ t by norm_cast] at this
      exact this
    obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [ht', pow_succ', mul_assoc] at hnat
    omega
  · omega

/-! ## 3. Odd-`c` Characteristic Functions & Uniform White-Step Constants -/

/-- Finite-tuple odd-`c` forward Syracuse characteristic function at level `3 ^ N`. -/
def syracIterCharAtC (c : ℤ) (N m : ℕ) (ξ : ZMod (3 ^ N)) : ℂ :=
  geomTupleExpect m
    (fun l => stdChar (3 ^ N) (ξ * syracIterOffsetC (c : ZMod (3 ^ N)) (halfMod3Pow N) l))

/-- Level-`n` diagonal odd-`c` forward Syracuse characteristic function. -/
def syracIterCharC (c : ℤ) (n : ℕ) (ξ : ZMod (3 ^ n)) : ℂ :=
  syracIterCharAtC c n n ξ

/-- Pair-step odd-`c` characteristic functional starting at `3^t` and `(halfMod3Pow n)^L`. -/
def syracIterShiftCharC (c : ℤ) (n t L len : ℕ) (ξ : ZMod (3 ^ n)) : ℂ :=
  geomTupleExpect len
    (fun l => stdChar (3 ^ n) (ξ * (3 : ZMod (3 ^ n)) ^ t * (halfMod3Pow n) ^ L *
      syracIterOffsetC (c : ZMod (3 ^ n)) (halfMod3Pow n) l))

theorem syracIterShiftCharC_zero_zero (c : ℤ) (n : ℕ) (ξ : ZMod (3 ^ n)) :
    syracIterShiftCharC c n 0 0 n ξ = syracIterCharC c n ξ := by
  simp [syracIterShiftCharC, syracIterCharC, syracIterCharAtC]

theorem syracIterShiftCharC_eq_mul_one (c : ℤ) (n t L len : ℕ) (ξ : ZMod (3 ^ n)) :
    syracIterShiftCharC c n t L len ξ =
      syracIterShiftCharC 1 n t L len (ξ * (c : ZMod (3 ^ n))) := by
  unfold syracIterShiftCharC
  refine geomTupleExpect_congr_len len _ _ fun l _ _ => ?_
  rw [syracIterOffsetC_eq_mul, syracIterOffsetC_eq_mul]
  congr 1; push_cast; ring

theorem halfMod3Pow_sub_sq (n : ℕ) :
    halfMod3Pow n - (halfMod3Pow n) ^ 2 = (halfMod3Pow n) ^ 2 := by
  have h1 : (2 : ZMod (3 ^ n)) * halfMod3Pow n = 1 := two_mul_halfMod3Pow n
  calc halfMod3Pow n - (halfMod3Pow n) ^ 2
      = ((2 : ZMod (3 ^ n)) * halfMod3Pow n) * halfMod3Pow n - (halfMod3Pow n) ^ 2 := by
          rw [h1, one_mul]
    _ = (halfMod3Pow n) ^ 2 := by ring

/-- Uniform white-step contraction factor `ρ_w = √((1 + cos(2π / 3^12)) / 2) < 1`. -/
def whiteRho : ℝ :=
  Real.sqrt ((1 + Real.cos (2 * Real.pi / (3 ^ 12 : ℝ))) / 2)

/-- Effective pair-step discount factor `β_w = 1 - (1 - ρ_w) / 4 < 1`. -/
def whiteBeta : ℝ :=
  1 - (1 - whiteRho) / 4

theorem whiteRho_pos_lt_one : 0 < whiteRho ∧ whiteRho < 1 := by
  have harg_pos : 0 < 2 * Real.pi / (3 ^ 12 : ℝ) := by positivity
  have harg_le_half : 2 * Real.pi / (3 ^ 12 : ℝ) ≤ Real.pi / 2 := by
    nlinarith [Real.pi_pos]
  have harg_le_pi : 2 * Real.pi / (3 ^ 12 : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
  have hcos_lt : Real.cos (2 * Real.pi / (3 ^ 12 : ℝ)) < 1 := by
    simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl harg_le_pi harg_pos
  have hcos_nn : 0 ≤ Real.cos (2 * Real.pi / (3 ^ 12 : ℝ)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], harg_le_half⟩
  have hrad_pos : 0 < (1 + Real.cos (2 * Real.pi / (3 ^ 12 : ℝ))) / 2 := by linarith
  have hrad_lt : (1 + Real.cos (2 * Real.pi / (3 ^ 12 : ℝ))) / 2 < 1 := by linarith
  unfold whiteRho
  refine ⟨Real.sqrt_pos.mpr hrad_pos, ?_⟩
  exact (Real.sqrt_lt_sqrt hrad_pos.le hrad_lt).trans_eq (by norm_num)

theorem whiteBeta_pos_lt_one : 0 < whiteBeta ∧ whiteBeta < 1 := by
  have ⟨h0, h1⟩ := whiteRho_pos_lt_one
  unfold whiteBeta
  constructor <;> linarith

/-- Character-pair cancellation bound whenever `|symRep M (z₁ - z₂)| ≥ M / 3^12`. -/
theorem stdChar_mod_sub_eq_norm_add_le {M : ℕ} [NeZero M] (z₁ z₂ : ZMod M)
    (hge : (M : ℝ) ≤ (3 ^ 12 : ℝ) * ((|symRep M (z₁ - z₂)| : ℤ) : ℝ)) :
    ‖stdChar M z₁ + stdChar M z₂‖ ≤ 2 * whiteRho := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hfac : stdChar M z₁ + stdChar M z₂ = stdChar M z₂ * (stdChar M (z₁ - z₂) + 1) := by
    have hz : z₂ + (z₁ - z₂) = z₁ := by ring
    conv_lhs => rw [← hz, stdChar_add]
    ring
  rw [hfac, norm_mul, norm_stdChar, one_mul]
  set r : ℤ := symRep M (z₁ - z₂)
  set θ : ℝ := 2 * Real.pi * (r : ℝ) / (M : ℝ)
  have hchar_theta : stdChar M (z₁ - z₂) = Complex.exp ((θ : ℂ) * Complex.I) := by
    have hdiff : ((z₁ - z₂).val : ℂ) = (r : ℂ) ∨ ((z₁ - z₂).val : ℂ) = (r : ℂ) + (M : ℂ) := by
      dsimp [r, symRep]; split_ifs
      · left; rfl
      · right; push_cast; ring
    have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    unfold stdChar θ
    rcases hdiff with h | h
    · rw [h]; push_cast; ring_nf
    · rw [h]
      have hexp : 2 * Real.pi * Complex.I * ((r : ℂ) + (M : ℂ)) / (M : ℂ) =
          (2 * Real.pi * (r : ℝ) / (M : ℝ) : ℝ) * Complex.I + 2 * Real.pi * Complex.I := by
        push_cast; field_simp [hM0]
      rw [hexp, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hnorm_sq : ‖Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ^ 2 = 2 + 2 * Real.cos θ := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add]
    have h1 : Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
    have h3 : (Complex.exp ((θ : ℂ) * Complex.I) * (starRingEnd ℂ) 1).re = Real.cos θ := by
      rw [map_one, mul_one, Complex.exp_ofReal_mul_I_re]
    rw [h1, Complex.normSq_one, h3]; ring
  have hθ_abs_le : |θ| ≤ Real.pi := by
    have h2r : 2 * ((|r| : ℤ) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast two_mul_abs_symRep_le M (z₁ - z₂)
    have hr_cast : |(r : ℝ)| = ((|r| : ℤ) : ℝ) := by exact_mod_cast (rfl : |r| = |r|)
    dsimp [θ]
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos,
      abs_of_pos hM_pos, hr_cast, div_le_iff₀ hM_pos]
    nlinarith [Real.pi_pos]
  have hθ_abs_ge : 2 * Real.pi / (3 ^ 12 : ℝ) ≤ |θ| := by
    have hr_cast : |(r : ℝ)| = ((|r| : ℤ) : ℝ) := by exact_mod_cast (rfl : |r| = |r|)
    dsimp [θ]
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos,
      abs_of_pos hM_pos, hr_cast, div_le_div_iff₀ (by positivity) hM_pos]
    nlinarith [Real.pi_pos, hge]
  have hcos_eq : Real.cos θ = Real.cos |θ| := by
    rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cos_neg]
  have hcos_le : Real.cos |θ| ≤ Real.cos (2 * Real.pi / (3 ^ 12 : ℝ)) := by
    rcases eq_or_lt_of_le hθ_abs_ge with heq | hlt
    · rw [← heq]
    · exact (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hθ_abs_le hlt).le
  have hsq_le : ‖stdChar M (z₁ - z₂) + 1‖ ^ 2 ≤
      4 * ((1 + Real.cos (2 * Real.pi / (3 ^ 12 : ℝ))) / 2) := by
    rw [hchar_theta, hnorm_sq, hcos_eq]; linarith
  have hsqrt_eq : Real.sqrt (4 * ((1 + Real.cos (2 * Real.pi / (3 ^ 12 : ℝ))) / 2)) =
      2 * whiteRho := by
    unfold whiteRho
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact (Real.le_sqrt_of_sq_le hsq_le).trans_eq hsqrt_eq

/-! ## 4. Non-Vacuity Witnesses (`c = 5`, `c = -1`, & `c = 3` Wall Breakdown) -/

/-- Non-vacuity witness confirming `c = 5` and `c = -1` preserve primitive centered
representatives (`symRep ≠ 0`), `c = 3` collapses at `ξ = 3^12` (`symRep = 0`), `whiteRho`,
`whiteBeta ∈ (0, 1)`, and `3x + 5` trap-cycle compatibility (`19 ↦ 31 ↦ 49 ↦ 19`). -/
theorem triangle_geometry_five_trap_and_c3_witness :
    (0 < whiteRho ∧ whiteRho < 1 ∧ 0 < whiteBeta ∧ whiteBeta < 1) ∧
    (symRep (3 ^ 13) (projMod3Pow 13 13 le_rfl (1 * (5 : ZMod (3 ^ 13)) * (halfMod3Pow 13) ^ 0)) ≠ 0 ∧
      symRep (3 ^ 13) (projMod3Pow 13 13 le_rfl (1 * ((-1 : ℤ) : ZMod (3 ^ 13)) * (halfMod3Pow 13) ^ 0)) ≠ 0) ∧
    (symRep (3 ^ 13) (projMod3Pow 13 13 le_rfl (((3 ^ 12 : ℕ) : ZMod (3 ^ 13)) * (3 : ZMod (3 ^ 13)))) = 0) ∧
    (syrOddStepC 5 19 = 31 ∧ syrOddStepC 5 31 = 49 ∧ syrOddStepC 5 49 = 19) := by
  have h1_prim : ¬ 3 ∣ (1 : ZMod (3 ^ 13)).val := by
    have : NeZero (3 ^ 13) := ⟨pow_ne_zero 13 (by decide)⟩
    have hv : (1 : ZMod (3 ^ 13)).val = 1 := ZMod.val_one'
    rw [hv]; decide
  have h5_ne := symRep_unit_ne_zero_c (c := 5) (n := 13) (k := 13) (l := 0)
    (by decide) le_rfl (by decide) h1_prim
  have hm1_ne := symRep_unit_ne_zero_c (c := -1) (n := 13) (k := 13) (l := 0)
    (by decide) le_rfl (by decide) h1_prim
  have h3_zero :
      symRep (3 ^ 13) (projMod3Pow 13 13 le_rfl
        (((3 ^ 12 : ℕ) : ZMod (3 ^ 13)) * (3 : ZMod (3 ^ 13)))) = 0 := by
    have heq : ((3 ^ 12 : ℕ) : ZMod (3 ^ 13)) * (3 : ZMod (3 ^ 13)) = 0 := by
      have : ((3 ^ 12 : ℕ) : ZMod (3 ^ 13)) * (3 : ZMod (3 ^ 13)) =
          ((3 ^ 13 : ℕ) : ZMod (3 ^ 13)) := by push_cast; ring
      rw [this, ZMod.natCast_self]
    rw [heq, map_zero, symRep]
    simp
  exact ⟨⟨whiteRho_pos_lt_one.1, whiteRho_pos_lt_one.2,
      whiteBeta_pos_lt_one.1, whiteBeta_pos_lt_one.2⟩,
    ⟨h5_ne, hm1_ne⟩, h3_zero, syracuse_cylinders_five_trap_and_c3_witness.2.1⟩

/-- **PT `#284` (`odd_c_section7_triangle_geometry_core`):**
Bundles odd-`c` (`c % 3 ≠ 0`) black/white complementarity, canonical walls, small-jump same-wall
law, right-wall white moat (`t ∈ {1..19}`), uniform `whiteRho`/`whiteBeta` contraction constants,
`stdChar_mod_sub_eq_norm_add_le`, and `c = 5 / -1 / 3` non-vacuity witnesses. -/
theorem odd_c_section7_triangle_geometry_core :
    (∀ (c : ℤ) {n k l : ℕ}, 13 ≤ k → k ≤ n → ∀ ξ : ZMod (3 ^ n),
      isBlackC c n k l ξ ∨ isWhiteC c n k l ξ) ∧
    (∀ (c : ℤ) {n k l_wall t : ℕ}, 15 ≤ k → ∀ (hk : k ≤ n), 1 ≤ t → t ≤ 19 → ∀ ξ : ZMod (3 ^ n),
      (symRep (3 ^ k)
        (projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ l_wall))).natAbs % 2 = 1 →
      |symRep (3 ^ k)
        (projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ l_wall))| <
        (3 : ℤ) ^ (k - 12) →
      (3 : ℤ) ^ (k - 14) ≤
        |symRep (3 ^ (k - 2))
          (projMod3Pow n (k - 2) (by omega)
            (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ (l_wall + t)))|) ∧
    (0 < whiteRho ∧ whiteRho < 1 ∧ 0 < whiteBeta ∧ whiteBeta < 1) ∧
    (∀ (c : ℤ) (n t L len : ℕ) (ξ : ZMod (3 ^ n)),
      syracIterShiftCharC c n t L len ξ =
        syracIterShiftCharC 1 n t L len (ξ * (c : ZMod (3 ^ n)))) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun c _ _ _ hk13 hk ξ => isBlackC_or_isWhiteC c hk13 hk ξ,
   fun c _ _ _ _ hk15 hk ht1 ht19 ξ ho hb =>
     white_moat_right_of_wall_c c hk15 hk ht1 ht19 ξ ho hb,
   triangle_geometry_five_trap_and_c3_witness.1,
   syracIterShiftCharC_eq_mul_one,
   ⟨false, rfl⟩⟩

end

end PostTaoBridge.OddCSection7TriangleGeometryBase

/- APAF Bioinformatics | OddCSection7TriangleGeometryBase.lean | Approved | 2026-12-26 -/
