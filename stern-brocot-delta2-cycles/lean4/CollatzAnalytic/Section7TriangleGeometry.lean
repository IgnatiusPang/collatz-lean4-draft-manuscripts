/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzLean.SyracuseCore
import CollatzAnalytic.SyracuseCharCore
import CollatzAnalytic.SyracuseValuationCylinders

/-!
# `CollatzAnalytic.Section7TriangleGeometry`
-/

namespace CollatzAnalytic

open scoped BigOperators
open CollatzLean
noncomputable section

/-- Canonical projection `ZMod (3 ^ n) →+* ZMod (3 ^ k)` for `k ≤ n`. -/
def projMod3Pow (n k : ℕ) (h : k ≤ n) : ZMod (3 ^ n) →+* ZMod (3 ^ k) :=
  ZMod.castHom (pow_dvd_pow 3 h) (ZMod (3 ^ k))

theorem projMod3Pow_halfMod3Pow (n k : ℕ) (h : k ≤ n) :
    projMod3Pow n k h (halfMod3Pow n) = halfMod3Pow k := by
  let φ := projMod3Pow n k h
  have hmul : φ (2 * halfMod3Pow n) = φ 1 := congrArg φ (two_mul_halfMod3Pow n)
  rw [map_mul, map_ofNat, map_one] at hmul
  calc
    φ (halfMod3Pow n) = (halfMod3Pow k * 2) * φ (halfMod3Pow n) := by
      rw [mul_comm (halfMod3Pow k) 2, two_mul_halfMod3Pow, one_mul]
    _ = halfMod3Pow k * (2 * φ (halfMod3Pow n)) := mul_assoc _ _ _
    _ = halfMod3Pow k := by rw [hmul, mul_one]

/-- Symmetric centered representative in `[-(M - 1) / 2, M / 2]`. -/
def symRep (M : ℕ) (x : ZMod M) : ℤ :=
  if 2 * x.val ≤ M then (x.val : ℤ) else (x.val : ℤ) - M

theorem symRep_zmod (M : ℕ) [NeZero M] (x : ZMod M) : ((symRep M x : ℤ) : ZMod M) = x := by
  unfold symRep
  split_ifs
  · simp
  · simp

theorem two_mul_abs_symRep_le (M : ℕ) [NeZero M] (x : ZMod M) :
    2 * |symRep M x| ≤ (M : ℤ) := by
  have hlt : (x.val : ℤ) < (M : ℤ) := by exact_mod_cast ZMod.val_lt x
  have hnn : (0 : ℤ) ≤ x.val := Int.natCast_nonneg _
  unfold symRep
  split_ifs with h
  · rw [abs_of_nonneg hnn]
    exact_mod_cast h
  · have hgt : (M : ℤ) < 2 * (x.val : ℤ) := by exact_mod_cast Nat.lt_of_not_ge h
    have hneg : (x.val : ℤ) - M ≤ 0 := by omega
    rw [abs_of_nonpos hneg]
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

/-- Black point predicate at threshold `3 ^ (k - 12)` (`13 ≤ k ≤ n`). -/
def isBlack (n k l : ℕ) (ξ : ZMod (3 ^ n)) : Prop :=
  ∃ hk : k ≤ n, 13 ≤ k ∧
    |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l))| < (3 : ℤ) ^ (k - 12)

/-- White point predicate (`13 ≤ k ≤ n` and `|symRep| ≥ 3 ^ (k - 12)`), complementary to `isBlack`. -/
def isWhite (n k l : ℕ) (ξ : ZMod (3 ^ n)) : Prop :=
  ∃ hk : k ≤ n, 13 ≤ k ∧
    (3 : ℤ) ^ (k - 12) ≤ |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l))|

noncomputable instance (n k l : ℕ) (ξ : ZMod (3 ^ n)) : Decidable (isWhite n k l ξ) :=
  Classical.propDecidable _

theorem isBlack_or_isWhite {n k l : ℕ} (hk13 : 13 ≤ k) (hk : k ≤ n) (ξ : ZMod (3 ^ n)) :
    isBlack n k l ξ ∨ isWhite n k l ξ := by
  by_cases h : |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l))| < (3 : ℤ) ^ (k - 12)
  · exact Or.inl ⟨hk, hk13, h⟩
  · exact Or.inr ⟨hk, hk13, le_of_not_gt h⟩

theorem projMod3Pow_comp {n k₁ k₂ : ℕ} (hk₂₁ : k₂ ≤ k₁) (hk₁ : k₁ ≤ n) (z : ZMod (3 ^ n)) :
    ZMod.castHom (pow_dvd_pow 3 hk₂₁) (ZMod (3 ^ k₂)) (projMod3Pow n k₁ hk₁ z) =
      projMod3Pow n k₂ (le_trans hk₂₁ hk₁) z := by
  conv_lhs => rw [← ZMod.natCast_zmod_val z]
  conv_rhs => rw [← ZMod.natCast_zmod_val z]
  simp only [projMod3Pow, map_natCast]

private theorem mod_three_pow_ne_zero_of_not_dvd {n k l : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) :
    projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l) ≠ 0 := by
  let ψ : ZMod (3 ^ k) →+* ZMod 3 := ZMod.castHom (pow_dvd_pow 3 hk1) (ZMod 3)
  let φ0 : ZMod (3 ^ n) →+* ZMod 3 := ZMod.castHom (pow_dvd_pow 3 (le_trans hk1 hk)) (ZMod 3)
  have hψ_comp : ∀ z : ZMod (3 ^ n), ψ (projMod3Pow n k hk z) = φ0 z := by
    intro z
    have h := projMod3Pow_comp hk1 hk z
    simpa [ψ, φ0, projMod3Pow] using h
  have hφ0_half : φ0 (halfMod3Pow n) = (2 : ZMod 3) := by
    have h := projMod3Pow_halfMod3Pow n 1 (le_trans hk1 hk)
    simpa [φ0, projMod3Pow, halfMod3Pow] using h
  have hφ0_xi : φ0 ξ ≠ 0 := by
    have : NeZero (3 ^ n) := ⟨pow_ne_zero n (by norm_num)⟩
    have hval : φ0 ξ = (ξ.val : ZMod 3) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val ξ]
      exact map_natCast φ0 ξ.val
    rw [hval]
    intro h0
    have hdvd : 3 ∣ ξ.val := (ZMod.natCast_eq_zero_iff ξ.val 3).mp h0
    exact hξ hdvd
  intro hzero
  have h0 : ψ (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l)) = 0 := by rw [hzero, map_zero]
  rw [hψ_comp, map_mul, map_pow, hφ0_half] at h0
  have h2_mul : (2 : ZMod 3) ^ l * (2 : ZMod 3) ^ l = 1 := by
    rw [← mul_pow]
    have : (2 : ZMod 3) * 2 = 1 := by decide
    rw [this, one_pow]
  have hkill : φ0 ξ = 0 := by
    calc
      φ0 ξ = φ0 ξ * ((2 : ZMod 3) ^ l * (2 : ZMod 3) ^ l) := by rw [h2_mul, mul_one]
      _ = (φ0 ξ * (2 : ZMod 3) ^ l) * (2 : ZMod 3) ^ l := by ring
      _ = 0 := by rw [h0, zero_mul]
  exact hφ0_xi hkill

theorem symRep_unit_ne_zero {n k l : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) {ξ : ZMod (3 ^ n)}
    (hξ : ¬ 3 ∣ ξ.val) :
    symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l)) ≠ 0 := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩
  intro h0
  have hcast := symRep_zmod (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l))
  rw [h0, Int.cast_zero] at hcast
  exact mod_three_pow_ne_zero_of_not_dvd hk1 hk hξ hcast.symm

/-- Canonical integer representation `(sgn, u, l_Δ)` of a centered modular point `(k, l)`. -/
theorem black_canonical_wall {n k l : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) {ξ : ZMod (3 ^ n)}
    (hξ : ¬ 3 ∣ ξ.val)
    (hsmall : |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l))| < (3 : ℤ) ^ (k - 1)) :
    let r := symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l))
    let d := val2 r.natAbs
    let u := oddPart r.natAbs
    u % 2 = 1 ∧ 0 < u ∧
      (symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (l + d))) =
        if 0 ≤ r then (u : ℤ) else -(u : ℤ)) := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩
  have hpow3 : (3 : ℤ) ^ (k - 1) > 0 := by positivity
  set r := symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l))
  have hr_ne : r ≠ 0 := symRep_unit_ne_zero hk1 hk hξ
  have hr_pos_abs : 0 < r.natAbs := Int.natAbs_pos.mpr hr_ne
  set d := val2 r.natAbs
  set u := oddPart r.natAbs
  have hfact : 2 ^ d * u = r.natAbs := two_pow_val2_mul_oddPart r.natAbs hr_pos_abs
  have hu_odd : u % 2 = 1 := oddPart_odd r.natAbs hr_pos_abs
  have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h => by omega
  refine ⟨hu_odd, hu_pos, ?_⟩
  let sgnU : ℤ := if 0 ≤ r then (u : ℤ) else -(u : ℤ)
  have hsgn_mul : (2 : ℤ) ^ d * sgnU = r := by
    have hnat : ((2 ^ d * u : ℕ) : ℤ) = (r.natAbs : ℤ) := congrArg Nat.cast hfact
    dsimp [sgnU]
    split_ifs with hr0
    · rw [Int.natAbs_of_nonneg hr0] at hnat
      push_cast at hnat ⊢
      exact hnat
    · have hrneg : r ≤ 0 := le_of_not_ge hr0
      have hneg : (r.natAbs : ℤ) = -r := by omega
      rw [hneg] at hnat
      push_cast at hnat ⊢
      linarith
  have hz_eq : ((sgnU : ℤ) : ZMod (3 ^ k)) =
      projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (l + d)) := by
    have hmul_z : ((2 : ZMod (3 ^ k)) ^ d * (sgnU : ZMod (3 ^ k))) = (r : ZMod (3 ^ k)) := by
      have hc := congrArg (Int.cast : ℤ → ZMod (3 ^ k)) hsgn_mul
      push_cast at hc
      exact hc
    rw [symRep_zmod] at hmul_z
    have hhalf_k : projMod3Pow n k hk (halfMod3Pow n) = halfMod3Pow k := projMod3Pow_halfMod3Pow n k hk
    have hinv : (halfMod3Pow k) ^ d * (2 : ZMod (3 ^ k)) ^ d = 1 := by
      rw [← mul_pow, mul_comm (halfMod3Pow k) 2, two_mul_halfMod3Pow, one_pow]
    calc
      (sgnU : ZMod (3 ^ k)) = ((halfMod3Pow k) ^ d * (2 : ZMod (3 ^ k)) ^ d) * (sgnU : ZMod (3 ^ k)) := by
        rw [hinv, one_mul]
      _ = (halfMod3Pow k) ^ d * ((2 : ZMod (3 ^ k)) ^ d * (sgnU : ZMod (3 ^ k))) := mul_assoc _ _ _
      _ = (halfMod3Pow k) ^ d * projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l) := by rw [hmul_z]
      _ = (halfMod3Pow k) ^ d * (projMod3Pow n k hk ξ * (halfMod3Pow k) ^ l) := by
        rw [map_mul, map_pow, hhalf_k]
      _ = projMod3Pow n k hk ξ * (halfMod3Pow k) ^ (l + d) := by rw [pow_add]; ring
      _ = projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (l + d)) := by rw [map_mul, map_pow, hhalf_k]
  have hsgn_abs : |sgnU| ≤ |r| := by
    have h1 : 1 ≤ (2 : ℤ) ^ d := by
      have : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
      exact_mod_cast this
    have hu_eq : |sgnU| = (u : ℤ) := by
      dsimp [sgnU]
      split_ifs <;> simp [abs_of_nonneg (Int.natCast_nonneg u)]
    have hr_abs : |r| = (2 : ℤ) ^ d * (u : ℤ) := by
      calc
        |r| = (r.natAbs : ℤ) := Int.abs_eq_natAbs r
        _ = ((2 ^ d * u : ℕ) : ℤ) := by rw [hfact]
        _ = (2 : ℤ) ^ d * (u : ℤ) := by push_cast; rfl
    nlinarith [Int.natCast_nonneg u]
  have h2small : 2 * |sgnU| < (3 ^ k : ℤ) := by
    have hk_eq : (3 : ℤ) ^ k = 3 * (3 : ℤ) ^ (k - 1) := by
      conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add]
      ring
    linarith
  rw [← hz_eq]
  exact symRep_eq_of_abs_lt (3 ^ k) sgnU h2small

/-- **Small-Jump Same-Triangle Law:** if `15 ≤ k ≤ n`, `(k, l)` is black (`|r₁| < 3^(k - 12)`), and
    `(k - 2, l + c)` is ALSO black (`|r₂| < 3^(k - 14)`), then either `r₁ = 2 ^ c * r₂` in `ℤ`
    (so they share the same `(sgn, u, l_Δ)` and `c ≤ val2 r₁.natAbs`), or `20 ≤ c`. -/
theorem black_step_small_jump_same_wall {n k l c : ℕ} (hk15 : 15 ≤ k) (hk : k ≤ n)
    (ξ : ZMod (3 ^ n))
    (hb1 : |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l))| < (3 : ℤ) ^ (k - 12))
    (hb2 : |symRep (3 ^ (k - 2)) (projMod3Pow n (k - 2) (by omega) (ξ * (halfMod3Pow n) ^ (l + c)))| <
      (3 : ℤ) ^ (k - 14)) :
    symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l)) =
        (2 : ℤ) ^ c * symRep (3 ^ (k - 2)) (projMod3Pow n (k - 2) (by omega) (ξ * (halfMod3Pow n) ^ (l + c))) ∨
      20 ≤ c := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩
  have : NeZero (3 ^ (k - 2)) := ⟨pow_ne_zero (k - 2) (by norm_num)⟩
  set r₁ := symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l))
  set r₂ := symRep (3 ^ (k - 2)) (projMod3Pow n (k - 2) (by omega) (ξ * (halfMod3Pow n) ^ (l + c)))
  by_cases h20 : 20 ≤ c
  · exact Or.inr h20
  · refine Or.inl ?_
    have hc_lt : c ≤ 19 := by omega
    have hmod : (r₁ : ZMod (3 ^ (k - 2))) = (2 : ZMod (3 ^ (k - 2))) ^ c * (r₂ : ZMod (3 ^ (k - 2))) := by
      let ψ : ZMod (3 ^ k) →+* ZMod (3 ^ (k - 2)) := ZMod.castHom (pow_dvd_pow 3 (by omega)) (ZMod (3 ^ (k - 2)))
      have hcomp : ∀ z : ZMod (3 ^ n),
          ψ (projMod3Pow n k hk z) = projMod3Pow n (k - 2) (by omega) z :=
        fun z => projMod3Pow_comp (by omega) hk z
      have hr1_z : (r₁ : ZMod (3 ^ (k - 2))) =
          projMod3Pow n (k - 2) (by omega) (ξ * (halfMod3Pow n) ^ l) := by
        have hcast := congrArg ψ (symRep_zmod (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l)))
        rw [hcomp, map_intCast] at hcast
        exact hcast
      have hr2_z : (r₂ : ZMod (3 ^ (k - 2))) =
          projMod3Pow n (k - 2) (by omega) (ξ * (halfMod3Pow n) ^ (l + c)) :=
        symRep_zmod (3 ^ (k - 2)) (projMod3Pow n (k - 2) (by omega) (ξ * (halfMod3Pow n) ^ (l + c)))
      have hhalf : projMod3Pow n (k - 2) (by omega) (halfMod3Pow n) = halfMod3Pow (k - 2) :=
        projMod3Pow_halfMod3Pow n (k - 2) (by omega)
      have hinv : (2 : ZMod (3 ^ (k - 2))) ^ c * (halfMod3Pow (k - 2)) ^ c = 1 := by
        rw [← mul_pow, two_mul_halfMod3Pow, one_pow]
      have hsplit2 : projMod3Pow n (k - 2) (by omega) (ξ * (halfMod3Pow n) ^ (l + c)) =
          projMod3Pow n (k - 2) (by omega) (ξ * (halfMod3Pow n) ^ l) * (halfMod3Pow (k - 2)) ^ c := by
        rw [pow_add, ← mul_assoc, map_mul, map_pow, hhalf]
      rw [hr1_z, hr2_z, hsplit2]
      calc
        projMod3Pow n (k - 2) (by omega) (ξ * halfMod3Pow n ^ l)
            = ((2 : ZMod (3 ^ (k - 2))) ^ c * (halfMod3Pow (k - 2)) ^ c) *
                projMod3Pow n (k - 2) (by omega) (ξ * halfMod3Pow n ^ l) := by rw [hinv, one_mul]
        _ = (2 : ZMod (3 ^ (k - 2))) ^ c *
              (projMod3Pow n (k - 2) (by omega) (ξ * halfMod3Pow n ^ l) * (halfMod3Pow (k - 2)) ^ c) := by
            ring
    have hdvd : ((3 ^ (k - 2) : ℕ) : ℤ) ∣ r₁ - (2 : ℤ) ^ c * r₂ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr hmod
    have hpow19 : (2 : ℤ) ^ c ≤ 2 ^ 19 := pow_le_pow_right₀ (by norm_num) hc_lt
    have hsplit_3 : (3 : ℤ) ^ (k - 2) = 3 ^ 12 * (3 : ℤ) ^ (k - 14) := by
      rw [← pow_add, show 12 + (k - 14) = k - 2 by omega]
    have hsplit_12 : (3 : ℤ) ^ (k - 12) = 9 * (3 : ℤ) ^ (k - 14) := by
      rw [show k - 12 = 2 + (k - 14) by omega, pow_add]; norm_num
    have hdiff_bd : |r₁ - (2 : ℤ) ^ c * r₂| < (3 : ℤ) ^ (k - 2) := by
      have htri : |r₁ - (2 : ℤ) ^ c * r₂| ≤ |r₁| + (2 : ℤ) ^ c * |r₂| := by
        have := abs_sub r₁ ((2 : ℤ) ^ c * r₂)
        rwa [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ (2 : ℤ) ^ c by positivity)] at this
      have h2r : (2 : ℤ) ^ c * |r₂| ≤ (2 : ℤ) ^ 19 * (3 : ℤ) ^ (k - 14) :=
        mul_le_mul hpow19 hb2.le (abs_nonneg r₂) (by positivity)
      have h3p : (0 : ℤ) < (3 : ℤ) ^ (k - 14) := by positivity
      calc
        |r₁ - (2 : ℤ) ^ c * r₂| ≤ |r₁| + (2 : ℤ) ^ c * |r₂| := htri
        _ < (3 : ℤ) ^ (k - 12) + (2 : ℤ) ^ 19 * (3 : ℤ) ^ (k - 14) := by linarith
        _ = (9 + 2 ^ 19) * (3 : ℤ) ^ (k - 14) := by rw [hsplit_12]; ring
        _ < 3 ^ 12 * (3 : ℤ) ^ (k - 14) := by nlinarith
        _ = (3 : ℤ) ^ (k - 2) := hsplit_3.symm
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q = 0 := by
      by_contra hqne
      have h1q : 1 ≤ |q| := Int.one_le_abs hqne
      have h3nn : (0 : ℤ) ≤ (3 : ℤ) ^ (k - 2) := by positivity
      have hge : (3 : ℤ) ^ (k - 2) ≤ |(3 ^ (k - 2) : ℤ) * q| := by
        rw [abs_mul, abs_of_nonneg h3nn]
        nlinarith
      have hq' : r₁ - (2 : ℤ) ^ c * r₂ = (3 : ℤ) ^ (k - 2) * q := by
        simpa [Nat.cast_pow] using hq
      rw [← hq'] at hge
      omega
    have hq' : r₁ - (2 : ℤ) ^ c * r₂ = (3 : ℤ) ^ (k - 2) * q := by
      simpa [Nat.cast_pow] using hq
    rw [hq0, mul_zero] at hq'
    exact sub_eq_zero.mp hq'

/-- **Right-Wall White Moat (`t ∈ {1..19}`):** if `(k, l_Δ)` has odd centered representative
    `sgn * u` with `|u| < 3 ^ (k - 12)`, then for any `1 ≤ t ≤ 19` and `k ≥ 15`, `(k - 2, l_Δ + t)`
    is NEVER black (in fact `(k, l_Δ + t)` is not black either). -/
theorem white_moat_right_of_wall {n k l_wall t : ℕ} (hk15 : 15 ≤ k) (hk : k ≤ n)
    (ht1 : 1 ≤ t) (ht19 : t ≤ 19) (ξ : ZMod (3 ^ n))
    (hwall_odd : (symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l_wall))).natAbs % 2 = 1)
    (hwall_bd : |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l_wall))| < (3 : ℤ) ^ (k - 12)) :
    (3 : ℤ) ^ (k - 14) ≤
      |symRep (3 ^ (k - 2)) (projMod3Pow n (k - 2) (by omega) (ξ * (halfMod3Pow n) ^ (l_wall + t)))| := by
  by_contra hblk
  have hlt := not_le.mp hblk
  rcases black_step_small_jump_same_wall hk15 hk ξ hwall_bd hlt with heq | h20
  · set r₁ := symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l_wall))
    set r₂ := symRep (3 ^ (k - 2)) (projMod3Pow n (k - 2) (by omega) (ξ * (halfMod3Pow n) ^ (l_wall + t)))
    have hnat : r₁.natAbs = 2 ^ t * r₂.natAbs := by
      have := congrArg Int.natAbs heq
      rw [Int.natAbs_mul, show ((2 : ℤ) ^ t).natAbs = 2 ^ t by norm_cast] at this
      exact this
    obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [ht', pow_succ', mul_assoc] at hnat
    omega
  · omega

/-- Finite-tuple characteristic function of forward `syracIterOffset` on `ZMod (3 ^ N)`. -/
def syracIterCharAt (N m : ℕ) (ξ : ZMod (3 ^ N)) : ℂ :=
  geomTupleExpect m (fun l => stdChar (3 ^ N) (ξ * syracIterOffset (halfMod3Pow N) l))

/-- Level-`n` diagonal forward Syracuse characteristic function `χ_n(ξ)` on `ZMod (3 ^ n)`. -/
def syracIterChar (n : ℕ) (ξ : ZMod (3 ^ n)) : ℂ :=
  syracIterCharAt n n ξ

/-- Pair-step characteristic functional starting at `3^t` coefficient and `(halfMod3Pow n)^L`. -/
def syracIterShiftChar (n t L len : ℕ) (ξ : ZMod (3 ^ n)) : ℂ :=
  geomTupleExpect len
    (fun l => stdChar (3 ^ n) (ξ * (3 : ZMod (3 ^ n)) ^ t * (halfMod3Pow n) ^ L *
      syracIterOffset (halfMod3Pow n) l))

theorem syracIterShiftChar_zero_zero (n : ℕ) (ξ : ZMod (3 ^ n)) :
    syracIterShiftChar n 0 0 n ξ = syracIterChar n ξ := by
  simp [syracIterShiftChar, syracIterChar, syracIterCharAt]

theorem halfMod3Pow_sub_sq (n : ℕ) :
    halfMod3Pow n - (halfMod3Pow n) ^ 2 = (halfMod3Pow n) ^ 2 := by
  have h1 : (2 : ZMod (3 ^ n)) * halfMod3Pow n = 1 := two_mul_halfMod3Pow n
  calc
    halfMod3Pow n - (halfMod3Pow n) ^ 2
        = 1 * halfMod3Pow n - (halfMod3Pow n) ^ 2 := by rw [one_mul]
    _ = ((2 : ZMod (3 ^ n)) * halfMod3Pow n) * halfMod3Pow n - (halfMod3Pow n) ^ 2 := by rw [h1]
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
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  have harg_le_pi : 2 * Real.pi / (3 ^ 12 : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
  have hcos_lt : Real.cos (2 * Real.pi / (3 ^ 12 : ℝ)) < 1 := by
    simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl harg_le_pi harg_pos
  have hcos_nn : 0 ≤ Real.cos (2 * Real.pi / (3 ^ 12 : ℝ)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], harg_le_half⟩
  have hrad_pos : 0 < (1 + Real.cos (2 * Real.pi / (3 ^ 12 : ℝ))) / 2 := by linarith
  have hrad_lt : (1 + Real.cos (2 * Real.pi / (3 ^ 12 : ℝ))) / 2 < 1 := by linarith
  unfold whiteRho
  refine ⟨Real.sqrt_pos.mpr hrad_pos, ?_⟩
  have hsqrt1 : Real.sqrt 1 = 1 := by norm_num
  exact (Real.sqrt_lt_sqrt hrad_pos.le hrad_lt).trans_eq hsqrt1

theorem whiteBeta_pos_lt_one : 0 < whiteBeta ∧ whiteBeta < 1 := by
  have ⟨h0, h1⟩ := whiteRho_pos_lt_one
  unfold whiteBeta
  constructor <;> linarith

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
      dsimp [r, symRep]
      split_ifs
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
    have h2 : Complex.normSq (1 : ℂ) = 1 := Complex.normSq_one
    have h3 : (Complex.exp ((θ : ℂ) * Complex.I) * (starRingEnd ℂ) 1).re = Real.cos θ := by
      rw [map_one, mul_one, Complex.exp_ofReal_mul_I_re]
    rw [h1, h2, h3]
    ring
  have hθ_abs_le : |θ| ≤ Real.pi := by
    have h2r : 2 * ((|r| : ℤ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast two_mul_abs_symRep_le M (z₁ - z₂)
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
    have hpi2 : 0 ≤ 2 * Real.pi := by linarith [Real.pi_pos]
    nlinarith [hge]
  have hcos_eq : Real.cos θ = Real.cos |θ| := by
    rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cos_neg]
  have hcos_le : Real.cos |θ| ≤ Real.cos (2 * Real.pi / (3 ^ 12 : ℝ)) := by
    rcases eq_or_lt_of_le hθ_abs_ge with heq | hlt
    · rw [← heq]
    · exact (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hθ_abs_le hlt).le
  have hsq_le : ‖stdChar M (z₁ - z₂) + 1‖ ^ 2 ≤ 4 * ((1 + Real.cos (2 * Real.pi / (3 ^ 12 : ℝ))) / 2) := by
    rw [hchar_theta, hnorm_sq, hcos_eq]
    linarith
  have hsqrt_le : ‖stdChar M (z₁ - z₂) + 1‖ ≤ Real.sqrt (4 * ((1 + Real.cos (2 * Real.pi / (3 ^ 12 : ℝ))) / 2)) :=
    Real.le_sqrt_of_sq_le hsq_le
  have hsqrt_eq : Real.sqrt (4 * ((1 + Real.cos (2 * Real.pi / (3 ^ 12 : ℝ))) / 2)) = 2 * whiteRho := by
    unfold whiteRho
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact hsqrt_le.trans_eq hsqrt_eq

/-- Real pair-sum `c = a₁ + a₂` expectation `∑_{s ≥ 0} (s + 1) * 2^(-(s+2)) * g (s + 2)`. -/
def geomPairExpect (g : ℕ → ℝ) : ℝ :=
  ∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * g (s + 2)

/-- Iterated i.i.d. pair-sum expectation over `m`-tuples `List ℕ` (`c_j ≥ 2`). -/
def geomPairTupleExpect : ℕ → (List ℕ → ℝ) → ℝ
  | 0, G => G []
  | m + 1, G => geomPairExpect (fun c => geomPairTupleExpect m (fun cs => G (c :: cs)))

theorem summable_diag_pair_weights (K : ℝ) :
    Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * K) := by
  have h1 : Summable (fun s : ℕ => (|K| / 4) * ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ s)) := by
    have hpow : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ s)) := by
      have hratio : Summable (fun s : ℕ => (s : ℝ) * (1 / 2 : ℝ) ^ s) := by
        -- Compare `(s : ℝ) ≤ (3 / 2)^s` (`s + 1 ≤ 2 * (3/2)^s` trivially by induction)
        have hdom : Summable (fun s : ℕ => 2 * (3 / 4 : ℝ) ^ s) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
        refine Summable.of_norm_bounded_eventually_nat hdom (Filter.Eventually.of_forall fun s => ?_)
        have hlin : (s : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ s := by
          induction s with
          | zero => norm_num
          | succ s ih =>
            have hp : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
            rw [Nat.cast_succ, pow_succ']
            linarith
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc
          (s : ℝ) * (1 / 2 : ℝ) ^ s ≤ (2 * (3 / 2 : ℝ) ^ s) * (1 / 2 : ℝ) ^ s :=
            mul_le_mul_of_nonneg_right hlin (by positivity)
          _ = 2 * (3 / 4 : ℝ) ^ s := by rw [mul_assoc, ← mul_pow]; norm_num
      have hconst : Summable (fun s : ℕ => (1 / 2 : ℝ) ^ s) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hadd := hratio.add hconst
      simpa [add_mul, one_mul] using hadd
    exact hpow.mul_left (|K| / 4)
  refine Summable.of_norm_bounded_eventually_nat h1 (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s + 1 : ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (s + 2)), pow_add]
  have heq : ((s + 1 : ℝ) * ((1 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ 2)) * |K| =
      (|K| / 4) * ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ s) := by ring
  exact le_of_eq heq

theorem geomPairExpect_const_one : geomPairExpect (fun _ => 1) = 1 := by
  unfold geomPairExpect
  have hdiag : ∀ M : ℕ,
      ∑ s ∈ Finset.range M, (s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2) =
        1 - (M + 2 : ℝ) * (1 / 2 : ℝ) ^ (M + 1) := by
    intro M
    induction M with
    | zero => norm_num
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      rw [show M + 1 + 1 = M + 2 by omega, pow_succ']
      push_cast
      ring
  have hsumm : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (1 : ℝ)) :=
    summable_diag_pair_weights 1
  have htend : Filter.Tendsto (fun M : ℕ => ∑ s ∈ Finset.range M, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * 1)
      Filter.atTop (nhds (∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * 1)) :=
    hsumm.hasSum.tendsto_sum_nat
  have htend2 : Filter.Tendsto (fun M : ℕ => 1 - (M + 2 : ℝ) * (1 / 2 : ℝ) ^ (M + 1))
      Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun M : ℕ => (M + 2 : ℝ) * (1 / 2 : ℝ) ^ (M + 1)) Filter.atTop (nhds 0) := by
      have hdom : ∀ M : ℕ, 0 ≤ (M + 2 : ℝ) * (1 / 2 : ℝ) ^ (M + 1) ∧
          (M + 2 : ℝ) * (1 / 2 : ℝ) ^ (M + 1) ≤ 2 * (3 / 4 : ℝ) ^ M := by
        intro M
        refine ⟨by positivity, ?_⟩
        have hlin : (M + 2 : ℝ) ≤ 4 * (3 / 2 : ℝ) ^ M := by
          induction M with
          | zero => norm_num
          | succ M ih =>
            have hp : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
            rw [Nat.cast_succ, pow_succ']
            linarith
        calc
          ((M : ℝ) + 2) * (1 / 2 : ℝ) ^ (M + 1)
              ≤ (4 * (3 / 2 : ℝ) ^ M) * (1 / 2 : ℝ) ^ (M + 1) :=
                mul_le_mul_of_nonneg_right hlin (by positivity)
          _ = 2 * (3 / 4 : ℝ) ^ M := by
                rw [pow_succ' (1 / 2 : ℝ) M, show (3 / 4 : ℝ) ^ M = (3 / 2 : ℝ) ^ M * (1 / 2 : ℝ) ^ M by
                  rw [← mul_pow]; norm_num]
                ring
      have hgeom : Filter.Tendsto (fun M : ℕ => 2 * (3 / 4 : ℝ) ^ M) Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (2 : ℝ)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
        (fun M => (hdom M).1) (fun M => (hdom M).2)
    simpa using tendsto_const_nhds.sub h0
  have heq_seq : (fun M : ℕ => ∑ s ∈ Finset.range M, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * 1) =
      fun M : ℕ => 1 - ((M : ℝ) + 2) * (1 / 2 : ℝ) ^ (M + 1) := by
    funext M
    simpa [mul_one] using hdiag M
  rw [heq_seq] at htend
  exact tendsto_nhds_unique htend htend2

theorem geomPairExpect_mul_left (c : ℝ) (g : ℕ → ℝ) :
    geomPairExpect (fun a => c * g a) = c * geomPairExpect g := by
  unfold geomPairExpect
  have h : (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (c * g (s + 2))) =
      fun s : ℕ => c * (((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * g (s + 2)) := by
    funext s; ring
  rw [h, tsum_mul_left]

theorem geomPairExpect_le_const (C : ℝ) (_hC : 0 ≤ C) (g : ℕ → ℝ)
    (hg : ∀ c, 2 ≤ c → 0 ≤ g c ∧ g c ≤ C) : geomPairExpect g ≤ C := by
  unfold geomPairExpect
  have hsum1 : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * g (s + 2)) := by
    have hdom := summable_diag_pair_weights C
    refine Summable.of_norm_bounded_eventually_nat hdom (Filter.Eventually.of_forall fun s => ?_)
    have hsg := hg (s + 2) (by omega)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hsg.1]
    exact mul_le_mul_of_nonneg_left hsg.2 (by positivity)
  have hsum2 : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * C) :=
    summable_diag_pair_weights C
  have hts := hsum1.tsum_le_tsum (fun s => mul_le_mul_of_nonneg_left (hg (s + 2) (by omega)).2 (by positivity)) hsum2
  have hrhs : (∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * C) = C := by
    have h1 := geomPairExpect_mul_left C (fun _ => 1)
    rw [geomPairExpect_const_one, mul_one] at h1
    simpa [geomPairExpect] using h1
  exact hts.trans_eq hrhs

theorem geomPairExpect_nonneg (g : ℕ → ℝ) (hg : ∀ c, 2 ≤ c → 0 ≤ g c) :
    0 ≤ geomPairExpect g :=
  tsum_nonneg fun s => mul_nonneg (by positivity) (hg (s + 2) (by omega))

theorem geomPairTupleExpect_nonneg {m : ℕ} {G : List ℕ → ℝ}
    (hG : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → 0 ≤ G cs) :
    0 ≤ geomPairTupleExpect m G := by
  induction m generalizing G with
  | zero => exact hG [] rfl (fun _ hc => by simp at hc)
  | succ m ih =>
    simp only [geomPairTupleExpect]
    refine geomPairExpect_nonneg _ fun c hc => ih fun cs hlen h2 => ?_
    exact hG (c :: cs) (by simp [hlen]) fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]

theorem geomPairTupleExpect_le_const (m : ℕ) (C : ℝ) (hC : 0 ≤ C) (G : List ℕ → ℝ)
    (hG : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) → 0 ≤ G cs ∧ G cs ≤ C) :
    geomPairTupleExpect m G ≤ C := by
  induction m generalizing G with
  | zero => exact (hG [] rfl (fun _ hc => by simp at hc)).2
  | succ m ih =>
    simp only [geomPairTupleExpect]
    refine geomPairExpect_le_const C hC _ fun c hc => ?_
    refine ⟨geomPairTupleExpect_nonneg ?_, ih _ ?_⟩
    · intro cs hlen h2
      exact (hG (c :: cs) (by simp [hlen]) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]).1
    · intro cs hlen h2
      exact hG (c :: cs) (by simp [hlen]) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hm <;> [omega; exact h2 x hm]

theorem sum_diag_eq_tri {α : Type*} [AddCommMonoid α] (M : ℕ) (G : ℕ → ℕ → α) :
    ∑ s ∈ Finset.range M, ∑ i ∈ Finset.range (s + 1), G i (s - i) =
      ∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range (M - k₁), G k₁ k₂ := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    have hsplit_left :
        ∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range (M + 1 - k₁), G k₁ k₂ =
          (∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range (M - k₁), G k₁ k₂) +
            ∑ k₁ ∈ Finset.range M, G k₁ (M - k₁) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
      have hk_lt : k₁ < M := Finset.mem_range.mp hk₁
      rw [show M + 1 - k₁ = (M - k₁) + 1 by omega, Finset.sum_range_succ]
    have htail_m : ∑ k₂ ∈ Finset.range (M + 1 - M), G M k₂ = G M 0 := by
      rw [show M + 1 - M = 1 by omega, Finset.sum_range_one]
    have hdiag_split : ∑ i ∈ Finset.range (M + 1), G i (M - i) =
        (∑ i ∈ Finset.range M, G i (M - i)) + G M 0 := by
      rw [Finset.sum_range_succ, Nat.sub_self]
    rw [hsplit_left, htail_m, hdiag_split, add_assoc]

theorem summable_half_pow_shift (c : ℝ) (k : ℕ) :
    Summable (fun r : ℕ => c * (1 / 2 : ℝ) ^ (r + k)) := by
  have : (fun r : ℕ => c * (1 / 2 : ℝ) ^ (r + k)) = fun r : ℕ => (c * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ r := by
    funext r; rw [pow_add]; ring
  rw [this]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

theorem tsum_half_pow_succ_one : (∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 1)) = 1 := by
  have h1 : (fun r : ℕ => (1 / 2 : ℝ) ^ (r + 1)) = fun r : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r := by
    funext r; rw [pow_succ' (1 / 2 : ℝ) r]
  rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem sum_range_half_pow_succ_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := by
  have hs : Summable (fun k : ℕ => (1 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) := summable_half_pow_shift 1 1
  have hts : (∑' k : ℕ, (1 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
    simpa [one_mul] using tsum_half_pow_succ_one
  simpa [one_mul] using (hs.sum_le_tsum (Finset.range N) (fun _ _ => by positivity)).trans_eq hts

theorem geomExpect_norm_le_one (f : ℕ → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) :
    ‖geomExpect f‖ ≤ 1 := by
  unfold geomExpect
  have hsn : Summable (fun k : ℕ => ‖(1 / 2 : ℂ) ^ (k + 1) * f (k + 1)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (summable_half_pow_shift 1 1)
    rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, one_mul]
    exact mul_le_of_le_one_right (by positivity) (hf _)
  refine le_trans (norm_tsum_le_tsum_norm hsn) ?_
  have hts := hsn.tsum_le_tsum (fun k => by
    rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, one_mul]
    exact mul_le_of_le_one_right (by positivity) (hf _)) (summable_half_pow_shift 1 1)
  have h1 : (∑' k : ℕ, (1 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) = 1 := by simpa [one_mul] using tsum_half_pow_succ_one
  exact hts.trans_eq h1

theorem pair_sq_sub_sqTrunc_le (F : ℕ → ℕ → ℂ) (hF : ∀ a₁ a₂, ‖F a₁ a₂‖ ≤ 1) (N : ℕ) :
    ‖(∑ k₁ ∈ Finset.range N, (1 / 2 : ℂ) ^ (k₁ + 1) * geomExpect (fun a₂ => F (k₁ + 1) a₂)) -
      (∑ k₁ ∈ Finset.range N, ∑ k₂ ∈ Finset.range N, (1 / 2 : ℂ) ^ (k₁ + k₂ + 2) * F (k₁ + 1) (k₂ + 1))‖ ≤
      (1 / 2 : ℝ) ^ N := by
  let G : ℕ → ℕ → ℂ := fun k₁ k₂ => (1 / 2 : ℂ) ^ (k₁ + k₂ + 2) * F (k₁ + 1) (k₂ + 1)
  have hG_bd : ∀ k₁ k₂, ‖G k₁ k₂‖ ≤ (1 / 2 : ℝ) ^ (k₁ + k₂ + 2) := fun k₁ k₂ => by
    dsimp [G]
    rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    exact mul_le_of_le_one_right (by positivity) (hF _ _)
  have hinner : ∀ k₁ : ℕ,
      (1 / 2 : ℂ) ^ (k₁ + 1) * geomExpect (fun a₂ => F (k₁ + 1) a₂) = ∑' k₂ : ℕ, G k₁ k₂ := by
    intro k₁
    unfold geomExpect
    rw [← tsum_mul_left]
    congr 1; funext k₂
    dsimp [G]
    rw [show k₁ + k₂ + 2 = (k₁ + 1) + (k₂ + 1) by omega, pow_add]
    ring
  rw [← Finset.sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) ?_
  have hterm : ∀ k₁ : ℕ,
      ‖(1 / 2 : ℂ) ^ (k₁ + 1) * geomExpect (fun a₂ => F (k₁ + 1) a₂) - ∑ k₂ ∈ Finset.range N, G k₁ k₂‖ ≤
        (1 / 2 : ℝ) ^ (k₁ + 1) * (1 / 2 : ℝ) ^ N := by
    intro k₁
    rw [hinner k₁]
    have hsk : Summable (fun k₂ : ℕ => G k₁ k₂) := by
      refine Summable.of_norm_bounded (g := fun k₂ : ℕ => (1 : ℝ) * (1 / 2 : ℝ) ^ (k₂ + (k₁ + 2)))
        (summable_half_pow_shift 1 (k₁ + 2)) fun k₂ => ?_
      rw [one_mul, show k₂ + (k₁ + 2) = k₁ + k₂ + 2 by omega]
      exact hG_bd k₁ k₂
    have hsp := hsk.sum_add_tsum_nat_add N
    have hdiff_tail : (∑' k₂ : ℕ, G k₁ k₂ - ∑ k₂ ∈ Finset.range N, G k₁ k₂) = ∑' r : ℕ, G k₁ (r + N) := by
      rw [← hsp]; ring
    rw [hdiff_tail]
    have hdom_r : Summable (fun r : ℕ => ((1 / 2 : ℝ) ^ (k₁ + N + 1)) * (1 / 2 : ℝ) ^ (r + 1)) :=
      summable_half_pow_shift ((1 / 2 : ℝ) ^ (k₁ + N + 1)) 1
    have htail_sum : Summable (fun r : ℕ => ‖G k₁ (r + N)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_) hdom_r
      refine le_trans (hG_bd k₁ (r + N)) ?_
      rw [show k₁ + (r + N) + 2 = (k₁ + N + 1) + (r + 1) by omega, pow_add]
    refine le_trans (norm_tsum_le_tsum_norm htail_sum) ?_
    refine le_trans (htail_sum.tsum_le_tsum (fun r => ?_) hdom_r) ?_
    · refine le_trans (hG_bd k₁ (r + N)) ?_
      rw [show k₁ + (r + N) + 2 = (k₁ + N + 1) + (r + 1) by omega, pow_add]
    · rw [tsum_mul_left, tsum_half_pow_succ_one, mul_one, show k₁ + N + 1 = (k₁ + 1) + N by omega, pow_add]
  refine le_trans (Finset.sum_le_sum fun k₁ _ => hterm k₁) ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (by positivity) (sum_range_half_pow_succ_le N)

end
end CollatzAnalytic

/- APAF Bioinformatics | Section7TriangleGeometry.lean | Approved | 2026-12-07 -/
