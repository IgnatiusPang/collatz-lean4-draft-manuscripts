/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.Section7P5PascalAndPairCore
import CollatzAnalytic.Section7P5TriangleWhiteMoat

/-!
# `CollatzAnalytic.Section7P5Vertical`

Stage B (3a of 7) for `SB #729`: `p = 5` canonical wall preservation, arbitrary-jump
same-wall law, and 13-unit white moat supermartingale (`tao_lemma_7_9_p5_vertical`).

Exports: `symRepAtP5`, `oddPartAtP5`, `sgnUnitAtP5`, `pointWallP5`,
`isBlackP5_iff_symRepAtP5`, `two_pow_shift_symRepAtP5_zmod`,
`two_pow_mul_sgnUnit_p5`, `symRep_same_wall_of_le_val2_p5`,
`isWhiteP5_of_wall_moat_step`, `triangleExitCountP5`, `moatSkipCountP5`,
`whiteTailCountP5`, `tao_lemma_7_9_p5_vertical`.

Scope limit: `collatz_conjecture_closed = false`, `wall3_q1_closed = false`.
Zero Bochner integrals, zero `sorryAx`, zero `native_decide`, zero `maxHeartbeats`,
and zero legacy hub imports (`ChristoffelCycles`, `NoChristoffelCycles`, `TwoSwapCycles`).
-/

namespace CollatzAnalytic

open scoped BigOperators
open Filter Topology CollatzLean
noncomputable section
open Classical

/-! ## 1. `p = 5` Canonical Wall, Same-Wall Law, and White-Moat Supermartingale -/

def symRepAtP5 (n k l : ℕ) (ξ : ZMod (5 ^ n)) : ℤ :=
  if hk : k ≤ n then symRep (5 ^ k) (projMod5Pow n k hk (ξ * (halfMod5Pow n) ^ l)) else 0

def oddPartAtP5 (n k l : ℕ) (ξ : ZMod (5 ^ n)) : ℕ :=
  oddPart (symRepAtP5 n k l ξ).natAbs

def sgnUnitAtP5 (n k l : ℕ) (ξ : ZMod (5 ^ n)) : ℤ :=
  let r := symRepAtP5 n k l ξ
  if 0 ≤ r then (oddPart r.natAbs : ℤ) else -(oddPart r.natAbs : ℤ)

def pointWallP5 (n k l : ℕ) (ξ : ZMod (5 ^ n)) : ℕ :=
  l + pointVal2P5 n k l ξ

theorem isBlackP5_iff_symRepAtP5 {n k l : ℕ} {ξ : ZMod (5 ^ n)} :
    isBlackP5 n k l ξ ↔ k ≤ n ∧ 9 ≤ k ∧ |symRepAtP5 n k l ξ| < (5 : ℤ) ^ (k - 8) := by
  constructor
  · rintro ⟨hk, hk9, h⟩; exact ⟨hk, hk9, by simpa [symRepAtP5, hk] using h⟩
  · rintro ⟨hk, hk9, h⟩; exact ⟨hk, hk9, by simpa [symRepAtP5, hk] using h⟩

theorem two_pow_shift_symRepAtP5_zmod {n k l t : ℕ} (hk : k ≤ n) (ξ : ZMod (5 ^ n)) :
    (2 : ZMod (5 ^ k)) ^ t * (symRepAtP5 n k (l + t) ξ : ZMod (5 ^ k)) =
      (symRepAtP5 n k l ξ : ZMod (5 ^ k)) := by
  have : NeZero (5 ^ k) := neZero_five_pow k
  simp only [symRepAtP5, hk, ↓reduceDIte, symRep_zmod]
  rw [pow_add, ← mul_assoc, map_mul, map_pow, projMod5Pow_halfMod5Pow n k hk]
  have hinv : (2 : ZMod (5 ^ k)) ^ t * (halfMod5Pow k) ^ t = 1 := by
    rw [← mul_pow, two_mul_halfMod5Pow, one_pow]
  calc (2 : ZMod (5 ^ k)) ^ t * (projMod5Pow n k hk (ξ * halfMod5Pow n ^ l) * halfMod5Pow k ^ t)
      = ((2 : ZMod (5 ^ k)) ^ t * halfMod5Pow k ^ t) * projMod5Pow n k hk (ξ * halfMod5Pow n ^ l) := by ring
    _ = _ := by rw [hinv, one_mul]

theorem two_pow_mul_sgnUnit_p5 {n k l : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    {ξ : ZMod (5 ^ n)} (hξ : ¬ 5 ∣ ξ.val) :
    (2 : ℤ) ^ pointVal2P5 n k l ξ * sgnUnitAtP5 n k l ξ = symRepAtP5 n k l ξ ∧
      oddPartAtP5 n k l ξ % 2 = 1 ∧ 0 < (symRepAtP5 n k l ξ).natAbs := by
  set r := symRepAtP5 n k l ξ
  have hr_ne : r ≠ 0 := by simpa [r, symRepAtP5, hk] using symRep_unit_ne_zero_p5 hk1 hk hξ
  have hr_pos : 0 < r.natAbs := Int.natAbs_pos.mpr hr_ne
  have hf := two_pow_val2_mul_oddPart r.natAbs hr_pos
  have hd : pointVal2P5 n k l ξ = val2 r.natAbs := by simp [pointVal2P5, symRepAtP5, hk, r]
  refine ⟨?_, oddPart_odd r.natAbs hr_pos, hr_pos⟩
  have hnat : ((2 ^ val2 r.natAbs * oddPart r.natAbs : ℕ) : ℤ) = (r.natAbs : ℤ) := congrArg Nat.cast hf
  rw [hd]; dsimp [sgnUnitAtP5]; split_ifs with hr0
  · rw [Int.natAbs_of_nonneg hr0] at hnat; push_cast at hnat ⊢; exact hnat
  · rw [Int.ofNat_natAbs_of_nonpos (le_of_not_ge hr0)] at hnat; push_cast at hnat ⊢; linarith

private theorem two_pow_mul_odd_cancel_p5 {a b u v : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : 2 ^ a * u = 2 ^ b * v) : a = b ∧ u = v := by
  have heq : a = b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : u = 2 ^ (b - a) * v := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) a)
        (by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]; exact h)
      have h2 : 2 ∣ u := dvd_trans (dvd_pow_self 2 (by omega : b - a ≠ 0)) ⟨v, h1⟩
      omega
    · have h1 : v = 2 ^ (a - b) * u := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) b)
        (by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hgt.le]; exact h.symm)
      have h2 : 2 ∣ v := dvd_trans (dvd_pow_self 2 (by omega : a - b ≠ 0)) ⟨u, h1⟩
      omega
  subst heq
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) a) h⟩

theorem symRep_same_wall_of_le_val2_p5 {n k l c : ℕ} (hk11 : 11 ≤ k) (hk : k ≤ n)
    {ξ : ZMod (5 ^ n)} (hξ : ¬ 5 ∣ ξ.val) (hb : isBlackP5 n k l ξ)
    (hc : c ≤ pointVal2P5 n k l ξ) :
    symRepAtP5 n (k - 2) (l + c) ξ =
        (2 : ℤ) ^ (pointVal2P5 n k l ξ - c) * sgnUnitAtP5 n k l ξ ∧
      pointWallP5 n (k - 2) (l + c) ξ = pointWallP5 n k l ξ ∧
      oddPartAtP5 n (k - 2) (l + c) ξ = oddPartAtP5 n k l ξ := by
  have hk2 : k - 2 ≤ n := by omega
  have : NeZero (5 ^ k) := neZero_five_pow k
  have : NeZero (5 ^ (k - 2)) := neZero_five_pow (k - 2)
  obtain ⟨hsgn, hu_odd, hr_pos⟩ := two_pow_mul_sgnUnit_p5 (by omega) hk hξ
  set r := symRepAtP5 n k l ξ; set d := pointVal2P5 n k l ξ; set sgnU := sgnUnitAtP5 n k l ξ
  set r' : ℤ := (2 : ℤ) ^ (d - c) * sgnU
  have hr_split : (2 : ℤ) ^ c * r' = r := by
    dsimp [r']; rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hc, hsgn]
  have hz_eq : (r' : ZMod (5 ^ (k - 2))) = projMod5Pow n (k - 2) hk2 (ξ * (halfMod5Pow n) ^ (l + c)) := by
    let ψ : ZMod (5 ^ k) →+* ZMod (5 ^ (k - 2)) := ZMod.castHom (pow_dvd_pow 5 (by omega)) (ZMod (5 ^ (k - 2)))
    have hrz : (r : ZMod (5 ^ (k - 2))) = projMod5Pow n (k - 2) hk2 (ξ * (halfMod5Pow n) ^ l) := by
      have h1 := congrArg ψ (symRep_zmod (5 ^ k) (projMod5Pow n k hk (ξ * (halfMod5Pow n) ^ l)))
      rw [projMod5Pow_comp (by omega) hk, map_intCast] at h1; simpa [r, symRepAtP5, hk] using h1
    have hm : (2 : ZMod (5 ^ (k - 2))) ^ c * (r' : ZMod (5 ^ (k - 2))) = (r : ZMod (5 ^ (k - 2))) := by
      have := congrArg (Int.cast : ℤ → ZMod (5 ^ (k - 2))) hr_split; push_cast at this; exact this
    have hinv : (halfMod5Pow (k - 2)) ^ c * (2 : ZMod (5 ^ (k - 2))) ^ c = 1 := by
      rw [← mul_pow, mul_comm, two_mul_halfMod5Pow, one_pow]
    calc (r' : ZMod (5 ^ (k - 2)))
        = ((halfMod5Pow (k - 2)) ^ c * (2 : ZMod (5 ^ (k - 2))) ^ c) * (r' : ZMod (5 ^ (k - 2))) := by rw [hinv, one_mul]
      _ = (halfMod5Pow (k - 2)) ^ c * (projMod5Pow n (k - 2) hk2 (ξ * (halfMod5Pow n) ^ l)) := by rw [mul_assoc, hm, hrz]
      _ = _ := by rw [map_mul, map_pow, projMod5Pow_halfMod5Pow n (k - 2) hk2, map_mul, map_pow, projMod5Pow_halfMod5Pow n (k - 2) hk2, pow_add]; ring
  have h2small : 2 * |r'| < (5 ^ (k - 2) : ℤ) := by
    have hr_lt : |r| < (5 : ℤ) ^ (k - 8) := (isBlackP5_iff_symRepAtP5.mp hb).2.2
    have hr'_le : |r'| ≤ |r| := by
      have habs : |r| = (2 : ℤ) ^ c * |r'| := by rw [← hr_split, abs_mul, abs_of_nonneg (by positivity)]
      nlinarith [one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2) (n := c), abs_nonneg r']
    rw [show (5 : ℤ) ^ (k - 2) = 5 ^ 6 * (5 : ℤ) ^ (k - 8) by rw [← pow_add, show 6 + (k - 8) = k - 2 by omega]]
    nlinarith [pow_pos (by norm_num : (0 : ℤ) < 5) (k - 8)]
  have hsym : symRepAtP5 n (k - 2) (l + c) ξ = r' := by
    simp only [symRepAtP5, hk2, ↓reduceDIte]; rw [← hz_eq]; exact symRep_eq_of_abs_lt (5 ^ (k - 2)) r' h2small
  have hu_abs : sgnU.natAbs = oddPartAtP5 n k l ξ := by dsimp [sgnU, sgnUnitAtP5, oddPartAtP5]; split_ifs <;> simp
  have hnat_eq : (symRepAtP5 n (k - 2) (l + c) ξ).natAbs = 2 ^ (d - c) * oddPartAtP5 n k l ξ := by
    rw [hsym]; dsimp [r']; rw [Int.natAbs_mul, hu_abs, show ((2 : ℤ) ^ (d - c)).natAbs = 2 ^ (d - c) by
      rw [show (2 : ℤ) ^ (d - c) = ((2 ^ (d - c) : ℕ) : ℤ) by push_cast; rfl]; exact Int.natAbs_natCast _]
  have hnat_pos : 0 < (symRepAtP5 n (k - 2) (l + c) ξ).natAbs := by
    rw [hnat_eq]; exact Nat.mul_pos (pow_pos (by decide) _) (Nat.pos_of_ne_zero fun h => by omega)
  have hf_next : 2 ^ pointVal2P5 n (k - 2) (l + c) ξ * oddPartAtP5 n (k - 2) (l + c) ξ =
      2 ^ (d - c) * oddPartAtP5 n k l ξ := by
    rw [← hnat_eq]; unfold oddPartAtP5
    simpa [pointVal2P5, symRepAtP5, hk2] using two_pow_val2_mul_oddPart _ hnat_pos
  rcases two_pow_mul_odd_cancel_p5 (oddPart_odd _ hnat_pos) hu_odd hf_next with ⟨hdeq, hueq⟩
  exact ⟨hsym, by unfold pointWallP5; rw [hdeq]; omega, hueq⟩

theorem isWhiteP5_of_wall_moat_step {n k l c : ℕ} (hk11 : 11 ≤ k) (hk : k ≤ n)
    {ξ : ZMod (5 ^ n)} (hξ : ¬ 5 ∣ ξ.val) (hb : isBlackP5 n k l ξ)
    (hc1 : pointVal2P5 n k l ξ + 1 ≤ c) (hc13 : c ≤ pointVal2P5 n k l ξ + 13) :
    isWhiteP5 n (k - 2) (l + c) ξ := by
  have hk2 : k - 2 ≤ n := by omega
  have : NeZero (5 ^ k) := neZero_five_pow k
  have : NeZero (5 ^ (k - 2)) := neZero_five_pow (k - 2)
  set d := pointVal2P5 n k l ξ; set t := c - d
  have hwall := symRep_same_wall_of_le_val2_p5 hk11 hk hξ hb (le_rfl : d ≤ d)
  set u := symRepAtP5 n (k - 2) (l + d) ξ
  have hu_odd : u.natAbs % 2 = 1 := by
    rw [hwall.1, Nat.sub_self, pow_zero, one_mul]
    have hu_abs : (sgnUnitAtP5 n k l ξ).natAbs = oddPartAtP5 n k l ξ := by
      dsimp [sgnUnitAtP5, oddPartAtP5]; split_ifs <;> simp
    rw [hu_abs]; exact (two_pow_mul_sgnUnit_p5 (by omega) hk hξ).2.1
  have hu_bd : |u| < (5 : ℤ) ^ (k - 8) := by
    have hs := (two_pow_mul_sgnUnit_p5 (l := l) (by omega) hk hξ).1
    have hr_bd := (isBlackP5_iff_symRepAtP5.mp hb).2.2
    rw [hwall.1, Nat.sub_self, pow_zero, one_mul]
    have h2d : (1 : ℤ) ≤ (2 : ℤ) ^ d := one_le_pow₀ (by norm_num)
    have habs : |symRepAtP5 n k l ξ| = (2 : ℤ) ^ d * |sgnUnitAtP5 n k l ξ| := by
      rw [← hs, abs_mul, abs_of_nonneg (by positivity)]
    nlinarith [abs_nonneg (sgnUnitAtP5 n k l ξ)]
  refine ⟨hk2, by omega, ?_⟩
  by_contra hlt; push Not at hlt
  set r₂ := symRepAtP5 n (k - 2) (l + c) ξ
  have hlt' : |r₂| < (5 : ℤ) ^ (k - 10) := by
    simpa [r₂, symRepAtP5, hk2, show k - 2 - 8 = k - 10 by omega] using hlt
  have hmod : (2 : ZMod (5 ^ (k - 2))) ^ t * (r₂ : ZMod (5 ^ (k - 2))) = (u : ZMod (5 ^ (k - 2))) := by
    have := two_pow_shift_symRepAtP5_zmod hk2 ξ (l := l + d) (t := t)
    rwa [show l + d + t = l + c by omega] at this
  have hdvd : ((5 ^ (k - 2) : ℕ) : ℤ) ∣ (2 : ℤ) ^ t * r₂ - u := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.mpr hmod
  have hdiff_lt : |(2 : ℤ) ^ t * r₂ - u| < (5 : ℤ) ^ (k - 2) := by
    have htri : |(2 : ℤ) ^ t * r₂ - u| ≤ (2 : ℤ) ^ t * |r₂| + |u| := by
      simpa [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ t)] using abs_sub ((2 : ℤ) ^ t * r₂) u
    have h2t : (2 : ℤ) ^ t ≤ 2 ^ 13 := pow_le_pow_right₀ (by norm_num) (by omega)
    have h58 : (5 : ℤ) ^ (k - 8) = 25 * (5 : ℤ) ^ (k - 10) := by
      rw [show k - 8 = 2 + (k - 10) by omega, pow_add]; norm_num
    have h52 : (5 : ℤ) ^ (k - 2) = 5 ^ 8 * (5 : ℤ) ^ (k - 10) := by
      rw [show k - 2 = 8 + (k - 10) by omega, pow_add]
    have h2r := mul_le_mul h2t hlt'.le (abs_nonneg r₂) (by positivity)
    nlinarith [pow_pos (by norm_num : (0 : ℤ) < 5) (k - 10)]
  obtain ⟨q, hq⟩ := hdvd
  have hq' : (2 : ℤ) ^ t * r₂ - u = (5 : ℤ) ^ (k - 2) * q := by simpa [Nat.cast_pow] using hq
  have hq0 : q = 0 := by
    by_contra hqne
    have hge : (5 : ℤ) ^ (k - 2) ≤ |(5 : ℤ) ^ (k - 2) * q| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]; nlinarith [Int.one_le_abs hqne, pow_pos (by norm_num : (0 : ℤ) < 5) (k - 2)]
    rw [← hq'] at hge; omega
  rw [hq0, mul_zero] at hq'
  have heq : (2 : ℤ) ^ t * r₂ = u := sub_eq_zero.mp hq'
  have h2dvd : 2 ∣ u.natAbs := by
    have := congrArg Int.natAbs heq
    rw [Int.natAbs_mul, show ((2 : ℤ) ^ t).natAbs = 2 ^ t by
      rw [show (2 : ℤ) ^ t = ((2 ^ t : ℕ) : ℤ) by push_cast; rfl]; exact Int.natAbs_natCast _] at this
    exact dvd_trans (dvd_pow_self 2 (by omega : t ≠ 0)) ⟨r₂.natAbs, this.symm⟩
  omega

def triangleExitCountP5 (n t L : ℕ) (ξ : ZMod (5 ^ n)) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | c₁ :: c₂ :: cs =>
    (if isBlackP5 n (n - t) (L + 2) ξ ∧ pointVal2P5 n (n - t) (L + 2) ξ < c₁ then 1 else 0) +
      triangleExitCountP5 n (t + 2) (L + c₁) ξ (c₂ :: cs)

def moatSkipCountP5 (n t L : ℕ) (ξ : ZMod (5 ^ n)) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | c₁ :: c₂ :: cs =>
    (if isBlackP5 n (n - t) (L + 2) ξ ∧ pointVal2P5 n (n - t) (L + 2) ξ + 14 ≤ c₁ then 1 else 0) +
      moatSkipCountP5 n (t + 2) (L + c₁) ξ (c₂ :: cs)

def whiteTailCountP5 (n t L : ℕ) (ξ : ZMod (5 ^ n)) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | c₁ :: c₂ :: cs =>
    (if isWhiteP5 n (n - (t + 2)) (L + 2 + c₁) ξ then 1 else 0) +
      whiteTailCountP5 n (t + 2) (L + c₁) ξ (c₂ :: cs)

private theorem whiteTailCountP5_le_whiteCountP5 (n t L : ℕ) (ξ : ZMod (5 ^ n)) (l : List ℕ) :
    whiteTailCountP5 n t L ξ l ≤ whiteCountP5 n t L ξ l := by
  have hwt : ∀ (t₀ L₀ : ℕ) (l₀ : List ℕ) (c₀ : ℕ),
      whiteTailCountP5 n t₀ L₀ ξ (c₀ :: l₀) ≤ whiteCountP5 n (t₀ + 2) (L₀ + c₀) ξ l₀ := by
    intro t₀ L₀ l₀; induction l₀ generalizing t₀ L₀ with
    | nil => intro _; simp [whiteTailCountP5, whiteCountP5]
    | cons a₀ as₀ ih =>
      intro c₀
      rw [whiteTailCountP5, show whiteCountP5 n (t₀ + 2) (L₀ + c₀) ξ (a₀ :: as₀) =
        (if isWhiteP5 n (n - (t₀ + 2)) (L₀ + c₀ + 2) ξ then 1 else 0) +
          whiteCountP5 n (t₀ + 2 + 2) (L₀ + c₀ + a₀) ξ as₀ from rfl,
        show L₀ + 2 + c₀ = L₀ + c₀ + 2 by omega]
      exact Nat.add_le_add_left (ih (t₀ + 2) (L₀ + c₀) a₀) _
  cases l with
  | nil => simp [whiteTailCountP5, whiteCountP5]
  | cons c₁ rest =>
    exact (hwt t L rest c₁).trans (by rw [show whiteCountP5 n t L ξ (c₁ :: rest) =
      (if isWhiteP5 n (n - t) (L + 2) ξ then 1 else 0) + whiteCountP5 n (t + 2) (L + c₁) ξ rest from rfl]; omega)

private def moatMartingaleProdP5 (n t L : ℕ) (ξ : ZMod (5 ^ n)) : List ℕ → ℝ
  | [] => 1
  | [_] => 1
  | c₁ :: c₂ :: cs =>
    (if isBlackP5 n (n - t) (L + 2) ξ ∧ pointVal2P5 n (n - t) (L + 2) ξ + 14 ≤ c₁ then 2
      else if isWhiteP5 n (n - (t + 2)) (L + 2 + c₁) ξ then (1 / 2 : ℝ) else 1) *
    moatMartingaleProdP5 n (t + 2) (L + c₁) ξ (c₂ :: cs)

private theorem moatMartingaleProdP5_bounds (n t L : ℕ) (ξ : ZMod (5 ^ n)) (cs : List ℕ) :
    0 ≤ moatMartingaleProdP5 n t L ξ cs ∧ moatMartingaleProdP5 n t L ξ cs ≤ (2 : ℝ) ^ cs.length := by
  induction cs generalizing t L with
  | nil => simp [moatMartingaleProdP5]
  | cons c₁ rest ih =>
    cases rest with
    | nil => simp [moatMartingaleProdP5]
    | cons c₂ cs =>
      have ⟨h0, h1⟩ := ih (t + 2) (L + c₁)
      simp only [moatMartingaleProdP5]
      have hm0 : 0 ≤ (if isBlackP5 n (n - t) (L + 2) ξ ∧ pointVal2P5 n (n - t) (L + 2) ξ + 14 ≤ c₁ then (2 : ℝ)
        else if isWhiteP5 n (n - (t + 2)) (L + 2 + c₁) ξ then (1 / 2 : ℝ) else 1) := by split_ifs <;> norm_num
      have hm2 : (if isBlackP5 n (n - t) (L + 2) ξ ∧ pointVal2P5 n (n - t) (L + 2) ξ + 14 ≤ c₁ then (2 : ℝ)
        else if isWhiteP5 n (n - (t + 2)) (L + 2 + c₁) ξ then (1 / 2 : ℝ) else 1) ≤ 2 := by split_ifs <;> norm_num
      have hlen_eq : (c₁ :: c₂ :: cs).length = (c₂ :: cs).length + 1 := rfl
      rw [hlen_eq, pow_succ']
      exact ⟨mul_nonneg hm0 h0, mul_le_mul hm2 h1 h0 (by norm_num)⟩

private theorem geomPairTupleExpectQ0_moatMartingaleP5_le_one {q₀ : ℝ}
    (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512)
    (n t L m : ℕ) (htm : t + 2 * m + 11 ≤ n) {ξ : ZMod (5 ^ n)} (hξ : ¬ 5 ∣ ξ.val) :
    geomPairTupleExpectQ0 q₀ m (moatMartingaleProdP5 n t L ξ) ≤ 1 := by
  have hq0 : 0 ≤ q₀ := by linarith
  have hq1 : q₀ < 1 := by linarith
  induction m generalizing t L with
  | zero => simp [geomPairTupleExpectQ0, moatMartingaleProdP5]
  | succ m ih =>
    cases m with
    | zero => exact (show geomPairTupleExpectQ0 q₀ 1 (moatMartingaleProdP5 n t L ξ) = 1 by
        simp [geomPairTupleExpectQ0, moatMartingaleProdP5, geomPairExpectQ0_const_one hq0 hq1]).le
    | succ m' =>
      set m₁ := m' + 1
      let sf : ℕ → ℝ := fun c =>
        if isBlackP5 n (n - t) (L + 2) ξ ∧ pointVal2P5 n (n - t) (L + 2) ξ + 14 ≤ c then 2
        else if isWhiteP5 n (n - (t + 2)) (L + 2 + c) ξ then (1 / 2 : ℝ) else 1
      have hsf_bd : ∀ c, 2 ≤ c → 0 ≤ sf c ∧ sf c ≤ 2 := fun c _ => by dsimp [sf]; split_ifs <;> constructor <;> norm_num
      have hmono : geomPairTupleExpectQ0 q₀ (m₁ + 1) (moatMartingaleProdP5 n t L ξ) ≤ geomPairExpectQ0 q₀ sf := by
        simp only [geomPairTupleExpectQ0]
        refine geomPairExpectQ0_mono_of_bd hq0 hq1 (2 ^ (m₁ + 1))
          (fun c _ => geomPairTupleExpectQ0_nonneg hq0 fun _ _ _ => (moatMartingaleProdP5_bounds _ _ _ _ _).1)
          (fun c hc => by
            rw [geomPairTupleExpectQ0_congr_len q₀ m₁ _ (fun cs => sf c * moatMartingaleProdP5 n (t + 2) (L + c) ξ cs)
              fun cs hlen _ => by cases cs with | nil => simp [m₁] at hlen | cons _ _ => rfl,
              geomPairTupleExpectQ0_mul_const]
            nlinarith [ih (t + 2) (L + c) (by omega), (hsf_bd c hc).1])
          (fun c hc => (hsf_bd c hc).2.trans (by exact_mod_cast Nat.le_self_pow (by omega : m₁ + 1 ≠ 0) 2))
      refine hmono.trans ?_
      by_cases hb : isBlackP5 n (n - t) (L + 2) ξ
      · set d := pointVal2P5 n (n - t) (L + 2) ξ
        have hstep_le : ∀ c, 2 ≤ c →
            sf c ≤ 1 + (if d + 14 ≤ c then (1 : ℝ) else 0) - (if c = d + 2 then (1 / 2 : ℝ) else 0) := fun c _ => by
          dsimp [sf]; by_cases h14 : d + 14 ≤ c
          · rw [ite_eq_left ⟨hb, h14⟩, ite_eq_left h14, ite_eq_right (by omega)]; norm_num
          · rw [ite_eq_right fun h => h14 h.2, ite_eq_right h14]
            by_cases hc2 : c = d + 2
            · subst hc2
              have hw := isWhiteP5_of_wall_moat_step (l := L + 2) (c := d + 2) (by omega) (Nat.sub_le n t) hξ hb (by omega) (by omega)
              rw [show n - t - 2 = n - (t + 2) by omega] at hw
              rw [ite_eq_left hw, ite_eq_left rfl]; norm_num
            · rw [ite_eq_right hc2]; split_ifs <;> norm_num
        have h1 := geomPairExpectQ0_mono_of_bd hq0 hq1 2 (fun c hc => (hsf_bd c hc).1) hstep_le (fun _ _ => by split_ifs <;> norm_num)
        have heq_add : geomPairExpectQ0 q₀ (fun c => (1 : ℝ) + if d + 14 ≤ c then 1 else 0) =
            geomPairExpectQ0 q₀ (fun c => 1 + (if d + 14 ≤ c then (1 : ℝ) else 0) - if c = d + 2 then 1 / 2 else 0) +
              geomPairExpectQ0 q₀ (fun c => if c = d + 2 then (1 / 2 : ℝ) else 0) := by
          rw [← geomPairExpectQ0_add_of_bd hq0 hq1 2 (fun _ _ => by split_ifs <;> constructor <;> norm_num)
            (fun _ _ => by split_ifs <;> constructor <;> norm_num)]
          exact geomPairExpectQ0_eq_pascal_tsum q₀ _ |>.trans ((tsum_congr fun _ => by ring_nf).trans
            (geomPairExpectQ0_eq_pascal_tsum q₀ _).symm)
        have hskip_eq : geomPairExpectQ0 q₀ (fun c => (1 : ℝ) + if d + 14 ≤ c then 1 else 0) =
            1 + geomPairExpectQ0 q₀ (fun c => if d + 14 ≤ c then 1 else 0) := by
          rw [geomPairExpectQ0_add_of_bd hq0 hq1 1 (fun _ _ => ⟨by norm_num, by norm_num⟩)
            (fun _ _ => by split_ifs <;> constructor <;> norm_num), geomPairExpectQ0_const hq0 hq1]
        have hsingle : geomPairExpectQ0 q₀ (fun c => if c = d + 2 then (1 / 2 : ℝ) else 0) =
            (1 / 2 : ℝ) * pascalWQ0 q₀ (d + 2) := by
          rw [geomPairExpectQ0_eq_pascal_tsum, show (fun b => pascalWQ0 q₀ b * if b = d + 2 then (1 / 2 : ℝ) else 0) =
            fun b => if b = d + 2 then (1 / 2 : ℝ) * pascalWQ0 q₀ (d + 2) else 0 by
              ext b; by_cases h : b = d + 2 <;> [subst h; simp [h]]; simp [mul_comm], tsum_ite_eq]
        linarith [geomPairExpectQ0_moat_skip_le_p5 hlo hhi d]
      · exact geomPairExpectQ0_le_const hq0 hq1 1 sf fun c hc => ⟨(hsf_bd c hc).1, by dsimp [sf]; rw [ite_eq_right fun h => hb h.1]; split_ifs <;> norm_num⟩

/-- **Tao (2022), Lemma 7.9 for `p = 5` (vertical white-moat tail):**
    If `2 + 2 * R₀ + B ≤ K₀`, the probability under `geomPairTupleExpectQ0 q₀` that
    `whiteCountP5 < R₀` while experiencing `≥ K₀` black-triangle wall exits is at most `(1/2)^B`,
    uniformly across `q₀ ∈ [163 / 256, 327 / 512]`. -/
theorem tao_lemma_7_9_p5_vertical {q₀ : ℝ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512)
    (n t L m R₀ K₀ B : ℕ) (htm : t + 2 * m + 11 ≤ n) (hK : 2 + 2 * R₀ + B ≤ K₀)
    {ξ : ZMod (5 ^ n)} (hξ : ¬ 5 ∣ ξ.val) :
    geomPairTupleExpectQ0 q₀ m (fun cs =>
        if whiteCountP5 n t L ξ cs < R₀ ∧ K₀ ≤ triangleExitCountP5 n t L ξ cs then (1 : ℝ) else 0) ≤
      (1 / 2 : ℝ) ^ B := by
  have hq0 : 0 ≤ q₀ := by linarith
  have hq1 : q₀ < 1 := by linarith
  have htail_exit : ∀ (t' L' : ℕ) (l : List ℕ), t' + 2 * l.length + 11 ≤ n →
      triangleExitCountP5 n t' L' ξ l ≤ whiteTailCountP5 n t' L' ξ l + moatSkipCountP5 n t' L' ξ l := by
    intro t' L' l htl; induction l generalizing t' L' with
    | nil => simp [triangleExitCountP5, whiteTailCountP5, moatSkipCountP5]
    | cons c₁ rest ih => cases rest with
      | nil => simp [triangleExitCountP5, whiteTailCountP5, moatSkipCountP5]
      | cons c₂ cs' =>
        have ih' := ih (t' + 2) (L' + c₁) (by simp at htl ⊢; omega)
        rw [triangleExitCountP5, whiteTailCountP5, moatSkipCountP5]
        by_cases hex : isBlackP5 n (n - t') (L' + 2) ξ ∧ pointVal2P5 n (n - t') (L' + 2) ξ < c₁
        · rw [ite_eq_left hex]
          by_cases h14 : pointVal2P5 n (n - t') (L' + 2) ξ + 14 ≤ c₁
          · have hsk : isBlackP5 n (n - t') (L' + 2) ξ ∧ pointVal2P5 n (n - t') (L' + 2) ξ + 14 ≤ c₁ := ⟨hex.1, h14⟩
            simp only [hsk, and_self, ↓reduceIte]; omega
          · have hw := isWhiteP5_of_wall_moat_step (l := L' + 2) (c := c₁) (by simp at htl; omega) (Nat.sub_le n t') hξ hex.1 (by omega) (by omega)
            rw [show n - t' - 2 = n - (t' + 2) by omega] at hw
            have h12 : ¬ pointVal2P5 n (n - t') (L' + 2) ξ + 14 ≤ c₁ := h14
            rw [ite_eq_left hw, ite_eq_right fun h => h12 h.2]; omega
        · rw [ite_eq_right hex, zero_add]; omega
  have hprod_lb : ∀ (t' L' : ℕ) (l : List ℕ),
      (2 : ℝ) ^ (moatSkipCountP5 n t' L' ξ l) * (1 / 2 : ℝ) ^ (whiteTailCountP5 n t' L' ξ l) ≤
        moatMartingaleProdP5 n t' L' ξ l := by
    intro t' L' l; induction l generalizing t' L' with
    | nil => simp [moatMartingaleProdP5, moatSkipCountP5, whiteTailCountP5]
    | cons c₁ rest ih => cases rest with
      | nil => simp [moatMartingaleProdP5, moatSkipCountP5, whiteTailCountP5]
      | cons c₂ cs' =>
        have ih' := ih (t' + 2) (L' + c₁)
        rw [moatSkipCountP5, whiteTailCountP5, moatMartingaleProdP5]
        by_cases hskip : isBlackP5 n (n - t') (L' + 2) ξ ∧ pointVal2P5 n (n - t') (L' + 2) ξ + 14 ≤ c₁
        · rw [ite_eq_left hskip, ite_eq_left hskip, add_comm 1 _, pow_add, pow_one]
          have hh := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
            (Nat.le_add_left (whiteTailCountP5 n (t' + 2) (L' + c₁) ξ (c₂ :: cs'))
              (if isWhiteP5 n (n - (t' + 2)) (L' + 2 + c₁) ξ then 1 else 0))
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (moatSkipCountP5 n (t' + 2) (L' + c₁) ξ (c₂ :: cs'))]
        · rw [ite_eq_right hskip, ite_eq_right hskip, zero_add]
          by_cases hwn : isWhiteP5 n (n - (t' + 2)) (L' + 2 + c₁) ξ
          · rw [ite_eq_left hwn, ite_eq_left hwn, add_comm 1 _, pow_add, pow_one]; nlinarith
          · rw [ite_eq_right hwn, ite_eq_right hwn, zero_add, one_mul]; exact ih'
  have hmono := geomPairTupleExpectQ0_mono_of_bd hq0 hq1 m ((2 : ℝ) ^ m)
    (fun cs => if whiteCountP5 n t L ξ cs < R₀ ∧ K₀ ≤ triangleExitCountP5 n t L ξ cs then (1 : ℝ) else 0)
    (fun cs => (1 / 2 : ℝ) ^ B * moatMartingaleProdP5 n t L ξ cs)
    (fun _ _ _ => by split_ifs <;> norm_num)
    (fun cs hlen _ => by
      by_cases hc : whiteCountP5 n t L ξ cs < R₀ ∧ K₀ ≤ triangleExitCountP5 n t L ξ cs
      · rw [ite_eq_left hc]
        have hmt : R₀ + B ≤ moatSkipCountP5 n t L ξ cs := by
          have := htail_exit t L cs (by rwa [hlen]); have := whiteTailCountP5_le_whiteCountP5 n t L ξ cs; omega
        have hbase : (2 : ℝ) ^ (R₀ + B) * (1 / 2 : ℝ) ^ R₀ = (2 : ℝ) ^ B := by
          rw [pow_add]; calc _ = ((2 : ℝ) * (1 / 2)) ^ R₀ * (2 : ℝ) ^ B := by rw [mul_pow]; ring
            _ = (2 : ℝ) ^ B := by norm_num
        have hplb : (2 : ℝ) ^ B ≤ moatMartingaleProdP5 n t L ξ cs :=
          (hbase ▸ mul_le_mul (pow_le_pow_right₀ (by norm_num) hmt)
            (pow_le_pow_of_le_one (by norm_num) (by norm_num)
              ((whiteTailCountP5_le_whiteCountP5 n t L ξ cs).trans hc.1.le))
            (by positivity) (by positivity)).trans (hprod_lb t L cs)
        have h12 : (1 / 2 : ℝ) ^ B * (2 : ℝ) ^ B = 1 := by rw [← mul_pow]; norm_num
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) B]
      · rw [ite_eq_right hc]; exact mul_nonneg (by positivity) (moatMartingaleProdP5_bounds _ _ _ _ _).1)
    (fun cs hlen _ => (mul_le_of_le_one_left (moatMartingaleProdP5_bounds _ _ _ _ _).1 (pow_le_one₀ (by norm_num) (by norm_num))).trans
      (by simpa [hlen] using (moatMartingaleProdP5_bounds n t L ξ cs).2))
  rw [geomPairTupleExpectQ0_mul_const] at hmono
  exact hmono.trans (by nlinarith [geomPairTupleExpectQ0_moatMartingaleP5_le_one hlo hhi n t L m htm hξ, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) B])


end
end CollatzAnalytic

/- APAF Bioinformatics | Section7P5Vertical.lean | Approved | 2026-12-28 -/
