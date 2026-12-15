/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzLean.SyracuseCore
import CollatzAnalytic.SyracuseCharCore
import CollatzAnalytic.Section7TriangleGeometry
import CollatzAnalytic.Section7WhiteContraction
import CollatzAnalytic.Section7PairCombinators
import CollatzAnalytic.Section7RenewalStopEquivB

/-!
# `CollatzAnalytic.Section7Lemma79Vertical`
-/

namespace CollatzAnalytic

open scoped BigOperators
open MeasureTheory Filter Topology CollatzLean
noncomputable section
open Classical

/-- **Arbitrary-Jump Same-Wall Formula:** if `15 ≤ k ≤ n`, `¬ 3 ∣ ξ.val`, `(k, l)` is black,
    and `c ≤ pointVal2 n k l ξ`, then stepping to `(k - 2, l + c)` preserves both `pointWall` and `oddPartAt`. -/
theorem symRep_same_wall_of_le_val2 {n k l c : ℕ} (hk15 : 15 ≤ k) (hk : k ≤ n)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) (hb : isBlack n k l ξ)
    (hc : c ≤ pointVal2 n k l ξ) :
    symRepAt n (k - 2) (l + c) ξ =
        (2 : ℤ) ^ (pointVal2 n k l ξ - c) * sgnUnitAt n k l ξ ∧
      pointWall n (k - 2) (l + c) ξ = pointWall n k l ξ ∧
      oddPartAt n (k - 2) (l + c) ξ = oddPartAt n k l ξ := by
  have hk2_le : k - 2 ≤ n := by omega
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩
  have : NeZero (3 ^ (k - 2)) := ⟨pow_ne_zero (k - 2) (by norm_num)⟩
  set r := symRepAt n k l ξ
  have hr_eq : r = symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l)) := by
    simp [r, symRepAt, hk]
  have hr_ne : r ≠ 0 := by rw [hr_eq]; exact symRep_unit_ne_zero (by omega) hk hξ
  have hr_pos : 0 < r.natAbs := Int.natAbs_pos.mpr hr_ne
  set d := pointVal2 n k l ξ
  set u := oddPartAt n k l ξ
  have hfact : 2 ^ d * u = r.natAbs := two_pow_val2_mul_oddPart r.natAbs hr_pos
  have hu_odd : u % 2 = 1 := oddPart_odd r.natAbs hr_pos
  set sgnU := sgnUnitAt n k l ξ
  have hsgn_mul : (2 : ℤ) ^ d * sgnU = r := by
    have hnat : ((2 ^ d * u : ℕ) : ℤ) = (r.natAbs : ℤ) := congrArg Nat.cast hfact
    dsimp [sgnU, sgnUnitAt, u, oddPartAt]
    change (2 : ℤ) ^ d * (if 0 ≤ r then (oddPart r.natAbs : ℤ) else -(oddPart r.natAbs : ℤ)) = r
    split_ifs with hr0
    · rw [Int.natAbs_of_nonneg hr0] at hnat; push_cast at hnat ⊢; exact hnat
    · have hrneg : r ≤ 0 := le_of_not_ge hr0
      have hneg : (r.natAbs : ℤ) = -r := Int.ofNat_natAbs_of_nonpos hrneg
      rw [hneg] at hnat
      have hu_eq : (oddPart r.natAbs : ℤ) = (u : ℤ) := rfl
      rw [hu_eq]; push_cast at hnat; linarith
  set r' : ℤ := (2 : ℤ) ^ (d - c) * sgnU
  have hr_split : (2 : ℤ) ^ c * r' = r := by
    dsimp [r']
    calc (2 : ℤ) ^ c * ((2 : ℤ) ^ (d - c) * sgnU)
        = ((2 : ℤ) ^ c * (2 : ℤ) ^ (d - c)) * sgnU := by ring
      _ = (2 : ℤ) ^ (c + (d - c)) * sgnU := by rw [← pow_add]
      _ = (2 : ℤ) ^ d * sgnU := by rw [Nat.add_sub_cancel' hc]
      _ = r := hsgn_mul
  have hz_eq : (r' : ZMod (3 ^ (k - 2))) =
      projMod3Pow n (k - 2) hk2_le (ξ * (halfMod3Pow n) ^ (l + c)) := by
    let ψ : ZMod (3 ^ k) →+* ZMod (3 ^ (k - 2)) :=
      ZMod.castHom (pow_dvd_pow 3 (by omega)) (ZMod (3 ^ (k - 2)))
    have hrz : (r : ZMod (3 ^ (k - 2))) =
        projMod3Pow n (k - 2) hk2_le (ξ * (halfMod3Pow n) ^ l) := by
      have h1 := congrArg ψ (symRep_zmod (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l)))
      rw [projMod3Pow_comp (by omega) hk, map_intCast, ← hr_eq] at h1
      exact h1
    have hmul_z : (2 : ZMod (3 ^ (k - 2))) ^ c * (r' : ZMod (3 ^ (k - 2))) = (r : ZMod (3 ^ (k - 2))) := by
      have h := congrArg (Int.cast : ℤ → ZMod (3 ^ (k - 2))) hr_split
      push_cast at h; exact h
    have hhalf := projMod3Pow_halfMod3Pow n (k - 2) hk2_le
    have hinv : (halfMod3Pow (k - 2)) ^ c * (2 : ZMod (3 ^ (k - 2))) ^ c = 1 := by
      rw [← mul_pow, mul_comm, two_mul_halfMod3Pow, one_pow]
    calc (r' : ZMod (3 ^ (k - 2)))
        = ((halfMod3Pow (k - 2)) ^ c * (2 : ZMod (3 ^ (k - 2))) ^ c) * (r' : ZMod (3 ^ (k - 2))) := by
          rw [hinv, one_mul]
      _ = (halfMod3Pow (k - 2)) ^ c * ((2 : ZMod (3 ^ (k - 2))) ^ c * (r' : ZMod (3 ^ (k - 2)))) :=
          mul_assoc _ _ _
      _ = (halfMod3Pow (k - 2)) ^ c * projMod3Pow n (k - 2) hk2_le (ξ * (halfMod3Pow n) ^ l) := by
          rw [hmul_z, hrz]
      _ = (halfMod3Pow (k - 2)) ^ c * (projMod3Pow n (k - 2) hk2_le ξ * (halfMod3Pow (k - 2)) ^ l) := by
          rw [map_mul, map_pow, hhalf]
      _ = projMod3Pow n (k - 2) hk2_le ξ * (halfMod3Pow (k - 2)) ^ (l + c) := by rw [pow_add]; ring
      _ = projMod3Pow n (k - 2) hk2_le (ξ * (halfMod3Pow n) ^ (l + c)) := by rw [map_mul, map_pow, hhalf]
  have h2small : 2 * |r'| < (3 ^ (k - 2) : ℤ) := by
    have hr_lt : |r| < (3 : ℤ) ^ (k - 12) := (isBlack_iff_symRepAt.mp hb).2.2
    have h2c : (1 : ℤ) ≤ (2 : ℤ) ^ c := one_le_pow₀ (by norm_num)
    have hr'_le : |r'| ≤ |r| := by
      have habs : |r| = (2 : ℤ) ^ c * |r'| := by
        rw [← hr_split, abs_mul, abs_of_nonneg (by positivity)]
      nlinarith [abs_nonneg r']
    have hk_eq : (3 : ℤ) ^ (k - 2) = 3 ^ 10 * (3 : ℤ) ^ (k - 12) := by
      rw [← pow_add, show 10 + (k - 12) = k - 2 by omega]
    have h3nn : (0 : ℤ) < (3 : ℤ) ^ (k - 12) := by positivity
    nlinarith
  have hsym_eq : symRepAt n (k - 2) (l + c) ξ = r' := by
    simp only [symRepAt, hk2_le, ↓reduceDIte]
    rw [← hz_eq]
    exact symRep_eq_of_abs_lt (3 ^ (k - 2)) r' h2small
  have hnat_eq : (symRepAt n (k - 2) (l + c) ξ).natAbs = 2 ^ (d - c) * u := by
    rw [hsym_eq]
    have hu_abs : sgnU.natAbs = u := by
      dsimp [sgnU, sgnUnitAt]; split_ifs <;> simp [u]
    have h2nat : ((2 : ℤ) ^ (d - c)).natAbs = 2 ^ (d - c) := by
      have hpow : (2 : ℤ) ^ (d - c) = ((2 ^ (d - c) : ℕ) : ℤ) := by push_cast; rfl
      rw [hpow]; exact Int.natAbs_natCast _
    dsimp [r']; rw [Int.natAbs_mul, hu_abs, h2nat]
  have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h => by omega
  have hnat_pos : 0 < (symRepAt n (k - 2) (l + c) ξ).natAbs := by
    rw [hnat_eq]; exact Nat.mul_pos (pow_pos (by decide) _) hu_pos
  have hf_next : 2 ^ pointVal2 n (k - 2) (l + c) ξ * oddPartAt n (k - 2) (l + c) ξ =
      2 ^ (d - c) * u := by
    rw [← hnat_eq]; exact two_pow_val2_mul_oddPart _ hnat_pos
  have hodd_next : oddPartAt n (k - 2) (l + c) ξ % 2 = 1 := oddPart_odd _ hnat_pos
  rcases two_pow_mul_odd_eq_cancel hodd_next hu_odd hf_next with ⟨hdeq, hueq⟩
  refine ⟨hsym_eq, ?_, hueq⟩
  unfold pointWall; rw [hdeq]; omega

private theorem isWhite_of_wall_moat_step {n k l c : ℕ} (hk15 : 15 ≤ k) (hk : k ≤ n)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) (hb : isBlack n k l ξ)
    (hc1 : pointVal2 n k l ξ + 1 ≤ c) (hc19 : c ≤ pointVal2 n k l ξ + 19) :
    isWhite n (k - 2) (l + c) ξ := by
  set d := pointVal2 n k l ξ
  set r := symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ l))
  have hd_eq : d = val2 r.natAbs := by simp [d, pointVal2, symRepAt, hk, r]
  have hrbd : |r| < (3 : ℤ) ^ (k - 12) := by simpa [symRepAt, hk, r] using (isBlack_iff_symRepAt.mp hb).2.2
  have hsmall : |r| < (3 : ℤ) ^ (k - 1) := lt_of_lt_of_le hrbd (pow_le_pow_right₀ (by norm_num) (by omega))
  have hcw := black_canonical_wall (n := n) (k := k) (l := l) (by omega) hk hξ hsmall
  have hwall_eq := hcw.2.2
  rw [← hd_eq] at hwall_eq
  set u := oddPart r.natAbs
  have hwall_odd : (symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (l + d)))).natAbs % 2 = 1 := by
    rw [hwall_eq]
    have hna : (if 0 ≤ r then (u : ℤ) else -(u : ℤ)).natAbs = u := by split_ifs <;> simp
    rw [hna]; exact hcw.1
  have hwall_bd : |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (halfMod3Pow n) ^ (l + d)))| < (3 : ℤ) ^ (k - 12) := by
    rw [hwall_eq]
    have habs : |(if 0 ≤ r then (u : ℤ) else -(u : ℤ))| = (u : ℤ) := by split_ifs <;> simp
    rw [habs]
    have hfact := two_pow_val2_mul_oddPart r.natAbs (Int.natAbs_pos.mpr (symRep_unit_ne_zero (by omega) hk hξ))
    rw [← hd_eq] at hfact
    have h2p : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
    have hunat : u ≤ r.natAbs := by rw [← hfact]; exact Nat.le_mul_of_pos_left u h2p
    have hule : (u : ℤ) ≤ |r| := by rw [← Int.natCast_natAbs]; exact_mod_cast hunat
    exact lt_of_le_of_lt hule hrbd
  have hwm := white_moat_right_of_wall hk15 hk (show 1 ≤ c - d by omega) (show c - d ≤ 19 by omega)
    ξ hwall_odd hwall_bd
  have hl_eq : l + d + (c - d) = l + c := by omega
  rw [hl_eq] at hwm
  exact ⟨by omega, by omega, by rwa [show k - 2 - 12 = k - 14 by omega]⟩

/-- **Single-Step White-Moat Domination:** skipping past the 19-unit white moat (`c ≥ d + 20`)
    has at most `1/2` the probability of landing inside `[d + 1, d + 19]`. -/
theorem geomPairExpect_moat_skip_le (d : ℕ) :
    2 * geomPairExpect (fun c => if d + 20 ≤ c then (1 : ℝ) else 0) ≤
      geomPairExpect (fun c => if d + 1 ≤ c ∧ c ≤ d + 19 then (1 : ℝ) else 0) := by
  have hpt : ((d + 1 : ℝ) * (1 / 2 : ℝ) ^ (d + 2)) ≤
      geomPairExpect (fun c => if d + 1 ≤ c ∧ c ≤ d + 19 then (1 : ℝ) else 0) := by
    unfold geomPairExpect
    have hs : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
        (if d + 1 ≤ s + 2 ∧ s + 2 ≤ d + 19 then (1 : ℝ) else 0)) := by
      refine Summable.of_nonneg_of_le (fun s => by split_ifs <;> positivity) (fun s => ?_)
        hasSum_pascalW_split_geom.summable
      have h1 : (if d + 1 ≤ s + 2 ∧ s + 2 ≤ d + 19 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      have hle := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)))
      simpa using hle
    have hle := hs.le_tsum d fun s _ => by split_ifs <;> positivity
    simpa [show d + 1 ≤ d + 2 ∧ d + 2 ≤ d + 19 by omega] using hle
  have htail : geomPairExpect (fun c => if d + 20 ≤ c then (1 : ℝ) else 0) ≤
      80 * (1 / 2 : ℝ) ^ 18 * ((d + 1 : ℝ) * (1 / 2 : ℝ) ^ (d + 2)) := by
    unfold geomPairExpect
    have hs_tail : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
        (if d + 20 ≤ s + 2 then (1 : ℝ) else 0)) := by
      refine Summable.of_nonneg_of_le (fun s => by split_ifs <;> positivity) (fun s => ?_)
        hasSum_pascalW_split_geom.summable
      have h1 : (if d + 20 ≤ s + 2 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      have hle := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)))
      simpa using hle
    have hshift :
        (∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
            (if d + 20 ≤ s + 2 then (1 : ℝ) else 0)) =
          ∑' u : ℕ, (((u + d + 18 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (u + d + 18 + 2) := by
      rw [← hs_tail.sum_add_tsum_nat_add (d + 18)]
      have hzero : ∑ s ∈ Finset.range (d + 18), ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
          (if d + 20 ≤ s + 2 then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun s hs => by
          have := Finset.mem_range.mp hs
          rw [if_neg (by omega : ¬ d + 20 ≤ s + 2), mul_zero]
      rw [hzero, zero_add]
      congr 1; funext u
      rw [if_pos (by omega : d + 20 ≤ u + (d + 18) + 2), mul_one,
        show u + (d + 18) = u + d + 18 by omega]
    rw [hshift]
    have hlin : ∀ u : ℕ, (((u + d + 18 : ℕ) : ℝ) + 1) ≤ (d + 1 : ℝ) * (20 * (3 / 2 : ℝ) ^ u) := by
      intro u
      have hu : (u : ℝ) + 19 ≤ 20 * (3 / 2 : ℝ) ^ u := by
        induction u with
        | zero => norm_num
        | succ u ih =>
          have hpow : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ u := one_le_pow₀ (by norm_num)
          rw [Nat.cast_succ, pow_succ']; linarith
      have hd1 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      push_cast; nlinarith
    have hdom_sum : Summable (fun u : ℕ =>
        ((d + 1 : ℝ) * 20 * (1 / 2 : ℝ) ^ (d + 20)) * (3 / 4 : ℝ) ^ u) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hterm_le : ∀ u : ℕ,
        (((u + d + 18 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (u + d + 18 + 2) ≤
          ((d + 1 : ℝ) * 20 * (1 / 2 : ℝ) ^ (d + 20)) * (3 / 4 : ℝ) ^ u := by
      intro u
      have h1 := mul_le_mul_of_nonneg_right (hlin u)
        (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (u + d + 18 + 2))
      refine le_trans h1 ?_
      have hpow_eq : (1 / 2 : ℝ) ^ (u + d + 18 + 2) = (1 / 2 : ℝ) ^ (d + 20) * (1 / 2 : ℝ) ^ u := by
        rw [show u + d + 18 + 2 = (d + 20) + u by omega, pow_add]
      have h34 : (3 / 2 : ℝ) ^ u * (1 / 2 : ℝ) ^ u = (3 / 4 : ℝ) ^ u := by rw [← mul_pow]; norm_num
      exact le_of_eq (calc
        ((d + 1 : ℝ) * (20 * (3 / 2 : ℝ) ^ u)) * (1 / 2 : ℝ) ^ (u + d + 18 + 2)
            = ((d + 1 : ℝ) * (20 * (3 / 2 : ℝ) ^ u)) * ((1 / 2 : ℝ) ^ (d + 20) * (1 / 2 : ℝ) ^ u) := by
              rw [hpow_eq]
        _ = ((d + 1 : ℝ) * 20 * (1 / 2 : ℝ) ^ (d + 20)) * ((3 / 2 : ℝ) ^ u * (1 / 2 : ℝ) ^ u) := by ring
        _ = ((d + 1 : ℝ) * 20 * (1 / 2 : ℝ) ^ (d + 20)) * (3 / 4 : ℝ) ^ u := by rw [h34])
    have hs_lhs : Summable (fun u : ℕ =>
        (((u + d + 18 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (u + d + 18 + 2)) :=
      Summable.of_nonneg_of_le (fun u => by positivity) hterm_le hdom_sum
    refine le_trans (hs_lhs.tsum_le_tsum hterm_le hdom_sum) ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    have hsplit_half : (1 / 2 : ℝ) ^ (d + 20) = (1 / 2 : ℝ) ^ 18 * (1 / 2 : ℝ) ^ (d + 2) := by
      rw [show d + 20 = 18 + (d + 2) by omega, pow_add]
    rw [hsplit_half]; norm_num; ring_nf; exact le_rfl
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (d + 2)]

/-- Number of black-triangle right-wall exits `pointVal2 < c_j` along steps `j < cs.length - 1`. -/
def triangleExitCount (n t L : ℕ) (ξ : ZMod (3 ^ n)) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | c₁ :: c₂ :: cs =>
    (if isBlack n (n - t) (L + 2) ξ ∧ pointVal2 n (n - t) (L + 2) ξ < c₁ then 1 else 0) +
      triangleExitCount n (t + 2) (L + c₁) ξ (c₂ :: cs)

/-- Number of wall-moat skips `c_j ≥ pointVal2 + 20` along black steps `j < cs.length - 1`. -/
def moatSkipCount (n t L : ℕ) (ξ : ZMod (3 ^ n)) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | c₁ :: c₂ :: cs =>
    (if isBlack n (n - t) (L + 2) ξ ∧ pointVal2 n (n - t) (L + 2) ξ + 20 ≤ c₁ then 1 else 0) +
      moatSkipCount n (t + 2) (L + c₁) ξ (c₂ :: cs)

/-- Number of white indices `1 ≤ j < cs.length` (matched 1-to-1 by `1/2` steps in `moatMartingaleProd`). -/
def whiteTailCount (n t L : ℕ) (ξ : ZMod (3 ^ n)) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | c₁ :: c₂ :: cs =>
    (if isWhite n (n - (t + 2)) (L + 2 + c₁) ξ then 1 else 0) +
      whiteTailCount n (t + 2) (L + c₁) ξ (c₂ :: cs)

private theorem whiteTailCount_le_whiteCount (n t L : ℕ) (ξ : ZMod (3 ^ n)) (l : List ℕ) :
    whiteTailCount n t L ξ l ≤ whiteCount n t L ξ l := by
  induction l generalizing t L with
  | nil => simp [whiteTailCount, whiteCount]
  | cons c₁ rest ih =>
    cases rest with
    | nil => simp [whiteTailCount, whiteCount]
    | cons c₂ cs =>
      have hwc1 : whiteCount n t L ξ (c₁ :: c₂ :: cs) =
          (if isWhite n (n - t) (L + 2) ξ then 1 else 0) +
            whiteCount n (t + 2) (L + c₁) ξ (c₂ :: cs) := rfl
      have hwc2 : whiteCount n (t + 2) (L + c₁) ξ (c₂ :: cs) =
          (if isWhite n (n - (t + 2)) (L + c₁ + 2) ξ then 1 else 0) +
            whiteCount n (t + 2 + 2) (L + c₁ + c₂) ξ cs := rfl
      cases cs with
      | nil =>
        simp only [whiteTailCount, hwc1, hwc2, whiteCount, add_zero]
        rw [show L + 2 + c₁ = L + c₁ + 2 by omega]; omega
      | cons c₃ cs' =>
        have hwt_eq : ∀ (t₀ L₀ : ℕ) (l₀ : List ℕ) (c₀ : ℕ),
            whiteTailCount n t₀ L₀ ξ (c₀ :: l₀) ≤ whiteCount n (t₀ + 2) (L₀ + c₀) ξ l₀ := by
          intro t₀ L₀ l₀
          induction l₀ generalizing t₀ L₀ with
          | nil => intro _; simp [whiteTailCount, whiteCount]
          | cons a₀ as₀ ihl =>
            intro c₀
            have hw_a : whiteCount n (t₀ + 2) (L₀ + c₀) ξ (a₀ :: as₀) =
                (if isWhite n (n - (t₀ + 2)) (L₀ + c₀ + 2) ξ then 1 else 0) +
                  whiteCount n (t₀ + 2 + 2) (L₀ + c₀ + a₀) ξ as₀ := rfl
            rw [whiteTailCount, hw_a, show L₀ + 2 + c₀ = L₀ + c₀ + 2 by omega]
            exact Nat.add_le_add_left (ihl (t₀ + 2) (L₀ + c₀) a₀) _
        have hsub : whiteTailCount n (t + 2) (L + c₁) ξ (c₂ :: c₃ :: cs') ≤
            whiteCount n (t + 2 + 2) (L + c₁ + c₂) ξ (c₃ :: cs') := by
          have h0 := hwt_eq (t + 2) (L + c₁) (c₃ :: cs') c₂
          simpa [whiteTailCount, show L + 2 + c₁ = L + c₁ + 2 by omega, hwc2] using h0
        simp only [whiteTailCount, hwc1]
        rw [show L + 2 + c₁ = L + c₁ + 2 by omega]
        calc (if isWhite n (n - (t + 2)) (L + c₁ + 2) ξ then 1 else 0) +
              whiteTailCount n (t + 2) (L + c₁) ξ (c₂ :: c₃ :: cs')
            ≤ (if isWhite n (n - (t + 2)) (L + c₁ + 2) ξ then 1 else 0) +
                whiteCount n (t + 2 + 2) (L + c₁ + c₂) ξ (c₃ :: cs') := Nat.add_le_add_left hsub _
          _ = whiteCount n (t + 2) (L + c₁) ξ (c₂ :: c₃ :: cs') := hwc2.symm
          _ ≤ (if isWhite n (n - t) (L + 2) ξ then 1 else 0) +
                whiteCount n (t + 2) (L + c₁) ξ (c₂ :: c₃ :: cs') := Nat.le_add_left _ _

/-- Pointwise `{2, 1/2, 1}` supermartingale multiplier for wall-moat skips along `List ℕ`. -/
def moatMartingaleProd (n t L : ℕ) (ξ : ZMod (3 ^ n)) : List ℕ → ℝ
  | [] => 1
  | [_] => 1
  | c₁ :: c₂ :: cs =>
    let stepMul : ℝ :=
      if isBlack n (n - t) (L + 2) ξ ∧ pointVal2 n (n - t) (L + 2) ξ + 20 ≤ c₁ then 2
      else if isWhite n (n - (t + 2)) (L + 2 + c₁) ξ then (1 / 2 : ℝ)
      else 1
    stepMul * moatMartingaleProd n (t + 2) (L + c₁) ξ (c₂ :: cs)

private theorem moatMartingaleProd_nonneg (n t L : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) :
    0 ≤ moatMartingaleProd n t L ξ cs := by
  induction cs generalizing t L with
  | nil => simp [moatMartingaleProd]
  | cons c₁ rest ih =>
    cases rest with
    | nil => simp [moatMartingaleProd]
    | cons c₂ cs =>
      simp only [moatMartingaleProd]
      exact mul_nonneg (by split_ifs <;> norm_num) (ih (t + 2) (L + c₁))

private theorem moatMartingaleProd_le_two_pow (n t L : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) :
    moatMartingaleProd n t L ξ cs ≤ (2 : ℝ) ^ cs.length := by
  induction cs generalizing t L with
  | nil => simp [moatMartingaleProd]
  | cons c₁ rest ih =>
    cases rest with
    | nil => simp [moatMartingaleProd]
    | cons c₂ cs =>
      simp only [moatMartingaleProd]
      have h1 : (if isBlack n (n - t) (L + 2) ξ ∧ pointVal2 n (n - t) (L + 2) ξ + 20 ≤ c₁ then (2 : ℝ)
          else if isWhite n (n - (t + 2)) (L + 2 + c₁) ξ then (1 / 2 : ℝ) else 1) ≤ 2 := by
        split_ifs <;> norm_num
      have h2 := ih (t + 2) (L + c₁)
      have hmul := mul_le_mul h1 h2 (moatMartingaleProd_nonneg _ _ _ _ _) (by norm_num)
      exact le_trans hmul (le_of_eq (by simp only [List.length_cons, pow_succ']))

theorem geomPairTupleExpect_moatMartingale_le_one (n t L m : ℕ) (htm : t + 2 * m + 15 ≤ n)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) :
    geomPairTupleExpect m (moatMartingaleProd n t L ξ) ≤ 1 := by
  induction m generalizing t L with
  | zero => simp [geomPairTupleExpect, moatMartingaleProd]
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.zero_add, geomPairTupleExpect]
      exact le_of_eq (by simpa [moatMartingaleProd] using geomPairExpect_const_one)
    | succ m' =>
      set m₁ := m' + 1
      let stepFn : ℕ → ℝ := fun c =>
        if isBlack n (n - t) (L + 2) ξ ∧ pointVal2 n (n - t) (L + 2) ξ + 20 ≤ c then 2
        else if isWhite n (n - (t + 2)) (L + 2 + c) ξ then (1 / 2 : ℝ) else 1
      have hstep_bd : ∀ c, 2 ≤ c → 0 ≤ stepFn c ∧ stepFn c ≤ 2 := fun c _ => by
        dsimp [stepFn]; split_ifs <;> constructor <;> norm_num
      have hrec : ∀ c : ℕ, 2 ≤ c →
          geomPairTupleExpect m₁ (fun cs => moatMartingaleProd n t L ξ (c :: cs)) ≤ stepFn c := by
        intro c _
        have hcon : geomPairTupleExpect m₁ (fun cs => moatMartingaleProd n t L ξ (c :: cs)) =
            geomPairTupleExpect m₁ (fun cs => stepFn c * moatMartingaleProd n (t + 2) (L + c) ξ cs) := by
          refine geomPairTupleExpect_congr_len m₁ _ _ fun cs hlen _ => ?_
          cases cs with
          | nil => simp [m₁] at hlen
          | cons c₂ cs' => rfl
        rw [hcon, geomPairTupleExpect_mul_const]
        have hih := ih (t + 2) (L + c) (by omega)
        have hnn : 0 ≤ stepFn c := (hstep_bd c (by omega)).1
        nlinarith
      have hmono : geomPairTupleExpect (m₁ + 1) (moatMartingaleProd n t L ξ) ≤ geomPairExpect stepFn := by
        simp only [geomPairTupleExpect]
        refine geomPairExpect_mono_of_bd (2 ^ (m₁ + 1)) ?_ hrec ?_
        · intro c _
          refine geomPairTupleExpect_nonneg fun _ _ _ => moatMartingaleProd_nonneg _ _ _ _ _
        · intro c hc
          have h2pow : (2 : ℝ) ≤ 2 ^ (m₁ + 1) := by
            have : 1 ≤ m₁ + 1 := by omega
            exact_mod_cast Nat.le_self_pow (by omega : m₁ + 1 ≠ 0) 2
          exact le_trans (hstep_bd c hc).2 h2pow
      refine le_trans hmono ?_
      by_cases hb : isBlack n (n - t) (L + 2) ξ
      · set d := pointVal2 n (n - t) (L + 2) ξ
        have hk_le : n - t ≤ n := Nat.sub_le n t
        have hk15 : 15 ≤ n - t := by omega
        have hwhite_moat : ∀ c, d + 1 ≤ c → c ≤ d + 19 → isWhite n (n - (t + 2)) (L + 2 + c) ξ := by
          intro c hc1 hc19
          have hwm := isWhite_of_wall_moat_step hk15 hk_le hξ hb hc1 hc19
          rwa [show n - t - 2 = n - (t + 2) by omega, show L + 2 + c = L + 2 + c by rfl] at hwm
        have hstep_le : ∀ c, 2 ≤ c →
            stepFn c ≤ 1 + (if d + 20 ≤ c then (1 : ℝ) else 0) -
              (if d + 1 ≤ c ∧ c ≤ d + 19 then (1 / 2 : ℝ) else 0) := by
          intro c _
          dsimp [stepFn]
          by_cases h20 : d + 20 ≤ c
          · rw [if_pos (show isBlack n (n - t) (L + 2) ξ ∧ d + 20 ≤ c from ⟨hb, h20⟩),
              if_pos h20, if_neg (by omega : ¬ (d + 1 ≤ c ∧ c ≤ d + 19))]; norm_num
          · rw [if_neg (fun h => h20 h.2), if_neg h20]
            by_cases hm : d + 1 ≤ c ∧ c ≤ d + 19
            · rw [if_pos (hwhite_moat c hm.1 hm.2), if_pos hm]; norm_num
            · rw [if_neg hm]; split_ifs <;> norm_num
        have hmono2 : geomPairExpect stepFn ≤
            geomPairExpect (fun c => 1 + (if d + 20 ≤ c then (1 : ℝ) else 0) -
              (if d + 1 ≤ c ∧ c ≤ d + 19 then (1 / 2 : ℝ) else 0)) :=
          geomPairExpect_mono_of_bd 2 (fun c hc => (hstep_bd c hc).1) hstep_le
            (fun c _ => by split_ifs <;> norm_num)
        have hskip_bd : geomPairExpect (fun c => (1 : ℝ) + (if d + 20 ≤ c then (1 : ℝ) else 0)) =
            1 + geomPairExpect (fun c => if d + 20 ≤ c then (1 : ℝ) else 0) := by
          rw [geomPairExpect_add_of_bd 1 (fun _ _ => ⟨by norm_num, by norm_num⟩)
            (fun _ _ => by split_ifs <;> constructor <;> norm_num), geomPairExpect_const']
        have hadd_split :
            geomPairExpect (fun c => 1 + (if d + 20 ≤ c then (1 : ℝ) else 0)) =
              geomPairExpect (fun c => 1 + (if d + 20 ≤ c then (1 : ℝ) else 0) -
                  (if d + 1 ≤ c ∧ c ≤ d + 19 then (1 / 2 : ℝ) else 0)) +
                geomPairExpect (fun c => if d + 1 ≤ c ∧ c ≤ d + 19 then (1 / 2 : ℝ) else 0) := by
          have heq : (fun c => (1 : ℝ) + (if d + 20 ≤ c then (1 : ℝ) else 0)) =
              fun c => (1 + (if d + 20 ≤ c then (1 : ℝ) else 0) -
                  (if d + 1 ≤ c ∧ c ≤ d + 19 then (1 / 2 : ℝ) else 0)) +
                (if d + 1 ≤ c ∧ c ≤ d + 19 then (1 / 2 : ℝ) else 0) := by
            ext c; ring
          rw [heq, geomPairExpect_add_of_bd 2
            (fun _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
            (fun _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)]
        have hhalf_eq : geomPairExpect (fun c => if d + 1 ≤ c ∧ c ≤ d + 19 then (1 / 2 : ℝ) else 0) =
            (1 / 2 : ℝ) * geomPairExpect (fun c => if d + 1 ≤ c ∧ c ≤ d + 19 then (1 : ℝ) else 0) := by
          rw [← geomPairExpect_mul_left]
          congr 1; funext c; split_ifs <;> ring
        have hmoat := geomPairExpect_moat_skip_le d
        linarith
      · have hle1 : ∀ c, 2 ≤ c → 0 ≤ stepFn c ∧ stepFn c ≤ 1 := fun c hc => by
          refine ⟨(hstep_bd c hc).1, ?_⟩
          dsimp [stepFn]
          rw [if_neg fun h => hb h.1]
          split_ifs <;> norm_num
        exact geomPairExpect_le_const 1 zero_le_one stepFn hle1

/-- **White-Moat Wall-Exit Tail (`whiteCount < R ∧ moatSkips ≥ R + B`):**
    bounded by `(1 / 2) ^ B` via the `{2, 1/2, 1}` supermartingale. -/
theorem geomPairTupleExpect_whiteLt_moat_tail (n t L m R B : ℕ) (htm : t + 2 * m + 15 ≤ n)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) :
    geomPairTupleExpect m (fun cs =>
        if whiteCount n t L ξ cs < R ∧ R + B ≤ moatSkipCount n t L ξ cs then (1 : ℝ) else 0) ≤
      (1 / 2 : ℝ) ^ B := by
  have hmart := geomPairTupleExpect_moatMartingale_le_one n t L m htm hξ
  have hprod_lb : ∀ (t' L' : ℕ) (l : List ℕ),
      (2 : ℝ) ^ (moatSkipCount n t' L' ξ l) *
          (1 / 2 : ℝ) ^ (whiteTailCount n t' L' ξ l) ≤
        moatMartingaleProd n t' L' ξ l := by
    intro t' L' l
    induction l generalizing t' L' with
    | nil => simp [moatMartingaleProd, moatSkipCount, whiteTailCount]
    | cons c₁ rest ih =>
      cases rest with
      | nil => simp [moatMartingaleProd, moatSkipCount, whiteTailCount]
      | cons c₂ cs' =>
        have ih' := ih (t' + 2) (L' + c₁)
        rw [moatSkipCount, whiteTailCount, moatMartingaleProd]
        set d' := pointVal2 n (n - t') (L' + 2) ξ
        by_cases hskip : isBlack n (n - t') (L' + 2) ξ ∧ d' + 20 ≤ c₁
        · rw [if_pos hskip, if_pos hskip]
          have hwt_le : whiteTailCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs') ≤
              (if isWhite n (n - (t' + 2)) (L' + 2 + c₁) ξ then 1 else 0) +
                whiteTailCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs') := Nat.le_add_left _ _
          have hhalf : (1 / 2 : ℝ) ^ ((if isWhite n (n - (t' + 2)) (L' + 2 + c₁) ξ then 1 else 0) +
              whiteTailCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs')) ≤
              (1 / 2 : ℝ) ^ whiteTailCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs') :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hwt_le
          rw [add_comm 1 (moatSkipCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs')), pow_add, pow_one]
          calc (2 : ℝ) ^ moatSkipCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs') * 2 *
                (1 / 2 : ℝ) ^ ((if isWhite n (n - (t' + 2)) (L' + 2 + c₁) ξ then 1 else 0) +
                  whiteTailCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs'))
              ≤ 2 * ((2 : ℝ) ^ moatSkipCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs') *
                  (1 / 2 : ℝ) ^ whiteTailCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs')) := by
                nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (moatSkipCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs'))]
            _ ≤ 2 * moatMartingaleProd n (t' + 2) (L' + c₁) ξ (c₂ :: cs') := by nlinarith
        · rw [if_neg hskip, if_neg hskip, zero_add]
          by_cases hwn : isWhite n (n - (t' + 2)) (L' + 2 + c₁) ξ
          · rw [if_pos hwn, if_pos hwn, add_comm 1 _, pow_add, pow_one]
            calc (2 : ℝ) ^ moatSkipCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs') *
                  ((1 / 2 : ℝ) ^ whiteTailCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs') * (1 / 2))
                = (1 / 2 : ℝ) * ((2 : ℝ) ^ moatSkipCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs') *
                    (1 / 2 : ℝ) ^ whiteTailCount n (t' + 2) (L' + c₁) ξ (c₂ :: cs')) := by ring
              _ ≤ (1 / 2 : ℝ) * moatMartingaleProd n (t' + 2) (L' + c₁) ξ (c₂ :: cs') := by nlinarith
          · rw [if_neg hwn, if_neg hwn, zero_add, one_mul]
            exact ih'
  have hpoint : ∀ cs, cs.length = m → (∀ c ∈ cs, 2 ≤ c) →
      (if whiteCount n t L ξ cs < R ∧ R + B ≤ moatSkipCount n t L ξ cs then (1 : ℝ) else 0) ≤
        (1 / 2 : ℝ) ^ B * moatMartingaleProd n t L ξ cs := by
    intro cs _ _
    by_cases hcond : whiteCount n t L ξ cs < R ∧ R + B ≤ moatSkipCount n t L ξ cs
    · rw [if_pos hcond]
      have hwt := le_trans (whiteTailCount_le_whiteCount n t L ξ cs) (Nat.le_of_lt hcond.1)
      have hhalf_ge : (1 / 2 : ℝ) ^ R ≤ (1 / 2 : ℝ) ^ whiteTailCount n t L ξ cs :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hwt
      have h2_ge : (2 : ℝ) ^ (R + B) ≤ (2 : ℝ) ^ moatSkipCount n t L ξ cs :=
        pow_le_pow_right₀ (by norm_num) hcond.2
      have hbase : (2 : ℝ) ^ (R + B) * (1 / 2 : ℝ) ^ R = (2 : ℝ) ^ B := by
        rw [pow_add]
        calc (2 : ℝ) ^ R * (2 : ℝ) ^ B * (1 / 2 : ℝ) ^ R
            = ((2 : ℝ) * (1 / 2)) ^ R * (2 : ℝ) ^ B := by rw [mul_pow]; ring
          _ = (2 : ℝ) ^ B := by norm_num
      have hprod2 : (2 : ℝ) ^ B ≤ moatMartingaleProd n t L ξ cs := le_trans (hbase ▸
        mul_le_mul h2_ge hhalf_ge (by positivity) (by positivity)) (hprod_lb t L cs)
      have h12 : (1 / 2 : ℝ) ^ B * (2 : ℝ) ^ B = 1 := by rw [← mul_pow]; norm_num
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) B]
    · rw [if_neg hcond]
      exact mul_nonneg (by positivity) (moatMartingaleProd_nonneg _ _ _ _ _)
  have hmono :
      geomPairTupleExpect m (fun cs =>
          if whiteCount n t L ξ cs < R ∧ R + B ≤ moatSkipCount n t L ξ cs then (1 : ℝ) else 0) ≤
        geomPairTupleExpect m (fun cs => (1 / 2 : ℝ) ^ B * moatMartingaleProd n t L ξ cs) := by
    refine geomPairTupleExpect_mono_of_bd m ((2 : ℝ) ^ m) _ _
      (fun _ _ _ => by split_ifs <;> norm_num) hpoint fun cs hlen _ => ?_
    have h1 : (1 / 2 : ℝ) ^ B ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 := moatMartingaleProd_le_two_pow n t L ξ cs
    rw [hlen] at h2
    exact (mul_le_mul h1 h2 (moatMartingaleProd_nonneg _ _ _ _ _) (by positivity)).trans_eq (one_mul _)
  rw [geomPairTupleExpect_mul_const] at hmono
  exact le_trans hmono (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) B])

/-- Every black wall exit `pointVal2 < c₁` lands either in the 19-unit white moat (forcing `isWhite`
    at the next step) or skips by `≥ pointVal2 + 20` (incrementing `moatSkipCount`). -/
theorem triangleExitCount_le_two_add_white_add_moat (n t L : ℕ) {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val)
    (cs : List ℕ) (htm : t + 2 * cs.length + 15 ≤ n) :
    triangleExitCount n t L ξ cs ≤ 2 + whiteCount n t L ξ cs + moatSkipCount n t L ξ cs := by
  have htail : ∀ (t' L' : ℕ) (l : List ℕ), t' + 2 * l.length + 15 ≤ n →
      triangleExitCount n t' L' ξ l ≤ whiteTailCount n t' L' ξ l + moatSkipCount n t' L' ξ l := by
    intro t' L' l htl
    induction l generalizing t' L' with
    | nil => simp [triangleExitCount, whiteTailCount, moatSkipCount]
    | cons c₁ rest ih =>
      cases rest with
      | nil => simp [triangleExitCount, whiteTailCount, moatSkipCount]
      | cons c₂ cs' =>
        have ih' := ih (t' + 2) (L' + c₁) (by simp only [List.length_cons] at htl ⊢; omega)
        rw [triangleExitCount, whiteTailCount, moatSkipCount]
        by_cases hex : isBlack n (n - t') (L' + 2) ξ ∧ pointVal2 n (n - t') (L' + 2) ξ < c₁
        · rw [if_pos hex]
          by_cases h20 : pointVal2 n (n - t') (L' + 2) ξ + 20 ≤ c₁
          · have hmoat : (if isBlack n (n - t') (L' + 2) ξ ∧
                pointVal2 n (n - t') (L' + 2) ξ + 20 ≤ c₁ then (1 : ℕ) else 0) = 1 :=
              if_pos ⟨hex.1, h20⟩
            rw [hmoat]; omega
          · have hk_le : n - t' ≤ n := Nat.sub_le n t'
            have hk15 : 15 ≤ n - t' := by simp only [List.length_cons] at htl; omega
            have hw : isWhite n (n - (t' + 2)) (L' + 2 + c₁) ξ := by
              have hwm := isWhite_of_wall_moat_step hk15 hk_le hξ hex.1
                (by omega : pointVal2 n (n - t') (L' + 2) ξ + 1 ≤ c₁)
                (by omega : c₁ ≤ pointVal2 n (n - t') (L' + 2) ξ + 19)
              rwa [show n - t' - 2 = n - (t' + 2) by omega] at hwm
            rw [if_pos hw, if_neg fun h => h20 h.2]
            omega
        · rw [if_neg hex, zero_add]
          omega
  exact le_trans (htail t L cs htm)
    (by have := whiteTailCount_le_whiteCount n t L ξ cs; omega)

/-- **Tao (2022), Lemma 7.9 (Many transitions force white steps or rare moat skips):**
    If `2 + 2 * R₀ + B ≤ K₀`, the probability that `whiteCount < R₀` while experiencing `≥ K₀`
    black-triangle wall exits is at most `(1 / 2) ^ B`. -/
theorem tao_lemma_7_9_many_triangles_white (n t L m R₀ K₀ B : ℕ)
    (htm : t + 2 * m + 15 ≤ n) (hK : 2 + 2 * R₀ + B ≤ K₀)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) :
    geomPairTupleExpect m (fun cs =>
        if whiteCount n t L ξ cs < R₀ ∧ K₀ ≤ triangleExitCount n t L ξ cs then (1 : ℝ) else 0) ≤
      (1 / 2 : ℝ) ^ B := by
  have hmono :
      geomPairTupleExpect m (fun cs =>
          if whiteCount n t L ξ cs < R₀ ∧ K₀ ≤ triangleExitCount n t L ξ cs then (1 : ℝ) else 0) ≤
        geomPairTupleExpect m (fun cs =>
          if whiteCount n t L ξ cs < R₀ ∧ R₀ + B ≤ moatSkipCount n t L ξ cs then (1 : ℝ) else 0) := by
    refine geomPairTupleExpect_mono_of_bd m 1 _ _
      (fun _ _ _ => by split_ifs <;> norm_num)
      (fun cs hlen _ => ?_)
      (fun _ _ _ => by split_ifs <;> norm_num)
    by_cases hcond : whiteCount n t L ξ cs < R₀ ∧ K₀ ≤ triangleExitCount n t L ξ cs
    · rw [if_pos hcond]
      have htri := triangleExitCount_le_two_add_white_add_moat n t L hξ cs (by rwa [hlen])
      have hmoat : whiteCount n t L ξ cs < R₀ ∧ R₀ + B ≤ moatSkipCount n t L ξ cs :=
        ⟨hcond.1, by omega⟩
      rw [if_pos hmoat]
    · rw [if_neg hcond]; split_ifs <;> norm_num
  exact le_trans hmono (geomPairTupleExpect_whiteLt_moat_tail n t L m R₀ B htm hξ)

theorem geomPairTupleExpect_snoc (j : ℕ) (f : List ℕ → ℝ) :
    geomPairTupleExpect (j + 1) f =
      geomPairTupleExpect j (fun l => geomPairExpect (fun c => f (l ++ [c]))) := by
  induction j generalizing f with
  | zero => simp [geomPairTupleExpect]
  | succ j ih =>
    simp only [geomPairTupleExpect]
    congr 1; funext c₀
    exact ih (fun l => f (c₀ :: l))

theorem geomPairTupleExpect_take (j m : ℕ) (hjm : j ≤ m) (f : List ℕ → ℝ) :
    geomPairTupleExpect m (fun cs => f (cs.take j)) = geomPairTupleExpect j f := by
  induction j generalizing m f with
  | zero => simp [geomPairTupleExpect, geomPairTupleExpect_const]
  | succ j ih =>
    cases m with
    | zero => omega
    | succ m' =>
      simp only [geomPairTupleExpect, List.take_succ_cons]
      congr 1; funext c
      exact ih m' (by omega) (fun l => f (c :: l))

end
end CollatzAnalytic

/- APAF Bioinformatics | Section7Lemma79Vertical.lean | Approved | 2026-12-07 -/
