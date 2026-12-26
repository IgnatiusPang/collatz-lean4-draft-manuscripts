/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCSection7WallCoordinatesBase

/-!
# Odd-`c` Section 7 Lemma 7.9 Vertical Moat Supermartingale

Ports `CollatzAnalytic.Section7Lemma79Vertical` into `PostTaoBridge` for arbitrary `c : ℤ`
with `c % 3 ≠ 0`, reusing `OddCSection7TriangleGeometryBase`, `OddCSection7PairExpectationBase`,
`OddCSection7WhiteContractionCore`, `OddCSection7PairCombinatorsBase`, and
`OddCSection7WallCoordinatesBase` with zero duplicated private helpers:

1. `symRep_same_wall_of_le_val2_c` & `isWhiteC_of_wall_moat_step`:
   arbitrary-jump same-wall preservation and 19-unit right-moat forcing of white steps.
2. `geomPairExpect_moat_skip_le_c`: skipping past `d + 20` has at most half the probability of
   landing in `[d + 1, d + 19]`.
3. `triangleExitCountC`, `moatSkipCountC`, `whiteTailCountC`, `moatMartingaleProdC`, and
   `tao_lemma_7_9_many_triangles_white_c`: `{2, 1/2, 1}` supermartingale proving
   `ℙ(whiteCountC < R₀ ∧ triangleExitCountC ≥ K₀) ≤ (1 / 2) ^ B` when `2 + 2 * R₀ + B ≤ K₀`.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCSection7Lemma79Base

open scoped BigOperators
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCSyracuseValuationCylindersCore
open PostTaoBridge.OddCSection7TriangleGeometryBase
open PostTaoBridge.OddCSection7PairExpectationBase
open PostTaoBridge.OddCSection7WhiteContractionCore
open PostTaoBridge.OddCSection7PairCombinatorsBase
open PostTaoBridge.OddCSection7WallCoordinatesBase

noncomputable section
open Classical

theorem isWhiteC_of_wall_moat_step {c : ℤ} {n k l d_step : ℕ} (hk15 : 15 ≤ k) (hk : k ≤ n)
    (hc : c % 3 ≠ 0) {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) (hb : isBlackC c n k l ξ)
    (hc1 : pointVal2C c n k l ξ + 1 ≤ d_step) (hc19 : d_step ≤ pointVal2C c n k l ξ + 19) :
    isWhiteC c n (k - 2) (l + d_step) ξ := by
  set d := pointVal2C c n k l ξ
  set r := symRepAtC c n k l ξ
  have hr_eq : r = symRep (3 ^ k) (projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ l)) := by
    simp [r, symRepAtC, hk]
  have hd_eq : d = v2 r.natAbs := rfl
  have hrbd : |r| < (3 : ℤ) ^ (k - 12) := ((isBlackC_iff_symRepAtC c ξ).mp hb).2.2
  have hsmall : |r| < (3 : ℤ) ^ (k - 1) :=
    lt_of_lt_of_le hrbd (pow_le_pow_right₀ (by norm_num) (by omega))
  have hcw := black_canonical_wall_c (c := c) (n := n) (k := k) (l := l) (by omega) hk hc hξ
    (by simpa [hr_eq] using hsmall)
  dsimp only at hcw
  have hwall_eq : symRep (3 ^ k) (projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ (l + d))) =
      if 0 ≤ r then ((r.natAbs / 2 ^ d : ℕ) : ℤ) else -((r.natAbs / 2 ^ d : ℕ) : ℤ) := by
    simpa [hr_eq, hd_eq] using hcw.2.2
  set u := r.natAbs / 2 ^ d
  have hwall_odd : (symRep (3 ^ k) (projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ (l + d)))).natAbs % 2 = 1 := by
    rw [hwall_eq]
    have hna : (if 0 ≤ r then (u : ℤ) else -(u : ℤ)).natAbs = u := by split_ifs <;> simp
    rw [hna]; simpa [hr_eq, hd_eq, u] using hcw.1
  have hwall_bd : |symRep (3 ^ k) (projMod3Pow n k hk (ξ * (c : ZMod (3 ^ n)) * (halfMod3Pow n) ^ (l + d)))| < (3 : ℤ) ^ (k - 12) := by
    rw [hwall_eq]
    have habs : |(if 0 ≤ r then (u : ℤ) else -(u : ℤ))| = (u : ℤ) := by split_ifs <;> simp
    rw [habs]
    have hr_ne : r ≠ 0 := by rw [hr_eq]; exact symRep_unit_ne_zero_c (by omega) hk hc hξ
    have hfact : 2 ^ d * u = r.natAbs := two_pow_v2_mul_oddPartNat (Int.natAbs_pos.mpr hr_ne)
    have hunat : u ≤ r.natAbs := by
      rw [← hfact]; exact Nat.le_mul_of_pos_left u (Nat.one_le_pow d 2 (by omega))
    have hule : (u : ℤ) ≤ |r| := by rw [Int.abs_eq_natAbs]; exact_mod_cast hunat
    exact lt_of_le_of_lt hule hrbd
  have hwm := white_moat_right_of_wall_c c hk15 hk (show 1 ≤ d_step - d by omega)
    (show d_step - d ≤ 19 by omega) ξ hwall_odd hwall_bd
  have hl_eq : l + d + (d_step - d) = l + d_step := by omega
  rw [hl_eq] at hwm
  exact ⟨by omega, by omega, by rwa [show k - 2 - 12 = k - 14 by omega]⟩

theorem geomPairExpect_moat_skip_le_c (d : ℕ) :
    2 * geomPairExpect (fun e => if d + 20 ≤ e then (1 : ℝ) else 0) ≤
      geomPairExpect (fun e => if d + 1 ≤ e ∧ e ≤ d + 19 then (1 : ℝ) else 0) := by
  have hpt : ((d + 1 : ℝ) * (1 / 2 : ℝ) ^ (d + 2)) ≤
      geomPairExpect (fun e => if d + 1 ≤ e ∧ e ≤ d + 19 then (1 : ℝ) else 0) := by
    unfold geomPairExpect
    have hs : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
        (if d + 1 ≤ s + 2 ∧ s + 2 ≤ d + 19 then (1 : ℝ) else 0)) :=
      Summable.of_nonneg_of_le (fun s => by split_ifs <;> positivity) (fun s => by
        have h1 : (if d + 1 ≤ s + 2 ∧ s + 2 ≤ d + 19 then (1 : ℝ) else 0) ≤ 1 := by
          split_ifs <;> norm_num
        simpa using mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)))
        hasSum_pascalW_split_geom.summable
    simpa [show d + 1 ≤ d + 2 ∧ d + 2 ≤ d + 19 by omega] using
      hs.le_tsum d fun s _ => by split_ifs <;> positivity
  have htail : geomPairExpect (fun e => if d + 20 ≤ e then (1 : ℝ) else 0) ≤
      80 * (1 / 2 : ℝ) ^ 18 * ((d + 1 : ℝ) * (1 / 2 : ℝ) ^ (d + 2)) := by
    unfold geomPairExpect
    have hs_tail : Summable (fun s : ℕ => ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
        (if d + 20 ≤ s + 2 then (1 : ℝ) else 0)) :=
      Summable.of_nonneg_of_le (fun s => by split_ifs <;> positivity) (fun s => by
        have h1 : (if d + 20 ≤ s + 2 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        simpa using mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)))
        hasSum_pascalW_split_geom.summable
    have hshift :
        (∑' s : ℕ, ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) * (if d + 20 ≤ s + 2 then (1 : ℝ) else 0)) =
          ∑' u : ℕ, (((u + d + 18 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (u + d + 18 + 2) := by
      rw [← hs_tail.sum_add_tsum_nat_add (d + 18)]
      have hzero : ∑ s ∈ Finset.range (d + 18), ((s + 1 : ℝ) * (1 / 2 : ℝ) ^ (s + 2)) *
          (if d + 20 ≤ s + 2 then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun s hs => by
          rw [ite_eq_right (by have := Finset.mem_range.mp hs; omega), mul_zero]
      rw [hzero, zero_add]; congr 1; funext u
      rw [ite_eq_left (by omega : d + 20 ≤ u + (d + 18) + 2), mul_one,
        show u + (d + 18) = u + d + 18 by omega]
    rw [hshift]
    have hlin : ∀ u : ℕ, (((u + d + 18 : ℕ) : ℝ) + 1) ≤ (d + 1 : ℝ) * (20 * (3 / 2 : ℝ) ^ u) := by
      intro u
      have hu : (u : ℝ) + 19 ≤ 20 * (3 / 2 : ℝ) ^ u := by
        induction u with
        | zero => norm_num
        | succ u ih =>
          have hp : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ u := one_le_pow₀ (by norm_num)
          rw [Nat.cast_succ, pow_succ']; linarith
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) d]
    have hdom_sum : Summable (fun u : ℕ =>
        ((d + 1 : ℝ) * 20 * (1 / 2 : ℝ) ^ (d + 20)) * (3 / 4 : ℝ) ^ u) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hterm_le : ∀ u : ℕ,
        (((u + d + 18 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (u + d + 18 + 2) ≤
          ((d + 1 : ℝ) * 20 * (1 / 2 : ℝ) ^ (d + 20)) * (3 / 4 : ℝ) ^ u := fun u => by
      refine (mul_le_mul_of_nonneg_right (hlin u) (by positivity)).trans (le_of_eq ?_)
      have hpow_eq : (1 / 2 : ℝ) ^ (u + d + 18 + 2) = (1 / 2 : ℝ) ^ (d + 20) * (1 / 2 : ℝ) ^ u := by
        rw [show u + d + 18 + 2 = (d + 20) + u by omega, pow_add]
      have h34 : (3 / 2 : ℝ) ^ u * (1 / 2 : ℝ) ^ u = (3 / 4 : ℝ) ^ u := by rw [← mul_pow]; norm_num
      rw [hpow_eq]; calc
        ((d + 1 : ℝ) * (20 * (3 / 2 : ℝ) ^ u)) * ((1 / 2 : ℝ) ^ (d + 20) * (1 / 2 : ℝ) ^ u)
            = ((d + 1 : ℝ) * 20 * (1 / 2 : ℝ) ^ (d + 20)) * ((3 / 2 : ℝ) ^ u * (1 / 2 : ℝ) ^ u) := by ring
        _ = ((d + 1 : ℝ) * 20 * (1 / 2 : ℝ) ^ (d + 20)) * (3 / 4 : ℝ) ^ u := by rw [h34]
    have hs_lhs := Summable.of_nonneg_of_le (fun u => by positivity) hterm_le hdom_sum
    refine (hs_lhs.tsum_le_tsum hterm_le hdom_sum).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) ^ (d + 20) = (1 / 2 : ℝ) ^ 18 * (1 / 2 : ℝ) ^ (d + 2) by
        rw [show d + 20 = 18 + (d + 2) by omega, pow_add]]
    norm_num; ring_nf; exact le_rfl
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (d + 2)]

/-- Number of black-triangle right-wall exits `pointVal2C < d₁` along steps `j < cs.length - 1`. -/
def triangleExitCountC (c : ℤ) (n t L : ℕ) (ξ : ZMod (3 ^ n)) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | d₁ :: d₂ :: cs =>
    (if isBlackC c n (n - t) (L + 2) ξ ∧ pointVal2C c n (n - t) (L + 2) ξ < d₁ then 1 else 0) +
      triangleExitCountC c n (t + 2) (L + d₁) ξ (d₂ :: cs)

/-- Number of wall-moat skips `d₁ ≥ pointVal2C + 20` along black steps `j < cs.length - 1`. -/
def moatSkipCountC (c : ℤ) (n t L : ℕ) (ξ : ZMod (3 ^ n)) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | d₁ :: d₂ :: cs =>
    (if isBlackC c n (n - t) (L + 2) ξ ∧ pointVal2C c n (n - t) (L + 2) ξ + 20 ≤ d₁ then 1 else 0) +
      moatSkipCountC c n (t + 2) (L + d₁) ξ (d₂ :: cs)

/-- Number of white indices `1 ≤ j < cs.length`. -/
def whiteTailCountC (c : ℤ) (n t L : ℕ) (ξ : ZMod (3 ^ n)) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | d₁ :: d₂ :: cs =>
    (if isWhiteC c n (n - (t + 2)) (L + 2 + d₁) ξ then 1 else 0) +
      whiteTailCountC c n (t + 2) (L + d₁) ξ (d₂ :: cs)

theorem whiteTailCountC_le_whiteCountC (c : ℤ) (n t L : ℕ) (ξ : ZMod (3 ^ n)) (l : List ℕ) :
    whiteTailCountC c n t L ξ l ≤ whiteCountC c n t L ξ l := by
  induction l generalizing t L with
  | nil => simp [whiteTailCountC, whiteCountC]
  | cons d₁ rest ih =>
    cases rest with
    | nil => simp [whiteTailCountC, whiteCountC]
    | cons d₂ cs =>
      have hwc1 : whiteCountC c n t L ξ (d₁ :: d₂ :: cs) =
          (if isWhiteC c n (n - t) (L + 2) ξ then 1 else 0) +
            whiteCountC c n (t + 2) (L + d₁) ξ (d₂ :: cs) := rfl
      have hwc2 : whiteCountC c n (t + 2) (L + d₁) ξ (d₂ :: cs) =
          (if isWhiteC c n (n - (t + 2)) (L + d₁ + 2) ξ then 1 else 0) +
            whiteCountC c n (t + 2 + 2) (L + d₁ + d₂) ξ cs := rfl
      have hwt_eq : ∀ (t₀ L₀ : ℕ) (l₀ : List ℕ) (d₀ : ℕ),
          whiteTailCountC c n t₀ L₀ ξ (d₀ :: l₀) ≤ whiteCountC c n (t₀ + 2) (L₀ + d₀) ξ l₀ := by
        intro t₀ L₀ l₀
        induction l₀ generalizing t₀ L₀ with
        | nil => intro _; simp [whiteTailCountC, whiteCountC]
        | cons a₀ as₀ ihl =>
          intro d₀
          rw [whiteTailCountC, whiteCountC_cons, show L₀ + 2 + d₀ = L₀ + d₀ + 2 by omega]
          exact Nat.add_le_add_left (ihl (t₀ + 2) (L₀ + d₀) a₀) _
      have hsub := hwt_eq t L (d₂ :: cs) d₁
      omega

/-- Pointwise `{2, 1/2, 1}` supermartingale multiplier for odd-`c` wall-moat skips. -/
def moatMartingaleProdC (c : ℤ) (n t L : ℕ) (ξ : ZMod (3 ^ n)) : List ℕ → ℝ
  | [] => 1
  | [_] => 1
  | d₁ :: d₂ :: cs =>
    let stepMul : ℝ :=
      if isBlackC c n (n - t) (L + 2) ξ ∧ pointVal2C c n (n - t) (L + 2) ξ + 20 ≤ d₁ then 2
      else if isWhiteC c n (n - (t + 2)) (L + 2 + d₁) ξ then (1 / 2 : ℝ)
      else 1
    stepMul * moatMartingaleProdC c n (t + 2) (L + d₁) ξ (d₂ :: cs)

theorem moatMartingaleProdC_nonneg (c : ℤ) (n t L : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) :
    0 ≤ moatMartingaleProdC c n t L ξ cs := by
  induction cs generalizing t L with
  | nil => simp [moatMartingaleProdC]
  | cons d₁ rest ih =>
    cases rest with
    | nil => simp [moatMartingaleProdC]
    | cons d₂ cs =>
      simp only [moatMartingaleProdC]
      exact mul_nonneg (by split_ifs <;> norm_num) (ih (t + 2) (L + d₁))

theorem moatMartingaleProdC_le_two_pow (c : ℤ) (n t L : ℕ) (ξ : ZMod (3 ^ n)) (cs : List ℕ) :
    moatMartingaleProdC c n t L ξ cs ≤ (2 : ℝ) ^ cs.length := by
  induction cs generalizing t L with
  | nil => simp [moatMartingaleProdC]
  | cons d₁ rest ih =>
    cases rest with
    | nil => simp [moatMartingaleProdC]
    | cons d₂ cs =>
      simp only [moatMartingaleProdC]
      have h1 : (if isBlackC c n (n - t) (L + 2) ξ ∧ pointVal2C c n (n - t) (L + 2) ξ + 20 ≤ d₁
          then (2 : ℝ) else if isWhiteC c n (n - (t + 2)) (L + 2 + d₁) ξ then (1 / 2 : ℝ) else 1) ≤ 2 := by
        split_ifs <;> norm_num
      exact (mul_le_mul h1 (ih (t + 2) (L + d₁)) (moatMartingaleProdC_nonneg _ _ _ _ _ _) (by norm_num)).trans_eq
        (by simp only [List.length_cons, pow_succ'])

theorem geomPairTupleExpect_moatMartingaleC_le_one {c : ℤ} (hc : c % 3 ≠ 0)
    (n t L m : ℕ) (htm : t + 2 * m + 15 ≤ n) {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) :
    geomPairTupleExpect m (moatMartingaleProdC c n t L ξ) ≤ 1 := by
  induction m generalizing t L with
  | zero => simp [geomPairTupleExpect, moatMartingaleProdC]
  | succ m ih =>
    cases m with
    | zero =>
      simp only [geomPairTupleExpect]
      exact le_of_eq (by simpa [moatMartingaleProdC] using geomPairExpect_const_one)
    | succ m' =>
      set m₁ := m' + 1
      let stepFn : ℕ → ℝ := fun d =>
        if isBlackC c n (n - t) (L + 2) ξ ∧ pointVal2C c n (n - t) (L + 2) ξ + 20 ≤ d then 2
        else if isWhiteC c n (n - (t + 2)) (L + 2 + d) ξ then (1 / 2 : ℝ) else 1
      have hstep_bd : ∀ d, 2 ≤ d → 0 ≤ stepFn d ∧ stepFn d ≤ 2 := fun d _ => by
        dsimp [stepFn]; split_ifs <;> constructor <;> norm_num
      have hrec : ∀ d : ℕ, 2 ≤ d →
          geomPairTupleExpect m₁ (fun cs => moatMartingaleProdC c n t L ξ (d :: cs)) ≤ stepFn d := by
        intro d _
        have hcon : geomPairTupleExpect m₁ (fun cs => moatMartingaleProdC c n t L ξ (d :: cs)) =
            geomPairTupleExpect m₁ (fun cs => stepFn d * moatMartingaleProdC c n (t + 2) (L + d) ξ cs) :=
          geomPairTupleExpect_congr_len m₁ _ _ fun cs hlen _ => by
            cases cs with
            | nil => simp [m₁] at hlen
            | cons d₂ cs' => rfl
        rw [hcon, geomPairTupleExpect_mul_const]
        nlinarith [ih (t + 2) (L + d) (by omega), (hstep_bd d (by omega)).1]
      have hmono : geomPairTupleExpect (m₁ + 1) (moatMartingaleProdC c n t L ξ) ≤
          geomPairExpect stepFn := by
        simp only [geomPairTupleExpect]
        refine geomPairExpect_mono_of_bd (2 ^ (m₁ + 1))
          (fun _ _ => geomPairTupleExpect_nonneg fun _ _ _ => moatMartingaleProdC_nonneg _ _ _ _ _ _)
          hrec fun d hd => le_trans (hstep_bd d hd).2
            (by exact_mod_cast Nat.le_self_pow (by omega : m₁ + 1 ≠ 0) 2)
      refine le_trans hmono ?_
      by_cases hb : isBlackC c n (n - t) (L + 2) ξ
      · set d := pointVal2C c n (n - t) (L + 2) ξ
        have hwhite_moat : ∀ e, d + 1 ≤ e → e ≤ d + 19 → isWhiteC c n (n - (t + 2)) (L + 2 + e) ξ :=
          fun e h1 h19 => by
            have := isWhiteC_of_wall_moat_step (by omega) (Nat.sub_le n t) hc hξ hb h1 h19
            rwa [show n - t - 2 = n - (t + 2) by omega] at this
        have hstep_le : ∀ e, 2 ≤ e →
            stepFn e ≤ 1 + (if d + 20 ≤ e then (1 : ℝ) else 0) -
              (if d + 1 ≤ e ∧ e ≤ d + 19 then (1 / 2 : ℝ) else 0) := fun e _ => by
          dsimp [stepFn]
          by_cases h20 : d + 20 ≤ e
          · rw [ite_eq_left ⟨hb, h20⟩, ite_eq_left h20, ite_eq_right (by omega : ¬ (d + 1 ≤ e ∧ e ≤ d + 19))]
            norm_num
          · rw [ite_eq_right (fun h => h20 h.2), ite_eq_right h20]
            by_cases hm : d + 1 ≤ e ∧ e ≤ d + 19
            · rw [ite_eq_left (hwhite_moat e hm.1 hm.2), ite_eq_left hm]; norm_num
            · rw [ite_eq_right hm]; split_ifs <;> norm_num
        have hmono2 := geomPairExpect_mono_of_bd 2 (fun e he => (hstep_bd e he).1) hstep_le
          (fun _ _ => by split_ifs <;> norm_num)
        have hskip_bd : geomPairExpect (fun e => (1 : ℝ) + (if d + 20 ≤ e then (1 : ℝ) else 0)) =
            1 + geomPairExpect (fun e => if d + 20 ≤ e then (1 : ℝ) else 0) := by
          rw [geomPairExpect_add_of_bd 1 (fun _ _ => ⟨by norm_num, by norm_num⟩)
            (fun _ _ => by split_ifs <;> constructor <;> norm_num), geomPairExpect_const_val]
        have hadd_split :
            geomPairExpect (fun e => 1 + (if d + 20 ≤ e then (1 : ℝ) else 0)) =
              geomPairExpect (fun e => 1 + (if d + 20 ≤ e then (1 : ℝ) else 0) -
                  (if d + 1 ≤ e ∧ e ≤ d + 19 then (1 / 2 : ℝ) else 0)) +
                geomPairExpect (fun e => if d + 1 ≤ e ∧ e ≤ d + 19 then (1 / 2 : ℝ) else 0) := by
          have heq : (fun e => (1 : ℝ) + (if d + 20 ≤ e then (1 : ℝ) else 0)) =
              fun e => (1 + (if d + 20 ≤ e then (1 : ℝ) else 0) -
                  (if d + 1 ≤ e ∧ e ≤ d + 19 then (1 / 2 : ℝ) else 0)) +
                (if d + 1 ≤ e ∧ e ≤ d + 19 then (1 / 2 : ℝ) else 0) := by ext e; ring
          rw [heq, geomPairExpect_add_of_bd 2
            (fun _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)
            (fun _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩)]
        have hhalf_eq : geomPairExpect (fun e => if d + 1 ≤ e ∧ e ≤ d + 19 then (1 / 2 : ℝ) else 0) =
            (1 / 2 : ℝ) * geomPairExpect (fun e => if d + 1 ≤ e ∧ e ≤ d + 19 then (1 : ℝ) else 0) := by
          rw [← geomPairExpect_mul_left]; congr 1; funext e; split_ifs <;> ring
        linarith [geomPairExpect_moat_skip_le_c d]
      · exact geomPairExpect_le_const 1 zero_le_one stepFn fun e he =>
          ⟨(hstep_bd e he).1, by dsimp [stepFn]; rw [ite_eq_right fun h => hb h.1]; split_ifs <;> norm_num⟩

theorem geomPairTupleExpect_whiteLt_moat_tail_c {c : ℤ} (hc : c % 3 ≠ 0)
    (n t L m R B : ℕ) (htm : t + 2 * m + 15 ≤ n) {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) :
    geomPairTupleExpect m (fun cs =>
        if whiteCountC c n t L ξ cs < R ∧ R + B ≤ moatSkipCountC c n t L ξ cs then (1 : ℝ) else 0) ≤
      (1 / 2 : ℝ) ^ B := by
  have hmart := geomPairTupleExpect_moatMartingaleC_le_one hc n t L m htm hξ
  have hprod_lb : ∀ (t' L' : ℕ) (l : List ℕ),
      (2 : ℝ) ^ (moatSkipCountC c n t' L' ξ l) *
          (1 / 2 : ℝ) ^ (whiteTailCountC c n t' L' ξ l) ≤
        moatMartingaleProdC c n t' L' ξ l := by
    intro t' L' l
    induction l generalizing t' L' with
    | nil => simp [moatMartingaleProdC, moatSkipCountC, whiteTailCountC]
    | cons d₁ rest ih =>
      cases rest with
      | nil => simp [moatMartingaleProdC, moatSkipCountC, whiteTailCountC]
      | cons d₂ cs' =>
        have ih' := ih (t' + 2) (L' + d₁)
        rw [moatSkipCountC, whiteTailCountC, moatMartingaleProdC]
        set d' := pointVal2C c n (n - t') (L' + 2) ξ
        by_cases hskip : isBlackC c n (n - t') (L' + 2) ξ ∧ d' + 20 ≤ d₁
        · rw [ite_eq_left hskip, ite_eq_left hskip]
          have hhalf : (1 / 2 : ℝ) ^ ((if isWhiteC c n (n - (t' + 2)) (L' + 2 + d₁) ξ then 1 else 0) +
              whiteTailCountC c n (t' + 2) (L' + d₁) ξ (d₂ :: cs')) ≤
              (1 / 2 : ℝ) ^ whiteTailCountC c n (t' + 2) (L' + d₁) ξ (d₂ :: cs') :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left _ _)
          rw [add_comm 1 _, pow_add, pow_one]
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (moatSkipCountC c n (t' + 2) (L' + d₁) ξ (d₂ :: cs'))]
        · rw [ite_eq_right hskip, ite_eq_right hskip, zero_add]
          by_cases hwn : isWhiteC c n (n - (t' + 2)) (L' + 2 + d₁) ξ
          · rw [ite_eq_left hwn, ite_eq_left hwn, add_comm 1 _, pow_add, pow_one]; nlinarith
          · rw [ite_eq_right hwn, ite_eq_right hwn, zero_add, one_mul]; exact ih'
  have hpoint : ∀ cs, cs.length = m → (∀ d ∈ cs, 2 ≤ d) →
      (if whiteCountC c n t L ξ cs < R ∧ R + B ≤ moatSkipCountC c n t L ξ cs then (1 : ℝ) else 0) ≤
        (1 / 2 : ℝ) ^ B * moatMartingaleProdC c n t L ξ cs := fun cs _ _ => by
    by_cases hcond : whiteCountC c n t L ξ cs < R ∧ R + B ≤ moatSkipCountC c n t L ξ cs
    · rw [ite_eq_left hcond]
      have hhalf_ge : (1 / 2 : ℝ) ^ R ≤ (1 / 2 : ℝ) ^ whiteTailCountC c n t L ξ cs :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (le_trans (whiteTailCountC_le_whiteCountC c n t L ξ cs) hcond.1.le)
      have h2_ge : (2 : ℝ) ^ (R + B) ≤ (2 : ℝ) ^ moatSkipCountC c n t L ξ cs :=
        pow_le_pow_right₀ (by norm_num) hcond.2
      have hbase : (2 : ℝ) ^ (R + B) * (1 / 2 : ℝ) ^ R = (2 : ℝ) ^ B := by
        rw [pow_add]
        calc (2 : ℝ) ^ R * (2 : ℝ) ^ B * (1 / 2 : ℝ) ^ R
            = ((2 : ℝ) * (1 / 2)) ^ R * (2 : ℝ) ^ B := by rw [mul_pow]; ring
          _ = (2 : ℝ) ^ B := by norm_num
      have hprod2 : (2 : ℝ) ^ B ≤ moatMartingaleProdC c n t L ξ cs :=
        (hbase ▸ mul_le_mul h2_ge hhalf_ge (by positivity) (by positivity)).trans (hprod_lb t L cs)
      have h12 : (1 / 2 : ℝ) ^ B * (2 : ℝ) ^ B = 1 := by rw [← mul_pow]; norm_num
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) B]
    · rw [ite_eq_right hcond]; exact mul_nonneg (by positivity) (moatMartingaleProdC_nonneg _ _ _ _ _ _)
  have hmono :
      geomPairTupleExpect m (fun cs =>
          if whiteCountC c n t L ξ cs < R ∧ R + B ≤ moatSkipCountC c n t L ξ cs then (1 : ℝ) else 0) ≤
        geomPairTupleExpect m (fun cs => (1 / 2 : ℝ) ^ B * moatMartingaleProdC c n t L ξ cs) :=
    geomPairTupleExpect_mono_of_bd m ((2 : ℝ) ^ m) _ _
      (fun _ _ _ => by split_ifs <;> norm_num) hpoint fun cs hlen _ =>
      (mul_le_mul (pow_le_one₀ (by norm_num) (by norm_num))
        (hlen ▸ moatMartingaleProdC_le_two_pow c n t L ξ cs)
        (moatMartingaleProdC_nonneg _ _ _ _ _ _) (by positivity)).trans_eq (one_mul _)
  rw [geomPairTupleExpect_mul_const] at hmono
  exact hmono.trans (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) B])

theorem triangleExitCountC_le_two_add_white_add_moat {c : ℤ} (hc : c % 3 ≠ 0)
    (n t L : ℕ) {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val)
    (cs : List ℕ) (htm : t + 2 * cs.length + 15 ≤ n) :
    triangleExitCountC c n t L ξ cs ≤ 2 + whiteCountC c n t L ξ cs + moatSkipCountC c n t L ξ cs := by
  have htail : ∀ (t' L' : ℕ) (l : List ℕ), t' + 2 * l.length + 15 ≤ n →
      triangleExitCountC c n t' L' ξ l ≤ whiteTailCountC c n t' L' ξ l + moatSkipCountC c n t' L' ξ l := by
    intro t' L' l htl
    induction l generalizing t' L' with
    | nil => simp [triangleExitCountC, whiteTailCountC, moatSkipCountC]
    | cons d₁ rest ih =>
      cases rest with
      | nil => simp [triangleExitCountC, whiteTailCountC, moatSkipCountC]
      | cons d₂ cs' =>
        have ih' := ih (t' + 2) (L' + d₁) (by simp only [List.length_cons] at htl ⊢; omega)
        rw [triangleExitCountC, whiteTailCountC, moatSkipCountC]
        by_cases hex : isBlackC c n (n - t') (L' + 2) ξ ∧ pointVal2C c n (n - t') (L' + 2) ξ < d₁
        · rw [ite_eq_left hex]
          by_cases h20 : pointVal2C c n (n - t') (L' + 2) ξ + 20 ≤ d₁
          · simp only [hex.1, h20, and_self, ↓reduceIte]; omega
          · have hw : isWhiteC c n (n - (t' + 2)) (L' + 2 + d₁) ξ := by
              have hwm := isWhiteC_of_wall_moat_step (by simp only [List.length_cons] at htl; omega)
                (Nat.sub_le n t') hc hξ hex.1
                (by omega : pointVal2C c n (n - t') (L' + 2) ξ + 1 ≤ d₁)
                (by omega : d₁ ≤ pointVal2C c n (n - t') (L' + 2) ξ + 19)
              rwa [show n - t' - 2 = n - (t' + 2) by omega] at hwm
            rw [ite_eq_left hw, ite_eq_right fun h => h20 h.2]; omega
        · rw [ite_eq_right hex, zero_add]; omega
  exact (htail t L cs htm).trans (by have := whiteTailCountC_le_whiteCountC c n t L ξ cs; omega)

/-- **Odd-`c` Tao (2022) Lemma 7.9:** if `2 + 2 * R₀ + B ≤ K₀`, the probability that
`whiteCountC < R₀` while experiencing `≥ K₀` black-triangle wall exits is at most `(1 / 2) ^ B`. -/
theorem tao_lemma_7_9_many_triangles_white_c {c : ℤ} (hc : c % 3 ≠ 0)
    (n t L m R₀ K₀ B : ℕ) (htm : t + 2 * m + 15 ≤ n) (hK : 2 + 2 * R₀ + B ≤ K₀)
    {ξ : ZMod (3 ^ n)} (hξ : ¬ 3 ∣ ξ.val) :
    geomPairTupleExpect m (fun cs =>
        if whiteCountC c n t L ξ cs < R₀ ∧ K₀ ≤ triangleExitCountC c n t L ξ cs then (1 : ℝ) else 0) ≤
      (1 / 2 : ℝ) ^ B := by
  have hmono :
      geomPairTupleExpect m (fun cs =>
          if whiteCountC c n t L ξ cs < R₀ ∧ K₀ ≤ triangleExitCountC c n t L ξ cs then (1 : ℝ) else 0) ≤
        geomPairTupleExpect m (fun cs =>
          if whiteCountC c n t L ξ cs < R₀ ∧ R₀ + B ≤ moatSkipCountC c n t L ξ cs then (1 : ℝ) else 0) :=
    geomPairTupleExpect_mono_of_bd m 1 _ _
      (fun _ _ _ => by split_ifs <;> norm_num)
      (fun cs hlen _ => by
        by_cases hcond : whiteCountC c n t L ξ cs < R₀ ∧ K₀ ≤ triangleExitCountC c n t L ξ cs
        · rw [ite_eq_left hcond]
          have htri := triangleExitCountC_le_two_add_white_add_moat hc n t L hξ cs (by rwa [hlen])
          rw [ite_eq_left ⟨hcond.1, by omega⟩]
        · rw [ite_eq_right hcond]; split_ifs <;> norm_num)
      (fun _ _ _ => by split_ifs <;> norm_num)
  exact hmono.trans (geomPairTupleExpect_whiteLt_moat_tail_c hc n t L m R₀ B htm hξ)

end
end PostTaoBridge.OddCSection7Lemma79Base

/- APAF Bioinformatics | OddCSection7Lemma79Base.lean | Approved | 2026-12-26 -/
