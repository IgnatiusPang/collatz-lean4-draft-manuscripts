/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCSection7Proposition117Core

/-!
# Odd-`c` Twisted Proposition 7.1 (`syracTwistedShiftCharC`)

Establishes the odd-`c` twisted renewal supermartingale bound uniformly over all real halving-sum
twists `θ : ℝ`, reusing `OddCSection7PairExpectationBase` (`geomExpect_norm_le_one`,
`norm_geomExpect_pair_le_diag`), `OddCSection7WhiteContractionCore` (`geomPairFactorC`,
`geomPairExpect_white_step_c`, `geomPairExpect_nonwhite_step_c`, `stdChar_mul_three_pow_proj_eq`),
and `OddCSection7Proposition117Core` (`geomTupleExpect_append_c`) with zero duplicated helpers:

1. `syracTwistedShiftCharC` & `norm_syracTwistedShiftCharC_le_one`.
2. `syracTwistedCharAtC_norm_le_shift`: `‖syracTwistedCharAtC c θ N m ξ‖ ≤ ‖syracTwistedShiftCharC c θ N 0 0 N ξ‖` for `N ≤ m`.
3. `syracTwistedShiftCharC_pair_le_expect`: pair-sum diagonal phase invariance factors out `exp(i * θ * (s + 2))`.
4. `tao_twisted_proposition_7_1_c`: `‖syracTwistedShiftCharC c θ n t L (2 * m + rem) ξ‖ ≤ whiteBeta ^ R + ℙ(whiteCountC < R)`.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCTwistedProposition71Base

open scoped BigOperators
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCSyracuseValuationCylindersCore
open PostTaoBridge.OddCSection7TriangleGeometryBase
open PostTaoBridge.OddCSection7PairExpectationBase
open PostTaoBridge.OddCSection7WhiteContractionCore
open PostTaoBridge.OddCSection7PairCombinatorsBase
open PostTaoBridge.OddCSection7Proposition117Core

noncomputable section
open Classical

/-- Shifted `len`-step odd-`c` Syracuse characteristic function twisted by `exp(i * θ * l.sum)`. -/
def syracTwistedShiftCharC (c : ℤ) (θ : ℝ) (n t L len : ℕ) (ξ : ZMod (3 ^ n)) : ℂ :=
  geomTupleExpect len (fun l =>
    Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) *
      stdChar (3 ^ n) (ξ * (3 : ZMod (3 ^ n)) ^ t * (halfMod3Pow n) ^ L *
        syracIterOffsetC (c : ZMod (3 ^ n)) (halfMod3Pow n) l))

theorem exp_twist_add_c (θ : ℝ) (a b : ℕ) :
    Complex.exp (((θ * ((a + b : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((θ * (a : ℝ) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((θ * (b : ℝ) : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem norm_syracTwistedShiftCharC_le_one (c : ℤ) (θ : ℝ) (n t L len : ℕ) (ξ : ZMod (3 ^ n)) :
    ‖syracTwistedShiftCharC c θ n t L len ξ‖ ≤ 1 :=
  geomTupleExpect_norm_le_one len _ fun _ _ _ => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, norm_stdChar, one_mul]

theorem syracTwistedCharAtC_norm_le_shift (c : ℤ) (θ : ℝ) {N m : ℕ} (hNm : N ≤ m)
    (ξ : ZMod (3 ^ N)) :
    ‖syracTwistedCharAtC c θ N m ξ‖ ≤ ‖syracTwistedShiftCharC c θ N 0 0 N ξ‖ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hNm
  let tailTwist : ℂ := geomTupleExpect r (fun l₂ =>
    Complex.exp (((θ * (l₂.sum : ℝ) : ℝ) : ℂ) * Complex.I))
  have htail_bd : ‖tailTwist‖ ≤ 1 :=
    geomTupleExpect_norm_le_one r _ fun _ _ _ => le_of_eq (Complex.norm_exp_ofReal_mul_I _)
  have hfac : syracTwistedCharAtC c θ N (N + r) ξ =
      syracTwistedShiftCharC c θ N 0 0 N ξ * tailTwist := by
    unfold syracTwistedCharAtC syracTwistedShiftCharC
    rw [geomTupleExpect_append_c N r _]
    have hcongr :
        geomTupleExpect N (fun l₁ => geomTupleExpect r (fun l₂ =>
          Complex.exp (((θ * ((l₁ ++ l₂).sum : ℝ) : ℝ) : ℂ) * Complex.I) *
            stdChar (3 ^ N) (ξ * syracIterOffsetC (c : ZMod (3 ^ N)) (halfMod3Pow N) (l₁ ++ l₂)))) =
        geomTupleExpect N (fun l₁ => tailTwist *
          (Complex.exp (((θ * (l₁.sum : ℝ) : ℝ) : ℂ) * Complex.I) *
            stdChar (3 ^ N) (ξ * (3 : ZMod (3 ^ N)) ^ 0 * (halfMod3Pow N) ^ 0 *
              syracIterOffsetC (c : ZMod (3 ^ N)) (halfMod3Pow N) l₁))) := by
      refine geomTupleExpect_congr_len N _ _ fun l₁ hl₁ _ => ?_
      have h3z : ((3 : ZMod (3 ^ N)) ^ N) = 0 := by
        rw [show (3 : ZMod (3 ^ N)) ^ N = ((3 ^ N : ℕ) : ZMod (3 ^ N)) by push_cast; rfl,
          ZMod.natCast_self]
      have hin :
          (fun l₂ : List ℕ =>
            Complex.exp (((θ * ((l₁ ++ l₂).sum : ℝ) : ℝ) : ℂ) * Complex.I) *
              stdChar (3 ^ N) (ξ * syracIterOffsetC (c : ZMod (3 ^ N)) (halfMod3Pow N) (l₁ ++ l₂))) =
          fun l₂ =>
            (Complex.exp (((θ * (l₁.sum : ℝ) : ℝ) : ℂ) * Complex.I) *
              stdChar (3 ^ N) (ξ * (3 : ZMod (3 ^ N)) ^ 0 * (halfMod3Pow N) ^ 0 *
                syracIterOffsetC (c : ZMod (3 ^ N)) (halfMod3Pow N) l₁)) *
              Complex.exp (((θ * (l₂.sum : ℝ) : ℝ) : ℂ) * Complex.I) := by
        funext l₂
        rw [List.sum_append, exp_twist_add_c, syracIterOffsetC_eq_mul, syracIterOffsetC_eq_mul,
          syracIterOffset_append, hl₁]
        simp [h3z]; ring
      rw [hin, geomTupleExpect_mul_left]; dsimp [tailTwist]; ring
    rw [hcongr, geomTupleExpect_mul_left, mul_comm]
  rw [hfac, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) htail_bd

/-- Pair-sum diagonal phase invariance for odd-`c` twisted characteristic functions. -/
theorem syracTwistedShiftCharC_pair_le_expect (c : ℤ) (θ : ℝ) (n t L m rem : ℕ) (ht : t ≤ n)
    (ξ : ZMod (3 ^ n)) :
    ‖syracTwistedShiftCharC c θ n t L (2 * (m + 1) + rem) ξ‖ ≤
      geomPairExpect (fun d => geomPairFactorC c n (n - t) L d ξ *
        ‖syracTwistedShiftCharC c θ n (t + 2) (L + d) (2 * m + rem) ξ‖) := by
  let cZ : ZMod (3 ^ n) := (c : ZMod (3 ^ n))
  let F : ℕ → ℕ → ℂ := fun a₁ a₂ =>
    Complex.exp (((θ * ((a₁ + a₂ : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
      stdChar (3 ^ n) (ξ * cZ * (3 : ZMod (3 ^ n)) ^ t * (halfMod3Pow n) ^ (L + a₁)) *
      stdChar (3 ^ n) (ξ * cZ * (3 : ZMod (3 ^ n)) ^ (t + 1) * (halfMod3Pow n) ^ (L + a₁ + a₂)) *
      syracTwistedShiftCharC c θ n (t + 2) (L + a₁ + a₂) (2 * m + rem) ξ
  have hdecomp :
      syracTwistedShiftCharC c θ n t L (2 * (m + 1) + rem) ξ =
        geomExpect (fun a₁ => geomExpect (fun a₂ => F a₁ a₂)) := by
    unfold syracTwistedShiftCharC
    rw [show 2 * (m + 1) + rem = ((2 * m + rem) + 1) + 1 by omega]
    simp only [geomTupleExpect]
    congr 1; funext a₁; congr 1; funext a₂
    have hcongr :
        geomTupleExpect (2 * m + rem) (fun l =>
          Complex.exp (((θ * ((a₁ :: a₂ :: l).sum : ℝ) : ℝ) : ℂ) * Complex.I) *
            stdChar (3 ^ n) (ξ * 3 ^ t * (halfMod3Pow n) ^ L *
              syracIterOffsetC cZ (halfMod3Pow n) (a₁ :: a₂ :: l))) =
        geomTupleExpect (2 * m + rem) (fun l =>
          (Complex.exp (((θ * ((a₁ + a₂ : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
            stdChar (3 ^ n) (ξ * cZ * 3 ^ t * (halfMod3Pow n) ^ (L + a₁)) *
            stdChar (3 ^ n) (ξ * cZ * 3 ^ (t + 1) * (halfMod3Pow n) ^ (L + a₁ + a₂))) *
            (Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) *
              stdChar (3 ^ n) (ξ * 3 ^ (t + 2) * (halfMod3Pow n) ^ (L + a₁ + a₂) *
                syracIterOffsetC cZ (halfMod3Pow n) l))) := by
      refine geomTupleExpect_congr_len (2 * m + rem) _ _ fun l _ _ => ?_
      have : NeZero (3 ^ n) := ⟨pow_ne_zero n (by norm_num)⟩
      have hch : stdChar (3 ^ n) (ξ * 3 ^ t * (halfMod3Pow n) ^ L *
            syracIterOffsetC cZ (halfMod3Pow n) (a₁ :: a₂ :: l)) =
          stdChar (3 ^ n) (ξ * cZ * 3 ^ t * (halfMod3Pow n) ^ (L + a₁)) *
            stdChar (3 ^ n) (ξ * cZ * 3 ^ (t + 1) * (halfMod3Pow n) ^ (L + a₁ + a₂)) *
            stdChar (3 ^ n) (ξ * 3 ^ (t + 2) * (halfMod3Pow n) ^ (L + a₁ + a₂) *
              syracIterOffsetC cZ (halfMod3Pow n) l) := by
        rw [← stdChar_add, ← stdChar_add]; congr 1
        simp only [syracIterOffsetC, pow_add, pow_succ]; ring
      rw [show (a₁ :: a₂ :: l).sum = (a₁ + a₂) + l.sum by simp [List.sum_cons, add_assoc],
        exp_twist_add_c, hch]; ring
    rw [hcongr, geomTupleExpect_mul_left]; rfl
  have hF_bd : ∀ a₁ a₂, ‖F a₁ a₂‖ ≤ 1 := fun a₁ a₂ => by
    dsimp [F]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
      norm_stdChar, norm_stdChar, one_mul, one_mul, one_mul]
    exact norm_syracTwistedShiftCharC_le_one c θ n (t + 2) (L + a₁ + a₂) (2 * m + rem) ξ
  have hpair_bd := norm_geomExpect_pair_le_diag F hF_bd
  rw [← hdecomp] at hpair_bd
  refine hpair_bd.trans_eq ?_
  unfold geomPairExpect; congr 1; funext s
  have hsum_eq : ∑ i ∈ Finset.range (s + 1), F (i + 1) (s + 1 - i) =
      (Complex.exp (((θ * ((s + 2 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
        stdChar (3 ^ n) (ξ * cZ * (3 : ZMod (3 ^ n)) ^ (t + 1) * (halfMod3Pow n) ^ (L + (s + 2))) *
        syracTwistedShiftCharC c θ n (t + 2) (L + (s + 2)) (2 * m + rem) ξ) *
        ∑ i ∈ Finset.range (s + 1),
          stdChar (3 ^ (n - t))
            (projMod3Pow n (n - t) (Nat.sub_le n t) (ξ * cZ * (halfMod3Pow n) ^ (L + i + 1))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt : i < s + 1 := Finset.mem_range.mp hi
    have hst : stdChar (3 ^ n) (ξ * cZ * (3 : ZMod (3 ^ n)) ^ t * (halfMod3Pow n) ^ (L + (i + 1))) =
        stdChar (3 ^ (n - t))
          (projMod3Pow n (n - t) (Nat.sub_le n t) (ξ * cZ * (halfMod3Pow n) ^ (L + i + 1))) := by
      rw [show ξ * cZ * (3 : ZMod (3 ^ n)) ^ t * (halfMod3Pow n) ^ (L + (i + 1)) =
        (3 : ZMod (3 ^ n)) ^ t * (ξ * cZ * (halfMod3Pow n) ^ (L + i + 1)) by rw [add_assoc]; ring]
      exact stdChar_mul_three_pow_proj_eq ht _
    dsimp [F]
    rw [show (i + 1) + (s + 1 - i) = s + 2 by omega,
      show L + (i + 1) + (s + 1 - i) = L + (s + 2) by omega, hst]; ring
  rw [hsum_eq, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
    norm_stdChar, one_mul, one_mul]
  have hk_le : n - t ≤ n := Nat.sub_le n t
  have hgf : geomPairFactorC c n (n - t) L (s + 2) ξ =
      ((s + 1 : ℝ)⁻¹) * ‖∑ i ∈ Finset.range (s + 1),
        stdChar (3 ^ (n - t)) (projMod3Pow n (n - t) hk_le (ξ * cZ * (halfMod3Pow n) ^ (L + i + 1)))‖ := by
    unfold geomPairFactorC
    rw [ite_eq_right (by omega), dite_eq_left hk_le,
      show ((s + 2 : ℕ) : ℝ) - 1 = (s : ℝ) + 1 by push_cast; ring,
      show s + 2 - 1 = s + 1 by omega]
  dsimp only; rw [hgf]; field_simp [show (s + 1 : ℝ) ≠ 0 by positivity]

/-- **Odd-`c` Twisted Proposition 7.1:** uniformly over all `θ : ℝ`,
`‖syracTwistedShiftCharC c θ n t L (2 * m + rem) ξ‖ ≤ whiteBeta ^ R + ℙ(whiteCountC < R)`. -/
theorem tao_twisted_proposition_7_1_c (c : ℤ) (θ : ℝ) (n t L m rem R : ℕ) (htm : t + 2 * m ≤ n)
    (ξ : ZMod (3 ^ n)) :
    ‖syracTwistedShiftCharC c θ n t L (2 * m + rem) ξ‖ ≤
      whiteBeta ^ R +
        geomPairTupleExpect m (fun cs => if whiteCountC c n t L ξ cs < R then 1 else 0) := by
  induction m generalizing t L R with
  | zero =>
    have hbd1 := norm_syracTwistedShiftCharC_le_one c θ n t L (2 * 0 + rem) ξ
    cases R with
    | zero =>
      simp only [pow_zero]
      linarith [geomPairTupleExpect_nonneg (m := 0)
        (G := fun cs => if whiteCountC c n t L ξ cs < 0 then (1 : ℝ) else 0)
        fun _ _ _ => by split_ifs <;> norm_num]
    | succ R' =>
      simp only [geomPairTupleExpect, whiteCountC, Nat.zero_lt_succ, ↓reduceIte]
      linarith [pow_nonneg whiteBeta_pos_lt_one.1.le (R' + 1)]
  | succ m ih =>
    cases R with
    | zero =>
      simp only [pow_zero]
      linarith [norm_syracTwistedShiftCharC_le_one c θ n t L (2 * (m + 1) + rem) ξ,
        geomPairTupleExpect_nonneg (m := m + 1)
          (G := fun cs => if whiteCountC c n t L ξ cs < 0 then (1 : ℝ) else 0)
          fun _ _ _ => by split_ifs <;> norm_num]
    | succ R' =>
      have hpair := syracTwistedShiftCharC_pair_le_expect c θ n t L m rem (by omega) ξ
      let rest : ℕ → ℝ := fun d => ‖syracTwistedShiftCharC c θ n (t + 2) (L + d) (2 * m + rem) ξ‖
      let ind : ℕ → ℝ := fun d => geomPairTupleExpect m
        (fun cs => if whiteCountC c n t L ξ (d :: cs) < R' + 1 then 1 else 0)
      have hrest_bd : ∀ d, 2 ≤ d → 0 ≤ rest d ∧ rest d ≤ 1 := fun d _ =>
        ⟨norm_nonneg _, norm_syracTwistedShiftCharC_le_one c θ n (t + 2) (L + d) (2 * m + rem) ξ⟩
      have hind_bd : ∀ d, 2 ≤ d → 0 ≤ ind d ∧ ind d ≤ 1 := fun d _ =>
        ⟨geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num,
         geomPairTupleExpect_le_const m 1 (by norm_num) _
           fun _ _ _ => by split_ifs <;> constructor <;> norm_num⟩
      change ‖syracTwistedShiftCharC c θ n t L (2 * (m + 1) + rem) ξ‖ ≤
        geomPairExpect (fun d => geomPairFactorC c n (n - t) L d ξ * rest d) at hpair
      change ‖syracTwistedShiftCharC c θ n t L (2 * (m + 1) + rem) ξ‖ ≤
        whiteBeta ^ (R' + 1) + geomPairExpect ind
      by_cases hw : isWhiteC c n (n - t) (L + 2) ξ
      · rcases hw with ⟨hk_le, hk13, hwhite⟩
        refine hpair.trans
          (geomPairExpect_white_step_c c hk_le hk13 ξ hwhite rest ind hrest_bd hind_bd fun s => ?_)
        have hrec := ih (t + 2) (L + (s + 2)) R' (by omega)
        have hcongr : geomPairTupleExpect m
            (fun cs => if whiteCountC c n (t + 2) (L + (s + 2)) ξ cs < R' then (1 : ℝ) else 0) =
            ind (s + 2) := by
          dsimp [ind]; refine geomPairTupleExpect_congr_len m _ _ fun cs _ _ => ?_
          rw [whiteCountC_cons, show (if isWhiteC c n (n - t) (L + 2) ξ then (1 : ℕ) else 0) = 1 from
            if_pos ⟨hk_le, hk13, hwhite⟩]
          split_ifs <;> first | rfl | omega
        rwa [hcongr] at hrec
      · refine hpair.trans
          (geomPairExpect_nonwhite_step_c c ξ rest ind hrest_bd hind_bd fun s => ?_)
        have hrec := ih (t + 2) (L + (s + 2)) (R' + 1) (by omega)
        have hcongr : geomPairTupleExpect m
            (fun cs => if whiteCountC c n (t + 2) (L + (s + 2)) ξ cs < R' + 1 then (1 : ℝ) else 0) =
            ind (s + 2) := by
          dsimp [ind]; refine geomPairTupleExpect_congr_len m _ _ fun cs _ _ => ?_
          rw [whiteCountC_cons, show (if isWhiteC c n (n - t) (L + 2) ξ then (1 : ℕ) else 0) = 0 from
            if_neg hw, zero_add]
        rwa [hcongr] at hrec

end
end PostTaoBridge.OddCTwistedProposition71Base

/- APAF Bioinformatics | OddCTwistedProposition71Base.lean | Approved | 2026-12-26 -/
