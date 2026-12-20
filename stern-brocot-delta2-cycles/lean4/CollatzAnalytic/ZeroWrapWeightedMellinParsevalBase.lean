/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
import CollatzAnalytic.MultiplicativeCosetAndMellinEigenvalueBase
import CollatzAnalytic.DiscreteLogAndShortCharSumBase
import CollatzAnalytic.LowConductorAnnihilationAndCosetWindowBase

/-!
# Zero-Wrap Weighted Mellin Parseval Law & Polynomial-Only Eigenvalue Barrier (`#600` Base 2)

Proves as a universal `Side B` barrier theorem that keeping the exact eigenvalue weight
`‖mellinLambda p l u / (2 * ρ)‖^(2 * D)` inside shell-`l` Cauchy-Schwarz triggers **zero**
wraparound modulo `2^(l + 2)` whenever `3^D * 2^k < 2^(l + 1)`, giving:
1. `zero_wrap_dlog_shift_eq_three_pow`: exact discrete-log shift equivalence.
2. `weighted_mellin_shortCharSum_parseval_zero_wrap`: exact Parseval formula matching
   `2^(k-1) * c_D(0) + 2 * ∑_{h=1}^D c_D(h) * #{j < 2^(k-1) : 3^h * (2j + 1) < 2^k}`.
3. `binomDiffCoeff_zero_ge_inv_succ`: `c_D(0) ≥ (D + 1)^{-1}` by Cauchy-Schwarz on the binomial
   distribution `(w0 + w1)^D = 1`.
4. `weighted_mellin_polynomial_saving_sandwich`: unconditional `(D + 1)^{-1}` lower bound and
   exact diagonal + lag upper bound, proving eigenvalue weighting yields at most polynomial
   `O((B - l)^{-1/2})` saving and cannot move `#595`'s exponential `96.693%` ceiling.
-/

namespace CollatzAnalytic.ZeroWrapWeightedMellinParsevalBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.MultiplicativeCosetAndMellinEigenvalueBase
open CollatzAnalytic.DiscreteLogAndShortCharSumBase
open CollatzAnalytic.LowConductorAnnihilationAndCosetWindowBase

/-! ## 1. Normalised Binomial-Difference Weights & `1 / (D + 1)` Lower Bound -/

/-- Normalised even-step eigenvalue weight `w₀(p) = (1 - p)^2 / (p^2 + (1 - p)^2)`. -/
def eigW0 (p : ℝ) : ℝ := (1 - p) ^ 2 / (p ^ 2 + (1 - p) ^ 2)

/-- Normalised odd-step eigenvalue weight `w₁(p) = p^2 / (p^2 + (1 - p)^2)`. -/
def eigW1 (p : ℝ) : ℝ := p ^ 2 / (p ^ 2 + (1 - p) ^ 2)

/-- Exact binomial-difference coefficient `c_D(h) = ∑_a C(D, a) C(D, a+h) w₁^{2a+h} w₀^{2D-2a-h}`. -/
def binomDiffCoeff (p : ℝ) (D h : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (D + 1 - h),
    (D.choose a : ℝ) * (D.choose (a + h) : ℝ) *
      (eigW1 p) ^ (2 * a + h) * (eigW0 p) ^ (2 * D - 2 * a - h)

lemma eigW_sum_eq_one (p : ℝ) : eigW0 p + eigW1 p = 1 := by
  unfold eigW0 eigW1
  have hpos : 0 < p ^ 2 + (1 - p) ^ 2 := by nlinarith
  field_simp [ne_of_gt hpos]; ring

lemma eigW0_nonneg (p : ℝ) : 0 ≤ eigW0 p := by
  unfold eigW0; exact div_nonneg (sq_nonneg _) (by nlinarith)

lemma eigW1_nonneg (p : ℝ) : 0 ≤ eigW1 p := by
  unfold eigW1; exact div_nonneg (sq_nonneg _) (by nlinarith)

theorem binomDiffCoeff_nonneg (p : ℝ) (D h : ℕ) : 0 ≤ binomDiffCoeff p D h := by
  unfold binomDiffCoeff
  exact Finset.sum_nonneg fun a _ =>
    mul_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (pow_nonneg (eigW1_nonneg p) _))
      (pow_nonneg (eigW0_nonneg p) _)

/-- **Polynomial-Only Diagonal Lower Bound:** `1 / (D + 1) ≤ c_D(0)` for every `p ∈ ℝ` and `D ∈ ℕ`. -/
theorem binomDiffCoeff_zero_ge_inv_succ (p : ℝ) (D : ℕ) :
    (1 : ℝ) / ((D + 1 : ℕ) : ℝ) ≤ binomDiffCoeff p D 0 := by
  let f : ℕ → ℝ := fun a => (D.choose a : ℝ) * (eigW1 p) ^ a * (eigW0 p) ^ (D - a)
  have hsum : (∑ a ∈ Finset.range (D + 1), f a) = 1 := by
    have hb := add_pow (eigW1 p) (eigW0 p) D
    rw [add_comm (eigW1 p) (eigW0 p), eigW_sum_eq_one, one_pow] at hb
    calc (∑ a ∈ Finset.range (D + 1), f a)
        = ∑ a ∈ Finset.range (D + 1), (eigW1 p) ^ a * (eigW0 p) ^ (D - a) * (D.choose a : ℝ) :=
          Finset.sum_congr rfl fun _ _ => by dsimp only [f]; ring
      _ = 1 := hb.symm
  have hsq : (∑ a ∈ Finset.range (D + 1), f a ^ 2) = binomDiffCoeff p D 0 := by
    unfold binomDiffCoeff; simp only [Nat.sub_zero, add_zero]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_le : a ≤ D := by have := Finset.mem_range.mp ha; omega
    dsimp only [f]
    rw [show 2 * D - 2 * a = 2 * (D - a) by omega, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm a 2, mul_comm (D - a) 2, pow_mul, pow_mul]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (D + 1)) (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
  rw [hsum, one_pow, hsq] at hcs
  have hpos : (0 : ℝ) < ((D + 1 : ℕ) : ℝ) := by positivity
  exact (div_le_iff₀ hpos).mpr (by linarith)

/-! ## 2. Exact Zero-Wrap Discrete-Log Shift Collapse -/

/-- **Zero-Wrap Discrete-Log Shift Equivalence:**
Whenever `3^D * 2^k < 2^(l + 1)`, modular collisions of `a + dlogMod l (2j + 1)` with `a ≤ D`
and `j < 2^(k - 1)` correspond identically to exact `ℕ` equalities `3^a₁ * (2j₁ + 1) = 3^a₂ * (2j₂ + 1)`. -/
theorem zero_wrap_dlog_shift_eq_three_pow {l k D a₁ a₂ j₁ j₂ : ℕ}
    (hl : 1 ≤ l) (hk : 2 ≤ k) (hzw : 3 ^ D * 2 ^ k < 2 ^ (l + 1))
    (ha₁ : a₁ ≤ D) (ha₂ : a₂ ≤ D) (hj₁ : j₁ < 2 ^ (k - 1)) (hj₂ : j₂ < 2 ^ (k - 1)) :
    (a₁ + dlogMod l (2 * j₁ + 1)) % 2 ^ l = (a₂ + dlogMod l (2 * j₂ + 1)) % 2 ^ l ↔
      3 ^ a₁ * (2 * j₁ + 1) = 3 ^ a₂ * (2 * j₂ + 1) := by
  have hord := three_pow_two_pow_eq_one_zmod (l + 2) (by omega)
  rw [show l + 2 - 2 = l by omega] at hord
  have hred : ∀ m : ℕ, (3 : ZMod (2 ^ (l + 2))) ^ m = (3 : ZMod (2 ^ (l + 2))) ^ (m % 2 ^ l) :=
    fun m => by
      conv_lhs => rw [← Nat.div_add_mod m (2 ^ l), pow_add, pow_mul, hord, one_pow, one_mul]
  have hbound : ∀ {a j : ℕ}, a ≤ D → j < 2 ^ (k - 1) → 3 ^ a * (2 * j + 1) < 2 ^ (l + 1) :=
    fun {a j} ha hj => by
      have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have h1 : 3 ^ a ≤ 3 ^ D := Nat.pow_le_pow_right (by norm_num) ha
      have h2 : 2 * j + 1 < 2 ^ k := by omega
      exact (Nat.mul_lt_mul_of_pos_left h2 (Nat.pow_pos (by norm_num : 0 < 3))).trans_le
        (Nat.mul_le_mul_right (2 ^ k) h1) |>.trans hzw
  have hpos_v : ∀ a j : ℕ, 1 ≤ 3 ^ a * (2 * j + 1) := fun a j =>
    Nat.mul_pos (Nat.pow_pos (by norm_num : 0 < 3)) (by omega)
  have h2_dbl : 2 ^ (l + 2) = 2 ^ (l + 1) + 2 ^ (l + 1) := by rw [pow_succ']; ring
  have hs1 := dlogMod_spec hl ⟨j₁, rfl⟩
  have hs2 := dlogMod_spec hl ⟨j₂, rfl⟩
  constructor
  · intro hmod
    have hp : (3 : ZMod (2 ^ (l + 2))) ^ (a₁ + dlogMod l (2 * j₁ + 1)) =
        (3 : ZMod (2 ^ (l + 2))) ^ (a₂ + dlogMod l (2 * j₂ + 1)) := by
      conv_lhs => rw [hred]
      conv_rhs => rw [hred]
      rw [hmod]
    rw [pow_add (3 : ZMod (2 ^ (l + 2))) a₁, pow_add (3 : ZMod (2 ^ (l + 2))) a₂] at hp
    have hb1 := hbound ha₁ hj₁
    have hb2 := hbound ha₂ hj₂
    have hpm : ((3 ^ a₁ * (2 * j₁ + 1) : ℕ) : ZMod (2 ^ (l + 2))) =
          ((3 ^ a₂ * (2 * j₂ + 1) : ℕ) : ZMod (2 ^ (l + 2))) ∨
        ((3 ^ a₁ * (2 * j₁ + 1) : ℕ) : ZMod (2 ^ (l + 2))) =
          -((3 ^ a₂ * (2 * j₂ + 1) : ℕ) : ZMod (2 ^ (l + 2))) := by
      have hcast : ∀ a j : ℕ,
          ((3 ^ a * (2 * j + 1) : ℕ) : ZMod (2 ^ (l + 2))) =
            (3 : ZMod (2 ^ (l + 2))) ^ a * ((2 * j + 1 : ℕ) : ZMod (2 ^ (l + 2))) := fun a j => by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [hcast a₁ j₁, hcast a₂ j₂]
      rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2
      · left; rw [h1, h2]; exact hp
      · right; rw [h1, h2, mul_neg, neg_neg]; exact hp
      · right; rw [h1, h2, mul_neg]; exact congrArg Neg.neg hp
      · left; rw [h1, h2, mul_neg, mul_neg]; exact congrArg Neg.neg hp
    rcases hpm with heq | hneg
    · have h1m := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at h1m
      exact h1m
    · exfalso
      have h0 : ((3 ^ a₁ * (2 * j₁ + 1) + 3 ^ a₂ * (2 * j₂ + 1) : ℕ) : ZMod (2 ^ (l + 2))) = 0 := by
        rw [Nat.cast_add, hneg, neg_add_cancel]
      rw [ZMod.natCast_eq_zero_iff] at h0
      have hle := Nat.le_of_dvd (by have := hpos_v a₁ j₁; omega) h0
      omega
  · intro heq_n
    have hpow_eq : (3 : ZMod (2 ^ (l + 2))) ^ (a₁ + dlogMod l (2 * j₁ + 1)) =
          (3 : ZMod (2 ^ (l + 2))) ^ (a₂ + dlogMod l (2 * j₂ + 1)) ∨
        (3 : ZMod (2 ^ (l + 2))) ^ (a₁ + dlogMod l (2 * j₁ + 1)) =
          -((3 : ZMod (2 ^ (l + 2))) ^ (a₂ + dlogMod l (2 * j₂ + 1))) := by
      have hcz : ((3 ^ a₁ * (2 * j₁ + 1) : ℕ) : ZMod (2 ^ (l + 2))) =
          ((3 ^ a₂ * (2 * j₂ + 1) : ℕ) : ZMod (2 ^ (l + 2))) :=
        congrArg (fun n : ℕ => (n : ZMod (2 ^ (l + 2)))) heq_n
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hcz
      rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2
      · left; rw [pow_add (3 : ZMod (2 ^ (l + 2))) a₁, pow_add (3 : ZMod (2 ^ (l + 2))) a₂]
        rw [h1, h2] at hcz; exact hcz
      · right; rw [pow_add (3 : ZMod (2 ^ (l + 2))) a₁, pow_add (3 : ZMod (2 ^ (l + 2))) a₂]
        rw [h1, h2, mul_neg] at hcz; exact hcz
      · right; rw [pow_add (3 : ZMod (2 ^ (l + 2))) a₁, pow_add (3 : ZMod (2 ^ (l + 2))) a₂]
        rw [h1, h2, mul_neg] at hcz; exact neg_eq_iff_eq_neg.mp hcz
      · left; rw [pow_add (3 : ZMod (2 ^ (l + 2))) a₁, pow_add (3 : ZMod (2 ^ (l + 2))) a₂]
        rw [h1, h2, mul_neg, mul_neg] at hcz; exact neg_inj.mp hcz
    have hpow_red : (3 : ZMod (2 ^ (l + 2))) ^ ((a₁ + dlogMod l (2 * j₁ + 1)) % 2 ^ l) =
          (3 : ZMod (2 ^ (l + 2))) ^ ((a₂ + dlogMod l (2 * j₂ + 1)) % 2 ^ l) ∨
        (3 : ZMod (2 ^ (l + 2))) ^ ((a₁ + dlogMod l (2 * j₁ + 1)) % 2 ^ l) =
          -((3 : ZMod (2 ^ (l + 2))) ^ ((a₂ + dlogMod l (2 * j₂ + 1)) % 2 ^ l)) := by
      rw [← hred (a₁ + dlogMod l (2 * j₁ + 1)), ← hred (a₂ + dlogMod l (2 * j₂ + 1))]
      exact hpow_eq
    have hm1 : (a₁ + dlogMod l (2 * j₁ + 1)) % 2 ^ l < 2 ^ (l + 2 - 2) := by
      simpa [show l + 2 - 2 = l by omega] using Nat.mod_lt (a₁ + dlogMod l (2 * j₁ + 1)) (by positivity)
    have hm2 : (a₂ + dlogMod l (2 * j₂ + 1)) % 2 ^ l < 2 ^ (l + 2 - 2) := by
      simpa [show l + 2 - 2 = l by omega] using Nat.mod_lt (a₂ + dlogMod l (2 * j₂ + 1)) (by positivity)
    exact three_pow_eq_pm_imp_eq (by omega) hm1 hm2 (Or.inl rfl) hpow_red

/-! ## 3. Exact Zero-Wrap Weighted Mellin Parseval Law & Sandwich -/

private lemma mellinLambda_div_eq (p : ℝ) (l u : ℕ) :
    let ρ := p ^ 2 + (1 - p) ^ 2
    mellinLambda p l u / ((2 * ρ : ℝ) : ℂ) =
      (eigW0 p : ℂ) + (eigW1 p : ℂ) * e2Pow l u := by
  intro ρ
  unfold mellinLambda eigW0 eigW1
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; nlinarith
  have h2ρ_ne : ((2 * ρ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show 2 * ρ ≠ 0 by linarith)
  have hρ_ne : (ρ : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hρ_pos)
  dsimp only [ρ] at h2ρ_ne hρ_ne ⊢
  push_cast
  field_simp [h2ρ_ne, hρ_ne]

private lemma card_lag_pair_eq (k h : ℕ) (hk : 1 ≤ k) :
    ((Finset.range (2 ^ (k - 1)) ×ˢ Finset.range (2 ^ (k - 1))).filter
        (fun jj => 3 ^ h * (2 * jj.1 + 1) = 2 * jj.2 + 1)).card =
      ((Finset.range (2 ^ (k - 1))).filter (fun j => 3 ^ h * (2 * j + 1) < 2 ^ k)).card := by
  have hpow3_odd : 3 ^ h % 2 = 1 := by
    induction h with
    | zero => rfl
    | succ h' ih => rw [pow_succ, Nat.mul_mod, ih]
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  refine Finset.card_bij (fun jj _ => jj.1) ?_ ?_ ?_
  · intro jj hjj
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hjj ⊢
    exact ⟨hjj.1.1, by omega⟩
  · intro jj₁ hjj₁ jj₂ hjj₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hjj₁ hjj₂
    ext
    · exact heq
    · have : 2 * jj₁.2 + 1 = 2 * jj₂.2 + 1 := by rw [← hjj₁.2, ← hjj₂.2, heq]
      omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    have hodd : (3 ^ h * (2 * j + 1)) % 2 = 1 := by rw [Nat.mul_mod, hpow3_odd]; omega
    set j₂ := (3 ^ h * (2 * j + 1)) / 2
    exact ⟨(j, j₂), by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hj.1, by omega⟩, by omega⟩, rfl⟩

/-- **Exact Zero-Wrap Weighted Mellin Parseval Identity (`Side B`):**
Whenever `3^D * 2^k < 2^(l + 1)`, the exact eigenvalue-weighted odd-window energy expands cleanly
as a diagonal term `2^(k-1) * c_D(0)` plus lag terms `2 * ∑_{h=1}^D c_D(h) * #{3^h (2j+1) < 2^k}`. -/
theorem weighted_mellin_shortCharSum_parseval_zero_wrap (p : ℝ) {l k D : ℕ}
    (hl : 1 ≤ l) (hk : 2 ≤ k) (hzw : 3 ^ D * 2 ^ k < 2 ^ (l + 1)) :
    let ρ := p ^ 2 + (1 - p) ^ 2
    (1 / (2 ^ l : ℝ)) *
        (∑ u ∈ Finset.range (2 ^ l),
          ‖mellinLambda p l u / ((2 * ρ : ℝ) : ℂ)‖ ^ (2 * D) * ‖shortCharSum k l u‖ ^ 2) =
      (2 ^ (k - 1) : ℝ) * binomDiffCoeff p D 0 +
        2 * ∑ h ∈ Finset.Icc 1 D,
          binomDiffCoeff p D h *
            (((Finset.range (2 ^ (k - 1))).filter
              (fun j => 3 ^ h * (2 * j + 1) < 2 ^ k)).card : ℝ) := by
  intro ρ
  let P : ℕ → ℂ := fun u =>
    ((eigW0 p : ℂ) + (eigW1 p : ℂ) * e2Pow l u) ^ D * shortCharSum k l u
  have hP_exp : ∀ u : ℕ, P u =
      ∑ a ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (2 ^ (k - 1)),
        (((D.choose a : ℝ) * (eigW1 p) ^ a * (eigW0 p) ^ (D - a) : ℝ) : ℂ) *
          e2Pow l (u * (a + dlogMod l (2 * j + 1))) := fun u => by
    dsimp only [P]; unfold shortCharSum
    rw [add_comm (eigW0 p : ℂ), add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, show (e2Pow l u) ^ a = e2Pow l (u * a) by
      unfold e2Pow; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]
    rw [mul_add, e2Pow_add]; push_cast; ring
  have hlhs_c : ((∑ u ∈ Finset.range (2 ^ l),
        ‖mellinLambda p l u / ((2 * ρ : ℝ) : ℂ)‖ ^ (2 * D) * ‖shortCharSum k l u‖ ^ 2 : ℝ) : ℂ) =
      ∑ u ∈ Finset.range (2 ^ l), P u * starRingEnd ℂ (P u) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    dsimp only [P]
    rw [mellinLambda_div_eq p l u, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm D 2]
  set wf : ℕ → ℝ := fun a => (D.choose a : ℝ) * (eigW1 p) ^ a * (eigW0 p) ^ (D - a)
  have hparseval : (∑ u ∈ Finset.range (2 ^ l), P u * starRingEnd ℂ (P u)) =
      ((2 ^ l : ℕ) : ℂ) *
        ∑ a₁ ∈ Finset.range (D + 1), ∑ a₂ ∈ Finset.range (D + 1),
          ((wf a₁ * wf a₂ : ℝ) : ℂ) *
            ((((Finset.range (2 ^ (k - 1)) ×ˢ Finset.range (2 ^ (k - 1))).filter
              (fun jj => 3 ^ a₁ * (2 * jj.1 + 1) = 3 ^ a₂ * (2 * jj.2 + 1))).card : ℕ) : ℂ) := by
    have he_pair : ∀ a₁ a₂ j₁ j₂ : ℕ, a₁ ≤ D → a₂ ≤ D →
        j₁ < 2 ^ (k - 1) → j₂ < 2 ^ (k - 1) →
        (∑ u ∈ Finset.range (2 ^ l),
            e2Pow l (u * (a₁ + dlogMod l (2 * j₁ + 1))) *
              starRingEnd ℂ (e2Pow l (u * (a₂ + dlogMod l (2 * j₂ + 1))))) =
          if 3 ^ a₁ * (2 * j₁ + 1) = 3 ^ a₂ * (2 * j₂ + 1) then ((2 ^ l : ℕ) : ℂ) else 0 :=
      fun a₁ a₂ j₁ j₂ ha₁ ha₂ hj₁ hj₂ => by
        set x₁ := (a₁ + dlogMod l (2 * j₁ + 1)) % 2 ^ l
        set x₂ := (a₂ + dlogMod l (2 * j₂ + 1)) % 2 ^ l
        have hx1 : ∀ u, e2Pow l (u * (a₁ + dlogMod l (2 * j₁ + 1))) = e2Pow l (u * x₁) := fun u =>
          e2Pow_congr (by rw [Nat.mul_mod, Nat.mul_mod u x₁, Nat.mod_mod])
        have hx2 : ∀ u, e2Pow l (u * (a₂ + dlogMod l (2 * j₂ + 1))) = e2Pow l (u * x₂) := fun u =>
          e2Pow_congr (by rw [Nat.mul_mod, Nat.mul_mod u x₂, Nat.mod_mod])
        have hx2_le : x₂ ≤ 2 ^ l := le_of_lt (Nat.mod_lt _ (by positivity))
        have hsum_eq : (∑ u ∈ Finset.range (2 ^ l),
              e2Pow l (u * (a₁ + dlogMod l (2 * j₁ + 1))) *
                starRingEnd ℂ (e2Pow l (u * (a₂ + dlogMod l (2 * j₂ + 1))))) =
            ∑ u ∈ Finset.range (2 ^ l), e2Pow l ((x₁ + (2 ^ l - x₂)) * u) :=
          Finset.sum_congr rfl fun u _ => by
            rw [hx1 u, hx2 u, e2Pow_mul_star_e2Pow l u x₁ x₂ hx2_le]
        rw [hsum_eq, sum_range_e2Pow_eq_ite]
        have hiff : (x₁ + (2 ^ l - x₂)) % 2 ^ l = 0 ↔ x₁ = x₂ := by
          have hx1_lt : x₁ < 2 ^ l := Nat.mod_lt _ (by positivity)
          have hx2_lt : x₂ < 2 ^ l := Nat.mod_lt _ (by positivity)
          constructor
          · intro h0
            have hd := Nat.dvd_of_mod_eq_zero h0
            rcases hd with ⟨q, hq⟩
            have : q = 1 := by
              by_contra hq1
              rcases lt_or_gt_of_ne hq1 with hl1 | hg1
              · have hqz : q = 0 := by omega
                rw [hqz, mul_zero] at hq; omega
              · have hq2 : 2 * 2 ^ l ≤ (2 ^ l) * q := by nlinarith
                omega
            rw [this, mul_one] at hq; omega
          · intro heq; rw [heq, show x₂ + (2 ^ l - x₂) = 2 ^ l by omega, Nat.mod_self]
        have hzw_iff := zero_wrap_dlog_shift_eq_three_pow hl hk hzw ha₁ ha₂ hj₁ hj₂
        simp only [hiff, show x₁ = x₂ ↔ 3 ^ a₁ * (2 * j₁ + 1) = 3 ^ a₂ * (2 * j₂ + 1) from hzw_iff]
    rw [Finset.sum_congr rfl fun u _ => by rw [hP_exp u, map_sum, Finset.sum_mul]]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₁ ha₁ => ?_
    have ha₁_le : a₁ ≤ D := by have := Finset.mem_range.mp ha₁; omega
    have hinner : ∀ u : ℕ,
        (∑ j₁ ∈ Finset.range (2 ^ (k - 1)), (wf a₁ : ℂ) * e2Pow l (u * (a₁ + dlogMod l (2 * j₁ + 1)))) *
          (∑ a₂ ∈ Finset.range (D + 1), starRingEnd ℂ
            (∑ j₂ ∈ Finset.range (2 ^ (k - 1)),
              (wf a₂ : ℂ) * e2Pow l (u * (a₂ + dlogMod l (2 * j₂ + 1))))) =
        ∑ a₂ ∈ Finset.range (D + 1), ((wf a₁ * wf a₂ : ℝ) : ℂ) *
          ∑ jj ∈ Finset.range (2 ^ (k - 1)) ×ˢ Finset.range (2 ^ (k - 1)),
            e2Pow l (u * (a₁ + dlogMod l (2 * jj.1 + 1))) *
              starRingEnd ℂ (e2Pow l (u * (a₂ + dlogMod l (2 * jj.2 + 1)))) := fun u => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [map_sum, Finset.sum_mul, Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      rw [map_mul, Complex.conj_ofReal]; push_cast; ring
    rw [Finset.sum_congr rfl fun u _ => hinner u, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ ha₂ => ?_
    have ha₂_le : a₂ ≤ D := by have := Finset.mem_range.mp ha₂; omega
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hpair_s : (∑ jj ∈ Finset.range (2 ^ (k - 1)) ×ˢ Finset.range (2 ^ (k - 1)),
        ∑ u ∈ Finset.range (2 ^ l),
          e2Pow l (u * (a₁ + dlogMod l (2 * jj.1 + 1))) *
            starRingEnd ℂ (e2Pow l (u * (a₂ + dlogMod l (2 * jj.2 + 1))))) =
        ((2 ^ l : ℕ) : ℂ) *
          ((((Finset.range (2 ^ (k - 1)) ×ˢ Finset.range (2 ^ (k - 1))).filter
            (fun jj => 3 ^ a₁ * (2 * jj.1 + 1) = 3 ^ a₂ * (2 * jj.2 + 1))).card : ℕ) : ℂ) := by
      have hcongr : ∀ jj ∈ Finset.range (2 ^ (k - 1)) ×ˢ Finset.range (2 ^ (k - 1)),
          (∑ u ∈ Finset.range (2 ^ l),
            e2Pow l (u * (a₁ + dlogMod l (2 * jj.1 + 1))) *
              starRingEnd ℂ (e2Pow l (u * (a₂ + dlogMod l (2 * jj.2 + 1))))) =
          if 3 ^ a₁ * (2 * jj.1 + 1) = 3 ^ a₂ * (2 * jj.2 + 1) then ((2 ^ l : ℕ) : ℂ) else 0 :=
        fun jj hjj => by
          rcases Finset.mem_product.mp hjj with ⟨h1, h2⟩
          exact he_pair a₁ a₂ jj.1 jj.2 ha₁_le ha₂_le (Finset.mem_range.mp h1) (Finset.mem_range.mp h2)
      rw [Finset.sum_congr rfl hcongr, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hpair_s]; ring
  have hreal : (∑ u ∈ Finset.range (2 ^ l),
        ‖mellinLambda p l u / ((2 * ρ : ℝ) : ℂ)‖ ^ (2 * D) * ‖shortCharSum k l u‖ ^ 2) =
      (2 ^ l : ℝ) *
        ∑ a₁ ∈ Finset.range (D + 1), ∑ a₂ ∈ Finset.range (D + 1),
          wf a₁ * wf a₂ *
            (((Finset.range (2 ^ (k - 1)) ×ˢ Finset.range (2 ^ (k - 1))).filter
              (fun jj => 3 ^ a₁ * (2 * jj.1 + 1) = 3 ^ a₂ * (2 * jj.2 + 1))).card : ℝ) := by
    have hcast : ((∑ u ∈ Finset.range (2 ^ l),
          ‖mellinLambda p l u / ((2 * ρ : ℝ) : ℂ)‖ ^ (2 * D) * ‖shortCharSum k l u‖ ^ 2 : ℝ) : ℂ) =
        (((2 ^ l : ℝ) *
          ∑ a₁ ∈ Finset.range (D + 1), ∑ a₂ ∈ Finset.range (D + 1),
            wf a₁ * wf a₂ *
              (((Finset.range (2 ^ (k - 1)) ×ˢ Finset.range (2 ^ (k - 1))).filter
                (fun jj => 3 ^ a₁ * (2 * jj.1 + 1) = 3 ^ a₂ * (2 * jj.2 + 1))).card : ℝ) : ℝ) : ℂ) := by
      refine (hlhs_c.trans hparseval).trans ?_
      push_cast; rfl
    exact Complex.ofReal_injective hcast
  rw [hreal, ← mul_assoc, one_div_mul_cancel (by positivity : (2 ^ l : ℝ) ≠ 0), one_mul]
  let cntLag : ℕ → ℝ := fun h =>
    (((Finset.range (2 ^ (k - 1))).filter (fun j => 3 ^ h * (2 * j + 1) < 2 ^ k)).card : ℝ)
  have hcnt_eq : ∀ a₁ a₂ : ℕ,
      (((Finset.range (2 ^ (k - 1)) ×ˢ Finset.range (2 ^ (k - 1))).filter
        (fun jj => 3 ^ a₁ * (2 * jj.1 + 1) = 3 ^ a₂ * (2 * jj.2 + 1))).card : ℝ) =
      cntLag (if a₁ ≤ a₂ then a₂ - a₁ else a₁ - a₂) := fun a₁ a₂ => by
    dsimp only [cntLag]
    by_cases hle : a₁ ≤ a₂
    · simp only [hle, ↓reduceIte]
      have hfilt : (Finset.range (2 ^ (k - 1)) ×ˢ Finset.range (2 ^ (k - 1))).filter
            (fun jj => 3 ^ a₁ * (2 * jj.1 + 1) = 3 ^ a₂ * (2 * jj.2 + 1)) =
          (Finset.range (2 ^ (k - 1)) ×ˢ Finset.range (2 ^ (k - 1))).filter
            (fun jj => 3 ^ (a₂ - a₁) * (2 * jj.2 + 1) = 2 * jj.1 + 1) := by
        ext jj; simp only [Finset.mem_filter]
        refine and_congr_right fun _ => ?_
        have hsp : 3 ^ a₂ * (2 * jj.2 + 1) = 3 ^ a₁ * (3 ^ (a₂ - a₁) * (2 * jj.2 + 1)) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
        rw [hsp]; exact ⟨fun h => (Nat.eq_of_mul_eq_mul_left (by positivity) h).symm,
          fun h => congrArg (3 ^ a₁ * ·) h.symm⟩
      rw [hfilt]
      have hsw : ((Finset.range (2 ^ (k - 1)) ×ˢ Finset.range (2 ^ (k - 1))).filter
            (fun jj => 3 ^ (a₂ - a₁) * (2 * jj.2 + 1) = 2 * jj.1 + 1)).card =
          ((Finset.range (2 ^ (k - 1)) ×ˢ Finset.range (2 ^ (k - 1))).filter
            (fun jj => 3 ^ (a₂ - a₁) * (2 * jj.1 + 1) = 2 * jj.2 + 1)).card :=
        Finset.card_bij (fun jj _ => (jj.2, jj.1))
          (fun _ h => by simp only [Finset.mem_filter, Finset.mem_product] at h ⊢; exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩)
          (fun _ _ _ _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
          (fun jj h => ⟨(jj.2, jj.1), by simp only [Finset.mem_filter, Finset.mem_product] at h ⊢; exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩, rfl⟩)
      rw [hsw, card_lag_pair_eq k _ (by omega)]
    · simp only [hle, ↓reduceIte]
      have hlt : a₂ ≤ a₁ := by omega
      have hfilt : (Finset.range (2 ^ (k - 1)) ×ˢ Finset.range (2 ^ (k - 1))).filter
            (fun jj => 3 ^ a₁ * (2 * jj.1 + 1) = 3 ^ a₂ * (2 * jj.2 + 1)) =
          (Finset.range (2 ^ (k - 1)) ×ˢ Finset.range (2 ^ (k - 1))).filter
            (fun jj => 3 ^ (a₁ - a₂) * (2 * jj.1 + 1) = 2 * jj.2 + 1) := by
        ext jj; simp only [Finset.mem_filter]
        refine and_congr_right fun _ => ?_
        have hsp : 3 ^ a₁ * (2 * jj.1 + 1) = 3 ^ a₂ * (3 ^ (a₁ - a₂) * (2 * jj.1 + 1)) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hlt]
        rw [hsp]; exact ⟨fun h => Nat.eq_of_mul_eq_mul_left (by positivity) h,
          fun h => congrArg (3 ^ a₂ * ·) h⟩
      rw [hfilt, card_lag_pair_eq k _ (by omega)]
  have hcnt0 : cntLag 0 = (2 ^ (k - 1) : ℝ) := by
    dsimp only [cntLag]
    have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hfull : (Finset.range (2 ^ (k - 1))).filter (fun j => 3 ^ 0 * (2 * j + 1) < 2 ^ k) =
        Finset.range (2 ^ (k - 1)) := Finset.filter_true_of_mem fun j hj => by
      simp only [pow_zero, one_mul]; have := Finset.mem_range.mp hj; omega
    rw [hfull, Finset.card_range]; push_cast; rfl
  simp_rw [hcnt_eq]
  have hwf_prod : ∀ a h : ℕ, a + h ≤ D →
      wf a * wf (a + h) =
        (D.choose a : ℝ) * (D.choose (a + h) : ℝ) *
          (eigW1 p) ^ (2 * a + h) * (eigW0 p) ^ (2 * D - 2 * a - h) := fun a h ah => by
    dsimp only [wf]
    have h1 : (eigW1 p) ^ a * (eigW1 p) ^ (a + h) = (eigW1 p) ^ (2 * a + h) := by
      rw [← pow_add]; congr 1; omega
    have h2 : (eigW0 p) ^ (D - a) * (eigW0 p) ^ (D - (a + h)) = (eigW0 p) ^ (2 * D - 2 * a - h) := by
      rw [← pow_add]; congr 1; omega
    calc (D.choose a : ℝ) * (eigW1 p) ^ a * (eigW0 p) ^ (D - a) *
            ((D.choose (a + h) : ℝ) * (eigW1 p) ^ (a + h) * (eigW0 p) ^ (D - (a + h)))
        = (D.choose a : ℝ) * (D.choose (a + h) : ℝ) *
            ((eigW1 p) ^ a * (eigW1 p) ^ (a + h)) *
            ((eigW0 p) ^ (D - a) * (eigW0 p) ^ (D - (a + h))) := by ring
      _ = _ := by rw [h1, h2]
  -- Group (a₁, a₂) by signed difference: a₁ = a₂, a₁ < a₂, a₂ < a₁.
  have hdiag : (∑ a ∈ Finset.range (D + 1), wf a * wf a * cntLag 0) =
      (2 ^ (k - 1) : ℝ) * binomDiffCoeff p D 0 := by
    rw [hcnt0, ← Finset.sum_mul, mul_comm]; congr 1
    unfold binomDiffCoeff; simp only [Nat.sub_zero, add_zero]
    exact Finset.sum_congr rfl fun a ha => by
      have ha_le : a ≤ D := by have := Finset.mem_range.mp ha; omega
      simpa using hwf_prod a 0 (by omega)
  have hupper : (∑ a₁ ∈ Finset.range (D + 1), ∑ a₂ ∈ Finset.range (D + 1),
        if a₁ < a₂ then wf a₁ * wf a₂ * cntLag (a₂ - a₁) else 0) =
      ∑ h ∈ Finset.Icc 1 D, binomDiffCoeff p D h * cntLag h := by
    have hlhs : ∀ a₁ ∈ Finset.range (D + 1), (∑ a₂ ∈ Finset.range (D + 1),
          if a₁ < a₂ then wf a₁ * wf a₂ * cntLag (a₂ - a₁) else 0) =
        ∑ h ∈ Finset.Icc 1 D,
          if a₁ + h ≤ D then wf a₁ * wf (a₁ + h) * cntLag h else 0 := fun a₁ ha₁ => by
      have ha₁_le : a₁ ≤ D := by have := Finset.mem_range.mp ha₁; omega
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_bij (fun a₂ _ => a₂ - a₁)
        (fun a₂ h => by
          simp only [Finset.mem_filter, Finset.mem_range] at h
          simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
        (fun a₂ h₂ b₂ hb₂ heq => by
          simp only [Finset.mem_filter, Finset.mem_range] at h₂ hb₂; omega)
        (fun h hh => by
          simp only [Finset.mem_filter, Finset.mem_Icc] at hh
          exact ⟨a₁ + h, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩)
        (fun a₂ h => by
          simp only [Finset.mem_filter, Finset.mem_range] at h
          rw [Nat.add_sub_cancel' (by omega)])
    rw [Finset.sum_congr rfl hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hh_le : h ≤ D := (Finset.mem_Icc.mp hh).2
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hfilt : (Finset.range (D + 1)).filter (fun a₁ => a₁ + h ≤ D) = Finset.range (D + 1 - h) := by
      ext a₁; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt, ← Finset.sum_mul]
    congr 1; unfold binomDiffCoeff
    exact Finset.sum_congr rfl fun a₁ ha₁ =>
      hwf_prod a₁ h (by have := Finset.mem_range.mp ha₁; omega)
  have hlower : (∑ a₁ ∈ Finset.range (D + 1), ∑ a₂ ∈ Finset.range (D + 1),
        if a₂ < a₁ then wf a₁ * wf a₂ * cntLag (a₁ - a₂) else 0) =
      ∑ a₁ ∈ Finset.range (D + 1), ∑ a₂ ∈ Finset.range (D + 1),
        if a₁ < a₂ then wf a₁ * wf a₂ * cntLag (a₂ - a₁) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun a₁ _ => ?_
    split_ifs <;> ring
  have hsplit3 : (∑ a₁ ∈ Finset.range (D + 1), ∑ a₂ ∈ Finset.range (D + 1),
        wf a₁ * wf a₂ * cntLag (if a₁ ≤ a₂ then a₂ - a₁ else a₁ - a₂)) =
      (∑ a ∈ Finset.range (D + 1), wf a * wf a * cntLag 0) +
        (∑ a₁ ∈ Finset.range (D + 1), ∑ a₂ ∈ Finset.range (D + 1),
          if a₁ < a₂ then wf a₁ * wf a₂ * cntLag (a₂ - a₁) else 0) +
        (∑ a₁ ∈ Finset.range (D + 1), ∑ a₂ ∈ Finset.range (D + 1),
          if a₂ < a₁ then wf a₁ * wf a₂ * cntLag (a₁ - a₂) else 0) := by
    have hpt : ∀ a₁ a₂ : ℕ,
        wf a₁ * wf a₂ * cntLag (if a₁ ≤ a₂ then a₂ - a₁ else a₁ - a₂) =
          (if a₁ = a₂ then wf a₁ * wf a₂ * cntLag 0 else 0) +
          (if a₁ < a₂ then wf a₁ * wf a₂ * cntLag (a₂ - a₁) else 0) +
          (if a₂ < a₁ then wf a₁ * wf a₂ * cntLag (a₁ - a₂) else 0) := fun a₁ a₂ => by
      rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
      · simp [le_of_lt hlt, hlt, ne_of_lt hlt, not_lt.mpr (le_of_lt hlt)]
      · simp
      · simp [not_le.mpr hgt, hgt, ne_of_gt hgt, not_lt.mpr (le_of_lt hgt)]
    simp_rw [hpt, Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun a₁ ha₁ => by simp [ha₁]
  rw [hsplit3, hlower, hdiag, hupper]; ring

/-- **Two-Sided Zero-Wrap Weighted Mellin Sandwich (`Side B` Barrier):**
Eigenvalue weighting inside shell-`l` Cauchy-Schwarz can save at most a polynomial factor `(D + 1)^{-1}`
and obeys the exact lag upper bound. -/
theorem weighted_mellin_polynomial_saving_sandwich (p : ℝ) {l k D : ℕ}
    (hl : 1 ≤ l) (hk : 2 ≤ k) (hzw : 3 ^ D * 2 ^ k < 2 ^ (l + 1)) :
    let ρ := p ^ 2 + (1 - p) ^ 2
    (2 ^ (k - 1) : ℝ) / ((D + 1 : ℕ) : ℝ) ≤
      (1 / (2 ^ l : ℝ)) *
        (∑ u ∈ Finset.range (2 ^ l),
          ‖mellinLambda p l u / ((2 * ρ : ℝ) : ℂ)‖ ^ (2 * D) * ‖shortCharSum k l u‖ ^ 2) ∧
    (1 / (2 ^ l : ℝ)) *
        (∑ u ∈ Finset.range (2 ^ l),
          ‖mellinLambda p l u / ((2 * ρ : ℝ) : ℂ)‖ ^ (2 * D) * ‖shortCharSum k l u‖ ^ 2) ≤
      (2 ^ (k - 1) : ℝ) * binomDiffCoeff p D 0 +
        2 * ∑ h ∈ Finset.Icc 1 D,
          binomDiffCoeff p D h * ((2 ^ (k - 1) : ℝ) / (3 ^ h : ℝ) + 1) := by
  intro ρ
  rw [weighted_mellin_shortCharSum_parseval_zero_wrap p hl hk hzw]
  constructor
  · have hsum_nn : 0 ≤ 2 * ∑ h ∈ Finset.Icc 1 D,
        binomDiffCoeff p D h *
          (((Finset.range (2 ^ (k - 1))).filter
            (fun j => 3 ^ h * (2 * j + 1) < 2 ^ k)).card : ℝ) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun h _ =>
        mul_nonneg (binomDiffCoeff_nonneg p D h) (Nat.cast_nonneg _))
    have hc0 := binomDiffCoeff_zero_ge_inv_succ p D
    have hmul : (2 ^ (k - 1) : ℝ) / ((D + 1 : ℕ) : ℝ) ≤ (2 ^ (k - 1) : ℝ) * binomDiffCoeff p D 0 := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hc0 (by positivity)
    linarith
  · refine add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => ?_) (by norm_num)) _
    refine mul_le_mul_of_nonneg_left ?_ (binomDiffCoeff_nonneg p D h)
    have hcard_le : (((Finset.range (2 ^ (k - 1))).filter
          (fun j => 3 ^ h * (2 * j + 1) < 2 ^ k)).card : ℝ) ≤
        (2 ^ (k - 1) : ℝ) / (3 ^ h : ℝ) + 1 := by
      set S := (Finset.range (2 ^ (k - 1))).filter (fun j => 3 ^ h * (2 * j + 1) < 2 ^ k)
      by_cases hne : S.Nonempty
      · have hsub : S ⊆ Finset.range (2 ^ k / (2 * 3 ^ h) + 1) := by
          intro j hj
          have hlt := (Finset.mem_filter.mp hj).2
          have hj_le : j * (2 * 3 ^ h) ≤ 2 ^ k := by
            have h3p : 1 ≤ 3 ^ h := Nat.one_le_pow h 3 (by norm_num)
            nlinarith
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by positivity)).mpr hj_le))
        have h1 : (S.card : ℝ) ≤ ((2 ^ k / (2 * 3 ^ h) + 1 : ℕ) : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
        have hdiv : ((2 ^ k / (2 * 3 ^ h) : ℕ) : ℝ) ≤ (2 ^ (k - 1) : ℝ) / (3 ^ h : ℝ) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < (3 ^ h : ℝ))]
          have hnat : 3 ^ h * (2 ^ k / (2 * 3 ^ h)) ≤ 2 ^ (k - 1) := by
            have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
            have hm := Nat.div_mul_le_self (2 ^ k) (2 * 3 ^ h)
            have h2 : 2 * (3 ^ h * (2 ^ k / (2 * 3 ^ h))) ≤ 2 * 2 ^ (k - 1) := by
              calc 2 * (3 ^ h * (2 ^ k / (2 * 3 ^ h)))
                  = (2 ^ k / (2 * 3 ^ h)) * (2 * 3 ^ h) := by ring
                _ ≤ 2 ^ k := hm
                _ = 2 * 2 ^ (k - 1) := h2k
            omega
          have : (3 ^ h : ℝ) * ((2 ^ k / (2 * 3 ^ h) : ℕ) : ℝ) ≤ (2 ^ (k - 1) : ℝ) := by
            exact_mod_cast hnat
          linarith
        push_cast at h1; linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
    exact hcard_le

end

end CollatzAnalytic.ZeroWrapWeightedMellinParsevalBase

/- APAF Bioinformatics | ZeroWrapWeightedMellinParsevalBase.lean | Approved | 2026-12-20 -/
