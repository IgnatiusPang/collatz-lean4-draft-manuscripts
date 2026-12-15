/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.ZMod.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# `CollatzAnalytic.SyracuseCharCore`
-/

namespace CollatzAnalytic

open scoped BigOperators
noncomputable section

theorem two_pow_mul_odd_eq_cancel :
    ∀ {a₁ a₂ m₁ m₂ : ℕ}, m₁ % 2 = 1 → m₂ % 2 = 1 →
      2 ^ a₁ * m₁ = 2 ^ a₂ * m₂ → a₁ = a₂ ∧ m₁ = m₂ := by
  intro a₁
  induction a₁ with
  | zero =>
    intro a₂ m₁ m₂ hm1 hm2 heq
    cases a₂ with
    | zero =>
      simp only [pow_zero, one_mul] at heq
      exact ⟨rfl, heq⟩
    | succ a₂' =>
      rw [pow_zero, one_mul, pow_succ'] at heq
      have hev : 2 * (2 ^ a₂' * m₂) = m₁ := by linarith
      omega
  | succ a₁' ih =>
    intro a₂ m₁ m₂ hm1 hm2 heq
    cases a₂ with
    | zero =>
      rw [pow_zero, one_mul, pow_succ'] at heq
      have hev : 2 * (2 ^ a₁' * m₁) = m₂ := by linarith
      omega
    | succ a₂' =>
      rw [pow_succ', pow_succ'] at heq
      have heq' : 2 ^ a₁' * m₁ = 2 ^ a₂' * m₂ := by nlinarith
      obtain ⟨ha, hm⟩ := ih hm1 hm2 heq'
      exact ⟨congrArg Nat.succ ha, hm⟩

theorem neZero_three_pow (k : ℕ) : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩

/-- Modular inverse of `2` in `ZMod (3 ^ n)`. -/
def halfMod3Pow (n : ℕ) : ZMod (3 ^ n) :=
  ((3 ^ n + 1) / 2 : ℕ)

private theorem three_pow_mod_two (n : ℕ) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    omega

theorem two_mul_halfMod3Pow (n : ℕ) : (2 : ZMod (3 ^ n)) * halfMod3Pow n = 1 := by
  have hodd : 3 ^ n % 2 = 1 := three_pow_mod_two n
  have hnat : 2 * ((3 ^ n + 1) / 2) = 3 ^ n + 1 := by omega
  have hcast : ((2 * ((3 ^ n + 1) / 2) : ℕ) : ZMod (3 ^ n)) = ((3 ^ n + 1 : ℕ) : ZMod (3 ^ n)) :=
    congrArg (Nat.cast : ℕ → ZMod (3 ^ n)) hnat
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, ZMod.natCast_self, zero_add,
    Nat.cast_one] at hcast
  simpa [halfMod3Pow] using hcast

/-- Geometric `Geom(1/2)` expectation `∑_{a ≥ 1} 2^(-a) * g(a)`. -/
noncomputable def geomExpect (g : ℕ → ℂ) : ℂ :=
  ∑' k : ℕ, ((1 / 2 : ℂ) ^ (k + 1)) * g (k + 1)

/-- Standard additive character `x ↦ exp(2π i x / M)` on `ZMod M`. -/
noncomputable def stdChar (M : ℕ) (x : ZMod M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (M : ℂ))

@[simp] theorem stdChar_zero (M : ℕ) : stdChar M 0 = 1 := by
  simp [stdChar]

theorem norm_stdChar (M : ℕ) (x : ZMod M) : ‖stdChar M x‖ = 1 := by
  have hrew : (2 * Real.pi * Complex.I * (x.val : ℂ) / (M : ℂ)) =
      ((2 * Real.pi * (x.val : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  unfold stdChar
  rw [hrew]
  exact Complex.norm_exp_ofReal_mul_I _

theorem stdChar_natCast_eq_pow (M : ℕ) [NeZero M] (k : ℕ) :
    stdChar M (k : ZMod M) = (Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))) ^ k := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hval : ((k : ZMod M).val : ℂ) = (k % M : ℕ) := by simp
  have hdm : (k : ℂ) = (M : ℂ) * ((k / M : ℕ) : ℂ) + ((k % M : ℕ) : ℂ) := by
    exact_mod_cast (Nat.div_add_mod k M).symm
  have hq : Complex.exp (2 * Real.pi * Complex.I * (k / M : ℕ)) = 1 := by
    rw [mul_comm _ ((k / M : ℕ) : ℂ), Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have heq : (Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))) ^ k =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [heq, stdChar, hval]
  calc
    Complex.exp (2 * Real.pi * Complex.I * ((k % M : ℕ) : ℂ) / (M : ℂ))
        = 1 * Complex.exp (2 * Real.pi * Complex.I * ((k % M : ℕ) : ℂ) / (M : ℂ)) := (one_mul _).symm
    _ = Complex.exp (2 * Real.pi * Complex.I * ((k / M : ℕ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((k % M : ℕ) : ℂ) / (M : ℂ)) := by rw [hq]
    _ = Complex.exp (2 * Real.pi * Complex.I * ((k / M : ℕ) : ℂ) +
          2 * Real.pi * Complex.I * ((k % M : ℕ) : ℂ) / (M : ℂ)) := (Complex.exp_add _ _).symm
    _ = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ)) := by
          congr 1
          rw [hdm]
          field_simp [hM0]

theorem stdChar_add (M : ℕ) [NeZero M] (x y : ZMod M) :
    stdChar M (x + y) = stdChar M x * stdChar M y := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, ← Nat.cast_add]
  conv_rhs => rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y]
  rw [stdChar_natCast_eq_pow, stdChar_natCast_eq_pow, stdChar_natCast_eq_pow, pow_add]

/-- Iterated `Geom(1/2)^m` expectation over `m`-tuples `List ℕ`. -/
noncomputable def geomTupleExpect : ℕ → (List ℕ → ℂ) → ℂ
  | 0, G => G []
  | m + 1, G => geomExpect (fun a => geomTupleExpect m (fun l => G (a :: l)))

theorem geomTupleExpect_congr_len (m : ℕ) (G₁ G₂ : List ℕ → ℂ)
    (h : ∀ l, l.length = m → G₁ l = G₂ l) :
    geomTupleExpect m G₁ = geomTupleExpect m G₂ := by
  induction m generalizing G₁ G₂ with
  | zero =>
    exact h [] rfl
  | succ m ih =>
    simp only [geomTupleExpect]
    congr 1
    funext a
    exact ih (fun l => G₁ (a :: l)) (fun l => G₂ (a :: l)) (fun l hl => h (a :: l) (by simp [hl]))

theorem geomTupleExpect_mul_left (m : ℕ) (c : ℂ) (G : List ℕ → ℂ) :
    geomTupleExpect m (fun l => c * G l) = c * geomTupleExpect m G := by
  induction m generalizing G with
  | zero => rfl
  | succ m ih =>
    simp only [geomTupleExpect, geomExpect]
    simp_rw [ih]
    have hmul_sum : (fun k : ℕ => ((1 / 2 : ℂ) ^ (k + 1)) * (c * geomTupleExpect m (fun l => G ((k + 1) :: l)))) =
        fun k => c * (((1 / 2 : ℂ) ^ (k + 1)) * geomTupleExpect m (fun l => G ((k + 1) :: l))) := by
      funext k
      ring
    rw [hmul_sum, tsum_mul_left]

/-- Helper lemma: geometric tuple expectation norm is at most `1` on unit-norm complex functions. -/
theorem geomTupleExpect_norm_le_one (k : ℕ) (G : List ℕ → ℂ) (hG : ∀ l, l.length = k → ‖G l‖ ≤ 1) :
    ‖geomTupleExpect k G‖ ≤ 1 := by
  induction k generalizing G with
  | zero => exact hG [] rfl
  | succ k ihk =>
    simp only [geomTupleExpect, geomExpect]
    have hsub : ∀ r : ℕ, ‖geomTupleExpect k (fun l => G ((r + 1) :: l))‖ ≤ 1 :=
      fun r => ihk _ fun l hl => hG _ (by simp [hl])
    have hsum1 : HasSum (fun r : ℕ => (1 / 2 : ℝ) ^ (r + 1)) 1 := by
      have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ)
      convert hg using 1
      · ext r; rw [pow_succ']
      · norm_num
    have hsn : Summable (fun r : ℕ => ‖(1 / 2 : ℂ) ^ (r + 1) * geomTupleExpect k (fun l => G ((r + 1) :: l))‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_) hsum1.summable
      rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      exact mul_le_of_le_one_right (by positivity) (hsub r)
    refine le_trans (norm_tsum_le_tsum_norm hsn) ?_
    have hts := hsn.tsum_le_tsum (fun r => by
      rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      exact mul_le_of_le_one_right (by positivity) (hsub r)) hsum1.summable
    exact hts.trans_eq hsum1.tsum_eq

end
end CollatzAnalytic

/- APAF Bioinformatics | SyracuseCharCore.lean | Approved | 2026-12-07 -/
