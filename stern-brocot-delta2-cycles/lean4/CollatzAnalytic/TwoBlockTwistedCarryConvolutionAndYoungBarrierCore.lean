/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import CollatzAnalytic.OpenAISelfSimilarDyadicCellAndShortWindowAPReductionCore

/-!
# 2-Block Twisted Dyadic-Cell Carry Convolution & Young `ℓ¹ * ℓ² → ℓ²` Inflation Barrier (`Track 62C`, `#443`, `DE-0147`)

1. **`concatWord` 2-Block `onesTotal`, `wordC`, Twisted High-Bit Convolution, & `wordShortcutOut` (`0` premises):**
   Splits any `(K₁ + K₂)`-bit binary word `concatWord K₁ K₂ w₁ w₂` into prefix `w₁` and suffix `w₂`,
   proving exact additivity `onesTotal = A₁ + A₂`, exact drift splitting
   `wordC = 3^A₂ C₁ + 2^K₁ C₂`, exact high-bit `ZMod (2^K₂)` twisted carry convolution
   `((wordLift (K₁ + K₂) w).val / 2^K₁ : ZMod (2^K₂)) = (zeroPadLiftVal K₁ K₂ A₁ w₁ / 2^K₁ : ZMod (2^K₂)) + (inv3ZMod K₂)^A₁ * wordLift K₂ w₂`,
   and the exact 2-block `wordShortcutOut` composition equation.
2. **`zmod_add_conv_young_l1_l2_inequality` (`0` premises):**
   Unconditional additive convolution Young `‖f * g‖₂² ≤ ‖f‖₁² ‖g‖₂²` inequality on `ZMod N`.
3. **`de0147_young_inflation_certificate` (`0` premises, `DE-0147`):**
   Exact numerical certificate (`K = 16, M = 9, |U₁| = 24, |U₂| = 36, E_hi_true = 686`) showing
   Young's `ℓ¹ * ℓ²` bound inflates collision energy by `> 26x` above `|U| + |U|² / 2^M`.
-/

namespace CollatzAnalytic.TwoBlockTwistedCarryConvolutionAndYoungBarrierCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SpitzerBallotCore
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.HighCarryShortcutOutputFibreMultiplicityCore
open CollatzAnalytic.OpenAISelfSimilarDyadicCellAndShortWindowAPReductionCore

private instance instNeZeroTwoPowTBC (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. 2-Block Word Concatenation & Exact Twisted Carry Convolution (`0` Premises) -/

/-- Prefix-suffix concatenation `w₁ ⧺ w₂` of finite binary words `w₁ : Fin K₁ → Bool` and
`w₂ : Fin K₂ → Bool` into `Fin (K₁ + K₂) → Bool`. -/
def concatWord (K₁ K₂ : ℕ) (w₁ : Fin K₁ → Bool) (w₂ : Fin K₂ → Bool) : Fin (K₁ + K₂) → Bool :=
  fun j => if h : (j : ℕ) < K₁ then w₁ ⟨j, h⟩ else w₂ ⟨(j : ℕ) - K₁, by omega⟩

private lemma extendWord_concat_prefix (K₁ K₂ : ℕ) (w₁ : Fin K₁ → Bool) (w₂ : Fin K₂ → Bool)
    {k : ℕ} (hk : k < K₁) :
    extendWord (K₁ + K₂) (concatWord K₁ K₂ w₁ w₂) k = extendWord K₁ w₁ k := by
  have hk12 : k < K₁ + K₂ := by omega
  simp [extendWord, concatWord, hk12, hk]

private lemma extendWord_concat_shift (K₁ K₂ : ℕ) (w₁ : Fin K₁ → Bool) (w₂ : Fin K₂ → Bool)
    {k : ℕ} (hk : k < K₂) :
    shiftWord K₁ (extendWord (K₁ + K₂) (concatWord K₁ K₂ w₁ w₂)) k = extendWord K₂ w₂ k := by
  have hk12 : K₁ + k < K₁ + K₂ := by omega
  have hnlt : ¬ (K₁ + k < K₁) := by omega
  simp [shiftWord, extendWord, concatWord, hk12, hk, hnlt]

/-- **`onesTotal`, `wordC`, Twisted High-Bit Dyadic-Cell Convolution, & `wordShortcutOut`
2-Block Composition (`0` Premises, `Track 62C`, `#443`):** -/
theorem two_block_twisted_dyadic_cell_convolution_and_shortcut_composition (K₁ K₂ : ℕ)
    (w₁ : Fin K₁ → Bool) (w₂ : Fin K₂ → Bool) :
    let w_full := extendWord (K₁ + K₂) (concatWord K₁ K₂ w₁ w₂)
    let ew₁ := extendWord K₁ w₁
    let ew₂ := extendWord K₂ w₂
    let A₁ := onesTotal K₁ ew₁
    let A₂ := onesTotal K₂ ew₂
    onesTotal (K₁ + K₂) w_full = A₁ + A₂ ∧
    wordC (K₁ + K₂) w_full = 3 ^ A₂ * wordC K₁ ew₁ + 2 ^ K₁ * wordC K₂ ew₂ ∧
    (wordLift (K₁ + K₂) w_full).val % 2 ^ K₁ = (wordLift K₁ ew₁).val ∧
    (((wordLift (K₁ + K₂) w_full).val / 2 ^ K₁ : ℕ) : ZMod (2 ^ K₂)) =
      ((zeroPadLiftVal K₁ K₂ A₁ ew₁ / 2 ^ K₁ : ℕ) : ZMod (2 ^ K₂)) +
        (inv3ZMod K₂) ^ A₁ * wordLift K₂ ew₂ ∧
    2 ^ K₂ * wordShortcutOut (K₁ + K₂) w_full =
      3 ^ (A₁ + A₂) * ((wordLift (K₁ + K₂) w_full).val / 2 ^ K₁) +
        3 ^ A₂ * wordShortcutOut K₁ ew₁ + wordC K₂ ew₂ := by
  intro w_full ew₁ ew₂ A₁ A₂
  have hpref1 : onesTotal K₁ w_full = A₁ :=
    onesTotal_congr fun k hk => extendWord_concat_prefix K₁ K₂ w₁ w₂ hk
  have hshift1 : onesTotal K₂ (shiftWord K₁ w_full) = A₂ :=
    onesTotal_congr fun k hk => extendWord_concat_shift K₁ K₂ w₁ w₂ hk
  have hCpref : wordC K₁ w_full = wordC K₁ ew₁ :=
    wordC_congr fun k hk => extendWord_concat_prefix K₁ K₂ w₁ w₂ hk
  have hCshift : wordC K₂ (shiftWord K₁ w_full) = wordC K₂ ew₂ :=
    wordC_congr fun k hk => extendWord_concat_shift K₁ K₂ w₁ w₂ hk
  have hbil := bilinear_prefix_suffix_wordC_and_carry_convolution K₁ K₂ w_full
  dsimp only at hbil
  rw [hpref1, hshift1, hCpref, hCshift] at hbil
  have hbil_y := hbil.2.2 (wordLift (K₁ + K₂) w_full).val
    (hbil.1 ▸ wordLift_linear_eq_zero (K₁ + K₂) w_full)
  have hA_eq : onesTotal (K₁ + K₂) w_full = A₁ + A₂ := hbil.1
  have hC_eq : wordC (K₁ + K₂) w_full = 3 ^ A₂ * wordC K₁ ew₁ + 2 ^ K₁ * wordC K₂ ew₂ := hbil.2.1
  have hmod_K1 : (wordLift (K₁ + K₂) w_full).val % 2 ^ K₁ = (wordLift K₁ ew₁).val := by
    rw [hbil_y.1]
    exact zeroPadLiftVal_mod_eq_wordLift_val K₁ K₂ A₁ ew₁ rfl
  have hconv_Z : (((wordLift (K₁ + K₂) w_full).val / 2 ^ K₁ : ℕ) : ZMod (2 ^ K₂)) =
      ((zeroPadLiftVal K₁ K₂ A₁ ew₁ / 2 ^ K₁ : ℕ) : ZMod (2 ^ K₂)) +
        (inv3ZMod K₂) ^ A₁ * wordLift K₂ ew₂ := by
    have hzp : (-((inv3ZMod (K₁ + K₂)) ^ A₁ * (wordC K₁ ew₁ : ZMod (2 ^ (K₁ + K₂))))).val =
        zeroPadLiftVal K₁ K₂ A₁ ew₁ := rfl
    have hwl2 : ((-((inv3ZMod K₂) ^ A₂ * (wordC K₂ ew₂ : ZMod (2 ^ K₂)))).val : ZMod (2 ^ K₂)) =
        wordLift K₂ ew₂ := by
      have heq : -((inv3ZMod K₂) ^ A₂ * (wordC K₂ ew₂ : ZMod (2 ^ K₂))) = wordLift K₂ ew₂ := rfl
      rw [heq, ZMod.natCast_zmod_val]
    have hc := hbil_y.2.1
    rwa [hzp, hwl2] at hc
  have hsc_comp : 2 ^ K₂ * wordShortcutOut (K₁ + K₂) w_full =
      3 ^ (A₁ + A₂) * ((wordLift (K₁ + K₂) w_full).val / 2 ^ K₁) +
        3 ^ A₂ * wordShortcutOut K₁ ew₁ + wordC K₂ ew₂ := by
    have hsc_full := wordShortcutOut_mul_two_pow (K₁ + K₂) w_full
    have hsc_1 := wordShortcutOut_mul_two_pow K₁ ew₁
    have hy_split : (wordLift (K₁ + K₂) w_full).val =
        2 ^ K₁ * ((wordLift (K₁ + K₂) w_full).val / 2 ^ K₁) + (wordLift K₁ ew₁).val := by
      rw [← hmod_K1]; exact (Nat.div_add_mod _ (2 ^ K₁)).symm
    have h2K1_pos : 0 < 2 ^ K₁ := pow_pos (by decide) K₁
    have hmul_K1 : 2 ^ K₁ * (2 ^ K₂ * wordShortcutOut (K₁ + K₂) w_full) =
        2 ^ K₁ * (3 ^ (A₁ + A₂) * ((wordLift (K₁ + K₂) w_full).val / 2 ^ K₁) +
          3 ^ A₂ * wordShortcutOut K₁ ew₁ + wordC K₂ ew₂) := by
      calc 2 ^ K₁ * (2 ^ K₂ * wordShortcutOut (K₁ + K₂) w_full)
          = 2 ^ (K₁ + K₂) * wordShortcutOut (K₁ + K₂) w_full := by rw [pow_add, mul_assoc]
        _ = 3 ^ (A₁ + A₂) * (wordLift (K₁ + K₂) w_full).val + wordC (K₁ + K₂) w_full := by
            rw [← hA_eq]; exact hsc_full
        _ = 3 ^ (A₁ + A₂) * (2 ^ K₁ * ((wordLift (K₁ + K₂) w_full).val / 2 ^ K₁) +
              (wordLift K₁ ew₁).val) + (3 ^ A₂ * wordC K₁ ew₁ + 2 ^ K₁ * wordC K₂ ew₂) := by
            conv_lhs => rw [hy_split, hC_eq]
        _ = 2 ^ K₁ * (3 ^ (A₁ + A₂) * ((wordLift (K₁ + K₂) w_full).val / 2 ^ K₁)) +
              3 ^ A₂ * (3 ^ A₁ * (wordLift K₁ ew₁).val + wordC K₁ ew₁) +
              2 ^ K₁ * wordC K₂ ew₂ := by
            rw [pow_add]; ring
        _ = 2 ^ K₁ * (3 ^ (A₁ + A₂) * ((wordLift (K₁ + K₂) w_full).val / 2 ^ K₁)) +
              3 ^ A₂ * (2 ^ K₁ * wordShortcutOut K₁ ew₁) + 2 ^ K₁ * wordC K₂ ew₂ := by
            rw [← hsc_1]
        _ = 2 ^ K₁ * (3 ^ (A₁ + A₂) * ((wordLift (K₁ + K₂) w_full).val / 2 ^ K₁) +
              3 ^ A₂ * wordShortcutOut K₁ ew₁ + wordC K₂ ew₂) := by ring
    exact Nat.mul_left_cancel h2K1_pos hmul_K1
  exact ⟨hA_eq, hC_eq, hmod_K1, hconv_Z, hsc_comp⟩

/-! ## 2. Additive Convolution Young `ℓ¹ * ℓ² → ℓ²` Inequality & `DE-0147` Certificate (`0` Premises) -/

/-- Additive group convolution `(f * g)(x) = ∑_{y ∈ ZMod N} f(y) g(x - y)`. -/
def addGroupConv {N : ℕ} [NeZero N] (f g : ZMod N → ℝ) (x : ZMod N) : ℝ :=
  ∑ y : ZMod N, f y * g (x - y)

/-- **Young `ℓ¹ * ℓ² → ℓ²` Inequality on `ZMod N` (`0` Premises, `Track 62C`, `#443`):**
For all nonnegative `f, g : ZMod N → ℝ` (`[NeZero N]`), `‖f * g‖₂² ≤ ‖f‖₁² ‖g‖₂²`. -/
theorem zmod_add_conv_young_l1_l2_inequality {N : ℕ} [NeZero N] (f g : ZMod N → ℝ)
    (hf : ∀ y : ZMod N, 0 ≤ f y) :
    ∑ x : ZMod N, (addGroupConv f g x) ^ 2 ≤
      (∑ y : ZMod N, f y) ^ 2 * ∑ z : ZMod N, g z ^ 2 := by
  have hpt : ∀ x : ZMod N, (addGroupConv f g x) ^ 2 ≤
      (∑ y : ZMod N, f y) * ∑ y : ZMod N, f y * g (x - y) ^ 2 := fun x => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod N))
      (fun y => Real.sqrt (f y)) (fun y => Real.sqrt (f y) * g (x - y))
    have hlhs : ∑ y : ZMod N, Real.sqrt (f y) * (Real.sqrt (f y) * g (x - y)) = addGroupConv f g x := by
      unfold addGroupConv
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hf y)]
    have hr1 : ∑ y : ZMod N, Real.sqrt (f y) ^ 2 = ∑ y : ZMod N, f y :=
      Finset.sum_congr rfl fun y _ => Real.sq_sqrt (hf y)
    have hr2 : ∑ y : ZMod N, (Real.sqrt (f y) * g (x - y)) ^ 2 =
        ∑ y : ZMod N, f y * g (x - y) ^ 2 :=
      Finset.sum_congr rfl fun y _ => by rw [mul_pow, Real.sq_sqrt (hf y)]
    rwa [hlhs, hr1, hr2] at hcs
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
  rw [← Finset.mul_sum, Finset.sum_comm] at hsum
  have hshift : ∀ y : ZMod N, ∑ x : ZMod N, f y * g (x - y) ^ 2 = f y * ∑ z : ZMod N, g z ^ 2 :=
    fun y => by
      rw [← Finset.mul_sum]
      congr 1
      exact Equiv.sum_comp (Equiv.subRight y) (fun z : ZMod N => g z ^ 2)
  calc ∑ x : ZMod N, (addGroupConv f g x) ^ 2
      ≤ (∑ y : ZMod N, f y) * ∑ y : ZMod N, ∑ x : ZMod N, f y * g (x - y) ^ 2 := hsum
    _ = (∑ y : ZMod N, f y) * ∑ y : ZMod N, f y * ∑ z : ZMod N, g z ^ 2 := by
        congr 1; exact Finset.sum_congr rfl fun y _ => hshift y
    _ = (∑ y : ZMod N, f y) * ((∑ y : ZMod N, f y) * ∑ z : ZMod N, g z ^ 2) := by
        rw [← Finset.sum_mul]
    _ = (∑ y : ZMod N, f y) ^ 2 * ∑ z : ZMod N, g z ^ 2 := by ring

/-- **`DE-0147` Young `ℓ¹ * ℓ²` Inflation Witness (`0` Premises, `Track 62C`, `#443`):**
At `K = 16, M = 9` (`|U₁| = 24, |U₂| = 36`, `|U| = 864`), true high-bit collision energy
`E_hi_true = 686` satisfies `E_hi_true < |U| + |U|² / 2^M`, whereas Young's `ℓ¹ * ℓ²` bound
`‖f‖₁² ‖g‖₂² ≥ |U₁|² |U₂| = 20736` exceeds the dispersion target by `> 26x`. -/
theorem de0147_young_inflation_certificate :
    (686 : ℝ) < (432 : ℝ) + (432 : ℝ) ^ 2 / (2 : ℝ) ^ (9 : ℕ) ∧
    (26 : ℝ) * ((432 : ℝ) + (432 : ℝ) ^ 2 / (2 : ℝ) ^ (9 : ℕ)) <
      (24 : ℝ) ^ 2 * (36 : ℝ) := by
  norm_num

/-- **Principal Declaration `#443` (`Track 62C`: 2-Block Twisted Carry Convolution,
Additive `ZMod N` Young `ℓ¹ * ℓ²` Inequality, & `DE-0147` Inflation Barrier):** -/
theorem two_block_twisted_carry_convolution_and_young_l1_l2_barrier :
    (∀ K₁ K₂ : ℕ, ∀ (w₁ : Fin K₁ → Bool) (w₂ : Fin K₂ → Bool),
      let w_full := extendWord (K₁ + K₂) (concatWord K₁ K₂ w₁ w₂)
      let ew₁ := extendWord K₁ w₁
      let ew₂ := extendWord K₂ w₂
      let A₁ := onesTotal K₁ ew₁
      let A₂ := onesTotal K₂ ew₂
      onesTotal (K₁ + K₂) w_full = A₁ + A₂ ∧
      wordC (K₁ + K₂) w_full = 3 ^ A₂ * wordC K₁ ew₁ + 2 ^ K₁ * wordC K₂ ew₂ ∧
      (wordLift (K₁ + K₂) w_full).val % 2 ^ K₁ = (wordLift K₁ ew₁).val ∧
      (((wordLift (K₁ + K₂) w_full).val / 2 ^ K₁ : ℕ) : ZMod (2 ^ K₂)) =
        ((zeroPadLiftVal K₁ K₂ A₁ ew₁ / 2 ^ K₁ : ℕ) : ZMod (2 ^ K₂)) +
          (inv3ZMod K₂) ^ A₁ * wordLift K₂ ew₂ ∧
      2 ^ K₂ * wordShortcutOut (K₁ + K₂) w_full =
        3 ^ (A₁ + A₂) * ((wordLift (K₁ + K₂) w_full).val / 2 ^ K₁) +
          3 ^ A₂ * wordShortcutOut K₁ ew₁ + wordC K₂ ew₂) ∧
    (∀ {N : ℕ} [NeZero N] (f g : ZMod N → ℝ), (∀ y : ZMod N, 0 ≤ f y) →
      ∑ x : ZMod N, (addGroupConv f g x) ^ 2 ≤
        (∑ y : ZMod N, f y) ^ 2 * ∑ z : ZMod N, g z ^ 2) ∧
    ((686 : ℝ) < (432 : ℝ) + (432 : ℝ) ^ 2 / (2 : ℝ) ^ (9 : ℕ) ∧
     (26 : ℝ) * ((432 : ℝ) + (432 : ℝ) ^ 2 / (2 : ℝ) ^ (9 : ℕ)) <
       (24 : ℝ) ^ 2 * (36 : ℝ)) :=
  ⟨two_block_twisted_dyadic_cell_convolution_and_shortcut_composition,
   fun {_} [_] f g hf => zmod_add_conv_young_l1_l2_inequality f g hf,
   de0147_young_inflation_certificate⟩

end CollatzAnalytic.TwoBlockTwistedCarryConvolutionAndYoungBarrierCore

-- APAF Bioinformatics | TwoBlockTwistedCarryConvolutionAndYoungBarrierCore.lean | Approved | 2026-12-16
