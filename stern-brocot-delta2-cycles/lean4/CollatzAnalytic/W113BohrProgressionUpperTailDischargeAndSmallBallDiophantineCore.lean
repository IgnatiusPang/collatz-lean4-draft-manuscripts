/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.W113ThreeAdicBohrBallPrefixPeelingAndSelfSimilarRecursionCore

/-!
# Upper Bohr-Tail Discharge, Exact Diophantine Lift, & Fixed-`t` Slice Cap (`Track 77C`, `#519`)

Establishes three unconditional (`0`-premise) bounds around `#515`'s Bohr progression and
`#517`'s physical Bohr-ball energy:

1. **Unconditional Upper-Tail Bohr-Progression Discharge (`0` Premises):**
   `w113_bohr_progression_upper_tail_unconditional`: for every `L' ∈ [3^A / 4, (3^A - 1) / 2]`
   with `1 ≤ L'`, `#506` Plancherel on `ZMod (3^A)` gives
   `(1 / L') * ∑_{k = 1}^{L'} ‖zmodFT (3^A) ν (k * s_inv)‖² ≤ 24 * A / |U|`
   unconditionally, completely discharging the top dyadic regime of `W113BohrProgressionL2Bound`.
2. **Exact Integer Diophantine Lift for `3`-Adic Bohr Collisions (`0` Premises):**
   `w113_bohr_ball_exact_integer_diophantine_lift`: every `mod 3^A` Bohr collision
   `wordC(u) - wordC(v) ≡ t * 2^{K + M} (mod 3^A)` with `|t| ≤ (2 * 3^A) / 2^M` lifts to an
   exact integer identity `wordC(u) - wordC(v) = t * 2^{K + M} + q * 3^A` with `|q| ≤ 3 * 2^K`.
3. **Unconditional Fixed-`t` Shifted Collision Slice Cap (`0` Premises):**
   `w113_bohr_ball_fixed_t_slice_cap`: every fixed shift `t : ZMod (3^A)` contributes at most
   `6 * A * |U|` pairs `(u, v) ∈ U × U` (`≤ 3 * A * |U|`).
-/

namespace CollatzAnalytic.W113BohrProgressionUpperTailDischargeAndSmallBallDiophantineCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SpitzerBallotCore
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.ConstantBandSliceExtinctionCore
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
open CollatzAnalytic.HighCarryShortcutOutputFibreMultiplicityCore
open CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase
open CollatzAnalytic.OpenAISelfSimilarDyadicCellAndShortWindowAPReductionCore
open CollatzAnalytic.OneBlockDispersionHoverExpulsionAndGlobal35TubeCore
open CollatzAnalytic.W113TubeFrostmanPointBallAndPrefixRadixDischargeCore
open CollatzAnalytic.W113TwoAdicToThreeAdicPrefixAdditiveEnergyBridgeCore
open CollatzAnalytic.W113ExactIntegerLiftAndDE0161PrefixAdditiveEnergyBarrierCore
open CollatzAnalytic.W113ThreeAdicFejerBohrKernelDualityCore
open CollatzAnalytic.W113ThreeAdicWordCInjectivityAndDiagonalL2CapCore
open CollatzAnalytic.W113ThreeAdicExactProductFactorisationAndCosetFibreBase
open CollatzAnalytic.W113ThreeAdicExactProductFactorisationAndCosetFibreCore
open CollatzAnalytic.W113ThreeAdicBohrBallCollisionReductionAnd135ExpulsionCore
open CollatzAnalytic.W113ThreeAdicBohrBallPrefixPeelingAndSelfSimilarRecursionCore

/-! ## 1. Unconditional Upper-Tail Bohr-Progression Discharge (`0` Premises) -/

/-- **Unconditional Upper-Tail Bohr-Progression Discharge (`0` Premises, `#519`):**
For any `W_strip < 2`, `1 ≤ A`, non-empty `U ⊆ w113TubeStrip a_base W_strip K A`, `s_inv * s = 1`,
and `L'` satisfying `3^A / 4 ≤ L' ≤ (3^A - 1) / 2` and `1 ≤ L'`, `#506` Plancherel gives
`(1 / L') * ∑_{k=1}^{L'} ‖zmodFT (3^A) ν (k * s_inv)‖² ≤ 24 * A / |U|` unconditionally. -/
theorem w113_bohr_progression_upper_tail_unconditional
    (a_base W_strip : ℝ) (hW2 : W_strip < 2)
    (K A L' : ℕ) (hA : 1 ≤ A) (hL1 : 1 ≤ L')
    (hL_lo : 3 ^ A / 4 ≤ L') (hL_hi : L' ≤ (3 ^ A - 1) / 2)
    (U : Finset (Fin K → Bool)) (hUne : U.Nonempty)
    (hU_sub : U ⊆ w113TubeStrip a_base W_strip K A)
    (s s_inv : ZMod (3 ^ A)) (hinv : s_inv * s = 1) :
    let ν := wordCThreeAdicMeasure K A U
    (1 / (L' : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L',
        ‖zmodFT (3 ^ A) ν (((k : ℕ) : ZMod (3 ^ A)) * s_inv)‖ ^ 2 ≤
      24 * (A : ℝ) / (U.card : ℝ) := by
  intro ν
  have h3A_pos : 0 < 3 ^ A := pow_pos (by decide) A
  have hL_lt : L' < 3 ^ A := by omega
  have hinj : Set.InjOn (fun k : ℕ => ((k : ℕ) : ZMod (3 ^ A)) * s_inv)
      ((Finset.Icc (1 : ℕ) L' : Finset ℕ) : Set ℕ) := by
    intro k₁ hk1 k₂ hk2 heq
    rw [Finset.mem_coe, Finset.mem_Icc] at hk1 hk2
    dsimp only at heq
    have hmul : (((k₁ : ℕ) : ZMod (3 ^ A)) * s_inv) * s =
        (((k₂ : ℕ) : ZMod (3 ^ A)) * s_inv) * s := by rw [heq]
    rw [mul_assoc, hinv, mul_one, mul_assoc, hinv, mul_one] at hmul
    have hv := congrArg ZMod.val hmul
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hk1.2.trans_lt hL_lt),
      Nat.mod_eq_of_lt (hk2.2.trans_lt hL_lt)] at hv
  have hsum_sub : ∑ k ∈ Finset.Icc (1 : ℕ) L',
        ‖zmodFT (3 ^ A) ν (((k : ℕ) : ZMod (3 ^ A)) * s_inv)‖ ^ 2 ≤
      ∑ η : ZMod (3 ^ A), ‖zmodFT (3 ^ A) ν η‖ ^ 2 := by
    rw [← Finset.sum_image (f := fun η => ‖zmodFT (3 ^ A) ν η‖ ^ 2) hinj]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hpars := parseval_zmodFT (3 ^ A) h3A_pos ν
  have hpowC : ((3 ^ A : ℕ) : ℝ) = (3 : ℝ) ^ A := by push_cast; rfl
  rw [hpowC] at hpars
  have hl2 := w113_subset_three_adic_l2_le a_base W_strip hW2 K A hA U hUne hU_sub
  have hpars_bd : ∑ η : ZMod (3 ^ A), ‖zmodFT (3 ^ A) ν η‖ ^ 2 ≤
      (3 : ℝ) ^ A * (3 * (A : ℝ) / (U.card : ℝ)) := by
    rw [hpars]
    exact mul_le_mul_of_nonneg_left hl2 (by positivity)
  have h3A_8L : 3 ^ A ≤ 8 * L' := by
    by_cases hA1 : A = 1
    · subst hA1; norm_num at *; omega
    · have hA2 : 2 ≤ A := by omega
      have h9 : 9 ≤ 3 ^ A := calc
        9 = 3 ^ 2 := by decide
        _ ≤ 3 ^ A := Nat.pow_le_pow_right (by decide) hA2
      have hdm : 4 * (3 ^ A / 4) + 3 ^ A % 4 = 3 ^ A := Nat.div_add_mod (3 ^ A) 4
      have hrem : 3 ^ A % 4 < 4 := Nat.mod_lt _ (by decide)
      omega
  have h3A_8LR : (3 : ℝ) ^ A ≤ 8 * (L' : ℝ) := by exact_mod_cast h3A_8L
  have hL_pos : (0 : ℝ) < (L' : ℝ) := Nat.cast_pos.mpr hL1
  calc (1 / (L' : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L',
        ‖zmodFT (3 ^ A) ν (((k : ℕ) : ZMod (3 ^ A)) * s_inv)‖ ^ 2
      ≤ (1 / (L' : ℝ)) * ((3 : ℝ) ^ A * (3 * (A : ℝ) / (U.card : ℝ))) :=
        mul_le_mul_of_nonneg_left (hsum_sub.trans hpars_bd) (by positivity)
    _ ≤ (1 / (L' : ℝ)) * ((8 * (L' : ℝ)) * (3 * (A : ℝ) / (U.card : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3A_8LR (by positivity)) (by positivity)
    _ = 24 * (A : ℝ) / (U.card : ℝ) := by field_simp [hL_pos.ne']; ring

/-! ## 2. Exact Integer Diophantine Lift & Fixed-`t` Slice Cap (`0` Premises) -/

/-- **Exact Integer Diophantine Lift for `3`-Adic Bohr Collisions (`0` Premises, `#519`):**
Every collision `wordC(u) - wordC(v) ≡ t * 2^{K + M} (mod 3^A)` with `|t| ≤ (2 * 3^A) / 2^M`
lifts to an exact integer identity `wordC(u) - wordC(v) = t * 2^{K + M} + q * 3^A` with
`|q| ≤ 3 * 2^K`. -/
theorem w113_bohr_ball_exact_integer_diophantine_lift (K M A : ℕ) (u v : Fin K → Bool)
    (hu : onesTotal K (extendWord K u) = A) (hv : onesTotal K (extendWord K v) = A)
    (t : ℤ) (ht : |t| ≤ (((2 * 3 ^ A) / 2 ^ M : ℕ) : ℤ))
    (hcon : ((wordC K (extendWord K u) : ℤ) - (wordC K (extendWord K v) : ℤ) : ZMod (3 ^ A)) =
      ((t * (2 : ℤ) ^ (K + M) : ℤ) : ZMod (3 ^ A))) :
    ∃ q : ℤ,
      (wordC K (extendWord K u) : ℤ) - (wordC K (extendWord K v) : ℤ) =
        t * (2 : ℤ) ^ (K + M) + q * (3 : ℤ) ^ A ∧
      |q| ≤ 3 * (2 : ℤ) ^ K := by
  have hdvd : ((3 ^ A : ℕ) : ℤ) ∣
      ((wordC K (extendWord K u) : ℤ) - (wordC K (extendWord K v) : ℤ)) - t * (2 : ℤ) ^ (K + M) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ A)).mp ?_
    push_cast at hcon ⊢
    exact sub_eq_zero.mpr hcon
  rcases hdvd with ⟨q, hq⟩
  have hpowC : ((3 ^ A : ℕ) : ℤ) = (3 : ℤ) ^ A := by push_cast; rfl
  have hid : (wordC K (extendWord K u) : ℤ) - (wordC K (extendWord K v) : ℤ) =
      t * (2 : ℤ) ^ (K + M) + q * (3 : ℤ) ^ A := by
    rw [hpowC] at hq
    linarith
  have hu_lt : wordC K (extendWord K u) < 3 ^ A * 2 ^ K := by
    simpa [hu] using wordC_lt_three_pow_mul_two_pow K (extendWord K u)
  have hv_lt : wordC K (extendWord K v) < 3 ^ A * 2 ^ K := by
    simpa [hv] using wordC_lt_three_pow_mul_two_pow K (extendWord K v)
  have hdiff_abs : |(wordC K (extendWord K u) : ℤ) - (wordC K (extendWord K v) : ℤ)| ≤
      (3 : ℤ) ^ A * (2 : ℤ) ^ K := by
    rw [abs_le]
    have huZ : (wordC K (extendWord K u) : ℤ) < (3 : ℤ) ^ A * (2 : ℤ) ^ K := by exact_mod_cast hu_lt
    have hvZ : (wordC K (extendWord K v) : ℤ) < (3 : ℤ) ^ A * (2 : ℤ) ^ K := by exact_mod_cast hv_lt
    constructor <;> omega
  have hdiv_mul : (((2 * 3 ^ A) / 2 ^ M : ℕ) : ℤ) * (2 : ℤ) ^ M ≤ 2 * (3 : ℤ) ^ A := by
    exact_mod_cast Nat.div_mul_le_self (2 * 3 ^ A) (2 ^ M)
  have ht2M : |t| * (2 : ℤ) ^ M ≤ 2 * (3 : ℤ) ^ A :=
    (mul_le_mul_of_nonneg_right ht (by positivity)).trans hdiv_mul
  have htKM : |t * (2 : ℤ) ^ (K + M)| ≤ 2 * (3 : ℤ) ^ A * (2 : ℤ) ^ K := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ (K + M)), pow_add]
    calc |t| * ((2 : ℤ) ^ K * (2 : ℤ) ^ M)
        = (|t| * (2 : ℤ) ^ M) * (2 : ℤ) ^ K := by ring
      _ ≤ (2 * (3 : ℤ) ^ A) * (2 : ℤ) ^ K := mul_le_mul_of_nonneg_right ht2M (by positivity)
      _ = 2 * (3 : ℤ) ^ A * (2 : ℤ) ^ K := by ring
  have hq3A : |q| * (3 : ℤ) ^ A ≤ (3 * (2 : ℤ) ^ K) * (3 : ℤ) ^ A := by
    have hq_eq : q * (3 : ℤ) ^ A =
        ((wordC K (extendWord K u) : ℤ) - (wordC K (extendWord K v) : ℤ)) - t * (2 : ℤ) ^ (K + M) := by
      linarith
    have h1 : |q * (3 : ℤ) ^ A| = |q| * (3 : ℤ) ^ A := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ A)]
    have h2 : |((wordC K (extendWord K u) : ℤ) - (wordC K (extendWord K v) : ℤ)) - t * (2 : ℤ) ^ (K + M)| ≤
        |(wordC K (extendWord K u) : ℤ) - (wordC K (extendWord K v) : ℤ)| + |t * (2 : ℤ) ^ (K + M)| :=
      abs_sub _ _
    rw [← h1, hq_eq]
    linarith [hdiff_abs, htKM]
  have h3A_pos : (0 : ℤ) < (3 : ℤ) ^ A := by positivity
  exact ⟨q, hid, le_of_mul_le_mul_right hq3A h3A_pos⟩

/-- **Unconditional Fixed-`t` Shifted Collision Slice Cap (`0` Premises, `#519`):**
For every `W_strip < 2`, `1 ≤ A`, `U ⊆ w113TubeStrip a_base W_strip K A`, `s_inv * s = 1`,
and shift `t : ZMod (3^A)`, at most `6 * A * |U|` pairs `(u, v) ∈ U × U` satisfy
`bohrMap K A s_inv u - bohrMap K A s_inv v = t`. -/
theorem w113_bohr_ball_fixed_t_slice_cap (a_base W_strip : ℝ) (hW2 : W_strip < 2)
    (K A : ℕ) (hA : 1 ≤ A) (U : Finset (Fin K → Bool))
    (hU_sub : U ⊆ w113TubeStrip a_base W_strip K A)
    (s s_inv t : ZMod (3 ^ A)) (hinv : s_inv * s = 1) :
    (((U ×ˢ U).filter (fun p => bohrMap K A s_inv p.1 - bohrMap K A s_inv p.2 = t)).card : ℝ) ≤
      6 * (A : ℝ) * (U.card : ℝ) := by
  have h3 := w113_bohr_ball_fixed_shift_slice_le a_base W_strip hW2 K A hA U hU_sub s s_inv t hinv
  have hnon : 0 ≤ (A : ℝ) * (U.card : ℝ) := by positivity
  linarith

/-! ## 3. Principal Declaration `#519` (`Track 77C`) -/

/-- **Principal Declaration `#519` (`Track 77C`: Upper Bohr-Tail Discharge & Diophantine Lift):**
1. Unconditional upper-tail Bohr average cap `≤ 24 * A / |U|` on `[3^A / 4, (3^A - 1) / 2]`.
2. Exact Diophantine integer lift `wordC(u) - wordC(v) = t * 2^{K+M} + q * 3^A` with `|q| ≤ 3 * 2^K`.
3. Unconditional fixed-`t` shifted slice cap `≤ 6 * A * |U|`. -/
theorem w113_bohr_progression_upper_tail_and_diophantine_lift :
    (∀ (a_base W_strip : ℝ), W_strip < 2 →
      ∀ (K A L' : ℕ), 1 ≤ A → 1 ≤ L' → 3 ^ A / 4 ≤ L' → L' ≤ (3 ^ A - 1) / 2 →
      ∀ (U : Finset (Fin K → Bool)), U.Nonempty →
      U ⊆ w113TubeStrip a_base W_strip K A →
      ∀ (s s_inv : ZMod (3 ^ A)), s_inv * s = 1 →
      (1 / (L' : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) L',
          ‖zmodFT (3 ^ A) (wordCThreeAdicMeasure K A U)
            (((k : ℕ) : ZMod (3 ^ A)) * s_inv)‖ ^ 2 ≤
        24 * (A : ℝ) / (U.card : ℝ)) ∧
    (∀ (K M A : ℕ) (u v : Fin K → Bool),
      onesTotal K (extendWord K u) = A → onesTotal K (extendWord K v) = A →
      ∀ t : ℤ, |t| ≤ (((2 * 3 ^ A) / 2 ^ M : ℕ) : ℤ) →
      ((wordC K (extendWord K u) : ℤ) - (wordC K (extendWord K v) : ℤ) : ZMod (3 ^ A)) =
        ((t * (2 : ℤ) ^ (K + M) : ℤ) : ZMod (3 ^ A)) →
      ∃ q : ℤ,
        (wordC K (extendWord K u) : ℤ) - (wordC K (extendWord K v) : ℤ) =
          t * (2 : ℤ) ^ (K + M) + q * (3 : ℤ) ^ A ∧ |q| ≤ 3 * (2 : ℤ) ^ K) ∧
    (∀ (a_base W_strip : ℝ), W_strip < 2 →
      ∀ (K A : ℕ), 1 ≤ A →
      ∀ (U : Finset (Fin K → Bool)), U ⊆ w113TubeStrip a_base W_strip K A →
      ∀ (s s_inv t : ZMod (3 ^ A)), s_inv * s = 1 →
      (((U ×ˢ U).filter (fun p => bohrMap K A s_inv p.1 - bohrMap K A s_inv p.2 = t)).card : ℝ) ≤
        6 * (A : ℝ) * (U.card : ℝ)) :=
  ⟨w113_bohr_progression_upper_tail_unconditional,
   w113_bohr_ball_exact_integer_diophantine_lift,
   w113_bohr_ball_fixed_t_slice_cap⟩

end CollatzAnalytic.W113BohrProgressionUpperTailDischargeAndSmallBallDiophantineCore

-- APAF Bioinformatics | W113BohrProgressionUpperTailDischargeAndSmallBallDiophantineCore.lean | Approved | 2026-12-17
