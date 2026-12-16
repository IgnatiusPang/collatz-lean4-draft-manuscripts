/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.HighCarryPointConvolutionParsevalAndF3SeparationCore
import CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase

/-!
# High-Carry Shortcut-Output Equivalence & Polynomial Fibre Cap (`Track 60C`, `#430`)

Establishes the exact arithmetic equivalence turning high-carry collision energy in `ZMod (2^M)`
into `wordShortcutOut` additive dispersion and caps its cycle fibre multiplicity:

1. **`wordShortcutOut` & `iterShortcut_eq_quot_add_wordShortcutOut`:**
   For any parity word `w` of length `K`, defines `wordShortcutOut K w = (3^(A₁) * (wordLift K w).val + wordC K w) / 2^K`,
   proves `(wordLift K (wordAt (parityVec K y))).val = y % 2^K` and the exact residue-quotient
   identity `iterShortcut K y = 3^(A₁(y)) * (y / 2^K) + wordShortcutOut K (wordAt (parityVec K y))`.
2. **`alpha_div_two_pow_eq_neg_inv3_mul_wordShortcutOut` & `high_carry_point_convolution_eq_shortcut_output_diff`:**
   Proves `((α₁ / 2^K : ℕ) : ZMod (2^M)) = -(inv3ZMod M)^A₁ * (wordShortcutOut K w : ZMod (2^M))`
   and equates `2^K ≤ y₀ < B * 2^K` to `wordLift M (shiftWord K w) - wordShortcutOut K w = 3^A₁ * r₀` (`1 ≤ r₀ < B`).
3. **`primitive_cycle_wordShortcutOut_fibre_cap` (`#430`):**
   On any primitive shortcut cycle (`1 ≤ S`, `x_min ≤ y_t`), proves:
   - fixed-`(A, z)` fibre `|U_{B, A, z}| ≤ B` (injection `t ↦ y_t / 2^K ∈ Finset.range B`),
   - total `z`-fibre `|U_{B, z}| ≤ B * (K + 1)`, and
   - `delta_eq_h_subhalf_minimax_cert`: `h * (1 + h) / 2 < 46 / 100 < 1 / 2` at `h = 10000 / 17217`.
-/

namespace CollatzAnalytic.HighCarryShortcutOutputFibreMultiplicityCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.ZeroCarryHighWordPointConvolutionCore
open CollatzAnalytic.HighCarryPointConvolutionParsevalAndF3SeparationCore
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase

private instance instNeZeroTwoPowHCO (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. `wordShortcutOut` & Exact Shortcut-Output Decomposition -/

/-- Exact integer `K`-step shortcut output of the canonical minimal `2^K`-residue `wordLift K w`. -/
noncomputable def wordShortcutOut (K : ℕ) (w : ℕ → Bool) : ℕ :=
  (3 ^ onesTotal K w * (wordLift K w).val + wordC K w) / 2 ^ K

/-- Exact divisibility witness: `2^K * wordShortcutOut K w = 3^(onesTotal K w) * (wordLift K w).val + wordC K w`. -/
theorem wordShortcutOut_mul_two_pow (K : ℕ) (w : ℕ → Bool) :
    2 ^ K * wordShortcutOut K w = 3 ^ onesTotal K w * (wordLift K w).val + wordC K w := by
  have hdvd : 2 ^ K ∣ 3 ^ onesTotal K w * (wordLift K w).val + wordC K w :=
    (ZMod.natCast_eq_zero_iff _ (2 ^ K)).mp (wordLift_linear_eq_zero K w)
  exact Nat.mul_div_cancel' hdvd

/-- **`iterShortcut` Residue-Quotient Decomposition (`Track 60C`, `#430`):**
For every `K` and `y : ℕ`, with `w := wordAt (parityVec K y)`:
`(wordLift K w).val = y % 2^K` and `iterShortcut K y = 3^(onesTotal K w) * (y / 2^K) + wordShortcutOut K w`. -/
theorem iterShortcut_eq_quot_add_wordShortcutOut (K y : ℕ) :
    let w := CollatzLean.wordAt (parityVec K y)
    (wordLift K w).val = y % 2 ^ K ∧
      iterShortcut K y = 3 ^ onesTotal K w * (y / 2 ^ K) + wordShortcutOut K w := by
  intro w
  have hlen : (parityVec K y).length = K := parityVec_length K y
  have hones : onesTotal K w = shortcutOnes (parityVec K y) := by
    simpa [w, hlen] using onesTotal_eq_shortcutOnes (parityVec K y)
  have hwc : wordC K w = shortcutWordDrift (parityVec K y) := by
    simpa [w, hlen] using wordC_eq_shortcutWordDrift (parityVec K y)
  have hdio := parityVec_shortcut_diophantine K y
  rw [← hones, ← hwc] at hdio
  have hz_y : ((3 ^ onesTotal K w * y + wordC K w : ℕ) : ZMod (2 ^ K)) = 0 := by
    rw [← hdio, ZMod.natCast_eq_zero_iff]
    exact dvd_mul_right (2 ^ K) (iterShortcut K y)
  have hz_lift : ((3 ^ onesTotal K w * (wordLift K w).val + wordC K w : ℕ) : ZMod (2 ^ K)) = 0 :=
    wordLift_linear_eq_zero K w
  have hdiffZ : (3 : ZMod (2 ^ K)) ^ onesTotal K w * ((wordLift K w).val : ZMod (2 ^ K)) =
      (3 : ZMod (2 ^ K)) ^ onesTotal K w * (y : ZMod (2 ^ K)) := by
    have h1 : (3 : ZMod (2 ^ K)) ^ onesTotal K w * ((wordLift K w).val : ZMod (2 ^ K)) +
        (wordC K w : ZMod (2 ^ K)) = 0 := by push_cast at hz_lift ⊢; exact hz_lift
    have h2 : (3 : ZMod (2 ^ K)) ^ onesTotal K w * (y : ZMod (2 ^ K)) +
        (wordC K w : ZMod (2 ^ K)) = 0 := by push_cast at hz_y ⊢; exact hz_y
    linear_combination h1 - h2
  have hcast_eq : ((wordLift K w).val : ZMod (2 ^ K)) = (y : ZMod (2 ^ K)) := by
    have hmul := congrArg (fun z => (inv3ZMod K) ^ onesTotal K w * z) hdiffZ
    rw [← mul_assoc, ← mul_assoc, mul_comm ((inv3ZMod K) ^ onesTotal K w), inv3_pow_cancel,
      one_mul, one_mul] at hmul
    exact hmul
  have hval_lt : (wordLift K w).val < 2 ^ K := ZMod.val_lt _
  have hval_eq : (wordLift K w).val = y % 2 ^ K := by
    have hv := congrArg ZMod.val hcast_eq
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hval_lt] at hv
  refine ⟨hval_eq, ?_⟩
  have h2K_pos : 0 < 2 ^ K := pow_pos (by decide) K
  have hy_split : y = 2 ^ K * (y / 2 ^ K) + (wordLift K w).val := by
    rw [hval_eq]
    exact (Nat.div_add_mod y (2 ^ K)).symm
  have hmul_eq : 2 ^ K * iterShortcut K y =
      2 ^ K * (3 ^ onesTotal K w * (y / 2 ^ K) + wordShortcutOut K w) := by
    calc 2 ^ K * iterShortcut K y
        = 3 ^ onesTotal K w * y + wordC K w := hdio
      _ = 3 ^ onesTotal K w * (2 ^ K * (y / 2 ^ K) + (wordLift K w).val) + wordC K w := by
          rw [← hy_split]
      _ = 2 ^ K * (3 ^ onesTotal K w * (y / 2 ^ K)) +
            (3 ^ onesTotal K w * (wordLift K w).val + wordC K w) := by ring
      _ = 2 ^ K * (3 ^ onesTotal K w * (y / 2 ^ K)) + 2 ^ K * wordShortcutOut K w := by
          rw [wordShortcutOut_mul_two_pow]
      _ = 2 ^ K * (3 ^ onesTotal K w * (y / 2 ^ K) + wordShortcutOut K w) := by ring
  exact Nat.mul_left_cancel h2K_pos hmul_eq

/-! ## 2. Exact High-Carry Equivalence to `wordShortcutOut` in `ZMod (2^M)` -/

/-- **Carry-to-Shortcut-Output Algebraic Identity (`Track 60C`, `#430`):**
`((α₁ / 2^K : ℕ) : ZMod (2^M)) = -((inv3ZMod M) ^ A₁ * (wordShortcutOut K w : ZMod (2^M)))`. -/
theorem alpha_div_two_pow_eq_neg_inv3_mul_wordShortcutOut (K M : ℕ) (_hK : 1 ≤ K) (_hM : 1 ≤ M)
    (w : ℕ → Bool) :
    let A₁ : ℕ := onesTotal K w
    let α₁ : ℕ := (-((inv3ZMod (K + M)) ^ A₁ * (wordC K w : ZMod (2 ^ (K + M))))).val
    ((α₁ / 2 ^ K : ℕ) : ZMod (2 ^ M)) =
      -((inv3ZMod M) ^ A₁ * (wordShortcutOut K w : ZMod (2 ^ M))) := by
  intro A₁ α₁
  set αZ : ZMod (2 ^ (K + M)) := -((inv3ZMod (K + M)) ^ A₁ * (wordC K w : ZMod (2 ^ (K + M))))
  have hcast : ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.le_add_right K M)) (ZMod (2 ^ K)) αZ =
      wordLift K w := by
    have hinv := inv3_castHom_eq (Nat.le_add_right K M)
    set φ := ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.le_add_right K M)) (ZMod (2 ^ K))
    change φ (-((inv3ZMod (K + M)) ^ A₁ * (wordC K w : ZMod (2 ^ (K + M))))) =
      -((inv3ZMod K) ^ A₁ * (wordC K w : ZMod (2 ^ K)))
    rw [map_neg, map_mul, map_pow, map_natCast]
    dsimp [φ] at hinv ⊢
    rw [hinv]
  have hnat_cast : (α₁ : ZMod (2 ^ K)) = wordLift K w := by
    have h1 : ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.le_add_right K M)) (ZMod (2 ^ K))
        (α₁ : ZMod (2 ^ (K + M))) = (α₁ : ZMod (2 ^ K)) := map_natCast _ α₁
    have h2 : (α₁ : ZMod (2 ^ (K + M))) = αZ := ZMod.natCast_zmod_val αZ
    rw [h2, hcast] at h1
    exact h1.symm
  have hmod_eq : α₁ % 2 ^ K = (wordLift K w).val := by
    have hval := congrArg ZMod.val hnat_cast
    have hltK : (wordLift K w).val < 2 ^ K := ZMod.val_lt _
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hltK] using hval
  have hα_split : α₁ = 2 ^ K * (α₁ / 2 ^ K) + (wordLift K w).val := by
    rw [← hmod_eq]
    exact (Nat.div_add_mod α₁ (2 ^ K)).symm
  have hdvd_KM : 2 ^ (K + M) ∣ 3 ^ A₁ * α₁ + wordC K w := by
    rw [← ZMod.natCast_eq_zero_iff _ (2 ^ (K + M))]
    calc (((3 ^ A₁ * α₁ + wordC K w : ℕ) : ZMod (2 ^ (K + M))))
        = (3 : ZMod (2 ^ (K + M))) ^ A₁ * (αZ.val : ZMod (2 ^ (K + M))) +
            (wordC K w : ZMod (2 ^ (K + M))) := by push_cast; rfl
      _ = (3 : ZMod (2 ^ (K + M))) ^ A₁ * αZ + (wordC K w : ZMod (2 ^ (K + M))) := by
          rw [ZMod.natCast_zmod_val αZ]
      _ = -(((3 : ZMod (2 ^ (K + M))) ^ A₁ * (inv3ZMod (K + M)) ^ A₁) *
              (wordC K w : ZMod (2 ^ (K + M)))) + (wordC K w : ZMod (2 ^ (K + M))) := by
          dsimp [αZ]; ring
      _ = 0 := by rw [inv3_pow_cancel, one_mul]; ring
  have hid : 3 ^ A₁ * α₁ + wordC K w = 2 ^ K * (3 ^ A₁ * (α₁ / 2 ^ K) + wordShortcutOut K w) := by
    calc 3 ^ A₁ * α₁ + wordC K w
        = 3 ^ A₁ * (2 ^ K * (α₁ / 2 ^ K) + (wordLift K w).val) + wordC K w := by rw [← hα_split]
      _ = 2 ^ K * (3 ^ A₁ * (α₁ / 2 ^ K)) + (3 ^ A₁ * (wordLift K w).val + wordC K w) := by ring
      _ = 2 ^ K * (3 ^ A₁ * (α₁ / 2 ^ K)) + 2 ^ K * wordShortcutOut K w := by
          dsimp [A₁]; rw [wordShortcutOut_mul_two_pow]
      _ = 2 ^ K * (3 ^ A₁ * (α₁ / 2 ^ K) + wordShortcutOut K w) := by ring
  have hdvd_M : 2 ^ M ∣ 3 ^ A₁ * (α₁ / 2 ^ K) + wordShortcutOut K w := by
    rw [pow_add, hid] at hdvd_KM
    exact (Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 2) K)).mp hdvd_KM
  have hzM : ((3 ^ A₁ * (α₁ / 2 ^ K) + wordShortcutOut K w : ℕ) : ZMod (2 ^ M)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ (2 ^ M)).mpr hdvd_M
  have hmul : (inv3ZMod M) ^ A₁ * ((3 : ZMod (2 ^ M)) ^ A₁ * ((α₁ / 2 ^ K : ℕ) : ZMod (2 ^ M)) +
      (wordShortcutOut K w : ZMod (2 ^ M))) = 0 := by
    push_cast at hzM; rw [hzM, mul_zero]
  calc ((α₁ / 2 ^ K : ℕ) : ZMod (2 ^ M))
      = 1 * ((α₁ / 2 ^ K : ℕ) : ZMod (2 ^ M)) + (inv3ZMod M) ^ A₁ * (wordShortcutOut K w : ZMod (2 ^ M)) -
          (inv3ZMod M) ^ A₁ * (wordShortcutOut K w : ZMod (2 ^ M)) := by ring
    _ = ((inv3ZMod M) ^ A₁ * (3 : ZMod (2 ^ M)) ^ A₁) * ((α₁ / 2 ^ K : ℕ) : ZMod (2 ^ M)) +
          (inv3ZMod M) ^ A₁ * (wordShortcutOut K w : ZMod (2 ^ M)) -
          (inv3ZMod M) ^ A₁ * (wordShortcutOut K w : ZMod (2 ^ M)) := by
          rw [mul_comm ((inv3ZMod M) ^ A₁) ((3 : ZMod (2 ^ M)) ^ A₁), inv3_pow_cancel]
    _ = (inv3ZMod M) ^ A₁ * ((3 : ZMod (2 ^ M)) ^ A₁ * ((α₁ / 2 ^ K : ℕ) : ZMod (2 ^ M)) +
          (wordShortcutOut K w : ZMod (2 ^ M))) -
          (inv3ZMod M) ^ A₁ * (wordShortcutOut K w : ZMod (2 ^ M)) := by ring
    _ = -((inv3ZMod M) ^ A₁ * (wordShortcutOut K w : ZMod (2 ^ M))) := by rw [hmul, zero_sub]

/-- **High-Carry Equivalence to `wordShortcutOut` Difference (`Track 60C`, `#430`):**
`2^K ≤ (wordLift (K + M) w).val < B * 2^K` iff there is `r₀ ∈ Finset.Ico 1 B` with
`wordLift M (shiftWord K w) - wordShortcutOut K w = 3^(onesTotal K w) * r₀` in `ZMod (2^M)`. -/
theorem high_carry_point_convolution_eq_shortcut_output_diff (K M B : ℕ) (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hBM : B ≤ 2 ^ M) (w : ℕ → Bool) :
    let y₀ : ℕ := (wordLift (K + M) w).val
    let A₁ : ℕ := onesTotal K w
    (2 ^ K ≤ y₀ ∧ y₀ < B * 2 ^ K) ↔
      ∃ r₀ ∈ Finset.Ico 1 B,
        wordLift M (shiftWord K w) - (wordShortcutOut K w : ZMod (2 ^ M)) =
          (3 : ZMod (2 ^ M)) ^ A₁ * (r₀ : ZMod (2 ^ M)) := by
  intro y₀ A₁
  have hev := elevated_band_high_word_point_convolution K M B hK hM hBM w
  dsimp only at hev
  rw [hev]
  have hα := alpha_div_two_pow_eq_neg_inv3_mul_wordShortcutOut K M hK hM w
  dsimp only at hα
  refine exists_congr fun r₀ => and_congr_right fun _ => ?_
  rw [hα]
  constructor
  · intro h
    have hmul := congrArg (fun z => (3 : ZMod (2 ^ M)) ^ A₁ * z) h
    have h3i : (3 : ZMod (2 ^ M)) ^ A₁ * (inv3ZMod M) ^ A₁ = 1 := inv3_pow_cancel M A₁
    calc wordLift M (shiftWord K w) - (wordShortcutOut K w : ZMod (2 ^ M))
        = ((3 : ZMod (2 ^ M)) ^ A₁ * (inv3ZMod M) ^ A₁) *
            (wordLift M (shiftWord K w) - (wordShortcutOut K w : ZMod (2 ^ M))) := by
            rw [h3i, one_mul]
      _ = (3 : ZMod (2 ^ M)) ^ A₁ *
            (-((inv3ZMod M) ^ A₁ * (wordShortcutOut K w : ZMod (2 ^ M))) +
              (inv3ZMod M) ^ A₁ * wordLift M (shiftWord K w)) := by ring
      _ = (3 : ZMod (2 ^ M)) ^ A₁ * (r₀ : ZMod (2 ^ M)) := hmul
  · intro h
    have hmul := congrArg (fun z => (inv3ZMod M) ^ A₁ * z) h
    have hi3 : (inv3ZMod M) ^ A₁ * (3 : ZMod (2 ^ M)) ^ A₁ = 1 := by
      rw [mul_comm, inv3_pow_cancel]
    calc -((inv3ZMod M) ^ A₁ * (wordShortcutOut K w : ZMod (2 ^ M))) +
          (inv3ZMod M) ^ A₁ * wordLift M (shiftWord K w)
        = (inv3ZMod M) ^ A₁ * (wordLift M (shiftWord K w) - (wordShortcutOut K w : ZMod (2 ^ M))) := by ring
      _ = ((inv3ZMod M) ^ A₁ * (3 : ZMod (2 ^ M)) ^ A₁) * (r₀ : ZMod (2 ^ M)) := by
          rw [hmul]; ring
      _ = (r₀ : ZMod (2 ^ M)) := by rw [hi3, one_mul]

/-! ## 3. Polynomial `(B * (K + 1))` Fibre Multiplicity Cap Along Primitive Cycles (`#430`) -/

private lemma hco_onesTotal_le (K : ℕ) (w : ℕ → Bool) : onesTotal K w ≤ K :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range K)

/-- **Polynomial Exact-Output Fibre Cap on Primitive Cycles (`Track 60C`, `#430`):**
Along any primitive shortcut cycle of period `S` (`1 ≤ S`), `t ↦ iterShortcut K (iterShortcut t x_min)`
is injective on `Finset.range S`, every fixed-`(A, z)` output fibre on `y_t < B * 2^K` has cardinality `≤ B`,
and every total `z`-output fibre across all `A` has cardinality `≤ B * (K + 1)`. -/
theorem primitive_cycle_wordShortcutOut_fibre_cap
    {S x_min : ℕ} (hS : 1 ≤ S) (hcyc : iterShortcut S x_min = x_min)
    (hprim : ∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) (K B A z : ℕ) :
    Set.InjOn (fun t => iterShortcut K (iterShortcut t x_min)) (Finset.range S : Set ℕ) ∧
    ((Finset.range S).filter (fun t => iterShortcut t x_min < B * 2 ^ K ∧
      onesTotal K (CollatzLean.wordAt (parityVec K (iterShortcut t x_min))) = A ∧
      wordShortcutOut K (CollatzLean.wordAt (parityVec K (iterShortcut t x_min))) = z)).card ≤ B ∧
    ((Finset.range S).filter (fun t => iterShortcut t x_min < B * 2 ^ K ∧
      wordShortcutOut K (CollatzLean.wordAt (parityVec K (iterShortcut t x_min))) = z)).card ≤ B * (K + 1) := by
  have hinj_base : Set.InjOn (fun t => iterShortcut t x_min) (Finset.range S : Set ℕ) := by
    intro t₁ ht1 t₂ ht2 heq
    have ht1_lt := Finset.mem_range.mp (Finset.mem_coe.mp ht1)
    have ht2_lt := Finset.mem_range.mp (Finset.mem_coe.mp ht2)
    have hstep : ∀ a b : ℕ, a < b → b < S → iterShortcut a x_min = iterShortcut b x_min → False :=
      fun a b hab hbS heqab => by
        have hba : iterShortcut (b - a) (iterShortcut a x_min) = iterShortcut a x_min := by
          rw [← iterShortcut_add, show a + (b - a) = b by omega]; exact heqab.symm
        have hSa : iterShortcut (S - a) (iterShortcut a x_min) = x_min := by
          rw [← iterShortcut_add, show a + (S - a) = S by omega, hcyc]
        exact hprim (b - a) (by omega) (by omega) (by calc
          iterShortcut (b - a) x_min = iterShortcut (b - a) (iterShortcut (S - a) (iterShortcut a x_min)) := by rw [hSa]
          _ = iterShortcut (S - a) (iterShortcut (b - a) (iterShortcut a x_min)) := by
              rw [← iterShortcut_add, show (S - a) + (b - a) = (b - a) + (S - a) by omega, iterShortcut_add]
          _ = x_min := by rw [hba, hSa])
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hstep t₁ t₂ hlt ht2_lt heq
    · exact hstep t₂ t₁ hlt ht1_lt heq.symm
  have hinj_shift : Set.InjOn (fun t => iterShortcut K (iterShortcut t x_min)) (Finset.range S : Set ℕ) := by
    intro t₁ ht1 t₂ ht2 heq
    have hmod_eq : (t₁ + K) % S = (t₂ + K) % S := by
      have hm1 : iterShortcut ((t₁ + K) % S) x_min = iterShortcut K (iterShortcut t₁ x_min) := by
        rw [← iterShortcut_periodic_mod hcyc (t₁ + K), iterShortcut_add]
      have hm2 : iterShortcut ((t₂ + K) % S) x_min = iterShortcut K (iterShortcut t₂ x_min) := by
        rw [← iterShortcut_periodic_mod hcyc (t₂ + K), iterShortcut_add]
      exact hinj_base (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hS)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hS))) (hm1.trans (heq.trans hm2.symm))
    have ht1_lt := Finset.mem_range.mp (Finset.mem_coe.mp ht1)
    have ht2_lt := Finset.mem_range.mp (Finset.mem_coe.mp ht2)
    have hdvd : (S : ℤ) ∣ ((t₁ : ℤ) - t₂) := by
      apply Int.dvd_of_emod_eq_zero
      have hsub := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
        (by exact_mod_cast hmod_eq : (((t₁ + K : ℕ) : ℤ) % S) = (((t₂ + K : ℕ) : ℤ) % S))
      push_cast at hsub
      simpa [show (t₁ : ℤ) + K - ((t₂ : ℤ) + K) = (t₁ : ℤ) - t₂ by ring] using hsub
    obtain ⟨q, hq⟩ := hdvd
    by_cases hq0 : q = 0
    · rw [hq0, mul_zero] at hq; omega
    · have h1 : (S : ℤ) ≤ |((t₁ : ℤ) - t₂)| := by
        rw [hq, abs_mul, abs_of_pos (by exact_mod_cast hS)]
        exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hq0)
      have h2 : |((t₁ : ℤ) - t₂)| < (S : ℤ) := by rw [abs_lt]; constructor <;> omega
      linarith
  have h2K_pos : 0 < 2 ^ K := pow_pos (by decide) K
  have hquot_lt : ∀ t : ℕ, iterShortcut t x_min < B * 2 ^ K → iterShortcut t x_min / 2 ^ K < B := fun t hlt =>
    Nat.div_lt_of_lt_mul (by linarith only [hlt])
  let F_tot := (Finset.range S).filter (fun t => iterShortcut t x_min < B * 2 ^ K ∧
    wordShortcutOut K (CollatzLean.wordAt (parityVec K (iterShortcut t x_min))) = z)
  let F_fix := (Finset.range S).filter (fun t => iterShortcut t x_min < B * 2 ^ K ∧
    onesTotal K (CollatzLean.wordAt (parityVec K (iterShortcut t x_min))) = A ∧
    wordShortcutOut K (CollatzLean.wordAt (parityVec K (iterShortcut t x_min))) = z)
  let pairFn : ℕ → ℕ × ℕ := fun t =>
    (onesTotal K (CollatzLean.wordAt (parityVec K (iterShortcut t x_min))), iterShortcut t x_min / 2 ^ K)
  have hinj_pair : Set.InjOn pairFn (F_tot : Set ℕ) := fun t₁ ht1 t₂ ht2 heq => by
    have hm1 := Finset.mem_filter.mp (Finset.mem_coe.mp ht1)
    have hm2 := Finset.mem_filter.mp (Finset.mem_coe.mp ht2)
    have hA_eq : onesTotal K (CollatzLean.wordAt (parityVec K (iterShortcut t₁ x_min))) =
        onesTotal K (CollatzLean.wordAt (parityVec K (iterShortcut t₂ x_min))) := congrArg Prod.fst heq
    have hq_eq : iterShortcut t₁ x_min / 2 ^ K = iterShortcut t₂ x_min / 2 ^ K := congrArg Prod.snd heq
    have ho1 := (iterShortcut_eq_quot_add_wordShortcutOut K (iterShortcut t₁ x_min)).2
    have ho2 := (iterShortcut_eq_quot_add_wordShortcutOut K (iterShortcut t₂ x_min)).2
    have hout_eq : iterShortcut K (iterShortcut t₁ x_min) = iterShortcut K (iterShortcut t₂ x_min) := by
      rw [ho1, ho2, hA_eq, hq_eq, hm1.2.2, hm2.2.2]
    exact hinj_shift (Finset.mem_coe.mpr hm1.1) (Finset.mem_coe.mpr hm2.1) hout_eq
  have hmaps_tot : Set.MapsTo pairFn (F_tot : Set ℕ) ((Finset.Iic K ×ˢ Finset.range B : Finset (ℕ × ℕ)) : Set _) :=
    fun t ht => by
      have hm := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr (hco_onesTotal_le K _),
        Finset.mem_range.mpr (hquot_lt t hm.2.1)⟩)
  have htot_le : F_tot.card ≤ B * (K + 1) := by
    have hc := Finset.card_le_card_of_injOn pairFn hmaps_tot hinj_pair
    rw [Finset.card_product, Nat.card_Iic, Finset.card_range] at hc
    simpa [Nat.mul_comm] using hc
  have hmaps_fix : Set.MapsTo (fun t => iterShortcut t x_min / 2 ^ K) (F_fix : Set ℕ)
      ((Finset.range B : Finset ℕ) : Set ℕ) := fun t ht =>
    Finset.mem_coe.mpr (Finset.mem_range.mpr (hquot_lt t (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2.1))
  have hinj_fix : Set.InjOn (fun t => iterShortcut t x_min / 2 ^ K) (F_fix : Set ℕ) := fun t₁ ht1 t₂ ht2 hq => by
    have hm1 := Finset.mem_filter.mp (Finset.mem_coe.mp ht1)
    have hm2 := Finset.mem_filter.mp (Finset.mem_coe.mp ht2)
    have ht1_tot : t₁ ∈ F_tot := Finset.mem_filter.mpr ⟨hm1.1, hm1.2.1, hm1.2.2.2⟩
    have ht2_tot : t₂ ∈ F_tot := Finset.mem_filter.mpr ⟨hm2.1, hm2.2.1, hm2.2.2.2⟩
    exact hinj_pair ht1_tot ht2_tot (Prod.ext (hm1.2.2.1.trans hm2.2.2.1.symm) hq)
  have hfix_le : F_fix.card ≤ B := by
    simpa using Finset.card_le_card_of_injOn _ hmaps_fix hinj_fix
  exact ⟨hinj_shift, hfix_le, htot_le⟩

/-- **Sub-Half `δ = h` Minimax Certificate (`Track 60C`, `#430`):**
At `h = 10000 / 17217 = 0.580821...`, setting `M = h * K` gives minimax exponent `h * (1 + h) / 2 < 46 / 100 < 1 / 2`
while keeping `(1 - h) < 1/2`, saving `> 0.04` past `1/2` without any two-block `EffectiveABC` split. -/
theorem delta_eq_h_subhalf_minimax_cert :
    (10000 / 17217 : ℝ) * (1 + 10000 / 17217) / 2 < 46 / 100 ∧ (46 / 100 : ℝ) < 1 / 2 := by
  constructor <;> norm_num

/-- **Principal Declaration `#430` (`Track 60C`: High-Carry Shortcut-Output Equivalence & Fibre Cap):** -/
theorem high_carry_shortcut_output_equivalence_and_polynomial_fibre_cap :
    (∀ K y : ℕ, let w := CollatzLean.wordAt (parityVec K y);
      (wordLift K w).val = y % 2 ^ K ∧
      iterShortcut K y = 3 ^ onesTotal K w * (y / 2 ^ K) + wordShortcutOut K w) ∧
    (∀ K M B : ℕ, 1 ≤ K → 1 ≤ M → B ≤ 2 ^ M → ∀ w : ℕ → Bool,
      let y₀ : ℕ := (wordLift (K + M) w).val
      let A₁ : ℕ := onesTotal K w
      (2 ^ K ≤ y₀ ∧ y₀ < B * 2 ^ K) ↔
        ∃ r₀ ∈ Finset.Ico 1 B,
          wordLift M (shiftWord K w) - (wordShortcutOut K w : ZMod (2 ^ M)) =
            (3 : ZMod (2 ^ M)) ^ A₁ * (r₀ : ZMod (2 ^ M))) ∧
    (∀ {S x_min : ℕ}, 1 ≤ S → iterShortcut S x_min = x_min →
      (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
      ∀ K B A z : ℕ,
        ((Finset.range S).filter (fun t => iterShortcut t x_min < B * 2 ^ K ∧
          onesTotal K (CollatzLean.wordAt (parityVec K (iterShortcut t x_min))) = A ∧
          wordShortcutOut K (CollatzLean.wordAt (parityVec K (iterShortcut t x_min))) = z)).card ≤ B ∧
        ((Finset.range S).filter (fun t => iterShortcut t x_min < B * 2 ^ K ∧
          wordShortcutOut K (CollatzLean.wordAt (parityVec K (iterShortcut t x_min))) = z)).card ≤ B * (K + 1)) ∧
    ((10000 / 17217 : ℝ) * (1 + 10000 / 17217) / 2 < 46 / 100 ∧ (46 / 100 : ℝ) < 1 / 2) :=
  ⟨iterShortcut_eq_quot_add_wordShortcutOut,
   fun K M B hK hM hBM w => high_carry_point_convolution_eq_shortcut_output_diff K M B hK hM hBM w,
   fun hS hcyc hprim K B A z =>
     ⟨(primitive_cycle_wordShortcutOut_fibre_cap hS hcyc hprim K B A z).2.1,
      (primitive_cycle_wordShortcutOut_fibre_cap hS hcyc hprim K B A z).2.2⟩,
   delta_eq_h_subhalf_minimax_cert⟩

end CollatzAnalytic.HighCarryShortcutOutputFibreMultiplicityCore

-- APAF Bioinformatics | HighCarryShortcutOutputFibreMultiplicityCore.lean | Approved | 2026-12-16
