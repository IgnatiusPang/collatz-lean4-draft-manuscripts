/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.W113ThreeAdicFejerLeeDecayAndHighValuationTailCore
import CollatzAnalytic.W113ThreeAdicWordCInjectivityAndDiagonalL2CapCore
import CollatzAnalytic.W113ThreeAdicWordCTowerSubmultiplicativityCore

/-!
# Carry-Free `3`-Adic Product Factorisation & Coset-Fibre Base (`Track 75B`, `#510`)

Foundational pushforward, exact carry-free `3`-adic Fourier product factorisation, and coset-fibre
definitions shared by Tracks 75B (`#510`) and 75C (`#511`):

1. **General Pushforward & Fibre-Cap `L²` Bound (`0` Premises):**
   `zmodPushforwardMeasure`, `three_adic_l2_le_div_card_of_fibre_cap`, `norm_zmodFT_le_one_of_prob`,
   and `zmodFT_pushforward_eq`.
2. **Exact `3`-Adic Prefix-Suffix Fourier Factorisation (`0` Premises):**
   `zmodFT_wordCProduct_eq_mul` proving
   `zmodFT (3^(A₁ + A₂)) ν_{U₁ × U₂} η = zmodFT (3^{A₁}) ν_{U₁} (ZMod.cast η) * zmodFT (3^A) ν_{U₂}^{(2^{K₁})} η`.
3. **Canonical Coset Lift & Coset-Fibre Fejér Average (`0` Premises):**
   `cosetFreq`, `cosetFreq_injective`, `cast_cosetFreq`, `cosetFreq_eq_zero_iff`, and
   `cosetFibreFejerAvg`.
-/

namespace CollatzAnalytic.W113ThreeAdicExactProductFactorisationAndCosetFibreBase

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.TwoBlockTwistedCarryConvolutionAndYoungBarrierCore
open CollatzAnalytic.TwoBlockTwistedPlancherelShellsAndDE0149Core
open CollatzAnalytic.W113TwoAdicToThreeAdicPrefixAdditiveEnergyBridgeCore
open CollatzAnalytic.W113DE0163FourierSpikeBarrierAndDirectTwoToThreeAdicL2DualityCore
open CollatzAnalytic.W113ThreeAdicFejerBohrKernelDualityCore
open CollatzAnalytic.W113ThreeAdicWordCTowerSubmultiplicativityCore

instance instNeZeroThreePowPFB (n : ℕ) : NeZero (3 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 3) n)⟩

/-! ## 1. Reusable Probability Pushforward & Fibre-Cap Helpers (`0` Premises) -/

/-- General pushforward probability measure `f_* (Unif U)` on `ZMod N`. -/
noncomputable def zmodPushforwardMeasure {α : Type*} (N : ℕ) (U : Finset α)
    (f : α → ZMod N) (r : ZMod N) : ℝ :=
  if U.Nonempty then ((U.filter (fun u => f u = r)).card : ℝ) / (U.card : ℝ) else 0

lemma zmodPushforwardMeasure_nonneg {α : Type*} (N : ℕ) (U : Finset α)
    (f : α → ZMod N) (r : ZMod N) : 0 ≤ zmodPushforwardMeasure N U f r := by
  unfold zmodPushforwardMeasure
  split_ifs <;> positivity

lemma zmodPushforwardMeasure_sum_eq_one {α : Type*} (N : ℕ) [NeZero N] (U : Finset α)
    (hUne : U.Nonempty) (f : α → ZMod N) :
    ∑ r : ZMod N, zmodPushforwardMeasure N U f r = 1 := by
  have hU_ne : (U.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hUne.card_pos).ne'
  have hpart : ∑ r : ZMod N, (U.filter (fun u => f u = r)).card = U.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun ⟨_, hu, _⟩ => hu, fun hu => ⟨f u, hu, rfl⟩⟩
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro u hu1 hu2
      rw [Finset.mem_filter] at hu1 hu2
      exact hne (hu1.2.symm.trans hu2.2)
  have hrw : ∀ r : ZMod N, zmodPushforwardMeasure N U f r =
      ((U.filter (fun u => f u = r)).card : ℝ) / (U.card : ℝ) := fun r => by
    unfold zmodPushforwardMeasure; exact ite_eq_left_iff.mpr fun h => (h hUne).elim
  simp_rw [hrw, ← Finset.sum_div]
  have hR : ∑ r : ZMod N, ((U.filter (fun u => f u = r)).card : ℝ) = (U.card : ℝ) := by
    exact_mod_cast hpart
  rw [hR, div_self hU_ne]

lemma three_adic_l2_le_div_card_of_fibre_cap {α : Type*} (N : ℕ) [NeZero N] (U : Finset α)
    (hUne : U.Nonempty) (f : α → ZMod N) (M_fib : ℕ)
    (hfib : ∀ r : ZMod N, (U.filter (fun u => f u = r)).card ≤ M_fib) :
    ∑ r : ZMod N, zmodPushforwardMeasure N U f r ^ 2 ≤ (M_fib : ℝ) / (U.card : ℝ) := by
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hUne.card_pos
  have hpt : ∀ r : ZMod N, zmodPushforwardMeasure N U f r ^ 2 ≤
      ((M_fib : ℝ) / (U.card : ℝ)) * zmodPushforwardMeasure N U f r := fun r => by
    have hc : ((U.filter (fun u => f u = r)).card : ℝ) ≤ (M_fib : ℝ) := by exact_mod_cast hfib r
    have hrw : zmodPushforwardMeasure N U f r =
        ((U.filter (fun u => f u = r)).card : ℝ) / (U.card : ℝ) := by
      unfold zmodPushforwardMeasure; exact ite_eq_left_iff.mpr fun h => (h hUne).elim
    have hle : zmodPushforwardMeasure N U f r ≤ (M_fib : ℝ) / (U.card : ℝ) := by
      rw [hrw]; exact div_le_div_of_nonneg_right hc hU_pos.le
    rw [sq, mul_comm ((M_fib : ℝ) / (U.card : ℝ)) _]
    exact mul_le_mul_of_nonneg_left hle (zmodPushforwardMeasure_nonneg N U f r)
  calc ∑ r : ZMod N, zmodPushforwardMeasure N U f r ^ 2
      ≤ ∑ r : ZMod N, ((M_fib : ℝ) / (U.card : ℝ)) * zmodPushforwardMeasure N U f r :=
        Finset.sum_le_sum fun r _ => hpt r
    _ = ((M_fib : ℝ) / (U.card : ℝ)) * ∑ r : ZMod N, zmodPushforwardMeasure N U f r :=
        (Finset.mul_sum _ _ _).symm
    _ = (M_fib : ℝ) / (U.card : ℝ) := by
        rw [zmodPushforwardMeasure_sum_eq_one N U hUne f, mul_one]

lemma norm_zmodFT_le_one_of_prob {N : ℕ} [NeZero N] (ν : ZMod N → ℝ)
    (hnn : ∀ r, 0 ≤ ν r) (hsum : ∑ r, ν r = 1) (η : ZMod N) :
    ‖zmodFT N ν η‖ ≤ 1 := by
  unfold zmodFT
  calc ‖∑ w : ZMod N, (ν w : ℂ) * stdChar N (η * w)‖
      ≤ ∑ w : ZMod N, ‖(ν w : ℂ) * stdChar N (η * w)‖ := norm_sum_le _ _
    _ = ∑ w : ZMod N, ν w := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnn w), norm_stdChar, mul_one]
    _ = 1 := hsum

lemma zmodFT_pushforward_eq {α : Type*} (N : ℕ) [NeZero N] (U : Finset α) (hUne : U.Nonempty)
    (f : α → ZMod N) (η : ZMod N) :
    zmodFT N (zmodPushforwardMeasure N U f) η =
      (∑ u ∈ U, stdChar N (η * f u)) / (U.card : ℂ) := by
  have hpart : U = (Finset.univ : Finset (ZMod N)).biUnion (fun r => U.filter (fun u => f u = r)) := by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨fun hu => ⟨f u, hu, rfl⟩, fun ⟨_, hu, _⟩ => hu⟩
  have hdisj : ((Finset.univ : Finset (ZMod N)) : Set (ZMod N)).PairwiseDisjoint
      (fun r => U.filter (fun u => f u = r)) := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro u hu1 hu2
    rw [Finset.mem_filter] at hu1 hu2
    exact hne (hu1.2.symm.trans hu2.2)
  have hsum_U : ∑ u ∈ U, stdChar N (η * f u) =
      ∑ r : ZMod N, ((U.filter (fun u => f u = r)).card : ℂ) * stdChar N (η * r) := by
    calc ∑ u ∈ U, stdChar N (η * f u)
        = ∑ r : ZMod N, ∑ u ∈ U.filter (fun u => f u = r), stdChar N (η * f u) := by
          conv_lhs => rw [hpart]
          exact Finset.sum_biUnion hdisj
      _ = ∑ r : ZMod N, ∑ _u ∈ U.filter (fun u => f u = r), stdChar N (η * r) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u hu => ?_
          rw [(Finset.mem_filter.mp hu).2]
      _ = ∑ r : ZMod N, ((U.filter (fun u => f u = r)).card : ℂ) * stdChar N (η * r) := by
          refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_const, nsmul_eq_mul]
  unfold zmodFT zmodPushforwardMeasure
  have hrw : ∀ r : ZMod N, ((if U.Nonempty then
        ((U.filter (fun u => f u = r)).card : ℝ) / (U.card : ℝ) else 0 : ℝ) : ℂ) * stdChar N (η * r) =
      (((U.filter (fun u => f u = r)).card : ℂ) * stdChar N (η * r)) / (U.card : ℂ) := fun r => by
    simp only [hUne, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_natCast]
    ring
  simp_rw [hrw, ← Finset.sum_div, hsum_U]

/-! ## 2. Carry-Free `3`-Adic Product Fourier Factorisation (`0` Premises) -/

/-- Scaled suffix `3`-adic pushforward measure via `u₂ ↦ 2^{K₁} * wordC K₂ u₂ (mod 3^A)`. -/
noncomputable def wordCScaledThreeAdicMeasure (K₁ K₂ A : ℕ)
    (U₂ : Finset (Fin K₂ → Bool)) (r : ZMod (3 ^ A)) : ℝ :=
  zmodPushforwardMeasure (3 ^ A) U₂
    (fun u₂ => ((2 ^ K₁ * wordC K₂ (extendWord K₂ u₂) : ℕ) : ZMod (3 ^ A))) r

lemma concatWord_injective (K₁ K₂ : ℕ) :
    Function.Injective (fun p : (Fin K₁ → Bool) × (Fin K₂ → Bool) => concatWord K₁ K₂ p.1 p.2) := by
  intro p q heq
  apply Prod.ext
  · ext i
    have hi := congrFun heq ⟨i.1, by omega⟩
    simpa [concatWord, i.isLt] using hi
  · ext j
    have hj := congrFun heq ⟨K₁ + j.1, by omega⟩
    have hnot : ¬ (K₁ + j.1 < K₁) := by omega
    simpa [concatWord, hnot, Nat.add_sub_cancel_left] using hj

lemma stdChar_mul_three_pow_lift (A₁ A₂ m : ℕ) :
    stdChar (3 ^ (A₁ + A₂)) ((3 ^ A₂ * m : ℕ) : ZMod (3 ^ (A₁ + A₂))) =
      stdChar (3 ^ A₁) (m : ZMod (3 ^ A₁)) := by
  have hpow : (3 : ℂ) ^ (A₁ + A₂) = (3 : ℂ) ^ A₁ * (3 : ℂ) ^ A₂ := pow_add 3 A₁ A₂
  rw [stdChar_natCast_eq_pow (3 ^ (A₁ + A₂)) (3 ^ A₂ * m),
    stdChar_natCast_eq_pow (3 ^ A₁) m, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  rw [hpow]
  have h3A1_ne : (3 : ℂ) ^ A₁ ≠ 0 := pow_ne_zero A₁ (by norm_num)
  have h3A2_ne : (3 : ℂ) ^ A₂ ≠ 0 := pow_ne_zero A₂ (by norm_num)
  field_simp [h3A1_ne, h3A2_ne]

lemma stdChar_mul_three_pow_lift_left (A₁ A₂ m : ℕ) :
    stdChar (3 ^ (A₁ + A₂)) ((3 ^ A₁ * m : ℕ) : ZMod (3 ^ (A₁ + A₂))) =
      stdChar (3 ^ A₂) (m : ZMod (3 ^ A₂)) := by
  have hpow : (3 : ℂ) ^ (A₁ + A₂) = (3 : ℂ) ^ A₁ * (3 : ℂ) ^ A₂ := pow_add 3 A₁ A₂
  rw [stdChar_natCast_eq_pow (3 ^ (A₁ + A₂)) (3 ^ A₁ * m),
    stdChar_natCast_eq_pow (3 ^ A₂) m, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  rw [hpow]
  have h3A1_ne : (3 : ℂ) ^ A₁ ≠ 0 := pow_ne_zero A₁ (by norm_num)
  have h3A2_ne : (3 : ℂ) ^ A₂ ≠ 0 := pow_ne_zero A₂ (by norm_num)
  field_simp [h3A1_ne, h3A2_ne]

/-- **Carry-Free `3`-Adic Prefix-Suffix Fourier Factorisation (`0` Premises, `#510`):**
On `wordCProductSet U₁ U₂`, `zmodFT (3^(A₁ + A₂)) ν_{U₁ × U₂} η` factors as
`zmodFT (3^{A₁}) ν_{U₁} (ZMod.cast η) * zmodFT (3^{A₁ + A₂}) ν_{U₂}^{(2^{K₁})} η`. -/
theorem zmodFT_wordCProduct_eq_mul (K₁ K₂ A₁ A₂ : ℕ)
    (U₁ : Finset (Fin K₁ → Bool)) (U₂ : Finset (Fin K₂ → Bool))
    (hU2 : ∀ u₂ ∈ U₂, onesTotal K₂ (extendWord K₂ u₂) = A₂)
    (η : ZMod (3 ^ (A₁ + A₂))) :
    zmodFT (3 ^ (A₁ + A₂))
        (wordCThreeAdicMeasure (K₁ + K₂) (A₁ + A₂) (wordCProductSet U₁ U₂)) η =
      zmodFT (3 ^ A₁) (wordCThreeAdicMeasure K₁ A₁ U₁) (ZMod.cast η) *
        zmodFT (3 ^ (A₁ + A₂)) (wordCScaledThreeAdicMeasure K₁ K₂ (A₁ + A₂) U₂) η := by
  by_cases h12 : U₁.Nonempty ∧ U₂.Nonempty
  · rcases h12 with ⟨hU1_ne, hU2_ne⟩
    have hUp_ne : (wordCProductSet U₁ U₂).Nonempty := by
      rcases hU1_ne with ⟨u₁, hu1⟩
      rcases hU2_ne with ⟨u₂, hu2⟩
      exact ⟨concatWord K₁ K₂ u₁ u₂, Finset.mem_image.mpr ⟨(u₁, u₂), Finset.mem_product.mpr ⟨hu1, hu2⟩, rfl⟩⟩
    have hrw_prod : wordCThreeAdicMeasure (K₁ + K₂) (A₁ + A₂) (wordCProductSet U₁ U₂) =
        zmodPushforwardMeasure (3 ^ (A₁ + A₂)) (wordCProductSet U₁ U₂)
          (fun u => (wordC (K₁ + K₂) (extendWord (K₁ + K₂) u) : ZMod (3 ^ (A₁ + A₂)))) := rfl
    have hrw_1 : wordCThreeAdicMeasure K₁ A₁ U₁ =
        zmodPushforwardMeasure (3 ^ A₁) U₁ (fun u => (wordC K₁ (extendWord K₁ u) : ZMod (3 ^ A₁))) := rfl
    unfold wordCScaledThreeAdicMeasure
    rw [hrw_prod, hrw_1,
      zmodFT_pushforward_eq _ _ hUp_ne _ η,
      zmodFT_pushforward_eq _ _ hU1_ne _ (ZMod.cast η),
      zmodFT_pushforward_eq _ _ hU2_ne _ η]
    have hcard_prod : (wordCProductSet U₁ U₂).card = U₁.card * U₂.card := by
      unfold wordCProductSet
      rw [Finset.card_image_of_injective _ (concatWord_injective K₁ K₂), Finset.card_product]
    have hsum_eq : ∑ u ∈ wordCProductSet U₁ U₂,
          stdChar (3 ^ (A₁ + A₂)) (η * (wordC (K₁ + K₂) (extendWord (K₁ + K₂) u) : ZMod (3 ^ (A₁ + A₂)))) =
        (∑ u₁ ∈ U₁, stdChar (3 ^ A₁) ((ZMod.cast η : ZMod (3 ^ A₁)) *
            (wordC K₁ (extendWord K₁ u₁) : ZMod (3 ^ A₁)))) *
          ∑ u₂ ∈ U₂, stdChar (3 ^ (A₁ + A₂)) (η *
            ((2 ^ K₁ * wordC K₂ (extendWord K₂ u₂) : ℕ) : ZMod (3 ^ (A₁ + A₂)))) := by
      unfold wordCProductSet
      rw [Finset.sum_image (fun a _ b _ heq => concatWord_injective K₁ K₂ heq), Finset.sum_product]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₂ hu2 => ?_
      have hwc := wordC_concatWord_eq u₁ u₂ (hU2 u₂ hu2)
      have harg : η * (wordC (K₁ + K₂) (extendWord (K₁ + K₂) (concatWord K₁ K₂ u₁ u₂)) :
            ZMod (3 ^ (A₁ + A₂))) =
          ((3 ^ A₂ * (η.val * wordC K₁ (extendWord K₁ u₁)) : ℕ) : ZMod (3 ^ (A₁ + A₂))) +
          η * ((2 ^ K₁ * wordC K₂ (extendWord K₂ u₂) : ℕ) : ZMod (3 ^ (A₁ + A₂))) := by
        rw [hwc]
        push_cast
        have hηv : ((η.val : ℕ) : ZMod (3 ^ (A₁ + A₂))) = η := ZMod.natCast_zmod_val η
        rw [hηv]
        ring
      rw [harg, stdChar_add, stdChar_mul_three_pow_lift]
      have hcast_eq : (ZMod.cast η : ZMod (3 ^ A₁)) * (wordC K₁ (extendWord K₁ u₁) : ZMod (3 ^ A₁)) =
          ((η.val * wordC K₁ (extendWord K₁ u₁) : ℕ) : ZMod (3 ^ A₁)) := by
        have hdvd : 3 ^ A₁ ∣ 3 ^ (A₁ + A₂) := Nat.pow_dvd_pow 3 (Nat.le_add_right A₁ A₂)
        have hc : (ZMod.cast η : ZMod (3 ^ A₁)) = (η.val : ZMod (3 ^ A₁)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val η]
          exact ZMod.cast_natCast hdvd η.val
        rw [hc]
        push_cast; rfl
      rw [hcast_eq]
    rw [hsum_eq, hcard_prod]
    push_cast
    ring
  · rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at h12
    rcases h12 with h1 | h2
    · have hp : wordCProductSet U₁ U₂ = ∅ := by simp [wordCProductSet, h1]
      have hzero_p : wordCThreeAdicMeasure (K₁ + K₂) (A₁ + A₂) (wordCProductSet U₁ U₂) = fun _ => 0 := by
        ext r; simp [wordCThreeAdicMeasure, hp]
      have hzero_1 : wordCThreeAdicMeasure K₁ A₁ U₁ = fun _ => 0 := by
        ext r; simp [wordCThreeAdicMeasure, h1]
      rw [hzero_p, hzero_1]
      simp [zmodFT]
    · have hp : wordCProductSet U₁ U₂ = ∅ := by simp [wordCProductSet, h2]
      have hzero_p : wordCThreeAdicMeasure (K₁ + K₂) (A₁ + A₂) (wordCProductSet U₁ U₂) = fun _ => 0 := by
        ext r; simp [wordCThreeAdicMeasure, hp]
      have hzero_2 : wordCScaledThreeAdicMeasure K₁ K₂ (A₁ + A₂) U₂ = fun _ => 0 := by
        ext r; simp [wordCScaledThreeAdicMeasure, zmodPushforwardMeasure, h2]
      rw [hzero_p, hzero_2]
      simp [zmodFT]

/-! ## 3. Canonical Coset Lift & Coset-Fibre Fejér Average (`0` Premises) -/

/-- Canonical coset lifting `η₁.val + 3^{A₁} * η₂.val` into `ZMod (3^{A₁ + A₂})`. -/
def cosetFreq (A₁ A₂ : ℕ) (η₁ : ZMod (3 ^ A₁)) (η₂ : ZMod (3 ^ A₂)) : ZMod (3 ^ (A₁ + A₂)) :=
  ((η₁.val + 3 ^ A₁ * η₂.val : ℕ) : ZMod (3 ^ (A₁ + A₂)))

lemma cosetFreq_val (A₁ A₂ : ℕ) (η₁ : ZMod (3 ^ A₁)) (η₂ : ZMod (3 ^ A₂)) :
    (cosetFreq A₁ A₂ η₁ η₂).val = η₁.val + 3 ^ A₁ * η₂.val := by
  have h1 : η₁.val < 3 ^ A₁ := ZMod.val_lt η₁
  have h2 : η₂.val < 3 ^ A₂ := ZMod.val_lt η₂
  have hlt : η₁.val + 3 ^ A₁ * η₂.val < 3 ^ (A₁ + A₂) := by
    have h2p : η₂.val + 1 ≤ 3 ^ A₂ := h2
    calc η₁.val + 3 ^ A₁ * η₂.val
        < 3 ^ A₁ + 3 ^ A₁ * η₂.val := Nat.add_lt_add_right h1 _
      _ = 3 ^ A₁ * (η₂.val + 1) := by ring
      _ ≤ 3 ^ A₁ * 3 ^ A₂ := Nat.mul_le_mul_left _ h2p
      _ = 3 ^ (A₁ + A₂) := (pow_add 3 A₁ A₂).symm
  unfold cosetFreq
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

lemma cosetFreq_injective (A₁ A₂ : ℕ) :
    Function.Injective (fun p : ZMod (3 ^ A₁) × ZMod (3 ^ A₂) => cosetFreq A₁ A₂ p.1 p.2) := by
  intro p q heq
  have hv := congrArg ZMod.val heq
  rw [cosetFreq_val, cosetFreq_val] at hv
  have h3pos : 0 < 3 ^ A₁ := pow_pos (by decide) A₁
  have hp1_lt : p.1.val < 3 ^ A₁ := ZMod.val_lt p.1
  have hq1_lt : q.1.val < 3 ^ A₁ := ZMod.val_lt q.1
  have hv1 : p.1.val = q.1.val := by
    have hm1 := congrArg (fun x => x % 3 ^ A₁) hv
    rw [add_comm p.1.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt hp1_lt,
      add_comm q.1.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt hq1_lt] at hm1
    exact hm1
  have hv2 : p.2.val = q.2.val := by
    have hd := congrArg (fun x => x / 3 ^ A₁) hv
    rw [add_comm p.1.val _, Nat.mul_add_div h3pos, Nat.div_eq_of_lt hp1_lt, add_zero,
      add_comm q.1.val _, Nat.mul_add_div h3pos, Nat.div_eq_of_lt hq1_lt, add_zero] at hd
    exact hd
  exact Prod.ext (ZMod.val_injective _ hv1) (ZMod.val_injective _ hv2)

lemma cast_cosetFreq (A₁ A₂ : ℕ) (η₁ : ZMod (3 ^ A₁)) (η₂ : ZMod (3 ^ A₂)) :
    (ZMod.cast (cosetFreq A₁ A₂ η₁ η₂) : ZMod (3 ^ A₁)) = η₁ := by
  have hdvd : 3 ^ A₁ ∣ 3 ^ (A₁ + A₂) := Nat.pow_dvd_pow 3 (Nat.le_add_right A₁ A₂)
  unfold cosetFreq
  rw [ZMod.cast_natCast hdvd]
  push_cast
  have h30 : (3 : ZMod (3 ^ A₁)) ^ A₁ = 0 := by
    exact_mod_cast ZMod.natCast_self (3 ^ A₁)
  rw [h30, zero_mul, add_zero, ZMod.natCast_zmod_val]

lemma cosetFreq_eq_zero_iff (A₁ A₂ : ℕ) (η₁ : ZMod (3 ^ A₁)) (η₂ : ZMod (3 ^ A₂)) :
    cosetFreq A₁ A₂ η₁ η₂ = 0 ↔ η₁ = 0 ∧ η₂ = 0 := by
  constructor
  · intro h0
    have hv := congrArg ZMod.val h0
    rw [cosetFreq_val, ZMod.val_zero] at hv
    have h3pos : 0 < 3 ^ A₁ := pow_pos (by decide) A₁
    have h1 : η₁.val = 0 := by omega
    have h2 : η₂.val = 0 := by
      have hm : 3 ^ A₁ * η₂.val = 0 := by omega
      exact (Nat.mul_eq_zero.mp hm).resolve_left h3pos.ne'
    exact ⟨ZMod.val_injective _ (h1.trans ZMod.val_zero.symm),
      ZMod.val_injective _ (h2.trans ZMod.val_zero.symm)⟩
  · rintro ⟨rfl, rfl⟩
    simp [cosetFreq]

/-- Coset-fibre Fejér average `I_{U₂}(η₁) = (1 / 3^{A₂}) ∑_{η₂} ‖FT(ν₂)(η₁ + 3^{A₁} η₂)‖² F_T(...)`. -/
noncomputable def cosetFibreFejerAvg (A₁ A₂ T : ℕ) (s : ZMod (3 ^ (A₁ + A₂)))
    (ν₂ : ZMod (3 ^ (A₁ + A₂)) → ℝ) (η₁ : ZMod (3 ^ A₁)) : ℝ :=
  (1 / (3 : ℝ) ^ A₂) * ∑ η₂ : ZMod (3 ^ A₂),
    ‖zmodFT (3 ^ (A₁ + A₂)) ν₂ (cosetFreq A₁ A₂ η₁ η₂)‖ ^ 2 *
      fejerBohrKernel (3 ^ (A₁ + A₂)) T s (cosetFreq A₁ A₂ η₁ η₂)

lemma cosetFibreFejerAvg_nonneg (A₁ A₂ T : ℕ) (s : ZMod (3 ^ (A₁ + A₂)))
    (ν₂ : ZMod (3 ^ (A₁ + A₂)) → ℝ) (η₁ : ZMod (3 ^ A₁)) :
    0 ≤ cosetFibreFejerAvg A₁ A₂ T s ν₂ η₁ := by
  unfold cosetFibreFejerAvg
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ?_)
  exact mul_nonneg (sq_nonneg _) (fejerBohrKernel_nonneg _ _ _ _)

end CollatzAnalytic.W113ThreeAdicExactProductFactorisationAndCosetFibreBase

-- APAF Bioinformatics | W113ThreeAdicExactProductFactorisationAndCosetFibreBase.lean | Approved | 2026-12-17
