/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.W113ThreeAdicExactProductFactorisationAndCosetFibreBase

/-!
# Carry-Free `3`-Adic Coset-Fibre Duality & `[1, 35]` Wiring (`Track 75B`, `#510`)

Combines Track 75B's `Base` product factorisation with `#509` (high-valuation tail) and `#507`
(`O(A / |U|)` `3`-adic diagonal cap):

1. **Exact Coset-Fibre Reduction (`0` Premises):**
   `w113_product_dyadic_l2_le_coset_fibre_bound`:
   `dyadicL2CollisionEnergy (tubeOutputMeasure (K₁ + K₂) M (A₁ + A₂) (U₁ × U₂)) M ≤`
   `10 / 2^M + 2^M / 3^{2 A₁} + (6 * A₁ / |U₁|) * B_coset`.
2. **Direct Wiring to `TubeOutputModTwoPowL2BoundAt58` & `[1, 35]` Expulsion (`0` Premises):**
   `w113_coset_fibre_fejer_bound_discharges_1_35_expulsion` wires asymmetric-cut coset-fibre
   bounds directly through `#505`/`#501` to `[1, 35]` cycle expulsion without `EffectiveABC`.
-/

namespace CollatzAnalytic.W113ThreeAdicExactProductFactorisationAndCosetFibreCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic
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
open CollatzAnalytic.TwoBlockTwistedCarryConvolutionAndYoungBarrierCore
open CollatzAnalytic.TwoBlockTwistedPlancherelShellsAndDE0149Core
open CollatzAnalytic.FalconerDyadicRieszEnergyAndFrostmanCollisionCore
open CollatzAnalytic.W113TubeFrostmanPointBallAndPrefixRadixDischargeCore
open CollatzAnalytic.W113CutStateCartesianFactorizationAndTwoCarryConvolutionCore
open CollatzAnalytic.W113TwoAdicToThreeAdicPrefixAdditiveEnergyBridgeCore
open CollatzAnalytic.W113DE0162UniversalMDiagonalBarrierAndAt58WeakeningCore
open CollatzAnalytic.W113DE0163FourierSpikeBarrierAndDirectTwoToThreeAdicL2DualityCore
open CollatzAnalytic.W113ThreeAdicFejerBohrKernelDualityCore
open CollatzAnalytic.W113ThreeAdicWordCInjectivityAndDiagonalL2CapCore
open CollatzAnalytic.W113ThreeAdicWordCTowerSubmultiplicativityCore
open CollatzAnalytic.W113ThreeAdicFejerLeeDecayAndHighValuationTailCore
open CollatzAnalytic.W113ThreeAdicExactProductFactorisationAndCosetFibreBase

private instance instNeZeroTwoPowPF (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. High-Valuation & Coset-Fibre Split Helpers (`0` Premises) -/

private lemma w113_product_hi_tail_le (K M A₁ A₂ : ℕ)
    (U : Finset (Fin K → Bool)) (hUne : U.Nonempty) :
    let A := A₁ + A₂
    let T_bound := (2 * 3 ^ A) / 2 ^ M
    let s : ZMod (3 ^ A) := ((2 ^ (K + M) : ℕ) : ZMod (3 ^ A))
    let ν := wordCThreeAdicMeasure K A U
    let S_hi := (Finset.univ.erase (0 : ZMod (3 ^ A))).filter (fun η : ZMod (3 ^ A) => 3 ^ A₁ ∣ η.val)
    (2 / (3 : ℝ) ^ A) *
        ∑ η ∈ S_hi, ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T_bound s η ≤
      (2 : ℝ) ^ M / (3 : ℝ) ^ (2 * A₁) := by
  intro A T_bound s ν S_hi
  have hν_nn : ∀ r, 0 ≤ ν r := fun r => zmodPushforwardMeasure_nonneg (3 ^ A) U _ r
  have hν_sum : ∑ r, ν r = 1 := zmodPushforwardMeasure_sum_eq_one (3 ^ A) U hUne _
  have hpt : ∀ η ∈ S_hi,
      ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T_bound s η ≤
        fejerBohrKernel (3 ^ A) T_bound s η := fun η _ => by
    have hn : ‖zmodFT (3 ^ A) ν η‖ ^ 2 ≤ 1 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_zmodFT_le_one_of_prob ν hν_nn hν_sum η) 2
      simpa using hsq
    calc ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T_bound s η
        ≤ 1 * fejerBohrKernel (3 ^ A) T_bound s η :=
          mul_le_mul_of_nonneg_right hn (fejerBohrKernel_nonneg _ _ _ _)
      _ = fejerBohrKernel (3 ^ A) T_bound s η := one_mul _
  have hsum1 := Finset.sum_le_sum hpt
  have htail := (fejerBohr_high_valuation_tail_le K M A A₁ (Nat.le_add_right A₁ A₂)).1
  exact (mul_le_mul_of_nonneg_left hsum1 (by positivity)).trans htail

private lemma w113_product_lo_coset_sum_le (K₁ K₂ M A₁ A₂ : ℕ)
    (U₁ : Finset (Fin K₁ → Bool)) (U₂ : Finset (Fin K₂ → Bool))
    (hU2_ones : ∀ u₂ ∈ U₂, onesTotal K₂ (extendWord K₂ u₂) = A₂) :
    let K := K₁ + K₂
    let A := A₁ + A₂
    let T_bound := (2 * 3 ^ A) / 2 ^ M
    let s : ZMod (3 ^ A) := ((2 ^ (K + M) : ℕ) : ZMod (3 ^ A))
    let ν := wordCThreeAdicMeasure K A (wordCProductSet U₁ U₂)
    let ν₁ := wordCThreeAdicMeasure K₁ A₁ U₁
    let ν₂ := wordCScaledThreeAdicMeasure K₁ K₂ A U₂
    let S_lo := (Finset.univ.erase (0 : ZMod (3 ^ A))).filter (fun η : ZMod (3 ^ A) => ¬ 3 ^ A₁ ∣ η.val)
    ∑ η ∈ S_lo, ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T_bound s η ≤
      ∑ η₁ ∈ Finset.univ.erase (0 : ZMod (3 ^ A₁)),
        ‖zmodFT (3 ^ A₁) ν₁ η₁‖ ^ 2 *
          ((3 : ℝ) ^ A₂ * cosetFibreFejerAvg A₁ A₂ T_bound s ν₂ η₁) := by
  intro K A T_bound s ν ν₁ ν₂ S_lo
  have hlo_img : S_lo ⊆ ((Finset.univ.erase (0 : ZMod (3 ^ A₁))) ×ˢ
      (Finset.univ : Finset (ZMod (3 ^ A₂)))).image (fun p => cosetFreq A₁ A₂ p.1 p.2) := by
    intro η hη
    have hηf := Finset.mem_filter.mp hη
    let η₁ : ZMod (3 ^ A₁) := (η.val : ZMod (3 ^ A₁))
    let η₂ : ZMod (3 ^ A₂) := ((η.val / 3 ^ A₁ : ℕ) : ZMod (3 ^ A₂))
    have hη1_ne : η₁ ≠ 0 := fun h0 => hηf.2 ((ZMod.natCast_eq_zero_iff η.val (3 ^ A₁)).mp h0)
    have h3pos : 0 < 3 ^ A₁ := pow_pos (by decide) A₁
    have hdiv_lt : η.val / 3 ^ A₁ < 3 ^ A₂ := by
      rw [Nat.div_lt_iff_lt_mul h3pos]
      have hlt := ZMod.val_lt η
      simpa [A, pow_add, mul_comm] using hlt
    have hcos : cosetFreq A₁ A₂ η₁ η₂ = η := by
      unfold cosetFreq
      have hv1 : η₁.val = η.val % 3 ^ A₁ := ZMod.val_natCast (n := 3 ^ A₁) η.val
      have hv2 : η₂.val = η.val / 3 ^ A₁ := by
        rw [ZMod.val_natCast (n := 3 ^ A₂) (η.val / 3 ^ A₁), Nat.mod_eq_of_lt hdiv_lt]
      have hdm : η.val % 3 ^ A₁ + 3 ^ A₁ * (η.val / 3 ^ A₁) = η.val := by
        linarith [Nat.div_add_mod η.val (3 ^ A₁)]
      rw [hv1, hv2, hdm]
      exact ZMod.natCast_zmod_val η
    exact Finset.mem_image.mpr ⟨(η₁, η₂), Finset.mem_product.mpr
      ⟨Finset.mem_erase.mpr ⟨hη1_ne, Finset.mem_univ _⟩, Finset.mem_univ _⟩, hcos⟩
  have hsub_le : ∑ η ∈ S_lo, ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T_bound s η ≤
      ∑ η₁ ∈ Finset.univ.erase (0 : ZMod (3 ^ A₁)), ∑ η₂ : ZMod (3 ^ A₂),
        ‖zmodFT (3 ^ A) ν (cosetFreq A₁ A₂ η₁ η₂)‖ ^ 2 *
          fejerBohrKernel (3 ^ A) T_bound s (cosetFreq A₁ A₂ η₁ η₂) := by
    calc ∑ η ∈ S_lo, ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T_bound s η
        ≤ ∑ η ∈ ((Finset.univ.erase (0 : ZMod (3 ^ A₁))) ×ˢ
            (Finset.univ : Finset (ZMod (3 ^ A₂)))).image (fun p => cosetFreq A₁ A₂ p.1 p.2),
            ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T_bound s η :=
          Finset.sum_le_sum_of_subset_of_nonneg hlo_img fun _ _ _ =>
            mul_nonneg (sq_nonneg _) (fejerBohrKernel_nonneg _ _ _ _)
      _ = ∑ η₁ ∈ Finset.univ.erase (0 : ZMod (3 ^ A₁)), ∑ η₂ : ZMod (3 ^ A₂),
            ‖zmodFT (3 ^ A) ν (cosetFreq A₁ A₂ η₁ η₂)‖ ^ 2 *
              fejerBohrKernel (3 ^ A) T_bound s (cosetFreq A₁ A₂ η₁ η₂) := by
          rw [Finset.sum_image (f := fun η => ‖zmodFT (3 ^ A) ν η‖ ^ 2 *
            fejerBohrKernel (3 ^ A) T_bound s η) (fun a _ b _ heq => cosetFreq_injective A₁ A₂ heq),
            Finset.sum_product]
  refine hsub_le.trans_eq (Finset.sum_congr rfl fun η₁ _ => ?_)
  have hterm : ∀ η₂ : ZMod (3 ^ A₂),
      ‖zmodFT (3 ^ A) ν (cosetFreq A₁ A₂ η₁ η₂)‖ ^ 2 *
        fejerBohrKernel (3 ^ A) T_bound s (cosetFreq A₁ A₂ η₁ η₂) =
      ‖zmodFT (3 ^ A₁) ν₁ η₁‖ ^ 2 *
        (‖zmodFT (3 ^ A) ν₂ (cosetFreq A₁ A₂ η₁ η₂)‖ ^ 2 *
          fejerBohrKernel (3 ^ A) T_bound s (cosetFreq A₁ A₂ η₁ η₂)) := fun η₂ => by
    dsimp only [ν, ν₁, ν₂]
    have hfac := zmodFT_wordCProduct_eq_mul K₁ K₂ A₁ A₂ U₁ U₂ hU2_ones (cosetFreq A₁ A₂ η₁ η₂)
    rw [hfac, cast_cosetFreq, norm_mul, mul_pow]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  dsimp only [A]
  have havg_eq : ∑ η₂ : ZMod (3 ^ A₂),
        ‖zmodFT (3 ^ (A₁ + A₂)) ν₂ (cosetFreq A₁ A₂ η₁ η₂)‖ ^ 2 *
          fejerBohrKernel (3 ^ (A₁ + A₂)) T_bound s (cosetFreq A₁ A₂ η₁ η₂) =
      (3 : ℝ) ^ A₂ * cosetFibreFejerAvg A₁ A₂ T_bound s ν₂ η₁ := by
    unfold cosetFibreFejerAvg
    have h3A2_ne : (3 : ℝ) ^ A₂ ≠ 0 := by positivity
    field_simp [h3A2_ne]
  rw [havg_eq]

lemma w113_subset_three_adic_l2_le (a_base W_strip : ℝ) (hW2 : W_strip < 2)
    (K₁ A₁ : ℕ) (hA1 : 1 ≤ A₁) (U₁ : Finset (Fin K₁ → Bool)) (hU1_ne : U₁.Nonempty)
    (hU1_sub : U₁ ⊆ w113TubeStrip a_base W_strip K₁ A₁) :
    ∑ r : ZMod (3 ^ A₁), wordCThreeAdicMeasure K₁ A₁ U₁ r ^ 2 ≤
      3 * (A₁ : ℝ) / (U₁.card : ℝ) := by
  let f : (Fin K₁ → Bool) → ZMod (3 ^ A₁) := fun u => (wordC K₁ (extendWord K₁ u) : ZMod (3 ^ A₁))
  have hν1_eq : wordCThreeAdicMeasure K₁ A₁ U₁ = zmodPushforwardMeasure (3 ^ A₁) U₁ f := rfl
  rw [hν1_eq]
  have hle := three_adic_l2_le_div_card_of_fibre_cap (3 ^ A₁) U₁ hU1_ne f (3 * A₁) fun r =>
    (Finset.card_le_card (Finset.filter_subset_filter (fun u => f u = r) hU1_sub)).trans
      (w113TubeStrip_three_adic_fibre_card_le a_base W_strip hW2 K₁ A₁ hA1 r)
  have hrw : ((3 * A₁ : ℕ) : ℝ) / (U₁.card : ℝ) = 3 * (A₁ : ℝ) / (U₁.card : ℝ) := by
    push_cast; rfl
  exact hle.trans_eq hrw

private lemma w113_product_lo_coset_le (a_base W_strip : ℝ) (hW2 : W_strip < 2)
    (K₁ K₂ M A₁ A₂ : ℕ) (hA1 : 1 ≤ A₁)
    (U₁ : Finset (Fin K₁ → Bool)) (hU1_ne : U₁.Nonempty)
    (hU1_sub : U₁ ⊆ w113TubeStrip a_base W_strip K₁ A₁)
    (U₂ : Finset (Fin K₂ → Bool))
    (hU2_ones : ∀ u₂ ∈ U₂, onesTotal K₂ (extendWord K₂ u₂) = A₂)
    {B_coset : ℝ} (_hB_nn : 0 ≤ B_coset)
    (hB : ∀ η₁ : ZMod (3 ^ A₁), η₁ ≠ 0 →
      cosetFibreFejerAvg A₁ A₂ ((2 * 3 ^ (A₁ + A₂)) / 2 ^ M)
        ((2 ^ ((K₁ + K₂) + M) : ℕ) : ZMod (3 ^ (A₁ + A₂)))
        (wordCScaledThreeAdicMeasure K₁ K₂ (A₁ + A₂) U₂) η₁ ≤ B_coset) :
    let K := K₁ + K₂
    let A := A₁ + A₂
    let T_bound := (2 * 3 ^ A) / 2 ^ M
    let s : ZMod (3 ^ A) := ((2 ^ (K + M) : ℕ) : ZMod (3 ^ A))
    let ν := wordCThreeAdicMeasure K A (wordCProductSet U₁ U₂)
    let S_lo := (Finset.univ.erase (0 : ZMod (3 ^ A))).filter (fun η : ZMod (3 ^ A) => ¬ 3 ^ A₁ ∣ η.val)
    (2 / (3 : ℝ) ^ A) *
        ∑ η ∈ S_lo, ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T_bound s η ≤
      (6 * (A₁ : ℝ) / (U₁.card : ℝ)) * B_coset := by
  intro K A T_bound s ν S_lo
  let ν₁ := wordCThreeAdicMeasure K₁ A₁ U₁
  let ν₂ := wordCScaledThreeAdicMeasure K₁ K₂ A U₂
  have hsum_lo := w113_product_lo_coset_sum_le K₁ K₂ M A₁ A₂ U₁ U₂ hU2_ones
  have hcoset_pt : ∀ η₁ ∈ Finset.univ.erase (0 : ZMod (3 ^ A₁)),
      ‖zmodFT (3 ^ A₁) ν₁ η₁‖ ^ 2 *
        ((3 : ℝ) ^ A₂ * cosetFibreFejerAvg A₁ A₂ T_bound s ν₂ η₁) ≤
      ((3 : ℝ) ^ A₂ * B_coset) * ‖zmodFT (3 ^ A₁) ν₁ η₁‖ ^ 2 := fun η₁ hη1 => by
    have hη1_ne : η₁ ≠ 0 := (Finset.mem_erase.mp hη1).1
    have havg := hB η₁ hη1_ne
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left havg (by positivity)) (sq_nonneg _)
  have h3A_eq : (3 : ℝ) ^ A = (3 : ℝ) ^ A₁ * (3 : ℝ) ^ A₂ := pow_add 3 A₁ A₂
  have h3A1_ge1 : 1 ≤ 3 ^ A₁ := Nat.one_le_pow A₁ 3 (by decide)
  have hpars1 := parseval_zmodFT (3 ^ A₁) h3A1_ge1 ν₁
  have hpow1 : ((3 ^ A₁ : ℕ) : ℝ) = (3 : ℝ) ^ A₁ := by push_cast; rfl
  rw [hpow1] at hpars1
  have hsub_u1 : ∑ η₁ ∈ Finset.univ.erase (0 : ZMod (3 ^ A₁)), ‖zmodFT (3 ^ A₁) ν₁ η₁‖ ^ 2 ≤
      (3 : ℝ) ^ A₁ * ∑ r : ZMod (3 ^ A₁), ν₁ r ^ 2 :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans_eq hpars1
  have hl2_1 : ∑ r : ZMod (3 ^ A₁), ν₁ r ^ 2 ≤ 3 * (A₁ : ℝ) / (U₁.card : ℝ) :=
    w113_subset_three_adic_l2_le a_base W_strip hW2 K₁ A₁ hA1 U₁ hU1_ne hU1_sub
  have h3A1_pos : (0 : ℝ) < (3 : ℝ) ^ A₁ := by positivity
  have h3A2_pos : (0 : ℝ) < (3 : ℝ) ^ A₂ := by positivity
  calc (2 / (3 : ℝ) ^ A) *
        ∑ η ∈ S_lo, ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T_bound s η
      ≤ (2 / (3 : ℝ) ^ A) * (((3 : ℝ) ^ A₂ * B_coset) *
          ∑ η₁ ∈ Finset.univ.erase (0 : ZMod (3 ^ A₁)), ‖zmodFT (3 ^ A₁) ν₁ η₁‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∑ η ∈ S_lo, ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T_bound s η
            ≤ ∑ η₁ ∈ Finset.univ.erase (0 : ZMod (3 ^ A₁)),
                ‖zmodFT (3 ^ A₁) ν₁ η₁‖ ^ 2 *
                  ((3 : ℝ) ^ A₂ * cosetFibreFejerAvg A₁ A₂ T_bound s ν₂ η₁) := hsum_lo
          _ ≤ ∑ η₁ ∈ Finset.univ.erase (0 : ZMod (3 ^ A₁)),
                ((3 : ℝ) ^ A₂ * B_coset) * ‖zmodFT (3 ^ A₁) ν₁ η₁‖ ^ 2 :=
              Finset.sum_le_sum hcoset_pt
          _ = ((3 : ℝ) ^ A₂ * B_coset) *
                ∑ η₁ ∈ Finset.univ.erase (0 : ZMod (3 ^ A₁)), ‖zmodFT (3 ^ A₁) ν₁ η₁‖ ^ 2 :=
              (Finset.mul_sum _ _ _).symm
    _ ≤ (2 / (3 : ℝ) ^ A) * (((3 : ℝ) ^ A₂ * B_coset) *
          ((3 : ℝ) ^ A₁ * (3 * (A₁ : ℝ) / (U₁.card : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
        exact hsub_u1.trans (mul_le_mul_of_nonneg_left hl2_1 h3A1_pos.le)
    _ = (6 * (A₁ : ℝ) / (U₁.card : ℝ)) * B_coset := by
        rw [h3A_eq]; field_simp [h3A1_pos.ne', h3A2_pos.ne']; ring

/-! ## 2. Product Coset-Fibre Reduction & Wiring to `[1, 35]` Expulsion (`0` Premises) -/

/-- **Product Coset-Fibre Reduction (`0` Premises, `#510`):**
On any slice product `U₁ ×ˢ U₂` with `U₁ ⊆ w113TubeStrip a_base W_strip K₁ A₁` (`W_strip < 2`,
`1 ≤ A₁`) and `2^M ≤ 3^{A₁ + A₂}`, the dyadic `L²` collision energy is bounded by
`10 / 2^M + 2^M / 3^{2 A₁} + (6 * A₁ / |U₁|) * B_coset`. -/
theorem w113_product_dyadic_l2_le_coset_fibre_bound (a_base W_strip : ℝ) (hW2 : W_strip < 2)
    (K₁ K₂ M A₁ A₂ : ℕ) (hA1 : 1 ≤ A₁) (h2M_le : 2 ^ M ≤ 3 ^ (A₁ + A₂))
    (U₁ : Finset (Fin K₁ → Bool)) (hU1_ne : U₁.Nonempty)
    (hU1_sub : U₁ ⊆ w113TubeStrip a_base W_strip K₁ A₁)
    (U₂ : Finset (Fin K₂ → Bool)) (hU2_ne : U₂.Nonempty)
    (hU2_ones : ∀ u₂ ∈ U₂, onesTotal K₂ (extendWord K₂ u₂) = A₂)
    {B_coset : ℝ} (hB_nn : 0 ≤ B_coset)
    (hB : ∀ η₁ : ZMod (3 ^ A₁), η₁ ≠ 0 →
      cosetFibreFejerAvg A₁ A₂ ((2 * 3 ^ (A₁ + A₂)) / 2 ^ M)
        ((2 ^ ((K₁ + K₂) + M) : ℕ) : ZMod (3 ^ (A₁ + A₂)))
        (wordCScaledThreeAdicMeasure K₁ K₂ (A₁ + A₂) U₂) η₁ ≤ B_coset) :
    dyadicL2CollisionEnergy
        (tubeOutputMeasure (K₁ + K₂) M (A₁ + A₂) (wordCProductSet U₁ U₂)) M ≤
      10 / (2 : ℝ) ^ M + (2 : ℝ) ^ M / (3 : ℝ) ^ (2 * A₁) +
        (6 * (A₁ : ℝ) / (U₁.card : ℝ)) * B_coset := by
  let K := K₁ + K₂
  let A := A₁ + A₂
  let U := wordCProductSet U₁ U₂
  let T_bound := (2 * 3 ^ A) / 2 ^ M
  let s : ZMod (3 ^ A) := ((2 ^ (K + M) : ℕ) : ZMod (3 ^ A))
  let ν := wordCThreeAdicMeasure K A U
  have hUp_ne : U.Nonempty := by
    rcases hU1_ne with ⟨u₁, hu1⟩; rcases hU2_ne with ⟨u₂, hu2⟩
    exact ⟨concatWord K₁ K₂ u₁ u₂, Finset.mem_image.mpr ⟨(u₁, u₂), Finset.mem_product.mpr ⟨hu1, hu2⟩, rfl⟩⟩
  have hU_ones : ∀ u ∈ U, onesTotal K (extendWord K u) = A := fun u hu => by
    rcases Finset.mem_image.mp hu with ⟨⟨u₁, u₂⟩, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hu1, hu2⟩
    exact onesTotal_concatWord_eq u₁ u₂ (Finset.mem_filter.mp (hU1_sub hu1)).2 (hU2_ones u₂ hu2)
  have h1 := tubeOutputMeasure_l2_le_three_adic_shifted_autocorr K M A U hUp_ne hU_ones
  have h3A_ge1 : 1 ≤ 3 ^ A := Nat.one_le_pow A 3 (by decide)
  have h2 := three_adic_shifted_autocorr_le_fejer_parseval h3A_ge1 T_bound s ν
    (fun r => zmodPushforwardMeasure_nonneg (3 ^ A) U _ r)
    (zmodPushforwardMeasure_sum_eq_one (3 ^ A) U hUp_ne _)
  have hzero := fejer_zero_mode_le_ten_div_two_pow_M A M h2M_le
  dsimp only at h1 h2 hzero
  set T₀ := Finset.univ.erase (0 : ZMod (3 ^ A))
  set S_hi := T₀.filter (fun η : ZMod (3 ^ A) => 3 ^ A₁ ∣ η.val)
  set S_lo := T₀.filter (fun η : ZMod (3 ^ A) => ¬ 3 ^ A₁ ∣ η.val)
  have hpart_T0 : T₀ = S_hi ∪ S_lo := by
    ext η; simp only [Finset.mem_union, S_hi, S_lo, Finset.mem_filter]; tauto
  have hdisj_T0 : Disjoint S_hi S_lo := Finset.disjoint_left.mpr fun η h1 h2 =>
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hsplit_T0 : ∑ η ∈ T₀, ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T_bound s η =
      ∑ η ∈ S_hi, ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T_bound s η +
      ∑ η ∈ S_lo, ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T_bound s η := by
    rw [hpart_T0, Finset.sum_union hdisj_T0]
  have hhi_le := w113_product_hi_tail_le K M A₁ A₂ U hUp_ne
  have hlo_le := w113_product_lo_coset_le a_base W_strip hW2 K₁ K₂ M A₁ A₂ hA1
    U₁ hU1_ne hU1_sub U₂ hU2_ones hB_nn hB
  dsimp only at hhi_le hlo_le
  have hpowC : ((3 ^ A : ℕ) : ℝ) = (3 : ℝ) ^ A := by push_cast; rfl
  rw [hpowC] at h2
  have hcomb : dyadicL2CollisionEnergy (tubeOutputMeasure K M A U) M ≤
      10 / (2 : ℝ) ^ M + (2 / (3 : ℝ) ^ A) *
        (∑ η ∈ S_hi, ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T_bound s η +
         ∑ η ∈ S_lo, ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T_bound s η) := by
    rw [← hsplit_T0]; linarith
  linarith

lemma nonempty_inFixedStrip_two_pow_lt {a_base W_strip : ℝ} (hW2 : W_strip < 2)
    {K A : ℕ} (hUne : (w113TubeStrip a_base W_strip K A).Nonempty) :
    2 ^ K < 9 * 3 ^ A := by
  rcases hUne with ⟨u, hu⟩
  have huf := Finset.mem_filter.mp hu
  have hstrip := (Finset.mem_filter.mp huf.1).2
  have ht0 := inFixedStrip_t0_bounds hstrip
  have hsK := (hstrip K le_rfl).1
  have htot : finOnesPrefix K u = A := by
    rw [← onesTotal_extendWord_eq_finOnesPrefix]; exact huf.2
  rw [htot] at hsK
  have hdrift_lt : (K : ℝ) * (Real.log 2 / Real.log 3) < (A : ℝ) + 2 := by
    linarith [ht0.1, hW2, hsK]
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hmul_log : (K : ℝ) * Real.log 2 < ((A + 2 : ℕ) : ℝ) * Real.log 3 := by
    have hm := mul_lt_mul_of_pos_right hdrift_lt hl3_pos
    have heqL : ((K : ℝ) * (Real.log 2 / Real.log 3)) * Real.log 3 = (K : ℝ) * Real.log 2 := by
      field_simp [hl3_pos.ne']
    have hcastR : ((A + 2 : ℕ) : ℝ) = (A : ℝ) + 2 := by push_cast; ring
    rw [heqL, ← hcastR] at hm
    exact hm
  have hpow2 : (2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 2) := by
    conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [← Real.exp_nat_mul, mul_comm]
  have hpow3 : (3 : ℝ) ^ (A + 2) = Real.exp (((A + 2 : ℕ) : ℝ) * Real.log 3) := by
    conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    rw [← Real.exp_nat_mul, mul_comm]
  have hexp_lt : (2 : ℝ) ^ K < (3 : ℝ) ^ (A + 2) := by
    rw [hpow2, hpow3]; exact Real.exp_lt_exp.mpr hmul_log
  have hpow3_eq : (3 : ℝ) ^ (A + 2) = 9 * (3 : ℝ) ^ A := by rw [pow_add]; norm_num; ring
  rw [hpow3_eq] at hexp_lt
  exact_mod_cast (by simpa using hexp_lt : ((2 ^ K : ℕ) : ℝ) < ((9 * 3 ^ A : ℕ) : ℝ))

private lemma tubeOutputMeasure_cut_state_l2_convex_le
    (a_base W_strip : ℝ) (K₁ K₂ M A : ℕ)
    (hUne : (w113TubeStrip a_base W_strip (K₁ + K₂) A).Nonempty) :
    let U := w113TubeStrip a_base W_strip (K₁ + K₂) A
    let S_A1 := Finset.range (min K₁ A + 1)
    let act := S_A1.filter (fun A₁ =>
      (cutPrefixStrip a_base W_strip K₁ A₁).Nonempty ∧
      (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).Nonempty)
    dyadicL2CollisionEnergy (tubeOutputMeasure (K₁ + K₂) M A U) M ≤
      ∑ A₁ ∈ act,
        ((((cutPrefixStrip a_base W_strip K₁ A₁).card *
            (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).card : ℕ) : ℝ) / (U.card : ℝ)) *
          dyadicL2CollisionEnergy (tubeOutputMeasure (K₁ + K₂) M A
            (wordCProductSet (cutPrefixStrip a_base W_strip K₁ A₁)
              (cutSuffixStrip a_base W_strip K₁ K₂ A A₁))) M := by
  intro U S_A1 act
  let K := K₁ + K₂
  let qf : (Fin K → Bool) → ℕ := fun u => zeroPadLiftVal K M A (extendWord K u) / 2 ^ K
  let slice : ℕ → Finset (Fin K → Bool) := fun A₁ =>
    wordCProductSet (cutPrefixStrip a_base W_strip K₁ A₁) (cutSuffixStrip a_base W_strip K₁ K₂ A A₁)
  let wt : ℕ → ℝ := fun A₁ => ((slice A₁).card : ℝ) / (U.card : ℝ)
  have hpart := w113TubeStrip_cut_state_cartesian_partition a_base W_strip K₁ K₂ A
  dsimp only at hpart
  have hU_eq : U = S_A1.biUnion slice := hpart.1
  have hdisj : (S_A1 : Set ℕ).PairwiseDisjoint slice := hpart.2.1
  have hU_ne : (U.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hUne.card_pos).ne'
  have hslice_card : ∀ A₁ : ℕ, (slice A₁).card =
      (cutPrefixStrip a_base W_strip K₁ A₁).card *
        (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).card := fun A₁ => by
    dsimp [slice, wordCProductSet]
    rw [Finset.card_image_of_injective _ (W113ThreeAdicExactProductFactorisationAndCosetFibreBase.concatWord_injective K₁ K₂),
      Finset.card_product]
  have hpt : ∀ q ∈ Finset.range (2 ^ M),
      tubeOutputMeasure K M A U q ^ 2 ≤
        ∑ A₁ ∈ act, wt A₁ * tubeOutputMeasure K M A (slice A₁) q ^ 2 := fun q hq => by
    have hq_lt : q < 2 ^ M := Finset.mem_range.mp hq
    have hmix : tubeOutputMeasure K M A U q =
        ∑ A₁ ∈ act, wt A₁ * tubeOutputMeasure K M A (slice A₁) q := by
      have hfilt : U.filter (fun u => qf u = q) =
          S_A1.biUnion (fun A₁ => (slice A₁).filter (fun u => qf u = q)) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨hu, hx⟩
          rw [hU_eq, Finset.mem_biUnion] at hu
          rcases hu with ⟨A₁, hA1, hus⟩
          exact ⟨A₁, hA1, hus, hx⟩
        · rintro ⟨A₁, hA1, hus, hx⟩
          exact ⟨hU_eq.symm ▸ Finset.mem_biUnion.mpr ⟨A₁, hA1, hus⟩, hx⟩
      have hdisj_f : (S_A1 : Set ℕ).PairwiseDisjoint
          (fun A₁ => (slice A₁).filter (fun u => qf u = q)) := fun a ha b hb hne =>
        (hdisj ha hb hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hcnt : (U.filter (fun u => qf u = q)).card =
          ∑ A₁ ∈ act, ((slice A₁).filter (fun u => qf u = q)).card := by
        rw [hfilt, Finset.card_biUnion hdisj_f]
        have hact_sub : act ⊆ S_A1 := Finset.filter_subset _ _
        rw [← Finset.sum_subset (f := fun A₁ => ((slice A₁).filter (fun u => qf u = q)).card) hact_sub]
        intro A₁ hA1 hnot
        have hemp : slice A₁ = ∅ := by
          have hn12 : ¬ ((cutPrefixStrip a_base W_strip K₁ A₁).Nonempty ∧
              (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).Nonempty) :=
            fun h => hnot (Finset.mem_filter.mpr ⟨hA1, h⟩)
          rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at hn12
          rcases hn12 with h | h <;> simp [slice, wordCProductSet, h]
        simp [hemp]
      unfold tubeOutputMeasure
      have hlhs : ((U.filter (fun u => qf u = q)).card : ℝ) / (U.card : ℝ) =
          ∑ A₁ ∈ act, (((slice A₁).filter (fun u => qf u = q)).card : ℝ) / (U.card : ℝ) := by
        have hR : ((U.filter (fun u => qf u = q)).card : ℝ) =
            ∑ A₁ ∈ act, (((slice A₁).filter (fun u => qf u = q)).card : ℝ) := by exact_mod_cast hcnt
        simpa [Finset.sum_div] using congrArg (· / (U.card : ℝ)) hR
      rw [ite_eq_left_iff.mpr (fun h => (h ⟨hUne, hq_lt⟩).elim)]
      change ((U.filter (fun u => qf u = q)).card : ℝ) / (U.card : ℝ) = _
      rw [hlhs]
      refine Finset.sum_congr rfl fun A₁ hA1 => ?_
      have hne_s : (slice A₁).Nonempty := by
        rcases (Finset.mem_filter.mp hA1).2 with ⟨⟨u₁, hu1⟩, ⟨u₂, hu2⟩⟩
        exact ⟨concatWord K₁ K₂ u₁ u₂, Finset.mem_image.mpr ⟨(u₁, u₂), Finset.mem_product.mpr ⟨hu1, hu2⟩, rfl⟩⟩
      have hs_ne : ((slice A₁).card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hne_s.card_pos).ne'
      simp only [hne_s, hq_lt, and_self, ↓reduceIte, wt]
      change (((slice A₁).filter (fun u => qf u = q)).card : ℝ) / (U.card : ℝ) =
        ((slice A₁).card : ℝ) / (U.card : ℝ) *
          ((((slice A₁).filter (fun u => qf u = q)).card : ℝ) / ((slice A₁).card : ℝ))
      field_simp [hs_ne, hU_ne]
    have hwt_nn : ∀ A₁ ∈ act, 0 ≤ wt A₁ := fun _ _ => by dsimp [wt]; positivity
    have hwt_sum : ∑ A₁ ∈ act, wt A₁ = 1 := by
      dsimp [wt]
      rw [← Finset.sum_div]
      have hcntU : ∑ A₁ ∈ act, (slice A₁).card = U.card := by
        have hact_sub : act ⊆ S_A1 := Finset.filter_subset _ _
        have hsum_sc : ∑ A₁ ∈ S_A1, (slice A₁).card =
            ∑ A₁ ∈ S_A1, (cutPrefixStrip a_base W_strip K₁ A₁).card *
              (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).card :=
          Finset.sum_congr rfl fun A₁ _ => hslice_card A₁
        rw [hpart.2.2, ← hsum_sc, ← Finset.sum_subset (f := fun A₁ => (slice A₁).card) hact_sub]
        intro A₁ hA1 hnot
        have hn12 : ¬ ((cutPrefixStrip a_base W_strip K₁ A₁).Nonempty ∧
            (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).Nonempty) :=
          fun h => hnot (Finset.mem_filter.mpr ⟨hA1, h⟩)
        rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at hn12
        rcases hn12 with h | h <;> simp [slice, wordCProductSet, h]
      have hR : ∑ A₁ ∈ act, ((slice A₁).card : ℝ) = (U.card : ℝ) := by exact_mod_cast hcntU
      rw [hR, div_self hU_ne]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq act
      (fun A₁ => Real.sqrt (wt A₁))
      (fun A₁ => Real.sqrt (wt A₁) * tubeOutputMeasure K M A (slice A₁) q)
    have hLHS_sq : (∑ A₁ ∈ act, Real.sqrt (wt A₁) *
          (Real.sqrt (wt A₁) * tubeOutputMeasure K M A (slice A₁) q)) ^ 2 =
        (∑ A₁ ∈ act, wt A₁ * tubeOutputMeasure K M A (slice A₁) q) ^ 2 := by
      congr 1; refine Finset.sum_congr rfl fun A₁ hA1 => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hwt_nn A₁ hA1)]
    have hR1 : ∑ A₁ ∈ act, Real.sqrt (wt A₁) ^ 2 = 1 := by
      have hrw : ∑ A₁ ∈ act, Real.sqrt (wt A₁) ^ 2 = ∑ A₁ ∈ act, wt A₁ :=
        Finset.sum_congr rfl fun A₁ hA1 => Real.sq_sqrt (hwt_nn A₁ hA1)
      rw [hrw, hwt_sum]
    have hR2 : ∑ A₁ ∈ act, (Real.sqrt (wt A₁) * tubeOutputMeasure K M A (slice A₁) q) ^ 2 =
        ∑ A₁ ∈ act, wt A₁ * tubeOutputMeasure K M A (slice A₁) q ^ 2 := by
      refine Finset.sum_congr rfl fun A₁ hA1 => ?_
      rw [mul_pow, Real.sq_sqrt (hwt_nn A₁ hA1)]
    rw [hmix, ← hLHS_sq]
    exact hcs.trans_eq (by rw [hR1, hR2, one_mul])
  unfold dyadicL2CollisionEnergy
  calc ∑ q ∈ Finset.range (2 ^ M), tubeOutputMeasure K M A U q ^ 2
      ≤ ∑ q ∈ Finset.range (2 ^ M), ∑ A₁ ∈ act, wt A₁ * tubeOutputMeasure K M A (slice A₁) q ^ 2 :=
        Finset.sum_le_sum hpt
    _ = ∑ A₁ ∈ act, wt A₁ * ∑ q ∈ Finset.range (2 ^ M), tubeOutputMeasure K M A (slice A₁) q ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun A₁ _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ A₁ ∈ act, ((((cutPrefixStrip a_base W_strip K₁ A₁).card *
          (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).card : ℕ) : ℝ) / (U.card : ℝ)) *
          ∑ q ∈ Finset.range (2 ^ M), tubeOutputMeasure K M A (slice A₁) q ^ 2 := by
        refine Finset.sum_congr rfl fun A₁ _ => ?_
        dsimp [wt]; rw [hslice_card]

private lemma w113_coset_slice_weighted_le (a_base W_strip : ℝ) (hW2 : W_strip < 2)
    (K₁ K₂ M A A₁ : ℕ) (hM_le_K1 : M ≤ K₁) (hK1_76 : 76 ≤ K₁) (h2M_le_3A : 2 ^ M ≤ 3 ^ A)
    (hA1_mem : A₁ ∈ Finset.range (min K₁ A + 1))
    (hU_ne : (w113TubeStrip a_base W_strip (K₁ + K₂) A).Nonempty)
    (hU1_ne : (cutPrefixStrip a_base W_strip K₁ A₁).Nonempty)
    (hU2_ne : (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).Nonempty)
    {C_b : ℝ} (hCb_nn : 0 ≤ C_b)
    (hinst_A1 : ∀ η₁ : ZMod (3 ^ A₁), η₁ ≠ 0 →
      cosetFibreFejerAvg A₁ (A - A₁) ((2 * 3 ^ (A₁ + (A - A₁))) / 2 ^ M)
        ((2 ^ ((K₁ + K₂) + M) : ℕ) : ZMod (3 ^ (A₁ + (A - A₁))))
        (wordCScaledThreeAdicMeasure K₁ K₂ (A₁ + (A - A₁))
          (cutSuffixStrip a_base W_strip K₁ K₂ A A₁)) η₁ ≤
        C_b * (((cutPrefixStrip a_base W_strip K₁ A₁).card : ℝ) / (6 * (A₁ : ℝ) * (2 : ℝ) ^ M) +
          1 / (6 * (A₁ : ℝ) * ((cutSuffixStrip a_base W_strip K₁ K₂ A A₁).card : ℝ)))) :
    let U := w113TubeStrip a_base W_strip (K₁ + K₂) A
    let U₁ := cutPrefixStrip a_base W_strip K₁ A₁
    let U₂ := cutSuffixStrip a_base W_strip K₁ K₂ A A₁
    ((((U₁.card * U₂.card : ℕ) : ℝ) / (U.card : ℝ)) *
        dyadicL2CollisionEnergy (tubeOutputMeasure (K₁ + K₂) M A (wordCProductSet U₁ U₂)) M) ≤
      (91 + C_b) * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M) := by
  intro U U₁ U₂
  have hA1_le_A : A₁ ≤ A := by have := Finset.mem_range.mp hA1_mem; omega
  let A₂ := A - A₁
  have hA_eq : A₁ + A₂ = A := Nat.add_sub_cancel' hA1_le_A
  have hU2_ones : ∀ u₂ ∈ U₂, onesTotal K₂ (extendWord K₂ u₂) = A₂ :=
    fun u₂ hu2 => (Finset.mem_filter.mp hu2).2
  have h2K1_93A1 : 2 ^ K₁ < 9 * 3 ^ A₁ := nonempty_inFixedStrip_two_pow_lt hW2 hU1_ne
  have hA1_pos : 1 ≤ A₁ := by
    by_contra h0
    have hA10 : A₁ = 0 := by omega
    subst hA10
    have h2_76 : 2 ^ 76 ≤ 2 ^ K₁ := Nat.pow_le_pow_right (by decide) hK1_76
    have hbig : 9 * 3 ^ 0 < 2 ^ 76 := by decide
    omega
  have h2M_le_93A1 : 2 ^ M ≤ 9 * 3 ^ A₁ :=
    (Nat.pow_le_pow_right (by decide) hM_le_K1).trans h2K1_93A1.le
  let B_coset := C_b * ((U₁.card : ℝ) / (6 * (A₁ : ℝ) * (2 : ℝ) ^ M) +
    1 / (6 * (A₁ : ℝ) * (U₂.card : ℝ)))
  have hB_nn : 0 ≤ B_coset := by dsimp [B_coset]; positivity
  have hprod_base := w113_product_dyadic_l2_le_coset_fibre_bound a_base W_strip hW2
    K₁ K₂ M A₁ A₂ hA1_pos (hA_eq.symm ▸ h2M_le_3A) U₁ hU1_ne Finset.Subset.rfl U₂ hU2_ne hU2_ones
    hB_nn hinst_A1
  have htail_le : (2 : ℝ) ^ M / (3 : ℝ) ^ (2 * A₁) ≤ 81 / (2 : ℝ) ^ M := by
    have h2M_93R : (2 : ℝ) ^ M ≤ 9 * (3 : ℝ) ^ A₁ := by exact_mod_cast h2M_le_93A1
    have hsq := pow_le_pow_left₀ (by positivity) h2M_93R 2
    have h3sq : ((3 : ℝ) ^ A₁) ^ 2 = (3 : ℝ) ^ (2 * A₁) := by rw [← pow_mul, mul_comm A₁ 2]
    have h2sq : ((2 : ℝ) ^ M) ^ 2 = (2 : ℝ) ^ M * (2 : ℝ) ^ M := sq _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [hsq, h3sq, h2sq]
  have hU1_neR : (U₁.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hU1_ne.card_pos).ne'
  have hU2_neR : (U₂.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hU2_ne.card_pos).ne'
  have hA1_neR : (A₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hA1_pos).ne'
  have h2M_neR : (2 : ℝ) ^ M ≠ 0 := by positivity
  have hcoset_sim : (6 * (A₁ : ℝ) / (U₁.card : ℝ)) * B_coset =
      C_b * (1 / ((U₁.card : ℝ) * (U₂.card : ℝ)) + 1 / (2 : ℝ) ^ M) := by
    dsimp [B_coset]
    have hmul : (6 * (A₁ : ℝ) / (U₁.card : ℝ)) *
        (C_b * ((U₁.card : ℝ) / (6 * (A₁ : ℝ) * (2 : ℝ) ^ M) + 1 / (6 * (A₁ : ℝ) * (U₂.card : ℝ)))) =
        C_b * (1 / ((U₁.card : ℝ) * (U₂.card : ℝ)) + 1 / (2 : ℝ) ^ M) := by
      field_simp [hU1_neR, hU2_neR, hA1_neR, h2M_neR]
      ring
    exact hmul
  have hprod_le : dyadicL2CollisionEnergy (tubeOutputMeasure (K₁ + K₂) M A (wordCProductSet U₁ U₂)) M ≤
      91 / (2 : ℝ) ^ M + C_b * (1 / ((U₁.card : ℝ) * (U₂.card : ℝ)) + 1 / (2 : ℝ) ^ M) := by
    have hpe : dyadicL2CollisionEnergy (tubeOutputMeasure (K₁ + K₂) M A (wordCProductSet U₁ U₂)) M ≤
        10 / (2 : ℝ) ^ M + (2 : ℝ) ^ M / (3 : ℝ) ^ (2 * A₁) +
          (6 * (A₁ : ℝ) / (U₁.card : ℝ)) * B_coset := by
      have hpe' := hprod_base
      rw [hA_eq] at hpe'
      exact hpe'
    have h91 : (10 : ℝ) / (2 : ℝ) ^ M + 81 / (2 : ℝ) ^ M = 91 / (2 : ℝ) ^ M := by ring
    linarith [hpe, htail_le, hcoset_sim, h91]
  have hU_neR : (U.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hU_ne.card_pos).ne'
  let wt := (((U₁.card * U₂.card : ℕ) : ℝ) / (U.card : ℝ))
  have hwt_nn : 0 ≤ wt := by dsimp [wt]; positivity
  have hpart := w113TubeStrip_cut_state_cartesian_partition a_base W_strip K₁ K₂ A
  have hwt_le1 : wt ≤ 1 := by
    dsimp [wt]
    rw [div_le_one (by positivity)]
    have hsub_u : wordCProductSet U₁ U₂ ⊆ U := fun u hu => by
      change u ∈ w113TubeStrip a_base W_strip (K₁ + K₂) A
      rw [hpart.1]; exact Finset.mem_biUnion.mpr ⟨A₁, hA1_mem, hu⟩
    have hcard_prod : (wordCProductSet U₁ U₂).card = U₁.card * U₂.card := by
      unfold wordCProductSet
      rw [Finset.card_image_of_injective _
        (W113ThreeAdicExactProductFactorisationAndCosetFibreBase.concatWord_injective K₁ K₂),
        Finset.card_product]
    exact_mod_cast (hcard_prod ▸ Finset.card_le_card hsub_u)
  have hwt_mul : wt * (91 / (2 : ℝ) ^ M +
        C_b * (1 / ((U₁.card : ℝ) * (U₂.card : ℝ)) + 1 / (2 : ℝ) ^ M)) ≤
      (91 + C_b) * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M) := by
    have hexp : wt * (91 / (2 : ℝ) ^ M +
        C_b * (1 / ((U₁.card : ℝ) * (U₂.card : ℝ)) + 1 / (2 : ℝ) ^ M)) =
        wt * ((91 + C_b) / (2 : ℝ) ^ M) + C_b / (U.card : ℝ) := by
      dsimp [wt]; push_cast; field_simp [hU1_neR, hU2_neR, hU_neR, h2M_neR]; ring
    rw [hexp]
    have hm1 : wt * ((91 + C_b) / (2 : ℝ) ^ M) ≤ (91 + C_b) / (2 : ℝ) ^ M := by
      simpa using mul_le_mul_of_nonneg_right hwt_le1 (by positivity : 0 ≤ (91 + C_b) / (2 : ℝ) ^ M)
    have hm2 : C_b / (U.card : ℝ) ≤ (91 + C_b) / (U.card : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hrhs_eq : (91 + C_b) * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M) =
        (91 + C_b) / (2 : ℝ) ^ M + (91 + C_b) / (U.card : ℝ) := by ring
    linarith [hm1, hm2, hrhs_eq]
  exact (mul_le_mul_of_nonneg_left hprod_le hwt_nn).trans hwt_mul

/-- **Direct Coset-Fibre Wiring to `TubeOutputModTwoPowL2BoundAt58` & `[1, 35]` Expulsion (`0` Premises, `#510`):**
Any uniform `B_coset` bound on the `K₁ = 3 * K / 5` coset-fibre Fejér average discharges `#501`'s
`TubeOutputModTwoPowL2BoundAt58` and `EffectiveABC`-free `[1, 35]` cycle expulsion. -/
theorem w113_coset_fibre_fejer_bound_discharges_1_35_expulsion
    (h_coset : ∀ W_strip : ℝ, 0 ≤ W_strip →
      (65 : ℝ) * W_strip + (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 114 →
      ∃ C_b : ℝ, 1 ≤ C_b ∧
        ∀ (a_base : ℝ) (K A : ℕ), 128 ≤ K → A ≤ K →
          let K₁ := 3 * K / 5
          let K₂ := K - 3 * K / 5
          let M := (58 * K) / 100
          let U := w113TubeStrip a_base W_strip (K₁ + K₂) A
          U.Nonempty →
          ∀ A₁ ∈ Finset.range (min K₁ A + 1),
            let U₁ := cutPrefixStrip a_base W_strip K₁ A₁
            let U₂ := cutSuffixStrip a_base W_strip K₁ K₂ A A₁
            U₁.Nonempty → U₂.Nonempty →
            ∀ η₁ : ZMod (3 ^ A₁), η₁ ≠ 0 →
              cosetFibreFejerAvg A₁ (A - A₁) ((2 * 3 ^ (A₁ + (A - A₁))) / 2 ^ M)
                ((2 ^ ((K₁ + K₂) + M) : ℕ) : ZMod (3 ^ (A₁ + (A - A₁))))
                (wordCScaledThreeAdicMeasure K₁ K₂ (A₁ + (A - A₁)) U₂) η₁ ≤
                C_b * ((U₁.card : ℝ) / (6 * (A₁ : ℝ) * (2 : ℝ) ^ M) +
                  1 / (6 * (A₁ : ℝ) * (U₂.card : ℝ)))) :
    TubeOutputModTwoPowL2BoundAt58 ∧
    (TwoThreeLogIrrationalityExponentTwo →
      ∃ (C_135 : ℝ) (S₀ : ℕ), 0 < C_135 ∧ 2 ≤ S₀ ∧
        ∀ (S x_min : ℕ), 1 ≤ S → 3 ≤ x_min → iterShortcut S x_min = x_min →
          (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
          (∀ t : ℕ, (x_min : ℝ) ≤ (iterShortcut t x_min : ℝ) ∧
            (iterShortcut t x_min : ℝ) ≤ 35 * (x_min : ℝ)) →
          let E_low := (Finset.range S).filter (fun t =>
            10 * iterShortcut t x_min ≤ 53 * x_min ∧ 53 * x_min < 10 * iterShortcut ((t + 1) % S) x_min)
          let E_hov := hoverExitSet S x_min (53 / 10) 35
          (S : ℝ) ≤ ((E_low.card : ℝ) + 2 * (E_hov.card : ℝ)) *
              ((hoverBoxScale x_min 35 + 128 : ℕ) : ℝ) +
              C_135 * (S : ℝ) ^ (9794 / 10000 : ℝ) ∧
          (E_low = ∅ → E_hov = ∅ → S < S₀)) := by
  have hl2 : TubeOutputModTwoPowL2BoundAt58 := by
    intro W_strip hW_nn hW_lt
    have hW2 : W_strip < 2 := by
      have habs : 0 ≤ (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| := by positivity
      linarith
    obtain ⟨C_b, hCb, hinst⟩ := h_coset W_strip hW_nn hW_lt
    let C_act : ℝ := ((Nat.floor W_strip + 1 : ℕ) : ℝ) * (91 + C_b)
    have hCact_ge1 : 1 ≤ C_act := by
      have hfl1 : (1 : ℝ) ≤ ((Nat.floor W_strip + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
      nlinarith
    refine ⟨C_act, hCact_ge1, fun a_base K A hK128 hAK => ?_⟩
    intro M_goal U_goal
    let M := (58 * K) / 100
    let K₁ := 3 * K / 5
    let K₂ := K - 3 * K / 5
    have hK_eq : K₁ + K₂ = K := by omega
    have hM_le_K1 : M ≤ K₁ := by dsimp [M, K₁]; omega
    have hK1_76 : 76 ≤ K₁ := by dsimp [K₁]; omega
    change ∑ x : ZMod (2 ^ M),
        (((w113TubeStrip a_base W_strip K A).filter (fun u =>
          (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ) ^ 2 ≤
        C_act * (((w113TubeStrip a_base W_strip K A).card : ℝ) +
          ((w113TubeStrip a_base W_strip K A).card : ℝ) ^ 2 / (2 : ℝ) ^ M)
    set U0 := w113TubeStrip a_base W_strip K A
    by_cases hU0ne : U0.Nonempty
    · have hcongr : ∀ (K' : ℕ) (h : K' = K),
          (w113TubeStrip a_base W_strip K' A).card = U0.card ∧
          ∑ x : ZMod (2 ^ M),
              (((U0.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ)) ^ 2 =
            ∑ x : ZMod (2 ^ M),
              ((((w113TubeStrip a_base W_strip K' A).filter (fun u =>
                (wordShortcutOut K' (extendWord K' u) : ZMod (2 ^ M)) = x)).card : ℝ)) ^ 2 := by
        intro K' h; subst h; exact ⟨rfl, rfl⟩
      let U := w113TubeStrip a_base W_strip (K₁ + K₂) A
      have hU_eq : U.card = U0.card := (hcongr (K₁ + K₂) hK_eq).1
      have hL2_eq_split := (hcongr (K₁ + K₂) hK_eq).2
      have hUne : U.Nonempty := by rwa [← Finset.card_pos, hU_eq, Finset.card_pos]
      have hU_ones : ∀ u ∈ U, onesTotal (K₁ + K₂) (extendWord (K₁ + K₂) u) = A :=
        fun u hu => (Finset.mem_filter.mp hu).2
      have h2K_93A := nonempty_inFixedStrip_two_pow_lt hW2 hUne
      have h2M_le_3A : 2 ^ M ≤ 3 ^ A := by
        have hM4 : M + 4 ≤ K₁ + K₂ := by dsimp [M, K₁, K₂]; omega
        have hpow_le : 2 ^ (M + 4) ≤ 2 ^ (K₁ + K₂) := Nat.pow_le_pow_right (by decide) hM4
        have h16 : 2 ^ (M + 4) = 16 * 2 ^ M := by rw [pow_add]; norm_num; ring
        omega
      let S_A1 := Finset.range (min K₁ A + 1)
      let act := S_A1.filter (fun A₁ =>
        (cutPrefixStrip a_base W_strip K₁ A₁).Nonempty ∧
        (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).Nonempty)
      have hconv := tubeOutputMeasure_cut_state_l2_convex_le a_base W_strip K₁ K₂ M A hUne
      dsimp only at hconv
      have h_slice : ∀ A₁ ∈ act,
          ((((cutPrefixStrip a_base W_strip K₁ A₁).card *
              (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).card : ℕ) : ℝ) / (U.card : ℝ)) *
            dyadicL2CollisionEnergy (tubeOutputMeasure (K₁ + K₂) M A
              (wordCProductSet (cutPrefixStrip a_base W_strip K₁ A₁)
                (cutSuffixStrip a_base W_strip K₁ K₂ A A₁))) M ≤
          (91 + C_b) * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M) := fun A₁ hA1 => by
        have hA1m := Finset.mem_filter.mp hA1
        exact w113_coset_slice_weighted_le a_base W_strip hW2 K₁ K₂ M A A₁
          hM_le_K1 hK1_76 h2M_le_3A hA1m.1 hUne hA1m.2.1 hA1m.2.2 (by linarith)
          (hinst a_base K A hK128 hAK hUne A₁ hA1m.1 hA1m.2.1 hA1m.2.2)
      have hact_sub : act ⊆ S_A1.filter (fun A₁ => (cutPrefixStrip a_base W_strip K₁ A₁).Nonempty) :=
        fun A₁ hA1 => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA1).1, (Finset.mem_filter.mp hA1).2.1⟩
      have hact_card : (act.card : ℝ) ≤ ((Nat.floor W_strip + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hact_sub).trans
          (active_cutPrefixStrip_card_le a_base W_strip hW_nn K₁ S_A1)
      have hdyad_le : dyadicL2CollisionEnergy (tubeOutputMeasure (K₁ + K₂) M A U) M ≤
          C_act * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M) := calc
        dyadicL2CollisionEnergy (tubeOutputMeasure (K₁ + K₂) M A U) M
            ≤ ∑ _A₁ ∈ act, (91 + C_b) * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M) :=
              hconv.trans (Finset.sum_le_sum h_slice)
        _ = (act.card : ℝ) * ((91 + C_b) * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Nat.floor W_strip + 1 : ℕ) : ℝ) * ((91 + C_b) * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M)) :=
              mul_le_mul_of_nonneg_right hact_card (by positivity)
        _ = C_act * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M) := by dsimp [C_act]; ring
      have hmul := mul_le_mul_of_nonneg_left hdyad_le (sq_nonneg (U.card : ℝ))
      rw [w113_tubeOutputMeasure_l2_eq_wordShortcutOut_energy (K₁ + K₂) M A U hUne hU_ones] at hmul
      have hU_ne : (U.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hUne.card_pos).ne'
      have hrew : (U.card : ℝ) ^ 2 * (C_act * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M)) =
          C_act * ((U.card : ℝ) + (U.card : ℝ) ^ 2 / (2 : ℝ) ^ M) := by
        field_simp [hU_ne]
      have hres := hmul.trans_eq hrew
      rw [hL2_eq_split]
      exact hres.trans_eq (by rw [hU_eq])
    · rw [Finset.not_nonempty_iff_eq_empty] at hU0ne
      simp [U0, hU0ne]
  exact ⟨hl2, fun hmu => tube_output_l2_at58_implies_1_35_combined_expulsion hl2 hmu⟩

/-- **Principal Declaration `#510` (`Track 75B`: Carry-Free `3`-Adic Product Factorisation & Coset-Fibre Duality):** -/
theorem w113_three_adic_exact_product_factorisation_and_coset_fibre_duality :
    (∀ (K₁ K₂ A₁ A₂ : ℕ) (U₁ : Finset (Fin K₁ → Bool)) (U₂ : Finset (Fin K₂ → Bool)),
      (∀ u₂ ∈ U₂, onesTotal K₂ (extendWord K₂ u₂) = A₂) →
      ∀ η : ZMod (3 ^ (A₁ + A₂)),
      zmodFT (3 ^ (A₁ + A₂))
          (wordCThreeAdicMeasure (K₁ + K₂) (A₁ + A₂) (wordCProductSet U₁ U₂)) η =
        zmodFT (3 ^ A₁) (wordCThreeAdicMeasure K₁ A₁ U₁) (ZMod.cast η) *
          zmodFT (3 ^ (A₁ + A₂)) (wordCScaledThreeAdicMeasure K₁ K₂ (A₁ + A₂) U₂) η) ∧
    (∀ (a_base W_strip : ℝ), W_strip < 2 →
      ∀ (K₁ K₂ M A₁ A₂ : ℕ), 1 ≤ A₁ → 2 ^ M ≤ 3 ^ (A₁ + A₂) →
      ∀ (U₁ : Finset (Fin K₁ → Bool)), U₁.Nonempty → U₁ ⊆ w113TubeStrip a_base W_strip K₁ A₁ →
      ∀ (U₂ : Finset (Fin K₂ → Bool)), U₂.Nonempty →
      (∀ u₂ ∈ U₂, onesTotal K₂ (extendWord K₂ u₂) = A₂) →
      ∀ {B_coset : ℝ}, 0 ≤ B_coset →
      (∀ η₁ : ZMod (3 ^ A₁), η₁ ≠ 0 →
        cosetFibreFejerAvg A₁ A₂ ((2 * 3 ^ (A₁ + A₂)) / 2 ^ M)
          ((2 ^ ((K₁ + K₂) + M) : ℕ) : ZMod (3 ^ (A₁ + A₂)))
          (wordCScaledThreeAdicMeasure K₁ K₂ (A₁ + A₂) U₂) η₁ ≤ B_coset) →
      dyadicL2CollisionEnergy
          (tubeOutputMeasure (K₁ + K₂) M (A₁ + A₂) (wordCProductSet U₁ U₂)) M ≤
        10 / (2 : ℝ) ^ M + (2 : ℝ) ^ M / (3 : ℝ) ^ (2 * A₁) +
          (6 * (A₁ : ℝ) / (U₁.card : ℝ)) * B_coset) ∧
    ((∀ W_strip : ℝ, 0 ≤ W_strip →
      (65 : ℝ) * W_strip + (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 114 →
      ∃ C_b : ℝ, 1 ≤ C_b ∧
        ∀ (a_base : ℝ) (K A : ℕ), 128 ≤ K → A ≤ K →
          let K₁ := 3 * K / 5
          let K₂ := K - 3 * K / 5
          let M := (58 * K) / 100
          let U := w113TubeStrip a_base W_strip (K₁ + K₂) A
          U.Nonempty →
          ∀ A₁ ∈ Finset.range (min K₁ A + 1),
            let U₁ := cutPrefixStrip a_base W_strip K₁ A₁
            let U₂ := cutSuffixStrip a_base W_strip K₁ K₂ A A₁
            U₁.Nonempty → U₂.Nonempty →
            ∀ η₁ : ZMod (3 ^ A₁), η₁ ≠ 0 →
              cosetFibreFejerAvg A₁ (A - A₁) ((2 * 3 ^ (A₁ + (A - A₁))) / 2 ^ M)
                ((2 ^ ((K₁ + K₂) + M) : ℕ) : ZMod (3 ^ (A₁ + (A - A₁))))
                (wordCScaledThreeAdicMeasure K₁ K₂ (A₁ + (A - A₁)) U₂) η₁ ≤
                C_b * ((U₁.card : ℝ) / (6 * (A₁ : ℝ) * (2 : ℝ) ^ M) +
                  1 / (6 * (A₁ : ℝ) * (U₂.card : ℝ)))) →
      TubeOutputModTwoPowL2BoundAt58) :=
  ⟨fun K₁ K₂ A₁ A₂ U₁ U₂ hU2 η => zmodFT_wordCProduct_eq_mul K₁ K₂ A₁ A₂ U₁ U₂ hU2 η,
   fun a W hW K₁ K₂ M A₁ A₂ hA1 h2M U₁ h1 h1s U₂ h2 h2o _ hBnn hB =>
     w113_product_dyadic_l2_le_coset_fibre_bound a W hW K₁ K₂ M A₁ A₂ hA1 h2M U₁ h1 h1s U₂ h2 h2o hBnn hB,
   fun hcos => (w113_coset_fibre_fejer_bound_discharges_1_35_expulsion hcos).1⟩

end CollatzAnalytic.W113ThreeAdicExactProductFactorisationAndCosetFibreCore

-- APAF Bioinformatics | W113ThreeAdicExactProductFactorisationAndCosetFibreCore.lean | Approved | 2026-12-17
