/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.W113CutStateCartesianFactorizationAndTwoCarryConvolutionCore

/-!
# Exact `ℤ`-Lift & Sharp `DE-0161` Prefix Additive-Energy Floor (`Track 72A`, `#497`)

Diagnoses why symmetric `K₁ = K / 2` half-block additive energy cannot decay below `2^{-0.58 K}`
and establishes the exact integer-lift correspondence behind `DE-0149`:

1. **Exact Integer Collision Lift (`0` Premises):**
   Whenever `2 * 3^{A₁} * (2^{K₁ + K₂} + 2^{K₁}) ≤ 2^{K₁ + K₂ + M}`, any 4-tuple
   `u, v, w, z : Fin K₁ → Bool` with `onesTotal K₁ = A₁` satisfying
   `cutPrefixCell K₁ K₂ M A₁ u + cutPrefixCell K₁ K₂ M A₁ v = cutPrefixCell K₁ K₂ M A₁ w + cutPrefixCell K₁ K₂ M A₁ z`
   in `ZMod (2^M)` lifts with zero modular wrap-around to the exact integer identity
   `(3 : ℤ)^A₁ * Δ_r + (wordC u + wordC v - wordC w - wordC z) = 0`, forcing
   `(3 : ℤ)^A₁ ∣ Δ_wordC` and `|Δ_r| < 2 * 2^{K₁}`.
2. **Exact Converse Near-Collision Congruence (`0` Premises):**
   Whenever `(3 : ℤ)^A₁ ∣ Δ_wordC` and `1 ≤ K₂`, the prefix cell combination
   `q₁(u) + q₁(v) - q₁(w) - q₁(z)` in `ZMod (2^M)` belongs to `{-2, -1, 0, 1, 2}`.
3. **Sharp `DE-0161` `3^{-A₁}` Additive-Energy Floor (`0` Premises):**
   Cauchy-Schwarz over `ZMod (3^{A₁})` forces `1 / (5 * 3^{A₁}) ≤ E_+(μ₁)`, proving that symmetric
   cuts (`3^{A₁} ≈ 2^{0.50 K}`) cannot beat `O(2^{-0.58 K})`.
-/

namespace CollatzAnalytic.W113ExactIntegerLiftAndDE0161PrefixAdditiveEnergyBarrierCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.HighCarryShortcutOutputFibreMultiplicityCore
open CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase
open CollatzAnalytic.OpenAISelfSimilarDyadicCellAndShortWindowAPReductionCore
open CollatzAnalytic.TwoBlockTwistedCarryConvolutionAndYoungBarrierCore
open CollatzAnalytic.W113CutStateCartesianFactorizationAndTwoCarryConvolutionCore

private instance instNeZeroTwoPowEIL (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

private instance instNeZeroThreePowEIL (n : ℕ) : NeZero (3 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 3) n)⟩

/-- Additive energy `E_+(μ) = ∑_x (μ * μ)(x)^2` on `ZMod (2^M)`. -/
def zmodAdditiveEnergy {M : ℕ} (μ : ZMod (2 ^ M) → ℝ) : ℝ :=
  ∑ x : ZMod (2 ^ M), addGroupConv μ μ x ^ 2

/-- Universal upper bound `wordC K w < 3 ^ (onesTotal K w) * 2 ^ K` (`0` premises). -/
theorem wordC_lt_three_pow_mul_two_pow :
    ∀ (K : ℕ) (w : ℕ → Bool), wordC K w < 3 ^ onesTotal K w * 2 ^ K
  | 0, w => by
      simp [wordC, onesTotal]
  | K + 1, w => by
      have ih := wordC_lt_three_pow_mul_two_pow K w
      rw [wordC_succ, onesTotal_succ]
      cases hwt : w K
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        have h2 : 2 ^ K ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ K)
        calc wordC K w < 3 ^ onesTotal K w * 2 ^ K := ih
          _ ≤ 3 ^ onesTotal K w * 2 ^ (K + 1) := Nat.mul_le_mul_left _ h2
      · simp only [↓reduceIte]
        have h3_ge : 1 ≤ 3 ^ (onesTotal K w + 1) := Nat.one_le_pow _ 3 (by decide)
        have h2k_le : 2 ^ K ≤ 3 ^ (onesTotal K w + 1) * 2 ^ K := by
          calc 2 ^ K = 1 * 2 ^ K := (one_mul _).symm
            _ ≤ 3 ^ (onesTotal K w + 1) * 2 ^ K := Nat.mul_le_mul_right _ h3_ge
        calc 3 * wordC K w + 2 ^ K
            < 3 * (3 ^ onesTotal K w * 2 ^ K) + 2 ^ K := by omega
          _ = 3 ^ (onesTotal K w + 1) * 2 ^ K + 2 ^ K := by rw [pow_succ']; ring
          _ ≤ 3 ^ (onesTotal K w + 1) * 2 ^ K + 3 ^ (onesTotal K w + 1) * 2 ^ K := by omega
          _ = 3 ^ (onesTotal K w + 1) * 2 ^ (K + 1) := by rw [pow_succ]; ring

lemma cutPrefixLift_dvd (K₁ K₂ M A₁ : ℕ) (x : Fin K₁ → Bool) :
    2 ^ (K₁ + K₂ + M) ∣
      3 ^ A₁ * zeroPadLiftVal K₁ (K₂ + M) A₁ (extendWord K₁ x) + wordC K₁ (extendWord K₁ x) := by
  have hz : ((3 ^ A₁ * zeroPadLiftVal K₁ (K₂ + M) A₁ (extendWord K₁ x) +
      wordC K₁ (extendWord K₁ x) : ℕ) : ZMod (2 ^ (K₁ + (K₂ + M)))) = 0 := by
    unfold zeroPadLiftVal zeroPadLiftZMod
    push_cast
    rw [ZMod.natCast_zmod_val]
    calc (3 : ZMod (2 ^ (K₁ + (K₂ + M)))) ^ A₁ *
          (-((inv3ZMod (K₁ + (K₂ + M))) ^ A₁ *
            (wordC K₁ (extendWord K₁ x) : ZMod (2 ^ (K₁ + (K₂ + M)))))) +
          (wordC K₁ (extendWord K₁ x) : ZMod (2 ^ (K₁ + (K₂ + M))))
        = -((3 : ZMod (2 ^ (K₁ + (K₂ + M)))) ^ A₁ *
            (inv3ZMod (K₁ + (K₂ + M))) ^ A₁) *
            (wordC K₁ (extendWord K₁ x) : ZMod (2 ^ (K₁ + (K₂ + M)))) +
          (wordC K₁ (extendWord K₁ x) : ZMod (2 ^ (K₁ + (K₂ + M)))) := by ring
      _ = 0 := by rw [inv3_pow_cancel]; ring
  have hd := (ZMod.natCast_eq_zero_iff _ (2 ^ (K₁ + (K₂ + M)))).mp hz
  simpa only [add_assoc] using hd

lemma quad_lift_mod_eq (K₁ K₂ M A₁ : ℕ) (u v w z : Fin K₁ → Bool) :
    let L := fun x : Fin K₁ → Bool => zeroPadLiftVal K₁ (K₂ + M) A₁ (extendWord K₁ x)
    let q := fun x : Fin K₁ → Bool => L x / 2 ^ (K₁ + K₂)
    let r := fun x : Fin K₁ → Bool => L x % 2 ^ (K₁ + K₂)
    let Δ_q : ℤ := (q u : ℤ) + q v - q w - q z
    let Δ_r : ℤ := (r u : ℤ) + r v - r w - r z
    let Δ_wc : ℤ := (wordC K₁ (extendWord K₁ u) : ℤ) + wordC K₁ (extendWord K₁ v) -
      wordC K₁ (extendWord K₁ w) - wordC K₁ (extendWord K₁ z)
    ((2 : ℤ) ^ (K₁ + K₂ + M)) ∣
      ((3 : ℤ) ^ A₁ * ((2 : ℤ) ^ (K₁ + K₂) * Δ_q + Δ_r) + Δ_wc) := by
  intro L q r Δ_q Δ_r Δ_wc
  have hd : ∀ x : Fin K₁ → Bool,
      ((2 : ℤ) ^ (K₁ + K₂ + M)) ∣ ((3 : ℤ) ^ A₁ * (L x : ℤ) + (wordC K₁ (extendWord K₁ x) : ℤ)) :=
    fun x => by exact_mod_cast cutPrefixLift_dvd K₁ K₂ M A₁ x
  have hsplit : ∀ x : Fin K₁ → Bool,
      (L x : ℤ) = (2 : ℤ) ^ (K₁ + K₂) * (q x : ℤ) + (r x : ℤ) := fun x => by
    exact_mod_cast (Nat.div_add_mod (L x) (2 ^ (K₁ + K₂))).symm
  have hcomb : ((3 : ℤ) ^ A₁ * ((2 : ℤ) ^ (K₁ + K₂) * Δ_q + Δ_r) + Δ_wc) =
      (((3 : ℤ) ^ A₁ * (L u : ℤ) + (wordC K₁ (extendWord K₁ u) : ℤ)) +
       ((3 : ℤ) ^ A₁ * (L v : ℤ) + (wordC K₁ (extendWord K₁ v) : ℤ))) -
      (((3 : ℤ) ^ A₁ * (L w : ℤ) + (wordC K₁ (extendWord K₁ w) : ℤ)) +
       ((3 : ℤ) ^ A₁ * (L z : ℤ) + (wordC K₁ (extendWord K₁ z) : ℤ))) := by
    dsimp [Δ_q, Δ_r, Δ_wc]
    rw [hsplit u, hsplit v, hsplit w, hsplit z]
    ring
  rw [hcomb]
  exact Int.dvd_sub (Int.dvd_add (hd u) (hd v)) (Int.dvd_add (hd w) (hd z))

/-! ## 1. Exact Integer Collision Lift & Converse `mod 3^{A₁}` Near-Collision (`0` Premises) -/

/-- **Exact Integer Lift of `cutPrefixCell` Additive Collisions (`0` Premises, `#497`):**
Whenever `2 * 3^{A₁} * (2^{K₁ + K₂} + 2^{K₁}) ≤ 2^{K₁ + K₂ + M}`, any 4-tuple `(u, v, w, z)` with
`onesTotal = A₁` solving `q₁(u) + q₁(v) = q₁(w) + q₁(z)` in `ZMod (2^M)` obeys the exact integer
equation `3^{A₁} * Δ_r + Δ_wordC = 0`, forcing `3^{A₁} ∣ Δ_wordC` and `|Δ_r| < 2 * 2^{K₁}`. -/
theorem cutPrefixCell_additive_collision_exact_int_lift (K₁ K₂ M A₁ : ℕ)
    (hmod : 2 * 3 ^ A₁ * (2 ^ (K₁ + K₂) + 2 ^ K₁) ≤ 2 ^ (K₁ + K₂ + M))
    (u v w z : Fin K₁ → Bool)
    (hu : onesTotal K₁ (extendWord K₁ u) = A₁) (hv : onesTotal K₁ (extendWord K₁ v) = A₁)
    (hw : onesTotal K₁ (extendWord K₁ w) = A₁) (hz : onesTotal K₁ (extendWord K₁ z) = A₁)
    (hcoll : cutPrefixCell K₁ K₂ M A₁ u + cutPrefixCell K₁ K₂ M A₁ v =
      cutPrefixCell K₁ K₂ M A₁ w + cutPrefixCell K₁ K₂ M A₁ z) :
    let r := fun x : Fin K₁ → Bool => zeroPadLiftVal K₁ (K₂ + M) A₁ (extendWord K₁ x) % 2 ^ (K₁ + K₂)
    let Δ_r : ℤ := (r u : ℤ) + r v - r w - r z
    let Δ_wc : ℤ := (wordC K₁ (extendWord K₁ u) : ℤ) + wordC K₁ (extendWord K₁ v) -
      wordC K₁ (extendWord K₁ w) - wordC K₁ (extendWord K₁ z)
    (3 : ℤ) ^ A₁ * Δ_r + Δ_wc = 0 ∧ (3 : ℤ) ^ A₁ ∣ Δ_wc ∧ |Δ_r| < 2 * (2 : ℤ) ^ K₁ := by
  intro r Δ_r Δ_wc
  set L := fun x : Fin K₁ → Bool => zeroPadLiftVal K₁ (K₂ + M) A₁ (extendWord K₁ x)
  set q := fun x : Fin K₁ → Bool => L x / 2 ^ (K₁ + K₂)
  let Δ_q : ℤ := (q u : ℤ) + q v - q w - q z
  have hcast_eq : ((Δ_q : ℤ) : ZMod (2 ^ M)) = 0 := by
    have hq_cast : ∀ x : Fin K₁ → Bool, ((q x : ℕ) : ZMod (2 ^ M)) = cutPrefixCell K₁ K₂ M A₁ x :=
      fun _ => rfl
    dsimp [Δ_q]
    push_cast
    rw [hq_cast u, hq_cast v, hq_cast w, hq_cast z, hcoll]
    ring
  have hdvd_q : ((2 : ℤ) ^ M) ∣ Δ_q := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd Δ_q (2 ^ M)).mp hcast_eq
  rcases hdvd_q with ⟨k_q, hk_q⟩
  have hcomb_dvd := quad_lift_mod_eq K₁ K₂ M A₁ u v w z
  change ((2 : ℤ) ^ (K₁ + K₂ + M)) ∣
      ((3 : ℤ) ^ A₁ * ((2 : ℤ) ^ (K₁ + K₂) * Δ_q + Δ_r) + Δ_wc) at hcomb_dvd
  have hmul_div : ((2 : ℤ) ^ (K₁ + K₂ + M)) ∣
      ((3 : ℤ) ^ A₁ * ((2 : ℤ) ^ (K₁ + K₂) * (((2 : ℤ) ^ M) * k_q))) := by
    refine ⟨(3 : ℤ) ^ A₁ * k_q, ?_⟩
    rw [show K₁ + K₂ + M = (K₁ + K₂) + M by rfl, pow_add]
    ring
  have hdvd_lin : ((2 : ℤ) ^ (K₁ + K₂ + M)) ∣ ((3 : ℤ) ^ A₁ * Δ_r + Δ_wc) := by
    have hrew : (3 : ℤ) ^ A₁ * Δ_r + Δ_wc =
        ((3 : ℤ) ^ A₁ * ((2 : ℤ) ^ (K₁ + K₂) * Δ_q + Δ_r) + Δ_wc) -
        ((3 : ℤ) ^ A₁ * ((2 : ℤ) ^ (K₁ + K₂) * (((2 : ℤ) ^ M) * k_q))) := by
      rw [← hk_q]; ring
    rw [hrew]
    exact Int.dvd_sub hcomb_dvd hmul_div
  have hr_lt : ∀ x : Fin K₁ → Bool, (r x : ℤ) < (2 : ℤ) ^ (K₁ + K₂) := fun x => by
    exact_mod_cast Nat.mod_lt (L x) (pow_pos (by decide) (K₁ + K₂))
  have hr_nn : ∀ x : Fin K₁ → Bool, (0 : ℤ) ≤ r x := fun _ => Int.natCast_nonneg _
  have hdr_abs : |Δ_r| < 2 * (2 : ℤ) ^ (K₁ + K₂) := by
    dsimp [Δ_r]
    rw [abs_lt]
    constructor <;> linarith [hr_lt u, hr_lt v, hr_lt w, hr_lt z, hr_nn u, hr_nn v, hr_nn w, hr_nn z]
  have hwc_lt : ∀ x : Fin K₁ → Bool, onesTotal K₁ (extendWord K₁ x) = A₁ →
      (wordC K₁ (extendWord K₁ x) : ℤ) < (3 : ℤ) ^ A₁ * (2 : ℤ) ^ K₁ := fun x hx => by
    have h0 := wordC_lt_three_pow_mul_two_pow K₁ (extendWord K₁ x)
    rw [hx] at h0
    exact_mod_cast h0
  have hwc_nn : ∀ x : Fin K₁ → Bool, (0 : ℤ) ≤ wordC K₁ (extendWord K₁ x) :=
    fun _ => Int.natCast_nonneg _
  have hdwc_abs : |Δ_wc| < 2 * (3 : ℤ) ^ A₁ * (2 : ℤ) ^ K₁ := by
    dsimp [Δ_wc]
    rw [abs_lt]
    constructor <;> linarith [hwc_lt u hu, hwc_lt v hv, hwc_lt w hw, hwc_lt z hz,
      hwc_nn u, hwc_nn v, hwc_nn w, hwc_nn z]
  have h3_pos : (0 : ℤ) < (3 : ℤ) ^ A₁ := by positivity
  have htot_lt : |(3 : ℤ) ^ A₁ * Δ_r + Δ_wc| < (2 : ℤ) ^ (K₁ + K₂ + M) := by
    have h1 : |(3 : ℤ) ^ A₁ * Δ_r + Δ_wc| ≤ (3 : ℤ) ^ A₁ * |Δ_r| + |Δ_wc| := by
      calc |(3 : ℤ) ^ A₁ * Δ_r + Δ_wc|
          ≤ |(3 : ℤ) ^ A₁ * Δ_r| + |Δ_wc| := abs_add_le _ _
        _ = (3 : ℤ) ^ A₁ * |Δ_r| + |Δ_wc| := by rw [abs_mul, abs_of_pos h3_pos]
    have h2 : (3 : ℤ) ^ A₁ * |Δ_r| < (3 : ℤ) ^ A₁ * (2 * (2 : ℤ) ^ (K₁ + K₂)) :=
      Int.mul_lt_mul_of_pos_left hdr_abs h3_pos
    have hmodZ : 2 * (3 : ℤ) ^ A₁ * ((2 : ℤ) ^ (K₁ + K₂) + (2 : ℤ) ^ K₁) ≤ (2 : ℤ) ^ (K₁ + K₂ + M) := by
      exact_mod_cast hmod
    linarith
  have heq0 : (3 : ℤ) ^ A₁ * Δ_r + Δ_wc = 0 := by
    rcases hdvd_lin with ⟨k_tot, hk_tot⟩
    rw [hk_tot, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ (K₁ + K₂ + M))] at htot_lt
    have hmul1 : (2 : ℤ) ^ (K₁ + K₂ + M) * |k_tot| < (2 : ℤ) ^ (K₁ + K₂ + M) * 1 := by
      simpa only [mul_one] using htot_lt
    have hk0 : |k_tot| < 1 := lt_of_mul_lt_mul_left hmul1 (by positivity)
    have hk0_nn : 0 ≤ |k_tot| := abs_nonneg k_tot
    have hk_abs0 : |k_tot| = 0 := by omega
    have hk_eq0 : k_tot = 0 := abs_eq_zero.mp hk_abs0
    rw [hk_eq0, mul_zero] at hk_tot
    exact hk_tot
  have hdvd3 : (3 : ℤ) ^ A₁ ∣ Δ_wc := ⟨-Δ_r, by linarith⟩
  have hdr_small : |Δ_r| < 2 * (2 : ℤ) ^ K₁ := by
    have heq_neg : Δ_wc = -((3 : ℤ) ^ A₁ * Δ_r) := by linarith
    have habs_eq : |Δ_wc| = (3 : ℤ) ^ A₁ * |Δ_r| := by
      rw [heq_neg, abs_neg, abs_mul, abs_of_pos h3_pos]
    rw [habs_eq] at hdwc_abs
    nlinarith
  exact ⟨heq0, hdvd3, hdr_small⟩

/-- **Exact Converse Congruence (`0` Premises, `#497`):**
Whenever `(3 : ℤ)^{A₁} ∣ Δ_wordC` and `1 ≤ K₂`, `q₁(u) + q₁(v) - q₁(w) - q₁(z)` in `ZMod (2^M)`
must belong to `{-2, -1, 0, 1, 2}`. -/
theorem wordC_mod_three_pow_implies_near_q1_collision (K₁ K₂ M A₁ : ℕ) (hK2 : 1 ≤ K₂)
    (u v w z : Fin K₁ → Bool)
    (hu : onesTotal K₁ (extendWord K₁ u) = A₁) (hv : onesTotal K₁ (extendWord K₁ v) = A₁)
    (hw : onesTotal K₁ (extendWord K₁ w) = A₁) (hz : onesTotal K₁ (extendWord K₁ z) = A₁)
    (hdvd : (3 : ℤ) ^ A₁ ∣ ((wordC K₁ (extendWord K₁ u) : ℤ) + wordC K₁ (extendWord K₁ v) -
      wordC K₁ (extendWord K₁ w) - wordC K₁ (extendWord K₁ z))) :
    ∃ c : ℤ, -2 ≤ c ∧ c ≤ 2 ∧
      cutPrefixCell K₁ K₂ M A₁ u + cutPrefixCell K₁ K₂ M A₁ v -
        cutPrefixCell K₁ K₂ M A₁ w - cutPrefixCell K₁ K₂ M A₁ z = (c : ZMod (2 ^ M)) := by
  set L := fun x : Fin K₁ → Bool => zeroPadLiftVal K₁ (K₂ + M) A₁ (extendWord K₁ x)
  set q := fun x : Fin K₁ → Bool => L x / 2 ^ (K₁ + K₂)
  set r := fun x : Fin K₁ → Bool => L x % 2 ^ (K₁ + K₂)
  let Δ_q : ℤ := (q u : ℤ) + q v - q w - q z
  let Δ_r : ℤ := (r u : ℤ) + r v - r w - r z
  let Δ_wc : ℤ := (wordC K₁ (extendWord K₁ u) : ℤ) + wordC K₁ (extendWord K₁ v) -
    wordC K₁ (extendWord K₁ w) - wordC K₁ (extendWord K₁ z)
  rcases hdvd with ⟨t_wc, ht_wc⟩
  have hcomb_dvd := quad_lift_mod_eq K₁ K₂ M A₁ u v w z
  change ((2 : ℤ) ^ (K₁ + K₂ + M)) ∣
      ((3 : ℤ) ^ A₁ * ((2 : ℤ) ^ (K₁ + K₂) * Δ_q + Δ_r) + Δ_wc) at hcomb_dvd
  have hfac : (3 : ℤ) ^ A₁ * ((2 : ℤ) ^ (K₁ + K₂) * Δ_q + Δ_r) + Δ_wc =
      (3 : ℤ) ^ A₁ * ((2 : ℤ) ^ (K₁ + K₂) * Δ_q + Δ_r + t_wc) := by
    dsimp [Δ_wc]
    rw [ht_wc]; ring
  rw [hfac] at hcomb_dvd
  have hcop : IsCoprime ((2 : ℤ) ^ (K₁ + K₂ + M)) ((3 : ℤ) ^ A₁) := by
    exact_mod_cast (Nat.Coprime.pow (K₁ + K₂ + M) A₁ (by decide : Nat.Coprime 2 3)).isCoprime
  have hdvd_sum : ((2 : ℤ) ^ (K₁ + K₂ + M)) ∣ ((2 : ℤ) ^ (K₁ + K₂) * Δ_q + Δ_r + t_wc) :=
    hcop.dvd_of_dvd_mul_left hcomb_dvd
  rcases hdvd_sum with ⟨s, hs⟩
  have hwc_lt : ∀ x : Fin K₁ → Bool, onesTotal K₁ (extendWord K₁ x) = A₁ →
      (wordC K₁ (extendWord K₁ x) : ℤ) < (3 : ℤ) ^ A₁ * (2 : ℤ) ^ K₁ := fun x hx => by
    have h0 := wordC_lt_three_pow_mul_two_pow K₁ (extendWord K₁ x)
    rw [hx] at h0
    exact_mod_cast h0
  have hwc_nn : ∀ x : Fin K₁ → Bool, (0 : ℤ) ≤ wordC K₁ (extendWord K₁ x) :=
    fun _ => Int.natCast_nonneg _
  have h3_pos : (0 : ℤ) < (3 : ℤ) ^ A₁ := by positivity
  have hdwc_abs : |Δ_wc| < 2 * (3 : ℤ) ^ A₁ * (2 : ℤ) ^ K₁ := by
    dsimp [Δ_wc]; rw [abs_lt]
    constructor <;> linarith [hwc_lt u hu, hwc_lt v hv, hwc_lt w hw, hwc_lt z hz,
      hwc_nn u, hwc_nn v, hwc_nn w, hwc_nn z]
  have htwc_abs : |t_wc| < 2 * (2 : ℤ) ^ K₁ := by
    dsimp [Δ_wc] at hdwc_abs
    rw [ht_wc, abs_mul, abs_of_pos h3_pos] at hdwc_abs
    exact lt_of_mul_lt_mul_left (by linarith : (3 : ℤ) ^ A₁ * |t_wc| < (3 : ℤ) ^ A₁ * (2 * (2 : ℤ) ^ K₁)) h3_pos.le
  have h2_le : 2 * (2 : ℤ) ^ K₁ ≤ (2 : ℤ) ^ (K₁ + K₂) := by
    have hpow : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ K₂ := by exact_mod_cast Nat.pow_le_pow_right (by decide) hK2
    rw [pow_add]
    have h2K1_nn : (0 : ℤ) ≤ (2 : ℤ) ^ K₁ := by positivity
    nlinarith
  have htwc_bound : |t_wc| < (2 : ℤ) ^ (K₁ + K₂) := lt_of_lt_of_le htwc_abs h2_le
  have hr_lt : ∀ x : Fin K₁ → Bool, (r x : ℤ) < (2 : ℤ) ^ (K₁ + K₂) := fun x => by
    exact_mod_cast Nat.mod_lt (L x) (pow_pos (by decide) (K₁ + K₂))
  have hr_nn : ∀ x : Fin K₁ → Bool, (0 : ℤ) ≤ r x := fun _ => Int.natCast_nonneg _
  have hdr_abs : |Δ_r| < 2 * (2 : ℤ) ^ (K₁ + K₂) := by
    dsimp [Δ_r]; rw [abs_lt]
    constructor <;> linarith [hr_lt u, hr_lt v, hr_lt w, hr_lt z, hr_nn u, hr_nn v, hr_nn w, hr_nn z]
  have hsum_abs : |Δ_r + t_wc| < 3 * (2 : ℤ) ^ (K₁ + K₂) := by
    calc |Δ_r + t_wc| ≤ |Δ_r| + |t_wc| := abs_add_le _ _
      _ < 2 * (2 : ℤ) ^ (K₁ + K₂) + (2 : ℤ) ^ (K₁ + K₂) := add_lt_add hdr_abs htwc_bound
      _ = 3 * (2 : ℤ) ^ (K₁ + K₂) := by ring
  let c : ℤ := Δ_q - (2 : ℤ) ^ M * s
  have hc_mul : (2 : ℤ) ^ (K₁ + K₂) * c = -(Δ_r + t_wc) := by
    have hs' : (2 : ℤ) ^ (K₁ + K₂) * (2 : ℤ) ^ M * s = (2 : ℤ) ^ (K₁ + K₂ + M) * s := by
      rw [← pow_add]
    calc (2 : ℤ) ^ (K₁ + K₂) * c
        = (2 : ℤ) ^ (K₁ + K₂) * Δ_q - (2 : ℤ) ^ (K₁ + K₂) * (2 : ℤ) ^ M * s := by dsimp [c]; ring
      _ = (2 : ℤ) ^ (K₁ + K₂) * Δ_q - (2 : ℤ) ^ (K₁ + K₂ + M) * s := by rw [hs']
      _ = -(Δ_r + t_wc) := by linarith [hs]
  have hc_lt3 : |c| < 3 := by
    have h2pos : (0 : ℤ) < (2 : ℤ) ^ (K₁ + K₂) := by positivity
    have hab : (2 : ℤ) ^ (K₁ + K₂) * |c| = |Δ_r + t_wc| := by
      calc (2 : ℤ) ^ (K₁ + K₂) * |c|
          = |(2 : ℤ) ^ (K₁ + K₂) * c| := by rw [abs_mul, abs_of_pos h2pos]
        _ = |-(Δ_r + t_wc)| := by rw [hc_mul]
        _ = |Δ_r + t_wc| := abs_neg _
    rw [← hab] at hsum_abs
    nlinarith
  have hc_range : -2 ≤ c ∧ c ≤ 2 := by rw [abs_lt] at hc_lt3; omega
  refine ⟨c, hc_range.1, hc_range.2, ?_⟩
  have hcast : ((Δ_q : ℤ) : ZMod (2 ^ M)) = (c : ZMod (2 ^ M)) := by
    dsimp [c]
    push_cast
    have hzM : (2 : ZMod (2 ^ M)) ^ M = 0 := by
      calc (2 : ZMod (2 ^ M)) ^ M = ((2 ^ M : ℕ) : ZMod (2 ^ M)) := by push_cast; rfl
        _ = 0 := ZMod.natCast_self (2 ^ M)
    rw [hzM, zero_mul, sub_zero]
  have hq_cast : ∀ x : Fin K₁ → Bool, ((q x : ℕ) : ZMod (2 ^ M)) = cutPrefixCell K₁ K₂ M A₁ x :=
    fun _ => rfl
  dsimp [Δ_q] at hcast
  push_cast at hcast
  rw [hq_cast u, hq_cast v, hq_cast w, hq_cast z] at hcast
  calc cutPrefixCell K₁ K₂ M A₁ u + cutPrefixCell K₁ K₂ M A₁ v -
        cutPrefixCell K₁ K₂ M A₁ w - cutPrefixCell K₁ K₂ M A₁ z
      = (cutPrefixCell K₁ K₂ M A₁ u + cutPrefixCell K₁ K₂ M A₁ v -
          cutPrefixCell K₁ K₂ M A₁ w - cutPrefixCell K₁ K₂ M A₁ z) := rfl
    _ = (c : ZMod (2 ^ M)) := hcast

/-! ## 2. Sharp `DE-0161` `3^{-A₁}` Additive-Energy Floor (`0` Premises) -/

private lemma sum_shift_addGroupConv_sq_le {M : ℕ} (g : ZMod (2 ^ M) → ℝ) (c : ZMod (2 ^ M)) :
    ∑ x : ZMod (2 ^ M), g x * g (x - c) ≤ ∑ x : ZMod (2 ^ M), g x ^ 2 := by
  have hpt : ∀ x : ZMod (2 ^ M), g x * g (x - c) ≤ (g x ^ 2 + g (x - c) ^ 2) / 2 := fun x => by
    nlinarith [sq_nonneg (g x - g (x - c))]
  have hsum : ∑ x : ZMod (2 ^ M), g x * g (x - c) ≤
      ∑ x : ZMod (2 ^ M), (g x ^ 2 + g (x - c) ^ 2) / 2 := Finset.sum_le_sum fun x _ => hpt x
  have hshift : ∑ x : ZMod (2 ^ M), g (x - c) ^ 2 = ∑ x : ZMod (2 ^ M), g x ^ 2 := by
    refine Fintype.sum_equiv (Equiv.subRight c) _ _ (fun x => rfl)
  calc ∑ x : ZMod (2 ^ M), g x * g (x - c)
      ≤ ∑ x : ZMod (2 ^ M), (g x ^ 2 + g (x - c) ^ 2) / 2 := hsum
    _ = (∑ x : ZMod (2 ^ M), g x ^ 2 + ∑ x : ZMod (2 ^ M), g (x - c) ^ 2) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = ∑ x : ZMod (2 ^ M), g x ^ 2 := by rw [hshift]; ring

private lemma zmodAdditiveEnergy_cutPrefix_shift_eq (K₁ K₂ M A₁ : ℕ)
    (U₁ : Finset (Fin K₁ → Bool)) (hU1 : U₁.Nonempty) (c : ZMod (2 ^ M)) :
    let μ₁ := cutPrefixMeasure K₁ K₂ M A₁ U₁
    let g := addGroupConv μ₁ μ₁
    let Q := (U₁ ×ˢ U₁) ×ˢ (U₁ ×ˢ U₁)
    let f1 := fun x : Fin K₁ → Bool => cutPrefixCell K₁ K₂ M A₁ x
    ((Q.filter (fun q => f1 q.1.1 + f1 q.1.2 - f1 q.2.1 - f1 q.2.2 = c)).card : ℝ) /
        (U₁.card : ℝ) ^ 4 =
      ∑ x : ZMod (2 ^ M), g x * g (x - c) := by
  intro μ₁ g Q f1
  have hpair : ∀ s : ZMod (2 ^ M),
      g s = ∑ x : ZMod (2 ^ M), μ₁ x * μ₁ (s - x) := fun s => rfl
  have hbucket_pair : ∀ s : ZMod (2 ^ M),
      g s * (U₁.card : ℝ) ^ 2 =
        (((U₁ ×ˢ U₁).filter (fun p => f1 p.1 + f1 p.2 = s)).card : ℝ) := by
    intro s
    have hcnt : ((U₁ ×ˢ U₁).filter (fun p => f1 p.1 + f1 p.2 = s)).card =
        ∑ y : ZMod (2 ^ M), (U₁.filter (fun u => f1 u = y)).card *
          (U₁.filter (fun v => f1 v = s - y)).card := by
      have hpart : (U₁ ×ˢ U₁).filter (fun p => f1 p.1 + f1 p.2 = s) =
          (Finset.univ : Finset (ZMod (2 ^ M))).biUnion (fun y =>
            U₁.filter (fun u => f1 u = y) ×ˢ U₁.filter (fun v => f1 v = s - y)) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · intro hp; exact ⟨f1 p.1, ⟨hp.1.1, rfl⟩, ⟨hp.1.2, by rw [← hp.2]; ring⟩⟩
        · rintro ⟨y, ⟨hp1, hy1⟩, ⟨hp2, hy2⟩⟩; exact ⟨⟨hp1, hp2⟩, by rw [hy1, hy2]; ring⟩
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun y _ => Finset.card_product _ _
      · intro y₁ _ y₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p hp1 hp2
        rw [Finset.mem_product, Finset.mem_filter] at hp1 hp2
        exact hne (hp1.1.2.symm.trans hp2.1.2)
    have hcntR : (((U₁ ×ˢ U₁).filter (fun p => f1 p.1 + f1 p.2 = s)).card : ℝ) =
        ∑ y : ZMod (2 ^ M), ((U₁.filter (fun u => f1 u = y)).card : ℝ) *
          ((U₁.filter (fun v => f1 v = s - y)).card : ℝ) := by exact_mod_cast hcnt
    rw [hcntR]
    dsimp [g, μ₁, addGroupConv, cutPrefixMeasure, f1]
    simp only [hU1, ↓reduceIte]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hU_ne : (U₁.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hU1.card_pos).ne'
    field_simp [hU_ne]
  have hQ_part : Q.filter (fun q => f1 q.1.1 + f1 q.1.2 - f1 q.2.1 - f1 q.2.2 = c) =
      (Finset.univ : Finset (ZMod (2 ^ M))).biUnion (fun x =>
        ((U₁ ×ˢ U₁).filter (fun p => f1 p.1 + f1 p.2 = x)) ×ˢ
        ((U₁ ×ˢ U₁).filter (fun p => f1 p.1 + f1 p.2 = x - c))) := by
    ext q
    simp only [Q, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hq
      refine ⟨f1 q.1.1 + f1 q.1.2, ⟨hq.1.1, rfl⟩, ⟨hq.1.2, ?_⟩⟩
      rw [← hq.2]; ring
    · rintro ⟨x, ⟨hp1, hx1⟩, ⟨hp2, hx2⟩⟩
      refine ⟨⟨hp1, hp2⟩, ?_⟩
      calc f1 q.1.1 + f1 q.1.2 - f1 q.2.1 - f1 q.2.2
          = (f1 q.1.1 + f1 q.1.2) - (f1 q.2.1 + f1 q.2.2) := by ring
        _ = x - (x - c) := by rw [hx1, hx2]
        _ = c := by ring
  have hQ_card : ((Q.filter (fun q => f1 q.1.1 + f1 q.1.2 - f1 q.2.1 - f1 q.2.2 = c)).card : ℝ) =
      ∑ x : ZMod (2 ^ M),
        (((U₁ ×ˢ U₁).filter (fun p => f1 p.1 + f1 p.2 = x)).card : ℝ) *
        (((U₁ ×ˢ U₁).filter (fun p => f1 p.1 + f1 p.2 = x - c)).card : ℝ) := by
    have hdisj : ((Finset.univ : Finset (ZMod (2 ^ M))) : Set (ZMod (2 ^ M))).PairwiseDisjoint (fun x =>
        ((U₁ ×ˢ U₁).filter (fun p => f1 p.1 + f1 p.2 = x)) ×ˢ
        ((U₁ ×ˢ U₁).filter (fun p => f1 p.1 + f1 p.2 = x - c))) := by
      intro x₁ _ x₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro q hq1 hq2
      rw [Finset.mem_product, Finset.mem_filter] at hq1 hq2
      exact hne (hq1.1.2.symm.trans hq2.1.2)
    have hNat : (Q.filter (fun q => f1 q.1.1 + f1 q.1.2 - f1 q.2.1 - f1 q.2.2 = c)).card =
        ∑ x : ZMod (2 ^ M),
          ((U₁ ×ˢ U₁).filter (fun p => f1 p.1 + f1 p.2 = x)).card *
          ((U₁ ×ˢ U₁).filter (fun p => f1 p.1 + f1 p.2 = x - c)).card := by
      rw [hQ_part, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun x _ => Finset.card_product _ _
    exact_mod_cast hNat
  rw [hQ_card]
  have hU1_pos : (0 : ℝ) < (U₁.card : ℝ) := Nat.cast_pos.mpr hU1.card_pos
  have hU4_pos : (0 : ℝ) < (U₁.card : ℝ) ^ 4 := by positivity
  rw [div_eq_iff hU4_pos.ne']
  calc ∑ x : ZMod (2 ^ M),
        (((U₁ ×ˢ U₁).filter (fun p => f1 p.1 + f1 p.2 = x)).card : ℝ) *
        (((U₁ ×ˢ U₁).filter (fun p => f1 p.1 + f1 p.2 = x - c)).card : ℝ)
      = ∑ x : ZMod (2 ^ M), (g x * (U₁.card : ℝ) ^ 2) * (g (x - c) * (U₁.card : ℝ) ^ 2) := by
          refine Finset.sum_congr rfl fun x _ => by rw [← hbucket_pair x, ← hbucket_pair (x - c)]
    _ = (∑ x : ZMod (2 ^ M), g x * g (x - c)) * (U₁.card : ℝ) ^ 4 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => by ring

/-- **Sharp `DE-0161` `3^{-A₁}` Additive-Energy Floor (`0` Premises, `#497`):**
For every `1 ≤ K₂`, `1 ≤ M`, and nonempty slice `U₁` of `K₁`-bit words with `onesTotal K₁ = A₁`,
the prefix cell measure `μ₁ = cutPrefixMeasure K₁ K₂ M A₁ U₁` obeys `1 / (5 * 3^{A₁}) ≤ E_+(μ₁)`. -/
theorem de0161_symmetric_prefix_additive_energy_floor (K₁ K₂ M A₁ : ℕ) (hK2 : 1 ≤ K₂) (_hM : 1 ≤ M)
    (U₁ : Finset (Fin K₁ → Bool)) (hU1 : U₁.Nonempty)
    (hA1 : ∀ x ∈ U₁, onesTotal K₁ (extendWord K₁ x) = A₁) :
    1 / (5 * (3 : ℝ) ^ A₁) ≤ zmodAdditiveEnergy (cutPrefixMeasure K₁ K₂ M A₁ U₁) := by
  let μ₁ := cutPrefixMeasure K₁ K₂ M A₁ U₁
  let wcZ : (Fin K₁ → Bool) → ZMod (3 ^ A₁) := fun x => (wordC K₁ (extendWord K₁ x) : ZMod (3 ^ A₁))
  let cnt : ZMod (3 ^ A₁) → ℝ := fun r =>
    (((U₁ ×ˢ U₁).filter (fun p => wcZ p.1 + wcZ p.2 = r)).card : ℝ)
  have hsum_cnt : ∑ r : ZMod (3 ^ A₁), cnt r = (U₁.card : ℝ) ^ 2 := by
    have hpart : U₁ ×ˢ U₁ = (Finset.univ : Finset (ZMod (3 ^ A₁))).biUnion (fun r =>
        (U₁ ×ˢ U₁).filter (fun p => wcZ p.1 + wcZ p.2 = r)) := by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun hp => ⟨wcZ p.1 + wcZ p.2, hp, rfl⟩, fun ⟨_, hp, _⟩ => hp⟩
    have hdisj : ((Finset.univ : Finset (ZMod (3 ^ A₁))) : Set (ZMod (3 ^ A₁))).PairwiseDisjoint (fun r =>
        (U₁ ×ˢ U₁).filter (fun p => wcZ p.1 + wcZ p.2 = r)) := by
      intro r₁ _ r₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_filter] at hp1 hp2
      exact hne (hp1.2.symm.trans hp2.2)
    have hNat : (U₁.card * U₁.card : ℕ) =
        ∑ r : ZMod (3 ^ A₁), ((U₁ ×ˢ U₁).filter (fun p => wcZ p.1 + wcZ p.2 = r)).card := by
      calc (U₁.card * U₁.card : ℕ) = (U₁ ×ˢ U₁).card := (Finset.card_product _ _).symm
        _ = ((Finset.univ : Finset (ZMod (3 ^ A₁))).biUnion (fun r =>
              (U₁ ×ˢ U₁).filter (fun p => wcZ p.1 + wcZ p.2 = r))).card := by rw [← hpart]
        _ = _ := Finset.card_biUnion hdisj
    have hR : (U₁.card : ℝ) ^ 2 = ∑ r : ZMod (3 ^ A₁), cnt r := by
      have h0 : ((U₁.card * U₁.card : ℕ) : ℝ) = ∑ r : ZMod (3 ^ A₁), cnt r := by
        dsimp [cnt]; exact_mod_cast hNat
      calc (U₁.card : ℝ) ^ 2 = ((U₁.card * U₁.card : ℕ) : ℝ) := by push_cast; ring
        _ = ∑ r : ZMod (3 ^ A₁), cnt r := h0
    exact hR.symm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod (3 ^ A₁)))
    (fun _ => (1 : ℝ)) cnt
  have h1 : (∑ r : ZMod (3 ^ A₁), (1 : ℝ) * cnt r) = (U₁.card : ℝ) ^ 2 := by
    simpa [one_mul] using hsum_cnt
  have hcard3 : (Finset.univ : Finset (ZMod (3 ^ A₁))).card = 3 ^ A₁ := ZMod.card (3 ^ A₁)
  have h2 : (∑ _r : ZMod (3 ^ A₁), (1 : ℝ) ^ 2) = (3 : ℝ) ^ A₁ := by
    simp [hcard3]
  rw [h1, h2] at hcs
  let Q := (U₁ ×ˢ U₁) ×ˢ (U₁ ×ˢ U₁)
  let Q_mod3 := Q.filter (fun q =>
    (3 : ℤ) ^ A₁ ∣ ((wordC K₁ (extendWord K₁ q.1.1) : ℤ) + wordC K₁ (extendWord K₁ q.1.2) -
      wordC K₁ (extendWord K₁ q.2.1) - wordC K₁ (extendWord K₁ q.2.2)))
  have hsum_sq_eq : ∑ r : ZMod (3 ^ A₁), cnt r ^ 2 = (Q_mod3.card : ℝ) := by
    have hpart : Q_mod3 = (Finset.univ : Finset (ZMod (3 ^ A₁))).biUnion (fun r =>
        ((U₁ ×ˢ U₁).filter (fun p => wcZ p.1 + wcZ p.2 = r)) ×ˢ
        ((U₁ ×ˢ U₁).filter (fun p => wcZ p.1 + wcZ p.2 = r))) := by
      ext q
      simp only [Q_mod3, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hq, hdvd⟩
        refine ⟨wcZ q.1.1 + wcZ q.1.2, ⟨hq.1, rfl⟩, ⟨hq.2, ?_⟩⟩
        have hz : (((wordC K₁ (extendWord K₁ q.1.1) : ℤ) + wordC K₁ (extendWord K₁ q.1.2) -
            wordC K₁ (extendWord K₁ q.2.1) - wordC K₁ (extendWord K₁ q.2.2) : ℤ) : ZMod (3 ^ A₁)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ A₁)).mpr hdvd
        dsimp [wcZ]
        push_cast at hz
        linear_combination -hz
      · rintro ⟨r, ⟨hp1, hr1⟩, ⟨hp2, hr2⟩⟩
        refine ⟨⟨hp1, hp2⟩, ?_⟩
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ A₁)).mp ?_
        push_cast
        have h1' : (wordC K₁ (extendWord K₁ q.1.1) : ZMod (3 ^ A₁)) +
            (wordC K₁ (extendWord K₁ q.1.2) : ZMod (3 ^ A₁)) = r := hr1
        have h2' : (wordC K₁ (extendWord K₁ q.2.1) : ZMod (3 ^ A₁)) +
            (wordC K₁ (extendWord K₁ q.2.2) : ZMod (3 ^ A₁)) = r := hr2
        linear_combination h1' - h2'
    have hdisj : ((Finset.univ : Finset (ZMod (3 ^ A₁))) : Set (ZMod (3 ^ A₁))).PairwiseDisjoint (fun r =>
        ((U₁ ×ˢ U₁).filter (fun p => wcZ p.1 + wcZ p.2 = r)) ×ˢ
        ((U₁ ×ˢ U₁).filter (fun p => wcZ p.1 + wcZ p.2 = r))) := by
      intro r₁ _ r₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro q hq1 hq2
      rw [Finset.mem_product, Finset.mem_filter] at hq1 hq2
      exact hne (hq1.1.2.symm.trans hq2.1.2)
    have hNat : Q_mod3.card = ∑ r : ZMod (3 ^ A₁),
        ((U₁ ×ˢ U₁).filter (fun p => wcZ p.1 + wcZ p.2 = r)).card *
        ((U₁ ×ˢ U₁).filter (fun p => wcZ p.1 + wcZ p.2 = r)).card := by
      rw [hpart, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun r _ => Finset.card_product _ _
    have hR : (Q_mod3.card : ℝ) = ∑ r : ZMod (3 ^ A₁), cnt r ^ 2 := by
      have h0 : (Q_mod3.card : ℝ) = ∑ r : ZMod (3 ^ A₁), cnt r * cnt r := by
        dsimp [cnt]; exact_mod_cast hNat
      rw [h0]
      refine Finset.sum_congr rfl fun r _ => by ring
    exact hR.symm
  let C_set : Finset ℤ := ({-2, -1, 0, 1, 2} : Finset ℤ)
  let f1 := fun x : Fin K₁ → Bool => cutPrefixCell K₁ K₂ M A₁ x
  have hQ_sub : Q_mod3 ⊆ C_set.biUnion (fun c =>
      Q.filter (fun q => f1 q.1.1 + f1 q.1.2 - f1 q.2.1 - f1 q.2.2 = (c : ZMod (2 ^ M)))) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq_mem, hdvd⟩
    rcases Finset.mem_product.mp hq_mem with ⟨hp1, hp2⟩
    rcases Finset.mem_product.mp hp1 with ⟨hu, hv⟩
    rcases Finset.mem_product.mp hp2 with ⟨hw, hz⟩
    obtain ⟨c, hc_lo, hc_hi, hceq⟩ := wordC_mod_three_pow_implies_near_q1_collision K₁ K₂ M A₁ hK2
      q.1.1 q.1.2 q.2.1 q.2.2 (hA1 _ hu) (hA1 _ hv) (hA1 _ hw) (hA1 _ hz) hdvd
    have hc_mem : c ∈ C_set := by
      simp only [C_set, Finset.mem_insert, Finset.mem_singleton]
      omega
    exact Finset.mem_biUnion.mpr ⟨c, hc_mem, Finset.mem_filter.mpr ⟨hq_mem, hceq⟩⟩
  have hQ_card_le : (Q_mod3.card : ℝ) ≤ ∑ c ∈ C_set,
      ((Q.filter (fun q => f1 q.1.1 + f1 q.1.2 - f1 q.2.1 - f1 q.2.2 = (c : ZMod (2 ^ M)))).card : ℝ) := by
    have hNat : Q_mod3.card ≤ ∑ c ∈ C_set,
        (Q.filter (fun q => f1 q.1.1 + f1 q.1.2 - f1 q.2.1 - f1 q.2.2 = (c : ZMod (2 ^ M)))).card :=
      (Finset.card_le_card hQ_sub).trans Finset.card_biUnion_le
    exact_mod_cast hNat
  have hU1_pos : (0 : ℝ) < (U₁.card : ℝ) := Nat.cast_pos.mpr hU1.card_pos
  have hU4_pos : (0 : ℝ) < (U₁.card : ℝ) ^ 4 := by positivity
  have h4_le : (U₁.card : ℝ) ^ 4 / (3 : ℝ) ^ A₁ ≤ (Q_mod3.card : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ A₁)]
    have hcs' : ((U₁.card : ℝ) ^ 2) ^ 2 ≤ (3 : ℝ) ^ A₁ * (Q_mod3.card : ℝ) := by
      simpa only [← hsum_sq_eq] using hcs
    linarith [show ((U₁.card : ℝ) ^ 2) ^ 2 = (U₁.card : ℝ) ^ 4 by ring]
  have hdiv_le : (1 : ℝ) / (3 : ℝ) ^ A₁ ≤ ∑ c ∈ C_set,
      ((Q.filter (fun q => f1 q.1.1 + f1 q.1.2 - f1 q.2.1 - f1 q.2.2 = (c : ZMod (2 ^ M)))).card : ℝ) /
        (U₁.card : ℝ) ^ 4 := by
    calc (1 : ℝ) / (3 : ℝ) ^ A₁
        = ((U₁.card : ℝ) ^ 4 / (3 : ℝ) ^ A₁) / (U₁.card : ℝ) ^ 4 := by field_simp [hU4_pos.ne']
      _ ≤ (Q_mod3.card : ℝ) / (U₁.card : ℝ) ^ 4 := div_le_div_of_nonneg_right h4_le hU4_pos.le
      _ ≤ (∑ c ∈ C_set, ((Q.filter (fun q =>
            f1 q.1.1 + f1 q.1.2 - f1 q.2.1 - f1 q.2.2 = (c : ZMod (2 ^ M)))).card : ℝ)) /
            (U₁.card : ℝ) ^ 4 := div_le_div_of_nonneg_right hQ_card_le hU4_pos.le
      _ = _ := Finset.sum_div _ _ _
  have hshift_sum : ∑ c ∈ C_set,
      ((Q.filter (fun q => f1 q.1.1 + f1 q.1.2 - f1 q.2.1 - f1 q.2.2 = (c : ZMod (2 ^ M)))).card : ℝ) /
        (U₁.card : ℝ) ^ 4 ≤ 5 * zmodAdditiveEnergy μ₁ := by
    have hterm : ∀ c ∈ C_set,
        ((Q.filter (fun q => f1 q.1.1 + f1 q.1.2 - f1 q.2.1 - f1 q.2.2 = (c : ZMod (2 ^ M)))).card : ℝ) /
          (U₁.card : ℝ) ^ 4 ≤ zmodAdditiveEnergy μ₁ := fun c _ => by
      rw [zmodAdditiveEnergy_cutPrefix_shift_eq K₁ K₂ M A₁ U₁ hU1 (c : ZMod (2 ^ M))]
      exact sum_shift_addGroupConv_sq_le (addGroupConv μ₁ μ₁) (c : ZMod (2 ^ M))
    have h5 := Finset.sum_le_sum hterm
    have hC_card : C_set.card = 5 := by decide
    simpa [Finset.sum_const, hC_card, nsmul_eq_mul] using h5
  have hcomb : (1 : ℝ) / (3 : ℝ) ^ A₁ ≤ 5 * zmodAdditiveEnergy μ₁ := hdiv_le.trans hshift_sum
  have hrew : (1 : ℝ) / (5 * (3 : ℝ) ^ A₁) = ((1 : ℝ) / (3 : ℝ) ^ A₁) / 5 := by ring
  rw [hrew]
  linarith

/-- **Principal Declaration `#497` (`Track 72A`: Exact Integer Collision Lift, Converse `mod 3^{A₁}`
Near-Collision Congruence, & Sharp `DE-0161` `3^{-A₁}` Additive-Energy Floor):** -/
theorem w113_exact_integer_lift_and_de0161_prefix_additive_energy_barrier :
    (∀ (K₁ K₂ M A₁ : ℕ), 2 * 3 ^ A₁ * (2 ^ (K₁ + K₂) + 2 ^ K₁) ≤ 2 ^ (K₁ + K₂ + M) →
      ∀ (u v w z : Fin K₁ → Bool),
        onesTotal K₁ (extendWord K₁ u) = A₁ → onesTotal K₁ (extendWord K₁ v) = A₁ →
        onesTotal K₁ (extendWord K₁ w) = A₁ → onesTotal K₁ (extendWord K₁ z) = A₁ →
        cutPrefixCell K₁ K₂ M A₁ u + cutPrefixCell K₁ K₂ M A₁ v =
          cutPrefixCell K₁ K₂ M A₁ w + cutPrefixCell K₁ K₂ M A₁ z →
        let r := fun x : Fin K₁ → Bool => zeroPadLiftVal K₁ (K₂ + M) A₁ (extendWord K₁ x) % 2 ^ (K₁ + K₂)
        let Δ_r : ℤ := (r u : ℤ) + r v - r w - r z
        let Δ_wc : ℤ := (wordC K₁ (extendWord K₁ u) : ℤ) + wordC K₁ (extendWord K₁ v) -
          wordC K₁ (extendWord K₁ w) - wordC K₁ (extendWord K₁ z)
        (3 : ℤ) ^ A₁ * Δ_r + Δ_wc = 0 ∧ (3 : ℤ) ^ A₁ ∣ Δ_wc ∧ |Δ_r| < 2 * (2 : ℤ) ^ K₁) ∧
    (∀ (K₁ K₂ M A₁ : ℕ), 1 ≤ K₂ → ∀ (u v w z : Fin K₁ → Bool),
        onesTotal K₁ (extendWord K₁ u) = A₁ → onesTotal K₁ (extendWord K₁ v) = A₁ →
        onesTotal K₁ (extendWord K₁ w) = A₁ → onesTotal K₁ (extendWord K₁ z) = A₁ →
        (3 : ℤ) ^ A₁ ∣ ((wordC K₁ (extendWord K₁ u) : ℤ) + wordC K₁ (extendWord K₁ v) -
          wordC K₁ (extendWord K₁ w) - wordC K₁ (extendWord K₁ z)) →
        ∃ c : ℤ, -2 ≤ c ∧ c ≤ 2 ∧
          cutPrefixCell K₁ K₂ M A₁ u + cutPrefixCell K₁ K₂ M A₁ v -
            cutPrefixCell K₁ K₂ M A₁ w - cutPrefixCell K₁ K₂ M A₁ z = (c : ZMod (2 ^ M))) ∧
    (∀ (K₁ K₂ M A₁ : ℕ), 1 ≤ K₂ → 1 ≤ M → ∀ (U₁ : Finset (Fin K₁ → Bool)), U₁.Nonempty →
        (∀ x ∈ U₁, onesTotal K₁ (extendWord K₁ x) = A₁) →
        1 / (5 * (3 : ℝ) ^ A₁) ≤ zmodAdditiveEnergy (cutPrefixMeasure K₁ K₂ M A₁ U₁)) := by
  refine ⟨cutPrefixCell_additive_collision_exact_int_lift, ?_, ?_⟩
  · intro K₁ K₂ M A₁ hK2 u v w z hu hv hw hz hdvd
    exact wordC_mod_three_pow_implies_near_q1_collision K₁ K₂ M A₁ hK2 u v w z hu hv hw hz hdvd
  · intro K₁ K₂ M A₁ hK2 hM U₁ hU1 hA1
    exact de0161_symmetric_prefix_additive_energy_floor K₁ K₂ M A₁ hK2 hM U₁ hU1 hA1

end CollatzAnalytic.W113ExactIntegerLiftAndDE0161PrefixAdditiveEnergyBarrierCore

-- APAF Bioinformatics | W113ExactIntegerLiftAndDE0161PrefixAdditiveEnergyBarrierCore.lean | Approved | 2026-12-16
