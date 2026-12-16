/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.W113ThreeAdicBohrBallCollisionReductionAnd135ExpulsionCore

/-!
# `3`-Adic Bohr-Ball Prefix Peeling, Coset Separation, & `DE-0165` Barrier (`Track 77B`, `#518`)

Establishes the self-similar prefix-peeling recursion for physical `3`-adic Bohr-ball energy
`bohrBallEnergy` together with its exact `DE-0165` saturation threshold:

1. **Coset Separation Uniqueness (`0` Premises):**
   `bohr_ball_coset_separation_uniqueness`: whenever `2 * T < 3^{A₂}`, any coset line
   `3^{A₂} * δ₁ + Δ₂` enters `zmodLeeDist (3^{A₁ + A₂}) ≤ T` for at most one `δ₁ : ZMod (3^{A₁})`,
   and only when `zmodLeeDist (3^{A₂}) (Δ₂ mod 3^{A₂}) ≤ T`.
2. **Prefix-Peeling Self-Similar Recursion (`0` Premises):**
   `w113_bohr_ball_prefix_peeling_self_similar_cap`: for every `U ⊆ wordCProductSet U₁ U₂` with
   `U₁ ⊆ w113TubeStrip a_base W_strip K₁ A₁` (`W_strip < 2`, `1 ≤ A₁`) and `2 * T < 3^{A₂}`,
   `bohrBallEnergy (K₁ + K₂) (A₁ + A₂) T s_inv U ≤ 3 * A₁ * |U₁| * bohrBallEnergy K₂ A₂ T s_inv₂ U₂`
   (and hence `≤ 6 * A₁ * |U₁| * bohrBallEnergy K₂ A₂ T s_inv₂ U₂`).
3. **Certified `DE-0165` Prefix-Peeling Saturation Barrier (`0` Premises):**
   `de0165_prefix_peeling_saturation_barrier`: proves that `4 * 3^{A₁} ≥ 2^M` implies
   `3^{A₂} ≤ 2 * T + 1` and `2 * 3^{A₁} ≥ 2^M` implies `3^{A₂} ≤ T`, collapsing the peeled suffix
   Bohr ball to `bohrBallEnergy K₂ A₂ T s_inv₂ U₂ = |U₂|²`.
-/

namespace CollatzAnalytic.W113ThreeAdicBohrBallPrefixPeelingAndSelfSimilarRecursionCore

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
open CollatzAnalytic.TwoBlockTwistedCarryConvolutionAndYoungBarrierCore
open CollatzAnalytic.W113ThreeAdicWordCInjectivityAndDiagonalL2CapCore
open CollatzAnalytic.W113ThreeAdicWordCTowerSubmultiplicativityCore
open CollatzAnalytic.W113ThreeAdicFejerLeeDecayAndHighValuationTailCore
open CollatzAnalytic.W113ThreeAdicExactProductFactorisationAndCosetFibreBase
open CollatzAnalytic.W113ThreeAdicExactProductFactorisationAndCosetFibreCore
open CollatzAnalytic.W113ThreeAdicBohrBallCollisionReductionAnd135ExpulsionCore

/-! ## 1. Coset Separation Uniqueness (`0` Premises) -/

/-- **Coset Separation Uniqueness (`0` Premises, `#518`):**
Whenever `2 * T < 3^{A₂}`, `3^{A₂} * δ₁ + Δ₂` has Lee distance `≤ T` modulo `3^{A₁ + A₂}` for at
most one `δ₁ : ZMod (3^{A₁})`, and only if `Δ₂ mod 3^{A₂}` has Lee distance `≤ T` mod `3^{A₂}`. -/
theorem bohr_ball_coset_separation_uniqueness (A₁ A₂ T : ℕ) (h2T : 2 * T < 3 ^ A₂)
    (Δ₂ : ZMod (3 ^ (A₁ + A₂))) :
    (∀ δ₁ δ₁' : ZMod (3 ^ A₁),
      zmodLeeDist (3 ^ (A₁ + A₂))
        (((3 ^ A₂ : ℕ) : ZMod (3 ^ (A₁ + A₂))) * ((δ₁.val : ℕ) : ZMod (3 ^ (A₁ + A₂))) + Δ₂) ≤ T →
      zmodLeeDist (3 ^ (A₁ + A₂))
        (((3 ^ A₂ : ℕ) : ZMod (3 ^ (A₁ + A₂))) * ((δ₁'.val : ℕ) : ZMod (3 ^ (A₁ + A₂))) + Δ₂) ≤ T →
      δ₁ = δ₁') ∧
    (∀ δ₁ : ZMod (3 ^ A₁),
      zmodLeeDist (3 ^ (A₁ + A₂))
        (((3 ^ A₂ : ℕ) : ZMod (3 ^ (A₁ + A₂))) * ((δ₁.val : ℕ) : ZMod (3 ^ (A₁ + A₂))) + Δ₂) ≤ T →
      zmodLeeDist (3 ^ A₂)
        (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_add_left A₂ A₁)) (ZMod (3 ^ A₂)) Δ₂) ≤ T) := by
  have hdvd : 3 ^ A₂ ∣ 3 ^ (A₁ + A₂) := Nat.pow_dvd_pow 3 (Nat.le_add_left A₂ A₁)
  constructor
  · intro δ₁ δ₁' hle hle'
    rcases (zmodLeeDist_le_iff_exists_int (3 ^ (A₁ + A₂)) T _).mp hle with ⟨t, ht, htz⟩
    rcases (zmodLeeDist_le_iff_exists_int (3 ^ (A₁ + A₂)) T _).mp hle' with ⟨t', ht', htz'⟩
    have hpow_Z : ((3 ^ (A₁ + A₂) : ℕ) : ℤ) = (3 : ℤ) ^ A₂ * (3 : ℤ) ^ A₁ := by
      push_cast; rw [pow_add, mul_comm]
    have hsub_z : (((3 : ℤ) ^ A₂ * ((δ₁.val : ℤ) - (δ₁'.val : ℤ)) : ℤ) : ZMod (3 ^ (A₁ + A₂))) =
        ((t - t' : ℤ) : ZMod (3 ^ (A₁ + A₂))) := by
      have hdiff : ((3 ^ A₂ : ℕ) : ZMod (3 ^ (A₁ + A₂))) * ((δ₁.val : ℕ) : ZMod (3 ^ (A₁ + A₂))) -
          ((3 ^ A₂ : ℕ) : ZMod (3 ^ (A₁ + A₂))) * ((δ₁'.val : ℕ) : ZMod (3 ^ (A₁ + A₂))) =
          (t : ZMod (3 ^ (A₁ + A₂))) - (t' : ZMod (3 ^ (A₁ + A₂))) := by
        linear_combination htz' - htz
      push_cast
      simpa [ZMod.natCast_zmod_val, mul_sub] using hdiff
    have hdvd_nat : ((3 ^ (A₁ + A₂) : ℕ) : ℤ) ∣
        (3 : ℤ) ^ A₂ * ((δ₁.val : ℤ) - (δ₁'.val : ℤ)) - (t - t') := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ (A₁ + A₂))).mp ?_
      rw [Int.cast_sub]
      exact sub_eq_zero.mpr hsub_z
    have hdvd_tot : (3 : ℤ) ^ A₂ * (3 : ℤ) ^ A₁ ∣
        (3 : ℤ) ^ A₂ * ((δ₁.val : ℤ) - (δ₁'.val : ℤ)) - (t - t') := by
      rwa [← hpow_Z]
    have hdvd_t : (3 : ℤ) ^ A₂ ∣ t - t' := by
      rcases hdvd_tot with ⟨q, hq⟩
      refine ⟨(δ₁.val : ℤ) - (δ₁'.val : ℤ) - (3 : ℤ) ^ A₁ * q, ?_⟩
      linarith
    have htt_na : (t - t').natAbs < 3 ^ A₂ := by
      have ha := abs_le.mp ht
      have ha' := abs_le.mp ht'
      omega
    have htt0 : t - t' = 0 := by
      have hna_dvd : 3 ^ A₂ ∣ (t - t').natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr hdvd_t
        simpa [Int.natAbs_pow] using this
      have hna0 : (t - t').natAbs = 0 := by
        by_contra hnz
        have hle_d := Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hna_dvd
        omega
      exact Int.natAbs_eq_zero.mp hna0
    rw [htt0, sub_zero] at hdvd_tot
    have h3A2_pos : (0 : ℤ) < (3 : ℤ) ^ A₂ := by positivity
    have hdvd_diff : ((3 ^ A₁ : ℕ) : ℤ) ∣ (δ₁.val : ℤ) - (δ₁'.val : ℤ) := by
      rcases hdvd_tot with ⟨q, hq⟩
      have hpowA1 : ((3 ^ A₁ : ℕ) : ℤ) = (3 : ℤ) ^ A₁ := by push_cast; rfl
      rw [hpowA1]
      exact ⟨q, by nlinarith⟩
    have hcast_eq : (((δ₁.val : ℤ) - (δ₁'.val : ℤ) : ℤ) : ZMod (3 ^ A₁)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ A₁)).mpr hdvd_diff
    have hv_eq : (δ₁.val : ZMod (3 ^ A₁)) = (δ₁'.val : ZMod (3 ^ A₁)) := by
      refine sub_eq_zero.mp ?_
      push_cast at hcast_eq ⊢
      exact hcast_eq
    simpa [ZMod.natCast_zmod_val] using hv_eq
  · intro δ₁ hle
    rcases (zmodLeeDist_le_iff_exists_int (3 ^ (A₁ + A₂)) T _).mp hle with ⟨t, ht, htz⟩
    refine (zmodLeeDist_le_iff_exists_int (3 ^ A₂) T _).mpr ⟨t, ht, ?_⟩
    have hmap := congrArg (ZMod.castHom hdvd (ZMod (3 ^ A₂))) htz
    rw [map_intCast, map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, zero_add] at hmap
    exact hmap

/-! ## 2. Fixed-Shift `3`-Adic Collision Slice Cap (`0` Premises) -/

/-- **Unconditional Fixed-Shift `3`-Adic Collision Slice Cap (`0` Premises, `#518`/`#519`):**
For any `W_strip < 2`, `1 ≤ A`, `U ⊆ w113TubeStrip a_base W_strip K A`, invertible `s_inv * s = 1`,
and fixed target `r_shift : ZMod (3^A)`, at most `3 * A * |U|` pairs `(u, v) ∈ U × U` satisfy
`bohrMap K A s_inv u - bohrMap K A s_inv v = r_shift`. -/
theorem w113_bohr_ball_fixed_shift_slice_le (a_base W_strip : ℝ) (hW2 : W_strip < 2)
    (K A : ℕ) (hA : 1 ≤ A) (U : Finset (Fin K → Bool))
    (hU_sub : U ⊆ w113TubeStrip a_base W_strip K A)
    (s s_inv r_shift : ZMod (3 ^ A)) (hinv : s_inv * s = 1) :
    (((U ×ˢ U).filter (fun p => bohrMap K A s_inv p.1 - bohrMap K A s_inv p.2 = r_shift)).card : ℝ) ≤
      3 * (A : ℝ) * (U.card : ℝ) := by
  by_cases hUne : U.Nonempty
  · let fc : (Fin K → Bool) → ZMod (3 ^ A) := fun u => ((wordC K (extendWord K u) : ℕ) : ZMod (3 ^ A))
    let F : ZMod (3 ^ A) → Finset (Fin K → Bool) := fun r => U.filter (fun u => fc u = r)
    have hfilt_eq :
        (U ×ˢ U).filter (fun p => bohrMap K A s_inv p.1 - bohrMap K A s_inv p.2 = r_shift) =
        (U ×ˢ U).filter (fun p => fc p.1 - fc p.2 = r_shift * s) := by
      ext p
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      constructor
      · intro h
        have h1 : (fc p.1 - fc p.2) * s_inv = r_shift := by
          dsimp [bohrMap, fc] at h ⊢
          linear_combination h
        calc fc p.1 - fc p.2 = (fc p.1 - fc p.2) * (s_inv * s) := by rw [hinv, mul_one]
          _ = ((fc p.1 - fc p.2) * s_inv) * s := by ring
          _ = r_shift * s := by rw [h1]
      · intro h
        dsimp [bohrMap, fc]
        calc ((wordC K (extendWord K p.1) : ℕ) : ZMod (3 ^ A)) * s_inv -
              ((wordC K (extendWord K p.2) : ℕ) : ZMod (3 ^ A)) * s_inv
            = (fc p.1 - fc p.2) * s_inv := by dsimp [fc]; ring
          _ = (r_shift * s) * s_inv := by rw [h]
          _ = r_shift * (s_inv * s) := by ring
          _ = r_shift := by rw [hinv, mul_one]
    rw [hfilt_eq]
    have hpart : (U ×ˢ U).filter (fun p => fc p.1 - fc p.2 = r_shift * s) =
        (Finset.univ : Finset (ZMod (3 ^ A))).biUnion (fun r => F r ×ˢ F (r - r_shift * s)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ,
        true_and, F]
      constructor
      · rintro ⟨⟨hp1, hp2⟩, hdiff⟩
        refine ⟨fc p.1, ⟨hp1, rfl⟩, ⟨hp2, ?_⟩⟩
        rw [← hdiff]; ring
      · rintro ⟨r, ⟨hp1, h1⟩, ⟨hp2, h2⟩⟩
        refine ⟨⟨hp1, hp2⟩, ?_⟩
        rw [h1, h2]; ring
    have hdisj : ((Finset.univ : Finset (ZMod (3 ^ A))) : Set (ZMod (3 ^ A))).PairwiseDisjoint
        (fun r => F r ×ˢ F (r - r_shift * s)) := by
      intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_product] at hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1.1).2.symm.trans (Finset.mem_filter.mp hp2.1).2)
    have hcnt : ((U ×ˢ U).filter (fun p => fc p.1 - fc p.2 = r_shift * s)).card =
        ∑ r : ZMod (3 ^ A), (F r).card * (F (r - r_shift * s)).card := by
      rw [hpart, Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl fun r _ => Finset.card_product _ _
    have hcntR : (((U ×ˢ U).filter (fun p => fc p.1 - fc p.2 = r_shift * s)).card : ℝ) =
        ∑ r : ZMod (3 ^ A), ((F r).card : ℝ) * ((F (r - r_shift * s)).card : ℝ) := by
      exact_mod_cast hcnt
    have h2mul : 2 * ∑ r : ZMod (3 ^ A), ((F r).card : ℝ) * ((F (r - r_shift * s)).card : ℝ) ≤
        ∑ r : ZMod (3 ^ A), ((F r).card : ℝ) ^ 2 +
          ∑ r : ZMod (3 ^ A), ((F (r - r_shift * s)).card : ℝ) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun r _ => by
        linarith [sq_nonneg (((F r).card : ℝ) - ((F (r - r_shift * s)).card : ℝ))]
    have hshift_eq : ∑ r : ZMod (3 ^ A), ((F (r - r_shift * s)).card : ℝ) ^ 2 =
        ∑ r : ZMod (3 ^ A), ((F r).card : ℝ) ^ 2 :=
      Equiv.sum_comp (Equiv.subRight (r_shift * s)) (fun r => ((F r).card : ℝ) ^ 2)
    have hl2 := w113_subset_three_adic_l2_le a_base W_strip hW2 K A hA U hUne hU_sub
    have hU_ne : (U.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hUne.card_pos).ne'
    have hsum_F_sq : ∑ r : ZMod (3 ^ A), ((F r).card : ℝ) ^ 2 =
        (U.card : ℝ) ^ 2 * ∑ r : ZMod (3 ^ A), wordCThreeAdicMeasure K A U r ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hνr : wordCThreeAdicMeasure K A U r = ((F r).card : ℝ) / (U.card : ℝ) := by
        dsimp [wordCThreeAdicMeasure, F, fc]; simp [hUne]
      change _ = (U.card : ℝ) ^ 2 * wordCThreeAdicMeasure K A U r ^ 2
      rw [hνr, div_pow]
      field_simp [hU_ne]
    have hsq_le : ∑ r : ZMod (3 ^ A), ((F r).card : ℝ) ^ 2 ≤ 3 * (A : ℝ) * (U.card : ℝ) := by
      rw [hsum_F_sq]
      calc (U.card : ℝ) ^ 2 * ∑ r : ZMod (3 ^ A), wordCThreeAdicMeasure K A U r ^ 2
          ≤ (U.card : ℝ) ^ 2 * (3 * (A : ℝ) / (U.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hl2 (sq_nonneg _)
        _ = 3 * (A : ℝ) * (U.card : ℝ) := by field_simp [hU_ne]
    rw [hcntR]
    linarith [h2mul, hshift_eq, hsq_le]
  · rw [Finset.not_nonempty_iff_eq_empty] at hUne
    simp [hUne]

/-! ## 3. Prefix-Peeling Self-Similar Recursion (`0` Premises) -/

private lemma three_pow_mul_cast_lift_eq (A₁ A₂ : ℕ) (x : ZMod (3 ^ (A₁ + A₂))) :
    ((3 ^ A₂ : ℕ) : ZMod (3 ^ (A₁ + A₂))) * x =
      ((3 ^ A₂ : ℕ) : ZMod (3 ^ (A₁ + A₂))) *
        ((((ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_add_right A₁ A₂)) (ZMod (3 ^ A₁)) x).val : ℕ)) :
          ZMod (3 ^ (A₁ + A₂))) := by
  have hdvd1 : 3 ^ A₁ ∣ 3 ^ (A₁ + A₂) := Nat.pow_dvd_pow 3 (Nat.le_add_right A₁ A₂)
  set y : ZMod (3 ^ (A₁ + A₂)) :=
    (((ZMod.castHom hdvd1 (ZMod (3 ^ A₁)) x).val : ℕ) : ZMod (3 ^ (A₁ + A₂)))
  have hcast : ZMod.castHom hdvd1 (ZMod (3 ^ A₁)) x =
      ZMod.castHom hdvd1 (ZMod (3 ^ A₁)) y := by
    dsimp [y]
    rw [ZMod.cast_natCast hdvd1, ZMod.natCast_zmod_val]
  have hcast_diff : (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ZMod (3 ^ A₁)) = 0 := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    refine sub_eq_zero.mpr ?_
    have hx : ZMod.castHom hdvd1 (ZMod (3 ^ A₁)) x = (x.val : ZMod (3 ^ A₁)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      exact map_natCast (ZMod.castHom hdvd1 (ZMod (3 ^ A₁))) x.val
    have hy : ZMod.castHom hdvd1 (ZMod (3 ^ A₁)) y = (y.val : ZMod (3 ^ A₁)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val y]
      exact map_natCast (ZMod.castHom hdvd1 (ZMod (3 ^ A₁))) y.val
    exact hx.symm.trans (hcast.trans hy)
  have hdvd_val : ((3 ^ A₁ : ℕ) : ℤ) ∣ (x.val : ℤ) - (y.val : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ A₁)).mp hcast_diff
  rcases hdvd_val with ⟨q, hq⟩
  have hpow : ((3 ^ (A₁ + A₂) : ℕ) : ℤ) = (3 : ℤ) ^ A₂ * ((3 ^ A₁ : ℕ) : ℤ) := by
    push_cast; rw [pow_add, mul_comm]
  have hdvd_tot : ((3 ^ (A₁ + A₂) : ℕ) : ℤ) ∣ (3 : ℤ) ^ A₂ * ((x.val : ℤ) - (y.val : ℤ)) := by
    rw [hpow, hq]
    exact ⟨q, by ring⟩
  have hz : (((3 ^ A₂ : ℕ) : ZMod (3 ^ (A₁ + A₂))) * (x - y)) = 0 := by
    have hmul : ((3 ^ A₂ : ℕ) : ZMod (3 ^ (A₁ + A₂))) * (x - y) =
        (((3 : ℤ) ^ A₂ * ((x.val : ℤ) - (y.val : ℤ)) : ℤ) : ZMod (3 ^ (A₁ + A₂))) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y]
      push_cast
      ring
    rw [hmul]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_tot
  exact sub_eq_zero.mp (by linear_combination hz)

/-- **Prefix-Peeling Self-Similar Bohr-Ball Cap (`0` Premises, `#518`):**
Whenever `W_strip < 2`, `1 ≤ A₁`, `2 * T < 3^{A₂}`, `U₁ ⊆ w113TubeStrip a_base W_strip K₁ A₁`,
and `U ⊆ wordCProductSet U₁ U₂`, prefix peeling gives
`bohrBallEnergy (K₁ + K₂) (A₁ + A₂) T s_inv U ≤ 3 * A₁ * |U₁| * bohrBallEnergy K₂ A₂ T s_inv₂ U₂`
(and hence `≤ 6 * A₁ * |U₁| * bohrBallEnergy K₂ A₂ T s_inv₂ U₂`). -/
theorem w113_bohr_ball_prefix_peeling_self_similar_cap
    (a_base W_strip : ℝ) (hW2 : W_strip < 2)
    (K₁ K₂ M A₁ A₂ T : ℕ) (hA1 : 1 ≤ A₁) (h2T : 2 * T < 3 ^ A₂)
    (U₁ : Finset (Fin K₁ → Bool)) (hU1_sub : U₁ ⊆ w113TubeStrip a_base W_strip K₁ A₁)
    (U₂ : Finset (Fin K₂ → Bool)) (hU2_ones : ∀ u₂ ∈ U₂, onesTotal K₂ (extendWord K₂ u₂) = A₂)
    (U : Finset (Fin (K₁ + K₂) → Bool)) (hU_sub : U ⊆ wordCProductSet U₁ U₂)
    (s_inv : ZMod (3 ^ (A₁ + A₂)))
    (hinv : s_inv * ((2 ^ (K₁ + K₂ + M) : ℕ) : ZMod (3 ^ (A₁ + A₂))) = 1)
    (s_inv₂ : ZMod (3 ^ A₂))
    (hinv₂ : s_inv₂ * ((2 ^ (K₂ + M) : ℕ) : ZMod (3 ^ A₂)) = 1) :
    (bohrBallEnergy (K₁ + K₂) (A₁ + A₂) T s_inv U : ℝ) ≤
      3 * (A₁ : ℝ) * (U₁.card : ℝ) * (bohrBallEnergy K₂ A₂ T s_inv₂ U₂ : ℝ) ∧
    (bohrBallEnergy (K₁ + K₂) (A₁ + A₂) T s_inv U : ℝ) ≤
      6 * (A₁ : ℝ) * (U₁.card : ℝ) * (bohrBallEnergy K₂ A₂ T s_inv₂ U₂ : ℝ) := by
  have hdvd1 : 3 ^ A₁ ∣ 3 ^ (A₁ + A₂) := Nat.pow_dvd_pow 3 (Nat.le_add_right A₁ A₂)
  have hdvd2 : 3 ^ A₂ ∣ 3 ^ (A₁ + A₂) := Nat.pow_dvd_pow 3 (Nat.le_add_left A₂ A₁)
  let hom1 := ZMod.castHom hdvd1 (ZMod (3 ^ A₁))
  let hom2 := ZMod.castHom hdvd2 (ZMod (3 ^ A₂))
  let s₁ : ZMod (3 ^ A₁) := ((2 ^ (K₁ + K₂ + M) : ℕ) : ZMod (3 ^ A₁))
  let s_inv₁ : ZMod (3 ^ A₁) := hom1 s_inv
  have hinv₁ : s_inv₁ * s₁ = 1 := by
    have hm := congrArg hom1 hinv
    rw [map_mul hom1, map_natCast hom1, map_one hom1] at hm
    exact hm
  let s₂ : ZMod (3 ^ A₂) := ((2 ^ (K₂ + M) : ℕ) : ZMod (3 ^ A₂))
  have hcast_s2 : hom2 (((2 ^ K₁ : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv) = s_inv₂ := by
    have hmul1 : hom2 (((2 ^ K₁ : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv) * s₂ = 1 := by
      have hpow : (2 ^ K₁ : ℕ) * (2 ^ (K₂ + M) : ℕ) = 2 ^ (K₁ + K₂ + M) := by
        rw [← pow_add, add_assoc]
      have hm := congrArg hom2 hinv
      rw [map_mul hom2, map_natCast hom2, map_one hom2] at hm
      calc hom2 (((2 ^ K₁ : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv) * s₂
          = (hom2 s_inv) *
              (((2 ^ K₁ : ℕ) : ZMod (3 ^ A₂)) * ((2 ^ (K₂ + M) : ℕ) : ZMod (3 ^ A₂))) := by
            rw [map_mul hom2, map_natCast hom2]; dsimp [s₂]; ring
        _ = (hom2 s_inv) * ((2 ^ (K₁ + K₂ + M) : ℕ) : ZMod (3 ^ A₂)) := by
            rw [← Nat.cast_mul, hpow]
        _ = 1 := hm
    calc hom2 (((2 ^ K₁ : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv)
        = hom2 (((2 ^ K₁ : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv) * (s₂ * s_inv₂) := by
            rw [mul_comm s₂ s_inv₂, hinv₂, mul_one]
      _ = (hom2 (((2 ^ K₁ : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv) * s₂) * s_inv₂ := by ring
      _ = s_inv₂ := by rw [hmul1, one_mul]
  let Δ₂ : (Fin K₂ → Bool) → (Fin K₂ → Bool) → ZMod (3 ^ (A₁ + A₂)) := fun u₂ v₂ =>
    (((2 ^ K₁ : ℕ) : ZMod (3 ^ (A₁ + A₂))) *
      (((wordC K₂ (extendWord K₂ u₂) : ℕ) : ZMod (3 ^ (A₁ + A₂))) -
       ((wordC K₂ (extendWord K₂ v₂) : ℕ) : ZMod (3 ^ (A₁ + A₂))))) * s_inv
  have hΔ₂_cast : ∀ u₂ v₂,
      hom2 (Δ₂ u₂ v₂) = bohrMap K₂ A₂ s_inv₂ u₂ - bohrMap K₂ A₂ s_inv₂ v₂ := fun u₂ v₂ => by
    have hre : Δ₂ u₂ v₂ = (((2 ^ K₁ : ℕ) : ZMod (3 ^ (A₁ + A₂))) * s_inv) *
        (((wordC K₂ (extendWord K₂ u₂) : ℕ) : ZMod (3 ^ (A₁ + A₂))) -
         ((wordC K₂ (extendWord K₂ v₂) : ℕ) : ZMod (3 ^ (A₁ + A₂)))) := by
      dsimp [Δ₂]; ring
    rw [hre, map_mul hom2, hcast_s2, map_sub hom2, map_natCast hom2, map_natCast hom2]
    dsimp [bohrMap]
    ring
  have hsplit_eq : ∀ (u₁ v₁ : Fin K₁ → Bool) (u₂ v₂ : Fin K₂ → Bool),
      u₂ ∈ U₂ → v₂ ∈ U₂ →
      bohrMap (K₁ + K₂) (A₁ + A₂) s_inv (concatWord K₁ K₂ u₁ u₂) -
        bohrMap (K₁ + K₂) (A₁ + A₂) s_inv (concatWord K₁ K₂ v₁ v₂) =
      ((3 ^ A₂ : ℕ) : ZMod (3 ^ (A₁ + A₂))) *
        ((((bohrMap K₁ A₁ s_inv₁ u₁ - bohrMap K₁ A₁ s_inv₁ v₁).val : ℕ)) : ZMod (3 ^ (A₁ + A₂))) +
        Δ₂ u₂ v₂ := fun u₁ v₁ u₂ v₂ hu2 hv2 => by
    have hwu := wordC_concatWord_eq u₁ u₂ (hU2_ones u₂ hu2)
    have hwv := wordC_concatWord_eq v₁ v₂ (hU2_ones v₂ hv2)
    let x₁ : ZMod (3 ^ (A₁ + A₂)) :=
      (((wordC K₁ (extendWord K₁ u₁) : ℕ) : ZMod (3 ^ (A₁ + A₂))) -
       ((wordC K₁ (extendWord K₁ v₁) : ℕ) : ZMod (3 ^ (A₁ + A₂)))) * s_inv
    have hcast_x1 : hom1 x₁ = bohrMap K₁ A₁ s_inv₁ u₁ - bohrMap K₁ A₁ s_inv₁ v₁ := by
      change hom1 ((((wordC K₁ (extendWord K₁ u₁) : ℕ) : ZMod (3 ^ (A₁ + A₂))) -
        ((wordC K₁ (extendWord K₁ v₁) : ℕ) : ZMod (3 ^ (A₁ + A₂)))) * s_inv) = _
      rw [map_mul hom1, map_sub hom1, map_natCast hom1, map_natCast hom1]
      dsimp [bohrMap, s_inv₁]
      ring
    have hl := three_pow_mul_cast_lift_eq A₁ A₂ x₁
    change _ = _ at hl
    rw [show ZMod.castHom hdvd1 (ZMod (3 ^ A₁)) x₁ = hom1 x₁ from rfl, hcast_x1] at hl
    dsimp [bohrMap, Δ₂, x₁] at hl ⊢
    rw [hwu, hwv]
    simp only [Nat.cast_add, Nat.cast_mul]
    linear_combination hl
  let P : ((Fin K₂ → Bool) × (Fin K₂ → Bool)) → Finset ((Fin K₁ → Bool) × (Fin K₁ → Bool)) :=
    fun p₂ => (U₁ ×ˢ U₁).filter (fun p₁ =>
      zmodLeeDist (3 ^ (A₁ + A₂))
        (((3 ^ A₂ : ℕ) : ZMod (3 ^ (A₁ + A₂))) *
          ((((bohrMap K₁ A₁ s_inv₁ p₁.1 - bohrMap K₁ A₁ s_inv₁ p₁.2).val : ℕ)) :
            ZMod (3 ^ (A₁ + A₂))) + Δ₂ p₂.1 p₂.2) ≤ T)
  have hP_card : ∀ p₂ ∈ bohrBallPairs K₂ A₂ T s_inv₂ U₂,
      ((P p₂).card : ℝ) ≤ 3 * (A₁ : ℝ) * (U₁.card : ℝ) := fun p₂ _ => by
    by_cases hPne : (P p₂).Nonempty
    · obtain ⟨q₀, hq0⟩ := hPne
      have hq0f := (Finset.mem_filter.mp hq0).2
      let δ_star : ZMod (3 ^ A₁) := bohrMap K₁ A₁ s_inv₁ q₀.1 - bohrMap K₁ A₁ s_inv₁ q₀.2
      have hsub_fix : P p₂ ⊆ (U₁ ×ˢ U₁).filter (fun q =>
          bohrMap K₁ A₁ s_inv₁ q.1 - bohrMap K₁ A₁ s_inv₁ q.2 = δ_star) := by
        intro q hq
        have hqf := Finset.mem_filter.mp hq
        refine Finset.mem_filter.mpr ⟨hqf.1, ?_⟩
        exact (bohr_ball_coset_separation_uniqueness A₁ A₂ T h2T (Δ₂ p₂.1 p₂.2)).1
          _ δ_star hqf.2 hq0f
      have hle_Nat : (P p₂).card ≤ ((U₁ ×ˢ U₁).filter (fun q =>
          bohrMap K₁ A₁ s_inv₁ q.1 - bohrMap K₁ A₁ s_inv₁ q.2 = δ_star)).card :=
        Finset.card_le_card hsub_fix
      exact (Nat.cast_le.mpr hle_Nat).trans
        (w113_bohr_ball_fixed_shift_slice_le a_base W_strip hW2 K₁ A₁ hA1 U₁ hU1_sub
          s₁ s_inv₁ δ_star hinv₁)
    · rw [Finset.not_nonempty_iff_eq_empty] at hPne
      rw [hPne, Finset.card_empty, Nat.cast_zero]
      positivity
  let phi : ((Fin K₂ → Bool) × (Fin K₂ → Bool)) × ((Fin K₁ → Bool) × (Fin K₁ → Bool)) →
      (Fin (K₁ + K₂) → Bool) × (Fin (K₁ + K₂) → Bool) := fun z =>
    (concatWord K₁ K₂ z.2.1 z.1.1, concatWord K₁ K₂ z.2.2 z.1.2)
  let S_tgt := (bohrBallPairs K₂ A₂ T s_inv₂ U₂).sigma P
  have hcov : bohrBallPairs (K₁ + K₂) (A₁ + A₂) T s_inv U ⊆
      S_tgt.image (fun s => phi (s.1, s.2)) := by
    intro w hw
    have hwf := Finset.mem_filter.mp hw
    have hwp := Finset.mem_product.mp hwf.1
    have hw1 : w.1 ∈ wordCProductSet U₁ U₂ := hU_sub hwp.1
    have hw2 : w.2 ∈ wordCProductSet U₁ U₂ := hU_sub hwp.2
    rcases Finset.mem_image.mp hw1 with ⟨⟨u₁, u₂⟩, hu_mem, hu_eq⟩
    rcases Finset.mem_image.mp hw2 with ⟨⟨v₁, v₂⟩, hv_mem, hv_eq⟩
    rw [Finset.mem_product] at hu_mem hv_mem
    have hdist : zmodLeeDist (3 ^ (A₁ + A₂))
        (((3 ^ A₂ : ℕ) : ZMod (3 ^ (A₁ + A₂))) *
          ((((bohrMap K₁ A₁ s_inv₁ u₁ - bohrMap K₁ A₁ s_inv₁ v₁).val : ℕ)) :
            ZMod (3 ^ (A₁ + A₂))) + Δ₂ u₂ v₂) ≤ T := by
      have hrew := hsplit_eq u₁ v₁ u₂ v₂ hu_mem.2 hv_mem.2
      rw [hu_eq, hv_eq] at hrew
      exact hrew ▸ hwf.2
    have h2_mem : (u₂, v₂) ∈ bohrBallPairs K₂ A₂ T s_inv₂ U₂ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu_mem.2, hv_mem.2⟩, ?_⟩
      have hcast_d := (bohr_ball_coset_separation_uniqueness A₁ A₂ T h2T (Δ₂ u₂ v₂)).2 _ hdist
      rwa [hΔ₂_cast] at hcast_d
    have h1_mem : (u₁, v₁) ∈ P (u₂, v₂) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu_mem.1, hv_mem.1⟩, hdist⟩
    refine Finset.mem_image.mpr ⟨⟨(u₂, v₂), (u₁, v₁)⟩, Finset.mem_sigma.mpr ⟨h2_mem, h1_mem⟩, ?_⟩
    exact Prod.ext (by simpa [phi] using hu_eq) (by simpa [phi] using hv_eq)
  have hNat : bohrBallEnergy (K₁ + K₂) (A₁ + A₂) T s_inv U ≤
      ∑ p₂ ∈ bohrBallPairs K₂ A₂ T s_inv₂ U₂, (P p₂).card := by
    unfold bohrBallEnergy
    calc (bohrBallPairs (K₁ + K₂) (A₁ + A₂) T s_inv U).card
        ≤ (S_tgt.image (fun s => phi (s.1, s.2))).card := Finset.card_le_card hcov
      _ ≤ S_tgt.card := Finset.card_image_le
      _ = ∑ p₂ ∈ bohrBallPairs K₂ A₂ T s_inv₂ U₂, (P p₂).card := Finset.card_sigma _ _
  have hR1 : (bohrBallEnergy (K₁ + K₂) (A₁ + A₂) T s_inv U : ℝ) ≤
      3 * (A₁ : ℝ) * (U₁.card : ℝ) * (bohrBallEnergy K₂ A₂ T s_inv₂ U₂ : ℝ) := by
    calc (bohrBallEnergy (K₁ + K₂) (A₁ + A₂) T s_inv U : ℝ)
        ≤ ∑ p₂ ∈ bohrBallPairs K₂ A₂ T s_inv₂ U₂, ((P p₂).card : ℝ) := by exact_mod_cast hNat
      _ ≤ ∑ _p₂ ∈ bohrBallPairs K₂ A₂ T s_inv₂ U₂, 3 * (A₁ : ℝ) * (U₁.card : ℝ) :=
          Finset.sum_le_sum hP_card
      _ = (bohrBallEnergy K₂ A₂ T s_inv₂ U₂ : ℝ) * (3 * (A₁ : ℝ) * (U₁.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; rfl
      _ = 3 * (A₁ : ℝ) * (U₁.card : ℝ) * (bohrBallEnergy K₂ A₂ T s_inv₂ U₂ : ℝ) := by ring
  have hR2 : (bohrBallEnergy (K₁ + K₂) (A₁ + A₂) T s_inv U : ℝ) ≤
      6 * (A₁ : ℝ) * (U₁.card : ℝ) * (bohrBallEnergy K₂ A₂ T s_inv₂ U₂ : ℝ) := by
    have hnon : 0 ≤ (A₁ : ℝ) * (U₁.card : ℝ) * (bohrBallEnergy K₂ A₂ T s_inv₂ U₂ : ℝ) := by positivity
    linarith
  exact ⟨hR1, hR2⟩

/-! ## 4. Certified `DE-0165` Prefix-Peeling Saturation Barrier (`0` Premises) -/

/-- **Certified `DE-0165` Prefix-Peeling Saturation Barrier (`0` Premises, `#518`):**
At the prefix cut `A₁ + A₂` with `T = (2 * 3^(A₁ + A₂)) / 2^M`:
1. Whenever `2^M ≤ 4 * 3^{A₁}`, the peeled ball satisfies `3^{A₂} ≤ 2 * T + 1`.
2. Whenever `2^M ≤ 2 * 3^{A₁}` (in particular at every `#514` balanced cut `2^M ≤ 3^{A₁}`),
   `3^{A₂} ≤ T` and `3^{A₂} ≤ 2 * T`.
3. Whenever `3^{A₂} ≤ 2 * T`, the `3^{A₂}`-modular Bohr ball saturates all of `ZMod (3^{A₂})`,
   forcing `bohrBallEnergy K₂ A₂ T s_inv₂ U₂ = U₂.card ^ 2` identically. -/
theorem de0165_prefix_peeling_saturation_barrier (K₂ M A₁ A₂ : ℕ)
    (U₂ : Finset (Fin K₂ → Bool)) (s_inv₂ : ZMod (3 ^ A₂)) :
    let T := (2 * 3 ^ (A₁ + A₂)) / 2 ^ M
    (2 ^ M ≤ 4 * 3 ^ A₁ → 3 ^ A₂ ≤ 2 * T + 1) ∧
    (2 ^ M ≤ 2 * 3 ^ A₁ → 3 ^ A₂ ≤ T ∧ 3 ^ A₂ ≤ 2 * T) ∧
    (∀ T_sat : ℕ, 3 ^ A₂ ≤ 2 * T_sat → bohrBallEnergy K₂ A₂ T_sat s_inv₂ U₂ = U₂.card ^ 2) := by
  intro T
  have h2M_pos : 0 < 2 ^ M := pow_pos (by decide) M
  refine ⟨fun h4 => ?_, fun h2 => ?_, fun T_sat hsat => ?_⟩
  · have hlt : 2 * 3 ^ (A₁ + A₂) < (T + 1) * 2 ^ M := by
      rw [Nat.add_mul, one_mul]
      exact Nat.lt_div_mul_add h2M_pos
    have hmul : 2 ^ M * 3 ^ A₂ ≤ 4 * 3 ^ (A₁ + A₂) := by
      calc 2 ^ M * 3 ^ A₂ ≤ (4 * 3 ^ A₁) * 3 ^ A₂ := Nat.mul_le_mul_right _ h4
        _ = 4 * (3 ^ A₁ * 3 ^ A₂) := by ring
        _ = 4 * 3 ^ (A₁ + A₂) := by rw [← pow_add]
    have hlt2 : 2 ^ M * 3 ^ A₂ < 2 ^ M * (2 * (T + 1)) := by
      calc 2 ^ M * 3 ^ A₂ ≤ 4 * 3 ^ (A₁ + A₂) := hmul
        _ = 2 * (2 * 3 ^ (A₁ + A₂)) := by ring
        _ < 2 * ((T + 1) * 2 ^ M) := by omega
        _ = 2 ^ M * (2 * (T + 1)) := by ring
    have h3lt : 3 ^ A₂ < 2 * (T + 1) := Nat.lt_of_mul_lt_mul_left hlt2
    omega
  · have hmul : 2 ^ M * 3 ^ A₂ ≤ 2 * 3 ^ (A₁ + A₂) := by
      calc 2 ^ M * 3 ^ A₂ ≤ (2 * 3 ^ A₁) * 3 ^ A₂ := Nat.mul_le_mul_right _ h2
        _ = 2 * (3 ^ A₁ * 3 ^ A₂) := by ring
        _ = 2 * 3 ^ (A₁ + A₂) := by rw [← pow_add]
    have hT_ge : 3 ^ A₂ ≤ T := (Nat.le_div_iff_mul_le h2M_pos).mpr (by simpa [mul_comm] using hmul)
    exact ⟨hT_ge, by omega⟩
  · have hball_univ : bohrBallPairs K₂ A₂ T_sat s_inv₂ U₂ = U₂ ×ˢ U₂ := by
      ext p
      simp only [bohrBallPairs, Finset.mem_filter, and_iff_left_iff_imp]
      intro _
      have hhalf := zmodLeeDist_le_half (3 ^ A₂) (bohrMap K₂ A₂ s_inv₂ p.1 - bohrMap K₂ A₂ s_inv₂ p.2)
      omega
    unfold bohrBallEnergy
    rw [hball_univ, Finset.card_product, sq]

/-! ## 5. Principal Declaration `#518` (`Track 77B`) -/

/-- **Principal Declaration `#518` (`Track 77B`: `3`-Adic Bohr-Ball Prefix Peeling & `DE-0165`):**
1. Coset separation uniqueness (`bohr_ball_coset_separation_uniqueness`, `2 * T < 3^{A₂}`).
2. Prefix-peeling self-similar recursion (`E_Bohr(U) ≤ 6 * A₁ * |U₁| * E_Bohr(U₂)`).
3. Certified `DE-0165` saturation barrier (`2^M ≤ 2 * 3^{A₁} → 3^{A₂} ≤ T`, forcing `E_Bohr(U₂) = |U₂|²`). -/
theorem w113_three_adic_bohr_ball_prefix_peeling_and_self_similar_recursion :
    (∀ (A₁ A₂ T : ℕ), 2 * T < 3 ^ A₂ → ∀ Δ₂ : ZMod (3 ^ (A₁ + A₂)),
      (∀ δ₁ δ₁' : ZMod (3 ^ A₁),
        zmodLeeDist (3 ^ (A₁ + A₂))
          (((3 ^ A₂ : ℕ) : ZMod (3 ^ (A₁ + A₂))) * ((δ₁.val : ℕ) : ZMod (3 ^ (A₁ + A₂))) + Δ₂) ≤ T →
        zmodLeeDist (3 ^ (A₁ + A₂))
          (((3 ^ A₂ : ℕ) : ZMod (3 ^ (A₁ + A₂))) * ((δ₁'.val : ℕ) : ZMod (3 ^ (A₁ + A₂))) + Δ₂) ≤ T →
        δ₁ = δ₁') ∧
      (∀ δ₁ : ZMod (3 ^ A₁),
        zmodLeeDist (3 ^ (A₁ + A₂))
          (((3 ^ A₂ : ℕ) : ZMod (3 ^ (A₁ + A₂))) * ((δ₁.val : ℕ) : ZMod (3 ^ (A₁ + A₂))) + Δ₂) ≤ T →
        zmodLeeDist (3 ^ A₂)
          (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_add_left A₂ A₁)) (ZMod (3 ^ A₂)) Δ₂) ≤ T)) ∧
    (∀ (a_base W_strip : ℝ), W_strip < 2 →
      ∀ (K₁ K₂ M A₁ A₂ T : ℕ), 1 ≤ A₁ → 2 * T < 3 ^ A₂ →
      ∀ (U₁ : Finset (Fin K₁ → Bool)), U₁ ⊆ w113TubeStrip a_base W_strip K₁ A₁ →
      ∀ (U₂ : Finset (Fin K₂ → Bool)), (∀ u₂ ∈ U₂, onesTotal K₂ (extendWord K₂ u₂) = A₂) →
      ∀ (U : Finset (Fin (K₁ + K₂) → Bool)), U ⊆ wordCProductSet U₁ U₂ →
      ∀ (s_inv : ZMod (3 ^ (A₁ + A₂))),
        s_inv * ((2 ^ (K₁ + K₂ + M) : ℕ) : ZMod (3 ^ (A₁ + A₂))) = 1 →
      ∀ (s_inv₂ : ZMod (3 ^ A₂)),
        s_inv₂ * ((2 ^ (K₂ + M) : ℕ) : ZMod (3 ^ A₂)) = 1 →
      (bohrBallEnergy (K₁ + K₂) (A₁ + A₂) T s_inv U : ℝ) ≤
        6 * (A₁ : ℝ) * (U₁.card : ℝ) * (bohrBallEnergy K₂ A₂ T s_inv₂ U₂ : ℝ)) ∧
    (∀ (K₂ M A₁ A₂ : ℕ) (U₂ : Finset (Fin K₂ → Bool)) (s_inv₂ : ZMod (3 ^ A₂)),
      let T := (2 * 3 ^ (A₁ + A₂)) / 2 ^ M
      (2 ^ M ≤ 4 * 3 ^ A₁ → 3 ^ A₂ ≤ 2 * T + 1) ∧
      (2 ^ M ≤ 2 * 3 ^ A₁ → 3 ^ A₂ ≤ T ∧ 3 ^ A₂ ≤ 2 * T) ∧
      (∀ T_sat : ℕ, 3 ^ A₂ ≤ 2 * T_sat → bohrBallEnergy K₂ A₂ T_sat s_inv₂ U₂ = U₂.card ^ 2)) :=
  ⟨bohr_ball_coset_separation_uniqueness,
   fun a_base W_strip hW2 K₁ K₂ M A₁ A₂ T hA1 h2T U₁ hU1 U₂ hU2 U hU s_inv hinv s_inv₂ hinv₂ =>
      (w113_bohr_ball_prefix_peeling_self_similar_cap a_base W_strip hW2 K₁ K₂ M A₁ A₂ T hA1 h2T
        U₁ hU1 U₂ hU2 U hU s_inv hinv s_inv₂ hinv₂).2,
   de0165_prefix_peeling_saturation_barrier⟩

end CollatzAnalytic.W113ThreeAdicBohrBallPrefixPeelingAndSelfSimilarRecursionCore

-- APAF Bioinformatics | W113ThreeAdicBohrBallPrefixPeelingAndSelfSimilarRecursionCore.lean | Approved | 2026-12-17
