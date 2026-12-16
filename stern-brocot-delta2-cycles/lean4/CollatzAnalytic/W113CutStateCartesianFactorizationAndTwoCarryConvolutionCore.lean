/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.W113CutStateProductConvolutionSmoothingAndDoeblinMinorizationCore

/-!
# Concrete `W = 113` Cut-State Cartesian Factorisation & 2-Carry Convolution (`Track 71A`, `#493`)

Specialises `#487` directly onto the concrete `w113TubeStrip` / `tubeOutputMeasure` objects on
length `K₁ + K₂` words:

1. **Exact Cut-State Cartesian Partition (`0` Premises):**
   Proves `finOnesPrefix_concatWord` and `w113TubeStrip_cut_state_cartesian_partition`: every
   fixed-`A` tube strip `w113TubeStrip a_base W_strip (K₁ + K₂) A` is the exact disjoint union
   over prefix `1`-counts `A₁ ≤ min K₁ A` of exact Cartesian products
   `concatWord K₁ K₂ '' (U₁(A₁) × U₂(A₁))`.
2. **Exact 2-Carry-Bit `ZMod (2^M)` Convolution Split (`0` Premises):**
   Uses `#443`'s `wordC` drift identity to prove that in `ZMod (2^M)`, the dyadic output cell
   `(zeroPadLiftVal (K₁ + K₂) M (A₁ + A₂) (extendWord (K₁ + K₂) (concatWord K₁ K₂ w₁ w₂)) / 2^(K₁ + K₂) : ZMod (2^M))`
   equals `cutPrefixCell K₁ K₂ M A₁ w₁ + cutSuffixCell K₂ M A₁ A₂ w₂ + carry` with `carry ∈ {0, 1}`.
3. **Cut-State Mixture Domination & Half-Precision Point-Ball Discharge (`0` Premises):**
   Bounds `tubeOutputMeasure (K₁ + K₂) M A U q` by a convex mixture of `addGroupConv` at `q`
   and `q - 1`, and wires `#487`'s `L² × L² → L^∞` Cauchy-Schwarz smoothing directly to
   `tubeOutputMeasure` when `2^M ≤ |U|^{1/2}`.
-/

namespace CollatzAnalytic.W113CutStateCartesianFactorizationAndTwoCarryConvolutionCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SpitzerBallotCore
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
open CollatzAnalytic.HighCarryShortcutOutputFibreMultiplicityCore
open CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase
open CollatzAnalytic.OpenAISelfSimilarDyadicCellAndShortWindowAPReductionCore
open CollatzAnalytic.TwoBlockTwistedCarryConvolutionAndYoungBarrierCore
open CollatzAnalytic.W113TubeFrostmanPointBallAndPrefixRadixDischargeCore
open CollatzAnalytic.W113CutStateProductConvolutionSmoothingAndDoeblinMinorizationCore

private instance instNeZeroTwoPowCSCF (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. Prefix `1`-Counts & Exact `w113TubeStrip` Cut-State Cartesian Partition (`0` Premises) -/

/-- Prefix `1`-count on `concatWord K₁ K₂ w₁ w₂` splits cleanly at `t ≤ K₁` and `K₁ ≤ t ≤ K₁ + K₂`. -/
theorem finOnesPrefix_concatWord (K₁ K₂ : ℕ) (w₁ : Fin K₁ → Bool) (w₂ : Fin K₂ → Bool) :
    (∀ t : ℕ, t ≤ K₁ → finOnesPrefix t (concatWord K₁ K₂ w₁ w₂) = finOnesPrefix t w₁) ∧
    (∀ t : ℕ, K₁ ≤ t → t ≤ K₁ + K₂ →
      finOnesPrefix t (concatWord K₁ K₂ w₁ w₂) = finOnesPrefix K₁ w₁ + finOnesPrefix (t - K₁) w₂) := by
  refine ⟨fun t ht => ?_, fun t hK1 ht => ?_⟩
  · unfold finOnesPrefix
    refine Finset.card_bij
      (fun i hi => ⟨i.1, Nat.lt_of_lt_of_le (Finset.mem_filter.mp hi).2.1 ht⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hi1 : i.1 < K₁ := by omega
      refine ⟨hi.1, ?_⟩
      simpa [concatWord, hi1] using hi.2
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (Fin.mk.inj heq)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1, ?_⟩, rfl⟩
      have hj1 : j.1 < K₁ := j.isLt
      simpa [concatWord, hj1] using hj.2
  · let S := Finset.univ.filter (fun i : Fin (K₁ + K₂) => i.1 < t ∧ concatWord K₁ K₂ w₁ w₂ i = true)
    let S₁ := S.filter (fun i : Fin (K₁ + K₂) => i.1 < K₁)
    let S₂ := S.filter (fun i : Fin (K₁ + K₂) => ¬ i.1 < K₁)
    have hdisj : Disjoint S₁ S₂ :=
      Finset.disjoint_left.mpr fun i hi1 hi2 =>
        (Finset.mem_filter.mp hi2).2 (Finset.mem_filter.mp hi1).2
    have hsplit : S.card = S₁.card + S₂.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext i; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]; tauto
    have hS1 : S₁.card = finOnesPrefix K₁ w₁ := by
      refine Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
      · intro i hi
        simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        refine ⟨hi.2, ?_⟩
        simpa [concatWord, hi.2] using hi.1.2
      · intro i₁ _ i₂ _ heq
        exact Fin.ext (Fin.mk.inj heq)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hjK1 : j.1 < K₁ := j.isLt
        refine ⟨⟨j.1, by omega⟩, ?_, rfl⟩
        simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨by omega, by simpa [concatWord, hjK1] using hj.2⟩, hjK1⟩
    have hS2 : S₂.card = finOnesPrefix (t - K₁) w₂ := by
      refine Finset.card_bij
        (fun i hi => ⟨i.1 - K₁, by have hn := (Finset.mem_filter.mp hi).2; have hlt := i.isLt; omega⟩)
        ?_ ?_ ?_
      · intro i hi
        simp only [S₂, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        refine ⟨by omega, ?_⟩
        simpa [concatWord, hi.2] using hi.1.2
      · intro i₁ hi1 i₂ hi2 heq
        simp only [S₂, Finset.mem_filter] at hi1 hi2
        have h1 : K₁ ≤ i₁.1 := Nat.le_of_not_lt hi1.2
        have h2 : K₁ ≤ i₂.1 := Nat.le_of_not_lt hi2.2
        have hv : i₁.1 - K₁ = i₂.1 - K₁ := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hnlt : ¬ (K₁ + j.1 < K₁) := by omega
        refine ⟨⟨K₁ + j.1, by omega⟩, ?_, by ext; simp⟩
        simp only [S₂, S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨by omega, ?_⟩, hnlt⟩
        simpa [concatWord, hnlt, Nat.add_sub_cancel_left] using hj.2
    change S.card = finOnesPrefix K₁ w₁ + finOnesPrefix (t - K₁) w₂
    rw [hsplit, hS1, hS2]

lemma onesTotal_extendWord_eq_finOnesPrefix (K : ℕ) (w : Fin K → Bool) :
    onesTotal K (extendWord K w) = finOnesPrefix K w := by
  unfold onesTotal finOnesPrefix
  refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hi ⊢
    refine ⟨hi.1, ?_⟩
    simpa [extendWord, hi.1] using hi.2
  · intro i₁ _ i₂ _ heq; exact congrArg Fin.val heq
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt, ?_⟩, rfl⟩
    simpa [extendWord, j.isLt] using hj.2

/-- Exact prefix cut slice `U₁(A₁)` for `K₁`-bit prefixes with `A₁` ones. -/
noncomputable def cutPrefixStrip (a_base W_strip : ℝ) (K₁ A₁ : ℕ) : Finset (Fin K₁ → Bool) :=
  w113TubeStrip a_base W_strip K₁ A₁

/-- Exact suffix cut slice `U₂(A₁)` for `K₂`-bit suffixes after `A₁` prefix ones. -/
noncomputable def cutSuffixStrip (a_base W_strip : ℝ) (K₁ K₂ A A₁ : ℕ) : Finset (Fin K₂ → Bool) :=
  w113TubeStrip (a_base - ((A₁ : ℝ) - (K₁ : ℝ) * (Real.log 2 / Real.log 3))) W_strip K₂ (A - A₁)

/-- Injectivity of `concatWord K₁ K₂` on pairs `(Fin K₁ → Bool) × (Fin K₂ → Bool)`. -/
theorem concatWord_injective (K₁ K₂ : ℕ) :
    Function.Injective (fun p : (Fin K₁ → Bool) × (Fin K₂ → Bool) => concatWord K₁ K₂ p.1 p.2) := by
  intro p q heq
  ext i
  · have h := congrFun heq ⟨i.1, by omega⟩
    have hi : i.1 < K₁ := i.isLt
    simpa [concatWord, hi] using h
  · have h := congrFun heq ⟨K₁ + i.1, by omega⟩
    have hn : ¬ (K₁ + i.1 < K₁) := by omega
    simpa [concatWord, hn, Nat.add_sub_cancel_left] using h

/-- **Exact `w113TubeStrip` Cut-State Cartesian Partition (`0` Premises, `#493`):**
For every `K₁, K₂, A`, `w113TubeStrip a_base W_strip (K₁ + K₂) A` is the exact disjoint union
over `A₁ ∈ Finset.range (min K₁ A + 1)` of `(U₁(A₁) ×ˢ U₂(A₁)).image (concatWord)`. -/
theorem w113TubeStrip_cut_state_cartesian_partition (a_base W_strip : ℝ) (K₁ K₂ A : ℕ) :
    let U := w113TubeStrip a_base W_strip (K₁ + K₂) A
    let S_A1 := Finset.range (min K₁ A + 1)
    let slice : ℕ → Finset (Fin (K₁ + K₂) → Bool) := fun A₁ =>
      (cutPrefixStrip a_base W_strip K₁ A₁ ×ˢ cutSuffixStrip a_base W_strip K₁ K₂ A A₁).image
        (fun p => concatWord K₁ K₂ p.1 p.2)
    U = S_A1.biUnion slice ∧
    (S_A1 : Set ℕ).PairwiseDisjoint slice ∧
    U.card = ∑ A₁ ∈ S_A1,
      (cutPrefixStrip a_base W_strip K₁ A₁).card * (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).card := by
  intro U S_A1 slice
  have hmem_iff : ∀ u : Fin (K₁ + K₂) → Bool,
      u ∈ U ↔ ∃ A₁ ∈ S_A1, u ∈ slice A₁ := by
    intro u
    let w₁ : Fin K₁ → Bool := fun j => u ⟨j.1, by omega⟩
    let w₂ : Fin K₂ → Bool := fun j => u ⟨K₁ + j.1, by omega⟩
    have hu_eq : concatWord K₁ K₂ w₁ w₂ = u := by
      ext i
      by_cases hi : i.1 < K₁
      · simp [concatWord, hi, w₁]
      · simp [concatWord, hi, w₂, show K₁ + (i.1 - K₁) = i.1 by omega]
    constructor
    · intro hu
      have huf := Finset.mem_filter.mp hu
      have hstrip := (Finset.mem_filter.mp huf.1).2
      have htot := huf.2
      rw [onesTotal_extendWord_eq_finOnesPrefix] at htot
      let A₁ := finOnesPrefix K₁ w₁
      have hA_split : finOnesPrefix (K₁ + K₂) u = A₁ + finOnesPrefix K₂ w₂ := by
        rw [← hu_eq, (finOnesPrefix_concatWord K₁ K₂ w₁ w₂).2 (K₁ + K₂) (Nat.le_add_right K₁ K₂) le_rfl]
        simp [A₁]
      have hA1_le_A : A₁ ≤ A := by omega
      have hA1_le_K1 : A₁ ≤ K₁ := by
        unfold A₁ finOnesPrefix
        exact (Finset.card_filter_le _ _).trans_eq (by simp)
      refine ⟨A₁, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨(w₁, w₂), ?_, hu_eq⟩⟩
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht => ?_⟩, ?_⟩
        · have hs := hstrip t (by omega)
          rw [← hu_eq, (finOnesPrefix_concatWord K₁ K₂ w₁ w₂).1 t ht] at hs
          exact hs
        · rw [onesTotal_extendWord_eq_finOnesPrefix]
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht => ?_⟩, ?_⟩
        · have hs := hstrip (K₁ + t) (by omega)
          rw [← hu_eq, (finOnesPrefix_concatWord K₁ K₂ w₁ w₂).2 (K₁ + t) (by omega) (by omega),
            Nat.add_sub_cancel_left] at hs
          change a_base - ((A₁ : ℝ) - (K₁ : ℝ) * (Real.log 2 / Real.log 3)) ≤ _ ∧ _
          have hkcast : ((K₁ + t : ℕ) : ℝ) = (K₁ : ℝ) + (t : ℝ) := by push_cast; ring
          have hacast : ((A₁ + finOnesPrefix t w₂ : ℕ) : ℝ) = (A₁ : ℝ) + (finOnesPrefix t w₂ : ℝ) := by
            push_cast; ring
          dsimp [A₁] at hkcast hacast ⊢
          rw [hkcast, hacast] at hs
          constructor <;> linarith [hs.1, hs.2]
        · rw [onesTotal_extendWord_eq_finOnesPrefix]
          change finOnesPrefix K₂ w₂ = A - finOnesPrefix K₁ w₁
          dsimp [A₁] at hA_split
          omega
    · rintro ⟨A₁, hA1_mem, hu⟩
      rcases Finset.mem_image.mp hu with ⟨⟨p₁, p₂⟩, hp, rfl⟩
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      have hA1_le_A : A₁ ≤ A := by
        have hlt := Finset.mem_range.mp hA1_mem
        omega
      have h1f := Finset.mem_filter.mp hp1
      have h1s := (Finset.mem_filter.mp h1f.1).2
      have h1tot : finOnesPrefix K₁ p₁ = A₁ := by
        rw [← onesTotal_extendWord_eq_finOnesPrefix]; exact h1f.2
      have h2f := Finset.mem_filter.mp hp2
      have h2s := (Finset.mem_filter.mp h2f.1).2
      have h2tot : finOnesPrefix K₂ p₂ = A - A₁ := by
        rw [← onesTotal_extendWord_eq_finOnesPrefix]; exact h2f.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht => ?_⟩, ?_⟩
      · by_cases htK : t ≤ K₁
        · rw [(finOnesPrefix_concatWord K₁ K₂ p₁ p₂).1 t htK]
          exact h1s t htK
        · have ht_ge : K₁ ≤ t := by omega
          rw [(finOnesPrefix_concatWord K₁ K₂ p₁ p₂).2 t ht_ge ht, h1tot]
          have hs := h2s (t - K₁) (by omega)
          have hkcast : (t : ℝ) = (K₁ : ℝ) + ((t - K₁ : ℕ) : ℝ) := by exact_mod_cast (Nat.add_sub_of_le ht_ge).symm
          have hacast : ((A₁ + finOnesPrefix (t - K₁) p₂ : ℕ) : ℝ) =
              (A₁ : ℝ) + (finOnesPrefix (t - K₁) p₂ : ℝ) := by push_cast; ring
          rw [hkcast, hacast]
          constructor <;> linarith [hs.1, hs.2]
      · rw [onesTotal_extendWord_eq_finOnesPrefix,
          (finOnesPrefix_concatWord K₁ K₂ p₁ p₂).2 (K₁ + K₂) (Nat.le_add_right K₁ K₂) le_rfl,
          Nat.add_sub_cancel_left, h1tot, h2tot]
        omega
  have hpart : U = S_A1.biUnion slice := by
    ext u; rw [hmem_iff, Finset.mem_biUnion]
  have hdisj : (S_A1 : Set ℕ).PairwiseDisjoint slice := by
    intro A₁ _ A₁' _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    rcases Finset.mem_image.mp hu1 with ⟨⟨p₁, p₂⟩, hp1, rfl⟩
    rcases Finset.mem_image.mp hu2 with ⟨⟨q₁, q₂⟩, hq2, heq⟩
    have hpeq := concatWord_injective K₁ K₂ heq.symm
    have hp1eq : p₁ = q₁ := congrArg Prod.fst hpeq
    have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hq2).1).2
    rw [hp1eq] at h1
    exact hne (h1.symm.trans h2)
  have hcard : U.card = ∑ A₁ ∈ S_A1,
      (cutPrefixStrip a_base W_strip K₁ A₁).card * (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).card := by
    rw [hpart, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun A₁ _ => ?_
    rw [Finset.card_image_of_injective _ (concatWord_injective K₁ K₂), Finset.card_product]
  exact ⟨hpart, hdisj, hcard⟩

/-! ## 2. Exact 2-Carry-Bit `ZMod (2^M)` Convolution Split (`0` Premises) -/

/-- Cut prefix cell `q₁(w₁) ∈ ZMod (2^M)`. -/
noncomputable def cutPrefixCell (K₁ K₂ M A₁ : ℕ) (w₁ : Fin K₁ → Bool) : ZMod (2 ^ M) :=
  ((zeroPadLiftVal K₁ (K₂ + M) A₁ (extendWord K₁ w₁) / 2 ^ (K₁ + K₂) : ℕ) : ZMod (2 ^ M))

/-- Cut suffix twisted cell `q₂(A₁, w₂) ∈ ZMod (2^M)`. -/
noncomputable def cutSuffixCell (K₂ M A₁ A₂ : ℕ) (w₂ : Fin K₂ → Bool) : ZMod (2 ^ M) :=
  ((((inv3ZMod (K₂ + M)) ^ A₁ *
      (zeroPadLiftVal K₂ M A₂ (extendWord K₂ w₂) : ZMod (2 ^ (K₂ + M)))).val / 2 ^ K₂ : ℕ) : ZMod (2 ^ M))

private lemma zeroPadLiftVal_dvd_aux (K M A : ℕ) (w : ℕ → Bool) :
    2 ^ (K + M) ∣ 3 ^ A * zeroPadLiftVal K M A w + wordC K w := by
  refine (ZMod.natCast_eq_zero_iff _ (2 ^ (K + M))).mp ?_
  unfold zeroPadLiftVal
  push_cast
  rw [ZMod.natCast_zmod_val]
  unfold zeroPadLiftZMod
  calc (3 : ZMod (2 ^ (K + M))) ^ A *
        (-((inv3ZMod (K + M)) ^ A * (wordC K w : ZMod (2 ^ (K + M))))) +
        (wordC K w : ZMod (2 ^ (K + M)))
      = -((3 : ZMod (2 ^ (K + M))) ^ A * (inv3ZMod (K + M)) ^ A) *
          (wordC K w : ZMod (2 ^ (K + M))) + (wordC K w : ZMod (2 ^ (K + M))) := by ring
    _ = 0 := by rw [inv3_pow_cancel]; ring

/-- **Exact 2-Carry-Bit `ZMod (2^M)` Cell Split (`0` Premises, `#493`):**
For every `(w₁, w₂)` with `onesTotal K₁ (extendWord K₁ w₁) = A₁` and `onesTotal K₂ (extendWord K₂ w₂) = A₂`,
there exists a binary carry bit `c ≤ 1` (`c ∈ {0, 1}`) such that in `ZMod (2^M)`:
`(zeroPadLiftVal (K₁ + K₂) M (A₁ + A₂) w_full / 2^(K₁ + K₂) : ZMod (2^M)) = q₁ + q₂ + c`. -/
theorem zeroPadLiftVal_concat_two_carry_split (K₁ K₂ M : ℕ)
    (w₁ : Fin K₁ → Bool) (w₂ : Fin K₂ → Bool) :
    let w_full := extendWord (K₁ + K₂) (concatWord K₁ K₂ w₁ w₂)
    let A₁ := onesTotal K₁ (extendWord K₁ w₁)
    let A₂ := onesTotal K₂ (extendWord K₂ w₂)
    ∃ c : ℕ, c ≤ 1 ∧
      ((zeroPadLiftVal (K₁ + K₂) M (A₁ + A₂) w_full / 2 ^ (K₁ + K₂) : ℕ) : ZMod (2 ^ M)) =
        cutPrefixCell K₁ K₂ M A₁ w₁ + cutSuffixCell K₂ M A₁ A₂ w₂ + (c : ZMod (2 ^ M)) := by
  intro w_full A₁ A₂
  have hcomp := two_block_twisted_dyadic_cell_convolution_and_shortcut_composition K₁ K₂ w₁ w₂
  dsimp only at hcomp
  set ew₁ := extendWord K₁ w₁
  set ew₂ := extendWord K₂ w₂
  set N := 2 ^ (K₁ + K₂ + M)
  let L_full := zeroPadLiftVal (K₁ + K₂) M (A₁ + A₂) w_full
  let L₁ := zeroPadLiftVal K₁ (K₂ + M) A₁ ew₁
  let L₂ := zeroPadLiftVal K₂ M A₂ ew₂
  let Y₂ := ((inv3ZMod (K₂ + M)) ^ A₁ * (L₂ : ZMod (2 ^ (K₂ + M)))).val
  have hLfull_lt : L_full < N := by
    have h0 : L_full < 2 ^ ((K₁ + K₂) + M) := ZMod.val_lt _
    simpa [N, add_assoc] using h0
  have hL1_lt : L₁ < N := by
    have h0 : L₁ < 2 ^ (K₁ + (K₂ + M)) := ZMod.val_lt _
    simpa [N, add_assoc] using h0
  have hY2_lt : Y₂ < 2 ^ (K₂ + M) := ZMod.val_lt _
  have h2K1Y2_lt : 2 ^ K₁ * Y₂ < N := by
    dsimp [N]
    rw [show K₁ + K₂ + M = K₁ + (K₂ + M) by omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_left hY2_lt (pow_pos (by decide) K₁)
  have hdvd_full : N ∣ 3 ^ (A₁ + A₂) * L_full + wordC (K₁ + K₂) w_full := by
    dsimp [N]; rw [show K₁ + K₂ + M = (K₁ + K₂) + M by omega]
    exact zeroPadLiftVal_dvd_aux (K₁ + K₂) M (A₁ + A₂) w_full
  have hdvd_1 : N ∣ 3 ^ A₁ * L₁ + wordC K₁ ew₁ := by
    dsimp [N]; rw [show K₁ + K₂ + M = K₁ + (K₂ + M) by omega]
    exact zeroPadLiftVal_dvd_aux K₁ (K₂ + M) A₁ ew₁
  have hdvd_2 : 2 ^ (K₂ + M) ∣ 3 ^ A₂ * L₂ + wordC K₂ ew₂ :=
    zeroPadLiftVal_dvd_aux K₂ M A₂ ew₂
  have hdvd_Y2 : 2 ^ (K₂ + M) ∣ 3 ^ (A₁ + A₂) * Y₂ + wordC K₂ ew₂ := by
    refine (ZMod.natCast_eq_zero_iff _ (2 ^ (K₂ + M))).mp ?_
    have hz2 : (3 : ZMod (2 ^ (K₂ + M))) ^ A₂ * (L₂ : ZMod (2 ^ (K₂ + M))) + (wordC K₂ ew₂ : ZMod (2 ^ (K₂ + M))) = 0 := by
      simpa using (ZMod.natCast_eq_zero_iff _ (2 ^ (K₂ + M))).mpr hdvd_2
    dsimp [Y₂]
    push_cast
    rw [ZMod.natCast_zmod_val]
    calc (3 : ZMod (2 ^ (K₂ + M))) ^ (A₁ + A₂) *
          ((inv3ZMod (K₂ + M)) ^ A₁ * (L₂ : ZMod (2 ^ (K₂ + M)))) + (wordC K₂ ew₂ : ZMod (2 ^ (K₂ + M)))
        = (3 : ZMod (2 ^ (K₂ + M))) ^ A₂ * ((3 : ZMod (2 ^ (K₂ + M))) ^ A₁ * (inv3ZMod (K₂ + M)) ^ A₁) *
            (L₂ : ZMod (2 ^ (K₂ + M))) + (wordC K₂ ew₂ : ZMod (2 ^ (K₂ + M))) := by
            rw [pow_add (3 : ZMod (2 ^ (K₂ + M))) A₁ A₂]; ring
      _ = (3 : ZMod (2 ^ (K₂ + M))) ^ A₂ * (L₂ : ZMod (2 ^ (K₂ + M))) +
            (wordC K₂ ew₂ : ZMod (2 ^ (K₂ + M))) := by rw [inv3_pow_cancel, mul_one]
      _ = 0 := hz2
  have hdvd_sum : N ∣ 3 ^ (A₁ + A₂) * (L₁ + 2 ^ K₁ * Y₂) + wordC (K₁ + K₂) w_full := by
    have hpow_split : N = 2 ^ K₁ * 2 ^ (K₂ + M) := by
      dsimp [N]; rw [show K₁ + K₂ + M = K₁ + (K₂ + M) by omega, pow_add]
    have hpart2 : N ∣ 2 ^ K₁ * (3 ^ (A₁ + A₂) * Y₂ + wordC K₂ ew₂) := by
      rw [hpow_split]; exact Nat.mul_dvd_mul_left (2 ^ K₁) hdvd_Y2
    have hpart1 : N ∣ 3 ^ A₂ * (3 ^ A₁ * L₁ + wordC K₁ ew₁) := dvd_mul_of_dvd_right hdvd_1 _
    have hid : 3 ^ (A₁ + A₂) * (L₁ + 2 ^ K₁ * Y₂) + wordC (K₁ + K₂) w_full =
        3 ^ A₂ * (3 ^ A₁ * L₁ + wordC K₁ ew₁) + 2 ^ K₁ * (3 ^ (A₁ + A₂) * Y₂ + wordC K₂ ew₂) := by
      rw [hcomp.2.1, pow_add]; ring
    rw [hid]
    exact Nat.dvd_add hpart1 hpart2
  have hmod_eq : (L_full : ZMod N) = ((L₁ + 2 ^ K₁ * Y₂ : ℕ) : ZMod N) := by
    have hz_diff : (3 : ZMod N) ^ (A₁ + A₂) * ((L_full : ZMod N) - ((L₁ + 2 ^ K₁ * Y₂ : ℕ) : ZMod N)) = 0 := by
      have hzA : (3 : ZMod N) ^ (A₁ + A₂) * (L_full : ZMod N) + (wordC (K₁ + K₂) w_full : ZMod N) = 0 := by
        simpa using (ZMod.natCast_eq_zero_iff _ N).mpr hdvd_full
      have hzB : (3 : ZMod N) ^ (A₁ + A₂) * ((L₁ + 2 ^ K₁ * Y₂ : ℕ) : ZMod N) +
          (wordC (K₁ + K₂) w_full : ZMod N) = 0 := by
        simpa using (ZMod.natCast_eq_zero_iff _ N).mpr hdvd_sum
      calc (3 : ZMod N) ^ (A₁ + A₂) * ((L_full : ZMod N) - ((L₁ + 2 ^ K₁ * Y₂ : ℕ) : ZMod N))
          = ((3 : ZMod N) ^ (A₁ + A₂) * (L_full : ZMod N) + (wordC (K₁ + K₂) w_full : ZMod N)) -
              ((3 : ZMod N) ^ (A₁ + A₂) * ((L₁ + 2 ^ K₁ * Y₂ : ℕ) : ZMod N) +
              (wordC (K₁ + K₂) w_full : ZMod N)) := by ring
        _ = 0 - 0 := by rw [hzA, hzB]
        _ = 0 := sub_zero 0
    have hmul := congrArg (fun z : ZMod N =>
      (inv3ZMod (K₁ + K₂ + M)) ^ (A₁ + A₂) * z) hz_diff
    simp only [mul_zero] at hmul
    change (inv3ZMod (K₁ + K₂ + M)) ^ (A₁ + A₂) * ((3 : ZMod N) ^ (A₁ + A₂) * _) = 0 at hmul
    rw [← mul_assoc, mul_comm ((inv3ZMod (K₁ + K₂ + M)) ^ (A₁ + A₂)), inv3_pow_cancel, one_mul] at hmul
    exact sub_eq_zero.mp hmul
  have hval_S : (L₁ + 2 ^ K₁ * Y₂) % N = L_full := by
    have hv := congrArg ZMod.val hmod_eq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hLfull_lt] at hv
    exact hv.symm
  have hdiv_S_mod : ((L_full / 2 ^ (K₁ + K₂) : ℕ) : ZMod (2 ^ M)) =
      (((L₁ + 2 ^ K₁ * Y₂) / 2 ^ (K₁ + K₂) : ℕ) : ZMod (2 ^ M)) := by
    have hS_decomp : L₁ + 2 ^ K₁ * Y₂ = L_full + N * ((L₁ + 2 ^ K₁ * Y₂) / N) := by
      have hm := (Nat.div_add_mod (L₁ + 2 ^ K₁ * Y₂) N).symm
      rw [hval_S] at hm
      omega
    have hN_split : N * ((L₁ + 2 ^ K₁ * Y₂) / N) =
        2 ^ (K₁ + K₂) * (2 ^ M * ((L₁ + 2 ^ K₁ * Y₂) / N)) := by
      dsimp [N]; rw [pow_add]; ring
    rw [hS_decomp, hN_split, Nat.add_mul_div_left _ _ (pow_pos (by decide) (K₁ + K₂))]
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  let q₁ := L₁ / 2 ^ (K₁ + K₂)
  let r₁ := L₁ % 2 ^ (K₁ + K₂)
  let q₂ := Y₂ / 2 ^ K₂
  let r₂ := Y₂ % 2 ^ K₂
  have hL1_dec : L₁ = 2 ^ (K₁ + K₂) * q₁ + r₁ := (Nat.div_add_mod L₁ (2 ^ (K₁ + K₂))).symm
  have hY2_dec : Y₂ = 2 ^ K₂ * q₂ + r₂ := (Nat.div_add_mod Y₂ (2 ^ K₂)).symm
  have h2K1Y2_dec : 2 ^ K₁ * Y₂ = 2 ^ (K₁ + K₂) * q₂ + 2 ^ K₁ * r₂ := by
    conv_lhs => rw [hY2_dec]
    rw [pow_add]; ring
  have hS_eq : L₁ + 2 ^ K₁ * Y₂ = 2 ^ (K₁ + K₂) * (q₁ + q₂) + (r₁ + 2 ^ K₁ * r₂) := by
    rw [hL1_dec, h2K1Y2_dec]; ring
  have hr1_lt : r₁ < 2 ^ (K₁ + K₂) := Nat.mod_lt _ (pow_pos (by decide) (K₁ + K₂))
  have hr2_lt : 2 ^ K₁ * r₂ < 2 ^ (K₁ + K₂) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (pow_pos (by decide) K₂)) (pow_pos (by decide) K₁)
  let c := (r₁ + 2 ^ K₁ * r₂) / 2 ^ (K₁ + K₂)
  have hc_le1 : c ≤ 1 := by
    dsimp [c]
    have hd : r₁ + 2 ^ K₁ * r₂ < 2 ^ (K₁ + K₂) * 2 := by omega
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hd)
  have hdiv_exact : (L₁ + 2 ^ K₁ * Y₂) / 2 ^ (K₁ + K₂) = q₁ + q₂ + c := by
    rw [hS_eq, add_comm (2 ^ (K₁ + K₂) * (q₁ + q₂)),
      Nat.add_mul_div_left _ _ (pow_pos (by decide) (K₁ + K₂))]
    omega
  refine ⟨c, hc_le1, ?_⟩
  rw [hdiv_S_mod, hdiv_exact]
  push_cast
  rfl

/-! ## 3. Cut-State Convex Mixture Domination & Half-Precision `L^∞` Discharge (`0` Premises) -/

/-- Exact indicator probability measure on `ZMod (2^M)` for prefix cut slice `U₁`. -/
noncomputable def cutPrefixMeasure (K₁ K₂ M A₁ : ℕ) (U₁ : Finset (Fin K₁ → Bool))
    (y : ZMod (2 ^ M)) : ℝ :=
  if U₁.Nonempty then
    ((U₁.filter (fun w₁ => cutPrefixCell K₁ K₂ M A₁ w₁ = y)).card : ℝ) / (U₁.card : ℝ)
  else 0

/-- Exact indicator probability measure on `ZMod (2^M)` for suffix cut slice `U₂`. -/
noncomputable def cutSuffixMeasure (K₂ M A₁ A₂ : ℕ) (U₂ : Finset (Fin K₂ → Bool))
    (z : ZMod (2 ^ M)) : ℝ :=
  if U₂.Nonempty then
    ((U₂.filter (fun w₂ => cutSuffixCell K₂ M A₁ A₂ w₂ = z)).card : ℝ) / (U₂.card : ℝ)
  else 0

lemma cutPrefixMeasure_nonneg (K₁ K₂ M A₁ : ℕ) (U₁ : Finset (Fin K₁ → Bool)) (y : ZMod (2 ^ M)) :
    0 ≤ cutPrefixMeasure K₁ K₂ M A₁ U₁ y := by
  unfold cutPrefixMeasure; split_ifs <;> positivity

lemma cutPrefixMeasure_sum_eq_one (K₁ K₂ M A₁ : ℕ) (U₁ : Finset (Fin K₁ → Bool))
    (hU1 : U₁.Nonempty) :
    ∑ y : ZMod (2 ^ M), cutPrefixMeasure K₁ K₂ M A₁ U₁ y = 1 := by
  have hcard : ∑ y : ZMod (2 ^ M), (U₁.filter (fun w₁ => cutPrefixCell K₁ K₂ M A₁ w₁ = y)).card =
      U₁.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext w₁; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩
    · intro y₁ _ y₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [Finset.mem_filter] at hw1 hw2
      exact hne (hw1.2.symm.trans hw2.2)
  have hU1_pos : (0 : ℝ) < (U₁.card : ℝ) := Nat.cast_pos.mpr hU1.card_pos
  calc ∑ y : ZMod (2 ^ M), cutPrefixMeasure K₁ K₂ M A₁ U₁ y
      = ∑ y : ZMod (2 ^ M),
          ((U₁.filter (fun w₁ => cutPrefixCell K₁ K₂ M A₁ w₁ = y)).card : ℝ) / (U₁.card : ℝ) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          simp [cutPrefixMeasure, hU1]
    _ = (U₁.card : ℝ) / (U₁.card : ℝ) := by rw [← Finset.sum_div]; congr 1; exact_mod_cast hcard
    _ = 1 := div_self hU1_pos.ne'

lemma cutSuffixMeasure_nonneg (K₂ M A₁ A₂ : ℕ) (U₂ : Finset (Fin K₂ → Bool)) (z : ZMod (2 ^ M)) :
    0 ≤ cutSuffixMeasure K₂ M A₁ A₂ U₂ z := by
  unfold cutSuffixMeasure; split_ifs <;> positivity

lemma cutSuffixMeasure_sum_eq_one (K₂ M A₁ A₂ : ℕ) (U₂ : Finset (Fin K₂ → Bool))
    (hU2 : U₂.Nonempty) :
    ∑ z : ZMod (2 ^ M), cutSuffixMeasure K₂ M A₁ A₂ U₂ z = 1 := by
  have hcard : ∑ z : ZMod (2 ^ M), (U₂.filter (fun w₂ => cutSuffixCell K₂ M A₁ A₂ w₂ = z)).card =
      U₂.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext w₂; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩
    · intro z₁ _ z₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [Finset.mem_filter] at hw1 hw2
      exact hne (hw1.2.symm.trans hw2.2)
  have hU2_pos : (0 : ℝ) < (U₂.card : ℝ) := Nat.cast_pos.mpr hU2.card_pos
  calc ∑ z : ZMod (2 ^ M), cutSuffixMeasure K₂ M A₁ A₂ U₂ z
      = ∑ z : ZMod (2 ^ M),
          ((U₂.filter (fun w₂ => cutSuffixCell K₂ M A₁ A₂ w₂ = z)).card : ℝ) / (U₂.card : ℝ) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          simp [cutSuffixMeasure, hU2]
    _ = (U₂.card : ℝ) / (U₂.card : ℝ) := by rw [← Finset.sum_div]; congr 1; exact_mod_cast hcard
    _ = 1 := div_self hU2_pos.ne'

private lemma addGroupConv_cut_eq_pair_prob (K₁ K₂ M A₁ A₂ : ℕ)
    (U₁ : Finset (Fin K₁ → Bool)) (U₂ : Finset (Fin K₂ → Bool))
    (hU1 : U₁.Nonempty) (hU2 : U₂.Nonempty) (s : ZMod (2 ^ M)) :
    addGroupConv (cutPrefixMeasure K₁ K₂ M A₁ U₁) (cutSuffixMeasure K₂ M A₁ A₂ U₂) s =
      (((U₁ ×ˢ U₂).filter (fun p =>
        cutPrefixCell K₁ K₂ M A₁ p.1 + cutSuffixCell K₂ M A₁ A₂ p.2 = s)).card : ℝ) /
        ((U₁.card * U₂.card : ℕ) : ℝ) := by
  let f1 := fun w₁ => cutPrefixCell K₁ K₂ M A₁ w₁
  let f2 := fun w₂ => cutSuffixCell K₂ M A₁ A₂ w₂
  have hcnt : ((U₁ ×ˢ U₂).filter (fun p => f1 p.1 + f2 p.2 = s)).card =
      ∑ y : ZMod (2 ^ M),
        (U₁.filter (fun w₁ => f1 w₁ = y)).card * (U₂.filter (fun w₂ => f2 w₂ = s - y)).card := by
    have hpart : (U₁ ×ˢ U₂).filter (fun p => f1 p.1 + f2 p.2 = s) =
        (Finset.univ : Finset (ZMod (2 ^ M))).biUnion (fun y =>
          U₁.filter (fun w₁ => f1 w₁ = y) ×ˢ U₂.filter (fun w₂ => f2 w₂ = s - y)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · intro hp
        refine ⟨f1 p.1, ⟨hp.1.1, rfl⟩, ⟨hp.1.2, ?_⟩⟩
        rw [← hp.2]; ring
      · rintro ⟨y, ⟨hp1, hy1⟩, ⟨hp2, hy2⟩⟩
        refine ⟨⟨hp1, hp2⟩, ?_⟩
        rw [hy1, hy2]; ring
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun y _ => Finset.card_product _ _
    · intro y₁ _ y₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_product, Finset.mem_filter] at hp1 hp2
      exact hne (hp1.1.2.symm.trans hp2.1.2)
  have hcntR : (((U₁ ×ˢ U₂).filter (fun p => f1 p.1 + f2 p.2 = s)).card : ℝ) =
      ∑ y : ZMod (2 ^ M),
        ((U₁.filter (fun w₁ => f1 w₁ = y)).card : ℝ) *
        ((U₂.filter (fun w₂ => f2 w₂ = s - y)).card : ℝ) := by
    exact_mod_cast hcnt
  unfold addGroupConv cutPrefixMeasure cutSuffixMeasure
  simp only [hU1, ↓reduceIte, hU2]
  rw [hcntR, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  push_cast
  ring

/-- **Cut-State 2-Carry Convex Mixture Domination (`0` Premises, `#493`):**
`tubeOutputMeasure (K₁ + K₂) M A U q` is dominated pointwise for all `q < 2^M` by the convex
mixture over `A₁` of `addGroupConv μ₁ μ₂ q + addGroupConv μ₁ μ₂ (q - 1)`. -/
theorem tubeOutputMeasure_le_two_carry_cut_state_conv (a_base W_strip : ℝ) (K₁ K₂ M A : ℕ)
    (hUne : (w113TubeStrip a_base W_strip (K₁ + K₂) A).Nonempty) :
    let U := w113TubeStrip a_base W_strip (K₁ + K₂) A
    let S_A1 := Finset.range (min K₁ A + 1)
    let lam : ℕ → ℝ := fun A₁ =>
      (((cutPrefixStrip a_base W_strip K₁ A₁).card *
        (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).card : ℕ) : ℝ) / (U.card : ℝ)
    let μ₁ : ℕ → ZMod (2 ^ M) → ℝ := fun A₁ =>
      cutPrefixMeasure K₁ K₂ M A₁ (cutPrefixStrip a_base W_strip K₁ A₁)
    let μ₂ : ℕ → ZMod (2 ^ M) → ℝ := fun A₁ =>
      cutSuffixMeasure K₂ M A₁ (A - A₁) (cutSuffixStrip a_base W_strip K₁ K₂ A A₁)
    (∀ A₁ ∈ S_A1, 0 ≤ lam A₁) ∧
    (∑ A₁ ∈ S_A1, lam A₁ = 1) ∧
    (∀ q < 2 ^ M, tubeOutputMeasure (K₁ + K₂) M A U q ≤
      ∑ A₁ ∈ S_A1, lam A₁ *
        (addGroupConv (μ₁ A₁) (μ₂ A₁) (q : ZMod (2 ^ M)) +
         addGroupConv (μ₁ A₁) (μ₂ A₁) ((q : ZMod (2 ^ M)) - 1))) := by
  intro U S_A1 lam μ₁ μ₂
  have hpart := w113TubeStrip_cut_state_cartesian_partition a_base W_strip K₁ K₂ A
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hUne.card_pos
  have hlam_nn : ∀ A₁ ∈ S_A1, 0 ≤ lam A₁ := fun A₁ _ => by dsimp [lam]; positivity
  have hlam_sum : ∑ A₁ ∈ S_A1, lam A₁ = 1 := by
    dsimp [lam]
    rw [← Finset.sum_div]
    have hcsum : (∑ A₁ ∈ S_A1, (((cutPrefixStrip a_base W_strip K₁ A₁).card *
        (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).card : ℕ) : ℝ)) = (U.card : ℝ) := by
      exact_mod_cast hpart.2.2.symm
    rw [hcsum, div_self hU_pos.ne']
  refine ⟨hlam_nn, hlam_sum, fun q hq => ?_⟩
  unfold tubeOutputMeasure
  rw [ite_eq_left_iff.mpr (fun h => (h ⟨hUne, hq⟩).elim)]
  let F := fun u : Fin (K₁ + K₂) → Bool =>
    zeroPadLiftVal (K₁ + K₂) M A (extendWord (K₁ + K₂) u) / 2 ^ (K₁ + K₂) = q
  let slice : ℕ → Finset (Fin (K₁ + K₂) → Bool) := fun A₁ =>
    (cutPrefixStrip a_base W_strip K₁ A₁ ×ˢ cutSuffixStrip a_base W_strip K₁ K₂ A A₁).image
      (fun p => concatWord K₁ K₂ p.1 p.2)
  have hcell_split : (U.filter F).card ≤ ∑ A₁ ∈ S_A1, ((slice A₁).filter F).card := by
    calc (U.filter F).card
        = ((S_A1.biUnion slice).filter F).card := by rw [← hpart.1]
      _ = (S_A1.biUnion (fun A₁ => (slice A₁).filter F)).card := by rw [Finset.filter_biUnion]
      _ ≤ ∑ A₁ ∈ S_A1, ((slice A₁).filter F).card := Finset.card_biUnion_le
  have hslice_le : ∀ A₁ ∈ S_A1,
      (((slice A₁).filter F).card : ℝ) / (U.card : ℝ) ≤
        lam A₁ * (addGroupConv (μ₁ A₁) (μ₂ A₁) (q : ZMod (2 ^ M)) +
          addGroupConv (μ₁ A₁) (μ₂ A₁) ((q : ZMod (2 ^ M)) - 1)) := by
    intro A₁ hA1
    let U₁ := cutPrefixStrip a_base W_strip K₁ A₁
    let U₂ := cutSuffixStrip a_base W_strip K₁ K₂ A A₁
    by_cases hU12 : U₁.Nonempty ∧ U₂.Nonempty
    · have hA1_le : A₁ ≤ A := by
        have hlt := Finset.mem_range.mp hA1; omega
      have hcard_le : ((slice A₁).filter F).card ≤
          ((U₁ ×ˢ U₂).filter (fun p =>
            cutPrefixCell K₁ K₂ M A₁ p.1 + cutSuffixCell K₂ M A₁ (A - A₁) p.2 = (q : ZMod (2 ^ M)))).card +
          ((U₁ ×ˢ U₂).filter (fun p =>
            cutPrefixCell K₁ K₂ M A₁ p.1 + cutSuffixCell K₂ M A₁ (A - A₁) p.2 = (q : ZMod (2 ^ M)) - 1)).card := by
        let G₀ := (U₁ ×ˢ U₂).filter (fun p =>
          cutPrefixCell K₁ K₂ M A₁ p.1 + cutSuffixCell K₂ M A₁ (A - A₁) p.2 = (q : ZMod (2 ^ M)))
        let G₁ := (U₁ ×ˢ U₂).filter (fun p =>
          cutPrefixCell K₁ K₂ M A₁ p.1 + cutSuffixCell K₂ M A₁ (A - A₁) p.2 = (q : ZMod (2 ^ M)) - 1)
        have hsub : (slice A₁).filter F ⊆ (G₀ ∪ G₁).image (fun p => concatWord K₁ K₂ p.1 p.2) := by
          intro u hu
          rcases Finset.mem_filter.mp hu with ⟨hu_sl, hu_F⟩
          rcases Finset.mem_image.mp hu_sl with ⟨⟨w₁, w₂⟩, hp, rfl⟩
          rcases Finset.mem_product.mp hp with ⟨hw1, hw2⟩
          have hA1_eq : onesTotal K₁ (extendWord K₁ w₁) = A₁ := (Finset.mem_filter.mp hw1).2
          have hA2_eq : onesTotal K₂ (extendWord K₂ w₂) = A - A₁ := (Finset.mem_filter.mp hw2).2
          have hcs := zeroPadLiftVal_concat_two_carry_split K₁ K₂ M w₁ w₂
          dsimp only at hcs
          rw [hA1_eq, hA2_eq, show A₁ + (A - A₁) = A by omega] at hcs
          rcases hcs with ⟨c, hc1, hceq⟩
          have hqZ : ((zeroPadLiftVal (K₁ + K₂) M A (extendWord (K₁ + K₂) (concatWord K₁ K₂ w₁ w₂)) /
              2 ^ (K₁ + K₂) : ℕ) : ZMod (2 ^ M)) = (q : ZMod (2 ^ M)) := by
            dsimp [F] at hu_F; rw [hu_F]
          rw [hqZ] at hceq
          refine Finset.mem_image.mpr ⟨(w₁, w₂), Finset.mem_union.mpr ?_, rfl⟩
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with hc0 | hc1'
          · left; refine Finset.mem_filter.mpr ⟨hp, ?_⟩
            rw [hc0, Nat.cast_zero, add_zero] at hceq; exact hceq.symm
          · right; refine Finset.mem_filter.mpr ⟨hp, ?_⟩
            rw [hc1', Nat.cast_one] at hceq
            exact eq_sub_of_add_eq hceq.symm
        calc ((slice A₁).filter F).card
            ≤ ((G₀ ∪ G₁).image (fun p => concatWord K₁ K₂ p.1 p.2)).card := Finset.card_le_card hsub
          _ ≤ (G₀ ∪ G₁).card := Finset.card_image_le
          _ ≤ G₀.card + G₁.card := Finset.card_union_le _ _
      have hcardR : (((slice A₁).filter F).card : ℝ) / (U.card : ℝ) ≤
          (((U₁ ×ˢ U₂).filter (fun p =>
            cutPrefixCell K₁ K₂ M A₁ p.1 + cutSuffixCell K₂ M A₁ (A - A₁) p.2 = (q : ZMod (2 ^ M)))).card : ℝ) / (U.card : ℝ) +
          (((U₁ ×ˢ U₂).filter (fun p =>
            cutPrefixCell K₁ K₂ M A₁ p.1 + cutSuffixCell K₂ M A₁ (A - A₁) p.2 = (q : ZMod (2 ^ M)) - 1)).card : ℝ) / (U.card : ℝ) := by
        have hcR : (((slice A₁).filter F).card : ℝ) ≤
            (((U₁ ×ˢ U₂).filter (fun p =>
              cutPrefixCell K₁ K₂ M A₁ p.1 + cutSuffixCell K₂ M A₁ (A - A₁) p.2 = (q : ZMod (2 ^ M)))).card : ℝ) +
            (((U₁ ×ˢ U₂).filter (fun p =>
              cutPrefixCell K₁ K₂ M A₁ p.1 + cutSuffixCell K₂ M A₁ (A - A₁) p.2 = (q : ZMod (2 ^ M)) - 1)).card : ℝ) := by
          exact_mod_cast hcard_le
        exact (div_le_div_of_nonneg_right hcR hU_pos.le).trans_eq (add_div _ _ _)
      have hconv0 := addGroupConv_cut_eq_pair_prob K₁ K₂ M A₁ (A - A₁) U₁ U₂ hU12.1 hU12.2 (q : ZMod (2 ^ M))
      have hconv1 := addGroupConv_cut_eq_pair_prob K₁ K₂ M A₁ (A - A₁) U₁ U₂ hU12.1 hU12.2 ((q : ZMod (2 ^ M)) - 1)
      have hU12_ne : ((U₁.card * U₂.card : ℕ) : ℝ) ≠ 0 := by
        have hpos : 0 < U₁.card * U₂.card := Nat.mul_pos hU12.1.card_pos hU12.2.card_pos
        exact (Nat.cast_pos.mpr hpos).ne'
      have heq_rhs : lam A₁ * (addGroupConv (μ₁ A₁) (μ₂ A₁) (q : ZMod (2 ^ M)) +
          addGroupConv (μ₁ A₁) (μ₂ A₁) ((q : ZMod (2 ^ M)) - 1)) =
          (((U₁ ×ˢ U₂).filter (fun p =>
            cutPrefixCell K₁ K₂ M A₁ p.1 + cutSuffixCell K₂ M A₁ (A - A₁) p.2 = (q : ZMod (2 ^ M)))).card : ℝ) / (U.card : ℝ) +
          (((U₁ ×ˢ U₂).filter (fun p =>
            cutPrefixCell K₁ K₂ M A₁ p.1 + cutSuffixCell K₂ M A₁ (A - A₁) p.2 = (q : ZMod (2 ^ M)) - 1)).card : ℝ) / (U.card : ℝ) := by
        dsimp only [lam, μ₁, μ₂]
        rw [hconv0, hconv1]
        dsimp only [U₁, U₂]
        have hU12_ne' : (((cutPrefixStrip a_base W_strip K₁ A₁).card *
            (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).card : ℕ) : ℝ) ≠ 0 := hU12_ne
        field_simp [hU12_ne', hU_pos.ne']
      linarith
    · have hemp : U₁.card * U₂.card = 0 := by
        rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at hU12
        rcases hU12 with h | h <;> simp [h]
      have hsl_emp : slice A₁ = ∅ := by
        dsimp [slice, U₁, U₂] at *
        rw [Finset.image_eq_empty, Finset.product_eq_empty]
        rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at hU12
        exact hU12
      dsimp [lam]
      have hemp' : ((cutPrefixStrip a_base W_strip K₁ A₁).card : ℝ) *
          ((cutSuffixStrip a_base W_strip K₁ K₂ A A₁).card : ℝ) = 0 := by
        exact_mod_cast hemp
      rw [hsl_emp, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, zero_div]
      push_cast
      rw [hemp', zero_div, zero_mul]
  calc ((U.filter F).card : ℝ) / (U.card : ℝ)
      ≤ (∑ A₁ ∈ S_A1, (((slice A₁).filter F).card : ℝ)) / (U.card : ℝ) := by
          exact div_le_div_of_nonneg_right (by exact_mod_cast hcell_split) hU_pos.le
    _ = ∑ A₁ ∈ S_A1, (((slice A₁).filter F).card : ℝ) / (U.card : ℝ) := Finset.sum_div _ _ _
    _ ≤ ∑ A₁ ∈ S_A1, lam A₁ *
          (addGroupConv (μ₁ A₁) (μ₂ A₁) (q : ZMod (2 ^ M)) +
           addGroupConv (μ₁ A₁) (μ₂ A₁) ((q : ZMod (2 ^ M)) - 1)) := Finset.sum_le_sum hslice_le

/-- **Half-Precision `W = 113` Point-Ball Discharge (`0` Premises, `#487` → `#493`):**
Whenever every non-empty `(A₁, A - A₁)` cut slice obeys `‖μ₁‖₂ · ‖μ₂‖₂ ≤ (C_pb / 2) * (1 / |U| + 1 / 2^M)`
(the half-precision regime `2^M ≤ |U|^{1/2}`), `tubeOutputMeasure` obeys the `#481` point-ball cap. -/
theorem w113_half_precision_point_ball_discharge (a_base W_strip C_pb : ℝ) (K₁ K₂ M A : ℕ)
    (hUne : (w113TubeStrip a_base W_strip (K₁ + K₂) A).Nonempty)
    (hl2 : ∀ A₁ ∈ Finset.range (min K₁ A + 1),
      Real.sqrt (∑ y : ZMod (2 ^ M),
        cutPrefixMeasure K₁ K₂ M A₁ (cutPrefixStrip a_base W_strip K₁ A₁) y ^ 2) *
      Real.sqrt (∑ z : ZMod (2 ^ M),
        cutSuffixMeasure K₂ M A₁ (A - A₁) (cutSuffixStrip a_base W_strip K₁ K₂ A A₁) z ^ 2) ≤
      (C_pb / 2) * (1 / ((w113TubeStrip a_base W_strip (K₁ + K₂) A).card : ℝ) + 1 / (2 : ℝ) ^ M)) :
    let U := w113TubeStrip a_base W_strip (K₁ + K₂) A
    ∀ q < 2 ^ M, tubeOutputMeasure (K₁ + K₂) M A U q ≤
      C_pb * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M) := by
  intro U q hq
  have hdom := tubeOutputMeasure_le_two_carry_cut_state_conv a_base W_strip K₁ K₂ M A hUne
  dsimp only at hdom
  have hq_le := hdom.2.2 q hq
  have hconv_eq : ∀ (f g : ZMod (2 ^ M) → ℝ) (x : ZMod (2 ^ M)),
      addGroupConv f g x = twistedAddConv ((1 : (ZMod (2 ^ M))ˣ) : ZMod (2 ^ M)) f g x := by
    intro f g x; unfold addGroupConv twistedAddConv; simp
  have hterm : ∀ A₁ ∈ Finset.range (min K₁ A + 1),
      ((cutPrefixStrip a_base W_strip K₁ A₁).card *
        (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).card : ℝ) / (U.card : ℝ) *
        (addGroupConv (cutPrefixMeasure K₁ K₂ M A₁ (cutPrefixStrip a_base W_strip K₁ A₁))
          (cutSuffixMeasure K₂ M A₁ (A - A₁) (cutSuffixStrip a_base W_strip K₁ K₂ A A₁)) (q : ZMod (2 ^ M)) +
         addGroupConv (cutPrefixMeasure K₁ K₂ M A₁ (cutPrefixStrip a_base W_strip K₁ A₁))
          (cutSuffixMeasure K₂ M A₁ (A - A₁) (cutSuffixStrip a_base W_strip K₁ K₂ A A₁)) ((q : ZMod (2 ^ M)) - 1)) ≤
      ((cutPrefixStrip a_base W_strip K₁ A₁).card *
        (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).card : ℝ) / (U.card : ℝ) *
        (C_pb * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M)) := by
    intro A₁ hA1
    have hsm0 := (twistedAddConv_linf_le_l2_mul_l2 (1 : (ZMod (2 ^ M))ˣ)
      (cutPrefixMeasure K₁ K₂ M A₁ (cutPrefixStrip a_base W_strip K₁ A₁))
      (cutSuffixMeasure K₂ M A₁ (A - A₁) (cutSuffixStrip a_base W_strip K₁ K₂ A A₁))
      (q : ZMod (2 ^ M))).2
    have hsm1 := (twistedAddConv_linf_le_l2_mul_l2 (1 : (ZMod (2 ^ M))ˣ)
      (cutPrefixMeasure K₁ K₂ M A₁ (cutPrefixStrip a_base W_strip K₁ A₁))
      (cutSuffixMeasure K₂ M A₁ (A - A₁) (cutSuffixStrip a_base W_strip K₁ K₂ A A₁))
      ((q : ZMod (2 ^ M)) - 1)).2
    rw [← hconv_eq] at hsm0 hsm1
    have h1 := (le_abs_self _).trans (hsm0.trans (hl2 A₁ hA1))
    have h2 := (le_abs_self _).trans (hsm1.trans (hl2 A₁ hA1))
    have hadd : addGroupConv (cutPrefixMeasure K₁ K₂ M A₁ (cutPrefixStrip a_base W_strip K₁ A₁))
        (cutSuffixMeasure K₂ M A₁ (A - A₁) (cutSuffixStrip a_base W_strip K₁ K₂ A A₁)) (q : ZMod (2 ^ M)) +
      addGroupConv (cutPrefixMeasure K₁ K₂ M A₁ (cutPrefixStrip a_base W_strip K₁ A₁))
        (cutSuffixMeasure K₂ M A₁ (A - A₁) (cutSuffixStrip a_base W_strip K₁ K₂ A A₁)) ((q : ZMod (2 ^ M)) - 1) ≤
      C_pb * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M) := by linarith
    exact mul_le_mul_of_nonneg_left hadd (by exact_mod_cast hdom.1 A₁ hA1)
  have hsum_le := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul] at hsum_le
  have hlam : ∑ A₁ ∈ Finset.range (min K₁ A + 1),
      (((cutPrefixStrip a_base W_strip K₁ A₁).card *
        (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).card : ℕ) : ℝ) / (U.card : ℝ) = 1 := hdom.2.1
  have hlamR : ∑ A₁ ∈ Finset.range (min K₁ A + 1),
      ((cutPrefixStrip a_base W_strip K₁ A₁).card *
        (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).card : ℝ) / (U.card : ℝ) = 1 := by
    simpa using hlam
  rw [hlamR, one_mul] at hsum_le
  exact hq_le.trans (by simpa using hsum_le)

/-- **Principal Declaration `#493` (`Track 71A`: Concrete `W = 113` Cut-State Cartesian
Factorisation, 2-Carry-Bit `ZMod (2^M)` Convolution Split, & Half-Precision Discharge):** -/
theorem w113_cut_state_cartesian_factorization_and_two_carry_convolution :
    (∀ (a_base W_strip : ℝ) (K₁ K₂ A : ℕ),
      let U := w113TubeStrip a_base W_strip (K₁ + K₂) A
      let S_A1 := Finset.range (min K₁ A + 1)
      let slice : ℕ → Finset (Fin (K₁ + K₂) → Bool) := fun A₁ =>
        (cutPrefixStrip a_base W_strip K₁ A₁ ×ˢ cutSuffixStrip a_base W_strip K₁ K₂ A A₁).image
          (fun p => concatWord K₁ K₂ p.1 p.2)
      U = S_A1.biUnion slice ∧
      (S_A1 : Set ℕ).PairwiseDisjoint slice ∧
      U.card = ∑ A₁ ∈ S_A1,
        (cutPrefixStrip a_base W_strip K₁ A₁).card * (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).card) ∧
    (∀ (K₁ K₂ M : ℕ) (w₁ : Fin K₁ → Bool) (w₂ : Fin K₂ → Bool),
      let w_full := extendWord (K₁ + K₂) (concatWord K₁ K₂ w₁ w₂)
      let A₁ := onesTotal K₁ (extendWord K₁ w₁)
      let A₂ := onesTotal K₂ (extendWord K₂ w₂)
      ∃ c : ℕ, c ≤ 1 ∧
        ((zeroPadLiftVal (K₁ + K₂) M (A₁ + A₂) w_full / 2 ^ (K₁ + K₂) : ℕ) : ZMod (2 ^ M)) =
          cutPrefixCell K₁ K₂ M A₁ w₁ + cutSuffixCell K₂ M A₁ A₂ w₂ + (c : ZMod (2 ^ M))) ∧
    (∀ (a_base W_strip : ℝ) (K₁ K₂ M A : ℕ),
      (w113TubeStrip a_base W_strip (K₁ + K₂) A).Nonempty →
      let U := w113TubeStrip a_base W_strip (K₁ + K₂) A
      let S_A1 := Finset.range (min K₁ A + 1)
      let lam : ℕ → ℝ := fun A₁ =>
        (((cutPrefixStrip a_base W_strip K₁ A₁).card *
          (cutSuffixStrip a_base W_strip K₁ K₂ A A₁).card : ℕ) : ℝ) / (U.card : ℝ)
      let μ₁ : ℕ → ZMod (2 ^ M) → ℝ := fun A₁ =>
        cutPrefixMeasure K₁ K₂ M A₁ (cutPrefixStrip a_base W_strip K₁ A₁)
      let μ₂ : ℕ → ZMod (2 ^ M) → ℝ := fun A₁ =>
        cutSuffixMeasure K₂ M A₁ (A - A₁) (cutSuffixStrip a_base W_strip K₁ K₂ A A₁)
      (∀ A₁ ∈ S_A1, 0 ≤ lam A₁) ∧
      (∑ A₁ ∈ S_A1, lam A₁ = 1) ∧
      (∀ q < 2 ^ M, tubeOutputMeasure (K₁ + K₂) M A U q ≤
        ∑ A₁ ∈ S_A1, lam A₁ *
          (addGroupConv (μ₁ A₁) (μ₂ A₁) (q : ZMod (2 ^ M)) +
           addGroupConv (μ₁ A₁) (μ₂ A₁) ((q : ZMod (2 ^ M)) - 1)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a_base W_strip K₁ K₂ A
    exact w113TubeStrip_cut_state_cartesian_partition a_base W_strip K₁ K₂ A
  · intro K₁ K₂ M w₁ w₂
    exact zeroPadLiftVal_concat_two_carry_split K₁ K₂ M w₁ w₂
  · intro a_base W_strip K₁ K₂ M A hUne
    exact tubeOutputMeasure_le_two_carry_cut_state_conv a_base W_strip K₁ K₂ M A hUne

end CollatzAnalytic.W113CutStateCartesianFactorizationAndTwoCarryConvolutionCore

-- APAF Bioinformatics | W113CutStateCartesianFactorizationAndTwoCarryConvolutionCore.lean | Approved | 2026-12-16
