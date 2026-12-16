/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.LocalizedDefectFoundations
import CollatzAnalytic.W113ThreeAdicFejerBohrKernelDualityCore

/-!
# Fixed-Ones `wordC` Injectivity, Strip Ceiling `< 3 A * 3^A`, & `3`-Adic `L²` Cap (`Track 74C`, `#507`)

Closes the minor-arc diagonal term `2 * δ * ∑_r ν_U(r)²` in Track 74B up to a single `O(A)`
factor unconditionally:

1. **Exact Fixed-Ones `wordC` Injectivity (`0` Premises):**
   Using `fixed_weight_wordC_injective_and_window_bound`, `u ↦ wordC K (extendWord K u)` is
   globally injective on fixed-`A` words `Fin K → Bool`.
2. **Universal Strip `wordC` Ceiling (`0` Premises):**
   On any strip `w113TubeStrip a_base W_strip K A` with `W_strip < 2`, `t = 0` pins
   `-W_strip ≤ a_base ≤ 0`, forcing `2^k < 9 * 3^a` at every `1`-step and yielding
   `wordC K (extendWord K u) < 3 * A * 3^A` for `1 ≤ A` (and `≤ 3 * A * 3^A` unconditionally).
3. **`O(A / |U|)` `3`-Adic `L²` Cap & Minor-Arc Discharge (`0` Premises):**
   Every residue class `r : ZMod (3^A)` has fibre cardinality at most `3 * A` (`1 ≤ A`), forcing
   `∑_r ν_U(r)² ≤ 3 * A / |U|` and reducing `#506`'s shifted-autocorrelation bound to
   `10 / 2^M + 6 * A / |U|` plus the Bohr major-arc Fourier sum.
-/

namespace CollatzAnalytic.W113ThreeAdicWordCInjectivityAndDiagonalL2CapCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SpitzerBallotCore
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.LocalizedChristoffelDefectFiniteness
open CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase
open CollatzAnalytic.FalconerDyadicRieszEnergyAndFrostmanCollisionCore
open CollatzAnalytic.W113TubeFrostmanPointBallAndPrefixRadixDischargeCore
open CollatzAnalytic.W113CutStateCartesianFactorizationAndTwoCarryConvolutionCore
open CollatzAnalytic.W113TwoAdicToThreeAdicPrefixAdditiveEnergyBridgeCore
open CollatzAnalytic.W113DE0163FourierSpikeBarrierAndDirectTwoToThreeAdicL2DualityCore
open CollatzAnalytic.W113ThreeAdicFejerBohrKernelDualityCore

private instance instNeZeroThreePowWC (n : ℕ) : NeZero (3 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 3) n)⟩

/-! ## 1. Fixed-Ones `wordC` Injectivity & Strip Height Ceiling (`0` Premises) -/

/-- **Fixed-Ones `wordC` Injectivity (`0` Premises, `#507`):**
`u ↦ wordC K (extendWord K u)` is injective on words `Fin K → Bool` with equal `onesTotal K`. -/
theorem wordC_injective_on_fixed_ones (K A : ℕ) (u v : Fin K → Bool)
    (hu : onesTotal K (extendWord K u) = A) (hv : onesTotal K (extendWord K v) = A)
    (hwc : wordC K (extendWord K u) = wordC K (extendWord K v)) :
    u = v := by
  have hagree := (fixed_weight_wordC_injective_and_window_bound).1 K
    (extendWord K u) (extendWord K v) (by rw [hu, hv]) hwc
  ext i
  have hi := hagree i.1 i.isLt
  simpa [extendWord, i.isLt] using hi

lemma inFixedStrip_t0_bounds {α a_base W_strip : ℝ} {K : ℕ} {u : Fin K → Bool}
    (hstrip : inFixedStrip α a_base W_strip K u) :
    -W_strip ≤ a_base ∧ a_base ≤ 0 := by
  have h0 := hstrip 0 (Nat.zero_le K)
  have hf0 : finOnesPrefix 0 u = 0 := by
    unfold finOnesPrefix
    simp
  rw [hf0] at h0
  simp only [Nat.cast_zero, zero_mul, sub_zero] at h0
  constructor <;> linarith [h0.1, h0.2]

private lemma onesTotal_extendWord_le (k K : ℕ) (hk : k ≤ K) (u : Fin K → Bool) :
    onesTotal k (extendWord K u) = finOnesPrefix k u := by
  unfold onesTotal finOnesPrefix
  refine Finset.card_bij (fun i hi => ⟨i, Nat.lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) hk⟩)
    ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.1, by simpa [extendWord, Nat.lt_of_lt_of_le hi.1 hk] using hi.2⟩
  · intro _ _ _ _ h; exact congrArg Fin.val h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj.1, ?_⟩, rfl⟩
    simpa [extendWord, j.isLt] using hj.2

private lemma w113TubeStrip_wordC_prefix_bound (a_base W_strip : ℝ) (hW2 : W_strip < 2)
    (K : ℕ) (u : Fin K → Bool) (hstrip : inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip K u) :
    ∀ k : ℕ, k ≤ K →
      wordC k (extendWord K u) ≤ 3 * onesTotal k (extendWord K u) * 3 ^ onesTotal k (extendWord K u) ∧
      (1 ≤ onesTotal k (extendWord K u) →
        wordC k (extendWord K u) < 3 * onesTotal k (extendWord K u) * 3 ^ onesTotal k (extendWord K u)) := by
  have ht0 := inFixedStrip_t0_bounds hstrip
  intro k
  induction k with
  | zero =>
      intro _
      simp [wordC, onesTotal]
  | succ k ih =>
      intro hk1
      have hk : k ≤ K := by omega
      obtain ⟨ih_le, _⟩ := ih hk
      rw [wordC_succ, onesTotal_succ]
      cases hbit : extendWord K u k
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        refine ⟨ih_le, fun ha => ?_⟩
        by_cases ha0 : onesTotal k (extendWord K u) = 0
        · omega
        · exact (ih hk).2 (by omega)
      · simp only [↓reduceIte]
        set a := onesTotal k (extendWord K u)
        have ha_fin : finOnesPrefix k u = a := (onesTotal_extendWord_le k K hk u).symm
        have hsk := (hstrip k hk).1
        rw [ha_fin] at hsk
        have hdrift_lt : (k : ℝ) * (Real.log 2 / Real.log 3) < (a : ℝ) + 2 := by
          linarith [ht0.1, hW2, hsk]
        have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
        have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hmul_log : (k : ℝ) * Real.log 2 < ((a + 2 : ℕ) : ℝ) * Real.log 3 := by
          have hm := mul_lt_mul_of_pos_right hdrift_lt hl3_pos
          have heqL : ((k : ℝ) * (Real.log 2 / Real.log 3)) * Real.log 3 = (k : ℝ) * Real.log 2 := by
            field_simp [hl3_pos.ne']
          have hcastR : ((a + 2 : ℕ) : ℝ) = (a : ℝ) + 2 := by push_cast; ring
          rw [heqL, ← hcastR] at hm
          exact hm
        have hpow2 : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
          conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          rw [← Real.exp_nat_mul, mul_comm]
        have hpow3 : (3 : ℝ) ^ (a + 2) = Real.exp (((a + 2 : ℕ) : ℝ) * Real.log 3) := by
          conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3)]
          rw [← Real.exp_nat_mul, mul_comm]
        have hexp_lt : (2 : ℝ) ^ k < (3 : ℝ) ^ (a + 2) := by
          rw [hpow2, hpow3]
          exact Real.exp_lt_exp.mpr hmul_log
        have hnat_lt : 2 ^ k < 3 * 3 ^ (a + 1) := by
          have hpowR : (3 : ℝ) ^ (a + 2) = 3 * (3 : ℝ) ^ (a + 1) := by
            rw [show a + 2 = (a + 1) + 1 by omega, pow_succ]; ring
          rw [hpowR] at hexp_lt
          exact_mod_cast (by simpa using hexp_lt : ((2 ^ k : ℕ) : ℝ) < ((3 * 3 ^ (a + 1) : ℕ) : ℝ))
        have h3_le : 3 * wordC k (extendWord K u) ≤ 3 * a * 3 ^ (a + 1) := by
          calc 3 * wordC k (extendWord K u)
              ≤ 3 * (3 * a * 3 ^ a) := Nat.mul_le_mul_left 3 ih_le
            _ = 3 * a * 3 ^ (a + 1) := by rw [pow_succ]; ring
        have hstrict : 3 * wordC k (extendWord K u) + 2 ^ k < 3 * (a + 1) * 3 ^ (a + 1) := by
          calc 3 * wordC k (extendWord K u) + 2 ^ k
              < 3 * a * 3 ^ (a + 1) + 3 * 3 ^ (a + 1) := Nat.add_lt_add_of_le_of_lt h3_le hnat_lt
            _ = 3 * (a + 1) * 3 ^ (a + 1) := by ring
        exact ⟨hstrict.le, fun _ => hstrict⟩

/-- **Universal Strip `wordC` Ceiling (`0` Premises, `#507`):**
For `W_strip < 2`, every `u ∈ w113TubeStrip a_base W_strip K A` satisfies
`wordC K (extendWord K u) ≤ 3 * A * 3^A`, and strictly `< 3 * A * 3^A` whenever `1 ≤ A`. -/
theorem w113TubeStrip_wordC_lt_three_mul_A_mul_three_pow (a_base W_strip : ℝ) (hW2 : W_strip < 2)
    (K A : ℕ) (u : Fin K → Bool) (hu : u ∈ w113TubeStrip a_base W_strip K A) :
    wordC K (extendWord K u) ≤ 3 * A * 3 ^ A ∧
      (1 ≤ A → wordC K (extendWord K u) < 3 * A * 3 ^ A) := by
  have huf := Finset.mem_filter.mp hu
  have hstrip := (Finset.mem_filter.mp huf.1).2
  have hones := huf.2
  have hbd := w113TubeStrip_wordC_prefix_bound a_base W_strip hW2 K u hstrip K le_rfl
  rw [hones] at hbd
  exact hbd

/-! ## 2. `O(A / |U|)` `3`-Adic `L²` Cap & Minor-Arc Discharge (`0` Premises) -/

/-- **Residue-Fibre Multiplicity Cap (`0` Premises, `#507`):**
For `W_strip < 2` and `1 ≤ A`, every `mod 3^A` residue fibre inside `w113TubeStrip` has
cardinality at most `3 * A`. -/
theorem w113TubeStrip_three_adic_fibre_card_le (a_base W_strip : ℝ) (hW2 : W_strip < 2)
    (K A : ℕ) (hA : 1 ≤ A) (r : ZMod (3 ^ A)) :
    let U := w113TubeStrip a_base W_strip K A
    (U.filter (fun u => (wordC K (extendWord K u) : ZMod (3 ^ A)) = r)).card ≤ 3 * A := by
  intro U
  let F := U.filter (fun u => (wordC K (extendWord K u) : ZMod (3 ^ A)) = r)
  let qmap : (Fin K → Bool) → ℕ := fun u => wordC K (extendWord K u) / 3 ^ A
  have hmaps : Set.MapsTo qmap (F : Set (Fin K → Bool)) (Finset.range (3 * A) : Set ℕ) := by
    intro u hu
    have huf := Finset.mem_filter.mp (Finset.mem_coe.mp hu)
    have hlt := (w113TubeStrip_wordC_lt_three_mul_A_mul_three_pow a_base W_strip hW2 K A u huf.1).2 hA
    have hq_lt : qmap u < 3 * A := by
      dsimp [qmap]
      exact Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hlt)
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr hq_lt)
  have hinj : Set.InjOn qmap (F : Set (Fin K → Bool)) := by
    intro u hu v hv heq
    have huf := Finset.mem_filter.mp (Finset.mem_coe.mp hu)
    have hvf := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
    have hmod_eq : wordC K (extendWord K u) % 3 ^ A = wordC K (extendWord K v) % 3 ^ A := by
      have hcast : ((wordC K (extendWord K u) : ℕ) : ZMod (3 ^ A)) =
          ((wordC K (extendWord K v) : ℕ) : ZMod (3 ^ A)) := huf.2.trans hvf.2.symm
      have hv1 := congrArg ZMod.val hcast
      simpa [ZMod.val_natCast] using hv1
    have hwc_eq : wordC K (extendWord K u) = wordC K (extendWord K v) := by
      calc wordC K (extendWord K u)
          = 3 ^ A * qmap u + wordC K (extendWord K u) % 3 ^ A :=
            (Nat.div_add_mod _ _).symm
        _ = 3 ^ A * qmap v + wordC K (extendWord K v) % 3 ^ A := by rw [heq, hmod_eq]
        _ = wordC K (extendWord K v) := Nat.div_add_mod _ _
    have hu_ones := (Finset.mem_filter.mp huf.1).2
    have hv_ones := (Finset.mem_filter.mp hvf.1).2
    exact wordC_injective_on_fixed_ones K A u v hu_ones hv_ones hwc_eq
  exact (Finset.card_le_card_of_injOn qmap hmaps hinj).trans_eq (Finset.card_range _)

/-- **Unconditional `O(A / |U|)` `3`-Adic `L²` Cap (`0` Premises, `#507`):**
When `W_strip < 2` and `1 ≤ A`, `∑_r ν_U(r)² ≤ 3 * A / |U|` for `ν_U = wordCThreeAdicMeasure K A U`. -/
theorem w113TubeStrip_three_adic_l2_le_three_A_div_card (a_base W_strip : ℝ) (hW2 : W_strip < 2)
    (K A : ℕ) (hA : 1 ≤ A) (hUne : (w113TubeStrip a_base W_strip K A).Nonempty) :
    let U := w113TubeStrip a_base W_strip K A
    ∑ r : ZMod (3 ^ A), wordCThreeAdicMeasure K A U r ^ 2 ≤ 3 * (A : ℝ) / (U.card : ℝ) := by
  intro U
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hUne.card_pos
  have hU_ne : (U.card : ℝ) ≠ 0 := hU_pos.ne'
  have hpart : ∑ r : ZMod (3 ^ A),
      (U.filter (fun u => (wordC K (extendWord K u) : ZMod (3 ^ A)) = r)).card = U.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun ⟨_, hu, _⟩ => hu, fun hu => ⟨_, hu, rfl⟩⟩
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro u hu1 hu2
      rw [Finset.mem_filter] at hu1 hu2
      exact hne (hu1.2.symm.trans hu2.2)
  have hpt : ∀ r : ZMod (3 ^ A), wordCThreeAdicMeasure K A U r ^ 2 ≤
      (3 * (A : ℝ) / (U.card : ℝ)) * wordCThreeAdicMeasure K A U r := fun r => by
    have hcard_le : ((U.filter (fun u => (wordC K (extendWord K u) : ZMod (3 ^ A)) = r)).card : ℝ) ≤
        3 * (A : ℝ) := by
      exact_mod_cast w113TubeStrip_three_adic_fibre_card_le a_base W_strip hW2 K A hA r
    have hν_eq : wordCThreeAdicMeasure K A U r =
        ((U.filter (fun u => (wordC K (extendWord K u) : ZMod (3 ^ A)) = r)).card : ℝ) / (U.card : ℝ) := by
      unfold wordCThreeAdicMeasure
      exact ite_eq_left_iff.mpr fun h => (h hUne).elim
    have hν_le : wordCThreeAdicMeasure K A U r ≤ 3 * (A : ℝ) / (U.card : ℝ) := by
      rw [hν_eq]; exact div_le_div_of_nonneg_right hcard_le hU_pos.le
    have hν_nn : 0 ≤ wordCThreeAdicMeasure K A U r := by
      rw [hν_eq]; positivity
    rw [sq, mul_comm (3 * (A : ℝ) / (U.card : ℝ)) _]
    exact mul_le_mul_of_nonneg_left hν_le hν_nn
  have hsum_ν : ∑ r : ZMod (3 ^ A), wordCThreeAdicMeasure K A U r = 1 := by
    have hrw : ∀ r : ZMod (3 ^ A), wordCThreeAdicMeasure K A U r =
        ((U.filter (fun u => (wordC K (extendWord K u) : ZMod (3 ^ A)) = r)).card : ℝ) / (U.card : ℝ) := by
      intro r; unfold wordCThreeAdicMeasure
      exact ite_eq_left_iff.mpr fun h => (h hUne).elim
    simp_rw [hrw, ← Finset.sum_div]
    have hR : ∑ r : ZMod (3 ^ A),
        ((U.filter (fun u => (wordC K (extendWord K u) : ZMod (3 ^ A)) = r)).card : ℝ) = (U.card : ℝ) := by
      exact_mod_cast hpart
    rw [hR, div_self hU_ne]
  calc ∑ r : ZMod (3 ^ A), wordCThreeAdicMeasure K A U r ^ 2
      ≤ ∑ r : ZMod (3 ^ A), (3 * (A : ℝ) / (U.card : ℝ)) * wordCThreeAdicMeasure K A U r :=
        Finset.sum_le_sum fun r _ => hpt r
    _ = (3 * (A : ℝ) / (U.card : ℝ)) * ∑ r : ZMod (3 ^ A), wordCThreeAdicMeasure K A U r :=
        (Finset.mul_sum _ _ _).symm
    _ = 3 * (A : ℝ) / (U.card : ℝ) := by rw [hsum_ν, mul_one]

/-- **Fejér Bohr Reduction with Explicit `O(A / |U|)` Minor-Arc Closure (`0` Premises, `#507`):**
Combines `#505`, `#506`, and `w113TubeStrip_three_adic_l2_le_three_A_div_card` (`δ = 1`):
`dyadicL2CollisionEnergy ≤ 10 / 2^M + 6 * A / |U| + (2 / 3^A) ∑_{η ∈ B(1)} ‖ν̂(η)‖² F_T(η)`. -/
theorem w113TubeStrip_dyadic_l2_le_fejer_bohr_with_three_A_minor (a_base W_strip : ℝ)
    (hW2 : W_strip < 2) (K M A : ℕ) (hA : 1 ≤ A) (h2M_le_3A : 2 ^ M ≤ 3 ^ A)
    (hUne : (w113TubeStrip a_base W_strip K A).Nonempty) :
    let U := w113TubeStrip a_base W_strip K A
    let T_bound : ℕ := (2 * 3 ^ A) / 2 ^ M
    let s : ZMod (3 ^ A) := ((2 ^ (K + M) : ℕ) : ZMod (3 ^ A))
    let ν := wordCThreeAdicMeasure K A U
    let B : Finset (ZMod (3 ^ A)) :=
      (Finset.univ.erase (0 : ZMod (3 ^ A))).filter (fun η => 1 < fejerBohrKernel (3 ^ A) T_bound s η)
    dyadicL2CollisionEnergy (tubeOutputMeasure K M A U) M ≤
      10 / (2 : ℝ) ^ M + 6 * (A : ℝ) / (U.card : ℝ) +
        (2 / (3 : ℝ) ^ A) * ∑ η ∈ B, ‖zmodFT (3 ^ A) ν η‖ ^ 2 * fejerBohrKernel (3 ^ A) T_bound s η := by
  intro U T_bound s ν B
  have hU_ones : ∀ u ∈ U, onesTotal K (extendWord K u) = A :=
    fun u hu => (Finset.mem_filter.mp hu).2
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hUne.card_pos
  have hU_ne : (U.card : ℝ) ≠ 0 := hU_pos.ne'
  have hν_nn : ∀ r : ZMod (3 ^ A), 0 ≤ ν r := fun r => by
    dsimp [ν, wordCThreeAdicMeasure]; split_ifs <;> positivity
  have hpart : ∑ r : ZMod (3 ^ A),
      (U.filter (fun u => (wordC K (extendWord K u) : ZMod (3 ^ A)) = r)).card = U.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun ⟨_, hu, _⟩ => hu, fun hu => ⟨_, hu, rfl⟩⟩
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro u hu1 hu2
      rw [Finset.mem_filter] at hu1 hu2
      exact hne (hu1.2.symm.trans hu2.2)
  have hν_sum : ∑ r : ZMod (3 ^ A), ν r = 1 := by
    have hrw : ∀ r : ZMod (3 ^ A), ν r =
        ((U.filter (fun u => (wordC K (extendWord K u) : ZMod (3 ^ A)) = r)).card : ℝ) / (U.card : ℝ) := by
      intro r; dsimp [ν, wordCThreeAdicMeasure]
      exact ite_eq_left_iff.mpr fun h => (h hUne).elim
    simp_rw [hrw, ← Finset.sum_div]
    have hR : ∑ r : ZMod (3 ^ A),
        ((U.filter (fun u => (wordC K (extendWord K u) : ZMod (3 ^ A)) = r)).card : ℝ) = (U.card : ℝ) := by
      exact_mod_cast hpart
    rw [hR, div_self hU_ne]
  have h1 := tubeOutputMeasure_l2_le_three_adic_shifted_autocorr K M A U hUne hU_ones
  have h2 := fejer_bohr_minor_major_split K M A h2M_le_3A ν hν_nn hν_sum (δ := 1) (by norm_num)
  have h3 := w113TubeStrip_three_adic_l2_le_three_A_div_card a_base W_strip hW2 K A hA hUne
  have hmin : 2 * (1 : ℝ) * ∑ r : ZMod (3 ^ A), ν r ^ 2 ≤ 6 * (A : ℝ) / (U.card : ℝ) := by
    calc 2 * (1 : ℝ) * ∑ r : ZMod (3 ^ A), ν r ^ 2
        ≤ 2 * 1 * (3 * (A : ℝ) / (U.card : ℝ)) := mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = 6 * (A : ℝ) / (U.card : ℝ) := by ring
  dsimp only at h1 h2 h3
  linarith

/-- **Principal Declaration `#507` (`Track 74C`: `wordC` Injectivity, `< 3 A * 3^A` Ceiling, & `3`-Adic `L²` Cap):** -/
theorem w113_three_adic_wordC_injectivity_and_diagonal_l2_cap :
    (∀ (K A : ℕ) (u v : Fin K → Bool),
      onesTotal K (extendWord K u) = A → onesTotal K (extendWord K v) = A →
      wordC K (extendWord K u) = wordC K (extendWord K v) → u = v) ∧
    (∀ (a_base W_strip : ℝ), W_strip < 2 → ∀ (K A : ℕ) (u : Fin K → Bool),
      u ∈ w113TubeStrip a_base W_strip K A →
      wordC K (extendWord K u) ≤ 3 * A * 3 ^ A ∧
        (1 ≤ A → wordC K (extendWord K u) < 3 * A * 3 ^ A)) ∧
    (∀ (a_base W_strip : ℝ), W_strip < 2 → ∀ (K A : ℕ), 1 ≤ A →
      ∀ r : ZMod (3 ^ A),
        ((w113TubeStrip a_base W_strip K A).filter
          (fun u => (wordC K (extendWord K u) : ZMod (3 ^ A)) = r)).card ≤ 3 * A) ∧
    (∀ (a_base W_strip : ℝ), W_strip < 2 → ∀ (K A : ℕ), 1 ≤ A →
      (w113TubeStrip a_base W_strip K A).Nonempty →
      ∑ r : ZMod (3 ^ A), wordCThreeAdicMeasure K A (w113TubeStrip a_base W_strip K A) r ^ 2 ≤
        3 * (A : ℝ) / ((w113TubeStrip a_base W_strip K A).card : ℝ)) :=
  ⟨wordC_injective_on_fixed_ones,
   fun a W hW K A u hu => w113TubeStrip_wordC_lt_three_mul_A_mul_three_pow a W hW K A u hu,
   fun a W hW K A hA r => w113TubeStrip_three_adic_fibre_card_le a W hW K A hA r,
   fun a W hW K A hA hUne => w113TubeStrip_three_adic_l2_le_three_A_div_card a W hW K A hA hUne⟩

end CollatzAnalytic.W113ThreeAdicWordCInjectivityAndDiagonalL2CapCore

-- APAF Bioinformatics | W113ThreeAdicWordCInjectivityAndDiagonalL2CapCore.lean | Approved | 2026-12-17
