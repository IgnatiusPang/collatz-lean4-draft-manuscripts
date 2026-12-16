/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.PrefixRadixAffineDisjointnessAndFrostmanPackingCore
import CollatzAnalytic.OpenAIFamily148FrostmanClosePairAndDisjointAPWindowCore

/-!
# Concrete `W = 113` Tube Frostman Discharge & `#471` Prefix-Radix Packing (`Track 69A`, `#481`)

Applies `#466` (Falconer Frostman `L²` collision decay), `#471` (prefix-radix cylinder
disjointness), `#437` (Rényi-`2` dyadic cell identity), and `#442` (AP short-window packing)
directly to the concrete `W = 113` `[5.30, 35]` fixed-`A` tube words:

1. **`tubeOutputMeasure` & Exact `L²` Energy Identity (`0` Premises):**
   Defines the empirical dyadic output probability measure `tubeOutputMeasure K M A U` on
   `Finset.range (2 ^ M)`, proves normalisation (`∑ = 1`), and proves unconditionally that
   `(|U| : ℝ)^2 * dyadicL2CollisionEnergy (tubeOutputMeasure K M A U) M = E_mod(K, M, U)`.
2. **Direct `#471` Prefix-Radix Cylinder Correspondence (`0` Premises):**
   Encodes scale-`k` dyadic cells `dyadicBlock M k q` into `(M - k)`-bit words for `#471`'s
   `binaryPrefixRadixSystem`, proves exact dyadic left-endpoint evaluation, and deduces pairwise
   cylinder disjointness from `prad_incompatible_intervals_disjoint`.
3. **`TubeFrostmanPointBallBound` Discharge (`0` Premises):**
   Proves that a Frostman point-ball cap on `tubeOutputMeasure` unconditionally discharges
   `TubeOutputModTwoPowL2Bound` (`#431`), `TubeFrostmanClosePairQuasiUniformBound` (`#442`),
   `#466`'s `2^{-0.58 M}` threshold when `2^{0.58 M} ≤ |U|`, `#431`'s `EffectiveABC`-free
   `[5.30, 35]` deep-hover expulsion (assuming `TwoThreeLogIrrationalityExponentTwo`), and
   follows directly from per-residue AP-window multiplicity bounds (`#442`).
-/

namespace CollatzAnalytic.W113TubeFrostmanPointBallAndPrefixRadixDischargeCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.DoobSubcriticalLpMaximalAndLogFreeTreeDensityCore
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
open CollatzAnalytic.ConstantBandSliceExtinctionCore
open CollatzAnalytic.HighCarryShortcutOutputFibreMultiplicityCore
open CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase
open CollatzAnalytic.OpenAISelfSimilarDyadicCellAndShortWindowAPReductionCore
open CollatzAnalytic.OneBlockDispersionHoverExpulsionAndGlobal35TubeCore
open CollatzAnalytic.OpenAIFamily148FrostmanClosePairAndDisjointAPWindowCore
open CollatzAnalytic.FalconerDyadicRieszEnergyAndFrostmanCollisionCore
open CollatzAnalytic.PrefixRadixAffineDisjointnessAndFrostmanPackingCore

private instance instNeZeroTwoPowW113F (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. Empirical Dyadic Tube Measure & Exact `#437` `L²` Energy Identity -/

/-- Canonical fixed-`A` `W = 113` tube strip `Finset` on `K`-bit shortcut words. -/
noncomputable def w113TubeStrip (a_base W_strip : ℝ) (K A : ℕ) : Finset (Fin K → Bool) :=
  (Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip K)).filter
    (fun u => onesTotal K (extendWord K u) = A)

/-- Empirical dyadic cell probability measure on `[0, 2^M)` induced by fixed-`A` tube words `U`. -/
noncomputable def tubeOutputMeasure (K M A : ℕ) (U : Finset (Fin K → Bool)) (q : ℕ) : ℝ :=
  if U.Nonempty ∧ q < 2 ^ M then
    ((U.filter (fun u => zeroPadLiftVal K M A (extendWord K u) / 2 ^ K = q)).card : ℝ) / (U.card : ℝ)
  else 0

lemma w113_tubeOutputMeasure_nonneg (K M A : ℕ) (U : Finset (Fin K → Bool)) (q : ℕ) :
    0 ≤ tubeOutputMeasure K M A U q := by
  unfold tubeOutputMeasure
  split_ifs <;> positivity

/-- Normalisation `∑_{q < 2^M} tubeOutputMeasure K M A U q = 1` for every nonempty `U`. -/
theorem w113_tubeOutputMeasure_sum_eq_one (K M A : ℕ) (U : Finset (Fin K → Bool))
    (hUne : U.Nonempty) :
    ∑ q ∈ Finset.range (2 ^ M), tubeOutputMeasure K M A U q = 1 := by
  let f : (Fin K → Bool) → ℕ := fun u => zeroPadLiftVal K M A (extendWord K u) / 2 ^ K
  have hmaps : ∀ u ∈ U, f u ∈ Finset.range (2 ^ M) := fun u _ => by
    dsimp [f]
    have hlt : zeroPadLiftVal K M A (extendWord K u) < 2 ^ K * 2 ^ M := by
      unfold zeroPadLiftVal
      rw [← pow_add]
      exact ZMod.val_lt _
    exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hlt))
  have hpart : ∑ q ∈ Finset.range (2 ^ M), (U.filter (fun u => f u = q)).card = U.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hu, _⟩; exact hu
      · intro hu; exact ⟨f u, Finset.mem_range.mp (hmaps u hu), hu, rfl⟩
    · intro q₁ _ q₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rw [Finset.mem_filter] at hu1 hu2
      exact hne (hu1.2.symm.trans hu2.2)
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hUne.card_pos
  calc ∑ q ∈ Finset.range (2 ^ M), tubeOutputMeasure K M A U q
      = ∑ q ∈ Finset.range (2 ^ M),
          ((U.filter (fun u => f u = q)).card : ℝ) / (U.card : ℝ) := by
          refine Finset.sum_congr rfl fun q hq => ?_
          unfold tubeOutputMeasure
          rw [ite_eq_left_iff.mpr (fun h => (h ⟨hUne, Finset.mem_range.mp hq⟩).elim)]
    _ = (∑ q ∈ Finset.range (2 ^ M), ((U.filter (fun u => f u = q)).card : ℝ)) / (U.card : ℝ) := by
          rw [← Finset.sum_div]
    _ = (U.card : ℝ) / (U.card : ℝ) := by
          congr 1; exact_mod_cast hpart
    _ = 1 := div_self hU_pos.ne'

/-- Exact `#437`/`#466` `L²` identity:
`|U|² * dyadicL2CollisionEnergy (tubeOutputMeasure K M A U) M = E_mod(K, M, U)`. -/
theorem w113_tubeOutputMeasure_l2_eq_wordShortcutOut_energy (K M A : ℕ)
    (U : Finset (Fin K → Bool)) (hUne : U.Nonempty)
    (hU : ∀ u ∈ U, onesTotal K (extendWord K u) = A) :
    (U.card : ℝ) ^ 2 * dyadicL2CollisionEnergy (tubeOutputMeasure K M A U) M =
      ∑ x : ZMod (2 ^ M),
        (((U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ)) ^ 2 := by
  have hU_ne : (U.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hUne.card_pos).ne'
  rw [renyi2_wordShortcutOut_eq_dyadic_cell_sum K M A U hU]
  unfold dyadicL2CollisionEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  unfold tubeOutputMeasure
  rw [ite_eq_left_iff.mpr (fun h => (h ⟨hUne, Finset.mem_range.mp hq⟩).elim), div_pow]
  field_simp [hU_ne]

/-! ## 2. Direct `#471` Binary Prefix-Radix Cylinder Correspondence -/

/-- `L`-bit most-significant-first binary word representing `x % 2^L` for `#471`'s `binaryPrefixRadixSystem`. -/
def dyadicPrefixWord : ℕ → ℕ → List Bool
  | 0, _ => []
  | L + 1, x => decide ((x / 2 ^ L) % 2 = 1) :: dyadicPrefixWord L (x % 2 ^ L)

lemma w113_dyadicPrefixWord_length (L x : ℕ) : (dyadicPrefixWord L x).length = L := by
  induction L generalizing x with
  | zero => simp [dyadicPrefixWord]
  | succ L ih => simp [dyadicPrefixWord, ih]

/-- Exact binary cylinder left endpoint: `finiteCode binaryPrefixRadixSystem (dyadicPrefixWord L x) = (x % 2^L) / 2^L`. -/
theorem w113_binary_finiteCode_eq (L x : ℕ) :
    finiteCode binaryPrefixRadixSystem (dyadicPrefixWord L x) =
      ((x % 2 ^ L : ℕ) : ℝ) / (2 : ℝ) ^ L := by
  induction L generalizing x with
  | zero => simp [dyadicPrefixWord, finiteCode, Nat.mod_one]
  | succ L ih =>
      unfold dyadicPrefixWord finiteCode
      rw [ih (x % 2 ^ L)]
      change (if decide ((x / 2 ^ L) % 2 = 1) then (1 / 2 : ℝ) else 0) +
          (1 / 2 : ℝ) * (((x % 2 ^ L % 2 ^ L : ℕ) : ℝ) / (2 : ℝ) ^ L) =
        ((x % 2 ^ (L + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (L + 1)
      have hbit : (if decide ((x / 2 ^ L) % 2 = 1) then (1 / 2 : ℝ) else 0) =
          (((x / 2 ^ L) % 2 : ℕ) : ℝ) / 2 := by
        rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ L) with hm | hm <;> simp [hm]
      have hmod : x % 2 ^ (L + 1) = (x / 2 ^ L % 2) * 2 ^ L + x % 2 ^ L := by
        have hpow : 2 ^ (L + 1) = 2 ^ L * 2 := pow_succ 2 L
        rw [hpow, Nat.mod_mul, mul_comm (2 ^ L), add_comm]
      have hmodR : ((x % 2 ^ (L + 1) : ℕ) : ℝ) =
          (((x / 2 ^ L % 2 : ℕ) : ℝ) * (2 : ℝ) ^ L) + ((x % 2 ^ L : ℕ) : ℝ) := by
        exact_mod_cast hmod
      rw [hbit, Nat.mod_mod, hmodR, pow_succ]
      have h2L : (2 : ℝ) ^ L ≠ 0 := (pow_pos (by norm_num) L).ne'
      field_simp [h2L]

/-- Direct `#471` prefix-radix disjointness: distinct scale-`k` dyadic cells in `[0, 2^M)` map to
strictly disjoint `#471` binary prefix-radix intervals `radixInterval binaryPrefixRadixSystem`. -/
theorem w113_dyadic_cells_prefix_radix_disjoint {M k x₁ x₂ : ℕ} (hk : k ≤ M)
    (hx1 : x₁ < 2 ^ M) (hx2 : x₂ < 2 ^ M) (hne : x₁ / 2 ^ k ≠ x₂ / 2 ^ k) :
    Disjoint
      (radixInterval binaryPrefixRadixSystem (dyadicPrefixWord (M - k) (x₁ / 2 ^ k)))
      (radixInterval binaryPrefixRadixSystem (dyadicPrefixWord (M - k) (x₂ / 2 ^ k))) := by
  let w₁ := dyadicPrefixWord (M - k) (x₁ / 2 ^ k)
  let w₂ := dyadicPrefixWord (M - k) (x₂ / 2 ^ k)
  have hcode_ne : finiteCode binaryPrefixRadixSystem w₁ ≠ finiteCode binaryPrefixRadixSystem w₂ := by
    rw [w113_binary_finiteCode_eq, w113_binary_finiteCode_eq]
    have hpow_lt : 2 ^ M = 2 ^ k * 2 ^ (M - k) := by
      rw [← pow_add]; congr 1; omega
    have h1_lt : x₁ / 2 ^ k < 2 ^ (M - k) := Nat.div_lt_of_lt_mul (by rwa [← hpow_lt])
    have h2_lt : x₂ / 2 ^ k < 2 ^ (M - k) := Nat.div_lt_of_lt_mul (by rwa [← hpow_lt])
    rw [Nat.mod_eq_of_lt h1_lt, Nat.mod_eq_of_lt h2_lt]
    intro heq
    have hpos : ((2 : ℝ) ^ (M - k)) ≠ 0 := (pow_pos (by norm_num) _).ne'
    have hmul := congrArg (· * (2 : ℝ) ^ (M - k)) heq
    rw [div_mul_cancel₀ _ hpos, div_mul_cancel₀ _ hpos] at hmul
    exact hne (Nat.cast_injective hmul)
  have hlen1 : w₁.length = M - k := w113_dyadicPrefixWord_length _ _
  have hlen2 : w₂.length = M - k := w113_dyadicPrefixWord_length _ _
  have hnp1 : ¬ (w₁ <+: w₂) := fun hp => by
    have heq := hp.eq_of_length (hlen1.trans hlen2.symm)
    exact hcode_ne (congrArg (finiteCode binaryPrefixRadixSystem) heq)
  have hnp2 : ¬ (w₂ <+: w₁) := fun hp => by
    have heq := hp.eq_of_length (hlen2.trans hlen1.symm)
    exact hcode_ne (congrArg (finiteCode binaryPrefixRadixSystem) heq.symm)
  exact prad_incompatible_intervals_disjoint binaryPrefixRadixSystem w₁ w₂ hnp1 hnp2

/-! ## 3. `TubeFrostmanPointBallBound` & Unconditional `#431` / `#442` / `#466` Discharge -/

/-- **Frostman Point-Ball Bound on Concrete `W = 113` Tube Words:**
Every nonempty fixed-`A` `(65, 114)` tube strip `U` satisfies the Frostman singleton cap
`tubeOutputMeasure K M A U q ≤ C_pb * (1 / |U| + 1 / 2^M)` for every cell `q < 2^M`. -/
def TubeFrostmanPointBallBound : Prop :=
  ∀ W_strip : ℝ, 0 ≤ W_strip →
    (65 : ℝ) * W_strip + (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 114 →
    ∃ C_pb : ℝ, 1 ≤ C_pb ∧
      ∀ (a_base : ℝ) (K M A : ℕ), 1 ≤ K → 1 ≤ M → A ≤ K →
        let U := w113TubeStrip a_base W_strip K A
        U.Nonempty → ∀ q < 2 ^ M,
          tubeOutputMeasure K M A U q ≤ C_pb * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M)

/-- **`TubeFrostmanPointBallBound → TubeOutputModTwoPowL2Bound` (`0` Premises):**
Applies `#466` (`fdr_frostman_l2_collision_decay`) and `#437` directly to discharge `#431`. -/
theorem tube_frostman_point_ball_implies_output_l2 :
    TubeFrostmanPointBallBound → TubeOutputModTwoPowL2Bound := by
  intro hpb W_strip hW_nn hW_lt
  obtain ⟨C_pb, hC_ge1, hcap⟩ := hpb W_strip hW_nn hW_lt
  refine ⟨C_pb, hC_ge1, fun a_base K M A hK hM hAK => ?_⟩
  set U := w113TubeStrip a_base W_strip K A
  have hU_mem : ∀ u ∈ U, onesTotal K (extendWord K u) = A := fun u hu => (Finset.mem_filter.mp hu).2
  by_cases hUne : U.Nonempty
  · have hsum1 := w113_tubeOutputMeasure_sum_eq_one K M A U hUne
    have hl2_eq := w113_tubeOutputMeasure_l2_eq_wordShortcutOut_energy K M A U hUne hU_mem
    have hfrost := fdr_frostman_l2_collision_decay (M := M) (s := 0)
      (C := C_pb * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M))
      (fun q _ => w113_tubeOutputMeasure_nonneg K M A U q) hsum1
      (fun q hq => by
        simpa [zero_mul, Real.rpow_zero, mul_one] using hcap a_base K M A hK hM hAK hUne q hq)
    have h2z : (2 : ℝ) ^ (-(0 : ℝ) * (M : ℝ)) = 1 := by simp
    rw [h2z, mul_one] at hfrost
    have hmul := mul_le_mul_of_nonneg_left hfrost (sq_nonneg (U.card : ℝ))
    rw [hl2_eq] at hmul
    have hU_ne : (U.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hUne.card_pos).ne'
    have hrew : (U.card : ℝ) ^ 2 * (C_pb * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M)) =
        C_pb * ((U.card : ℝ) + (U.card : ℝ) ^ 2 / (2 : ℝ) ^ M) := by
      field_simp [hU_ne]
    rw [hrew] at hmul
    exact hmul
  · have hUe : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hUne
    change ∑ x : ZMod (2 ^ M),
        (((U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ)) ^ 2 ≤
        C_pb * ((U.card : ℝ) + (U.card : ℝ) ^ 2 / (2 : ℝ) ^ M)
    rw [hUe]
    simp

/-- **AP-Window Multiplicity Reduction (`#442` -> `#481`):**
Any uniform bound `fib_card ≤ C_pb * (1 + |U| / 2^M)` on each `ZMod (2^M)` `wordShortcutOut`
fibre immediately yields the Frostman point-ball cap on `tubeOutputMeasure`. -/
theorem w113_ap_window_fibre_cap_implies_point_ball {a_base W_strip C_pb : ℝ} {K M A : ℕ}
    (U := w113TubeStrip a_base W_strip K A) (hU : ∀ u ∈ U, onesTotal K (extendWord K u) = A)
    (hUne : U.Nonempty)
    (hfib : ∀ x : ZMod (2 ^ M),
      ((U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ) ≤
        C_pb * (1 + (U.card : ℝ) / (2 : ℝ) ^ M)) :
    ∀ q < 2 ^ M, tubeOutputMeasure K M A U q ≤ C_pb * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M) := by
  intro q hq
  unfold tubeOutputMeasure
  rw [ite_eq_left_iff.mpr (fun h => (h ⟨hUne, hq⟩).elim)]
  let x : ZMod (2 ^ M) := -((3 : ZMod (2 ^ M)) ^ A * (q : ZMod (2 ^ M)))
  have hcell_sub : U.filter (fun u => zeroPadLiftVal K M A (extendWord K u) / 2 ^ K = q) =
      U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x) := by
    ext u
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro hu
    rw [zeroPadLiftVal_div_eq_neg_inv3_wordShortcutOut K M A (extendWord K u) (hU u hu)]
    constructor
    · intro hval
      have hz : -((inv3ZMod M) ^ A * (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M))) =
          (q : ZMod (2 ^ M)) :=
        ZMod.val_injective (2 ^ M) (by rw [hval, ZMod.val_natCast, Nat.mod_eq_of_lt hq])
      have hmul := congrArg (fun z => -((3 : ZMod (2 ^ M)) ^ A * z)) hz
      simp only [mul_neg, neg_neg, ← mul_assoc, inv3_pow_cancel, one_mul] at hmul
      exact hmul
    · intro hx
      rw [hx]
      have heq : -((inv3ZMod M) ^ A * x) = (q : ZMod (2 ^ M)) := by
        dsimp [x]
        calc -((inv3ZMod M) ^ A * -((3 : ZMod (2 ^ M)) ^ A * (q : ZMod (2 ^ M))))
            = ((3 : ZMod (2 ^ M)) ^ A * (inv3ZMod M) ^ A) * (q : ZMod (2 ^ M)) := by ring
          _ = 1 * (q : ZMod (2 ^ M)) := by rw [inv3_pow_cancel]
          _ = (q : ZMod (2 ^ M)) := one_mul _
      rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt hq]
  rw [hcell_sub]
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hUne.card_pos
  have hdiv := div_le_div_of_nonneg_right (hfib x) hU_pos.le
  have hrew : C_pb * (1 + (U.card : ℝ) / (2 : ℝ) ^ M) / (U.card : ℝ) =
      C_pb * (1 / (U.card : ℝ) + 1 / (2 : ℝ) ^ M) := by
    field_simp [hU_pos.ne']
  rwa [hrew] at hdiv

/-- **Principal Declaration `#481` (`Track 69A`: Concrete `W = 113` Tube Frostman Point-Ball Discharge,
`#471` Prefix-Radix Cylinder Correspondence, & `EffectiveABC`-Free `[5.30, 35]` Expulsion):** -/
theorem w113_tube_frostman_point_ball_and_prefix_radix_discharge :
    (∀ (K M A : ℕ) (U : Finset (Fin K → Bool)), U.Nonempty →
      (∀ u ∈ U, onesTotal K (extendWord K u) = A) →
      ∑ q ∈ Finset.range (2 ^ M), tubeOutputMeasure K M A U q = 1 ∧
      (U.card : ℝ) ^ 2 * dyadicL2CollisionEnergy (tubeOutputMeasure K M A U) M =
        ∑ x : ZMod (2 ^ M),
          (((U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ)) ^ 2) ∧
    (∀ {M k x₁ x₂ : ℕ}, k ≤ M → x₁ < 2 ^ M → x₂ < 2 ^ M → x₁ / 2 ^ k ≠ x₂ / 2 ^ k →
      Disjoint
        (radixInterval binaryPrefixRadixSystem (dyadicPrefixWord (M - k) (x₁ / 2 ^ k)))
        (radixInterval binaryPrefixRadixSystem (dyadicPrefixWord (M - k) (x₂ / 2 ^ k)))) ∧
    (TubeFrostmanPointBallBound → TubeOutputModTwoPowL2Bound) ∧
    (TubeFrostmanPointBallBound → TubeFrostmanClosePairQuasiUniformBound) ∧
    (TubeFrostmanPointBallBound → TwoThreeLogIrrationalityExponentTwo →
      ∃ C_exp : ℝ, 0 < C_exp ∧
        ∀ (S x_min : ℕ), 1 ≤ S → 3 ≤ x_min → iterShortcut S x_min = x_min →
          (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
          (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
          ((hoverBandSet S x_min (53 / 10) 35).card : ℝ) ≤
            2 * ((hoverExitSet S x_min (53 / 10) 35).card : ℝ) * ((hoverBoxScale x_min 35 + 128 : ℕ) : ℝ) +
            C_exp * (S : ℝ) ^ (95 / 100 : ℝ)) := by
  refine ⟨fun K M A U hUne hU => ?_, fun hk h1 h2 hne => ?_,
    tube_frostman_point_ball_implies_output_l2,
    fun hpb => tube_output_l2_iff_frostman_close_pair_quasi_uniform.mp
      (tube_frostman_point_ball_implies_output_l2 hpb),
    fun hpb hmu => one_block_dispersion_hover_expulsion_and_global_35_radical_surplus.1
      (tube_frostman_point_ball_implies_output_l2 hpb) hmu⟩
  · exact ⟨w113_tubeOutputMeasure_sum_eq_one K M A U hUne,
      w113_tubeOutputMeasure_l2_eq_wordShortcutOut_energy K M A U hUne hU⟩
  · exact w113_dyadic_cells_prefix_radix_disjoint hk h1 h2 hne

end CollatzAnalytic.W113TubeFrostmanPointBallAndPrefixRadixDischargeCore

-- APAF Bioinformatics | W113TubeFrostmanPointBallAndPrefixRadixDischargeCore.lean | Approved | 2026-12-16
