/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.W113BohrProgressionProductDecouplingAnd135ExpulsionCore

/-!
# Physical `3`-Adic Bohr-Ball Collision Reduction & `[1, 35]` Expulsion (`Track 77A`, `#517`)

Eliminates `#515`'s simultaneous multi-scale Fourier quantifier (`∀ L' ∈ [L, (3^A - 1) / 2]`)
in favour of a single-scale physical `3`-adic Bohr-ball collision bound at `T = (2 * 3^A) / 2^M`:

1. **Physical `3`-Adic Bohr Map & Ball Energy:**
   Defines `bohrMap`, `bohrBallPairs`, `bohrBallEnergy`, `W113BohrBallCollisionL2Bound`,
   `W113BohrBallSparseTHitBound`, and `W113BohrBallPointwiseLinfBound`.
2. **Exact Physical Bohr-Ball Bridge to Shifted `3`-Adic Autocorrelation (`0` Premises):**
   `w113_tubeOutput_energy_le_bohrBallEnergy` proves unconditionally for every `K, M, A` and
   unit `s_inv * 2^(K + M) = 1 mod 3^A` that `E_mod(K, M, U) ≤ bohrBallEnergy K A ((2 * 3^A) / 2^M) s_inv U`.
3. **Implication Chain to `[1, 35]` Expulsion (`0` Extra Premises, `#517`):**
   Proves `W113BohrBallPointwiseLinfBound → W113BohrBallSparseTHitBound → W113BohrBallCollisionL2Bound →
   TubeOutputModTwoPowL2BoundAt58`, wiring directly to `EffectiveABC`-free `[1, 35]` cycle
   expulsion under `TwoThreeLogIrrationalityExponentTwo`.
-/

namespace CollatzAnalytic.W113ThreeAdicBohrBallCollisionReductionAnd135ExpulsionCore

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
open CollatzAnalytic.FalconerDyadicRieszEnergyAndFrostmanCollisionCore
open CollatzAnalytic.W113TubeFrostmanPointBallAndPrefixRadixDischargeCore
open CollatzAnalytic.W113TwoAdicToThreeAdicPrefixAdditiveEnergyBridgeCore
open CollatzAnalytic.W113DE0162UniversalMDiagonalBarrierAndAt58WeakeningCore
open CollatzAnalytic.W113DE0163FourierSpikeBarrierAndDirectTwoToThreeAdicL2DualityCore
open CollatzAnalytic.W113ThreeAdicFejerBohrKernelDualityCore
open CollatzAnalytic.W113ThreeAdicWordCInjectivityAndDiagonalL2CapCore
open CollatzAnalytic.W113ThreeAdicFejerLeeDecayAndHighValuationTailCore
open CollatzAnalytic.W113ThreeAdicExactProductFactorisationAndCosetFibreBase
open CollatzAnalytic.W113ThreeAdicExactProductFactorisationAndCosetFibreCore
open CollatzAnalytic.W113BohrProgressionProductDecouplingAnd135ExpulsionCore

/-! ## 1. Lee-Distance Integer-Lift Equivalence (`0` Premises) -/

/-- Characterisation of `zmodLeeDist N z ≤ T`: existence of a centred integer lift `t ∈ [-T, T]`. -/
lemma zmodLeeDist_le_iff_exists_int (N T : ℕ) [NeZero N] (z : ZMod N) :
    zmodLeeDist N z ≤ T ↔ ∃ t : ℤ, |t| ≤ (T : ℤ) ∧ (t : ZMod N) = z := by
  constructor
  · intro hz
    unfold zmodLeeDist at hz
    rcases min_le_iff.mp hz with hle | hge
    · refine ⟨(z.val : ℤ), ?_, ?_⟩
      · rw [abs_of_nonneg (Int.natCast_nonneg _)]
        exact_mod_cast hle
      · exact_mod_cast ZMod.natCast_zmod_val z
    · refine ⟨(z.val : ℤ) - (N : ℤ), ?_, ?_⟩
      · have hlt : z.val < N := ZMod.val_lt z
        rw [abs_le]
        constructor <;> omega
      · push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_self, sub_zero]
  · rintro ⟨t, ht, rfl⟩
    rcases le_or_gt 0 t with hnn | hneg
    · lift t to ℕ using hnn
      have ht_le : t ≤ T := by exact_mod_cast (abs_of_nonneg (Int.natCast_nonneg t) ▸ ht)
      have hval_le : ((t : ZMod N).val) ≤ t := by
        rw [ZMod.val_natCast]
        exact Nat.mod_le t N
      rw [Int.cast_natCast]
      unfold zmodLeeDist
      exact (min_le_left _ _).trans (hval_le.trans ht_le)
    · have hpos_n : 0 ≤ -t := by omega
      lift -t to ℕ using hpos_n with n hn
      have ht_eq : t = -(n : ℤ) := by omega
      have hn_le : n ≤ T := by
        rw [ht_eq, abs_neg, abs_of_nonneg (Int.natCast_nonneg n)] at ht
        exact_mod_cast ht
      rw [ht_eq, Int.cast_neg, Int.cast_natCast, zmodLeeDist_neg]
      have hval_le : ((n : ZMod N).val) ≤ n := by
        rw [ZMod.val_natCast]
        exact Nat.mod_le n N
      unfold zmodLeeDist
      exact (min_le_left _ _).trans (hval_le.trans hn_le)

/-- For `2 * T < N`, the map `t ↦ (t : ZMod N)` is injective on `[-T, T]`. -/
lemma intCast_zmod_injOn_Icc {N T : ℕ} [NeZero N] (h2T : 2 * T < N) :
    Set.InjOn (fun t : ℤ => (t : ZMod N)) ((Finset.Icc (-(T : ℤ)) (T : ℤ) : Finset ℤ) : Set ℤ) := by
  intro t₁ ht1 t₂ ht2 heq
  rw [Finset.mem_coe, Finset.mem_Icc] at ht1 ht2
  have hdvd : (N : ℤ) ∣ t₁ - t₂ := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd (t₁ - t₂) N).mp ?_
    push_cast
    exact sub_eq_zero.mpr heq
  have hlt : (t₁ - t₂).natAbs < N := by omega
  have hna_dvd : N ∣ (t₁ - t₂).natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using this
  have hna0 : (t₁ - t₂).natAbs = 0 := by
    by_contra hnz
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hna_dvd
    omega
  omega

/-! ## 2. Physical `3`-Adic Bohr Map, Ball Energy, & Hypotheses -/

/-- Centred `3`-adic Bohr coordinate `φ(u) := wordC(u) * s_inv (mod 3^A)`. -/
def bohrMap (K A : ℕ) (s_inv : ZMod (3 ^ A)) (u : Fin K → Bool) : ZMod (3 ^ A) :=
  ((wordC K (extendWord K u) : ℕ) : ZMod (3 ^ A)) * s_inv

/-- Physical Bohr-ball collision pair set `{(u, v) ∈ U × U : leeDist_{3^A}(φ(u) - φ(v)) ≤ T}`. -/
def bohrBallPairs (K A T : ℕ) (s_inv : ZMod (3 ^ A)) (U : Finset (Fin K → Bool)) :
    Finset ((Fin K → Bool) × (Fin K → Bool)) :=
  (U ×ˢ U).filter (fun p => zmodLeeDist (3 ^ A) (bohrMap K A s_inv p.1 - bohrMap K A s_inv p.2) ≤ T)

/-- Physical Bohr-ball collision energy `E_Bohr(U; K, A, T) := |bohrBallPairs|`. -/
def bohrBallEnergy (K A T : ℕ) (s_inv : ZMod (3 ^ A)) (U : Finset (Fin K → Bool)) : ℕ :=
  (bohrBallPairs K A T s_inv U).card

/-- Single-scale `L²` physical `3`-adic Bohr-ball collision bound on `W = 113` strips (`M = ⌊0.58 K⌋`). -/
def W113BohrBallCollisionL2Bound : Prop :=
  ∀ W_strip : ℝ, 0 ≤ W_strip →
    (65 : ℝ) * W_strip + (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 114 →
    ∃ C_ball : ℝ, 1 ≤ C_ball ∧
      ∀ (a_base : ℝ) (K A : ℕ), 128 ≤ K → 1 ≤ A → A ≤ K →
        let M := (58 * K) / 100
        let U := w113TubeStrip a_base W_strip K A
        let T := (2 * 3 ^ A) / 2 ^ M
        let s : ZMod (3 ^ A) := ((2 ^ (K + M) : ℕ) : ZMod (3 ^ A))
        U.Nonempty → 2 ^ M ≤ 3 ^ A →
        ∀ s_inv : ZMod (3 ^ A), s_inv * s = 1 →
        (bohrBallEnergy K A T s_inv U : ℝ) ≤
          C_ball * ((U.card : ℝ) + (U.card : ℝ) ^ 2 / (2 : ℝ) ^ M)

/-- Uniform per-word `T`-ball neighbourhood bound centred at `φ(u)` on `W = 113` strips. -/
def W113BohrBallSparseTHitBound : Prop :=
  ∀ W_strip : ℝ, 0 ≤ W_strip →
    (65 : ℝ) * W_strip + (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 114 →
    ∃ C_hit : ℝ, 1 ≤ C_hit ∧
      ∀ (a_base : ℝ) (K A : ℕ), 128 ≤ K → 1 ≤ A → A ≤ K →
        let M := (58 * K) / 100
        let U := w113TubeStrip a_base W_strip K A
        let T := (2 * 3 ^ A) / 2 ^ M
        let s : ZMod (3 ^ A) := ((2 ^ (K + M) : ℕ) : ZMod (3 ^ A))
        U.Nonempty → 2 ^ M ≤ 3 ^ A →
        ∀ s_inv : ZMod (3 ^ A), s_inv * s = 1 →
        ∀ u ∈ U,
          ((U.filter (fun v => zmodLeeDist (3 ^ A)
              (bohrMap K A s_inv u - bohrMap K A s_inv v) ≤ T)).card : ℝ) ≤
            C_hit * (1 + (U.card : ℝ) / (2 : ℝ) ^ M)

/-- Pointwise `L^∞` Bohr-ball occupancy bound across all centres `r : ZMod (3^A)`. -/
def W113BohrBallPointwiseLinfBound : Prop :=
  ∀ W_strip : ℝ, 0 ≤ W_strip →
    (65 : ℝ) * W_strip + (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 114 →
    ∃ C_pt : ℝ, 1 ≤ C_pt ∧
      ∀ (a_base : ℝ) (K A : ℕ), 128 ≤ K → 1 ≤ A → A ≤ K →
        let M := (58 * K) / 100
        let U := w113TubeStrip a_base W_strip K A
        let T := (2 * 3 ^ A) / 2 ^ M
        let s : ZMod (3 ^ A) := ((2 ^ (K + M) : ℕ) : ZMod (3 ^ A))
        U.Nonempty → 2 ^ M ≤ 3 ^ A →
        ∀ s_inv : ZMod (3 ^ A), s_inv * s = 1 →
        ∀ r : ZMod (3 ^ A),
          ((U.filter (fun v => zmodLeeDist (3 ^ A) (bohrMap K A s_inv v - r) ≤ T)).card : ℝ) ≤
            C_pt * (1 + (U.card : ℝ) / (2 : ℝ) ^ M)

/-! ## 3. Exact Physical Bohr-Ball Bridge & Implication Chain (`0` Premises) -/

private lemma shifted_autocorr_pair_count_eq (K A : ℕ) (U : Finset (Fin K → Bool))
    (hUne : U.Nonempty) (c : ZMod (3 ^ A)) :
    (U.card : ℝ) ^ 2 * ∑ r : ZMod (3 ^ A),
        wordCThreeAdicMeasure K A U r * wordCThreeAdicMeasure K A U (r + c) =
      (((U ×ˢ U).filter (fun p =>
        ((wordC K (extendWord K p.2) : ℕ) : ZMod (3 ^ A)) =
          ((wordC K (extendWord K p.1) : ℕ) : ZMod (3 ^ A)) + c)).card : ℝ) := by
  let fc : (Fin K → Bool) → ZMod (3 ^ A) := fun u => ((wordC K (extendWord K u) : ℕ) : ZMod (3 ^ A))
  let ν := wordCThreeAdicMeasure K A U
  have hpart : (U ×ˢ U).filter (fun p => fc p.2 = fc p.1 + c) =
      (Finset.univ : Finset (ZMod (3 ^ A))).biUnion (fun r =>
        U.filter (fun u => fc u = r) ×ˢ U.filter (fun v => fc v = r + c)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hp1, hp2⟩, heq⟩; exact ⟨fc p.1, ⟨hp1, rfl⟩, ⟨hp2, heq⟩⟩
    · rintro ⟨r, ⟨hp1, h1⟩, ⟨hp2, h2⟩⟩; exact ⟨⟨hp1, hp2⟩, by rw [h1, h2]⟩
  have hdisj : ((Finset.univ : Finset (ZMod (3 ^ A))) : Set (ZMod (3 ^ A))).PairwiseDisjoint
      (fun r => U.filter (fun u => fc u = r) ×ˢ U.filter (fun v => fc v = r + c)) := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_product, Finset.mem_filter] at hp1 hp2
    exact hne (hp1.1.2.symm.trans hp2.1.2)
  have hcnt : ((U ×ˢ U).filter (fun p => fc p.2 = fc p.1 + c)).card =
      ∑ r : ZMod (3 ^ A),
        (U.filter (fun u => fc u = r)).card * (U.filter (fun v => fc v = r + c)).card := by
    rw [hpart, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun r _ => Finset.card_product _ _
  have hcntR : (((U ×ˢ U).filter (fun p => fc p.2 = fc p.1 + c)).card : ℝ) =
      ∑ r : ZMod (3 ^ A),
        ((U.filter (fun u => fc u = r)).card : ℝ) * ((U.filter (fun v => fc v = r + c)).card : ℝ) := by
    exact_mod_cast hcnt
  have hU_ne : (U.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hUne.card_pos).ne'
  rw [hcntR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hνr : ν r = ((U.filter (fun u => fc u = r)).card : ℝ) / (U.card : ℝ) := by
    dsimp [ν, wordCThreeAdicMeasure, fc]; simp [hUne]
  have hνrc : ν (r + c) = ((U.filter (fun v => fc v = r + c)).card : ℝ) / (U.card : ℝ) := by
    dsimp [ν, wordCThreeAdicMeasure, fc]; simp [hUne]
  change (U.card : ℝ) ^ 2 * (ν r * ν (r + c)) = _
  rw [hνr, hνrc]
  field_simp [hU_ne]

/-- **Exact Physical Bohr-Ball Bridge (`0` Premises, `#517`):**
For every `K, M, A`, non-empty fixed-`A` subset `U`, and left inverse `s_inv * 2^(K + M) = 1 (mod 3^A)`,
the `wordShortcutOut mod 2^M` collision energy is unconditionally bounded above by
`bohrBallEnergy K A ((2 * 3^A) / 2^M) s_inv U`. -/
theorem w113_tubeOutput_energy_le_bohrBallEnergy (K M A : ℕ)
    (U : Finset (Fin K → Bool)) (hUne : U.Nonempty)
    (hU : ∀ u ∈ U, onesTotal K (extendWord K u) = A)
    (s_inv : ZMod (3 ^ A)) (hinv : s_inv * ((2 ^ (K + M) : ℕ) : ZMod (3 ^ A)) = 1) :
    let T := (2 * 3 ^ A) / 2 ^ M
    ∑ x : ZMod (2 ^ M),
        (((U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ)) ^ 2 ≤
      (bohrBallEnergy K A T s_inv U : ℝ) := by
  intro T
  by_cases h2T : 2 * T < 3 ^ A
  · have hauto := tubeOutputMeasure_l2_le_three_adic_shifted_autocorr K M A U hUne hU
    dsimp only at hauto
    have hmul := mul_le_mul_of_nonneg_left hauto (sq_nonneg (U.card : ℝ))
    rw [w113_tubeOutputMeasure_l2_eq_wordShortcutOut_energy K M A U hUne hU, Finset.mul_sum] at hmul
    let s : ZMod (3 ^ A) := ((2 ^ (K + M) : ℕ) : ZMod (3 ^ A))
    let fc : (Fin K → Bool) → ZMod (3 ^ A) := fun u => ((wordC K (extendWord K u) : ℕ) : ZMod (3 ^ A))
    let shifts : Finset ℤ := Finset.Icc (-(T : ℤ)) (T : ℤ)
    have hsum_eq : ∑ t ∈ shifts, (U.card : ℝ) ^ 2 * ∑ r : ZMod (3 ^ A),
          wordCThreeAdicMeasure K A U r *
            wordCThreeAdicMeasure K A U (r + (t : ZMod (3 ^ A)) * s) =
        ∑ t ∈ shifts, (((U ×ˢ U).filter (fun p => fc p.2 = fc p.1 + (t : ZMod (3 ^ A)) * s)).card : ℝ) :=
      Finset.sum_congr rfl fun t _ => shifted_autocorr_pair_count_eq K A U hUne _
    have hdisj : (shifts : Set ℤ).PairwiseDisjoint
        (fun t => (U ×ˢ U).filter (fun p => fc p.2 = fc p.1 + (t : ZMod (3 ^ A)) * s)) := by
      intro t₁ ht1 t₂ ht2 hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_filter] at hp1 hp2
      have hsub_eq : (t₁ : ZMod (3 ^ A)) * s = (t₂ : ZMod (3 ^ A)) * s := by
        have h1 := hp1.2.symm.trans hp2.2
        exact add_left_cancel h1
      have hmul_s : (t₁ : ZMod (3 ^ A)) = (t₂ : ZMod (3 ^ A)) := by
        calc (t₁ : ZMod (3 ^ A)) = (t₁ : ZMod (3 ^ A)) * (s * s_inv) := by
              rw [mul_comm s s_inv, hinv, mul_one]
          _ = ((t₁ : ZMod (3 ^ A)) * s) * s_inv := by ring
          _ = ((t₂ : ZMod (3 ^ A)) * s) * s_inv := by rw [hsub_eq]
          _ = (t₂ : ZMod (3 ^ A)) * (s * s_inv) := by ring
          _ = (t₂ : ZMod (3 ^ A)) := by rw [mul_comm s s_inv, hinv, mul_one]
      exact hne (intCast_zmod_injOn_Icc h2T ht1 ht2 hmul_s)
    have hbi_sub : shifts.biUnion
          (fun t => (U ×ˢ U).filter (fun p => fc p.2 = fc p.1 + (t : ZMod (3 ^ A)) * s)) ⊆
        bohrBallPairs K A T s_inv U := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨t, ht, hp_mem⟩
      rw [Finset.mem_filter] at hp_mem
      rw [Finset.mem_Icc] at ht
      refine Finset.mem_filter.mpr ⟨hp_mem.1, (zmodLeeDist_le_iff_exists_int (3 ^ A) T _).mpr ?_⟩
      refine ⟨-t, ?_, ?_⟩
      · rw [abs_neg, abs_le]; exact ht
      · have hdiff : fc p.1 - fc p.2 = ((-t : ℤ) : ZMod (3 ^ A)) * s := by
          rw [hp_mem.2]; push_cast; ring
        have hb : bohrMap K A s_inv p.1 - bohrMap K A s_inv p.2 = (fc p.1 - fc p.2) * s_inv := by
          dsimp [bohrMap, fc]; ring
        rw [hb, hdiff, mul_assoc, mul_comm s s_inv, hinv, mul_one]
    have hNat_le : ∑ t ∈ shifts,
          ((U ×ˢ U).filter (fun p => fc p.2 = fc p.1 + (t : ZMod (3 ^ A)) * s)).card ≤
        bohrBallEnergy K A T s_inv U := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hbi_sub
    have hR_le : (∑ t ∈ shifts, (((U ×ˢ U).filter (fun p =>
          fc p.2 = fc p.1 + (t : ZMod (3 ^ A)) * s)).card : ℝ)) ≤
        (bohrBallEnergy K A T s_inv U : ℝ) := by exact_mod_cast hNat_le
    exact hmul.trans (hsum_eq.symm ▸ hR_le)
  · have h3A_le : 3 ^ A ≤ 2 * T := Nat.le_of_not_lt h2T
    have hball_univ : bohrBallPairs K A T s_inv U = U ×ˢ U := by
      ext p
      simp only [bohrBallPairs, Finset.mem_filter, and_iff_left_iff_imp]
      intro _
      have hhalf := zmodLeeDist_le_half (3 ^ A) (bohrMap K A s_inv p.1 - bohrMap K A s_inv p.2)
      omega
    have hE_eq : bohrBallEnergy K A T s_inv U = U.card ^ 2 := by
      unfold bohrBallEnergy
      rw [hball_univ, Finset.card_product, sq]
    have hsum_card : ∑ x : ZMod (2 ^ M),
        ((U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ) =
        (U.card : ℝ) := by
      have hpart : ∑ x : ZMod (2 ^ M),
          (U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card = U.card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext u
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
          exact ⟨fun ⟨_, hu, _⟩ => hu, fun hu => ⟨_, hu, rfl⟩⟩
        · intro x₁ _ x₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro u hu1 hu2
          rw [Finset.mem_filter] at hu1 hu2
          exact hne (hu1.2.symm.trans hu2.2)
      exact_mod_cast hpart
    have hsq_le : ∑ x : ZMod (2 ^ M),
          (((U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ)) ^ 2 ≤
        (∑ x : ZMod (2 ^ M),
          ((U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ)) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun x _ => Nat.cast_nonneg _
    rw [hsum_card] at hsq_le
    exact hsq_le.trans_eq (by exact_mod_cast hE_eq.symm)

theorem w113_bohrBall_pointwise_implies_sparseHit
    (hpt : W113BohrBallPointwiseLinfBound) : W113BohrBallSparseTHitBound := by
  intro W_strip hW_nn hW_lt
  obtain ⟨C_pt, hC_ge, hinst⟩ := hpt W_strip hW_nn hW_lt
  refine ⟨C_pt, hC_ge, fun a_base K A hK128 hA1 hAK => ?_⟩
  intro M U T s hUne h2M s_inv hinv u _
  have hsub : U.filter (fun v => zmodLeeDist (3 ^ A) (bohrMap K A s_inv u - bohrMap K A s_inv v) ≤ T) =
      U.filter (fun v => zmodLeeDist (3 ^ A) (bohrMap K A s_inv v - bohrMap K A s_inv u) ≤ T) := by
    ext v
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    have hneg : bohrMap K A s_inv u - bohrMap K A s_inv v =
        -(bohrMap K A s_inv v - bohrMap K A s_inv u) := by ring
    rw [hneg, zmodLeeDist_neg]
  rw [hsub]
  exact hinst a_base K A hK128 hA1 hAK hUne h2M s_inv hinv (bohrMap K A s_inv u)

theorem w113_bohrBall_sparseHit_implies_l2
    (hhit : W113BohrBallSparseTHitBound) : W113BohrBallCollisionL2Bound := by
  intro W_strip hW_nn hW_lt
  obtain ⟨C_hit, hC_ge, hinst⟩ := hhit W_strip hW_nn hW_lt
  refine ⟨C_hit, hC_ge, fun a_base K A hK128 hA1 hAK => ?_⟩
  intro M U T s hUne h2M s_inv hinv
  have hpart : bohrBallPairs K A T s_inv U =
      U.biUnion (fun u =>
        (U.filter (fun v => zmodLeeDist (3 ^ A) (bohrMap K A s_inv u - bohrMap K A s_inv v) ≤ T)).image
          (fun v => (u, v))) := by
    ext p
    simp only [bohrBallPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨hp1, hp2⟩, hle⟩
      exact ⟨p.1, hp1, p.2, ⟨hp2, hle⟩, Prod.ext rfl rfl⟩
    · rintro ⟨u, hu, v, ⟨hv, hle⟩, hp_eq⟩
      subst hp_eq
      exact ⟨⟨hu, hv⟩, hle⟩
  have hdisj : (U : Set (Fin K → Bool)).PairwiseDisjoint (fun u =>
      (U.filter (fun v => zmodLeeDist (3 ^ A) (bohrMap K A s_inv u - bohrMap K A s_inv v) ≤ T)).image
        (fun v => (u, v))) := by
    intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨v₁, _, hv1⟩
    rcases Finset.mem_image.mp hp2 with ⟨v₂, _, hv2⟩
    have hu1 : p.1 = u₁ := congrArg Prod.fst hv1.symm
    have hu2 : p.1 = u₂ := congrArg Prod.fst hv2.symm
    exact hne (hu1.symm.trans hu2)
  have hcard_eq : bohrBallEnergy K A T s_inv U =
      ∑ u ∈ U, (U.filter (fun v =>
        zmodLeeDist (3 ^ A) (bohrMap K A s_inv u - bohrMap K A s_inv v) ≤ T)).card := by
    unfold bohrBallEnergy
    rw [hpart, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact Finset.card_image_of_injective _ fun v₁ v₂ h => congrArg Prod.snd h
  have hcardR : (bohrBallEnergy K A T s_inv U : ℝ) =
      ∑ u ∈ U, ((U.filter (fun v =>
        zmodLeeDist (3 ^ A) (bohrMap K A s_inv u - bohrMap K A s_inv v) ≤ T)).card : ℝ) := by
    exact_mod_cast hcard_eq
  rw [hcardR]
  calc ∑ u ∈ U, ((U.filter (fun v =>
          zmodLeeDist (3 ^ A) (bohrMap K A s_inv u - bohrMap K A s_inv v) ≤ T)).card : ℝ)
      ≤ ∑ _u ∈ U, C_hit * (1 + (U.card : ℝ) / (2 : ℝ) ^ M) :=
        Finset.sum_le_sum fun u hu => hinst a_base K A hK128 hA1 hAK hUne h2M s_inv hinv u hu
    _ = (U.card : ℝ) * (C_hit * (1 + (U.card : ℝ) / (2 : ℝ) ^ M)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = C_hit * ((U.card : ℝ) + (U.card : ℝ) ^ 2 / (2 : ℝ) ^ M) := by ring

/-- **`W113BohrBallCollisionL2Bound` Discharges `TubeOutputModTwoPowL2BoundAt58` (`0` Extra Premises, `#517`):**
Connects `#505` + `w113_tubeOutput_energy_le_bohrBallEnergy` cleanly into `#501`'s `[1, 35]` pipeline. -/
theorem w113_bohrBall_l2_implies_tubeOutput_at58
    (hball : W113BohrBallCollisionL2Bound) : TubeOutputModTwoPowL2BoundAt58 := by
  intro W_strip hW_nn hW_lt
  have hW2 : W_strip < 2 := by
    have habs : 0 ≤ (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| := by positivity
    linarith
  obtain ⟨C_ball, hCb_ge, hinst⟩ := hball W_strip hW_nn hW_lt
  refine ⟨C_ball, hCb_ge, fun a_base K A hK128 hAK => ?_⟩
  intro M U
  by_cases hUne : U.Nonempty
  · have hU_ones : ∀ u ∈ U, onesTotal K (extendWord K u) = A :=
      fun u hu => (Finset.mem_filter.mp hu).2
    have h2K_93A : 2 ^ K < 9 * 3 ^ A := nonempty_inFixedStrip_two_pow_lt hW2 hUne
    have hA1 : 1 ≤ A := by
      by_contra h0
      have hA0 : A = 0 := by omega
      subst hA0
      have h2_128 : 2 ^ 128 ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hK128
      have hbig : 9 * 3 ^ 0 < 2 ^ 128 := by decide
      omega
    have h2M_le_3A : 2 ^ M ≤ 3 ^ A := by
      have hM4 : M + 4 ≤ K := by dsimp [M]; omega
      have hpow : 2 ^ (M + 4) ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hM4
      have h16 : 2 ^ (M + 4) = 16 * 2 ^ M := by rw [pow_add]; norm_num; ring
      omega
    obtain ⟨s_inv, hinv⟩ := exists_zmod_left_inv_two_pow (K + M) A
    have hbridge := w113_tubeOutput_energy_le_bohrBallEnergy K M A U hUne hU_ones s_inv hinv
    have hbd := hinst a_base K A hK128 hA1 hAK hUne h2M_le_3A s_inv hinv
    exact hbridge.trans hbd
  · rw [Finset.not_nonempty_iff_eq_empty] at hUne
    simp [U, hUne]

/-! ## 4. Principal Declaration `#517` (`Track 77A`) -/

/-- **Principal Declaration `#517` (`Track 77A`: Physical `3`-Adic Bohr-Ball Collision Reduction):**
1. Proves `w113_tubeOutput_energy_le_bohrBallEnergy`: `E_mod(K, M, U) ≤ bohrBallEnergy` unconditionally.
2. Proves the full reduction chain `W113BohrBallPointwiseLinfBound → W113BohrBallSparseTHitBound →
   W113BohrBallCollisionL2Bound → TubeOutputModTwoPowL2BoundAt58`, wiring directly to
   `EffectiveABC`-free `[1, 35]` cycle expulsion under `TwoThreeLogIrrationalityExponentTwo`. -/
theorem w113_bohr_ball_pointwise_and_l2_discharges_1_35_expulsion :
    (∀ (K M A : ℕ) (U : Finset (Fin K → Bool)), U.Nonempty →
      (∀ u ∈ U, onesTotal K (extendWord K u) = A) →
      ∀ s_inv : ZMod (3 ^ A), s_inv * ((2 ^ (K + M) : ℕ) : ZMod (3 ^ A)) = 1 →
      ∑ x : ZMod (2 ^ M),
          (((U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ)) ^ 2 ≤
        (bohrBallEnergy K A ((2 * 3 ^ A) / 2 ^ M) s_inv U : ℝ)) ∧
    (W113BohrBallPointwiseLinfBound → W113BohrBallSparseTHitBound) ∧
    (W113BohrBallSparseTHitBound → W113BohrBallCollisionL2Bound) ∧
    (W113BohrBallCollisionL2Bound →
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
            (E_low = ∅ → E_hov = ∅ → S < S₀))) :=
  ⟨fun K M A U hUne hU s_inv hinv =>
      w113_tubeOutput_energy_le_bohrBallEnergy K M A U hUne hU s_inv hinv,
   w113_bohrBall_pointwise_implies_sparseHit,
   w113_bohrBall_sparseHit_implies_l2,
   fun hball =>
      let hl2 := w113_bohrBall_l2_implies_tubeOutput_at58 hball
      ⟨hl2, fun hmu => tube_output_l2_at58_implies_1_35_combined_expulsion hl2 hmu⟩⟩

end CollatzAnalytic.W113ThreeAdicBohrBallCollisionReductionAnd135ExpulsionCore

-- APAF Bioinformatics | W113ThreeAdicBohrBallCollisionReductionAnd135ExpulsionCore.lean | Approved | 2026-12-17
