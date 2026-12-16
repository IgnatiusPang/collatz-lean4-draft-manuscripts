/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import CollatzAnalytic.OpenAISelfSimilarDyadicCellAndShortWindowAPReductionCore
import CollatzAnalytic.OneBlockDispersionHoverExpulsionAndGlobal35TubeCore

/-!
# OpenAI Family 148 Frostman Close-Pair `[1, 3]` Sandwich & Disjoint `mod 2^M` AP Short Windows (`Track 62C`, `#442`)

1. **`frostman_close_pair_energy_one_to_three_sandwich` (`0` premises):**
   Proves `E_mod ≤ E_frost ≤ 3 * E_mod` linking `#437`'s `ZMod (2^M)` shortcut-output collision
   energy `E_mod` to the real-torus Frostman close-pair energy
   `E_frost = |{(u₁, u₂) ∈ U × U : |L_{K,M}(u₁) - L_{K,M}(u₂)| < 2^K}|`.
2. **`tube_output_l2_iff_frostman_close_pair_quasi_uniform` (`0` premises):**
   Proves `TubeOutputModTwoPowL2Bound ↔ TubeFrostmanClosePairQuasiUniformBound`.
3. **`ap_short_windows_pairwise_disjoint_on_tube` (`0` premises):**
   Proves that under `(3 : ℝ) ^ W_strip * ((3 : ℝ) ^ (W_strip - a_base) * K + 2) < 2^M`, every
   fixed-`A` tube word `u ∈ U` in residue `x (mod 2^M)` has `(wordLift K (extendWord K u)).val`
   inside `apShortWindow a_base W_strip K M A r x.val` (`r = wordShortcutOut K u / 2^M`),
   and distinct `r₁ ≠ r₂` windows are pairwise disjoint.
-/

namespace CollatzAnalytic.OpenAIFamily148FrostmanClosePairAndDisjointAPWindowCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SpitzerBallotCore
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase
open CollatzAnalytic.HighCarryShortcutOutputFibreMultiplicityCore
open CollatzAnalytic.TubeDriftLinearityAndExactShortcutFibreLogCapCore
open CollatzAnalytic.DoobSubcriticalLpMaximalAndLogFreeTreeDensityCore
open CollatzAnalytic.OneBlockDispersionStripBase
open CollatzAnalytic.OneBlockDispersionHoverExpulsionAndGlobal35TubeCore
open CollatzAnalytic.OpenAISelfSimilarDyadicCellAndShortWindowAPReductionCore

private lemma three_rpow_mul_alpha_eq_two (x : ℝ) :
    (3 : ℝ) ^ (x * (Real.log 2 / Real.log 3)) = (2 : ℝ) ^ x := by
  have hl3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1; field_simp [hl3]

/-! ## 1. Frostman Close-Pair Energy & `[1, 3]` Sandwich (`0` Premises) -/

/-- Frostman close-pair collision energy on `𝕋 = ℝ / ℤ` at dyadic scale `2^(-M)`:
counts pairs `(u₁, u₂) ∈ U × U` whose `(K + M)`-bit lifts satisfy `|L(u₁) - L(u₂)| < 2^K`. -/
noncomputable def frostmanClosePairEnergy (K M A : ℕ) (U : Finset (Fin K → Bool)) : ℕ :=
  ((U ×ˢ U).filter (fun p =>
    ((zeroPadLiftVal K M A (extendWord K p.1) : ℤ) -
      (zeroPadLiftVal K M A (extendWord K p.2) : ℤ)).natAbs < 2 ^ K)).card

private lemma dyadic_cell_card_of_eq (K M A q : ℕ) (U : Finset (Fin K → Bool)) :
    (U.filter (fun u => zeroPadLiftVal K M A (extendWord K u) / 2 ^ K = q)).card ^ 2 =
      ((U.filter (fun u => zeroPadLiftVal K M A (extendWord K u) / 2 ^ K = q)) ×ˢ
       (U.filter (fun u => zeroPadLiftVal K M A (extendWord K u) / 2 ^ K = q))).card := by
  rw [Finset.card_product, sq]

/-- **`[1, 3]` Frostman Close-Pair vs `ZMod (2^M)` Collision Energy Sandwich (`0` Premises, `#442`):** -/
theorem frostman_close_pair_energy_one_to_three_sandwich (K M A : ℕ)
    (U : Finset (Fin K → Bool)) (hU : ∀ u ∈ U, onesTotal K (extendWord K u) = A) :
    let E_mod := ∑ x : ZMod (2 ^ M),
      (((U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ)) ^ 2
    E_mod ≤ (frostmanClosePairEnergy K M A U : ℝ) ∧
      (frostmanClosePairEnergy K M A U : ℝ) ≤ 3 * E_mod := by
  intro E_mod
  have hcell_eq : E_mod = ∑ q ∈ Finset.range (2 ^ M),
      (((U.filter (fun u => zeroPadLiftVal K M A (extendWord K u) / 2 ^ K = q)).card : ℝ)) ^ 2 :=
    renyi2_wordShortcutOut_eq_dyadic_cell_sum K M A U hU
  let qFun : (Fin K → Bool) → ℕ := fun u => zeroPadLiftVal K M A (extendWord K u) / 2 ^ K
  let U_q : ℕ → Finset (Fin K → Bool) := fun q => U.filter (fun u => qFun u = q)
  have h2K_pos : 0 < 2 ^ K := pow_pos (by decide) K
  have hq_lt : ∀ u : Fin K → Bool, qFun u < 2 ^ M := fun u => by
    dsimp [qFun]
    have hlt : zeroPadLiftVal K M A (extendWord K u) < 2 ^ K * 2 ^ M := by
      unfold zeroPadLiftVal
      rw [← pow_add]
      exact ZMod.val_lt _
    exact Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hlt)
  have hdisj_eq : Set.PairwiseDisjoint (Finset.range (2 ^ M) : Set ℕ) (fun q => U_q q ×ˢ U_q q) := by
    intro q₁ _ q₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_product, Finset.mem_filter] at hp1 hp2
    exact hne (hp1.1.2.symm.trans hp2.1.2)
  have hsub_eq : (Finset.range (2 ^ M)).biUnion (fun q => U_q q ×ˢ U_q q) ⊆
      (U ×ˢ U).filter (fun p =>
        ((zeroPadLiftVal K M A (extendWord K p.1) : ℤ) -
          (zeroPadLiftVal K M A (extendWord K p.2) : ℤ)).natAbs < 2 ^ K) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨q, _, hpq⟩
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hpq
    have hL1 : zeroPadLiftVal K M A (extendWord K p.1) =
        2 ^ K * q + zeroPadLiftVal K M A (extendWord K p.1) % 2 ^ K := by
      have hm := (Nat.div_add_mod (zeroPadLiftVal K M A (extendWord K p.1)) (2 ^ K)).symm
      rwa [show zeroPadLiftVal K M A (extendWord K p.1) / 2 ^ K = q from hpq.1.2] at hm
    have hL2 : zeroPadLiftVal K M A (extendWord K p.2) =
        2 ^ K * q + zeroPadLiftVal K M A (extendWord K p.2) % 2 ^ K := by
      have hm := (Nat.div_add_mod (zeroPadLiftVal K M A (extendWord K p.2)) (2 ^ K)).symm
      rwa [show zeroPadLiftVal K M A (extendWord K p.2) / 2 ^ K = q from hpq.2.2] at hm
    have hr1 : zeroPadLiftVal K M A (extendWord K p.1) % 2 ^ K < 2 ^ K := Nat.mod_lt _ h2K_pos
    have hr2 : zeroPadLiftVal K M A (extendWord K p.2) % 2 ^ K < 2 ^ K := Nat.mod_lt _ h2K_pos
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpq.1.1, hpq.2.1⟩, ?_⟩
    rw [hL1, hL2]
    omega
  have hlb_nat : ∑ q ∈ Finset.range (2 ^ M), (U_q q).card ^ 2 ≤ frostmanClosePairEnergy K M A U := by
    calc ∑ q ∈ Finset.range (2 ^ M), (U_q q).card ^ 2
        = ∑ q ∈ Finset.range (2 ^ M), (U_q q ×ˢ U_q q).card :=
          Finset.sum_congr rfl fun q _ => (by rw [Finset.card_product, sq])
      _ = ((Finset.range (2 ^ M)).biUnion (fun q => U_q q ×ˢ U_q q)).card :=
          (Finset.card_biUnion hdisj_eq).symm
      _ ≤ frostmanClosePairEnergy K M A U := Finset.card_le_card hsub_eq
  have hlb : E_mod ≤ (frostmanClosePairEnergy K M A U : ℝ) := by
    rw [hcell_eq]
    exact_mod_cast hlb_nat
  let S_eq := (Finset.range (2 ^ M)).biUnion (fun q => U_q q ×ˢ U_q q)
  let S_up := (Finset.range (2 ^ M)).biUnion (fun q => U_q q ×ˢ U_q (q + 1))
  let S_dn := (Finset.range (2 ^ M)).biUnion (fun q => U_q (q + 1) ×ˢ U_q q)
  have hclose_adj : ∀ u₁ u₂ : Fin K → Bool,
      ((zeroPadLiftVal K M A (extendWord K u₁) : ℤ) -
        (zeroPadLiftVal K M A (extendWord K u₂) : ℤ)).natAbs < 2 ^ K →
      qFun u₁ = qFun u₂ ∨ qFun u₂ = qFun u₁ + 1 ∨ qFun u₁ = qFun u₂ + 1 := by
    intro u₁ u₂ hlt
    let L₁ := zeroPadLiftVal K M A (extendWord K u₁)
    let L₂ := zeroPadLiftVal K M A (extendWord K u₂)
    have hdec1 : L₁ = 2 ^ K * qFun u₁ + L₁ % 2 ^ K := (Nat.div_add_mod L₁ (2 ^ K)).symm
    have hdec2 : L₂ = 2 ^ K * qFun u₂ + L₂ % 2 ^ K := (Nat.div_add_mod L₂ (2 ^ K)).symm
    have hr1 : L₁ % 2 ^ K < 2 ^ K := Nat.mod_lt _ h2K_pos
    have hr2 : L₂ % 2 ^ K < 2 ^ K := Nat.mod_lt _ h2K_pos
    by_contra hnot
    by_cases h12 : qFun u₁ ≤ qFun u₂
    · have hge2 : qFun u₁ + 2 ≤ qFun u₂ := by omega
      have hq : 2 ^ K * qFun u₁ + 2 * 2 ^ K ≤ 2 ^ K * qFun u₂ := by
        calc 2 ^ K * qFun u₁ + 2 * 2 ^ K = 2 ^ K * (qFun u₁ + 2) := by ring
          _ ≤ 2 ^ K * qFun u₂ := Nat.mul_le_mul_left _ hge2
      have hdiff_nat : 2 ^ K ≤ L₂ - L₁ := by omega
      omega
    · have hge2 : qFun u₂ + 2 ≤ qFun u₁ := by omega
      have hq : 2 ^ K * qFun u₂ + 2 * 2 ^ K ≤ 2 ^ K * qFun u₁ := by
        calc 2 ^ K * qFun u₂ + 2 * 2 ^ K = 2 ^ K * (qFun u₂ + 2) := by ring
          _ ≤ 2 ^ K * qFun u₁ := Nat.mul_le_mul_left _ hge2
      have hdiff_nat : 2 ^ K ≤ L₁ - L₂ := by omega
      omega
  have hsub_up : (U ×ˢ U).filter (fun p =>
      ((zeroPadLiftVal K M A (extendWord K p.1) : ℤ) -
        (zeroPadLiftVal K M A (extendWord K p.2) : ℤ)).natAbs < 2 ^ K) ⊆
      S_eq ∪ (S_up ∪ S_dn) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    rcases hclose_adj p.1 p.2 hp.2 with hq | hq | hq
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨qFun p.1, Finset.mem_range.mpr (hq_lt p.1),
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp.1.1, rfl⟩,
          Finset.mem_filter.mpr ⟨hp.1.2, hq.symm⟩⟩⟩)
    · refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨qFun p.1, Finset.mem_range.mpr (hq_lt p.1), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hp.1.1, rfl⟩, Finset.mem_filter.mpr ⟨hp.1.2, hq⟩⟩⟩))
    · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨qFun p.2, Finset.mem_range.mpr (hq_lt p.2), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hp.1.1, hq⟩, Finset.mem_filter.mpr ⟨hp.1.2, rfl⟩⟩⟩))
  have hcard_ub_nat : frostmanClosePairEnergy K M A U ≤
      ∑ q ∈ Finset.range (2 ^ M), (U_q q).card ^ 2 +
        2 * ∑ q ∈ Finset.range (2 ^ M), (U_q q).card * (U_q (q + 1)).card := by
    have hu1 : frostmanClosePairEnergy K M A U ≤ S_eq.card + (S_up.card + S_dn.card) :=
      (Finset.card_le_card hsub_up).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have hSeq : S_eq.card = ∑ q ∈ Finset.range (2 ^ M), (U_q q).card ^ 2 := by
      dsimp [S_eq]; rw [Finset.card_biUnion hdisj_eq]
      exact Finset.sum_congr rfl fun q _ => by rw [Finset.card_product, sq]
    have hSup : S_up.card ≤ ∑ q ∈ Finset.range (2 ^ M), (U_q q).card * (U_q (q + 1)).card := by
      dsimp [S_up]; exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun q _ => by rw [Finset.card_product])
    have hSdn : S_dn.card ≤ ∑ q ∈ Finset.range (2 ^ M), (U_q q).card * (U_q (q + 1)).card := by
      dsimp [S_dn]; exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun q _ => by rw [Finset.card_product, mul_comm])
    omega
  have hc_top : (U_q (2 ^ M)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _; exact (hq_lt u).ne
  have hcs_shift : 2 * ∑ q ∈ Finset.range (2 ^ M), ((U_q q).card : ℝ) * ((U_q (q + 1)).card : ℝ) ≤
      2 * ∑ q ∈ Finset.range (2 ^ M), ((U_q q).card : ℝ) ^ 2 := by
    have hpt : 2 * ∑ q ∈ Finset.range (2 ^ M), ((U_q q).card : ℝ) * ((U_q (q + 1)).card : ℝ) ≤
        ∑ q ∈ Finset.range (2 ^ M), (((U_q q).card : ℝ) ^ 2 + ((U_q (q + 1)).card : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      nlinarith [sq_nonneg (((U_q q).card : ℝ) - ((U_q (q + 1)).card : ℝ))]
    have hshift : ∑ q ∈ Finset.range (2 ^ M), ((U_q (q + 1)).card : ℝ) ^ 2 ≤
        ∑ q ∈ Finset.range (2 ^ M), ((U_q q).card : ℝ) ^ 2 := by
      have h2M_pos : 0 < 2 ^ M := pow_pos (by decide) M
      have hsum_succ := Finset.sum_range_succ (fun q => ((U_q q).card : ℝ) ^ 2) (2 ^ M)
      have hsum_succ' := Finset.sum_range_succ' (fun q => ((U_q q).card : ℝ) ^ 2) (2 ^ M)
      have hzero : ((U_q (2 ^ M)).card : ℝ) ^ 2 = 0 := by rw [hc_top]; norm_num
      have h0nn : 0 ≤ ((U_q 0).card : ℝ) ^ 2 := by positivity
      linarith only [hsum_succ, hsum_succ', hzero, h0nn]
    rw [Finset.sum_add_distrib] at hpt
    linarith only [hpt, hshift]
  have hub_R : (frostmanClosePairEnergy K M A U : ℝ) ≤ 3 * E_mod := by
    have hR : (frostmanClosePairEnergy K M A U : ℝ) ≤
        ∑ q ∈ Finset.range (2 ^ M), ((U_q q).card : ℝ) ^ 2 +
          2 * ∑ q ∈ Finset.range (2 ^ M), ((U_q q).card : ℝ) * ((U_q (q + 1)).card : ℝ) := by
      exact_mod_cast hcard_ub_nat
    rw [hcell_eq]
    linarith only [hR, hcs_shift]
  exact ⟨hlb, hub_R⟩

/-! ## 2. Exact `TubeOutputModTwoPowL2Bound ↔ TubeFrostmanClosePairQuasiUniformBound` Equivalence (`0` Premises) -/

/-- Frostman close-pair `L^2` quasi-uniformity on fixed-`A` tube strips. -/
def TubeFrostmanClosePairQuasiUniformBound : Prop :=
  ∀ W_strip : ℝ, 0 ≤ W_strip →
    (65 : ℝ) * W_strip + (64 : ℝ) * |(65 : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 114 →
    ∃ C_frost : ℝ, 1 ≤ C_frost ∧ ∀ (a_base : ℝ) (K M A : ℕ), 1 ≤ K → 1 ≤ M → A ≤ K →
      let U := (Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip K)).filter
        (fun u => onesTotal K (extendWord K u) = A)
      (frostmanClosePairEnergy K M A U : ℝ) ≤
        C_frost * ((U.card : ℝ) + (U.card : ℝ) ^ 2 / (2 : ℝ) ^ M)

/-- **Exact Frostman Close-Pair Equivalence (`0` Premises, `Track 62C`, `#442`):**
`TubeOutputModTwoPowL2Bound` holds iff `TubeFrostmanClosePairQuasiUniformBound` holds. -/
theorem tube_output_l2_iff_frostman_close_pair_quasi_uniform :
    TubeOutputModTwoPowL2Bound ↔ TubeFrostmanClosePairQuasiUniformBound := by
  constructor
  · intro h_l2 W_strip hW_nn hW_lt
    obtain ⟨C_disp, hCd1, hbd⟩ := h_l2 W_strip hW_nn hW_lt
    refine ⟨3 * C_disp, by linarith only [hCd1], fun a_base K M A hK hM hAK => ?_⟩
    set U := (Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip K)).filter
      (fun u => onesTotal K (extendWord K u) = A)
    have hU : ∀ u ∈ U, onesTotal K (extendWord K u) = A := fun u hu => (Finset.mem_filter.mp hu).2
    have hsand := frostman_close_pair_energy_one_to_three_sandwich K M A U hU
    have hl2 := hbd a_base K M A hK hM hAK
    dsimp only at hsand hl2
    have h3 : (frostmanClosePairEnergy K M A U : ℝ) ≤
        3 * (C_disp * ((U.card : ℝ) + (U.card : ℝ) ^ 2 / (2 : ℝ) ^ M)) :=
      hsand.2.trans (mul_le_mul_of_nonneg_left hl2 (by norm_num))
    linarith only [h3]
  · intro h_fr W_strip hW_nn hW_lt
    obtain ⟨C_frost, hCf1, hbd⟩ := h_fr W_strip hW_nn hW_lt
    refine ⟨C_frost, hCf1, fun a_base K M A hK hM hAK => ?_⟩
    set U := (Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip K)).filter
      (fun u => onesTotal K (extendWord K u) = A)
    have hU : ∀ u ∈ U, onesTotal K (extendWord K u) = A := fun u hu => (Finset.mem_filter.mp hu).2
    have hsand := frostman_close_pair_energy_one_to_three_sandwich K M A U hU
    have hfr := hbd a_base K M A hK hM hAK
    dsimp only at hsand hfr
    exact hsand.1.trans hfr

/-! ## 3. Pairwise Disjoint `mod 2^M` AP Short Windows (`0` Premises) -/

/-- Upper integer endpoint `⌊2^K (2^M r + xval) / 3^A⌋` of the `r`-th residue-`x` AP window. -/
def apWindowHi (K M A r xval : ℕ) : ℕ :=
  (2 ^ K * (2 ^ M * r + xval)) / 3 ^ A

/-- Short interval `[apWindowHi K M A r xval - W_nat, apWindowHi K M A r xval]` in `ℤ`-lift space. -/
noncomputable def apShortWindow (a_base W_strip : ℝ) (K M A r xval : ℕ) : Finset ℕ :=
  let W_nat := Nat.floor ((3 : ℝ) ^ (W_strip - a_base) * (K : ℝ))
  Finset.Icc (apWindowHi K M A r xval - W_nat) (apWindowHi K M A r xval)

/-- **Pairwise Disjoint `mod 2^M` AP Short-Window Partition (`0` Premises, `Track 62C`, `#442`):**
On any fixed-`A` tube strip `(a_base, W_strip)` with
`3^W_strip * (3^(W_strip - a_base) * K + 2) < 2^M`:
1. Every `u ∈ U` in residue class `x (mod 2^M)` embeds its unique `K`-bit integer lift
   `(wordLift K (extendWord K u)).val` into `apShortWindow a_base W_strip K M A r x.val`
   (`r = wordShortcutOut K (extendWord K u) / 2^M`); and
2. If `U.Nonempty`, windows for distinct `r₁ ≠ r₂` are pairwise disjoint. -/
theorem ap_short_windows_pairwise_disjoint_on_tube (a_base W_strip : ℝ) (hW_nn : 0 ≤ W_strip)
    (K M A : ℕ) (hgap : (3 : ℝ) ^ (a_base + W_strip) * ((3 : ℝ) ^ (W_strip - a_base) * (K : ℝ) + 2) < (2 : ℝ) ^ M) :
    let U := (Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip K)).filter
      (fun u => onesTotal K (extendWord K u) = A)
    (∀ u ∈ U, ∀ x : ZMod (2 ^ M), (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x →
      let r := wordShortcutOut K (extendWord K u) / 2 ^ M
      (wordLift K (extendWord K u)).val ∈ apShortWindow a_base W_strip K M A r x.val) ∧
    (U.Nonempty → ∀ x : ZMod (2 ^ M), ∀ r₁ r₂ : ℕ, r₁ ≠ r₂ →
      Disjoint (apShortWindow a_base W_strip K M A r₁ x.val)
        (apShortWindow a_base W_strip K M A r₂ x.val)) := by
  intro U
  have h3A_base : ∀ u ∈ U, (3 : ℝ) ^ a_base * (2 : ℝ) ^ K ≤ (3 : ℝ) ^ A := fun u hu => by
    have hm := Finset.mem_filter.mp hu
    have hstrip := (Finset.mem_filter.mp hm.1).2
    have hK := hstrip K le_rfl
    have hA_eq : finOnesPrefix K u = A := by rw [finOnesPrefix_eq_onesTotal_extend]; exact hm.2
    have hrpow : (3 : ℝ) ^ a_base * (2 : ℝ) ^ K =
        (3 : ℝ) ^ (a_base + (K : ℝ) * (Real.log 2 / Real.log 3)) := by
      rw [Real.rpow_add (by norm_num), three_rpow_mul_alpha_eq_two, Real.rpow_natCast]
    rw [hrpow, ← Real.rpow_natCast (3 : ℝ) A, ← hA_eq]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hK.1])
  have h3A_pos : (0 : ℝ) < (3 : ℝ) ^ A := by positivity
  refine ⟨fun u hu x hmod => ?_, fun hUne x r₁ r₂ hne => ?_⟩
  · dsimp only
    let r := wordShortcutOut K (extendWord K u) / 2 ^ M
    have hm := Finset.mem_filter.mp hu
    have hstrip := (Finset.mem_filter.mp hm.1).2
    have hA_eq : onesTotal K (extendWord K u) = A := hm.2
    let y := wordShortcutOut K (extendWord K u)
    let xval := (wordLift K (extendWord K u)).val
    have hrem : y % 2 ^ M = x.val := by
      have hv := congrArg ZMod.val hmod
      rwa [ZMod.val_natCast] at hv
    have hy_eq : y = 2 ^ M * r + x.val := by rw [← hrem]; exact (Nat.div_add_mod y (2 ^ M)).symm
    have hsc := wordShortcutOut_mul_two_pow K (extendWord K u)
    rw [hA_eq] at hsc
    have hm_eq : 3 ^ A * xval + wordC K (extendWord K u) = 2 ^ K * (2 ^ M * r + x.val) := by
      rw [← hy_eq]; exact hsc.symm
    have hx_le_hi : xval ≤ apWindowHi K M A r x.val := by
      unfold apWindowHi
      exact Nat.le_div_iff_mul_le (pow_pos (by decide) A) |>.mpr
        (by rw [mul_comm]; omega)
    have hC_bd := tube_strip_wordC_linear_bound a_base W_strip hW_nn K u hstrip
    have hbase_bd := h3A_base u hu
    have hdiff_R : ((apWindowHi K M A r x.val - xval : ℕ) : ℝ) * (3 : ℝ) ^ A ≤
        (wordC K (extendWord K u) : ℝ) := by
      have hhi_mul : (apWindowHi K M A r x.val : ℝ) * (3 : ℝ) ^ A ≤
          (2 : ℝ) ^ K * ((2 : ℝ) ^ M * (r : ℝ) + (x.val : ℝ)) := by
        exact_mod_cast Nat.div_mul_le_self (2 ^ K * (2 ^ M * r + x.val)) (3 ^ A)
      have hm_R : (2 : ℝ) ^ K * ((2 : ℝ) ^ M * (r : ℝ) + (x.val : ℝ)) =
          (3 : ℝ) ^ A * (xval : ℝ) + (wordC K (extendWord K u) : ℝ) := by
        exact_mod_cast hm_eq.symm
      rw [Nat.cast_sub hx_le_hi]
      linarith only [hhi_mul, hm_R]
    have hC_3A : (wordC K (extendWord K u) : ℝ) ≤
        ((3 : ℝ) ^ (W_strip - a_base) * (K : ℝ)) * (3 : ℝ) ^ A := by
      have h3split : (3 : ℝ) ^ W_strip = (3 : ℝ) ^ (W_strip - a_base) * (3 : ℝ) ^ a_base := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      calc (wordC K (extendWord K u) : ℝ)
          ≤ (3 : ℝ) ^ W_strip * (K : ℝ) * (2 : ℝ) ^ K := hC_bd
        _ = ((3 : ℝ) ^ (W_strip - a_base) * (K : ℝ)) * ((3 : ℝ) ^ a_base * (2 : ℝ) ^ K) := by
            rw [h3split]; ring
        _ ≤ ((3 : ℝ) ^ (W_strip - a_base) * (K : ℝ)) * (3 : ℝ) ^ A :=
            mul_le_mul_of_nonneg_left hbase_bd (by positivity)
    have hdiff_le : ((apWindowHi K M A r x.val - xval : ℕ) : ℝ) ≤
        (3 : ℝ) ^ (W_strip - a_base) * (K : ℝ) := by nlinarith only [hdiff_R, hC_3A, h3A_pos]
    let W_nat := Nat.floor ((3 : ℝ) ^ (W_strip - a_base) * (K : ℝ))
    have hdiff_nat : apWindowHi K M A r x.val - xval ≤ W_nat := by
      have hlt_fl : ((apWindowHi K M A r x.val - xval : ℕ) : ℝ) < (W_nat : ℝ) + 1 :=
        lt_of_le_of_lt hdiff_le (Nat.lt_floor_add_one _)
      have : apWindowHi K M A r x.val - xval < W_nat + 1 := by exact_mod_cast hlt_fl
      omega
    exact Finset.mem_Icc.mpr ⟨by dsimp [xval, r] at hdiff_nat hx_le_hi ⊢; omega, by dsimp [xval, r] at hx_le_hi ⊢; exact hx_le_hi⟩
  · rcases hUne with ⟨u₀, hu₀⟩
    have hm0 := Finset.mem_filter.mp hu₀
    have hstrip0 := (Finset.mem_filter.mp hm0.1).2
    have hA0 : onesTotal K (extendWord K u₀) = A := hm0.2
    have h3A_ub : (3 : ℝ) ^ A ≤ (3 : ℝ) ^ (a_base + W_strip) * (2 : ℝ) ^ K := by
      have hK := hstrip0 K le_rfl
      have hA_eq : finOnesPrefix K u₀ = A := by rw [finOnesPrefix_eq_onesTotal_extend]; exact hA0
      have hrpow : (3 : ℝ) ^ (a_base + W_strip) * (2 : ℝ) ^ K =
          (3 : ℝ) ^ (a_base + W_strip + (K : ℝ) * (Real.log 2 / Real.log 3)) := by
        rw [← Real.rpow_natCast (2 : ℝ) K, ← three_rpow_mul_alpha_eq_two (K : ℝ),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      rw [hrpow, ← Real.rpow_natCast (3 : ℝ) A, ← hA_eq]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hK.2])
    let W_nat := Nat.floor ((3 : ℝ) ^ (W_strip - a_base) * (K : ℝ))
    have hW_fl : (W_nat : ℝ) ≤ (3 : ℝ) ^ (W_strip - a_base) * (K : ℝ) := Nat.floor_le (by positivity)
    have hW_mul : ((W_nat : ℝ) + 2) * (3 : ℝ) ^ A < (2 : ℝ) ^ (K + M) := by
      calc ((W_nat : ℝ) + 2) * (3 : ℝ) ^ A
          ≤ ((3 : ℝ) ^ (W_strip - a_base) * (K : ℝ) + 2) * ((3 : ℝ) ^ (a_base + W_strip) * (2 : ℝ) ^ K) :=
            mul_le_mul (by linarith only [hW_fl]) h3A_ub (by positivity) (by positivity)
        _ = ((3 : ℝ) ^ (a_base + W_strip) * ((3 : ℝ) ^ (W_strip - a_base) * (K : ℝ) + 2)) * (2 : ℝ) ^ K := by ring
        _ < (2 : ℝ) ^ M * (2 : ℝ) ^ K := mul_lt_mul_of_pos_right hgap (by positivity)
        _ = (2 : ℝ) ^ (K + M) := by rw [pow_add]; ring
    have hW_nat : (W_nat + 1) * 3 ^ A < 2 ^ (K + M) := by
      have hlt_R : ((W_nat + 1 : ℕ) : ℝ) * (3 : ℝ) ^ A < (2 : ℝ) ^ (K + M) := by
        have hpos : (0 : ℝ) < (3 : ℝ) ^ A := by positivity
        push_cast
        nlinarith only [hW_mul, hpos]
      exact_mod_cast hlt_R
    have hord : ∀ s₁ s₂ : ℕ, s₁ < s₂ →
        apWindowHi K M A s₁ x.val + W_nat < apWindowHi K M A s₂ x.val := fun s₁ s₂ hs => by
      have h3p : 0 < 3 ^ A := pow_pos (by decide) A
      have h1 : apWindowHi K M A s₁ x.val * 3 ^ A ≤ 2 ^ K * (2 ^ M * s₁ + x.val) :=
        Nat.div_mul_le_self _ _
      have h2 : 2 ^ K * (2 ^ M * s₂ + x.val) < (apWindowHi K M A s₂ x.val + 1) * 3 ^ A := by
        rw [add_mul, one_mul]
        exact Nat.lt_div_mul_add h3p
      have hstep_gap : 2 ^ K * (2 ^ M * s₁ + x.val) + 2 ^ (K + M) ≤ 2 ^ K * (2 ^ M * s₂ + x.val) := by
        have hs1 : s₁ + 1 ≤ s₂ := hs
        have heq : 2 ^ K * (2 ^ M * s₁ + x.val) + 2 ^ (K + M) =
            2 ^ K * (2 ^ M * (s₁ + 1) + x.val) := by
          rw [pow_add]; ring
        rw [heq]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hs1) _)
      have hmul_lt : (apWindowHi K M A s₁ x.val + W_nat + 1) * 3 ^ A <
          (apWindowHi K M A s₂ x.val + 1) * 3 ^ A := by
        calc (apWindowHi K M A s₁ x.val + W_nat + 1) * 3 ^ A
            = apWindowHi K M A s₁ x.val * 3 ^ A + (W_nat + 1) * 3 ^ A := by ring
          _ < 2 ^ K * (2 ^ M * s₁ + x.val) + 2 ^ (K + M) := Nat.add_lt_add_of_le_of_lt h1 hW_nat
          _ ≤ 2 ^ K * (2 ^ M * s₂ + x.val) := hstep_gap
          _ < (apWindowHi K M A s₂ x.val + 1) * 3 ^ A := h2
      have hlt_ab := Nat.lt_of_mul_lt_mul_right hmul_lt
      omega
    rcases lt_or_gt_of_ne hne with h12 | h21
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [apShortWindow, Finset.mem_Icc] at hz1 hz2
      have hg := hord r₁ r₂ h12
      omega
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [apShortWindow, Finset.mem_Icc] at hz1 hz2
      have hg := hord r₂ r₁ h21
      omega

/-- **Principal Declaration `#442` (`Track 62C`: OpenAI Family 148 Frostman `[1, 3]` Sandwich,
`TubeOutputModTwoPowL2Bound` Equivalence, & Pairwise Disjoint `mod 2^M` AP Short Windows):** -/
theorem openai_family148_frostman_close_pair_sandwich_and_disjoint_ap_windows :
    (∀ K M A : ℕ, ∀ U : Finset (Fin K → Bool), (∀ u ∈ U, onesTotal K (extendWord K u) = A) →
      let E_mod := ∑ x : ZMod (2 ^ M),
        (((U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ)) ^ 2
      E_mod ≤ (frostmanClosePairEnergy K M A U : ℝ) ∧
        (frostmanClosePairEnergy K M A U : ℝ) ≤ 3 * E_mod) ∧
    (TubeOutputModTwoPowL2Bound ↔ TubeFrostmanClosePairQuasiUniformBound) ∧
    (∀ (a_base W_strip : ℝ), 0 ≤ W_strip → ∀ (K M A : ℕ),
      (3 : ℝ) ^ (a_base + W_strip) * ((3 : ℝ) ^ (W_strip - a_base) * (K : ℝ) + 2) < (2 : ℝ) ^ M →
      let U := (Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip K)).filter
        (fun u => onesTotal K (extendWord K u) = A)
      (∀ u ∈ U, ∀ x : ZMod (2 ^ M), (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x →
        let r := wordShortcutOut K (extendWord K u) / 2 ^ M
        (wordLift K (extendWord K u)).val ∈ apShortWindow a_base W_strip K M A r x.val) ∧
      (U.Nonempty → ∀ x : ZMod (2 ^ M), ∀ r₁ r₂ : ℕ, r₁ ≠ r₂ →
        Disjoint (apShortWindow a_base W_strip K M A r₁ x.val)
          (apShortWindow a_base W_strip K M A r₂ x.val))) :=
  ⟨frostman_close_pair_energy_one_to_three_sandwich,
   tube_output_l2_iff_frostman_close_pair_quasi_uniform,
   ap_short_windows_pairwise_disjoint_on_tube⟩

end CollatzAnalytic.OpenAIFamily148FrostmanClosePairAndDisjointAPWindowCore

-- APAF Bioinformatics | OpenAIFamily148FrostmanClosePairAndDisjointAPWindowCore.lean | Approved | 2026-12-16
