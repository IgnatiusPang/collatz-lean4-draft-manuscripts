/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.FejerSpectralMeasureAndAvgLowPassBase
import CollatzAnalytic.SpitzerBallotRenewalAndMeanderBound
import CollatzAnalytic.SharpEntropyValleyAndCarryModes

/-!
# Suffix `2`-Adic Peeling Orthogonality & Sub-Korec Exemption (`Track 51A` Part 2)

Formalises Track 51A Part 2 on top of `FejerSpectralMeasureAndAvgLowPassBase`:

1. **Suffix `2`-Adic Peeling Orthogonality:**
   - `suffix_peeling_wordLift_diff_circDist_ge` and `suffix_peeling_fejer_l2_diagonal_eq`:
     for every canonical root `w₀ ∈ canonBallotWords3 (K + M)`, distinct suffix configurations
     on `suffixActiveTriples K M w₀` (`3 * r ≥ K`) induce minimum `2`-adic shift valuation
     `3 * r_*` or `3 * r_* + 1` (`max v₂(δ) = 1 < 3`), separating `wordLift` by `≥ 2^K`
     and eliminating all off-diagonal Fejér cross-terms so the `muFejer`-weighted `L²`
     Fourier mass equals `(1 / 3) ^ (suffixActiveTriples K M w₀).card`.
2. **Clean-Room `ExceptionalFrequencyDensityBudget` & Sub-Korec Exemption:**
   - `ExceptionalFrequencyDensityBudget δ η C_E C_nr` and
     `sub_korec_strict_valley_sparsity_of_exceptional_freq_budget`: reduces breaking
     Korec's exponent `H₂(log₃ 2)` strictly below Korec without worst-case `sup_ξ` bounds.
   - `ExceptionalMacroFreeFreqBudget` and
     `macroscopic_free_exceptional_budget_closes_exp_cellTV_and_w1`: exponential `cellTV`
     and `w1Dist` closure when exceptional modes stay outside the Fejér `cellTV` band.
-/

namespace CollatzAnalytic.SuffixTwoAdicPeelingAndSubKorecExemptionCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore
open CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.FejerShortIntervalCore
open CollatzAnalytic.FejerCellLowPassCore
open CollatzAnalytic.SwapHypercubeCore
open CollatzAnalytic.ThreeBlockSwapHypercubeCore
open CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.WassersteinAntipodalCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore
open CollatzAnalytic.SpitzerBallotCore
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.SharpEntropyValleyAndCarryModes
open CollatzAnalytic.SpitzerBallotRenewalAndMeanderBound
open CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore
open CollatzAnalytic.Tier3CNoSkippingValleyLadder
open CollatzAnalytic.SubExponentialSqrtValleySparsity
open CollatzAnalytic.FejerSpectralMeasureAndAvgLowPassBase

private instance instNeZeroTwoPowSTAP (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. Suffix `2`-Adic Peeling Orthogonality (`0` Off-Diagonal Fejér Cross-Terms) -/

/-- Active `3`-blocks located strictly at or after the dyadic horizon `K ≤ 3 * r`. -/
def suffixActiveTriples (K M : ℕ) (w₀ : Fin (K + M) → Bool) : Finset (Fin ((K + M) / 3)) :=
  (activeTripleSet (K + M) w₀).filter (fun r => K ≤ 3 * r.1)

private lemma zmod_val_mod2_eq {L : ℕ} (hL : 1 ≤ L) (n : ℕ) :
    ((n : ZMod (2 ^ L))).val % 2 = n % 2 := by
  rw [ZMod.val_natCast, Nat.mod_mod_of_dvd n (dvd_pow_self 2 (by omega))]

private lemma zmod_odd_mul {L : ℕ} (hL : 1 ≤ L) {a b : ZMod (2 ^ L)}
    (ha : a.val % 2 = 1) (hb : b.val % 2 = 1) : (a * b).val % 2 = 1 := by
  rw [ZMod.val_mul, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega)), Nat.mul_mod, ha, hb]

private lemma zmod_odd_neg {L : ℕ} (hL : 1 ≤ L) {a : ZMod (2 ^ L)} (ha : a.val % 2 = 1) :
    (-a).val % 2 = 1 := by
  have hne : a ≠ 0 := by intro h0; subst h0; simp at ha
  have hneg : (-a).val = 2 ^ L - a.val := by
    have := ZMod.neg_val a; simp only [hne, ↓reduceIte] at this; exact this
  have h2L : 2 ^ L % 2 = 0 := by
    rcases dvd_pow_self 2 (by omega : L ≠ 0) with ⟨m, hm⟩; omega
  have hlt : a.val < 2 ^ L := ZMod.val_lt a
  omega

private lemma zmod_odd_pow_val {L : ℕ} (hL : 1 ≤ L) {u : ZMod (2 ^ L)} (hu : u.val % 2 = 1) :
    ∀ k : ℕ, (u ^ k).val % 2 = 1
  | 0 => by
    have : Fact (1 < 2 ^ L) := ⟨one_lt_pow₀ (by decide : 1 < 2) (by omega)⟩
    simp [ZMod.val_one]
  | k + 1 => by rw [pow_succ]; exact zmod_odd_mul hL (zmod_odd_pow_val hL hu k) hu

private lemma inv3ZMod_val_odd {L : ℕ} (hL : 1 ≤ L) : (inv3ZMod L).val % 2 = 1 := by
  have : Fact (1 < 2 ^ L) := ⟨one_lt_pow₀ (by decide : 1 < 2) (by omega)⟩
  have hmod := congrArg (fun z : ZMod (2 ^ L) => z.val % 2) (three_inv3_cancel L)
  have h3d : (3 : ZMod (2 ^ L)).val % 2 = 1 := by simpa using zmod_val_mod2_eq hL 3
  have h3v : ((3 : ZMod (2 ^ L)) * inv3ZMod L).val % 2 = (3 * (inv3ZMod L).val) % 2 := by
    rw [ZMod.val_mul, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega)), Nat.mul_mod, h3d]; omega
  rw [ZMod.val_one] at hmod
  omega

private lemma zmod_odd_add_two_mul_odd {L : ℕ} (hL : 1 ≤ L) {u : ZMod (2 ^ L)}
    (hu : u.val % 2 = 1) (v : ZMod (2 ^ L)) :
    (u + 2 * v).val % 2 = 1 := by
  have h2d : (2 : ZMod (2 ^ L)).val % 2 = 0 := by simpa using zmod_val_mod2_eq hL 2
  have h2v : ((2 : ZMod (2 ^ L)) * v).val % 2 = 0 := by
    rw [ZMod.val_mul, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega)), Nat.mul_mod, h2d]
    norm_num
  rw [ZMod.val_add, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]
  omega

private lemma tripleShiftZMod_diff_form {L : ℕ} (hL : 1 ≤ L) (w₀ : Fin L → Bool)
    (r : Fin (L / 3)) {j₁ j₂ : Fin 3} (hj : j₁ ≠ j₂) :
    ∃ (e : ℕ) (u : ZMod (2 ^ L)),
      (e = 3 * r.1 ∨ e = 3 * r.1 + 1) ∧ u.val % 2 = 1 ∧
      tripleShiftZMod L w₀ r j₁ - tripleShiftZMod L w₀ r j₂ = (2 : ZMod (2 ^ L)) ^ e * u := by
  unfold tripleShiftZMod
  set a := tripleOnesBefore L w₀ r.1
  set inv3 := inv3ZMod L
  have hpow : ∀ k : ℕ, (inv3 ^ k).val % 2 = 1 := zmod_odd_pow_val hL (inv3ZMod_val_odd hL)
  have hodd3 : ∀ k : ℕ, ((3 : ZMod (2 ^ L)) * inv3 ^ k).val % 2 = 1 := fun k =>
    zmod_odd_mul hL (by simpa using zmod_val_mod2_eq hL 3) (hpow k)
  have hodd5 : ∀ k : ℕ, ((5 : ZMod (2 ^ L)) * inv3 ^ k).val % 2 = 1 := fun k =>
    zmod_odd_mul hL (by simpa using zmod_val_mod2_eq hL 5) (hpow k)
  have hj1 := j₁.2; have hj2 := j₂.2
  have hne : j₁.1 ≠ j₂.1 := fun h => hj (Fin.ext h)
  by_cases hs1 : tripleBlockSum L w₀ r.1 = 1
  · simp only [hs1, ↓reduceIte]
    interval_cases h1 : j₁.1 <;> interval_cases h2 : j₂.1
    · exact absurd rfl hne
    · exact ⟨3 * r.1, inv3 ^ (a + 1), Or.inl rfl, hpow _, by simp⟩
    · exact ⟨3 * r.1, 3 * inv3 ^ (a + 1), Or.inl rfl, hodd3 _, by simp; ring⟩
    · exact ⟨3 * r.1, -(inv3 ^ (a + 1)), Or.inl rfl, zmod_odd_neg hL (hpow _), by simp⟩
    · exact absurd rfl hne
    · exact ⟨3 * r.1 + 1, inv3 ^ (a + 1), Or.inr rfl, hpow _, by simp [pow_succ]; ring⟩
    · exact ⟨3 * r.1, -(3 * inv3 ^ (a + 1)), Or.inl rfl, zmod_odd_neg hL (hodd3 _), by simp; ring⟩
    · exact ⟨3 * r.1 + 1, -(inv3 ^ (a + 1)), Or.inr rfl, zmod_odd_neg hL (hpow _), by simp [pow_succ]; ring⟩
    · exact absurd rfl hne
  · simp only [hs1, ↓reduceIte]
    interval_cases h1 : j₁.1 <;> interval_cases h2 : j₂.1
    · exact absurd rfl hne
    · exact ⟨3 * r.1 + 1, inv3 ^ (a + 2), Or.inr rfl, hpow _, by simp [pow_succ]; ring⟩
    · exact ⟨3 * r.1, 5 * inv3 ^ (a + 2), Or.inl rfl, hodd5 _, by simp; ring⟩
    · exact ⟨3 * r.1 + 1, -(inv3 ^ (a + 2)), Or.inr rfl, zmod_odd_neg hL (hpow _), by simp [pow_succ]; ring⟩
    · exact absurd rfl hne
    · exact ⟨3 * r.1, 3 * inv3 ^ (a + 2), Or.inl rfl, hodd3 _, by simp; ring⟩
    · exact ⟨3 * r.1, -(5 * inv3 ^ (a + 2)), Or.inl rfl, zmod_odd_neg hL (hodd5 _), by simp; ring⟩
    · exact ⟨3 * r.1, -(3 * inv3 ^ (a + 2)), Or.inl rfl, zmod_odd_neg hL (hodd3 _), by simp; ring⟩
    · exact absurd rfl hne

private lemma tripleShiftZMod_tail_two_pow {L : ℕ} (w₀ : Fin L → Bool)
    (r : Fin (L / 3)) (j : Fin 3) :
    ∃ z : ZMod (2 ^ L), tripleShiftZMod L w₀ r j = (2 : ZMod (2 ^ L)) ^ (3 * r.1) * z := by
  unfold tripleShiftZMod
  set a := tripleOnesBefore L w₀ r.1
  set inv3 := inv3ZMod L
  have hj := j.2
  by_cases hs1 : tripleBlockSum L w₀ r.1 = 1
  · simp only [hs1, ↓reduceIte]
    interval_cases h : j.1
    · exact ⟨0, by simp⟩
    · exact ⟨-(inv3 ^ (a + 1)), by simp⟩
    · exact ⟨-3 * inv3 ^ (a + 1), by simp; ring⟩
  · simp only [hs1, ↓reduceIte]
    interval_cases h : j.1
    · exact ⟨0, by simp⟩
    · exact ⟨-2 * inv3 ^ (a + 2), by simp; ring⟩
    · exact ⟨-5 * inv3 ^ (a + 2), by simp; ring⟩

theorem suffix_peeling_wordLift_diff_circDist_ge {K M : ℕ} (_hK : 1 ≤ K) (_hM : 1 ≤ M)
    {w₀ : Fin (K + M) → Bool} (hw₀ : w₀ ∈ canonBallotWords3 (K + M))
    {c₁ c₂ : Fin ((K + M) / 3) → Fin 3}
    (hc1 : c₁ ∈ choicesSupported (suffixActiveTriples K M w₀))
    (hc2 : c₂ ∈ choicesSupported (suffixActiveTriples K M w₀))
    (hne : c₁ ≠ c₂) :
    2 ^ K ≤ circDist (K + M)
      (wordLift (K + M) (extendWord (K + M) (applyTripleChoicesOn (K + M) w₀ (suffixActiveTriples K M w₀) c₁)) -
       wordLift (K + M) (extendWord (K + M) (applyTripleChoicesOn (K + M) w₀ (suffixActiveTriples K M w₀) c₂))) := by
  let L := K + M
  let T := suffixActiveTriples K M w₀
  have hT_sub : T ⊆ activeTripleSet L w₀ := Finset.filter_subset _ _
  rw [wordLift_applyTripleChoicesOn_eq hw₀ c₁ hT_sub, wordLift_applyTripleChoicesOn_eq hw₀ c₂ hT_sub]
  have hsub_eq : (wordLift L (extendWord L w₀) + ∑ r ∈ T, tripleShiftZMod L w₀ r (c₁ r)) -
      (wordLift L (extendWord L w₀) + ∑ r ∈ T, tripleShiftZMod L w₀ r (c₂ r)) =
      ∑ r ∈ T, (tripleShiftZMod L w₀ r (c₁ r) - tripleShiftZMod L w₀ r (c₂ r)) := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  rw [hsub_eq]
  let D := T.filter (fun r => c₁ r ≠ c₂ r)
  have hD_ne : D.Nonempty := by
    by_contra hemp
    have hD0 : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    apply hne; funext r
    by_cases hrT : r ∈ T
    · by_contra hcr
      have hmem : r ∈ D := Finset.mem_filter.mpr ⟨hrT, hcr⟩
      rw [hD0] at hmem; exact Finset.notMem_empty r hmem
    · exact ((Finset.mem_filter.mp hc1).2 r hrT).trans ((Finset.mem_filter.mp hc2).2 r hrT).symm
  let r_min := D.min' hD_ne
  have hr_min_T : r_min ∈ T := (Finset.mem_filter.mp (Finset.min'_mem D hD_ne)).1
  have hr_min_diff : c₁ r_min ≠ c₂ r_min := (Finset.mem_filter.mp (Finset.min'_mem D hD_ne)).2
  have hact_r : isActiveTripleB L w₀ r_min.1 = true := (Finset.mem_filter.mp (hT_sub hr_min_T)).2
  have hK_r : K ≤ 3 * r_min.1 := (Finset.mem_filter.mp hr_min_T).2
  have h3_lt : 3 * r_min.1 + 2 < L := by
    by_contra hge; unfold isActiveTripleB at hact_r; simp [hge] at hact_r
  obtain ⟨e, u₀, he_case, hu0_odd, hdiff_min⟩ :=
    tripleShiftZMod_diff_form (by omega : 1 ≤ L) w₀ r_min hr_min_diff
  have he_lo : K ≤ e := by rcases he_case with rfl | rfl <;> omega
  have he_lt : e < L := by rcases he_case with rfl | rfl <;> omega
  have hT_split : ∑ r ∈ T, (tripleShiftZMod L w₀ r (c₁ r) - tripleShiftZMod L w₀ r (c₂ r)) =
      (tripleShiftZMod L w₀ r_min (c₁ r_min) - tripleShiftZMod L w₀ r_min (c₂ r_min)) +
      ∑ r ∈ T.erase r_min, (tripleShiftZMod L w₀ r (c₁ r) - tripleShiftZMod L w₀ r (c₂ r)) :=
    (Finset.add_sum_erase T _ hr_min_T).symm
  have htail_div : ∃ v : ZMod (2 ^ L),
      ∑ r ∈ T.erase r_min, (tripleShiftZMod L w₀ r (c₁ r) - tripleShiftZMod L w₀ r (c₂ r)) =
        (2 : ZMod (2 ^ L)) ^ e * (2 * v) := by
    have hper : ∀ r ∈ T.erase r_min, ∃ v_r : ZMod (2 ^ L),
        tripleShiftZMod L w₀ r (c₁ r) - tripleShiftZMod L w₀ r (c₂ r) =
          (2 : ZMod (2 ^ L)) ^ e * (2 * v_r) := fun r hr => by
      have hr_er := Finset.mem_erase.mp hr
      by_cases hcr : c₁ r = c₂ r
      · exact ⟨0, by simp [hcr]⟩
      · have hrD : r ∈ D := Finset.mem_filter.mpr ⟨hr_er.2, hcr⟩
        have hr_le : r_min ≤ r := Finset.min'_le D r hrD
        have hr_lt : r_min.1 < r.1 := lt_of_le_of_ne hr_le (fun h => hr_er.1 (Fin.ext h).symm)
        have hgap : e + 1 ≤ 3 * r.1 := by rcases he_case with rfl | rfl <;> omega
        rcases tripleShiftZMod_tail_two_pow w₀ r (c₁ r) with ⟨z₁, hz1⟩
        rcases tripleShiftZMod_tail_two_pow w₀ r (c₂ r) with ⟨z₂, hz2⟩
        have hpow_sp : (2 : ZMod (2 ^ L)) ^ (3 * r.1) =
            (2 : ZMod (2 ^ L)) ^ e * (2 * (2 : ZMod (2 ^ L)) ^ (3 * r.1 - (e + 1))) := by
          have hsub : e + 1 + (3 * r.1 - (e + 1)) = 3 * r.1 := by omega
          conv_lhs => rw [← hsub, pow_add, pow_succ]
          ring
        refine ⟨(2 : ZMod (2 ^ L)) ^ (3 * r.1 - (e + 1)) * (z₁ - z₂), ?_⟩
        rw [hz1, hz2, ← mul_sub, hpow_sp]; ring
    choose vf hvf using hper
    refine ⟨∑ r ∈ (T.erase r_min).attach, vf r.1 r.2, ?_⟩
    rw [← Finset.sum_attach (T.erase r_min) fun r => tripleShiftZMod L w₀ r (c₁ r) - tripleShiftZMod L w₀ r (c₂ r)]
    simp_rw [fun r : {x // x ∈ T.erase r_min} => hvf r.1 r.2, ← Finset.mul_sum]
  rcases htail_div with ⟨v, hv⟩
  rw [hT_split, hdiff_min, hv, ← mul_add]
  exact (Nat.pow_le_pow_right (by decide) he_lo).trans
    (circDist_two_pow_mul_odd_ge he_lt (zmod_odd_add_two_mul_odd (by omega : 1 ≤ L) hu0_odd v))

/-- Normalized sub-fiber probability law generated by varying only choices in `T`. -/
noncomputable def subFiberProb3 (L : ℕ) (w₀ : Fin L → Bool) (T : Finset (Fin (L / 3))) :
    ZMod (2 ^ L) → ℝ :=
  fun x => (∑ c ∈ choicesSupported T,
    if wordLift L (extendWord L (applyTripleChoicesOn L w₀ T c)) = x then (1 : ℝ) else 0) /
    ((3 : ℝ) ^ T.card)

theorem suffix_peeling_fejer_l2_diagonal_eq {K M : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    {w₀ : Fin (K + M) → Bool} (hw₀ : w₀ ∈ canonBallotWords3 (K + M)) :
    let L := K + M
    let T := suffixActiveTriples K M w₀
    ∑ ξ : ZMod (2 ^ L), muFejer L (2 ^ K) ξ * ‖dftZMod L (subFiberProb3 L w₀ T) ξ‖ ^ 2 =
      (1 / 3 : ℝ) ^ T.card := by
  intro L T
  let Q := 2 ^ K
  let p := subFiberProb3 L w₀ T
  let q : ZMod (2 ^ L) → ℝ := fun x => ∑ y : ZMod (2 ^ L), fejerTriangle L Q (x - y) * p y
  have hQ : 1 ≤ Q := Nat.one_le_pow K 2 (by decide)
  have hQL : Q ≤ 2 ^ L := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have h2L_pos : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
  have hdft_q : ∀ ξ : ZMod (2 ^ L), dftZMod L q ξ = dftZMod L (fejerTriangle L Q) ξ * dftZMod L p ξ := by
    intro ξ; unfold dftZMod q
    calc ∑ x : ZMod (2 ^ L), (((∑ y : ZMod (2 ^ L), fejerTriangle L Q (x - y) * p y : ℝ) : ℂ)) * eZMod L (ξ * x)
        = ∑ x : ZMod (2 ^ L), ∑ y : ZMod (2 ^ L),
            ((fejerTriangle L Q (x - y) : ℂ) * eZMod L (ξ * (x - y))) * ((p y : ℂ) * eZMod L (ξ * y)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hexp : eZMod L (ξ * x) = eZMod L (ξ * (x - y)) * eZMod L (ξ * y) := by
            rw [← eZMod_add]; congr 1; ring
          rw [Complex.ofReal_mul, hexp]; ring
      _ = ∑ y : ZMod (2 ^ L), (∑ x : ZMod (2 ^ L), (fejerTriangle L Q (x - y) : ℂ) * eZMod L (ξ * (x - y))) *
            ((p y : ℂ) * eZMod L (ξ * y)) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]
      _ = dftZMod L (fejerTriangle L Q) ξ * dftZMod L p ξ := by
          have hsh : ∀ y : ZMod (2 ^ L),
              ∑ x : ZMod (2 ^ L), (fejerTriangle L Q (x - y) : ℂ) * eZMod L (ξ * (x - y)) =
                dftZMod L (fejerTriangle L Q) ξ := fun y =>
            Fintype.sum_equiv (Equiv.subRight y) _ _ fun _ => rfl
          simp_rw [hsh, ← Finset.mul_sum]; rfl
  have hre := congrArg Complex.re (dftZMod_parseval_inner L q p)
  have hlhs_re : (((2 ^ L : ℕ) : ℂ) * ∑ x : ZMod (2 ^ L), ((q x * p x : ℝ) : ℂ)).re =
      (2 ^ L : ℝ) * ∑ x : ZMod (2 ^ L), q x * p x := by
    have : (((2 ^ L : ℕ) : ℂ) * ∑ x : ZMod (2 ^ L), ((q x * p x : ℝ) : ℂ)) =
        (((2 ^ L : ℝ) * ∑ x : ZMod (2 ^ L), q x * p x : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast (2 ^ L), ← Complex.ofReal_mul]
      congr 2; exact Nat.cast_pow 2 L
    rw [this, Complex.ofReal_re]
  have hrhs_re : (∑ ξ : ZMod (2 ^ L), dftZMod L q ξ * star (dftZMod L p ξ)).re =
      ∑ ξ : ZMod (2 ^ L), (2 ^ L : ℝ) * muFejer L Q ξ * ‖dftZMod L p ξ‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [hdft_q ξ, mul_assoc]
    have hns : dftZMod L p ξ * star (dftZMod L p ξ) = ((‖dftZMod L p ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq]; exact Complex.mul_conj _
    have hmu : (dftZMod L (fejerTriangle L Q) ξ).re = (2 ^ L : ℝ) * muFejer L Q ξ := by
      rw [dftZMod_fejerTriangle_eq L Q ξ, Complex.ofReal_re, muFejer_eq_norm_dft_fejerTriangle hQ ξ,
        dftZMod_fejerTriangle_eq L Q ξ, Complex.norm_of_nonneg (by positivity)]
      field_simp [h2L_pos.ne']
    rw [hns, Complex.mul_re, hmu, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hspec_eq : ∑ ξ : ZMod (2 ^ L), muFejer L Q ξ * ‖dftZMod L p ξ‖ ^ 2 =
      ∑ x : ZMod (2 ^ L), q x * p x := by
    have heq2 : (2 ^ L : ℝ) * ∑ x : ZMod (2 ^ L), q x * p x =
        (2 ^ L : ℝ) * ∑ ξ : ZMod (2 ^ L), muFejer L Q ξ * ‖dftZMod L p ξ‖ ^ 2 := by
      calc (2 ^ L : ℝ) * ∑ x : ZMod (2 ^ L), q x * p x = _ := by linarith
        _ = ∑ ξ : ZMod (2 ^ L), (2 ^ L : ℝ) * muFejer L Q ξ * ‖dftZMod L p ξ‖ ^ 2 := hrhs_re
        _ = (2 ^ L : ℝ) * ∑ ξ : ZMod (2 ^ L), muFejer L Q ξ * ‖dftZMod L p ξ‖ ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ _ => by ring
    exact (mul_left_cancel₀ h2L_pos.ne' heq2).symm
  rw [hspec_eq]
  let liftFn : (Fin (L / 3) → Fin 3) → ZMod (2 ^ L) :=
    fun c => wordLift L (extendWord L (applyTripleChoicesOn L w₀ T c))
  have hp_sum_fn : ∀ f : ZMod (2 ^ L) → ℝ,
      ∑ x : ZMod (2 ^ L), f x * p x = (1 / (3 : ℝ) ^ T.card) * ∑ c ∈ choicesSupported T, f (liftFn c) := by
    intro f; unfold p subFiberProb3
    simp_rw [mul_div_assoc', ← Finset.sum_div, div_eq_mul_inv, ← one_div]
    rw [mul_comm _ (1 / (3 : ℝ) ^ T.card), one_mul]
    refine congrArg (fun s : ℝ => (1 / (3 : ℝ) ^ T.card) * s) ?_
    calc ∑ x : ZMod (2 ^ L), f x * ∑ c ∈ choicesSupported T, (if liftFn c = x then (1 : ℝ) else 0)
        = ∑ x : ZMod (2 ^ L), ∑ c ∈ choicesSupported T, if liftFn c = x then f x else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
      _ = ∑ c ∈ choicesSupported T, ∑ x : ZMod (2 ^ L), if liftFn c = x then f x else 0 := Finset.sum_comm
      _ = ∑ c ∈ choicesSupported T, f (liftFn c) :=
            Finset.sum_congr rfl fun c _ => by simp
  have hqp_eq : ∑ x : ZMod (2 ^ L), q x * p x =
      (1 / ((3 : ℝ) ^ T.card) ^ 2) *
        ∑ c₁ ∈ choicesSupported T, ∑ c₂ ∈ choicesSupported T,
          fejerTriangle L Q (liftFn c₁ - liftFn c₂) := by
    rw [hp_sum_fn q]
    have hq_fn : ∀ x : ZMod (2 ^ L), q x =
        (1 / (3 : ℝ) ^ T.card) * ∑ c₂ ∈ choicesSupported T, fejerTriangle L Q (x - liftFn c₂) :=
      fun x => hp_sum_fn (fun y => fejerTriangle L Q (x - y))
    simp_rw [hq_fn, ← Finset.mul_sum]; ring
  rw [hqp_eq]
  have hdiag : ∑ c₁ ∈ choicesSupported T, ∑ c₂ ∈ choicesSupported T,
        fejerTriangle L Q (liftFn c₁ - liftFn c₂) = ((choicesSupported T).card : ℝ) := by
    calc ∑ c₁ ∈ choicesSupported T, ∑ c₂ ∈ choicesSupported T, fejerTriangle L Q (liftFn c₁ - liftFn c₂)
        = ∑ c₁ ∈ choicesSupported T, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun c₁ hc1 => ?_
          rw [Finset.sum_eq_single c₁]
          · simp [fejerTriangle_zero_eq_one hQ hQL]
          · intro c₂ hc2 hne
            exact fejerTriangle_eq_zero_of_circDist_ge hQL
              (suffix_peeling_wordLift_diff_circDist_ge hK hM hw₀ hc1 hc2 hne.symm)
          · intro h; exact absurd hc1 h
      _ = ((choicesSupported T).card : ℝ) := by simp
  rw [hdiag, card_choicesSupported]
  have h3T : (3 : ℝ) ^ T.card ≠ 0 := by positivity
  push_cast; rw [one_div_pow, one_div]; field_simp [h3T]

/-! ## 2. Clean-Room `ExceptionalFrequencyDensityBudget` & Sub-Korec Exemption -/

/-- Clean-room hypothesis allowing `≤ C_E · 2^((1 - δ) M)` resonant modes inside `circDist < 2^(2 M)`
with zero worst-case `sup_ξ` Ridout control (`H₂(log₃ 2) < δ ≤ 1`). -/
def ExceptionalFrequencyDensityBudget (δ η C_E C_nr : ℝ) : Prop :=
  binEntropy (Real.log 2 / Real.log 3) < δ ∧ δ ≤ 1 ∧ 0 < η ∧ η ≤ 1 ∧ 0 < C_E ∧ 0 < C_nr ∧
  ∀ K M : ℕ, 1 ≤ K → 1 ≤ M →
    ∃ E : Finset (ZMod (2 ^ (K + M))),
      (E.card : ℝ) ≤ C_E * (2 : ℝ) ^ ((1 - δ) * (M : ℝ)) ∧
      ∀ ξ : ZMod (2 ^ (K + M)), ξ ∉ E → ξ ≠ 0 → circDist (K + M) ξ < 2 ^ (2 * M) →
        swap3Avg (K + M) ξ ≤ C_nr * (2 : ℝ) ^ (-η * ((K + M : ℕ) : ℝ))

private lemma strict_forever_valley_shell_le_ballot_sum {K M : ℕ}
    (hK : 2 ≤ K) (hM : 1 ≤ M) (hMK : M ≤ K) (K₀ : ℕ) (hK₀ : K₀ ≤ K)
    (hlock : ∀ K' : ℕ, K₀ ≤ K' → ∀ y₀ : ℕ, 2 ^ K' ≤ y₀ → y₀ < 2 ^ (K' + 1) →
      IsStrictForeverValley y₀ →
      ∀ t : ℕ, 1 ≤ t → t ≤ K' ^ 2 →
        2 ^ t < 3 ^ onesTotal t (fun k => iterShortcut k y₀ % 2 == 1)) :
    (((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y)).card : ℝ) ≤
      ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
        ballotLiftIndH 1 1 (K + M) x := by
  let L := K + M
  let S_sh := (Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y)
  let W := Finset.univ.filter (fun x : ZMod (2 ^ L) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1))
  let toW : ℕ → ZMod (2 ^ L) := fun y => (y : ZMod (2 ^ L))
  have hmaps : ∀ y ∈ S_sh, toW y ∈ W := fun y hy => by
    have hm := (Finset.mem_filter.mp hy).1
    have h2K1 : 2 ^ (K + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hltL : y < 2 ^ L := lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 h2K1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hltL]
    exact Finset.mem_Ico.mp hm
  have hinj : Set.InjOn toW (S_sh : Set ℕ) := fun y₁ hy1 y₂ hy2 heq => by
    have h2K1 : 2 ^ (K + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have h1 : y₁ < 2 ^ L := lt_of_lt_of_le (Finset.mem_Ico.mp (Finset.mem_filter.mp hy1).1).2 h2K1
    have h2 : y₂ < 2 ^ L := lt_of_lt_of_le (Finset.mem_Ico.mp (Finset.mem_filter.mp hy2).1).2 h2K1
    have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
  have hL_le_K2 : L ≤ K ^ 2 := by
    have h2K_K2 : 2 * K ≤ K ^ 2 := by nlinarith
    dsimp [L]; omega
  have hge1 : ∀ y ∈ S_sh, (1 : ℝ) ≤ ballotLiftIndH 1 1 L (toW y) := fun y hy => by
    have hm := Finset.mem_filter.mp hy
    have hy_ico := Finset.mem_Ico.mp hm.1
    let wy : ℕ → Bool := fun k => iterShortcut k y % 2 == 1
    let w : Fin L → Bool := fun i => wy i.1
    have hw_eq : ∀ k < L, extendWord L w k = wy k := fun k hk => by simp [extendWord, hk, w, wy]
    have hones_t : ∀ t ≤ L, onesTotal t (extendWord L w) = onesTotal t wy := fun t ht => by
      unfold onesTotal; congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]
      exact and_congr_right fun hk => by rw [hw_eq k (lt_of_lt_of_le hk ht)]
    have hc_eq : wordC L (extendWord L w) = wordC L wy := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkL : k < L := Finset.mem_range.mp hk
      have hoa : onesAfter L (extendWord L w) k = onesAfter L wy k := by
        unfold onesAfter; congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_Ioo]
        exact and_congr_right fun hj => by rw [hw_eq j hj.2]
      simp [hw_eq k hkL, hoa]
    have hval_w : ballotValidH 1 1 L w := fun t => by
      have hbd := hlock K hK₀ y hy_ico.1 hy_ico.2 hm.2 (t.1 + 1) (Nat.succ_pos _) (le_trans t.2 hL_le_K2)
      rw [Nat.mul_one, Nat.mul_one, hones_t (t.1 + 1) t.2]; exact hbd
    have hblock := collatz_block_eq_wordC L wy (fun k => iterShortcut k y)
      (fun k _ => by rw [iterShortcut_succ_right]; exact isCollatzStep_shortcutStep _)
    change 2 ^ L * iterShortcut L y = 3 ^ onesTotal L wy * y + wordC L wy at hblock
    rw [← hones_t L le_rfl, ← hc_eq] at hblock
    set A := onesTotal L (extendWord L w)
    have hz_y' : (3 : ZMod (2 ^ L)) ^ A * (y : ZMod (2 ^ L)) + (wordC L (extendWord L w) : ZMod (2 ^ L)) = 0 := by
      have hz : ((2 ^ L * iterShortcut L y : ℕ) : ZMod (2 ^ L)) = 0 := by
        rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
      rw [hblock] at hz; simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hz
    have hz_w' : (3 : ZMod (2 ^ L)) ^ A * wordLift L (extendWord L w) +
        (wordC L (extendWord L w) : ZMod (2 ^ L)) = 0 := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val] using
        wordLift_linear_eq_zero L (extendWord L w)
    have h3_diff : (3 : ZMod (2 ^ L)) ^ A * ((y : ZMod (2 ^ L)) - wordLift L (extendWord L w)) = 0 := by
      calc (3 : ZMod (2 ^ L)) ^ A * ((y : ZMod (2 ^ L)) - wordLift L (extendWord L w))
          = ((3 : ZMod (2 ^ L)) ^ A * (y : ZMod (2 ^ L)) + (wordC L (extendWord L w) : ZMod (2 ^ L))) -
            ((3 : ZMod (2 ^ L)) ^ A * wordLift L (extendWord L w) + (wordC L (extendWord L w) : ZMod (2 ^ L))) := by ring
        _ = 0 := by rw [hz_y', hz_w', sub_self]
    have hwl_eq : wordLift L (extendWord L w) = toW y := by
      have hmul := congrArg (fun z : ZMod (2 ^ L) => (inv3ZMod L) ^ A * z) h3_diff
      simp only [mul_zero] at hmul
      have h1 : (inv3ZMod L) ^ A * ((3 : ZMod (2 ^ L)) ^ A * ((y : ZMod (2 ^ L)) - wordLift L (extendWord L w))) =
          (y : ZMod (2 ^ L)) - wordLift L (extendWord L w) := by
        calc (inv3ZMod L) ^ A * ((3 : ZMod (2 ^ L)) ^ A * ((y : ZMod (2 ^ L)) - wordLift L (extendWord L w)))
            = ((3 : ZMod (2 ^ L)) ^ A * (inv3ZMod L) ^ A) * ((y : ZMod (2 ^ L)) - wordLift L (extendWord L w)) := by ring
          _ = (y : ZMod (2 ^ L)) - wordLift L (extendWord L w) := by rw [inv3_pow_cancel, one_mul]
      rw [h1] at hmul; exact (sub_eq_zero.mp hmul).symm
    unfold ballotLiftIndH
    have hmem : w ∈ Finset.univ.filter (ballotValidH 1 1 L) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval_w⟩
    calc (1 : ℝ) = if wordLift L (extendWord L w) = toW y then (1 : ℝ) else 0 := by simp [hwl_eq]
      _ ≤ ∑ u ∈ Finset.univ.filter (ballotValidH 1 1 L),
            if wordLift L (extendWord L u) = toW y then (1 : ℝ) else 0 :=
          Finset.single_le_sum
            (f := fun u : Fin L → Bool => if wordLift L (extendWord L u) = toW y then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hmem
  calc (S_sh.card : ℝ) = ∑ _y ∈ S_sh, (1 : ℝ) := by simp
    _ ≤ ∑ y ∈ S_sh, ballotLiftIndH 1 1 L (toW y) := Finset.sum_le_sum hge1
    _ = ∑ x ∈ S_sh.image toW, ballotLiftIndH 1 1 L x := (Finset.sum_image (fun a ha b hb h => hinj ha hb h)).symm
    _ ≤ ∑ x ∈ W, ballotLiftIndH 1 1 L x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          (fun x _ _ => ballotLiftIndH_nonneg 1 1 L x)

theorem sub_korec_strict_valley_sparsity_of_exceptional_freq_budget
    {δ η C_E C_nr : ℝ} (hbud : ExceptionalFrequencyDensityBudget δ η C_E C_nr) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∃ K₁ : ℕ, 16 ≤ K₁ ∧ ∃ C_sub : ℝ, 0 < C_sub ∧
      ∀ K : ℕ, K₁ ≤ K →
        ((((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y)).card : ℕ) : ℝ) ≤
          (C_sub / ((K : ℝ) * Real.sqrt (K : ℝ))) *
            (2 : ℝ) ^ ((binEntropy (Real.log 2 / Real.log 3) - δ') * (K : ℝ)) := by
  rcases hbud with ⟨hh_lt_δ, hδ_le_one, hη_pos, hη_le_one, hCE_pos, hCnr_pos, hspec⟩
  rcases full_prefix_and_multileg_strict_valley_ballot_lock with ⟨K₀, _, hlock⟩
  rcases ballot_normalised_series_summable_and_k_inv_three_halves.2.1 with ⟨C₃₂, hC32_pos, hbw_bd⟩
  set h : ℝ := binEntropy (Real.log 2 / Real.log 3)
  have hh_pos : 0 < h := binEntropy_p0_bounds.1
  set δ' : ℝ := (δ - h) * (η / 2)
  have hδ'_pos : 0 < δ' := mul_pos (sub_pos.mpr hh_lt_δ) (by linarith)
  set K₁ : ℕ := max K₀ (Nat.ceil (4 / η) + 16)
  have hK1_16 : 16 ≤ K₁ := le_trans (by omega) (le_max_right _ _)
  set C_pref : ℝ := 2 * (4 + C_E + C_nr)
  set C_sub : ℝ := C₃₂ * C_pref * (2 : ℝ) ^ (δ - h)
  refine ⟨δ', hδ'_pos, K₁, hK1_16, C_sub, by positivity, fun K hKK1 => ?_⟩
  have hK_K0 : K₀ ≤ K := le_trans (le_max_left _ _) hKK1
  have hK16 : 16 ≤ K := le_trans hK1_16 hKK1
  have h4η_le_K : 4 / η ≤ (K : ℝ) := by
    have hceil : 4 / η ≤ (Nat.ceil (4 / η) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (4 / η) + 16 ≤ K := le_trans (le_max_right _ _) hKK1
    have hle_r : (Nat.ceil (4 / η) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : Nat.ceil (4 / η) ≤ K)
    linarith
  let M : ℕ := Nat.floor ((η / 2) * (K : ℝ))
  have hM_ge2 : 2 ≤ (η / 2) * (K : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left h4η_le_K (by positivity : 0 ≤ η / 2)
    have hcalc : (η / 2) * (4 / η) = 2 := by
      have hne : η ≠ 0 := hη_pos.ne'
      field_simp [hne]; ring
    linarith
  have hM1 : 1 ≤ M := le_trans (by decide : 1 ≤ 2) (Nat.le_floor (by exact_mod_cast hM_ge2))
  have hM_le_K : M ≤ K := by
    have hm_le : (M : ℝ) ≤ (η / 2) * (K : ℝ) := Nat.floor_le (by positivity)
    have : (η / 2) * (K : ℝ) ≤ (K : ℝ) := by nlinarith
    exact_mod_cast hm_le.trans this
  let L := K + M
  have hL1 : 1 ≤ L := by omega
  have hR2 : 2 ≤ 2 ^ (2 * M) := le_trans (by decide : 2 ≤ 2 ^ 2)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hshort := (ballot_dyadic_short_interval_le_fejer_swap3Avg (by omega : 1 ≤ K) hM1 hR2).1
  rcases hspec K M (by omega) hM1 with ⟨E, hE_card, hE_nr⟩
  let S_low := (Finset.univ.erase (0 : ZMod (2 ^ L))).filter (fun ξ => circDist L ξ < 2 ^ (2 * M))
  let S_E := S_low.filter (fun ξ => ξ ∈ E)
  let S_good := S_low.filter (fun ξ => ξ ∉ E)
  have hS_split : ∑ ξ ∈ S_low, muFejer L (2 ^ K) ξ * swap3Avg L ξ =
      (∑ ξ ∈ S_E, muFejer L (2 ^ K) ξ * swap3Avg L ξ) +
      (∑ ξ ∈ S_good, muFejer L (2 ^ K) ξ * swap3Avg L ξ) :=
    (Finset.sum_filter_add_sum_filter_not S_low (fun ξ => ξ ∈ E) _).symm
  have hQ1 : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by decide)
  have hQL : 2 ^ K ≤ 2 ^ L := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have h2M_pow : (2 : ℝ) ^ (M : ℝ) = (2 ^ M : ℝ) := Real.rpow_natCast 2 M
  have hE_sum : ∑ ξ ∈ S_E, muFejer L (2 ^ K) ξ * swap3Avg L ξ ≤ C_E * (2 : ℝ) ^ (-δ * (M : ℝ)) := by
    have hterm : ∀ ξ ∈ S_E, muFejer L (2 ^ K) ξ * swap3Avg L ξ ≤ 1 / (2 : ℝ) ^ M := fun ξ _ => by
      have hm1 := muFejer_le_q_div_two_pow hQ1 hQL ξ
      push_cast at hm1
      have hm2 : (2 : ℝ) ^ K / (2 : ℝ) ^ L = 1 / (2 : ℝ) ^ M := by
        rw [show L = K + M from rfl, pow_add]; field_simp
      rw [hm2] at hm1
      exact (mul_le_mul_of_nonneg_left (swap3Avg_le_one L ξ) (muFejer_nonneg L (2 ^ K) ξ)).trans
        (by linarith)
    calc ∑ ξ ∈ S_E, muFejer L (2 ^ K) ξ * swap3Avg L ξ
        ≤ ∑ _ξ ∈ S_E, (1 / (2 ^ M : ℝ)) := Finset.sum_le_sum hterm
      _ = (S_E.card : ℝ) * (1 / (2 ^ M : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ (E.card : ℝ) * (1 / (2 ^ M : ℝ)) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2) (by positivity)
      _ ≤ (C_E * (2 : ℝ) ^ ((1 - δ) * (M : ℝ))) * (1 / (2 ^ M : ℝ)) :=
          mul_le_mul_of_nonneg_right hE_card (by positivity)
      _ = C_E * (2 : ℝ) ^ (-δ * (M : ℝ)) := by
          rw [← h2M_pow, one_div, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc,
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 2; ring
  have hgood_sum : ∑ ξ ∈ S_good, muFejer L (2 ^ K) ξ * swap3Avg L ξ ≤
      C_nr * (2 : ℝ) ^ (-η * (L : ℝ)) := by
    have hsum_mu : ∑ ξ ∈ S_good, muFejer L (2 ^ K) ξ ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg (muFejer_nonneg L (2 ^ K))).trans_eq (sum_muFejer_eq_one hQ1 hQL)
    calc ∑ ξ ∈ S_good, muFejer L (2 ^ K) ξ * swap3Avg L ξ
        ≤ ∑ ξ ∈ S_good, muFejer L (2 ^ K) ξ * (C_nr * (2 : ℝ) ^ (-η * (L : ℝ))) :=
          Finset.sum_le_sum fun ξ hξ => by
            have h1 := Finset.mem_filter.mp hξ; have h2 := Finset.mem_filter.mp h1.1
            exact mul_le_mul_of_nonneg_left (hE_nr ξ h1.2 (Finset.mem_erase.mp h2.1).1 h2.2)
              (muFejer_nonneg L (2 ^ K) ξ)
      _ = (∑ ξ ∈ S_good, muFejer L (2 ^ K) ξ) * (C_nr * (2 : ℝ) ^ (-η * (L : ℝ))) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (C_nr * (2 : ℝ) ^ (-η * (L : ℝ))) := mul_le_mul_of_nonneg_right hsum_mu (by positivity)
      _ = C_nr * (2 : ℝ) ^ (-η * (L : ℝ)) := one_mul _
  have hδM_le_M : δ * (M : ℝ) ≤ (M : ℝ) := by
    have := mul_le_mul_of_nonneg_right hδ_le_one (Nat.cast_nonneg M); linarith
  have hδM_le_ηL : δ * (M : ℝ) ≤ η * (L : ℝ) := by
    have hM_le_half : (M : ℝ) ≤ (η / 2) * (K : ℝ) := Nat.floor_le (by positivity)
    have hK_le_L : (K : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : K ≤ L)
    calc δ * (M : ℝ) ≤ (M : ℝ) := hδM_le_M
      _ ≤ (η / 2) * (K : ℝ) := hM_le_half
      _ ≤ η * (K : ℝ) := by nlinarith
      _ ≤ η * (L : ℝ) := mul_le_mul_of_nonneg_left hK_le_L hη_pos.le
  have h2pow_M : 1 / (2 ^ M : ℝ) ≤ (2 : ℝ) ^ (-δ * (M : ℝ)) := by
    rw [← h2M_pow, one_div, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2pow_L : (2 : ℝ) ^ (-η * (L : ℝ)) ≤ (2 : ℝ) ^ (-δ * (M : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2M_div : (2 : ℝ) ^ M / ((2 ^ (2 * M) : ℕ) : ℝ) = 1 / (2 : ℝ) ^ M := by
    push_cast; rw [two_mul, pow_add]; field_simp [(show (0 : ℝ) < (2 : ℝ) ^ M by positivity).ne']
  have hprob_bd : ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
        ballotProbH 1 1 L x ≤ C_pref * (2 : ℝ) ^ (-δ * (M : ℝ)) := by
    change ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
        ballotProbH 1 1 L x ≤
      2 * (1 / (2 : ℝ) ^ M + ∑ ξ ∈ S_low, muFejer L (2 ^ K) ξ * swap3Avg L ξ +
        (2 : ℝ) ^ M / ((2 ^ (2 * M) : ℕ) : ℝ)) at hshort
    rw [h2M_div] at hshort
    have hlow : ∑ ξ ∈ S_low, muFejer L (2 ^ K) ξ * swap3Avg L ξ ≤
        (C_E + C_nr) * (2 : ℝ) ^ (-δ * (M : ℝ)) := by
      rw [hS_split]
      have hnr' := mul_le_mul_of_nonneg_left h2pow_L hCnr_pos.le
      linarith
    have h2pow_M' : (1 : ℝ) / (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (-δ * (M : ℝ)) := by
      simpa using h2pow_M
    have hrp_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-δ * (M : ℝ)) := by positivity
    calc ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
          ballotProbH 1 1 L x
        ≤ 2 * (1 / (2 : ℝ) ^ M + (∑ ξ ∈ S_low, muFejer L (2 ^ K) ξ * swap3Avg L ξ) + 1 / (2 : ℝ) ^ M) := hshort
      _ ≤ 2 * (2 * (2 : ℝ) ^ (-δ * (M : ℝ)) + (C_E + C_nr) * (2 : ℝ) ^ (-δ * (M : ℝ)) + 2 * (2 : ℝ) ^ (-δ * (M : ℝ))) := by
          linarith [h2pow_M', hlow, hrp_nn]
      _ = C_pref * (2 : ℝ) ^ (-δ * (M : ℝ)) := by dsimp [C_pref]; ring
  have hballot_tot : (∑ y : ZMod (2 ^ L), ballotLiftIndH 1 1 L y) = (ballotWordCount L : ℝ) := by
    unfold ballotLiftIndH ballotWordCount ballotPosWords; rw [Finset.sum_comm]
    have h1 : ∀ w ∈ Finset.univ.filter (ballotValidH 1 1 L),
        (∑ y : ZMod (2 ^ L), if wordLift L (extendWord L w) = y then (1 : ℝ) else 0) = 1 := by
      intro w _; rw [Finset.sum_eq_single (wordLift L (extendWord L w))]
      · simp
      · intro y _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1; congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ballotValidH]
    constructor
    · intro hv t ht1 htL
      have := hv ⟨t - 1, by omega⟩; rw [show t - 1 + 1 = t by omega] at this
      simpa [finOnesPrefix_eq_onesTotal_extendWord htL, Nat.mul_one] using this
    · intro hv t
      simpa [finOnesPrefix_eq_onesTotal_extendWord t.2, Nat.mul_one] using hv (t.1 + 1) (Nat.succ_pos _) t.2
  have hbw_pos : (0 : ℝ) < (ballotWordCount L : ℝ) := hballot_tot ▸ sum_ballotLiftIndH_one_pos L
  have hsh_le := strict_forever_valley_shell_le_ballot_sum (by omega : 2 ≤ K) hM1 hM_le_K K₀ hK_K0 hlock
  have hsh_prob :
      ((((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y)).card : ℕ) : ℝ) ≤
        (ballotWordCount L : ℝ) * (C_pref * (2 : ℝ) ^ (-δ * (M : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left hprob_bd hbw_pos.le
    have hrewrite : (ballotWordCount L : ℝ) *
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
          ballotProbH 1 1 L x =
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ L) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
          ballotLiftIndH 1 1 L x := by
      unfold ballotProbH; rw [← Finset.sum_div, hballot_tot]; exact mul_div_cancel₀ _ hbw_pos.ne'
    rw [hrewrite] at hmul; exact hsh_le.trans hmul
  have hbwL : (ballotWordCount L : ℝ) ≤ (C₃₂ / ((L : ℝ) * Real.sqrt (L : ℝ))) * (2 : ℝ) ^ (h * (L : ℝ)) :=
    hbw_bd L hL1
  have hdiv_le : C₃₂ / ((L : ℝ) * Real.sqrt (L : ℝ)) ≤ C₃₂ / ((K : ℝ) * Real.sqrt (K : ℝ)) := by
    have hKL_r : (K : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : K ≤ L)
    exact div_le_div_of_nonneg_left hC32_pos.le (by positivity)
      (mul_le_mul hKL_r (Real.sqrt_le_sqrt hKL_r) (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
  have hM_lb : (η / 2) * (K : ℝ) - 1 < (M : ℝ) := by
    have := Nat.lt_floor_add_one ((η / 2) * (K : ℝ)); linarith
  have hexp_bound : h * (L : ℝ) - δ * (M : ℝ) ≤ (h - δ') * (K : ℝ) + (δ - h) := by
    have hLr : (L : ℝ) = (K : ℝ) + (M : ℝ) := by push_cast [L]; rfl
    have hdiff_pos : 0 < δ - h := sub_pos.mpr hh_lt_δ
    rw [hLr]
    calc h * ((K : ℝ) + (M : ℝ)) - δ * (M : ℝ) = h * (K : ℝ) - (δ - h) * (M : ℝ) := by ring
      _ ≤ h * (K : ℝ) - (δ - h) * ((η / 2) * (K : ℝ) - 1) := by nlinarith
      _ = (h - δ') * (K : ℝ) + (δ - h) := by dsimp [δ']; ring
  have hpow_prod : (2 : ℝ) ^ (h * (L : ℝ)) * (2 : ℝ) ^ (-δ * (M : ℝ)) ≤
      (2 : ℝ) ^ ((h - δ') * (K : ℝ)) * (2 : ℝ) ^ (δ - h) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  calc ((((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter (fun y => IsStrictForeverValley y)).card : ℕ) : ℝ)
      ≤ (ballotWordCount L : ℝ) * (C_pref * (2 : ℝ) ^ (-δ * (M : ℝ))) := hsh_prob
    _ ≤ ((C₃₂ / ((L : ℝ) * Real.sqrt (L : ℝ))) * (2 : ℝ) ^ (h * (L : ℝ))) *
          (C_pref * (2 : ℝ) ^ (-δ * (M : ℝ))) := mul_le_mul_of_nonneg_right hbwL (by positivity)
    _ ≤ ((C₃₂ / ((K : ℝ) * Real.sqrt (K : ℝ))) * (2 : ℝ) ^ (h * (L : ℝ))) *
          (C_pref * (2 : ℝ) ^ (-δ * (M : ℝ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv_le (by positivity)) (by positivity)
    _ = (C₃₂ / ((K : ℝ) * Real.sqrt (K : ℝ)) * C_pref) *
          ((2 : ℝ) ^ (h * (L : ℝ)) * (2 : ℝ) ^ (-δ * (M : ℝ))) := by ring
    _ ≤ (C₃₂ / ((K : ℝ) * Real.sqrt (K : ℝ)) * C_pref) *
          ((2 : ℝ) ^ ((h - δ') * (K : ℝ)) * (2 : ℝ) ^ (δ - h)) :=
        mul_le_mul_of_nonneg_left hpow_prod (by positivity)
    _ = (C_sub / ((K : ℝ) * Real.sqrt (K : ℝ))) * (2 : ℝ) ^ ((h - δ') * (K : ℝ)) := by
        dsimp [C_sub]; ring

/-- Clean-room hypothesis keeping the macroscopic Fejér `cellTV` low-pass band free of resonant
frequencies (`0 < circDist L ξ < 2 ^ (L / (4 * K_band))`). -/
def ExceptionalMacroFreeFreqBudget (η C_nr : ℝ) (K_band : ℕ) : Prop :=
  0 < η ∧ η ≤ 1 ∧ 0 < C_nr ∧ 1 ≤ K_band ∧
  ∀ L : ℕ, 64 * K_band ≤ L →
    ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < 2 ^ (L / (4 * K_band)) →
      swap3Avg L ξ ≤ C_nr * (2 : ℝ) ^ (-η * (L : ℝ))

theorem macroscopic_free_exceptional_budget_closes_exp_cellTV_and_w1
    {η C_nr : ℝ} {K_band : ℕ} (hbud : ExceptionalMacroFreeFreqBudget η C_nr K_band) :
    ∃ γ_tv C_exp : ℝ, 0 < γ_tv ∧ 0 < C_exp ∧
      ∃ a_exp : ℕ → ℕ,
        (∀ L : ℕ, 1 ≤ L → cellTV (a_exp L) L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
        (∀ L : ℕ, 1 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) := by
  rcases hbud with ⟨hη_pos, _hη_le_1, hCnr_pos, hKb1, havg⟩
  let K_eff : ℕ := max K_band (Nat.ceil (1 / (2 * η)))
  have hKb_le : K_band ≤ K_eff := le_max_left _ _
  have hKeff_pos : 0 < K_eff := lt_of_lt_of_le (by omega : 0 < K_band) hKb_le
  have h12η_le : 1 / (2 * (K_eff : ℝ)) ≤ η := by
    have hc : 1 / (2 * η) ≤ (K_eff : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right K_band _)
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2 * η)
    have hcalc : 2 * η * (1 / (2 * η)) = 1 := by field_simp [hη_pos.ne']
    nlinarith
  let L_cut : ℕ := 64 * K_eff
  let a_exp : ℕ → ℕ := fun L => if L < L_cut then 0 else L / (32 * K_eff)
  let γ_tv : ℝ := 1 / (64 * (K_eff : ℝ))
  have hγ_pos : 0 < γ_tv := by positivity
  let term : ℕ → ℝ := fun L =>
    2 / (3 ^ a_exp L : ℝ) + cellTV (a_exp L) L (ballotProbH 1 1 L) + (3 ^ a_exp L : ℝ) / (2 ^ L : ℝ)
  let C_tail : ℝ := 20 + 6 * C_nr
  let C_pref : ℝ := ∑ L ∈ Finset.Ico 1 L_cut, term L * (2 : ℝ) ^ (γ_tv * (L : ℝ))
  let C_exp : ℝ := max C_tail C_pref
  have hCexp_pos : 0 < C_exp := lt_of_lt_of_le (by positivity : 0 < C_tail) (le_max_left _ _)
  have htail_bound : ∀ L : ℕ, L_cut ≤ L → term L ≤ C_tail * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
    intro L hL
    have ha_eq : a_exp L = L / (32 * K_eff) := by
      dsimp [a_exp]; split_ifs with hlt
      · exact absurd hlt (not_lt.mpr hL)
      · rfl
    have havg' : ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < 2 ^ (L / (4 * K_eff)) →
        swap3Avg L ξ ≤ C_nr * (2 : ℝ) ^ (-(1 / (2 * (K_eff : ℝ))) * (L : ℝ)) := by
      intro ξ hne hdist
      have hdiv_le : L / (4 * K_eff) ≤ L / (4 * K_band) := Nat.div_le_div_left (by omega) (by omega)
      have h0 := havg L (le_trans (by omega) hL) ξ hne
        (lt_of_lt_of_le hdist (Nat.pow_le_pow_right (by decide) hdiv_le))
      have hpow_le : (2 : ℝ) ^ (-η * (L : ℝ)) ≤ (2 : ℝ) ^ (-(1 / (2 * (K_eff : ℝ))) * (L : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
      exact h0.trans (mul_le_mul_of_nonneg_left hpow_le hCnr_pos.le)
    have hhelper := exp_tail_bound_helper hCnr_pos hKeff_pos hL havg'
    rw [← ha_eq] at hhelper; exact hhelper
  have hterm_all : ∀ L : ℕ, 1 ≤ L → term L ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
    intro L hL
    have hcancel : (2 : ℝ) ^ (γ_tv * (L : ℝ)) * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; simp
    by_cases hcut : L_cut ≤ L
    · exact (htail_bound L hcut).trans (mul_le_mul_of_nonneg_right (le_max_left C_tail C_pref) (by positivity))
    · have hsingle : term L * (2 : ℝ) ^ (γ_tv * (L : ℝ)) ≤ C_pref :=
        Finset.single_le_sum (f := fun j : ℕ => term j * (2 : ℝ) ^ (γ_tv * (j : ℝ)))
          (fun j _ => mul_nonneg (add_nonneg (add_nonneg (by positivity) (cellTV_nonneg _ _ _)) (by positivity))
            (by positivity))
          (Finset.mem_Ico.mpr ⟨hL, Nat.lt_of_not_ge hcut⟩)
      have ht : term L ≤ C_pref * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
        calc term L = (term L * (2 : ℝ) ^ (γ_tv * (L : ℝ))) * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by
              rw [mul_assoc, hcancel, mul_one]
          _ ≤ C_pref * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := mul_le_mul_of_nonneg_right hsingle (by positivity)
      exact ht.trans (mul_le_mul_of_nonneg_right (le_max_right C_tail C_pref) (by positivity))
  refine ⟨γ_tv, C_exp, hγ_pos, hCexp_pos, a_exp, ?_, ?_⟩
  · intro L hL
    have h1 : cellTV (a_exp L) L (ballotProbH 1 1 L) ≤ term L := by
      dsimp [term]
      have hnn1 : 0 ≤ 2 / (3 ^ a_exp L : ℝ) := by positivity
      have hnn2 : 0 ≤ (3 ^ a_exp L : ℝ) / (2 ^ L : ℝ) := by positivity
      linarith
    exact h1.trans (hterm_all L hL)
  · intro L hL
    have hwL := ballotProbH_isProbWeight (sum_ballotLiftIndH_one_pos L)
    calc w1Dist L (ballotProbH 1 1 L)
        ≤ 2 / (3 ^ a_exp L : ℝ) + w1CellDist (a_exp L) L (ballotProbH 1 1 L) + (3 ^ a_exp L : ℝ) / (2 ^ L : ℝ) :=
          w1Dist_le_cell_mesh_add_w1CellDist (a_exp L) L hwL
      _ ≤ term L := add_le_add (add_le_add le_rfl (w1CellDist_le_cellTV (a := a_exp L) hwL)) le_rfl
      _ ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := hterm_all L hL

end CollatzAnalytic.SuffixTwoAdicPeelingAndSubKorecExemptionCore

-- APAF Bioinformatics | SuffixTwoAdicPeelingAndSubKorecExemptionCore.lean | Approved | 2026-12-13