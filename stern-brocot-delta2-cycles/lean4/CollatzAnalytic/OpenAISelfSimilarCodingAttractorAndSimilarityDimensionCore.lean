/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.OpenAISelfSimilarCodingAttractorBase
import CollatzAnalytic.OpenAISelfSimilarSubadditivityBlocksAndSyracuseNoOverlapsCore
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# OpenAI Family 148 Moran Similarity Dimension, KL Variational Maximum, & Syracuse Cantor Gap (`#461`)

Clean-room formalisation of `SelfSimilar/AttractorDimension.lean` and Collatz/Syracuse instances:
1. Unique positive Moran similarity dimension `s = oaiSimilarityDimension S hcard` solving
   `∑ i : ι, |S.ratio i| ^ s = 1` when `2 ≤ Fintype.card ι`.
2. Natural-log Lyapunov exponent `naturalLyapunov S = ∑ i, S.weight i * (-Real.log |S.ratio i|)`
   (`= S.lyapunov * Real.log 2`) and the Gibbs/KL variational principle:
   `shannonEntropy S.weight / naturalLyapunov S ≤ oaiSimilarityDimension S hcard`, with equality
   iff `∀ i, S.weight i = |S.ratio i| ^ oaiSimilarityDimension S hcard`.
3. Hausdorff dimension upper bound `dimH (oaiAttractor S) ≤ min 1 (ENNReal.ofReal s)`.
4. Unconditional Collatz & Syracuse instantiations (`0` premises):
   - `collatzRunBlockIFS p` (`{x / 2, (3 x + 1) / 4}`): `1 < s_run < 2` (`5 / 4 > 1 > 13 / 16`).
   - `syracuseHighHalvingIFS A_max` (`{(3 x + 1) / 2^a : 3 ≤ a ≤ A_max}`): inherits
     `OAINoExactOverlaps` from `#455`'s `syracuseCutoffIFS` (`S.entropyRate = shannonEntropy w`),
     and for `4 ≤ A_max` satisfies `∑ |rᵢ|^1 ≤ 3 / 4 < 1`, forcing `s_syr < 1` and strict Cantor
     fractal dimension gap `dimH (oaiAttractor S) < 1`.
-/

namespace CollatzAnalytic.OpenAISelfSimilarCodingAttractorAndSimilarityDimensionCore

open scoped BigOperators ENNReal NNReal Topology MeasureTheory
open Filter Set Metric
open CollatzAnalytic.OpenAICurvePeriodSimultaneousAndSelfSimilarSystemCore
open CollatzAnalytic.OpenAISelfSimilarSubadditivityBlocksBase
open CollatzAnalytic.OpenAISelfSimilarSubadditivityBlocksAndSyracuseNoOverlapsCore
open CollatzAnalytic.OpenAISelfSimilarCodingAttractorBase
open OAISelfSimilarSystem

noncomputable section

section SimilarityDimensionAndGibbs

variable {ι : Type*} [Fintype ι]

/-- Moran similarity Dirichlet polynomial `Φ(s) := ∑ i, |S.ratio i|^s`. -/
def oaiSimilaritySum (S : OAISelfSimilarSystem ι) (s : ℝ) : ℝ :=
  ∑ i : ι, |S.ratio i| ^ s

lemma oaiSimilaritySum_continuous (S : OAISelfSimilarSystem ι) :
    Continuous (oaiSimilaritySum S) := by
  have heq : oaiSimilaritySum S = fun s => ∑ i : ι, Real.exp (Real.log |S.ratio i| * s) := by
    ext s
    unfold oaiSimilaritySum
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Real.rpow_def_of_pos (S.ratio_pos i) s
  rw [heq]
  fun_prop

lemma oaiSimilaritySum_strictAnti [Nonempty ι] (S : OAISelfSimilarSystem ι) :
    StrictAnti (oaiSimilaritySum S) := by
  intro a b hab
  unfold oaiSimilaritySum
  refine Finset.sum_lt_sum (fun i _ => ?_) ?_
  · rw [Real.rpow_def_of_pos (S.ratio_pos i) b, Real.rpow_def_of_pos (S.ratio_pos i) a]
    have hlog_neg : Real.log |S.ratio i| < 0 := Real.log_neg (S.ratio_pos i) (S.ratio_lt_one i)
    exact (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hab hlog_neg)).le
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
    rw [Real.rpow_def_of_pos (S.ratio_pos i₀) b, Real.rpow_def_of_pos (S.ratio_pos i₀) a]
    have hlog_neg : Real.log |S.ratio i₀| < 0 := Real.log_neg (S.ratio_pos i₀) (S.ratio_lt_one i₀)
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hab hlog_neg)

lemma oaiSimilaritySum_zero (S : OAISelfSimilarSystem ι) :
    oaiSimilaritySum S 0 = (Fintype.card ι : ℝ) := by
  simp [oaiSimilaritySum]

lemma oaiSimilaritySum_exists_lt_one [Nonempty ι] (S : OAISelfSimilarSystem ι) :
    ∃ N : ℕ, oaiSimilaritySum S (N : ℝ) < 1 := by
  have hr0 : 0 ≤ oaiMaxRatio S := (oaiMaxRatio_pos S).le
  have hr1 : oaiMaxRatio S < 1 := oaiMaxRatio_lt_one S
  have hpow : Tendsto (fun N : ℕ => (Fintype.card ι : ℝ) * oaiMaxRatio S ^ N) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul
      (Fintype.card ι : ℝ)
  obtain ⟨N, hN⟩ := (hpow.eventually (eventually_lt_nhds zero_lt_one)).exists
  refine ⟨N, ?_⟩
  calc oaiSimilaritySum S (N : ℝ)
      = ∑ i : ι, |S.ratio i| ^ N := by
          unfold oaiSimilaritySum
          refine Finset.sum_congr rfl fun i _ => Real.rpow_natCast |S.ratio i| N
    _ ≤ ∑ _i : ι, oaiMaxRatio S ^ N :=
          Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (abs_nonneg _) (abs_ratio_le_oaiMaxRatio S i) N
    _ = (Fintype.card ι : ℝ) * oaiMaxRatio S ^ N := by simp
    _ < 1 := hN

/-- Existence and uniqueness of the positive Moran similarity dimension when `2 ≤ Fintype.card ι`. -/
theorem oai_existsUnique_similarityDimension (S : OAISelfSimilarSystem ι)
    (hcard : 2 ≤ Fintype.card ι) :
    ∃! s : ℝ, oaiSimilaritySum S s = 1 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨N, hN⟩ := oaiSimilaritySum_exists_lt_one S
  have h0_gt : (1 : ℝ) < oaiSimilaritySum S 0 := by
    rw [oaiSimilaritySum_zero]
    have hc : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    linarith
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hivt := intermediate_value_Icc' hN0 (oaiSimilaritySum_continuous S).continuousOn
  have hmem : (1 : ℝ) ∈ Set.Icc (oaiSimilaritySum S (N : ℝ)) (oaiSimilaritySum S 0) :=
    ⟨hN.le, h0_gt.le⟩
  obtain ⟨s, _, hs⟩ := hivt hmem
  refine ⟨s, hs, fun t ht => ?_⟩
  exact (oaiSimilaritySum_strictAnti S).injective (ht.trans hs.symm)

/-- Unique Moran similarity dimension of `S` (`2 ≤ Fintype.card ι`). -/
def oaiSimilarityDimension (S : OAISelfSimilarSystem ι) (hcard : 2 ≤ Fintype.card ι) : ℝ :=
  Classical.choose (oai_existsUnique_similarityDimension S hcard).exists

lemma oaiSimilarityDimension_sum_eq_one (S : OAISelfSimilarSystem ι) (hcard : 2 ≤ Fintype.card ι) :
    oaiSimilaritySum S (oaiSimilarityDimension S hcard) = 1 :=
  Classical.choose_spec (oai_existsUnique_similarityDimension S hcard).exists

lemma oaiSimilarityDimension_pos (S : OAISelfSimilarSystem ι) (hcard : 2 ≤ Fintype.card ι) :
    0 < oaiSimilarityDimension S hcard := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  by_contra hle
  rw [not_lt] at hle
  have hge : oaiSimilaritySum S 0 ≤ oaiSimilaritySum S (oaiSimilarityDimension S hcard) :=
    (oaiSimilaritySum_strictAnti S).antitone hle
  rw [oaiSimilarityDimension_sum_eq_one S hcard, oaiSimilaritySum_zero] at hge
  have hc : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  linarith

lemma lt_oaiSimilarityDimension_of_one_lt_sum (S : OAISelfSimilarSystem ι)
    (hcard : 2 ≤ Fintype.card ι) {a : ℝ} (ha : 1 < oaiSimilaritySum S a) :
    a < oaiSimilarityDimension S hcard := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [← oaiSimilarityDimension_sum_eq_one S hcard] at ha
  exact (oaiSimilaritySum_strictAnti S).lt_iff_gt.mp ha

lemma oaiSimilarityDimension_lt_of_sum_lt_one (S : OAISelfSimilarSystem ι)
    (hcard : 2 ≤ Fintype.card ι) {b : ℝ} (hb : oaiSimilaritySum S b < 1) :
    oaiSimilarityDimension S hcard < b := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [← oaiSimilarityDimension_sum_eq_one S hcard] at hb
  exact (oaiSimilaritySum_strictAnti S).lt_iff_gt.mp hb

/-- Natural-logarithm Lyapunov exponent `∑ i, wᵢ (-log |rᵢ|) = S.lyapunov * log 2`. -/
def naturalLyapunov (S : OAISelfSimilarSystem ι) : ℝ :=
  ∑ i : ι, S.weight i * (-Real.log |S.ratio i|)

lemma naturalLyapunov_eq_mul_log_two (S : OAISelfSimilarSystem ι) :
    naturalLyapunov S = S.lyapunov * Real.log 2 := by
  unfold naturalLyapunov lyapunov
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hneg : -(∑ i : ι, S.weight i * Real.log |S.ratio i|) =
      ∑ i : ι, S.weight i * (-Real.log |S.ratio i|) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [div_mul_cancel₀ _ hlog2, hneg]

lemma naturalLyapunov_pos [Nonempty ι] (S : OAISelfSimilarSystem ι) :
    0 < naturalLyapunov S := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  unfold naturalLyapunov
  refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hw := (S.weight_pos i).le
    have hlog := neg_nonneg.mpr (Real.log_neg (S.ratio_pos i) (S.ratio_lt_one i)).le
    exact mul_nonneg hw hlog
  · exact mul_pos (S.weight_pos i₀) (neg_pos.mpr (Real.log_neg (S.ratio_pos i₀) (S.ratio_lt_one i₀)))

private lemma sscd_gibbs_ineq (p q : ι → ℝ)
    (hp_pos : ∀ i, 0 < p i) (hq_pos : ∀ i, 0 < q i)
    (hp_sum : ∑ i : ι, p i = 1) (hq_sum : ∑ i : ι, q i = 1) :
    ∑ i : ι, p i * Real.log (q i) ≤ ∑ i : ι, p i * Real.log (p i) ∧
      ((∑ i : ι, p i * Real.log (q i) = ∑ i : ι, p i * Real.log (p i)) ↔ ∀ i, p i = q i) := by
  have hterm : ∀ i : ι, p i * Real.log (q i) - p i * Real.log (p i) ≤ q i - p i := by
    intro i
    have hdiv_pos : 0 < q i / p i := div_pos (hq_pos i) (hp_pos i)
    have hlog : Real.log (q i / p i) ≤ q i / p i - 1 := Real.log_le_sub_one_of_pos hdiv_pos
    have hmul := mul_le_mul_of_nonneg_left hlog (hp_pos i).le
    have hp0 : p i ≠ 0 := (hp_pos i).ne'
    rw [Real.log_div (hq_pos i).ne' hp0] at hmul
    have h1 : p i * (Real.log (q i) - Real.log (p i)) = p i * Real.log (q i) - p i * Real.log (p i) := by
      ring
    have h2 : p i * (q i / p i - 1) = q i - p i := by field_simp [hp0]
    linarith
  have hsum_le : ∑ i : ι, (p i * Real.log (q i) - p i * Real.log (p i)) ≤ 0 := by
    calc ∑ i : ι, (p i * Real.log (q i) - p i * Real.log (p i))
        ≤ ∑ i : ι, (q i - p i) := Finset.sum_le_sum fun i _ => hterm i
      _ = (∑ i : ι, q i) - (∑ i : ι, p i) := Finset.sum_sub_distrib q p
      _ = 0 := by rw [hq_sum, hp_sum, sub_self]
  rw [Finset.sum_sub_distrib, sub_nonpos] at hsum_le
  refine ⟨hsum_le, ?_⟩
  constructor
  · intro heq i₀
    by_contra hne
    have hlt_i₀ : p i₀ * Real.log (q i₀) - p i₀ * Real.log (p i₀) < q i₀ - p i₀ := by
      have hdiv_pos : 0 < q i₀ / p i₀ := div_pos (hq_pos i₀) (hp_pos i₀)
      have hdiv_ne : q i₀ / p i₀ ≠ 1 := by
        intro h1
        apply hne
        have hp0 : p i₀ ≠ 0 := (hp_pos i₀).ne'
        exact ((div_eq_one_iff_eq hp0).mp h1).symm
      have hlog : Real.log (q i₀ / p i₀) < q i₀ / p i₀ - 1 :=
        Real.log_lt_sub_one_of_pos hdiv_pos hdiv_ne
      have hmul := mul_lt_mul_of_pos_left hlog (hp_pos i₀)
      have hp0 : p i₀ ≠ 0 := (hp_pos i₀).ne'
      rw [Real.log_div (hq_pos i₀).ne' hp0] at hmul
      have h1 : p i₀ * (Real.log (q i₀) - Real.log (p i₀)) =
          p i₀ * Real.log (q i₀) - p i₀ * Real.log (p i₀) := by ring
      have h2 : p i₀ * (q i₀ / p i₀ - 1) = q i₀ - p i₀ := by field_simp [hp0]
      linarith
    have hlt_sum : ∑ i : ι, (p i * Real.log (q i) - p i * Real.log (p i)) < ∑ i : ι, (q i - p i) :=
      Finset.sum_lt_sum (fun i _ => hterm i) ⟨i₀, Finset.mem_univ i₀, hlt_i₀⟩
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hq_sum, hp_sum, sub_self, heq, sub_self] at hlt_sum
    exact lt_irrefl 0 hlt_sum
  · intro hall
    refine Finset.sum_congr rfl fun i _ => by rw [hall i]

/-- KL/Gibbs Variational Principle: `H(w) / λ_nat(S) ≤ s`, with equality iff `wᵢ = |rᵢ|^s`. -/
theorem oai_kl_variational_dimension_le (S : OAISelfSimilarSystem ι) (hcard : 2 ≤ Fintype.card ι) :
    shannonEntropy S.weight / naturalLyapunov S ≤ oaiSimilarityDimension S hcard ∧
      (shannonEntropy S.weight / naturalLyapunov S = oaiSimilarityDimension S hcard ↔
        ∀ i : ι, S.weight i = |S.ratio i| ^ oaiSimilarityDimension S hcard) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let s : ℝ := oaiSimilarityDimension S hcard
  let q : ι → ℝ := fun i => |S.ratio i| ^ s
  have hq_pos : ∀ i, 0 < q i := fun i => Real.rpow_pos_of_pos (S.ratio_pos i) s
  have hq_sum : ∑ i : ι, q i = 1 := oaiSimilarityDimension_sum_eq_one S hcard
  have hgibbs := sscd_gibbs_ineq S.weight q S.weight_pos hq_pos S.weight_sum hq_sum
  have hlog_q : ∑ i : ι, S.weight i * Real.log (q i) = -(s * naturalLyapunov S) := by
    calc ∑ i : ι, S.weight i * Real.log (q i)
        = ∑ i : ι, S.weight i * (s * Real.log |S.ratio i|) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [show q i = |S.ratio i| ^ s from rfl, Real.log_rpow (S.ratio_pos i)]
      _ = -(s * ∑ i : ι, S.weight i * (-Real.log |S.ratio i|)) := by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = -(s * naturalLyapunov S) := by rw [naturalLyapunov]
  have hsh : shannonEntropy S.weight = -(∑ i : ι, S.weight i * Real.log (S.weight i)) := by
    unfold shannonEntropy
    simp only [Real.negMulLog_eq_neg]
    rw [Finset.sum_neg_distrib]
  have hlyap : 0 < naturalLyapunov S := naturalLyapunov_pos S
  have hle_prod : shannonEntropy S.weight ≤ s * naturalLyapunov S := by
    linarith [hgibbs.1]
  have hle : shannonEntropy S.weight / naturalLyapunov S ≤ s := (div_le_iff₀ hlyap).mpr hle_prod
  refine ⟨hle, ?_⟩
  rw [div_eq_iff hlyap.ne']
  constructor
  · intro heq
    have hlog_eq : ∑ i : ι, S.weight i * Real.log (q i) = ∑ i : ι, S.weight i * Real.log (S.weight i) := by
      linarith
    exact hgibbs.2.mp hlog_eq
  · intro hall
    have hlog_eq : ∑ i : ι, S.weight i * Real.log (q i) = ∑ i : ι, S.weight i * Real.log (S.weight i) :=
      hgibbs.2.mpr hall
    linarith

/-- Hausdorff dimension upper bound from the Moran similarity dimension. -/
theorem oaiAttractor_dimH_le_similarityDimension (S : OAISelfSimilarSystem ι)
    (hcard : 2 ≤ Fintype.card ι) :
    dimH (oaiAttractor S) ≤ min 1 (ENNReal.ofReal (oaiSimilarityDimension S hcard)) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hs0 : 0 ≤ oaiSimilarityDimension S hcard := (oaiSimilarityDimension_pos S hcard).le
  have hsum : ∑ i : ι, |S.ratio i| ^ oaiSimilarityDimension S hcard ≤ 1 :=
    (oaiSimilarityDimension_sum_eq_one S hcard).le
  exact (oaiAttractor_hausdorffMeasure_and_dimH_le S hs0 hsum).2.2

end SimilarityDimensionAndGibbs

section CollatzAndSyracuseInstances

/-- Bracketing the Moran similarity dimension of `collatzRunBlockIFS p` strictly inside `(1, 2)`. -/
theorem collatzRunBlockIFS_similarityDimension_between_one_and_two (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    let S := collatzRunBlockIFS p hp0 hp1
    1 < oaiSimilarityDimension S (by simp) ∧ oaiSimilarityDimension S (by simp) < 2 := by
  intro S
  have h1 : oaiSimilaritySum S 1 = 5 / 4 := by
    simp only [oaiSimilaritySum, Fin.sum_univ_two, Real.rpow_one, S, collatzRunBlockIFS]
    norm_num
  have h2 : oaiSimilaritySum S 2 = 13 / 16 := by
    simp only [oaiSimilaritySum, Fin.sum_univ_two, Real.rpow_two, S, collatzRunBlockIFS]
    norm_num
  exact ⟨lt_oaiSimilarityDimension_of_one_lt_sum S (by simp) (by linarith),
    oaiSimilarityDimension_lt_of_sum_lt_one S (by simp) (by linarith)⟩

/-- Strictly contractive high-halving Syracuse IFS `{x ↦ (3 x + 1) / 2^a : 3 ≤ a ≤ A_max}`. -/
def syracuseHighHalvingIFS (A_max : ℕ) (_hA : 3 ≤ A_max) (w : Fin (A_max - 2) → ℝ)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) : OAISelfSimilarSystem (Fin (A_max - 2)) where
  ratio i := (3 : ℝ) / (2 : ℝ) ^ (i.val + 3)
  offset i := (1 : ℝ) / (2 : ℝ) ^ (i.val + 3)
  weight i := w i
  ratio_pos i := by
    have hp : 0 < (3 : ℝ) / (2 : ℝ) ^ (i.val + 3) := by positivity
    rw [abs_of_pos hp]; exact hp
  ratio_lt_one i := by
    have hp : 0 < (3 : ℝ) / (2 : ℝ) ^ (i.val + 3) := by positivity
    rw [abs_of_pos hp, div_lt_one (by positivity)]
    have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (i.val + 3) := by
      have : 8 ≤ 2 ^ (i.val + 3) := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (i.val + 3) := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast this
    linarith
  weight_pos := hw_pos
  weight_sum := hw_sum

/-- High-halving Syracuse IFS inherits `OAINoExactOverlaps` from `syracuseCutoffIFS` (`#455`),
and for `4 ≤ A_max` exhibits a strict Cantor gap `s < 1` and `dimH(K) < 1`. -/
theorem syracuseHighHalvingIFS_noOverlaps_and_cantor_dimH_lt_one
    (A_max : ℕ) (hA : 3 ≤ A_max) (w : Fin (A_max - 2) → ℝ)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) :
    let S := syracuseHighHalvingIFS A_max hA w hw_pos hw_sum
    OAINoExactOverlaps S ∧ S.entropyRate = shannonEntropy S.weight ∧
      (∀ hA4 : 4 ≤ A_max,
        let hcard : 2 ≤ Fintype.card (Fin (A_max - 2)) := by simp; omega
        oaiSimilarityDimension S hcard < 1 ∧ dimH (oaiAttractor S) < 1) := by
  intro S
  have hA2 : 2 ≤ A_max := by omega
  have hm_pos : 0 < ((A_max - 1 : ℕ) : ℝ) := by
    have : 0 < A_max - 1 := by omega
    exact_mod_cast this
  let w_ext : Fin (A_max - 1) → ℝ := fun _ => 1 / ((A_max - 1 : ℕ) : ℝ)
  have hw_ext_pos : ∀ i : Fin (A_max - 1), 0 < w_ext i := fun _ => div_pos one_pos hm_pos
  have hw_ext_sum : ∑ i : Fin (A_max - 1), w_ext i = 1 := by
    simp only [w_ext, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_pos.ne']
  let S_cut := syracuseCutoffIFS A_max hA2 w_ext hw_ext_pos hw_ext_sum
  have hcut := syracuseCutoffIFS_noExactOverlaps_and_entropyRate A_max hA2 w_ext hw_ext_pos hw_ext_sum
  have hcut_same : OAISameLengthNoExactOverlaps S_cut :=
    (oai_noExactOverlaps_iff_sameLength_and_shannon S_cut).1.mp hcut.1
  let lift : Fin (A_max - 2) → Fin (A_max - 1) := fun j => ⟨j.val + 1, by omega⟩
  have hlift_inj : Function.Injective lift := by
    intro a b hab
    have hval : a.val + 1 = b.val + 1 := congrArg Fin.val hab
    exact Fin.ext (by omega)
  have hratio_eq : ∀ j : Fin (A_max - 2), S.ratio j = S_cut.ratio (lift j) := by
    intro j
    simp only [S, syracuseHighHalvingIFS, S_cut, syracuseCutoffIFS, lift]
  have hoff_eq : ∀ j : Fin (A_max - 2), S.offset j = S_cut.offset (lift j) := by
    intro j
    simp only [S, syracuseHighHalvingIFS, S_cut, syracuseCutoffIFS, lift]
  have hmap_eq : ∀ {n : ℕ} (u : Fin n → Fin (A_max - 2)),
      S.completeMap u = S_cut.completeMap (fun k => lift (u k)) := by
    intro n u
    induction n with
    | zero => simp [completeMap]
    | succ k ih =>
        simp only [completeMap]
        rw [hratio_eq (u 0), hoff_eq (u 0), ih (fun t => u t.succ)]
  have hS_same : OAISameLengthNoExactOverlaps S := by
    intro n u v huv
    dsimp only at huv
    rw [hmap_eq u, hmap_eq v] at huv
    have hfn := hcut_same n huv
    funext k
    exact hlift_inj (congrFun hfn k)
  have hS_iff := oai_noExactOverlaps_iff_sameLength_and_shannon S
  have : Nonempty (Fin (A_max - 2)) := ⟨⟨0, by omega⟩⟩
  refine ⟨hS_iff.1.mpr hS_same, (hS_iff.2 hS_same).2, fun hA4 => ?_⟩
  have hsum_1 : oaiSimilaritySum S 1 < 1 := by
    have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, (3 : ℝ) / (2 : ℝ) ^ (k + 3) ≤ 3 / 4 := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ih =>
          have hpow_sum : ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k = 2 * (1 - (1 / 2 : ℝ) ^ m) := by
            rw [geom_sum_eq (by norm_num)]; ring
          have hterm : ∑ k ∈ Finset.range (m + 1), (3 : ℝ) / (2 : ℝ) ^ (k + 3) =
              (3 / 8 : ℝ) * ∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [pow_add, one_div, inv_pow]; ring
          have hpow1 : ∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ k =
              2 * (1 - (1 / 2 : ℝ) ^ (m + 1)) := by
            rw [geom_sum_eq (by norm_num)]; ring
          rw [hterm, hpow1]
          have hnon : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
          linarith
    have heq_range : oaiSimilaritySum S 1 =
        ∑ k ∈ Finset.range (A_max - 2), (3 : ℝ) / (2 : ℝ) ^ (k + 3) := by
      unfold oaiSimilaritySum
      rw [← Fin.sum_univ_eq_sum_range (fun k => (3 : ℝ) / (2 : ℝ) ^ (k + 3))]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hp : 0 < (3 : ℝ) / (2 : ℝ) ^ (i.val + 3) := by positivity
      rw [Real.rpow_one, show S.ratio i = (3 : ℝ) / (2 : ℝ) ^ (i.val + 3) from rfl, abs_of_pos hp]
    rw [heq_range]
    exact lt_of_le_of_lt (hgeom (A_max - 2)) (by norm_num)
  let hcard : 2 ≤ Fintype.card (Fin (A_max - 2)) := by simp; omega
  have hs_lt : oaiSimilarityDimension S hcard < 1 :=
    oaiSimilarityDimension_lt_of_sum_lt_one S hcard hsum_1
  have hdim_le := oaiAttractor_dimH_le_similarityDimension S hcard
  have hdim_lt : dimH (oaiAttractor S) < 1 := by
    have hs_enn : ENNReal.ofReal (oaiSimilarityDimension S hcard) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff one_pos |>.mpr hs_lt
    exact lt_of_le_of_lt (le_trans hdim_le (min_le_right 1 _)) hs_enn
  exact ⟨hs_lt, hdim_lt⟩

/-- **Principal Theorem `#461` (`0` Premises):**
Combines compact nonempty Hutchinson attractor & Hausdorff measure bound, unique Moran similarity
dimension, KL Gibbs variational maximum, `1 < s_run < 2` for `collatzRunBlockIFS`, and strict
Cantor gap `OAINoExactOverlaps` + `s_syr < 1` + `dimH < 1` for `syracuseHighHalvingIFS` (`a ≥ 3`). -/
theorem openai_self_similar_coding_attractor_hausdorff_and_similarity_dimension :
    (∀ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1),
      let S := collatzRunBlockIFS p hp0 hp1
      IsCompact (oaiAttractor S) ∧ (oaiAttractor S).Nonempty ∧
        oaiAttractor S = ⋃ i : Fin 2, oaiAffineMap S i '' oaiAttractor S ∧
        1 < oaiSimilarityDimension S (by simp) ∧
        oaiSimilarityDimension S (by simp) < 2 ∧
        shannonEntropy S.weight / naturalLyapunov S ≤ oaiSimilarityDimension S (by simp)) ∧
    (∀ (A_max : ℕ) (hA : 3 ≤ A_max) (w : Fin (A_max - 2) → ℝ)
        (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1),
      let S := syracuseHighHalvingIFS A_max hA w hw_pos hw_sum
      OAINoExactOverlaps S ∧ S.entropyRate = shannonEntropy S.weight ∧
        (∀ _hA4 : 4 ≤ A_max,
          let hcard : 2 ≤ Fintype.card (Fin (A_max - 2)) := by simp; omega
          oaiSimilarityDimension S hcard < 1 ∧ dimH (oaiAttractor S) < 1)) := by
  refine ⟨fun p hp0 hp1 => ?_, fun A_max hA w hw_pos hw_sum => ?_⟩
  · have hbtw := collatzRunBlockIFS_similarityDimension_between_one_and_two p hp0 hp1
    have hkl := oai_kl_variational_dimension_le (collatzRunBlockIFS p hp0 hp1) (by simp)
    exact ⟨oaiAttractor_compact _, oaiAttractor_nonempty _, oaiAttractor_eq_iUnion _,
      hbtw.1, hbtw.2, hkl.1⟩
  · exact syracuseHighHalvingIFS_noOverlaps_and_cantor_dimH_lt_one A_max hA w hw_pos hw_sum

end CollatzAndSyracuseInstances

end

end CollatzAnalytic.OpenAISelfSimilarCodingAttractorAndSimilarityDimensionCore

-- APAF Bioinformatics | OpenAISelfSimilarCodingAttractorAndSimilarityDimensionCore.lean | Approved | 2026-12-16
