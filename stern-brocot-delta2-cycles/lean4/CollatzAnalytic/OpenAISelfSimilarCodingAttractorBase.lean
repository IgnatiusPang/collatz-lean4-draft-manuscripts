/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.OpenAISelfSimilarSubadditivityBlocksBase
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# OpenAI Family 148 Self-Similar Coding Map, Compact Attractor, & Hausdorff Bounds

Clean-room formalisation of the OpenAI Math Corpus (`SelfSimilar/Coding.lean` and
`SelfSimilar/Attractor.lean`) adapted to `OAISelfSimilarSystem ι`:
1. Sequence shift `oaiShift`, single-letter contractions `oaiAffineMap`, and finite-word maps
   `oaiWordMap` (`oaiWordMap_append`, `oaiWordMap_lipschitz`).
2. Infinite geometric coding series `oaiCodingPoint`, absolute summability, continuity on the
   product Cantor space `(ℕ → ι)` with discrete fibre topology, and shift conjugacy.
3. Compactness (`oaiAttractor_compact`), nonemptiness, Hutchinson invariance
   `oaiAttractor S = ⋃ i, oaiAffineMap S i '' oaiAttractor S`, and cylinder cover
   `oaiAttractor S = ⋃ w : Fin n → ι, oaiWordMap S w '' oaiAttractor S`.
4. Cylinder covering Hausdorff measure and Hausdorff dimension bound: whenever `[Nonempty ι]` and
   `∑ i : ι, |S.ratio i| ^ d ≤ 1` (`0 ≤ d`), we have `μH[d] (oaiAttractor S) ≠ ⊤` and
   `dimH (oaiAttractor S) ≤ min 1 (ENNReal.ofReal d)`.
-/

namespace CollatzAnalytic.OpenAISelfSimilarCodingAttractorBase

open scoped BigOperators ENNReal NNReal Topology MeasureTheory
open Filter Set Metric
open CollatzAnalytic.OpenAICurvePeriodSimultaneousAndSelfSimilarSystemCore
open CollatzAnalytic.OpenAISelfSimilarSubadditivityBlocksBase
open OAISelfSimilarSystem

noncomputable section

/-- Left shift on infinite symbol sequences. -/
def oaiShift {ι : Type*} (x : ℕ → ι) (k : ℕ) : ℕ → ι := fun n => x (n + k)

lemma oaiShift_zero {ι : Type*} (x : ℕ → ι) : oaiShift x 0 = x := rfl

lemma oaiShift_add {ι : Type*} (x : ℕ → ι) (k m : ℕ) :
    oaiShift (oaiShift x k) m = oaiShift x (k + m) := by
  ext n; dsimp [oaiShift]; congr 1; omega

lemma oaiShift_continuous {ι : Type*} [TopologicalSpace ι] (k : ℕ) :
    Continuous (fun x : ℕ → ι => oaiShift x k) :=
  continuous_pi fun n => continuous_apply (n + k)

private lemma ssca_finset_prod_le_pow {α : Type*} (s : Finset α) (f : α → ℝ) {M : ℝ}
    (hf0 : ∀ a ∈ s, 0 ≤ f a) (hfM : ∀ a ∈ s, f a ≤ M) :
    ∏ a ∈ s, f a ≤ M ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
      have haM : f a ≤ M := hfM a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∏ x ∈ s, f x :=
        Finset.prod_nonneg fun x hx => hf0 x (Finset.mem_insert_of_mem hx)
      have hsM : ∏ x ∈ s, f x ≤ M ^ s.card :=
        ih (fun x hx => hf0 x (Finset.mem_insert_of_mem hx))
          (fun x hx => hfM x (Finset.mem_insert_of_mem hx))
      have hM0 : 0 ≤ M := le_trans ha0 haM
      calc f a * ∏ x ∈ s, f x ≤ M * ∏ x ∈ s, f x := mul_le_mul_of_nonneg_right haM hs0
        _ ≤ M * M ^ s.card := mul_le_mul_of_nonneg_left hsM hM0

section CodingAndAttractor

variable {ι : Type*} [Fintype ι]

/-- Single-letter affine contraction `y ↦ rᵢ y + bᵢ` of a self-similar system. -/
def oaiAffineMap (S : OAISelfSimilarSystem ι) (i : ι) (y : ℝ) : ℝ :=
  S.ratio i * y + S.offset i

/-- Finite-word affine contraction induced by `S.completeMap w`. -/
def oaiWordMap (S : OAISelfSimilarSystem ι) {n : ℕ} (w : Fin n → ι) (y : ℝ) : ℝ :=
  (S.completeMap w).1 * y + (S.completeMap w).2

/-- Absolute contraction factor `|(S.completeMap w).1|` of cylinder `w`. -/
def oaiCylinderRatio (S : OAISelfSimilarSystem ι) {n : ℕ} (w : Fin n → ι) : ℝ :=
  |(S.completeMap w).1|

lemma oaiWordMap_zero (S : OAISelfSimilarSystem ι) (w : Fin 0 → ι) (y : ℝ) :
    oaiWordMap S w y = y := by
  simp [oaiWordMap, completeMap]

lemma oaiWordMap_singleton (S : OAISelfSimilarSystem ι) (i : ι) (y : ℝ) :
    oaiWordMap S (fun _ : Fin 1 => i) y = oaiAffineMap S i y := by
  simp [oaiWordMap, oaiAffineMap, completeMap]

lemma oaiWordMap_append (S : OAISelfSimilarSystem ι) {m n : ℕ}
    (u : Fin m → ι) (v : Fin n → ι) (y : ℝ) :
    oaiWordMap S (Fin.append u v) y = oaiWordMap S u (oaiWordMap S v y) := by
  simp only [oaiWordMap, completeMap_append, affineComp]
  ring

lemma oai_completeMap_fst_eq_prod (S : OAISelfSimilarSystem ι) :
    ∀ {n : ℕ} (w : Fin n → ι), (S.completeMap w).1 = ∏ k : Fin n, S.ratio (w k)
  | 0, _ => by simp [completeMap]
  | _ + 1, w => by
      simp only [completeMap]
      rw [oai_completeMap_fst_eq_prod S (fun k => w k.succ), Fin.prod_univ_succ]

lemma oaiCylinderRatio_eq_prod (S : OAISelfSimilarSystem ι) {n : ℕ}
    (w : Fin n → ι) : oaiCylinderRatio S w = ∏ k : Fin n, |S.ratio (w k)| := by
  rw [oaiCylinderRatio, oai_completeMap_fst_eq_prod]
  exact Finset.abs_prod Finset.univ (fun k : Fin n => S.ratio (w k))

lemma oaiCylinderRatio_pos (S : OAISelfSimilarSystem ι) {n : ℕ}
    (w : Fin n → ι) : 0 < oaiCylinderRatio S w := by
  rw [oaiCylinderRatio_eq_prod]
  exact Finset.prod_pos fun k _ => S.ratio_pos (w k)

lemma oaiWordMap_lipschitz (S : OAISelfSimilarSystem ι) {n : ℕ} (w : Fin n → ι) :
    LipschitzWith (Real.toNNReal (oaiCylinderRatio S w)) (oaiWordMap S w) :=
  LipschitzWith.of_dist_le_mul fun y z => by
    rw [Real.dist_eq, Real.dist_eq]
    have hsub : oaiWordMap S w y - oaiWordMap S w z = (S.completeMap w).1 * (y - z) := by
      simp only [oaiWordMap]; ring
    rw [hsub, abs_mul, Real.coe_toNNReal _ (oaiCylinderRatio_pos S w).le]
    rfl

/-- Maximum contraction ratio across all letters of `S`. -/
def oaiMaxRatio [Nonempty ι] (S : OAISelfSimilarSystem ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |S.ratio i|)

lemma oaiMaxRatio_pos [Nonempty ι] (S : OAISelfSimilarSystem ι) :
    0 < oaiMaxRatio S := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact lt_of_lt_of_le (S.ratio_pos i) (Finset.le_sup' (fun j => |S.ratio j|) (Finset.mem_univ i))

lemma oaiMaxRatio_lt_one [Nonempty ι] (S : OAISelfSimilarSystem ι) :
    oaiMaxRatio S < 1 := by
  unfold oaiMaxRatio
  rw [Finset.sup'_lt_iff]
  intro i _
  exact S.ratio_lt_one i

lemma abs_ratio_le_oaiMaxRatio [Nonempty ι] (S : OAISelfSimilarSystem ι) (i : ι) :
    |S.ratio i| ≤ oaiMaxRatio S :=
  Finset.le_sup' (fun j => |S.ratio j|) (Finset.mem_univ i)

lemma oaiCylinderRatio_le_pow [Nonempty ι] (S : OAISelfSimilarSystem ι) {n : ℕ}
    (w : Fin n → ι) : oaiCylinderRatio S w ≤ oaiMaxRatio S ^ n := by
  rw [oaiCylinderRatio_eq_prod]
  simpa using ssca_finset_prod_le_pow Finset.univ (fun k : Fin n => |S.ratio (w k)|)
    (fun k _ => abs_nonneg _) (fun k _ => abs_ratio_le_oaiMaxRatio S (w k))

/-- Maximum offset magnitude across all letters of `S`. -/
def oaiMaxOffset [Nonempty ι] (S : OAISelfSimilarSystem ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |S.offset i|)

lemma oaiMaxOffset_nonneg [Nonempty ι] (S : OAISelfSimilarSystem ι) :
    0 ≤ oaiMaxOffset S := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact le_trans (abs_nonneg _) (Finset.le_sup' (fun j => |S.offset j|) (Finset.mem_univ i))

/-- `n`-th term of the infinite geometric coding series for `(S, x)`. -/
def oaiCodingTerm (S : OAISelfSimilarSystem ι) (x : ℕ → ι) (n : ℕ) : ℝ :=
  (∏ k ∈ Finset.range n, S.ratio (x k)) * S.offset (x n)

lemma oaiCodingTerm_abs_le [Nonempty ι] (S : OAISelfSimilarSystem ι)
    (x : ℕ → ι) (n : ℕ) :
    |oaiCodingTerm S x n| ≤ oaiMaxOffset S * oaiMaxRatio S ^ n := by
  unfold oaiCodingTerm
  rw [abs_mul, Finset.abs_prod]
  have hprod : ∏ k ∈ Finset.range n, |S.ratio (x k)| ≤ oaiMaxRatio S ^ n := by
    simpa using ssca_finset_prod_le_pow (Finset.range n) (fun k => |S.ratio (x k)|)
      (fun k _ => abs_nonneg _) (fun k _ => abs_ratio_le_oaiMaxRatio S (x k))
  have hoff : |S.offset (x n)| ≤ oaiMaxOffset S :=
    Finset.le_sup' (fun j => |S.offset j|) (Finset.mem_univ (x n))
  calc (∏ k ∈ Finset.range n, |S.ratio (x k)|) * |S.offset (x n)|
      ≤ oaiMaxRatio S ^ n * oaiMaxOffset S :=
        mul_le_mul hprod hoff (abs_nonneg _) (pow_nonneg (oaiMaxRatio_pos S).le _)
    _ = oaiMaxOffset S * oaiMaxRatio S ^ n := mul_comm _ _

lemma oaiCodingTerm_summable [Nonempty ι] (S : OAISelfSimilarSystem ι)
    (x : ℕ → ι) : Summable (oaiCodingTerm S x) := by
  have hgeom : Summable (fun n : ℕ => oaiMaxOffset S * oaiMaxRatio S ^ n) :=
    (summable_geometric_of_lt_one (oaiMaxRatio_pos S).le (oaiMaxRatio_lt_one S)).mul_left _
  exact Summable.of_norm_bounded hgeom (fun n => by
    rw [Real.norm_eq_abs]; exact oaiCodingTerm_abs_le S x n)

/-- Infinite-word coding point `∑' n, (∏_{k<n} r_{x_k}) * b_{x_n}`. -/
def oaiCodingPoint (S : OAISelfSimilarSystem ι) (x : ℕ → ι) : ℝ :=
  ∑' n : ℕ, oaiCodingTerm S x n

lemma oaiCodingPoint_eq_affine [Nonempty ι] (S : OAISelfSimilarSystem ι)
    (x : ℕ → ι) :
    oaiCodingPoint S x = oaiAffineMap S (x 0) (oaiCodingPoint S (oaiShift x 1)) := by
  unfold oaiCodingPoint oaiAffineMap
  rw [(oaiCodingTerm_summable S x).tsum_eq_zero_add]
  have hterm : ∀ n : ℕ, oaiCodingTerm S x (n + 1) = S.ratio (x 0) * oaiCodingTerm S (oaiShift x 1) n := by
    intro n
    simp only [oaiCodingTerm, oaiShift, Finset.prod_range_succ']
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, show oaiCodingTerm S x 0 = S.offset (x 0) by simp [oaiCodingTerm]]
  ring

lemma oaiCodingPoint_eq_wordMap [Nonempty ι] (S : OAISelfSimilarSystem ι)
    (x : ℕ → ι) :
    ∀ n : ℕ, oaiCodingPoint S x = oaiWordMap S (fun k : Fin n => x k) (oaiCodingPoint S (oaiShift x n))
  | 0 => by
      simp [oaiWordMap, completeMap, oaiShift_zero]
  | n + 1 => by
      have ih := oaiCodingPoint_eq_wordMap S (oaiShift x 1) n
      have hsh : oaiShift (oaiShift x 1) n = oaiShift x (n + 1) := rfl
      have heq : (fun k : Fin n => oaiShift x 1 k) = (fun k : Fin n => x k.succ) := by
        ext k; simp [oaiShift]
      have hc : S.completeMap (fun k : Fin (n + 1) => x k) =
          affineComp (S.affine (x 0)) (S.completeMap (fun k : Fin n => x k.succ)) := rfl
      rw [hsh, heq] at ih
      rw [oaiCodingPoint_eq_affine S x, ih]
      simp only [oaiWordMap, oaiAffineMap, hc, affineComp, affine]
      ring

private lemma oaiCodingPoint_agree_prefix [Nonempty ι] (S : OAISelfSimilarSystem ι)
    {x y : ℕ → ι} {N : ℕ} (hagree : ∀ n < N, x n = y n) :
    |oaiCodingPoint S x - oaiCodingPoint S y| ≤
      2 * oaiMaxOffset S * oaiMaxRatio S ^ N / (1 - oaiMaxRatio S) := by
  have htail_bound : ∀ z : ℕ → ι,
      |∑' m : ℕ, oaiCodingTerm S z (m + N)| ≤
        oaiMaxOffset S * oaiMaxRatio S ^ N / (1 - oaiMaxRatio S) := by
    intro z
    have hsum_z : Summable (fun m : ℕ => oaiCodingTerm S z (m + N)) :=
      (oaiCodingTerm_summable S z).comp_injective (fun _ _ h => Nat.add_right_cancel h)
    have hr0 : 0 ≤ oaiMaxRatio S := (oaiMaxRatio_pos S).le
    have hr1 : oaiMaxRatio S < 1 := oaiMaxRatio_lt_one S
    have hsum_g : Summable (fun m : ℕ => oaiMaxOffset S * oaiMaxRatio S ^ N * oaiMaxRatio S ^ m) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left _
    have hle : |∑' m : ℕ, oaiCodingTerm S z (m + N)| ≤
        ∑' m : ℕ, (oaiMaxOffset S * oaiMaxRatio S ^ N * oaiMaxRatio S ^ m) := by
      calc |∑' m : ℕ, oaiCodingTerm S z (m + N)|
          ≤ ∑' m : ℕ, |oaiCodingTerm S z (m + N)| :=
            (norm_tsum_le_tsum_norm hsum_z.norm).trans_eq rfl
        _ ≤ ∑' m : ℕ, (oaiMaxOffset S * oaiMaxRatio S ^ N * oaiMaxRatio S ^ m) :=
            Summable.tsum_le_tsum (fun m => by
              have h := oaiCodingTerm_abs_le S z (m + N)
              rw [pow_add, mul_comm (oaiMaxRatio S ^ m) (oaiMaxRatio S ^ N), ← mul_assoc] at h
              exact h) hsum_z.abs hsum_g
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1] at hle
    simpa [div_eq_mul_inv] using hle
  have hprefix_eq : ∀ n < N, oaiCodingTerm S x n = oaiCodingTerm S y n := by
    intro n hn
    unfold oaiCodingTerm
    have hp : ∏ k ∈ Finset.range n, S.ratio (x k) = ∏ k ∈ Finset.range n, S.ratio (y k) :=
      Finset.prod_congr rfl fun k hk => by rw [hagree k (lt_trans (Finset.mem_range.mp hk) hn)]
    rw [hp, hagree n hn]
  have hsplit_x : oaiCodingPoint S x =
      (∑ n ∈ Finset.range N, oaiCodingTerm S x n) + ∑' m : ℕ, oaiCodingTerm S x (m + N) := by
    simpa [oaiCodingPoint, add_comm] using (Summable.sum_add_tsum_nat_add N (oaiCodingTerm_summable S x)).symm
  have hsplit_y : oaiCodingPoint S y =
      (∑ n ∈ Finset.range N, oaiCodingTerm S y n) + ∑' m : ℕ, oaiCodingTerm S y (m + N) := by
    simpa [oaiCodingPoint, add_comm] using (Summable.sum_add_tsum_nat_add N (oaiCodingTerm_summable S y)).symm
  have hsum_pre : ∑ n ∈ Finset.range N, oaiCodingTerm S x n =
      ∑ n ∈ Finset.range N, oaiCodingTerm S y n :=
    Finset.sum_congr rfl fun n hn => hprefix_eq n (Finset.mem_range.mp hn)
  rw [hsplit_x, hsplit_y, hsum_pre]
  have hsub : (∑ n ∈ Finset.range N, oaiCodingTerm S y n + ∑' m : ℕ, oaiCodingTerm S x (m + N)) -
      (∑ n ∈ Finset.range N, oaiCodingTerm S y n + ∑' m : ℕ, oaiCodingTerm S y (m + N)) =
      (∑' m : ℕ, oaiCodingTerm S x (m + N)) - (∑' m : ℕ, oaiCodingTerm S y (m + N)) := by ring
  rw [hsub]
  calc |(∑' m : ℕ, oaiCodingTerm S x (m + N)) - (∑' m : ℕ, oaiCodingTerm S y (m + N))|
      ≤ |∑' m : ℕ, oaiCodingTerm S x (m + N)| + |∑' m : ℕ, oaiCodingTerm S y (m + N)| :=
        abs_sub _ _
    _ ≤ oaiMaxOffset S * oaiMaxRatio S ^ N / (1 - oaiMaxRatio S) +
          oaiMaxOffset S * oaiMaxRatio S ^ N / (1 - oaiMaxRatio S) :=
        add_le_add (htail_bound x) (htail_bound y)
    _ = 2 * oaiMaxOffset S * oaiMaxRatio S ^ N / (1 - oaiMaxRatio S) := by ring

/-- Continuity of the coding map `(ℕ → ι) → ℝ` under discrete fibre topology on `ι`. -/
lemma oaiCodingPoint_continuous [Nonempty ι] [TopologicalSpace ι] [DiscreteTopology ι]
    (S : OAISelfSimilarSystem ι) : Continuous (oaiCodingPoint S) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hr0 : 0 ≤ oaiMaxRatio S := (oaiMaxRatio_pos S).le
  have hr1 : oaiMaxRatio S < 1 := oaiMaxRatio_lt_one S
  have hpow : Tendsto (fun N : ℕ => (2 * oaiMaxOffset S / (1 - oaiMaxRatio S)) * oaiMaxRatio S ^ N)
      atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul
      (2 * oaiMaxOffset S / (1 - oaiMaxRatio S))
  obtain ⟨N, hN⟩ := (hpow.eventually (eventually_lt_nhds hε)).exists
  let s : Set (ℕ → ι) := ⋂ k : Fin N, (fun y : ℕ → ι => y (k : ℕ)) ⁻¹' {x (k : ℕ)}
  have hs_open : IsOpen s :=
    isOpen_iInter_of_finite fun k : Fin N =>
      (isOpen_discrete {x (k : ℕ)}).preimage (continuous_apply (k : ℕ))
  rw [Filter.eventually_iff, _root_.mem_nhds_iff]
  refine ⟨s, fun y hy => ?_, hs_open, ?_⟩
  · change dist (oaiCodingPoint S y) (oaiCodingPoint S x) < ε
    rw [Real.dist_eq]
    have hagree : ∀ n < N, y n = x n := fun n hn => by
      simpa [Set.mem_preimage, Set.mem_singleton_iff] using Set.mem_iInter.mp hy ⟨n, hn⟩
    have hbd := oaiCodingPoint_agree_prefix S hagree
    have heq : 2 * oaiMaxOffset S * oaiMaxRatio S ^ N / (1 - oaiMaxRatio S) =
        (2 * oaiMaxOffset S / (1 - oaiMaxRatio S)) * oaiMaxRatio S ^ N := by ring
    rw [heq] at hbd
    exact lt_of_le_of_lt hbd hN
  · exact Set.mem_iInter.mpr fun k => by simp [Set.mem_preimage, Set.mem_singleton_iff]

/-- Self-similar attractor `K(S) ⊆ ℝ` as the image of the coding map. -/
def oaiAttractor (S : OAISelfSimilarSystem ι) : Set ℝ :=
  Set.range (oaiCodingPoint S)

lemma oaiAttractor_nonempty [Nonempty ι] (S : OAISelfSimilarSystem ι) :
    (oaiAttractor S).Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨oaiCodingPoint S (fun _ => i), ⟨fun _ => i, rfl⟩⟩

lemma oaiAttractor_compact [Nonempty ι] (S : OAISelfSimilarSystem ι) :
    IsCompact (oaiAttractor S) := by
  let _top : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  exact isCompact_range (oaiCodingPoint_continuous S)

lemma oaiAttractor_eq_iUnion [Nonempty ι] (S : OAISelfSimilarSystem ι) :
    oaiAttractor S = ⋃ i : ι, oaiAffineMap S i '' oaiAttractor S := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    refine Set.mem_iUnion.mpr ⟨x 0, oaiCodingPoint S (oaiShift x 1), ⟨oaiShift x 1, rfl⟩, ?_⟩
    exact (oaiCodingPoint_eq_affine S x).symm
  · rintro hy
    rw [Set.mem_iUnion] at hy
    rcases hy with ⟨i, z, ⟨x, rfl⟩, rfl⟩
    let x' : ℕ → ι := fun n => match n with | 0 => i | k + 1 => x k
    refine ⟨x', ?_⟩
    rw [oaiCodingPoint_eq_affine S x']
    have hshift : oaiShift x' 1 = x := by
      ext k; simp [oaiShift, x']
    rw [hshift]

lemma oaiAttractor_eq_iUnion_word [Nonempty ι] (S : OAISelfSimilarSystem ι) (n : ℕ) :
    oaiAttractor S = ⋃ w : Fin n → ι, oaiWordMap S w '' oaiAttractor S := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    refine Set.mem_iUnion.mpr
      ⟨fun k : Fin n => x k, oaiCodingPoint S (oaiShift x n), ⟨oaiShift x n, rfl⟩, ?_⟩
    exact (oaiCodingPoint_eq_wordMap S x n).symm
  · rintro hy
    rw [Set.mem_iUnion] at hy
    rcases hy with ⟨w, z, ⟨x, rfl⟩, rfl⟩
    let x' : ℕ → ι := fun m => if h : m < n then w ⟨m, h⟩ else x (m - n)
    refine ⟨x', ?_⟩
    rw [oaiCodingPoint_eq_wordMap S x' n]
    have hw : (fun k : Fin n => x' k) = w := by
      ext k; simp [x', k.isLt]
    have hshift : oaiShift x' n = x := by
      ext m
      have hn : ¬ (m + n < n) := by omega
      simp [oaiShift, x', hn]
    rw [hw, hshift]

lemma oaiCylinderRatio_pow_sum_eq (S : OAISelfSimilarSystem ι) (d : ℝ) :
    ∀ n : ℕ, ∑ w : Fin n → ι, oaiCylinderRatio S w ^ d = (∑ i : ι, |S.ratio i| ^ d) ^ n
  | 0 => by
      rw [Fintype.sum_unique]
      simp [oaiCylinderRatio_eq_prod]
  | n + 1 => by
      let eqv := wordAppendEquiv ι n 1
      rw [← Fintype.sum_equiv eqv
        (fun p => oaiCylinderRatio S (eqv p) ^ d)
        (fun w : Fin (n + 1) → ι => oaiCylinderRatio S w ^ d)
        (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ p : (Fin n → ι) × (Fin 1 → ι),
          oaiCylinderRatio S (eqv p) ^ d =
            oaiCylinderRatio S p.1 ^ d * |S.ratio (p.2 0)| ^ d := by
        intro p
        have hcomp : oaiCylinderRatio S (eqv p) = oaiCylinderRatio S p.1 * |S.ratio (p.2 0)| := by
          simp only [oaiCylinderRatio, eqv, wordAppendEquiv, completeMap_append, affineComp,
            Equiv.coe_fn_mk, abs_mul]
          rw [show |(S.completeMap p.2).1| = |S.ratio (p.2 0)| by
            simp [completeMap]]
        rw [hcomp, Real.mul_rpow (oaiCylinderRatio_pos S p.1).le (abs_nonneg _)]
      have hterm_prod : ∀ u : Fin n → ι,
          ∑ v : Fin 1 → ι, oaiCylinderRatio S (eqv (u, v)) ^ d =
            oaiCylinderRatio S u ^ d * ∑ i : ι, |S.ratio i| ^ d := by
        intro u
        simp_rw [hterm (u, _)]
        rw [← Finset.mul_sum]
        congr 1
        exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) (fun v => |S.ratio (v 0)| ^ d)
          (fun i => |S.ratio i| ^ d) (fun _ => rfl)
      simp_rw [hterm_prod, ← Finset.sum_mul, oaiCylinderRatio_pow_sum_eq S d n, pow_succ]

/-- Cylinder cover bound: `∑ |rᵢ|^d ≤ 1` forces `μH[d](K(S)) ≤ ediam(K(S))^d < ⊤` and
`dimH(K(S)) ≤ min 1 d`. -/
theorem oaiAttractor_hausdorffMeasure_and_dimH_le [Nonempty ι]
    (S : OAISelfSimilarSystem ι) {d : ℝ} (hd0 : 0 ≤ d)
    (hsum : ∑ i : ι, |S.ratio i| ^ d ≤ 1) :
    μH[d] (oaiAttractor S) ≤ Metric.ediam (oaiAttractor S) ^ d ∧
      μH[d] (oaiAttractor S) ≠ ⊤ ∧
      dimH (oaiAttractor S) ≤ min 1 (ENNReal.ofReal d) := by
  have hcomp : IsCompact (oaiAttractor S) := oaiAttractor_compact S
  have hdiam_ne : Metric.ediam (oaiAttractor S) ≠ ⊤ := hcomp.isBounded.ediam_ne_top
  let t : ∀ n : ℕ, (Fin n → ι) → Set ℝ := fun n w => oaiWordMap S w '' oaiAttractor S
  let r : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (oaiMaxRatio S ^ n) * Metric.ediam (oaiAttractor S)
  have hr_tendsto : Tendsto r atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ => oaiMaxRatio S ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (oaiMaxRatio_pos S).le (oaiMaxRatio_lt_one S)
    have hpow_enn : Tendsto (fun n : ℕ => ENNReal.ofReal (oaiMaxRatio S ^ n)) atTop (𝓝 0) := by
      rw [show (fun n : ℕ => ENNReal.ofReal (oaiMaxRatio S ^ n)) =
        ENNReal.ofReal ∘ fun n : ℕ => oaiMaxRatio S ^ n from rfl, ← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp hpow
    simpa [r, zero_mul] using ENNReal.Tendsto.mul_const hpow_enn (Or.inr hdiam_ne)
  have hdiam_le : ∀ n : ℕ, ∀ w : Fin n → ι,
      Metric.ediam (t n w) ≤ ENNReal.ofReal (oaiCylinderRatio S w) * Metric.ediam (oaiAttractor S) := by
    intro n w
    exact (oaiWordMap_lipschitz S w).ediam_image_le (oaiAttractor S)
  have ht : ∀ᶠ n in (atTop : Filter ℕ), ∀ w : Fin n → ι, Metric.ediam (t n w) ≤ r n := by
    refine Filter.Eventually.of_forall fun n w => ?_
    refine le_trans (hdiam_le n w) (mul_le_mul_left ?_ _)
    exact ENNReal.ofReal_le_ofReal (oaiCylinderRatio_le_pow S w)
  have hcov : ∀ᶠ n in (atTop : Filter ℕ), oaiAttractor S ⊆ ⋃ w : Fin n → ι, t n w :=
    Filter.Eventually.of_forall fun n => (oaiAttractor_eq_iUnion_word S n).subset
  have hμ_le_liminf :=
    MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum d (oaiAttractor S) r hr_tendsto t ht hcov
  have hstep_le : ∀ n : ℕ,
      (∑ w : Fin n → ι, Metric.ediam (t n w) ^ d) ≤ Metric.ediam (oaiAttractor S) ^ d := by
    intro n
    have hterm_le : ∀ w : Fin n → ι,
        Metric.ediam (t n w) ^ d ≤
          ENNReal.ofReal (oaiCylinderRatio S w ^ d) * Metric.ediam (oaiAttractor S) ^ d := by
      intro w
      calc Metric.ediam (t n w) ^ d
          ≤ (ENNReal.ofReal (oaiCylinderRatio S w) * Metric.ediam (oaiAttractor S)) ^ d :=
            ENNReal.rpow_le_rpow (hdiam_le n w) hd0
        _ = ENNReal.ofReal (oaiCylinderRatio S w) ^ d * Metric.ediam (oaiAttractor S) ^ d :=
            ENNReal.mul_rpow_of_nonneg _ _ hd0
        _ = ENNReal.ofReal (oaiCylinderRatio S w ^ d) * Metric.ediam (oaiAttractor S) ^ d := by
            rw [← ENNReal.ofReal_rpow_of_pos (oaiCylinderRatio_pos S w)]
    calc ∑ w : Fin n → ι, Metric.ediam (t n w) ^ d
        ≤ ∑ w : Fin n → ι,
            ENNReal.ofReal (oaiCylinderRatio S w ^ d) * Metric.ediam (oaiAttractor S) ^ d :=
          Finset.sum_le_sum fun w _ => hterm_le w
      _ = ENNReal.ofReal (∑ w : Fin n → ι, oaiCylinderRatio S w ^ d) *
            Metric.ediam (oaiAttractor S) ^ d := by
          rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun w _ =>
            Real.rpow_nonneg (oaiCylinderRatio_pos S w).le d)]
      _ = ENNReal.ofReal ((∑ i : ι, |S.ratio i| ^ d) ^ n) * Metric.ediam (oaiAttractor S) ^ d := by
          rw [oaiCylinderRatio_pow_sum_eq]
      _ ≤ ENNReal.ofReal 1 * Metric.ediam (oaiAttractor S) ^ d := by
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          exact pow_le_one₀ (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) d) hsum
      _ = Metric.ediam (oaiAttractor S) ^ d := by simp
  have hlim_le : Filter.liminf (fun n => ∑ w : Fin n → ι, Metric.ediam (t n w) ^ d) atTop ≤
      Metric.ediam (oaiAttractor S) ^ d :=
    Filter.liminf_le_of_frequently_le (Filter.Frequently.of_forall hstep_le)
  have hμ : μH[d] (oaiAttractor S) ≤ Metric.ediam (oaiAttractor S) ^ d :=
    hμ_le_liminf.trans hlim_le
  have hμ_ne_top : μH[d] (oaiAttractor S) ≠ ⊤ := by
    have hpow_ne : Metric.ediam (oaiAttractor S) ^ d ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hd0 hdiam_ne
    exact ne_top_of_le_ne_top hpow_ne hμ
  have hdim_d : dimH (oaiAttractor S) ≤ ENNReal.ofReal d := by
    have hμ_nn : μH[(Real.toNNReal d : ℝ)] (oaiAttractor S) ≠ ⊤ := by
      simpa [Real.coe_toNNReal d hd0] using hμ_ne_top
    exact dimH_le_of_hausdorffMeasure_ne_top hμ_nn
  have hdim_1 : dimH (oaiAttractor S) ≤ 1 :=
    (dimH_mono (Set.subset_univ _)).trans_eq Real.dimH_univ
  exact ⟨hμ, hμ_ne_top, le_min hdim_1 hdim_d⟩

end CodingAndAttractor

end

end CollatzAnalytic.OpenAISelfSimilarCodingAttractorBase

-- APAF Bioinformatics | OpenAISelfSimilarCodingAttractorBase.lean | Approved | 2026-12-16
