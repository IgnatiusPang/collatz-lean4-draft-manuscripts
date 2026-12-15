/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# `CollatzAnalytic.ChernoffDiscretePMF`
-/

namespace CollatzAnalytic

open scoped BigOperators
open MeasureTheory Filter Topology
noncomputable section
open Classical

/-- Tao's Gaussian-type weight `G_n(x)` from Section 2 (`gaussian-def`):
    `exp(-|x|)` when `n = 0`, and `exp(-|x|² / n) + exp(-|x|)` when `n ≥ 1`. -/
def taoG (n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then Real.exp (-|x|) else Real.exp (-(x ^ 2 / (n : ℝ))) + Real.exp (-|x|)

theorem taoG_nonneg (n : ℕ) (x : ℝ) : 0 ≤ taoG n x := by
  unfold taoG
  split_ifs <;> positivity

theorem taoG_mono_abs {n : ℕ} {x y : ℝ} (h : |y| ≤ |x|) : taoG n x ≤ taoG n y := by
  unfold taoG
  split_ifs with hn
  · exact Real.exp_le_exp.mpr (by linarith)
  · have hsq : y ^ 2 ≤ x ^ 2 := by
      have h1 : |y| ^ 2 ≤ |x| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      simpa [sq_abs] using h1
    have hdiv : y ^ 2 / (n : ℝ) ≤ x ^ 2 / (n : ℝ) :=
      div_le_div_of_nonneg_right hsq (Nat.cast_nonneg _)
    exact add_le_add (Real.exp_le_exp.mpr (by linarith)) (Real.exp_le_exp.mpr (by linarith))

/-- Euclidean norm `‖x‖₂` on `Fin d → ℝ`. -/
def vecL2Norm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, (x i) ^ 2)

/-- Integer lattice vector cast to `ℝ^d` and its Euclidean norm. -/
def intVecL2Norm {d : ℕ} (v : Fin d → ℤ) : ℝ :=
  vecL2Norm (fun i => (v i : ℝ))

/-- Standard Euclidean inner product on `Fin d → ℝ`. -/
def vecDot {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, x i * y i

theorem vecL2Norm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ vecL2Norm x :=
  Real.sqrt_nonneg _

theorem vecL2Norm_sq {d : ℕ} (x : Fin d → ℝ) :
    vecL2Norm x ^ 2 = ∑ i : Fin d, (x i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem abs_coord_le_vecL2Norm {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    |x i| ≤ vecL2Norm x := by
  have h1 : (x i) ^ 2 ≤ ∑ j : Fin d, (x j) ^ 2 :=
    Finset.single_le_sum (f := fun j => (x j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hsq : Real.sqrt ((x i) ^ 2) ≤ Real.sqrt (∑ j : Fin d, (x j) ^ 2) :=
    Real.sqrt_le_sqrt h1
  simpa [Real.sqrt_sq_eq_abs, vecL2Norm] using hsq

theorem vecDot_abs_le_sum_abs_mul {d : ℕ} (x y : Fin d → ℝ) :
    |vecDot x y| ≤ ∑ i : Fin d, |x i| * |y i| := by
  unfold vecDot
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]

theorem vecDot_abs_le {d : ℕ} (x y : Fin d → ℝ) :
    |vecDot x y| ≤ (d : ℝ) * vecL2Norm x * vecL2Norm y := by
  calc |vecDot x y|
      ≤ ∑ i : Fin d, |x i| * |y i| := vecDot_abs_le_sum_abs_mul x y
    _ ≤ ∑ _i : Fin d, vecL2Norm x * vecL2Norm y :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul (abs_coord_le_vecL2Norm x i) (abs_coord_le_vecL2Norm y i) (abs_nonneg _)
            (vecL2Norm_nonneg x)
    _ = (d : ℝ) * vecL2Norm x * vecL2Norm y := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Discrete probability mass function on `ℤ^d`. -/
structure IsDiscretePMF (d : ℕ) (p : (Fin d → ℤ) → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ p v
  tsum_eq_one : ∑' v, p v = 1

theorem IsDiscretePMF.summable {d : ℕ} {p : (Fin d → ℤ) → ℝ} (hp : IsDiscretePMF d p) :
    Summable p := by
  by_contra h
  have hz : ∑' v, p v = 0 := tsum_eq_zero_of_not_summable h
  linarith [hp.tsum_eq_one]

theorem continuous_finCons {X : Type*} [TopologicalSpace X] {d : ℕ}
    {a : X → ℝ} {b : X → Fin d → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => (Fin.cons (a x) (b x) : Fin (d + 1) → ℝ)) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases (motive := fun i => Continuous fun x => (Fin.cons (a x) (b x) : Fin (d + 1) → ℝ) i)
    ?_ ?_ i
  · simp_rw [Fin.cons_zero]; exact ha
  · intro j
    simp_rw [Fin.cons_succ]
    exact (continuous_apply j).comp hb

theorem tsum_finSum {α ι M : Type*} [DecidableEq ι]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M] [T2Space M]
    (s : Finset ι) {f : ι → α → M} (hf : ∀ i ∈ s, Summable (f i)) :
    ∑' a : α, ∑ i ∈ s, f i a = ∑ i ∈ s, ∑' a : α, f i a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hsum_j : Summable (f j) := hf j (Finset.mem_insert_self j s)
    have hsum_s : Summable (fun a => ∑ i ∈ s, f i a) :=
      summable_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfn : (fun a : α => ∑ i ∈ insert j s, f i a) = fun a => f j a + ∑ i ∈ s, f i a := by
      ext a; rw [Finset.sum_insert hj]
    rw [hfn, hsum_j.tsum_add hsum_s, Finset.sum_insert hj, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem vecDot_sub {d : ℕ} (x y z : Fin d → ℝ) :
    vecDot x (fun i => y i - z i) = vecDot x y - vecDot x z := by
  unfold vecDot
  simp only [mul_sub, Finset.sum_sub_distrib]

theorem vecDot_smul_right {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    vecDot x (fun i => c * y i) = c * vecDot x y := by
  unfold vecDot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

def dimCeil (d : ℕ) : ℝ := max (d : ℝ) 1

theorem dimCeil_pos (d : ℕ) : 0 < dimCeil d :=
  lt_of_lt_of_le zero_lt_one (le_max_right _ _)

theorem d_le_dimCeil (d : ℕ) : (d : ℝ) ≤ dimCeil d := le_max_left _ _

theorem continuous_finSum {X ι : Type*} [TopologicalSpace X] [DecidableEq ι]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x => ∑ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hcont : ∀ i ∈ s, Continuous (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add (ih hcont)

private def reindexAddEquivG (G : Type*) [AddCommGroup G] : G × G ≃ G × G :=
  { toFun := fun x => (x.1 + x.2, x.1)
    invFun := fun y => (y.2, y.1 - y.2)
    left_inv := fun ⟨u, w⟩ => by ext <;> simp
    right_inv := fun ⟨L, u⟩ => by ext <;> simp }

/-- Exponential tail condition `(pvl)` of Lemma 2.2 (`P(|v| ≥ λ) ≪ exp(-c₀ λ)`). -/
def HasExpTail {d : ℕ} (p : (Fin d → ℤ) → ℝ) (c₀ C₀ : ℝ) : Prop :=
  0 < c₀ ∧ 0 < C₀ ∧ ∀ v : Fin d → ℤ, p v ≤ C₀ * Real.exp (-c₀ * intVecL2Norm v)

/-- Non-degeneracy of `p`: not supported in any coset `a + H` of a proper subgroup `H ≠ ⊤` of `ℤ^d`. -/
def IsNonDegenerate {d : ℕ} (p : (Fin d → ℤ) → ℝ) : Prop :=
  ¬ ∃ (H : AddSubgroup (Fin d → ℤ)) (a : Fin d → ℤ), H ≠ ⊤ ∧ ∀ v : Fin d → ℤ, p v ≠ 0 → v - a ∈ H

/-- Finite-box lattice cardinality bound for `‖v‖_∞ ≤ N`: `|(Icc (-N) N)^d| ≤ (2N+1)^d`. -/
private def latticeCube (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) (N : ℤ)

private theorem mem_latticeCube_iff {d N : ℕ} {v : Fin d → ℤ} :
    v ∈ latticeCube d N ↔ ∀ i : Fin d, |v i| ≤ (N : ℤ) := by
  simp [latticeCube, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

theorem abs_coord_le_intVecL2Norm {d : ℕ} (v : Fin d → ℤ) (i : Fin d) :
    |(v i : ℝ)| ≤ intVecL2Norm v :=
  abs_coord_le_vecL2Norm (fun j => (v j : ℝ)) i

theorem sum_abs_le_intVecL2Norm {d : ℕ} (v : Fin d → ℤ) :
    ∑ i : Fin d, |(v i : ℝ)| ≤ (max d 1 : ℝ) * intVecL2Norm v := by
  calc ∑ i : Fin d, |(v i : ℝ)|
      ≤ ∑ _i : Fin d, intVecL2Norm v := Finset.sum_le_sum fun i _ => abs_coord_le_intVecL2Norm v i
    _ = (d : ℝ) * intVecL2Norm v := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (max d 1 : ℝ) * intVecL2Norm v := by
        gcongr
        · exact Real.sqrt_nonneg _
        · exact_mod_cast le_max_left d 1

theorem vecL2Norm_le_sum_abs {d : ℕ} (x : Fin d → ℝ) :
    vecL2Norm x ≤ ∑ i : Fin d, |x i| := by
  rw [vecL2Norm, Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  have hsq : ∀ s : Finset (Fin d), ∑ i ∈ s, (x i) ^ 2 ≤ (∑ i ∈ s, |x i|) ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
      have ha2 : (x a) ^ 2 = |x a| ^ 2 := (sq_abs (x a)).symm
      have hcross : 0 ≤ 2 * |x a| * ∑ i ∈ s, |x i| :=
        mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
          (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      linarith
  exact hsq Finset.univ

theorem vecL2Norm_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    vecL2Norm (fun i => c * x i) = |c| * vecL2Norm x := by
  unfold vecL2Norm
  have hsum : ∑ i : Fin d, (c * x i) ^ 2 = c ^ 2 * ∑ i : Fin d, (x i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem summable_exp_neg_abs_int {a : ℝ} (ha : 0 < a) :
    Summable fun k : ℤ => Real.exp (-a * |(k : ℝ)|) := by
  let g : ℤ → ℝ := fun k => Real.exp (-a * |(k : ℝ)|)
  let r : ℝ := Real.exp (-a)
  have hr_nn : 0 ≤ r := Real.exp_pos _ |>.le
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine summable_of_sum_le (c := 2 / (1 - r)) (fun k => Real.exp_pos _ |>.le) fun s => ?_
  let N : ℕ := s.sup Int.natAbs
  let T₁ : Finset ℤ := (Finset.range (N + 1)).image Int.ofNat
  let T₂ : Finset ℤ := (Finset.range (N + 1)).image (fun m : ℕ => -(m : ℤ))
  have hs_sub : s ⊆ T₁ ∪ T₂ := by
    intro k hk
    have hle : k.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hk
    have hmem : k.natAbs ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
    rcases Int.natAbs_eq k with hpos | hneg
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.natAbs, hmem, hpos.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k.natAbs, hmem, hneg.symm⟩)
  have hg_img1 : ∑ k ∈ T₁, g k ≤ ∑ m ∈ Finset.range (N + 1), r ^ m := by
    calc ∑ k ∈ T₁, g k
        ≤ ∑ m ∈ Finset.range (N + 1), g (Int.ofNat m) :=
            Finset.sum_image_le_of_nonneg fun m _ => Real.exp_pos _ |>.le
      _ = ∑ m ∈ Finset.range (N + 1), r ^ m := by
            refine Finset.sum_congr rfl fun m _ => ?_
            have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            simp only [g, r, Int.ofNat_eq_natCast, Int.cast_natCast, abs_of_nonneg hm_nn, ← Real.exp_nat_mul]
            congr 1; ring
  have hg_img2 : ∑ k ∈ T₂, g k ≤ ∑ m ∈ Finset.range (N + 1), r ^ m := by
    calc ∑ k ∈ T₂, g k
        ≤ ∑ m ∈ Finset.range (N + 1), g (-(m : ℤ)) :=
            Finset.sum_image_le_of_nonneg fun m _ => Real.exp_pos _ |>.le
      _ = ∑ m ∈ Finset.range (N + 1), r ^ m := by
            refine Finset.sum_congr rfl fun m _ => ?_
            have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            simp only [g, r, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg hm_nn, ← Real.exp_nat_mul]
            congr 1; ring
  have hgeom : ∑ m ∈ Finset.range (N + 1), r ^ m ≤ 1 / (1 - r) := by
    rw [one_div]
    exact sum_le_hasSum (Finset.range (N + 1)) (fun _ _ => pow_nonneg hr_nn _)
      (hasSum_geometric_of_lt_one hr_nn hr_lt)
  calc ∑ k ∈ s, g k
      ≤ ∑ k ∈ T₁ ∪ T₂, g k := Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ => Real.exp_pos _ |>.le
    _ = ∑ k ∈ T₁ ∪ (T₂ \ T₁), g k := by rw [Finset.union_sdiff_self_eq_union]
    _ = ∑ k ∈ T₁, g k + ∑ k ∈ T₂ \ T₁, g k := Finset.sum_union disjoint_sdiff_self_right
    _ ≤ ∑ k ∈ T₁, g k + ∑ k ∈ T₂, g k :=
          add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => Real.exp_pos _ |>.le)
    _ ≤ 2 * ∑ m ∈ Finset.range (N + 1), r ^ m := by linarith
    _ ≤ 2 * (1 / (1 - r)) := by linarith
    _ = 2 / (1 - r) := by ring

theorem latticeShell_summable {d : ℕ} {c : ℝ} (hc : 0 < c) :
    Summable fun v : Fin d → ℤ => Real.exp (-c * intVecL2Norm v) := by
  let a : ℝ := c / (max d 1 : ℝ)
  have ha : 0 < a := div_pos hc (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right d 1))
  let g : ℤ → ℝ := fun k => Real.exp (-a * |(k : ℝ)|)
  have hg_sum : Summable g := summable_exp_neg_abs_int ha
  refine summable_of_sum_le (c := (∑' k : ℤ, g k) ^ d) (fun _ => Real.exp_pos _ |>.le) fun s => ?_
  let N : ℕ := s.sup fun v => Finset.univ.sup fun i => (v i).natAbs
  have hs_sub : s ⊆ latticeCube d N := by
    intro v hv
    rw [mem_latticeCube_iff]
    intro i
    have hi1 : (v i).natAbs ≤ Finset.univ.sup fun j => (v j).natAbs :=
      Finset.le_sup (f := fun j => (v j).natAbs) (Finset.mem_univ i)
    have hi2 : (v i).natAbs ≤ N :=
      le_trans hi1 (Finset.le_sup (f := fun v => Finset.univ.sup fun j => (v j).natAbs) hv)
    have hi3 : |v i| ≤ (N : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hi2
    exact hi3
  have hdom : ∀ v : Fin d → ℤ, Real.exp (-c * intVecL2Norm v) ≤ ∏ i : Fin d, g (v i) := by
    intro v
    have hsum : -c * intVecL2Norm v ≤ -a * ∑ i : Fin d, |(v i : ℝ)| := by
      have hle := sum_abs_le_intVecL2Norm v
      have hm_pos : (0 : ℝ) < (max d 1 : ℝ) := by
        exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right d 1)
      have := mul_le_mul_of_nonneg_left hle (div_nonneg hc.le hm_pos.le)
      have heq : (c / (max d 1 : ℝ)) * ((max d 1 : ℝ) * intVecL2Norm v) = c * intVecL2Norm v := by
        field_simp [hm_pos.ne']
      linarith
    calc Real.exp (-c * intVecL2Norm v)
        ≤ Real.exp (-a * ∑ i : Fin d, |(v i : ℝ)|) := Real.exp_le_exp.mpr hsum
      _ = Real.exp (∑ i : Fin d, (-a * |(v i : ℝ)|)) := by congr 1; rw [Finset.mul_sum]
      _ = ∏ i : Fin d, g (v i) := by rw [Real.exp_sum]
  have hcube : ∑ v ∈ latticeCube d N, ∏ i : Fin d, g (v i) = (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g k) ^ d := by
    unfold latticeCube
    rw [Finset.sum_prod_piFinset]
    simp [Finset.prod_const]
  have h1d : ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g k ≤ ∑' k : ℤ, g k :=
    hg_sum.sum_le_tsum _ fun _ _ => Real.exp_pos _ |>.le
  calc ∑ v ∈ s, Real.exp (-c * intVecL2Norm v)
      ≤ ∑ v ∈ latticeCube d N, Real.exp (-c * intVecL2Norm v) :=
          Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ => Real.exp_pos _ |>.le
    _ ≤ ∑ v ∈ latticeCube d N, ∏ i : Fin d, g (v i) :=
          Finset.sum_le_sum fun v _ => hdom v
    _ = (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g k) ^ d := hcube
    _ ≤ (∑' k : ℤ, g k) ^ d := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.exp_pos _ |>.le) h1d d

theorem summable_pow_mul_exp_neg {d : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Summable fun v : Fin d → ℤ => intVecL2Norm v ^ k * Real.exp (-c * intVecL2Norm v) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using latticeShell_summable hc
  · let δ : ℝ := c / (2 * (k : ℝ))
    have hδ : 0 < δ := div_pos hc (by positivity)
    have hdom : ∀ v : Fin d → ℤ,
        intVecL2Norm v ^ k * Real.exp (-c * intVecL2Norm v) ≤
          (1 / δ) ^ k * Real.exp (-(c / 2) * intVecL2Norm v) := by
      intro v
      have hx : 0 ≤ intVecL2Norm v := vecL2Norm_nonneg _
      have hlin : δ * intVecL2Norm v ≤ Real.exp (δ * intVecL2Norm v) := by
        linarith [Real.add_one_le_exp (δ * intVecL2Norm v)]
      have hpow : (δ * intVecL2Norm v) ^ k ≤ (Real.exp (δ * intVecL2Norm v)) ^ k :=
        pow_le_pow_left₀ (mul_nonneg hδ.le hx) hlin k
      have hpow2 : intVecL2Norm v ^ k ≤ (1 / δ) ^ k * Real.exp ((c / 2) * intVecL2Norm v) := by
        rw [mul_pow, ← Real.exp_nat_mul] at hpow
        have hkeq : (k : ℝ) * (δ * intVecL2Norm v) = (c / 2) * intVecL2Norm v := by
          dsimp [δ]; field_simp
        rw [hkeq] at hpow
        have hδk : 0 < δ ^ k := pow_pos hδ k
        calc intVecL2Norm v ^ k
            = (δ ^ k)⁻¹ * (δ ^ k * intVecL2Norm v ^ k) := by field_simp [hδk.ne']
          _ ≤ (δ ^ k)⁻¹ * Real.exp ((c / 2) * intVecL2Norm v) := by gcongr
          _ = (1 / δ) ^ k * Real.exp ((c / 2) * intVecL2Norm v) := by
              rw [one_div, inv_pow]
      calc intVecL2Norm v ^ k * Real.exp (-c * intVecL2Norm v)
          ≤ ((1 / δ) ^ k * Real.exp ((c / 2) * intVecL2Norm v)) * Real.exp (-c * intVecL2Norm v) := by
              gcongr
        _ = (1 / δ) ^ k * (Real.exp ((c / 2) * intVecL2Norm v + (-c * intVecL2Norm v))) := by
              rw [mul_assoc, ← Real.exp_add]
        _ = (1 / δ) ^ k * Real.exp (-(c / 2) * intVecL2Norm v) := by congr 2; ring
    refine Summable.of_nonneg_of_le (fun v => mul_nonneg (pow_nonneg (vecL2Norm_nonneg _) _) (Real.exp_pos _ |>.le))
      hdom ((latticeShell_summable (c := c / 2) (half_pos hc)).mul_left _)

theorem summable_prod_mul_of_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf_nn : ∀ a, 0 ≤ f a) (hg_nn : ∀ b, 0 ≤ g b)
    (hf : Summable f) (hg : Summable g) :
    Summable fun x : α × β => f x.1 * g x.2 := by
  refine summable_of_sum_le (c := (∑' a, f a) * (∑' b, g b))
    (fun x => mul_nonneg (hf_nn x.1) (hg_nn x.2)) fun s => ?_
  let s₁ : Finset α := s.image Prod.fst
  let s₂ : Finset β := s.image Prod.snd
  have hs : s ⊆ s₁ ×ˢ s₂ := fun x hx =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩
  calc ∑ x ∈ s, f x.1 * g x.2
      ≤ ∑ x ∈ s₁ ×ˢ s₂, f x.1 * g x.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hs fun x _ _ => mul_nonneg (hf_nn x.1) (hg_nn x.2)
    _ = (∑ a ∈ s₁, f a) * (∑ b ∈ s₂, g b) := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ (∑' a, f a) * (∑' b, g b) :=
          mul_le_mul (hf.sum_le_tsum s₁ fun a _ => hf_nn a) (hg.sum_le_tsum s₂ fun b _ => hg_nn b)
            (Finset.sum_nonneg fun b _ => hg_nn b) (tsum_nonneg hf_nn)

/-- Exact `n`-fold discrete convolution of `p` on `ℤ^d`. -/
def pmfConv {d : ℕ} (p : (Fin d → ℤ) → ℝ) : ℕ → (Fin d → ℤ) → ℝ
  | 0, L => if L = 0 then 1 else 0
  | n + 1, L => ∑' u : Fin d → ℤ, p u * pmfConv p n (L - u)

theorem pmfConv_nonneg {d : ℕ} {p : (Fin d → ℤ) → ℝ} (hp : ∀ v, 0 ≤ p v) :
    ∀ n L, 0 ≤ pmfConv p n L
  | 0, L => by dsimp [pmfConv]; split_ifs <;> norm_num
  | n + 1, L => tsum_nonneg fun u => mul_nonneg (hp u) (pmfConv_nonneg hp n (L - u))

theorem pmfConv_le_one {d : ℕ} {p : (Fin d → ℤ) → ℝ} (hp : IsDiscretePMF d p) :
    ∀ n L, pmfConv p n L ≤ 1
  | 0, L => by dsimp [pmfConv]; split_ifs <;> norm_num
  | n + 1, L => by
    dsimp [pmfConv]
    have hle : ∀ u, p u * pmfConv p n (L - u) ≤ p u := fun u =>
      mul_le_of_le_one_right (hp.nonneg u) (pmfConv_le_one hp n (L - u))
    have hsum : Summable p := hp.summable
    have hsum' : Summable fun u => p u * pmfConv p n (L - u) :=
      Summable.of_nonneg_of_le (fun u => mul_nonneg (hp.nonneg u) (pmfConv_nonneg hp.nonneg n (L - u))) hle hsum
    calc ∑' u, p u * pmfConv p n (L - u)
        ≤ ∑' u, p u := hsum'.tsum_le_tsum hle hsum
      _ = 1 := hp.tsum_eq_one

private theorem summable_conv_hasSum_G {G : Type*} [AddCommGroup G]
    (a b : G → ℝ) (ha_nn : ∀ u, 0 ≤ a u) (hb_nn : ∀ w, 0 ≤ b w)
    (ha : Summable a) (hb : Summable b) :
    HasSum (fun L : G => ∑' u : G, a u * b (L - u)) ((∑' u, a u) * (∑' w, b w)) := by
  have hprod_sum : Summable fun x : G × G => a x.1 * b x.2 :=
    summable_prod_mul_of_nonneg ha_nn hb_nn ha hb
  have hfib_sum_eq : ∑' x : G × G, a x.1 * b x.2 = (∑' u, a u) * (∑' w, b w) := by
    have hfib := (hprod_sum.hasSum.prod_fiberwise fun u => (hb.mul_left (a u)).hasSum).tsum_eq
    rw [← hfib]
    have heq : ∀ u, ∑' w, a u * b w = a u * ∑' w, b w := fun u => hb.tsum_mul_left (a u)
    simp_rw [heq]
    exact ha.tsum_mul_right (∑' w, b w)
  have hreidx_sum : Summable fun y : G × G => a y.2 * b (y.1 - y.2) :=
    ((reindexAddEquivG G).symm.summable_iff (f := fun x : G × G => a x.1 * b x.2)).mpr hprod_sum
  have hfiber_sum : ∀ L : G, Summable fun u => a u * b (L - u) := fun L =>
    hreidx_sum.comp_injective (i := fun u : G => (L, u)) fun u₁ u₂ h => by injection h
  have hp_hs : HasSum (fun x : G × G => a x.1 * b x.2) ((∑' u, a u) * (∑' w, b w)) := by
    rw [← hfib_sum_eq]; exact hprod_sum.hasSum
  have hreidx_hasSum : HasSum (fun y : G × G => a y.2 * b (y.1 - y.2))
      ((∑' u, a u) * (∑' w, b w)) :=
    ((reindexAddEquivG G).symm.hasSum_iff (f := fun x : G × G => a x.1 * b x.2)).mpr hp_hs
  exact hreidx_hasSum.prod_fiberwise fun L => (hfiber_sum L).hasSum

private theorem summable_conv_hasSum {d : ℕ} (a b : (Fin d → ℤ) → ℝ)
    (ha_nn : ∀ u, 0 ≤ a u) (hb_nn : ∀ w, 0 ≤ b w)
    (ha : Summable a) (hb : Summable b) :
    HasSum (fun L : Fin d → ℤ => ∑' u : Fin d → ℤ, a u * b (L - u)) ((∑' u, a u) * (∑' w, b w)) :=
  summable_conv_hasSum_G a b ha_nn hb_nn ha hb

private theorem summable_conv_hasSum_C_G {G : Type*} [AddCommGroup G]
    (a b : G → ℂ) (ha_norm : Summable fun u => ‖a u‖) (hb_norm : Summable fun w => ‖b w‖)
    (ha : Summable a) (hb : Summable b) :
    HasSum (fun L : G => ∑' u : G, a u * b (L - u)) ((∑' u, a u) * (∑' w, b w)) := by
  have hprod_real : Summable fun x : G × G => ‖a x.1‖ * ‖b x.2‖ :=
    summable_prod_mul_of_nonneg (f := fun u => ‖a u‖) (g := fun w => ‖b w‖)
      (fun u => norm_nonneg (a u)) (fun w => norm_nonneg (b w)) ha_norm hb_norm
  have hprod_sum : Summable fun x : G × G => a x.1 * b x.2 :=
    Summable.of_norm_bounded hprod_real fun x => by rw [norm_mul]
  have hfib_sum_eq : ∑' x : G × G, a x.1 * b x.2 = (∑' u, a u) * (∑' w, b w) := by
    have hfib := (hprod_sum.hasSum.prod_fiberwise fun u => (hb.mul_left (a u)).hasSum).tsum_eq
    rw [← hfib]
    have heq : ∀ u, ∑' w, a u * b w = a u * ∑' w, b w := fun u => hb.tsum_mul_left (a u)
    simp_rw [heq]
    exact ha.tsum_mul_right (∑' w, b w)
  have hreidx_sum : Summable fun y : G × G => a y.2 * b (y.1 - y.2) :=
    ((reindexAddEquivG G).symm.summable_iff (f := fun x : G × G => a x.1 * b x.2)).mpr hprod_sum
  have hfiber_sum : ∀ L : G, Summable fun u => a u * b (L - u) := fun L =>
    hreidx_sum.comp_injective (i := fun u : G => (L, u)) fun u₁ u₂ h => by injection h
  have hp_hs : HasSum (fun x : G × G => a x.1 * b x.2) ((∑' u, a u) * (∑' w, b w)) := by
    rw [← hfib_sum_eq]; exact hprod_sum.hasSum
  have hreidx_hasSum : HasSum (fun y : G × G => a y.2 * b (y.1 - y.2))
      ((∑' u, a u) * (∑' w, b w)) :=
    ((reindexAddEquivG G).symm.hasSum_iff (f := fun x : G × G => a x.1 * b x.2)).mpr hp_hs
  exact hreidx_hasSum.prod_fiberwise fun L => (hfiber_sum L).hasSum

theorem summable_conv_hasSum_C {d : ℕ} (a b : (Fin d → ℤ) → ℂ)
    (ha_norm : Summable fun u => ‖a u‖) (hb_norm : Summable fun w => ‖b w‖)
    (ha : Summable a) (hb : Summable b) :
    HasSum (fun L : Fin d → ℤ => ∑' u : Fin d → ℤ, a u * b (L - u)) ((∑' u, a u) * (∑' w, b w)) :=
  summable_conv_hasSum_C_G a b ha_norm hb_norm ha hb

private theorem pmfConv_tilted_step {d : ℕ} {p : (Fin d → ℤ) → ℝ} (hp : ∀ v, 0 ≤ p v)
    (lam : Fin d → ℝ)
    (hsum_p : Summable fun v => p v * Real.exp (vecDot lam (fun i => (v i : ℝ))))
    (n : ℕ)
    (ih_sum : Summable fun w => pmfConv p n w * Real.exp (vecDot lam (fun i => (w i : ℝ))))
    (ih_eq : ∑' w, pmfConv p n w * Real.exp (vecDot lam (fun i => (w i : ℝ))) =
      (∑' v, p v * Real.exp (vecDot lam (fun i => (v i : ℝ)))) ^ n) :
    Summable (fun L => pmfConv p (n + 1) L * Real.exp (vecDot lam (fun i => (L i : ℝ)))) ∧
    ∑' L, pmfConv p (n + 1) L * Real.exp (vecDot lam (fun i => (L i : ℝ))) =
      (∑' v, p v * Real.exp (vecDot lam (fun i => (v i : ℝ)))) ^ (n + 1) := by
  let a : (Fin d → ℤ) → ℝ := fun u => p u * Real.exp (vecDot lam (fun i => (u i : ℝ)))
  let b : (Fin d → ℤ) → ℝ := fun w => pmfConv p n w * Real.exp (vecDot lam (fun i => (w i : ℝ)))
  have hL_hasSum := summable_conv_hasSum a b
    (fun u => mul_nonneg (hp u) (Real.exp_pos _ |>.le))
    (fun w => mul_nonneg (pmfConv_nonneg hp n w) (Real.exp_pos _ |>.le))
    hsum_p ih_sum
  have hL_eq : (fun L : Fin d → ℤ => pmfConv p (n + 1) L * Real.exp (vecDot lam (fun i => (L i : ℝ)))) =
      fun L => ∑' u, a u * b (L - u) := by
    ext L
    change (∑' u, p u * pmfConv p n (L - u)) * Real.exp (vecDot lam (fun i => (L i : ℝ))) = _
    rw [← tsum_mul_right]
    refine tsum_congr fun u => ?_
    have hdot : vecDot lam (fun i => (L i : ℝ)) =
        vecDot lam (fun i => (u i : ℝ)) + vecDot lam (fun i => ((L - u) i : ℝ)) := by
      unfold vecDot
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, Int.cast_sub]; ring
    rw [hdot, Real.exp_add]
    dsimp [a, b]; ring
  rw [hL_eq]
  refine ⟨hL_hasSum.summable, ?_⟩
  rw [hL_hasSum.tsum_eq, ih_eq, pow_succ']

theorem pmfConv_tilted_summable_and_tsum {d : ℕ} {p : (Fin d → ℤ) → ℝ} (hp : ∀ v, 0 ≤ p v)
    (lam : Fin d → ℝ)
    (hsum_p : Summable fun v => p v * Real.exp (vecDot lam (fun i => (v i : ℝ)))) :
    ∀ n : ℕ,
      Summable (fun L => pmfConv p n L * Real.exp (vecDot lam (fun i => (L i : ℝ)))) ∧
      ∑' L, pmfConv p n L * Real.exp (vecDot lam (fun i => (L i : ℝ))) =
        (∑' v, p v * Real.exp (vecDot lam (fun i => (v i : ℝ)))) ^ n
  | 0 => by
    have h0 : (fun L : Fin d → ℤ => pmfConv p 0 L * Real.exp (vecDot lam (fun i => (L i : ℝ)))) =
        fun L => if L = 0 then 1 else 0 := by
      ext L
      rcases eq_or_ne L 0 with rfl | hL
      · simp [pmfConv, vecDot]
      · simp [pmfConv, hL]
    rw [h0]
    refine ⟨summable_of_ne_finset_zero (s := {0}) (fun L hL => by
      simp only [Finset.mem_singleton] at hL; simp [hL]), ?_⟩
    simp [tsum_ite_eq]
  | n + 1 => by
    obtain ⟨ih_sum, ih_eq⟩ := pmfConv_tilted_summable_and_tsum hp lam hsum_p n
    exact pmfConv_tilted_step hp lam hsum_p n ih_sum ih_eq

theorem pmfConv_isDiscretePMF {d : ℕ} {p : (Fin d → ℤ) → ℝ} (hp : IsDiscretePMF d p)
    (n : ℕ) : IsDiscretePMF d (pmfConv p n) := by
  have hsum_p : Summable fun v => p v * Real.exp (vecDot (0 : Fin d → ℝ) (fun i => (v i : ℝ))) := by
    have h0 : (fun v : Fin d → ℤ => p v * Real.exp (vecDot (0 : Fin d → ℝ) (fun i => (v i : ℝ)))) = p := by
      ext v; simp [vecDot]
    rw [h0]
    exact hp.summable
  obtain ⟨_, htsum⟩ := pmfConv_tilted_summable_and_tsum hp.nonneg 0 hsum_p n
  refine ⟨pmfConv_nonneg hp.nonneg n, ?_⟩
  simpa [vecDot, hp.tsum_eq_one] using htsum

/-- Mean vector `μ = E[v] ∈ ℝ^d` of `p`. -/
def pmfMean {d : ℕ} (p : (Fin d → ℤ) → ℝ) (i : Fin d) : ℝ :=
  ∑' v : Fin d → ℤ, p v * (v i : ℝ)

theorem pmfMean_summable {d : ℕ} {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀) (i : Fin d) :
    Summable fun v : Fin d → ℤ => p v * (v i : ℝ) := by
  refine Summable.of_norm_bounded (g := fun v => C₀ * (intVecL2Norm v ^ 1 * Real.exp (-c₀ * intVecL2Norm v)))
    ((summable_pow_mul_exp_neg htail.1 1).mul_left C₀) fun v => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp.nonneg v)]
  calc p v * |(v i : ℝ)|
      ≤ (C₀ * Real.exp (-c₀ * intVecL2Norm v)) * intVecL2Norm v :=
        mul_le_mul (htail.2.2 v) (abs_coord_le_intVecL2Norm v i) (abs_nonneg _)
          (mul_nonneg htail.2.1.le (Real.exp_pos _ |>.le))
    _ = C₀ * (intVecL2Norm v ^ 1 * Real.exp (-c₀ * intVecL2Norm v)) := by rw [pow_one]; ring

/-- Real moment generating function `E[exp(λ · v)]`. -/
def realMGF {d : ℕ} (p : (Fin d → ℤ) → ℝ) (lam : Fin d → ℝ) : ℝ :=
  ∑' v : Fin d → ℤ, p v * Real.exp (vecDot lam (fun i => (v i : ℝ)))

theorem tilted_term_summable {d : ℕ} {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀)
    {lam : Fin d → ℝ} (hlam : vecL2Norm lam ≤ c₀ / (4 * (max d 1 : ℝ))) :
    Summable fun v : Fin d → ℤ => p v * Real.exp (vecDot lam (fun i => (v i : ℝ))) := by
  have hm_pos : (0 : ℝ) < (max d 1 : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right d 1)
  have hlam' : vecL2Norm lam ≤ c₀ / (4 * dimCeil d) := by
    have hcm : (max d 1 : ℝ) = dimCeil d := by
      unfold dimCeil; push_cast; rfl
    rwa [← hcm]
  refine Summable.of_nonneg_of_le (fun v => mul_nonneg (hp.nonneg v) (Real.exp_pos _ |>.le))
    (fun v => ?_) ((latticeShell_summable (c := c₀ / 2) (half_pos htail.1)).mul_left C₀)
  have hdot : vecDot lam (fun i => (v i : ℝ)) ≤ (c₀ / 4) * intVecL2Norm v := by
    have hd_le : (d : ℝ) ≤ dimCeil d := d_le_dimCeil d
    calc vecDot lam (fun i => (v i : ℝ))
        ≤ |vecDot lam (fun i => (v i : ℝ))| := le_abs_self _
      _ ≤ (d : ℝ) * vecL2Norm lam * intVecL2Norm v := vecDot_abs_le _ _
      _ ≤ dimCeil d * (c₀ / (4 * dimCeil d)) * intVecL2Norm v := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul hd_le hlam' (vecL2Norm_nonneg _) (dimCeil_pos d).le)
              (vecL2Norm_nonneg _)
      _ = (c₀ / 4) * intVecL2Norm v := by field_simp [(dimCeil_pos d).ne']
  have hexp_le : -(3 * c₀ / 4) * intVecL2Norm v ≤ -(c₀ / 2) * intVecL2Norm v :=
    mul_le_mul_of_nonneg_right (by linarith [htail.1]) (vecL2Norm_nonneg _)
  calc p v * Real.exp (vecDot lam (fun i => (v i : ℝ)))
      ≤ (C₀ * Real.exp (-c₀ * intVecL2Norm v)) * Real.exp ((c₀ / 4) * intVecL2Norm v) :=
          mul_le_mul (htail.2.2 v) (Real.exp_le_exp.mpr hdot) (Real.exp_pos _ |>.le)
            (mul_nonneg htail.2.1.le (Real.exp_pos _ |>.le))
    _ = C₀ * Real.exp (-(3 * c₀ / 4) * intVecL2Norm v) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ C₀ * Real.exp (-(c₀ / 2) * intVecL2Norm v) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) htail.2.1.le

/-- Elementary FTC bound: `|exp z - 1| ≤ |z| * exp |z|`. -/
theorem abs_exp_sub_one_le (z : ℝ) : |Real.exp z - 1| ≤ |z| * Real.exp |z| := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Real.exp (t * z)) (z * Real.exp (s * z)) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ => t * z) z s := by
      simpa using (hasDerivAt_id s).mul_const z
    simpa [mul_comm] using h1.exp
  have hint : IntervalIntegrable (fun s : ℝ => z * Real.exp (s * z)) volume 0 1 :=
    (Continuous.mul continuous_const (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [one_mul, zero_mul, Real.exp_zero] at hftc
  rw [← hftc]
  have hbd : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖z * Real.exp (s * z)‖ ≤ |z| * Real.exp |z| := by
    intro s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg z)
    calc s * z ≤ |s * z| := le_abs_self _
      _ = |s| * |z| := abs_mul s z
      _ = s * |z| := by rw [abs_of_pos hs.1]
      _ ≤ 1 * |z| := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg z)
      _ = |z| := one_mul _
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := |z| * Real.exp |z|) fun s hs => hbd s (by simpa [Set.uIoc_of_le zero_le_one] using hs)

end
end CollatzAnalytic

/- APAF Bioinformatics | ChernoffDiscretePMF.lean | Approved | 2026-12-07 -/
