/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.ChernoffDiscretePMF
import CollatzAnalytic.ChernoffExpTail
import CollatzAnalytic.ChernoffBoxIntegral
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
# `CollatzAnalytic.ChernoffTiltedFourier`
-/

namespace CollatzAnalytic

open scoped BigOperators
open MeasureTheory Filter Topology
noncomputable section
open Classical

/-- Covariance quadratic form `∑_{(v,w)} p(v) p(w) (t · (v - w))²`. -/
def covQuad {d : ℕ} (p : (Fin d → ℤ) → ℝ) (t : Fin d → ℝ) : ℝ :=
  ∑' x : (Fin d → ℤ) × (Fin d → ℤ),
    p x.1 * p x.2 * (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ^ 2

theorem covQuad_summable {d : ℕ} {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀) (t : Fin d → ℝ) :
    Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) =>
      p x.1 * p x.2 * (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ^ 2 := by
  let g : (Fin d → ℤ) → ℝ := fun v => C₀ * (intVecL2Norm v ^ 2 + 1) * Real.exp (-c₀ * intVecL2Norm v)
  have hg_sum : Summable g := by
    have h0 := (latticeShell_summable (d := d) htail.1).mul_left C₀
    have h2 := (summable_pow_mul_exp_neg (d := d) htail.1 2).mul_left C₀
    convert h2.add h0 using 1
    ext v; dsimp [g]; ring
  have hg_nn : ∀ v, 0 ≤ g v := fun v => mul_nonneg (mul_nonneg htail.2.1.le (by positivity)) (Real.exp_pos _ |>.le)
  have hprod : Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) =>
      (2 * (d : ℝ) ^ 2 * vecL2Norm t ^ 2) * (g x.1 * g x.2) :=
    (summable_prod_mul_of_nonneg hg_nn hg_nn hg_sum hg_sum).mul_left _
  refine Summable.of_nonneg_of_le (fun x => mul_nonneg (mul_nonneg (hp.nonneg x.1) (hp.nonneg x.2)) (sq_nonneg _))
    (fun x => ?_) hprod
  have hdot : |vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))| ≤
      (d : ℝ) * vecL2Norm t * (intVecL2Norm x.1 + intVecL2Norm x.2) := by
    have hsub : vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)) =
        vecDot t (fun i => (x.1 i : ℝ)) - vecDot t (fun i => (x.2 i : ℝ)) := by
      unfold vecDot; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    calc |vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))|
        ≤ |vecDot t (fun i => (x.1 i : ℝ))| + |vecDot t (fun i => (x.2 i : ℝ))| := by
            rw [hsub]; exact abs_sub _ _
      _ ≤ (d : ℝ) * vecL2Norm t * intVecL2Norm x.1 + (d : ℝ) * vecL2Norm t * intVecL2Norm x.2 :=
            add_le_add (vecDot_abs_le _ _) (vecDot_abs_le _ _)
      _ = (d : ℝ) * vecL2Norm t * (intVecL2Norm x.1 + intVecL2Norm x.2) := by ring
  have hsq : (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ^ 2 ≤
      2 * (d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1) := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hdot 2
    rw [sq_abs] at h1
    have h2 : (intVecL2Norm x.1 + intVecL2Norm x.2) ^ 2 ≤ 2 * (intVecL2Norm x.1 ^ 2 + intVecL2Norm x.2 ^ 2) := by
      nlinarith [sq_nonneg (intVecL2Norm x.1 - intVecL2Norm x.2)]
    have h3 : intVecL2Norm x.1 ^ 2 + intVecL2Norm x.2 ^ 2 ≤
        (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1) := by
      nlinarith [sq_nonneg (intVecL2Norm x.1), sq_nonneg (intVecL2Norm x.2)]
    calc (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ^ 2
        ≤ ((d : ℝ) * vecL2Norm t * (intVecL2Norm x.1 + intVecL2Norm x.2)) ^ 2 := h1
      _ = (d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (intVecL2Norm x.1 + intVecL2Norm x.2) ^ 2 := by ring
      _ ≤ (d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (2 * (intVecL2Norm x.1 ^ 2 + intVecL2Norm x.2 ^ 2)) := by gcongr
      _ ≤ (d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (2 * ((intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1))) := by
          gcongr
      _ = 2 * (d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1) := by ring
  have hp1 : p x.1 ≤ C₀ * Real.exp (-c₀ * intVecL2Norm x.1) := htail.2.2 x.1
  have hp2 : p x.2 ≤ C₀ * Real.exp (-c₀ * intVecL2Norm x.2) := htail.2.2 x.2
  calc p x.1 * p x.2 * (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ^ 2
      ≤ (C₀ * Real.exp (-c₀ * intVecL2Norm x.1)) * (C₀ * Real.exp (-c₀ * intVecL2Norm x.2)) *
          (2 * (d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1)) :=
          mul_le_mul (mul_le_mul hp1 hp2 (hp.nonneg x.2) (mul_nonneg htail.2.1.le (Real.exp_pos _ |>.le)))
            hsq (sq_nonneg _) (mul_nonneg (mul_nonneg htail.2.1.le (Real.exp_pos _ |>.le))
              (mul_nonneg htail.2.1.le (Real.exp_pos _ |>.le)))
    _ = 2 * (d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (g x.1 * g x.2) := by dsimp [g]; ring

theorem covQuad_continuous {d : ℕ} {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀) :
    Continuous (covQuad p) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let R : ℝ := vecL2Norm t₀ + 1
  have hR_nn : 0 ≤ R := add_nonneg (vecL2Norm_nonneg t₀) zero_le_one
  have hR_open : {t : Fin d → ℝ | vecL2Norm t < R} ∈ nhds t₀ := by
    have hcont : Continuous (vecL2Norm : (Fin d → ℝ) → ℝ) := by
      unfold vecL2Norm
      exact Continuous.sqrt (continuous_finSum Finset.univ fun i _ => (continuous_apply i).pow 2)
    exact (isOpen_lt hcont continuous_const).mem_nhds (by dsimp [R]; linarith)
  have hcont_on : Continuous (fun t : {t : Fin d → ℝ // vecL2Norm t ≤ R} => covQuad p t.1) := by
    let g : (Fin d → ℤ) → ℝ := fun v => C₀ * (intVecL2Norm v ^ 2 + 1) * Real.exp (-c₀ * intVecL2Norm v)
    have hg_sum : Summable g := by
      have h0 := (latticeShell_summable (d := d) htail.1).mul_left C₀
      have h2 := (summable_pow_mul_exp_neg (d := d) htail.1 2).mul_left C₀
      convert h2.add h0 using 1; ext v; dsimp [g]; ring
    have hg_nn : ∀ v, 0 ≤ g v := fun v => mul_nonneg (mul_nonneg htail.2.1.le (by positivity)) (Real.exp_pos _ |>.le)
    have hbd_sum : Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) =>
        (2 * (d : ℝ) ^ 2 * R ^ 2) * (g x.1 * g x.2) :=
      (summable_prod_mul_of_nonneg hg_nn hg_nn hg_sum hg_sum).mul_left _
    refine continuous_tsum (fun x => continuous_const.mul
      (((vecDot_continuous_left (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))).comp continuous_subtype_val).pow 2))
      hbd_sum fun x t => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hp.nonneg x.1) (hp.nonneg x.2)) (sq_nonneg _))]
    have hdot : |vecDot t.1 (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))| ≤
        (d : ℝ) * R * (intVecL2Norm x.1 + intVecL2Norm x.2) := by
      have hsub : vecDot t.1 (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)) =
          vecDot t.1 (fun i => (x.1 i : ℝ)) - vecDot t.1 (fun i => (x.2 i : ℝ)) := by
        unfold vecDot; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      calc |vecDot t.1 (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))|
          ≤ |vecDot t.1 (fun i => (x.1 i : ℝ))| + |vecDot t.1 (fun i => (x.2 i : ℝ))| := by
              rw [hsub]; exact abs_sub _ _
        _ ≤ (d : ℝ) * vecL2Norm t.1 * intVecL2Norm x.1 + (d : ℝ) * vecL2Norm t.1 * intVecL2Norm x.2 :=
              add_le_add (vecDot_abs_le _ _) (vecDot_abs_le _ _)
        _ ≤ (d : ℝ) * R * (intVecL2Norm x.1 + intVecL2Norm x.2) := by
              have := t.2
              have hnn : 0 ≤ (d : ℝ) * (intVecL2Norm x.1 + intVecL2Norm x.2) :=
                mul_nonneg (Nat.cast_nonneg _) (add_nonneg (vecL2Norm_nonneg _) (vecL2Norm_nonneg _))
              nlinarith
    have hsq : (vecDot t.1 (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ^ 2 ≤
        2 * (d : ℝ) ^ 2 * R ^ 2 * (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1) := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hdot 2
      rw [sq_abs] at h1
      have h2 : (intVecL2Norm x.1 + intVecL2Norm x.2) ^ 2 ≤ 2 * (intVecL2Norm x.1 ^ 2 + intVecL2Norm x.2 ^ 2) := by
        nlinarith [sq_nonneg (intVecL2Norm x.1 - intVecL2Norm x.2)]
      have h3 : intVecL2Norm x.1 ^ 2 + intVecL2Norm x.2 ^ 2 ≤
          (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1) := by
        nlinarith [sq_nonneg (intVecL2Norm x.1), sq_nonneg (intVecL2Norm x.2)]
      calc (vecDot t.1 (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ^ 2
          ≤ ((d : ℝ) * R * (intVecL2Norm x.1 + intVecL2Norm x.2)) ^ 2 := h1
        _ = (d : ℝ) ^ 2 * R ^ 2 * (intVecL2Norm x.1 + intVecL2Norm x.2) ^ 2 := by ring
        _ ≤ (d : ℝ) ^ 2 * R ^ 2 * (2 * (intVecL2Norm x.1 ^ 2 + intVecL2Norm x.2 ^ 2)) := by gcongr
        _ ≤ (d : ℝ) ^ 2 * R ^ 2 * (2 * ((intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1))) := by
            gcongr
        _ = 2 * (d : ℝ) ^ 2 * R ^ 2 * (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1) := by ring
    calc p x.1 * p x.2 * (vecDot t.1 (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ^ 2
        ≤ (C₀ * Real.exp (-c₀ * intVecL2Norm x.1)) * (C₀ * Real.exp (-c₀ * intVecL2Norm x.2)) *
            (2 * (d : ℝ) ^ 2 * R ^ 2 * (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1)) :=
            mul_le_mul (mul_le_mul (htail.2.2 x.1) (htail.2.2 x.2) (hp.nonneg x.2)
              (mul_nonneg htail.2.1.le (Real.exp_pos _ |>.le)))
              hsq (sq_nonneg _) (mul_nonneg (mul_nonneg htail.2.1.le (Real.exp_pos _ |>.le))
                (mul_nonneg htail.2.1.le (Real.exp_pos _ |>.le)))
      _ = 2 * (d : ℝ) ^ 2 * R ^ 2 * (g x.1 * g x.2) := by dsimp [g]; ring
  exact (continuousOn_iff_continuous_domRestrict.mpr hcont_on).continuousAt
    (Filter.mem_of_superset hR_open fun t (ht : vecL2Norm t < R) => show t ∈ {t : Fin d → ℝ | vecL2Norm t ≤ R} from ht.le)

private theorem tsum_eq_zero_of_nonneg {ι : Type*} {f : ι → ℝ}
    (hnn : ∀ i, 0 ≤ f i) (hsum : Summable f) (h0 : ∑' i, f i = 0) (i : ι) : f i = 0 :=
  le_antisymm (h0 ▸ hsum.le_tsum i fun j _ => hnn j) (hnn i)

theorem covQuad_coercive {d : ℕ} (hd : 1 ≤ d) {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀) (hnd : IsNonDegenerate p) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t : Fin d → ℝ, κ * vecL2Norm t ^ 2 ≤ covQuad p t := by
  -- Show `covQuad p t > 0` for `t ≠ 0` by `IsNonDegenerate p`, then minimize on unit sphere `vecL2Norm t = 1`.
  have hpos_ne : ∀ t : Fin d → ℝ, t ≠ 0 → 0 < covQuad p t := by
    intro t ht0
    have hnn : 0 ≤ covQuad p t :=
      tsum_nonneg fun x => mul_nonneg (mul_nonneg (hp.nonneg x.1) (hp.nonneg x.2)) (sq_nonneg _)
    refine lt_of_le_of_ne hnn fun hzero => ?_
    have hsum := covQuad_summable hp htail t
    have hterm0 : ∀ x : (Fin d → ℤ) × (Fin d → ℤ),
        p x.1 * p x.2 * (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ^ 2 = 0 :=
      tsum_eq_zero_of_nonneg (fun x => mul_nonneg (mul_nonneg (hp.nonneg x.1) (hp.nonneg x.2)) (sq_nonneg _))
        hsum hzero.symm
    have hex_a : ∃ a : Fin d → ℤ, p a ≠ 0 := by
      by_contra hno
      push Not at hno
      have := hp.tsum_eq_one
      simp [hno] at this
    obtain ⟨a, ha⟩ := hex_a
    let H : AddSubgroup (Fin d → ℤ) :=
      { carrier := {u | vecDot t (fun i => (u i : ℝ)) = 0}
        zero_mem' := by simp [vecDot]
        add_mem' := fun {u v} hu hv => by
          change vecDot t (fun i => ((u + v) i : ℝ)) = 0
          rw [Set.mem_setOf_eq] at hu hv
          unfold vecDot at hu hv ⊢
          simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
          linarith only [hu, hv]
        neg_mem' := fun {u} hu => by
          change vecDot t (fun i => ((-u) i : ℝ)) = 0
          rw [Set.mem_setOf_eq] at hu
          unfold vecDot at hu ⊢
          simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
          linarith only [hu] }
    have hne_top : H ≠ ⊤ := by
      have hex_i : ∃ i : Fin d, t i ≠ 0 := by
        by_contra h; apply ht0; ext i; exact not_not.mp fun hi => h ⟨i, hi⟩
      obtain ⟨i₀, hi₀⟩ := hex_i
      intro htop
      have hmem : Pi.single i₀ (1 : ℤ) ∈ H := htop ▸ AddSubgroup.mem_top _
      change vecDot t (fun i => ((Pi.single i₀ (1 : ℤ) : Fin d → ℤ) i : ℝ)) = 0 at hmem
      unfold vecDot at hmem
      rw [Finset.sum_eq_single i₀] at hmem
      · simp at hmem; exact hi₀ hmem
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    apply hnd
    refine ⟨H, a, hne_top, fun v hv => ?_⟩
    have h0 := hterm0 (v, a)
    rcases mul_eq_zero.mp h0 with hmul | hsq
    · exact absurd hmul (mul_ne_zero hv ha)
    · change vecDot t (fun i => ((v - a) i : ℝ)) = 0
      simpa [Pi.sub_apply, Int.cast_sub] using sq_eq_zero_iff.mp hsq
  -- Minimize `covQuad p` on the compact unit sphere `{t | vecL2Norm t = 1}`.
  let S : Set (Fin d → ℝ) := {t : Fin d → ℝ | vecL2Norm t = 1}
  have hbox_sub : S ⊆ Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1 := by
    intro t ht i _
    have h1 := abs_coord_le_vecL2Norm t i
    rw [ht] at h1
    exact abs_le.mp h1
  have hnorm_cont : Continuous (vecL2Norm : (Fin d → ℝ) → ℝ) := by
    unfold vecL2Norm
    exact Continuous.sqrt (continuous_finSum Finset.univ fun i _ => (continuous_apply i).pow 2)
  have hS_closed : IsClosed S := isClosed_eq hnorm_cont continuous_const
  have hS_compact : IsCompact S :=
    IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_Icc) hS_closed hbox_sub
  have hS_ne : S.Nonempty := by
    let e0 : Fin d := ⟨0, hd⟩
    refine ⟨Pi.single e0 (1 : ℝ), ?_⟩
    change vecL2Norm (Pi.single e0 (1 : ℝ)) = 1
    unfold vecL2Norm
    have hsq : ∑ i : Fin d, ((Pi.single e0 (1 : ℝ)) i) ^ 2 = (1 : ℝ) := by
      rw [Finset.sum_eq_single e0]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ e0) h
    rw [hsq, Real.sqrt_one]
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := hS_compact.exists_isMinOn hS_ne (covQuad_continuous hp htail).continuousOn
  have ht₀_ne : t₀ ≠ 0 := by
    intro h0; have : vecL2Norm t₀ = 0 := by simp [h0, vecL2Norm]
    have ht₀_one : vecL2Norm t₀ = 1 := ht₀_mem
    linarith
  refine ⟨covQuad p t₀, hpos_ne t₀ ht₀_ne, fun t => ?_⟩
  rcases eq_or_ne t 0 with rfl | ht_ne
  · simp [vecL2Norm, covQuad, vecDot]
  · have hnt_pos : 0 < vecL2Norm t := by
      by_contra hle
      have h0 : vecL2Norm t = 0 := le_antisymm (le_of_not_gt hle) (vecL2Norm_nonneg t)
      apply ht_ne; ext i
      have := abs_coord_le_vecL2Norm t i
      rw [h0] at this
      exact abs_nonpos_iff.mp this
    let u : Fin d → ℝ := fun i => (vecL2Norm t)⁻¹ * t i
    have hu_mem : u ∈ S := by
      change vecL2Norm u = 1
      rw [vecL2Norm_smul, abs_of_pos (inv_pos.mpr hnt_pos), inv_mul_cancel₀ hnt_pos.ne']
    have hmin_u : covQuad p t₀ ≤ covQuad p u := ht₀_min hu_mem
    have hhom : covQuad p t = vecL2Norm t ^ 2 * covQuad p u := by
      unfold covQuad
      rw [← (covQuad_summable hp htail u).tsum_mul_left]
      refine tsum_congr fun x => ?_
      have hdot_u : vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)) =
          vecL2Norm t * vecDot u (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)) := by
        unfold vecDot u
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by field_simp [hnt_pos.ne']
      rw [hdot_u, mul_pow]; ring
    rw [hhom, mul_comm (covQuad p t₀)]
    exact mul_le_mul_of_nonneg_left hmin_u (sq_nonneg _)

/-- Near `t = 0`, `diffD p t ≥ c_quad * ‖t‖²` (`1 - ‖φ(t)‖² ≥ c_quad * ‖t‖²`). -/
theorem diffD_quad_lower_near {d : ℕ} (hd : 1 ≤ d) {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀) (hnd : IsNonDegenerate p) :
    ∃ δ₁ c_quad : ℝ, 0 < δ₁ ∧ 0 < c_quad ∧
      ∀ t : Fin d → ℝ, vecL2Norm t ≤ δ₁ → c_quad * vecL2Norm t ^ 2 ≤ diffD p t := by
  obtain ⟨κ, hκ, hcov⟩ := covQuad_coercive hd hp htail hnd
  let g : (Fin d → ℤ) → ℝ := fun v => C₀ * (intVecL2Norm v ^ 2 + 1) * Real.exp (-c₀ * intVecL2Norm v)
  have hg_sum : Summable g := by
    have h0 := (latticeShell_summable (d := d) htail.1).mul_left C₀
    have h2 := (summable_pow_mul_exp_neg (d := d) htail.1 2).mul_left C₀
    convert h2.add h0 using 1; ext v; dsimp [g]; ring
  have hg_nn : ∀ v, 0 ≤ g v := fun v => mul_nonneg (mul_nonneg htail.2.1.le (by positivity)) (Real.exp_pos _ |>.le)
  let tailCoef : (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun x => 2 * (d : ℝ) ^ 2 * (g x.1 * g x.2)
  have htail_sum : Summable tailCoef :=
    (summable_prod_mul_of_nonneg hg_nn hg_nn hg_sum hg_sum).mul_left _
  have htail_nn : ∀ x, 0 ≤ tailCoef x := fun x => mul_nonneg (by positivity) (mul_nonneg (hg_nn x.1) (hg_nn x.2))
  -- Pick finite box `S` capturing all but `< κ / 2` of the weighted quadratic tail.
  have hhas := htail_sum.hasSum
  rw [HasSum, Metric.tendsto_nhds] at hhas
  obtain ⟨S, hS⟩ := (hhas (κ / 2) (half_pos hκ)).exists_forall_of_atTop
  have hS_bd : ∑' x : (Fin d → ℤ) × (Fin d → ℤ), tailCoef x - ∑ x ∈ S, tailCoef x ≤ κ / 2 := by
    have hsub := hS S le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (htail_sum.sum_le_tsum S fun _ _ => htail_nn _))] at hsub
    exact hsub.le
  let M : ℕ := 1 + S.sup fun x => Finset.univ.sup fun i => (x.1 i - x.2 i).natAbs
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let δ₁ : ℝ := min 1 (1 / ((max d 1 : ℝ) ^ 2 * (M : ℝ)))
  have hm_pos : (0 : ℝ) < (max d 1 : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right d 1)
  have hδ₁ : 0 < δ₁ := lt_min zero_lt_one (div_pos zero_lt_one (mul_pos (sq_pos_of_pos hm_pos) hM_pos))
  refine ⟨δ₁, κ / 8, hδ₁, div_pos hκ (by norm_num), fun t ht => ?_⟩
  have ht_le : vecL2Norm t ≤ 1 / ((max d 1 : ℝ) ^ 2 * (M : ℝ)) := le_trans ht (min_le_right _ _)
  -- Step 1: On `x ∈ S`, `|t · (x.1 - x.2)| ≤ 1`.
  have hS_small : ∀ x ∈ S, |vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))| ≤ 1 := by
    intro x hx
    have hnorm_diff : intVecL2Norm (x.1 - x.2) ≤ (max d 1 : ℝ) * (M : ℝ) := by
      calc intVecL2Norm (x.1 - x.2)
          ≤ ∑ i : Fin d, |((x.1 - x.2) i : ℝ)| := vecL2Norm_le_sum_abs _
        _ ≤ ∑ _i : Fin d, (M : ℝ) := Finset.sum_le_sum fun i _ => by
              have h1 : (x.1 i - x.2 i).natAbs ≤ Finset.univ.sup fun j => (x.1 j - x.2 j).natAbs :=
                Finset.le_sup (f := fun j => (x.1 j - x.2 j).natAbs) (Finset.mem_univ i)
              have h2 : (x.1 i - x.2 i).natAbs ≤ M :=
                le_trans h1 (le_trans (Finset.le_sup (f := fun y : (Fin d → ℤ) × (Fin d → ℤ) =>
                  Finset.univ.sup fun j => (y.1 j - y.2 j).natAbs) hx) (Nat.le_add_left _ 1))
              rw [← Int.cast_abs, Int.abs_eq_natAbs]
              exact_mod_cast h2
        _ = (d : ℝ) * (M : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (max d 1 : ℝ) * (M : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (le_max_left d 1 : d ≤ max d 1)) hM_pos.le
    have hd_le : (d : ℝ) ≤ (max d 1 : ℝ) := by exact_mod_cast (le_max_left d 1 : d ≤ max d 1)
    have hdot_cast : vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)) =
        vecDot t (fun i => ((x.1 - x.2) i : ℝ)) := by
      unfold vecDot
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, Int.cast_sub]
    calc |vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))|
        = |vecDot t (fun i => ((x.1 - x.2) i : ℝ))| := by rw [hdot_cast]
      _ ≤ (d : ℝ) * vecL2Norm t * intVecL2Norm (x.1 - x.2) := vecDot_abs_le _ _
      _ ≤ (max d 1 : ℝ) * (1 / ((max d 1 : ℝ) ^ 2 * (M : ℝ))) * ((max d 1 : ℝ) * (M : ℝ)) :=
            mul_le_mul (mul_le_mul hd_le ht_le (vecL2Norm_nonneg _) hm_pos.le) hnorm_diff
              (vecL2Norm_nonneg _) (mul_nonneg hm_pos.le (by positivity))
      _ = 1 := by field_simp [hm_pos.ne', hM_pos.ne']
  -- Step 2: Finite sum on `S` captures ≥ `(κ / 2) * ‖t‖²` of `covQuad p t`.
  let covTerm : (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun x =>
    p x.1 * p x.2 * (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ^ 2
  have hcov_sum := covQuad_summable hp htail t
  have htail_compl_sum : Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) => if x ∈ S then 0 else tailCoef x :=
    Summable.of_nonneg_of_le (fun x => by split_ifs <;> [exact le_rfl; exact htail_nn x])
      (fun x => by split_ifs <;> [exact htail_nn x; exact le_rfl]) htail_sum
  have hcov_compl_sum : Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) => if x ∈ S then 0 else covTerm x :=
    Summable.of_nonneg_of_le (fun x => by split_ifs <;> [exact le_rfl; exact mul_nonneg (mul_nonneg (hp.nonneg _) (hp.nonneg _)) (sq_nonneg _)])
      (fun x => by split_ifs <;> [exact mul_nonneg (mul_nonneg (hp.nonneg _) (hp.nonneg _)) (sq_nonneg _); exact le_rfl]) hcov_sum
  have htail_split : ∑' x, tailCoef x = ∑ x ∈ S, tailCoef x + ∑' x, (if x ∈ S then 0 else tailCoef x) := by
    have hsplit : tailCoef = fun x => (if x ∈ S then tailCoef x else 0) + (if x ∈ S then 0 else tailCoef x) := by
      ext x; split_ifs <;> ring
    have hs1 : Summable fun x => if x ∈ S then tailCoef x else 0 :=
      summable_of_ne_finset_zero (s := S) fun x hx => if_neg hx
    calc ∑' x, tailCoef x
        = ∑' x, ((if x ∈ S then tailCoef x else 0) + (if x ∈ S then 0 else tailCoef x)) := by
            conv_lhs => rw [hsplit]
      _ = (∑' x, if x ∈ S then tailCoef x else 0) + ∑' x, (if x ∈ S then 0 else tailCoef x) :=
            hs1.tsum_add htail_compl_sum
      _ = ∑ x ∈ S, tailCoef x + ∑' x, (if x ∈ S then 0 else tailCoef x) := by
            rw [tsum_eq_sum (s := S) (fun x hx => if_neg hx),
              Finset.sum_congr rfl fun x hx => if_pos hx]
  have hcov_split : covQuad p t = ∑ x ∈ S, covTerm x + ∑' x, (if x ∈ S then 0 else covTerm x) := by
    have hsplit : covTerm = fun x => (if x ∈ S then covTerm x else 0) + (if x ∈ S then 0 else covTerm x) := by
      ext x; split_ifs <;> ring
    have hs1 : Summable fun x => if x ∈ S then covTerm x else 0 :=
      summable_of_ne_finset_zero (s := S) fun x hx => if_neg hx
    calc covQuad p t
        = ∑' x, covTerm x := rfl
      _ = ∑' x, ((if x ∈ S then covTerm x else 0) + (if x ∈ S then 0 else covTerm x)) := by
            conv_lhs => rw [hsplit]
      _ = (∑' x, if x ∈ S then covTerm x else 0) + ∑' x, (if x ∈ S then 0 else covTerm x) :=
            hs1.tsum_add hcov_compl_sum
      _ = ∑ x ∈ S, covTerm x + ∑' x, (if x ∈ S then 0 else covTerm x) := by
            rw [tsum_eq_sum (s := S) (fun x hx => if_neg hx),
              Finset.sum_congr rfl fun x hx => if_pos hx]
  have hcov_compl_bd : ∑' x, (if x ∈ S then 0 else covTerm x) ≤ (κ / 2) * vecL2Norm t ^ 2 := by
    have hpt : ∀ x : (Fin d → ℤ) × (Fin d → ℤ),
        (if x ∈ S then 0 else covTerm x) ≤ vecL2Norm t ^ 2 * (if x ∈ S then 0 else tailCoef x) := by
      intro x
      split_ifs with hx
      · simp
      · dsimp [covTerm, tailCoef, g]
        have hdot : |vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))| ≤
            (d : ℝ) * vecL2Norm t * (intVecL2Norm x.1 + intVecL2Norm x.2) := by
          have hsub : vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)) =
              vecDot t (fun i => (x.1 i : ℝ)) - vecDot t (fun i => (x.2 i : ℝ)) := by
            unfold vecDot; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
          calc |vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))|
              ≤ |vecDot t (fun i => (x.1 i : ℝ))| + |vecDot t (fun i => (x.2 i : ℝ))| := by
                  rw [hsub]; exact abs_sub _ _
            _ ≤ (d : ℝ) * vecL2Norm t * intVecL2Norm x.1 + (d : ℝ) * vecL2Norm t * intVecL2Norm x.2 :=
                  add_le_add (vecDot_abs_le _ _) (vecDot_abs_le _ _)
            _ = (d : ℝ) * vecL2Norm t * (intVecL2Norm x.1 + intVecL2Norm x.2) := by ring
        have hsq : (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ^ 2 ≤
            2 * (d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1) := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) hdot 2; rw [sq_abs] at h1
          have h2 : (intVecL2Norm x.1 + intVecL2Norm x.2) ^ 2 ≤ 2 * (intVecL2Norm x.1 ^ 2 + intVecL2Norm x.2 ^ 2) := by
            nlinarith [sq_nonneg (intVecL2Norm x.1 - intVecL2Norm x.2)]
          have h3 : intVecL2Norm x.1 ^ 2 + intVecL2Norm x.2 ^ 2 ≤
              (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1) := by
            nlinarith [sq_nonneg (intVecL2Norm x.1), sq_nonneg (intVecL2Norm x.2)]
          calc (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ^ 2
              ≤ ((d : ℝ) * vecL2Norm t * (intVecL2Norm x.1 + intVecL2Norm x.2)) ^ 2 := h1
            _ = (d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (intVecL2Norm x.1 + intVecL2Norm x.2) ^ 2 := by ring
            _ ≤ (d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (2 * (intVecL2Norm x.1 ^ 2 + intVecL2Norm x.2 ^ 2)) := by gcongr
            _ ≤ (d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (2 * ((intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1))) := by
                gcongr
            _ = 2 * (d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1) := by ring
        calc p x.1 * p x.2 * (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ^ 2
            ≤ (C₀ * Real.exp (-c₀ * intVecL2Norm x.1)) * (C₀ * Real.exp (-c₀ * intVecL2Norm x.2)) *
                (2 * (d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1)) :=
                mul_le_mul (mul_le_mul (htail.2.2 x.1) (htail.2.2 x.2) (hp.nonneg x.2)
                  (mul_nonneg htail.2.1.le (Real.exp_pos _ |>.le)))
                  hsq (sq_nonneg _) (mul_nonneg (mul_nonneg htail.2.1.le (Real.exp_pos _ |>.le))
                    (mul_nonneg htail.2.1.le (Real.exp_pos _ |>.le)))
          _ = vecL2Norm t ^ 2 * (2 * (d : ℝ) ^ 2 *
                ((C₀ * (intVecL2Norm x.1 ^ 2 + 1) * Real.exp (-c₀ * intVecL2Norm x.1)) *
                 (C₀ * (intVecL2Norm x.2 ^ 2 + 1) * Real.exp (-c₀ * intVecL2Norm x.2)))) := by ring
    calc ∑' x, (if x ∈ S then 0 else covTerm x)
        ≤ ∑' x, vecL2Norm t ^ 2 * (if x ∈ S then 0 else tailCoef x) :=
            hcov_compl_sum.tsum_le_tsum hpt (htail_compl_sum.mul_left _)
      _ = vecL2Norm t ^ 2 * ∑' x, (if x ∈ S then 0 else tailCoef x) := htail_compl_sum.tsum_mul_left _
      _ ≤ vecL2Norm t ^ 2 * (κ / 2) := by gcongr; linarith
      _ = (κ / 2) * vecL2Norm t ^ 2 := by ring
  have hS_ge : (κ / 2) * vecL2Norm t ^ 2 ≤ ∑ x ∈ S, covTerm x := by linarith [hcov t]
  -- Step 3: Lower bound `diffD p t` by the finite sum on `S`.
  have hdiff_sum : Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) =>
      p x.1 * p x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) := by
    have hp_sum : Summable p := hp.summable
    have hprod_sum : Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) => 2 * (p x.1 * p x.2) :=
      (summable_prod_mul_of_nonneg hp.nonneg hp.nonneg hp_sum hp_sum).mul_left 2
    refine Summable.of_nonneg_of_le
      (fun x => mul_nonneg (mul_nonneg (hp.nonneg x.1) (hp.nonneg x.2)) (sub_nonneg.mpr (Real.cos_le_one _)))
      (fun x => by
        have hbd : 1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ≤ 2 := by
          linarith [Real.neg_one_le_cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))]
        have := mul_le_mul_of_nonneg_left hbd (mul_nonneg (hp.nonneg x.1) (hp.nonneg x.2))
        linarith)
      hprod_sum
  have hS_le_diff : ∑ x ∈ S, (p x.1 * p x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))))) ≤
      diffD p t :=
    hdiff_sum.sum_le_tsum S fun x _ =>
      mul_nonneg (mul_nonneg (hp.nonneg x.1) (hp.nonneg x.2)) (sub_nonneg.mpr (Real.cos_le_one _))
  have hS_cos_lb : (1 / 4 : ℝ) * ∑ x ∈ S, covTerm x ≤
      ∑ x ∈ S, (p x.1 * p x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have hcos := one_sub_cos_ge_sq_div_four (hS_small x hx)
    have hmul := mul_le_mul_of_nonneg_left hcos (mul_nonneg (hp.nonneg x.1) (hp.nonneg x.2))
    dsimp [covTerm]; linarith
  linarith

/-- Strict `< 1` characteristic bound away from `0` on `[-π, π]^d \ B(0, δ₁)`. -/
theorem char_strict_lt_one_away {d : ℕ} (hd : 1 ≤ d) {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀) (hnd : IsNonDegenerate p)
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ t : Fin d → ℝ, t ∈ boxSet d → δ₁ ≤ vecL2Norm t → ‖tiltedChar p 0 t‖ ≤ 1 - ε₀ := by
  let K : Set (Fin d → ℝ) := {t ∈ boxSet d | δ₁ ≤ vecL2Norm t}
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine ⟨1 / 2, by norm_num, by norm_num, fun t ht hδ => ?_⟩
    have hmem : t ∈ K := ⟨ht, hδ⟩
    rw [hK_empty] at hmem
    exact False.elim hmem
  · have hnorm_cont : Continuous (vecL2Norm : (Fin d → ℝ) → ℝ) := by
      unfold vecL2Norm
      exact Continuous.sqrt (continuous_finSum Finset.univ fun i _ => (continuous_apply i).pow 2)
    have hK_closed : IsClosed K :=
      (isCompact_boxSet d).isClosed.inter (isClosed_le continuous_const hnorm_cont)
    have hK_compact : IsCompact K :=
      IsCompact.of_isClosed_subset (isCompact_boxSet d) hK_closed fun t ht => ht.1
    have hlam0 : vecL2Norm (0 : Fin d → ℝ) ≤ c₀ / (4 * (max d 1 : ℝ)) := by
      simp [vecL2Norm]
      exact div_nonneg htail.1.le (by positivity)
    have hchar_cont : Continuous fun t : Fin d → ℝ => ‖tiltedChar p 0 t‖ :=
      (tiltedChar_continuous_t hp htail hlam0).norm
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := hK_compact.exists_isMaxOn hK_ne hchar_cont.continuousOn
    have hp_sum : Summable p := hp.summable
    have htilted0_eq : ∀ t : Fin d → ℝ, tiltedChar p 0 t =
        ∑' v : Fin d → ℤ, (p v : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ)))) := by
      intro t; unfold tiltedChar; simp [vecDot]
    have hnorm_le_one : ‖tiltedChar p 0 t₀‖ ≤ 1 := by
      have hsq := char_norm_sq_eq hp.nonneg hp_sum t₀
      rw [← htilted0_eq t₀, hp.tsum_eq_one, one_pow] at hsq
      have hdiff_nn : 0 ≤ diffD p t₀ :=
        tsum_nonneg fun x => mul_nonneg (mul_nonneg (hp.nonneg x.1) (hp.nonneg x.2)) (sub_nonneg.mpr (Real.cos_le_one _))
      have hsq_le : ‖tiltedChar p 0 t₀‖ ^ 2 ≤ 1 ^ 2 := by linarith
      nlinarith [norm_nonneg (tiltedChar p 0 t₀)]
    have hlt_one : ‖tiltedChar p 0 t₀‖ < 1 := by
      refine lt_of_le_of_ne hnorm_le_one fun heq1 => ?_
      have hsq := char_norm_sq_eq hp.nonneg hp_sum t₀
      rw [← htilted0_eq t₀, hp.tsum_eq_one, heq1, one_pow] at hsq
      have hdiff0 : diffD p t₀ = 0 := by linarith
      have hdiff_sum : Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) =>
          p x.1 * p x.2 * (1 - Real.cos (vecDot t₀ (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) := by
        have hprod := (summable_prod_mul_of_nonneg hp.nonneg hp.nonneg hp_sum hp_sum).mul_left 2
        refine Summable.of_nonneg_of_le
          (fun x => mul_nonneg (mul_nonneg (hp.nonneg x.1) (hp.nonneg x.2)) (sub_nonneg.mpr (Real.cos_le_one _)))
          (fun x => by
            have := mul_le_mul_of_nonneg_left
              (by linarith [Real.neg_one_le_cos (vecDot t₀ (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))] :
                1 - Real.cos (vecDot t₀ (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ≤ 2)
              (mul_nonneg (hp.nonneg x.1) (hp.nonneg x.2))
            linarith) hprod
      have hterm0 : ∀ x : (Fin d → ℤ) × (Fin d → ℤ),
          p x.1 * p x.2 * (1 - Real.cos (vecDot t₀ (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) = 0 :=
        tsum_eq_zero_of_nonneg
          (fun x => mul_nonneg (mul_nonneg (hp.nonneg x.1) (hp.nonneg x.2)) (sub_nonneg.mpr (Real.cos_le_one _)))
          hdiff_sum hdiff0
      have hex_a : ∃ a : Fin d → ℤ, p a ≠ 0 := by
        by_contra hno; push_neg at hno
        have := hp.tsum_eq_one; simp [hno] at this
      obtain ⟨a, ha⟩ := hex_a
      let H : AddSubgroup (Fin d → ℤ) :=
        { carrier := {u | ∃ k : ℤ, vecDot t₀ (fun i => (u i : ℝ)) = (k : ℝ) * (2 * Real.pi)}
          zero_mem' := ⟨0, by simp [vecDot]⟩
          add_mem' := fun {u v} ⟨ku, hku⟩ ⟨kv, hkv⟩ => ⟨ku + kv, by
            unfold vecDot at hku hkv ⊢
            simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
            push_cast; linarith⟩
          neg_mem' := fun {u} ⟨ku, hku⟩ => ⟨-ku, by
            unfold vecDot at hku ⊢
            simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
            push_cast; linarith⟩ }
      have hnot_top : H ≠ ⊤ := by
        intro htop
        have ht0_zero : t₀ = 0 := by
          ext i
          have hmem : Pi.single i (1 : ℤ) ∈ H := htop ▸ AddSubgroup.mem_top _
          obtain ⟨k, hk⟩ := hmem
          have hdot_single : vecDot t₀ (fun j => ((Pi.single i (1 : ℤ) : Fin d → ℤ) j : ℝ)) = t₀ i := by
            unfold vecDot
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hj; simp [Pi.single_eq_of_ne hj]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          rw [hdot_single] at hk
          have hbox : |t₀ i| ≤ Real.pi := abs_le.mpr (ht₀_mem.1 i (Set.mem_univ i))
          have hk_abs : |(k : ℝ)| * (2 * Real.pi) ≤ Real.pi := by
            rw [← abs_of_pos (mul_pos two_pos Real.pi_pos), ← abs_mul, ← hk]; exact hbox
          have hk_le : |(k : ℝ)| ≤ 1 / 2 := by nlinarith [Real.pi_pos]
          have hk0 : k = 0 := by
            by_contra hk_ne
            have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
            linarith
          simp [hk0] at hk; exact hk
        have hnorm0 : vecL2Norm t₀ = 0 := by simp [ht0_zero, vecL2Norm]
        linarith [ht₀_mem.2]
      apply hnd
      refine ⟨H, a, hnot_top, fun v hv => ?_⟩
      have h0 := hterm0 (v, a)
      rcases mul_eq_zero.mp h0 with hmul | hcos
      · exact absurd hmul (mul_ne_zero hv ha)
      · have hcos1 : Real.cos (vecDot t₀ (fun i => ((v - a) i : ℝ))) = 1 := by
          simpa [Pi.sub_apply, Int.cast_sub] using (sub_eq_zero.mp hcos).symm
        rw [Real.cos_eq_one_iff] at hcos1
        obtain ⟨k, hk⟩ := hcos1
        exact ⟨k, hk.symm⟩
    refine ⟨min (1 / 2) (1 - ‖tiltedChar p 0 t₀‖), lt_min (by norm_num) (sub_pos.mpr hlt_one),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun t ht hδ => ?_⟩
    have hmax : ‖tiltedChar p 0 t‖ ≤ ‖tiltedChar p 0 t₀‖ := ht₀_max ⟨ht, hδ⟩
    linarith [min_le_right (1 / 2 : ℝ) (1 - ‖tiltedChar p 0 t₀‖)]

end
end CollatzAnalytic

/- APAF Bioinformatics | ChernoffTiltedFourier.lean | Approved | 2026-12-07 -/
