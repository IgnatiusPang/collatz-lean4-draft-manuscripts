/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase

/-!
# Single-Step Perron Eigenvector Dominance Base (`Track 56A` Part 1)

Provides a kernel-decidable single-step vector inequality checker `checkPerronDom` (`O(2^10)`
over `VecTree ℕ 10`) certifying `D * (M v)_z ≤ N * v_z` and `vMin ≤ v_z ≤ vMax` for all
`0 ≤ z ≤ W < 1024`, lifting inductively to arbitrary `r`-step subword counts inside any
fixed strip width `W_strip`:

- `checkPerronDom_sound`: binary divide-and-conquer range check (`depth = 10`) yields uniform
  single-step eigenvector dominance `D * perronStepVal v W up dn z ≤ N * v.get z`.
- `perron_validFrom_card_le`: `r`-step induction gives
  `((Finset.univ.filter (validFrom W up dn z r)).card : ℝ) ≤ (vMax / vMin : ℝ) * (N / D : ℝ)^r`.
- `fixedStrip_perron_block_card_bound`: lifts the `r`-step eigenvector cap to `n_blk`
  strip-partitioned blocks `(inFixedStrip (log 2 / log 3) a_base W_strip (n_blk * r))`.
-/

namespace CollatzAnalytic.SingleStepPerronEigenvectorDominanceBase

open scoped BigOperators Classical
open Real
open CollatzAnalytic.SpitzerBallotCore
open CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase

/-! ## 1. `O(2^10)` Structural Eigenvector Dominance Checker -/

/-- One step of the `W`-truncated tube transfer operator evaluated on a `VecTree ℕ 10` vector. -/
def perronStepVal (v : VecTree ℕ 10) (W up dn z : ℕ) : ℕ :=
  (if z + up ≤ W then v.get (z + up) else 0) +
  (if dn ≤ z then v.get (z - dn) else 0)

/-- Pointwise check at state `z`: `vMin ≤ v[z] ≤ vMax` and `D * (M v)_z ≤ N * v[z]`. -/
def checkPerronAt (W up dn D N vMin vMax : ℕ) (v : VecTree ℕ 10) (z : ℕ) : Bool :=
  decide (vMin ≤ v.get z) && decide (v.get z ≤ vMax) &&
    decide (D * perronStepVal v W up dn z ≤ N * v.get z)

/-- Binary divide-and-conquer checker over `[off, off + 2^d)` (recursion depth `d = 10`). -/
def checkPerronRange (W up dn D N vMin vMax : ℕ) (v : VecTree ℕ 10) : ℕ → ℕ → Bool
  | 0, off => if off ≤ W then checkPerronAt W up dn D N vMin vMax v off else true
  | d + 1, off =>
    checkPerronRange W up dn D N vMin vMax v d off &&
    checkPerronRange W up dn D N vMin vMax v d (off + 2 ^ d)

/-- Top-level single-step Perron eigenvector certificate on `VecTree ℕ 10` (`W < 1024`). -/
def checkPerronDom (W up dn D N vMin vMax : ℕ) (v : VecTree ℕ 10) : Bool :=
  decide (W < 1024) && checkPerronRange W up dn D N vMin vMax v 10 0

private lemma checkPerronAt_spec {W up dn D N vMin vMax : ℕ} {v : VecTree ℕ 10} {z : ℕ}
    (h : checkPerronAt W up dn D N vMin vMax v z = true) :
    vMin ≤ v.get z ∧ v.get z ≤ vMax ∧ D * perronStepVal v W up dn z ≤ N * v.get z := by
  unfold checkPerronAt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private lemma checkPerronRange_sound (W up dn D N vMin vMax : ℕ) (v : VecTree ℕ 10) :
    ∀ (d off : ℕ), checkPerronRange W up dn D N vMin vMax v d off = true →
      ∀ j : ℕ, j < 2 ^ d → off + j ≤ W → checkPerronAt W up dn D N vMin vMax v (off + j) = true := by
  intro d
  induction d with
  | zero =>
    intro off h j hj hoff
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    unfold checkPerronRange at h
    have hoff' : off ≤ W := by simpa using hoff
    simp only [hoff', ↓reduceIte] at h
    simpa using h
  | succ d ih =>
    intro off h j hj hoff
    unfold checkPerronRange at h
    simp only [Bool.and_eq_true] at h
    by_cases hlt : j < 2 ^ d
    · exact ih off h.1 j hlt hoff
    · have hsub : j - 2 ^ d < 2 ^ d := by rw [pow_succ, mul_two] at hj; omega
      have hadd : off + 2 ^ d + (j - 2 ^ d) = off + j := by omega
      rw [← hadd]
      exact ih (off + 2 ^ d) h.2 (j - 2 ^ d) hsub (by rw [hadd]; exact hoff)

/-- Soundness of `checkPerronDom`: extracts `W < 1024` and uniform single-step dominance for all
states `0 ≤ z ≤ W`. -/
theorem checkPerronDom_sound {W up dn D N vMin vMax : ℕ} {v : VecTree ℕ 10}
    (h : checkPerronDom W up dn D N vMin vMax v = true) :
    W < 1024 ∧ ∀ z : ℕ, z ≤ W →
      vMin ≤ v.get z ∧ v.get z ≤ vMax ∧ D * perronStepVal v W up dn z ≤ N * v.get z := by
  unfold checkPerronDom at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun z hz => ?_⟩
  have h1024 : z < 2 ^ 10 := by omega
  have hat := checkPerronRange_sound W up dn D N vMin vMax v 10 0 h.2 z h1024 (by simpa using hz)
  simpa using checkPerronAt_spec hat

/-! ## 2. Inductive `r`-Step Cardinality Bound via Perron Dominance -/

/-- Exact 1-step recurrence for the number of `validFrom` strip paths of length `k + 1`. -/
lemma validFrom_card_succ_eq (W up dn z₀ k : ℕ) (hz : z₀ ≤ W) :
    (Finset.univ.filter (validFrom W up dn z₀ (k + 1))).card =
      (if z₀ + up ≤ W then (Finset.univ.filter (validFrom W up dn (z₀ + up) k)).card else 0) +
      (if dn ≤ z₀ then (Finset.univ.filter (validFrom W up dn (z₀ - dn) k)).card else 0) := by
  have hdisj : Disjoint
      ((Finset.univ.filter (validFrom W up dn z₀ (k + 1))).filter (fun u => u 0 = true))
      ((Finset.univ.filter (validFrom W up dn z₀ (k + 1))).filter (fun u => u 0 = false)) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    rw [h1'] at h2'; contradiction
  have hsplit : Finset.univ.filter (validFrom W up dn z₀ (k + 1)) =
      (Finset.univ.filter (validFrom W up dn z₀ (k + 1))).filter (fun u => u 0 = true) ∪
      (Finset.univ.filter (validFrom W up dn z₀ (k + 1))).filter (fun u => u 0 = false) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun hu => by cases hb : u 0 <;> [exact Or.inr ⟨hu, rfl⟩; exact Or.inl ⟨hu, rfl⟩],
      by rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu⟩
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  congr 1
  · by_cases hup : z₀ + up ≤ W
    · simp only [hup, ↓reduceIte]
      refine Finset.card_bij (fun u _ => fun i => u i.succ) ?_ ?_ ?_
      · intro u hu; have huf := Finset.mem_filter.mp hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hv := (validFrom_succ_iff u).mp (Finset.mem_filter.mp huf.1).2
        simp only [huf.2, ↓reduceIte] at hv; exact hv.2.2
      · intro u₁ hu1 u₂ hu2 heq
        ext i; refine Fin.cases ?_ (fun j => congrFun heq j) i
        exact ((Finset.mem_filter.mp hu1).2).trans ((Finset.mem_filter.mp hu2).2).symm
      · intro v hv
        refine ⟨Fin.cases true v, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (validFrom_succ_iff _).mpr ⟨hz, by simpa using ⟨hup, (Finset.mem_filter.mp hv).2⟩⟩⟩,
          by simp⟩), by ext j; simp⟩
    · simp only [hup, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu hu0
      have hv := (validFrom_succ_iff u).mp (Finset.mem_filter.mp hu).2
      simp only [hu0, ↓reduceIte] at hv; exact hup hv.2.1
  · by_cases hdn : dn ≤ z₀
    · simp only [hdn, ↓reduceIte]
      refine Finset.card_bij (fun u _ => fun i => u i.succ) ?_ ?_ ?_
      · intro u hu; have huf := Finset.mem_filter.mp hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hv := (validFrom_succ_iff u).mp (Finset.mem_filter.mp huf.1).2
        simp only [huf.2] at hv; exact hv.2.2
      · intro u₁ hu1 u₂ hu2 heq
        ext i; refine Fin.cases ?_ (fun j => congrFun heq j) i
        exact ((Finset.mem_filter.mp hu1).2).trans ((Finset.mem_filter.mp hu2).2).symm
      · intro v hv
        refine ⟨Fin.cases false v, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (validFrom_succ_iff _).mpr ⟨hz, by simpa using ⟨hdn, (Finset.mem_filter.mp hv).2⟩⟩⟩,
          by simp⟩), by ext j; simp⟩
    · simp only [hdn, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu hu0
      have hv := (validFrom_succ_iff u).mp (Finset.mem_filter.mp hu).2
      simp only [hu0, Bool.false_eq_true, ↓reduceIte] at hv; exact hdn hv.2.1

/-- Inductive `r`-step weighted bound: `vMin * D^r * |validFrom W up dn z r| ≤ v[z] * N^r`. -/
lemma perron_validFrom_weighted_bound {W up dn D N vMin vMax : ℕ} {v : VecTree ℕ 10}
    (hcert : checkPerronDom W up dn D N vMin vMax v = true) :
    ∀ r z : ℕ, z ≤ W →
      vMin * D ^ r * (Finset.univ.filter (validFrom W up dn z r)).card ≤ v.get z * N ^ r := by
  have hspec := (checkPerronDom_sound hcert).2
  intro r
  induction r with
  | zero =>
    intro z hz
    have hcard : (Finset.univ.filter (validFrom W up dn z 0)).card ≤ 1 :=
      (Finset.card_filter_le _ _).trans_eq (by simp)
    have hv := (hspec z hz).1
    calc vMin * D ^ 0 * (Finset.univ.filter (validFrom W up dn z 0)).card
        = vMin * (Finset.univ.filter (validFrom W up dn z 0)).card := by simp
      _ ≤ v.get z * 1 := Nat.mul_le_mul hv hcard
      _ = v.get z * N ^ 0 := by simp
  | succ r ih =>
    intro z hz
    rw [validFrom_card_succ_eq W up dn z r hz, mul_add]
    set s1 : ℕ := if z + up ≤ W then (Finset.univ.filter (validFrom W up dn (z + up) r)).card else 0
    set s2 : ℕ := if dn ≤ z then (Finset.univ.filter (validFrom W up dn (z - dn) r)).card else 0
    have hstep1 : D * (vMin * D ^ r * s1) ≤ D * ((if z + up ≤ W then v.get (z + up) else 0) * N ^ r) := by
      refine Nat.mul_le_mul_left D ?_
      by_cases hup : z + up ≤ W
      · simpa [s1, hup] using ih (z + up) hup
      · simp [s1, hup]
    have hstep2 : D * (vMin * D ^ r * s2) ≤ D * ((if dn ≤ z then v.get (z - dn) else 0) * N ^ r) := by
      refine Nat.mul_le_mul_left D ?_
      by_cases hdn : dn ≤ z
      · simpa [s2, hdn] using ih (z - dn) (by omega)
      · simp [s2, hdn]
    have hdom := (hspec z hz).2.2
    calc vMin * D ^ (r + 1) * s1 + vMin * D ^ (r + 1) * s2
        = D * (vMin * D ^ r * s1) + D * (vMin * D ^ r * s2) := by rw [pow_succ']; ring
      _ ≤ D * ((if z + up ≤ W then v.get (z + up) else 0) * N ^ r) +
          D * ((if dn ≤ z then v.get (z - dn) else 0) * N ^ r) := Nat.add_le_add hstep1 hstep2
      _ = D * perronStepVal v W up dn z * N ^ r := by unfold perronStepVal; ring
      _ ≤ (N * v.get z) * N ^ r := Nat.mul_le_mul_right (N ^ r) hdom
      _ = v.get z * N ^ (r + 1) := by rw [pow_succ']; ring

/-- Real-valued single-block subword cardinality bound via Perron eigenvector dominance:
`|validFrom W up dn z r| ≤ (vMax / vMin) * (N / D)^r` uniformly over all `z ≤ W`. -/
lemma perron_validFrom_card_le {W up dn D N vMin vMax : ℕ} {v : VecTree ℕ 10}
    (hcert : checkPerronDom W up dn D N vMin vMax v = true) (hD : 1 ≤ D) (hvMin : 1 ≤ vMin)
    (r z : ℕ) (hz : z ≤ W) :
    ((Finset.univ.filter (validFrom W up dn z r)).card : ℝ) ≤
      ((vMax : ℝ) / (vMin : ℝ)) * ((N : ℝ) / (D : ℝ)) ^ r := by
  have hwt := perron_validFrom_weighted_bound hcert r z hz
  have hv_le : v.get z ≤ vMax := ((checkPerronDom_sound hcert).2 z hz).2.1
  have hnat : (Finset.univ.filter (validFrom W up dn z r)).card * (vMin * D ^ r) ≤ vMax * N ^ r := by
    calc (Finset.univ.filter (validFrom W up dn z r)).card * (vMin * D ^ r)
        = vMin * D ^ r * (Finset.univ.filter (validFrom W up dn z r)).card := by ring
      _ ≤ v.get z * N ^ r := hwt
      _ ≤ vMax * N ^ r := Nat.mul_le_mul_right (N ^ r) hv_le
  have hr : ((Finset.univ.filter (validFrom W up dn z r)).card : ℝ) * ((vMin : ℝ) * (D : ℝ) ^ r) ≤
      (vMax : ℝ) * (N : ℝ) ^ r := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hnat
  have hvMin_pos : (0 : ℝ) < (vMin : ℝ) := Nat.cast_pos.mpr hvMin
  have hDr_pos : (0 : ℝ) < (D : ℝ) ^ r := pow_pos (Nat.cast_pos.mpr hD) r
  have hden_pos : (0 : ℝ) < (vMin : ℝ) * (D : ℝ) ^ r := mul_pos hvMin_pos hDr_pos
  rw [div_pow, div_mul_div_comm, le_div_iff₀ hden_pos]
  linarith only [hr]

/-! ## 3. Multi-Block Strip-Bucket Chaining (`W < 1024`) -/

private lemma perron_zStart_le_W {W q r m : ℕ} {a_base W_strip α δ : ℝ}
    (hfit : (q : ℝ) * W_strip + (r : ℝ) * |δ| < (W + 1 : ℝ))
    (u₁ : Fin m → Bool)
    (hm_bd : a_base ≤ (finOnesPrefix m u₁ : ℝ) - (m : ℝ) * α ∧
      (finOnesPrefix m u₁ : ℝ) - (m : ℝ) * α ≤ a_base + W_strip) :
    (-⌈(q : ℝ) * (a_base + (m : ℝ) * α - (finOnesPrefix m u₁ : ℝ)) + min 0 ((r : ℝ) * δ)⌉).toNat ≤ W := by
  let L_b : ℝ := (q : ℝ) * (a_base + (m : ℝ) * α - (finOnesPrefix m u₁ : ℝ)) + min 0 ((r : ℝ) * δ)
  have hLb_le0 : L_b ≤ 0 := by
    have h1 : a_base + (m : ℝ) * α - (finOnesPrefix m u₁ : ℝ) ≤ 0 := by linarith only [hm_bd.1]
    have h2 : min 0 ((r : ℝ) * δ) ≤ 0 := min_le_left _ _
    nlinarith only [h1, h2, (Nat.cast_nonneg (α := ℝ) q)]
  have hLb_ge : -((q : ℝ) * W_strip + (r : ℝ) * |δ|) ≤ L_b := by
    have h1 : -W_strip ≤ a_base + (m : ℝ) * α - (finOnesPrefix m u₁ : ℝ) := by linarith only [hm_bd.2]
    have h2 : -((r : ℝ) * |δ|) ≤ min 0 ((r : ℝ) * δ) := by
      have hrδ : -((r : ℝ) * |δ|) ≤ (r : ℝ) * δ := by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le δ) (Nat.cast_nonneg r)
      exact le_min (neg_nonpos.mpr (by positivity)) hrδ
    nlinarith only [h1, h2, (Nat.cast_nonneg (α := ℝ) q)]
  have hLb_gt : -((W : ℝ) + 1) < L_b := by
    linarith only [hLb_ge, hfit]
  have hm0_gt : -((W + 1 : ℕ) : ℤ) < ⌈L_b⌉ :=
    Int.cast_lt (R := ℝ).mp (by push_cast; linarith only [hLb_gt, Int.le_ceil L_b])
  have hz_eq : ((-⌈L_b⌉).toNat : ℤ) = -⌈L_b⌉ :=
    Int.toNat_of_nonneg (Int.neg_nonneg.mpr (Int.ceil_le.mpr (by simpa only [Int.cast_zero] using hLb_le0)))
  dsimp [L_b] at hm0_gt hz_eq
  omega

/-- Generalised Perron-eigenvector multi-block strip subword bound (`W < 1024`):
`|{u ∈ inFixedStrip (log 2 / log 3) a_base W_strip (n_blk * r)}| ≤ ((vMax / vMin) * (N / D)^r)^n_blk`. -/
theorem fixedStrip_perron_block_card_bound {W up dn D N vMin vMax r : ℕ}
    {v : VecTree ℕ 10} (hcert : checkPerronDom W up dn D N vMin vMax v = true)
    (hD : 1 ≤ D) (hvMin : 1 ≤ vMin) (_hr : 1 ≤ r)
    (a_base W_strip : ℝ)
    (hfit : ((up + dn : ℕ) : ℝ) * W_strip +
      (r : ℝ) * |((up + dn : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (dn : ℝ)| < (W + 1 : ℝ)) :
    ∀ n_blk : ℕ,
      ((Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip (n_blk * r))).card : ℝ) ≤
        (((vMax : ℝ) / (vMin : ℝ)) * ((N : ℝ) / (D : ℝ)) ^ r) ^ n_blk := by
  let α : ℝ := Real.log 2 / Real.log 3
  let q : ℕ := up + dn
  let p : ℕ := dn
  let δ : ℝ := (q : ℝ) * α - (p : ℝ)
  let F_perr : ℝ := ((vMax : ℝ) / (vMin : ℝ)) * ((N : ℝ) / (D : ℝ)) ^ r
  have hF_nn : 0 ≤ F_perr := by dsimp [F_perr]; positivity
  intro n_blk
  induction n_blk with
  | zero =>
    rw [zero_mul, pow_zero]
    have hle1 : (Finset.univ.filter (inFixedStrip α a_base W_strip 0)).card ≤ 1 :=
      (Finset.card_filter_le _ _).trans_eq (by simp)
    simpa only [Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr hle1
  | succ n_blk ih =>
    let m := n_blk * r
    have hmr_eq : (n_blk + 1) * r = m + r := by ring
    rw [hmr_eq]
    let split : (Fin (m + r) → Bool) → (Fin m → Bool) × (Fin r → Bool) :=
      fun u => (fun i => u ⟨i.1, by omega⟩, fun i => u ⟨m + i.1, by omega⟩)
    let zStart : (Fin m → Bool) → ℕ := fun u₁ =>
      (-⌈(q : ℝ) * (a_base + (m : ℝ) * α - (finOnesPrefix m u₁ : ℝ)) + min 0 ((r : ℝ) * δ)⌉).toNat
    let S_m := Finset.univ.filter (inFixedStrip α a_base W_strip m)
    let T_all : Finset (Σ _u₁ : Fin m → Bool, Fin r → Bool) :=
      S_m.sigma (fun u₁ => Finset.univ.filter (validFrom W up dn (zStart u₁) r))
    have hinj : Set.InjOn (fun u => (⟨(split u).1, (split u).2⟩ : Σ _ : Fin m → Bool, Fin r → Bool))
        (Finset.univ.filter (inFixedStrip α a_base W_strip (m + r)) : Set _) := by
      intro u _ v _ heq
      have h1 : (split u).1 = (split v).1 := congrArg Sigma.fst heq
      have h2 : (split u).2 = (split v).2 := eq_of_heq (Sigma.ext_iff.mp heq).2
      ext i
      by_cases hi : i.1 < m
      · exact congrFun h1 ⟨i.1, hi⟩
      · simpa [split, show m + (i.1 - m) = i.1 by omega] using congrFun h2 ⟨i.1 - m, by omega⟩
    have hmaps : Set.MapsTo (fun u => (⟨(split u).1, (split u).2⟩ : Σ _ : Fin m → Bool, Fin r → Bool))
        (Finset.univ.filter (inFixedStrip α a_base W_strip (m + r)) : Set _) (T_all : Set _) := by
      intro u hu
      have huf := (Finset.mem_filter.mp hu).2
      refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht => ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩)
      · rw [finOnesPrefix_prefix u ht]; exact huf t (by omega)
      · let u₁ := (split u).1
        let v := (split u).2
        let A₀ := finOnesPrefix m u₁
        let L_b : ℝ := (q : ℝ) * (a_base + (m : ℝ) * α - (A₀ : ℝ)) + min 0 ((r : ℝ) * δ)
        let m₀ : ℤ := ⌈L_b⌉
        have hLb_le_0 : L_b ≤ 0 := by
          have hm_bd := huf m (by omega)
          rw [← finOnesPrefix_prefix u le_rfl] at hm_bd
          have h1 : a_base + (m : ℝ) * α - (A₀ : ℝ) ≤ 0 := by linarith only [hm_bd.1]
          have h2 : min 0 ((r : ℝ) * δ) ≤ 0 := min_le_left _ _
          nlinarith only [h1, h2, (Nat.cast_nonneg (α := ℝ) q)]
        have hm0_le0 : m₀ ≤ 0 :=
          Int.ceil_le.mpr (show L_b ≤ ((0 : ℤ) : ℝ) by simpa only [Int.cast_zero] using hLb_le_0)
        have hz_eq : (zStart u₁ : ℤ) = -m₀ := Int.toNat_of_nonneg (by change 0 ≤ -m₀; omega)
        have hm0_lt_Lb1 : (m₀ : ℝ) < L_b + 1 := Int.ceil_lt_add_one L_b
        have hstep_all : ∀ t ≤ r,
            L_b ≤ (q : ℝ) * (finOnesPrefix t v : ℝ) - (p : ℝ) * (t : ℝ) ∧
            (q : ℝ) * (finOnesPrefix t v : ℝ) - (p : ℝ) * (t : ℝ) < L_b + (W + 1 : ℝ) := by
          intro t ht
          have hmt := huf (m + t) (by omega)
          rw [finOnesPrefix_split u ht] at hmt
          have ht_le_r : (t : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr ht
          have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
          have htd_lo : min 0 ((r : ℝ) * δ) ≤ (t : ℝ) * δ := by
            by_cases hδ : 0 ≤ δ
            · exact (min_le_left _ _).trans (mul_nonneg ht_nn hδ)
            · exact (min_le_right _ _).trans (by nlinarith only [ht_le_r, hδ])
          have htd_hi : (t : ℝ) * δ ≤ min 0 ((r : ℝ) * δ) + (r : ℝ) * |δ| := by
            have h1 : (t : ℝ) * δ ≤ (r : ℝ) * |δ| :=
              (mul_le_mul_of_nonneg_left (le_abs_self δ) ht_nn).trans
                (mul_le_mul_of_nonneg_right ht_le_r (abs_nonneg δ))
            by_cases hδ : 0 ≤ δ
            · rw [min_eq_left (mul_nonneg (Nat.cast_nonneg r) hδ), zero_add]; exact h1
            · rw [min_eq_right (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r) (le_of_not_ge hδ)),
                show (r : ℝ) * |δ| = -((r : ℝ) * δ) by rw [abs_of_neg (lt_of_not_ge hδ)]; ring]
              have hle_zero : (t : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_nn (le_of_not_ge hδ)
              linarith only [hle_zero]
          push_cast at hmt
          have h_diff_le : (finOnesPrefix t v : ℝ) + (A₀ : ℝ) - ((m : ℝ) + (t : ℝ)) * α - a_base - W_strip ≤ 0 := by
            dsimp [A₀, u₁, v, split]; linarith only [hmt.2]
          have h_diff_ge : 0 ≤ (finOnesPrefix t v : ℝ) + (A₀ : ℝ) - ((m : ℝ) + (t : ℝ)) * α - a_base := by
            dsimp [A₀, u₁, v, split]; linarith only [hmt.1]
          have hq_add : (q : ℝ) * ((finOnesPrefix t v : ℝ) + (A₀ : ℝ) - ((m : ℝ) + (t : ℝ)) * α - a_base) -
              (q : ℝ) * W_strip ≤ 0 :=
            calc _ = (q : ℝ) * ((finOnesPrefix t v : ℝ) + (A₀ : ℝ) - ((m : ℝ) + (t : ℝ)) * α - a_base - W_strip) := by ring
              _ ≤ (q : ℝ) * 0 := mul_le_mul_of_nonneg_left h_diff_le (Nat.cast_nonneg q)
              _ = 0 := mul_zero _
          have hq_sub : 0 ≤ (q : ℝ) * ((finOnesPrefix t v : ℝ) + (A₀ : ℝ) - ((m : ℝ) + (t : ℝ)) * α - a_base) :=
            mul_nonneg (Nat.cast_nonneg q) h_diff_ge
          have hid : (q : ℝ) * (finOnesPrefix t v : ℝ) - (p : ℝ) * (t : ℝ) - L_b =
              (q : ℝ) * ((finOnesPrefix t v : ℝ) + (A₀ : ℝ) - ((m : ℝ) + (t : ℝ)) * α - a_base) +
              ((t : ℝ) * δ - min 0 ((r : ℝ) * δ)) := by
            dsimp [L_b, δ]; ring
          have hid1 : L_b ≤ (q : ℝ) * (finOnesPrefix t v : ℝ) - (p : ℝ) * (t : ℝ) := by
            have hsum_nn : 0 ≤ (q : ℝ) * ((finOnesPrefix t v : ℝ) + (A₀ : ℝ) - ((m : ℝ) + (t : ℝ)) * α - a_base) +
                ((t : ℝ) * δ - min 0 ((r : ℝ) * δ)) :=
              add_nonneg hq_sub (sub_nonneg.mpr htd_lo)
            linarith only [hid, hsum_nn]
          have hid2 : (q : ℝ) * (finOnesPrefix t v : ℝ) - (p : ℝ) * (t : ℝ) ≤
              L_b + ((q : ℝ) * W_strip + (r : ℝ) * |δ|) := by
            have hsum_le : (q : ℝ) * ((finOnesPrefix t v : ℝ) + (A₀ : ℝ) - ((m : ℝ) + (t : ℝ)) * α - a_base) +
                ((t : ℝ) * δ - min 0 ((r : ℝ) * δ)) ≤ (q : ℝ) * W_strip + (r : ℝ) * |δ| :=
              add_le_add (by linarith only [hq_add]) (by linarith only [htd_hi])
            linarith only [hid, hsum_le]
          exact ⟨hid1, by
            dsimp [q, p, δ, α] at hid2 hfit ⊢
            push_cast at hid2 hfit ⊢
            linarith only [hid2, hfit]⟩
        have hstepZ : ∀ t ≤ r,
            (0 : ℤ) ≤ (zStart u₁ : ℤ) + (q : ℤ) * (finOnesPrefix t v : ℤ) - (p : ℤ) * (t : ℤ) ∧
            (zStart u₁ : ℤ) + (q : ℤ) * (finOnesPrefix t v : ℤ) - (p : ℤ) * (t : ℤ) ≤ (W : ℤ) := by
          intro t ht
          rcases hstep_all t ht with ⟨hlo, hhi⟩
          have hz_lt : (-m₀ : ℝ) + ((q : ℝ) * (finOnesPrefix t v : ℝ) - (p : ℝ) * (t : ℝ)) < (W + 1 : ℝ) := by
            linarith only [hhi, hm0_le0, Int.le_ceil L_b]
          have hz_ge : -1 < (-m₀ : ℝ) + ((q : ℝ) * (finOnesPrefix t v : ℝ) - (p : ℝ) * (t : ℝ)) := by
            linarith only [hlo, hm0_lt_Lb1]
          have hzZ_lo : (-1 : ℤ) < (zStart u₁ : ℤ) + (q : ℤ) * (finOnesPrefix t v : ℤ) - (p : ℤ) * (t : ℤ) :=
            Int.cast_lt (R := ℝ).mp (by rw [hz_eq]; push_cast; linarith only [hz_ge])
          have hzZ_hi : (zStart u₁ : ℤ) + (q : ℤ) * (finOnesPrefix t v : ℤ) - (p : ℤ) * (t : ℤ) < (W : ℤ) + 1 :=
            Int.cast_lt (R := ℝ).mp (by rw [hz_eq]; push_cast; linarith only [hz_lt])
          exact ⟨by omega, by omega⟩
        change validFrom W up dn (zStart u₁) r v
        refine ⟨?_, fun t ht => ?_⟩
        · have h0 := (hstepZ 0 (Nat.zero_le r)).2
          have hfin0 : finOnesPrefix 0 v = 0 := by simp [finOnesPrefix]
          rw [hfin0] at h0; omega
        · rcases hstepZ t ht with ⟨hloZ, hhiZ⟩
          dsimp [q, p] at hloZ hhiZ
          refine ⟨Int.ofNat_le.mp (by push_cast; linarith only [hloZ]),
            Int.ofNat_le.mp (by push_cast; linarith only [hhiZ])⟩
    have hz_le_W : ∀ u₁ ∈ S_m, zStart u₁ ≤ W := fun u₁ hu₁ =>
      perron_zStart_le_W (by dsimp [q, δ, α]; exact hfit) u₁ ((Finset.mem_filter.mp hu₁).2 m le_rfl)
    have hcard_le_T : (Finset.univ.filter (inFixedStrip α a_base W_strip (m + r))).card ≤ T_all.card :=
      Finset.card_le_card_of_injOn _ hmaps hinj
    have hT_card_r : (T_all.card : ℝ) ≤ (S_m.card : ℝ) * F_perr := by
      rw [Finset.card_sigma, Nat.cast_sum]
      refine (Finset.sum_le_sum fun u₁ hu₁ =>
        perron_validFrom_card_le hcert hD hvMin r (zStart u₁) (hz_le_W u₁ hu₁)).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_r : ((Finset.univ.filter (inFixedStrip α a_base W_strip (m + r))).card : ℝ) ≤
        (S_m.card : ℝ) * F_perr :=
      ((Nat.cast_le (α := ℝ)).mpr hcard_le_T).trans hT_card_r
    exact hcard_r.trans ((mul_le_mul_of_nonneg_right ih hF_nn).trans_eq (pow_succ F_perr n_blk).symm)

end CollatzAnalytic.SingleStepPerronEigenvectorDominanceBase

-- APAF Bioinformatics | SingleStepPerronEigenvectorDominanceBase.lean | Approved | 2026-12-15
