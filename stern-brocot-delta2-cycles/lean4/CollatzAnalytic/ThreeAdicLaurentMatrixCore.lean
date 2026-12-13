/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ThreeAdicLTEAndAsymmetricZeroGridBase

/-!
# Asymmetric `3`-Adic Laurent Matrix & Multilinear Valuation Lower Bound (`Campaign 50`, Track 50A)

Constructs the asymmetric `[0, L₁] × [0, L₂]` Bugeaud–Laurent interpolation matrices for `p = 3`
and establishes their minor extraction and `3`-adic valuation lower bound:

1. **`laurentRatMatrix3` & `laurentIntMatrix3`:**
   Rational interpolation matrix on `x = i + j * M` and `y = 4^i * (v^2 / u^2)^j`, plus the
   cleared-denominator integer matrix `laurentIntMatrix3` scaled by `u^(2 * L₂ * (R - 1))`.
2. **`exists_nonvanishing_minor_rect3`:**
   Extracts a non-vanishing minor from `gridZeroSetRect_card_le` whenever `L₁ < M` and
   `zeroBoundRect L₁ L₂ (K - 1) (R - 1) < (L₁ + 1) * (L₂ + 1)`.
3. **`laurent3_valuation_lower_bound`:**
   Uses `γ = 4 = 1 + 3 * 1` (`w₀ = 1`), `t = (4^M * u^2) / v^2 ≡ 1 (mod 3^E)`, and
   `det_expand_over_finset` to prove
   `K * (R - 1) * (K * (R - 1) + 1) / 2 ≤ padicValNat 3 (laurentIntMatrix3 ...).det.natAbs`.
-/

namespace CollatzAnalytic.ThreeAdicLaurentMatrixCore

open scoped BigOperators Classical
open Polynomial Matrix
open CollatzAnalytic.PadicTwoLogUnconditional
open CollatzAnalytic.ThreeAdicLTEAndAsymmetricZeroGridBase

/-! ## 1. Rational & Cleared-Denominator Asymmetric Matrices & Non-Vanishing Minor -/

noncomputable def laurentRatMatrix3 (M u v K R : ℕ) (rows : Fin (K * R) → ℕ × ℕ) :
    Matrix (Fin (K * R)) (Fin (K * R)) ℚ :=
  Matrix.of fun idx col =>
    let i := (rows idx).1
    let j := (rows idx).2
    let k := col.val / R
    let r := col.val % R
    (((i + j * M).choose k : ℕ) : ℚ) *
      ((4 : ℚ) ^ i * (((v ^ 2 : ℕ) : ℚ) / ((u ^ 2 : ℕ) : ℚ)) ^ j) ^ r

def laurentIntMatrix3 (M u v L₂ K R : ℕ) (rows : Fin (K * R) → ℕ × ℕ) :
    Matrix (Fin (K * R)) (Fin (K * R)) ℤ :=
  Matrix.of fun idx col =>
    let i := (rows idx).1
    let j := (rows idx).2
    let k := col.val / R
    let r := col.val % R
    (((i + j * M).choose k : ℕ) : ℤ) * (4 : ℤ) ^ (i * r) *
      (((v ^ 2 : ℕ) : ℤ)) ^ (j * r) * (((u ^ 2 : ℕ) : ℤ)) ^ (L₂ * (R - 1) - j * r)

lemma laurentIntMatrix3_map_eq_smul
    (M u v L₂ K R : ℕ) (hu : 1 ≤ u) (hR : 1 ≤ R) (rows : Fin (K * R) → ℕ × ℕ)
    (hrows : ∀ idx, (rows idx).2 ≤ L₂) :
    (laurentIntMatrix3 M u v L₂ K R rows).map (Int.castRingHom ℚ) =
      (((u ^ 2 : ℕ) : ℚ) ^ (L₂ * (R - 1))) • laurentRatMatrix3 M u v K R rows := by
  ext idx col
  set i := (rows idx).1
  set j := (rows idx).2
  set k := col.val / R
  set r := col.val % R
  have hr_le : r ≤ R - 1 := by
    have hlt := Nat.mod_lt col.val (by omega : 0 < R)
    omega
  have hjr_le : j * r ≤ L₂ * (R - 1) := Nat.mul_le_mul (hrows idx) hr_le
  have hu_ne : (u : ℚ) ≠ 0 := by positivity
  have hpow_u : ((u : ℚ) ^ 2) ^ (L₂ * (R - 1)) =
      ((u : ℚ) ^ 2) ^ (j * r) * ((u : ℚ) ^ 2) ^ (L₂ * (R - 1) - j * r) := by
    rw [← pow_add, Nat.add_sub_cancel' hjr_le]
  simp only [Matrix.map_apply, Int.coe_castRingHom, laurentIntMatrix3, Matrix.smul_apply,
    smul_eq_mul, laurentRatMatrix3, Matrix.of_apply]
  push_cast
  have hpu_l : ((u : ℚ) ^ (2 * (L₂ * (R - 1) - j * r))) = ((u : ℚ) ^ 2) ^ (L₂ * (R - 1) - j * r) := by
    rw [pow_mul]
  rw [mul_pow, div_pow, ← pow_mul, ← pow_mul, hpow_u, hpu_l]
  have hp_ne : ((u : ℚ) ^ 2) ^ (j * r) ≠ 0 := pow_ne_zero _ (pow_ne_zero 2 hu_ne)
  have hv_eq : ((v : ℚ) ^ (2 * (j * r))) = (((v : ℚ) ^ 2) ^ j) ^ r := by
    rw [pow_mul (v : ℚ) 2 (j * r), pow_mul ((v : ℚ) ^ 2) j r]
  have hu_eq : (((u : ℚ) ^ 2) ^ j) ^ r = ((u : ℚ) ^ 2) ^ (j * r) := by
    rw [← pow_mul]
  rw [div_pow, hv_eq, hu_eq]
  field_simp [hp_ne]
  dsimp only [i, j, k, r]
  rw [← pow_mul 4 _ _]

lemma laurentIntMatrix3_det_eq
    (M u v L₂ K R : ℕ) (hu : 1 ≤ u) (hR : 1 ≤ R) (rows : Fin (K * R) → ℕ × ℕ)
    (hrows : ∀ idx, (rows idx).2 ≤ L₂) :
    ((laurentIntMatrix3 M u v L₂ K R rows).det : ℚ) =
      ((u ^ (2 * L₂ * (R - 1) * (K * R)) : ℕ) : ℚ) * (laurentRatMatrix3 M u v K R rows).det := by
  have hmap := laurentIntMatrix3_map_eq_smul M u v L₂ K R hu hR rows hrows
  have hdet := congrArg Matrix.det hmap
  rw [show ((laurentIntMatrix3 M u v L₂ K R rows).map (Int.castRingHom ℚ)).det =
      ((laurentIntMatrix3 M u v L₂ K R rows).det : ℚ) from
    ((Int.castRingHom ℚ).map_det (laurentIntMatrix3 M u v L₂ K R rows)).symm,
    Matrix.det_smul, Fintype.card_fin] at hdet
  rw [hdet]
  have hpow : (((u ^ 2 : ℕ) : ℚ) ^ (L₂ * (R - 1))) ^ (K * R) =
      ((u ^ (2 * L₂ * (R - 1) * (K * R)) : ℕ) : ℚ) := by
    push_cast; rw [← pow_mul, ← pow_mul]; congr 1; ring
  rw [hpow]

lemma exists_nonvanishing_minor_rect3
    {M u v L₁ L₂ K R : ℕ} (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) (hcop : Nat.Coprime u v)
    (hu3 : u % 3 ≠ 0) (hv3 : v % 3 ≠ 0) (hn2p : ¬ (∃ a b : ℕ, u = 2 ^ a ∧ v = 2 ^ b))
    (hLM : L₁ < M) (hK : 1 ≤ K) (hR : 2 ≤ R)
    (hgrid_big : zeroBoundRect L₁ L₂ (K - 1) (R - 1) < (L₁ + 1) * (L₂ + 1)) :
    ∃ rows : Fin (K * R) → ℕ × ℕ,
      (∀ idx, (rows idx).1 ≤ L₁ ∧ (rows idx).2 ≤ L₂) ∧
      (laurentRatMatrix3 M u v K R rows).det ≠ 0 ∧
      (laurentIntMatrix3 M u v L₂ K R rows).det ≠ 0 := by
  let Grid := (Finset.range (L₁ + 1)) ×ˢ (Finset.range (L₂ + 1))
  let α := {ij : ℕ × ℕ // ij ∈ Grid}
  let u₁ : ℚ := 4
  let u₂ : ℚ := ((v ^ 2 : ℕ) : ℚ) / ((u ^ 2 : ℕ) : ℚ)
  let colsFn : Fin (K * R) → α → ℚ := fun col ij =>
    let k := col.val / R
    let r := col.val % R
    (((ij.1.1 + ij.1.2 * M).choose k : ℕ) : ℚ) * (u₁ ^ ij.1.1 * u₂ ^ ij.1.2) ^ r
  by_cases hlin : LinearIndependent ℚ colsFn
  · obtain ⟨rows_sub, hrows_det⟩ := linearIndependent_exists_nonvanishing_minor (K * R) colsFn hlin
    let rows : Fin (K * R) → ℕ × ℕ := fun idx => (rows_sub idx).1
    have hrows_bd : ∀ idx, (rows idx).1 ≤ L₁ ∧ (rows idx).2 ≤ L₂ := fun idx => by
      have hmem := Finset.mem_product.mp (rows_sub idx).2
      simp only [Finset.mem_range] at hmem
      exact ⟨Nat.lt_succ_iff.mp hmem.1, Nat.lt_succ_iff.mp hmem.2⟩
    have hmat : (Matrix.of fun idx col => colsFn col (rows_sub idx)) = laurentRatMatrix3 M u v K R rows := by
      ext idx col; rfl
    have hrat_ne : (laurentRatMatrix3 M u v K R rows).det ≠ 0 := by
      rw [← hmat]; exact hrows_det
    have hint_ne : (laurentIntMatrix3 M u v L₂ K R rows).det ≠ 0 := by
      intro hz
      have hdet := laurentIntMatrix3_det_eq M u v L₂ K R hu1 (by omega) rows fun idx => (hrows_bd idx).2
      rw [hz, Int.cast_zero] at hdet
      have hu_ne : ((u ^ (2 * L₂ * (R - 1) * (K * R)) : ℕ) : ℚ) ≠ 0 := by positivity
      exact hrat_ne ((mul_eq_zero.mp hdet.symm).resolve_left hu_ne)
    exact ⟨rows, hrows_bd, hrat_ne, hint_ne⟩
  · exfalso
    rw [Fintype.not_linearIndependent_iff] at hlin
    rcases hlin with ⟨c, hsum, col₀, hc0⟩
    have hR_pos : 0 < R := by omega
    let cKR : ℕ → ℕ → ℚ := fun k r =>
      if h : k < K ∧ r < R then c ⟨k * R + r, by nlinarith⟩ else 0
    let P : BivPoly := ∑ r ∈ Finset.range R,
      C (∑ k ∈ Finset.range K, C (cKR k r) * binomPoly k) * (X : BivPoly) ^ r
    have hP_coeff : ∀ r < R, P.coeff r = ∑ k ∈ Finset.range K, C (cKR k r) * binomPoly k := by
      intro r hr; dsimp only [P]; rw [poly_sum_coeff]; simp only [coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single r]
      · simp
      · intro b _ hbr; simp [hbr.symm]
      · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr hr)
    have hP_ne : P ≠ 0 := by
      let r₀ := col₀.val % R; let k₀ := col₀.val / R
      have hr0 : r₀ < R := Nat.mod_lt col₀.val hR_pos
      have hk0 : k₀ < K := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq col₀.isLt (Nat.mul_comm K R))
      have hcKR0 : cKR k₀ r₀ ≠ 0 := by
        dsimp only [cKR]; split_ifs with hkr
        · have hcol_eq : (⟨k₀ * R + r₀, by nlinarith⟩ : Fin (K * R)) = col₀ := by
            ext; dsimp [k₀, r₀]; rw [mul_comm, Nat.div_add_mod]
          convert hc0 using 1; exact congrArg c hcol_eq
        · exact False.elim (hkr ⟨hk0, hr0⟩)
      let Sk := (Finset.range K).filter fun k => cKR k r₀ ≠ 0
      have hSk_ne : Sk.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk0, hcKR0⟩⟩
      let kmax := Sk.max' hSk_ne
      have hkmax_spec := Finset.mem_filter.mp (Finset.max'_mem Sk hSk_ne)
      have hkmax_max : ∀ k ∈ Sk, k ≤ kmax := fun k hk => Finset.le_max' Sk k hk
      have hcoeff_top : (P.coeff r₀).coeff kmax ≠ 0 := by
        rw [hP_coeff r₀ hr0, poly_sum_coeff]
        have hsum_single : (∑ k ∈ Finset.range K, (C (cKR k r₀) * binomPoly k).coeff kmax) =
            cKR kmax r₀ * (kmax.factorial : ℚ)⁻¹ := by
          rw [Finset.sum_eq_single kmax]
          · rw [coeff_C_mul, binomPoly_coeff_self]
          · intro k hk hkne; rw [coeff_C_mul]
            rcases lt_or_gt_of_ne hkne with hlt | hgt
            · rw [coeff_eq_zero_of_natDegree_lt (by rw [binomPoly_natDegree]; exact hlt), mul_zero]
            · have hk_not : k ∉ Sk := fun hmem => by have := hkmax_max k hmem; omega
              have hck0 : cKR k r₀ = 0 := by by_contra hne; exact hk_not (Finset.mem_filter.mpr ⟨hk, hne⟩)
              rw [hck0, zero_mul]
          · intro hmem; exfalso; exact hmem hkmax_spec.1
        rw [hsum_single]
        exact mul_ne_zero hkmax_spec.2 (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero kmax)))
      intro hP0; apply hcoeff_top; rw [hP0, coeff_zero, coeff_zero]
    have hP_degY : P.natDegree ≤ R - 1 := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun r hr => ?_
      dsimp only [P]; rw [poly_sum_coeff]; refine Finset.sum_eq_zero fun b hb => ?_
      simp only [coeff_C_mul_X_pow]; have hbr : b ≠ r := by have := Finset.mem_range.mp hb; omega
      simp [hbr.symm]
    have hP_degX : degX P ≤ K - 1 := by
      refine Finset.sup_le fun r _ => ?_
      by_cases hr : r < R
      · rw [hP_coeff r hr]; refine le_trans (natDegree_sum_le _ _) (Finset.sup_le fun k hk => ?_)
        refine le_trans natDegree_mul_le ?_; rw [natDegree_C, zero_add, binomPoly_natDegree]
        have := Finset.mem_range.mp hk; omega
      · have h0 : P.coeff r = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h0, natDegree_zero]; exact Nat.zero_le _
    have hvanish : ∀ ij ∈ Grid, evalXY P ((ij.1 + ij.2 * M : ℕ) : ℚ) (u₁ ^ ij.1 * u₂ ^ ij.2) = 0 := by
      intro ij hij
      have hsum_ij := congrFun hsum ⟨ij, hij⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsum_ij
      have hev_P : evalXY P ((ij.1 + ij.2 * M : ℕ) : ℚ) (u₁ ^ ij.1 * u₂ ^ ij.2) =
          ∑ col : Fin (K * R), c col * colsFn col ⟨ij, hij⟩ := by
        have heval_sum : ∀ (s : Finset ℕ) (f : ℕ → BivPoly) (x y : ℚ),
            evalXY (∑ m ∈ s, f m) x y = ∑ m ∈ s, evalXY (f m) x y := by
          intro s f x y; simp only [evalXY, Polynomial.map_sum]
          change (evalRingHom y) (∑ m ∈ s, (f m).map (evalRingHom x)) = _; rw [map_sum]; rfl
        dsimp only [P]; rw [heval_sum]
        have hterm_r : ∀ r ∈ Finset.range R,
            evalXY (C (∑ k ∈ Finset.range K, C (cKR k r) * binomPoly k) * (X : BivPoly) ^ r)
              ((ij.1 + ij.2 * M : ℕ) : ℚ) (u₁ ^ ij.1 * u₂ ^ ij.2) =
            ∑ k ∈ Finset.range K, cKR k r *
              (((ij.1 + ij.2 * M).choose k : ℕ) : ℚ) * (u₁ ^ ij.1 * u₂ ^ ij.2) ^ r := by
          intro r _
          rw [evalXY_mul, evalXY_C, show evalXY ((X : BivPoly) ^ r : BivPoly)
              ((ij.1 + ij.2 * M : ℕ) : ℚ) (u₁ ^ ij.1 * u₂ ^ ij.2) = (u₁ ^ ij.1 * u₂ ^ ij.2) ^ r by simp [evalXY]]
          change (evalRingHom ((ij.1 + ij.2 * M : ℕ) : ℚ))
              (∑ k ∈ Finset.range K, C (cKR k r) * binomPoly k) * _ = _
          rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
          change ((C (cKR k r) * binomPoly k).eval ((ij.1 + ij.2 * M : ℕ) : ℚ)) * _ = _
          rw [eval_mul, eval_C, eval_binomPoly_nat, mul_assoc]
        rw [Finset.sum_congr rfl hterm_r, Finset.sum_comm, ← Fin.sum_univ_eq_sum_range,
          ← Finset.sum_congr rfl fun k _ => Fin.sum_univ_eq_sum_range _ R, ← Finset.sum_product']
        refine Finset.sum_bij (fun (kr : Fin K × Fin R) _ =>
            (⟨kr.1.val * R + kr.2.val, by have := kr.1.isLt; have := kr.2.isLt; nlinarith⟩ : Fin (K * R)))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro ⟨k₁, r₁⟩ _ ⟨k₂, r₂⟩ _ heq
          have hv := congrArg Fin.val heq; dsimp at hv
          have hk_eq : k₁ = k₂ := Fin.ext (by by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt <;> nlinarith [r₁.isLt, r₂.isLt])
          have hr_eq : r₁ = r₂ := Fin.ext (by have h1 : k₁.val = k₂.val := congrArg Fin.val hk_eq; nlinarith [r₁.isLt, r₂.isLt])
          exact Prod.ext hk_eq hr_eq
        · intro col _
          refine ⟨(⟨col.val / R, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq col.isLt (Nat.mul_comm K R))⟩,
            ⟨col.val % R, Nat.mod_lt col.val hR_pos⟩), Finset.mem_univ _, ?_⟩
          ext; dsimp; rw [mul_comm, Nat.div_add_mod]
        · intro ⟨k, r⟩ _
          have hkr : k.val < K ∧ r.val < R := ⟨k.isLt, r.isLt⟩
          have hdiv : (k.val * R + r.val) / R = k.val := by
            rw [add_comm, Nat.mul_comm k.val R, Nat.add_mul_div_left _ _ hR_pos,
              Nat.div_eq_of_lt r.isLt, zero_add]
          have hmod : (k.val * R + r.val) % R = r.val := by
            rw [add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
          dsimp only [cKR, colsFn]; split_ifs; rw [hdiv, hmod]; ring
      rw [hev_P, hsum_ij]
    have hzero_all : (gridZeroSetRect L₁ L₂ M u₁ u₂ P).card = (L₁ + 1) * (L₂ + 1) := by
      have heq_grid : gridZeroSetRect L₁ L₂ M u₁ u₂ P = Grid := by
        ext ij; simp only [gridZeroSetRect, Finset.mem_filter]; exact ⟨fun h => h.1, fun h => ⟨h, hvanish ij h⟩⟩
      rw [heq_grid]; simp [Grid, Finset.card_product]
    have hu1_pos : (0 : ℚ) < u₁ := by norm_num
    have hu2_pos : (0 : ℚ) < u₂ := by dsimp [u₂]; positivity
    have hy_inj : Function.Injective (fun ij : ℕ × ℕ => u₁ ^ ij.1 * u₂ ^ ij.2) :=
      yPt_rat_sq_inj hu1 hv1 hcop hu3 hv3 hn2p
    have hzb := gridZeroSetRect_card_le (L₂ := L₂) hLM hu1_pos hu2_pos hy_inj (degX P + P.natDegree) P hP_ne le_rfl
    have hzb_mono : zeroBoundRect L₁ L₂ (degX P) P.natDegree ≤ zeroBoundRect L₁ L₂ (K - 1) (R - 1) := by
      dsimp only [zeroBoundRect]
      have hsq := Nat.sqrt_le_sqrt (Nat.mul_le_mul (Nat.mul_le_mul_left (8 * (L₁ + 1) * (L₂ + 1)) hP_degX) hP_degY)
      omega
    omega

/-! ## 2. `3`-Adic Multilinear Determinant Valuation Lower Bound (`p = 3`, `γ = 4`) -/

theorem laurent3_valuation_lower_bound
    {q' xi' : ℤ} {M L₂ K R E : ℕ}
    (hu1 : 1 ≤ q'.natAbs) (hv1 : 1 ≤ xi'.natAbs)
    (hu3 : q'.natAbs % 3 ≠ 0) (hv3 : xi'.natAbs % 3 ≠ 0)
    (hv_lt : xi'.natAbs < 2 ^ M) (hK : 1 ≤ K) (hR : 2 ≤ R)
    (hE_eq : E = padicValNat 3 ((2 : ℤ) ^ M * q' + xi').natAbs)
    (hKR_le : K * (R - 1) ≤ E)
    (rows : Fin (K * R) → ℕ × ℕ) (hrows_L2 : ∀ idx, (rows idx).2 ≤ L₂)
    (hdet_rat : (laurentRatMatrix3 M q'.natAbs xi'.natAbs K R rows).det ≠ 0) :
    K * (R - 1) * (K * (R - 1) + 1) / 2 ≤
      padicValNat 3 (laurentIntMatrix3 M q'.natAbs xi'.natAbs L₂ K R rows).det.natAbs := by
  set u := q'.natAbs
  set v := xi'.natAbs
  have hp3 : Nat.Prime 3 := by decide
  have hR_pos : 0 < R := by omega
  let N := K * R
  set M_cnt := K * (R - 1)
  have hu3_nd : ¬ (3 ∣ u) := Nat.dvd_iff_mod_eq_zero.not.mpr hu3
  have hv3_nd : ¬ (3 ∣ v) := Nat.dvd_iff_mod_eq_zero.not.mpr hv3
  have h4_nd : ¬ (3 ∣ (4 : ℕ)) := by decide
  have hu2_nd : ¬ (3 ∣ u ^ 2) := fun hd => hu3_nd (hp3.dvd_of_dvd_pow hd)
  have hv2_nd : ¬ (3 ∣ v ^ 2) := fun hd => hv3_nd (hp3.dvd_of_dvd_pow hd)
  let γ : ℚ := 4
  let w₀ : ℚ := 1
  have hγ_add : γ = 1 + (3 : ℚ) * w₀ := by norm_num [γ, w₀]
  have hγ_int : IsPadicInt 3 γ := isPadicInt_nat hp3 4
  have hw0_int : IsPadicInt 3 w₀ := isPadicInt_one hp3
  let t : ℚ := ((4 ^ M * u ^ 2 : ℕ) : ℚ) / ((v ^ 2 : ℕ) : ℚ)
  have h4Mu_gt : v ^ 2 < 4 ^ M * u ^ 2 := by
    have hvu : v < 2 ^ M * u := lt_of_lt_of_le hv_lt (Nat.le_mul_of_pos_right _ hu1)
    have hsq : v ^ 2 < (2 ^ M * u) ^ 2 := by nlinarith
    have h4eq : 4 ^ M * u ^ 2 = (2 ^ M * u) ^ 2 := by
      rw [show 4 = 2 ^ 2 by norm_num, mul_pow, ← pow_mul, mul_comm 2 M, pow_mul]
    rw [h4eq]; exact hsq
  have ht_int : IsPadicInt 3 t := by
    dsimp [t]
    exact isPadicInt_mul hp3 (isPadicInt_nat hp3 _) (isPadicInt_inv_nat hp3 hv2_nd (by positivity))
  have ht_inv_int : IsPadicInt 3 t⁻¹ := by
    have : t⁻¹ = ((v ^ 2 : ℕ) : ℚ) * (((4 ^ M * u ^ 2 : ℕ) : ℚ))⁻¹ := by
      dsimp [t]; rw [inv_div, div_eq_mul_inv]
    rw [this]
    exact isPadicInt_mul hp3 (isPadicInt_nat hp3 _)
      (isPadicInt_inv_nat hp3 (fun hd => (hp3.dvd_mul.mp hd).elim
        (fun h => h4_nd (hp3.dvd_of_dvd_pow h)) hu2_nd) (by positivity))
  have ht_ne : t ≠ 0 := by dsimp [t]; positivity
  have hE_dvd_diff : 3 ^ E ∣ (4 ^ M * u ^ 2 - v ^ 2) := by
    have hprod_id : ((2 : ℤ) ^ M * q' + xi') * ((2 : ℤ) ^ M * q' - xi') =
        ((4 ^ M * u ^ 2 - v ^ 2 : ℕ) : ℤ) := by
      have hq2 : q' ^ 2 = (u ^ 2 : ℤ) := by rw [← Int.natAbs_sq q']
      have hxi2 : xi' ^ 2 = (v ^ 2 : ℤ) := by rw [← Int.natAbs_sq xi']
      rw [Int.ofNat_sub h4Mu_gt.le]; push_cast
      have h4M : ((4 : ℤ) ^ M) = ((2 : ℤ) ^ M) ^ 2 := by
        rw [← pow_mul, mul_comm M 2, pow_mul, show (2 : ℤ) ^ 2 = 4 by norm_num]
      rw [← hq2, ← hxi2, h4M]; ring
    have hdvd_nat : ((2 : ℤ) ^ M * q' + xi').natAbs ∣ (4 ^ M * u ^ 2 - v ^ 2) := by
      have hz : ((2 : ℤ) ^ M * q' + xi') ∣ ((4 ^ M * u ^ 2 - v ^ 2 : ℕ) : ℤ) :=
        ⟨(2 : ℤ) ^ M * q' - xi', hprod_id.symm⟩
      exact Int.natAbs_dvd_natAbs.mpr hz
    have hsum_ne : ((2 : ℤ) ^ M * q' + xi').natAbs ≠ 0 := by
      intro hz
      have hne := Int.natAbs_eq_zero.mp hz
      have h2m : (2 : ℤ) ^ M ≤ |(2 : ℤ) ^ M * q'| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs (Int.natAbs_ne_zero.mp (by omega)))
      have hxi_abs : |xi'| < (2 : ℤ) ^ M := by rw [Int.abs_eq_natAbs]; exact_mod_cast hv_lt
      have heq : (2 : ℤ) ^ M * q' = -xi' := by linarith
      have habs : |(2 : ℤ) ^ M * q'| = |xi'| := by rw [heq, abs_neg]
      linarith
    have : Fact (Nat.Prime 3) := ⟨hp3⟩
    have h3E : 3 ^ E ∣ ((2 : ℤ) ^ M * q' + xi').natAbs := by
      rw [hE_eq, Nat.padicValNat_def]
      exact (multiplicity_dvd_iff_le hsum_ne).mpr le_rfl
    exact dvd_trans h3E hdvd_nat
  have ht_congr : ∃ w, IsPadicInt 3 w ∧ t - 1 = (3 : ℚ) ^ E * w := by
    obtain ⟨m, hm⟩ := hE_dvd_diff
    have hsubQ : ((4 ^ M * u ^ 2 : ℕ) : ℚ) - ((v ^ 2 : ℕ) : ℚ) = (3 : ℚ) ^ E * (m : ℚ) := by
      have hmZ : ((4 ^ M * u ^ 2 : ℕ) : ℤ) - ((v ^ 2 : ℕ) : ℤ) = (3 : ℤ) ^ E * (m : ℤ) := by
        have hm' := congrArg (Nat.cast (R := ℤ)) hm
        rw [Int.ofNat_sub h4Mu_gt.le] at hm'; simpa using hm'
      exact_mod_cast hmZ
    refine ⟨(m : ℚ) * ((v ^ 2 : ℕ) : ℚ)⁻¹, isPadicInt_mul hp3 (isPadicInt_nat hp3 m)
      (isPadicInt_inv_nat hp3 hv2_nd (by positivity)), ?_⟩
    have hvQ_ne : ((v ^ 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have ht1 : t - 1 = (((4 ^ M * u ^ 2 : ℕ) : ℚ) - ((v ^ 2 : ℕ) : ℚ)) * ((v ^ 2 : ℕ) : ℚ)⁻¹ := by
      dsimp [t]; field_simp [hvQ_ne]
    rw [ht1, hsubQ]; ring
  have hpow_rel : ∀ i j r : ℕ,
      ((4 : ℚ) ^ i * (((v ^ 2 : ℕ) : ℚ) / ((u ^ 2 : ℕ) : ℚ)) ^ j) ^ r =
        γ ^ (r * (i + j * M)) * t ^ (-((r : ℤ) * (j : ℤ))) := by
    intro i j r
    have hbase : (4 : ℚ) ^ i * (((v ^ 2 : ℕ) : ℚ) / ((u ^ 2 : ℕ) : ℚ)) ^ j =
        γ ^ (i + j * M) * t ^ (-(j : ℤ)) := by
      have huQ : ((u ^ 2 : ℕ) : ℚ) ≠ 0 := by positivity
      have hvQ : ((v ^ 2 : ℕ) : ℚ) ≠ 0 := by positivity
      have htneg : t ^ (-(j : ℤ)) = ((v ^ 2 : ℕ) : ℚ) ^ j / ((4 ^ M * u ^ 2 : ℕ) : ℚ) ^ j := by
        rw [_root_.zpow_neg, zpow_natCast]; dsimp [t]; rw [div_pow, inv_div]
      rw [htneg, div_pow]; dsimp [γ]; rw [pow_add, pow_mul 4 j M]; push_cast
      rw [mul_pow, ← pow_mul 4 M j, mul_comm M j, ← pow_mul 4 j M]
      have hp1 : ((4 : ℚ) ^ j) ^ M ≠ 0 := by positivity
      have hp2 : ((u : ℚ) ^ 2) ^ j ≠ 0 := by positivity
      field_simp [hp1, hp2]
    rw [hbase, mul_pow, ← pow_mul, ← zpow_natCast (t ^ _), ← _root_.zpow_mul,
      show -(j : ℤ) * (r : ℤ) = -((r : ℤ) * (j : ℤ)) by ring, mul_comm (i + j * M) r]
  let xRow : Fin N → ℕ := fun idx => (rows idx).1 + (rows idx).2 * M
  let basisVec : ℕ → Fin N → ℚ := fun m idx => ((xRow idx).choose m : ℚ)
  let M_Q : Matrix (Fin N) (Fin N) ℚ := laurentRatMatrix3 M u v K R rows
  let C₀ : Finset (Fin N) := Finset.univ.filter fun col => col.val % R = 0
  let C₁ : Finset (Fin N) := Finset.univ.filter fun col => col.val % R ≠ 0
  have hdisj : Disjoint C₀ C₁ := Finset.disjoint_left.mpr fun col h0 h1 =>
    (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h0).2
  have hC1_card : C₁.card = M_cnt := by
    have hC0_card : C₀.card = K := by
      have hbij : C₀ = Finset.image (fun k : Fin K => ⟨k.val * R, Nat.mul_lt_mul_of_pos_right k.isLt hR_pos⟩) Finset.univ := by
        ext col; simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
        constructor
        · intro hmod
          refine ⟨⟨col.val / R, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact col.isLt)⟩, ?_⟩
          have hdm := Nat.div_add_mod col.val R; rw [hmod, add_zero, mul_comm] at hdm; exact hdm
        · rintro ⟨k, hk⟩; rw [← hk, Nat.mul_mod_left]
      rw [hbij, Finset.card_image_of_injective _ fun k₁ k₂ heq =>
        Fin.ext (Nat.eq_of_mul_eq_mul_right hR_pos (congrArg Fin.val heq))]
      simp
    have hunion : C₀ ∪ C₁ = Finset.univ := by
      ext col; simp only [C₀, C₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hsum_card := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hC0_card] at hsum_card
    have hN_eq : N = K + K * (R - 1) := by
      dsimp [N]; rcases Nat.exists_eq_add_of_le' (by omega : 1 ≤ R) with ⟨R', rfl⟩; simp [Nat.mul_add]; ring
    omega
  have hcol_binom : ∀ k r s : ℕ, ∃ c : ℕ → ℤ, ∀ x : ℕ,
      ((x.choose k * (r * x).choose s : ℕ) : ℚ) =
        ∑ m ∈ Finset.range (k + s + 1), (c m : ℚ) * (x.choose m : ℚ) := fun k r s => by
    obtain ⟨c, hc⟩ := binom_product_basis_expansion k r s
    exact ⟨c, fun x => by have := congrArg (Int.cast (R := ℚ)) (hc x); simpa using this⟩
  let cExp := fun k r s => Classical.choose (hcol_binom k r s)
  have hcExp_spec : ∀ k r s x : ℕ, _ = _ := fun k r s x => Classical.choose_spec (hcol_binom k r s) x
  let remVec : Fin N → Fin N → ℚ := fun col idx =>
    let x := xRow idx; let k := col.val / R; let r := col.val % R; let j := (rows idx).2
    let ξt := Classical.choose (padic_congr_one_zpow hp3 ht_int ht_inv_int ht_ne ht_congr (-((r : ℤ) * (j : ℤ))))
    let rem_binom := ∑ s ∈ Finset.Ico E (r * x + 1), ((r * x).choose s : ℚ) * (3 : ℚ) ^ (s - E) * w₀ ^ s
    ((x.choose k : ℚ) * (rem_binom + γ ^ (r * x) * ξt))
  have hremVec_int : ∀ col idx, IsPadicInt 3 (remVec col idx) := fun col idx => by
    dsimp only [remVec]
    refine isPadicInt_mul hp3 (isPadicInt_nat hp3 _) (isPadicInt_add hp3
      (isPadicInt_sum hp3 _ _ fun s _ => isPadicInt_mul hp3
        (isPadicInt_mul hp3 (isPadicInt_nat hp3 _) (isPadicInt_pow hp3 (isPadicInt_nat hp3 3) _))
        (isPadicInt_pow hp3 hw0_int s))
      (isPadicInt_mul hp3 (isPadicInt_pow hp3 hγ_int _)
        (Classical.choose_spec (padic_congr_one_zpow hp3 ht_int ht_inv_int ht_ne ht_congr
          (-((col.val % R : ℤ) * ((rows idx).2 : ℤ))))).1))
  let sPairs : Fin N → Finset (ℕ × ℕ) := fun col =>
    (Finset.range E).biUnion fun s => (Finset.range (col.val / R + s + 1)).image fun m => (s, m)
  let opt : Fin N → Finset (Option (ℕ × ℕ)) := fun col =>
    if col ∈ C₁ then insert none ((sPairs col).image some) else {none}
  let termCoeff : Fin N → Option (ℕ × ℕ) → ℚ := fun col o =>
    match o with | none => (3 : ℚ) ^ E | some sm => (3 : ℚ) ^ sm.1 * w₀ ^ sm.1 * (cExp (col.val / R) (col.val % R) sm.1 sm.2 : ℚ)
  let termVec : Fin N → Option (ℕ × ℕ) → Fin N → ℚ := fun col o =>
    match o with | none => remVec col | some sm => basisVec sm.2
  have hM_Q_expand : ∀ col ∈ C₁, (fun idx => M_Q idx col) = ∑ o ∈ opt col, termCoeff col o • termVec col o := by
    intro col hcol; ext idx
    simp only [opt, hcol, ↓reduceIte, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some_injective _ h)]
    set x := xRow idx; set k := col.val / R; set r := col.val % R; set j := (rows idx).2
    set ξt := Classical.choose (padic_congr_one_zpow hp3 ht_int ht_inv_int ht_ne ht_congr (-((r : ℤ) * (j : ℤ))))
    have hξ := (Classical.choose_spec (padic_congr_one_zpow hp3 ht_int ht_inv_int ht_ne ht_congr (-((r : ℤ) * (j : ℤ))))).2
    have ht_eq : t ^ (-((r : ℤ) * (j : ℤ))) = 1 + (3 : ℚ) ^ E * ξt := by
      push_cast at hξ; linarith
    have hM_entry : M_Q idx col = ((x.choose k : ℕ) : ℚ) * (γ ^ (r * x) * (1 + (3 : ℚ) ^ E * ξt)) := by
      dsimp only [M_Q, laurentRatMatrix3, Matrix.of_apply]
      rw [hpow_rel (rows idx).1 (rows idx).2 r, ht_eq]
    rw [hM_entry]
    have hγ_binom : γ ^ (r * x) =
        (∑ s ∈ Finset.range E, ((r * x).choose s : ℚ) * ((3 : ℚ) * w₀) ^ s) +
          (3 : ℚ) ^ E * ∑ s ∈ Finset.Ico E (r * x + 1), ((r * x).choose s : ℚ) * (3 : ℚ) ^ (s - E) * w₀ ^ s := by
      rw [hγ_add, add_pow]
      have hbin : (∑ s ∈ Finset.range (r * x + 1), (1 : ℚ) ^ s * ((3 : ℚ) * w₀) ^ (r * x - s) * ((r * x).choose s : ℚ)) =
          ∑ s ∈ Finset.range (r * x + 1), ((r * x).choose s : ℚ) * ((3 : ℚ) * w₀) ^ s := by
        rw [← Finset.sum_range_reflect (fun s => ((r * x).choose s : ℚ) * ((3 : ℚ) * w₀) ^ s) (r * x + 1)]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs_le : s ≤ r * x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [one_pow, one_mul, Nat.add_sub_cancel, Nat.choose_symm hs_le]; ring
      rw [hbin]
      rcases le_or_gt E (r * x + 1) with hE_le_rx | hrx_lt_E
      · rw [← Finset.sum_range_add_sum_Ico (fun s => ((r * x).choose s : ℚ) * ((3 : ℚ) * w₀) ^ s) hE_le_rx, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun s hs => ?_
        have hEs : E ≤ s := (Finset.mem_Ico.mp hs).1
        rw [mul_pow, show (3 : ℚ) ^ s = (3 : ℚ) ^ E * (3 : ℚ) ^ (s - E) by rw [← pow_add, Nat.add_sub_cancel' hEs]]; ring
      · rw [Finset.Ico_eq_empty_of_le hrx_lt_E.le, Finset.sum_empty, mul_zero, add_zero]
        refine Finset.sum_subset (Finset.range_mono (by omega : r * x + 1 ≤ E)) fun s _ hsn => ?_
        rw [Finset.mem_range] at hsn
        rw [Nat.choose_eq_zero_of_lt (by omega : r * x < s), Nat.cast_zero, zero_mul]
    have hfirst_sum : ((x.choose k : ℚ) * ∑ s ∈ Finset.range E, ((r * x).choose s : ℚ) * ((3 : ℚ) * w₀) ^ s) =
        ∑ sm ∈ sPairs col, termCoeff col (some sm) * termVec col (some sm) idx := by
      rw [Finset.mul_sum]; dsimp only [sPairs]
      rw [Finset.sum_biUnion fun s₁ _ s₂ _ hne => Finset.disjoint_left.mpr fun ⟨_, _⟩ ha hb => by
        simp only [Finset.mem_image, Prod.mk.injEq] at ha hb
        rcases ha with ⟨_, _, h1, _⟩; rcases hb with ⟨_, _, h2, _⟩; exact hne (h1.trans h2.symm)]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_image (fun m₁ _ m₂ _ h => (Prod.mk.inj h).2)]
      calc (x.choose k : ℚ) * (((r * x).choose s : ℚ) * ((3 : ℚ) * w₀) ^ s)
          = ((x.choose k * (r * x).choose s : ℕ) : ℚ) * ((3 : ℚ) * w₀) ^ s := by push_cast; ring
        _ = (∑ m ∈ Finset.range (k + s + 1), (cExp k r s m : ℚ) * (x.choose m : ℚ)) * ((3 : ℚ) * w₀) ^ s := by rw [hcExp_spec]
        _ = ∑ m ∈ Finset.range (k + s + 1), (3 : ℚ) ^ s * w₀ ^ s * (cExp k r s m : ℚ) * (basisVec m idx) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => ?_
            rw [mul_pow]; dsimp [basisVec, xRow]; ring
    have hpart1 : (x.choose k : ℚ) * γ ^ (r * x) =
        ((x.choose k : ℚ) * ∑ s ∈ Finset.range E, ((r * x).choose s : ℚ) * ((3 : ℚ) * w₀) ^ s) +
          (3 : ℚ) ^ E * ((x.choose k : ℚ) * ∑ s ∈ Finset.Ico E (r * x + 1), ((r * x).choose s : ℚ) * (3 : ℚ) ^ (s - E) * w₀ ^ s) := by
      conv_lhs => rw [hγ_binom]
      ring
    calc (x.choose k : ℚ) * (γ ^ (r * x) * (1 + (3 : ℚ) ^ E * ξt))
        = (x.choose k : ℚ) * γ ^ (r * x) + (3 : ℚ) ^ E * ((x.choose k : ℚ) * (γ ^ (r * x) * ξt)) := by ring
      _ = ((x.choose k : ℚ) * ∑ s ∈ Finset.range E, ((r * x).choose s : ℚ) * ((3 : ℚ) * w₀) ^ s) + (3 : ℚ) ^ E * remVec col idx := by
          rw [hpart1]; dsimp [remVec, x, k, r, ξt, xRow]; ring
      _ = termCoeff col none * termVec col none idx + ∑ sm ∈ sPairs col, termCoeff col (some sm) * termVec col (some sm) idx := by
          rw [hfirst_sum]; dsimp [termCoeff, termVec]; ring
  have hdet_exp := det_expand_over_finset C₁ opt termCoeff termVec M_Q hM_Q_expand
  let targetVal := M_cnt * (M_cnt + 1) / 2
  have hterm_padic : ∀ f ∈ Fintype.piFinset (fun j => if j ∈ C₁ then opt j else {none}),
      ∃ yf : ℚ, IsPadicInt 3 yf ∧
        (∏ j ∈ C₁, termCoeff j (f j)) * (Matrix.of fun idx j => if j ∈ C₁ then termVec j (f j) idx else M_Q idx j).det =
          (3 : ℚ) ^ targetVal * yf := by
    intro f hf; rw [Fintype.mem_piFinset] at hf
    let Mf : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun idx j => if j ∈ C₁ then termVec j (f j) idx else M_Q idx j
    have hMf_int : IsPadicInt 3 Mf.det := isPadicInt_det hp3 Mf fun idx col => by
      dsimp only [Mf, Matrix.of_apply]; by_cases hcol : col ∈ C₁
      · simp only [hcol, ↓reduceIte]; cases f col with | none => exact hremVec_int col idx | some _ => exact isPadicInt_nat hp3 _
      · simp only [hcol, ↓reduceIte]
        have hM_entry : M_Q idx col = ((xRow idx).choose (col.val / R) : ℚ) *
            ((4 : ℚ) ^ (rows idx).1 * (((v ^ 2 : ℕ) : ℚ) / ((u ^ 2 : ℕ) : ℚ)) ^ (rows idx).2) ^ 0 := by
          have hm0 : col.val % R = 0 := by by_contra hne; exact hcol (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          dsimp [M_Q, laurentRatMatrix3, xRow]; rw [hm0]
        rw [hM_entry, pow_zero, mul_one]; exact isPadicInt_nat hp3 _
    by_cases hMf_zero : Mf.det = 0
    · refine ⟨0, isPadicInt_zero hp3, ?_⟩; dsimp only [Mf] at hMf_zero; rw [hMf_zero, mul_zero, mul_zero]
    · let J := C₁.filter fun col => (f col).isSome
      have hJ_sub : J ⊆ C₁ := Finset.filter_subset _ _
      have hf_some : ∀ col ∈ J, ∃ s m, f col = some (s, m) ∧ (s, m) ∈ sPairs col := fun col hcol => by
        have hmem := hf col; simp only [hJ_sub hcol, ↓reduceIte, opt, Finset.mem_insert, Finset.mem_image] at hmem
        have his : (f col).isSome = true := (Finset.mem_filter.mp hcol).2
        rcases hmem with hnone | ⟨sm, hsm, heq⟩
        · simp [hnone] at his
        · exact ⟨sm.1, sm.2, heq.symm, hsm⟩
      let mOf : Fin N → ℕ := fun col => match f col with | none => 0 | some sm => sm.2
      let sOf : Fin N → ℕ := fun col => match f col with | none => 0 | some sm => sm.1
      have hm_ge_K : ∀ col ∈ J, K ≤ mOf col := fun col hcol => by
        obtain ⟨s, m, hfeq, _⟩ := hf_some col hcol
        have hm_eq : mOf col = m := by simp [mOf, hfeq]
        rw [hm_eq]; by_contra hltK; push Not at hltK
        let col₀ : Fin N := ⟨m * R, Nat.mul_lt_mul_of_pos_right (by omega) hR_pos⟩
        have hcol₀_C0 : col₀ ∈ C₀ := by simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and, col₀, Nat.mul_mod_left]
        have hcol₀_not_C1 : col₀ ∉ C₁ := fun h => (Finset.disjoint_left.mp hdisj hcol₀_C0) h
        have hne_cols : col₀ ≠ col := fun heq => hcol₀_not_C1 (heq ▸ hJ_sub hcol)
        refine hMf_zero (Matrix.det_zero_of_column_eq hne_cols fun idx => ?_)
        dsimp only [Mf, Matrix.of_apply]; simp only [hcol₀_not_C1, ↓reduceIte, hJ_sub hcol]
        have hm0 : col₀.val % R = 0 := Nat.mul_mod_left m R
        have hk0 : col₀.val / R = m := Nat.mul_div_left m hR_pos
        dsimp [M_Q, laurentRatMatrix3]; rw [hm0, hk0, pow_zero, mul_one]; simp [termVec, basisVec, xRow, hfeq]
      have hm_inj : ∀ col₁ ∈ J, ∀ col₂ ∈ J, mOf col₁ = mOf col₂ → col₁ = col₂ := fun col₁ h1 col₂ h2 heq_m => by
        by_contra hne
        obtain ⟨s₁, m₁, hfeq1, _⟩ := hf_some col₁ h1; obtain ⟨s₂, m₂, hfeq2, _⟩ := hf_some col₂ h2
        have hm1 : mOf col₁ = m₁ := by simp [mOf, hfeq1]
        have hm2 : mOf col₂ = m₂ := by simp [mOf, hfeq2]
        exact hMf_zero (Matrix.det_zero_of_column_eq hne fun idx => by
          dsimp only [Mf, Matrix.of_apply]; simp only [hJ_sub h1, hJ_sub h2, ↓reduceIte]
          simp [termVec, hfeq1, hfeq2, (by omega : m₁ = m₂)])
      have hs_ge_m : ∀ col ∈ J, mOf col - (K - 1) ≤ sOf col := fun col hcol => by
        obtain ⟨s, m, hfeq, hsm⟩ := hf_some col hcol
        have hm_eq : mOf col = m := by simp [mOf, hfeq]
        have hs_eq : sOf col = s := by simp [sOf, hfeq]
        simp only [sPairs, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq] at hsm
        rcases hsm with ⟨s', _, m', hm', heq_s, heq_m⟩
        have hcol_k : col.val / R ≤ K - 1 := by have := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq col.isLt (Nat.mul_comm K R)); omega
        omega
      have hterm_J : ∀ col ∈ J, ∃ w : ℚ, IsPadicInt 3 w ∧ termCoeff col (f col) = (3 : ℚ) ^ (mOf col - (K - 1)) * w := fun col hcol => by
        obtain ⟨s, m, hfeq, _⟩ := hf_some col hcol
        have hs_ge : mOf col - (K - 1) ≤ s := by simpa [sOf, hfeq] using hs_ge_m col hcol
        refine ⟨(3 : ℚ) ^ (s - (mOf col - (K - 1))) * w₀ ^ s * (cExp (col.val / R) (col.val % R) s m : ℚ),
          isPadicInt_mul hp3 (isPadicInt_mul hp3 (isPadicInt_pow hp3 (isPadicInt_nat hp3 3) _)
            (isPadicInt_pow hp3 hw0_int s)) (isPadicInt_int hp3 _), ?_⟩
        rw [hfeq]; dsimp only [termCoeff]
        rw [show (3 : ℚ) ^ s = (3 : ℚ) ^ (mOf col - (K - 1)) * (3 : ℚ) ^ (s - (mOf col - (K - 1))) by
          rw [← pow_add, Nat.add_sub_cancel' hs_ge]]; ring
      have hterm_rem : ∀ col ∈ C₁ \ J, ∃ w : ℚ, IsPadicInt 3 w ∧ termCoeff col (f col) = (3 : ℚ) ^ E * w := fun col hcol => by
        rw [Finset.mem_sdiff] at hcol
        have hf_none : f col = none := by
          by_cases his : (f col).isSome
          · exfalso; exact hcol.2 (Finset.mem_filter.mpr ⟨hcol.1, his⟩)
          · exact Option.not_isSome_iff_eq_none.mp his
        refine ⟨1, isPadicInt_one hp3, ?_⟩; simp [termCoeff, hf_none]
      let wJ : Fin N → ℚ := fun col =>
        if h : col ∈ J then Classical.choose (hterm_J col h)
        else if h2 : col ∈ C₁ \ J then Classical.choose (hterm_rem col h2) else 1
      have hwJ_int : ∀ col ∈ C₁, IsPadicInt 3 (wJ col) := fun col hcol => by
        by_cases h1 : col ∈ J
        · simp only [wJ, h1, ↓reduceDIte]; exact (Classical.choose_spec (hterm_J col h1)).1
        · have h2 : col ∈ C₁ \ J := Finset.mem_sdiff.mpr ⟨hcol, h1⟩
          simp only [wJ, h1, ↓reduceDIte, h2]; exact (Classical.choose_spec (hterm_rem col h2)).1
      let expCol : Fin N → ℕ := fun col => if col ∈ J then mOf col - (K - 1) else E
      have hprod_eq : ∏ col ∈ C₁, termCoeff col (f col) = (3 : ℚ) ^ (∑ col ∈ C₁, expCol col) * ∏ col ∈ C₁, wJ col := by
        rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun col hcol => ?_
        by_cases h1 : col ∈ J
        · simp only [expCol, wJ, h1, ↓reduceIte, ↓reduceDIte]; exact (Classical.choose_spec (hterm_J col h1)).2
        · have h2 : col ∈ C₁ \ J := Finset.mem_sdiff.mpr ⟨hcol, h1⟩
          simp only [expCol, wJ, h1, ↓reduceIte, ↓reduceDIte, h2]; exact (Classical.choose_spec (hterm_rem col h2)).2
      have hexp_ge : targetVal ≤ ∑ col ∈ C₁, expCol col := by
        have hsplit_sum : ∑ col ∈ C₁, expCol col = (∑ col ∈ J, (mOf col - (K - 1))) + (C₁.card - J.card) * E := by
          conv_lhs => rw [(Finset.union_sdiff_of_subset hJ_sub).symm, Finset.sum_union disjoint_sdiff_self_right]
          have h1 : ∑ col ∈ J, expCol col = ∑ col ∈ J, (mOf col - (K - 1)) :=
            Finset.sum_congr rfl fun col hcol => by simp only [expCol, hcol, ↓reduceIte]
          have h2 : ∑ col ∈ C₁ \ J, expCol col = (C₁.card - J.card) * E := by
            have h2_eq : ∑ col ∈ C₁ \ J, expCol col = ∑ _col ∈ C₁ \ J, E :=
              Finset.sum_congr rfl fun col hcol => ite_eq_right_iff.mpr fun h => absurd h (Finset.mem_sdiff.mp hcol).2
            rw [h2_eq, Finset.sum_const, Finset.card_sdiff_of_subset hJ_sub, smul_eq_mul]
          rw [h1, h2]
        let S_m := J.image (fun col => mOf col - (K - 1))
        have hSm_card : S_m.card = J.card := Finset.card_image_of_injOn fun col₁ h1 col₂ h2 heq =>
          hm_inj col₁ h1 col₂ h2 (by have := hm_ge_K col₁ h1; have := hm_ge_K col₂ h2; omega)
        have htri := card_sum_ge_tri S_m fun x hx => by
          rw [Finset.mem_image] at hx; rcases hx with ⟨col, hcol, rfl⟩; have := hm_ge_K col hcol; omega
        rw [hSm_card, Finset.sum_image fun col₁ h1 col₂ h2 heq =>
          hm_inj col₁ h1 col₂ h2 (by have := hm_ge_K col₁ h1; have := hm_ge_K col₂ h2; omega)] at htri
        have hrem_tri := tri_plus_rem_ge_tri (t := J.card) (M := M_cnt) (E := E)
          (by rw [← hC1_card]; exact Finset.card_le_card hJ_sub) hKR_le
        dsimp only [targetVal]; rw [hsplit_sum, hC1_card]; omega
      let diffExp := (∑ col ∈ C₁, expCol col) - targetVal
      refine ⟨(3 : ℚ) ^ diffExp * (∏ col ∈ C₁, wJ col) * Mf.det,
        isPadicInt_mul hp3 (isPadicInt_mul hp3 (isPadicInt_pow hp3 (isPadicInt_nat hp3 3) diffExp)
          (isPadicInt_prod hp3 C₁ wJ hwJ_int)) hMf_int, ?_⟩
      rw [hprod_eq, show (3 : ℚ) ^ (∑ col ∈ C₁, expCol col) = (3 : ℚ) ^ targetVal * (3 : ℚ) ^ diffExp by
        rw [← pow_add, Nat.add_sub_cancel' hexp_ge]]; ring
  let Fset := Fintype.piFinset (fun j => if j ∈ C₁ then opt j else {none})
  let wTotal : ℚ := ∑ f ∈ Fset.attach, Classical.choose (hterm_padic f.1 f.2)
  have hwTotal_int : IsPadicInt 3 wTotal :=
    isPadicInt_sum hp3 _ _ fun f _ => (Classical.choose_spec (hterm_padic f.1 f.2)).1
  have hM_Q_eq : M_Q.det = (3 : ℚ) ^ targetVal * wTotal := by
    rw [hdet_exp, ← Finset.sum_attach Fset, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => (Classical.choose_spec (hterm_padic f.1 f.2)).2
  have hInt_eq : ((laurentIntMatrix3 M u v L₂ K R rows).det : ℚ) =
      (3 : ℚ) ^ targetVal * (((u ^ (2 * L₂ * (R - 1) * (K * R)) : ℕ) : ℚ) * wTotal) := by
    rw [laurentIntMatrix3_det_eq M u v L₂ K R hu1 (by omega) rows hrows_L2, hM_Q_eq]; ring
  have hw_scaled_int : IsPadicInt 3 (((u ^ (2 * L₂ * (R - 1) * (K * R)) : ℕ) : ℚ) * wTotal) :=
    isPadicInt_mul hp3 (isPadicInt_nat hp3 _) hwTotal_int
  rcases hw_scaled_int with ⟨a, b, hb_nd, hb_ne, hw_eq⟩
  rw [hw_eq] at hInt_eq
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_ne
  have hclearQ : ((laurentIntMatrix3 M u v L₂ K R rows).det : ℚ) * (b : ℚ) = (3 : ℚ) ^ targetVal * (a : ℚ) := by
    rw [hInt_eq]; field_simp [hbQ]
  have hclearZ : (laurentIntMatrix3 M u v L₂ K R rows).det * (b : ℤ) = (3 : ℤ) ^ targetVal * a := by
    exact_mod_cast hclearQ
  have hclearNat : (laurentIntMatrix3 M u v L₂ K R rows).det.natAbs * b = 3 ^ targetVal * a.natAbs := by
    have := congrArg Int.natAbs hclearZ
    simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using this
  have hdvd_det : 3 ^ targetVal ∣ (laurentIntMatrix3 M u v L₂ K R rows).det.natAbs :=
    ((hp3.coprime_iff_not_dvd.mpr hb_nd).pow_left targetVal).dvd_of_dvd_mul_right ⟨a.natAbs, hclearNat⟩
  have hdet_int_ne : (laurentIntMatrix3 M u v L₂ K R rows).det.natAbs ≠ 0 := by
    refine Int.natAbs_ne_zero.mpr fun hz => hdet_rat ?_
    have hdet := laurentIntMatrix3_det_eq M u v L₂ K R hu1 (by omega) rows hrows_L2
    rw [hz, Int.cast_zero] at hdet
    exact (mul_eq_zero.mp hdet.symm).resolve_left (by positivity)
  have : Fact (Nat.Prime 3) := ⟨hp3⟩
  rw [Nat.padicValNat_def, ← multiplicity_dvd_iff_le hdet_int_ne]
  exact hdvd_det

end CollatzAnalytic.ThreeAdicLaurentMatrixCore

-- APAF Bioinformatics | ThreeAdicLaurentMatrixCore.lean | Approved | 2026-12-13
