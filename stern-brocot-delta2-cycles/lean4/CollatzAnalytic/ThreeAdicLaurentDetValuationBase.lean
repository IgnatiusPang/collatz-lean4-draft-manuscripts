/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CollatzAnalytic.TwoAdicLaurentZeroGridBase
import CollatzAnalytic.TwoAdicLaurentDetValuationBase
import CollatzAnalytic.BugeaudLaurentTwoAdicRatioBase
import CollatzAnalytic.ThreeAdicLteAndMultDepBase

/-!
# Pure-`ℤ` `3`-Adic Laurent Matrix (`u₁ = 4 = 1 + 3`) & Determinant Bounds (`#607` Base 2B)

Constructs the pure-integer `3`-adic Laurent interpolation matrix for `u₁ = 4`, `u₂ = a² / b²`,
proves existence of a non-vanishing minor inside `[0, L₁] × [0, L₂]`, its `3`-adic valuation
lower bound, and its Archimedean upper bound (reusing `rectGridZeroSet_card_le`,
`chu_vandermonde_choose_mul`, `det_expand_cols_int`, `abs_det_le_factorial_mul_pow_real`, and
`nat_choose_le_three_mul_max_pow`).
-/

namespace CollatzAnalytic.ThreeAdicLaurentDetValuationBase

noncomputable section

open scoped BigOperators Classical
open Polynomial Matrix
open CollatzAnalytic.PadicTwoLogUnconditional
open CollatzAnalytic.TwoAdicLaurentZeroGridBase
open CollatzAnalytic.TwoAdicLaurentDetValuationBase
open CollatzAnalytic.BugeaudLaurentTwoAdicRatioBase
open CollatzAnalytic.ThreeAdicLteAndMultDepBase

/-! ## 2. Pure-`ℤ` `3`-Adic Laurent Matrix (`u₁ = 4 = 1 + 3`) & Determinant Bounds -/

/-- Pure-integer `3`-adic Laurent interpolation matrix for `u₁ = 4`, `u₂ = a² / b²`. -/
def threeAdicLaurentMatrix (e : ℕ) (b a : ℤ) (K R : ℕ) (rows : Fin (K * R) → ℕ × ℕ) :
    Matrix (Fin (K * R)) (Fin (K * R)) ℤ :=
  Matrix.of fun idx col =>
    let ij := rows idx
    let k := col.val / R
    let s := col.val % R
    (Nat.choose (ij.1 + ij.2 * e) k : ℤ) * 4 ^ (ij.1 * s) *
      (a ^ 2) ^ (ij.2 * s) * (b ^ 2) ^ (ij.2 * (R - 1 - s))

/-- Existence of a non-vanishing minor of `threeAdicLaurentMatrix` inside `[0, L₁] × [0, L₂]`. -/
lemma exists_nonvanishing_threeAdic_minor {e K R L₁ L₂ : ℕ} {b a : ℤ}
    (hb0 : b ≠ 0) (ha0 : a ≠ 0) (hLe : L₁ < e) (hK : 1 ≤ K) (hR : 2 ≤ R)
    (hy_inj : Function.Injective
      (fun xy : ℕ × ℕ => (4 : ℚ) ^ xy.1 * (((a : ℚ) ^ 2) / ((b : ℚ) ^ 2)) ^ xy.2))
    (hgrid_big : rectZeroBound L₁ L₂ (K - 1) (R - 1) < (L₁ + 1) * (L₂ + 1)) :
    ∃ rows : Fin (K * R) → ℕ × ℕ,
      (∀ idx, (rows idx).1 ≤ L₁ ∧ (rows idx).2 ≤ L₂) ∧
      (threeAdicLaurentMatrix e b a K R rows).det ≠ 0 := by
  let Grid := (Finset.range (L₁ + 1)) ×ˢ (Finset.range (L₂ + 1))
  let α := {ij : ℕ × ℕ // ij ∈ Grid}
  let u₁ : ℚ := 4
  let u₂ : ℚ := (a : ℚ) ^ 2 / (b : ℚ) ^ 2
  have hu1_pos : (0 : ℚ) < u₁ := by positivity
  have hu2_pos : (0 : ℚ) < u₂ := by positivity
  have hR_pos : 0 < R := by omega
  let colsFn : Fin (K * R) → α → ℚ := fun col ij =>
    (((ij.1.1 + ij.1.2 * e).choose (col.val / R) : ℕ) : ℚ) *
      (u₁ ^ ij.1.1 * u₂ ^ ij.1.2) ^ (col.val % R)
  by_cases hlin : LinearIndependent ℚ colsFn
  · obtain ⟨rows_sub, hrows_det⟩ := linearIndependent_exists_nonvanishing_minor (K * R) colsFn hlin
    let rows : Fin (K * R) → ℕ × ℕ := fun idx => (rows_sub idx).1
    refine ⟨rows, fun idx => ?_, fun hdet0 => hrows_det ?_⟩
    · have hm := Finset.mem_product.mp (rows_sub idx).2
      simp only [Finset.mem_range] at hm
      exact ⟨Nat.lt_succ_iff.mp hm.1, Nat.lt_succ_iff.mp hm.2⟩
    · let dRow : Fin (K * R) → ℚ := fun idx => ((b : ℚ) ^ 2) ^ ((rows idx).2 * (R - 1))
      have hd_ne : ∀ idx, dRow idx ≠ 0 := fun _ => by positivity
      have hscale : (threeAdicLaurentMatrix e b a K R rows).map (Int.castRingHom ℚ) =
          Matrix.diagonal dRow * Matrix.of (fun idx col => colsFn col (rows_sub idx)) := by
        ext idx col
        have hs_lt : col.val % R < R := Nat.mod_lt col.val hR_pos
        simp only [Matrix.map_apply, Int.coe_castRingHom, threeAdicLaurentMatrix, Matrix.of_apply,
          Matrix.diagonal_mul, dRow, colsFn, u₁, u₂, rows]
        push_cast
        have hsplit : (rows_sub idx).1.2 * (R - 1) =
            (rows_sub idx).1.2 * (col.val % R) + (rows_sub idx).1.2 * (R - 1 - col.val % R) := by
          rw [← mul_add]; congr 1; omega
        rw [mul_pow, ← pow_mul (4 : ℚ), ← pow_mul ((a : ℚ) ^ 2 / (b : ℚ) ^ 2), div_pow, hsplit, pow_add]
        field_simp [(by positivity : ((b : ℚ) ^ 2) ^ ((rows_sub idx).1.2 * (col.val % R)) ≠ 0)]
      have hdet_q : ((threeAdicLaurentMatrix e b a K R rows).map (Int.castRingHom ℚ)).det = 0 := by
        change ((Int.castRingHom ℚ).mapMatrix _).det = 0
        rw [← RingHom.map_det, hdet0, map_zero]
      rw [hscale, Matrix.det_mul, Matrix.det_diagonal] at hdet_q
      exact (mul_eq_zero.mp hdet_q).resolve_left (Finset.prod_ne_zero_iff.mpr fun i _ => hd_ne i)
  · exfalso
    rw [Fintype.not_linearIndependent_iff] at hlin
    rcases hlin with ⟨c, hsum, col₀, hc0⟩
    let cKR : ℕ → ℕ → ℚ := fun k s =>
      if h : k < K ∧ s < R then c ⟨k * R + s, by nlinarith⟩ else 0
    let P : BivPoly := ∑ s ∈ Finset.range R,
      C (∑ k ∈ Finset.range K, C (cKR k s) * binomPoly k) * (X : BivPoly) ^ s
    have hP_coeff : ∀ s < R, P.coeff s = ∑ k ∈ Finset.range K, C (cKR k s) * binomPoly k := by
      intro s hs; dsimp only [P]; rw [poly_sum_coeff]
      simp only [coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single s]
      · simp
      · intro m _ hms; simp [hms.symm]
      · intro hm; exact False.elim (hm (Finset.mem_range.mpr hs))
    have hP_ne : P ≠ 0 := by
      let s₀ := col₀.val % R; let k₀ := col₀.val / R
      have hs0 : s₀ < R := Nat.mod_lt col₀.val hR_pos
      have hk0 : k₀ < K := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq col₀.isLt (Nat.mul_comm K R))
      have hcKR0 : cKR k₀ s₀ ≠ 0 := by
        dsimp only [cKR]; split_ifs with hkr
        · have : (⟨k₀ * R + s₀, by nlinarith⟩ : Fin (K * R)) = col₀ := by
            ext; dsimp only [k₀, s₀]; rw [mul_comm, Nat.div_add_mod]
          simpa [this] using hc0
        · exact False.elim (hkr ⟨hk0, hs0⟩)
      let Sk := (Finset.range K).filter fun k => cKR k s₀ ≠ 0
      have hSk_ne : Sk.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk0, hcKR0⟩⟩
      let kmax := Sk.max' hSk_ne
      have hkmax_spec := Finset.mem_filter.mp (Finset.max'_mem Sk hSk_ne)
      have hcoeff_top : (P.coeff s₀).coeff kmax ≠ 0 := by
        rw [hP_coeff s₀ hs0, poly_sum_coeff, Finset.sum_eq_single kmax]
        · rw [coeff_C_mul, binomPoly_coeff_self]
          exact mul_ne_zero hkmax_spec.2 (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero kmax)))
        · intro k hk hkne; rw [coeff_C_mul]
          rcases lt_or_gt_of_ne hkne with hlt | hgt
          · rw [coeff_eq_zero_of_natDegree_lt (by rw [binomPoly_natDegree]; exact hlt), mul_zero]
          · have hck0 : cKR k s₀ = 0 := by
              by_contra hne
              have := Finset.le_max' Sk k (Finset.mem_filter.mpr ⟨hk, hne⟩); omega
            rw [hck0, zero_mul]
        · intro hm; exact False.elim (hm hkmax_spec.1)
      intro hP0; exact hcoeff_top (by rw [hP0, coeff_zero, coeff_zero])
    have hP_degY : P.natDegree ≤ R - 1 :=
      natDegree_le_iff_coeff_eq_zero.mpr fun s hs => by
        dsimp only [P]; rw [poly_sum_coeff]
        exact Finset.sum_eq_zero fun m hm => by
          rw [Polynomial.coeff_C_mul_X_pow]
          exact ite_eq_right (by have := Finset.mem_range.mp hm; omega)
    have hP_degX : degX P ≤ K - 1 := Finset.sup_le fun s _ => by
      by_cases hs : s < R
      · rw [hP_coeff s hs]
        refine (natDegree_sum_le _ _).trans (Finset.sup_le fun k hk => ?_)
        refine natDegree_mul_le.trans ?_
        rw [natDegree_C, zero_add, binomPoly_natDegree]
        have := Finset.mem_range.mp hk; omega
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), natDegree_zero]; exact Nat.zero_le _
    have hzero_all : (rectGridZeroSet L₁ L₂ e u₁ u₂ P).card = (L₁ + 1) * (L₂ + 1) := by
      have heq_grid : rectGridZeroSet L₁ L₂ e u₁ u₂ P = Grid := by
        ext ij
        refine ⟨fun h => (Finset.mem_filter.mp h).1, fun hij => Finset.mem_filter.mpr ⟨hij, ?_⟩⟩
        have hsum_ij := congrFun hsum ⟨ij, hij⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsum_ij
        have hev_sum : ∀ (t : Finset ℕ) (f : ℕ → BivPoly) (x y : ℚ),
            evalXY (∑ m ∈ t, f m) x y = ∑ m ∈ t, evalXY (f m) x y := fun t f x y => by
          simp only [evalXY, Polynomial.map_sum]
          change (evalRingHom y) (∑ m ∈ t, (f m).map (evalRingHom x)) = _
          rw [map_sum]; rfl
        dsimp only [P]; rw [hev_sum]
        have hterm : ∀ s ∈ Finset.range R,
            evalXY (C (∑ k ∈ Finset.range K, C (cKR k s) * binomPoly k) * (X : BivPoly) ^ s)
              ((ij.1 + ij.2 * e : ℕ) : ℚ) (u₁ ^ ij.1 * u₂ ^ ij.2) =
            ∑ k ∈ Finset.range K, cKR k s *
              (((ij.1 + ij.2 * e).choose k : ℕ) : ℚ) * (u₁ ^ ij.1 * u₂ ^ ij.2) ^ s := by
          intro s _; rw [evalXY_mul, evalXY_C, show evalXY ((X : BivPoly) ^ s) _ _ =
            (u₁ ^ ij.1 * u₂ ^ ij.2) ^ s by simp [evalXY]]
          change (evalRingHom _) (∑ k ∈ Finset.range K, C (cKR k s) * binomPoly k) * _ = _
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          change (C (cKR k s) * binomPoly k).eval _ * _ = _
          rw [eval_mul, eval_C, eval_binomPoly_nat, mul_assoc]
        rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
        have hbij : (∑ k ∈ Finset.range K, ∑ s ∈ Finset.range R,
            cKR k s * (((ij.1 + ij.2 * e).choose k : ℕ) : ℚ) * (u₁ ^ ij.1 * u₂ ^ ij.2) ^ s) =
            ∑ col : Fin (K * R), c col * colsFn col ⟨ij, hij⟩ := by
          rw [← Fin.sum_univ_eq_sum_range,
            ← Finset.sum_congr rfl fun k _ => Fin.sum_univ_eq_sum_range _ R, ← Finset.sum_product']
          refine Finset.sum_bij (fun (ks : Fin K × Fin R) _ =>
              (⟨ks.1.val * R + ks.2.val, by have := ks.1.isLt; have := ks.2.isLt; nlinarith⟩ : Fin (K * R)))
            (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro ⟨k₁, s₁⟩ _ ⟨k₂, s₂⟩ _ heq
            have hv := congrArg Fin.val heq; dsimp at hv
            have hk_eq : k₁ = k₂ := Fin.ext (by
              by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;> nlinarith [s₁.isLt, s₂.isLt])
            exact Prod.ext hk_eq (Fin.ext (by have : k₁.val = k₂.val := congrArg Fin.val hk_eq; nlinarith [s₁.isLt, s₂.isLt]))
          · intro col _
            refine ⟨(⟨col.val / R, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq col.isLt (Nat.mul_comm K R))⟩,
              ⟨col.val % R, Nat.mod_lt col.val hR_pos⟩), Finset.mem_univ _, ?_⟩
            ext; dsimp; rw [mul_comm, Nat.div_add_mod]
          · intro ⟨k, s⟩ _
            have hdiv : (k.val * R + s.val) / R = k.val := by
              rw [add_comm, Nat.mul_comm k.val R, Nat.add_mul_div_left _ _ hR_pos,
                Nat.div_eq_of_lt s.isLt, zero_add]
            have hmod : (k.val * R + s.val) % R = s.val := by
              rw [add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt]
            dsimp only [cKR, colsFn]
            have hks : k.val < K ∧ s.val < R := ⟨k.isLt, s.isLt⟩
            simp only [hks, and_self, ↓reduceDIte, hdiv, hmod]; ring
        rw [hbij]; exact hsum_ij
      rw [heq_grid]; simp [Grid]
    have hbd := rectGridZeroSet_card_le (L₁ := L₁) (L₂ := L₂) (e := e)
      hu1_pos hu2_pos hy_inj hLe (degX P + P.natDegree) P hP_ne le_rfl
    have hmono : rectZeroBound L₁ L₂ (degX P) P.natDegree ≤ rectZeroBound L₁ L₂ (K - 1) (R - 1) := by
      dsimp only [rectZeroBound]
      have hsq : Nat.sqrt (8 * (L₁ + 1) * (L₂ + 1) * degX P * P.natDegree) ≤
          Nat.sqrt (8 * (L₁ + 1) * (L₂ + 1) * (K - 1) * (R - 1)) :=
        Nat.sqrt_le_sqrt (by
          rw [mul_assoc (8 * (L₁ + 1) * (L₂ + 1)), mul_assoc (8 * (L₁ + 1) * (L₂ + 1))]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hP_degX hP_degY))
      omega
    omega

private lemma four_pow_eq_one_add_three_mul (s : ℕ) : ∃ c : ℕ, 4 ^ s = 1 + 3 * c := by
  induction s with
  | zero => exact ⟨0, by norm_num⟩
  | succ k ih => obtain ⟨c, hc⟩ := ih; exact ⟨1 + 4 * c, by rw [pow_succ, hc]; ring⟩

private lemma int_binom_trunc_dvd_three (c : ℤ) (x M : ℕ) :
    (3 : ℤ) ^ M ∣ ((1 + 3 * c) ^ x - ∑ m ∈ Finset.range M, (x.choose m : ℤ) * (3 * c) ^ m) := by
  have hbin : (1 + 3 * c) ^ x = ∑ m ∈ Finset.range (x + 1), (x.choose m : ℤ) * (3 * c) ^ m := by
    rw [add_comm, add_pow]; exact Finset.sum_congr rfl fun _ _ => by simp [mul_comm]
  rw [hbin]
  by_cases hMx : M ≤ x + 1
  · rw [(Finset.sum_range_add_sum_Ico _ hMx).symm, add_sub_cancel_left]
    refine Finset.dvd_sum fun m hm => ?_
    have hmM : M ≤ m := (Finset.mem_Ico.mp hm).1
    exact dvd_mul_of_dvd_right (by rw [mul_pow]; exact dvd_mul_of_dvd_left (pow_dvd_pow (3 : ℤ) hmM) _) _
  · have hsub : ∑ m ∈ Finset.range M, (x.choose m : ℤ) * (3 * c) ^ m =
        ∑ m ∈ Finset.range (x + 1), (x.choose m : ℤ) * (3 * c) ^ m := by
      symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun m hm hnot => ?_
      rw [Nat.choose_eq_zero_of_lt (by simp only [Finset.mem_range] at hm hnot; omega), Nat.cast_zero, zero_mul]
    rw [hsub, sub_self]; exact dvd_zero _

/-- Pure-integer `3`-adic determinant valuation lower bound: if `3^M ∣ (2^e * b - a)`
(`M = K * (R - 1)`), then `M * (M + 1) / 2 ≤ v_3(det M_mat)`. -/
theorem threeAdicLaurentMatrix_val_lower {e K R E : ℕ} {b a : ℤ}
    (_hK : 1 ≤ K) (hR : 2 ≤ R) (hE_ge : K * (R - 1) ≤ E)
    (hdvd : (3 : ℤ) ^ E ∣ ((2 : ℤ) ^ e * b - a))
    (rows : Fin (K * R) → ℕ × ℕ)
    (hdet : (threeAdicLaurentMatrix e b a K R rows).det ≠ 0) :
    (K * (R - 1)) * (K * (R - 1) + 1) / 2 ≤
      padicValNat 3 (threeAdicLaurentMatrix e b a K R rows).det.natAbs := by
  set M_cnt : ℕ := K * (R - 1)
  have hR_pos : 0 < R := by omega
  have hdvd_sq : (3 : ℤ) ^ M_cnt ∣ ((4 : ℤ) ^ e * b ^ 2 - a ^ 2) := by
    have h4 : (4 : ℤ) ^ e * b ^ 2 - a ^ 2 = ((2 : ℤ) ^ e * b - a) * ((2 : ℤ) ^ e * b + a) := by
      rw [show (4 : ℤ) ^ e = ((2 : ℤ) ^ e) ^ 2 by rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]]
      ring
    rw [h4]; exact (pow_dvd_pow (3 : ℤ) hE_ge).trans (dvd_mul_of_dvd_left hdvd _)
  let A := threeAdicLaurentMatrix e b a K R rows
  let T : Finset (Fin (K * R)) := Finset.univ.filter fun col => col.val % R ≠ 0
  have hT_card : T.card = M_cnt := by
    have hcompl : (Finset.univ.filter fun col : Fin (K * R) => col.val % R = 0).card = K := by
      refine Finset.card_bij (fun (col : Fin (K * R)) _ =>
          (⟨col.val / R, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq col.isLt (Nat.mul_comm K R))⟩ : Fin K))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ |>.trans (by simp)
      · intro c₁ h1 c₂ h2 heq
        have hm1 : c₁.val % R = 0 := (Finset.mem_filter.mp h1).2
        have hm2 : c₂.val % R = 0 := (Finset.mem_filter.mp h2).2
        apply Fin.ext
        have hd1 := Nat.div_add_mod c₁.val R; have hd2 := Nat.div_add_mod c₂.val R
        rw [hm1, add_zero] at hd1; rw [hm2, add_zero] at hd2
        have hdiv : c₁.val / R = c₂.val / R := congrArg Fin.val heq
        rw [← hd1, ← hd2, hdiv]
      · intro k _; exact ⟨⟨k.val * R, by have := k.isLt; nlinarith⟩, by simp [Nat.mul_mod_left],
          by ext; exact Nat.mul_div_cancel _ hR_pos⟩
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (K * R))))
      (p := fun (col : Fin (K * R)) => col.val % R = 0)
    rw [hcompl, Finset.card_univ, Fintype.card_fin] at hpart
    have : K * (R - 1) + K = K * R := by
      calc K * (R - 1) + K = K * ((R - 1) + 1) := by ring
        _ = K * R := by congr 1; omega
    change (Finset.univ.filter fun (col : Fin (K * R)) => ¬ (col.val % R = 0)).card = K * (R - 1)
    omega
  let cStep : ℕ → ℕ := fun s => Classical.choose (four_pow_eq_one_add_three_mul s)
  have hcStep : ∀ s : ℕ, 4 ^ s = 1 + 3 * cStep s := fun s => Classical.choose_spec (four_pow_eq_one_add_three_mul s)
  let baseVec : ℕ → Fin (K * R) → ℤ := fun t idx =>
    ((b ^ 2) ^ ((rows idx).2 * (R - 1))) * ((((rows idx).1 + (rows idx).2 * e).choose t : ℕ) : ℤ)
  let coeffFn : Fin (K * R) → ℕ → ℤ := fun col t =>
    let k := col.val / R; let s := col.val % R
    ∑ m ∈ Finset.range M_cnt,
      if t ∈ Finset.Icc (max k m) (k + m) then
        ((t.choose k * k.choose (t - m) : ℕ) : ℤ) * (3 * (cStep s : ℤ)) ^ m else 0
  let remVec : Fin (K * R) → Fin (K * R) → ℤ := fun col idx =>
    let ij := rows idx; let k := col.val / R; let s := col.val % R; let x := ij.1 + ij.2 * e
    let q1 : ℤ := Classical.choose (sub_dvd_pow_sub_pow (a ^ 2) ((4 : ℤ) ^ e * b ^ 2) (ij.2 * s))
    let q0 : ℤ := Classical.choose hdvd_sq
    let qb : ℤ := Classical.choose (int_binom_trunc_dvd_three (cStep s : ℤ) x M_cnt)
    (-(x.choose k : ℤ) * 4 ^ (ij.1 * s) * (b ^ 2) ^ (ij.2 * (R - 1 - s)) * q1 * q0 +
      (b ^ 2) ^ (ij.2 * (R - 1)) * (x.choose k : ℤ) * qb)
  have hcol_decomp : ∀ col : Fin (K * R),
      (fun idx => A idx col) =
        ∑ o ∈ ((Finset.range (K + M_cnt)).image some) ∪ {none},
          (match o with | some t => coeffFn col t | none => (3 : ℤ) ^ M_cnt) •
            (match o with | some t => baseVec t | none => remVec col) := by
    intro col; ext idx
    have hk_lt : col.val / R < K := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq col.isLt (Nat.mul_comm K R))
    have hs_lt : col.val % R < R := Nat.mod_lt col.val hR_pos
    set k := col.val / R; set s := col.val % R; set ij := rows idx; set x := ij.1 + ij.2 * e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_union (by simp), Finset.sum_singleton, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    have hsum_eq : ∑ t ∈ Finset.range (K + M_cnt), coeffFn col t * baseVec t idx =
        (b ^ 2) ^ (ij.2 * (R - 1)) * (x.choose k : ℤ) *
          ∑ m ∈ Finset.range M_cnt, (x.choose m : ℤ) * (3 * (cStep s : ℤ)) ^ m := by
      dsimp only [coeffFn, baseVec]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_lt : m < M_cnt := Finset.mem_range.mp hm
      have hsub : Finset.Icc (max k m) (k + m) ⊆ Finset.range (K + M_cnt) := fun t ht =>
        Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp ht).2; omega)
      have hite : ∀ t : ℕ, (if t ∈ Finset.Icc (max k m) (k + m) then
            ((t.choose k * k.choose (t - m) : ℕ) : ℤ) * (3 * (cStep s : ℤ)) ^ m else 0) *
            ((b ^ 2) ^ (ij.2 * (R - 1)) * (x.choose t : ℤ)) =
          if t ∈ Finset.Icc (max k m) (k + m) then
            (((t.choose k * k.choose (t - m) : ℕ) : ℤ) * (3 * (cStep s : ℤ)) ^ m) *
              ((b ^ 2) ^ (ij.2 * (R - 1)) * (x.choose t : ℤ)) else 0 := fun _ => by split_ifs <;> ring
      have hrew : ∑ t ∈ Finset.range (K + M_cnt),
          (if t ∈ Finset.Icc (max k m) (k + m) then
            ((t.choose k * k.choose (t - m) : ℕ) : ℤ) * (3 * (cStep s : ℤ)) ^ m else 0) *
            ((b ^ 2) ^ (ij.2 * (R - 1)) * (x.choose t : ℤ)) =
          ∑ t ∈ Finset.range (K + M_cnt),
          if t ∈ Finset.Icc (max k m) (k + m) then
            (((t.choose k * k.choose (t - m) : ℕ) : ℤ) * (3 * (cStep s : ℤ)) ^ m) *
              ((b ^ 2) ^ (ij.2 * (R - 1)) * (x.choose t : ℤ)) else 0 :=
        Finset.sum_congr rfl fun t _ => hite t
      rw [hrew, ← Finset.sum_filter,
        show (Finset.range (K + M_cnt)).filter (fun t => t ∈ Finset.Icc (max k m) (k + m)) =
          Finset.Icc (max k m) (k + m) by
            ext t; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hsub h]
      have hcv : ((x.choose k * x.choose m : ℕ) : ℤ) =
          ∑ t ∈ Finset.Icc (max k m) (k + m), ((t.choose k * k.choose (t - m) * x.choose t : ℕ) : ℤ) := by
        exact_mod_cast chu_vandermonde_choose_mul x k m
      calc ∑ t ∈ Finset.Icc (max k m) (k + m),
            (((t.choose k * k.choose (t - m) : ℕ) : ℤ) * (3 * (cStep s : ℤ)) ^ m) *
              ((b ^ 2) ^ (ij.2 * (R - 1)) * (x.choose t : ℤ))
          = (b ^ 2) ^ (ij.2 * (R - 1)) * (3 * (cStep s : ℤ)) ^ m *
              ∑ t ∈ Finset.Icc (max k m) (k + m), ((t.choose k * k.choose (t - m) * x.choose t : ℕ) : ℤ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by push_cast; ring
        _ = _ := by rw [← hcv]; push_cast; ring
    have h4x : (4 : ℤ) ^ (ij.1 * s) * ((4 : ℤ) ^ e * b ^ 2) ^ (ij.2 * s) *
          (b ^ 2) ^ (ij.2 * (R - 1 - s)) =
        (b ^ 2) ^ (ij.2 * (R - 1)) * (1 + 3 * (cStep s : ℤ)) ^ x := by
      rw [show (1 + 3 * (cStep s : ℤ)) = (4 : ℤ) ^ s by exact_mod_cast (hcStep s).symm,
        mul_pow, ← pow_mul (4 : ℤ) e, ← pow_mul (4 : ℤ) s x]
      have hsp : ij.2 * (R - 1) = ij.2 * s + ij.2 * (R - 1 - s) := by rw [← mul_add]; congr 1; omega
      calc (4 : ℤ) ^ (ij.1 * s) * ((4 : ℤ) ^ (e * (ij.2 * s)) * (b ^ 2) ^ (ij.2 * s)) * (b ^ 2) ^ (ij.2 * (R - 1 - s))
          = ((b ^ 2) ^ (ij.2 * s) * (b ^ 2) ^ (ij.2 * (R - 1 - s))) * ((4 : ℤ) ^ (ij.1 * s) * (4 : ℤ) ^ (e * (ij.2 * s))) := by ring
        _ = _ := by rw [← pow_add, ← hsp, ← pow_add, show ij.1 * s + e * (ij.2 * s) = s * x by dsimp only [x]; ring]
    have hq1 := Classical.choose_spec (sub_dvd_pow_sub_pow (a ^ 2) ((4 : ℤ) ^ e * b ^ 2) (ij.2 * s))
    have hq0 := Classical.choose_spec hdvd_sq
    have hqb := Classical.choose_spec (int_binom_trunc_dvd_three (cStep s : ℤ) x M_cnt)
    set q1 : ℤ := Classical.choose (sub_dvd_pow_sub_pow (a ^ 2) ((4 : ℤ) ^ e * b ^ 2) (ij.2 * s))
    set q0 : ℤ := Classical.choose hdvd_sq
    set qb : ℤ := Classical.choose (int_binom_trunc_dvd_three (cStep s : ℤ) x M_cnt)
    dsimp only [A, threeAdicLaurentMatrix, Matrix.of_apply]
    rw [hsum_eq]; dsimp only [remVec]
    have hstep1 : (a ^ 2) ^ (ij.2 * s) = ((4 : ℤ) ^ e * b ^ 2) ^ (ij.2 * s) -
        ((3 : ℤ) ^ M_cnt * q0) * q1 := by
      linear_combination hq1 - q1 * hq0
    have hstep2 : (1 + 3 * (cStep s : ℤ)) ^ x =
        (∑ m ∈ Finset.range M_cnt, (x.choose m : ℤ) * (3 * (cStep s : ℤ)) ^ m) +
        (3 : ℤ) ^ M_cnt * qb := by
      linear_combination hqb
    calc (x.choose k : ℤ) * 4 ^ (ij.1 * s) * (a ^ 2) ^ (ij.2 * s) * (b ^ 2) ^ (ij.2 * (R - 1 - s))
        = (x.choose k : ℤ) * 4 ^ (ij.1 * s) * (b ^ 2) ^ (ij.2 * (R - 1 - s)) *
            (((4 : ℤ) ^ e * b ^ 2) ^ (ij.2 * s) - ((3 : ℤ) ^ M_cnt * q0) * q1) := by
              rw [← hstep1]; ring
      _ = (x.choose k : ℤ) * ((b ^ 2) ^ (ij.2 * (R - 1)) * (1 + 3 * (cStep s : ℤ)) ^ x) -
            (3 : ℤ) ^ M_cnt * ((x.choose k : ℤ) * 4 ^ (ij.1 * s) * (b ^ 2) ^ (ij.2 * (R - 1 - s)) * q1 * q0) := by
              linear_combination (x.choose k : ℤ) * h4x
      _ = (b ^ 2) ^ (ij.2 * (R - 1)) * (x.choose k : ℤ) *
            (∑ m ∈ Finset.range M_cnt, (x.choose m : ℤ) * (3 * (cStep s : ℤ)) ^ m) +
            (3 : ℤ) ^ M_cnt *
              (-(x.choose k : ℤ) * 4 ^ (ij.1 * s) * (b ^ 2) ^ (ij.2 * (R - 1 - s)) * q1 * q0 +
                (b ^ 2) ^ (ij.2 * (R - 1)) * (x.choose k : ℤ) * qb) := by
              rw [hstep2]; ring
  let optAll : Finset (Option ℕ) := ((Finset.range (K + M_cnt)).image some) ∪ {none}
  have hexp := det_expand_cols_int T (fun _ => optAll)
    (fun col o => match o with | some t => coeffFn col t | none => (3 : ℤ) ^ M_cnt)
    (fun col o => match o with | some t => baseVec t | none => remVec col)
    A (fun col _ => hcol_decomp col)
  have hcol_s0 : ∀ (t : ℕ) (ht : t < K), (fun idx => A idx ⟨t * R, by nlinarith⟩) = baseVec t := by
    intro t _; ext idx
    dsimp only [A, threeAdicLaurentMatrix, Matrix.of_apply, baseVec]
    rw [Nat.mul_div_cancel t hR_pos, Nat.mul_mod_left t R]; simp [mul_comm]
  have hdvd_det : (3 : ℤ) ^ (M_cnt * (M_cnt + 1) / 2) ∣ A.det := by
    rw [hexp]; refine Finset.dvd_sum fun f _ => ?_
    set Mf : Matrix (Fin (K * R)) (Fin (K * R)) ℤ :=
      Matrix.of fun idx j => if j ∈ T then (match f j with | some t => baseVec t | none => remVec j) idx else A idx j
    by_cases hzero : Mf.det = 0
    · rw [hzero, mul_zero]; exact dvd_zero _
    · have hge_K : ∀ j ∈ T, ∀ t : ℕ, f j = some t → K ≤ t := by
        intro j hj t hft; by_contra hlt; push Not at hlt
        let j₀ : Fin (K * R) := ⟨t * R, by nlinarith⟩
        have hj0_notT : j₀ ∉ T := by simp [T, j₀, Nat.mul_mod_left]
        exact hzero (Matrix.det_zero_of_column_eq (i := j) (j := j₀)
          (fun heq => hj0_notT (heq ▸ hj)) fun idx => by
          dsimp only [Mf, Matrix.of_apply]; simp only [hj, hj0_notT, ↓reduceIte, hft]
          exact (congrFun (hcol_s0 t hlt) idx).symm)
      have hsome_inj : ∀ j₁ ∈ T, ∀ j₂ ∈ T, ∀ t : ℕ, f j₁ = some t → f j₂ = some t → j₁ = j₂ := by
        intro j₁ h1 j₂ h2 t hf1 hf2; by_contra hne
        exact hzero (Matrix.det_zero_of_column_eq hne fun idx => by
          dsimp only [Mf, Matrix.of_apply]; simp only [h1, h2, ↓reduceIte, hf1, hf2])
      let T_s := T.filter fun j => (f j).isSome
      let T_n := T.filter fun j => ¬ (f j).isSome
      have hsplit_prod : ∏ j ∈ T, (match f j with | some t => coeffFn j t | none => (3 : ℤ) ^ M_cnt) =
          (∏ j ∈ T_s, (match f j with | some t => coeffFn j t | none => (3 : ℤ) ^ M_cnt)) *
          (∏ j ∈ T_n, (3 : ℤ) ^ M_cnt) := by
        rw [← Finset.prod_filter_mul_prod_filter_not T (fun j => (f j).isSome)]
        congr 1; refine Finset.prod_congr rfl fun j hj => ?_
        cases hfj : f j with
        | none => rfl
        | some _ => exfalso; exact (Finset.mem_filter.mp hj).2 (by simp [hfj])
      have hdvd_coeff : ∀ j ∈ T, ∀ t : ℕ, K ≤ t → (3 : ℤ) ^ (t - K + 1) ∣ coeffFn j t := by
        intro j _ t hKt; dsimp only [coeffFn]
        have hk_lt : j.val / R < K := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt (Nat.mul_comm K R))
        refine Finset.dvd_sum fun m _ => ?_
        split_ifs with ht
        · have hle_m : t - K + 1 ≤ m := by have := (Finset.mem_Icc.mp ht).2; omega
          exact dvd_mul_of_dvd_right (by rw [mul_pow]; exact dvd_mul_of_dvd_left (pow_dvd_pow (3 : ℤ) hle_m) _) _
        · exact dvd_zero _
      let wVal : Fin (K * R) → ℕ := fun j => match f j with | some t => t - K + 1 | none => 0
      have hdvd_Ts : (3 : ℤ) ^ (∑ j ∈ T_s, wVal j) ∣
          ∏ j ∈ T_s, (match f j with | some t => coeffFn j t | none => (3 : ℤ) ^ M_cnt) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_dvd_prod_of_dvd _ _ fun j hj => ?_
        have hjT : j ∈ T := (Finset.mem_filter.mp hj).1
        cases hfj : f j with
        | none => have hm := (Finset.mem_filter.mp hj).2; rw [hfj] at hm; simp at hm
        | some t => dsimp only [wVal]; rw [hfj]; exact hdvd_coeff j hjT t (hge_K j hjT t hfj)
      let S_w : Finset ℕ := T_s.image wVal
      have hinj_w : Set.InjOn wVal ↑T_s := by
        intro j₁ h1 j₂ h2 heq
        have hj1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1
        have hj2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1
        cases hf1 : f j₁ with
        | none => have hm := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2; rw [hf1] at hm; simp at hm
        | some t₁ =>
          cases hf2 : f j₂ with
          | none => have hm := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2; rw [hf2] at hm; simp at hm
          | some t₂ =>
            dsimp only [wVal] at heq; rw [hf1, hf2] at heq; dsimp only at heq
            have ht1 := hge_K j₁ hj1 t₁ hf1; have ht2 := hge_K j₂ hj2 t₂ hf2
            have hteq : t₁ = t₂ := by omega
            subst hteq
            exact hsome_inj j₁ hj1 j₂ hj2 t₁ hf1 hf2
      have htri_s : T_s.card * (T_s.card + 1) / 2 ≤ ∑ j ∈ T_s, wVal j := by
        have himg_sum : ∑ x ∈ S_w, x = ∑ j ∈ T_s, wVal j :=
          Finset.sum_image (f := id) (fun x hx y hy h => hinj_w hx hy h)
        rw [← Finset.card_image_of_injOn hinj_w, ← himg_sum]
        refine card_sum_ge_tri S_w fun x hx => ?_
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        cases hfj : f j with
        | none => have hm := (Finset.mem_filter.mp hj).2; rw [hfj] at hm; simp at hm
        | some t => have := hge_K j (Finset.mem_filter.mp hj).1 t hfj; dsimp only [wVal]; rw [hfj]; dsimp only; omega
      have hcard_add : T_s.card + T_n.card = M_cnt := by
        rw [← hT_card]; exact Finset.card_filter_add_card_filter_not (s := T) (p := fun j => (f j).isSome)
      have htri_all : M_cnt * (M_cnt + 1) / 2 ≤ (∑ j ∈ T_s, wVal j) + T_n.card * M_cnt := by
        have h1 := tri_plus_rem_ge_tri (t := T_s.card) (M := M_cnt) (E := M_cnt) (by omega) le_rfl
        rw [show M_cnt - T_s.card = T_n.card by omega] at h1; omega
      rw [hsplit_prod, show (∏ j ∈ T_n, (3 : ℤ) ^ M_cnt) = (3 : ℤ) ^ (T_n.card * M_cnt) by
        rw [Finset.prod_const, ← pow_mul, mul_comm]]
      exact dvd_mul_of_dvd_left
        ((pow_dvd_pow (3 : ℤ) htri_all).trans (by rw [pow_add]; exact mul_dvd_mul hdvd_Ts dvd_rfl)) _
  have hdvd_nat : 3 ^ (M_cnt * (M_cnt + 1) / 2) ∣ A.det.natAbs := by
    simpa [Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdvd_det
  rw [Nat.padicValNat_def]
  exact (Nat.pow_dvd_iff_le_multiplicity (by decide : 3 ≠ 1) (Int.natAbs_ne_zero.mpr hdet)).mp hdvd_nat

/-- Real-valued Leibniz upper bound on `threeAdicLaurentMatrix`. -/
lemma threeAdicLaurentMatrix_arch_upper_real {e K R L₁ L₂ H : ℕ} {b a : ℤ}
    (hK : 1 ≤ K) (hR : 1 ≤ R) (hb_lt : b.natAbs < 3 ^ H) (ha_lt : a.natAbs < 3 ^ H)
    (rows : Fin (K * R) → ℕ × ℕ)
    (hrows : ∀ idx, (rows idx).1 ≤ L₁ ∧ (rows idx).2 ≤ L₂) :
    ((threeAdicLaurentMatrix e b a K R rows).det.natAbs : ℝ) ≤
      ((K * R).factorial : ℝ) *
        ((3 * max (((L₁ + L₂ * e : ℕ) : ℝ) / (K : ℝ)) 1) ^ K *
          (4 : ℝ) ^ (L₁ * (R - 1)) * ((3 : ℝ) ^ (2 * H)) ^ (L₂ * (R - 1))) ^ (K * R) := by
  refine abs_det_le_factorial_mul_pow_real _ (by positivity) fun idx col => ?_
  dsimp only [threeAdicLaurentMatrix, Matrix.of_apply]
  have ⟨hi, hj⟩ := hrows idx
  have hs_lt : col.val % R < R := Nat.mod_lt col.val (by omega)
  have hk_le : col.val / R ≤ K := (Nat.div_lt_of_lt_mul (lt_of_lt_of_eq col.isLt (Nat.mul_comm K R))).le
  have hc_le := nat_choose_le_three_mul_max_pow (by nlinarith : (rows idx).1 + (rows idx).2 * e ≤ L₁ + L₂ * e) hk_le hK
  have h4_le : (4 : ℝ) ^ ((rows idx).1 * (col.val % R)) ≤ (4 : ℝ) ^ (L₁ * (R - 1)) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hi (by omega))
  have hba_le : ((a.natAbs ^ 2) ^ ((rows idx).2 * (col.val % R)) *
        (b.natAbs ^ 2) ^ ((rows idx).2 * (R - 1 - col.val % R)) : ℝ) ≤
      ((3 : ℝ) ^ (2 * H)) ^ (L₂ * (R - 1)) := by
    have hsq_a : (a.natAbs : ℝ) ^ 2 ≤ (3 : ℝ) ^ (2 * H) := by
      rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast ha_lt.le) 2
    have hsq_b : (b.natAbs : ℝ) ^ 2 ≤ (3 : ℝ) ^ (2 * H) := by
      rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hb_lt.le) 2
    calc ((a.natAbs : ℝ) ^ 2) ^ ((rows idx).2 * (col.val % R)) *
            ((b.natAbs : ℝ) ^ 2) ^ ((rows idx).2 * (R - 1 - col.val % R))
        ≤ ((3 : ℝ) ^ (2 * H)) ^ ((rows idx).2 * (col.val % R)) *
            ((3 : ℝ) ^ (2 * H)) ^ ((rows idx).2 * (R - 1 - col.val % R)) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hsq_a _) (pow_le_pow_left₀ (by positivity) hsq_b _) (by positivity) (by positivity)
      _ = ((3 : ℝ) ^ (2 * H)) ^ ((rows idx).2 * (R - 1)) := by
          rw [← pow_add]; congr 1; rw [← mul_add]; congr 1; omega
      _ ≤ ((3 : ℝ) ^ (2 * H)) ^ (L₂ * (R - 1)) :=
          pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Nat.mul_le_mul_right _ hj)
  have hna : (((((rows idx).1 + (rows idx).2 * e).choose (col.val / R) : ℤ) *
        4 ^ ((rows idx).1 * (col.val % R)) *
        (a ^ 2) ^ ((rows idx).2 * (col.val % R)) *
        (b ^ 2) ^ ((rows idx).2 * (R - 1 - col.val % R))).natAbs : ℝ) =
      (((rows idx).1 + (rows idx).2 * e).choose (col.val / R) : ℝ) *
        (4 : ℝ) ^ ((rows idx).1 * (col.val % R)) *
        (((a.natAbs : ℝ) ^ 2) ^ ((rows idx).2 * (col.val % R)) *
          ((b.natAbs : ℝ) ^ 2) ^ ((rows idx).2 * (R - 1 - col.val % R))) := by
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; push_cast; ring
  rw [hna]
  exact mul_le_mul (mul_le_mul hc_le h4_le (by positivity) (by positivity)) hba_le (by positivity) (by positivity)


end

end CollatzAnalytic.ThreeAdicLaurentDetValuationBase

/- APAF Bioinformatics | ThreeAdicLaurentDetValuationBase.lean | Approved | 2026-12-20 -/
