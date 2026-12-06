/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.PadicBivariateZeroGrid

namespace CollatzAnalytic.PadicTwoLogUnconditional

open scoped BigOperators Classical
open Polynomial Matrix
open CollatzLean
open CollatzAnalytic.AsyncSmoothDetFloor
open CollatzAnalytic.PadicPrimeGrowth
open CollatzAnalytic.MultiPrimeTransferExclusion
open CollatzAnalytic.SturmianDiscrepancyCycles

/-! ### 4(a) Linear Dependence from Vanishing Minors -/

private lemma linearIndependent_exists_nonvanishing_minor {α : Type*} :
    ∀ (m : ℕ) (f : Fin m → α → ℚ), LinearIndependent ℚ f →
      ∃ rows : Fin m → α, (Matrix.of fun i j => f j (rows i)).det ≠ 0
  | 0, _, _ => ⟨fun i => Fin.elim0 i, by simp⟩
  | m + 1, f, hf => by
    let f' : Fin m → α → ℚ := fun j => f j.castSucc
    have hf' : LinearIndependent ℚ f' := hf.comp Fin.castSucc (Fin.castSucc_injective m)
    obtain ⟨rows', hrows'⟩ := linearIndependent_exists_nonvanishing_minor m f' hf'
    by_contra hnone
    push Not at hnone
    let c : Fin (m + 1) → ℚ := fun j =>
      (-1 : ℚ) ^ (m + j.val) *
        ((Matrix.of fun (i : Fin m) (k : Fin (m + 1)) => f k (rows' i)).submatrix id j.succAbove).det
    have hc_last : c (Fin.last m) ≠ 0 := by
      have hsub : ((Matrix.of fun (i : Fin m) (k : Fin (m + 1)) => f k (rows' i)).submatrix
          id (Fin.last m).succAbove) = Matrix.of fun i j => f' j (rows' i) := by
        ext i j; simp [f']
      dsimp only [c]
      rw [hsub]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hrows'
    have hsum_zero : ∑ j : Fin (m + 1), c j • f j = 0 := by
      ext a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      let snocA : Fin (m + 1) → α := Fin.snoc (α := fun _ => α) rows' a
      let Ma : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
        Matrix.of fun i j => f j (snocA i)
      have hdet0 : Ma.det = 0 := hnone snocA
      rw [Matrix.det_succ_row Ma (Fin.last m)] at hdet0
      have hmatch : (∑ j : Fin (m + 1),
          (-1 : ℚ) ^ ((Fin.last m : ℕ) + (j : ℕ)) * Ma (Fin.last m) j *
            (Ma.submatrix (Fin.last m).succAbove j.succAbove).det) =
          ∑ j : Fin (m + 1), c j * f j a := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsub : Ma.submatrix (Fin.last m).succAbove j.succAbove =
            (Matrix.of fun (i : Fin m) (k : Fin (m + 1)) => f k (rows' i)).submatrix id j.succAbove := by
          ext i k
          simp [Ma, snocA, Fin.succAbove_last, Fin.snoc_castSucc]
        rw [hsub]
        simp only [Ma, snocA, Matrix.of_apply, Fin.snoc_last, Fin.val_last, c]
        ring
      rw [hmatch] at hdet0
      exact hdet0
    have h0 := congrArg (fun l => l (Fin.last m))
      ((linearIndependent_iff.mp hf) (Finsupp.onFinset Finset.univ c fun _ _ => Finset.mem_univ _)
        (by simpa [Finsupp.linearCombination_apply] using hsum_zero))
    exact hc_last (by simpa using h0)


/-! ### 4(d) Parameter Selection & Unconditional `HasPadicTwoLogBound` -/

lemma exists_nonvanishing_minor_of_params
    (p S₀ A₀ K R L : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hcop : Nat.Coprime S₀ A₀) (hLS : L < S₀) (hA0 : 1 ≤ A₀)
    (hK : 1 ≤ K) (hR : 4 ≤ R)
    (hgrid_big : zeroBound L (K - 1) (R - 1) < (L + 1) ^ 2) :
    ∃ rows : Fin (K * R) → ℕ × ℕ,
      (∀ idx, (rows idx).1 ≤ L ∧ (rows idx).2 ≤ L) ∧
      (laurentInterpMatrix S₀ A₀ (p - 1) K R rows).det ≠ 0 := by
  let Grid := (Finset.range (L + 1)) ×ˢ (Finset.range (L + 1))
  let α := {ij : ℕ × ℕ // ij ∈ Grid}
  let u₁ : ℚ := ((2 ^ (p - 1) : ℕ) : ℚ)
  let u₂ : ℚ := ((3 ^ (p - 1) : ℕ) : ℚ)
  let colsFn : Fin (K * R) → α → ℚ := fun col ij =>
    let k := col.val / R
    let r := col.val % R
    (((ij.1.1 * A₀ + ij.1.2 * S₀).choose k : ℕ) : ℚ) * (u₁ ^ ij.1.1 * u₂ ^ ij.1.2) ^ r
  by_cases hlin : LinearIndependent ℚ colsFn
  · obtain ⟨rows_sub, hrows_det⟩ := linearIndependent_exists_nonvanishing_minor (K * R) colsFn hlin
    let rows : Fin (K * R) → ℕ × ℕ := fun idx => (rows_sub idx).1
    refine ⟨rows, fun idx => ?_, fun hdet0 => hrows_det ?_⟩
    · have hmem := Finset.mem_product.mp (rows_sub idx).2
      simp only [Finset.mem_range] at hmem
      exact ⟨Nat.lt_succ_iff.mp hmem.1, Nat.lt_succ_iff.mp hmem.2⟩
    · have hmat : (Matrix.of fun idx col => colsFn col (rows_sub idx)) =
          (laurentInterpMatrix S₀ A₀ (p - 1) K R rows).map (Int.castRingHom ℚ) := by
        ext idx col
        simp only [Matrix.of_apply, colsFn, Matrix.map_apply, Int.coe_castRingHom,
          laurentInterpMatrix, Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Nat.cast_mul,
          u₁, u₂, rows]
        rw [pow_mul, pow_mul]
        push_cast
        rfl
      rw [hmat]
      change ((Int.castRingHom ℚ).mapMatrix (laurentInterpMatrix S₀ A₀ (p - 1) K R rows)).det = 0
      rw [← RingHom.map_det, hdet0, map_zero]
  · exfalso
    rw [Fintype.not_linearIndependent_iff] at hlin
    rcases hlin with ⟨c, hsum, col₀, hc0⟩
    have hR_pos : 0 < R := by omega
    let cKR : ℕ → ℕ → ℚ := fun k r =>
      if h : k < K ∧ r < R then c ⟨k * R + r, by nlinarith⟩ else 0
    let P : BivPoly := ∑ r ∈ Finset.range R,
      C (∑ k ∈ Finset.range K, C (cKR k r) * binomPoly k) * (X : BivPoly) ^ r
    have hP_coeff : ∀ r < R, P.coeff r = ∑ k ∈ Finset.range K, C (cKR k r) * binomPoly k := by
      intro r hr
      dsimp only [P]
      rw [poly_sum_coeff]
      simp only [coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single r]
      · simp
      · intro b _ hbr; simp [hbr.symm]
      · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr hr)
    have hP_ne : P ≠ 0 := by
      let r₀ := col₀.val % R
      let k₀ := col₀.val / R
      have hr0 : r₀ < R := Nat.mod_lt col₀.val hR_pos
      have hk0 : k₀ < K := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq col₀.isLt (Nat.mul_comm K R))
      have hcKR0 : cKR k₀ r₀ ≠ 0 := by
        dsimp only [cKR]
        split_ifs with hkr
        · have hcol_eq : (⟨k₀ * R + r₀, by nlinarith⟩ : Fin (K * R)) = col₀ := by
            ext
            dsimp [k₀, r₀]
            rw [mul_comm, Nat.div_add_mod]
          convert hc0 using 1
          exact congrArg c hcol_eq
        · exact False.elim (hkr ⟨hk0, hr0⟩)
      let Sk := (Finset.range K).filter fun k => cKR k r₀ ≠ 0
      have hSk_ne : Sk.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk0, hcKR0⟩⟩
      let kmax := Sk.max' hSk_ne
      have hkmax_mem := Finset.max'_mem Sk hSk_ne
      have hkmax_spec := Finset.mem_filter.mp hkmax_mem
      have hkmax_max : ∀ k ∈ Sk, k ≤ kmax := fun k hk => Finset.le_max' Sk k hk
      have hcoeff_top : (P.coeff r₀).coeff kmax ≠ 0 := by
        rw [hP_coeff r₀ hr0, poly_sum_coeff]
        have hsum_single : (∑ k ∈ Finset.range K, (C (cKR k r₀) * binomPoly k).coeff kmax) =
            cKR kmax r₀ * (kmax.factorial : ℚ)⁻¹ := by
          rw [Finset.sum_eq_single kmax]
          · rw [coeff_C_mul, binomPoly_coeff_self]
          · intro k hk hkne
            rw [coeff_C_mul]
            rcases lt_or_gt_of_ne hkne with hlt | hgt
            · rw [coeff_eq_zero_of_natDegree_lt (by rw [binomPoly_natDegree]; exact hlt), mul_zero]
            · have hk_not : k ∉ Sk := fun hmem => by have := hkmax_max k hmem; omega
              have hck0 : cKR k r₀ = 0 := by
                by_contra hne
                exact hk_not (Finset.mem_filter.mpr ⟨hk, hne⟩)
              rw [hck0, zero_mul]
          · intro hmem; exfalso; exact hmem hkmax_spec.1
        rw [hsum_single]
        exact mul_ne_zero hkmax_spec.2 (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero kmax)))
      intro hP0
      apply hcoeff_top
      rw [hP0, coeff_zero, coeff_zero]
    have hP_degY : P.natDegree ≤ R - 1 := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun r hr => ?_
      dsimp only [P]
      rw [poly_sum_coeff]
      refine Finset.sum_eq_zero fun b hb => ?_
      simp only [coeff_C_mul_X_pow]
      have hbr : b ≠ r := by
        have := Finset.mem_range.mp hb
        omega
      simp [hbr.symm]
    have hP_degX : degX P ≤ K - 1 := by
      refine Finset.sup_le fun r _ => ?_
      by_cases hr : r < R
      · rw [hP_coeff r hr]
        refine le_trans (natDegree_sum_le _ _) (Finset.sup_le fun k hk => ?_)
        refine le_trans natDegree_mul_le ?_
        rw [natDegree_C, zero_add, binomPoly_natDegree]
        have := Finset.mem_range.mp hk
        omega
      · have h0 : P.coeff r = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h0, natDegree_zero]
        exact Nat.zero_le _
    have hvanish : ∀ ij ∈ Grid, evalXY P ((ij.1 * A₀ + ij.2 * S₀ : ℕ) : ℚ) (u₁ ^ ij.1 * u₂ ^ ij.2) = 0 := by
      intro ij hij
      have hsum_ij := congrFun hsum ⟨ij, hij⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsum_ij
      have hev_P : evalXY P ((ij.1 * A₀ + ij.2 * S₀ : ℕ) : ℚ) (u₁ ^ ij.1 * u₂ ^ ij.2) =
          ∑ col : Fin (K * R), c col * colsFn col ⟨ij, hij⟩ := by
        have heval_sum : ∀ (s : Finset ℕ) (f : ℕ → BivPoly) (x y : ℚ),
            evalXY (∑ m ∈ s, f m) x y = ∑ m ∈ s, evalXY (f m) x y := by
          intro s f x y
          simp only [evalXY, Polynomial.map_sum]
          change (evalRingHom y) (∑ m ∈ s, (f m).map (evalRingHom x)) = _
          rw [map_sum]
          rfl
        dsimp only [P]
        rw [heval_sum]
        have hterm_r : ∀ r ∈ Finset.range R,
            evalXY (C (∑ k ∈ Finset.range K, C (cKR k r) * binomPoly k) * (X : BivPoly) ^ r)
              ((ij.1 * A₀ + ij.2 * S₀ : ℕ) : ℚ) (u₁ ^ ij.1 * u₂ ^ ij.2) =
            ∑ k ∈ Finset.range K, cKR k r *
              (((ij.1 * A₀ + ij.2 * S₀).choose k : ℕ) : ℚ) * (u₁ ^ ij.1 * u₂ ^ ij.2) ^ r := by
          intro r _
          rw [evalXY_mul, evalXY_C]
          have hY : evalXY ((X : BivPoly) ^ r : BivPoly) ((ij.1 * A₀ + ij.2 * S₀ : ℕ) : ℚ) (u₁ ^ ij.1 * u₂ ^ ij.2) =
              (u₁ ^ ij.1 * u₂ ^ ij.2) ^ r := by
            simp [evalXY]
          rw [hY]
          change (evalRingHom ((ij.1 * A₀ + ij.2 * S₀ : ℕ) : ℚ))
              (∑ k ∈ Finset.range K, C (cKR k r) * binomPoly k) * _ = _
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          change ((C (cKR k r) * binomPoly k).eval ((ij.1 * A₀ + ij.2 * S₀ : ℕ) : ℚ)) * _ = _
          rw [eval_mul, eval_C, eval_binomPoly_nat, mul_assoc]
        rw [Finset.sum_congr rfl hterm_r]
        rw [Finset.sum_comm]
        -- Reindex Fin K × Fin R to Fin (K * R)
        have hkr_sum : (∑ k ∈ Finset.range K, ∑ r ∈ Finset.range R,
            cKR k r * (((ij.1 * A₀ + ij.2 * S₀).choose k : ℕ) : ℚ) * (u₁ ^ ij.1 * u₂ ^ ij.2) ^ r) =
            ∑ col : Fin (K * R), c col * colsFn col ⟨ij, hij⟩ := by
          rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_congr rfl fun k _ => Fin.sum_univ_eq_sum_range _ R]
          rw [← Finset.sum_product']
          refine Finset.sum_bij (fun (kr : Fin K × Fin R) _ =>
              (⟨kr.1.val * R + kr.2.val, by have := kr.1.isLt; have := kr.2.isLt; nlinarith⟩ : Fin (K * R)))
            ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro ⟨k₁, r₁⟩ _ ⟨k₂, r₂⟩ _ heq
            have hv := congrArg Fin.val heq
            dsimp at hv
            have hk_eq : k₁ = k₂ := Fin.ext (by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hlt <;> nlinarith [r₁.isLt, r₂.isLt])
            have hr_eq : r₁ = r₂ := Fin.ext (by
              have h1 : k₁.val = k₂.val := congrArg Fin.val hk_eq
              nlinarith [r₁.isLt, r₂.isLt])
            exact Prod.ext hk_eq hr_eq
          · intro col _
            have hdiv : col.val / R < K := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq col.isLt (Nat.mul_comm K R))
            have hmod : col.val % R < R := Nat.mod_lt col.val hR_pos
            refine ⟨(⟨col.val / R, hdiv⟩, ⟨col.val % R, hmod⟩), Finset.mem_univ _, ?_⟩
            ext; dsimp; rw [mul_comm, Nat.div_add_mod]
          · intro ⟨k, r⟩ _
            have hkr : k.val < K ∧ r.val < R := ⟨k.isLt, r.isLt⟩
            have hdiv : (k.val * R + r.val) / R = k.val := by
              rw [add_comm, Nat.mul_comm k.val R, Nat.add_mul_div_left _ _ hR_pos,
                Nat.div_eq_of_lt r.isLt, zero_add]
            have hmod : (k.val * R + r.val) % R = r.val := by
              rw [add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
            dsimp only [cKR, colsFn]
            split_ifs
            rw [hdiv, hmod]
            ring
        exact hkr_sum
      rw [hev_P, hsum_ij]
    have hzero_all : (gridZeroSet L S₀ A₀ u₁ u₂ P).card = (L + 1) ^ 2 := by
      have heq_grid : gridZeroSet L S₀ A₀ u₁ u₂ P = Grid := by
        ext ij
        simp only [gridZeroSet, Finset.mem_filter]
        exact ⟨fun h => h.1, fun h => ⟨h, hvanish ij h⟩⟩
      rw [heq_grid]
      simp [Grid, Finset.card_product, sq]
    dsimp only [u₁, u₂] at hzero_all
    have hzb := gridZeroSet_bound_strong hp hp5 hcop hLS hA0 (degX P + P.natDegree) P hP_ne le_rfl
    have hzb_mono : zeroBound L (degX P) P.natDegree ≤ zeroBound L (K - 1) (R - 1) := by
      dsimp only [zeroBound]
      set s1 := Nat.sqrt (8 * (L + 1) ^ 2 * degX P * P.natDegree)
      set s2 := Nat.sqrt (8 * (L + 1) ^ 2 * (K - 1) * (R - 1))
      have hsq : s1 ≤ s2 :=
        Nat.sqrt_le_sqrt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hP_degX) hP_degY)
      have h1 : degX P ≤ K - 1 := hP_degX
      have h2 : P.natDegree ≤ R - 1 := hP_degY
      have h3 : P.natDegree * (L + 1) ≤ (R - 1) * (L + 1) := Nat.mul_le_mul_right _ h2
      omega
    omega

private lemma fact_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    have hpow : n ^ n ≤ (n + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ n) n
    exact Nat.mul_le_mul_left (n + 1) (le_trans ih hpow)

lemma real_log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hlog : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← hsq, Real.log_pow]
    push_cast; rfl
  have hle : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs_pos
  linarith

lemma real_log_five_gt_one : (1 : ℝ) < Real.log 5 := by
  have hexp : Real.exp 1 < 5 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) hexp

private lemma real_log_six_lt_eight_seventh_log_five :
    Real.log 6 < (8 / 7 : ℝ) * Real.log 5 := by
  have hpow : ((6 : ℝ) ^ 7) < (5 : ℝ) ^ 8 := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma padicValNat_coprime_rhs_bound
    (p S₀ A₀ K L R : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hAS0 : A₀ ≤ S₀) (hS0_ge2 : 2 ≤ S₀)
    (hK_eq : K = 144 * p ^ 2 * R) (hL_eq : L = 36 * p * R)
    (hR_ge_min : 20000000 * p ≤ R)
    (hR_ge_log : 20 * Real.log (S₀ : ℝ) ≤ (R : ℝ)) :
    (K * R : ℝ) * Real.log ((K * R : ℕ) : ℝ) +
      (K * R : ℝ) * ((K : ℝ) * Real.log ((L * (A₀ + S₀) : ℕ) : ℝ) +
        (((p - 1) * L * R : ℕ) : ℝ) * Real.log 6) <
      (49 / 128 : ℝ) * (144 * (p : ℝ) ^ 2) ^ 2 * (R : ℝ) ^ 4 * Real.log (p : ℝ) := by
  have hK_pos_N : 1 ≤ K := by rw [hK_eq]; nlinarith
  have hL_pos_N : 1 ≤ L := by rw [hL_eq]; nlinarith
  have hR_pos_N : 1 ≤ R := by omega
  have hK_pos_R : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos_N
  have hL_pos_R : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos_N
  have hR_pos_R : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos_N
  have hS0_pos_R : (0 : ℝ) < (S₀ : ℝ) := by exact_mod_cast (by omega : 0 < S₀)
  have hAS_pos_R : (0 : ℝ) < (A₀ : ℝ) + (S₀ : ℝ) := by positivity
  have hp_pos_R : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlogp_gt : (1 : ℝ) < Real.log (p : ℝ) :=
    lt_of_lt_of_le real_log_five_gt_one (Real.log_le_log (by norm_num) (by exact_mod_cast hp5))
  have hlog6_lt : Real.log 6 < (8 / 7 : ℝ) * Real.log (p : ℝ) :=
    lt_of_lt_of_le real_log_six_lt_eight_seventh_log_five
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by exact_mod_cast hp5)) (by norm_num))
  have hterm1 : (K * R : ℝ) * Real.log ((K * R : ℕ) : ℝ) ≤ 3456 * (p : ℝ) ^ 3 * (R : ℝ) ^ 3 := by
    have hsqrt_KR : Real.sqrt ((K * R : ℕ) : ℝ) = 12 * (p : ℝ) * (R : ℝ) := by
      have hsq : ((K * R : ℕ) : ℝ) = (12 * (p : ℝ) * (R : ℝ)) ^ 2 := by
        rw [hK_eq]; push_cast; ring
      rw [hsq, Real.sqrt_sq (by positivity)]
    have hl := real_log_le_two_sqrt
      (show (0 : ℝ) < ((K * R : ℕ) : ℝ) by exact_mod_cast Nat.mul_pos hK_pos_N hR_pos_N)
    rw [hsqrt_KR] at hl
    have hKR_eq : (K * R : ℝ) = 144 * (p : ℝ) ^ 2 * (R : ℝ) ^ 2 := by
      rw [hK_eq]; push_cast; ring
    calc (K * R : ℝ) * Real.log ((K * R : ℕ) : ℝ)
        ≤ (144 * (p : ℝ) ^ 2 * (R : ℝ) ^ 2) * (2 * (12 * (p : ℝ) * (R : ℝ))) := by
          rw [hKR_eq]; exact mul_le_mul_of_nonneg_left hl (by positivity)
      _ = 3456 * (p : ℝ) ^ 3 * (R : ℝ) ^ 3 := by ring
  have hterm2 : (K * R : ℝ) * ((K : ℝ) * Real.log ((L * (A₀ + S₀) : ℕ) : ℝ)) ≤
      72000 * 144 ^ 2 * (p : ℝ) ^ 5 * (R : ℝ) ^ 3 +
        (1 / 1000 : ℝ) * 144 ^ 2 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4 +
        (1 / 20 : ℝ) * 144 ^ 2 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4 := by
    have hAS_le : ((L * (A₀ + S₀) : ℕ) : ℝ) ≤ (72 * (p : ℝ) * 1000) * ((R : ℝ) / 1000) * (S₀ : ℝ) := by
      have h1 : A₀ + S₀ ≤ 2 * S₀ := by omega
      have h2 : ((L * (A₀ + S₀) : ℕ) : ℝ) ≤ (L : ℝ) * (2 * (S₀ : ℝ)) := by
        exact_mod_cast Nat.mul_le_mul_left L h1
      have hL_eqR : (L : ℝ) = 36 * (p : ℝ) * (R : ℝ) := by rw [hL_eq]; push_cast; ring
      exact le_trans h2 (le_of_eq (by rw [hL_eqR]; ring))
    have hlog_LA : Real.log ((L * (A₀ + S₀) : ℕ) : ℝ) ≤
        72000 * (p : ℝ) + (R : ℝ) / 1000 + (R : ℝ) / 20 := by
      have hLA_pos : (0 : ℝ) < ((L * (A₀ + S₀) : ℕ) : ℝ) := by
        push_cast; exact mul_pos hL_pos_R hAS_pos_R
      have hlog_mono := Real.log_le_log hLA_pos hAS_le
      have h1_pos : (0 : ℝ) < 72 * (p : ℝ) * 1000 := by positivity
      have h2_pos : (0 : ℝ) < (R : ℝ) / 1000 := by positivity
      rw [Real.log_mul (mul_pos h1_pos h2_pos).ne' hS0_pos_R.ne',
        Real.log_mul h1_pos.ne' h2_pos.ne'] at hlog_mono
      have hlog1 : Real.log (72 * (p : ℝ) * 1000) ≤ 72000 * (p : ℝ) := by
        have := Real.log_le_sub_one_of_pos h1_pos; linarith
      have hlog2 : Real.log ((R : ℝ) / 1000) ≤ (R : ℝ) / 1000 := by
        have := Real.log_le_sub_one_of_pos h2_pos; linarith
      have hlog3 : Real.log (S₀ : ℝ) ≤ (R : ℝ) / 20 := by linarith
      linarith
    have hKKR : (K * R : ℝ) * (K : ℝ) = 144 ^ 2 * (p : ℝ) ^ 4 * (R : ℝ) ^ 3 := by
      rw [hK_eq]; push_cast; ring
    calc (K * R : ℝ) * ((K : ℝ) * Real.log ((L * (A₀ + S₀) : ℕ) : ℝ))
        = 144 ^ 2 * (p : ℝ) ^ 4 * (R : ℝ) ^ 3 * Real.log ((L * (A₀ + S₀) : ℕ) : ℝ) := by
          rw [← hKKR]; ring
      _ ≤ 144 ^ 2 * (p : ℝ) ^ 4 * (R : ℝ) ^ 3 * (72000 * (p : ℝ) + (R : ℝ) / 1000 + (R : ℝ) / 20) :=
          mul_le_mul_of_nonneg_left hlog_LA (by positivity)
      _ = 72000 * 144 ^ 2 * (p : ℝ) ^ 5 * (R : ℝ) ^ 3 +
            (1 / 1000 : ℝ) * 144 ^ 2 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4 +
            (1 / 20 : ℝ) * 144 ^ 2 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4 := by ring
  have hterm3 : (K * R : ℝ) * ((((p - 1) * L * R : ℕ) : ℝ) * Real.log 6) ≤
      (288 / 7 : ℝ) * 144 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4 * Real.log (p : ℝ) := by
    have hp_le : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
    have hK_eqR : (K : ℝ) = 144 * (p : ℝ) ^ 2 * (R : ℝ) := by rw [hK_eq]; push_cast; ring
    have hL_eqR : (L : ℝ) = 36 * (p : ℝ) * (R : ℝ) := by rw [hL_eq]; push_cast; ring
    have hcoef_le : (K * R : ℝ) * (((p - 1) * L * R : ℕ) : ℝ) ≤
        36 * 144 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4 := by
      have h1 : (((p - 1) * L * R : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) * (L : ℝ) * (R : ℝ) := by
        push_cast; ring
      have h2 : (K * R : ℝ) * (((p - 1) * L * R : ℕ) : ℝ) =
          ((p - 1 : ℕ) : ℝ) * (36 * 144 * (p : ℝ) ^ 3 * (R : ℝ) ^ 4) := by
        rw [h1, hK_eqR, hL_eqR]; ring
      rw [h2]
      calc ((p - 1 : ℕ) : ℝ) * (36 * 144 * (p : ℝ) ^ 3 * (R : ℝ) ^ 4)
          ≤ (p : ℝ) * (36 * 144 * (p : ℝ) ^ 3 * (R : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_right hp_le (by positivity)
        _ = 36 * 144 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4 := by ring
    calc (K * R : ℝ) * ((((p - 1) * L * R : ℕ) : ℝ) * Real.log 6)
        = ((K * R : ℝ) * (((p - 1) * L * R : ℕ) : ℝ)) * Real.log 6 := by ring
      _ ≤ (36 * 144 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4) * ((8 / 7 : ℝ) * Real.log (p : ℝ)) :=
          mul_le_mul hcoef_le hlog6_lt.le (Real.log_pos (by norm_num)).le (by positivity)
      _ = (288 / 7 : ℝ) * 144 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4 * Real.log (p : ℝ) := by ring
  set M : ℝ := 144 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4
  have hM_pos : 0 < M := by positivity
  set X : ℝ := M * Real.log (p : ℝ)
  have hX_pos : 0 < X := mul_pos hM_pos (lt_trans zero_lt_one hlogp_gt)
  have hR_min_real : (20000000 : ℝ) * (p : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge_min
  have hp_real : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have hR3_abs : 3456 * (p : ℝ) ^ 3 * (R : ℝ) ^ 3 + 72000 * 144 ^ 2 * (p : ℝ) ^ 5 * (R : ℝ) ^ 3 < 1 * X := by
    have h1 : 3456 * (p : ℝ) ^ 3 * (R : ℝ) ^ 3 ≤ 100 * 144 ^ 2 * (p : ℝ) ^ 5 * (R : ℝ) ^ 3 := by
      have hp2_ge : (25 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith [hp_real]
      have hcoef : (3456 : ℝ) ≤ 100 * 144 ^ 2 * (p : ℝ) ^ 2 := by linarith
      have := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ (p : ℝ) ^ 3 * (R : ℝ) ^ 3)
      linarith
    have h2 : 72100 * 144 ^ 2 * (p : ℝ) ^ 5 * (R : ℝ) ^ 3 < M := by
      calc 72100 * 144 ^ 2 * (p : ℝ) ^ 5 * (R : ℝ) ^ 3
          = (72100 * 144 * (p : ℝ)) * (144 * (p : ℝ) ^ 4 * (R : ℝ) ^ 3) := by ring
        _ < (20000000 * (p : ℝ)) * (144 * (p : ℝ) ^ 4 * (R : ℝ) ^ 3) := by
            refine mul_lt_mul_of_pos_right ?_ (by positivity); linarith
        _ ≤ (R : ℝ) * (144 * (p : ℝ) ^ 4 * (R : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right hR_min_real (by positivity)
        _ = M := by dsimp only [M]; ring
    calc 3456 * (p : ℝ) ^ 3 * (R : ℝ) ^ 3 + 72000 * 144 ^ 2 * (p : ℝ) ^ 5 * (R : ℝ) ^ 3
        ≤ 72100 * 144 ^ 2 * (p : ℝ) ^ 5 * (R : ℝ) ^ 3 := by linarith [h1]
      _ < M := h2
      _ = M * 1 := (mul_one M).symm
      _ < M * Real.log (p : ℝ) := mul_lt_mul_of_pos_left hlogp_gt hM_pos
      _ = 1 * X := by dsimp only [X]; ring
  have hrhs_12 : (1 / 1000 + 1 / 20 : ℝ) * 144 ^ 2 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4 <
      ((1 / 1000 + 1 / 20 : ℝ) * 144) * X := by
    have hpos : 0 < ((1 / 1000 + 1 / 20 : ℝ) * 144) * M := by positivity
    calc (1 / 1000 + 1 / 20 : ℝ) * 144 ^ 2 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4
        = (((1 / 1000 + 1 / 20 : ℝ) * 144) * M) * 1 := by dsimp only [M]; ring
      _ < (((1 / 1000 + 1 / 20 : ℝ) * 144) * M) * Real.log (p : ℝ) :=
          mul_lt_mul_of_pos_left hlogp_gt hpos
      _ = ((1 / 1000 + 1 / 20 : ℝ) * 144) * X := by dsimp only [X]; ring
  have h12_lt : (K * R : ℝ) * Real.log ((K * R : ℕ) : ℝ) +
      (K * R : ℝ) * ((K : ℝ) * Real.log ((L * (A₀ + S₀) : ℕ) : ℝ)) <
      1 * X + ((1 / 1000 + 1 / 20 : ℝ) * 144) * X := by
    have h12_eq : 3456 * (p : ℝ) ^ 3 * (R : ℝ) ^ 3 +
        (72000 * 144 ^ 2 * (p : ℝ) ^ 5 * (R : ℝ) ^ 3 +
          (1 / 1000 : ℝ) * 144 ^ 2 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4 +
          (1 / 20 : ℝ) * 144 ^ 2 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4) =
        (3456 * (p : ℝ) ^ 3 * (R : ℝ) ^ 3 + 72000 * 144 ^ 2 * (p : ℝ) ^ 5 * (R : ℝ) ^ 3) +
          (1 / 1000 + 1 / 20 : ℝ) * 144 ^ 2 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4 := by ring
    exact lt_of_le_of_lt (add_le_add hterm1 hterm2)
      (h12_eq ▸ add_lt_add hR3_abs hrhs_12)
  have hterm3' : (K * R : ℝ) * ((((p - 1) * L * R : ℕ) : ℝ) * Real.log 6) ≤ (288 / 7 : ℝ) * X := by
    have heq : (288 / 7 : ℝ) * 144 * (p : ℝ) ^ 4 * (R : ℝ) ^ 4 * Real.log (p : ℝ) = (288 / 7 : ℝ) * X := by
      dsimp only [X, M]; ring
    exact heq ▸ hterm3
  have hcoef_sum : (1 + (1 / 1000 + 1 / 20) * 144 + 288 / 7 : ℝ) < (49 / 128 : ℝ) * 144 := by norm_num
  have h123 : (K * R : ℝ) * Real.log ((K * R : ℕ) : ℝ) +
      (K * R : ℝ) * ((K : ℝ) * Real.log ((L * (A₀ + S₀) : ℕ) : ℝ) +
        (((p - 1) * L * R : ℕ) : ℝ) * Real.log 6) =
      (K * R : ℝ) * Real.log ((K * R : ℕ) : ℝ) +
      (K * R : ℝ) * ((K : ℝ) * Real.log ((L * (A₀ + S₀) : ℕ) : ℝ)) +
      (K * R : ℝ) * ((((p - 1) * L * R : ℕ) : ℝ) * Real.log 6) := by ring
  calc (K * R : ℝ) * Real.log ((K * R : ℕ) : ℝ) +
        (K * R : ℝ) * ((K : ℝ) * Real.log ((L * (A₀ + S₀) : ℕ) : ℝ) +
          (((p - 1) * L * R : ℕ) : ℝ) * Real.log 6)
      = _ := h123
    _ < (1 * X + ((1 / 1000 + 1 / 20 : ℝ) * 144) * X) + (288 / 7 : ℝ) * X :=
        add_lt_add_of_lt_of_le h12_lt hterm3'
    _ = (1 + (1 / 1000 + 1 / 20) * 144 + 288 / 7 : ℝ) * X := by ring
    _ < ((49 / 128 : ℝ) * 144) * X := mul_lt_mul_of_pos_right hcoef_sum hX_pos
    _ = (49 / 128 : ℝ) * (144 * (p : ℝ) ^ 2) ^ 2 * (R : ℝ) ^ 4 * Real.log (p : ℝ) := by
        dsimp only [X, M]; ring

lemma padicValNat_coprime_contradiction
    (p S₀ A₀ K L R : ℕ) (rows : Fin (K * R) → ℕ × ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hAS0 : A₀ ≤ S₀) (hS0_ge2 : 2 ≤ S₀)
    (hK_eq : K = 144 * p ^ 2 * R) (hL_eq : L = 36 * p * R)
    (hR_ge_8 : 8 ≤ R) (hR_ge_min : 20000000 * p ≤ R)
    (hR_ge_log : 20 * Real.log (S₀ : ℝ) ≤ (R : ℝ))
    (hlow_val : K * (R - 1) * (K * (R - 1) + 1) / 2 ≤
      padicValNat p (laurentInterpMatrix S₀ A₀ (p - 1) K R rows).det.natAbs)
    (hup_det : (laurentInterpMatrix S₀ A₀ (p - 1) K R rows).det.natAbs ≤
      (K * R).factorial * ((L * (A₀ + S₀)) ^ K * 6 ^ ((p - 1) * L * R)) ^ (K * R))
    (hdet_ne : (laurentInterpMatrix S₀ A₀ (p - 1) K R rows).det ≠ 0) : False := by
  set D_abs := (laurentInterpMatrix S₀ A₀ (p - 1) K R rows).det.natAbs
  have hD_pos : 0 < D_abs := Int.natAbs_pos.mpr hdet_ne
  have hp_pow_le : p ^ (K * (R - 1) * (K * (R - 1) + 1) / 2) ≤ D_abs := by
    have : Fact p.Prime := ⟨hp⟩
    have hdvd : p ^ padicValNat p D_abs ∣ D_abs := by
      rw [Nat.padicValNat_def]
      exact (multiplicity_dvd_iff_le hD_pos.ne').mpr le_rfl
    exact le_trans (Nat.pow_le_pow_right hp.pos hlow_val) (Nat.le_of_dvd hD_pos hdvd)
  have hcomb_nat : p ^ (K * (R - 1) * (K * (R - 1) + 1) / 2) ≤
      (K * R) ^ (K * R) * ((L * (A₀ + S₀)) ^ K * 6 ^ ((p - 1) * L * R)) ^ (K * R) :=
    le_trans hp_pow_le (le_trans hup_det (Nat.mul_le_mul_right _ (fact_le_pow_self (K * R))))
  have hK_pos_N : 1 ≤ K := by rw [hK_eq]; nlinarith
  have hL_pos_N : 1 ≤ L := by rw [hL_eq]; nlinarith
  have hcomb_real : ((p : ℝ) ^ (K * (R - 1) * (K * (R - 1) + 1) / 2)) ≤
      ((K * R : ℕ) : ℝ) ^ (K * R) *
        ((((L * (A₀ + S₀) : ℕ) : ℝ) ^ K * (6 : ℝ) ^ ((p - 1) * L * R)) ^ (K * R)) := by
    exact_mod_cast hcomb_nat
  have hK_pos_R : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos_N
  have hL_pos_R : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos_N
  have hAS_pos_R : (0 : ℝ) < (A₀ : ℝ) + (S₀ : ℝ) := by positivity
  have hlog_ineq := Real.log_le_log (by positivity) hcomb_real
  have hlog_lhs : Real.log ((p : ℝ) ^ (K * (R - 1) * (K * (R - 1) + 1) / 2)) =
      ((K * (R - 1) * (K * (R - 1) + 1) / 2 : ℕ) : ℝ) * Real.log (p : ℝ) := Real.log_pow _ _
  have hlog_rhs :
      Real.log (((K * R : ℕ) : ℝ) ^ (K * R) *
        ((((L * (A₀ + S₀) : ℕ) : ℝ) ^ K * (6 : ℝ) ^ ((p - 1) * L * R)) ^ (K * R))) =
      (K * R : ℝ) * Real.log ((K * R : ℕ) : ℝ) +
        (K * R : ℝ) * ((K : ℝ) * Real.log ((L * (A₀ + S₀) : ℕ) : ℝ) +
          (((p - 1) * L * R : ℕ) : ℝ) * Real.log 6) := by
    have h1 : (0 : ℝ) < ((K * R : ℕ) : ℝ) ^ (K * R) := pow_pos (by exact_mod_cast Nat.mul_pos hK_pos_N (by omega)) _
    have hLAS_pos : (0 : ℝ) < ((L * (A₀ + S₀) : ℕ) : ℝ) := by
      push_cast; exact mul_pos hL_pos_R hAS_pos_R
    have h2 : (0 : ℝ) < (((L * (A₀ + S₀) : ℕ) : ℝ) ^ K * (6 : ℝ) ^ ((p - 1) * L * R)) ^ (K * R) :=
      pow_pos (mul_pos (pow_pos hLAS_pos _) (by positivity)) _
    have h3 : (0 : ℝ) < ((L * (A₀ + S₀) : ℕ) : ℝ) ^ K := pow_pos hLAS_pos _
    have h4 : (0 : ℝ) < (6 : ℝ) ^ ((p - 1) * L * R) := by positivity
    rw [Real.log_mul h1.ne' h2.ne', Real.log_pow, Real.log_pow,
      Real.log_mul h3.ne' h4.ne', Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hlog_lhs, hlog_rhs] at hlog_ineq
  have hlhs_exp : (49 / 128 : ℝ) * (144 * (p : ℝ) ^ 2) ^ 2 * (R : ℝ) ^ 4 ≤
      ((K * (R - 1) * (K * (R - 1) + 1) / 2 : ℕ) : ℝ) := by
    have hdiv2 : 2 ∣ K * (R - 1) * (K * (R - 1) + 1) := by
      rcases Nat.even_or_odd (K * (R - 1)) with ⟨m, hm⟩ | ⟨m, hm⟩
      · rw [hm]; exact ⟨m * (m + m + 1), by ring⟩
      · rw [hm]; exact ⟨(2 * m + 1) * (m + 1), by ring⟩
    obtain ⟨q, hq⟩ := hdiv2
    have hq_real : ((K * (R - 1) * (K * (R - 1) + 1) / 2 : ℕ) : ℝ) =
        ((K : ℝ) * ((R : ℝ) - 1) * ((K : ℝ) * ((R : ℝ) - 1) + 1)) / 2 := by
      rw [hq, Nat.mul_div_cancel_left _ (by decide)]
      have hqR : (2 : ℝ) * (q : ℝ) = ((K * (R - 1) * (K * (R - 1) + 1) : ℕ) : ℝ) := by
        exact_mod_cast hq.symm
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ R),
        Nat.cast_one] at hqR
      linarith
    rw [hq_real]
    have hR78 : (7 / 8 : ℝ) * (R : ℝ) ≤ (R : ℝ) - 1 := by
      have : (8 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge_8
      linarith
    have hK_eqR : (K : ℝ) = 144 * (p : ℝ) ^ 2 * (R : ℝ) := by rw [hK_eq]; push_cast; ring
    have hmul_ge : (7 / 8 : ℝ) * (K : ℝ) * (R : ℝ) ≤ (K : ℝ) * ((R : ℝ) - 1) := by nlinarith
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
    calc (49 / 128 : ℝ) * (144 * (p : ℝ) ^ 2) ^ 2 * (R : ℝ) ^ 4
        = ((7 / 8 : ℝ) * (K : ℝ) * (R : ℝ)) ^ 2 / 2 := by rw [hK_eqR]; ring
      _ ≤ ((K : ℝ) * ((R : ℝ) - 1)) ^ 2 / 2 :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmul_ge 2) (by norm_num)
      _ ≤ ((K : ℝ) * ((R : ℝ) - 1) * ((K : ℝ) * ((R : ℝ) - 1) + 1)) / 2 := by
          nlinarith [mul_nonneg hK_pos_R.le (sub_nonneg.mpr hR1)]
  have hlogp_pos : 0 < Real.log (p : ℝ) :=
    lt_trans zero_lt_one (lt_of_lt_of_le real_log_five_gt_one
      (Real.log_le_log (by norm_num) (by exact_mod_cast hp5)))
  have hlhs_bound : (49 / 128 : ℝ) * (144 * (p : ℝ) ^ 2) ^ 2 * (R : ℝ) ^ 4 * Real.log (p : ℝ) ≤
      ((K * (R - 1) * (K * (R - 1) + 1) / 2 : ℕ) : ℝ) * Real.log (p : ℝ) :=
    mul_le_mul_of_nonneg_right hlhs_exp hlogp_pos.le
  have hrhs_bound := padicValNat_coprime_rhs_bound p S₀ A₀ K L R hp hp5 hAS0 hS0_ge2
    hK_eq hL_eq hR_ge_min hR_ge_log
  exact lt_irrefl _ (lt_of_le_of_lt (le_trans hlhs_bound hlog_ineq) hrhs_bound)


end CollatzAnalytic.PadicTwoLogUnconditional
