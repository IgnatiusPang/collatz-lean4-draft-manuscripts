/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
import InvariantFilterSoundness.CarryPolyFoundations
import InvariantFilterSoundness.MahlerMetabelianPartitionRigidity
import InvariantFilterSoundness.BiRadixFrobeniusHankel
import InvariantFilterSoundness.FixedPrimeSetBarrier

/-!
# Kronecker Bounded-Hankel-Rank Rationality Core (`HankelKroneckerRankCore`)

Core Hankel-matrix / power-series shift definitions and Theorem 13
(`kronecker_bounded_hankel_rank_iff_rational_series`) over arbitrary fields.
-/

namespace InvariantFilterSoundness

open scoped BigOperators
open Polynomial Matrix

/-- Generalised `r × r` Hankel submatrix `H_{i, j} = a(N₀ + rows i + cols j)`. -/
def genHankelMatrix {F : Type*} (a : ℕ → F) (N₀ r : ℕ) (rows cols : Fin r → ℕ) :
    Matrix (Fin r) (Fin r) F :=
  Matrix.of fun i j => a (N₀ + rows i + cols j)

/-- Bounded `(N₀, r)` Hankel rank: every `(r + 1) × (r + 1)` Hankel minor starting at `≥ N₀`
vanishes identically. -/
def HasBoundedHankelRank {F : Type*} [CommRing F] (a : ℕ → F) (N₀ r : ℕ) : Prop :=
  ∀ rows cols : Fin (r + 1) → ℕ, (genHankelMatrix a N₀ (r + 1) rows cols).det = 0

/-- Foil `F2` (`d = 5`) rational indicator `foilChi5 n = 1` iff `n ≥ 1` and `5 ∣ n`. -/
def foilChi5 (n : ℕ) : ℕ :=
  if n = 0 then 0 else if 5 ∣ n then 1 else 0

/-- `N`-step `ZMod (3^N)` affine Syracuse fold `x ↦ (3x + 1) * c t`. -/
def syracuseZModFold (N : ℕ) (c : ℕ → ZMod (3 ^ N)) : ℕ → ZMod (3 ^ N) → ZMod (3 ^ N)
  | 0, x => x
  | t + 1, x => (3 * syracuseZModFold N c t x + 1) * c t

noncomputable def polyShiftDown {F : Type*} [Semiring F] (t : ℕ) (P : Polynomial F) :
    Polynomial F :=
  ∑ k ∈ Finset.range (P.natDegree + 1 - t), Polynomial.C (P.coeff (k + t)) * Polynomial.X ^ k

lemma coeff_polyShiftDown {F : Type*} [Semiring F] (t : ℕ) (P : Polynomial F) (k : ℕ) :
    (polyShiftDown t P).coeff k = P.coeff (k + t) := by
  unfold polyShiftDown
  rw [sum_poly_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < P.natDegree + 1 - t
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      simp [hbk.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr hk))
  · rw [Finset.sum_eq_zero]
    · symm
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      omega
    · intro b hb
      have hb_lt : b < P.natDegree + 1 - t := Finset.mem_range.mp hb
      have hne : k ≠ b := by omega
      simp [hne]

lemma poly_eq_X_pow_mul_shiftDown {F : Type*} [Semiring F] (t : ℕ) (P : Polynomial F)
    (hlow : ∀ k < t, P.coeff k = 0) :
    P = Polynomial.X ^ t * polyShiftDown t P := by
  ext n
  rw [Polynomial.coeff_X_pow_mul']
  split_ifs with hn
  · rw [coeff_polyShiftDown, Nat.sub_add_cancel hn]
  · exact hlow n (Nat.lt_of_not_le hn)

private lemma polyShiftDown_degree_lt {F : Type*} [Semiring F] {t r : ℕ} {P : Polynomial F}
    (hdeg : P.degree < ((t + r : ℕ) : WithBot ℕ)) :
    (polyShiftDown t P).degree < (r : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_polyShiftDown]
  exact (Polynomial.degree_lt_iff_coeff_zero P (t + r)).mp hdeg (m + t) (by omega)

private lemma powerSeries_mk_split {F : Type*} [Semiring F] (a : ℕ → F) (N₀ : ℕ) :
    PowerSeries.mk a =
      ((∑ k ∈ Finset.range N₀, Polynomial.C (a k) * Polynomial.X ^ k : Polynomial F) :
        PowerSeries F) +
      ((Polynomial.X ^ N₀ : Polynomial F) : PowerSeries F) * PowerSeries.mk (fun n => a (N₀ + n)) := by
  ext k
  rw [PowerSeries.coeff_mk, map_add, Polynomial.coeff_coe, sum_poly_coeff,
    Polynomial.coe_pow, Polynomial.coe_X, PowerSeries.coeff_X_pow_mul']
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < N₀
  · have hnot : ¬ N₀ ≤ k := by omega
    rw [Finset.sum_eq_single k]
    · simp [hnot]
    · intro b _ hbk
      simp [hbk.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr hk))
  · have hle : N₀ ≤ k := by omega
    rw [Finset.sum_eq_zero]
    · simp only [hle, ↓reduceIte, PowerSeries.coeff_mk, zero_add]
      congr 1
      omega
    · intro b hb
      have hb_lt : b < N₀ := Finset.mem_range.mp hb
      have hne : k ≠ b := by omega
      simp [hne]

lemma coeff_coe_mul_powerSeries {F : Type*} [Semiring F] (Q : Polynomial F) (b : ℕ → F)
    (n : ℕ) :
    ((Q : PowerSeries F) * PowerSeries.mk b).coeff n =
      ∑ k ∈ Finset.range (Q.natDegree + 1),
        if k ≤ n then Q.coeff k * b (n - k) else 0 := by
  rw [PowerSeries.coeff_mul]
  have hsub :
      (Finset.antidiagonal n).filter (fun p : ℕ × ℕ => p.1 ≤ Q.natDegree) ⊆ Finset.antidiagonal n :=
    Finset.filter_subset _ _
  rw [← Finset.sum_subset hsub]
  · have h1 :
        (∑ k ∈ Finset.range (Q.natDegree + 1), if k ≤ n then Q.coeff k * b (n - k) else 0) =
          ∑ k ∈ (Finset.range (Q.natDegree + 1)).filter (· ≤ n), Q.coeff k * b (n - k) := by
      rw [Finset.sum_filter]
    rw [h1]
    symm
    refine Finset.sum_bij (fun k _ => (k, n - k)) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      simp only [Finset.mem_filter, Finset.mem_antidiagonal]
      exact ⟨by omega, by omega⟩
    · intro k₁ _ k₂ _ h
      exact (Prod.mk.inj h).1
    · rintro ⟨x, y⟩ hxy
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hxy
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, ?_⟩
      ext <;> dsimp only; omega
    · intro k hk
      simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
  · intro p hp_ant hp_not
    simp only [Finset.mem_filter, not_and, not_le] at hp_not
    have hgt : Q.natDegree < p.1 := hp_not hp_ant
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]

private lemma exists_nonzero_left_kernel {F : Type*} [Field F] :
    ∀ (d : ℕ) (C : Matrix (Fin (d + 1)) (Fin d) F),
      ∃ c : Fin (d + 1) → F, c ≠ 0 ∧ ∀ k : Fin d, ∑ m : Fin (d + 1), c m * C m k = 0
  | 0, _ =>
    ⟨fun _ => 1, fun h0 => one_ne_zero (congrFun h0 0), fun k => Fin.elim0 k⟩
  | d + 1, C => by
    by_cases hcol0 : ∀ i : Fin (d + 2), C i 0 = 0
    · let C' : Matrix (Fin (d + 1)) (Fin d) F :=
        fun i k => C i.castSucc k.succ
      obtain ⟨c', hc'_ne, hc'_orth⟩ := exists_nonzero_left_kernel d C'
      let c : Fin (d + 2) → F := Fin.snoc c' 0
      refine ⟨c, ?_, ?_⟩
      · intro hc0
        apply hc'_ne
        funext i
        have h := congrFun hc0 i.castSucc
        simpa [c, Fin.snoc_castSucc] using h
      · intro k
        rw [Fin.sum_univ_castSucc]
        have hlast : c (Fin.last (d + 1)) = 0 := by simp [c]
        rw [hlast, zero_mul, add_zero]
        refine Fin.cases ?_ ?_ k
        · simp [hcol0]
        · intro k'
          simpa [c, C', Fin.snoc_castSucc] using hc'_orth k'
    · push Not at hcol0
      obtain ⟨i₀, hi₀⟩ := hcol0
      let C' : Matrix (Fin (d + 1)) (Fin d) F :=
        fun j k => C (i₀.succAbove j) k.succ - (C (i₀.succAbove j) 0 / C i₀ 0) * C i₀ k.succ
      obtain ⟨c', hc'_ne, hc'_orth⟩ := exists_nonzero_left_kernel d C'
      let α : F := -(C i₀ 0)⁻¹ * ∑ j : Fin (d + 1), c' j * C (i₀.succAbove j) 0
      let c : Fin (d + 2) → F := Fin.insertNth i₀ α c'
      have hc_i₀ : c i₀ = α := by simp [c]
      have hc_succ : ∀ j : Fin (d + 1), c (i₀.succAbove j) = c' j := by
        intro j
        simp [c]
      refine ⟨c, ?_, ?_⟩
      · intro hc0
        apply hc'_ne
        funext j
        have h := congrFun hc0 (i₀.succAbove j)
        simpa [hc_succ j] using h
      · intro k
        rw [Fin.sum_univ_succAbove (fun i => c i * C i k) i₀, hc_i₀]
        have hsum_eq :
            (∑ j : Fin (d + 1), c (i₀.succAbove j) * C (i₀.succAbove j) k) =
              ∑ j : Fin (d + 1), c' j * C (i₀.succAbove j) k := by
          refine Finset.sum_congr rfl (fun j _ => by rw [hc_succ j])
        rw [hsum_eq]
        refine Fin.cases ?_ ?_ k
        · dsimp [α]
          field_simp [hi₀]
          ring
        · intro k'
          have h0 := hc'_orth k'
          dsimp [C'] at h0
          have hsplit :
              (∑ j : Fin (d + 1), c' j * C (i₀.succAbove j) k'.succ) -
                (∑ j : Fin (d + 1),
                  c' j * ((C (i₀.succAbove j) 0 / C i₀ 0) * C i₀ k'.succ)) = 0 := by
            rw [← Finset.sum_sub_distrib]
            convert h0 using 2 with j _
            ring
          have hfact :
              (∑ j : Fin (d + 1), c' j * ((C (i₀.succAbove j) 0 / C i₀ 0) * C i₀ k'.succ)) =
                (∑ j : Fin (d + 1), c' j * C (i₀.succAbove j) 0) / C i₀ 0 * C i₀ k'.succ := by
            rw [Finset.sum_div, Finset.sum_mul]
            refine Finset.sum_congr rfl ?_
            intro j _
            ring
          rw [hfact] at hsplit
          have hα_mul : α * C i₀ k'.succ =
              -(∑ j : Fin (d + 1), c' j * C (i₀.succAbove j) 0) / C i₀ 0 * C i₀ k'.succ := by
            dsimp [α]
            field_simp [hi₀]
          rw [hα_mul]
          linear_combination hsplit

private lemma det_mul_rect_eq_zero {F : Type*} [CommRing F] {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) F)
    (C : Matrix (Fin (r + 1)) (Fin r) F)
    (W : Matrix (Fin r) (Fin (r + 1)) F)
    (hfac : ∀ i j, M i j = ∑ t : Fin r, C i t * W t j) :
    M.det = 0 := by
  let C' : Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
    Matrix.of fun i k => if h : k.val < r then C i ⟨k.val, h⟩ else 0
  let W' : Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
    Matrix.of fun k j => if h : k.val < r then W ⟨k.val, h⟩ j else 0
  have hM : M = C' * W' := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hlast : C' i (Fin.last r) = 0 := by simp [C']
    rw [hlast, zero_mul, add_zero, hfac i j]
    refine Finset.sum_congr rfl ?_
    intro t _
    simp [C', W', t.isLt]
  rw [hM, Matrix.det_mul]
  have hC0 : C'.det = 0 := Matrix.det_eq_zero_of_column_eq_zero (Fin.last r) (fun i => by simp [C'])
  rw [hC0, zero_mul]

/-- **Theorem 13 (Kronecker Bounded Hankel Rank Theorem):**
Over any field `F`, a sequence `a : ℕ → F` has bounded `(N₀, r)` Hankel rank (`∀ rows cols : Fin (r+1) → ℕ,
det H = 0`) if and only if its generating series `PowerSeries.mk a` is rational `P / Q` with
`Q ≠ 0`, `Q.natDegree ≤ r`, and `P.degree < (N₀ + r : WithBot ℕ)`. -/
theorem kronecker_bounded_hankel_rank_iff_rational_series {F : Type*} [Field F]
    (a : ℕ → F) (N₀ r : ℕ) :
    HasBoundedHankelRank a N₀ r ↔
      ∃ P Q : Polynomial F,
        Q ≠ 0 ∧ Q.natDegree ≤ r ∧ P.degree < ((N₀ + r : ℕ) : WithBot ℕ) ∧
          (Q : PowerSeries F) * PowerSeries.mk a = (P : PowerSeries F) := by
  classical
  let b : ℕ → F := fun n => a (N₀ + n)
  let A₀ : Polynomial F := ∑ k ∈ Finset.range N₀, Polynomial.C (a k) * Polynomial.X ^ k
  have hA₀_deg : A₀.degree < (N₀ : WithBot ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    dsimp [A₀]
    rw [sum_poly_coeff]
    refine Finset.sum_eq_zero ?_
    intro k hk
    have hk_lt : k < N₀ := Finset.mem_range.mp hk
    rw [Polynomial.coeff_C_mul_X_pow]
    simp [show m ≠ k by omega]
  constructor
  · intro hrank
    let valid : Finset ℕ :=
      (Finset.range (r + 1)).filter fun d =>
        ∃ rows cols : Fin d → ℕ, (genHankelMatrix a N₀ d rows cols).det ≠ 0
    have h0_mem : 0 ∈ valid := by
      dsimp [valid]
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr (Nat.zero_lt_succ r), ?_⟩
      exact ⟨Fin.elim0, Fin.elim0, by simp [Matrix.det_isEmpty]⟩
    generalize hd_eq : valid.max' ⟨0, h0_mem⟩ = d
    have hd_mem : d ∈ valid := hd_eq ▸ Finset.max'_mem valid ⟨0, h0_mem⟩
    have hd_le_r : d ≤ r := by
      dsimp [valid] at hd_mem
      have hlt : d < r + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hd_mem).1
      omega
    have hd_mem' : ∃ rows cols : Fin d → ℕ, (genHankelMatrix a N₀ d rows cols).det ≠ 0 := by
      dsimp [valid] at hd_mem
      exact (Finset.mem_filter.mp hd_mem).2
    obtain ⟨rows₀, cols₀, hdet₀⟩ := hd_mem'
    let M₀ := genHankelMatrix a N₀ d rows₀ cols₀
    have hdet_succ_zero :
        ∀ rows' cols' : Fin (d + 1) → ℕ,
          (genHankelMatrix a N₀ (d + 1) rows' cols').det = 0 := by
      intro rows' cols'
      by_cases hdr : d = r
      · subst hdr
        exact hrank rows' cols'
      · have hd1_lt : d + 1 < r + 1 := by omega
        by_contra hne
        have hmem : d + 1 ∈ valid := by
          dsimp [valid]
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd1_lt, rows', cols', hne⟩
        have hle := Finset.le_max' valid (d + 1) hmem
        rw [hd_eq] at hle
        omega
    have hrow_span : ∃ C : Matrix (Fin (d + 1)) (Fin d) F,
        ∀ (m : Fin (d + 1)) (n : ℕ),
          b (m.val + n) = ∑ k : Fin d, C m k * b (rows₀ k + n) := by
      let α : ℕ → Fin d → F := fun m k =>
        let rows' := Fin.snoc (α := fun _ => ℕ) rows₀ m
        let cols' := Fin.snoc (α := fun _ => ℕ) cols₀ 0
        let M' := genHankelMatrix a N₀ (d + 1) rows' cols'
        (-1 : F) ^ (k.val + d) *
          (M'.submatrix k.castSucc.succAbove (Fin.last d).succAbove).det
      refine ⟨fun m k => -(M₀.det)⁻¹ * α m.val k, ?_⟩
      intro m n
      let rows' := Fin.snoc (α := fun _ => ℕ) rows₀ m.val
      let cols' := Fin.snoc (α := fun _ => ℕ) cols₀ n
      let M' := genHankelMatrix a N₀ (d + 1) rows' cols'
      have hdet0 : M'.det = 0 := hdet_succ_zero rows' cols'
      rw [Matrix.det_succ_column M' (Fin.last d), Fin.sum_univ_castSucc] at hdet0
      have hlast_term :
          (-1 : F) ^ ((Fin.last d : Fin (d + 1)) + Fin.last d : ℕ) *
              M' (Fin.last d) (Fin.last d) *
              (M'.submatrix (Fin.last d).succAbove (Fin.last d).succAbove).det =
            M₀.det * b (m.val + n) := by
        have hsign : (-1 : F) ^ ((Fin.last d : Fin (d + 1)) + Fin.last d : ℕ) = 1 := by
          simp only [Fin.val_last, ← two_mul, pow_mul, neg_sq, one_pow]
        have hentry : M' (Fin.last d) (Fin.last d) = b (m.val + n) := by
          simp [M', genHankelMatrix, rows', cols', b, add_assoc]
        have hsub : M'.submatrix (Fin.last d).succAbove (Fin.last d).succAbove = M₀ := by
          ext i j
          simp [M', M₀, genHankelMatrix, rows', cols', Fin.succAbove_last]
        rw [hsign, hentry, hsub, one_mul, mul_comm]
      have hsum_terms :
          (∑ i : Fin d,
              (-1 : F) ^ ((i.castSucc : Fin (d + 1)) + Fin.last d : ℕ) *
                M' i.castSucc (Fin.last d) *
                (M'.submatrix i.castSucc.succAbove (Fin.last d).succAbove).det) =
            ∑ k : Fin d, α m.val k * b (rows₀ k + n) := by
        refine Finset.sum_congr rfl ?_
        intro k _
        have hentry : M' k.castSucc (Fin.last d) = b (rows₀ k + n) := by
          simp [M', genHankelMatrix, rows', cols', b, add_assoc]
        have hsub :
            M'.submatrix k.castSucc.succAbove (Fin.last d).succAbove =
              (genHankelMatrix a N₀ (d + 1) (Fin.snoc (α := fun _ => ℕ) rows₀ m.val)
                (Fin.snoc (α := fun _ => ℕ) cols₀ 0)).submatrix
                k.castSucc.succAbove (Fin.last d).succAbove := by
          ext i j
          simp [M', genHankelMatrix, rows', cols', Fin.succAbove_last]
        dsimp [α]
        rw [hentry, hsub]
        ring
      rw [hlast_term, hsum_terms] at hdet0
      have hsolve : M₀.det * b (m.val + n) = -∑ k : Fin d, α m.val k * b (rows₀ k + n) :=
        eq_neg_of_add_eq_zero_right hdet0
      have hmul := congrArg ((M₀.det)⁻¹ * ·) hsolve
      rw [← mul_assoc, inv_mul_cancel₀ hdet₀, one_mul, mul_neg, Finset.mul_sum] at hmul
      rw [hmul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro k _
      ring
    obtain ⟨C, hC⟩ := hrow_span
    obtain ⟨c, hc_ne, hc_orth⟩ := exists_nonzero_left_kernel d C
    have hrec : ∀ n : ℕ, ∑ m : Fin (d + 1), c m * b (m.val + n) = 0 := by
      intro n
      calc
        ∑ m : Fin (d + 1), c m * b (m.val + n)
            = ∑ m : Fin (d + 1), c m * (∑ k : Fin d, C m k * b (rows₀ k + n)) := by
              refine Finset.sum_congr rfl (fun m _ => by rw [hC m n])
        _ = ∑ k : Fin d, (∑ m : Fin (d + 1), c m * C m k) * b (rows₀ k + n) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun k _ => ?_)
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun m _ => by ring)
        _ = 0 := by
              refine Finset.sum_eq_zero (fun k _ => by rw [hc_orth k, zero_mul])
    let Q : Polynomial F := ∑ m : Fin (d + 1), Polynomial.C (c m) * Polynomial.X ^ (d - m.val)
    have hQ_coeff : ∀ j : ℕ, Q.coeff j = if h : j ≤ d then c ⟨d - j, by omega⟩ else 0 := by
      intro j
      dsimp [Q]
      rw [sum_poly_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      by_cases hj : j ≤ d
      · let m₀ : Fin (d + 1) := ⟨d - j, by omega⟩
        rw [Finset.sum_eq_single m₀]
        · have heq : j = d - m₀.val := by simp [m₀]; omega
          simp only [heq, ↓reduceIte]
          split_ifs
          · congr 1
            ext
            dsimp only [m₀]
            have := m₀.isLt
            omega
          · exfalso; omega
        · intro m _ hm
          have hne : j ≠ d - m.val := by
            intro h
            apply hm
            ext
            dsimp [m₀]
            omega
          simp [hne]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ m₀))
      · rw [Finset.sum_eq_zero]
        · simp [hj]
        · intro m _
          have hne : j ≠ d - m.val := by omega
          simp [hne]
    have hQ_ne : Q ≠ 0 := by
      have hm : ∃ m : Fin (d + 1), c m ≠ 0 := by
        by_contra h
        push Not at h
        exact hc_ne (funext h)
      obtain ⟨m, hm⟩ := hm
      intro hQ0
      have h := hQ_coeff (d - m.val)
      rw [hQ0, Polynomial.coeff_zero] at h
      have hle : d - m.val ≤ d := Nat.sub_le d m.val
      have hm_lt := m.isLt
      have heq : (⟨d - (d - m.val), by omega⟩ : Fin (d + 1)) = m := by
        ext; dsimp only; omega
      simp only [hle, ↓reduceDIte, heq] at h
      exact hm h.symm
    have hQ_deg : Q.natDegree ≤ r := by
      refine le_trans (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_) hd_le_r
      intro N hN
      rw [hQ_coeff N]
      simp [show ¬ N ≤ d by omega]
    have hQB_zero : ∀ k : ℕ, r ≤ k → ((Q : PowerSeries F) * PowerSeries.mk b).coeff k = 0 := by
      intro k hk
      have hk_ge_d : d ≤ k := le_trans hd_le_r hk
      rw [coeff_coe_mul_powerSeries]
      have hsum_eq :
          (∑ j ∈ Finset.range (Q.natDegree + 1), if j ≤ k then Q.coeff j * b (k - j) else 0) =
            ∑ j ∈ Finset.range (d + 1), Q.coeff j * b (k - j) := by
        have hsub : ∀ j, Q.coeff j ≠ 0 → j ≤ d := by
          intro j hj
          by_contra hgt
          apply hj
          rw [hQ_coeff j]
          simp [hgt]
        have hif :
            (∑ j ∈ Finset.range (Q.natDegree + 1), if j ≤ k then Q.coeff j * b (k - j) else 0) =
              ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * b (k - j) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          have hj_le : j ≤ k := by
            have := Finset.mem_range.mp hj
            omega
          simp [hj_le]
        have h1 :
            (∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * b (k - j)) =
              ∑ j ∈ Finset.range (max (d + 1) (Q.natDegree + 1)), Q.coeff j * b (k - j) := by
          refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) ?_
          intro j _ hnot
          have hj_deg : Q.natDegree < j := by
            by_contra hle
            exact hnot (Finset.mem_range.mpr (by omega))
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj_deg, zero_mul]
        have h2 :
            (∑ j ∈ Finset.range (d + 1), Q.coeff j * b (k - j)) =
              ∑ j ∈ Finset.range (max (d + 1) (Q.natDegree + 1)), Q.coeff j * b (k - j) := by
          refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) ?_
          intro j _ hnot
          have hj_d : ¬ j ≤ d := by
            intro hle
            exact hnot (Finset.mem_range.mpr (by omega))
          have hq0 : Q.coeff j = 0 := by
            by_contra hne
            exact hj_d (hsub j hne)
          rw [hq0, zero_mul]
        rw [hif, h1, h2]
      rw [hsum_eq, ← Fin.sum_univ_eq_sum_range]
      have hreindex :
          (∑ j : Fin (d + 1), Q.coeff j.val * b (k - j.val)) =
            ∑ m : Fin (d + 1), c m * b (m.val + (k - d)) := by
        let σ : Fin (d + 1) ≃ Fin (d + 1) :=
          { toFun := fun m => ⟨d - m.val, by have := m.isLt; omega⟩
            invFun := fun j => ⟨d - j.val, by have := j.isLt; omega⟩
            left_inv := fun m => by ext; dsimp only; have := m.isLt; omega
            right_inv := fun j => by ext; dsimp only; have := j.isLt; omega }
        rw [← Equiv.sum_comp σ (fun j : Fin (d + 1) => Q.coeff j.val * b (k - j.val))]
        refine Finset.sum_congr rfl ?_
        intro m _
        have hσ_val : (σ m).val = d - m.val := rfl
        have hle : (σ m).val ≤ d := by rw [hσ_val]; omega
        rw [hQ_coeff (σ m).val]
        simp only [hle, ↓reduceDIte]
        have hm_lt := m.isLt
        have heq_m : (⟨d - (σ m).val, by omega⟩ : Fin (d + 1)) = m := by
          ext; dsimp only; rw [hσ_val]; omega
        have heq_idx : k - (σ m).val = m.val + (k - d) := by
          rw [hσ_val]; omega
        rw [heq_m, heq_idx]
      rw [hreindex, hrec (k - d)]
    let P₀ : Polynomial F :=
      ∑ k ∈ Finset.range r,
        Polynomial.C (((Q : PowerSeries F) * PowerSeries.mk b).coeff k) * Polynomial.X ^ k
    have hP₀_deg : P₀.degree < (r : WithBot ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      dsimp [P₀]
      rw [sum_poly_coeff]
      refine Finset.sum_eq_zero ?_
      intro k hk
      have hk_lt : k < r := Finset.mem_range.mp hk
      rw [Polynomial.coeff_C_mul_X_pow]
      simp [show m ≠ k by omega]
    have hQB_eq : (Q : PowerSeries F) * PowerSeries.mk b = (P₀ : PowerSeries F) := by
      ext k
      rw [Polynomial.coeff_coe]
      dsimp [P₀]
      rw [sum_poly_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      by_cases hk : k < r
      · rw [Finset.sum_eq_single k]
        · simp
        · intro m _ hmk
          simp [hmk.symm]
        · intro hmem
          exact False.elim (hmem (Finset.mem_range.mpr hk))
      · have hge : r ≤ k := by omega
        rw [hQB_zero k hge, Finset.sum_eq_zero]
        intro m hm
        have hm_lt : m < r := Finset.mem_range.mp hm
        simp [show k ≠ m by omega]
    let P := Q * A₀ + Polynomial.X ^ N₀ * P₀
    have hP_deg : P.degree < ((N₀ + r : ℕ) : WithBot ℕ) := by
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (Polynomial.degree_mul_le Q A₀) ?_
        have hQ_d : Q.degree ≤ (r : WithBot ℕ) :=
          le_trans Polynomial.degree_le_natDegree (WithBot.coe_le_coe.mpr hQ_deg)
        have hsum_d : Q.degree + A₀.degree < (r : WithBot ℕ) + (N₀ : WithBot ℕ) :=
          WithBot.add_lt_add_of_le_of_lt (Polynomial.degree_ne_bot.mpr hQ_ne) hQ_d hA₀_deg
        simpa [add_comm, Nat.cast_add] using hsum_d
      · refine lt_of_le_of_lt (Polynomial.degree_mul_le (Polynomial.X ^ N₀) P₀) ?_
        have hX_d : (Polynomial.X ^ N₀ : Polynomial F).degree ≤ (N₀ : WithBot ℕ) :=
          Polynomial.degree_X_pow_le N₀
        have hX_ne : (Polynomial.X ^ N₀ : Polynomial F) ≠ 0 :=
          pow_ne_zero N₀ Polynomial.X_ne_zero
        have hsum_d : (Polynomial.X ^ N₀ : Polynomial F).degree + P₀.degree <
            (N₀ : WithBot ℕ) + (r : WithBot ℕ) :=
          WithBot.add_lt_add_of_le_of_lt (Polynomial.degree_ne_bot.mpr hX_ne) hX_d hP₀_deg
        simpa [Nat.cast_add] using hsum_d
    have hQA_eq : (Q : PowerSeries F) * PowerSeries.mk a = (P : PowerSeries F) := by
      rw [powerSeries_mk_split a N₀, mul_add, ← mul_assoc, mul_comm (Q : PowerSeries F)
        ((Polynomial.X ^ N₀ : Polynomial F) : PowerSeries F), mul_assoc, hQB_eq]
      dsimp [P, A₀]
      simp [Polynomial.coe_add, Polynomial.coe_mul]
    exact ⟨P, Q, hQ_ne, hQ_deg, hP_deg, hQA_eq⟩
  · rintro ⟨P, Q, hQ_ne, hQ_deg, hP_deg, hQA_eq⟩
    have hQ_split :
        ((Q * Polynomial.X ^ N₀ : Polynomial F) : PowerSeries F) * PowerSeries.mk b =
          ((P - Q * A₀ : Polynomial F) : PowerSeries F) := by
      have hsplit := congrArg ((Q : PowerSeries F) * ·) (powerSeries_mk_split a N₀)
      rw [hQA_eq, mul_add, ← mul_assoc] at hsplit
      rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul]
      linear_combination -hsplit
    let R := P - Q * A₀
    have hR_deg : R.degree < ((N₀ + r : ℕ) : WithBot ℕ) := by
      refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hP_deg ?_)
      refine lt_of_le_of_lt (Polynomial.degree_mul_le Q A₀) ?_
      have hQ_d : Q.degree ≤ (r : WithBot ℕ) :=
        le_trans Polynomial.degree_le_natDegree (WithBot.coe_le_coe.mpr hQ_deg)
      have hsum_d : Q.degree + A₀.degree < (r : WithBot ℕ) + (N₀ : WithBot ℕ) :=
        WithBot.add_lt_add_of_le_of_lt (Polynomial.degree_ne_bot.mpr hQ_ne) hQ_d hA₀_deg
      simpa [add_comm, Nat.cast_add] using hsum_d
    have hR_low : ∀ k < N₀, R.coeff k = 0 := by
      intro k hk
      rw [← Polynomial.coeff_coe, ← hQ_split]
      have hcomm : (Q * Polynomial.X ^ N₀ : Polynomial F) = Polynomial.X ^ N₀ * Q := mul_comm _ _
      rw [hcomm, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, mul_assoc,
        PowerSeries.coeff_X_pow_mul']
      simp [show ¬ N₀ ≤ k by omega]
    let P' := polyShiftDown N₀ R
    have hP'_deg : P'.degree < (r : WithBot ℕ) := polyShiftDown_degree_lt hR_deg
    have hQB_eq : (Q : PowerSeries F) * PowerSeries.mk b = (P' : PowerSeries F) := by
      ext k
      have hR_eq := poly_eq_X_pow_mul_shiftDown N₀ R hR_low
      have hcoeff := congrArg (PowerSeries.coeff (k + N₀)) hQ_split
      have hcomm : (Q * Polynomial.X ^ N₀ : Polynomial F) = Polynomial.X ^ N₀ * Q := mul_comm _ _
      rw [hcomm, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, mul_assoc] at hcoeff
      change (PowerSeries.X ^ N₀ * ((Q : PowerSeries F) * PowerSeries.mk b)).coeff (k + N₀) =
        (R : PowerSeries F).coeff (k + N₀) at hcoeff
      rw [PowerSeries.coeff_X_pow_mul', show (if N₀ ≤ k + N₀ then ((Q : PowerSeries F) * PowerSeries.mk b).coeff (k + N₀ - N₀) else 0) =
          ((Q : PowerSeries F) * PowerSeries.mk b).coeff k by simp,
        Polynomial.coeff_coe, hR_eq, Polynomial.coeff_X_pow_mul',
        show (if N₀ ≤ k + N₀ then (polyShiftDown N₀ R).coeff (k + N₀ - N₀) else 0) =
          (polyShiftDown N₀ R).coeff k by simp,
        ← Polynomial.coeff_coe] at hcoeff
      exact hcoeff
    let t := Q.natTrailingDegree
    let Q₀ := polyShiftDown t Q
    have hQ₀_c0 : Q₀.coeff 0 ≠ 0 := by
      rw [coeff_polyShiftDown, zero_add]
      exact Polynomial.trailingCoeff_ne_zero.mpr hQ_ne
    have hQ_low : ∀ k < t, Q.coeff k = 0 :=
      fun k hk => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hk
    have hQ_fac : Q = Polynomial.X ^ t * Q₀ := poly_eq_X_pow_mul_shiftDown t Q hQ_low
    have hQ₀_deg : Q₀.natDegree ≤ r := by
      refine le_trans (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_) hQ_deg
      intro m hm
      rw [coeff_polyShiftDown]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hP'_low : ∀ k < t, P'.coeff k = 0 := by
      intro k hk
      rw [← Polynomial.coeff_coe, ← hQB_eq, hQ_fac, Polynomial.coe_mul, Polynomial.coe_pow,
        Polynomial.coe_X, mul_assoc, PowerSeries.coeff_X_pow_mul']
      simp [show ¬ t ≤ k by omega]
    let P₀ := polyShiftDown t P'
    have hP₀_deg : P₀.degree < (r : WithBot ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_polyShiftDown]
      exact (Polynomial.degree_lt_iff_coeff_zero P' r).mp hP'_deg (m + t) (by omega)
    have hQ₀B_eq : (Q₀ : PowerSeries F) * PowerSeries.mk b = (P₀ : PowerSeries F) := by
      ext k
      have hP'_eq := poly_eq_X_pow_mul_shiftDown t P' hP'_low
      have hcoeff := congrArg (PowerSeries.coeff (k + t)) hQB_eq
      rw [hQ_fac, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, mul_assoc,
        PowerSeries.coeff_X_pow_mul',
        show (if t ≤ k + t then ((Q₀ : PowerSeries F) * PowerSeries.mk b).coeff (k + t - t) else 0) =
          ((Q₀ : PowerSeries F) * PowerSeries.mk b).coeff k by simp,
        Polynomial.coeff_coe, hP'_eq, Polynomial.coeff_X_pow_mul',
        show (if t ≤ k + t then (polyShiftDown t P').coeff (k + t - t) else 0) =
          (polyShiftDown t P').coeff k by simp,
        ← Polynomial.coeff_coe] at hcoeff
      exact hcoeff
    have hrec_m : ∀ m n : ℕ, r ≤ m →
        b (m + n) = -(Q₀.coeff 0)⁻¹ *
          ∑ k ∈ Finset.Ico 1 (Q₀.natDegree + 1), Q₀.coeff k * b (m - k + n) := by
      intro m n hm
      have h0 : ((Q₀ : PowerSeries F) * PowerSeries.mk b).coeff (m + n) = 0 := by
        rw [hQ₀B_eq, Polynomial.coeff_coe]
        exact (Polynomial.degree_lt_iff_coeff_zero P₀ r).mp hP₀_deg (m + n) (by omega)
      rw [coeff_coe_mul_powerSeries] at h0
      have hle_all : ∀ k ∈ Finset.range (Q₀.natDegree + 1), k ≤ m + n := by
        intro k hk
        have hk_lt := Finset.mem_range.mp hk
        omega
      have hsum1 :
          (∑ k ∈ Finset.range (Q₀.natDegree + 1),
              if k ≤ m + n then Q₀.coeff k * b (m + n - k) else 0) =
            ∑ k ∈ Finset.range (Q₀.natDegree + 1), Q₀.coeff k * b (m + n - k) := by
        refine Finset.sum_congr rfl ?_
        intro k hk
        simp [hle_all k hk]
      rw [hsum1, Finset.range_eq_Ico] at h0
      change ∑ k ∈ Finset.Ico 0 (Q₀.natDegree + 1), Q₀.coeff k * b (m + n - k) = 0 at h0
      rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ _)] at h0
      simp only [Nat.sub_zero] at h0
      have hshift :
          (∑ k ∈ Finset.Ico 1 (Q₀.natDegree + 1), Q₀.coeff k * b (m + n - k)) =
            ∑ k ∈ Finset.Ico 1 (Q₀.natDegree + 1), Q₀.coeff k * b (m - k + n) := by
        refine Finset.sum_congr rfl ?_
        intro k hk
        have hk_lt := (Finset.mem_Ico.mp hk).2
        congr 2
        omega
      rw [hshift] at h0
      have hsolve : Q₀.coeff 0 * b (m + n) =
          -∑ k ∈ Finset.Ico 1 (Q₀.natDegree + 1), Q₀.coeff k * b (m - k + n) :=
        eq_neg_of_add_eq_zero_left h0
      have hmul := congrArg ((Q₀.coeff 0)⁻¹ * ·) hsolve
      rw [← mul_assoc, inv_mul_cancel₀ hQ₀_c0, one_mul] at hmul
      rw [hmul]
      ring
    have hbasis : ∀ m : ℕ, ∃ coeff : Fin r → F,
        ∀ n : ℕ, b (m + n) = ∑ t : Fin r, coeff t * b (t.val + n) := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        by_cases hm : m < r
        · refine ⟨fun t => if t.val = m then 1 else 0, ?_⟩
          intro n
          rw [Finset.sum_eq_single ⟨m, hm⟩]
          · simp
          · intro t _ htm
            have hne : t.val ≠ m := fun h => htm (Fin.ext h)
            simp [hne]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ _))
        · have hm_ge : r ≤ m := by omega
          choose subcoeff hsub using fun (k : ℕ) (hk : k ∈ Finset.Ico 1 (Q₀.natDegree + 1)) =>
            ih (m - k) (by
              have hk1 := (Finset.mem_Ico.mp hk).1
              have hk2 := (Finset.mem_Ico.mp hk).2
              have hr_pos : 1 ≤ r := by
                by_contra hr0
                have hr_eq0 : r = 0 := by omega
                have hQ_0 : Q₀.natDegree = 0 := by omega
                rw [hQ_0] at hk2
                omega
              omega)
          refine ⟨fun t => -(Q₀.coeff 0)⁻¹ *
            ∑ k : Finset.Ico 1 (Q₀.natDegree + 1), Q₀.coeff k.val * subcoeff k.val k.2 t, ?_⟩
          intro n
          rw [hrec_m m n hm_ge]
          have hsub_eq :
              (∑ k ∈ Finset.Ico 1 (Q₀.natDegree + 1), Q₀.coeff k * b (m - k + n)) =
                ∑ k : Finset.Ico 1 (Q₀.natDegree + 1),
                  Q₀.coeff k.val * ∑ t : Fin r, subcoeff k.val k.2 t * b (t.val + n) := by
            rw [← Finset.sum_coe_sort (Finset.Ico 1 (Q₀.natDegree + 1))]
            refine Finset.sum_congr rfl ?_
            intro k _
            rw [hsub k.val k.2 n]
          rw [hsub_eq, Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro t _
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro k _
          ring
    intro rows cols
    choose C hC using fun i : Fin (r + 1) => hbasis (rows i)
    refine det_mul_rect_eq_zero (genHankelMatrix a N₀ (r + 1) rows cols)
      (fun i t => C i t) (fun t j => b (t.val + cols j)) ?_
    intro i j
    simp only [genHankelMatrix, Matrix.of_apply]
    simpa [b, add_assoc] using hC i (cols j)

end InvariantFilterSoundness
