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
import InvariantFilterSoundness.MahlerMetabelianPartitionRigidity
import InvariantFilterSoundness.BiRadixFrobeniusHankel
import InvariantFilterSoundness.FixedPrimeSetBarrier

/-!
# Campaign 3 Pillar 3: Schäfke-Singer Difference Galois & Cobham-Kronecker-Hankel Rigidity (`SchafkeSingerDifferenceGalois`)

Formalises the difference-Galois / Hankel-rank collapse of `(×2, ×3)` Mahler systems and contrasts
it against non-`3^a` Foil `F2` rational worldsheets and binary polynomial Hankel rigidity:

13. `kronecker_bounded_hankel_rank_iff_rational_series`: Kronecker's theorem over any field `F`:
    a formal power series `PowerSeries.mk a` has bounded `(N₀, r)` Hankel rank iff it equals a
    rational function `P / Q` with `Q ≠ 0`, `Q.natDegree ≤ r`, and `P.degree < N₀ + r`.
14. `mahler_two_three_rational_pole_root_of_unity_pinch`: every `{0, 1}`-valued generalised
    `3n + d` invariant (`1 ≤ d`, `d` odd) of bounded Hankel rank is strictly periodic on `n ≥ 1`
    with minimal period `M₀ ∣ d`, `Nat.Coprime M₀ 6`, and every reduced denominator `Q` divides
    `1 - X^{M₀}` with all complex roots `ζ` being `M₀`-th roots of unity.
15. `schafke_singer_sigma2_sigma3_hankel_rank_one_collapse`: for `d = 3^a`, bounded Hankel rank
    collapses to rank `≤ 1` (`χ n = χ 1` for all `n ≥ 1`) and `Θ_χ(z) = χ(1) * z / (1 - z)`.
16. `cobham_biradix_automatic_orbit_exclusion`: excludes non-trivial `3n + 1` invariants of
    bounded Hankel rank (forbidding Cobham-automatic Collatz witnesses) and contrasts with unit
    antidiagonal Hankel determinants `|det H_D(binPoly n)| = 1` for all `n ≥ 1`.
17. `foil_f2_d5_hankel_rank_five_rational_witness`: constructs the sharp Foil `F2` (`d = 5`)
    rational witness `foilChi5` with `Θ_{foilChi5}(z) = z^5 / (1 - z^5)` and exact Hankel rank `5`.
18. `campaign3_padic_tao_mahler_tier3_synthesis`: end-to-end Campaign 3 synthesis combining dynamic
    pairwise-coprime CRT exclusion, unbounded prime divisors of `2^S - 3^A`, `N`-step `ZMod (3^N)`
    affine Syracuse memory erasure, rank-`1` `3n + 3^a` collapse, and Foil `F2` rank-`5` sharpness.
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

private lemma sum_poly_coeff_sg {ι F : Type*} [DecidableEq ι] [Semiring F]
    (s : Finset ι) (f : ι → Polynomial F) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private noncomputable def polyShiftDown {F : Type*} [Semiring F] (t : ℕ) (P : Polynomial F) :
    Polynomial F :=
  ∑ k ∈ Finset.range (P.natDegree + 1 - t), Polynomial.C (P.coeff (k + t)) * Polynomial.X ^ k

private lemma coeff_polyShiftDown {F : Type*} [Semiring F] (t : ℕ) (P : Polynomial F) (k : ℕ) :
    (polyShiftDown t P).coeff k = P.coeff (k + t) := by
  unfold polyShiftDown
  rw [sum_poly_coeff_sg]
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

private lemma poly_eq_X_pow_mul_shiftDown {F : Type*} [Semiring F] (t : ℕ) (P : Polynomial F)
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
  rw [PowerSeries.coeff_mk, map_add, Polynomial.coeff_coe, sum_poly_coeff_sg,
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

private lemma coeff_coe_mul_powerSeries {F : Type*} [Semiring F] (Q : Polynomial F) (b : ℕ → F)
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
    rw [sum_poly_coeff_sg]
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
      rw [sum_poly_coeff_sg]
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
      rw [sum_poly_coeff_sg]
      refine Finset.sum_eq_zero ?_
      intro k hk
      have hk_lt : k < r := Finset.mem_range.mp hk
      rw [Polynomial.coeff_C_mul_X_pow]
      simp [show m ≠ k by omega]
    have hQB_eq : (Q : PowerSeries F) * PowerSeries.mk b = (P₀ : PowerSeries F) := by
      ext k
      rw [Polynomial.coeff_coe]
      dsimp [P₀]
      rw [sum_poly_coeff_sg]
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

private lemma periodic_add_mul_nat_Z {α : Type*} {f : ℤ → α} {M : ℕ}
    (hper : ∀ z : ℤ, f (z + M) = f z) : ∀ k : ℤ, ∀ z : ℤ, f (z + k * M) = f z := by
  intro k
  induction k using Int.induction_on with
  | zero => intro z; simp
  | succ i ih =>
    intro z
    rw [show z + ((i : ℤ) + 1) * M = (z + (i : ℤ) * M) + M by ring, hper, ih]
  | pred i ih =>
    intro z
    have hs := hper (z - ((i : ℤ) + 1) * M)
    rw [show (z - ((i : ℤ) + 1) * M) + M = z + (-(i : ℤ)) * M by ring] at hs
    rw [show z + (-(i : ℤ) - 1) * M = z - ((i : ℤ) + 1) * M by ring, ← hs, ih]

private lemma exists_two_three_coprime_decomp_sg :
    ∀ M : ℕ, 1 ≤ M → ∃ e c M' : ℕ,
      M = 2 ^ e * (3 ^ c * M') ∧ 1 ≤ M' ∧ M' % 2 ≠ 0 ∧ M' % 3 ≠ 0 := by
  intro M hM
  induction M using Nat.strongRecOn with
  | ind M ih =>
    by_cases h2 : M % 2 = 0
    · obtain ⟨e, c, M', hEq, hM1, h2ne, h3ne⟩ := ih (M / 2) (by omega) (by omega)
      refine ⟨e + 1, c, M', ?_, hM1, h2ne, h3ne⟩
      calc M = 2 * (M / 2) := by omega
        _ = 2 * (2 ^ e * (3 ^ c * M')) := by rw [hEq]
        _ = 2 ^ (e + 1) * (3 ^ c * M') := by rw [pow_succ', mul_assoc]
    · by_cases h3 : M % 3 = 0
      · obtain ⟨e, c, M', hEq, hM1, h2ne, h3ne⟩ := ih (M / 3) (by omega) (by omega)
        rcases eq_or_ne e 0 with rfl | he0
        · refine ⟨0, c + 1, M', ?_, hM1, h2ne, h3ne⟩
          simp only [pow_zero, one_mul] at hEq ⊢
          calc M = 3 * (M / 3) := by omega
            _ = 3 * (3 ^ c * M') := by rw [hEq]
            _ = 3 ^ (c + 1) * M' := by rw [pow_succ', mul_assoc]
        · exfalso
          have h2dvd : 2 ∣ 2 ^ e * (3 ^ c * M') :=
            dvd_mul_of_dvd_left (dvd_pow_self 2 he0) _
          rw [← hEq] at h2dvd
          omega
      · exact ⟨0, 0, M, by simp, hM, h2, h3⟩

private lemma three_pow_mod_two_sg : ∀ c : ℕ, 3 ^ c % 2 = 1
  | 0 => rfl
  | c + 1 => by rw [pow_succ', Nat.mul_mod, three_pow_mod_two_sg c]

/-- **Theorem 14 (Schäfke-Singer `(2, 3)`-Mahler Rational-Pole & Root-of-Unity Pinch):**
Every `{0, 1}` generalised `3n + d` invariant (`1 ≤ d`, `d` odd) of bounded Hankel rank is strictly
periodic on `n ≥ 1` with some period `M₀ ∣ d` (`1 ≤ M₀`, `Nat.Coprime M₀ 6`), and every reduced
fraction `P / Q` for `PowerSeries.mk χ` satisfies `Q ∣ 1 - X^{M₀}` in `ℚ[X]`, forcing every
complex root `ζ` of `Q` to satisfy `ζ^{M₀} = 1` and `ζ ≠ 0`. -/
theorem mahler_two_three_rational_pole_root_of_unity_pinch
    (d : ℕ) (hd_pos : 1 ≤ d) (hd_odd : d % 2 = 1)
    (χ : ℕ → ℕ) (hb : ∀ n, χ n ≤ 1) (hinv : IsGenCollatzInvariant d χ)
    (hrank : ∃ N₀ r : ℕ, HasBoundedHankelRank (fun n => (χ n : ℚ)) N₀ r) :
    (∃ M₀ : ℕ, 1 ≤ M₀ ∧ Nat.Coprime M₀ 6 ∧ M₀ ∣ d ∧ ∀ n, 1 ≤ n → χ (n + M₀) = χ n) ∧
    (∀ M₀ : ℕ, 1 ≤ M₀ → (∀ n, 1 ≤ n → χ (n + M₀) = χ n) →
      ∀ P Q : Polynomial ℚ, IsCoprime P Q → Q ≠ 0 →
        (Q : PowerSeries ℚ) * PowerSeries.mk (fun n => (χ n : ℚ)) = (P : PowerSeries ℚ) →
        Q ∣ (1 - Polynomial.X ^ M₀) ∧
          ∀ ζ : ℂ, Polynomial.aeval ζ Q = 0 → ζ ^ M₀ = 1 ∧ ζ ≠ 0) := by
  have hpart_a :
      ∃ M₀ : ℕ, 1 ≤ M₀ ∧ Nat.Coprime M₀ 6 ∧ M₀ ∣ d ∧ ∀ n, 1 ≤ n → χ (n + M₀) = χ n := by
    obtain ⟨N₀, r, hbd_rank⟩ := hrank
    let a : ℕ → ℚ := fun n => (χ n : ℚ)
    obtain ⟨P, Q, hQ_ne, hQ_deg, hP_deg, hQA_eq⟩ :=
      (kronecker_bounded_hankel_rank_iff_rational_series a N₀ r).mp hbd_rank
    let t := Q.natTrailingDegree
    let Q₀ := polyShiftDown t Q
    have hQ₀_c0 : Q₀.coeff 0 ≠ 0 := by
      rw [coeff_polyShiftDown, zero_add]
      exact Polynomial.trailingCoeff_ne_zero.mpr hQ_ne
    have hQ_low : ∀ k < t, Q.coeff k = 0 :=
      fun k hk => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hk
    have hQ_fac : Q = Polynomial.X ^ t * Q₀ := poly_eq_X_pow_mul_shiftDown t Q hQ_low
    have hP_low : ∀ k < t, P.coeff k = 0 := by
      intro k hk
      rw [← Polynomial.coeff_coe, ← hQA_eq, hQ_fac, Polynomial.coe_mul, Polynomial.coe_pow,
        Polynomial.coe_X, mul_assoc, PowerSeries.coeff_X_pow_mul']
      simp [show ¬ t ≤ k by omega]
    let P₀ := polyShiftDown t P
    have hQ₀A_eq : (Q₀ : PowerSeries ℚ) * PowerSeries.mk a = (P₀ : PowerSeries ℚ) := by
      ext k
      have hP_eq := poly_eq_X_pow_mul_shiftDown t P hP_low
      have hcoeff := congrArg (PowerSeries.coeff (k + t)) hQA_eq
      rw [hQ_fac, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, mul_assoc,
        PowerSeries.coeff_X_pow_mul',
        show (if t ≤ k + t then ((Q₀ : PowerSeries ℚ) * PowerSeries.mk a).coeff (k + t - t) else 0) =
          ((Q₀ : PowerSeries ℚ) * PowerSeries.mk a).coeff k by simp,
        Polynomial.coeff_coe, hP_eq, Polynomial.coeff_X_pow_mul',
        show (if t ≤ k + t then (polyShiftDown t P).coeff (k + t - t) else 0) =
          (polyShiftDown t P).coeff k by simp,
        ← Polynomial.coeff_coe] at hcoeff
      exact hcoeff
    let N₁ := N₀ + r + Q₀.natDegree
    have hrec_χ : ∀ n : ℕ, N₁ ≤ n →
        Q₀.coeff 0 * a n =
          -∑ k ∈ Finset.Ico 1 (Q₀.natDegree + 1), Q₀.coeff k * a (n - k) := by
      intro n hn
      have hP₀_zero : P₀.coeff n = 0 := by
        rw [coeff_polyShiftDown]
        exact (Polynomial.degree_lt_iff_coeff_zero P (N₀ + r)).mp hP_deg (n + t) (by omega)
      have h0 : ((Q₀ : PowerSeries ℚ) * PowerSeries.mk a).coeff n = 0 := by
        rw [hQ₀A_eq, Polynomial.coeff_coe, hP₀_zero]
      rw [coeff_coe_mul_powerSeries] at h0
      have hle_all : ∀ k ∈ Finset.range (Q₀.natDegree + 1), k ≤ n := by
        intro k hk
        have hk_lt := Finset.mem_range.mp hk
        omega
      have hsum1 :
          (∑ k ∈ Finset.range (Q₀.natDegree + 1),
              if k ≤ n then Q₀.coeff k * a (n - k) else 0) =
            ∑ k ∈ Finset.range (Q₀.natDegree + 1), Q₀.coeff k * a (n - k) := by
        refine Finset.sum_congr rfl ?_
        intro k hk
        simp [hle_all k hk]
      rw [hsum1, Finset.range_eq_Ico] at h0
      change ∑ k ∈ Finset.Ico 0 (Q₀.natDegree + 1), Q₀.coeff k * a (n - k) = 0 at h0
      rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ _)] at h0
      simp only [Nat.sub_zero] at h0
      exact eq_neg_of_add_eq_zero_left h0
    let state : ℕ → (Fin Q₀.natDegree → Fin 2) := fun u k =>
      ⟨χ (N₁ + u + k.val), Nat.lt_succ_of_le (hb _)⟩
    obtain ⟨u₁, u₂, hu_ne, hu_eq⟩ := Finite.exists_ne_map_eq_of_infinite state
    have hlt_or : u₁ < u₂ ∨ u₂ < u₁ := lt_or_gt_of_ne hu_ne
    let i := min u₁ u₂
    let j := max u₁ u₂
    have hij : i < j := by
      rcases hlt_or with h | h
      · simp [i, j, min_eq_left h.le, max_eq_right h.le, h]
      · simp [i, j, min_eq_right h.le, max_eq_left h.le, h]
    have hstate_ij : state i = state j := by
      rcases hlt_or with h | h
      · simpa [i, j, min_eq_left h.le, max_eq_right h.le] using hu_eq
      · simpa [i, j, min_eq_right h.le, max_eq_left h.le] using hu_eq.symm
    let M := j - i
    have hM_pos : 1 ≤ M := by omega
    let N₂ := N₁ + i
    have hult_M : ∀ n : ℕ, N₂ ≤ n → χ (n + M) = χ n := by
      have hstep : ∀ s : ℕ, χ (N₂ + s + M) = χ (N₂ + s) := by
        intro s
        induction s using Nat.strongRecOn with
        | ind s ih =>
          by_cases hs : s < Q₀.natDegree
          · have hk := congrArg (fun f => (f ⟨s, hs⟩).val) hstate_ij
            dsimp [state] at hk
            have heq1 : N₁ + j + s = N₂ + s + M := by dsimp [N₂, M]; omega
            have heq2 : N₁ + i + s = N₂ + s := by dsimp [N₂]
            rw [heq1, heq2] at hk
            exact hk.symm
          · have hs_ge : Q₀.natDegree ≤ s := by omega
            have h1 := hrec_χ (N₂ + s + M) (by dsimp [N₂]; omega)
            have h2 := hrec_χ (N₂ + s) (by dsimp [N₂]; omega)
            have hsum_eq :
                (∑ k ∈ Finset.Ico 1 (Q₀.natDegree + 1), Q₀.coeff k * a (N₂ + s + M - k)) =
                  ∑ k ∈ Finset.Ico 1 (Q₀.natDegree + 1), Q₀.coeff k * a (N₂ + s - k) := by
              refine Finset.sum_congr rfl ?_
              intro k hk
              have hk1 := (Finset.mem_Ico.mp hk).1
              have hk2 := (Finset.mem_Ico.mp hk).2
              have ihk := ih (s - k) (by omega)
              have harg1 : N₂ + s + M - k = N₂ + (s - k) + M := by omega
              have harg2 : N₂ + s - k = N₂ + (s - k) := by omega
              rw [harg1, harg2]
              dsimp [a]
              rw [ihk]
            rw [hsum_eq, ← h2] at h1
            have ha_eq : a (N₂ + s + M) = a (N₂ + s) := mul_left_cancel₀ hQ₀_c0 h1
            dsimp [a] at ha_eq
            exact_mod_cast ha_eq
      intro n hn
      have hsplit : n = N₂ + (n - N₂) := by omega
      rw [hsplit]
      exact hstep (n - N₂)
    have hult_mul : ∀ t n : ℕ, N₂ ≤ n → χ (n + t * M) = χ n := by
      intro t
      induction t with
      | zero => intro n _; simp
      | succ t ih =>
        intro n hn
        rw [Nat.succ_mul, ← Nat.add_assoc, hult_M _ (by omega), ih n hn]
    let B := N₂ + 1
    have hBM : B ≤ B * M := Nat.le_mul_of_pos_right B hM_pos
    let f : ℤ → ℕ := fun z => χ (Int.toNat (z % (M : ℤ) + (B * M : ℤ)))
    have hf_per_M : ∀ z : ℤ, f (z + M) = f z := by
      intro z; dsimp [f]; rw [Int.add_emod_right]
    have hf_eq_χ : ∀ n : ℕ, N₂ ≤ n → f (n : ℤ) = χ n := by
      intro n hn
      have hnat : f (n : ℤ) = χ (n % M + B * M) := by
        dsimp [f]
        have hcast : (n : ℤ) % (M : ℤ) + (B : ℤ) * (M : ℤ) = ((n % M + B * M : ℕ) : ℤ) := by
          push_cast; rfl
        rw [hcast, Int.toNat_natCast]
      rw [hnat]
      have hsplit : n % M + B * M + (n / M) * M = n + B * M := by
        have hm := Nat.mod_add_div n M
        rw [mul_comm M (n / M)] at hm
        omega
      have heq1 : χ (n % M + B * M) = χ ((n % M + B * M) + (n / M) * M) :=
        (hult_mul (n / M) (n % M + B * M) (by omega)).symm
      have heq2 : χ (n + B * M) = χ n := hult_mul B n hn
      rw [heq1, hsplit, heq2]
    have hf_2 : ∀ z : ℤ, f (2 * z) = f z := by
      intro z
      have hM_posZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
      have hmod_nn : 0 ≤ z % (M : ℤ) := Int.emod_nonneg _ (ne_of_gt hM_posZ)
      let u := Int.toNat (z % (M : ℤ) + (B * M : ℤ))
      have hBMZ : (B : ℤ) ≤ (B : ℤ) * (M : ℤ) := by exact_mod_cast hBM
      have hu_cast : (u : ℤ) = z % (M : ℤ) + (B : ℤ) * (M : ℤ) := by
        apply Int.toNat_of_nonneg; linarith
      have hu_ge : N₂ ≤ u := by
        have hB_ge : (N₂ : ℤ) ≤ (B : ℤ) * (M : ℤ) := by omega
        omega
      have hu_pos : 1 ≤ u := by omega
      have hk : z % (M : ℤ) - z = -(z / (M : ℤ)) * (M : ℤ) := by
        have := Int.mul_ediv_add_emod z (M : ℤ); linarith
      have hzq : (u : ℤ) = z + (-(z / (M : ℤ)) + (B : ℤ)) * (M : ℤ) := by linarith [hu_cast, hk]
      have h2zq : ((2 * u : ℕ) : ℤ) = 2 * z + (2 * (-(z / (M : ℤ)) + (B : ℤ))) * (M : ℤ) := by
        push_cast; linarith [hzq]
      calc
        f (2 * z) = f ((2 * u : ℕ) : ℤ) := by rw [h2zq, periodic_add_mul_nat_Z hf_per_M]
        _ = χ (2 * u) := hf_eq_χ (2 * u) (by omega)
        _ = χ u := hinv.2.1 u hu_pos
        _ = f (u : ℤ) := (hf_eq_χ u hu_ge).symm
        _ = f z := by rw [hzq, periodic_add_mul_nat_Z hf_per_M]
    obtain ⟨e, c, M', hM_dec, hM'1, hM'2, hM'3⟩ := exists_two_three_coprime_decomp_sg M hM_pos
    let K := 3 ^ c * M'
    have hf_per_23 : ∀ x : ℤ, f (x + (K : ℤ)) = f x := by
      apply (two_and_three_adic_contraction_modulus_reduction f).1 e K
      · intro x; simpa [K, hM_dec] using hf_per_M x
      · exact hf_2
    have h3pow_odd : 3 ^ c % 2 = 1 := three_pow_mod_two_sg c
    have hf_3 : ∀ x : ℤ, f (3 * x + (d : ℤ)) = f x := by
      intro x
      have hModd : 1 ≤ K := Nat.mul_pos (Nat.one_le_pow c 3 (by decide)) hM'1
      have hBModd : B ≤ B * K := Nat.le_mul_of_pos_right B hModd
      have hK_posZ : (0 : ℤ) < (K : ℤ) := by exact_mod_cast hModd
      have hmod_nn : 0 ≤ x % (K : ℤ) := Int.emod_nonneg _ (ne_of_gt hK_posZ)
      let u0 := Int.toNat (x % (K : ℤ) + ((B * K : ℕ) : ℤ))
      have hu0_cast : (u0 : ℤ) = x % (K : ℤ) + ((B * K : ℕ) : ℤ) := by
        apply Int.toNat_of_nonneg; positivity
      let u := if u0 % 2 = 1 then u0 else u0 + K
      have hK_odd : K % 2 = 1 := by
        dsimp [K]; rw [Nat.mul_mod, h3pow_odd]; omega
      have hu_odd : u % 2 = 1 := by
        dsimp [u]; split_ifs with ho <;> omega
      have hu_ge : N₂ ≤ u := by
        have hB_geZ : (N₂ : ℤ) ≤ ((B * K : ℕ) : ℤ) := by exact_mod_cast (by omega : N₂ ≤ B * K)
        have hu0_ge : N₂ ≤ u0 := by omega
        dsimp [u]; split_ifs <;> omega
      let k := u / 2
      have hk_eq : u = 2 * k + 1 := by omega
      have hx_diff : ∃ q : ℤ, (u : ℤ) = x + q * (K : ℤ) := by
        have hmod_x : x % (K : ℤ) - x = -(x / (K : ℤ)) * (K : ℤ) := by
          have := Int.mul_ediv_add_emod x (K : ℤ); linarith
        have hBM_cast : ((B * K : ℕ) : ℤ) = (B : ℤ) * (K : ℤ) := by push_cast; rfl
        dsimp [u]
        split_ifs
        · refine ⟨-(x / (K : ℤ)) + (B : ℤ), ?_⟩
          calc (u0 : ℤ) = x % (K : ℤ) + (B : ℤ) * (K : ℤ) := by rw [hu0_cast, hBM_cast]
            _ = x + (-(x / (K : ℤ)) + (B : ℤ)) * (K : ℤ) := by linarith [hmod_x]
        · refine ⟨-(x / (K : ℤ)) + (B : ℤ) + 1, ?_⟩
          calc ((u0 + K : ℕ) : ℤ) = (u0 : ℤ) + (K : ℤ) := by push_cast; rfl
            _ = x % (K : ℤ) + (B : ℤ) * (K : ℤ) + (K : ℤ) := by rw [hu0_cast, hBM_cast]
            _ = x + (-(x / (K : ℤ)) + (B : ℤ) + 1) * (K : ℤ) := by linarith [hmod_x]
      obtain ⟨q, hq⟩ := hx_diff
      have h3u_q : 3 * (u : ℤ) + (d : ℤ) = (3 * x + (d : ℤ)) + (3 * q) * (K : ℤ) := by linarith [hq]
      have h3u_nat : 6 * k + 3 + d = 3 * u + d := by rw [hk_eq]; ring
      have h3u_ge : N₂ ≤ 3 * u + d := by omega
      calc
        f (3 * x + (d : ℤ)) = f (3 * (u : ℤ) + (d : ℤ)) := by
          rw [h3u_q, periodic_add_mul_nat_Z hf_per_23]
        _ = f ((3 * u + d : ℕ) : ℤ) := by push_cast; rfl
        _ = χ (3 * u + d) := hf_eq_χ (3 * u + d) h3u_ge
        _ = χ (6 * k + 3 + d) := by rw [h3u_nat]
        _ = χ (2 * k + 1) := (hinv.2.2 k).symm
        _ = χ u := by rw [← hk_eq]
        _ = f (u : ℤ) := (hf_eq_χ u hu_ge).symm
        _ = f x := by rw [hq, periodic_add_mul_nat_Z hf_per_23]
    have hf_per_M' : ∀ x : ℤ, f (x + (M' : ℤ)) = f x :=
      (two_and_three_adic_contraction_modulus_reduction f).2 c M' (d : ℤ) hf_per_23 hf_3
    have hcop6_M' : Nat.Coprime 6 M' := by
      have hc2 : Nat.Coprime 2 M' := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      have hc3 : Nat.Coprime 3 M' := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
      simpa using hc2.mul_left hc3
    have hf_shift_d : ∀ z : ℤ, f (z + (d : ℤ)) = f z :=
      (metabelian_affine_commutator_shift_invariance f M' hM'1 hcop6_M' (d : ℤ)
        hf_per_M' hf_2 hf_3).1
    let M₀ := Nat.gcd d M'
    have hM₀_pos : 1 ≤ M₀ := Nat.pos_of_ne_zero fun h0 => by
      have := Nat.gcd_eq_zero_iff.mp h0
      omega
    have hM₀_dvd_d : M₀ ∣ d := Nat.gcd_dvd_left d M'
    have hM₀_dvd_M' : M₀ ∣ M' := Nat.gcd_dvd_right d M'
    have hM₀_cop6 : Nat.Coprime M₀ 6 := (hcop6_M'.coprime_dvd_right hM₀_dvd_M').symm
    have hf_per_M₀ : ∀ z : ℤ, f (z + (M₀ : ℤ)) = f z := by
      have hbez := Nat.gcd_eq_gcd_ab d M'
      let u := Nat.gcdA d M'
      let v := Nat.gcdB d M'
      have hM₀_eq : (M₀ : ℤ) = (d : ℤ) * u + (M' : ℤ) * v := hbez
      intro z
      rw [hM₀_eq, show z + ((d : ℤ) * u + (M' : ℤ) * v) = (z + u * (d : ℤ)) + v * (M' : ℤ) by ring,
        periodic_add_mul_nat_Z hf_per_M', periodic_add_mul_nat_Z hf_shift_d]
    have h2pow_inv : ∀ s m : ℕ, 1 ≤ m → χ (2 ^ s * m) = χ m := by
      intro s
      induction s with
      | zero => intro m _; simp
      | succ s ih =>
        intro m hm
        have hpos_m : 1 ≤ 2 ^ s * m := Nat.mul_pos (Nat.one_le_pow s 2 (by decide)) hm
        rw [pow_succ', mul_assoc, hinv.2.1 _ hpos_m, ih m hm]
    refine ⟨M₀, hM₀_pos, hM₀_cop6, hM₀_dvd_d, ?_⟩
    intro n hn
    have hpow_ge : N₂ ≤ 2 ^ N₂ := by
      have : N₂ < 2 ^ N₂ := Nat.lt_pow_self (by decide : 1 < 2)
      omega
    have hn_ge : N₂ ≤ 2 ^ N₂ * n := by nlinarith [hn]
    have hnM_ge : N₂ ≤ 2 ^ N₂ * (n + M₀) := by nlinarith [hn]
    have hcast_eq : ((2 ^ N₂ * (n + M₀) : ℕ) : ℤ) = ((2 ^ N₂ * n : ℕ) : ℤ) + (2 ^ N₂ : ℤ) * (M₀ : ℤ) := by
      push_cast; ring
    calc
      χ (n + M₀) = χ (2 ^ N₂ * (n + M₀)) := (h2pow_inv N₂ (n + M₀) (by omega)).symm
      _ = f ((2 ^ N₂ * (n + M₀) : ℕ) : ℤ) := (hf_eq_χ _ hnM_ge).symm
      _ = f ((2 ^ N₂ * n : ℕ) : ℤ) := by rw [hcast_eq, periodic_add_mul_nat_Z hf_per_M₀]
      _ = χ (2 ^ N₂ * n) := hf_eq_χ _ hn_ge
      _ = χ n := h2pow_inv N₂ n hn
  refine ⟨hpart_a, ?_⟩
  intro M₀ hM₀_pos hper_χ P Q hcop _hQ_ne hQA
  let A : PowerSeries ℚ := PowerSeries.mk (fun n => (χ n : ℚ))
  let R : Polynomial ℚ :=
    ∑ k ∈ Finset.range (M₀ + 1),
      Polynomial.C ((((1 - Polynomial.X ^ M₀ : Polynomial ℚ) : PowerSeries ℚ) * A).coeff k) *
        Polynomial.X ^ k
  have hRA : ((1 - Polynomial.X ^ M₀ : Polynomial ℚ) : PowerSeries ℚ) * A = (R : PowerSeries ℚ) := by
    ext k
    rw [Polynomial.coeff_coe]
    dsimp [R]
    rw [sum_poly_coeff_sg]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k < M₀ + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk
        simp [hbk.symm]
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr hk))
    · rw [Finset.sum_eq_zero]
      · simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X,
          sub_mul, one_mul, map_sub]
        have hkm : M₀ ≤ k := by omega
        have hk_gt : 1 ≤ k - M₀ := by omega
        rw [PowerSeries.coeff_X_pow_mul',
          show (if M₀ ≤ k then A.coeff (k - M₀) else 0) = A.coeff (k - M₀) by simp [hkm]]
        simp only [A, PowerSeries.coeff_mk]
        rw [show (χ k : ℚ) = (χ ((k - M₀) + M₀) : ℚ) by congr 2; omega, hper_χ (k - M₀) hk_gt,
          sub_self]
      · intro b hb
        have hb_lt := Finset.mem_range.mp hb
        simp [show k ≠ b by omega]
  have hpoly_eq : (1 - Polynomial.X ^ M₀) * P = R * Q := by
    apply Polynomial.coe_injective ℚ
    calc
      (((1 - Polynomial.X ^ M₀) * P : Polynomial ℚ) : PowerSeries ℚ)
          = ((1 - Polynomial.X ^ M₀ : Polynomial ℚ) : PowerSeries ℚ) * (P : PowerSeries ℚ) := by
              rw [Polynomial.coe_mul]
      _ = ((1 - Polynomial.X ^ M₀ : Polynomial ℚ) : PowerSeries ℚ) * ((Q : PowerSeries ℚ) * A) := by
              rw [hQA]
      _ = (Q : PowerSeries ℚ) * (((1 - Polynomial.X ^ M₀ : Polynomial ℚ) : PowerSeries ℚ) * A) := by
              ring
      _ = (Q : PowerSeries ℚ) * (R : PowerSeries ℚ) := by rw [hRA]
      _ = ((R * Q : Polynomial ℚ) : PowerSeries ℚ) := by rw [Polynomial.coe_mul, mul_comm]
  have hdvd : Q ∣ (1 - Polynomial.X ^ M₀) := by
    have hdvd_mul : Q ∣ (1 - Polynomial.X ^ M₀) * P := ⟨R, by rw [hpoly_eq, mul_comm]⟩
    exact hcop.symm.dvd_of_dvd_mul_right hdvd_mul
  refine ⟨hdvd, ?_⟩
  intro ζ hζ
  obtain ⟨K, hK⟩ := hdvd
  have hev := congrArg (Polynomial.aeval ζ) hK
  simp only [map_sub, map_one, map_pow, Polynomial.aeval_X, map_mul, hζ, zero_mul] at hev
  have hζ_pow : ζ ^ M₀ = 1 := (sub_eq_zero.mp hev).symm
  refine ⟨hζ_pow, ?_⟩
  intro h0
  subst h0
  rw [zero_pow (by omega : M₀ ≠ 0)] at hζ_pow
  exact zero_ne_one hζ_pow

/-- **Theorem 15 (Schäfke-Singer `σ₂ / σ₃` Hankel Rank-`1` Collapse for `3n + 3^a`):**
Any `{0, 1}` generalised `3n + 3^a` invariant of bounded Hankel rank collapses to a constant on
`n ≥ 1`, has `(1, 1)` Hankel rank (`H_{1,2}` vanishes everywhere), and has rational worldsheet
partition `Θ_χ(z) = χ(1) * z / (1 - z)` on `|z| < 1`. -/
theorem schafke_singer_sigma2_sigma3_hankel_rank_one_collapse (a : ℕ) (χ : ℕ → ℕ)
    (hb : ∀ n, χ n ≤ 1) (hinv : IsGenCollatzInvariant (3 ^ a) χ)
    (hrank : ∃ N₀ r : ℕ, HasBoundedHankelRank (fun n => (χ n : ℚ)) N₀ r) :
    (∀ n, 1 ≤ n → χ n = χ 1) ∧
    HasBoundedHankelRank (fun n => (χ n : ℚ)) 1 1 ∧
    (∀ z : ℝ, |z| < 1 → worldsheetPartition χ z = (χ 1 : ℝ) * (z / (1 - z))) := by
  have h3a_pos : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by decide)
  have h3a_odd : 3 ^ a % 2 = 1 := three_pow_mod_two_sg a
  obtain ⟨⟨M₀, _hM₀_pos, hcop6, hdvd_3a, hper⟩, _⟩ :=
    mahler_two_three_rational_pole_root_of_unity_pinch (3 ^ a) h3a_pos h3a_odd χ hb hinv hrank
  have hcop3 : Nat.Coprime M₀ 3 := hcop6.coprime_dvd_right (by decide : 3 ∣ 6)
  have hcop3a : Nat.Coprime M₀ (3 ^ a) := hcop3.pow_right a
  have hM₀_eq1 : M₀ = 1 := by
    have hdvd_gcd : M₀ ∣ Nat.gcd M₀ (3 ^ a) := Nat.dvd_gcd dvd_rfl hdvd_3a
    rwa [hcop3a, Nat.dvd_one] at hdvd_gcd
  subst hM₀_eq1
  have hconst : ∀ n, 1 ≤ n → χ n = χ 1 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show m + 1 + 1 = (m + 1) + 1 by ring, hper (m + 1) (by omega), ih (by omega)]
  have hrank1 : HasBoundedHankelRank (fun n => (χ n : ℚ)) 1 1 := by
    intro rows cols
    rw [Matrix.det_fin_two]
    simp only [genHankelMatrix, Matrix.of_apply]
    have h00 : χ (1 + rows 0 + cols 0) = χ 1 := hconst _ (by omega)
    have h01 : χ (1 + rows 0 + cols 1) = χ 1 := hconst _ (by omega)
    have h10 : χ (1 + rows 1 + cols 0) = χ 1 := hconst _ (by omega)
    have h11 : χ (1 + rows 1 + cols 1) = χ 1 := hconst _ (by omega)
    rw [h00, h01, h10, h11]
    ring
  have hworld : ∀ z : ℝ, |z| < 1 → worldsheetPartition χ z = (χ 1 : ℝ) * (z / (1 - z)) := by
    intro z hz
    have hs := worldsheetPartition_summable χ hb hz
    have hgeom : HasSum (fun n : ℕ => z ^ n) (1 - z)⁻¹ := hasSum_geometric_of_abs_lt_one hz
    have hshift : HasSum (fun n : ℕ => (χ 1 : ℝ) * z ^ (n + 1)) ((χ 1 : ℝ) * (z * (1 - z)⁻¹)) := by
      simpa only [pow_succ', mul_assoc] using (hgeom.mul_left z).mul_left (χ 1 : ℝ)
    unfold worldsheetPartition
    rw [hs.tsum_eq_zero_add, hinv.1, Nat.cast_zero, zero_mul, zero_add]
    have hcongr : (∑' n : ℕ, (χ (n + 1) : ℝ) * z ^ (n + 1)) =
        ∑' n : ℕ, (χ 1 : ℝ) * z ^ (n + 1) := by
      refine tsum_congr ?_
      intro n
      rw [hconst (n + 1) (by omega)]
    rw [hcongr, hshift.tsum_eq, div_eq_mul_inv]
  exact ⟨hconst, hrank1, hworld⟩

/-- **Theorem 16 (Cobham Bi-Radix Automatic Orbit Exclusion & Binary Hankel Contrast):**
Any `{0, 1}` Collatz (`3n + 1`) invariant with `χ 1 = 0` and bounded Hankel rank must vanish
identically (`∀ n, χ n = 0`); equivalently every non-trivial invariant has infinite Hankel rank,
contrasting with the universal unit antidiagonal Hankel determinant `|det H_D(binPoly n)| = 1`. -/
theorem cobham_biradix_automatic_orbit_exclusion :
    (∀ χ : ℕ → ℕ, (∀ n, χ n ≤ 1) → IsGenCollatzInvariant 1 χ → χ 1 = 0 →
      (∃ N₀ r : ℕ, HasBoundedHankelRank (fun n => (χ n : ℚ)) N₀ r) →
      ∀ n : ℕ, χ n = 0) ∧
    (∀ χ : ℕ → ℕ, (∀ n, χ n ≤ 1) → IsGenCollatzInvariant 1 χ → χ 1 = 0 →
      (∃ n : ℕ, 1 ≤ n ∧ χ n = 1) →
      ∀ N₀ r : ℕ, ¬ HasBoundedHankelRank (fun n => (χ n : ℚ)) N₀ r) ∧
    (∀ n : ℕ, 1 ≤ n →
      let D := bitLength2 n - 1
      |(hankelMatrix (binPoly n) D).det| = 1) := by
  have hvanish :
      ∀ χ : ℕ → ℕ, (∀ n, χ n ≤ 1) → IsGenCollatzInvariant 1 χ → χ 1 = 0 →
        (∃ N₀ r : ℕ, HasBoundedHankelRank (fun n => (χ n : ℚ)) N₀ r) →
        ∀ n : ℕ, χ n = 0 := by
    intro χ hb hinv h1 hrank n
    have hinv0 : IsGenCollatzInvariant (3 ^ 0) χ := by simpa using hinv
    have hconst := (schafke_singer_sigma2_sigma3_hankel_rank_one_collapse 0 χ hb hinv0 hrank).1
    cases n with
    | zero => exact hinv.1
    | succ n => rw [hconst (n + 1) (by omega), h1]
  refine ⟨hvanish, ?_, fun n hn => (hankel_determinant_unit_antidiagonal_rigidity.1 n hn).2⟩
  intro χ hb hinv h1 ⟨n, _, hn1⟩ N₀ r hrank
  have h0 := hvanish χ hb hinv h1 ⟨N₀, r, hrank⟩ n
  omega

private lemma det_antidiag_field {F : Type*} [CommRing F] :
    ∀ {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) F),
      (∀ i j : Fin (N + 1), i.val + j.val = N → M i j = 1) →
      (∀ i j : Fin (N + 1), N < i.val + j.val → M i j = 0) →
      M.det = (-1 : F) ^ (N * (N + 1) / 2)
  | 0, M, hdiag, _ => by
    rw [Matrix.det_fin_one]
    simp [hdiag 0 0 rfl]
  | N + 1, M, hdiag, hbelow => by
    rw [Matrix.det_succ_row M (Fin.last (N + 1)), Fin.sum_univ_succ]
    have hzero : ∀ j : Fin (N + 1),
        (-1 : F) ^ ((Fin.last (N + 1) : Fin (N + 2)) + j.succ : ℕ) * M (Fin.last (N + 1)) j.succ *
          Matrix.det (M.submatrix (Fin.last (N + 1)).succAbove j.succ.succAbove) = 0 := by
      intro j
      have hgt : N + 1 < (Fin.last (N + 1) : Fin (N + 2)).val + j.succ.val := by
        simp only [Fin.val_last, Fin.val_succ]; omega
      rw [hbelow _ _ hgt, mul_zero, zero_mul]
    rw [Finset.sum_eq_zero (fun j _ => hzero j), add_zero]
    have h0_eq : M (Fin.last (N + 1)) 0 = 1 := hdiag (Fin.last (N + 1)) 0 (by simp)
    have hsub : Matrix.det (M.submatrix (Fin.last (N + 1)).succAbove (0 : Fin (N + 2)).succAbove) =
        (-1 : F) ^ (N * (N + 1) / 2) := by
      apply det_antidiag_field
      · intro i j hij
        rw [Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero]
        apply hdiag
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
      · intro i j hij
        rw [Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero]
        apply hbelow
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
    have hexp_idx : ((Fin.last (N + 1) : Fin (N + 2)) + (0 : Fin (N + 2)) : ℕ) = N + 1 := by simp
    have hexp_tri : N + 1 + N * (N + 1) / 2 = (N + 1) * (N + 2) / 2 := by
      have hnum : (N + 1) * (N + 2) = 2 * (N + 1) + N * (N + 1) := by ring
      rw [hnum, Nat.mul_add_div (by decide : 0 < 2)]
    rw [hexp_idx, h0_eq, mul_one, hsub, ← pow_add, hexp_tri]

/-- **Theorem 17 (Foil `F2` `d = 5` Sharp Hankel Rank-`5` Rational Witness):**
`foilChi5` is a `{0, 1}`-valued `3n + 5` invariant with rational worldsheet partition
`Θ_{foilChi5}(z) = z^5 / (1 - z^5)`, non-vanishing `5 × 5` Hankel minor `det = 1`
(`¬ HasBoundedHankelRank ... 1 4`), and exact bounded Hankel rank `5` (`HasBoundedHankelRank ... 1 5`). -/
theorem foil_f2_d5_hankel_rank_five_rational_witness :
    (IsGenCollatzInvariant 5 foilChi5 ∧ ∀ n, foilChi5 n ≤ 1) ∧
    (∀ z : ℝ, |z| < 1 → worldsheetPartition foilChi5 z = z ^ 5 / (1 - z ^ 5)) ∧
    ((genHankelMatrix (fun n => (foilChi5 n : ℚ)) 1 5 Fin.val Fin.val).det = 1 ∧
      ¬ HasBoundedHankelRank (fun n => (foilChi5 n : ℚ)) 1 4) ∧
    HasBoundedHankelRank (fun n => (foilChi5 n : ℚ)) 1 5 := by
  have h5 := (gen_collatz_periodic_partition_iff_not_three_pow
    (d := 5) (by decide) (by decide)).2 5 (by decide) (by decide) (by decide)
  have hdet5 : (genHankelMatrix (fun n => (foilChi5 n : ℚ)) 1 5 Fin.val Fin.val).det = 1 := by
    have h := det_antidiag_field (F := ℚ) (N := 4)
      (genHankelMatrix (fun n => (foilChi5 n : ℚ)) 1 5 Fin.val Fin.val)
      (fun i j hij => by
        simp only [genHankelMatrix, Matrix.of_apply, foilChi5]
        have heq : 1 + i.val + j.val = 5 := by omega
        simp [heq])
      (fun i j hij => by
        simp only [genHankelMatrix, Matrix.of_apply, foilChi5]
        have hlo : 6 ≤ 1 + i.val + j.val := by omega
        have hhi : 1 + i.val + j.val ≤ 9 := by omega
        have hnd : ¬ (5 ∣ 1 + i.val + j.val) := by omega
        simp [hnd])
    norm_num at h
    exact h
  have hnot4 : ¬ HasBoundedHankelRank (fun n => (foilChi5 n : ℚ)) 1 4 := by
    intro h4
    have h0 := h4 Fin.val Fin.val
    rw [hdet5] at h0
    norm_num at h0
  have hrank5 : HasBoundedHankelRank (fun n => (foilChi5 n : ℚ)) 1 5 := by
    refine (kronecker_bounded_hankel_rank_iff_rational_series
      (fun n => (foilChi5 n : ℚ)) 1 5).mpr ?_
    refine ⟨Polynomial.X ^ 5, 1 - Polynomial.X ^ 5, ?_, ?_, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun p : Polynomial ℚ => p.coeff 0) h0
      simp at hc
    · have hd : (1 - Polynomial.X ^ 5 : Polynomial ℚ).natDegree ≤ max (1 : Polynomial ℚ).natDegree
          (Polynomial.X ^ 5 : Polynomial ℚ).natDegree := Polynomial.natDegree_sub_le _ _
      simpa using hd
    · have hX5 : (Polynomial.X ^ 5 : Polynomial ℚ).degree ≤ (5 : WithBot ℕ) :=
        Polynomial.degree_X_pow_le 5
      exact lt_of_le_of_lt hX5 (by decide)
    · ext k
      simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X,
        sub_mul, one_mul, map_sub]
      by_cases hk : k < 5
      · have hnot : ¬ 5 ≤ k := by omega
        rw [PowerSeries.coeff_X_pow_mul',
          show (if 5 ≤ k then (PowerSeries.mk fun n => (foilChi5 n : ℚ)).coeff (k - 5) else 0) = 0 by
            simp [hnot],
          sub_zero, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
        have hnd : k = 0 ∨ ¬ (5 ∣ k) := by omega
        rcases hnd with rfl | hnd
        · simp [foilChi5]
        · simp [foilChi5, hnd, show k ≠ 5 by omega]
      · have hle : 5 ≤ k := by omega
        rw [PowerSeries.coeff_X_pow_mul',
          show (if 5 ≤ k then (PowerSeries.mk fun n => (foilChi5 n : ℚ)).coeff (k - 5) else 0) =
            (PowerSeries.mk fun n => (foilChi5 n : ℚ)).coeff (k - 5) by simp [hle],
          PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
        by_cases hk5 : k = 5
        · subst hk5
          simp [foilChi5]
        · have hne0 : k ≠ 0 := by omega
          have hsub_ne0 : k - 5 ≠ 0 := by omega
          have hdvd_iff : 5 ∣ k ↔ 5 ∣ k - 5 := by
            constructor
            · rintro ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
            · rintro ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
          simp only [foilChi5, hne0, hsub_ne0, ↓reduceIte, hdvd_iff, show k ≠ 5 by omega]
          split_ifs <;> ring
  exact ⟨⟨h5.1, h5.2.1⟩, h5.2.2, ⟨hdet5, hnot4⟩, hrank5⟩

private lemma syracuseZModFold_diff_dvd {N : ℕ} (c : ℕ → ZMod (3 ^ N)) :
    ∀ (t : ℕ) (x y : ZMod (3 ^ N)),
      ∃ w : ZMod (3 ^ N), syracuseZModFold N c t x - syracuseZModFold N c t y = 3 ^ t * w
  | 0, x, y => ⟨x - y, by simp [syracuseZModFold]⟩
  | t + 1, x, y => by
    obtain ⟨w, hw⟩ := syracuseZModFold_diff_dvd c t x y
    refine ⟨c t * w, ?_⟩
    dsimp [syracuseZModFold]
    calc
      (3 * syracuseZModFold N c t x + 1) * c t - (3 * syracuseZModFold N c t y + 1) * c t
          = 3 * (syracuseZModFold N c t x - syracuseZModFold N c t y) * c t := by ring
      _ = 3 * (3 ^ t * w) * c t := by rw [hw]
      _ = 3 ^ (t + 1) * (c t * w) := by rw [pow_succ']; ring

/-- **Theorem 18 (Campaign 3 `p`-adic / Tao / Mahler Tier-3 Synthesis):**
Unifies all Campaign 3 barriers and positive exclusion theorems:
1. `W2-C` dynamic pairwise-coprime CRT exclusion (`FixedPrimeSetBarrier`).
2. Unbounded prime divisors of `2^S - 3^A` (`∀ B, ∃ S A q, ...`).
3. `N`-step `ZMod (3^N)` affine Syracuse memory erasure (`syracuseZModFold N c N x = syracuseZModFold N c N y`).
4. Schäfke-Singer rank-`1` collapse for `3n + 3^a` invariants of bounded Hankel rank.
5. Foil `F2` (`d = 5`) sharp rank-`5` rational worldsheet witness `foilChi5`. -/
theorem campaign3_padic_tao_mahler_tier3_synthesis :
    (∀ (P : Finset ℕ) (Q : ℕ), 0 < Q → (P : Set ℕ).Pairwise Nat.Coprime →
      (∀ m ∈ P, m ∣ Q) → Q < ∏ m ∈ P, m → False) ∧
    (∀ B : ℕ, ∃ S A q : ℕ,
      1 ≤ S ∧ 1 ≤ A ∧ 3 ^ A < 2 ^ S ∧ q.Prime ∧ B < q ∧ q ∣ (2 ^ S - 3 ^ A)) ∧
    (∀ (N : ℕ) (c : ℕ → ZMod (3 ^ N)) (x y : ZMod (3 ^ N)),
      syracuseZModFold N c N x = syracuseZModFold N c N y) ∧
    (∀ (a : ℕ) (χ : ℕ → ℕ), (∀ n, χ n ≤ 1) → IsGenCollatzInvariant (3 ^ a) χ →
      (∃ N₀ r : ℕ, HasBoundedHankelRank (fun n => (χ n : ℚ)) N₀ r) →
      (∀ n, 1 ≤ n → χ n = χ 1) ∧
      HasBoundedHankelRank (fun n => (χ n : ℚ)) 1 1 ∧
      (∀ z : ℝ, |z| < 1 → worldsheetPartition χ z = (χ 1 : ℝ) * (z / (1 - z)))) ∧
    ((IsGenCollatzInvariant 5 foilChi5 ∧ ∀ n, foilChi5 n ≤ 1) ∧
      (∀ z : ℝ, |z| < 1 → worldsheetPartition foilChi5 z = z ^ 5 / (1 - z ^ 5)) ∧
      ((genHankelMatrix (fun n => (foilChi5 n : ℚ)) 1 5 Fin.val Fin.val).det = 1 ∧
        ¬ HasBoundedHankelRank (fun n => (foilChi5 n : ℚ)) 1 4) ∧
      HasBoundedHankelRank (fun n => (foilChi5 n : ℚ)) 1 5) := by
  refine ⟨dynamic_pairwise_coprime_crt_exclusion, ?_, ?_,
    schafke_singer_sigma2_sigma3_hankel_rank_one_collapse,
    foil_f2_d5_hankel_rank_five_rational_witness⟩
  · intro B
    obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max (B + 1) 5)
    have hq5 : 5 ≤ q := le_trans (le_max_right _ _) hq_ge
    have hBq : B < q := lt_of_lt_of_le (Nat.lt_succ_self B) (le_trans (le_max_left _ _) hq_ge)
    have hcop2 : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr (fun hd => by
      have := hq_prime.dvd_iff_eq (by decide : (2 : ℕ) ≠ 1) |>.mp hd; omega)
    have hcop3 : Nat.Coprime 3 q := Nat.prime_three.coprime_iff_not_dvd.mpr (fun hd => by
      have := hq_prime.dvd_iff_eq (by decide : (3 : ℕ) ≠ 1) |>.mp hd; omega)
    have hcop6 : Nat.Coprime 6 q := by simpa using hcop2.mul_left hcop3
    have hbar := fixed_coprime6_modulus_infinite_evader_barrier q (by omega) hcop6 0
    have hφ_pos : 1 ≤ q.totient := Nat.totient_pos.mpr (by omega)
    refine ⟨(2 + q + 0) * q.totient, q.totient, q, ?_, hφ_pos, hbar.1, hq_prime, hBq, hbar.2.1⟩
    nlinarith
  · intro N c x y
    obtain ⟨w, hw⟩ := syracuseZModFold_diff_dvd c N x y
    have h3N : (3 : ZMod (3 ^ N)) ^ N = 0 := by
      change ((3 : ℕ) : ZMod (3 ^ N)) ^ N = 0
      rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [h3N, zero_mul] at hw
    exact sub_eq_zero.mp hw

end InvariantFilterSoundness
