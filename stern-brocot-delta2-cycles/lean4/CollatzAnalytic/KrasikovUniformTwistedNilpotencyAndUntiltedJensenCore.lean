/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Basic.Complex.Basic
import CollatzAnalytic.KrasikovUniformTwistedNilpotencyAndUntiltedJensenBase

/-!
# Universal Twisted Rank-1 Spectrum, Untilted DV/Jensen Bound & `SB #677` Contrast (`SB #701` Core)

Unconditional, non-closing Side-A theorems (`collatz_conjecture_closed = false`; zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub
imports; zero private helper clones), extending `SB #701` Base with:

1. **Exact Minimal-Polynomial, Spectrum, Trace, Charpoly & Fredholm Determinant (Part A.3):**
   Via the exact direct-sum decomposition `K^N ≃ K × ker(l)` where `l(x) = N^{-1} ∑ x_i`,
   for every non-Wieferich primitive-root odd prime `p`, every `B ≥ 3`, `0 < w_e < 1`, and every
   positive `mod p^2`-measurable weight `w : Fin p → ℝ` (`μ_w = haarMeanW p w`):
   - `(M_w - μ_w I) * M_w^{B-2} = 0`,
   - Every eigenvalue `λ` of `M_w` over `ℝ` or `ℂ` satisfies `λ = 0 ∨ λ = μ_w`,
   - `M_w.charpoly = (X - C μ_w) * X^{N - 1}`,
   - `tr(M_w^m) = μ_w^m` for ALL `m ≥ 1`,
   - `det(I - z M_w) = 1 - μ_w z` over both `ℝ` and `ℂ`,
   - Exact instantiations to `w = 1` (`P_{unif, row}`), `w = S_{p, α}` (`L_unif`), and
     `w = S_{p, α}^β` (`SB #700` `tiltedUnifOp`).
2. **Universal Untilted-Policy Stationary DV/Jensen Lower Bound (Part B.1):**
   For every strictly positive row-stochastic Markov chain `P` with stationary probability `mu`
   and positive potential `S`, `∑ i, mu i * Real.log (S i) ≤ Real.log rho` for every positive
   right eigenpair `(rho, v)` of `diag(S) P` (via `SB #698` `doob_dv_variational_le`),
   instantiated directly to `L_{σ, B} = diag(S_{p, w_e}) P_{σ, row, B}` for every policy `σ`.
3. **Certified `SB #677` Contrast (Part B.2):**
   Explicit `det1` lift-dependent `p = 3, B = 4` witness where `P_unif^2 = (1/9) 1 1^T`,
   while `L_unif^2` has two distinct non-proportional rows (`2 × 2` minor `-c (1 - c) / 54 ≠ 0`
   for all `0 < c < 1`, and `-11 / 60000 ≠ 0` at `c = 1 / 100`), hence is NOT rank `1`.
4. **Principal Declaration:** `krasikov_uniform_twisted_nilpotency_and_untilted_jensen_core`.
-/

namespace CollatzAnalytic.KrasikovUniformTwistedNilpotencyAndUntiltedJensenCore

noncomputable section

open scoped BigOperators Classical
open Real Polynomial
open CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumBase
open CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumCore
open CollatzAnalytic.KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleDlog
open CollatzAnalytic.KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleCore
open CollatzAnalytic.KrasikovDelayedControlPercolationAndFeynmanKacCGFBase
open CollatzAnalytic.KrasikovDelayedControlPercolationAndFeynmanKacCGFCore
open CollatzAnalytic.KrasikovUniformTwistedNilpotencyAndUntiltedJensenBase

/-! ## 1. Universal Rank-`1` Power Spectral Theorem (Over Any Characteristic-`0` Field `K`) -/

/-- Exact spectral consequences for any `n × n` matrix `M` over a characteristic-`0` field `K`
whose `r`-th power (`r ≥ 1`) collapses to `μ^r * v * l` with `l(v) = 1`, `M v = μ v`, `l ∘ M = μ l`. -/
theorem rank1_pow_spectral_over_field {K : Type*} [Field K] [CharZero K]
    {n r : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) K) (μ : K) (v : Fin n → K)
    (hnorm : (n : K)⁻¹ * ∑ i : Fin n, v i = 1) (heig : M.mulVec v = μ • v)
    (hleft : ∀ j : Fin n, ∑ i : Fin n, M i j = μ)
    (hpow : ∀ i j : Fin n, (M ^ r) i j = μ ^ r * v i * (n : K)⁻¹) :
    (∀ m : ℕ, 1 ≤ m → Matrix.trace (M ^ m) = μ ^ m) ∧
    (M.charpoly = (X - C μ) * X ^ (n - 1)) ∧
    (∀ z : K, (1 - z • M).det = 1 - μ * z) ∧
    (∀ lam : K, (∃ x : Fin n → K, x ≠ 0 ∧ M.mulVec x = lam • x) → lam = 0 ∨ lam = μ) := by
  let l : (Fin n → K) →ₗ[K] K :=
    { toFun := fun x => (n : K)⁻¹ * ∑ i : Fin n, x i
      map_add' := fun x y => by simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]; ring }
  have hl_v : l v = 1 := hnorm
  have hT_l : ∀ x : Fin n → K, l (M.mulVec x) = μ * l x := fun x => by
    change (n : K)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, M i j * x j = μ * ((n : K)⁻¹ * ∑ j : Fin n, x j)
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hleft, ← Finset.mul_sum]; ring
  have hpow_l : ∀ x : Fin n → K, (M ^ r).mulVec x = (μ ^ r * l x) • v := fun x => funext fun i => by
    change ∑ j : Fin n, (M ^ r) i j * x j = (μ ^ r * ((n : K)⁻¹ * ∑ j : Fin n, x j)) * v i
    simp_rw [hpow i, mul_assoc, ← Finset.mul_sum]; ring
  let S₀ : Submodule K (Fin n → K) := LinearMap.ker l
  have hT_S₀ : ∀ y : S₀, M.mulVec y.val ∈ S₀ := fun y => by
    change l (M.mulVec y.val) = 0; rw [hT_l, LinearMap.mem_ker.mp y.property, mul_zero]
  let T₀ : Module.End K S₀ :=
    { toFun := fun y => ⟨M.mulVec y.val, hT_S₀ y⟩
      map_add' := fun x y => Subtype.ext (Matrix.mulVec_add M x.val y.val)
      map_smul' := fun c x => Subtype.ext (Matrix.mulVec_smul M c x.val) }
  have hT₀_pow_val : ∀ (m : ℕ) (y : S₀), ((T₀ ^ m) y).val = (M ^ m).mulVec y.val := fun m => by
    induction m with
    | zero => intro y; simp [Matrix.one_mulVec]
    | succ k ih =>
      intro y; rw [pow_succ', mul_apply_eq_comp, pow_succ', ← Matrix.mulVec_mulVec]
      exact congrArg M.mulVec (ih y)
  have hT₀_nilp : T₀ ^ r = 0 := by
    apply LinearMap.ext; intro y; apply Subtype.ext
    rw [hT₀_pow_val, hpow_l, LinearMap.mem_ker.mp y.property, mul_zero, zero_smul]; rfl
  have hT₀_isNilp : IsNilpotent T₀ := ⟨r, hT₀_nilp⟩
  let e : (K × S₀) ≃ₗ[K] (Fin n → K) :=
    { toFun := fun p => p.1 • v + p.2.val
      map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, add_smul, Submodule.coe_add]; abel
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, SetLike.val_smul, smul_add, RingHom.id_apply]
      invFun := fun x => (l x, ⟨x - l x • v, by
        change l (x - l x • v) = 0; rw [map_sub, map_smul, smul_eq_mul, hl_v, mul_one, sub_self]⟩)
      left_inv := fun p => by
        have hlp : l (p.1 • v + p.2.val) = p.1 := by
          rw [map_add, map_smul, smul_eq_mul, hl_v, mul_one, LinearMap.mem_ker.mp p.2.property, add_zero]
        exact Prod.ext hlp (Subtype.ext (by
          change (p.1 • v + p.2.val) - l (p.1 • v + p.2.val) • v = p.2.val
          rw [hlp, add_sub_cancel_left]))
      right_inv := fun x => by change l x • v + (x - l x • v) = x; abel }
  have hfin_S₀ : Module.finrank K S₀ = n - 1 := by
    have hfp := e.finrank_eq
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun] at hfp; omega
  let b₀ : Module.Basis (Fin (Module.finrank K S₀)) K S₀ := Module.finBasis K S₀
  let b : Module.Basis (Unit ⊕ Fin (Module.finrank K S₀)) K (Fin n → K) :=
    ((Module.Basis.singleton Unit K).prod b₀).map e
  let B₀ : Matrix (Fin (Module.finrank K S₀)) (Fin (Module.finrank K S₀)) K :=
    LinearMap.toMatrix b₀ b₀ T₀
  let A₁ : Matrix Unit Unit K := Matrix.of fun _ _ => μ
  let B : Matrix (Unit ⊕ Fin (Module.finrank K S₀)) (Unit ⊕ Fin (Module.finrank K S₀)) K :=
    Matrix.fromBlocks A₁ 0 0 B₀
  have hb_inl : b (Sum.inl ()) = v := by simp [b, e]
  have hb_inr : ∀ k, b (Sum.inr k) = (b₀ k).val := fun k => by simp [b, e]
  have htoMat_eq : LinearMap.toMatrix b b M.toLin' = B := by
    ext i j; rw [LinearMap.toMatrix_apply]
    cases j with
    | inl w =>
      cases w; rw [show M.toLin' (b (Sum.inl ())) = μ • b (Sum.inl ()) by rw [hb_inl]; exact heig,
        map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
      cases i with | inl u => cases u; simp [B, A₁] | inr i' => simp [B]
    | inr k =>
      have hact : M.toLin' (b (Sum.inr k)) = ∑ i', B₀ i' k • b (Sum.inr i') := by
        rw [hb_inr]
        have hval : (T₀ (b₀ k)).val = ∑ i', (b₀.repr (T₀ (b₀ k)) i') • (b₀ i').val := by
          conv_lhs => rw [← b₀.sum_repr (T₀ (b₀ k))]
          simp only [Submodule.coe_sum, SetLike.val_smul]
        rw [show M.toLin' (b₀ k).val = (T₀ (b₀ k)).val from rfl, hval]
        exact Finset.sum_congr rfl fun i' _ => by
          rw [hb_inr]; dsimp only [B₀]; rw [LinearMap.toMatrix_apply]
      rw [hact, map_sum, show (∑ x, b.repr (B₀ x k • b (Sum.inr x))) i =
          ∑ x, (b.repr (B₀ x k • b (Sum.inr x))) i from by
            classical exact map_sum (Finsupp.applyAddHom i) _ _]
      simp_rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
      cases i with
      | inl u => simp [B]
      | inr i' =>
        rw [Finset.sum_eq_single i'] <;> [simp [B]; (intro j' _ hne; simp [hne]); (intro h; exact (h (Finset.mem_univ i')).elim)]
  have hchar_B₀ : B₀.charpoly = X ^ (n - 1) := by
    rw [← hfin_S₀, show B₀.charpoly = T₀.charpoly from LinearMap.charpoly_toMatrix T₀ b₀]
    exact hT₀_isNilp.charpoly_eq_X_pow_finrank
  have hchar_M : M.charpoly = (X - C μ) * X ^ (n - 1) := by
    have h1 : M.charpoly = B.charpoly := by
      rw [← Matrix.charpoly_toLin' M, ← LinearMap.charpoly_toMatrix M.toLin' b, htoMat_eq]
    rw [h1, Matrix.charpoly_fromBlocks_zero₁₂, hchar_B₀]
    congr 1; simp [Matrix.charpoly, Matrix.charmatrix, A₁]
  have hB₀_r : B₀ ^ r = 0 := by
    change (LinearMap.toMatrixAlgEquiv b₀ T₀) ^ r = 0
    rw [← map_pow, hT₀_nilp, map_zero]
  have htrace : ∀ m : ℕ, 1 ≤ m → Matrix.trace (M ^ m) = μ ^ m := fun m hm => by
    have htoMat_pow : LinearMap.toMatrix b b ((M ^ m).toLin') = B ^ m := by
      rw [show (M ^ m).toLin' = M.toLin' ^ m from
            map_pow (Matrix.toLinAlgEquiv (Pi.basisFun K (Fin n))) M m,
          show LinearMap.toMatrix b b (M.toLin' ^ m) = (LinearMap.toMatrix b b M.toLin') ^ m from
            map_pow (LinearMap.toMatrixAlgEquiv b) M.toLin' m, htoMat_eq]
    have htr_eq : Matrix.trace (M ^ m) = Matrix.trace (B ^ m) := by
      have h1 : LinearMap.trace K (Fin n → K) ((M ^ m).toLin') = Matrix.trace (M ^ m) := by
        rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n))]
        congr 1; exact LinearMap.toMatrix_toLin (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n)) (M ^ m)
      have h2 : LinearMap.trace K (Fin n → K) ((M ^ m).toLin') = Matrix.trace (B ^ m) := by
        rw [LinearMap.trace_eq_matrix_trace K b, ← htoMat_pow]
      exact h1.symm.trans h2
    have hBpow : ∀ k : ℕ, B ^ k = Matrix.fromBlocks (A₁ ^ k) 0 0 (B₀ ^ k) := fun k => by
      induction k with
      | zero => ext i j; cases i <;> cases j <;> simp [Matrix.one_apply]
      | succ k ih =>
        rw [pow_succ, ih, show B = Matrix.fromBlocks A₁ 0 0 B₀ from rfl,
            Matrix.fromBlocks_multiply]; simp [pow_succ]
    have hA₁pow : ∀ k : ℕ, A₁ ^ k = Matrix.of fun _ _ => μ ^ k := fun k => by
      induction k with
      | zero => ext u w; cases u; cases w; simp
      | succ k ih => ext u w; cases u; cases w; rw [pow_succ, ih]; simp [Matrix.mul_apply, A₁, pow_succ]
    have hB₀m_nilp : IsNilpotent (B₀ ^ m) :=
      ⟨r, by rw [← pow_mul, mul_comm, pow_mul, hB₀_r, zero_pow (by omega)]⟩
    have htr_B₀ : Matrix.trace (B₀ ^ m) = 0 :=
      (Matrix.isNilpotent_trace_of_isNilpotent hB₀m_nilp).eq_zero
    rw [htr_eq, hBpow m, hA₁pow m]
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₂]
    change (∑ _ : Unit, μ ^ m) + Matrix.trace (B₀ ^ m) = μ ^ m
    rw [htr_B₀, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_nsmul]
  have hdet : ∀ z : K, (1 - z • M).det = 1 - μ * z := fun z => by
    by_cases hz : z = 0
    · subst hz; simp
    · have hfac : (1 : Matrix (Fin n) (Fin n) K) - z • M =
          z • (Matrix.scalar (Fin n) (z⁻¹) - M) := by
        ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.scalar_apply,
          Matrix.one_apply, smul_eq_mul, Matrix.diagonal_apply]
        split_ifs
        · field_simp [hz]
        · ring
      rw [hfac, Matrix.det_smul, Fintype.card_fin]
      have hev : (Matrix.scalar (Fin n) (z⁻¹) - M).det = M.charpoly.eval (z⁻¹) := by
        have hmap := RingHom.map_det (Polynomial.evalRingHom (z⁻¹)) (Matrix.charmatrix M)
        rw [show M.charpoly.eval (z⁻¹) =
              Polynomial.evalRingHom (z⁻¹) (Matrix.charmatrix M).det from rfl, hmap]
        congr 1; ext i j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply,
          Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
          Polynomial.coe_evalRingHom]
        split_ifs <;> simp
      rw [hev, hchar_M, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have hz_pow : z ^ n * (z⁻¹) ^ (n - 1) = z := by
        rw [show z ^ n = z * z ^ (n - 1) by rw [← pow_succ', show n - 1 + 1 = n by omega],
            mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
      calc z ^ n * ((z⁻¹ - μ) * (z⁻¹) ^ (n - 1))
          = (z ^ n * (z⁻¹) ^ (n - 1)) * (z⁻¹ - μ) := by ring
        _ = z * (z⁻¹ - μ) := by rw [hz_pow]
        _ = 1 - μ * z := by field_simp [hz]
  have heigs : ∀ lam : K, (∃ x : Fin n → K, x ≠ 0 ∧ M.mulVec x = lam • x) →
      lam = 0 ∨ lam = μ := fun lam ⟨x, hx0, hx⟩ => by
    have hpow_eig : ∀ m : ℕ, (M ^ m).mulVec x = (lam ^ m) • x := fun m => by
      induction m with
      | zero => simp [Matrix.one_mulVec]
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hx, smul_smul, pow_succ']
        rw [mul_comm]
    have hmul : ((M - μ • 1) * M ^ r).mulVec x = 0 := by
      have hann : M * M ^ r = μ • M ^ r := by
        ext i j; rw [← pow_succ', pow_succ, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
        calc ∑ k : Fin n, (M ^ r) i k * M k j
            = ∑ k : Fin n, (μ ^ r * v i * (n : K)⁻¹) * M k j :=
                Finset.sum_congr rfl fun k _ => by rw [hpow i k]
          _ = (μ ^ r * v i * (n : K)⁻¹) * ∑ k : Fin n, M k j := (Finset.mul_sum ..).symm
          _ = μ * (M ^ r) i j := by rw [hleft j, hpow i j]; ring
      rw [sub_mul, Matrix.smul_mul, one_mul, hann, sub_self, Matrix.zero_mulVec]
    have hval : ((lam - μ) * lam ^ r) • x = 0 := by
      rw [← Matrix.mulVec_mulVec, hpow_eig, Matrix.mulVec_smul, Matrix.sub_mulVec,
          Matrix.smul_mulVec, Matrix.one_mulVec, hx, ← sub_smul, smul_smul, mul_comm] at hmul
      exact hmul
    rcases smul_eq_zero.mp hval with hsc | hxz
    · rcases mul_eq_zero.mp hsc with h1 | h2
      · exact Or.inr (sub_eq_zero.mp h1)
      · exact Or.inl (eq_zero_of_pow_eq_zero h2)
    · exact (hx0 hxz).elim
  exact ⟨htrace, hchar_M, hdet, heigs⟩

/-- **Exact Minimal-Polynomial, Spectrum, Trace, Charpoly & Fredholm Determinant (`SB #701` Part A.3):**
applied to `M_w = diag(w) P_{unif, row, B}` over both `ℝ` and `ℂ`. -/
theorem twistedUnifMat_full_spectrum {p B : ℕ} {w_e : ℝ} (w : Fin p → ℝ)
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hB : 3 ≤ B) (hw0 : 0 < w_e) (hw1 : w_e < 1) (hw : ∀ r, 0 < w r) :
    let M := twistedUnifMat p B hp.pos w_e w
    let MC := M.map (algebraMap ℝ ℂ)
    let μ := haarMeanW p w
    ((M - μ • (1 : Matrix (Fin (p ^ (B - 2))) (Fin (p ^ (B - 2))) ℝ)) * M ^ (B - 2) = 0) ∧
    (∀ m : ℕ, 1 ≤ m → Matrix.trace (M ^ m) = μ ^ m) ∧
    (M.charpoly = (X - C μ) * X ^ (p ^ (B - 2) - 1)) ∧
    (∀ z : ℝ, (1 - z • M).det = 1 - μ * z) ∧
    (∀ z : ℂ, (1 - z • MC).det = 1 - (μ : ℂ) * z) ∧
    (∀ lam : ℝ, (∃ x ≠ 0, M.mulVec x = lam • x) → lam = 0 ∨ lam = μ) ∧
    (∀ lam : ℂ, (∃ x ≠ 0, MC.mulVec x = lam • x) → lam = 0 ∨ lam = (μ : ℂ)) := by
  intro M MC μ
  have hcol := twistedUnifMat_pow_rank1_collapse w hp hp_odd hprim hnw hB hw0 hw1 hw
  have hspR := rank1_pow_spectral_over_field (K := ℝ) (pow_pos hp.pos _) M μ
    (twistedRightVec p B hp.pos w_e w) hcol.2.1 hcol.2.2.2.2.1
    (fun j => twistedUnifOp_left_eigenvector w hp hp_odd hprim hnw hB hw0 hw1 j) hcol.2.2.1
  have hmap_pow : MC ^ (B - 2) = (M ^ (B - 2)).map (algebraMap ℝ ℂ) :=
    (RingHom.map_pow (algebraMap ℝ ℂ).mapMatrix M (B - 2)).symm
  have hspC := rank1_pow_spectral_over_field (K := ℂ) (n := p ^ (B - 2)) (r := B - 2)
    (pow_pos hp.pos _) MC (μ : ℂ) (fun u => (twistedRightVec p B hp.pos w_e w u : ℂ))
    (by have h := congrArg (fun x : ℝ => (x : ℂ)) hcol.2.1; push_cast at h ⊢; exact h)
    (funext fun u => by
      have h := congrArg (fun x : ℝ => (x : ℂ)) (congrFun hcol.2.2.2.2.1 u)
      change ∑ v, (M u v : ℂ) * (twistedRightVec p B hp.pos w_e w v : ℂ) =
        (μ : ℂ) * (twistedRightVec p B hp.pos w_e w u : ℂ)
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
      push_cast at h; exact h)
    (fun j => by
      have h := congrArg (fun x : ℝ => (x : ℂ))
        (twistedUnifOp_left_eigenvector w hp hp_odd hprim hnw hB hw0 hw1 j)
      change ∑ i, (M i j : ℂ) = (μ : ℂ); push_cast at h; exact h)
    (fun i j => by
      rw [hmap_pow]
      have h := congrArg (fun x : ℝ => (x : ℂ)) (hcol.2.2.1 i j)
      change ((M ^ (B - 2)) i j : ℂ) = (μ : ℂ) ^ (B - 2) *
        (twistedRightVec p B hp.pos w_e w i : ℂ) * ((p ^ (B - 2) : ℕ) : ℂ)⁻¹
      push_cast at h ⊢; exact h)
  exact ⟨hcol.2.2.2.2.2.1, hspR.1, hspR.2.1, hspR.2.2.1, hspC.2.2.1, hspR.2.2.2, hspC.2.2.2⟩

/-! ## 2. Universal Untilted-Policy Stationary DV/Jensen Lower Bound (Part B.1) -/

/-- **Zero-KL Donsker-Varadhan / Jensen Lower Bound:**
For every strictly positive row-stochastic Markov chain `P` with stationary probability `mu`
and positive potential `S`, any positive right eigenpair `(rho, v)` of `diag(S) P` satisfies
`∑ i, mu i * Real.log (S i) ≤ Real.log rho`. -/
theorem untilted_stationary_dv_jensen_le {n : ℕ} {P : Fin n → Fin n → ℝ}
    {S mu v : Fin n → ℝ} {rho : ℝ}
    (hP_pos : ∀ i j, 0 < P i j) (hP_row : ∀ i, ∑ j : Fin n, P i j = 1)
    (hmu_nn : ∀ i, 0 ≤ mu i) (hmu_sum : ∑ i : Fin n, mu i = 1)
    (hmu_stat : ∀ j, ∑ i : Fin n, mu i * P i j = mu j)
    (hS_pos : ∀ i, 0 < S i) (hrho : 0 < rho) (hv : ∀ i, 0 < v i)
    (hRv : ∀ i, ∑ j : Fin n, (S i * P i j) * v j = rho * v i) :
    ∑ i : Fin n, mu i * Real.log (S i) ≤ Real.log rho := by
  have hdv := doob_dv_variational_le (L := fun i j => S i * P i j) (P := P)
    (fun i j => mul_pos (hS_pos i) (hP_pos i j)) hrho hv hRv hmu_nn hmu_sum hP_pos hP_row hmu_stat
  have hcancel : ksEntropy mu P +
      ∑ i : Fin n, ∑ j : Fin n, edgeMeas mu P i j * Real.log (S i * P i j) =
      ∑ i : Fin n, mu i * Real.log (S i) := by
    unfold ksEntropy; rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun j _ => show
        -(edgeMeas mu P i j * Real.log (P i j)) + edgeMeas mu P i j * Real.log (S i * P i j) =
        edgeMeas mu P i j * Real.log (S i) by
      rw [Real.log_mul (hS_pos i).ne' (hP_pos i j).ne']; ring), ← Finset.sum_mul]
    unfold edgeMeas; rw [← Finset.mul_sum, hP_row i, mul_one]
  linarith [hdv, hcancel]

/-- **Instantiation to Every Syracuse Policy `σ` (`B ≥ 3`):**
for every policy `σ`, stationary probability `mu` of `P_{σ, row, B}`, and positive right
eigenpair `(rho, v)` of `L_{σ, B} = diag(S_{p, w_e}) P_{σ, row, B}`,
`∑ u, mu u * Real.log (S_{p, w_e}(u mod p)) ≤ Real.log rho`. -/
theorem entryBand_policy_stationary_dv_jensen_le {p B : ℕ} {w_e rho : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hB : 3 ≤ B) (hw0 : 0 < w_e) (hw1 : w_e < 1)
    (σ : Fin (p ^ (B - 2)) → Fin p)
    (mu v : Fin (p ^ (B - 2)) → ℝ)
    (hmu_nn : ∀ u, 0 ≤ mu u) (hmu_sum : ∑ u : Fin (p ^ (B - 2)), mu u = 1)
    (hmu_stat : ∀ u', ∑ u : Fin (p ^ (B - 2)), mu u * pPolicyRow p B hp.pos w_e σ u u' = mu u')
    (hrho : 0 < rho) (hv : ∀ u, 0 < v u)
    (hRv : ∀ u, ∑ u' : Fin (p ^ (B - 2)), entryKernelPolicy p B w_e σ u u' * v u' = rho * v u) :
    ∑ u : Fin (p ^ (B - 2)),
      mu u * Real.log (modP2RowSum p w_e ⟨u.val % p, Nat.mod_lt _ hp.pos⟩) ≤ Real.log rho := by
  have hS_pos : ∀ u : Fin (p ^ (B - 2)),
      0 < modP2RowSum p w_e ⟨u.val % p, Nat.mod_lt _ hp.pos⟩ := fun u =>
    modP2RowSum_pos _ hp hp_odd hprim hnw hw0 hw1
  have hP_pos : ∀ u u' : Fin (p ^ (B - 2)), 0 < pPolicyRow p B hp.pos w_e σ u u' := fun u u' =>
    div_pos (entryKernelInf_pos hp hw0 hw1 _ _) (hS_pos u)
  have hP_row : ∀ u : Fin (p ^ (B - 2)),
      ∑ u' : Fin (p ^ (B - 2)), pPolicyRow p B hp.pos w_e σ u u' = 1 := fun u => by
    unfold pPolicyRow; rw [← Finset.sum_div]
    have hsum : ∑ u' : Fin (p ^ (B - 2)), entryKernelPolicy p B w_e σ u u' =
        modP2RowSum p w_e ⟨u.val % p, Nat.mod_lt _ hp.pos⟩ := by
      have h1 := entryKernelInf_rowSum_eq hp hp_odd hprim hnw hB hw0 hw1
        (ku := u.val + (σ u).val * p ^ (B - 2))
      have hmod : (u.val + (σ u).val * p ^ (B - 2)) % p = u.val % p := by
        rcases dvd_pow_self p (by omega : B - 2 ≠ 0) with ⟨s, hs⟩
        rw [show (σ u).val * p ^ (B - 2) = p * ((σ u).val * s) by rw [hs]; ring,
            Nat.add_mul_mod_self_left]
      rwa [show (⟨(u.val + (σ u).val * p ^ (B - 2)) % p, Nat.mod_lt _ hp.pos⟩ : Fin p) =
        ⟨u.val % p, Nat.mod_lt _ hp.pos⟩ from Fin.ext hmod] at h1
    rw [hsum, div_self (hS_pos u).ne']
  have hRv' : ∀ u : Fin (p ^ (B - 2)),
      ∑ u' : Fin (p ^ (B - 2)),
        (modP2RowSum p w_e ⟨u.val % p, Nat.mod_lt _ hp.pos⟩ * pPolicyRow p B hp.pos w_e σ u u') *
          v u' = rho * v u := fun u => by
    rw [← hRv u]; refine Finset.sum_congr rfl fun u' _ => ?_
    unfold pPolicyRow; rw [mul_div_cancel₀ _ (hS_pos u).ne']
  exact untilted_stationary_dv_jensen_le hP_pos hP_row hmu_nn hmu_sum hmu_stat hS_pos hrho hv hRv'

/-! ## 3. Certified `SB #677` Lift-Dependent Non-Nilpotent Contrast (Part B.2) -/

/-- Lift-dependent `det1` weight at `p = 3` (`W(t, d)` depends on lift digit `t` when `d = 0`). -/
def sb677Det1Weight (c : ℝ) (t d : Fin 3) : ℝ :=
  if d.val = 0 then (if t.val = 0 then c else (3 - c) / 2) else 1

/-- Exact `p = 3, B = 4` (`N = 9`) De Bruijn shift `P_{unif}`. -/
def sb677Det1PUnifMat : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun u u' => if u'.val % 3 = u.val / 3 then (1 / 3 : ℝ) else 0
/-- Exact `p = 3, B = 4` (`N = 9`) lift-dependent `L_{unif}` operator. -/
def sb677Det1LUnifMat (c : ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun u u' =>
    if u'.val % 3 = u.val / 3 then
      (1 / 3 : ℝ) * sb677Det1Weight c ⟨u'.val / 3, by omega⟩ ⟨u.val / 3, by omega⟩
    else 0

/-- Symbolic `(u, u')` entry of the `2`-step De Bruijn shift (`v = u / 3 + 3 * (u' % 3)`). -/
lemma sb677Det1_shift_sq (f : Fin 9 → Fin 9 → ℝ) (u u' : Fin 9) :
    ∑ v : Fin 9, (if v.val % 3 = u.val / 3 then f u v else 0) *
      (if u'.val % 3 = v.val / 3 then f v u' else 0) =
    f u ⟨u.val / 3 + 3 * (u'.val % 3), by omega⟩ *
      f ⟨u.val / 3 + 3 * (u'.val % 3), by omega⟩ u' := by
  let v0 : Fin 9 := ⟨u.val / 3 + 3 * (u'.val % 3), by omega⟩
  rw [Finset.sum_eq_single v0]
  · have h1 : v0.val % 3 = u.val / 3 := by dsimp [v0]; omega
    have h2 : u'.val % 3 = v0.val / 3 := by dsimp [v0]; omega
    simp only [h1, h2, ↓reduceIte]
    have hv0_eq : (⟨u.val / 3 + 3 * (v0.val / 3), by omega⟩ : Fin 9) = v0 :=
      Fin.ext (by dsimp [v0]; omega)
    rw [hv0_eq]
  · intro v _ hne
    have hnot : ¬ (v.val % 3 = u.val / 3 ∧ u'.val % 3 = v.val / 3) := fun ⟨h1, h2⟩ =>
      hne (Fin.ext (by dsimp [v0]; omega))
    by_cases h1 : v.val % 3 = u.val / 3
    · have h2 : u'.val % 3 ≠ v.val / 3 := fun h => hnot ⟨h1, h⟩
      simp [h2]
    · simp [h1]
  · intro h; exact (h (Finset.mem_univ v0)).elim

/-- Exact `p = 3, B = 4` (`N = 9`) De Bruijn fibre sum reindexed to `Fin 3`. -/
lemma sb677Det1_row_sum_eq (u : Fin 9) (f : Fin 3 → ℝ) :
    ∑ u' ∈ Finset.univ.filter (fun u' : Fin 9 => u'.val % 3 = u.val / 3),
      f ⟨u'.val / 3, by omega⟩ = ∑ t : Fin 3, f t :=
  Finset.sum_nbij (fun u' => (⟨u'.val / 3, by omega⟩ : Fin 3))
    (fun _ _ => Finset.mem_univ _)
    (fun a ha b hb h => Fin.ext (by
      have h1 : a.val % 3 = u.val / 3 := (Finset.mem_filter.mp ha).2
      have h2 : b.val % 3 = u.val / 3 := (Finset.mem_filter.mp hb).2
      have h3 : a.val / 3 = b.val / 3 := congrArg Fin.val h; omega))
    (fun t _ => ⟨⟨u.val / 3 + 3 * t.val, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
      Fin.ext (by dsimp only; omega)⟩)
    (fun _ _ => rfl)

/-- **Certified `SB #677` Contrast (`p = 3, B = 4`, `0 < c < 1`):**
`P_unif` is doubly stochastic with `P_unif^2 = (1/9) 1 1^T`, `L_unif` is row-stochastic,
and `L_unif^2` has exact `2 × 2` minor `-c (1 - c) / 54 ≠ 0` (so NOT rank `1`). -/
theorem sb677_det1_nonnilpotent_contrast {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (∀ u : Fin 9, ∑ u' : Fin 9, sb677Det1PUnifMat u u' = 1) ∧
    (∀ u' : Fin 9, ∑ u : Fin 9, sb677Det1PUnifMat u u' = 1) ∧
    (∀ u u' : Fin 9, (sb677Det1PUnifMat ^ 2) u u' = 1 / 9) ∧
    (∀ u : Fin 9, ∑ u' : Fin 9, sb677Det1LUnifMat c u u' = 1) ∧
    ((sb677Det1LUnifMat c ^ 2) 0 0 = c ^ 2 / 9 ∧ (sb677Det1LUnifMat c ^ 2) 0 1 = (3 - c) / 18 ∧
      (sb677Det1LUnifMat c ^ 2) 3 0 = c / 9 ∧ (sb677Det1LUnifMat c ^ 2) 3 1 = 1 / 9) ∧
    ((sb677Det1LUnifMat c ^ 2) 0 0 * (sb677Det1LUnifMat c ^ 2) 3 1 -
      (sb677Det1LUnifMat c ^ 2) 0 1 * (sb677Det1LUnifMat c ^ 2) 3 0 = -c * (1 - c) / 54) ∧
    (¬ ∃ (f g : Fin 9 → ℝ), ∀ u u' : Fin 9, (sb677Det1LUnifMat c ^ 2) u u' = f u * g u') := by
  have hP_row : ∀ u : Fin 9, ∑ u' : Fin 9, sb677Det1PUnifMat u u' = 1 := fun u => by
    rw [show ∑ u' : Fin 9, sb677Det1PUnifMat u u' =
          ∑ u' ∈ Finset.univ.filter (fun u' : Fin 9 => u'.val % 3 = u.val / 3), (1 / 3 : ℝ) by
        rw [Finset.sum_filter]; rfl, sb677Det1_row_sum_eq u (fun _ => (1 / 3 : ℝ))]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hP_col : ∀ u' : Fin 9, ∑ u : Fin 9, sb677Det1PUnifMat u u' = 1 := fun u' => by
    have hbij : ∑ u ∈ Finset.univ.filter (fun u : Fin 9 => u.val / 3 = u'.val % 3), (1 / 3 : ℝ) =
        ∑ _r : Fin 3, (1 / 3 : ℝ) :=
      Finset.sum_nbij (fun u => (⟨u.val % 3, by omega⟩ : Fin 3))
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => Fin.ext (by
          have h1 : a.val / 3 = u'.val % 3 := (Finset.mem_filter.mp ha).2
          have h2 : b.val / 3 = u'.val % 3 := (Finset.mem_filter.mp hb).2
          have h3 : a.val % 3 = b.val % 3 := congrArg Fin.val h; omega))
        (fun r _ => ⟨⟨r.val + 3 * (u'.val % 3), by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          Fin.ext (by dsimp only; omega)⟩)
        (fun _ _ => rfl)
    rw [show ∑ u : Fin 9, sb677Det1PUnifMat u u' =
          ∑ u ∈ Finset.univ.filter (fun u : Fin 9 => u.val / 3 = u'.val % 3), (1 / 3 : ℝ) by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun u _ => by simp [sb677Det1PUnifMat, eq_comm], hbij]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hP_sq : ∀ u u' : Fin 9, (sb677Det1PUnifMat ^ 2) u u' = 1 / 9 := fun u u' => by
    rw [sq, Matrix.mul_apply]
    change ∑ v : Fin 9, (if v.val % 3 = u.val / 3 then (1 / 3 : ℝ) else 0) *
      (if u'.val % 3 = v.val / 3 then (1 / 3 : ℝ) else 0) = 1 / 9
    rw [sb677Det1_shift_sq (fun _ _ => (1 / 3 : ℝ)) u u']; norm_num
  have hL_row : ∀ u : Fin 9, ∑ u' : Fin 9, sb677Det1LUnifMat c u u' = 1 := fun u => by
    rw [show ∑ u' : Fin 9, sb677Det1LUnifMat c u u' =
          ∑ u' ∈ Finset.univ.filter (fun u' : Fin 9 => u'.val % 3 = u.val / 3),
            (1 / 3 : ℝ) * sb677Det1Weight c ⟨u'.val / 3, by omega⟩ ⟨u.val / 3, by omega⟩ by
        rw [Finset.sum_filter]; rfl,
      sb677Det1_row_sum_eq u (fun t => (1 / 3 : ℝ) * sb677Det1Weight c t ⟨u.val / 3, by omega⟩),
      Fin.sum_univ_three]
    set d : Fin 3 := ⟨u.val / 3, by omega⟩
    by_cases hd : d.val = 0 <;> simp [sb677Det1Weight, hd] <;> ring
  have hL_sq : ∀ u u' : Fin 9, (sb677Det1LUnifMat c ^ 2) u u' =
      (1 / 9 : ℝ) * sb677Det1Weight c ⟨u'.val % 3, by omega⟩ ⟨u.val / 3, by omega⟩ *
        sb677Det1Weight c ⟨u'.val / 3, by omega⟩ ⟨u'.val % 3, by omega⟩ := fun u u' => by
    rw [sq, Matrix.mul_apply]
    have h := sb677Det1_shift_sq
      (fun a b => (1 / 3 : ℝ) * sb677Det1Weight c ⟨b.val / 3, by omega⟩ ⟨a.val / 3, by omega⟩) u u'
    change ∑ v : Fin 9,
      (if v.val % 3 = u.val / 3 then
        (1 / 3 : ℝ) * sb677Det1Weight c ⟨v.val / 3, by omega⟩ ⟨u.val / 3, by omega⟩ else 0) *
      (if u'.val % 3 = v.val / 3 then
        (1 / 3 : ℝ) * sb677Det1Weight c ⟨u'.val / 3, by omega⟩ ⟨v.val / 3, by omega⟩ else 0) = _
    rw [h]
    have hd1 : (u.val / 3 + 3 * (u'.val % 3)) / 3 = u'.val % 3 := by omega
    simp only [hd1]; ring
  have h00 : (sb677Det1LUnifMat c ^ 2) 0 0 = c ^ 2 / 9 := by rw [hL_sq]; norm_num [sb677Det1Weight]; ring
  have h01 : (sb677Det1LUnifMat c ^ 2) 0 1 = (3 - c) / 18 := by rw [hL_sq]; norm_num [sb677Det1Weight]; ring
  have h30 : (sb677Det1LUnifMat c ^ 2) 3 0 = c / 9 := by rw [hL_sq]; norm_num [sb677Det1Weight]; ring
  have h31 : (sb677Det1LUnifMat c ^ 2) 3 1 = 1 / 9 := by rw [hL_sq]; norm_num [sb677Det1Weight]
  have hdet : (sb677Det1LUnifMat c ^ 2) 0 0 * (sb677Det1LUnifMat c ^ 2) 3 1 -
      (sb677Det1LUnifMat c ^ 2) 0 1 * (sb677Det1LUnifMat c ^ 2) 3 0 = -c * (1 - c) / 54 := by
    rw [h00, h01, h30, h31]; ring
  have hnot_r1 : ¬ ∃ (f g : Fin 9 → ℝ), ∀ u u' : Fin 9, (sb677Det1LUnifMat c ^ 2) u u' = f u * g u' := by
    rintro ⟨f, g, hfg⟩
    have hz : (sb677Det1LUnifMat c ^ 2) 0 0 * (sb677Det1LUnifMat c ^ 2) 3 1 -
        (sb677Det1LUnifMat c ^ 2) 0 1 * (sb677Det1LUnifMat c ^ 2) 3 0 = 0 := by
      rw [hfg 0 0, hfg 3 1, hfg 0 1, hfg 3 0]; ring
    rw [hdet] at hz; nlinarith
  exact ⟨hP_row, hP_col, hP_sq, hL_row, ⟨h00, h01, h30, h31⟩, hdet, hnot_r1⟩

/-! ## 4. Principal Bundled Theorem (`SB #701`) -/

/-- **Principal Declaration (`SB #701`, `collatz_conjecture_closed = false`).**
Unconditional Wave L22 Side-A theorem bundling:
1. Exact adjoint coarsening (`M_w^T : C_{k+1} → C_k` for `1 ≤ k ≤ B - 2`) and left eigenvector
   `1^T M_w = μ_w 1^T`,
2. Exact `(B - 2)`-step rank-`1` collapse of `M_w^{B-2}` (instantiated to `P_{unif, row}`,
   `L_unif`, and `SB #700` `tiltedUnifOp`),
3. Exact minimal-polynomial annihilation `(M_w - μ_w I) M_w^{B-2} = 0`, real and complex
   eigenvalues `λ ∈ {0, μ_w}`, charpoly `(X - C μ_w) X^{N - 1}`, trace `tr(M_w^m) = μ_w^m`
   for all `m ≥ 1`, and Fredholm determinant `det(I - z M_w) = 1 - μ_w z` over `ℝ` and `ℂ`,
4. Universal zero-KL untilted-policy stationary DV/Jensen lower bound
   `∑ μ log S ≤ log ρ` (general and instantiated to every Syracuse policy `σ`),
5. Certified `SB #677` lift-dependent `p = 3, B = 4` non-nilpotent contrast (`c = 1/100`,
   exact `2 × 2` minor `-11 / 60000 ≠ 0`). -/
theorem krasikov_uniform_twisted_nilpotency_and_untilted_jensen_core :
    (∀ {p B : ℕ} {w_e : ℝ} (w : Fin p → ℝ) (hp : p.Prime), p % 2 = 1 →
      orderOf (2 : ZMod p) = p - 1 → 2 ^ (p - 1) % p ^ 2 ≠ 1 → 3 ≤ B → 0 < w_e → w_e < 1 →
      (∀ r, 0 < w r) →
      let M := twistedUnifMat p B hp.pos w_e w
      let MC := M.map (algebraMap ℝ ℂ)
      let μ := haarMeanW p w
      let vw := twistedRightVec p B hp.pos w_e w
      let N : ℝ := ((p ^ (B - 2) : ℕ) : ℝ)
      (∀ u', ∑ u : Fin (p ^ (B - 2)), twistedUnifOp p B hp.pos w_e w u u' = μ) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ B - 2 → ∀ g : Fin (p ^ (B - 2)) → ℝ,
        IsCoarseEntry p B (k + 1) g → IsCoarseEntry p B k (applyMwT p B hp.pos w_e w g)) ∧
      (∀ v u, (M ^ (B - 2)).mulVec v u = μ ^ (B - 2) * vw u * (N⁻¹ * ∑ u', v u')) ∧
      ((M - μ • (1 : Matrix (Fin (p ^ (B - 2))) (Fin (p ^ (B - 2))) ℝ)) * M ^ (B - 2) = 0) ∧
      (∀ m : ℕ, 1 ≤ m → Matrix.trace (M ^ m) = μ ^ m) ∧
      (M.charpoly = (X - C μ) * X ^ (p ^ (B - 2) - 1)) ∧
      (∀ z : ℝ, (1 - z • M).det = 1 - μ * z) ∧
      (∀ z : ℂ, (1 - z • MC).det = 1 - (μ : ℂ) * z) ∧
      (∀ lam : ℝ, (∃ x ≠ 0, M.mulVec x = lam • x) → lam = 0 ∨ lam = μ) ∧
      (∀ lam : ℂ, (∃ x ≠ 0, MC.mulVec x = lam • x) → lam = 0 ∨ lam = (μ : ℂ))) ∧
    (∀ {p B : ℕ} {w_e β : ℝ} (hp : p.Prime), p % 2 = 1 →
      orderOf (2 : ZMod p) = p - 1 → 2 ^ (p - 1) % p ^ 2 ≠ 1 → 3 ≤ B → 0 < w_e → w_e < 1 →
      (∀ u u' : Fin (p ^ (B - 2)),
        twistedUnifOp p B hp.pos w_e (fun _ => 1) u u' = pUnifRow p B hp.pos w_e u u' ∧
        twistedUnifOp p B hp.pos w_e (modP2RowSum p w_e) u u' = entryKernelUnif p B w_e u u' ∧
        twistedUnifOp p B hp.pos w_e (fun r => (modP2RowSum p w_e r) ^ β) u u' =
          tiltedUnifOp p B hp.pos w_e β u u') ∧
      (∀ u u' : Fin (p ^ (B - 2)),
        (twistedUnifMat p B hp.pos w_e (fun _ => 1) ^ (B - 2)) u u' =
          ((p ^ (B - 2) : ℕ) : ℝ)⁻¹)) ∧
    (∀ {n : ℕ} {P : Fin n → Fin n → ℝ} {S mu v : Fin n → ℝ} {rho : ℝ},
      (∀ i j, 0 < P i j) → (∀ i, ∑ j : Fin n, P i j = 1) →
      (∀ i, 0 ≤ mu i) → (∑ i : Fin n, mu i = 1) →
      (∀ j, ∑ i : Fin n, mu i * P i j = mu j) →
      (∀ i, 0 < S i) → 0 < rho → (∀ i, 0 < v i) →
      (∀ i, ∑ j : Fin n, (S i * P i j) * v j = rho * v i) →
      ∑ i : Fin n, mu i * Real.log (S i) ≤ Real.log rho) ∧
    (∀ {p B : ℕ} {w_e rho : ℝ} (hp : p.Prime), p % 2 = 1 →
      orderOf (2 : ZMod p) = p - 1 → 2 ^ (p - 1) % p ^ 2 ≠ 1 → 3 ≤ B → 0 < w_e → w_e < 1 →
      ∀ (σ : Fin (p ^ (B - 2)) → Fin p) (mu v : Fin (p ^ (B - 2)) → ℝ),
      (∀ u, 0 ≤ mu u) → (∑ u : Fin (p ^ (B - 2)), mu u = 1) →
      (∀ u', ∑ u : Fin (p ^ (B - 2)), mu u * pPolicyRow p B hp.pos w_e σ u u' = mu u') →
      0 < rho → (∀ u, 0 < v u) →
      (∀ u, ∑ u' : Fin (p ^ (B - 2)), entryKernelPolicy p B w_e σ u u' * v u' = rho * v u) →
      ∑ u : Fin (p ^ (B - 2)),
        mu u * Real.log (modP2RowSum p w_e ⟨u.val % p, Nat.mod_lt _ hp.pos⟩) ≤ Real.log rho) ∧
    ((sb677Det1LUnifMat (1 / 100) ^ 2) 0 0 * (sb677Det1LUnifMat (1 / 100) ^ 2) 3 1 -
        (sb677Det1LUnifMat (1 / 100) ^ 2) 0 1 * (sb677Det1LUnifMat (1 / 100) ^ 2) 3 0 =
          -11 / 60000 ∧
      ¬ ∃ (f g : Fin 9 → ℝ), ∀ u u' : Fin 9, (sb677Det1LUnifMat (1 / 100) ^ 2) u u' = f u * g u') := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p B w_e w hp hp_odd hprim hnw hB hw0 hw1 hw
    have hcol := twistedUnifMat_pow_rank1_collapse w hp hp_odd hprim hnw hB hw0 hw1 hw
    have hsp := twistedUnifMat_full_spectrum w hp hp_odd hprim hnw hB hw0 hw1 hw
    exact ⟨fun u' => twistedUnifOp_left_eigenvector w hp hp_odd hprim hnw hB hw0 hw1 u',
      fun k hk1 hkB g hg => twistedUnifOp_adjoint_coarsen w hp hp_odd hprim hnw hk1 hkB hw0 hw1 g hg,
      hcol.2.2.2.1, hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1,
      hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2⟩
  · intro p B w_e β hp hp_odd hprim hnw hB hw0 hw1
    exact ⟨fun u u' => twistedUnifOp_instantiations hp hp_odd hprim hnw hw0 hw1 u u',
      pUnifRow_pow_eq_haar hp hp_odd hprim hnw hB hw0 hw1⟩
  · intro n P S mu v rho hP_pos hP_row hmu_nn hmu_sum hmu_stat hS_pos hrho hv hRv
    exact untilted_stationary_dv_jensen_le hP_pos hP_row hmu_nn hmu_sum hmu_stat hS_pos hrho hv hRv
  · intro p B w_e rho hp hp_odd hprim hnw hB hw0 hw1 σ mu v hmu_nn hmu_sum hmu_stat hrho hv hRv
    exact entryBand_policy_stationary_dv_jensen_le hp hp_odd hprim hnw hB hw0 hw1 σ mu v
      hmu_nn hmu_sum hmu_stat hrho hv hRv
  · have h := sb677_det1_nonnilpotent_contrast (c := 1 / 100) (by norm_num) (by norm_num)
    exact ⟨by rw [h.2.2.2.2.2.1]; norm_num, h.2.2.2.2.2.2⟩

end

end CollatzAnalytic.KrasikovUniformTwistedNilpotencyAndUntiltedJensenCore

-- APAF Bioinformatics | KrasikovUniformTwistedNilpotencyAndUntiltedJensenCore.lean | Approved | 2026-12-27
