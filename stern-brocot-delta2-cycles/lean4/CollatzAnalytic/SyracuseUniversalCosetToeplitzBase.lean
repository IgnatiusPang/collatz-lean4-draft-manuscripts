/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseUniversalHadamardPostnikovBase
import CollatzAnalytic.SyracuseUniversalAliasingAndOscillationBase
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Syracuse Universal Odd-Prime Coset Toeplitz and Secular Norm Base (`SB #759`, File 1a)

Generalises the `p = 3` (`SB #752`) and `p = 5` (`SB #756`) coset Toeplitz analyses to every
odd prime `p`: `syracuseStepOperatorMatrixP`, `cosetAvgP`, `toeplitzCoeffP`, `secularWeightP`,
`sigmaPlusPSq`, `sigmaPlusP`, DFT identity, entrywise domination, strict maximum `d_0` and second
maximum `d_1 = d_{p-1}`, unique secular root in `(d_1, d_0)`, universal bounds
`max 1 (cTwoP p α) < sigmaPlusPSq p α < p`, and exact recovery of `p = 3` and `p = 5`.

Pure `Finset`/`Real`/`Complex` base module for Wave 137 (`SB #759`). Makes no claim that the
Collatz conjecture, Wall 3 (`Q1`), or `p5_twin` is closed.
-/

namespace CollatzAnalytic
open Finset Complex Filter Topology
open scoped BigOperators

/-! ## Section 1: Universal Coset, Toeplitz, and Secular Definitions -/

/-- Finite-level `p`-adic Syracuse transfer matrix entry `Λ_{M+1}^{(p)}(m', α) · G_{M, c}^{(p)}(m', m)`. -/
noncomputable def syracuseStepOperatorMatrixP (p M : ℕ) (c : ℤ) (α : ℝ) (m' m : ℕ) : ℂ :=
  syracuseDiagLambdaP p (M + 1) m' α * syracuseCouplingGP p M c m' m

/-- Exact `(p - 1)`-point root-of-unity average of `‖Λ_{M+1}^{(p)}‖^2` on a `p(p - 1)`-mode coset. -/
noncomputable def cosetAvgP (p : ℕ) (θ₀ z : ℝ) (r : ℕ) : ℝ :=
  ((1 - z) / (1 + z)) * ((1 - z ^ (2 * (p - 1))) /
    ‖1 - ((z ^ (p - 1) : ℝ) : ℂ) * Complex.exp (-((p - 1 : ℕ) : ℂ) * Complex.I * (θ₀ : ℂ)) * eZ p (-(r : ℤ))‖ ^ 2)

/-- Closed-form `p`-point DFT coefficient of `cosetAvgP p θ₀ z`. -/
noncomputable def toeplitzCoeffP (p : ℕ) (θ₀ z : ℝ) (d : ℕ) : ℂ :=
  let v : ℂ := ((z ^ (p - 1) : ℝ) : ℂ) * Complex.exp (-((p - 1 : ℕ) : ℂ) * Complex.I * (θ₀ : ℂ))
  let vb : ℂ := ((z ^ (p - 1) : ℝ) : ℂ) * Complex.exp (((p - 1 : ℕ) : ℂ) * Complex.I * (θ₀ : ℂ))
  let pref : ℂ := (((1 - z) / (1 + z) / ‖1 - v ^ p‖ ^ 2 : ℝ) : ℂ)
  let k := d % p
  if k = 0 then pref * (1 - ((z ^ (2 * p * (p - 1)) : ℝ) : ℂ))
  else pref * (v ^ k * (1 - ((z ^ (2 * (p - 1) * (p - k)) : ℝ) : ℂ)) + vb ^ (p - k) * (1 - ((z ^ (2 * (p - 1) * k) : ℝ) : ℂ)))

/-- Real secular weight `d_r = p · cosetAvgP p 0 (2^{-α}) r`. -/
noncomputable def secularWeightP (p : ℕ) (α : ℝ) (r : ℕ) : ℝ := (p : ℝ) * cosetAvgP p 0 ((2 : ℝ) ^ (-α)) r

/-! ## Section 2: Private Helpers (`univCT_`) -/

private lemma univCT_sum_neg_reindex {α : Type*} [AddCommMonoid α] {N : ℕ} (hN : 0 < N)
    (f : ℤ → α) (hf : ∀ a b : ℤ, a ≡ b [ZMOD (N : ℤ)] → f a = f b) :
    ∑ k ∈ Finset.range N, f (-(k : ℤ)) = ∑ k ∈ Finset.range N, f (k : ℤ) :=
  Finset.sum_nbij (fun k => (N - k) % N) (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hN))
    (fun a ha b hb h => by
      have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb; dsimp only at h
      by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
      · omega
      · subst ha0; simp only [Nat.sub_zero, Nat.mod_self] at h; rw [Nat.mod_eq_of_lt (by omega : N - b < N)] at h; omega
      · subst hb0; simp only [Nat.sub_zero, Nat.mod_self] at h; rw [Nat.mod_eq_of_lt (by omega : N - a < N)] at h; omega
      · rw [Nat.mod_eq_of_lt (by omega : N - a < N), Nat.mod_eq_of_lt (by omega : N - b < N)] at h; omega)
    (fun y hy => by
      have hy' := Finset.mem_range.mp hy
      refine ⟨(N - y) % N, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hN)), ?_⟩; dsimp only
      by_cases hy0 : y = 0 <;> [simp [hy0]; (rw [Nat.mod_eq_of_lt (by omega : N - y < N), Nat.mod_eq_of_lt (by omega : N - (N - y) < N)]; omega)])
    (fun k hk => hf _ _ (by have hk' := Finset.mem_range.mp hk; by_cases hk0 : k = 0 <;> [simp [hk0]; (rw [Nat.mod_eq_of_lt (by omega : N - k < N)]; exact Int.modEq_iff_dvd.mpr ⟨1, by push_cast [Nat.cast_sub hk'.le]; ring⟩)]))

private lemma univCT_norm_v_exp (p : ℕ) (θ₀ : ℝ) {z : ℝ} (hz0 : 0 < z) (s : ℝ) :
    ‖((z ^ (p - 1) : ℝ) : ℂ) * Complex.exp ((s : ℂ) * Complex.I * (θ₀ : ℂ))‖ = z ^ (p - 1) := by
  rw [norm_mul, show (s : ℂ) * Complex.I * (θ₀ : ℂ) = ((s * θ₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hz0 _)]
private lemma univCT_conj_v_exp (p : ℕ) (θ₀ z : ℝ) :
    starRingEnd ℂ (((z ^ (p - 1) : ℝ) : ℂ) * Complex.exp (-((p - 1 : ℕ) : ℂ) * Complex.I * (θ₀ : ℂ))) =
    ((z ^ (p - 1) : ℝ) : ℂ) * Complex.exp (((p - 1 : ℕ) : ℂ) * Complex.I * (θ₀ : ℂ)) := by
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2
  rw [map_mul, map_mul, map_neg, map_natCast, Complex.conj_I, Complex.conj_ofReal]; ring
private lemma univCT_mul_v_exp (p : ℕ) (θ₀ z : ℝ) :
    (((z ^ (p - 1) : ℝ) : ℂ) * Complex.exp (-((p - 1 : ℕ) : ℂ) * Complex.I * (θ₀ : ℂ))) *
    (((z ^ (p - 1) : ℝ) : ℂ) * Complex.exp (((p - 1 : ℕ) : ℂ) * Complex.I * (θ₀ : ℂ))) = ((z ^ (2 * (p - 1)) : ℝ) : ℂ) := by
  calc _ = ((z ^ (p - 1) : ℝ) : ℂ) * ((z ^ (p - 1) : ℝ) : ℂ) * (Complex.exp (-((p - 1 : ℕ) : ℂ) * Complex.I * (θ₀ : ℂ)) * Complex.exp (((p - 1 : ℕ) : ℂ) * Complex.I * (θ₀ : ℂ))) := by ring
    _ = ((z ^ (2 * (p - 1)) : ℝ) : ℂ) := by rw [← Complex.exp_add, show -((p - 1 : ℕ) : ℂ) * Complex.I * (θ₀ : ℂ) + ((p - 1 : ℕ) : ℂ) * Complex.I * (θ₀ : ℂ) = 0 by ring, Complex.exp_zero, mul_one, ← Complex.ofReal_mul, ← pow_add, show (p - 1) + (p - 1) = 2 * (p - 1) by omega]
private lemma univCT_coset_denom_eq (p : ℕ) (z : ℝ) (r : ℕ) :
    ‖1 - ((z ^ (p - 1) : ℝ) : ℂ) * eZ p (-(r : ℤ))‖ ^ 2 =
      1 + z ^ (2 * (p - 1)) - 2 * z ^ (p - 1) * Real.cos (2 * Real.pi * (r : ℝ) / (p : ℝ)) := by
  set w : ℝ := z ^ (p - 1); set φ : ℝ := 2 * Real.pi * (r : ℝ) / (p : ℝ)
  have heZ : eZ p (-(r : ℤ)) = Complex.exp (-(φ : ℂ) * Complex.I) := by unfold eZ; congr 1; dsimp [φ]; push_cast; ring
  rw [heZ, Complex.exp_mul_I, show 1 - (w : ℂ) * (Complex.cos (-(φ : ℂ)) + Complex.sin (-(φ : ℂ)) * Complex.I) =
      ((1 - w * Real.cos φ : ℝ) : ℂ) + ((w * Real.sin φ : ℝ) : ℂ) * Complex.I by
    simp only [Complex.cos_neg, Complex.sin_neg]; push_cast; ring, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  nlinarith [Real.sin_sq_add_cos_sq φ, show w ^ 2 = z ^ (2 * (p - 1)) by dsimp [w]; rw [← pow_mul]; congr 1; omega]
private lemma univCT_secularWeight_d0_eq {p : ℕ} (hp3 : 3 ≤ p) {α : ℝ} (hα : 0 < α) :
    secularWeightP p α 0 = (p : ℝ) * ((1 - (2 : ℝ) ^ (-α)) / (1 + (2 : ℝ) ^ (-α))) *
      ((1 + ((2 : ℝ) ^ (-α)) ^ (p - 1)) / (1 - ((2 : ℝ) ^ (-α)) ^ (p - 1))) := by
  have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα; set z : ℝ := (2 : ℝ) ^ (-α)
  have h1w : 0 < 1 - z ^ (p - 1) := sub_pos.mpr (pow_lt_one₀ hz0.le hz1 (by omega))
  unfold secularWeightP cosetAvgP; simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Nat.cast_zero, neg_zero, eZ_zero]
  rw [show (1 : ℂ) - ((z ^ (p - 1) : ℝ) : ℂ) = ((1 - z ^ (p - 1) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1w,
    show 1 - z ^ (2 * (p - 1)) = (1 - z ^ (p - 1)) * (1 + z ^ (p - 1)) by rw [show z ^ (2 * (p - 1)) = (z ^ (p - 1)) ^ 2 by rw [← pow_mul]; congr 1; omega]; ring]
  field_simp [h1w.ne']; ring
private lemma univCT_secularWeight_symm {p : ℕ} (α : ℝ) {r : ℕ} (hr1 : 1 ≤ r) (hrp : r < p) :
    secularWeightP p α (p - r) = secularWeightP p α r := by
  unfold secularWeightP cosetAvgP
  have hcos : eZ p (-((p - r : ℕ) : ℤ)) = starRingEnd ℂ (eZ p (-(r : ℤ))) := by rw [eZ_conj, neg_neg]; exact eZ_modEq (by omega) (Int.modEq_iff_dvd.mpr ⟨1, by push_cast [Nat.cast_sub hrp.le]; ring⟩)
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [hcos, show (1 : ℂ) - (((2 : ℝ) ^ (-α)) ^ (p - 1) : ℝ) * starRingEnd ℂ (eZ p (-(r : ℤ))) = starRingEnd ℂ (1 - (((2 : ℝ) ^ (-α)) ^ (p - 1) : ℝ) * eZ p (-(r : ℤ))) by simp [map_sub, map_one, map_mul, Complex.conj_ofReal], Complex.norm_conj]
private lemma univCT_secularWeight_pos {p : ℕ} (hp3 : 3 ≤ p) {α : ℝ} (hα : 0 < α) (r : ℕ) : 0 < secularWeightP p α r := by
  have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα; set z : ℝ := (2 : ℝ) ^ (-α)
  have hne : 1 - ((z ^ (p - 1) : ℝ) : ℂ) * eZ p (-(r : ℤ)) ≠ 0 := ne_one_sub_lt_one (by
    rw [norm_mul, norm_eZ_one, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hz0 _)]; exact pow_lt_one₀ hz0.le hz1 (by omega))
  unfold secularWeightP cosetAvgP; simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  exact mul_pos (by exact_mod_cast (by omega : 0 < p)) (mul_pos (div_pos (sub_pos.mpr hz1) (by linarith))
    (div_pos (sub_pos.mpr (pow_lt_one₀ hz0.le hz1 (by omega))) (pow_pos (norm_pos_iff.mpr hne) 2)))

/-- Strict maximum `d_0` and second maximum `d_1 = d_{p-1}` among secular weights. -/
theorem secularWeightP_strict_max_and_second {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) {α : ℝ} (hα : 0 < α) :
    secularWeightP p α 1 < secularWeightP p α 0 ∧ secularWeightP p α (p - 1) = secularWeightP p α 1 ∧
    (∀ r : ℕ, 1 ≤ r → r < p → 0 < secularWeightP p α r ∧ secularWeightP p α r ≤ secularWeightP p α 1) ∧
    (∀ r : ℕ, 2 ≤ r → r ≤ p - 2 → secularWeightP p α r < secularWeightP p α 1) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα; set z : ℝ := (2 : ℝ) ^ (-α)
  have hpref : 0 < (p : ℝ) * ((1 - z) / (1 + z)) * (1 - z ^ (2 * (p - 1))) :=
    mul_pos (mul_pos (by exact_mod_cast hp.pos) (div_pos (sub_pos.mpr hz1) (by linarith)))
      (sub_pos.mpr (pow_lt_one₀ hz0.le hz1 (by omega)))
  have hden_pos : ∀ r : ℕ, 0 < ‖1 - ((z ^ (p - 1) : ℝ) : ℂ) * eZ p (-(r : ℤ))‖ ^ 2 := fun r =>
    pow_pos (norm_pos_iff.mpr (ne_one_sub_lt_one (by
      rw [norm_mul, norm_eZ_one, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hz0 _)]
      exact pow_lt_one₀ hz0.le hz1 (by omega)))) 2
  have hsw : ∀ r : ℕ, secularWeightP p α r = (p : ℝ) * ((1 - z) / (1 + z)) * (1 - z ^ (2 * (p - 1))) /
      ‖1 - ((z ^ (p - 1) : ℝ) : ℂ) * eZ p (-(r : ℤ))‖ ^ 2 := fun r => by
    unfold secularWeightP cosetAvgP; simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]; ring
  have hpi_mem : ∀ r : ℕ, r ≤ p / 2 → 2 * Real.pi * (r : ℝ) / (p : ℝ) ∈ Set.Icc 0 Real.pi := fun r hr =>
    ⟨by positivity, by rw [div_le_iff₀ (by exact_mod_cast hp.pos : (0 : ℝ) < p)]
                       nlinarith [Real.pi_pos, show (2 * r : ℝ) ≤ (p : ℝ) by exact_mod_cast (by omega : 2 * r ≤ p)]⟩
  have hlt_0 : secularWeightP p α 1 < secularWeightP p α 0 := by
    rw [hsw 1, hsw 0]; refine div_lt_div_of_pos_left hpref (hden_pos 0) ?_
    rw [univCT_coset_denom_eq p z 0, univCT_coset_denom_eq p z 1]
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one, Nat.cast_one]
    have hcos : Real.cos (2 * Real.pi / (p : ℝ)) < 1 := by
      simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ (by simpa [Nat.cast_one] using hpi_mem 1 (by omega))
        (div_pos (by linarith [Real.pi_pos]) (by exact_mod_cast hp.pos))
    nlinarith [pow_pos hz0 (p - 1), hcos]
  have hlt_mid : ∀ r : ℕ, 2 ≤ r → r ≤ p - 2 → secularWeightP p α r < secularWeightP p α 1 := by
    intro r hr2 hrp2
    suffices h : ∀ s : ℕ, 2 ≤ s → s ≤ p / 2 → secularWeightP p α s < secularWeightP p α 1 by
      by_cases hh : r ≤ p / 2 <;> [exact h r hr2 hh; (rw [← univCT_secularWeight_symm α (by omega : 1 ≤ r) (by omega : r < p)]; exact h (p - r) (by omega) (by omega))]
    intro s hs2 hsh; rw [hsw s, hsw 1]; refine div_lt_div_of_pos_left hpref (hden_pos 1) ?_
    rw [univCT_coset_denom_eq p z 1, univCT_coset_denom_eq p z s]
    have hcos := Real.strictAntiOn_cos (hpi_mem 1 (by omega)) (hpi_mem s hsh)
      (div_lt_div_of_pos_right (by simp only [Nat.cast_one]; nlinarith [Real.pi_pos, show (1 : ℝ) < (s : ℝ) by exact_mod_cast (by omega : 1 < s)]) (by exact_mod_cast hp.pos))
    nlinarith [pow_pos hz0 (p - 1), hcos]
  refine ⟨hlt_0, univCT_secularWeight_symm α (by omega) (by omega), fun r hr1 hrp => ⟨univCT_secularWeight_pos hp3 hα r, ?_⟩, hlt_mid⟩
  by_cases h1 : r = 1
  · subst h1; exact le_rfl
  · by_cases hp1 : r = p - 1
    · subst hp1; exact (univCT_secularWeight_symm α (by omega) (by omega)).le
    · exact (hlt_mid r (by omega) (by omega)).le

private lemma univCT_secular_exists_unique {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) {α : ℝ} (hα : 0 < α) :
    ∃! l : ℝ, secularWeightP p α 1 < l ∧ l < secularWeightP p α 0 ∧
      (secularWeightP p α 0 - l)⁻¹ = ∑ r ∈ Finset.Ico 1 p, (l - secularWeightP p α r)⁻¹ := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ⟨hd10, _, hbd, _⟩ := secularWeightP_strict_max_and_second hp hp_odd hα
  set d0 := secularWeightP p α 0; set d1 := secularWeightP p α 1
  let g : ℝ → ℝ := fun l => (d0 - l)⁻¹ - ∑ r ∈ Finset.Ico 1 p, (l - secularWeightP p α r)⁻¹
  have hS_ne : (Finset.Ico 1 p).Nonempty := Finset.nonempty_Ico.mpr (by omega)
  have hstrict : StrictMonoOn g (Set.Ioo d1 d0) := fun a ha b hb hab => by
    have h1 := inv_strictAnti₀ (by linarith [hb.2] : 0 < d0 - b) (by linarith : d0 - b < d0 - a)
    have h2 := Finset.sum_lt_sum_of_nonempty hS_ne fun r hr =>
      inv_strictAnti₀ (by linarith [ha.1, (hbd r (Finset.mem_Ico.mp hr).1 (Finset.mem_Ico.mp hr).2).2]) (by linarith : a - secularWeightP p α r < b - secularWeightP p α r)
    dsimp [g]; linarith
  set ε : ℝ := min ((d0 - d1) / 3) ((d0 - d1) / (2 * ((p : ℝ) + 1)))
  have hε : 0 < ε := lt_min (by linarith) (div_pos (by linarith) (by positivity))
  have hε1 : ε ≤ (d0 - d1) / 3 := min_le_left _ _
  have hga : g (d1 + ε) < 0 := by
    have hge := Finset.single_le_sum (f := fun r => (d1 + ε - secularWeightP p α r)⁻¹)
      (fun r hr => inv_nonneg.mpr (by linarith [(hbd r (Finset.mem_Ico.mp hr).1 (Finset.mem_Ico.mp hr).2).2])) (Finset.mem_Ico.mpr ⟨le_refl 1, by omega⟩)
    dsimp [g]; linarith [inv_strictAnti₀ hε (by linarith : ε < d0 - (d1 + ε)), show ε⁻¹ ≤ ∑ r ∈ Finset.Ico 1 p, (d1 + ε - secularWeightP p α r)⁻¹ by simpa [d1] using hge]
  have hgb : 0 < g (d0 - ε) := by
    have hle : ∑ r ∈ Finset.Ico 1 p, (d0 - ε - secularWeightP p α r)⁻¹ ≤ ((p : ℝ) - 1) * (d0 - ε - d1)⁻¹ :=
      (Finset.sum_le_sum fun r hr => inv_anti₀ (by linarith [hd10, hε1] : 0 < d0 - ε - d1)
        (by linarith [(hbd r (Finset.mem_Ico.mp hr).1 (Finset.mem_Ico.mp hr).2).2])).trans_eq (by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one])
    have h1 := mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith : 0 < (d0 - d1) / 2) (by linarith : (d0 - d1) / 2 ≤ d0 - ε - d1))
      (by linarith [show (3 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp3] : 0 ≤ (p : ℝ) - 1)
    have h2 : ((p : ℝ) - 1) * ((d0 - d1) / 2)⁻¹ < (2 * ((p : ℝ) + 1)) / (d0 - d1) := by
      rw [show ((p : ℝ) - 1) * ((d0 - d1) / 2)⁻¹ = (2 * ((p : ℝ) - 1)) / (d0 - d1) by field_simp [(by linarith : d0 - d1 ≠ 0)]]
      exact div_lt_div_of_pos_right (by linarith) (by linarith)
    dsimp [g]; rw [show d0 - (d0 - ε) = ε by ring]
    linarith [show (2 * ((p : ℝ) + 1)) / (d0 - d1) ≤ ε⁻¹ by rw [← inv_div]; exact inv_anti₀ hε (min_le_right _ _)]
  have hne : ∀ s : Finset ℕ, s ⊆ Finset.Ico 1 p → ContinuousOn (fun l => ∑ r ∈ s, (l - secularWeightP p α r)⁻¹) (Set.Icc (d1 + ε) (d0 - ε)) := fun s hs => by
    classical
    induction s using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | @insert a t hat ih =>
      simp_rw [Finset.sum_insert hat]
      refine ((continuousOn_id.sub continuousOn_const).inv₀ fun x hx => ?_).add (ih fun r hr => hs (Finset.mem_insert_of_mem hr))
      have ha := Finset.mem_Ico.mp (hs (Finset.mem_insert_self a t))
      exact ne_of_gt (show 0 < x - secularWeightP p α a by linarith [hx.1, (hbd a ha.1 ha.2).2])
  obtain ⟨l, hl, hgl⟩ := intermediate_value_Icc (by linarith)
    (((continuousOn_const.sub continuousOn_id).inv₀ fun x hx => (by linarith [hx.2] : d0 - x ≠ 0)).sub (hne _ subset_rfl)) ⟨hga.le, hgb.le⟩
  have hloo : l ∈ Set.Ioo d1 d0 := ⟨by linarith [hl.1], by linarith [hl.2]⟩
  exact ⟨l, ⟨hloo.1, hloo.2, sub_eq_zero.mp hgl⟩, fun y ⟨hy1, hy0, hye⟩ =>
    hstrict.injOn ⟨hy1, hy0⟩ hloo (by change (d0 - y)⁻¹ - _ = (d0 - l)⁻¹ - _; rw [sub_eq_zero.mpr hye]; exact hgl.symm)⟩

/-- Unique squared asymptotic `p(p - 1)`-mode coset operator norm `(σ_+^{(p)}(α))^2`. -/
noncomputable def sigmaPlusPSq (p : ℕ) (α : ℝ) : ℝ :=
  if h : p.Prime ∧ p % 2 = 1 ∧ 0 < α then (univCT_secular_exists_unique h.1 h.2.1 h.2.2).choose else 0

/-- Asymptotic `p(p - 1)`-mode coset operator norm `σ_+^{(p)}(α) = √(sigmaPlusPSq p α)`. -/
noncomputable def sigmaPlusP (p : ℕ) (α : ℝ) : ℝ := Real.sqrt (sigmaPlusPSq p α)

/-! ## Section 3: Coset Average, DFT, and Toeplitz Domination -/

/-- Exact `(p - 1)`-point average of `‖syracuseDiagLambdaP p (M + 1) · α‖^2` equals `cosetAvgP p θ₀ (2^{-α}) r`. -/
theorem cosetAvgP_eq_mean_diagLambdaP_sq
    {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (M m0 r : ℕ) (hM : 2 ≤ M) {α : ℝ} (hα : 0 < α) :
    let z : ℝ := (2 : ℝ) ^ (-α)
    let θ₀ : ℝ := 2 * Real.pi * (m0 : ℝ) / (((p - 1) * p ^ M : ℕ) : ℝ)
    ((p - 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (p - 1),
      ‖syracuseDiagLambdaP p (M + 1) ((m0 + r * p ^ (M - 1) + j.1 * p ^ M) % ((p - 1) * p ^ M)) α‖ ^ 2 =
      cosetAvgP p θ₀ z r := by
  dsimp only; have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpm1 : 0 < p - 1 := by omega
  set z : ℝ := (2 : ℝ) ^ (-α); have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα
  set θ₀ : ℝ := 2 * Real.pi * (m0 : ℝ) / (((p - 1) * p ^ M : ℕ) : ℝ)
  set N : ℕ := (p - 1) * p ^ M; have hN : 0 < N := Nat.mul_pos hpm1 (pow_pos hp.pos M)
  set u₀ : ℂ := Complex.exp (-Complex.I * (θ₀ : ℂ)) * eZ ((p - 1) * p) (-(r : ℤ))
  have hpow : p ^ M = p * p ^ (M - 1) := by conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
  have heZ_j : ∀ j : ℕ, eZ N (-(((m0 + r * p ^ (M - 1) + j * p ^ M) % N : ℕ) : ℤ)) =
      u₀ * eZ (p - 1) (-(j : ℤ)) := fun j => by
    have hm := ((Int.natCast_modEq_iff.mpr (Nat.mod_modEq (m0 + r * p ^ (M - 1) + j * p ^ M) N)).neg).trans
      (Int.modEq_iff_dvd.mpr ⟨0, by push_cast; ring⟩ : _ ≡ -(m0 : ℤ) + -(r : ℤ) * (p ^ (M - 1) : ℤ) + -(j : ℤ) * (p ^ M : ℤ) [ZMOD N])
    rw [eZ_modEq hN hm, eZ_add, eZ_add,
      show eZ N (-(m0 : ℤ)) = Complex.exp (-Complex.I * (θ₀ : ℂ)) by unfold eZ; congr 1; dsimp [θ₀, N]; push_cast; ring,
      show eZ N (-(r : ℤ) * (p ^ (M - 1) : ℤ)) = eZ ((p - 1) * p) (-(r : ℤ)) by
        have h := eZ_div_mul ((p - 1) * p) (p ^ (M - 1)) (pow_pos hp.pos _) (-(r : ℤ))
        rw [show (p - 1) * p * p ^ (M - 1) = N by dsimp [N]; rw [hpow]; ring] at h; simpa [mul_comm] using h,
      show eZ N (-(j : ℤ) * (p ^ M : ℤ)) = eZ (p - 1) (-(j : ℤ)) by
        simpa [N, mul_comm] using eZ_div_mul (p - 1) (p ^ M) (pow_pos hp.pos _) (-(j : ℤ))]
  set x : ℂ := (z : ℂ) * u₀
  have hx_n : ‖x‖ = z := by
    dsimp [x, u₀]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz0, norm_mul,
      show -Complex.I * (θ₀ : ℂ) = Complex.I * ((-θ₀ : ℝ) : ℂ) by push_cast; ring, norm_exp_I_mul_real, norm_eZ_one, mul_one, mul_one]
  have hx_pow : x ^ (p - 1) = ((z ^ (p - 1) : ℝ) : ℂ) *
      Complex.exp (-((p - 1 : ℕ) : ℂ) * Complex.I * (θ₀ : ℂ)) * eZ p (-(r : ℤ)) := by
    dsimp [x, u₀]; rw [mul_pow, mul_pow, mul_assoc, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    refine congrArg _ (congrArg₂ (· * ·) (by congr 1; ring) ?_)
    unfold eZ; rw [← Complex.exp_nat_mul]; congr 1
    have hp1c : ((p - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hpm1.ne'
    have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
    push_cast; field_simp [hp1c, hpc]
  have hsum_eq : ∑ j : Fin (p - 1), (1 - z ^ 2) / ‖1 - x * eZ (p - 1) (-(j.1 : ℤ))‖ ^ 2 =
      ((p - 1 : ℕ) : ℝ) * ((1 - z ^ (2 * (p - 1))) / ‖1 - x ^ (p - 1)‖ ^ 2) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (1 - z ^ 2) / ‖1 - x * eZ (p - 1) (-(j : ℤ))‖ ^ 2) (p - 1),
      univCT_sum_neg_reindex hpm1 (fun k => (1 - z ^ 2) / ‖1 - x * eZ (p - 1) k‖ ^ 2) (fun a b hab => by rw [eZ_modEq hpm1 hab])]
    have hxN_lt : ‖x ^ (p - 1)‖ < 1 := by rw [norm_pow, hx_n]; exact pow_lt_one₀ hz0.le hz1 hpm1.ne'
    have hsh := finite_geom_frac_shift hpm1 (by rwa [hx_n] : ‖x‖ < 1) 0 hpm1
    simp only [Nat.cast_zero, zero_mul, neg_zero, eZ_zero, mul_one, ↓reduceIte] at hsh
    have hconj_sh : ∑ k ∈ Finset.range (p - 1), starRingEnd ℂ (x * eZ (p - 1) (k : ℤ)) / (1 - starRingEnd ℂ (x * eZ (p - 1) (k : ℤ))) =
        starRingEnd ℂ (((p - 1 : ℕ) : ℂ) * x ^ (p - 1) / (1 - x ^ (p - 1))) := by
      rw [← hsh, map_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [map_div₀, map_sub, map_one]
    have hsum_c : ∑ k ∈ Finset.range (p - 1), (((1 - z ^ 2) / ‖1 - x * eZ (p - 1) (k : ℤ)‖ ^ 2 : ℝ) : ℂ) =
        ((((p - 1 : ℕ) : ℝ) * ((1 - z ^ (2 * (p - 1))) / ‖1 - x ^ (p - 1)‖ ^ 2) : ℝ) : ℂ) := by
      calc _ = ∑ k ∈ Finset.range (p - 1), (1 + x * eZ (p - 1) (k : ℤ) / (1 - x * eZ (p - 1) (k : ℤ)) +
              starRingEnd ℂ (x * eZ (p - 1) (k : ℤ)) / (1 - starRingEnd ℂ (x * eZ (p - 1) (k : ℤ)))) :=
            Finset.sum_congr rfl fun k _ => by
              have hk : ‖x * eZ (p - 1) (k : ℤ)‖ = z := by rw [norm_mul, norm_eZ_one, mul_one, hx_n]
              have hp_eq := poisson_partial_frac_c (x := x * eZ (p - 1) (k : ℤ)) (by rwa [hk]); rwa [hk] at hp_eq
        _ = ((p - 1 : ℕ) : ℂ) + ((p - 1 : ℕ) : ℂ) * x ^ (p - 1) / (1 - x ^ (p - 1)) +
              starRingEnd ℂ (((p - 1 : ℕ) : ℂ) * x ^ (p - 1) / (1 - x ^ (p - 1))) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hsh, hconj_sh]
        _ = ((p - 1 : ℕ) : ℂ) * (1 + x ^ (p - 1) / (1 - x ^ (p - 1)) + starRingEnd ℂ (x ^ (p - 1)) / (1 - starRingEnd ℂ (x ^ (p - 1)))) := by
            rw [map_div₀, map_sub, map_mul, map_one, map_natCast]; ring
        _ = _ := by
            have hpp := poisson_partial_frac_c hxN_lt
            rw [norm_pow, hx_n, show (z ^ (p - 1)) ^ 2 = z ^ (2 * (p - 1)) by rw [← pow_mul]; congr 1; omega] at hpp
            rw [← hpp]; push_cast; rfl
    exact_mod_cast hsum_c
  have hdiag : ∀ j : Fin (p - 1), ‖syracuseDiagLambdaP p (M + 1) ((m0 + r * p ^ (M - 1) + j.1 * p ^ M) % N) α‖ ^ 2 =
      ((1 - z) / (1 + z)) * ((1 - z ^ 2) / ‖1 - x * eZ (p - 1) (-(j.1 : ℤ))‖ ^ 2) := fun j => by
    unfold syracuseDiagLambdaP; simp only [Nat.add_sub_cancel]
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hz1), heZ_j j.1, ← mul_assoc]
    have h1z : 1 + z ≠ 0 := by linarith
    have hd_eq : (1 - z) ^ 2 = (1 - z) / (1 + z) * (1 - z ^ 2) := by field_simp [h1z]; ring
    change (1 - z) ^ 2 / ‖1 - x * eZ (p - 1) (-(j.1 : ℤ))‖ ^ 2 = ((1 - z) / (1 + z)) * ((1 - z ^ 2) / ‖1 - x * eZ (p - 1) (-(j.1 : ℤ))‖ ^ 2)
    rw [hd_eq, mul_div_assoc]
  rw [Finset.sum_congr rfl fun j _ => hdiag j, ← Finset.mul_sum, hsum_eq]; unfold cosetAvgP; rw [hx_pow]
  field_simp [show ((p - 1 : ℕ) : ℝ) ≠ 0 by exact_mod_cast hpm1.ne']

/-- Exact `p`-point DFT identity matching `toeplitzCoeffP p θ₀ z d`. -/
theorem toeplitzCoeffP_dft_eq {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (θ₀ : ℝ)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (d : ℕ) (hd : d < p) :
    (1 / (p : ℂ)) * ∑ r ∈ Finset.range p, ((cosetAvgP p θ₀ z r : ℝ) : ℂ) * eZ p ((d : ℤ) * r) = toeplitzCoeffP p θ₀ z d := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  generalize hv_def : ((z ^ (p - 1) : ℝ) : ℂ) * Complex.exp (-((p - 1 : ℕ) : ℂ) * Complex.I * (θ₀ : ℂ)) = v
  generalize hvb_def : ((z ^ (p - 1) : ℝ) : ℂ) * Complex.exp (((p - 1 : ℕ) : ℂ) * Complex.I * (θ₀ : ℂ)) = vb
  have hvb : starRingEnd ℂ v = vb := by rw [← hv_def, ← hvb_def]; exact univCT_conj_v_exp p θ₀ z
  have hv_n : ‖v‖ = z ^ (p - 1) := by rw [← hv_def]; exact univCT_norm_v_exp p θ₀ hz0 (-(p - 1 : ℕ))
  have hvvb : v * vb = ((z ^ (2 * (p - 1)) : ℝ) : ℂ) := by rw [← hv_def, ← hvb_def]; exact univCT_mul_v_exp p θ₀ z
  have hv_lt : ‖v‖ < 1 := by rw [hv_n]; exact pow_lt_one₀ hz0.le hz1 (by omega)
  have h1vp := ne_one_sub_lt_one (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg v) hv_lt hp.pos.ne' : ‖v ^ p‖ < 1)
  have h1vbp := ne_one_sub_lt_one (by rw [← hvb, ← map_pow, Complex.norm_conj, norm_pow]; exact pow_lt_one₀ (norm_nonneg v) hv_lt hp.pos.ne' : ‖vb ^ p‖ < 1)
  have hnsq_p : ((‖1 - v ^ p‖ ^ 2 : ℝ) : ℂ) = (1 - v ^ p) * (1 - vb ^ p) := by rw [c_norm_sq_eq, map_sub, map_one, map_pow, hvb, mul_comm]
  have hsum_neg : ∑ r ∈ Finset.range p, (v * eZ p (-(r : ℤ)) / (1 - v * eZ p (-(r : ℤ)))) * eZ p ((d : ℤ) * r) =
      (p : ℂ) * v ^ (if d = 0 then p else d) / (1 - v ^ p) := by
    have hre := univCT_sum_neg_reindex hp.pos (fun k => (v * eZ p k / (1 - v * eZ p k)) * eZ p (-((d : ℤ) * k)))
      (fun a b hab => by rw [eZ_modEq hp.pos hab, eZ_modEq hp.pos ((hab.mul_left (d : ℤ)).neg)])
    simpa only [mul_neg, neg_neg] using hre.trans (finite_geom_frac_shift hp.pos hv_lt d hd)
  have hsum_pos : ∑ r ∈ Finset.range p, (vb * eZ p (r : ℤ) / (1 - vb * eZ p (r : ℤ))) * eZ p ((d : ℤ) * r) =
      (p : ℂ) * vb ^ (if d = 0 then p else p - d) / (1 - vb ^ p) := by
    set m : ℕ := if d = 0 then 0 else p - d
    simp_rw [show ∀ r : ℕ, eZ p ((d : ℤ) * r) = eZ p (-((m : ℤ) * r)) from fun r => eZ_modEq hp.pos (by
      dsimp [m]; split_ifs with h0
      · subst h0; simp
      · exact Int.modEq_iff_dvd.mpr ⟨-r, by push_cast [Nat.cast_sub hd.le]; ring⟩)]
    rw [finite_geom_frac_shift hp.pos (by rwa [← hvb, Complex.norm_conj] : ‖vb‖ < 1) m (by dsimp [m]; split_ifs <;> omega),
      show (if m = 0 then p else m) = if d = 0 then p else p - d by dsimp [m]; split_ifs <;> omega]
  have hconst : ∑ r ∈ Finset.range p, eZ p ((d : ℤ) * r) = if d = 0 then (p : ℂ) else 0 := by
    rw [eZ_geom_sum hp.pos (d : ℤ)]; by_cases h0 : d = 0
    · subst h0; simp
    · simp [h0, show ¬ ((p : ℤ) ∣ (d : ℤ)) from fun h => by have := Int.le_of_dvd (by omega : (0 : ℤ) < d) h; omega]
  have hscale : (1 / (p : ℂ)) * ∑ r ∈ Finset.range p, ((cosetAvgP p θ₀ z r : ℝ) : ℂ) * eZ p ((d : ℤ) * r) =
      (((1 - z) / (1 + z) : ℝ) : ℂ) * ((1 / (p : ℂ)) * ∑ r ∈ Finset.range p,
        (eZ p ((d : ℤ) * r) + (vb * eZ p (r : ℤ) / (1 - vb * eZ p (r : ℤ))) * eZ p ((d : ℤ) * r) +
          (v * eZ p (-(r : ℤ)) / (1 - v * eZ p (-(r : ℤ)))) * eZ p ((d : ℤ) * r))) := by
    unfold cosetAvgP; rw [hv_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hxn : ‖v * eZ p (-(r : ℤ))‖ = z ^ (p - 1) := by rw [norm_mul, hv_n, norm_eZ_one, mul_one]
    have hp_eq := poisson_partial_frac_c (x := v * eZ p (-(r : ℤ))) (by rw [hxn]; exact pow_lt_one₀ hz0.le hz1 (by omega))
    rw [hxn, show (z ^ (p - 1)) ^ 2 = z ^ (2 * (p - 1)) by rw [← pow_mul]; congr 1; omega, map_mul, hvb, eZ_conj, neg_neg] at hp_eq
    calc _ = (((1 - z) / (1 + z) : ℝ) : ℂ) * ((1 / (p : ℂ)) * ((((1 - z ^ (2 * (p - 1))) / ‖1 - v * eZ p (-(r : ℤ))‖ ^ 2 : ℝ) : ℂ) * eZ p ((d : ℤ) * r))) := by push_cast; ring
      _ = _ := by rw [hp_eq]; ring
  rw [hscale, Finset.sum_add_distrib, Finset.sum_add_distrib, hconst, hsum_pos, hsum_neg]
  unfold toeplitzCoeffP; dsimp only; rw [hv_def, hvb_def, Nat.mod_eq_of_lt hd]
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have h1z_c : (((1 - z) / (1 + z) / ‖1 - v ^ p‖ ^ 2 : ℝ) : ℂ) = (((1 - z) / (1 + z) : ℝ) : ℂ) / ((1 - v ^ p) * (1 - vb ^ p)) := by
    rw [Complex.ofReal_div, hnsq_p]
  by_cases h0 : d = 0
  · subst h0; simp only [↓reduceIte, h1z_c]
    have hvvp : v ^ p * vb ^ p = ((z ^ (2 * p * (p - 1)) : ℝ) : ℂ) := by
      rw [show v ^ p * vb ^ p = (v * vb) ^ p by ring, hvvb, ← Complex.ofReal_pow, ← pow_mul]; congr 2; ring
    have : (1 / (p : ℂ)) * ((p : ℂ) + (p : ℂ) * vb ^ p / (1 - vb ^ p) + (p : ℂ) * v ^ p / (1 - v ^ p)) =
        (1 - ((z ^ (2 * p * (p - 1)) : ℝ) : ℂ)) / ((1 - v ^ p) * (1 - vb ^ p)) := by field_simp [hp_ne, h1vp, h1vbp]; linear_combination -hvvp
    rw [this]; ring
  · simp only [h0, ↓reduceIte, h1z_c]
    have ha : v ^ d * vb ^ p = ((z ^ (2 * (p - 1) * d) : ℝ) : ℂ) * vb ^ (p - d) := by
      rw [show vb ^ p = vb ^ d * vb ^ (p - d) by rw [← pow_add]; congr 1; omega,
        show v ^ d * (vb ^ d * vb ^ (p - d)) = (v * vb) ^ d * vb ^ (p - d) by ring, hvvb, ← Complex.ofReal_pow, ← pow_mul]
    have hb : vb ^ (p - d) * v ^ p = ((z ^ (2 * (p - 1) * (p - d)) : ℝ) : ℂ) * v ^ d := by
      rw [show v ^ p = v ^ (p - d) * v ^ d by rw [← pow_add]; congr 1; omega,
        show vb ^ (p - d) * (v ^ (p - d) * v ^ d) = (v * vb) ^ (p - d) * v ^ d by ring, hvvb, ← Complex.ofReal_pow, ← pow_mul]
    have : (1 / (p : ℂ)) * (0 + (p : ℂ) * vb ^ (p - d) / (1 - vb ^ p) + (p : ℂ) * v ^ d / (1 - v ^ p)) =
        (v ^ d * (1 - ((z ^ (2 * (p - 1) * (p - d)) : ℝ) : ℂ)) + vb ^ (p - d) * (1 - ((z ^ (2 * (p - 1) * d) : ℝ) : ℂ))) / ((1 - v ^ p) * (1 - vb ^ p)) := by
      field_simp [hp_ne, h1vp, h1vbp]; linear_combination (p : ℂ) * (-ha - hb)
    rw [this]; ring

private lemma univCT_toeplitzCoeffP_zero_eq {p : ℕ} (hp3 : 3 ≤ p) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (d : ℕ) :
    toeplitzCoeffP p 0 z d = ((((1 - z) / (1 + z)) * (if d % p = 0 then 1 + z ^ (p * (p - 1))
      else z ^ ((p - 1) * (d % p)) + z ^ ((p - 1) * (p - d % p))) / (1 - z ^ (p * (p - 1))) : ℝ) : ℂ) := by
  have h1zp : 0 < 1 - z ^ (p * (p - 1)) := sub_pos.mpr (pow_lt_one₀ hz0.le hz1 (Nat.mul_pos (by omega) (by omega)).ne')
  have h1z : 0 < 1 + z := by linarith
  unfold toeplitzCoeffP; dsimp only; simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [show ‖(1 : ℂ) - ((z ^ (p - 1) : ℝ) : ℂ) ^ p‖ ^ 2 = (1 - z ^ (p * (p - 1))) ^ 2 by
    rw [← Complex.ofReal_pow, ← pow_mul, mul_comm (p - 1) p, show (1 : ℂ) - ((z ^ (p * (p - 1)) : ℝ) : ℂ) = ((1 - z ^ (p * (p - 1)) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1zp]]
  by_cases h0 : d % p = 0
  · simp only [h0, ↓reduceIte]; have h2 : z ^ (2 * p * (p - 1)) = (z ^ (p * (p - 1))) ^ 2 := by rw [← pow_mul]; congr 1; ring
    exact_mod_cast (by rw [h2]; field_simp [h1z.ne', h1zp.ne']; ring :
      (1 - z) / (1 + z) / (1 - z ^ (p * (p - 1))) ^ 2 * (1 - z ^ (2 * p * (p - 1))) =
        (1 - z) / (1 + z) * (1 + z ^ (p * (p - 1))) / (1 - z ^ (p * (p - 1))))
  · simp only [h0, ↓reduceIte]; set k := d % p; have hk_lt : k < p := Nat.mod_lt d (by omega)
    have h1 : z ^ ((p - 1) * k) * z ^ (2 * (p - 1) * (p - k)) = z ^ ((p - 1) * (p - k)) * z ^ (p * (p - 1)) := by
      rw [← pow_add, ← pow_add]; congr 1; zify [hk_lt.le, show 1 ≤ p by omega]; ring
    have h2 : z ^ ((p - 1) * (p - k)) * z ^ (2 * (p - 1) * k) = z ^ ((p - 1) * k) * z ^ (p * (p - 1)) := by
      rw [← pow_add, ← pow_add]; congr 1; zify [hk_lt.le, show 1 ≤ p by omega]; ring
    have hnum : ((z ^ (p - 1) : ℝ) : ℂ) ^ k * (1 - ((z ^ (2 * (p - 1) * (p - k)) : ℝ) : ℂ)) +
        ((z ^ (p - 1) : ℝ) : ℂ) ^ (p - k) * (1 - ((z ^ (2 * (p - 1) * k) : ℝ) : ℂ)) =
        (((z ^ ((p - 1) * k) + z ^ ((p - 1) * (p - k))) * (1 - z ^ (p * (p - 1))) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← pow_mul, ← pow_mul]; exact_mod_cast (by linear_combination -h1 - h2)
    rw [hnum]; push_cast; field_simp [h1z.ne', h1zp.ne']

/-- Exact entrywise Toeplitz domination `‖c_d(θ₀, z)‖ ≤ c_d(0, z)` for every odd prime `p`. -/
theorem toeplitzCoeffP_domination {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (θ₀ : ℝ)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (d : ℕ) :
    ‖toeplitzCoeffP p θ₀ z d‖ ≤ (toeplitzCoeffP p 0 z d).re ∧ 0 < (toeplitzCoeffP p 0 z d).re ∧
      toeplitzCoeffP p 0 z d = (((toeplitzCoeffP p 0 z d).re : ℝ) : ℂ) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h0eq := univCT_toeplitzCoeffP_zero_eq hp3 hz0 hz1 d
  have h1zp : 0 < 1 - z ^ (p * (p - 1)) := sub_pos.mpr (pow_lt_one₀ hz0.le hz1 (Nat.mul_pos (by omega) (by omega)).ne')
  have h1z_pos : 0 < (1 - z) / (1 + z) := div_pos (sub_pos.mpr hz1) (by linarith)
  refine ⟨?_, by rw [h0eq, Complex.ofReal_re]; split_ifs <;> positivity, by rw [h0eq, Complex.ofReal_re]⟩
  generalize hv_def : ((z ^ (p - 1) : ℝ) : ℂ) * Complex.exp (-((p - 1 : ℕ) : ℂ) * Complex.I * (θ₀ : ℂ)) = v
  generalize hvb_def : ((z ^ (p - 1) : ℝ) : ℂ) * Complex.exp (((p - 1 : ℕ) : ℂ) * Complex.I * (θ₀ : ℂ)) = vb
  have hcv : starRingEnd ℂ v = vb := by rw [← hv_def, ← hvb_def]; exact univCT_conj_v_exp p θ₀ z
  have hv_n : ‖v‖ = z ^ (p - 1) := by rw [← hv_def]; exact univCT_norm_v_exp p θ₀ hz0 (-(p - 1 : ℕ))
  have hvb_n : ‖vb‖ = z ^ (p - 1) := by rw [← hcv, Complex.norm_conj, hv_n]
  have hvvb : v * vb = ((z ^ (2 * (p - 1)) : ℝ) : ℂ) := by rw [← hv_def, ← hvb_def]; exact univCT_mul_v_exp p θ₀ z
  have hden_ge : 1 - z ^ (p * (p - 1)) ≤ ‖1 - v ^ p‖ := by
    have := norm_sub_norm_le (1 : ℂ) (v ^ p); rwa [norm_one, norm_pow, hv_n, ← pow_mul, mul_comm (p - 1) p] at this
  have hden_pos : 0 < ‖1 - v ^ p‖ := lt_of_lt_of_le h1zp hden_ge
  have hden_vb : ‖1 - vb ^ p‖ = ‖1 - v ^ p‖ := by
    rw [show 1 - vb ^ p = starRingEnd ℂ (1 - v ^ p) by rw [map_sub, map_one, map_pow, hcv], Complex.norm_conj]
  rw [h0eq, Complex.ofReal_re]; unfold toeplitzCoeffP; dsimp only; rw [hv_def, hvb_def]
  have hpref_n : ‖(((1 - z) / (1 + z) / ‖1 - v ^ p‖ ^ 2 : ℝ) : ℂ)‖ = ((1 - z) / (1 + z)) / ‖1 - v ^ p‖ ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos h1z_pos (pow_pos hden_pos 2))]
  by_cases h0 : d % p = 0
  · simp only [h0, ↓reduceIte, norm_mul, hpref_n]
    rw [show (1 : ℂ) - ((z ^ (2 * p * (p - 1)) : ℝ) : ℂ) = ((1 - z ^ (2 * p * (p - 1)) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (pow_lt_one₀ hz0.le hz1 (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)).ne')),
      show 1 - z ^ (2 * p * (p - 1)) = (1 - z ^ (p * (p - 1))) * (1 + z ^ (p * (p - 1))) by
        have : z ^ (2 * p * (p - 1)) = (z ^ (p * (p - 1))) ^ 2 := by rw [← pow_mul]; congr 1; ring
        rw [this]; ring]
    have hsq := sq_le_sq' (by linarith : -‖1 - v ^ p‖ ≤ 1 - z ^ (p * (p - 1))) hden_ge
    calc _ = ((1 - z) / (1 + z)) * (1 + z ^ (p * (p - 1))) * ((1 - z ^ (p * (p - 1))) / ‖1 - v ^ p‖ ^ 2) := by ring
      _ ≤ ((1 - z) / (1 + z)) * (1 + z ^ (p * (p - 1))) * (1 / (1 - z ^ (p * (p - 1)))) :=
          mul_le_mul_of_nonneg_left (by rw [div_le_div_iff₀ (pow_pos hden_pos 2) h1zp]; nlinarith) (by positivity)
      _ = _ := by ring
  · simp only [h0, ↓reduceIte]; set k := d % p; have hk_lt : k < p := Nat.mod_lt d hp.pos
    have ha : v ^ k * vb ^ p = ((z ^ (2 * (p - 1) * k) : ℝ) : ℂ) * vb ^ (p - k) := by
      rw [show vb ^ p = vb ^ k * vb ^ (p - k) by rw [← pow_add]; congr 1; omega,
        show v ^ k * (vb ^ k * vb ^ (p - k)) = (v * vb) ^ k * vb ^ (p - k) by ring, hvvb, ← Complex.ofReal_pow, ← pow_mul]
    have hb : vb ^ (p - k) * v ^ p = ((z ^ (2 * (p - 1) * (p - k)) : ℝ) : ℂ) * v ^ k := by
      rw [show v ^ p = v ^ (p - k) * v ^ k by rw [← pow_add]; congr 1; omega,
        show vb ^ (p - k) * (v ^ (p - k) * v ^ k) = (v * vb) ^ (p - k) * v ^ k by ring, hvvb, ← Complex.ofReal_pow, ← pow_mul]
    rw [show v ^ k * (1 - ((z ^ (2 * (p - 1) * (p - k)) : ℝ) : ℂ)) + vb ^ (p - k) * (1 - ((z ^ (2 * (p - 1) * k) : ℝ) : ℂ)) =
        v ^ k * (1 - vb ^ p) + vb ^ (p - k) * (1 - v ^ p) by linear_combination ha + hb, norm_mul, hpref_n]
    have htri : ‖v ^ k * (1 - vb ^ p) + vb ^ (p - k) * (1 - v ^ p)‖ ≤ (z ^ ((p - 1) * k) + z ^ ((p - 1) * (p - k))) * ‖1 - v ^ p‖ :=
      (norm_add_le _ _).trans <| by rw [norm_mul, norm_mul, norm_pow, norm_pow, hv_n, hvb_n, hden_vb, ← pow_mul, ← pow_mul]; ring_nf; rfl
    calc _ ≤ ((1 - z) / (1 + z)) / ‖1 - v ^ p‖ ^ 2 * ((z ^ ((p - 1) * k) + z ^ ((p - 1) * (p - k))) * ‖1 - v ^ p‖) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = ((1 - z) / (1 + z)) * (z ^ ((p - 1) * k) + z ^ ((p - 1) * (p - k))) / ‖1 - v ^ p‖ := by field_simp [hden_pos.ne']
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) h1zp hden_ge

/-! ## Section 4: Secular Specification, Universal Bounds, and `p = 3, 5` Recovery -/

/-- Specification and uniqueness of `sigmaPlusPSq p α` as the unique secular root in `(d_1, d_0)`. -/
theorem sigmaPlusPSq_secular_spec {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) {α : ℝ} (hα : 0 < α) :
    secularWeightP p α 1 < sigmaPlusPSq p α ∧ sigmaPlusPSq p α < secularWeightP p α 0 ∧
    (secularWeightP p α 0 - sigmaPlusPSq p α)⁻¹ = ∑ r ∈ Finset.Ico 1 p, (sigmaPlusPSq p α - secularWeightP p α r)⁻¹ ∧
    (∀ l : ℝ, secularWeightP p α 1 < l → l < secularWeightP p α 0 →
      (secularWeightP p α 0 - l)⁻¹ = ∑ r ∈ Finset.Ico 1 p, (l - secularWeightP p α r)⁻¹ → l = sigmaPlusPSq p α) := by
  have h : p.Prime ∧ p % 2 = 1 ∧ 0 < α := ⟨hp, hp_odd, hα⟩
  rw [show sigmaPlusPSq p α = (univCT_secular_exists_unique hp hp_odd hα).choose by unfold sigmaPlusPSq; rw [dite_eq_left h]]
  have hs := (univCT_secular_exists_unique hp hp_odd hα).choose_spec
  exact ⟨hs.1.1, hs.1.2.1, hs.1.2.2, fun l h1 h0 he => hs.2 l ⟨h1, h0, he⟩⟩

private lemma univCT_real_secular_quad_le {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) {α : ℝ} (hα : 0 < α)
    (x : Fin p → ℝ) (hx : ∑ r : Fin p, x r = 0) :
    ∑ r : Fin p, secularWeightP p α r.1 * (x r) ^ 2 ≤ sigmaPlusPSq p α * ∑ r : Fin p, (x r) ^ 2 := by
  have ⟨_, hl0, hsec, _⟩ := sigmaPlusPSq_secular_spec hp hp_odd hα
  have ⟨_, _, hbd, _⟩ := secularWeightP_strict_max_and_second hp hp_odd hα
  set lam := sigmaPlusPSq p α; set d0 := secularWeightP p α 0; set i0 : Fin p := ⟨0, hp.pos⟩
  have hx0 : x i0 = -∑ r ∈ Finset.univ.erase i0, x r := by linarith [Finset.add_sum_erase Finset.univ x (Finset.mem_univ i0)]
  have hpos_r : ∀ r ∈ Finset.univ.erase i0, 0 < lam - secularWeightP p α r.1 := fun r hr => by
    linarith [(hbd r.1 (Nat.pos_of_ne_zero fun h0 => (Finset.mem_erase.mp hr).1 (Fin.ext h0)) r.2).2]
  have hsec_fin : (d0 - lam)⁻¹ = ∑ r ∈ Finset.univ.erase i0, (lam - secularWeightP p α r.1)⁻¹ := by
    rw [hsec]; exact Finset.sum_nbij (fun r => (⟨r % p, Nat.mod_lt _ hp.pos⟩ : Fin p))
      (fun r hr => Finset.mem_erase.mpr ⟨fun he => by
        have hm := Finset.mem_Ico.mp hr; have hv := congrArg Fin.val he; dsimp [i0] at hv; rw [Nat.mod_eq_of_lt hm.2] at hv; omega, Finset.mem_univ _⟩)
      (fun a ha b hb h => by have hv := congrArg Fin.val h; dsimp at hv; rwa [Nat.mod_eq_of_lt (Finset.mem_Ico.mp ha).2, Nat.mod_eq_of_lt (Finset.mem_Ico.mp hb).2] at hv)
      (fun y hy => ⟨y.1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun h0 => (Finset.mem_erase.mp hy).1 (Fin.ext h0), y.2⟩), Fin.ext (Nat.mod_eq_of_lt y.2)⟩)
      (fun r hr => by dsimp only; rw [Nat.mod_eq_of_lt (Finset.mem_Ico.mp hr).2])
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i0)
    (fun r : Fin p => (Real.sqrt (lam - secularWeightP p α r.1))⁻¹) (fun r : Fin p => Real.sqrt (lam - secularWeightP p α r.1) * x r)
  have hlhs_in : ∑ r ∈ Finset.univ.erase i0, (Real.sqrt (lam - secularWeightP p α r.1))⁻¹ * (Real.sqrt (lam - secularWeightP p α r.1) * x r) =
      ∑ r ∈ Finset.univ.erase i0, x r := Finset.sum_congr rfl fun r hr => by field_simp [(Real.sqrt_pos.mpr (hpos_r r hr)).ne']
  rw [hlhs_in, ← neg_sq, ← hx0,
    show ∑ r ∈ Finset.univ.erase i0, ((Real.sqrt (lam - secularWeightP p α r.1))⁻¹) ^ 2 = (d0 - lam)⁻¹ by
      rw [hsec_fin]; exact Finset.sum_congr rfl fun r hr => by rw [inv_pow, Real.sq_sqrt (hpos_r r hr).le],
    show ∑ r ∈ Finset.univ.erase i0, (Real.sqrt (lam - secularWeightP p α r.1) * x r) ^ 2 =
      ∑ r ∈ Finset.univ.erase i0, (lam - secularWeightP p α r.1) * (x r) ^ 2 from
      Finset.sum_congr rfl fun r hr => by rw [mul_pow, Real.sq_sqrt (hpos_r r hr).le]] at hcs
  have hmul := mul_le_mul_of_nonneg_left hcs (by linarith : 0 ≤ d0 - lam)
  rw [← mul_assoc, mul_inv_cancel₀ (by linarith : d0 - lam ≠ 0), one_mul] at hmul
  have hsplit := Finset.add_sum_erase Finset.univ (fun r : Fin p => (secularWeightP p α r.1 - lam) * (x r) ^ 2) (Finset.mem_univ i0)
  have hneg : ∑ r ∈ Finset.univ.erase i0, (secularWeightP p α r.1 - lam) * (x r) ^ 2 =
      -∑ r ∈ Finset.univ.erase i0, (lam - secularWeightP p α r.1) * (x r) ^ 2 := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hre : ∑ r : Fin p, (secularWeightP p α r.1 - lam) * (x r) ^ 2 =
      (∑ r : Fin p, secularWeightP p α r.1 * (x r) ^ 2) - lam * ∑ r : Fin p, (x r) ^ 2 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  dsimp [i0, d0] at hsplit; linarith

/-- Universal strict bounds `max 1 (cTwoP p α) < sigmaPlusPSq p α < p` and their square-root form. -/
theorem sigmaPlusPSq_universal_bounds {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) {α : ℝ} (hα : 0 < α) :
    1 < sigmaPlusPSq p α ∧ cTwoP (p : ℝ) α < sigmaPlusPSq p α ∧ sigmaPlusPSq p α < (p : ℝ) ∧
    max 1 (Real.sqrt (cTwoP (p : ℝ) α)) < sigmaPlusP p α ∧ sigmaPlusP p α < Real.sqrt (p : ℝ) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα; set z : ℝ := (2 : ℝ) ^ (-α)
  have ⟨_, hl0, _, _⟩ := sigmaPlusPSq_secular_spec hp hp_odd hα
  have ⟨hd10, _, hbd, _⟩ := secularWeightP_strict_max_and_second hp hp_odd hα
  set d0 := secularWeightP p α 0; set n : ℕ := p - 1; have hn2 : 2 ≤ n := by omega
  have hd0_lt_p : d0 < (p : ℝ) := by
    dsimp [d0]; rw [univCT_secularWeight_d0_eq hp3 hα]
    have hfrac : ((1 - z) / (1 + z)) * ((1 + z ^ n) / (1 - z ^ n)) < 1 := by
      rw [div_mul_div_comm, div_lt_one (mul_pos (by linarith) (sub_pos.mpr (pow_lt_one₀ hz0.le hz1 (by omega))))]
      have : z ^ n < z := by simpa [pow_one] using pow_lt_pow_right_of_lt_one₀ hz0 hz1 (by omega : 1 < n)
      nlinarith
    nlinarith [show (0 : ℝ) < (p : ℝ) by exact_mod_cast hp.pos]
  let x : Fin p → ℝ := fun r => if r.1 = 0 then (n : ℝ) else -1
  have hcard_er : (Finset.univ.erase (⟨0, hp.pos⟩ : Fin p)).card = n := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hx_sum : ∑ r : Fin p, x r = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hp.pos⟩ : Fin p)),
      Finset.sum_congr rfl fun r hr => show x r = -1 by simp only [x, show r.1 ≠ 0 from fun h0 => (Finset.mem_erase.mp hr).1 (Fin.ext h0), ↓reduceIte],
      Finset.sum_const, nsmul_eq_mul, hcard_er]; simp [x]
  have hx_norm : ∑ r : Fin p, (x r) ^ 2 = (p : ℝ) * (n : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hp.pos⟩ : Fin p)),
      Finset.sum_congr rfl fun r hr => show (x r) ^ 2 = 1 by simp only [x, show r.1 ≠ 0 from fun h0 => (Finset.mem_erase.mp hr).1 (Fin.ext h0), ↓reduceIte]; norm_num,
      Finset.sum_const, nsmul_eq_mul, hcard_er]; simp [x]
    rw [show (n : ℝ) = (p : ℝ) - 1 by dsimp [n]; rw [Nat.cast_sub hp.pos, Nat.cast_one]]; ring
  have hx_quad : ∑ r : Fin p, secularWeightP p α r.1 * (x r) ^ 2 = (n : ℝ) ^ 2 * d0 + ∑ r ∈ Finset.Ico 1 p, secularWeightP p α r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hp.pos⟩ : Fin p))]
    have hrest : ∑ r ∈ Finset.univ.erase (⟨0, hp.pos⟩ : Fin p), secularWeightP p α r.1 * (x r) ^ 2 = ∑ r ∈ Finset.Ico 1 p, secularWeightP p α r :=
      Finset.sum_nbij (fun r : Fin p => r.1)
        (fun r hr => Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun h0 => (Finset.mem_erase.mp hr).1 (Fin.ext h0), r.2⟩)
        (fun _ _ _ _ h => Fin.ext h)
        (fun r hr => ⟨⟨r, (Finset.mem_Ico.mp hr).2⟩, Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨fun h => by have := (Finset.mem_Ico.mp hr).1; have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩), rfl⟩)
        (fun r hr => by have hne : r.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hr).1 (Fin.ext h0); simp only [x, hne, ↓reduceIte]; ring)
    rw [hrest]; simp [x, d0]; ring
  have hray := univCT_real_secular_quad_le hp hp_odd hα x hx_sum; rw [hx_quad, hx_norm] at hray
  have hpn_pos : 0 < (p : ℝ) * (n : ℝ) := mul_pos (by exact_mod_cast hp.pos) (by exact_mod_cast (by omega : 0 < n))
  have hgt1 : 1 < sigmaPlusPSq p α := by
    have hgeom : (1 - z) * ∑ j ∈ Finset.range n, z ^ j = 1 - z ^ n := by have := geom_sum_mul z n; linarith
    have hpair_pos : 0 < ∑ k ∈ Finset.Ico 1 n, (1 - z ^ k) * (1 - z ^ (n - k)) := Finset.sum_pos (fun k hk => mul_pos
      (sub_pos.mpr (pow_lt_one₀ hz0.le hz1 (by have := Finset.mem_Ico.mp hk; omega)))
      (sub_pos.mpr (pow_lt_one₀ hz0.le hz1 (by have := Finset.mem_Ico.mp hk; omega)))) (Finset.nonempty_Ico.mpr (by omega))
    have hsum_rev : ∑ k ∈ Finset.Ico 1 n, z ^ (n - k) = ∑ k ∈ Finset.Ico 1 n, z ^ k := Finset.sum_nbij (fun k => n - k)
      (fun k hk => by have := Finset.mem_Ico.mp hk; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun a ha b hb h => by have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; dsimp at h; omega)
      (fun y hy => by have := Finset.mem_Ico.mp hy; exact ⟨n - y, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp; omega⟩)
      (fun _ _ => rfl)
    have hpair_eq : ∑ k ∈ Finset.Ico 1 n, (1 - z ^ k) * (1 - z ^ (n - k)) = ((n : ℝ) - 1) * (1 + z ^ n) - 2 * ∑ k ∈ Finset.Ico 1 n, z ^ k := by
      have hterm : ∀ k ∈ Finset.Ico 1 n, (1 - z ^ k) * (1 - z ^ (n - k)) = (1 + z ^ n) - z ^ k - z ^ (n - k) := fun k hk => by
        have := Finset.mem_Ico.mp hk; have hzmul : z ^ k * z ^ (n - k) = z ^ n := by rw [← pow_add]; congr 1; omega
        linear_combination hzmul
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, hsum_rev]; ring
    have hgeom_split : (1 + z) * ∑ j ∈ Finset.range n, z ^ j = (1 + z ^ n) + 2 * ∑ k ∈ Finset.Ico 1 n, z ^ k := by
      have h1 : Finset.range n = insert 0 (Finset.Ico 1 n) := by ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have h2 : ∑ j ∈ Finset.range n, z ^ (j + 1) = (∑ k ∈ Finset.Ico 1 n, z ^ k) + z ^ n := by
        have hnb : ∑ j ∈ Finset.range n, z ^ (j + 1) = ∑ k ∈ Finset.Ico 1 (n + 1), z ^ k := Finset.sum_nbij (· + 1)
          (fun j hj => Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩) (fun _ _ _ _ h => Nat.succ_injective h)
          (fun k hk => ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega)), by have := Finset.mem_Ico.mp hk; dsimp only; omega⟩)
          (fun _ _ => rfl)
        rw [hnb, Finset.sum_Ico_succ_top (by omega : 1 ≤ n)]
      have h3 : z * ∑ j ∈ Finset.range n, z ^ j = ∑ j ∈ Finset.range n, z ^ (j + 1) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [pow_succ']
      have h4 : ∑ j ∈ Finset.range n, z ^ j = 1 + ∑ k ∈ Finset.Ico 1 n, z ^ k := by rw [h1, Finset.sum_insert (by simp), pow_zero]
      linarith [h2, h3, h4]
    have hS_pos : 0 < ∑ j ∈ Finset.range n, z ^ j := Finset.sum_pos (fun j _ => pow_pos hz0 j) (Finset.nonempty_range_iff.mpr (by omega))
    have hd0_gt : (p : ℝ) < (n : ℝ) * d0 := by
      dsimp [d0]; rw [univCT_secularWeight_d0_eq hp3 hα]; set S0 : ℝ := ∑ j ∈ Finset.range n, z ^ j
      have hrew : (n : ℝ) * ((p : ℝ) * ((1 - z) / (1 + z)) * ((1 + z ^ n) / (1 - z ^ n))) =
          (p : ℝ) * ((n : ℝ) * (1 + z ^ n) / ((1 + z) * S0)) := by rw [← hgeom]; field_simp [(by linarith : 1 + z ≠ 0), (sub_pos.mpr hz1).ne', hS_pos.ne']
      rw [hrew]; exact lt_mul_of_one_lt_right (by exact_mod_cast hp.pos) ((one_lt_div (mul_pos (by linarith) hS_pos)).mpr (by linarith))
    nlinarith [Finset.sum_pos (fun r hr => (hbd r (Finset.mem_Ico.mp hr).1 (Finset.mem_Ico.mp hr).2).1) (Finset.nonempty_Ico.mpr (by omega))]
  have hgt_c2 : cTwoP (p : ℝ) α < sigmaPlusPSq p α := by
    have hdft := toeplitzCoeffP_dft_eq hp hp_odd 0 hz0 hz1 0 hp.pos
    simp only [Nat.cast_zero, zero_mul, eZ_zero, mul_one] at hdft
    rw [univCT_toeplitzCoeffP_zero_eq hp3 hz0 hz1 0] at hdft; simp only [Nat.zero_mod, ↓reduceIte] at hdft
    have hre : (1 / (p : ℝ)) * ∑ r ∈ Finset.range p, cosetAvgP p 0 z r =
        ((1 - z) / (1 + z)) * (1 + z ^ (p * n)) / (1 - z ^ (p * n)) := by
      rw [← Complex.ofReal_sum, show (1 / (p : ℂ)) = (((1 / (p : ℝ)) : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul] at hdft; exact_mod_cast hdft
    have hsplit : ∑ r ∈ Finset.range p, secularWeightP p α r = d0 + ∑ r ∈ Finset.Ico 1 p, secularWeightP p α r := by
      rw [show Finset.range p = insert 0 (Finset.Ico 1 p) by ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega, Finset.sum_insert (by simp)]
    set S : ℝ := (p : ℝ)⁻¹ * ∑ r ∈ Finset.range p, secularWeightP p α r; have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.pos.ne'
    have hS_lt_d0 : S < d0 := by
      have hrest := (Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Ico.mpr (by omega)) fun r hr =>
        lt_of_le_of_lt (hbd r (Finset.mem_Ico.mp hr).1 (Finset.mem_Ico.mp hr).2).2 hd10).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico])
      rw [Nat.cast_sub hp.pos, Nat.cast_one] at hrest
      have := mul_lt_mul_of_pos_left (by linarith : ∑ r ∈ Finset.range p, secularWeightP p α r < (p : ℝ) * d0) (inv_pos.mpr (by exact_mod_cast hp.pos : (0 : ℝ) < p))
      rwa [← mul_assoc, inv_mul_cancel₀ hp_ne, one_mul] at this
    have hS_gt_c2 : cTwoP (p : ℝ) α < S := by
      have hsum : ∑ r ∈ Finset.range p, secularWeightP p α r = (p : ℝ) * cTwoP (p : ℝ) α * ((1 + z ^ (p * n)) / (1 - z ^ (p * n))) := by
        unfold secularWeightP cTwoP; rw [← Finset.mul_sum, show ∑ r ∈ Finset.range p, cosetAvgP p 0 z r =
          (p : ℝ) * (((1 - z) / (1 + z)) * (1 + z ^ (p * n)) / (1 - z ^ (p * n))) by field_simp [hp_ne] at hre ⊢; linarith]; ring
      dsimp [S]; rw [hsum, show (p : ℝ)⁻¹ * ((p : ℝ) * cTwoP (p : ℝ) α * ((1 + z ^ (p * n)) / (1 - z ^ (p * n)))) =
        cTwoP (p : ℝ) α * ((1 + z ^ (p * n)) / (1 - z ^ (p * n))) by field_simp [hp_ne]]
      exact lt_mul_of_one_lt_right (by unfold cTwoP; exact div_pos (mul_pos (by exact_mod_cast hp.pos) (sub_pos.mpr hz1)) (by linarith))
        ((one_lt_div (sub_pos.mpr (pow_lt_one₀ hz0.le hz1 (by nlinarith)))).mpr (by linarith [pow_pos hz0 (p * n)]))
    have hsum_S : ∑ r ∈ Finset.Ico 1 p, secularWeightP p α r = (p : ℝ) * S - d0 := by
      linarith [show (p : ℝ) * S = ∑ r ∈ Finset.range p, secularWeightP p α r by dsimp [S]; field_simp [hp_ne]]
    have hray_S : (p : ℝ) * (n : ℝ) * S < (n : ℝ) ^ 2 * d0 + ∑ r ∈ Finset.Ico 1 p, secularWeightP p α r := by
      rw [hsum_S]
      have hsub_id : (n : ℝ) ^ 2 * d0 + ((p : ℝ) * S - d0) - (p : ℝ) * (n : ℝ) * S = (p : ℝ) * ((p : ℝ) - 2) * (d0 - S) := by
        rw [show (n : ℝ) = (p : ℝ) - 1 by dsimp [n]; rw [Nat.cast_sub hp.pos, Nat.cast_one]]; ring
      linarith [hsub_id, mul_pos (mul_pos (by exact_mod_cast hp.pos : (0 : ℝ) < p) (show (0 : ℝ) < (p : ℝ) - 2 by linarith [show (3 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp3])) (by linarith : 0 < d0 - S)]
    nlinarith
  have hlt_p : sigmaPlusPSq p α < (p : ℝ) := lt_trans hl0 hd0_lt_p
  refine ⟨hgt1, hgt_c2, hlt_p, max_lt ?_ ?_, Real.sqrt_lt_sqrt (by linarith) hlt_p⟩
  · unfold sigmaPlusP; rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hgt1
  · unfold sigmaPlusP; exact Real.sqrt_lt_sqrt (by unfold cTwoP; exact div_nonneg (mul_nonneg (by exact_mod_cast hp.pos.le) (by linarith)) (by linarith)) hgt_c2

private lemma univCT_p5_secular_alg (K u v a1 a2 w : ℝ) (h0 : 2 * (u + v) - w ≠ 0)
    (h1 : w - (a1 * u + a2 * v) ≠ 0) (h2 : w - (a2 * u + a1 * v) ≠ 0)
    (hs : a1 + a2 = -1) (hpq : a1 * a2 = -1) (hq : w ^ 2 - (u + v) * w = u ^ 2 + u * v + v ^ 2) :
    (K * (2 * (u + v) - w))⁻¹ = 2 * (K * (w - (a1 * u + a2 * v)))⁻¹ + 2 * (K * (w - (a2 * u + a1 * v)))⁻¹ := by
  have hsq : a1 ^ 2 + a2 ^ 2 = 3 := by nlinarith [hs, hpq]
  have hnum : (w - (a1 * u + a2 * v)) * (w - (a2 * u + a1 * v)) = 2 * (2 * (u + v) - w) * ((w - (a2 * u + a1 * v)) + (w - (a1 * u + a2 * v))) := by
    calc _ = w ^ 2 - (a1 + a2) * (u + v) * w + a1 * a2 * (u ^ 2 + v ^ 2) + (a1 ^ 2 + a2 ^ 2) * u * v := by ring
      _ = w ^ 2 + (u + v) * w - u ^ 2 - v ^ 2 + 3 * u * v := by rw [hs, hpq, hsq]; ring
      _ = 2 * (2 * (u + v) - w) * (2 * w + (u + v)) := by linear_combination 5 * hq
      _ = 2 * (2 * (u + v) - w) * (2 * w - (a1 + a2) * (u + v)) := by rw [hs]; ring
      _ = _ := by ring
  rw [mul_inv, mul_inv, mul_inv, show 2 * (K⁻¹ * (w - (a1 * u + a2 * v))⁻¹) + 2 * (K⁻¹ * (w - (a2 * u + a1 * v))⁻¹) =
    K⁻¹ * (2 * (w - (a1 * u + a2 * v))⁻¹ + 2 * (w - (a2 * u + a1 * v))⁻¹) by ring]
  refine congrArg (K⁻¹ * ·) ?_; rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div, mul_one_div, mul_one_div,
    div_add_div _ _ h1 h2, div_eq_div_iff h0 (mul_ne_zero h1 h2)]; linarith [hnum]

private lemma univCT_recover_p5 {α : ℝ} (hα : 0 < α) : sigmaPlusPSq 5 α = sigmaPlus5Sq α := by
  have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα; set z : ℝ := (2 : ℝ) ^ (-α); have h1z : 0 < 1 + z := by linarith
  have hp5 : Nat.Prime 5 := by decide
  set s0 : ℝ := 1 + z ^ 20; set s1 : ℝ := z ^ 4 + z ^ 16; set s2 : ℝ := z ^ 8 + z ^ 12
  set P : ℝ := ((1 - z) / (1 + z)) / (1 - z ^ 20)
  have hP_pos : 0 < P := div_pos (div_pos (sub_pos.mpr hz1) h1z) (sub_pos.mpr (pow_lt_one₀ hz0.le hz1 (by decide)))
  have hd_dft : ∀ r : ℕ, r < 5 → secularWeightP 5 α r =
      5 * P * (s0 + 2 * Real.cos (2 * Real.pi * (r : ℝ) / 5) * s1 + 2 * Real.cos (4 * Real.pi * (r : ℝ) / 5) * s2) := fun r hr => by
    have hinv : ((cosetAvgP 5 0 z r : ℝ) : ℂ) = ∑ d ∈ Finset.range 5, toeplitzCoeffP 5 0 z d * eZ 5 (-((d : ℤ) * r)) := by
      rw [Finset.sum_congr rfl fun d hd => by rw [← toeplitzCoeffP_dft_eq hp5 (by decide) 0 hz0 hz1 d (Finset.mem_range.mp hd)]]
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      have hinner : ∀ t ∈ Finset.range 5, ∑ d ∈ Finset.range 5, (1 / ((5 : ℕ) : ℂ)) * (((cosetAvgP 5 0 z t : ℝ) : ℂ) * eZ 5 ((d : ℤ) * t)) * eZ 5 (-((d : ℤ) * r)) =
          if t = r then ((cosetAvgP 5 0 z r : ℝ) : ℂ) else 0 := fun t ht => by
        have ht' := Finset.mem_range.mp ht
        rw [show ∑ d ∈ Finset.range 5, (1 / ((5 : ℕ) : ℂ)) * (((cosetAvgP 5 0 z t : ℝ) : ℂ) * eZ 5 ((d : ℤ) * t)) * eZ 5 (-((d : ℤ) * r)) =
            (1 / (5 : ℂ)) * ((cosetAvgP 5 0 z t : ℝ) : ℂ) * ∑ d ∈ Finset.range 5, eZ 5 (((t : ℤ) - r) * d) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by
            rw [show (1 / ((5 : ℕ) : ℂ)) * (((cosetAvgP 5 0 z t : ℝ) : ℂ) * eZ 5 ((d : ℤ) * t)) * eZ 5 (-((d : ℤ) * r)) =
              (1 / (5 : ℂ)) * ((cosetAvgP 5 0 z t : ℝ) : ℂ) * (eZ 5 ((d : ℤ) * t) * eZ 5 (-((d : ℤ) * r))) by push_cast; ring, ← eZ_add]; congr 2; ring,
          eZ_geom_sum (by decide : 0 < 5)]
        by_cases htr : t = r
        · subst htr; simp; ring
        · simp [htr, show ¬ ((5 : ℤ) ∣ ((t : ℤ) - r)) from fun ⟨q, hq⟩ => htr (by omega)]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hr)]
    have hre := congrArg Complex.re hinv
    have hcos_re : ∀ d : ℕ, (eZ 5 (-((d : ℤ) * r))).re = Real.cos (2 * Real.pi * ((d * r : ℕ) : ℝ) / 5) := fun d => by
      unfold eZ; rw [show 2 * (Real.pi : ℂ) * Complex.I * (-((d : ℤ) * r) : ℤ) / ((5 : ℕ) : ℂ) =
        ((-(2 * Real.pi * ((d * r : ℕ) : ℝ) / 5) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have hcos_m : ∀ k : ℕ, k ≤ 5 → Real.cos (2 * Real.pi * (((5 - k) * r : ℕ) : ℝ) / 5) = Real.cos (2 * Real.pi * ((k * r : ℕ) : ℝ) / 5) := fun k hk => by
      rw [show 2 * Real.pi * (((5 - k) * r : ℕ) : ℝ) / 5 = -(2 * Real.pi * ((k * r : ℕ) : ℝ) / 5 - (r : ℤ) * (2 * Real.pi)) by
        push_cast [Nat.cast_sub hk]; ring, Real.cos_neg, Real.cos_sub_int_mul_two_pi]
    simp_rw [univCT_toeplitzCoeffP_zero_eq (p := 5) (by decide) hz0 hz1] at hre
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Complex.add_re, Complex.re_ofReal_mul, hcos_re, Complex.ofReal_re] at hre
    have h4 := hcos_m 1 (by decide); have h3 := hcos_m 2 (by decide); norm_num at h4 h3
    norm_num [Real.cos_zero] at hre; rw [h4, h3] at hre; unfold secularWeightP; rw [hre]
    rw [show 2 * Real.pi * (2 * (r : ℝ)) / 5 = 4 * Real.pi * (r : ℝ) / 5 by ring]; dsimp [P, s0, s1, s2]; ring
  set α₁ : ℝ := 2 * Real.cos (2 * Real.pi / 5); set α₂ : ℝ := 2 * Real.cos (4 * Real.pi / 5)
  have hα_sum : α₁ + α₂ = -1 := by
    have hg := congrArg Complex.re (eZ_geom_sum (by decide : 0 < 5) 1)
    simp only [one_mul] at hg; rw [ite_eq_right (by decide : ¬ (((5 : ℕ) : ℤ) ∣ 1)), Complex.zero_re] at hg
    have hre : ∀ r : ℕ, (eZ 5 (r : ℤ)).re = Real.cos (2 * Real.pi * (r : ℝ) / 5) := fun r => by
      unfold eZ; rw [show 2 * (Real.pi : ℂ) * Complex.I * (r : ℤ) / ((5 : ℕ) : ℂ) =
        ((2 * Real.pi * (r : ℝ) / 5 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Complex.add_re, hre] at hg; norm_num [Real.cos_zero] at hg
    rw [show Real.cos (2 * Real.pi * 2 / 5) = Real.cos (4 * Real.pi / 5) by ring_nf,
      show Real.cos (2 * Real.pi * 3 / 5) = Real.cos (4 * Real.pi / 5) by rw [show 2 * Real.pi * 3 / 5 = -(4 * Real.pi / 5 - 2 * Real.pi) by ring, Real.cos_neg, Real.cos_sub_two_pi],
      show Real.cos (2 * Real.pi * 4 / 5) = Real.cos (2 * Real.pi / 5) by rw [show 2 * Real.pi * 4 / 5 = -(2 * Real.pi / 5 - 2 * Real.pi) by ring, Real.cos_neg, Real.cos_sub_two_pi]] at hg
    dsimp [α₁, α₂]; linarith
  have hα_prod : α₁ * α₂ = -1 := by
    have hdbl : α₂ = α₁ ^ 2 - 2 := by dsimp [α₁, α₂]; rw [show 4 * Real.pi / 5 = 2 * (2 * Real.pi / 5) by ring, Real.cos_two_mul]; ring
    nlinarith [hα_sum, hdbl]
  have hα1_pos : 0 < α₁ := by linarith [Real.cos_pos_of_mem_Ioo (x := 2 * Real.pi / 5) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
  have hα1_lt1 : α₁ < 1 := by
    have hlt := Real.strictAntiOn_cos (a := Real.pi / 3) (b := 2 * Real.pi / 5)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_three] at hlt; dsimp [α₁]; linarith
  have hα2_neg : α₂ < 0 := by linarith [hα_sum, hα1_pos]
  have hd0 : secularWeightP 5 α 0 = 5 * P * (s0 + 2 * s1 + 2 * s2) := by simpa [Real.cos_zero] using hd_dft 0 (by decide)
  have hd1 : secularWeightP 5 α 1 = 5 * P * (s0 + α₁ * s1 + α₂ * s2) := by simpa [α₁, α₂] using hd_dft 1 (by decide)
  have hd2 : secularWeightP 5 α 2 = 5 * P * (s0 + α₂ * s1 + α₁ * s2) := by
    have h := hd_dft 2 (by decide); norm_num at h
    rw [show 4 * Real.pi * 2 / 5 = -(2 * Real.pi / 5 - 2 * Real.pi) by ring, Real.cos_neg, Real.cos_sub_two_pi, show 2 * Real.pi * 2 / 5 = 4 * Real.pi / 5 by ring] at h; simpa [α₁, α₂] using h
  have hd3 : secularWeightP 5 α 3 = secularWeightP 5 α 2 := by simpa using univCT_secularWeight_symm α (p := 5) (r := 2) (by decide) (by decide)
  have hd4 : secularWeightP 5 α 4 = secularWeightP 5 α 1 := by simpa using univCT_secularWeight_symm α (p := 5) (r := 1) (by decide) (by decide)
  set rad : ℝ := Real.sqrt (((s1 - s2) / 2) ^ 2 + (s1 + s2) ^ 2); set t : ℝ := (s1 + s2) / 2 + rad
  have hsp_eq : sigmaPlus5Sq α = 5 * P * (s0 + t) := by unfold sigmaPlus5Sq; dsimp [P, s0, s1, s2, t, rad]; ring
  have hrad_sq : rad ^ 2 = ((s1 - s2) / 2) ^ 2 + (s1 + s2) ^ 2 := Real.sq_sqrt (by positivity)
  have hs1_pos : 0 < s1 := by positivity
  have hs2_pos : 0 < s2 := by positivity
  have hrad_gt : s1 + s2 < rad := (Real.sqrt_sq (by linarith : 0 ≤ s1 + s2)).symm.le.trans_lt (Real.sqrt_lt_sqrt (by positivity) (by
    have hs12 : 0 < s1 - s2 := by rw [show s1 - s2 = z ^ 4 * (1 - z ^ 4) * (1 - z ^ 8) by dsimp [s1, s2]; ring]; exact mul_pos (mul_pos (pow_pos hz0 4) (sub_pos.mpr (pow_lt_one₀ hz0.le hz1 (by decide)))) (sub_pos.mpr (pow_lt_one₀ hz0.le hz1 (by decide)))
    nlinarith))
  have hrad_lt : rad < 3 / 2 * (s1 + s2) := (Real.sqrt_lt_sqrt (by positivity) (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith : 0 ≤ 3 / 2 * (s1 + s2)))
  have ht1 : α₁ * s1 + α₂ * s2 < t := by dsimp [t]; nlinarith
  have ht2 : α₂ * s1 + α₁ * s2 < t := by dsimp [t]; nlinarith
  have ht0 : t < 2 * (s1 + s2) := by dsimp [t]; linarith
  symm; refine (sigmaPlusPSq_secular_spec hp5 (by decide) hα).2.2.2 (sigmaPlus5Sq α)
    (by rw [hsp_eq, hd1]; exact mul_lt_mul_of_pos_left (by linarith) (by positivity))
    (by rw [hsp_eq, hd0]; exact mul_lt_mul_of_pos_left (by linarith) (by positivity)) ?_
  have hsum4 : ∑ r ∈ Finset.Ico 1 5, (sigmaPlus5Sq α - secularWeightP 5 α r)⁻¹ = 2 * (sigmaPlus5Sq α - secularWeightP 5 α 1)⁻¹ + 2 * (sigmaPlus5Sq α - secularWeightP 5 α 2)⁻¹ := by
    rw [show (Finset.Ico 1 5 : Finset ℕ) = {1, 2, 3, 4} by decide, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)), Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), Finset.sum_singleton, hd3, hd4]; ring
  rw [hsum4, hsp_eq, hd0, hd1, hd2,
    show 5 * P * (s0 + 2 * s1 + 2 * s2) - 5 * P * (s0 + t) = 5 * P * (2 * (s1 + s2) - t) by ring,
    show 5 * P * (s0 + t) - 5 * P * (s0 + α₁ * s1 + α₂ * s2) = 5 * P * (t - (α₁ * s1 + α₂ * s2)) by ring,
    show 5 * P * (s0 + t) - 5 * P * (s0 + α₂ * s1 + α₁ * s2) = 5 * P * (t - (α₂ * s1 + α₁ * s2)) by ring]
  have hq_t : t ^ 2 - (s1 + s2) * t = s1 ^ 2 + s1 * s2 + s2 ^ 2 := by
    have h1 : (t - (s1 + s2) / 2) ^ 2 = rad ^ 2 := by dsimp [t]; ring
    linear_combination h1 + hrad_sq
  exact univCT_p5_secular_alg (5 * P) s1 s2 α₁ α₂ t
    (sub_ne_zero.mpr ht0.ne') (sub_ne_zero.mpr ht1.ne') (sub_ne_zero.mpr ht2.ne') hα_sum hα_prod hq_t

/-- Exact recovery of `SB #752` (`p = 3`, `sigmaPlusSq`) and `SB #756` (`p = 5`, `sigmaPlus5Sq`). -/
theorem sigmaPlusPSq_recovers_p3_and_p5 {α : ℝ} (hα : 0 < α) :
    sigmaPlusPSq 3 α = sigmaPlusSq α ∧ sigmaPlusPSq 5 α = sigmaPlus5Sq α := by
  refine ⟨?_, univCT_recover_p5 hα⟩
  have ⟨hz0, hz1⟩ := two_rpow_neg_bounds hα; set z : ℝ := (2 : ℝ) ^ (-α); have h1z : 0 < 1 + z := by linarith
  have hp3 : Nat.Prime 3 := by decide
  have hsym := univCT_secularWeight_symm α (p := 3) (r := 1) (by decide) (by decide)
  have hd10 := (secularWeightP_strict_max_and_second hp3 (by decide) hα).1
  have hsum3 : secularWeightP 3 α 0 + 2 * secularWeightP 3 α 1 = 9 * ((1 - z) / (1 + z)) * ((1 + z ^ 6) / (1 - z ^ 6)) := by
    have hdft := toeplitzCoeffP_dft_eq hp3 (by decide) 0 hz0 hz1 0 (by decide)
    simp only [Nat.cast_zero, zero_mul, eZ_zero, mul_one] at hdft
    rw [univCT_toeplitzCoeffP_zero_eq (by decide) hz0 hz1 0] at hdft; simp only [Nat.zero_mod, ↓reduceIte] at hdft
    have hre : (1 / (3 : ℝ)) * (cosetAvgP 3 0 z 0 + cosetAvgP 3 0 z 1 + cosetAvgP 3 0 z 2) = ((1 - z) / (1 + z)) * ((1 + z ^ 6) / (1 - z ^ 6)) := by
      have hc : (1 / (3 : ℝ)) * ∑ x ∈ Finset.range 3, cosetAvgP 3 0 z x = (1 - z) / (1 + z) * (1 + z ^ (3 * (3 - 1))) / (1 - z ^ (3 * (3 - 1))) := by
        rw [← Complex.ofReal_sum, show (1 / ((3 : ℕ) : ℂ)) = (((1 / (3 : ℝ)) : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul] at hdft; exact_mod_cast hdft
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hc
      simpa [add_assoc, mul_div_assoc] using hc
    change (3 : ℝ) * cosetAvgP 3 0 z 0 + 2 * ((3 : ℝ) * cosetAvgP 3 0 z 1) = _
    have hsym' : cosetAvgP 3 0 z 2 = cosetAvgP 3 0 z 1 := by have h := hsym; unfold secularWeightP at h; norm_num at h; exact h
    rw [hsym'] at hre; linarith
  have hd0_eq : secularWeightP 3 α 0 = 3 * ((1 - z) / (1 + z)) * ((1 + z ^ 2) / (1 - z ^ 2)) := by simpa using univCT_secularWeight_d0_eq (p := 3) (by decide) hα
  have hsp_eq : sigmaPlusSq α = (2 * secularWeightP 3 α 0 + secularWeightP 3 α 1) / 3 := by
    have h1z2 : 0 < 1 - z ^ 2 := sub_pos.mpr (pow_lt_one₀ hz0.le hz1 (by decide))
    have h1z6 : 0 < 1 - z ^ 6 := sub_pos.mpr (pow_lt_one₀ hz0.le hz1 (by decide))
    have hsp : sigmaPlusSq α = 3 * ((1 - z) / (1 + z)) * ((1 + z ^ 2 + z ^ 4 + z ^ 6) / (1 - z ^ 6)) := by
      unfold sigmaPlusSq; dsimp only; field_simp [h1z.ne', (by positivity : 1 + z ^ 2 + z ^ 4 ≠ 0), h1z6.ne']; ring
    rw [hsp, show (2 * secularWeightP 3 α 0 + secularWeightP 3 α 1) / 3 =
      (3 * secularWeightP 3 α 0 + (secularWeightP 3 α 0 + 2 * secularWeightP 3 α 1)) / 6 by ring, hsum3, hd0_eq]
    field_simp [h1z.ne', h1z2.ne', h1z6.ne']; ring
  symm; refine (sigmaPlusPSq_secular_spec hp3 (by decide) hα).2.2.2 (sigmaPlusSq α) (by linarith) (by linarith) ?_
  rw [show (Finset.Ico 1 3 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by decide), hsym, hsp_eq]
  have hne : secularWeightP 3 α 0 - secularWeightP 3 α 1 ≠ 0 := by linarith
  rw [show secularWeightP 3 α 0 - (2 * secularWeightP 3 α 0 + secularWeightP 3 α 1) / 3 = (secularWeightP 3 α 0 - secularWeightP 3 α 1) / 3 by ring,
    show (2 * secularWeightP 3 α 0 + secularWeightP 3 α 1) / 3 - secularWeightP 3 α 1 = 2 * (secularWeightP 3 α 0 - secularWeightP 3 α 1) / 3 by ring]
  field_simp [hne]; ring

end CollatzAnalytic
/- APAF Bioinformatics | SyracuseUniversalCosetToeplitzBase.lean | Approved | 2026-12-31 -/
