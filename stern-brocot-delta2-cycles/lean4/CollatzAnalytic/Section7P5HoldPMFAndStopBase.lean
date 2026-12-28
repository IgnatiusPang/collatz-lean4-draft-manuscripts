/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.Section7P5PascalAndPairCore
import CollatzAnalytic.Section7HoldPMF
import CollatzAnalytic.ChernoffLocalLimitMain

/-!
# `CollatzAnalytic.Section7P5HoldPMFAndStopBase`

Stage A foundation (3 of 3) for `SB #729`: general-`q₀` 2D holding-time PMF
`holdPMFQ0`, discrete PMF normalisation, exact means, 2D non-degeneracy, uniform
exponential tail on `[163/256, 327/512]`, `tao_lemma_7_6_p5_hold` (via
`tao_lemma_2_2_pointwise` and `tao_lemma_2_2_tail`), the renewal stopping process
`stopPreQ0` / `stopAtQ0` with geometric overshoot tail, and `holdPMFQ0_drift_mgf_bound`.

Exports: `holdPMFQ0`, `holdPMFQ0_isDiscretePMF`, `holdPMFQ0_isNonDegenerate`,
`holdPMFQ0_hasExpTail`, `tao_lemma_7_6_p5_hold`, `stopPreQ0`, `stopAtQ0`,
`stopAtQ0_isDiscretePMF`, `stopAtQ0_overshoot_tail`, `holdPMFQ0_drift_mgf_bound`.

Scope limit: `collatz_conjecture_closed = false`, `wall3_q1_closed = false`.
Pure discrete `tsum` and `Finset.sum` arguments; zero Bochner integrals authored,
zero `sorryAx`, zero `native_decide`/`Lean.ofReduceBool`, zero `maxHeartbeats`,
and zero legacy hub imports (`ChristoffelCycles`, `NoChristoffelCycles`, `TwoSwapCycles`).
-/

namespace CollatzAnalytic

open scoped BigOperators
open Filter Topology
noncomputable section
open Classical

/-! ## 1. General-`q₀` Conditioned Pascal Convolution and `holdPMFQ0` -/

/-- Probability that a pair sum equals `3` under `pascalWQ0 q₀`: `2 (1 - q₀)^2 q₀`. -/
def p3Q0 (q₀ : ℝ) : ℝ := 2 * (1 - q₀) ^ 2 * q₀

theorem p3Q0_pos_lt_one {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1) : 0 < p3Q0 q₀ ∧ p3Q0 q₀ < 1 := by
  unfold p3Q0; refine ⟨by positivity, ?_⟩
  have h1 : (1 - q₀) ^ 2 ≤ 1 - q₀ := by nlinarith
  have h2 : q₀ * (1 - q₀) ≤ 1 / 4 := by nlinarith [sq_nonneg (q₀ - 1 / 2)]
  nlinarith

private theorem p3Q0_ge_hi {q₀ : ℝ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512) :
    p3Q0 (327 / 512) ≤ p3Q0 q₀ := by
  unfold p3Q0
  have heq : 2 * (1 - q₀) ^ 2 * q₀ - 2 * (1 - (327 / 512 : ℝ)) ^ 2 * (327 / 512) =
      2 * (327 / 512 - q₀) * (-q₀ ^ 2 + (2 - 327 / 512) * q₀ - (1 - 327 / 512) ^ 2) := by ring
  linarith [mul_nonneg (show 0 ≤ 2 * (327 / 512 - q₀) by linarith) (by nlinarith : 0 ≤ -q₀ ^ 2 + (2 - 327 / 512) * q₀ - (1 - 327 / 512) ^ 2)]

/-- Conditioned pair-sum weight `Pascal'_{q₀}` (`pascalWQ0 q₀` conditioned on `b ≠ 3`). -/
def pascalPrimeWQ0 (q₀ : ℝ) (b : ℕ) : ℝ := if b = 3 then 0 else (1 - p3Q0 q₀)⁻¹ * pascalWQ0 q₀ b

theorem pascalPrimeWQ0_nonneg {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1) (b : ℕ) : 0 ≤ pascalPrimeWQ0 q₀ b := by
  have hp := p3Q0_pos_lt_one hq0 hq1; unfold pascalPrimeWQ0; split_ifs
  · exact le_rfl
  · exact mul_nonneg (inv_nonneg.mpr (by linarith)) (pascalWQ0_nonneg hq0.le b)

theorem pascalWQ0_eq_split (q₀ : ℝ) (hq0 : 0 < q₀) (hq1 : q₀ < 1) (b : ℕ) :
    pascalWQ0 q₀ b = (1 - p3Q0 q₀) * pascalPrimeWQ0 q₀ b + (if b = 3 then p3Q0 q₀ else 0) := by
  have hne : 1 - p3Q0 q₀ ≠ 0 := sub_ne_zero.mpr (p3Q0_pos_lt_one hq0 hq1).2.ne'
  unfold pascalPrimeWQ0
  split_ifs with hb
  · subst hb; simp [p3Q0]
  · rw [add_zero, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

theorem hasSum_pascalPrimeWQ0 {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1) : HasSum (pascalPrimeWQ0 q₀) 1 := by
  have hne : 1 - p3Q0 q₀ ≠ 0 := sub_ne_zero.mpr (p3Q0_pos_lt_one hq0 hq1).2.ne'
  have hfn : pascalPrimeWQ0 q₀ = fun b => (1 - p3Q0 q₀)⁻¹ * (pascalWQ0 q₀ b - if b = 3 then p3Q0 q₀ else 0) := by
    ext b; rw [pascalWQ0_eq_split q₀ hq0 hq1 b]; field_simp [hne]; ring
  rw [hfn]; simpa [inv_mul_cancel₀ hne] using ((hasSum_pascalWQ0 hq0.le hq1).sub (hasSum_ite_eq 3 (p3Q0 q₀))).mul_left (1 - p3Q0 q₀)⁻¹

theorem hasSum_mul_pascalPrimeWQ0 {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1) :
    HasSum (fun b : ℕ => (b : ℝ) * pascalPrimeWQ0 q₀ b) ((1 - p3Q0 q₀)⁻¹ * (2 / (1 - q₀) - 3 * p3Q0 q₀)) := by
  have hne : 1 - p3Q0 q₀ ≠ 0 := sub_ne_zero.mpr (p3Q0_pos_lt_one hq0 hq1).2.ne'
  have hfn : (fun b : ℕ => (b : ℝ) * pascalPrimeWQ0 q₀ b) =
      fun b : ℕ => (1 - p3Q0 q₀)⁻¹ * ((b : ℝ) * pascalWQ0 q₀ b - if b = 3 then 3 * p3Q0 q₀ else 0) := by
    funext b; rw [pascalWQ0_eq_split q₀ hq0 hq1 b]
    by_cases hb : b = 3
    · subst hb; simp [pascalPrimeWQ0]
    · simp [hb]; field_simp [hne]
  rw [hfn]
  have h1 := (hasSum_mul_pascalWQ0 hq0.le hq1).sub (hasSum_ite_eq 3 (3 * p3Q0 q₀))
  exact h1.mul_left _

private theorem sum_range_conv_swap_q0 (f g : ℕ → ℝ) (N : ℕ) :
    ∑ L ∈ Finset.range N, ∑ a ∈ Finset.range (L + 1), f a * g (L - a) =
      ∑ a ∈ Finset.range N, f a * ∑ b ∈ Finset.range (N - a), g b := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun a => f a * ∑ b ∈ Finset.range (N + 1 - a), g b)]
    have hrest : ∑ a ∈ Finset.range N, f a * ∑ b ∈ Finset.range (N + 1 - a), g b =
        (∑ a ∈ Finset.range N, f a * ∑ b ∈ Finset.range (N - a), g b) + ∑ a ∈ Finset.range N, f a * g (N - a) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a ha => ?_
      rw [show N + 1 - a = (N - a) + 1 by have := Finset.mem_range.mp ha; omega, Finset.sum_range_succ, mul_add]
    rw [hrest, Finset.sum_range_succ (fun a => f a * g (N - a))]; simp; ring

private theorem hasSum_conv_nonneg_q0 {f g : ℕ → ℝ} {A B : ℝ}
    (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n) (hf : HasSum f A) (hg : HasSum g B) :
    HasSum (fun L : ℕ => ∑ a ∈ Finset.range (L + 1), f a * g (L - a)) (A * B) := by
  have hdiv : Tendsto (fun N : ℕ => N / 2) atTop atTop := tendsto_atTop_atTop.mpr fun M => ⟨2 * M, fun N hN => by omega⟩
  have hhalf : Tendsto (fun N : ℕ => (∑ a ∈ Finset.range (N / 2), f a) * (∑ b ∈ Finset.range (N / 2), g b)) atTop (nhds (A * B)) :=
    (hf.tendsto_sum_nat.comp hdiv).mul (hg.tendsto_sum_nat.comp hdiv)
  rw [hasSum_iff_tendsto_nat_of_nonneg fun L => Finset.sum_nonneg fun a _ => mul_nonneg (hf0 a) (hg0 _)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hhalf tendsto_const_nhds (fun N => ?_) (fun N => ?_)
  · rw [sum_range_conv_swap_q0, Finset.sum_mul]
    exact (Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by have := Finset.mem_range.mp ha; omega)) fun b _ _ => hg0 b) (hf0 a)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun a _ _ => mul_nonneg (hf0 a) (Finset.sum_nonneg fun b _ => hg0 b))
  · rw [sum_range_conv_swap_q0]
    exact (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ((hg.summable.sum_le_tsum _ fun b _ => hg0 b).trans_eq hg.tsum_eq) (hf0 a)).trans
      ((Finset.sum_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right ((hf.summable.sum_le_tsum _ fun a _ => hf0 a).trans_eq hf.tsum_eq) (hg.nonneg hg0)))

private theorem hasSum_mul_conv_nonneg_q0 {f g : ℕ → ℝ} {A B μf μg : ℝ}
    (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n) (hf : HasSum f A) (hg : HasSum g B)
    (hmf : HasSum (fun n : ℕ => (n : ℝ) * f n) μf) (hmg : HasSum (fun n : ℕ => (n : ℝ) * g n) μg) :
    HasSum (fun L : ℕ => (L : ℝ) * ∑ a ∈ Finset.range (L + 1), f a * g (L - a)) (μf * B + A * μg) := by
  have hfn : (fun L : ℕ => (L : ℝ) * ∑ a ∈ Finset.range (L + 1), f a * g (L - a)) =
      fun L => (∑ a ∈ Finset.range (L + 1), ((a : ℝ) * f a) * g (L - a)) +
        ∑ a ∈ Finset.range (L + 1), f a * (((L - a : ℕ) : ℝ) * g (L - a)) := by
    ext L; rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a ha => ?_
    have hL : (L : ℝ) = (a : ℝ) + ((L - a : ℕ) : ℝ) := by exact_mod_cast (Nat.add_sub_cancel' (Nat.le_of_lt_succ (Finset.mem_range.mp ha))).symm
    rw [hL]; ring
  rw [hfn]
  have h1 := hasSum_conv_nonneg_q0 (fun n => mul_nonneg (Nat.cast_nonneg n) (hf0 n)) hg0 hmf hg
  have h2 := hasSum_conv_nonneg_q0 hf0 (fun n => mul_nonneg (Nat.cast_nonneg n) (hg0 n)) hf hmg
  exact h1.add h2

/-- Exact `r`-fold convolution of `pascalPrimeWQ0 q₀` on `ℕ`. -/
def pascalPrimeConvQ0 (q₀ : ℝ) : ℕ → ℕ → ℝ
  | 0, L => if L = 0 then 1 else 0
  | r + 1, L => ∑ b ∈ Finset.range (L + 1), pascalPrimeWQ0 q₀ b * pascalPrimeConvQ0 q₀ r (L - b)

theorem pascalPrimeConvQ0_nonneg {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1) (r L : ℕ) :
    0 ≤ pascalPrimeConvQ0 q₀ r L := by
  induction r generalizing L with
  | zero => unfold pascalPrimeConvQ0; split_ifs <;> norm_num
  | succ r ih => exact Finset.sum_nonneg fun b _ => mul_nonneg (pascalPrimeWQ0_nonneg hq0 hq1 b) (ih _)

theorem pascalPrimeConvQ0_support {q₀ : ℝ} {r L : ℕ} (h : pascalPrimeConvQ0 q₀ r L ≠ 0) : 2 * r ≤ L := by
  induction r generalizing L with
  | zero => simp
  | succ r ih =>
    unfold pascalPrimeConvQ0 at h; obtain ⟨b, hb_mem, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hb_le : b ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hb_mem)
    have hpw := left_ne_zero_of_mul hterm
    have hb2 : 2 ≤ b := by unfold pascalPrimeWQ0 pascalWQ0 at hpw; by_contra hlt; simp [show ¬ 2 ≤ b by omega] at hpw
    have := ih (right_ne_zero_of_mul hterm); omega

theorem hasSum_pascalPrimeConvQ0 {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1) (r : ℕ) :
    HasSum (pascalPrimeConvQ0 q₀ r) 1 := by
  induction r with
  | zero => convert hasSum_ite_eq (0 : ℕ) (1 : ℝ) using 1; ext L; simp [pascalPrimeConvQ0]
  | succ r ih => simpa [mul_one, pascalPrimeConvQ0] using hasSum_conv_nonneg_q0 (pascalPrimeWQ0_nonneg hq0 hq1) (pascalPrimeConvQ0_nonneg hq0 hq1 r) (hasSum_pascalPrimeWQ0 hq0 hq1) ih

theorem hasSum_mul_pascalPrimeConvQ0 {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1) (r : ℕ) :
    HasSum (fun L : ℕ => (L : ℝ) * pascalPrimeConvQ0 q₀ r L)
      ((r : ℝ) * ((1 - p3Q0 q₀)⁻¹ * (2 / (1 - q₀) - 3 * p3Q0 q₀))) := by
  induction r with
  | zero =>
    rw [show (fun L : ℕ => (L : ℝ) * pascalPrimeConvQ0 q₀ 0 L) = fun _ => 0 by ext L; by_cases hL : L = 0 <;> simp [pascalPrimeConvQ0, hL]]
    simp [hasSum_zero]
  | succ r ih =>
    have h := hasSum_mul_conv_nonneg_q0 (pascalPrimeWQ0_nonneg hq0 hq1) (pascalPrimeConvQ0_nonneg hq0 hq1 r)
      (hasSum_pascalPrimeWQ0 hq0 hq1) (hasSum_pascalPrimeConvQ0 hq0 hq1 r) (hasSum_mul_pascalPrimeWQ0 hq0 hq1) ih
    rw [show ((r + 1 : ℕ) : ℝ) * ((1 - p3Q0 q₀)⁻¹ * (2 / (1 - q₀) - 3 * p3Q0 q₀)) =
      ((1 - p3Q0 q₀)⁻¹ * (2 / (1 - q₀) - 3 * p3Q0 q₀)) * 1 + 1 * ((r : ℝ) * ((1 - p3Q0 q₀)⁻¹ * (2 / (1 - q₀) - 3 * p3Q0 q₀))) by push_cast; ring]
    exact h

/-- General-`q₀` 2D holding-time PMF `Hold_{q₀} = (j, b_{[1,j]})` on `ℤ²`. -/
def holdPMFQ0 (q₀ : ℝ) (v : Fin 2 → ℤ) : ℝ :=
  if 1 ≤ v 0 ∧ 3 ≤ v 1 then p3Q0 q₀ * (1 - p3Q0 q₀) ^ (v 0 - 1).toNat * pascalPrimeConvQ0 q₀ (v 0 - 1).toNat (v 1 - 3).toNat else 0

theorem holdPMFQ0_nonneg {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1) (v : Fin 2 → ℤ) : 0 ≤ holdPMFQ0 q₀ v := by
  have hp := p3Q0_pos_lt_one hq0 hq1; unfold holdPMFQ0; split_ifs
  · exact mul_nonneg (mul_nonneg hp.1.le (pow_nonneg (by linarith) _)) (pascalPrimeConvQ0_nonneg hq0 hq1 _ _)
  · exact le_rfl

theorem holdPMFQ0_support {q₀ : ℝ} {v : Fin 2 → ℤ} (h : holdPMFQ0 q₀ v ≠ 0) : 1 ≤ v 0 ∧ 3 ≤ v 1 ∧ 2 * v 0 + 1 ≤ v 1 := by
  unfold holdPMFQ0 at h; split_ifs at h with hv
  · have := pascalPrimeConvQ0_support (right_ne_zero_of_mul h); exact ⟨hv.1, hv.2, by omega⟩
  · contradiction

private theorem hasSum_hold_fibers_q0 {S : ℝ} (w : ℕ → ℝ) (hw0 : ∀ r, 0 ≤ w r) (f : ℕ → ℕ → ℝ)
    (hf0 : ∀ r L, 0 ≤ f r L) {M : ℕ → ℝ} (hf : ∀ r, HasSum (f r) (M r)) (hm : HasSum (fun r => w r * M r) S) :
    HasSum (fun p : ℕ × ℕ => w p.1 * f p.1 p.2) S := by
  have hrow : ∀ r, HasSum (fun L => w r * f r L) (w r * M r) := fun r => (hf r).mul_left (w r)
  have hprod : Summable (fun p : ℕ × ℕ => w p.1 * f p.1 p.2) :=
    (summable_prod_of_nonneg fun p => mul_nonneg (hw0 p.1) (hf0 p.1 p.2)).mpr
      ⟨fun r => (hrow r).summable, by simpa [fun r => (hrow r).tsum_eq] using hm.summable⟩
  exact hprod.hasSum_iff.mpr ((hprod.tsum_prod' fun r => (hrow r).summable).trans (by simp_rw [fun r => (hrow r).tsum_eq]; exact hm.tsum_eq))

theorem holdPMFQ0_isDiscretePMF {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1) : IsDiscretePMF 2 (holdPMFQ0 q₀) := by
  have hp := p3Q0_pos_lt_one hq0 hq1; refine ⟨holdPMFQ0_nonneg hq0 hq1, ?_⟩
  rw [tsum_hold_subtype fun v hv => by unfold holdPMFQ0; simp [hv]]
  have hgeom : HasSum (fun r : ℕ => p3Q0 q₀ * (1 - p3Q0 q₀) ^ r * 1) 1 := by
    convert (hasSum_geometric_of_lt_one (by linarith : 0 ≤ 1 - p3Q0 q₀) (by linarith : 1 - p3Q0 q₀ < 1)).mul_left (p3Q0 q₀) using 1
    · ext r; ring
    · field_simp [hp.1.ne']; ring
  exact (tsum_congr fun p => by unfold holdPMFQ0; simp).trans (hasSum_hold_fibers_q0 (fun r => p3Q0 q₀ * (1 - p3Q0 q₀) ^ r)
    (fun r => mul_nonneg hp.1.le (pow_nonneg (by linarith) r)) (pascalPrimeConvQ0 q₀) (pascalPrimeConvQ0_nonneg hq0 hq1) (hasSum_pascalPrimeConvQ0 hq0 hq1) hgeom).tsum_eq

private theorem hasSum_geom_p3_coe_mul {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasSum (fun r : ℕ => p * (1 - p) ^ r * (r : ℝ)) ((1 - p) / p) := by
  convert ((hasSum_coe_add_one_mul_pow (by linarith : 0 ≤ 1 - p) (by linarith : 1 - p < 1)).mul_left p).sub
    ((hasSum_geometric_of_lt_one (by linarith : 0 ≤ 1 - p) (by linarith : 1 - p < 1)).mul_left p) using 1
  · ext r; push_cast; ring
  · field_simp [hp0.ne']; ring

theorem holdPMFQ0_mean_zero {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1) : pmfMean (holdPMFQ0 q₀) 0 = 1 / p3Q0 q₀ := by
  have hp := p3Q0_pos_lt_one hq0 hq1; unfold pmfMean; rw [tsum_hold_subtype fun v hv => by unfold holdPMFQ0; simp [hv]]
  have hm : HasSum (fun r : ℕ => p3Q0 q₀ * (1 - p3Q0 q₀) ^ r * ((r : ℝ) + 1)) (1 / p3Q0 q₀) := by
    convert (hasSum_geom_p3_coe_mul hp.1 hp.2).add ((hasSum_geometric_of_lt_one (by linarith : 0 ≤ 1 - p3Q0 q₀) (by linarith : 1 - p3Q0 q₀ < 1)).mul_left (p3Q0 q₀)) using 1
    · ext r; ring
    · field_simp [hp.1.ne']; ring
  exact (tsum_congr fun p => by unfold holdPMFQ0; simp; ring).trans (hasSum_hold_fibers_q0 (fun r => p3Q0 q₀ * (1 - p3Q0 q₀) ^ r)
    (fun r => mul_nonneg hp.1.le (pow_nonneg (by linarith) r)) (fun r L => ((r : ℝ) + 1) * pascalPrimeConvQ0 q₀ r L)
    (fun r L => mul_nonneg (by positivity) (pascalPrimeConvQ0_nonneg hq0 hq1 r L))
    (fun r => by simpa [mul_one] using (hasSum_pascalPrimeConvQ0 hq0 hq1 r).mul_left ((r : ℝ) + 1)) hm).tsum_eq

theorem holdPMFQ0_mean_one {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1) : pmfMean (holdPMFQ0 q₀) 1 = 2 / ((1 - q₀) * p3Q0 q₀) := by
  have hp := p3Q0_pos_lt_one hq0 hq1
  set μ' : ℝ := (1 - p3Q0 q₀)⁻¹ * (2 / (1 - q₀) - 3 * p3Q0 q₀)
  unfold pmfMean; rw [tsum_hold_subtype fun v hv => by unfold holdPMFQ0; simp [hv]]
  have hm : HasSum (fun r : ℕ => p3Q0 q₀ * (1 - p3Q0 q₀) ^ r * ((r : ℝ) * μ' + 3)) (2 / ((1 - q₀) * p3Q0 q₀)) := by
    convert ((hasSum_geom_p3_coe_mul hp.1 hp.2).mul_left μ').add ((hasSum_geometric_of_lt_one (by linarith : 0 ≤ 1 - p3Q0 q₀) (by linarith : 1 - p3Q0 q₀ < 1)).mul_left (3 * p3Q0 q₀)) using 1
    · ext r; ring
    · dsimp [μ']; field_simp [hp.1.ne', sub_ne_zero.mpr hp.2.ne', sub_ne_zero.mpr hq1.ne']; ring
  exact (tsum_congr fun p => by unfold holdPMFQ0; simp; ring).trans (hasSum_hold_fibers_q0 (fun r => p3Q0 q₀ * (1 - p3Q0 q₀) ^ r)
    (fun r => mul_nonneg hp.1.le (pow_nonneg (by linarith) r)) (fun r L => ((L : ℝ) + 3) * pascalPrimeConvQ0 q₀ r L)
    (fun r L => mul_nonneg (by positivity) (pascalPrimeConvQ0_nonneg hq0 hq1 r L))
    (fun r => by
      convert (hasSum_mul_pascalPrimeConvQ0 hq0 hq1 r).add ((hasSum_pascalPrimeConvQ0 hq0 hq1 r).mul_left 3) using 1
      · ext L; ring
      · dsimp [μ']; ring) hm).tsum_eq

theorem holdPMFQ0_isNonDegenerate {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1) : IsNonDegenerate (holdPMFQ0 q₀) := by
  have hp := p3Q0_pos_lt_one hq0 hq1
  have h1p : 0 < 1 - p3Q0 q₀ := by linarith
  have h1q : 0 < 1 - q₀ := by linarith
  have hpw_pos : ∀ b : ℕ, 2 ≤ b → b ≠ 3 → 0 < pascalPrimeWQ0 q₀ b := fun b hb2 hb3 => by
    unfold pascalPrimeWQ0 pascalWQ0; rw [ite_eq_right hb3, ite_eq_left hb2]
    have : 0 < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - 1)
    positivity
  have hconv1 : ∀ L : ℕ, pascalPrimeConvQ0 q₀ 1 L = pascalPrimeWQ0 q₀ L := fun L => by
    unfold pascalPrimeConvQ0
    rw [Finset.sum_eq_single L]
    · simp [pascalPrimeConvQ0]
    · intro b hb hne
      simp [pascalPrimeConvQ0, show L - b ≠ 0 by have := Finset.mem_range.mp hb; omega]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self L)) h
  have hp0 : holdPMFQ0 q₀ ![1, 3] ≠ 0 := by unfold holdPMFQ0; norm_num [pascalPrimeConvQ0]; exact hp.1.ne'
  have hp1 : holdPMFQ0 q₀ ![2, 5] ≠ 0 := by change p3Q0 q₀ * (1 - p3Q0 q₀) ^ 1 * pascalPrimeConvQ0 q₀ 1 2 ≠ 0; rw [pow_one, hconv1]; exact (mul_pos (mul_pos hp.1 h1p) (hpw_pos 2 (by decide) (by decide))).ne'
  have hp2 : holdPMFQ0 q₀ ![2, 7] ≠ 0 := by change p3Q0 q₀ * (1 - p3Q0 q₀) ^ 1 * pascalPrimeConvQ0 q₀ 1 4 ≠ 0; rw [pow_one, hconv1]; exact (mul_pos (mul_pos hp.1 h1p) (hpw_pos 4 (by decide) (by decide))).ne'
  have hp3 : holdPMFQ0 q₀ ![2, 8] ≠ 0 := by change p3Q0 q₀ * (1 - p3Q0 q₀) ^ 1 * pascalPrimeConvQ0 q₀ 1 5 ≠ 0; rw [pow_one, hconv1]; exact (mul_pos (mul_pos hp.1 h1p) (hpw_pos 5 (by decide) (by decide))).ne'
  rintro ⟨H, a, hne_top, hmem⟩
  have he1 : ![0, 1] ∈ H := by convert H.sub_mem (hmem _ hp3) (hmem _ hp2) using 1; ext i; fin_cases i <;> simp
  have he0 : ![1, 0] ∈ H := by convert H.sub_mem (H.sub_mem (hmem _ hp1) (hmem _ hp0)) (H.zsmul_mem he1 2) using 1; ext i; fin_cases i <;> simp
  exact hne_top (eq_top_iff.mpr fun x _ => by
    rw [show x = x 0 • ![(1 : ℤ), 0] + x 1 • ![(0 : ℤ), 1] by ext i; fin_cases i <;> simp]
    exact H.add_mem (H.zsmul_mem he0 (x 0)) (H.zsmul_mem he1 (x 1)))

/-! ## 2. Uniform Exponential Tail and `tao_lemma_7_6_p5_hold` -/

private theorem holdPMFQ0_prime_exp_le {q₀ : ℝ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512) :
    ∃ M : ℝ, 0 ≤ M ∧ (1 - p3Q0 q₀) * M ≤ 9 / 10 ∧
      ∀ r L : ℕ, pascalPrimeConvQ0 q₀ r L * (101 / 100 : ℝ) ^ L ≤ M ^ r := by
  have hq0 : 0 < q₀ := by linarith
  have hq1 : q₀ < 1 := by linarith
  have h1p_pos : 0 < 1 - p3Q0 q₀ := by linarith [(p3Q0_pos_lt_one hq0 hq1).2]
  set ρ : ℝ := 101 / 100
  have hfn : (fun b : ℕ => pascalPrimeWQ0 q₀ b * ρ ^ b) =
      fun b => (1 - p3Q0 q₀)⁻¹ * (pascalWQ0 q₀ b * ρ ^ b - if b = 3 then p3Q0 q₀ * ρ ^ 3 else 0) := by
    ext b; rw [pascalWQ0_eq_split q₀ hq0 hq1 b]
    by_cases hb : b = 3
    · subst hb; simp [pascalPrimeWQ0]
    · simp [hb]; field_simp [h1p_pos.ne']
  set M : ℝ := (1 - p3Q0 q₀)⁻¹ * (((1 - q₀) * ρ / (1 - q₀ * ρ)) ^ 2 - p3Q0 q₀ * ρ ^ 3)
  have hM_sum : HasSum (fun b : ℕ => pascalPrimeWQ0 q₀ b * ρ ^ b) M := by
    rw [hfn]; exact ((pascalWQ0_mgf_eq hq0.le (by dsimp [ρ]; norm_num : 0 < ρ) (by dsimp [ρ]; linarith)).sub (hasSum_ite_eq 3 (p3Q0 q₀ * ρ ^ 3))).mul_left (1 - p3Q0 q₀)⁻¹
  have hM_nn : 0 ≤ M := hM_sum.nonneg fun b => mul_nonneg (pascalPrimeWQ0_nonneg hq0 hq1 b) (by dsimp [ρ]; positivity)
  have hM_bd : (1 - p3Q0 q₀) * M ≤ 9 / 10 := by
    rw [show (1 - p3Q0 q₀) * M = ((1 - q₀) * ρ / (1 - q₀ * ρ)) ^ 2 - p3Q0 q₀ * ρ ^ 3 by dsimp [M]; field_simp [h1p_pos.ne']]
    have hfrac : (1 - q₀) * ρ / (1 - q₀ * ρ) ≤ (1 - (327 / 512 : ℝ)) * ρ / (1 - (327 / 512 : ℝ) * ρ) := by
      rw [div_le_div_iff₀ (by dsimp [ρ]; linarith) (by dsimp [ρ]; norm_num)]; dsimp [ρ]; nlinarith
    have hsq := pow_le_pow_left₀ (div_nonneg (by dsimp [ρ]; nlinarith) (by dsimp [ρ]; linarith)) hfrac 2
    have hnum : ((1 - (327 / 512 : ℝ)) * ρ / (1 - (327 / 512 : ℝ) * ρ)) ^ 2 - p3Q0 (327 / 512) * ρ ^ 3 ≤ 9 / 10 := by dsimp [ρ, p3Q0]; norm_num
    nlinarith [p3Q0_ge_hi hlo hhi, pow_nonneg (by dsimp [ρ]; norm_num : 0 ≤ ρ) 3]
  refine ⟨M, hM_nn, hM_bd, fun r => ?_⟩
  induction r with
  | zero => intro L; unfold pascalPrimeConvQ0; split_ifs with hL <;> simp [hL]
  | succ r ih =>
    intro L; unfold pascalPrimeConvQ0; rw [Finset.sum_mul]
    have ht : ∀ b ∈ Finset.range (L + 1),
        pascalPrimeWQ0 q₀ b * pascalPrimeConvQ0 q₀ r (L - b) * ρ ^ L ≤
          (pascalPrimeWQ0 q₀ b * ρ ^ b) * M ^ r := fun b hb => by
      have hb_le : b ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
      rw [show ρ ^ L = ρ ^ b * ρ ^ (L - b) by rw [← pow_add, Nat.add_sub_of_le hb_le],
        show pascalPrimeWQ0 q₀ b * pascalPrimeConvQ0 q₀ r (L - b) * (ρ ^ b * ρ ^ (L - b)) =
          (pascalPrimeWQ0 q₀ b * ρ ^ b) * (pascalPrimeConvQ0 q₀ r (L - b) * ρ ^ (L - b)) by ring]
      exact mul_le_mul_of_nonneg_left (ih (L - b)) (mul_nonneg (pascalPrimeWQ0_nonneg hq0 hq1 b) (by dsimp [ρ]; positivity))
    refine (Finset.sum_le_sum ht).trans ?_
    rw [← Finset.sum_mul]
    simpa [pow_succ'] using mul_le_mul_of_nonneg_right ((hM_sum.summable.sum_le_tsum _ fun b _ =>
      mul_nonneg (pascalPrimeWQ0_nonneg hq0 hq1 b) (by dsimp [ρ]; positivity)).trans_eq hM_sum.tsum_eq) (pow_nonneg hM_nn r)

/-- Uniform exponential tail for `holdPMFQ0 q₀` across `q₀ ∈ [163/256, 327/512]`. -/
theorem holdPMFQ0_hasExpTail {q₀ : ℝ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512) :
    HasExpTail (holdPMFQ0 q₀) (Real.log (101 / 100) / 2) ((101 / 100 : ℝ) ^ 3) := by
  have hq0 : 0 < q₀ := by linarith
  have hq1 : q₀ < 1 := by linarith
  have hp := p3Q0_pos_lt_one hq0 hq1
  set c₀ : ℝ := Real.log (101 / 100) / 2
  set C₀ : ℝ := (101 / 100 : ℝ) ^ 3
  have hc₀_pos : 0 < c₀ := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨hc₀_pos, hC₀_pos, fun v => ?_⟩
  by_cases hv : holdPMFQ0 q₀ v = 0
  · rw [hv]; exact mul_nonneg hC₀_pos.le (Real.exp_pos _).le
  · obtain ⟨hv0, hv1, _⟩ := holdPMFQ0_support hv
    obtain ⟨M, hM_nn, hM_bd, hconv_bd⟩ := holdPMFQ0_prime_exp_le hlo hhi
    set r : ℕ := (v 0 - 1).toNat
    set S : ℕ := (v 1 - 3).toNat
    have hnorm_le : intVecL2Norm v ≤ 2 * (v 1 : ℝ) := by
      have hv_le : (v 0 : ℝ) ≤ (v 1 : ℝ) := by exact_mod_cast (by omega : v 0 ≤ v 1)
      have hv0_nn : (0 : ℝ) ≤ (v 0 : ℝ) := by exact_mod_cast (by omega : 0 ≤ v 0)
      have hv1_nn : (0 : ℝ) ≤ (v 1 : ℝ) := by exact_mod_cast (by omega : 0 ≤ v 1)
      unfold intVecL2Norm vecL2Norm; rw [Fin.sum_univ_two]
      exact (Real.sqrt_le_sqrt (by nlinarith : (v 0 : ℝ) ^ 2 + (v 1 : ℝ) ^ 2 ≤ (2 * (v 1 : ℝ)) ^ 2)).trans_eq (Real.sqrt_sq (by linarith))
    have hexp_ge : ((101 / 100 : ℝ) ^ (S + 3))⁻¹ ≤ Real.exp (-c₀ * intVecL2Norm v) := by
      have hv1_eq : (v 1 : ℝ) = ((S + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : v 1 = (S : ℤ) + 3)
      refine le_trans ?_ (Real.exp_le_exp.mpr (by rw [← hv1_eq]; nlinarith [hc₀_pos] : -(2 * c₀ * ((S + 3 : ℕ) : ℝ)) ≤ -c₀ * intVecL2Norm v))
      rw [show -(2 * c₀ * ((S + 3 : ℕ) : ℝ)) = -(((S + 3 : ℕ) : ℝ) * Real.log (101 / 100)) by dsimp [c₀]; ring, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hpow_r : ((1 - p3Q0 q₀) * M) ^ r ≤ 1 := pow_le_one₀ (mul_nonneg (by linarith) hM_nn) (hM_bd.trans (by norm_num))
    rw [show holdPMFQ0 q₀ v = p3Q0 q₀ * (1 - p3Q0 q₀) ^ r * pascalPrimeConvQ0 q₀ r S by unfold holdPMFQ0; simp [hv0, hv1, r, S]]
    calc p3Q0 q₀ * (1 - p3Q0 q₀) ^ r * pascalPrimeConvQ0 q₀ r S
        ≤ p3Q0 q₀ * (1 - p3Q0 q₀) ^ r * (M ^ r * ((101 / 100 : ℝ) ^ S)⁻¹) :=
          mul_le_mul_of_nonneg_left ((le_mul_inv_iff₀ (by positivity : (0 : ℝ) < (101 / 100 : ℝ) ^ S)).mpr (by simpa [mul_comm] using hconv_bd r S)) (mul_nonneg hp.1.le (pow_nonneg (by linarith) r))
      _ = p3Q0 q₀ * ((1 - p3Q0 q₀) * M) ^ r * ((101 / 100 : ℝ) ^ S)⁻¹ := by rw [mul_pow]; ring
      _ ≤ 1 * 1 * ((101 / 100 : ℝ) ^ S)⁻¹ := mul_le_mul_of_nonneg_right (mul_le_mul hp.2.le hpow_r (pow_nonneg (mul_nonneg (by linarith) hM_nn) r) zero_le_one) (by positivity)
      _ = C₀ * ((101 / 100 : ℝ) ^ (S + 3))⁻¹ := by dsimp [C₀]; rw [pow_add]; field_simp
      _ ≤ C₀ * Real.exp (-c₀ * intVecL2Norm v) := mul_le_mul_of_nonneg_left hexp_ge hC₀_pos.le

/-- **Tao (2022), Lemma 7.6 for `p = 5` (`holdPMFQ0`):** pointwise and tail Chernoff bounds. -/
theorem tao_lemma_7_6_p5_hold {q₀ : ℝ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ (m : ℕ) (L : Fin 2 → ℤ),
        pmfConv (holdPMFQ0 q₀) m L ≤ C * (max m 1 : ℝ) ^ (-(1 : ℝ)) *
          taoG m (c * vecL2Norm (fun i => (L i : ℝ) - (m : ℝ) * (if i = 0 then 1 / p3Q0 q₀ else 2 / ((1 - q₀) * p3Q0 q₀))))) ∧
      (∀ (m : ℕ) (lam : ℝ), 0 ≤ lam →
        (∑' L : Fin 2 → ℤ, if lam ≤ vecL2Norm (fun i => (L i : ℝ) - (m : ℝ) * (if i = 0 then 1 / p3Q0 q₀ else 2 / ((1 - q₀) * p3Q0 q₀)))
          then pmfConv (holdPMFQ0 q₀) m L else 0) ≤ C * taoG m (c * lam)) := by
  have hq0 : 0 < q₀ := by linarith
  have hq1 : q₀ < 1 := by linarith
  have hpmf := holdPMFQ0_isDiscretePMF hq0 hq1
  have htail := holdPMFQ0_hasExpTail hlo hhi
  have hnd := holdPMFQ0_isNonDegenerate hq0 hq1
  obtain ⟨c₁, C₁, hc₁, hC₁, hpt⟩ := tao_lemma_2_2_pointwise (d := 2) (by decide) hpmf htail hnd
  obtain ⟨c₂, C₂, hc₂, hC₂, htl⟩ := tao_lemma_2_2_tail (d := 2) (by decide) hpmf htail
  have hmean : ∀ i : Fin 2, pmfMean (holdPMFQ0 q₀) i = if i = 0 then 1 / p3Q0 q₀ else 2 / ((1 - q₀) * p3Q0 q₀) :=
    fun i => by fin_cases i <;> [exact holdPMFQ0_mean_zero hq0 hq1; exact holdPMFQ0_mean_one hq0 hq1]
  refine ⟨min c₁ c₂, max C₁ C₂, lt_min hc₁ hc₂, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_, ?_⟩
  · intro m L
    set Δ : ℝ := vecL2Norm (fun i => (L i : ℝ) - (m : ℝ) * (if i = 0 then 1 / p3Q0 q₀ else 2 / ((1 - q₀) * p3Q0 q₀)))
    have hm' : pmfConv (holdPMFQ0 q₀) m L ≤ C₁ * (max m 1 : ℝ) ^ (-(1 : ℝ)) * taoG m (c₁ * Δ) := by
      simpa [Δ, hmean, show -(2 : ℝ) / 2 = -1 by norm_num] using hpt m L
    exact hm'.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (taoG_mono_abs (by rw [abs_of_nonneg (mul_nonneg (lt_min hc₁ hc₂).le (vecL2Norm_nonneg _)), abs_of_nonneg (mul_nonneg hc₁.le (vecL2Norm_nonneg _))]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) (vecL2Norm_nonneg _)))
      (taoG_nonneg _ _) (by positivity))
  · intro m lam hlam
    have hm : (∑' L : Fin 2 → ℤ, if lam ≤ vecL2Norm (fun i => (L i : ℝ) - (m : ℝ) * (if i = 0 then 1 / p3Q0 q₀ else 2 / ((1 - q₀) * p3Q0 q₀)))
        then pmfConv (holdPMFQ0 q₀) m L else 0) ≤ C₂ * taoG m (c₂ * lam) := by simpa [hmean] using htl m lam hlam
    exact hm.trans (mul_le_mul (le_max_right _ _)
      (taoG_mono_abs (by rw [abs_of_nonneg (mul_nonneg (lt_min hc₁ hc₂).le hlam), abs_of_nonneg (mul_nonneg hc₂.le hlam)]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) hlam))
      (taoG_nonneg _ _) (le_trans hC₂.le (le_max_right _ _)))

/-! ## 3. Renewal Stopping Process (`stopPreQ0`, `stopAtQ0`) and Overshoot Tail -/

/-- Exact pre-stopping walk weight after `m` `holdPMFQ0` steps without reaching height `R`. -/
def stopPreQ0 (q₀ : ℝ) : ℕ → ℕ → (Fin 2 → ℤ) → ℝ
  | 0, R, v => if 1 ≤ R ∧ v = 0 then 1 else 0
  | m + 1, R, v => if v 0 < (R : ℤ) then ∑' u : Fin 2 → ℤ, (if 1 ≤ u 0 then stopPreQ0 q₀ m R (v - u) * holdPMFQ0 q₀ u else 0) else 0

theorem stopPreQ0_nonneg {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1) (m R : ℕ) (v : Fin 2 → ℤ) : 0 ≤ stopPreQ0 q₀ m R v := by
  induction m generalizing v with
  | zero => unfold stopPreQ0; split_ifs <;> norm_num
  | succ m ih =>
    unfold stopPreQ0; split_ifs
    · exact tsum_nonneg fun u => by
        split_ifs
        · exact mul_nonneg (ih _) (holdPMFQ0_nonneg hq0 hq1 u)
        · exact le_rfl
    · exact le_rfl

theorem stopPreQ0_support {q₀ : ℝ} {m R : ℕ} {v : Fin 2 → ℤ} (h : stopPreQ0 q₀ m R v ≠ 0) :
    (m : ℤ) ≤ v 0 ∧ v 0 < (R : ℤ) ∧ 1 ≤ R := by
  induction m generalizing v with
  | zero =>
    unfold stopPreQ0 at h; split_ifs at h with hr
    · rw [hr.2]; simp; omega
    · contradiction
  | succ m ih =>
    unfold stopPreQ0 at h; split_ifs at h with hvR
    · by_contra hnot; refine h ((tsum_congr fun u => ?_).trans tsum_zero)
      split_ifs with hu1
      · by_cases hs : stopPreQ0 q₀ m R (v - u) = 0
        · simp [hs]
        · obtain ⟨hm_le, _, hR1⟩ := ih hs; exact absurd ⟨by push_cast; simp at hm_le; omega, hvR, hR1⟩ hnot
      · rfl
    · contradiction

theorem stopPreQ0_eq_zero_of_le (q₀ : ℝ) {m R : ℕ} (hRm : R ≤ m) (v : Fin 2 → ℤ) : stopPreQ0 q₀ m R v = 0 := by
  by_contra h; obtain ⟨hm_le, hvR, _⟩ := stopPreQ0_support h; omega

theorem stopPreQ0_le_pmfConv {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1) (m R : ℕ) (v : Fin 2 → ℤ) :
    stopPreQ0 q₀ m R v ≤ pmfConv (holdPMFQ0 q₀) m v := by
  have hpmf := holdPMFQ0_isDiscretePMF hq0 hq1
  induction m generalizing v with
  | zero => by_cases h1 : 1 ≤ R <;> by_cases hv : v = 0 <;> simp [stopPreQ0, pmfConv, h1, hv]
  | succ m ih =>
    unfold stopPreQ0 pmfConv; split_ifs with hvR
    · have hsc : Summable (fun u : Fin 2 → ℤ => holdPMFQ0 q₀ u * pmfConv (holdPMFQ0 q₀) m (v - u)) :=
        Summable.of_nonneg_of_le
          (fun u => mul_nonneg (holdPMFQ0_nonneg hq0 hq1 u) (pmfConv_nonneg (holdPMFQ0_nonneg hq0 hq1) m (v - u)))
          (fun u => mul_le_of_le_one_right (holdPMFQ0_nonneg hq0 hq1 u) (pmfConv_le_one hpmf m (v - u))) hpmf.summable
      have htl : ∀ u : Fin 2 → ℤ, (if 1 ≤ u 0 then stopPreQ0 q₀ m R (v - u) * holdPMFQ0 q₀ u else 0) ≤
          holdPMFQ0 q₀ u * pmfConv (holdPMFQ0 q₀) m (v - u) := fun u => by
        split_ifs
        · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (ih (v - u)) (holdPMFQ0_nonneg hq0 hq1 u)
        · exact mul_nonneg (holdPMFQ0_nonneg hq0 hq1 u) (pmfConv_nonneg (holdPMFQ0_nonneg hq0 hq1) m (v - u))
      have hsp := Summable.of_nonneg_of_le
        (fun u => by split_ifs; exact mul_nonneg (stopPreQ0_nonneg hq0 hq1 m R (v - u)) (holdPMFQ0_nonneg hq0 hq1 u); exact le_rfl)
        htl hsc
      exact hsp.tsum_le_tsum htl hsc
    · exact tsum_nonneg fun u => mul_nonneg (holdPMFQ0_nonneg hq0 hq1 u) (pmfConv_nonneg (holdPMFQ0_nonneg hq0 hq1) m (v - u))

theorem stopPreQ0_summable {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1) (m R : ℕ) : Summable (stopPreQ0 q₀ m R) :=
  Summable.of_nonneg_of_le (stopPreQ0_nonneg hq0 hq1 m R) (stopPreQ0_le_pmfConv hq0 hq1 m R)
    (pmfConv_isDiscretePMF (holdPMFQ0_isDiscretePMF hq0 hq1) m).summable

/-- Stopped `holdPMFQ0` process `Stop_{q₀, r}` crossing vertical threshold `r` (`v 0 ≥ r`). -/
def stopAtQ0 (q₀ : ℝ) : ℕ → (Fin 2 → ℤ) → ℝ
  | 0, v => if v = 0 then 1 else 0
  | r + 1, v => if (r + 1 : ℤ) ≤ v 0 then ∑ m ∈ Finset.range (r + 1), ∑' w : Fin 2 → ℤ, stopPreQ0 q₀ m (r + 1) w * holdPMFQ0 q₀ (v - w) else 0

theorem stopAtQ0_nonneg {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1) (r : ℕ) (v : Fin 2 → ℤ) : 0 ≤ stopAtQ0 q₀ r v := by
  cases r with
  | zero => simp only [stopAtQ0]; split_ifs <;> norm_num
  | succ r => simp only [stopAtQ0]; split_ifs <;> [exact Finset.sum_nonneg fun m _ => tsum_nonneg fun w => mul_nonneg (stopPreQ0_nonneg hq0 hq1 _ _ _) (holdPMFQ0_nonneg hq0 hq1 _); exact le_rfl]

private theorem summable_prod_mul {a b : (Fin 2 → ℤ) → ℝ} (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (ha : Summable a) (hb : Summable b) : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) => a p.1 * b p.2) :=
  (summable_prod_of_nonneg fun p => mul_nonneg (ha0 p.1) (hb0 p.2)).mpr
    ⟨fun _ => hb.mul_left (a _), (ha.mul_right (∑' u, b u)).congr fun _ => (tsum_mul_left).symm⟩

private theorem summable_stopPre_hold_exit {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1) (m R : ℕ) :
    Summable (fun v : Fin 2 → ℤ => if (R : ℤ) ≤ v 0 then ∑' w, stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w) else 0) := by
  have ha0 := stopPreQ0_nonneg hq0 hq1 m R
  have hb0 := holdPMFQ0_nonneg hq0 hq1
  have hprod := (summable_prod_mul ha0 hb0 (stopPreQ0_summable hq0 hq1 m R) (holdPMFQ0_isDiscretePMF hq0 hq1).summable).congr fun p => (mul_one _).symm
  have hsw := summable_conv_swap3 (stopPreQ0 q₀ m R) (holdPMFQ0 q₀) (fun _ => (1 : ℝ)) hprod
  have hsrhs : Summable (fun v : Fin 2 → ℤ => ∑' w : Fin 2 → ℤ, stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w)) :=
    (((summable_prod_of_nonneg fun q => mul_nonneg zero_le_one (mul_nonneg (ha0 q.2) (hb0 _))).mp hsw).2).congr
      fun v => by simp [one_mul]
  refine Summable.of_nonneg_of_le ?_ ?_ hsrhs
  · intro v; split_ifs
    · exact tsum_nonneg fun _ => mul_nonneg (ha0 _) (hb0 _)
    · exact le_rfl
  · intro v; split_ifs
    · exact le_rfl
    · exact tsum_nonneg fun _ => mul_nonneg (ha0 _) (hb0 _)

private theorem tsum_conv_swap_weight_q0 (a b wfn : (Fin 2 → ℤ) → ℝ)
    (ha0 : ∀ w, 0 ≤ a w) (hb0 : ∀ u, 0 ≤ b u) (hw0 : ∀ v, 0 ≤ wfn v)
    (hprod : Summable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) => a p.1 * b p.2 * wfn (p.1 + p.2))) :
    (∑' v : Fin 2 → ℤ, wfn v * ∑' w : Fin 2 → ℤ, a w * b (v - w)) =
      ∑' w : Fin 2 → ℤ, a w * ∑' u : Fin 2 → ℤ, b u * wfn (w + u) := by
  have hsw := summable_conv_swap3 a b wfn hprod
  have hrow_v := ((summable_prod_of_nonneg fun q => mul_nonneg (hw0 q.1) (mul_nonneg (ha0 q.2) (hb0 _))).mp hsw).1
  have hprod' := hprod.congr fun p => mul_assoc _ _ _
  have hrow_w := ((summable_prod_of_nonneg fun p => mul_nonneg (ha0 p.1) (mul_nonneg (hb0 p.2) (hw0 _))).mp hprod').1
  calc (∑' v, wfn v * ∑' w, a w * b (v - w))
      = ∑' q : (Fin 2 → ℤ) × (Fin 2 → ℤ), wfn q.1 * (a q.2 * b (q.1 - q.2)) := by simp_rw [← tsum_mul_left]; exact (hsw.tsum_prod' hrow_v).symm
    _ = ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ), a p.1 * b p.2 * wfn (p.1 + p.2) := tsum_conv_swap3 a b wfn
    _ = ∑' w, a w * ∑' u, b u * wfn (w + u) := by simp_rw [← tsum_mul_left]; exact (tsum_congr fun p => mul_assoc _ _ _).trans (hprod'.tsum_prod' hrow_w)

theorem stopAtQ0_isDiscretePMF {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1) (r : ℕ) : IsDiscretePMF 2 (stopAtQ0 q₀ r) := by
  have hpmf := holdPMFQ0_isDiscretePMF hq0 hq1; refine ⟨stopAtQ0_nonneg hq0 hq1 r, ?_⟩
  cases r with
  | zero => exact (tsum_congr fun v => by simp [stopAtQ0]).trans (hasSum_ite_eq (0 : Fin 2 → ℤ) (1 : ℝ)).tsum_eq
  | succ r =>
    set R : ℕ := r + 1
    let exitT : ℕ → (Fin 2 → ℤ) → ℝ := fun m v => if (R : ℤ) ≤ v 0 then ∑' w, stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w) else 0
    have hsplit : ∀ m v, stopPreQ0 q₀ (m + 1) R v + exitT m v = ∑' w, stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w) := fun m v => by
      have honly : (∑' u, stopPreQ0 q₀ m R (v - u) * holdPMFQ0 q₀ u) = ∑' u, if 1 ≤ u 0 then stopPreQ0 q₀ m R (v - u) * holdPMFQ0 q₀ u else 0 :=
        tsum_congr fun u => by by_cases hu : 1 ≤ u 0 <;> [simp [hu]; by_cases hz : holdPMFQ0 q₀ u = 0 <;> [simp [hu, hz]; exact absurd (holdPMFQ0_support hz).1 hu]]
      have hflip : (∑' w, stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w)) = ∑' u, stopPreQ0 q₀ m R (v - u) * holdPMFQ0 q₀ u := by
        let e : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) := ⟨fun w => v - w, fun u => v - u, fun _ => by simp, fun _ => by simp⟩
        exact (tsum_congr fun w => by simp [e, sub_sub_cancel]).symm.trans (e.tsum_eq _)
      rw [stopPreQ0]; dsimp [exitT]
      by_cases hv : v 0 < (R : ℤ)
      · rw [ite_eq_left hv, ite_eq_right (by omega), add_zero, ← honly, ← hflip]
      · rw [ite_eq_right hv, ite_eq_left (by omega), zero_add]
    have hstep_sum : ∀ m, (∑' v, stopPreQ0 q₀ (m + 1) R v) + (∑' v, exitT m v) = ∑' w, stopPreQ0 q₀ m R w := fun m => by
      rw [← (stopPreQ0_summable hq0 hq1 (m + 1) R).tsum_add (summable_stopPre_hold_exit hq0 hq1 m R),
        show (∑' v, (stopPreQ0 q₀ (m + 1) R v + exitT m v)) = ∑' v, (1 : ℝ) * ∑' w, stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w) from tsum_congr fun v => by rw [one_mul]; exact hsplit m v]
      have hprod := (summable_prod_mul (stopPreQ0_nonneg hq0 hq1 m R) (holdPMFQ0_nonneg hq0 hq1) (stopPreQ0_summable hq0 hq1 m R) hpmf.summable).congr fun p => (mul_one _).symm
      rw [tsum_conv_swap_weight_q0 (stopPreQ0 q₀ m R) (holdPMFQ0 q₀) (fun _ => 1) (stopPreQ0_nonneg hq0 hq1 m R) (holdPMFQ0_nonneg hq0 hq1) (fun _ => zero_le_one) hprod]
      simp [hpmf.tsum_eq_one]
    have htele : ∀ M, (∑' v, stopPreQ0 q₀ M R v) + ∑ m ∈ Finset.range M, ∑' v, exitT m v = ∑' v, stopPreQ0 q₀ 0 R v := fun M => by
      induction M with | zero => simp | succ M ih => rw [Finset.sum_range_succ]; linarith only [ih, hstep_sum M]
    have htot := htele R
    rw [show ∑' v, stopPreQ0 q₀ 0 R v = 1 from (tsum_congr fun v => by unfold stopPreQ0; simp [R]).trans (hasSum_ite_eq (0 : Fin 2 → ℤ) 1).tsum_eq,
      show ∑' v, stopPreQ0 q₀ R R v = 0 by rw [show stopPreQ0 q₀ R R = fun _ => 0 from funext (stopPreQ0_eq_zero_of_le q₀ le_rfl), tsum_zero], zero_add] at htot
    rw [show stopAtQ0 q₀ (r + 1) = fun v => ∑ m ∈ Finset.range R, exitT m v by ext v; unfold stopAtQ0; dsimp [exitT, R]; split_ifs <;> simp,
      tsum_finset_sum' (Finset.range R) fun m _ => summable_stopPre_hold_exit hq0 hq1 m R]
    exact htot

private theorem holdPMFQ0_tail_first_shift {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1) (g K : ℕ) (hg : 1 ≤ g) :
    (∑' u : Fin 2 → ℤ, if (g + K : ℤ) ≤ u 0 then holdPMFQ0 q₀ u else 0) =
      (1 - p3Q0 q₀) ^ K * (∑' u : Fin 2 → ℤ, if (g : ℤ) ≤ u 0 then holdPMFQ0 q₀ u else 0) := by
  have hp := p3Q0_pos_lt_one hq0 hq1
  have hslice : ∀ T : ℕ, 1 ≤ T → (∑' u : Fin 2 → ℤ, if (T : ℤ) ≤ u 0 then holdPMFQ0 q₀ u else 0) = (1 - p3Q0 q₀) ^ (T - 1) := fun T hT => by
    rw [tsum_hold_subtype fun v hv => by
      split_ifs
      · unfold holdPMFQ0; simp [hv]
      · rfl]
    have hrow : ∀ k : ℕ, Summable (fun S : ℕ => if (T : ℤ) ≤ (k : ℤ) + 1 then holdPMFQ0 q₀ ![((k : ℤ) + 1), ((S : ℤ) + 3)] else 0) := fun k => by
      by_cases hk : (T : ℤ) ≤ (k : ℤ) + 1
      · simp only [hk, ↓reduceIte]; exact ((hasSum_pascalPrimeConvQ0 hq0 hq1 k).mul_left (p3Q0 q₀ * (1 - p3Q0 q₀) ^ k)).summable.congr fun (S : ℕ) => by unfold holdPMFQ0; simp
      · simp [hk]
    have hcol : ∀ k : ℕ, (∑' S : ℕ, if (T : ℤ) ≤ (k : ℤ) + 1 then holdPMFQ0 q₀ ![((k : ℤ) + 1), ((S : ℤ) + 3)] else 0) =
        if T - 1 ≤ k then p3Q0 q₀ * (1 - p3Q0 q₀) ^ k else 0 := fun k => by
      split_ifs with h1 h2
      · rw [show (fun S : ℕ => holdPMFQ0 q₀ ![((k : ℤ) + 1), ((S : ℤ) + 3)]) = fun S => (p3Q0 q₀ * (1 - p3Q0 q₀) ^ k) * pascalPrimeConvQ0 q₀ k S by ext S; unfold holdPMFQ0; simp,
          tsum_mul_left, (hasSum_pascalPrimeConvQ0 hq0 hq1 k).tsum_eq, mul_one]
      · omega
      · omega
      · simp
    have htot : Summable (fun k : ℕ => if T - 1 ≤ k then p3Q0 q₀ * (1 - p3Q0 q₀) ^ k else 0) :=
      Summable.of_nonneg_of_le
        (fun k => by split_ifs; exact mul_nonneg hp.1.le (pow_nonneg (by linarith) k); exact le_rfl)
        (fun k => by split_ifs; exact le_rfl; exact mul_nonneg hp.1.le (pow_nonneg (by linarith) k))
        ((hasSum_geometric_of_lt_one (by linarith) (by linarith)).mul_left (p3Q0 q₀)).summable
    have hprod : Summable (fun p : ℕ × ℕ => if (T : ℤ) ≤ (p.1 : ℤ) + 1 then holdPMFQ0 q₀ ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)] else 0) :=
      (summable_prod_of_nonneg fun p : ℕ × ℕ => by
        split_ifs
        · exact holdPMFQ0_nonneg hq0 hq1 _
        · exact le_rfl).mpr
        ⟨hrow, htot.congr fun k => (hcol k).symm⟩
    change (∑' p : ℕ × ℕ, if (T : ℤ) ≤ (p.1 : ℤ) + 1 then holdPMFQ0 q₀ ![((p.1 : ℤ) + 1), ((p.2 : ℤ) + 3)] else 0) = _
    rw [hprod.tsum_prod' hrow]; simp_rw [hcol]
    let e : ℕ ≃ {k : ℕ // T - 1 ≤ k} := ⟨fun d => ⟨d + (T - 1), by omega⟩, fun k => k.1 - (T - 1), fun _ => by simp, fun k => Subtype.ext (by have := k.2; simp; omega)⟩
    have hsh : (∑' k : ℕ, if T - 1 ≤ k then p3Q0 q₀ * (1 - p3Q0 q₀) ^ k else 0) = ∑' d : ℕ, p3Q0 q₀ * (1 - p3Q0 q₀) ^ (d + (T - 1)) := by
      have hs1 : (∑' k : ℕ, if T - 1 ≤ k then p3Q0 q₀ * (1 - p3Q0 q₀) ^ k else 0) =
          ∑' x : {k : ℕ // T - 1 ≤ k}, p3Q0 q₀ * (1 - p3Q0 q₀) ^ x.1 :=
        (tsum_congr fun k => by dsimp [Set.indicator]; split_ifs <;> rfl).trans
          (tsum_subtype {k : ℕ | T - 1 ≤ k} (fun k => p3Q0 q₀ * (1 - p3Q0 q₀) ^ k)).symm
      rw [hs1, ← e.tsum_eq]; rfl
    rw [hsh]; convert ((hasSum_geometric_of_lt_one (by linarith : 0 ≤ 1 - p3Q0 q₀) (by linarith : 1 - p3Q0 q₀ < 1)).mul_left (p3Q0 q₀ * (1 - p3Q0 q₀) ^ (T - 1))).tsum_eq using 1
    · exact tsum_congr fun d => by rw [pow_add]; ring
    · field_simp [hp.1.ne']; ring
  have h1 := hslice (g + K) (by omega)
  simp_rw [show ∀ u : Fin 2 → ℤ, ((g + K : ℕ) : ℤ) ≤ u 0 ↔ (g : ℤ) + (K : ℤ) ≤ u 0 from fun _ => by push_cast; rfl] at h1
  rw [h1, hslice g hg, show g + K - 1 = K + (g - 1) by omega, pow_add]

/-- Closed-form geometric overshoot tail: `P_{stopAtQ0 q₀ r}(v 0 ≥ r + K) ≤ (1 - p3Q0 q₀) ^ K`. -/
theorem stopAtQ0_overshoot_tail {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1) (r K : ℕ) :
    (∑' v : Fin 2 → ℤ, if (r + K : ℤ) ≤ v 0 then stopAtQ0 q₀ r v else 0) ≤ (1 - p3Q0 q₀) ^ K := by
  have hp := p3Q0_pos_lt_one hq0 hq1
  cases r with
  | zero =>
    cases K with
    | zero =>
      simp only [Nat.cast_zero, add_zero, pow_zero]
      have hs0 := (stopAtQ0_isDiscretePMF hq0 hq1 0).summable
      have hs : Summable (fun v : Fin 2 → ℤ => if (0 : ℤ) ≤ v 0 then stopAtQ0 q₀ 0 v else 0) :=
        Summable.of_nonneg_of_le
          (fun v => by split_ifs; exact stopAtQ0_nonneg hq0 hq1 0 v; exact le_rfl)
          (fun v => by split_ifs; exact le_rfl; exact stopAtQ0_nonneg hq0 hq1 0 v) hs0
      exact (hs.tsum_le_tsum (fun v => by split_ifs; exact le_rfl; exact stopAtQ0_nonneg hq0 hq1 0 v) hs0).trans_eq
        (stopAtQ0_isDiscretePMF hq0 hq1 0).tsum_eq_one
    | succ K =>
      have hz : (fun v : Fin 2 → ℤ => if ((0 : ℕ) + (K + 1 : ℕ) : ℤ) ≤ v 0 then stopAtQ0 q₀ 0 v else 0) = fun _ => 0 := by
        ext v; split_ifs with h
        · by_cases hv : v = 0
          · subst hv; simp at h; omega
          · simp [stopAtQ0, hv]
        · rfl
      rw [hz, tsum_zero]; exact pow_nonneg (by linarith) _
  | succ r =>
    set R : ℕ := r + 1
    let exitT : ℕ → (Fin 2 → ℤ) → ℝ := fun m v => if (R : ℤ) ≤ v 0 then ∑' w, stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w) else 0
    have hexit_nn : ∀ m v, 0 ≤ exitT m v := fun m v => by
      dsimp [exitT]; split_ifs
      · exact tsum_nonneg fun w => mul_nonneg (stopPreQ0_nonneg hq0 hq1 m R w) (holdPMFQ0_nonneg hq0 hq1 _)
      · exact le_rfl
    have hstep : ∀ (T m : ℕ), (∑' v, (if (T : ℤ) ≤ v 0 then (1 : ℝ) else 0) * ∑' w, stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w)) =
        ∑' w, stopPreQ0 q₀ m R w * ∑' u, if (T : ℤ) ≤ (w + u) 0 then holdPMFQ0 q₀ u else 0 := fun T m => by
      have ha0 := stopPreQ0_nonneg hq0 hq1 m R
      have hb0 := holdPMFQ0_nonneg hq0 hq1
      have hbase := summable_prod_mul ha0 hb0 (stopPreQ0_summable hq0 hq1 m R) (holdPMFQ0_isDiscretePMF hq0 hq1).summable
      have hprod_nn : ∀ p : (Fin 2 → ℤ) × (Fin 2 → ℤ),
          0 ≤ stopPreQ0 q₀ m R p.1 * holdPMFQ0 q₀ p.2 * (if (T : ℤ) ≤ (p.1 + p.2) 0 then (1 : ℝ) else 0) :=
        fun p => mul_nonneg (mul_nonneg (ha0 p.1) (hb0 p.2)) (by split_ifs <;> norm_num)
      have hprod_le : ∀ p : (Fin 2 → ℤ) × (Fin 2 → ℤ),
          stopPreQ0 q₀ m R p.1 * holdPMFQ0 q₀ p.2 * (if (T : ℤ) ≤ (p.1 + p.2) 0 then (1 : ℝ) else 0) ≤
            stopPreQ0 q₀ m R p.1 * holdPMFQ0 q₀ p.2 :=
        fun p => mul_le_of_le_one_right (mul_nonneg (ha0 p.1) (hb0 p.2)) (by split_ifs <;> norm_num)
      have hprod := Summable.of_nonneg_of_le hprod_nn hprod_le hbase
      simpa [mul_ite, mul_one, mul_zero] using tsum_conv_swap_weight_q0 (stopPreQ0 q₀ m R) (holdPMFQ0 q₀)
        (fun v => if (T : ℤ) ≤ v 0 then (1 : ℝ) else 0) ha0 hb0 (fun _ => by split_ifs <;> norm_num) hprod
    have hrel : ∀ m : ℕ, (∑' v, if (R + K : ℤ) ≤ v 0 then exitT m v else 0) = (1 - p3Q0 q₀) ^ K * ∑' v, exitT m v := fun m => by
      have hL : (fun v : Fin 2 → ℤ => if (R + K : ℤ) ≤ v 0 then exitT m v else 0) = fun v => (if ((R + K : ℕ) : ℤ) ≤ v 0 then (1 : ℝ) else 0) * ∑' w, stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w) := by
        ext v; dsimp [exitT]; by_cases h1 : (R + K : ℤ) ≤ v 0
        · simp [h1, show (R : ℤ) ≤ v 0 by omega]
        · simp [h1]
      rw [hL, show exitT m = fun v => (if (R : ℤ) ≤ v 0 then (1 : ℝ) else 0) * ∑' w, stopPreQ0 q₀ m R w * holdPMFQ0 q₀ (v - w) by ext v; dsimp [exitT]; split_ifs <;> simp,
        hstep (R + K) m, hstep R m, ← tsum_mul_left]
      refine tsum_congr fun w => ?_
      by_cases hw : stopPreQ0 q₀ m R w = 0
      · simp [hw]
      · obtain ⟨_, hwR, _⟩ := stopPreQ0_support hw; set g : ℕ := (R - w 0).toNat
        simp_rw [show ∀ u : Fin 2 → ℤ, ((R + K : ℕ) : ℤ) ≤ (w + u) 0 ↔ (g + K : ℤ) ≤ u 0 from fun _ => by simp [g]; omega,
          show ∀ u : Fin 2 → ℤ, (R : ℤ) ≤ (w + u) 0 ↔ (g : ℤ) ≤ u 0 from fun _ => by simp [g]; omega]
        rw [holdPMFQ0_tail_first_shift hq0 hq1 g K (by dsimp [g]; omega)]; ring
    have hse := fun m => summable_stopPre_hold_exit hq0 hq1 m R
    have hsk : ∀ m, Summable (fun v : Fin 2 → ℤ => if (R + K : ℤ) ≤ v 0 then exitT m v else 0) := fun m =>
      Summable.of_nonneg_of_le (g := fun v : Fin 2 → ℤ => if (R + K : ℤ) ≤ v 0 then exitT m v else 0) (f := exitT m)
        (fun v => by split_ifs; exact hexit_nn m v; exact le_rfl)
        (fun v => by split_ifs; exact le_rfl; exact hexit_nn m v) (hse m)
    have hstop_eq : stopAtQ0 q₀ (r + 1) = fun v => ∑ m ∈ Finset.range R, exitT m v := by ext v; unfold stopAtQ0; dsimp [exitT, R]; split_ifs <;> simp
    rw [show (fun v : Fin 2 → ℤ => if ((r + 1 : ℕ) + K : ℤ) ≤ v 0 then stopAtQ0 q₀ (r + 1) v else 0) =
          fun v => ∑ m ∈ Finset.range R, if (R + K : ℤ) ≤ v 0 then exitT m v else 0 by ext v; rw [hstop_eq]; split_ifs <;> simp,
      tsum_finset_sum' (Finset.range R) fun m _ => hsk m]
    simp_rw [hrel]
    rw [← Finset.mul_sum, ← tsum_finset_sum' (Finset.range R) fun m _ => hse m, ← hstop_eq, (stopAtQ0_isDiscretePMF hq0 hq1 (r + 1)).tsum_eq_one, mul_one]

/-! ## 4. Quadratic Centered Drift MGF Bound -/

/-- Quadratic centered MGF bound for `holdPMFQ0 q₀` along `u 1 - (2 / (1 - q₀)) * u 0` on `[163/256, 327/512]`. -/
theorem holdPMFQ0_drift_mgf_bound {q₀ : ℝ} (hlo : 163 / 256 ≤ q₀) (hhi : q₀ ≤ 327 / 512) :
    ∃ c_mgf C_mgf : ℝ, 0 < c_mgf ∧ 0 < C_mgf ∧ ∀ t : ℝ, |t| ≤ c_mgf →
      Summable (fun u : Fin 2 → ℤ => holdPMFQ0 q₀ u * Real.exp (t * ((u 1 : ℝ) - (2 / (1 - q₀)) * (u 0 : ℝ)))) ∧
      (∑' u : Fin 2 → ℤ, holdPMFQ0 q₀ u * Real.exp (t * ((u 1 : ℝ) - (2 / (1 - q₀)) * (u 0 : ℝ)))) ≤ Real.exp (C_mgf * t ^ 2) := by
  have hq0 : 0 < q₀ := by linarith
  have hq1 : q₀ < 1 := by linarith
  have hpmf := holdPMFQ0_isDiscretePMF hq0 hq1
  have htail := holdPMFQ0_hasExpTail hlo hhi
  obtain ⟨C_q, hCq_pos, hquad⟩ := centered_mgf_quad_bound hpmf htail
  set c₀ : ℝ := Real.log (101 / 100) / 2
  set μ2 : ℝ := 2 / (1 - q₀)
  have hc₀_pos : 0 < c₀ := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hμ2_le : μ2 ≤ 6 := by dsimp [μ2]; rw [div_le_iff₀ (by linarith)]; linarith
  have hμ2_nn : 0 ≤ μ2 := by dsimp [μ2]; exact div_nonneg (by norm_num) (by linarith)
  refine ⟨c₀ / 56, 49 * C_q, div_pos hc₀_pos (by norm_num), mul_pos (by norm_num) hCq_pos, fun t ht => ?_⟩
  let lam : Fin 2 → ℝ := ![-(μ2 * t), t]
  have hsq : vecL2Norm lam ^ 2 = (μ2 ^ 2 + 1) * t ^ 2 := by rw [vecL2Norm_sq, Fin.sum_univ_two]; dsimp [lam]; ring
  have hnorm_sq_le : vecL2Norm lam ^ 2 ≤ 49 * t ^ 2 := by rw [hsq]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg t)
  have hnorm_le : vecL2Norm lam ≤ 7 * |t| := by
    have h2 := Real.sqrt_le_sqrt (by rw [mul_pow, sq_abs]; linarith [hnorm_sq_le] : vecL2Norm lam ^ 2 ≤ (7 * |t|) ^ 2)
    rwa [Real.sqrt_sq (vecL2Norm_nonneg _), Real.sqrt_sq (by positivity)] at h2
  have hlam_bd : vecL2Norm lam ≤ c₀ / (4 * (max (2 : ℕ) 1 : ℝ)) := by rw [show (4 * (max (2 : ℕ) 1 : ℝ)) = 8 by norm_num]; linarith
  have hdot : ∀ u : Fin 2 → ℤ, vecDot lam (fun i => (u i : ℝ)) = t * ((u 1 : ℝ) - μ2 * (u 0 : ℝ)) :=
    fun u => by unfold vecDot; rw [Fin.sum_univ_two]; dsimp [lam]; ring
  have hdot_mean : vecDot lam (pmfMean (holdPMFQ0 q₀)) = 0 := by
    unfold vecDot; rw [Fin.sum_univ_two]; dsimp [lam, μ2]; rw [holdPMFQ0_mean_zero hq0 hq1, holdPMFQ0_mean_one hq0 hq1]
    field_simp [(p3Q0_pos_lt_one hq0 hq1).1.ne', sub_ne_zero.mpr hq1.ne']; ring
  have hq := hquad lam hlam_bd; rw [hdot_mean, neg_zero, Real.exp_zero, one_mul] at hq
  refine ⟨(tilted_term_summable hpmf htail hlam_bd).congr fun u => by rw [hdot], ?_⟩
  rw [show (∑' u : Fin 2 → ℤ, holdPMFQ0 q₀ u * Real.exp (t * ((u 1 : ℝ) - μ2 * (u 0 : ℝ)))) = realMGF (holdPMFQ0 q₀) lam from tsum_congr fun u => by rw [hdot]]
  calc realMGF (holdPMFQ0 q₀) lam ≤ 1 + C_q * vecL2Norm lam ^ 2 := hq
    _ ≤ 1 + (49 * C_q) * t ^ 2 := by nlinarith [hCq_pos]
    _ ≤ Real.exp (49 * C_q * t ^ 2) := by linarith [Real.add_one_le_exp (49 * C_q * t ^ 2)]

end
end CollatzAnalytic

/- APAF Bioinformatics | Section7P5HoldPMFAndStopBase.lean | Approved | 2026-12-28 -/
