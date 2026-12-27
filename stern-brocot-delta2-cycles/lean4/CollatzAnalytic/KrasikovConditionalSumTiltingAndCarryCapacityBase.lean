/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovSingleSpeedHolderReductionBase
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Tactic

/-!
# Conditional Sum Tilting & Carry-Capacity Foundations (`SB #713` Base)

Unconditional, non-closing Side-A Stage 2 `T0` + `T1` foundations powering `SB #712`'s
Single-Speed Hölder Reduction (`collatz_conjecture_closed = false`; pure `Finset`/`Real`,
zero `MeasureTheory`, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides,
zero legacy `#613`/`#614`/`#686`/`#689` hub imports, zero private helper clones):

1. **Exact `T1` exponential-tilting MGF identity & conditional Chernoff tail bounds** on
   `Fin b → Fin K` (`geomWordProb_sum_eq_one`, `condWordExpTilt_eq_mgf_ratio`,
   `condWordSum_chernoff_upper`, `condWordSum_chernoff_lower`).
2. **Exact `T1` Law of Total Variance, truncated-geometric variance (`≤ q0 / (1 - q0)^2`),
   & unconditional typical-parent window concentration `(W)`** (`law_of_total_variance`,
   `geomWord_wordSum_var_le_two_b`, `typical_parent_window_concentration_W`).
3. **Exact concave-derivative two-map `L^q` inequality (`q ∈ (1, 2]`)**
   (`rpow_add_le_of_one_lt_le_two`, exact equality `rpow_add_eq_at_two`).
-/

namespace CollatzAnalytic.KrasikovConditionalSumTiltingAndCarryCapacityBase

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovReversibleStationaryChainCheegerCore

/-! ## 1. Truncated Geometric Words, MGF Exponential Tilting, & Conditional Chernoff Bounds -/

/-- Total step-exponent sum `S(w) = ∑_i (w_i + 1)` for a word `w : Fin b → Fin K`. -/
def wordSum {b K : ℕ} (w : Fin b → Fin K) : ℕ :=
  ∑ i : Fin b, ((w i).val + 1)

lemma wordSum_ge_b {b K : ℕ} (w : Fin b → Fin K) : b ≤ wordSum w := by
  unfold wordSum
  calc b = ∑ _i : Fin b, 1 := by simp
    _ ≤ ∑ i : Fin b, ((w i).val + 1) := Finset.sum_le_sum fun _ _ => Nat.succ_le_succ (Nat.zero_le _)

lemma wordSum_sub_b_eq {b K : ℕ} (w : Fin b → Fin K) :
    wordSum w - b = ∑ i : Fin b, (w i).val := by
  have h : wordSum w = (∑ i : Fin b, (w i).val) + b := by
    unfold wordSum; rw [Finset.sum_add_distrib]; simp
  omega

/-- Single-step truncated geometric probability on `Fin K` (`k ∈ {0, ..., K - 1}`). -/
noncomputable def geomStepProb (q0 : ℝ) (K : ℕ) (k : Fin K) : ℝ :=
  ((1 - q0) / (1 - q0 ^ K)) * q0 ^ k.val

lemma geomStepProb_nonneg {q0 : ℝ} {K : ℕ} (hq0 : 0 < q0) (hq1 : q0 < 1) (hK : 1 ≤ K)
    (k : Fin K) : 0 ≤ geomStepProb q0 K k :=
  mul_nonneg (div_nonneg (by linarith) (one_sub_pow_pos hq0 hq1 (by omega)).le)
    (pow_nonneg hq0.le _)

lemma geomStepProb_pos {q0 : ℝ} {K : ℕ} (hq0 : 0 < q0) (hq1 : q0 < 1) (hK : 1 ≤ K)
    (k : Fin K) : 0 < geomStepProb q0 K k :=
  mul_pos (div_pos (by linarith) (one_sub_pow_pos hq0 hq1 (by omega))) (pow_pos hq0 _)

/-- Single-step truncated geometric probabilities sum to `1`. -/
theorem geomStepProb_sum_eq_one {q0 : ℝ} {K : ℕ} (hq0 : 0 < q0) (hq1 : q0 < 1) (hK : 1 ≤ K) :
    ∑ k : Fin K, geomStepProb q0 K k = 1 := by
  have hrew : ∀ k : Fin K, geomStepProb q0 K k = (1 - q0 ^ K)⁻¹ * ((1 - q0) * q0 ^ k.val) :=
    fun _ => by unfold geomStepProb; ring
  calc ∑ k : Fin K, geomStepProb q0 K k
      = (1 - q0 ^ K)⁻¹ * ∑ k : Fin K, (1 - q0) * q0 ^ k.val := by
        simp_rw [hrew]; rw [← Finset.mul_sum]
    _ = 1 := by
        rw [geom_fin_sum_eq hq1.ne K]
        exact inv_mul_cancel₀ (one_sub_pow_pos hq0 hq1 (by omega)).ne'

/-- Product truncated geometric probability on `Fin b → Fin K`. -/
noncomputable def geomWordProb (q0 : ℝ) (K : ℕ) {b : ℕ} (w : Fin b → Fin K) : ℝ :=
  ((1 - q0) / (1 - q0 ^ K)) ^ b * q0 ^ (wordSum w - b)

lemma geomWordProb_eq_prod (q0 : ℝ) (K : ℕ) {b : ℕ} (w : Fin b → Fin K) :
    geomWordProb q0 K w = ∏ i : Fin b, geomStepProb q0 K (w i) := by
  unfold geomWordProb geomStepProb
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
    wordSum_sub_b_eq, Finset.prod_pow_eq_pow_sum]

lemma geomWordProb_nonneg {q0 : ℝ} {K b : ℕ} (hq0 : 0 < q0) (hq1 : q0 < 1) (hK : 1 ≤ K)
    (w : Fin b → Fin K) : 0 ≤ geomWordProb q0 K w := by
  rw [geomWordProb_eq_prod]
  exact Finset.prod_nonneg fun i _ => geomStepProb_nonneg hq0 hq1 hK (w i)

lemma geomWordProb_pos {q0 : ℝ} {K b : ℕ} (hq0 : 0 < q0) (hq1 : q0 < 1) (hK : 1 ≤ K)
    (w : Fin b → Fin K) : 0 < geomWordProb q0 K w := by
  rw [geomWordProb_eq_prod]
  exact Finset.prod_pos fun i _ => geomStepProb_pos hq0 hq1 hK (w i)

/-- Normalisation: truncated geometric word probabilities sum to `1`. -/
theorem geomWordProb_sum_eq_one {q0 : ℝ} {K b : ℕ} (hq0 : 0 < q0) (hq1 : q0 < 1) (hK : 1 ≤ K) :
    ∑ w : Fin b → Fin K, geomWordProb q0 K w = 1 := by
  simp_rw [geomWordProb_eq_prod]
  rw [← Fintype.prod_sum (fun _ k => geomStepProb q0 K k)]
  simp [geomStepProb_sum_eq_one hq0 hq1 hK]

/-- Exact truncated negative-binomial MGF `E[exp(t * S_b)]` under `geomWordProb q0 K`. -/
noncomputable def truncNegBinMGF (q0 : ℝ) (K b : ℕ) (t : ℝ) : ℝ :=
  (((1 - q0) / (1 - q0 ^ K)) * ((1 - (q0 * Real.exp t) ^ K) / (1 - q0 * Real.exp t))) ^ b *
    Real.exp (t * (b : ℝ))

lemma truncNegBinMGF_pos {q0 : ℝ} {K b : ℕ} {t : ℝ}
    (hq0 : 0 < q0) (hq1 : q0 < 1) (hqt : q0 * Real.exp t < 1) (hK : 1 ≤ K) :
    0 < truncNegBinMGF q0 K b t := by
  unfold truncNegBinMGF
  have hqt0 : 0 < q0 * Real.exp t := mul_pos hq0 (Real.exp_pos t)
  exact mul_pos
    (pow_pos (mul_pos (div_pos (by linarith) (one_sub_pow_pos hq0 hq1 (by omega)))
      (div_pos (one_sub_pow_pos hqt0 hqt (by omega)) (by linarith))) b)
    (Real.exp_pos _)

/-- Fibre probability mass `P(w ∈ F)` under `geomWordProb q0 K`. -/
noncomputable def fibreProb (q0 : ℝ) (K : ℕ) {b : ℕ} (F : Finset (Fin b → Fin K)) : ℝ :=
  ∑ w ∈ F, geomWordProb q0 K w

/-- Conditional exponential tilt `E[exp(t * S_b) | w ∈ F]` under `geomWordProb q0 K`. -/
noncomputable def condWordExpTilt (q0 : ℝ) (K : ℕ) {b : ℕ}
    (F : Finset (Fin b → Fin K)) (t : ℝ) : ℝ :=
  (∑ w ∈ F, geomWordProb q0 K w * Real.exp (t * (wordSum w : ℝ))) / fibreProb q0 K F

/-- Tilting parameter `q0 = 2^{-α}` shifts `α ↦ α - t / log 2`. -/
theorem two_rpow_neg_mul_exp (α t : ℝ) :
    (2 : ℝ) ^ (-α) * Real.exp t = (2 : ℝ) ^ (-(α - t / Real.log 2)) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos h2, Real.rpow_def_of_pos h2, ← Real.exp_add]
  congr 1; field_simp [hlog2]; ring

/-- Pointwise exact exponential-tilting identity on every word `w : Fin b → Fin K`. -/
theorem geomWordProb_mul_exp_eq {q0 : ℝ} {K b : ℕ} {t : ℝ}
    (hq0 : 0 < q0) (hq1 : q0 < 1) (hqt : q0 * Real.exp t < 1) (hK : 1 ≤ K)
    (w : Fin b → Fin K) :
    geomWordProb q0 K w * Real.exp (t * (wordSum w : ℝ)) =
      truncNegBinMGF q0 K b t * geomWordProb (q0 * Real.exp t) K w := by
  unfold geomWordProb truncNegBinMGF
  have hqt0 : 0 < q0 * Real.exp t := mul_pos hq0 (Real.exp_pos t)
  have h1 : 1 - q0 * Real.exp t ≠ 0 := by linarith
  have h2 : 1 - (q0 * Real.exp t) ^ K ≠ 0 := (one_sub_pow_pos hqt0 hqt (by omega)).ne'
  have hbase : ((1 - q0) / (1 - q0 ^ K)) *
      ((1 - (q0 * Real.exp t) ^ K) / (1 - q0 * Real.exp t)) *
      ((1 - q0 * Real.exp t) / (1 - (q0 * Real.exp t) ^ K)) =
      (1 - q0) / (1 - q0 ^ K) := by field_simp [h1, h2]
  have hsum : (wordSum w : ℝ) = (b : ℝ) + ((wordSum w - b : ℕ) : ℝ) := by
    exact_mod_cast (Nat.add_sub_of_le (wordSum_ge_b w)).symm
  have hexp : Real.exp (t * (wordSum w : ℝ)) =
      Real.exp (t * (b : ℝ)) * (Real.exp t) ^ (wordSum w - b) := by
    rw [hsum, mul_add, Real.exp_add, ← Real.exp_nat_mul]; congr 2; ring
  calc ((1 - q0) / (1 - q0 ^ K)) ^ b * q0 ^ (wordSum w - b) * Real.exp (t * (wordSum w : ℝ))
      = ((1 - q0) / (1 - q0 ^ K)) ^ b * Real.exp (t * (b : ℝ)) *
          (q0 * Real.exp t) ^ (wordSum w - b) := by rw [hexp, mul_pow]; ring
    _ = ((((1 - q0) / (1 - q0 ^ K)) * ((1 - (q0 * Real.exp t) ^ K) / (1 - q0 * Real.exp t))) *
          ((1 - q0 * Real.exp t) / (1 - (q0 * Real.exp t) ^ K))) ^ b *
          Real.exp (t * (b : ℝ)) * (q0 * Real.exp t) ^ (wordSum w - b) := by rw [hbase]
    _ = (((1 - q0) / (1 - q0 ^ K)) * ((1 - (q0 * Real.exp t) ^ K) / (1 - q0 * Real.exp t))) ^ b *
          Real.exp (t * (b : ℝ)) *
          (((1 - q0 * Real.exp t) / (1 - (q0 * Real.exp t) ^ K)) ^ b *
            (q0 * Real.exp t) ^ (wordSum w - b)) := by rw [mul_pow]; ring

/-- **Exact `T1` conditional exponential-tilting identity** on any positive-mass fibre `F`:
`E[exp(t * S_b) | F] = MGF(q0, K, b, t) * P_{q0 * exp t}(F) / P_{q0}(F)`. -/
theorem condWordExpTilt_eq_mgf_ratio {q0 : ℝ} {K b : ℕ} {t : ℝ}
    (hq0 : 0 < q0) (hq1 : q0 < 1) (hqt : q0 * Real.exp t < 1) (hK : 1 ≤ K)
    (F : Finset (Fin b → Fin K)) :
    condWordExpTilt q0 K F t =
      truncNegBinMGF q0 K b t * (fibreProb (q0 * Real.exp t) K F / fibreProb q0 K F) := by
  unfold condWordExpTilt fibreProb
  have hsum : ∑ w ∈ F, geomWordProb q0 K w * Real.exp (t * (wordSum w : ℝ)) =
      truncNegBinMGF q0 K b t * ∑ w ∈ F, geomWordProb (q0 * Real.exp t) K w := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => geomWordProb_mul_exp_eq hq0 hq1 hqt hK w
  rw [hsum, mul_div_assoc]

private lemma condWordSum_chernoff_of_le {q0 : ℝ} {K b : ℕ} {t a : ℝ}
    (hq0 : 0 < q0) (hq1 : q0 < 1) (hqt : q0 * Real.exp t < 1) (hK : 1 ≤ K)
    (F : Finset (Fin b → Fin K)) (hF : 0 < fibreProb q0 K F)
    (P : (Fin b → Fin K) → Prop) (hP : ∀ w ∈ F, P w → t * a ≤ t * (wordSum w : ℝ)) :
    (∑ w ∈ F.filter P, geomWordProb q0 K w) / fibreProb q0 K F ≤
      Real.exp (-t * a) * truncNegBinMGF q0 K b t *
        (fibreProb (q0 * Real.exp t) K F / fibreProb q0 K F) := by
  have hmarkov : Real.exp (t * a) * ∑ w ∈ F.filter P, geomWordProb q0 K w ≤
      ∑ w ∈ F, geomWordProb q0 K w * Real.exp (t * (wordSum w : ℝ)) := by
    rw [Finset.mul_sum]
    calc ∑ w ∈ F.filter P, Real.exp (t * a) * geomWordProb q0 K w
        ≤ ∑ w ∈ F.filter P, geomWordProb q0 K w * Real.exp (t * (wordSum w : ℝ)) :=
          Finset.sum_le_sum fun w hw => by
            rcases Finset.mem_filter.mp hw with ⟨hwF, hwP⟩
            rw [mul_comm (Real.exp (t * a))]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hP w hwF hwP))
              (geomWordProb_nonneg hq0 hq1 hK w)
      _ ≤ ∑ w ∈ F, geomWordProb q0 K w * Real.exp (t * (wordSum w : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ F) fun w _ _ =>
            mul_nonneg (geomWordProb_nonneg hq0 hq1 hK w) (Real.exp_pos _).le
  have hdiv : (∑ w ∈ F.filter P, geomWordProb q0 K w) / fibreProb q0 K F ≤
      Real.exp (-t * a) * condWordExpTilt q0 K F t := by
    unfold condWordExpTilt
    rw [show -t * a = -(t * a) by ring, Real.exp_neg, inv_mul_eq_div, div_div,
      div_le_div_iff₀ hF (mul_pos hF (Real.exp_pos _))]
    have : Real.exp (t * a) * ∑ w ∈ F.filter P, geomWordProb q0 K w ≤
        ∑ w ∈ F, geomWordProb q0 K w * Real.exp (t * (wordSum w : ℝ)) := hmarkov
    nlinarith
  rw [condWordExpTilt_eq_mgf_ratio hq0 hq1 hqt hK F] at hdiv
  linarith

/-- **Conditional Chernoff upper tail bound** (`t ≥ 0`) via Markov + exponential tilting. -/
theorem condWordSum_chernoff_upper {q0 : ℝ} {K b : ℕ} {t a : ℝ}
    (hq0 : 0 < q0) (hq1 : q0 < 1) (ht : 0 ≤ t) (hqt : q0 * Real.exp t < 1) (hK : 1 ≤ K)
    (F : Finset (Fin b → Fin K)) (hF : 0 < fibreProb q0 K F) :
    (∑ w ∈ F.filter (fun w => a ≤ (wordSum w : ℝ)), geomWordProb q0 K w) / fibreProb q0 K F ≤
      Real.exp (-t * a) * truncNegBinMGF q0 K b t *
        (fibreProb (q0 * Real.exp t) K F / fibreProb q0 K F) :=
  condWordSum_chernoff_of_le hq0 hq1 hqt hK F hF _ fun _ _ h => mul_le_mul_of_nonneg_left h ht

/-- **Conditional Chernoff lower tail bound** (`t ≤ 0`) via Markov + exponential tilting. -/
theorem condWordSum_chernoff_lower {q0 : ℝ} {K b : ℕ} {t a : ℝ}
    (hq0 : 0 < q0) (hq1 : q0 < 1) (ht : t ≤ 0) (hK : 1 ≤ K)
    (F : Finset (Fin b → Fin K)) (hF : 0 < fibreProb q0 K F) :
    (∑ w ∈ F.filter (fun w => (wordSum w : ℝ) ≤ a), geomWordProb q0 K w) / fibreProb q0 K F ≤
      Real.exp (-t * a) * truncNegBinMGF q0 K b t *
        (fibreProb (q0 * Real.exp t) K F / fibreProb q0 K F) :=
  condWordSum_chernoff_of_le hq0 hq1
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr ht) hq0.le) (by linarith))
    hK F hF _ fun _ _ h => mul_le_mul_of_nonpos_left h ht

/-! ## 2. Law of Total Variance & Unconditional Typical-Parent Window Concentration `(W)` -/

section TotalVariance
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Marginal fibre mass `ν(x) = ∑_{i : π i = x} μ(i)`. -/
noncomputable def marginalMass (μ : ι → ℝ) (π : ι → κ) (x : κ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => π i = x), μ i

/-- Global expectation `E[S] = ∑_i μ(i) S(i)`. -/
noncomputable def globalMean (μ : ι → ℝ) (S : ι → ℝ) : ℝ :=
  ∑ i : ι, μ i * S i

/-- Global variance `Var(S) = ∑_i μ(i) (S(i) - E[S])^2`. -/
noncomputable def globalVar (μ : ι → ℝ) (S : ι → ℝ) : ℝ :=
  ∑ i : ι, μ i * (S i - globalMean μ S) ^ 2

/-- Conditional expectation `E[S | π = x]`. -/
noncomputable def condMean (μ : ι → ℝ) (π : ι → κ) (S : ι → ℝ) (x : κ) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i => π i = x), μ i * S i) / marginalMass μ π x

/-- Conditional variance `Var(S | π = x)`. -/
noncomputable def condVar (μ : ι → ℝ) (π : ι → κ) (S : ι → ℝ) (x : κ) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i => π i = x), μ i * (S i - condMean μ π S x) ^ 2) /
    marginalMass μ π x

omit [Fintype κ] in
lemma marginalMass_nonneg {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) (π : ι → κ) (x : κ) :
    0 ≤ marginalMass μ π x :=
  Finset.sum_nonneg fun i _ => hμ i

lemma marginalMass_sum_eq_one {μ : ι → ℝ} (hsum : ∑ i : ι, μ i = 1) (π : ι → κ) :
    ∑ x : κ, marginalMass μ π x = 1 := by
  unfold marginalMass
  rw [Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_univ (π i)), hsum]

omit [Fintype κ] in
private lemma fibre_var_decomp {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) (π : ι → κ) (S : ι → ℝ) (x : κ) :
    marginalMass μ π x * condVar μ π S x +
      marginalMass μ π x * (condMean μ π S x - globalMean μ S) ^ 2 =
    ∑ i ∈ Finset.univ.filter (fun i => π i = x), μ i * (S i - globalMean μ S) ^ 2 := by
  set F := Finset.univ.filter (fun i => π i = x)
  set m := condMean μ π S x
  set g := globalMean μ S
  by_cases hν : marginalMass μ π x = 0
  · have hzero : ∀ i ∈ F, μ i = 0 := fun i hi =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hμ j)).mp hν i hi
    simp only [hν, zero_mul, add_zero]
    symm; exact Finset.sum_eq_zero fun i hi => by simp [hzero i hi]
  · have hcv : marginalMass μ π x * condVar μ π S x = ∑ i ∈ F, μ i * (S i - m) ^ 2 :=
      mul_div_cancel₀ _ hν
    have hm_mul : marginalMass μ π x * m = ∑ i ∈ F, μ i * S i := mul_div_cancel₀ _ hν
    have hcm : ∑ i ∈ F, μ i * (S i - m) = 0 := by
      calc ∑ i ∈ F, μ i * (S i - m)
          = (∑ i ∈ F, μ i * S i) - marginalMass μ π x * m := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; rfl
        _ = 0 := sub_eq_zero.mpr hm_mul.symm
    have hexpand : ∀ i : ι, μ i * (S i - g) ^ 2 =
        μ i * (S i - m) ^ 2 + 2 * (m - g) * (μ i * (S i - m)) + μ i * (m - g) ^ 2 :=
      fun _ => by ring
    rw [hcv]
    simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hcm, mul_zero,
      add_zero]
    rfl

/-- **Exact Law of Total Variance** on any finite probability space `(ι, μ)` partitioned by `π`. -/
theorem law_of_total_variance {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) (π : ι → κ) (S : ι → ℝ) :
    ∑ x : κ, marginalMass μ π x * condVar μ π S x +
      ∑ x : κ, marginalMass μ π x * (condMean μ π S x - globalMean μ S) ^ 2 =
    globalVar μ S := by
  rw [← Finset.sum_add_distrib]
  simp_rw [fibre_var_decomp hμ π S]
  exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_univ (π i)) _

/-- Corollary: expected conditional variance is at most global variance. -/
theorem expected_condVar_le_globalVar {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) (π : ι → κ) (S : ι → ℝ) :
    ∑ x : κ, marginalMass μ π x * condVar μ π S x ≤ globalVar μ S := by
  have h := law_of_total_variance hμ π S
  have hnn : 0 ≤ ∑ x : κ, marginalMass μ π x * (condMean μ π S x - globalMean μ S) ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (marginalMass_nonneg hμ π x) (sq_nonneg _)
  linarith

omit [Fintype κ] in
/-- Conditional Chebyshev inequality on any positive-mass fibre `x`. -/
theorem cond_chebyshev_le {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) (π : ι → κ) (S : ι → ℝ)
    {x : κ} (hν : 0 < marginalMass μ π x) {J : ℝ} (hJ : 0 < J) :
    (∑ i ∈ Finset.univ.filter (fun i => π i = x ∧ J ≤ |S i - condMean μ π S x|), μ i) /
      marginalMass μ π x ≤ condVar μ π S x / J ^ 2 := by
  have hJ2 : 0 < J ^ 2 := pow_pos hJ 2
  have hnum : J ^ 2 *
      ∑ i ∈ Finset.univ.filter (fun i => π i = x ∧ J ≤ |S i - condMean μ π S x|), μ i ≤
      ∑ i ∈ Finset.univ.filter (fun i => π i = x), μ i * (S i - condMean μ π S x) ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ i ∈ Finset.univ.filter (fun i => π i = x ∧ J ≤ |S i - condMean μ π S x|),
            J ^ 2 * μ i
        ≤ ∑ i ∈ Finset.univ.filter (fun i => π i = x ∧ J ≤ |S i - condMean μ π S x|),
            μ i * (S i - condMean μ π S x) ^ 2 :=
          Finset.sum_le_sum fun i hi => by
            have hsq : J ^ 2 ≤ (S i - condMean μ π S x) ^ 2 := by
              rw [← sq_abs (S i - condMean μ π S x)]
              exact pow_le_pow_left₀ hJ.le (Finset.mem_filter.mp hi).2.2 2
            linarith [mul_le_mul_of_nonneg_left hsq (hμ i)]
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i => π i = x), μ i * (S i - condMean μ π S x) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩)
            fun i _ _ => mul_nonneg (hμ i) (sq_nonneg _)
  unfold condVar
  rw [div_div, div_le_div_iff₀ hν (mul_pos hν hJ2)]
  nlinarith

/-- **Unconditional typical-parent window concentration `(W)` (Markov + Chebyshev):**
For any `η, δ0, J > 0` with `globalVar μ S ≤ η * δ0 * J ^ 2`, the `ν`-mass of parents `x`
satisfying `P(|S - E[S | x]| ≥ J | x) ≤ δ0` is at least `1 - η`. -/
theorem typical_parent_window_concentration_of_bound {μ : ι → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hsum : ∑ i : ι, μ i = 1) (π : ι → κ) (S : ι → ℝ)
    {η δ0 J : ℝ} (_hη : 0 < η) (hδ0 : 0 < δ0) (hJ : 0 < J)
    (hvar_le : globalVar μ S ≤ η * δ0 * J ^ 2) :
    let tail : κ → ℝ := fun x =>
      (∑ i ∈ Finset.univ.filter (fun i => π i = x ∧ J ≤ |S i - condMean μ π S x|), μ i) /
        marginalMass μ π x
    1 - η ≤ ∑ x ∈ Finset.univ.filter (fun x => tail x ≤ δ0), marginalMass μ π x := by
  intro tail
  let bad := Finset.univ.filter (fun x => δ0 < tail x)
  have hbad_le : δ0 * J ^ 2 * ∑ x ∈ bad, marginalMass μ π x ≤ globalVar μ S := by
    rw [Finset.mul_sum]
    calc ∑ x ∈ bad, δ0 * J ^ 2 * marginalMass μ π x
        ≤ ∑ x ∈ bad, marginalMass μ π x * condVar μ π S x :=
          Finset.sum_le_sum fun x hx => by
            by_cases hν : marginalMass μ π x = 0
            · simp [hν]
            · have hν_pos : 0 < marginalMass μ π x :=
                lt_of_le_of_ne (marginalMass_nonneg hμ π x) (Ne.symm hν)
              have h1 : δ0 * J ^ 2 ≤ condVar μ π S x :=
                (le_div_iff₀ (pow_pos hJ 2)).mp
                  ((Finset.mem_filter.mp hx).2.le.trans (cond_chebyshev_le hμ π S hν_pos hJ))
              linarith [mul_le_mul_of_nonneg_left h1 hν_pos.le]
      _ ≤ ∑ x : κ, marginalMass μ π x * condVar μ π S x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ =>
            mul_nonneg (marginalMass_nonneg hμ π x)
              (div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (sq_nonneg _))
                (marginalMass_nonneg hμ π x))
      _ ≤ globalVar μ S := expected_condVar_le_globalVar hμ π S
  have hbad_mass : ∑ x ∈ bad, marginalMass μ π x ≤ η := by
    nlinarith [mul_pos hδ0 (pow_pos hJ 2)]
  have hsplit : ∑ x ∈ Finset.univ.filter (fun x => tail x ≤ δ0), marginalMass μ π x +
      ∑ x ∈ bad, marginalMass μ π x = 1 := by
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => tail x ≤ δ0)
      (marginalMass μ π)
    rw [marginalMass_sum_eq_one hsum π] at h
    have hbad : Finset.univ.filter (fun x => ¬ tail x ≤ δ0) = bad := by
      ext x; simp [bad, not_le]
    rwa [hbad] at h
  linarith

/-- **`typical_parent_window_concentration_W`** with exact `J = √(Var(S) / (η * δ0))`. -/
theorem typical_parent_window_concentration_W {μ : ι → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hsum : ∑ i : ι, μ i = 1) (π : ι → κ) (S : ι → ℝ)
    {η δ0 : ℝ} (hη : 0 < η) (hδ0 : 0 < δ0) (hV : 0 < globalVar μ S) :
    let J := Real.sqrt (globalVar μ S / (η * δ0))
    let tail : κ → ℝ := fun x =>
      (∑ i ∈ Finset.univ.filter (fun i => π i = x ∧ J ≤ |S i - condMean μ π S x|), μ i) /
        marginalMass μ π x
    1 - η ≤ ∑ x ∈ Finset.univ.filter (fun x => tail x ≤ δ0), marginalMass μ π x := by
  intro J tail
  have hJ_pos : 0 < J := Real.sqrt_pos.mpr (div_pos hV (mul_pos hη hδ0))
  have hvar_eq : globalVar μ S = η * δ0 * J ^ 2 := by
    dsimp only [J]
    rw [Real.sq_sqrt (div_nonneg hV.le (mul_pos hη hδ0).le)]
    field_simp [hη.ne', hδ0.ne']
  exact typical_parent_window_concentration_of_bound hμ hsum π S hη hδ0 hJ_pos hvar_eq.le

end TotalVariance

/-! ## 2b. Exact Truncated Geometric Variance Bound (`Var(S_b) ≤ b * q0 / (1 - q0)^2`) -/

private lemma geom_weighted_sum1 {q0 : ℝ} (K : ℕ) :
    (1 - q0) ^ 2 * ∑ k : Fin K, (k.val : ℝ) * q0 ^ k.val =
      q0 * (1 - q0 ^ K) - (K : ℝ) * q0 ^ K * (1 - q0) := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [mul_add, ih]; push_cast; rw [pow_succ]; ring

private lemma geom_weighted_sum2 {q0 : ℝ} (K : ℕ) :
    (1 - q0) ^ 3 * ∑ k : Fin K, (k.val : ℝ) ^ 2 * q0 ^ k.val =
      q0 * (1 + q0) * (1 - q0 ^ K) -
        (K : ℝ) * q0 ^ K * (1 - q0) * ((K : ℝ) * (1 - q0) + 2 * q0) := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [mul_add, ih]; push_cast; rw [pow_succ]; ring

/-- Closed-form variance of a single truncated geometric variable on `Fin K`:
`Var(X_K) = q0 / (1 - q0)^2 - K^2 q0^K / (1 - q0^K)^2`. -/
theorem truncGeom_var_eq {q0 : ℝ} {K : ℕ} (hq0 : 0 < q0) (hq1 : q0 < 1) (hK : 1 ≤ K) :
    globalVar (geomStepProb q0 K) (fun k => (k.val : ℝ)) =
      q0 / (1 - q0) ^ 2 - (K : ℝ) ^ 2 * q0 ^ K / (1 - q0 ^ K) ^ 2 := by
  have h1 : 1 - q0 ≠ 0 := by linarith
  have h2 : 1 - q0 ^ K ≠ 0 := (one_sub_pow_pos hq0 hq1 (by omega)).ne'
  have hs1 : ∑ k : Fin K, (k.val : ℝ) * q0 ^ k.val =
      (q0 * (1 - q0 ^ K) - (K : ℝ) * q0 ^ K * (1 - q0)) / (1 - q0) ^ 2 :=
    eq_div_of_mul_eq (pow_ne_zero 2 h1) (by linarith [geom_weighted_sum1 (q0 := q0) K])
  have hs2 : ∑ k : Fin K, (k.val : ℝ) ^ 2 * q0 ^ k.val =
      (q0 * (1 + q0) * (1 - q0 ^ K) -
        (K : ℝ) * q0 ^ K * (1 - q0) * ((K : ℝ) * (1 - q0) + 2 * q0)) / (1 - q0) ^ 3 :=
    eq_div_of_mul_eq (pow_ne_zero 3 h1) (by linarith [geom_weighted_sum2 (q0 := q0) K])
  set m := globalMean (geomStepProb q0 K) (fun k => (k.val : ℝ))
  have hm_eq : m = q0 / (1 - q0) - (K : ℝ) * q0 ^ K / (1 - q0 ^ K) := by
    have hpull : m = ((1 - q0) / (1 - q0 ^ K)) * ∑ k : Fin K, (k.val : ℝ) * q0 ^ k.val := by
      dsimp only [m, globalMean, geomStepProb]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hpull, hs1]; field_simp [h1, h2]
  have hvar_sq : globalVar (geomStepProb q0 K) (fun k => (k.val : ℝ)) =
      (∑ k : Fin K, geomStepProb q0 K k * (k.val : ℝ) ^ 2) - m ^ 2 := by
    unfold globalVar
    have hexp : ∑ k : Fin K, geomStepProb q0 K k * ((k.val : ℝ) - m) ^ 2 =
        ∑ k : Fin K, (geomStepProb q0 K k * (k.val : ℝ) ^ 2 -
          2 * m * (geomStepProb q0 K k * (k.val : ℝ)) + geomStepProb q0 K k * m ^ 2) :=
      Finset.sum_congr rfl fun _ _ => by ring
    change ∑ k : Fin K, geomStepProb q0 K k * ((k.val : ℝ) - m) ^ 2 = _
    rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, geomStepProb_sum_eq_one hq0 hq1 hK]
    change _ - 2 * m * m + 1 * m ^ 2 = _
    ring
  have hmom2 : ∑ k : Fin K, geomStepProb q0 K k * (k.val : ℝ) ^ 2 =
      ((1 - q0) / (1 - q0 ^ K)) * ∑ k : Fin K, (k.val : ℝ) ^ 2 * q0 ^ k.val := by
    unfold geomStepProb; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hvar_sq, hmom2, hs2, hm_eq]; field_simp [h1, h2]; ring

/-- Universal single-step variance upper bound: `Var(X_K) ≤ q0 / (1 - q0)^2`. -/
theorem truncGeom_var_le {q0 : ℝ} {K : ℕ} (hq0 : 0 < q0) (hq1 : q0 < 1) (hK : 1 ≤ K) :
    globalVar (geomStepProb q0 K) (fun k => (k.val : ℝ)) ≤ q0 / (1 - q0) ^ 2 := by
  rw [truncGeom_var_eq hq0 hq1 hK]
  have hnn : 0 ≤ (K : ℝ) ^ 2 * q0 ^ K / (1 - q0 ^ K) ^ 2 :=
    div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hq0.le _)) (sq_nonneg _)
  linarith

private lemma prod_expect_coord {α : Type*} [Fintype α] {b : ℕ}
    (p : α → ℝ) (F : Fin b → α → ℝ) :
    ∑ w : Fin b → α, ∏ r : Fin b, (p (w r) * F r (w r)) =
      ∏ r : Fin b, ∑ a : α, p a * F r a :=
  (Fintype.prod_sum (fun r a => p a * F r a)).symm

private lemma prod_expect_single {α : Type*} [Fintype α] {b : ℕ}
    {p : α → ℝ} (hsum : ∑ a : α, p a = 1) (i : Fin b) (g : α → ℝ) :
    ∑ w : Fin b → α, (∏ r : Fin b, p (w r)) * g (w i) = ∑ a : α, p a * g a := by
  let F : Fin b → α → ℝ := fun r a => if r = i then g a else 1
  have hpt : ∀ w : Fin b → α, (∏ r : Fin b, p (w r)) * g (w i) =
      ∏ r : Fin b, (p (w r) * F r (w r)) := fun w => by
    rw [Finset.prod_mul_distrib]; congr 1; simp [F]
  simp_rw [hpt]
  rw [prod_expect_coord p F, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : ∏ r ∈ Finset.univ.erase i, ∑ a : α, p a * F r a = 1 :=
    Finset.prod_eq_one fun r hr => by simp [F, (Finset.mem_erase.mp hr).1, hsum]
  rw [hrest, mul_one]; simp [F]

private lemma prod_expect_pair_ne {α : Type*} [Fintype α] {b : ℕ}
    {p : α → ℝ} (hsum : ∑ a : α, p a = 1) {i j : Fin b} (hij : i ≠ j) (g : α → ℝ) :
    ∑ w : Fin b → α, (∏ r : Fin b, p (w r)) * (g (w i) * g (w j)) = (∑ a : α, p a * g a) ^ 2 := by
  let F : Fin b → α → ℝ := fun r a => if r = i ∨ r = j then g a else 1
  have hpt : ∀ w : Fin b → α, (∏ r : Fin b, p (w r)) * (g (w i) * g (w j)) =
      ∏ r : Fin b, (p (w r) * F r (w r)) := fun w => by
    rw [Finset.prod_mul_distrib]; congr 1
    rw [← Finset.mul_prod_erase Finset.univ (fun r => F r (w r)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun r => F r (w r))
        (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
    have h1 : ∏ r ∈ (Finset.univ.erase i).erase j, F r (w r) = 1 :=
      Finset.prod_eq_one fun r hr => by
        simp [F, (Finset.mem_erase.mp hr).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1]
    simp [F, h1]
  simp_rw [hpt]
  rw [prod_expect_coord p F,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
  have hrest : ∏ r ∈ (Finset.univ.erase i).erase j, ∑ a : α, p a * F r a = 1 :=
    Finset.prod_eq_one fun r hr => by
      simp [F, (Finset.mem_erase.mp hr).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1, hsum]
  rw [hrest, mul_one]
  simp only [F, true_or, or_true, ↓reduceIte, sq]

/-- Variance of a coordinate-sum under a product probability measure equals sum of variances. -/
theorem prod_sum_globalVar_eq {α : Type*} [Fintype α] {b : ℕ}
    {p : α → ℝ} (hsum : ∑ a : α, p a = 1) (f : α → ℝ) :
    globalVar (fun w : Fin b → α => ∏ i : Fin b, p (w i)) (fun w => ∑ i : Fin b, f (w i)) =
      (b : ℝ) * globalVar p f := by
  set μ := globalMean p f
  have hmean : globalMean (fun w : Fin b → α => ∏ i : Fin b, p (w i))
      (fun w => ∑ i : Fin b, f (w i)) = (b : ℝ) * μ := by
    unfold globalMean; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    simp_rw [prod_expect_single hsum _ f]; simp [μ, globalMean]
  have hcenter : ∑ a : α, p a * (f a - μ) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
    exact sub_self _
  unfold globalVar; rw [hmean]
  have hshift : ∀ w : Fin b → α, (∑ i : Fin b, f (w i)) - (b : ℝ) * μ =
      ∑ i : Fin b, (f (w i) - μ) := fun _ => by rw [Finset.sum_sub_distrib]; simp
  change ∑ w : Fin b → α, (∏ r : Fin b, p (w r)) * ((∑ i : Fin b, f (w i)) - (b : ℝ) * μ) ^ 2 =
    (b : ℝ) * globalVar p f
  have hrew : ∀ w : Fin b → α,
      (∏ r : Fin b, p (w r)) * ((∑ i : Fin b, f (w i)) - (b : ℝ) * μ) ^ 2 =
      ∑ i : Fin b, ∑ j : Fin b,
        (∏ r : Fin b, p (w r)) * ((f (w i) - μ) * (f (w j) - μ)) := fun w => by
    rw [hshift w, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  simp_rw [hrew]
  rw [Finset.sum_comm]
  calc ∑ i : Fin b, ∑ w : Fin b → α, ∑ j : Fin b,
          (∏ r : Fin b, p (w r)) * ((f (w i) - μ) * (f (w j) - μ))
      = ∑ i : Fin b, ∑ j : Fin b, ∑ w : Fin b → α,
          (∏ r : Fin b, p (w r)) * ((f (w i) - μ) * (f (w j) - μ)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : Fin b, ∑ j : Fin b, if i = j then globalVar p f else 0 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]
          have := prod_expect_single hsum i (fun a => (f a - μ) ^ 2)
          simpa [sq, globalVar, μ] using this
        · simp only [hij, ↓reduceIte]
          rw [prod_expect_pair_ne hsum hij (fun a => f a - μ), hcenter]; ring
    _ = ∑ _i : Fin b, globalVar p f := Finset.sum_congr rfl fun i _ => by simp
    _ = (b : ℝ) * globalVar p f := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- **Closed-form variance upper bound for `S_b`:** `Var(S_b) ≤ b * q0 / (1 - q0)^2`. -/
theorem geomWord_wordSum_var_le {q0 : ℝ} {K b : ℕ}
    (hq0 : 0 < q0) (hq1 : q0 < 1) (hK : 1 ≤ K) :
    globalVar (geomWordProb q0 K) (fun w : Fin b → Fin K => (wordSum w : ℝ)) ≤
      (b : ℝ) * (q0 / (1 - q0) ^ 2) := by
  have hfn : ∀ w : Fin b → Fin K,
      (wordSum w : ℝ) = (∑ i : Fin b, ((w i).val : ℝ)) + (b : ℝ) := fun w => by
    unfold wordSum; push_cast; rw [Finset.sum_add_distrib]; simp
  have hm : globalMean (geomWordProb q0 K) (fun w : Fin b → Fin K => (wordSum w : ℝ)) =
      globalMean (geomWordProb q0 K) (fun w : Fin b → Fin K => ∑ i : Fin b, ((w i).val : ℝ)) +
        (b : ℝ) := by
    unfold globalMean
    simp_rw [hfn, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      geomWordProb_sum_eq_one hq0 hq1 hK, one_mul]
  have hshift : globalVar (geomWordProb q0 K) (fun w : Fin b → Fin K => (wordSum w : ℝ)) =
      globalVar (geomWordProb q0 K) (fun w : Fin b → Fin K => ∑ i : Fin b, ((w i).val : ℝ)) := by
    unfold globalVar; rw [hm]
    refine Finset.sum_congr rfl fun w _ => by dsimp only; rw [hfn w]; ring
  rw [hshift]
  have hprod : geomWordProb q0 K = (fun w : Fin b → Fin K => ∏ i : Fin b, geomStepProb q0 K (w i)) :=
    funext (geomWordProb_eq_prod q0 K)
  have hvar := prod_sum_globalVar_eq (b := b) (geomStepProb_sum_eq_one hq0 hq1 hK) (fun k : Fin K => (k.val : ℝ))
  rw [hprod, hvar]
  exact mul_le_mul_of_nonneg_left (truncGeom_var_le hq0 hq1 hK) (Nat.cast_nonneg b)

/-- Concrete `q0 = 1/2` specialisation: `Var(S_b) ≤ 2 * b`. -/
theorem geomWord_wordSum_var_le_two_b {K b : ℕ} (hK : 1 ≤ K) :
    globalVar (geomWordProb (1 / 2 : ℝ) K) (fun w : Fin b → Fin K => (wordSum w : ℝ)) ≤
      2 * (b : ℝ) := by
  have h := geomWord_wordSum_var_le (q0 := (1 / 2 : ℝ)) (K := K) (b := b)
    (by norm_num) (by norm_num) hK
  norm_num at h; linarith

/-! ## 3. Exact Concave-Derivative Two-Map `L^q` Inequality (`q ∈ (1, 2]`) -/

/-- Subadditivity of `x ↦ x ^ r` on `[0, ∞)` for `0 < r ≤ 1`. -/
theorem rpow_add_le_add_rpow {u v r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (u + v) ^ r ≤ u ^ r + v ^ r := by
  by_cases huv : u + v = 0
  · simp [show u = 0 by linarith, show v = 0 by linarith, Real.zero_rpow hr0.ne']
  · have hpos : 0 < u + v := lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm huv)
    have h1 := Real.self_le_rpow_of_le_one (div_nonneg hu hpos.le)
      ((div_le_one hpos).mpr (by linarith)) hr1
    have h2 := Real.self_le_rpow_of_le_one (div_nonneg hv hpos.le)
      ((div_le_one hpos).mpr (by linarith)) hr1
    have hsum : 1 ≤ u ^ r / (u + v) ^ r + v ^ r / (u + v) ^ r := by
      rw [← Real.div_rpow hu hpos.le, ← Real.div_rpow hv hpos.le]
      linarith [show u / (u + v) + v / (u + v) = 1 by field_simp [hpos.ne']]
    rw [← add_div, one_le_div (Real.rpow_pos_of_pos hpos r)] at hsum
    exact hsum

/-- **Sharp concave-derivative two-map `L^q` inequality (`q ∈ (1, 2]`):**
`(u + v) ^ q ≤ u ^ q + v ^ q + q * u ^ (q - 1) * v`, with exact equality at `q = 2`. -/
theorem rpow_add_le_of_one_lt_le_two {u v q : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hq1 : 1 < q) (hq2 : q ≤ 2) :
    (u + v) ^ q ≤ u ^ q + v ^ q + q * u ^ (q - 1) * v := by
  have hq0 : 0 < q := by linarith
  have hqm1_pos : 0 < q - 1 := by linarith
  have hqm1_le : q - 1 ≤ 1 := by linarith
  let g : ℝ → ℝ := fun t => u ^ q + t ^ q + q * u ^ (q - 1) * t - (u + t) ^ q
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    ((continuousOn_const.add (Real.continuous_rpow_const hq0.le).continuousOn).add
      (continuousOn_const.mul continuousOn_id)).sub
      ((Real.continuous_rpow_const hq0.le).comp (continuous_const.add continuous_id)).continuousOn
  have hg_deriv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt g (q * (u ^ (q - 1) + t ^ (q - 1) - (u + t) ^ (q - 1))) t := by
    intro t ht
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := ht
    have hut_pos : 0 < u + t := by linarith
    have d1 : HasDerivAt (fun _ : ℝ => u ^ q) 0 t := hasDerivAt_const t _
    have d2 : HasDerivAt (fun x : ℝ => x ^ q) (q * t ^ (q - 1)) t := by
      simpa using Real.hasDerivAt_rpow_const (p := q) (x := t) (Or.inl ht_pos.ne')
    have d3 : HasDerivAt (fun x : ℝ => q * u ^ (q - 1) * x) (q * u ^ (q - 1)) t := by
      simpa using (hasDerivAt_id t).const_mul (q * u ^ (q - 1))
    have d4 : HasDerivAt (fun x : ℝ => (u + x) ^ q) (q * (u + t) ^ (q - 1)) t := by
      have hlin : HasDerivAt (fun x : ℝ => u + x) 1 t := by
        simpa using (hasDerivAt_id t).const_add u
      have hrp : HasDerivAt (fun y : ℝ => y ^ q) (q * (u + t) ^ (q - 1)) (u + t) := by
        simpa using Real.hasDerivAt_rpow_const (p := q) (x := u + t) (Or.inl hut_pos.ne')
      have hcomp := hrp.comp t hlin
      rw [mul_one] at hcomp
      exact hcomp
    convert ((d1.add d2).add d3).sub d4 using 1; ring
  have hg_mono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_cont
      (fun t ht => (hg_deriv t ht).differentiableAt.differentiableWithinAt) fun t ht => by
        rw [(hg_deriv t ht).deriv]
        rw [interior_Ici] at ht
        exact mul_nonneg hq0.le (by linarith [rpow_add_le_add_rpow hu ht.le hqm1_pos hqm1_le])
  have hle : g 0 ≤ g v := hg_mono (Set.mem_Ici.mpr le_rfl) hv hv
  have hg0 : g 0 = 0 := by simp [g, Real.zero_rpow hq0.ne']
  rw [hg0] at hle; dsimp only [g] at hle; linarith

/-- Exact equality in `rpow_add_le_of_one_lt_le_two` at `q = 2`. -/
theorem rpow_add_eq_at_two (u v : ℝ) :
    (u + v) ^ (2 : ℝ) = u ^ (2 : ℝ) + v ^ (2 : ℝ) + (2 : ℝ) * u ^ ((2 : ℝ) - 1) * v := by
  norm_num [Real.rpow_natCast]; ring

end CollatzAnalytic.KrasikovConditionalSumTiltingAndCarryCapacityBase

/- APAF Bioinformatics | KrasikovConditionalSumTiltingAndCarryCapacityBase.lean | Approved | 2026-12-28 -/
