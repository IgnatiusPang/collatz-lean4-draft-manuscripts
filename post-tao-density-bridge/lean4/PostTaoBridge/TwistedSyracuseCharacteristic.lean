/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import PostTaoBridge.SyracuseKLRegularity
import PostTaoBridge.OrliczGreenTauberianBridge
import PostTaoBridge.SyracuseMutualInfoCriteria

/-!
# Campaign 15 Phase 4B: Twisted Syracuse Characteristic Function, Discrete Gaussian Gibbs Bound, & Weighted Fourier Criteria

Formalises the analytical core of Track 4B.1 without smuggled hypotheses or circular wrappers:

1. **`twisted_geometric_characteristic_modulus_and_gaussian_decay`:**
   - Infinite geometric series identity `∑' b : ℕ, ((1 / 2) * exp(θ * I)) ^ (b + 1) = twistedStepChar θ`;
   - Exact squared modulus identity `‖twistedStepChar θ‖ ^ 2 = 1 / (5 - 4 * cos θ)` for all `θ : ℝ`;
   - Sub-Gaussian frequency decay on `|θ| ≤ π`:
     `‖twistedStepChar θ‖ ^ 2 ≤ 1 / (1 + (8 / π^2) * θ^2) ≤ exp(-((8 / (9 * π^2)) * θ^2))`.
2. **`slice_halving_gibbs_gaussian_entropy_bound`:**
   - Elementary shell-free `Finset` discrete Gaussian partition bound
     `∑_{a ∈ F} exp(-((a - 2s)^2) / (4 * V * s)) ≤ (8 * √V + 8) * √s` for all `1 ≤ s`, `0 < V`, and `F : Finset ℕ`;
   - Exact mass-proportional Gibbs entropy inequality: whenever `M_F = ∑_{a ∈ F} q_F(a) ≤ 1` and
     `∑_{a ∈ F} q_F(a) * (a - 2s)^2 ≤ V * s`,
     `syrSliceEntropyA s F p ≤ (M_F / 2) * log s + (log(8 * √V + 8) + 1 / 4 + 1 / exp 1)`.
3. **`dft_parseval_and_weighted_fourier_tier3b_criteria`:**
   - Exact finite-`M` discrete Fourier Parseval identity
     `(1 / M) * ∑_{r < M} ‖sliceDFT M c r‖ ^ 2 = ∑_{a < M} (c a) ^ 2`;
   - Constant-insensitive weighted Fourier `L^2` collision bound (`≤ C₃ * M_F / √s` for *any* `C₃ > 0`)
     cancelling `(M_F / 2) * log s` to yield uniform `s`-independent bounds on both `syrSliceMI s F p`
     and the conditional-density `L log L` Orlicz slice integral.
-/

namespace PostTaoBridge.TwistedSyracuseCharacteristic

open scoped BigOperators Classical
open Real Complex
open PostTaoBridge.SyracuseKLRegularity
open PostTaoBridge.SyracuseMutualInfoCriteria

/-! ## 1. Twisted Geometric Step Characteristic & Sub-Gaussian Frequency Decay -/

/-- Single-step geometric halving characteristic `((1 / 2) * exp(θ * I)) / (1 - (1 / 2) * exp(θ * I))`. -/
noncomputable def twistedStepChar (θ : ℝ) : ℂ :=
  ((1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
    (1 - (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

/-- Finite-`M` discrete Fourier transform of a real halving-sum profile `c : ℕ → ℝ`. -/
noncomputable def sliceDFT (M : ℕ) (c : ℕ → ℝ) (r : ℕ) : ℂ :=
  ∑ a ∈ Finset.range M,
    (c a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((a * r : ℕ) : ℂ) / (M : ℂ))

/-- Explicit `s`-independent constant from the discrete Gaussian Gibbs inequality at variance scale `V`. -/
noncomputable def gibbsGaussianConst (V : ℝ) : ℝ :=
  Real.log (8 * Real.sqrt V + 8) + 1 / 4 + 1 / Real.exp 1

private lemma twistChar_normSq_two_sub_exp (θ : ℝ) :
    Complex.normSq (2 - Complex.exp ((θ : ℂ) * Complex.I)) = 5 - 4 * Real.cos θ := by
  set e : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hre : (2 - e).re = 2 - Real.cos θ := by
    simp [e, Complex.exp_ofReal_mul_I_re]
  have him : (2 - e).im = -Real.sin θ := by
    simp [e, Complex.exp_ofReal_mul_I_im]
  rw [Complex.normSq_apply, hre, him]
  have htrig := Real.cos_sq_add_sin_sq θ
  nlinarith [htrig]

private lemma twistChar_eq_div_two_sub (θ : ℝ) :
    twistedStepChar θ =
      Complex.exp ((θ : ℂ) * Complex.I) / (2 - Complex.exp ((θ : ℂ) * Complex.I)) := by
  set e : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hnsq : 0 < Complex.normSq (2 - e) := by
    rw [twistChar_normSq_two_sub_exp]
    linarith [Real.cos_le_one θ]
  have h2e_ne : 2 - e ≠ 0 := fun h0 => by rw [h0, map_zero] at hnsq; linarith
  have h1e_ne : 1 - (1 / 2 : ℂ) * e ≠ 0 := by
    intro h0
    apply h2e_ne
    linear_combination 2 * h0
  unfold twistedStepChar
  dsimp only [e]
  rw [div_eq_div_iff h1e_ne h2e_ne]
  ring

/-- **Principal Declaration 1 (`twisted_geometric_characteristic_modulus_and_gaussian_decay`):**
1. Convergent geometric series: `∑' b : ℕ, ((1 / 2) * exp(θ * I)) ^ (b + 1) = twistedStepChar θ`.
2. Exact squared modulus: `‖twistedStepChar θ‖ ^ 2 = 1 / (5 - 4 * cos θ)` for all `θ : ℝ`.
3. Sub-Gaussian decay on `[-π, π]`: whenever `|θ| ≤ π`,
   `‖twistedStepChar θ‖ ^ 2 ≤ 1 / (1 + (8 / π^2) * θ^2) ∧ 1 / (1 + (8 / π^2) * θ^2) ≤ exp(-((8 / (9 * π^2)) * θ^2))`. -/
theorem twisted_geometric_characteristic_modulus_and_gaussian_decay :
    (∀ θ : ℝ,
      (∑' b : ℕ, ((1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (b + 1)) =
        twistedStepChar θ) ∧
    (∀ θ : ℝ, ‖twistedStepChar θ‖ ^ 2 = 1 / (5 - 4 * Real.cos θ)) ∧
    (∀ θ : ℝ, |θ| ≤ Real.pi →
      ‖twistedStepChar θ‖ ^ 2 ≤ 1 / (1 + (8 / Real.pi ^ 2) * θ ^ 2) ∧
        1 / (1 + (8 / Real.pi ^ 2) * θ ^ 2) ≤
          Real.exp (-((8 / (9 * Real.pi ^ 2)) * θ ^ 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro θ
    set z : ℂ := (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hz_norm : ‖z‖ < 1 := by
      dsimp [z]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
      norm_num
    have hpow : (fun b : ℕ => z ^ (b + 1)) = fun b : ℕ => z * z ^ b := by
      ext b; rw [pow_succ']
    rw [hpow, tsum_mul_left, tsum_geometric_of_norm_lt_one hz_norm, ← div_eq_mul_inv]
    rfl
  · intro θ
    rw [twistChar_eq_div_two_sub θ, norm_div, div_pow, Complex.norm_exp_ofReal_mul_I, one_pow,
      ← Complex.normSq_eq_norm_sq, twistChar_normSq_two_sub_exp]
  · intro θ hθ
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hmod : ‖twistedStepChar θ‖ ^ 2 = 1 / (5 - 4 * Real.cos θ) := by
      rw [twistChar_eq_div_two_sub θ, norm_div, div_pow, Complex.norm_exp_ofReal_mul_I, one_pow,
        ← Complex.normSq_eq_norm_sq, twistChar_normSq_two_sub_exp]
    set x : ℝ := |θ| / 2
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    have hx_hi : x ≤ Real.pi / 2 := by dsimp [x]; linarith
    have hjord : 2 / Real.pi * x ≤ Real.sin x := Real.mul_le_sin hx0 hx_hi
    have hjord_sq : (2 / Real.pi * x) ^ 2 ≤ Real.sin x ^ 2 :=
      pow_le_pow_left₀ (by positivity) hjord 2
    have hlhs_sq : (2 / Real.pi * x) ^ 2 = θ ^ 2 / Real.pi ^ 2 := by
      dsimp [x]
      have habs : |θ| ^ 2 = θ ^ 2 := sq_abs θ
      field_simp [hpi_pos.ne']
      linarith [habs]
    have hcos_id : 1 - Real.cos θ = 2 * Real.sin x ^ 2 := by
      have hc1 : Real.cos θ = Real.cos |θ| := (Real.cos_abs θ).symm
      have hc2 : |θ| = 2 * x := by dsimp [x]; ring
      rw [hc1, hc2, Real.cos_two_mul, Real.cos_sq']
      ring
    have h5_ge : 1 + (8 / Real.pi ^ 2) * θ ^ 2 ≤ 5 - 4 * Real.cos θ := by
      have h1 : 5 - 4 * Real.cos θ = 1 + 4 * (1 - Real.cos θ) := by ring
      have h2 : (8 / Real.pi ^ 2) * θ ^ 2 = 8 * (θ ^ 2 / Real.pi ^ 2) := by ring
      rw [h1, hcos_id, h2]
      linarith [hjord_sq, hlhs_sq]
    set u : ℝ := (8 / Real.pi ^ 2) * θ ^ 2
    have hu_nn : 0 ≤ u := by dsimp [u]; positivity
    have h1u_pos : 0 < 1 + u := by linarith
    have hrat_le : ‖twistedStepChar θ‖ ^ 2 ≤ 1 / (1 + u) := by
      rw [hmod]
      exact one_div_le_one_div_of_le h1u_pos h5_ge
    have hth_sq : θ ^ 2 ≤ Real.pi ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg θ) hθ 2
    have hu_le8 : u ≤ 8 := by
      dsimp [u]
      have hdiv_le : θ ^ 2 / Real.pi ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hth_sq
      have heq : (8 / Real.pi ^ 2) * θ ^ 2 = 8 * (θ ^ 2 / Real.pi ^ 2) := by ring
      linarith
    have hlog_ub : Real.log (1 / (1 + u)) ≤ -((8 / (9 * Real.pi ^ 2)) * θ ^ 2) := by
      have hinv_pos : 0 < 1 / (1 + u) := by positivity
      have h1 := Real.log_le_sub_one_of_pos hinv_pos
      have hsub : 1 / (1 + u) - 1 = -(u / (1 + u)) := by field_simp [h1u_pos.ne']; ring
      have h9 : u / 9 ≤ u / (1 + u) := div_le_div_of_nonneg_left hu_nn h1u_pos (by linarith)
      have hneg9 : -(u / (1 + u)) ≤ -(u / 9) := neg_le_neg h9
      have hu9_eq : -(u / 9) = -((8 / (9 * Real.pi ^ 2)) * θ ^ 2) := by dsimp [u]; ring
      linarith
    have hexp_le : 1 / (1 + u) ≤ Real.exp (-((8 / (9 * Real.pi ^ 2)) * θ ^ 2)) := by
      have he := Real.exp_le_exp.mpr hlog_ub
      rwa [Real.exp_log (by positivity)] at he
    exact ⟨hrat_le, hexp_le⟩

/-! ## 2. Shell-Free Discrete Gaussian Sum & Mass-Proportional Gibbs Entropy Bound -/

private lemma twistChar_nat_le_sq (b : ℕ) : (b : ℝ) ≤ (b : ℝ) ^ 2 := by
  rcases b with _ | k
  · simp
  · have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    nlinarith

private lemma twistChar_geom_half_sum_le_two (K : ℕ) :
    (∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k) ≤ 2 := by
  have hid : ∀ n : ℕ, (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k) = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    intro n; induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ']; ring
  rw [hid K]; have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
  linarith

private lemma twistChar_gaussian_finset_sum_bound (s : ℕ) (V : ℝ) (F : Finset ℕ)
    (hs : 1 ≤ s) (hV : 0 < V) :
    (∑ a ∈ F, Real.exp (-(((a : ℝ) - 2 * (s : ℝ)) ^ 2) / (4 * V * (s : ℝ)))) ≤
      (8 * Real.sqrt V + 8) * Real.sqrt (s : ℝ) := by
  have hs_posR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have h4Vs_pos : 0 < 4 * V * (s : ℝ) := by positivity
  set σ : ℝ := Real.sqrt (4 * V * (s : ℝ))
  have hσ_sq : σ ^ 2 = 4 * V * (s : ℝ) := Real.sq_sqrt h4Vs_pos.le
  set L : ℕ := Nat.ceil σ + 1
  have hL_pos : 1 ≤ L := by omega
  have hσ_le_L : σ ≤ (L : ℝ) := by
    have hc : σ ≤ (Nat.ceil σ : ℝ) := Nat.le_ceil σ
    dsimp [L]; push_cast; linarith
  let shellIdx : ℕ → ℕ := fun a => Int.natAbs ((a : ℤ) - 2 * (s : ℤ)) / L
  have hpt : ∀ a : ℕ,
      Real.exp (-(((a : ℝ) - 2 * (s : ℝ)) ^ 2) / (4 * V * (s : ℝ))) ≤
        (1 / 2 : ℝ) ^ shellIdx a := by
    intro a
    set b := shellIdx a
    have hbL_le : b * L ≤ Int.natAbs ((a : ℤ) - 2 * (s : ℤ)) := by
      dsimp [b, shellIdx]
      rw [mul_comm]
      exact Nat.mul_div_le _ L
    have hbL_R : (b : ℝ) * (L : ℝ) ≤ |(a : ℝ) - 2 * (s : ℝ)| := by
      have hcast : ((b * L : ℕ) : ℝ) ≤ ((Int.natAbs ((a : ℤ) - 2 * (s : ℤ)) : ℕ) : ℝ) := by
        exact_mod_cast hbL_le
      have habs : ((Int.natAbs ((a : ℤ) - 2 * (s : ℤ)) : ℕ) : ℝ) = |(a : ℝ) - 2 * (s : ℝ)| := by
        have hZ : (((Int.natAbs ((a : ℤ) - 2 * (s : ℤ)) : ℕ) : ℤ) : ℝ) =
            |(((a : ℤ) - 2 * (s : ℤ) : ℤ) : ℝ)| := by
          rw [← Int.cast_abs, Int.natCast_natAbs]
        simp only [Int.cast_natCast, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hZ
        exact hZ
      push_cast at hcast
      linarith
    have hbσ : (b : ℝ) * σ ≤ |(a : ℝ) - 2 * (s : ℝ)| :=
      le_trans (mul_le_mul_of_nonneg_left hσ_le_L (Nat.cast_nonneg b)) hbL_R
    have hsq_le : ((b : ℝ) * σ) ^ 2 ≤ ((a : ℝ) - 2 * (s : ℝ)) ^ 2 := by
      rw [← sq_abs ((a : ℝ) - 2 * (s : ℝ))]
      exact pow_le_pow_left₀ (by positivity) hbσ 2
    have hb_sq_div : (b : ℝ) ^ 2 ≤ ((a : ℝ) - 2 * (s : ℝ)) ^ 2 / (4 * V * (s : ℝ)) := by
      rw [le_div_iff₀ h4Vs_pos]
      calc (b : ℝ) ^ 2 * (4 * V * (s : ℝ))
          = (b : ℝ) ^ 2 * σ ^ 2 := by rw [hσ_sq]
        _ = ((b : ℝ) * σ) ^ 2 := by ring
        _ ≤ ((a : ℝ) - 2 * (s : ℝ)) ^ 2 := hsq_le
    have hb_le_div : (b : ℝ) ≤ ((a : ℝ) - 2 * (s : ℝ)) ^ 2 / (4 * V * (s : ℝ)) :=
      (twistChar_nat_le_sq b).trans hb_sq_div
    have hexp_le : Real.exp (-(((a : ℝ) - 2 * (s : ℝ)) ^ 2) / (4 * V * (s : ℝ))) ≤
        Real.exp (-(b : ℝ)) := by
      rw [neg_div]
      exact Real.exp_le_exp.mpr (neg_le_neg hb_le_div)
    have hexp1_inv : Real.exp (-1) ≤ 1 / 2 := by
      have h2_le : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      rw [Real.exp_neg]
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h2_le
      simpa [one_div] using this
    have hexp_b : Real.exp (-(b : ℝ)) ≤ (1 / 2 : ℝ) ^ b := by
      have heq : Real.exp (-(b : ℝ)) = (Real.exp (-1)) ^ b := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [heq]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) hexp1_inv b
    exact hexp_le.trans hexp_b
  set K := F.sup shellIdx + 1
  let fib : ℕ → Finset ℕ := fun k => F.filter (fun a => shellIdx a = k)
  have hfib_card : ∀ k : ℕ, (fib k).card ≤ 2 * L := by
    intro k
    let I_hi := Finset.Ico (2 * s + k * L) (2 * s + (k + 1) * L)
    let I_lo := Finset.Ico (2 * s + 1 - (k + 1) * L) (2 * s + 1 - k * L)
    have hsub : fib k ⊆ I_hi ∪ I_lo := by
      intro a ha
      rw [Finset.mem_filter] at ha
      set d := Int.natAbs ((a : ℤ) - 2 * (s : ℤ))
      have hd_div : d / L = k := ha.2
      have hd_eq : d = if 2 * s ≤ a then a - 2 * s else 2 * s - a := by
        dsimp [d]; split_ifs <;> omega
      have hd_lo : k * L ≤ d := by
        have hdm := Nat.div_add_mod d L; rw [hd_div, mul_comm] at hdm; omega
      have hd_hi : d < k * L + L := by
        have hdm := Nat.div_add_mod d L; have hrm := Nat.mod_lt d hL_pos
        rw [hd_div, mul_comm] at hdm; omega
      rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico, add_one_mul]
      by_cases hge : 2 * s ≤ a
      · simp only [hge, ↓reduceIte] at hd_eq; left; omega
      · simp only [hge, ↓reduceIte] at hd_eq; right; omega
    calc (fib k).card ≤ (I_hi ∪ I_lo).card := Finset.card_le_card hsub
      _ ≤ I_hi.card + I_lo.card := Finset.card_union_le _ _
      _ ≤ L + L := by
          simp only [I_hi, I_lo, Nat.card_Ico]
          have := add_one_mul k L
          omega
      _ = 2 * L := by omega
  have hpart : F = (Finset.range K).biUnion fib := by
    ext a
    simp only [fib, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    refine ⟨fun ha => ⟨shellIdx a, ?_, ha, rfl⟩, fun ⟨_, _, ha, _⟩ => ha⟩
    have hle : shellIdx a ≤ F.sup shellIdx := Finset.le_sup ha
    dsimp [K]; omega
  have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint fib := by
    intro i _ j _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hsum_step1 : (∑ a ∈ F, Real.exp (-(((a : ℝ) - 2 * (s : ℝ)) ^ 2) / (4 * V * (s : ℝ)))) ≤
      ∑ a ∈ F, (1 / 2 : ℝ) ^ shellIdx a := Finset.sum_le_sum fun a _ => hpt a
  have hsum_step2 : (∑ a ∈ F, (1 / 2 : ℝ) ^ shellIdx a) ≤ 4 * (L : ℝ) := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion hdisj]
    have hfib_sum : ∀ k ∈ Finset.range K,
        (∑ a ∈ fib k, (1 / 2 : ℝ) ^ shellIdx a) ≤ (2 * (L : ℝ)) * (1 / 2 : ℝ) ^ k := by
      intro k _
      have hcongr : (∑ a ∈ fib k, (1 / 2 : ℝ) ^ shellIdx a) =
          ((fib k).card : ℝ) * (1 / 2 : ℝ) ^ k := by
        have hc : ∀ a ∈ fib k, (1 / 2 : ℝ) ^ shellIdx a = (1 / 2 : ℝ) ^ k := fun a ha => by
          rw [(Finset.mem_filter.mp ha).2]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
      rw [hcongr]
      have hcardR : ((fib k).card : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hfib_card k
      exact mul_le_mul_of_nonneg_right hcardR (by positivity)
    calc (∑ k ∈ Finset.range K, ∑ a ∈ fib k, (1 / 2 : ℝ) ^ shellIdx a)
        ≤ ∑ k ∈ Finset.range K, (2 * (L : ℝ)) * (1 / 2 : ℝ) ^ k := Finset.sum_le_sum hfib_sum
      _ = (2 * (L : ℝ)) * ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * (L : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left (twistChar_geom_half_sum_le_two K) (by positivity)
      _ = 4 * (L : ℝ) := by ring
  have hL_ub : (L : ℝ) ≤ (2 * Real.sqrt V + 2) * Real.sqrt (s : ℝ) := by
    have hceil_lt : (Nat.ceil σ : ℝ) < σ + 1 := Nat.ceil_lt_add_one (Real.sqrt_pos.mpr h4Vs_pos).le
    have hσ_split : σ = 2 * Real.sqrt V * Real.sqrt (s : ℝ) := by
      dsimp [σ]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by norm_num]
    have h1_le_sq : (1 : ℝ) ≤ Real.sqrt (s : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hs_posR.le]
      norm_num; exact hs
    dsimp [L]; push_cast
    linarith
  linarith

/-- **Principal Declaration 2 (`slice_halving_gibbs_gaussian_entropy_bound`):**
1. **Shell-Free Discrete Gaussian Partition Bound:** For all `1 ≤ s`, `0 < V`, and `F : Finset ℕ`,
   `∑_{a ∈ F} exp(-((a - 2s)^2) / (4 * V * s)) ≤ (8 * √V + 8) * √s`.
2. **Mass-Proportional Gibbs Entropy Bound:** For any non-negative `p : ℕ → ZMod (3^s) → ℝ` with
   `M_F := ∑_{a ∈ F} syrSliceQ s F p a ≤ 1` and `∑_{a ∈ F} syrSliceQ s F p a * (a - 2s)^2 ≤ V * s`,
   `syrSliceEntropyA s F p ≤ (M_F / 2) * log s + gibbsGaussianConst V`. -/
theorem slice_halving_gibbs_gaussian_entropy_bound :
    (∀ (s : ℕ) (V : ℝ) (F : Finset ℕ), 1 ≤ s → 0 < V →
      (∑ a ∈ F, Real.exp (-(((a : ℝ) - 2 * (s : ℝ)) ^ 2) / (4 * V * (s : ℝ)))) ≤
        (8 * Real.sqrt V + 8) * Real.sqrt (s : ℝ)) ∧
    (∀ (s : ℕ) (V : ℝ) (F : Finset ℕ) (p : ℕ → ZMod (3 ^ s) → ℝ),
      1 ≤ s → 0 < V →
      (∀ a ∈ F, ∀ w, 0 ≤ p a w) →
      let M_F := ∑ a ∈ F, syrSliceQ s F p a
      M_F ≤ 1 →
      (∑ a ∈ F, syrSliceQ s F p a * ((a : ℝ) - 2 * (s : ℝ)) ^ 2) ≤ V * (s : ℝ) →
      syrSliceEntropyA s F p ≤ (M_F / 2) * Real.log (s : ℝ) + gibbsGaussianConst V) := by
  refine ⟨twistChar_gaussian_finset_sum_bound, ?_⟩
  intro s V F p hs hV hp_nn M_F hM_le1 hvar
  have : NeZero (3 ^ s) := ⟨pow_ne_zero s (by decide)⟩
  have hs_posR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hlog_s_nn : 0 ≤ Real.log (s : ℝ) := Real.log_nonneg (by exact_mod_cast hs)
  have h8_gt1 : 1 < 8 * Real.sqrt V + 8 := by linarith [Real.sqrt_nonneg V]
  have hC_pos : 0 < gibbsGaussianConst V := by
    unfold gibbsGaussianConst
    have := Real.log_pos h8_gt1
    positivity
  have hq_nn : ∀ a ∈ F, 0 ≤ syrSliceQ s F p a := fun a ha =>
    Finset.sum_nonneg fun w _ => hp_nn a ha w
  have hM_nn : 0 ≤ M_F := Finset.sum_nonneg hq_nn
  by_cases hM0 : M_F = 0
  · have hq0_all : ∀ a ∈ F, syrSliceQ s F p a = 0 := fun a ha =>
      le_antisymm ((Finset.single_le_sum hq_nn ha).trans_eq hM0) (hq_nn a ha)
    have hent0 : syrSliceEntropyA s F p = 0 := by
      unfold syrSliceEntropyA
      rw [Finset.sum_eq_zero fun a ha => by simp [hq0_all a ha], neg_zero]
    rw [hent0, hM0, zero_div, zero_mul, zero_add]
    exact hC_pos.le
  · have hM_pos : 0 < M_F := lt_of_le_of_ne hM_nn (Ne.symm hM0)
    have hF_ne : F.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty; simp [M_F] at hM0
    let wt : ℕ → ℝ := fun a => Real.exp (-(((a : ℝ) - 2 * (s : ℝ)) ^ 2) / (4 * V * (s : ℝ)))
    set Z := ∑ a ∈ F, wt a
    have hZ_pos : 0 < Z := Finset.sum_pos (fun a _ => Real.exp_pos _) hF_ne
    have hZ_ub : Z ≤ (8 * Real.sqrt V + 8) * Real.sqrt (s : ℝ) :=
      twistChar_gaussian_finset_sum_bound s V F hs hV
    have hpt_gibbs : ∀ a ∈ F,
        -(if syrSliceQ s F p a = 0 then (0 : ℝ)
          else syrSliceQ s F p a * Real.log (syrSliceQ s F p a)) ≤
        syrSliceQ s F p a * (((a : ℝ) - 2 * (s : ℝ)) ^ 2 / (4 * V * (s : ℝ))) +
          syrSliceQ s F p a * Real.log Z -
          syrSliceQ s F p a * Real.log M_F +
          M_F * (wt a / Z) - syrSliceQ s F p a := by
      intro a ha
      set qa := syrSliceQ s F p a
      by_cases hqa0 : qa = 0
      · simp only [hqa0, ↓reduceIte, neg_zero, zero_mul, add_zero, sub_zero]
        have : 0 < wt a := Real.exp_pos _
        positivity
      · have hqa_pos : 0 < qa := lt_of_le_of_ne (hq_nn a ha) (Ne.symm hqa0)
        simp only [hqa0, ↓reduceIte]
        have hwt_pos : 0 < wt a := Real.exp_pos _
        have hrat_pos : 0 < (M_F * (wt a / Z)) / qa := by positivity
        have hkl := Real.log_le_sub_one_of_pos hrat_pos
        rw [Real.log_div (by positivity) hqa_pos.ne',
          Real.log_mul hM_pos.ne' (by positivity),
          Real.log_div hwt_pos.ne' hZ_pos.ne'] at hkl
        have hlog_wt : Real.log (wt a) = -(((a : ℝ) - 2 * (s : ℝ)) ^ 2 / (4 * V * (s : ℝ))) := by
          dsimp [wt]; rw [Real.log_exp]; ring
        rw [hlog_wt] at hkl
        have hmul := mul_le_mul_of_nonneg_left hkl hqa_pos.le
        have hrhs : qa * ((M_F * (wt a / Z)) / qa - 1) = M_F * (wt a / Z) - qa := by
          field_simp [hqa_pos.ne']
        linarith
    have hent_eq : syrSliceEntropyA s F p =
        ∑ a ∈ F, -(if syrSliceQ s F p a = 0 then (0 : ℝ)
          else syrSliceQ s F p a * Real.log (syrSliceQ s F p a)) := by
      unfold syrSliceEntropyA; rw [Finset.sum_neg_distrib]
    have hsum_g := Finset.sum_le_sum hpt_gibbs
    rw [← hent_eq] at hsum_g
    have hrhs_simp :
        (∑ a ∈ F,
          (syrSliceQ s F p a * (((a : ℝ) - 2 * (s : ℝ)) ^ 2 / (4 * V * (s : ℝ))) +
            syrSliceQ s F p a * Real.log Z - syrSliceQ s F p a * Real.log M_F +
            M_F * (wt a / Z) - syrSliceQ s F p a)) =
        (∑ a ∈ F, syrSliceQ s F p a * ((a : ℝ) - 2 * (s : ℝ)) ^ 2) / (4 * V * (s : ℝ)) +
          M_F * Real.log Z - M_F * Real.log M_F := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      have hwt_sum : (∑ a ∈ F, wt a / Z) = 1 := by
        rw [← Finset.sum_div]; exact div_self hZ_pos.ne'
      have hvar_div : (∑ a ∈ F, syrSliceQ s F p a * (((a : ℝ) - 2 * (s : ℝ)) ^ 2 / (4 * V * (s : ℝ)))) =
          (∑ a ∈ F, syrSliceQ s F p a * ((a : ℝ) - 2 * (s : ℝ)) ^ 2) / (4 * V * (s : ℝ)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hwt_sum, mul_one, hvar_div]
      dsimp [M_F]
      ring
    have hvar_term :
        (∑ a ∈ F, syrSliceQ s F p a * ((a : ℝ) - 2 * (s : ℝ)) ^ 2) / (4 * V * (s : ℝ)) ≤ 1 / 4 := by
      have h4Vs_pos : 0 < 4 * V * (s : ℝ) := by positivity
      rw [div_le_iff₀ h4Vs_pos]
      linarith
    have hZ_term : M_F * Real.log Z ≤
        (M_F / 2) * Real.log (s : ℝ) + Real.log (8 * Real.sqrt V + 8) := by
      have hlogZ : Real.log Z ≤ Real.log ((8 * Real.sqrt V + 8) * Real.sqrt (s : ℝ)) :=
        Real.log_le_log hZ_pos hZ_ub
      rw [Real.log_mul (by positivity) (Real.sqrt_pos.mpr hs_posR).ne',
        Real.log_sqrt hs_posR.le] at hlogZ
      have hm := mul_le_mul_of_nonneg_left hlogZ hM_pos.le
      have hc_pos : 0 < Real.log (8 * Real.sqrt V + 8) := Real.log_pos h8_gt1
      nlinarith
    have hM_term : -M_F * Real.log M_F ≤ 1 / Real.exp 1 := by
      have hrat_pos : 0 < (Real.exp 1)⁻¹ / M_F := by positivity
      have hkl := Real.log_le_sub_one_of_pos hrat_pos
      rw [Real.log_div (by positivity) hM_pos.ne', Real.log_inv, Real.log_exp] at hkl
      have hm := mul_le_mul_of_nonneg_left hkl hM_pos.le
      have hrhs : M_F * ((Real.exp 1)⁻¹ / M_F - 1) = 1 / Real.exp 1 - M_F := by
        field_simp [hM_pos.ne']
      linarith
    unfold gibbsGaussianConst
    linarith [hsum_g, hrhs_simp, hvar_term, hZ_term, hM_term]

/-! ## 3. Finite-`M` DFT Parseval Identity & Weighted Fourier `L^2` Criteria for Tier 3B -/

private lemma twistChar_dft_orthog (M a b : ℕ) (hM : 1 ≤ M) (ha : a < M) (hb : b < M) :
    (∑ r ∈ Finset.range M,
      Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ)) : ℂ) * (r : ℂ) / (M : ℂ))) =
      if a = b then (M : ℂ) else 0 := by
  by_cases hab : a = b
  · subst hab
    simp [Finset.sum_const, nsmul_eq_mul]
  · simp only [hab, ↓reduceIte]
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ)) : ℂ) / (M : ℂ))
    have hrew : ∀ r : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ)) : ℂ) * (r : ℂ) / (M : ℂ)) =
          ζ ^ r := fun r => by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    simp_rw [hrew]
    have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      dsimp [ζ] at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hk_eq : (((a : ℤ) - (b : ℤ)) : ℂ) = (k : ℂ) * (M : ℂ) := by
        apply mul_left_cancel₀ h2pi_ne
        calc (2 * Real.pi * Complex.I) * (((a : ℤ) - (b : ℤ)) : ℂ)
            = (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ)) : ℂ) / (M : ℂ)) * (M : ℂ) := by
              field_simp [hM_ne]
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) * (M : ℂ) := congrArg (· * (M : ℂ)) hk
          _ = (2 * Real.pi * Complex.I) * ((k : ℂ) * (M : ℂ)) := by ring
      have hkZ : (a : ℤ) - (b : ℤ) = k * (M : ℤ) := by exact_mod_cast hk_eq
      rcases lt_or_gt_of_ne (show k ≠ 0 by intro hk0; subst hk0; omega) with hk_neg | hk_pos
      · have : k * (M : ℤ) ≤ -(M : ℤ) := by nlinarith
        omega
      · have : (M : ℤ) ≤ k * (M : ℤ) := by nlinarith
        omega
    rw [geom_sum_eq hζ_ne1]
    have hζM : ζ ^ M = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have heq : (M : ℂ) * (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ)) : ℂ) / (M : ℂ)) =
          (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hM_ne]
      rw [heq, Complex.exp_int_mul_two_pi_mul_I]
    rw [hζM, sub_self, zero_div]

private lemma twistChar_dft_parseval (M : ℕ) (c : ℕ → ℝ) (hM : 1 ≤ M) :
    (1 / (M : ℝ)) * (∑ r ∈ Finset.range M, ‖sliceDFT M c r‖ ^ 2) =
      ∑ a ∈ Finset.range M, (c a) ^ 2 := by
  have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_neC : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hnorm_re : ∀ r : ℕ,
      (‖sliceDFT M c r‖ ^ 2 : ℝ) = (sliceDFT M c r * starRingEnd ℂ (sliceDFT M c r)).re := fun r => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp_rw [hnorm_re]
  rw [← Complex.re_sum]
  have hprod_sum :
      (∑ r ∈ Finset.range M, sliceDFT M c r * starRingEnd ℂ (sliceDFT M c r)) =
        ((M : ℂ) * ∑ a ∈ Finset.range M, ((c a : ℂ) ^ 2)) := by
    have hexpand : ∀ r : ℕ,
        sliceDFT M c r * starRingEnd ℂ (sliceDFT M c r) =
          ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
            (c a : ℂ) * (c b : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ)) : ℂ) * (r : ℂ) / (M : ℂ)) := by
      intro r
      unfold sliceDFT
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, Complex.conj_ofReal]
      have hconj_exp :
          starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((b * r : ℕ) : ℂ) / (M : ℂ))) =
            Complex.exp (-(2 * Real.pi * Complex.I * ((b * r : ℕ) : ℂ) / (M : ℂ))) := by
        set θ_br : ℝ := 2 * Real.pi * ((b * r : ℕ) : ℝ) / (M : ℝ)
        have harg : 2 * Real.pi * Complex.I * ((b * r : ℕ) : ℂ) / (M : ℂ) =
            (θ_br : ℂ) * Complex.I := by
          dsimp [θ_br]; push_cast; ring
        rw [harg, ← Complex.exp_conj]
        congr 1
        simp [Complex.conj_ofReal]
      rw [hconj_exp]
      have hexp_mul :
          Complex.exp (2 * Real.pi * Complex.I * ((a * r : ℕ) : ℂ) / (M : ℂ)) *
              Complex.exp (-(2 * Real.pi * Complex.I * ((b * r : ℕ) : ℂ) / (M : ℂ))) =
            Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ)) : ℂ) * (r : ℂ) / (M : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; field_simp [hM_neC]; ring
      calc ((c a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((a * r : ℕ) : ℂ) / (M : ℂ))) *
            ((c b : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * ((b * r : ℕ) : ℂ) / (M : ℂ))))
          = (c a : ℂ) * (c b : ℂ) *
              (Complex.exp (2 * Real.pi * Complex.I * ((a * r : ℕ) : ℂ) / (M : ℂ)) *
                Complex.exp (-(2 * Real.pi * Complex.I * ((b * r : ℕ) : ℂ) / (M : ℂ)))) := by ring
        _ = (c a : ℂ) * (c b : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ)) : ℂ) * (r : ℂ) / (M : ℂ)) := by
              rw [hexp_mul]
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hinner : ∀ a ∈ Finset.range M,
        (∑ r ∈ Finset.range M, ∑ b ∈ Finset.range M,
          (c a : ℂ) * (c b : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ)) : ℂ) * (r : ℂ) / (M : ℂ))) =
          (M : ℂ) * ((c a : ℂ) ^ 2) := by
      intro a ha
      rw [Finset.sum_comm]
      have hb_term : ∀ b ∈ Finset.range M,
          (∑ r ∈ Finset.range M,
            (c a : ℂ) * (c b : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ)) : ℂ) * (r : ℂ) / (M : ℂ))) =
            if a = b then (M : ℂ) * ((c a : ℂ) ^ 2) else 0 := by
        intro b hb
        rw [← Finset.mul_sum, twistChar_dft_orthog M a b hM
          (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)]
        by_cases hab : a = b
        · subst hab; simp; ring
        · simp [hab]
      rw [Finset.sum_congr rfl hb_term]
      simp [ha]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  rw [hprod_sum]
  have hcast_sum : ((M : ℂ) * ∑ a ∈ Finset.range M, ((c a : ℂ) ^ 2)) =
      (((M : ℝ) * ∑ a ∈ Finset.range M, (c a) ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast_sum, Complex.ofReal_re]
  field_simp [hM_posR.ne']

/-- **Principal Declaration 3 (`dft_parseval_and_weighted_fourier_tier3b_criteria`):**
1. **Exact Finite-`M` DFT Parseval Identity:** For all `1 ≤ M` and `c : ℕ → ℝ`,
   `(1 / M) * ∑_{r < M} ‖sliceDFT M c r‖ ^ 2 = ∑_{a < M} (c a) ^ 2`.
2. **Constant-Insensitive Weighted Fourier `L^2` -> Uniform Mutual Information & Orlicz Bound:**
   Whenever `F ⊆ Finset.range M` (`1 ≤ s`, `1 ≤ M`, `0 < V`, `0 < C₃`), `M_F = ∑_{a ∈ F} q_F(a) ≤ 1`,
   `∑_{a ∈ F} q_F(a) * (a - 2s)^2 ≤ V * s`, and the `π_F`-weighted Parseval collision integral obeys
   `∑_w (if π_F(w) = 0 then 0 else ((1 / M) * ∑_{r < M} ‖sliceDFT M (p_F · w) r‖^2) / π_F(w)) ≤ C₃ * M_F / √s`,
   both `syrSliceMI s F p` and the conditional-density `L log L` Orlicz slice integral are bounded by
   explicit `s`-independent constants. -/
theorem dft_parseval_and_weighted_fourier_tier3b_criteria :
    (∀ (M : ℕ) (c : ℕ → ℝ), 1 ≤ M →
      (1 / (M : ℝ)) * (∑ r ∈ Finset.range M, ‖sliceDFT M c r‖ ^ 2) =
        ∑ a ∈ Finset.range M, (c a) ^ 2) ∧
    (∀ (s M : ℕ) (V C₃ C_KL : ℝ) (F : Finset ℕ) (p : ℕ → ZMod (3 ^ s) → ℝ)
        (pi_s : ZMod (3 ^ s) → ℝ),
      1 ≤ s → 1 ≤ M → 0 < V → 0 < C₃ →
      F ⊆ Finset.range M →
      (∀ a ∈ F, ∀ w, 0 ≤ p a w) →
      (∀ w, syrSlicePi s F p w ≤ pi_s w) →
      syrUniformKL s pi_s ≤ C_KL →
      let M_F := ∑ a ∈ F, syrSliceQ s F p a
      M_F ≤ 1 →
      (∑ a ∈ F, syrSliceQ s F p a * ((a : ℝ) - 2 * (s : ℝ)) ^ 2) ≤ V * (s : ℝ) →
      (∑ w : ZMod (3 ^ s),
        if syrSlicePi s F p w = 0 then 0
        else ((1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
          ‖sliceDFT M (fun a => if a ∈ F then p a w else 0) r‖ ^ 2) / syrSlicePi s F p w) ≤
        C₃ * M_F / Real.sqrt (s : ℝ) →
      syrSliceMI s F p ≤ gibbsGaussianConst V + max 0 (Real.log C₃) ∧
        (∑ a ∈ F, syrSliceQ s F p a *
          ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
            let f := if syrSliceQ s F p a = 0 then 0 else (3 : ℝ) ^ s * p a w / syrSliceQ s F p a
            f * Real.log (1 + f))) ≤
          1 + C_KL + 1 / Real.exp 1 + gibbsGaussianConst V + max 0 (Real.log C₃)) := by
  refine ⟨twistChar_dft_parseval, ?_⟩
  intro s M V C₃ C_KL F p pi_s hs hM hV hC3 hFM hp_nn hpi_le hKL M_F hM_le1 hvar hfour
  have : NeZero (3 ^ s) := ⟨pow_ne_zero s (by decide)⟩
  have hs_posR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hsqrt_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs_posR
  have hq_nn : ∀ a ∈ F, 0 ≤ syrSliceQ s F p a := fun a ha =>
    Finset.sum_nonneg fun w _ => hp_nn a ha w
  have hM_nn : 0 ≤ M_F := Finset.sum_nonneg hq_nn
  have hcol_eq :
      syrWeightedCollision s F p =
        ∑ w : ZMod (3 ^ s),
          if syrSlicePi s F p w = 0 then 0
          else ((1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
            ‖sliceDFT M (fun a => if a ∈ F then p a w else 0) r‖ ^ 2) / syrSlicePi s F p w := by
    unfold syrWeightedCollision
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [twistChar_dft_parseval M (fun a => if a ∈ F then p a w else 0) hM]
    have hsq_eq : (∑ a ∈ Finset.range M, (if a ∈ F then p a w else 0) ^ 2) =
        ∑ a ∈ F, (p a w) ^ 2 := by
      have hite : ∀ a : ℕ, (if a ∈ F then p a w else 0) ^ 2 = if a ∈ F then (p a w) ^ 2 else 0 :=
        fun a => by split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_filter]
      congr 1; ext a
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun ha => ⟨hFM ha, ha⟩⟩
    rw [hsq_eq]
  have hmi_ub : syrSliceMI s F p ≤ gibbsGaussianConst V + max 0 (Real.log C₃) := by
    by_cases hM0 : M_F = 0
    · have hp0_all : ∀ a ∈ F, ∀ w, p a w = 0 := fun a ha w => by
        have hqa0 : syrSliceQ s F p a = 0 :=
          le_antisymm ((Finset.single_le_sum hq_nn ha).trans_eq hM0) (hq_nn a ha)
        exact le_antisymm
          ((Finset.single_le_sum (fun u _ => hp_nn a ha u) (Finset.mem_univ w)).trans_eq hqa0)
          (hp_nn a ha w)
      have hmi0 : syrSliceMI s F p = 0 := by
        unfold syrSliceMI
        exact Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun w _ => by simp [hp0_all a ha w]
      have h8_gt1 : 1 < 8 * Real.sqrt V + 8 := by linarith [Real.sqrt_nonneg V]
      have hC_pos : 0 < gibbsGaussianConst V := by
        unfold gibbsGaussianConst; have := Real.log_pos h8_gt1; positivity
      have hmax_nn : 0 ≤ max 0 (Real.log C₃) := le_max_left _ _
      linarith
    · have hM_pos : 0 < M_F := lt_of_le_of_ne hM_nn (Ne.symm hM0)
      obtain ⟨a₀, ha₀, w₀, hw₀_pos⟩ : ∃ a ∈ F, ∃ w : ZMod (3 ^ s), 0 < p a w := by
        by_contra hall
        push Not at hall
        have hp0 : ∀ a ∈ F, ∀ w, p a w = 0 := fun a ha w =>
          le_antisymm (hall a ha w) (hp_nn a ha w)
        have : M_F = 0 := Finset.sum_eq_zero fun a ha =>
          Finset.sum_eq_zero fun w _ => hp0 a ha w
        exact hM0 this
      have hcol_pos : 0 < syrWeightedCollision s F p := by
        unfold syrWeightedCollision
        have hpi0_pos : 0 < syrSlicePi s F p w₀ :=
          lt_of_lt_of_le hw₀_pos (Finset.single_le_sum (fun b hb => hp_nn b hb w₀) ha₀)
        have hsq_pos : 0 < ∑ a ∈ F, (p a w₀) ^ 2 :=
          lt_of_lt_of_le (pow_pos hw₀_pos 2)
            (Finset.single_le_sum (fun b _ => sq_nonneg (p b w₀)) ha₀)
        have hterm_pos : 0 < (if syrSlicePi s F p w₀ = 0 then 0
            else (∑ a ∈ F, (p a w₀) ^ 2) / syrSlicePi s F p w₀) := by
          simp only [hpi0_pos.ne', ↓reduceIte]; positivity
        refine lt_of_lt_of_le hterm_pos (Finset.single_le_sum
          (f := fun w : ZMod (3 ^ s) => if syrSlicePi s F p w = 0 then 0
            else (∑ a ∈ F, (p a w) ^ 2) / syrSlicePi s F p w)
          (fun w _ => ?_) (Finset.mem_univ w₀))
        by_cases hz : syrSlicePi s F p w = 0
        · simp [hz]
        · simp only [hz, ↓reduceIte]
          have hpi_w_nn : 0 ≤ syrSlicePi s F p w := Finset.sum_nonneg fun b hb => hp_nn b hb w
          exact div_nonneg (Finset.sum_nonneg fun b _ => sq_nonneg _) hpi_w_nn
      have hrenyi := weighted_renyi_and_log_peak_bound_mutual_info.1 s F p hp_nn hM_pos
      have hgibbs := slice_halving_gibbs_gaussian_entropy_bound.2 s V F p hs hV hp_nn hM_le1 hvar
      have hcol_le : syrWeightedCollision s F p ≤ C₃ * M_F / Real.sqrt (s : ℝ) := by
        rwa [hcol_eq]
      have hrat_le : syrWeightedCollision s F p / M_F ≤ C₃ / Real.sqrt (s : ℝ) := by
        rw [div_le_iff₀ hM_pos]
        calc syrWeightedCollision s F p ≤ C₃ * M_F / Real.sqrt (s : ℝ) := hcol_le
          _ = (C₃ / Real.sqrt (s : ℝ)) * M_F := by ring
      have hlog_rat : Real.log (syrWeightedCollision s F p / M_F) ≤
          Real.log C₃ - (1 / 2 : ℝ) * Real.log (s : ℝ) := by
        have hl := Real.log_le_log (by positivity) hrat_le
        rw [Real.log_div hC3.ne' hsqrt_pos.ne', Real.log_sqrt hs_posR.le] at hl
        linarith
      have hmul_log : M_F * Real.log (syrWeightedCollision s F p / M_F) ≤
          M_F * Real.log C₃ - (M_F / 2) * Real.log (s : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hlog_rat hM_pos.le
        linarith
      have hMC3 : M_F * Real.log C₃ ≤ max 0 (Real.log C₃) := by
        rcases le_or_gt (Real.log C₃) 0 with hle | hgt
        · exact (mul_nonpos_of_nonneg_of_nonpos hM_pos.le hle).trans (le_max_left _ _)
        · exact (mul_le_of_le_one_left hgt.le hM_le1).trans (le_max_right _ _)
      linarith [hrenyi, hgibbs, hmul_log, hMC3]
  have horlicz := slice_orlicz_le_kl_plus_mutual_info.2.1 s F p hp_nn hM_le1
  have hpiF_sub : ∀ w, 0 ≤ syrSlicePi s F p w ∧ syrSlicePi s F p w ≤ pi_s w := fun w =>
    ⟨Finset.sum_nonneg fun a ha => hp_nn a ha w, hpi_le w⟩
  have hkl_mono := slice_orlicz_le_kl_plus_mutual_info.2.2 s (syrSlicePi s F p) pi_s hpiF_sub
  exact ⟨hmi_ub, by linarith [horlicz, hkl_mono, hKL, hmi_ub]⟩

end PostTaoBridge.TwistedSyracuseCharacteristic

/- APAF Bioinformatics | TwistedSyracuseCharacteristic.lean | Approved | 2026-12-07 -/
