/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.FixedSumSuffixConvolutionAndCharSpectrumNoGoBase
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Fixed-Sum Suffix Convolution, Scaling Limit & Character-Spectrum No-Go (`SB #692` Core)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub imports;
only `SB #691` Base/Core + `SB #692` Base + Mathlib) core module completing `SB #692`:

1. **Negative-binomial scaling limit** (`negBinomWeight`, `negBinomWeight_hasSum_one`,
   `negHypergeomWeight_tendsto_negBinomWeight`, `fixed_sum_char_scaling_limit`).
2. **Random-bin `ℓ¹` divergence threshold & `L²` criticality factor** (`l2CritFactor`,
   `l2CritFactor_p3_a1 = 1`, `l2CritFactor_p5_a1 = 5/3`, `l2CritFactor_p5_gt_one_of_two_rpow_gt`,
   `random_bin_l1_divergence_threshold` with `p = 3, s = 2` and `p = 5, s = 2, 3` witnesses).
3. **`SB #677` uniform-character `L²`-blindness witness** (`detPosUnitRatio`,
   `detPosUnitRatio_uniform_char_blindness`) for all odd primes `p ≥ 3`, `c ∈ (0, 1)`, and `M ≥ 1`:
   exact `‖Ñ_M(χ)‖ = (1 - c^M) / (φ(p^M) - 1)` for all `χ ≠ 1`, so `L² → 0` and `ℓ¹ → 1` while
   `min R = c^M → 0`.
4. **Principal declaration `#692`:** `fixed_sum_suffix_convolution_and_char_spectrum_nogo_core`.
-/

namespace CollatzAnalytic.FixedSumSuffixConvolutionAndCharSpectrumNoGoCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open CollatzAnalytic.SyracuseLocalSwapCongruenceAndMultShellIdentityBase
open CollatzAnalytic.SyracuseLocalSwapCongruenceAndMultShellIdentityCore
open CollatzAnalytic.FixedSumSuffixConvolutionAndCharSpectrumNoGoBase

/-! ## 1. Negative-Binomial Scaling Limit (`M → ∞`, `S_M / M → s > 1`) -/

/-- Negative-binomial mass `p_{k, q}(T) = choose (T - 1) (k - 1) * (1 - q)^k * q^(T - k)`. -/
def negBinomWeight (k : ℕ) (q : ℝ) (T : ℕ) : ℝ :=
  (Nat.choose (T - 1) (k - 1) : ℝ) * (1 - q) ^ k * q ^ (T - k)

lemma negBinomWeight_nonneg {k : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (T : ℕ) :
    0 ≤ negBinomWeight k q T := by
  unfold negBinomWeight
  have h1q : 0 ≤ 1 - q := by linarith
  positivity

/-- Exact normalisation `∑' j, negBinomWeight k q (k + j) = 1` for `1 ≤ k` and `0 < q < 1`. -/
theorem negBinomWeight_hasSum_one {k : ℕ} {q : ℝ} (hk : 1 ≤ k) (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun j : ℕ => negBinomWeight k q (k + j)) 1 := by
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
  have hgeom := hasSum_choose_mul_geometric_of_norm_lt_one (k - 1) hnorm
  have h1q_pos : 0 < 1 - q := by linarith
  have hmul := hgeom.mul_left ((1 - q) ^ k)
  have heq_fn : (fun j : ℕ => (1 - q) ^ k * ((j + (k - 1)).choose (k - 1) * q ^ j)) =
      fun j : ℕ => negBinomWeight k q (k + j) := funext fun j => by
    unfold negBinomWeight
    rw [show k + j - 1 = j + (k - 1) by omega, show k + j - k = j by omega]; ring
  rw [heq_fn] at hmul
  have heq_val : (1 - q) ^ k * (1 / (1 - q) ^ (k - 1 + 1)) = 1 := by
    rw [show k - 1 + 1 = k by omega, mul_one_div, div_self (pow_pos h1q_pos k).ne']
  rwa [heq_val] at hmul

/-- Helper: ratio of binomial coefficients equals product of fixed-length falling ratios. -/
private lemma choose_ratio_eq_prods {k M S T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    (hTM : T < M) (hMS : M ≤ S) (hTS : T ≤ S - (M - k)) :
    (Nat.choose (S - T - 1) (M - k - 1) : ℝ) / (Nat.choose (S - 1) (M - 1) : ℝ) =
      (∏ j ∈ Finset.range k, (((M - 1 - j : ℕ) : ℝ) / ((S - 1 - j : ℕ) : ℝ))) *
        (∏ i ∈ Finset.range (T - k), (((S - M - i : ℕ) : ℝ) / ((S - 1 - k - i : ℕ) : ℝ))) := by
  have hstep1 : ∀ a b : ℕ, 1 ≤ b → b ≤ a →
      (Nat.choose (a - 1) (b - 1) : ℝ) / (Nat.choose a b : ℝ) = (b : ℝ) / (a : ℝ) := fun a b hb hba => by
    have hmul : a * Nat.choose (a - 1) (b - 1) = Nat.choose a b * b := by
      rw [show a = (a - 1) + 1 by omega, show b = (b - 1) + 1 by omega]
      exact Nat.add_one_mul_choose_eq (a - 1) (b - 1)
    have hc_ne : (Nat.choose a b : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hba).ne'
    have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    have hmulR : (a : ℝ) * (Nat.choose (a - 1) (b - 1) : ℝ) = (Nat.choose a b : ℝ) * (b : ℝ) := by exact_mod_cast hmul
    field_simp [hc_ne, ha_ne]; linarith
  have hstep2 : ∀ a b : ℕ, b < a →
      (Nat.choose (a - 1) b : ℝ) / (Nat.choose a b : ℝ) = ((a - b : ℕ) : ℝ) / (a : ℝ) := fun a b hba => by
    have hmul : (a - b) * Nat.choose a b = a * Nat.choose (a - 1) b := by
      obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      cases b with
      | zero => simp
      | succ m =>
          have h5 := Nat.choose_succ_right_eq a' m
          have h4 := Nat.choose_succ_succ a' m
          simp only [Nat.succ_sub_succ_eq_sub] at *
          have hsub : (a' - m) * Nat.choose a' m = (m + 1) * Nat.choose a' (m + 1) := by linarith
          calc (a' - m) * Nat.choose (a' + 1) (m + 1)
              = (a' - m) * Nat.choose a' m + (a' - m) * Nat.choose a' (m + 1) := by rw [h4]; ring
            _ = (m + 1) * Nat.choose a' (m + 1) + (a' - m) * Nat.choose a' (m + 1) := by rw [hsub]
            _ = (a' + 1) * Nat.choose a' (m + 1) := by
                  have : (m + 1) + (a' - m) = a' + 1 := by omega
                  nlinarith
    have hc_ne : (Nat.choose a b : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hba.le).ne'
    have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    have hmulR : ((a - b : ℕ) : ℝ) * (Nat.choose a b : ℝ) = (a : ℝ) * (Nat.choose (a - 1) b : ℝ) := by exact_mod_cast hmul
    field_simp [hc_ne, ha_ne]; linarith
  have hprod1 : ∀ j : ℕ, j ≤ k →
      (Nat.choose (S - 1 - j) (M - 1 - j) : ℝ) / (Nat.choose (S - 1) (M - 1) : ℝ) =
        ∏ r ∈ Finset.range j, (((M - 1 - r : ℕ) : ℝ) / ((S - 1 - r : ℕ) : ℝ)) := by
    intro j hj; induction j with
    | zero =>
        simp only [Nat.sub_zero, Finset.range_zero, Finset.prod_empty]
        exact div_self (by exact_mod_cast (Nat.choose_pos (by omega : M - 1 ≤ S - 1)).ne')
    | succ j ih =>
        rw [Finset.prod_range_succ, ← ih (by omega)]
        have hstep := hstep1 (S - 1 - j) (M - 1 - j) (by omega) (by omega)
        rw [show S - 1 - j - 1 = S - 1 - (j + 1) by omega, show M - 1 - j - 1 = M - 1 - (j + 1) by omega] at hstep
        have hc_ne : (Nat.choose (S - 1 - j) (M - 1 - j) : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos (by omega : M - 1 - j ≤ S - 1 - j)).ne'
        rw [← hstep]; field_simp [hc_ne]
  have hprod2 : ∀ t : ℕ, t ≤ T - k →
      (Nat.choose (S - 1 - k - t) (M - k - 1) : ℝ) / (Nat.choose (S - 1 - k) (M - k - 1) : ℝ) =
        ∏ i ∈ Finset.range t, (((S - M - i : ℕ) : ℝ) / ((S - 1 - k - i : ℕ) : ℝ)) := by
    intro t ht; induction t with
    | zero =>
        simp only [Nat.sub_zero, Finset.range_zero, Finset.prod_empty]
        exact div_self (by exact_mod_cast (Nat.choose_pos (by omega : M - k - 1 ≤ S - 1 - k)).ne')
    | succ t ih =>
        rw [Finset.prod_range_succ, ← ih (by omega)]
        have hstep := hstep2 (S - 1 - k - t) (M - k - 1) (by omega)
        rw [show S - 1 - k - t - 1 = S - 1 - k - (t + 1) by omega,
            show S - 1 - k - t - (M - k - 1) = S - M - t by omega] at hstep
        have hc_ne : (Nat.choose (S - 1 - k - t) (M - k - 1) : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos (by omega : M - k - 1 ≤ S - 1 - k - t)).ne'
        rw [← hstep]; field_simp [hc_ne]
  have hp1 := hprod1 k le_rfl
  have hp2 := hprod2 (T - k) le_rfl
  rw [show S - 1 - k - (T - k) = S - T - 1 by omega] at hp2
  rw [← hp1, ← hp2, show M - 1 - k = M - k - 1 by omega]
  have hc_ne : (Nat.choose (S - 1 - k) (M - k - 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : M - k - 1 ≤ S - 1 - k)).ne'
  field_simp [hc_ne]

/-- **Pointwise scaling limit:** for fixed `1 ≤ k ≤ T`, `s > 1`, `q = 1 - 1 / s`, and any sequence
`S_M / M → s`, `negHypergeomWeight M k (S_M) T → negBinomWeight k q T`. -/
theorem negHypergeomWeight_tendsto_negBinomWeight {k T : ℕ} {s : ℝ} {S : ℕ → ℕ}
    (hk : 1 ≤ k) (hkT : k ≤ T) (hs : 1 < s)
    (hS : Tendsto (fun M : ℕ => (S M : ℝ) / (M : ℝ)) atTop (nhds s)) :
    Tendsto (fun M : ℕ => negHypergeomWeight M k (S M) T) atTop
      (nhds (negBinomWeight k (1 - 1 / s) T)) := by
  have hs_pos : 0 < s := by linarith
  have h1q : 1 - (1 - 1 / s) = 1 / s := by ring
  have hq_eq : 1 - 1 / s = (s - 1) / s := by field_simp [hs_pos.ne']
  have hinv_M : Tendsto (fun M : ℕ => (1 : ℝ) / (M : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hM_sub : ∀ c : ℕ,
      Tendsto (fun M : ℕ => ((M - c : ℕ) : ℝ) / (M : ℝ)) atTop (nhds 1) := fun c => by
    have hlim : Tendsto (fun M : ℕ => 1 - (c : ℝ) * ((1 : ℝ) / (M : ℝ))) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (hinv_M.const_mul (c : ℝ))
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (c + 1)] with M hM
    rw [Nat.cast_sub (by omega : c ≤ M)]
    have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    field_simp [hM_ne]
  have hS_sub : ∀ c : ℕ,
      Tendsto (fun M : ℕ => ((S M - c : ℕ) : ℝ) / (M : ℝ)) atTop (nhds s) := fun c => by
    have hlim : Tendsto (fun M : ℕ => (S M : ℝ) / (M : ℝ) - (c : ℝ) * ((1 : ℝ) / (M : ℝ)))
        atTop (nhds s) := by
      simpa using hS.sub (hinv_M.const_mul (c : ℝ))
    have hS_ge : ∀ᶠ M : ℕ in atTop, c ≤ S M := by
      have hgt : ∀ᶠ M : ℕ in atTop, (1 : ℝ) < (S M : ℝ) / (M : ℝ) :=
        hS.eventually (Ioi_mem_nhds hs)
      filter_upwards [hgt, eventually_ge_atTop (c + 1)] with M hlt hM
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hSM_gt : (M : ℝ) < (S M : ℝ) := by rwa [one_lt_div hM_pos] at hlt
      exact_mod_cast (show (c : ℝ) ≤ (S M : ℝ) by
        have : (c : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : c < M)
        linarith)
    refine hlim.congr' ?_
    filter_upwards [hS_ge, eventually_ge_atTop (c + 1)] with M hge hM
    rw [Nat.cast_sub hge]
    have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    field_simp [hM_ne]
  have hfac1 : ∀ j : ℕ,
      Tendsto (fun M : ℕ => ((M - 1 - j : ℕ) : ℝ) / ((S M - 1 - j : ℕ) : ℝ))
        atTop (nhds (1 / s)) := fun j => by
    have hd := (hM_sub (1 + j)).div (hS_sub (1 + j)) hs_pos.ne'
    refine hd.congr' ?_
    filter_upwards [eventually_ge_atTop (1 + j + 1)] with M hM
    dsimp only [Pi.div_apply]
    have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    rw [show M - 1 - j = M - (1 + j) by omega, show S M - 1 - j = S M - (1 + j) by omega]
    field_simp [hM_ne]
  have hfac2 : ∀ i : ℕ,
      Tendsto (fun M : ℕ => ((S M - M - i : ℕ) : ℝ) / ((S M - 1 - k - i : ℕ) : ℝ))
        atTop (nhds ((s - 1) / s)) := fun i => by
    have hnum : Tendsto (fun M : ℕ => (S M : ℝ) / (M : ℝ) - 1 - (i : ℝ) * ((1 : ℝ) / (M : ℝ)))
        atTop (nhds (s - 1)) := by
      simpa using (hS.sub tendsto_const_nhds).sub (hinv_M.const_mul (i : ℝ))
    have hd := hnum.div (hS_sub (1 + k + i)) hs_pos.ne'
    have hSM_ge : ∀ᶠ M : ℕ in atTop, M + i ≤ S M := by
      let δ : ℝ := (s - 1) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      have hgt : ∀ᶠ M : ℕ in atTop, 1 + δ < (S M : ℝ) / (M : ℝ) :=
        hS.eventually (Ioi_mem_nhds (by dsimp [δ]; linarith))
      have hsmall : ∀ᶠ M : ℕ in atTop, (i : ℝ) / (M : ℝ) < δ := by
        simpa [div_eq_mul_inv, mul_zero] using
          (hinv_M.const_mul (i : ℝ)).eventually (Iio_mem_nhds (by simpa [mul_zero] using hδ))
      filter_upwards [hgt, hsmall, eventually_ge_atTop 1] with M h1 h2 hM
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hlt1 : (1 + δ) * (M : ℝ) < (S M : ℝ) := (lt_div_iff₀ hM_pos).mp h1
      have hlt2 : (i : ℝ) < δ * (M : ℝ) := (div_lt_iff₀ hM_pos).mp h2
      exact_mod_cast (show ((M + i : ℕ) : ℝ) ≤ (S M : ℝ) by push_cast; linarith)
    refine hd.congr' ?_
    filter_upwards [hSM_ge, eventually_ge_atTop 1] with M hge hM
    dsimp only [Pi.div_apply]
    have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    rw [show S M - M - i = S M - (M + i) by omega, Nat.cast_sub hge,
        show S M - 1 - k - i = S M - (1 + k + i) by omega]
    push_cast; field_simp [hM_ne]; ring
  have hprod_tend : ∀ (n : ℕ) (f : ℕ → ℕ → ℝ) (a : ℝ),
      (∀ r : ℕ, Tendsto (fun M => f M r) atTop (nhds a)) →
      Tendsto (fun M => ∏ r ∈ Finset.range n, f M r) atTop (nhds (a ^ n)) := fun n f a hf => by
    induction n with
    | zero => simp
    | succ n ih =>
        simpa [Finset.prod_range_succ, pow_succ] using ih.mul (hf n)
  have hp1_lim := hprod_tend k (fun M j => ((M - 1 - j : ℕ) : ℝ) / ((S M - 1 - j : ℕ) : ℝ)) (1 / s) hfac1
  have hp2_lim := hprod_tend (T - k) (fun M i => ((S M - M - i : ℕ) : ℝ) / ((S M - 1 - k - i : ℕ) : ℝ)) ((s - 1) / s) hfac2
  have hcomb := (hp1_lim.mul hp2_lim).const_mul (Nat.choose (T - 1) (k - 1) : ℝ)
  have heq_target : (Nat.choose (T - 1) (k - 1) : ℝ) * ((1 / s) ^ k * ((s - 1) / s) ^ (T - k)) =
      negBinomWeight k (1 - 1 / s) T := by
    unfold negBinomWeight; rw [h1q, hq_eq]; ring
  rw [heq_target] at hcomb
  refine hcomb.congr' ?_
  have hev_SM : ∀ᶠ M : ℕ in atTop, M + T ≤ S M := by
    let δ : ℝ := (s - 1) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hgt : ∀ᶠ M : ℕ in atTop, 1 + δ < (S M : ℝ) / (M : ℝ) :=
      hS.eventually (Ioi_mem_nhds (by dsimp [δ]; linarith))
    have hsmall : ∀ᶠ M : ℕ in atTop, (T : ℝ) / (M : ℝ) < δ := by
      simpa [div_eq_mul_inv, mul_zero] using
        (hinv_M.const_mul (T : ℝ)).eventually (Iio_mem_nhds (by simpa [mul_zero] using hδ))
    filter_upwards [hgt, hsmall, eventually_ge_atTop 1] with M h1 h2 hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hlt1 : (1 + δ) * (M : ℝ) < (S M : ℝ) := (lt_div_iff₀ hM_pos).mp h1
    have hlt2 : (T : ℝ) < δ * (M : ℝ) := (div_lt_iff₀ hM_pos).mp h2
    exact_mod_cast (show ((M + T : ℕ) : ℝ) ≤ (S M : ℝ) by push_cast; linarith)
  filter_upwards [hev_SM, eventually_ge_atTop (T + 1)] with M hSM hM
  unfold negHypergeomWeight
  push_cast
  rw [show (Nat.choose (S M - T - 1) (M - k - 1) : ℝ) * (Nat.choose (T - 1) (k - 1) : ℝ) /
      (Nat.choose (S M - 1) (M - 1) : ℝ) =
      (Nat.choose (T - 1) (k - 1) : ℝ) *
        ((Nat.choose (S M - T - 1) (M - k - 1) : ℝ) / (Nat.choose (S M - 1) (M - 1) : ℝ)) by ring]
  rw [choose_ratio_eq_prods hk hkT (by omega) (by omega) (by omega)]

private lemma scheffe_bounded_tendsto {k : ℕ} {w : ℕ → ℕ → ℝ} {p : ℕ → ℝ} {U : ℕ → ℕ} {f : ℕ → ℂ}
    (hw_nn : ∀ M T, 0 ≤ w M T) (hw_sum : ∀ᶠ M in atTop, ∑ T ∈ Finset.Icc k (U M), w M T = 1)
    (hp_nn : ∀ j, 0 ≤ p j) (hp_sum : HasSum p 1)
    (hpw : ∀ j, Tendsto (fun M => w M (k + j)) atTop (nhds (p j)))
    (hU : ∀ N : ℕ, ∀ᶠ M in atTop, k + N ≤ U M) (hf : ∀ T, k ≤ T → ‖f T‖ ≤ 1) :
    Tendsto (fun M => ∑ T ∈ Finset.Icc k (U M), (w M T : ℂ) * f T) atTop
      (nhds (∑' j : ℕ, (p j : ℂ) * f (k + j))) := by
  have hsum_t : Summable (fun j => (p j : ℂ) * f (k + j)) :=
    Summable.of_norm_bounded (g := p) hp_sum.summable fun j => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp_nn j)]
      exact mul_le_of_le_one_right (hp_nn j) (hf _ (by omega))
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := (hp_sum.tendsto_sum_nat.eventually (Ioi_mem_nhds (by linarith : 1 - ε / 4 < 1))).exists
  have hp_tail : ∑' j : ℕ, p (j + N) < ε / 4 := by
    have := hp_sum.summable.sum_add_tsum_nat_add N; rw [hp_sum.tsum_eq] at this; linarith
  have hdiff_lim : ∀ m, Tendsto (fun M => ∑ j ∈ Finset.range m, |w M (k + j) - p j|) atTop (nhds 0) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
        have ht := ((hpw m).sub (tendsto_const_nhds (x := p m))).abs
        rw [sub_self, abs_zero] at ht
        simpa [Finset.sum_range_succ, add_zero] using ih.add ht
  obtain ⟨M₀, hM₀⟩ := (((hdiff_lim N).eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 4))).and
    (hw_sum.and (hU N))).exists_forall_of_atTop
  refine ⟨M₀, fun M hM => ?_⟩
  rcases hM₀ M hM with ⟨hhead, hw1, hUN⟩
  rw [dist_eq_norm]
  let idx := Finset.Icc k (U M)
  let hd := (Finset.range N).image (fun j => k + j)
  have hsub : hd ⊆ idx := fun T hT => by
    rcases Finset.mem_image.mp hT with ⟨j, hj, rfl⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
  have hlhs : ∑ T ∈ idx, (w M T : ℂ) * f T =
      ∑ j ∈ Finset.range N, (w M (k + j) : ℂ) * f (k + j) + ∑ T ∈ idx \ hd, (w M T : ℂ) * f T := by
    rw [← Finset.sum_sdiff hsub, add_comm]; congr 1
    exact Finset.sum_image fun _ _ _ _ h => by omega
  have hrhs : (∑' j : ℕ, (p j : ℂ) * f (k + j)) =
      ∑ j ∈ Finset.range N, (p j : ℂ) * f (k + j) + ∑' j : ℕ, (p (j + N) : ℂ) * f (k + (j + N)) :=
    (hsum_t.sum_add_tsum_nat_add N).symm
  have hw_tail : ∑ T ∈ idx \ hd, w M T < ε / 2 := by
    have hs := Finset.sum_sdiff hsub (f := w M)
    rw [Finset.sum_image (fun _ _ _ _ h => by omega)] at hs
    have hge : ∑ j ∈ Finset.range N, p j - ∑ j ∈ Finset.range N, w M (k + j) ≤
        ∑ j ∈ Finset.range N, |w M (k + j) - p j| := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun j _ => by linarith [neg_le_abs (w M (k + j) - p j)]
    linarith
  have h1 : ‖∑ j ∈ Finset.range N, (w M (k + j) : ℂ) * f (k + j) -
      ∑ j ∈ Finset.range N, (p j : ℂ) * f (k + j)‖ < ε / 4 := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ j ∈ Finset.range N, ‖(w M (k + j) : ℂ) * f (k + j) - (p j : ℂ) * f (k + j)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range N, |w M (k + j) - p j| := Finset.sum_le_sum fun j _ => by
            rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_of_le_one_right (abs_nonneg _) (hf _ (by omega))
      _ < ε / 4 := hhead
  have h2 : ‖∑ T ∈ idx \ hd, (w M T : ℂ) * f T‖ < ε / 2 := by
    calc _ ≤ ∑ T ∈ idx \ hd, ‖(w M T : ℂ) * f T‖ := norm_sum_le _ _
      _ ≤ ∑ T ∈ idx \ hd, w M T := Finset.sum_le_sum fun T hT => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn M T)]
            exact mul_le_of_le_one_right (hw_nn M T) (hf T (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hT).1).1)
      _ < ε / 2 := hw_tail
  have h3 : ‖∑' j : ℕ, (p (j + N) : ℂ) * f (k + (j + N))‖ < ε / 4 := by
    have hsm : Summable (fun j => p (j + N)) := hp_sum.summable.comp_injective (add_left_injective N)
    have hbd : ∀ j, ‖(p (j + N) : ℂ) * f (k + (j + N))‖ ≤ p (j + N) := fun j => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp_nn _)]
      exact mul_le_of_le_one_right (hp_nn _) (hf _ (by omega))
    have hsmn : Summable (fun j => ‖(p (j + N) : ℂ) * f (k + (j + N))‖) :=
      Summable.of_norm_bounded (g := fun j => p (j + N)) hsm fun j => by rw [norm_norm]; exact hbd j
    exact (norm_tsum_le_tsum_norm hsmn).trans_lt ((hsmn.tsum_le_tsum hbd hsm).trans_lt hp_tail)
  rw [hlhs, hrhs]
  set A := ∑ j ∈ Finset.range N, (w M (k + j) : ℂ) * f (k + j)
  set B := ∑ j ∈ Finset.range N, (p j : ℂ) * f (k + j)
  set C := ∑ T ∈ idx \ hd, (w M T : ℂ) * f T
  set D := ∑' j : ℕ, (p (j + N) : ℂ) * f (k + (j + N))
  calc ‖(A + C) - (B + D)‖ = ‖(A - B) + (C - D)‖ := by ring_nf
    _ ≤ ‖A - B‖ + ‖C - D‖ := norm_add_le _ _
    _ ≤ ‖A - B‖ + (‖C‖ + ‖D‖) := add_le_add_right (norm_sub_le _ _) _
    _ < ε := by linarith

/-- **Scheffé-type convergence for `normCharSum` weighted by `negHypergeomWeight`:**
for fixed `k ≥ 1`, `s > 1`, `q = 1 - 1 / s`, and `S_M / M → s`. -/
theorem fixed_sum_char_scaling_limit {p k : ℕ} [NeZero (p ^ k)] {s : ℝ} {S : ℕ → ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) (hs : 1 < s)
    (hS : Tendsto (fun M : ℕ => (S M : ℝ) / (M : ℝ)) atTop (nhds s))
    (χ_k : DirichletCharacter ℂ (p ^ k)) :
    Tendsto (fun M : ℕ =>
      ∑ T ∈ Finset.Icc k (S M - (M - k)),
        (negHypergeomWeight M k (S M) T : ℂ) * normCharSum p k T χ_k)
      atTop
      (nhds (∑' j : ℕ, (negBinomWeight k (1 - 1 / s) (k + j) : ℂ) * normCharSum p k (k + j) χ_k)) := by
  have hq0 : 0 < 1 - 1 / s := by rw [sub_pos, div_lt_one (by linarith)]; exact hs
  have hq1 : 1 - 1 / s < 1 := by linarith [div_pos one_pos (show 0 < s by linarith)]
  have hU_ev : ∀ N : ℕ, ∀ᶠ M : ℕ in atTop, M + N ≤ S M ∧ k < M := fun N => by
    let δ : ℝ := (s - 1) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hgt := hS.eventually (Ioi_mem_nhds (by dsimp [δ]; linarith : 1 + δ < s))
    have hsm : ∀ᶠ M : ℕ in atTop, (N : ℝ) / (M : ℝ) < δ := by
      simpa [div_eq_mul_inv, mul_zero] using
        ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (N : ℝ)).eventually
          (Iio_mem_nhds (by simpa [mul_zero] using hδ))
    filter_upwards [hgt, hsm, eventually_ge_atTop (k + 1)] with M h1 h2 hM
    have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have h1' := (lt_div_iff₀ hMp).mp h1; have h2' := (div_lt_iff₀ hMp).mp h2
    exact ⟨by exact_mod_cast (show ((M + N : ℕ) : ℝ) ≤ (S M : ℝ) by push_cast; linarith), by omega⟩
  exact scheffe_bounded_tendsto (k := k) (w := fun M T => negHypergeomWeight M k (S M) T)
    (p := fun j => negBinomWeight k (1 - 1 / s) (k + j)) (U := fun M => S M - (M - k))
    (f := fun T => normCharSum p k T χ_k)
    (fun M T => negHypergeomWeight_nonneg M k (S M) T)
    (by filter_upwards [hU_ev 0] with M ⟨hM0, hkM⟩; exact negHypergeomWeight_sum_eq_one hk hkM (by omega))
    (fun j => negBinomWeight_nonneg hq0.le hq1.le _)
    (negBinomWeight_hasSum_one hk hq0 hq1)
    (fun j => negHypergeomWeight_tendsto_negBinomWeight hk (by omega) hs hS)
    (fun N => by filter_upwards [hU_ev N] with M ⟨hMN, hkM⟩; omega)
    (fun T hT => normCharSum_norm_le_one hp hp_odd hk hT χ_k)

/-! ## 2. `L²` Criticality Factor & Random-Bin `ℓ¹` Divergence Threshold -/

/-- Exact `L²` criticality factor `p (2^α - 1) / (2^α + 1)`. -/
def l2CritFactor (p : ℕ) (α : ℝ) : ℝ :=
  (p : ℝ) * ((2 : ℝ) ^ α - 1) / ((2 : ℝ) ^ α + 1)

theorem l2CritFactor_evals :
    l2CritFactor 3 1 = 1 ∧
    l2CritFactor 5 1 = 5 / 3 ∧
    (∀ α : ℝ, (3 / 2 : ℝ) < (2 : ℝ) ^ α → 1 < l2CritFactor 5 α) := by
  refine ⟨by unfold l2CritFactor; norm_num, by unfold l2CritFactor; norm_num, fun α hgt => ?_⟩
  unfold l2CritFactor
  rw [one_lt_div (by linarith : (0 : ℝ) < (2 : ℝ) ^ α + 1)]
  norm_num; linarith

/-- **Random-bin Fourier `ℓ¹` divergence threshold:**
`h_bin(s) < 2 log p ↔ 1 < p / exp (h_bin(s) / 2)`, plus exact `p = 3, s = 2` and `p = 5, s = 2, 3`. -/
theorem random_bin_l1_divergence_threshold :
    (∀ {p : ℕ} {s : ℝ}, 1 ≤ p →
      (binomEnt s < 2 * Real.log (p : ℝ) ↔ 1 < (p : ℝ) / Real.exp (binomEnt s / 2))) ∧
    binomEnt 2 < 2 * Real.log (3 : ℝ) ∧
    binomEnt 2 < 2 * Real.log (5 : ℝ) ∧
    binomEnt 3 < 2 * Real.log (5 : ℝ) := by
  refine ⟨fun {p s} hp => ?_, ?_, ?_, ?_⟩
  · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    rw [one_lt_div (Real.exp_pos _)]
    constructor
    · intro h
      calc Real.exp (binomEnt s / 2) < Real.exp (Real.log (p : ℝ)) :=
            Real.exp_lt_exp.mpr (by linarith)
        _ = (p : ℝ) := Real.exp_log hp_pos
    · intro h
      have := Real.log_lt_log (Real.exp_pos _) h
      rw [Real.log_exp] at this; linarith
  · unfold binomEnt; norm_num
    linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)]
  · unfold binomEnt; norm_num
    linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 5)]
  · unfold binomEnt; norm_num
    have h1 : Real.log ((3 : ℝ) ^ 3 / (2 : ℝ) ^ 2) < Real.log ((5 : ℝ) ^ 2) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow] at h1
    push_cast at h1; linarith

/-! ## 3. Universal `SB #677` Uniform-Character `L²`-Blindness Witness -/

/-- Unit-group analogue of `SB #677`'s `detPosUnitMeanH` on `(ZMod (p ^ M))ˣ`:
`c ^ M` at `u = 1`, uniform `(φ(p^M) - c^M) / (φ(p^M) - 1)` elsewhere. -/
def detPosUnitRatio (p M : ℕ) [NeZero (p ^ M)] (c : ℝ) (u : ZMod (p ^ M)) : ℝ :=
  if u = 1 then c ^ M
  else (((p ^ M).totient : ℝ) - c ^ M) / (((p ^ M).totient : ℝ) - 1)

/-- **Uniform-character `L²`-blindness theorem (`SB #677` decoupling):**
for every odd prime `p ≥ 3`, `c ∈ (0, 1)`, and `M ≥ 1`, `detPosUnitRatio p M c` is strictly
positive, mean-1, achieves minimum `c ^ M`, yet has exact uniform non-principal character
magnitude `(1 - c ^ M) / (φ(p^M) - 1)`, forcing `L² → 0` and `ℓ¹ → 1` while `min R = c^M → 0`. -/
theorem detPosUnitRatio_uniform_char_blindness {p : ℕ} {c : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc0 : 0 < c) (hc1 : c < 1) :
    (∀ (M : ℕ) (_hM : 1 ≤ M),
      letI : NeZero (p ^ M) := ⟨(pow_pos hp.pos M).ne'⟩
      (∀ u ∈ unitsModPPow p M, 0 < detPosUnitRatio p M c u) ∧
      (∀ u ∈ unitsModPPow p M, c ^ M ≤ detPosUnitRatio p M c u) ∧
      detPosUnitRatio p M c 1 = c ^ M ∧
      (((p ^ M).totient : ℂ)⁻¹ *
        ∑ u ∈ unitsModPPow p M, (detPosUnitRatio p M c u : ℂ) = 1) ∧
      (∀ χ : DirichletCharacter ℂ (p ^ M), χ ≠ 1 →
        ‖fourierCoeffUnits (fun u => (detPosUnitRatio p M c u : ℂ)) χ‖ =
          (1 - c ^ M) / (((p ^ M).totient : ℝ) - 1)) ∧
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (p ^ M))).erase 1,
        ‖fourierCoeffUnits (fun u => (detPosUnitRatio p M c u : ℂ)) χ‖ ^ 2 =
          (1 - c ^ M) ^ 2 / (((p ^ M).totient : ℝ) - 1)) ∧
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (p ^ M))).erase 1,
        ‖fourierCoeffUnits (fun u => (detPosUnitRatio p M c u : ℂ)) χ‖ = 1 - c ^ M)) ∧
    Tendsto (fun M : ℕ => (1 - c ^ M) ^ 2 / (((p ^ M).totient : ℝ) - 1)) atTop (nhds 0) ∧
    Tendsto (fun M : ℕ => 1 - c ^ M) atTop (nhds 1) ∧
    Tendsto (fun M : ℕ => c ^ M) atTop (nhds 0) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hphi_ge2 : ∀ M : ℕ, 1 ≤ M → 2 ≤ (p ^ M).totient := fun M hM => by
    rw [Nat.totient_prime_pow hp (by omega)]
    have h1 : 1 ≤ p ^ (M - 1) := pow_pos hp.pos (M - 1)
    have h2 : 2 ≤ p - 1 := by omega
    calc 2 = 1 * 2 := by norm_num
      _ ≤ p ^ (M - 1) * (p - 1) := Nat.mul_le_mul h1 h2
  have hcore : ∀ (M : ℕ) (_hM : 1 ≤ M),
      letI : NeZero (p ^ M) := ⟨(pow_pos hp.pos M).ne'⟩
      (∀ u ∈ unitsModPPow p M, 0 < detPosUnitRatio p M c u) ∧
      (∀ u ∈ unitsModPPow p M, c ^ M ≤ detPosUnitRatio p M c u) ∧
      detPosUnitRatio p M c 1 = c ^ M ∧
      (((p ^ M).totient : ℂ)⁻¹ *
        ∑ u ∈ unitsModPPow p M, (detPosUnitRatio p M c u : ℂ) = 1) ∧
      (∀ χ : DirichletCharacter ℂ (p ^ M), χ ≠ 1 →
        ‖fourierCoeffUnits (fun u => (detPosUnitRatio p M c u : ℂ)) χ‖ =
          (1 - c ^ M) / (((p ^ M).totient : ℝ) - 1)) ∧
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (p ^ M))).erase 1,
        ‖fourierCoeffUnits (fun u => (detPosUnitRatio p M c u : ℂ)) χ‖ ^ 2 =
          (1 - c ^ M) ^ 2 / (((p ^ M).totient : ℝ) - 1)) ∧
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (p ^ M))).erase 1,
        ‖fourierCoeffUnits (fun u => (detPosUnitRatio p M c u : ℂ)) χ‖ = 1 - c ^ M) := by
    intro M hM
    let : NeZero (p ^ M) := ⟨(pow_pos hp.pos M).ne'⟩
    have hφ_nat : 2 ≤ (p ^ M).totient := hphi_ge2 M hM
    have hφ2 : (2 : ℝ) ≤ ((p ^ M).totient : ℝ) := by exact_mod_cast hφ_nat
    have hφ1_pos : (0 : ℝ) < ((p ^ M).totient : ℝ) - 1 := by linarith
    have hφ_pos : (0 : ℝ) < ((p ^ M).totient : ℝ) := by linarith
    have hcM0 : 0 < c ^ M := pow_pos hc0 M
    have hcM1 : c ^ M < 1 := pow_lt_one₀ hc0.le hc1 (by omega)
    have hcard_units : (unitsModPPow p M).card = (p ^ M).totient := by
      rw [card_unitsModPPow_eq hp hM, Nat.totient_prime_pow hp (by omega), mul_comm]
    have h1_mem : (1 : ZMod (p ^ M)) ∈ unitsModPPow p M :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, isUnit_one⟩
    have hcard_chars : ((Finset.univ : Finset (DirichletCharacter ℂ (p ^ M))).erase 1).card =
        (p ^ M).totient - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          ← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have hmag : ∀ χ : DirichletCharacter ℂ (p ^ M), χ ≠ 1 →
        ‖fourierCoeffUnits (fun u => (detPosUnitRatio p M c u : ℂ)) χ‖ =
          (1 - c ^ M) / (((p ^ M).totient : ℝ) - 1) := fun χ hχ => by
      let b : ℝ := (((p ^ M).totient : ℝ) - c ^ M) / (((p ^ M).totient : ℝ) - 1)
      have hdecomp : ∀ u : ZMod (p ^ M),
          (detPosUnitRatio p M c u : ℂ) = (b : ℂ) + if u = 1 then ((c ^ M - b : ℝ) : ℂ) else 0 := fun u => by
        unfold detPosUnitRatio; dsimp only [b]; split_ifs <;> push_cast <;> ring
      have hsum : ∑ u : ZMod (p ^ M), (detPosUnitRatio p M c u : ℂ) * χ u = ((c ^ M - b : ℝ) : ℂ) := by
        simp_rw [hdecomp, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
          MulChar.sum_eq_zero_of_ne_one hχ, mul_zero, zero_add]
        simp [map_one]
      have hval : c ^ M - b = -((p ^ M).totient : ℝ) * ((1 - c ^ M) / (((p ^ M).totient : ℝ) - 1)) := by
        dsimp [b]; field_simp [hφ1_pos.ne']; ring
      unfold fourierCoeffUnits
      rw [hsum, hval]
      rw [show (((p ^ M).totient : ℂ)⁻¹) *
          (((-((p ^ M).totient : ℝ) * ((1 - c ^ M) / (((p ^ M).totient : ℝ) - 1)) : ℝ)) : ℂ) =
          ((-((1 - c ^ M) / (((p ^ M).totient : ℝ) - 1)) : ℝ) : ℂ) by
        push_cast; field_simp [show ((p ^ M).totient : ℂ) ≠ 0 by exact_mod_cast hφ_pos.ne']]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (div_nonneg (by linarith) hφ1_pos.le)]
    refine ⟨?_, ?_, by simp [detPosUnitRatio], ?_, hmag, ?_, ?_⟩
    · intro u _; unfold detPosUnitRatio; split_ifs
      · exact hcM0
      · exact div_pos (by linarith) hφ1_pos
    · intro u _; unfold detPosUnitRatio; split_ifs
      · exact le_rfl
      · rw [le_div_iff₀ hφ1_pos]; nlinarith
    · have hsum_r : ∑ u ∈ unitsModPPow p M, detPosUnitRatio p M c u = ((p ^ M).totient : ℝ) := by
        rw [← Finset.add_sum_erase _ _ h1_mem]
        have h0 : detPosUnitRatio p M c 1 = c ^ M := by simp [detPosUnitRatio]
        have hr : ∑ u ∈ (unitsModPPow p M).erase 1, detPosUnitRatio p M c u =
            (((p ^ M).totient : ℝ) - 1) * ((((p ^ M).totient : ℝ) - c ^ M) / (((p ^ M).totient : ℝ) - 1)) := by
          have hc : ∀ u ∈ (unitsModPPow p M).erase 1,
              detPosUnitRatio p M c u = (((p ^ M).totient : ℝ) - c ^ M) / (((p ^ M).totient : ℝ) - 1) :=
            fun u hu => by unfold detPosUnitRatio; simp [(Finset.mem_erase.mp hu).1]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_erase_of_mem h1_mem,
              hcard_units, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ (p ^ M).totient), Nat.cast_one]
        rw [h0, hr, mul_div_cancel₀ _ hφ1_pos.ne']; ring
      rw [← Complex.ofReal_sum, hsum_r]
      exact inv_mul_cancel₀ (by exact_mod_cast hφ_pos.ne')
    · calc ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (p ^ M))).erase 1,
              ‖fourierCoeffUnits (fun u => (detPosUnitRatio p M c u : ℂ)) χ‖ ^ 2
          = ∑ _χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (p ^ M))).erase 1,
              ((1 - c ^ M) / (((p ^ M).totient : ℝ) - 1)) ^ 2 :=
              Finset.sum_congr rfl fun χ hχ => by rw [hmag χ (Finset.mem_erase.mp hχ).1]
        _ = (((p ^ M).totient : ℝ) - 1) * ((1 - c ^ M) / (((p ^ M).totient : ℝ) - 1)) ^ 2 := by
              rw [Finset.sum_const, hcard_chars, nsmul_eq_mul,
                  Nat.cast_sub (by omega : 1 ≤ (p ^ M).totient), Nat.cast_one]
        _ = (1 - c ^ M) ^ 2 / (((p ^ M).totient : ℝ) - 1) := by field_simp [hφ1_pos.ne']
    · calc ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (p ^ M))).erase 1,
              ‖fourierCoeffUnits (fun u => (detPosUnitRatio p M c u : ℂ)) χ‖
          = ∑ _χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (p ^ M))).erase 1,
              (1 - c ^ M) / (((p ^ M).totient : ℝ) - 1) :=
              Finset.sum_congr rfl fun χ hχ => hmag χ (Finset.mem_erase.mp hχ).1
        _ = (((p ^ M).totient : ℝ) - 1) * ((1 - c ^ M) / (((p ^ M).totient : ℝ) - 1)) := by
              rw [Finset.sum_const, hcard_chars, nsmul_eq_mul,
                  Nat.cast_sub (by omega : 1 ≤ (p ^ M).totient), Nat.cast_one]
        _ = 1 - c ^ M := mul_div_cancel₀ _ hφ1_pos.ne'
  have hc_lim : Tendsto (fun M : ℕ => c ^ M) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1
  have hl1_lim : Tendsto (fun M : ℕ => 1 - c ^ M) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hc_lim
  have hphi_tend : Tendsto (fun M : ℕ => ((p ^ M).totient : ℝ) - 1) atTop atTop := by
    have hpow : Tendsto (fun M : ℕ => ((p : ℝ) ^ (M - 1))) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (by omega : 1 < p))).comp (tendsto_sub_atTop_nat 1)
    refine tendsto_atTop_mono' atTop ?_ hpow
    filter_upwards [eventually_ge_atTop 1] with M hM
    rw [Nat.totient_prime_pow hp (by omega), Nat.cast_mul, Nat.cast_pow,
        Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    have h1 : (1 : ℝ) ≤ (p : ℝ) ^ (M - 1) := one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
    have h2 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    nlinarith
  have hl2_lim : Tendsto (fun M : ℕ => (1 - c ^ M) ^ 2 / (((p ^ M).totient : ℝ) - 1))
      atTop (nhds 0) := by
    refine squeeze_zero' (g := fun M : ℕ => 1 / (((p ^ M).totient : ℝ) - 1)) ?_ ?_
      (tendsto_const_nhds.div_atTop hphi_tend)
    · filter_upwards [eventually_ge_atTop 1] with M hM
      have hφ2 : (2 : ℝ) ≤ ((p ^ M).totient : ℝ) := by exact_mod_cast hphi_ge2 M hM
      exact div_nonneg (sq_nonneg _) (by linarith)
    · filter_upwards [eventually_ge_atTop 1] with M hM
      have hφ2 : (2 : ℝ) ≤ ((p ^ M).totient : ℝ) := by exact_mod_cast hphi_ge2 M hM
      have hcM0 : 0 < c ^ M := pow_pos hc0 M
      have hcM1 : c ^ M < 1 := pow_lt_one₀ hc0.le hc1 (by omega)
      exact div_le_div_of_nonneg_right (by nlinarith) (by linarith)
  exact ⟨hcore, hl2_lim, hl1_lim, hc_lim⟩

/-! ## 4. Principal Declaration `#692` -/

/-- **Principal Declaration `#692`
(`fixed_sum_suffix_convolution_and_char_spectrum_nogo_core`):**
Bundles the unconditional non-closing Wave L7/L12 theorems (`collatz_conjecture_closed = false`;
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides, zero legacy
`#613`/`#614`/`#689` hub imports):
1. Exact negative-hypergeometric weight normalisation and exact suffix-convolution factorisation
   for both conditional bulk-saddle ratios `R_M^{(≤ k)}` and Dirichlet characters of conductor
   dividing `p^k` (`∀` odd prime `p`, `1 ≤ k < M ≤ S`).
2. Negative-binomial mass normalisation and pointwise + bounded-convolution scaling limit as
   `M → ∞`, `S_M / M → s > 1` (`q = 1 - 1 / s`).
3. Exact multiplicative Parseval identity, `ℓ¹` lower-bound obstruction, `L²` criticality factor
   (`= 1` at `(3, 1)`, `5/3` at `(5, 1)`, `> 1` for `2^α > 3/2` at `p = 5`), and random-bin `ℓ¹`
   divergence threshold (`p = 3, s = 2`; `p = 5, s = 2, 3`).
4. Universal `SB #677` uniform-character `L²`-blindness witness `detPosUnitRatio`:
   `‖Ñ_M(χ)‖ = (1 - c^M) / (φ(p^M) - 1)` for all `χ ≠ 1`, so `L² → 0` and `ℓ¹ → 1` while
   `min R = c^M → 0`. -/
theorem fixed_sum_suffix_convolution_and_char_spectrum_nogo_core :
    (∀ {p k M S : ℕ} [NeZero (p ^ M)] [NeZero (p ^ k)],
      p.Prime → p % 2 = 1 → 1 ≤ k → (hkM : k < M) → M ≤ S →
      (∑ T ∈ Finset.Icc k (S - (M - k)), negHypergeomWeight M k S T = 1) ∧
      (∀ u : ZMod (p ^ k),
        condBulkSaddleRatio p M k S hkM.le u =
          ∑ T ∈ Finset.Icc k (S - (M - k)),
            negHypergeomWeight M k S T * bulkSaddleRatio p k T u) ∧
      (∀ χ_k : DirichletCharacter ℂ (p ^ k),
        normCharSum p M S (DirichletCharacter.changeLevel (pow_dvd_pow p hkM.le) χ_k) =
          ∑ T ∈ Finset.Icc k (S - (M - k)),
            (negHypergeomWeight M k S T : ℂ) * normCharSum p k T χ_k)) ∧
    (∀ {p k : ℕ} [NeZero (p ^ k)] {s : ℝ} {S : ℕ → ℕ},
      p.Prime → p % 2 = 1 → 1 ≤ k → 1 < s →
      Tendsto (fun M : ℕ => (S M : ℝ) / (M : ℝ)) atTop (nhds s) →
      HasSum (fun j : ℕ => negBinomWeight k (1 - 1 / s) (k + j)) 1 ∧
      (∀ χ_k : DirichletCharacter ℂ (p ^ k),
        Tendsto (fun M : ℕ =>
          ∑ T ∈ Finset.Icc k (S M - (M - k)),
            (negHypergeomWeight M k (S M) T : ℂ) * normCharSum p k T χ_k)
          atTop
          (nhds (∑' j : ℕ,
            (negBinomWeight k (1 - 1 / s) (k + j) : ℂ) * normCharSum p k (k + j) χ_k)))) ∧
    (∀ {n : ℕ} [NeZero n] (f : ZMod n → ℝ),
      ((n.totient : ℂ)⁻¹ *
        ∑ u ∈ Finset.univ.filter (fun x : ZMod n => IsUnit x), (f u : ℂ) = 1) →
      ((n.totient : ℝ)⁻¹ *
        ∑ u ∈ Finset.univ.filter (fun x : ZMod n => IsUnit x), ‖(f u : ℂ) - 1‖ ^ 2 =
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ n)).erase 1,
          ‖fourierCoeffUnits (fun x => (f x : ℂ)) χ‖ ^ 2) ∧
      (∀ {u : ZMod n} {ε : ℝ}, IsUnit u → f u ≤ ε →
        1 - ε ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ n)).erase 1,
          ‖fourierCoeffUnits (fun x => (f x : ℂ)) χ‖)) ∧
    (l2CritFactor 3 1 = 1 ∧ l2CritFactor 5 1 = 5 / 3 ∧
      (∀ α : ℝ, (3 / 2 : ℝ) < (2 : ℝ) ^ α → 1 < l2CritFactor 5 α)) ∧
    (binomEnt 2 < 2 * Real.log (3 : ℝ) ∧
      binomEnt 2 < 2 * Real.log (5 : ℝ) ∧
      binomEnt 3 < 2 * Real.log (5 : ℝ)) ∧
    (∀ {p : ℕ} {c : ℝ}, (hp : p.Prime) → p % 2 = 1 → 0 < c → c < 1 →
      (∀ (M : ℕ) (_hM : 1 ≤ M),
        letI : NeZero (p ^ M) := ⟨(pow_pos hp.pos M).ne'⟩
        (∀ χ : DirichletCharacter ℂ (p ^ M), χ ≠ 1 →
          ‖fourierCoeffUnits (fun u => (detPosUnitRatio p M c u : ℂ)) χ‖ =
            (1 - c ^ M) / (((p ^ M).totient : ℝ) - 1)) ∧
        (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (p ^ M))).erase 1,
          ‖fourierCoeffUnits (fun u => (detPosUnitRatio p M c u : ℂ)) χ‖ ^ 2 =
            (1 - c ^ M) ^ 2 / (((p ^ M).totient : ℝ) - 1)) ∧
        (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (p ^ M))).erase 1,
          ‖fourierCoeffUnits (fun u => (detPosUnitRatio p M c u : ℂ)) χ‖ = 1 - c ^ M)) ∧
      Tendsto (fun M : ℕ => (1 - c ^ M) ^ 2 / (((p ^ M).totient : ℝ) - 1)) atTop (nhds 0) ∧
      Tendsto (fun M : ℕ => 1 - c ^ M) atTop (nhds 1) ∧
      Tendsto (fun M : ℕ => c ^ M) atTop (nhds 0)) := by
  refine ⟨fun hp ho hk hkM hMS =>
      ⟨negHypergeomWeight_sum_eq_one hk hkM hMS,
       fixed_sum_ratio_cond_eq hp ho hk hkM hMS,
       fixed_sum_char_suffix_convolution_exact hp ho hk hkM hMS⟩,
    fun {p k} _ {s S} hp ho hk hs hS =>
      ⟨negBinomWeight_hasSum_one hk
          (by rw [sub_pos, div_lt_one (by linarith)]; exact hs)
          (by linarith [div_pos one_pos (show 0 < s by linarith)]),
       fixed_sum_char_scaling_limit hp ho hk hs hS⟩,
    fun f hm => ⟨fourier_parseval_units (fun x => (f x : ℂ)) hm,
      fun hu hle => l1_fourier_lower_bound_of_min f hm hu hle⟩,
    l2CritFactor_evals,
    ⟨random_bin_l1_divergence_threshold.2.1,
     random_bin_l1_divergence_threshold.2.2.1,
     random_bin_l1_divergence_threshold.2.2.2⟩,
    fun hp ho hc0 hc1 => by
      have hd := detPosUnitRatio_uniform_char_blindness hp ho hc0 hc1
      exact ⟨fun M hM => by
          have h := hd.1 M hM
          exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩,
        hd.2.1, hd.2.2.1, hd.2.2.2⟩⟩

end

end CollatzAnalytic.FixedSumSuffixConvolutionAndCharSpectrumNoGoCore

-- APAF Bioinformatics | FixedSumSuffixConvolutionAndCharSpectrumNoGoCore.lean | Approved | 2026-12-27
