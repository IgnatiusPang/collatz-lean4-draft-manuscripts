/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import CollatzAnalytic.KrasikovAdditiveBlockConvolutionAndMultiFactorQ1Base
import CollatzAnalytic.KrasikovSubexpMinToQ1Bridge

/-!
# Parseval Pigeonhole Obstruction (`DE-0485`) & Multi-Factor `Q1` Reduction (`SB #678` Core)

Unconditional, non-closing Side-A companion to
`KrasikovAdditiveBlockConvolutionAndMultiFactorQ1Base` (`collatz_conjecture_closed = false`; zero
`sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy
`#613`/`#614`/`#689` hubs):

1. **Unconditional 2-Factor Parseval Pigeonhole Obstruction (`DE-0485` formal explanation):**
   - `parseval_support_card_floor`: any real probability measure `μ` on `ZMod N` supported on `S`
     satisfies `∑_ξ ‖μ̂(ξ)‖² ≥ N / |S|` (and `∑_{ξ ≠ 0} ‖μ̂(ξ)‖² ≥ N / |S| - 1`).
   - `parseval_p_pow_support_floor` & `parseval_addSubgroup_coset_floor`: for `N = p^M` and
     `L₁ + L₂ = M`, any support (including any additive subgroup or coset) of cardinality `≤ p^{L₂}`
     enforces `∑_ξ ‖μ̂(ξ)‖² ≥ p^{L₁}`.
   - `two_factor_l2_product_floor` & `two_factor_p_pow_balanced_floor`: Cauchy-Schwarz enforces
     `‖μ̂₁‖_{ℓ²} · ‖μ̂₂‖_{ℓ²} ≥ N / √(|S₁| · |S₂|)`, hitting `p^{M/2}` whenever `|S₁| ≤ p^{L₁}`,
     `|S₂| ≤ p^{L₂}`, `L₁ + L₂ = M`.
   - `uniform_on_finset_parseval_eq` & `de0485_p3_balanced_sharpness_witness`: exact equality
     sharpness witnesses at arbitrary nonempty `S` and explicitly at `p = 3, L₁ = L₂ = 1, M = 2`.
2. **Multi-Factor Additive Minor-Arc `ℓ¹` / Shell-Spectral-Gap Reduction to `SB #676`:**
   - `r_factor_fourier_inversion_lower_bound` & `r_factor_shell_decomposed_lower_bound`.
   - `multifactor_minor_arc_l1_implies_fekete_floor_one` &
     `multifactor_shell_gap_implies_fekete_floor_one`, feeding directly into `SB #676`
     (`eventually_subexp_min_stat_implies_fekete_floor_one`) to close `feketeKrasikovFloor p α = 1`.
   - `p3_equal_block_convolution_nonvacuous_witness` &
     `p7_dead_coset_no_multifactor_minor_arc_dominance` (honest `p = 7` dead-coset falsifier).
3. **Principal Declaration (`SB #678`):**
   `krasikov_additive_block_convolution_and_multi_factor_q1_core`.

Scope note: this module proves the exact Way 1 additive-block factorisation, the unconditional
`r = 2` Parseval obstruction (`DE-0485`), and the conditional reduction into `SB #676`. It does
**not** prove the open minor-arc spectral gap for Collatz, and `collatz_conjecture_closed = false`.
-/

namespace CollatzAnalytic.KrasikovAdditiveBlockConvolutionAndMultiFactorQ1Core

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open CollatzAnalytic.KrasikovConductorFourierCocycleBase
open CollatzAnalytic.KrasikovAdditiveBlockConvolutionAndMultiFactorQ1Base
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovSubexpMinToQ1Bridge

/-! ## 1. Unconditional 2-Factor Parseval Pigeonhole Obstruction (`DE-0485`) -/

/-- Exact support non-emptiness derived from unit mass. -/
lemma support_nonempty_of_sum_one {N : ℕ} [NeZero N] (μ : ZMod N → ℝ)
    (hsum : ∑ x : ZMod N, μ x = 1) (S : Finset (ZMod N))
    (hsupp : ∀ x : ZMod N, x ∉ S → μ x = 0) : S.Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  subst hempty
  have hz : ∑ x : ZMod N, μ x = 0 := Finset.sum_eq_zero fun x _ => hsupp x (by simp)
  linarith

/-- **Exact Parseval Support-Cardinality Floor:**
For any real probability measure `μ` on `ZMod N` supported on `S`,
`N / |S| ≤ ∑_ξ ‖μ̂(ξ)‖²`. -/
theorem parseval_support_card_floor {N : ℕ} [NeZero N] (μ : ZMod N → ℝ)
    (hsum : ∑ x : ZMod N, μ x = 1) (S : Finset (ZMod N))
    (hsupp : ∀ x : ZMod N, x ∉ S → μ x = 0) :
    (N : ℝ) / (S.card : ℝ) ≤ ∑ ξ : ZMod N, ‖probAddFT N (fun x => (μ x : ℂ)) ξ‖ ^ 2 := by
  have hS_ne : S.Nonempty := support_nonempty_of_sum_one μ hsum S hsupp
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hsum_S : ∑ x ∈ S, μ x = 1 := by
    rw [← hsum]
    exact Finset.sum_subset (Finset.subset_univ S) fun x _ hx => hsupp x hx
  have hcs : (∑ x ∈ S, μ x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, (μ x) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) μ
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h
  rw [hsum_S, one_pow] at hcs
  have hnorm_sum : ∑ x : ZMod N, ‖(μ x : ℂ)‖ ^ 2 = ∑ x ∈ S, (μ x) ^ 2 := by
    have heq : ∀ x : ZMod N, ‖(μ x : ℂ)‖ ^ 2 = (μ x) ^ 2 := fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [heq]
    exact (Finset.sum_subset (Finset.subset_univ S) fun x _ hx => by rw [hsupp x hx]; norm_num).symm
  have hdiv : (1 : ℝ) / (S.card : ℝ) ≤ ∑ x : ZMod N, ‖(μ x : ℂ)‖ ^ 2 := by
    rw [hnorm_sum]
    exact (div_le_iff₀' hcard_pos).mpr hcs
  rw [parseval_probAddFT]
  calc (N : ℝ) / (S.card : ℝ) = (N : ℝ) * ((1 : ℝ) / (S.card : ℝ)) := by ring
    _ ≤ (N : ℝ) * ∑ x : ZMod N, ‖(μ x : ℂ)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg N)

/-- Non-trivial frequency Parseval floor: `N / |S| - 1 ≤ ∑_{ξ ≠ 0} ‖μ̂(ξ)‖²`. -/
theorem parseval_minor_arc_l2_floor {N : ℕ} [NeZero N] (μ : ZMod N → ℝ)
    (hsum : ∑ x : ZMod N, μ x = 1) (S : Finset (ZMod N))
    (hsupp : ∀ x : ZMod N, x ∉ S → μ x = 0) :
    (N : ℝ) / (S.card : ℝ) - 1 ≤
      ∑ ξ ∈ Finset.univ.erase (0 : ZMod N), ‖probAddFT N (fun x => (μ x : ℂ)) ξ‖ ^ 2 := by
  have htot := parseval_support_card_floor μ hsum S hsupp
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod N))] at htot
  have h0 : ‖probAddFT N (fun x => (μ x : ℂ)) 0‖ ^ 2 = 1 := by
    rw [probAddFT_zero]
    have hs : (∑ x : ZMod N, (μ x : ℂ)) = ((∑ x : ZMod N, μ x : ℝ) : ℂ) := by push_cast; rfl
    rw [hs, hsum, Complex.ofReal_one, norm_one, one_pow]
  linarith

/-- Prime-power specialisation (`DE-0485`): for `N = p^M`, `L₁ + L₂ = M`, and `|S| ≤ p^{L₂}`,
`∑_ξ ‖μ̂(ξ)‖² ≥ p^{L₁}`. -/
theorem parseval_p_pow_support_floor {p M L₁ L₂ : ℕ} [NeZero p] (hM : L₁ + L₂ = M)
    (μ : ZMod (p ^ M) → ℝ) (hsum : ∑ x : ZMod (p ^ M), μ x = 1)
    (S : Finset (ZMod (p ^ M))) (hsupp : ∀ x : ZMod (p ^ M), x ∉ S → μ x = 0)
    (hcard : S.card ≤ p ^ L₂) :
    (p : ℝ) ^ L₁ ≤ ∑ ξ : ZMod (p ^ M), ‖probAddFT (p ^ M) (fun x => (μ x : ℂ)) ξ‖ ^ 2 := by
  have hS_ne : S.Nonempty := support_nonempty_of_sum_one μ hsum S hsupp
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hle : (p : ℝ) ^ L₁ ≤ ((p ^ M : ℕ) : ℝ) / (S.card : ℝ) := by
    rw [le_div_iff₀ hcard_pos, show ((p ^ M : ℕ) : ℝ) = (p : ℝ) ^ L₁ * (p : ℝ) ^ L₂ by
      rw [← hM, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (pow_nonneg hp_pos.le L₁)
  exact hle.trans (parseval_support_card_floor μ hsum S hsupp)

/-- Subgroup/coset specialisation on `ZMod (p ^ M)`: any probability measure supported on a coset
`a + H` of an additive subgroup `H` with `Fintype.card H ≤ p ^ L₂` satisfies
`∑_ξ ‖μ̂(ξ)‖² ≥ p ^ L₁`. -/
theorem parseval_addSubgroup_coset_floor {p M L₁ L₂ : ℕ} [NeZero p] (hM : L₁ + L₂ = M)
    (a : ZMod (p ^ M)) (H : AddSubgroup (ZMod (p ^ M)))
    (hH_card : Nat.card H ≤ p ^ L₂)
    (μ : ZMod (p ^ M) → ℝ) (hsum : ∑ x : ZMod (p ^ M), μ x = 1)
    (hsupp : ∀ x : ZMod (p ^ M), x - a ∉ H → μ x = 0) :
    (p : ℝ) ^ L₁ ≤ ∑ ξ : ZMod (p ^ M), ‖probAddFT (p ^ M) (fun x => (μ x : ℂ)) ξ‖ ^ 2 := by
  let S : Finset (ZMod (p ^ M)) := Finset.univ.filter fun x => x - a ∈ H
  have hS_supp : ∀ x : ZMod (p ^ M), x ∉ S → μ x = 0 := fun x hx =>
    hsupp x (by simpa [S] using hx)
  have hS_card : S.card ≤ p ^ L₂ := by
    have heq : S.card = Fintype.card H := by
      refine Finset.card_bij (fun x hx => (⟨x - a, (Finset.mem_filter.mp hx).2⟩ : H))
        (fun _ _ => Finset.mem_univ _)
        (fun x₁ _ x₂ _ h => sub_left_injective (congr_arg Subtype.val h))
        (fun y _ => ⟨y.1 + a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [y.2]⟩, by
          apply Subtype.ext; simp⟩)
    rw [heq, ← Nat.card_eq_fintype_card]
    exact hH_card
  exact parseval_p_pow_support_floor hM μ hsum S hS_supp hS_card

/-- **Two-Factor `ℓ²` Product Floor (`DE-0485`):**
For any two real probability measures `μ₁, μ₂` on `ZMod N` supported on `S₁, S₂`,
`N / √(|S₁| · |S₂|) ≤ ‖μ̂₁‖_{ℓ²} · ‖μ̂₂‖_{ℓ²}`. -/
theorem two_factor_l2_product_floor {N : ℕ} [NeZero N]
    (μ₁ μ₂ : ZMod N → ℝ)
    (hsum₁ : ∑ x : ZMod N, μ₁ x = 1) (hsum₂ : ∑ x : ZMod N, μ₂ x = 1)
    (S₁ S₂ : Finset (ZMod N))
    (hsupp₁ : ∀ x : ZMod N, x ∉ S₁ → μ₁ x = 0)
    (hsupp₂ : ∀ x : ZMod N, x ∉ S₂ → μ₂ x = 0) :
    (N : ℝ) / Real.sqrt ((S₁.card : ℝ) * (S₂.card : ℝ)) ≤
      Real.sqrt (∑ ξ : ZMod N, ‖probAddFT N (fun x => (μ₁ x : ℂ)) ξ‖ ^ 2) *
        Real.sqrt (∑ ξ : ZMod N, ‖probAddFT N (fun x => (μ₂ x : ℂ)) ξ‖ ^ 2) := by
  have h1 := parseval_support_card_floor μ₁ hsum₁ S₁ hsupp₁
  have h2 := parseval_support_card_floor μ₂ hsum₂ S₂ hsupp₂
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have h1_nn : (0 : ℝ) ≤ (N : ℝ) / (S₁.card : ℝ) := div_nonneg hN_nn (Nat.cast_nonneg _)
  have h2_nn : (0 : ℝ) ≤ (N : ℝ) / (S₂.card : ℝ) := div_nonneg hN_nn (Nat.cast_nonneg _)
  have hprod : ((N : ℝ) / (S₁.card : ℝ)) * ((N : ℝ) / (S₂.card : ℝ)) ≤
      (∑ ξ : ZMod N, ‖probAddFT N (fun x => (μ₁ x : ℂ)) ξ‖ ^ 2) *
        (∑ ξ : ZMod N, ‖probAddFT N (fun x => (μ₂ x : ℂ)) ξ‖ ^ 2) :=
    mul_le_mul h1 h2 h2_nn (h1_nn.trans h1)
  have hsqrt := Real.sqrt_le_sqrt hprod
  rw [Real.sqrt_mul (h1_nn.trans h1)] at hsqrt
  have hlhs : (N : ℝ) / Real.sqrt ((S₁.card : ℝ) * (S₂.card : ℝ)) =
      Real.sqrt (((N : ℝ) / (S₁.card : ℝ)) * ((N : ℝ) / (S₂.card : ℝ))) := by
    rw [show ((N : ℝ) / (S₁.card : ℝ)) * ((N : ℝ) / (S₂.card : ℝ)) =
          (N : ℝ) ^ 2 / ((S₁.card : ℝ) * (S₂.card : ℝ)) by ring,
        Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hN_nn]
  rwa [hlhs]

/-- **Balanced 2-Factor Prime-Power Floor (`p^{M/2}` Ceiling):**
For `N = p^M`, `L₁ + L₂ = M`, `|S₁| ≤ p^{L₁}`, `|S₂| ≤ p^{L₂}`,
`p^{M/2} ≤ ‖μ̂₁‖_{ℓ²} · ‖μ̂₂‖_{ℓ²}`. -/
theorem two_factor_p_pow_balanced_floor {p M L₁ L₂ : ℕ} [NeZero p] (hM : L₁ + L₂ = M)
    (μ₁ μ₂ : ZMod (p ^ M) → ℝ)
    (hsum₁ : ∑ x : ZMod (p ^ M), μ₁ x = 1) (hsum₂ : ∑ x : ZMod (p ^ M), μ₂ x = 1)
    (S₁ S₂ : Finset (ZMod (p ^ M)))
    (hsupp₁ : ∀ x : ZMod (p ^ M), x ∉ S₁ → μ₁ x = 0)
    (hsupp₂ : ∀ x : ZMod (p ^ M), x ∉ S₂ → μ₂ x = 0)
    (hcard₁ : S₁.card ≤ p ^ L₁) (hcard₂ : S₂.card ≤ p ^ L₂) :
    (p : ℝ) ^ ((M : ℝ) / 2) ≤
      Real.sqrt (∑ ξ : ZMod (p ^ M), ‖probAddFT (p ^ M) (fun x => (μ₁ x : ℂ)) ξ‖ ^ 2) *
        Real.sqrt (∑ ξ : ZMod (p ^ M), ‖probAddFT (p ^ M) (fun x => (μ₂ x : ℂ)) ξ‖ ^ 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hS₁_ne := support_nonempty_of_sum_one μ₁ hsum₁ S₁ hsupp₁
  have hS₂_ne := support_nonempty_of_sum_one μ₂ hsum₂ S₂ hsupp₂
  have hprod_le : (S₁.card : ℝ) * (S₂.card : ℝ) ≤ (p : ℝ) ^ M := by
    calc (S₁.card : ℝ) * (S₂.card : ℝ)
        ≤ (p : ℝ) ^ L₁ * (p : ℝ) ^ L₂ :=
          mul_le_mul (by exact_mod_cast hcard₁) (by exact_mod_cast hcard₂)
            (Nat.cast_nonneg _) (pow_nonneg hp_pos.le _)
      _ = (p : ℝ) ^ M := by rw [← pow_add, hM]
  have hsqrt_le : Real.sqrt ((S₁.card : ℝ) * (S₂.card : ℝ)) ≤ Real.sqrt ((p : ℝ) ^ M) :=
    Real.sqrt_le_sqrt hprod_le
  have hsqrt_pos : 0 < Real.sqrt ((S₁.card : ℝ) * (S₂.card : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hS₁_ne.card_pos)
      (Nat.cast_pos.mpr hS₂_ne.card_pos))
  have hpow_eq : (p : ℝ) ^ ((M : ℝ) / 2) = ((p ^ M : ℕ) : ℝ) / Real.sqrt ((p : ℝ) ^ M) := by
    rw [Nat.cast_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (p : ℝ) M,
        ← Real.rpow_mul hp_pos.le, show (M : ℝ) * (1 / 2) = (M : ℝ) / 2 by ring,
        ← Real.rpow_sub hp_pos, show (M : ℝ) - (M : ℝ) / 2 = (M : ℝ) / 2 by ring]
  calc (p : ℝ) ^ ((M : ℝ) / 2)
      = ((p ^ M : ℕ) : ℝ) / Real.sqrt ((p : ℝ) ^ M) := hpow_eq
    _ ≤ ((p ^ M : ℕ) : ℝ) / Real.sqrt ((S₁.card : ℝ) * (S₂.card : ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hsqrt_pos hsqrt_le
    _ ≤ _ := two_factor_l2_product_floor μ₁ μ₂ hsum₁ hsum₂ S₁ S₂ hsupp₁ hsupp₂

/-- Uniform probability measure on a finite subset `S ⊆ ZMod N`. -/
def uniformOnFinset {N : ℕ} (S : Finset (ZMod N)) (x : ZMod N) : ℝ :=
  if x ∈ S then (S.card : ℝ)⁻¹ else 0

/-- **Exact Sharpness Witness for Parseval Floor:**
The uniform probability measure on any nonempty `S : Finset (ZMod N)` attains exact equality
`∑_ξ ‖μ̂_S(ξ)‖² = N / |S|`. -/
theorem uniform_on_finset_parseval_eq {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (hS : S.Nonempty) :
    (∀ x, 0 ≤ uniformOnFinset S x) ∧
    (∑ x : ZMod N, uniformOnFinset S x = 1) ∧
    (∑ ξ : ZMod N, ‖probAddFT N (fun x => (uniformOnFinset S x : ℂ)) ξ‖ ^ 2 =
      (N : ℝ) / (S.card : ℝ)) := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hnn : ∀ x, 0 ≤ uniformOnFinset S x := fun x => by
    unfold uniformOnFinset; split_ifs <;> positivity
  have hsum : ∑ x : ZMod N, uniformOnFinset S x = 1 := by
    unfold uniformOnFinset
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hsq : ∑ x : ZMod N, ‖(uniformOnFinset S x : ℂ)‖ ^ 2 = (S.card : ℝ)⁻¹ := by
    have heq : ∀ x : ZMod N, ‖(uniformOnFinset S x : ℂ)‖ ^ 2 =
        if x ∈ S then ((S.card : ℝ)⁻¹) ^ 2 else 0 := fun x => by
      unfold uniformOnFinset
      split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hcard_pos.le)]
      · simp
    simp_rw [heq]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, sq, ← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul]
  refine ⟨hnn, hsum, ?_⟩
  rw [parseval_probAddFT, hsq, div_eq_mul_inv]

/-- **Explicit `DE-0485` Sharpness & Non-Vacuity Witness (`p = 3, L₁ = L₂ = 1, M = 2, N = 9`):**
`S₁ = {0, 1, 2}` and `S₂ = {0, 3, 6}` attain `‖μ̂₁‖_{ℓ²} = √3`, `‖μ̂₂‖_{ℓ²} = √3`, and
`‖μ̂₁‖_{ℓ²} · ‖μ̂₂‖_{ℓ²} = 3 = 3^{2/2}` with exact equality. -/
theorem de0485_p3_balanced_sharpness_witness :
    let S₁ : Finset (ZMod 9) := {0, 1, 2}
    let S₂ : Finset (ZMod 9) := {0, 3, 6}
    S₁.card = 3 ∧ S₂.card = 3 ∧
    (∑ ξ : ZMod 9, ‖probAddFT 9 (fun x => (uniformOnFinset S₁ x : ℂ)) ξ‖ ^ 2 = 3) ∧
    (∑ ξ : ZMod 9, ‖probAddFT 9 (fun x => (uniformOnFinset S₂ x : ℂ)) ξ‖ ^ 2 = 3) ∧
    (Real.sqrt (∑ ξ : ZMod 9, ‖probAddFT 9 (fun x => (uniformOnFinset S₁ x : ℂ)) ξ‖ ^ 2) *
      Real.sqrt (∑ ξ : ZMod 9, ‖probAddFT 9 (fun x => (uniformOnFinset S₂ x : ℂ)) ξ‖ ^ 2) =
      (3 : ℝ) ^ ((2 : ℝ) / 2)) := by
  let S₁ : Finset (ZMod 9) := {0, 1, 2}
  let S₂ : Finset (ZMod 9) := {0, 3, 6}
  have hc₁ : S₁.card = 3 := by decide
  have hc₂ : S₂.card = 3 := by decide
  have h1 := (uniform_on_finset_parseval_eq S₁ (by decide)).2.2
  have h2 := (uniform_on_finset_parseval_eq S₂ (by decide)).2.2
  rw [hc₁] at h1; rw [hc₂] at h2
  have h1' : ∑ ξ : ZMod 9, ‖probAddFT 9 (fun x => (uniformOnFinset S₁ x : ℂ)) ξ‖ ^ 2 = 3 := by
    norm_num at h1 ⊢; exact h1
  have h2' : ∑ ξ : ZMod 9, ‖probAddFT 9 (fun x => (uniformOnFinset S₂ x : ℂ)) ξ‖ ^ 2 = 3 := by
    norm_num at h2 ⊢; exact h2
  refine ⟨hc₁, hc₂, h1', h2', ?_⟩
  rw [h1', h2', Real.mul_self_sqrt (by norm_num)]
  norm_num

/-! ## 2. Multi-Factor Minor-Arc `ℓ¹` / Shell-Gap Reduction to `SB #676` -/

/-- Exact `r`-factor Fourier inversion lower bound for real-valued shifted block convolutions. -/
theorem r_factor_fourier_inversion_lower_bound {N r : ℕ} [NeZero N]
    (s : Fin r → ZMod N) (μ : Fin r → ZMod N → ℝ)
    (hsum : ∀ i : Fin r, ∑ x : ZMod N, μ i x = 1)
    (ν : ZMod N → ℝ)
    (hν : ∀ x : ZMod N, (ν x : ℂ) = finAddConv N (fun i => pushMul N (s i) (fun y => (μ i y : ℂ))) x)
    (x : ZMod N) :
    ((N : ℝ)⁻¹) *
        (1 - ∑ ξ ∈ Finset.univ.erase (0 : ZMod N),
          ∏ i : Fin r, ‖probAddFT N (fun y => (μ i y : ℂ)) (s i * ξ)‖) ≤ ν x := by
  have hν_sum : ∑ y : ZMod N, ν y = 1 := by
    have hc : ((∑ y : ZMod N, ν y : ℝ) : ℂ) = 1 := by
      push_cast
      simp_rw [hν]
      exact finAddConv_shifted_sum_eq_one s (fun i y => (μ i y : ℂ)) fun i => by
        have h : (∑ y : ZMod N, (μ i y : ℂ)) = ((∑ y : ZMod N, μ i y : ℝ) : ℂ) := by push_cast; rfl
        rw [h, hsum i, Complex.ofReal_one]
    exact_mod_cast hc
  have hft : ∀ ξ : ZMod N,
      ‖probAddFT N (fun y => (ν y : ℂ)) ξ‖ =
        ∏ i : Fin r, ‖probAddFT N (fun y => (μ i y : ℂ)) (s i * ξ)‖ := fun ξ => by
    have heq : (fun y => (ν y : ℂ)) =
        finAddConv N (fun i => pushMul N (s i) (fun y => (μ i y : ℂ))) := funext hν
    rw [heq, probAddFT_finAddConv_shifted, norm_prod]
  have hbase := fourier_inversion_real_lower_bound ν hν_sum x
  simpa only [hft] using hbase

/-- Subadditivity of sums of non-negative functions over finite unions. -/
lemma sum_biUnion_le_of_nonneg {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (s : Finset ι) (t : ι → Finset α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi]
      have hadd := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg fun a _ => hf a
      calc ∑ a ∈ t i ∪ s.biUnion t, f a
          ≤ ∑ a ∈ t i, f a + ∑ a ∈ s.biUnion t, f a := by linarith
        _ ≤ ∑ a ∈ t i, f a + ∑ j ∈ s, ∑ a ∈ t j, f a := by linarith

/-- Conductor-shell-decomposed `r`-factor Fourier inversion lower bound:
for any `major` containing `0` and any finite cover `shells` of `Finset.univ \ major` with
per-shell product `ℓ¹` bounds `B t`,
`ν x ≥ N⁻¹ * (1 - ∑_{ξ ∈ major \ {0}} ∏ ‖μ̂_i(s_i ξ)‖ - ∑_{t ∈ shells} B t)`. -/
theorem r_factor_shell_decomposed_lower_bound {N r : ℕ} [NeZero N] {ι : Type*} [DecidableEq ι]
    (s : Fin r → ZMod N) (μ : Fin r → ZMod N → ℝ)
    (hsum : ∀ i : Fin r, ∑ x : ZMod N, μ i x = 1)
    (ν : ZMod N → ℝ)
    (hν : ∀ x : ZMod N, (ν x : ℂ) = finAddConv N (fun i => pushMul N (s i) (fun y => (μ i y : ℂ))) x)
    (major : Finset (ZMod N)) (h0 : (0 : ZMod N) ∈ major)
    (shells : Finset ι) (shellOf : ι → Finset (ZMod N)) (B : ι → ℝ)
    (hcover : Finset.univ \ major ⊆ shells.biUnion shellOf)
    (hbound : ∀ t ∈ shells,
      ∑ ξ ∈ shellOf t, ∏ i : Fin r, ‖probAddFT N (fun y => (μ i y : ℂ)) (s i * ξ)‖ ≤ B t)
    (x : ZMod N) :
    ((N : ℝ)⁻¹) *
        (1 - ∑ ξ ∈ major.erase 0, ∏ i : Fin r, ‖probAddFT N (fun y => (μ i y : ℂ)) (s i * ξ)‖ -
          ∑ t ∈ shells, B t) ≤ ν x := by
  have hν_sum : ∑ y : ZMod N, ν y = 1 := by
    have hc : ((∑ y : ZMod N, ν y : ℝ) : ℂ) = 1 := by
      push_cast
      simp_rw [hν]
      exact finAddConv_shifted_sum_eq_one s (fun i y => (μ i y : ℂ)) fun i => by
        have h : (∑ y : ZMod N, (μ i y : ℂ)) = ((∑ y : ZMod N, μ i y : ℝ) : ℂ) := by push_cast; rfl
        rw [h, hsum i, Complex.ofReal_one]
    exact_mod_cast hc
  have hft : ∀ ξ : ZMod N,
      ‖probAddFT N (fun y => (ν y : ℂ)) ξ‖ =
        ∏ i : Fin r, ‖probAddFT N (fun y => (μ i y : ℂ)) (s i * ξ)‖ := fun ξ => by
    have heq : (fun y => (ν y : ℂ)) =
        finAddConv N (fun i => pushMul N (s i) (fun y => (μ i y : ℂ))) := funext hν
    rw [heq, probAddFT_finAddConv_shifted, norm_prod]
  let g : ZMod N → ℝ := fun ξ => ∏ i : Fin r, ‖probAddFT N (fun y => (μ i y : ℂ)) (s i * ξ)‖
  have hg_nn : ∀ ξ : ZMod N, 0 ≤ g ξ := fun ξ => Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hminor : ∑ ξ ∈ Finset.univ \ major, g ξ ≤ ∑ t ∈ shells, B t := by
    calc ∑ ξ ∈ Finset.univ \ major, g ξ
        ≤ ∑ ξ ∈ shells.biUnion shellOf, g ξ := Finset.sum_le_sum_of_subset_of_nonneg hcover
            fun ξ _ _ => hg_nn ξ
      _ ≤ ∑ t ∈ shells, ∑ ξ ∈ shellOf t, g ξ := sum_biUnion_le_of_nonneg shells shellOf hg_nn
      _ ≤ ∑ t ∈ shells, B t := Finset.sum_le_sum hbound
  have hbase := fourier_inversion_major_minor_lower_bound ν hν_sum major h0 x
  simp_rw [hft] at hbase
  have hstep := mul_le_mul_of_nonneg_left (show
    1 - ∑ ξ ∈ major.erase 0, g ξ - ∑ t ∈ shells, B t ≤
      1 - ∑ ξ ∈ major.erase 0, g ξ - ∑ ξ ∈ Finset.univ \ major, g ξ by linarith)
    (inv_nonneg.mpr (Nat.cast_nonneg N))
  exact hstep.trans hbase

/-- **Multi-Factor Minor-Arc `ℓ¹` Reduction directly to `SB #676` (`Q1`):**
If `statSyracuseDensity p 1 α M r` is eventually bounded below by `c_scale * (p^{1+M}) * ν_M(r)`
where `ν_M` is an `r_M`-fold shifted additive block convolution with minor-arc `ℓ¹` product sum
`≤ 1 - f M` (`f M > 0` eventually, `(f M)^(1/M) → 1`), then `feketeKrasikovFloor p α = 1`. -/
theorem multifactor_minor_arc_l1_implies_fekete_floor_one {p : ℕ} [NeZero p] {α c_scale : ℝ}
    {f : ℕ → ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) (hc : 0 < c_scale)
    (hf_pos : ∀ᶠ M : ℕ in atTop, 0 < f M)
    (hf_lim : Tendsto (fun M : ℕ => (f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1))
    (hdom : ∀ᶠ M : ℕ in atTop,
      ∃ (rM : ℕ) (s : Fin rM → ZMod (p ^ (1 + M))) (μ : Fin rM → ZMod (p ^ (1 + M)) → ℝ)
        (ν : ZMod (p ^ (1 + M)) → ℝ),
        (∀ i : Fin rM, ∑ x : ZMod (p ^ (1 + M)), μ i x = 1) ∧
        (∀ x : ZMod (p ^ (1 + M)),
          (ν x : ℂ) = finAddConv (p ^ (1 + M)) (fun i => pushMul (p ^ (1 + M)) (s i) (fun y => (μ i y : ℂ))) x) ∧
        (∑ ξ ∈ Finset.univ.erase (0 : ZMod (p ^ (1 + M))),
          ∏ i : Fin rM, ‖probAddFT (p ^ (1 + M)) (fun y => (μ i y : ℂ)) (s i * ξ)‖ ≤ 1 - f M) ∧
        (∀ r ∈ coprimeModP p (1 + M),
          c_scale * (((p ^ (1 + M) : ℕ) : ℝ) * ν (r : ZMod (p ^ (1 + M)))) ≤
            statSyracuseDensity p 1 α M r)) :
    feketeKrasikovFloor p α = 1 := by
  have hf'_pos : ∀ᶠ M : ℕ in atTop, 0 < c_scale * f M :=
    hf_pos.mono fun M hM => mul_pos hc hM
  have hf'_lim : Tendsto (fun M : ℕ => (c_scale * f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1) := by
    have hm := (const_rpow_one_div_tendsto_one hc).mul hf_lim
    rw [mul_one] at hm
    exact hm.congr' (hf_pos.mono fun M hM => (Real.mul_rpow hc.le hM.le).symm)
  have hf'_le : ∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + M),
      c_scale * f M ≤ statSyracuseDensity p 1 α M r :=
    hdom.mono fun M ⟨rM, s, μ, ν, hsum, hν, hl1, hge⟩ r hr => by
      have hN_pos : (0 : ℝ) < ((p ^ (1 + M) : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hp.pos _)
      have hinv := r_factor_fourier_inversion_lower_bound s μ hsum ν hν (r : ZMod (p ^ (1 + M)))
      have hf_le_nu : (((p ^ (1 + M) : ℕ) : ℝ)⁻¹) * f M ≤ ν (r : ZMod (p ^ (1 + M))) :=
        (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hN_pos.le)).trans hinv
      have hmul : f M ≤ ((p ^ (1 + M) : ℕ) : ℝ) * ν (r : ZMod (p ^ (1 + M))) := by
        have h := mul_le_mul_of_nonneg_left hf_le_nu hN_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul] at h
      exact (mul_le_mul_of_nonneg_left hmul hc.le).trans (hge r hr)
  exact eventually_subexp_min_stat_implies_fekete_floor_one hp hp_odd hα hf'_pos hf'_lim hf'_le

/-- **Shell-Spectral-Gap Reduction directly to `SB #676` (`Q1`):**
Shell-decomposed variant allowing an arbitrary major-arc set `major` containing `0` and a finite
cover `shells` of `univ \ major` with per-shell product bounds `B t`. -/
theorem multifactor_shell_gap_implies_fekete_floor_one {p : ℕ} [NeZero p] {α c_scale : ℝ}
    {f : ℕ → ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α) (hc : 0 < c_scale)
    (hf_pos : ∀ᶠ M : ℕ in atTop, 0 < f M)
    (hf_lim : Tendsto (fun M : ℕ => (f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1))
    (hdom : ∀ᶠ M : ℕ in atTop,
      ∃ (rM : ℕ) (s : Fin rM → ZMod (p ^ (1 + M))) (μ : Fin rM → ZMod (p ^ (1 + M)) → ℝ)
        (ν : ZMod (p ^ (1 + M)) → ℝ) (major : Finset (ZMod (p ^ (1 + M))))
        (shells : Finset ℕ) (shellOf : ℕ → Finset (ZMod (p ^ (1 + M)))) (B : ℕ → ℝ),
        (0 : ZMod (p ^ (1 + M))) ∈ major ∧
        (Finset.univ \ major ⊆ shells.biUnion shellOf) ∧
        (∀ i : Fin rM, ∑ x : ZMod (p ^ (1 + M)), μ i x = 1) ∧
        (∀ x : ZMod (p ^ (1 + M)),
          (ν x : ℂ) = finAddConv (p ^ (1 + M)) (fun i => pushMul (p ^ (1 + M)) (s i) (fun y => (μ i y : ℂ))) x) ∧
        (∀ t ∈ shells,
          ∑ ξ ∈ shellOf t,
            ∏ i : Fin rM, ‖probAddFT (p ^ (1 + M)) (fun y => (μ i y : ℂ)) (s i * ξ)‖ ≤ B t) ∧
        (∑ ξ ∈ major.erase 0,
            ∏ i : Fin rM, ‖probAddFT (p ^ (1 + M)) (fun y => (μ i y : ℂ)) (s i * ξ)‖ +
          ∑ t ∈ shells, B t ≤ 1 - f M) ∧
        (∀ r ∈ coprimeModP p (1 + M),
          c_scale * (((p ^ (1 + M) : ℕ) : ℝ) * ν (r : ZMod (p ^ (1 + M)))) ≤
            statSyracuseDensity p 1 α M r)) :
    feketeKrasikovFloor p α = 1 := by
  refine multifactor_minor_arc_l1_implies_fekete_floor_one hp hp_odd hα hc hf_pos hf_lim ?_
  refine hdom.mono fun M ⟨rM, s, μ, ν, major, shells, shellOf, B, h0, hcov, hsum, hν, hbd, htot, hge⟩ => ?_
  refine ⟨rM, s, μ, ν, hsum, hν, ?_, hge⟩
  let g : ZMod (p ^ (1 + M)) → ℝ :=
    fun ξ => ∏ i : Fin rM, ‖probAddFT (p ^ (1 + M)) (fun y => (μ i y : ℂ)) (s i * ξ)‖
  have hsplit : ∑ ξ ∈ Finset.univ.erase (0 : ZMod (p ^ (1 + M))), g ξ =
      ∑ ξ ∈ major.erase 0, g ξ + ∑ ξ ∈ Finset.univ \ major, g ξ := by
    have hunion : Finset.univ.erase (0 : ZMod (p ^ (1 + M))) =
        major.erase 0 ∪ (Finset.univ \ major) := by
      ext ξ
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_sdiff,
                 true_and]
      by_cases hξm : ξ ∈ major
      · simp [hξm]
      · exact ⟨fun _ => Or.inr hξm, fun _ hξ0 => hξm (hξ0 ▸ h0)⟩
    have hdisj : Disjoint (major.erase 0) (Finset.univ \ major) :=
      Finset.disjoint_left.mpr fun ξ h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_erase.mp h1).2
    rw [hunion, Finset.sum_union hdisj]
  have hminor : ∑ ξ ∈ Finset.univ \ major, g ξ ≤ ∑ t ∈ shells, B t :=
    (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _).trans
      ((sum_biUnion_le_of_nonneg shells shellOf fun _ => Finset.prod_nonneg fun _ _ => norm_nonneg _).trans
        (Finset.sum_le_sum hbd))
  change ∑ ξ ∈ Finset.univ.erase (0 : ZMod (p ^ (1 + M))), g ξ ≤ 1 - f M
  rw [hsplit]
  linarith

/-! ## 3. Non-Vacuity Witness & `p = 7` Dead-Coset Honesty Falsifier -/

/-- **Non-Vacuity Witness (`p = 3, L = 1, r = 2, Δ₁ = 1`):**
For the uniform block law on `{0, 1, 2} ⊆ ZMod (3 ^ (2 * 1))`, `syracuseBlockConv 3 1 2 1`
satisfies the exact 2-factor Fourier product identity and `2^Δ₁ * syracuseShiftBase = 3`. -/
theorem p3_equal_block_convolution_nonvacuous_witness :
    let μ_blk : ZMod (3 ^ (2 * 1)) → ℂ :=
      fun x => (uniformOnFinset ({0, 1, 2} : Finset (ZMod (3 ^ (2 * 1)))) x : ℂ)
    ((2 : ZMod (3 ^ (2 * 1))) ^ 1 * syracuseShiftBase 3 1 2 1 = (3 : ZMod (3 ^ (2 * 1)))) ∧
    (∀ ξ : ZMod (3 ^ (2 * 1)),
      probAddFT (3 ^ (2 * 1)) (syracuseBlockConv 3 1 2 1 μ_blk) ξ =
        probAddFT (3 ^ (2 * 1)) μ_blk ξ *
          probAddFT (3 ^ (2 * 1)) μ_blk (syracuseShiftBase 3 1 2 1 * ξ)) ∧
    (probAddFT (3 ^ (2 * 1)) (syracuseBlockConv 3 1 2 1 μ_blk) 0 = 1) := by
  let S : Finset (ZMod (3 ^ (2 * 1))) := {0, 1, 2}
  let μ_blk : ZMod (3 ^ (2 * 1)) → ℂ := fun x => (uniformOnFinset S x : ℂ)
  have hsum1 : ∑ x : ZMod (3 ^ (2 * 1)), μ_blk x = 1 := by
    have h := (uniform_on_finset_parseval_eq S (by decide)).2.1
    change ∑ x : ZMod (3 ^ (2 * 1)), (uniformOnFinset S x : ℂ) = 1
    exact_mod_cast h
  have hcompat : (2 : ZMod (3 ^ (2 * 1))) ^ 1 * syracuseShiftBase 3 1 2 1 =
      (3 : ZMod (3 ^ (2 * 1))) := by
    have h := two_pow_mul_syracuseShiftBase_pow (p := 3) (L := 1) (r := 2) (Δ₁ := 1) (i := 1) (by decide)
    simpa using h
  refine ⟨hcompat, fun ξ => ?_, ?_⟩
  · have h := probAddFT_syracuse_block_equal_sum (p := 3) (L := 1) (r := 2) (Δ₁ := 1) μ_blk ξ
    rw [Finset.prod_range_succ, Finset.prod_range_one] at h
    simpa only [pow_zero, one_mul, pow_one] using h
  · have h := probAddFT_syracuse_block_equal_sum (p := 3) (L := 1) (r := 2) (Δ₁ := 1) μ_blk 0
    have h0 : probAddFT (3 ^ (2 * 1)) μ_blk 0 = 1 := by rw [probAddFT_zero]; exact hsum1
    rw [Finset.prod_range_succ, Finset.prod_range_one] at h
    simpa only [mul_zero, h0, mul_one] using h

/-- **Dead-Coset Honesty Falsifier (`p = 7`):**
No eventual sub-exponential minor-arc `ℓ¹` additive-block convolution lower domination can hold
for `statSyracuseDensity 7 1 α` for any `α > 0`. -/
theorem p7_dead_coset_no_multifactor_minor_arc_dominance {α c_scale : ℝ}
    (hα : 0 < α) (hc : 0 < c_scale) (f : ℕ → ℝ)
    (hf_pos : ∀ᶠ M : ℕ in atTop, 0 < f M)
    (hf_lim : Tendsto (fun M : ℕ => (f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1)) :
    ¬ (∀ᶠ M : ℕ in atTop,
      ∃ (rM : ℕ) (s : Fin rM → ZMod (7 ^ (1 + M))) (μ : Fin rM → ZMod (7 ^ (1 + M)) → ℝ)
        (ν : ZMod (7 ^ (1 + M)) → ℝ),
        (∀ i : Fin rM, ∑ x : ZMod (7 ^ (1 + M)), μ i x = 1) ∧
        (∀ x : ZMod (7 ^ (1 + M)),
          (ν x : ℂ) = finAddConv (7 ^ (1 + M)) (fun i => pushMul (7 ^ (1 + M)) (s i) (fun y => (μ i y : ℂ))) x) ∧
        (∑ ξ ∈ Finset.univ.erase (0 : ZMod (7 ^ (1 + M))),
          ∏ i : Fin rM, ‖probAddFT (7 ^ (1 + M)) (fun y => (μ i y : ℂ)) (s i * ξ)‖ ≤ 1 - f M) ∧
        (∀ r ∈ coprimeModP 7 (1 + M),
          c_scale * (((7 ^ (1 + M) : ℕ) : ℝ) * ν (r : ZMod (7 ^ (1 + M)))) ≤
            statSyracuseDensity 7 1 α M r)) := by
  intro hdom
  have hf'_pos : ∀ᶠ M : ℕ in atTop, 0 < c_scale * f M := hf_pos.mono fun _ h => mul_pos hc h
  have hf'_lim : Tendsto (fun M : ℕ => (c_scale * f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1) := by
    have hm := (const_rpow_one_div_tendsto_one hc).mul hf_lim
    rw [mul_one] at hm
    exact hm.congr' (hf_pos.mono fun M hM => (Real.mul_rpow hc.le hM.le).symm)
  have hle : ∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP 7 (1 + M),
      c_scale * f M ≤ statSyracuseDensity 7 1 α M r :=
    hdom.mono fun M ⟨rM, s, μ, ν, hsum, hν, hl1, hge⟩ r hr => by
      have hN_pos : (0 : ℝ) < ((7 ^ (1 + M) : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (by decide) _)
      have hinv := r_factor_fourier_inversion_lower_bound s μ hsum ν hν (r : ZMod (7 ^ (1 + M)))
      have hf_le_nu : (((7 ^ (1 + M) : ℕ) : ℝ)⁻¹) * f M ≤ ν (r : ZMod (7 ^ (1 + M))) :=
        (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hN_pos.le)).trans hinv
      have hmul : f M ≤ ((7 ^ (1 + M) : ℕ) : ℝ) * ν (r : ZMod (7 ^ (1 + M))) := by
        have h := mul_le_mul_of_nonneg_left hf_le_nu hN_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul] at h
      exact (mul_le_mul_of_nonneg_left hmul hc.le).trans (hge r hr)
  exact p7_no_eventually_subexp_min_stat hα (fun M => c_scale * f M) hf'_pos hf'_lim hle

/-! ## 4. Principal Declaration (`SB #678`) -/

/-- **Principal Declaration (`SB #678`:
`krasikov_additive_block_convolution_and_multi_factor_q1_core`):**
Bundles the unconditional Way 1 additive-block convolution Fourier factorisation, the
unconditional `r = 2` Parseval pigeonhole obstruction (`DE-0485`) with exact equality sharpness
witness at `p = 3, L₁ = L₂ = 1, M = 2`, the multi-factor minor-arc `ℓ¹` / shell-gap reduction
into `SB #676` (`feketeKrasikovFloor p α = 1`), and the `p = 7` dead-coset honesty falsifier
(`collatz_conjecture_closed = false`; does **not** prove the open minor-arc spectral gap). -/
theorem krasikov_additive_block_convolution_and_multi_factor_q1_core :
    (∀ {N r : ℕ} [NeZero N] (s : Fin r → ZMod N) (μ : Fin r → ZMod N → ℂ) (ξ : ZMod N),
      probAddFT N (finAddConv N (fun i => pushMul N (s i) (μ i))) ξ =
        ∏ i : Fin r, probAddFT N (μ i) (s i * ξ)) ∧
    (∀ {p L r Δ₁ : ℕ} [NeZero p] (μ_blk : ZMod (p ^ (r * L)) → ℂ) (ξ : ZMod (p ^ (r * L))),
      probAddFT (p ^ (r * L)) (syracuseBlockConv p L r Δ₁ μ_blk) ξ =
        ∏ i ∈ Finset.range r,
          probAddFT (p ^ (r * L)) μ_blk ((syracuseShiftBase p L r Δ₁) ^ i * ξ)) ∧
    (∀ {p M L₁ L₂ : ℕ} [NeZero p], L₁ + L₂ = M →
      ∀ (μ : ZMod (p ^ M) → ℝ), ∑ x : ZMod (p ^ M), μ x = 1 →
      ∀ (S : Finset (ZMod (p ^ M))), (∀ x : ZMod (p ^ M), x ∉ S → μ x = 0) →
      S.card ≤ p ^ L₂ →
      (p : ℝ) ^ L₁ ≤ ∑ ξ : ZMod (p ^ M), ‖probAddFT (p ^ M) (fun x => (μ x : ℂ)) ξ‖ ^ 2) ∧
    (∀ {p M L₁ L₂ : ℕ} [NeZero p], L₁ + L₂ = M →
      ∀ (μ₁ μ₂ : ZMod (p ^ M) → ℝ),
      ∑ x : ZMod (p ^ M), μ₁ x = 1 → ∑ x : ZMod (p ^ M), μ₂ x = 1 →
      ∀ (S₁ S₂ : Finset (ZMod (p ^ M))),
      (∀ x : ZMod (p ^ M), x ∉ S₁ → μ₁ x = 0) → (∀ x : ZMod (p ^ M), x ∉ S₂ → μ₂ x = 0) →
      S₁.card ≤ p ^ L₁ → S₂.card ≤ p ^ L₂ →
      (p : ℝ) ^ ((M : ℝ) / 2) ≤
        Real.sqrt (∑ ξ : ZMod (p ^ M), ‖probAddFT (p ^ M) (fun x => (μ₁ x : ℂ)) ξ‖ ^ 2) *
          Real.sqrt (∑ ξ : ZMod (p ^ M), ‖probAddFT (p ^ M) (fun x => (μ₂ x : ℂ)) ξ‖ ^ 2)) ∧
    (Real.sqrt (∑ ξ : ZMod 9, ‖probAddFT 9 (fun x => (uniformOnFinset ({0, 1, 2} : Finset (ZMod 9)) x : ℂ)) ξ‖ ^ 2) *
      Real.sqrt (∑ ξ : ZMod 9, ‖probAddFT 9 (fun x => (uniformOnFinset ({0, 3, 6} : Finset (ZMod 9)) x : ℂ)) ξ‖ ^ 2) =
      (3 : ℝ) ^ ((2 : ℝ) / 2)) ∧
    (∀ {p : ℕ} [NeZero p] {α c_scale : ℝ} {f : ℕ → ℝ}, p.Prime → p % 2 = 1 → 0 < α → 0 < c_scale →
      (∀ᶠ M : ℕ in atTop, 0 < f M) →
      Tendsto (fun M : ℕ => (f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1) →
      (∀ᶠ M : ℕ in atTop,
        ∃ (rM : ℕ) (s : Fin rM → ZMod (p ^ (1 + M))) (μ : Fin rM → ZMod (p ^ (1 + M)) → ℝ)
          (ν : ZMod (p ^ (1 + M)) → ℝ),
          (∀ i : Fin rM, ∑ x : ZMod (p ^ (1 + M)), μ i x = 1) ∧
          (∀ x : ZMod (p ^ (1 + M)),
            (ν x : ℂ) = finAddConv (p ^ (1 + M)) (fun i => pushMul (p ^ (1 + M)) (s i) (fun y => (μ i y : ℂ))) x) ∧
          (∑ ξ ∈ Finset.univ.erase (0 : ZMod (p ^ (1 + M))),
            ∏ i : Fin rM, ‖probAddFT (p ^ (1 + M)) (fun y => (μ i y : ℂ)) (s i * ξ)‖ ≤ 1 - f M) ∧
          (∀ r ∈ coprimeModP p (1 + M),
            c_scale * (((p ^ (1 + M) : ℕ) : ℝ) * ν (r : ZMod (p ^ (1 + M)))) ≤
              statSyracuseDensity p 1 α M r)) →
      feketeKrasikovFloor p α = 1) ∧
    (∀ {α c_scale : ℝ}, 0 < α → 0 < c_scale → ∀ f : ℕ → ℝ,
      (∀ᶠ M : ℕ in atTop, 0 < f M) →
      Tendsto (fun M : ℕ => (f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1) →
      ¬ (∀ᶠ M : ℕ in atTop,
        ∃ (rM : ℕ) (s : Fin rM → ZMod (7 ^ (1 + M))) (μ : Fin rM → ZMod (7 ^ (1 + M)) → ℝ)
          (ν : ZMod (7 ^ (1 + M)) → ℝ),
          (∀ i : Fin rM, ∑ x : ZMod (7 ^ (1 + M)), μ i x = 1) ∧
          (∀ x : ZMod (7 ^ (1 + M)),
            (ν x : ℂ) = finAddConv (7 ^ (1 + M)) (fun i => pushMul (7 ^ (1 + M)) (s i) (fun y => (μ i y : ℂ))) x) ∧
          (∑ ξ ∈ Finset.univ.erase (0 : ZMod (7 ^ (1 + M))),
            ∏ i : Fin rM, ‖probAddFT (7 ^ (1 + M)) (fun y => (μ i y : ℂ)) (s i * ξ)‖ ≤ 1 - f M) ∧
          (∀ r ∈ coprimeModP 7 (1 + M),
            c_scale * (((7 ^ (1 + M) : ℕ) : ℝ) * ν (r : ZMod (7 ^ (1 + M)))) ≤
              statSyracuseDensity 7 1 α M r))) :=
  ⟨fun s μ ξ => probAddFT_finAddConv_shifted s μ ξ,
   fun μ_blk ξ => probAddFT_syracuse_block_equal_sum μ_blk ξ,
   fun hM μ hsum S hsupp hcard => parseval_p_pow_support_floor hM μ hsum S hsupp hcard,
   fun hM μ₁ μ₂ hs₁ hs₂ S₁ S₂ hsp₁ hsp₂ hc₁ hc₂ =>
     two_factor_p_pow_balanced_floor hM μ₁ μ₂ hs₁ hs₂ S₁ S₂ hsp₁ hsp₂ hc₁ hc₂,
   de0485_p3_balanced_sharpness_witness.2.2.2.2,
   fun hp ho hα hc hfp hfl hdom =>
     multifactor_minor_arc_l1_implies_fekete_floor_one hp ho hα hc hfp hfl hdom,
   fun hα hc f hfp hfl =>
     p7_dead_coset_no_multifactor_minor_arc_dominance hα hc f hfp hfl⟩

end

end CollatzAnalytic.KrasikovAdditiveBlockConvolutionAndMultiFactorQ1Core

-- APAF Bioinformatics | KrasikovAdditiveBlockConvolutionAndMultiFactorQ1Core.lean | Approved | 2026-12-26
