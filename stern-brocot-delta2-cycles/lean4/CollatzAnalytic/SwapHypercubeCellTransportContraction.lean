/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import CollatzAnalytic.PrependingCellTransportCore
import CollatzAnalytic.PrependingPrefixMixtureCore
import CollatzAnalytic.FejerShortIntervalCore
import CollatzAnalytic.SwapHypercubeCore
import CollatzAnalytic.SwapHypercubeFourierCore
import CollatzAnalytic.SwapGridConstantZCore
import CollatzAnalytic.BidirectionalEntropyHeight
import CollatzAnalytic.WassersteinPrependingContraction

/-!
# Swap-Hypercube Partition, Non-Fourier Prepending Cell Transport, and Constant-Z Rigidity (`Campaign 27`)

Integrates the three Campaign 27 unconditional structural bridges (`Track 27A-1`, `Novel N13 -> Track 27A-2`):

1. `m_step_prepending_cell_transport_and_log_depth_reduction` (`Track 27A-1`):
   Eliminates the conditional-branch Wasserstein term `w1Dist L (ν_r r)` via exact `m`-step
   prepending mixture and `3^a`-cell interval transport, proves the zero-Parseval discrete
   Fejér-triangle short-interval low-pass bound, and reduces both post-Meander
   `K^(-3/2 - η) * 2^(H₂(log₃ 2) K)` and Threshold A to logarithmic-depth `3`-adic
   equidistribution (`3^a = poly(L)`).
2. `swap_hypercube_partition_nonfourier_convexity_and_cosine_product` (`Track 27A-2`):
   Packages the disjoint `10 <-> 01` swap-hypercube fiber partition of `ballotWords L`,
   non-Fourier convexity for `w1Dist` and `mod3TV`, exact pointwise DFT cosine-product
   bounds (`swapCosineAvg`) without Parseval, and the unconditional `<= 2^R` zero-swap
   ballot word count bound.
3. `swap_grid_connected_component_constant_z_rigidity` (`Track 27A-2`):
   Establishes exact CRT divisibility (`3^a | Z`, `2^(L - 2r) | (Z + k)`), non-vanishing for
   `0 < k < 2^(L - 2r)`, adjacent bad-step integer lock `Z' = Z`, and connected-component
   constant-`Z` rigidity plus ceiling-span bounds on `B_{k, 1/20}`.
-/

namespace CollatzAnalytic.SwapHypercubeCellTransportContraction

open scoped BigOperators
open Real
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore
open CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.PrependingPrefixMixtureCore
open CollatzAnalytic.FejerShortIntervalCore
open CollatzAnalytic.SwapHypercubeCore
open CollatzAnalytic.SwapHypercubeFourierCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.WassersteinPrependingContraction

private lemma sum_ballotLiftIndH_one_pos (L : ℕ) :
    0 < ∑ y : ZMod (2 ^ L), ballotLiftIndH 1 1 L y := by
  let w_all : Fin L → Bool := fun _ => true
  have hw_valid : ballotValidH 1 1 L w_all := by
    intro t
    have hones : onesTotal (t.val + 1) (extendWord L w_all) = t.val + 1 := by
      unfold onesTotal
      have hfilt : (Finset.range (t.val + 1)).filter (fun i => extendWord L w_all i = true) =
          Finset.range (t.val + 1) := by
        rw [Finset.filter_eq_self]
        intro i hi
        have hiL : i < L := lt_of_lt_of_le (Finset.mem_range.mp hi) t.2
        simp [extendWord, hiL, w_all]
      rw [hfilt, Finset.card_range]
    rw [hones, Nat.mul_one, Nat.mul_one]
    exact Nat.pow_lt_pow_left (by decide : 2 < 3) (Nat.succ_ne_zero t.val)
  have hmem : w_all ∈ Finset.univ.filter (ballotValidH 1 1 L) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_valid⟩
  have hsum_eq : (∑ y : ZMod (2 ^ L), ballotLiftIndH 1 1 L y) =
      ((Finset.univ.filter (ballotValidH 1 1 L)).card : ℝ) := by
    unfold ballotLiftIndH
    rw [Finset.sum_comm]
    have h1 : ∀ w ∈ Finset.univ.filter (ballotValidH 1 1 L),
        (∑ y : ZMod (2 ^ L), if wordLift L (extendWord L w) = y then (1 : ℝ) else 0) = 1 := by
      intro w _
      rw [Finset.sum_eq_single (wordLift L (extendWord L w))]
      · simp
      · intro y _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum_eq]
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨w_all, hmem⟩)

/-! ## 1. Principal Declaration 1: Non-Fourier Prepending Cell Transport & Fejér Bound -/

/-- **Principal Declaration 1 (`m_step_prepending_cell_transport_and_log_depth_reduction`):**
Eliminates the conditional-branch Wasserstein term via exact `m`-step prepending mixture and
`3^a`-cell interval transport, establishes the zero-Parseval discrete Fejér-triangle short-interval
bound, and reduces post-Meander `K^(-3/2 - η)` and Threshold A to `3`-adic cell equidistribution
at logarithmic depth (`3^a = poly(L)`). -/
theorem m_step_prepending_cell_transport_and_log_depth_reduction :
    (∀ (m n : ℕ),
      0 < ∑ y : ZMod (2 ^ (m + n)), ballotLiftIndH 1 1 (m + n) y →
      let V : Finset (Fin m → Bool) := Finset.univ.filter (ballotValidH 1 1 m)
      let M_tot : ℝ := ∑ y : ZMod (2 ^ (m + n)), ballotLiftIndH 1 1 (m + n) y
      let M_v : (Fin m → Bool) → ℝ := fun v =>
        ∑ x : ZMod (2 ^ n), ballotLiftIndH (3 ^ onesFin m v) (2 ^ m) n x
      let p_v : (Fin m → Bool) → ℝ := fun v => M_v v / M_tot
      let μ_v : (Fin m → Bool) → ZMod (2 ^ (m + n)) → ℝ := fun v y =>
        if M_v v = 0 then (1 / (2 ^ (m + n) : ℝ))
        else ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ n) => prefixLift m n v x = y),
          ballotProbH (3 ^ onesFin m v) (2 ^ m) n x
      (∑ v ∈ V, p_v v = 1) ∧
      (∀ v ∈ V, 0 ≤ p_v v) ∧
      w1Dist (m + n) (ballotProbH 1 1 (m + n)) ≤
        ∑ v ∈ V, p_v v * (2 / (3 ^ onesFin m v : ℝ) + w1CellDist (onesFin m v) (m + n) (μ_v v) +
          (3 ^ onesFin m v : ℝ) / (2 ^ (m + n) : ℝ)) ∧
      w1Dist (m + n) (ballotProbH 1 1 (m + n)) ≤
        ∑ v ∈ V, p_v v * (2 / (3 ^ onesFin m v : ℝ) + cellTV (onesFin m v) (m + n) (μ_v v) +
          (3 ^ onesFin m v : ℝ) / (2 ^ (m + n) : ℝ))) ∧
    (∀ (K M R : ℕ), 1 ≤ K → 1 ≤ M → 2 ≤ R →
      ∀ w : ZMod (2 ^ (K + M)) → ℝ, IsProbWeight (K + M) w →
      ∀ ε : ℝ, 0 ≤ ε →
      (∀ ξ : ZMod (2 ^ (K + M)), ξ ≠ 0 → circDist (K + M) ξ < R →
        ‖dftZMod (K + M) w ξ‖ ≤ ε) →
      ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)), w x ≤
        2 * ((2 ^ K : ℝ) / (2 ^ (K + M) : ℝ) + ε + (2 ^ (K + M) : ℝ) / ((2 ^ K : ℝ) * (R : ℝ)))) ∧
    (∀ (C β : ℝ) (a : ℕ → ℕ), 0 < C → 0 < β →
      (∀ L : ℕ, 2 ≤ L →
        2 / (3 ^ a L : ℝ) + cellTV (a L) L (ballotProbH 1 1 L) + (3 ^ a L : ℝ) / (2 ^ L : ℝ) ≤
          C * (L : ℝ) ^ (-β)) →
      ∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
        let M : ℕ := Nat.floor ((β / 4) * Real.logb 2 (K : ℝ))
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
          ballotLiftIndH 1 1 (K + M) x ≤
          (C'' / (((K : ℝ) * Real.sqrt (K : ℝ)) * (K : ℝ) ^ η)) *
            (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ))) ∧
    (∀ (C γ : ℝ) (a : ℕ → ℕ), 0 < C → 0 < γ →
      (∀ L : ℕ, 1 ≤ L →
        2 / (3 ^ a L : ℝ) + cellTV (a L) L (ballotProbH 1 1 L) + (3 ^ a L : ℝ) / (2 ^ L : ℝ) ≤
          C * (2 : ℝ) ^ (-γ * (L : ℝ))) →
      ∃ δ₀ C' : ℝ, 0 < δ₀ ∧ 0 < C' ∧ ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
        let M : ℕ := Nat.floor ((min (1 / 2 : ℝ) (γ / 4)) * (K : ℝ))
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
          ballotLiftIndH 1 1 (K + M) x ≤
          C' * (2 : ℝ) ^ ((binEntropy (Real.log 2 / Real.log 3) - δ₀) * (K : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n hpos V M_tot M_v p_v μ_v
    obtain ⟨hp_sum, hp_nn, hμ_prob, hmix⟩ := ballotProbH_m_step_mixture m n hpos
    have hconv : w1Dist (m + n) (ballotProbH 1 1 (m + n)) ≤
        ∑ v ∈ V, p_v v * w1Dist (m + n) (μ_v v) := by
      have hfn : ballotProbH 1 1 (m + n) = fun y => ∑ v ∈ V, p_v v * μ_v v y := funext hmix
      rw [hfn]
      exact w1Dist_convex_combo V (m + n) p_v μ_v hp_nn hp_sum hμ_prob
    have hw1_cell : ∑ v ∈ V, p_v v * w1Dist (m + n) (μ_v v) ≤
        ∑ v ∈ V, p_v v * (2 / (3 ^ onesFin m v : ℝ) + w1CellDist (onesFin m v) (m + n) (μ_v v) +
          (3 ^ onesFin m v : ℝ) / (2 ^ (m + n) : ℝ)) := by
      refine Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (hp_nn v hv)
      exact w1Dist_le_cell_mesh_add_w1CellDist (onesFin m v) (m + n) (hμ_prob v hv)
    have hcell_tv : ∑ v ∈ V, p_v v * (2 / (3 ^ onesFin m v : ℝ) + w1CellDist (onesFin m v) (m + n) (μ_v v) +
          (3 ^ onesFin m v : ℝ) / (2 ^ (m + n) : ℝ)) ≤
        ∑ v ∈ V, p_v v * (2 / (3 ^ onesFin m v : ℝ) + cellTV (onesFin m v) (m + n) (μ_v v) +
          (3 ^ onesFin m v : ℝ) / (2 ^ (m + n) : ℝ)) := by
      refine Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (hp_nn v hv)
      have htv := w1CellDist_le_cellTV (a := onesFin m v) (hμ_prob v hv)
      linarith
    exact ⟨hp_sum, hp_nn, hconv.trans hw1_cell, hconv.trans (hw1_cell.trans hcell_tv)⟩
  · intro K M R hK hM hR w hw ε hε_nn hlow
    have hfe := fejerTriangle_short_interval_low_pass_bound hK hM hR w hw ε hε_nn hlow
    dsimp only at hfe
    simpa [Nat.cast_pow, Nat.cast_ofNat] using hfe
  · intro C β a hC hβ htv
    have hw1 : ∀ L : ℕ, 2 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C * (L : ℝ) ^ (-β) := by
      intro L hL
      have hwL := ballotProbH_isProbWeight (sum_ballotLiftIndH_one_pos L)
      have h1 := w1Dist_le_cell_mesh_add_w1CellDist (a L) L hwL
      have h2 := w1CellDist_le_cellTV (a := a L) hwL
      linarith [h1, h2, htv L hL]
    exact (wasserstein_tent_threshold_a_and_three_adic_tv_reduction).2.2.1 C β hC hβ hw1
  · intro C γ a hC hγ htv
    have hw1 : ∀ L : ℕ, 1 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C * (2 : ℝ) ^ (-γ * (L : ℝ)) := by
      intro L hL
      have hwL := ballotProbH_isProbWeight (sum_ballotLiftIndH_one_pos L)
      have h1 := w1Dist_le_cell_mesh_add_w1CellDist (a L) L hwL
      have h2 := w1CellDist_le_cellTV (a := a L) hwL
      linarith [h1, h2, htv L hL]
    exact (wasserstein_tent_threshold_a_and_three_adic_tv_reduction).2.1 C γ hC hγ hw1

/-! ## 2. Principal Declaration 2: Swap-Hypercube Partition, Convexity & Cosine Product -/

/-- **Principal Declaration 2 (`swap_hypercube_partition_nonfourier_convexity_and_cosine_product`):**
Establishes the exact disjoint `10 <-> 01` swap-hypercube partition of `ballotWords L` with
`2^|S(w₀)|` words per fiber, non-Fourier convexity for `w1Dist` and `mod3TV`, the pointwise
zero-Parseval cosine-product DFT envelope `swapCosineAvg`, and the unconditional `<= 2^R` bound on
zero-swap strict-ballot words. -/
theorem swap_hypercube_partition_nonfourier_convexity_and_cosine_product :
    (∀ (L : ℕ),
      ballotWords L = (canonBallotWords L).biUnion (fiberFinset L) ∧
      (∀ w₀ ∈ canonBallotWords L, (fiberFinset L w₀).card = 2 ^ (activePairSet L w₀).card) ∧
      (∀ w₁ ∈ canonBallotWords L, ∀ w₂ ∈ canonBallotWords L, w₁ ≠ w₂ →
        Disjoint (fiberFinset L w₁) (fiberFinset L w₂))) ∧
    (∀ (L : ℕ), 0 < ∑ y : ZMod (2 ^ L), ballotLiftIndH 1 1 L y →
      w1Dist L (ballotProbH 1 1 L) ≤
        ∑ w₀ ∈ canonBallotWords L,
          (((fiberFinset L w₀).card : ℝ) / ((ballotWords L).card : ℝ)) * w1Dist L (fiberProb L w₀) ∧
      mod3TV L (ballotProbH 1 1 L) ≤
        ∑ w₀ ∈ canonBallotWords L,
          (((fiberFinset L w₀).card : ℝ) / ((ballotWords L).card : ℝ)) * mod3TV L (fiberProb L w₀)) ∧
    (∀ (L : ℕ) (w₀ : Fin L → Bool), canonWord L w₀ = w₀ → ∀ ξ : ZMod (2 ^ L),
      ‖dftZMod L (fiberProb L w₀) ξ‖ =
        ∏ r ∈ activePairSet L w₀, |Real.cos (Real.pi * ((ξ * swapDelta L w₀ r).val : ℝ) / (2 ^ L : ℝ))|) ∧
    (∀ (L : ℕ) (ξ : ZMod (2 ^ L)), ‖dftZMod L (ballotProbH 1 1 L) ξ‖ ≤ swapCosineAvg L ξ) ∧
    (∀ R : ℕ,
      (Finset.univ.filter (fun w : Fin (2 * R) → Bool =>
        ballotValidH 1 1 (2 * R) w ∧ activePairSet (2 * R) w = ∅)).card ≤ 2 ^ R) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L
    refine ⟨ballotWords_eq_biUnion_canon L, ?_, ?_⟩
    · intro w₀ hw₀; exact fiberFinset_card (Finset.mem_filter.mp hw₀).2
    · intro w₁ hw₁ w₂ hw₂ hne
      exact fiberFinset_disjoint_of_ne (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2 hne
  · intro L hpos
    exact ⟨w1Dist_ballotProbH_le_fiber_avg hpos, mod3TV_ballotProbH_le_fiber_avg hpos⟩
  · intro L w₀ hc ξ; exact norm_dftZMod_fiberProb_eq_prod_cos hc ξ
  · intro L ξ; exact norm_dftZMod_ballotProbH_le_swapCosineAvg (sum_ballotLiftIndH_one_pos L) ξ
  · exact card_zeroSwapBallotWords_le_two_pow

/-! ## 3. Principal Declaration 3: Connected-Component Constant-Z Rigidity -/

/-- **Principal Declaration 3 (`swap_grid_connected_component_constant_z_rigidity`):**
Certifies the integer CRT invariant `Z_k(r, a)` on the `(r, a)` swap grid: exact `3^a | Z_k(r, a)`
and `2^{L - 2r} | (Z_k(r, a) + k)` divisibility, non-vanishing for `0 < k < 2^{L - 2r}`, adjacent
bad-step rigidity `Z' = Z` on `B_{k, 1/20}`, and connected-component constant-`Z` rigidity plus
ceiling-span bounds. -/
theorem swap_grid_connected_component_constant_z_rigidity :
    (∀ (L k r a : ℕ),
      (3 : ℤ) ^ a ∣ zGrid L k r a ∧
      (2 : ℤ) ^ (L - 2 * r) ∣ zGrid L k r a + (k : ℤ) ∧
      (0 < k → k < 2 ^ (L - 2 * r) → zGrid L k r a ≠ 0)) ∧
    (∀ (L k : ℕ) (p q : ℕ × ℕ),
      IsBadGridPoint L k p.1 p.2 → IsBadGridPoint L k q.1 q.2 → IsBallotAdjStep p q →
      zGrid L k q.1 q.2 = zGrid L k p.1 p.2) ∧
    (∀ (L k n : ℕ) (γ : Fin (n + 1) → ℕ × ℕ),
      (∀ i : Fin (n + 1), IsBadGridPoint L k (γ i).1 (γ i).2) →
      (∀ i : Fin n, IsBallotAdjStep (γ i.castSucc) (γ i.succ)) →
      let Z_C := zGrid L k (γ 0).1 (γ 0).2
      (∀ i : Fin (n + 1), zGrid L k (γ i).1 (γ i).2 = Z_C) ∧
      (∀ i : Fin (n + 1), (3 : ℤ) ^ (γ i).2 ∣ Z_C) ∧
      (∀ i : Fin (n + 1), (2 : ℤ) ^ (L - 2 * (γ i).1) ∣ Z_C + (k : ℤ)) ∧
      (∀ i : Fin (n + 1), 20 * |Z_C| ≤ (3 : ℤ) ^ (γ i).2 * (2 : ℤ) ^ (L - 2 * (γ i).1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L k r a
    exact ⟨zGrid_dvd_three_pow L k r a, zGrid_add_k_dvd_two_pow L k r a,
      fun hk_pos hk_lt => zGrid_ne_zero_of_lt hk_pos hk_lt⟩
  · intro L k p q hp hq hadj; exact zGrid_eq_of_bad_step hp hq hadj
  · intro L k n γ hbad hstep; exact bad_path_const_z_and_ceiling_span γ hbad hstep

end CollatzAnalytic.SwapHypercubeCellTransportContraction

-- APAF Bioinformatics | SwapHypercubeCellTransportContraction.lean | Approved | 2026-12-10
