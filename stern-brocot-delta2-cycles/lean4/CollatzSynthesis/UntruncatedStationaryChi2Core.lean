/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.ReverseMinkowskiCertificates
import CollatzAnalytic.KrasikovUltrametricConvexDominationAndCoifmanFeffermanBase
import CollatzSynthesis.SubDoubleExpStationaryChi2

/-!
# Unconditional Untruncated Stationary `χ²` & Sub-`q₀` Tilted Closure (`SB #727` Core)

Unconditional, non-closing Category `L-B` core module (`collatz_conjecture_closed = false`,
`wall3_q1_closed = false`; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides, zero direct `#613`/`#614`/`#689` legacy hub imports, zero `MeasureTheory`):

1. `p3_all_c_uniform_gibbsZ_q0`: extends `SB #669` `p3_ultrametric_coifman_fefferman_suite`
   to uniform `gibbsZ 3 c 1 M q₀ ≤ C₀` for **all** `3 ∤ c` and **all** `M : ℕ`.
2. `markov_coldSet_le_of_gibbsZ`: universal Markov cold-set bound
   `Haar(H_M < τ) ≤ τ^{q₀} * gibbsZ p c α M q₀`.
3. `p3_a1_untruncated_chi2_and_sub_q0_tilted_interp`: exact optimal-threshold
   `τ = L_M^{1/(1+q₀)}` interpolation across all `0 ≤ β < q₀`.
4. `p3_a1_untruncated_haar_chi2_stretched_log_closure`: unconditional stretched-logarithmic
   closure `C' exp(-c'_s (log(M+2))^{5/3})` of untruncated `E_Haar[χ²_M]`, all `0 ≤ β < q₀`
   tilted `χ²`, and unconditional `gibbsDelta` (`0 < β < q₀`).
5. `beta_ge_q0_tilted_chi2_foil_witness`: exact `m`-state `q₀ = 1/2` sharpness foil showing
   exponent tightness and certifying why `β ≥ q₀` remains open.
6. `rm_operator_and_untruncated_chi2_core`: principal bundled declaration for `SB #727`.
-/

namespace CollatzSynthesis.UntruncatedStationaryChi2Core

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovOperatorL2SandwichAndDoobKLConvergenceCore
open CollatzAnalytic.KrasikovUltrametricTreeDoublingAndConvexDominationBase
open CollatzAnalytic.KrasikovUltrametricConvexDominationAndCoifmanFeffermanBase
open CollatzAnalytic.KrasikovMultistepTreeDoublingAndWarmGibbsBase
open CollatzAnalytic.KrasikovMultistepTreeDoublingAndWarmGibbsCore
open CollatzAnalytic.ReverseMinkowskiOperatorBase
open CollatzAnalytic.ReverseMinkowskiInductionAndBarrier
open CollatzAnalytic.ReverseMinkowskiCertificates
open CollatzSynthesis.SubDoubleExpStepAbsorption
open CollatzSynthesis.SubDoubleExpStationaryChi2

/-! ## 1. Uniform All-`3 ∤ c`, All-`M` Negative-Moment Bound (`SB #669` Upgrade) -/

/-- Extends `SB #669` `p3_ultrametric_coifman_fefferman_suite` to uniform `gibbsZ 3 c 1 M q₀ ≤ C₀`
across **all** `3 ∤ c` and **all** `M : ℕ`. -/
theorem p3_all_c_uniform_gibbsZ_q0 :
    ∃ q₀ C₀ : ℝ, 0 < q₀ ∧ 0 < C₀ ∧
      ∀ {c : ℤ}, ¬ ((3 : ℤ) ∣ c) → ∀ M : ℕ, gibbsZ 3 c 1 M q₀ ≤ C₀ := by
  obtain ⟨_, _, q₀, C_A, _, _, _, _, _, _, hq₀, _, hCA, _, _, _, _, h3bi, _, _, _⟩ :=
    p3_ultrametric_coifman_fefferman_suite
  refine ⟨q₀, (3 / 2 : ℝ) ^ q₀ * C_A ^ q₀, hq₀, by positivity, fun {c} hc M => ?_⟩
  have h1m : 1 ∈ coprimeModP 3 (1 + M) :=
    coprimeModP_mem_iff.mpr ⟨Nat.one_lt_pow (by omega) (by decide), by norm_num⟩
  have h2m : 2 ∈ coprimeModP 3 (1 + M) := coprimeModP_mem_iff.mpr ⟨by
    have h3 : 3 ≤ 3 ^ (1 + M) := by simpa using Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ 1 + M)
    omega, by norm_num⟩
  have hun : coprimeModP 3 (1 + M) = padicBallModP 3 M 0 1 ∪ padicBallModP 3 M 0 2 := by
    ext r; simp only [Finset.mem_union, mem_padicBallModP_iff]
    exact ⟨fun hr => by
      have := (coprimeModP_mem_iff.mp hr).2
      by_cases h1 : r % 3 = 1; exact Or.inl ⟨hr, h1⟩; exact Or.inr ⟨hr, by omega⟩,
      fun h => h.elim (·.1) (·.1)⟩
  have hdj : Disjoint (padicBallModP 3 M 0 1) (padicBallModP 3 M 0 2) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => by
      have := (mem_padicBallModP_iff.mp h1).2.symm.trans (mem_padicBallModP_iff.mp h2).2; norm_num at this
  have hball : ∀ u : ℕ, (u = 1 ∨ u = 2) → u ∈ coprimeModP 3 (1 + M) →
      ∑ r ∈ padicBallModP 3 M 0 u, (statSyracuseDensity 3 c 1 M r) ^ (-q₀) ≤
        ((3 / 2 : ℝ) ^ q₀ * C_A ^ q₀) * ((padicBallModP 3 M 0 u).card : ℝ) := by
    intro u hu hum
    have hcp : (0 : ℝ) < ((padicBallModP 3 M 0 u).card : ℝ) :=
      Nat.cast_pos.mpr (padicBallModP_nonempty (by decide) (Nat.zero_le M) hum).card_pos
    have hu_mod : u % 3 ^ 1 = u := by rcases hu with rfl | rfl <;> norm_num
    have hlo : (2 / 3 : ℝ) ≤ statSyracuseDensity 3 c 1 0 (u % 3 ^ 1) := by
      rw [hu_mod]
      exact (statSyracuseDensity_three_one_seed_bounds hc (by rcases hu with rfl | rfl <;> decide)).1
    have hA := h3bi hc (Nat.zero_le M) hum
    rw [statSyracuseDensity_ballMean_eq (by decide) (by decide) hc one_pos M 0 u (Nat.zero_le M) hum] at hA
    have hb_nn : 0 ≤ ballMeanModP 3 M 0 u (fun r => (statSyracuseDensity 3 c 1 M r) ^ (-q₀)) :=
      div_nonneg (Finset.sum_nonneg fun r hr => Real.rpow_nonneg
        (statSyracuseDensity_three_one_pos hc (mem_padicBallModP_iff.mp hr).1).le _) hcp.le
    have hpow_le : (ballMeanModP 3 M 0 u (fun r => (statSyracuseDensity 3 c 1 M r) ^ (-q₀))) ^ (1 / q₀) ≤
        (3 / 2 : ℝ) * C_A := by
      have : (2 / 3 : ℝ) * (ballMeanModP 3 M 0 u (fun r => (statSyracuseDensity 3 c 1 M r) ^ (-q₀))) ^ (1 / q₀) ≤ C_A :=
        (mul_le_mul_of_nonneg_right hlo (Real.rpow_nonneg hb_nn _)).trans hA
      linarith
    have hbm := Real.rpow_le_rpow (Real.rpow_nonneg hb_nn _) hpow_le hq₀.le
    rw [← Real.rpow_mul hb_nn, one_div_mul_cancel hq₀.ne', Real.rpow_one,
        Real.mul_rpow (by norm_num) hCA.le] at hbm
    exact (div_le_iff₀ hcp).mp hbm
  have hc1_pos : (0 : ℝ) < ((padicBallModP 3 M 0 1).card : ℝ) :=
    Nat.cast_pos.mpr (padicBallModP_nonempty (by decide) (Nat.zero_le M) h1m).card_pos
  have hc2_pos : (0 : ℝ) < ((padicBallModP 3 M 0 2).card : ℝ) :=
    Nat.cast_pos.mpr (padicBallModP_nonempty (by decide) (Nat.zero_le M) h2m).card_pos
  unfold gibbsZ
  rw [hun, Finset.sum_union hdj, Finset.card_union_of_disjoint hdj, Nat.cast_add,
      div_le_iff₀ (add_pos hc1_pos hc2_pos)]
  linarith [hball 1 (Or.inl rfl) h1m, hball 2 (Or.inr rfl) h2m]

/-! ## 2. Markov Cold-Set Bound & Optimal-Threshold Interpolation (`0 ≤ β < q₀`) -/

/-- Universal Markov cold-set bound `Haar(H_M < τ) ≤ τ^{q₀} * gibbsZ p c α M q₀`. -/
theorem markov_coldSet_le_of_gibbsZ {p M : ℕ} {c : ℤ} {α q₀ τ : ℝ}
    (hp : p.Prime) (hq₀ : 0 < q₀) (hτ : 0 < τ)
    (hpos : ∀ r ∈ coprimeModP p (1 + M), 0 < statSyracuseDensity p c α M r) :
    (((coprimeModP p (1 + M)).filter (fun r => statSyracuseDensity p c α M r < τ)).card : ℝ) /
      ((coprimeModP p (1 + M)).card : ℝ) ≤ τ ^ q₀ * gibbsZ p c α M q₀ := by
  have hcard_pos : (0 : ℝ) < ((coprimeModP p (1 + M)).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp (by omega : 1 ≤ 1 + M)).card_pos
  unfold gibbsZ; rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hcard_pos.le
  calc (((coprimeModP p (1 + M)).filter (fun r => statSyracuseDensity p c α M r < τ)).card : ℝ)
      = ∑ _r ∈ (coprimeModP p (1 + M)).filter (fun r => statSyracuseDensity p c α M r < τ), (1 : ℝ) := by
          simp
    _ ≤ ∑ r ∈ (coprimeModP p (1 + M)).filter (fun r => statSyracuseDensity p c α M r < τ),
          τ ^ q₀ * (statSyracuseDensity p c α M r) ^ (-q₀) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rcases Finset.mem_filter.mp hr with ⟨hrm, hlt⟩
          have hrp := hpos r hrm
          have h1 := Real.rpow_le_rpow hrp.le hlt.le hq₀.le
          have hm := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hrp (-q₀)).le
          rwa [← Real.rpow_add hrp, add_neg_cancel, Real.rpow_zero] at hm
    _ ≤ ∑ r ∈ coprimeModP p (1 + M), τ ^ q₀ * (statSyracuseDensity p c α M r) ^ (-q₀) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r hr _ =>
            mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.rpow_nonneg (hpos r hr).le _)
    _ = τ ^ q₀ * ∑ r ∈ coprimeModP p (1 + M), (statSyracuseDensity p c α M r) ^ (-q₀) :=
          (Finset.mul_sum _ _ _).symm

/-- Exact optimal-threshold `τ = L_M^{1/(1 + q₀)}` interpolation across all `0 ≤ β < q₀`. -/
theorem p3_a1_untruncated_chi2_and_sub_q0_tilted_interp {c : ℤ} {q₀ C₀ β : ℝ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hq₀ : 0 < q₀) (_hC₀ : 0 < C₀)
    (hZ : ∀ M : ℕ, gibbsZ 3 c 1 M q₀ ≤ C₀)
    (hβ0 : 0 ≤ β) (hβq : β < q₀) (M : ℕ) :
    let L_M := (∑ x₀ ∈ coprimeModP 3 (1 + M), ∑ j ∈ Finset.range 3,
      |statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) - statSyracuseDensity 3 c 1 M x₀|) /
      ((coprimeModP 3 (1 + (M + 1))).card : ℝ)
    (∑ x₀ ∈ coprimeModP 3 (1 + M), (statSyracuseDensity 3 c 1 M x₀) ^ (-β) * tangentChi2 3 c 1 M x₀) /
      ((coprimeModP 3 (1 + M)).card : ℝ) ≤
      (5 / 7 + (25 / 49) * C₀) * L_M ^ ((q₀ - β) / (1 + q₀)) := by
  intro L_M
  have hp : Nat.Prime 3 := by decide
  have hcard_pos : (0 : ℝ) < ((coprimeModP 3 (1 + M)).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp (by omega : 1 ≤ 1 + M)).card_pos
  have hcard1_pos : (0 : ℝ) < ((coprimeModP 3 (1 + (M + 1))).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp (by omega : 1 ≤ 1 + (M + 1))).card_pos
  have hL_nn : 0 ≤ L_M := div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hcard1_pos.le
  by_cases hL0 : L_M = 0
  · rw [hL0, Real.zero_rpow (div_pos (sub_pos.mpr hβq) (by linarith)).ne', mul_zero]
    have hsum0 : ∑ x₀ ∈ coprimeModP 3 (1 + M), ∑ j ∈ Finset.range 3,
        |statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) - statSyracuseDensity 3 c 1 M x₀| = 0 :=
      (div_eq_zero_iff.mp hL0).resolve_right hcard1_pos.ne'
    have hx0 : ∀ x₀ ∈ coprimeModP 3 (1 + M), tangentChi2 3 c 1 M x₀ = 0 := fun x₀ hx₀ => by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)).mp hsum0 x₀ hx₀
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp h1
      have hxp := (statSyracuseDensity_three_one_pos hc hx₀).ne'
      unfold tangentChi2
      have hz : ∑ j ∈ Finset.range 3, (statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) /
          statSyracuseDensity 3 c 1 M x₀ - 1) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [sub_eq_zero.mp (abs_eq_zero.mp (h2 j hj)), div_self hxp, sub_self, sq, mul_zero]
      rw [hz, zero_div]
    have : ∑ x₀ ∈ coprimeModP 3 (1 + M), (statSyracuseDensity 3 c 1 M x₀) ^ (-β) * tangentChi2 3 c 1 M x₀ = 0 :=
      Finset.sum_eq_zero fun x₀ hx₀ => by rw [hx0 x₀ hx₀, mul_zero]
    rw [this, zero_div]
  · have hL_pos : 0 < L_M := lt_of_le_of_ne hL_nn (Ne.symm hL0)
    set τ : ℝ := L_M ^ ((1 : ℝ) / (1 + q₀))
    have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hL_pos _
    have hsplit : ∑ x₀ ∈ coprimeModP 3 (1 + M), (statSyracuseDensity 3 c 1 M x₀) ^ (-β) * tangentChi2 3 c 1 M x₀ =
        (∑ x₀ ∈ (coprimeModP 3 (1 + M)).filter (fun x => τ ≤ statSyracuseDensity 3 c 1 M x),
          (statSyracuseDensity 3 c 1 M x₀) ^ (-β) * tangentChi2 3 c 1 M x₀) +
        (∑ x₀ ∈ (coprimeModP 3 (1 + M)).filter (fun x => statSyracuseDensity 3 c 1 M x < τ),
          (statSyracuseDensity 3 c 1 M x₀) ^ (-β) * tangentChi2 3 c 1 M x₀) := by
      rw [← Finset.sum_filter_add_sum_filter_not (coprimeModP 3 (1 + M)) (fun x => τ ≤ statSyracuseDensity 3 c 1 M x)]
      congr 1; congr 1; ext x; simp [not_le]
    rw [hsplit, add_div]
    have hwarm : (∑ x₀ ∈ (coprimeModP 3 (1 + M)).filter (fun x => τ ≤ statSyracuseDensity 3 c 1 M x),
          (statSyracuseDensity 3 c 1 M x₀) ^ (-β) * tangentChi2 3 c 1 M x₀) /
        ((coprimeModP 3 (1 + M)).card : ℝ) ≤ (5 / 7 : ℝ) * τ ^ (-(β + 1)) * L_M := by
      have hterm : ∀ x₀ ∈ (coprimeModP 3 (1 + M)).filter (fun x => τ ≤ statSyracuseDensity 3 c 1 M x),
          (statSyracuseDensity 3 c 1 M x₀) ^ (-β) * tangentChi2 3 c 1 M x₀ ≤
            (5 / 7 : ℝ) * τ ^ (-(β + 1)) *
              ((∑ j ∈ Finset.range 3, |statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) -
                statSyracuseDensity 3 c 1 M x₀|) / 3) := fun x₀ hx₀ => by
        rcases Finset.mem_filter.mp hx₀ with ⟨hrm, hge⟩
        have hxp := statSyracuseDensity_three_one_pos hc hrm
        have hpow : (statSyracuseDensity 3 c 1 M x₀) ^ (-β) * (statSyracuseDensity 3 c 1 M x₀)⁻¹ ≤
            τ ^ (-(β + 1)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hxp, show -β + -1 = -(β + 1) by ring]
          exact Real.rpow_le_rpow_of_nonpos hτ_pos hge (by linarith)
        calc _ ≤ (statSyracuseDensity 3 c 1 M x₀) ^ (-β) *
                ((5 / 7 : ℝ) * (statSyracuseDensity 3 c 1 M x₀)⁻¹ *
                  ((∑ j ∈ Finset.range 3, |statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) -
                    statSyracuseDensity 3 c 1 M x₀|) / 3)) :=
                mul_le_mul_of_nonneg_left (sde_tangentChi2_bounds hc M x₀ hrm).1 (Real.rpow_nonneg hxp.le _)
          _ = (5 / 7 : ℝ) * ((statSyracuseDensity 3 c 1 M x₀) ^ (-β) * (statSyracuseDensity 3 c 1 M x₀)⁻¹) *
                ((∑ j ∈ Finset.range 3, |statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) -
                  statSyracuseDensity 3 c 1 M x₀|) / 3) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num))
                (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))
      refine (div_le_div_of_nonneg_right ((Finset.sum_le_sum hterm).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)) hcard_pos.le).trans_eq ?_
      rw [← Finset.mul_sum, ← Finset.sum_div, mul_div_assoc, div_div,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          ← coprimeModP_card_succ_eq hp (by omega : 1 ≤ 1 + M),
          show 1 + M + 1 = 1 + (M + 1) by omega]
    have hcold : (∑ x₀ ∈ (coprimeModP 3 (1 + M)).filter (fun x => statSyracuseDensity 3 c 1 M x < τ),
          (statSyracuseDensity 3 c 1 M x₀) ^ (-β) * tangentChi2 3 c 1 M x₀) /
        ((coprimeModP 3 (1 + M)).card : ℝ) ≤ (25 / 49 : ℝ) * C₀ * τ ^ (q₀ - β) := by
      have hterm : ∀ x₀ ∈ (coprimeModP 3 (1 + M)).filter (fun x => statSyracuseDensity 3 c 1 M x < τ),
          (statSyracuseDensity 3 c 1 M x₀) ^ (-β) * tangentChi2 3 c 1 M x₀ ≤
            (25 / 49 : ℝ) * τ ^ (q₀ - β) * (statSyracuseDensity 3 c 1 M x₀) ^ (-q₀) := fun x₀ hx₀ => by
        rcases Finset.mem_filter.mp hx₀ with ⟨hrm, hlt⟩
        have hxp := statSyracuseDensity_three_one_pos hc hrm
        have hrew : (statSyracuseDensity 3 c 1 M x₀) ^ (-β) =
            (statSyracuseDensity 3 c 1 M x₀) ^ (q₀ - β) * (statSyracuseDensity 3 c 1 M x₀) ^ (-q₀) := by
          rw [← Real.rpow_add hxp]; congr 1; ring
        have hpow := Real.rpow_le_rpow hxp.le hlt.le (sub_pos.mpr hβq).le
        have hchi := (sde_tangentChi2_bounds hc M x₀ hrm).2
        calc _ ≤ (statSyracuseDensity 3 c 1 M x₀) ^ (-β) * (25 / 49 : ℝ) :=
                mul_le_mul_of_nonneg_left hchi (Real.rpow_nonneg hxp.le _)
          _ = (25 / 49 : ℝ) * (statSyracuseDensity 3 c 1 M x₀) ^ (q₀ - β) * (statSyracuseDensity 3 c 1 M x₀) ^ (-q₀) := by
                rw [hrew]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) (Real.rpow_nonneg hxp.le _)
      have hs := (Finset.sum_le_sum hterm).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun r hr _ => mul_nonneg (by positivity) (Real.rpow_nonneg (statSyracuseDensity_three_one_pos hc hr).le _))
      rw [← Finset.mul_sum] at hs
      calc _ ≤ (25 / 49 : ℝ) * τ ^ (q₀ - β) * gibbsZ 3 c 1 M q₀ := by
              unfold gibbsZ; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hs hcard_pos.le
        _ ≤ (25 / 49 : ℝ) * τ ^ (q₀ - β) * C₀ := mul_le_mul_of_nonneg_left (hZ M) (by positivity)
        _ = (25 / 49 : ℝ) * C₀ * τ ^ (q₀ - β) := by ring
    have hw_eq : τ ^ (-(β + 1)) * L_M = L_M ^ ((q₀ - β) / (1 + q₀)) := by
      dsimp only [τ]; rw [← Real.rpow_mul hL_pos.le, ← Real.rpow_add_one hL_pos.ne']
      congr 1; field_simp [(by linarith : 1 + q₀ ≠ 0)]; ring
    have hc_eq : τ ^ (q₀ - β) = L_M ^ ((q₀ - β) / (1 + q₀)) := by
      dsimp only [τ]; rw [← Real.rpow_mul hL_pos.le]; congr 1; ring
    rw [mul_assoc, hw_eq] at hwarm; rw [hc_eq] at hcold
    linarith

/-! ## 3. Unconditional Stretched-Log Closure (`SB #727` Headline Theorem) -/

/-- **Unconditional Untruncated Stretched-Logarithmic Closure (`p = 3, α = 1`, all `3 ∤ c`):**
Completely removes `SB #726`'s conditional `coldSet` and `gibbsZ ≤ C₀` hypotheses for:
1. Untruncated `E_Haar[H_M^{-β} χ²_M]` for all `0 ≤ β < q₀` (including `β = 0`, `E_Haar[χ²_M]`).
2. Unconditional `gibbsDelta 3 c 1 M β` for all `0 < β < q₀`. -/
theorem p3_a1_untruncated_haar_chi2_stretched_log_closure {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) :
    ∃ q₀ : ℝ, 0 < q₀ ∧
      (∀ β : ℝ, 0 ≤ β → β < q₀ → ∃ C' c'_s : ℝ, 0 < C' ∧ 0 < c'_s ∧ ∀ M : ℕ,
        (∑ x₀ ∈ coprimeModP 3 (1 + M), (statSyracuseDensity 3 c 1 M x₀) ^ (-β) * tangentChi2 3 c 1 M x₀) /
          ((coprimeModP 3 (1 + M)).card : ℝ) ≤
          C' * Real.exp (-c'_s * (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3))) ∧
      (∀ β : ℝ, 0 < β → β < q₀ → ∃ C c_s : ℝ, 0 < C ∧ 0 < c_s ∧ ∀ M : ℕ, 1 ≤ M →
        gibbsDelta 3 c 1 M β ≤
          C * Real.exp (-c_s * (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3))) := by
  obtain ⟨q₀, C₀, hq₀, hC₀, hZ_all⟩ := p3_all_c_uniform_gibbsZ_q0
  have hZ := hZ_all hc
  obtain ⟨C_l1, c_s, hCl1, hc_s, hl1⟩ := p3_a1_l1_and_nu_chi2_stretched_log_decay hc
  refine ⟨q₀, hq₀, ?_, ?_⟩
  · intro β hβ0 hβq
    set θ : ℝ := (q₀ - β) / (1 + q₀)
    have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hβq) (by linarith)
    refine ⟨(5 / 7 + (25 / 49) * C₀) * C_l1 ^ θ, c_s * θ, by positivity, by positivity, fun M => ?_⟩
    refine (p3_a1_untruncated_chi2_and_sub_q0_tilted_interp hc hq₀ hC₀ hZ hβ0 hβq M).trans ?_
    have hL_nn : 0 ≤ (∑ x₀ ∈ coprimeModP 3 (1 + M), ∑ j ∈ Finset.range 3,
        |statSyracuseDensity 3 c 1 (M + 1) (x₀ + j * 3 ^ (1 + M)) - statSyracuseDensity 3 c 1 M x₀|) /
        ((coprimeModP 3 (1 + (M + 1))).card : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
    have hp := Real.rpow_le_rpow hL_nn (hl1 M).1 hθ_pos.le
    rw [Real.mul_rpow hCl1.le (Real.exp_pos _).le, ← Real.exp_mul] at hp
    exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by ring_nf)
  · intro β hβ0 hβq
    exact (p3_a1_warm_gibbs_chi2_and_delta_stretched_log_decay hc).2.1 β q₀ C₀ hβ0 hβq hC₀ (fun M _ => hZ M)

/-! ## 4. Exact `m`-State Sharpness Foil (`β ≥ q₀ = 1/2`) & Principal Bundle -/

/-- Exact `m`-state `q₀ = 1/2` sharpness foil proving exponent tightness on `0 ≤ β < 1/2`
and certifying why `β ≥ q₀` remains genuinely open. -/
theorem beta_ge_q0_tilted_chi2_foil_witness (m : ℕ) (hm : 2 ≤ m) :
    let hc_v : ℝ := 1 / (m : ℝ) ^ 2
    let hw_v : ℝ := ((m : ℝ) - hc_v) / ((m : ℝ) - 1)
    let r_cold : Fin 3 → ℝ := fun j =>
      match j with | ⟨0, _⟩ => 2 / 7 | ⟨1, _⟩ => 10 / 7 | ⟨2, _⟩ => 9 / 7
    let chi2_cold : ℝ := (∑ j : Fin 3, (r_cold j - 1) ^ 2) / 3
    let l1_cold : ℝ := (∑ j : Fin 3, |r_cold j - 1|) / 3
    let mean_h : ℝ := (hc_v + ((m : ℝ) - 1) * hw_v) / (m : ℝ)
    let Z_half : ℝ := (hc_v ^ (-(1 / 2 : ℝ)) + ((m : ℝ) - 1) * hw_v ^ (-(1 / 2 : ℝ))) / (m : ℝ)
    let e_haar_l1 : ℝ := (hc_v * l1_cold) / (m : ℝ)
    let e_chi2_b0 : ℝ := chi2_cold / (m : ℝ)
    let e_chi2_bh : ℝ := (hc_v ^ (-(1 / 2 : ℝ)) * chi2_cold) / (m : ℝ)
    let e_chi2_b1 : ℝ := (hc_v ^ (-(1 : ℝ)) * chi2_cold) / (m : ℝ)
    mean_h = 1 ∧
    ((∑ j : Fin 3, r_cold j) / 3 = 1) ∧
    (∀ j : Fin 3, (2 / 7 : ℝ) ≤ r_cold j ∧ r_cold j ≤ 11 / 7) ∧
    Z_half < 2 ∧
    e_haar_l1 = 10 / (21 * (m : ℝ) ^ 3) ∧
    e_chi2_b0 = 38 / (147 * (m : ℝ)) ∧
    e_chi2_bh = 38 / 147 ∧
    e_chi2_b1 = 38 * (m : ℝ) / 147 := by
  intro hc_v hw_v r_cold chi2_cold l1_cold mean_h Z_half e_haar_l1 e_chi2_b0 e_chi2_bh e_chi2_b1
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hhc_pos : 0 < hc_v := by dsimp [hc_v]; positivity
  have hhw_gt1 : 1 < hw_v := by
    dsimp [hw_v, hc_v]; rw [one_lt_div hm1_pos]
    have : 1 / (m : ℝ) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
    linarith
  have hhc_half : hc_v ^ (-(1 / 2 : ℝ)) = (m : ℝ) := by
    dsimp [hc_v]; rw [one_div, Real.inv_rpow (sq_nonneg _), ← Real.rpow_neg (sq_nonneg _), neg_neg,
        show ((m : ℝ) ^ 2) = (m : ℝ) ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast],
        ← Real.rpow_mul hm_pos.le]; norm_num
  have hhc_one : hc_v ^ (-(1 : ℝ)) = (m : ℝ) ^ 2 := by
    dsimp [hc_v]; rw [Real.rpow_neg_one, one_div, inv_inv]
  have hmean : mean_h = 1 := by
    dsimp [mean_h, hw_v]; field_simp [hm_pos.ne', hm1_pos.ne']; ring
  have hcons : (∑ j : Fin 3, r_cold j) / 3 = 1 := by
    simp [Fin.sum_univ_three, r_cold]; norm_num
  have hsb : ∀ j : Fin 3, (2 / 7 : ℝ) ≤ r_cold j ∧ r_cold j ≤ 11 / 7 := by
    intro j; fin_cases j <;> (simp [r_cold]; norm_num)
  have hchi2 : chi2_cold = 38 / 147 := by
    simp [chi2_cold, Fin.sum_univ_three, r_cold]; norm_num
  have hl1 : l1_cold = 10 / 21 := by
    simp [l1_cold, Fin.sum_univ_three, r_cold]; norm_num
  have hZ : Z_half < 2 := by
    dsimp [Z_half]; rw [hhc_half, div_lt_iff₀ hm_pos]
    have hhw_lt1 : hw_v ^ (-(1 / 2 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hhw_gt1 (by norm_num)
    nlinarith
  refine ⟨hmean, hcons, hsb, hZ, ?_, ?_, ?_, ?_⟩
  · dsimp [e_haar_l1]; rw [hl1]; dsimp [hc_v]; field_simp [hm_pos.ne']
  · dsimp [e_chi2_b0]; rw [hchi2]; field_simp [hm_pos.ne']
  · dsimp [e_chi2_bh]; rw [hhc_half, hchi2]; field_simp [hm_pos.ne']
  · dsimp [e_chi2_b1]; rw [hhc_one, hchi2]; field_simp [hm_pos.ne']

/-- **Principal bundled declaration (`SB #727`):**
Unites Pillar 1 (universal Reverse-Minkowski operator conservation, superadditivity,
sub-eigenvector induction, universal `DE-0578` strict barrier, exact `k = 1` eigenpair
`3 q^3 / (1 + q^2 + q^4)`, compact `k = 2 / 3` certificates yielding `α_max ≤ 1.309188`,
`ψ(-1) ≤ 0.115325`, `ψ(-2) ≤ 0.293722`) and Pillar 2 (unconditional uniform `gibbsZ ≤ C₀`
for all `3 ∤ c`, Markov bound, optimal-threshold interpolation, unconditional
stretched-logarithmic closure of untruncated `E_Haar[H_M^{-β} χ²_M]` and `gibbsDelta` for
`0 ≤ β < q₀`, and exact `m`-state `q₀ = 1/2` sharpness foil).

Honest scope limit: `collatz_conjecture_closed = false`, `wall3_q1_closed = false`. -/
theorem rm_operator_and_untruncated_chi2_core :
    (∀ {p k : ℕ} {c : ℤ} {α : ℝ} (w : ℕ → ℝ),
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ k → 0 < α →
      ∑ s ∈ coprimeModP p (k + 1), rmLiftOp p c k α w s = (p : ℝ) * ∑ r ∈ coprimeModP p k, w r) ∧
    (∀ {p k : ℕ} {c : ℤ} {α β : ℝ} {w : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ k → 0 < α → 0 < β →
      (∀ r ∈ coprimeModP p k, 0 < w r) →
      (∀ s ∈ coprimeModP p (k + 1), 0 < rmLiftOp p c k α w s) →
      (∃ r ∈ coprimeModP p k, rmOp p c k α β w r < w r) ∧
      (∃ r ∈ coprimeModP p k, rmOpInf p c k α w r < w r)) ∧
    (∀ {c : ℤ} {α : ℝ}, ¬ ((3 : ℤ) ∣ c) → 0 < α →
      3 * ((2 : ℝ) ^ (-α)) ^ 3 / (1 + ((2 : ℝ) ^ (-α)) ^ 2 + ((2 : ℝ) ^ (-α)) ^ 4) < 1) ∧
    (1 - Real.log (feketeKrasikovFloor 3 1) / Real.log 3 ≤
      1 - Real.log (89 / 125 : ℝ) / Real.log 3 ∧
      1 - Real.log (89 / 125 : ℝ) / Real.log 3 < 1309189 / 1000000 ∧
      (Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
          (fun M : ℕ => Real.log (gibbsZ 3 1 1 M 1) / ((M : ℝ) * Real.log 3)) ∧
        Filter.limsup (fun M : ℕ => Real.log (gibbsZ 3 1 1 M 1) / ((M : ℝ) * Real.log 3)) Filter.atTop ≤
          -Real.log (881 / 1000 : ℝ) / Real.log 3) ∧
      (Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
          (fun M : ℕ => Real.log (gibbsZ 3 1 1 M 2) / ((M : ℝ) * Real.log 3)) ∧
        Filter.limsup (fun M : ℕ => Real.log (gibbsZ 3 1 1 M 2) / ((M : ℝ) * Real.log 3)) Filter.atTop ≤
          -2 * Real.log (851 / 1000 : ℝ) / Real.log 3)) ∧
    (∀ {c : ℤ}, ¬ ((3 : ℤ) ∣ c) →
      ∃ q₀ : ℝ, 0 < q₀ ∧
        (∀ β : ℝ, 0 ≤ β → β < q₀ → ∃ C' c'_s : ℝ, 0 < C' ∧ 0 < c'_s ∧ ∀ M : ℕ,
          (∑ x₀ ∈ coprimeModP 3 (1 + M), (statSyracuseDensity 3 c 1 M x₀) ^ (-β) * tangentChi2 3 c 1 M x₀) /
            ((coprimeModP 3 (1 + M)).card : ℝ) ≤
            C' * Real.exp (-c'_s * (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3))) ∧
        (∀ β : ℝ, 0 < β → β < q₀ → ∃ C c_s : ℝ, 0 < C ∧ 0 < c_s ∧ ∀ M : ℕ, 1 ≤ M →
          gibbsDelta 3 c 1 M β ≤
            C * Real.exp (-c_s * (Real.log ((M + 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 3)))) ∧
    (∀ m : ℕ, 2 ≤ m →
      (1 / (m : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) * (38 / 147 : ℝ) / (m : ℝ) = 38 / 147) := by
  have hc3 := p3_a1_k3_rm_certificates
  refine ⟨fun w hp ho hc hk hα => rmLiftOp_global_mean_conservation hp ho hc hk hα w,
    fun hp ho hc hk hα hβ hw hl => rm_operator_strict_barrier hp ho hc hk hα hβ hw hl,
    fun hc hα => (p3_k1_rm_inf_exact_eigenpair hc hα).1,
    ⟨hc3.2.1, hc3.2.2.1, hc3.2.2.2.1, hc3.2.2.2.2⟩,
    fun hc => p3_a1_untruncated_haar_chi2_stretched_log_closure hc,
    fun m hm => by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      rw [one_div, Real.inv_rpow (sq_nonneg _), ← Real.rpow_neg (sq_nonneg _), neg_neg,
          show (m : ℝ) ^ 2 = (m : ℝ) ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast],
          ← Real.rpow_mul hm_pos.le]; norm_num; field_simp [hm_pos.ne']⟩

end

end CollatzSynthesis.UntruncatedStationaryChi2Core

/- APAF Bioinformatics | UntruncatedStationaryChi2Core.lean | Approved | 2026-12-28 -/
