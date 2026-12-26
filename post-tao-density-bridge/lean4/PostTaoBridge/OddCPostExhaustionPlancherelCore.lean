/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.PostExhaustionPlancherelCore
import PostTaoBridge.OddCTwoThreeAdicResonanceDecouplingCore

/-!
# Odd-`c` Post-Exhaustion Plancherel `L²` Decomposition & Bilinear Contractivity (`PT #265`)

Lifts `PostTaoBridge.PostExhaustionPlancherelCore` uniformly to every odd integer `c ≥ 1` with
`3 ∤ c`, reusing `inner3`, `l2NormSq3`, `IsMeanZero3`, `plancherel_mean_zero_inner`,
`parseval_l2_mean_zero`, and `fourierCoeff3_sub` together with the trap-set coupling
`stoppedCoupledDistC` from `OddCTwoThreeAdicResonanceDecouplingCore` (`PT #263`):

1. **`detSyrDistC` & `post_exhaustion_active_l2_variance_decomposition_odd_c`:**
   - Exact Plancherel `L²` Parseval decomposition of `resonanceDiscrepancyL2C c N p` over off-DC
     Fourier modes `ξ ≠ 0` in `ZMod (3 ^ N)`.
   - Active-orbit `3`-adic Fourier lock (`cantorTupleStateC c N (syrHalvingTupleC c t x)`) at any
     depth `t ≥ N`, `L²` splitting against `stoppedCoupledDistC c N T Ω w t` for any
     forward-invariant finite trap set `T`, exact agreement outside `T`, and sharp `ℓ₁` bound
     `≤ 2 * ∑_{x ∈ Ω, x_t ∈ T} w x`.
   - Non-monotone distinct-state zig-zag Cantor membership upgrade retiring step-by-step
     monotonicity in favour of the odd-`c` product-spread condition (and the lower-envelope
     sufficient condition `(3 * x_min + c) ^ N_star * x_min < x_max * (3 * x_min) ^ N_star`).
2. **`carry_regeneration_bilinear_fourier_contractivity_step_odd_c`:**
   - Exponential `L²`, off-DC Fourier energy, `ℓ₁`, and bilinear observable pairing decay
     (`Tendsto` to `0`) for any linear operator `K` preserving `stationarySyracuseMeasureC (c : ℤ) N`
     and contracting `IsMeanZero3 N` by `ρ_N ∈ [0, 1)`.
3. **`nonmonotone_zigzag_five_and_trap_witness`:**
   - Explicit `c = 5` non-monotone distinct-state zig-zag orbit
     `[3, 7, 13, 11, 19, 31, 49]` (`11 < 13` drop, entering the `{19, 31, 49}` trap cycle) landing
     in `strictClimbingCantorSetC 5 6`.
   - Concrete `fiveTrapSet` (`{1, 5, 19, 31, 49, 23, 29, 37}`) agreement/absorption compatibility,
     rank-1 non-vacuity witness for `carry_regeneration_bilinear_fourier_contractivity_step_odd_c`,
     and `c = 3` sharpness (`cantorTupleStateC 3 1 [1] = 0`).

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCPostExhaustionPlancherelCore

open scoped BigOperators Classical
open Real Complex
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.ThreeAdicClimbingCantorPinch
open PostTaoBridge.PostExhaustionCarryTransferMixing
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCRenewalAndClimbingCore
open PostTaoBridge.OddCTwoThreeAdicResonanceDecouplingCore

/-! ## 1. Deterministic Odd-`c` Distribution & Stopped-Mass Non-Negativity -/

/-- Deterministic `t`-step odd-`c` Syracuse `3`-adic residue distribution for weighted `(Ω, w)`. -/
noncomputable def detSyrDistC (c t N : ℕ) (Ω : Finset ℕ) (w : ℕ → ℝ) (y : ZMod (3 ^ N)) : ℝ :=
  ∑ x ∈ Ω, if ((Nat.iterate (syrOddStepC c) t x : ℕ) : ZMod (3 ^ N)) = y then w x else 0

lemma l2NormSq3_sub_stationaryC_eq_resonance (c N : ℕ) (p : ZMod (3 ^ N) → ℝ) :
    l2NormSq3 N (fun x => p x - stationarySyracuseMeasureC (c : ℤ) N x) =
      resonanceDiscrepancyL2C c N p := rfl

private lemma syrOddStepC_iter_eq_cantorTupleStateC {c : ℕ} (hc_odd : c % 2 = 1)
    (t x N : ℕ) (hx : 1 ≤ x) (hodd : x % 2 = 1) (hNt : N ≤ t) :
    ((Nat.iterate (syrOddStepC c) t x : ℕ) : ZMod (3 ^ N)) =
      cantorTupleStateC c N (syrHalvingTupleC c t x) := by
  have hlock := syracuse_halving_tuple_locks_three_adic_state_odd_c hc_odd t x N hx hodd hNt
  rw [hlock.2.2.2]
  unfold cantorTupleStateC
  rw [show cantorTupleState N (syrHalvingTupleC c t x) =
      ((2 : ZMod (3 ^ N)) ^ (syrHalvingTupleC c t x).sum)⁻¹ *
        (syracuseTupleC (syrHalvingTupleC c t x) : ZMod (3 ^ N)) by rfl]
  unfold syracuseTupleCC
  push_cast
  ring

private lemma stoppedAbsorbedMassC_nonneg_aux (c N : ℕ) (T Ω : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ x ∈ Ω, 0 ≤ w x) : ∀ s y, 0 ≤ stoppedAbsorbedMassC c N T Ω w s y
  | 0, _ => Finset.sum_nonneg fun x hx => by
      split_ifs <;> [exact hw x hx; exact le_rfl; exact le_rfl]
  | s + 1, y => add_nonneg
      (syracuseRenewalOpC_nonneg (c : ℤ) N _ (stoppedAbsorbedMassC_nonneg_aux c N T Ω w hw s) y)
      (Finset.sum_nonneg fun x hx => by split_ifs <;> [exact hw x hx; exact le_rfl; exact le_rfl])

private lemma syrOddStepC_eq_of_div {c x k y : ℕ} (hx : 1 ≤ x) (hodd : y % 2 = 1)
    (hmul : 2 ^ k * y = 3 * x + c) : syrOddStepC c x = y := by
  have hv : v2 (3 * x + c) = k := by
    rw [← hmul]
    exact v2_pow_two_mul_odd k y hodd
  have hdiv : (3 * x + c) / 2 ^ v2 (3 * x + c) = y := by
    rw [hv, ← hmul, Nat.mul_div_cancel_left _ (by positivity)]
  unfold syrOddStepC
  simp only [show x ≠ 0 by omega, ↓reduceIte, hdiv]

/-! ## 2. Exact Plancherel `L²` Decomposition, Active-Orbit Split, & Zig-Zag Upgrade -/

/-- Exact odd-`c` Plancherel `L²` Parseval decomposition, active-orbit `3`-adic Fourier lock
with stopped trap-set coupling avoiding any forward-invariant finite trap set `T`, and
non-monotone distinct-state zig-zag Cantor membership upgrade. -/
theorem post_exhaustion_active_l2_variance_decomposition_odd_c
    {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    (∀ (N : ℕ) (p : ZMod (3 ^ N) → ℝ), ∑ x, p x = 1 →
      resonanceDiscrepancyL2C c N p = (1 / (3 : ℝ) ^ N) *
        ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ N))).erase 0,
          ‖fourierCoeff3 N p ξ - fourierCoeff3 N (stationarySyracuseMeasureC (c : ℤ) N) ξ‖ ^ 2) ∧
    (∀ (t N : ℕ), 1 ≤ N → N ≤ t →
      ∀ (T : Finset ℕ), (∀ x ∈ T, syrOddStepC c x ∈ T) →
      ∀ (Ω : Finset ℕ), (∀ x ∈ Ω, 1 ≤ x ∧ x % 2 = 1) →
      ∀ (w : ℕ → ℝ), (∀ x ∈ Ω, 0 ≤ w x) → ∑ x ∈ Ω, w x = 1 →
      (∀ ξ : ZMod (3 ^ N),
        fourierCoeff3 N (detSyrDistC c t N Ω w) ξ =
          ∑ x ∈ Ω, (w x : ℂ) * zmodChar3 N ξ (cantorTupleStateC c N (syrHalvingTupleC c t x))) ∧
      resonanceDiscrepancyL2C c N (detSyrDistC c t N Ω w) ≤
        2 * resonanceDiscrepancyL2C c N (stoppedCoupledDistC c N T Ω w t) +
          2 * l2NormSq3 N (fun y => detSyrDistC c t N Ω w y - stoppedCoupledDistC c N T Ω w t y) ∧
      ((∀ x ∈ Ω, Nat.iterate (syrOddStepC c) t x ∉ T) →
        detSyrDistC c t N Ω w = stoppedCoupledDistC c N T Ω w t ∧
        resonanceDiscrepancyL2C c N (detSyrDistC c t N Ω w) =
          resonanceDiscrepancyL2C c N (stoppedCoupledDistC c N T Ω w t)) ∧
      (∑ y : ZMod (3 ^ N), |detSyrDistC c t N Ω w y - stoppedCoupledDistC c N T Ω w t y| ≤
        2 * ∑ x ∈ Ω, if Nat.iterate (syrOddStepC c) t x ∈ T then w x else 0)) ∧
    (∀ (N_star x_min x_max : ℕ), 1 ≤ N_star →
      x_min % 2 = 1 → 1 ≤ x_min →
      Nat.iterate (syrOddStepC c) N_star x_min = x_max →
      (∀ r < N_star, x_min ≤ Nat.iterate (syrOddStepC c) r x_min) →
      (3 * x_min + c) ^ N_star * x_min < x_max * (3 * x_min) ^ N_star →
      2 ^ (syrHalvingTupleC c N_star x_min).sum < 3 ^ N_star ∧
        (syrHalvingTupleC c N_star x_min).sum ≤ strictMaxHalvingBudget N_star ∧
        (x_max : ZMod (3 ^ N_star)) ∈ strictClimbingCantorSetC c N_star) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N p hp
    have hpi := (stationarySyracuseMeasureC_prob hc3 N).2
    have hmz : IsMeanZero3 N (fun x => p x - stationarySyracuseMeasureC (c : ℤ) N x) := by
      unfold IsMeanZero3
      rw [Finset.sum_sub_distrib, hp, hpi, sub_self]
    rw [← l2NormSq3_sub_stationaryC_eq_resonance, parseval_l2_mean_zero N _ hmz]
    congr 1
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [fourierCoeff3_sub]
  · intro t N hN hNt T hT_inv Ω hΩ w hw_nn hw_sum
    have hcoup := stopped_syracuse_carry_regeneration_coupling_odd_c
      hc3 hN T hT_inv Ω w hw_nn hw_sum
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ξ
      unfold fourierCoeff3 detSyrDistC
      have hterm : ∀ y : ZMod (3 ^ N),
          ((∑ x ∈ Ω, if ((Nat.iterate (syrOddStepC c) t x : ℕ) : ZMod (3 ^ N)) = y
            then w x else 0 : ℝ) : ℂ) * zmodChar3 N ξ y =
          ∑ x ∈ Ω, if ((Nat.iterate (syrOddStepC c) t x : ℕ) : ZMod (3 ^ N)) = y then
            (w x : ℂ) * zmodChar3 N ξ y else 0 := by
        intro y
        rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [syrOddStepC_iter_eq_cantorTupleStateC hc_odd t x N (hΩ x hx).1 (hΩ x hx).2 hNt]
      simp [eq_comm]
    · unfold resonanceDiscrepancyL2C l2NormSq3
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      set a := detSyrDistC c t N Ω w y - stoppedCoupledDistC c N T Ω w t y
      set b := stoppedCoupledDistC c N T Ω w t y - stationarySyracuseMeasureC (c : ℤ) N y
      have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg _
      have heq : detSyrDistC c t N Ω w y - stationarySyracuseMeasureC (c : ℤ) N y = a + b := by ring
      rw [heq]
      linarith
    · intro hact
      have hdet_eq : detSyrDistC c t N Ω w = stoppedCoupledDistC c N T Ω w t := by
        funext y
        rw [hcoup.2.2.1 t hact y]
        rfl
      exact ⟨hdet_eq, by rw [hdet_eq]⟩
    · have hsum_det : ∑ y : ZMod (3 ^ N), detSyrDistC c t N Ω w y = 1 := by
        unfold detSyrDistC
        rw [Finset.sum_comm]
        calc ∑ x ∈ Ω, ∑ y : ZMod (3 ^ N),
              (if ((Nat.iterate (syrOddStepC c) t x : ℕ) : ZMod (3 ^ N)) = y then w x else 0)
            = ∑ x ∈ Ω, w x := Finset.sum_congr rfl fun x _ => by simp [eq_comm]
          _ = 1 := hw_sum
      let q : ZMod (3 ^ N) → ℝ := fun y =>
        ∑ x ∈ Ω, if Nat.iterate (syrOddStepC c) t x ∉ T ∧
          ((Nat.iterate (syrOddStepC c) t x : ℕ) : ZMod (3 ^ N)) = y then w x else 0
      have hact_le : ∀ y : ZMod (3 ^ N), q y ≤ detSyrDistC c t N Ω w y := fun y =>
        Finset.sum_le_sum fun x hx => by
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd h1.2 h2
          · exact hw_nn x hx
          · exact le_rfl
      have hact_le' : ∀ y : ZMod (3 ^ N), q y ≤ stoppedCoupledDistC c N T Ω w t y := fun y => by
        unfold stoppedCoupledDistC
        exact le_add_of_nonneg_right (stoppedAbsorbedMassC_nonneg_aux c N T Ω w hw_nn t y)
      have hq_sum : ∑ y : ZMod (3 ^ N), q y =
          ∑ x ∈ Ω, if Nat.iterate (syrOddStepC c) t x ∉ T then w x else 0 := by
        unfold q
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hxT : Nat.iterate (syrOddStepC c) t x ∉ T
        · simp [hxT, eq_comm]
        · simp [hxT]
      have htot_sum : (∑ x ∈ Ω, if Nat.iterate (syrOddStepC c) t x ∉ T then w x else 0) +
          (∑ x ∈ Ω, if Nat.iterate (syrOddStepC c) t x ∈ T then w x else 0) = 1 := by
        rw [← Finset.sum_add_distrib]
        calc ∑ x ∈ Ω, ((if Nat.iterate (syrOddStepC c) t x ∉ T then w x else 0) +
                if Nat.iterate (syrOddStepC c) t x ∈ T then w x else 0)
            = ∑ x ∈ Ω, w x := Finset.sum_congr rfl fun x _ => by
                by_cases hmem : Nat.iterate (syrOddStepC c) t x ∈ T <;> simp [hmem]
          _ = 1 := hw_sum
      calc ∑ y : ZMod (3 ^ N), |detSyrDistC c t N Ω w y - stoppedCoupledDistC c N T Ω w t y|
          ≤ ∑ y : ZMod (3 ^ N),
              ((detSyrDistC c t N Ω w y - q y) + (stoppedCoupledDistC c N T Ω w t y - q y)) :=
            Finset.sum_le_sum fun y _ => by
              have h1 := hact_le y
              have h2 := hact_le' y
              rw [abs_le]
              constructor <;> linarith
        _ = (∑ y, detSyrDistC c t N Ω w y - ∑ y, q y) +
              (∑ y, stoppedCoupledDistC c N T Ω w t y - ∑ y, q y) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = 2 * ∑ x ∈ Ω, if Nat.iterate (syrOddStepC c) t x ∈ T then w x else 0 := by
            rw [hsum_det, hcoup.2.1 t, hq_sum]
            linarith
  · intro N_star x_min x_max hN hodd hx_pos hyN hmin_le hpow_lt
    have hprod_num : (∏ r ∈ Finset.range N_star, (3 * Nat.iterate (syrOddStepC c) r x_min + c)) *
        x_min ^ N_star ≤ (3 * x_min + c) ^ N_star *
          (∏ r ∈ Finset.range N_star, Nat.iterate (syrOddStepC c) r x_min) := by
      have hterm : ∀ r ∈ Finset.range N_star,
          (3 * Nat.iterate (syrOddStepC c) r x_min + c) * x_min ≤
            (3 * x_min + c) * Nat.iterate (syrOddStepC c) r x_min := by
        intro r hr
        have hge := hmin_le r (Finset.mem_range.mp hr)
        nlinarith
      have hprod := Finset.prod_le_prod hterm
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_const, Finset.card_range] at hprod
      exact hprod
    have h3x_pos : 0 < (3 * x_min) ^ N_star := by positivity
    have hy_pos : ∀ s : ℕ, 1 ≤ Nat.iterate (syrOddStepC c) s x_min := fun s => by
      induction s with
      | zero => exact hx_pos
      | succ s ih => rw [Function.iterate_succ_apply']; exact syrOddStepC_pos ih
    have hspread_pow :
        (x_min * ∏ r ∈ Finset.range N_star, (3 * Nat.iterate (syrOddStepC c) r x_min + c)) *
          ((3 * x_min) ^ N_star * x_min ^ N_star) <
        (3 ^ N_star * x_max * ∏ r ∈ Finset.range N_star, Nat.iterate (syrOddStepC c) r x_min) *
          ((3 * x_min) ^ N_star * x_min ^ N_star) := by
      have h3_eq : (3 * x_min) ^ N_star = 3 ^ N_star * x_min ^ N_star := by ring
      calc (x_min * ∏ r ∈ Finset.range N_star, (3 * Nat.iterate (syrOddStepC c) r x_min + c)) *
            ((3 * x_min) ^ N_star * x_min ^ N_star)
          = (3 * x_min) ^ N_star * x_min *
              ((∏ r ∈ Finset.range N_star, (3 * Nat.iterate (syrOddStepC c) r x_min + c)) *
                x_min ^ N_star) := by ring
        _ ≤ (3 * x_min) ^ N_star * x_min *
              ((3 * x_min + c) ^ N_star *
                ∏ r ∈ Finset.range N_star, Nat.iterate (syrOddStepC c) r x_min) :=
            Nat.mul_le_mul_left _ hprod_num
        _ = ((3 * x_min + c) ^ N_star * x_min) *
              ((3 * x_min) ^ N_star *
                ∏ r ∈ Finset.range N_star, Nat.iterate (syrOddStepC c) r x_min) := by ring
        _ < (x_max * (3 * x_min) ^ N_star) *
              ((3 * x_min) ^ N_star *
                ∏ r ∈ Finset.range N_star, Nat.iterate (syrOddStepC c) r x_min) :=
            Nat.mul_lt_mul_of_pos_right hpow_lt
              (Nat.mul_pos h3x_pos (Finset.prod_pos fun r _ => hy_pos r))
        _ = (3 ^ N_star * x_max *
              ∏ r ∈ Finset.range N_star, Nat.iterate (syrOddStepC c) r x_min) *
            ((3 * x_min) ^ N_star * x_min ^ N_star) := by rw [h3_eq]; ring
    have hspread : x_min * ∏ r ∈ Finset.range N_star, (3 * Nat.iterate (syrOddStepC c) r x_min + c) <
        3 ^ N_star * x_max * ∏ r ∈ Finset.range N_star, Nat.iterate (syrOddStepC c) r x_min :=
      lt_of_mul_lt_mul_right hspread_pow (Nat.zero_le _)
    exact (cycle_min_to_max_segment_strict_cantor_membership_odd_c hc_odd).2
      N_star x_min x_max hN hodd hx_pos hyN hspread

/-! ## 3. Odd-`c` Carry-Regeneration Bilinear Fourier Contractivity -/

/-- Bilinear Fourier and `L²` contractivity step for any linear carry-regeneration operator `K`
preserving `stationarySyracuseMeasureC (c : ℤ) N` and contracting `IsMeanZero3 N` by `ρ_N < 1`. -/
theorem carry_regeneration_bilinear_fourier_contractivity_step_odd_c
    {c : ℕ} (hc3 : c % 3 ≠ 0) (N : ℕ) (ρ_N : ℝ) (hρ_nn : 0 ≤ ρ_N) (hρ_lt : ρ_N < 1)
    (K : (ZMod (3 ^ N) → ℝ) →ₗ[ℝ] (ZMod (3 ^ N) → ℝ))
    (hstat : K (stationarySyracuseMeasureC (c : ℤ) N) = stationarySyracuseMeasureC (c : ℤ) N)
    (hgap : ∀ f : ZMod (3 ^ N) → ℝ, IsMeanZero3 N f →
      IsMeanZero3 N (K f) ∧ l2NormSq3 N (K f) ≤ ρ_N ^ 2 * l2NormSq3 N f)
    (p : ZMod (3 ^ N) → ℝ) (hp_sum : ∑ x, p x = 1) :
    (∀ r : ℕ,
      let diff := fun x => (K^[r] p) x - stationarySyracuseMeasureC (c : ℤ) N x
      IsMeanZero3 N diff ∧
      resonanceDiscrepancyL2C c N (K^[r] p) ≤ ρ_N ^ (2 * r) * resonanceDiscrepancyL2C c N p ∧
      Real.sqrt (resonanceDiscrepancyL2C c N (K^[r] p)) ≤
        ρ_N ^ r * Real.sqrt (resonanceDiscrepancyL2C c N p) ∧
      (1 / (3 : ℝ) ^ N) *
        ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ N))).erase 0,
          ‖fourierCoeff3 N (K^[r] p) ξ -
            fourierCoeff3 N (stationarySyracuseMeasureC (c : ℤ) N) ξ‖ ^ 2 ≤
        ρ_N ^ (2 * r) * resonanceDiscrepancyL2C c N p ∧
      ∑ x : ZMod (3 ^ N), |diff x| ≤
        Real.sqrt ((3 : ℝ) ^ N) * ρ_N ^ r * Real.sqrt (resonanceDiscrepancyL2C c N p) ∧
      (∀ g : ZMod (3 ^ N) → ℝ,
        inner3 N g diff = (1 / (3 : ℝ) ^ N) *
          ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ N))).erase 0,
            (starRingEnd ℂ (fourierCoeff3 N g ξ) *
              (fourierCoeff3 N (K^[r] p) ξ -
                fourierCoeff3 N (stationarySyracuseMeasureC (c : ℤ) N) ξ)).re ∧
        |inner3 N g diff| ≤
          ρ_N ^ r * Real.sqrt (l2NormSq3 N g) * Real.sqrt (resonanceDiscrepancyL2C c N p))) ∧
    Filter.Tendsto (fun r : ℕ => ρ_N ^ r * Real.sqrt (resonanceDiscrepancyL2C c N p))
      Filter.atTop (nhds 0) := by
  have hpi_sum := (stationarySyracuseMeasureC_prob hc3 N).2
  have hdiff0_mz : IsMeanZero3 N (fun x => p x - stationarySyracuseMeasureC (c : ℤ) N x) := by
    unfold IsMeanZero3
    rw [Finset.sum_sub_distrib, hp_sum, hpi_sum, sub_self]
  have hK_iter_sub : ∀ r : ℕ,
      (fun x => (K^[r] p) x - stationarySyracuseMeasureC (c : ℤ) N x) =
        K^[r] (fun x => p x - stationarySyracuseMeasureC (c : ℤ) N x) := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      calc (fun x => K (K^[r] p) x - stationarySyracuseMeasureC (c : ℤ) N x)
          = K (K^[r] p) - stationarySyracuseMeasureC (c : ℤ) N := rfl
        _ = K (K^[r] p) - K (stationarySyracuseMeasureC (c : ℤ) N) := by rw [hstat]
        _ = K (K^[r] p - stationarySyracuseMeasureC (c : ℤ) N) := (map_sub K _ _).symm
        _ = K (K^[r] (fun x => p x - stationarySyracuseMeasureC (c : ℤ) N x)) := by
              rw [show K^[r] p - stationarySyracuseMeasureC (c : ℤ) N =
                fun x => (K^[r] p) x - stationarySyracuseMeasureC (c : ℤ) N x from rfl, ih]
  have hiter_decay : ∀ r : ℕ,
      IsMeanZero3 N (K^[r] (fun x => p x - stationarySyracuseMeasureC (c : ℤ) N x)) ∧
      l2NormSq3 N (K^[r] (fun x => p x - stationarySyracuseMeasureC (c : ℤ) N x)) ≤
        ρ_N ^ (2 * r) * resonanceDiscrepancyL2C c N p := by
    intro r
    induction r with
    | zero =>
      simp only [Function.iterate_zero, id_eq, mul_zero, pow_zero, one_mul]
      exact ⟨hdiff0_mz, le_rfl⟩
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hmz_r, hl2_r⟩ := ih
      obtain ⟨hmz_next, hl2_next⟩ := hgap _ hmz_r
      refine ⟨hmz_next, ?_⟩
      calc l2NormSq3 N (K (K^[r] (fun x => p x - stationarySyracuseMeasureC (c : ℤ) N x)))
          ≤ ρ_N ^ 2 * l2NormSq3 N (K^[r] (fun x => p x - stationarySyracuseMeasureC (c : ℤ) N x)) :=
            hl2_next
        _ ≤ ρ_N ^ 2 * (ρ_N ^ (2 * r) * resonanceDiscrepancyL2C c N p) :=
            mul_le_mul_of_nonneg_left hl2_r (sq_nonneg ρ_N)
        _ = ρ_N ^ (2 * (r + 1)) * resonanceDiscrepancyL2C c N p := by
            rw [mul_add, mul_one, pow_add]; ring
  constructor
  · intro r
    obtain ⟨hmz_r, hl2_r⟩ := hiter_decay r
    rw [← hK_iter_sub r] at hmz_r hl2_r
    have hres_le : resonanceDiscrepancyL2C c N (K^[r] p) ≤
        ρ_N ^ (2 * r) * resonanceDiscrepancyL2C c N p := hl2_r
    have hsqrt_le : Real.sqrt (resonanceDiscrepancyL2C c N (K^[r] p)) ≤
        ρ_N ^ r * Real.sqrt (resonanceDiscrepancyL2C c N p) := by
      calc Real.sqrt (resonanceDiscrepancyL2C c N (K^[r] p))
          ≤ Real.sqrt (ρ_N ^ (2 * r) * resonanceDiscrepancyL2C c N p) := Real.sqrt_le_sqrt hres_le
        _ = ρ_N ^ r * Real.sqrt (resonanceDiscrepancyL2C c N p) := by
            rw [show ρ_N ^ (2 * r) = (ρ_N ^ r) ^ 2 by rw [← pow_mul, mul_comm],
              Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hρ_nn r)]
    have hfour_eq : (1 / (3 : ℝ) ^ N) *
        ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ N))).erase 0,
          ‖fourierCoeff3 N (K^[r] p) ξ -
            fourierCoeff3 N (stationarySyracuseMeasureC (c : ℤ) N) ξ‖ ^ 2 =
        resonanceDiscrepancyL2C c N (K^[r] p) := by
      have hp := parseval_l2_mean_zero N
        (fun x => (K^[r] p) x - stationarySyracuseMeasureC (c : ℤ) N x) hmz_r
      rw [l2NormSq3_sub_stationaryC_eq_resonance] at hp
      rw [hp]
      congr 1
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [fourierCoeff3_sub]
    have hl1_le : ∑ x : ZMod (3 ^ N), |(K^[r] p) x - stationarySyracuseMeasureC (c : ℤ) N x| ≤
        Real.sqrt ((3 : ℝ) ^ N) * ρ_N ^ r * Real.sqrt (resonanceDiscrepancyL2C c N p) := by
      have : NeZero (3 ^ N) := ⟨pow_ne_zero N (by decide)⟩
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod (3 ^ N)))
        (fun _ => (1 : ℝ)) (fun x => |(K^[r] p) x - stationarySyracuseMeasureC (c : ℤ) N x|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        mul_one, sq_abs, Nat.cast_pow, Nat.cast_ofNat] at hcs
      have hsqrt_l1 : ∑ x : ZMod (3 ^ N), |(K^[r] p) x - stationarySyracuseMeasureC (c : ℤ) N x| ≤
          Real.sqrt ((3 : ℝ) ^ N * resonanceDiscrepancyL2C c N (K^[r] p)) := by
        calc ∑ x : ZMod (3 ^ N), |(K^[r] p) x - stationarySyracuseMeasureC (c : ℤ) N x|
            ≤ Real.sqrt ((∑ x : ZMod (3 ^ N),
                |(K^[r] p) x - stationarySyracuseMeasureC (c : ℤ) N x|) ^ 2) := by
              rw [Real.sqrt_sq (Finset.sum_nonneg fun x _ => abs_nonneg _)]
          _ ≤ Real.sqrt ((3 : ℝ) ^ N * resonanceDiscrepancyL2C c N (K^[r] p)) :=
              Real.sqrt_le_sqrt hcs
      calc ∑ x : ZMod (3 ^ N), |(K^[r] p) x - stationarySyracuseMeasureC (c : ℤ) N x|
          ≤ Real.sqrt ((3 : ℝ) ^ N) * Real.sqrt (resonanceDiscrepancyL2C c N (K^[r] p)) := by
            rwa [Real.sqrt_mul (by positivity)] at hsqrt_l1
        _ ≤ Real.sqrt ((3 : ℝ) ^ N) * (ρ_N ^ r * Real.sqrt (resonanceDiscrepancyL2C c N p)) :=
            mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
        _ = Real.sqrt ((3 : ℝ) ^ N) * ρ_N ^ r * Real.sqrt (resonanceDiscrepancyL2C c N p) := by
            ring
    refine ⟨hmz_r, hres_le, hsqrt_le, hfour_eq ▸ hres_le, hl1_le, fun g => ?_⟩
    have hpl := plancherel_mean_zero_inner N g
      (fun x => (K^[r] p) x - stationarySyracuseMeasureC (c : ℤ) N x) hmz_r
    have hpl' : inner3 N g (fun x => (K^[r] p) x - stationarySyracuseMeasureC (c : ℤ) N x) =
        (1 / (3 : ℝ) ^ N) *
          ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ N))).erase 0,
            (starRingEnd ℂ (fourierCoeff3 N g ξ) *
              (fourierCoeff3 N (K^[r] p) ξ -
                fourierCoeff3 N (stationarySyracuseMeasureC (c : ℤ) N) ξ)).re := by
      rw [hpl]
      congr 1
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [fourierCoeff3_sub]
    have hcs_gf := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod (3 ^ N)))
      (fun x => |g x|) (fun x => |(K^[r] p) x - stationarySyracuseMeasureC (c : ℤ) N x|)
    simp only [sq_abs] at hcs_gf
    have hinner_abs : |inner3 N g (fun x => (K^[r] p) x - stationarySyracuseMeasureC (c : ℤ) N x)| ≤
        ∑ x : ZMod (3 ^ N), |g x| * |(K^[r] p) x - stationarySyracuseMeasureC (c : ℤ) N x| := by
      unfold inner3
      calc |∑ x : ZMod (3 ^ N), g x * ((K^[r] p) x - stationarySyracuseMeasureC (c : ℤ) N x)|
          ≤ ∑ x : ZMod (3 ^ N), |g x * ((K^[r] p) x - stationarySyracuseMeasureC (c : ℤ) N x)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x : ZMod (3 ^ N), |g x| * |(K^[r] p) x - stationarySyracuseMeasureC (c : ℤ) N x| :=
            Finset.sum_congr rfl fun x _ => abs_mul _ _
    have hcs_sqrt :
        ∑ x : ZMod (3 ^ N), |g x| * |(K^[r] p) x - stationarySyracuseMeasureC (c : ℤ) N x| ≤
          Real.sqrt (l2NormSq3 N g) * Real.sqrt (resonanceDiscrepancyL2C c N (K^[r] p)) := by
      calc ∑ x : ZMod (3 ^ N), |g x| * |(K^[r] p) x - stationarySyracuseMeasureC (c : ℤ) N x|
          ≤ Real.sqrt ((∑ x : ZMod (3 ^ N),
              |g x| * |(K^[r] p) x - stationarySyracuseMeasureC (c : ℤ) N x|) ^ 2) := by
            rw [Real.sqrt_sq (Finset.sum_nonneg fun x _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        _ ≤ Real.sqrt (l2NormSq3 N g * resonanceDiscrepancyL2C c N (K^[r] p)) :=
            Real.sqrt_le_sqrt hcs_gf
        _ = Real.sqrt (l2NormSq3 N g) * Real.sqrt (resonanceDiscrepancyL2C c N (K^[r] p)) :=
            Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
    have hbound : |inner3 N g (fun x => (K^[r] p) x - stationarySyracuseMeasureC (c : ℤ) N x)| ≤
        ρ_N ^ r * Real.sqrt (l2NormSq3 N g) * Real.sqrt (resonanceDiscrepancyL2C c N p) := by
      calc |inner3 N g (fun x => (K^[r] p) x - stationarySyracuseMeasureC (c : ℤ) N x)|
          ≤ Real.sqrt (l2NormSq3 N g) * Real.sqrt (resonanceDiscrepancyL2C c N (K^[r] p)) :=
            hinner_abs.trans hcs_sqrt
        _ ≤ Real.sqrt (l2NormSq3 N g) * (ρ_N ^ r * Real.sqrt (resonanceDiscrepancyL2C c N p)) :=
            mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
        _ = ρ_N ^ r * Real.sqrt (l2NormSq3 N g) * Real.sqrt (resonanceDiscrepancyL2C c N p) := by
            ring
    exact ⟨hpl', hbound⟩
  · have hmul := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).mul_const
      (Real.sqrt (resonanceDiscrepancyL2C c N p))
    simpa [zero_mul] using hmul

/-! ## 4. Non-Vacuity Witnesses (`c = 5` Zig-Zag, `fiveTrapSet`, Rank-1 `K`), & Principal `#265` -/

private def orb5List : List ℕ := [3, 7, 13, 11, 19, 31]

private theorem orb5_inj_cert :
    ((List.range 6).all fun a => (List.range 6).all fun b =>
      decide (a = b ∨ orb5List[a]?.getD 0 ≠ orb5List[b]?.getD 0)) = true := by
  decide

/-- Certified `c = 5` non-monotone distinct-state zig-zag segment `[3, 7, 13, 11, 19, 31, 49]`
(strict drop `11 < 13`, entering the `{19, 31, 49}` trap cycle), exact rank-1 non-vacuity witness
for `carry_regeneration_bilinear_fourier_contractivity_step_odd_c`, `fiveTrapSet` coupling
compatibility, and `c = 3` sharpness (`cantorTupleStateC 3 1 [1] = 0`). -/
theorem nonmonotone_zigzag_five_and_trap_witness :
    let y : ℕ → ℕ := fun r => Nat.iterate (syrOddStepC 5) r 3;
    y 0 = 3 ∧ y 2 = 13 ∧ y 3 = 11 ∧ y 4 = 19 ∧ y 6 = 49 ∧
      y 3 < y 2 ∧ Set.InjOn y (Finset.range 6) ∧
      3 * (∏ r ∈ Finset.range 6, (3 * y r + 5)) <
        3 ^ 6 * 49 * (∏ r ∈ Finset.range 6, y r) ∧
      (49 : ZMod (3 ^ 6)) ∈ strictClimbingCantorSetC 5 6 ∧
      (∑ z ∈ fiveTrapSet.image (fun x : ℕ => (x : ZMod (3 ^ 2))),
        stationarySyracuseMeasureC 5 2 z < 1) ∧
      (∃ K : (ZMod (3 ^ 1) → ℝ) →ₗ[ℝ] (ZMod (3 ^ 1) → ℝ),
        K (stationarySyracuseMeasureC 5 1) = stationarySyracuseMeasureC 5 1 ∧
        ∀ f : ZMod (3 ^ 1) → ℝ, IsMeanZero3 1 f →
          IsMeanZero3 1 (K f) ∧ l2NormSq3 1 (K f) ≤ (0 : ℝ) ^ 2 * l2NormSq3 1 f) ∧
      (cantorTupleStateC 3 1 [1] = 0 ∧ ¬ IsUnit (cantorTupleStateC 3 1 [1])) := by
  intro y
  have hs1 : syrOddStepC 5 3 = 7 := syrOddStepC_eq_of_div (k := 1) (by decide) (by decide) (by decide)
  have hs2 : syrOddStepC 5 7 = 13 := syrOddStepC_eq_of_div (k := 1) (by decide) (by decide) (by decide)
  have hs3 : syrOddStepC 5 13 = 11 := syrOddStepC_eq_of_div (k := 2) (by decide) (by decide) (by decide)
  have hs4 : syrOddStepC 5 11 = 19 := syrOddStepC_eq_of_div (k := 1) (by decide) (by decide) (by decide)
  have hs5 : syrOddStepC 5 19 = 31 := syrOddStepC_five_trap_cycles_inv.2.2.1.1
  have hs6 : syrOddStepC 5 31 = 49 := syrOddStepC_five_trap_cycles_inv.2.2.1.2.1
  have h0 : y 0 = 3 := rfl
  have h1 : y 1 = 7 := hs1
  have h2 : y 2 = 13 := by change syrOddStepC 5 (y 1) = 13; rw [h1, hs2]
  have h3 : y 3 = 11 := by change syrOddStepC 5 (y 2) = 11; rw [h2, hs3]
  have h4 : y 4 = 19 := by change syrOddStepC 5 (y 3) = 19; rw [h3, hs4]
  have h5 : y 5 = 31 := by change syrOddStepC 5 (y 4) = 31; rw [h4, hs5]
  have h6 : y 6 = 49 := by change syrOddStepC 5 (y 5) = 49; rw [h5, hs6]
  have heq : ∀ r ∈ Finset.range 6, y r = orb5List[r]?.getD 0 := fun r hr => by
    rw [Finset.mem_range] at hr
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  have hinj : Set.InjOn y (Finset.range 6) := fun a ha b hb hab => by
    rw [Finset.coe_range, Set.mem_Iio] at ha hb
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp orb5_inj_cert a (List.mem_range.mpr ha))
      b (List.mem_range.mpr hb)
    simp only [decide_eq_true_eq] at hchk
    rcases hchk with rfl | hne
    · rfl
    · exfalso; apply hne
      rw [← heq a (Finset.mem_range.mpr ha), ← heq b (Finset.mem_range.mpr hb)]
      exact hab
  have hspread : 3 * (∏ r ∈ Finset.range 6, (3 * y r + 5)) <
      3 ^ 6 * 49 * (∏ r ∈ Finset.range 6, y r) := by
    simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
      h0, h1, h2, h3, h4, h5]
    norm_num
  have hmem := ((cycle_min_to_max_segment_strict_cantor_membership_odd_c (c := 5) (by decide)).2
    6 3 49 (by decide) (by decide) (by decide) h6 hspread).2.2
  let K₀ : (ZMod (3 ^ 1) → ℝ) →ₗ[ℝ] (ZMod (3 ^ 1) → ℝ) :=
    { toFun := fun f z => (∑ x : ZMod (3 ^ 1), f x) * stationarySyracuseMeasureC 5 1 z
      map_add' := fun f g => by funext z; simp only [Pi.add_apply, Finset.sum_add_distrib, add_mul]
      map_smul' := fun α f => by
        funext z
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum, mul_assoc] }
  have hK₀_stat : K₀ (stationarySyracuseMeasureC 5 1) = stationarySyracuseMeasureC 5 1 := by
    funext z
    dsimp [K₀]
    have hs : ∑ x : ZMod (3 ^ 1), stationarySyracuseMeasureC 5 1 x = 1 :=
      (stationarySyracuseMeasureC_prob (c := 5) (by decide) 1).2
    convert one_mul (stationarySyracuseMeasureC 5 1 z) using 2
  have hK₀_gap : ∀ f : ZMod (3 ^ 1) → ℝ, IsMeanZero3 1 f →
      IsMeanZero3 1 (K₀ f) ∧ l2NormSq3 1 (K₀ f) ≤ (0 : ℝ) ^ 2 * l2NormSq3 1 f := fun f hf => by
    have hzero : K₀ f = fun _ => 0 := by
      funext z; dsimp [K₀]
      have hfs : ∑ x : ZMod (3 ^ 1), f x = 0 := hf
      convert zero_mul (stationarySyracuseMeasureC 5 1 z) using 2
    rw [hzero]
    exact ⟨by unfold IsMeanZero3; simp, by unfold l2NormSq3; simp⟩
  exact ⟨h0, h2, h3, h4, h6, by rw [h3, h2]; decide, hinj, hspread, hmem,
    five_trap_coupling_and_bias_witness.2.1, ⟨K₀, hK₀_stat, hK₀_gap⟩, cantor_units_sharpness_c3⟩

/-- **PT `#265` (`odd_c_post_exhaustion_plancherel_and_bilinear_contractivity_core`):**
Unified odd-`c` (`c % 2 = 1`, `c % 3 ≠ 0`) lift of `PostExhaustionPlancherelCore`, combining
exact Plancherel `L²` decomposition of `resonanceDiscrepancyL2C`, active-orbit Fourier lock and
trap-set coupling avoiding any forward-invariant finite trap set `T`, non-monotone distinct-state
zig-zag Cantor membership, bilinear Fourier contractivity, the `c = 5` zig-zag / `fiveTrapSet` /
rank-1 non-vacuity witness, and `collatz_conjecture_closed = false`. -/
theorem odd_c_post_exhaustion_plancherel_and_bilinear_contractivity_core :
    (∀ (c N : ℕ), c % 2 = 1 → c % 3 ≠ 0 → ∀ (p : ZMod (3 ^ N) → ℝ), ∑ x, p x = 1 →
      resonanceDiscrepancyL2C c N p = (1 / (3 : ℝ) ^ N) *
        ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ N))).erase 0,
          ‖fourierCoeff3 N p ξ - fourierCoeff3 N (stationarySyracuseMeasureC (c : ℤ) N) ξ‖ ^ 2) ∧
    (∀ (c t N : ℕ), c % 2 = 1 → c % 3 ≠ 0 → 1 ≤ N → N ≤ t →
      ∀ (T : Finset ℕ), (∀ x ∈ T, syrOddStepC c x ∈ T) →
      ∀ (Ω : Finset ℕ), (∀ x ∈ Ω, 1 ≤ x ∧ x % 2 = 1) →
      ∀ (w : ℕ → ℝ), (∀ x ∈ Ω, 0 ≤ w x) → ∑ x ∈ Ω, w x = 1 →
      (∀ ξ : ZMod (3 ^ N),
        fourierCoeff3 N (detSyrDistC c t N Ω w) ξ =
          ∑ x ∈ Ω, (w x : ℂ) * zmodChar3 N ξ (cantorTupleStateC c N (syrHalvingTupleC c t x))) ∧
      resonanceDiscrepancyL2C c N (detSyrDistC c t N Ω w) ≤
        2 * resonanceDiscrepancyL2C c N (stoppedCoupledDistC c N T Ω w t) +
          2 * l2NormSq3 N (fun y => detSyrDistC c t N Ω w y - stoppedCoupledDistC c N T Ω w t y) ∧
      ((∀ x ∈ Ω, Nat.iterate (syrOddStepC c) t x ∉ T) →
        detSyrDistC c t N Ω w = stoppedCoupledDistC c N T Ω w t) ∧
      (∑ y : ZMod (3 ^ N), |detSyrDistC c t N Ω w y - stoppedCoupledDistC c N T Ω w t y| ≤
        2 * ∑ x ∈ Ω, if Nat.iterate (syrOddStepC c) t x ∈ T then w x else 0)) ∧
    (∀ (c N_star x_min x_max : ℕ), c % 2 = 1 → c % 3 ≠ 0 → 1 ≤ N_star →
      x_min % 2 = 1 → 1 ≤ x_min →
      Nat.iterate (syrOddStepC c) N_star x_min = x_max →
      (∀ r < N_star, x_min ≤ Nat.iterate (syrOddStepC c) r x_min) →
      (3 * x_min + c) ^ N_star * x_min < x_max * (3 * x_min) ^ N_star →
      (x_max : ZMod (3 ^ N_star)) ∈ strictClimbingCantorSetC c N_star) ∧
    (∀ (c N : ℕ) (ρ_N : ℝ), c % 3 ≠ 0 → 0 ≤ ρ_N → ρ_N < 1 →
      ∀ (K : (ZMod (3 ^ N) → ℝ) →ₗ[ℝ] (ZMod (3 ^ N) → ℝ)),
        K (stationarySyracuseMeasureC (c : ℤ) N) = stationarySyracuseMeasureC (c : ℤ) N →
        (∀ f : ZMod (3 ^ N) → ℝ, IsMeanZero3 N f →
          IsMeanZero3 N (K f) ∧ l2NormSq3 N (K f) ≤ ρ_N ^ 2 * l2NormSq3 N f) →
        ∀ (p : ZMod (3 ^ N) → ℝ), ∑ x, p x = 1 →
          (∀ r : ℕ,
            resonanceDiscrepancyL2C c N (K^[r] p) ≤ ρ_N ^ (2 * r) * resonanceDiscrepancyL2C c N p ∧
            (∀ g : ZMod (3 ^ N) → ℝ,
              |inner3 N g (fun x => (K^[r] p) x - stationarySyracuseMeasureC (c : ℤ) N x)| ≤
                ρ_N ^ r * Real.sqrt (l2NormSq3 N g) *
                  Real.sqrt (resonanceDiscrepancyL2C c N p))) ∧
          Filter.Tendsto (fun r : ℕ => ρ_N ^ r * Real.sqrt (resonanceDiscrepancyL2C c N p))
            Filter.atTop (nhds 0)) ∧
    (Nat.iterate (syrOddStepC 5) 3 3 < Nat.iterate (syrOddStepC 5) 2 3 ∧
      (49 : ZMod (3 ^ 6)) ∈ strictClimbingCantorSetC 5 6 ∧
      ∑ z ∈ fiveTrapSet.image (fun x : ℕ => (x : ZMod (3 ^ 2))),
        stationarySyracuseMeasureC 5 2 z < 1) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  refine ⟨fun _ N hc hc3 p hp =>
      (post_exhaustion_active_l2_variance_decomposition_odd_c hc hc3).1 N p hp,
    fun _ t N hc hc3 hN hNt T hT_inv Ω hΩ w hw_nn hw_sum => ?_,
    fun _ N_star x_min x_max hc hc3 hN hodd hx hyN hmin hpow =>
      ((post_exhaustion_active_l2_variance_decomposition_odd_c hc hc3).2.2
        N_star x_min x_max hN hodd hx hyN hmin hpow).2.2,
    fun _ N ρ_N hc3 hρ0 hρ1 K hstat hgap p hp => ?_,
    ?_, ⟨false, rfl⟩⟩
  · rcases (post_exhaustion_active_l2_variance_decomposition_odd_c hc hc3).2.1
      t N hN hNt T hT_inv Ω hΩ w hw_nn hw_sum with ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun ha => (h3 ha).1, h4⟩
  · rcases carry_regeneration_bilinear_fourier_contractivity_step_odd_c
      hc3 N ρ_N hρ0 hρ1 K hstat hgap p hp with ⟨hr, htend⟩
    exact ⟨fun r => ⟨(hr r).2.1, fun g => ((hr r).2.2.2.2.2 g).2⟩, htend⟩
  · rcases nonmonotone_zigzag_five_and_trap_witness with
      ⟨_, _, _, _, _, hdrop, _, _, hmem, hlt, _, _⟩
    exact ⟨hdrop, hmem, hlt⟩

end PostTaoBridge.OddCPostExhaustionPlancherelCore

/- APAF Bioinformatics | OddCPostExhaustionPlancherelCore.lean | Approved | 2026-12-26 -/
