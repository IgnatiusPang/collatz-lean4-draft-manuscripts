/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.HighCarryShortcutOutputFibreMultiplicityCore
import CollatzAnalytic.EffectiveABCCompositeParsevalAndTier3ASynthesisCore

/-!
# One-Block Strip Splitting & Parseval Dispersion Base (`Track 60C`)

Supporting structural helpers for `OneBlockDispersionHoverExpulsionAndGlobal35TubeCore`:

1. **`obd_primitive_cycle_injOn`:** Unconditional forward-step injectivity along primitive cycles.
2. **`zmod_fibre_indicator_parseval_bound`:** Elementary unit-dilation `ZMod (2^M)` Parseval bound
   for `|{ (u, v) ∈ U × W₂ : v - ϕ(u) = s₀ }|`.
3. **`obd_inFixedStrip_of_band` & `obd_deep_dispersion_card_le`:** Prefix/suffix `(K, M)` strip
   splitting of `[5.30 x_min, 35 x_min]` deep hover windows (`M = ⌊0.58 K⌋`) coupled with
   `wordShortcutOut` `L²` dispersion to bound `|I_deep| ≤ C_main * x_min^(47/100)`.
-/

namespace CollatzAnalytic.OneBlockDispersionStripBase

open scoped BigOperators Classical
open Real Complex CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SpitzerBallotCore
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase
open CollatzAnalytic.GrowingPolySpreadWeightLockAndLowValleyCollapseCore
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
open CollatzAnalytic.HighCarryPointConvolutionParsevalAndF3SeparationCore
open CollatzAnalytic.HighCarryShortcutOutputFibreMultiplicityCore

private instance instNeZeroTwoPowOBDB (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. Primitive Cycle Injectivity & `ZMod (2^M)` Parseval Pinch -/

/-- Forward iterate injectivity along any primitive shortcut cycle (`iterShortcut S x_min = x_min`). -/
lemma obd_primitive_cycle_injOn {S x_min : ℕ} (_hS : 1 ≤ S) (hcyc : iterShortcut S x_min = x_min)
    (hprim : ∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) :
    Set.InjOn (fun t => iterShortcut t x_min) (Finset.range S : Set ℕ) := by
  intro t₁ ht1 t₂ ht2 heq
  have h1r := Finset.mem_range.mp (Finset.mem_coe.mp ht1)
  have h2r := Finset.mem_range.mp (Finset.mem_coe.mp ht2)
  have hstep : ∀ a b : ℕ, a < b → b < S → iterShortcut a x_min = iterShortcut b x_min → False :=
    fun a b hab hbS heqab => by
      have hba : iterShortcut (b - a) (iterShortcut a x_min) = iterShortcut a x_min := by
        rw [← iterShortcut_add, show a + (b - a) = b by omega]; exact heqab.symm
      have hSa : iterShortcut (S - a) (iterShortcut a x_min) = x_min := by
        rw [← iterShortcut_add, show a + (S - a) = S by omega, hcyc]
      exact hprim (b - a) (by omega) (by omega) (by calc
        iterShortcut (b - a) x_min = iterShortcut (b - a) (iterShortcut (S - a) (iterShortcut a x_min)) := by rw [hSa]
        _ = iterShortcut (S - a) (iterShortcut (b - a) (iterShortcut a x_min)) := by
            rw [← iterShortcut_add, show (S - a) + (b - a) = (b - a) + (S - a) by omega, iterShortcut_add]
        _ = x_min := by rw [hba, hSa])
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hstep t₁ t₂ hlt h2r heq
  · exact hstep t₂ t₁ hlt h1r heq.symm

private lemma zmod_fibre_conv_eq {K N : ℕ} [NeZero N]
    (U : Finset (Fin K → Bool)) (W₂ : Finset (ZMod N))
    (ϕ : (Fin K → Bool) → ZMod N) (s₀ : ZMod N) :
    ∑ x : ZMod N, ((U.filter (fun u => ϕ u = x)).card : ℝ) *
        (if s₀ - (-1) * x ∈ W₂ then (1 : ℝ) else 0) =
      (((U ×ˢ W₂).filter (fun uw => uw.2 - ϕ uw.1 = s₀)).card : ℝ) := by
  have hfib : (∑ u ∈ U, ∑ y ∈ W₂, if y - ϕ u = s₀ then (1 : ℝ) else 0) =
      ∑ x ∈ (Finset.univ : Finset (ZMod N)), ∑ u ∈ U.filter (fun u => ϕ u = x),
        ∑ y ∈ W₂, if y - ϕ u = s₀ then (1 : ℝ) else 0 := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (s := U) (t := (Finset.univ : Finset (ZMod N)))
      (g := ϕ) (f := fun u => ∑ y ∈ W₂, if y - ϕ u = s₀ then (1 : ℝ) else 0)
      (fun _ _ => Finset.mem_univ _)
  have hsplit : ∑ x : ZMod N, ((U.filter (fun u => ϕ u = x)).card : ℝ) *
      (if s₀ - (-1) * x ∈ W₂ then (1 : ℝ) else 0) =
      ∑ u ∈ U, ∑ y ∈ W₂, if y - ϕ u = s₀ then (1 : ℝ) else 0 := by
    rw [hfib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show s₀ - (-1) * x = s₀ + x by ring]
    by_cases hxW : s₀ + x ∈ W₂
    · simp only [hxW, ↓reduceIte, mul_one]
      symm
      calc ∑ u ∈ U.filter (fun u => ϕ u = x), ∑ y ∈ W₂, (if y - ϕ u = s₀ then (1 : ℝ) else 0)
          = ∑ _u ∈ U.filter (fun u => ϕ u = x), (1 : ℝ) := by
              refine Finset.sum_congr rfl fun u hu => ?_
              have hux : ϕ u = x := (Finset.mem_filter.mp hu).2
              have hinner : (∑ y ∈ W₂, if y - ϕ u = s₀ then (1 : ℝ) else 0) =
                  ∑ y ∈ W₂, if y = s₀ + x then (1 : ℝ) else 0 :=
                Finset.sum_congr rfl fun y _ => by
                  by_cases hy : y = s₀ + x <;> simp [hy, hux, sub_eq_iff_eq_add]
              rw [hinner, Finset.sum_ite_eq']
              simp [hxW]
        _ = ((U.filter (fun u => ϕ u = x)).card : ℝ) := by simp
    · simp only [hxW, ↓reduceIte, mul_zero]
      symm
      refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun y hy => ?_
      have hux : ϕ u = x := (Finset.mem_filter.mp hu).2
      have hne : y - ϕ u ≠ s₀ := fun he => hxW ((by rw [← hux, ← he]; ring : y = s₀ + x) ▸ hy)
      simp [hne]
  have hcard_rhs : (((U ×ˢ W₂).filter (fun uw => uw.2 - ϕ uw.1 = s₀)).card : ℝ) =
      ∑ u ∈ U, ∑ y ∈ W₂, if y - ϕ u = s₀ then (1 : ℝ) else 0 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_product]
    simp
  exact hsplit.trans hcard_rhs.symm

private lemma indicator_zmodFT_err_le (N : ℕ) [NeZero N] (hN1 : 1 ≤ N) (W₂ : Finset (ZMod N)) :
    ((1 / (N : ℝ)) * ∑ ξ ∈ Finset.univ.erase (0 : ZMod N),
      ‖zmodFT N (fun y => if y ∈ W₂ then (1 : ℝ) else 0) ξ‖ ^ 2) ≤ (W₂.card : ℝ) := by
  have hsum_g : ∑ y : ZMod N, (if y ∈ W₂ then (1 : ℝ) else 0) = (W₂.card : ℝ) := by
    simp
  have hsum_g2 : ∑ y : ZMod N, (if y ∈ W₂ then (1 : ℝ) else 0) ^ 2 = (W₂.card : ℝ) := by
    have hsq : ∀ y : ZMod N, (if y ∈ W₂ then (1 : ℝ) else 0) ^ 2 =
        if y ∈ W₂ then (1 : ℝ) else 0 := fun y => by split_ifs <;> norm_num
    simp only [hsq, hsum_g]
  have hparseval := parseval_zmodFT N hN1 (fun y => if y ∈ W₂ then (1 : ℝ) else 0)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hsub : ∑ ξ ∈ Finset.univ.erase (0 : ZMod N),
      ‖zmodFT N (fun y => if y ∈ W₂ then (1 : ℝ) else 0) ξ‖ ^ 2 ≤
      ∑ ξ : ZMod N, ‖zmodFT N (fun y => if y ∈ W₂ then (1 : ℝ) else 0) ξ‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => sq_nonneg _
  have hmul : (1 / (N : ℝ)) * ∑ ξ ∈ Finset.univ.erase (0 : ZMod N),
        ‖zmodFT N (fun y => if y ∈ W₂ then (1 : ℝ) else 0) ξ‖ ^ 2 ≤
      (1 / (N : ℝ)) * ((N : ℝ) * ∑ y : ZMod N, (if y ∈ W₂ then (1 : ℝ) else 0) ^ 2) :=
    mul_le_mul_of_nonneg_left (hsub.trans_eq hparseval) (by positivity)
  rw [show (1 / (N : ℝ)) * ((N : ℝ) * ∑ y : ZMod N, (if y ∈ W₂ then (1 : ℝ) else 0) ^ 2) =
      ∑ y : ZMod N, (if y ∈ W₂ then (1 : ℝ) else 0) ^ 2 by field_simp [hN_pos.ne']] at hmul
  exact hmul.trans_eq hsum_g2

private lemma zmod_fibre_indicator_aux {K N : ℕ} [NeZero N] (hN1 : 1 ≤ N)
    (U : Finset (Fin K → Bool)) (W₂ : Finset (ZMod N))
    (ϕ : (Fin K → Bool) → ZMod N) (s₀ : ZMod N) :
    (((U ×ˢ W₂).filter (fun uw => uw.2 - ϕ uw.1 = s₀)).card : ℝ) ≤
      (U.card : ℝ) * (W₂.card : ℝ) / (N : ℝ) +
        Real.sqrt ((∑ x : ZMod N,
          (((U.filter (fun u => ϕ u = x)).card : ℝ)) ^ 2) * (W₂.card : ℝ)) := by
  have hp := zmod_point_convolution_parseval_pinch N hN1
    (fun x => ((U.filter (fun u => ϕ u = x)).card : ℝ))
    (fun y => if y ∈ W₂ then (1 : ℝ) else 0) s₀ (-1) isUnit_one.neg
  have hsum_eq := zmod_fibre_conv_eq U W₂ ϕ s₀
  have hsum_f : ∑ x : ZMod N, ((U.filter (fun u => ϕ u = x)).card : ℝ) = (U.card : ℝ) := by
    have hcard : U.card = ∑ x : ZMod N, (U.filter (fun u => ϕ u = x)).card :=
      Finset.card_eq_sum_card_fiberwise (f := ϕ) (fun _ _ => Finset.mem_univ _)
    exact_mod_cast hcard.symm
  have hsum_g : ∑ y : ZMod N, (if y ∈ W₂ then (1 : ℝ) else 0) = (W₂.card : ℝ) := by simp
  have herr_le := indicator_zmodFT_err_le N hN1 W₂
  rw [hsum_eq, hsum_f, hsum_g] at hp
  have hbound_sq : ((((U ×ˢ W₂).filter (fun uw => uw.2 - ϕ uw.1 = s₀)).card : ℝ) -
      (U.card : ℝ) * (W₂.card : ℝ) / (N : ℝ)) ^ 2 ≤
      (∑ x : ZMod N, (((U.filter (fun u => ϕ u = x)).card : ℝ)) ^ 2) * (W₂.card : ℝ) :=
    hp.trans (mul_le_mul_of_nonneg_left herr_le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  linarith only [Real.le_sqrt_of_sq_le hbound_sq]

/-- Parseval bound on `{(u, v) ∈ U × W₂ : v - ϕ u = s₀}` over `ZMod (2^M)`. -/
lemma zmod_fibre_indicator_parseval_bound {K M : ℕ} (_hM : 1 ≤ M)
    (U : Finset (Fin K → Bool)) (W₂ : Finset (ZMod (2 ^ M)))
    (ϕ : (Fin K → Bool) → ZMod (2 ^ M)) (s₀ : ZMod (2 ^ M)) :
    (((U ×ˢ W₂).filter (fun uw => uw.2 - ϕ uw.1 = s₀)).card : ℝ) ≤
      (U.card : ℝ) * (W₂.card : ℝ) / (2 : ℝ) ^ M +
        Real.sqrt ((∑ x : ZMod (2 ^ M),
          (((U.filter (fun u => ϕ u = x)).card : ℝ)) ^ 2) * (W₂.card : ℝ)) := by
  simpa using zmod_fibre_indicator_aux (N := 2 ^ M) Nat.one_le_two_pow U W₂ ϕ s₀

/-! ## 2. Prefix/Suffix Strip Containment & Deep-Window `wordShortcutOut` Dispersion Bound -/

private lemma obd_wordAt_eq_getD : ∀ (l : List Bool) (i : ℕ), CollatzLean.wordAt l i = l.getD i false
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ls, i + 1 => obd_wordAt_eq_getD ls i

private lemma obd_wordAt_append_lt : ∀ (u v : List Bool) (i : ℕ), i < u.length →
    CollatzLean.wordAt (u ++ v) i = CollatzLean.wordAt u i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: us, v, i + 1, hi => obd_wordAt_append_lt us v i (Nat.lt_of_succ_lt_succ hi)

private lemma obd_wordAt_append_ge : ∀ (u v : List Bool) (j : ℕ),
    CollatzLean.wordAt (u ++ v) (u.length + j) = CollatzLean.wordAt v j
  | [], _, _ => by simp
  | _ :: us, v, j => by
      rw [List.cons_append, List.length_cons, Nat.add_right_comm]
      exact obd_wordAt_append_ge us v j

private lemma obd_finOnesPrefix_parityVec : ∀ (t k₀ y₀ : ℕ), t ≤ k₀ →
    finOnesPrefix t (fun i : Fin k₀ => (parityVec k₀ y₀).getD i.1 false) = shortcutOnes (parityVec t y₀)
  | 0, _, _, _ => by simp [finOnesPrefix, parityVec, shortcutOnes]
  | _ + 1, 0, _, ht => by omega
  | t + 1, k + 1, y₀, ht => by
      rw [finOnesPrefix_succ_tail]
      have htail : (fun i : Fin k => (parityVec (k + 1) y₀).getD i.succ.1 false) =
          (fun i : Fin k => (parityVec k (shortcutStep y₀)).getD i.1 false) := by
        funext i; simp [parityVec]
      have h0 : (parityVec (k + 1) y₀).getD ((0 : Fin (k + 1)) : ℕ) false = (y₀ % 2 == 1) := by
        simp [parityVec]
      rw [htail, h0, obd_finOnesPrefix_parityVec t k (shortcutStep y₀) (Nat.le_of_succ_le_succ ht)]
      by_cases hy : y₀ % 2 = 1 <;> simp [parityVec, shortcutOnes, hy]

lemma obd_inFixedStrip_of_band {x_min k₀ : ℕ} {B₁ B₂ η : ℝ} (_hx3 : 3 ≤ x_min)
    (hB1 : 1 ≤ B₁) (_hB12 : B₁ ≤ B₂) (hη : 0 < η) (y₀ : ℕ)
    (horb : ∀ j ≤ k₀, B₁ * (x_min : ℝ) ≤ (iterShortcut j y₀ : ℝ) ∧
      (iterShortcut j y₀ : ℝ) ≤ B₂ * (x_min : ℝ))
    (hk_gap : (k₀ : ℝ) / (3 * (x_min : ℝ)) < η) :
    let a_y := -Real.log ((y₀ : ℝ) / (B₁ * (x_min : ℝ))) / Real.log 3;
    -(Real.log (B₂ / B₁) / Real.log 3) ≤ a_y ∧ a_y ≤ 0 ∧
      inFixedStrip (Real.log 2 / Real.log 3) (a_y - η) (Real.log (B₂ / B₁) / Real.log 3 + 2 * η) k₀
        (fun i => (parityVec k₀ y₀).getD i.1 false) := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hx_pos : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast (by omega : 0 < x_min)
  have hB1_pos : 0 < B₁ := by linarith
  have hden_pos : 0 < B₁ * (x_min : ℝ) := mul_pos hB1_pos hx_pos
  have hy0_lo := (horb 0 (Nat.zero_le _)).1
  have hy0_hi := (horb 0 (Nat.zero_le _)).2
  have hy0_pos : (0 : ℝ) < (y₀ : ℝ) := lt_of_lt_of_le hden_pos hy0_lo
  have hratio_ub : (y₀ : ℝ) / (B₁ * (x_min : ℝ)) ≤ B₂ / B₁ := by
    rw [div_le_div_iff₀ hden_pos hB1_pos]
    calc (y₀ : ℝ) * B₁ ≤ (B₂ * (x_min : ℝ)) * B₁ := mul_le_mul_of_nonneg_right hy0_hi hB1_pos.le
      _ = B₂ * (B₁ * (x_min : ℝ)) := by ring
  refine ⟨by rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (by positivity) hratio_ub)) hl3.le,
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.log_nonneg ((one_le_div hden_pos).mpr hy0_lo))) hl3.le, fun t ht => ?_⟩
  rw [obd_finOnesPrefix_parityVec t k₀ y₀ ht]
  have horb_nat : ∀ j < t, x_min ≤ iterShortcut j y₀ := fun j hj => by
    exact_mod_cast le_trans (le_mul_of_one_le_left hx_pos.le hB1) (horb j (hj.le.trans ht)).1
  have hprod_raw := pow_two_iterShortcut_le_prod x_min (by omega) t y₀ horb_nat
  have hA_le_t : (shortcutOnes (parityVec t y₀) : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast (by simpa [parityVec_length] using shortcutOnes_le_length (parityVec t y₀) :
      shortcutOnes (parityVec t y₀) ≤ t)
  have hexp_pow : (1 + 1 / (3 * (x_min : ℝ))) ^ shortcutOnes (parityVec t y₀) ≤
      Real.exp ((t : ℝ) / (3 * (x_min : ℝ))) := calc
    (1 + 1 / (3 * (x_min : ℝ))) ^ shortcutOnes (parityVec t y₀)
        ≤ (Real.exp (1 / (3 * (x_min : ℝ)))) ^ shortcutOnes (parityVec t y₀) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (3 * (x_min : ℝ)))]) _
    _ = Real.exp ((shortcutOnes (parityVec t y₀) : ℝ) / (3 * (x_min : ℝ))) := by rw [← Real.exp_nat_mul, mul_one_div]
    _ ≤ Real.exp ((t : ℝ) / (3 * (x_min : ℝ))) := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hA_le_t (by positivity))
  have hdioph := parityVec_shortcut_diophantine t y₀
  have hdioph_lo : (3 : ℝ) ^ shortcutOnes (parityVec t y₀) * (y₀ : ℝ) ≤ (2 : ℝ) ^ t * (iterShortcut t y₀ : ℝ) := by
    exact_mod_cast (by linarith [hdioph] : 3 ^ shortcutOnes (parityVec t y₀) * y₀ ≤ 2 ^ t * iterShortcut t y₀)
  have hlower_3 : (3 : ℝ) ^ shortcutOnes (parityVec t y₀) * ((y₀ : ℝ) / (B₁ * (x_min : ℝ))) ≤ (2 : ℝ) ^ t * (B₂ / B₁) := by
    have hm1 := hdioph_lo.trans (mul_le_mul_of_nonneg_left (horb t ht).2 (by positivity))
    calc (3 : ℝ) ^ shortcutOnes (parityVec t y₀) * ((y₀ : ℝ) / (B₁ * (x_min : ℝ)))
        = ((3 : ℝ) ^ shortcutOnes (parityVec t y₀) * (y₀ : ℝ)) / (B₁ * (x_min : ℝ)) := by ring
      _ ≤ ((2 : ℝ) ^ t * (B₂ * (x_min : ℝ))) / (B₁ * (x_min : ℝ)) := div_le_div_of_nonneg_right hm1 hden_pos.le
      _ = (2 : ℝ) ^ t * (B₂ / B₁) := by field_simp [hB1_pos.ne', hx_pos.ne']
  have hupper_2 : (2 : ℝ) ^ t * (B₁ * (x_min : ℝ)) ≤ (3 : ℝ) ^ shortcutOnes (parityVec t y₀) * Real.exp η * (y₀ : ℝ) := by
    have hexp_le : Real.exp ((t : ℝ) / (3 * (x_min : ℝ))) ≤ Real.exp η :=
      Real.exp_le_exp.mpr ((div_le_div_of_nonneg_right (by exact_mod_cast ht) (by positivity)).trans hk_gap.le)
    calc (2 : ℝ) ^ t * (B₁ * (x_min : ℝ)) ≤ (2 : ℝ) ^ t * (iterShortcut t y₀ : ℝ) :=
          mul_le_mul_of_nonneg_left (horb t ht).1 (by positivity)
      _ ≤ (3 : ℝ) ^ shortcutOnes (parityVec t y₀) * Real.exp ((t : ℝ) / (3 * (x_min : ℝ))) * (y₀ : ℝ) :=
          hprod_raw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_pow (by positivity)) hy0_pos.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hy0_pos.le
  have hl_hi := Real.log_le_log (by positivity) hlower_3
  rw [Real.log_mul (by positivity) (div_pos hy0_pos hden_pos).ne', Real.log_mul (by positivity) (div_pos (by linarith) hB1_pos).ne',
    Real.log_pow, Real.log_pow] at hl_hi
  have hl_lo := Real.log_le_log (by positivity) hupper_2
  rw [Real.log_mul (by positivity) hden_pos.ne', Real.log_pow, Real.log_mul (by positivity) hy0_pos.ne',
    Real.log_mul (by positivity) (Real.exp_pos η).ne', Real.log_pow, Real.log_exp] at hl_lo
  have hlog3_gt1 : (1 : ℝ) ≤ Real.log 3 := by
    simpa using Real.log_le_log (Real.exp_pos 1) (le_trans Real.exp_one_lt_d9.le (by norm_num))
  have hl_div : Real.log ((y₀ : ℝ) / (B₁ * (x_min : ℝ))) = Real.log (y₀ : ℝ) - Real.log (B₁ * (x_min : ℝ)) :=
    Real.log_div hy0_pos.ne' hden_pos.ne'
  constructor
  · have hdiv := (div_le_iff₀ hl3).mpr (by nlinarith [mul_le_mul_of_nonneg_left hlog3_gt1 hη.le] :
      (t : ℝ) * Real.log 2 - Real.log ((y₀ : ℝ) / (B₁ * (x_min : ℝ))) - η * Real.log 3 ≤
        (shortcutOnes (parityVec t y₀) : ℝ) * Real.log 3)
    have hid : ((t : ℝ) * Real.log 2 - Real.log ((y₀ : ℝ) / (B₁ * (x_min : ℝ))) - η * Real.log 3) / Real.log 3 =
        -Real.log ((y₀ : ℝ) / (B₁ * (x_min : ℝ))) / Real.log 3 - η + (t : ℝ) * (Real.log 2 / Real.log 3) := by
      field_simp [hl3.ne']; ring
    linarith
  · have hdiv := (le_div_iff₀ hl3).mpr (by linarith :
      (shortcutOnes (parityVec t y₀) : ℝ) * Real.log 3 ≤
        (t : ℝ) * Real.log 2 + Real.log (B₂ / B₁) - Real.log ((y₀ : ℝ) / (B₁ * (x_min : ℝ))))
    have hid : ((t : ℝ) * Real.log 2 + Real.log (B₂ / B₁) - Real.log ((y₀ : ℝ) / (B₁ * (x_min : ℝ)))) / Real.log 3 =
        (-Real.log ((y₀ : ℝ) / (B₁ * (x_min : ℝ))) / Real.log 3 - η) +
          (Real.log (B₂ / B₁) / Real.log 3 + 2 * η) + (t : ℝ) * (Real.log 2 / Real.log 3) - η := by
      field_simp [hl3.ne']; ring
    linarith

private lemma obd_log_le_pow_one_hundredth (y : ℝ) (hy : 1 ≤ y) :
    Real.log y ≤ 100 * y ^ (1 / 100 : ℝ) := by
  have hy_pos : 0 < y := by linarith
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos (1 / 100 : ℝ))
  rw [Real.log_rpow hy_pos] at h1
  linarith

private lemma obd_strip_row_card_le (a_base W_strip : ℝ) (hW_nn : 0 ≤ W_strip)
    (hfit : ((24 + 41 : ℕ) : ℝ) * W_strip +
      (64 : ℝ) * |((24 + 41 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < (113 + 1 : ℝ))
    (L : ℕ) :
    ((Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip L)).card : ℝ) ≤
      (2 : ℝ) ^ 64 * (2 : ℝ) ^ ((10000 / 17217 : ℝ) * (L : ℝ)) := by
  let F : ℕ := 154793410560
  have hF_cert : (iterTubeTree 113 24 41 64 (initTubeTree 113)).foldMax ≤ F :=
    le_of_eq tube_65_41_w113_r64_cert.1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htube := (fixedStrip_tube_card_bound (W := 113) (up := 24) (dn := 41) (r := 64)
    (by decide) (by decide) a_base W_strip hW_nn hfit (k := L)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF_cert _))
  have hR : ((Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip L)).card : ℝ) ≤
      (2 : ℝ) ^ 64 * (F : ℝ) ^ (L / 64) := by exact_mod_cast htube
  have hF_pow : (F : ℝ) ^ (1 / 64 : ℝ) ≤ (2 : ℝ) ^ (10000 / 17217 : ℝ) := by
    have hlog := (tube_65_41_w113_entropy_rate_bound.1.trans tube_65_41_w113_entropy_rate_bound.2).le
    have hlF : (1 / 64 : ℝ) * Real.log (F : ℝ) ≤ (10000 / 17217 : ℝ) * Real.log 2 := by
      dsimp [F] at hlog ⊢; rw [div_le_iff₀ (mul_pos (by norm_num) hl2)] at hlog; linarith only [hlog]
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (F : ℝ)), Real.rpow_def_of_pos (by norm_num)]
    exact Real.exp_le_exp.mpr (by linarith only [hlF])
  have hpowL : (F : ℝ) ^ (L / 64) ≤ (2 : ℝ) ^ ((10000 / 17217 : ℝ) * (L : ℝ)) := by
    have hF1 : (1 : ℝ) ≤ (F : ℝ) := by norm_num [F]
    have hdiv : ((L / 64 : ℕ) : ℝ) ≤ (L : ℝ) / 64 :=
      (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast Nat.div_mul_le_self L 64)
    rw [← Real.rpow_natCast (F : ℝ) (L / 64)]
    calc (F : ℝ) ^ ((L / 64 : ℕ) : ℝ)
        ≤ (F : ℝ) ^ ((L : ℝ) / 64) := Real.rpow_le_rpow_of_exponent_le hF1 hdiv
      _ = ((F : ℝ) ^ (1 / 64 : ℝ)) ^ (L : ℝ) := by rw [← Real.rpow_mul (by positivity)]; congr 1; ring
      _ ≤ ((2 : ℝ) ^ (10000 / 17217 : ℝ)) ^ (L : ℝ) := Real.rpow_le_rpow (by positivity) hF_pow (Nat.cast_nonneg L)
      _ = (2 : ℝ) ^ ((10000 / 17217 : ℝ) * (L : ℝ)) := by rw [← Real.rpow_mul (by norm_num)]
  exact hR.trans (mul_le_mul_of_nonneg_left hpowL (by positivity))

/-- Deep `[5.30 x_min, 35 x_min]` dispersion card bound via `(K, M = ⌊0.58 K⌋)` prefix/suffix Parseval pinch. -/
lemma obd_deep_dispersion_card_le {S x_min K M N_buck : ℕ}
    {ε_s W_0 W_strip η C_disp : ℝ} (hS : 1 ≤ S) (hx3 : 3 ≤ x_min) (hK128 : 128 ≤ K)
    (hM_eq : M = (58 * K) / 100) (hK_log : K = Nat.log 2 (5 * x_min))
    (hcyc : iterShortcut S x_min = x_min) (hprim : ∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min)
    (hεs : 0 < ε_s) (hη : 0 < η) (hW0 : W_0 = Real.log (35 / (53 / 10 : ℝ)) / Real.log 3)
    (hWs : W_strip = W_0 + 2 * η + ε_s) (hW_nn : 0 ≤ W_strip)
    (hfit : ((24 + 41 : ℕ) : ℝ) * W_strip +
      (64 : ℝ) * |((24 + 41 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < (113 + 1 : ℝ))
    (hNb : N_buck = Nat.floor ((W_0 + η) / ε_s) + 1)
    (hk_gap : ((K + M : ℕ) : ℝ) / (3 * (x_min : ℝ)) < η)
    (hCdisp_ge : 1 ≤ C_disp)
    (hL2 : ∀ (a_base : ℝ) (L₁ L₂ A : ℕ), 1 ≤ L₁ → 1 ≤ L₂ → A ≤ L₁ →
      let U := (Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip L₁)).filter
        (fun u => onesTotal L₁ (extendWord L₁ u) = A)
      ∑ x : ZMod (2 ^ L₂),
        (((U.filter (fun u => (wordShortcutOut L₁ (extendWord L₁ u) : ZMod (2 ^ L₂)) = x)).card : ℝ)) ^ 2 ≤
        C_disp * ((U.card : ℝ) + (U.card : ℝ) ^ 2 / (2 : ℝ) ^ L₂))
    (I_deep : Finset ℕ) (hI_sub_S : I_deep ⊆ Finset.range S)
    (hI_band : ∀ t ∈ I_deep, ∀ j ≤ K + M,
      (53 / 10 : ℝ) * (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧
        (iterShortcut (t + j) x_min : ℝ) ≤ 35 * (x_min : ℝ)) :
    (I_deep.card : ℝ) ≤
      (N_buck : ℝ) ^ 2 * 13 * 4 * (2 : ℝ) ^ (193 : ℕ) * Real.sqrt C_disp *
        ((100 / Real.log 2 + 1) * (5 : ℝ) ^ (47 / 100 : ℝ)) * (x_min : ℝ) ^ (47 / 100 : ℝ) := by
  have hK1 : 1 ≤ K := by omega
  have hM74 : 74 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have h14M : 14 ≤ 2 ^ M := le_trans (by decide : 14 ≤ 2 ^ 74) (Nat.pow_le_pow_right (by decide) hM74)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK_gap_K : (K : ℝ) / (3 * (x_min : ℝ)) < η :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : K ≤ K + M)) (by positivity)) hk_gap
  have hK_gap_M : (M : ℝ) / (3 * (x_min : ℝ)) < η :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : M ≤ K + M)) (by positivity)) hk_gap
  let rowU : ℕ → Finset (Fin K → Bool) := fun j =>
    Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) (-((j : ℝ) + 1) * ε_s) W_strip K)
  let rowV : ℕ → Finset (Fin M → Bool) := fun j =>
    Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) (-((j : ℝ) + 1) * ε_s) W_strip M)
  let piece : ℕ × ℕ × ℕ × ℕ → Finset ℕ := fun p =>
    let j₁ := p.1; let j₂ := p.2.1; let A := p.2.2.1; let r₀ := p.2.2.2
    I_deep.filter (fun t =>
      let y₀ := iterShortcut t x_min
      let u₁ : Fin K → Bool := fun i => (parityVec K y₀).getD i.1 false
      let u₂ : Fin M → Bool := fun j => (parityVec M (iterShortcut K y₀)).getD j.1 false
      u₁ ∈ rowU j₁ ∧ u₂ ∈ rowV j₂ ∧ onesTotal K (extendWord K u₁) = A ∧
        wordLift M (extendWord M u₂) - (wordShortcutOut K (extendWord K u₁) : ZMod (2 ^ M)) =
          (3 : ZMod (2 ^ M)) ^ A * (r₀ : ZMod (2 ^ M)))
  let idxSet : Finset (ℕ × ℕ × ℕ × ℕ) :=
    Finset.range N_buck ×ˢ Finset.range N_buck ×ˢ Finset.Iic K ×ˢ Finset.Ico 1 14
  have hcov : I_deep ⊆ idxSet.biUnion piece := by
    intro t ht
    set y₀ := iterShortcut t x_min
    let w_t := CollatzLean.wordAt (parityVec (K + M) y₀)
    have ht_band0 := hI_band t ht 0 (Nat.zero_le _); rw [add_zero] at ht_band0
    have hy_lo2K : 2 ^ K ≤ y₀ := by
      have h1 : (2 : ℝ) ^ K ≤ 5 * (x_min : ℝ) := by
        rw [hK_log]; exact_mod_cast Nat.pow_log_le_self 2 (by omega : 5 * x_min ≠ 0)
      have hy5 : (5 : ℝ) * (x_min : ℝ) ≤ (y₀ : ℝ) := by linarith only [ht_band0.1, (Nat.cast_nonneg x_min : (0 : ℝ) ≤ x_min)]
      exact_mod_cast h1.trans hy5
    have hy_hi14 : y₀ < 14 * 2 ^ K := by
      have h5x_lt : (5 * x_min : ℕ) < 2 ^ (K + 1) := by
        rw [hK_log]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) (5 * x_min)
      have h7 : (35 * (x_min : ℝ)) < 14 * (2 : ℝ) ^ K := by
        have hR : (5 : ℝ) * (x_min : ℝ) < (2 : ℝ) ^ (K + 1) := by exact_mod_cast h5x_lt
        rw [pow_succ] at hR; linarith only [hR]
      exact_mod_cast lt_of_le_of_lt ht_band0.2 h7
    have hy_ltKM : y₀ < 2 ^ (K + M) := by
      have h14_le : 14 * 2 ^ K ≤ 2 ^ M * 2 ^ K := Nat.mul_le_mul_right (2 ^ K) h14M
      rw [pow_add, mul_comm (2 ^ K) (2 ^ M)]; omega
    have hw_val : (wordLift (K + M) w_t).val = y₀ := by
      rw [(iterShortcut_eq_quot_add_wordShortcutOut (K + M) y₀).1, Nat.mod_eq_of_lt hy_ltKM]
    have hconv := (high_carry_point_convolution_eq_shortcut_output_diff K M 14 hK1 hM1 h14M w_t).mp
      ⟨by rwa [hw_val], by rwa [hw_val]⟩
    rcases hconv with ⟨r₀, hr0_mem, hr0_eq⟩
    have horbK : ∀ j ≤ K, (53 / 10 : ℝ) * (x_min : ℝ) ≤ (iterShortcut j y₀ : ℝ) ∧
        (iterShortcut j y₀ : ℝ) ≤ 35 * (x_min : ℝ) := fun j hj => by
      rw [← iterShortcut_add]; exact hI_band t ht j (hj.trans (by omega))
    have horbM : ∀ j ≤ M, (53 / 10 : ℝ) * (x_min : ℝ) ≤ (iterShortcut j (iterShortcut K y₀) : ℝ) ∧
        (iterShortcut j (iterShortcut K y₀) : ℝ) ≤ 35 * (x_min : ℝ) := fun j hj => by
      rw [← iterShortcut_add, ← iterShortcut_add]; simpa [add_assoc] using hI_band t ht (K + j) (by omega)
    have hs1 := obd_inFixedStrip_of_band hx3 (by norm_num) (by norm_num) hη y₀ horbK hK_gap_K
    have hs2 := obd_inFixedStrip_of_band hx3 (by norm_num) (by norm_num) hη (iterShortcut K y₀) horbM hK_gap_M
    let a1 := -Real.log ((y₀ : ℝ) / ((53 / 10 : ℝ) * (x_min : ℝ))) / Real.log 3
    let a2 := -Real.log (((iterShortcut K y₀ : ℝ)) / ((53 / 10 : ℝ) * (x_min : ℝ))) / Real.log 3
    let j₁ := Nat.floor (-(a1 - η) / ε_s)
    let j₂ := Nat.floor (-(a2 - η) / ε_s)
    have hj1_lt : j₁ < N_buck := by
      have h1 := Nat.floor_mono (div_le_div_of_nonneg_right
        (by rw [hW0]; linarith [hs1.1] : -(a1 - η) ≤ W_0 + η) hεs.le); omega
    have hj2_lt : j₂ < N_buck := by
      have h2 := Nat.floor_mono (div_le_div_of_nonneg_right
        (by rw [hW0]; linarith [hs2.1] : -(a2 - η) ≤ W_0 + η) hεs.le); omega
    let u₁ : Fin K → Bool := fun i => (parityVec K y₀).getD i.1 false
    let u₂ : Fin M → Bool := fun j => (parityVec M (iterShortcut K y₀)).getD j.1 false
    have hu1_in : u₁ ∈ rowU j₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s hs => by
      have hlo : (j₁ : ℝ) * ε_s ≤ -(a1 - η) :=
        (le_div_iff₀ hεs).mp (Nat.floor_le (div_nonneg (by linarith [hs1.2.1]) hεs.le))
      have hhi : -(a1 - η) < ((j₁ : ℝ) + 1) * ε_s := (div_lt_iff₀ hεs).mp (Nat.lt_floor_add_one _)
      have hsub := hs1.2.2 s hs
      have h1' : -(↑j₁ + 1) * ε_s < a1 - η := by rw [neg_mul]; linarith
      have h2' : a1 - η ≤ -(↑j₁ + 1) * ε_s + ε_s := by
        rw [show -(↑j₁ + 1 : ℝ) * ε_s + ε_s = -(↑j₁ * ε_s) by ring]; linarith
      exact ⟨by linarith [hsub.1, h1'], by rw [hWs, hW0]; linarith [hsub.2, h2']⟩⟩
    have hu2_in : u₂ ∈ rowV j₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s hs => by
      have hlo : (j₂ : ℝ) * ε_s ≤ -(a2 - η) :=
        (le_div_iff₀ hεs).mp (Nat.floor_le (div_nonneg (by linarith [hs2.2.1]) hεs.le))
      have hhi : -(a2 - η) < ((j₂ : ℝ) + 1) * ε_s := (div_lt_iff₀ hεs).mp (Nat.lt_floor_add_one _)
      have hsub := hs2.2.2 s hs
      have h1' : -(↑j₂ + 1) * ε_s < a2 - η := by rw [neg_mul]; linarith
      have h2' : a2 - η ≤ -(↑j₂ + 1) * ε_s + ε_s := by
        rw [show -(↑j₂ + 1 : ℝ) * ε_s + ε_s = -(↑j₂ * ε_s) by ring]; linarith
      exact ⟨by linarith [hsub.1, h1'], by rw [hWs, hW0]; linarith [hsub.2, h2']⟩⟩
    have hpre_congr : ∀ i : ℕ, i < K → w_t i = extendWord K u₁ i := fun i hi => by
      dsimp [w_t, u₁]
      rw [parityVec_add K M y₀, obd_wordAt_append_lt _ _ i (by rw [parityVec_length]; exact hi),
        obd_wordAt_eq_getD]
      simp [extendWord, hi]
    have hsuf_congr : ∀ j : ℕ, j < M → shiftWord K w_t j = extendWord M u₂ j := fun j hj => by
      dsimp [shiftWord, w_t, u₂]
      rw [parityVec_add K M y₀]
      conv_lhs => arg 2; rw [← parityVec_length K y₀]
      rw [obd_wordAt_append_ge, obd_wordAt_eq_getD]
      simp [extendWord, hj]
    have hA_eq : onesTotal K w_t = onesTotal K (extendWord K u₁) := onesTotal_congr hpre_congr
    have hC_eq : wordC K w_t = wordC K (extendWord K u₁) := wordC_congr hpre_congr
    have hwL_K : wordLift K w_t = wordLift K (extendWord K u₁) := by simp only [wordLift, hA_eq, hC_eq]
    have hwo_eq : wordShortcutOut K w_t = wordShortcutOut K (extendWord K u₁) := by
      simp only [wordShortcutOut, hA_eq, hC_eq, hwL_K]
    have hA_suf : onesTotal M (shiftWord K w_t) = onesTotal M (extendWord M u₂) := onesTotal_congr hsuf_congr
    have hC_suf : wordC M (shiftWord K w_t) = wordC M (extendWord M u₂) := wordC_congr hsuf_congr
    have hwL_M : wordLift M (shiftWord K w_t) = wordLift M (extendWord M u₂) := by
      simp only [wordLift, hA_suf, hC_suf]
    rw [hA_eq, hwo_eq, hwL_M] at hr0_eq
    have hA_le : onesTotal K (extendWord K u₁) ≤ K :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range K)
    refine Finset.mem_biUnion.mpr ⟨(j₁, j₂, onesTotal K (extendWord K u₁), r₀),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj1_lt,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj2_lt,
          Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr hA_le, hr0_mem⟩⟩⟩,
      Finset.mem_filter.mpr ⟨ht, hu1_in, hu2_in, rfl, hr0_eq⟩⟩
  have hinj_base := (obd_primitive_cycle_injOn hS hcyc hprim).mono (Finset.coe_subset.mpr hI_sub_S)
  let h_cert : ℝ := (10000 / 17217 : ℝ)
  have hpiece_bd : ∀ p ∈ idxSet, ((piece p).card : ℝ) ≤
      4 * (2 : ℝ) ^ (193 : ℕ) * Real.sqrt C_disp * (5 : ℝ) ^ (46 / 100 : ℝ) * (x_min : ℝ) ^ (46 / 100 : ℝ) := by
    intro p hp
    rcases p with ⟨j₁, j₂, A, r₀⟩
    have hA_le_K : A ≤ K := Finset.mem_Iic.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).2).2).1
    let U₁ := (rowU j₁).filter (fun u => onesTotal K (extendWord K u) = A)
    let V₂ := rowV j₂
    let W₂ := V₂.image (fun u₂ => wordLift M (extendWord M u₂))
    let ϕ : (Fin K → Bool) → ZMod (2 ^ M) := fun u₁ => (wordShortcutOut K (extendWord K u₁) : ZMod (2 ^ M))
    let s₀ : ZMod (2 ^ M) := (3 : ZMod (2 ^ M)) ^ A * (r₀ : ZMod (2 ^ M))
    have hinj_uv : Set.InjOn (fun t =>
        ((fun i : Fin K => (parityVec K (iterShortcut t x_min)).getD i.1 false),
         wordLift M (extendWord M (fun j : Fin M => (parityVec M (iterShortcut K (iterShortcut t x_min))).getD j.1 false))))
        (piece (j₁, j₂, A, r₀) : Set ℕ) := fun t₁ ht1 t₂ ht2 heq => by
      have hu1_eq := congrArg Prod.fst heq
      have hu2_eq := wordLift_inj M (congrArg Prod.snd heq)
      have hm1 := Finset.mem_filter.mp (Finset.mem_coe.mp ht1)
      have hm2 := Finset.mem_filter.mp (Finset.mem_coe.mp ht2)
      have hKM_par : parityVec (K + M) (iterShortcut t₁ x_min) = parityVec (K + M) (iterShortcut t₂ x_min) := by
        rw [parityVec_add, parityVec_add]
        have hp1 : parityVec K (iterShortcut t₁ x_min) = parityVec K (iterShortcut t₂ x_min) := by
          refine List.ext_getElem (by simp [parityVec_length]) fun i hi1 hi2 => ?_
          have hi : i < K := by simpa [parityVec_length] using hi1
          have hg1 : (parityVec K (iterShortcut t₁ x_min)).getD i false = (parityVec K (iterShortcut t₁ x_min))[i] := by
            simp [List.getElem?_eq_getElem hi1]
          have hg2 : (parityVec K (iterShortcut t₂ x_min)).getD i false = (parityVec K (iterShortcut t₂ x_min))[i] := by
            simp [List.getElem?_eq_getElem hi2]
          have hpt := congrFun hu1_eq ⟨i, hi⟩
          rwa [← hg1, ← hg2]
        have hp2 : parityVec M (iterShortcut K (iterShortcut t₁ x_min)) =
            parityVec M (iterShortcut K (iterShortcut t₂ x_min)) := by
          refine List.ext_getElem (by simp [parityVec_length]) fun j hj1 hj2 => ?_
          have hj : j < M := by simpa [parityVec_length] using hj1
          have hg1 : (parityVec M (iterShortcut K (iterShortcut t₁ x_min))).getD j false =
              (parityVec M (iterShortcut K (iterShortcut t₁ x_min)))[j] := by simp [List.getElem?_eq_getElem hj1]
          have hg2 : (parityVec M (iterShortcut K (iterShortcut t₂ x_min))).getD j false =
              (parityVec M (iterShortcut K (iterShortcut t₂ x_min)))[j] := by simp [List.getElem?_eq_getElem hj2]
          have hpt := congrFun hu2_eq ⟨j, hj⟩
          rwa [← hg1, ← hg2]
        rw [hp1, hp2]
      have hxt1_bd := hI_band t₁ hm1.1 0 (Nat.zero_le _); rw [add_zero] at hxt1_bd
      have hxt2_bd := hI_band t₂ hm2.1 0 (Nat.zero_le _); rw [add_zero] at hxt2_bd
      have hlt_pow : ∀ u : ℕ, (u : ℝ) ≤ 35 * (x_min : ℝ) → u < 2 ^ (K + M) := fun u hu => by
        have h5x_lt : (5 * x_min : ℕ) < 2 ^ (K + 1) := by
          rw [hK_log]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) (5 * x_min)
        have h14 : (u : ℝ) < 14 * (2 : ℝ) ^ K := by
          have hR : (5 : ℝ) * (x_min : ℝ) < (2 : ℝ) ^ (K + 1) := by exact_mod_cast h5x_lt
          rw [pow_succ] at hR; linarith only [hu, hR]
        have h14N : u < 14 * 2 ^ K := by exact_mod_cast h14
        have h14M' : 14 * 2 ^ K ≤ 2 ^ M * 2 ^ K := Nat.mul_le_mul_right _ h14M
        rw [pow_add, mul_comm (2 ^ K) (2 ^ M)]; omega
      have hval1 := (iterShortcut_eq_quot_add_wordShortcutOut (K + M) (iterShortcut t₁ x_min)).1
      have hval2 := (iterShortcut_eq_quot_add_wordShortcutOut (K + M) (iterShortcut t₂ x_min)).1
      rw [hKM_par] at hval1
      have hy_eq : iterShortcut t₁ x_min = iterShortcut t₂ x_min := by
        rw [Nat.mod_eq_of_lt (hlt_pow _ hxt1_bd.2)] at hval1
        rw [Nat.mod_eq_of_lt (hlt_pow _ hxt2_bd.2)] at hval2
        omega
      exact hinj_base (Finset.mem_coe.mpr hm1.1) (Finset.mem_coe.mpr hm2.1) hy_eq
    have hmaps_uv : Set.MapsTo (fun t =>
        ((fun i : Fin K => (parityVec K (iterShortcut t x_min)).getD i.1 false),
         wordLift M (extendWord M (fun j : Fin M => (parityVec M (iterShortcut K (iterShortcut t x_min))).getD j.1 false))))
        (piece (j₁, j₂, A, r₀) : Set ℕ)
        (((U₁ ×ˢ W₂).filter (fun uw => uw.2 - ϕ uw.1 = s₀) : Finset _) : Set _) := fun t ht => by
      have hm := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hm.2.1, hm.2.2.2.1⟩, Finset.mem_image.mpr ⟨_, hm.2.2.1, rfl⟩⟩, hm.2.2.2.2⟩)
    have hcard_le : ((piece (j₁, j₂, A, r₀)).card : ℝ) ≤
        (((U₁ ×ˢ W₂).filter (fun uw => uw.2 - ϕ uw.1 = s₀)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card_of_injOn _ hmaps_uv hinj_uv
    have hpars := zmod_fibre_indicator_parseval_bound hM1 U₁ W₂ ϕ s₀
    have hL2_u := hL2 (-((j₁ : ℝ) + 1) * ε_s) K M A hK1 hM1 hA_le_K
    dsimp only at hL2_u
    have hU_card : (U₁.card : ℝ) ≤ (2 : ℝ) ^ 64 * (2 : ℝ) ^ (h_cert * (K : ℝ)) :=
      (by exact_mod_cast Finset.card_filter_le _ _ : (U₁.card : ℝ) ≤ (rowU j₁).card).trans
        (obd_strip_row_card_le (-((j₁ : ℝ) + 1) * ε_s) W_strip hW_nn hfit K)
    have hW_card : (W₂.card : ℝ) ≤ (2 : ℝ) ^ 64 * (2 : ℝ) ^ (h_cert * (M : ℝ)) :=
      (by exact_mod_cast (Finset.card_image_le : W₂.card ≤ V₂.card) : (W₂.card : ℝ) ≤ V₂.card).trans
        (obd_strip_row_card_le (-((j₂ : ℝ) + 1) * ε_s) W_strip hW_nn hfit M)
    have hM_lo : (58 / 100 : ℝ) * (K : ℝ) - 1 ≤ (M : ℝ) := by
      have h1 : 58 * K < 100 * (M + 1) := by omega
      have h1R : (58 : ℝ) * (K : ℝ) ≤ 100 * ((M : ℝ) + 1) := by exact_mod_cast h1.le
      linarith only [h1R]
    have hM_hi : (M : ℝ) ≤ (58 / 100 : ℝ) * (K : ℝ) := by
      have h1 : 100 * M ≤ 58 * K := by omega
      have h1R : (100 : ℝ) * (M : ℝ) ≤ 58 * (K : ℝ) := by exact_mod_cast h1
      linarith only [h1R]
    have h_two_M_inv : ((2 : ℝ) ^ M)⁻¹ ≤ 2 * (2 : ℝ) ^ (-(58 / 100 : ℝ) * (K : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) M, ← Real.rpow_neg (by norm_num)]
      have hexp : -(M : ℝ) ≤ 1 - (58 / 100 : ℝ) * (K : ℝ) := by linarith only [hM_lo]
      calc (2 : ℝ) ^ (-(M : ℝ)) ≤ (2 : ℝ) ^ (1 - (58 / 100 : ℝ) * (K : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = 2 * (2 : ℝ) ^ (-(58 / 100 : ℝ) * (K : ℝ)) := by
            rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one, neg_mul]
    have h_w2_K : (W₂.card : ℝ) ≤ (2 : ℝ) ^ 64 * (2 : ℝ) ^ (h_cert * (58 / 100 : ℝ) * (K : ℝ)) := by
      have hexp_w : h_cert * (M : ℝ) ≤ h_cert * (58 / 100 : ℝ) * (K : ℝ) := by
        have hc0 : 0 ≤ h_cert := by dsimp [h_cert]; positivity
        calc h_cert * (M : ℝ) ≤ h_cert * ((58 / 100 : ℝ) * (K : ℝ)) := mul_le_mul_of_nonneg_left hM_hi hc0
          _ = h_cert * (58 / 100 : ℝ) * (K : ℝ) := by ring
      exact hW_card.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_w) (by positivity))
    have hrpow_add2 : ∀ c₁ c₂ e₁ e₂ : ℝ,
        (c₁ * (2 : ℝ) ^ e₁) * (c₂ * (2 : ℝ) ^ e₂) = (c₁ * c₂) * (2 : ℝ) ^ (e₁ + e₂) := fun c₁ c₂ e₁ e₂ => by
      rw [Real.rpow_add (by norm_num)]; ring
    have hK_nn : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
    have hpowK_mono : ∀ e₁ e₂ : ℝ, e₁ ≤ e₂ → (2 : ℝ) ^ (e₁ * (K : ℝ)) ≤ (2 : ℝ) ^ (e₂ * (K : ℝ)) :=
      fun e₁ e₂ he => Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right he hK_nn)
    have h_main_t : (U₁.card : ℝ) * (W₂.card : ℝ) / (2 : ℝ) ^ M ≤
        (2 : ℝ) ^ (129 : ℕ) * (2 : ℝ) ^ ((46 / 100 : ℝ) * (K : ℝ)) := by
      rw [div_eq_mul_inv]
      calc (U₁.card : ℝ) * (W₂.card : ℝ) * ((2 : ℝ) ^ M)⁻¹
          ≤ ((2 : ℝ) ^ 64 * (2 : ℝ) ^ (h_cert * (K : ℝ))) *
              ((2 : ℝ) ^ 64 * (2 : ℝ) ^ (h_cert * (58 / 100 : ℝ) * (K : ℝ))) *
              (2 * (2 : ℝ) ^ (-(58 / 100 : ℝ) * (K : ℝ))) :=
            mul_le_mul (mul_le_mul hU_card h_w2_K (by positivity) (by positivity)) h_two_M_inv (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (129 : ℕ) * (2 : ℝ) ^ ((h_cert + h_cert * (58 / 100 : ℝ) - 58 / 100) * (K : ℝ)) := by
            rw [hrpow_add2, hrpow_add2]
            have h129 : (2 : ℝ) ^ 64 * (2 : ℝ) ^ 64 * 2 = (2 : ℝ) ^ (129 : ℕ) := by norm_num
            have hexp : h_cert * (K : ℝ) + h_cert * (58 / 100 : ℝ) * (K : ℝ) + -(58 / 100 : ℝ) * (K : ℝ) =
                (h_cert + h_cert * (58 / 100 : ℝ) - 58 / 100) * (K : ℝ) := by ring
            rw [h129, hexp]
        _ ≤ (2 : ℝ) ^ (129 : ℕ) * (2 : ℝ) ^ ((46 / 100 : ℝ) * (K : ℝ)) :=
            mul_le_mul_of_nonneg_left (hpowK_mono _ _ (by dsimp [h_cert]; norm_num)) (by positivity)
    have h_u1w2 : (U₁.card : ℝ) * (W₂.card : ℝ) ≤
        (2 : ℝ) ^ (128 : ℕ) * (2 : ℝ) ^ ((92 / 100 : ℝ) * (K : ℝ)) := by
      calc (U₁.card : ℝ) * (W₂.card : ℝ)
          ≤ ((2 : ℝ) ^ 64 * (2 : ℝ) ^ (h_cert * (K : ℝ))) *
              ((2 : ℝ) ^ 64 * (2 : ℝ) ^ (h_cert * (58 / 100 : ℝ) * (K : ℝ))) :=
            mul_le_mul hU_card h_w2_K (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (128 : ℕ) * (2 : ℝ) ^ ((h_cert * (1 + 58 / 100 : ℝ)) * (K : ℝ)) := by
            rw [hrpow_add2]
            have h128 : (2 : ℝ) ^ 64 * (2 : ℝ) ^ 64 = (2 : ℝ) ^ (128 : ℕ) := by norm_num
            rw [h128, show h_cert * (K : ℝ) + h_cert * (58 / 100 : ℝ) * (K : ℝ) = h_cert * (1 + 58 / 100 : ℝ) * (K : ℝ) by ring]
        _ ≤ (2 : ℝ) ^ (128 : ℕ) * (2 : ℝ) ^ ((92 / 100 : ℝ) * (K : ℝ)) :=
            mul_le_mul_of_nonneg_left (hpowK_mono _ _ (by dsimp [h_cert]; norm_num)) (by positivity)
    have h_u1_sq_w2 : (U₁.card : ℝ) ^ 2 * (W₂.card : ℝ) / (2 : ℝ) ^ M ≤
        (2 : ℝ) ^ (193 : ℕ) * (2 : ℝ) ^ ((92 / 100 : ℝ) * (K : ℝ)) := by
      have hsq2 : ((2 : ℝ) ^ (h_cert * (K : ℝ))) ^ 2 = (2 : ℝ) ^ ((2 * h_cert) * (K : ℝ)) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (h_cert * (K : ℝ))) 2, ← Real.rpow_mul (by norm_num)]
        push_cast; ring_nf
      have hU_sq : (U₁.card : ℝ) ^ 2 ≤ (2 : ℝ) ^ (128 : ℕ) * (2 : ℝ) ^ ((2 * h_cert) * (K : ℝ)) := by
        have hp2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hU_card 2
        rw [mul_pow, hsq2, show ((2 : ℝ) ^ 64) ^ 2 = (2 : ℝ) ^ (128 : ℕ) by norm_num] at hp2
        exact hp2
      have hUW_prod : (U₁.card : ℝ) ^ 2 * (W₂.card : ℝ) ≤
          (2 : ℝ) ^ (192 : ℕ) * (2 : ℝ) ^ ((2 * h_cert + h_cert * (58 / 100 : ℝ)) * (K : ℝ)) := by
        have hmul := mul_le_mul hU_sq h_w2_K (Nat.cast_nonneg _) (by positivity)
        rw [hrpow_add2] at hmul
        have h192 : (2 : ℝ) ^ (128 : ℕ) * (2 : ℝ) ^ 64 = (2 : ℝ) ^ (192 : ℕ) := by norm_num
        have hexp : 2 * h_cert * (K : ℝ) + h_cert * (58 / 100 : ℝ) * (K : ℝ) =
            (2 * h_cert + h_cert * (58 / 100 : ℝ)) * (K : ℝ) := by ring
        rwa [h192, hexp] at hmul
      have hUW_div : (U₁.card : ℝ) ^ 2 * (W₂.card : ℝ) / (2 : ℝ) ^ M ≤
          (2 : ℝ) ^ (193 : ℕ) * (2 : ℝ) ^ ((2 * h_cert + h_cert * (58 / 100 : ℝ) - 58 / 100) * (K : ℝ)) := by
        rw [div_eq_mul_inv]
        have hmul := mul_le_mul hUW_prod h_two_M_inv (by positivity) (by positivity)
        rw [hrpow_add2] at hmul
        have h193 : (2 : ℝ) ^ (192 : ℕ) * 2 = (2 : ℝ) ^ (193 : ℕ) := by norm_num
        have hexp : (2 * h_cert + h_cert * (58 / 100 : ℝ)) * (K : ℝ) + -(58 / 100 : ℝ) * (K : ℝ) =
            (2 * h_cert + h_cert * (58 / 100 : ℝ) - 58 / 100) * (K : ℝ) := by ring
        rwa [h193, hexp] at hmul
      exact hUW_div.trans (mul_le_mul_of_nonneg_left (hpowK_mono _ _ (by dsimp [h_cert]; norm_num)) (by positivity))
    have h_sqrt_t : Real.sqrt ((∑ x : ZMod (2 ^ M),
          (((U₁.filter (fun u => ϕ u = x)).card : ℝ)) ^ 2) * (W₂.card : ℝ)) ≤
        2 * (2 : ℝ) ^ (193 : ℕ) * Real.sqrt C_disp * (2 : ℝ) ^ ((46 / 100 : ℝ) * (K : ℝ)) := by
      have hrhs1 : (∑ x : ZMod (2 ^ M), (((U₁.filter (fun u => ϕ u = x)).card : ℝ)) ^ 2) * (W₂.card : ℝ) ≤
          C_disp * ((U₁.card : ℝ) * (W₂.card : ℝ) + (U₁.card : ℝ) ^ 2 * (W₂.card : ℝ) / (2 : ℝ) ^ M) := by
        calc _ ≤ (C_disp * ((U₁.card : ℝ) + (U₁.card : ℝ) ^ 2 / (2 : ℝ) ^ M)) * (W₂.card : ℝ) :=
              mul_le_mul_of_nonneg_right hL2_u (Nat.cast_nonneg _)
          _ = _ := by ring
      have hsum_bd : (U₁.card : ℝ) * (W₂.card : ℝ) + (U₁.card : ℝ) ^ 2 * (W₂.card : ℝ) / (2 : ℝ) ^ M ≤
          2 * (2 : ℝ) ^ (193 : ℕ) * (2 : ℝ) ^ ((92 / 100 : ℝ) * (K : ℝ)) := by
        have h128_le : (2 : ℝ) ^ (128 : ℕ) ≤ (2 : ℝ) ^ (193 : ℕ) := by norm_num
        nlinarith only [h_u1w2, h_u1_sq_w2, h128_le, (by positivity : 0 ≤ (2 : ℝ) ^ ((92 / 100 : ℝ) * (K : ℝ)))]
      have hsq_bd : (∑ x : ZMod (2 ^ M), (((U₁.filter (fun u => ϕ u = x)).card : ℝ)) ^ 2) * (W₂.card : ℝ) ≤
          (2 * (2 : ℝ) ^ (193 : ℕ) * Real.sqrt C_disp * (2 : ℝ) ^ ((46 / 100 : ℝ) * (K : ℝ))) ^ 2 := by
        have hr := hrhs1.trans (mul_le_mul_of_nonneg_left hsum_bd (by linarith only [hCdisp_ge]))
        have hid : (2 * (2 : ℝ) ^ (193 : ℕ) * Real.sqrt C_disp * (2 : ℝ) ^ ((46 / 100 : ℝ) * (K : ℝ))) ^ 2 =
            C_disp * (4 * ((2 : ℝ) ^ (193 : ℕ)) ^ 2 * (2 : ℝ) ^ ((92 / 100 : ℝ) * (K : ℝ))) := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith only [hCdisp_ge]),
            ← Real.rpow_natCast (2 ^ ((46 / 100 : ℝ) * (K : ℝ))) 2, ← Real.rpow_mul (by norm_num)]
          rw [show (46 / 100 : ℝ) * (K : ℝ) * (2 : ℕ) = (92 / 100 : ℝ) * (K : ℝ) by push_cast; ring]; ring
        rw [hid]
        refine hr.trans (mul_le_mul_of_nonneg_left ?_ (by linarith only [hCdisp_ge]))
        have h193_le : (2 : ℝ) ^ (193 : ℕ) ≤ 2 * ((2 : ℝ) ^ (193 : ℕ)) ^ 2 := by norm_num
        nlinarith only [h193_le, (by positivity : 0 ≤ (2 : ℝ) ^ ((92 / 100 : ℝ) * (K : ℝ)))]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_bd⟩
    have h2K_ub : (2 : ℝ) ^ ((46 / 100 : ℝ) * (K : ℝ)) ≤ (5 : ℝ) ^ (46 / 100 : ℝ) * (x_min : ℝ) ^ (46 / 100 : ℝ) := by
      have h2k_5x : (2 : ℝ) ^ (K : ℝ) ≤ 5 * (x_min : ℝ) := by
        rw [Real.rpow_natCast, hK_log]; exact_mod_cast Nat.pow_log_le_self 2 (by omega : 5 * x_min ≠ 0)
      calc (2 : ℝ) ^ ((46 / 100 : ℝ) * (K : ℝ))
          = ((2 : ℝ) ^ (K : ℝ)) ^ (46 / 100 : ℝ) := by rw [← Real.rpow_mul (by norm_num), mul_comm]
        _ ≤ (5 * (x_min : ℝ)) ^ (46 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) h2k_5x (by norm_num)
        _ = (5 : ℝ) ^ (46 / 100 : ℝ) * (x_min : ℝ) ^ (46 / 100 : ℝ) := Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
    have h129_le : (2 : ℝ) ^ (129 : ℕ) ≤ 2 * (2 : ℝ) ^ (193 : ℕ) * Real.sqrt C_disp := by
      have h1 : (1 : ℝ) ≤ Real.sqrt C_disp := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hCdisp_ge
      nlinarith only [h1, (by norm_num : (2 : ℝ) ^ (129 : ℕ) ≤ (2 : ℝ) ^ (193 : ℕ))]
    calc ((piece (j₁, j₂, A, r₀)).card : ℝ)
        ≤ (((U₁ ×ˢ W₂).filter (fun uw => uw.2 - ϕ uw.1 = s₀)).card : ℝ) := hcard_le
      _ ≤ (U₁.card : ℝ) * (W₂.card : ℝ) / (2 : ℝ) ^ M +
            Real.sqrt ((∑ x : ZMod (2 ^ M), (((U₁.filter (fun u => ϕ u = x)).card : ℝ)) ^ 2) * (W₂.card : ℝ)) := hpars
      _ ≤ (2 : ℝ) ^ (129 : ℕ) * (2 : ℝ) ^ ((46 / 100 : ℝ) * (K : ℝ)) +
            2 * (2 : ℝ) ^ (193 : ℕ) * Real.sqrt C_disp * (2 : ℝ) ^ ((46 / 100 : ℝ) * (K : ℝ)) :=
            add_le_add h_main_t h_sqrt_t
      _ ≤ 4 * (2 : ℝ) ^ (193 : ℕ) * Real.sqrt C_disp * (2 : ℝ) ^ ((46 / 100 : ℝ) * (K : ℝ)) := by
            have hid : (2 : ℝ) ^ (129 : ℕ) + 2 * (2 : ℝ) ^ (193 : ℕ) * Real.sqrt C_disp ≤
                4 * (2 : ℝ) ^ (193 : ℕ) * Real.sqrt C_disp := by linarith only [h129_le]
            calc _ = ((2 : ℝ) ^ (129 : ℕ) + 2 * (2 : ℝ) ^ (193 : ℕ) * Real.sqrt C_disp) *
                  (2 : ℝ) ^ ((46 / 100 : ℝ) * (K : ℝ)) := by ring
              _ ≤ (4 * (2 : ℝ) ^ (193 : ℕ) * Real.sqrt C_disp) * (2 : ℝ) ^ ((46 / 100 : ℝ) * (K : ℝ)) :=
                  mul_le_mul_of_nonneg_right hid (by positivity)
      _ ≤ 4 * (2 : ℝ) ^ (193 : ℕ) * Real.sqrt C_disp * ((5 : ℝ) ^ (46 / 100 : ℝ) * (x_min : ℝ) ^ (46 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_left h2K_ub (by positivity)
      _ = _ := by ring
  have hsum_all : (I_deep.card : ℝ) ≤ (idxSet.card : ℝ) *
      (4 * (2 : ℝ) ^ (193 : ℕ) * Real.sqrt C_disp * (5 : ℝ) ^ (46 / 100 : ℝ) * (x_min : ℝ) ^ (46 / 100 : ℝ)) := by
    have h1 : I_deep.card ≤ ∑ p ∈ idxSet, (piece p).card := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have h1R : (I_deep.card : ℝ) ≤ ∑ p ∈ idxSet, ((piece p).card : ℝ) := by exact_mod_cast h1
    exact h1R.trans ((Finset.sum_le_sum hpiece_bd).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
  have hidx_card : idxSet.card = N_buck * N_buck * (K + 1) * 13 := by
    dsimp [idxSet]; simp only [Finset.card_product, Finset.card_range, Nat.card_Iic, Nat.card_Ico]; ring
  have hK_x100 : ((K + 1 : ℕ) : ℝ) ≤ (100 / Real.log 2 + 1) * (5 : ℝ) ^ (1 / 100 : ℝ) * (x_min : ℝ) ^ (1 / 100 : ℝ) := by
    have h2k_5x : (2 : ℝ) ^ K ≤ 5 * (x_min : ℝ) := by
      rw [hK_log]; exact_mod_cast Nat.pow_log_le_self 2 (by omega : 5 * x_min ≠ 0)
    have hlogK : (K : ℝ) ≤ Real.log (5 * (x_min : ℝ)) / Real.log 2 := by
      have hl := Real.log_le_log (by positivity) h2k_5x; rw [Real.log_pow] at hl; exact (le_div_iff₀ hl2).mpr hl
    have h5x_ge1 : (1 : ℝ) ≤ 5 * (x_min : ℝ) := by exact_mod_cast (by omega : 1 ≤ 5 * x_min)
    have hlog_pow := obd_log_le_pow_one_hundredth (5 * (x_min : ℝ)) h5x_ge1
    have h5x100 : (1 : ℝ) ≤ (5 * (x_min : ℝ)) ^ (1 / 100 : ℝ) := Real.one_le_rpow h5x_ge1 (by norm_num)
    calc ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
      _ ≤ (100 / Real.log 2) * (5 * (x_min : ℝ)) ^ (1 / 100 : ℝ) + 1 * (5 * (x_min : ℝ)) ^ (1 / 100 : ℝ) := by
          have hdiv : Real.log (5 * (x_min : ℝ)) / Real.log 2 ≤ (100 / Real.log 2) * (5 * (x_min : ℝ)) ^ (1 / 100 : ℝ) := by
            calc Real.log (5 * (x_min : ℝ)) / Real.log 2
                ≤ (100 * (5 * (x_min : ℝ)) ^ (1 / 100 : ℝ)) / Real.log 2 := div_le_div_of_nonneg_right hlog_pow hl2.le
              _ = (100 / Real.log 2) * (5 * (x_min : ℝ)) ^ (1 / 100 : ℝ) := by ring
          linarith only [hlogK, hdiv, h5x100]
      _ = (100 / Real.log 2 + 1) * (5 : ℝ) ^ (1 / 100 : ℝ) * (x_min : ℝ) ^ (1 / 100 : ℝ) := by
          rw [← add_mul, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]; ring
  calc (I_deep.card : ℝ)
      ≤ ((N_buck * N_buck * (K + 1) * 13 : ℕ) : ℝ) *
          (4 * (2 : ℝ) ^ (193 : ℕ) * Real.sqrt C_disp * (5 : ℝ) ^ (46 / 100 : ℝ) * (x_min : ℝ) ^ (46 / 100 : ℝ)) := by
            rw [← hidx_card]; exact hsum_all
    _ = ((N_buck : ℝ) ^ 2 * 13 * 4 * (2 : ℝ) ^ (193 : ℕ) * Real.sqrt C_disp * (5 : ℝ) ^ (46 / 100 : ℝ)) *
          ((K + 1 : ℕ) : ℝ) * (x_min : ℝ) ^ (46 / 100 : ℝ) := by push_cast; ring
    _ ≤ ((N_buck : ℝ) ^ 2 * 13 * 4 * (2 : ℝ) ^ (193 : ℕ) * Real.sqrt C_disp * (5 : ℝ) ^ (46 / 100 : ℝ)) *
          ((100 / Real.log 2 + 1) * (5 : ℝ) ^ (1 / 100 : ℝ) * (x_min : ℝ) ^ (1 / 100 : ℝ)) * (x_min : ℝ) ^ (46 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_x100 (by positivity)) (by positivity)
    _ = (N_buck : ℝ) ^ 2 * 13 * 4 * (2 : ℝ) ^ (193 : ℕ) * Real.sqrt C_disp *
          ((100 / Real.log 2 + 1) * ((5 : ℝ) ^ (46 / 100 : ℝ) * (5 : ℝ) ^ (1 / 100 : ℝ))) *
          ((x_min : ℝ) ^ (1 / 100 : ℝ) * (x_min : ℝ) ^ (46 / 100 : ℝ)) := by ring
    _ = (N_buck : ℝ) ^ 2 * 13 * 4 * (2 : ℝ) ^ (193 : ℕ) * Real.sqrt C_disp *
          ((100 / Real.log 2 + 1) * (5 : ℝ) ^ (47 / 100 : ℝ)) * (x_min : ℝ) ^ (47 / 100 : ℝ) := by
        have hx_pos : 0 < (x_min : ℝ) := by exact_mod_cast (by omega : 0 < x_min)
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 5), ← Real.rpow_add hx_pos]
        rw [show (46 / 100 : ℝ) + 1 / 100 = 47 / 100 by norm_num,
          show (1 / 100 : ℝ) + 46 / 100 = 47 / 100 by norm_num]

end CollatzAnalytic.OneBlockDispersionStripBase

-- APAF Bioinformatics | OneBlockDispersionStripBase.lean | Approved | 2026-12-16
