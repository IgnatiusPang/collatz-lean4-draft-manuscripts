/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import PostTaoBridge.QuantitativeOrliczNaturalDensity

/-!
# Track A Phase 2 (Module 1): Slice `L^{4/3}` Ratio Cancellation & Quartic Negative-Binomial Bound

Proves exact `L^{4/3}` uniform integrability of the conditional slice-to-marginal ratio
`p_s(a, w) / (q_s(a) * π_F(w))` strictly from `AllLevelTwistedFourierDecay` (zero new
hypotheses) via `s^{-1/6} * s^{+1/6} = 1` cancellation, plus reusable weighted Young / Jensen
and stationary-dominance helpers:

1. **`negBin_sqrt_sum_le_quartic`:**
   `∑_{a ∈ canonicalDriftSlice s} √(q_s(a)) ≤ 41 * √(√s)` for all `1 ≤ s`.
2. **`modular_slice_ratio_l43_uniform_bound`:**
   Under `AllLevelTwistedFourierDecay`, `∑_{a ∈ F_s, w} p_s(a, w) * (p_s(a, w) / (q_s(a) * π_F(w)))^(1/3) ≤ C_ratio`.
-/

namespace PostTaoBridge.SliceLpRatioCancellation

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.SyracuseMutualInfoCriteria
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.SubcriticalLpGreenTauberianBridge
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.TwistedMultiscaleL1Decay
open PostTaoBridge.PreExhaustionCosetDriftWeight
open PostTaoBridge.PreExhaustionOrliczShellBridge
open PostTaoBridge.UnifiedSyracuseFrontierBridge
open PostTaoBridge.QuantitativeOrliczNaturalDensity

noncomputable section

/-! ## 1. Elementary Convex, Young, & Negative-Binomial Quartic Helpers -/

theorem sliceLp_rpow_weighted_young {u v α : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hα0 : 0 < α) (hα1 : α < 1) :
    u ^ α * v ^ (1 - α) ≤ α * u + (1 - α) * v := by
  have h1α0 : 0 < 1 - α := sub_pos.mpr hα1
  by_cases hu0 : u = 0
  · subst hu0; rw [Real.zero_rpow hα0.ne', zero_mul]; positivity
  · by_cases hv0 : v = 0
    · subst hv0; rw [Real.zero_rpow h1α0.ne', mul_zero]; positivity
    · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
      have hconv := convexOn_exp.2 (Set.mem_univ (Real.log u)) (Set.mem_univ (Real.log v))
        hα0.le h1α0.le (by ring : α + (1 - α) = 1)
      have hlhs : u ^ α * v ^ (1 - α) = Real.exp (α * Real.log u + (1 - α) * Real.log v) := by
        rw [Real.rpow_def_of_pos hu_pos, Real.rpow_def_of_pos hv_pos, ← Real.exp_add]
        congr 1; ring
      rw [hlhs]
      simpa [smul_eq_mul, Real.exp_log hu_pos, Real.exp_log hv_pos] using hconv

theorem sliceLp_rpow_omega_jensen {ι : Type*} (I : Finset ι)
    (ω f : ι → ℝ) (Ω p : ℝ) (_hΩ : 1 ≤ Ω) (hp : 1 ≤ p)
    (hω_nn : ∀ i ∈ I, 0 ≤ ω i) (hω_sum : ∑ i ∈ I, ω i ≤ Ω)
    (hf_nn : ∀ i ∈ I, 0 ≤ f i) :
    (∑ i ∈ I, ω i * f i) ^ p ≤ Ω ^ (p - 1) * ∑ i ∈ I, ω i * (f i) ^ p := by
  set S : ℝ := ∑ i ∈ I, ω i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg hω_nn
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  by_cases hS0 : S = 0
  · have hω0 : ∀ i ∈ I, ω i = 0 := fun i hi =>
      le_antisymm ((Finset.single_le_sum hω_nn hi).trans_eq hS0) (hω_nn i hi)
    have hlhs0 : ∑ i ∈ I, ω i * f i = 0 := Finset.sum_eq_zero fun i hi => by simp [hω0 i hi]
    have hrhs0 : ∑ i ∈ I, ω i * (f i) ^ p = 0 := Finset.sum_eq_zero fun i hi => by simp [hω0 i hi]
    rw [hlhs0, hrhs0, Real.zero_rpow hp_pos.ne', mul_zero]
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hsum1 : ∑ i ∈ I, ω i / S = 1 := by
      rw [← Finset.sum_div, div_self hS_pos.ne']
    have hj := (convexOn_rpow hp).map_sum_le
      (fun i hi => div_nonneg (hω_nn i hi) hS_pos.le) hsum1
      (fun i hi => Set.mem_Ici.mpr (hf_nn i hi))
    have hid1 : ∑ i ∈ I, ω i * f i = S * ∑ i ∈ I, (ω i / S) • f i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [smul_eq_mul]; field_simp [hS_pos.ne']
    have hid2 : ∑ i ∈ I, (ω i / S) • (f i) ^ p = (1 / S) * ∑ i ∈ I, ω i * (f i) ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [smul_eq_mul]; ring
    have hmean_nn : 0 ≤ ∑ i ∈ I, (ω i / S) • f i :=
      Finset.sum_nonneg fun i hi => smul_nonneg (div_nonneg (hω_nn i hi) hS_pos.le) (hf_nn i hi)
    rw [hid1, Real.mul_rpow hS_pos.le hmean_nn]
    calc S ^ p * (∑ i ∈ I, (ω i / S) • f i) ^ p
        ≤ S ^ p * ∑ i ∈ I, (ω i / S) • (f i) ^ p :=
          mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hS_pos.le p)
      _ = (S ^ p * (1 / S)) * ∑ i ∈ I, ω i * (f i) ^ p := by rw [hid2]; ring
      _ = S ^ (p - 1) * ∑ i ∈ I, ω i * (f i) ^ p := by
          congr 1
          calc S ^ p * (1 / S) = S ^ p * S ^ (-1 : ℝ) := by rw [Real.rpow_neg hS_pos.le, Real.rpow_one, one_div]
            _ = S ^ (p + (-1 : ℝ)) := (Real.rpow_add hS_pos p (-1)).symm
            _ = S ^ (p - 1) := by ring_nf
      _ ≤ Ω ^ (p - 1) * ∑ i ∈ I, ω i * (f i) ^ p :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hS_pos.le hω_sum (sub_nonneg.mpr hp))
            (Finset.sum_nonneg fun i hi => mul_nonneg (hω_nn i hi) (Real.rpow_nonneg (hf_nn i hi) p))

private lemma sliceLp_tele_inv_sqrt_cube {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    (1 : ℝ) / ((Δ : ℝ) * Real.sqrt (Δ : ℝ)) ≤
      2 * (1 / Real.sqrt (((Δ - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (Δ : ℝ)) := by
  have h1 : (1 : ℝ) ≤ ((Δ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ Δ - 1)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < ((Δ - 1 : ℕ) : ℝ) := by positivity
  have hs_pos : 0 < Real.sqrt (Δ : ℝ) := Real.sqrt_pos.mpr hΔ_pos
  have hsm_pos : 0 < Real.sqrt (((Δ - 1 : ℕ) : ℝ)) := Real.sqrt_pos.mpr hm1_pos
  have hm1_le : ((Δ - 1 : ℕ) : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (by omega : Δ - 1 ≤ Δ)
  have hsm_le : Real.sqrt (((Δ - 1 : ℕ) : ℝ)) ≤ Real.sqrt (Δ : ℝ) := Real.sqrt_le_sqrt hm1_le
  have hdiff_sq : (Real.sqrt (Δ : ℝ)) ^ 2 - (Real.sqrt (((Δ - 1 : ℕ) : ℝ))) ^ 2 = 1 := by
    rw [Real.sq_sqrt hΔ_pos.le, Real.sq_sqrt hm1_pos.le]
    have : ((Δ - 1 : ℕ) : ℝ) + 1 = (Δ : ℝ) := by exact_mod_cast (by omega : Δ - 1 + 1 = Δ)
    linarith
  have hden_le : Real.sqrt (((Δ - 1 : ℕ) : ℝ)) *
      (Real.sqrt (Δ : ℝ) + Real.sqrt (((Δ - 1 : ℕ) : ℝ))) ≤ 2 * (Δ : ℝ) := by
    have h1s : Real.sqrt (((Δ - 1 : ℕ) : ℝ)) * Real.sqrt (Δ : ℝ) ≤ (Δ : ℝ) := by
      calc Real.sqrt (((Δ - 1 : ℕ) : ℝ)) * Real.sqrt (Δ : ℝ)
          ≤ Real.sqrt (Δ : ℝ) * Real.sqrt (Δ : ℝ) := mul_le_mul_of_nonneg_right hsm_le hs_pos.le
        _ = (Δ : ℝ) := Real.mul_self_sqrt hΔ_pos.le
    have h2s : Real.sqrt (((Δ - 1 : ℕ) : ℝ)) * Real.sqrt (((Δ - 1 : ℕ) : ℝ)) ≤ (Δ : ℝ) := by
      rw [Real.mul_self_sqrt hm1_pos.le]; exact hm1_le
    nlinarith
  have hdiff_mul : 2 * (Real.sqrt (Δ : ℝ) - Real.sqrt (((Δ - 1 : ℕ) : ℝ))) *
      (Real.sqrt (Δ : ℝ) + Real.sqrt (((Δ - 1 : ℕ) : ℝ))) = 2 := by
    calc 2 * (Real.sqrt (Δ : ℝ) - Real.sqrt (((Δ - 1 : ℕ) : ℝ))) *
          (Real.sqrt (Δ : ℝ) + Real.sqrt (((Δ - 1 : ℕ) : ℝ)))
        = 2 * ((Real.sqrt (Δ : ℝ)) ^ 2 - (Real.sqrt (((Δ - 1 : ℕ) : ℝ))) ^ 2) := by ring
      _ = 2 := by rw [hdiff_sq]; ring
  have hrhs_eq : 2 * (1 / Real.sqrt (((Δ - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (Δ : ℝ)) =
      2 * (Real.sqrt (Δ : ℝ) - Real.sqrt (((Δ - 1 : ℕ) : ℝ))) /
        (Real.sqrt (((Δ - 1 : ℕ) : ℝ)) * Real.sqrt (Δ : ℝ)) := by
    field_simp
  rw [hrhs_eq, div_le_div_iff₀ (mul_pos hΔ_pos hs_pos) (mul_pos hsm_pos hs_pos)]
  have hmul : (Real.sqrt (((Δ - 1 : ℕ) : ℝ)) * Real.sqrt (Δ : ℝ)) *
      (Real.sqrt (Δ : ℝ) + Real.sqrt (((Δ - 1 : ℕ) : ℝ))) ≤
      2 * (Δ : ℝ) * (Real.sqrt (Δ : ℝ) * (Real.sqrt (Δ : ℝ) + Real.sqrt (((Δ - 1 : ℕ) : ℝ))) *
        (Real.sqrt (Δ : ℝ) - Real.sqrt (((Δ - 1 : ℕ) : ℝ)))) := by
    calc (Real.sqrt (((Δ - 1 : ℕ) : ℝ)) * Real.sqrt (Δ : ℝ)) *
          (Real.sqrt (Δ : ℝ) + Real.sqrt (((Δ - 1 : ℕ) : ℝ)))
        = (Real.sqrt (((Δ - 1 : ℕ) : ℝ)) *
            (Real.sqrt (Δ : ℝ) + Real.sqrt (((Δ - 1 : ℕ) : ℝ)))) * Real.sqrt (Δ : ℝ) := by ring
      _ ≤ (2 * (Δ : ℝ)) * Real.sqrt (Δ : ℝ) := mul_le_mul_of_nonneg_right hden_le hs_pos.le
      _ = (Δ : ℝ) * Real.sqrt (Δ : ℝ) * 2 := by ring
      _ = (Δ : ℝ) * Real.sqrt (Δ : ℝ) *
            (2 * (Real.sqrt (Δ : ℝ) - Real.sqrt (((Δ - 1 : ℕ) : ℝ))) *
              (Real.sqrt (Δ : ℝ) + Real.sqrt (((Δ - 1 : ℕ) : ℝ)))) := by rw [hdiff_mul]
      _ = 2 * (Δ : ℝ) * (Real.sqrt (Δ : ℝ) * (Real.sqrt (Δ : ℝ) + Real.sqrt (((Δ - 1 : ℕ) : ℝ))) *
            (Real.sqrt (Δ : ℝ) - Real.sqrt (((Δ - 1 : ℕ) : ℝ)))) := by ring
  have hsum_pos : 0 < Real.sqrt (Δ : ℝ) + Real.sqrt (((Δ - 1 : ℕ) : ℝ)) := by positivity
  nlinarith

private lemma sliceLp_tele_sum_bound (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ d ∈ Finset.Icc (a + 1) b,
      (1 / Real.sqrt (((d - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (d : ℝ)) ≤
      1 / Real.sqrt (a : ℝ) := by
  have hind : ∀ N : ℕ, a ≤ N →
      ∑ d ∈ Finset.Icc (a + 1) N,
        (1 / Real.sqrt (((d - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (d : ℝ)) =
        1 / Real.sqrt (a : ℝ) - 1 / Real.sqrt (N : ℝ) := by
    intro N
    induction N with
    | zero => intro h0; omega
    | succ m ihm =>
      intro ham
      by_cases hm_lt : m < a
      · have heq : m + 1 = a := by omega
        rw [heq, Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
      · have ham' : a ≤ m := by omega
        have hsplt : Finset.Icc (a + 1) (m + 1) = insert (m + 1) (Finset.Icc (a + 1) m) := by
          ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hnot : m + 1 ∉ Finset.Icc (a + 1) m := by simp [Finset.mem_Icc]
        rw [hsplt, Finset.sum_insert hnot, ihm ham']
        simp only [Nat.add_sub_cancel]
        ring
  rw [hind b hab]
  have hnn : 0 ≤ 1 / Real.sqrt (b : ℝ) := by positivity
  linarith

private lemma sliceLp_sqrt_q_tail_bound {s : ℕ} (hs : 1 ≤ s)
    (T : Finset ℕ) (hT_sub : T ⊆ canonicalDriftSlice s)
    (hT_dev : ∀ a ∈ T, Nat.sqrt s + 4 ≤ Int.natAbs ((a : ℤ) - 2 * (s : ℤ)))
    (hT_inj : Set.InjOn (fun a : ℕ => Int.natAbs ((a : ℤ) - 2 * (s : ℤ))) (T : Set ℕ)) :
    ∑ a ∈ T, Real.sqrt (syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a) ≤
      16 * Real.sqrt (Real.sqrt (s : ℝ)) := by
  set D : ℕ := Nat.sqrt s + 3
  have hns1 : 1 ≤ Nat.sqrt s := Nat.sqrt_pos.mpr hs
  have hD_ge4 : 4 ≤ D := by dsimp [D]; omega
  have hmap_sub : T.image (fun a : ℕ => Int.natAbs ((a : ℤ) - 2 * (s : ℤ))) ⊆ Finset.Icc (D + 1) (2 * s) := by
    intro d hd
    rw [Finset.mem_image] at hd
    rcases hd with ⟨a, haT, rfl⟩
    have haF := Finset.mem_filter.mp (hT_sub haT)
    have h7s := haF.2.1
    have h4a := haF.2.2
    have hdev := hT_dev a haT
    rw [Finset.mem_Icc]
    exact ⟨hdev, by omega⟩
  have hterm : ∀ a ∈ T,
      Real.sqrt (syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a) ≤
        8 * Real.sqrt (s : ℝ) *
          (2 * (1 / Real.sqrt (((Int.natAbs ((a : ℤ) - 2 * (s : ℤ)) - 1 : ℕ) : ℝ)) -
            1 / Real.sqrt (Int.natAbs ((a : ℤ) - 2 * (s : ℤ)) : ℝ))) := by
    intro a haT
    have haF := Finset.mem_filter.mp (hT_sub haT)
    have haM : a ≤ 3 * s + 1 := (Finset.mem_range.mp haF.1).le
    have hsa : s ≤ a := by have := haF.2.1; omega
    have hdev := hT_dev a haT
    set Δ := Int.natAbs ((a : ℤ) - 2 * (s : ℤ))
    have hΔ3 : 3 ≤ Δ := by omega
    have hΔ2 : 2 ≤ Δ := by omega
    have hq_eq : syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a = negBinProb s a :=
      syrSliceQ_eq_negBinProb hs hsa haM _
    have htail := negBinProb_cubic_tail hs hsa hΔ3 le_rfl
    have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
    have hsq_le : Real.sqrt (negBinProb s a) ≤ 8 * Real.sqrt (s : ℝ) / ((Δ : ℝ) * Real.sqrt (Δ : ℝ)) := by
      have h54 : (54 : ℝ) * (s : ℝ) / (Δ : ℝ) ^ 3 ≤
          (8 * Real.sqrt (s : ℝ) / ((Δ : ℝ) * Real.sqrt (Δ : ℝ))) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hΔ_pos.le,
          show (Δ : ℝ) ^ 2 * (Δ : ℝ) = (Δ : ℝ) ^ 3 by ring, show (8 : ℝ) ^ 2 = 64 by norm_num]
        exact div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (s : ℝ) by positivity])
          (by positivity)
      exact (Real.sqrt_le_sqrt (htail.trans h54)).trans_eq (Real.sqrt_sq (by positivity))
    rw [hq_eq]
    have htel := sliceLp_tele_inv_sqrt_cube hΔ2
    have hrew_q : 8 * Real.sqrt (s : ℝ) / ((Δ : ℝ) * Real.sqrt (Δ : ℝ)) =
        8 * Real.sqrt (s : ℝ) * (1 / ((Δ : ℝ) * Real.sqrt (Δ : ℝ))) := by ring
    calc Real.sqrt (negBinProb s a)
        ≤ 8 * Real.sqrt (s : ℝ) * (1 / ((Δ : ℝ) * Real.sqrt (Δ : ℝ))) := hsq_le.trans_eq hrew_q
      _ ≤ 8 * Real.sqrt (s : ℝ) *
            (2 * (1 / Real.sqrt (((Δ - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (Δ : ℝ))) :=
          mul_le_mul_of_nonneg_left htel (by positivity)
  have hsum1 : ∑ a ∈ T,
      Real.sqrt (syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a) ≤
      (16 * Real.sqrt (s : ℝ)) *
        ∑ d ∈ Finset.Icc (D + 1) (2 * s),
          (1 / Real.sqrt (((d - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (d : ℝ)) := by
    have h1 := Finset.sum_le_sum hterm
    have hrew : ∑ a ∈ T, 8 * Real.sqrt (s : ℝ) *
          (2 * (1 / Real.sqrt (((Int.natAbs ((a : ℤ) - 2 * (s : ℤ)) - 1 : ℕ) : ℝ)) -
            1 / Real.sqrt (Int.natAbs ((a : ℤ) - 2 * (s : ℤ)) : ℝ))) =
        (16 * Real.sqrt (s : ℝ)) * ∑ a ∈ T,
          (1 / Real.sqrt (((Int.natAbs ((a : ℤ) - 2 * (s : ℤ)) - 1 : ℕ) : ℝ)) -
            1 / Real.sqrt (Int.natAbs ((a : ℤ) - 2 * (s : ℤ)) : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hrew] at h1
    have himg : ∑ a ∈ T,
          (1 / Real.sqrt (((Int.natAbs ((a : ℤ) - 2 * (s : ℤ)) - 1 : ℕ) : ℝ)) -
            1 / Real.sqrt (Int.natAbs ((a : ℤ) - 2 * (s : ℤ)) : ℝ)) =
        ∑ d ∈ T.image (fun a : ℕ => Int.natAbs ((a : ℤ) - 2 * (s : ℤ))),
          (1 / Real.sqrt (((d - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (d : ℝ)) := by
      symm; exact Finset.sum_image (fun x hx y hy heq => hT_inj hx hy heq)
    have hsub_le : ∑ d ∈ T.image (fun a : ℕ => Int.natAbs ((a : ℤ) - 2 * (s : ℤ))),
          (1 / Real.sqrt (((d - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (d : ℝ)) ≤
        ∑ d ∈ Finset.Icc (D + 1) (2 * s),
          (1 / Real.sqrt (((d - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (d : ℝ)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun d hd _ => ?_
      have hd_pos : 1 ≤ d := by rw [Finset.mem_Icc] at hd; omega
      have hdm : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : d - 1 ≤ d)
      have hm1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
        rw [Finset.mem_Icc] at hd; exact_mod_cast (by omega : 0 < d - 1)
      have hs_le : Real.sqrt (((d - 1 : ℕ) : ℝ)) ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt hdm
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hm1_pos) hs_le)
    rw [himg] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hsub_le (by positivity))
  have htel_bd : ∑ d ∈ Finset.Icc (D + 1) (2 * s),
      (1 / Real.sqrt (((d - 1 : ℕ) : ℝ)) - 1 / Real.sqrt (d : ℝ)) ≤ 1 / Real.sqrt (D : ℝ) := by
    by_cases hD2s : D ≤ 2 * s
    · exact sliceLp_tele_sum_bound D (2 * s) (by omega) hD2s
    · have hemp : Finset.Icc (D + 1) (2 * s) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]; positivity
  have hs_lt_D : Real.sqrt (s : ℝ) ≤ (D : ℝ) := by
    have hnat_lt : s < (Nat.sqrt s + 1) ^ 2 := by
      simpa [Nat.succ_eq_add_one, sq] using Nat.lt_succ_sqrt s
    have hr1 : (s : ℝ) ≤ ((Nat.sqrt s + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hnat_lt.le
    have hr2 : Real.sqrt (s : ℝ) ≤ ((Nat.sqrt s + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hr1⟩
    have hr3 : ((Nat.sqrt s + 1 : ℕ) : ℝ) ≤ (D : ℝ) :=
      by exact_mod_cast (by dsimp [D]; omega : Nat.sqrt s + 1 ≤ D)
    exact hr2.trans hr3
  have hsqrtD_ge : Real.sqrt (Real.sqrt (s : ℝ)) ≤ Real.sqrt (D : ℝ) := Real.sqrt_le_sqrt hs_lt_D
  have hinv_D : 1 / Real.sqrt (D : ℝ) ≤ 1 / Real.sqrt (Real.sqrt (s : ℝ)) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))) hsqrtD_ge
  have hdiv_sq : Real.sqrt (s : ℝ) / Real.sqrt (Real.sqrt (s : ℝ)) = Real.sqrt (Real.sqrt (s : ℝ)) := by
    have hne : Real.sqrt (Real.sqrt (s : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne'
    calc Real.sqrt (s : ℝ) / Real.sqrt (Real.sqrt (s : ℝ))
        = (Real.sqrt (Real.sqrt (s : ℝ)) * Real.sqrt (Real.sqrt (s : ℝ))) /
            Real.sqrt (Real.sqrt (s : ℝ)) := by
          rw [Real.mul_self_sqrt (Real.sqrt_nonneg _)]
      _ = Real.sqrt (Real.sqrt (s : ℝ)) := by field_simp [hne]
  calc ∑ a ∈ T, Real.sqrt (syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a)
      ≤ (16 * Real.sqrt (s : ℝ)) * (1 / Real.sqrt (D : ℝ)) :=
        hsum1.trans (mul_le_mul_of_nonneg_left htel_bd (by positivity))
    _ ≤ (16 * Real.sqrt (s : ℝ)) * (1 / Real.sqrt (Real.sqrt (s : ℝ))) :=
        mul_le_mul_of_nonneg_left hinv_D (by positivity)
    _ = 16 * (Real.sqrt (s : ℝ) / Real.sqrt (Real.sqrt (s : ℝ))) := by ring
    _ = 16 * Real.sqrt (Real.sqrt (s : ℝ)) := by rw [hdiv_sq]

/-! ## 2. Principal Declaration 1: `negBin_sqrt_sum_le_quartic` -/

/-- **Principal Declaration 1 (`negBin_sqrt_sum_le_quartic`):**
    Uniform `O(s^{1/4})` upper bound on `∑_{a ∈ canonicalDriftSlice s} √(q_s(a))` for all `1 ≤ s`. -/
theorem negBin_sqrt_sum_le_quartic (s : ℕ) (hs : 1 ≤ s) :
    ∑ a ∈ canonicalDriftSlice s,
      Real.sqrt (syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a) ≤
      41 * Real.sqrt (Real.sqrt (s : ℝ)) := by
  let F := canonicalDriftSlice s
  set D : ℕ := Nat.sqrt s + 3
  let F_near : Finset ℕ := F.filter (fun a : ℕ => Int.natAbs ((a : ℤ) - 2 * (s : ℤ)) ≤ D)
  let F_left : Finset ℕ := F.filter (fun a : ℕ => (a : ℤ) < 2 * (s : ℤ) - (D : ℤ))
  let F_right : Finset ℕ := F.filter (fun a : ℕ => 2 * (s : ℤ) + (D : ℤ) < (a : ℤ))
  have hpart : F = F_near ∪ (F_left ∪ F_right) := by
    ext a
    simp only [F_near, F_left, F_right, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro haF
      by_cases hn : Int.natAbs ((a : ℤ) - 2 * (s : ℤ)) ≤ D
      · exact Or.inl ⟨haF, hn⟩
      · by_cases hl : (a : ℤ) < 2 * (s : ℤ) - (D : ℤ)
        · exact Or.inr (Or.inl ⟨haF, hl⟩)
        · exact Or.inr (Or.inr ⟨haF, by omega⟩)
    · rintro (⟨haF, _⟩ | ⟨haF, _⟩ | ⟨haF, _⟩) <;> exact haF
  have hdisj_lr : Disjoint F_left F_right := by
    rw [Finset.disjoint_left]
    intro a hl hr
    rw [Finset.mem_filter] at hl hr
    omega
  have hdisj_nlr : Disjoint F_near (F_left ∪ F_right) := by
    rw [Finset.disjoint_left]
    intro a hn hlr
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hlr
    rcases hlr with ⟨_, hl⟩ | ⟨_, hr⟩ <;> omega
  have hsplit_sum :
      ∑ a ∈ F, Real.sqrt (syrSliceQ s F (syrTupleJointLaw s (3 * s + 1)) a) =
        (∑ a ∈ F_near, Real.sqrt (syrSliceQ s F (syrTupleJointLaw s (3 * s + 1)) a)) +
          ((∑ a ∈ F_left, Real.sqrt (syrSliceQ s F (syrTupleJointLaw s (3 * s + 1)) a)) +
            ∑ a ∈ F_right, Real.sqrt (syrSliceQ s F (syrTupleJointLaw s (3 * s + 1)) a)) := by
    rw [← Finset.sum_union hdisj_lr, ← Finset.sum_union hdisj_nlr, ← hpart]
  have hnear_card : (F_near.card : ℝ) ≤ 9 * Real.sqrt (s : ℝ) := by
    have hcard_le : F_near.card ≤ 2 * D + 1 := by
      have hinj : Set.InjOn (fun a : ℕ => Int.toNat ((a : ℤ) - 2 * (s : ℤ) + (D : ℤ))) (F_near : Set ℕ) := by
        intro a₁ ha₁ a₂ ha₂ heq
        rw [Finset.mem_coe, Finset.mem_filter] at ha₁ ha₂
        change Int.toNat ((a₁ : ℤ) - 2 * (s : ℤ) + (D : ℤ)) =
          Int.toNat ((a₂ : ℤ) - 2 * (s : ℤ) + (D : ℤ)) at heq
        omega
      have himg : ∀ a ∈ F_near, Int.toNat ((a : ℤ) - 2 * (s : ℤ) + (D : ℤ)) ∈ Finset.range (2 * D + 1) := by
        intro a ha
        rw [Finset.mem_filter] at ha
        rw [Finset.mem_range]
        omega
      exact (Finset.card_le_card_of_injOn _ himg hinj).trans_eq (Finset.card_range _)
    have hr1 : (F_near.card : ℝ) ≤ 2 * ((Nat.sqrt s : ℕ) : ℝ) + 7 := by
      exact_mod_cast (show F_near.card ≤ 2 * Nat.sqrt s + 7 by dsimp [D] at hcard_le; omega)
    have hns_le : ((Nat.sqrt s : ℕ) : ℝ) ≤ Real.sqrt (s : ℝ) := by
      have hsq : ((Nat.sqrt s : ℕ) : ℝ) ^ 2 ≤ (s : ℝ) := by
        exact_mod_cast (by simpa [sq] using Nat.sqrt_le s : (Nat.sqrt s) ^ 2 ≤ s)
      exact Real.le_sqrt_of_sq_le hsq
    have hs1 : (1 : ℝ) ≤ Real.sqrt (s : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hs)
    linarith
  have hnear_pt : ∀ a ∈ F_near,
      Real.sqrt (syrSliceQ s F (syrTupleJointLaw s (3 * s + 1)) a) ≤
        1 / Real.sqrt (Real.sqrt (s : ℝ)) := by
    intro a ha
    have haF := Finset.mem_filter.mp (Finset.mem_filter.mp ha).1
    have haM : a ≤ 3 * s + 1 := (Finset.mem_range.mp haF.1).le
    have hsa : s ≤ a := by have := haF.2.1; omega
    rw [syrSliceQ_eq_negBinProb hs hsa haM _]
    calc Real.sqrt (negBinProb s a)
        ≤ Real.sqrt (1 / Real.sqrt (s : ℝ)) := Real.sqrt_le_sqrt (negBinProb_peak_le_inv_sqrt hs hsa)
      _ = 1 / Real.sqrt (Real.sqrt (s : ℝ)) := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hnear_sum :
      ∑ a ∈ F_near, Real.sqrt (syrSliceQ s F (syrTupleJointLaw s (3 * s + 1)) a) ≤
        9 * Real.sqrt (Real.sqrt (s : ℝ)) := by
    have h1 := Finset.sum_le_sum hnear_pt
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hne : Real.sqrt (Real.sqrt (s : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne'
    have hdiv_sq : Real.sqrt (s : ℝ) / Real.sqrt (Real.sqrt (s : ℝ)) = Real.sqrt (Real.sqrt (s : ℝ)) := by
      calc Real.sqrt (s : ℝ) / Real.sqrt (Real.sqrt (s : ℝ))
          = (Real.sqrt (Real.sqrt (s : ℝ)) * Real.sqrt (Real.sqrt (s : ℝ))) /
              Real.sqrt (Real.sqrt (s : ℝ)) := by rw [Real.mul_self_sqrt (Real.sqrt_nonneg _)]
        _ = Real.sqrt (Real.sqrt (s : ℝ)) := by field_simp [hne]
    calc ∑ a ∈ F_near, Real.sqrt (syrSliceQ s F (syrTupleJointLaw s (3 * s + 1)) a)
        ≤ (F_near.card : ℝ) * (1 / Real.sqrt (Real.sqrt (s : ℝ))) := h1
      _ ≤ (9 * Real.sqrt (s : ℝ)) * (1 / Real.sqrt (Real.sqrt (s : ℝ))) :=
          mul_le_mul_of_nonneg_right hnear_card (by positivity)
      _ = 9 * (Real.sqrt (s : ℝ) / Real.sqrt (Real.sqrt (s : ℝ))) := by ring
      _ = 9 * Real.sqrt (Real.sqrt (s : ℝ)) := by rw [hdiv_sq]
  have hleft_sum :
      ∑ a ∈ F_left, Real.sqrt (syrSliceQ s F (syrTupleJointLaw s (3 * s + 1)) a) ≤
        16 * Real.sqrt (Real.sqrt (s : ℝ)) := by
    refine sliceLp_sqrt_q_tail_bound hs F_left (Finset.filter_subset _ _) ?_ ?_
    · intro a ha; rw [Finset.mem_filter] at ha; dsimp [D] at ha; omega
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at ha₁ ha₂
      dsimp only at heq; omega
  have hright_sum :
      ∑ a ∈ F_right, Real.sqrt (syrSliceQ s F (syrTupleJointLaw s (3 * s + 1)) a) ≤
        16 * Real.sqrt (Real.sqrt (s : ℝ)) := by
    refine sliceLp_sqrt_q_tail_bound hs F_right (Finset.filter_subset _ _) ?_ ?_
    · intro a ha; rw [Finset.mem_filter] at ha; dsimp [D] at ha; omega
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at ha₁ ha₂
      dsimp only at heq; omega
  linarith [hsplit_sum, hnear_sum, hleft_sum, hright_sum]

/-! ## 3. Principal Declaration 2: `modular_slice_ratio_l43_uniform_bound` -/

/-- **Principal Declaration 2 (`modular_slice_ratio_l43_uniform_bound`):**
    Under `AllLevelTwistedFourierDecay`, the `L^{4/3}` slice-to-marginal ratio moment
    `∑_{a ∈ F_s, w} p_s(a, w) * (p_s(a, w) / (q_s(a) * π_F(w)))^(1/3)` is uniformly
    bounded across all `s ≥ 1` via `s^{-1/6} * s^{+1/6} = 1` cancellation. -/
theorem modular_slice_ratio_l43_uniform_bound (hdec_all : AllLevelTwistedFourierDecay) :
    ∃ C_ratio : ℝ, 0 < C_ratio ∧ ∀ s : ℕ, 1 ≤ s →
      let M := 3 * s + 1
      let F := canonicalDriftSlice s
      let p := syrTupleJointLaw s M
      (∑ a ∈ F, ∑ w : ZMod (3 ^ s),
        if syrSliceQ s F p a = 0 ∨ syrSlicePi s F p w = 0 then 0
        else p a w * (p a w / (syrSliceQ s F p a * syrSlicePi s F p w)) ^ ((1 / 3 : ℝ))) ≤
        C_ratio := by
  obtain ⟨C₃, hC3_pos, hC3⟩ := track_3_1_weighted_dft_collision_bound hdec_all
  let C_ratio : ℝ := (1 / 3 : ℝ) * C₃ + (2 / 3 : ℝ) * 41
  refine ⟨C_ratio, by positivity, fun s hs => ?_⟩
  intro M F p
  have := neZero_three_pow s
  have hFM : F ⊆ Finset.range M := Finset.filter_subset _ _
  have hp_nn : ∀ a w, 0 ≤ p a w := fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hq_nn : ∀ a, 0 ≤ syrSliceQ s F p a := fun a => Finset.sum_nonneg fun _ _ => hp_nn a _
  have hpi_nn : ∀ w, 0 ≤ syrSlicePi s F p w := fun w => Finset.sum_nonneg fun a _ => hp_nn a w
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hss_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs_pos
  have hqss_pos : 0 < Real.sqrt (Real.sqrt (s : ℝ)) := Real.sqrt_pos.mpr hss_pos
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hmass_le1 : ∑ a ∈ F, syrSliceQ s F p a ≤ 1 :=
    (forward_markov_R_s_unifies_orlicz_bulk_and_cycle_atom.1 s M F).1
  have hcol_dft := hC3 s hs
  have hcol_eq : syrWeightedCollision s F p =
      ∑ w : ZMod (3 ^ s),
        if syrSlicePi s F p w = 0 then 0
        else ((1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
          ‖sliceDFT M (fun a => if a ∈ F then p a w else 0) r‖ ^ 2) / syrSlicePi s F p w := by
    unfold syrWeightedCollision
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [(dft_parseval_and_weighted_fourier_tier3b_criteria).1 M
      (fun a => if a ∈ F then p a w else 0) hM1]
    have hsq_eq : (∑ a ∈ Finset.range M, (if a ∈ F then p a w else 0) ^ 2) =
        ∑ a ∈ F, (p a w) ^ 2 := by
      have hite : ∀ a : ℕ, (if a ∈ F then p a w else 0) ^ 2 = if a ∈ F then (p a w) ^ 2 else 0 :=
        fun a => by split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_filter]
      congr 1; ext a; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun ha => ⟨hFM ha, ha⟩⟩
    rw [hsq_eq]
  have hcol_le : Real.sqrt (s : ℝ) * syrWeightedCollision s F p ≤ C₃ := by
    have h1 : syrWeightedCollision s F p ≤ C₃ * (∑ a ∈ F, syrSliceQ s F p a) / Real.sqrt (s : ℝ) := by
      dsimp only at hcol_dft
      dsimp only [M, F, p] at hcol_eq ⊢
      rw [hcol_eq]
      exact hcol_dft
    have h2 : Real.sqrt (s : ℝ) * syrWeightedCollision s F p ≤
        C₃ * (∑ a ∈ F, syrSliceQ s F p a) := by
      rw [mul_comm, ← le_div_iff₀ hss_pos]; exact h1
    exact h2.trans (mul_le_of_le_one_right hC3_pos.le hmass_le1)
  let U : ℕ → ZMod (3 ^ s) → ℝ := fun a w =>
    if syrSlicePi s F p w = 0 then 0 else Real.sqrt (s : ℝ) * ((p a w) ^ 2 / syrSlicePi s F p w)
  let V : ℕ → ZMod (3 ^ s) → ℝ := fun a w =>
    if syrSliceQ s F p a = 0 then 0
    else p a w / (Real.sqrt (syrSliceQ s F p a) * Real.sqrt (Real.sqrt (s : ℝ)))
  have hpt_young : ∀ a ∈ F, ∀ w : ZMod (3 ^ s),
      (if syrSliceQ s F p a = 0 ∨ syrSlicePi s F p w = 0 then 0
        else p a w * (p a w / (syrSliceQ s F p a * syrSlicePi s F p w)) ^ ((1 / 3 : ℝ))) ≤
        (1 / 3 : ℝ) * U a w + (2 / 3 : ℝ) * V a w := by
    intro a _ w
    by_cases h0 : syrSliceQ s F p a = 0 ∨ syrSlicePi s F p w = 0
    · simp only [h0, ↓reduceIte]
      have hu_nn : 0 ≤ U a w := by
        dsimp [U]; split_ifs
        · exact le_rfl
        · exact mul_nonneg hss_pos.le (div_nonneg (sq_nonneg _) (hpi_nn w))
      have hv_nn : 0 ≤ V a w := by
        dsimp [V]; split_ifs
        · exact le_rfl
        · exact div_nonneg (hp_nn a w) (by positivity)
      positivity
    · simp only [h0, ↓reduceIte]
      have hq_pos : 0 < syrSliceQ s F p a := lt_of_le_of_ne (hq_nn a) (fun h => h0 (Or.inl h.symm))
      have hpi_pos : 0 < syrSlicePi s F p w := lt_of_le_of_ne (hpi_nn w) (fun h => h0 (Or.inr h.symm))
      have hU_eq : U a w = Real.sqrt (s : ℝ) * ((p a w) ^ 2 / syrSlicePi s F p w) := by
        dsimp [U]; simp [hpi_pos.ne']
      have hV_eq : V a w = p a w / (Real.sqrt (syrSliceQ s F p a) * Real.sqrt (Real.sqrt (s : ℝ))) := by
        dsimp [V]; simp [hq_pos.ne']
      have hU_nn' : 0 ≤ U a w := by
        rw [hU_eq]; exact mul_nonneg hss_pos.le (div_nonneg (sq_nonneg _) hpi_pos.le)
      have hV_nn' : 0 ≤ V a w := by
        rw [hV_eq]; exact div_nonneg (hp_nn a w) (by positivity)
      have hy := sliceLp_rpow_weighted_young (u := U a w) (v := V a w) (α := (1 / 3 : ℝ))
        hU_nn' hV_nn' (by norm_num) (by norm_num)
      have h13_eq : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
      rw [h13_eq] at hy
      refine le_trans ?_ hy
      by_cases hp0 : p a w = 0
      · rw [hp0, zero_mul]
        exact mul_nonneg (Real.rpow_nonneg hU_nn' _) (Real.rpow_nonneg hV_nn' _)
      · have hp_pos : 0 < p a w := lt_of_le_of_ne (hp_nn a w) (Ne.symm hp0)
        have hsqrt_s : Real.sqrt (s : ℝ) = (s : ℝ) ^ ((1 / 2 : ℝ)) := Real.sqrt_eq_rpow _
        have hsqrt_ss : Real.sqrt (Real.sqrt (s : ℝ)) = (s : ℝ) ^ ((1 / 4 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, hsqrt_s, ← Real.rpow_mul hs_pos.le]; norm_num
        have hsqrt_q : Real.sqrt (syrSliceQ s F p a) = (syrSliceQ s F p a) ^ ((1 / 2 : ℝ)) :=
          Real.sqrt_eq_rpow _
        have hlhs_r : p a w * (p a w / (syrSliceQ s F p a * syrSlicePi s F p w)) ^ ((1 / 3 : ℝ)) =
            (p a w) ^ ((4 / 3 : ℝ)) /
              ((syrSliceQ s F p a) ^ ((1 / 3 : ℝ)) * (syrSlicePi s F p w) ^ ((1 / 3 : ℝ))) := by
          rw [Real.div_rpow hp_pos.le (mul_pos hq_pos hpi_pos).le,
            Real.mul_rpow hq_pos.le hpi_pos.le]
          calc p a w * ((p a w) ^ ((1 / 3 : ℝ)) /
                ((syrSliceQ s F p a) ^ ((1 / 3 : ℝ)) * (syrSlicePi s F p w) ^ ((1 / 3 : ℝ))))
              = ((p a w) ^ ((1 : ℝ)) * (p a w) ^ ((1 / 3 : ℝ))) /
                  ((syrSliceQ s F p a) ^ ((1 / 3 : ℝ)) * (syrSlicePi s F p w) ^ ((1 / 3 : ℝ))) := by
                rw [Real.rpow_one]; ring
            _ = (p a w) ^ ((4 / 3 : ℝ)) /
                  ((syrSliceQ s F p a) ^ ((1 / 3 : ℝ)) * (syrSlicePi s F p w) ^ ((1 / 3 : ℝ))) := by
                rw [← Real.rpow_add hp_pos]; congr 2; norm_num
        have hU_pow : (U a w) ^ ((1 / 3 : ℝ)) =
            (s : ℝ) ^ ((1 / 6 : ℝ)) * ((p a w) ^ ((2 / 3 : ℝ)) / (syrSlicePi s F p w) ^ ((1 / 3 : ℝ))) := by
          rw [hU_eq, Real.mul_rpow hss_pos.le (by positivity),
            Real.div_rpow (sq_nonneg _) hpi_pos.le, hsqrt_s, ← Real.rpow_mul hs_pos.le,
            show ((p a w) ^ 2) = (p a w) ^ (2 : ℝ) by rw [Real.rpow_two],
            ← Real.rpow_mul hp_pos.le]
          norm_num
        have hV_pow : (V a w) ^ ((2 / 3 : ℝ)) =
            (p a w) ^ ((2 / 3 : ℝ)) /
              ((syrSliceQ s F p a) ^ ((1 / 3 : ℝ)) * (s : ℝ) ^ ((1 / 6 : ℝ))) := by
          rw [hV_eq, Real.div_rpow hp_pos.le (by positivity),
            Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
            hsqrt_q, hsqrt_ss, ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hs_pos.le]
          norm_num
        have hs6_ne : (s : ℝ) ^ ((1 / 6 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hs_pos _).ne'
        rw [hlhs_r, hU_pow, hV_pow]
        have hp_add : (p a w) ^ ((2 / 3 : ℝ)) * (p a w) ^ ((2 / 3 : ℝ)) = (p a w) ^ ((4 / 3 : ℝ)) := by
          rw [← Real.rpow_add hp_pos]; norm_num
        apply le_of_eq
        symm
        calc (s : ℝ) ^ ((1 / 6 : ℝ)) * ((p a w) ^ ((2 / 3 : ℝ)) / (syrSlicePi s F p w) ^ ((1 / 3 : ℝ))) *
              ((p a w) ^ ((2 / 3 : ℝ)) / ((syrSliceQ s F p a) ^ ((1 / 3 : ℝ)) * (s : ℝ) ^ ((1 / 6 : ℝ))))
            = ((p a w) ^ ((2 / 3 : ℝ)) * (p a w) ^ ((2 / 3 : ℝ))) /
                ((syrSliceQ s F p a) ^ ((1 / 3 : ℝ)) * (syrSlicePi s F p w) ^ ((1 / 3 : ℝ))) *
                ((s : ℝ) ^ ((1 / 6 : ℝ)) / (s : ℝ) ^ ((1 / 6 : ℝ))) := by ring
          _ = (p a w) ^ ((4 / 3 : ℝ)) /
                ((syrSliceQ s F p a) ^ ((1 / 3 : ℝ)) * (syrSlicePi s F p w) ^ ((1 / 3 : ℝ))) := by
              rw [hp_add, div_self hs6_ne, mul_one]
  have hsum_U : ∑ a ∈ F, ∑ w : ZMod (3 ^ s), U a w ≤ C₃ := by
    rw [Finset.sum_comm]
    have hrew : ∑ w : ZMod (3 ^ s), ∑ a ∈ F, U a w = Real.sqrt (s : ℝ) * syrWeightedCollision s F p := by
      unfold syrWeightedCollision
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hpi0 : syrSlicePi s F p w = 0
      · simp [U, hpi0]
      · simp only [U, hpi0, ↓reduceIte]
        rw [← Finset.mul_sum, ← Finset.sum_div]
    rw [hrew]; exact hcol_le
  have hsum_V : ∑ a ∈ F, ∑ w : ZMod (3 ^ s), V a w ≤ 41 := by
    have hrow : ∀ a ∈ F, ∑ w : ZMod (3 ^ s), V a w =
        Real.sqrt (syrSliceQ s F p a) / Real.sqrt (Real.sqrt (s : ℝ)) := by
      intro a _
      by_cases hq0 : syrSliceQ s F p a = 0
      · simp [V, hq0]
      · simp only [V, hq0, ↓reduceIte]
        rw [← Finset.sum_div]
        change syrSliceQ s F p a / (Real.sqrt (syrSliceQ s F p a) * Real.sqrt (Real.sqrt (s : ℝ))) =
          Real.sqrt (syrSliceQ s F p a) / Real.sqrt (Real.sqrt (s : ℝ))
        have hq_pos : 0 < syrSliceQ s F p a := lt_of_le_of_ne (hq_nn a) (Ne.symm hq0)
        have hsq_ne : Real.sqrt (syrSliceQ s F p a) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
        calc syrSliceQ s F p a / (Real.sqrt (syrSliceQ s F p a) * Real.sqrt (Real.sqrt (s : ℝ)))
            = (Real.sqrt (syrSliceQ s F p a) * Real.sqrt (syrSliceQ s F p a)) /
                (Real.sqrt (syrSliceQ s F p a) * Real.sqrt (Real.sqrt (s : ℝ))) := by
              rw [Real.mul_self_sqrt hq_pos.le]
          _ = Real.sqrt (syrSliceQ s F p a) / Real.sqrt (Real.sqrt (s : ℝ)) := by
              field_simp [hsq_ne, hqss_pos.ne']
    rw [Finset.sum_congr rfl hrow, ← Finset.sum_div, div_le_iff₀ hqss_pos]
    exact negBin_sqrt_sum_le_quartic s hs
  calc ∑ a ∈ F, ∑ w : ZMod (3 ^ s),
        (if syrSliceQ s F p a = 0 ∨ syrSlicePi s F p w = 0 then 0
          else p a w * (p a w / (syrSliceQ s F p a * syrSlicePi s F p w)) ^ ((1 / 3 : ℝ)))
      ≤ ∑ a ∈ F, ∑ w : ZMod (3 ^ s), ((1 / 3 : ℝ) * U a w + (2 / 3 : ℝ) * V a w) :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun w _ => hpt_young a ha w
    _ = (1 / 3 : ℝ) * (∑ a ∈ F, ∑ w : ZMod (3 ^ s), U a w) +
          (2 / 3 : ℝ) * (∑ a ∈ F, ∑ w : ZMod (3 ^ s), V a w) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (1 / 3 : ℝ) * C₃ + (2 / 3 : ℝ) * 41 := by linarith
    _ = C_ratio := rfl

/-! ## 4. Principal Declaration 3: Stationary `L^{q₁}` -> Pre-Exhaustion Green `L^p` & Polynomial Transfer -/

theorem sliceLp_syrSlicePi_le_stationary (s : ℕ) (hs : 1 ≤ s) (w : ZMod (3 ^ s)) :
    syrSlicePi s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) w ≤
      stationarySyracuseMeasure s w := by
  have := neZero_three_pow s
  let F := canonicalDriftSlice s
  let M := 3 * s + 1
  let p := syrTupleJointLaw s M
  have hpart : (F.biUnion fun a =>
      (posTuplesLe s M).filter (fun ks => ks.sum = a ∧ foldSyrZMod s ks 0 = w)) ⊆
      (posTuplesLe s M).filter (fun ks => foldSyrZMod s ks 0 = w) := by
    intro ks hks
    rcases Finset.mem_biUnion.mp hks with ⟨_, _, hm⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2.2⟩
  have hdisj : (F : Set ℕ).PairwiseDisjoint
      (fun a => (posTuplesLe s M).filter (fun ks => ks.sum = a ∧ foldSyrZMod s ks 0 = w)) := by
    intro a₁ _ a₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro ks h1 h2; exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
  unfold syrSlicePi syrTupleJointLaw
  rw [← Finset.sum_biUnion hdisj]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hpart (fun _ _ _ => by positivity)).trans
    ((Finset.sum_filter (fun ks => foldSyrZMod s ks 0 = w)
      (fun ks : List ℕ => (1 / 2 : ℝ) ^ ks.sum)).trans_le
      (stationarySyracuseMeasure_ge_posTuplesLe s M hs w))

theorem finset_lp_minkowski_add {α : Type*} (J : Finset α) (u v : α → ℝ) (p : ℝ)
    (hp : 1 ≤ p) (hu : ∀ x ∈ J, 0 ≤ u x) (hv : ∀ x ∈ J, 0 ≤ v x) :
    (∑ x ∈ J, (u x + v x) ^ p) ^ (1 / p) ≤
      (∑ x ∈ J, (u x) ^ p) ^ (1 / p) + (∑ x ∈ J, (v x) ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  set U : ℝ := (∑ x ∈ J, (u x) ^ p) ^ (1 / p)
  set V : ℝ := (∑ x ∈ J, (v x) ^ p) ^ (1 / p)
  have hU_nn : 0 ≤ U := Real.rpow_nonneg (Finset.sum_nonneg fun x hx => Real.rpow_nonneg (hu x hx) p) _
  have hV_nn : 0 ≤ V := Real.rpow_nonneg (Finset.sum_nonneg fun x hx => Real.rpow_nonneg (hv x hx) p) _
  have hzero_of_sum0 : ∀ (f : α → ℝ), (∀ x ∈ J, 0 ≤ f x) → (∑ x ∈ J, (f x) ^ p) ^ (1 / p) = 0 →
      ∀ x ∈ J, f x = 0 := fun f hf h0 x hx => by
    have hsum0 : ∑ y ∈ J, (f y) ^ p = 0 := by
      have hback := congrArg (· ^ p) h0
      rw [← Real.rpow_mul (Finset.sum_nonneg fun y hy => Real.rpow_nonneg (hf y hy) p),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one, Real.zero_rpow hp_pos.ne'] at hback
      exact hback
    have hpt0 : (f x) ^ p = 0 := le_antisymm
      ((Finset.single_le_sum (fun y hy => Real.rpow_nonneg (hf y hy) p) hx).trans_eq hsum0)
      (Real.rpow_nonneg (hf x hx) p)
    by_contra hne
    linarith [Real.rpow_pos_of_pos (lt_of_le_of_ne (hf x hx) (Ne.symm hne)) p]
  by_cases hU0 : U = 0
  · have hsum_eq : ∑ x ∈ J, (u x + v x) ^ p = ∑ x ∈ J, (v x) ^ p :=
      Finset.sum_congr rfl fun x hx => by simp [hzero_of_sum0 u hu hU0 x hx]
    rw [hsum_eq, hU0, zero_add]
  · by_cases hV0 : V = 0
    · have hsum_eq : ∑ x ∈ J, (u x + v x) ^ p = ∑ x ∈ J, (u x) ^ p :=
        Finset.sum_congr rfl fun x hx => by simp [hzero_of_sum0 v hv hV0 x hx]
      rw [hsum_eq, hV0, add_zero]
    · have hU_pos : 0 < U := lt_of_le_of_ne hU_nn (Ne.symm hU0)
      have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
      set M : ℝ := U + V
      have hM_pos : 0 < M := add_pos hU_pos hV_pos
      set t : ℝ := U / M
      have ht_nn : 0 ≤ t := (div_pos hU_pos hM_pos).le
      have h1mt_nn : 0 ≤ 1 - t := sub_nonneg.mpr ((div_lt_one hM_pos).mpr (by linarith)).le
      have hUp : ∑ x ∈ J, (u x / U) ^ p = 1 := by
        have hsum_U : ∑ x ∈ J, (u x) ^ p = U ^ p := by
          dsimp [U]; rw [← Real.rpow_mul (Finset.sum_nonneg fun x hx => Real.rpow_nonneg (hu x hx) p),
            one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        have hrew : ∑ x ∈ J, (u x / U) ^ p = (∑ x ∈ J, (u x) ^ p) / U ^ p := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x hx => Real.div_rpow (hu x hx) hU_pos.le p
        rw [hrew, hsum_U, div_self (Real.rpow_pos_of_pos hU_pos p).ne']
      have hVp : ∑ x ∈ J, (v x / V) ^ p = 1 := by
        have hsum_V : ∑ x ∈ J, (v x) ^ p = V ^ p := by
          dsimp [V]; rw [← Real.rpow_mul (Finset.sum_nonneg fun x hx => Real.rpow_nonneg (hv x hx) p),
            one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        have hrew : ∑ x ∈ J, (v x / V) ^ p = (∑ x ∈ J, (v x) ^ p) / V ^ p := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x hx => Real.div_rpow (hv x hx) hV_pos.le p
        rw [hrew, hsum_V, div_self (Real.rpow_pos_of_pos hV_pos p).ne']
      have hpt : ∀ x ∈ J, ((u x + v x) / M) ^ p ≤ t * (u x / U) ^ p + (1 - t) * (v x / V) ^ p := fun x hx => by
        have hcomb : t * (u x / U) + (1 - t) * (v x / V) = (u x + v x) / M := by
          have h1mt : 1 - t = V / M := by dsimp [t, M]; field_simp [hM_pos.ne']; ring
          rw [h1mt]; dsimp [t]; field_simp [hM_pos.ne', hU_pos.ne', hV_pos.ne']
        simpa [smul_eq_mul, hcomb] using (convexOn_rpow hp).2
          (Set.mem_Ici.mpr (div_nonneg (hu x hx) hU_pos.le))
          (Set.mem_Ici.mpr (div_nonneg (hv x hx) hV_pos.le)) ht_nn h1mt_nn (by ring : t + (1 - t) = 1)
      have hdiv_le : ∑ x ∈ J, ((u x + v x) / M) ^ p ≤ 1 := by
        calc ∑ x ∈ J, ((u x + v x) / M) ^ p
            ≤ ∑ x ∈ J, (t * (u x / U) ^ p + (1 - t) * (v x / V) ^ p) := Finset.sum_le_sum hpt
          _ = t * ∑ x ∈ J, (u x / U) ^ p + (1 - t) * ∑ x ∈ J, (v x / V) ^ p := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = 1 := by rw [hUp, hVp]; ring
      have hMp_le : ∑ x ∈ J, (u x + v x) ^ p ≤ M ^ p := by
        have hrew : ∑ x ∈ J, ((u x + v x) / M) ^ p = (∑ x ∈ J, (u x + v x) ^ p) / M ^ p := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun x hx => Real.div_rpow (add_nonneg (hu x hx) (hv x hx)) hM_pos.le p
        rw [hrew, div_le_one (Real.rpow_pos_of_pos hM_pos p)] at hdiv_le
        exact hdiv_le
      calc (∑ x ∈ J, (u x + v x) ^ p) ^ (1 / p)
          ≤ (M ^ p) ^ (1 / p) := Real.rpow_le_rpow
            (Finset.sum_nonneg fun x hx => Real.rpow_nonneg (add_nonneg (hu x hx) (hv x hx)) p) hMp_le (by positivity)
        _ = M := by rw [← Real.rpow_mul hM_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

theorem finset_lp_minkowski_sum {ι α : Type*} (I : Finset ι) (J : Finset α)
    (f : ι → α → ℝ) (p : ℝ) (hp : 1 ≤ p) (hf : ∀ i ∈ I, ∀ x ∈ J, 0 ≤ f i x) :
    (∑ x ∈ J, (∑ i ∈ I, f i x) ^ p) ^ (1 / p) ≤
      ∑ i ∈ I, (∑ x ∈ J, (f i x) ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Real.zero_rpow hp_pos.ne', Finset.sum_const_zero,
      Real.zero_rpow (div_pos zero_lt_one hp_pos).ne', le_refl]
  | @insert a s ha ih =>
    have hmink := finset_lp_minkowski_add J (f a) (fun x => ∑ i ∈ s, f i x) p hp
      (fun x hx => hf a (Finset.mem_insert_self _ _) x hx)
      (fun x hx => Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi) x hx)
    have hrew : (∑ x ∈ J, (∑ i ∈ insert a s, f i x) ^ p) ^ (1 / p) =
        (∑ x ∈ J, (f a x + ∑ i ∈ s, f i x) ^ p) ^ (1 / p) := by simp_rw [Finset.sum_insert ha]
    rw [hrew, Finset.sum_insert ha]
    exact hmink.trans (add_le_add le_rfl (ih fun i hi x hx => hf i (Finset.mem_insert_of_mem hi) x hx))

end
end PostTaoBridge.SliceLpRatioCancellation

/- APAF Bioinformatics | SliceLpRatioCancellation.lean | Approved | 2026-12-09 -/
