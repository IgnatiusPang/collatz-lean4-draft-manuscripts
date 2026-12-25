/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import CollatzAnalytic.KrasikovProfiniteFarkasBase
import CollatzAnalytic.KrasikovPowerMeanCappedEscapeAndP3MartingaleCore

/-!
# Profinite Variational Continuity, Weighted Hölder, & IVT Phase Boundary

Supports `KrasikovProfiniteVariationalAndThreadCore` (`#645`) with `0` axioms (`sorryAx`-free,
`Lean.ofReduceBool`-free, zero `maxHeartbeats` overrides; `collatz_conjecture_closed = false`):

1. **Uniform upper bound & weighted Hölder interpolation:**
   `dualCP_le_of_le_one`, `klLiftIter_le_p_mul_lam_pow`, and
   `F_p(s₁) ≤ (p * λ_p(s₀))^(1 - θ) * F_p(s₂)^θ` for `0 < s₀ < s₁ < s₂`, `θ = (s₁ - s₀) / (s₂ - s₀)`.
2. **Full continuity, positivity dichotomy, & IVT phase-boundary existence:**
   `ContinuousOn (fun s => feketeKrasikovFloor p s * kirchhoffLamP p s) (Set.Ioi 0)`,
   `ContinuousOn (feketeKrasikovFloor p) (Set.Ioi 0)`,
   `(∃ s₁ > 0, 0 < F_p s₁) ↔ (∀ s > 0, 0 < F_p s)`, and the IVT dichotomy on `(0, 1)`.
-/

namespace CollatzAnalytic.KrasikovProfiniteContinuityBase

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovRealDualReachBridgeBase
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovFeketeSpectralCollapseCore
open CollatzAnalytic.KrasikovPowerMeanCappedEscapeAndP3MartingaleCore
open CollatzAnalytic.KrasikovBellmanSpectralEquivBase
open CollatzAnalytic.KrasikovBellmanStageOneReachesSeedCore
open CollatzAnalytic.KrasikovProfiniteFarkasBase

/-! ## 1. Uniform Upper Bound & Weighted Hölder Interpolation -/

lemma oddChildModP_injOn_coprime {p : ℕ} {c : ℤ} {k : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 2 ≤ k)
    {u₁ u₂ : ℕ} (hu₁ : u₁ ∈ coprimeModP p (k - 1)) (hu₂ : u₂ ∈ coprimeModP p (k - 1))
    (heq : oddChildModP p c k u₁ = oddChildModP p c k u₂) : u₁ = u₂ := by
  have h1 := oddChildModP_cast_eq c hp u₁ (k := k)
  have h2 := oddChildModP_cast_eq c hp u₂ (k := k)
  have h2k : (2 : ℤ) * (((p ^ k + 1) / 2 : ℕ) : ℤ) = ((p ^ k : ℕ) : ℤ) + 1 := by
    exact_mod_cast two_mul_inv2_pow_p hp_odd (k := k)
  have hmod1 : (2 : ℤ) * (oddChildModP p c k u₁ : ℤ) ≡
      (p : ℤ) * (u₁ : ℤ) + c [ZMOD ((p ^ k : ℕ) : ℤ)] := by
    have ha : (oddChildModP p c k u₁ : ℤ) ≡
        ((p : ℤ) * (u₁ : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
      rw [h1]; exact Int.mod_modEq _ _
    refine (ha.mul_left 2).trans ?_
    rw [show (2 : ℤ) * (((p : ℤ) * (u₁ : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) =
        ((p : ℤ) * (u₁ : ℤ) + c) * ((p ^ k : ℕ) : ℤ) + ((p : ℤ) * (u₁ : ℤ) + c) by
      rw [mul_left_comm, h2k]; ring]
    rw [Int.modEq_iff_dvd]; exact ⟨-((p : ℤ) * (u₁ : ℤ) + c), by ring⟩
  have hmod2 : (2 : ℤ) * (oddChildModP p c k u₂ : ℤ) ≡
      (p : ℤ) * (u₂ : ℤ) + c [ZMOD ((p ^ k : ℕ) : ℤ)] := by
    have ha : (oddChildModP p c k u₂ : ℤ) ≡
        ((p : ℤ) * (u₂ : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
      rw [h2]; exact Int.mod_modEq _ _
    refine (ha.mul_left 2).trans ?_
    rw [show (2 : ℤ) * (((p : ℤ) * (u₂ : ℤ) + c) * (((p ^ k + 1) / 2 : ℕ) : ℤ)) =
        ((p : ℤ) * (u₂ : ℤ) + c) * ((p ^ k : ℕ) : ℤ) + ((p : ℤ) * (u₂ : ℤ) + c) by
      rw [mul_left_comm, h2k]; ring]
    rw [Int.modEq_iff_dvd]; exact ⟨-((p : ℤ) * (u₂ : ℤ) + c), by ring⟩
  have hdiff : ((p ^ k : ℕ) : ℤ) ∣ (p : ℤ) * ((u₁ : ℤ) - (u₂ : ℤ)) := by
    have hcng := hmod1.symm.trans ((by rw [heq] : (2 : ℤ) * (oddChildModP p c k u₁ : ℤ) ≡
      (2 : ℤ) * (oddChildModP p c k u₂ : ℤ) [ZMOD ((p ^ k : ℕ) : ℤ)]).trans hmod2)
    simpa [show ((p : ℤ) * (u₂ : ℤ) + c) - ((p : ℤ) * (u₁ : ℤ) + c) =
      -((p : ℤ) * ((u₁ : ℤ) - (u₂ : ℤ))) by ring] using (Int.modEq_iff_dvd.mp hcng).neg_right
  have hp_pow : ((p ^ k : ℕ) : ℤ) = (p : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ) := by
    exact_mod_cast (by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)] :
      p ^ k = p * p ^ (k - 1))
  rw [hp_pow] at hdiff
  have hdvd_sub : ((p ^ (k - 1) : ℕ) : ℤ) ∣ ((u₁ : ℤ) - (u₂ : ℤ)) :=
    (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)).mp hdiff
  have hlt1 : (u₁ : ℤ) < ((p ^ (k - 1) : ℕ) : ℤ) := by exact_mod_cast (coprimeModP_mem_iff.mp hu₁).1
  have hlt2 : (u₂ : ℤ) < ((p ^ (k - 1) : ℕ) : ℤ) := by exact_mod_cast (coprimeModP_mem_iff.mp hu₂).1
  rcases hdvd_sub with ⟨q, hq⟩
  have hq0 : q = 0 := by nlinarith
  have : (u₁ : ℤ) = (u₂ : ℤ) := by rw [hq0, mul_zero] at hq; linarith
  exact_mod_cast this

lemma dualCP_le_of_le_one {p : ℕ} {c : ℤ} {k : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 2 ≤ k)
    {f : ℕ → ℝ} (hf_le : ∀ u ∈ coprimeModP p (k - 1), f u ≤ 1) (s : ℕ) :
    dualCP p c k f s ≤ 1 := by
  unfold dualCP
  by_cases hex : ∃ u ∈ coprimeModP p (k - 1), oddChildModP p c k u = s
  · rcases hex with ⟨u₀, hu₀, rfl⟩
    rw [Finset.sum_eq_single u₀]
    · simp [hf_le u₀ hu₀]
    · intro u hu hne; split_ifs with h
      · exact absurd (oddChildModP_injOn_coprime hp hp_odd hk hu hu₀ h) hne
      · rfl
    · intro hnot; exact absurd hu₀ hnot
  · push Not at hex
    have h0 : ∑ r₀ ∈ coprimeModP p (k - 1),
        (if oddChildModP p c k r₀ = s then f r₀ else 0) = 0 :=
      Finset.sum_eq_zero fun r₀ hr₀ => by simp [hex r₀ hr₀]
    linarith

lemma geom_range_sum_eq (q : ℝ) (hq : q ≠ 1) (D : ℕ) :
    ∑ j ∈ Finset.range D, q ^ j = (1 - q ^ D) / (1 - q) := by
  induction D with
  | zero => simp
  | succ D ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
      field_simp [h1]; ring

lemma klCycleSum_le_p_mul_lam_of_le_one {p : ℕ} {c : ℤ} {k : ℕ} {s : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 2 ≤ k) (hs : 0 < s)
    {f : ℕ → ℝ} (hf_le : ∀ u ∈ coprimeModP p (k - 1), f u ≤ 1) (r : ℕ) :
    klCycleSum p c k s f r ≤ (p : ℝ) * kirchhoffLamP p s := by
  set D := Nat.totient (p ^ k)
  set q : ℝ := (2 : ℝ) ^ (-s)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hD_pos : 1 ≤ D := Nat.totient_pos.mpr (pow_pos hp.pos k)
  have hqD_eq : q ^ D = (2 : ℝ) ^ (-((D : ℕ) : ℝ) * s) := by
    dsimp [q]; rw [← Real.rpow_natCast ((2 : ℝ) ^ (-s)) D, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  have hqD_lt1 : q ^ D < 1 := pow_lt_one₀ hq_pos.le hq_lt1 (by omega)
  have hinv_pos : 0 < 1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * s) := by rw [← hqD_eq]; linarith
  have hsum_le : ∑ j ∈ Finset.range D,
        (2 : ℝ) ^ (-((j : ℕ) : ℝ) * s) * ((p : ℝ) / 2) ^ s * dualCP p c k f (mul2PowP p k j r) ≤
      ((p : ℝ) / 2) ^ s * ∑ j ∈ Finset.range D, q ^ j := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
    have hj_eq : q ^ j = (2 : ℝ) ^ (-((j : ℕ) : ℝ) * s) := by
      dsimp [q]; rw [← Real.rpow_natCast ((2 : ℝ) ^ (-s)) j, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have hd := dualCP_le_of_le_one (c := c) hp hp_odd hk hf_le (mul2PowP p k j r)
    rw [hj_eq]
    calc _ ≤ (2 : ℝ) ^ (-((j : ℕ) : ℝ) * s) * ((p : ℝ) / 2) ^ s * 1 :=
          mul_le_mul_of_nonneg_left hd
            (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _))
      _ = _ := by ring
  unfold klCycleSum
  calc (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * s))⁻¹ * _
      ≤ (1 - q ^ D)⁻¹ * (((p : ℝ) / 2) ^ s * ∑ j ∈ Finset.range D, q ^ j) := by
          rw [hqD_eq]; exact mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hinv_pos.le)
    _ = ((p : ℝ) / 2) ^ s / (1 - q) := by
          rw [geom_range_sum_eq q hq_lt1.ne D]
          field_simp [(by linarith : 1 - q ^ D ≠ 0), (by linarith : 1 - q ≠ 0)]
    _ = (p : ℝ) * kirchhoffLamP p s := by
          unfold kirchhoffLamP
          have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
          have h2s_gt1 : (1 : ℝ) < (2 : ℝ) ^ s := Real.one_lt_rpow (by norm_num) hs
          have hq_inv : q = ((2 : ℝ) ^ s)⁻¹ := by dsimp [q]; exact Real.rpow_neg (by norm_num) s
          have hp_div : ((p : ℝ) / 2) ^ s = (p : ℝ) ^ s / (2 : ℝ) ^ s :=
            Real.div_rpow (by exact_mod_cast hp.pos.le) (by norm_num) s
          have hps : (p : ℝ) * (p : ℝ) ^ (s - 1) = (p : ℝ) ^ s := by
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
            calc (p : ℝ) * (p : ℝ) ^ (s - 1)
                = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (s - 1) := by rw [Real.rpow_one]
              _ = (p : ℝ) ^ (1 + (s - 1)) := (Real.rpow_add hp_pos 1 (s - 1)).symm
              _ = (p : ℝ) ^ s := by congr 1; ring
          rw [hq_inv, hp_div]
          field_simp [h2s_pos.ne', (by linarith : (2 : ℝ) ^ s - 1 ≠ 0)]
          rw [← hps]

theorem klLiftIter_le_p_mul_lam_pow {p : ℕ} {c : ℤ} {s : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hs : 0 < s) :
    ∀ (M r : ℕ), klLiftIter p c s 1 (fun _ => 1) M r ≤ ((p : ℝ) * kirchhoffLamP p s) ^ M
  | 0, _ => by simp [klLiftIter]
  | M + 1, r => by
      have ih := klLiftIter_le_p_mul_lam_pow (c := c) hp hp_odd hs M
      have hC_pos : 0 < (p : ℝ) * kirchhoffLamP p s :=
        mul_pos (by exact_mod_cast hp.pos) (kirchhoffLamP_pos hp hs)
      have hstep : klCycleSum p c (1 + M + 1) s
          (fun u => klLiftIter p c s 1 (fun _ => 1) M u / ((p : ℝ) * kirchhoffLamP p s) ^ M) r ≤
          (p : ℝ) * kirchhoffLamP p s :=
        klCycleSum_le_p_mul_lam_of_le_one hp hp_odd (by omega) hs
          (fun u _ => (div_le_one (pow_pos hC_pos M)).mpr (ih u)) r
      rw [show (fun u => klLiftIter p c s 1 (fun _ => 1) M u / ((p : ℝ) * kirchhoffLamP p s) ^ M) =
        fun u => (((p : ℝ) * kirchhoffLamP p s) ^ M)⁻¹ * klLiftIter p c s 1 (fun _ => 1) M u by
          ext u; ring, klCycleSum_const_mul] at hstep
      have hm := mul_le_mul_of_nonneg_left hstep (pow_nonneg hC_pos.le M)
      rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hC_pos M).ne', one_mul, ← pow_succ] at hm
      exact hm

private lemma weighted_holder_finset {ι : Type*} (S : Finset ι) {w₁ w₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hsum : w₁ + w₂ = 1)
    {a b : ι → ℝ} (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i) :
    ∑ i ∈ S, (a i) ^ w₁ * (b i) ^ w₂ ≤ (∑ i ∈ S, a i) ^ w₁ * (∑ i ∈ S, b i) ^ w₂ := by
  set A : ℝ := ∑ i ∈ S, a i
  set B : ℝ := ∑ i ∈ S, b i
  have hA_nn : 0 ≤ A := Finset.sum_nonneg ha
  have hB_nn : 0 ≤ B := Finset.sum_nonneg hb
  by_cases hA0 : A = 0
  · have ha0 : ∀ i ∈ S, a i = 0 := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hA0
    have hlhs : ∑ i ∈ S, (a i) ^ w₁ * (b i) ^ w₂ = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [ha0 i hi, Real.zero_rpow hw₁.ne', zero_mul]
    rw [hlhs, hA0, Real.zero_rpow hw₁.ne', zero_mul]
  · by_cases hB0 : B = 0
    · have hb0 : ∀ i ∈ S, b i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hb).mp hB0
      have hlhs : ∑ i ∈ S, (a i) ^ w₁ * (b i) ^ w₂ = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hb0 i hi, Real.zero_rpow hw₂.ne', mul_zero]
      rw [hlhs, hB0, Real.zero_rpow hw₂.ne', mul_zero]
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
      have hstep : ∑ i ∈ S, (a i / A) ^ w₁ * (b i / B) ^ w₂ ≤ 1 := by
        calc _ ≤ ∑ i ∈ S, (w₁ * (a i / A) + w₂ * (b i / B)) :=
                Finset.sum_le_sum fun i hi =>
                  Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le
                    (div_nonneg (ha i hi) hA_pos.le) (div_nonneg (hb i hi) hB_pos.le) hsum
          _ = w₁ * (∑ i ∈ S, a i / A) + w₂ * (∑ i ∈ S, b i / B) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = w₁ * (A / A) + w₂ * (B / B) := by rw [← Finset.sum_div, ← Finset.sum_div]
          _ = 1 := by rw [div_self hA_pos.ne', div_self hB_pos.ne']; linarith
      have hm := mul_le_mul_of_nonneg_left hstep
        (mul_nonneg (Real.rpow_nonneg hA_pos.le w₁) (Real.rpow_nonneg hB_pos.le w₂))
      rw [mul_one, Finset.mul_sum] at hm
      refine (Finset.sum_congr rfl fun i hi => ?_).symm.trans_le hm
      rw [Real.div_rpow (ha i hi) hA_pos.le, Real.div_rpow (hb i hi) hB_pos.le]
      field_simp [(Real.rpow_pos_of_pos hA_pos w₁).ne', (Real.rpow_pos_of_pos hB_pos w₂).ne']

private lemma one_sub_geom_holder {a b w₁ w₂ : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hsum : w₁ + w₂ = 1) :
    (1 - a ^ w₁ * b ^ w₂)⁻¹ ≤ (1 - a)⁻¹ ^ w₁ * (1 - b)⁻¹ ^ w₂ := by
  have h1 := Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le ha0 hb0 hsum
  have h2 := Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le
    (by linarith : 0 ≤ 1 - a) (by linarith : 0 ≤ 1 - b) hsum
  have hprod_le : (1 - a) ^ w₁ * (1 - b) ^ w₂ ≤ 1 - a ^ w₁ * b ^ w₂ := by linarith
  have hpos : 0 < (1 - a) ^ w₁ * (1 - b) ^ w₂ :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) w₁) (Real.rpow_pos_of_pos (by linarith) w₂)
  calc (1 - a ^ w₁ * b ^ w₂)⁻¹
      ≤ ((1 - a) ^ w₁ * (1 - b) ^ w₂)⁻¹ := inv_anti₀ hpos hprod_le
    _ = ((1 - a) ^ w₁)⁻¹ * ((1 - b) ^ w₂)⁻¹ := mul_inv _ _
    _ = (1 - a)⁻¹ ^ w₁ * (1 - b)⁻¹ ^ w₂ := by
          rw [Real.inv_rpow (by linarith), Real.inv_rpow (by linarith)]

lemma klCycleSum_weighted_holder {p : ℕ} {c : ℤ} {k : ℕ} {s₀ s₂ θ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 2 ≤ k)
    (hs₀ : 0 < s₀) (hs₂ : 0 < s₂) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {f₀ f₁ f₂ : ℕ → ℝ}
    (hf₀_nn : ∀ u ∈ coprimeModP p (k - 1), 0 ≤ f₀ u)
    (hf₁_nn : ∀ u ∈ coprimeModP p (k - 1), 0 ≤ f₁ u)
    (hf₂_nn : ∀ u ∈ coprimeModP p (k - 1), 0 ≤ f₂ u)
    (hpt_f : ∀ u ∈ coprimeModP p (k - 1), f₁ u ≤ f₀ u ^ (1 - θ) * f₂ u ^ θ) (r : ℕ) :
    klCycleSum p c k ((1 - θ) * s₀ + θ * s₂) f₁ r ≤
      klCycleSum p c k s₀ f₀ r ^ (1 - θ) * klCycleSum p c k s₂ f₂ r ^ θ := by
  set w₁ : ℝ := 1 - θ
  set w₂ : ℝ := θ
  set s₁ : ℝ := w₁ * s₀ + w₂ * s₂
  have hw₁ : 0 < w₁ := by dsimp [w₁]; linarith
  have hsum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; ring
  set D := Nat.totient (p ^ k)
  have hD_pos : 1 ≤ D := Nat.totient_pos.mpr (pow_pos hp.pos k)
  have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hs₁ : 0 < s₁ := by dsimp [s₁]; nlinarith
  set a : ℝ := (2 : ℝ) ^ (-((D : ℕ) : ℝ) * s₀)
  set b : ℝ := (2 : ℝ) ^ (-((D : ℕ) : ℝ) * s₂)
  have ha0 : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
  have hb0 : 0 ≤ b := Real.rpow_nonneg (by norm_num) _
  have ha1 : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)
  have hb1 : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)
  have hab_eq : a ^ w₁ * b ^ w₂ = (2 : ℝ) ^ (-((D : ℕ) : ℝ) * s₁) := by
    dsimp [a, b, s₁]
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; ring
  have hinv_le : (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * s₁))⁻¹ ≤ (1 - a)⁻¹ ^ w₁ * (1 - b)⁻¹ ^ w₂ := by
    rw [← hab_eq]; exact one_sub_geom_holder ha0 ha1 hb0 hb1 hw₁ hθ0 hsum
  have hdual_h : ∀ s : ℕ, dualCP p c k f₁ s ≤ dualCP p c k f₀ s ^ w₁ * dualCP p c k f₂ s ^ w₂ := by
    intro s
    by_cases hex : ∃ u ∈ coprimeModP p (k - 1), oddChildModP p c k u = s
    · rcases hex with ⟨u₀, hu₀, rfl⟩
      have heq : ∀ f : ℕ → ℝ, dualCP p c k f (oddChildModP p c k u₀) = f u₀ := fun f => by
        unfold dualCP; rw [Finset.sum_eq_single u₀]
        · simp
        · intro u hu hne; split_ifs with h
          · exact absurd (oddChildModP_injOn_coprime hp hp_odd hk hu hu₀ h) hne
          · rfl
        · intro hnot; exact absurd hu₀ hnot
      rw [heq f₁, heq f₀, heq f₂]; exact hpt_f u₀ hu₀
    · push Not at hex
      have h0 : dualCP p c k f₁ s = 0 := Finset.sum_eq_zero fun u hu => by simp [hex u hu]
      rw [h0]
      exact mul_nonneg (Real.rpow_nonneg (dualCP_nonneg hf₀_nn s) _)
        (Real.rpow_nonneg (dualCP_nonneg hf₂_nn s) _)
  let t0 : ℕ → ℝ := fun j =>
    (2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₀) * ((p : ℝ) / 2) ^ s₀ * dualCP p c k f₀ (mul2PowP p k j r)
  let t2 : ℕ → ℝ := fun j =>
    (2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₂) * ((p : ℝ) / 2) ^ s₂ * dualCP p c k f₂ (mul2PowP p k j r)
  have ht0_nn : ∀ j ∈ Finset.range D, 0 ≤ t0 j := fun j _ =>
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _))
      (dualCP_nonneg hf₀_nn _)
  have ht2_nn : ∀ j ∈ Finset.range D, 0 ≤ t2 j := fun j _ =>
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _))
      (dualCP_nonneg hf₂_nn _)
  have hsum_h : ∑ j ∈ Finset.range D,
        (2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₁) * ((p : ℝ) / 2) ^ s₁ *
          dualCP p c k f₁ (mul2PowP p k j r) ≤
      (∑ j ∈ Finset.range D, t0 j) ^ w₁ * (∑ j ∈ Finset.range D, t2 j) ^ w₂ := by
    refine (Finset.sum_le_sum fun j _ => ?_).trans
      (weighted_holder_finset (Finset.range D) hw₁ hθ0 hsum ht0_nn ht2_nn)
    have hwt1 : (2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₁) =
        ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₀)) ^ w₁ * ((2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₂)) ^ w₂ := by
      dsimp [s₁]
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; ring
    have hwt2 : ((p : ℝ) / 2) ^ s₁ =
        (((p : ℝ) / 2) ^ s₀) ^ w₁ * (((p : ℝ) / 2) ^ s₂) ^ w₂ := by
      dsimp [s₁]
      have hp2_pos : (0 : ℝ) < (p : ℝ) / 2 := div_pos (by exact_mod_cast hp.pos) (by norm_num)
      have hp2 : (0 : ℝ) ≤ (p : ℝ) / 2 := hp2_pos.le
      rw [← Real.rpow_mul hp2, ← Real.rpow_mul hp2, ← Real.rpow_add hp2_pos]
      congr 1; ring
    calc _ ≤ (2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₁) * ((p : ℝ) / 2) ^ s₁ *
              (dualCP p c k f₀ (mul2PowP p k j r) ^ w₁ *
                dualCP p c k f₂ (mul2PowP p k j r) ^ w₂) :=
            mul_le_mul_of_nonneg_left (hdual_h _)
              (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _))
      _ = (t0 j) ^ w₁ * (t2 j) ^ w₂ := by
            dsimp [t0, t2]; rw [hwt1, hwt2]
            rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
                  (Real.rpow_nonneg (by positivity) _)) (dualCP_nonneg hf₀_nn _),
                Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _),
                Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
                  (Real.rpow_nonneg (by positivity) _)) (dualCP_nonneg hf₂_nn _),
                Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _)]
            ring
  have hS1_nn : 0 ≤ ∑ j ∈ Finset.range D,
      (2 : ℝ) ^ (-((j : ℕ) : ℝ) * s₁) * ((p : ℝ) / 2) ^ s₁ *
        dualCP p c k f₁ (mul2PowP p k j r) :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _))
        (dualCP_nonneg hf₁_nn _)
  unfold klCycleSum
  calc (1 - (2 : ℝ) ^ (-((D : ℕ) : ℝ) * s₁))⁻¹ * _
      ≤ ((1 - a)⁻¹ ^ w₁ * (1 - b)⁻¹ ^ w₂) *
          ((∑ j ∈ Finset.range D, t0 j) ^ w₁ * (∑ j ∈ Finset.range D, t2 j) ^ w₂) :=
          mul_le_mul hinv_le hsum_h hS1_nn
            (mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr (by linarith)) _)
              (Real.rpow_nonneg (inv_nonneg.mpr (by linarith)) _))
    _ = ((1 - a)⁻¹ * ∑ j ∈ Finset.range D, t0 j) ^ w₁ *
          ((1 - b)⁻¹ * ∑ j ∈ Finset.range D, t2 j) ^ w₂ := by
          rw [Real.mul_rpow (inv_nonneg.mpr (by linarith)) (Finset.sum_nonneg ht0_nn),
              Real.mul_rpow (inv_nonneg.mpr (by linarith)) (Finset.sum_nonneg ht2_nn)]
          ring

theorem klLiftIter_weighted_holder {p : ℕ} {c : ℤ} {s₀ s₂ θ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hs₀ : 0 < s₀) (hs₂ : 0 < s₂) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∀ (M r : ℕ), r ∈ coprimeModP p (1 + M) →
      klLiftIter p c ((1 - θ) * s₀ + θ * s₂) 1 (fun _ => 1) M r ≤
        klLiftIter p c s₀ 1 (fun _ => 1) M r ^ (1 - θ) *
          klLiftIter p c s₂ 1 (fun _ => 1) M r ^ θ
  | 0, _, _ => by simp [klLiftIter]
  | M + 1, r, _ => by
      have ih := klLiftIter_weighted_holder (c := c) hp hp_odd hs₀ hs₂ hθ0 hθ1 M
      have hs₁ : 0 < (1 - θ) * s₀ + θ * s₂ := by nlinarith
      exact klCycleSum_weighted_holder (c := c) (k := 1 + M + 1) hp hp_odd (by omega)
        hs₀ hs₂ hθ0 hθ1
        (fun u hu => klLiftIter_nonneg_on hp hs₀ (fun _ _ => zero_le_one) M u
          (by simpa [show 1 + M + 1 - 1 = 1 + M by omega] using hu))
        (fun u hu => klLiftIter_nonneg_on hp hs₁ (fun _ _ => zero_le_one) M u
          (by simpa [show 1 + M + 1 - 1 = 1 + M by omega] using hu))
        (fun u hu => klLiftIter_nonneg_on hp hs₂ (fun _ _ => zero_le_one) M u
          (by simpa [show 1 + M + 1 - 1 = 1 + M by omega] using hu))
        (fun u hu => ih u (by simpa [show 1 + M + 1 - 1 = 1 + M by omega] using hu)) r

theorem fekete_mul_lam_holder_bound {p : ℕ} {s₀ s₁ s₂ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hs₀ : 0 < s₀) (h01 : s₀ < s₁) (h12 : s₁ < s₂) :
    let θ := (s₁ - s₀) / (s₂ - s₀)
    feketeKrasikovFloor p s₁ * kirchhoffLamP p s₁ ≤
      ((p : ℝ) * kirchhoffLamP p s₀) ^ (1 - θ) *
        (feketeKrasikovFloor p s₂ * kirchhoffLamP p s₂) ^ θ := by
  intro θ
  have hs₁ : 0 < s₁ := lt_trans hs₀ h01
  have hs₂ : 0 < s₂ := lt_trans hs₁ h12
  have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hs1_eq : (1 - θ) * s₀ + θ * s₂ = s₁ := by
    dsimp [θ]; field_simp [(by linarith : s₂ - s₀ ≠ 0)]; ring
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun h => by
    have := hp.two_le; have := Int.le_of_dvd one_pos h; omega
  have hlam0_pos := kirchhoffLamP_pos hp hs₀
  have hlam1_pos := kirchhoffLamP_pos hp hs₁
  have hlam2_pos := kirchhoffLamP_pos hp hs₂
  have hC0_pos : 0 < (p : ℝ) * kirchhoffLamP p s₀ := mul_pos (by exact_mod_cast hp.pos) hlam0_pos
  have hM_le : ∀ M : ℕ, 1 ≤ M →
      (minSyracuseDensity p 1 s₁ M) ^ ((1 : ℝ) / (M : ℝ)) * kirchhoffLamP p s₁ ≤
        ((p : ℝ) * kirchhoffLamP p s₀) ^ (1 - θ) *
          (minSyracuseDensity p 1 s₂ M ^ ((1 : ℝ) / (M : ℝ)) * kirchhoffLamP p s₂) ^ θ := by
    intro M hM
    have hne := coprimeModP_nonempty hp (by omega : 1 ≤ 1 + M)
    obtain ⟨r, hr, hreq⟩ := Finset.exists_mem_eq_inf' hne (normalizedSyracuseDensity p 1 s₂ M)
    have hmin2 : minSyracuseDensity p 1 s₂ M = normalizedSyracuseDensity p 1 s₂ M r := by
      rw [minSyracuseDensity_eq_inf' hp, hreq]
    have hhold := klLiftIter_weighted_holder (c := 1) hp hp_odd hs₀ hs₂ hθ0 hθ1 M r hr
    rw [hs1_eq] at hhold
    have hub0 := klLiftIter_le_p_mul_lam_pow (c := 1) hp hp_odd hs₀ M r
    have hmin1_le : minSyracuseDensity p 1 s₁ M * (kirchhoffLamP p s₁) ^ M ≤
        klLiftIter p 1 s₁ 1 (fun _ => 1) M r := by
      have hm := minSyracuseDensity_le hp (c := 1) (α := s₁) (M := M) hr
      unfold normalizedSyracuseDensity at hm
      exact (le_div_iff₀ (pow_pos hlam1_pos M)).mp hm
    have hg2_eq : klLiftIter p 1 s₂ 1 (fun _ => 1) M r =
        minSyracuseDensity p 1 s₂ M * (kirchhoffLamP p s₂) ^ M := by
      rw [hmin2]; unfold normalizedSyracuseDensity; field_simp [(pow_pos hlam2_pos M).ne']
    have hchain : minSyracuseDensity p 1 s₁ M * (kirchhoffLamP p s₁) ^ M ≤
        (((p : ℝ) * kirchhoffLamP p s₀) ^ M) ^ (1 - θ) *
          (minSyracuseDensity p 1 s₂ M * (kirchhoffLamP p s₂) ^ M) ^ θ := by
      refine hmin1_le.trans (hhold.trans ?_)
      rw [hg2_eq]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (klLiftIter_nonneg_on hp hs₀ (fun _ _ => zero_le_one) M r hr) hub0
          (by linarith))
        (Real.rpow_nonneg (mul_nonneg (minSyracuseDensity_nonneg hp hs₂) (pow_nonneg hlam2_pos.le M)) _)
    have hpow := Real.rpow_le_rpow
      (mul_nonneg (minSyracuseDensity_nonneg hp hs₁) (pow_nonneg hlam1_pos.le M))
      hchain (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
    have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    rw [Real.mul_rpow (minSyracuseDensity_nonneg hp hs₁) (pow_nonneg hlam1_pos.le M),
        ← Real.rpow_natCast (kirchhoffLamP p s₁) M, ← Real.rpow_mul hlam1_pos.le,
        mul_one_div_cancel hMne, Real.rpow_one,
        Real.mul_rpow (Real.rpow_nonneg (pow_nonneg hC0_pos.le M) _)
          (Real.rpow_nonneg (mul_nonneg (minSyracuseDensity_nonneg hp hs₂) (pow_nonneg hlam2_pos.le M)) _),
        ← Real.rpow_mul (pow_nonneg hC0_pos.le M), ← Real.rpow_natCast ((p : ℝ) * kirchhoffLamP p s₀) M,
        ← Real.rpow_mul hC0_pos.le,
        show (M : ℝ) * ((1 - θ) * (1 / (M : ℝ))) = 1 - θ by field_simp [hMne],
        ← Real.rpow_mul (mul_nonneg (minSyracuseDensity_nonneg hp hs₂) (pow_nonneg hlam2_pos.le M)),
        mul_comm θ (1 / (M : ℝ)),
        Real.rpow_mul (mul_nonneg (minSyracuseDensity_nonneg hp hs₂) (pow_nonneg hlam2_pos.le M)),
        Real.mul_rpow (minSyracuseDensity_nonneg hp hs₂) (pow_nonneg hlam2_pos.le M),
        ← Real.rpow_natCast (kirchhoffLamP p s₂) M, ← Real.rpow_mul hlam2_pos.le,
        mul_one_div_cancel hMne, Real.rpow_one] at hpow
    exact hpow
  have hbdd2 : BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
      (minSyracuseDensity p 1 s₂ M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) := by
    refine ⟨1, ?_⟩; rintro _ ⟨M, rfl⟩
    exact Real.rpow_le_one (minSyracuseDensity_nonneg hp hs₂)
      (minSyracuseDensity_le_one hp hp_odd hc1 hs₂) (by positivity)
  have hsup : feketeKrasikovFloor p s₁ ≤
      (((p : ℝ) * kirchhoffLamP p s₀) ^ (1 - θ) *
        (feketeKrasikovFloor p s₂ * kirchhoffLamP p s₂) ^ θ) / kirchhoffLamP p s₁ := by
    unfold feketeKrasikovFloor
    refine ciSup_le fun M => (le_div_iff₀ hlam1_pos).mpr ?_
    refine (hM_le M.1 M.2).trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hC0_pos.le _))
    exact Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg (minSyracuseDensity_nonneg hp hs₂) _) hlam2_pos.le)
      (mul_le_mul_of_nonneg_right (le_ciSup hbdd2 M) hlam2_pos.le) hθ0.le
  exact (le_div_iff₀ hlam1_pos).mp hsup

/-! ## 2. Full Continuity, Positivity Dichotomy, & IVT Phase Boundary -/

lemma kirchhoffLamP_continuousOn {p : ℕ} (hp : p.Prime) :
    ContinuousOn (kirchhoffLamP p) (Set.Ioi 0) := fun s hs => by
  have hs0 : 0 < s := hs
  refine ContinuousAt.continuousWithinAt ?_
  unfold kirchhoffLamP
  exact ((Real.continuousAt_const_rpow (by exact_mod_cast hp.pos.ne' : (p : ℝ) ≠ 0)).comp
      (continuousAt_id.sub continuousAt_const)).div
    ((Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).sub continuousAt_const)
    (by linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hs0])

theorem fekete_mul_lam_continuousOn {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    ContinuousOn (fun s : ℝ => feketeKrasikovFloor p s * kirchhoffLamP p s) (Set.Ioi 0) := by
  set F : ℝ → ℝ := fun s => feketeKrasikovFloor p s * kirchhoffLamP p s
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun h => by
    have := hp.two_le; have := Int.le_of_dvd one_pos h; omega
  have hF_nn : ∀ s : ℝ, 0 < s → 0 ≤ F s := fun s hs => by
    have hbdd : BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
        minSyracuseDensity p 1 s M.1 ^ ((1 : ℝ) / (M.1 : ℝ))) :=
      ⟨1, by
        rintro _ ⟨M, rfl⟩
        exact Real.rpow_le_one (minSyracuseDensity_nonneg hp hs)
          (minSyracuseDensity_le_one hp hp_odd hc1 hs) (by positivity)⟩
    have hρ_nn : 0 ≤ feketeKrasikovFloor p s :=
      le_trans (Real.rpow_nonneg (minSyracuseDensity_nonneg hp hs) _)
        (le_ciSup hbdd ⟨1, le_rfl⟩)
    exact mul_nonneg hρ_nn (kirchhoffLamP_pos hp hs).le
  intro s hs
  have hs_pos : 0 < s := hs
  -- Direct ε-δ continuity at `s > 0`.
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  -- Lower bound from `#641` LSC of `feketeKrasikovFloor` and continuity of `kirchhoffLamP`.
  have hlow_ev : ∀ᶠ t in 𝓝 s, F s - ε < F t := by
    have hlam_pos := kirchhoffLamP_pos hp hs_pos
    have hlam_c : ContinuousAt (kirchhoffLamP p) s :=
      (kirchhoffLamP_continuousOn hp).continuousAt (Ioi_mem_nhds hs_pos)
    by_cases hFs0 : F s = 0
    · rw [hFs0]
      refine Filter.eventually_of_mem (Ioi_mem_nhds hs_pos) fun t ht => ?_
      linarith [hF_nn t ht]
    · have hFs_pos : 0 < F s := lt_of_le_of_ne (hF_nn s hs_pos) (Ne.symm hFs0)
      have hρ_pos : 0 < feketeKrasikovFloor p s := by
        by_contra hle; push Not at hle; have := mul_nonpos_of_nonpos_of_nonneg hle hlam_pos.le; linarith
      set η : ℝ := min (feketeKrasikovFloor p s / 2) (ε / (4 * kirchhoffLamP p s))
      have hη_pos : 0 < η := lt_min (by linarith) (div_pos hε (by linarith))
      obtain ⟨δ₁, hδ₁, hδ₁_fn⟩ :=
        feketeKrasikovFloor_lowerSemicontinuous hp hp_odd hs_pos (show feketeKrasikovFloor p s - η < feketeKrasikovFloor p s by linarith)
      have hlam_ev : ∀ᶠ t in 𝓝 s, kirchhoffLamP p s - ε / (4 * feketeKrasikovFloor p s) < kirchhoffLamP p t :=
        hlam_c.eventually (lt_mem_nhds (by linarith [div_pos hε (by linarith : 0 < 4 * feketeKrasikovFloor p s)]))
      refine (Filter.eventually_and.mpr ⟨Ioi_mem_nhds hs_pos,
        Filter.eventually_and.mpr ⟨Metric.ball_mem_nhds s hδ₁, hlam_ev⟩⟩).mono ?_
      rintro t ⟨ht_pos, ht_ball, ht_lam⟩
      have hρt : feketeKrasikovFloor p s - η < feketeKrasikovFloor p t :=
        hδ₁_fn t ht_pos (by simpa [Metric.mem_ball, Real.dist_eq] using ht_ball)
      have h1 : (feketeKrasikovFloor p s - η) * kirchhoffLamP p t < F t :=
        mul_lt_mul_of_pos_right hρt (kirchhoffLamP_pos hp ht_pos)
      have hη_le1 : η ≤ ε / (4 * kirchhoffLamP p s) := min_le_right _ _
      have hη_le2 : η ≤ feketeKrasikovFloor p s / 2 := min_le_left _ _
      have h2 : (feketeKrasikovFloor p s - η) * (kirchhoffLamP p s - ε / (4 * feketeKrasikovFloor p s)) ≤
          (feketeKrasikovFloor p s - η) * kirchhoffLamP p t :=
        mul_le_mul_of_nonneg_left ht_lam.le (by linarith)
      have h3 : F s - ε < (feketeKrasikovFloor p s - η) *
          (kirchhoffLamP p s - ε / (4 * feketeKrasikovFloor p s)) := by
        dsimp [F]
        have hm1 : η * kirchhoffLamP p s ≤ ε / 4 := by
          have := mul_le_mul_of_nonneg_right hη_le1 hlam_pos.le
          rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hlam_pos.ne'] at this
        have hm2 : feketeKrasikovFloor p s * (ε / (4 * feketeKrasikovFloor p s)) = ε / 4 := by
          field_simp [hρ_pos.ne']
        have hpos_prod : 0 ≤ η * (ε / (4 * feketeKrasikovFloor p s)) := by positivity
        nlinarith
      linarith
  -- Upper bound: right side via `#643` upper scaling; left side via Hölder interpolation.
  have hup_right : ∀ᶠ t in 𝓝 s, s ≤ t → F t < F s + ε := by
    have hp2_pos : (0 : ℝ) < (p : ℝ) / 2 := div_pos (by exact_mod_cast hp.pos) (by norm_num)
    have hsc_c : ContinuousAt (fun t : ℝ => ((p : ℝ) / 2) ^ (t - s) * F s) s :=
      ((Real.continuousAt_const_rpow hp2_pos.ne').comp
        (continuousAt_id.sub continuousAt_const)).mul continuousAt_const
    have hev := hsc_c.eventually (gt_mem_nhds (show ((p : ℝ) / 2) ^ (s - s) * F s < F s + ε by
      rw [sub_self, Real.rpow_zero, one_mul]; linarith))
    exact hev.mono fun t ht hst =>
      (fekete_mul_lam_upper_scaling hp hp_odd hs_pos hst).trans_lt ht
  have hup_left : ∀ᶠ t in 𝓝 s, s / 2 < t → t < s → F t < F s + ε := by
    have hC0_pos : 0 < (p : ℝ) * kirchhoffLamP p (s / 2) :=
      mul_pos (by exact_mod_cast hp.pos) (kirchhoffLamP_pos hp (by linarith))
    by_cases hFs0 : F s = 0
    · refine Filter.Eventually.of_forall fun t ht1 ht2 => ?_
      have hh := fekete_mul_lam_holder_bound hp hp_odd (by linarith : 0 < s / 2) ht1 ht2
      have hθ0 : 0 < (t - s / 2) / (s - s / 2) := div_pos (by linarith) (by linarith)
      dsimp only at hh
      change F t ≤ ((p : ℝ) * kirchhoffLamP p (s / 2)) ^ (1 - (t - s / 2) / (s - s / 2)) *
        (F s) ^ ((t - s / 2) / (s - s / 2)) at hh
      rw [hFs0, Real.zero_rpow hθ0.ne', mul_zero] at hh
      linarith
    · have hFs_pos : 0 < F s := lt_of_le_of_ne (hF_nn s hs_pos) (Ne.symm hFs0)
      have hφ_c : ContinuousAt (fun t : ℝ =>
          ((p : ℝ) * kirchhoffLamP p (s / 2)) ^ (1 - (t - s / 2) / (s - s / 2)) *
            (F s) ^ ((t - s / 2) / (s - s / 2))) s := by
        have hθ_c : ContinuousAt (fun t : ℝ => (t - s / 2) / (s - s / 2)) s :=
          (continuousAt_id.sub continuousAt_const).div_const _
        exact ((Real.continuousAt_const_rpow hC0_pos.ne').comp (continuousAt_const.sub hθ_c)).mul
          ((Real.continuousAt_const_rpow hFs_pos.ne').comp hθ_c)
      have hφ_s : ((p : ℝ) * kirchhoffLamP p (s / 2)) ^ (1 - (s - s / 2) / (s - s / 2)) *
          (F s) ^ ((s - s / 2) / (s - s / 2)) = F s := by
        have hdiv : (s - s / 2) / (s - s / 2) = 1 := div_self (by linarith)
        rw [hdiv, sub_self, Real.rpow_zero, Real.rpow_one, one_mul]
      have hev := hφ_c.eventually (gt_mem_nhds (show ((p : ℝ) * kirchhoffLamP p (s / 2)) ^
          (1 - (s - s / 2) / (s - s / 2)) * (F s) ^ ((s - s / 2) / (s - s / 2)) < F s + ε by
        rw [hφ_s]; linarith))
      exact hev.mono fun t ht ht1 ht2 =>
        (fekete_mul_lam_holder_bound hp hp_odd (by linarith : 0 < s / 2) ht1 ht2).trans_lt ht
  have hall : ∀ᶠ t in 𝓝 s, s / 2 < t ∧ F s - ε < F t ∧ F t < F s + ε := by
    refine (Filter.eventually_and.mpr ⟨Ioi_mem_nhds (by linarith : s / 2 < s),
      Filter.eventually_and.mpr ⟨hlow_ev, Filter.eventually_and.mpr ⟨hup_right, hup_left⟩⟩⟩).mono ?_
    rintro t ⟨ht1, hlo, hr, hl⟩
    refine ⟨ht1, hlo, ?_⟩
    by_cases hst : s ≤ t
    · exact hr hst
    · exact hl ht1 (lt_of_not_ge hst)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨δ, hδ_pos, fun t _ hdist => ?_⟩
  have ⟨_, hlo, hhi⟩ := hδ hdist
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

theorem feketeKrasikovFloor_continuousOn {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    ContinuousOn (feketeKrasikovFloor p) (Set.Ioi 0) := by
  have heq : Set.EqOn (feketeKrasikovFloor p)
      (fun s => (feketeKrasikovFloor p s * kirchhoffLamP p s) / kirchhoffLamP p s) (Set.Ioi 0) :=
    fun s hs => by field_simp [(kirchhoffLamP_pos hp hs).ne']
  exact ((fekete_mul_lam_continuousOn hp hp_odd).div (kirchhoffLamP_continuousOn hp)
    (fun s hs => (kirchhoffLamP_pos hp hs).ne')).congr heq

theorem fekete_positivity_dichotomy {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) :
    (∃ s₁ : ℝ, 0 < s₁ ∧ 0 < feketeKrasikovFloor p s₁) ↔
      ∀ s : ℝ, 0 < s → 0 < feketeKrasikovFloor p s := by
  constructor
  · rintro ⟨s₁, hs₁, hpos₁⟩ s hs
    have hF1 : 0 < feketeKrasikovFloor p s₁ * kirchhoffLamP p s₁ :=
      mul_pos hpos₁ (kirchhoffLamP_pos hp hs₁)
    have hlam_s := kirchhoffLamP_pos hp hs
    have hFs : 0 < feketeKrasikovFloor p s * kirchhoffLamP p s := by
      rcases le_or_gt s s₁ with hle | hgt
      · have hsc := fekete_mul_lam_upper_scaling hp hp_odd hs hle
        by_contra hnp; push Not at hnp
        have : ((p : ℝ) / 2) ^ (s₁ - s) * (feketeKrasikovFloor p s * kirchhoffLamP p s) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (by positivity) _) hnp
        linarith
      · have hh := fekete_mul_lam_holder_bound hp hp_odd (by linarith : 0 < s₁ / 2)
          (by linarith : s₁ / 2 < s₁) hgt
        have hθ0 : 0 < (s₁ - s₁ / 2) / (s - s₁ / 2) := div_pos (by linarith) (by linarith)
        by_contra hnp; push Not at hnp
        have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun h => by
          have := hp.two_le; have := Int.le_of_dvd one_pos h; omega
        have hFs0 : feketeKrasikovFloor p s * kirchhoffLamP p s = 0 := by
          have hbdd : BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
              minSyracuseDensity p 1 s M.1 ^ ((1 : ℝ) / (M.1 : ℝ))) :=
            ⟨1, by
              rintro _ ⟨M, rfl⟩
              exact Real.rpow_le_one (minSyracuseDensity_nonneg hp hs)
                (minSyracuseDensity_le_one hp hp_odd hc1 hs) (by positivity)⟩
          have hρ_nn : 0 ≤ feketeKrasikovFloor p s :=
            le_trans (Real.rpow_nonneg (minSyracuseDensity_nonneg hp hs) _)
              (le_ciSup hbdd ⟨1, le_rfl⟩)
          exact le_antisymm hnp (mul_nonneg hρ_nn hlam_s.le)
        dsimp only at hh
        rw [hFs0, Real.zero_rpow hθ0.ne', mul_zero] at hh; linarith
    exact (mul_pos_iff_of_pos_right hlam_s).mp hFs
  · intro hall; exact ⟨1, one_pos, hall 1 one_pos⟩

theorem fekete_ivt_phase_boundary_dichotomy {p : ℕ} {s₀ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (hgt : 1 < feketeKrasikovFloor p s₀ * kirchhoffLamP p s₀) :
    (∀ α : ℝ, 0 < α → α < 1 → 1 < feketeKrasikovFloor p α * kirchhoffLamP p α) ∧
      feketeKrasikovFloor p 1 = 1 ∨
    (∃ αstar : ℝ, 0 < αstar ∧ αstar < 1 ∧
      feketeKrasikovFloor p αstar * kirchhoffLamP p αstar = 1) := by
  set F : ℝ → ℝ := fun s => feketeKrasikovFloor p s * kirchhoffLamP p s
  have hc1 : ¬ ((p : ℤ) ∣ (1 : ℤ)) := fun h => by
    have := hp.two_le; have := Int.le_of_dvd one_pos h; omega
  have hF_le_lam : ∀ s : ℝ, 0 < s → F s ≤ kirchhoffLamP p s := fun s hs => by
    have hρ_le1 : feketeKrasikovFloor p s ≤ 1 := ciSup_le fun M =>
      Real.rpow_le_one (minSyracuseDensity_nonneg hp hs) (minSyracuseDensity_le_one hp hp_odd hc1 hs) (by positivity)
    exact (mul_le_mul_of_nonneg_right hρ_le1 (kirchhoffLamP_pos hp hs).le).trans_eq (one_mul _)
  have hlam1 : kirchhoffLamP p 1 = 1 := by unfold kirchhoffLamP; norm_num
  have hF1_le1 : F 1 ≤ 1 := (hF_le_lam 1 one_pos).trans_eq hlam1
  by_cases hall : ∀ α : ℝ, 0 < α → α < 1 → 1 < F α
  · left
    refine ⟨hall, ?_⟩
    have ht := (fekete_mul_lam_continuousOn hp hp_odd).continuousAt (Ioi_mem_nhds one_pos)
    have hge1 : 1 ≤ F 1 := by
      have htend : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 (F 1)) :=
        ht.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
      refine le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_
      refine Filter.eventually_of_mem (Ioo_mem_nhdsLT hs₀1) fun t ht => (hall t (lt_trans hs₀0 ht.1) ht.2).le
    have hF1_eq : F 1 = 1 := le_antisymm hF1_le1 hge1
    simpa [F, hlam1] using hF1_eq
  · right
    push Not at hall
    rcases hall with ⟨s₁, hs1_pos, hs1_lt, hF1_le⟩
    rcases lt_trichotomy s₁ s₀ with hlt | rfl | hgt_s
    · have hcont : ContinuousOn F (Set.Icc s₁ s₀) :=
        (fekete_mul_lam_continuousOn hp hp_odd).mono fun s hs => lt_of_lt_of_le hs1_pos hs.1
      obtain ⟨αstar, hmem, hval⟩ := intermediate_value_Icc hlt.le hcont ⟨hF1_le, hgt.le⟩
      have hne0 : αstar ≠ s₀ := fun h => by rw [h] at hval; linarith
      exact ⟨αstar, lt_of_lt_of_le hs1_pos hmem.1, lt_of_le_of_lt hmem.2 hs₀1, hval⟩
    · linarith
    · have hcont : ContinuousOn F (Set.Icc s₀ s₁) :=
        (fekete_mul_lam_continuousOn hp hp_odd).mono fun s hs => lt_of_lt_of_le hs₀0 hs.1
      obtain ⟨αstar, hmem, hval⟩ := intermediate_value_Icc' hgt_s.le hcont ⟨hF1_le, hgt.le⟩
      exact ⟨αstar, lt_of_lt_of_le hs₀0 hmem.1, lt_of_le_of_lt hmem.2 hs1_lt, hval⟩


end

end CollatzAnalytic.KrasikovProfiniteContinuityBase

/- APAF Bioinformatics | KrasikovProfiniteContinuityBase.lean | Approved | 2026-12-24 -/
