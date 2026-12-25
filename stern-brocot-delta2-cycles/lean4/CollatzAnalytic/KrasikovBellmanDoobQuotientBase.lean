/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovBellmanKakutaniCornerExplosionAndSyracuseRatioCore

/-!
# Multi-Scale Syracuse Density Step-Ratio Markov Monotonicity (`#661` Base)

Unconditional (`0` axioms; zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats`
overrides; `collatz_conjecture_closed = false`) laws across **all** odd primes `p ≥ 3`,
`p ∤ c`, `α > 0`, `B ≥ 1`, and `k ≥ 1` (zero `orderOf` hypothesis; covers dead-coset `p = 7`):

1. Helper identities: `normalizedSyracuseDensity_zero`, `normalizedSyracuseDensity_succ`,
   and `sum_normalizedSyracuseDensity_mod_eq`.
2. **Theorem 1 (`syracuseDensity_step_ratio_one_step_monotone`,
   `syracuseDensity_step_ratio_markov_monotone`):** division-free multi-scale Markov
   monotonicity of lower and upper step-ratio constants, plus `step_ratio_lower_le_one`
   and `one_le_step_ratio_upper`.
3. **Theorem 2 (`step_ratio_kakutani_lower_bound`, `step_ratio_upper_ge_kakutani`,
   `step_ratio_iterated_min_lower`, `step_ratio_lower_rpow_le_fekete`):** Kakutani corner
   step-ratio floor `(p(1 - 2^{-α}))^k ≤ c_hi`, iterated min lower bound, and universal
   Fekete boost `c_lo^{1/k} ≤ feketeKrasikovFloor p α`.
4. **Theorem 3 (`normalizedSyracuseDensity_pos_of_bellman_eigenpair`, `syracuseStepRatio`,
   `minSyracuseStepRatio`, `maxSyracuseStepRatio`):** strict positivity of `h_M` (`M ≤ B`)
   from any exact level-`B` Bellman eigenpair, `minSyracuseStepRatio_one_eq`,
   `minSyracuseStepRatio_mono_step`, and `maxSyracuseStepRatio_antitone_step`.
-/

namespace CollatzAnalytic.KrasikovBellmanDoobQuotientBase

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology Set
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanMultiScaleTowerBase
open CollatzAnalytic.KrasikovBellmanMultiScaleTowerAndSpreadExponentCore
open CollatzAnalytic.KrasikovGeneralWeightLogRatioBase
open CollatzAnalytic.KrasikovBellmanKakutaniCornerBase

/-! ## 1. Basic `normalizedSyracuseDensity` & Cylinder-Sum Identities -/

lemma normalizedSyracuseDensity_zero (p : ℕ) (c : ℤ) (α : ℝ) (r : ℕ) :
    normalizedSyracuseDensity p c α 0 r = 1 := by
  simp [normalizedSyracuseDensity, klLiftIter]

lemma normalizedSyracuseDensity_succ {p M r : ℕ} {c : ℤ} {α : ℝ} :
    normalizedSyracuseDensity p c α (M + 1) r =
      klCycleSum p c (1 + M + 1) α (normalizedSyracuseDensity p c α M) r / kirchhoffLamP p α := by
  unfold normalizedSyracuseDensity
  have hfun : (fun u => klLiftIter p c α 1 (fun _ => 1) M u / (kirchhoffLamP p α) ^ M) =
      fun u => ((kirchhoffLamP p α) ^ M)⁻¹ * klLiftIter p c α 1 (fun _ => 1) M u := by
    funext u; ring
  rw [hfun, klCycleSum_const_mul, pow_succ]
  change klCycleSum p c (1 + M + 1) α (klLiftIter p c α 1 (fun _ => 1) M) r /
      ((kirchhoffLamP p α) ^ M * kirchhoffLamP p α) = _
  field_simp

lemma normalizedSyracuseDensity_nonneg_on {p M r : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hα : 0 < α) (hr : r ∈ coprimeModP p (1 + M)) :
    0 ≤ normalizedSyracuseDensity p c α M r := by
  unfold normalizedSyracuseDensity
  exact div_nonneg (klLiftIter_nonneg_on hp hα (fun _ _ => by norm_num) M r hr)
    (pow_nonneg (kirchhoffLamP_pos hp hα).le M)

lemma sum_normalizedSyracuseDensity_mod_eq {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) :
    ∀ k : ℕ,
      ∑ r ∈ coprimeModP p (B + k), normalizedSyracuseDensity p c α (B - 1) (r % p ^ B) =
        ((coprimeModP p (B + k)).card : ℝ)
  | 0 => by
      have hcongr : ∑ r ∈ coprimeModP p B, normalizedSyracuseDensity p c α (B - 1) (r % p ^ B) =
          ∑ r ∈ coprimeModP p B, normalizedSyracuseDensity p c α (B - 1) r :=
        Finset.sum_congr rfl fun r hr => by rw [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hr).1]
      rw [add_zero, hcongr]
      have havg := normalizedSyracuseDensity_avg_eq_one hp hp_odd hc hα (M := B - 1)
      rwa [show 1 + (B - 1) = B by omega] at havg
  | k + 1 => by
      have ih := sum_normalizedSyracuseDensity_mod_eq hp hp_odd hc hB hα k
      have hcard : ((coprimeModP p (B + k + 1)).card : ℝ) =
          (p : ℝ) * ((coprimeModP p (B + k)).card : ℝ) := by
        have h1 := liftFiber_sum_eq hp (B := B + k) (by omega) (fun _ => (1 : ℝ))
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
        rw [h1]
        have h2 : ∑ u ∈ coprimeModP p (B + k), ((liftFiber p (B + k) u).card : ℝ) =
            ∑ _u ∈ coprimeModP p (B + k), (p : ℝ) :=
          Finset.sum_congr rfl fun u hu => by
            exact_mod_cast liftFiber_card_eq hp (by omega) hu
        rw [h2, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hstep : ∑ r ∈ coprimeModP p (B + k + 1),
            normalizedSyracuseDensity p c α (B - 1) (r % p ^ B) =
          (p : ℝ) * ∑ u ∈ coprimeModP p (B + k),
            normalizedSyracuseDensity p c α (B - 1) (u % p ^ B) := by
        rw [liftFiber_sum_eq hp (B := B + k) (by omega)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hinner : ∑ r ∈ liftFiber p (B + k) u,
              normalizedSyracuseDensity p c α (B - 1) (r % p ^ B) =
            ∑ _r ∈ liftFiber p (B + k) u,
              normalizedSyracuseDensity p c α (B - 1) (u % p ^ B) :=
          Finset.sum_congr rfl fun r hr => by
            have hrm := (mem_liftFiber_iff.mp hr).2
            rw [← Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow p (by omega : B ≤ B + k)), hrm]
        rw [hinner, Finset.sum_const, nsmul_eq_mul, liftFiber_card_eq hp (by omega) hu]
      rw [show B + (k + 1) = B + k + 1 by omega, hstep, ih, hcard]

/-! ## 2. Theorem 1: Universal Division-Free Step-Ratio Markov Monotonicity -/

lemma syracuseDensity_step_ratio_lower_one_step {p B k : ℕ} {c : ℤ} {α c_lo : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hk : 1 ≤ k) (hα : 0 < α)
    (hlo : ∀ w ∈ coprimeModP p (B + k),
      c_lo * normalizedSyracuseDensity p c α (B - 1) (w % p ^ B) ≤
        normalizedSyracuseDensity p c α (B + k - 1) w) :
    ∀ r ∈ coprimeModP p (B + 1 + k),
      c_lo * normalizedSyracuseDensity p c α B (r % p ^ (B + 1)) ≤
        normalizedSyracuseDensity p c α (B + k) r := by
  intro r hr
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hr' : r ∈ coprimeModP p (B + k + 1) := by
    simpa [show B + 1 + k = B + k + 1 by omega] using hr
  have hmono := klCycleSum_mono (c := c) (k := B + k + 1) hp hα
    (fun w hw => hlo w (by simpa [show B + k + 1 - 1 = B + k by omega] using hw)) r
  rw [klCycleSum_const_mul,
      klCycleSum_lift_compat hp hp_odd hc hB (by omega : B + 1 < B + k + 1) hα
        (normalizedSyracuseDensity p c α (B - 1)) hr'] at hmono
  have hL : klCycleSum p c (B + 1) α (normalizedSyracuseDensity p c α (B - 1)) (r % p ^ (B + 1)) =
      kirchhoffLamP p α * normalizedSyracuseDensity p c α B (r % p ^ (B + 1)) := by
    have h := normalizedSyracuseDensity_succ (p := p) (c := c) (α := α) (M := B - 1) (r := r % p ^ (B + 1))
    rw [show B - 1 + 1 = B by omega, show 1 + (B - 1) + 1 = B + 1 by omega] at h
    field_simp [hlam_pos.ne'] at h ⊢; linarith
  have hR : klCycleSum p c (B + k + 1) α (normalizedSyracuseDensity p c α (B + k - 1)) r =
      kirchhoffLamP p α * normalizedSyracuseDensity p c α (B + k) r := by
    have h := normalizedSyracuseDensity_succ (p := p) (c := c) (α := α) (M := B + k - 1) (r := r)
    rw [show B + k - 1 + 1 = B + k by omega, show 1 + (B + k - 1) + 1 = B + k + 1 by omega] at h
    field_simp [hlam_pos.ne'] at h ⊢; linarith
  rw [hL, hR] at hmono
  exact le_of_mul_le_mul_left (by linarith [hmono]) hlam_pos

lemma syracuseDensity_step_ratio_upper_one_step {p B k : ℕ} {c : ℤ} {α c_hi : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hk : 1 ≤ k) (hα : 0 < α)
    (hhi : ∀ w ∈ coprimeModP p (B + k),
      normalizedSyracuseDensity p c α (B + k - 1) w ≤
        c_hi * normalizedSyracuseDensity p c α (B - 1) (w % p ^ B)) :
    ∀ r ∈ coprimeModP p (B + 1 + k),
      normalizedSyracuseDensity p c α (B + k) r ≤
        c_hi * normalizedSyracuseDensity p c α B (r % p ^ (B + 1)) := by
  intro r hr
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hr' : r ∈ coprimeModP p (B + k + 1) := by
    simpa [show B + 1 + k = B + k + 1 by omega] using hr
  have hmono := klCycleSum_mono (c := c) (k := B + k + 1) hp hα
    (fun w hw => hhi w (by simpa [show B + k + 1 - 1 = B + k by omega] using hw)) r
  rw [klCycleSum_const_mul,
      klCycleSum_lift_compat hp hp_odd hc hB (by omega : B + 1 < B + k + 1) hα
        (normalizedSyracuseDensity p c α (B - 1)) hr'] at hmono
  have hL : klCycleSum p c (B + 1) α (normalizedSyracuseDensity p c α (B - 1)) (r % p ^ (B + 1)) =
      kirchhoffLamP p α * normalizedSyracuseDensity p c α B (r % p ^ (B + 1)) := by
    have h := normalizedSyracuseDensity_succ (p := p) (c := c) (α := α) (M := B - 1) (r := r % p ^ (B + 1))
    rw [show B - 1 + 1 = B by omega, show 1 + (B - 1) + 1 = B + 1 by omega] at h
    field_simp [hlam_pos.ne'] at h ⊢; linarith
  have hR : klCycleSum p c (B + k + 1) α (normalizedSyracuseDensity p c α (B + k - 1)) r =
      kirchhoffLamP p α * normalizedSyracuseDensity p c α (B + k) r := by
    have h := normalizedSyracuseDensity_succ (p := p) (c := c) (α := α) (M := B + k - 1) (r := r)
    rw [show B + k - 1 + 1 = B + k by omega, show 1 + (B + k - 1) + 1 = B + k + 1 by omega] at h
    field_simp [hlam_pos.ne'] at h ⊢; linarith
  rw [hL, hR] at hmono
  exact le_of_mul_le_mul_left (by linarith [hmono]) hlam_pos

/-- **Theorem 1 (`syracuseDensity_step_ratio_markov_monotone`):**
Universal division-free Markov monotonicity across all odd primes `p ≥ 3`, `p ∤ c`, `α > 0`,
`B ≥ 1`, `k ≥ 1`, and `n : ℕ`. -/
theorem syracuseDensity_step_ratio_markov_monotone {p B k : ℕ} {c : ℤ} {α c_lo c_hi : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hk : 1 ≤ k) (hα : 0 < α)
    (hbd : ∀ w ∈ coprimeModP p (B + k),
      c_lo * normalizedSyracuseDensity p c α (B - 1) (w % p ^ B) ≤
        normalizedSyracuseDensity p c α (B + k - 1) w ∧
      normalizedSyracuseDensity p c α (B + k - 1) w ≤
        c_hi * normalizedSyracuseDensity p c α (B - 1) (w % p ^ B)) :
    ∀ n : ℕ, ∀ r ∈ coprimeModP p (B + n + k),
      c_lo * normalizedSyracuseDensity p c α (B + n - 1) (r % p ^ (B + n)) ≤
        normalizedSyracuseDensity p c α (B + n + k - 1) r ∧
      normalizedSyracuseDensity p c α (B + n + k - 1) r ≤
        c_hi * normalizedSyracuseDensity p c α (B + n - 1) (r % p ^ (B + n))
  | 0, r, hr => by simpa using hbd r (by simpa using hr)
  | n + 1, r, hr => by
      have ih := syracuseDensity_step_ratio_markov_monotone hp hp_odd hc hB hk hα hbd n
      have hlo := syracuseDensity_step_ratio_lower_one_step hp hp_odd hc
        (B := B + n) (k := k) (by omega) hk hα (fun w hw => (ih w hw).1) r
        (by simpa [show B + (n + 1) + k = B + n + 1 + k by omega] using hr)
      have hhi := syracuseDensity_step_ratio_upper_one_step hp hp_odd hc
        (B := B + n) (k := k) (by omega) hk hα (fun w hw => (ih w hw).2) r
        (by simpa [show B + (n + 1) + k = B + n + 1 + k by omega] using hr)
      exact ⟨by simpa [show B + (n + 1) - 1 = B + n by omega,
                        show B + (n + 1) + k - 1 = B + n + k by omega,
                        show B + (n + 1) = B + n + 1 by omega] using hlo,
             by simpa [show B + (n + 1) - 1 = B + n by omega,
                        show B + (n + 1) + k - 1 = B + n + k by omega,
                        show B + (n + 1) = B + n + 1 by omega] using hhi⟩

lemma step_ratio_lower_le_one {p B k : ℕ} {c : ℤ} {α c_lo : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α)
    (hlo : ∀ w ∈ coprimeModP p (B + k),
      c_lo * normalizedSyracuseDensity p c α (B - 1) (w % p ^ B) ≤
        normalizedSyracuseDensity p c α (B + k - 1) w) : c_lo ≤ 1 := by
  have hsum := Finset.sum_le_sum hlo
  rw [← Finset.mul_sum, sum_normalizedSyracuseDensity_mod_eq hp hp_odd hc hB hα k] at hsum
  have havg := normalizedSyracuseDensity_avg_eq_one hp hp_odd hc hα (M := B + k - 1)
  rw [show 1 + (B + k - 1) = B + k by omega] at havg
  rw [havg] at hsum
  have hcard_pos : (0 : ℝ) < ((coprimeModP p (B + k)).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp (by omega : 1 ≤ B + k)).card_pos
  nlinarith

lemma one_le_step_ratio_upper {p B k : ℕ} {c : ℤ} {α c_hi : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α)
    (hhi : ∀ w ∈ coprimeModP p (B + k),
      normalizedSyracuseDensity p c α (B + k - 1) w ≤
        c_hi * normalizedSyracuseDensity p c α (B - 1) (w % p ^ B)) : 1 ≤ c_hi := by
  have hsum := Finset.sum_le_sum hhi
  rw [← Finset.mul_sum, sum_normalizedSyracuseDensity_mod_eq hp hp_odd hc hB hα k] at hsum
  have havg := normalizedSyracuseDensity_avg_eq_one hp hp_odd hc hα (M := B + k - 1)
  rw [show 1 + (B + k - 1) = B + k by omega] at havg
  rw [havg] at hsum
  have hcard_pos : (0 : ℝ) < ((coprimeModP p (B + k)).card : ℝ) := by
    exact_mod_cast (coprimeModP_nonempty hp (by omega : 1 ≤ B + k)).card_pos
  nlinarith

/-! ## 3. Theorem 2: Kakutani Step-Ratio Lower Bound & Supermultiplicative Fekete Boost -/

lemma step_ratio_kakutani_lower_bound {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) :
    ∀ k : ℕ,
      ((p : ℝ) * (1 - (2 : ℝ) ^ (-α))) ^ k *
          normalizedSyracuseDensity p c α (B - 1) (kakutaniCornerModP p c B) ≤
        normalizedSyracuseDensity p c α (B + k - 1) (kakutaniCornerModP p c (B + k))
  | 0 => by simp
  | k + 1 => by
      have ih := step_ratio_kakutani_lower_bound hp hp_odd hc hB hα k
      have hlam_pos := kirchhoffLamP_pos hp hα
      have h1q_pos : 0 < 1 - (2 : ℝ) ^ (-α) := by
        linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -α < 0)]
      have hbase_eq : ((p : ℝ) / 2) ^ α / kirchhoffLamP p α = (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) := by
        have h := half_p_rpow_div_one_sub hp hα
        field_simp [h1q_pos.ne', hlam_pos.ne'] at h ⊢; linarith
      have hbase_nn : 0 ≤ (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) := by positivity
      have hcor := klCycleSum_kakutaniCorner_ge (c := c) (k := B + k)
        (f := normalizedSyracuseDensity p c α (B + k - 1)) hp hp_odd hc (by omega) hα
        (fun u hu => normalizedSyracuseDensity_nonneg_on hp hα
          (by simpa [show 1 + (B + k - 1) = B + k by omega] using hu))
      have hstep_div : (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) *
            normalizedSyracuseDensity p c α (B + k - 1) (kakutaniCornerModP p c (B + k)) ≤
          normalizedSyracuseDensity p c α (B + (k + 1) - 1) (kakutaniCornerModP p c (B + (k + 1))) := by
        rw [show B + (k + 1) - 1 = (B + k - 1) + 1 by omega, normalizedSyracuseDensity_succ,
            show 1 + (B + k - 1) + 1 = B + k + 1 by omega,
            show B + (k + 1) = B + k + 1 by omega, ← hbase_eq, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hcor hlam_pos.le
      calc ((p : ℝ) * (1 - (2 : ℝ) ^ (-α))) ^ (k + 1) *
              normalizedSyracuseDensity p c α (B - 1) (kakutaniCornerModP p c B)
          = (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) *
              (((p : ℝ) * (1 - (2 : ℝ) ^ (-α))) ^ k *
                normalizedSyracuseDensity p c α (B - 1) (kakutaniCornerModP p c B)) := by
              rw [pow_succ]; ring
        _ ≤ (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) *
              normalizedSyracuseDensity p c α (B + k - 1) (kakutaniCornerModP p c (B + k)) :=
              mul_le_mul_of_nonneg_left ih hbase_nn
        _ ≤ normalizedSyracuseDensity p c α (B + (k + 1) - 1) (kakutaniCornerModP p c (B + (k + 1))) :=
              hstep_div

/-- **Theorem 2a (`step_ratio_upper_ge_kakutani`):**
Every upper step-ratio constant `c_hi` satisfies `(p * (1 - 2^{-α})) ^ k ≤ c_hi`. -/
theorem step_ratio_upper_ge_kakutani {p B k : ℕ} {c : ℤ} {α c_hi : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α)
    (hhi : ∀ w ∈ coprimeModP p (B + k),
      normalizedSyracuseDensity p c α (B + k - 1) w ≤
        c_hi * normalizedSyracuseDensity p c α (B - 1) (w % p ^ B)) :
    ((p : ℝ) * (1 - (2 : ℝ) ^ (-α))) ^ k ≤ c_hi := by
  have hmod : ∀ j : ℕ, kakutaniCornerModP p c (B + j) % p ^ B = kakutaniCornerModP p c B := by
    intro j; induction j with
    | zero => exact Nat.mod_eq_of_lt (kakutaniCornerModP_lt hp)
    | succ j ih =>
        rw [show B + (j + 1) = (B + j) + 1 by omega,
            ← Nat.mod_mod_of_dvd (kakutaniCornerModP p c (B + j + 1))
              (Nat.pow_dvd_pow p (by omega : B ≤ B + j)),
            kakutaniCornerModP_mod_pred hp hp_odd, ih]
  have hy_mem : kakutaniCornerModP p c (B + k) ∈ coprimeModP p (B + k) :=
    kakutaniCornerModP_mem hp hp_odd hc (by omega)
  have hup := hhi _ hy_mem
  rw [hmod k] at hup
  have hlo := step_ratio_kakutani_lower_bound hp hp_odd hc hB hα k
  have hy_pos : 0 < normalizedSyracuseDensity p c α (B - 1) (kakutaniCornerModP p c B) := by
    have h1 := normalizedSyracuseDensity_kakutaniCorner_ge hp hp_odd hc hα (B - 1)
    rw [show B - 1 + 1 = B by omega] at h1
    have hbp : 0 < (p : ℝ) * (1 - (2 : ℝ) ^ (-α)) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have h1q : 0 < 1 - (2 : ℝ) ^ (-α) := by
        linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -α < 0)]
      exact mul_pos hp_pos h1q
    exact lt_of_lt_of_le (pow_pos hbp (B - 1)) h1
  exact le_of_mul_le_mul_right (hlo.trans hup) hy_pos

lemma step_ratio_iterated_min_lower {p B₀ k : ℕ} {c : ℤ} {α c_lo : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB₀ : 1 ≤ B₀) (hk : 1 ≤ k) (hα : 0 < α) (hc_lo : 0 ≤ c_lo)
    (hlo : ∀ w ∈ coprimeModP p (B₀ + k),
      c_lo * normalizedSyracuseDensity p c α (B₀ - 1) (w % p ^ B₀) ≤
        normalizedSyracuseDensity p c α (B₀ + k - 1) w) :
    ∀ n : ℕ,
      c_lo ^ n * minSyracuseDensity p c α (B₀ - 1) ≤
        minSyracuseDensity p c α (B₀ - 1 + n * k)
  | 0 => by simp
  | n + 1 => by
      have ih := step_ratio_iterated_min_lower hp hp_odd hc hB₀ hk hα hc_lo hlo n
      have hmono : ∀ m : ℕ, ∀ r ∈ coprimeModP p (B₀ + m + k),
          c_lo * normalizedSyracuseDensity p c α (B₀ + m - 1) (r % p ^ (B₀ + m)) ≤
            normalizedSyracuseDensity p c α (B₀ + m + k - 1) r := by
        intro m; induction m with
        | zero => intro r hr; simpa using hlo r (by simpa using hr)
        | succ m ihm =>
            intro r hr
            simpa [show B₀ + (m + 1) - 1 = B₀ + m by omega,
                   show B₀ + (m + 1) + k - 1 = B₀ + m + k by omega,
                   show B₀ + (m + 1) = B₀ + m + 1 by omega] using
              syracuseDensity_step_ratio_lower_one_step hp hp_odd hc (B := B₀ + m) (k := k)
                (by omega) hk hα ihm r (by simpa [show B₀ + (m + 1) + k = B₀ + m + 1 + k by omega] using hr)
      rw [minSyracuseDensity_eq_inf' hp (M := B₀ - 1 + (n + 1) * k)]
      refine Finset.le_inf' _ _ fun r hr => ?_
      have hstep := hmono (n * k) r (by
        have heq : B₀ + n * k + k = 1 + (B₀ - 1 + (n + 1) * k) := by
          rw [add_mul, one_mul]; omega
        rwa [heq])
      have hmod_mem : r % p ^ (B₀ + n * k) ∈ coprimeModP p (1 + (B₀ - 1 + n * k)) := by
        rw [coprimeModP_mem_iff] at hr ⊢
        refine ⟨by simpa [show 1 + (B₀ - 1 + n * k) = B₀ + n * k by omega] using Nat.mod_lt r (pow_pos hp.pos _), ?_⟩
        rw [Nat.mod_mod_of_dvd r (dvd_pow_self p (by omega))]; exact hr.2
      have hmin := minSyracuseDensity_le hp hmod_mem (c := c) (α := α) (M := B₀ - 1 + n * k)
      calc c_lo ^ (n + 1) * minSyracuseDensity p c α (B₀ - 1)
          = c_lo * (c_lo ^ n * minSyracuseDensity p c α (B₀ - 1)) := by rw [pow_succ]; ring
        _ ≤ c_lo * minSyracuseDensity p c α (B₀ - 1 + n * k) :=
            mul_le_mul_of_nonneg_left ih hc_lo
        _ ≤ c_lo * normalizedSyracuseDensity p c α (B₀ + n * k - 1) (r % p ^ (B₀ + n * k)) :=
            mul_le_mul_of_nonneg_left (by simpa [show B₀ + n * k - 1 = B₀ - 1 + n * k by omega] using hmin) hc_lo
        _ ≤ normalizedSyracuseDensity p c α (B₀ - 1 + (n + 1) * k) r := by
            have heq : B₀ + n * k + k - 1 = B₀ - 1 + (n + 1) * k := by
              rw [add_mul, one_mul]; omega
            rwa [← heq]

/-- **Theorem 2b (`step_ratio_lower_rpow_le_fekete`):**
Any lower step-ratio constant `c_lo ≥ 0` at any level `B₀ ≥ 1` with `minSyracuseDensity(B₀ - 1) > 0`
immediately bounds `feketeKrasikovFloor p α` from below by `c_lo ^ (1 / k)`. -/
theorem step_ratio_lower_rpow_le_fekete {p B₀ k : ℕ} {c : ℤ} {α c_lo : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB₀ : 1 ≤ B₀) (hk : 1 ≤ k) (hα : 0 < α) (hc_lo : 0 ≤ c_lo)
    (hm₀ : 0 < minSyracuseDensity p c α (B₀ - 1))
    (hlo : ∀ w ∈ coprimeModP p (B₀ + k),
      c_lo * normalizedSyracuseDensity p c α (B₀ - 1) (w % p ^ B₀) ≤
        normalizedSyracuseDensity p c α (B₀ + k - 1) w) :
    c_lo ^ ((1 : ℝ) / (k : ℝ)) ≤ feketeKrasikovFloor p α := by
  have hbdd : BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
      (minSyracuseDensity p 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) := by
    refine ⟨1, ?_⟩; rintro _ ⟨M, rfl⟩
    exact Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
      (minSyracuseDensity_le_one hp hp_odd (by
        intro h; have := hp.two_le; have := Int.le_of_dvd (by norm_num) h; omega) hα) (by positivity)
  by_cases h0 : c_lo = 0
  · subst h0
    have hk_ne : (1 : ℝ) / (k : ℝ) ≠ 0 := by positivity
    rw [Real.zero_rpow hk_ne]
    exact le_trans (Real.rpow_nonneg (minSyracuseDensity_nonneg hp hα) _) (le_ciSup hbdd ⟨1, le_rfl⟩)
  · have hc_pos : 0 < c_lo := lt_of_le_of_ne hc_lo (Ne.symm h0)
    have hpt : ∀ n : ℕ, 1 ≤ n →
        (c_lo ^ n * minSyracuseDensity p c α (B₀ - 1)) ^ ((1 : ℝ) / ((B₀ - 1 + n * k : ℕ) : ℝ)) ≤
          feketeKrasikovFloor p α := fun n hn => by
      set Mn := B₀ - 1 + n * k
      have hMn1 : 1 ≤ Mn := by
        have hnk : 1 ≤ n * k := Nat.mul_pos (by omega) (by omega)
        change 1 ≤ B₀ - 1 + n * k; omega
      have hiter := step_ratio_iterated_min_lower hp hp_odd hc hB₀ hk hα hc_lo hlo n
      rw [minSyracuseDensity_eq_one hp hp_odd hc hα (M := Mn)] at hiter
      exact (Real.rpow_le_rpow (mul_nonneg (pow_nonneg hc_pos.le n) hm₀.le) hiter (by positivity)).trans
        (le_ciSup hbdd ⟨Mn, hMn1⟩)
    have ht1 : Tendsto (fun n : ℕ => (n : ℝ) / ((B₀ - 1 + n * k : ℕ) : ℝ))
        atTop (nhds ((1 : ℝ) / (k : ℝ))) := by
      have hden : Tendsto (fun n : ℕ => ((B₀ - 1 : ℕ) : ℝ) / (n : ℝ) + (k : ℝ))
          atTop (nhds (k : ℝ)) := by
        have h0 : Tendsto (fun n : ℕ => ((B₀ - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa [zero_add] using h0.add (tendsto_const_nhds (x := (k : ℝ)))
      have hinv := (hden.inv₀ (by positivity : (k : ℝ) ≠ 0))
      rw [show ((k : ℝ))⁻¹ = (1 : ℝ) / (k : ℝ) by rw [one_div]] at hinv
      refine hinv.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      push_cast; field_simp [hn_ne]
    have ht2 : Tendsto (fun n : ℕ => (1 : ℝ) / ((B₀ - 1 + n * k : ℕ) : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (by
        rw [tendsto_atTop_atTop]; intro b; refine ⟨b, fun n hn => ?_⟩; nlinarith))
    have ht_lhs : Tendsto (fun n : ℕ =>
        c_lo ^ ((n : ℝ) / ((B₀ - 1 + n * k : ℕ) : ℝ)) *
          (minSyracuseDensity p c α (B₀ - 1)) ^ ((1 : ℝ) / ((B₀ - 1 + n * k : ℕ) : ℝ)))
        atTop (nhds (c_lo ^ ((1 : ℝ) / (k : ℝ)))) := by
      have ha := (Real.continuousAt_const_rpow hc_pos.ne').tendsto.comp ht1
      have hb := (Real.continuousAt_const_rpow hm₀.ne').tendsto.comp ht2
      rw [Real.rpow_zero] at hb
      simpa using ha.mul hb
    refine le_of_tendsto ht_lhs ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have heq : (c_lo ^ n * minSyracuseDensity p c α (B₀ - 1)) ^
          ((1 : ℝ) / ((B₀ - 1 + n * k : ℕ) : ℝ)) =
        c_lo ^ ((n : ℝ) / ((B₀ - 1 + n * k : ℕ) : ℝ)) *
          (minSyracuseDensity p c α (B₀ - 1)) ^ ((1 : ℝ) / ((B₀ - 1 + n * k : ℕ) : ℝ)) := by
      rw [Real.mul_rpow (pow_nonneg hc_pos.le n) hm₀.le, ← Real.rpow_natCast c_lo n,
          ← Real.rpow_mul hc_pos.le]
      congr 2; ring
    rw [← heq]; exact hpt n hn

/-! ## 4. Theorem 3: Density Positivity & Step-Ratio Extrema Monotonicity -/

/-- **Theorem 3 (`normalizedSyracuseDensity_pos_of_bellman_eigenpair`):**
Any exact level-`B` Bellman eigenpair forces strict positivity of `h_M` across all `M ≤ B`. -/
theorem normalizedSyracuseDensity_pos_of_bellman_eigenpair {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 2 ≤ B) (hα : 0 < α) (heig : IsExactBellmanEigenpair p c B α μ v) :
    ∀ M, M ≤ B → ∀ r ∈ coprimeModP p (1 + M), 0 < normalizedSyracuseDensity p c α M r := by
  have hneB := coprimeModP_nonempty hp (by omega : 1 ≤ B)
  have hlam_pos := kirchhoffLamP_pos hp hα
  set M_v : ℝ := (coprimeModP p B).sup' hneB v
  have hMv_pos : 0 < M_v := by
    rcases hneB with ⟨u, hu⟩
    exact (heig.2.1 u hu).trans_le (Finset.le_sup' v hu)
  intro M hM r hr
  by_cases hlt : M ≤ B - 1
  · have hit := (cylMin_cylMax_klLiftIter_sandwich hp hp_odd hc hB hα heig
      (K := B - 1) (by omega) (by omega) M hlt r
      (by simpa [show B - (B - 1) + M = 1 + M by omega] using hr)).2
    have hhi : klLiftIter p c α (B - (B - 1)) (cylMax p B v (B - 1)) M r ≤
        M_v * klLiftIter p c α 1 (fun _ => 1) M r := by
      rw [show B - (B - 1) = 1 by omega, ← klLiftIter_const_mul M_v (fun _ => (1 : ℝ)) M r]
      refine klLiftIter_mono_on hp hα (fun w hw => ?_) M r hr
      simpa only [mul_one] using
        cylMax_le_global_max hp (by omega) (B - 1) le_rfl w
          (by simpa [show B - (B - 1) = 1 by omega] using hw)
    have hcyl_pos : 0 < cylMax p B v (B - 1 - M) r :=
      cylMax_pos hp heig.2.1 (B - 1 - M) (by omega) r
        (by simpa [show B - (B - 1 - M) = 1 + M by omega] using hr)
    have hkl_pos : 0 < klLiftIter p c α 1 (fun _ => 1) M r :=
      pos_of_mul_pos_right ((mul_pos (pow_pos heig.1 M) hcyl_pos).trans_le (hit.trans hhi)) hMv_pos.le
    unfold normalizedSyracuseDensity
    exact div_pos hkl_pos (pow_pos hlam_pos M)
  · have hMB : M = B := by omega
    rw [hMB] at hr ⊢
    have hr' : r ∈ coprimeModP p (B + 1) := by simpa [add_comm] using hr
    set u := r % p ^ B
    have hu : u ∈ coprimeModP p B := by
      simpa [show B + 1 - 1 = B by omega] using
        mod_pred_mem_coprimeModP hp (k := B + 1) (by omega) hr'
    have hfib : r ∈ liftFiber p B u := mem_liftFiber_iff.mpr ⟨hr', rfl⟩
    have h1 : 0 < μ * v u := mul_pos heig.1 (heig.2.1 u hu)
    have h2 : μ * v u ≤ klCycleSum p c (B + 1) α v r := heig.2.2.1 u hu r hfib
    set C : ℝ := M_v / (μ / kirchhoffLamP p α) ^ (B - 1)
    have hrho_pos : 0 < μ / kirchhoffLamP p α := div_pos heig.1 hlam_pos
    have hC_pos : 0 < C := div_pos hMv_pos (pow_pos hrho_pos (B - 1))
    have h3 : klCycleSum p c (B + 1) α v r ≤
        C * (kirchhoffLamP p α * normalizedSyracuseDensity p c α B r) := by
      have hm := klCycleSum_mono (c := c) (k := B + 1) hp hα
        (f := v) (g := fun w => C * normalizedSyracuseDensity p c α (B - 1) w) (fun w hw => by
          have hw' : w ∈ coprimeModP p B := by simpa using hw
          have hsw := (normalizedSyracuseDensity_bellman_eigenvector_sandwich hp hp_odd hc hB hα heig hw').2
          have := (le_div_iff₀ (pow_pos hrho_pos (B - 1))).mpr (by linarith [hsw] :
            v w * (μ / kirchhoffLamP p α) ^ (B - 1) ≤ M_v * normalizedSyracuseDensity p c α (B - 1) w)
          dsimp only [C]; linarith [show M_v * normalizedSyracuseDensity p c α (B - 1) w /
              (μ / kirchhoffLamP p α) ^ (B - 1) =
              M_v / (μ / kirchhoffLamP p α) ^ (B - 1) * normalizedSyracuseDensity p c α (B - 1) w by ring]) r
      rw [klCycleSum_const_mul] at hm
      have hsucc := normalizedSyracuseDensity_succ (p := p) (c := c) (α := α) (M := B - 1) (r := r)
      rw [show B - 1 + 1 = B by omega, show 1 + (B - 1) + 1 = B + 1 by omega] at hsucc
      have hmul : klCycleSum p c (B + 1) α (normalizedSyracuseDensity p c α (B - 1)) r =
          kirchhoffLamP p α * normalizedSyracuseDensity p c α B r := by
        field_simp [hlam_pos.ne'] at hsucc ⊢; linarith
      rwa [hmul] at hm
    have hprod_pos : 0 < kirchhoffLamP p α * normalizedSyracuseDensity p c α B r :=
      pos_of_mul_pos_right (h1.trans_le (h2.trans h3)) hC_pos.le
    exact pos_of_mul_pos_right hprod_pos hlam_pos.le

/-- Multi-scale Syracuse density step ratio `h_{B + k - 1}(r) / h_{B - 1}(r % p^B)`. -/
def syracuseStepRatio (p : ℕ) (c : ℤ) (α : ℝ) (B k r : ℕ) : ℝ :=
  normalizedSyracuseDensity p c α (B + k - 1) r /
    normalizedSyracuseDensity p c α (B - 1) (r % p ^ B)

/-- Minimum of `syracuseStepRatio p c α B k` on `coprimeModP p (B + k)`. -/
def minSyracuseStepRatio (p : ℕ) (c : ℤ) (α : ℝ) (B k : ℕ) : ℝ :=
  if h : (coprimeModP p (B + k)).Nonempty then
    (coprimeModP p (B + k)).inf' h (syracuseStepRatio p c α B k)
  else 0

/-- Maximum of `syracuseStepRatio p c α B k` on `coprimeModP p (B + k)`. -/
def maxSyracuseStepRatio (p : ℕ) (c : ℤ) (α : ℝ) (B k : ℕ) : ℝ :=
  if h : (coprimeModP p (B + k)).Nonempty then
    (coprimeModP p (B + k)).sup' h (syracuseStepRatio p c α B k)
  else 0

lemma minSyracuseStepRatio_eq_inf' {p B k : ℕ} {c : ℤ} {α : ℝ} (hp : p.Prime) (hB : 1 ≤ B) :
    minSyracuseStepRatio p c α B k =
      (coprimeModP p (B + k)).inf' (coprimeModP_nonempty hp (by omega))
        (syracuseStepRatio p c α B k) :=
  dite_eq_left (coprimeModP_nonempty hp (by omega))

lemma maxSyracuseStepRatio_eq_sup' {p B k : ℕ} {c : ℤ} {α : ℝ} (hp : p.Prime) (hB : 1 ≤ B) :
    maxSyracuseStepRatio p c α B k =
      (coprimeModP p (B + k)).sup' (coprimeModP_nonempty hp (by omega))
        (syracuseStepRatio p c α B k) :=
  dite_eq_left (coprimeModP_nonempty hp (by omega))

lemma minSyracuseStepRatio_one_eq (p k : ℕ) (c : ℤ) (α : ℝ) :
    minSyracuseStepRatio p c α 1 k = minSyracuseDensity p c α k := by
  unfold minSyracuseStepRatio minSyracuseDensity
  by_cases h : (coprimeModP p (1 + k)).Nonempty
  · rw [dite_eq_left h, dite_eq_left h]
    refine Finset.inf'_congr h rfl fun r _ => ?_
    simp [syracuseStepRatio, normalizedSyracuseDensity_zero]
  · rw [dite_eq_right h, dite_eq_right h]

lemma minSyracuseStepRatio_mono_step {p B k : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hk : 1 ≤ k) (hα : 0 < α)
    (hposB : ∀ u ∈ coprimeModP p B, 0 < normalizedSyracuseDensity p c α (B - 1) u)
    (hposB1 : ∀ u ∈ coprimeModP p (B + 1), 0 < normalizedSyracuseDensity p c α B u) :
    minSyracuseStepRatio p c α B k ≤ minSyracuseStepRatio p c α (B + 1) k := by
  have hlo : ∀ w ∈ coprimeModP p (B + k),
      minSyracuseStepRatio p c α B k * normalizedSyracuseDensity p c α (B - 1) (w % p ^ B) ≤
        normalizedSyracuseDensity p c α (B + k - 1) w := fun w hw => by
    have hwm : w % p ^ B ∈ coprimeModP p B := by
      rw [coprimeModP_mem_iff] at hw ⊢
      exact ⟨Nat.mod_lt _ (pow_pos hp.pos B), by rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]; exact hw.2⟩
    have hle := Finset.inf'_le (syracuseStepRatio p c α B k) hw
    rw [← minSyracuseStepRatio_eq_inf' hp hB] at hle
    exact (le_div_iff₀ (hposB _ hwm)).mp hle
  have hnext := syracuseDensity_step_ratio_lower_one_step hp hp_odd hc hB hk hα hlo
  rw [minSyracuseStepRatio_eq_inf' hp (by omega : 1 ≤ B + 1)]
  refine Finset.le_inf' _ _ fun r hr => ?_
  have hrm : r % p ^ (B + 1) ∈ coprimeModP p (B + 1) := by
    rw [coprimeModP_mem_iff] at hr ⊢
    exact ⟨Nat.mod_lt _ (pow_pos hp.pos _), by rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]; exact hr.2⟩
  unfold syracuseStepRatio
  rw [show B + 1 - 1 = B by omega, show B + 1 + k - 1 = B + k by omega]
  exact (le_div_iff₀ (hposB1 _ hrm)).mpr (hnext r hr)

lemma maxSyracuseStepRatio_antitone_step {p B k : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hk : 1 ≤ k) (hα : 0 < α)
    (hposB : ∀ u ∈ coprimeModP p B, 0 < normalizedSyracuseDensity p c α (B - 1) u)
    (hposB1 : ∀ u ∈ coprimeModP p (B + 1), 0 < normalizedSyracuseDensity p c α B u) :
    maxSyracuseStepRatio p c α (B + 1) k ≤ maxSyracuseStepRatio p c α B k := by
  have hhi : ∀ w ∈ coprimeModP p (B + k),
      normalizedSyracuseDensity p c α (B + k - 1) w ≤
        maxSyracuseStepRatio p c α B k * normalizedSyracuseDensity p c α (B - 1) (w % p ^ B) := fun w hw => by
    have hwm : w % p ^ B ∈ coprimeModP p B := by
      rw [coprimeModP_mem_iff] at hw ⊢
      exact ⟨Nat.mod_lt _ (pow_pos hp.pos B), by rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]; exact hw.2⟩
    have hle := Finset.le_sup' (syracuseStepRatio p c α B k) hw
    rw [← maxSyracuseStepRatio_eq_sup' hp hB] at hle
    exact (div_le_iff₀ (hposB _ hwm)).mp hle
  have hnext := syracuseDensity_step_ratio_upper_one_step hp hp_odd hc hB hk hα hhi
  rw [maxSyracuseStepRatio_eq_sup' hp (by omega : 1 ≤ B + 1)]
  refine Finset.sup'_le _ _ fun r hr => ?_
  have hrm : r % p ^ (B + 1) ∈ coprimeModP p (B + 1) := by
    rw [coprimeModP_mem_iff] at hr ⊢
    exact ⟨Nat.mod_lt _ (pow_pos hp.pos _), by rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]; exact hr.2⟩
  unfold syracuseStepRatio
  rw [show B + 1 - 1 = B by omega, show B + 1 + k - 1 = B + k by omega]
  exact (div_le_iff₀ (hposB1 _ hrm)).mpr (hnext r hr)

end

end CollatzAnalytic.KrasikovBellmanDoobQuotientBase

-- APAF Bioinformatics | KrasikovBellmanDoobQuotientBase.lean | Approved | 2026-12-25
