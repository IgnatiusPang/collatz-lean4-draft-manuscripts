/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovDoobPolicyReversedKLBase
import CollatzAnalytic.KrasikovDoobRankOneMixingAndDirichletEnergyCore

/-!
# Doob Tower Intertwining, Rank-1 Nilpotency, Reversed-Kernel Policy KL & Prime Dichotomy (`#665`)

Principal Wall 3 Milestone `#665` module containing Theorem 3 (extracted with top-level helper
lemmas, zero `maxHeartbeats`), Theorem 6 (`p = 3` vs. `∀ p ≥ 5` Foil-2 dichotomy at `α = 1`),
and principal declaration `krasikov_doob_tower_nilpotency_and_policy_kl_core`
(`collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.KrasikovDoobTowerNilpotencyAndPolicyKLCore

noncomputable section

open scoped BigOperators Classical
open Filter Real Topology
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase
open CollatzAnalytic.KrasikovStrictSubadditivityDefectBase
open CollatzAnalytic.KrasikovProfiniteFarkasBase
open CollatzAnalytic.KrasikovGeneralWeightLogRatioBase
open CollatzAnalytic.KrasikovStationaryMartingaleBase
open CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
open CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapBase
open CollatzAnalytic.KrasikovBellmanDoobQuotientBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientBase
open CollatzAnalytic.KrasikovBellmanMartingaleQuotientAndL2EnergyCore
open CollatzAnalytic.KrasikovOperatorL2SandwichBase
open CollatzAnalytic.KrasikovOperatorL2SandwichAndDoobKLConvergenceCore
open CollatzAnalytic.KrasikovDoobRankOneMixingBase
open CollatzAnalytic.KrasikovDoobRankOneMixingAndDirichletEnergyCore
open CollatzAnalytic.KrasikovDoobTowerNilpotencyBase
open CollatzAnalytic.KrasikovDoobPolicyReversedKLBase

/-! ## 1. Extracted Top-Level Helpers for Theorem 3 (Zero `maxHeartbeats`) -/

lemma statSyracuseDensity_mean_eq_one {p : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hα : 0 < α) :
    ∀ M : ℕ, (∑ u ∈ coprimeModP p (1 + M), statSyracuseDensity p c α M u) /
      ((coprimeModP p (1 + M)).card : ℝ) = 1
  | 0 => by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hcpos : (0 : ℝ) < ((coprimeModP p 1).card : ℝ) := by
        exact_mod_cast (coprimeModP_nonempty hp le_rfl).card_pos
      have hlam_pos := kirchhoffLamP_pos hp hα
      simp only [Nat.add_zero]
      have hsum : ∑ u ∈ coprimeModP p 1, statSyracuseDensity p c α 0 u =
          (1 / (p : ℝ)) * ∑ r ∈ coprimeModP p 2, klCycleSum p c 2 α (fun _ => 1) r /
            kirchhoffLamP p α := by
        rw [liftFiber_sum_eq hp le_rfl, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hs : statSyracuseDensity p c α 0 u = statSeedModP p c α u := by
          simp [statSyracuseDensity, klLiftIter]
        rw [hs]; unfold statSeedModP normalizedSyracuseDensity
        simp only [pow_one, klLiftIter, show (1 : ℕ) + 1 = 2 by rfl]
        rw [liftFiber_eq_image hp le_rfl hu, Finset.sum_image (fun j₁ _ j₂ _ h =>
          Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 1) (Nat.add_left_cancel h))]
        simp only [pow_one]
      rw [hsum, ← Finset.sum_div, klCycleSum_sum_eq_mul_lam hp hp_odd hc le_rfl hα]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      field_simp [hp_pos.ne', hcpos.ne', hlam_pos.ne']
  | M + 1 => by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hlam_pos := kirchhoffLamP_pos hp hα
      have hcpos : (0 : ℝ) < ((coprimeModP p (1 + M)).card : ℝ) := by
        exact_mod_cast (coprimeModP_nonempty hp (by omega)).card_pos
      have hsum : ∑ r ∈ coprimeModP p (1 + (M + 1)), statSyracuseDensity p c α (M + 1) r =
          (∑ r ∈ coprimeModP p (1 + M + 1),
            klCycleSum p c (1 + M + 1) α (statSyracuseDensity p c α M) r) /
          kirchhoffLamP p α := by
        rw [show 1 + (M + 1) = 1 + M + 1 by omega, Finset.sum_div]
        exact Finset.sum_congr rfl fun r _ => statSyracuseDensity_succ
      rw [hsum, klCycleSum_sum_eq_mul_lam hp hp_odd hc (by omega) hα,
          show 1 + (M + 1) = 1 + M + 1 by omega, coprimeModP_card_succ_eq hp (by omega)]
      have ih := statSyracuseDensity_mean_eq_one hp hp_odd hc hα M
      have hih : ∑ u ∈ coprimeModP p (1 + M), statSyracuseDensity p c α M u =
          ((coprimeModP p (1 + M)).card : ℝ) :=
        ((div_eq_iff hcpos.ne').mp ih).trans (one_mul _)
      rw [hih]; field_simp [hp_pos.ne', hcpos.ne', hlam_pos.ne']

private lemma statSyracuseDensity_pos_of_lift_pos {p B : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) :
    ∀ d m : ℕ, (∀ r ∈ coprimeModP p (B + (m + d)), 0 < statSyracuseDensity p c α (B - 1 + (m + d)) r) →
      ∀ x ∈ coprimeModP p (B + m), 0 < statSyracuseDensity p c α (B - 1 + m) x
  | 0, m, hpos, x, hx => by simpa [Nat.add_zero] using hpos x (by simpa using hx)
  | d + 1, m, hpos, x, hx => by
      have hprev := statSyracuseDensity_pos_of_lift_pos hp hp_odd hc hB hα d (m + 1)
        (fun r hr => by
          have := hpos r (by simpa [show m + (d + 1) = m + 1 + d by omega] using hr)
          simpa [show m + (d + 1) = m + 1 + d by omega] using this)
      have hm := statSyracuseDensity_martingale (M := B - 1 + m) hp hp_odd hc hα
        (by simpa [show 1 + (B - 1 + m) = B + m by omega] using hx)
      rw [show 1 + (B - 1 + m) = B + m by omega,
          show B - 1 + m + 1 = B - 1 + (m + 1) by omega] at hm
      rw [← hm]
      exact mul_pos (div_pos one_pos (by exact_mod_cast hp.pos))
        (Finset.sum_pos (fun r hr => hprev r (by
          have hr1 := (mem_liftFiber_iff.mp hr).1
          rwa [show B + (m + 1) = B + m + 1 by omega]))
          (liftFiber_nonempty hp (by omega) hx))

private lemma doobStatMarkovIterOp_succ_eq {p B m x : ℕ} {c : ℤ} {α : ℝ}
    (hp : p.Prime) (hB : 1 ≤ B) (hα : 0 < α)
    (hpos_m : ∀ w ∈ coprimeModP p (B + m), 0 < statSyracuseDensity p c α (B - 1 + m) w)
    (f : ℕ → ℝ) :
    doobStatMarkovIterOp p c B (m + 1) α f x =
      doobStatMarkovOp p c (B + m) α (doobStatMarkovIterOp p c B m α f) x := by
  have hlam_pos := kirchhoffLamP_pos hp hα
  unfold doobStatMarkovIterOp doobStatMarkovOp
  have hc' : klCycleSum p c (B + m + 1) α
        (fun w => klLiftIter p c α B (fun z => f z * statSyracuseDensity p c α (B - 1) z) m w /
          (kirchhoffLamP p α ^ m * statSyracuseDensity p c α (B - 1 + m) w) *
          statSyracuseDensity p c α (B + m - 1) w) x =
      klCycleSum p c (B + m + 1) α
        (fun w => (kirchhoffLamP p α ^ m)⁻¹ *
          klLiftIter p c α B (fun z => f z * statSyracuseDensity p c α (B - 1) z) m w) x :=
    klCycleSum_congr_on (fun w hw => by
      have hwm : w ∈ coprimeModP p (B + m) := by
        simpa [show B + m + 1 - 1 = B + m by omega] using hw
      have hhw := hpos_m w hwm
      rw [show B + m - 1 = B - 1 + m by omega]
      field_simp [hhw.ne', (pow_pos hlam_pos m).ne']) x
  rw [hc', klCycleSum_const_mul, show B - 1 + (m + 1) = B + m by omega, pow_succ]
  change klCycleSum p c (B + m + 1) α _ x / _ = _; ring

private lemma doobStatMarkovOp_rpow_le {p L x : ℕ} {c : ℤ} {α s : ℝ}
    (hp : p.Prime) (hL : 1 ≤ L) (hα : 0 < α) (hs : 1 ≤ s)
    (hx_pos : 0 < statSyracuseDensity p c α L x)
    (f : ℕ → ℝ) (hf : ∀ w ∈ coprimeModP p L, 0 ≤ f w) :
    (doobStatMarkovOp p c L α f x) ^ s ≤
      doobStatMarkovOp p c L α (fun w => (f w) ^ s) x := by
  have hlam_pos := kirchhoffLamP_pos hp hα
  let wt : ℕ → ℝ := fun w =>
    klMatrixCoeff p c (L + 1) α x w * statSyracuseDensity p c α (L - 1) w /
      (kirchhoffLamP p α * statSyracuseDensity p c α L x)
  have hwt_nn : ∀ w ∈ coprimeModP p L, 0 ≤ wt w := fun w hw =>
    div_nonneg (mul_nonneg (klMatrixCoeff_nonneg hp hα x w)
      (statSyracuseDensity_nonneg_on hp hα (by rwa [show 1 + (L - 1) = L by omega])))
      (mul_pos hlam_pos hx_pos).le
  have hwt_sum : ∑ w ∈ coprimeModP p L, wt w = 1 := by
    dsimp only [wt]; rw [← Finset.sum_div]
    have hkl := klCycleSum_eq_sum_klMatrixCoeff p c (L + 1) α (statSyracuseDensity p c α (L - 1)) x
    rw [show L + 1 - 1 = L by omega] at hkl
    have hs' := statSyracuseDensity_succ (p := p) (c := c) (α := α) (M := L - 1) (r := x)
    rw [show 1 + (L - 1) + 1 = L + 1 by omega, show L - 1 + 1 = L by omega] at hs'
    rw [← hkl, hs', mul_div_cancel₀ _ hlam_pos.ne',
        div_self (by intro hz; rw [hz, zero_div] at hs'; exact hx_pos.ne' hs')]
  have hj := (convexOn_rpow hs).map_sum_le hwt_nn hwt_sum (fun w hw => Set.mem_Ici.mpr (hf w hw))
  have hlin : ∀ g : ℕ → ℝ, ∑ w ∈ coprimeModP p L, wt w * g w =
      doobStatMarkovOp p c L α g x := fun g => by
    unfold doobStatMarkovOp
    rw [klCycleSum_eq_sum_klMatrixCoeff, show L + 1 - 1 = L by omega, Finset.sum_div]
    exact Finset.sum_congr rfl fun w _ => by dsimp only [wt]; ring
  change (∑ w ∈ coprimeModP p L, wt w * f w) ^ s ≤
    ∑ w ∈ coprimeModP p L, wt w * (f w) ^ s at hj
  rwa [hlin, hlin] at hj

private lemma doobStatMarkovIterOp_rpow_le {p B K : ℕ} {c : ℤ} {α s : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (hs : 1 ≤ s)
    (hposBK : ∀ r ∈ coprimeModP p (B + K), 0 < statSyracuseDensity p c α (B - 1 + K) r) :
    ∀ m : ℕ, m ≤ K → ∀ x ∈ coprimeModP p (B + m), ∀ g : ℕ → ℝ,
      (∀ w ∈ coprimeModP p B, 0 ≤ g w) →
      (doobStatMarkovIterOp p c B m α g x) ^ s ≤
        doobStatMarkovIterOp p c B m α (fun w => (g w) ^ s) x
  | 0, _, x, hx, g, _ => by
      have hx_pos := statSyracuseDensity_pos_of_lift_pos hp hp_odd hc hB hα K 0
        (fun r hr => by simpa [Nat.zero_add] using hposBK r (by simpa [Nat.zero_add] using hr))
        x (by simpa [Nat.add_zero] using hx)
      rw [Nat.add_zero] at hx_pos
      unfold doobStatMarkovIterOp; simp only [klLiftIter, pow_zero, one_mul, Nat.add_zero]
      rw [mul_div_cancel_right₀ _ hx_pos.ne', mul_div_cancel_right₀ _ hx_pos.ne']
  | m + 1, hm, x, hx, g, hg => by
      have hlam_pos := kirchhoffLamP_pos hp hα
      have hpos_m : ∀ w ∈ coprimeModP p (B + m), 0 < statSyracuseDensity p c α (B - 1 + m) w :=
        fun w hw => statSyracuseDensity_pos_of_lift_pos hp hp_odd hc hB hα (K - m) m
          (fun r hr => by
            have heq : m + (K - m) = K := by omega
            simpa [heq] using hposBK r (by simpa [heq] using hr)) w hw
      have hpos_B : ∀ w ∈ coprimeModP p B, 0 < statSyracuseDensity p c α (B - 1) w :=
        fun w hw => statSyracuseDensity_pos_of_lift_pos hp hp_odd hc hB hα K 0
          (fun r hr => by simpa [Nat.zero_add] using hposBK r (by simpa [Nat.zero_add] using hr))
          w (by simpa [Nat.add_zero] using hw)
      have hpos_mp1 : 0 < statSyracuseDensity p c α (B + m) x := by
        have := statSyracuseDensity_pos_of_lift_pos hp hp_odd hc hB hα (K - (m + 1)) (m + 1)
          (fun r hr => by
            have heq : m + 1 + (K - (m + 1)) = K := by omega
            simpa [heq] using hposBK r (by simpa [heq] using hr)) x hx
        rwa [show B - 1 + (m + 1) = B + m by omega] at this
      have hnn_m : ∀ w ∈ coprimeModP p (B + m), 0 ≤ doobStatMarkovIterOp p c B m α g w :=
        fun w hw => by
          have hkl0 := klLiftIter_mono_on (c := c) (k₀ := B) hp hα
            (f := fun _ => 0) (g := fun z => g z * statSyracuseDensity p c α (B - 1) z)
            (fun z hz => mul_nonneg (hg z hz) (hpos_B z hz).le) m w hw
          rw [show (fun _ : ℕ => (0 : ℝ)) = (fun z => (0 : ℝ) * (fun _ => (1 : ℝ)) z) by funext; simp,
              klLiftIter_const_mul, zero_mul] at hkl0
          exact div_nonneg hkl0 (mul_nonneg (pow_pos hlam_pos m).le (hpos_m w hw).le)
      have h1 := doobStatMarkovOp_rpow_le (L := B + m) hp (by omega) hα hs hpos_mp1 _ hnn_m
      have h2 : doobStatMarkovOp p c (B + m) α
            (fun w => (doobStatMarkovIterOp p c B m α g w) ^ s) x ≤
          doobStatMarkovOp p c (B + m) α
            (doobStatMarkovIterOp p c B m α (fun w => (g w) ^ s)) x := by
        unfold doobStatMarkovOp
        refine div_le_div_of_nonneg_right (klCycleSum_mono hp hα (fun w hw => ?_) x)
          (mul_pos hlam_pos hpos_mp1).le
        have hwm : w ∈ coprimeModP p (B + m) := by
          simpa [show B + m + 1 - 1 = B + m by omega] using hw
        have hih := doobStatMarkovIterOp_rpow_le hp hp_odd hc hB hα hs hposBK m (by omega) w hwm g hg
        exact mul_le_mul_of_nonneg_right hih
          (statSyracuseDensity_nonneg_on hp hα (by rwa [show 1 + (B + m - 1) = B + m by omega]))
      rw [doobStatMarkovIterOp_succ_eq hp hB hα hpos_m g,
          doobStatMarkovIterOp_succ_eq hp hB hα hpos_m (fun w => (g w) ^ s)]
      exact h1.trans h2

private lemma bellman_iter_admissible_doob {p B K : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hα : 0 < α) (he : IsExactBellmanEigenpair p c B α μ v)
    (hposB : ∀ w ∈ coprimeModP p B, 0 < statSyracuseDensity p c α (B - 1) w)
    (hposBK : ∀ r ∈ coprimeModP p (B + K), 0 < statSyracuseDensity p c α (B - 1 + K) r)
    {r : ℕ} (hr : r ∈ coprimeModP p (B + K)) :
    (μ / kirchhoffLamP p α) ^ K * bellmanStatQuotient p c B α v (r % p ^ B) ≤
      statStepRatio p c α B K r * doobStatMarkovIterOp p c B K α (bellmanStatQuotient p c B α v) r := by
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hpow : ∀ n : ℕ, ∀ x ∈ coprimeModP p (B + n),
      μ ^ n * v (x % p ^ B) ≤ klLiftIter p c α B v n x := by
    intro n; induction n with
    | zero =>
        intro x hx; simp only [pow_zero, one_mul, klLiftIter]
        rw [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp (by simpa using hx)).1]
    | succ n ih =>
        intro x hx
        have h2 := klCycleSum_mono (c := c) (k := B + n + 1) hp hα
          (fun w hw => ih w (by simpa [show B + n + 1 - 1 = B + n by omega] using hw)) x
        rw [klCycleSum_const_mul] at h2
        have hcompat : klCycleSum p c (B + n + 1) α (fun w => v (w % p ^ B)) x =
            klCycleSum p c (B + 1) α v (x % p ^ (B + 1)) := by
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp only [Nat.add_zero]
            rw [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp (by simpa using hx)).1]
            exact klCycleSum_congr_on (fun w hw => by
              rw [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp (by simpa using hw)).1]) x
          · exact klCycleSum_lift_compat (m := B) (k := B + n + 1) hp hp_odd hc hB (by omega) hα v
              (by simpa [show B + (n + 1) = B + n + 1 by omega] using hx)
        rw [hcompat] at h2
        have h3 := he.2.2.1 (x % p ^ B) (mod_pow_mem_coprimeModP hp hB (by omega) hx)
          (x % p ^ (B + 1)) (mem_liftFiber_iff.mpr
            ⟨mod_pow_mem_coprimeModP hp (by omega) (by omega) hx,
             Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (Nat.le_succ B))⟩)
        rw [pow_succ']
        change μ * μ ^ n * v (x % p ^ B) ≤ klCycleSum p c (B + n + 1) α (klLiftIter p c α B v n) x
        calc μ * μ ^ n * v (x % p ^ B) = μ ^ n * (μ * v (x % p ^ B)) := by ring
          _ ≤ μ ^ n * klCycleSum p c (B + 1) α v (x % p ^ (B + 1)) :=
              mul_le_mul_of_nonneg_left h3 (pow_nonneg he.1.le n)
          _ ≤ klCycleSum p c (B + n + 1) α (klLiftIter p c α B v n) x := h2
  have hcongr : ∀ n : ℕ, ∀ x ∈ coprimeModP p (B + n),
      klLiftIter p c α B
        (fun w => bellmanStatQuotient p c B α v w * statSyracuseDensity p c α (B - 1) w) n x =
      klLiftIter p c α B v n x := by
    intro n; induction n with
    | zero =>
        intro x hx; simp only [klLiftIter, Nat.add_zero] at hx ⊢
        unfold bellmanStatQuotient; exact div_mul_cancel₀ _ (hposB x hx).ne'
    | succ n ih =>
        intro x _
        exact klCycleSum_congr_on (fun w hw => ih w (by simpa [show B + n + 1 - 1 = B + n by omega] using hw)) x
  have hrm := mod_pow_mem_coprimeModP hp hB (by omega) hr
  have hhr := hposBK r hr
  have hne_hrm := (hposB (r % p ^ B) hrm).ne'
  unfold doobStatMarkovIterOp statStepRatio
  rw [show B + K - 1 = B - 1 + K by omega, hcongr K r hr]
  unfold bellmanStatQuotient
  rw [div_pow, show (μ ^ K / kirchhoffLamP p α ^ K) *
        (v (r % p ^ B) / statSyracuseDensity p c α (B - 1) (r % p ^ B)) =
      (μ ^ K * v (r % p ^ B)) / (kirchhoffLamP p α ^ K * statSyracuseDensity p c α (B - 1) (r % p ^ B)) by ring,
      show statSyracuseDensity p c α (B - 1 + K) r / statSyracuseDensity p c α (B - 1) (r % p ^ B) *
        (klLiftIter p c α B v K r / (kirchhoffLamP p α ^ K * statSyracuseDensity p c α (B - 1 + K) r)) =
      klLiftIter p c α B v K r / (kirchhoffLamP p α ^ K * statSyracuseDensity p c α (B - 1) (r % p ^ B)) by
        field_simp [hhr.ne', hne_hrm, (pow_pos hlam_pos K).ne']]
  exact div_le_div_of_nonneg_right (hpow K r hr)
    (mul_nonneg (pow_pos hlam_pos K).le (hposB _ hrm).le)

/-! ## 2. Theorem 3: Pointwise `K`-Step Harmonic Renyi Bellman Quotient Ceiling -/

/-- **Theorem 3 (`bellman_quotient_harmonic_renyi_ceiling`):**
For every `K ≥ B`, real `s ≥ 1`, exact level-`B` Bellman eigenpair `(μ, v)`, and strictly
positive `h_{B-1+K}`, every `u ∈ (ℤ/p^Bℤ)ˣ` satisfies `1 ≤ H_{B, K, s}(u)` and
`ρ^{K s} q(u)^s H_{B, K, s}(u) ≤ E_{π_{B-1}}[q^s]`. -/
theorem bellman_quotient_harmonic_renyi_ceiling {p B K : ℕ} {c : ℤ} {α μ s : ℝ} {v : ℕ → ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hB : 1 ≤ B) (hBK : B ≤ K) (hα : 0 < α) (hs : 1 ≤ s)
    (he : IsExactBellmanEigenpair p c B α μ v)
    (hposBK : ∀ r ∈ coprimeModP p (B + K), 0 < statSyracuseDensity p c α (B - 1 + K) r)
    {u : ℕ} (hu : u ∈ coprimeModP p B) :
    let q := bellmanStatQuotient p c B α v
    let ρ := μ / kirchhoffLamP p α
    1 ≤ doobHarmonicFactor p c α B K s u ∧
    ρ ^ ((K : ℝ) * s) * (q u) ^ s * doobHarmonicFactor p c α B K s u ≤
      statPiMean p c α (B - 1) (fun w => (q w) ^ s) := by
  have hlam_pos := kirchhoffLamP_pos hp hα
  have hρ_pos : 0 < μ / kirchhoffLamP p α := div_pos he.1 hlam_pos
  have hpK_pos : (0 : ℝ) < ((p ^ K : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos K
  have hposB : ∀ w ∈ coprimeModP p B, 0 < statSyracuseDensity p c α (B - 1) w :=
    fun w hw => statSyracuseDensity_pos_of_lift_pos hp hp_odd hc hB hα K 0
      (fun r hr => by simpa [Nat.zero_add] using hposBK r (by simpa [Nat.zero_add] using hr))
      w (by simpa [Nat.add_zero] using hw)
  have hhu := hposB u hu
  have hq_pos : 0 < bellmanStatQuotient p c B α v u := div_pos (he.2.1 u hu) hhu
  have hγ_pos_t : ∀ t ∈ Finset.range (p ^ K), 0 < statStepRatio p c α B K (u + t * p ^ B) :=
    fun t ht => by
      have hrm : (u + t * p ^ B) % p ^ B = u := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hu).1]
      unfold statStepRatio; rw [show B + K - 1 = B - 1 + K by omega, hrm]
      exact div_pos (hposBK _ (lift_pow_mem_coprimeModP hp hB hu ht)) hhu
  have hmean_γ : (1 / ((p ^ K : ℕ) : ℝ)) *
      ∑ t ∈ Finset.range (p ^ K), statStepRatio p c α B K (u + t * p ^ B) = 1 := by
    have h1 := doobStatMarkovIterOp_fiber_mean_eq hp hp_odd hc hB hBK hα (fun _ => 1) hu hhu
    have hpi1 : statPiMean p c α (B - 1) (fun _ => 1) = 1 := by
      unfold statPiMean; simp only [mul_one]
      exact statSyracuseDensity_mean_eq_one hp hp_odd hc hα (B - 1)
    have hcongr : ∑ t ∈ Finset.range (p ^ K),
          statStepRatio p c α B K (u + t * p ^ B) *
            doobStatMarkovIterOp p c B K α (fun _ => 1) (u + t * p ^ B) =
        ∑ t ∈ Finset.range (p ^ K), statStepRatio p c α B K (u + t * p ^ B) :=
      Finset.sum_congr rfl fun t ht => by
        have hr := lift_pow_mem_coprimeModP hp hB hu ht
        have hone : doobStatMarkovIterOp p c B K α (fun _ => 1) (u + t * p ^ B) = 1 := by
          unfold doobStatMarkovIterOp; simp only [one_mul]
          rw [← div_div, ← statSyracuseDensity_add_eq (c := c) hp hB hα K (u + t * p ^ B),
              div_self (hposBK _ hr).ne']
        rw [hone, mul_one]
    rw [hpi1, hcongr] at h1; exact h1
  constructor
  · let wt : ℕ → ℝ := fun t => statStepRatio p c α B K (u + t * p ^ B) / ((p ^ K : ℕ) : ℝ)
    have hwt_nn : ∀ t ∈ Finset.range (p ^ K), 0 ≤ wt t :=
      fun t ht => div_nonneg (hγ_pos_t t ht).le hpK_pos.le
    have hwt_sum : ∑ t ∈ Finset.range (p ^ K), wt t = 1 := by
      dsimp only [wt]; rw [← Finset.sum_div]; simpa [div_eq_inv_mul] using hmean_γ
    have hj := (convexOn_rpow hs).map_sum_le hwt_nn hwt_sum
      (fun t ht => Set.mem_Ici.mpr (inv_nonneg.mpr (hγ_pos_t t ht).le))
    have hlhs_1 : ∑ t ∈ Finset.range (p ^ K),
        wt t * (statStepRatio p c α B K (u + t * p ^ B))⁻¹ = 1 := by
      calc _ = ∑ _t ∈ Finset.range (p ^ K), (1 / ((p ^ K : ℕ) : ℝ)) :=
              Finset.sum_congr rfl fun t ht => by
                dsimp only [wt]; field_simp [(hγ_pos_t t ht).ne', hpK_pos.ne']
        _ = 1 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hpK_pos.ne']
    have hrhs_H : ∑ t ∈ Finset.range (p ^ K),
        wt t * ((statStepRatio p c α B K (u + t * p ^ B))⁻¹) ^ s =
        doobHarmonicFactor p c α B K s u := by
      unfold doobHarmonicFactor; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hg := hγ_pos_t t ht; dsimp only [wt]
      rw [Real.inv_rpow hg.le, Real.rpow_sub hg, Real.rpow_one]; ring
    change (∑ t ∈ Finset.range (p ^ K), wt t * (statStepRatio p c α B K (u + t * p ^ B))⁻¹) ^ s ≤
      ∑ t ∈ Finset.range (p ^ K), wt t * ((statStepRatio p c α B K (u + t * p ^ B))⁻¹) ^ s at hj
    rw [hlhs_1, Real.one_rpow, hrhs_H] at hj; exact hj
  · calc (μ / kirchhoffLamP p α) ^ ((K : ℝ) * s) * (bellmanStatQuotient p c B α v u) ^ s *
            doobHarmonicFactor p c α B K s u
        = (1 / ((p ^ K : ℕ) : ℝ)) * ∑ t ∈ Finset.range (p ^ K),
            (μ / kirchhoffLamP p α) ^ ((K : ℝ) * s) * (bellmanStatQuotient p c B α v u) ^ s *
              (statStepRatio p c α B K (u + t * p ^ B)) ^ (1 - s) := by
          unfold doobHarmonicFactor
          rw [← mul_assoc, mul_comm _ (1 / ((p ^ K : ℕ) : ℝ)), mul_assoc, Finset.mul_sum]
      _ ≤ (1 / ((p ^ K : ℕ) : ℝ)) * ∑ t ∈ Finset.range (p ^ K),
            statStepRatio p c α B K (u + t * p ^ B) *
              (doobStatMarkovIterOp p c B K α (bellmanStatQuotient p c B α v) (u + t * p ^ B)) ^ s := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht => ?_) (by positivity)
          have hr := lift_pow_mem_coprimeModP hp hB hu ht
          have hrm : (u + t * p ^ B) % p ^ B = u := by
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hu).1]
          have hγ := hγ_pos_t t ht
          have hstep := bellman_iter_admissible_doob hp hp_odd hc hB hα he hposB hposBK hr
          rw [hrm] at hstep
          have hdiv : ((μ / kirchhoffLamP p α) ^ K * bellmanStatQuotient p c B α v u) /
                statStepRatio p c α B K (u + t * p ^ B) ≤
              doobStatMarkovIterOp p c B K α (bellmanStatQuotient p c B α v) (u + t * p ^ B) :=
            (div_le_iff₀ hγ).mpr (by linarith [hstep])
          have hpow_s := Real.rpow_le_rpow
            (div_nonneg (mul_nonneg (pow_nonneg hρ_pos.le K) hq_pos.le) hγ.le)
            hdiv (by linarith : 0 ≤ s)
          rw [Real.div_rpow (mul_nonneg (pow_nonneg hρ_pos.le K) hq_pos.le) hγ.le,
              Real.mul_rpow (pow_nonneg hρ_pos.le K) hq_pos.le,
              ← Real.rpow_natCast (μ / kirchhoffLamP p α) K, ← Real.rpow_mul hρ_pos.le] at hpow_s
          have hmul := mul_le_mul_of_nonneg_left hpow_s hγ.le
          have hγ_eq : statStepRatio p c α B K (u + t * p ^ B) /
                (statStepRatio p c α B K (u + t * p ^ B)) ^ s =
              (statStepRatio p c α B K (u + t * p ^ B)) ^ (1 - s) := by
            rw [Real.rpow_sub hγ, Real.rpow_one]
          rw [show statStepRatio p c α B K (u + t * p ^ B) *
                ((μ / kirchhoffLamP p α) ^ ((K : ℝ) * s) * bellmanStatQuotient p c B α v u ^ s /
                  statStepRatio p c α B K (u + t * p ^ B) ^ s) =
                (μ / kirchhoffLamP p α) ^ ((K : ℝ) * s) * bellmanStatQuotient p c B α v u ^ s *
                  (statStepRatio p c α B K (u + t * p ^ B) /
                    statStepRatio p c α B K (u + t * p ^ B) ^ s) by ring, hγ_eq] at hmul
          exact hmul
      _ ≤ (1 / ((p ^ K : ℕ) : ℝ)) * ∑ t ∈ Finset.range (p ^ K),
            statStepRatio p c α B K (u + t * p ^ B) *
              doobStatMarkovIterOp p c B K α (fun w => (bellmanStatQuotient p c B α v w) ^ s) (u + t * p ^ B) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht =>
            mul_le_mul_of_nonneg_left (doobStatMarkovIterOp_rpow_le hp hp_odd hc hB hα hs hposBK K le_rfl _
              (lift_pow_mem_coprimeModP hp hB hu ht) _ (fun w hw => (div_pos (he.2.1 w hw) (hposB w hw)).le))
              (hγ_pos_t t ht).le) (by positivity)
      _ = statPiMean p c α (B - 1) (fun w => (bellmanStatQuotient p c B α v w) ^ s) :=
          doobStatMarkovIterOp_fiber_mean_eq hp hp_odd hc hB hBK hα _ hu hhu

/-! ## 3. Theorem 6: `p = 3` vs. `∀ p ≥ 5` Foil-2 Reversed-KL Dichotomy at `α = 1` -/

/-- **Theorem 6 (`p3_vs_pge5_alpha1_policy_reversed_kl_dichotomy`):**
Unconditional separation at `α = 1` between `p = 3` and every odd prime `p ≥ 5`. -/
theorem p3_vs_pge5_alpha1_policy_reversed_kl_dichotomy :
    (∀ {c : ℤ} {B : ℕ}, ¬ ((3 : ℤ) ∣ c) →
      ∀ r ∈ coprimeModP 3 (B + 1), 0 < statSyracuseDensity 3 c 1 B r) ∧
    (∀ {c : ℤ} {B : ℕ} {μ : ℝ} {v : ℕ → ℝ} {σ_pol : ℕ → ℕ} {μ_pol : ℕ → ℝ},
      ¬ ((3 : ℤ) ∣ c) → 2 ≤ B →
      IsExactBellmanEigenpair 3 c B 1 μ v →
      IsOptimalBellmanPolicy 3 B c 1 μ v σ_pol →
      IsPolicyStationaryProb 3 B c 1 σ_pol μ_pol →
      Real.log ((μ / kirchhoffLamP 3 1)⁻¹) =
        (policyReversedKL 3 c 1 B σ_pol μ_pol - Real.log (3 : ℝ)) -
        policyJensenGap 3 c 1 B σ_pol μ_pol (bellmanStatQuotient 3 c B 1 v)) ∧
    (∀ {p B : ℕ} {c : ℤ} {μ : ℝ} {v : ℕ → ℝ} {σ_pol : ℕ → ℕ} {μ_pol : ℕ → ℝ},
      p.Prime → 5 ≤ p → ¬ ((p : ℤ) ∣ c) → 2 ≤ B →
      IsExactBellmanEigenpair p c B 1 μ v →
      (∀ r ∈ coprimeModP p (B + 1), 0 < statSyracuseDensity p c 1 B r) →
      IsOptimalBellmanPolicy p B c 1 μ v σ_pol →
      IsPolicyStationaryProb p B c 1 σ_pol μ_pol →
      ∑ u ∈ coprimeModP p B, μ_pol u * Real.log (statStepRatio p c 1 B 1 (σ_pol u)) ≤
        Real.log (39 / 40 : ℝ) ∧
      Real.log (p : ℝ) + Real.log (40 / 39 : ℝ) ≤ policyReversedKL p c 1 B σ_pol μ_pol) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c B hc r hr
    exact statSyracuseDensity_three_one_pos hc (by simpa [add_comm] using hr)
  · intro c B μ v σ_pol μ_pol hc hB he hopt hstat
    exact (bellman_log_inv_rho_exact_reversed_kl_formula (by decide) (by decide) hc hB one_pos he
      (fun r hr => statSyracuseDensity_three_one_pos hc (by simpa [add_comm] using hr))
      hopt hstat).1
  · intro p B c μ v σ_pol μ_pol hp hp5 hc hB he hposB hopt hstat
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have hlam1 : kirchhoffLamP p 1 = 1 := by unfold kirchhoffLamP; norm_num
    have hμ_lt : μ < 39 / 40 :=
      ((p3_vs_pge5_alpha1_rank1_ceiling_dichotomy.2.1 hp hp5 hc (by omega)).2.2 he).1
    have hll := bellman_log_inv_rho_exact_reversed_kl_formula hp hp_odd hc hB one_pos he hposB hopt hstat
    have hkl := (bellman_policy_reversed_kl_chain_rule hp hp_odd hc (by omega) one_pos hposB hopt.1 hstat).1
    have hlog_le : Real.log (μ / kirchhoffLamP p 1) ≤ Real.log (39 / 40 : ℝ) := by
      rw [hlam1, div_one]; exact Real.log_le_log he.1 hμ_lt.le
    have hgam_le : ∑ u ∈ coprimeModP p B, μ_pol u * Real.log (statStepRatio p c 1 B 1 (σ_pol u)) ≤
        Real.log (39 / 40 : ℝ) := hll.2.2.trans hlog_le
    refine ⟨hgam_le, ?_⟩
    have hinv : Real.log (40 / 39 : ℝ) = -Real.log (39 / 40 : ℝ) := by
      rw [show (40 / 39 : ℝ) = (39 / 40 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith [hkl, hgam_le, hinv]

/-! ## 4. Principal Declaration `#665` -/

/-- **Principal Declaration `#665` (`krasikov_doob_tower_nilpotency_and_policy_kl_core`):**
Bundles Doob tower conditional-expectation intertwining, `L²(π)` Pythagoras, `B`-step rank-1
nilpotency of `A_B = Π_B ∘ P_B`, pointwise `K`-step harmonic Renyi Bellman quotient ceiling
(`s ≥ 1`), exact optimal-policy log-Laplace identity, exact parameter-free time-reversed kernel
KL chain rule with section-mass lower bound, and the `p = 3` vs. `∀ p ≥ 5` Foil-2 dichotomy at
`α = 1` (`collatz_conjecture_closed = false`). -/
theorem krasikov_doob_tower_nilpotency_and_policy_kl_core :
    (∀ {p B : ℕ} {c : ℤ} {α : ℝ} (f : ℕ → ℝ) {r : ℕ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 0 < α → r ∈ coprimeModP p (B + 1) →
      doobCondExp p c α (B + 1) (doobStatMarkovOp p c (B + 1) α f) r =
        doobStatMarkovOp p c B α (doobCondExp p c α B f) r) ∧
    (∀ {p B : ℕ} {c : ℤ} {α : ℝ} (f : ℕ → ℝ),
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → 0 < α →
      statPiMean p c α B (fun r => (doobFiberAvgOp p c α (B + 1) f r) ^ 2) ≤
        statPiMean p c α B (fun r => (doobStatMarkovOp p c B α (doobCondExp p c α B f) r) ^ 2) ∧
      statPiMean p c α B (fun r => (f r) ^ 2) -
          statPiMean p c α (B - 1) (fun u => (doobCondExp p c α B f u) ^ 2) =
        statPiMean p c α B (fun r => (f r - doobCondExp p c α B f (r % p ^ B)) ^ 2)) ∧
    (∀ {p B K : ℕ} {c : ℤ} {α : ℝ} (f : ℕ → ℝ) {u : ℕ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → B ≤ K → 0 < α → u ∈ coprimeModP p B →
      0 < statSyracuseDensity p c α (B - 1) u →
      doobFiberAvgOpIter p c α B K f u = statPiMean p c α (B - 1) f) ∧
    (∀ {p B K : ℕ} {c : ℤ} {α μ s : ℝ} {v : ℕ → ℝ} {u : ℕ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 1 ≤ B → B ≤ K → 0 < α → 1 ≤ s →
      IsExactBellmanEigenpair p c B α μ v →
      (∀ r ∈ coprimeModP p (B + K), 0 < statSyracuseDensity p c α (B - 1 + K) r) →
      u ∈ coprimeModP p B →
      1 ≤ doobHarmonicFactor p c α B K s u ∧
      (μ / kirchhoffLamP p α) ^ ((K : ℝ) * s) * (bellmanStatQuotient p c B α v u) ^ s *
          doobHarmonicFactor p c α B K s u ≤
        statPiMean p c α (B - 1) (fun w => (bellmanStatQuotient p c B α v w) ^ s)) ∧
    (∀ {p B : ℕ} {c : ℤ} {α μ : ℝ} {v : ℕ → ℝ} {σ_pol : ℕ → ℕ} {μ_pol : ℕ → ℝ},
      p.Prime → p % 2 = 1 → ¬ ((p : ℤ) ∣ c) → 2 ≤ B → 0 < α →
      IsExactBellmanEigenpair p c B α μ v →
      (∀ r ∈ coprimeModP p (B + 1), 0 < statSyracuseDensity p c α B r) →
      IsOptimalBellmanPolicy p B c α μ v σ_pol →
      IsPolicyStationaryProb p B c α σ_pol μ_pol →
      Real.log ((μ / kirchhoffLamP p α)⁻¹) =
        (policyReversedKL p c α B σ_pol μ_pol - Real.log (p : ℝ)) -
        policyJensenGap p c α B σ_pol μ_pol (bellmanStatQuotient p c B α v) ∧
      ∑ w ∈ coprimeModP p B, μ_pol w * (-Real.log (policySectionMass p c α B σ_pol w)) ≤
        policyReversedKL p c α B σ_pol μ_pol) ∧
    (∀ {p B : ℕ} {c : ℤ} {μ : ℝ} {v : ℕ → ℝ} {σ_pol : ℕ → ℕ} {μ_pol : ℕ → ℝ},
      p.Prime → 5 ≤ p → ¬ ((p : ℤ) ∣ c) → 2 ≤ B →
      IsExactBellmanEigenpair p c B 1 μ v →
      (∀ r ∈ coprimeModP p (B + 1), 0 < statSyracuseDensity p c 1 B r) →
      IsOptimalBellmanPolicy p B c 1 μ v σ_pol →
      IsPolicyStationaryProb p B c 1 σ_pol μ_pol →
      ∑ u ∈ coprimeModP p B, μ_pol u * Real.log (statStepRatio p c 1 B 1 (σ_pol u)) ≤
        Real.log (39 / 40 : ℝ) ∧
      Real.log (p : ℝ) + Real.log (40 / 39 : ℝ) ≤ policyReversedKL p c 1 B σ_pol μ_pol) :=
  ⟨fun f _ hp ho hc hB hα hr => doobCondExp_intertwines_markov hp ho hc hB hα f hr,
   fun f hp ho hc hB hα =>
     ⟨(doobFiberAvgOp_l2_le_prev_markov hp ho hc hB hα f).1,
      (doobCondExp_pythagoras hp ho hc hB hα f).1⟩,
   fun f _ hp ho hc hB hBK hα hu hpos =>
     (doobFiberAvgOpIter_rank_one_nilpotent hp ho hc hB hBK hα f hu).1 hpos,
   fun hp ho hc hB hBK hα hs he hposBK hu =>
     bellman_quotient_harmonic_renyi_ceiling hp ho hc hB hBK hα hs he hposBK hu,
   fun hp ho hc hB hα he hposB hopt hstat =>
     ⟨(bellman_log_inv_rho_exact_reversed_kl_formula hp ho hc hB hα he hposB hopt hstat).1,
      bellman_policy_reversed_kl_ge_neg_log_section_mass hp ho hc (by omega) hα hposB hopt.1 hstat⟩,
   fun hp hp5 hc hB he hposB hopt hstat =>
     p3_vs_pge5_alpha1_policy_reversed_kl_dichotomy.2.2 hp hp5 hc hB he hposB hopt hstat⟩

end

end CollatzAnalytic.KrasikovDoobTowerNilpotencyAndPolicyKLCore

-- APAF Bioinformatics | KrasikovDoobTowerNilpotencyAndPolicyKLCore.lean | Approved | 2026-12-25
