/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TowerSyracIterDistEquivalenceAndLpMomentCore
import CollatzAnalytic.MartingaleDifferenceTraceAndStarvationEscapeCore

/-!
# Doob `$L^{3/2}$` Maximal Inequality & Unconditional `log X`-Free Tree Win-Win (`Track 59B`, `#423`)

Replaces `$L^2$` Doob Cauchy-Schwarz (`#419`) with subcritical `$L^{3/2}$` Doob Maximal + `(3/2, 3)`
Hölder bounds using `#421`, **unconditionally eliminating `log X`** from the right branch of `#419`:

1. **`tower_doob_l32_maximal_inequality` & `unconditional_towerMaxEnv_l32_uniform_bound`:**
   Proves purely algebraically via `(a^3 - b^3) ≤ 3 (a - b) a^2` and `(A - B)^2 (A + 2B) ≥ 0` that
   `𝔼_K[(V_*^(K))^(3/2)] ≤ (27 / 4) * 𝔼_K[(v^(K))^(3/2)]` (`∀ K ≥ 1`), and chains `#421` (`p = 3/2`)
   to produce a **`K`-independent** constant `M_{3/2} > 0` bounding `𝔼_K[(V_*^(K))^(3/2)] ≤ M_{3/2}`.
2. **`holder_three_halves_finset` & `optStopTerm2_doob_l32_log_free_bound`:**
   Proves the `(3/2, 3)` double-Cauchy-Schwarz inequality `(∑ f)^3 ≤ |S| * (∑ f^(3/2))^2` (`f ≥ 0`)
   and derives `(optStopTerm2 w X d)^3 ≤ C_top * w^3 * (|oddAllSet w X| / X)` (`∀ d ≤ Nat.log 3 X`).
3. **`unconditional_doob_l32_log_free_empirical_win_win` & `#423`:**
   Proves unconditionally (`0` premises) that for every non-periodic odd `3`-coprime `w ≥ 5` and
   `X ≥ max w 9`, with `D := Nat.log 3 X` and `vBar := (∑ d ∈ Icc 1 D, v^(d+1)(w)) / D`, either
   `(vBar / (56 * log 3 * w)) * log X ≤ logHarmonicSum (ReachesSeed w) X` or
   `c₂ * (vBar / w)^3 * X ≤ |oddAllSet w X|` (`log X` completely gone!), plus the corollary under
   `PointwiseSeedCesaroTowerFloor`.
-/

namespace CollatzAnalytic.DoobSubcriticalLpMaximalAndLogFreeTreeDensityCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.TwoPowOrderModThreePowLTEBase
open CollatzAnalytic.ModThreePowMartingaleOrthogonalityAndSingularityCore
open CollatzAnalytic.BackwardTreeGenerationDisjointnessAndPathExcessBase
open CollatzAnalytic.TreeMartingaleExactDualityAndOptionalStoppingCore
open CollatzAnalytic.CriticalAlphaOneTreeGrowthAndErdosReciprocalCore
open CollatzAnalytic.DoobMaximalTopShellInjectivityAndLiminfAlphaOneCore
open CollatzAnalytic.SyracuseSiblingRayRenormalisationAndMod27TaoClosureCore
open CollatzAnalytic.TowerSyracIterDistEquivalenceAndLpMomentCore
open CollatzAnalytic.MartingaleDifferenceTraceAndStarvationEscapeCore

/-! ## 1. Shared Algebraic Finset Cauchy-Schwarz, `(3/2, 3)` Hölder, & Martingale Helpers -/

lemma finset_sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have hsq : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hinner : ∀ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      (s.card : ℝ) * (f x) ^ 2 - 2 * f x * ∑ y ∈ s, f y + ∑ y ∈ s, (f y) ^ 2 := fun x _ => by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
  have houter : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 - 2 * (∑ x ∈ s, f x) ^ 2 := by
    rw [Finset.sum_congr rfl hinner]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
    have hmid : ∑ x ∈ s, 2 * f x * ∑ y ∈ s, f y = 2 * (∑ x ∈ s, f x) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [hmid]; ring
  linarith only [hsq, houter]

/-- Double-Cauchy-Schwarz `(3/2, 3)` Hölder inequality:
`(∑ x ∈ s, f x)^3 ≤ s.card * (∑ x ∈ s, (f x)^(3/2))^2` for `f ≥ 0`. -/
theorem holder_three_halves_finset {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    (∑ x ∈ s, f x) ^ 3 ≤ (s.card : ℝ) * (∑ x ∈ s, (f x) ^ (3 / 2 : ℝ)) ^ 2 := by
  let g : α → ℝ := fun x => (f x) ^ (3 / 4 : ℝ)
  let h : α → ℝ := fun x => (f x) ^ (1 / 4 : ℝ)
  have h_prod : ∑ x ∈ s, g x * h x = ∑ x ∈ s, f x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hfx := hf x hx
    dsimp [g, h]
    rcases eq_or_lt_of_le hfx with h0 | hpos
    · rw [← h0, Real.zero_rpow (by norm_num), zero_mul]
    · rw [← Real.rpow_add hpos]
      norm_num
  have h_gsq : ∑ x ∈ s, (g x) ^ 2 = ∑ x ∈ s, (f x) ^ (3 / 2 : ℝ) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hfx := hf x hx
    dsimp [g]
    rw [← Real.rpow_natCast ((f x) ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hfx]
    norm_num
  have h_hsq : ∑ x ∈ s, (h x) ^ 2 = ∑ x ∈ s, (f x) ^ (1 / 2 : ℝ) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hfx := hf x hx
    dsimp [h]
    rw [← Real.rpow_natCast ((f x) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hfx]
    norm_num
  have hcs1 : (∑ x ∈ s, g x * h x) ^ 2 ≤ (∑ x ∈ s, (g x) ^ 2) * (∑ x ∈ s, (h x) ^ 2) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq s g h
    simpa [sq] using this
  have hcs2 : (∑ x ∈ s, (h x) ^ 2) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, f x := by
    have hc := finset_sq_sum_le_card_mul_sum_sq s (fun x => (f x) ^ (1 / 2 : ℝ))
    have h4 : ∑ x ∈ s, ((f x) ^ (1 / 2 : ℝ)) ^ 2 = ∑ x ∈ s, f x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Real.rpow_natCast ((f x) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (hf x hx)]
      norm_num
    rw [h4] at hc
    rw [h_hsq]
    exact hc
  rw [h_prod, h_gsq] at hcs1
  set S1 : ℝ := ∑ x ∈ s, f x
  set S32 : ℝ := ∑ x ∈ s, (f x) ^ (3 / 2 : ℝ)
  set Sh : ℝ := ∑ x ∈ s, (h x) ^ 2
  have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg hf
  have hS32_nn : 0 ≤ S32 := Finset.sum_nonneg fun x hx => Real.rpow_nonneg (hf x hx) _
  have hSh_nn : 0 ≤ Sh := Finset.sum_nonneg fun x _ => sq_nonneg _
  rcases eq_or_lt_of_le hS1_nn with h0 | hpos
  · rw [← h0, zero_pow (by decide)]; positivity
  · have hsq4 : S1 ^ 4 ≤ S32 ^ 2 * ((s.card : ℝ) * S1) := by
      calc S1 ^ 4 = (S1 ^ 2) ^ 2 := by ring
        _ ≤ (S32 * Sh) ^ 2 := pow_le_pow_left₀ (by positivity) hcs1 2
        _ = S32 ^ 2 * Sh ^ 2 := by ring
        _ ≤ S32 ^ 2 * ((s.card : ℝ) * S1) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
    have hmul : S1 * S1 ^ 3 ≤ S1 * ((s.card : ℝ) * S32 ^ 2) := by
      linarith only [hsq4, show S1 * S1 ^ 3 = S1 ^ 4 by ring,
        show S1 * ((s.card : ℝ) * S32 ^ 2) = S32 ^ 2 * ((s.card : ℝ) * S1) by ring]
    exact le_of_mul_le_mul_left hmul hpos

lemma finset_Icc_telescoping (f : ℕ → ℝ) (hf0 : f 0 = 0) :
    ∀ K : ℕ, ∑ j ∈ Finset.Icc 1 K, (f j - f (j - 1)) = f K
  | 0 => by simp [hf0]
  | k + 1 => by
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), finset_Icc_telescoping f hf0 k]
      simp

lemma coprimeMean_lift_mod_eq {s : ℕ} (hs : 1 ≤ s) (f : ℕ → ℝ)
    (hf : ∀ r, f (r % 3 ^ s) = f r) :
    coprimeMean (s + 1) f = coprimeMean s f := by
  have hcard_p : (coprimeClasses s).card = 2 * 3 ^ (s - 1) := coprimeClasses_card hs
  have hcard_n : (coprimeClasses (s + 1)).card = 2 * 3 ^ s := coprimeClasses_card (by omega)
  have hcard_rel : ((coprimeClasses (s + 1)).card : ℝ) = 3 * ((coprimeClasses s).card : ℝ) := by
    have hpow : (3 : ℝ) ^ s = 3 * (3 : ℝ) ^ (s - 1) := by
      rw [← pow_succ' (3 : ℝ) (s - 1), show (s - 1) + 1 = s by omega]
    rw [hcard_p, hcard_n]; push_cast; rw [hpow]; ring
  have hcard_ne : ((coprimeClasses s).card : ℝ) ≠ 0 := by rw [hcard_p]; positivity
  have hsum : ∑ r ∈ coprimeClasses (s + 1), f r = 3 * ∑ r₀ ∈ coprimeClasses s, f r₀ := by
    rw [sum_coprimeClasses_succ hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₀ _ => ?_
    have h1 : f (r₀ + 3 ^ s) = f r₀ := by rw [← hf (r₀ + 3 ^ s), Nat.add_mod_right, hf]
    have h2 : f (r₀ + 2 * 3 ^ s) = f r₀ := by rw [← hf (r₀ + 2 * 3 ^ s), Nat.add_mul_mod_self_right, hf]
    rw [h1, h2]; ring
  unfold coprimeMean
  rw [hsum, hcard_rel]
  field_simp [hcard_ne]

lemma coprimeMean_martingale_tower_mul {j K : ℕ} (hj : 1 ≤ j) (hjK : j ≤ K) (g : ℕ → ℝ)
    (hg : ∀ r, g (r % 3 ^ j) = g r) :
    coprimeMean K (fun r => g r * towerEigVec j r) =
      coprimeMean K (fun r => g r * towerEigVec K r) := by
  induction K with
  | zero => omega
  | succ s ih =>
      rcases Nat.eq_or_lt_of_le hjK with rfl | hlt
      · rfl
      · have hs : j ≤ s := by omega
        have hg_s : ∀ r, g (r % 3 ^ s) = g r := fun r => by
          rw [← hg (r % 3 ^ s), Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow 3 hs), hg]
        have hstep : coprimeMean (s + 1) (fun r => g r * towerEigVec s r) =
            coprimeMean (s + 1) (fun r => g r * towerEigVec (s + 1) r) := by
          unfold coprimeMean
          congr 1
          rw [sum_coprimeClasses_succ (by omega : 1 ≤ s), sum_coprimeClasses_succ (by omega : 1 ≤ s)]
          refine Finset.sum_congr rfl fun r₀ hr₀ => ?_
          have hr0_3 : r₀ % 3 ≠ 0 := (mem_coprimeClasses_iff.mp hr₀).2
          have hg1 : g (r₀ + 3 ^ s) = g r₀ := by rw [← hg_s (r₀ + 3 ^ s), Nat.add_mod_right, hg_s]
          have hg2 : g (r₀ + 2 * 3 ^ s) = g r₀ := by rw [← hg_s (r₀ + 2 * 3 ^ s), Nat.add_mul_mod_self_right, hg_s]
          have hv1 : towerEigVec s (r₀ + 3 ^ s) = towerEigVec s r₀ := by
            rw [← towerEigVec_mod_eq (by omega : 1 ≤ s) (r₀ + 3 ^ s), Nat.add_mod_right,
              towerEigVec_mod_eq (by omega : 1 ≤ s)]
          have hv2 : towerEigVec s (r₀ + 2 * 3 ^ s) = towerEigVec s r₀ := by
            rw [← towerEigVec_mod_eq (by omega : 1 ≤ s) (r₀ + 2 * 3 ^ s), Nat.add_mul_mod_self_right,
              towerEigVec_mod_eq (by omega : 1 ≤ s)]
          have hmart := towerEigVec_martingale_fibre_avg s (by omega : 1 ≤ s) r₀ hr0_3
          have hsum_vec : towerEigVec (s + 1) r₀ + towerEigVec (s + 1) (r₀ + 3 ^ s) +
              towerEigVec (s + 1) (r₀ + 2 * 3 ^ s) = 3 * towerEigVec s r₀ := by linarith only [hmart]
          rw [hg1, hg2, hv1, hv2]
          calc g r₀ * towerEigVec s r₀ + g r₀ * towerEigVec s r₀ + g r₀ * towerEigVec s r₀
              = g r₀ * (3 * towerEigVec s r₀) := by ring
            _ = g r₀ * (towerEigVec (s + 1) r₀ + towerEigVec (s + 1) (r₀ + 3 ^ s) +
                  towerEigVec (s + 1) (r₀ + 2 * 3 ^ s)) := by rw [hsum_vec]
            _ = g r₀ * towerEigVec (s + 1) r₀ + g r₀ * towerEigVec (s + 1) (r₀ + 3 ^ s) +
                  g r₀ * towerEigVec (s + 1) (r₀ + 2 * 3 ^ s) := by ring
        have hlift1 : coprimeMean (s + 1) (fun r => g r * towerEigVec j r) =
            coprimeMean s (fun r => g r * towerEigVec j r) := by
          refine coprimeMean_lift_mod_eq (by omega : 1 ≤ s) _ fun r => ?_
          rw [hg_s r, ← towerEigVec_mod_eq hj (r % 3 ^ s),
            Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow 3 hs), towerEigVec_mod_eq hj]
        have hlift2 : coprimeMean (s + 1) (fun r => g r * towerEigVec s r) =
            coprimeMean s (fun r => g r * towerEigVec s r) := by
          refine coprimeMean_lift_mod_eq (by omega : 1 ≤ s) _ fun r => ?_
          rw [hg_s r, towerEigVec_mod_eq (by omega : 1 ≤ s)]
        rw [hlift1, ih hs, ← hlift2, hstep]

/-! ## 2. Algebraic Doob `$L^{3/2}$` Maximal Inequality & `K`-Independent Uniform Bound -/

/-- **Algebraic Finite-Filtration Doob's `$L^{3/2}$` Maximal Inequality (`Track 59B`, `#423`):**
For every `K ≥ 1`, `𝔼_K[(V_*^(K))^(3/2)] ≤ (27 / 4) * 𝔼_K[(v^(K))^(3/2)]`. -/
theorem tower_doob_l32_maximal_inequality {K : ℕ} (_hK : 1 ≤ K) :
    coprimeMean K (fun r => (towerMaxEnv K r) ^ (3 / 2 : ℝ)) ≤
      (27 / 4 : ℝ) * coprimeMean K (fun r => (towerEigVec K r) ^ (3 / 2 : ℝ)) := by
  have hstep_pt : ∀ j : ℕ, ∀ r : ℕ, 1 ≤ j →
      (towerMaxEnv j r) ^ (3 / 2 : ℝ) - (towerMaxEnv (j - 1) r) ^ (3 / 2 : ℝ) ≤
        3 * (((towerMaxEnv j r) ^ (1 / 2 : ℝ) - (towerMaxEnv (j - 1) r) ^ (1 / 2 : ℝ)) *
          towerEigVec j r) := by
    intro j r hj
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [show m + 1 - 1 = m by omega]
    have hm_nn := towerMaxEnv_nonneg m r
    rcases le_total (towerEigVec (m + 1) r) (towerMaxEnv m r) with hle | hlt
    · have hmax : towerMaxEnv (m + 1) r = towerMaxEnv m r := max_eq_left hle
      rw [hmax, sub_self, sub_self, zero_mul, mul_zero]
    · have hmax : towerMaxEnv (m + 1) r = towerEigVec (m + 1) r := max_eq_right hlt
      rw [hmax]
      set v := towerEigVec (m + 1) r
      set w := towerMaxEnv m r
      have hv_nn : 0 ≤ v := le_trans hm_nn hlt
      set a : ℝ := v ^ (1 / 2 : ℝ)
      set b : ℝ := w ^ (1 / 2 : ℝ)
      have ha_nn : 0 ≤ a := Real.rpow_nonneg hv_nn _
      have hb_nn : 0 ≤ b := Real.rpow_nonneg hm_nn _
      have ha2 : a ^ 2 = v := by
        dsimp [a]; rw [← Real.rpow_natCast (v ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hv_nn]; norm_num
      have ha3 : a ^ 3 = v ^ (3 / 2 : ℝ) := by
        dsimp [a]; rw [← Real.rpow_natCast (v ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hv_nn]; norm_num
      have hb3 : b ^ 3 = w ^ (3 / 2 : ℝ) := by
        dsimp [b]; rw [← Real.rpow_natCast (w ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hm_nn]; norm_num
      have hab : b ≤ a := Real.rpow_le_rpow hm_nn hlt (by norm_num)
      have hpoly : 0 ≤ (a - b) ^ 2 * (2 * a + b) :=
        mul_nonneg (sq_nonneg _) (by linarith only [ha_nn, hb_nn])
      have hdiff : a ^ 3 - b ^ 3 ≤ 3 * ((a - b) * a ^ 2) := by linarith only [hpoly]
      rw [← ha3, ← hb3, ← ha2]
      exact hdiff
  have hstep_mean : ∀ j ∈ Finset.Icc 1 K,
      coprimeMean K (fun r => (towerMaxEnv j r) ^ (3 / 2 : ℝ) - (towerMaxEnv (j - 1) r) ^ (3 / 2 : ℝ)) ≤
        3 * coprimeMean K (fun r =>
          ((towerMaxEnv j r) ^ (1 / 2 : ℝ) - (towerMaxEnv (j - 1) r) ^ (1 / 2 : ℝ)) * towerEigVec K r) := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjK⟩
    let g := fun r : ℕ => (towerMaxEnv j r) ^ (1 / 2 : ℝ) - (towerMaxEnv (j - 1) r) ^ (1 / 2 : ℝ)
    have hg_mod : ∀ r, g (r % 3 ^ j) = g r := fun r => by
      dsimp [g]
      rw [towerMaxEnv_mod_eq j r, ← towerMaxEnv_mod_eq (j - 1) (r % 3 ^ j),
        Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow 3 (by omega : j - 1 ≤ j)), towerMaxEnv_mod_eq]
    have hmean_le : coprimeMean K (fun r => (towerMaxEnv j r) ^ (3 / 2 : ℝ) -
          (towerMaxEnv (j - 1) r) ^ (3 / 2 : ℝ)) ≤
        coprimeMean K (fun r => 3 * (g r * towerEigVec j r)) := by
      unfold coprimeMean
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => hstep_pt j r hj1)
        (Nat.cast_nonneg ((coprimeClasses K).card))
    have hmul_eq : coprimeMean K (fun r => 3 * (g r * towerEigVec j r)) =
        3 * coprimeMean K (fun r => g r * towerEigVec K r) := by
      have hlin : coprimeMean K (fun r => 3 * (g r * towerEigVec j r)) =
          3 * coprimeMean K (fun r => g r * towerEigVec j r) := by
        unfold coprimeMean; rw [← Finset.mul_sum, mul_div_assoc]
      rw [hlin, coprimeMean_martingale_tower_mul hj1 hjK g hg_mod]
    exact hmean_le.trans_eq hmul_eq
  have hsum_mean := Finset.sum_le_sum hstep_mean
  have htel_lhs : ∑ j ∈ Finset.Icc 1 K,
      coprimeMean K (fun r => (towerMaxEnv j r) ^ (3 / 2 : ℝ) - (towerMaxEnv (j - 1) r) ^ (3 / 2 : ℝ)) =
      coprimeMean K (fun r => (towerMaxEnv K r) ^ (3 / 2 : ℝ)) := by
    have hpt_tel : ∀ r : ℕ, ∑ j ∈ Finset.Icc 1 K,
        ((towerMaxEnv j r) ^ (3 / 2 : ℝ) - (towerMaxEnv (j - 1) r) ^ (3 / 2 : ℝ)) =
        (towerMaxEnv K r) ^ (3 / 2 : ℝ) := fun r =>
      finset_Icc_telescoping (fun j => (towerMaxEnv j r) ^ (3 / 2 : ℝ))
        (by simp [towerMaxEnv, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]) K
    unfold coprimeMean
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun r _ => hpt_tel r
  have htel_rhs : ∑ j ∈ Finset.Icc 1 K,
      3 * coprimeMean K (fun r =>
        ((towerMaxEnv j r) ^ (1 / 2 : ℝ) - (towerMaxEnv (j - 1) r) ^ (1 / 2 : ℝ)) * towerEigVec K r) =
      3 * coprimeMean K (fun r => (towerMaxEnv K r) ^ (1 / 2 : ℝ) * towerEigVec K r) := by
    have hpt_tel : ∀ r : ℕ, ∑ j ∈ Finset.Icc 1 K,
        ((towerMaxEnv j r) ^ (1 / 2 : ℝ) - (towerMaxEnv (j - 1) r) ^ (1 / 2 : ℝ)) =
        (towerMaxEnv K r) ^ (1 / 2 : ℝ) := fun r =>
      finset_Icc_telescoping (fun j => (towerMaxEnv j r) ^ (1 / 2 : ℝ))
        (by simp [towerMaxEnv]) K
    rw [← Finset.mul_sum]
    congr 1
    unfold coprimeMean
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_mul, hpt_tel r]
  have hyoung : 3 * coprimeMean K (fun r => (towerMaxEnv K r) ^ (1 / 2 : ℝ) * towerEigVec K r) ≤
      (1 / 9 : ℝ) * coprimeMean K (fun r => (towerMaxEnv K r) ^ (3 / 2 : ℝ)) +
        6 * coprimeMean K (fun r => (towerEigVec K r) ^ (3 / 2 : ℝ)) := by
    have hpt_young : ∀ r ∈ coprimeClasses K,
        3 * ((towerMaxEnv K r) ^ (1 / 2 : ℝ) * towerEigVec K r) ≤
          (1 / 9 : ℝ) * (towerMaxEnv K r) ^ (3 / 2 : ℝ) + 6 * (towerEigVec K r) ^ (3 / 2 : ℝ) := by
      intro r _
      have hm_nn := towerMaxEnv_nonneg K r
      have hv_nn := towerEigVec_nonneg _hK r
      set A : ℝ := (towerMaxEnv K r) ^ (1 / 2 : ℝ)
      set B₀ : ℝ := (towerEigVec K r) ^ (1 / 2 : ℝ)
      set B : ℝ := 3 * B₀
      have hA_nn : 0 ≤ A := Real.rpow_nonneg hm_nn _
      have hB0_nn : 0 ≤ B₀ := Real.rpow_nonneg hv_nn _
      have hB_nn : 0 ≤ B := mul_nonneg (by norm_num) hB0_nn
      have hA3 : A ^ 3 = (towerMaxEnv K r) ^ (3 / 2 : ℝ) := by
        dsimp [A]; rw [← Real.rpow_natCast ((towerMaxEnv K r) ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hm_nn]; norm_num
      have hB02 : B₀ ^ 2 = towerEigVec K r := by
        dsimp [B₀]; rw [← Real.rpow_natCast ((towerEigVec K r) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hv_nn]; norm_num
      have hB03 : B₀ ^ 3 = (towerEigVec K r) ^ (3 / 2 : ℝ) := by
        dsimp [B₀]; rw [← Real.rpow_natCast ((towerEigVec K r) ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hv_nn]; norm_num
      have hcube : 0 ≤ (A - B) ^ 2 * (A + 2 * B) :=
        mul_nonneg (sq_nonneg _) (by linarith only [hA_nn, hB_nn])
      have hB2 : B ^ 2 = 9 * towerEigVec K r := by dsimp [B]; rw [mul_pow, hB02]; norm_num
      have hB3 : B ^ 3 = 27 * (towerEigVec K r) ^ (3 / 2 : ℝ) := by
        dsimp [B]; rw [mul_pow, hB03]; norm_num
      have h3AB : 3 * A * B ^ 2 ≤ A ^ 3 + 2 * B ^ 3 := by linarith only [hcube]
      rw [hB2, hA3, hB3] at h3AB
      change 3 * (A * towerEigVec K r) ≤ _
      linarith only [h3AB]
    unfold coprimeMean
    have hsum_le := Finset.sum_le_sum hpt_young
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
    have hdiv := div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg ((coprimeClasses K).card))
    linarith only [hdiv,
      mul_div_assoc (3 : ℝ) (∑ r ∈ coprimeClasses K, (towerMaxEnv K r) ^ (1 / 2 : ℝ) * towerEigVec K r)
        ((coprimeClasses K).card : ℝ),
      add_div ((1 / 9 : ℝ) * ∑ r ∈ coprimeClasses K, (towerMaxEnv K r) ^ (3 / 2 : ℝ))
        (6 * ∑ r ∈ coprimeClasses K, (towerEigVec K r) ^ (3 / 2 : ℝ))
        ((coprimeClasses K).card : ℝ),
      mul_div_assoc (1 / 9 : ℝ) (∑ r ∈ coprimeClasses K, (towerMaxEnv K r) ^ (3 / 2 : ℝ))
        ((coprimeClasses K).card : ℝ),
      mul_div_assoc (6 : ℝ) (∑ r ∈ coprimeClasses K, (towerEigVec K r) ^ (3 / 2 : ℝ))
        ((coprimeClasses K).card : ℝ)]
  rw [htel_lhs, htel_rhs] at hsum_mean
  linarith only [hsum_mean, hyoung]

/-- **Unconditional `K`-Independent `$L^{3/2}$` Uniform Doob Maximal Envelope (`0` Premises):**
`∃ M₃₂ > 0, ∀ K ≥ 1, 𝔼_K[(V_*^(K))^(3/2)] ≤ M₃₂`. -/
theorem unconditional_towerMaxEnv_l32_uniform_bound :
    ∃ M₃₂ : ℝ, 0 < M₃₂ ∧ ∀ K : ℕ, 1 ≤ K →
      coprimeMean K (fun r => (towerMaxEnv K r) ^ (3 / 2 : ℝ)) ≤ M₃₂ := by
  obtain ⟨C₃₂, hC_pos, hbd⟩ := unconditional_towerEigVec_lp_uniform_bound (p := 3 / 2) (by norm_num) (by norm_num)
  refine ⟨(27 / 4 : ℝ) * C₃₂, by positivity, fun K hK => ?_⟩
  exact (tower_doob_l32_maximal_inequality hK).trans
    (mul_le_mul_of_nonneg_left (hbd K hK) (by norm_num))

/-! ## 3. `log X`-Free `(3/2, 3)` `Term₂` Cube Bound & Zero-Premise Empirical Win-Win (`#423`) -/

/-- Shared Stage-1 Optional-Stopping Bound: `optStopTerm2 w X d` in terms of `oddAllSet w X`. -/
lemma optStopTerm2_le_two_div_three_X_mul_sum {w X d : ℕ}
    (hw5 : 5 ≤ w) (hw_odd : w % 2 = 1) (hw3 : w % 3 ≠ 0)
    (hnp : ∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) (hwX : w ≤ X) :
    optStopTerm2 w X d ≤
      (2 * (w : ℝ) / (3 * (X : ℝ))) *
        ∑ p ∈ oddAllSet w X, towerMaxEnv (d + 1) (topShellTarget X p) := by
  let U : Finset (List ℕ) := (Finset.range d).biUnion (interiorPaths w X)
  have hdisj : Set.PairwiseDisjoint (Finset.range d : Set ℕ) (interiorPaths w X) := fun j₁ _ j₂ _ hne => by
    change Disjoint (interiorPaths w X j₁) (interiorPaths w X j₂)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact hne ((mem_interiorPaths_spec (by omega) hp1).2.1.symm.trans
      (mem_interiorPaths_spec (by omega) hp2).2.1)
  have hU_spec : ∀ path ∈ U, validGenPath w path ∧ 1 ≤ genNode w path ∧ genNode w path ≤ X ∧
      (genNode w path) % 2 = 1 ∧ (genNode w path) % 3 ≠ 0 ∧ ReachesSeed w (genNode w path) := by
    intro path hp
    rcases Finset.mem_biUnion.mp hp with ⟨j, _, hjm⟩
    have hm := mem_interiorPaths_spec (by omega) hjm
    have hg := genNode_props hw5 hw_odd hw3 path hm.1
    exact ⟨hm.1, hm.2.2.1, hm.2.2.2, hg.2.1, hg.2.2.1, hg.2.2.2.1⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hterm_le : ∀ j ∈ Finset.range d, ∀ path ∈ interiorPaths w X j,
      (genWeight path / (2 : ℝ) ^ (minExitExp X (genNode w path) - 1)) *
        towerEigVec (d - j + 1) (topShellTarget X (genNode w path)) ≤
      (2 * (w : ℝ) / (3 * (X : ℝ))) * towerMaxEnv (d + 1) (topShellTarget X (genNode w path)) := by
    intro j hj path hp
    have hj_lt : j < d := Finset.mem_range.mp hj
    have hm := mem_interiorPaths_spec (by omega) hp
    set p := genNode w path
    have htb := topShellTarget_bounds hm.2.2.1 hm.2.2.2
    have hq_gt : 3 * (X : ℝ) < 2 * (topShellTarget X p : ℝ) := by
      exact_mod_cast (by have := htb.2.2.1; omega : 3 * X < 2 * topShellTarget X p)
    have hq_pos : (0 : ℝ) < (topShellTarget X p : ℝ) := by
      exact_mod_cast (by have := htb.2.2.1; omega : 0 < topShellTarget X p)
    have hw_bd := (genWeight_div_root_le_inv_node hw5 hw_odd hw3 path hm.1).1
    have hwt : genWeight path ≤ (w : ℝ) / (p : ℝ) := (div_le_iff₀ hw_pos).mp hw_bd |>.trans_eq (by ring)
    have hinv_q : (w : ℝ) / (p : ℝ) / (2 : ℝ) ^ (minExitExp X p - 1) ≤ 2 * (w : ℝ) / (3 * (X : ℝ)) := by
      have hqp_eq : (p : ℝ) * (2 : ℝ) ^ (minExitExp X p - 1) = (topShellTarget X p : ℝ) := by
        unfold topShellTarget; push_cast; ring
      calc (w : ℝ) / (p : ℝ) / (2 : ℝ) ^ (minExitExp X p - 1)
          = (w : ℝ) / (topShellTarget X p : ℝ) := by rw [div_div, hqp_eq]
        _ ≤ 2 * (w : ℝ) / (3 * (X : ℝ)) := by
            rw [div_le_div_iff₀ hq_pos (by positivity)]; nlinarith only [hq_gt, hw_pos]
    have hval_le : towerEigVec (d - j + 1) (topShellTarget X p) ≤ towerMaxEnv (d + 1) (topShellTarget X p) :=
      towerEigVec_le_towerMaxEnv (by omega) (by omega) _
    have hwt_div : genWeight path / (2 : ℝ) ^ (minExitExp X p - 1) ≤ 2 * (w : ℝ) / (3 * (X : ℝ)) :=
      (div_le_div_of_nonneg_right hwt (by positivity)).trans hinv_q
    exact mul_le_mul hwt_div hval_le (towerEigVec_nonneg (by omega) _) (by positivity)
  have hsum_U : optStopTerm2 w X d ≤ (2 * (w : ℝ) / (3 * (X : ℝ))) *
      ∑ path ∈ U, towerMaxEnv (d + 1) (topShellTarget X (genNode w path)) := by
    unfold optStopTerm2
    calc ∑ j ∈ Finset.range d, ∑ path ∈ interiorPaths w X j,
          (genWeight path / (2 : ℝ) ^ (minExitExp X (genNode w path) - 1)) *
            towerEigVec (d - j + 1) (topShellTarget X (genNode w path))
        ≤ ∑ j ∈ Finset.range d, ∑ path ∈ interiorPaths w X j,
            (2 * (w : ℝ) / (3 * (X : ℝ))) * towerMaxEnv (d + 1) (topShellTarget X (genNode w path)) :=
          Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun path hp => hterm_le j hj path hp
      _ = ∑ path ∈ U, (2 * (w : ℝ) / (3 * (X : ℝ))) *
            towerMaxEnv (d + 1) (topShellTarget X (genNode w path)) := (Finset.sum_biUnion hdisj).symm
      _ = (2 * (w : ℝ) / (3 * (X : ℝ))) *
            ∑ path ∈ U, towerMaxEnv (d + 1) (topShellTarget X (genNode w path)) := by rw [← Finset.mul_sum]
  have hinj_U : ∀ p₁ ∈ U, ∀ p₂ ∈ U, genNode w p₁ = genNode w p₂ → p₁ = p₂ := fun p₁ hp1 p₂ hp2 =>
    genNode_injective_all_depths hw5 hw_odd hw3 hnp (hU_spec p₁ hp1).1 (hU_spec p₂ hp2).1
  have hU_sub : U.image (genNode w) ⊆ oddAllSet w X := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨path, hp, rfl⟩
    obtain ⟨_, h1, hX, hodd, hcop3, hr⟩ := hU_spec path hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hX⟩, hcop3, hr⟩, hodd⟩
  have hsum_odd : ∑ path ∈ U, towerMaxEnv (d + 1) (topShellTarget X (genNode w path)) ≤
      ∑ p ∈ oddAllSet w X, towerMaxEnv (d + 1) (topShellTarget X p) := by
    have himg : ∑ p ∈ U.image (genNode w), towerMaxEnv (d + 1) (topShellTarget X p) =
        ∑ path ∈ U, towerMaxEnv (d + 1) (topShellTarget X (genNode w path)) :=
      Finset.sum_image (fun p₁ hp1 p₂ hp2 h => hinj_U p₁ hp1 p₂ hp2 h)
    rw [← himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg hU_sub (fun _ _ _ => towerMaxEnv_nonneg _ _)
  exact hsum_U.trans (mul_le_mul_of_nonneg_left hsum_odd (by positivity))

/-- Shared Stage-2 Top-Shell `(3/2, 3)` Hölder Bound for any odd `3`-coprime finset `S ⊆ [1, X]`. -/
lemma oddSet_towerMaxEnv_sum_cube_le {X d : ℕ} (S : Finset ℕ)
    (hS : ∀ p ∈ S, 1 ≤ p ∧ p ≤ X ∧ p % 2 = 1 ∧ p % 3 ≠ 0)
    (hX1 : 1 ≤ X) (hd_log : d ≤ Nat.log 3 X) :
    (∑ p ∈ S, towerMaxEnv (d + 1) (topShellTarget X p)) ^ 3 ≤
      16 * (S.card : ℝ) * (X : ℝ) ^ 2 *
        (coprimeMean (d + 1) (fun r => (towerMaxEnv (d + 1) r) ^ (3 / 2 : ℝ))) ^ 2 := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hhold := holder_three_halves_finset S
    (fun p => towerMaxEnv (d + 1) (topShellTarget X p)) (fun _ _ => towerMaxEnv_nonneg _ _)
  let Q_set := S.image (topShellTarget X)
  let B := (3 * X + 1) / 3 ^ (d + 1) + 1
  let box := Finset.range B ×ˢ coprimeClasses (d + 1)
  have hq_inj : ∀ p₁ ∈ S, ∀ p₂ ∈ S,
      topShellTarget X p₁ = topShellTarget X p₂ → p₁ = p₂ := fun p₁ hp1 p₂ hp2 heq =>
    topShellTarget_injective_on_odds X (hS p₁ hp1).2.2.1 (hS p₂ hp2).2.2.1 heq
  have hsum_q : ∑ q ∈ Q_set, (towerMaxEnv (d + 1) q) ^ (3 / 2 : ℝ) =
      ∑ p ∈ S, (towerMaxEnv (d + 1) (topShellTarget X p)) ^ (3 / 2 : ℝ) :=
    Finset.sum_image (fun p₁ hp1 p₂ hp2 h => hq_inj p₁ hp1 p₂ hp2 h)
  have hbox_map : ∑ q ∈ Q_set, (towerMaxEnv (d + 1) q) ^ (3 / 2 : ℝ) ≤
      ∑ qr ∈ box, (towerMaxEnv (d + 1) qr.2) ^ (3 / 2 : ℝ) := by
    let ψ : ℕ → ℕ × ℕ := fun q => (q / 3 ^ (d + 1), q % 3 ^ (d + 1))
    have hψ_inj : ∀ q₁ ∈ Q_set, ∀ q₂ ∈ Q_set, ψ q₁ = ψ q₂ → q₁ = q₂ := fun q₁ _ q₂ _ h => by
      set m := 3 ^ (d + 1)
      have ha : q₁ / m = q₂ / m := congrArg Prod.fst h
      have hb : q₁ % m = q₂ % m := congrArg Prod.snd h
      rw [← Nat.div_add_mod q₁ m, ← Nat.div_add_mod q₂ m, ha, hb]
    have hψ_mem : Q_set.image ψ ⊆ box := by
      intro qr hqr
      rcases Finset.mem_image.mp hqr with ⟨q, hq, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      have hp_sp := hS p hp
      have hp3 : p % 3 ≠ 0 := hp_sp.2.2.2
      have hq_le := (topShellTarget_bounds hp_sp.1 hp_sp.2.1).2.1
      have hq_div : topShellTarget X p / 3 ^ (d + 1) < B := by
        dsimp [B]; exact Nat.lt_succ_of_le (Nat.div_le_div_right hq_le)
      have hq_cop3 : topShellTarget X p % 3 ≠ 0 := by
        unfold topShellTarget
        have h2p : Nat.Coprime (2 ^ (minExitExp X p - 1)) 3 := (by decide : Nat.Coprime 2 3).pow_left _
        have h2_3 : (2 ^ (minExitExp X p - 1)) % 3 ≠ 0 := fun hz =>
          absurd (Nat.dvd_of_mod_eq_zero hz) ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp h2p.symm)
        rw [Nat.mul_mod]
        rcases (by omega : (2 ^ (minExitExp X p - 1)) % 3 = 1 ∨ (2 ^ (minExitExp X p - 1)) % 3 = 2) with h | h <;>
          rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h' | h' <;> simp [h, h']
      have hq_mod : topShellTarget X p % 3 ^ (d + 1) ∈ coprimeClasses (d + 1) := by
        refine mem_coprimeClasses_iff.mpr ⟨Nat.mod_lt _ (pow_pos (by decide) _), ?_⟩
        rwa [mod_three_of_mod_three_pow _ (d + 1) (by omega)]
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq_div, hq_mod⟩
    have h_eq : ∑ q ∈ Q_set, (towerMaxEnv (d + 1) q) ^ (3 / 2 : ℝ) =
        ∑ qr ∈ Q_set.image ψ, (towerMaxEnv (d + 1) qr.2) ^ (3 / 2 : ℝ) := by
      rw [Finset.sum_image hψ_inj]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp [ψ]; rw [towerMaxEnv_mod_eq]
    rw [h_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hψ_mem (fun _ _ _ => Real.rpow_nonneg (towerMaxEnv_nonneg _ _) _)
  have hbox_eval : ∑ qr ∈ box, (towerMaxEnv (d + 1) qr.2) ^ (3 / 2 : ℝ) =
      (B : ℝ) * ∑ r ∈ coprimeClasses (d + 1), (towerMaxEnv (d + 1) r) ^ (3 / 2 : ℝ) := by
    dsimp [box]; rw [Finset.sum_product]; dsimp only
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hB_card_le : (B : ℝ) * ((coprimeClasses (d + 1)).card : ℝ) ≤ 4 * (X : ℝ) := by
    have h3d_le : 3 ^ d ≤ X :=
      (Nat.pow_le_pow_right (by decide : 0 < 3) hd_log).trans
        (Nat.pow_log_le_self 3 (by omega : X ≠ 0))
    have hcard_k1 : (coprimeClasses (d + 1)).card = 2 * 3 ^ d := coprimeClasses_card (by omega)
    have hB_mul : B * (2 * 3 ^ d) ≤ 4 * X := by
      have h3p : 3 ^ (d + 1) = 3 * 3 ^ d := by rw [pow_succ']
      dsimp [B]; rw [h3p]
      have hdiv_le : (3 * X + 1) / (3 * 3 ^ d) * (3 * 3 ^ d) ≤ 3 * X + 1 := Nat.div_mul_le_self _ _
      have h1 : (3 * X + 1) / (3 * 3 ^ d) * 3 ^ d ≤ X := by
        have hmul3 : 3 * ((3 * X + 1) / (3 * 3 ^ d) * 3 ^ d) = (3 * X + 1) / (3 * 3 ^ d) * (3 * 3 ^ d) := by
          ring
        omega
      nlinarith only [h1, h3d_le]
    exact_mod_cast (by rwa [hcard_k1] : B * (coprimeClasses (d + 1)).card ≤ 4 * X)
  have hmean_sum : ∑ r ∈ coprimeClasses (d + 1), (towerMaxEnv (d + 1) r) ^ (3 / 2 : ℝ) =
      ((coprimeClasses (d + 1)).card : ℝ) *
        coprimeMean (d + 1) (fun r => (towerMaxEnv (d + 1) r) ^ (3 / 2 : ℝ)) := by
    have hne : ((coprimeClasses (d + 1)).card : ℝ) ≠ 0 := by rw [coprimeClasses_card (by omega)]; positivity
    unfold coprimeMean; field_simp [hne]
  have hsum_32 : ∑ p ∈ S, (towerMaxEnv (d + 1) (topShellTarget X p)) ^ (3 / 2 : ℝ) ≤
      4 * (X : ℝ) * coprimeMean (d + 1) (fun r => (towerMaxEnv (d + 1) r) ^ (3 / 2 : ℝ)) := by
    calc ∑ p ∈ S, (towerMaxEnv (d + 1) (topShellTarget X p)) ^ (3 / 2 : ℝ)
        = ∑ q ∈ Q_set, (towerMaxEnv (d + 1) q) ^ (3 / 2 : ℝ) := hsum_q.symm
      _ ≤ ∑ qr ∈ box, (towerMaxEnv (d + 1) qr.2) ^ (3 / 2 : ℝ) := hbox_map
      _ = (B : ℝ) * ((coprimeClasses (d + 1)).card : ℝ) *
            coprimeMean (d + 1) (fun r => (towerMaxEnv (d + 1) r) ^ (3 / 2 : ℝ)) := by
          rw [hbox_eval, hmean_sum]; ring
      _ ≤ 4 * (X : ℝ) * coprimeMean (d + 1) (fun r => (towerMaxEnv (d + 1) r) ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hB_card_le (by
            unfold coprimeMean
            exact div_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (towerMaxEnv_nonneg _ _) _)
              (Nat.cast_nonneg _))
  have hsum_odd_nn : 0 ≤ ∑ p ∈ S, (towerMaxEnv (d + 1) (topShellTarget X p)) ^ (3 / 2 : ℝ) :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (towerMaxEnv_nonneg _ _) _
  have hsq_32 := pow_le_pow_left₀ hsum_odd_nn hsum_32 2
  calc (∑ p ∈ S, towerMaxEnv (d + 1) (topShellTarget X p)) ^ 3
      ≤ (S.card : ℝ) * (∑ p ∈ S, (towerMaxEnv (d + 1) (topShellTarget X p)) ^ (3 / 2 : ℝ)) ^ 2 := hhold
    _ ≤ (S.card : ℝ) * (4 * (X : ℝ) *
          coprimeMean (d + 1) (fun r => (towerMaxEnv (d + 1) r) ^ (3 / 2 : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_32 (Nat.cast_nonneg _)
    _ = 16 * (S.card : ℝ) * (X : ℝ) ^ 2 *
          (coprimeMean (d + 1) (fun r => (towerMaxEnv (d + 1) r) ^ (3 / 2 : ℝ))) ^ 2 := by ring

private lemma optStopTerm2_l32_cube_bound {w X d : ℕ}
    (hw5 : 5 ≤ w) (hw_odd : w % 2 = 1) (hw3 : w % 3 ≠ 0)
    (hnp : ∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w)
    (hwX : w ≤ X) (_hd1 : 1 ≤ d) (hd_log : d ≤ Nat.log 3 X) :
    (optStopTerm2 w X d) ^ 3 ≤
      (128 / 27 : ℝ) * ((w : ℝ) ^ 3 / (X : ℝ)) * ((oddAllSet w X).card : ℝ) *
        (coprimeMean (d + 1) (fun r => (towerMaxEnv (d + 1) r) ^ (3 / 2 : ℝ))) ^ 2 := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hopt_ub := optStopTerm2_le_two_div_three_X_mul_sum hw5 hw_odd hw3 hnp hwX (d := d)
  have hS : ∀ p ∈ oddAllSet w X, 1 ≤ p ∧ p ≤ X ∧ p % 2 = 1 ∧ p % 3 ≠ 0 := fun p hp => by
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    exact ⟨h1.1, h1.2, (Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1⟩
  have hcube_S := oddSet_towerMaxEnv_sum_cube_le (oddAllSet w X) hS (by omega) hd_log
  have hopt_nn : 0 ≤ optStopTerm2 w X d := (syracuse_bounded_horizon_optional_stopping hwX).2.1
  have hcomb : (optStopTerm2 w X d) ^ 3 ≤
      (2 * (w : ℝ) / (3 * (X : ℝ))) ^ 3 *
        (16 * ((oddAllSet w X).card : ℝ) * (X : ℝ) ^ 2 *
          (coprimeMean (d + 1) (fun r => (towerMaxEnv (d + 1) r) ^ (3 / 2 : ℝ))) ^ 2) := by
    calc (optStopTerm2 w X d) ^ 3
        ≤ ((2 * (w : ℝ) / (3 * (X : ℝ))) *
            ∑ p ∈ oddAllSet w X, towerMaxEnv (d + 1) (topShellTarget X p)) ^ 3 :=
          pow_le_pow_left₀ hopt_nn hopt_ub 3
      _ = (2 * (w : ℝ) / (3 * (X : ℝ))) ^ 3 *
            (∑ p ∈ oddAllSet w X, towerMaxEnv (d + 1) (topShellTarget X p)) ^ 3 := mul_pow _ _ 3
      _ ≤ (2 * (w : ℝ) / (3 * (X : ℝ))) ^ 3 *
            (16 * ((oddAllSet w X).card : ℝ) * (X : ℝ) ^ 2 *
              (coprimeMean (d + 1) (fun r => (towerMaxEnv (d + 1) r) ^ (3 / 2 : ℝ))) ^ 2) :=
          mul_le_mul_of_nonneg_left hcube_S (by positivity)
  have hid_alg : (2 * (w : ℝ) / (3 * (X : ℝ))) ^ 3 *
      (16 * ((oddAllSet w X).card : ℝ) * (X : ℝ) ^ 2 *
        (coprimeMean (d + 1) (fun r => (towerMaxEnv (d + 1) r) ^ (3 / 2 : ℝ))) ^ 2) =
      (128 / 27 : ℝ) * ((w : ℝ) ^ 3 / (X : ℝ)) * ((oddAllSet w X).card : ℝ) *
        (coprimeMean (d + 1) (fun r => (towerMaxEnv (d + 1) r) ^ (3 / 2 : ℝ))) ^ 2 := by
    field_simp [hX_pos.ne']; ring
  exact hcomb.trans_eq hid_alg

/-- **Zero-Premise `log X`-Free `Term₂` Cube Bound (`Track 59B`, `#423`):**
Exists an unconditional `C_top > 0` such that `(optStopTerm2 w X d)^3 ≤ C_top * w^3 * (|oddAllSet w X| / X)`
for every eligible `w ≤ X` and `1 ≤ d ≤ Nat.log 3 X`. -/
theorem optStopTerm2_doob_l32_log_free_bound :
    ∃ C_top : ℝ, 0 < C_top ∧ ∀ {w X d : ℕ},
      5 ≤ w → w % 2 = 1 → w % 3 ≠ 0 →
      (∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) → w ≤ X → 1 ≤ d → d ≤ Nat.log 3 X →
      (optStopTerm2 w X d) ^ 3 ≤
        C_top * (w : ℝ) ^ 3 * (((oddAllSet w X).card : ℝ) / (X : ℝ)) := by
  obtain ⟨M₃₂, hM_pos, hM_bd⟩ := unconditional_towerMaxEnv_l32_uniform_bound
  refine ⟨(128 / 27 : ℝ) * M₃₂ ^ 2, by positivity, fun {w X d} hw5 hwo hw3 hnp hwX hd1 hd_log => ?_⟩
  have h1 := optStopTerm2_l32_cube_bound hw5 hwo hw3 hnp hwX hd1 hd_log
  have hmean_nn : 0 ≤ coprimeMean (d + 1) (fun r => (towerMaxEnv (d + 1) r) ^ (3 / 2 : ℝ)) := by
    unfold coprimeMean
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (towerMaxEnv_nonneg _ _) _)
      (Nat.cast_nonneg _)
  have hsq : (coprimeMean (d + 1) (fun r => (towerMaxEnv (d + 1) r) ^ (3 / 2 : ℝ))) ^ 2 ≤ M₃₂ ^ 2 :=
    pow_le_pow_left₀ hmean_nn (hM_bd (d + 1) (by omega)) 2
  have hmul : (128 / 27 : ℝ) * ((w : ℝ) ^ 3 / (X : ℝ)) * ((oddAllSet w X).card : ℝ) *
        (coprimeMean (d + 1) (fun r => (towerMaxEnv (d + 1) r) ^ (3 / 2 : ℝ))) ^ 2 ≤
      (128 / 27 : ℝ) * ((w : ℝ) ^ 3 / (X : ℝ)) * ((oddAllSet w X).card : ℝ) * M₃₂ ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have hrew : (128 / 27 : ℝ) * ((w : ℝ) ^ 3 / (X : ℝ)) * ((oddAllSet w X).card : ℝ) * M₃₂ ^ 2 =
      ((128 / 27 : ℝ) * M₃₂ ^ 2) * (w : ℝ) ^ 3 * (((oddAllSet w X).card : ℝ) / (X : ℝ)) := by
    ring
  exact h1.trans (hmul.trans_eq hrew)

/-- **Unconditional `log X`-Free Empirical Win-Win (`0` Premises, `Track 59B`, `#423`):**
For every non-periodic odd `3`-coprime `w ≥ 5` and horizon `X ≥ max w 9`, with `D := Nat.log 3 X`
and `vBar := (∑ d ∈ Icc 1 D, towerEigVec (d + 1) w) / D`, either
`(vBar / (56 * log 3 * w)) * log X ≤ logHarmonicSum (ReachesSeed w) X` or
`c₂ * (vBar / w)^3 * X ≤ |oddAllSet w X|` (`log X` completely eliminated!). -/
theorem unconditional_doob_l32_log_free_empirical_win_win :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ w X : ℕ, 5 ≤ w → w % 2 = 1 → w % 3 ≠ 0 →
        (∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) → max w 9 ≤ X →
        let D : ℕ := Nat.log 3 X
        let vBar : ℝ := (∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) w) / (D : ℝ)
        (vBar / (56 * Real.log 3 * (w : ℝ))) * Real.log (X : ℝ) ≤ logHarmonicSum (ReachesSeed w) X ∨
        c₂ * (vBar / (w : ℝ)) ^ 3 * (X : ℝ) ≤ ((oddAllSet w X).card : ℝ) := by
  obtain ⟨C_top, hCtop_pos, htop_bd⟩ := optStopTerm2_doob_l32_log_free_bound
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨1 / (8 * C_top), by positivity, fun w X hw5 hwo hw3 hnp hX_ge => ?_⟩
  intro D vBar
  have hwX : w ≤ X := (le_max_left w 9).trans hX_ge
  have hX9 : 9 ≤ X := (le_max_right w 9).trans hX_ge
  have hD2 : 2 ≤ D := Nat.le_log_of_pow_le (by decide) (by norm_num; exact hX9)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hvBar_nn : 0 ≤ vBar := by
    dsimp [vBar]
    exact div_nonneg (Finset.sum_nonneg fun d _ => towerEigVec_nonneg (by omega) _) hD_pos.le
  have hsum_vBar : ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) w = (D : ℝ) * vBar := by
    dsimp [vBar]; field_simp [hD_pos.ne']
  have hopt_sum : (D : ℝ) * vBar =
      ∑ d ∈ Finset.Icc 1 D, optStopTerm1 w X d + ∑ d ∈ Finset.Icc 1 D, optStopTerm2 w X d := by
    rw [← hsum_vBar, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => (syracuse_bounded_horizon_optional_stopping hwX).2.2.1
  have hlog_D : Real.log (X : ℝ) / (2 * Real.log 3) ≤ (D : ℝ) := by
    have hlt_pow : X < 3 ^ (D + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) X
    have hlt_R : (X : ℝ) < (3 : ℝ) ^ (D + 1) := by exact_mod_cast hlt_pow
    have hln := Real.log_lt_log (by positivity) hlt_R
    rw [Real.log_pow] at hln; push_cast at hln
    have hD_ge_half : (D : ℝ) + 1 ≤ 2 * (D : ℝ) := by
      have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD2
      linarith only [this]
    have hln_le : Real.log (X : ℝ) ≤ 2 * (D : ℝ) * Real.log 3 := by nlinarith only [hln, hD_ge_half, hl3_pos]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hln_le])
  by_cases hcase : (D : ℝ) * vBar / 2 ≤ ∑ d ∈ Finset.Icc 1 D, optStopTerm1 w X d
  · left
    have htree := optStopTerm1_sum_le_fourteen_mul_tree_harmonic (X := X) (D := D) hw5 hwo hw3 hnp
    have hbd1 : (vBar / (56 * Real.log 3 * (w : ℝ))) * Real.log (X : ℝ) ≤
        ((D : ℝ) * vBar / 2) / (14 * (w : ℝ)) := by
      have h1 : Real.log (X : ℝ) / (2 * Real.log 3) * vBar / (28 * (w : ℝ)) ≤
          (D : ℝ) * vBar / 2 / (14 * (w : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_right hlog_D hvBar_nn
        have hdiv := div_le_div_of_nonneg_right hm (by positivity : 0 ≤ 28 * (w : ℝ))
        linarith only [hdiv, show (D : ℝ) * vBar / (28 * (w : ℝ)) = (D : ℝ) * vBar / 2 / (14 * (w : ℝ)) by ring]
      linarith only [h1, show (vBar / (56 * Real.log 3 * (w : ℝ))) * Real.log (X : ℝ) =
        Real.log (X : ℝ) / (2 * Real.log 3) * vBar / (28 * (w : ℝ)) by ring]
    have hbd2 : ((D : ℝ) * vBar / 2) / (14 * (w : ℝ)) ≤ logHarmonicSum (ReachesSeed w) X :=
      (div_le_iff₀ (by positivity : 0 < 14 * (w : ℝ))).mpr (by linarith only [hcase, htree])
    exact hbd1.trans hbd2
  · right
    have ht2_ge : (D : ℝ) * vBar / 2 ≤ ∑ d ∈ Finset.Icc 1 D, optStopTerm2 w X d := by
      linarith only [hopt_sum, not_le.mp hcase]
    have hterm_avg : (∑ d ∈ Finset.Icc 1 D, optStopTerm2 w X d) ^ 3 ≤
        (D : ℝ) ^ 3 * (C_top * (w : ℝ) ^ 3 * (((oddAllSet w X).card : ℝ) / (X : ℝ))) := by
      have hc_bd : ∀ d ∈ Finset.Icc 1 D, optStopTerm2 w X d ≤
          (C_top * (w : ℝ) ^ 3 * (((oddAllSet w X).card : ℝ) / (X : ℝ))) ^ (1 / 3 : ℝ) := by
        intro d hd
        have hd_m := Finset.mem_Icc.mp hd
        have hcb := htop_bd hw5 hwo hw3 hnp hwX hd_m.1 hd_m.2
        have hnn : 0 ≤ optStopTerm2 w X d := (syracuse_bounded_horizon_optional_stopping hwX).2.1
        have hrp := Real.rpow_le_rpow (pow_nonneg hnn 3) hcb (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_natCast (optStopTerm2 w X d) 3, ← Real.rpow_mul hnn] at hrp
        norm_num at hrp
        exact hrp
      have hsum_le : ∑ d ∈ Finset.Icc 1 D, optStopTerm2 w X d ≤
          (D : ℝ) * (C_top * (w : ℝ) ^ 3 * (((oddAllSet w X).card : ℝ) / (X : ℝ))) ^ (1 / 3 : ℝ) := by
        calc ∑ d ∈ Finset.Icc 1 D, optStopTerm2 w X d
            ≤ ∑ _d ∈ Finset.Icc 1 D,
                (C_top * (w : ℝ) ^ 3 * (((oddAllSet w X).card : ℝ) / (X : ℝ))) ^ (1 / 3 : ℝ) :=
              Finset.sum_le_sum hc_bd
          _ = (D : ℝ) * (C_top * (w : ℝ) ^ 3 * (((oddAllSet w X).card : ℝ) / (X : ℝ))) ^ (1 / 3 : ℝ) := by
              rw [Finset.sum_const, Nat.card_Icc, show D + 1 - 1 = D by omega, nsmul_eq_mul]
      have hsum_nn : 0 ≤ ∑ d ∈ Finset.Icc 1 D, optStopTerm2 w X d :=
        Finset.sum_nonneg fun d _ => (syracuse_bounded_horizon_optional_stopping hwX).2.1
      have hcube_rhs := pow_le_pow_left₀ hsum_nn hsum_le 3
      have hT_nn : 0 ≤ C_top * (w : ℝ) ^ 3 * (((oddAllSet w X).card : ℝ) / (X : ℝ)) :=
        mul_nonneg (mul_nonneg hCtop_pos.le (pow_nonneg hw_pos.le 3))
          (div_nonneg (Nat.cast_nonneg _) hX_pos.le)
      have hpow_3 : ((C_top * (w : ℝ) ^ 3 * (((oddAllSet w X).card : ℝ) / (X : ℝ))) ^ (1 / 3 : ℝ)) ^ 3 =
          C_top * (w : ℝ) ^ 3 * (((oddAllSet w X).card : ℝ) / (X : ℝ)) := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hT_nn]
        norm_num
      calc (∑ d ∈ Finset.Icc 1 D, optStopTerm2 w X d) ^ 3
          ≤ ((D : ℝ) * ((C_top * (w : ℝ) ^ 3 * (((oddAllSet w X).card : ℝ) / (X : ℝ))) ^ (1 / 3 : ℝ))) ^ 3 :=
            hcube_rhs
        _ = (D : ℝ) ^ 3 * ((C_top * (w : ℝ) ^ 3 * (((oddAllSet w X).card : ℝ) / (X : ℝ))) ^ (1 / 3 : ℝ)) ^ 3 := by
            ring
        _ = (D : ℝ) ^ 3 * (C_top * (w : ℝ) ^ 3 * (((oddAllSet w X).card : ℝ) / (X : ℝ))) := by
            rw [hpow_3]
    have hcb2 : (D : ℝ) ^ 3 * (vBar ^ 3 / 8) ≤
        (D : ℝ) ^ 3 * (C_top * (w : ℝ) ^ 3 * (((oddAllSet w X).card : ℝ) / (X : ℝ))) := by
      have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (D : ℝ) * vBar / 2) ht2_ge 3
      have hlhs : ((D : ℝ) * vBar / 2) ^ 3 = (D : ℝ) ^ 3 * (vBar ^ 3 / 8) := by ring
      linarith only [hp, hterm_avg, hlhs]
    have hD_cube_pos : 0 < (D : ℝ) ^ 3 := by positivity
    have hc3 := le_of_mul_le_mul_left hcb2 hD_cube_pos
    have hpos_fac : 0 < (X : ℝ) / (C_top * (w : ℝ) ^ 3) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hc3 hpos_fac.le
    have hLHS : ((X : ℝ) / (C_top * (w : ℝ) ^ 3)) * (vBar ^ 3 / 8) =
        (1 / (8 * C_top)) * (vBar / (w : ℝ)) ^ 3 * (X : ℝ) := by
      ring
    have hRHS : ((X : ℝ) / (C_top * (w : ℝ) ^ 3)) *
          (C_top * (w : ℝ) ^ 3 * (((oddAllSet w X).card : ℝ) / (X : ℝ))) =
        ((oddAllSet w X).card : ℝ) := by
      have hcw_ne : C_top * (w : ℝ) ^ 3 ≠ 0 := by positivity
      calc ((X : ℝ) / (C_top * (w : ℝ) ^ 3)) *
            (C_top * (w : ℝ) ^ 3 * (((oddAllSet w X).card : ℝ) / (X : ℝ)))
          = (X : ℝ) * (((C_top * (w : ℝ) ^ 3) / (C_top * (w : ℝ) ^ 3)) *
              (((oddAllSet w X).card : ℝ) / (X : ℝ))) := by ring
        _ = (X : ℝ) * (1 * (((oddAllSet w X).card : ℝ) / (X : ℝ))) := by
            rw [div_self hcw_ne]
        _ = ((oddAllSet w X).card : ℝ) := by
            rw [one_mul, mul_div_cancel₀ _ hX_pos.ne']
    linarith only [hmul, hLHS, hRHS]

/-- **Principal Declaration `#423` (`Track 59B`: Doob's `$L^{3/2}$` Maximal Inequality, Double-CS `(3/2, 3)`
Hölder, `log X`-Free `Term₂` Cube Bound, & Zero-Premise `log X`-Free Tree Win-Win):** -/
theorem unconditional_doob_l32_maximal_eliminates_log_x_in_tree_win_win :
    (∀ {K : ℕ}, 1 ≤ K →
      coprimeMean K (fun r => (towerMaxEnv K r) ^ (3 / 2 : ℝ)) ≤
        (27 / 4 : ℝ) * coprimeMean K (fun r => (towerEigVec K r) ^ (3 / 2 : ℝ))) ∧
    (∃ M₃₂ : ℝ, 0 < M₃₂ ∧ ∀ K : ℕ, 1 ≤ K →
      coprimeMean K (fun r => (towerMaxEnv K r) ^ (3 / 2 : ℝ)) ≤ M₃₂) ∧
    (∃ C_top : ℝ, 0 < C_top ∧ ∀ {w X d : ℕ},
      5 ≤ w → w % 2 = 1 → w % 3 ≠ 0 →
      (∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) → w ≤ X → 1 ≤ d → d ≤ Nat.log 3 X →
      (optStopTerm2 w X d) ^ 3 ≤
        C_top * (w : ℝ) ^ 3 * (((oddAllSet w X).card : ℝ) / (X : ℝ))) ∧
    (∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ w X : ℕ, 5 ≤ w → w % 2 = 1 → w % 3 ≠ 0 →
        (∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) → max w 9 ≤ X →
        let D : ℕ := Nat.log 3 X
        let vBar : ℝ := (∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) w) / (D : ℝ)
        (vBar / (56 * Real.log 3 * (w : ℝ))) * Real.log (X : ℝ) ≤ logHarmonicSum (ReachesSeed w) X ∨
        c₂ * (vBar / (w : ℝ)) ^ 3 * (X : ℝ) ≤ ((oddAllSet w X).card : ℝ)) :=
  ⟨fun {_} hK => tower_doob_l32_maximal_inequality hK,
   unconditional_towerMaxEnv_l32_uniform_bound,
   optStopTerm2_doob_l32_log_free_bound,
   unconditional_doob_l32_log_free_empirical_win_win⟩

end CollatzAnalytic.DoobSubcriticalLpMaximalAndLogFreeTreeDensityCore

-- APAF Bioinformatics | DoobSubcriticalLpMaximalAndLogFreeTreeDensityCore.lean | Approved | 2026-12-15
