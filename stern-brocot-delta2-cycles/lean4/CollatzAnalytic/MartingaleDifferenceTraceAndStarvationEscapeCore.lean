/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
import CollatzAnalytic.ModThreePowMartingaleOrthogonalityAndSingularityCore
import CollatzAnalytic.TreeMartingaleExactDualityAndOptionalStoppingCore
import CollatzAnalytic.ValleyLTEResonanceAndCompressedProductCore
import CollatzAnalytic.DoobMaximalTopShellInjectivityAndLiminfAlphaOneCore

/-!
# Homogeneous Martingale-Difference Resolvent & `13 w - 1` Starvation-Well Escape (`Track 59A`, `#422`)

Resolves `DE-0140` (`w → 1 / 13 ∈ ℤ_3^×` uniform-before-`w` floor singularity and `‖T_k‖_{2 → 2} > 1`)
by isolating the homogeneous difference operator and proving finite `3`-adic starvation-well escape:

1. **`towerMartDiff` & `towerMartDiff_doubling_eq`:**
   Proves that the martingale difference `Δv^(k)(r) = v^(k+1)(r) - v^(k)(r)` obeys the exact
   homogeneous resolvent recurrence `Δv^(k)(r) - (1 / 2) * Δv^(k)(2 * r) = towerRHS (Δv^(k-1)) k r`
   for every `k ≥ 2` and `r : ℕ`.
2. **`de0140_starvation_well_and_variance_certificates`:**
   Certifies `9 ∣ 13 * 7 - 1`, `27 ∣ 13 * 25 - 1`, `v^(2)(7) = 2`,
   `3 * v^(3)(25) = 4794 / 1387 < 3457 / 1000`, `𝔼_2[(Δv^(2))^2] = 35`, and `𝔼_3[(Δv^(3))^2] < 35`.
3. **`thirteen_w_sub_one_starvation_well_escape` (`#422`):**
   Proves `3 * (13 * syrPreimageChild p 4 - 1) = 16 * (13 * p - 1)`, exact valuation drop
   `padicValNat 3 (13 * syrPreimageChild p 4 - 1) + 1 = padicValNat 3 (13 * p - 1)` for `p % 9 = 7`,
   capping consecutive `r ≡ 7 (mod 9)` `a = 4` starvation steps from any integer `w ≥ 5` at
   `Nat.log 3 (13 * w - 1)`, and defines quantifier-corrected `PointwiseSeedCesaroTowerFloor`.
-/

namespace CollatzAnalytic.MartingaleDifferenceTraceAndStarvationEscapeCore

open scoped BigOperators Classical
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase
open CollatzAnalytic.ModTwentySevenMartingaleEigenvectorAndSiblingZeroSumBase
open CollatzAnalytic.TwoPowOrderModThreePowLTEBase
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.ModThreePowMartingaleOrthogonalityAndSingularityCore
open CollatzAnalytic.BackwardTreeGenerationDisjointnessAndPathExcessBase
open CollatzAnalytic.ValleyLTEResonanceAndCompressedProductCore
open CollatzAnalytic.DoobMaximalTopShellInjectivityAndLiminfAlphaOneCore

/-! ## 1. Homogeneous Martingale-Difference Resolvent (`k ≥ 2`) -/

/-- Level-`k` martingale difference `v^(k + 1)(r) - v^(k)(r)` (`k ≥ 1`). -/
noncomputable def towerMartDiff (k r : ℕ) : ℝ :=
  towerEigVec (k + 1) r - towerEigVec k r

theorem towerMartDiff_eq_towerTopTritFluc (k r : ℕ) :
    towerMartDiff k r = towerTopTritFluc (k + 1) r := rfl

theorem towerMartDiff_mod_eq {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    towerMartDiff k (r % 3 ^ (k + 1)) = towerMartDiff k r := by
  unfold towerMartDiff
  have hdvd : 3 ^ k ∣ 3 ^ (k + 1) := Nat.pow_dvd_pow 3 (Nat.le_succ k)
  rw [towerEigVec_mod_eq (by omega : 1 ≤ k + 1),
    ← towerEigVec_mod_eq hk (r % 3 ^ (k + 1)),
    Nat.mod_mod_of_dvd r hdvd,
    towerEigVec_mod_eq hk]

theorem towerMartDiff_zero_of_dvd_three {k : ℕ} (hk : 1 ≤ k) {r : ℕ} (hr : r % 3 = 0) :
    towerMartDiff k r = 0 := by
  unfold towerMartDiff
  rw [towerEigVec_zero_of_dvd_three (by omega : 1 ≤ k + 1) hr,
    towerEigVec_zero_of_dvd_three hk hr, sub_zero]

/-- **Exact Homogeneous Martingale-Difference Resolvent (`Track 59A`, `#422`):**
For every `k ≥ 2` and `r : ℕ`, `Δv^(k)(r) - (1 / 2) * Δv^(k)(2 * r) = towerRHS (Δv^(k - 1)) k r`. -/
theorem towerMartDiff_doubling_eq {k : ℕ} (hk : 2 ≤ k) (r : ℕ) :
    towerMartDiff k r - (1 / 2 : ℝ) * towerMartDiff k (2 * r) =
      towerRHS (towerMartDiff (k - 1)) k r := by
  have hk1 : 1 ≤ k - 1 := by omega
  have hkm : (k - 1) + 1 = k := by omega
  have hmod_diff : ∀ x, towerMartDiff (k - 1) (x % 3 ^ k) = towerMartDiff (k - 1) x := fun x => by
    have h := towerMartDiff_mod_eq hk1 x
    rwa [hkm] at h
  have h1 := towerEigVec_doubling_eq (by omega : 1 ≤ k) r
  have h2 := towerEigVec_doubling_eq hk1 r
  rw [hkm] at h2
  rw [towerRHS_eq_of_mod_three (by omega : 1 ≤ k) (towerEigVec_mod_eq (by omega : 1 ≤ k))] at h1
  rw [towerRHS_eq_of_mod_three hk1 (towerEigVec_mod_eq hk1)] at h2
  rw [towerRHS_eq_of_mod_three (by omega : 1 ≤ k) hmod_diff]
  have hsub : towerMartDiff k r - (1 / 2 : ℝ) * towerMartDiff k (2 * r) =
      (towerEigVec (k + 1) r - (1 / 2 : ℝ) * towerEigVec (k + 1) (2 * r)) -
      (towerEigVec k r - (1 / 2 : ℝ) * towerEigVec k (2 * r)) := by
    unfold towerMartDiff; ring
  rw [hsub, h1, h2]
  by_cases hcond : r % 9 = 2 ∨ r % 9 = 8
  · simp only [hcond, ↓reduceIte]
    unfold towerMartDiff
    rw [hkm]
    ring
  · simp only [hcond, ↓reduceIte, sub_zero]

/-! ## 2. `DE-0140` Starvation-Well & Trace Gap Certificates -/

/-- Certifies `DE-0140` witnesses at `w = 7, 25` and `k = 2, 3` martingale variance decay `35 > 34`. -/
theorem de0140_starvation_well_and_variance_certificates :
    9 ∣ (13 * 7 - 1) ∧ 27 ∣ (13 * 25 - 1) ∧
    towerEigVec 2 7 = 2 ∧
    (3 : ℝ) * towerEigVec 3 25 < (3457 / 1000 : ℝ) ∧
    coprimeMean 2 (fun r => (towerTopTritFluc 2 r) ^ 2) = 35 ∧
    coprimeMean 3 (fun r => (towerTopTritFluc 3 r) ^ 2) < 35 := by
  have hdvd7 : 9 ∣ (13 * 7 - 1) := by decide
  have hdvd25 : 27 ∣ (13 * 25 - 1) := by decide
  have hv7 : towerEigVec 2 7 = 2 := by
    rw [towerEigVec_k2_eq_modNineEigVec]
    simp [modNineEigVec]
  have hv25 : towerEigVec 3 25 = (1598 / 1387 : ℝ) := by
    rw [towerEigVec_k3_eq_mod27EigVec]
    norm_num [mod27EigVec, mod27EigVec1387]
  have hv25_lt : (3 : ℝ) * towerEigVec 3 25 < (3457 / 1000 : ℝ) := by
    rw [hv25]; norm_num
  have hcert := de0136_singular_martingale_variance_growth_certificate
  have hvar1 : coprimeMean 1 (fun r => (towerEigVec 1 r) ^ 2) = (245 / 2 : ℝ) := hcert.1
  have hcov2 : coprimeMean 2 (fun r => (towerTopTritFluc 2 r) ^ 2) = 35 := hcert.2.1
  have hpy2 := tower_martingale_l2_pythagoras (k := 2) (by decide)
  have hpy3 := tower_martingale_l2_pythagoras (k := 3) (by decide)
  have hr2 : ∑ j ∈ Finset.Icc 2 2, coprimeMean j (fun r => (towerTopTritFluc j r) ^ 2) =
      coprimeMean 2 (fun r => (towerTopTritFluc 2 r) ^ 2) := by simp
  have hr3 : ∑ j ∈ Finset.Icc 2 3, coprimeMean j (fun r => (towerTopTritFluc j r) ^ 2) =
      coprimeMean 2 (fun r => (towerTopTritFluc 2 r) ^ 2) +
        coprimeMean 3 (fun r => (towerTopTritFluc 3 r) ^ 2) := by
    rw [Finset.sum_Icc_succ_top (by decide : 2 ≤ 3)]; simp
  have hvar2 : coprimeMean 2 (fun r => (towerEigVec 2 r) ^ 2) = (315 / 2 : ℝ) := by
    linarith only [hpy2, hr2, hvar1, hcov2]
  have heq3 : coprimeMean 3 (fun r => (towerEigVec 3 r) ^ 2) =
      (315 / 2 : ℝ) + coprimeMean 3 (fun r => (towerTopTritFluc 3 r) ^ 2) := by
    linarith only [hpy3, hr3, hvar1, hcov2]
  have hint3 : (10 : ℤ) * ∑ r ∈ coprimeClasses 3, (mod27EigVec1387 r) ^ 2 < 1915 * 18 * 1387 ^ 2 := by
    decide
  have hcard3 : (coprimeClasses 3).card = 18 := by
    rw [coprimeClasses_card (by decide)]; decide
  have hmean3_lt : coprimeMean 3 (fun r => (towerEigVec 3 r) ^ 2) < (1915 / 10 : ℝ) := by
    have hsum_rew : ∑ r ∈ coprimeClasses 3, (towerEigVec 3 r) ^ 2 =
        ((∑ r ∈ coprimeClasses 3, (mod27EigVec1387 r) ^ 2 : ℤ) : ℝ) / (1387 : ℝ) ^ 2 := by
      have hterm : ∀ r ∈ coprimeClasses 3, (towerEigVec 3 r) ^ 2 =
          ((mod27EigVec1387 r : ℤ) : ℝ) ^ 2 / (1387 : ℝ) ^ 2 := fun r _ => by
        rw [towerEigVec_k3_eq_mod27EigVec, mod27EigVec]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
      push_cast; rfl
    have hint3_R : (10 : ℝ) * ((∑ r ∈ coprimeClasses 3, (mod27EigVec1387 r) ^ 2 : ℤ) : ℝ) <
        1915 * 18 * (1387 : ℝ) ^ 2 := by
      exact_mod_cast hint3
    unfold coprimeMean
    rw [hsum_rew, hcard3]
    have hc18 : ((18 : ℕ) : ℝ) = 18 := by norm_num
    rw [hc18, div_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hint3_R]
  have hcov3 : coprimeMean 3 (fun r => (towerTopTritFluc 3 r) ^ 2) < 35 := by
    linarith only [heq3, hmean3_lt]
  exact ⟨hdvd7, hdvd25, hv7, hv25_lt, hcov2, hcov3⟩

/-! ## 3. Exact `13 w - 1` `3`-Adic Starvation-Well Escape & Quantifier-Corrected Floor (`#422`) -/

/-- Algebraic `13 w - 1` scaling identity for every `p % 9 = 7` `a = 4` backward step. -/
lemma thirteen_syrPreimageChild4_sub_one_eq {p : ℕ} (hp1 : 1 ≤ p) (hp9 : p % 9 = 7) :
    syrPreimageChild p 4 = (16 * p - 1) / 3 ∧
    3 * (13 * syrPreimageChild p 4 - 1) = 16 * (13 * p - 1) ∧
    9 ∣ (13 * p - 1) := by
  have hch : syrPreimageChild p 4 = (16 * p - 1) / 3 := by
    unfold syrPreimageChild
    rw [show (2 : ℕ) ^ 4 = 16 by decide]
  have h3dvd : 3 ∣ (16 * p - 1) := by omega
  have h13_pos : 1 ≤ 13 * syrPreimageChild p 4 := by
    have : 1 ≤ syrPreimageChild p 4 := by rw [hch]; omega
    omega
  have hid : 3 * (13 * syrPreimageChild p 4 - 1) = 16 * (13 * p - 1) := by
    rw [hch]
    omega
  have hdvd9 : 9 ∣ (13 * p - 1) := by omega
  exact ⟨hch, hid, hdvd9⟩

/-- Exact `3`-adic valuation drop along an `a = 4`, `p % 9 = 7` starvation step. -/
lemma padicValNat_three_thirteen_sub_one_step {p : ℕ} (hp1 : 1 ≤ p) (hp9 : p % 9 = 7) :
    padicValNat 3 (13 * syrPreimageChild p 4 - 1) + 1 = padicValNat 3 (13 * p - 1) := by
  obtain ⟨hch, hid, hdvd9⟩ := thirteen_syrPreimageChild4_sub_one_eq hp1 hp9
  have hc_pos : 1 ≤ syrPreimageChild p 4 := by rw [hch]; omega
  have ha_ne : 13 * syrPreimageChild p 4 - 1 ≠ 0 := by omega
  have hb_ne : 13 * p - 1 ≠ 0 := by omega
  have h16_zero : padicValNat 3 16 = 0 := vlte_padicValNat3_zero_of_not_dvd (by decide : ¬ 3 ∣ 16)
  have h3_one : padicValNat 3 3 = 1 := by
    have h := vlte_padicValNat_three_pow_mul (h := 1) (n := 1) (by decide)
    rw [pow_one, mul_one, vlte_padicValNat3_zero_of_not_dvd (by decide : ¬ 3 ∣ 1), add_zero] at h
    exact h
  have hval := congrArg (padicValNat 3) hid
  rw [vlte_padicValNat3_mul (by decide) ha_ne, vlte_padicValNat3_mul (by decide) hb_ne,
    h3_one, h16_zero, zero_add, add_comm] at hval
  exact hval

/-- **Universal `13 w - 1` `3`-Adic Starvation-Well Escape (`Track 59A`, `#422`):**
For every integer seed `w ≥ 1`, any consecutive chain `x(0) = w`, `x(j + 1) = syrPreimageChild (x j) 4`
remaining inside the `r ≡ 7 (mod 9)` `1 / 13` starvation well (`∀ j < t, x j % 9 = 7`) must have
strictly bounded length `t + 1 ≤ padicValNat 3 (13 * w - 1) ≤ Nat.log 3 (13 * w - 1)`. -/
theorem thirteen_w_sub_one_starvation_well_escape :
    ∀ (t : ℕ) (x : ℕ → ℕ),
      1 ≤ x 0 →
      (∀ j : ℕ, j < t → x (j + 1) = syrPreimageChild (x j) 4 ∧ x j % 9 = 7) →
      1 ≤ t →
      t + 1 ≤ padicValNat 3 (13 * x 0 - 1) ∧
      padicValNat 3 (13 * x 0 - 1) ≤ Nat.log 3 (13 * x 0 - 1) := by
  intro t x hx0 hchain ht1
  have hstep_pos : ∀ j : ℕ, j ≤ t → 1 ≤ x j := by
    intro j hj
    induction j with
    | zero => exact hx0
    | succ m ih =>
        have hlt : m < t := by omega
        obtain ⟨heq, hm9⟩ := hchain m hlt
        have hm1 := ih (by omega)
        rw [heq, (thirteen_syrPreimageChild4_sub_one_eq hm1 hm9).1]
        omega
  have hdrop : ∀ j : ℕ, j ≤ t →
      padicValNat 3 (13 * x j - 1) + j = padicValNat 3 (13 * x 0 - 1) := by
    intro j hj
    induction j with
    | zero => simp
    | succ m ih =>
        have hm_le : m ≤ t := by omega
        have hm_lt : m < t := by omega
        obtain ⟨heq, hm9⟩ := hchain m hm_lt
        have hm1 := hstep_pos m hm_le
        have hs := padicValNat_three_thirteen_sub_one_step hm1 hm9
        rw [← heq] at hs
        have him := ih hm_le
        omega
  have hm_lt : t - 1 < t := by omega
  obtain ⟨_heq, hm9⟩ := hchain (t - 1) hm_lt
  have h9dvd : 9 ∣ (13 * x (t - 1) - 1) :=
    (thirteen_syrPreimageChild4_sub_one_eq (hstep_pos (t - 1) (by omega)) hm9).2.2
  have h2le : 2 ≤ padicValNat 3 (13 * x (t - 1) - 1) := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hnz : 13 * x (t - 1) - 1 ≠ 0 := by have := hstep_pos (t - 1) (by omega); omega
    rw [Nat.padicValNat_def]
    exact (multiplicity_dvd_iff_le hnz).mp (show 3 ^ 2 ∣ 13 * x (t - 1) - 1 from h9dvd)
  have hd_last := hdrop (t - 1) (by omega)
  have ht_le : t + 1 ≤ padicValNat 3 (13 * x 0 - 1) := by omega
  have hnz0 : 13 * x 0 - 1 ≠ 0 := by omega
  have hpow_le : 3 ^ padicValNat 3 (13 * x 0 - 1) ≤ 13 * x 0 - 1 :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hnz0) (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 3 _)
  have hlog_le : padicValNat 3 (13 * x 0 - 1) ≤ Nat.log 3 (13 * x 0 - 1) :=
    Nat.le_log_of_pow_le (by decide) hpow_le
  exact ⟨ht_le, hlog_le⟩

/-- **Quantifier-Corrected Pointwise Cesàro Tower Floor (`DE-0140` Fix):**
Permits the positive Cesàro constant `c_fl(w)` to depend on the fixed non-periodic root `w`,
matching finite `3`-adic `13 * w - 1` starvation-well escape without `w → 1/13` uniformity collapse. -/
def PointwiseSeedCesaroTowerFloor : Prop :=
  ∀ w : ℕ, 5 ≤ w → w % 2 = 1 → w % 3 ≠ 0 → (∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) →
    ∃ c_fl : ℝ, 0 < c_fl ∧ ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      (D : ℝ) * c_fl ≤ ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) w

/-- Every `LinearMartingaleVarianceAndPointwiseFloor` implies `PointwiseSeedCesaroTowerFloor`. -/
theorem linear_variance_and_floor_implies_pointwise_cesaro
    (hlin : LinearMartingaleVarianceAndPointwiseFloor) :
    PointwiseSeedCesaroTowerFloor := by
  rcases hlin with ⟨c_fl, _C_var, hcfl_pos, _hCvar_pos, _hvar, hfl⟩
  intro w hw5 hwo hw3 _hnp
  exact ⟨c_fl, hcfl_pos, 1, fun D hD1 => hfl w hw5 hwo hw3 D hD1⟩

/-- **Principal Declaration `#422` (`Track 59A`: Homogeneous Martingale-Difference Resolvent,
`DE-0140` Trace/Starvation Certificates, & Universal `13 w - 1` `3`-Adic Starvation-Well Escape):** -/
theorem martingale_difference_homogeneous_resolvent_and_starvation_well_escape :
    (∀ {k : ℕ}, 2 ≤ k → ∀ r : ℕ,
      towerMartDiff k r - (1 / 2 : ℝ) * towerMartDiff k (2 * r) =
        towerRHS (towerMartDiff (k - 1)) k r) ∧
    (9 ∣ (13 * 7 - 1) ∧ 27 ∣ (13 * 25 - 1) ∧
      towerEigVec 2 7 = 2 ∧ (3 : ℝ) * towerEigVec 3 25 < (3457 / 1000 : ℝ) ∧
      coprimeMean 2 (fun r => (towerTopTritFluc 2 r) ^ 2) = 35 ∧
      coprimeMean 3 (fun r => (towerTopTritFluc 3 r) ^ 2) < 35) ∧
    (∀ (t : ℕ) (x : ℕ → ℕ), 1 ≤ x 0 →
      (∀ j : ℕ, j < t → x (j + 1) = syrPreimageChild (x j) 4 ∧ x j % 9 = 7) →
      1 ≤ t →
      t + 1 ≤ padicValNat 3 (13 * x 0 - 1) ∧
      padicValNat 3 (13 * x 0 - 1) ≤ Nat.log 3 (13 * x 0 - 1)) ∧
    (LinearMartingaleVarianceAndPointwiseFloor →
      PointwiseSeedCesaroTowerFloor) :=
  ⟨fun {_} hk r => towerMartDiff_doubling_eq hk r,
   de0140_starvation_well_and_variance_certificates,
   thirteen_w_sub_one_starvation_well_escape,
   linear_variance_and_floor_implies_pointwise_cesaro⟩

end CollatzAnalytic.MartingaleDifferenceTraceAndStarvationEscapeCore

-- APAF Bioinformatics | MartingaleDifferenceTraceAndStarvationEscapeCore.lean | Approved | 2026-12-15
