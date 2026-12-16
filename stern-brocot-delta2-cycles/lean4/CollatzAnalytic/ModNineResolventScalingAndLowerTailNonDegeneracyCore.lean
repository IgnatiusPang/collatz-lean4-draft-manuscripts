/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TowerSyracIterDistEquivalenceAndLpMomentCore
import CollatzAnalytic.MartingaleDifferenceTraceAndStarvationEscapeCore
import CollatzAnalytic.DoobSubcriticalLpMaximalAndLogFreeTreeDensityCore
import CollatzAnalytic.TauberianWinWinCollapseAndJointSideBranchCore

/-!
# Mod-`9` Resolvent Scaling, Lower-Tail Non-Degeneracy, & Logarithmic/Ensemble Floors (`Track 60A`, `#427`)

Advances `Tier 3C` (`DE-0140`, `DE-0142`) unconditionally from the exact resolvent recurrence
and `#421`'s uniform `$L^{3/2}$` moment bound (`0` premises):

1. **`towerEigVec_mod9_seven_doubling_and_sibling_jump`:**
   For every `k ≥ 1` and `r % 9 = 7`, proves the exact doubling chain
   `v^(k+1)(2r) = 2 v^(k+1)(r)`, `v^(k+1)(4r) = 4 v^(k+1)(r)`, `v^(k+1)(8r) = 8 v^(k+1)(r)`,
   `v^(k+1)(32r) = 2 v^(k+1)(16r)`, the `6`-step resolvent formula
   `v^(k+1)(r) - (1/64) v^(k+1)(64r) = (3/16) v^(k)(c_4(r)) + (3/64) v^(k)(c_6(r))`, and the
   exact sibling anti-starvation arithmetic jump `c_4(r) % 9 = 7 → c_6(r) % 9 = 2`.
2. **`towerEigVec_coprimeMean_eq_twenty_one_halves` & `unconditional_towerEigVec_lower_tail_nondegeneracy`:**
   Proves `𝔼_k[v^(k)] = 21 / 2` (`∀ k ≥ 1`) and derives via reverse-Hölder (`#421` + `holder_three_halves_finset`)
   an explicit `k`-independent lower-tail fraction `θ₀ > 0` with
   `θ₀ * |(ℤ / 3^k ℤ)^×| ≤ |{r ∈ coprimeClasses k | 21 / 4 ≤ v^(k)(r)}|` (`0` premises).
3. **`LogarithmicPointwiseSeedCesaroTowerFloor` & `LargeEnsemblePostRecordCesaroTowerFloor`:**
   Replaces the `DE-0142`-refuted post-`D₀(w)` constant floor `UniformPostRecordCesaroTowerFloor`
   by the verified `c₀ / (log w + 2)` pointwise floor and ensemble-averaged floor predicates.
-/

namespace CollatzAnalytic.ModNineResolventScalingAndLowerTailNonDegeneracyCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase
open CollatzAnalytic.TwoPowOrderModThreePowLTEBase
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.ModThreePowMartingaleOrthogonalityAndSingularityCore
open CollatzAnalytic.TreeMartingaleExactDualityAndOptionalStoppingCore
open CollatzAnalytic.SyracuseSiblingRayRenormalisationAndMod27TaoClosureCore
open CollatzAnalytic.TowerSyracIterDistEquivalenceAndLpMomentCore
open CollatzAnalytic.MartingaleDifferenceTraceAndStarvationEscapeCore
open CollatzAnalytic.DoobSubcriticalLpMaximalAndLogFreeTreeDensityCore
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.TauberianWinWinCollapseAndJointSideBranchCore

/-! ## 1. Mod-`9` (`r % 9 = 7`) Doubling Chain & `6`-Step Sibling Jump -/

private lemma resolvent_homog_of_ne_two_eight {k x : ℕ} (hk : 1 ≤ k)
    (hnot : ¬ (x % 9 = 2 ∨ x % 9 = 8)) :
    towerEigVec (k + 1) (2 * x) = 2 * towerEigVec (k + 1) x := by
  have hd := towerEigVec_doubling_eq hk x
  rw [towerRHS_eq_of_mod_three hk (towerEigVec_mod_eq hk),
    ite_eq_right_iff.mpr (fun h => absurd h hnot)] at hd
  linarith only [hd]

/-- **Exact `r % 9 = 7` Doubling Chain, `6`-Step Resolvent, & Sibling Anti-Starvation Jump (`Track 60A`):** -/
theorem towerEigVec_mod9_seven_doubling_and_sibling_jump {k : ℕ} (hk : 1 ≤ k) {r : ℕ}
    (hr9 : r % 9 = 7) :
    towerEigVec (k + 1) (2 * r) = 2 * towerEigVec (k + 1) r ∧
    towerEigVec (k + 1) (4 * r) = 4 * towerEigVec (k + 1) r ∧
    towerEigVec (k + 1) (8 * r) = 8 * towerEigVec (k + 1) r ∧
    towerEigVec (k + 1) (32 * r) = 2 * towerEigVec (k + 1) (16 * r) ∧
    towerEigVec (k + 1) r - (1 / 64 : ℝ) * towerEigVec (k + 1) (64 * r) =
      (3 / 16 : ℝ) * towerEigVec k ((16 * r - 1) / 3) +
      (3 / 64 : ℝ) * towerEigVec k ((64 * r - 1) / 3) ∧
    ((64 * r - 1) / 3 = 4 * ((16 * r - 1) / 3) + 1 ∧
      (((16 * r - 1) / 3) % 9 = 7 → ((64 * r - 1) / 3) % 9 = 2)) := by
  have h0 := resolvent_homog_of_ne_two_eight hk (show ¬ (r % 9 = 2 ∨ r % 9 = 8) by omega)
  have h1 : towerEigVec (k + 1) (4 * r) = 2 * towerEigVec (k + 1) (2 * r) := by
    have ht := resolvent_homog_of_ne_two_eight hk (show ¬ ((2 * r) % 9 = 2 ∨ (2 * r) % 9 = 8) by omega)
    simpa [show 2 * (2 * r) = 4 * r by ring] using ht
  have h2 : towerEigVec (k + 1) (8 * r) = 2 * towerEigVec (k + 1) (4 * r) := by
    have ht := resolvent_homog_of_ne_two_eight hk (show ¬ ((4 * r) % 9 = 2 ∨ (4 * r) % 9 = 8) by omega)
    simpa [show 2 * (4 * r) = 8 * r by ring] using ht
  have h4 : towerEigVec (k + 1) (32 * r) = 2 * towerEigVec (k + 1) (16 * r) := by
    have ht := resolvent_homog_of_ne_two_eight hk (show ¬ ((16 * r) % 9 = 2 ∨ (16 * r) % 9 = 8) by omega)
    simpa [show 2 * (16 * r) = 32 * r by ring] using ht
  have hd3 := towerEigVec_doubling_eq hk (8 * r)
  rw [towerRHS_eq_of_mod_three hk (towerEigVec_mod_eq hk),
    ite_eq_left_iff.mpr (fun hn => absurd (Or.inl (by omega : (8 * r) % 9 = 2)) hn)] at hd3
  have h3 : towerEigVec (k + 1) (8 * r) - (1 / 2 : ℝ) * towerEigVec (k + 1) (16 * r) =
      (3 / 2 : ℝ) * towerEigVec k ((16 * r - 1) / 3) := by
    simpa [show 2 * (8 * r) = 16 * r by ring] using hd3
  have hd5 := towerEigVec_doubling_eq hk (32 * r)
  rw [towerRHS_eq_of_mod_three hk (towerEigVec_mod_eq hk),
    ite_eq_left_iff.mpr (fun hn => absurd (Or.inl (by omega : (32 * r) % 9 = 2)) hn)] at hd5
  have h5 : towerEigVec (k + 1) (32 * r) - (1 / 2 : ℝ) * towerEigVec (k + 1) (64 * r) =
      (3 / 2 : ℝ) * towerEigVec k ((64 * r - 1) / 3) := by
    simpa [show 2 * (32 * r) = 64 * r by ring] using hd5
  have h4r : towerEigVec (k + 1) (4 * r) = 4 * towerEigVec (k + 1) r := by linarith only [h0, h1]
  have h8r : towerEigVec (k + 1) (8 * r) = 8 * towerEigVec (k + 1) r := by linarith only [h4r, h2]
  have h6eq : towerEigVec (k + 1) r - (1 / 64 : ℝ) * towerEigVec (k + 1) (64 * r) =
      (3 / 16 : ℝ) * towerEigVec k ((16 * r - 1) / 3) +
      (3 / 64 : ℝ) * towerEigVec k ((64 * r - 1) / 3) := by
    linarith only [h8r, h3, h4, h5]
  refine ⟨h0, h4r, h8r, h4, h6eq, by omega, fun hc4 => by omega⟩

/-! ## 2. Exact Mean `21 / 2` & `0`-Premise Reverse-Hölder Lower-Tail Non-Degeneracy -/

private lemma towerEigVec_coprimeMean_one :
    coprimeMean 1 (towerEigVec 1) = (21 / 2 : ℝ) := by
  have hcc1 : coprimeClasses 1 = {1, 2} := by decide
  unfold coprimeMean
  rw [hcc1]
  norm_num [towerEigVec, towerBaseV1, modThreeFibreAvg]

/-- **Constant Tower Mean Identity (`0` Premises, `Track 60A`):**
For every level `k ≥ 1`, `𝔼_k[v^(k)] = 21 / 2`. -/
theorem towerEigVec_coprimeMean_eq_twenty_one_halves {k : ℕ} (hk : 1 ≤ k) :
    coprimeMean k (towerEigVec k) = (21 / 2 : ℝ) := by
  have hlift : coprimeMean k (towerEigVec 1) = coprimeMean 1 (towerEigVec 1) := by
    induction k with
    | zero => omega
    | succ m ih =>
        rcases Nat.eq_or_lt_of_le hk with heq | hlt
        · have hm0 : m = 0 := by omega
          subst hm0; rfl
        · have hm1 : 1 ≤ m := by omega
          have hstep := coprimeMean_lift_mod_eq hm1 (towerEigVec 1) fun r => by
            rw [← towerEigVec_mod_eq (by decide : 1 ≤ 1) (r % 3 ^ m),
              Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow 3 hm1),
              towerEigVec_mod_eq (by decide : 1 ≤ 1)]
          exact hstep.trans (ih hm1)
  have h1 := coprimeMean_martingale_tower_mul (by decide : 1 ≤ 1) hk (fun _ => 1) (fun _ => rfl)
  have heq : coprimeMean k (towerEigVec k) = coprimeMean k (towerEigVec 1) := by
    simpa [one_mul] using h1.symm
  rw [heq, hlift, towerEigVec_coprimeMean_one]

/-- **Unconditional Haar Lower-Tail Non-Degeneracy (`0` Premises, `Track 60A`):**
Exists a `k`-independent density threshold `θ₀ > 0` such that across all levels `k ≥ 1`, at least
`θ₀` fraction of coprime residue classes `(ℤ / 3^k ℤ)^×` satisfy `21 / 4 ≤ v^(k)(r)`. -/
theorem unconditional_towerEigVec_lower_tail_nondegeneracy :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ k : ℕ, 1 ≤ k →
      θ₀ * ((coprimeClasses k).card : ℝ) ≤
        (((coprimeClasses k).filter (fun r => (21 / 4 : ℝ) ≤ towerEigVec k r)).card : ℝ) := by
  obtain ⟨C₃₂, hC_pos, hbd⟩ := unconditional_towerEigVec_lp_uniform_bound (p := 3 / 2) (by norm_num) (by norm_num)
  refine ⟨(21 / 4 : ℝ) ^ 3 / C₃₂ ^ 2, by positivity, fun k hk => ?_⟩
  set C := coprimeClasses k
  set A := C.filter (fun r => (21 / 4 : ℝ) ≤ towerEigVec k r)
  set B := C.filter (fun r => ¬ ((21 / 4 : ℝ) ≤ towerEigVec k r))
  have hC_pos_card : (0 : ℝ) < (C.card : ℝ) := by
    rw [show C = coprimeClasses k by rfl, coprimeClasses_card hk]
    positivity
  have hmean := towerEigVec_coprimeMean_eq_twenty_one_halves hk
  have hsum_tot : ∑ r ∈ C, towerEigVec k r = (21 / 2 : ℝ) * (C.card : ℝ) := by
    unfold coprimeMean at hmean
    have hne : ((C.card : ℝ)) ≠ 0 := hC_pos_card.ne'
    change (∑ r ∈ C, towerEigVec k r) / (C.card : ℝ) = (21 / 2 : ℝ) at hmean
    rw [div_eq_iff hne] at hmean
    exact hmean
  have hsplit := Finset.sum_filter_add_sum_filter_not C (fun r => (21 / 4 : ℝ) ≤ towerEigVec k r) (towerEigVec k)
  change ∑ r ∈ A, towerEigVec k r + ∑ r ∈ B, towerEigVec k r = ∑ r ∈ C, towerEigVec k r at hsplit
  have hB_le : ∑ r ∈ B, towerEigVec k r ≤ (21 / 4 : ℝ) * (B.card : ℝ) := by
    calc ∑ r ∈ B, towerEigVec k r
        ≤ ∑ _r ∈ B, (21 / 4 : ℝ) := Finset.sum_le_sum fun r hr =>
            le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hr).2)
      _ = (21 / 4 : ℝ) * (B.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hB_card : (B.card : ℝ) ≤ (C.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hB_bound : ∑ r ∈ B, towerEigVec k r ≤ (21 / 4 : ℝ) * (C.card : ℝ) :=
    hB_le.trans (mul_le_mul_of_nonneg_left hB_card (by norm_num))
  have hA_ge : (21 / 4 : ℝ) * (C.card : ℝ) ≤ ∑ r ∈ A, towerEigVec k r := by
    linarith only [hsum_tot, hsplit, hB_bound]
  have hhold := holder_three_halves_finset A (towerEigVec k) (fun r _ => towerEigVec_nonneg hk r)
  have hA_rpow_le : ∑ r ∈ A, (towerEigVec k r) ^ (3 / 2 : ℝ) ≤
      ∑ r ∈ C, (towerEigVec k r) ^ (3 / 2 : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun r _ _ => Real.rpow_nonneg (towerEigVec_nonneg hk r) _)
  have hC_rpow_le : ∑ r ∈ C, (towerEigVec k r) ^ (3 / 2 : ℝ) ≤ C₃₂ * (C.card : ℝ) := by
    have hb := hbd k hk
    unfold coprimeMean at hb
    change (∑ r ∈ C, (towerEigVec k r) ^ (3 / 2 : ℝ)) / (C.card : ℝ) ≤ C₃₂ at hb
    exact (div_le_iff₀ hC_pos_card).mp hb
  have hA_rpow_nn : 0 ≤ ∑ r ∈ A, (towerEigVec k r) ^ (3 / 2 : ℝ) :=
    Finset.sum_nonneg fun r _ => Real.rpow_nonneg (towerEigVec_nonneg hk r) _
  have hA_rpow_sq : (∑ r ∈ A, (towerEigVec k r) ^ (3 / 2 : ℝ)) ^ 2 ≤ (C₃₂ * (C.card : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hA_rpow_nn (hA_rpow_le.trans hC_rpow_le) 2
  have hA_cube : ((21 / 4 : ℝ) * (C.card : ℝ)) ^ 3 ≤ (∑ r ∈ A, towerEigVec k r) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hA_ge 3
  have hcomb : ((21 / 4 : ℝ) * (C.card : ℝ)) ^ 3 ≤ (A.card : ℝ) * (C₃₂ * (C.card : ℝ)) ^ 2 :=
    hA_cube.trans (hhold.trans (mul_le_mul_of_nonneg_left hA_rpow_sq (Nat.cast_nonneg _)))
  have hdiv := div_le_div_of_nonneg_right hcomb (by positivity : 0 ≤ (C₃₂ * (C.card : ℝ)) ^ 2)
  have hC_ne : (C.card : ℝ) ≠ 0 := hC_pos_card.ne'
  have hidL : ((21 / 4 : ℝ) * (C.card : ℝ)) ^ 3 / (C₃₂ * (C.card : ℝ)) ^ 2 =
      ((21 / 4 : ℝ) ^ 3 / C₃₂ ^ 2) * (C.card : ℝ) := by
    field_simp [hC_ne, hC_pos.ne']
  have hidR : (A.card : ℝ) * (C₃₂ * (C.card : ℝ)) ^ 2 / (C₃₂ * (C.card : ℝ)) ^ 2 = (A.card : ℝ) := by
    field_simp [hC_ne, hC_pos.ne']
  rw [hidL, hidR] at hdiv
  exact hdiv

/-! ## 3. Logarithmic Pointwise & Large-Ensemble Post-Record Cesàro Floors (`DE-0142`) -/

/-- Logarithmic pointwise Cesàro tower floor matching the empirical `v^(k)(w) * (log_3 w + 2) >= 3.6`
law (`DE-0142`, avoiding the `w -> r_min(m)` constant-floor refutation). -/
def LogarithmicPointwiseSeedCesaroTowerFloor : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ w : ℕ, 5 ≤ w → w % 2 = 1 → w % 3 ≠ 0 →
    (∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) →
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      (D : ℝ) * (c₀ / (Real.log (w : ℝ) + 2)) ≤ ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) w

/-- Large-ensemble post-record Cesàro tower floor weighted by `1 / w_t` (`∑_{t ∈ T} 1 / w_t ≥ B₀`). -/
def LargeEnsemblePostRecordCesaroTowerFloor : Prop :=
  ∃ c_fl B₀ : ℝ, 0 < c_fl ∧ 0 < B₀ ∧
    ∀ (u : ℕ → ℕ) (_hu : IsNonperiodicSyracuseOrbit u)
      (N_rec : ℕ) (_hrec : ∀ m : ℕ, N_rec < m → u N_rec + 2 ≤ u m)
      (T : Finset ℕ), (∀ t ∈ T, N_rec + 1 ≤ t) →
      B₀ ≤ ∑ t ∈ T, (1 : ℝ) / (orbitLiveSideRoot u t : ℝ) →
      ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
        (D : ℝ) * c_fl * (∑ t ∈ T, (1 : ℝ) / (orbitLiveSideRoot u t : ℝ)) ≤
          ∑ t ∈ T, (1 : ℝ) / (orbitLiveSideRoot u t : ℝ) *
            ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (orbitLiveSideRoot u t)

theorem logarithmic_floor_implies_pointwise_cesaro
    (hlog : LogarithmicPointwiseSeedCesaroTowerFloor) :
    PointwiseSeedCesaroTowerFloor := by
  rcases hlog with ⟨c₀, hc0, hbd⟩
  intro w hw5 hwo hw3 hnp
  obtain ⟨D₀, hD⟩ := hbd w hw5 hwo hw3 hnp
  have hw_ge1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega : 1 ≤ w)
  have hl_nn : 0 ≤ Real.log (w : ℝ) := Real.log_nonneg hw_ge1
  exact ⟨c₀ / (Real.log (w : ℝ) + 2), by positivity, D₀, hD⟩

theorem uniform_post_record_floor_implies_large_ensemble_floor
    (hunif : UniformPostRecordCesaroTowerFloor) :
    LargeEnsemblePostRecordCesaroTowerFloor := by
  rcases hunif with ⟨c_fl, hcfl, hfl⟩
  refine ⟨c_fl, 1, hcfl, zero_lt_one, fun u hu N_rec hrec T hT _ => ?_⟩
  have hper : ∀ t ∈ T, ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      (D : ℝ) * c_fl ≤ ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (orbitLiveSideRoot u t) :=
    fun t ht => hfl u hu N_rec hrec (hT t ht)
  choose Dfn hDfn using hper
  let D_max : ℕ := T.attach.sup (fun p => Dfn p.1 p.2)
  refine ⟨D_max, fun D hD => ?_⟩
  calc (D : ℝ) * c_fl * ∑ t ∈ T, (1 : ℝ) / (orbitLiveSideRoot u t : ℝ)
      = ∑ t ∈ T, (1 : ℝ) / (orbitLiveSideRoot u t : ℝ) * ((D : ℝ) * c_fl) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ t ∈ T, (1 : ℝ) / (orbitLiveSideRoot u t : ℝ) *
          ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (orbitLiveSideRoot u t) := by
        refine Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hDt : Dfn t ht ≤ D_max :=
          Finset.le_sup (f := fun p : {s // s ∈ T} => Dfn p.1 p.2) (Finset.mem_attach T ⟨t, ht⟩)
        exact hDfn t ht D (hDt.trans hD)

/-- **Principal Declaration `#427` (`Track 60A`: `mod 9 = 7` Doubling Chain & Sibling Anti-Starvation,
Tower Mean `21/2`, `0`-Premise Reverse-Hölder Lower-Tail Non-Degeneracy, & `DE-0142` Floor Hierarchy):** -/
theorem mod9_sibling_antistarvation_and_unconditional_lower_tail_nondegeneracy :
    (∀ {k : ℕ}, 1 ≤ k → ∀ {r : ℕ}, r % 9 = 7 →
      towerEigVec (k + 1) (2 * r) = 2 * towerEigVec (k + 1) r ∧
      towerEigVec (k + 1) (4 * r) = 4 * towerEigVec (k + 1) r ∧
      towerEigVec (k + 1) (8 * r) = 8 * towerEigVec (k + 1) r ∧
      towerEigVec (k + 1) (32 * r) = 2 * towerEigVec (k + 1) (16 * r) ∧
      towerEigVec (k + 1) r - (1 / 64 : ℝ) * towerEigVec (k + 1) (64 * r) =
        (3 / 16 : ℝ) * towerEigVec k ((16 * r - 1) / 3) +
        (3 / 64 : ℝ) * towerEigVec k ((64 * r - 1) / 3) ∧
      ((64 * r - 1) / 3 = 4 * ((16 * r - 1) / 3) + 1 ∧
        (((16 * r - 1) / 3) % 9 = 7 → ((64 * r - 1) / 3) % 9 = 2))) ∧
    (∀ {k : ℕ}, 1 ≤ k → coprimeMean k (towerEigVec k) = (21 / 2 : ℝ)) ∧
    (∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ k : ℕ, 1 ≤ k →
      θ₀ * ((coprimeClasses k).card : ℝ) ≤
        (((coprimeClasses k).filter (fun r => (21 / 4 : ℝ) ≤ towerEigVec k r)).card : ℝ)) ∧
    (LogarithmicPointwiseSeedCesaroTowerFloor → PointwiseSeedCesaroTowerFloor) ∧
    (UniformPostRecordCesaroTowerFloor → LargeEnsemblePostRecordCesaroTowerFloor) :=
  ⟨fun {_} hk {_} hr9 => towerEigVec_mod9_seven_doubling_and_sibling_jump hk hr9,
   fun {_} hk => towerEigVec_coprimeMean_eq_twenty_one_halves hk,
   unconditional_towerEigVec_lower_tail_nondegeneracy,
   logarithmic_floor_implies_pointwise_cesaro,
   uniform_post_record_floor_implies_large_ensemble_floor⟩

end CollatzAnalytic.ModNineResolventScalingAndLowerTailNonDegeneracyCore

-- APAF Bioinformatics | ModNineResolventScalingAndLowerTailNonDegeneracyCore.lean | Approved | 2026-12-16
