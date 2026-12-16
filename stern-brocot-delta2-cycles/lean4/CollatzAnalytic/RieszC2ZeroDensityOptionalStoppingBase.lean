/-
DE-0148 Zero-Density Optional-Stopping Duality for Normalised Riesz (C, 2)
Spine Potentials
-/

import CollatzAnalytic.RieszC2ParallelogramBalanceAndSpinePotentialLimitCore
import CollatzAnalytic.TauberianWinWinCollapseAndJointSideBranchCore
import CollatzAnalytic.CriticalAlphaOneTreeGrowthAndErdosReciprocalCore
import CollatzAnalytic.ForwardInvariantBoundaryAntichainCore
import CollatzAnalytic.UntruncatedTsumSideRayCesaroAndTopShellTailFoldCore

namespace CollatzAnalytic.RieszC2ZeroDensityOptionalStoppingBase

open CollatzAnalytic
open CollatzAnalytic.RieszC2ParallelogramBalanceAndSpinePotentialLimitCore
open CollatzAnalytic.TauberianWinWinCollapseAndJointSideBranchCore
open CollatzAnalytic.CriticalAlphaOneTreeGrowthAndErdosReciprocalCore
open CollatzAnalytic.TreeMartingaleExactDualityAndOptionalStoppingCore
open CollatzAnalytic.DoobSubcriticalLpMaximalAndLogFreeTreeDensityCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.SyracuseSiblingRayRenormalisationAndMod27TaoClosureCore
open CollatzAnalytic.ModNineKirchhoffHarmonicFluxAndZeroDriftCore
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.SpineSideBranchRayConservationAndParallelogramTelescopingCore
open CollatzAnalytic.UntruncatedTsumSideRayCesaroAndTopShellTailFoldCore
open CollatzAnalytic.CycleWordFoundations

open Classical in
/-- Natural density zero on `[1, N]` for a predicate `P : ℕ → Prop`. -/
def HasNaturalDensityZero (P : ℕ → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
    (((Finset.Icc (1 : ℕ) N).filter P).card : ℝ) / (N : ℝ) ≤ δ

private lemma iterShortcut_two_pow_mul_eq {k e x : ℕ} (hk : k ≤ e) :
    iterShortcut k (2 ^ e * x) = 2 ^ (e - k) * x := by
  induction k generalizing e with
  | zero => simp [iterShortcut]
  | succ k ih =>
      have hke : k + 1 ≤ e := hk
      have he1 : 1 ≤ e := by omega
      have hsplit : 2 ^ e * x = 2 * (2 ^ (e - 1) * x) := by
        calc 2 ^ e * x = 2 ^ ((e - 1) + 1) * x := by rw [Nat.sub_add_cancel he1]
          _ = 2 * (2 ^ (e - 1) * x) := by rw [pow_succ']; ring
      have hsc : shortcutStep (2 ^ e * x) = 2 ^ (e - 1) * x := by
        unfold shortcutStep
        have hev : (2 ^ e * x) % 2 = 0 := by rw [hsplit]; omega
        simp only [hev, ↓reduceIte]
        rw [hsplit, Nat.mul_div_right _ (by decide)]
      calc iterShortcut (k + 1) (2 ^ e * x)
          = iterShortcut k (shortcutStep (2 ^ e * x)) := rfl
        _ = iterShortcut k (2 ^ (e - 1) * x) := by rw [hsc]
        _ = 2 ^ ((e - 1) - k) * x := ih (by omega)
        _ = 2 ^ (e - (k + 1)) * x := by congr 2; omega

private lemma syr_step_iterShortcut_eq {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    (s j : ℕ) (hj : 1 ≤ j) :
    ∃ e k : ℕ, 1 ≤ k ∧ iterShortcut j (u s) = 2 ^ e * u (s + k) := by
  obtain ⟨a, ha1, haeq⟩ := hu.2.2 s
  have hodd : u s % 2 = 1 := (hu.1 s).2
  have hsc1 : shortcutStep (u s) = 2 ^ (a - 1) * u (s + 1) := by
    unfold shortcutStep
    simp only [show u s % 2 ≠ 0 by omega, ↓reduceIte]
    have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha1]
    have hmul : 3 * u s + 1 = 2 * (2 ^ (a - 1) * u (s + 1)) := by
      calc 3 * u s + 1 = 2 ^ a * u (s + 1) := haeq.symm
        _ = 2 * (2 ^ (a - 1) * u (s + 1)) := by rw [hpow, mul_assoc]
    omega
  by_cases hja : j ≤ a
  · refine ⟨a - j, 1, le_rfl, ?_⟩
    have hj_eq : j = (j - 1) + 1 := (Nat.sub_add_cancel hj).symm
    rw [hj_eq, iterShortcut, hsc1, iterShortcut_two_pow_mul_eq (by omega)]
    congr 2; omega
  · have hja' : a ≤ j := by omega
    have hj1 : j = a + (j - a) := (Nat.add_sub_cancel' hja').symm
    have hiter_a : iterShortcut a (u s) = u (s + 1) := by
      have ha_eq : a = (a - 1) + 1 := (Nat.sub_add_cancel ha1).symm
      rw [ha_eq, iterShortcut, hsc1, iterShortcut_two_pow_mul_eq le_rfl, Nat.sub_self, pow_zero, one_mul]
    rw [hj1, iterShortcut_add, hiter_a]
    obtain ⟨e, k, hk_eq⟩ := ssb_orbit_forward_form hu (j - a) (s + 1)
    refine ⟨e, 1 + k, by omega, ?_⟩
    simpa [Nat.add_assoc] using hk_eq

/-- Every spine node along a non-periodic Syracuse orbit is forward-aperiodic under
`iterShortcut`. -/
lemma nonperiodic_orbit_iterShortcut_aperiodic {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    (s j : ℕ) (hj : 1 ≤ j) : iterShortcut j (u s) ≠ u s := by
  intro heq
  obtain ⟨e, k, hk1, hform⟩ := syr_step_iterShortcut_eq hu s j hj
  rw [hform] at heq
  have hodd : u s % 2 = 1 := (hu.1 s).2
  have he0 : e = 0 := by
    by_contra hne
    have he1 : 1 ≤ e := Nat.pos_of_ne_zero hne
    have hdvd : 2 ∣ 2 ^ e * u (s + k) := dvd_mul_of_dvd_left (dvd_pow_self 2 hne) _
    rw [heq] at hdvd
    omega
  subst he0
  simp only [pow_zero, one_mul] at heq
  have hinj := hu.2.1 heq
  omega

lemma abel_summation_indicator_bound (P : ℕ → Prop) [DecidablePred P] :
    ∀ X : ℕ, 1 ≤ X →
      ∑ n ∈ Finset.Icc 1 X with P n, (1 / (n : ℝ)) =
        (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) +
          ∑ n ∈ Finset.Icc 1 (X - 1),
            (((Finset.Icc 1 n).filter P).card : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) := by
  intro X hX
  induction X, hX using Nat.le_induction with
  | base => by_cases h1 : P 1 <;> simp [Finset.filter_singleton, h1]
  | succ m hm ih =>
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hmem_Icc : m + 1 ∉ Finset.Icc 1 m := by simp
      have hsplit_sum :
          ∑ n ∈ (Finset.Icc 1 (m + 1)).filter P, (1 / (n : ℝ)) =
            (∑ n ∈ (Finset.Icc 1 m).filter P, (1 / (n : ℝ))) +
              (if P (m + 1) then 1 / ((m : ℝ) + 1) else 0) := by
        rw [hIcc, Finset.filter_insert]
        by_cases hPm : P (m + 1)
        · have hmem : m + 1 ∉ (Finset.Icc 1 m).filter P := by simp
          simp only [hPm, ↓reduceIte]
          rw [Finset.sum_insert hmem, Nat.cast_add, Nat.cast_one, add_comm]
        · simp [hPm]
      have hcard_split :
          (((Finset.Icc 1 (m + 1)).filter P).card : ℝ) =
            (((Finset.Icc 1 m).filter P).card : ℝ) + (if P (m + 1) then 1 else 0) := by
        rw [hIcc, Finset.filter_insert]
        by_cases hPm : P (m + 1)
        · have hmem : m + 1 ∉ (Finset.Icc 1 m).filter P := by simp
          simp only [hPm, ↓reduceIte, Finset.card_insert_of_notMem hmem, Nat.cast_add, Nat.cast_one]
        · simp [hPm]
      have htail_split :
          ∑ n ∈ Finset.Icc 1 m,
            (((Finset.Icc 1 n).filter P).card : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) =
            (∑ n ∈ Finset.Icc 1 (m - 1),
              (((Finset.Icc 1 n).filter P).card : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))) +
              (((Finset.Icc 1 m).filter P).card : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) := by
        have hIcc_m : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hmem_m : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
        calc ∑ n ∈ Finset.Icc 1 m,
              (((Finset.Icc 1 n).filter P).card : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))
            = ∑ n ∈ insert m (Finset.Icc 1 (m - 1)),
                (((Finset.Icc 1 n).filter P).card : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) := by
              rw [hIcc_m]
          _ = (((Finset.Icc 1 m).filter P).card : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) +
              ∑ n ∈ Finset.Icc 1 (m - 1),
                (((Finset.Icc 1 n).filter P).card : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) :=
              Finset.sum_insert hmem_m
          _ = _ := add_comm _ _
      rw [hsplit_sum, ih, Nat.add_sub_cancel, htail_split]
      rw [Nat.cast_add, Nat.cast_one, hcard_split]
      by_cases hPm : P (m + 1) <;> simp only [hPm, ↓reduceIte] <;> field_simp <;> ring

lemma harmonic_three_pow_le (D : ℕ) :
    ∑ n ∈ Finset.Icc (1 : ℕ) (3 ^ D), (1 / (n : ℝ)) ≤ 1 + 2 * (D : ℝ) := by
  induction D with
  | zero => simp
  | succ D ih =>
      have hpow_ge1 : 1 ≤ 3 ^ D := Nat.one_le_pow D 3 (by decide)
      have hIcc_split :
          Finset.Icc (1 : ℕ) (3 ^ (D + 1)) =
            Finset.Icc (1 : ℕ) (3 ^ D) ∪ Finset.Icc (3 ^ D + 1 : ℕ) (3 ^ (D + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]
        have : 3 ^ D ≤ 3 ^ (D + 1) := by rw [pow_succ]; omega
        omega
      have hdisj : Disjoint (Finset.Icc (1 : ℕ) (3 ^ D))
          (Finset.Icc (3 ^ D + 1 : ℕ) (3 ^ (D + 1))) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Icc] at hx1 hx2; omega
      rw [hIcc_split, Finset.sum_union hdisj]
      have hblock :
          ∑ n ∈ Finset.Icc (3 ^ D + 1 : ℕ) (3 ^ (D + 1)), (1 / (n : ℝ)) ≤ 2 := by
        calc ∑ n ∈ Finset.Icc (3 ^ D + 1 : ℕ) (3 ^ (D + 1)), (1 / (n : ℝ))
            ≤ ∑ _n ∈ Finset.Icc (3 ^ D + 1 : ℕ) (3 ^ (D + 1)), (1 / ((3 ^ D : ℕ) : ℝ)) := by
              refine Finset.sum_le_sum (fun n hn => ?_)
              simp only [Finset.mem_Icc] at hn
              have hn_ge : ((3 ^ D : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ^ D ≤ n)
              have hp : (0 : ℝ) < ((3 ^ D : ℕ) : ℝ) := by exact_mod_cast hpow_ge1
              exact one_div_le_one_div_of_le hp hn_ge
          _ = ((Finset.Icc (3 ^ D + 1 : ℕ) (3 ^ (D + 1))).card : ℝ) / ((3 ^ D : ℕ) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
          _ = (2 * ((3 ^ D : ℕ) : ℝ)) / ((3 ^ D : ℕ) : ℝ) := by
              congr 1
              have hcard : (Finset.Icc (3 ^ D + 1 : ℕ) (3 ^ (D + 1))).card = 2 * 3 ^ D := by
                rw [Nat.card_Icc, pow_succ]; omega
              rw [hcard]; push_cast; ring
          _ = 2 := by
              have hp : ((3 ^ D : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 3 ^ D ≠ 0)
              field_simp
      rw [Nat.cast_add, Nat.cast_one]
      linarith

private lemma logHarmonicSum_three_pow_div_vanishes (P : ℕ → Prop)
    (hzero : HasNaturalDensityZero P) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
      logHarmonicSum P (3 ^ D) / (D : ℝ) ≤ ε := by
  classical
  have hδ : 0 < ε / 6 := by linarith
  obtain ⟨N₀, hN₀1, hN₀⟩ := hzero (ε / 6) hδ
  let B : ℝ := ∑ n ∈ Finset.Icc (1 : ℕ) (N₀ - 1),
    (((Finset.Icc 1 n).filter P).card : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun _ _ => by positivity)
  obtain ⟨D₁, hD₁⟩ := exists_nat_gt (6 * (B + 1) / ε)
  refine ⟨max D₁ N₀, le_max_of_le_right hN₀1, fun D hD => ?_⟩
  have hD1 : 1 ≤ D := le_trans hN₀1 (le_trans (le_max_right D₁ N₀) hD)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
  have hpow1 : 1 ≤ 3 ^ D := Nat.one_le_pow D 3 (by decide)
  have hpow_ge : N₀ ≤ 3 ^ D := by
    have hD_N₀ : N₀ ≤ D := le_trans (le_max_right D₁ N₀) hD
    have hlin : D < 3 ^ D := Nat.lt_pow_self (by decide : 1 < 3)
    omega
  have habel := abel_summation_indicator_bound P (3 ^ D) hpow1
  have htop : (((Finset.Icc 1 (3 ^ D)).filter P).card : ℝ) / ((3 ^ D : ℕ) : ℝ) ≤ ε / 6 :=
    hN₀ (3 ^ D) hpow_ge
  have htail :
      ∑ n ∈ Finset.Icc (1 : ℕ) (3 ^ D - 1),
        (((Finset.Icc 1 n).filter P).card : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) ≤
        B + (ε / 6) * (1 + 2 * (D : ℝ)) := by
    by_cases hle : 3 ^ D - 1 ≤ N₀ - 1
    · have hsub : Finset.Icc (1 : ℕ) (3 ^ D - 1) ⊆ Finset.Icc (1 : ℕ) (N₀ - 1) := by
        intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
      have hle_B : ∑ n ∈ Finset.Icc (1 : ℕ) (3 ^ D - 1),
          (((Finset.Icc 1 n).filter P).card : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) ≤ B :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      have hextra : 0 ≤ (ε / 6) * (1 + 2 * (D : ℝ)) := by positivity
      linarith
    · have hsplit :
          Finset.Icc (1 : ℕ) (3 ^ D - 1) =
            Finset.Icc (1 : ℕ) (N₀ - 1) ∪ Finset.Icc N₀ (3 ^ D - 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc (1 : ℕ) (N₀ - 1)) (Finset.Icc N₀ (3 ^ D - 1)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Icc] at hx1 hx2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hhi :
          ∑ n ∈ Finset.Icc N₀ (3 ^ D - 1),
            (((Finset.Icc 1 n).filter P).card : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) ≤
            (ε / 6) * (1 + 2 * (D : ℝ)) := by
        calc ∑ n ∈ Finset.Icc N₀ (3 ^ D - 1),
              (((Finset.Icc 1 n).filter P).card : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))
            ≤ ∑ n ∈ Finset.Icc N₀ (3 ^ D - 1), (ε / 6) * (1 / ((n : ℝ) + 1)) := by
              apply Finset.sum_le_sum
              intro n hn
              simp only [Finset.mem_Icc] at hn
              have hn_dens := hN₀ n hn.1
              have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : 0 < n + 1)
              have hdiv_eq :
                  (((Finset.Icc 1 n).filter P).card : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) =
                    ((((Finset.Icc 1 n).filter P).card : ℝ) / (n : ℝ)) * (1 / ((n : ℝ) + 1)) := by
                field_simp
              rw [hdiv_eq]
              exact mul_le_mul_of_nonneg_right hn_dens (by positivity)
          _ = (ε / 6) * ∑ n ∈ Finset.Icc N₀ (3 ^ D - 1), (1 / ((n : ℝ) + 1)) := by
              rw [Finset.mul_sum]
          _ ≤ (ε / 6) * ∑ n ∈ Finset.Icc (1 : ℕ) (3 ^ D), (1 / (n : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ hδ.le
              have hinj :
                  ∑ n ∈ Finset.Icc N₀ (3 ^ D - 1), (1 / ((n : ℝ) + 1)) =
                    ∑ m ∈ Finset.Icc (N₀ + 1) (3 ^ D), (1 / (m : ℝ)) := by
                refine Finset.sum_bij (fun n _ => n + 1)
                  (fun n hn => by simp only [Finset.mem_Icc] at hn ⊢; omega)
                  (fun n₁ _ n₂ _ h => by omega)
                  (fun m hm => ⟨m - 1, by simp only [Finset.mem_Icc] at hm ⊢; omega, by
                    simp only [Finset.mem_Icc] at hm; omega⟩)
                  (fun n _ => by simp [Nat.cast_add, Nat.cast_one])
              rw [hinj]
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
              · intro _ _ _; positivity
          _ ≤ (ε / 6) * (1 + 2 * (D : ℝ)) :=
              mul_le_mul_of_nonneg_left (harmonic_three_pow_le D) hδ.le
      linarith
  have hbd : logHarmonicSum P (3 ^ D) ≤ ε / 6 + B + (ε / 6) * (1 + 2 * (D : ℝ)) := by
    have hlog_eq : logHarmonicSum P (3 ^ D) = ∑ n ∈ Finset.Icc 1 (3 ^ D) with P n, (1 / (n : ℝ)) := by
      unfold logHarmonicSum; rfl
    linarith
  have hD_lt : 6 * (B + 1) / ε < (D : ℝ) := by
    have : (D₁ : ℝ) ≤ (D : ℝ) := by exact_mod_cast le_trans (le_max_left D₁ N₀) hD
    linarith
  have hB_D : (B + ε / 3) / (D : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ hD_pos]
    have hmul : 6 * (B + 1) < (D : ℝ) * ε := (div_lt_iff₀ hε).mp hD_lt
    have hD1_r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
    nlinarith [hD1_r, hmul]
  calc logHarmonicSum P (3 ^ D) / (D : ℝ)
      ≤ (ε / 6 + B + (ε / 6) * (1 + 2 * (D : ℝ))) / (D : ℝ) :=
        div_le_div_of_nonneg_right hbd hD_pos.le
    _ = (B + ε / 3) / (D : ℝ) + ε / 3 := by field_simp; ring
    _ ≤ ε / 2 + ε / 3 := by linarith
    _ ≤ ε := by linarith

/-- **DE-0148 Zero-Density Optional-Stopping Duality (`0` Premises):**
If `ReachesSeed (u s)` has natural density `0`, then `spineFullRieszC2Pot (u s) H → 0`. -/
theorem single_spine_node_riesz_c2_vanishes_of_zero_densities
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (s : ℕ) (hs : 1 ≤ s)
    (hzero : HasNaturalDensityZero (ReachesSeed (u s))) :
    ∀ {ε : ℝ}, 0 < ε → ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
      spineFullRieszC2Pot (u s) H ≤ ε := by
  classical
  intro ε hε
  obtain ⟨C_joint, hCj_pos, hCj⟩ := joint_roots_wt_cancelled_optStopTerm2_bound
  have hw5 : 5 ≤ u s := orbit_ge_five_of_one_le hu hs
  have hw_odd : u s % 2 = 1 := (hu.1 s).2
  have hw3 : u s % 3 ≠ 0 := ssb_orbit_coprime_three hu hs
  have hnp : ∀ j : ℕ, 1 ≤ j → iterShortcut j (u s) ≠ u s :=
    nonperiodic_orbit_iterShortcut_aperiodic hu s
  have hε1 : 0 < ε / 84 := by linarith
  obtain ⟨D₁, hD₁1, hD₁⟩ := logHarmonicSum_three_pow_div_vanishes (ReachesSeed (u s)) hzero hε1
  have hε2 : 0 < (ε / 6) ^ 3 / C_joint := by positivity
  obtain ⟨N₂, hN₂1, hN₂⟩ := hzero ((ε / 6) ^ 3 / C_joint) hε2
  obtain ⟨D₃, hD₃⟩ := exists_nat_gt (84 / ε)
  let D₀ : ℕ := max (max D₁ N₂) (max (max 2 D₃) (u s))
  have hces_vanish : ∀ D : ℕ, D₀ ≤ D → spineFullCesaroPot (u s) D ≤ ε / 2 := by
    intro D hD
    have hD_D₁ : D₁ ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hD
    have hD_N₂ : N₂ ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD
    have hD_2 : 2 ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hD)
    have hD_D₃ : D₃ ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hD)
    have hD_u : u s ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hD)
    have hX_ge : u s ≤ 3 ^ D := le_trans hD_u (le_of_lt (Nat.lt_pow_self (by decide : 1 < 3)))
    have hX9 : 9 ≤ 3 ^ D := by
      have : 3 ^ 2 ≤ 3 ^ D := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hD_2
      omega
    have hD_pow : N₂ ≤ 3 ^ D := le_trans hD_N₂ (le_of_lt (Nat.lt_pow_self (by decide : 1 < 3)))
    have hlog3 : Nat.log 3 (3 ^ D) = D := Nat.log_pow (by decide : 1 < 3) D
    have hw_pos : (0 : ℝ) < (u s : ℝ) := by exact_mod_cast (by omega : 0 < u s)
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have ht1_sum := optStopTerm1_sum_le_fourteen_mul_tree_harmonic
      (w := u s) (X := 3 ^ D) (D := D - 1) hw5 hw_odd hw3 hnp
    have ht1_div :
        (1 / (D : ℝ)) * ∑ d ∈ Finset.Icc 1 (D - 1), optStopTerm1 (u s) (3 ^ D) d / (u s : ℝ) ≤ ε / 6 := by
      have hpull :
          (1 / (D : ℝ)) * ∑ d ∈ Finset.Icc 1 (D - 1), optStopTerm1 (u s) (3 ^ D) d / (u s : ℝ) =
            (1 / ((D : ℝ) * (u s : ℝ))) * ∑ d ∈ Finset.Icc 1 (D - 1), optStopTerm1 (u s) (3 ^ D) d := by
        rw [← Finset.sum_div]; field_simp
      rw [hpull]
      have hscaled :
          (1 / ((D : ℝ) * (u s : ℝ))) * ∑ d ∈ Finset.Icc 1 (D - 1), optStopTerm1 (u s) (3 ^ D) d ≤
            14 * (logHarmonicSum (ReachesSeed (u s)) (3 ^ D) / (D : ℝ)) := by
        calc (1 / ((D : ℝ) * (u s : ℝ))) * ∑ d ∈ Finset.Icc 1 (D - 1), optStopTerm1 (u s) (3 ^ D) d
            ≤ (1 / ((D : ℝ) * (u s : ℝ))) *
                (14 * (u s : ℝ) * logHarmonicSum (ReachesSeed (u s)) (3 ^ D)) :=
              mul_le_mul_of_nonneg_left ht1_sum (by positivity)
          _ = 14 * (logHarmonicSum (ReachesSeed (u s)) (3 ^ D) / (D : ℝ)) := by
              field_simp
      calc (1 / ((D : ℝ) * (u s : ℝ))) * ∑ d ∈ Finset.Icc 1 (D - 1), optStopTerm1 (u s) (3 ^ D) d
          ≤ 14 * (logHarmonicSum (ReachesSeed (u s)) (3 ^ D) / (D : ℝ)) := hscaled
        _ ≤ 14 * (ε / 84) := mul_le_mul_of_nonneg_left (hD₁ D hD_D₁) (by norm_num)
        _ = ε / 6 := by ring
    have ht2_each : ∀ d ∈ Finset.Icc 1 (D - 1),
        optStopTerm2 (u s) (3 ^ D) d / (u s : ℝ) ≤ ε / 6 := by
      intro d hd
      simp only [Finset.mem_Icc] at hd
      have hd_log : d ≤ Nat.log 3 (3 ^ D) := by rw [hlog3]; omega
      have hsing : ∀ w ∈ ({u s} : Finset ℕ),
          5 ≤ w ∧ w % 2 = 1 ∧ w % 3 ≠ 0 ∧ (∀ j, 1 ≤ j → iterShortcut j w ≠ w) ∧ w ≤ 3 ^ D := by
        intro w hw; simp only [Finset.mem_singleton] at hw; subst hw
        exact ⟨hw5, hw_odd, hw3, hnp, hX_ge⟩
      have hdisj : ∀ w₁ ∈ ({u s} : Finset ℕ), ∀ w₂ ∈ ({u s} : Finset ℕ), w₁ ≠ w₂ →
          ∀ m, ReachesSeed w₁ m → ¬ ReachesSeed w₂ m := by
        intro w₁ hw₁ w₂ hw₂ hne; simp only [Finset.mem_singleton] at hw₁ hw₂; subst hw₁ hw₂
        exact absurd rfl hne
      have hcub := (hCj ({u s}) (3 ^ D) d hX9 hd.1 hd_log hsing hdisj).1
      simp only [Finset.sum_singleton] at hcub
      have hodd_sub : (oddAllSet (u s) (3 ^ D)).card ≤ ((Finset.Icc 1 (3 ^ D)).filter (ReachesSeed (u s))).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [oddAllSet, reachCop3Set, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        exact ⟨hp.1.1, hp.1.2.2⟩
      have hodd_dens : ((oddAllSet (u s) (3 ^ D)).card : ℝ) / ((3 ^ D : ℕ) : ℝ) ≤ (ε / 6) ^ 3 / C_joint := by
        calc ((oddAllSet (u s) (3 ^ D)).card : ℝ) / ((3 ^ D : ℕ) : ℝ)
            ≤ (((Finset.Icc 1 (3 ^ D)).filter (ReachesSeed (u s))).card : ℝ) / ((3 ^ D : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hodd_sub) (by positivity)
          _ ≤ (ε / 6) ^ 3 / C_joint := hN₂ (3 ^ D) hD_pow
      have hnonneg2 := (syracuse_bounded_horizon_optional_stopping (D := d) hX_ge).2.1
      have hdiv_nonneg : 0 ≤ optStopTerm2 (u s) (3 ^ D) d / (u s : ℝ) := div_nonneg hnonneg2 hw_pos.le
      have hpow3 : (optStopTerm2 (u s) (3 ^ D) d / (u s : ℝ)) ^ 3 ≤ (ε / 6) ^ 3 := by
        calc (optStopTerm2 (u s) (3 ^ D) d / (u s : ℝ)) ^ 3
            = (1 / (u s : ℝ) * optStopTerm2 (u s) (3 ^ D) d) ^ 3 := by ring
          _ ≤ C_joint * (((oddAllSet (u s) (3 ^ D)).card : ℝ) / ((3 ^ D : ℕ) : ℝ)) := hcub
          _ ≤ C_joint * ((ε / 6) ^ 3 / C_joint) := mul_le_mul_of_nonneg_left hodd_dens hCj_pos.le
          _ = (ε / 6) ^ 3 := by field_simp
      exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) hpow3
    have ht2_div :
        (1 / (D : ℝ)) * ∑ d ∈ Finset.Icc 1 (D - 1), optStopTerm2 (u s) (3 ^ D) d / (u s : ℝ) ≤ ε / 6 := by
      calc (1 / (D : ℝ)) * ∑ d ∈ Finset.Icc 1 (D - 1), optStopTerm2 (u s) (3 ^ D) d / (u s : ℝ)
          ≤ (1 / (D : ℝ)) * ∑ _d ∈ Finset.Icc 1 (D - 1), (ε / 6) := by
            apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum ht2_each) (by positivity)
        _ = ((Finset.Icc 1 (D - 1)).card : ℝ) / (D : ℝ) * (ε / 6) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (ε / 6) := by
            apply mul_le_mul_of_nonneg_right _ (by linarith)
            rw [div_le_one hD_pos]
            exact_mod_cast (show (Finset.Icc 1 (D - 1)).card ≤ D by rw [Nat.card_Icc]; omega)
        _ = ε / 6 := one_mul _
    have hk1_le : (1 / (D : ℝ)) * (towerEigVec 1 (u s) / (u s : ℝ)) ≤ ε / 6 := by
      have htev1 : towerEigVec 1 (u s) ≤ 14 := by
        simpa using towerEigVec_le_fourteen_mul_two_pow (k := 1) (r := u s) le_rfl hw3
      have hD_lt : 84 / ε < (D : ℝ) := lt_of_lt_of_le hD₃ (by exact_mod_cast hD_D₃)
      have hD_inv : 14 ≤ ε / 6 * (D : ℝ) := by
        have hmul := (div_lt_iff₀ hε).mp hD_lt
        linarith
      calc (1 / (D : ℝ)) * (towerEigVec 1 (u s) / (u s : ℝ))
          ≤ (1 / (D : ℝ)) * (14 / 1) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact div_le_div₀ (by positivity) htev1 (by norm_num) (by exact_mod_cast (hu.1 s).1)
        _ ≤ ε / 6 := by
            rw [div_one, one_div_mul_eq_div, div_le_iff₀ hD_pos]
            exact hD_inv
    have hsplit_eq :
        spineFullCesaroPot (u s) D =
          (1 / (D : ℝ)) * (towerEigVec 1 (u s) / (u s : ℝ)) +
          (1 / (D : ℝ)) * ∑ d ∈ Finset.Icc 1 (D - 1), optStopTerm1 (u s) (3 ^ D) d / (u s : ℝ) +
          (1 / (D : ℝ)) * ∑ d ∈ Finset.Icc 1 (D - 1), optStopTerm2 (u s) (3 ^ D) d / (u s : ℝ) := by
      unfold spineFullCesaroPot
      have hIcc_D : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc_D, Finset.sum_insert (by simp)]
      have hshift :
          ∑ k ∈ Finset.Icc 2 D, towerEigVec k (u s) / (u s : ℝ) =
            ∑ d ∈ Finset.Icc 1 (D - 1),
              (optStopTerm1 (u s) (3 ^ D) d / (u s : ℝ) + optStopTerm2 (u s) (3 ^ D) d / (u s : ℝ)) := by
        refine Finset.sum_bij (fun k _ => k - 1)
          (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega)
          (fun k₁ hk₁ k₂ hk₂ h => by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
          (fun d hd => ⟨d + 1, by simp only [Finset.mem_Icc] at hd ⊢; omega, by simp⟩)
          (fun k hk => by
            simp only [Finset.mem_Icc] at hk
            have hk_eq : (k - 1) + 1 = k := by omega
            have hopt := (syracuse_bounded_horizon_optional_stopping (D := k - 1) hX_ge).2.2.1
            rw [hk_eq] at hopt
            rw [hopt, add_div])
      rw [hshift, Finset.sum_add_distrib]
      ring
    linarith
  let M_head : ℝ := ∑ D ∈ Finset.Icc 1 (D₀ - 1), spineFullCesaroPot (u s) D
  have hM_nonneg : 0 ≤ M_head := Finset.sum_nonneg (fun d _ => spineFullCesaroPot_nonneg (u s) d)
  obtain ⟨H₁, hH₁⟩ := exists_nat_gt (2 * M_head / ε)
  refine ⟨max H₁ (max D₀ 2), le_max_of_le_right (le_max_right D₀ 2), fun H hH => ?_⟩
  have hHD₀ : D₀ ≤ H := le_trans (le_trans (le_max_left D₀ 2) (le_max_right H₁ _)) hH
  have hHH₁ : H₁ ≤ H := le_trans (le_max_left H₁ _) hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hD₀1 : 1 ≤ D₀ := le_trans (by decide : 1 ≤ 2)
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hIcc : Finset.Icc 1 H = Finset.Icc 1 (D₀ - 1) ∪ Finset.Icc D₀ H := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (D₀ - 1)) (Finset.Icc D₀ H) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2; omega
  have hsum_tail : ∑ D ∈ Finset.Icc D₀ H, spineFullCesaroPot (u s) D ≤ (H : ℝ) * (ε / 2) := by
    calc ∑ D ∈ Finset.Icc D₀ H, spineFullCesaroPot (u s) D
        ≤ ∑ _D ∈ Finset.Icc D₀ H, (ε / 2) :=
          Finset.sum_le_sum (fun D hD => hces_vanish D (Finset.mem_Icc.mp hD).1)
      _ = ((Finset.Icc D₀ H).card : ℝ) * (ε / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (H : ℝ) * (ε / 2) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact_mod_cast (show (Finset.Icc D₀ H).card ≤ H by rw [Nat.card_Icc]; omega)
  have hhead_le : M_head / (H : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ hH_pos]
    have hH_gt : 2 * M_head / ε < (H : ℝ) := lt_of_lt_of_le hH₁ (by exact_mod_cast hHH₁)
    nlinarith [(div_lt_iff₀ hε).mp hH_gt]
  calc spineFullRieszC2Pot (u s) H
      = (1 / (H : ℝ)) * (M_head + ∑ D ∈ Finset.Icc D₀ H, spineFullCesaroPot (u s) D) := by
        unfold spineFullRieszC2Pot; rw [hIcc, Finset.sum_union hdisj]
    _ ≤ (1 / (H : ℝ)) * (M_head + (H : ℝ) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = M_head / (H : ℝ) + ε / 2 := by field_simp
    _ ≤ ε := by linarith

/-- Contrapositive of `DE-0148`: a positive `limsup` of `spineFullRieszC2Pot (u s) H`
at even a single spine node forces positive upper natural density of `ReachesSeed (u s)`. -/
theorem positive_riesz_c2_limsup_forces_positive_upper_tree_density
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (s : ℕ) (hs : 1 ≤ s)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlim : ∀ H₀ : ℕ, ∃ H : ℕ, H₀ ≤ H ∧ c₀ ≤ spineFullRieszC2Pot (u s) H) :
    ¬ HasNaturalDensityZero (ReachesSeed (u s)) := by
  intro hzero
  obtain ⟨H₀, _, hH₀⟩ := single_spine_node_riesz_c2_vanishes_of_zero_densities hu s hs hzero
    (by linarith : 0 < c₀ / 2)
  obtain ⟨H, hH, hge⟩ := hlim H₀
  linarith [hH₀ H hH]

end CollatzAnalytic.RieszC2ZeroDensityOptionalStoppingBase

-- APAF Bioinformatics | RieszC2ZeroDensityOptionalStoppingBase.lean | Approved | 2026-12-16
