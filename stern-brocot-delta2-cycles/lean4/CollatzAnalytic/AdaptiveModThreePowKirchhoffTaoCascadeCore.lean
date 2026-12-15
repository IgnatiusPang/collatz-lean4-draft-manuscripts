/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.UniversalSiblingTripleModThreePowZeroSumCore
import CollatzAnalytic.ConstantBandSliceExtinctionCore

/-!
# Adaptive `mod 3^k` Kirchhoff Hierarchy & Supercritical `Tao + Wu + Family 382` Cascade (`Track 57C`, `#391`)

Closes Track 57C and exports `#391` on top of `UniversalSiblingTripleModThreePowZeroSumCore` and
`ConstantBandSliceExtinctionCore`:

1. **`PostRecordAnyLevelMod3PowKirchhoffBudget` & `PostRecordFixedLevelMod3PowKirchhoffBudget`:**
   Weakens fixed `mod 9` (`PostRecordOddTopTritZeroDriftBudget`) and fixed `mod 27`
   (`PostRecordMod27SiblingRenormalisedBudget`) hypotheses into an **adaptive-level** `mod 3^k`
   Kirchhoff budget permitting the depth `k ≥ 2` to vary with each post-record seed/horizon `(w, J)`.
2. **Strict Hierarchy & Trap-Free Cesàro Closure:**
   Proves `FixedMod9 → AdaptiveTower`, `FixedMod27 → AdaptiveTower`, `FixedLevel K → AdaptiveTower`,
   and `AdaptiveTower → PostRecordTrapFreeCesaroValleyLogDensity` with universal constant
   `c_tower / (2 * Real.log 2) > 0` (independent of how deep `k` adapts per horizon!).
3. **`syr_tail_record_general_two_log_horizon_lock` & `#391`:**
   Generalises the tail-record supercritical Baker horizon lock to any `HasTwoLogMeasure κ C_κ`
   (`κ ≥ 1`), driving the full `Tao (2019)` + `Wu (κ = 9)` + conditional clean-room OpenAI Family 382
   (`κ = 1 + ε`) divergence-exclusion cascade.
-/

namespace CollatzAnalytic.AdaptiveModThreePowKirchhoffTaoCascadeCore

open scoped BigOperators Classical
open Real Filter CollatzLean
open CollatzAnalytic.CycleWordFoundations CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.ForwardInvariantBoundaryAntichainCore
open CollatzAnalytic.SyracuseAntichainPowerDecayRefutationCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore
open CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase
open CollatzAnalytic.ModNineKirchhoffHarmonicFluxAndZeroDriftCore
open CollatzAnalytic.DyadicKirchhoffShellTelescopingAndAlphaOneBase
open CollatzAnalytic.TailRecordWuSupercriticalHorizonAndFirstPeakLockCore
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.ValleyOnlyHarmonicEquivalenceAndInfiniteProductCore
open CollatzAnalytic.DualRemainderInfiniteProductAndCesaroValleyCore
open CollatzAnalytic.UnconditionalTailRecordAndTrapFreeCesaroCascadeCore
open CollatzAnalytic.PostRecordTopTritEquidistributionTaoClosureCore
open CollatzAnalytic.SyracuseSiblingRayRenormalisationAndMod27TaoClosureCore
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.ModThreePowMartingaleOrthogonalityAndSingularityCore
open CollatzAnalytic.AllLevelZeroDriftKirchhoffFluxBase
open CollatzAnalytic.ConstantBandSliceExtinctionCore

/-! ## 1. Adaptive-Level & Fixed-Level `mod 3^k` Post-Record Kirchhoff Budgets -/

/-- **Adaptive-Level `mod 3^k` Post-Record Kirchhoff Budget (`Track 57C`):**
Weakened hypothesis requiring only that for each post-record live side-branch root `w` and
large `X` (`J = Nat.log 2 (X / w)`), *some* finite tower level `k ≥ 2` achieves normalised
non-negative Kirchhoff surplus `c_tower * ((1 / 2) * v_max^(k)) * (J / w) ≤ J * v^(k)(w)/w + ∑ ∑ (jacSlack_k + fluc_k)`. -/
def PostRecordAnyLevelMod3PowKirchhoffBudget : Prop :=
  ∃ c_tower : ℝ, 0 < c_tower ∧
    ∀ (u : ℕ → ℕ) (_hu : IsNonperiodicSyracuseOrbit u) (N_rec : ℕ)
      (_hrec : ∀ m : ℕ, N_rec < m → u N_rec + 2 ≤ u m) (t : ℕ), N_rec + 1 ≤ t →
      let w := orbitLiveSideRoot u t
      ∃ X_tower : ℕ, ∀ X : ℕ, X_tower ≤ X →
        let J := Nat.log 2 (X / w)
        ∃ k : ℕ, 2 ≤ k ∧
          c_tower * ((1 / 2 : ℝ) * towerSupMax k) * ((J : ℝ) / (w : ℝ)) ≤
            (J : ℝ) * (towerEigVec k w / (w : ℝ)) +
              ∑ j ∈ Finset.range J, ∑ n ∈ oddInSet w (2 ^ j * w),
                (towerOddJacSlack k n + towerOddTopTritFluc k n)

/-- Fixed-level `mod 3^K` post-record Kirchhoff budget at any single depth `K ≥ 2`. -/
def PostRecordFixedLevelMod3PowKirchhoffBudget (K : ℕ) : Prop :=
  ∃ c_K : ℝ, 0 < c_K ∧
    ∀ (u : ℕ → ℕ) (_hu : IsNonperiodicSyracuseOrbit u) (N_rec : ℕ)
      (_hrec : ∀ m : ℕ, N_rec < m → u N_rec + 2 ≤ u m) (t : ℕ), N_rec + 1 ≤ t →
      let w := orbitLiveSideRoot u t
      ∃ X_K : ℕ, ∀ X : ℕ, X_K ≤ X →
        let J := Nat.log 2 (X / w)
        c_K * ((1 / 2 : ℝ) * towerSupMax K) * ((J : ℝ) / (w : ℝ)) ≤
          (J : ℝ) * (towerEigVec K w / (w : ℝ)) +
            ∑ j ∈ Finset.range J, ∑ n ∈ oddInSet w (2 ^ j * w),
              (towerOddJacSlack K n + towerOddTopTritFluc K n)

/-- **Hierarchy Inclusion I (`FixedMod9 → AdaptiveTower`):**
Campaign 53's `PostRecordOddTopTritZeroDriftBudget` injects strictly into `k = 2` (`c_tower = 1 / 11`). -/
theorem fixed_mod9_budget_implies_adaptive_tower_budget
    (hmod9 : PostRecordOddTopTritZeroDriftBudget) :
    PostRecordAnyLevelMod3PowKirchhoffBudget := by
  refine ⟨1 / 11, by norm_num, fun u hu N_rec hrec t ht => ?_⟩
  rcases hmod9 u hu N_rec hrec t ht with ⟨X_drift, hX⟩
  refine ⟨X_drift, fun X hXd => ⟨2, le_rfl, ?_⟩⟩
  have helig := post_record_sideRoot_kirchhoff_eligible hu N_rec hrec ht
  dsimp only at helig
  set w := orbitLiveSideRoot u t
  set J := Nat.log 2 (X / w)
  have hfluc := hX X hXd
  dsimp only at hfluc
  have hw2 : (2 : ℝ) ≤ towerEigVec 2 w := by
    rw [towerEigVec_k2_eq_modNineEigVec]
    exact ((modNineEigVec_bounds w).1 helig.2.2.1).1
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hsup2 : towerSupMax 2 = 22 := towerSupMax_k2_and_k3.1
  have hsum_fluc : ∑ j ∈ Finset.range J, ∑ n ∈ oddInSet w (2 ^ j * w), oddTopTritFluc n ≤
      ∑ j ∈ Finset.range J, ∑ n ∈ oddInSet w (2 ^ j * w),
        (towerOddJacSlack 2 n + towerOddTopTritFluc 2 n) := by
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun n hn => ?_
    have hn3 : n % 3 ≠ 0 := (Finset.mem_filter.mp hn).2.2.1
    have hjac := towerOddJacSlack_nonneg (by decide : 2 ≤ 2) hn3
    have hfl_eq : towerOddTopTritFluc 2 n = oddTopTritFluc n := by
      simp [towerOddTopTritFluc, towerTopTritFluc_k2_eq, oddTopTritFluc]
    linarith only [hjac, hfl_eq]
  have hj_mul : 2 * ((J : ℝ) / (w : ℝ)) ≤ (J : ℝ) * (towerEigVec 2 w / (w : ℝ)) := by
    have hdiv := div_le_div_of_nonneg_right hw2 hw_pos.le
    calc 2 * ((J : ℝ) / (w : ℝ)) = (J : ℝ) * (2 / (w : ℝ)) := by ring
      _ ≤ (J : ℝ) * (towerEigVec 2 w / (w : ℝ)) := mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg J)
  rw [hsup2]
  linarith only [hfluc, hsum_fluc, hj_mul]

/-- **Hierarchy Inclusion II (`FixedMod27 → AdaptiveTower`):**
Campaign 54's `PostRecordMod27SiblingRenormalisedBudget` injects into `AdaptiveTower` (`k = 2`). -/
theorem fixed_mod27_budget_implies_adaptive_tower_budget
    (hmod27 : PostRecordMod27SiblingRenormalisedBudget) :
    PostRecordAnyLevelMod3PowKirchhoffBudget := by
  rcases hmod27 with ⟨c_m27, hcm27_pos, hbudg⟩
  refine ⟨c_m27 / 11, by positivity, fun u hu N_rec hrec t ht => ?_⟩
  rcases hbudg u hu N_rec hrec t ht with ⟨X_m27, hX⟩
  refine ⟨X_m27, fun X hXm => ⟨2, le_rfl, ?_⟩⟩
  have hfluc := hX X hXm
  dsimp only at hfluc ⊢
  have hsup2 : towerSupMax 2 = 22 := towerSupMax_k2_and_k3.1
  have hroot : towerEigVec 2 (orbitLiveSideRoot u t) = modNineEigVec (orbitLiveSideRoot u t) :=
    towerEigVec_k2_eq_modNineEigVec _
  have hsum_eq : ∑ j ∈ Finset.range (Nat.log 2 (X / orbitLiveSideRoot u t)),
        ∑ n ∈ oddInSet (orbitLiveSideRoot u t) (2 ^ j * orbitLiveSideRoot u t),
          (oddJacSlack n + oddTopTritFluc n) =
      ∑ j ∈ Finset.range (Nat.log 2 (X / orbitLiveSideRoot u t)),
        ∑ n ∈ oddInSet (orbitLiveSideRoot u t) (2 ^ j * orbitLiveSideRoot u t),
          (towerOddJacSlack 2 n + towerOddTopTritFluc 2 n) := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n _ => ?_
    simp [towerOddJacSlack, oddJacSlack, towerEigVec, towerBaseV1, towerOddTopTritFluc,
      towerTopTritFluc_k2_eq, oddTopTritFluc]
  rw [hsup2, hroot, ← hsum_eq]
  linarith only [hfluc]

/-- **Hierarchy Inclusion III (`FixedLevel K → AdaptiveTower`):**
Every fixed level `K ≥ 2` budget embeds cleanly into `PostRecordAnyLevelMod3PowKirchhoffBudget`. -/
theorem fixed_level_k_budget_implies_adaptive_tower_budget {K : ℕ} (hK : 2 ≤ K)
    (hfix : PostRecordFixedLevelMod3PowKirchhoffBudget K) :
    PostRecordAnyLevelMod3PowKirchhoffBudget := by
  rcases hfix with ⟨c_K, hcK_pos, hbudg⟩
  refine ⟨c_K, hcK_pos, fun u hu N_rec hrec t ht => ?_⟩
  rcases hbudg u hu N_rec hrec t ht with ⟨X_K, hX⟩
  exact ⟨X_K, fun X hXK => ⟨K, hK, hX X hXK⟩⟩

/-! ## 2. Trap-Free Cesàro Closure & General `κ ≥ 1` Two-Logarithm Supercritical Cascade -/

/-- **Adaptive `mod 3^k` Budget Implies Trap-Free Cesàro (`Track 57C`):**
Dividing out `((1 / 2) * towerSupMax k)` independently of `k` yields
`PostRecordTrapFreeCesaroValleyLogDensity` with universal constant `c_tower / (2 * Real.log 2) > 0`. -/
theorem adaptive_mod3pow_budget_implies_cesaro_valley_log_density
    (htower : PostRecordAnyLevelMod3PowKirchhoffBudget) :
    PostRecordTrapFreeCesaroValleyLogDensity := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases htower with ⟨c_tw, hctw_pos, hbudg⟩
  refine ⟨c_tw / (2 * Real.log 2), by positivity, fun u hu N_rec hrec F N => ?_⟩
  dsimp only
  let T := ((Finset.Icc (N_rec + 1) N).filter (isSyrValleyEntry u hu)).filter (· ∉ F)
  let X_req : ℕ → ℕ := fun t =>
    if h : N_rec + 1 ≤ t then
      max ((hbudg u hu N_rec hrec t h).choose) (4 * (orbitLiveSideRoot u t) ^ 2 + 2 * orbitLiveSideRoot u t)
    else 0
  let X₀ := T.sup X_req + 4
  refine ⟨X₀, fun X hX => ?_⟩
  have hterm : ∀ t ∈ T,
      (c_tw / (2 * Real.log 2)) * ((1 : ℝ) / (orbitLiveSideRoot u t : ℝ)) * Real.log (X : ℝ) ≤
        logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X := by
    intro t ht
    have ht_rec : N_rec + 1 ≤ t := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).1
    have helig := post_record_sideRoot_kirchhoff_eligible hu N_rec hrec ht_rec
    dsimp only at helig
    rcases helig with ⟨hw3, hw_odd, hw_cop3, hw_np⟩
    let w := orbitLiveSideRoot u t
    have hreq_le : X_req t ≤ X := (Finset.le_sup (f := X_req) ht).trans (by omega)
    have hreq_unfold : X_req t = max ((hbudg u hu N_rec hrec t ht_rec).choose) (4 * w ^ 2 + 2 * w) := by
      simp only [X_req, ht_rec, ↓reduceDIte]; rfl
    have hX_drift : (hbudg u hu N_rec hrec t ht_rec).choose ≤ X :=
      (le_max_left _ _).trans (hreq_unfold.symm.trans_le hreq_le)
    have hX_quad : 4 * w ^ 2 + 2 * w ≤ X :=
      (le_max_right _ _).trans (hreq_unfold.symm.trans_le hreq_le)
    rcases (hbudg u hu N_rec hrec t ht_rec).choose_spec X hX_drift with ⟨k, hk2, hfluc⟩
    set J := Nat.log 2 (X / w)
    have htel := all_level_dyadic_kirchhoff_shell_telescoping hk2 hw3 hw_odd hw_cop3 hw_np J
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hpow_le : 2 ^ J * w ≤ X := by
      have h1 := Nat.pow_log_le_self 2 (Nat.div_pos (by nlinarith : w ≤ X) (by omega : 0 < w)).ne'
      calc 2 ^ J * w ≤ (X / w) * w := Nat.mul_le_mul_right w h1
        _ ≤ X := Nat.div_mul_le_self X w
    have hlog_mono : logHarmonicSum (ReachesSeed w) (2 ^ J * w) ≤ logHarmonicSum (ReachesSeed w) X := by
      unfold logHarmonicSum
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => by positivity)
      rcases Finset.mem_filter.mp hn with ⟨hnI, hnr⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnI).1, (Finset.mem_Icc.mp hnI).2.trans hpow_le⟩, hnr⟩
    have hsup_half_pos : 0 < (1 / 2 : ℝ) * towerSupMax k :=
      mul_pos (by norm_num) (towerSupMax_pos (by omega : 1 ≤ k))
    have hmul_lh : c_tw * ((J : ℝ) / (w : ℝ)) * ((1 / 2 : ℝ) * towerSupMax k) ≤
        logHarmonicSum (ReachesSeed w) X * ((1 / 2 : ℝ) * towerSupMax k) := by
      calc c_tw * ((J : ℝ) / (w : ℝ)) * ((1 / 2 : ℝ) * towerSupMax k)
          = c_tw * ((1 / 2 : ℝ) * towerSupMax k) * ((J : ℝ) / (w : ℝ)) := by ring
        _ ≤ (J : ℝ) * (towerEigVec k w / (w : ℝ)) +
              ∑ j ∈ Finset.range J, ∑ n ∈ oddInSet w (2 ^ j * w),
                (towerOddJacSlack k n + towerOddTopTritFluc k n) := hfluc
        _ ≤ ((1 / 2 : ℝ) * towerSupMax k) * logHarmonicSum (ReachesSeed w) (2 ^ J * w) := htel
        _ ≤ ((1 / 2 : ℝ) * towerSupMax k) * logHarmonicSum (ReachesSeed w) X :=
              mul_le_mul_of_nonneg_left hlog_mono hsup_half_pos.le
        _ = logHarmonicSum (ReachesSeed w) X * ((1 / 2 : ℝ) * towerSupMax k) := by ring
    have hJ_lh : c_tw * ((J : ℝ) / (w : ℝ)) ≤ logHarmonicSum (ReachesSeed w) X :=
      le_of_mul_le_mul_right hmul_lh hsup_half_pos
    have hJ_ge : (Real.log ((X : ℝ) / (w : ℝ)) - Real.log 2) / Real.log 2 ≤ (J : ℝ) := by
      have hlt_nat : X / w < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X / w)
      have hX_div : (X : ℝ) / (w : ℝ) < ((X / w : ℕ) : ℝ) + 1 := by
        have hdiv_mod := Nat.div_add_mod X w
        have hmod_lt : X % w < w := Nat.mod_lt X (by omega)
        have hR : (X : ℝ) = (w : ℝ) * ((X / w : ℕ) : ℝ) + ((X % w : ℕ) : ℝ) := by exact_mod_cast hdiv_mod.symm
        rw [div_lt_iff₀ hw_pos]
        nlinarith [show ((X % w : ℕ) : ℝ) < (w : ℝ) by exact_mod_cast hmod_lt]
      have hlt_R : (X : ℝ) / (w : ℝ) < (2 : ℝ) ^ (J + 1) := by
        have hle_nat : ((X / w + 1 : ℕ) : ℝ) ≤ ((2 ^ (J + 1) : ℕ) : ℝ) := by
          exact_mod_cast (hlt_nat : X / w + 1 ≤ 2 ^ (J + 1))
        push_cast at hle_nat; exact lt_of_lt_of_le hX_div hle_nat
      have hl := Real.log_lt_log (div_pos hX_pos hw_pos) hlt_R
      rw [Real.log_pow] at hl; push_cast at hl
      exact (div_le_iff₀ hl2).mpr (by linarith only [hl])
    have hlog_half : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log ((X : ℝ) / (w : ℝ)) - Real.log 2 := by
      have hsq : (2 * (w : ℝ)) ^ 2 ≤ (X : ℝ) := by exact_mod_cast (by nlinarith : (2 * w) ^ 2 ≤ X)
      have hl_sq := Real.log_le_log (by positivity) hsq
      rw [Real.log_pow] at hl_sq
      have hlog_2w : Real.log (2 * (w : ℝ)) ≤ (1 / 2 : ℝ) * Real.log (X : ℝ) := by push_cast at hl_sq; linarith only [hl_sq]
      rw [Real.log_mul (by norm_num) hw_pos.ne'] at hlog_2w
      rw [Real.log_div hX_pos.ne' hw_pos.ne']; linarith only [hlog_2w]
    have hhalf_J : (1 / 2 : ℝ) * Real.log (X : ℝ) / Real.log 2 ≤ (J : ℝ) :=
      (div_le_div_of_nonneg_right hlog_half hl2.le).trans hJ_ge
    have hmul_final : c_tw * ((1 / 2 : ℝ) * Real.log (X : ℝ) / Real.log 2 / (w : ℝ)) ≤
        logHarmonicSum (ReachesSeed w) X :=
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hhalf_J hw_pos.le) hctw_pos.le).trans hJ_lh
    linarith only [hmul_final, show (c_tw / (2 * Real.log 2)) * ((1 : ℝ) / (w : ℝ)) * Real.log (X : ℝ) =
      c_tw * ((1 / 2 : ℝ) * Real.log (X : ℝ) / Real.log 2 / (w : ℝ)) by ring]
  have hsum := Finset.sum_le_sum hterm
  simpa [Finset.mul_sum, Finset.sum_mul, mul_assoc] using hsum

/-- **General `κ ≥ 1` Tail-Record Supercritical Horizon Lock (`Track 57C`):**
Upgrades `syr_tail_record_wu_baker_supercritical_horizon_lock` to *any* effective two-logarithm
irrationality measure `HasTwoLogMeasure κ C_κ` (supporting both unconditional `Wu κ = 9` and
clean-room OpenAI Family 382 `κ = 1 + ε`). -/
theorem syr_tail_record_general_two_log_horizon_lock
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C)
    {κ C_κ : ℝ} (_hκ : 0 < κ) (hmeas : HasTwoLogMeasure κ C_κ) :
    ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ (∀ M : ℕ, N < M → u N + 2 ≤ u M) ∧
      0 < syrValleyHarmonicTail u hu N ∧
      ∀ k : ℕ, 1 ≤ k →
        let ΔS := ∑ j ∈ Finset.range k, syrExp u hu (N + j)
        ((ΔS : ℝ) ^ κ * (C_κ * syrValleyHarmonicTail u hu N) ≤ 1 → 2 ^ ΔS < 3 ^ k) ∧
        (3 ^ k < 2 ^ ΔS → 1 < C_κ * syrValleyHarmonicTail u hu N * (ΔS : ℝ) ^ κ) := by
  have hwu := hmeas.2.2
  have hsand := syr_excess_ratio_two_sided_valley_tail_sandwich hu hC hser
  have hboot := harmonic_convergent_remainder_bootstrap_and_peak_series hu hC hser
  have hdual := (syr_dual_remainder_infinite_product_envelope hu hC hser).1
  intro N₀
  obtain ⟨N, hNN₀, hrec⟩ := unconditional_arbitrarily_high_strict_tail_record hu N₀ 0
  have hE_pos : 0 < syrArchimedeanRemainder u hu N - 1 := by linarith only [hboot.2.1 N]
  have hV_pos : 0 < syrValleyHarmonicTail u hu N := by
    have h1 := (hsand.2.2 N).2
    have huN_pos : (0 : ℝ) < (u N : ℝ) + 1 := by positivity
    have hpos_E : 0 < (syrArchimedeanRemainder u hu N - 1) / ((u N : ℝ) + 1) := div_pos hE_pos huN_pos
    by_contra hnot
    have hle0 : syrValleyHarmonicTail u hu N ≤ 0 := not_lt.mp hnot
    have hexp1 : Real.exp (syrValleyHarmonicTail u hu N) ≤ 1 := Real.exp_le_one_iff.mpr hle0
    linarith only [h1, hpos_E, hexp1]
  refine ⟨N, hNN₀, hrec.2, hV_pos, fun k hk => ?_⟩
  intro ΔS
  have hΔS_ge_k : k ≤ ΔS := by
    calc k = ∑ _j ∈ Finset.range k, 1 := by simp
      _ ≤ ΔS := Finset.sum_le_sum fun j _ => (syrExp_spec hu (N + j)).1
  have h_inv : 3 ^ k < 2 ^ ΔS → 1 < C_κ * syrValleyHarmonicTail u hu N * (ΔS : ℝ) ^ κ := by
    intro h32
    let S : ℕ → ℕ := fun t => ∑ i ∈ Finset.range t, syrExp u hu i
    have huN_pos : (0 : ℝ) < (u N : ℝ) + 1 := by positivity
    have hBN_pos : 0 < (2 : ℝ) ^ S N * ((u N : ℝ) + 1) / (3 : ℝ) ^ N := by positivity
    have hS_split : S (N + k) = S N + ΔS := by dsimp [S, ΔS]; rw [Finset.sum_range_add]
    have hBNK_le : ((2 : ℝ) ^ S (N + k) * ((u (N + k) : ℝ) + 1) / (3 : ℝ) ^ (N + k)) ≤
        syrArchimedeanLimit u hu := (hboot.2.2.2.2.1 (N + k)).2.le
    have hBNK_eq : (2 : ℝ) ^ S (N + k) * ((u (N + k) : ℝ) + 1) / (3 : ℝ) ^ (N + k) =
        ((2 : ℝ) ^ S N * ((u N : ℝ) + 1) / (3 : ℝ) ^ N) *
          (((2 : ℝ) ^ ΔS / (3 : ℝ) ^ k) * (((u (N + k) : ℝ) + 1) / ((u N : ℝ) + 1))) := by
      rw [hS_split, pow_add (2 : ℝ), pow_add (3 : ℝ) N k]
      have h2 : (2 : ℝ) ^ S N ≠ 0 := by positivity
      have h3 : (3 : ℝ) ^ N ≠ 0 := by positivity
      have h3k : (3 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [h2, h3, h3k, huN_pos.ne']
    have hα_eq : syrArchimedeanLimit u hu =
        ((2 : ℝ) ^ S N * ((u N : ℝ) + 1) / (3 : ℝ) ^ N) *
          (1 + (syrArchimedeanRemainder u hu N - 1) / ((u N : ℝ) + 1)) := by
      have hd := hdual N
      have h3 : (3 : ℝ) ^ N ≠ 0 := by positivity
      dsimp [S] at hd ⊢
      field_simp [huN_pos.ne', h3]
      linarith only [hd]
    rw [hBNK_eq, hα_eq] at hBNK_le
    have hratio_le := le_of_mul_le_mul_left hBNK_le hBN_pos
    have hV_hi := (hsand.2.2 N).2
    have hlog_le : Real.log (((2 : ℝ) ^ ΔS / (3 : ℝ) ^ k) * (((u (N + k) : ℝ) + 1) / ((u N : ℝ) + 1))) ≤
        syrValleyHarmonicTail u hu N :=
      (Real.log_le_iff_le_exp (by positivity)).mpr (by linarith only [hratio_le, hV_hi])
    have hu_lt : u N + 1 < u (N + k) + 1 := by have := hrec.2 (N + k) (by omega); omega
    have hlog_u_pos : 0 < Real.log (((u (N + k) : ℝ) + 1) / ((u N : ℝ) + 1)) := by
      refine Real.log_pos ((one_lt_div huN_pos).mpr ?_)
      exact_mod_cast hu_lt
    have hlog_split : Real.log (((2 : ℝ) ^ ΔS / (3 : ℝ) ^ k) * (((u (N + k) : ℝ) + 1) / ((u N : ℝ) + 1))) =
        (ΔS : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 +
          Real.log (((u (N + k) : ℝ) + 1) / ((u N : ℝ) + 1)) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hgap_lt_V : (ΔS : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 < syrValleyHarmonicTail u hu N := by
      linarith only [hlog_le, hlog_split, hlog_u_pos]
    have hgap_pos : 0 < (ΔS : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
      have h32R : (3 : ℝ) ^ k < (2 : ℝ) ^ ΔS := by exact_mod_cast h32
      have hln := Real.log_lt_log (by positivity) h32R
      rw [Real.log_pow, Real.log_pow] at hln; linarith only [hln]
    have hmeas_bd := hwu ΔS k (by omega) hΔS_ge_k
    rw [abs_of_pos hgap_pos] at hmeas_bd
    have hΔpos : (0 : ℝ) < (ΔS : ℝ) := by exact_mod_cast (by omega : 0 < ΔS)
    have hCΔ_pos : 0 < C_κ * (ΔS : ℝ) ^ κ := mul_pos hmeas.2.1 (Real.rpow_pos_of_pos hΔpos κ)
    have hlt_mul := mul_lt_mul_of_pos_right hgap_lt_V hCΔ_pos
    have hle1 : 1 < syrValleyHarmonicTail u hu N * (C_κ * (ΔS : ℝ) ^ κ) := lt_of_le_of_lt hmeas_bd hlt_mul
    linarith only [hle1]
  refine ⟨fun hle => ?_, h_inv⟩
  by_contra hnot
  have hle_pow : 3 ^ k ≤ 2 ^ ΔS := Nat.le_of_not_lt hnot
  have hne_pow : 2 ^ ΔS ≠ 3 ^ k := by
    intro heq
    have h2dvd : 2 ∣ 2 ^ ΔS := dvd_pow_self 2 (by omega)
    have h3odd : ∀ t : ℕ, 3 ^ t % 2 = 1 := fun t => by
      induction t with
      | zero => simp
      | succ s ihs => rw [pow_succ, Nat.mul_mod, ihs]
    have h3odd_k := h3odd k
    omega
  have hlt := h_inv (lt_of_le_of_ne hle_pow (Ne.symm hne_pow))
  linarith only [hlt, hle]

/-! ## 3. Principal Declaration (`#391`) -/

/-- **Principal Declaration `#391` (`Track 57C`: Adaptive `mod 3^k` Kirchhoff Hierarchy &
`Tao (2019) + Wu (κ = 9) + OpenAI Family 382 (κ = 1 + ε)` Supercritical Divergence Cascade):** -/
theorem adaptive_mod3pow_tower_kirchhoff_budget_drives_tao_wu_baker_cascade :
    (PostRecordOddTopTritZeroDriftBudget → PostRecordAnyLevelMod3PowKirchhoffBudget) ∧
    (PostRecordMod27SiblingRenormalisedBudget → PostRecordAnyLevelMod3PowKirchhoffBudget) ∧
    (∀ K : ℕ, 2 ≤ K → PostRecordFixedLevelMod3PowKirchhoffBudget K →
      PostRecordAnyLevelMod3PowKirchhoffBudget) ∧
    (PostRecordAnyLevelMod3PowKirchhoffBudget → PostRecordTrapFreeCesaroValleyLogDensity) ∧
    (TaoAlmostAllArbitrarilySmall → PostRecordAnyLevelMod3PowKirchhoffBudget →
      ∀ {x₀ : ℕ}, 1 ≤ x₀ → UnboundedOrbit x₀ →
      ∃ (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u) (C C₉ : ℝ), 0 < C ∧ 0 < C₉ ∧
        HasTwoLogMeasure 9 C₉ ∧
        (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) ∧
        Tendsto (fun N : ℕ => syrArchimedeanRemainder u hu N / (u N : ℝ)) atTop (nhds 0) ∧
        Tendsto u atTop atTop ∧ Tendsto (syrValleyHarmonicTail u hu) atTop (nhds 0) ∧
        ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ (∀ M : ℕ, N < M → u N + 2 ≤ u M) ∧
          0 < syrValleyHarmonicTail u hu N ∧
          (∀ k : ℕ, 1 ≤ k →
            let ΔS := ∑ j ∈ Finset.range k, syrExp u hu (N + j)
            ((ΔS : ℝ) ^ 9 * (C₉ * syrValleyHarmonicTail u hu N) ≤ 1 → 2 ^ ΔS < 3 ^ k) ∧
            (3 ^ k < 2 ^ ΔS → 1 < C₉ * syrValleyHarmonicTail u hu N * (ΔS : ℝ) ^ 9)) ∧
          (∀ t : ℕ, N ≤ t →
            let w_t := orbitLiveSideRoot u (t + 1)
            syrStepNat w_t = u (t + 1) ∧ u N + 2 ≤ syrStepNat w_t ∧
            (∀ k : ℕ, 1 ≤ k → w_t ≠ fourPowLiveRoot k) ∧
            (∀ F : Set ℕ, (∀ x ∈ F, syrStepNat x ∈ F) → (∀ x ∈ F, x ≤ u N + 1) → w_t ∉ F)) ∧
          (∀ t₁ t₂ : ℕ, N ≤ t₁ → N ≤ t₂ → t₁ ≠ t₂ → ∀ n : ℕ,
            ¬ (ReachesSeed (orbitLiveSideRoot u (t₁ + 1)) n ∧
               ReachesSeed (orbitLiveSideRoot u (t₂ + 1)) n)) ∧
          (TwoThreeLogIrrationalityExponentTwo → ∀ ε : ℝ, 0 < ε →
            ∃ C_ε : ℝ, 0 < C_ε ∧ HasTwoLogMeasure (1 + ε) C_ε ∧
              ∀ N₀' : ℕ, ∃ N' : ℕ, N₀' ≤ N' ∧ (∀ M : ℕ, N' < M → u N' + 2 ≤ u M) ∧
                0 < syrValleyHarmonicTail u hu N' ∧
                ∀ k : ℕ, 1 ≤ k →
                  let ΔS := ∑ j ∈ Finset.range k, syrExp u hu (N' + j)
                  ((ΔS : ℝ) ^ (1 + ε) * (C_ε * syrValleyHarmonicTail u hu N') ≤ 1 → 2 ^ ΔS < 3 ^ k) ∧
                  (3 ^ k < 2 ^ ΔS → 1 < C_ε * syrValleyHarmonicTail u hu N' * (ΔS : ℝ) ^ (1 + ε)))) := by
  refine ⟨fixed_mod9_budget_implies_adaptive_tower_budget,
    fixed_mod27_budget_implies_adaptive_tower_budget,
    fun _ hK => fixed_level_k_budget_implies_adaptive_tower_budget hK,
    adaptive_mod3pow_budget_implies_cesaro_valley_log_density, ?_⟩
  intro htao htower x₀ hx0 hunb
  obtain ⟨u, hu, C, C₉, hC, hC9, hm9, hser, _, _, _, hrem, _, htop, hval, hhor⟩ :=
    tao_2019_plus_trap_free_cesaro_drives_coupled_wu_horizon_and_escape htao
      (adaptive_mod3pow_budget_implies_cesaro_valley_log_density htower) hx0 hunb
  refine ⟨u, hu, C, C₉, hC, hC9, hm9, hser, hrem, htop, hval, fun N₀ => ?_⟩
  obtain ⟨N, hN, hrec, hpos, hwu, hanti, hdisj⟩ := hhor N₀
  refine ⟨N, hN, hrec, hpos, hwu, hanti, hdisj, fun hexp ε hε => ?_⟩
  obtain ⟨C_ε, hCε_pos, hmeas_ε, _⟩ :=
    c1_constant_band_slice_extinction_and_family382_density_bridge.2.2.2 hexp ε hε
  exact ⟨C_ε, hCε_pos, hmeas_ε, syr_tail_record_general_two_log_horizon_lock hu hC hser (by linarith only [hε]) hmeas_ε⟩

end CollatzAnalytic.AdaptiveModThreePowKirchhoffTaoCascadeCore

-- APAF Bioinformatics | AdaptiveModThreePowKirchhoffTaoCascadeCore.lean | Approved | 2026-12-15
