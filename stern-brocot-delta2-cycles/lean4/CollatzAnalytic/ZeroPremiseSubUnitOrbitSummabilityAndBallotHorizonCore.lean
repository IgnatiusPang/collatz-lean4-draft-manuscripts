/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.PSeries
import CollatzAnalytic.ZeroPremiseSubUnitOrbitEntropyBootstrapBase
import CollatzAnalytic.UnconditionalSupercriticalOrbitPromotionCore
import CollatzAnalytic.Seam2BoundaryCrossingShortExcursionAndHighAltitudeSplitCore

/-!
# Zero-Premise Sub-Unit Orbit Power Summability & Linear Ballot-Cone Horizon (`Track 85A`, `#539`–`#540`)

Promotes the entropy bootstrap of `ZeroPremiseSubUnitOrbitEntropyBootstrapBase` to:
1. **Principal Declaration `#539` (`zero_premise_sub_unit_orbit_power_summability_and_supercritical_tier3c_suite`):**
   Zero-premise uniform `σ`-summability `∑ 1 / u(t)^σ ≤ C_σ < ∞` for all
   `σ > binaryEntropy (log 2 / log 3)` (including `σ = 19 / 20`), unconditional
   `(log u(t))^p / u(t)` summability, and full Campaigns 61–70 (`#440`, `#447`, `#452`, `#453`,
   `#458`, `#464`, `#491`) discharge with ZERO external axioms or ergodic premises.
2. **Principal Declaration `#540` (`unconditional_divergent_suffix_min_power_tail_ballot_horizon_and_seam2a_sub_power_discharge`):**
   Power-law suffix-min tail `syrFullHarmonicTail u N = o(u(N)^(-(1 - σ)))`, linear ballot-cone
   horizon `2 ^ ΔS_K(N) < 3 ^ K`, and unconditional `FrontierCycleWitness` / `Seam2A` lower bound
   `x_min ≥ c_2a * S ^ (20 / 19)`.
-/

namespace CollatzAnalytic.ZeroPremiseSubUnitOrbitSummabilityAndBallotHorizonCore

open scoped BigOperators Classical
open Filter Real
open CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.ConstantGapValleyABCRadicalAndF3SeparationCore
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
open CollatzAnalytic.LegendreNonConvergentSpreadBase
open CollatzAnalytic.SupercriticalConeSeriesSandwichAndParityFreeABCCore
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
open CollatzAnalytic.RieszC2ParallelogramBalanceAndSpinePotentialLimitCore
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore
open CollatzAnalytic.SupercriticalBallotConeDichotomyAndEffectiveABCCore
open CollatzAnalytic.SupercriticalConeExitTelescopingAndWuPeriodHorizonCore
open CollatzAnalytic.SpineSideBranchRayConservationAndParallelogramTelescopingCore
open CollatzAnalytic.ForwardSpineTowerAmplificationAndDiagonalFloorCore
open CollatzAnalytic.SupercriticalLinearRankGrowthAndTandemClimbABCCore
open CollatzAnalytic.SupercriticalDampingPersistenceAndSuperlinearRankCore
open CollatzAnalytic.AdelicProductFormulaAndMultiEpisodeHeightRigidityCore
open CollatzAnalytic.AdelicIdeleNormProductFormulaAndSupercriticalTamePrimeHeightCore
open CollatzAnalytic.UnconditionalSupercriticalOrbitPromotionCore
open CollatzAnalytic.Tier3AFrontierProblem
open CollatzAnalytic.Seam2BoundaryCrossingShortExcursionAndHighAltitudeSplitCore
open CollatzAnalytic.ZeroPremiseSubUnitOrbitEntropyBootstrapBase

/-! ## 1. Sub-Unit Power Summability & Zero-Premise Tier 3C Promotion (`#539`) -/

private lemma rpow_sub_norm_eq (C₀ β σ : ℝ) (K : ℕ) :
    C₀ * (2 : ℝ) ^ (β * ((K + 1 : ℕ) : ℝ)) / ((2 : ℝ) ^ K) ^ σ =
      C₀ * (2 : ℝ) ^ β * ((2 : ℝ) ^ (β - σ)) ^ K := by
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  rw [← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_mul h2_pos.le,
    ← Real.rpow_natCast ((2 : ℝ) ^ (β - σ)) K, ← Real.rpow_mul h2_pos.le,
    div_eq_mul_inv, mul_assoc C₀, ← Real.rpow_neg h2_pos.le,
    ← Real.rpow_add h2_pos]
  have hid : β * ((K + 1 : ℕ) : ℝ) + -((K : ℝ) * σ) = β + (β - σ) * (K : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]; ring
  rw [hid, Real.rpow_add h2_pos]
  ring

/-- **Uniform Finite-Set Power Sum Bound for Forward-Invariant `shortcutStep`-Injective Sets:**
For every `σ > binaryEntropy (Real.log 2 / Real.log 3)`, there exists `C_σ > 0` independent of `A`
and `S` such that every finite subset `S ⊆ A` obeys `∑ x ∈ S, 1 / x ^ σ ≤ C_σ`. -/
theorem forward_invariant_inj_finset_rpow_sum_le {σ : ℝ}
    (hσ : binaryEntropy (Real.log 2 / Real.log 3) < σ) :
    ∃ C_σ : ℝ, 0 < C_σ ∧
      ∀ (A : Set ℕ), (∀ x ∈ A, 1 ≤ x) → (∀ x ∈ A, shortcutStep x ∈ A) → Set.InjOn shortcutStep A →
        ∀ (S : Finset ℕ), (∀ x ∈ S, x ∈ A) →
          ∑ x ∈ S, (1 : ℝ) / (x : ℝ) ^ σ ≤ C_σ := by
  let β : ℝ := (binaryEntropy (Real.log 2 / Real.log 3) + σ) / 2
  have hH_lt_β : binaryEntropy (Real.log 2 / Real.log 3) < β := by dsimp [β]; linarith
  have hβ_lt_σ : β < σ := by dsimp [β]; linarith
  obtain ⟨C₀, hC0_pos, hpref⟩ := forward_invariant_inj_prefix_card_bound hH_lt_β
  let q : ℝ := (2 : ℝ) ^ (β - σ)
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let C_σ : ℝ := C₀ * (2 : ℝ) ^ β / (1 - q)
  have hCσ_pos : 0 < C_σ := div_pos (mul_pos hC0_pos (by positivity)) (by linarith)
  have hσ_pos : 0 < σ := by
    have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hl3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    have hp := binaryEntropy_pos_of_mem (div_pos hl2 hl3)
      ((div_lt_one hl3).mpr (Real.log_lt_log (by norm_num) (by norm_num)))
    linarith
  refine ⟨C_σ, hCσ_pos, fun A hA1 hinv hinj S hSA => ?_⟩
  let maxVal := S.sup id
  let Kmax := Nat.log 2 maxVal + 1
  let S_sh : ℕ → Finset ℕ := fun K => S.filter (fun x => 2 ^ K ≤ x ∧ x < 2 ^ (K + 1))
  have hcov : S = (Finset.range Kmax).biUnion S_sh := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, S_sh]
    refine ⟨fun hx => ?_, fun ⟨_, _, hx, _⟩ => hx⟩
    have hx_pos : 0 < x := hA1 x (hSA x hx)
    exact ⟨Nat.log 2 x,
      Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) (Finset.le_sup (f := id) hx)),
      hx, Nat.pow_log_le_self 2 hx_pos.ne', Nat.lt_pow_succ_log_self (by decide : 1 < 2) _⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range Kmax : Set ℕ) S_sh := by
    intro K₁ _ K₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2; have h2 := (Finset.mem_filter.mp hx2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : K₁ + 1 ≤ K₂); omega
    · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : K₂ + 1 ≤ K₁); omega
  have hsh_le : ∀ K : ℕ, ∑ x ∈ S_sh K, (1 : ℝ) / (x : ℝ) ^ σ ≤ C₀ * (2 : ℝ) ^ β * q ^ K := fun K => by
    have hsub : S_sh K ⊆ (Finset.range (2 ^ (K + 1))).filter (· ∈ A) := fun x hx => by
      have hm := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm.2.2, hSA x hm.1⟩
    have hcard_R : ((S_sh K).card : ℝ) ≤ C₀ * (2 : ℝ) ^ (β * ((K + 1 : ℕ) : ℝ)) :=
      (by exact_mod_cast Finset.card_le_card hsub : ((S_sh K).card : ℝ) ≤ _).trans
        (hpref A hinv hinj (K + 1))
    have hterm : ∑ x ∈ S_sh K, (1 : ℝ) / (x : ℝ) ^ σ ≤ ((S_sh K).card : ℝ) / ((2 : ℝ) ^ K) ^ σ := by
      calc _ ≤ ∑ _x ∈ S_sh K, (1 : ℝ) / ((2 : ℝ) ^ K) ^ σ := Finset.sum_le_sum fun x hx => by
              have h2K : (2 : ℝ) ^ K ≤ (x : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hx).2.1
              exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _)
                (Real.rpow_le_rpow (by positivity) h2K hσ_pos.le)
        _ = ((S_sh K).card : ℝ) / ((2 : ℝ) ^ K) ^ σ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have h2K_pos : (0 : ℝ) < ((2 : ℝ) ^ K) ^ σ := by positivity
    exact hterm.trans ((div_le_div_of_nonneg_right hcard_R h2K_pos.le).trans_eq (rpow_sub_norm_eq C₀ β σ K))
  have hgeom : ∑ K ∈ Finset.range Kmax, q ^ K ≤ (1 - q)⁻¹ := by
    rw [geom_sum_eq hq_lt1.ne,
      show (q ^ Kmax - 1) / (q - 1) = (1 - q ^ Kmax) / (1 - q) by
        field_simp [sub_ne_zero.mpr hq_lt1.ne, sub_ne_zero.mpr hq_lt1.ne']; ring,
      sub_div, inv_eq_one_div]
    have hsub_nn : 0 ≤ q ^ Kmax / (1 - q) := div_nonneg (pow_nonneg hq_nn _) (by linarith)
    linarith
  calc ∑ x ∈ S, (1 : ℝ) / (x : ℝ) ^ σ
      = ∑ K ∈ Finset.range Kmax, ∑ x ∈ S_sh K, (1 : ℝ) / (x : ℝ) ^ σ := by
          conv_lhs => rw [hcov]
          exact Finset.sum_biUnion hdisj
    _ ≤ ∑ K ∈ Finset.range Kmax, C₀ * (2 : ℝ) ^ β * q ^ K := Finset.sum_le_sum fun K _ => hsh_le K
    _ = C₀ * (2 : ℝ) ^ β * ∑ K ∈ Finset.range Kmax, q ^ K := by rw [← Finset.mul_sum]
    _ ≤ C₀ * (2 : ℝ) ^ β * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = C_σ := by dsimp [C_σ]; rw [div_eq_mul_inv]

/-- **Uniform Dyadic-Shell Power Summability for Forward-Invariant `shortcutStep`-Injective Sequences:** -/
theorem forward_invariant_inj_rpow_summable {σ : ℝ}
    (hσ : binaryEntropy (Real.log 2 / Real.log 3) < σ) :
    ∃ C_σ : ℝ, 0 < C_σ ∧
      ∀ (A : Set ℕ), (∀ x ∈ A, 1 ≤ x) → (∀ x ∈ A, shortcutStep x ∈ A) → Set.InjOn shortcutStep A →
        ∀ (y : ℕ → ℕ), (∀ n, y n ∈ A) → Function.Injective y →
          Summable (fun n : ℕ => (1 : ℝ) / (y n : ℝ) ^ σ) ∧
          ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 : ℝ) / (y n : ℝ) ^ σ ≤ C_σ := by
  obtain ⟨C_σ, hCσ_pos, hfin⟩ := forward_invariant_inj_finset_rpow_sum_le hσ
  refine ⟨C_σ, hCσ_pos, fun A hA1 hinv hinj y hyA hy_inj => ?_⟩
  have hrange_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 : ℝ) / (y n : ℝ) ^ σ ≤ C_σ := fun N => by
    have heq : ∑ n ∈ Finset.range N, (1 : ℝ) / (y n : ℝ) ^ σ =
        ∑ x ∈ (Finset.range N).image y, (1 : ℝ) / (x : ℝ) ^ σ :=
      (Finset.sum_image (f := fun x : ℕ => (1 : ℝ) / (x : ℝ) ^ σ) fun a _ b _ heq => hy_inj heq).symm
    rw [heq]
    exact hfin A hA1 hinv hinj _ fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
      exact hyA n
  exact ⟨summable_of_sum_range_le (fun _ => by positivity) hrange_le, hrange_le⟩

/-- Unconditional sub-unit power summability for every nonperiodic shortcut Collatz orbit. -/
theorem nonperiodic_shortcut_orbit_rpow_summable {σ : ℝ}
    (hσ : binaryEntropy (Real.log 2 / Real.log 3) < σ) :
    ∃ C_σ : ℝ, 0 < C_σ ∧
      ∀ {x₀ : ℕ}, 1 ≤ x₀ → Function.Injective (fun n : ℕ => iterShortcut n x₀) →
        Summable (fun n : ℕ => (1 : ℝ) / (iterShortcut n x₀ : ℝ) ^ σ) ∧
        ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 : ℝ) / (iterShortcut n x₀ : ℝ) ^ σ ≤ C_σ := by
  obtain ⟨C_σ, hCσ_pos, hseq⟩ := forward_invariant_inj_rpow_summable hσ
  refine ⟨C_σ, hCσ_pos, fun {x₀} hx hinj => ?_⟩
  let A : Set ℕ := Set.range (fun n : ℕ => iterShortcut n x₀)
  refine hseq A ?_ ?_ ?_ (fun n => iterShortcut n x₀) (fun n => ⟨n, rfl⟩) hinj
  · rintro _ ⟨n, rfl⟩; exact iterShortcut_pos hx n
  · rintro _ ⟨n, rfl⟩; exact ⟨n + 1, iterShortcut_succ_right n x₀⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ heq
    have heq' : iterShortcut (a + 1) x₀ = iterShortcut (b + 1) x₀ := by
      rw [iterShortcut_succ_right, iterShortcut_succ_right, heq]
    have hab : a = b := by have := hinj heq'; omega
    subst hab; rfl

/-- Unconditional uniform sub-unit power summability for every `IsNonperiodicSyracuseOrbit`. -/
theorem nonperiodic_syracuse_orbit_rpow_summable {σ : ℝ}
    (hσ : binaryEntropy (Real.log 2 / Real.log 3) < σ) :
    ∃ C_σ : ℝ, 0 < C_σ ∧
      ∀ {u : ℕ → ℕ}, IsNonperiodicSyracuseOrbit u →
        Summable (fun t : ℕ => (1 : ℝ) / (u t : ℝ) ^ σ) ∧
        ∀ M : ℕ, ∑ t ∈ Finset.range M, (1 : ℝ) / (u t : ℝ) ^ σ ≤ C_σ := by
  obtain ⟨C_σ, hCσ_pos, hsc⟩ := nonperiodic_shortcut_orbit_rpow_summable hσ
  refine ⟨C_σ, hCσ_pos, fun {u} hu => ?_⟩
  obtain ⟨idx, hstrict, hemb, hinj_sc⟩ := usop_syracuse_embeds_strictMono hu
  obtain ⟨hsumm_sc, hbd_sc⟩ := hsc (hu.1 0).1 hinj_sc
  have hsumm_u : Summable (fun t : ℕ => (1 : ℝ) / (u t : ℝ) ^ σ) :=
    (hsumm_sc.comp_injective hstrict.injective).congr fun t => by simp [Function.comp_apply, hemb t]
  have hbd_u : ∀ M : ℕ, ∑ t ∈ Finset.range M, (1 : ℝ) / (u t : ℝ) ^ σ ≤ C_σ := fun M => by
    let N := (Finset.range M).sup idx + 1
    have hsub : (Finset.range M).image idx ⊆ Finset.range N := fun n hn => by
      rcases Finset.mem_image.mp hn with ⟨t, ht, rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := idx) ht))
    calc ∑ t ∈ Finset.range M, (1 : ℝ) / (u t : ℝ) ^ σ
        = ∑ t ∈ Finset.range M, (1 : ℝ) / (iterShortcut (idx t) (u 0) : ℝ) ^ σ :=
            Finset.sum_congr rfl fun t _ => by rw [hemb t]
      _ = ∑ n ∈ (Finset.range M).image idx, (1 : ℝ) / (iterShortcut n (u 0) : ℝ) ^ σ :=
            (Finset.sum_image (f := fun n : ℕ => (1 : ℝ) / (iterShortcut n (u 0) : ℝ) ^ σ)
              fun a _ b _ heq => hstrict.injective heq).symm
      _ ≤ ∑ n ∈ Finset.range N, (1 : ℝ) / (iterShortcut n (u 0) : ℝ) ^ σ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ C_σ := hbd_sc N
  exact ⟨hsumm_u, hbd_u⟩

private lemma rpow_one_div_nineteen_twentieths_log_le (p : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ p / x ≤ (20 * ((p + 1 : ℕ) : ℝ)) ^ p / x ^ (19 / 20 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  cases p with
  | zero =>
      simp only [pow_zero, one_div]
      exact inv_anti₀ (by positivity) (by
        calc x ^ (19 / 20 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
          _ = x := Real.rpow_one x)
  | succ q =>
      let m : ℕ := q + 1
      let a : ℝ := 1 / (20 * (m : ℝ))
      have ha_pos : 0 < a := by positivity
      have hx_eq : x ^ (1 / 20 : ℝ) = (x ^ a) ^ m := by
        rw [← Real.rpow_natCast (x ^ a) m, ← Real.rpow_mul hx_pos.le]
        dsimp [a, m]; congr 1; field_simp
      have hlog_le : Real.log x ≤ 20 * (m : ℝ) * x ^ a := by
        have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos a)
        rw [Real.log_rpow hx_pos] at hl
        have hma : a * Real.log x ≤ x ^ a := by linarith
        have := mul_le_mul_of_nonneg_left hma (show 0 ≤ 20 * (m : ℝ) by positivity)
        dsimp [a] at this
        have hm_ne : (m : ℝ) ≠ 0 := by positivity
        have hrew : 20 * (m : ℝ) * (1 / (20 * (m : ℝ)) * Real.log x) = Real.log x := by
          field_simp [hm_ne]
        linarith
      have hpow_le : (Real.log x) ^ m ≤ (20 * (m : ℝ)) ^ m * x ^ (1 / 20 : ℝ) := by
        have h1 := pow_le_pow_left₀ (Real.log_nonneg hx) hlog_le m
        rwa [mul_pow, ← hx_eq] at h1
      have hdiv : (Real.log x) ^ m / x ≤ ((20 * (m : ℝ)) ^ m * x ^ (1 / 20 : ℝ)) / x :=
        div_le_div_of_nonneg_right hpow_le hx_pos.le
      have hsplit : ((20 * (m : ℝ)) ^ m * x ^ (1 / 20 : ℝ)) / x =
          (20 * (m : ℝ)) ^ m / x ^ (19 / 20 : ℝ) := by
        have hx1 : x = x ^ (1 / 20 : ℝ) * x ^ (19 / 20 : ℝ) := by
          rw [← Real.rpow_add hx_pos]; norm_num
        rw [div_eq_div_iff hx_pos.ne' (Real.rpow_pos_of_pos hx_pos (19 / 20 : ℝ)).ne']
        calc (20 * (m : ℝ)) ^ m * x ^ (1 / 20 : ℝ) * x ^ (19 / 20 : ℝ)
            = (20 * (m : ℝ)) ^ m * (x ^ (1 / 20 : ℝ) * x ^ (19 / 20 : ℝ)) := by ring
          _ = (20 * (m : ℝ)) ^ m * x := by rw [← hx1]
      have hmono : (20 * (m : ℝ)) ^ m / x ^ (19 / 20 : ℝ) ≤
          (20 * ((q + 1 + 1 : ℕ) : ℝ)) ^ m / x ^ (19 / 20 : ℝ) := by
        gcongr
        exact_mod_cast Nat.le_succ m
      exact (hdiv.trans_eq hsplit).trans hmono

/-- **Principal Declaration `#539` (`Track 85A`: Zero-Premise Sub-Unit Power Summability & Supercritical Suite):**
Completely eliminates `ExactErgodicQuasiPolylogShellDecay` inside `stern-brocot-delta2-cycles`:
for EVERY `IsNonperiodicSyracuseOrbit u`, establishes uniform `σ`-summability
`∑ 1 / u(t)^σ ≤ C_σ` for all `σ > binaryEntropy (log 2 / log 3)` (including `σ = 19 / 20 < 1`,
breaking `5x + 1`), `(log u(t))^p / u(t)` summability for all `p : ℕ`, and the full Campaigns
61–70 supercritical theorem suite (`#440`, `#447`, `#452`, `#453`, `#458`, `#464`, `#491`). -/
theorem zero_premise_sub_unit_orbit_power_summability_and_supercritical_tier3c_suite :
    (∀ σ : ℝ, binaryEntropy (Real.log 2 / Real.log 3) < σ →
      ∃ C_σ : ℝ, 0 < C_σ ∧ ∀ {u : ℕ → ℕ}, IsNonperiodicSyracuseOrbit u →
        Summable (fun t : ℕ => (1 : ℝ) / (u t : ℝ) ^ σ) ∧
        ∀ M : ℕ, ∑ t ∈ Finset.range M, (1 : ℝ) / (u t : ℝ) ^ σ ≤ C_σ) ∧
    ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u),
      Summable (fun t : ℕ => (1 : ℝ) / (u t : ℝ)) ∧
      (∀ p : ℕ, Summable (fun t : ℕ => (Real.log (u t : ℝ)) ^ p / (u t : ℝ))) ∧
      ∃ C : ℝ, 0 < C ∧ (∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C) ∧
        ((∀ K : ℕ, (2 : ℝ) ^ (∑ i ∈ Finset.range K, syrExp u hu i) * (u K : ℝ) <
            (3 : ℝ) ^ K * syrArchimedeanLimit u hu) ∧
          (∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
            ((∑ i ∈ Finset.range K, syrExp u hu i : ℕ) : ℝ) / (K : ℝ) <
              Real.log 3 / Real.log 2 + ε)) ∧
        (∀ {N : ℕ}, 5 ≤ u N → (∀ M : ℕ, N < M → u N + 2 ≤ u M) →
          (∀ K : ℕ, 1 ≤ K → 2 ^ (∑ j ∈ Finset.range K, syrExp u hu (N + j)) < 3 ^ K) ∨
          (Real.log (1 + 2 / ((u N : ℝ) + 1)) < syrValleyHarmonicTail u hu N ∧
            (1 : ℝ) / (u N : ℝ) < syrValleyHarmonicTail u hu N)) ∧
        (∀ N : ℕ,
          Summable (fun k : ℕ => (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1)) ∧
          ((3 / 4 : ℝ) * ((u N : ℝ) + 1) * syrFullHarmonicTail u N ≤
            ∑' k : ℕ, (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1)) ∧
          (∑' k : ℕ, (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1) ≤
            Real.exp (syrValleyHarmonicTail u hu N) * ((u N : ℝ) + 1) * syrFullHarmonicTail u N) ∧
          (∀ S : Finset ℕ, (∀ k ∈ S, 3 ^ (k + 1) ≤ 2 ^ syrDeltaS hu N (k + 1)) →
            (S.card : ℝ) ≤
              Real.exp (syrValleyHarmonicTail u hu N) * ((u N : ℝ) + 1) * syrFullHarmonicTail u N)) ∧
        ((∀ (N K : ℕ), padicValNat 2 (u N + 1) ≤ K →
            let ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
            0 < Real.log (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) -
                ((K : ℝ) * Real.log 3 - (ΔS : ℝ) * Real.log 2) ∧
            Real.log (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) -
                ((K : ℝ) * Real.log 3 - (ΔS : ℝ) * Real.log 2) < syrValleyHarmonicTail u hu N) ∧
          (∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
            |Real.log ((u K : ℝ) + 1) / (K : ℝ) +
                ((∑ i ∈ Finset.range K, syrExp u hu i : ℕ) : ℝ) * Real.log 2 / (K : ℝ) - Real.log 3| < ε)) ∧
        (∀ {N : ℕ}, 1 ≤ N → ∀ K : ℕ,
          ((2 : ℝ) ^ syrDeltaS hu N K * ((u (N + K) : ℝ) + 1) ≤
            Real.exp (syrValleyHarmonicTail u hu N) * (3 : ℝ) ^ K * ((u N : ℝ) + 1)) ∧
          (7 / (((u N : ℝ) + 1) * Real.exp (syrValleyHarmonicTail u hu N)) ≤
            towerEigVec (K + 1) (u (N + K)) / (u (N + K) : ℝ)) ∧
          (∀ D : ℕ, K + 1 ≤ D →
            7 / ((D : ℝ) * ((u N : ℝ) + 1) * Real.exp (syrValleyHarmonicTail u hu N)) ≤
              spineFullCesaroPot (u (N + K)) D)) ∧
        (((∀ N : ℕ, 0 < syrFullHarmonicTail u N) ∧ Tendsto (syrFullHarmonicTail u) atTop (nhds 0)) ∧
          (∀ (N : ℕ) (B : ℝ), 0 < B → ∀ S : Finset ℕ,
            (∀ k ∈ S, (u (N + k + 1) : ℝ) ≤ B) → (S.card : ℝ) ≤ B * syrFullHarmonicTail u N) ∧
          (∀ (N : ℕ) (S : Finset ℕ), S.Nonempty →
            ∃ k ∈ S, (S.card : ℝ) / syrFullHarmonicTail u N ≤ (u (N + k + 1) : ℝ)) ∧
          (∀ M_slope : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ S : Finset ℕ, S.Nonempty →
            ∃ k ∈ S, M_slope * (S.card : ℝ) ≤ (u (N + k + 1) : ℝ)) ∧
          (∀ (N : ℕ) (η : ℝ), 0 < η → ∀ S : Finset ℕ,
            (∀ k ∈ S, η ≤ (2 : ℝ) ^ syrDeltaS hu N (k + 1) / (3 : ℝ) ^ (k + 1)) →
            (S.card : ℝ) ≤
              (1 / η) * Real.exp (syrValleyHarmonicTail u hu N) * ((u N : ℝ) + 1) * syrFullHarmonicTail u N)) ∧
        (∀ {N₁ : ℕ}, 1 ≤ N₁ → ∀ {η : ℝ}, 0 < η →
          (∀ H₀ : ℕ, 2 ≤ H₀ → ∃ H : ℕ, H₀ ≤ H ∧ η ≤ spineFullRieszC2Pot (u N₁) H) →
          (∀ N₂ : ℕ, N₁ ≤ N₂ → ∀ H₀ : ℕ, 2 ≤ H₀ → ∃ H : ℕ, H₀ ≤ H ∧
            ((1 / 2) * Real.exp (-(2 / 3 * C)) * η) / 2 < spineFullRieszC2Pot (u N₂) H) ∧
          (∃ δ_star : ℝ, 0 < δ_star ∧ ∀ N₂ : ℕ, N₁ ≤ N₂ → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
            δ_star * (X : ℝ) < (seedReachCount (ReachesSeed (u N₂)) X : ℝ)) ∧
          ¬ AlmostAllBoundedOrbits) ∧
        (∀ {N : ℕ}, 1 ≤ N → ∀ K : ℕ,
          (2 : ℝ) ^ (∑ j ∈ Finset.range K, syrExp u hu (N + j)) * (u (N + K) : ℝ) ≤
            Real.exp ((1 / 3 : ℝ) * C) * (3 : ℝ) ^ K * (u N : ℝ)) ∧
        ((∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, tameIdeleNorm (u t) ≤ C) ∧
          (∀ {N : ℕ}, 1 ≤ N → ∀ K : ℕ,
            -Real.log (tameIdeleNorm (u (N + K))) ≤
              (1 / 3 : ℝ) * C + (K : ℝ) * Real.log 3 -
                (∑ j ∈ Finset.range K, syrExp u hu (N + j) : ℕ) * Real.log 2 +
                Real.log (u N : ℝ))) := by
  refine ⟨fun σ hσ => nonperiodic_syracuse_orbit_rpow_summable hσ, fun {u} hu => ?_⟩
  obtain ⟨C, hC_pos, h19⟩ := nonperiodic_syracuse_orbit_rpow_summable binaryEntropy_log3_two_lt_nineteen_twentieths
  obtain ⟨hsumm19, hbd19⟩ := h19 hu
  have hlogp : ∀ p : ℕ, Summable (fun t : ℕ => (Real.log (u t : ℝ)) ^ p / (u t : ℝ)) := fun p => by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun t => ?_)
      (hsumm19.mul_left ((20 * ((p + 1 : ℕ) : ℝ)) ^ p))
    have hu1 : (1 : ℝ) ≤ (u t : ℝ) := by exact_mod_cast (hu.1 t).1
    calc (Real.log (u t : ℝ)) ^ p / (u t : ℝ)
        ≤ (20 * ((p + 1 : ℕ) : ℝ)) ^ p / (u t : ℝ) ^ (19 / 20 : ℝ) :=
            rpow_one_div_nineteen_twentieths_log_le p hu1
      _ = (20 * ((p + 1 : ℕ) : ℝ)) ^ p * ((1 : ℝ) / (u t : ℝ) ^ (19 / 20 : ℝ)) := by ring
  have hsumm1 : Summable (fun t : ℕ => (1 : ℝ) / (u t : ℝ)) := by
    simpa using hlogp 0
  have hC_bd : ∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C := fun M => by
    calc ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ)
        ≤ ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ^ (19 / 20 : ℝ) := Finset.sum_le_sum fun t _ => by
            have hu1 : (1 : ℝ) ≤ (u t : ℝ) := by exact_mod_cast (hu.1 t).1
            simpa using rpow_one_div_nineteen_twentieths_log_le 0 hu1
      _ ≤ ∑ t ∈ Finset.range (M + 1), (1 : ℝ) / (u t : ℝ) ^ (19 / 20 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun t ht =>
              Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp ht).2))
              fun _ _ _ => by positivity
      _ ≤ C := hbd19 (M + 1)
  refine ⟨hsumm1, hlogp, C, hC_pos, hC_bd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact supercritical_asymptotic_halving_starvation hu hC_pos hC_bd
  · intro N hN5 hrec
    exact supercritical_post_record_forever_cone_or_linear_tail_dichotomy hu hC_pos hC_bd hN5 hrec
  · intro N
    exact supercritical_cone_series_sandwich_exit_summability_and_parity_free_abc.1 hu hC_pos hC_bd N
  · exact supercritical_two_sided_log_growth_starvation_law hu hC_pos hC_bd
  · intro N hN K
    exact supercritical_diagonal_spine_tower_density_floor hu hC_pos hC_bd hN K
  · exact supercritical_sublevel_occupation_and_linear_rank_growth hu hC_pos hC_bd
  · intro N₁ hN₁ η hη hpos
    exact supercritical_single_node_riesz_propagates_to_global_nat_density hu hC_pos hC_bd hN₁ hη hpos
  · intro N hN K
    exact adelic_rational_product_formula_and_multivalley_height_rigidity.2.2.1 hu hC_pos hC_bd hN K
  · exact supercritical_tame_idele_norm_height_law hu hC_pos hC_bd

/-! ## 4. Power-Law Suffix-Min Tail, Linear Ballot-Cone Horizon, & `Seam2A` Sub-$S^{1/\sigma}$ (`#540`) -/

private lemma syrValleyHarmonicTail_le_full {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    (hsumm : Summable (fun t : ℕ => (1 : ℝ) / (u t : ℝ))) (N : ℕ) :
    syrValleyHarmonicTail u hu N ≤ syrFullHarmonicTail u N := by
  have hsh : Summable (fun k : ℕ => (1 : ℝ) / (u (N + k + 1) : ℝ)) := by
    have hidx : ∀ k : ℕ, N + k + 1 = k + (N + 1) := fun k => by omega
    simp_rw [hidx]
    exact (summable_nat_add_iff (N + 1)).mpr hsumm
  have hv : Summable (fun k : ℕ => if 2 ≤ syrExp u hu (N + k) then (1 : ℝ) / (u (N + k + 1) : ℝ) else 0) :=
    Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun k => by split_ifs; exact le_rfl; positivity) hsh
  exact hv.tsum_le_tsum (fun k => by split_ifs; exact le_rfl; positivity) hsh

/-- **Power-Law Suffix-Min Tail & Linear Ballot-Cone Horizon (`0` Premises):**
At every suffix minimum `N` (`∀ t, N ≤ t → u N ≤ u t`), for any `σ ∈ (binaryEntropy (log 2 / log 3), 1)`:
1. `syrFullHarmonicTail u N ≤ (∑' t, 1 / u(N + t + 1)^σ) * u(N)^(-(1 - σ)) ≤ C_σ * u(N)^(-(1 - σ))`,
   with the prefactor tending to `0` as `N → ∞` (`o(u(N)^(-(1 - σ)))`).
2. Every `1 ≤ K` obeying `2 * syrValleyHarmonicTail u hu N * 3^K < 1` and `syrValleyHarmonicTail u hu N ≤ 1/2`
   (covering the linear horizon `3^K ≤ (1 / (3 * C_σ)) * u(N)^(1 - σ)` at large suffix minima)
   satisfies the strict ballot cone `2 ^ syrDeltaS hu N K < 3 ^ K`. -/
theorem unconditional_divergent_suffix_min_power_tail_and_linear_ballot_horizon
    {σ : ℝ} (hσ_lo : binaryEntropy (Real.log 2 / Real.log 3) < σ) (hσ_hi : σ < 1) :
    ∃ C_σ : ℝ, 0 < C_σ ∧ ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u),
      (Tendsto (fun N : ℕ => ∑' t : ℕ, (1 : ℝ) / (u (N + t + 1) : ℝ) ^ σ) atTop (nhds 0)) ∧
      ∀ N : ℕ, (∀ t : ℕ, N ≤ t → u N ≤ u t) →
        syrFullHarmonicTail u N ≤
          (∑' t : ℕ, (1 : ℝ) / (u (N + t + 1) : ℝ) ^ σ) * (u N : ℝ) ^ (-(1 - σ)) ∧
        syrFullHarmonicTail u N ≤ C_σ * (u N : ℝ) ^ (-(1 - σ)) ∧
        (1 ≤ N → syrFullHarmonicTail u N ≤ 1 / 2 →
          ∀ K : ℕ, 1 ≤ K → (3 : ℝ) ^ K ≤ (1 / (3 * C_σ)) * (u N : ℝ) ^ (1 - σ) →
            2 ^ syrDeltaS hu N K < 3 ^ K) := by
  obtain ⟨C_σ, hCσ_pos, hσ_suite⟩ := nonperiodic_syracuse_orbit_rpow_summable hσ_lo
  refine ⟨C_σ, hCσ_pos, fun {u} hu => ?_⟩
  obtain ⟨hsumm_σ, hbd_σ⟩ := hσ_suite hu
  obtain ⟨hsumm1, _, C1, hC1_pos, hC1_bd, _⟩ :=
    zero_premise_sub_unit_orbit_power_summability_and_supercritical_tier3c_suite.2 hu
  have hsand_all : ∀ {N : ℕ}, 1 ≤ N → ∀ K : ℕ,
      (2 : ℝ) ^ syrDeltaS hu N K * ((u (N + K) : ℝ) + 1) ≤
        Real.exp (syrValleyHarmonicTail u hu N) * (3 : ℝ) ^ K * ((u N : ℝ) + 1) :=
    fun hN K => (supercritical_diagonal_spine_tower_density_floor hu hC1_pos hC1_bd hN K).1
  have htend : Tendsto (fun N : ℕ => ∑' t : ℕ, (1 : ℝ) / (u (N + t + 1) : ℝ) ^ σ) atTop (nhds 0) := by
    have hidx : ∀ N t : ℕ, N + t + 1 = t + (N + 1) := fun N t => by omega
    have heq_sub : ∀ N : ℕ, ∑' t : ℕ, (1 : ℝ) / (u (N + t + 1) : ℝ) ^ σ =
        (∑' t : ℕ, (1 : ℝ) / (u t : ℝ) ^ σ) -
          ∑ t ∈ Finset.range (N + 1), (1 : ℝ) / (u t : ℝ) ^ σ := fun N => by
      have hsp := (hsumm_σ.sum_add_tsum_nat_add (N + 1)).symm
      have htr : ∑' t : ℕ, (1 : ℝ) / (u (N + t + 1) : ℝ) ^ σ =
          ∑' t : ℕ, (1 : ℝ) / (u (t + (N + 1)) : ℝ) ^ σ :=
        tsum_congr fun t => by rw [hidx]
      linarith
    simp_rw [heq_sub]
    have htot := hsumm_σ.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    simpa [sub_self] using (tendsto_const_nhds (x := ∑' t : ℕ, (1 : ℝ) / (u t : ℝ) ^ σ)).sub htot
  refine ⟨htend, fun N hmin => ?_⟩
  have huN_pos : (0 : ℝ) < (u N : ℝ) := by exact_mod_cast (hu.1 N).1
  have h1σ_pos : 0 < 1 - σ := sub_pos.mpr hσ_hi
  have htsum_tail : Summable (fun t : ℕ => (1 : ℝ) / (u (N + t + 1) : ℝ) ^ σ) := by
    have hidx : ∀ t : ℕ, N + t + 1 = t + (N + 1) := fun t => by omega
    simp_rw [hidx]
    exact (summable_nat_add_iff (N + 1)).mpr hsumm_σ
  have htsum_tail_le_C : ∑' t : ℕ, (1 : ℝ) / (u (N + t + 1) : ℝ) ^ σ ≤ C_σ := by
    refine htsum_tail.tsum_le_of_sum_range_le fun K => ?_
    have hsub : (Finset.range K).image (fun t => N + t + 1) ⊆ Finset.range (N + K + 1) := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega)
    calc ∑ t ∈ Finset.range K, (1 : ℝ) / (u (N + t + 1) : ℝ) ^ σ
        = ∑ m ∈ (Finset.range K).image (fun t => N + t + 1), (1 : ℝ) / (u m : ℝ) ^ σ :=
            (Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / (u m : ℝ) ^ σ)
              fun a _ b _ heq => by omega).symm
      _ ≤ ∑ m ∈ Finset.range (N + K + 1), (1 : ℝ) / (u m : ℝ) ^ σ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ C_σ := hbd_σ (N + K + 1)
  have hterm_le : ∀ t : ℕ, (1 : ℝ) / (u (N + t + 1) : ℝ) ≤
      ((1 : ℝ) / (u (N + t + 1) : ℝ) ^ σ) * (u N : ℝ) ^ (-(1 - σ)) := fun t => by
    have hut_ge : (u N : ℝ) ≤ (u (N + t + 1) : ℝ) := by exact_mod_cast hmin (N + t + 1) (by omega)
    have hut_pos : (0 : ℝ) < (u (N + t + 1) : ℝ) := by exact_mod_cast (hu.1 (N + t + 1)).1
    have h1σ_le : (u N : ℝ) ^ (1 - σ) ≤ (u (N + t + 1) : ℝ) ^ (1 - σ) :=
      Real.rpow_le_rpow huN_pos.le hut_ge h1σ_pos.le
    have hprod_le : (u (N + t + 1) : ℝ) ^ σ * (u N : ℝ) ^ (1 - σ) ≤ (u (N + t + 1) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left h1σ_le (Real.rpow_pos_of_pos hut_pos σ).le
      rwa [← Real.rpow_add hut_pos, show σ + (1 - σ) = 1 by ring, Real.rpow_one] at hmul
    rw [Real.rpow_neg huN_pos.le]
    calc (1 : ℝ) / (u (N + t + 1) : ℝ)
        ≤ (1 : ℝ) / ((u (N + t + 1) : ℝ) ^ σ * (u N : ℝ) ^ (1 - σ)) :=
            one_div_le_one_div_of_le (by positivity) hprod_le
      _ = ((1 : ℝ) / (u (N + t + 1) : ℝ) ^ σ) * ((u N : ℝ) ^ (1 - σ))⁻¹ := by ring
  have hfull_1 : syrFullHarmonicTail u N ≤
      (∑' t : ℕ, (1 : ℝ) / (u (N + t + 1) : ℝ) ^ σ) * (u N : ℝ) ^ (-(1 - σ)) := by
    have hsh1 : Summable (fun t : ℕ => (1 : ℝ) / (u (N + t + 1) : ℝ)) := by
      have hidx : ∀ t : ℕ, N + t + 1 = t + (N + 1) := fun t => by omega
      simp_rw [hidx]
      exact (summable_nat_add_iff (N + 1)).mpr hsumm1
    unfold syrFullHarmonicTail
    rw [← tsum_mul_right]
    exact hsh1.tsum_le_tsum hterm_le (htsum_tail.mul_right _)
  have hfull_2 : syrFullHarmonicTail u N ≤ C_σ * (u N : ℝ) ^ (-(1 - σ)) :=
    hfull_1.trans (mul_le_mul_of_nonneg_right htsum_tail_le_C (by positivity))
  refine ⟨hfull_1, hfull_2, fun hN1 hhalf K hK1 hK_bd => ?_⟩
  have hV_le : syrValleyHarmonicTail u hu N ≤ syrFullHarmonicTail u N :=
    syrValleyHarmonicTail_le_full hu hsumm1 N
  have hV_nn : 0 ≤ syrValleyHarmonicTail u hu N :=
    tsum_nonneg fun k => by split_ifs <;> positivity
  have hV_half : syrValleyHarmonicTail u hu N ≤ 1 / 2 := hV_le.trans hhalf
  have hV_ub : syrValleyHarmonicTail u hu N ≤ C_σ * (u N : ℝ) ^ (-(1 - σ)) := hV_le.trans hfull_2
  have hexp_le : Real.exp (syrValleyHarmonicTail u hu N) ≤ 1 + 2 * syrValleyHarmonicTail u hu N := by
    by_cases hV0 : syrValleyHarmonicTail u hu N = 0
    · simp [hV0]
    · have h1 : 1 - syrValleyHarmonicTail u hu N < Real.exp (-syrValleyHarmonicTail u hu N) := by
        linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hV0)]
      have hpos_lhs : 0 < 1 - syrValleyHarmonicTail u hu N := by linarith
      have hm := mul_le_mul_of_nonneg_left h1.le (Real.exp_pos (syrValleyHarmonicTail u hu N)).le
      rw [mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
      have hdiff : Real.exp (syrValleyHarmonicTail u hu N) ≤ (1 - syrValleyHarmonicTail u hu N)⁻¹ := by
        have hmul := mul_le_mul_of_nonneg_right hm (inv_pos.mpr hpos_lhs).le
        rw [mul_right_comm, mul_inv_cancel₀ hpos_lhs.ne', one_mul, one_mul] at hmul
        exact hmul
      have hinv_le : (1 - syrValleyHarmonicTail u hu N)⁻¹ ≤ 1 + 2 * syrValleyHarmonicTail u hu N := by
        rw [inv_eq_one_div, div_le_iff₀ hpos_lhs]; nlinarith
      exact hdiff.trans hinv_le
  have h2K_mul := hsand_all hN1 K
  have huNK_ge : (u N : ℝ) + 1 ≤ (u (N + K) : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right (hmin (N + K) (by omega)) 1
  have h2K_le_exp3K : (2 : ℝ) ^ syrDeltaS hu N K ≤ Real.exp (syrValleyHarmonicTail u hu N) * (3 : ℝ) ^ K := by
    have h1 : (2 : ℝ) ^ syrDeltaS hu N K * ((u N : ℝ) + 1) ≤
        Real.exp (syrValleyHarmonicTail u hu N) * (3 : ℝ) ^ K * ((u N : ℝ) + 1) :=
      (mul_le_mul_of_nonneg_left huNK_ge (by positivity)).trans h2K_mul
    exact le_of_mul_le_mul_right h1 (by positivity)
  have h3K_mul_le : (3 : ℝ) ^ K * C_σ * (u N : ℝ) ^ (-(1 - σ)) ≤ 1 / 3 := by
    have hm := mul_le_mul_of_nonneg_right hK_bd (mul_pos hCσ_pos (Real.rpow_pos_of_pos huN_pos (-(1 - σ)))).le
    have hcancel : (1 / (3 * C_σ)) * (u N : ℝ) ^ (1 - σ) * (C_σ * (u N : ℝ) ^ (-(1 - σ))) = 1 / 3 := by
      rw [Real.rpow_neg huN_pos.le]
      field_simp [hCσ_pos.ne', (Real.rpow_pos_of_pos huN_pos (1 - σ)).ne']
    linarith
  have h2_lt_add1 : (2 : ℝ) ^ syrDeltaS hu N K < (3 : ℝ) ^ K + 1 := by
    have hmulV : 2 * syrValleyHarmonicTail u hu N * (3 : ℝ) ^ K ≤ 2 / 3 := by
      have h1 := mul_le_mul_of_nonneg_right hV_ub (show 0 ≤ 2 * (3 : ℝ) ^ K by positivity)
      linarith
    have hadd := mul_le_mul_of_nonneg_right hexp_le (show 0 ≤ (3 : ℝ) ^ K by positivity)
    linarith
  have hnat_le : 2 ^ syrDeltaS hu N K ≤ 3 ^ K := by
    have hltN : 2 ^ syrDeltaS hu N K < 3 ^ K + 1 := by exact_mod_cast h2_lt_add1
    omega
  have hΔ_ge1 : 1 ≤ syrDeltaS hu N K := by
    have ha0 : 1 ≤ syrExp u hu N := (hu.2.2 N).choose_spec.1
    have hmem : 0 ∈ Finset.range K := Finset.mem_range.mpr hK1
    unfold syrDeltaS
    exact ha0.trans (Finset.single_le_sum (fun j _ => Nat.zero_le (syrExp u hu (N + j))) hmem)
  have hne : 2 ^ syrDeltaS hu N K ≠ 3 ^ K := by
    have hev : (2 ^ syrDeltaS hu N K) % 2 = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
    have hodd : (3 ^ K) % 2 = 1 := three_pow_mod_two K
    omega
  exact lt_of_le_of_ne hnat_le hne

private lemma shortcutStep_log_step_bound {x : ℕ} (hx : 1 ≤ x) :
    Real.log (shortcutStep x : ℝ) - Real.log (x : ℝ) ≤
      (if x % 2 = 1 then Real.log 3 + 1 / (3 * (x : ℝ)) else 0) - Real.log 2 := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  by_cases hev : x % 2 = 0
  · have hodd_ne : ¬ (x % 2 = 1) := by omega
    have hsc : shortcutStep x = x / 2 := by unfold shortcutStep; simp [hev]
    have hx_even : (2 : ℕ) * (x / 2) = x := by omega
    have hdiv : (shortcutStep x : ℝ) = (x : ℝ) / 2 := by
      rw [hsc]; exact_mod_cast (by
        have h : ((x / 2 : ℕ) : ℝ) * 2 = (x : ℝ) := by exact_mod_cast (by omega : x / 2 * 2 = x)
        linarith)
    simp only [hodd_ne, ↓reduceIte]
    rw [hdiv, Real.log_div hx_pos.ne' (by norm_num)]
    linarith
  · have hodd : x % 2 = 1 := by omega
    have hsc : shortcutStep x = (3 * x + 1) / 2 := by unfold shortcutStep; simp [hodd]
    have hval : (shortcutStep x : ℝ) = (3 * (x : ℝ) + 1) / 2 := by
      rw [hsc]
      have h : ((3 * x + 1) / 2 : ℕ) * 2 = 3 * x + 1 := by omega
      have hR : (((3 * x + 1) / 2 : ℕ) : ℝ) * 2 = 3 * (x : ℝ) + 1 := by exact_mod_cast h
      linarith
    have hfac : (shortcutStep x : ℝ) = (3 / 2 : ℝ) * (x : ℝ) * (1 + 1 / (3 * (x : ℝ))) := by
      rw [hval]; field_simp [hx_pos.ne']
    have h1_pos : (0 : ℝ) < 1 + 1 / (3 * (x : ℝ)) := by positivity
    simp only [hodd, ↓reduceIte]
    rw [hfac, Real.log_mul (by positivity) h1_pos.ne',
      Real.log_mul (by norm_num) hx_pos.ne', Real.log_div (by norm_num) (by norm_num)]
    have hlog1 : Real.log (1 + 1 / (3 * (x : ℝ))) ≤ 1 / (3 * (x : ℝ)) := by
      linarith [Real.log_le_sub_one_of_pos h1_pos]
    linarith

/-- **Uniform `FrontierCycleWitness` Power Sum, Cycle Log-Gap Bound, & Unconditional `Seam2A` `x_min ≥ c S^{1/σ}`:** -/
theorem frontier_cycle_uniform_rpow_sum_and_seam2a_sub_power_discharge
    {σ : ℝ} (hσ_lo : binaryEntropy (Real.log 2 / Real.log 3) < σ) :
    ∃ C_σ : ℝ, 0 < C_σ ∧
      (∀ W : FrontierCycleWitness,
        ∑ t ∈ Finset.range W.S, (1 : ℝ) / (iterShortcut t W.x_min : ℝ) ^ σ ≤ C_σ) ∧
      (∀ W : FrontierCycleWitness, σ ≤ 1 →
        let m := onesTotal W.S (fun k => (iterShortcut k W.x_min % 2 == 1))
        (W.S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤ (C_σ / 3) * (W.x_min : ℝ) ^ (-(1 - σ))) ∧
      (∀ W : FrontierCycleWitness,
        (((Finset.range W.S).filter (fun t =>
          35 * (W.x_min : ℝ) < (iterShortcut t W.x_min : ℝ))).card : ℝ) < (1 / 4 : ℝ) * (W.S : ℝ) →
        ((3 : ℝ) / (4 * C_σ)) ^ (1 / σ) / 35 * (W.S : ℝ) ^ (1 / σ) ≤ (W.x_min : ℝ)) := by
  obtain ⟨C_σ, hCσ_pos, hfin⟩ := forward_invariant_inj_finset_rpow_sum_le hσ_lo
  have hσ_pos : 0 < σ := by
    have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hl3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    have hp := binaryEntropy_pos_of_mem (div_pos hl2 hl3)
      ((div_lt_one hl3).mpr (Real.log_lt_log (by norm_num) (by norm_num)))
    linarith
  have hsum_unif : ∀ W : FrontierCycleWitness,
      ∑ t ∈ Finset.range W.S, (1 : ℝ) / (iterShortcut t W.x_min : ℝ) ^ σ ≤ C_σ := fun W => by
    let S_orb : Finset ℕ := (Finset.range W.S).image (fun t => iterShortcut t W.x_min)
    let A : Set ℕ := (S_orb : Set ℕ)
    have hinj_t := primitive_cycle_orbit_injOn W.hcyc W.hprim
    have heq_img : ∑ t ∈ Finset.range W.S, (1 : ℝ) / (iterShortcut t W.x_min : ℝ) ^ σ =
        ∑ x ∈ S_orb, (1 : ℝ) / (x : ℝ) ^ σ :=
      (Finset.sum_image (f := fun x : ℕ => (1 : ℝ) / (x : ℝ) ^ σ) fun a ha b hb heq => hinj_t ha hb heq).symm
    rw [heq_img]
    refine hfin A ?_ ?_ ?_ S_orb fun _ hx => hx
    · rintro x hx; rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨t, _, rfl⟩
      exact le_trans (by have := W.hx_ge3; omega) (W.hmin t)
    · rintro x hx; rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨t, _, rfl⟩
      rw [← iterShortcut_succ_right, iterShortcut_periodic_mod W.hcyc (t + 1)]
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(t + 1) % W.S,
        Finset.mem_range.mpr (Nat.mod_lt _ W.hS), rfl⟩)
    · rintro x₁ hx1 x₂ hx2 heq
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx1) with ⟨t₁, ht1, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx2) with ⟨t₂, ht2, rfl⟩
      have heq1 : iterShortcut ((t₁ + 1) % W.S) W.x_min = iterShortcut ((t₂ + 1) % W.S) W.x_min := by
        rw [← iterShortcut_periodic_mod W.hcyc (t₁ + 1), ← iterShortcut_periodic_mod W.hcyc (t₂ + 1),
          iterShortcut_succ_right, iterShortcut_succ_right, heq]
      have hmod_eq : (t₁ + 1) % W.S = (t₂ + 1) % W.S :=
        hinj_t (Finset.mem_range.mpr (Nat.mod_lt _ W.hS))
          (Finset.mem_range.mpr (Nat.mod_lt _ W.hS)) heq1
      have ht1_lt := Finset.mem_range.mp ht1
      have ht2_lt := Finset.mem_range.mp ht2
      have ht_eq : t₁ = t₂ := by
        by_cases h1 : t₁ + 1 < W.S <;> by_cases h2 : t₂ + 1 < W.S
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod_eq; omega
        · have ht2e : t₂ + 1 = W.S := by omega
          rw [Nat.mod_eq_of_lt h1, ht2e, Nat.mod_self] at hmod_eq; omega
        · have ht1e : t₁ + 1 = W.S := by omega
          rw [ht1e, Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod_eq; omega
        · omega
      subst ht_eq; rfl
  refine ⟨C_σ, hCσ_pos, hsum_unif, fun W hσ_le1 => by
    dsimp only
    let m := onesTotal W.S (fun k => (iterShortcut k W.x_min % 2 == 1))
    have htel : ∑ t ∈ Finset.range W.S,
        (Real.log (iterShortcut (t + 1) W.x_min : ℝ) - Real.log (iterShortcut t W.x_min : ℝ)) = 0 := by
      rw [Finset.sum_range_sub (fun t => Real.log (iterShortcut t W.x_min : ℝ))]
      simp [W.hcyc, iterShortcut]
    have hstep_sum : (0 : ℝ) ≤ (m : ℝ) * Real.log 3 - (W.S : ℝ) * Real.log 2 +
        (1 / 3 : ℝ) * ∑ t ∈ Finset.range W.S, (1 : ℝ) / (iterShortcut t W.x_min : ℝ) := by
      have hterm : ∑ t ∈ Finset.range W.S,
          (Real.log (iterShortcut (t + 1) W.x_min : ℝ) - Real.log (iterShortcut t W.x_min : ℝ)) ≤
          ∑ t ∈ Finset.range W.S,
            ((if iterShortcut t W.x_min % 2 = 1 then Real.log 3 else 0) +
              (1 / 3 : ℝ) / (iterShortcut t W.x_min : ℝ) - Real.log 2) := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [iterShortcut_succ_right]
        have hx1 : 1 ≤ iterShortcut t W.x_min := le_trans (by have := W.hx_ge3; omega) (W.hmin t)
        have hst := shortcutStep_log_step_bound hx1
        have h13 : (1 / 3 : ℝ) / (iterShortcut t W.x_min : ℝ) = 1 / (3 * (iterShortcut t W.x_min : ℝ)) := by ring
        have hpos3 : (0 : ℝ) ≤ (1 / 3 : ℝ) / (iterShortcut t W.x_min : ℝ) := by positivity
        by_cases hodd : iterShortcut t W.x_min % 2 = 1
        · simp only [hodd, ↓reduceIte] at hst ⊢; linarith
        · simp only [hodd, ↓reduceIte] at hst ⊢; linarith
      rw [htel] at hterm
      have hm_eq : ∑ t ∈ Finset.range W.S,
          (if iterShortcut t W.x_min % 2 = 1 then Real.log 3 else 0) = (m : ℝ) * Real.log 3 := by
        have hfil : ∀ t : ℕ, (if iterShortcut t W.x_min % 2 = 1 then Real.log 3 else 0) =
            if (iterShortcut t W.x_min % 2 == 1) = true then Real.log 3 else 0 := fun t => by
          by_cases h : iterShortcut t W.x_min % 2 = 1 <;> simp [h]
        simp_rw [hfil, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rfl
      have hrec : ∑ t ∈ Finset.range W.S,
          ((if iterShortcut t W.x_min % 2 = 1 then Real.log 3 else 0) +
            (1 / 3 : ℝ) / (iterShortcut t W.x_min : ℝ) - Real.log 2) =
          (m : ℝ) * Real.log 3 - (W.S : ℝ) * Real.log 2 +
            (1 / 3 : ℝ) * ∑ t ∈ Finset.range W.S, (1 : ℝ) / (iterShortcut t W.x_min : ℝ) := by
        have h13_sum : ∑ t ∈ Finset.range W.S, (1 / 3 : ℝ) / (iterShortcut t W.x_min : ℝ) =
            (1 / 3 : ℝ) * ∑ t ∈ Finset.range W.S, (1 : ℝ) / (iterShortcut t W.x_min : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, hm_eq, h13_sum]
        ring
      linarith
    have hx_pos : (0 : ℝ) < (W.x_min : ℝ) := by exact_mod_cast (by have := W.hx_ge3; omega : 0 < W.x_min)
    have hsum_1_le : ∑ t ∈ Finset.range W.S, (1 : ℝ) / (iterShortcut t W.x_min : ℝ) ≤
        C_σ * (W.x_min : ℝ) ^ (-(1 - σ)) := by
      have h1 : ∑ t ∈ Finset.range W.S, (1 : ℝ) / (iterShortcut t W.x_min : ℝ) ≤
          ∑ t ∈ Finset.range W.S,
            ((1 : ℝ) / (iterShortcut t W.x_min : ℝ) ^ σ) * (W.x_min : ℝ) ^ (-(1 - σ)) := by
        refine Finset.sum_le_sum fun t _ => ?_
        have hxt_ge : (W.x_min : ℝ) ≤ (iterShortcut t W.x_min : ℝ) := by exact_mod_cast W.hmin t
        have hxt_pos : (0 : ℝ) < (iterShortcut t W.x_min : ℝ) := by
          exact_mod_cast le_trans (by have := W.hx_ge3; omega) (W.hmin t)
        have h1σ := Real.rpow_le_rpow hx_pos.le hxt_ge (sub_nonneg.mpr hσ_le1)
        have hprod : (iterShortcut t W.x_min : ℝ) ^ σ * (W.x_min : ℝ) ^ (1 - σ) ≤
            (iterShortcut t W.x_min : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left h1σ (Real.rpow_pos_of_pos hxt_pos σ).le
          rwa [← Real.rpow_add hxt_pos, show σ + (1 - σ) = 1 by ring, Real.rpow_one] at hm
        rw [Real.rpow_neg hx_pos.le]
        calc (1 : ℝ) / (iterShortcut t W.x_min : ℝ)
            ≤ (1 : ℝ) / ((iterShortcut t W.x_min : ℝ) ^ σ * (W.x_min : ℝ) ^ (1 - σ)) :=
                one_div_le_one_div_of_le (by positivity) hprod
          _ = ((1 : ℝ) / (iterShortcut t W.x_min : ℝ) ^ σ) * ((W.x_min : ℝ) ^ (1 - σ))⁻¹ := by ring
      rw [← Finset.sum_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hsum_unif W) (by positivity))
    linarith, fun W h_abv => ?_⟩
  · let E_above := (Finset.range W.S).filter (fun t => 35 * (W.x_min : ℝ) < (iterShortcut t W.x_min : ℝ))
    let E_in := (Finset.range W.S).filter (fun t => (iterShortcut t W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ))
    have hsplit : W.S = E_above.card + E_in.card := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.range W.S)
        (p := fun t => 35 * (W.x_min : ℝ) < (iterShortcut t W.x_min : ℝ))
      rw [Finset.card_range] at this
      simpa only [E_above, E_in, not_lt] using this.symm
    have hEin_ge : (3 / 4 : ℝ) * (W.S : ℝ) ≤ (E_in.card : ℝ) := by
      have hR : (W.S : ℝ) = (E_above.card : ℝ) + (E_in.card : ℝ) := by exact_mod_cast hsplit
      linarith
    have hx_pos : (0 : ℝ) < (W.x_min : ℝ) := by exact_mod_cast (by have := W.hx_ge3; omega : 0 < W.x_min)
    have hlow_sum : (E_in.card : ℝ) / (35 * (W.x_min : ℝ)) ^ σ ≤
        ∑ t ∈ E_in, (1 : ℝ) / (iterShortcut t W.x_min : ℝ) ^ σ := by
      calc (E_in.card : ℝ) / (35 * (W.x_min : ℝ)) ^ σ
          = ∑ _t ∈ E_in, (1 : ℝ) / (35 * (W.x_min : ℝ)) ^ σ := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ t ∈ E_in, (1 : ℝ) / (iterShortcut t W.x_min : ℝ) ^ σ := Finset.sum_le_sum fun t ht => by
              have hle := (Finset.mem_filter.mp ht).2
              have hpos : 0 < (iterShortcut t W.x_min : ℝ) := by
                exact_mod_cast le_trans (by have := W.hx_ge3; omega) (W.hmin t)
              exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hpos σ)
                (Real.rpow_le_rpow hpos.le hle hσ_pos.le)
    have hEin_le : (E_in.card : ℝ) / (35 * (W.x_min : ℝ)) ^ σ ≤ C_σ :=
      hlow_sum.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => by positivity).trans (hsum_unif W))
    have h34_le : ((3 / 4 : ℝ) * (W.S : ℝ)) / C_σ ≤ (35 * (W.x_min : ℝ)) ^ σ := by
      have h1 : (3 / 4 : ℝ) * (W.S : ℝ) / (35 * (W.x_min : ℝ)) ^ σ ≤ C_σ :=
        (div_le_div_of_nonneg_right hEin_ge (by positivity)).trans hEin_le
      rw [div_le_iff₀ (by positivity)] at h1
      rw [div_le_iff₀ hCσ_pos]; linarith
    have hrpow_le := Real.rpow_le_rpow (by positivity) h34_le (inv_pos.mpr hσ_pos).le
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 35 * (W.x_min : ℝ)),
      mul_inv_cancel₀ hσ_pos.ne', Real.rpow_one] at hrpow_le
    have hmul_eq : (((3 / 4 : ℝ) * (W.S : ℝ)) / C_σ) ^ (1 / σ) =
        ((3 : ℝ) / (4 * C_σ)) ^ (1 / σ) * (W.S : ℝ) ^ (1 / σ) := by
      rw [show ((3 / 4 : ℝ) * (W.S : ℝ)) / C_σ = ((3 : ℝ) / (4 * C_σ)) * (W.S : ℝ) by ring,
        one_div]
      exact Real.mul_rpow (by positivity) (Nat.cast_nonneg _)
    rw [← one_div σ, hmul_eq] at hrpow_le
    linarith

/-- **Principal Declaration `#540` (`Track 85A`: Power-Law Suffix-Min Tail, Linear Ballot Horizon, & `Seam2A` `S^{20/19}` Floor):** -/
theorem unconditional_divergent_suffix_min_power_tail_ballot_horizon_and_seam2a_sub_power_discharge :
    (∀ σ : ℝ, binaryEntropy (Real.log 2 / Real.log 3) < σ → σ < 1 →
      ∃ C_σ : ℝ, 0 < C_σ ∧ ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u),
        (Tendsto (fun N : ℕ => ∑' t : ℕ, (1 : ℝ) / (u (N + t + 1) : ℝ) ^ σ) atTop (nhds 0)) ∧
        ∀ N : ℕ, (∀ t : ℕ, N ≤ t → u N ≤ u t) →
          syrFullHarmonicTail u N ≤
            (∑' t : ℕ, (1 : ℝ) / (u (N + t + 1) : ℝ) ^ σ) * (u N : ℝ) ^ (-(1 - σ)) ∧
          syrFullHarmonicTail u N ≤ C_σ * (u N : ℝ) ^ (-(1 - σ)) ∧
          (1 ≤ N → syrFullHarmonicTail u N ≤ 1 / 2 →
            ∀ K : ℕ, 1 ≤ K → (3 : ℝ) ^ K ≤ (1 / (3 * C_σ)) * (u N : ℝ) ^ (1 - σ) →
              2 ^ syrDeltaS hu N K < 3 ^ K)) ∧
    ∃ C19 : ℝ, 0 < C19 ∧
      (∀ W : FrontierCycleWitness,
        ∑ t ∈ Finset.range W.S, (1 : ℝ) / (iterShortcut t W.x_min : ℝ) ^ (19 / 20 : ℝ) ≤ C19) ∧
      (∀ W : FrontierCycleWitness,
        let m := onesTotal W.S (fun k => (iterShortcut k W.x_min % 2 == 1))
        (W.S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤ (C19 / 3) * (W.x_min : ℝ) ^ (-(1 / 20 : ℝ))) ∧
      (∀ W : FrontierCycleWitness,
        (((Finset.range W.S).filter (fun t =>
          35 * (W.x_min : ℝ) < (iterShortcut t W.x_min : ℝ))).card : ℝ) < (1 / 4 : ℝ) * (W.S : ℝ) →
        ((3 : ℝ) / (4 * C19)) ^ (20 / 19 : ℝ) / 35 * (W.S : ℝ) ^ (20 / 19 : ℝ) ≤ (W.x_min : ℝ)) := by
  refine ⟨fun σ hlo hhi => unconditional_divergent_suffix_min_power_tail_and_linear_ballot_horizon hlo hhi, ?_⟩
  · obtain ⟨C19, hC19_pos, hsum, hgap, h2a⟩ :=
      frontier_cycle_uniform_rpow_sum_and_seam2a_sub_power_discharge binaryEntropy_log3_two_lt_nineteen_twentieths
    refine ⟨C19, hC19_pos, hsum, fun W => ?_, fun W h_abv => ?_⟩
    · simpa [show (1 : ℝ) - 19 / 20 = 1 / 20 by norm_num] using hgap W (by norm_num)
    · simpa [show (1 : ℝ) / (19 / 20 : ℝ) = 20 / 19 by norm_num] using h2a W h_abv

end CollatzAnalytic.ZeroPremiseSubUnitOrbitSummabilityAndBallotHorizonCore

-- APAF Bioinformatics | ZeroPremiseSubUnitOrbitSummabilityAndBallotHorizonCore.lean | Approved | 2026-12-17
