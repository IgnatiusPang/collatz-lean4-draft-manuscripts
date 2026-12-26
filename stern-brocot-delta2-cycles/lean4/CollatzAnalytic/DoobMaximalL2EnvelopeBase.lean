/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.CriticalAlphaOneTreeGrowthAndErdosReciprocalCore

/-!
# Doob $L^2$ Maximal Envelope, Top-Shell Injectivity, & Every-Horizon `liminf` Tree Growth (`Track 58D`, `#419`)

Extracted base module (`DoobMaximalL2EnvelopeBase.lean`) preserving namespace
`CollatzAnalytic.DoobMaximalTopShellInjectivityAndLiminfAlphaOneCore` (Sections 1 and 2 + `cs_finset`).

Eliminates the naive `(3 / 2)^D` `Term₂` optional-stopping inflation (`DE-0138`) by unifying:

1. **`tower_variance_increment_correlation_identity`:**
   Proves exact second-moment source scaling
   `𝔼_{k+1}[(towerRHS_k)^2] = (3 / 4) * 𝔼_k[(v^(k))^2]` and exact martingale variance increment
   `𝔼_{k+1}[(v^(k+1))^2] - 𝔼_k[(v^(k))^2] = (8 / 3) * towerStepCorr k` (`k ≥ 1`).
2. **`towerMaxEnv` & `tower_doob_l2_maximal_inequality`:**
   Constructs the finite-filtration running maximum `V_*^(K) = max_{1 ≤ j ≤ K} v^(j)` and proves
   Doob's $L^2$ maximal inequality `𝔼_K[(V_*^(K))^2] ≤ 4 * 𝔼_K[(v^(K))^2]` purely algebraically.
3. **`optStopTerm2_doob_top_shell_bound`:**
   Combines Top-Shell Tail Folding, 100% Odd-Part Top-Shell Injectivity, Cauchy-Schwarz, and
   Doob's $L^2$ inequality across `[1, 3X + 1]` to prove
   `(optStopTerm2 w X d)^2 ≤ (64 / 9) * (w^2 / X) * |oddAllSet w X| * 𝔼_{d+1}[(v^(d+1))^2]`,
   replacing `(3 / 2)^D` with `sqrt(D)`.
4. **`LinearMartingaleVarianceAndPointwiseFloor` & Every-Horizon Win-Win (`#419`):**
   Derives `(c₁ / w) * log X ≤ logHarmonicSum (ReachesSeed w) X ∨ c₂ * X / (w^2 * log X) ≤ |oddAllSet w X|`
   for every large horizon `X` (isolating `1 / w^2` vs `1 / w` under `DE-0138`).
-/

namespace CollatzAnalytic.DoobMaximalTopShellInjectivityAndLiminfAlphaOneCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase
open CollatzAnalytic.SyracuseSiblingRayRenormalisationAndMod27TaoClosureCore
open CollatzAnalytic.ModNineKirchhoffHarmonicFluxAndZeroDriftCore
open CollatzAnalytic.TwoPowOrderModThreePowLTEBase
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.ModThreePowMartingaleOrthogonalityAndSingularityCore
open CollatzAnalytic.BackwardTreeGenerationDisjointnessAndPathExcessBase
open CollatzAnalytic.TreeMartingaleExactDualityAndOptionalStoppingCore
open CollatzAnalytic.CriticalAlphaOneTreeGrowthAndErdosReciprocalCore

/-! ## 1. Exact `L²` Source Variance Scaling & Martingale Correlation Identity -/

/-- Stepwise `t ≥ 1` correlation term `𝔼_{k+1}[v^(k+1) * RHS_k] - 𝔼_{k+1}[RHS_k^2]`. -/
noncomputable def towerStepCorr (k : ℕ) : ℝ :=
  coprimeMean (k + 1) (fun r =>
    towerEigVec (k + 1) r * towerRHS (towerEigVec k) k r - (towerRHS (towerEigVec k) k r) ^ 2)

private lemma three_pow_odd (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma coprimeMean_rhs_sq {k : ℕ} (hk : 1 ≤ k) :
    coprimeMean (k + 1) (fun r => (towerRHS (towerEigVec k) k r) ^ 2) =
      (3 / 4 : ℝ) * coprimeMean k (fun r => (towerEigVec k r) ^ 2) := by
  let A : Finset ℕ := (coprimeClasses (k + 1)).filter (fun r => r % 9 = 2 ∨ r % 9 = 8)
  have hsplit : ∑ r ∈ coprimeClasses (k + 1), (towerRHS (towerEigVec k) k r) ^ 2 =
      ∑ r ∈ A, (towerRHS (towerEigVec k) k r) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (coprimeClasses (k + 1)) (fun r => r % 9 = 2 ∨ r % 9 = 8)]
    have hz : ∑ r ∈ (coprimeClasses (k + 1)).filter (fun r => ¬ (r % 9 = 2 ∨ r % 9 = 8)),
        (towerRHS (towerEigVec k) k r) ^ 2 = 0 := Finset.sum_eq_zero fun r hr => by
      have hn : ¬ (r % 9 = 2 ∨ r % 9 = 8) := (Finset.mem_filter.mp hr).2
      rw [towerRHS_eq_of_mod_three hk (towerEigVec_mod_eq hk), ite_eq_right_iff.mpr (fun h => absurd h hn)]
      norm_num
    rw [hz, add_zero]
  let φ : ℕ → ℕ := fun c₀ =>
    if c₀ % 2 = 1 then (3 * c₀ + 1) / 2 else (3 * (c₀ + 3 ^ k) + 1) / 2
  have h3k_pos : 0 < 3 ^ k := pow_pos (by decide) k
  have h3k_odd : 3 ^ k % 2 = 1 := three_pow_odd k
  have hsum_bij : ∑ c₀ ∈ coprimeClasses k, (towerEigVec k c₀) ^ 2 * (9 / 4 : ℝ) =
      ∑ r ∈ A, (towerRHS (towerEigVec k) k r) ^ 2 := by
    refine Finset.sum_bij (fun c₀ _ => φ c₀) ?_ ?_ ?_ ?_
    · intro c₀ hc0
      have hm := mem_coprimeClasses_iff.mp hc0
      have hc0_lt : c₀ < 3 ^ k := hm.1
      have hc0_3 : c₀ % 3 ≠ 0 := hm.2
      dsimp [φ]
      by_cases hc_odd : c₀ % 2 = 1
      · rw [if_pos hc_odd]
        have hr_lt : (3 * c₀ + 1) / 2 < 3 ^ (k + 1) := by
          rw [pow_succ']
          omega
        have hr_m9 : ((3 * c₀ + 1) / 2) % 9 = 2 ∨ ((3 * c₀ + 1) / 2) % 9 = 8 := by omega
        have hr_m3 : ((3 * c₀ + 1) / 2) % 3 ≠ 0 := by rcases hr_m9 with h | h <;> omega
        exact Finset.mem_filter.mpr ⟨mem_coprimeClasses_iff.mpr ⟨hr_lt, hr_m3⟩, hr_m9⟩
      · rw [if_neg hc_odd]
        have hr_lt : (3 * (c₀ + 3 ^ k) + 1) / 2 < 3 ^ (k + 1) := by
          rw [pow_succ']
          omega
        have hc3 : (c₀ + 3 ^ k) % 3 ≠ 0 := by
          have h3dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
          omega
        have hr_m9 : ((3 * (c₀ + 3 ^ k) + 1) / 2) % 9 = 2 ∨
            ((3 * (c₀ + 3 ^ k) + 1) / 2) % 9 = 8 := by omega
        have hr_m3 : ((3 * (c₀ + 3 ^ k) + 1) / 2) % 3 ≠ 0 := by rcases hr_m9 with h | h <;> omega
        exact Finset.mem_filter.mpr ⟨mem_coprimeClasses_iff.mpr ⟨hr_lt, hr_m3⟩, hr_m9⟩
    · intro a ha b hb heq
      have ha_m := mem_coprimeClasses_iff.mp ha
      have hb_m := mem_coprimeClasses_iff.mp hb
      have hrec : ∀ x : ℕ, ((2 * φ x - 1) / 3) % 3 ^ k = x % 3 ^ k := fun x => by
        dsimp [φ]
        by_cases hx : x % 2 = 1
        · rw [if_pos hx]; rw [show 2 * ((3 * x + 1) / 2) - 1 = 3 * x by omega, Nat.mul_div_right _ (by decide)]
        · rw [if_neg hx]; rw [show 2 * ((3 * (x + 3 ^ k) + 1) / 2) - 1 = 3 * (x + 3 ^ k) by omega,
            Nat.mul_div_right _ (by decide), Nat.add_mod_right]
      have hmod := congrArg (fun r => ((2 * r - 1) / 3) % 3 ^ k) heq
      rw [hrec a, hrec b, Nat.mod_eq_of_lt ha_m.1, Nat.mod_eq_of_lt hb_m.1] at hmod
      exact hmod
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr_cop, hr_9⟩
      have hr_m := mem_coprimeClasses_iff.mp hr_cop
      have hr_lt : r < 3 ^ (k + 1) := hr_m.1
      have h2r_eq : 2 * r - 1 = 3 * ((2 * r - 1) / 3) := by omega
      set c := (2 * r - 1) / 3
      have hc_lt : c < 2 * 3 ^ k := by
        have h3p : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
        omega
      have hc_odd : c % 2 = 1 := by omega
      have hc_3 : c % 3 ≠ 0 := by rcases hr_9 with h | h <;> omega
      let c₀ := c % 3 ^ k
      have hc0_mem : c₀ ∈ coprimeClasses k := by
        refine mem_coprimeClasses_iff.mpr ⟨Nat.mod_lt c h3k_pos, ?_⟩
        rw [mod_three_of_mod_three_pow c k hk]
        exact hc_3
      refine ⟨c₀, hc0_mem, ?_⟩
      dsimp [φ]
      by_cases hlt : c < 3 ^ k
      · have hceq : c₀ = c := Nat.mod_eq_of_lt hlt
        rw [hceq, if_pos hc_odd]
        omega
      · have hceq : c₀ = c - 3 ^ k := by
          dsimp [c₀]
          have hc_dm := Nat.div_add_mod c (3 ^ k)
          have hdiv1 : c / 3 ^ k = 1 := by
            have h1 : 1 ≤ c / 3 ^ k := Nat.div_pos (by omega) h3k_pos
            have h2 : c / 3 ^ k < 2 := Nat.div_lt_iff_lt_mul h3k_pos |>.mpr (by omega)
            omega
          rw [hdiv1, mul_one] at hc_dm
          omega
        have hc0_even : ¬ c₀ % 2 = 1 := by omega
        rw [if_neg hc0_even, show c₀ + 3 ^ k = c by omega]
        omega
    · intro c₀ hc0
      have hm := mem_coprimeClasses_iff.mp hc0
      have hm_9 : φ c₀ % 9 = 2 ∨ φ c₀ % 9 = 8 := by
        dsimp [φ]
        by_cases hc_odd : c₀ % 2 = 1 <;> [rw [if_pos hc_odd]; rw [if_neg hc_odd]]
        · have hc3 : c₀ % 3 ≠ 0 := hm.2; omega
        · have h3dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
          have hc3 : (c₀ + 3 ^ k) % 3 ≠ 0 := by omega
          omega
      rw [towerRHS_eq_of_mod_three hk (towerEigVec_mod_eq hk), ite_eq_left_iff.mpr (fun h => absurd hm_9 h)]
      have harg : ((2 * φ c₀ - 1) / 3) % 3 ^ k = c₀ := by
        dsimp [φ]
        by_cases hc_odd : c₀ % 2 = 1
        · rw [if_pos hc_odd]
          rw [show 2 * ((3 * c₀ + 1) / 2) - 1 = 3 * c₀ by omega, Nat.mul_div_right _ (by decide),
            Nat.mod_eq_of_lt hm.1]
        · rw [if_neg hc_odd]
          rw [show 2 * ((3 * (c₀ + 3 ^ k) + 1) / 2) - 1 = 3 * (c₀ + 3 ^ k) by omega,
            Nat.mul_div_right _ (by decide), Nat.add_mod_right, Nat.mod_eq_of_lt hm.1]
      rw [← towerEigVec_mod_eq hk ((2 * φ c₀ - 1) / 3), harg]
      ring
  have hcard_k : (coprimeClasses k).card = 2 * 3 ^ (k - 1) := coprimeClasses_card hk
  have hcard_k1 : (coprimeClasses (k + 1)).card = 2 * 3 ^ k := coprimeClasses_card (by omega)
  have hcard_rel : ((coprimeClasses (k + 1)).card : ℝ) = 3 * ((coprimeClasses k).card : ℝ) := by
    have hpow : (3 : ℝ) ^ k = 3 * (3 : ℝ) ^ (k - 1) := by
      rw [← pow_succ' (3 : ℝ) (k - 1), show (k - 1) + 1 = k by omega]
    rw [hcard_k, hcard_k1]; push_cast; rw [hpow]; ring
  have hcard_ne : ((coprimeClasses k).card : ℝ) ≠ 0 := by rw [hcard_k]; positivity
  unfold coprimeMean
  rw [hsplit, ← hsum_bij, ← Finset.sum_mul, hcard_rel]
  field_simp [hcard_ne]
  ring

private lemma coprimeMean_mul2_sq {k : ℕ} (hk : 1 ≤ k) :
    coprimeMean (k + 1) (fun r => (towerEigVec (k + 1) (2 * r)) ^ 2) =
      coprimeMean (k + 1) (fun r => (towerEigVec (k + 1) r) ^ 2) := by
  unfold coprimeMean
  congr 1
  refine Finset.sum_bij (fun r _ => (2 * r) % 3 ^ (k + 1)) ?_ ?_ ?_ ?_
  · intro r hr
    simpa [mul2Mod] using mul2Mod_mem_coprimeClasses (by omega : 1 ≤ k + 1) hr
  · intro a ha b hb heq
    have ha_lt := (mem_coprimeClasses_iff.mp ha).1
    have hb_lt := (mem_coprimeClasses_iff.mp hb).1
    have h3_odd : 3 ^ (k + 1) % 2 = 1 := three_pow_odd (k + 1)
    let inv2 := (3 ^ (k + 1) + 1) / 2
    have hinv2 : (2 * inv2) % 3 ^ (k + 1) = 1 := by
      dsimp [inv2]
      have h2m : 2 * ((3 ^ (k + 1) + 1) / 2) = 1 + 1 * 3 ^ (k + 1) := by omega
      have hgt1 : 1 < 3 ^ (k + 1) := Nat.one_lt_pow (by omega) (by decide)
      rw [h2m, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hgt1]
    have hmul := congrArg (fun t => (t * inv2) % 3 ^ (k + 1)) heq
    have hrec : ∀ x < 3 ^ (k + 1), (((2 * x) % 3 ^ (k + 1)) * inv2) % 3 ^ (k + 1) = x := fun x hx => by
      rw [Nat.mod_mul_mod, show 2 * x * inv2 = x * (2 * inv2) by ring, Nat.mul_mod, hinv2,
        mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hx]
    rwa [hrec a ha_lt, hrec b hb_lt] at hmul
  · intro c hc
    have hc_m := mem_coprimeClasses_iff.mp hc
    have h3_odd : 3 ^ (k + 1) % 2 = 1 := three_pow_odd (k + 1)
    let inv2 := (3 ^ (k + 1) + 1) / 2
    let r := (c * inv2) % 3 ^ (k + 1)
    have hr_mem : r ∈ coprimeClasses (k + 1) := by
      refine mem_coprimeClasses_iff.mpr ⟨Nat.mod_lt _ (pow_pos (by decide) _), ?_⟩
      rw [mod_three_of_mod_three_pow _ (k + 1) (by omega), Nat.mul_mod]
      have hinv2_3 : inv2 % 3 ≠ 0 := by
        have h3dvd : 3 ∣ 3 ^ (k + 1) := dvd_pow_self 3 (by omega)
        dsimp [inv2]; omega
      have hc3 := hc_m.2
      rcases (by omega : c % 3 = 1 ∨ c % 3 = 2) with h1 | h1 <;>
        rcases (by omega : inv2 % 3 = 1 ∨ inv2 % 3 = 2) with h2 | h2 <;> simp [h1, h2]
    refine ⟨r, hr_mem, ?_⟩
    have hinv2 : (2 * inv2) % 3 ^ (k + 1) = 1 := by
      dsimp [inv2]
      have h2m : 2 * ((3 ^ (k + 1) + 1) / 2) = 1 + 1 * 3 ^ (k + 1) := by omega
      have hgt1 : 1 < 3 ^ (k + 1) := Nat.one_lt_pow (by omega) (by decide)
      rw [h2m, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hgt1]
    dsimp [r]
    rw [Nat.mul_mod_mod, show 2 * (c * inv2) = c * (2 * inv2) by ring, Nat.mul_mod, hinv2,
      mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hc_m.1]
  · intro r _
    rw [towerEigVec_mod_eq (by omega : 1 ≤ k + 1)]

/-- **Variance-Increment Correlation Identity (`Track 58D`, `#419`):**
`𝔼_{k+1}[(towerRHS_k)^2] = (3 / 4) * 𝔼_k[(v^(k))^2]`,
`𝔼_{k+1}[(v^(k+1))^2] - 𝔼_k[(v^(k))^2] = (8 / 3) * towerStepCorr k`, and `towerStepCorr 1 = 105 / 8`. -/
theorem tower_variance_increment_correlation_identity {k : ℕ} (hk : 1 ≤ k) :
    coprimeMean (k + 1) (fun r => (towerRHS (towerEigVec k) k r) ^ 2) =
      (3 / 4 : ℝ) * coprimeMean k (fun r => (towerEigVec k r) ^ 2) ∧
    coprimeMean (k + 1) (fun r => (towerEigVec (k + 1) r) ^ 2) -
      coprimeMean k (fun r => (towerEigVec k r) ^ 2) =
      (8 / 3 : ℝ) * towerStepCorr k ∧
    towerStepCorr 1 = (105 / 8 : ℝ) := by
  have hrhs := coprimeMean_rhs_sq hk
  have h2r := coprimeMean_mul2_sq hk
  have hsq : ∀ r : ℕ,
      (towerEigVec (k + 1) r - towerRHS (towerEigVec k) k r) ^ 2 =
        (1 / 4 : ℝ) * (towerEigVec (k + 1) (2 * r)) ^ 2 := fun r => by
    have hd := towerEigVec_doubling_eq hk r
    have hdiff : towerEigVec (k + 1) r - towerRHS (towerEigVec k) k r =
        (1 / 2 : ℝ) * towerEigVec (k + 1) (2 * r) := by linarith only [hd]
    rw [hdiff]; ring
  have hmean_lin : ∀ f g : ℕ → ℝ,
      coprimeMean (k + 1) (fun r => f r - g r) = coprimeMean (k + 1) f - coprimeMean (k + 1) g := by
    intro f g; unfold coprimeMean; rw [Finset.sum_sub_distrib, sub_div]
  have hmean_add : ∀ f g : ℕ → ℝ,
      coprimeMean (k + 1) (fun r => f r + g r) = coprimeMean (k + 1) f + coprimeMean (k + 1) g := by
    intro f g; unfold coprimeMean; rw [Finset.sum_add_distrib, add_div]
  have hmean_smul : ∀ (c : ℝ) (f : ℕ → ℝ),
      coprimeMean (k + 1) (fun r => c * f r) = c * coprimeMean (k + 1) f := by
    intro c f; unfold coprimeMean; rw [← Finset.mul_sum, mul_div_assoc]
  have hmean_sq : coprimeMean (k + 1) (fun r => (towerEigVec (k + 1) r) ^ 2) -
      2 * coprimeMean (k + 1) (fun r => towerEigVec (k + 1) r * towerRHS (towerEigVec k) k r) +
      coprimeMean (k + 1) (fun r => (towerRHS (towerEigVec k) k r) ^ 2) =
      (1 / 4 : ℝ) * coprimeMean (k + 1) (fun r => (towerEigVec (k + 1) r) ^ 2) := by
    have h1 : (fun r : ℕ => (towerEigVec (k + 1) r - towerRHS (towerEigVec k) k r) ^ 2) =
        (fun r : ℕ => ((towerEigVec (k + 1) r) ^ 2 -
          2 * (towerEigVec (k + 1) r * towerRHS (towerEigVec k) k r)) +
          (towerRHS (towerEigVec k) k r) ^ 2) := by
      funext r; ring
    have heq := congrArg (coprimeMean (k + 1)) (funext hsq)
    rw [h1, hmean_add, hmean_lin, hmean_smul, hmean_smul, h2r] at heq
    exact heq
  have hcorr_eq : towerStepCorr k =
      coprimeMean (k + 1) (fun r => towerEigVec (k + 1) r * towerRHS (towerEigVec k) k r) -
        coprimeMean (k + 1) (fun r => (towerRHS (towerEigVec k) k r) ^ 2) :=
    hmean_lin _ _
  have hinc : coprimeMean (k + 1) (fun r => (towerEigVec (k + 1) r) ^ 2) -
      coprimeMean k (fun r => (towerEigVec k r) ^ 2) = (8 / 3 : ℝ) * towerStepCorr k := by
    linarith only [hrhs, hmean_sq, hcorr_eq]
  have hk1_corr : towerStepCorr 1 = (105 / 8 : ℝ) := by
    have hcert := de0136_singular_martingale_variance_growth_certificate
    have hsub1 : coprimeMean 2 (fun r => (towerEigVec 2 r) ^ 2) -
        coprimeMean 1 (fun r => (towerEigVec 1 r) ^ 2) = (8 / 3 : ℝ) * towerStepCorr 1 := by
      have hm1 : coprimeMean 2 (fun r => (towerRHS (towerEigVec 1) 1 r) ^ 2) =
          (3 / 4 : ℝ) * coprimeMean 1 (fun r => (towerEigVec 1 r) ^ 2) := coprimeMean_rhs_sq le_rfl
      have hm2 : coprimeMean 2 (fun r => (towerEigVec 2 (2 * r)) ^ 2) =
          coprimeMean 2 (fun r => (towerEigVec 2 r) ^ 2) := coprimeMean_mul2_sq le_rfl
      have hsq1 : coprimeMean 2 (fun r => (towerEigVec 2 r) ^ 2) -
          2 * coprimeMean 2 (fun r => towerEigVec 2 r * towerRHS (towerEigVec 1) 1 r) +
          coprimeMean 2 (fun r => (towerRHS (towerEigVec 1) 1 r) ^ 2) =
          (1 / 4 : ℝ) * coprimeMean 2 (fun r => (towerEigVec 2 r) ^ 2) := by
        have h1 : (fun r : ℕ => (towerEigVec 2 r - towerRHS (towerEigVec 1) 1 r) ^ 2) =
            (fun r : ℕ => ((towerEigVec 2 r) ^ 2 -
              2 * (towerEigVec 2 r * towerRHS (towerEigVec 1) 1 r)) +
              (towerRHS (towerEigVec 1) 1 r) ^ 2) := by funext r; ring
        have hfun : (fun r => (towerEigVec 2 r - towerRHS (towerEigVec 1) 1 r) ^ 2) =
            (fun r => ((1 / 2 : ℝ) * towerEigVec 2 (2 * r)) ^ 2) := funext fun r => by
          have hd := towerEigVec_doubling_eq (k := 1) le_rfl r
          have hdiff : towerEigVec 2 r - towerRHS (towerEigVec 1) 1 r =
              (1 / 2 : ℝ) * towerEigVec 2 (2 * r) := by linarith only [hd]
          rw [hdiff]
        have h2 : (fun r : ℕ => ((1 / 2 : ℝ) * towerEigVec 2 (2 * r)) ^ 2) =
            (fun r : ℕ => (1 / 4 : ℝ) * (towerEigVec 2 (2 * r)) ^ 2) := by funext r; ring
        have heq := congrArg (coprimeMean 2) hfun
        simp_rw [h1, h2] at heq
        unfold coprimeMean at hm2 heq ⊢
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, add_div, sub_div,
          mul_div_assoc] at heq
        linarith only [heq, hm2]
      have hcorr1 : towerStepCorr 1 =
          coprimeMean 2 (fun r => towerEigVec 2 r * towerRHS (towerEigVec 1) 1 r) -
            coprimeMean 2 (fun r => (towerRHS (towerEigVec 1) 1 r) ^ 2) := by
        unfold towerStepCorr coprimeMean; rw [Finset.sum_sub_distrib, sub_div]
      linarith only [hm1, hsq1, hcorr1]
    linarith only [hsub1, hcert.1, hcert.2.2.1]
  exact ⟨hrhs, hinc, hk1_corr⟩

/-! ## 2. Finite-Filtration Doob's $L^2$ Maximal Inequality -/

/-- Running martingale maximal envelope `M_K(r) = max_{1 ≤ j ≤ K} v^(j)(r)`. -/
noncomputable def towerMaxEnv : ℕ → ℕ → ℝ
  | 0, _ => 0
  | j + 1, r => max (towerMaxEnv j r) (towerEigVec (j + 1) r)

lemma towerMaxEnv_nonneg (K r : ℕ) : 0 ≤ towerMaxEnv K r := by
  induction K with
  | zero => simp [towerMaxEnv]
  | succ j ih => exact le_max_of_le_left ih

lemma towerMaxEnv_mono {j K : ℕ} (hle : j ≤ K) (r : ℕ) :
    towerMaxEnv j r ≤ towerMaxEnv K r := by
  induction K with
  | zero =>
      have hz : j = 0 := by omega
      subst hz
      exact le_rfl
  | succ m ih =>
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega)).trans (le_max_left _ _)

lemma towerEigVec_le_towerMaxEnv {j K : ℕ} (hj : 1 ≤ j) (hjK : j ≤ K) (r : ℕ) :
    towerEigVec j r ≤ towerMaxEnv K r := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  exact (le_max_right (towerMaxEnv m r) (towerEigVec (m + 1) r)).trans (towerMaxEnv_mono hjK r)

lemma towerMaxEnv_mod_eq (K r : ℕ) :
    towerMaxEnv K (r % 3 ^ K) = towerMaxEnv K r := by
  induction K with
  | zero => simp [towerMaxEnv]
  | succ j _ih =>
      have hstep : ∀ s : ℕ, s ≤ j + 1 → towerMaxEnv s (r % 3 ^ (j + 1)) = towerMaxEnv s r := by
        intro s hs
        induction s with
        | zero => simp [towerMaxEnv]
        | succ m ihm =>
            rw [towerMaxEnv, towerMaxEnv, ihm (by omega)]
            have hdvd : 3 ^ (m + 1) ∣ 3 ^ (j + 1) := Nat.pow_dvd_pow 3 hs
            rw [← towerEigVec_mod_eq (by omega : 1 ≤ m + 1) (r % 3 ^ (j + 1)),
              Nat.mod_mod_of_dvd r hdvd, towerEigVec_mod_eq (by omega : 1 ≤ m + 1)]
      exact hstep (j + 1) le_rfl

private lemma coprimeMean_step_martingale_mul {s : ℕ} (hs : 1 ≤ s) (g : ℕ → ℝ)
    (hg : ∀ r, g (r % 3 ^ s) = g r) :
    coprimeMean (s + 1) (fun r => g r * towerEigVec s r) =
      coprimeMean (s + 1) (fun r => g r * towerEigVec (s + 1) r) := by
  unfold coprimeMean
  congr 1
  rw [sum_coprimeClasses_succ hs, sum_coprimeClasses_succ hs]
  refine Finset.sum_congr rfl fun r₀ hr₀ => ?_
  have hr0_3 : r₀ % 3 ≠ 0 := (mem_coprimeClasses_iff.mp hr₀).2
  have hg1 : g (r₀ + 3 ^ s) = g r₀ := by
    rw [← hg (r₀ + 3 ^ s), Nat.add_mod_right, hg]
  have hg2 : g (r₀ + 2 * 3 ^ s) = g r₀ := by
    rw [← hg (r₀ + 2 * 3 ^ s), Nat.add_mul_mod_self_right, hg]
  have hv1 : towerEigVec s (r₀ + 3 ^ s) = towerEigVec s r₀ := by
    rw [← towerEigVec_mod_eq hs (r₀ + 3 ^ s), Nat.add_mod_right, towerEigVec_mod_eq hs]
  have hv2 : towerEigVec s (r₀ + 2 * 3 ^ s) = towerEigVec s r₀ := by
    rw [← towerEigVec_mod_eq hs (r₀ + 2 * 3 ^ s), Nat.add_mul_mod_self_right, towerEigVec_mod_eq hs]
  have hmart := towerEigVec_martingale_fibre_avg s hs r₀ hr0_3
  have hsum_vec : towerEigVec (s + 1) r₀ + towerEigVec (s + 1) (r₀ + 3 ^ s) +
      towerEigVec (s + 1) (r₀ + 2 * 3 ^ s) = 3 * towerEigVec s r₀ := by linarith only [hmart]
  rw [hg1, hg2, hv1, hv2]
  calc g r₀ * towerEigVec s r₀ + g r₀ * towerEigVec s r₀ + g r₀ * towerEigVec s r₀
      = g r₀ * (3 * towerEigVec s r₀) := by ring
    _ = g r₀ * (towerEigVec (s + 1) r₀ + towerEigVec (s + 1) (r₀ + 3 ^ s) +
          towerEigVec (s + 1) (r₀ + 2 * 3 ^ s)) := by rw [hsum_vec]
    _ = g r₀ * towerEigVec (s + 1) r₀ + g r₀ * towerEigVec (s + 1) (r₀ + 3 ^ s) +
          g r₀ * towerEigVec (s + 1) (r₀ + 2 * 3 ^ s) := by ring

private lemma coprimeMean_lift_of_mod {s : ℕ} (hs : 1 ≤ s) (f : ℕ → ℝ)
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

private lemma coprimeMean_martingale_mul {j K : ℕ} (hj : 1 ≤ j) (hjK : j ≤ K) (g : ℕ → ℝ)
    (hg : ∀ r, g (r % 3 ^ j) = g r) :
    coprimeMean K (fun r => g r * towerEigVec j r) =
      coprimeMean K (fun r => g r * towerEigVec K r) := by
  induction K with
  | zero => omega
  | succ s ih =>
      rcases Nat.eq_or_lt_of_le hjK with h_eq | hlt
      · subst h_eq; rfl
      · have hs : j ≤ s := by omega
        have hg_s : ∀ r, g (r % 3 ^ s) = g r := fun r => by
          rw [← hg (r % 3 ^ s), Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow 3 hs), hg]
        have hstep := coprimeMean_step_martingale_mul (by omega : 1 ≤ s) g hg_s
        have hlift1 : coprimeMean (s + 1) (fun r => g r * towerEigVec j r) =
            coprimeMean s (fun r => g r * towerEigVec j r) := by
          refine coprimeMean_lift_of_mod (by omega : 1 ≤ s) _ fun r => ?_
          rw [hg_s r, ← towerEigVec_mod_eq hj (r % 3 ^ s),
            Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow 3 hs), towerEigVec_mod_eq hj]
        have hlift2 : coprimeMean (s + 1) (fun r => g r * towerEigVec s r) =
            coprimeMean s (fun r => g r * towerEigVec s r) := by
          refine coprimeMean_lift_of_mod (by omega : 1 ≤ s) _ fun r => ?_
          rw [hg_s r, towerEigVec_mod_eq (by omega : 1 ≤ s)]
        rw [hlift1, ih hs, ← hlift2, hstep]

private lemma sum_Icc_sub_zero (f : ℕ → ℝ) (hf0 : f 0 = 0) :
    ∀ K : ℕ, ∑ j ∈ Finset.Icc 1 K, (f j - f (j - 1)) = f K
  | 0 => by simp [hf0]
  | k + 1 => by
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), sum_Icc_sub_zero f hf0 k]
      simp

/-- **Algebraic Finite-Filtration Doob's $L^2$ Maximal Inequality (`Track 58D`, `#419`):**
For every `K ≥ 1`, `𝔼_K[(V_*^(K))^2] ≤ 4 * 𝔼_K[(v^(K))^2]`. -/
theorem tower_doob_l2_maximal_inequality {K : ℕ} (_hK : 1 ≤ K) :
    coprimeMean K (fun r => (towerMaxEnv K r) ^ 2) ≤
      4 * coprimeMean K (fun r => (towerEigVec K r) ^ 2) := by
  have hstep_pt : ∀ j : ℕ, ∀ r : ℕ, 1 ≤ j →
      (towerMaxEnv j r) ^ 2 - (towerMaxEnv (j - 1) r) ^ 2 ≤
        2 * ((towerMaxEnv j r - towerMaxEnv (j - 1) r) * towerEigVec j r) := by
    intro j r hj
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [show m + 1 - 1 = m by omega]
    have hm_nn := towerMaxEnv_nonneg m r
    rcases le_total (towerEigVec (m + 1) r) (towerMaxEnv m r) with hle | hlt
    · have hmax : towerMaxEnv (m + 1) r = towerMaxEnv m r := by simp [towerMaxEnv, hle]
      rw [hmax]; norm_num
    · have hmax : towerMaxEnv (m + 1) r = towerEigVec (m + 1) r := by
        simp [towerMaxEnv, max_eq_right hlt]
      rw [hmax]
      nlinarith only [hm_nn, hlt]
  have hstep_mean : ∀ j ∈ Finset.Icc 1 K,
      coprimeMean K (fun r => (towerMaxEnv j r) ^ 2 - (towerMaxEnv (j - 1) r) ^ 2) ≤
        2 * coprimeMean K (fun r => (towerMaxEnv j r - towerMaxEnv (j - 1) r) * towerEigVec K r) := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjK⟩
    let g := fun r : ℕ => towerMaxEnv j r - towerMaxEnv (j - 1) r
    have hg_mod : ∀ r, g (r % 3 ^ j) = g r := fun r => by
      dsimp [g]
      rw [towerMaxEnv_mod_eq j r, ← towerMaxEnv_mod_eq (j - 1) (r % 3 ^ j),
        Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow 3 (by omega : j - 1 ≤ j)), towerMaxEnv_mod_eq]
    have hmean_le : coprimeMean K (fun r => (towerMaxEnv j r) ^ 2 - (towerMaxEnv (j - 1) r) ^ 2) ≤
        coprimeMean K (fun r => 2 * (g r * towerEigVec j r)) := by
      unfold coprimeMean
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => hstep_pt j r hj1) (Nat.cast_nonneg _)
    have hmul_eq : coprimeMean K (fun r => 2 * (g r * towerEigVec j r)) =
        2 * coprimeMean K (fun r => g r * towerEigVec K r) := by
      have hlin : coprimeMean K (fun r => 2 * (g r * towerEigVec j r)) =
          2 * coprimeMean K (fun r => g r * towerEigVec j r) := by
        unfold coprimeMean; rw [← Finset.mul_sum, mul_div_assoc]
      rw [hlin, coprimeMean_martingale_mul hj1 hjK g hg_mod]
    exact hmean_le.trans_eq hmul_eq
  have hsum_mean := Finset.sum_le_sum hstep_mean
  have htel_lhs : ∑ j ∈ Finset.Icc 1 K,
      coprimeMean K (fun r => (towerMaxEnv j r) ^ 2 - (towerMaxEnv (j - 1) r) ^ 2) =
      coprimeMean K (fun r => (towerMaxEnv K r) ^ 2) := by
    have hpt_tel : ∀ r : ℕ, ∑ j ∈ Finset.Icc 1 K, ((towerMaxEnv j r) ^ 2 - (towerMaxEnv (j - 1) r) ^ 2) =
        (towerMaxEnv K r) ^ 2 := fun r =>
      sum_Icc_sub_zero (fun j => (towerMaxEnv j r) ^ 2) (by simp [towerMaxEnv]) K
    unfold coprimeMean
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun r _ => hpt_tel r
  have htel_rhs : ∑ j ∈ Finset.Icc 1 K,
      2 * coprimeMean K (fun r => (towerMaxEnv j r - towerMaxEnv (j - 1) r) * towerEigVec K r) =
      2 * coprimeMean K (fun r => towerMaxEnv K r * towerEigVec K r) := by
    have hpt_tel : ∀ r : ℕ, ∑ j ∈ Finset.Icc 1 K, (towerMaxEnv j r - towerMaxEnv (j - 1) r) =
        towerMaxEnv K r := fun r =>
      sum_Icc_sub_zero (fun j => towerMaxEnv j r) (by simp [towerMaxEnv]) K
    rw [← Finset.mul_sum]
    congr 1
    unfold coprimeMean
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_mul, hpt_tel r]
  have hcauchy : 2 * coprimeMean K (fun r => towerMaxEnv K r * towerEigVec K r) ≤
      (1 / 2 : ℝ) * coprimeMean K (fun r => (towerMaxEnv K r) ^ 2) +
        2 * coprimeMean K (fun r => (towerEigVec K r) ^ 2) := by
    have hpt_sq : ∀ r : ℕ, 2 * (towerMaxEnv K r * towerEigVec K r) ≤
        (1 / 2 : ℝ) * (towerMaxEnv K r) ^ 2 + 2 * (towerEigVec K r) ^ 2 := fun r => by
      have hsq : 0 ≤ (towerMaxEnv K r - 2 * towerEigVec K r) ^ 2 := sq_nonneg _
      linarith only [hsq]
    unfold coprimeMean
    have hsum_le := Finset.sum_le_sum fun r (_ : r ∈ coprimeClasses K) => hpt_sq r
    have hl : (2 : ℝ) * (∑ r ∈ coprimeClasses K, towerMaxEnv K r * towerEigVec K r) /
        ((coprimeClasses K).card : ℝ) ≤
        ((1 / 2 : ℝ) * ∑ r ∈ coprimeClasses K, (towerMaxEnv K r) ^ 2 +
          2 * ∑ r ∈ coprimeClasses K, (towerEigVec K r) ^ 2) / ((coprimeClasses K).card : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      simpa [Finset.sum_add_distrib, ← Finset.mul_sum] using hsum_le
    rw [add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc] at hl
    exact hl
  rw [htel_lhs, htel_rhs] at hsum_mean
  linarith only [hsum_mean, hcauchy]

/-! ## 3. Top-Shell Doob Cauchy-Schwarz Bound & Every-Horizon Win-Win (`#419`) -/

lemma cs_finset {α : Type*} (s : Finset α) (f : α → ℝ) :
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


end CollatzAnalytic.DoobMaximalTopShellInjectivityAndLiminfAlphaOneCore

-- APAF Bioinformatics | DoobMaximalL2EnvelopeBase.lean | Approved | 2026-12-26
