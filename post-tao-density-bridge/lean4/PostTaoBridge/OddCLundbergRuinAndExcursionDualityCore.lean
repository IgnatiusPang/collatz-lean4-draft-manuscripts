/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Log
import PostTaoBridge.OddCStopTimeDropLD
import PostTaoBridge.OddCLundbergRuinSharpness

/-!
# 2-Adic Cramér-Lundberg Ruin, Maximal-Excursion `L^r` Phase Transition, & Duality (`PT #317` Core)

Principal module for `PT-NEXT-LUNDBERG-RUIN-AND-EXCURSION-DUALITY` (`PT #317`):

1. **`three_x_c_lundberg_max_excursion_tail`**: universal `3x + c` maximal-excursion ruin tail
   (`1 / λ` pure ratio, `2 / λ` actual orbit `T_{3,c}^t(x)` for `M ≥ max 13 (2 * Nat.log 2 c + 6)`,
   `K ≤ M / 2 + 1`, `λ ≥ 2`, and linear-in-`ε` decay `2 * 2^(-ε M)` at `λ = x^ε`).
2. **`three_x_c_max_excursion_lr_phase_transition`**: sharp `L^r` phase transition at `r = 1`:
   uniform `2^r + 2^(2r) / (1 - 2^(r - 1))` for `0 < r < 1`; exact telescoping lower bound
   `1 + (33 / 256) * ∑_{m=1}^{m_*} m^(-1/2) ≥ 1 + (33 / 256) * √m_*` at `r = 1` plus
   optimality of `θ_+(3) = 1`; exponential divergence for `r > 1`.
3. **`all_odd_p_ge5_lundberg_downward_dip_tail`**: universal zero-carry-loss downward-dip ruin
   tail `λ^(-thetaMinusP p)` for all odd `p ≥ 5`, all odd `c ≥ 1`, and `λ * p^K ≤ 2^(M - 1)`.
4. **`pt317_theta_minus_brackets`** (`p ∈ {5, 7, 11, 13}`) and
   **`pt317_slope_foil_and_nonvacuity_witnesses`** (universal violation of `2 / λ` for every
   odd `p ≥ 5`, plus `3x - 1` cycles `5 ↔ 7`, `17` and `5x + 1` cycle `13`).
5. Principal declaration: **`odd_c_lundberg_ruin_and_excursion_duality_core`**.

**Scope limit:** Governs finite-shell maximal-excursion and downward-dip tails (`K ≤ M / 2 + 1`
for `p = 3` and `λ * p^K ≤ 2^(M - 1)` for `p ≥ 5`). Does not exclude zero-density divergent
orbits or nontrivial cycles of `3x + 1`, and does not close the Collatz conjecture or Wall 3 Q1.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCLundbergRuinAndExcursionDualityCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCKorecOptimalScalingBase
open PostTaoBridge.OddCTrajectoryTubeAndTerrasBase
open PostTaoBridge.OddCStopTimeDropLD
open PostTaoBridge.OddCStopTimeShellAndStoppingDefs
open PostTaoBridge.OddCLundbergRuinBase
open PostTaoBridge.OddCLundbergRuinSharpness

/-! ## 1. Universal `3x + c` Lundberg Maximal-Excursion Ruin Tail -/

/-- Carry bound on `dyadicOddShell M`: for `M ≥ max 13 (2 * Nat.log 2 c + 6)` and `t ≤ M / 2 + 1`,
the affine carry satisfies `C_t / 2^{S_t} ≤ x`. -/
lemma p3_carry_le_x_on_shell {c M t x : ℕ}
    (hc : c % 2 = 1) (hM : max 13 (2 * Nat.log 2 c + 6) ≤ M)
    (ht : t ≤ M / 2 + 1) (hx : x ∈ dyadicOddShell M) :
    (syrTupleCP 3 c x t : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x t ≤ (x : ℝ) := by
  have hmem := Finset.mem_filter.mp hx
  have ⟨hxlo, _⟩ := Finset.mem_Ico.mp hmem.1
  have hlog : 2 * Nat.log 2 c + 6 ≤ M := le_trans (le_max_right _ _) hM
  have hc_lt : c < 2 ^ (Nat.log 2 c + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) c
  have hgeom := syrTupleCP_div_two_pow_le_geom_all_p (p := 3) (c := c) (x := x) (j := t)
    (by decide) (by decide) hc hmem.2
  have h32 : ((3 : ℝ) / 2) ^ t ≤ (2 : ℝ) ^ (M / 2 + 1) :=
    le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (3 : ℝ) / 2 ≤ 2) t)
      (pow_le_pow_right₀ (by norm_num) ht)
  have hc_pow : c * 2 ^ (M / 2 + 1) ≤ 2 ^ M := by
    have h1 : c * 2 ^ (M / 2 + 1) ≤ 2 ^ (Nat.log 2 c + 1) * 2 ^ (M / 2 + 1) :=
      Nat.mul_le_mul_right _ hc_lt.le
    rw [← pow_add] at h1
    exact le_trans h1 (Nat.pow_le_pow_right (by decide) (by omega))
  have hc_r : (c : ℝ) * (2 : ℝ) ^ (M / 2 + 1) ≤ (x : ℝ) := by
    exact_mod_cast le_trans hc_pow hxlo
  have hcoef : (c : ℝ) / ((3 : ℕ) - 2) = (c : ℝ) := by norm_num
  rw [hcoef] at hgeom
  exact le_trans hgeom (le_trans (mul_le_mul_of_nonneg_left h32 (Nat.cast_nonneg c)) hc_r)

/-- Universal `3x + c` Cramér-Lundberg maximal-excursion ruin inequalities on `dyadicOddShell M`. -/
theorem three_x_c_lundberg_max_excursion_tail {c M K : ℕ} {lam : ℝ}
    (hc : c % 2 = 1) (hM : max 13 (2 * Nat.log 2 c + 6) ≤ M) (hK : K ≤ M / 2 + 1) :
    (1 ≤ lam →
      (((dyadicOddShell M).filter
        (fun x => ∃ t ≤ K, lam * (2 : ℝ) ^ syrValSumP 3 c x t ≤ (3 : ℝ) ^ t)).card : ℝ) ≤
        ((dyadicOddShell M).card : ℝ) / lam) ∧
    (2 ≤ lam →
      (((dyadicOddShell M).filter
        (fun x : ℕ => ∃ t ≤ K, lam * (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ))).card : ℝ) ≤
        2 * ((dyadicOddShell M).card : ℝ) / lam) ∧
    (∀ ε : ℝ, 0 < ε → 2 ≤ (2 : ℝ) ^ (ε * (M : ℝ)) →
      (((dyadicOddShell M).filter
        (fun x : ℕ => ∃ t ≤ K, (x : ℝ) ^ (1 + ε) ≤ ((syrOddStepP 3 c)^[t] x : ℝ))).card : ℝ) ≤
        2 * ((dyadicOddShell M).card : ℝ) * (2 : ℝ) ^ (-ε * (M : ℝ))) := by
  have hM13 : 13 ≤ M := le_trans (le_max_left _ _) hM
  have hM1 : 1 ≤ M := by omega
  have h3K_nat : 3 ^ K ≤ 2 ^ (M - 1) :=
    le_trans (Nat.pow_le_pow_right (by decide) hK) (three_pow_kcap_le_two_pow_pred hM13)
  have h3K : (3 : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1) := by exact_mod_cast h3K_nat
  have hpure : ∀ β : ℝ, 1 ≤ β →
      (((dyadicOddShell M).filter
        (fun x : ℕ => ∃ t ≤ K, β * (2 : ℝ) ^ syrValSumP 3 c x t ≤ (3 : ℝ) ^ t)).card : ℝ) ≤
        ((dyadicOddShell M).card : ℝ) / β := fun β hβ =>
    oddShell_upward_ratio_lundberg hc hM1 (by linarith) (by
      calc (3 : ℝ) ^ K ≤ 1 * (2 : ℝ) ^ (M - 1) := by linarith
        _ ≤ β * (2 : ℝ) ^ (M - 1) := mul_le_mul_of_nonneg_right hβ (by positivity))
  have horb : ∀ μ : ℝ, 2 ≤ μ →
      (((dyadicOddShell M).filter
        (fun x : ℕ => ∃ t ≤ K, μ * (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ))).card : ℝ) ≤
        2 * ((dyadicOddShell M).card : ℝ) / μ := fun μ hμ => by
    have hsub : (dyadicOddShell M).filter
          (fun x : ℕ => ∃ t ≤ K, μ * (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ)) ⊆
        (dyadicOddShell M).filter
          (fun x : ℕ => ∃ t ≤ K, (μ / 2) * (2 : ℝ) ^ syrValSumP 3 c x t ≤ (3 : ℝ) ^ t) := by
      intro x hx
      obtain ⟨hx_sh, t, htK, hge⟩ := Finset.mem_filter.mp hx
      have hmem := Finset.mem_filter.mp hx_sh
      have hx_pos : (0 : ℝ) < (x : ℝ) := by
        exact_mod_cast le_trans (Nat.one_le_pow M 2 (by decide)) (Finset.mem_Ico.mp hmem.1).1
      have haff : (2 : ℝ) ^ syrValSumP 3 c x t * ((syrOddStepP 3 c)^[t] x : ℝ) =
          (3 : ℝ) ^ t * (x : ℝ) + (syrTupleCP 3 c x t : ℝ) := by
        exact_mod_cast syr_affine_identity_general_p 3 c t x (by decide) hc hmem.2
      have hcarry := p3_carry_le_x_on_shell hc hM (le_trans htK hK) hx_sh
      have hEq : ((syrOddStepP 3 c)^[t] x : ℝ) =
          (x : ℝ) * ((3 : ℝ) ^ t / (2 : ℝ) ^ syrValSumP 3 c x t) +
          (syrTupleCP 3 c x t : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x t := by
        field_simp [(by positivity : (2 : ℝ) ^ syrValSumP 3 c x t ≠ 0)]; linarith
      have h1 : (μ / 2) * (x : ℝ) ≤ (x : ℝ) * ((3 : ℝ) ^ t / (2 : ℝ) ^ syrValSumP 3 c x t) := by nlinarith
      exact Finset.mem_filter.mpr ⟨hx_sh, t, htK, (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ syrValSumP 3 c x t)).mp (by nlinarith)⟩
    calc _ ≤ (((dyadicOddShell M).filter (fun x => ∃ t ≤ K, (μ / 2) * (2 : ℝ) ^ syrValSumP 3 c x t ≤ (3 : ℝ) ^ t)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ ((dyadicOddShell M).card : ℝ) / (μ / 2) := hpure (μ / 2) (by linarith)
      _ = 2 * ((dyadicOddShell M).card : ℝ) / μ := by field_simp [show μ ≠ 0 by linarith]
  refine ⟨hpure lam, horb lam, fun ε hε h2ε => ?_⟩
  set μ := (2 : ℝ) ^ (ε * (M : ℝ))
  have hsub : (dyadicOddShell M).filter (fun x : ℕ => ∃ t ≤ K, (x : ℝ) ^ (1 + ε) ≤ ((syrOddStepP 3 c)^[t] x : ℝ)) ⊆
      (dyadicOddShell M).filter (fun x : ℕ => ∃ t ≤ K, μ * (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ)) := fun x hx => by
    obtain ⟨hx_sh, t, htK, hge⟩ := Finset.mem_filter.mp hx
    have hxlo := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx_sh).1).1
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast le_trans (Nat.one_le_pow M 2 (by decide)) hxlo
    have hμ_le : μ ≤ (x : ℝ) ^ ε := le_trans (by rw [← Real.rpow_natCast (2 : ℝ) M, ← Real.rpow_mul (by norm_num), mul_comm] : μ ≤ ((2 : ℝ) ^ M) ^ ε) (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hxlo) hε.le)
    refine Finset.mem_filter.mpr ⟨hx_sh, t, htK, le_trans ?_ hge⟩
    rw [Real.rpow_add hx_pos, Real.rpow_one, mul_comm (x : ℝ)]; exact mul_le_mul_of_nonneg_right hμ_le hx_pos.le
  calc _ ≤ 2 * ((dyadicOddShell M).card : ℝ) / μ := le_trans (by exact_mod_cast Finset.card_le_card hsub) (horb μ h2ε)
    _ = 2 * ((dyadicOddShell M).card : ℝ) * (2 : ℝ) ^ (-ε * (M : ℝ)) := by dsimp [μ]; rw [neg_mul, Real.rpow_neg (by norm_num), div_eq_mul_inv]

/-! ## 2. Sharp `L^r` Phase Transition at `r = 1` for `3x + c` -/

/-- Maximum orbit ratio `max_{0 ≤ t ≤ K} T_{3,c}^t(x) / x` for odd `x`. -/
noncomputable def maxOrbitRatio (c K x : ℕ) : ℝ :=
  (((Finset.range (K + 1)).sup' (by simp) (fun t => (syrOddStepP 3 c)^[t] x) : ℕ) : ℝ) / (x : ℝ)

private lemma maxOrbitRatio_ge_ratio {c K x t : ℕ} (hc : c % 2 = 1) (hx : x % 2 = 1)
    (hx_pos : 0 < x) (ht : t ≤ K) :
    (3 : ℝ) ^ t / (2 : ℝ) ^ syrValSumP 3 c x t ≤ maxOrbitRatio c K x := by
  have h1 : (syrOddStepP 3 c)^[t] x ≤
      (Finset.range (K + 1)).sup' (by simp) (fun j => (syrOddStepP 3 c)^[j] x) :=
    Finset.le_sup' (fun j => (syrOddStepP 3 c)^[j] x) (Finset.mem_range.mpr (by omega))
  have haff : (2 : ℝ) ^ syrValSumP 3 c x t * ((syrOddStepP 3 c)^[t] x : ℝ) =
      (3 : ℝ) ^ t * (x : ℝ) + (syrTupleCP 3 c x t : ℝ) := by
    exact_mod_cast syr_affine_identity_general_p 3 c t x (by decide) hc hx
  have h2 : (3 : ℝ) ^ t / (2 : ℝ) ^ syrValSumP 3 c x t ≤ ((syrOddStepP 3 c)^[t] x : ℝ) / (x : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hx_pos)]
    linarith [Nat.cast_nonneg (α := ℝ) (syrTupleCP 3 c x t)]
  exact le_trans h2 (div_le_div_of_nonneg_right (Nat.cast_le.mpr h1) (by positivity))

/-- Sharp `L^r` phase transition at `r = 1` for `3x + c` maximum excursions:
uniform-in-`M` bound for `0 < r < 1`, exact `Ω(√m_*)` telescoping lower bound at `r = 1`
(plus `θ_+(3) = 1` optimality), and exponential divergence for `r > 1`. -/
theorem three_x_c_max_excursion_lr_phase_transition {c M K : ℕ} (hc : c % 2 = 1) :
    (max 13 (2 * Nat.log 2 c + 6) ≤ M → K ≤ M / 2 + 1 →
      ∀ r : ℝ, 0 < r → r < 1 →
      (∑ x ∈ dyadicOddShell M, maxOrbitRatio c K x ^ r) / ((dyadicOddShell M).card : ℝ) ≤
        (2 : ℝ) ^ r + (2 : ℝ) ^ (2 * r) / (1 - (2 : ℝ) ^ (r - 1))) ∧
    (∀ m_star : ℕ, 1 ≤ m_star → 4 * m_star + 1 ≤ M → 3 * m_star ≤ K →
      1 + (33 : ℝ) / 256 * ∑ m ∈ Finset.Icc 1 m_star, (Real.sqrt (m : ℝ))⁻¹ ≤
        (∑ x ∈ dyadicOddShell M, maxOrbitRatio c K x) / ((dyadicOddShell M).card : ℝ) ∧
      1 + (33 : ℝ) / 256 * Real.sqrt (m_star : ℝ) ≤
        (∑ x ∈ dyadicOddShell M, maxOrbitRatio c K x) / ((dyadicOddShell M).card : ℝ)) ∧
    (∀ m_star : ℕ, 1 ≤ m_star → 4 * m_star + 1 ≤ M → 3 * m_star ≤ K →
      ∀ r : ℝ, 1 < r →
      (81 : ℝ) / (256 * Real.sqrt (m_star : ℝ)) * ((27 : ℝ) / 16) ^ ((r - 1) * (m_star : ℝ)) ≤
        (∑ x ∈ dyadicOddShell M, maxOrbitRatio c K x ^ r) / ((dyadicOddShell M).card : ℝ)) ∧
    (∀ C θ : ℝ, 0 < C → 1 < θ →
      ∃ M' K' lam : ℕ, 1 ≤ lam ∧ max 13 (2 * Nat.log 2 c + 6) ≤ M' ∧ K' ≤ M' / 2 + 1 ∧
        C * ((lam : ℝ) ^ (-θ)) <
          (((dyadicOddShell M').filter
            (fun x : ℕ => ∃ t ≤ K', (lam : ℝ) * (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ))).card : ℝ) /
            ((dyadicOddShell M').card : ℝ)) := by
  have hM_card_pos : ∀ M' : ℕ, 1 ≤ M' → (0 : ℝ) < ((dyadicOddShell M').card : ℝ) := fun M' hM' => by
    exact_mod_cast Finset.card_pos.mpr (dyadicOddShell_nonempty hM')
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Subcritical 0 < r < 1 uniform dyadic bound
    intro hM hK r hr0 hr1
    have hM1 : 1 ≤ M := by omega
    set S := dyadicOddShell M
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := hM_card_pos M hM1
    set B := S.sup' (dyadicOddShell_nonempty hM1) (fun x => Nat.log 2 (Nat.ceil (maxOrbitRatio c K x)) + 1)
    have hpt : ∀ x ∈ S, maxOrbitRatio c K x ^ r ≤
        (2 : ℝ) ^ r + ∑ k ∈ Finset.Icc 1 B,
          if (2 : ℝ) ^ k ≤ maxOrbitRatio c K x then ((2 : ℝ) ^ (k + 1)) ^ r else 0 := by
      intro x hx
      have hnn : 0 ≤ maxOrbitRatio c K x := by
        unfold maxOrbitRatio; positivity
      by_cases hlt2 : maxOrbitRatio c K x < 2
      · have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 B,
            if (2 : ℝ) ^ k ≤ maxOrbitRatio c K x then ((2 : ℝ) ^ (k + 1)) ^ r else 0 :=
          Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
        linarith [Real.rpow_le_rpow hnn hlt2.le hr0.le]
      · push Not at hlt2
        set k0 := Nat.log 2 (Nat.floor (maxOrbitRatio c K x))
        have hfl_ge2 : 2 ≤ Nat.floor (maxOrbitRatio c K x) := Nat.le_floor hlt2
        have hk0_ge1 : 1 ≤ k0 := Nat.le_log_of_pow_le (by decide) (by omega)
        have hk0_leB : k0 ≤ B := by
          have h1 : k0 ≤ Nat.log 2 (Nat.ceil (maxOrbitRatio c K x)) + 1 :=
            le_trans (Nat.log_mono_right (Nat.floor_le_ceil _)) (Nat.le_succ _)
          exact le_trans h1 (Finset.le_sup' (fun y => Nat.log 2 (Nat.ceil (maxOrbitRatio c K y)) + 1) hx)
        have h2k_le : (2 : ℝ) ^ k0 ≤ maxOrbitRatio c K x := by
          have := Nat.pow_log_le_self 2 (by omega : Nat.floor (maxOrbitRatio c K x) ≠ 0)
          exact le_trans (by exact_mod_cast this) (Nat.floor_le hnn)
        have hlt_2k1 : maxOrbitRatio c K x < (2 : ℝ) ^ (k0 + 1) := by
          have hpow := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.floor (maxOrbitRatio c K x))
          have hfl_lt : maxOrbitRatio c K x < (Nat.floor (maxOrbitRatio c K x) : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have hnat_le : Nat.floor (maxOrbitRatio c K x) + 1 ≤ 2 ^ (k0 + 1) := hpow
          exact lt_of_lt_of_le hfl_lt (by exact_mod_cast hnat_le)
        have hsingle : ((2 : ℝ) ^ (k0 + 1)) ^ r ≤
            ∑ k ∈ Finset.Icc 1 B,
              if (2 : ℝ) ^ k ≤ maxOrbitRatio c K x then ((2 : ℝ) ^ (k + 1)) ^ r else 0 := by
          have hterm := Finset.single_le_sum (s := Finset.Icc 1 B)
            (f := fun k => if (2 : ℝ) ^ k ≤ maxOrbitRatio c K x then ((2 : ℝ) ^ (k + 1)) ^ r else 0)
            (fun k _ => by split_ifs <;> positivity) (Finset.mem_Icc.mpr ⟨hk0_ge1, hk0_leB⟩)
          simpa [h2k_le] using hterm
        linarith [Real.rpow_le_rpow hnn hlt_2k1.le hr0.le,
          Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) r]
    have hsum_le := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm] at hsum_le
    have htail_k : ∀ k ∈ Finset.Icc 1 B,
        (∑ x ∈ S, if (2 : ℝ) ^ k ≤ maxOrbitRatio c K x then ((2 : ℝ) ^ (k + 1)) ^ r else 0) ≤
          (S.card : ℝ) * (2 : ℝ) ^ (2 * r) * ((2 : ℝ) ^ (r - 1)) ^ (k - 1) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hcard_eq : (∑ x ∈ S, if (2 : ℝ) ^ k ≤ maxOrbitRatio c K x then ((2 : ℝ) ^ (k + 1)) ^ r else 0) =
          ((S.filter (fun x => (2 : ℝ) ^ k ≤ maxOrbitRatio c K x)).card : ℝ) * ((2 : ℝ) ^ (k + 1)) ^ r := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [hcard_eq]
      have hsub_k : S.filter (fun x : ℕ => (2 : ℝ) ^ k ≤ maxOrbitRatio c K x) ⊆
          S.filter (fun x : ℕ => ∃ t ≤ K, (2 : ℝ) ^ k * (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ)) := by
        intro x hx
        obtain ⟨hxS, hge⟩ := Finset.mem_filter.mp hx
        have hx_pos : (0 : ℝ) < (x : ℝ) := by
          exact_mod_cast le_trans (Nat.one_le_pow M 2 (by decide)) (Finset.mem_Ico.mp (Finset.mem_filter.mp hxS).1).1
        unfold maxOrbitRatio at hge
        have hsup_ge : (2 : ℝ) ^ k * (x : ℝ) ≤
            (((Finset.range (K + 1)).sup' (by simp) (fun t => (syrOddStepP 3 c)^[t] x) : ℕ) : ℝ) :=
          (le_div_iff₀ hx_pos).mp hge
        obtain ⟨t, ht_mem, ht_eq⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (K + 1))
          (by simp) (fun t => (syrOddStepP 3 c)^[t] x)
        refine Finset.mem_filter.mpr ⟨hxS, t, by have := Finset.mem_range.mp ht_mem; omega, ?_⟩
        rw [ht_eq] at hsup_ge; exact hsup_ge
      have htail := (three_x_c_lundberg_max_excursion_tail (c := c) (M := M) (K := K) (lam := (2 : ℝ) ^ k) hc hM hK).2.1
        (by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk1)
      have hcard_k := le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub_k)) htail
      have hpow_alg : 2 * (S.card : ℝ) / (2 : ℝ) ^ k * ((2 : ℝ) ^ (k + 1)) ^ r =
          (S.card : ℝ) * (2 : ℝ) ^ (2 * r) * ((2 : ℝ) ^ (r - 1)) ^ (k - 1) := by
        rw [← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_natCast ((2 : ℝ) ^ (r - 1)) (k - 1),
          ← Real.rpow_mul (by norm_num),
          show (2 : ℝ) * (S.card : ℝ) / (2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * r) =
            (S.card : ℝ) * ((2 : ℝ) ^ (1 : ℝ) * ((2 : ℝ) ^ (k : ℝ))⁻¹ *
              (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * r)) by rw [Real.rpow_one]; ring,
          mul_assoc (S.card : ℝ), ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num),
          ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 2; rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hk1, Nat.cast_one]; ring
      exact le_trans (mul_le_mul_of_nonneg_right hcard_k (by positivity)) hpow_alg.le
    have hgeom_q : ∑ k ∈ Finset.Icc 1 B, ((2 : ℝ) ^ (r - 1)) ^ (k - 1) ≤ 1 / (1 - (2 : ℝ) ^ (r - 1)) := by
      set q := (2 : ℝ) ^ (r - 1)
      have hq1 : q < 1 := by simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : r - 1 < 0)
      have hshift : ∑ k ∈ Finset.Icc 1 B, q ^ (k - 1) = ∑ j ∈ Finset.range B, q ^ j := Finset.sum_bij (fun k _ => k - 1)
        (fun k hk => by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega) (fun k1 h1 k2 h2 _ => by simp only [Finset.mem_Icc] at h1 h2; omega)
        (fun j hj => ⟨j + 1, by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega, by omega⟩) (fun _ _ => rfl)
      rw [hshift, geom_sum_eq hq1.ne, ← (show (1 - q ^ B) / (1 - q) = (q ^ B - 1) / (q - 1) by field_simp [show 1 - q ≠ 0 by linarith, show q - 1 ≠ 0 by linarith]; ring)]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (by positivity : 0 ≤ q) B]) (by linarith)
    have htotal : ∑ x ∈ S, maxOrbitRatio c K x ^ r ≤ (S.card : ℝ) * ((2 : ℝ) ^ r + (2 : ℝ) ^ (2 * r) / (1 - (2 : ℝ) ^ (r - 1))) := by
      have hs1 := Finset.sum_le_sum htail_k; rw [← Finset.mul_sum] at hs1
      have hs2 := mul_le_mul_of_nonneg_left hgeom_q (by positivity : (0 : ℝ) ≤ (S.card : ℝ) * (2 : ℝ) ^ (2 * r))
      have heq_r : (S.card : ℝ) * (2 : ℝ) ^ (2 * r) * (1 / (1 - (2 : ℝ) ^ (r - 1))) = (S.card : ℝ) * ((2 : ℝ) ^ (2 * r) / (1 - (2 : ℝ) ^ (r - 1))) := by ring
      linarith
    exact (div_le_iff₀ hS_pos).mpr (by linarith)
  · -- Critical r = 1 telescoping lower bound
    intro m_star hm1 hM hK
    have hM1 : 1 ≤ M := by omega
    set S := dyadicOddShell M
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := hM_card_pos M hM1
    let lam_m : ℕ → ℝ := fun m => ((27 : ℝ) / 16) ^ m
    let A : ℕ → Finset ℕ := fun m => S.filter (fun x => lam_m m ≤ maxOrbitRatio c K x)
    have hA_mono : ∀ m : ℕ, A (m + 1) ⊆ A m := fun m x hx => by
      obtain ⟨hxS, hge⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hxS, le_trans ?_ hge⟩
      dsimp [lam_m]; exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)
    have hA_zero : A 0 = S := Finset.filter_eq_self.mpr fun x hx => by
      have hx_pos : 0 < x := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2))
        (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).1
      simpa [lam_m, syrValSumP] using
        maxOrbitRatio_ge_ratio (c := c) (K := K) (t := 0) hc (Finset.mem_filter.mp hx).2 hx_pos (Nat.zero_le K)
    have htelescope : (S.card : ℝ) + ∑ m ∈ Finset.Icc 1 m_star, (lam_m m - lam_m (m - 1)) * ((A m).card : ℝ) ≤
        ∑ x ∈ S, maxOrbitRatio c K x := by
      have hind : ∀ n : ℕ, (S.card : ℝ) + ∑ m ∈ Finset.Icc 1 n, (lam_m m - lam_m (m - 1)) * ((A m).card : ℝ) =
          ∑ x ∈ S, (1 + ∑ m ∈ Finset.Icc 1 n, if x ∈ A m then lam_m m - lam_m (m - 1) else 0) := by
        intro n
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          show S.filter (fun x => x ∈ A m) = A m by
            ext x; simp only [A, Finset.mem_filter]; tauto, mul_comm]
      rw [hind m_star]
      refine Finset.sum_le_sum fun x hx => ?_
      have hx_ge1 : (1 : ℝ) ≤ maxOrbitRatio c K x := by
        have hx_mem : x ∈ A 0 := hA_zero.symm ▸ hx
        simpa [lam_m] using (Finset.mem_filter.mp hx_mem).2
      have htel_x : ∀ n : ℕ, 1 + ∑ m ∈ Finset.Icc 1 n, (if x ∈ A m then lam_m m - lam_m (m - 1) else 0) ≤ maxOrbitRatio c K x := fun n => by
        induction n with
        | zero => simpa using hx_ge1
        | succ n ih =>
            rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
            by_cases hmem : x ∈ A (n + 1)
            · have hall : ∀ m ∈ Finset.Icc 1 n, x ∈ A m := fun m hm => by
                have hd : ∀ d : ℕ, x ∈ A (m + d) → x ∈ A m := fun d => by induction d with | zero => exact id | succ d ihd => exact fun h => ihd (hA_mono _ h)
                exact hd (n + 1 - m) (by rw [show m + (n + 1 - m) = n + 1 by have := (Finset.mem_Icc.mp hm).2; omega]; exact hmem)
              have htel_id : ∀ j : ℕ, 1 + ∑ m ∈ Finset.Icc 1 j, (lam_m m - lam_m (m - 1)) = lam_m j := fun j => by
                induction j with
                | zero => simp [lam_m]
                | succ j ihj => rw [show Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) by ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp), Nat.add_sub_cancel]; linarith
              have heq_sum := (Finset.sum_congr rfl fun m hm => by simp [hall m hm] : ∑ m ∈ Finset.Icc 1 n, (if x ∈ A m then lam_m m - lam_m (m - 1) else 0) = ∑ m ∈ Finset.Icc 1 n, (lam_m m - lam_m (m - 1)))
              simp only [hmem, ↓reduceIte, Nat.add_sub_cancel]; linarith [htel_id n, (Finset.mem_filter.mp hmem).2]
            · simp only [hmem, ↓reduceIte, zero_add]; exact ih
      exact htel_x m_star
    have hAm_lb : ∀ m ∈ Finset.Icc 1 m_star,
        (33 : ℝ) / 256 * (Real.sqrt (m : ℝ))⁻¹ ≤
          (lam_m m - lam_m (m - 1)) * (((A m).card : ℝ) / (S.card : ℝ)) := fun m hm => by
      obtain ⟨h1, hle⟩ := Finset.mem_Icc.mp hm
      have hsub_m : S.filter (fun x => syrValSumP 3 c x (3 * m) = 4 * m) ⊆ A m := fun x hx => by
        obtain ⟨hxS, hSm⟩ := Finset.mem_filter.mp hx
        have hxlo := (Finset.mem_Ico.mp (Finset.mem_filter.mp hxS).1).1
        have hx_pos : 0 < x := lt_of_lt_of_le (Nat.one_le_pow M 2 (by decide)) hxlo
        refine Finset.mem_filter.mpr ⟨hxS, ?_⟩
        have hr := maxOrbitRatio_ge_ratio (c := c) (K := K) (t := 3 * m) hc
          (Finset.mem_filter.mp hxS).2 hx_pos (by omega)
        rw [hSm] at hr
        have heq_l : (3 : ℝ) ^ (3 * m) / (2 : ℝ) ^ (4 * m) = lam_m m := by
          dsimp [lam_m]; rw [pow_mul, pow_mul, ← div_pow]; norm_num
        linarith
      have hprob := oddShell_sharp_event_lower (c := c) (M := M) (m := m) hc h1 (by omega)
      have hprob_A : (81 : ℝ) / (256 * Real.sqrt (m : ℝ)) * ((16 : ℝ) / 27) ^ m ≤
          ((A m).card : ℝ) / (S.card : ℝ) :=
        le_trans hprob (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_m) hS_pos.le)
      have hdiff_eq : lam_m m - lam_m (m - 1) = (11 : ℝ) / 27 * lam_m m := by
        have hstep : lam_m m = lam_m (m - 1) * (27 / 16) := by
          dsimp [lam_m]; conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        rw [hstep]; ring
      have hprod_id : lam_m m * ((16 : ℝ) / 27) ^ m = 1 := by
        dsimp [lam_m]; rw [← mul_pow]; norm_num
      have hnn : 0 ≤ lam_m m - lam_m (m - 1) := by rw [hdiff_eq]; dsimp [lam_m]; positivity
      calc (33 : ℝ) / 256 * (Real.sqrt (m : ℝ))⁻¹
          = (11 : ℝ) / 27 * ((81 : ℝ) / (256 * Real.sqrt (m : ℝ))) := by ring
        _ = ((11 : ℝ) / 27 * lam_m m) * ((81 : ℝ) / (256 * Real.sqrt (m : ℝ)) * ((16 : ℝ) / 27) ^ m) := by
              rw [show ((11 : ℝ) / 27 * lam_m m) * ((81 : ℝ) / (256 * Real.sqrt (m : ℝ)) * ((16 : ℝ) / 27) ^ m) =
                (11 : ℝ) / 27 * (lam_m m * ((16 : ℝ) / 27) ^ m) * ((81 : ℝ) / (256 * Real.sqrt (m : ℝ))) by ring,
                hprod_id]; ring
        _ = (lam_m m - lam_m (m - 1)) * ((81 : ℝ) / (256 * Real.sqrt (m : ℝ)) * ((16 : ℝ) / 27) ^ m) := by
              rw [hdiff_eq]
        _ ≤ (lam_m m - lam_m (m - 1)) * (((A m).card : ℝ) / (S.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hprob_A hnn
    have hmain : 1 + (33 : ℝ) / 256 * ∑ m ∈ Finset.Icc 1 m_star, (Real.sqrt (m : ℝ))⁻¹ ≤
        (∑ x ∈ S, maxOrbitRatio c K x) / (S.card : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right htelescope hS_pos.le
      rw [add_div, div_self hS_pos.ne', Finset.sum_div] at hdiv
      have hs := Finset.sum_le_sum hAm_lb
      rw [← Finset.mul_sum] at hs
      have heq_rhs : ∑ i ∈ Finset.Icc 1 m_star, (lam_m i - lam_m (i - 1)) * ((A i).card : ℝ) / (S.card : ℝ) =
          ∑ i ∈ Finset.Icc 1 m_star, (lam_m i - lam_m (i - 1)) * (((A i).card : ℝ) / (S.card : ℝ)) :=
        Finset.sum_congr rfl fun m _ => by ring
      rw [heq_rhs] at hdiv
      linarith
    have hsqrt_sum : Real.sqrt (m_star : ℝ) ≤ ∑ m ∈ Finset.Icc 1 m_star, (Real.sqrt (m : ℝ))⁻¹ := by
      have h1 : ∑ _m ∈ Finset.Icc 1 m_star, (Real.sqrt (m_star : ℝ))⁻¹ ≤
          ∑ m ∈ Finset.Icc 1 m_star, (Real.sqrt (m : ℝ))⁻¹ := Finset.sum_le_sum fun m hm => by
        obtain ⟨hm1', hle'⟩ := Finset.mem_Icc.mp hm
        exact inv_anti₀ (Real.sqrt_pos.mpr (by exact_mod_cast hm1'))
          (Real.sqrt_le_sqrt (by exact_mod_cast hle'))
      rw [Finset.sum_const, Nat.card_Icc, show m_star + 1 - 1 = m_star by omega, nsmul_eq_mul] at h1
      have hm_pos : (0 : ℝ) < (m_star : ℝ) := by exact_mod_cast hm1
      have hsq_eq : (m_star : ℝ) * (Real.sqrt (m_star : ℝ))⁻¹ = Real.sqrt (m_star : ℝ) := by
        field_simp [(Real.sqrt_pos.mpr hm_pos).ne']
        exact (Real.sq_sqrt hm_pos.le).symm
      linarith
    exact ⟨hmain, by linarith⟩
  · -- Supercritical r > 1 exponential divergence
    intro m_star hm1 hM hK r hr1
    have hM1 : 1 ≤ M := by omega
    set S := dyadicOddShell M
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := hM_card_pos M hM1
    set Em := S.filter (fun x => syrValSumP 3 c x (3 * m_star) = 4 * m_star)
    set lam_s : ℝ := ((27 : ℝ) / 16) ^ m_star
    have hsum_ge : (Em.card : ℝ) * lam_s ^ r ≤ ∑ x ∈ S, maxOrbitRatio c K x ^ r := by
      calc (Em.card : ℝ) * lam_s ^ r = ∑ _x ∈ Em, lam_s ^ r := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ Em, maxOrbitRatio c K x ^ r := Finset.sum_le_sum fun x hx => by
              obtain ⟨hxS, hSm⟩ := Finset.mem_filter.mp hx
              have hx_pos : 0 < x := lt_of_lt_of_le (Nat.one_le_pow M 2 (by decide))
                (Finset.mem_Ico.mp (Finset.mem_filter.mp hxS).1).1
              have hge := maxOrbitRatio_ge_ratio (c := c) (K := K) (t := 3 * m_star) hc
                (Finset.mem_filter.mp hxS).2 hx_pos hK
              rw [hSm] at hge
              have heq_l : (3 : ℝ) ^ (3 * m_star) / (2 : ℝ) ^ (4 * m_star) = lam_s := by
                dsimp [lam_s]; rw [pow_mul, pow_mul, ← div_pow]; norm_num
              exact Real.rpow_le_rpow (by positivity) (heq_l ▸ hge) (by linarith)
        _ ≤ ∑ x ∈ S, maxOrbitRatio c K x ^ r :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
                unfold maxOrbitRatio; positivity
    have hprob := oddShell_sharp_event_lower (c := c) (M := M) (m := m_star) hc hm1 hM
    have hpow_alg : ((16 : ℝ) / 27) ^ m_star * lam_s ^ r = ((27 : ℝ) / 16) ^ ((r - 1) * (m_star : ℝ)) := by
      dsimp [lam_s]
      rw [← Real.rpow_natCast ((16 : ℝ) / 27) m_star, ← Real.rpow_natCast ((27 : ℝ) / 16) m_star,
        ← Real.rpow_mul (by norm_num),
        show (16 : ℝ) / 27 = ((27 : ℝ) / 16)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; ring
    have hdiv := div_le_div_of_nonneg_right hsum_ge hS_pos.le
    calc (81 : ℝ) / (256 * Real.sqrt (m_star : ℝ)) * ((27 : ℝ) / 16) ^ ((r - 1) * (m_star : ℝ))
        = ((81 : ℝ) / (256 * Real.sqrt (m_star : ℝ)) * ((16 : ℝ) / 27) ^ m_star) * lam_s ^ r := by
            rw [mul_assoc, hpow_alg]
      _ ≤ ((Em.card : ℝ) / (S.card : ℝ)) * lam_s ^ r :=
            mul_le_mul_of_nonneg_right hprob (by positivity)
      _ = (Em.card : ℝ) * lam_s ^ r / (S.card : ℝ) := by ring
      _ ≤ (∑ x ∈ S, maxOrbitRatio c K x ^ r) / (S.card : ℝ) := hdiv
  · -- Optimality of theta_+(3) = 1: no theta > 1 holds uniformly
    intro C θ hC hθ
    have hgap : 0 < (θ - 1) * Real.log (27 / 16) :=
      mul_pos (by linarith) (Real.log_pos (by norm_num))
    set g := (θ - 1) * Real.log (27 / 16)
    obtain ⟨m, hm⟩ := exists_nat_gt (max 4 ((2 : ℝ) ^ θ * (256 * C / 81) * 2 / g ^ 2 + 2) ^ 2)
    have hsqrt_gt : max 4 ((2 : ℝ) ^ θ * (256 * C / 81) * 2 / g ^ 2 + 2) < Real.sqrt (m : ℝ) := by
      have hnn : 0 ≤ max 4 ((2 : ℝ) ^ θ * (256 * C / 81) * 2 / g ^ 2 + 2) :=
        le_trans (by norm_num) (le_max_left _ _)
      have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
      have hrt_nn : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
      nlinarith
    have hm1 : 1 ≤ m := by
      have : (4 : ℝ) < Real.sqrt (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hsqrt_gt
      have : (16 : ℝ) < (m : ℝ) := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)]
      have hlt : 1 < m := by exact_mod_cast (by linarith : (1 : ℝ) < (m : ℝ))
      omega
    have hM0_le : max 13 (2 * Nat.log 2 c + 6) ≤ max (max 13 (2 * Nat.log 2 c + 6)) (6 * m + 1) :=
      le_max_left _ _
    set M' := max (max 13 (2 * Nat.log 2 c + 6)) (6 * m + 1)
    set K' := 3 * m
    set lam := Nat.floor (((27 : ℝ) / 16) ^ m)
    have hlam_ge1 : 1 ≤ lam := Nat.le_floor (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 27 / 16))
    have hlam_le : (lam : ℝ) ≤ ((27 : ℝ) / 16) ^ m := Nat.floor_le (by positivity)
    have hlam_gt : ((27 : ℝ) / 16) ^ m / 2 < (lam : ℝ) := by
      have h1 : ((27 : ℝ) / 16) ^ m < (lam : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (2 : ℝ) ≤ ((27 : ℝ) / 16) ^ m := by
        have hm2 : 2 ≤ m := by
          have : (4 : ℝ) < Real.sqrt (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hsqrt_gt
          have : (16 : ℝ) < (m : ℝ) := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)]
          have hlt : 2 < m := by exact_mod_cast (by linarith : (2 : ℝ) < (m : ℝ))
          omega
        exact le_trans (by norm_num : (2 : ℝ) ≤ ((27 : ℝ) / 16) ^ 2)
          (pow_le_pow_right₀ (by norm_num) hm2)
      linarith
    have hK'_le : K' ≤ M' / 2 + 1 := by
      have : 6 * m + 1 ≤ M' := le_max_right _ _
      omega
    have hsub_lam : (dyadicOddShell M').filter (fun x : ℕ => syrValSumP 3 c x (3 * m) = 4 * m) ⊆
        (dyadicOddShell M').filter (fun x : ℕ => ∃ t ≤ K', (lam : ℝ) * (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ)) := by
      intro x hx
      obtain ⟨hxS, hSm⟩ := Finset.mem_filter.mp hx
      have hmem := Finset.mem_filter.mp hxS
      refine Finset.mem_filter.mpr ⟨hxS, 3 * m, le_rfl, ?_⟩
      have haff : (2 : ℝ) ^ syrValSumP 3 c x (3 * m) * ((syrOddStepP 3 c)^[3 * m] x : ℝ) =
          (3 : ℝ) ^ (3 * m) * (x : ℝ) + (syrTupleCP 3 c x (3 * m) : ℝ) := by
        exact_mod_cast syr_affine_identity_general_p 3 c (3 * m) x (by decide) hc hmem.2
      rw [hSm] at haff
      have hrat : ((27 : ℝ) / 16) ^ m * (x : ℝ) ≤ ((syrOddStepP 3 c)^[3 * m] x : ℝ) := by
        have h24 : (2 : ℝ) ^ (4 * m) = (16 : ℝ) ^ m := by rw [pow_mul]; norm_num
        have h33 : (3 : ℝ) ^ (3 * m) = (27 : ℝ) ^ m := by rw [pow_mul]; norm_num
        rw [h24, h33] at haff
        rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) (syrTupleCP 3 c x (3 * m))]
      exact le_trans (mul_le_mul_of_nonneg_right hlam_le (Nat.cast_nonneg x)) hrat
    have hprob := le_trans (oddShell_sharp_event_lower (c := c) (M := M') (m := m) hc hm1 (by
        have : 6 * m + 1 ≤ M' := le_max_right _ _; omega))
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub_lam))
        (hM_card_pos M' (by omega)).le)
    have hstrict : C * (lam : ℝ) ^ (-θ) <
        (81 : ℝ) / (256 * Real.sqrt (m : ℝ)) * ((16 : ℝ) / 27) ^ m := by
      have hlam_pow : (lam : ℝ) ^ (-θ) < (2 : ℝ) ^ θ * ((27 : ℝ) / 16) ^ (-θ * (m : ℝ)) := by
        have h1 := Real.rpow_lt_rpow_of_neg (by positivity) hlam_gt (by linarith : -θ < 0)
        calc (lam : ℝ) ^ (-θ) < (((27 : ℝ) / 16) ^ m / 2) ^ (-θ) := h1
          _ = (2 : ℝ) ^ θ * ((27 : ℝ) / 16) ^ (-θ * (m : ℝ)) := by
                rw [Real.div_rpow (by positivity) (by norm_num),
                  ← Real.rpow_natCast ((27 : ℝ) / 16) m, ← Real.rpow_mul (by norm_num),
                  Real.rpow_neg (by norm_num), div_inv_eq_mul]; ring
      have h1627 : ((16 : ℝ) / 27) ^ m = ((27 : ℝ) / 16) ^ (-(m : ℝ)) := by
        rw [← Real.rpow_natCast, show (16 : ℝ) / 27 = ((27 : ℝ) / 16)⁻¹ by norm_num,
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      have hratio_exp : Real.exp (g * (m : ℝ)) =
          ((27 : ℝ) / 16) ^ (-(m : ℝ)) / ((27 : ℝ) / 16) ^ (-θ * (m : ℝ)) := by
        rw [← Real.rpow_sub (by norm_num), Real.rpow_def_of_pos (by norm_num)]
        congr 1; dsimp [g]; ring
      have hexp_lb : (g * (m : ℝ)) ^ 2 / 2 ≤ Real.exp (g * (m : ℝ)) := by
        have := Real.sum_le_exp_of_nonneg (x := g * (m : ℝ)) (by positivity) 3
        norm_num [Finset.sum_range_succ, Nat.factorial] at this
        nlinarith [mul_nonneg hgap.le (Nat.cast_nonneg (α := ℝ) m)]
      have hm_large : (2 : ℝ) ^ θ * (256 * C / 81) * Real.sqrt (m : ℝ) < Real.exp (g * (m : ℝ)) := by
        have hs_lt : (2 : ℝ) ^ θ * (256 * C / 81) * 2 / g ^ 2 < Real.sqrt (m : ℝ) := by
          have := lt_of_le_of_lt (le_max_right (4 : ℝ) ((2 : ℝ) ^ θ * (256 * C / 81) * 2 / g ^ 2 + 2)) hsqrt_gt
          linarith
        have hmul := mul_lt_mul_of_pos_right hs_lt (show 0 < g ^ 2 / 2 * Real.sqrt (m : ℝ) by positivity)
        have hl : (2 : ℝ) ^ θ * (256 * C / 81) * 2 / g ^ 2 * (g ^ 2 / 2 * Real.sqrt (m : ℝ)) =
            (2 : ℝ) ^ θ * (256 * C / 81) * Real.sqrt (m : ℝ) := by
          field_simp [hgap.ne']
        have hr : Real.sqrt (m : ℝ) * (g ^ 2 / 2 * Real.sqrt (m : ℝ)) ≤ (g * (m : ℝ)) ^ 2 / 2 := by
          have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)
          have h1 : Real.sqrt (m : ℝ) * (g ^ 2 / 2 * Real.sqrt (m : ℝ)) = g ^ 2 / 2 * (m : ℝ) := by
            calc _ = g ^ 2 / 2 * (Real.sqrt (m : ℝ) ^ 2) := by ring
              _ = g ^ 2 / 2 * (m : ℝ) := by rw [hsq]
          rw [h1]; nlinarith [sq_nonneg g, show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm1]
        linarith [hexp_lb, hr]
      have hprod_lt : C * ((2 : ℝ) ^ θ * ((27 : ℝ) / 16) ^ (-θ * (m : ℝ))) <
          (81 : ℝ) / (256 * Real.sqrt (m : ℝ)) * ((27 : ℝ) / 16) ^ (-(m : ℝ)) := by
        have hdiv := (lt_div_iff₀ (by positivity : (0 : ℝ) < ((27 : ℝ) / 16) ^ (-θ * (m : ℝ)))).mp
          (hratio_exp.symm ▸ hm_large)
        have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm1)
        have hmul_c := mul_lt_mul_of_pos_right hdiv (show 0 < (81 : ℝ) / (256 * Real.sqrt (m : ℝ)) by positivity)
        have hl : (2 : ℝ) ^ θ * (256 * C / 81) * Real.sqrt (m : ℝ) *
            ((27 : ℝ) / 16) ^ (-θ * (m : ℝ)) * (81 / (256 * Real.sqrt (m : ℝ))) =
            C * ((2 : ℝ) ^ θ * ((27 : ℝ) / 16) ^ (-θ * (m : ℝ))) := by
          field_simp [hsq_pos.ne']
        linarith
      rw [h1627]
      exact lt_trans (mul_lt_mul_of_pos_left hlam_pow hC) hprod_lt
    exact ⟨M', K', lam, hlam_ge1, hM0_le, hK'_le, lt_of_lt_of_le hstrict hprob⟩

/-! ## 3. Universal All-Odd `p ≥ 5` Downward-Dip Lundberg Ruin Tail -/

/-- Zero-carry-loss downward-dip Cramér-Lundberg ruin tail for all odd `p ≥ 5`, all odd `c ≥ 1`,
all `M ≥ 1`, all `K : ℕ`, and all `λ ≥ 1` with `λ * p^K ≤ 2^(M - 1)`. -/
theorem all_odd_p_ge5_lundberg_downward_dip_tail {p c M K : ℕ} {lam : ℝ}
    (hp : p % 2 = 1) (hp5 : 5 ≤ p) (hc : c % 2 = 1) (hM : 1 ≤ M)
    (hlam : 1 ≤ lam) (hcond : lam * (p : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1)) :
    (((dyadicOddShell M).filter
      (fun x => ∃ t ≤ K, lam * ((syrOddStepP p c)^[t] x : ℝ) ≤ (x : ℝ))).card : ℝ) ≤
      ((dyadicOddShell M).card : ℝ) * lam ^ (-(thetaMinusP p)) := by
  have hlam_pos : 0 < lam := by linarith
  have hsub : (dyadicOddShell M).filter
        (fun x => ∃ t ≤ K, lam * ((syrOddStepP p c)^[t] x : ℝ) ≤ (x : ℝ)) ⊆
      (dyadicOddShell M).filter
        (fun x => ∃ t ≤ K, (p : ℝ) ^ t ≤ lam⁻¹ * (2 : ℝ) ^ syrValSumP p c x t) := by
    intro x hx
    obtain ⟨hxS, t, htK, hle⟩ := Finset.mem_filter.mp hx
    have hmem := Finset.mem_filter.mp hxS
    have hx_pos : (0 : ℝ) < (x : ℝ) := by
      exact_mod_cast le_trans (Nat.one_le_pow M 2 (by decide)) (Finset.mem_Ico.mp hmem.1).1
    have haff : (2 : ℝ) ^ syrValSumP p c x t * ((syrOddStepP p c)^[t] x : ℝ) =
        (p : ℝ) ^ t * (x : ℝ) + (syrTupleCP p c x t : ℝ) := by
      exact_mod_cast syr_affine_identity_general_p p c t x hp hc hmem.2
    have h1 : lam * (p : ℝ) ^ t * (x : ℝ) ≤ (2 : ℝ) ^ syrValSumP p c x t * (x : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ syrValSumP p c x t)
      nlinarith [Nat.cast_nonneg (α := ℝ) (syrTupleCP p c x t)]
    have h2 : lam * (p : ℝ) ^ t ≤ (2 : ℝ) ^ syrValSumP p c x t := le_of_mul_le_mul_right h1 hx_pos
    refine Finset.mem_filter.mpr ⟨hxS, t, htK, ?_⟩
    exact (le_inv_mul_iff₀ hlam_pos).mpr h2
  have hbd := oddShell_downward_ratio_lundberg (p := p) (c := c) (M := M) (K := K) (α := lam⁻¹)
    hp hp5 hc hM (inv_pos.mpr hlam_pos) (by
      rw [← div_eq_inv_mul, le_div_iff₀ hlam_pos]; linarith)
  rw [Real.inv_rpow hlam_pos.le, ← Real.rpow_neg hlam_pos.le] at hbd
  exact le_trans (by exact_mod_cast Finset.card_le_card hsub) hbd

/-! ## 4. Universal Slope-Foil Separation & Non-Vacuity Witnesses -/

/-- Universal slope-foil separation (all odd `p ≥ 5`, all odd `c ≥ 1`, all `lam > 2`) and
exact cycle / threshold witnesses (`3x + 1`, `5x + 1`, `3x - 1`). -/
theorem pt317_slope_foil_and_nonvacuity_witnesses :
    (∀ p c : ℕ, p % 2 = 1 → 5 ≤ p → c % 2 = 1 → ∀ lam : ℝ, 2 < lam →
      ∃ K M : ℕ, 1 ≤ K ∧ 1 ≤ M ∧
        2 / lam <
          (((dyadicOddShell M).filter
            (fun x : ℕ => ∃ t ≤ K, lam * (x : ℝ) ≤ ((syrOddStepP p c)^[t] x : ℝ))).card : ℝ) /
            ((dyadicOddShell M).card : ℝ)) ∧
    (syrOddStepP 3 1 1 = 1 ∧ syrOddStepP 5 1 ((syrOddStepP 5 1)^[2] 13) = 13 ∧
      syrNegStep31 5 = 7 ∧ syrNegStep31 7 = 5 ∧ (syrNegStep31^[7] 17) = 17 ∧
      3 ^ 7 ≤ 2 ^ 12 ∧ 2 * 4 * 5 ^ 3 ≤ 2 ^ 12) := by
  refine ⟨?_, pt317_cycle_and_threshold_witnesses⟩
  · intro p c hp hp5 hc lam hlam
    have hgap_pos : 0 < 1 - 2 / lam := by linarith [(div_lt_one (by linarith : 0 < lam)).mpr hlam]
    have hk_pos : 0 < kappaEverett ((17 : ℝ) / 8) := kappaEverett_eq_binary_entropy_and_phase_sign.2.2.2.1 _ (by norm_num) (by norm_num)
    obtain ⟨K, hK_gt⟩ := exists_nat_gt (max (8 * Real.logb 2 lam + 8) (Real.log (4 / (1 - 2 / lam)) / kappaEverett ((17 : ℝ) / 8) + 1))
    have hK1 : 1 ≤ K := by
      have : 1 < K := by exact_mod_cast (by linarith [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith : 1 ≤ lam), lt_of_le_of_lt (le_max_left _ _) hK_gt] : (1 : ℝ) < (K : ℝ))
      omega
    set S0 := Nat.ceil ((17 : ℝ) / 8 * (K : ℝ)); set M := S0
    have hM1 : 1 ≤ M := by exact_mod_cast le_trans (by linarith [show (1 : ℝ) ≤ (K : ℝ) by exact_mod_cast hK1] : (1 : ℝ) ≤ (17 : ℝ) / 8 * (K : ℝ)) (Nat.le_ceil _)
    set NM := 2 ^ (M + 1)
    have hbad_le : (((dyadicOddShell M).filter (fun x : ℕ => ((syrOddStepP p c)^[K] x : ℝ) < lam * (x : ℝ))).card : ℝ) ≤
        4 * ((dyadicOddShell M).card : ℝ) * Real.exp (-kappaEverett ((17 : ℝ) / 8) * (K : ℝ)) := by
      have hsub : (dyadicOddShell M).filter (fun x : ℕ => ((syrOddStepP p c)^[K] x : ℝ) < lam * (x : ℝ)) ⊆
          (Finset.Icc 1 NM).filter (fun x => x % 2 = 1 ∧ S0 ≤ syrValSumP p c x K) := fun x hx => by
        obtain ⟨hxS, hlt⟩ := Finset.mem_filter.mp hx; have hmem := Finset.mem_filter.mp hxS
        have ⟨hxlo, hxhi⟩ := Finset.mem_Ico.mp hmem.1
        have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast le_trans (Nat.one_le_pow M 2 (by decide)) hxlo
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_trans (Nat.one_le_pow M 2 (by decide)) hxlo, le_of_lt hxhi⟩, hmem.2, Nat.ceil_le.mpr ?_⟩
        have haff : (2 : ℝ) ^ syrValSumP p c x K * ((syrOddStepP p c)^[K] x : ℝ) = (p : ℝ) ^ K * (x : ℝ) + (syrTupleCP p c x K : ℝ) := by
          exact_mod_cast syr_affine_identity_general_p p c K x hp hc hmem.2
        have h2gt : (p : ℝ) ^ K < lam * (2 : ℝ) ^ syrValSumP p c x K := lt_of_mul_lt_mul_right (by nlinarith [Nat.cast_nonneg (α := ℝ) (syrTupleCP p c x K), show (0 : ℝ) < (2 : ℝ) ^ syrValSumP p c x K by positivity]) hx_pos.le
        have hlog2p : (9 : ℝ) / 4 < Real.logb 2 (p : ℝ) := by rw [Real.logb]; exact (p5_log2_gt_nine_fourths hp5).1
        have hp_lb : (2 : ℝ) ^ ((9 : ℝ) / 4 * (K : ℝ)) ≤ (p : ℝ) ^ K := by
          have hr : (2 : ℝ) ^ ((9 : ℝ) / 4 * (K : ℝ)) ≤ (2 : ℝ) ^ (Real.logb 2 (p : ℝ) * (K : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
          have h2p : (2 : ℝ) ^ (Real.logb 2 (p : ℝ) * (K : ℝ)) = (p : ℝ) ^ K := by rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast (by omega : 0 < p) : (0 : ℝ) < (p : ℝ)), Real.rpow_natCast]
          exact h2p ▸ hr
        have hlam_lt : lam < (2 : ℝ) ^ ((K : ℝ) / 8) := by
          have hr := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith [lt_of_le_of_lt (le_max_left _ _) hK_gt] : Real.logb 2 lam < (K : ℝ) / 8)
          rwa [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)] at hr
        by_contra hS_lt; push Not at hS_lt
        have h2S : (2 : ℝ) ^ syrValSumP p c x K ≤ (2 : ℝ) ^ ((17 : ℝ) / 8 * (K : ℝ)) := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have hmul_b : lam * (2 : ℝ) ^ syrValSumP p c x K < (2 : ℝ) ^ ((9 : ℝ) / 4 * (K : ℝ)) := by
          rw [← show (2 : ℝ) ^ ((17 : ℝ) / 8 * (K : ℝ)) * (2 : ℝ) ^ ((K : ℝ) / 8) = (2 : ℝ) ^ ((9 : ℝ) / 4 * (K : ℝ)) by rw [← Real.rpow_add (by norm_num)]; congr 1; ring]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2S (by linarith)) (by rw [mul_comm]; exact mul_lt_mul_of_pos_left hlam_lt (by positivity))
        linarith [hp_lb, h2gt, hmul_b]
      have htail := terras_everett_valsum_upper_tail_of_ge (p := p) (c := c) (t := K) (S0 := S0) (N := NM) (a := (17 : ℝ) / 8) hp hc hK1 (by norm_num) (by rw [mul_comm]; exact Nat.le_ceil _) (Nat.pow_le_pow_right (by decide) (by omega))
      have hNM_eq : (NM : ℝ) = 4 * ((dyadicOddShell M).card : ℝ) := by
        rw [dyadicOddShell_card hM1]; dsimp [NM]
        exact_mod_cast (by calc 2 ^ (M + 1) = 2 ^ (2 + (M - 1)) := by congr 1; omega
          _ = 4 * 2 ^ (M - 1) := by rw [pow_add]; norm_num : 2 ^ (M + 1) = 4 * 2 ^ (M - 1))
      exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by rw [hNM_eq] at htail; linarith)
    have hexp_small : 4 * Real.exp (-kappaEverett ((17 : ℝ) / 8) * (K : ℝ)) < 1 - 2 / lam := by
      have hK' : Real.log (4 / (1 - 2 / lam)) < kappaEverett ((17 : ℝ) / 8) * (K : ℝ) := by
        have h1 := lt_of_le_of_lt (le_max_right _ _) hK_gt
        have h2 := (div_lt_iff₀ hk_pos).mp (by linarith : Real.log (4 / (1 - 2 / lam)) / kappaEverett ((17 : ℝ) / 8) < (K : ℝ))
        linarith
      have he := Real.exp_lt_exp.mpr (by linarith : -kappaEverett ((17 : ℝ) / 8) * (K : ℝ) < -Real.log (4 / (1 - 2 / lam)))
      rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hgap_pos), inv_div] at he
      linarith
    have hcomp : (((dyadicOddShell M).card : ℝ) -
        (((dyadicOddShell M).filter (fun x : ℕ => ((syrOddStepP p c)^[K] x : ℝ) < lam * (x : ℝ))).card : ℝ)) ≤
        (((dyadicOddShell M).filter
          (fun x : ℕ => ∃ t ≤ K, lam * (x : ℝ) ≤ ((syrOddStepP p c)^[t] x : ℝ))).card : ℝ) := by
      have htot := Finset.card_filter_add_card_filter_not (s := dyadicOddShell M)
        (p := fun x : ℕ => ((syrOddStepP p c)^[K] x : ℝ) < lam * (x : ℝ))
      have hsub : (dyadicOddShell M).filter
            (fun x : ℕ => ¬ ((syrOddStepP p c)^[K] x : ℝ) < lam * (x : ℝ)) ⊆
          (dyadicOddShell M).filter
            (fun x : ℕ => ∃ t ≤ K, lam * (x : ℝ) ≤ ((syrOddStepP p c)^[t] x : ℝ)) := fun x hx => by
        obtain ⟨hxS, hge⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hxS, K, le_rfl, not_lt.mp hge⟩
      have hle := Finset.card_le_card hsub
      have hle_r : ((dyadicOddShell M).card : ℝ) ≤
          (((dyadicOddShell M).filter (fun x : ℕ => ((syrOddStepP p c)^[K] x : ℝ) < lam * (x : ℝ))).card : ℝ) +
          (((dyadicOddShell M).filter
            (fun x : ℕ => ∃ t ≤ K, lam * (x : ℝ) ≤ ((syrOddStepP p c)^[t] x : ℝ))).card : ℝ) := by
        exact_mod_cast (by omega : (dyadicOddShell M).card ≤ _)
      linarith
    have hS_pos : (0 : ℝ) < ((dyadicOddShell M).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (dyadicOddShell_nonempty hM1)
    refine ⟨K, M, hK1, hM1, ?_⟩
    rw [lt_div_iff₀ hS_pos]
    have hmul_s := mul_lt_mul_of_pos_right hexp_small hS_pos
    linarith

/-! ## 5. Principal `PT #317` Core Theorem Bundle -/

/-- Principal `PT #317` bundle: exact `2`-adic Cramér-Lundberg characteristic roots and
duality (`θ_+(3) = 1`, unique `θ_-(p) ∈ (0, 1)` strictly increasing to `1` for all odd `p ≥ 5`
with exact rational brackets at `p ∈ {5, 7, 11, 13}`), universal `3x + c` maximal-excursion ruin
tail (`1 / λ` pure ratio, `2 / λ` actual orbit, `2 * 2^(-ε M)` at `λ = x^ε`), sharp `L^r`
phase transition at `r = 1` (uniform for `0 < r < 1`, `Ω(√m_*)` at `r = 1` with `θ_+(3) = 1`
optimality, exponential for `r > 1`), universal zero-carry-loss downward-dip ruin tail for all
odd `p ≥ 5`, universal slope-foil separation, and `+1` vs `-1` cycle witnesses. -/
theorem odd_c_lundberg_ruin_and_excursion_duality_core :
    (phiUp 3 1 = 1 ∧ (∀ θ : ℝ, 0 < θ → (phiUp 3 θ = 1 ↔ θ = 1))) ∧
    ((∀ p : ℕ, 5 ≤ p → 0 < thetaMinusP p ∧ thetaMinusP p < 1 ∧
        (p : ℝ) ^ (thetaMinusP p) * ((2 : ℝ) ^ (1 - thetaMinusP p) - 1) = 1 ∧
        (∀ θ : ℝ, 0 < θ → (phiDown p θ = 1 ↔ θ = thetaMinusP p))) ∧
      (∀ p₁ p₂ : ℕ, 5 ≤ p₁ → p₁ < p₂ → thetaMinusP p₁ < thetaMinusP p₂) ∧
      Filter.Tendsto thetaMinusP Filter.atTop (nhds 1) ∧
      (let s := 1 - thetaMinusP 5; 0 < s ∧ s < 1 ∧ (5 : ℝ) ^ (1 - s) * ((2 : ℝ) ^ s - 1) = 1)) ∧
    ((3490 / 10000 < thetaMinusP 5 ∧ thetaMinusP 5 < 3491 / 10000) ∧
      (6264 / 10000 < thetaMinusP 7 ∧ thetaMinusP 7 < 6265 / 10000) ∧
      (8041 / 10000 < thetaMinusP 11 ∧ thetaMinusP 11 < 8042 / 10000) ∧
      (8427 / 10000 < thetaMinusP 13 ∧ thetaMinusP 13 < 8428 / 10000)) ∧
    (∀ c M K : ℕ, c % 2 = 1 → max 13 (2 * Nat.log 2 c + 6) ≤ M → K ≤ M / 2 + 1 →
      (∀ lam : ℝ, 1 ≤ lam →
        (((dyadicOddShell M).filter
          (fun x => ∃ t ≤ K, lam * (2 : ℝ) ^ syrValSumP 3 c x t ≤ (3 : ℝ) ^ t)).card : ℝ) ≤
          ((dyadicOddShell M).card : ℝ) / lam) ∧
      (∀ lam : ℝ, 2 ≤ lam →
        (((dyadicOddShell M).filter
          (fun x : ℕ => ∃ t ≤ K, lam * (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ))).card : ℝ) ≤
          2 * ((dyadicOddShell M).card : ℝ) / lam) ∧
      (∀ ε : ℝ, 0 < ε → 2 ≤ (2 : ℝ) ^ (ε * (M : ℝ)) →
        (((dyadicOddShell M).filter
          (fun x : ℕ => ∃ t ≤ K, (x : ℝ) ^ (1 + ε) ≤ ((syrOddStepP 3 c)^[t] x : ℝ))).card : ℝ) ≤
          2 * ((dyadicOddShell M).card : ℝ) * (2 : ℝ) ^ (-ε * (M : ℝ))) ∧
      (∀ r : ℝ, 0 < r → r < 1 →
        (∑ x ∈ dyadicOddShell M, maxOrbitRatio c K x ^ r) / ((dyadicOddShell M).card : ℝ) ≤
          (2 : ℝ) ^ r + (2 : ℝ) ^ (2 * r) / (1 - (2 : ℝ) ^ (r - 1)))) ∧
    (∀ c M K m_star : ℕ, c % 2 = 1 → 1 ≤ m_star → 4 * m_star + 1 ≤ M → 3 * m_star ≤ K →
      1 + (33 : ℝ) / 256 * ∑ m ∈ Finset.Icc 1 m_star, (Real.sqrt (m : ℝ))⁻¹ ≤
        (∑ x ∈ dyadicOddShell M, maxOrbitRatio c K x) / ((dyadicOddShell M).card : ℝ) ∧
      (∀ r : ℝ, 1 < r →
        (81 : ℝ) / (256 * Real.sqrt (m_star : ℝ)) * ((27 : ℝ) / 16) ^ ((r - 1) * (m_star : ℝ)) ≤
          (∑ x ∈ dyadicOddShell M, maxOrbitRatio c K x ^ r) / ((dyadicOddShell M).card : ℝ))) ∧
    (∀ c : ℕ, c % 2 = 1 → ∀ C θ : ℝ, 0 < C → 1 < θ →
      ∃ M' K' lam : ℕ, 1 ≤ lam ∧ max 13 (2 * Nat.log 2 c + 6) ≤ M' ∧ K' ≤ M' / 2 + 1 ∧
        C * ((lam : ℝ) ^ (-θ)) <
          (((dyadicOddShell M').filter
            (fun x : ℕ => ∃ t ≤ K', (lam : ℝ) * (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ))).card : ℝ) /
            ((dyadicOddShell M').card : ℝ)) ∧
    (∀ p c M K : ℕ, p % 2 = 1 → 5 ≤ p → c % 2 = 1 → 1 ≤ M →
      ∀ lam : ℝ, 1 ≤ lam → lam * (p : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1) →
        (((dyadicOddShell M).filter
          (fun x : ℕ => ∃ t ≤ K, lam * ((syrOddStepP p c)^[t] x : ℝ) ≤ (x : ℝ))).card : ℝ) ≤
          ((dyadicOddShell M).card : ℝ) * lam ^ (-(thetaMinusP p))) ∧
    (∀ p c : ℕ, p % 2 = 1 → 5 ≤ p → c % 2 = 1 → ∀ lam : ℝ, 2 < lam →
      ∃ K M : ℕ, 1 ≤ K ∧ 1 ≤ M ∧
        2 / lam <
          (((dyadicOddShell M).filter
            (fun x : ℕ => ∃ t ≤ K, lam * (x : ℝ) ≤ ((syrOddStepP p c)^[t] x : ℝ))).card : ℝ) /
            ((dyadicOddShell M).card : ℝ)) := by
  have hd := thetaMinusP_char_mono_tendsto_and_duality
  refine ⟨⟨phiUp_three_root_unique.1, phiUp_three_root_unique.2.2.2⟩,
    ⟨fun p hp5 => let h := hd.1 p hp5; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩, hd.2.1, hd.2.2.1, hd.2.2.2⟩,
    pt317_theta_minus_brackets,
    fun c M K hc hM hK =>
      ⟨fun lam h1 => (three_x_c_lundberg_max_excursion_tail (lam := lam) hc hM hK).1 h1,
        fun lam h2 => (three_x_c_lundberg_max_excursion_tail (lam := lam) hc hM hK).2.1 h2,
        fun ε hε h2ε => (three_x_c_lundberg_max_excursion_tail (lam := 1) hc hM hK).2.2 ε hε h2ε,
        fun r hr0 hr1 => (three_x_c_max_excursion_lr_phase_transition (M := M) (K := K) hc).1 hM hK r hr0 hr1⟩,
    fun c M K m_star hc hm1 hM hK =>
      ⟨((three_x_c_max_excursion_lr_phase_transition (M := M) (K := K) hc).2.1 m_star hm1 hM hK).1,
        fun r hr1 => (three_x_c_max_excursion_lr_phase_transition (M := M) (K := K) hc).2.2.1 m_star hm1 hM hK r hr1⟩,
    fun c hc C θ hC hθ => (three_x_c_max_excursion_lr_phase_transition (M := 0) (K := 0) hc).2.2.2 C θ hC hθ,
    fun p c M K hp hp5 hc hM lam hlam hcond =>
      all_odd_p_ge5_lundberg_downward_dip_tail hp hp5 hc hM hlam hcond,
    pt317_slope_foil_and_nonvacuity_witnesses.1⟩

end PostTaoBridge.OddCLundbergRuinAndExcursionDualityCore

/- APAF Bioinformatics | OddCLundbergRuinAndExcursionDualityCore.lean | Approved | 2026-12-28 -/
