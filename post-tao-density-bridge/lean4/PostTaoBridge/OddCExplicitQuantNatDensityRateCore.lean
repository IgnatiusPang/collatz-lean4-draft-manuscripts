/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.QuantitativeErgodicNaturalDensityRateCore
import PostTaoBridge.OddCPeriodicSeedFrontierCore

/-!
# Odd-`c` Explicit `f(N)` Quantitative Natural-Density-`1` Rates & `PT #256` Closure

Lifts the quantitative Orlicz-Tauberian and finite-`N` natural-density rate machinery of
`QuantitativeOrliczNaturalDensity.lean` and `QuantitativeErgodicNaturalDensityRateCore.lean`
uniformly to every odd `c : ℕ` (`c % 2 = 1`, `c % 3 ≠ 0`) under `AllLevelTwistedFourierDecay`
alone (zero extra axioms; `collatz_conjecture_closed = false`):

1. **`odd_c_quantitative_log_density_rate_of_stabilization`:**
   Quantitative version of `firstPassageStabilizationC_implies_taoTheorem13HarmonicC`, giving an
   explicit finite-`N` logarithmic-density bound
   `logDensityAt (collatzExceptionalSetC (c : ℤ) (fun _ => (⌊x₀⌋₊ : ℝ))) N ≤ 2 * logNorm ⌈x₀^α⌉₊ / logNorm N + C₁ * (log x₀)^(-β)`
   for every `x₀ ≥ X₁` and `N ≥ ⌈x₀^α⌉₊ + 1`.
2. **`odd_c_explicit_super_orlicz_finite_N_nat_density_rate`:**
   Combines `odd_c_quantitative_log_density_rate_of_stabilization`, `PT #254`'s arbitrary-power
   Super-Orlicz full dyadic-shell transfer, and
   `QuantitativeErgodicNaturalDensityRateCore.quantitative_dyadic_shell_to_finite_natDensity_bound`
   to produce explicit antitone finite-`N` natural-density upper bounds for every `r ≥ 1` and
   every diverging `f : ℕ → ℝ` (using the monotone capped envelope
   `h(K) = min (monoNatEnvelope f (2^K)) (exp(√K))`).
3. **`odd_c_subexp_quarter_explicit_loglog_finite_N_rate`:**
   Specialises to `f(n) = exp((log n)^(1/4))`, yielding the clean explicit finite-`N` rate
   `natDensity E N ≤ C_eff / (log (log N))^r` for every `r ≥ 1` and `N ≥ N₀`.
4. **`odd_c_periodic_frontier_and_explicit_quant_nat_density_core` (`PT #256`):**
   Principal Track `1A-v` bundle uniting `OddCPeriodicSeedFrontierCore` and items 2–3 above,
   with explicit `3x + 5` witnesses `{1, 5, 19, 23}` and `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCExplicitQuantNatDensityRateCore

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.OrliczGreenTauberianBridge
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.QuantitativeErgodicNaturalDensityRateCore
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCLogAveragingPassOptBase
open PostTaoBridge.OddCLogAveragingOddShellsAndBijectionCore
open PostTaoBridge.OddCFirstPassageStabilizationMainCore
open PostTaoBridge.OddCPreExhaustionGreenBase
open PostTaoBridge.OddCSuperOrliczNaturalDensityCore
open PostTaoBridge.OddCPeriodicSeedFrontierCore

noncomputable section

/-! ## 1. Elementary Algebraic & Envelope Helpers -/

private lemma nat_succ_le_two_pow (q : ℕ) : q + 1 ≤ 2 ^ q := by
  induction q with
  | zero => decide
  | succ k ih =>
    rw [pow_succ']
    omega

private lemma sq_div_two_pow_4000_le (K : ℕ) :
    (K : ℝ) ^ 2 / (2 : ℝ) ^ (K / 4000) ≤ (16000 : ℝ) ^ 2 / (2 : ℝ) ^ (K / 16000) := by
  set q := K / 16000
  have hK_le : K ≤ 16000 * (q + 1) := by omega
  have hq4 : 4 * q ≤ K / 4000 := by omega
  have hq1_le : q + 1 ≤ 2 ^ q := nat_succ_le_two_pow q
  have hK_le_pow : (K : ℝ) ≤ 16000 * (2 : ℝ) ^ q := by
    exact_mod_cast (le_trans hK_le (Nat.mul_le_mul_left 16000 hq1_le))
  have hsq_le : (K : ℝ) ^ 2 ≤ (16000 : ℝ) ^ 2 * (2 : ℝ) ^ (2 * q) := by
    have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (K : ℝ)) hK_le_pow 2
    calc (K : ℝ) ^ 2 ≤ (16000 * (2 : ℝ) ^ q) ^ 2 := h1
      _ = (16000 : ℝ) ^ 2 * ((2 : ℝ) ^ q) ^ 2 := by ring
      _ = (16000 : ℝ) ^ 2 * (2 : ℝ) ^ (2 * q) := by rw [← pow_mul, mul_comm q 2]
  have hden_ge : (2 : ℝ) ^ (3 * q) ≤ (2 : ℝ) ^ (K / 4000) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  calc (K : ℝ) ^ 2 / (2 : ℝ) ^ (K / 4000)
      ≤ ((16000 : ℝ) ^ 2 * (2 : ℝ) ^ (2 * q)) / (2 : ℝ) ^ (3 * q) :=
        div_le_div₀ (by positivity) hsq_le (by positivity) hden_ge
    _ = (16000 : ℝ) ^ 2 / (2 : ℝ) ^ q := by
        have h3 : (2 : ℝ) ^ (3 * q) = (2 : ℝ) ^ (2 * q) * (2 : ℝ) ^ q := by
          rw [← pow_add]; congr 1; omega
        rw [h3]
        field_simp [show (2 : ℝ) ^ (2 * q) ≠ 0 by positivity,
                    show (2 : ℝ) ^ q ≠ 0 by positivity]


/-! ## 3. Explicit `f(N)` Quantitative Finite-`N` Natural-Density-`1` Rate -/

private lemma exp_sqrt_le_two_pow_half (α : ℝ) (hα : 1 < α) :
    ∃ K_exp : ℕ, 16000 ≤ K_exp ∧ ∀ K : ℕ, K_exp ≤ K →
      Real.exp (α * Real.sqrt (K : ℝ)) + 2 ≤ (2 : ℝ) ^ (K / 2) := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  let S : ℝ := max 16 (16 * α)
  let K_exp : ℕ := max 16000 (Nat.ceil (S ^ 2) + 4)
  refine ⟨K_exp, le_max_left _ _, fun K hK => ?_⟩
  have hS_le_sq : S ^ 2 ≤ (K : ℝ) := by
    have h1 : Nat.ceil (S ^ 2) ≤ K := by omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hS_le_sqrt : S ≤ Real.sqrt (K : ℝ) := by
    have hS_nn : 0 ≤ S := le_trans (by norm_num) (le_max_left _ _)
    rw [Real.le_sqrt hS_nn (by positivity)]
    exact hS_le_sq
  have hK_half : (K : ℝ) / 4 ≤ ((K / 2 : ℕ) : ℝ) := by
    have : K ≤ 2 * (K / 2) + 1 := by omega
    have hK16 : (16000 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hK)
    have : (K : ℝ) ≤ 2 * ((K / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hexp_le : α * Real.sqrt (K : ℝ) + 1 ≤ ((K / 2 : ℕ) : ℝ) * Real.log 2 := by
    have h1 : 16 * α ≤ Real.sqrt (K : ℝ) := le_trans (le_max_right _ _) hS_le_sqrt
    have h2 : 16 ≤ Real.sqrt (K : ℝ) := le_trans (le_max_left _ _) hS_le_sqrt
    have hsq : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) := Real.mul_self_sqrt (by positivity)
    have hα_ge1 : (1 : ℝ) ≤ α * Real.sqrt (K : ℝ) := by nlinarith
    have hK8 : (K : ℝ) / 8 ≤ ((K / 2 : ℕ) : ℝ) * Real.log 2 := by nlinarith [hlog2, hK_half]
    nlinarith
  have hpow_ge : Real.exp (α * Real.sqrt (K : ℝ) + 1) ≤ (2 : ℝ) ^ (K / 2) := by
    have he := Real.exp_le_exp.mpr hexp_le
    rwa [← Real.log_pow, Real.exp_log (by positivity)] at he
  have h2_le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hmul : Real.exp (α * Real.sqrt (K : ℝ)) * Real.exp 1 = Real.exp (α * Real.sqrt (K : ℝ) + 1) :=
    (Real.exp_add _ _).symm
  have hge2 : (2 : ℝ) ≤ Real.exp (α * Real.sqrt (K : ℝ)) := by
    have h1 : (1 : ℝ) ≤ α * Real.sqrt (K : ℝ) := by
      have : 16 ≤ Real.sqrt (K : ℝ) := le_trans (le_max_left _ _) hS_le_sqrt
      nlinarith
    linarith [Real.exp_le_exp.mpr h1, h2_le]
  calc Real.exp (α * Real.sqrt (K : ℝ)) + 2
      ≤ Real.exp (α * Real.sqrt (K : ℝ)) + Real.exp (α * Real.sqrt (K : ℝ)) := by linarith
    _ = Real.exp (α * Real.sqrt (K : ℝ)) * 2 := by ring
    _ ≤ Real.exp (α * Real.sqrt (K : ℝ)) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left h2_le (Real.exp_pos _).le
    _ = Real.exp (α * Real.sqrt (K : ℝ) + 1) := hmul
    _ ≤ (2 : ℝ) ^ (K / 2) := hpow_ge

/-- Explicit `f(N)` quantitative finite-`N` natural-density-`1` convergence rate from
`AllLevelTwistedFourierDecay` alone, valid uniformly for every odd `c : ℕ` (`c % 3 ≠ 0`),
every `r ≥ 1`, and every diverging `f : ℕ → ℝ`. -/
theorem odd_c_explicit_super_orlicz_finite_N_nat_density_rate
    (hdec_all : AllLevelTwistedFourierDecay)
    {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (r : ℕ) (hr : 1 ≤ r)
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    ∃ (K₀ : ℕ) (C_r C₁ C₂ β : ℝ), 16000 ≤ K₀ ∧ 0 < C_r ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < β ∧
      let h : ℕ → ℝ := fun K => min (monoNatEnvelope f (2 ^ K)) (Real.exp (Real.sqrt (K : ℝ)))
      let δ : ℕ → ℝ := fun K => C₁ * (Real.log (h K)) ^ (-β) + C₂ / Real.sqrt (K : ℝ)
      let g : ℕ → ℝ := fun K =>
        2 * (C_r / (Real.log (1 + (Real.sqrt (δ K))⁻¹)) ^ r + Real.sqrt (δ K)) +
          (2 * (16000 : ℝ) ^ 2 + 2) / (2 : ℝ) ^ (K / 16000)
      (∀ K : ℕ, K₀ ≤ K →
        dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K ≤ g K) ∧
      (∀ N : ℕ, 2 ^ (2 * K₀) ≤ N →
        let L := Nat.log 2 N
        natDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) N ≤
          2 * g (L / 2) + (1 / 2 : ℝ) ^ (L - L / 2)) := by
  obtain ⟨hStab, _⟩ := odd_c_syracuse_first_passage_stabilization_core hdec_all hc_odd hc3
  obtain ⟨α, β, C₁, X₁, hα, hβ, hC₁, hX₁_e4, hlog_rate⟩ :=
    odd_c_quantitative_log_density_rate_of_stabilization hc_odd hStab
  obtain ⟨C_Green_r, hCg_pos, hsuper⟩ :=
    odd_c_quantitative_super_orlicz_full_dyadic_shell_transfer_bound hdec_all r hr
  obtain ⟨hmono_env, hsub_env, htend_env⟩ := monoNatEnvelope_monotone_and_exceptional_subset f
  obtain ⟨K_f, hKf⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp (htend_env hf) X₁)
  obtain ⟨K_X1, hKX1⟩ : ∃ K_X1 : ℕ, X₁ ≤ Real.exp (Real.sqrt (K_X1 : ℝ)) := by
    refine ⟨Nat.ceil ((Real.log X₁) ^ 2), ?_⟩
    have hlog_nn : 0 ≤ Real.log X₁ := by
      have : 4 ≤ Real.log X₁ := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) hX₁_e4
      linarith
    have hsq : Real.log X₁ ≤ Real.sqrt ((Nat.ceil ((Real.log X₁) ^ 2) : ℕ) : ℝ) := by
      rw [Real.le_sqrt hlog_nn (by positivity)]
      exact Nat.le_ceil _
    have hpos : 0 < X₁ := lt_of_lt_of_le (Real.exp_pos 4) hX₁_e4
    simpa [Real.exp_log hpos] using Real.exp_le_exp.mpr hsq
  obtain ⟨K_exp, hKexp16, hKexp⟩ := exp_sqrt_le_two_pow_half α hα
  let K₀ : ℕ := max (max (max K_f K_X1) K_exp) (2 * oddCPreExhaustionFloor c)
  let C_r : ℝ := C_Green_r
  let C₂ : ℝ := 20 * (α + 1)
  refine ⟨K₀, C_r, C₁, C₂, β,
    le_trans hKexp16 (le_trans (le_max_right _ _) (le_max_left _ _)),
    hCg_pos, hC₁, by positivity, hβ, ?_⟩
  intro h δ g
  have hh_ge_X1 : ∀ K : ℕ, K₀ ≤ K → X₁ ≤ h K := fun K hK => by
    have hK_f : K_f ≤ K := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_max_left _ _)) hK
    have hK_X : K_X1 ≤ K := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_max_left _ _)) hK
    refine le_min ?_ ?_
    · exact hKf (2 ^ K) (le_trans hK_f (Nat.le_of_lt Nat.lt_two_pow_self))
    · refine hKX1.trans (Real.exp_le_exp.mpr (Real.sqrt_le_sqrt ?_))
      exact_mod_cast hK_X
  have hh_mono : ∀ K₁ K₂ : ℕ, K₁ ≤ K₂ → h K₁ ≤ h K₂ := fun K₁ K₂ hle =>
    min_le_min (hmono_env (Nat.pow_le_pow_right (by decide) hle))
      (Real.exp_le_exp.mpr (Real.sqrt_le_sqrt (by exact_mod_cast hle)))
  have hlogh_ge4 : ∀ K : ℕ, K₀ ≤ K → 4 ≤ Real.log (h K) := fun K hK => by
    have h1 := Real.log_le_log (Real.exp_pos 4) (le_trans hX₁_e4 (hh_ge_X1 K hK))
    rwa [Real.log_exp] at h1
  have hδ_pos : ∀ K : ℕ, K₀ ≤ K → 0 < δ K := fun K hK => by
    have hK_pos : (0 : ℝ) < (K : ℝ) := by
      have : 16000 ≤ K := le_trans hKexp16 (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hK))
      exact_mod_cast (show 0 < K by omega)
    have hlog_pos : 0 < Real.log (h K) := by linarith [hlogh_ge4 K hK]
    dsimp [δ]; positivity
  have hδ_anti : ∀ K₁ K₂ : ℕ, K₀ ≤ K₁ → K₁ ≤ K₂ → δ K₂ ≤ δ K₁ := fun K₁ K₂ hK1 hle => by
    have hlog1 : 0 < Real.log (h K₁) := by linarith [hlogh_ge4 K₁ hK1]
    have hh_pos1 : 0 < h K₁ := lt_of_lt_of_le (Real.exp_pos 4) (le_trans hX₁_e4 (hh_ge_X1 K₁ hK1))
    have hlog_le : Real.log (h K₁) ≤ Real.log (h K₂) := Real.log_le_log hh_pos1 (hh_mono K₁ K₂ hle)
    have hterm1 : C₁ * (Real.log (h K₂)) ^ (-β) ≤ C₁ * (Real.log (h K₁)) ^ (-β) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hlog1 hlog_le (by linarith)) hC₁.le
    have hsqrt_pos1 : 0 < Real.sqrt (K₁ : ℝ) := by
      have : 16000 ≤ K₁ := le_trans hKexp16 (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hK1))
      exact Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < K₁ by omega))
    have hterm2 : C₂ / Real.sqrt (K₂ : ℝ) ≤ C₂ / Real.sqrt (K₁ : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hsqrt_pos1
        (Real.sqrt_le_sqrt (by exact_mod_cast hle))
    dsimp [δ]; linarith
  have hg_nn : ∀ K : ℕ, 0 ≤ g K := fun K => by
    dsimp [g]
    have hlog_nn : 0 ≤ Real.log (1 + (Real.sqrt (δ K))⁻¹) :=
      Real.log_nonneg (by linarith [inv_nonneg.mpr (Real.sqrt_nonneg (δ K))])
    positivity
  have hg_anti : ∀ K₁ K₂ : ℕ, K₀ ≤ K₁ → K₁ ≤ K₂ → g K₂ ≤ g K₁ := fun K₁ K₂ hK1 hle => by
    have hd := hδ_anti K₁ K₂ hK1 hle
    have hd2_pos : 0 < δ K₂ := hδ_pos K₂ (le_trans hK1 hle)
    have hsq_le : Real.sqrt (δ K₂) ≤ Real.sqrt (δ K₁) := Real.sqrt_le_sqrt hd
    have hinv_ge : (Real.sqrt (δ K₁))⁻¹ ≤ (Real.sqrt (δ K₂))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr hd2_pos) hsq_le
    have hlog1_pos : 0 < Real.log (1 + (Real.sqrt (δ K₁))⁻¹) :=
      Real.log_pos (by linarith [inv_pos.mpr (Real.sqrt_pos.mpr (hδ_pos K₁ hK1))])
    have hlog_ge : Real.log (1 + (Real.sqrt (δ K₁))⁻¹) ≤ Real.log (1 + (Real.sqrt (δ K₂))⁻¹) :=
      Real.log_le_log (by linarith [inv_pos.mpr (Real.sqrt_pos.mpr (hδ_pos K₁ hK1))])
        (by linarith)
    have ht1 : C_r / (Real.log (1 + (Real.sqrt (δ K₂))⁻¹)) ^ r ≤
        C_r / (Real.log (1 + (Real.sqrt (δ K₁))⁻¹)) ^ r :=
      div_le_div_of_nonneg_left hCg_pos.le (pow_pos hlog1_pos r)
        (pow_le_pow_left₀ hlog1_pos.le hlog_ge r)
    have ht3 : (2 * (16000 : ℝ) ^ 2 + 2) / (2 : ℝ) ^ (K₂ / 16000) ≤
        (2 * (16000 : ℝ) ^ 2 + 2) / (2 : ℝ) ^ (K₁ / 16000) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.div_le_div_right hle))
    dsimp [g]; linarith
  have hshell : ∀ K : ℕ, K₀ ≤ K →
      dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K ≤ g K := by
    intro K hK
    set v : ℕ := K / 4
    have hK_floor : 2 * oddCPreExhaustionFloor c ≤ K := le_trans (le_max_right _ _) hK
    have hK_exp : K_exp ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
    have hK16 : 16000 ≤ K := le_trans hKexp16 hK_exp
    have hv1 : 1 ≤ v := by omega
    have hKv : oddCPreExhaustionFloor c + v ≤ K := by omega
    let g_K : ℕ → ℝ := fun _ => (⌊h K⌋₊ : ℝ)
    have hgK_mono : Monotone g_K := monotone_const
    have hshell_sub :
        dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K ≤
        dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) g_K) K := by
      unfold dyadicShellDensity dyadicShell
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Finset.card_le_card fun n hn => by
        rw [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
        refine ⟨hn.1, hn.2.1, ?_⟩
        have hfl_le : (⌊h K⌋₊ : ℝ) ≤ h K :=
          Nat.floor_le (le_trans (Real.exp_pos 4).le (le_trans hX₁_e4 (hh_ge_X1 K hK)))
        have hh_le_env : h K ≤ monoNatEnvelope f n :=
          le_trans (min_le_left _ _) (hmono_env hn.1.1)
        have hmem_orig : n ∈ OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f := hn.2
        rw [collatzExceptionalSetC_natCast_eq] at hmem_orig
        have hle_env : monoNatEnvelope f n ≤ max 0 (f n) := by
          unfold monoNatEnvelope
          have hinf : sInf {b : ℕ | ∃ k ≥ n, Nat.floor (max 0 (f k)) = b} ≤
              Nat.floor (max 0 (f n)) := Nat.sInf_le ⟨n, le_rfl, rfl⟩
          exact le_trans (by exact_mod_cast hinf) (Nat.floor_le (le_max_left 0 (f n)))
        have hmin_ge1 : (1 : ℝ) ≤ (collatzOrbitMinC c n : ℝ) := by
          have : 1 ≤ collatzOrbitMinC c n := by
            obtain ⟨t, ht⟩ := Nat.sInf_mem (⟨n, 0, rfl⟩ :
              (Set.range (fun t : ℕ => Nat.iterate (collatzShortcutC c) t n)).Nonempty)
            unfold collatzOrbitMinC
            rw [← ht]
            exact collatzShortcutC_iterate_pos c t hn.2.1
          exact_mod_cast this
        rw [collatzOrbitAbsMinC_natCast_eq]
        have hmax_lt : max 0 (f n) < (collatzOrbitMinC c n : ℝ) :=
          max_lt (by linarith) hmem_orig.2
        exact lt_of_le_of_lt (le_trans hfl_le hh_le_env) (lt_of_le_of_lt hle_env hmax_lt)
    have hlog_all : ∀ a < v,
        logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) g_K)
          (2 ^ (K - a + 1) - 1) ≤ δ K := fun a ha => by
      have hN_ge_half : 2 ^ (K / 2) ≤ 2 ^ (K - a + 1) - 1 := by
        have h1 : 2 ^ (K / 2 + 1) ≤ 2 ^ (K - a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 2 ^ (K / 2) + 1 ≤ 2 ^ (K / 2 + 1) := by
          rw [pow_succ']; have := Nat.one_le_pow (K / 2) 2 (by decide); omega
        omega
      have hN_ge_ceil : ⌈(h K) ^ α⌉₊ + 1 ≤ 2 ^ (K - a + 1) - 1 := by
        have hh_le_e : h K ≤ Real.exp (Real.sqrt (K : ℝ)) := min_le_right _ _
        have hh_pow : (h K) ^ α ≤ Real.exp (α * Real.sqrt (K : ℝ)) := by
          calc (h K) ^ α ≤ (Real.exp (Real.sqrt (K : ℝ))) ^ α :=
                Real.rpow_le_rpow (le_trans (Real.exp_pos 4).le (le_trans hX₁_e4 (hh_ge_X1 K hK)))
                  hh_le_e (by linarith)
            _ = Real.exp (α * Real.sqrt (K : ℝ)) := by
                rw [← Real.exp_mul, mul_comm]
        have hceil_lt : (⌈(h K) ^ α⌉₊ : ℝ) < (h K) ^ α + 1 :=
          Nat.ceil_lt_add_one (Real.rpow_nonneg
            (le_trans (Real.exp_pos 4).le (le_trans hX₁_e4 (hh_ge_X1 K hK))) _)
        have hR : (⌈(h K) ^ α⌉₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (K / 2) :=
          le_trans (by linarith) (hKexp K hK_exp)
        exact le_trans (by exact_mod_cast hR) hN_ge_half
      have hr := hlog_rate (h K) (hh_ge_X1 K hK) (2 ^ (K - a + 1) - 1) hN_ge_ceil
      have hlog_pref_le : 2 * logNorm ⌈(h K) ^ α⌉₊ / logNorm (2 ^ (K - a + 1) - 1) ≤
          C₂ / Real.sqrt (K : ℝ) := by
        have hnum : logNorm ⌈(h K) ^ α⌉₊ ≤ 2 * (α + 1) * Real.sqrt (K : ℝ) := by
          have hh_pos : 0 < h K := lt_of_lt_of_le (Real.exp_pos 4) (le_trans hX₁_e4 (hh_ge_X1 K hK))
          have hlog_h : Real.log (h K) ≤ Real.sqrt (K : ℝ) := by
            have := Real.log_le_log hh_pos (min_le_right (monoNatEnvelope f (2 ^ K)) _)
            rwa [Real.log_exp] at this
          have hceil_le : (⌈(h K) ^ α⌉₊ : ℝ) ≤ 2 * (h K) ^ α := by
            have h1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hh_pos.le α)
            have h2 : 1 ≤ (h K) ^ α :=
              Real.one_le_rpow (by linarith [Real.add_one_le_exp (4 : ℝ), le_trans hX₁_e4 (hh_ge_X1 K hK)]) (by linarith)
            linarith
          have hlog2 : Real.log 2 ≤ 1 := by
            have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
              _ = 1 := Real.log_exp 1
          have hsq1 : 1 ≤ Real.sqrt (K : ℝ) :=
            Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ K by omega))
          calc logNorm ⌈(h K) ^ α⌉₊
              ≤ 1 + Real.log (⌈(h K) ^ α⌉₊ : ℝ) := logNorm_le_one_add_log (by
                  have : 1 ≤ (h K) ^ α :=
                    Real.one_le_rpow (by linarith [Real.add_one_le_exp (4 : ℝ), le_trans hX₁_e4 (hh_ge_X1 K hK)]) (by linarith)
                  exact_mod_cast le_trans this (Nat.le_ceil _))
            _ ≤ 1 + Real.log (2 * (h K) ^ α) := by
                linarith [Real.log_le_log (by positivity : (0 : ℝ) < (⌈(h K) ^ α⌉₊ : ℝ)) hceil_le]
            _ = 1 + Real.log 2 + α * Real.log (h K) := by
                rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hh_pos]; ring
            _ ≤ 2 * (α + 1) * Real.sqrt (K : ℝ) := by nlinarith
        have hden : (K : ℝ) / 5 ≤ logNorm (2 ^ (K - a + 1) - 1) := by
          have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
          have h2h : (2 : ℝ) ^ (K / 2) ≤ ((2 ^ (K - a + 1) - 1 : ℕ) : ℝ) := by
            exact_mod_cast hN_ge_half
          calc (K : ℝ) / 5 ≤ ((K / 2 : ℕ) : ℝ) * Real.log 2 := by
                have : (K : ℝ) ≤ 2 * ((K / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show K ≤ 2 * (K / 2) + 1 by omega)
                have hKR : (16000 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK16
                nlinarith
            _ = Real.log ((2 : ℝ) ^ (K / 2)) := (Real.log_pow 2 (K / 2)).symm
            _ ≤ Real.log ((2 ^ (K - a + 1) - 1 : ℕ) : ℝ) := Real.log_le_log (by positivity) h2h
            _ ≤ logNorm (2 ^ (K - a + 1) - 1) := log_le_logNorm (le_trans (Nat.one_le_pow _ _ (by decide)) hN_ge_half)
        have hsqK : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) := Real.mul_self_sqrt (by positivity)
        have hsq_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < K by omega))
        have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
        calc 2 * logNorm ⌈(h K) ^ α⌉₊ / logNorm (2 ^ (K - a + 1) - 1)
            ≤ (2 * (2 * (α + 1) * Real.sqrt (K : ℝ))) / ((K : ℝ) / 5) :=
              div_le_div₀ (by positivity) (by linarith [hnum]) (by positivity) hden
          _ = C₂ / Real.sqrt (K : ℝ) := by
              have hne : Real.sqrt (K : ℝ) ≠ 0 := hsq_pos.ne'
              have hid : 2 * (2 * (α + 1) * Real.sqrt (K : ℝ)) /
                  ((Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ)) / 5) = C₂ / Real.sqrt (K : ℝ) := by
                dsimp [C₂]; field_simp [hne]; ring
              simpa only [hsqK] using hid
      have : logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) g_K)
          (2 ^ (K - a + 1) - 1) ≤
          2 * logNorm ⌈(h K) ^ α⌉₊ / logNorm (2 ^ (K - a + 1) - 1) + C₁ * (Real.log (h K)) ^ (-β) := hr
      dsimp [δ]; linarith
    have ht := (hsuper hc_odd hc3).1 g_K hgK_mono K v hv1 hKv (δ K) (hδ_pos K hK) hlog_all
    have hrem1 : (K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) ≤
        (16000 : ℝ) ^ 2 / (2 : ℝ) ^ (K / 16000) := by
      have hsub_ge : K / 4000 ≤ (K - v) / 2000 := by omega
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by norm_num) hsub_ge)).trans (sq_div_two_pow_4000_le K)
    have hrem2 : (2 : ℝ) / (2 : ℝ) ^ v ≤ (2 : ℝ) / (2 : ℝ) ^ (K / 16000) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    refine hshell_sub.trans (ht.trans ?_)
    dsimp [g, C_r]
    have hcomb : 2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000)) + 2 / (2 : ℝ) ^ v ≤
        (2 * (16000 : ℝ) ^ 2 + 2) / (2 : ℝ) ^ (K / 16000) := by
      calc 2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000)) + 2 / (2 : ℝ) ^ v
          ≤ 2 * ((16000 : ℝ) ^ 2 / (2 : ℝ) ^ (K / 16000)) + 2 / (2 : ℝ) ^ (K / 16000) := by
            linarith
        _ = (2 * (16000 : ℝ) ^ 2 + 2) / (2 : ℝ) ^ (K / 16000) := by ring
    linarith
  exact ⟨hshell, quantitative_dyadic_shell_to_finite_natDensity_bound
    (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K₀ g hg_nn hg_anti hshell⟩

/-! ## 4. Explicit `O(1 / (log (log N))^r)` Rate for `f(n) = exp((log n)^(1/4))` -/

/-- Specialisation of `odd_c_explicit_super_orlicz_finite_N_nat_density_rate` to
`f(n) = exp((log n)^(1/4))`, giving an explicit finite-`N` natural-density rate
`natDensity E N ≤ C_eff / (Real.log (Real.log (N : ℝ))) ^ r` for every `r ≥ 1` and `N ≥ N₀`. -/
theorem odd_c_subexp_quarter_explicit_loglog_finite_N_rate
    (hdec_all : AllLevelTwistedFourierDecay)
    {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (r : ℕ) (hr : 1 ≤ r) :
    let f : ℕ → ℝ := fun n => Real.exp ((Real.log (n : ℝ)) ^ (1 / 4 : ℝ))
    ∃ (N₀ : ℕ) (C_eff : ℝ), 16 ≤ N₀ ∧ 0 < C_eff ∧
      ∀ N : ℕ, N₀ ≤ N →
        natDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) N ≤
          C_eff / (Real.log (Real.log (N : ℝ))) ^ r := by
  intro f
  have hf_tend : Filter.Tendsto f Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  obtain ⟨K₀, C_r, C₁, C₂, β, hK₀16, hCr, hC₁, hC₂, hβ, _, hnat⟩ :=
    odd_c_explicit_super_orlicz_finite_N_nat_density_rate hdec_all hc_odd hc3 r hr f hf_tend
  let h : ℕ → ℝ := fun K => min (monoNatEnvelope f (2 ^ K)) (Real.exp (Real.sqrt (K : ℝ)))
  let δ : ℕ → ℝ := fun K => C₁ * (Real.log (h K)) ^ (-β) + C₂ / Real.sqrt (K : ℝ)
  let γ : ℝ := min (β / 4) (1 / 2)
  have hγ_pos : 0 < γ := lt_min (by linarith) (by norm_num)
  let C_δ : ℝ := C₁ * (Real.log 2) ^ (-β / 4) + C₂
  have hCδ_pos : 0 < C_δ := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have htend_log_pow : Filter.Tendsto (fun K : ℕ => (Real.log (K : ℝ)) ^ r / (K : ℝ) ^ (γ / 2))
      Filter.atTop (nhds 0) := by
    have h1 := isLittleO_log_rpow_rpow_atTop (r : ℝ) (by positivity : 0 < γ / 2)
    have h2 : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ (r : ℝ) / x ^ (γ / 2))
        Filter.atTop (nhds 0) := h1.tendsto_div_nhds_zero
    refine (h2.comp tendsto_natCast_atTop_atTop).congr fun K => ?_
    simp [Real.rpow_natCast]
  obtain ⟨K_a, hKa⟩ := Metric.tendsto_atTop.mp htend_log_pow (1 / Real.sqrt C_δ) (by positivity)
  have htend_c1 : Filter.Tendsto (fun K : ℕ => (Real.log (K : ℝ)) ^ r / (2 : ℝ) ^ (K / 16000))
      Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ (r : ℝ) / (2 : ℝ) ^ (x / 16000 - 1))
        Filter.atTop (nhds 0) := by
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have he := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero r
      refine squeeze_zero_norm'
        (a := fun x : ℝ => 2 * (16000 / Real.log 2) ^ r *
          (((Real.log 2 / 16000) * x) ^ r * Real.exp (-((Real.log 2 / 16000) * x))))
        (Filter.eventually_atTop.mpr ⟨Real.exp 1, fun x hx => ?_⟩) ?_
      · have hx1 : 1 ≤ x := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hx
        have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1
        have hlogx_le : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x)]
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_natCast]
        have hden_eq : (2 : ℝ) ^ (x / 16000 - 1) = (1 / 2 : ℝ) * Real.exp ((Real.log 2 / 16000) * x) := by
          rw [Real.rpow_sub (by norm_num), Real.rpow_one,
            Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          ring_nf
        rw [hden_eq]
        have hre : (Real.log x) ^ r / ((1 / 2 : ℝ) * Real.exp ((Real.log 2 / 16000) * x)) =
            (Real.log x) ^ r * (2 * (Real.exp ((Real.log 2 / 16000) * x))⁻¹) := by
          field_simp [Real.exp_ne_zero]
        rw [hre]
        calc (Real.log x) ^ r * (2 * (Real.exp ((Real.log 2 / 16000) * x))⁻¹)
            ≤ x ^ r * (2 * (Real.exp ((Real.log 2 / 16000) * x))⁻¹) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlogx hlogx_le r) (by positivity)
          _ = 2 * (16000 / Real.log 2) ^ r *
                (((Real.log 2 / 16000) * x) ^ r * Real.exp (-((Real.log 2 / 16000) * x))) := by
              rw [Real.exp_neg, mul_pow, div_pow, div_pow]; field_simp [hlog2.ne', Real.exp_ne_zero]
      · have hs := (he.comp (Filter.Tendsto.const_mul_atTop (by positivity : 0 < Real.log 2 / 16000)
          Filter.tendsto_id)).const_mul (2 * (16000 / Real.log 2) ^ r)
        simpa [mul_zero] using hs
    refine squeeze_zero (fun K => by positivity) (fun K => ?_)
      (h2.comp tendsto_natCast_atTop_atTop)
    simp only [Function.comp_apply, Real.rpow_natCast]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have : (K : ℝ) / 16000 - 1 ≤ ((K / 16000 : ℕ) : ℝ) := by
      have hdiv : K ≤ 16000 * (K / 16000) + 15999 := by omega
      have hR : (K : ℝ) ≤ 16000 * ((K / 16000 : ℕ) : ℝ) + 16000 := by exact_mod_cast (by omega : K ≤ 16000 * (K / 16000) + 16000)
      linarith
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) this).trans_eq (Real.rpow_natCast _ _)
  obtain ⟨K_b, hKb⟩ := Metric.tendsto_atTop.mp htend_c1 1 (by norm_num)
  let K_c : ℕ := Nat.ceil (Real.exp (4 * max 0 (Real.log (Real.sqrt ((2 : ℝ) ^ β * C_δ))) / γ)) + 16
  let K₁ : ℕ := max (max K₀ (max K_a K_b)) K_c
  let N₀ : ℕ := max 16 (2 ^ (2 * K₁))
  let C_eff : ℝ := (4 : ℝ) ^ r *
    (4 * (C_r / (γ / 4) ^ r + (2 : ℝ) ^ (β / 2)) + 2 * (2 * (16000 : ℝ) ^ 2 + 2) + 1)
  refine ⟨N₀, C_eff, le_max_left _ _, by positivity, fun N hN => ?_⟩
  have hN_pow : 2 ^ (2 * K₁) ≤ N := le_trans (le_max_right _ _) hN
  have hN_K0 : 2 ^ (2 * K₀) ≤ N :=
    le_trans (Nat.pow_le_pow_right (by decide)
      (by have : K₀ ≤ K₁ := le_trans (le_max_left _ _) (le_max_left _ _); omega)) hN_pow
  set L := Nat.log 2 N
  set K := L / 2
  have hL_ge : 2 * K₁ ≤ L :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by have := le_trans (le_max_left _ _) hN; omega)).mpr hN_pow
  have hK_ge : K₁ ≤ K := by omega
  have hK_K0 : K₀ ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK_ge
  have hK_Ka : K_a ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hK_ge)
  have hK_Kb : K_b ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hK_ge)
  have hK_Kc : K_c ≤ K := le_trans (le_max_right _ _) hK_ge
  have hK16 : 16000 ≤ K := le_trans hK₀16 hK_K0
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  -- Lower bound `h K ≥ (1 / 2) * exp((K * log 2)^(1/4))`
  have hf_le_h : (1 / 2 : ℝ) * Real.exp (((K : ℝ) * Real.log 2) ^ (1 / 4 : ℝ)) ≤ h K := by
    have hpow_ge2 : (2 : ℝ) ≤ Real.exp (((K : ℝ) * Real.log 2) ^ (1 / 4 : ℝ)) := by
      have h1 : (1 : ℝ) ≤ ((K : ℝ) * Real.log 2) ^ (1 / 4 : ℝ) := by
        have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hKR : (16000 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK16
        exact Real.one_le_rpow (by nlinarith) (by norm_num)
      linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_le_exp.mpr h1]
    refine le_min ?_ ?_
    · have hf_eq : f (2 ^ K) = Real.exp (((K : ℝ) * Real.log 2) ^ (1 / 4 : ℝ)) := by
        simp [f, Real.log_pow]
      have hne : {b : ℕ | ∃ k ≥ 2 ^ K, Nat.floor (max 0 (f k)) = b}.Nonempty :=
        ⟨Nat.floor (max 0 (f (2 ^ K))), 2 ^ K, le_rfl, rfl⟩
      have hmem := Nat.sInf_mem hne
      obtain ⟨k, hk_ge, hk_eq⟩ := hmem
      have hfl_ge : Nat.floor (f (2 ^ K)) ≤ sInf {b : ℕ | ∃ k ≥ 2 ^ K, Nat.floor (max 0 (f k)) = b} := by
        rw [← hk_eq]
        refine Nat.floor_mono ?_
        refine le_trans ?_ (le_max_right 0 (f k))
        exact Real.exp_le_exp.mpr (Real.rpow_le_rpow
          (Real.log_nonneg (by exact_mod_cast Nat.one_le_pow K 2 (by decide)))
          (Real.log_le_log (by positivity) (by exact_mod_cast hk_ge)) (by norm_num))
      have henv_ge : (Nat.floor (f (2 ^ K)) : ℝ) ≤ monoNatEnvelope f (2 ^ K) := by
        unfold monoNatEnvelope; exact_mod_cast hfl_ge
      have hsub1 : f (2 ^ K) - 1 < (Nat.floor (f (2 ^ K)) : ℝ) := by
        linarith [Nat.lt_floor_add_one (f (2 ^ K))]
      rw [hf_eq] at henv_ge hsub1
      linarith
    · have hhalf : (1 / 2 : ℝ) * Real.exp (((K : ℝ) * Real.log 2) ^ (1 / 4 : ℝ)) ≤
          Real.exp (((K : ℝ) * Real.log 2) ^ (1 / 4 : ℝ)) := by linarith
      refine hhalf.trans (Real.exp_le_exp.mpr ?_)
      have hlog2 : Real.log 2 ≤ 1 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
          _ = 1 := Real.log_exp 1
      have h1 : (K : ℝ) * Real.log 2 ≤ (K : ℝ) := by nlinarith
      calc ((K : ℝ) * Real.log 2) ^ (1 / 4 : ℝ) ≤ (K : ℝ) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ ≤ (K : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ K by omega)) (by norm_num)
        _ = Real.sqrt (K : ℝ) := (Real.sqrt_eq_rpow _).symm
  -- Upper bound `δ K ≤ C_δ * K^(-γ)` (absorbing the constant factor 1/2 cleanly)
  have hlogh_lb : (1 / 2 : ℝ) * ((K : ℝ) * Real.log 2) ^ (1 / 4 : ℝ) ≤ Real.log (h K) := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hKR : (16000 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK16
    have hq_ge2 : (2 : ℝ) ≤ ((K : ℝ) * Real.log 2) ^ (1 / 4 : ℝ) := by
      have h16 : (16 : ℝ) ≤ (K : ℝ) * Real.log 2 := by nlinarith
      calc (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
              ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ ((K : ℝ) * Real.log 2) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
    have hlog_half : -(1 : ℝ) ≤ Real.log (1 / 2 : ℝ) := by
      rw [one_div, Real.log_inv]
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have : Real.log 2 ≤ 1 := by
        simpa [Real.log_exp] using Real.log_le_log (by norm_num) h2e
      linarith
    have hstep := Real.log_le_log (by positivity) hf_le_h
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hstep
    linarith
  have hδ_le : δ K ≤ (2 : ℝ) ^ β * C_δ * (K : ℝ) ^ (-γ) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have ht1 : C₁ * (Real.log (h K)) ^ (-β) ≤
        (2 : ℝ) ^ β * C₁ * (Real.log 2) ^ (-β / 4) * (K : ℝ) ^ (-γ) := by
      have h1 : (Real.log (h K)) ^ (-β) ≤
          ((1 / 2 : ℝ) * ((K : ℝ) * Real.log 2) ^ (1 / 4 : ℝ)) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlogh_lb (by linarith)
      have h2 : ((1 / 2 : ℝ) * ((K : ℝ) * Real.log 2) ^ (1 / 4 : ℝ)) ^ (-β) =
          (2 : ℝ) ^ β * (Real.log 2) ^ (-β / 4) * (K : ℝ) ^ (-β / 4) := by
        rw [Real.mul_rpow (by norm_num) (by positivity),
          one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg,
          ← Real.rpow_mul (by positivity), mul_comm (K : ℝ) (Real.log 2),
          Real.mul_rpow hlog2_pos.le hK_pos.le]
        ring_nf
      have h3 : (K : ℝ) ^ (-β / 4) ≤ (K : ℝ) ^ (-γ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ K by omega))
          (by have := min_le_left (β / 4) (1 / 2); linarith)
      calc C₁ * (Real.log (h K)) ^ (-β)
          ≤ C₁ * ((2 : ℝ) ^ β * (Real.log 2) ^ (-β / 4) * (K : ℝ) ^ (-γ)) :=
            mul_le_mul_of_nonneg_left (h1.trans (h2.le.trans
              (mul_le_mul_of_nonneg_left h3 (by positivity)))) hC₁.le
        _ = (2 : ℝ) ^ β * C₁ * (Real.log 2) ^ (-β / 4) * (K : ℝ) ^ (-γ) := by ring
    have ht2 : C₂ / Real.sqrt (K : ℝ) ≤ (2 : ℝ) ^ β * C₂ * (K : ℝ) ^ (-γ) := by
      have h2β : (1 : ℝ) ≤ (2 : ℝ) ^ β := Real.one_le_rpow (by norm_num) hβ.le
      rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hK_pos.le]
      calc C₂ * (K : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ C₂ * (K : ℝ) ^ (-γ) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ K by omega))
              (by have := min_le_right (β / 4) (1 / 2); linarith)) hC₂.le
        _ ≤ (2 : ℝ) ^ β * (C₂ * (K : ℝ) ^ (-γ)) :=
            le_mul_of_one_le_left (by positivity) h2β
        _ = (2 : ℝ) ^ β * C₂ * (K : ℝ) ^ (-γ) := by ring
    dsimp [δ, C_δ]; linarith
  have hlogK_le_pow : (Real.log (K : ℝ)) ^ r ≤ (1 / Real.sqrt C_δ) * (K : ℝ) ^ (γ / 2) := by
    have ha := hKa K hK_Ka
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at ha
    exact (div_le_iff₀ (by positivity)).mp ha.le
  -- Bound the three terms in `g K` by `... / (log K)^r`
  have hsqrt_Kpow : Real.sqrt ((K : ℝ) ^ (-γ)) = (K : ℝ) ^ (-γ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hK_pos.le]
    exact congrArg (Real.rpow (K : ℝ)) (by ring)
  have hCδ'_pos : 0 < (2 : ℝ) ^ β * C_δ := by positivity
  have hlog_inv_ge : (γ / 4) * Real.log (K : ℝ) ≤ Real.log (1 + (Real.sqrt (δ K))⁻¹) := by
    have hδ_pos : 0 < δ K := by
      have hlogh_pos : 0 < Real.log (h K) := lt_of_lt_of_le (by positivity) hlogh_lb
      dsimp [δ]; positivity
    have hsq_le : Real.sqrt (δ K) ≤ Real.sqrt ((2 : ℝ) ^ β * C_δ) * (K : ℝ) ^ (-γ / 2) := by
      calc Real.sqrt (δ K) ≤ Real.sqrt ((2 : ℝ) ^ β * C_δ * (K : ℝ) ^ (-γ)) := Real.sqrt_le_sqrt hδ_le
        _ = Real.sqrt ((2 : ℝ) ^ β * C_δ) * Real.sqrt ((K : ℝ) ^ (-γ)) := Real.sqrt_mul hCδ'_pos.le _
        _ = Real.sqrt ((2 : ℝ) ^ β * C_δ) * (K : ℝ) ^ (-γ / 2) := by rw [hsqrt_Kpow]
    have hinv_ge : (1 / Real.sqrt ((2 : ℝ) ^ β * C_δ)) * (K : ℝ) ^ (γ / 2) ≤ (Real.sqrt (δ K))⁻¹ := by
      have h1 := inv_anti₀ (Real.sqrt_pos.mpr hδ_pos) hsq_le
      refine le_trans ?_ h1
      rw [mul_inv, ← Real.rpow_neg hK_pos.le, one_div]
      exact le_of_eq (congrArg (fun e : ℝ => (Real.sqrt ((2 : ℝ) ^ β * C_δ))⁻¹ * (K : ℝ) ^ e) (by ring))
    have hKc_log : 4 * max 0 (Real.log (Real.sqrt ((2 : ℝ) ^ β * C_δ))) / γ ≤ Real.log (K : ℝ) := by
      have h1 : Real.exp (4 * max 0 (Real.log (Real.sqrt ((2 : ℝ) ^ β * C_δ))) / γ) ≤ (K : ℝ) := by
        have : Nat.ceil (Real.exp (4 * max 0 (Real.log (Real.sqrt ((2 : ℝ) ^ β * C_δ))) / γ)) ≤ K := by omega
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
      have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
    have hlog_sq_le : Real.log (Real.sqrt ((2 : ℝ) ^ β * C_δ)) ≤ (γ / 4) * Real.log (K : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hKc_log (by positivity : 0 ≤ γ / 4)
      have heq : (γ / 4) * (4 * max 0 (Real.log (Real.sqrt ((2 : ℝ) ^ β * C_δ))) / γ) =
          max 0 (Real.log (Real.sqrt ((2 : ℝ) ^ β * C_δ))) := by field_simp [hγ_pos.ne']
      linarith [le_max_right 0 (Real.log (Real.sqrt ((2 : ℝ) ^ β * C_δ)))]
    have hbound : (1 / Real.sqrt ((2 : ℝ) ^ β * C_δ)) * (K : ℝ) ^ (γ / 2) ≤ 1 + (Real.sqrt (δ K))⁻¹ := by linarith
    have hlog_lb := Real.log_le_log (by positivity) hbound
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hK_pos,
      one_div, Real.log_inv] at hlog_lb
    linarith [hlog_lb, hlog_sq_le]
  have hterm1_K : C_r / (Real.log (1 + (Real.sqrt (δ K))⁻¹)) ^ r ≤
      (C_r / (γ / 4) ^ r) / (Real.log (K : ℝ)) ^ r := by
    calc C_r / (Real.log (1 + (Real.sqrt (δ K))⁻¹)) ^ r
        ≤ C_r / ((γ / 4) * Real.log (K : ℝ)) ^ r :=
          div_le_div_of_nonneg_left hCr.le (by positivity)
            (pow_le_pow_left₀ (by positivity) hlog_inv_ge r)
      _ = (C_r / (γ / 4) ^ r) / (Real.log (K : ℝ)) ^ r := by rw [mul_pow, div_div]
  have hterm2_K : Real.sqrt (δ K) ≤ (2 : ℝ) ^ (β / 2) / (Real.log (K : ℝ)) ^ r := by
    have hsq_le : Real.sqrt (δ K) ≤ Real.sqrt ((2 : ℝ) ^ β * C_δ) * (K : ℝ) ^ (-γ / 2) := by
      calc Real.sqrt (δ K) ≤ Real.sqrt ((2 : ℝ) ^ β * C_δ * (K : ℝ) ^ (-γ)) := Real.sqrt_le_sqrt hδ_le
        _ = Real.sqrt ((2 : ℝ) ^ β * C_δ) * Real.sqrt ((K : ℝ) ^ (-γ)) := Real.sqrt_mul hCδ'_pos.le _
        _ = Real.sqrt ((2 : ℝ) ^ β * C_δ) * (K : ℝ) ^ (-γ / 2) := by rw [hsqrt_Kpow]
    have hsq_2β : Real.sqrt ((2 : ℝ) ^ β) = (2 : ℝ) ^ (β / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
      exact congrArg (Real.rpow 2) (by ring)
    refine hsq_le.trans ?_
    rw [le_div_iff₀ (by positivity), Real.sqrt_mul (by positivity), hsq_2β]
    calc (2 : ℝ) ^ (β / 2) * Real.sqrt C_δ * (K : ℝ) ^ (-γ / 2) * (Real.log (K : ℝ)) ^ r
        ≤ (2 : ℝ) ^ (β / 2) * Real.sqrt C_δ * (K : ℝ) ^ (-γ / 2) *
            ((1 / Real.sqrt C_δ) * (K : ℝ) ^ (γ / 2)) :=
          mul_le_mul_of_nonneg_left hlogK_le_pow (by positivity)
      _ = (2 : ℝ) ^ (β / 2) * ((K : ℝ) ^ (-γ / 2) * (K : ℝ) ^ (γ / 2)) := by
          field_simp [(Real.sqrt_pos.mpr hCδ_pos).ne']
      _ = (2 : ℝ) ^ (β / 2) := by
          rw [← Real.rpow_add hK_pos, show -γ / 2 + γ / 2 = 0 by ring, Real.rpow_zero, mul_one]
  have hterm3_K : (2 * (16000 : ℝ) ^ 2 + 2) / (2 : ℝ) ^ (K / 16000) ≤
      (2 * (16000 : ℝ) ^ 2 + 2) / (Real.log (K : ℝ)) ^ r := by
    have hb := hKb K hK_Kb
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hb
    have hlt : (Real.log (K : ℝ)) ^ r ≤ (2 : ℝ) ^ (K / 16000) :=
      ((div_lt_one (by positivity)).mp hb).le
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hlt
  have htail_K : (1 / 2 : ℝ) ^ (L - K) ≤ 1 / (Real.log (K : ℝ)) ^ r := by
    have h1 : (1 / 2 : ℝ) ^ (L - K) ≤ 1 / (2 : ℝ) ^ (K / 16000) := by
      rw [one_div, inv_pow, ← one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have hb := hKb K hK_Kb
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hb
    have hlt : (Real.log (K : ℝ)) ^ r ≤ (2 : ℝ) ^ (K / 16000) :=
      ((div_lt_one (by positivity)).mp hb).le
    exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hlt)
  -- Compare `Real.log (Real.log N) ≤ 4 * Real.log K`
  have hll_le : Real.log (Real.log (N : ℝ)) ≤ 4 * Real.log (K : ℝ) := by
    have hN_lt : (N : ℝ) < (2 : ℝ) ^ (L + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    have hL1_le : (L + 1 : ℝ) ≤ 3 * (K : ℝ) := by
      exact_mod_cast (show L + 1 ≤ 3 * K by omega)
    have hlogN_le : Real.log (N : ℝ) ≤ 3 * (K : ℝ) := by
      have h1 := Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) hN_lt.le
      rw [Real.log_pow] at h1
      push_cast at h1
      have hlog2 : Real.log 2 ≤ 1 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
          _ = 1 := Real.log_exp 1
      nlinarith
    have hlog3 : Real.log 3 ≤ Real.log (K : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (show 3 ≤ K by omega))
    have hlogN_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < N by have := le_trans (le_max_left _ _) hN; omega))
    calc Real.log (Real.log (N : ℝ))
        ≤ Real.log (3 * (K : ℝ)) := Real.log_le_log hlogN_pos hlogN_le
      _ = Real.log 3 + Real.log (K : ℝ) := Real.log_mul (by norm_num) hK_pos.ne'
      _ ≤ 4 * Real.log (K : ℝ) := by linarith
  have hinv_log : 1 / (Real.log (K : ℝ)) ^ r ≤ (4 : ℝ) ^ r / (Real.log (Real.log (N : ℝ))) ^ r := by
    have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by
      have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hN)
      have he : Real.exp 1 < Real.log (N : ℝ) := by
        have h1 : (2.72 : ℝ) < Real.log 16 := by
          have := Real.log_two_gt_d9
          have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
          rw [h16, Real.log_pow]; norm_num; linarith
        linarith [Real.exp_one_lt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 16) hN16]
      exact Real.log_pos (lt_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) he)
    calc 1 / (Real.log (K : ℝ)) ^ r
        = (4 : ℝ) ^ r / (4 * Real.log (K : ℝ)) ^ r := by
          rw [mul_pow]; field_simp [show (4 : ℝ) ^ r ≠ 0 by positivity]
      _ ≤ (4 : ℝ) ^ r / (Real.log (Real.log (N : ℝ))) ^ r :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ hll_pos.le hll_le r)
  have hnat_K := hnat N hN_K0
  have hcomb : 2 * (2 * (C_r / (Real.log (1 + (Real.sqrt (δ K))⁻¹)) ^ r + Real.sqrt (δ K)) +
      (2 * (16000 : ℝ) ^ 2 + 2) / (2 : ℝ) ^ (K / 16000)) + (1 / 2 : ℝ) ^ (L - K) ≤
      (4 * (C_r / (γ / 4) ^ r + (2 : ℝ) ^ (β / 2)) + 2 * (2 * (16000 : ℝ) ^ 2 + 2) + 1) /
        (Real.log (K : ℝ)) ^ r := by
    calc 2 * (2 * (C_r / (Real.log (1 + (Real.sqrt (δ K))⁻¹)) ^ r + Real.sqrt (δ K)) +
          (2 * (16000 : ℝ) ^ 2 + 2) / (2 : ℝ) ^ (K / 16000)) + (1 / 2 : ℝ) ^ (L - K)
        ≤ 2 * (2 * ((C_r / (γ / 4) ^ r) / (Real.log (K : ℝ)) ^ r +
            (2 : ℝ) ^ (β / 2) / (Real.log (K : ℝ)) ^ r) +
          (2 * (16000 : ℝ) ^ 2 + 2) / (Real.log (K : ℝ)) ^ r) + 1 / (Real.log (K : ℝ)) ^ r := by
            linarith [hterm1_K, hterm2_K, hterm3_K, htail_K]
      _ = (4 * (C_r / (γ / 4) ^ r + (2 : ℝ) ^ (β / 2)) + 2 * (2 * (16000 : ℝ) ^ 2 + 2) + 1) /
            (Real.log (K : ℝ)) ^ r := by ring
  have hcomb_mul : 2 * (2 * (C_r / (Real.log (1 + (Real.sqrt (δ K))⁻¹)) ^ r + Real.sqrt (δ K)) +
      (2 * (16000 : ℝ) ^ 2 + 2) / (2 : ℝ) ^ (K / 16000)) + (1 / 2 : ℝ) ^ (L - K) ≤
      (4 * (C_r / (γ / 4) ^ r + (2 : ℝ) ^ (β / 2)) + 2 * (2 * (16000 : ℝ) ^ 2 + 2) + 1) *
        (1 / (Real.log (K : ℝ)) ^ r) := by
    rw [mul_one_div]; exact hcomb
  have hfin : 2 * (2 * (C_r / (Real.log (1 + (Real.sqrt (δ K))⁻¹)) ^ r + Real.sqrt (δ K)) +
      (2 * (16000 : ℝ) ^ 2 + 2) / (2 : ℝ) ^ (K / 16000)) + (1 / 2 : ℝ) ^ (L - K) ≤
      C_eff / (Real.log (Real.log (N : ℝ))) ^ r := by
    dsimp only [C_eff]
    calc 2 * (2 * (C_r / (Real.log (1 + (Real.sqrt (δ K))⁻¹)) ^ r + Real.sqrt (δ K)) +
            (2 * (16000 : ℝ) ^ 2 + 2) / (2 : ℝ) ^ (K / 16000)) + (1 / 2 : ℝ) ^ (L - K)
        ≤ (4 * (C_r / (γ / 4) ^ r + (2 : ℝ) ^ (β / 2)) + 2 * (2 * (16000 : ℝ) ^ 2 + 2) + 1) *
              (1 / (Real.log (K : ℝ)) ^ r) := hcomb_mul
      _ ≤ (4 * (C_r / (γ / 4) ^ r + (2 : ℝ) ^ (β / 2)) + 2 * (2 * (16000 : ℝ) ^ 2 + 2) + 1) *
            ((4 : ℝ) ^ r / (Real.log (Real.log (N : ℝ))) ^ r) :=
          mul_le_mul_of_nonneg_left hinv_log (by positivity)
      _ = (4 : ℝ) ^ r *
            (4 * (C_r / (γ / 4) ^ r + (2 : ℝ) ^ (β / 2)) + 2 * (2 * (16000 : ℝ) ^ 2 + 2) + 1) /
            (Real.log (Real.log (N : ℝ))) ^ r := by ring
  exact hnat_K.trans hfin

/-! ## 5. Principal Declaration (`PT #256`, Track `1A-v` Closure) -/

/-- **Principal Declaration (`PT #256`, Track `1A-v` Closure):**
Under `AllLevelTwistedFourierDecay` alone, for every odd `c : ℕ` with `c % 3 ≠ 0`:
1. Both `periodicSeedSetC c` and `periodicSeedSetAboveC c` satisfy `HasDyadicShellDecay` and
   `HasNaturalDensityZero`.
2. Post-exhaustion super-dyadic (`δ > 1`) non-dropping shell decay yields explicit global
   ceilings `(S_max, X_max)` bounding all positive periodic `3x + c` seeds.
3. Explicit `f(N)` quantitative finite-`N` natural-density-`1` convergence rates hold for
   every `r ≥ 1` and every diverging `f : ℕ → ℝ`, specialising to `O(1 / (log (log N))^r)`
   for `f(n) = exp((log n)^(1/4))`.
4. Explicit compatibility with `3x + 5`'s finite-cycle witnesses `{1, 5, 19, 23}` and
   `collatz_conjecture_closed = false`. -/
theorem odd_c_periodic_frontier_and_explicit_quant_nat_density_core
    (hdec_all : AllLevelTwistedFourierDecay)
    {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    ((HasDyadicShellDecay (periodicSeedSetC c) ∧ HasNaturalDensityZero (periodicSeedSetC c)) ∧
      (HasDyadicShellDecay (periodicSeedSetAboveC c) ∧
        HasNaturalDensityZero (periodicSeedSetAboveC c))) ∧
    (∀ (k₁ : ℕ) (δ : ℝ), 1 < δ →
      (∀ k ≥ k₁,
        (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)).card : ℝ) ≤
          (2 : ℝ) ^ ((1 - δ) * (k : ℝ))) →
      ∃ S_max X_max : ℕ, ∀ n S : ℕ, 1 ≤ n → 1 ≤ S →
        Nat.iterate (collatzShortcutC c) S n = n →
        minimalShortcutPeriodC c n ≤ S_max ∧ n ≤ X_max) ∧
    (∀ (r : ℕ), 1 ≤ r → ∀ (f : ℕ → ℝ), Filter.Tendsto f Filter.atTop Filter.atTop →
      ∃ (K₀ : ℕ) (C_r C₁ C₂ β : ℝ), 16000 ≤ K₀ ∧ 0 < C_r ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < β ∧
        let h : ℕ → ℝ := fun K => min (monoNatEnvelope f (2 ^ K)) (Real.exp (Real.sqrt (K : ℝ)))
        let δ : ℕ → ℝ := fun K => C₁ * (Real.log (h K)) ^ (-β) + C₂ / Real.sqrt (K : ℝ)
        let g : ℕ → ℝ := fun K =>
          2 * (C_r / (Real.log (1 + (Real.sqrt (δ K))⁻¹)) ^ r + Real.sqrt (δ K)) +
            (2 * (16000 : ℝ) ^ 2 + 2) / (2 : ℝ) ^ (K / 16000)
        (∀ K : ℕ, K₀ ≤ K →
          dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K ≤ g K) ∧
        (∀ N : ℕ, 2 ^ (2 * K₀) ≤ N →
          let L := Nat.log 2 N
          natDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) N ≤
            2 * g (L / 2) + (1 / 2 : ℝ) ^ (L - L / 2))) ∧
    (∀ (r : ℕ), 1 ≤ r →
      let f : ℕ → ℝ := fun n => Real.exp ((Real.log (n : ℝ)) ^ (1 / 4 : ℝ))
      ∃ (N₀ : ℕ) (C_eff : ℝ), 16 ≤ N₀ ∧ 0 < C_eff ∧
        ∀ N : ℕ, N₀ ≤ N →
          natDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) N ≤
            C_eff / (Real.log (Real.log (N : ℝ))) ^ r) ∧
    (1 ∈ periodicSeedSetC 5 ∧ 5 ∈ periodicSeedSetC 5 ∧
      19 ∈ periodicSeedSetAboveC 5 ∧ 23 ∈ periodicSeedSetAboveC 5) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  have hper := odd_c_periodic_seed_nat_density_zero_of_fourier_decay hdec_all hc_odd hc3
  have hfive := five_periodic_seed_witnesses_and_frontier_compatibility
  exact ⟨⟨hper.2.1, hper.2.2⟩,
    odd_c_post_exhaustion_super_dyadic_discharges_effective_frontier c,
    fun r hr f hf => odd_c_explicit_super_orlicz_finite_N_nat_density_rate hdec_all hc_odd hc3 r hr f hf,
    fun r hr => odd_c_subexp_quarter_explicit_loglog_finite_N_rate hdec_all hc_odd hc3 r hr,
    hfive.1,
    ⟨false, rfl⟩⟩

end
end PostTaoBridge.OddCExplicitQuantNatDensityRateCore

/- APAF Bioinformatics | OddCExplicitQuantNatDensityRateCore.lean | Approved | 2026-12-26 -/
