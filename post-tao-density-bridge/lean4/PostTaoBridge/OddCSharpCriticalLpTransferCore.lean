/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import PostTaoBridge.OddCSharpCriticalLpBase
import PostTaoBridge.OddCSuperOrliczNaturalDensityCore

/-!
# Odd-`c` Sharp Critical `L^p` Transfer & Track A5 Critical `L^2` Endpoint (`PT #255`)

Closes Track `1A-iv` uniformly for every odd `c : ℕ` with `c % 2 = 1` and `c % 3 ≠ 0`, with all
`L^p` / `L^2` constants independent of `c` (`collatz_conjecture_closed = false`):
1. `odd_c_critical_lp_full_dyadic_shell_of_narrow` and
   `odd_c_unconditional_critical_lp_full_dyadic_shell_transfer_bound`: explicit finite-shell
   polynomial transfer `O(δ^(1 - 1/p)) + O((K - v)^(-γ))` for every `p ∈ (1, 2)` (both monotone
   `g` and arbitrary `f` via `monoNatEnvelope f`) above `max (oddCPreExhaustionFloor c) K_base + v`.
2. `odd_c_critical_lp_asymptotic_of_full_dyadic_shell` and
   `odd_c_unconditional_critical_lp_asymptotic_shell_density_bound`: asymptotic `∀ᶠ K` bound
   `2 * C_p * δ^(1 - 1/p) + ε` with `c`-independent `C_p`.
3. `odd_c_double_exp_critical_lp_asymptotic_explicit` and
   `odd_c_critical_l2_subpoly_asymptotic_shell_density_bound`: Track A5 critical `p = 2`
   sub-polynomial endpoint under `DoubleExpTwistedFourierDecay` with `c`-independent `C_0, C_1`.
4. **`odd_c_sharp_critical_lp_and_l2_endpoint_core`** (`PT #255`): bundles the `L^{4/3}` ratio
   moment, sharp critical `L^p` full and asymptotic transfers (from `AllLevelTwistedFourierDecay`
   alone), and the conditional-on-`DoubleExpTwistedFourierDecay` critical `L^2` endpoint.
-/

namespace PostTaoBridge.OddCSharpCriticalLpTransferCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.SyracuseMutualInfoCriteria
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.UnconditionalPolynomialNaturalDensity
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedMultiscaleL1Decay
open PostTaoBridge.PreExhaustionCosetDriftWeight
open PostTaoBridge.PreExhaustionOrliczShellBridge
open PostTaoBridge.UnifiedSyracuseFrontierBridge
open PostTaoBridge.TwistedMultiscaleDiffL1
open PostTaoBridge.TwistedDifferenceLpEnvelope
open PostTaoBridge.NegBinGaussianWindow
open PostTaoBridge.OrliczGreenTauberianBridge
open PostTaoBridge.DoubleExpStationaryLp
open PostTaoBridge.SharpCriticalLpTransfer
open PostTaoBridge.CriticalL2SubpolyEndpoint
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCLogAveragingPassOptBase
open PostTaoBridge.OddCPreExhaustionGreenBase
open PostTaoBridge.OddCSuperOrliczNaturalDensityCore
open PostTaoBridge.OddCSharpCriticalLpBase

noncomputable section

/-! ## 1. Finite-Shell Odd-`c` Sharp Critical `L^p` (`p ∈ (1, 2)`) Transfer -/

private lemma oddC_exc_subset_monoEnv (c : ℕ) (f : ℕ → ℝ) :
    OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f ⊆
      OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) (monoNatEnvelope f) := by
  rw [collatzExceptionalSetC_natCast_eq c f, collatzExceptionalSetC_natCast_eq c (monoNatEnvelope f)]
  intro n ⟨hn1, hfn_lt⟩
  refine ⟨hn1, ?_⟩
  let S : Set ℕ := {b : ℕ | ∃ k ≥ n, Nat.floor (max 0 (f k)) = b}
  have hle_R : ((sInf S : ℕ) : ℝ) ≤ (Nat.floor (max 0 (f n)) : ℝ) := by
    exact_mod_cast Nat.sInf_le (s := S) ⟨n, le_rfl, rfl⟩
  have hfl_le : (Nat.floor (max 0 (f n)) : ℝ) ≤ max 0 (f n) :=
    Nat.floor_le (le_max_left 0 (f n))
  have hmin_ge1 : (1 : ℝ) ≤ (collatzOrbitMinC c n : ℝ) := by
    obtain ⟨t₀, ht₀⟩ : collatzOrbitMinC c n ∈ Set.range (fun t : ℕ => (collatzShortcutC c)^[t] n) :=
      Nat.sInf_mem ⟨n, 0, rfl⟩
    have hpos : ∀ (t m : ℕ), 1 ≤ m → 1 ≤ (collatzShortcutC c)^[t] m := by
      intro t; induction t with
      | zero => intro m hm; simpa using hm
      | succ u ih =>
        intro m hm; rw [Function.iterate_succ_apply]
        exact ih _ (by unfold collatzShortcutC; split_ifs <;> omega)
    exact_mod_cast (ht₀ ▸ hpos t₀ n hn1 : 1 ≤ collatzOrbitMinC c n)
  change (monoNatEnvelope f n) < (collatzOrbitMinC c n : ℝ)
  have hle_R' : monoNatEnvelope f n ≤ (Nat.floor (max 0 (f n)) : ℝ) := hle_R
  rcases le_or_gt (f n) 0 with hneg | hpos_f
  · rw [max_eq_left hneg] at hfl_le hle_R'; linarith
  · rw [max_eq_right hpos_f.le] at hfl_le hle_R'; linarith

theorem odd_c_critical_lp_full_dyadic_shell_of_narrow
    (p : ℝ) (hp1 : 1 < p) (hp2 : p < 2)
    (s₀ : ℕ) (C_narrow C_nb : ℝ) (hCn_pos : 0 < C_narrow) (hCnb_pos : 0 < C_nb)
    (h_narrow : let η : ℝ := (2 - p) / (4 * p ^ 2);
      ∀ (c : ℤ), c % 3 ≠ 0 → ∀ s : ℕ, s₀ ≤ s →
        (∀ a ∈ narrowDriftSlice η s,
          (1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s), (modularSliceDensityC c s a w) ^ p ≤ C_narrow) ∧
        (∑ a ∈ canonicalDriftSlice s \ narrowDriftSlice η s,
          syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLawC c s (3 * s + 1)) a ≤
            C_nb * (s : ℝ) ^ (-(η / 32)))) :
    let η : ℝ := (2 - p) / (4 * p ^ 2)
    let γ : ℝ := (2 - p) / (128 * p ^ 2)
    let C_p : ℝ := 1 + (2 : ℝ) ^ p * (12 * (30000 : ℝ) ^ (p - 1) * C_narrow)
    let C_tail : ℝ := 24 * C_nb * (20 : ℝ) ^ (η / 32)
    ∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
      (∀ (g : ℕ → ℝ), Monotone g →
        ∀ (K v : ℕ), 1 ≤ v → max (oddCPreExhaustionFloor c) (10 * s₀) + v ≤ K →
          ∀ (δ : ℝ), 0 < δ →
            (∀ a < v,
              logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) g)
                (2 ^ (K - a + 1) - 1) ≤ δ) →
            dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) g) K ≤
              2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
                C_p * δ ^ (1 - 1 / p) + C_tail * ((K - v : ℕ) : ℝ) ^ (-γ)) + 2 / (2 : ℝ) ^ v) ∧
      (∀ (f : ℕ → ℝ) (K v : ℕ), 1 ≤ v → max (oddCPreExhaustionFloor c) (10 * s₀) + v ≤ K →
        ∀ (δ : ℝ), 0 < δ →
          (∀ a < v,
            logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) (monoNatEnvelope f))
              (2 ^ (K - a + 1) - 1) ≤ δ) →
          dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K ≤
            2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
              C_p * δ ^ (1 - 1 / p) + C_tail * ((K - v : ℕ) : ℝ) ^ (-γ)) + 2 / (2 : ℝ) ^ v) := by
  intro η γ C_p C_tail c hc_odd hc3
  have hη0 : 0 < η := div_pos (by linarith) (by positivity)
  have hγ_eq : γ = η / 32 := by dsimp [γ, η]; ring
  have hc3Z : (c : ℤ) % 3 ≠ 0 := by omega
  have hCp_pos : 0 < C_p := by positivity
  have hCtail_pos : 0 < C_tail := by positivity
  have hodd_step : ∀ (g : ℕ → ℝ), Monotone g →
      ∀ (m : ℕ), max (oddCPreExhaustionFloor c) (10 * s₀) ≤ m → ∀ (δ : ℝ), 0 < δ →
        logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) g)
          (2 ^ (m + 1) - 1) ≤ δ →
        (((oddDyadicShell (m + 1)).filter
          (· ∈ OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) g)).card : ℝ) /
          (2 : ℝ) ^ m ≤
          (m : ℝ) ^ 2 / (2 : ℝ) ^ (m / 2000) + C_p * δ ^ (1 - 1 / p) + C_tail * (m : ℝ) ^ (-γ) := by
    intro g hg m hm δ hδ hlog_le
    have hm_fl : oddCPreExhaustionFloor c ≤ m := le_trans (le_max_left _ _) hm
    have hm_s0 : 10 * s₀ ≤ m := le_trans (le_max_right _ _) hm
    have hm2000 : 2000 ≤ m := le_trans (le_max_left _ _) hm_fl
    obtain ⟨hW_ne, hA_sub, hA_noninc⟩ := preExhaustionGoodSeedsC_invariants (c := c) hm_fl
    let M : ℝ := δ ^ (-(1 / p))
    have hM_pos : 0 < M := Real.rpow_pos_of_pos hδ _
    have htaub := oddC_green_odd_shell_tauberian_bound hc_odd g hg m (by omega)
      (preExhaustionGoodSeedsC c m) (preExhaustionWindow m) hW_ne hA_sub hA_noninc M hM_pos
    have hM_log : M * logDensityAt
        (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) g) (2 ^ (m + 1) - 1) ≤
        δ ^ (1 - 1 / p) := by
      have hid : M * δ = δ ^ (1 - 1 / p) := by
        dsimp [M]; conv_lhs => rhs; rw [← Real.rpow_one δ]
        rw [← Real.rpow_add hδ]; congr 1; ring
      exact (mul_le_mul_of_nonneg_left hlog_le hM_pos.le).trans_eq hid
    have hMp_eq : (2 : ℝ) ^ p / M ^ (p - 1) = (2 : ℝ) ^ p * δ ^ (1 - 1 / p) := by
      dsimp [M]
      rw [← Real.rpow_mul hδ.le, div_eq_mul_inv, ← Real.rpow_neg hδ.le]
      congr 2; field_simp [(by linarith : p ≠ 0)]
    have hui := oddC_preOrlicz_syrGreenRNC_split_tail_bound hc_odd hc3 p η C_narrow C_nb s₀ m
      hp1 hη0 hCn_pos hCnb_pos hm_fl hm_s0
      (fun s hs => (h_narrow (c : ℤ) hc3Z s hs).1)
      (fun s hs => (h_narrow (c : ℤ) hc3Z s hs).2) M hM_pos
    dsimp only at hui
    rw [hMp_eq, show (m : ℝ) ^ (-(η / 32)) = (m : ℝ) ^ (-γ) by rw [hγ_eq]] at hui
    have hrem := preExhaustion_shell_remainder_exp_bound_c hc_odd hm2000
    dsimp only [C_p, C_tail]; linarith
  have hmono_bd : ∀ (g : ℕ → ℝ), Monotone g →
      ∀ (K v : ℕ), 1 ≤ v → max (oddCPreExhaustionFloor c) (10 * s₀) + v ≤ K →
        ∀ (δ : ℝ), 0 < δ →
          (∀ a < v,
            logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) g)
              (2 ^ (K - a + 1) - 1) ≤ δ) →
          dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) g) K ≤
            2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
              C_p * δ ^ (1 - 1 / p) + C_tail * ((K - v : ℕ) : ℝ) ^ (-γ)) + 2 / (2 : ℝ) ^ v := by
    intro g hg K v hv1 hKv δ hδ hlog_all
    have h2000v : 2000 + v ≤ K := by
      have h1 : oddCPreExhaustionFloor c ≤ max (oddCPreExhaustionFloor c) (10 * s₀) := le_max_left _ _
      have h2 : 2000 ≤ oddCPreExhaustionFloor c := le_max_left _ _
      omega
    refine (oddC_shell_transfer_to_full_dyadic_shell c g hg K v hv1 h2000v
      (C_p * δ ^ (1 - 1 / p) + C_tail * ((K - v : ℕ) : ℝ) ^ (-γ)) (by positivity)
      (fun a ha => ?_)).trans_eq (by ring)
    have hKa_ge : max (oddCPreExhaustionFloor c) (10 * s₀) ≤ K - a := by omega
    have hKv_pos : (0 : ℝ) < ((K - v : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K - v)
    have hrpow_le : ((K - a : ℕ) : ℝ) ^ (-γ) ≤ ((K - v : ℕ) : ℝ) ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos hKv_pos (by exact_mod_cast (by omega : K - v ≤ K - a))
        (by rw [hγ_eq]; linarith)
    have ho := hodd_step g hg (K - a) hKa_ge δ hδ (hlog_all a ha)
    have hmul := mul_le_mul_of_nonneg_left hrpow_le hCtail_pos.le
    linarith
  refine ⟨hmono_bd, fun f K v hv1 hKv δ hδ hlog_all => ?_⟩
  obtain ⟨hmono_env, _, _⟩ := monoNatEnvelope_monotone_and_exceptional_subset f
  have hsub_env := oddC_exc_subset_monoEnv c f
  have hsub_shell :
      dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K ≤
        dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ)
          (monoNatEnvelope f)) K := by
    unfold dyadicShellDensity dyadicShell
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Finset.card_le_card fun x hx => by
      rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hsub_env hx.2⟩
  exact hsub_shell.trans (hmono_bd (monoNatEnvelope f) hmono_env K v hv1 hKv δ hδ hlog_all)

/-- Uniform odd-`c` (`c % 2 = 1`, `c % 3 ≠ 0`) sharp critical `L^p` (`p ∈ (1, 2)`) full
dyadic-shell transfer bound under `AllLevelTwistedFourierDecay` alone, with `c`-independent
`K_base`, `C_p`, and `C_tail`. -/
theorem odd_c_unconditional_critical_lp_full_dyadic_shell_transfer_bound
    (hdec_all : AllLevelTwistedFourierDecay)
    (p : ℝ) (hp1 : 1 < p) (hp2 : p < 2) :
    let γ : ℝ := (2 - p) / (128 * p ^ 2)
    ∃ K_base : ℕ, 2000 ≤ K_base ∧ ∃ C_p : ℝ, 0 < C_p ∧ ∃ C_tail : ℝ, 0 < C_tail ∧
      ∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
        (∀ (g : ℕ → ℝ), Monotone g →
          ∀ (K v : ℕ), 1 ≤ v → max (oddCPreExhaustionFloor c) K_base + v ≤ K →
            ∀ (δ : ℝ), 0 < δ →
              (∀ a < v,
                logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) g)
                  (2 ^ (K - a + 1) - 1) ≤ δ) →
              dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) g) K ≤
                2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
                  C_p * δ ^ (1 - 1 / p) + C_tail * ((K - v : ℕ) : ℝ) ^ (-γ)) + 2 / (2 : ℝ) ^ v) ∧
        (∀ (f : ℕ → ℝ) (K v : ℕ), 1 ≤ v → max (oddCPreExhaustionFloor c) K_base + v ≤ K →
          ∀ (δ : ℝ), 0 < δ →
            (∀ a < v,
              logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ)
                (monoNatEnvelope f)) (2 ^ (K - a + 1) - 1) ≤ δ) →
            dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K ≤
              2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
                C_p * δ ^ (1 - 1 / p) + C_tail * ((K - v : ℕ) : ℝ) ^ (-γ)) + 2 / (2 : ℝ) ^ v) := by
  intro γ
  obtain ⟨s₀, hs0_256, C_narrow, hCn_pos, C_nb, hCnb_pos, h_narrow⟩ :=
    odd_c_narrow_slice_uniform_lp_and_tail_bounds hdec_all p hp1 hp2
  exact ⟨10 * s₀, by omega, _, by positivity, _, by positivity, fun {c} hc_odd hc3 =>
    odd_c_critical_lp_full_dyadic_shell_of_narrow p hp1 hp2 s₀ C_narrow C_nb
      hCn_pos hCnb_pos h_narrow hc_odd hc3⟩

/-! ## 2. Asymptotic Odd-`c` Sharp Critical `L^p` (`p ∈ (1, 2)`) Transfer -/

private lemma oddC_cube_le_two_pow_add_ten (m : ℕ) : m ^ 3 ≤ 2 ^ (m + 10) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    by_cases hm4 : m < 4
    · have h1 : (m + 1) ^ 3 ≤ 64 := Nat.pow_le_pow_left (by omega : m + 1 ≤ 4) 3
      have h2 : 1024 ≤ 2 ^ (m + 1 + 10) :=
        calc 1024 = 2 ^ 10 := by norm_num
          _ ≤ 2 ^ (m + 1 + 10) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have hbig : (m + 1) ^ 3 ≤ 2 * m ^ 3 := by
        have : 3 * m + 1 ≤ m ^ 2 := by nlinarith
        have : 4 * m ^ 2 ≤ m ^ 3 := by nlinarith
        nlinarith
      calc (m + 1) ^ 3 ≤ 2 * m ^ 3 := hbig
        _ ≤ 2 * 2 ^ (m + 10) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1 + 10) := by rw [← pow_succ', show m + 10 + 1 = m + 1 + 10 by omega]

theorem odd_c_critical_lp_asymptotic_of_full_dyadic_shell
    (p : ℝ) (hp1 : 1 < p) (hp2 : p < 2)
    (c : ℕ) (K₀ : ℕ) (C_p C_tail : ℝ) (_hCp_pos : 0 < C_p) (hCtail_pos : 0 < C_tail)
    (hfull : let γ : ℝ := (2 - p) / (128 * p ^ 2);
      ∀ (f : ℕ → ℝ) (K v : ℕ), 1 ≤ v → K₀ + v ≤ K → ∀ (δ : ℝ), 0 < δ →
        (∀ a < v,
          logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ)
            (monoNatEnvelope f)) (2 ^ (K - a + 1) - 1) ≤ δ) →
        dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K ≤
          2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
            C_p * δ ^ (1 - 1 / p) + C_tail * ((K - v : ℕ) : ℝ) ^ (-γ)) + 2 / (2 : ℝ) ^ v) :
    ∀ (f : ℕ → ℝ) (δ ε : ℝ), 0 < δ → 0 < ε →
      (∀ᶠ N in Filter.atTop,
        logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ)
          (monoNatEnvelope f)) N ≤ δ) →
      ∀ᶠ K in Filter.atTop,
        dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K ≤
          2 * C_p * δ ^ (1 - 1 / p) + ε := by
  intro f δ ε hδ hε hlog
  rw [Filter.eventually_atTop] at hlog ⊢
  obtain ⟨N₀, hN0⟩ := hlog
  let γ : ℝ := (2 - p) / (128 * p ^ 2)
  have hγ_pos : 0 < γ := div_pos (by linarith) (by positivity)
  have hv_exists : ∃ v : ℕ, 1 ≤ v ∧ 2 / (2 : ℝ) ^ v ≤ ε / 3 := by
    let v : ℕ := max 1 (Nat.ceil (6 / ε))
    refine ⟨v, le_max_left _ _, ?_⟩
    have hv_ge : 6 / ε ≤ (v : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have h2v : (v : ℝ) ≤ (2 : ℝ) ^ v := by exact_mod_cast Nat.lt_two_pow_self.le
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hε).mp (hv_ge.trans h2v)
    linarith
  obtain ⟨v, hv1, hv_bd⟩ := hv_exists
  have h_rpow : Filter.Tendsto (fun x : ℝ => C_tail * x ^ (-γ)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hγ_pos).const_mul C_tail
  rw [Metric.tendsto_atTop] at h_rpow
  obtain ⟨X₀, hX0⟩ := h_rpow (ε / 6) (by linarith)
  let t₀ : ℕ := max 10 (max v (Nat.ceil ((6 * (4000 : ℝ) ^ 2 * 1024) / ε) + 1))
  let K₁ : ℕ := max (K₀ + v) (max (N₀ + v) (max (2000 * t₀ + v) (Nat.ceil X₀ + v)))
  refine ⟨K₁, fun K hK => ?_⟩
  have hK0v : K₀ + v ≤ K := le_trans (le_max_left _ _) hK
  have hKN0 : N₀ + v ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK
  have hKt0 : 2000 * t₀ + v ≤ K :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hK
  have hKX0 : Nat.ceil X₀ + v ≤ K :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hK
  have hlog_all : ∀ a < v,
      logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ)
        (monoNatEnvelope f)) (2 ^ (K - a + 1) - 1) ≤ δ := fun a ha => by
    have hpow_gt : K - a < 2 ^ (K - a + 1) :=
      (Nat.lt_pow_self (by decide : 1 < 2)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    exact hN0 _ (by omega)
  have hshell := hfull f K v hv1 hK0v δ hδ hlog_all
  let t : ℕ := (K - v) / 2000
  have ht_ge_t0 : t₀ ≤ t := by dsimp [t]; omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hK_le_4000t : (K : ℝ) ≤ 4000 * (t : ℝ) := by
    have hv_le_t : v ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht_ge_t0
    exact_mod_cast (by omega : K ≤ 4000 * t)
  have h2t_ge : ((t : ℝ) ^ 3 / 1024) ≤ (2 : ℝ) ^ t := by
    have hcubeR : (t : ℝ) ^ 3 ≤ (2 : ℝ) ^ (t + 10) := by
      exact_mod_cast oddC_cube_le_two_pow_add_ten t
    rw [pow_add, show (2 : ℝ) ^ 10 = 1024 by norm_num] at hcubeR; linarith
  have hrem_lt : (K : ℝ) ^ 2 / (2 : ℝ) ^ t ≤ ε / 6 := by
    have ht_ge_eps : (6 * (4000 : ℝ) ^ 2 * 1024) / ε ≤ (t : ℝ) := by
      have hc := Nat.le_ceil ((6 * (4000 : ℝ) ^ 2 * 1024) / ε)
      have hnat : Nat.ceil ((6 * (4000 : ℝ) ^ 2 * 1024) / ε) ≤ t :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht_ge_t0))
      exact hc.trans (by exact_mod_cast hnat)
    have hdiv_t : (6 * (4000 : ℝ) ^ 2 * 1024) / (t : ℝ) ≤ ε :=
      (div_le_iff₀ ht_pos).mpr (((div_le_iff₀ hε).mp ht_ge_eps).trans_eq (mul_comm _ _))
    have hdiv_t6 : ((4000 : ℝ) ^ 2 * 1024) / (t : ℝ) ≤ ε / 6 := by
      have : 6 * (((4000 : ℝ) ^ 2 * 1024) / (t : ℝ)) ≤ ε := by
        rw [← mul_div_assoc, ← mul_assoc]; exact hdiv_t
      linarith
    calc (K : ℝ) ^ 2 / (2 : ℝ) ^ t ≤ (4000 * (t : ℝ)) ^ 2 / ((t : ℝ) ^ 3 / 1024) :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hK_le_4000t 2)
            (by positivity) h2t_ge
      _ = ((4000 : ℝ) ^ 2 * 1024) / (t : ℝ) := by field_simp [ht_pos.ne']
      _ ≤ ε / 6 := hdiv_t6
  have htail_lt : C_tail * ((K - v : ℕ) : ℝ) ^ (-γ) < ε / 6 := by
    have hx_ge : X₀ ≤ ((K - v : ℕ) : ℝ) :=
      (Nat.le_ceil X₀).trans (by exact_mod_cast (by omega : Nat.ceil X₀ ≤ K - v))
    have hd := hX0 ((K - v : ℕ) : ℝ) hx_ge
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
  calc dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K
      ≤ 2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
          C_p * δ ^ (1 - 1 / p) + C_tail * ((K - v : ℕ) : ℝ) ^ (-γ)) + 2 / (2 : ℝ) ^ v := hshell
    _ ≤ 2 * (ε / 6 + C_p * δ ^ (1 - 1 / p) + ε / 6) + ε / 3 := by
        dsimp only [t, γ] at hrem_lt htail_lt; linarith
    _ = 2 * C_p * δ ^ (1 - 1 / p) + ε := by ring

/-- Asymptotic odd-`c` sharp critical `L^p` (`p ∈ (1, 2)`) dyadic-shell density transfer
under `AllLevelTwistedFourierDecay` alone, with `C_p` independent of `c`. -/
theorem odd_c_unconditional_critical_lp_asymptotic_shell_density_bound
    (hdec_all : AllLevelTwistedFourierDecay)
    (p : ℝ) (hp1 : 1 < p) (hp2 : p < 2) :
    ∃ C_p : ℝ, 0 < C_p ∧
      ∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
        ∀ (f : ℕ → ℝ) (δ ε : ℝ), 0 < δ → 0 < ε →
          (∀ᶠ N in Filter.atTop,
            logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ)
              (monoNatEnvelope f)) N ≤ δ) →
          ∀ᶠ K in Filter.atTop,
            dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K ≤
              2 * C_p * δ ^ (1 - 1 / p) + ε := by
  obtain ⟨K_base, _, C_p, hCp_pos, C_tail, hCtail_pos, hbd⟩ :=
    odd_c_unconditional_critical_lp_full_dyadic_shell_transfer_bound hdec_all p hp1 hp2
  exact ⟨C_p, hCp_pos, fun {c} hc_odd hc3 =>
    odd_c_critical_lp_asymptotic_of_full_dyadic_shell p hp1 hp2 c
      (max (oddCPreExhaustionFloor c) K_base) C_p C_tail hCp_pos hCtail_pos (hbd hc_odd hc3).2⟩

/-! ## 3. Track A5: Odd-`c` Critical `p = 2` Sub-Polynomial Endpoint -/

theorem odd_c_double_exp_critical_lp_asymptotic_explicit
    (hdec2 : DoubleExpTwistedFourierDecay) :
    ∃ c_tr : ℝ, 0 < c_tr ∧ ∀ p : ℝ, 3 / 2 ≤ p → p < 2 →
      ∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
        ∀ (f : ℕ → ℝ) (δ ε : ℝ), 0 < δ → 0 < ε →
          (∀ᶠ N in Filter.atTop,
            logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ)
              (monoNatEnvelope f)) N ≤ δ) →
          ∀ᶠ K in Filter.atTop,
            dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K ≤
              Real.exp (Real.exp (c_tr / (2 - p))) * δ ^ (1 - 1 / p) + ε := by
  obtain ⟨c₂, hc2_pos, hstat_de⟩ := stationary_lp_uniform_double_exp hdec2
  obtain ⟨c_env, _, henv_de⟩ := twisted_slice_diff_lp_envelope_double_exp hdec2
  let M_b : ℝ := max c₂ c_env
  let K_tr : ℝ := (2 : ℝ) ^ 22
  let c_tr : ℝ := M_b + K_tr + 40
  refine ⟨c_tr, by positivity, fun p hp32 hp2 {c} hc_odd hc3 f δ ε hδ hε hlog => ?_⟩
  have hp1 : 1 < p := by linarith
  have hp_pos : 0 < p := by positivity
  have h2mp_pos : 0 < 2 - p := sub_pos.mpr hp2
  let x : ℝ := 1 / (2 - p)
  have hx2 : 2 ≤ x := by dsimp [x]; rw [le_div_iff₀ h2mp_pos]; linarith
  let C_stat : ℝ := Real.exp (Real.exp (c₂ * x))
  let C_env : ℝ := Real.exp (Real.exp (c_env * x))
  obtain ⟨s₀, _, C_nb, hCnb_pos, h_narrow⟩ :=
    odd_c_narrow_slice_uniform_lp_and_tail_of_bounds p hp1 hp2
      C_stat (by positivity)
      (fun s hs => (hstat_de p hp32 hp2 s hs).trans_eq (by dsimp [C_stat, x]; ring_nf))
      C_env (by positivity)
      (fun s hs => (henv_de p hp32 hp2 s hs).trans_eq (by dsimp [C_env, x]; ring_nf))
  obtain ⟨_, hfull⟩ := odd_c_critical_lp_full_dyadic_shell_of_narrow p hp1 hp2
    s₀ ((C_stat ^ (1 / p) + 30 * C_env) ^ p) C_nb (by positivity) hCnb_pos h_narrow hc_odd hc3
  let C_p : ℝ := 1 + (2 : ℝ) ^ p * (12 * (30000 : ℝ) ^ (p - 1) * (C_stat ^ (1 / p) + 30 * C_env) ^ p)
  let C_tail : ℝ := 24 * C_nb * (20 : ℝ) ^ ((2 - p) / (4 * p ^ 2) / 32)
  have hasym := odd_c_critical_lp_asymptotic_of_full_dyadic_shell p hp1 hp2 c
    (max (oddCPreExhaustionFloor c) (10 * s₀)) C_p C_tail (by positivity) (by positivity)
    hfull f δ ε hδ hε hlog
  have hCp_bd : 2 * C_p ≤ Real.exp (Real.exp (c_tr / (2 - p))) := by
    have hCs_ge1 : 1 ≤ C_stat := Real.one_le_exp (Real.exp_nonneg _)
    have hCe_ge1 : 1 ≤ C_env := Real.one_le_exp (Real.exp_nonneg _)
    have hCs_p : C_stat ^ (1 / p) ≤ C_stat :=
      (Real.rpow_le_rpow_of_exponent_le hCs_ge1 ((div_le_one hp_pos).mpr hp1.le)).trans_eq
        (Real.rpow_one _)
    have hMb_c2 : c₂ ≤ M_b := le_max_left _ _
    have hMb_env : c_env ≤ M_b := le_max_right _ _
    have h30_bd : 30 * C_env ≤ Real.exp (Real.exp (M_b * x + 31)) :=
      (de_mul_const_le (K := 30) (by norm_num) (by positivity)).trans
        (de_mono (by have := mul_le_mul_of_nonneg_right hMb_env (by positivity : 0 ≤ x); linarith))
    have hCs_bd : C_stat ^ (1 / p) ≤ Real.exp (Real.exp (M_b * x + 31)) :=
      hCs_p.trans (de_mono (by have := mul_le_mul_of_nonneg_right hMb_c2 (by positivity : 0 ≤ x); linarith))
    have hsum_le : C_stat ^ (1 / p) + 30 * C_env ≤ Real.exp (Real.exp (M_b * x + 32)) :=
      (add_le_add hCs_bd h30_bd).trans
        ((de_add_le (by positivity) (by positivity)).trans (de_mono (by simp only [max_self]; linarith)))
    have hpow_le : (C_stat ^ (1 / p) + 30 * C_env) ^ p ≤ Real.exp (Real.exp (M_b * x + 33)) := by
      have hge1 : 1 ≤ C_stat ^ (1 / p) + 30 * C_env := by
        linarith [hCe_ge1, show (0 : ℝ) ≤ C_stat ^ (1 / p) by positivity]
      calc (C_stat ^ (1 / p) + 30 * C_env) ^ p
          ≤ (C_stat ^ (1 / p) + 30 * C_env) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 hp2.le
        _ = (C_stat ^ (1 / p) + 30 * C_env) * (C_stat ^ (1 / p) + 30 * C_env) := by
            rw [Real.rpow_two, sq]
        _ ≤ Real.exp (Real.exp (M_b * x + 32)) * Real.exp (Real.exp (M_b * x + 32)) :=
            mul_le_mul hsum_le hsum_le (by positivity) (by positivity)
        _ ≤ Real.exp (Real.exp (M_b * x + 32 + 1)) :=
            (de_mul_le (by positivity) (by positivity)).trans_eq (by simp only [max_self])
        _ ≤ Real.exp (Real.exp (M_b * x + 33)) := de_mono (by linarith)
    have h2p_le : (2 : ℝ) ^ p ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2.le).trans_eq (by norm_num)
    have h30k_le : (30000 : ℝ) ^ (p - 1) ≤ 30000 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one _)
    have h2Cp_le : 2 * C_p ≤ K_tr * Real.exp (Real.exp (M_b * x + 33)) := by
      have h1exp : 1 ≤ Real.exp (Real.exp (M_b * x + 33)) := Real.one_le_exp (Real.exp_nonneg _)
      have hcoeff : 2 * ((2 : ℝ) ^ p * (12 * (30000 : ℝ) ^ (p - 1))) ≤ 2880000 := by
        have : 0 ≤ (2 : ℝ) ^ p := by positivity
        have : 0 ≤ (30000 : ℝ) ^ (p - 1) := by positivity
        nlinarith
      have hmul : 2 * ((2 : ℝ) ^ p * (12 * (30000 : ℝ) ^ (p - 1) *
            (C_stat ^ (1 / p) + 30 * C_env) ^ p)) ≤
          2880000 * Real.exp (Real.exp (M_b * x + 33)) :=
        (by ring_nf : _ = (2 * ((2 : ℝ) ^ p * (12 * (30000 : ℝ) ^ (p - 1)))) *
          (C_stat ^ (1 / p) + 30 * C_env) ^ p).trans_le
          (mul_le_mul hcoeff hpow_le (by positivity) (by norm_num))
      dsimp [C_p, K_tr]; linarith
    calc 2 * C_p ≤ K_tr * Real.exp (Real.exp (M_b * x + 33)) := h2Cp_le
      _ ≤ Real.exp (Real.exp (M_b * x + 33 + K_tr + 1)) :=
          de_mul_const_le (by dsimp [K_tr]; norm_num) (by positivity)
      _ ≤ Real.exp (Real.exp (c_tr / (2 - p))) := by
          apply de_mono
          have hMx : M_b ≤ M_b * x :=
            le_mul_of_one_le_right (le_trans hc2_pos.le hMb_c2) (by linarith)
          rw [show c_tr / (2 - p) = c_tr * x by dsimp [x]; ring]
          dsimp [c_tr]; nlinarith
  exact hasym.mono fun K hK => hK.trans (add_le_add (mul_le_mul_of_nonneg_right hCp_bd (by positivity)) le_rfl)

/-- **Track A5 Odd-`c` Critical `p = 2` Sub-Polynomial Endpoint:**
Under `DoubleExpTwistedFourierDecay`, optimising `p = 2 - ε_p(δ)` near `2⁻` yields the
sub-polynomial endpoint `C_0 * δ^(1/2) * exp(C_1 * log(2 + δ⁻¹) / log(2 + log(2 + δ⁻¹))) + ε`
uniformly across all odd `c : ℕ` (`c % 2 = 1`, `c % 3 ≠ 0`) with `c`-independent `C_0, C_1`. -/
theorem odd_c_critical_l2_subpoly_asymptotic_shell_density_bound
    (hdec2 : DoubleExpTwistedFourierDecay) :
    ∃ C_0 C_1 : ℝ, 0 < C_0 ∧ 0 < C_1 ∧
      ∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
        ∀ (f : ℕ → ℝ) (δ ε : ℝ), 0 < δ → δ ≤ 1 → 0 < ε →
          (∀ᶠ N in Filter.atTop,
            logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ)
              (monoNatEnvelope f)) N ≤ δ) →
          ∀ᶠ K in Filter.atTop,
            dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K ≤
              C_0 * δ ^ (1 / 2 : ℝ) *
                Real.exp (C_1 * Real.log (2 + δ⁻¹) / Real.log (2 + Real.log (2 + δ⁻¹))) + ε := by
  obtain ⟨c_tr, hctr_pos, htr⟩ := odd_c_double_exp_critical_lp_asymptotic_explicit hdec2
  let C_0 : ℝ := Real.exp (Real.exp (4 * c_tr))
  let C_1 : ℝ := 6 + 2 * c_tr / 3
  refine ⟨C_0, C_1, by positivity, by positivity, fun {c} hc_odd hc3 f δ ε hδ hδ1 hε hlog => ?_⟩
  let L : ℝ := Real.log (2 + δ⁻¹)
  have h1_dinv : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1
  have hL_gt1 : 1 < L := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) he3
      _ ≤ L := Real.log_le_log (by norm_num) (by linarith)
  let LL : ℝ := Real.log (2 + L)
  have hLL_gt1 : 1 < LL := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) he3
      _ ≤ LL := Real.log_le_log (by norm_num) (by linarith)
  let ε_p : ℝ := min (1 / 4) (2 * c_tr / LL)
  have hεp_pos : 0 < ε_p := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  let p : ℝ := 2 - ε_p
  have hp32 : 3 / 2 ≤ p := by dsimp [p]; linarith [min_le_left (1 / 4 : ℝ) (2 * c_tr / LL)]
  have hp2 : p < 2 := by dsimp [p]; linarith
  have h2mp_eq : 2 - p = ε_p := by dsimp [p]; ring
  have hhas := htr p hp32 hp2 hc_odd hc3 f δ ε hδ hε hlog
  have hδ_split : δ ^ (1 - 1 / p) ≤ δ ^ (1 / 2 : ℝ) * Real.exp (L * (ε_p / 3)) := by
    have hsub : 1 - 1 / p = (1 / 2 : ℝ) - ε_p / (2 * p) := by
      have hp_ne : p ≠ 0 := by linarith
      have : ε_p = 2 - p := h2mp_eq.symm
      rw [this]; field_simp [hp_ne]; ring
    have h_exp_L : δ⁻¹ ≤ Real.exp L := by
      dsimp [L]; rw [Real.exp_log (by linarith)]; linarith
    have hexp_le : ε_p / (2 * p) ≤ ε_p / 3 :=
      div_le_div_of_nonneg_left hεp_pos.le (by norm_num) (by linarith)
    rw [hsub, Real.rpow_sub hδ, div_eq_mul_inv, ← Real.inv_rpow hδ.le]
    exact mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le h1_dinv hexp_le).trans
        ((Real.rpow_le_rpow (by positivity) h_exp_L (by positivity)).trans_eq
          (by rw [Real.rpow_def_of_pos (Real.exp_pos L), Real.log_exp])))
      (by positivity)
  have hL_eps : L * (ε_p / 3) ≤ (2 * c_tr / 3) * L / LL :=
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (min_le_right (1 / 4 : ℝ) (2 * c_tr / LL)) (by norm_num))
      (by linarith)).trans_eq (by ring)
  have hprod_bd : Real.exp (Real.exp (c_tr / (2 - p))) * δ ^ (1 - 1 / p) ≤
      C_0 * δ ^ (1 / 2 : ℝ) * Real.exp (C_1 * L / LL) := by
    by_cases hcase : 2 * c_tr / LL ≤ 1 / 4
    · have hεp_eq : ε_p = 2 * c_tr / LL := min_eq_right hcase
      have hratio : c_tr / (2 - p) = LL / 2 := by
        rw [h2mp_eq, hεp_eq]; field_simp [hctr_pos.ne', (by linarith : (0 : ℝ) < LL)]
      have hexp_sq : Real.exp (c_tr / (2 - p)) = Real.sqrt (2 + L) := by
        rw [hratio, show LL / 2 = (1 / 2 : ℝ) * Real.log (2 + L) by dsimp [LL]; ring,
          ← Real.log_rpow (by linarith), Real.exp_log (by positivity), Real.sqrt_eq_rpow]
      have hsqrt_le : Real.sqrt (2 + L) ≤ 6 * L / LL := by
        have hs_pos : 0 < Real.sqrt (2 + L) := Real.sqrt_pos.mpr (by linarith)
        have hlog_sq : LL = 2 * Real.log (Real.sqrt (2 + L)) := by
          dsimp [LL]; rw [Real.sqrt_eq_rpow, Real.log_rpow (by linarith)]; ring
        have hlog_le : Real.log (Real.sqrt (2 + L)) ≤ Real.sqrt (2 + L) :=
          (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith)
        exact (le_div_iff₀ (by linarith)).mpr (by
          calc Real.sqrt (2 + L) * LL = 2 * (Real.sqrt (2 + L) * Real.log (Real.sqrt (2 + L))) := by
                rw [hlog_sq]; ring
            _ ≤ 2 * (Real.sqrt (2 + L) * Real.sqrt (2 + L)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le hs_pos.le) (by norm_num)
            _ = 2 * (2 + L) := by rw [Real.mul_self_sqrt (by linarith)]
            _ ≤ 6 * L := by linarith)
      have hC0_ge1 : 1 ≤ C_0 := Real.one_le_exp (Real.exp_nonneg _)
      calc Real.exp (Real.exp (c_tr / (2 - p))) * δ ^ (1 - 1 / p)
          ≤ Real.exp (6 * L / LL) * (δ ^ (1 / 2 : ℝ) * Real.exp (L * (ε_p / 3))) := by
            gcongr; exact hexp_sq.trans_le hsqrt_le
        _ ≤ δ ^ (1 / 2 : ℝ) * (Real.exp (6 * L / LL) * Real.exp ((2 * c_tr / 3) * L / LL)) := by
            rw [mul_left_comm]; gcongr
        _ = δ ^ (1 / 2 : ℝ) * Real.exp (C_1 * L / LL) := by
            rw [← Real.exp_add]; congr 2; dsimp [C_1]; ring
        _ ≤ C_0 * δ ^ (1 / 2 : ℝ) * Real.exp (C_1 * L / LL) := by
            have h1 : δ ^ (1 / 2 : ℝ) ≤ C_0 * δ ^ (1 / 2 : ℝ) :=
              le_mul_of_one_le_left (by positivity) hC0_ge1
            calc _ ≤ (C_0 * δ ^ (1 / 2 : ℝ)) * Real.exp (C_1 * L / LL) :=
                  mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
              _ = _ := by ring
    · have hεp_eq : ε_p = 1 / 4 := min_eq_left (le_of_not_ge hcase)
      have hratio : c_tr / (2 - p) = 4 * c_tr := by rw [h2mp_eq, hεp_eq]; ring
      have hC1_ge : (2 * c_tr / 3) * L / LL ≤ C_1 * L / LL :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by dsimp [C_1]; linarith) (by linarith)) (by positivity)
      calc Real.exp (Real.exp (c_tr / (2 - p))) * δ ^ (1 - 1 / p)
          ≤ C_0 * (δ ^ (1 / 2 : ℝ) * Real.exp (L * (ε_p / 3))) := by
            rw [hratio]; exact mul_le_mul_of_nonneg_left hδ_split (by positivity)
        _ ≤ C_0 * δ ^ (1 / 2 : ℝ) * Real.exp (C_1 * L / LL) := by
            rw [mul_assoc]; gcongr; exact hL_eps.trans hC1_ge
  exact hhas.mono fun K hK => hK.trans (add_le_add hprod_bd le_rfl)

/-! ## 4. Principal Declaration (`PT #255`, Track `1A-iv`) -/

/-- **Principal Declaration (`PT #255`, Track `1A-iv`):**
Assuming `AllLevelTwistedFourierDecay` alone, establishes uniformly across every odd `c : ℕ`
(`c % 2 = 1`, `c % 3 ≠ 0`) with `c`-independent analytic constants:
1. Uniform `L^{4/3}` slice-to-marginal ratio moment bound (`c : ℤ`, `c % 3 ≠ 0`, `s ≥ 1`).
2. Sharp critical `L^p` (`p ∈ (1, 2)`) full dyadic-shell transfer `O(δ^(1 - 1/p))` +
   `O((K - v)^(-γ))` above `max (oddCPreExhaustionFloor c) K_base + v ≤ K`.
3. Sharp critical `L^p` (`p ∈ (1, 2)`) asymptotic dyadic-shell density transfer
   `2 * C_p * δ^(1 - 1/p) + ε`.
4. Track A5 critical `p = 2` sub-polynomial endpoint under `DoubleExpTwistedFourierDecay` with
   `c`-independent `C_0, C_1`.
5. Honest status flag `collatz_conjecture_closed = false`. -/
theorem odd_c_sharp_critical_lp_and_l2_endpoint_core
    (hdec_all : AllLevelTwistedFourierDecay) :
    (∃ C_ratio : ℝ, 0 < C_ratio ∧ ∀ (c : ℤ), c % 3 ≠ 0 → ∀ s : ℕ, 1 ≤ s →
      let M := 3 * s + 1
      let F := canonicalDriftSlice s
      let p := syrTupleJointLawC c s M
      (∑ a ∈ F, ∑ w : ZMod (3 ^ s),
        if syrSliceQ s F p a = 0 ∨ syrSlicePi s F p w = 0 then 0
        else p a w * (p a w / (syrSliceQ s F p a * syrSlicePi s F p w)) ^ ((1 / 3 : ℝ))) ≤
        C_ratio) ∧
    (∀ p : ℝ, 1 < p → p < 2 →
      let γ : ℝ := (2 - p) / (128 * p ^ 2)
      ∃ K_base : ℕ, 2000 ≤ K_base ∧ ∃ C_p : ℝ, 0 < C_p ∧ ∃ C_tail : ℝ, 0 < C_tail ∧
        ∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
          (∀ (f : ℕ → ℝ) (K v : ℕ), 1 ≤ v → max (oddCPreExhaustionFloor c) K_base + v ≤ K →
            ∀ (δ : ℝ), 0 < δ →
              (∀ a < v,
                logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ)
                  (monoNatEnvelope f)) (2 ^ (K - a + 1) - 1) ≤ δ) →
              dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K ≤
                2 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ ((K - v) / 2000) +
                  C_p * δ ^ (1 - 1 / p) + C_tail * ((K - v : ℕ) : ℝ) ^ (-γ)) + 2 / (2 : ℝ) ^ v) ∧
          (∀ (f : ℕ → ℝ) (δ ε : ℝ), 0 < δ → 0 < ε →
            (∀ᶠ N in Filter.atTop,
              logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ)
                (monoNatEnvelope f)) N ≤ δ) →
            ∀ᶠ K in Filter.atTop,
              dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K ≤
                2 * C_p * δ ^ (1 - 1 / p) + ε)) ∧
    (DoubleExpTwistedFourierDecay →
      ∃ C_0 C_1 : ℝ, 0 < C_0 ∧ 0 < C_1 ∧
        ∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
          ∀ (f : ℕ → ℝ) (δ ε : ℝ), 0 < δ → δ ≤ 1 → 0 < ε →
            (∀ᶠ N in Filter.atTop,
              logDensityAt (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ)
                (monoNatEnvelope f)) N ≤ δ) →
            ∀ᶠ K in Filter.atTop,
              dyadicShellDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) K ≤
                C_0 * δ ^ (1 / 2 : ℝ) *
                  Real.exp (C_1 * Real.log (2 + δ⁻¹) / Real.log (2 + Real.log (2 + δ⁻¹))) + ε) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  refine ⟨odd_c_modular_slice_ratio_l43_uniform_bound hdec_all,
    fun p hp1 hp2 => ?_,
    odd_c_critical_l2_subpoly_asymptotic_shell_density_bound,
    ⟨false, rfl⟩⟩
  obtain ⟨K_base, hKb, C_p, hCp_pos, C_tail, hCtail_pos, hbd⟩ :=
    odd_c_unconditional_critical_lp_full_dyadic_shell_transfer_bound hdec_all p hp1 hp2
  refine ⟨K_base, hKb, C_p, hCp_pos, C_tail, hCtail_pos, fun {c} hc_odd hc3 => ?_⟩
  exact ⟨(hbd hc_odd hc3).2,
    odd_c_critical_lp_asymptotic_of_full_dyadic_shell p hp1 hp2 c
      (max (oddCPreExhaustionFloor c) K_base) C_p C_tail hCp_pos hCtail_pos (hbd hc_odd hc3).2⟩

end
end PostTaoBridge.OddCSharpCriticalLpTransferCore

/- APAF Bioinformatics | OddCSharpCriticalLpTransferCore.lean | Approved | 2026-12-26 -/
