/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.SubcriticalLpGreenTauberianBridge
import PostTaoBridge.ExactErgodicStoppingTimeLaw
import PostTaoBridge.OddCPreExhaustionGreenBase
import PostTaoBridge.OddCTao2022InterfaceAndProjectiveCore

/-!
# Odd-`c` Subcritical `L^p` Phase Transition & Green Uniform-Integrability Tauberian Bridge (`PT #275`)

Universal odd-`c` (`c : ℕ`, `c % 2 = 1`, `c % 3 ≠ 0`) lift of `SubcriticalLpGreenTauberianBridge`
(`Campaign 14 Track 14B`), reusing `syracuseLpPhi`, `syracuse_ifs_lp_subcritical_phase_transition`,
`syrGreenCountC`, `syrGreenRNC`, `syrGreenUITailC`, `oddC_logNorm_pos`, `oddC_syrGreenRNC_nonneg`,
`oddC_green_pushforward_identity`, `oddC_green_odd_shell_tauberian_bound`,
`erg_dyadicShell_v2_partition`, `erg_sum_two_pow_sub`, `erg_v2_fiber_inj`,
`collatzOrbitMinC_pow2_mul_le`, `collatzExceptionalSetC_natCast_eq`, and
`tao2022_five_trap_and_sharpness_witness` with zero cloned helpers:

1. **`mulLpPhi` & `syracuse_ifs_lp_phase_transition_odd_c_vs_five_foil`:**
   Because `c` drops out of the multiplicative contraction ratio `3 / 2^a`, every odd `3x + c` map
   shares the exact subcritical `L^p` strip `p ∈ (1, 2)` (`syracuseLpPhi p < 1`,
   `syracuseLpPhi 1 = syracuseLpPhi 2 = 1`, `1 < syracuseLpPhi p` for `p > 2`). By contrast, the
   `5x + 1` slope foil obeys `mulLpPhi 5 1 = 1`, `mulLpPhi 5 2 = 5 / 3`, and `1 < mulLpPhi 5 p`
   for **all** `p > 1` (no subcritical strip).
2. **`syrGreenLpMomentC` & `pre_exhaustion_green_lp_implies_uniform_integrability_odd_c`:**
   Exact odd-`c` finite Green pushforward identity, universal `L^p → UI` tail bound
   `syrGreenUITailC c K N A W M ≤ syrGreenLpMomentC c K N A W p / M ^ (p - 1)` (`1 < p`, `0 < M`),
   and uniform `L^p` boundedness yielding uniform integrability of `syrGreenRNC c`.
3. **`green_uniform_integrability_upgrades_log_density_to_nat_density_one_odd_c`:**
   Zero-loss odd-shell Green UI Tauberian inequality (`≤ M * logDensityAt E N + syrGreenUITailC +
   exc_frac`) lifted across `v₂`-cosets to upgrade `HasLogDensityZero` directly to
   `HasDyadicShellDecay`, `HasNaturalDensityZero`, and `HasNatDensityOne` for every
   `Monotone f : ℕ → ℝ` and every odd `c ≥ 1` with `c % 3 ≠ 0`.
4. **`subcritical_lp_five_trap_and_sharpness_witness`:**
   Certifies `3x + 5` trap-cycle compatibility (`{1, 19, 23}` orbit minima and exact
   `syrGreenCountC` values), `5x + 1` slope-foil separation at `p = 3 / 2`, `c = 3` trapping
   (`syrOddStepC 3 3 = 3`, `collatzOrbitMinC 3 3 = 3`), and even `c = 2` halving failure
   (`syrOddStepC 2 1 = 5`, `v2 (3 * 1 + 2) = 0`).

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCSubcriticalLpGreenTauberianCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SubcriticalLpGreenTauberianBridge
open PostTaoBridge.ExactErgodicStoppingTimeLaw
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCLogAveragingPassOptBase
open PostTaoBridge.OddCPreExhaustionGreenBase
open PostTaoBridge.OddCTao2022InterfaceAndProjectiveCore

noncomputable section

/-! ## 1. General Multiplier `L^p` Eigenvalue & `5x + 1` Slope-Foil Separation -/

/-- Generalised Syracuse IFS `L^p` transfer eigenvalue `Φ_a(p) = a^(p - 1) / (2^p - 1)`. -/
def mulLpPhi (a p : ℝ) : ℝ :=
  a ^ (p - 1) / ((2 : ℝ) ^ p - 1)

/-- Finite weighted odd-`c` Green `L^p` moment `∑_{1 ≤ y ≤ N} g_c(y)^p / (y * H_N)`. -/
def syrGreenLpMomentC (c K N : ℕ) (A W : Finset ℕ) (p : ℝ) : ℝ :=
  ∑ y ∈ Finset.Icc 1 N, (syrGreenRNC c K N A W y) ^ p / ((y : ℝ) * logNorm N)

/-- Exact subcritical `L^p` phase transition for `a = 3` (shared by every `3x + c` map) contrasted
against the `5x + 1` slope foil, which obeys `1 < mulLpPhi 5 p` for every `p > 1`. -/
theorem syracuse_ifs_lp_phase_transition_odd_c_vs_five_foil :
    (∀ p : ℝ, mulLpPhi 3 p = syracuseLpPhi p) ∧
    (∀ p : ℝ, 0 < p →
      HasSum (fun a : ℕ => (3 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ (-(p : ℝ))) ^ (a + 1))
        (syracuseLpPhi p)) ∧
    (syracuseLpPhi 1 = 1 ∧ syracuseLpPhi 2 = 1) ∧
    (∀ p : ℝ, 1 < p → p < 2 →
      syracuseLpPhi p < 1 ∧
        Filter.Tendsto (fun n : ℕ => (syracuseLpPhi p) ^ n) Filter.atTop (nhds 0)) ∧
    (∀ p : ℝ, 2 < p → 1 < syracuseLpPhi p) ∧
    (mulLpPhi 5 1 = 1 ∧ mulLpPhi 5 2 = 5 / 3 ∧ ∀ p : ℝ, 1 < p → 1 < mulLpPhi 5 p) := by
  have hbase := syracuse_ifs_lp_subcritical_phase_transition
  have hfive_gt : ∀ p : ℝ, 1 < p → 1 < mulLpPhi 5 p := by
    intro p hp1
    have hlog54 : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
    have h1 := Real.add_one_le_exp ((p - 1) * Real.log (5 / 2))
    have h2 := Real.add_one_le_exp ((p - 1) * Real.log (1 / 2))
    have hsum_log : Real.log (5 / 2) + Real.log (1 / 2) = Real.log (5 / 4) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have hgt1 : (1 : ℝ) <
        (1 / 2 : ℝ) * Real.exp ((p - 1) * Real.log (5 / 2)) +
          (1 / 2 : ℝ) * Real.exp ((p - 1) * Real.log (1 / 2)) := by
      have hpos : 0 < (p - 1) * Real.log (5 / 4) := mul_pos (by linarith) hlog54
      have hcomb : (1 / 2 : ℝ) * (((p - 1) * Real.log (5 / 2)) + 1) +
          (1 / 2 : ℝ) * (((p - 1) * Real.log (1 / 2)) + 1) =
          1 + (p - 1) * (Real.log (5 / 2) + Real.log (1 / 2)) / 2 := by ring
      rw [hsum_log] at hcomb
      linarith
    have he1 : Real.exp ((p - 1) * Real.log (5 / 2)) = (5 : ℝ) ^ (p - 1) / (2 : ℝ) ^ (p - 1) := by
      rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]
      exact Real.div_rpow (by norm_num) (by norm_num) (p - 1)
    have he2 : Real.exp ((p - 1) * Real.log (1 / 2)) = 1 / (2 : ℝ) ^ (p - 1) := by
      rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      rw [Real.div_rpow (by norm_num) (by norm_num) (p - 1), Real.one_rpow]
    have h2p_eq : (2 : ℝ) * (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p := by
      conv_rhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_one]
    have h2pm1_ne : (2 : ℝ) ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have h2p_gt1 : (1 : ℝ) < (2 : ℝ) ^ p :=
      Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith)
    have hlhs : (1 / 2 : ℝ) * Real.exp ((p - 1) * Real.log (5 / 2)) +
        (1 / 2 : ℝ) * Real.exp ((p - 1) * Real.log (1 / 2)) =
        ((5 : ℝ) ^ (p - 1) + 1) / (2 : ℝ) ^ p := by
      rw [he1, he2, ← h2p_eq]; field_simp [h2pm1_ne]
    rw [hlhs, one_lt_div (by linarith)] at hgt1
    unfold mulLpPhi
    rw [one_lt_div (by linarith)]
    linarith
  refine ⟨fun _ => rfl, hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2,
    by unfold mulLpPhi; norm_num, by unfold mulLpPhi; norm_num, hfive_gt⟩

/-! ## 2. Odd-`c` Green Pushforward Identity & `L^p → Uniform Integrability` -/

private lemma lpGreenC_lp_tail_le (c K N : ℕ) (A W : Finset ℕ) (p M : ℝ)
    (hp : 1 < p) (hM : 0 < M) :
    syrGreenUITailC c K N A W M ≤ syrGreenLpMomentC c K N A W p / M ^ (p - 1) := by
  by_cases hN : 1 ≤ N
  · have hLN_pos : 0 < logNorm N := oddC_logNorm_pos N hN
    have hMp_pos : 0 < M ^ (p - 1) := Real.rpow_pos_of_pos hM (p - 1)
    have hterm : ∀ y ∈ (Finset.Icc 1 N).filter (fun y => M < syrGreenRNC c K N A W y),
        M ^ (p - 1) * (syrGreenRNC c K N A W y / ((y : ℝ) * logNorm N)) ≤
          (syrGreenRNC c K N A W y) ^ p / ((y : ℝ) * logNorm N) := by
      intro y hy
      rw [Finset.mem_filter, Finset.mem_Icc] at hy
      have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy.1.1
      have hg_pos : 0 < syrGreenRNC c K N A W y := lt_trans hM hy.2
      have hpow_le : M ^ (p - 1) ≤ (syrGreenRNC c K N A W y) ^ (p - 1) :=
        Real.rpow_le_rpow hM.le hy.2.le (by linarith)
      have hmul_g : M ^ (p - 1) * syrGreenRNC c K N A W y ≤ (syrGreenRNC c K N A W y) ^ p := by
        calc M ^ (p - 1) * syrGreenRNC c K N A W y
            ≤ (syrGreenRNC c K N A W y) ^ (p - 1) * syrGreenRNC c K N A W y :=
              mul_le_mul_of_nonneg_right hpow_le hg_pos.le
          _ = (syrGreenRNC c K N A W y) ^ (p - 1) * (syrGreenRNC c K N A W y) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
          _ = (syrGreenRNC c K N A W y) ^ ((p - 1) + 1) :=
              (Real.rpow_add hg_pos (p - 1) 1).symm
          _ = (syrGreenRNC c K N A W y) ^ p := by ring_nf
      calc M ^ (p - 1) * (syrGreenRNC c K N A W y / ((y : ℝ) * logNorm N))
          = (M ^ (p - 1) * syrGreenRNC c K N A W y) / ((y : ℝ) * logNorm N) := by ring
        _ ≤ (syrGreenRNC c K N A W y) ^ p / ((y : ℝ) * logNorm N) :=
            div_le_div_of_nonneg_right hmul_g (mul_pos hy_pos hLN_pos).le
    have hsum_filter :
        M ^ (p - 1) * syrGreenUITailC c K N A W M ≤
          ∑ y ∈ (Finset.Icc 1 N).filter (fun y => M < syrGreenRNC c K N A W y),
            (syrGreenRNC c K N A W y) ^ p / ((y : ℝ) * logNorm N) := by
      unfold syrGreenUITailC
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have hsum_sub :
        ∑ y ∈ (Finset.Icc 1 N).filter (fun y => M < syrGreenRNC c K N A W y),
          (syrGreenRNC c K N A W y) ^ p / ((y : ℝ) * logNorm N) ≤
          syrGreenLpMomentC c K N A W p := by
      unfold syrGreenLpMomentC
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ => ?_
      exact div_nonneg (Real.rpow_nonneg (oddC_syrGreenRNC_nonneg c K N A W y) p) (by positivity)
    exact (le_div_iff₀ hMp_pos).mpr (by rw [mul_comm]; exact hsum_filter.trans hsum_sub)
  · have hN0 : N = 0 := by omega
    subst hN0
    unfold syrGreenUITailC syrGreenLpMomentC
    simp

/-- Exact odd-`c` finite Green pushforward identity, universal `L^p → UI` tail inequality
`syrGreenUITailC ≤ syrGreenLpMomentC / M^(p - 1)`, and uniform `L^p` boundedness ⇒
uniform integrability of `syrGreenRNC c`. -/
theorem pre_exhaustion_green_lp_implies_uniform_integrability_odd_c (c : ℕ) :
    (∀ (E : Set ℕ) (K N : ℕ) (A W : Finset ℕ), 1 ≤ N → W.Nonempty →
      ∑ y ∈ (Finset.Icc 1 N).filter (· ∈ E), syrGreenRNC c K N A W y / ((y : ℝ) * logNorm N) =
        (∑ s ∈ W, ((A.filter (fun x => Nat.iterate (syrOddStepC c) s x ∈ Finset.Icc 1 N ∧
          Nat.iterate (syrOddStepC c) s x ∈ E)).card : ℝ)) / ((W.card : ℝ) * (2 : ℝ) ^ K)) ∧
    (∀ (K N : ℕ) (A W : Finset ℕ) (p M : ℝ), 1 < p → 0 < M →
      syrGreenUITailC c K N A W M ≤ syrGreenLpMomentC c K N A W p / M ^ (p - 1)) ∧
    (∀ (A W : ℕ → Finset ℕ) (N : ℕ → ℕ) (p C : ℝ) (K₀ : ℕ),
      1 < p → 0 ≤ C →
      (∀ K ≥ K₀, syrGreenLpMomentC c K (N K) (A K) (W K) p ≤ C) →
      ∀ ε > 0, ∃ M > 0, ∀ K ≥ K₀, syrGreenUITailC c K (N K) (A K) (W K) M ≤ ε) := by
  refine ⟨fun E K N A W hN hW => oddC_green_pushforward_identity E c K N A W hN hW,
    fun K N A W p M hp hM => lpGreenC_lp_tail_le c K N A W p M hp hM, ?_⟩
  intro A W N p C K₀ hp hC hLp ε hε
  have hp1_pos : 0 < p - 1 := by linarith
  have htend : Filter.Tendsto (fun M : ℝ => M ^ (p - 1)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop hp1_pos
  rw [Filter.tendsto_atTop_atTop] at htend
  obtain ⟨M₀, hM0⟩ := htend ((C + 1) / ε)
  refine ⟨max 1 M₀, lt_of_lt_of_le (by norm_num) (le_max_left 1 M₀), fun K hK => ?_⟩
  have hM_pos : 0 < max 1 M₀ := lt_of_lt_of_le (by norm_num) (le_max_left 1 M₀)
  have hMp_pos : 0 < (max 1 M₀) ^ (p - 1) := Real.rpow_pos_of_pos hM_pos (p - 1)
  have hpow_ge : (C + 1) / ε ≤ (max 1 M₀) ^ (p - 1) := hM0 (max 1 M₀) (le_max_right 1 M₀)
  have hC_le : C / (max 1 M₀) ^ (p - 1) ≤ ε := by
    rw [div_le_iff₀ hMp_pos]
    have hmul : C + 1 ≤ (max 1 M₀) ^ (p - 1) * ε := (div_le_iff₀ hε).mp hpow_ge
    linarith
  exact (lpGreenC_lp_tail_le c K (N K) (A K) (W K) p (max 1 M₀) hp hM_pos).trans
    ((div_le_div_of_nonneg_right (hLp K hK) hMp_pos.le).trans hC_le)

/-! ## 3. Zero-Loss Odd-`c` Green UI Dynamical Tauberian Upgrade -/

/-- Zero-loss odd-`c` Green uniform-integrability dynamical Tauberian bound and `v₂`-coset upgrade
from `HasLogDensityZero` directly to `HasDyadicShellDecay`, `HasNaturalDensityZero`, and
`HasNatDensityOne` for every odd `c : ℕ` and every `Monotone f : ℕ → ℝ`. -/
theorem green_uniform_integrability_upgrades_log_density_to_nat_density_one_odd_c
    {c : ℕ} (hc_odd : c % 2 = 1) (f : ℕ → ℝ) (hf : Monotone f) :
    let E := OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f
    (∀ (K : ℕ) (A W : Finset ℕ) (M : ℝ), 1 ≤ K → W.Nonempty →
      A ⊆ oddDyadicShell (K + 1) →
      (∀ x ∈ A, ∀ s ∈ W, Nat.iterate (syrOddStepC c) s x ≤ x) → 0 < M →
      (((oddDyadicShell (K + 1)).filter (· ∈ E)).card : ℝ) / (2 : ℝ) ^ K ≤
        M * logDensityAt E (2 ^ (K + 1) - 1) + syrGreenUITailC c K (2 ^ (K + 1) - 1) A W M +
          (((oddDyadicShell (K + 1) \ A).card : ℝ) / (2 : ℝ) ^ K)) ∧
    (∀ (A W : ℕ → Finset ℕ),
      (∀ K : ℕ, 1 ≤ K → (W K).Nonempty ∧ A K ⊆ oddDyadicShell (K + 1) ∧
        ∀ x ∈ A K, ∀ s ∈ W K, Nat.iterate (syrOddStepC c) s x ≤ x) →
      Filter.Tendsto (fun K : ℕ => ((oddDyadicShell (K + 1) \ A K).card : ℝ) / (2 : ℝ) ^ K)
        Filter.atTop (nhds 0) →
      (∀ ε > 0, ∃ M > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
        syrGreenUITailC c K (2 ^ (K + 1) - 1) (A K) (W K) M ≤ ε) →
      HasLogDensityZero E →
      HasDyadicShellDecay E ∧
      HasNaturalDensityZero E ∧
      HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMinC c n : ℝ)))) := by
  intro E
  have hE_eq : E = OddCFixedFloorCheckpointCore.collatzExceptionalSetC c f :=
    collatzExceptionalSetC_natCast_eq c f
  refine ⟨fun K A W M hK hW hsub hnoninc hM =>
    oddC_green_odd_shell_tauberian_bound hc_odd f hf K hK A W hW hsub hnoninc M hM, ?_⟩
  intro A W hAW hrem_tendsto hUI hlog0
  have hE_pos : ∀ n ∈ E, 1 ≤ n := fun n hn => (hE_eq ▸ hn).1
  have hdecay : HasDyadicShellDecay E := by
    rw [HasDyadicShellDecay, Metric.tendsto_atTop]
    intro ε hε
    have hpow2_tail : Filter.Tendsto (fun v : ℕ => (2 : ℝ) / (2 : ℝ) ^ v) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun v : ℕ => ((1 / 2 : ℝ) ^ v) * 2) Filter.atTop (nhds (0 * 2)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const 2
      rw [zero_mul] at h1
      refine h1.congr fun v => by rw [one_div, inv_pow]; ring
    obtain ⟨v₀, hv0⟩ := Metric.tendsto_atTop.mp hpow2_tail (ε / 4) (by linarith)
    set v := max 1 v₀
    have hv_tail : (2 : ℝ) / (2 : ℝ) ^ v < ε / 4 := by
      have := hv0 v (le_max_right 1 v₀)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    obtain ⟨M, hM, K_ui, hK_ui⟩ := hUI (ε / 12) (by linarith)
    obtain ⟨K_rem, hK_rem⟩ := Metric.tendsto_atTop.mp hrem_tendsto (ε / 12) (by linarith)
    obtain ⟨N_log, hN_log⟩ := Metric.tendsto_atTop.mp hlog0 (ε / (12 * M)) (by positivity)
    set K₀ := max (max (K_ui + v + 1) (K_rem + v + 1)) (max (N_log + v + 1) (2 * v + 2))
    refine ⟨K₀, fun K hK => ?_⟩
    have hK_ui_v : K_ui + v + 1 ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
    have hK_rem_v : K_rem + v + 1 ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
    have hK_log_v : N_log + v + 1 ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK
    have hK_2v : 2 * v + 2 ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hK
    let fiber : ℕ → Finset ℕ := fun a => (dyadicShell E K).filter (fun n => v2 n = a)
    have hfib_good : ∀ a < v, ((fiber a).card : ℝ) ≤ (ε / 4) * (2 : ℝ) ^ (K - a) := by
      intro a ha
      have hKa_ge1 : 1 ≤ K - a := by omega
      have hmaps : ∀ n ∈ fiber a, n / 2 ^ a ∈ (oddDyadicShell (K - a + 1)).filter (· ∈ E) := by
        intro n hn
        rw [Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
        rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, hn_E⟩, hvn⟩
        have hn_pos : 0 < n := hE_pos n hn_E
        have hdvd : 2 ^ a ∣ n := by rw [← hvn]; exact two_pow_v2_dvd hn_pos
        have hu_odd : (n / 2 ^ a) % 2 = 1 := by rw [← hvn]; exact div_two_pow_v2_odd hn_pos
        have hn_eq : 2 ^ a * (n / 2 ^ a) = n := Nat.mul_div_cancel' hdvd
        have h2Ka : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        have h2Ka1 : 2 ^ (K + 1) = 2 ^ a * 2 ^ (K - a + 1) := by rw [← pow_add]; congr 1; omega
        have hu_lo : 2 ^ (K - a) ≤ n / 2 ^ a :=
          Nat.le_of_mul_le_mul_left (by rw [← h2Ka, hn_eq]; exact hn_lo) (by positivity)
        have hu_hi : n / 2 ^ a < 2 ^ (K - a + 1) :=
          Nat.lt_of_mul_lt_mul_left (by rw [hn_eq, ← h2Ka1]; exact hn_hi)
        have hu_pos : 1 ≤ n / 2 ^ a := le_trans (Nat.one_le_pow _ _ (by decide)) hu_lo
        have hmin_le : collatzOrbitMinC c n ≤ collatzOrbitMinC c (n / 2 ^ a) := by
          have h := collatzOrbitMinC_pow2_mul_le c a (n / 2 ^ a); rwa [hn_eq] at h
        have hmin_R : (collatzOrbitMinC c n : ℝ) ≤ (collatzOrbitMinC c (n / 2 ^ a) : ℝ) := by
          exact_mod_cast hmin_le
        have hu_E : n / 2 ^ a ∈ OddCFixedFloorCheckpointCore.collatzExceptionalSetC c f :=
          ⟨hu_pos, by linarith [hf (Nat.div_le_self n (2 ^ a)), (hE_eq ▸ hn_E).2]⟩
        rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico, Nat.add_sub_cancel]
        exact ⟨⟨⟨hu_lo, hu_hi⟩, hu_odd⟩, hE_eq.symm ▸ hu_E⟩
      have hcard_le : ((fiber a).card : ℝ) ≤ (((oddDyadicShell (K - a + 1)).filter (· ∈ E)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps
          (erg_v2_fiber_inj E K a hE_pos))
      obtain ⟨hW_ne, hAK_sub, hAK_noninc⟩ := hAW (K - a) hKa_ge1
      have htaub := oddC_green_odd_shell_tauberian_bound hc_odd f hf (K - a) hKa_ge1
        (A (K - a)) (W (K - a)) hW_ne hAK_sub hAK_noninc M hM
      have hui_le : syrGreenUITailC c (K - a) (2 ^ (K - a + 1) - 1) (A (K - a)) (W (K - a)) M ≤ ε / 12 :=
        hK_ui (K - a) (by omega)
      have hrem_le : ((oddDyadicShell (K - a + 1) \ A (K - a)).card : ℝ) / (2 : ℝ) ^ (K - a) ≤ ε / 12 := by
        have hd := hK_rem (K - a) (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
        exact hd.le
      have hN_ge_log : N_log ≤ 2 ^ (K - a + 1) - 1 := by
        have h1 : N_log < K - a + 1 := by omega
        have h2 : K - a + 1 < 2 ^ (K - a + 1) := Nat.lt_pow_self (by decide : 1 < 2)
        omega
      have hlog_le : logDensityAt E (2 ^ (K - a + 1) - 1) ≤ ε / (12 * M) := by
        have hd := hN_log (2 ^ (K - a + 1) - 1) hN_ge_log
        have hnn : 0 ≤ logDensityAt E (2 ^ (K - a + 1) - 1) := by
          unfold logDensityAt logWeight logNorm
          exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
            (Finset.sum_nonneg fun _ _ => by positivity)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
        exact hd.le
      have hMlog : M * logDensityAt E (2 ^ (K - a + 1) - 1) ≤ ε / 12 := by
        calc M * logDensityAt E (2 ^ (K - a + 1) - 1) ≤ M * (ε / (12 * M)) :=
              mul_le_mul_of_nonneg_left hlog_le hM.le
          _ = ε / 12 := by field_simp
      have h2Ka_pos : (0 : ℝ) < (2 : ℝ) ^ (K - a) := by positivity
      exact (div_le_iff₀ h2Ka_pos).mp
        ((div_le_div_of_nonneg_right hcard_le h2Ka_pos.le).trans (by linarith))
    have hsplit : Finset.range (K + 1) = Finset.range v ∪ Finset.Ico v (K + 1) := by
      ext a; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range v) (Finset.Ico v (K + 1)) :=
      Finset.disjoint_left.mpr fun a h1 h2 => by
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    have hR : ((dyadicShell E K).card : ℝ) ≤
        (∑ a ∈ Finset.range v, ((fiber a).card : ℝ)) +
          ∑ a ∈ Finset.Ico v (K + 1), ((fiber a).card : ℝ) := by
      exact_mod_cast (by
        rw [erg_dyadicShell_v2_partition E K, hsplit]
        exact Finset.card_biUnion_le.trans (Finset.sum_union hdisj).le :
        (dyadicShell E K).card ≤ _)
    have h1 : ∑ a ∈ Finset.range v, ((fiber a).card : ℝ) ≤ (ε / 2) * (2 : ℝ) ^ K := by
      calc ∑ a ∈ Finset.range v, ((fiber a).card : ℝ)
          ≤ ∑ a ∈ Finset.range v, (ε / 4) * (2 : ℝ) ^ (K - a) :=
            Finset.sum_le_sum fun a ha => hfib_good a (Finset.mem_range.mp ha)
        _ = (ε / 4) * ∑ a ∈ Finset.range v, (2 : ℝ) ^ (K - a) := (Finset.mul_sum _ _ _).symm
        _ ≤ (ε / 4) * (2 * (2 : ℝ) ^ K) :=
            mul_le_mul_of_nonneg_left (erg_sum_two_pow_sub K v (by omega)) (by positivity)
        _ = (ε / 2) * (2 : ℝ) ^ K := by ring
    have h2 : ∑ a ∈ Finset.Ico v (K + 1), ((fiber a).card : ℝ) ≤
        2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v := by
      have htail_bd : ∀ a ∈ Finset.Ico v (K + 1), ((fiber a).card : ℝ) ≤ (2 : ℝ) ^ (K - a) := by
        intro a ha; rw [Finset.mem_Ico] at ha
        have h2Ka : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        have h2Ka1 : 2 ^ (K + 1) = 2 ^ a * 2 ^ (K - a + 1) := by rw [← pow_add]; congr 1; omega
        have hmaps : ∀ n ∈ fiber a, n / 2 ^ a ∈ Finset.Ico (2 ^ (K - a)) (2 ^ (K - a + 1)) := by
          intro n hn; rw [Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
          rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, hn_E⟩, hvn⟩
          have hn_eq : 2 ^ a * (n / 2 ^ a) = n :=
            Nat.mul_div_cancel' (by rw [← hvn]; exact two_pow_v2_dvd (hE_pos n hn_E))
          exact Finset.mem_Ico.mpr
            ⟨Nat.le_of_mul_le_mul_left (by rw [← h2Ka, hn_eq]; exact hn_lo) (by positivity),
              Nat.lt_of_mul_lt_mul_left (by rw [hn_eq, ← h2Ka1]; exact hn_hi)⟩
        have hc := Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps
          (erg_v2_fiber_inj E K a hE_pos)
        rw [Nat.card_Ico, pow_succ', two_mul, Nat.add_sub_cancel] at hc
        exact_mod_cast hc
      have hgeom_sum : ∑ a ∈ Finset.Ico v (K + 1), 2 ^ (K - a) ≤ 2 * 2 ^ (K - v) := by
        have hsub : ∑ a ∈ Finset.Ico v (K + 1), 2 ^ (K - a) =
            ∑ b ∈ Finset.range (K - v + 1), 2 ^ (K - v - b) := by
          refine Finset.sum_nbij' (fun a => a - v) (fun b => v + b)
            (fun a ha => by rw [Finset.mem_Ico] at ha; rw [Finset.mem_range]; omega)
            (fun b hb => by rw [Finset.mem_range] at hb; rw [Finset.mem_Ico]; omega)
            (fun a ha => by rw [Finset.mem_Ico] at ha; omega)
            (fun b _ => by omega)
            (fun a ha => by rw [Finset.mem_Ico] at ha; congr 1; omega)
        rw [hsub]
        have hR : ∑ b ∈ Finset.range (K - v + 1), (2 : ℝ) ^ (K - v - b) ≤ 2 * (2 : ℝ) ^ (K - v) :=
          erg_sum_two_pow_sub (K - v) (K - v + 1) le_rfl
        exact_mod_cast hR
      have hgeom_R : ∑ a ∈ Finset.Ico v (K + 1), (2 : ℝ) ^ (K - a) ≤
          2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v := by
        have hR : ∑ a ∈ Finset.Ico v (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ (K - v) := by
          exact_mod_cast hgeom_sum
        have hpow : (2 : ℝ) ^ K = (2 : ℝ) ^ (K - v) * (2 : ℝ) ^ v := by
          conv_lhs => rw [show K = (K - v) + v by omega, pow_add]
        rw [hpow]
        have hne : (2 : ℝ) ^ v ≠ 0 := by positivity
        calc _ ≤ 2 * (2 : ℝ) ^ (K - v) := hR
          _ = 2 * ((2 : ℝ) ^ (K - v) * (2 : ℝ) ^ v) / (2 : ℝ) ^ v := by field_simp [hne]
      exact (Finset.sum_le_sum htail_bd).trans hgeom_R
    have hnn : 0 ≤ dyadicShellDensity E K := by unfold dyadicShellDensity; positivity
    have hshell_lt : dyadicShellDensity E K < ε := by
      unfold dyadicShellDensity
      have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      have hdiv := div_le_div_of_nonneg_right (by linarith [hR, h1, h2] :
        ((dyadicShell E K).card : ℝ) ≤ (ε / 2) * (2 : ℝ) ^ K + 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v)
        h2K_pos.le
      have hrhs_eq : ((ε / 2) * (2 : ℝ) ^ K + 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v) / (2 : ℝ) ^ K =
          ε / 2 + 2 / (2 : ℝ) ^ v := by field_simp [h2K_pos.ne']
      rw [hrhs_eq] at hdiv
      linarith
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hnat0 : HasNaturalDensityZero E := dyadic_shell_decay_implies_natural_density_zero E hdecay
  have hnat1 : HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMinC c n : ℝ))) := by
    have hP_eq : {n : ℕ | ¬ ¬ (1 ≤ n ∧ f n < (collatzOrbitMinC c n : ℝ))} = E := by
      rw [hE_eq]; ext n; simp [OddCFixedFloorCheckpointCore.collatzExceptionalSetC]
    unfold HasNatDensityOne; rwa [hP_eq]
  exact ⟨hdecay, hnat0, hnat1⟩

/-! ## 4. `3x + 5` Trap-Cycle Checks, `5x + 1` / `c = 3` / `c = 2` Sharpness, & Principal `#275` -/

/-- Certified `3x + 5` trap-cycle compatibility (`{1, 19, 23}` orbit minima and exact Green counts),
`5x + 1` slope-foil contrast at `p = 3 / 2`, `c = 3` fixed-point trapping, and even `c = 2`
halving-positivity failure (`v2 (3 * 1 + 2) = 0`). -/
theorem subcritical_lp_five_trap_and_sharpness_witness :
    (collatzOrbitMinC 5 1 = 1 ∧ collatzOrbitMinC 5 19 = 19 ∧ collatzOrbitMinC 5 23 = 23 ∧
      syrGreenCountC 5 {1, 19, 23} {1, 2} 1 = 2 ∧
      syrGreenCountC 5 {19, 31, 49} {3} 19 = 1) ∧
    (syracuseLpPhi (3 / 2) < 1 ∧ 1 < mulLpPhi 5 (3 / 2)) ∧
    (syrOddStepC 3 3 = 3 ∧ collatzOrbitMinC 3 3 = 3) ∧
    (syrOddStepC 2 1 = 5 ∧ PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2 (3 * 1 + 2) = 0) := by
  have ht := tao2022_five_trap_and_sharpness_witness.1
  have hs5_1 : syrOddStepC 5 1 = 1 := by
    have hv : PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2 (3 * 1 + 5) = 3 := by
      rw [show 3 * 1 + 5 = 2 ^ 3 * 1 by decide]
      exact PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2_pow_two_mul_odd 3 1 (by decide)
    unfold syrOddStepC; simp [hv]
  have hs5_19 : syrOddStepC 5 19 = 31 := by
    have hv : PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2 (3 * 19 + 5) = 1 := by
      rw [show 3 * 19 + 5 = 2 ^ 1 * 31 by decide]
      exact PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2_pow_two_mul_odd 1 31 (by decide)
    unfold syrOddStepC; simp [hv]
  have hs5_31 : syrOddStepC 5 31 = 49 := by
    have hv : PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2 (3 * 31 + 5) = 1 := by
      rw [show 3 * 31 + 5 = 2 ^ 1 * 49 by decide]
      exact PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2_pow_two_mul_odd 1 49 (by decide)
    unfold syrOddStepC; simp [hv]
  have hs5_49 : syrOddStepC 5 49 = 19 := by
    have hv : PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2 (3 * 49 + 5) = 3 := by
      rw [show 3 * 49 + 5 = 2 ^ 3 * 19 by decide]
      exact PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2_pow_two_mul_odd 3 19 (by decide)
    unfold syrOddStepC; simp [hv]
  have hs5_23 : syrOddStepC 5 23 = 37 := by
    have hv : PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2 (3 * 23 + 5) = 1 := by
      rw [show 3 * 23 + 5 = 2 ^ 1 * 37 by decide]
      exact PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2_pow_two_mul_odd 1 37 (by decide)
    unfold syrOddStepC; simp [hv]
  have hs5_37 : syrOddStepC 5 37 = 29 := by
    have hv : PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2 (3 * 37 + 5) = 2 := by
      rw [show 3 * 37 + 5 = 2 ^ 2 * 29 by decide]
      exact PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2_pow_two_mul_odd 2 29 (by decide)
    unfold syrOddStepC; simp [hv]
  have hgc1 : syrGreenCountC 5 {1, 19, 23} {1, 2} 1 = 2 := by
    unfold syrGreenCountC
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp [Function.iterate_succ_apply, Finset.filter_insert, Finset.filter_singleton,
      hs5_1, hs5_19, hs5_31, hs5_23, hs5_37]
  have hgc19 : syrGreenCountC 5 {19, 31, 49} {3} 19 = 1 := by
    unfold syrGreenCountC
    simp [Function.iterate_succ_apply, Finset.filter_insert, Finset.filter_singleton,
      hs5_19, hs5_31, hs5_49]
  have hs3_3 : syrOddStepC 3 3 = 3 := by
    have hv : PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2 (3 * 3 + 3) = 2 := by
      rw [show 3 * 3 + 3 = 2 ^ 2 * 3 by decide]
      exact PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2_pow_two_mul_odd 2 3 (by decide)
    unfold syrOddStepC; simp [hv]
  have hm3_3 : collatzOrbitMinC 3 3 = 3 := by
    have hcyc : ∀ t : ℕ, Nat.iterate (collatzShortcutC 3) t 3 = if t % 2 = 0 then 3 else 6 := fun t => by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Function.iterate_succ_apply', ih]
        by_cases h : t % 2 = 0
        · have h1 : (t + 1) % 2 ≠ 0 := by omega
          simp only [h, h1, ↓reduceIte]; decide
        · have h1 : (t + 1) % 2 = 0 := by omega
          simp only [h, h1, ↓reduceIte]; decide
    refine le_antisymm (Nat.sInf_le ⟨0, rfl⟩) (le_csInf ⟨3, 0, rfl⟩ ?_)
    rintro _ ⟨t, rfl⟩
    dsimp only
    rw [hcyc t]; split_ifs <;> decide
  have hv2_5 : PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2 (3 * 1 + 2) = 0 := by
    rw [show 3 * 1 + 2 = 2 ^ 0 * 5 by decide]
    exact PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2_pow_two_mul_odd 0 5 (by decide)
  have hs2_1 : syrOddStepC 2 1 = 5 := by unfold syrOddStepC; simp [hv2_5]
  have hpt := syracuse_ifs_lp_phase_transition_odd_c_vs_five_foil
  exact ⟨⟨ht.1.2, ht.2.1.2, ht.2.2.1.2, hgc1, hgc19⟩,
    ⟨(hpt.2.2.2.1 (3 / 2) (by norm_num) (by norm_num)).1,
      hpt.2.2.2.2.2.2.2 (3 / 2) (by norm_num)⟩,
    ⟨hs3_3, hm3_3⟩, ⟨hs2_1, hv2_5⟩⟩

/-- **PT `#275` (`odd_c_subcritical_lp_green_tauberian_core`):**
Universal odd-`c` (`c % 2 = 1`, `c % 3 ≠ 0`) lift of `SubcriticalLpGreenTauberianBridge`
(`Campaign 14 Track 14B`), bundling the shared `p ∈ (1, 2)` subcritical `L^p` phase transition
contrasted against `5x + 1` (`1 < mulLpPhi 5 p` for all `p > 1`), exact odd-`c` finite Green
pushforward and `L^p → UI` tail decay, zero-loss `v₂`-coset Green UI Tauberian upgrade from
`HasLogDensityZero` directly to `HasNatDensityOne` for every `Monotone f : ℕ → ℝ`, `3x + 5`
trap-cycle compatibility, `c = 3` / even `c = 2` sharpness witnesses, and
`collatz_conjecture_closed = false`. -/
theorem odd_c_subcritical_lp_green_tauberian_core :
    ((∀ p : ℝ, 1 < p → p < 2 → syracuseLpPhi p < 1) ∧
      (syracuseLpPhi 1 = 1 ∧ syracuseLpPhi 2 = 1) ∧
      (∀ p : ℝ, 2 < p → 1 < syracuseLpPhi p) ∧
      (∀ p : ℝ, 1 < p → 1 < mulLpPhi 5 p)) ∧
    (∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      (∀ (K N : ℕ) (A W : Finset ℕ) (p M : ℝ), 1 < p → 0 < M →
        syrGreenUITailC c K N A W M ≤ syrGreenLpMomentC c K N A W p / M ^ (p - 1)) ∧
      (∀ (f : ℕ → ℝ), Monotone f →
        let E := OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f
        ∀ (A W : ℕ → Finset ℕ),
          (∀ K : ℕ, 1 ≤ K → (W K).Nonempty ∧ A K ⊆ oddDyadicShell (K + 1) ∧
            ∀ x ∈ A K, ∀ s ∈ W K, Nat.iterate (syrOddStepC c) s x ≤ x) →
          Filter.Tendsto (fun K : ℕ => ((oddDyadicShell (K + 1) \ A K).card : ℝ) / (2 : ℝ) ^ K)
            Filter.atTop (nhds 0) →
          (∀ ε > 0, ∃ M > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
            syrGreenUITailC c K (2 ^ (K + 1) - 1) (A K) (W K) M ≤ ε) →
          HasLogDensityZero E →
          HasDyadicShellDecay E ∧
          HasNaturalDensityZero E ∧
          HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMinC c n : ℝ))))) ∧
    (collatzOrbitMinC 5 1 = 1 ∧ collatzOrbitMinC 5 19 = 19 ∧ collatzOrbitMinC 5 23 = 23 ∧
      syrGreenCountC 5 {1, 19, 23} {1, 2} 1 = 2 ∧
      syrOddStepC 3 3 = 3 ∧
      syrOddStepC 2 1 = 5 ∧
      PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2 (3 * 1 + 2) = 0) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  have hpt := syracuse_ifs_lp_phase_transition_odd_c_vs_five_foil
  have hw := subcritical_lp_five_trap_and_sharpness_witness
  refine ⟨⟨fun p hp1 hp2 => (hpt.2.2.2.1 p hp1 hp2).1, hpt.2.2.1, hpt.2.2.2.2.1, hpt.2.2.2.2.2.2.2⟩,
    fun c hc_odd _ =>
      ⟨(pre_exhaustion_green_lp_implies_uniform_integrability_odd_c c).2.1,
       fun f hf => (green_uniform_integrability_upgrades_log_density_to_nat_density_one_odd_c hc_odd f hf).2⟩,
    ⟨hw.1.1, hw.1.2.1, hw.1.2.2.1, hw.1.2.2.2.1, hw.2.2.1.1, hw.2.2.2.1, hw.2.2.2.2⟩,
    ⟨false, rfl⟩⟩

end

end PostTaoBridge.OddCSubcriticalLpGreenTauberianCore

/- APAF Bioinformatics | OddCSubcriticalLpGreenTauberianCore.lean | Approved | 2026-12-26 -/
