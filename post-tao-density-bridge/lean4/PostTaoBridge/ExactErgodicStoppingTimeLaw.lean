/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.ErgodicStoppingWindowCore

/-!
# Campaign 13 Track 13B Module 1: Exact Ergodic Stopping-Time Law (`2 / (2 - log₂ 3)`)

Combines `ErgodicStoppingWindowCore` with `QuasiPolylogCheckpointRelay` and symmetric Chernoff
concentration to prove both sides of the unconditional ergodic stopping-time law in full
Natural Density `1` (`HasDyadicShellDecay`, `HasNaturalDensityZero`, and `HasNatDensityOne`):
1. `unconditional_collatz_exact_ergodic_stopping_upper_bound`: for every `ε > 0`, produces explicit
   `C_ε > 0` such that almost every `n ≥ 1` reaches `≤ exp (C_ε * (log (log n))^2)` within
   `t ≤ ⌊(2 / (2 - log 3 / log 2) + ε) * Nat.log 2 n⌋₊` `collatzShortcut` steps.
2. `pre_exhaustion_ergodic_drift_lower_concentration`: for every `β ∈ (0, 1)` and `ε > 0`, almost
   every `n ≥ 1` satisfies at deterministic step `t = ⌊β * Nat.log 2 n⌋₊`:
   `log₂ (collatzShortcut^[t] n) ≥ (1 - β * (1 - (1 / 2) * log₂ 3) - ε) * Nat.log 2 n`, certifying
   `γ_short⁻¹ = 1 - (1 / 2) * log₂ 3` as the exact two-sided asymptotic drift slope.
-/

namespace PostTaoBridge.ExactErgodicStoppingTimeLaw

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SyracusePreExhaustionCoalescence
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.SuffixMomentAndPointwiseFiber
open PostTaoBridge.WindowedSuffixCheckpoint
open PostTaoBridge.FixedFloorCheckpointHierarchy
open PostTaoBridge.QuasiPolylogCheckpointRelay
open PostTaoBridge.LinearStoppingTimeQuasiPolylog
open PostTaoBridge.ErgodicStoppingWindowCore

/-! ## 1. Shared `v₂`-Coset Partition & Dyadic Shell Upgrade Helpers -/

private lemma erg_dyadicShell_v2_partition (E : Set ℕ) (K : ℕ) :
    dyadicShell E K = (Finset.range (K + 1)).biUnion (fun a => (dyadicShell E K).filter (fun n => v2 n = a)) := by
  ext n; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
  refine ⟨fun hn => ?_, fun ⟨_, _, hn, _⟩ => hn⟩
  have hn_mem := hn; rw [dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn_mem
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by decide)) hn_mem.1.1
  have hpow_lt : 2 ^ v2 n < 2 ^ (K + 1) :=
    lt_of_le_of_lt (Nat.le_of_dvd hn_pos (two_pow_v2_dvd hn_pos)) hn_mem.1.2
  exact ⟨v2 n, (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt, hn, rfl⟩

private lemma erg_sum_two_pow_sub (K N : ℕ) (hNK : N ≤ K + 1) :
    ∑ a ∈ Finset.range N, (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ K := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNK) fun _ _ _ => by positivity).trans ?_
  have hgeom : ∀ n : ℕ, ∑ b ∈ Finset.range (n + 1), 2 ^ (n - b) ≤ 2 * 2 ^ n := by
    intro n; induction n with
    | zero => decide
    | succ k ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, pow_succ']; omega
  exact_mod_cast hgeom K

private lemma erg_v2_fiber_inj (E : Set ℕ) (K a : ℕ) (hpos : ∀ n ∈ E, 1 ≤ n) :
    Set.InjOn (fun n => n / 2 ^ a) (((dyadicShell E K).filter (fun n => v2 n = a) : Finset ℕ) : Set ℕ) := by
  intro n₁ hn₁ n₂ hn₂ heq
  rw [Finset.mem_coe, Finset.mem_filter, dyadicShell, Finset.mem_filter] at hn₁ hn₂
  have hd₁ : 2 ^ a ∣ n₁ := by rw [← hn₁.2]; exact two_pow_v2_dvd (hpos n₁ hn₁.1.2)
  have hd₂ : 2 ^ a ∣ n₂ := by rw [← hn₂.2]; exact two_pow_v2_dvd (hpos n₂ hn₂.1.2)
  change n₁ / 2 ^ a = n₂ / 2 ^ a at heq
  calc n₁ = 2 ^ a * (n₁ / 2 ^ a) := (Nat.mul_div_cancel' hd₁).symm
    _ = 2 ^ a * (n₂ / 2 ^ a) := by rw [heq]
    _ = n₂ := Nat.mul_div_cancel' hd₂

private lemma erg_shell_decay_and_density_one_of_bound (E : Set ℕ) (P : ℕ → Prop)
    (hEP : {n : ℕ | ¬ P n} = E) (N₀ : ℕ) (g : ℕ → ℝ)
    (hg_nn : ∀ K, 0 ≤ g K) (hg_lim : Filter.Tendsto g Filter.atTop (nhds 0))
    (hshell : ∀ K : ℕ, N₀ ≤ K → dyadicShellDensity E K ≤ g K) :
    HasDyadicShellDecay E ∧ HasNaturalDensityZero E ∧ HasNatDensityOne P := by
  have hdecay : HasDyadicShellDecay E := by
    rw [HasDyadicShellDecay, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hg_lim ε hε
    refine ⟨max N₀ M₀, fun K hK => ?_⟩
    have hm0 := hM₀ K (le_trans (le_max_right _ _) hK)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nn K)] at hm0
    have hnn : 0 ≤ dyadicShellDensity E K := by unfold dyadicShellDensity; positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact (hshell K (le_trans (le_max_left _ _) hK)).trans_lt hm0
  exact ⟨hdecay, dyadic_shell_decay_implies_natural_density_zero E hdecay,
    by have hnat0 := dyadic_shell_decay_implies_natural_density_zero E hdecay; unfold HasNatDensityOne; rwa [hEP]⟩

/-! ## 2. Exact Ergodic Upper Stopping-Time Law (`2 / (2 - log₂ 3) + ε`) -/

private lemma erg_even_to_odd_stop_lift (α : ℝ) (hα : 1 ≤ α) (m₀ K : ℕ) (f : ℕ → ℝ) (E : Set ℕ)
    (C ρ : ℝ) (hC_nn : 0 ≤ C) (hρ_nn : 0 ≤ ρ)
    (hE_spec : ∀ n ∈ E, 1 ≤ n ∧ ∀ t ≤ Nat.floor (α * (Nat.log 2 n : ℝ)),
      f n < ((Nat.iterate collatzShortcut t n : ℕ) : ℝ))
    (hfloor : ∀ n : ℕ, 2 ^ K ≤ n → ((2 ^ m₀ : ℕ) : ℝ) ≤ f n)
    (hodd_bd : ∀ m : ℕ, m ≤ K →
      (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
          ∀ t ≤ Nat.floor (α * (m : ℝ)), 2 ^ m₀ < Nat.iterate collatzShortcut t u)).card : ℝ) ≤
        C * (2 : ℝ) ^ m * ρ) :
    dyadicShellDensity E K ≤ 4 * C * ρ := by
  let fiber : ℕ → Finset ℕ := fun a => (dyadicShell E K).filter (fun n => v2 n = a)
  have hfiber_bd : ∀ a ∈ Finset.range (K + 1), ((fiber a).card : ℝ) ≤ C * (2 : ℝ) ^ (K - a) * ρ := by
    intro a ha; rw [Finset.mem_range] at ha
    have ha_le : a ≤ K := Nat.lt_succ_iff.mp ha
    have h2Ka : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' ha_le]
    have h2Ka1 : 2 ^ (K + 1) = 2 ^ a * 2 ^ (K - a + 1) := by rw [← pow_add]; congr 1; omega
    have hmaps : ∀ n ∈ fiber a, n / 2 ^ a ∈
        (oddDyadicShell (K - a + 1)).filter (fun u : ℕ =>
          ∀ t_u ≤ Nat.floor (α * ((K - a : ℕ) : ℝ)), 2 ^ m₀ < Nat.iterate collatzShortcut t_u u) := by
      intro n hn
      rw [Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
      rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, hn_E⟩, hvn⟩
      obtain ⟨hn_pos, hn_exc⟩ := hE_spec n hn_E
      have hdvd_n : 2 ^ a ∣ n := by rw [← hvn]; exact two_pow_v2_dvd hn_pos
      have hu_odd : (n / 2 ^ a) % 2 = 1 := by rw [← hvn]; exact div_two_pow_v2_odd hn_pos
      have hn_eq : 2 ^ a * (n / 2 ^ a) = n := Nat.mul_div_cancel' hdvd_n
      have hlog_n : Nat.log 2 n = K := Nat.log_eq_of_pow_le_of_lt_pow hn_lo hn_hi
      have hfn_ge : ((2 ^ m₀ : ℕ) : ℝ) ≤ f n := hfloor n hn_lo
      have hu_exc_all : ∀ t_u ≤ Nat.floor (α * ((K - a : ℕ) : ℝ)),
          2 ^ m₀ < Nat.iterate collatzShortcut t_u (n / 2 ^ a) := by
        intro t_u ht_u
        have ht_n : t_u + a ≤ Nat.floor (α * (Nat.log 2 n : ℝ)) := by
          rw [hlog_n]; refine Nat.le_floor ?_
          have hfl : (Nat.floor (α * ((K - a : ℕ) : ℝ)) : ℝ) ≤ α * ((K - a : ℕ) : ℝ) :=
            Nat.floor_le (by positivity)
          have htu_R : (t_u : ℝ) ≤ (Nat.floor (α * ((K - a : ℕ) : ℝ)) : ℝ) := by exact_mod_cast ht_u
          have hsub_R : ((K - a : ℕ) : ℝ) = (K : ℝ) - (a : ℝ) := Nat.cast_sub ha_le
          have h1 : (a : ℝ) ≤ α * (a : ℝ) := by nlinarith [hα, (Nat.cast_nonneg a : 0 ≤ (a : ℝ))]
          have hmul_sub : α * ((K : ℝ) - (a : ℝ)) = α * (K : ℝ) - α * (a : ℝ) := by ring
          have hadd_R : ((t_u + a : ℕ) : ℝ) = (t_u : ℝ) + (a : ℝ) := Nat.cast_add t_u a
          rw [hsub_R, hmul_sub] at htu_R hfl; rw [hadd_R]; linarith [hfl, htu_R, h1]
        have hstep := hn_exc (t_u + a) ht_n
        have hiter : Nat.iterate collatzShortcut (t_u + a) n =
            Nat.iterate collatzShortcut t_u (n / 2 ^ a) := by
          rw [Function.iterate_add_apply]; nth_rw 1 [← hn_eq]; rw [iterate_collatzShortcut_pow2_mul]
        rw [hiter] at hstep; exact Nat.cast_lt.mp (lt_of_le_of_lt hfn_ge hstep)
      rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico]
      simp only [Nat.add_sub_cancel]
      exact ⟨⟨⟨Nat.le_of_mul_le_mul_left (by rw [← h2Ka, hn_eq]; exact hn_lo) (by positivity),
        Nat.lt_of_mul_lt_mul_left (by rw [hn_eq, ← h2Ka1]; exact hn_hi)⟩, hu_odd⟩, hu_exc_all⟩
    have hinj := erg_v2_fiber_inj E K a (fun n hn => (hE_spec n hn).1)
    have hcard_le : ((fiber a).card : ℝ) ≤
        (((oddDyadicShell (K - a + 1)).filter (fun u : ℕ =>
          ∀ t_u ≤ Nat.floor (α * ((K - a : ℕ) : ℝ)),
            2 ^ m₀ < Nat.iterate collatzShortcut t_u u)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps hinj
    exact hcard_le.trans (hodd_bd (K - a) (Nat.sub_le K a))
  have htot_card : ((dyadicShell E K).card : ℝ) ≤ 2 * C * (2 : ℝ) ^ K * ρ := by
    have hR_card : ((dyadicShell E K).card : ℝ) ≤ ∑ a ∈ Finset.range (K + 1), ((fiber a).card : ℝ) := by
      exact_mod_cast (by rw [erg_dyadicShell_v2_partition E K]; exact Finset.card_biUnion_le :
        (dyadicShell E K).card ≤ _)
    calc ((dyadicShell E K).card : ℝ)
        ≤ ∑ a ∈ Finset.range (K + 1), C * (2 : ℝ) ^ (K - a) * ρ := hR_card.trans (Finset.sum_le_sum hfiber_bd)
      _ = (C * ρ) * ∑ a ∈ Finset.range (K + 1), (2 : ℝ) ^ (K - a) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (C * ρ) * (2 * (2 : ℝ) ^ K) :=
          mul_le_mul_of_nonneg_left (erg_sum_two_pow_sub K (K + 1) le_rfl) (mul_nonneg hC_nn hρ_nn)
      _ = 2 * C * (2 : ℝ) ^ K * ρ := by ring
  unfold dyadicShellDensity; rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)]
  nlinarith [htot_card, show 0 ≤ C * (2 : ℝ) ^ K * ρ by positivity]

/-- **Principal Declaration 2 (`unconditional_collatz_exact_ergodic_stopping_upper_bound`):**
Unconditional exact ergodic stopping-time upper law: for every `ε > 0`, there exists an explicit
quasi-polylogarithmic constant `C_ε > 0` such that almost all `n : ℕ` (`HasDyadicShellDecay`,
`HasNaturalDensityZero`, and `HasNatDensityOne`) drop below
`Real.exp (C_ε * (Real.log (Real.log (n : ℝ))) ^ 2)` within step budget
`t ≤ ⌊(2 / (2 - Real.log 3 / Real.log 2) + ε) * Nat.log 2 n⌋₊`. -/
theorem unconditional_collatz_exact_ergodic_stopping_upper_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C_ε : ℝ, 0 < C_ε ∧
      let f_ε : ℕ → ℝ := fun n => Real.exp (C_ε * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))
      let τ_ε : ℕ → ℕ := fun n =>
        Nat.floor ((2 / (2 - Real.log 3 / Real.log 2) + ε) * (Nat.log 2 n : ℝ))
      let E_ε : Set ℕ := {n : ℕ | 1 ≤ n ∧
        ∀ t ≤ τ_ε n, f_ε n < ((Nat.iterate collatzShortcut t n : ℕ) : ℝ)}
      (∀ K : ℕ, 4 ≤ K →
        dyadicShellDensity E_ε K ≤ (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ))) ∧
      HasDyadicShellDecay E_ε ∧
      HasNaturalDensityZero E_ε ∧
      HasNatDensityOne (fun n => ¬ (1 ≤ n ∧
        ∀ t ≤ τ_ε n, f_ε n < ((Nat.iterate collatzShortcut t n : ℕ) : ℝ))) := by
  obtain ⟨M, m_min, hM, hm_min, hwin_step⟩ :=
    parameterised_checkpoint_window_and_ergodic_step_budget ε hε
  let L_ε : ℕ := max m_min (256 * M ^ 2)
  have hL_pos : 1 ≤ L_ε := le_trans (Nat.succ_le_of_lt (by positivity : 0 < 256 * M ^ 2)) (le_max_right _ _)
  let C_ε : ℝ := (L_ε : ℝ) * (2 ^ 30 : ℝ)
  refine ⟨C_ε, by dsimp [C_ε]; positivity, ?_⟩
  dsimp only
  let α : ℝ := ergodicGamma + ε
  let f_ε : ℕ → ℝ := fun n => Real.exp (C_ε * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))
  let τ_ε : ℕ → ℕ := fun n => Nat.floor (α * (Nat.log 2 n : ℝ))
  let E_ε : Set ℕ := {n : ℕ | 1 ≤ n ∧ ∀ t ≤ τ_ε n, f_ε n < ((Nat.iterate collatzShortcut t n : ℕ) : ℝ)}
  have hα_ge1 : 1 ≤ α := by linarith [erg_gamma_bounds.1]
  have hstep_b : ∀ m : ℕ, m_min ≤ m →
      ∀ s ∈ Finset.Icc (10 * (m / 22) - 8 * (m / 512)) (10 * (m / 22)),
      ∀ S_val ∈ Finset.Icc (2 * s - (s / M + 1)) (2 * s + (s / M + 1)),
      ∀ d : ℕ, d ≤ 2 →
        10 * (Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val) + 3) ≤ 9 * m ∧
        S_val + Nat.floor (α * ((Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val) + d : ℕ) : ℝ)) ≤
          Nat.floor (α * (m : ℝ)) := by
    intro m hm s hs S_val hS d hd
    have hw := (hwin_step m hm).2 s hs S_val hS
    exact ⟨(hw.1 d hd).1, (hw.1 d hd).2.2⟩
  have hshell : ∀ K : ℕ, 4 ≤ K →
      dyadicShellDensity E_ε K ≤ (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ)) := by
    intro K hK
    let v := Nat.log 2 K; let r := 8 * (v + 1); let m₀_base := 2 ^ 24 * (v + 1) ^ 2; let m₀ := L_ε * m₀_base
    have hm0_base_pos : 1 ≤ m₀_base := by
      have hsq : 1 ≤ (v + 1) ^ 2 := Nat.one_le_pow 2 (v + 1) (by omega)
      exact Nat.mul_le_mul (by decide : 1 ≤ 2 ^ 24) hsq
    have hm₀_min : m_min ≤ m₀ := le_trans (le_max_left _ _) (Nat.le_mul_of_pos_right L_ε hm0_base_pos)
    have hodd_bd : ∀ m : ℕ, m ≤ K →
        (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
            ∀ t ≤ Nat.floor (α * (m : ℝ)), 2 ^ m₀ < Nat.iterate collatzShortcut t u)).card : ℝ) ≤
          ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1) *
            (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) := by
      intro m hmK
      exact odd_ergodic_stopping_hierarchy α M m_min hM hm_min hstep_b r K m₀ m hm₀_min hmK
        (le_trans (diag_guard_holds K m hmK) (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left m₀_base hL_pos)))
    have hfloor : ∀ n : ℕ, 2 ^ K ≤ n → ((2 ^ m₀ : ℕ) : ℝ) ≤ f_ε n := by
      intro n hn
      have hbase := two_pow_m0_le_quasi_polylog K n hK hn
      change ((2 ^ m₀_base : ℕ) : ℝ) ≤
        Real.exp ((2 ^ 30 : ℝ) * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ)) at hbase
      have hpow_eq : ((2 ^ m₀ : ℕ) : ℝ) = (((2 ^ m₀_base : ℕ) : ℝ)) ^ L_ε := by
        dsimp [m₀]; rw [mul_comm L_ε m₀_base, pow_mul, Nat.cast_pow]
      rw [hpow_eq]
      calc (((2 ^ m₀_base : ℕ) : ℝ)) ^ L_ε
          ≤ (Real.exp ((2 ^ 30 : ℝ) * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))) ^ L_ε :=
            pow_le_pow_left₀ (by positivity) hbase L_ε
        _ = Real.exp ((L_ε : ℝ) * ((2 ^ 30 : ℝ) * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))) :=
            (Real.exp_nat_mul _ L_ε).symm
        _ = f_ε n := by dsimp [f_ε, C_ε]; rw [← mul_assoc]
    have hlift := erg_even_to_odd_stop_lift α hα_ge1 m₀ K f_ε E_ε
      (((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1))
      ((2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ))) (by positivity) (by positivity)
      (fun _ hn => hn) hfloor hodd_bd
    have hexp_le : (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ (-(m₀_base : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hL_ge : ((256 * M ^ 2 : ℕ) : ℝ) ≤ (L_ε : ℝ) := by exact_mod_cast le_max_right m_min (256 * M ^ 2)
      have hD_pos : (0 : ℝ) < ((256 * M ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by positivity : 0 < 256 * M ^ 2)
      have h1 : (m₀_base : ℝ) ≤ (m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ) := by
        rw [le_div_iff₀ hD_pos]; dsimp [m₀]; push_cast
        have : ((256 * M ^ 2 : ℕ) : ℝ) * (m₀_base : ℝ) ≤ (L_ε : ℝ) * (m₀_base : ℝ) :=
          mul_le_mul_of_nonneg_right hL_ge (by positivity)
        push_cast at this; linarith
      have h2 : (m₀_base : ℝ) / ((2 ^ 16 : ℕ) : ℝ) ≤ (m₀_base : ℝ) := div_le_self (by positivity) (by norm_num)
      rw [neg_div, neg_div]; linarith
    exact (hlift.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))).trans (diag_exp_absorption K)
  have hg_lim : Filter.Tendsto (fun K : ℕ => (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ)))
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)) δ hδ
    refine ⟨2 ^ M₀, fun K hK => ?_⟩
    have hlog : M₀ ≤ Nat.log 2 K :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) (Nat.ne_of_gt (lt_of_lt_of_le (Nat.pow_pos (by decide)) hK))).mpr hK
    have hv_ge : M₀ ≤ (Nat.log 2 K + 1) ^ 2 :=
      calc M₀ ≤ Nat.log 2 K + 1 := by omega
        _ ≤ (Nat.log 2 K + 1) * (Nat.log 2 K + 1) := Nat.le_mul_self _
        _ = (Nat.log 2 K + 1) ^ 2 := (sq _).symm
    have hm0 := hM₀ ((Nat.log 2 K + 1) ^ 2) hv_ge
    have hrew : (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ)) =
        (1 / 2 : ℝ) ^ ((Nat.log 2 K + 1) ^ 2) := by
      rw [← Real.rpow_natCast (1 / 2 : ℝ), one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    rw [hrew]; exact hm0
  obtain ⟨hdec, hnat0, hnat1⟩ := erg_shell_decay_and_density_one_of_bound E_ε
    (fun n => ¬ (1 ≤ n ∧ ∀ t ≤ τ_ε n, f_ε n < ((Nat.iterate collatzShortcut t n : ℕ) : ℝ)))
    (by ext n; simp [E_ε]) 4 _ (fun _ => by positivity) hg_lim hshell
  exact ⟨hshell, hdec, hnat0, hnat1⟩

/-! ## 3. Pre-Exhaustion Lower-Drift Concentration (`γ_short⁻¹ = 1 - (1 / 2) log₂ 3`) -/

private lemma erg_collatzShortcut_pos (d x : ℕ) (hx : 1 ≤ x) :
    1 ≤ Nat.iterate collatzShortcut d x := by
  induction d with
  | zero => simpa using hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']; set y := Nat.iterate collatzShortcut k x; unfold collatzShortcut
    by_cases hy : y % 2 = 0
    · simp only [hy, ↓reduceIte]; have := Nat.div_add_mod y 2; omega
    · simp only [hy, ↓reduceIte]; have := Nat.div_add_mod (3 * y + 1) 2; omega

private lemma erg_two_pow_mul_iterate_ge (d : ℕ) :
    ∀ x : ℕ, x ≤ 2 ^ d * Nat.iterate collatzShortcut d x := by
  induction d with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    have h1 : x ≤ 2 * collatzShortcut x := by
      unfold collatzShortcut; split_ifs with h
      · rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)]
      · have hdm := Nat.div_add_mod (3 * x + 1) 2
        have hmod := Nat.mod_lt (3 * x + 1) (by decide : 0 < 2)
        omega
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc]
    exact le_trans h1 (Nat.mul_le_mul_left 2 (ih (collatzShortcut x)))

private lemma erg_iterate_le_two_pow_mul (d x : ℕ) (hx : 1 ≤ x) :
    Nat.iterate collatzShortcut d x ≤ 2 ^ d * x := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    have hpos := erg_collatzShortcut_pos k x hx
    have h1 : collatzShortcut (Nat.iterate collatzShortcut k x) ≤ 2 * Nat.iterate collatzShortcut k x := by
      unfold collatzShortcut; split_ifs with h
      · exact le_trans (Nat.div_le_self _ 2) (by omega)
      · exact Nat.div_le_of_le_mul (by omega)
    exact le_trans h1 (Nat.mul_le_mul_left 2 ih)

private lemma erg_iterate_diff_ge (t₁ t₂ x : ℕ) (hx : 1 ≤ x) :
    Nat.iterate collatzShortcut t₂ x ≤
      2 ^ (if t₁ ≤ t₂ then t₂ - t₁ else t₁ - t₂) * Nat.iterate collatzShortcut t₁ x := by
  by_cases hle : t₁ ≤ t₂
  · simp only [hle, ↓reduceIte]
    conv_lhs => rw [show t₂ = (t₂ - t₁) + t₁ by omega, Function.iterate_add_apply]
    exact erg_iterate_le_two_pow_mul (t₂ - t₁) _ (erg_collatzShortcut_pos t₁ x hx)
  · simp only [hle, ↓reduceIte]
    have hle' : t₂ ≤ t₁ := Nat.le_of_not_ge hle
    conv_rhs => arg 2; rw [show t₁ = (t₁ - t₂) + t₂ from (Nat.sub_add_cancel hle').symm,
      Function.iterate_add_apply]
    exact erg_two_pow_mul_iterate_ge (t₁ - t₂) (Nat.iterate collatzShortcut t₂ x)

private lemma erg_log2_le_two_sqrt (K : ℕ) :
    ((Nat.log 2 K : ℕ) : ℝ) ≤ 2 * Real.sqrt (K : ℝ) := by
  by_cases hK : K = 0
  · subst hK; simp
  · let v := Nat.log 2 K
    have hv_pow : v ≤ 2 * 2 ^ (v / 2) := by
      have h1 : v / 2 + 1 ≤ 2 ^ (v / 2) := Nat.lt_two_pow_self; omega
    have hv_sq : v ^ 2 ≤ 4 * K := by
      calc v ^ 2 ≤ (2 * 2 ^ (v / 2)) ^ 2 := Nat.pow_le_pow_left hv_pow 2
        _ = 4 * 2 ^ (2 * (v / 2)) := by rw [mul_pow, ← pow_mul]; ring
        _ ≤ 4 * 2 ^ v := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le v 2))
        _ ≤ 4 * K := Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 2 hK)
    have hR : ((v : ℝ)) ^ 2 ≤ (2 * Real.sqrt (K : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]; norm_num; exact_mod_cast hv_sq
    exact le_of_sq_le_sq hR (by positivity)

private lemma erg_cube_le_twentyseven_two_pow (e : ℕ) : e ^ 3 ≤ 27 * 2 ^ e := by
  let q := e / 3
  have h1 : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
  calc e ^ 3 ≤ (3 * (q + 1)) ^ 3 := Nat.pow_le_pow_left (by dsimp [q]; omega) 3
    _ = 27 * (q + 1) ^ 3 := by ring
    _ ≤ 27 * (2 ^ q) ^ 3 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left h1 3)
    _ = 27 * 2 ^ (3 * q) := by rw [← pow_mul, mul_comm 3 q]
    _ ≤ 27 * 2 ^ e := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le e 3))

noncomputable def ergLowerDriftSet (β ε : ℝ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧
    Real.log ((Nat.iterate collatzShortcut (Nat.floor (β * (Nat.log 2 n : ℝ))) n : ℕ) : ℝ) / Real.log 2 <
      (1 - β * (1 - Real.log 3 / (2 * Real.log 2)) - ε) * (Nat.log 2 n : ℝ)}

private lemma erg_high_v2_shell_sum (E : Set ℕ) (K a_cut : ℕ)
    (hpos : ∀ n ∈ E, 1 ≤ n) (hpow_cut : K + 1 ≤ 2 ^ a_cut) :
    ∑ a ∈ Finset.Ico (a_cut + 1) (K + 1),
        (((dyadicShell E K).filter (fun n => v2 n = a)).card : ℝ) ≤
      2 * (2 : ℝ) ^ K / ((K + 1 : ℕ) : ℝ) := by
  let fiber : ℕ → Finset ℕ := fun a => (dyadicShell E K).filter (fun n => v2 n = a)
  have hhigh_bd : ∀ a ∈ Finset.Ico (a_cut + 1) (K + 1), ((fiber a).card : ℝ) ≤ (2 : ℝ) ^ (K - a) := by
    intro a ha; rw [Finset.mem_Ico] at ha
    have ha_le : a ≤ K := Nat.lt_succ_iff.mp ha.2
    have h2Ka : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' ha_le]
    have h2Ka1 : 2 ^ (K + 1) = 2 ^ a * 2 ^ (K - a + 1) := by rw [← pow_add]; congr 1; omega
    have hmaps : ∀ n ∈ fiber a, n / 2 ^ a ∈ Finset.Ico (2 ^ (K - a)) (2 ^ (K - a + 1)) := by
      intro n hn; rw [Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
      rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, hn_E⟩, hvn⟩
      have hn_eq : 2 ^ a * (n / 2 ^ a) = n :=
        Nat.mul_div_cancel' (by rw [← hvn]; exact two_pow_v2_dvd (hpos n hn_E))
      exact Finset.mem_Ico.mpr ⟨Nat.le_of_mul_le_mul_left (by rw [← h2Ka, hn_eq]; exact hn_lo) (by positivity),
        Nat.lt_of_mul_lt_mul_left (by rw [hn_eq, ← h2Ka1]; exact hn_hi)⟩
    have hc := Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps (erg_v2_fiber_inj E K a hpos)
    rw [Nat.card_Ico, pow_succ', two_mul, Nat.add_sub_cancel] at hc; exact_mod_cast hc
  have hnat_hi : 2 ^ a_cut * ∑ a ∈ Finset.Ico (a_cut + 1) (K + 1), 2 ^ (K - a) ≤ 2 * 2 ^ K := by
    rw [Finset.mul_sum]
    have himg : Finset.Ico (a_cut + 1) (K + 1) =
        (Finset.range (K - a_cut)).image (fun b => a_cut + 1 + b) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      exact ⟨fun hx => ⟨x - (a_cut + 1), by omega, by omega⟩, fun ⟨b, hb, hx⟩ => by omega⟩
    have heq : ∑ a ∈ Finset.Ico (a_cut + 1) (K + 1), 2 ^ a_cut * 2 ^ (K - a) ≤
        ∑ b ∈ Finset.range (K - a_cut), 2 ^ (K - 1 - b) := by
      rw [himg, Finset.sum_image (fun _ _ _ _ h => by omega)]
      refine Finset.sum_le_sum fun b hb => ?_
      rw [Finset.mem_range] at hb; rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have hgeom2 : ∀ n : ℕ, ∑ b ∈ Finset.range n, 2 ^ (n - 1 - b) ≤ 2 ^ n := by
      intro n; induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ']; simp only [Nat.succ_sub_one, Nat.sub_zero]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have hsub : ∑ x ∈ Finset.range k, 2 ^ (k - (x + 1)) = ∑ x ∈ Finset.range k, 2 ^ (k - 1 - x) :=
              Finset.sum_congr rfl fun x _ => by congr 1; omega
          rw [hsub, pow_succ']; omega
    have h3 : ∑ b ∈ Finset.range (K - a_cut), 2 ^ (K - 1 - b) ≤ 2 ^ K :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le K a_cut))
        fun _ _ _ => Nat.zero_le _).trans (hgeom2 K)
    exact le_trans heq (le_trans h3 (Nat.le_mul_of_pos_left _ (by decide)))
  have hR_hi : (2 : ℝ) ^ a_cut * ∑ a ∈ Finset.Ico (a_cut + 1) (K + 1), (2 : ℝ) ^ (K - a) ≤
      2 * (2 : ℝ) ^ K := by exact_mod_cast hnat_hi
  have hK1_pow : ((K + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ a_cut := by exact_mod_cast hpow_cut
  have hsum_hi : ∑ a ∈ Finset.Ico (a_cut + 1) (K + 1), (2 : ℝ) ^ (K - a) ≤
      2 * (2 : ℝ) ^ K / ((K + 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    calc (∑ a ∈ Finset.Ico (a_cut + 1) (K + 1), (2 : ℝ) ^ (K - a)) * ((K + 1 : ℕ) : ℝ)
        ≤ (∑ a ∈ Finset.Ico (a_cut + 1) (K + 1), (2 : ℝ) ^ (K - a)) * (2 : ℝ) ^ a_cut :=
          mul_le_mul_of_nonneg_left hK1_pow (Finset.sum_nonneg fun _ _ => by positivity)
      _ ≤ 2 * (2 : ℝ) ^ K := by linarith
  exact (Finset.sum_le_sum hhigh_bd).trans hsum_hi

private lemma erg_lower_log_drift_contradiction (β ε : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    (M K a_cut a s z S_u t_u diff_u : ℕ) (hM_pos_R : (0 : ℝ) < (M : ℝ)) (hM_eps : 8 / ε ≤ (M : ℝ))
    (ha_le_cut : a ≤ a_cut) (ha_le : a ≤ K) (herr_eps : 4 * (a_cut : ℝ) + 12 ≤ (ε / 2) * (K : ℝ))
    (hs_hi_R : 2 * (s : ℝ) ≤ β * ((K - a : ℕ) : ℝ)) (hs_lo_R : β * ((K - a : ℕ) : ℝ) - 2 < 2 * (s : ℝ))
    (hSu_Icc : 2 * s - (s / M + 1) ≤ S_u ∧ S_u ≤ 2 * s + (s / M + 1))
    (htu_bounds : β * (K : ℝ) - 1 - (a : ℝ) ≤ (t_u : ℝ) ∧ (t_u : ℝ) ≤ β * (K : ℝ) - (a : ℝ))
    (hdiff_eq : diff_u = if t_u ≤ S_u then S_u - t_u else t_u - S_u)
    (hz_pos : 1 ≤ z) (hpow_z : 3 ^ s * 2 ^ (K - a) ≤ 2 ^ (S_u + diff_u) * z)
    (hlt_raw : Real.log (z : ℝ) / Real.log 2 < (1 - β * (1 - Real.log 3 / (2 * Real.log 2)) - ε) * (K : ℝ)) : False := by
  have hbm_le_m : β * ((K - a : ℕ) : ℝ) ≤ ((K - a : ℕ) : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) hβ1.le
  have hl2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ineq : ((K - a : ℕ) : ℝ) + (Real.log 3 / Real.log 2) * (s : ℝ) ≤
      (S_u : ℝ) + (diff_u : ℝ) + Real.log (z : ℝ) / Real.log 2 := by
    have hpow_R : (3 : ℝ) ^ s * (2 : ℝ) ^ (K - a) ≤ (2 : ℝ) ^ (S_u + diff_u) * (z : ℝ) := by exact_mod_cast hpow_z
    have hz_R_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz_pos
    have hlg := Real.log_le_log (by positivity) hpow_R
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hz_R_pos.ne', Real.log_pow, Real.log_pow, Real.log_pow] at hlg
    have hdiv := (div_le_div_iff_of_pos_right hl2_pos).mpr hlg
    have hL1 : ((s : ℝ) * Real.log 3 + ((K - a : ℕ) : ℝ) * Real.log 2) / Real.log 2 =
        ((K - a : ℕ) : ℝ) + (Real.log 3 / Real.log 2) * (s : ℝ) := by field_simp; ring
    have hL2 : (((S_u + diff_u : ℕ) : ℝ) * Real.log 2 + Real.log (z : ℝ)) / Real.log 2 =
        (S_u : ℝ) + (diff_u : ℝ) + Real.log (z : ℝ) / Real.log 2 := by push_cast; field_simp
    rw [← hL1, ← hL2]; exact hdiv
  have hmK_R : ((K - a : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Nat.sub_le K a)
  have hsM_K : ((s / M : ℕ) : ℝ) ≤ (K : ℝ) / (2 * (M : ℝ)) := by
    have h1 : ((s / M : ℕ) : ℝ) ≤ (s : ℝ) / (M : ℝ) := by rw [le_div_iff₀ hM_pos_R]; exact_mod_cast Nat.div_mul_le_self s M
    have hsK : (s : ℝ) ≤ (K : ℝ) / 2 := by linarith [hs_hi_R, le_trans hbm_le_m hmK_R]
    calc ((s / M : ℕ) : ℝ) ≤ ((K : ℝ) / 2) / (M : ℝ) := h1.trans (div_le_div_of_nonneg_right hsK hM_pos_R.le)
      _ = (K : ℝ) / (2 * (M : ℝ)) := by ring
  have hSu_hi_R : (S_u : ℝ) ≤ β * (K : ℝ) + (K : ℝ) / (2 * (M : ℝ)) + 1 := by
    have h1 : (S_u : ℝ) ≤ 2 * (s : ℝ) + ((s / M : ℕ) : ℝ) + 1 := by exact_mod_cast hSu_Icc.2
    linarith [mul_le_mul_of_nonneg_left hmK_R hβ0.le]
  have hSu_lo_R : β * ((K - a : ℕ) : ℝ) - 2 - (K : ℝ) / (2 * (M : ℝ)) - 1 ≤ (S_u : ℝ) := by
    have h1 : 2 * (s : ℝ) ≤ (S_u : ℝ) + ((s / M : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : 2 * s ≤ S_u + s / M + 1)
    linarith
  have hm_sub : ((K - a : ℕ) : ℝ) = (K : ℝ) - (a : ℝ) := Nat.cast_sub ha_le
  have hdist_R : (diff_u : ℝ) ≤ (K : ℝ) / (2 * (M : ℝ)) + (a : ℝ) + 4 := by
    have hba : β * (a : ℝ) ≤ (a : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg a) hβ1.le
    have hbm_eq : β * ((K - a : ℕ) : ℝ) = β * (K : ℝ) - β * (a : ℝ) := by rw [hm_sub]; ring
    have h_diff_le : (diff_u : ℝ) = if t_u ≤ S_u then (S_u : ℝ) - (t_u : ℝ) else (t_u : ℝ) - (S_u : ℝ) := by
      rw [hdiff_eq]; split_ifs with hle <;> exact Nat.cast_sub (by omega)
    rw [h_diff_le]; split_ifs <;> linarith [htu_bounds.1, htu_bounds.2, hSu_hi_R, hSu_lo_R, hbm_eq, hba]
  have hKM_eps : (K : ℝ) / (M : ℝ) ≤ (ε / 8) * (K : ℝ) := by
    rw [div_le_iff₀ hM_pos_R]
    have h1 : (8 : ℝ) ≤ ε * (M : ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hε).mp hM_eps
    nlinarith [show (0 : ℝ) ≤ (K : ℝ) by positivity]
  have hl32 := erg_log2_3_bounds
  have ha_R_le : (a : ℝ) ≤ (a_cut : ℝ) := by exact_mod_cast ha_le_cut
  have hs_lo1 : (β / 2) * ((K - a : ℕ) : ℝ) - 1 ≤ (s : ℝ) := by linarith [hs_lo_R]
  have hl3_term : (Real.log 3 / Real.log 2) * ((β / 2) * ((K - a : ℕ) : ℝ) - 1) ≤
      (Real.log 3 / Real.log 2) * (s : ℝ) := mul_le_mul_of_nonneg_left hs_lo1 (by linarith [hl32.1])
  have hl3_sub : (Real.log 3 / Real.log 2) * ((β / 2) * ((K - a : ℕ) : ℝ) - 1) ≥
      (Real.log 3 / Real.log 2) * ((β / 2) * (K : ℝ)) - 2 * (a : ℝ) - 2 := by
    rw [hm_sub]
    have h12 : (Real.log 3 / Real.log 2) * (β / 2) ≤ 1 := by nlinarith [hl32.2, hβ1]
    have h2a : (Real.log 3 / Real.log 2) * (β / 2) * (a : ℝ) ≤ 2 * (a : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg a)
    linarith [hl32.2]
  have hSu_plus_dist : (S_u : ℝ) + (diff_u : ℝ) ≤ β * (K : ℝ) + (ε / 8) * (K : ℝ) + (a : ℝ) + 5 := by
    have hhalf : (K : ℝ) / (2 * (M : ℝ)) + (K : ℝ) / (2 * (M : ℝ)) = (K : ℝ) / (M : ℝ) := by ring
    linarith [hSu_hi_R, hdist_R, hKM_eps, hhalf]
  have hlt : Real.log (z : ℝ) / Real.log 2 <
      (K : ℝ) - β * (K : ℝ) + (Real.log 3 / Real.log 2) * ((β / 2) * (K : ℝ)) - ε * (K : ℝ) := by
    have hsub : (1 - β * (1 - Real.log 3 / (2 * Real.log 2)) - ε) * (K : ℝ) =
        (K : ℝ) - β * (K : ℝ) + (Real.log 3 / Real.log 2) * ((β / 2) * (K : ℝ)) - ε * (K : ℝ) := by field_simp; ring
    exact lt_of_lt_of_eq hlt_raw hsub
  have hcomb : ((K - a : ℕ) : ℝ) + (Real.log 3 / Real.log 2) * (s : ℝ) < (S_u : ℝ) + (diff_u : ℝ) +
      ((K : ℝ) - β * (K : ℝ) + (Real.log 3 / Real.log 2) * ((β / 2) * (K : ℝ)) - ε * (K : ℝ)) :=
    lt_of_le_of_lt hlog_ineq (add_lt_add_of_le_of_lt le_rfl hlt)
  have hepsK_nn : 0 ≤ ε * (K : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg K)
  linarith [hcomb, hSu_plus_dist, herr_eps, hl3_term, hl3_sub, hm_sub, ha_R_le, hepsK_nn]

private lemma erg_lower_v2_div_mem_chernoff (β ε : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    (M K a_cut a s : ℕ) (hM_pos_R : (0 : ℝ) < (M : ℝ)) (hM_eps : 8 / ε ≤ (M : ℝ))
    (ha_le_cut : a ≤ a_cut) (ha_cut_beta : (a_cut : ℝ) + 4 ≤ (β / 2) * (K : ℝ))
    (ha_le : a ≤ K) (herr_eps : 4 * (a_cut : ℝ) + 12 ≤ (ε / 2) * (K : ℝ))
    (hs_hi_R : 2 * (s : ℝ) ≤ β * ((K - a : ℕ) : ℝ)) (hs_lo_R : β * ((K - a : ℕ) : ℝ) - 2 < 2 * (s : ℝ)) :
    ∀ n ∈ (dyadicShell (ergLowerDriftSet β ε) K).filter (fun n => v2 n = a),
      n / 2 ^ a ∈ (oddDyadicShell ((K - a) + 1)).filter (fun x => ¬ ∃ S_v ∈ Finset.Icc
        (2 * s - (s / M + 1)) (2 * s + (s / M + 1)), syrHalvingTuple s x ∈ goodDriftSlice s S_v (s / M + 1)) := by
  have h2Ka : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' ha_le]
  have h2Ka1 : 2 ^ (K + 1) = 2 ^ a * 2 ^ ((K - a) + 1) := by rw [← pow_add]; congr 1; omega
  intro n hn
  rw [Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
  rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, hn_pos, hn_low⟩, hvn⟩
  have hu_odd : (n / 2 ^ a) % 2 = 1 := by rw [← hvn]; exact div_two_pow_v2_odd hn_pos
  have hn_eq : 2 ^ a * (n / 2 ^ a) = n := Nat.mul_div_cancel' (by rw [← hvn]; exact two_pow_v2_dvd hn_pos)
  let u := n / 2 ^ a
  have hu_lo : 2 ^ (K - a) ≤ u := Nat.le_of_mul_le_mul_left (by rw [← h2Ka, hn_eq]; exact hn_lo) (by positivity)
  have hu_sh : u ∈ oddDyadicShell ((K - a) + 1) := by
    rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico, Nat.add_sub_cancel]
    exact ⟨⟨hu_lo, Nat.lt_of_mul_lt_mul_left (by rw [hn_eq, ← h2Ka1]; exact hn_hi)⟩, hu_odd⟩
  refine Finset.mem_filter.mpr ⟨hu_sh, ?_⟩
  rintro ⟨S_u, hSu_Icc, hg⟩
  rw [goodDriftSlice, Finset.mem_filter, posTuplesLe_mem_iff] at hg
  rw [Finset.mem_Icc] at hSu_Icc
  have hSu_eq : (syrHalvingTuple s u).sum = S_u := hg.2.1
  have hlog_n : Nat.log 2 n = K := Nat.log_eq_of_pow_le_of_lt_pow hn_lo hn_hi
  let t_n := Nat.floor (β * (Nat.log 2 n : ℝ))
  have ht_ge_a : a ≤ t_n := by
    dsimp [t_n]; rw [hlog_n]; refine Nat.le_floor ?_
    have ha_R : (a : ℝ) ≤ (a_cut : ℝ) := by exact_mod_cast ha_le_cut
    linarith [ha_cut_beta, hβ0]
  let t_u := t_n - a
  have hiter_n : Nat.iterate collatzShortcut t_n n = Nat.iterate collatzShortcut t_u u := by
    rw [show t_n = t_u + a by omega, Function.iterate_add_apply]
    nth_rw 1 [← hn_eq]; rw [iterate_collatzShortcut_pow2_mul]
  have hu_pos : 1 ≤ u := le_trans (Nat.one_le_pow _ _ (by decide)) hu_lo
  have hiter_Su : Nat.iterate collatzShortcut S_u u = Nat.iterate syrOddStep s u := by
    rw [← hSu_eq]; exact iterate_collatzShortcut_halvingTuple_sum s u hu_pos hu_odd
  let diff_u := if t_u ≤ S_u then S_u - t_u else t_u - S_u
  have hdist := erg_iterate_diff_ge t_u S_u u hu_pos
  rw [hiter_Su, ← hiter_n] at hdist
  have haff := syracuse_word_affine_identity s u hu_pos; rw [hSu_eq] at haff
  have hpow_z : 3 ^ s * 2 ^ (K - a) ≤ 2 ^ (S_u + diff_u) * Nat.iterate collatzShortcut t_n n :=
    calc 3 ^ s * 2 ^ (K - a) ≤ 3 ^ s * u := Nat.mul_le_mul_left _ hu_lo
      _ ≤ 3 ^ s * u + syracuseTupleC (syrHalvingTuple s u) := Nat.le_add_right _ _
      _ = 2 ^ S_u * Nat.iterate syrOddStep s u := haff.symm
      _ ≤ 2 ^ S_u * (2 ^ diff_u * Nat.iterate collatzShortcut t_n n) := Nat.mul_le_mul_left _ hdist
      _ = 2 ^ (S_u + diff_u) * Nat.iterate collatzShortcut t_n n := by rw [pow_add, mul_assoc]
  have htu_bounds : β * (K : ℝ) - 1 - (a : ℝ) ≤ (t_u : ℝ) ∧ (t_u : ℝ) ≤ β * (K : ℝ) - (a : ℝ) := by
    have ht_eq : (t_u : ℝ) = (t_n : ℝ) - (a : ℝ) := Nat.cast_sub ht_ge_a
    have h1 : (t_n : ℝ) ≤ β * (K : ℝ) := by dsimp [t_n]; rw [hlog_n]; exact Nat.floor_le (by positivity)
    have h2 : β * (K : ℝ) - 1 ≤ (t_n : ℝ) := by dsimp [t_n]; rw [hlog_n]; have := Nat.lt_floor_add_one (β * (K : ℝ)); linarith
    exact ⟨by linarith, by linarith⟩
  have hlt_raw : Real.log ((Nat.iterate collatzShortcut t_n n : ℕ) : ℝ) / Real.log 2 <
      (1 - β * (1 - Real.log 3 / (2 * Real.log 2)) - ε) * (K : ℝ) := by
    have ht_eqK : t_n = Nat.floor (β * (K : ℝ)) := by dsimp [t_n]; rw [hlog_n]
    rw [hlog_n, ← ht_eqK] at hn_low; exact hn_low
  exact erg_lower_log_drift_contradiction β ε hβ0 hβ1 hε M K a_cut a s (Nat.iterate collatzShortcut t_n n) S_u t_u diff_u
    hM_pos_R hM_eps ha_le_cut ha_le herr_eps hs_hi_R hs_lo_R hSu_Icc htu_bounds rfl
    (erg_collatzShortcut_pos _ n hn_pos) hpow_z hlt_raw

private lemma erg_lower_fiber_card_bound (β ε : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    (M C_b D_step K a_cut a m s : ℕ)
    (hM16 : 16 ≤ M) (hM_eps : 8 / ε ≤ (M : ℝ)) (hM_beta : 2 / (1 - β) ≤ (M : ℝ))
    (hCb_ge : 4 / β ≤ (C_b : ℝ)) (hD_eq : D_step = 64 * M ^ 2 * C_b)
    (hK64 : 64 ≤ K) (hK_16D : 16 * D_step ≤ K)
    (ha_le_cut : a ≤ a_cut) (ha_cut_beta : (a_cut : ℝ) + 4 ≤ (β / 2) * (K : ℝ))
    (ha_le : a ≤ K) (hm_eq : m = K - a) (hm_ge_K2 : K / 2 ≤ m)
    (hm_32 : 32 / (1 - β) ≤ (m : ℝ)) (herr_eps : 4 * (a_cut : ℝ) + 12 ≤ (ε / 2) * (K : ℝ))
    (hs_eq : s = Nat.floor ((β / 2) * (m : ℝ))) :
    (((dyadicShell (ergLowerDriftSet β ε) K).filter (fun n => v2 n = a)).card : ℝ) ≤
      (2 : ℝ) ^ (K - a) * (108 * ((D_step : ℝ) ^ 3) / ((K + 1 : ℕ) : ℝ)) := by
  subst hm_eq
  have h1mb_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have hM_pos_R : (0 : ℝ) < (M : ℝ) := by positivity
  have hCb1 : 1 ≤ C_b := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hCb_ge)
  have hM2_1 : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M (by omega)
  have hD_pos : 1 ≤ D_step := by rw [hD_eq]; nlinarith
  have hm1 : 1 ≤ K - a := by omega
  have hs_hi_R : 2 * (s : ℝ) ≤ β * ((K - a : ℕ) : ℝ) := by
    rw [hs_eq]; have := Nat.floor_le (by positivity : 0 ≤ (β / 2) * ((K - a : ℕ) : ℝ)); linarith
  have hs_lo_R : β * ((K - a : ℕ) : ℝ) - 2 < 2 * (s : ℝ) := by
    rw [hs_eq]; have := Nat.lt_floor_add_one ((β / 2) * ((K - a : ℕ) : ℝ)); linarith
  have hbm_le_m : β * ((K - a : ℕ) : ℝ) ≤ ((K - a : ℕ) : ℝ) :=
    mul_le_of_le_one_left (Nat.cast_nonneg _) hβ1.le
  have hhor : 2 * s + (s / M + 1) ≤ (K - a) - 1 := by
    have hsM_R : ((s / M : ℕ) : ℝ) ≤ ((1 - β) / 4) * ((K - a : ℕ) : ℝ) := by
      have h1 : ((s / M : ℕ) : ℝ) ≤ (s : ℝ) / (M : ℝ) := by rw [le_div_iff₀ hM_pos_R]; exact_mod_cast Nat.div_mul_le_self s M
      have h2 : (s : ℝ) / (M : ℝ) ≤ ((K - a : ℕ) : ℝ) / (2 * (M : ℝ)) := by
        have hdiv := div_le_div_of_nonneg_right (by linarith [hs_hi_R, hbm_le_m] : (s : ℝ) ≤ ((K - a : ℕ) : ℝ) / 2) hM_pos_R.le
        linarith [show (((K - a : ℕ) : ℝ) / 2) / (M : ℝ) = ((K - a : ℕ) : ℝ) / (2 * (M : ℝ)) by ring]
      have h3 : ((K - a : ℕ) : ℝ) / (2 * (M : ℝ)) ≤ ((1 - β) / 4) * ((K - a : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hMb : 4 ≤ (1 - β) * (2 * (M : ℝ)) := by have := (div_le_iff₀ h1mb_pos).mp hM_beta; linarith
        nlinarith [show (0 : ℝ) ≤ ((K - a : ℕ) : ℝ) by positivity]
      exact h1.trans (h2.trans h3)
    have h4m : 4 ≤ ((3 - 3 * β) / 4) * ((K - a : ℕ) : ℝ) := by have := (div_le_iff₀ h1mb_pos).mp hm_32; linarith
    exact Nat.cast_le.mp (show ((2 * s + (s / M + 1) : ℕ) : ℝ) ≤ (((K - a) - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub hm1]; push_cast; linarith)
  let E_ch := (oddDyadicShell ((K - a) + 1)).filter (fun x => ¬ ∃ S_v ∈ Finset.Icc (2 * s - (s / M + 1))
    (2 * s + (s / M + 1)), syrHalvingTuple s x ∈ goodDriftSlice s S_v (s / M + 1))
  have hmaps := erg_lower_v2_div_mem_chernoff β ε hβ0 hβ1 hε M K a_cut a s hM_pos_R hM_eps
    ha_le_cut ha_cut_beta ha_le herr_eps hs_hi_R hs_lo_R
  have hcard_le : (((dyadicShell (ergLowerDriftSet β ε) K).filter (fun n => v2 n = a)).card : ℝ) ≤ (E_ch.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps
      (erg_v2_fiber_inj (ergLowerDriftSet β ε) K a fun n hn => hn.1))
  have hcher := oddDyadicShell_syrHalvingTuple_symmetric_chernoff_tail (K - a) s M hm1 (by omega) hhor
  have hcher' : (E_ch.card : ℝ) ≤ ((oddDyadicShell ((K - a) + 1)).card : ℝ) * (((s + 2 : ℕ) : ℝ) / (2 : ℝ) ^ ((s / M + 1) / (8 * M))) := by convert hcher
  have hS_le : ((oddDyadicShell ((K - a) + 1)).card : ℝ) ≤ (2 : ℝ) ^ (K - a) := by
    rw [oddDyadicShell_card_local (by omega)]; exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.sub_le (K - a) 1)
  have he_ge : K / D_step ≤ (s / M + 1) / (8 * M) := by
    have hs_ge_m : (K - a) / C_b ≤ s := by
      rw [hs_eq]; refine Nat.le_floor ?_
      have h1 : (((K - a) / C_b : ℕ) : ℝ) * (C_b : ℝ) ≤ ((K - a : ℕ) : ℝ) := by exact_mod_cast Nat.div_mul_le_self (K - a) C_b
      have h2 : (4 / β) * (((K - a) / C_b : ℕ) : ℝ) ≤ ((K - a : ℕ) : ℝ) := le_trans (mul_le_mul_of_nonneg_right hCb_ge (by positivity)) (by linarith)
      have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ β / 4)
      have hlhs : (β / 4) * ((4 / β) * (((K - a) / C_b : ℕ) : ℝ)) = (((K - a) / C_b : ℕ) : ℝ) := by field_simp
      linarith [show 0 ≤ ((K - a : ℕ) : ℝ) by positivity]
    have hKD_le : (K / D_step) * (8 * M ^ 2) ≤ s := by
      have h1 : (K / D_step) * (64 * M ^ 2 * C_b) ≤ K := by rw [← hD_eq]; exact Nat.div_mul_le_self K D_step
      have h2 : (K / D_step) * (8 * M ^ 2 * C_b) ≤ K / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (le_trans (by
        rw [mul_assoc (K / D_step)]; exact Nat.mul_le_mul_left _ (by nlinarith [show 0 ≤ M ^ 2 * C_b by positivity])) h1)
      exact le_trans ((Nat.le_div_iff_mul_le hCb1).mpr (le_trans (by linarith [h2]) hm_ge_K2)) hs_ge_m
    have h4 : K / D_step ≤ (s / M) / (8 * M) := by
      rw [Nat.div_div_eq_div_mul]; exact (Nat.le_div_iff_mul_le (by positivity : 0 < M * (8 * M))).mpr (by linarith [hKD_le])
    exact le_trans h4 (Nat.div_le_div_right (Nat.le_succ _))
  let e := (s / M + 1) / (8 * M)
  have hmK_R : ((K - a : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Nat.sub_le K a)
  have h2e_cube : (K : ℝ) ^ 3 ≤ 216 * ((D_step : ℝ) ^ 3) * (2 : ℝ) ^ e := by
    have hKD1 : K ≤ 2 * (K / D_step) * D_step := by
      have hdm := Nat.div_add_mod K D_step; have hmod := Nat.mod_lt K hD_pos
      have hq16 : 16 ≤ K / D_step := (Nat.le_div_iff_mul_le hD_pos).mpr (by linarith); nlinarith
    have hKe : K ≤ 2 * D_step * e := le_trans hKD1 (by rw [mul_assoc, mul_comm (K / D_step) D_step, ← mul_assoc]; exact Nat.mul_le_mul_left _ he_ge)
    exact_mod_cast (calc K ^ 3 ≤ (2 * D_step * e) ^ 3 := Nat.pow_le_pow_left hKe 3
      _ = 8 * D_step ^ 3 * e ^ 3 := by ring
      _ ≤ 8 * D_step ^ 3 * (27 * 2 ^ e) := Nat.mul_le_mul_left _ (erg_cube_le_twentyseven_two_pow e)
      _ = 216 * D_step ^ 3 * 2 ^ e := by ring)
  have hfrac : ((s + 2 : ℕ) : ℝ) / (2 : ℝ) ^ e ≤ 108 * ((D_step : ℝ) ^ 3) / ((K + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hs2_le : (s : ℝ) + 2 ≤ (K : ℝ) / 2 + 2 := by
      have hbm : β * ((K - a : ℕ) : ℝ) ≤ (K : ℝ) := le_trans hbm_le_m hmK_R
      linarith [hs_hi_R]
    have hK_K1 : ((s + 2 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (K : ℝ) ^ 3 := by
      have hK_R : (64 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK64
      have hK2_ge : 64 * (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith only [hK_R]
      have hK3_ge : 64 * (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 3 := by nlinarith only [hK_R, hK2_ge]
      have h1 : ((s + 2 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ≤ ((K : ℝ) / 2 + 2) * ((K : ℝ) + 1) := by
        push_cast; exact mul_le_mul hs2_le le_rfl (by positivity) (by positivity)
      exact h1.trans (by linarith [hK_R, hK2_ge, hK3_ge, show ((K : ℝ) / 2 + 2) * ((K : ℝ) + 1) = (1 / 2 : ℝ) * (K : ℝ) ^ 2 + (5 / 2 : ℝ) * (K : ℝ) + 2 by ring])
    calc ((s + 2 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (K : ℝ) ^ 3 := hK_K1
      _ ≤ (1 / 2 : ℝ) * (216 * ((D_step : ℝ) ^ 3) * (2 : ℝ) ^ e) := by linarith [h2e_cube]
      _ = (108 * ((D_step : ℝ) ^ 3)) * (2 : ℝ) ^ e := by ring
  exact (hcard_le.trans hcher').trans (mul_le_mul hS_le hfrac (by positivity) (by positivity))

/-- **Principal Declaration 3 (`pre_exhaustion_ergodic_drift_lower_concentration`):**
Matching lower-drift sharpness theorem in the pre-exhaustion regime `β ∈ (0, 1)`: for every `ε > 0`,
almost all `n : ℕ` (`HasDyadicShellDecay`, `HasNaturalDensityZero`, and `HasNatDensityOne`) satisfy
at deterministic step `t = ⌊β * Nat.log 2 n⌋₊`:
`Real.log ((collatzShortcut^[t] n : ℕ) : ℝ) / Real.log 2 ≥ (1 - β * (1 - Real.log 3 / (2 * Real.log 2)) - ε) * Nat.log 2 n`. -/
theorem pre_exhaustion_ergodic_drift_lower_concentration
    (β ε : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε) :
    let slope : ℝ := 1 - β * (1 - Real.log 3 / (2 * Real.log 2))
    let t_step : ℕ → ℕ := fun n => Nat.floor (β * (Nat.log 2 n : ℝ))
    let E_low : Set ℕ := {n : ℕ | 1 ≤ n ∧
      Real.log ((Nat.iterate collatzShortcut (t_step n) n : ℕ) : ℝ) / Real.log 2 <
        (slope - ε) * (Nat.log 2 n : ℝ)}
    HasDyadicShellDecay E_low ∧
    HasNaturalDensityZero E_low ∧
    HasNatDensityOne (fun n => ¬ (1 ≤ n ∧
      Real.log ((Nat.iterate collatzShortcut (t_step n) n : ℕ) : ℝ) / Real.log 2 <
        (slope - ε) * (Nat.log 2 n : ℝ))) := by
  intro slope t_step E_low
  have hE_eq : E_low = ergLowerDriftSet β ε := rfl
  rw [hE_eq]
  have h1mb_pos : 0 < 1 - β := sub_pos.mpr hβ1
  let M : ℕ := max 16 (max (Nat.ceil (8 / ε) + 2) (Nat.ceil (2 / (1 - β)) + 2))
  have hM16 : 16 ≤ M := le_max_left _ _
  have hM_eps : 8 / ε ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (Nat.le_add_right _ 2) (le_trans (le_max_left _ _) (le_max_right _ _))))
  have hM_beta : 2 / (1 - β) ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (Nat.le_add_right _ 2) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hM_pos_R : (0 : ℝ) < (M : ℝ) := by positivity
  let C_b : ℕ := Nat.ceil (4 / β) + 1
  let D_step : ℕ := 64 * M ^ 2 * C_b
  let K₀ : ℕ := max (max (16 * D_step) (Nat.ceil (64 / (1 - β)) + 32))
    (max (Nat.ceil ((128 / ε) ^ 2) + 64) (Nat.ceil ((64 / β) ^ 2) + 64))
  let g : ℕ → ℝ := fun K => (216 * ((D_step : ℝ) ^ 3) + 2) / ((K + 1 : ℕ) : ℝ)
  have hg_lim : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have h2 := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_add_atTop_nat 1))).const_mul (216 * ((D_step : ℝ) ^ 3) + 2)
    rw [mul_zero] at h2; exact h2.congr fun K => by dsimp [g]; ring
  have hshell : ∀ K : ℕ, K₀ ≤ K → dyadicShellDensity (ergLowerDriftSet β ε) K ≤ g K := by
    intro K hK
    have hK_16D : 16 * D_step ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
    have hK_1mb : Nat.ceil (64 / (1 - β)) + 32 ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
    have hK_eps : Nat.ceil ((128 / ε) ^ 2) + 64 ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK
    have hK_beta : Nat.ceil ((64 / β) ^ 2) + 64 ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hK
    have hK64 : 64 ≤ K := by omega
    let a_cut : ℕ := Nat.log 2 K + 2
    have hsqrt_beta : 64 / β ≤ Real.sqrt (K : ℝ) :=
      Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega : Nat.ceil ((64 / β) ^ 2) ≤ K)))
    have hsqrt_eps : 128 / ε ≤ Real.sqrt (K : ℝ) :=
      Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega : Nat.ceil ((128 / ε) ^ 2) ≤ K)))
    have hsqrt_le_K : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg K)
    have ha_cut_R : (a_cut : ℝ) ≤ 2 * Real.sqrt (K : ℝ) + 2 := by
      dsimp [a_cut]; push_cast; linarith [erg_log2_le_two_sqrt K]
    have ha_cut_betaK : (a_cut : ℝ) + 4 ≤ (β / 2) * (K : ℝ) := by
      have hsq_ge8 : (8 : ℝ) ≤ Real.sqrt (K : ℝ) := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hK64)
      have h1 : 64 ≤ β * Real.sqrt (K : ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hβ0).mp hsqrt_beta
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Real.sqrt (K : ℝ))
      rw [mul_assoc, hsqrt_le_K] at h2; nlinarith
    have ha_cut_le_K2 : a_cut ≤ K / 2 := by
      have h2a : ((2 * a_cut + 2 : ℕ) : ℝ) ≤ (K : ℝ) := by
        have hbetaK : (β / 2) * (K : ℝ) ≤ (K : ℝ) / 2 := by nlinarith [hβ1, (Nat.cast_nonneg K : 0 ≤ (K : ℝ))]
        push_cast; linarith [ha_cut_betaK, hbetaK]
      have h2a_nat : 2 * a_cut + 2 ≤ K := Nat.cast_le.mp h2a
      omega
    have herr_eps : 4 * (a_cut : ℝ) + 12 ≤ (ε / 2) * (K : ℝ) := by
      have h1 : 128 ≤ ε * Real.sqrt (K : ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hε).mp hsqrt_eps
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Real.sqrt (K : ℝ))
      rw [mul_assoc, hsqrt_le_K] at h2
      have hsq_ge8 : (8 : ℝ) ≤ Real.sqrt (K : ℝ) := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hK64)
      nlinarith [ha_cut_R]
    let fiber : ℕ → Finset ℕ := fun a => (dyadicShell (ergLowerDriftSet β ε) K).filter (fun n => v2 n = a)
    have hlow_bd : ∀ a ∈ Finset.range (a_cut + 1),
        ((fiber a).card : ℝ) ≤ (2 : ℝ) ^ (K - a) * (108 * ((D_step : ℝ) ^ 3) / ((K + 1 : ℕ) : ℝ)) := by
      intro a ha; rw [Finset.mem_range] at ha
      have ha_le_cut : a ≤ a_cut := Nat.lt_succ_iff.mp ha
      have ha_le : a ≤ K := le_trans ha_le_cut (le_trans ha_cut_le_K2 (Nat.div_le_self K 2))
      have hm_32 : 32 / (1 - β) ≤ ((K - a : ℕ) : ℝ) := by
        have hK64_b : 64 / (1 - β) + 32 ≤ (K : ℝ) := by
          have h1 : (Nat.ceil (64 / (1 - β)) : ℝ) + 32 ≤ (K : ℝ) := by exact_mod_cast hK_1mb
          linarith [Nat.le_ceil (64 / (1 - β))]
        have hmK2_R : ((K : ℝ) - 1) / 2 ≤ ((K - a : ℕ) : ℝ) := by
          have hR : ((K - 1 : ℕ) : ℝ) ≤ 2 * ((K - a : ℕ) : ℝ) := by exact_mod_cast (by omega : K - 1 ≤ 2 * (K - a))
          rw [Nat.cast_sub (by omega), Nat.cast_one] at hR; linarith
        have hdiv2 : 32 / (1 - β) = (64 / (1 - β)) / 2 := by ring
        linarith
      exact erg_lower_fiber_card_bound β ε hβ0 hβ1 hε M C_b D_step K a_cut a (K - a)
        (Nat.floor ((β / 2) * (((K - a : ℕ) : ℝ))))
        hM16 hM_eps hM_beta (by dsimp [C_b]; push_cast; linarith [Nat.le_ceil (4 / β)]) rfl
        hK64 hK_16D ha_le_cut ha_cut_betaK ha_le rfl (by omega) hm_32 herr_eps rfl
    have hpow_cut : K + 1 ≤ 2 ^ a_cut := by
      dsimp [a_cut]; have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) K
      calc K + 1 ≤ 2 ^ (Nat.log 2 K + 1) := hlt
        _ ≤ 2 * 2 ^ (Nat.log 2 K + 1) := Nat.le_mul_of_pos_left _ (by decide)
        _ = 2 ^ (Nat.log 2 K + 2) := (pow_succ' 2 _).symm
    have hR_c : ((dyadicShell (ergLowerDriftSet β ε) K).card : ℝ) ≤
        (∑ a ∈ Finset.range (a_cut + 1), ((fiber a).card : ℝ)) + (∑ a ∈ Finset.Ico (a_cut + 1) (K + 1), ((fiber a).card : ℝ)) := by
      have hdisj : Disjoint (Finset.range (a_cut + 1)) (Finset.Ico (a_cut + 1) (K + 1)) :=
        Finset.disjoint_left.mpr fun a ha1 ha2 => by rw [Finset.mem_range] at ha1; rw [Finset.mem_Ico] at ha2; omega
      have hsplit : Finset.range (K + 1) = Finset.range (a_cut + 1) ∪ Finset.Ico (a_cut + 1) (K + 1) := by
        ext a; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      exact_mod_cast (by rw [erg_dyadicShell_v2_partition _ K, hsplit]; exact Finset.card_biUnion_le.trans (Finset.sum_union hdisj).le : (dyadicShell (ergLowerDriftSet β ε) K).card ≤ _)
    have hlow_sum : ∑ a ∈ Finset.range (a_cut + 1), ((fiber a).card : ℝ) ≤
        (2 * (2 : ℝ) ^ K) * (108 * ((D_step : ℝ) ^ 3) / ((K + 1 : ℕ) : ℝ)) :=
      (Finset.sum_le_sum hlow_bd).trans (by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (erg_sum_two_pow_sub K (a_cut + 1) (by omega)) (by positivity))
    have hhigh_sum := erg_high_v2_shell_sum (ergLowerDriftSet β ε) K a_cut (fun n hn => hn.1) hpow_cut
    unfold dyadicShellDensity; rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)]
    dsimp [g, fiber] at hR_c hlow_sum ⊢
    have hring_eq : (2 * (2 : ℝ) ^ K) * (108 * ((D_step : ℝ) ^ 3) / ((K + 1 : ℕ) : ℝ)) +
        2 * (2 : ℝ) ^ K / ((K + 1 : ℕ) : ℝ) =
        ((216 * ((D_step : ℝ) ^ 3) + 2) / ((K + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ K := by ring
    linarith [hR_c, hlow_sum, hhigh_sum, hring_eq]
  exact erg_shell_decay_and_density_one_of_bound (ergLowerDriftSet β ε) _
    (by ext n; simp [ergLowerDriftSet, t_step, slope]) K₀ g (fun K => by dsimp [g]; positivity) hg_lim hshell

end PostTaoBridge.ExactErgodicStoppingTimeLaw

/- APAF Bioinformatics | ExactErgodicStoppingTimeLaw.lean | Approved | 2026-12-07 -/
