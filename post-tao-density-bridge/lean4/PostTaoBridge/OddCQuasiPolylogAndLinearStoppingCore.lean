/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.QuasiPolylogCheckpointRelay
import PostTaoBridge.LinearStoppingTimeQuasiPolylog
import PostTaoBridge.QuantitativeErgodicNaturalDensityRateCore
import PostTaoBridge.OddCFixedFloorCheckpointCore

/-!
# Odd-`c` Quasi-Polylogarithmic Density `1`, Linear Stopping Time, & Finite-`N` Rates (`#237`)

Extends `QuasiPolylogCheckpointRelay`, `LinearStoppingTimeQuasiPolylog`, and
`QuantitativeErgodicNaturalDensityRateCore` unconditionally to every odd `c ≥ 1` with `3 ∤ c`:
1. Reusable **`odd_c_quasi_polylog_shell_decay_and_nat_density_one`** and
   **`even_to_odd_param_stop_lift_odd_c`** (also shared with `#238`).
2. **`unconditional_odd_c_quasi_polylog_nat_density_one`:** quasi-polylog natural density `1` and
   explicit finite-`N` rate for `f(n) = exp (2 ^ 30 * (log (log n)) ^ 2)`.
3. **`odd_fixed_floor_linear_stopping_time_hierarchy_odd_c`** &
   **`unconditional_odd_c_linear_stopping_time_quasi_polylog_density_one`:** linear stopping time
   `t ≤ 10 * Nat.log 2 n + 10` below `f(n)` in natural density `1` with explicit finite-`N` rate.
4. **Principal Declaration `#237`:** `odd_c_quasi_polylog_linear_stopping_and_finite_N_rate_core`
   with explicit `3x + 5` periodic cycle witnesses (`1` and `19`) and
   `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCQuasiPolylogAndLinearStoppingCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.FixedFloorCheckpointHierarchy
open PostTaoBridge.QuasiPolylogCheckpointRelay
open PostTaoBridge.LinearStoppingTimeQuasiPolylog
open PostTaoBridge.QuantitativeErgodicNaturalDensityRateCore
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCMultiLegCoalescenceCore
open PostTaoBridge.OddCWindowedSuffixCheckpointCore
open PostTaoBridge.OddCFixedFloorCheckpointCore

/-! ## 1. Reusable Finite-`N` Rate & Parameterised `v₂`-Coset Lift Helpers -/

private lemma nat_log2_div2_add_one_loc {L : ℕ} (hL : 2 ≤ L) :
    Nat.log 2 (L / 2) + 1 = Nat.log 2 L := by
  have hL_ne : L ≠ 0 := by omega
  have h1 : 2 ^ Nat.log 2 L ≤ L := Nat.pow_log_le_self 2 hL_ne
  have h2 : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) L
  have hlog_pos : 1 ≤ Nat.log 2 L :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) hL_ne).mpr (by omega)
  have hpow_lo : 2 ^ (Nat.log 2 L - 1) ≤ L / 2 := by
    have : 2 * 2 ^ (Nat.log 2 L - 1) = 2 ^ Nat.log 2 L := by
      conv_rhs => rw [show Nat.log 2 L = (Nat.log 2 L - 1) + 1 by omega, pow_succ']
    omega
  have hpow_hi : L / 2 < 2 ^ Nat.log 2 L := by
    have : 2 ^ (Nat.log 2 L + 1) = 2 * 2 ^ Nat.log 2 L := by rw [pow_succ']
    omega
  have heq : Nat.log 2 (L / 2) = Nat.log 2 L - 1 :=
    Nat.log_eq_of_pow_le_of_lt_pow hpow_lo (by rwa [Nat.sub_add_cancel hlog_pos])
  omega

private lemma sq_le_two_pow_pred_ge7 (v : ℕ) (hv : 7 ≤ v) : v ^ 2 ≤ 2 ^ (v - 1) := by
  induction v with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 7
    · have hk6 : k = 6 := by omega
      subst hk6; decide
    · have hih := ih (by omega)
      have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
        _ ≤ 2 * 2 ^ (k - 1) := Nat.mul_le_mul_left 2 hih
        _ = 2 ^ (k + 1 - 1) := by simpa only [Nat.add_sub_cancel] using hpow.symm

private lemma sq_log2_le_half_ceil_loc {L : ℕ} (hL : 128 ≤ L) :
    (Nat.log 2 L) ^ 2 ≤ L - L / 2 := by
  set v : ℕ := Nat.log 2 L
  have hv7 : 7 ≤ v := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr (by omega)
  have h1 : v ^ 2 ≤ 2 ^ (v - 1) := sq_le_two_pow_pred_ge7 v hv7
  have h2 : 2 ^ v ≤ L := Nat.pow_log_le_self 2 (by omega)
  have h3 : 2 * 2 ^ (v - 1) = 2 ^ v := by
    conv_rhs => rw [show v = (v - 1) + 1 by omega, pow_succ']
  omega

/-- Reusable helper converting a `K ≥ K₀` quasi-polylog dyadic-shell decay bound into
`HasDyadicShellDecay`, `HasNaturalDensityZero`, `HasNatDensityOne`, and the explicit finite-`N`
natural-density bound `≤ 3 * 2 ^ (-((Nat.log 2 (Nat.log 2 N)) ^ 2))`. -/
theorem odd_c_quasi_polylog_shell_decay_and_nat_density_one (E : Set ℕ) (P : ℕ → Prop)
    (hEP : {n : ℕ | ¬ P n} = E) (K₀ : ℕ) (hK0 : 4 ≤ K₀)
    (hshell : ∀ K : ℕ, K₀ ≤ K →
      dyadicShellDensity E K ≤ (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ))) :
    (HasDyadicShellDecay E ∧ HasNaturalDensityZero E ∧ HasNatDensityOne P) ∧
    (∀ N : ℕ, max (2 ^ 128) (2 ^ (2 * K₀)) ≤ N →
      natDensity E N ≤ 3 * (2 : ℝ) ^ (-(((Nat.log 2 (Nat.log 2 N)) ^ 2 : ℕ) : ℝ))) := by
  have hdecay : HasDyadicShellDecay E := by
    rw [HasDyadicShellDecay, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)) ε hε
    refine ⟨max K₀ (2 ^ M₀), fun K hK => ?_⟩
    have hK_ge : K₀ ≤ K := le_trans (le_max_left _ _) hK
    have hK_M0 : 2 ^ M₀ ≤ K := le_trans (le_max_right _ _) hK
    have hv_ge : M₀ ≤ (Nat.log 2 K + 1) ^ 2 := by
      have hlog : M₀ ≤ Nat.log 2 K :=
        (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hK_M0
      have h1 : 1 ≤ Nat.log 2 K + 1 := by omega
      calc M₀ ≤ Nat.log 2 K + 1 := by omega
        _ ≤ (Nat.log 2 K + 1) ^ 2 := by nlinarith
    have hm0 := hM₀ ((Nat.log 2 K + 1) ^ 2) hv_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm0
    have hb := hshell K hK_ge
    have hrew : (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ)) =
        (1 / 2 : ℝ) ^ ((Nat.log 2 K + 1) ^ 2) := by
      rw [← Real.rpow_natCast (1 / 2 : ℝ), one_div, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num)]
    rw [hrew] at hb
    have hnn : 0 ≤ dyadicShellDensity E K := by unfold dyadicShellDensity; positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact hb.trans_lt hm0
  have hnat0 : HasNaturalDensityZero E := dyadic_shell_decay_implies_natural_density_zero E hdecay
  have hnat1 : HasNatDensityOne P := by unfold HasNatDensityOne; rwa [hEP]
  refine ⟨⟨hdecay, hnat0, hnat1⟩, fun N hN => ?_⟩
  let g : ℕ → ℝ := fun K => (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ))
  have hg_nn : ∀ K, 0 ≤ g K := fun _ => by dsimp [g]; positivity
  have hg_anti : ∀ K₁ K₂, K₀ ≤ K₁ → K₁ ≤ K₂ → g K₂ ≤ g K₁ := by
    intro K₁ K₂ _ hle
    dsimp [g]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hlog : Nat.log 2 K₁ ≤ Nat.log 2 K₂ := Nat.log_mono_right hle
    have hsq : (Nat.log 2 K₁ + 1) ^ 2 ≤ (Nat.log 2 K₂ + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    exact_mod_cast (show -(((Nat.log 2 K₂ + 1) ^ 2 : ℕ) : ℤ) ≤ -(((Nat.log 2 K₁ + 1) ^ 2 : ℕ) : ℤ) by omega)
  have hN128 : 2 ^ 128 ≤ N := le_trans (le_max_left _ _) hN
  have hNK0 : 2 ^ (2 * K₀) ≤ N := le_trans (le_max_right _ _) hN
  have hL128 : 128 ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hN128
  have hbd := quantitative_dyadic_shell_to_finite_natDensity_bound E K₀ g hg_nn hg_anti hshell N hNK0
  dsimp only [g] at hbd
  rw [nat_log2_div2_add_one_loc (by omega : 2 ≤ Nat.log 2 N)] at hbd
  have hsq_le : (Nat.log 2 (Nat.log 2 N)) ^ 2 ≤ Nat.log 2 N - Nat.log 2 N / 2 :=
    sq_log2_le_half_ceil_loc hL128
  have htail_le : (1 / 2 : ℝ) ^ (Nat.log 2 N - Nat.log 2 N / 2) ≤
      (2 : ℝ) ^ (-(((Nat.log 2 (Nat.log 2 N)) ^ 2 : ℕ) : ℝ)) := by
    have hrew : (1 / 2 : ℝ) ^ (Nat.log 2 N - Nat.log 2 N / 2) =
        (2 : ℝ) ^ (-((Nat.log 2 N - Nat.log 2 N / 2 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast (1 / 2 : ℝ), one_div, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num)]
    rw [hrew]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    exact_mod_cast (show -((Nat.log 2 N - Nat.log 2 N / 2 : ℕ) : ℤ) ≤
      -(((Nat.log 2 (Nat.log 2 N)) ^ 2 : ℕ) : ℤ) by omega)
  linarith

/-- Reusable parameterised `v₂`-coset lift for odd-`c` stopping-time exceptional sets. -/
theorem even_to_odd_param_stop_lift_odd_c (c m₀ K : ℕ) (τ_odd τ_full : ℕ → ℕ)
    (hτ : ∀ a t_u : ℕ, a ≤ K → t_u ≤ τ_odd (K - a) → t_u + a ≤ τ_full K)
    (f : ℕ → ℝ) (E : Set ℕ) (C ρ : ℝ) (hC_nn : 0 ≤ C) (hρ_nn : 0 ≤ ρ)
    (hE_spec : ∀ n ∈ E, 1 ≤ n ∧ ∀ t ≤ τ_full (Nat.log 2 n),
      f n < ((Nat.iterate (collatzShortcutC c) t n : ℕ) : ℝ))
    (hfloor : ∀ n : ℕ, 2 ^ K ≤ n → ((2 ^ m₀ : ℕ) : ℝ) ≤ f n)
    (hodd_bd : ∀ m : ℕ, m ≤ K →
      (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
          ∀ t ≤ τ_odd m, 2 ^ m₀ < Nat.iterate (collatzShortcutC c) t u)).card : ℝ) ≤
        C * (2 : ℝ) ^ m * ρ) :
    dyadicShellDensity E K ≤ 4 * C * ρ := by
  let fiber : ℕ → Finset ℕ := fun a => (dyadicShell E K).filter (fun n => v2 n = a)
  have hpart : dyadicShell E K = (Finset.range (K + 1)).biUnion fiber := by
    ext n; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, fiber]
    refine ⟨fun hn => ?_, fun ⟨_, _, hn, _⟩ => hn⟩
    have hn_mem := hn; rw [dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn_mem
    have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by decide)) hn_mem.1.1
    have hpow_lt : 2 ^ v2 n < 2 ^ (K + 1) :=
      lt_of_le_of_lt (Nat.le_of_dvd hn_pos (two_pow_v2_dvd hn_pos)) hn_mem.1.2
    exact ⟨v2 n, (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt, hn, rfl⟩
  have hfiber_bd : ∀ a ∈ Finset.range (K + 1), ((fiber a).card : ℝ) ≤ C * (2 : ℝ) ^ (K - a) * ρ := by
    intro a ha; rw [Finset.mem_range] at ha
    have ha_le : a ≤ K := Nat.lt_succ_iff.mp ha
    have h2Ka : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' ha_le]
    have h2Ka1 : 2 ^ (K + 1) = 2 ^ a * 2 ^ (K - a + 1) := by rw [← pow_add]; congr 1; omega
    have hmaps : ∀ n ∈ fiber a, n / 2 ^ a ∈
        (oddDyadicShell (K - a + 1)).filter (fun u : ℕ =>
          ∀ t_u ≤ τ_odd (K - a), 2 ^ m₀ < Nat.iterate (collatzShortcutC c) t_u u) := by
      intro n hn
      rw [Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
      rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, hn_E⟩, hvn⟩
      obtain ⟨hn_pos, hn_exc⟩ := hE_spec n hn_E
      have hdvd_n : 2 ^ a ∣ n := by rw [← hvn]; exact two_pow_v2_dvd hn_pos
      have hu_odd : (n / 2 ^ a) % 2 = 1 := by rw [← hvn]; exact div_two_pow_v2_odd hn_pos
      have hn_eq : 2 ^ a * (n / 2 ^ a) = n := Nat.mul_div_cancel' hdvd_n
      have hlog_n : Nat.log 2 n = K := Nat.log_eq_of_pow_le_of_lt_pow hn_lo hn_hi
      have hfn_ge : ((2 ^ m₀ : ℕ) : ℝ) ≤ f n := hfloor n hn_lo
      have hu_exc_all : ∀ t_u ≤ τ_odd (K - a),
          2 ^ m₀ < Nat.iterate (collatzShortcutC c) t_u (n / 2 ^ a) := by
        intro t_u ht_u
        have hstep := hn_exc (t_u + a) (by rw [hlog_n]; exact hτ a t_u ha_le ht_u)
        have hiter : Nat.iterate (collatzShortcutC c) (t_u + a) n =
            Nat.iterate (collatzShortcutC c) t_u (n / 2 ^ a) := by
          rw [Function.iterate_add_apply]; nth_rw 1 [← hn_eq]; rw [iterate_collatzShortcutC_pow2_mul]
        rw [hiter] at hstep
        exact Nat.cast_lt.mp (lt_of_le_of_lt hfn_ge hstep)
      rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico]
      simp only [Nat.add_sub_cancel]
      exact ⟨⟨⟨Nat.le_of_mul_le_mul_left (by rw [← h2Ka, hn_eq]; exact hn_lo) (by positivity),
        Nat.lt_of_mul_lt_mul_left (by rw [hn_eq, ← h2Ka1]; exact hn_hi)⟩, hu_odd⟩, hu_exc_all⟩
    have hinj : Set.InjOn (fun n => n / 2 ^ a) (fiber a : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      dsimp only [fiber] at hn₁ hn₂
      rw [Finset.mem_coe, Finset.mem_filter, dyadicShell, Finset.mem_filter] at hn₁ hn₂
      have hd₁ : 2 ^ a ∣ n₁ := by rw [← hn₁.2]; exact two_pow_v2_dvd (hE_spec n₁ hn₁.1.2).1
      have hd₂ : 2 ^ a ∣ n₂ := by rw [← hn₂.2]; exact two_pow_v2_dvd (hE_spec n₂ hn₂.1.2).1
      change n₁ / 2 ^ a = n₂ / 2 ^ a at heq
      calc n₁ = 2 ^ a * (n₁ / 2 ^ a) := (Nat.mul_div_cancel' hd₁).symm
        _ = 2 ^ a * (n₂ / 2 ^ a) := by rw [heq]
        _ = n₂ := Nat.mul_div_cancel' hd₂
    have hcard_le : ((fiber a).card : ℝ) ≤
        (((oddDyadicShell (K - a + 1)).filter (fun u : ℕ =>
          ∀ t_u ≤ τ_odd (K - a), 2 ^ m₀ < Nat.iterate (collatzShortcutC c) t_u u)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps hinj
    exact hcard_le.trans (hodd_bd (K - a) (Nat.sub_le K a))
  have hsum_pow : ∑ a ∈ Finset.range (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ K := by
    have hnat : ∀ n : ℕ, ∑ a ∈ Finset.range (n + 1), 2 ^ (n - a) ≤ 2 * 2 ^ n := fun n => by
      induction n with
      | zero => decide
      | succ k ih =>
        rw [Finset.sum_range_succ']
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, pow_succ']; omega
    exact_mod_cast hnat K
  have htot_card : ((dyadicShell E K).card : ℝ) ≤ 2 * C * (2 : ℝ) ^ K * ρ := by
    have hR_card : ((dyadicShell E K).card : ℝ) ≤ ∑ a ∈ Finset.range (K + 1), ((fiber a).card : ℝ) := by
      exact_mod_cast (by rw [hpart]; exact Finset.card_biUnion_le : (dyadicShell E K).card ≤ _)
    calc ((dyadicShell E K).card : ℝ)
        ≤ ∑ a ∈ Finset.range (K + 1), C * (2 : ℝ) ^ (K - a) * ρ := hR_card.trans (Finset.sum_le_sum hfiber_bd)
      _ = (C * ρ) * ∑ a ∈ Finset.range (K + 1), (2 : ℝ) ^ (K - a) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (C * ρ) * (2 * (2 : ℝ) ^ K) := mul_le_mul_of_nonneg_left hsum_pow (mul_nonneg hC_nn hρ_nn)
      _ = 2 * C * (2 : ℝ) ^ K * ρ := by ring
  unfold dyadicShellDensity
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)]
  nlinarith [htot_card, show 0 ≤ C * (2 : ℝ) ^ K * ρ by positivity]

/-! ## 2. Unconditional Odd-`c` Quasi-Polylog Natural Density `1` & Finite-`N` Rate -/

/-- Unconditional odd-`c` (`3 ∤ c`) quasi-polylogarithmic natural density `1` and explicit
finite-`N` natural-density rate. -/
theorem unconditional_odd_c_quasi_polylog_nat_density_one {c : ℕ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    let f : ℕ → ℝ := fun n => Real.exp ((2 ^ 30 : ℝ) * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))
    let E := collatzExceptionalSetC c f
    let K₀ := oddCMinShell c
    (∀ K : ℕ, K₀ ≤ K →
      dyadicShellDensity E K ≤ (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ))) ∧
    HasDyadicShellDecay E ∧
    HasNaturalDensityZero E ∧
    HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMinC c n : ℝ))) ∧
    (∀ N : ℕ, max (2 ^ 128) (2 ^ (2 * K₀)) ≤ N →
      natDensity E N ≤ 3 * (2 : ℝ) ^ (-(((Nat.log 2 (Nat.log 2 N)) ^ 2 : ℕ) : ℝ))) := by
  intro f E K₀
  have hshell : ∀ K : ℕ, K₀ ≤ K →
      dyadicShellDensity E K ≤ (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ)) := by
    intro K hK
    have hK4 : 4 ≤ K := le_trans (oddCMinShell_ge_four c) hK
    let v := Nat.log 2 K; let r := 8 * (v + 1); let m₀ := 2 ^ 24 * (v + 1) ^ 2
    have hm₀_ge : 4096 ≤ m₀ := by
      have h1 : 1 ≤ (v + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      dsimp only [m₀]; omega
    have hc_m0 : 16 * c ≤ 2 ^ (m₀ / 32) := oddCMinShell_sixteen_mul_le c K hK
    have hsub : dyadicShell E K ⊆
        dyadicShell (collatzExceptionalSetC c (fun _ : ℕ => ((2 ^ m₀ : ℕ) : ℝ))) K := by
      intro n hn; rw [dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn ⊢
      rcases hn with ⟨⟨hn_lo, hn_hi⟩, hn1, hn_exc⟩
      exact ⟨⟨hn_lo, hn_hi⟩, hn1, lt_of_le_of_lt (two_pow_m0_le_quasi_polylog K n hK4 hn_lo) hn_exc⟩
    have hdens_le : dyadicShellDensity E K ≤
        dyadicShellDensity (collatzExceptionalSetC c (fun _ : ℕ => ((2 ^ m₀ : ℕ) : ℝ))) K := by
      unfold dyadicShellDensity
      exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
    have hodd_bd : ∀ m : ℕ, m ≤ K →
        (((oddDyadicShell (m + 1)).filter (fun u : ℕ => 2 ^ m₀ < collatzOrbitMinC c u)).card : ℝ) ≤
          ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1) *
            (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) :=
      fun m hmK => odd_fixed_floor_checkpoint_hierarchy_odd_c hc_odd hc3 r K m₀ m
        hm₀_ge hc_m0 hmK (diag_guard_holds K m hmK)
    have hlift := even_to_odd_fixed_floor_dyadic_lift_odd_c c m₀ K
      (((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1))
      ((2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ))) (by positivity) (by positivity) hodd_bd
    exact hdens_le.trans (hlift.trans (diag_exp_absorption K))
  obtain ⟨⟨hdec, hnat0, hnat1⟩, hfin⟩ := odd_c_quasi_polylog_shell_decay_and_nat_density_one E
    (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMinC c n : ℝ)))
    (by ext n; simp [E, collatzExceptionalSetC]) K₀ (oddCMinShell_ge_four c) hshell
  exact ⟨hshell, hdec, hnat0, hnat1, hfin⟩

/-! ## 3. Odd-`c` Linear Stopping-Time Hierarchy & Finite-`N` Rate -/

private lemma odd_stop_empty_below_odd_c (c m₀ k : ℕ) (hkm : k < m₀) :
    (oddDyadicShell (k + 1)).filter (fun u : ℕ =>
      ∀ t ≤ 10 * k, 2 ^ m₀ < Nat.iterate (collatzShortcutC c) t u) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu
  rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico,
    Nat.add_sub_cancel] at hu
  have h0 := hu.2 0 (Nat.zero_le _)
  rw [Function.iterate_zero_apply] at h0
  have hu_lt : u < 2 ^ m₀ := lt_of_lt_of_le hu.1.1.2 (Nat.pow_le_pow_right (by decide) (by omega))
  omega

private lemma slice_stop_fixed_floor_card_bound_odd_c {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (m₀ m s S_val k_tgt : ℕ) (P : ℝ) (hP_ge1 : 1 ≤ P) (hm : 4096 ≤ m)
    (hc_m : 16 * c ≤ 2 ^ (m / 32))
    (hs_lo : 10 * (m / 22) - 8 * (m / 512) ≤ s) (hs_hi : s ≤ 10 * (m / 22))
    (hS_lo : 2 * s - (s / 16 + 1) ≤ S_val) (hS_hi : S_val ≤ 2 * s + (s / 16 + 1))
    (hk_eq : k_tgt = Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val))
    (hy_bd : ∀ d : ℕ, d ≤ 2 →
      (((oddDyadicShell (k_tgt + d + 1)).filter (fun y : ℕ =>
          ∀ t₂ ≤ 10 * (k_tgt + d), 2 ^ m₀ < Nat.iterate (collatzShortcutC c) t₂ y)).card : ℝ) ≤
        P * (2 : ℝ) ^ (k_tgt + d) * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ))) :
    (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
        (syrHalvingTupleC c s u).sum = S_val ∧
        syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ S_val ∧
        ∀ t ≤ 10 * m, 2 ^ m₀ < Nat.iterate (collatzShortcutC c) t u)).card : ℝ) ≤
      119 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by
  have _hP := hP_ge1
  have hdrop := checkpoint_drop_and_window_odd_c hc_odd m s S_val hm hc_m hs_lo hs_hi hS_lo hS_hi
  dsimp only at hdrop; rw [← hk_eq] at hdrop
  rcases hdrop with ⟨_, _, hk10, hk2S_le, hy_sh⟩
  let S_slice := (oddDyadicShell (m + 1)).filter (fun u =>
    (syrHalvingTupleC c s u).sum = S_val ∧ syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ S_val)
  let E_y : ℕ → Finset ℕ := fun k => (oddDyadicShell (k + 1)).filter (fun y : ℕ =>
    ∀ t₂ ≤ 10 * k, 2 ^ m₀ < Nat.iterate (collatzShortcutC c) t₂ y)
  let Y_bad : Finset ℕ := E_y k_tgt ∪ E_y (k_tgt + 1) ∪ E_y (k_tgt + 2)
  let M_cap := (16 * 2 ^ S_val) / 3 ^ s + 1
  have hS_pos : ∀ u ∈ S_slice, 1 ≤ u := by
    intro u hu; rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu
    exact le_trans (Nat.one_le_pow _ _ (by decide)) hu.1.1.1
  have hS_lt : ∀ u ∈ S_slice, syracuseTupleC (syrHalvingTupleC c s u) < M_cap * 3 ^ s := by
    intro u hu; have h1 := (Finset.mem_filter.mp hu).2.2
    have hdm := Nat.div_add_mod' (16 * 2 ^ S_val) (3 ^ s)
    have hmod := Nat.mod_lt (16 * 2 ^ S_val) (by positivity : 0 < 3 ^ s)
    dsimp only [M_cap]; rw [Nat.add_mul, one_mul]; omega
  have hfib := (syracuse_pointwise_fiber_bound_odd_c_sharp hc3 S_slice Y_bad s S_val M_cap
    (Nat.succ_le_succ (Nat.zero_le _)) hS_pos (fun u hu => (Finset.mem_filter.mp hu).2.1) hS_lt).2
  have hsub : (oddDyadicShell (m + 1)).filter (fun u =>
      (syrHalvingTupleC c s u).sum = S_val ∧
      syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ S_val ∧
      ∀ t ≤ 10 * m, 2 ^ m₀ < Nat.iterate (collatzShortcutC c) t u) ⊆
      S_slice.filter (fun u => Nat.iterate (syrOddStepC c) s u ∈ Y_bad) := by
    intro u hu; rw [Finset.mem_filter] at hu ⊢
    rcases hu with ⟨hu_sh, hsum_u, hC_u, hstop_u⟩
    refine ⟨Finset.mem_filter.mpr ⟨hu_sh, hsum_u, hC_u⟩, ?_⟩
    have hu_mem := hu_sh; rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu_mem
    have hu_pos : 1 ≤ u := le_trans (Nat.one_le_pow _ _ (by decide)) hu_mem.1.1
    have hiter_S : Nat.iterate (collatzShortcutC c) S_val u = Nat.iterate (syrOddStepC c) s u := by
      rw [← hsum_u]; exact iterate_collatzShortcutC_halvingTupleC_sum hc_odd s u hu_pos hu_mem.2
    have hy_not_le : ∀ d : ℕ, d ≤ 2 →
        ∀ t₂ ≤ 10 * (k_tgt + d),
          2 ^ m₀ < Nat.iterate (collatzShortcutC c) t₂ (Nat.iterate (syrOddStepC c) s u) := by
      intro d hd t₂ ht₂
      have hst := hstop_u (t₂ + S_val) (by omega)
      rwa [Function.iterate_add_apply, hiter_S] at hst
    have hy_in := hy_sh u hu_sh hsum_u hC_u
    rw [Finset.mem_union, Finset.mem_union] at hy_in ⊢
    rcases hy_in with (hy1 | hy2) | hy3
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hy1, hy_not_le 0 (by decide)⟩))
    · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hy2, hy_not_le 1 (by decide)⟩))
    · exact Or.inr (Finset.mem_filter.mpr ⟨hy3, hy_not_le 2 (by decide)⟩)
  have hM_3s : M_cap * 3 ^ s ≤ 17 * 2 ^ S_val := by
    have hdiv_le := Nat.div_mul_le_self (16 * 2 ^ S_val) (3 ^ s)
    dsimp only [M_cap]; rw [Nat.add_mul, one_mul]; omega
  have hM_2k : M_cap * 2 ^ k_tgt ≤ 17 * 2 ^ m := by
    have hstep : (3 ^ s * 2 ^ S_val) * (M_cap * 2 ^ k_tgt) ≤ (3 ^ s * 2 ^ S_val) * (17 * 2 ^ m) :=
      calc (3 ^ s * 2 ^ S_val) * (M_cap * 2 ^ k_tgt) = (M_cap * 3 ^ s) * (2 ^ k_tgt * 2 ^ S_val) := by ring
        _ ≤ (17 * 2 ^ S_val) * (3 ^ s * 2 ^ m) := Nat.mul_le_mul hM_3s hk2S_le
        _ = (3 ^ s * 2 ^ S_val) * (17 * 2 ^ m) := by ring
    exact Nat.le_of_mul_le_mul_left hstep (by positivity)
  have hY_bd : (Y_bad.card : ℝ) ≤
      7 * P * (2 : ℝ) ^ k_tgt * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by
    have hR : (Y_bad.card : ℝ) ≤
        ((E_y k_tgt).card : ℝ) + ((E_y (k_tgt + 1)).card : ℝ) + ((E_y (k_tgt + 2)).card : ℝ) := by
      exact_mod_cast (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have h0 := hy_bd 0 (by decide)
    have h1 := hy_bd 1 (by decide)
    have h2 := hy_bd 2 (by decide)
    norm_num [pow_add] at h0 h1 h2 ⊢
    linarith
  have hcard_R : (((oddDyadicShell (m + 1)).filter (fun u =>
      (syrHalvingTupleC c s u).sum = S_val ∧ syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ S_val ∧
      ∀ t ≤ 10 * m, 2 ^ m₀ < Nat.iterate (collatzShortcutC c) t u)).card : ℝ) ≤
      (M_cap : ℝ) * (Y_bad.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans hfib
  have hM2k_R : (M_cap : ℝ) * (2 : ℝ) ^ k_tgt ≤ 17 * (2 : ℝ) ^ m := by exact_mod_cast hM_2k
  calc _ ≤ (M_cap : ℝ) * (Y_bad.card : ℝ) := hcard_R
    _ ≤ (M_cap : ℝ) * (7 * P * (2 : ℝ) ^ k_tgt * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hY_bd (Nat.cast_nonneg _)
    _ = 7 * P * ((M_cap : ℝ) * (2 : ℝ) ^ k_tgt) * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by ring
    _ ≤ 7 * P * (17 * (2 : ℝ) ^ m) * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM2k_R (by positivity)) (by positivity)
    _ = 119 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by ring

/-- Odd-`c` `r`-induction hierarchy for linear stopping time `t ≤ 10 * m`. -/
theorem odd_fixed_floor_linear_stopping_time_hierarchy_odd_c {c : ℕ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    ∀ (r K m₀ m : ℕ), 4096 ≤ m₀ → 16 * c ≤ 2 ^ (m₀ / 32) → m ≤ K →
      9 ^ (r + 1) * m ≤ 10 ^ (r + 1) * m₀ →
      (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
          ∀ t ≤ 10 * m, 2 ^ m₀ < Nat.iterate (collatzShortcutC c) t u)).card : ℝ) ≤
        ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1) *
          (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by
  intro r
  induction r with
  | zero =>
    intro K m₀ m hm₀ hc_m0 hmK hguard
    by_cases hm_lt : m < m₀
    · rw [odd_stop_empty_below_odd_c c m₀ m hm_lt, Finset.card_empty, Nat.cast_zero]; positivity
    · have hm_ge : 4096 ≤ m := le_trans hm₀ (Nat.not_lt.mp hm_lt)
      have hc_m : 16 * c ≤ 2 ^ (m / 32) :=
        hc_m0.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (Nat.not_lt.mp hm_lt)))
      have hguard0 : 9 * m ≤ 10 * m₀ := by simpa using hguard
      let q := m / 22; let t := 10 * q; let w := m / 512; let W := 8 * w; let t₀ := t - W
      have hpart : (oddDyadicShell (m + 1)).filter (fun u =>
            ∀ t_s ≤ 10 * m, 2 ^ m₀ < Nat.iterate (collatzShortcutC c) t_s u) ⊆
          (oddDyadicShell (m + 1)).filter (fun u => ¬ (
            (∀ s ∈ Finset.Icc t₀ t,
              2 * s - (s / 16 + 1) ≤ (syrHalvingTupleC c s u).sum ∧
              (syrHalvingTupleC c s u).sum ≤ 2 * s + (s / 16 + 1)) ∧
            (∃ s ∈ Finset.Icc t₀ t,
              syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum))) := by
        intro u hu; rw [Finset.mem_filter] at hu ⊢
        refine ⟨hu.1, fun ⟨hsum_all, s, hs, hC_lt⟩ => ?_⟩
        rw [Finset.mem_Icc] at hs
        have hdrop := checkpoint_drop_and_window_odd_c hc_odd m s (syrHalvingTupleC c s u).sum hm_ge hc_m
          hs.1 hs.2 (hsum_all s (Finset.mem_Icc.mpr hs)).1 (hsum_all s (Finset.mem_Icc.mpr hs)).2
        dsimp only at hdrop
        set k_tgt := Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ (syrHalvingTupleC c s u).sum)
        have hk_lt_m0 : k_tgt + 2 < m₀ := by omega
        have hy_sh := hdrop.2.2.2.2 u hu.1 rfl hC_lt
        have hu_mem := hu.1; rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu_mem
        have hu_pos : 1 ≤ u := le_trans (Nat.one_le_pow _ _ (by decide)) hu_mem.1.1
        have hS_le_m : (syrHalvingTupleC c s u).sum ≤ 10 * m := by
          have hs_hi : s ≤ 10 * (m / 22) := hs.2
          have hsum_hi := (hsum_all s (Finset.mem_Icc.mpr hs)).2
          omega
        have hstop_s := hu.2 (syrHalvingTupleC c s u).sum hS_le_m
        rw [iterate_collatzShortcutC_halvingTupleC_sum hc_odd s u hu_pos hu_mem.2] at hstop_s
        have hy_lt : Nat.iterate (syrOddStepC c) s u < 2 ^ m₀ := by
          rw [Finset.mem_union, Finset.mem_union] at hy_sh
          rcases hy_sh with (h1 | h2) | h3
          · rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at h1
            exact lt_of_lt_of_le h1.1.2 (Nat.pow_le_pow_right (by decide) (by omega))
          · rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at h2
            exact lt_of_lt_of_le h2.1.2 (Nat.pow_le_pow_right (by decide) (by omega))
          · rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at h3
            exact lt_of_lt_of_le h3.1.2 (Nat.pow_le_pow_right (by decide) (by omega))
        omega
      have hcard_R := (Nat.cast_le.mpr (Finset.card_le_card hpart)).trans
        (checkpoint_window_telescoping_and_tail_bound_odd_c hc_odd m hm_ge)
      have h2m40 : ((2 * m + 40 : ℕ) : ℝ) ≤ ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ 1 := by
        have hnat : 2 * m + 40 ≤ 2 ^ 15 * (K + 1) ^ 2 := by
          calc 2 * m + 40 ≤ 2 * K + 40 := by omega
            _ ≤ 42 * (K + 1) := by omega
            _ ≤ 42 * (K + 1) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
            _ ≤ 2 ^ 15 * (K + 1) ^ 2 := Nat.mul_le_mul_right _ (by decide)
        exact (Nat.cast_le.mpr hnat).trans_eq
          (by simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_one])
      have hexp_le : (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) ≤
          (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hm0_le_m : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.not_lt.mp hm_lt
        have h216 : ((2 ^ 16 : ℕ) : ℝ) = 2 * ((2 ^ 15 : ℕ) : ℝ) := by
          rw [show 16 = 15 + 1 by decide, pow_succ']; push_cast; ring
        rw [h216]
        linarith [div_le_div_of_nonneg_right hm0_le_m (by positivity : (0 : ℝ) ≤ 2 * ((2 ^ 15 : ℕ) : ℝ))]
      calc _ ≤ ((2 * m + 40 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) := hcard_R
        _ ≤ ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ 1 * (2 : ℝ) ^ m *
              (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h2m40 (by positivity)) hexp_le
              (by positivity) (by positivity)
  | succ r ih =>
    intro K m₀ m hm₀ hc_m0 hmK hguard
    by_cases hm_lt : m < m₀
    · rw [odd_stop_empty_below_odd_c c m₀ m hm_lt, Finset.card_empty, Nat.cast_zero]; positivity
    · have hm_ge : 4096 ≤ m := le_trans hm₀ (Nat.not_lt.mp hm_lt)
      have hc_m : 16 * c ≤ 2 ^ (m / 32) :=
        hc_m0.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (Nat.not_lt.mp hm_lt)))
      let P : ℝ := ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1)
      have hP_ge1 : 1 ≤ P := one_le_pow₀ (by
        have : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K + 1)
        nlinarith [show (1 : ℝ) ≤ (2 ^ 15 : ℝ) by norm_num])
      let q := m / 22; let t := 10 * q; let w := m / 512; let W := 8 * w; let t₀ := t - W
      let S_shell := oddDyadicShell (m + 1)
      let E_bad := S_shell.filter (fun u => ∀ t_s ≤ 10 * m, 2 ^ m₀ < Nat.iterate (collatzShortcutC c) t_s u)
      let E_win := S_shell.filter (fun u => ¬ (
        (∀ s ∈ Finset.Icc t₀ t,
          2 * s - (s / 16 + 1) ≤ (syrHalvingTupleC c s u).sum ∧
          (syrHalvingTupleC c s u).sum ≤ 2 * s + (s / 16 + 1)) ∧
        (∃ s ∈ Finset.Icc t₀ t,
          syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum)))
      let E_pair : ℕ × ℕ → Finset ℕ := fun p => S_shell.filter (fun u =>
        (syrHalvingTupleC c p.1 u).sum = p.2 ∧
        syracuseTupleC (syrHalvingTupleC c p.1 u) < 16 * 2 ^ p.2 ∧
        ∀ t_s ≤ 10 * m, 2 ^ m₀ < Nat.iterate (collatzShortcutC c) t_s u)
      let B_box := (Finset.Icc t₀ t).biUnion fun s =>
        (Finset.Icc (2 * s - (s / 16 + 1)) (2 * s + (s / 16 + 1))).image (fun S_val => (s, S_val))
      have hpart : E_bad ⊆ E_win ∪ B_box.biUnion E_pair := by
        intro u hu; dsimp only [E_bad] at hu; rw [Finset.mem_filter] at hu
        rw [Finset.mem_union]
        by_cases hgood : (∀ s ∈ Finset.Icc t₀ t,
            2 * s - (s / 16 + 1) ≤ (syrHalvingTupleC c s u).sum ∧
            (syrHalvingTupleC c s u).sum ≤ 2 * s + (s / 16 + 1)) ∧
            (∃ s ∈ Finset.Icc t₀ t,
              syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum)
        · right; rcases hgood with ⟨hsum_all, s, hs, hC_lt⟩; rw [Finset.mem_biUnion]
          exact ⟨(s, (syrHalvingTupleC c s u).sum),
            Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨_, Finset.mem_Icc.mpr (hsum_all s hs), rfl⟩⟩,
            Finset.mem_filter.mpr ⟨hu.1, rfl, hC_lt, hu.2⟩⟩
        · exact Or.inl (Finset.mem_filter.mpr ⟨hu.1, hgood⟩)
      have hpair_bd : ∀ p ∈ B_box, ((E_pair p).card : ℝ) ≤
          119 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by
        rintro ⟨s, S_val⟩ hp; dsimp only [B_box] at hp; rw [Finset.mem_biUnion] at hp
        rcases hp with ⟨s', hs', hp_img⟩; rw [Finset.mem_image] at hp_img
        rcases hp_img with ⟨S', hS', heq⟩; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq.symm
        rw [Finset.mem_Icc] at hs' hS'
        let k_tgt := Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val)
        refine slice_stop_fixed_floor_card_bound_odd_c hc_odd hc3 m₀ m s S_val k_tgt P hP_ge1 hm_ge hc_m
          hs'.1 hs'.2 hS'.1 hS'.2 rfl (fun d hd => ?_)
        by_cases hk_lt : k_tgt + d < m₀
        · rw [odd_stop_empty_below_odd_c c m₀ (k_tgt + d) hk_lt, Finset.card_empty, Nat.cast_zero]; positivity
        · have hdrop := (checkpoint_drop_and_window_odd_c hc_odd m s S_val hm_ge hc_m hs'.1 hs'.2 hS'.1 hS'.2).2.2.1
          have hk10 : 10 * (k_tgt + d) ≤ 9 * m := by dsimp only [k_tgt] at hdrop ⊢; omega
          have hguard_k : 9 ^ (r + 1) * (k_tgt + d) ≤ 10 ^ (r + 1) * m₀ := by
            have hstep : 10 * (9 ^ (r + 1) * (k_tgt + d)) ≤ 10 * (10 ^ (r + 1) * m₀) := by
              calc 10 * (9 ^ (r + 1) * (k_tgt + d)) = 9 ^ (r + 1) * (10 * (k_tgt + d)) := by ring
                _ ≤ 9 ^ (r + 1) * (9 * m) := Nat.mul_le_mul_left _ hk10
                _ = 9 ^ (r + 2) * m := by rw [pow_succ]; ring
                _ ≤ 10 ^ (r + 2) * m₀ := hguard
                _ = 10 * (10 ^ (r + 1) * m₀) := by rw [pow_succ]; ring
            omega
          exact ih K m₀ (k_tgt + d) hm₀ hc_m0 (by omega) hguard_k
      have hB_card : (B_box.card : ℝ) ≤ 2 * ((K + 1 : ℕ) : ℝ) ^ 2 := by
        have hlen_s : (Finset.Icc t₀ t).card ≤ K + 1 := by
          rw [Nat.card_Icc]; dsimp [t₀, t, W, w, q]; omega
        have h_each : ∀ s ∈ Finset.Icc t₀ t,
            ((Finset.Icc (2 * s - (s / 16 + 1)) (2 * s + (s / 16 + 1))).image
              (fun S_val => (s, S_val))).card ≤ 2 * (K + 1) := by
          intro s hs; rw [Finset.mem_Icc] at hs; refine (Finset.card_image_le).trans ?_
          rw [Nat.card_Icc]; dsimp [t₀, t, W, w, q] at hs; omega
        have htot : B_box.card ≤ (K + 1) * (2 * (K + 1)) :=
          le_trans Finset.card_biUnion_le (le_trans (Finset.sum_le_sum h_each)
            (by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hlen_s))
        exact_mod_cast (by linarith [show (K + 1) * (2 * (K + 1)) = 2 * (K + 1) ^ 2 by ring] :
          B_box.card ≤ 2 * (K + 1) ^ 2)
      have hwin_bd : (E_win.card : ℝ) ≤
          ((2 * m + 40 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by
        have h1 := checkpoint_window_telescoping_and_tail_bound_odd_c hc_odd m hm_ge
        have hexp_le : (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) ≤
            (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hm0_le_m : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.not_lt.mp hm_lt
          have h216 : ((2 ^ 16 : ℕ) : ℝ) = 2 * ((2 ^ 15 : ℕ) : ℝ) := by
            rw [show 16 = 15 + 1 by decide, pow_succ']; push_cast; ring
          rw [h216]
          linarith [div_le_div_of_nonneg_right hm0_le_m (by positivity : (0 : ℝ) ≤ 2 * ((2 ^ 15 : ℕ) : ℝ))]
        exact h1.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
      have htot_R : (E_bad.card : ℝ) ≤ (E_win.card : ℝ) + ∑ p ∈ B_box, ((E_pair p).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hpart).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left Finset.card_biUnion_le _))
      have hsum_pair : ∑ p ∈ B_box, ((E_pair p).card : ℝ) ≤
          238 * ((K + 1 : ℕ) : ℝ) ^ 2 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) :=
        calc ∑ p ∈ B_box, ((E_pair p).card : ℝ)
            ≤ ∑ _p ∈ B_box, 119 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) :=
              Finset.sum_le_sum hpair_bd
          _ = (B_box.card : ℝ) * (119 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * ((K + 1 : ℕ) : ℝ) ^ 2) *
                (119 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right hB_card (by positivity)
          _ = 238 * ((K + 1 : ℕ) : ℝ) ^ 2 * P * (2 : ℝ) ^ m *
                (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by ring
      have hwin_absorb : ((2 * m + 40 : ℕ) : ℝ) ≤ 42 * ((K + 1 : ℕ) : ℝ) ^ 2 * P := by
        have hnat : 2 * m + 40 ≤ 42 * (K + 1) ^ 2 := by
          have : 1 ≤ K + 1 := by omega
          calc 2 * m + 40 ≤ 2 * K + 40 := by omega
            _ ≤ 42 * (K + 1) := by omega
            _ ≤ 42 * (K + 1) ^ 2 := by nlinarith
        have hR : ((2 * m + 40 : ℕ) : ℝ) ≤ 42 * ((K + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hnat
        calc ((2 * m + 40 : ℕ) : ℝ) ≤ 42 * ((K + 1 : ℕ) : ℝ) ^ 2 * 1 := by linarith
          _ ≤ 42 * ((K + 1 : ℕ) : ℝ) ^ 2 * P := mul_le_mul_of_nonneg_left hP_ge1 (by positivity)
      have hwin_step : ((2 * m + 40 : ℕ) : ℝ) * (2 : ℝ) ^ m *
            (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) ≤
          (42 * ((K + 1 : ℕ) : ℝ) ^ 2 * P) * (2 : ℝ) ^ m *
            (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwin_absorb (by positivity)) (by positivity)
      have hfin_mul : (280 * ((K + 1 : ℕ) : ℝ) ^ 2 * P) * (2 : ℝ) ^ m *
            (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) ≤
          ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1 + 1) * (2 : ℝ) ^ m *
            (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by
        rw [pow_succ' _ (r + 1)]
        have hcoeff : (280 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2 * P ≤
            ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) * P := by
          linarith [mul_le_mul_of_nonneg_right (by norm_num : (280 : ℝ) ≤ 2 ^ 15)
            (by positivity : 0 ≤ ((K + 1 : ℕ) : ℝ) ^ 2 * P)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (by positivity)) (by positivity)
      linarith [htot_R, hwin_bd, hsum_pair, hwin_step, hfin_mul]

/-- Unconditional odd-`c` (`3 ∤ c`) linear stopping-time quasi-polylogarithmic natural density `1`
and explicit finite-`N` rate. -/
theorem unconditional_odd_c_linear_stopping_time_quasi_polylog_density_one {c : ℕ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    let f : ℕ → ℝ := fun n => Real.exp ((2 ^ 30 : ℝ) * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))
    let E_stop : Set ℕ := {n : ℕ | 1 ≤ n ∧
      ∀ t ≤ 10 * Nat.log 2 n + 10, f n < ((Nat.iterate (collatzShortcutC c) t n : ℕ) : ℝ)}
    let K₀ := oddCMinShell c
    (∀ K : ℕ, K₀ ≤ K →
      dyadicShellDensity E_stop K ≤ (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ))) ∧
    HasDyadicShellDecay E_stop ∧
    HasNaturalDensityZero E_stop ∧
    HasNatDensityOne (fun n => ¬ (1 ≤ n ∧
      ∀ t ≤ 10 * Nat.log 2 n + 10, f n < ((Nat.iterate (collatzShortcutC c) t n : ℕ) : ℝ))) ∧
    (∀ N : ℕ, max (2 ^ 128) (2 ^ (2 * K₀)) ≤ N →
      natDensity E_stop N ≤ 3 * (2 : ℝ) ^ (-(((Nat.log 2 (Nat.log 2 N)) ^ 2 : ℕ) : ℝ))) := by
  intro f E_stop K₀
  have hshell : ∀ K : ℕ, K₀ ≤ K →
      dyadicShellDensity E_stop K ≤ (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ)) := by
    intro K hK
    have hK4 : 4 ≤ K := le_trans (oddCMinShell_ge_four c) hK
    let v := Nat.log 2 K; let r := 8 * (v + 1); let m₀ := 2 ^ 24 * (v + 1) ^ 2
    have hm₀_ge : 4096 ≤ m₀ := by
      have h1 : 1 ≤ (v + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      dsimp only [m₀]; omega
    have hc_m0 : 16 * c ≤ 2 ^ (m₀ / 32) := oddCMinShell_sixteen_mul_le c K hK
    have hodd_bd : ∀ m : ℕ, m ≤ K →
        (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
          ∀ t ≤ 10 * m, 2 ^ m₀ < Nat.iterate (collatzShortcutC c) t u)).card : ℝ) ≤
          ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1) *
            (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) :=
      fun m hmK => odd_fixed_floor_linear_stopping_time_hierarchy_odd_c hc_odd hc3 r K m₀ m
        hm₀_ge hc_m0 hmK (diag_guard_holds K m hmK)
    have hlift := even_to_odd_param_stop_lift_odd_c c m₀ K (fun m => 10 * m) (fun k => 10 * k + 10)
      (fun a t_u ha ht => by omega) f E_stop
      (((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1))
      ((2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ))) (by positivity) (by positivity)
      (fun _ hn => hn) (fun n hn => two_pow_m0_le_quasi_polylog K n hK4 hn) hodd_bd
    exact hlift.trans (diag_exp_absorption K)
  obtain ⟨⟨hdec, hnat0, hnat1⟩, hfin⟩ := odd_c_quasi_polylog_shell_decay_and_nat_density_one E_stop
    (fun n => ¬ (1 ≤ n ∧
      ∀ t ≤ 10 * Nat.log 2 n + 10, f n < ((Nat.iterate (collatzShortcutC c) t n : ℕ) : ℝ)))
    (by ext n; simp [E_stop]) K₀ (oddCMinShell_ge_four c) hshell
  exact ⟨hshell, hdec, hnat0, hnat1, hfin⟩

/-! ## 4. Principal Declaration `#237` (`0` Axioms, Honest Scope) -/

/-- **Principal Declaration `#237` (`0` Axioms):**
Bundles unconditional odd-`c` (`3 ∤ c`) quasi-polylogarithmic natural density `1`, linear
stopping-time hierarchy (`t ≤ 10 * Nat.log 2 n + 10`), explicit finite-`N` natural-density rates,
`3x + 5` periodic cycle witnesses (`1` and `19`), and `collatz_conjecture_closed = false`. -/
theorem odd_c_quasi_polylog_linear_stopping_and_finite_N_rate_core :
    (∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      let f : ℕ → ℝ := fun n => Real.exp ((2 ^ 30 : ℝ) * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))
      let E := collatzExceptionalSetC c f
      let K₀ := oddCMinShell c
      (∀ K : ℕ, K₀ ≤ K →
        dyadicShellDensity E K ≤ (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ))) ∧
      HasDyadicShellDecay E ∧
      HasNaturalDensityZero E ∧
      HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMinC c n : ℝ))) ∧
      (∀ N : ℕ, max (2 ^ 128) (2 ^ (2 * K₀)) ≤ N →
        natDensity E N ≤ 3 * (2 : ℝ) ^ (-(((Nat.log 2 (Nat.log 2 N)) ^ 2 : ℕ) : ℝ)))) ∧
    (∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      let f : ℕ → ℝ := fun n => Real.exp ((2 ^ 30 : ℝ) * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))
      let E_stop : Set ℕ := {n : ℕ | 1 ≤ n ∧
        ∀ t ≤ 10 * Nat.log 2 n + 10, f n < ((Nat.iterate (collatzShortcutC c) t n : ℕ) : ℝ)}
      let K₀ := oddCMinShell c
      (∀ K : ℕ, K₀ ≤ K →
        dyadicShellDensity E_stop K ≤ (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ))) ∧
      HasDyadicShellDecay E_stop ∧
      HasNaturalDensityZero E_stop ∧
      HasNatDensityOne (fun n => ¬ (1 ≤ n ∧
        ∀ t ≤ 10 * Nat.log 2 n + 10, f n < ((Nat.iterate (collatzShortcutC c) t n : ℕ) : ℝ))) ∧
      (∀ N : ℕ, max (2 ^ 128) (2 ^ (2 * K₀)) ≤ N →
        natDensity E_stop N ≤ 3 * (2 : ℝ) ^ (-(((Nat.log 2 (Nat.log 2 N)) ^ 2 : ℕ) : ℝ)))) ∧
    ((collatzShortcutC 5)^[3] 1 = 1 ∧ (collatzShortcutC 5)^[5] 19 = 19) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun _ hc hc3 => unconditional_odd_c_quasi_polylog_nat_density_one hc hc3,
   fun _ hc hc3 => unconditional_odd_c_linear_stopping_time_quasi_polylog_density_one hc hc3,
   by decide,
   ⟨false, rfl⟩⟩

end PostTaoBridge.OddCQuasiPolylogAndLinearStoppingCore

-- APAF Bioinformatics | OddCQuasiPolylogAndLinearStoppingCore.lean | Approved | 2026-12-24
