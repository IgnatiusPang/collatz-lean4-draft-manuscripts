/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.QuantitativeErgodicNaturalDensityRateCore
import PostTaoBridge.OddCFixedFloorCheckpointCore
import PostTaoBridge.OddCErgodicStoppingLawCore

/-!
# Unified Odd-`c` 3-Tier Explicit Finite-`N` Natural-Density Rate Family (`#240`)

Unifies explicit, non-asymptotic finite-`N` natural-density upper bounds
`natDensity E N ≤ Φ(N)` across **every odd `c ≥ 1` with `3 ∤ c`** (`0` axioms; zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides; `collatz_conjecture_closed = false`):

1. **Tier 1 (`unconditional_odd_c_power_eps_explicit_poly_finite_N_rate`):**
   For every `ε > 0`, produces a **`c`-independent** `δ_ε > 0` and threshold `N₀(c, ε)` such that
   `natDensity (collatzExceptionalSetC c (fun n => (n : ℝ) ^ ε)) N ≤ 4 * (N : ℝ) ^ (-δ_ε)`
   for all `N ≥ N₀(c, ε)`, plus `HasDyadicShellDecay`, `HasNaturalDensityZero`, `HasNatDensityOne`.
2. **Tier 2 (`unconditional_odd_c_subexp_63_64_explicit_stretched_finite_N_rate`):**
   For `f(n) = exp((log n)^(63/64))`, proves explicit stretched-exponential dyadic-shell decay
   `dyadicShellDensity E K ≤ 2 ^ (-(K : ℝ) ^ (3 / 4 : ℝ))` (`∀ K ≥ K₀(c)`) and finite-`N` rate
   `natDensity E N ≤ 3 * 2 ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (3 / 4 : ℝ))` (`∀ N ≥ N₀(c)`).
3. **Tier 3 (`#238` re-export):** Sharp ergodic stopping-time law
   `t ≤ ⌊(2 / (2 - log₂ 3) + ε) * Nat.log 2 n⌋₊` below `exp(C_ε * (log (log n)) ^ 2)` with rate
   `3 * 2 ^ (-((Nat.log 2 (Nat.log 2 N)) ^ 2))`.

Note: standalone analytic number theory theorem; does **not** close the Collatz conjecture.
-/

namespace PostTaoBridge.OddCUnifiedFiniteNRateFamilyCore

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.QuantitativeErgodicNaturalDensityRateCore
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCErgodicStoppingLawCore

/-! ## 1. Elementary Power & Shell-Absorption Helpers -/

private lemma nine_tenths_pow_six_gt_half : (1 / 2 : ℝ) < (9 / 10 : ℝ) ^ (6 : ℕ) := by norm_num

private lemma nine_tenths_pow_seven_lt_half : (9 / 10 : ℝ) ^ (7 : ℕ) < (1 / 2 : ℝ) := by norm_num

private lemma two_pow_m0_le_rpow_shell {θ : ℝ} (hθ_nn : 0 ≤ θ) {m₀ K n : ℕ}
    (hθ : (m₀ : ℝ) ≤ θ * (K : ℝ)) (hn_lo : 2 ^ K ≤ n) :
    ((2 ^ m₀ : ℕ) : ℝ) ≤ (n : ℝ) ^ θ := by
  have h1 : ((2 ^ m₀ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (θ * (K : ℝ)) := by
    rw [show ((2 ^ m₀ : ℕ) : ℝ) = (2 : ℝ) ^ (m₀ : ℝ) by rw [Real.rpow_natCast]; push_cast; rfl]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ
  have h2 : (2 : ℝ) ^ (θ * (K : ℝ)) = ((2 : ℝ) ^ (K : ℝ)) ^ θ := by
    rw [← Real.rpow_mul (by norm_num), mul_comm]
  have h3 : ((2 : ℝ) ^ (K : ℝ)) ^ θ ≤ (n : ℝ) ^ θ := by
    refine Real.rpow_le_rpow (by positivity) ?_ hθ_nn
    rw [Real.rpow_natCast]; exact_mod_cast hn_lo
  exact h1.trans (h2 ▸ h3)

private lemma odd_c_shell_subset_fixed_floor {c m₀ K : ℕ} {f : ℕ → ℝ}
    (hle : ∀ n : ℕ, 2 ^ K ≤ n → n < 2 ^ (K + 1) → ((2 ^ m₀ : ℕ) : ℝ) ≤ f n) :
    dyadicShell (collatzExceptionalSetC c f) K ⊆
      dyadicShell (collatzExceptionalSetC c (fun _ => ((2 ^ m₀ : ℕ) : ℝ))) K := by
  intro n hn
  rw [dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn ⊢
  exact ⟨hn.1, hn.2.1, lt_of_le_of_lt (hle n hn.1.1 hn.1.2) hn.2.2⟩

private lemma poly_le_two_pow_linear {α : ℝ} (hα : 0 < α) (C : ℝ) (hC : 1 ≤ C) (d : ℕ) :
    ∃ K₀ : ℕ, 4 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      C * ((K + 1 : ℕ) : ℝ) ^ d ≤ (2 : ℝ) ^ (α * (K : ℝ)) := by
  have ht : Tendsto (fun K : ℕ => C * ((K + 1 : ℕ) : ℝ) ^ d / (2 : ℝ) ^ (α * (K : ℝ))) atTop (nhds 0) := by
    have hlog2 : 0 < α * Real.log 2 := mul_pos hα (Real.log_pos (by norm_num))
    have hexp_lim : Tendsto (fun K : ℕ => ((K + 1 : ℕ) : ℝ) ^ d * Real.exp (-(α * Real.log 2) * (K : ℝ)))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ d * Real.exp (-(α * Real.log 2) * x)) atTop (nhds 0) := by
        have hb := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d
        have hc : Tendsto (fun x : ℝ => (α * Real.log 2) * x) atTop atTop :=
          Tendsto.const_mul_atTop hlog2 tendsto_id
        have hcomp := hb.comp hc
        have heq : (fun x : ℝ => (α * Real.log 2) ^ d * (x ^ d * Real.exp (-(α * Real.log 2) * x))) =
            fun x : ℝ => ((α * Real.log 2) * x) ^ d * Real.exp (-((α * Real.log 2) * x)) := by
          ext x; ring_nf
        have hmul := hcomp.const_mul ((α * Real.log 2) ^ d)⁻¹
        rw [mul_zero] at hmul
        refine hmul.congr fun x => ?_
        dsimp only [Function.comp_apply]
        calc ((α * Real.log 2) ^ d)⁻¹ * (((α * Real.log 2) * x) ^ d * Real.exp (-((α * Real.log 2) * x)))
            = (((α * Real.log 2) ^ d)⁻¹ * (α * Real.log 2) ^ d) * (x ^ d * Real.exp (-(α * Real.log 2) * x)) := by
              rw [mul_pow]; ring
          _ = x ^ d * Real.exp (-(α * Real.log 2) * x) := by
              rw [inv_mul_cancel₀ (pow_ne_zero d hlog2.ne'), one_mul]
      have hshift : Tendsto (fun K : ℕ => (K + 1 : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h2 := h1.comp hshift
      have hfac := h2.const_mul (Real.exp (α * Real.log 2))
      rw [mul_zero] at hfac
      refine hfac.congr fun K => ?_
      dsimp only [Function.comp_apply]
      push_cast
      rw [show -(α * Real.log 2) * ((K : ℝ) + 1) = -(α * Real.log 2) * (K : ℝ) + -(α * Real.log 2) by ring,
        Real.exp_add]
      rw [show Real.exp (α * Real.log 2) * (((K : ℝ) + 1) ^ d *
          (Real.exp (-(α * Real.log 2) * (K : ℝ)) * Real.exp (-(α * Real.log 2)))) =
          ((K : ℝ) + 1) ^ d * Real.exp (-(α * Real.log 2) * (K : ℝ)) *
            (Real.exp (α * Real.log 2) * Real.exp (-(α * Real.log 2))) by ring,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hmulC := hexp_lim.const_mul C
    rw [mul_zero] at hmulC
    refine hmulC.congr fun K => ?_
    rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 2; congr 1; ring
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨K₁, hK₁⟩ := ht 1 one_pos
  refine ⟨max 4 K₁, le_max_left _ _, fun K hK => ?_⟩
  have h1 := hK₁ K (le_trans (le_max_right _ _) hK)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  exact (div_le_one (by positivity)).mp h1.le

/-! ## 2. Tier 1: Odd-`c` Polynomial Power-Saving Rate for `n ^ ε` -/

/-- **Tier 1 (`unconditional_odd_c_power_eps_explicit_poly_finite_N_rate`, `0` Axioms):**
For every `ε > 0`, yields a `c`-independent `δ_ε > 0` such that for every odd `c ≥ 1` with
`3 ∤ c`, `natDensity (collatzExceptionalSetC c (fun n => n^ε)) N ≤ 4 * N^(-δ_ε)` eventually. -/
theorem unconditional_odd_c_power_eps_explicit_poly_finite_N_rate (ε : ℝ) (hε : 0 < ε) :
    ∃ δ_ε : ℝ, 0 < δ_ε ∧ δ_ε < 1 / 4 ∧ ∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      let E := collatzExceptionalSetC c (fun n : ℕ => (n : ℝ) ^ ε)
      ∃ K₀ : ℕ, 4 ≤ K₀ ∧
        (∀ K : ℕ, K₀ ≤ K → dyadicShellDensity E K ≤ (2 : ℝ) ^ (-4 * δ_ε * (K : ℝ))) ∧
        HasDyadicShellDecay E ∧
        HasNaturalDensityZero E ∧
        HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ (n : ℝ) ^ ε < (collatzOrbitMinC c n : ℝ))) ∧
        (∀ N : ℕ, 2 ^ (2 * K₀) ≤ N → natDensity E N ≤ 4 * (N : ℝ) ^ (-δ_ε)) := by
  have htend : Tendsto (fun r : ℕ => (9 / 10 : ℝ) ^ (r + 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨r, hr⟩ := htend ε hε
  set θ : ℝ := (9 / 10 : ℝ) ^ (r + 1)
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_le : θ ≤ ε := by
    have h := hr r le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hθ_pos.le] at h; exact h.le
  set θ' : ℝ := (9 / 10 : ℝ) ^ (r + 2)
  have hθ'_pos : 0 < θ' := by dsimp [θ']; positivity
  have hθ'_lt : θ' < θ := by dsimp [θ, θ']; rw [pow_succ]; linarith
  set δ_sh : ℝ := θ' / (2 ^ 17 : ℝ)
  have hδ_sh_pos : 0 < δ_sh := by dsimp [δ_sh]; positivity
  set δ_ε : ℝ := δ_sh / 4
  have hδ_ε_pos : 0 < δ_ε := by dsimp [δ_ε]; positivity
  have hδ_ε_lt : δ_ε < 1 / 4 := by
    have hθ'_le1 : θ' ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp [δ_ε, δ_sh]; linarith
  obtain ⟨K_abs, _, hK_abs⟩ := poly_le_two_pow_linear hδ_sh_pos
    (4 * ((2 ^ 15 : ℝ) ^ (r + 2))) (by
      have : (1 : ℝ) ≤ (2 ^ 15 : ℝ) ^ (r + 2) := one_le_pow₀ (by norm_num)
      linarith) (2 * (r + 2))
  refine ⟨δ_ε, hδ_ε_pos, hδ_ε_lt, fun c hc hc3 => ?_⟩
  intro E
  set m_req : ℕ := max 4096 (32 * (Nat.log 2 c + 5))
  set K₀ : ℕ := max (max K_abs 4)
    (max (Nat.ceil ((m_req : ℝ) / θ')) (Nat.ceil (1 / (θ - θ'))))
  have hshell : ∀ K : ℕ, K₀ ≤ K → dyadicShellDensity E K ≤ (2 : ℝ) ^ (-4 * δ_ε * (K : ℝ)) := by
    intro K hK
    set m₀ : ℕ := Nat.ceil (θ' * (K : ℝ))
    have hK_mreq : (m_req : ℝ) / θ' ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hK)))
    have hK_gap : 1 / (θ - θ') ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hK)))
    have hm₀_ge_req : m_req ≤ m₀ := by
      have : (m_req : ℝ) ≤ θ' * (K : ℝ) := by
        have := (div_le_iff₀ hθ'_pos).mp hK_mreq; linarith
      exact_mod_cast this.trans (Nat.le_ceil _)
    have hm₀_4096 : 4096 ≤ m₀ := le_trans (le_max_left _ _) hm₀_ge_req
    have hc_m₀ : 16 * c ≤ 2 ^ (m₀ / 32) := by
      have hlog : Nat.log 2 c + 5 ≤ m₀ / 32 := by
        have := le_trans (le_max_right _ _) hm₀_ge_req; omega
      have hlt : c < 2 ^ (Nat.log 2 c + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) c
      calc 16 * c ≤ 2 ^ 4 * 2 ^ (Nat.log 2 c + 1) := Nat.mul_le_mul_left _ hlt.le
        _ = 2 ^ (Nat.log 2 c + 5) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ (m₀ / 32) := Nat.pow_le_pow_right (by decide) hlog
    have hguard : 9 ^ (r + 2) * K ≤ 10 ^ (r + 2) * m₀ := by
      have hm_lb : θ' * (K : ℝ) ≤ (m₀ : ℝ) := Nat.le_ceil _
      have hr' : ((9 ^ (r + 2) : ℕ) : ℝ) * (K : ℝ) ≤ ((10 ^ (r + 2) : ℕ) : ℝ) * (m₀ : ℝ) := by
        dsimp [θ'] at hm_lb; rw [div_pow] at hm_lb
        have hpos10 : (0 : ℝ) < (10 : ℝ) ^ (r + 2) := by positivity
        have hm := mul_le_mul_of_nonneg_left hm_lb hpos10.le
        rw [← mul_assoc, mul_div_cancel₀ _ hpos10.ne'] at hm
        push_cast; linarith
      exact_mod_cast hr'
    have hsub := odd_c_shell_subset_fixed_floor (c := c) (m₀ := m₀) (K := K) (f := fun n => (n : ℝ) ^ ε)
      fun n hn_lo _ => by
        have hm₀_le_θ : (m₀ : ℝ) ≤ θ * (K : ℝ) := by
          have hceil : (m₀ : ℝ) ≤ θ' * (K : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
          have h1 : 1 ≤ (K : ℝ) * (θ - θ') := (div_le_iff₀ (sub_pos.mpr hθ'_lt)).mp hK_gap
          linarith
        have h2 := two_pow_m0_le_rpow_shell hθ_pos.le hm₀_le_θ hn_lo
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (le_trans (Nat.one_le_pow K 2 (by decide)) hn_lo)
        exact h2.trans (Real.rpow_le_rpow_of_exponent_le hn1 hθ_le)
    have hdens_sub : dyadicShellDensity E K ≤
        dyadicShellDensity (collatzExceptionalSetC c (fun _ => ((2 ^ m₀ : ℕ) : ℝ))) K := by
      unfold dyadicShellDensity
      exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
    have hlift := even_to_odd_fixed_floor_dyadic_lift_odd_c c m₀ K
      (((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 2))
      ((2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ))) (by positivity) (by positivity)
      (fun m hmK => odd_fixed_floor_checkpoint_hierarchy_odd_c hc hc3 (r + 1) K m₀ m
        hm₀_4096 hc_m₀ hmK (le_trans (Nat.mul_le_mul_left _ hmK) hguard))
    have hpref : 4 * ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 2) ≤ (2 : ℝ) ^ (δ_sh * (K : ℝ)) := by
      have hrew : 4 * ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 2) =
          (4 * ((2 ^ 15 : ℝ) ^ (r + 2))) * ((K + 1 : ℕ) : ℝ) ^ (2 * (r + 2)) := by
        rw [mul_pow, ← pow_mul]; ring
      rw [hrew]
      exact hK_abs K (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hK))
    have hexp_le : (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-2 * δ_sh * (K : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hm_lb : θ' * (K : ℝ) ≤ (m₀ : ℝ) := Nat.le_ceil _
      dsimp [δ_sh]; push_cast; linarith
    calc dyadicShellDensity E K
        ≤ 4 * ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 2) *
            (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := hdens_sub.trans hlift
      _ ≤ (2 : ℝ) ^ (δ_sh * (K : ℝ)) * (2 : ℝ) ^ (-2 * δ_sh * (K : ℝ)) :=
          mul_le_mul hpref hexp_le (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (-4 * δ_ε * (K : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; dsimp [δ_ε]; ring
  have hdec : HasDyadicShellDecay E := by
    rw [HasDyadicShellDecay, Metric.tendsto_atTop]; intro η hη
    have hl : Tendsto (fun K : ℕ => (2 : ℝ) ^ (-4 * δ_ε * (K : ℝ))) atTop (nhds 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ) ^ (-4 * δ_ε))
        (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
      exact h.congr fun K => by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hl η hη
    refine ⟨max K₀ K₁, fun K hK => ?_⟩
    have hnn : 0 ≤ dyadicShellDensity E K := by unfold dyadicShellDensity; positivity
    have h1 := hK₁ K (le_trans (le_max_right _ _) hK)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact (hshell K (le_trans (le_max_left _ _) hK)).trans_lt h1
  have hnat0 : HasNaturalDensityZero E := dyadic_shell_decay_implies_natural_density_zero E hdec
  have hnat1 : HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ (n : ℝ) ^ ε < (collatzOrbitMinC c n : ℝ))) := by
    unfold HasNatDensityOne; convert hnat0 using 2; ext n; simp [collatzExceptionalSetC]
  refine ⟨K₀, le_trans (le_max_right _ _) (le_max_left _ _), hshell, hdec, hnat0, hnat1, fun N hN => ?_⟩
  set L := Nat.log 2 N
  have hN_pos : 1 ≤ N := le_trans (Nat.one_le_pow _ _ (by decide)) hN
  have hL_ge : 2 * K₀ ≤ L := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hN
  have hN_lt : (N : ℝ) ≤ (2 : ℝ) ^ ((L + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have hN_rpow : (2 : ℝ) ^ (-δ_ε * ((L + 1 : ℕ) : ℝ)) ≤ (N : ℝ) ^ (-δ_ε) := by
    have h := Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hN_pos : (0 : ℝ) < (N : ℝ)) hN_lt
      (by linarith [hδ_ε_pos] : -δ_ε ≤ 0)
    rw [← Real.rpow_mul (by norm_num), mul_comm ((L + 1 : ℕ) : ℝ) (-δ_ε)] at h
    exact h
  have hq := quantitative_dyadic_shell_to_finite_natDensity_bound E K₀
    (fun K => (2 : ℝ) ^ (-4 * δ_ε * (K : ℝ)))
    (fun _ => by positivity)
    (fun K₁ K₂ _ hle => Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by have : (K₁ : ℝ) ≤ (K₂ : ℝ) := by exact_mod_cast hle
          nlinarith [hδ_ε_pos]))
    hshell N hN
  have hK0_4 : 4 ≤ K₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have ht1 : (2 : ℝ) ^ (-4 * δ_ε * ((L / 2 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-δ_ε * ((L + 1 : ℕ) : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hnat : L + 1 ≤ 4 * (L / 2) := by omega
    have hr : ((L + 1 : ℕ) : ℝ) ≤ 4 * ((L / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    nlinarith
  have ht2 : (1 / 2 : ℝ) ^ (L - L / 2) ≤ (2 : ℝ) ^ (-δ_ε * ((L + 1 : ℕ) : ℝ)) := by
    rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_neg (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hnat : L + 1 ≤ 4 * (L - L / 2) := by omega
    have hr : ((L + 1 : ℕ) : ℝ) ≤ 4 * ((L - L / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    nlinarith
  calc natDensity E N
      ≤ 2 * (2 : ℝ) ^ (-4 * δ_ε * ((L / 2 : ℕ) : ℝ)) + (1 / 2 : ℝ) ^ (L - L / 2) := hq
    _ ≤ 2 * (2 : ℝ) ^ (-δ_ε * ((L + 1 : ℕ) : ℝ)) + (2 : ℝ) ^ (-δ_ε * ((L + 1 : ℕ) : ℝ)) := by linarith
    _ ≤ 4 * (2 : ℝ) ^ (-δ_ε * ((L + 1 : ℕ) : ℝ)) := by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-δ_ε * ((L + 1 : ℕ) : ℝ))]
    _ ≤ 4 * (N : ℝ) ^ (-δ_ε) := by linarith

/-! ## 3. Tier 2: Odd-`c` Stretched-Exponential Rate for `exp((log n)^(63/64))` -/

private lemma four_le_two_pow_264 : 4 ≤ 2 ^ 264 :=
  calc 4 = 2 ^ 2 := by decide
    _ ≤ 2 ^ 264 := Nat.pow_le_pow_right (by decide) (by decide)

private lemma two_pow_264_le_cast {K : ℕ} (hK : 2 ^ 264 ≤ K) : (2 : ℝ) ^ (264 : ℝ) ≤ (K : ℝ) := by
  have h1 : ((2 ^ 264 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have h2 : ((2 ^ 264 : ℕ) : ℝ) = (2 : ℝ) ^ (264 : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) 264]; norm_num
  linarith

private lemma two_pow_neg_nat_eq_half_pow (k : ℕ) :
    (2 : ℝ) ^ (-(k : ℝ)) = (1 / 2 : ℝ) ^ k := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div, inv_pow]

private lemma rpow_264_prefactor_le_half_m0 (K : ℕ) (hK : 2 ^ 264 ≤ K) :
    let r : ℕ := Nat.log 2 K / 8 + 15
    let m₀ : ℕ := Nat.ceil ((9 / 10 : ℝ) ^ (r + 1) * (K : ℝ))
    4 * ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1) *
      (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) ≤
    (2 : ℝ) ^ (-((K : ℝ) ^ (3 / 4 : ℝ))) := by
  intro r m₀
  set v : ℕ := Nat.log 2 K
  have hK_posN : K ≠ 0 := by have := four_le_two_pow_264; omega
  have hv_ge : 264 ≤ v := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hK_posN).mpr hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  -- Lower bound (9/10)^(r+1) ≥ (1/32) * K^(-1/6) via (9/10)^6 > 1/2
  have h910_lb : (1 / 32 : ℝ) * (K : ℝ) ^ (-(1 / 6 : ℝ)) ≤ (9 / 10 : ℝ) ^ (r + 1) := by
    have h6 : (1 / 2 : ℝ) ^ (v / 6 + 5) ≤ (9 / 10 : ℝ) ^ (6 * (v / 6 + 5)) := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) nine_tenths_pow_six_gt_half.le (v / 6 + 5)
      rwa [← pow_mul] at h
    have hexp_le : r + 1 ≤ 6 * (v / 6 + 5) := by dsimp [r]; omega
    have h1 : (1 / 2 : ℝ) ^ (v / 6 + 5) ≤ (9 / 10 : ℝ) ^ (r + 1) :=
      h6.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_le)
    have h2 : (1 / 32 : ℝ) * (K : ℝ) ^ (-(1 / 6 : ℝ)) ≤ (1 / 2 : ℝ) ^ (v / 6 + 5) := by
      have hrw : (1 / 2 : ℝ) ^ (v / 6 + 5) = (1 / 32 : ℝ) * (2 : ℝ) ^ (-((v / 6 : ℕ) : ℝ)) := by
        rw [pow_add, show (1 / 2 : ℝ) ^ 5 = 1 / 32 by norm_num, mul_comm, two_pow_neg_nat_eq_half_pow]
      rw [hrw]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hKv : (2 : ℝ) ^ (v : ℝ) ≤ (K : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 hK_posN
      have hKr : (K : ℝ) ^ (-(1 / 6 : ℝ)) ≤ ((2 : ℝ) ^ (v : ℝ)) ^ (-(1 / 6 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hKv (by norm_num)
      rw [← Real.rpow_mul (by norm_num)] at hKr
      exact hKr.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have hr : 6 * ((v / 6 : ℕ) : ℝ) ≤ (v : ℝ) := by exact_mod_cast (by omega : 6 * (v / 6) ≤ v)
        linarith))
    exact h2.trans h1
  have hm0_lb : (1 / 32 : ℝ) * (K : ℝ) ^ (5 / 6 : ℝ) ≤ (m₀ : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right h910_lb hK_pos.le
    rw [mul_assoc, ← Real.rpow_add_one hK_pos.ne', show -(1 / 6 : ℝ) + 1 = 5 / 6 by norm_num] at h1
    exact h1.trans (Nat.le_ceil _)
  have hK12 : (2 : ℝ) ^ (22 : ℕ) ≤ (K : ℝ) ^ (1 / 12 : ℝ) := by
    have hp := Real.rpow_le_rpow (by positivity) (two_pow_264_le_cast hK) (by norm_num : (0 : ℝ) ≤ 1 / 12)
    rw [← Real.rpow_mul (by norm_num)] at hp
    have h22 : (2 : ℝ) ^ (22 : ℕ) ≤ (2 : ℝ) ^ ((264 : ℝ) * (1 / 12 : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) 22]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact h22.trans hp
  have hm0_div_ge : 2 * (K : ℝ) ^ (3 / 4 : ℝ) ≤ (m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ) := by
    have hsplit : (K : ℝ) ^ (5 / 6 : ℝ) = (K : ℝ) ^ (1 / 12 : ℝ) * (K : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hK_pos]; congr 1; norm_num
    rw [hsplit] at hm0_lb
    have hpos34 : 0 < (K : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hK_pos _
    have hcoef : (2 : ℝ) * ((2 ^ 16 : ℕ) : ℝ) * 32 ≤ (2 : ℝ) ^ (22 : ℕ) := by norm_num
    have hmul : (2 : ℝ) * ((2 ^ 16 : ℕ) : ℝ) * 32 * (K : ℝ) ^ (3 / 4 : ℝ) ≤
        (K : ℝ) ^ (1 / 12 : ℝ) * (K : ℝ) ^ (3 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right (hcoef.trans hK12) hpos34.le
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((2 ^ 16 : ℕ) : ℝ))]; linarith
  have hpref_le : 4 * ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1) ≤
      (2 : ℝ) ^ ((K : ℝ) ^ (3 / 4 : ℝ)) := by
    have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (v + 2) := by
      have h1 : K + 1 ≤ 2 ^ (v + 2) := by
        have hlt : K < 2 ^ (v + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) K
        have h2p : 2 ^ (v + 2) = 2 ^ (v + 1) + 2 ^ (v + 1) := by rw [pow_succ', two_mul]
        have hpos : 1 ≤ 2 ^ (v + 1) := Nat.one_le_two_pow
        exact le_trans (Nat.succ_le_of_lt hlt) (by rw [h2p]; exact Nat.le_add_right _ _)
      exact_mod_cast h1
    have hbase : (2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (15 + 2 * (v + 2)) := by
      rw [pow_add, mul_comm 2 (v + 2), pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hK1_le 2) (by positivity)
    have htot : 4 * ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1) ≤
        (2 : ℝ) ^ (2 + (15 + 2 * (v + 2)) * (r + 1)) := by
      have hpw := pow_le_pow_left₀ (by positivity) hbase (r + 1)
      rw [← pow_mul] at hpw
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, pow_add (2 : ℝ) 2]
      exact mul_le_mul_of_nonneg_left hpw (by positivity)
    have hexp_nat : ((2 + (15 + 2 * (v + 2)) * (r + 1) : ℕ) : ℝ) ≤ (K : ℝ) ^ (3 / 4 : ℝ) := by
      have hpoly : 2 + (15 + 2 * (v + 2)) * (r + 1) ≤ v ^ 2 := by
        have hr_le : 8 * (r + 1) ≤ v + 128 := by dsimp [r]; omega
        have hstep : 8 * (2 + (15 + 2 * (v + 2)) * (r + 1)) ≤ 16 + (19 + 2 * v) * (v + 128) := by
          have := Nat.mul_le_mul_left (19 + 2 * v) hr_le
          linarith
        have hquad : 16 + (19 + 2 * v) * (v + 128) ≤ 8 * v ^ 2 := by
          have h2448 : 2448 ≤ 10 * v := by omega
          have h285 : 285 * v ≤ 2 * (v * v) := by
            have h := Nat.mul_le_mul_right v (by omega : 285 ≤ 2 * v)
            linarith
          have hexp : 16 + (19 + 2 * v) * (v + 128) = 2 * (v * v) + 275 * v + 2448 := by ring
          have hvsq : v ^ 2 = v * v := pow_two v
          rw [hexp, hvsq]; omega
        omega
      have h2v34 : (2 : ℝ) ^ (3 * (v : ℝ) / 4) ≤ (K : ℝ) ^ (3 / 4 : ℝ) := by
        have hKv : (2 : ℝ) ^ (v : ℝ) ≤ (K : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 hK_posN
        have hp := Real.rpow_le_rpow (by positivity) hKv (by norm_num : (0 : ℝ) ≤ 3 / 4)
        rwa [← Real.rpow_mul (by norm_num), show (v : ℝ) * (3 / 4) = 3 * (v : ℝ) / 4 by ring] at hp
      have hsq_le : (v : ℝ) ^ 2 ≤ (2 : ℝ) ^ (3 * (v : ℝ) / 4) := by
        have h2 : ∀ m : ℕ, 9 ≤ m → (2 * m + 1) ^ 2 ≤ 2 ^ m := fun m hm => by
          induction m with
          | zero => omega
          | succ j ih =>
            by_cases hj : j < 9
            · have : j = 8 := by omega
              subst this; norm_num
            · have hih := ih (by omega)
              have hstep : (2 * (j + 1) + 1) ^ 2 ≤ 2 * (2 * j + 1) ^ 2 := by
                have h4 : 4 * j + 7 ≤ 4 * j * j := by
                  have h := Nat.mul_le_mul_right j (by omega : 5 ≤ 4 * j)
                  omega
                have h1 : (2 * (j + 1) + 1) ^ 2 = 4 * j * j + 12 * j + 9 := by ring
                have h2 : 2 * (2 * j + 1) ^ 2 = 2 * (4 * j * j) + 8 * j + 2 := by ring
                rw [h1, h2]; omega
              calc (2 * (j + 1) + 1) ^ 2 ≤ 2 * (2 * j + 1) ^ 2 := hstep
                _ ≤ 2 * 2 ^ j := Nat.mul_le_mul_left 2 hih
                _ = 2 ^ (j + 1) := by rw [pow_succ']
        have hv_sq_nat : v ^ 2 ≤ 2 ^ (v / 2) :=
          le_trans (Nat.pow_le_pow_left (by omega : v ≤ 2 * (v / 2) + 1) 2) (h2 (v / 2) (by omega))
        calc (v : ℝ) ^ 2 ≤ ((2 ^ (v / 2) : ℕ) : ℝ) := by exact_mod_cast hv_sq_nat
          _ = (2 : ℝ) ^ ((v / 2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
          _ ≤ (2 : ℝ) ^ (3 * (v : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
              have hr : 2 * ((v / 2 : ℕ) : ℝ) ≤ (v : ℝ) := by exact_mod_cast (by omega : 2 * (v / 2) ≤ v)
              linarith)
      exact (by exact_mod_cast hpoly : ((2 + (15 + 2 * (v + 2)) * (r + 1) : ℕ) : ℝ) ≤ (v : ℝ) ^ 2).trans
        (hsq_le.trans h2v34)
    exact htot.trans (by
      rw [← Real.rpow_natCast (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_nat)
  calc 4 * ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1) *
          (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ))
      ≤ (2 : ℝ) ^ ((K : ℝ) ^ (3 / 4 : ℝ)) * (2 : ℝ) ^ (-2 * (K : ℝ) ^ (3 / 4 : ℝ)) :=
        mul_le_mul hpref_le
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [neg_div]; linarith))
          (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (-((K : ℝ) ^ (3 / 4 : ℝ))) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring

/-- **Tier 2 (`unconditional_odd_c_subexp_63_64_explicit_stretched_finite_N_rate`, `0` Axioms):**
Explicit stretched-exponential dyadic-shell and finite-`N` natural-density rate for
`f(n) = exp((log n)^(63/64))` across every odd `c ≥ 1` with `3 ∤ c`. -/
theorem unconditional_odd_c_subexp_63_64_explicit_stretched_finite_N_rate
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    let f : ℕ → ℝ := fun n => Real.exp ((Real.log (n : ℝ)) ^ (63 / 64 : ℝ))
    let E := collatzExceptionalSetC c f
    ∃ K₀ : ℕ, 4 ≤ K₀ ∧
      (∀ K : ℕ, K₀ ≤ K → dyadicShellDensity E K ≤ (2 : ℝ) ^ (-((K : ℝ) ^ (3 / 4 : ℝ)))) ∧
      HasDyadicShellDecay E ∧
      HasNaturalDensityZero E ∧
      HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMinC c n : ℝ))) ∧
      (∀ N : ℕ, 2 ^ (2 * K₀) ≤ N →
        natDensity E N ≤ 3 * (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (3 / 4 : ℝ))) := by
  intro f E
  set m_req : ℕ := max 4096 (32 * (Nat.log 2 c + 5))
  set K₀ : ℕ := max (2 ^ 264) (m_req ^ 2)
  have hshell : ∀ K : ℕ, K₀ ≤ K → dyadicShellDensity E K ≤ (2 : ℝ) ^ (-((K : ℝ) ^ (3 / 4 : ℝ))) := by
    intro K hK
    have hK_264 : 2 ^ 264 ≤ K := le_trans (le_max_left _ _) hK
    have hK_req : m_req ^ 2 ≤ K := le_trans (le_max_right _ _) hK
    have hK_posN : K ≠ 0 := by have := four_le_two_pow_264; omega
    set v : ℕ := Nat.log 2 K
    set r : ℕ := v / 8 + 15
    set m₀ : ℕ := Nat.ceil ((9 / 10 : ℝ) ^ (r + 1) * (K : ℝ))
    have hm₀_ge_req : m_req ≤ m₀ := by
      have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
      have hsqrt_le : (m_req : ℝ) ≤ (K : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : ((m_req : ℝ) ^ 2) ^ (1 / 2 : ℝ) ≤ (K : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hK_req) (by norm_num)
        rwa [← Real.rpow_natCast (m_req : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg m_req),
          show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
      have h6 : (1 / 2 : ℝ) ^ (v / 6 + 5) ≤ (9 / 10 : ℝ) ^ (r + 1) :=
        (by have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) nine_tenths_pow_six_gt_half.le (v / 6 + 5)
            rwa [← pow_mul] at h : (1 / 2 : ℝ) ^ (v / 6 + 5) ≤ (9 / 10 : ℝ) ^ (6 * (v / 6 + 5))).trans
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [r]; omega))
      have hdiv_ge : (1 / 32 : ℝ) * (K : ℝ) ^ (5 / 6 : ℝ) ≤ (m₀ : ℝ) := by
        have hKv : (2 : ℝ) ^ (v : ℝ) ≤ (K : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 hK_posN
        have hKr : (K : ℝ) ^ (-(1 / 6 : ℝ)) ≤ (2 : ℝ) ^ (-((v / 6 : ℕ) : ℝ)) := by
          calc (K : ℝ) ^ (-(1 / 6 : ℝ)) ≤ ((2 : ℝ) ^ (v : ℝ)) ^ (-(1 / 6 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hKv (by norm_num)
            _ = (2 : ℝ) ^ (-(v : ℝ) / 6) := by rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
            _ ≤ (2 : ℝ) ^ (-((v / 6 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                have hr : 6 * ((v / 6 : ℕ) : ℝ) ≤ (v : ℝ) := by exact_mod_cast (by omega : 6 * (v / 6) ≤ v)
                linarith)
        have h1 : (1 / 32 : ℝ) * (K : ℝ) ^ (-(1 / 6 : ℝ)) ≤ (9 / 10 : ℝ) ^ (r + 1) := by
          refine (mul_le_mul_of_nonneg_left hKr (by norm_num)).trans ?_
          rw [show (1 / 32 : ℝ) * (2 : ℝ) ^ (-((v / 6 : ℕ) : ℝ)) = (1 / 2 : ℝ) ^ (v / 6 + 5) by
            rw [pow_add, show (1 / 2 : ℝ) ^ 5 = 1 / 32 by norm_num, mul_comm, two_pow_neg_nat_eq_half_pow]]
          exact h6
        have h2 := mul_le_mul_of_nonneg_right h1 hK_pos.le
        rw [mul_assoc, ← Real.rpow_add_one hK_pos.ne', show -(1 / 6 : ℝ) + 1 = 5 / 6 by norm_num] at h2
        exact h2.trans (Nat.le_ceil _)
      have hK13 : (32 : ℝ) ≤ (K : ℝ) ^ (1 / 3 : ℝ) := by
        have hp := Real.rpow_le_rpow (by positivity) (two_pow_264_le_cast hK_264) (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_mul (by norm_num)] at hp
        have h32 : (32 : ℝ) ≤ (2 : ℝ) ^ ((264 : ℝ) * (1 / 3 : ℝ)) := by
          rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) by norm_num]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        exact h32.trans hp
      have hsp : (K : ℝ) ^ (5 / 6 : ℝ) = (K : ℝ) ^ (1 / 3 : ℝ) * (K : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hK_pos]; congr 1; norm_num
      rw [hsp] at hdiv_ge
      have hmR : (m_req : ℝ) ≤ (m₀ : ℝ) := by
        have := mul_le_mul_of_nonneg_right hK13 (Real.rpow_nonneg hK_pos.le (1 / 2))
        linarith
      exact_mod_cast hmR
    have hm₀_4096 : 4096 ≤ m₀ := le_trans (le_max_left _ _) hm₀_ge_req
    have hc_m₀ : 16 * c ≤ 2 ^ (m₀ / 32) := by
      have hlog : Nat.log 2 c + 5 ≤ m₀ / 32 := by have := le_trans (le_max_right _ _) hm₀_ge_req; omega
      have hlt : c < 2 ^ (Nat.log 2 c + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) c
      calc 16 * c ≤ 2 ^ 4 * 2 ^ (Nat.log 2 c + 1) := Nat.mul_le_mul_left _ hlt.le
        _ = 2 ^ (Nat.log 2 c + 5) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ (m₀ / 32) := Nat.pow_le_pow_right (by decide) hlog
    have hguard : 9 ^ (r + 1) * K ≤ 10 ^ (r + 1) * m₀ := by
      have hm_lb : (9 / 10 : ℝ) ^ (r + 1) * (K : ℝ) ≤ (m₀ : ℝ) := Nat.le_ceil _
      have hr' : ((9 ^ (r + 1) : ℕ) : ℝ) * (K : ℝ) ≤ ((10 ^ (r + 1) : ℕ) : ℝ) * (m₀ : ℝ) := by
        rw [div_pow] at hm_lb
        have hpos10 : (0 : ℝ) < (10 : ℝ) ^ (r + 1) := by positivity
        have hm := mul_le_mul_of_nonneg_left hm_lb hpos10.le
        rw [← mul_assoc, mul_div_cancel₀ _ hpos10.ne'] at hm
        push_cast; linarith
      exact_mod_cast hr'
    have hsub := odd_c_shell_subset_fixed_floor (c := c) (m₀ := m₀) (K := K) (f := f)
      fun n hn_lo _ => by
        have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
        have h7 : (9 / 10 : ℝ) ^ (r + 1) ≤ (1 / 2 : ℝ) ^ ((v + 1) / 64 + 2) := by
          have : 7 * ((v + 1) / 64 + 2) ≤ r + 1 := by dsimp [r]; omega
          exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) this).trans
            (by rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) nine_tenths_pow_seven_lt_half.le _)
        have h2v_bd : (1 / 2 : ℝ) ^ ((v + 1) / 64 + 2) ≤ (1 / 2 : ℝ) * (K : ℝ) ^ (-(1 / 64 : ℝ)) := by
          have hK_lt : (K : ℝ) ≤ (2 : ℝ) ^ ((v + 1 : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]; exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) K).le
          have hKr : ((2 : ℝ) ^ ((v + 1 : ℕ) : ℝ)) ^ (-(1 / 64 : ℝ)) ≤ (K : ℝ) ^ (-(1 / 64 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hK_pos hK_lt (by norm_num)
          rw [← Real.rpow_mul (by norm_num)] at hKr
          have h1 : (1 / 2 : ℝ) ^ ((v + 1) / 64 + 2) =
              (1 / 2 : ℝ) * (2 : ℝ) ^ (-(((v + 1) / 64 + 1 : ℕ) : ℝ)) := by
            rw [show (v + 1) / 64 + 2 = ((v + 1) / 64 + 1) + 1 by omega, pow_succ, two_pow_neg_nat_eq_half_pow]
            ring
          rw [h1]
          have hle_exp : -(((v + 1) / 64 + 1 : ℕ) : ℝ) ≤ ((v + 1 : ℕ) : ℝ) * (-(1 / 64 : ℝ)) := by
            have hn : v + 1 ≤ 64 * ((v + 1) / 64 + 1) := by omega
            have hr : ((v + 1 : ℕ) : ℝ) ≤ 64 * (((v + 1) / 64 + 1 : ℕ) : ℝ) := by exact_mod_cast hn
            linarith
          exact mul_le_mul_of_nonneg_left
            ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hle_exp).trans hKr) (by norm_num)
        have hm₀_ub : (m₀ : ℝ) * Real.log 2 ≤ (Real.log (n : ℝ)) ^ (63 / 64 : ℝ) := by
          have hceil : (m₀ : ℝ) ≤ (9 / 10 : ℝ) ^ (r + 1) * (K : ℝ) + 1 :=
            (Nat.ceil_lt_add_one (by positivity)).le
          have hK_63 : (1 / 2 : ℝ) * (K : ℝ) ^ (-(1 / 64 : ℝ)) * (K : ℝ) = (1 / 2 : ℝ) * (K : ℝ) ^ (63 / 64 : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add_one hK_pos.ne']; congr 2; norm_num
          have h1 : (m₀ : ℝ) ≤ (3 / 4 : ℝ) * (K : ℝ) ^ (63 / 64 : ℝ) := by
            have hK63_ge4 : (4 : ℝ) ≤ (K : ℝ) ^ (63 / 64 : ℝ) := by
              have hp := Real.rpow_le_rpow (by positivity) (two_pow_264_le_cast hK_264) (by norm_num : (0 : ℝ) ≤ 63 / 64)
              rw [← Real.rpow_mul (by norm_num)] at hp
              have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ ((264 : ℝ) * (63 / 64 : ℝ)) := by
                rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num]
                exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              exact h4.trans hp
            have hmul := mul_le_mul_of_nonneg_right (h7.trans h2v_bd) hK_pos.le
            linarith
          have hl2_lt1 : Real.log 2 < 1 := real_log_two_lt_one
          have hl2_gt : (1 / 2 : ℝ) < Real.log 2 := real_log_two_ge_half
          have hlog2_63 : (3 / 4 : ℝ) * Real.log 2 ≤ (Real.log 2) ^ (63 / 64 : ℝ) := by
            have : Real.log 2 ≤ (Real.log 2) ^ (63 / 64 : ℝ) := by
              conv_lhs => rw [← Real.rpow_one (Real.log 2)]
              exact Real.rpow_le_rpow_of_exponent_ge (by linarith) hl2_lt1.le (by norm_num)
            linarith
          have hlogn : (K : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
            have := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ K) (by exact_mod_cast hn_lo : (2 : ℝ) ^ K ≤ (n : ℝ))
            rwa [Real.log_pow] at this
          calc (m₀ : ℝ) * Real.log 2
              ≤ (3 / 4 : ℝ) * Real.log 2 * (K : ℝ) ^ (63 / 64 : ℝ) := by
                have := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ Real.log 2); linarith
            _ ≤ (Real.log 2) ^ (63 / 64 : ℝ) * (K : ℝ) ^ (63 / 64 : ℝ) :=
                mul_le_mul_of_nonneg_right hlog2_63 (by positivity)
            _ = ((K : ℝ) * Real.log 2) ^ (63 / 64 : ℝ) := by
                rw [mul_comm, ← Real.mul_rpow (by positivity) (by linarith)]
            _ ≤ (Real.log (n : ℝ)) ^ (63 / 64 : ℝ) :=
                Real.rpow_le_rpow (by positivity) hlogn (by norm_num)
        calc ((2 ^ m₀ : ℕ) : ℝ) = Real.exp ((m₀ : ℝ) * Real.log 2) := by
              rw [show ((2 ^ m₀ : ℕ) : ℝ) = (2 : ℝ) ^ (m₀ : ℕ) by push_cast; rfl,
                ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
          _ ≤ f n := Real.exp_le_exp.mpr hm₀_ub
    have hdens_sub : dyadicShellDensity E K ≤
        dyadicShellDensity (collatzExceptionalSetC c (fun _ => ((2 ^ m₀ : ℕ) : ℝ))) K := by
      unfold dyadicShellDensity
      exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
    have hlift := even_to_odd_fixed_floor_dyadic_lift_odd_c c m₀ K
      (((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1))
      ((2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ))) (by positivity) (by positivity)
      (fun m hmK => odd_fixed_floor_checkpoint_hierarchy_odd_c hc hc3 r K m₀ m
        hm₀_4096 hc_m₀ hmK (le_trans (Nat.mul_le_mul_left _ hmK) hguard))
    exact (hdens_sub.trans hlift).trans (rpow_264_prefactor_le_half_m0 K hK_264)
  have hdec : HasDyadicShellDecay E := by
    rw [HasDyadicShellDecay, Metric.tendsto_atTop]; intro η hη
    have hl : Tendsto (fun K : ℕ => (2 : ℝ) ^ (-((K : ℝ) ^ (3 / 4 : ℝ)))) atTop (nhds 0) := by
      have hp : Tendsto (fun K : ℕ => (K : ℝ) ^ (3 / 4 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop
      have he : Tendsto (fun x : ℝ => Real.exp (-(Real.log 2) * x)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]) tendsto_id)
      exact (he.comp hp).congr fun K => by
        dsimp only [Function.comp_apply]
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hl η hη
    refine ⟨max K₀ K₁, fun K hK => ?_⟩
    have hnn : 0 ≤ dyadicShellDensity E K := by unfold dyadicShellDensity; positivity
    have h1 := hK₁ K (le_trans (le_max_right _ _) hK)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact (hshell K (le_trans (le_max_left _ _) hK)).trans_lt h1
  have hnat0 : HasNaturalDensityZero E := dyadic_shell_decay_implies_natural_density_zero E hdec
  have hnat1 : HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMinC c n : ℝ))) := by
    unfold HasNatDensityOne; convert hnat0 using 2; ext n; simp [collatzExceptionalSetC]
  refine ⟨K₀, le_trans four_le_two_pow_264 (le_max_left _ _), hshell, hdec, hnat0, hnat1, fun N hN => ?_⟩
  set L := Nat.log 2 N
  have hL_ge : 2 * K₀ ≤ L := (Nat.le_log_iff_pow_le (by decide : 1 < 2)
    (ne_of_gt (lt_of_lt_of_le (Nat.pow_pos (by decide)) hN))).mpr hN
  have hq := quantitative_dyadic_shell_to_finite_natDensity_bound E K₀
    (fun K => (2 : ℝ) ^ (-((K : ℝ) ^ (3 / 4 : ℝ))))
    (fun _ => by positivity)
    (fun K₁ K₂ _ hle => Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (neg_le_neg (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hle) (by norm_num))))
    hshell N hN
  have ht2 : (1 / 2 : ℝ) ^ (L - L / 2) ≤ (2 : ℝ) ^ (-(((L / 2 : ℕ) : ℝ) ^ (3 / 4 : ℝ))) := by
    rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_neg (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ?_)
    have hle1 : ((L / 2 : ℕ) : ℝ) ^ (3 / 4 : ℝ) ≤ ((L / 2 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((L / 2 : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ L / 2 by
          have : 4 ≤ K₀ := le_trans four_le_two_pow_264 (le_max_left _ _)
          omega)
      conv_rhs => rw [← Real.rpow_one ((L / 2 : ℕ) : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    exact hle1.trans (by exact_mod_cast (show L / 2 ≤ L - L / 2 by omega))
  linarith

/-! ## 4. Principal Declaration `#240` (`0` Axioms, Honest Scope) -/

/-- **Principal Declaration `#240` (`0` Axioms):**
Unified 3-tier explicit finite-`N` natural-density rate family across every odd `c ≥ 1` with
`3 ∤ c`: (1) polynomial power-saving rate for `n ^ ε`, (2) stretched-exponential rate for
`exp((log n)^(63/64))`, (3) sharp ergodic stopping-time quasi-polylogarithmic rate from `#238`,
with explicit `3x + 5` witnesses and `collatz_conjecture_closed = false`. -/
theorem odd_c_unified_finite_N_natural_density_rate_family_core :
    (∀ ε : ℝ, 0 < ε → ∃ δ_ε : ℝ, 0 < δ_ε ∧ δ_ε < 1 / 4 ∧ ∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      let E := collatzExceptionalSetC c (fun n : ℕ => (n : ℝ) ^ ε)
      ∃ K₀ : ℕ, 4 ≤ K₀ ∧
        (∀ K : ℕ, K₀ ≤ K → dyadicShellDensity E K ≤ (2 : ℝ) ^ (-4 * δ_ε * (K : ℝ))) ∧
        HasDyadicShellDecay E ∧
        HasNaturalDensityZero E ∧
        HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ (n : ℝ) ^ ε < (collatzOrbitMinC c n : ℝ))) ∧
        (∀ N : ℕ, 2 ^ (2 * K₀) ≤ N → natDensity E N ≤ 4 * (N : ℝ) ^ (-δ_ε))) ∧
    (∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      let f : ℕ → ℝ := fun n => Real.exp ((Real.log (n : ℝ)) ^ (63 / 64 : ℝ))
      let E := collatzExceptionalSetC c f
      ∃ K₀ : ℕ, 4 ≤ K₀ ∧
        (∀ K : ℕ, K₀ ≤ K → dyadicShellDensity E K ≤ (2 : ℝ) ^ (-((K : ℝ) ^ (3 / 4 : ℝ)))) ∧
        HasDyadicShellDecay E ∧
        HasNaturalDensityZero E ∧
        HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMinC c n : ℝ))) ∧
        (∀ N : ℕ, 2 ^ (2 * K₀) ≤ N →
          natDensity E N ≤ 3 * (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (3 / 4 : ℝ)))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, 0 < C_ε ∧ ∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      let f_ε : ℕ → ℝ := fun n => Real.exp (C_ε * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))
      let τ_ε : ℕ → ℕ := fun n =>
        Nat.floor ((2 / (2 - Real.log 3 / Real.log 2) + ε) * (Nat.log 2 n : ℝ))
      let E_ε : Set ℕ := {n : ℕ | 1 ≤ n ∧
        ∀ t ≤ τ_ε n, f_ε n < ((Nat.iterate (collatzShortcutC c) t n : ℕ) : ℝ)}
      let K₀ := oddCMinShell c
      (∀ K : ℕ, K₀ ≤ K →
        dyadicShellDensity E_ε K ≤ (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ))) ∧
      HasDyadicShellDecay E_ε ∧
      HasNaturalDensityZero E_ε ∧
      HasNatDensityOne (fun n => ¬ (1 ≤ n ∧
        ∀ t ≤ τ_ε n, f_ε n < ((Nat.iterate (collatzShortcutC c) t n : ℕ) : ℝ))) ∧
      (∀ N : ℕ, max (2 ^ 128) (2 ^ (2 * K₀)) ≤ N →
        natDensity E_ε N ≤ 3 * (2 : ℝ) ^ (-(((Nat.log 2 (Nat.log 2 N)) ^ 2 : ℕ) : ℝ)))) ∧
    ((collatzShortcutC 5)^[3] 1 = 1 ∧ (collatzShortcutC 5)^[5] 19 = 19) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨unconditional_odd_c_power_eps_explicit_poly_finite_N_rate,
   fun _ hc hc3 => unconditional_odd_c_subexp_63_64_explicit_stretched_finite_N_rate hc hc3,
   unconditional_odd_c_exact_ergodic_stopping_upper_bound,
   by decide,
   ⟨false, rfl⟩⟩

end PostTaoBridge.OddCUnifiedFiniteNRateFamilyCore

/- APAF Bioinformatics | OddCUnifiedFiniteNRateFamilyCore.lean | Approved | 2026-12-24 -/
