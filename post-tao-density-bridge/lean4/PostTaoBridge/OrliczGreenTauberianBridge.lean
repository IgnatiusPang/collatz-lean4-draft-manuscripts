/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.SubcriticalLpGreenTauberianBridge

/-!
# Campaign 15 Phase 2B.1: `L log L` Orlicz Green Tauberian Bridge & Superpolynomial Upgrade

Formalises the zero-loss de la Vallée-Poussin `L log L` (`Ψ(u) = u * log(1 + u)`) Green Tauberian
bridge for arbitrary (not necessarily monotone) diverging thresholds `f(n) → ∞` and the
`K^(-ω(1))` superpolynomial logarithmic-density upgrade under logarithmic Orlicz growth:

1. **`monoNatEnvelope_monotone_and_exceptional_subset`:**
   Constructs the `ℕ`-valued monotone lower envelope `monoNatEnvelope f` (`Monotone`,
   `collatzExceptionalSet f ⊆ collatzExceptionalSet (monoNatEnvelope f)`, and preserves
   `Filter.Tendsto · Filter.atTop Filter.atTop`).
2. **`orlicz_ulogu_tail_and_arbitrary_threshold_tauberian_bridge`:**
   - Proves `syrGreenUITail K N A W M ≤ syrGreenOrliczMoment K N A W / log(1 + M)` for all `M > 0`;
   - Upgrades uniform `syrGreenOrliczMoment ≤ C` to `HasDyadicShellDecay`, `HasNaturalDensityZero`,
     and `HasNatDensityOne` for **every** diverging `f : ℕ → ℝ`;
   - Upgrades logarithmic `syrGreenOrliczMoment ≤ C * log K + C₀` + superpolynomial `K^(-ω(1))`
     logarithmic density decay directly to `HasNatDensityOne` via `M_m = m^B`.
-/

namespace PostTaoBridge.OrliczGreenTauberianBridge

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.SubcriticalLpGreenTauberianBridge

/-! ## 1. Orlicz `L log L` Green Moment & Monotone Natural Envelope -/

/-- Weighted `L log L` Orlicz Green moment `∑_{1 ≤ y ≤ N} g(y) * log(1 + g(y)) / (y * logNorm N)`. -/
noncomputable def syrGreenOrliczMoment (K N : ℕ) (A W : Finset ℕ) : ℝ :=
  ∑ y ∈ Finset.Icc 1 N,
    (syrGreenRN K N A W y * Real.log (1 + syrGreenRN K N A W y)) / ((y : ℝ) * logNorm N)

/-- Integer-valued monotone lower envelope `inf_{k ≥ n} ⌊max 0 (f k)⌋₊` cast to `ℝ`. -/
noncomputable def monoNatEnvelope (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  Nat.cast (sInf {b : ℕ | ∃ k ≥ n, Nat.floor (max 0 (f k)) = b})

private lemma orlicz_logNorm_pos {N : ℕ} (hN : 1 ≤ N) : 0 < logNorm N := by
  unfold logNorm
  have h1 : 1 ∈ Finset.Ico 1 (N + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hle : (1 : ℝ) ≤ ∑ n ∈ Finset.Ico 1 (N + 1), (1 : ℝ) / (n : ℝ) := by
    simpa using Finset.single_le_sum (f := fun n : ℕ => (1 : ℝ) / (n : ℝ))
      (fun _ _ => by positivity) h1
  linarith

private lemma orlicz_rn_nonneg (K N : ℕ) (A W : Finset ℕ) (y : ℕ) :
    0 ≤ syrGreenRN K N A W y := by
  unfold syrGreenRN
  split_ifs with h
  · exact le_rfl
  · have hN_nn : 0 ≤ logNorm N := by
      unfold logNorm; exact Finset.sum_nonneg fun _ _ => by positivity
    positivity

private lemma syrGreenUITail_le_orlicz_div_log (K N : ℕ) (A W : Finset ℕ) {M : ℝ} (hM : 0 < M) :
    syrGreenUITail K N A W M ≤ syrGreenOrliczMoment K N A W / Real.log (1 + M) := by
  have hlogM_pos : 0 < Real.log (1 + M) := Real.log_pos (by linarith)
  by_cases hN : 1 ≤ N
  · have hLN_pos : 0 < logNorm N := orlicz_logNorm_pos hN
    have hterm : ∀ y ∈ (Finset.Icc 1 N).filter (fun y => M < syrGreenRN K N A W y),
        Real.log (1 + M) * (syrGreenRN K N A W y / ((y : ℝ) * logNorm N)) ≤
          (syrGreenRN K N A W y * Real.log (1 + syrGreenRN K N A W y)) / ((y : ℝ) * logNorm N) := by
      intro y hy
      rw [Finset.mem_filter, Finset.mem_Icc] at hy
      have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy.1.1
      have hg_pos : 0 < syrGreenRN K N A W y := lt_trans hM hy.2
      have hlog_le : Real.log (1 + M) ≤ Real.log (1 + syrGreenRN K N A W y) :=
        Real.log_le_log (by linarith) (by linarith [hy.2])
      have hnum : Real.log (1 + M) * syrGreenRN K N A W y ≤
          syrGreenRN K N A W y * Real.log (1 + syrGreenRN K N A W y) := by
        calc Real.log (1 + M) * syrGreenRN K N A W y
            = syrGreenRN K N A W y * Real.log (1 + M) := mul_comm _ _
          _ ≤ syrGreenRN K N A W y * Real.log (1 + syrGreenRN K N A W y) :=
              mul_le_mul_of_nonneg_left hlog_le hg_pos.le
      calc Real.log (1 + M) * (syrGreenRN K N A W y / ((y : ℝ) * logNorm N))
          = (Real.log (1 + M) * syrGreenRN K N A W y) / ((y : ℝ) * logNorm N) := by ring
        _ ≤ (syrGreenRN K N A W y * Real.log (1 + syrGreenRN K N A W y)) / ((y : ℝ) * logNorm N) :=
            div_le_div_of_nonneg_right hnum (mul_pos hy_pos hLN_pos).le
    have hsum_filt :
        Real.log (1 + M) * syrGreenUITail K N A W M ≤
          ∑ y ∈ (Finset.Icc 1 N).filter (fun y => M < syrGreenRN K N A W y),
            (syrGreenRN K N A W y * Real.log (1 + syrGreenRN K N A W y)) / ((y : ℝ) * logNorm N) := by
      unfold syrGreenUITail
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have hsub :
        ∑ y ∈ (Finset.Icc 1 N).filter (fun y => M < syrGreenRN K N A W y),
          (syrGreenRN K N A W y * Real.log (1 + syrGreenRN K N A W y)) / ((y : ℝ) * logNorm N) ≤
          syrGreenOrliczMoment K N A W := by
      unfold syrGreenOrliczMoment
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ => ?_
      have hg_nn := orlicz_rn_nonneg K N A W y
      have hlog_nn : 0 ≤ Real.log (1 + syrGreenRN K N A W y) := Real.log_nonneg (by linarith)
      exact div_nonneg (mul_nonneg hg_nn hlog_nn) (by positivity)
    exact (le_div_iff₀ hlogM_pos).mpr (by rw [mul_comm]; exact hsum_filt.trans hsub)
  · have hN0 : N = 0 := by omega
    subst hN0
    unfold syrGreenUITail syrGreenOrliczMoment
    simp

/-- **Principal Declaration 1 (`monoNatEnvelope_monotone_and_exceptional_subset`):**
For any threshold `f : ℕ → ℝ`, `monoNatEnvelope f` is `Monotone`, satisfies
`collatzExceptionalSet f ⊆ collatzExceptionalSet (monoNatEnvelope f)`, and tends to `+∞`
whenever `f` tends to `+∞`. -/
theorem monoNatEnvelope_monotone_and_exceptional_subset (f : ℕ → ℝ) :
    Monotone (monoNatEnvelope f) ∧
      collatzExceptionalSet f ⊆ collatzExceptionalSet (monoNatEnvelope f) ∧
      (Filter.Tendsto f Filter.atTop Filter.atTop →
        Filter.Tendsto (monoNatEnvelope f) Filter.atTop Filter.atTop) := by
  let S : ℕ → Set ℕ := fun n => {b : ℕ | ∃ k ≥ n, Nat.floor (max 0 (f k)) = b}
  have hne : ∀ n : ℕ, (S n).Nonempty := fun n => ⟨Nat.floor (max 0 (f n)), n, le_rfl, rfl⟩
  have hmono : Monotone (monoNatEnvelope f) := by
    intro n₁ n₂ hn
    unfold monoNatEnvelope
    have hmem2 : sInf (S n₂) ∈ S n₂ := Nat.sInf_mem (hne n₂)
    rcases hmem2 with ⟨k, hk, hfk⟩
    have hmem1 : sInf (S n₂) ∈ S n₁ := ⟨k, le_trans hn hk, hfk⟩
    exact_mod_cast Nat.sInf_le hmem1
  have hsub : collatzExceptionalSet f ⊆ collatzExceptionalSet (monoNatEnvelope f) := by
    intro n hn
    rcases hn with ⟨hn1, hfn_lt⟩
    refine ⟨hn1, ?_⟩
    unfold monoNatEnvelope
    have hle_self : sInf (S n) ≤ Nat.floor (max 0 (f n)) := Nat.sInf_le ⟨n, le_rfl, rfl⟩
    have hle_R : ((sInf (S n) : ℕ) : ℝ) ≤ (Nat.floor (max 0 (f n)) : ℝ) := by exact_mod_cast hle_self
    have hfl_le : (Nat.floor (max 0 (f n)) : ℝ) ≤ max 0 (f n) :=
      Nat.floor_le (le_max_left 0 (f n))
    have hmin_ge1 : (1 : ℝ) ≤ (collatzOrbitMin n : ℝ) := by
      have hne_orb : {m : ℕ | ∃ t : ℕ, Nat.iterate collatzShortcut t n = m}.Nonempty := ⟨n, 0, rfl⟩
      obtain ⟨t₀, ht₀⟩ : collatzOrbitMin n ∈ {m : ℕ | ∃ t : ℕ, Nat.iterate collatzShortcut t n = m} :=
        Nat.sInf_mem hne_orb
      have hpos : ∀ (t m : ℕ), 1 ≤ m → 1 ≤ Nat.iterate collatzShortcut t m := by
        intro t
        induction t with
        | zero => intro m hm; simpa using hm
        | succ u ih =>
          intro m hm
          rw [Function.iterate_succ_apply]
          have hst : 1 ≤ collatzShortcut m := by unfold collatzShortcut; split_ifs <;> omega
          exact ih (collatzShortcut m) hst
      have h1 : 1 ≤ collatzOrbitMin n := ht₀ ▸ hpos t₀ n hn1
      exact_mod_cast h1
    rcases le_or_gt (f n) 0 with hneg | hpos_f
    · have hm0 : max 0 (f n) = 0 := max_eq_left hneg
      linarith
    · have hm_f : max 0 (f n) = f n := max_eq_right hpos_f.le
      linarith
  refine ⟨hmono, hsub, fun hf => ?_⟩
  rw [Filter.tendsto_atTop_atTop] at hf ⊢
  intro B
  obtain ⟨N₀, hN₀⟩ := hf (max B 0 + 1)
  refine ⟨N₀, fun n hn => ?_⟩
  unfold monoNatEnvelope
  obtain ⟨k, hk_ge, hfk_eq⟩ : sInf (S n) ∈ S n := Nat.sInf_mem (hne n)
  rw [← hfk_eq]
  have hfk_ge : max B 0 + 1 ≤ f k := hN₀ k (le_trans hn hk_ge)
  have hmax_ge : max B 0 + 1 ≤ max 0 (f k) := le_trans hfk_ge (le_max_right 0 (f k))
  have hlt_succ : max 0 (f k) < (Nat.floor (max 0 (f k)) : ℝ) + 1 :=
    Nat.lt_floor_add_one (max 0 (f k))
  have hB_le : B ≤ max B 0 := le_max_left B 0
  linarith

private lemma subset_decay_and_nat_density {E₁ E₂ : Set ℕ} (hsub : E₁ ⊆ E₂)
    (hdec : HasDyadicShellDecay E₂) :
    HasDyadicShellDecay E₁ ∧ HasNaturalDensityZero E₁ := by
  have hdec1 : HasDyadicShellDecay E₁ := by
    unfold HasDyadicShellDecay at hdec ⊢
    refine squeeze_zero (fun k => by unfold dyadicShellDensity; positivity) (fun k => ?_) hdec
    unfold dyadicShellDensity dyadicShell
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Finset.card_le_card (fun x hx => by
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hsub hx.2⟩)
  exact ⟨hdec1, dyadic_shell_decay_implies_natural_density_zero E₁ hdec1⟩

/-- **Principal Declaration 2 (`orlicz_ulogu_tail_and_arbitrary_threshold_tauberian_bridge`):**
1. Universal Orlicz UI tail bound `syrGreenUITail ≤ syrGreenOrliczMoment / log(1 + M)` (`0 < M`).
2. Uniform `L log L` Orlicz boundedness upgrades `HasLogDensityZero (collatzExceptionalSet (monoNatEnvelope f))`
   to `HasDyadicShellDecay`, `HasNaturalDensityZero`, and `HasNatDensityOne` for **every** `f : ℕ → ℝ`.
3. Even under logarithmic Orlicz growth `syrGreenOrliczMoment ≤ C * log K + C₀`, superpolynomial
   `K^(-ω(1))` decay of `logDensityAt (collatzExceptionalSet (monoNatEnvelope f)) (2^(K+1) - 1)`
   upgrades directly to `HasDyadicShellDecay`, `HasNaturalDensityZero`, and `HasNatDensityOne`. -/
theorem orlicz_ulogu_tail_and_arbitrary_threshold_tauberian_bridge :
    (∀ (K N : ℕ) (A W : Finset ℕ) (M : ℝ), 0 < M →
      syrGreenUITail K N A W M ≤ syrGreenOrliczMoment K N A W / Real.log (1 + M)) ∧
    (∀ (f : ℕ → ℝ) (A W : ℕ → Finset ℕ) (C : ℝ) (K₀ : ℕ),
      0 ≤ C →
      (∀ K : ℕ, 1 ≤ K → (W K).Nonempty ∧ A K ⊆ oddDyadicShell (K + 1) ∧
        ∀ x ∈ A K, ∀ s ∈ W K, Nat.iterate syrOddStep s x ≤ x) →
      Filter.Tendsto (fun K : ℕ => ((oddDyadicShell (K + 1) \ A K).card : ℝ) / (2 : ℝ) ^ K)
        Filter.atTop (nhds 0) →
      (∀ K ≥ K₀, syrGreenOrliczMoment K (2 ^ (K + 1) - 1) (A K) (W K) ≤ C) →
      HasLogDensityZero (collatzExceptionalSet (monoNatEnvelope f)) →
      HasDyadicShellDecay (collatzExceptionalSet f) ∧
        HasNaturalDensityZero (collatzExceptionalSet f) ∧
        HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMin n : ℝ)))) ∧
    (∀ (f : ℕ → ℝ) (A W : ℕ → Finset ℕ) (C C₀ : ℝ) (K₀ : ℕ),
      0 ≤ C → 0 ≤ C₀ →
      (∀ K : ℕ, 1 ≤ K → (W K).Nonempty ∧ A K ⊆ oddDyadicShell (K + 1) ∧
        ∀ x ∈ A K, ∀ s ∈ W K, Nat.iterate syrOddStep s x ≤ x) →
      Filter.Tendsto (fun K : ℕ => ((oddDyadicShell (K + 1) \ A K).card : ℝ) / (2 : ℝ) ^ K)
        Filter.atTop (nhds 0) →
      (∀ K ≥ K₀, syrGreenOrliczMoment K (2 ^ (K + 1) - 1) (A K) (W K) ≤
        C * Real.log (K : ℝ) + C₀) →
      (∀ B : ℕ, Filter.Tendsto
        (fun K : ℕ => ((K : ℝ) ^ B) *
          logDensityAt (collatzExceptionalSet (monoNatEnvelope f)) (2 ^ (K + 1) - 1))
        Filter.atTop (nhds 0)) →
      HasDyadicShellDecay (collatzExceptionalSet f) ∧
        HasNaturalDensityZero (collatzExceptionalSet f) ∧
        HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMin n : ℝ)))) := by
  refine ⟨fun K N A W M hM => syrGreenUITail_le_orlicz_div_log K N A W hM, ?_, ?_⟩
  · intro f A W C K₀ hC hAW hrem hOrl hlog0
    obtain ⟨hmono_env, hsub_env, _⟩ := monoNatEnvelope_monotone_and_exceptional_subset f
    have hUI : ∀ ε > 0, ∃ M > 0, ∃ K₁ : ℕ, ∀ K ≥ K₁,
        syrGreenUITail K (2 ^ (K + 1) - 1) (A K) (W K) M ≤ ε := by
      intro ε hε
      set M := Real.exp ((C + 1) / ε)
      have hM_pos : 0 < M := Real.exp_pos _
      refine ⟨M, hM_pos, max K₀ 1, fun K hK => ?_⟩
      have hK0 : K₀ ≤ K := le_trans (le_max_left _ _) hK
      have hlog_ge : (C + 1) / ε ≤ Real.log (1 + M) := by
        have hlt : M < 1 + M := by linarith
        have hle := Real.log_le_log hM_pos hlt.le
        rwa [Real.log_exp] at hle
      have hlog_pos : 0 < Real.log (1 + M) := lt_of_lt_of_le (by positivity) hlog_ge
      have htail := syrGreenUITail_le_orlicz_div_log K (2 ^ (K + 1) - 1) (A K) (W K) hM_pos
      have horl_K := hOrl K hK0
      have hdiv_le : C / Real.log (1 + M) ≤ ε := by
        rw [div_le_iff₀ hlog_pos]
        have hmul : C + 1 ≤ Real.log (1 + M) * ε := (div_le_iff₀ hε).mp hlog_ge
        linarith
      exact htail.trans ((div_le_div_of_nonneg_right horl_K hlog_pos.le).trans hdiv_le)
    have hmain := (green_uniform_integrability_upgrades_log_density_to_nat_density_one
      (monoNatEnvelope f) hmono_env).2 A W hAW hrem hUI hlog0
    obtain ⟨hdec_f, hnat0_f⟩ := subset_decay_and_nat_density hsub_env hmain.1
    have hnat1_f : HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMin n : ℝ))) := by
      have hP_eq : {n : ℕ | ¬ ¬ (1 ≤ n ∧ f n < (collatzOrbitMin n : ℝ))} = collatzExceptionalSet f := by
        ext n; simp [collatzExceptionalSet]
      unfold HasNatDensityOne; rwa [hP_eq]
    exact ⟨hdec_f, hnat0_f, hnat1_f⟩
  · intro f A W C C₀ K₀ hC hC₀ hAW hrem hOrl hsuper
    obtain ⟨hmono_env, hsub_env, _⟩ := monoNatEnvelope_monotone_and_exceptional_subset f
    set f_env := monoNatEnvelope f
    set E_env := collatzExceptionalSet f_env
    have hdec_env : HasDyadicShellDecay E_env := by
      have hodd_decay : Filter.Tendsto
          (fun m : ℕ => (((oddDyadicShell (m + 1)).filter (· ∈ E_env)).card : ℝ) / (2 : ℝ) ^ m)
          Filter.atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        set B : ℕ := Nat.ceil ((6 * (C + C₀ + 1)) / δ) + 1
        have hB_gt : (6 * (C + C₀ + 1)) / δ < (B : ℝ) := by
          have h1 : (6 * (C + C₀ + 1)) / δ ≤ (Nat.ceil ((6 * (C + C₀ + 1)) / δ) : ℝ) :=
            Nat.le_ceil _
          dsimp [B]; push_cast; linarith
        have hsup_B := hsuper B
        rw [Metric.tendsto_atTop] at hsup_B hrem
        obtain ⟨M₁, hM₁⟩ := hsup_B (δ / 3) (by linarith)
        obtain ⟨M₂, hM₂⟩ := hrem (δ / 3) (by linarith)
        refine ⟨max (max K₀ 5) (max M₁ M₂), fun m hm => ?_⟩
        have hm_K0 : K₀ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
        have hm_5 : 5 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
        have hm_1 : M₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
        have hm_2 : M₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
        have hm_posR : (0 : ℝ) < (m : ℝ) := by positivity
        set M_val : ℝ := (m : ℝ) ^ B
        have hM_pos : 0 < M_val := pow_pos hm_posR B
        obtain ⟨hW_ne, hAm_sub, hAm_noninc⟩ := hAW m (by omega)
        have htaub := (green_uniform_integrability_upgrades_log_density_to_nat_density_one
          f_env hmono_env).1 m (A m) (W m) M_val (by omega) hW_ne hAm_sub hAm_noninc hM_pos
        have hlogm_gt1 : (1 : ℝ) < Real.log (m : ℝ) := by
          have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
            linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
          have hinv_ge : (1 / 4 : ℝ) ≤ Real.exp (-1 : ℝ) := by
            have hsq : (1 / 4 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) := by nlinarith
            rwa [← Real.exp_add, show (-1 / 2 : ℝ) + (-1 / 2) = -1 by ring] at hsq
          have hexp1_le4 : Real.exp 1 ≤ 4 := by
            rw [Real.exp_neg] at hinv_ge
            have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
            have hm1 := mul_le_mul_of_nonneg_right hinv_ge he_pos.le
            rw [inv_mul_cancel₀ he_pos.ne'] at hm1
            linarith
          have hmR5 : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_5
          have hl := Real.log_lt_log (Real.exp_pos 1) (by linarith : Real.exp 1 < (m : ℝ))
          rwa [Real.log_exp] at hl
        have hlog1M_ge : (B : ℝ) * Real.log (m : ℝ) ≤ Real.log (1 + M_val) := by
          have hle : Real.log M_val ≤ Real.log (1 + M_val) :=
            Real.log_le_log hM_pos (by linarith)
          rwa [Real.log_pow] at hle
        have hlog1M_pos : 0 < Real.log (1 + M_val) :=
          lt_of_lt_of_le (mul_pos (by positivity) (by linarith)) hlog1M_ge
        have horl_ub : syrGreenUITail m (2 ^ (m + 1) - 1) (A m) (W m) M_val < δ / 3 := by
          have ht1 := syrGreenUITail_le_orlicz_div_log m (2 ^ (m + 1) - 1) (A m) (W m) hM_pos
          have ht2 := hOrl m hm_K0
          have hnum_le : C * Real.log (m : ℝ) + C₀ ≤ (C + C₀ + 1) * Real.log (m : ℝ) := by
            nlinarith [hC, hC₀, hlogm_gt1]
          have hquot : (C * Real.log (m : ℝ) + C₀) / Real.log (1 + M_val) ≤
              (C + C₀ + 1) / (B : ℝ) := by
            rw [div_le_div_iff₀ hlog1M_pos (by positivity)]
            calc (C * Real.log (m : ℝ) + C₀) * (B : ℝ)
                ≤ ((C + C₀ + 1) * Real.log (m : ℝ)) * (B : ℝ) :=
                  mul_le_mul_of_nonneg_right hnum_le (by positivity)
              _ = (C + C₀ + 1) * ((B : ℝ) * Real.log (m : ℝ)) := by ring
              _ ≤ (C + C₀ + 1) * Real.log (1 + M_val) :=
                  mul_le_mul_of_nonneg_left hlog1M_ge (by positivity)
          have hCB_lt : (C + C₀ + 1) / (B : ℝ) < δ / 6 := by
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
            have hmB := (div_lt_iff₀ hδ).mp hB_gt
            linarith
          have hstep := ht1.trans ((div_le_div_of_nonneg_right ht2 hlog1M_pos.le).trans hquot)
          linarith
        have hsup_m : M_val * logDensityAt E_env (2 ^ (m + 1) - 1) < δ / 3 := by
          have hd := hM₁ m hm_1
          have hnn : 0 ≤ M_val * logDensityAt E_env (2 ^ (m + 1) - 1) := by
            refine mul_nonneg hM_pos.le ?_
            unfold logDensityAt logWeight logNorm
            exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
              (Finset.sum_nonneg fun _ _ => by positivity)
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
        have hrem_m : ((oddDyadicShell (m + 1) \ A m).card : ℝ) / (2 : ℝ) ^ m < δ / 3 := by
          have hd := hM₂ m hm_2
          have hnn : 0 ≤ ((oddDyadicShell (m + 1) \ A m).card : ℝ) / (2 : ℝ) ^ m := by positivity
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
        have hnn_lhs : 0 ≤ (((oddDyadicShell (m + 1)).filter (· ∈ E_env)).card : ℝ) / (2 : ℝ) ^ m := by
          positivity
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_lhs]
        linarith [htaub, horl_ub, hsup_m, hrem_m]
      unfold HasDyadicShellDecay
      rw [Metric.tendsto_atTop] at hodd_decay ⊢
      intro ε hε
      have hpow2_tail : Filter.Tendsto (fun v : ℕ => (2 : ℝ) / (2 : ℝ) ^ v) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun v : ℕ => ((1 / 2 : ℝ) ^ v) * 2) Filter.atTop (nhds (0 * 2)) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const 2
        rw [zero_mul] at h1
        exact h1.congr fun v => by rw [one_div, inv_pow]; ring
      rw [Metric.tendsto_atTop] at hpow2_tail
      obtain ⟨v₀, hv₀⟩ := hpow2_tail (ε / 4) (by linarith)
      set v := max 1 v₀
      have hv_tail : (2 : ℝ) / (2 : ℝ) ^ v < ε / 4 := by
        have := hv₀ v (le_max_right 1 v₀)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      obtain ⟨M_odd, hM_odd⟩ := hodd_decay (ε / 4) (by linarith)
      refine ⟨max (M_odd + v + 1) (2 * v + 2), fun K hK => ?_⟩
      have hK1 : M_odd + v + 1 ≤ K := le_trans (le_max_left _ _) hK
      have hK2 : 2 * v + 2 ≤ K := le_trans (le_max_right _ _) hK
      let fiber : ℕ → Finset ℕ := fun a =>
        (dyadicShell E_env K).filter (fun n => v2 n = a)
      have hpart : dyadicShell E_env K = (Finset.range (K + 1)).biUnion fiber := by
        ext n; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, fiber]
        constructor
        · intro hn; have hm := hn; rw [dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hm
          have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by decide)) hm.1.1
          have hv_lt : v2 n < K + 1 :=
            (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
              (lt_of_le_of_lt (Nat.le_of_dvd hn_pos (two_pow_v2_dvd hn_pos)) hm.1.2)
          exact ⟨_, hv_lt, hn, rfl⟩
        · rintro ⟨_, _, hn, _⟩; exact hn
      have hfib_inj : ∀ a : ℕ, Set.InjOn (fun n => n / 2 ^ a) (fiber a : Set ℕ) := by
        intro a n₁ hn₁ n₂ hn₂ heq; dsimp only [fiber] at hn₁ hn₂
        rw [Finset.mem_coe, Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂
        have hn1_pos : 0 < n₁ := lt_of_lt_of_le (Nat.pow_pos (by decide)) hn₁.1.1.1
        have hn2_pos : 0 < n₂ := lt_of_lt_of_le (Nat.pow_pos (by decide)) hn₂.1.1.1
        have hd₁ : 2 ^ a ∣ n₁ := by rw [← hn₁.2]; exact two_pow_v2_dvd hn1_pos
        have hd₂ : 2 ^ a ∣ n₂ := by rw [← hn₂.2]; exact two_pow_v2_dvd hn2_pos
        change n₁ / 2 ^ a = n₂ / 2 ^ a at heq
        calc n₁ = 2 ^ a * (n₁ / 2 ^ a) := (Nat.mul_div_cancel' hd₁).symm
          _ = 2 ^ a * (n₂ / 2 ^ a) := by rw [heq]
          _ = n₂ := Nat.mul_div_cancel' hd₂
      have hfib_good : ∀ a < v, ((fiber a).card : ℝ) ≤ (ε / 4) * (2 : ℝ) ^ (K - a) := by
        intro a ha
        have hmaps : ∀ n ∈ fiber a, n / 2 ^ a ∈ (oddDyadicShell (K - a + 1)).filter (· ∈ E_env) := by
          intro n hn; rw [Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
          rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, hn_gt⟩, hvn⟩
          have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by decide)) hn_lo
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
          have hu_E : n / 2 ^ a ∈ E_env := by
            refine ⟨hu_pos, ?_⟩
            have hfu : f_env (n / 2 ^ a) ≤ f_env n := hmono_env (Nat.div_le_self n (2 ^ a))
            have hmin_le : collatzOrbitMin n ≤ collatzOrbitMin (n / 2 ^ a) := by
              have h := collatzOrbitMin_pow2_mul_le a (n / 2 ^ a)
              rwa [hn_eq] at h
            have hmin_R : (collatzOrbitMin n : ℝ) ≤ (collatzOrbitMin (n / 2 ^ a) : ℝ) := by
              exact_mod_cast hmin_le
            linarith [hn_gt.2]
          rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico, Nat.add_sub_cancel]
          exact ⟨⟨⟨hu_lo, hu_hi⟩, hu_odd⟩, hu_E⟩
        have hcard_le : ((fiber a).card : ℝ) ≤
            (((oddDyadicShell (K - a + 1)).filter (· ∈ E_env)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps (hfib_inj a)
        have hd := hM_odd (K - a) (by omega)
        have hnn : 0 ≤ (((oddDyadicShell (K - a + 1)).filter (· ∈ E_env)).card : ℝ) / (2 : ℝ) ^ (K - a) :=
          div_nonneg (Nat.cast_nonneg _) (by positivity)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
        have h2Ka_pos : (0 : ℝ) < (2 : ℝ) ^ (K - a) := by positivity
        exact (div_le_iff₀ h2Ka_pos).mp ((div_le_div_of_nonneg_right hcard_le h2Ka_pos.le).trans hd.le)
      have hfib_tail : ∀ a ∈ Finset.Ico v (K + 1), ((fiber a).card : ℝ) ≤ (2 : ℝ) ^ (K - a) := by
        intro a ha; rw [Finset.mem_Ico] at ha
        have hmaps : ∀ n ∈ fiber a, n / 2 ^ a ∈ Finset.Ico (2 ^ (K - a)) (2 ^ (K - a + 1)) := by
          intro n hn; rw [Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
          rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, _⟩, hvn⟩
          have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by decide)) hn_lo
          have hn_eq : 2 ^ a * (n / 2 ^ a) = n := Nat.mul_div_cancel'
            (by rw [← hvn]; exact two_pow_v2_dvd hn_pos)
          have h2Ka : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          have h2Ka1 : 2 ^ (K + 1) = 2 ^ a * 2 ^ (K - a + 1) := by rw [← pow_add]; congr 1; omega
          exact Finset.mem_Ico.mpr
            ⟨Nat.le_of_mul_le_mul_left (by rw [← h2Ka, hn_eq]; exact hn_lo) (by positivity),
              Nat.lt_of_mul_lt_mul_left (by rw [hn_eq, ← h2Ka1]; exact hn_hi)⟩
        exact_mod_cast (Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps (hfib_inj a)).trans_eq
          (by rw [Nat.card_Ico, pow_succ']; omega :
            (Finset.Ico (2 ^ (K - a)) (2 ^ (K - a + 1))).card = 2 ^ (K - a))
      have hsum_ico : ∀ w : ℕ, w ≤ K → ∑ a ∈ Finset.Ico w (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ (K - w) := by
        intro w hw
        have hgeom : ∀ N : ℕ, ∑ b ∈ Finset.range (N + 1), 2 ^ b + 1 = 2 ^ (N + 1) := by
          intro N; induction N with | zero => decide | succ k ih => rw [Finset.sum_range_succ, pow_succ']; omega
        have hnat : ∑ a ∈ Finset.Ico w (K + 1), 2 ^ (K - a) ≤ 2 * 2 ^ (K - w) := by
          have hsum_eq : ∑ a ∈ Finset.Ico w (K + 1), 2 ^ (K - a) = ∑ b ∈ Finset.range (K - w + 1), 2 ^ b := by
            refine Finset.sum_nbij' (fun a => K - a) (fun b => K - b)
              (fun a ha => by rw [Finset.mem_Ico] at ha; rw [Finset.mem_range]; omega)
              (fun b hb => by rw [Finset.mem_range] at hb; rw [Finset.mem_Ico]; omega)
              (fun a ha => by rw [Finset.mem_Ico] at ha; omega)
              (fun b hb => by rw [Finset.mem_range] at hb; omega)
              (fun _ _ => rfl)
          rw [hsum_eq]; have hg := hgeom (K - w); rw [pow_succ'] at hg; omega
        exact_mod_cast hnat
      have hsplit_r : Finset.range (K + 1) = Finset.range v ∪ Finset.Ico v (K + 1) := by
        ext a; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj_r : Disjoint (Finset.range v) (Finset.Ico v (K + 1)) := by
        rw [Finset.disjoint_left]; intro a h1 h2; rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      have hcard_tot : ((dyadicShell E_env K).card : ℝ) ≤
          (ε / 2) * (2 : ℝ) ^ K + 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v := by
        have hnat : (dyadicShell E_env K).card ≤ ∑ a ∈ Finset.range (K + 1), (fiber a).card := by
          rw [hpart]; exact Finset.card_biUnion_le
        have hR : ((dyadicShell E_env K).card : ℝ) ≤ ∑ a ∈ Finset.range (K + 1), ((fiber a).card : ℝ) := by
          exact_mod_cast hnat
        rw [hsplit_r, Finset.sum_union hdisj_r] at hR
        have h1 : ∑ a ∈ Finset.range v, ((fiber a).card : ℝ) ≤ (ε / 2) * (2 : ℝ) ^ K := by
          have hall : ∑ a ∈ Finset.range (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ K := by
            rw [show Finset.range (K + 1) = Finset.Ico 0 (K + 1) by ext a; simp]
            simpa using hsum_ico 0 (Nat.zero_le K)
          calc ∑ a ∈ Finset.range v, ((fiber a).card : ℝ)
              ≤ ∑ a ∈ Finset.range v, (ε / 4) * (2 : ℝ) ^ (K - a) :=
                Finset.sum_le_sum fun a ha => hfib_good a (Finset.mem_range.mp ha)
            _ = (ε / 4) * ∑ a ∈ Finset.range v, (2 : ℝ) ^ (K - a) := (Finset.mul_sum _ _ _).symm
            _ ≤ (ε / 4) * ∑ a ∈ Finset.range (K + 1), (2 : ℝ) ^ (K - a) := by
                refine mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity) (by positivity)
                intro a ha; rw [Finset.mem_range] at ha ⊢; omega
            _ ≤ (ε / 4) * (2 * (2 : ℝ) ^ K) := mul_le_mul_of_nonneg_left hall (by positivity)
            _ = (ε / 2) * (2 : ℝ) ^ K := by ring
        have h2 : ∑ a ∈ Finset.Ico v (K + 1), ((fiber a).card : ℝ) ≤ 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v := by
          have hR_tail := hsum_ico v (by omega)
          have hpow : (2 : ℝ) ^ K = (2 : ℝ) ^ (K - v) * (2 : ℝ) ^ v := by
            conv_lhs => rw [show K = (K - v) + v by omega, pow_add]
          have hne : (2 : ℝ) ^ v ≠ 0 := by positivity
          refine (Finset.sum_le_sum hfib_tail).trans (hR_tail.trans_eq ?_)
          rw [hpow]; field_simp
        linarith
      have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      have hdiv_tot : dyadicShellDensity E_env K ≤ ε / 2 + 2 / (2 : ℝ) ^ v := by
        unfold dyadicShellDensity
        have h1 := div_le_div_of_nonneg_right hcard_tot h2K_pos.le
        have h2K_ne : (2 : ℝ) ^ K ≠ 0 := h2K_pos.ne'
        have hrhs : ((ε / 2) * (2 : ℝ) ^ K + 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v) / (2 : ℝ) ^ K =
            ε / 2 + 2 / (2 : ℝ) ^ v := by field_simp
        rwa [hrhs] at h1
      have hnn : 0 ≤ dyadicShellDensity E_env K := by
        unfold dyadicShellDensity; exact div_nonneg (Nat.cast_nonneg _) (by positivity)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
      linarith [hdiv_tot, hv_tail]
    obtain ⟨hdec_f, hnat0_f⟩ := subset_decay_and_nat_density hsub_env hdec_env
    have hnat1_f : HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMin n : ℝ))) := by
      have hP_eq : {n : ℕ | ¬ ¬ (1 ≤ n ∧ f n < (collatzOrbitMin n : ℝ))} = collatzExceptionalSet f := by
        ext n; simp [collatzExceptionalSet]
      unfold HasNatDensityOne; rwa [hP_eq]
    exact ⟨hdec_f, hnat0_f, hnat1_f⟩

end PostTaoBridge.OrliczGreenTauberianBridge

/- APAF Bioinformatics | OrliczGreenTauberianBridge.lean | Approved | 2026-12-07 -/
