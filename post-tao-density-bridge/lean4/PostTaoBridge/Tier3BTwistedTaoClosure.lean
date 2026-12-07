/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import PostTaoBridge.PreExhaustionOrliczShellBridge

/-!
# Campaign 16 Phase 3 (Part 3): Tier 3B Twisted-Tao Natural Density `1` Closure

Assembles the full Campaign 16 Tier 3B upgrade pipeline in `PostTaoBridge`:

1. **`TaoTheorem13Harmonic` + `AllLevelTwistedFourierDecay`
   (`tier3b_twisted_tao_arbitrary_threshold_closure`):**
   Upgrades `Tao2022`'s harmonic logarithmic-density theorem (`tao_theorem_1_3_harmonic`) and
   uniform twisted `3`-adic Fourier decay (`tao_twisted_proposition_1_17`) to:
   - `HasDyadicShellDecay (collatzExceptionalSet f)`,
   - `HasNaturalDensityZero (collatzExceptionalSet f)`,
   - `HasNatDensityOne (fun n => (collatzOrbitMin n : ℝ) ≤ f n)`,
   - `HasNatDensityOne (fun n => (collatzOrbitMin n : ℝ) < f n)`, and
   - `HasNatDensityOne (fun n => (unshortcutCollatzMin n : ℝ) < f n)`
   for **every** diverging threshold `f : ℕ → ℝ` (`Filter.Tendsto f Filter.atTop Filter.atTop`),
   with no monotonicity or regularity restriction on `f`.
2. **`syrOrbitMin_eq_collatzOrbitMin` & `tao_remark_1_16_natural_density_upgrade`:**
   Establishes `syrOrbitMin n = collatzOrbitMin n` for every odd `n ≥ 1` and proves Tao (2022)
   Remark 1.16's natural-density-one upgrades of both Theorem 1.3 (all `ℕ` on `unshortcutCollatzMin`)
   and Theorem 1.6 (relative natural density `1` on odd `ℕ` for `syrOrbitMin`).
-/

namespace PostTaoBridge.Tier3BTwistedTaoClosure

open scoped BigOperators Classical
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.Tao2022InterfaceBridge
open PostTaoBridge.OrliczGreenTauberianBridge
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.PreExhaustionCosetDriftWeight
open PostTaoBridge.PreExhaustionOrliczShellBridge

noncomputable section

/-- Exact statement of `Tao2022`'s `tao_theorem_1_3_harmonic`, proved unconditionally in
    `collatz-ccchallenge/Tao2022/CollatzSynthesis/Tao2022Paper.lean`. -/
def TaoTheorem13Harmonic : Prop :=
  ∀ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop Filter.atTop →
    Filter.Tendsto
      (fun N : ℕ => logWeight {n : ℕ | ¬ ((unshortcutCollatzMin n : ℝ) < f n)} N / harmonicReal N)
      Filter.atTop (nhds 0)

private lemma tier3bClos_natDensityZero_of_pos_subset {E₁ E₂ : Set ℕ}
    (hsub : ∀ n : ℕ, 1 ≤ n → n ∈ E₁ → n ∈ E₂)
    (hzero : HasNaturalDensityZero E₂) :
    HasNaturalDensityZero E₁ := by
  unfold HasNaturalDensityZero at hzero ⊢
  refine squeeze_zero (fun N => by unfold natDensity; positivity) (fun N => ?_) hzero
  unfold natDensity natCount
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_le_card (fun n hn => by
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hsub n (Finset.mem_Ico.mp hn.1).1 hn.2⟩)

private lemma tier3bClos_tendsto_sub_one {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ => f n - 1) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop] at hf ⊢
  intro B
  obtain ⟨N₀, hN₀⟩ := hf (B + 1)
  exact ⟨N₀, fun n hn => by linarith [hN₀ n hn]⟩

/-- **Tier 3B Arbitrary-Threshold Natural-Density-One Closure
    (`tier3b_twisted_tao_arbitrary_threshold_closure`):**
    Combines `TaoTheorem13Harmonic` and `AllLevelTwistedFourierDecay` with
    `uniform_slice_orlicz_implies_green_orlicz_bounded` and
    `orlicz_ulogu_tail_and_arbitrary_threshold_tauberian_bridge` to establish dyadic-shell decay,
    natural-density-zero exceptional sets, and `HasNatDensityOne` (both shortcut and unshortcut,
    both `≤ f n` and `< f n`) for every diverging threshold `f : ℕ → ℝ`. -/
theorem tier3b_twisted_tao_arbitrary_threshold_closure
    (htao13 : TaoTheorem13Harmonic)
    (hdec_all : AllLevelTwistedFourierDecay)
    (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasDyadicShellDecay (collatzExceptionalSet f) ∧
      HasNaturalDensityZero (collatzExceptionalSet f) ∧
      HasNatDensityOne (fun n => (collatzOrbitMin n : ℝ) ≤ f n) ∧
      HasNatDensityOne (fun n => (collatzOrbitMin n : ℝ) < f n) ∧
      HasNatDensityOne (fun n => (unshortcutCollatzMin n : ℝ) < f n) := by
  have hlog_bridge := harmonicReal_eq_logNorm_and_tao2022_log_density_bridge.2 htao13
  obtain ⟨C_Green, hC_nn, hOrl⟩ := uniform_slice_orlicz_implies_green_orlicz_bounded hdec_all
  have hcore : ∀ g : ℕ → ℝ, Filter.Tendsto g Filter.atTop Filter.atTop →
      HasDyadicShellDecay (collatzExceptionalSet g) ∧
        HasNaturalDensityZero (collatzExceptionalSet g) := by
    intro g hg
    have hg_env : Filter.Tendsto (monoNatEnvelope g) Filter.atTop Filter.atTop :=
      (monoNatEnvelope_monotone_and_exceptional_subset g).2.2 hg
    have hlog0 : HasLogDensityZero (collatzExceptionalSet (monoNatEnvelope g)) :=
      hlog_bridge (monoNatEnvelope g) hg_env
    have hres := orlicz_ulogu_tail_and_arbitrary_threshold_tauberian_bridge.2.1
      g preExhaustionGoodSeeds preExhaustionWindow C_Green 2000 hC_nn
      preExhaustion_goodSeeds_invariants preExhaustion_shell_remainder_tendsto_zero hOrl hlog0
    exact ⟨hres.1, hres.2.1⟩
  obtain ⟨hdec_f, hnat0_f⟩ := hcore f hf
  obtain ⟨_, hnat0_shift⟩ := hcore (fun n => f n - 1) (tier3bClos_tendsto_sub_one hf)
  have hle_one : HasNatDensityOne (fun n => (collatzOrbitMin n : ℝ) ≤ f n) := by
    unfold HasNatDensityOne
    refine tier3bClos_natDensityZero_of_pos_subset (E₂ := collatzExceptionalSet f)
      (fun n hn1 hnot => ?_) hnat0_f
    dsimp at hnot
    exact ⟨hn1, lt_of_not_ge hnot⟩
  have hlt_sh : HasNatDensityOne (fun n => (collatzOrbitMin n : ℝ) < f n) := by
    unfold HasNatDensityOne
    refine tier3bClos_natDensityZero_of_pos_subset
      (E₂ := collatzExceptionalSet (fun n => f n - 1))
      (fun n hn1 hnot => ?_) hnat0_shift
    dsimp at hnot
    exact ⟨hn1, by linarith [le_of_not_gt hnot]⟩
  have hlt_un : HasNatDensityOne (fun n => (unshortcutCollatzMin n : ℝ) < f n) := by
    unfold HasNatDensityOne
    refine tier3bClos_natDensityZero_of_pos_subset
      (E₂ := collatzExceptionalSet (fun n => f n - 1))
      (fun n hn1 hnot => ?_) hnat0_shift
    dsimp at hnot
    rw [unshortcutCollatzMin_eq_collatzOrbitMin n hn1] at hnot
    exact ⟨hn1, by linarith [le_of_not_gt hnot]⟩
  exact ⟨hdec_f, hnat0_f, hle_one, hlt_sh, hlt_un⟩

/-! ## 2. Tao (2022) Remark 1.16: All-`ℕ` and Odd-Syracuse Natural Density `1` Upgrade -/

/-- Infimum value attained along the forward odd Syracuse (`syrOddStep`) orbit of `n`,
    matching Tao's `Syr_min(n)` (`Theorem 1.6` & `Remark 1.16`). -/
noncomputable def syrOrbitMin (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ t : ℕ, Nat.iterate syrOddStep t n = m}

/-- Relative natural density of `P` inside the odd positive integers `{n ∈ [1, N] | n % 2 = 1}`. -/
noncomputable def oddRelativeNatDensity (P : ℕ → Prop) (N : ℕ) : ℝ :=
  (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1 ∧ P n)).card : ℝ) /
    (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1)).card : ℝ)

private lemma tier3bClos_syrOddStep_iter_odd (t : ℕ) {n : ℕ} (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    Nat.iterate syrOddStep t n % 2 = 1 := by
  induction t with
  | zero => simpa using hodd
  | succ t _ =>
    rw [Function.iterate_succ_apply']
    exact syrOddStep_odd (syrOddStep_iter_pos hn)

private lemma tier3bClos_syrOddStep_in_shortcut (t : ℕ) {n : ℕ} (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    ∃ u : ℕ, Nat.iterate collatzShortcut u n = Nat.iterate syrOddStep t n := by
  induction t generalizing n with
  | zero => exact ⟨0, rfl⟩
  | succ t ih =>
    have hc : 1 ≤ v2 (3 * n + 1) := v2_three_mul_add_one_pos hodd
    have h1 : collatzShortcut n = 2 ^ (v2 (3 * n + 1) - 1) * syrOddStep n := by
      unfold collatzShortcut
      have hne : n % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      have h2c := two_pow_v2_mul_syrOddStep hn
      have hmul2 : 2 * (2 ^ (v2 (3 * n + 1) - 1) * syrOddStep n) = 3 * n + 1 := by
        calc 2 * (2 ^ (v2 (3 * n + 1) - 1) * syrOddStep n)
            = 2 ^ ((v2 (3 * n + 1) - 1) + 1) * syrOddStep n := by rw [pow_succ']; ring
          _ = 2 ^ v2 (3 * n + 1) * syrOddStep n := by rw [Nat.sub_add_cancel hc]
          _ = 3 * n + 1 := h2c
      omega
    have hstep : Nat.iterate collatzShortcut (v2 (3 * n + 1)) n = syrOddStep n := by
      conv_lhs => rw [show v2 (3 * n + 1) = (v2 (3 * n + 1) - 1) + 1 by omega]
      rw [Function.iterate_add_apply, Function.iterate_one, h1, iterate_collatzShortcut_pow2_mul]
    obtain ⟨u, hu⟩ := ih (syrOddStep_pos hn) (syrOddStep_odd hn)
    refine ⟨u + v2 (3 * n + 1), ?_⟩
    rw [Function.iterate_add_apply, hstep, hu, Function.iterate_succ_apply]

private lemma tier3bClos_shortcut_eq_pow2_mul_syrIter (u : ℕ) {n : ℕ}
    (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    ∃ r t : ℕ, Nat.iterate collatzShortcut u n = 2 ^ r * Nat.iterate syrOddStep t n := by
  induction u with
  | zero => exact ⟨0, 0, by simp⟩
  | succ u ih =>
    obtain ⟨r, t, hrt⟩ := ih
    rw [Function.iterate_succ_apply', hrt]
    have hy_pos : 1 ≤ Nat.iterate syrOddStep t n := syrOddStep_iter_pos hn
    have hy_odd : Nat.iterate syrOddStep t n % 2 = 1 := tier3bClos_syrOddStep_iter_odd t hn hodd
    cases r with
    | zero =>
      rw [pow_zero, one_mul]
      have hc : 1 ≤ v2 (3 * Nat.iterate syrOddStep t n + 1) := v2_three_mul_add_one_pos hy_odd
      refine ⟨v2 (3 * Nat.iterate syrOddStep t n + 1) - 1, t + 1, ?_⟩
      rw [Function.iterate_succ_apply']
      unfold collatzShortcut
      have hne : Nat.iterate syrOddStep t n % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      have h2c := two_pow_v2_mul_syrOddStep hy_pos
      have hmul2 :
          2 * (2 ^ (v2 (3 * Nat.iterate syrOddStep t n + 1) - 1) *
            syrOddStep (Nat.iterate syrOddStep t n)) =
          3 * Nat.iterate syrOddStep t n + 1 := by
        calc 2 * (2 ^ (v2 (3 * Nat.iterate syrOddStep t n + 1) - 1) *
                syrOddStep (Nat.iterate syrOddStep t n))
            = 2 ^ ((v2 (3 * Nat.iterate syrOddStep t n + 1) - 1) + 1) *
                syrOddStep (Nat.iterate syrOddStep t n) := by rw [pow_succ']; ring
          _ = 2 ^ v2 (3 * Nat.iterate syrOddStep t n + 1) *
                syrOddStep (Nat.iterate syrOddStep t n) := by rw [Nat.sub_add_cancel hc]
          _ = 3 * Nat.iterate syrOddStep t n + 1 := h2c
      omega
    | succ r' =>
      refine ⟨r', t, ?_⟩
      rw [pow_succ', mul_assoc]
      unfold collatzShortcut
      have hev : (2 * (2 ^ r' * Nat.iterate syrOddStep t n)) % 2 = 0 := Nat.mul_mod_right 2 _
      simp only [hev, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2)]

/-- For every odd positive integer `n ≥ 1`, the odd-Syracuse orbit minimum `syrOrbitMin n`
    coincides identically with `collatzOrbitMin n`. -/
theorem syrOrbitMin_eq_collatzOrbitMin (n : ℕ) (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    syrOrbitMin n = collatzOrbitMin n := by
  let S_syr : Set ℕ := {m : ℕ | ∃ t : ℕ, Nat.iterate syrOddStep t n = m}
  let S_sh : Set ℕ := {m : ℕ | ∃ u : ℕ, Nat.iterate collatzShortcut u n = m}
  have hne_syr : S_syr.Nonempty := ⟨n, 0, rfl⟩
  have hne_sh : S_sh.Nonempty := ⟨n, 0, rfl⟩
  apply le_antisymm
  · obtain ⟨u₀, hu₀⟩ : sInf S_sh ∈ S_sh := Nat.sInf_mem hne_sh
    obtain ⟨r₀, t₀, hrt⟩ := tier3bClos_shortcut_eq_pow2_mul_syrIter u₀ hn hodd
    have hle1 : sInf S_syr ≤ Nat.iterate syrOddStep t₀ n := Nat.sInf_le ⟨t₀, rfl⟩
    have hpos_r : 1 ≤ 2 ^ r₀ := Nat.one_le_pow r₀ 2 (by decide)
    have hle2 : Nat.iterate syrOddStep t₀ n ≤ sInf S_sh := by
      rw [← hu₀, hrt]
      exact Nat.le_mul_of_pos_left _ hpos_r
    exact le_trans hle1 hle2
  · obtain ⟨t₀, ht₀⟩ : sInf S_syr ∈ S_syr := Nat.sInf_mem hne_syr
    obtain ⟨u₀, hu₀⟩ := tier3bClos_syrOddStep_in_shortcut t₀ hn hodd
    exact Nat.sInf_le ⟨u₀, hu₀.trans ht₀⟩

private lemma tier3bClos_odd_ico_card_lower (N : ℕ) :
    (N + 1) / 2 ≤ ((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1)).card := by
  have hcard : (Finset.range ((N + 1) / 2)).card = (N + 1) / 2 := Finset.card_range _
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun k => 2 * k + 1) (fun k hk => ?_)
    (fun k₁ _ k₂ _ h => by dsimp at h; omega)
  simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico] at hk ⊢
  omega

/-- **Tao (2022), Remark 1.16 Natural-Density-One Upgrade
    (`tao_remark_1_16_natural_density_upgrade`):**
    Upgrades Tao's Theorem 1.3 (all `ℕ`) and Theorem 1.6 (odd `ℕ`) from logarithmic density to
    full asymptotic natural density `1` for every diverging threshold `f : ℕ → ℝ`. -/
theorem tao_remark_1_16_natural_density_upgrade
    (htao13 : TaoTheorem13Harmonic)
    (hdec_all : AllLevelTwistedFourierDecay)
    (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasNatDensityOne (fun n => (unshortcutCollatzMin n : ℝ) < f n) ∧
      Filter.Tendsto (oddRelativeNatDensity (fun n => (syrOrbitMin n : ℝ) < f n))
        Filter.atTop (nhds 1) := by
  have hmain := tier3b_twisted_tao_arbitrary_threshold_closure htao13 hdec_all f hf
  refine ⟨hmain.2.2.2.2, ?_⟩
  have hsh0 : HasNaturalDensityZero {n : ℕ | ¬ ((collatzOrbitMin n : ℝ) < f n)} := hmain.2.2.2.1
  have hbad_zero : Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1 ∧ ¬ ((syrOrbitMin n : ℝ) < f n))).card : ℝ) /
          (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1)).card : ℝ))
      Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto
        (fun N : ℕ => 2 * natDensity {n : ℕ | ¬ ((collatzOrbitMin n : ℝ) < f n)} N)
        Filter.atTop (nhds 0) := by
      simpa using hsh0.const_mul (2 : ℝ)
    refine squeeze_zero' (Filter.Eventually.of_forall fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ h2
    refine Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
    have hodd_lo : (N + 1) / 2 ≤ ((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1)).card :=
      tier3bClos_odd_ico_card_lower N
    have hodd_pos : (0 : ℝ) < (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1)).card : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hN_le : (N : ℝ) ≤ 2 * (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1)).card : ℝ) := by
      exact_mod_cast (show N ≤ 2 * ((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1)).card by omega)
    have hnum_le :
        ((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1 ∧ ¬ ((syrOrbitMin n : ℝ) < f n))).card ≤
          natCount {n : ℕ | ¬ ((collatzOrbitMin n : ℝ) < f n)} N := by
      unfold natCount
      refine Finset.card_le_card_of_injOn (fun n => n) (fun n hn => ?_) (fun _ _ _ _ h => h)
      simp only [Finset.mem_coe, Finset.mem_filter] at hn ⊢
      refine ⟨hn.1, ?_⟩
      have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn.1).1
      have heq := syrOrbitMin_eq_collatzOrbitMin n hn1 hn.2.1
      intro hlt
      exact hn.2.2 (by simpa [heq] using hlt)
    have hnum_r :
        (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1 ∧ ¬ ((syrOrbitMin n : ℝ) < f n))).card : ℝ) ≤
          (natCount {n : ℕ | ¬ ((collatzOrbitMin n : ℝ) < f n)} N : ℝ) := by
      exact_mod_cast hnum_le
    unfold natDensity
    rw [div_le_iff₀ hodd_pos]
    calc (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1 ∧ ¬ ((syrOrbitMin n : ℝ) < f n))).card : ℝ)
        ≤ (natCount {n : ℕ | ¬ ((collatzOrbitMin n : ℝ) < f n)} N : ℝ) := hnum_r
      _ = ((natCount {n : ℕ | ¬ ((collatzOrbitMin n : ℝ) < f n)} N : ℝ) / (N : ℝ)) * (N : ℝ) := by
            field_simp [hN_pos.ne']
      _ ≤ ((natCount {n : ℕ | ¬ ((collatzOrbitMin n : ℝ) < f n)} N : ℝ) / (N : ℝ)) *
            (2 * (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1)).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hN_le (div_nonneg (Nat.cast_nonneg _) hN_pos.le)
      _ = 2 * ((natCount {n : ℕ | ¬ ((collatzOrbitMin n : ℝ) < f n)} N : ℝ) / (N : ℝ)) *
            (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1)).card : ℝ) := by ring
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      oddRelativeNatDensity (fun n => (syrOrbitMin n : ℝ) < f n) N =
        1 - (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1 ∧ ¬ ((syrOrbitMin n : ℝ) < f n))).card : ℝ) /
              (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1)).card : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
    let OddIco := (Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1)
    let OddG := (Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1 ∧ (syrOrbitMin n : ℝ) < f n)
    let OddB := (Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1 ∧ ¬ ((syrOrbitMin n : ℝ) < f n))
    have hunion : OddG ∪ OddB = OddIco := by
      ext n; simp only [OddG, OddB, OddIco, Finset.mem_union, Finset.mem_filter]
      by_cases hlt : (syrOrbitMin n : ℝ) < f n <;> simp [hlt]
    have hdisj : Disjoint OddG OddB := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact h2.2.2 h1.2.2
    have hcard_add : (OddG.card : ℝ) + (OddB.card : ℝ) = (OddIco.card : ℝ) := by
      exact_mod_cast (by rw [← Finset.card_union_of_disjoint hdisj, hunion] : OddG.card + OddB.card = OddIco.card)
    have hodd_lo : (N + 1) / 2 ≤ OddIco.card := tier3bClos_odd_ico_card_lower N
    have hodd_pos : (0 : ℝ) < (OddIco.card : ℝ) := Nat.cast_pos.mpr (by omega)
    unfold oddRelativeNatDensity
    change (OddG.card : ℝ) / (OddIco.card : ℝ) = 1 - (OddB.card : ℝ) / (OddIco.card : ℝ)
    field_simp [hodd_pos.ne']
    linarith
  have hsub : Filter.Tendsto
      (fun N : ℕ =>
        (1 : ℝ) -
          (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1 ∧ ¬ ((syrOrbitMin n : ℝ) < f n))).card : ℝ) /
            (((Finset.Ico 1 (N + 1)).filter (fun n => n % 2 = 1)).card : ℝ))
      Filter.atTop (nhds ((1 : ℝ) - 0)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub hbad_zero
  rw [sub_zero] at hsub
  exact hsub.congr' (hev.mono fun _ h => h.symm)

end
end PostTaoBridge.Tier3BTwistedTaoClosure

/- APAF Bioinformatics | Tier3BTwistedTaoClosure.lean | Approved | 2026-12-07 -/
