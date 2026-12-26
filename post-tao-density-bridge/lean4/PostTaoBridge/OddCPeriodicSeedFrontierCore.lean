/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCSuperOrliczNaturalDensityCore

/-!
# Odd-`c` Periodic-Seed Natural-Density-`0` & Effective Cycle-Frontier Bridge (`PT #256`, Part 1)

Lifts the periodic-seed natural-density-`0` and post-exhaustion super-dyadic effective
cycle-frontier theorems of `UnifiedSyracuseFrontierBridge.lean` uniformly to every odd
`c : ℕ` (`c % 2 = 1`, `c % 3 ≠ 0`):

1. **`odd_c_periodic_seed_nat_density_zero_of_fourier_decay`:**
   Constructs the diverging orbit-envelope threshold `periodicSeedThresholdC c` capturing every
   positive periodic seed `periodicSeedSetC c` (and hence `periodicSeedSetAboveC c` strictly
   above `c`), proving from `AllLevelTwistedFourierDecay` alone that both sets satisfy
   `HasDyadicShellDecay` and `HasNaturalDensityZero`.
2. **`odd_c_post_exhaustion_super_dyadic_discharges_effective_frontier`:**
   Upgrades a post-exhaustion super-dyadic (`δ > 1`) non-dropping shell-decay bound on
   `[2^k, 2^(k+1))` to explicit global ceilings `(S_max, X_max)` bounding both the minimal
   period `minimalShortcutPeriodC c n ≤ S_max` and the integer height `n ≤ X_max` of every
   positive periodic `3x + c` seed.
3. **`five_periodic_seed_witnesses_and_frontier_compatibility`:**
   Verifies explicitly that the `3x + 5` cycle seeds `{1, 5, 19, 23}` belong to
   `periodicSeedSetC 5` (with `19, 23 ∈ periodicSeedSetAboveC 5` and exact minimal periods
   `3, 2, 5, 5`), and that any finite cycle horizon `X₀` is strictly compatible with the
   post-exhaustion super-dyadic hypothesis above `2 ^ k₁ > X₀`.
4. **`odd_c_quantitative_log_density_rate_of_stabilization`:**
   Quantitative version of `firstPassageStabilizationC_implies_taoTheorem13HarmonicC`, bounding
   `logDensityAt (collatzExceptionalSetC (c : ℤ) (fun _ => (⌊x₀⌋₊ : ℝ))) N` explicitly for every
   `x₀ ≥ X₁` and `N ≥ ⌈x₀^α⌉₊ + 1`.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCPeriodicSeedFrontierCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCLogAveragingPassOptBase
open PostTaoBridge.OddCSuperOrliczNaturalDensityCore
open PostTaoBridge.OddCLogAveragingOddShellsAndBijectionCore
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.OddCHalvingTupleTransferBase

/-! ## 1. Odd-`c` Periodic Seeds, Minimal Periods, & Diverging Envelope -/

/-- Minimal positive periodic return period of `n` under `collatzShortcutC c` (`0` if none). -/
noncomputable def minimalShortcutPeriodC (c n : ℕ) : ℕ :=
  if h : ∃ S : ℕ, 1 ≤ S ∧ Nat.iterate (collatzShortcutC c) S n = n then Nat.find h else 0

/-- Set of all positive periodic seeds of `collatzShortcutC c`. -/
def periodicSeedSetC (c : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ ∃ S : ℕ, 1 ≤ S ∧ Nat.iterate (collatzShortcutC c) S n = n}

/-- Set of positive periodic seeds of `collatzShortcutC c` lying strictly above `c`. -/
def periodicSeedSetAboveC (c : ℕ) : Set ℕ :=
  {n : ℕ | c < n ∧ ∃ S : ℕ, 1 ≤ S ∧ Nat.iterate (collatzShortcutC c) S n = n}

/-- Maximum value reached along the minimal periodic orbit of any seed `m ∈ [1, B]`. -/
noncomputable def perOrbitMaxC (c B : ℕ) : ℕ :=
  (Finset.Icc 1 B).sup fun m =>
    (Finset.range (minimalShortcutPeriodC c m + 1)).sup fun t =>
      Nat.iterate (collatzShortcutC c) t m

/-- Diverging threshold counting levels `B ∈ [1, n]` whose periodic-orbit envelope stays `< n`. -/
noncomputable def periodicSeedThresholdC (c n : ℕ) : ℝ :=
  (((Finset.Icc 1 n).filter (fun B => perOrbitMaxC c B < n)).card : ℝ)

lemma periodicSeedSetAboveC_subset (c : ℕ) :
    periodicSeedSetAboveC c ⊆ periodicSeedSetC c := by
  intro n ⟨hgt, hper⟩
  exact ⟨by omega, hper⟩

lemma iter_collatzShortcutC_periodic_mod {c S x : ℕ} (_hS : 1 ≤ S)
    (hper : Nat.iterate (collatzShortcutC c) S x = x) (k : ℕ) :
    Nat.iterate (collatzShortcutC c) k x = Nat.iterate (collatzShortcutC c) (k % S) x := by
  have hmul : ∀ q r : ℕ, Nat.iterate (collatzShortcutC c) (r + q * S) x =
      Nat.iterate (collatzShortcutC c) r x := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, ← add_assoc, Function.iterate_add_apply, hper, ih]
  have hdm : k % S + (k / S) * S = k := by rw [mul_comm]; exact Nat.mod_add_div k S
  conv_lhs => rw [← hdm]
  exact hmul (k / S) (k % S)

lemma minimalShortcutPeriodC_spec {c m S : ℕ} (hS : 1 ≤ S)
    (hper : Nat.iterate (collatzShortcutC c) S m = m) :
    1 ≤ minimalShortcutPeriodC c m ∧
      minimalShortcutPeriodC c m ≤ S ∧
      Nat.iterate (collatzShortcutC c) (minimalShortcutPeriodC c m) m = m := by
  have hex : ∃ T : ℕ, 1 ≤ T ∧ Nat.iterate (collatzShortcutC c) T m = m := ⟨S, hS, hper⟩
  unfold minimalShortcutPeriodC
  simp only [hex, ↓reduceDIte]
  exact ⟨(Nat.find_spec hex).1, Nat.find_min' hex ⟨hS, hper⟩, (Nat.find_spec hex).2⟩

lemma orbitMinC_properties {c n S : ℕ} (hn1 : 1 ≤ n) (hS : 1 ≤ S)
    (hper : Nat.iterate (collatzShortcutC c) S n = n) :
    let m := collatzOrbitMinC c n
    1 ≤ m ∧
      Nat.iterate (collatzShortcutC c) S m = m ∧
      (∀ t : ℕ, m ≤ Nat.iterate (collatzShortcutC c) t m) ∧
      minimalShortcutPeriodC c n = minimalShortcutPeriodC c m ∧
      ∃ u < minimalShortcutPeriodC c m, Nat.iterate (collatzShortcutC c) u m = n := by
  dsimp only
  set m := collatzOrbitMinC c n
  have hne : (Set.range (fun t : ℕ => Nat.iterate (collatzShortcutC c) t n)).Nonempty :=
    ⟨n, 0, rfl⟩
  obtain ⟨t₀, ht₀⟩ : m ∈ Set.range (fun t : ℕ => Nat.iterate (collatzShortcutC c) t n) :=
    Nat.sInf_mem hne
  have hm_pos : 1 ≤ m := by
    rw [← ht₀]
    exact collatzShortcutC_iterate_pos c t₀ hn1
  have hm_perS : Nat.iterate (collatzShortcutC c) S m = m := by
    rw [← ht₀, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]
  have hm_nondrop : ∀ t : ℕ, m ≤ Nat.iterate (collatzShortcutC c) t m := fun t => by
    have h1 : Nat.iterate (collatzShortcutC c) t m =
        Nat.iterate (collatzShortcutC c) (t + t₀) n := by
      rw [← ht₀, ← Function.iterate_add_apply]
    rw [h1]
    exact Nat.sInf_le ⟨t + t₀, rfl⟩
  set r := t₀ % S
  have hr_lt : r < S := Nat.mod_lt t₀ hS
  have hm_r : Nat.iterate (collatzShortcutC c) r n = m := by
    rw [← iter_collatzShortcutC_periodic_mod hS hper t₀]
    exact ht₀
  have hn_from_m : Nat.iterate (collatzShortcutC c) (S - r) m = n := by
    rw [← hm_r, ← Function.iterate_add_apply, Nat.sub_add_cancel hr_lt.le, hper]
  have hiff_per : ∀ T : ℕ,
      (1 ≤ T ∧ Nat.iterate (collatzShortcutC c) T n = n) ↔
        (1 ≤ T ∧ Nat.iterate (collatzShortcutC c) T m = m) := fun T => by
    refine ⟨fun ⟨hT, hp⟩ => ⟨hT, ?_⟩, fun ⟨hT, hp⟩ => ⟨hT, ?_⟩⟩
    · rw [← ht₀, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hp]
    · rw [← hn_from_m, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hp]
  have hmin_eq : minimalShortcutPeriodC c n = minimalShortcutPeriodC c m := by
    unfold minimalShortcutPeriodC
    have hex_n : ∃ T : ℕ, 1 ≤ T ∧ Nat.iterate (collatzShortcutC c) T n = n := ⟨S, hS, hper⟩
    have hex_m : ∃ T : ℕ, 1 ≤ T ∧ Nat.iterate (collatzShortcutC c) T m = m := ⟨S, hS, hm_perS⟩
    simp only [hex_n, hex_m, ↓reduceDIte]
    exact le_antisymm
      (Nat.find_min' hex_n ((hiff_per _).mpr (Nat.find_spec hex_m)))
      (Nat.find_min' hex_m ((hiff_per _).mp (Nat.find_spec hex_n)))
  obtain ⟨hP1, _, hP_per⟩ := minimalShortcutPeriodC_spec hS hm_perS
  set u := (S - r) % minimalShortcutPeriodC c m
  have hu_lt : u < minimalShortcutPeriodC c m := Nat.mod_lt _ hP1
  have hu_eq : Nat.iterate (collatzShortcutC c) u m = n := by
    rw [← iter_collatzShortcutC_periodic_mod hP1 hP_per (S - r), hn_from_m]
  exact ⟨hm_pos, hm_perS, hm_nondrop, hmin_eq, u, hu_lt, hu_eq⟩

private lemma perOrbitMaxC_mono (c : ℕ) : Monotone (perOrbitMaxC c) := by
  intro B₁ B₂ hle
  unfold perOrbitMaxC
  exact Finset.sup_mono (Finset.Icc_subset_Icc_right hle)

lemma periodicSeedThresholdC_tendsto (c : ℕ) :
    Filter.Tendsto (periodicSeedThresholdC c) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro R
  set K := Nat.ceil (max 0 R) + 1
  refine ⟨max K (perOrbitMaxC c K + 1), fun n hn => ?_⟩
  have hKn : K ≤ n := le_trans (le_max_left _ _) hn
  have hmax_lt : perOrbitMaxC c K < n :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hn)
  have hsub : Finset.Icc 1 K ⊆ (Finset.Icc 1 n).filter (fun B => perOrbitMaxC c B < n) := by
    intro B hB
    rw [Finset.mem_Icc] at hB
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hB.1, le_trans hB.2 hKn⟩, lt_of_le_of_lt (perOrbitMaxC_mono c hB.2) hmax_lt⟩
  have hcard : K ≤ ((Finset.Icc 1 n).filter (fun B => perOrbitMaxC c B < n)).card := by
    have hc := Finset.card_le_card hsub
    simpa [Nat.card_Icc] using hc
  have hKR : R ≤ (K : ℝ) := by
    have h1 : R ≤ max 0 R := le_max_right 0 R
    have h2 : max 0 R ≤ (Nat.ceil (max 0 R) : ℝ) := Nat.le_ceil _
    dsimp [K]; push_cast; linarith
  unfold periodicSeedThresholdC
  exact hKR.trans (by exact_mod_cast hcard)

lemma periodicSeedSetC_subset_exceptional (c : ℕ) :
    periodicSeedSetC c ⊆
      OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ)
        (periodicSeedThresholdC c) := by
  rw [collatzExceptionalSetC_natCast_eq c (periodicSeedThresholdC c)]
  intro n ⟨hn1, S, hS, hper⟩
  refine ⟨hn1, ?_⟩
  obtain ⟨hm_pos, _, _, _, u, hu_lt, hu_eq⟩ := orbitMinC_properties hn1 hS hper
  set m := collatzOrbitMinC c n
  have hsub : (Finset.Icc 1 n).filter (fun B => perOrbitMaxC c B < n) ⊆ Finset.Icc 1 (m - 1) := by
    intro B hB
    rw [Finset.mem_filter, Finset.mem_Icc] at hB
    rw [Finset.mem_Icc]
    refine ⟨hB.1.1, ?_⟩
    by_contra hnot
    have hm_le_B : m ≤ B := by omega
    have hm_mem : m ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨hm_pos, hm_le_B⟩
    have hu_mem : u ∈ Finset.range (minimalShortcutPeriodC c m + 1) :=
      Finset.mem_range.mpr (by omega)
    have h1 : n ≤ (Finset.range (minimalShortcutPeriodC c m + 1)).sup
        (fun t => Nat.iterate (collatzShortcutC c) t m) := by
      rw [← hu_eq]
      exact Finset.le_sup (f := fun t => Nat.iterate (collatzShortcutC c) t m) hu_mem
    have h2 : (Finset.range (minimalShortcutPeriodC c m + 1)).sup
        (fun t => Nat.iterate (collatzShortcutC c) t m) ≤ perOrbitMaxC c B := by
      unfold perOrbitMaxC
      exact Finset.le_sup
        (f := fun k => (Finset.range (minimalShortcutPeriodC c k + 1)).sup
          fun t => Nat.iterate (collatzShortcutC c) t k) hm_mem
    exact absurd (le_trans h1 h2) (not_le_of_gt hB.2)
  have hcard : ((Finset.Icc 1 n).filter (fun B => perOrbitMaxC c B < n)).card ≤ m - 1 := by
    have hc := Finset.card_le_card hsub
    have hIcc : (Finset.Icc 1 (m - 1)).card = m - 1 := by simp [Nat.card_Icc]
    omega
  have hlt_nat : ((Finset.Icc 1 n).filter (fun B => perOrbitMaxC c B < n)).card < m := by omega
  unfold periodicSeedThresholdC
  exact_mod_cast hlt_nat

private lemma subset_decay_and_nat_zero {E₁ E₂ : Set ℕ} (hsub : E₁ ⊆ E₂)
    (hdec : HasDyadicShellDecay E₂) :
    HasDyadicShellDecay E₁ ∧ HasNaturalDensityZero E₁ := by
  have hdec1 : HasDyadicShellDecay E₁ := by
    unfold HasDyadicShellDecay at hdec ⊢
    refine squeeze_zero (fun _ => by unfold dyadicShellDensity; positivity) (fun _ => ?_) hdec
    unfold dyadicShellDensity dyadicShell
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Finset.card_le_card fun x hx => by
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hsub hx.2⟩
  exact ⟨hdec1, dyadic_shell_decay_implies_natural_density_zero E₁ hdec1⟩

/-- From `AllLevelTwistedFourierDecay` alone, for every odd `c : ℕ` with `c % 3 ≠ 0`:
1. `periodicSeedThresholdC c → +∞` and `periodicSeedSetC c ⊆ collatzExceptionalSetC c threshold`.
2. Both `periodicSeedSetC c` and `periodicSeedSetAboveC c` satisfy `HasDyadicShellDecay` and
   `HasNaturalDensityZero`. -/
theorem odd_c_periodic_seed_nat_density_zero_of_fourier_decay
    (hdec_all : PostTaoBridge.TwistedPrefixGoodInjectivity.AllLevelTwistedFourierDecay)
    {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    (Filter.Tendsto (periodicSeedThresholdC c) Filter.atTop Filter.atTop ∧
      periodicSeedSetC c ⊆
        OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ)
          (periodicSeedThresholdC c)) ∧
    (HasDyadicShellDecay (periodicSeedSetC c) ∧
      HasNaturalDensityZero (periodicSeedSetC c)) ∧
    (HasDyadicShellDecay (periodicSeedSetAboveC c) ∧
      HasNaturalDensityZero (periodicSeedSetAboveC c)) := by
  have hclos := (odd_c_tao_nat_density_one_closure_core hdec_all hc_odd hc3).2.2.2.1
    (periodicSeedThresholdC c) (periodicSeedThresholdC_tendsto c)
  have hall := subset_decay_and_nat_zero (periodicSeedSetC_subset_exceptional c) hclos.1
  have habove := subset_decay_and_nat_zero (periodicSeedSetAboveC_subset c) hall.1
  exact ⟨⟨periodicSeedThresholdC_tendsto c, periodicSeedSetC_subset_exceptional c⟩, hall, habove⟩

/-! ## 2. Post-Exhaustion Super-Dyadic (`δ > 1`) Effective Global Cycle Frontier -/

private lemma iter_collatzShortcutC_le_mul_pow (c t x : ℕ) (hx : 1 ≤ x) :
    Nat.iterate (collatzShortcutC c) t x ≤ (c + 2) ^ t * x := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    have hx' : 1 ≤ collatzShortcutC c x := collatzShortcutC_pos hx
    have hst : collatzShortcutC c x ≤ (c + 2) * x := by
      unfold collatzShortcutC
      split_ifs
      · nlinarith [Nat.div_le_self x 2]
      · have hmul : c ≤ c * x := Nat.le_mul_of_pos_right c hx
        nlinarith [Nat.div_mul_le_self (3 * x + c) 2]
    calc Nat.iterate (collatzShortcutC c) t (collatzShortcutC c x)
        ≤ (c + 2) ^ t * collatzShortcutC c x := ih (collatzShortcutC c x) hx'
      _ ≤ (c + 2) ^ t * ((c + 2) * x) := Nat.mul_le_mul_left _ hst
      _ = (c + 2) ^ (t + 1) * x := by rw [pow_succ']; ring

/-- Upgrading post-exhaustion non-dropping shell decay on `[2^k, 2^(k+1))` to super-dyadic
`δ > 1` yields explicit global bounds `(S_max, X_max)` on both the minimal period and the
integer height of every positive periodic `3x + c` seed. -/
theorem odd_c_post_exhaustion_super_dyadic_discharges_effective_frontier
    (c k₁ : ℕ) (δ : ℝ) (hδ : 1 < δ)
    (htail : ∀ k ≥ k₁,
      (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun n => ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)).card : ℝ) ≤
        (2 : ℝ) ^ ((1 - δ) * (k : ℝ))) :
    ∃ S_max X_max : ℕ, ∀ n S : ℕ, 1 ≤ n → 1 ≤ S →
      Nat.iterate (collatzShortcutC c) S n = n →
      minimalShortcutPeriodC c n ≤ S_max ∧ n ≤ X_max := by
  set K0 := max k₁ 1
  set S_max := (Finset.Ico 1 (2 ^ K0)).sup (minimalShortcutPeriodC c)
  refine ⟨S_max, (c + 2) ^ S_max * 2 ^ K0, fun n S hn1 hS hper => ?_⟩
  obtain ⟨hm_pos, hm_perS, hm_nondrop, hmin_eq, u, hu_lt, hu_eq⟩ :=
    orbitMinC_properties hn1 hS hper
  set m := collatzOrbitMinC c n
  have hm_lt : m < 2 ^ K0 := by
    by_contra hge
    have h2K0_le : 2 ^ K0 ≤ m := Nat.le_of_not_lt hge
    set k := Nat.log 2 m
    have hk_K0 : K0 ≤ k := Nat.le_log_of_pow_le (by decide) h2K0_le
    have hk_k1 : k₁ ≤ k := le_trans (le_max_left k₁ 1) hk_K0
    have hk_pos : 1 ≤ k := le_trans (le_max_right k₁ 1) hk_K0
    have hm_mem : m ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun x => ∀ t : ℕ, x ≤ Nat.iterate (collatzShortcutC c) t x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
        ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) m⟩, hm_nondrop⟩
    have hcard1 : (1 : ℝ) ≤
        (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun x => ∀ t : ℕ, x ≤ Nat.iterate (collatzShortcutC c) t x)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨m, hm_mem⟩
    have hbd := htail k hk_k1
    have hexp_neg : (1 - δ) * (k : ℝ) < 0 := by
      have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      nlinarith
    have hlt1 : (2 : ℝ) ^ ((1 - δ) * (k : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hexp_neg
    linarith
  have hP_le : minimalShortcutPeriodC c m ≤ S_max :=
    Finset.le_sup (f := minimalShortcutPeriodC c) (Finset.mem_Ico.mpr ⟨hm_pos, hm_lt⟩)
  have hu_le : u ≤ S_max := le_trans hu_lt.le hP_le
  have hn_le : n ≤ (c + 2) ^ S_max * 2 ^ K0 := by
    calc n = Nat.iterate (collatzShortcutC c) u m := hu_eq.symm
      _ ≤ (c + 2) ^ u * m := iter_collatzShortcutC_le_mul_pow c u m hm_pos
      _ ≤ (c + 2) ^ S_max * 2 ^ K0 :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hu_le) hm_lt.le
  exact ⟨hmin_eq ▸ hP_le, hn_le⟩

/-! ## 3. Compatibility with `3x + 5` Finite-Cycle Witnesses `{1, 5, 19, 23}` -/

private lemma minPeriod_five_eq {n P : ℕ} (hP : 1 ≤ P)
    (hper : Nat.iterate (collatzShortcutC 5) P n = n)
    (hmin : ∀ T : ℕ, 1 ≤ T → T < P → Nat.iterate (collatzShortcutC 5) T n ≠ n) :
    minimalShortcutPeriodC 5 n = P := by
  obtain ⟨h1, hle, heq⟩ := minimalShortcutPeriodC_spec hP hper
  by_contra hne
  exact hmin (minimalShortcutPeriodC 5 n) h1 (lt_of_le_of_ne hle hne) heq

/-- Explicit `3x + 5` trap-witness compatibility:
- `1, 5, 19, 23 ∈ periodicSeedSetC 5` with exact minimal periods `3, 2, 5, 5`;
- `19, 23 ∈ periodicSeedSetAboveC 5` (strictly above `c = 5`);
- any finite non-dropping horizon `X₀` obeys the post-exhaustion super-dyadic tail hypothesis
  for every `δ > 1` and every `k₁` with `X₀ < 2 ^ k₁`. -/
theorem five_periodic_seed_witnesses_and_frontier_compatibility :
    (1 ∈ periodicSeedSetC 5 ∧ 5 ∈ periodicSeedSetC 5 ∧
      19 ∈ periodicSeedSetAboveC 5 ∧ 23 ∈ periodicSeedSetAboveC 5) ∧
    (minimalShortcutPeriodC 5 1 = 3 ∧ minimalShortcutPeriodC 5 5 = 2 ∧
      minimalShortcutPeriodC 5 19 = 5 ∧ minimalShortcutPeriodC 5 23 = 5) ∧
    (collatzOrbitMinC 5 1 = 1 ∧ collatzOrbitMinC 5 19 = 19 ∧ collatzOrbitMinC 5 23 = 23) ∧
    (∀ (c X₀ k₁ : ℕ) (δ : ℝ), X₀ < 2 ^ k₁ →
      (∀ n : ℕ, 1 ≤ n → (∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n) → n ≤ X₀) →
      ∀ k ≥ k₁,
        (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)).card : ℝ) ≤
          (2 : ℝ) ^ ((1 - δ) * (k : ℝ))) := by
  have hp1 : Nat.iterate (collatzShortcutC 5) 3 1 = 1 := by decide
  have hp5 : Nat.iterate (collatzShortcutC 5) 2 5 = 5 := by decide
  have hp19 : Nat.iterate (collatzShortcutC 5) 5 19 = 19 := by decide
  have hp23 : Nat.iterate (collatzShortcutC 5) 5 23 = 23 := by decide
  have hm1 : minimalShortcutPeriodC 5 1 = 3 := minPeriod_five_eq (by decide) hp1 (by
    intro T h1 hlt; interval_cases T <;> decide)
  have hm5 : minimalShortcutPeriodC 5 5 = 2 := minPeriod_five_eq (by decide) hp5 (by
    intro T h1 hlt; interval_cases T; decide)
  have hm19 : minimalShortcutPeriodC 5 19 = 5 := minPeriod_five_eq (by decide) hp19 (by
    intro T h1 hlt; interval_cases T <;> decide)
  have hm23 : minimalShortcutPeriodC 5 23 = 5 := minPeriod_five_eq (by decide) hp23 (by
    intro T h1 hlt; interval_cases T <;> decide)
  refine ⟨⟨⟨by decide, 3, by decide, hp1⟩, ⟨by decide, 2, by decide, hp5⟩,
    ⟨by decide, 5, by decide, hp19⟩, ⟨by decide, 5, by decide, hp23⟩⟩,
    ⟨hm1, hm5, hm19, hm23⟩,
    ⟨collatzOrbitMinC_five_one, collatzOrbitMinC_five_nineteen, collatzOrbitMinC_five_twentythree⟩,
    fun c X₀ k₁ δ hX₀ hbd k hk => ?_⟩
  have hemp : (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun n => ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro n hn hnd
    rw [Finset.mem_Ico] at hn
    have h1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by decide)) hn.1
    have hle := hbd n h1 hnd
    have hpow : 2 ^ k₁ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  rw [hemp, Finset.card_empty, Nat.cast_zero]
  positivity

/-! ## 4. Quantitative Logarithmic-Density Decay from Stabilisation -/

private lemma bernoulli_rpow_nat (α : ℝ) (hα : 1 < α) (k : ℕ) :
    1 + (k : ℝ) * (α - 1) ≤ α ^ (k : ℝ) := by
  rw [Real.rpow_natCast]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have hnn : 0 ≤ (k : ℝ) * (α - 1) := mul_nonneg (Nat.cast_nonneg k) (by linarith)
    exact le_trans (by push_cast; nlinarith) (mul_le_mul_of_nonneg_right ih (by linarith))

private lemma geom_half_sum_le_two (N : ℕ) :
    ∑ a ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ a ≤ 2 := by
  have hid : ∀ M : ℕ, ∑ a ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ a = 2 - (1 / 2 : ℝ) ^ M := by
    intro M
    induction M with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hid N]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
  linarith


private lemma oddC_even_to_odd_logWeight_le {c : ℕ} (hc_odd : c % 2 = 1) (B N : ℕ) :
    let E_B := OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) (fun _ => (B : ℝ))
    let OddBad : Set ℕ := {n : ℕ | n % 2 = 1 ∧ ¬ ∃ t : ℕ, (syrOddStepC c)^[t] n ≤ B}
    logWeight E_B N ≤ 2 * logWeight OddBad N := by
  intro E_B OddBad
  have hEB_sub : ∀ n ∈ (Finset.Ico 1 (N + 1)).filter (· ∈ E_B),
      n / 2 ^ v2 n ∈ (Finset.Ico 1 (N + 1)).filter (· ∈ OddBad) ∧ v2 n ∈ Finset.range (N + 1) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    rcases hn with ⟨⟨hn1, hnN⟩, hnE⟩
    dsimp only [E_B] at hnE
    rw [collatzExceptionalSetC_natCast_eq c (fun _ => (B : ℝ))] at hnE
    have hB_lt : B < collatzOrbitMinC c n := by exact Nat.cast_lt.mp hnE.2
    have hn_bad : ¬ CollatzReachesLeC c B n := by
      rw [collatzReachesLeC_iff_min_le]; omega
    set a := v2 n
    set m := n / 2 ^ a
    have ha_eq : 2 ^ a * m = n := Nat.mul_div_cancel' (two_pow_v2_dvd hn1)
    have hm_odd : m % 2 = 1 := div_two_pow_v2_odd hn1
    have hm_pos : 1 ≤ m := by
      have : 0 < m := Nat.div_pos (Nat.le_of_dvd hn1 (two_pow_v2_dvd hn1)) (by positivity)
      omega
    have hm_le : m ≤ N := by
      have h2a : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
      nlinarith [ha_eq]
    have ha_lt : a < N + 1 := by
      by_contra hgt
      have h2N : 2 ^ (N + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
      have hprod : 2 ^ a ≤ n := by nlinarith [ha_eq, hm_pos]
      have hNlt : N + 1 < 2 ^ (N + 1) := Nat.lt_two_pow_self
      omega
    have hm_bad : ¬ ∃ t : ℕ, (syrOddStepC c)^[t] m ≤ B := by
      rintro ⟨t, ht⟩
      have hmin_n : collatzOrbitMinC c n ≤ B := calc
        collatzOrbitMinC c n = collatzOrbitMinC c (2 ^ a * m) := by rw [ha_eq]
        _ ≤ collatzOrbitMinC c m := collatzOrbitMinC_pow2_mul_le c a m
        _ ≤ collatzOrbitMinC c ((syrOddStepC c)^[t] m) :=
            collatzOrbitMinC_le_syrOddStepC_iter hc_odd t m hm_pos hm_odd
        _ ≤ (syrOddStepC c)^[t] m := collatzOrbitMinC_le_iterate c _ 0
        _ ≤ B := ht
      exact hn_bad ((collatzReachesLeC_iff_min_le c B n).mpr hmin_n)
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm_pos, by omega⟩, hm_odd, hm_bad⟩,
      Finset.mem_range.mpr ha_lt⟩
  let S_E := (Finset.Ico 1 (N + 1)).filter (· ∈ E_B)
  let S_O := (Finset.Ico 1 (N + 1)).filter (· ∈ OddBad)
  have hmaps : Set.MapsTo (fun n => (v2 n, n / 2 ^ v2 n)) (S_E : Set ℕ)
      ((Finset.range (N + 1) ×ˢ S_O : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro n hn
    have h := hEB_sub n (Finset.mem_coe.mp hn)
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨h.2, h.1⟩)
  have hinj : Set.InjOn (fun n => (v2 n, n / 2 ^ v2 n)) (S_E : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hn₁)).1).1
    have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hn₂)).1).1
    have hmul : 2 ^ v2 n₁ * (n₁ / 2 ^ v2 n₁) = 2 ^ v2 n₂ * (n₂ / 2 ^ v2 n₂) :=
      congrArg (fun p : ℕ × ℕ => 2 ^ p.1 * p.2) heq
    calc n₁ = 2 ^ v2 n₁ * (n₁ / 2 ^ v2 n₁) := (Nat.mul_div_cancel' (two_pow_v2_dvd h1)).symm
      _ = 2 ^ v2 n₂ * (n₂ / 2 ^ v2 n₂) := hmul
      _ = n₂ := Nat.mul_div_cancel' (two_pow_v2_dvd h2)
  have hlogW_E : logWeight E_B N = ∑ n ∈ S_E, (1 : ℝ) / (n : ℝ) := by
    unfold logWeight; dsimp only [S_E]; rw [Finset.sum_filter]
  have hlogW_O : logWeight OddBad N = ∑ m ∈ S_O, (1 : ℝ) / (m : ℝ) := by
    unfold logWeight; dsimp only [S_O]; rw [Finset.sum_filter]; convert rfl
  have hsum_le : logWeight E_B N ≤
      ∑ am ∈ Finset.range (N + 1) ×ˢ S_O, (1 / 2 : ℝ) ^ am.1 * (1 / (am.2 : ℝ)) := by
    have hstep1 : logWeight E_B N =
        ∑ n ∈ S_E, (1 / 2 : ℝ) ^ (v2 n) * (1 / ((n / 2 ^ v2 n : ℕ) : ℝ)) := by
      rw [hlogW_E]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
      have ha_eq : 2 ^ v2 n * (n / 2 ^ v2 n) = n := Nat.mul_div_cancel' (two_pow_v2_dvd hn1)
      have hR : (n : ℝ) = (2 : ℝ) ^ (v2 n) * ((n / 2 ^ v2 n : ℕ) : ℝ) := by
        exact_mod_cast ha_eq.symm
      have hm_ne : ((n / 2 ^ v2 n : ℕ) : ℝ) ≠ 0 := by
        have : 0 < n / 2 ^ v2 n := Nat.div_pos (Nat.le_of_dvd hn1 (two_pow_v2_dvd hn1)) (by positivity)
        exact_mod_cast this.ne'
      rw [hR]; field_simp [hm_ne]; rw [← mul_pow]; norm_num
    calc logWeight E_B N
        = ∑ n ∈ S_E, (1 / 2 : ℝ) ^ (v2 n) * (1 / ((n / 2 ^ v2 n : ℕ) : ℝ)) := hstep1
      _ = ∑ am ∈ S_E.image (fun n => (v2 n, n / 2 ^ v2 n)),
            (1 / 2 : ℝ) ^ am.1 * (1 / (am.2 : ℝ)) :=
          (Finset.sum_image (f := fun am : ℕ × ℕ => (1 / 2 : ℝ) ^ am.1 * (1 / (am.2 : ℝ)))
            (fun n₁ hn₁ n₂ hn₂ heq => hinj (Finset.mem_coe.mpr hn₁) (Finset.mem_coe.mpr hn₂) heq)).symm
      _ ≤ ∑ am ∈ Finset.range (N + 1) ×ˢ S_O, (1 / 2 : ℝ) ^ am.1 * (1 / (am.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun am ham => by
              rcases Finset.mem_image.mp ham with ⟨n, hn, rfl⟩
              exact hmaps hn)
            (fun _ _ _ => by positivity)
  have hprod : ∑ am ∈ Finset.range (N + 1) ×ˢ S_O, (1 / 2 : ℝ) ^ am.1 * (1 / (am.2 : ℝ)) =
      (∑ a ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ a) * logWeight OddBad N := by
    rw [Finset.sum_product, hlogW_O, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum S_O (fun m => (1 : ℝ) / (m : ℝ)) ((1 / 2 : ℝ) ^ a)).symm
  rw [hprod] at hsum_le
  exact hsum_le.trans (mul_le_mul_of_nonneg_right (geom_half_sum_le_two N)
    (logWeight_nonneg OddBad N))

/-! ## 2. Quantitative Logarithmic-Density Decay from Stabilisation -/

/-- Quantitative version of `firstPassageStabilizationC_implies_taoTheorem13HarmonicC`:
yields explicit `α > 1`, `β > 0`, `C₁ > 0`, `X₁ ≥ exp 4` such that for every `x₀ ≥ X₁`
and every `N ≥ ⌈x₀^α⌉₊ + 1`, the logarithmic density of `{n | ⌊x₀⌋₊ < collatzOrbitAbsMinC c n}`
up to `N` is bounded by `2 * logNorm ⌈x₀^α⌉₊ / logNorm N + C₁ * (log x₀)^(-β)`. -/
theorem odd_c_quantitative_log_density_rate_of_stabilization {c : ℕ} (hc_odd : c % 2 = 1)
    (hStab : SyracuseFirstPassageStabilizationC c) :
    ∃ (α β C₁ X₁ : ℝ), 1 < α ∧ 0 < β ∧ 0 < C₁ ∧ Real.exp 4 ≤ X₁ ∧
      ∀ x₀ : ℝ, X₁ ≤ x₀ → ∀ N : ℕ, ⌈x₀ ^ α⌉₊ + 1 ≤ N →
        logDensityAt
          (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) (fun _ => (⌊x₀⌋₊ : ℝ)))
          N ≤
          2 * logNorm ⌈x₀ ^ α⌉₊ / logNorm N + C₁ * (Real.log x₀) ^ (-β) := by
  obtain ⟨α, β, C, X₀, hα, hβ, hC, hX₀, hprop⟩ := hStab
  have hα_pos : 0 < α := by linarith
  have hr_lt : α ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hα (by linarith)
  let M_geo : ℝ := 1 + (1 - α ^ (-β))⁻¹
  have hM_pos : 0 < M_geo := by linarith [inv_pos.mpr (by linarith : 0 < 1 - α ^ (-β))]
  let L_min : ℝ := max (max (Real.log X₀) 4) (4 / (α - 1))
  let X₁ : ℝ := Real.exp L_min
  let C₁ : ℝ := 4 * α * C * M_geo
  have hX₁_ge_e4 : Real.exp 4 ≤ X₁ := Real.exp_le_exp.mpr (le_trans (le_max_right _ _) (le_max_left _ _))
  refine ⟨α, β, C₁, X₁, hα, hβ, by positivity, hX₁_ge_e4, fun x₀ hx₀ N hN => ?_⟩
  let L₀ : ℝ := Real.log x₀
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le (Real.exp_pos _) (le_trans hX₁_ge_e4 hx₀)
  have hL₀_ge : L_min ≤ L₀ := by
    have hlog := Real.log_le_log (Real.exp_pos L_min) hx₀
    rwa [Real.log_exp] at hlog
  have hx₀_ge_X₀ : X₀ ≤ x₀ := by
    have h1 : Real.log X₀ ≤ L₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL₀_ge
    simpa [L₀, Real.exp_log (by linarith : 0 < X₀), Real.exp_log hx₀_pos] using
      Real.exp_le_exp.mpr h1
  have hL₀_ge4 : 4 ≤ L₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL₀_ge
  have hL₀_gap : 4 / (α - 1) ≤ L₀ := le_trans (le_max_right _ _) hL₀_ge
  have hx₀_gt1 : 1 < x₀ := (Real.log_pos_iff hx₀_pos.le).mp (by linarith)
  let δ : ℝ := C * M_geo * L₀ ^ (-β)
  have hδ_pos : 0 < δ := by positivity
  let x_j : ℕ → ℝ := fun j => x₀ ^ (α ^ (j : ℝ))
  let B : ℕ := ⌊x₀⌋₊
  have hx_ge : ∀ j : ℕ, x₀ ≤ x_j j := fun j =>
    calc x₀ = x₀ ^ (1 : ℝ) := (Real.rpow_one x₀).symm
      _ ≤ x₀ ^ (α ^ (j : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx₀_gt1.le
          (by rw [Real.rpow_natCast]; exact one_le_pow₀ hα.le)
  have hx_mono : ∀ j : ℕ, x_j j ≤ x_j (j + 1) := fun j => by
    dsimp [x_j]; rw [← rpow_alpha_succ_of_one_lt hx₀_pos hα j]
    exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith [hx_ge j]) hα.le)
  let P : ℕ → Option ℕ → ℝ := fun j =>
    passDistC c B (oddShellPMF (x_j (j + 1)) α) (oddShell (x_j (j + 1)) α)
  have hstep_tv : ∀ r : ℕ, optTvDist B (P r) (P (r + 1)) ≤ C * L₀ ^ (-β) * (α ^ (-β)) ^ r := by
    intro r; let B₁ := ⌊x_j r⌋₊; have hB_le : B ≤ B₁ := Nat.floor_mono (hx_ge r)
    have hPr : P r = bindPassC c B B₁
        (passDistC c B₁ (oddShellPMF (x_j (r + 1)) α) (oddShell (x_j (r + 1)) α)) :=
      funext (passDistC_bind_eq c hB_le _ _)
    have hPr1 : P (r + 1) = bindPassC c B B₁
        (passDistC c B₁ (oddShellPMF (x_j (r + 2)) α) (oddShell (x_j (r + 2)) α)) :=
      funext (passDistC_bind_eq c hB_le _ _)
    have hstab := (hprop (x_j r) (le_trans hx₀_ge_X₀ (hx_ge r))).2
    rw [rpow_alpha_succ_of_one_lt hx₀_pos hα r, rpow_alpha_sq_of_one_lt hx₀_pos hα r] at hstab
    have hlog_neg : (Real.log (x_j r)) ^ (-β) = L₀ ^ (-β) * (α ^ (-β)) ^ r := by
      rw [show Real.log (x_j r) = α ^ (r : ℝ) * L₀ from Real.log_rpow hx₀_pos _,
        Real.mul_rpow (Real.rpow_nonneg hα_pos.le _) (by linarith),
        show (α ^ (r : ℝ)) ^ (-β) = (α ^ (-β)) ^ r by
          rw [← Real.rpow_mul hα_pos.le, mul_comm (r : ℝ) (-β), Real.rpow_mul hα_pos.le,
            Real.rpow_natCast],
        mul_comm]
    rw [hPr, hPr1]
    exact (optTvDist_bind_passOptC_le c B B₁ _ _).trans (hstab.trans_eq (by rw [hlog_neg]; ring))
  have hPj_tv : ∀ j : ℕ, optTvDist B (P 0) (P j) ≤ ∑ r ∈ Finset.range j, optTvDist B (P r) (P (r + 1)) :=
    fun j => by
      induction j with
      | zero => simp [optTvDist]
      | succ j ih =>
        rw [Finset.sum_range_succ]
        exact (optTvDist_triangle B _ _ _).trans (add_le_add ih le_rfl)
  have hPj_none : ∀ j : ℕ, P j none ≤ δ := fun j => by
    have hP0 : P 0 none ≤ C * L₀ ^ (-β) := by
      simpa [P, B, x_j, L₀] using (hprop x₀ hx₀_ge_X₀).1
    have hdiff : P j none ≤ P 0 none + optTvDist B (P 0) (P j) := by
      linarith [(abs_le.mp (abs_sub_none_le_optTvDist B (P 0) (P j))).1]
    have hsum := ((Finset.sum_le_sum fun r (_ : r ∈ Finset.range j) => hstep_tv r).trans_eq
      (Finset.mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left (geom_alpha_pow_sum_bound α β hα hβ j) (by positivity))
    dsimp [δ, M_geo]
    linarith [hPj_tv j]
  have hshell_bad : ∀ j : ℕ,
      (∑ n ∈ oddShell (x_j (j + 1)) α, if ¬ ∃ t : ℕ, (syrOddStepC c)^[t] n ≤ B then (n : ℝ)⁻¹ else 0) ≤
        δ * oddShellWeight (x_j (j + 1)) α := fun j => by
    have hgap' : ⌈x_j (j + 1)⌉₊ + 2 ≤ ⌈(x_j (j + 1)) ^ α⌉₊ := by
      rw [rpow_alpha_succ_of_one_lt hx₀_pos hα (j + 1)]
      have hlog_j1 : 4 / (α - 1) ≤ Real.log (x_j (j + 1)) := by
        rw [show Real.log (x_j (j + 1)) = α ^ ((j + 1 : ℕ) : ℝ) * L₀ from Real.log_rpow hx₀_pos _]
        nlinarith [hL₀_gap, show 0 ≤ 4 / (α - 1) by positivity,
          show 1 ≤ α ^ ((j + 1 : ℕ) : ℝ) by rw [Real.rpow_natCast]; exact one_le_pow₀ hα.le]
      have hmul_sub : 4 ≤ (α - 1) * Real.log (x_j (j + 1)) := by
        have := mul_le_mul_of_nonneg_left hlog_j1 (by linarith : 0 ≤ α - 1)
        have : (α - 1) * (4 / (α - 1)) = 4 := by field_simp
        linarith
      have hexp4 : (5 : ℝ) ≤ x_j (j + 1) ^ (α - 1) := by
        have he := Real.exp_le_exp.mpr hmul_sub
        rw [← Real.log_rpow (by linarith [hx_ge (j + 1)] : 0 < x_j (j + 1)),
          Real.exp_log (Real.rpow_pos_of_pos (by linarith [hx_ge (j + 1)] : 0 < x_j (j + 1)) _)] at he
        linarith [Real.add_one_lt_exp (by norm_num : (4 : ℝ) ≠ 0)]
      have hprod : x_j (j + 2) = x_j (j + 1) * x_j (j + 1) ^ (α - 1) := by
        dsimp [x_j]; rw [← rpow_alpha_succ_of_one_lt hx₀_pos hα (j + 1)]
        have hpx : 0 < x₀ ^ α ^ ((j + 1 : ℕ) : ℝ) := by linarith [hx_ge (j + 1)]
        rw [show (x₀ ^ α ^ ((j + 1 : ℕ) : ℝ)) ^ α = (x₀ ^ α ^ ((j + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) + (α - 1)) by congr 1; ring,
          Real.rpow_add hpx, Real.rpow_one]
      have hc1 : (⌈x_j (j + 1)⌉₊ : ℝ) < x_j (j + 1) + 1 :=
        Nat.ceil_lt_add_one (by linarith [hx_ge (j + 1)])
      have hreal : (⌈x_j (j + 1)⌉₊ : ℝ) + 2 ≤ (⌈x_j (j + 2)⌉₊ : ℝ) := by
        nlinarith [hx_ge (j + 1), Nat.le_ceil (x_j (j + 2))]
      have hnat : ⌈x_j (j + 1)⌉₊ + 2 ≤ ⌈x_j (j + 2)⌉₊ := by exact_mod_cast hreal
      exact hnat
    have hw_pos := oddShellWeight_pos (by linarith [hx_ge (j + 1)]) hgap'
    have hP_eq : P j none * oddShellWeight (x_j (j + 1)) α =
        ∑ n ∈ oddShell (x_j (j + 1)) α, if ¬ ∃ t : ℕ, (syrOddStepC c)^[t] n ≤ B then (n : ℝ)⁻¹ else 0 := by
      dsimp [P, passDistC, oddShellPMF]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      by_cases hnone : passOptC c B n = none
      · have hw_ne := hw_pos.ne'
        simp [hnone, hn, (passOptC_eq_none_iff c B n).mp hnone]; field_simp
      · have hex : ∃ t : ℕ, (syrOddStepC c)^[t] n ≤ B := by
          by_contra hc_not; exact hnone ((passOptC_eq_none_iff c B n).mpr hc_not)
        simp [hnone, hex]
    rw [← hP_eq]; exact mul_le_mul_of_nonneg_right (hPj_none j) hw_pos.le
  have hx1_eq : x_j 1 = x₀ ^ α := by simp [x_j]
  have hN_x1 : ⌈x_j 1⌉₊ + 1 ≤ N := by simpa [hx1_eq] using hN
  have hx1_lt_N : x_j 1 < (N : ℝ) := by
    have : (⌈x_j 1⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN_x1
    linarith [Nat.le_ceil (x_j 1)]
  have hN_pos : 1 ≤ N := by omega
  have hlogN_ge4 : 4 ≤ Real.log (N : ℝ) := by
    have h1 : Real.log (x_j 1) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by linarith [hx_ge 1]) hx1_lt_N.le
    rw [hx1_eq, Real.log_rpow hx₀_pos] at h1
    nlinarith
  have hex_gt : ∃ k : ℕ, (N : ℝ) < x_j (k + 1) := by
    let M_k : ℕ := Nat.ceil (((N : ℝ) / L₀) / (α - 1)) + 1
    refine ⟨M_k, ?_⟩
    have hpos1 : 0 < α - 1 := by linarith
    have hpos2 : 0 < L₀ := by linarith
    have h1 : (N : ℝ) < (M_k : ℝ) * (α - 1) * L₀ := by
      have : ((N : ℝ) / L₀) / (α - 1) < (M_k : ℝ) := by
        dsimp [M_k]; push_cast; linarith [Nat.le_ceil (((N : ℝ) / L₀) / (α - 1))]
      calc (N : ℝ) = (((N : ℝ) / L₀) / (α - 1)) * (α - 1) * L₀ := by field_simp
        _ < _ := by nlinarith [mul_pos hpos1 hpos2]
    have h2 : (M_k : ℝ) * (α - 1) * L₀ < α ^ ((M_k + 1 : ℕ) : ℝ) * L₀ :=
      mul_lt_mul_of_pos_right
        (by have := bernoulli_rpow_nat α hα (M_k + 1); push_cast at this ⊢; linarith) hpos2
    have hlog_x : Real.log (x_j (M_k + 1)) = α ^ ((M_k + 1 : ℕ) : ℝ) * L₀ := by
      dsimp [x_j]; rw [Real.log_rpow hx₀_pos]
    exact (Real.log_lt_log_iff (by positivity) (by linarith [hx_ge (M_k + 1)])).mp
      (by linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < N)])
  let J := Nat.find hex_gt
  have hJ_gt : (N : ℝ) < x_j (J + 1) := Nat.find_spec hex_gt
  have hJ_pos : 1 ≤ J := by by_contra h0; rw [show J = 0 by omega, zero_add] at hJ_gt; linarith
  have hxJ_le_N : x_j J ≤ (N : ℝ) := by
    by_contra hgt
    have := Nat.find_min hex_gt (show J - 1 < J by omega)
    rw [show J - 1 + 1 = J by omega] at this
    exact this (not_le.mp hgt)
  have hN_lt_ceil : N < ⌈x_j (J + 1)⌉₊ := by exact_mod_cast lt_of_lt_of_le hJ_gt (Nat.le_ceil _)
  let OddBad : Set ℕ := {n : ℕ | n % 2 = 1 ∧ ¬ ∃ t : ℕ, (syrOddStepC c)^[t] n ≤ B}
  have hc_mono : ∀ r : ℕ, ⌈x_j r⌉₊ ≤ ⌈x_j (r + 1)⌉₊ := fun r => Nat.ceil_mono (hx_mono r)
  have hle_1_J1 : ⌈x_j 1⌉₊ ≤ ⌈x_j (J + 1)⌉₊ := by
    have : ∀ d : ℕ, ⌈x_j 1⌉₊ ≤ ⌈x_j (1 + d)⌉₊ := fun d => by
      induction d with | zero => simp | succ d ih => exact ih.trans (hc_mono _)
    simpa [Nat.add_comm] using this J
  have hblocks : ∀ (g : ℕ → ℝ) (K : ℕ), 1 ≤ K →
      ∑ n ∈ Finset.Ico ⌈x_j 1⌉₊ ⌈x_j (K + 1)⌉₊, g n =
        ∑ j ∈ Finset.range K, ∑ n ∈ Finset.Ico ⌈x_j (j + 1)⌉₊ ⌈x_j (j + 2)⌉₊, g n := fun g K hK => by
    induction K with
    | zero => omega
    | succ K ih =>
      rcases Nat.eq_or_lt_of_le hK with h1 | hgt
      · rw [show K = 0 by omega]; simp
      · rw [Finset.sum_range_succ, ← ih (by omega)]
        have hle1 : ⌈x_j 1⌉₊ ≤ ⌈x_j (K + 1)⌉₊ := by
          clear ih hK hgt
          induction K with | zero => exact le_rfl | succ K ihk => exact ihk.trans (hc_mono _)
        exact (Finset.sum_Ico_consecutive g hle1 (hc_mono _)).symm
  have hodd_wt_le : logWeight OddBad N ≤ logNorm ⌈x_j 1⌉₊ + δ * logNorm ⌈x_j (J + 1)⌉₊ := by
    have hmonoN : logWeight OddBad N ≤
        ∑ n ∈ Finset.Ico 1 ⌈x_j (J + 1)⌉₊, if n ∈ OddBad then (n : ℝ)⁻¹ else 0 := by
      unfold logWeight
      calc _ = ∑ n ∈ Finset.Ico 1 (N + 1), (if n ∈ OddBad then (n : ℝ)⁻¹ else 0) :=
            Finset.sum_congr rfl fun n _ => by by_cases h : n ∈ OddBad <;> simp [h, one_div]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Ico_subset_Ico_right (Nat.succ_le_of_lt hN_lt_ceil))
            (fun _ _ _ => by split_ifs; positivity; exact le_rfl)
    have hpref1 : 1 ≤ ⌈x_j 1⌉₊ := by
      exact_mod_cast le_trans (by linarith [hx_ge 1] : (1 : ℝ) ≤ x_j 1) (Nat.le_ceil _)
    have hsplit := (Finset.sum_Ico_consecutive
      (fun n : ℕ => if n ∈ OddBad then (n : ℝ)⁻¹ else 0) hpref1 hle_1_J1).symm
    have hpref_le : ∑ n ∈ Finset.Ico 1 ⌈x_j 1⌉₊, (if n ∈ OddBad then (n : ℝ)⁻¹ else 0) ≤
        logNorm ⌈x_j 1⌉₊ := by
      unfold logNorm
      exact (Finset.sum_le_sum fun _ _ => by split_ifs; rw [one_div]; positivity).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
          (fun _ _ _ => by positivity))
    have htail_le : ∑ n ∈ Finset.Ico ⌈x_j 1⌉₊ ⌈x_j (J + 1)⌉₊, (if n ∈ OddBad then (n : ℝ)⁻¹ else 0) ≤
        δ * logNorm ⌈x_j (J + 1)⌉₊ := by
      rw [hblocks _ J hJ_pos]
      have hterm : ∀ j ∈ Finset.range J,
          ∑ n ∈ Finset.Ico ⌈x_j (j + 1)⌉₊ ⌈x_j (j + 2)⌉₊, (if n ∈ OddBad then (n : ℝ)⁻¹ else 0) ≤
            δ * oddShellWeight (x_j (j + 1)) α := fun j _ => by
        have heq : ∑ n ∈ Finset.Ico ⌈x_j (j + 1)⌉₊ ⌈x_j (j + 2)⌉₊, (if n ∈ OddBad then (n : ℝ)⁻¹ else 0) =
            ∑ n ∈ oddShell (x_j (j + 1)) α, if ¬ ∃ t : ℕ, (syrOddStepC c)^[t] n ≤ B then (n : ℝ)⁻¹ else 0 := by
          dsimp [oddShell]
          rw [rpow_alpha_succ_of_one_lt hx₀_pos hα (j + 1), Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => ?_
          by_cases hodd : n % 2 = 1 <;> simp [OddBad, hodd]
        rw [heq]; exact hshell_bad j
      have hw_sum : ∑ j ∈ Finset.range J, oddShellWeight (x_j (j + 1)) α ≤ logNorm ⌈x_j (J + 1)⌉₊ := by
        calc ∑ j ∈ Finset.range J, oddShellWeight (x_j (j + 1)) α
            ≤ ∑ j ∈ Finset.range J, ∑ n ∈ Finset.Ico ⌈x_j (j + 1)⌉₊ ⌈x_j (j + 2)⌉₊, (n : ℝ)⁻¹ :=
              Finset.sum_le_sum fun j _ => by
                dsimp [oddShellWeight, oddShell]; rw [rpow_alpha_succ_of_one_lt hx₀_pos hα (j + 1)]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => by positivity)
          _ = ∑ n ∈ Finset.Ico ⌈x_j 1⌉₊ ⌈x_j (J + 1)⌉₊, (n : ℝ)⁻¹ := (hblocks _ J hJ_pos).symm
          _ ≤ logNorm ⌈x_j (J + 1)⌉₊ := by
              unfold logNorm
              exact (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Ico_subset_Ico hpref1 (Nat.le_succ _)) (fun _ _ _ => by positivity)).trans_eq
                (Finset.sum_congr rfl fun _ _ => (one_div _).symm)
      calc _ ≤ ∑ j ∈ Finset.range J, δ * oddShellWeight (x_j (j + 1)) α := Finset.sum_le_sum hterm
        _ = δ * ∑ j ∈ Finset.range J, oddShellWeight (x_j (j + 1)) α := (Finset.mul_sum _ _ _).symm
        _ ≤ δ * logNorm ⌈x_j (J + 1)⌉₊ := mul_le_mul_of_nonneg_left hw_sum hδ_pos.le
    linarith [hmonoN, hsplit, hpref_le, htail_le]
  have hlog_J1 : logNorm ⌈x_j (J + 1)⌉₊ ≤ 2 * α * logNorm N := by
    have hxj1_le : x_j (J + 1) ≤ (N : ℝ) ^ α := by
      dsimp [x_j]; rw [← rpow_alpha_succ_of_one_lt hx₀_pos hα J]
      exact Real.rpow_le_rpow (by linarith [hx_ge J]) hxJ_le_N hα_pos.le
    have hceil_le : (⌈x_j (J + 1)⌉₊ : ℝ) ≤ 2 * (N : ℝ) ^ α := by
      have hc : (⌈x_j (J + 1)⌉₊ : ℝ) < x_j (J + 1) + 1 :=
        Nat.ceil_lt_add_one (by linarith [hx_ge (J + 1)])
      have hNa1 : (1 : ℝ) ≤ (N : ℝ) ^ α := Real.one_le_rpow (by exact_mod_cast hN_pos) hα_pos.le
      linarith
    have hlog_2 : Real.log 2 ≤ 1 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
        _ = 1 := Real.log_exp 1
    have hceil_pos : 1 ≤ ⌈x_j (J + 1)⌉₊ := by omega
    calc logNorm ⌈x_j (J + 1)⌉₊
        ≤ 1 + Real.log (⌈x_j (J + 1)⌉₊ : ℝ) := logNorm_le_one_add_log hceil_pos
      _ ≤ 1 + Real.log (2 * (N : ℝ) ^ α) := by
          linarith [Real.log_le_log (by positivity : (0 : ℝ) < (⌈x_j (J + 1)⌉₊ : ℝ)) hceil_le]
      _ = 1 + Real.log 2 + α * Real.log (N : ℝ) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by positivity)]; ring
      _ ≤ 2 * α * Real.log (N : ℝ) := by nlinarith
      _ ≤ 2 * α * logNorm N :=
          mul_le_mul_of_nonneg_left (log_le_logNorm hN_pos) (by positivity)
  have hlogN_pos : 0 < logNorm N := logNorm_pos_of_pos hN_pos
  have hwt_E := oddC_even_to_odd_logWeight_le hc_odd B N
  have hcomb : logWeight
      (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) (fun _ => (B : ℝ))) N ≤
      2 * logNorm ⌈x₀ ^ α⌉₊ + C₁ * L₀ ^ (-β) * logNorm N := by
    rw [← hx1_eq]
    have h1 : logWeight OddBad N ≤ logNorm ⌈x_j 1⌉₊ + δ * (2 * α * logNorm N) := by
      linarith [hodd_wt_le, mul_le_mul_of_nonneg_left hlog_J1 hδ_pos.le]
    dsimp [C₁, δ] at h1 ⊢
    linarith [hwt_E]
  unfold logDensityAt
  calc logWeight
        (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) (fun _ => (B : ℝ))) N /
        logNorm N
      ≤ (2 * logNorm ⌈x₀ ^ α⌉₊ + C₁ * L₀ ^ (-β) * logNorm N) / logNorm N :=
        div_le_div_of_nonneg_right hcomb hlogN_pos.le
    _ = 2 * logNorm ⌈x₀ ^ α⌉₊ / logNorm N + C₁ * L₀ ^ (-β) := by
        field_simp [hlogN_pos.ne']


end PostTaoBridge.OddCPeriodicSeedFrontierCore

/- APAF Bioinformatics | OddCPeriodicSeedFrontierCore.lean | Approved | 2026-12-26 -/
