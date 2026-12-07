/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OrliczGreenTauberianBridge
import PostTaoBridge.SyracuseMutualInfoCriteria
import PostTaoBridge.ConditionalCycleFiniteness
import PostTaoBridge.TwoThreeAdicResonanceDecoupling

/-!
# Campaign 15 Pillar AB (Part 2): Unified Forward Syracuse `(R_s, A_s)` Bulk-to-Cycle Frontier Bridge

Unifies the pre-exhaustion Tier-3B `L log L` Orlicz / mutual-information regularity framework
(`OrliczGreenTauberianBridge`, `SyracuseMutualInfoCriteria`) with periodic cycle-seed density,
post-exhaustion super-dyadic (`δ > 1`) global cycle ceilings (`ConditionalCycleFiniteness`), and
the canonical `ZMod (3 ^ s)` operator `foldSyrZMod` (`TwoThreeAdicResonanceDecoupling`):

1. **`orlicz_tier3b_implies_periodic_seed_nat_density_zero`:**
   Constructs an explicit diverging step threshold `periodicSeedThreshold` (`→ +∞`) capturing
   every non-trivial periodic Collatz seed `n ≥ 3` (`nontrivialPeriodicSeedSet ⊆ collatzExceptionalSet periodicSeedThreshold`),
   proving that Tier-3B (`∀ f → +∞, HasDyadicShellDecay (collatzExceptionalSet f)`) and uniform
   `L log L` Orlicz boundedness force `HasDyadicShellDecay nontrivialPeriodicSeedSet ∧ HasNaturalDensityZero nontrivialPeriodicSeedSet`.
2. **`post_exhaustion_super_dyadic_orlicz_discharges_effective_frontier`:**
   Upgrades post-exhaustion super-dyadic (`δ > 1`) non-dropping shell decay on `[2^k, 2^(k+1))`
   to an explicit global pair `(S_max, X_max)` bounding **all** positive periodic Collatz seeds
   (`minimalShortcutPeriod n ≤ S_max ∧ n ≤ X_max`), discharging the finite-cycle frontier conclusion.
3. **`forward_markov_R_s_unifies_orlicz_bulk_and_cycle_atom`:**
   Proves that the single forward Markov operator `foldSyrZMod s · 0` simultaneously governs:
   - Regime I (pre-exhaustion bulk): `syrTupleJointLaw s M` satisfies total mass `≤ 1`, the
     `1 + KL + MI` conditional-density `L log L` Orlicz bound, and exact deterministic `3`-adic
     state locking `(syrOddStep^[s] x₀ : ZMod (3^s)) = foldSyrZMod s (syrHalvingTuple s x₀) 0`;
   - Regime II (closed-loop periodic atom): whenever `syrOddStep^[m] x₀ = x₀` with `x₀ < 3^m`,
     `(foldSyrZMod m (syrHalvingTuple m x₀) 0).val = x₀`.
-/

namespace PostTaoBridge.UnifiedSyracuseFrontierBridge

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.ConditionalCycleFiniteness
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SyracuseKLRegularity
open PostTaoBridge.OrliczGreenTauberianBridge
open PostTaoBridge.SyracuseMutualInfoCriteria

/-! ## 1. Non-Trivial Periodic Seed Set & Diverging Envelope `periodicSeedThreshold` -/

/-- Set of all non-trivial (`n ≥ 3`) periodic seeds of `collatzShortcut`. -/
def nontrivialPeriodicSeedSet : Set ℕ :=
  {n : ℕ | 3 ≤ n ∧ ∃ S : ℕ, 1 ≤ S ∧ Nat.iterate collatzShortcut S n = n}

/-- Maximum value reached along the minimal periodic orbit of any seed `m ∈ [1, B]`. -/
noncomputable def perOrbitMax (B : ℕ) : ℕ :=
  (Finset.Icc 1 B).sup fun m =>
    (Finset.range (minimalShortcutPeriod m + 1)).sup fun t =>
      Nat.iterate collatzShortcut t m

/-- Diverging threshold counting levels `B ∈ [1, n]` whose periodic-orbit envelope stays `< n`. -/
noncomputable def periodicSeedThreshold (n : ℕ) : ℝ :=
  (((Finset.Icc 1 n).filter (fun B => perOrbitMax B < n)).card : ℝ)

private lemma uFront_iter_pos {n : ℕ} (hn : 1 ≤ n) : ∀ t : ℕ, 1 ≤ Nat.iterate collatzShortcut t n
  | 0 => hn
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    set y := Nat.iterate collatzShortcut t n
    have ih : 1 ≤ y := uFront_iter_pos hn t
    unfold collatzShortcut
    split_ifs with hev <;> omega

private lemma uFront_triv_closed {x : ℕ} (hx : x = 1 ∨ x = 2) :
    ∀ t : ℕ, Nat.iterate collatzShortcut t x = 1 ∨ Nat.iterate collatzShortcut t x = 2
  | 0 => hx
  | t + 1 => by
    rw [Function.iterate_succ_apply]
    have hst : collatzShortcut x = 1 ∨ collatzShortcut x = 2 := by
      rcases hx with rfl | rfl <;> decide
    exact uFront_triv_closed hst t

private lemma uFront_iter_periodic_mod {S x : ℕ} (_hS : 1 ≤ S)
    (hper : Nat.iterate collatzShortcut S x = x) (k : ℕ) :
    Nat.iterate collatzShortcut k x = Nat.iterate collatzShortcut (k % S) x := by
  have hmul : ∀ q r : ℕ, Nat.iterate collatzShortcut (r + q * S) x =
      Nat.iterate collatzShortcut r x := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, ← add_assoc, Function.iterate_add_apply, hper, ih]
  have hdm : k % S + (k / S) * S = k := by rw [mul_comm]; exact Nat.mod_add_div k S
  conv_lhs => rw [← hdm]
  exact hmul (k / S) (k % S)

private lemma uFront_minimalShortcutPeriod_spec {m S : ℕ} (hS : 1 ≤ S)
    (hper : Nat.iterate collatzShortcut S m = m) :
    1 ≤ minimalShortcutPeriod m ∧
      minimalShortcutPeriod m ≤ S ∧
      Nat.iterate collatzShortcut (minimalShortcutPeriod m) m = m := by
  have hex : ∃ T : ℕ, 1 ≤ T ∧ Nat.iterate collatzShortcut T m = m := ⟨S, hS, hper⟩
  unfold minimalShortcutPeriod
  simp only [hex, ↓reduceDIte]
  exact ⟨(Nat.find_spec hex).1, Nat.find_min' hex ⟨hS, hper⟩, (Nat.find_spec hex).2⟩

private lemma uFront_orbitMin_properties {n S : ℕ} (hn1 : 1 ≤ n) (hS : 1 ≤ S)
    (hper : Nat.iterate collatzShortcut S n = n) :
    let m := collatzOrbitMin n
    1 ≤ m ∧
      Nat.iterate collatzShortcut S m = m ∧
      (∀ t : ℕ, m ≤ Nat.iterate collatzShortcut t m) ∧
      minimalShortcutPeriod n = minimalShortcutPeriod m ∧
      ∃ u < minimalShortcutPeriod m, Nat.iterate collatzShortcut u m = n := by
  dsimp only
  set m := collatzOrbitMin n
  have hne : {k : ℕ | ∃ t : ℕ, Nat.iterate collatzShortcut t n = k}.Nonempty := ⟨n, 0, rfl⟩
  obtain ⟨t₀, ht₀⟩ : m ∈ {k : ℕ | ∃ t : ℕ, Nat.iterate collatzShortcut t n = k} :=
    Nat.sInf_mem hne
  have hm_pos : 1 ≤ m := by rw [← ht₀]; exact uFront_iter_pos hn1 t₀
  have hm_perS : Nat.iterate collatzShortcut S m = m := by
    rw [← ht₀, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]
  have hm_nondrop : ∀ t : ℕ, m ≤ Nat.iterate collatzShortcut t m := fun t => by
    have h1 : Nat.iterate collatzShortcut t m = Nat.iterate collatzShortcut (t + t₀) n := by
      rw [← ht₀, ← Function.iterate_add_apply]
    rw [h1]
    exact Nat.sInf_le (s := {k : ℕ | ∃ u : ℕ, Nat.iterate collatzShortcut u n = k}) ⟨t + t₀, rfl⟩
  set r := t₀ % S
  have hr_lt : r < S := Nat.mod_lt t₀ hS
  have hm_r : Nat.iterate collatzShortcut r n = m := by
    rw [← uFront_iter_periodic_mod hS hper t₀]; exact ht₀
  have hn_from_m : Nat.iterate collatzShortcut (S - r) m = n := by
    rw [← hm_r, ← Function.iterate_add_apply, Nat.sub_add_cancel hr_lt.le, hper]
  have hiff_per : ∀ T : ℕ,
      (1 ≤ T ∧ Nat.iterate collatzShortcut T n = n) ↔
        (1 ≤ T ∧ Nat.iterate collatzShortcut T m = m) := fun T => by
    refine ⟨fun ⟨hT, hp⟩ => ⟨hT, ?_⟩, fun ⟨hT, hp⟩ => ⟨hT, ?_⟩⟩
    · rw [← ht₀, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hp]
    · rw [← hn_from_m, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hp]
  have hmin_eq : minimalShortcutPeriod n = minimalShortcutPeriod m := by
    unfold minimalShortcutPeriod
    have hex_n : ∃ T : ℕ, 1 ≤ T ∧ Nat.iterate collatzShortcut T n = n := ⟨S, hS, hper⟩
    have hex_m : ∃ T : ℕ, 1 ≤ T ∧ Nat.iterate collatzShortcut T m = m := ⟨S, hS, hm_perS⟩
    simp only [hex_n, hex_m, ↓reduceDIte]
    exact le_antisymm
      (Nat.find_min' hex_n ((hiff_per _).mpr (Nat.find_spec hex_m)))
      (Nat.find_min' hex_m ((hiff_per _).mp (Nat.find_spec hex_n)))
  obtain ⟨hP1, _, hP_per⟩ := uFront_minimalShortcutPeriod_spec hS hm_perS
  set u := (S - r) % minimalShortcutPeriod m
  have hu_lt : u < minimalShortcutPeriod m := Nat.mod_lt _ hP1
  have hu_eq : Nat.iterate collatzShortcut u m = n := by
    rw [← uFront_iter_periodic_mod hP1 hP_per (S - r), hn_from_m]
  exact ⟨hm_pos, hm_perS, hm_nondrop, hmin_eq, u, hu_lt, hu_eq⟩

private lemma uFront_perOrbitMax_mono : Monotone perOrbitMax := by
  intro B₁ B₂ hle
  unfold perOrbitMax
  exact Finset.sup_mono (Finset.Icc_subset_Icc_right hle)

private lemma uFront_periodicSeedThreshold_tendsto :
    Filter.Tendsto periodicSeedThreshold Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro R
  set K := Nat.ceil (max 0 R) + 1
  have hK1 : 1 ≤ K := by omega
  refine ⟨max K (perOrbitMax K + 1), fun n hn => ?_⟩
  have hKn : K ≤ n := le_trans (le_max_left _ _) hn
  have hmax_lt : perOrbitMax K < n := lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hn)
  have hsub : Finset.Icc 1 K ⊆ (Finset.Icc 1 n).filter (fun B => perOrbitMax B < n) := by
    intro B hB
    rw [Finset.mem_Icc] at hB
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hB.1, le_trans hB.2 hKn⟩, lt_of_le_of_lt (uFront_perOrbitMax_mono hB.2) hmax_lt⟩
  have hcard : K ≤ ((Finset.Icc 1 n).filter (fun B => perOrbitMax B < n)).card := by
    have hc := Finset.card_le_card hsub
    simpa [Nat.card_Icc] using hc
  have hKR : R ≤ (K : ℝ) := by
    have h1 : R ≤ max 0 R := le_max_right 0 R
    have h2 : max 0 R ≤ (Nat.ceil (max 0 R) : ℝ) := Nat.le_ceil _
    dsimp [K]; push_cast; linarith
  unfold periodicSeedThreshold
  exact hKR.trans (by exact_mod_cast hcard)

private lemma uFront_nontrivialPeriodic_subset_exceptional :
    nontrivialPeriodicSeedSet ⊆ collatzExceptionalSet periodicSeedThreshold := by
  intro n ⟨hn3, S, hS, hper⟩
  refine ⟨by omega, ?_⟩
  obtain ⟨hm_pos, hm_perS, _, _, u, hu_lt, hu_eq⟩ :=
    uFront_orbitMin_properties (by omega) hS hper
  set m := collatzOrbitMin n
  have hm_ge3 : 3 ≤ m := by
    by_contra hlt3
    have htriv : m = 1 ∨ m = 2 := by omega
    have hn_triv := uFront_triv_closed htriv u
    rw [hu_eq] at hn_triv
    rcases hn_triv with rfl | rfl <;> omega
  have hsub : (Finset.Icc 1 n).filter (fun B => perOrbitMax B < n) ⊆ Finset.Icc 1 (m - 1) := by
    intro B hB
    rw [Finset.mem_filter, Finset.mem_Icc] at hB
    rw [Finset.mem_Icc]
    refine ⟨hB.1.1, ?_⟩
    by_contra hnot
    have hm_le_B : m ≤ B := by omega
    have hm_mem : m ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨hm_pos, hm_le_B⟩
    have hu_mem : u ∈ Finset.range (minimalShortcutPeriod m + 1) :=
      Finset.mem_range.mpr (by omega)
    have h1 : n ≤ (Finset.range (minimalShortcutPeriod m + 1)).sup
        (fun t => Nat.iterate collatzShortcut t m) := by
      rw [← hu_eq]
      exact Finset.le_sup (f := fun t => Nat.iterate collatzShortcut t m) hu_mem
    have h2 : (Finset.range (minimalShortcutPeriod m + 1)).sup
        (fun t => Nat.iterate collatzShortcut t m) ≤ perOrbitMax B := by
      unfold perOrbitMax
      exact Finset.le_sup
        (f := fun k => (Finset.range (minimalShortcutPeriod k + 1)).sup
          fun t => Nat.iterate collatzShortcut t k) hm_mem
    exact absurd (le_trans h1 h2) (not_le_of_gt hB.2)
  have hcard : ((Finset.Icc 1 n).filter (fun B => perOrbitMax B < n)).card ≤ m - 1 := by
    have hc := Finset.card_le_card hsub
    have hIcc : (Finset.Icc 1 (m - 1)).card = m - 1 := by simp [Nat.card_Icc]
    omega
  have hlt_nat : ((Finset.Icc 1 n).filter (fun B => perOrbitMax B < n)).card < m := by omega
  unfold periodicSeedThreshold
  exact_mod_cast hlt_nat

private lemma uFront_subset_decay_and_nat_zero {E₁ E₂ : Set ℕ} (hsub : E₁ ⊆ E₂)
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

/-- **Principal Declaration 1 (`orlicz_tier3b_implies_periodic_seed_nat_density_zero`):**
1. `periodicSeedThreshold` tends to `+∞` and `nontrivialPeriodicSeedSet ⊆ collatzExceptionalSet periodicSeedThreshold`.
2. Unconditional Tier-3B (`∀ f → +∞, HasDyadicShellDecay (collatzExceptionalSet f)`) forces
   `HasDyadicShellDecay nontrivialPeriodicSeedSet ∧ HasNaturalDensityZero nontrivialPeriodicSeedSet`.
3. Direct Orlicz Green UI instantiation: uniform `syrGreenOrliczMoment ≤ C` paired with Tao's
   logarithmic density zero on `monoNatEnvelope periodicSeedThreshold` forces natural density `0`
   on all non-trivial periodic Collatz seeds. -/
theorem orlicz_tier3b_implies_periodic_seed_nat_density_zero :
    (Filter.Tendsto periodicSeedThreshold Filter.atTop Filter.atTop ∧
      nontrivialPeriodicSeedSet ⊆ collatzExceptionalSet periodicSeedThreshold) ∧
    ((∀ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop Filter.atTop →
        HasDyadicShellDecay (collatzExceptionalSet f)) →
      HasDyadicShellDecay nontrivialPeriodicSeedSet ∧
        HasNaturalDensityZero nontrivialPeriodicSeedSet) ∧
    (∀ (A W : ℕ → Finset ℕ) (C : ℝ) (K₀ : ℕ),
      0 ≤ C →
      (∀ K : ℕ, 1 ≤ K → (W K).Nonempty ∧ A K ⊆ oddDyadicShell (K + 1) ∧
        ∀ x ∈ A K, ∀ s ∈ W K, Nat.iterate syrOddStep s x ≤ x) →
      Filter.Tendsto (fun K : ℕ => ((oddDyadicShell (K + 1) \ A K).card : ℝ) / (2 : ℝ) ^ K)
        Filter.atTop (nhds 0) →
      (∀ K ≥ K₀, syrGreenOrliczMoment K (2 ^ (K + 1) - 1) (A K) (W K) ≤ C) →
      HasLogDensityZero (collatzExceptionalSet (monoNatEnvelope periodicSeedThreshold)) →
      HasDyadicShellDecay nontrivialPeriodicSeedSet ∧
        HasNaturalDensityZero nontrivialPeriodicSeedSet) := by
  refine ⟨⟨uFront_periodicSeedThreshold_tendsto, uFront_nontrivialPeriodic_subset_exceptional⟩, ?_, ?_⟩
  · intro hT3B
    exact uFront_subset_decay_and_nat_zero uFront_nontrivialPeriodic_subset_exceptional
      (hT3B periodicSeedThreshold uFront_periodicSeedThreshold_tendsto)
  · intro A W C K₀ hC hAW hrem hOrl hlog0
    have htaub := orlicz_ulogu_tail_and_arbitrary_threshold_tauberian_bridge.2.1
      periodicSeedThreshold A W C K₀ hC hAW hrem hOrl hlog0
    exact uFront_subset_decay_and_nat_zero uFront_nontrivialPeriodic_subset_exceptional htaub.1

/-! ## 2. Post-Exhaustion Super-Dyadic (`δ > 1`) Upgrade to Global Cycle Ceilings -/

private lemma uFront_iter_le_two_pow_mul (t x : ℕ) :
    Nat.iterate collatzShortcut t x ≤ 2 ^ t * x := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    have hst : collatzShortcut x ≤ 2 * x := by unfold collatzShortcut; split_ifs <;> omega
    calc Nat.iterate collatzShortcut t (collatzShortcut x)
        ≤ 2 ^ t * collatzShortcut x := ih (collatzShortcut x)
      _ ≤ 2 ^ t * (2 * x) := Nat.mul_le_mul_left _ hst
      _ = 2 ^ (t + 1) * x := by rw [pow_succ']; ring

/-- **Principal Declaration 2 (`post_exhaustion_super_dyadic_orlicz_discharges_effective_frontier`):**
Whereas pre-exhaustion Tier-3B (`δ > 0` / `o(1)` shell decay) holds genuinely on Foil `F1` (`3x - 1`)
and gives density `0` on periodic seeds, upgrading post-exhaustion non-dropping shell decay on
`[2^k, 2^(k+1))` to super-dyadic `δ > 1` produces explicit finite global bounds `(S_max, X_max)` on
both the minimal period and the integer height of **every** positive periodic Collatz seed. -/
theorem post_exhaustion_super_dyadic_orlicz_discharges_effective_frontier
    (k₁ : ℕ) (δ : ℝ) (hδ : 1 < δ)
    (htail : ∀ k ≥ k₁,
      (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun n => ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)).card : ℝ) ≤
        (2 : ℝ) ^ ((1 - δ) * (k : ℝ))) :
    ∃ S_max X_max : ℕ, ∀ n S : ℕ, 1 ≤ n → 1 ≤ S →
      Nat.iterate collatzShortcut S n = n →
      minimalShortcutPeriod n ≤ S_max ∧ n ≤ X_max := by
  obtain ⟨S_max, hS_max⟩ :=
    lagarias_exponential_stopping_tail_implies_cycle_finiteness k₁ δ hδ htail
  set K0 := max k₁ 1
  refine ⟨S_max, 2 ^ S_max * 2 ^ K0, fun n S hn1 hS hper => ?_⟩
  obtain ⟨hm_pos, hm_perS, hm_nondrop, hmin_eq, u, hu_lt, hu_eq⟩ :=
    uFront_orbitMin_properties hn1 hS hper
  set m := collatzOrbitMin n
  have hP_le : minimalShortcutPeriod m ≤ S_max := hS_max m S hm_pos hS hm_perS hm_nondrop
  have hm_lt : m < 2 ^ K0 := by
    by_contra hge
    have h2K0_le : 2 ^ K0 ≤ m := Nat.le_of_not_lt hge
    set k := Nat.log 2 m
    have hk_K0 : K0 ≤ k := Nat.le_log_of_pow_le (by decide) h2K0_le
    have hk_k1 : k₁ ≤ k := le_trans (le_max_left k₁ 1) hk_K0
    have hk_pos : 1 ≤ k := le_trans (le_max_right k₁ 1) hk_K0
    have hm_mem : m ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun x => ∀ t : ℕ, x ≤ Nat.iterate collatzShortcut t x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
        ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) m⟩, hm_nondrop⟩
    have hcard1 : (1 : ℝ) ≤
        (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun x => ∀ t : ℕ, x ≤ Nat.iterate collatzShortcut t x)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨m, hm_mem⟩
    have hbd := htail k hk_k1
    have hexp_neg : (1 - δ) * (k : ℝ) < 0 := by
      have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      nlinarith
    have hlt1 : (2 : ℝ) ^ ((1 - δ) * (k : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hexp_neg
    linarith
  have hu_le : u ≤ S_max := le_trans hu_lt.le hP_le
  have hn_le : n ≤ 2 ^ S_max * 2 ^ K0 := by
    calc n = Nat.iterate collatzShortcut u m := hu_eq.symm
      _ ≤ 2 ^ u * m := uFront_iter_le_two_pow_mul u m
      _ ≤ 2 ^ S_max * 2 ^ K0 :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hu_le) hm_lt.le
  exact ⟨hmin_eq ▸ hP_le, hn_le⟩

/-! ## 3. Canonical Forward Operator `foldSyrZMod` Unifying Bulk Orlicz & Cycle Atom -/

/-- Exact `(A_s, R_s)` joint distribution over positive `s`-tuples `posTuplesLe s M` induced by
`foldSyrZMod s ks 0` and dyadic tuple weight `(1 / 2) ^ ks.sum`. -/
noncomputable def syrTupleJointLaw (s M : ℕ) (a : ℕ) (w : ZMod (3 ^ s)) : ℝ :=
  ∑ ks ∈ (posTuplesLe s M).filter (fun ks => ks.sum = a ∧ foldSyrZMod s ks 0 = w),
    (1 / 2 : ℝ) ^ ks.sum

private lemma uFront_syrTupleJointLaw_nonneg (s M a : ℕ) (w : ZMod (3 ^ s)) :
    0 ≤ syrTupleJointLaw s M a w :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma uFront_syrTupleJointLaw_slice_mass_le_one (s M : ℕ) (F : Finset ℕ) :
    (∑ a ∈ F, syrSliceQ s F (syrTupleJointLaw s M) a) ≤ 1 := by
  have : NeZero (3 ^ s) := ⟨by positivity⟩
  set P : Finset (ℕ × ZMod (3 ^ s)) := F ×ˢ (Finset.univ : Finset (ZMod (3 ^ s)))
  let fib : (ℕ × ZMod (3 ^ s)) → Finset (List ℕ) := fun aw =>
    (posTuplesLe s M).filter (fun ks => ks.sum = aw.1 ∧ foldSyrZMod s ks 0 = aw.2)
  have hdisj : (P : Set (ℕ × ZMod (3 ^ s))).PairwiseDisjoint fib := by
    intro u _ v _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ks hu hv
    rw [Finset.mem_filter] at hu hv
    exact hne (Prod.ext (hu.2.1.symm.trans hv.2.1) (hu.2.2.symm.trans hv.2.2))
  have hsub : P.biUnion fib ⊆ posTuplesLe s M := by
    intro ks hks
    rw [Finset.mem_biUnion] at hks
    rcases hks with ⟨_, _, hmem⟩
    exact (Finset.mem_filter.mp hmem).1
  have hprod_sum : (∑ a ∈ F, syrSliceQ s F (syrTupleJointLaw s M) a) =
      ∑ aw ∈ P, ∑ ks ∈ fib aw, (1 / 2 : ℝ) ^ ks.sum := by
    dsimp [P]
    rw [Finset.sum_product]
    unfold syrSliceQ syrTupleJointLaw
    rfl
  rw [hprod_sum, ← Finset.sum_biUnion hdisj]
  have hle_tot : (∑ ks ∈ P.biUnion fib, (1 / 2 : ℝ) ^ ks.sum) ≤
      ∑ ks ∈ posTuplesLe s M, (1 / 2 : ℝ) ^ ks.sum :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hrem_id := posTuplesLe_sum_weight s M
  have hrem_nn : 0 ≤ (1 / 2 : ℝ) ^ M * ∑ j ∈ Finset.range s, (Nat.choose M j : ℝ) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  linarith

/-- **Principal Declaration 3 (`forward_markov_R_s_unifies_orlicz_bulk_and_cycle_atom`):**
The identical forward `ZMod (3^s)` operator `foldSyrZMod s · 0` simultaneously governs:
1. **Pre-Exhaustion Bulk (`Regime I`):** `syrTupleJointLaw s M` has total slice mass `≤ 1` on any
   `F : Finset ℕ`, obeys the `1 + KL + MI` conditional-density `L log L` Orlicz bound, and locks
   every odd deterministic trajectory `(syrOddStep^[s] x₀ : ZMod (3^s)) = foldSyrZMod s (syrHalvingTuple s x₀) 0`.
2. **Closed-Loop Periodic Atom (`Regime II`):** Every odd `m`-periodic Syracuse point `x₀ < 3^m`
   (`1 ≤ m`, `syrOddStep^[m] x₀ = x₀`) locks `(foldSyrZMod m (syrHalvingTuple m x₀) 0).val = x₀`. -/
theorem forward_markov_R_s_unifies_orlicz_bulk_and_cycle_atom :
    (∀ (s M : ℕ) (F : Finset ℕ),
      let p := syrTupleJointLaw s M
      (∑ a ∈ F, syrSliceQ s F p a) ≤ 1 ∧
        (∑ a ∈ F, syrSliceQ s F p a *
          ((1 / (3 : ℝ) ^ s) * ∑ w : ZMod (3 ^ s),
            let f := if syrSliceQ s F p a = 0 then 0 else (3 : ℝ) ^ s * p a w / syrSliceQ s F p a
            f * Real.log (1 + f))) ≤
          1 + syrUniformKL s (syrSlicePi s F p) + syrSliceMI s F p) ∧
    (∀ (s x₀ : ℕ), 1 ≤ s → 1 ≤ x₀ → x₀ % 2 = 1 →
      ((Nat.iterate syrOddStep s x₀ : ℕ) : ZMod (3 ^ s)) =
        foldSyrZMod s (syrHalvingTuple s x₀) 0) ∧
    (∀ (m x₀ : ℕ), 1 ≤ m → 1 ≤ x₀ → x₀ % 2 = 1 →
      Nat.iterate syrOddStep m x₀ = x₀ → x₀ < 3 ^ m →
      (foldSyrZMod m (syrHalvingTuple m x₀) 0).val = x₀) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s M F
    dsimp only
    have hmass := uFront_syrTupleJointLaw_slice_mass_le_one s M F
    refine ⟨hmass, slice_orlicz_le_kl_plus_mutual_info.2.1 s F (syrTupleJointLaw s M)
      (fun a _ w => uFront_syrTupleJointLaw_nonneg s M a w) hmass⟩
  · intro s x₀ hs hx₀ hodd
    rw [syrOddStep_iter_eq_foldSyrZMod s hs s x₀ hx₀ hodd,
      foldSyrZMod_eq_zero_seed s (syrHalvingTuple s x₀) (syrHalvingTuple_length s x₀) _]
  · intro m x₀ hm hx₀ hodd hper hlt
    have hlock : ((Nat.iterate syrOddStep m x₀ : ℕ) : ZMod (3 ^ m)) =
        foldSyrZMod m (syrHalvingTuple m x₀) 0 := by
      rw [syrOddStep_iter_eq_foldSyrZMod m hm m x₀ hx₀ hodd,
        foldSyrZMod_eq_zero_seed m (syrHalvingTuple m x₀) (syrHalvingTuple_length m x₀) _]
    rw [hper] at hlock
    have : NeZero (3 ^ m) := ⟨by positivity⟩
    rw [← hlock, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

end PostTaoBridge.UnifiedSyracuseFrontierBridge

/- APAF Bioinformatics | UnifiedSyracuseFrontierBridge.lean | Approved | 2026-12-07 -/
