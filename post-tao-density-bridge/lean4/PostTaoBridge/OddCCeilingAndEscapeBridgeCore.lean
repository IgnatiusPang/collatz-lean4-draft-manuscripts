/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCCeilingAndEscapeBridgeBase
import PostTaoBridge.OddCLocalDescentAndCriticalExponentCore

/-!
# Odd-`c` Fixed-Ceiling, Cost-of-Escape, & Critical-Exponent Bridge (`PT #307`)

Clean-room Lean `v4.36.0` structural closure uniting `PT #306` with odd-`c` Syracuse
octave bottoms (`banthia2026-density-local`, Apache-2.0, `Ceiling.lean` & `Runs.lean`):

1. `finiteOrbitMinC`, `totalMinC`, and linear-cost entry-atom interface `OddCEntryAtom`.
2. `odd_c_fixed_ceiling_of_entry_atom`: density `1` below one fixed `M` implies every
   positive odd-`c` orbit drops below `M`.
3. `odd_c_separate_octave_marks` & `odd_c_cost_of_escape_of_entry_atom`: every non-repeating
   odd orbit contributes `k` disjoint bottoms up to `max x c * 2^k`, forcing
   `N * k ≤ K_pos * totalMinC c N T` for every observation time `T`.
4. `odd_c_repeats_of_small_means_of_entry_atom` &
   `odd_c_zero_divergent_of_little_o_inv_tail_and_entry_atom` (direct composition with `PT #306`).
5. Sharpness witness `three_x_plus_5_ceiling_vs_p1_sharpness` (`19`-cycle separates
   universal finite ceiling from `p₁ = 1`).
6. Principal declaration `#307`: `odd_c_ceiling_and_escape_bridge_core`
   (`collatz_conjecture_closed = false`).

Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides, zero `PT #298`
or legacy hub imports.
-/

namespace PostTaoBridge.OddCCeilingAndEscapeBridgeCore

open scoped BigOperators Classical Topology
open Filter Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCLocalDescentAndCriticalExponentBase
open PostTaoBridge.OddCLocalDescentAndCriticalExponentCore
open PostTaoBridge.OddCCeilingAndEscapeBridgeBase

/-! ## 1. Finite Observed Minimums & Linear-Cost Entry-Atom Interface -/

/-- Minimum value seen along `collatzShortcutC c` starting at `y` through step `T`. -/
noncomputable def finiteOrbitMinC (c T y : ℕ) : ℕ :=
  ((Finset.range (T + 1)).image (fun t => Nat.iterate (collatzShortcutC c) t y)).min'
    ⟨y, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos T), rfl⟩⟩

/-- Sum of observed minimums `finiteOrbitMinC c T y` over `y ∈ {1, ..., N}`. -/
noncomputable def totalMinC (c N T : ℕ) : ℕ :=
  ∑ y ∈ Finset.Ico 1 (N + 1), finiteOrbitMinC c T y

lemma finiteOrbitMinC_le_self (c T y : ℕ) : finiteOrbitMinC c T y ≤ y :=
  Finset.min'_le _ y (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos T), rfl⟩)

lemma b_le_finiteOrbitMinC_of_syr_min {c b T y : ℕ} (hc_odd : c % 2 = 1)
    (hy_odd : y % 2 = 1) (hy : 1 ≤ y) (hmin : SyrReachesAsMinC c b y) :
    b ≤ finiteOrbitMinC c T y := by
  have hall := (stays_above_of_syr_min hc_odd hy_odd hy hmin le_rfl).1
  refine Finset.le_min' _ _ _ fun z hz => ?_
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz
  exact hall t

/-- Linear-cost positive-density entry atom interface for odd-`c` Syracuse bottoms. -/
structure OddCEntryAtom (c K_pos C_scale : ℕ) : Prop where
  k_pos : 1 ≤ K_pos
  density_lb : ∀ b : ℕ, IsSyrBottomC c b → ∀ N : ℕ, C_scale * b ≤ N →
    N ≤ K_pos * b *
      ((Finset.Ico 1 (N + 1)).filter (fun y => y % 2 = 1 ∧ SyrReachesAsMinC c b y)).card

/-! ## 2. Fixed-Ceiling Implication & Cost of Escape -/

/-- If `OddCEntryAtom` holds and density `1` of starts drop below one fixed `M`,
    then every positive integer drops below `M`. -/
theorem odd_c_fixed_ceiling_of_entry_atom {c K_pos C_scale M : ℕ}
    (hc_odd : c % 2 = 1) (hatom : OddCEntryAtom c K_pos C_scale)
    (hdens : Tendsto (fun N : ℕ => natDensity {y : ℕ | LandsBelowC c M y} N) atTop (𝓝 1)) :
    ∀ x : ℕ, 1 ≤ x → LandsBelowC c M x := by
  intro x hx
  by_contra hnot
  let xodd := oddPartC x
  have hxodd_pos : 1 ≤ xodd := by
    have hd : 2 ^ v2 x ∣ x := two_pow_v2_dvd (by omega)
    exact Nat.div_pos (Nat.le_of_dvd (by omega) hd) (Nat.two_pow_pos _)
  have hxodd_odd : xodd % 2 = 1 := div_two_pow_v2_odd (by omega)
  have hreach_xodd : Nat.iterate (collatzShortcutC c) (v2 x) x = xodd := by
    have hmul : 2 ^ v2 x * xodd = x := Nat.mul_div_cancel' (two_pow_v2_dvd (by omega))
    have h := iterate_collatzShortcutC_pow2_mul c (v2 x) xodd
    rw [hmul] at h
    exact h
  have hnot_xodd : ¬ LandsBelowC c M xodd := by
    rintro ⟨t, ht⟩
    exact hnot ⟨t + v2 x, by rw [Function.iterate_add_apply, hreach_xodd]; exact ht⟩
  obtain ⟨b, hb_le, hb_bot, ⟨⟨j₀, hj₀⟩, _⟩⟩ := exists_future_bottom_of_odd hxodd_odd hxodd_pos
  have hMb : M ≤ b := by
    obtain ⟨t, ht⟩ := syr_iterate_in_shortcut_orbit hc_odd hxodd_odd hxodd_pos j₀
    by_contra hlt
    exact hnot_xodd ⟨t, by rw [ht, hj₀]; omega⟩
  have hpos_avoid : ∃ δ > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      δ ≤ natDensity {y : ℕ | ¬ LandsBelowC c M y} N := by
    refine ⟨(1 : ℝ) / ((K_pos * b : ℕ) : ℝ), by
      have : 0 < K_pos := hatom.k_pos
      have : 0 < b := hb_bot.2.1
      positivity, max (C_scale * b) 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNC : C_scale * b ≤ N := le_trans (le_max_left _ _) hN
    have hlb := hatom.density_lb b hb_bot N hNC
    have hsub : (Finset.Ico 1 (N + 1)).filter (fun y => y % 2 = 1 ∧ SyrReachesAsMinC c b y) ⊆
        (Finset.Ico 1 (N + 1)).filter (· ∈ {y : ℕ | ¬ LandsBelowC c M y}) := by
      intro y hy
      rw [Finset.mem_filter] at hy ⊢
      have hy1 : 1 ≤ y := (Finset.mem_Ico.mp hy.1).1
      exact ⟨hy.1, (stays_above_of_syr_min hc_odd hy.2.1 hy1 hy.2.2 hMb).2⟩
    have hcard_le : ((Finset.Ico 1 (N + 1)).filter (fun y => y % 2 = 1 ∧ SyrReachesAsMinC c b y)).card ≤
        natCount {y : ℕ | ¬ LandsBelowC c M y} N := by
      unfold natCount
      convert Finset.card_le_card hsub
    have hmul_le : N ≤ K_pos * b * natCount {y : ℕ | ¬ LandsBelowC c M y} N :=
      hlb.trans (Nat.mul_le_mul_left _ hcard_le)
    have hkb_pos : (0 : ℝ) < ((K_pos * b : ℕ) : ℝ) := by
      have : 0 < K_pos := hatom.k_pos; have : 0 < b := hb_bot.2.1; positivity
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    unfold natDensity
    rw [div_le_div_iff₀ hkb_pos hN_pos]
    have hmul_r : (N : ℝ) ≤ (natCount {y : ℕ | ¬ LandsBelowC c M y} N : ℝ) * ((K_pos * b : ℕ) : ℝ) := by
      exact_mod_cast (show N ≤ natCount {y : ℕ | ¬ LandsBelowC c M y} N * (K_pos * b) by
        rw [mul_comm]; exact hmul_le)
    linarith
  -- Translate `LandsBelowC c M` into `fixed_ceiling_of_positive_avoidance_density`
  let ind : ℕ → ℕ := fun y => if LandsBelowC c M y then 0 else 1
  have h1 : Tendsto (fun N : ℕ => natDensity {y : ℕ | ind y < 1} N) atTop (𝓝 1) := by
    refine hdens.congr fun N => ?_
    have hset : {y : ℕ | LandsBelowC c M y} = {y : ℕ | ind y < 1} := by
      ext y; simp [ind]
    rw [hset]
  apply fixed_ceiling_of_positive_avoidance_density h1
  obtain ⟨δ, hδ, N₀, hN₀⟩ := hpos_avoid
  refine ⟨δ, hδ, N₀, fun N hN => ?_⟩
  refine (hN₀ N hN).trans_eq ?_
  have hset : {y : ℕ | ¬ LandsBelowC c M y} = {y : ℕ | 1 ≤ ind y} := by
    ext y; by_cases h : LandsBelowC c M y <;> simp [ind, h]
  rw [hset]

/-- Every non-repeating odd Syracuse orbit yields `k` distinct bottoms up to `max x c * 2^k`. -/
theorem odd_c_separate_octave_marks {c x : ℕ} (hc_odd : c % 2 = 1)
    (hx_odd : x % 2 = 1) (hx : 1 ≤ x)
    (hinj : ∀ i j : ℕ, Nat.iterate (syrOddStepC c) i x = Nat.iterate (syrOddStepC c) j x → i = j)
    (k : ℕ) :
    ∃ S : Finset ℕ, S.card = k ∧
      ∀ b ∈ S, IsSyrBottomC c b ∧ b ≤ max x c * 2 ^ k := by
  induction k with
  | zero => exact ⟨∅, rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | succ k ih =>
    obtain ⟨S, hcard, hS⟩ := ih
    let M := max x c * 2 ^ k
    have hM_ge : max x c ≤ M := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k)
    obtain ⟨b, hb_gt, hb_le, hb_bot, _⟩ :=
      exists_bottom_in_octave_of_nonrepeating hc_odd hx_odd hx hinj hM_ge
    have hnot : b ∉ S := fun hmem => (not_lt_of_ge (hS b hmem).2) hb_gt
    refine ⟨insert b S, by rw [Finset.card_insert_of_notMem hnot, hcard], fun z hz => ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hmem
    · refine ⟨hb_bot, ?_⟩
      rw [pow_succ]
      have : max x c * (2 ^ k * 2) = 2 * M := by dsimp [M]; ring
      omega
    · refine ⟨(hS z hmem).1, (hS z hmem).2.trans ?_⟩
      rw [pow_succ]
      have : max x c * (2 ^ k * 2) = 2 * M := by dsimp [M]; ring
      omega

/-- **Exact odd-`c` `cost_of_escape`:** each non-repeating odd orbit contributes `N * k` to
    `K_pos * totalMinC c N T` for every finite observation time `T`. -/
theorem odd_c_cost_of_escape_of_entry_atom {c K_pos C_scale x k N T : ℕ}
    (hc_odd : c % 2 = 1) (hatom : OddCEntryAtom c K_pos C_scale)
    (hx_odd : x % 2 = 1) (hx : 1 ≤ x)
    (hinj : ∀ i j : ℕ, Nat.iterate (syrOddStepC c) i x = Nat.iterate (syrOddStepC c) j x → i = j)
    (hN : C_scale * (max x c * 2 ^ k) ≤ N) :
    N * k ≤ K_pos * totalMinC c N T := by
  obtain ⟨S, hcard, hS⟩ := odd_c_separate_octave_marks hc_odd hx_odd hx hinj k
  let basin : ℕ → Finset ℕ := fun b =>
    (Finset.Ico 1 (N + 1)).filter (fun y => y % 2 = 1 ∧ SyrReachesAsMinC c b y)
  have hdisj : (S : Set ℕ).PairwiseDisjoint basin := by
    intro b₁ _ b₂ _ hne
    refine Finset.disjoint_left.mpr fun y h1 h2 => ?_
    have m1 := (Finset.mem_filter.mp h1).2.2
    have m2 := (Finset.mem_filter.mp h2).2.2
    exact hne (syrReachesAsMinC_unique m1 m2)
  have hsub : S.biUnion basin ⊆ Finset.Ico 1 (N + 1) := by
    intro y hy
    obtain ⟨b, _, hby⟩ := Finset.mem_biUnion.mp hy
    exact (Finset.mem_filter.mp hby).1
  have hper_b : ∀ b ∈ S, N ≤ K_pos * ∑ y ∈ basin b, finiteOrbitMinC c T y := by
    intro b hb
    obtain ⟨hb_bot, hb_le⟩ := hS b hb
    have hlb := hatom.density_lb b hb_bot N ((Nat.mul_le_mul_left C_scale hb_le).trans hN)
    have hsum_ge : b * (basin b).card ≤ ∑ y ∈ basin b, finiteOrbitMinC c T y := by
      calc b * (basin b).card
          = ∑ _y ∈ basin b, b := by simp [mul_comm]
        _ ≤ ∑ y ∈ basin b, finiteOrbitMinC c T y :=
            Finset.sum_le_sum fun y hy => by
              have hmem := Finset.mem_filter.mp hy
              exact b_le_finiteOrbitMinC_of_syr_min hc_odd hmem.2.1
                (Finset.mem_Ico.mp hmem.1).1 hmem.2.2
    exact hlb.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left K_pos hsum_ge)
  calc N * k
      = ∑ _b ∈ S, N := by simp [hcard, mul_comm]
    _ ≤ ∑ b ∈ S, K_pos * ∑ y ∈ basin b, finiteOrbitMinC c T y := Finset.sum_le_sum hper_b
    _ = K_pos * ∑ b ∈ S, ∑ y ∈ basin b, finiteOrbitMinC c T y := (Finset.mul_sum ..).symm
    _ = K_pos * ∑ y ∈ S.biUnion basin, finiteOrbitMinC c T y := by
        rw [Finset.sum_biUnion hdisj]
    _ ≤ K_pos * totalMinC c N T := by
        unfold totalMinC
        exact Nat.mul_le_mul_left K_pos (Finset.sum_le_sum_of_subset hsub)

/-- Arbitrarily long octave lists with sub-`k / K_pos` mean minimums eliminate all divergent orbits. -/
theorem odd_c_repeats_of_small_means_of_entry_atom {c K_pos C_scale : ℕ}
    (hc_odd : c % 2 = 1) (hatom : OddCEntryAtom c K_pos C_scale)
    (hsmall : ∀ B : ℕ, 1 ≤ B → ∃ k N T : ℕ,
      C_scale * (B * 2 ^ k) ≤ N ∧ K_pos * totalMinC c N T < N * k) :
    ∀ x : ℕ, 1 ≤ x → ∃ i j : ℕ, i < j ∧
      Nat.iterate (collatzShortcutC c) i x = Nat.iterate (collatzShortcutC c) j x := by
  intro x hx
  let xodd := oddPartC x
  have hxodd_pos : 1 ≤ xodd := by
    have hd : 2 ^ v2 x ∣ x := two_pow_v2_dvd (by omega)
    exact Nat.div_pos (Nat.le_of_dvd (by omega) hd) (Nat.two_pow_pos _)
  have hxodd_odd : xodd % 2 = 1 := div_two_pow_v2_odd (by omega)
  have hreach : Nat.iterate (collatzShortcutC c) (v2 x) x = xodd := by
    have hmul : 2 ^ v2 x * xodd = x := Nat.mul_div_cancel' (two_pow_v2_dvd (by omega))
    have h := iterate_collatzShortcutC_pow2_mul c (v2 x) xodd
    rw [hmul] at h
    exact h
  have hsyr_rep : ∃ i j : ℕ, i < j ∧
      Nat.iterate (syrOddStepC c) i xodd = Nat.iterate (syrOddStepC c) j xodd := by
    obtain ⟨k, N, T, hN, hlt⟩ := hsmall (max xodd c) (le_trans hxodd_pos (le_max_left _ _))
    by_contra hno
    have hinj : ∀ i j : ℕ,
        Nat.iterate (syrOddStepC c) i xodd = Nat.iterate (syrOddStepC c) j xodd → i = j := by
      intro i j heq
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact (hno ⟨i, j, hij, heq⟩).elim
      · rfl
      · exact (hno ⟨j, i, hji, heq.symm⟩).elim
    exact (not_le_of_gt hlt) (odd_c_cost_of_escape_of_entry_atom hc_odd hatom hxodd_odd hxodd_pos hinj hN)
  obtain ⟨i, j, hij, heq⟩ := hsyr_rep
  obtain ⟨t₁, ht₁⟩ := syr_iterate_in_shortcut_orbit hc_odd hxodd_odd hxodd_pos i
  -- Construct strictly positive step count directly from `z = iterate i xodd`!
  have hstep_pos : ∀ (z : ℕ), z % 2 = 1 → 1 ≤ z → ∀ m, 1 ≤ m →
      ∃ t : ℕ, 1 ≤ t ∧ Nat.iterate (collatzShortcutC c) t z = Nat.iterate (syrOddStepC c) m z := by
    intro z hz_odd hz_pos m hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨t', ht'⟩ := syr_iterate_in_shortcut_orbit hc_odd hz_odd hz_pos m'
    let w := Nat.iterate (syrOddStepC c) m' z
    have hw_odd : w % 2 = 1 := syrOddStepC_iterate_odd hz_odd hz_pos m'
    have hw_pos : 1 ≤ w := syrOddStepC_iterate_pos hz_pos m'
    have hv1 : 1 ≤ v2 (3 * w + c) := v2_three_mul_add_odd_pos hc_odd hw_odd
    refine ⟨v2 (3 * w + c) + t', by omega, ?_⟩
    rw [Function.iterate_add_apply, ht', syrOddStepC_eq_shortcut_iter hc_odd hw_odd hw_pos]
    exact (Function.iterate_succ_apply' (syrOddStepC c) m' z).symm
  let z := Nat.iterate (syrOddStepC c) i xodd
  obtain ⟨t_step, ht_step_pos, ht_step⟩ := hstep_pos z
    (syrOddStepC_iterate_odd hxodd_odd hxodd_pos i)
    (syrOddStepC_iterate_pos hxodd_pos i) (j - i) (by omega)
  have hloop : Nat.iterate (collatzShortcutC c) t_step z = z := by
    rw [ht_step]
    change Nat.iterate (syrOddStepC c) (j - i) (Nat.iterate (syrOddStepC c) i xodd) =
      Nat.iterate (syrOddStepC c) i xodd
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, ← heq]
  refine ⟨t₁ + v2 x, t_step + (t₁ + v2 x), by omega, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, hreach, ht₁,
    Function.iterate_add_apply, hreach, ht₁]
  exact hloop.symm

/-- Direct composition with `PT #306`: `OddCEntryAtom` + uniform `o(1 / (B + 1))` upper tails
    on `finiteOrbitMinC c T` rules out every divergent positive odd-`c` orbit. -/
theorem odd_c_zero_divergent_of_little_o_inv_tail_and_entry_atom {c K_pos C_scale : ℕ}
    (hc_odd : c % 2 = 1) (hatom : OddCEntryAtom c K_pos C_scale)
    (ho : ∀ ε > 0, ∃ B₀ : ℕ, ∀ N ≥ 2, ∀ T : ℕ, ∀ B, B₀ ≤ B → B < N →
      natDensity (tailExceedSet (finiteOrbitMinC c T) B) N ≤ ε / ((B + 1 : ℕ) : ℝ)) :
    ∀ x : ℕ, 1 ≤ x → ∃ i j : ℕ, i < j ∧
      Nat.iterate (collatzShortcutC c) i x = Nat.iterate (collatzShortcutC c) j x := by
  refine odd_c_repeats_of_small_means_of_entry_atom hc_odd hatom fun B hB => ?_
  have hK_pos : (0 : ℝ) < (K_pos : ℝ) := by exact_mod_cast hatom.k_pos
  have hl2_pos : 0 < Real.log 2 := by
    have : (1 : ℝ) < 2 := by norm_num
    exact Real.log_pos this
  let ε : ℝ := 1 / (8 * (K_pos : ℝ) * Real.log 2)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨B₀, hB₀⟩ := ho ε hε_pos
  have hev : ∀ᶠ k : ℕ in atTop,
      2 ≤ max C_scale 1 * (B * 2 ^ k) ∧
      (B₀ : ℝ) ≤ (k : ℝ) / (4 * (K_pos : ℝ)) ∧
      (1 : ℝ) ≤ (k : ℝ) / (4 * (K_pos : ℝ)) ∧
      Real.log ((max C_scale 1 * (B * 2 ^ k) : ℕ) : ℝ) ≤ 2 * (k : ℝ) * Real.log 2 := by
    have hC1_ge : Tendsto (fun k : ℕ => (k : ℝ) * Real.log 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hl2_pos
    have hdiv_ge : Tendsto (fun k : ℕ => (k : ℝ) / (4 * (K_pos : ℝ))) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const (by positivity : (0 : ℝ) < 4 * (K_pos : ℝ))
    filter_upwards [eventually_ge_atTop (2 : ℕ),
      hdiv_ge.eventually_ge_atTop (B₀ : ℝ),
      hdiv_ge.eventually_ge_atTop 1,
      hC1_ge.eventually_ge_atTop (Real.log ((max C_scale 1 * B : ℕ) : ℝ))] with k hk2 hB0k h1k hlogCB
    refine ⟨?_, hB0k, h1k, ?_⟩
    · have h1 : 1 ≤ max C_scale 1 := le_max_right _ _
      have hp : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      calc 2 = 1 * (1 * 2) := by norm_num
        _ ≤ max C_scale 1 * (B * 2 ^ k) := Nat.mul_le_mul h1 (Nat.mul_le_mul hB hp)
    · have hCB_pos : (0 : ℝ) < ((max C_scale 1 * B : ℕ) : ℝ) := by
        have : 1 ≤ max C_scale 1 := le_max_right _ _; positivity
      rw [show ((max C_scale 1 * (B * 2 ^ k) : ℕ) : ℝ) =
          ((max C_scale 1 * B : ℕ) : ℝ) * (2 : ℝ) ^ k by push_cast; ring,
        Real.log_mul hCB_pos.ne' (by positivity), Real.log_pow]
      have hlogCB' : Real.log ((max C_scale 1 * B : ℕ) : ℝ) ≤ (k : ℝ) * Real.log 2 := hlogCB
      have : Real.log ((max C_scale 1 * B : ℕ) : ℝ) + (k : ℝ) * Real.log 2 ≤ 2 * (k : ℝ) * Real.log 2 := by
        linarith
      simpa [Nat.cast_mul] using this
  obtain ⟨k, hN2, hB0k, h1k, hlogN_ub⟩ := hev.exists
  let N := max C_scale 1 * (B * 2 ^ k)
  refine ⟨k, N, 0, Nat.mul_le_mul_right _ (le_max_left C_scale 1), ?_⟩
  have hle : ∀ y ∈ Finset.Ico 1 (N + 1), finiteOrbitMinC c 0 y ≤ N := fun y hy =>
    (finiteOrbitMinC_le_self c 0 y).trans (by have := (Finset.mem_Ico.mp hy).2; omega)
  have hmean := cesaroMeanNat_le_of_inv_tail (by omega : 1 ≤ N) hε_pos.le hle (hB₀ N hN2 0)
  have hces_eq : cesaroMeanNat (finiteOrbitMinC c 0) N = (totalMinC c N 0 : ℝ) / (N : ℝ) := by
    unfold cesaroMeanNat totalMinC; rw [one_div_mul_eq_div]; norm_cast
  have hterm_eps : ε * (1 + Real.log (N : ℝ)) ≤ (k : ℝ) / (4 * (K_pos : ℝ)) + ε := by
    have h1 : ε * Real.log (N : ℝ) ≤ (k : ℝ) / (4 * (K_pos : ℝ)) := by
      calc ε * Real.log (N : ℝ)
          ≤ ε * (2 * (k : ℝ) * Real.log 2) := mul_le_mul_of_nonneg_left hlogN_ub hε_pos.le
        _ = (k : ℝ) / (4 * (K_pos : ℝ)) := by dsimp [ε]; field_simp; ring
    linarith
  have heps_le : ε ≤ (k : ℝ) / (4 * (K_pos : ℝ)) := by
    have hl2_half : (1 / 2 : ℝ) ≤ Real.log 2 :=
      PostTaoBridge.SubpolynomialNaturalDensityRelay.real_log_two_ge_half.le
    have h4 : (4 : ℝ) ≤ 8 * Real.log 2 := by linarith
    have : ε ≤ 1 / (4 * (K_pos : ℝ)) := by
      dsimp [ε]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have hpos_k1 : (1 : ℝ) ≤ (k : ℝ) := by
      have := mul_le_mul_of_nonneg_right h1k (by positivity : (0 : ℝ) ≤ 4 * (K_pos : ℝ))
      have hposK : (1 : ℝ) ≤ (K_pos : ℝ) := by exact_mod_cast hatom.k_pos
      rw [div_mul_cancel₀ _ (by positivity)] at this
      linarith
    exact this.trans (div_le_div_of_nonneg_right hpos_k1 (by positivity))
  have hpos_k : 0 < (k : ℝ) := by
    have := mul_le_mul_of_nonneg_right h1k (by positivity : (0 : ℝ) ≤ 4 * (K_pos : ℝ))
    rw [div_mul_cancel₀ _ (by positivity)] at this
    linarith
  have hlt_real : (totalMinC c N 0 : ℝ) / (N : ℝ) < (k : ℝ) / (K_pos : ℝ) := by
    rw [← hces_eq]
    have hgap : 0 < (k : ℝ) / (4 * (K_pos : ℝ)) := by positivity
    have hk_sum : (k : ℝ) / (4 * (K_pos : ℝ)) + (k : ℝ) / (4 * (K_pos : ℝ)) +
        (k : ℝ) / (4 * (K_pos : ℝ)) + (k : ℝ) / (4 * (K_pos : ℝ)) = (k : ℝ) / (K_pos : ℝ) := by ring
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hmul_r : (K_pos : ℝ) * (totalMinC c N 0 : ℝ) < (N : ℝ) * (k : ℝ) := by
    have := (div_lt_div_iff₀ hN_pos hK_pos).mp hlt_real
    linarith
  exact_mod_cast hmul_r

/-! ## 3. Certified `3x + 5` Sharpness Witness & Principal `#307` -/

private lemma syrOddStepC_eq_of_eq {c x a u : ℕ} (hx : 1 ≤ x) (hu_odd : u % 2 = 1)
    (_hu_pos : 1 ≤ u) (h : 3 * x + c = 2 ^ a * u) : syrOddStepC c x = u := by
  have hv_zero : v2 u = 0 := by
    by_contra hne
    have h2 : 2 ∣ 2 ^ v2 u := dvd_pow_self 2 hne
    have h2u : 2 ∣ u := dvd_trans h2 (two_pow_v2_dvd (by omega))
    omega
  have hv_eq : ∀ k, v2 (2 ^ k * u) = k := by
    intro k; induction k with
    | zero => simpa using hv_zero
    | succ k ih =>
      rw [pow_succ', mul_assoc, v2_two_mul (Nat.mul_pos (Nat.two_pow_pos k) (by omega)), ih]; omega
  unfold syrOddStepC
  simp only [show x ≠ 0 by omega, ↓reduceIte, h, hv_eq a,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos a)]

/-- Under `3x + 5`, `19` is an `IsSyrBottomC 5 19` avoiding `< 19` yet landing below `20`,
    separating universal finite ceilings from `p₁ = 1`. -/
theorem three_x_plus_5_ceiling_vs_p1_sharpness :
    IsSyrBottomC 5 19 ∧ ¬ LandsBelowC 5 19 19 ∧ LandsBelowC 5 20 19 := by
  have h1 : syrOddStepC 5 19 = 31 := syrOddStepC_eq_of_eq (a := 1) (by decide) (by decide) (by decide) (by norm_num)
  have h2 : syrOddStepC 5 31 = 49 := syrOddStepC_eq_of_eq (a := 1) (by decide) (by decide) (by decide) (by norm_num)
  have h3 : syrOddStepC 5 49 = 19 := syrOddStepC_eq_of_eq (a := 3) (by decide) (by decide) (by decide) (by norm_num)
  have hsyr : Nat.iterate (syrOddStepC 5) 3 19 = 19 := by
    simp [Function.iterate_succ_apply, h1, h2, h3]
  have hmin : ∀ j : ℕ, 19 ≤ Nat.iterate (syrOddStepC 5) j 19 := by
    intro j
    have hmod : Nat.iterate (syrOddStepC 5) j 19 = Nat.iterate (syrOddStepC 5) (j % 3) 19 := by
      have hdm := Nat.div_add_mod j 3
      conv_lhs => rw [← hdm]
      have hiter : ∀ q r : ℕ,
          Nat.iterate (syrOddStepC 5) (3 * q + r) 19 = Nat.iterate (syrOddStepC 5) r 19 := by
        intro q r
        induction q with
        | zero => simp
        | succ q ih =>
          rw [show 3 * (q + 1) + r = (3 * q + r) + 3 by omega, Function.iterate_add_apply, hsyr, ih]
      exact hiter (j / 3) (j % 3)
    rw [hmod]
    have hlt : j % 3 < 3 := Nat.mod_lt j (by decide)
    interval_cases j % 3 <;> simp [Function.iterate_succ_apply, h1, h2]
  have hbot : IsSyrBottomC 5 19 := ⟨by decide, by decide, hmin⟩
  have hreach : SyrReachesAsMinC 5 19 19 := ⟨⟨0, rfl⟩, hmin⟩
  exact ⟨hbot, (stays_above_of_syr_min (by decide) (by decide) (by decide) hreach le_rfl).2,
    ⟨0, by decide⟩⟩

/-- **Principal Declaration `#307` (`odd_c_ceiling_and_escape_bridge_core`):**
    Unconditional odd-`c` ceiling, octave-bottom, cost-of-escape, repeats-of-small-means,
    `PT #306` `o(1/(B+1))` zero-divergent composition, and `3x + 5` sharpness witness
    (`collatz_conjecture_closed = false`). -/
theorem odd_c_ceiling_and_escape_bridge_core :
    (∀ (c K_pos C_scale M : ℕ), c % 2 = 1 → OddCEntryAtom c K_pos C_scale →
      Tendsto (fun N : ℕ => natDensity {y : ℕ | LandsBelowC c M y} N) atTop (𝓝 1) →
      ∀ x : ℕ, 1 ≤ x → LandsBelowC c M x) ∧
    (∀ (c K_pos C_scale x k N T : ℕ), c % 2 = 1 → OddCEntryAtom c K_pos C_scale →
      x % 2 = 1 → 1 ≤ x →
      (∀ i j : ℕ, Nat.iterate (syrOddStepC c) i x = Nat.iterate (syrOddStepC c) j x → i = j) →
      C_scale * (max x c * 2 ^ k) ≤ N → N * k ≤ K_pos * totalMinC c N T) ∧
    (∀ (c K_pos C_scale : ℕ), c % 2 = 1 → OddCEntryAtom c K_pos C_scale →
      (∀ B : ℕ, 1 ≤ B → ∃ k N T : ℕ, C_scale * (B * 2 ^ k) ≤ N ∧ K_pos * totalMinC c N T < N * k) →
      ∀ x : ℕ, 1 ≤ x → ∃ i j : ℕ, i < j ∧
        Nat.iterate (collatzShortcutC c) i x = Nat.iterate (collatzShortcutC c) j x) ∧
    (∀ (c K_pos C_scale : ℕ), c % 2 = 1 → OddCEntryAtom c K_pos C_scale →
      (∀ ε > 0, ∃ B₀ : ℕ, ∀ N ≥ 2, ∀ T : ℕ, ∀ B, B₀ ≤ B → B < N →
        natDensity (tailExceedSet (finiteOrbitMinC c T) B) N ≤ ε / ((B + 1 : ℕ) : ℝ)) →
      ∀ x : ℕ, 1 ≤ x → ∃ i j : ℕ, i < j ∧
        Nat.iterate (collatzShortcutC c) i x = Nat.iterate (collatzShortcutC c) j x) ∧
    (IsSyrBottomC 5 19 ∧ ¬ LandsBelowC 5 19 19 ∧ LandsBelowC 5 20 19) :=
  ⟨fun _ _ _ _ hc ha hd => odd_c_fixed_ceiling_of_entry_atom hc ha hd,
   fun _ _ _ _ _ _ _ hc ha hxo hx hinj hN => odd_c_cost_of_escape_of_entry_atom hc ha hxo hx hinj hN,
   fun _ _ _ hc ha hs => odd_c_repeats_of_small_means_of_entry_atom hc ha hs,
   fun _ _ _ hc ha ho => odd_c_zero_divergent_of_little_o_inv_tail_and_entry_atom hc ha ho,
   three_x_plus_5_ceiling_vs_p1_sharpness⟩

end PostTaoBridge.OddCCeilingAndEscapeBridgeCore

/- APAF Bioinformatics | OddCCeilingAndEscapeBridgeCore.lean | Approved | 2026-12-28 -/
