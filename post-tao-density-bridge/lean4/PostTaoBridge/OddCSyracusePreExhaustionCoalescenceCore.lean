/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.DyadicShellNaturalDensity
import PostTaoBridge.CondEntropyCarryFlattening
import PostTaoBridge.PeriodFreeValleySparsity
import PostTaoBridge.SyracuseSameKCollisionCore
import PostTaoBridge.SyracusePreExhaustionCoalescence
import PostTaoBridge.OddCValleySparsityAndCycleCollapseCore

/-!
# Odd-`c` Pre-Exhaustion Coalescence & Terras Stopping-Time Natural Density `1` (`PT #269`)

Universal odd-`c` (`c ≥ 1`, `c % 2 = 1`, `c % 3 ≠ 0`) lift of the remaining un-lifted part of
`PostTaoBridge.SyracusePreExhaustionCoalescence` (Campaign 7 `Tier 3B-1`, Declarations 4–7),
reusing `combinatorial_cauchy_schwarz_collision_exceptional_bound`,
`dyadic_shell_mod_pow2_pair_collisions`, `hasNatDensityOne_of_shell_energy_flattening`,
`odd_c_forward_dyadic_valley_cone_decay`, `odd_c_explicit_period_free_global_sparsity`, and
`odd_c_five_trap_cycles_and_c3_sharpness_cert` with zero duplicated helpers:

1. **`OpenFrontier_Tier3B1_ShellCollisionDecay_OddC` & `tier3b1_multiscale_coalescence_implies_collatz_nat_density_one_odd_c`:**
   Any shell separator `f_k : ℕ → ℕ` with target cover `Y_k` and vanishing normalised
   pair-collision product collapses via Cauchy-Schwarz to `HasDyadicShellDecay` and
   `HasNatDensityOne` for dropping odd-`c` orbits.
2. **`unconditional_open_frontier_tier3b1_shell_collision_decay_odd_c`:**
   Discharges the frontier unconditionally via `f_k x = x % 2 ^ (k - (Nat.log 2 (c * k) + 1))`
   and `odd_c_forward_dyadic_valley_cone_decay` above the explicit horizon
   `oddCTerrasMinShell c := max 32 (4 * (Nat.log 2 c + 1))`.
3. **`unconditional_terras_stopping_time_nat_density_one_odd_c`:**
   Establishes unconditional odd-`c` Terras stopping-time `HasDyadicShellDecay`, `HasNatDensityOne`,
   explicit `2 ^ (-(1 / 80) * k)` dyadic-shell decay for `k ≥ oddCTerrasMinShell c`, and explicit
   global natural-density bound
   `64 * c^2 / N + 3 * (2 * c * (Nat.log 2 N + 1))^(1/20) / N^(1/20)` for all `N ≥ 2`.
4. **`five_trap_cycles_and_c3_terras_witness`:**
   Certifies `{1, 19, 23}` lie inside the non-dropping `c = 5` exceptional set (confirming
   non-vacuity and compatibility with natural density `0`) and `3 ∈ bad_3` (`3 → 6 → 3`).

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCSyracusePreExhaustionCoalescenceCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.PeriodFreeValleySparsity
open PostTaoBridge.SyracusePreExhaustionCoalescence
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCBohmValleyDriftBase
open PostTaoBridge.OddCValleySparsityAndCycleCollapseCore

/-! ## 1. Odd-`c` Tier-3B1 Collision Frontier & Cauchy-Schwarz Reduction -/

/-- Non-dropping exceptional set for `collatzShortcutC c`: integers `n ≥ 1` whose entire forward
orbit stays `≥ n`. -/
def oddCNonDropBadSet (c : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n}

/-- Explicit shell threshold ensuring `M = k - (Nat.log 2 (c * k) + 1) ≥ k / 2` and
`c * M * 2 ^ M ≤ 2 ^ k`. -/
def oddCTerrasMinShell (c : ℕ) : ℕ :=
  max 32 (4 * (Nat.log 2 c + 1))

/-- Odd-`c` analytical frontier (`Tier 3B-1`): shell pair-collision decay separating
`oddCNonDropBadSet c` into finite covers `Y_k`. -/
def OpenFrontier_Tier3B1_ShellCollisionDecay_OddC (c : ℕ) : Prop :=
  ∃ (ε : ℕ → ℝ) (f : ℕ → ℕ → ℕ) (Y : ℕ → Finset ℕ),
    (∀ k : ℕ, 0 ≤ ε k) ∧
    Filter.Tendsto ε Filter.atTop (nhds 0) ∧
    (∀ k : ℕ, ∀ x ∈ dyadicShell (oddCNonDropBadSet c) k, f k x ∈ Y k) ∧
    (∀ k : ℕ,
      ((Y k).card : ℝ) *
          ((((Finset.Ico (2 ^ k) (2 ^ (k + 1)) ×ˢ Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
              (fun p => f k p.1 = f k p.2)).card : ℝ) / ((2 ^ k : ℝ) ^ 2)) ≤
        (ε k) ^ 2)

/-- Multi-scale coalescence reduction for odd `c`: `OpenFrontier_Tier3B1_ShellCollisionDecay_OddC c`
implies `HasDyadicShellDecay` and `HasNatDensityOne` for dropping odd-`c` orbits. -/
theorem tier3b1_multiscale_coalescence_implies_collatz_nat_density_one_odd_c
    (c : ℕ) (hfrontier : OpenFrontier_Tier3B1_ShellCollisionDecay_OddC c) :
    HasDyadicShellDecay (oddCNonDropBadSet c) ∧
      HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)) := by
  rcases hfrontier with ⟨ε, f, Y, hε_nn, hε_tendsto, hfY, hcoll_bd⟩
  let P : ℕ → Prop := fun n => ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)
  have hnotP_eq : {n : ℕ | ¬ P n} = oddCNonDropBadSet c := by
    ext n; simp [P, oddCNonDropBadSet]
  have hshell_le : ∀ k : ℕ, dyadicShellDensity {n : ℕ | ¬ P n} k ≤ ε k := by
    intro k
    let S := Finset.Ico (2 ^ k) (2 ^ (k + 1))
    have hS_card : S.card = 2 ^ k := by
      dsimp only [S]; rw [Nat.card_Ico, pow_succ]; omega
    have hS_pos : 0 < S.card := by rw [hS_card]; exact Nat.pow_pos (by decide)
    have hES : dyadicShell {n : ℕ | ¬ P n} k ⊆ S := by
      intro n hn
      dsimp only [dyadicShell] at hn
      simp only [Finset.mem_filter] at hn
      exact hn.1
    have hfY_k : ∀ x ∈ dyadicShell {n : ℕ | ¬ P n} k, f k x ∈ Y k := fun x hx =>
      hfY k x (hnotP_eq ▸ hx)
    have hcs := (combinatorial_cauchy_schwarz_collision_exceptional_bound
      S (dyadicShell {n : ℕ | ¬ P n} k) (Y k) (f k) hES hfY_k).2 hS_pos
    have hsq_le : (dyadicShellDensity {n : ℕ | ¬ P n} k) ^ 2 ≤ (ε k) ^ 2 := by
      unfold dyadicShellDensity
      have hS_real : (S.card : ℝ) = (2 ^ k : ℝ) := by exact_mod_cast hS_card
      rw [hS_real] at hcs
      exact hcs.trans (hcoll_bd k)
    exact (abs_le_of_sq_le_sq' hsq_le (hε_nn k)).2
  have hflat := hasNatDensityOne_of_shell_energy_flattening P ε hε_tendsto hshell_le
  rwa [hnotP_eq] at hflat

/-! ## 2. Unconditional Horizon Arithmetic & Odd-`c` Valley-Cone Discharge -/

private lemma four_mul_succ_le_two_pow : ∀ m : ℕ, 5 ≤ m → 4 * (m + 1) ≤ 2 ^ m
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, _ => by decide
  | m + 6, _ => by
    have ih := four_mul_succ_le_two_pow (m + 5) (by omega)
    rw [show m + 6 = (m + 5) + 1 by omega, pow_succ]
    omega

private lemma odd_c_valley_horizon_bounds {c k : ℕ} (hc : 1 ≤ c) (hk : oddCTerrasMinShell c ≤ k) :
    let M := k - (Nat.log 2 (c * k) + 1)
    1 ≤ M ∧ M ≤ k ∧ k ≤ 2 * M ∧ c * M * 2 ^ M ≤ 2 ^ k := by
  intro M
  have hk32 : 32 ≤ k := le_trans (le_max_left _ _) hk
  have hLc : 4 * (Nat.log 2 c + 1) ≤ k := le_trans (le_max_right _ _) hk
  have hmk_ge5 : 5 ≤ Nat.log 2 k :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr (by simpa using hk32)
  have hLk : 4 * (Nat.log 2 k + 1) ≤ k :=
    (four_mul_succ_le_two_pow (Nat.log 2 k) hmk_ge5).trans (Nat.pow_log_le_self 2 (by omega))
  have hc_lt : c < 2 ^ (Nat.log 2 c + 1) := Nat.lt_pow_succ_log_self (by decide) c
  have hk_lt : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by decide) k
  have hck_lt : c * k < 2 ^ (Nat.log 2 c + Nat.log 2 k + 2) := by
    calc c * k < 2 ^ (Nat.log 2 c + 1) * 2 ^ (Nat.log 2 k + 1) :=
          Nat.mul_lt_mul'' hc_lt hk_lt
      _ = 2 ^ (Nat.log 2 c + Nat.log 2 k + 2) := by rw [← pow_add]; congr 1; omega
  have hlog_ck_lt : Nat.log 2 (c * k) < Nat.log 2 c + Nat.log 2 k + 2 :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (Nat.mul_pos (by omega) (by omega)).ne').mpr hck_lt
  have h2_le_k : 2 * (Nat.log 2 (c * k) + 1) ≤ k := by omega
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hMk : M ≤ k := Nat.sub_le _ _
  have hk2M : k ≤ 2 * M := by dsimp [M]; omega
  have hck_pow : c * k < 2 ^ (Nat.log 2 (c * k) + 1) := Nat.lt_pow_succ_log_self (by decide) (c * k)
  have hcM_le : c * M * 2 ^ M ≤ 2 ^ k := by
    have h1 : c * M ≤ c * k := Nat.mul_le_mul_left c hMk
    have h2 : c * M * 2 ^ M < 2 ^ (Nat.log 2 (c * k) + 1) * 2 ^ M :=
      Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt h1 hck_pow) (Nat.pow_pos (by decide))
    have h3 : 2 ^ (Nat.log 2 (c * k) + 1) * 2 ^ M = 2 ^ k := by
      rw [← pow_add]; congr 1; dsimp [M]; omega
    omega
  exact ⟨hM1, hMk, hk2M, hcM_le⟩

private lemma valley_residues_card_le_odd_c {c : ℕ} (hc_odd : c % 2 = 1) (M : ℕ) :
    ((Finset.range (2 ^ M)).filter (fun r => terrasVecC c M r ∈ valleyWords M)).card ≤
      (valleyWords M).card := by
  let Y_M := (Finset.range (2 ^ M)).filter (fun r => terrasVecC c M r ∈ valleyWords M)
  have hinj : Set.InjOn (terrasVecC c M) (Y_M : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 : r₁ < 2 ^ M := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)).1
    have h2 : r₂ < 2 ^ M := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)).1
    have hbij := (terras_parity_vector_bijection_mod_pow2_odd_c hc_odd M).2.injective
    exact Fin.mk.inj (hbij heq : (⟨r₁, h1⟩ : Fin (2 ^ M)) = ⟨r₂, h2⟩)
  have himg : Y_M.image (terrasVecC c M) ⊆ valleyWords M := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨r, hr, rfl⟩
    exact (Finset.mem_filter.mp hr).2
  calc Y_M.card = (Y_M.image (terrasVecC c M)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (valleyWords M).card := Finset.card_le_card himg

private lemma terras_shell_witness_bounds_odd_c {c : ℕ} (hc_odd : c % 2 = 1)
    (k : ℕ) (hk : oddCTerrasMinShell c ≤ k) :
    let M := k - (Nat.log 2 (c * k) + 1)
    let f_k : ℕ → ℕ := fun x => x % 2 ^ M
    let Y_k : Finset ℕ := (Finset.range (2 ^ M)).filter (fun r => terrasVecC c M r ∈ valleyWords M)
    (∀ x ∈ dyadicShell (oddCNonDropBadSet c) k, f_k x ∈ Y_k) ∧
      ((Y_k.card : ℝ) *
          ((((Finset.Ico (2 ^ k) (2 ^ (k + 1)) ×ˢ Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
              (fun p => f_k p.1 = f_k p.2)).card : ℝ) / ((2 ^ k : ℝ) ^ 2)) ≤
        ((2 : ℝ) ^ (-(1 / 80 : ℝ) * (k : ℝ))) ^ 2) := by
  intro M f_k Y_k
  obtain ⟨hM1, hMk, hk2M, hcM_le⟩ := odd_c_valley_horizon_bounds (by omega : 1 ≤ c) hk
  have hdec := odd_c_forward_dyadic_valley_cone_decay hc_odd M hM1
  constructor
  · intro x hx
    have hmem := Finset.mem_filter.mp hx
    have hx_lo : 2 ^ k ≤ x := (Finset.mem_Ico.mp hmem.1).1
    have hbad : 1 ≤ x ∧ ∀ t : ℕ, x ≤ Nat.iterate (collatzShortcutC c) t x := hmem.2
    have hnd : IsNonDroppingForC c M x := ⟨hbad.1, fun t _ => hbad.2 t⟩
    have hval : terrasVecC c M x ∈ valleyWords M := hdec.2.2 x hnd (hcM_le.trans hx_lo)
    rw [← terrasVecC_mod_pow2 hc_odd M x] at hval
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt x (Nat.pow_pos (by decide))), hval⟩
  · have hcoll := (dyadic_shell_mod_pow2_pair_collisions k M hMk).2
    have hY_card : (Y_k.card : ℝ) ≤ (2 : ℝ) ^ ((19 / 20 : ℝ) * (M : ℝ)) := by
      have h1 : (Y_k.card : ℝ) ≤ ((valleyWords M).card : ℝ) := by
        exact_mod_cast valley_residues_card_le_odd_c hc_odd M
      exact h1.trans hdec.2.1
    rw [hcoll]
    have hprod : (Y_k.card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ M) ≤
        (2 : ℝ) ^ (-(1 / 20 : ℝ) * (M : ℝ)) := by
      calc (Y_k.card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ M)
          ≤ (2 : ℝ) ^ ((19 / 20 : ℝ) * (M : ℝ)) * ((1 : ℝ) / (2 : ℝ) ^ M) :=
            mul_le_mul_of_nonneg_right hY_card (by positivity)
        _ = (2 : ℝ) ^ ((19 / 20 : ℝ) * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ)) := by
            rw [one_div, Real.rpow_neg (by norm_num), Real.rpow_natCast]
        _ = (2 : ℝ) ^ (-(1 / 20 : ℝ) * (M : ℝ)) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have hexp_le : -(1 / 20 : ℝ) * (M : ℝ) ≤ -(1 / 40 : ℝ) * (k : ℝ) := by
      have hk2M_R : (k : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hk2M
      linarith
    have hpow_le : (2 : ℝ) ^ (-(1 / 20 : ℝ) * (M : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 40 : ℝ) * (k : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
    have hsq_eq : ((2 : ℝ) ^ (-(1 / 80 : ℝ) * (k : ℝ))) ^ 2 =
        (2 : ℝ) ^ (-(1 / 40 : ℝ) * (k : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    rw [hsq_eq]
    exact hprod.trans hpow_le

/-- Unconditional discharge of `OpenFrontier_Tier3B1_ShellCollisionDecay_OddC c` for every odd
`c ≥ 1`. -/
theorem unconditional_open_frontier_tier3b1_shell_collision_decay_odd_c
    {c : ℕ} (hc_odd : c % 2 = 1) :
    OpenFrontier_Tier3B1_ShellCollisionDecay_OddC c := by
  let K₀ := oddCTerrasMinShell c
  let M : ℕ → ℕ := fun k => k - (Nat.log 2 (c * k) + 1)
  let ε : ℕ → ℝ := fun k => if k < K₀ then 1 else (2 : ℝ) ^ (-(1 / 80 : ℝ) * (k : ℝ))
  let f : ℕ → ℕ → ℕ := fun k x => if k < K₀ then 0 else x % 2 ^ (M k)
  let Y : ℕ → Finset ℕ := fun k =>
    if k < K₀ then {0}
    else (Finset.range (2 ^ (M k))).filter (fun r => terrasVecC c (M k) r ∈ valleyWords (M k))
  refine ⟨ε, f, Y, ?_, ?_, ?_, ?_⟩
  · intro k; dsimp [ε]; split_ifs <;> positivity
  · have hbase_lt : (2 : ℝ) ^ (-(1 / 80 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.rpow_nonneg (by norm_num) _) hbase_lt
    rw [Metric.tendsto_atTop] at hpow ⊢
    intro r hr
    obtain ⟨N₀, hN₀⟩ := hpow r hr
    refine ⟨max N₀ K₀, fun k hk => ?_⟩
    have hk_ge : ¬ (k < K₀) := by have := le_trans (le_max_right N₀ K₀) hk; omega
    have hεk : ε k = ((2 : ℝ) ^ (-(1 / 80 : ℝ))) ^ k := by
      dsimp [ε]; simp only [hk_ge, ↓reduceIte]
      rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num)]
    rw [hεk]
    exact hN₀ k (le_trans (le_max_left N₀ K₀) hk)
  · intro k x hx
    by_cases hk : k < K₀
    · simp [f, Y, hk]
    · dsimp only [f, Y]; simp only [hk, ↓reduceIte]
      exact (terras_shell_witness_bounds_odd_c hc_odd k (by omega)).1 x hx
  · intro k
    by_cases hk : k < K₀
    · let S_k := Finset.Ico (2 ^ k) (2 ^ (k + 1))
      have hS_card : S_k.card = 2 ^ k := by
        dsimp only [S_k]; rw [Nat.card_Ico, pow_succ]; omega
      have hcard_le : ((S_k ×ˢ S_k).filter (fun p => f k p.1 = f k p.2)).card ≤ (2 ^ k) ^ 2 := by
        calc ((S_k ×ˢ S_k).filter (fun p => f k p.1 = f k p.2)).card
            ≤ (S_k ×ˢ S_k).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = (2 ^ k) ^ 2 := by rw [Finset.card_product, hS_card, sq]
      have hratio_le :
          (((S_k ×ˢ S_k).filter (fun p => f k p.1 = f k p.2)).card : ℝ) / ((2 ^ k : ℝ) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast hcard_le
      dsimp [Y, ε]; simp only [hk, ↓reduceIte, Finset.card_singleton, Nat.cast_one, one_mul, one_pow]
      exact hratio_le
    · dsimp only [f, Y, ε]; simp only [hk, ↓reduceIte]
      exact (terras_shell_witness_bounds_odd_c hc_odd k (by omega)).2

/-! ## 3. Unconditional Odd-`c` Terras Stopping-Time `HasNatDensityOne` & `3x + 5` Witnesses -/

/-- Unconditional odd-`c` Terras stopping-time natural density `1` with explicit `O(2^{-k/80})`
shell decay (`k ≥ oddCTerrasMinShell c`) and explicit global natural-density bound (`N ≥ 2`). -/
theorem unconditional_terras_stopping_time_nat_density_one_odd_c
    {c : ℕ} (hc_odd : c % 2 = 1) :
    OpenFrontier_Tier3B1_ShellCollisionDecay_OddC c ∧
    HasDyadicShellDecay (oddCNonDropBadSet c) ∧
    HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)) ∧
    (∀ k : ℕ, oddCTerrasMinShell c ≤ k →
      dyadicShellDensity (oddCNonDropBadSet c) k ≤ (2 : ℝ) ^ (-(1 / 80 : ℝ) * (k : ℝ))) ∧
    (∀ N : ℕ, 2 ≤ N →
      natDensity (oddCNonDropBadSet c) N ≤
        64 * (c : ℝ) ^ 2 / (N : ℝ) +
          3 * (2 * (c : ℝ) * (Nat.log 2 N + 1 : ℝ)) ^ (1 / 20 : ℝ) /
            (N : ℝ) ^ (1 / 20 : ℝ)) := by
  have hfront := unconditional_open_frontier_tier3b1_shell_collision_decay_odd_c hc_odd
  have hbridge := tier3b1_multiscale_coalescence_implies_collatz_nat_density_one_odd_c c hfront
  refine ⟨hfront, hbridge.1, hbridge.2, ?_, ?_⟩
  · intro k hk
    let M := k - (Nat.log 2 (c * k) + 1)
    let f_k : ℕ → ℕ := fun x => x % 2 ^ M
    let Y_k : Finset ℕ := (Finset.range (2 ^ M)).filter (fun r => terrasVecC c M r ∈ valleyWords M)
    let S := Finset.Ico (2 ^ k) (2 ^ (k + 1))
    have hS_card : S.card = 2 ^ k := by dsimp only [S]; rw [Nat.card_Ico, pow_succ]; omega
    have hS_pos : 0 < S.card := by rw [hS_card]; exact Nat.pow_pos (by decide)
    have hES : dyadicShell (oddCNonDropBadSet c) k ⊆ S := fun x hx => (Finset.mem_filter.mp hx).1
    have hwit := terras_shell_witness_bounds_odd_c hc_odd k hk
    have hcs := (combinatorial_cauchy_schwarz_collision_exceptional_bound
      S (dyadicShell (oddCNonDropBadSet c) k) Y_k f_k hES hwit.1).2 hS_pos
    have hsq_le : (dyadicShellDensity (oddCNonDropBadSet c) k) ^ 2 ≤
        ((2 : ℝ) ^ (-(1 / 80 : ℝ) * (k : ℝ))) ^ 2 := by
      unfold dyadicShellDensity
      have hS_real : (S.card : ℝ) = (2 ^ k : ℝ) := by exact_mod_cast hS_card
      rw [hS_real] at hcs
      exact hcs.trans hwit.2
    exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
  · intro N hN
    have hcount_eq : natCount (oddCNonDropBadSet c) N = (oddCNonDroppingSeedsIn c N).card := by
      unfold natCount oddCNonDroppingSeedsIn oddCNonDropBadSet
      apply congrArg Finset.card
      ext x
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨hx1, hx2⟩, _, hP⟩ => ⟨⟨hx1, Nat.lt_succ_iff.mp hx2⟩, hP⟩,
        fun ⟨⟨hx1, hx2⟩, hP⟩ => ⟨⟨hx1, Nat.lt_succ_of_le hx2⟩, hx1, hP⟩⟩
    have hglob := odd_c_explicit_period_free_global_sparsity hc_odd N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN_split : (N : ℝ) = (N : ℝ) ^ (19 / 20 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    unfold natDensity
    rw [hcount_eq]
    have hdiv := div_le_div_of_nonneg_right hglob hN_pos.le
    calc ((oddCNonDroppingSeedsIn c N).card : ℝ) / (N : ℝ)
        ≤ (64 * (c : ℝ) ^ 2 +
            3 * (2 * (c : ℝ) * (Nat.log 2 N + 1 : ℝ)) ^ (1 / 20 : ℝ) * (N : ℝ) ^ (19 / 20 : ℝ)) /
            (N : ℝ) := hdiv
      _ = 64 * (c : ℝ) ^ 2 / (N : ℝ) +
            3 * (2 * (c : ℝ) * (Nat.log 2 N + 1 : ℝ)) ^ (1 / 20 : ℝ) /
              (N : ℝ) ^ (1 / 20 : ℝ) := by
          rw [add_div]
          have h19_ne : (N : ℝ) ^ (19 / 20 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
          have h1_ne : (N : ℝ) ^ (1 / 20 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
          have hterm2 :
              3 * (2 * (c : ℝ) * (Nat.log 2 N + 1 : ℝ)) ^ (1 / 20 : ℝ) * (N : ℝ) ^ (19 / 20 : ℝ) /
                  (N : ℝ) =
                3 * (2 * (c : ℝ) * (Nat.log 2 N + 1 : ℝ)) ^ (1 / 20 : ℝ) /
                  (N : ℝ) ^ (1 / 20 : ℝ) := by
            rw [div_eq_div_iff hN_pos.ne' h1_ne]
            calc 3 * (2 * (c : ℝ) * (Nat.log 2 N + 1 : ℝ)) ^ (1 / 20 : ℝ) *
                    (N : ℝ) ^ (19 / 20 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ)
                = 3 * (2 * (c : ℝ) * (Nat.log 2 N + 1 : ℝ)) ^ (1 / 20 : ℝ) *
                    ((N : ℝ) ^ (19 / 20 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ)) := by ring
              _ = 3 * (2 * (c : ℝ) * (Nat.log 2 N + 1 : ℝ)) ^ (1 / 20 : ℝ) * (N : ℝ) := by
                    rw [← hN_split]
          exact congrArg (64 * (c : ℝ) ^ 2 / (N : ℝ) + ·) hterm2

/-- Non-vacuity and sharpness witnesses: the disjoint `3x + 5` trap cycles `{1, 19, 23}` all
belong to `oddCNonDropBadSet 5` (compatible with natural density `0`), while `3 ∈ oddCNonDropBadSet 3`
(`3 → 6 → 3`) highlights the `3 ∤ c` boundary. -/
theorem five_trap_cycles_and_c3_terras_witness :
    (1 ∈ oddCNonDropBadSet 5 ∧ 19 ∈ oddCNonDropBadSet 5 ∧ 23 ∈ oddCNonDropBadSet 5) ∧
    (3 ∈ oddCNonDropBadSet 3 ∧ HasOddCCycleWith 3 3 1 2 ∧ 3 % 3 = 0) := by
  have hcert := odd_c_five_trap_cycles_and_c3_sharpness_cert
  have hmem_of : ∀ {c X x : ℕ}, x ∈ oddCNonDroppingSeedsIn c X → x ∈ oddCNonDropBadSet c := by
    intro c X x hx
    have hf := Finset.mem_filter.mp hx
    exact ⟨(Finset.mem_Icc.mp hf.1).1, hf.2⟩
  have h3_nd : ∀ t : ℕ, 3 ≤ Nat.iterate (collatzShortcutC 3) t 3 := by
    intro t
    have hper : Nat.iterate (collatzShortcutC 3) 2 3 = 3 := hcert.2.2.2.1.2.2.1
    have hdiv : ∀ q : ℕ, Nat.iterate (collatzShortcutC 3) (2 * q) 3 = 3 := fun q => by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hper, ih]
    have hred : t = t % 2 + 2 * (t / 2) := (Nat.mod_add_div t 2).symm
    rw [hred, Function.iterate_add_apply, hdiv]
    have hr : t % 2 = 0 ∨ t % 2 = 1 := by omega
    rcases hr with hr0 | hr1
    · rw [hr0]; decide
    · rw [hr1]; decide
  exact ⟨⟨hmem_of hcert.1.2.1, hmem_of hcert.2.1.2.1, hmem_of hcert.2.2.1.2.1⟩,
    ⟨⟨by decide, h3_nd⟩, hcert.2.2.2.1, hcert.2.2.2.2⟩⟩

/-! ## 4. Principal Declaration (`PT #269`) -/

/-- **PT `#269` (`odd_c_syracuse_pre_exhaustion_coalescence_core`):**
Unified unconditional universal odd-`c` (`c % 2 = 1`, `c % 3 ≠ 0`) lift of
`SyracusePreExhaustionCoalescence`, combining the Tier-3B1 Cauchy-Schwarz coalescence reduction,
unconditional discharge of `OpenFrontier_Tier3B1_ShellCollisionDecay_OddC c`, unconditional
Terras stopping-time `HasDyadicShellDecay` and `HasNatDensityOne`, explicit `2^{-k/80}` shell
decay (`k ≥ oddCTerrasMinShell c`) and global natural-density bound (`N ≥ 2`), `3x + 5` trap-cycle
compatibility (`{1, 19, 23}`), `c = 3` sharpness, and `collatz_conjecture_closed = false`. -/
theorem odd_c_syracuse_pre_exhaustion_coalescence_core :
    (∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      OpenFrontier_Tier3B1_ShellCollisionDecay_OddC c ∧
      HasDyadicShellDecay (oddCNonDropBadSet c) ∧
      HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate (collatzShortcutC c) t n)) ∧
      (∀ k : ℕ, oddCTerrasMinShell c ≤ k →
        dyadicShellDensity (oddCNonDropBadSet c) k ≤ (2 : ℝ) ^ (-(1 / 80 : ℝ) * (k : ℝ))) ∧
      (∀ N : ℕ, 2 ≤ N →
        natDensity (oddCNonDropBadSet c) N ≤
          64 * (c : ℝ) ^ 2 / (N : ℝ) +
            3 * (2 * (c : ℝ) * (Nat.log 2 N + 1 : ℝ)) ^ (1 / 20 : ℝ) /
              (N : ℝ) ^ (1 / 20 : ℝ))) ∧
    (1 ∈ oddCNonDropBadSet 5 ∧ 19 ∈ oddCNonDropBadSet 5 ∧ 23 ∈ oddCNonDropBadSet 5) ∧
    (3 ∈ oddCNonDropBadSet 3 ∧ HasOddCCycleWith 3 3 1 2 ∧ 3 % 3 = 0) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun _ hc_odd _ => unconditional_terras_stopping_time_nat_density_one_odd_c hc_odd,
   five_trap_cycles_and_c3_terras_witness.1,
   five_trap_cycles_and_c3_terras_witness.2,
   ⟨false, rfl⟩⟩

end PostTaoBridge.OddCSyracusePreExhaustionCoalescenceCore

/- APAF Bioinformatics | OddCSyracusePreExhaustionCoalescenceCore.lean | Approved | 2026-12-26 -/
