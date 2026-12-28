/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityBase
import PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityCore
import PostTaoBridge.OddCLocalDescentAndCriticalExponentBase
import PostTaoBridge.OddCCeilingAndEscapeBridgeBase
import PostTaoBridge.OddCCeilingAndEscapeBridgeCore
import PostTaoBridge.OddCAboveMinBackwardTreeBase

/-!
# Odd-`c` Dirichlet Fixed-Ceiling Bridge & Unconditional Multi-Orbit `2/5` Escape (`PT #308`)

Zero-`PT #298`, zero-legacy-hub structural milestone uniting `PT #305`, `PT #306`, `PT #307`,
and `OddCAboveMinBackwardTreeBase`:

1. **Exact finite-`N` Abel summation lower-bound transfer (`σ ≥ 0`) & divergence (`σ ∈ [0, 1]`):**
   `dirichletDensityAt_ge_of_natDensity_ge` and `dirichletNorm_tendsto_atTop_of_le_one`.
2. **Dirichlet / logarithmic-density fixed-ceiling bridge (`σ ∈ [0, 1]`):**
   `odd_c_dirichlet_fixed_ceiling_of_entry_atom_coprime3`, requiring only
   `OddCEntryAtomCoprime3` (`3 ∤ b`) and covering natural density (`σ = 0`), intermediate
   Dirichlet densities (`0 < σ < 1`), and Tao's logarithmic density (`σ = 1`).
3. **Multi-orbit `α`-moment cost-of-escape (`α ∈ (0, 1]`) & zero-hypothesis `α = 2/5` corollary:**
   `odd_c_multi_orbit_pow_cost_of_escape` and
   `odd_c_unconditional_multi_orbit_two_fifths_escape` (`K_pos = 600`, `C_scale = 1`).
4. **Certified separation foils:** `3x + 5` exact `5 * m` scaling + non-vacuity,
   `3x + 3` exact `3 * m` scaling (showing `3 ∤ c` necessity), and `5x + 1` contrast.
5. **Principal declaration `#308`:** `odd_c_entry_atom_pow_and_dirichlet_ceiling_core`
   (`collatz_conjecture_closed = false`).

Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCEntryAtomPowAndDirichletCeilingCore

open scoped BigOperators Classical Topology
open Filter Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityBase
open PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityCore
open PostTaoBridge.OddCCeilingAndEscapeBridgeBase
open PostTaoBridge.OddCCeilingAndEscapeBridgeCore
open PostTaoBridge.OddCAboveMinBackwardTreeBase

/-! ## 1. Exact Finite-`N` Abel Summation Transfer & Divergence (`σ ∈ [0, 1]`) -/

private lemma natCount_succ_eq (S : Set ℕ) (n : ℕ) :
    (natCount S (n + 1) : ℝ) = (natCount S n : ℝ) + if n + 1 ∈ S then 1 else 0 := by
  unfold natCount
  have heq : Finset.Ico 1 (n + 2) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnot : n + 1 ∉ Finset.Ico 1 (n + 1) := by simp
  rw [heq, Finset.filter_insert]
  by_cases h : n + 1 ∈ S
  · simp only [h, ↓reduceIte, Finset.card_insert_of_notMem (fun hm => hnot (Finset.mem_filter.mp hm).1)]
    push_cast; ring
  · simp [h]

private lemma dirichletWeight_succ_eq (S : Set ℕ) (σ : ℝ) (n : ℕ) :
    dirichletWeight S σ (n + 1) =
      dirichletWeight S σ n + if n + 1 ∈ S then ((n + 1 : ℕ) : ℝ) ^ (-σ) else 0 := by
  unfold dirichletWeight
  rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1)]

private lemma dirichletNorm_succ_eq (σ : ℝ) (n : ℕ) :
    dirichletNorm σ (n + 1) = dirichletNorm σ n + ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
  unfold dirichletNorm
  rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1)]

private lemma rpow_neg_antitone {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-σ) :=
  Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hn) (by push_cast; linarith) (by linarith)

/-- Exact finite-`N` Abel summation identity for `dirichletWeight`. -/
private lemma abel_dirichletWeight_eq (S : Set ℕ) (σ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    dirichletWeight S σ N =
      (natCount S N : ℝ) * (N : ℝ) ^ (-σ) +
        ∑ n ∈ Finset.Ico 1 N,
          (natCount S n : ℝ) * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty, add_zero, Nat.cast_one, Real.one_rpow, mul_one]
    unfold dirichletWeight natCount
    have h1 : Finset.Ico 1 2 = {1} := by decide
    rw [h1, Finset.sum_singleton, Finset.filter_singleton]
    by_cases h : (1 : ℕ) ∈ S <;> simp [h]
  | succ k hk ih =>
    rw [dirichletWeight_succ_eq, ih, natCount_succ_eq,
      Finset.sum_Ico_succ_top hk]
    split_ifs <;> ring

/-- Exact finite-`N` Abel summation identity for the linear reference sequence `A(n) = n`. -/
private lemma abel_linear_eq (σ : ℝ) {N₀ N : ℕ} (_hN₀ : 1 ≤ N₀) (hN : N₀ ≤ N) :
    (N : ℝ) * (N : ℝ) ^ (-σ) +
        ∑ n ∈ Finset.Ico N₀ N,
          (n : ℝ) * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) =
      (N₀ : ℝ) * (N₀ : ℝ) ^ (-σ) +
        ∑ n ∈ Finset.Ico (N₀ + 1) (N + 1), (n : ℝ) ^ (-σ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk,
      Finset.sum_Ico_succ_top (by omega : N₀ + 1 ≤ k + 1)]
    push_cast at ih ⊢
    linarith

/-- **Exact finite-`N` Abel summation lower-bound transfer (`σ ≥ 0`):**
    if `natCount S n ≥ δ * n` for all `n ∈ [N₀, N]`, then
    `dirichletDensityAt S σ N ≥ δ * (1 - dirichletNorm σ (N₀ - 1) / dirichletNorm σ N)`. -/
theorem dirichletDensityAt_ge_of_natDensity_ge {S : Set ℕ} {σ δ : ℝ} {N₀ N : ℕ}
    (hσ : 0 ≤ σ) (hδ : 0 ≤ δ) (hN₀ : 1 ≤ N₀) (hN : N₀ ≤ N)
    (hlb : ∀ n, N₀ ≤ n → n ≤ N → δ * (n : ℝ) ≤ (natCount S n : ℝ)) :
    δ * (1 - dirichletNorm σ (N₀ - 1) / dirichletNorm σ N) ≤ dirichletDensityAt S σ N := by
  have hN1 : 1 ≤ N := le_trans hN₀ hN
  have hnorm_pos : 0 < dirichletNorm σ N := dirichletNorm_pos σ hN1
  have habel := abel_dirichletWeight_eq S σ hN1
  have hdrop : ∑ n ∈ Finset.Ico N₀ N,
        (natCount S n : ℝ) * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) ≤
      ∑ n ∈ Finset.Ico 1 N,
        (natCount S n : ℝ) * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hN₀) fun n hn _ => by
      have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (rpow_neg_antitone hσ hn1))
  have hsum_lb : δ * ∑ n ∈ Finset.Ico N₀ N,
        (n : ℝ) * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) ≤
      ∑ n ∈ Finset.Ico N₀ N,
        (natCount S n : ℝ) * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.mp hn
    have hnn : 0 ≤ (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) :=
      sub_nonneg.mpr (rpow_neg_antitone hσ (le_trans hN₀ hn_lo))
    calc δ * ((n : ℝ) * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)))
        = (δ * (n : ℝ)) * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by ring
      _ ≤ (natCount S n : ℝ) * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) :=
          mul_le_mul_of_nonneg_right (hlb n hn_lo hn_hi.le) hnn
  have htop_lb : δ * ((N : ℝ) * (N : ℝ) ^ (-σ)) ≤ (natCount S N : ℝ) * (N : ℝ) ^ (-σ) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hlb N hN le_rfl) (by positivity)
  have hlin := abel_linear_eq σ hN₀ hN
  have hnorm_diff : ∑ n ∈ Finset.Ico N₀ (N + 1), (n : ℝ) ^ (-σ) =
      dirichletNorm σ N - dirichletNorm σ (N₀ - 1) := by
    unfold dirichletNorm
    have hsp := Finset.sum_Ico_consecutive (fun n : ℕ => (n : ℝ) ^ (-σ))
      hN₀ (by omega : N₀ ≤ N + 1)
    rw [show N₀ - 1 + 1 = N₀ by omega]
    linarith
  have hN0_le : ∑ n ∈ Finset.Ico N₀ (N + 1), (n : ℝ) ^ (-σ) ≤
      (N₀ : ℝ) * (N₀ : ℝ) ^ (-σ) + ∑ n ∈ Finset.Ico (N₀ + 1) (N + 1), (n : ℝ) ^ (-σ) := by
    have hsp := Finset.sum_Ico_consecutive (fun n : ℕ => (n : ℝ) ^ (-σ))
      (Nat.le_succ N₀) (Nat.succ_le_succ hN)
    rw [Finset.sum_Ico_succ_top le_rfl] at hsp
    simp only [Finset.Ico_self, Finset.sum_empty, zero_add] at hsp
    have h1 : (N₀ : ℝ) ^ (-σ) ≤ (N₀ : ℝ) * (N₀ : ℝ) ^ (-σ) := by
      have : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
      nlinarith [Real.rpow_nonneg (Nat.cast_nonneg N₀) (-σ)]
    linarith
  have hwt_lb : δ * (dirichletNorm σ N - dirichletNorm σ (N₀ - 1)) ≤ dirichletWeight S σ N := by
    calc δ * (dirichletNorm σ N - dirichletNorm σ (N₀ - 1))
        = δ * ∑ n ∈ Finset.Ico N₀ (N + 1), (n : ℝ) ^ (-σ) := by rw [hnorm_diff]
      _ ≤ δ * ((N₀ : ℝ) * (N₀ : ℝ) ^ (-σ) + ∑ n ∈ Finset.Ico (N₀ + 1) (N + 1), (n : ℝ) ^ (-σ)) :=
          mul_le_mul_of_nonneg_left hN0_le hδ
      _ = δ * ((N : ℝ) * (N : ℝ) ^ (-σ)) +
            δ * ∑ n ∈ Finset.Ico N₀ N,
              (n : ℝ) * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
          rw [← hlin, mul_add]
      _ ≤ (natCount S N : ℝ) * (N : ℝ) ^ (-σ) +
            ∑ n ∈ Finset.Ico N₀ N,
              (natCount S n : ℝ) * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) :=
          add_le_add htop_lb hsum_lb
      _ ≤ (natCount S N : ℝ) * (N : ℝ) ^ (-σ) +
            ∑ n ∈ Finset.Ico 1 N,
              (natCount S n : ℝ) * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) :=
          add_le_add le_rfl hdrop
      _ = dirichletWeight S σ N := habel.symm
  unfold dirichletDensityAt
  have heq : δ * (1 - dirichletNorm σ (N₀ - 1) / dirichletNorm σ N) =
      δ * (dirichletNorm σ N - dirichletNorm σ (N₀ - 1)) / dirichletNorm σ N := by
    field_simp [hnorm_pos.ne']
  rw [heq]
  exact div_le_div_of_nonneg_right hwt_lb hnorm_pos.le

private lemma dirichletNorm_one_two_pow_ge (K : ℕ) :
    (K : ℝ) / 2 ≤ dirichletNorm 1 (2 ^ K) := by
  induction K with
  | zero => simp [dirichletNorm]
  | succ K ih =>
    have hpow : 1 ≤ 2 ^ K := Nat.one_le_pow _ _ (by decide)
    let lo : ℕ := 2 ^ K + 1
    let hi : ℕ := 2 ^ (K + 1) + 1
    have hsp : dirichletNorm 1 (2 ^ (K + 1)) =
        dirichletNorm 1 (2 ^ K) + ∑ n ∈ Finset.Ico lo hi, (n : ℝ) ^ (-1 : ℝ) := by
      unfold dirichletNorm
      exact (Finset.sum_Ico_consecutive (fun n : ℕ => (n : ℝ) ^ (-1 : ℝ))
        (by dsimp [lo]; omega : 1 ≤ lo)
        (by dsimp [lo, hi]; rw [pow_succ]; omega : lo ≤ hi)).symm
    have hshell : (1 : ℝ) / 2 ≤ ∑ n ∈ Finset.Ico lo hi, (n : ℝ) ^ (-1 : ℝ) := by
      have hterm : ∀ n ∈ Finset.Ico lo hi,
          ((2 ^ (K + 1) : ℕ) : ℝ) ^ (-1 : ℝ) ≤ (n : ℝ) ^ (-1 : ℝ) := fun n hn => by
        have ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
        exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < n by dsimp [lo] at h1; omega))
          (by exact_mod_cast (show n ≤ 2 ^ (K + 1) by dsimp [hi] at h2; omega)) (by norm_num)
      calc (1 : ℝ) / 2
          = ((2 ^ K : ℕ) : ℝ) * ((2 ^ (K + 1) : ℕ) : ℝ) ^ (-1 : ℝ) := by
            rw [Real.rpow_neg_one]; push_cast; rw [pow_succ]; field_simp
        _ = ∑ _n ∈ Finset.Ico lo hi, ((2 ^ (K + 1) : ℕ) : ℝ) ^ (-1 : ℝ) := by
            rw [Finset.sum_const, Nat.card_Ico,
              show hi - lo = 2 ^ K by dsimp [lo, hi]; rw [pow_succ]; omega, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Finset.Ico lo hi, (n : ℝ) ^ (-1 : ℝ) := Finset.sum_le_sum hterm
    rw [hsp]; push_cast; linarith

/-- Divergence of `dirichletNorm σ N` as `N → ∞` for every `σ ∈ [0, 1]` (including `σ = 1`). -/
theorem dirichletNorm_tendsto_atTop_of_le_one {σ : ℝ} (_hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    Filter.Tendsto (dirichletNorm σ) Filter.atTop Filter.atTop := by
  have hge_one : ∀ N : ℕ, dirichletNorm 1 N ≤ dirichletNorm σ N := fun N =>
    Finset.sum_le_sum fun n hn =>
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Finset.mem_Ico.mp hn).1) (by linarith)
  rw [Filter.tendsto_atTop_atTop]
  intro B
  let K := Nat.ceil (2 * max B 0)
  refine ⟨2 ^ K, fun N hN => ?_⟩
  have hK : B ≤ (K : ℝ) / 2 := by
    have : 2 * max B 0 ≤ (K : ℝ) := Nat.le_ceil _
    linarith [le_max_left B 0]
  exact hK.trans ((dirichletNorm_one_two_pow_ge K).trans
    ((dirichletNorm_mono 1 hN).trans (hge_one N)))

/-! ## 2. Dirichlet / Logarithmic-Density Fixed-Ceiling Bridge (`σ ∈ [0, 1]`) -/

/-- **Uniting `PT #305` and `PT #307` across all `σ ∈ [0, 1]` (including Tao's `σ = 1`):**
    under `OddCEntryAtomCoprime3` (`3 ∤ b`), `dirichletDensityAt {y | LandsBelowC c M y} σ N → 1`
    implies every positive integer drops below `M`. -/
theorem odd_c_dirichlet_fixed_ceiling_of_entry_atom_coprime3
    {c K_pos C_scale M : ℕ} {σ : ℝ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hatom : OddCEntryAtomCoprime3 c K_pos C_scale)
    (hdens : Filter.Tendsto (fun N : ℕ => dirichletDensityAt {y : ℕ | LandsBelowC c M y} σ N)
      Filter.atTop (𝓝 1)) :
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
    rwa [hmul] at h
  let x₁ := syrOddStepC c xodd
  have hx₁_odd : x₁ % 2 = 1 := syrOddStepC_odd hxodd_pos
  have hx₁_pos : 1 ≤ x₁ := syrOddStepC_pos hxodd_pos
  have hreach_x₁ : Nat.iterate (collatzShortcutC c) (v2 (3 * xodd + c) + v2 x) x = x₁ := by
    rw [Function.iterate_add_apply, hreach_xodd]
    exact syrOddStepC_eq_shortcut_iter hc_odd hxodd_odd hxodd_pos
  have hnot_x₁ : ¬ LandsBelowC c M x₁ := by
    rintro ⟨t, ht⟩
    exact hnot ⟨t + (v2 (3 * xodd + c) + v2 x), by rw [Function.iterate_add_apply, hreach_x₁]; exact ht⟩
  obtain ⟨b, hb_bot, hb3, ⟨⟨j₀, hj₀⟩, _⟩⟩ :=
    exists_future_bottom_coprime3_of_odd hc3 hxodd_odd hxodd_pos
  have hMb : M ≤ b := by
    obtain ⟨t, ht⟩ := syr_iterate_in_shortcut_orbit hc_odd hx₁_odd hx₁_pos j₀
    by_contra hlt
    exact hnot_x₁ ⟨t, by rw [ht, hj₀]; omega⟩
  let S : Set ℕ := {y : ℕ | ¬ LandsBelowC c M y}
  let N₀ := max (C_scale * b) 1
  let δ : ℝ := 1 / ((K_pos * b : ℕ) : ℝ)
  have hkb_pos : (0 : ℝ) < ((K_pos * b : ℕ) : ℝ) := by
    have : 0 < K_pos := hatom.k_pos; have : 0 < b := hb_bot.2.1; positivity
  have hδ_pos : 0 < δ := by positivity
  have hnat_lb : ∀ n, N₀ ≤ n → δ * (n : ℝ) ≤ (natCount S n : ℝ) := by
    intro n hn
    have hlb := hatom.density_lb b hb_bot hb3 n (le_trans (le_max_left _ _) hn)
    have hsub : (Finset.Ico 1 (n + 1)).filter (fun y => y % 2 = 1 ∧ SyrReachesAsMinC c b y) ⊆
        (Finset.Ico 1 (n + 1)).filter (· ∈ S) := by
      intro y hy
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, (stays_above_of_syr_min hc_odd hy.2.1 (Finset.mem_Ico.mp hy.1).1 hy.2.2 hMb).2⟩
    have hcard_le : ((Finset.Ico 1 (n + 1)).filter (fun y => y % 2 = 1 ∧ SyrReachesAsMinC c b y)).card ≤
        natCount S n := by
      unfold natCount
      convert Finset.card_le_card hsub
    have hmul : (n : ℝ) ≤ ((K_pos * b : ℕ) : ℝ) * (natCount S n : ℝ) := by
      exact_mod_cast hlb.trans (Nat.mul_le_mul_left (K_pos * b) hcard_le)
    dsimp only [δ]
    rw [one_div_mul_eq_div, div_le_iff₀ hkb_pos]
    linarith
  have hcompl_zero : Filter.Tendsto (fun N : ℕ => dirichletDensityAt S σ N) Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun N : ℕ => 1 - dirichletDensityAt {y : ℕ | LandsBelowC c M y} σ N)
        Filter.atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdens
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
    exact (dirichletDensityAt_complement {y : ℕ | LandsBelowC c M y} σ hN).symm
  have hdiv_zero : Filter.Tendsto
      (fun N : ℕ => δ * (1 - dirichletNorm σ (N₀ - 1) / dirichletNorm σ N))
      Filter.atTop (𝓝 δ) := by
    have hq : Filter.Tendsto (fun N : ℕ => dirichletNorm σ (N₀ - 1) / dirichletNorm σ N)
        Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (dirichletNorm_tendsto_atTop_of_le_one hσ0 hσ1)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hq).const_mul δ
  have hev_le : ∀ᶠ N : ℕ in Filter.atTop,
      δ * (1 - dirichletNorm σ (N₀ - 1) / dirichletNorm σ N) ≤ dirichletDensityAt S σ N := by
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
    exact dirichletDensityAt_ge_of_natDensity_ge hσ0 hδ_pos.le (le_max_right _ _) hN
      (fun n hn _ => hnat_lb n hn)
  have hle : δ ≤ 0 := le_of_tendsto_of_tendsto hdiv_zero hcompl_zero hev_le
  linarith

/-! ## 3. Multi-Orbit `α`-Moment Cost-of-Escape & Unconditional `α = 2/5` Corollary -/

/-- **Multi-orbit `α`-moment cost-of-escape (`α ∈ (0, 1]`):**
    for `r` pairwise-orbit-disjoint non-repeating odd orbits bounded by `B` (`max (xs i) c ≤ B`),
    every `k, T`, and every `N ≥ C_scale * (B * 2^k)`,
    `r * k * N^α ≤ K_pos * ∑_{1 ≤ y ≤ N} (finiteOrbitMinC c T y)^α`. -/
theorem odd_c_multi_orbit_pow_cost_of_escape
    {c K_pos C_scale r B k N T : ℕ} {α : ℝ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hatom : OddCEntryAtomPow c α K_pos C_scale)
    (xs : Fin r → ℕ)
    (hodd : ∀ i, xs i % 2 = 1) (hpos : ∀ i, 1 ≤ xs i)
    (hbd : ∀ i, max (xs i) c ≤ B)
    (hinj : ∀ i s t, Nat.iterate (syrOddStepC c) s (xs i) = Nat.iterate (syrOddStepC c) t (xs i) → s = t)
    (hdisj : ∀ i j, i ≠ j → ∀ s t, Nat.iterate (syrOddStepC c) s (xs i) ≠ Nat.iterate (syrOddStepC c) t (xs j))
    (hN : C_scale * (B * 2 ^ k) ≤ N) :
    (r * k : ℝ) * (N : ℝ) ^ α ≤
      (K_pos : ℝ) * ∑ y ∈ Finset.Ico 1 (N + 1), ((finiteOrbitMinC c T y : ℕ) : ℝ) ^ α := by
  have _ := hα1
  have hpick : ∀ p : Fin r × Fin k,
      ∃ b : ℕ, B * 2 ^ p.2.1 < b ∧ b ≤ B * 2 ^ (p.2.1 + 1) ∧ IsSyrBottomC c b ∧
        b % 3 ≠ 0 ∧ c ≤ b ∧ ∃ t : ℕ, Nat.iterate (syrOddStepC c) t (xs p.1) = b := by
    rintro ⟨i, j⟩
    let M := B * 2 ^ j.1
    have hM_ge : max (xs i) c ≤ M := (hbd i).trans (Nat.le_mul_of_pos_right B (Nat.two_pow_pos j.1))
    obtain ⟨b, hb_gt, hb_le, hb_bot, t, ht⟩ :=
      exists_bottom_in_octave_of_nonrepeating hc_odd (hodd i) (hpos i) (hinj i) hM_ge
    have ht_pos : 1 ≤ t := by
      by_contra h0
      have hz : t = 0 := by omega
      rw [hz, Function.iterate_zero, id] at ht
      have : xs i ≤ M := le_trans (le_max_left _ _) hM_ge
      omega
    have hb3 : b % 3 ≠ 0 := by
      obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      rw [Function.iterate_succ_apply'] at ht
      rw [← ht]
      exact syrOddStepC_not_dvd_three hc3 (syrOddStepC_iterate_pos (hpos i) t')
    have hcb : c ≤ b := le_trans (le_trans (le_max_right _ _) hM_ge) hb_gt.le
    have hb_up : b ≤ B * 2 ^ (j.1 + 1) := by
      have : 2 * M = B * 2 ^ (j.1 + 1) := by dsimp [M]; rw [pow_succ]; ring
      omega
    exact ⟨b, hb_gt, hb_up, hb_bot, hb3, hcb, t, ht⟩
  let bOf : Fin r × Fin k → ℕ := fun p => Classical.choose (hpick p)
  have hbSpec : ∀ p, B * 2 ^ p.2.1 < bOf p ∧ bOf p ≤ B * 2 ^ (p.2.1 + 1) ∧
      IsSyrBottomC c (bOf p) ∧ bOf p % 3 ≠ 0 ∧ c ≤ bOf p ∧
      ∃ t : ℕ, Nat.iterate (syrOddStepC c) t (xs p.1) = bOf p :=
    fun p => Classical.choose_spec (hpick p)
  have hb_inj : Function.Injective bOf := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    have hs₁ := hbSpec ⟨i₁, j₁⟩
    have hs₂ := hbSpec ⟨i₂, j₂⟩
    by_cases hi : i₁ = i₂
    · subst hi
      have hj : j₁.1 = j₂.1 := by
        dsimp only at hs₁ hs₂
        rcases lt_trichotomy j₁.1 j₂.1 with hlt | he | hgt
        · have h1 : B * 2 ^ (j₁.1 + 1) ≤ B * 2 ^ j₂.1 :=
            Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by decide) hlt)
          have h2 : bOf (i₁, j₁) < bOf (i₁, j₂) := by omega
          exact (ne_of_lt h2 heq).elim
        · exact he
        · have h1 : B * 2 ^ (j₂.1 + 1) ≤ B * 2 ^ j₁.1 :=
            Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by decide) hgt)
          have h2 : bOf (i₁, j₂) < bOf (i₁, j₁) := by omega
          exact (ne_of_gt h2 heq).elim
      exact Prod.ext rfl (Fin.ext hj)
    · obtain ⟨t₁, ht₁⟩ := hs₁.2.2.2.2.2
      obtain ⟨t₂, ht₂⟩ := hs₂.2.2.2.2.2
      exact (hdisj i₁ i₂ hi t₁ t₂ (ht₁.trans (heq.trans ht₂.symm))).elim
  let basin : ℕ → Finset ℕ := fun b =>
    (Finset.Ico 1 (N + 1)).filter (fun y => y % 2 = 1 ∧ SyrReachesAsMinC c b y)
  let S : Finset ℕ := Finset.univ.image bOf
  have hS_card : S.card = r * k := by
    rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hbasin_disj : (S : Set ℕ).PairwiseDisjoint basin := by
    intro b₁ _ b₂ _ hne
    refine Finset.disjoint_left.mpr fun y h1 h2 => ?_
    exact hne (syrReachesAsMinC_unique (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2)
  have hsub : S.biUnion basin ⊆ Finset.Ico 1 (N + 1) := by
    intro y hy
    obtain ⟨b, _, hby⟩ := Finset.mem_biUnion.mp hy
    exact (Finset.mem_filter.mp hby).1
  have hper_b : ∀ b ∈ S, (N : ℝ) ^ α ≤
      (K_pos : ℝ) * ∑ y ∈ basin b, ((finiteOrbitMinC c T y : ℕ) : ℝ) ^ α := by
    intro b hb
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hb
    have hs := hbSpec p
    have hb_le : bOf p ≤ B * 2 ^ k :=
      hs.2.1.trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by decide) p.2.2))
    have hlb := hatom.density_lb (bOf p) hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 N
      ((Nat.mul_le_mul_left C_scale hb_le).trans hN)
    have hsum_ge : (bOf p : ℝ) ^ α * ((basin (bOf p)).card : ℝ) ≤
        ∑ y ∈ basin (bOf p), ((finiteOrbitMinC c T y : ℕ) : ℝ) ^ α := by
      calc (bOf p : ℝ) ^ α * ((basin (bOf p)).card : ℝ)
          = ∑ _y ∈ basin (bOf p), (bOf p : ℝ) ^ α := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ y ∈ basin (bOf p), ((finiteOrbitMinC c T y : ℕ) : ℝ) ^ α :=
            Finset.sum_le_sum fun y hy => by
              have hmem := Finset.mem_filter.mp hy
              have hmin_le := b_le_finiteOrbitMinC_of_syr_min (T := T) hc_odd hmem.2.1
                (Finset.mem_Ico.mp hmem.1).1 hmem.2.2
              exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hmin_le) hα0.le
    calc (N : ℝ) ^ α
        ≤ (K_pos : ℝ) * (bOf p : ℝ) ^ α * ((basin (bOf p)).card : ℝ) := hlb
      _ = (K_pos : ℝ) * ((bOf p : ℝ) ^ α * ((basin (bOf p)).card : ℝ)) := by ring
      _ ≤ (K_pos : ℝ) * ∑ y ∈ basin (bOf p), ((finiteOrbitMinC c T y : ℕ) : ℝ) ^ α :=
          mul_le_mul_of_nonneg_left hsum_ge (Nat.cast_nonneg _)
  calc (r * k : ℝ) * (N : ℝ) ^ α
      = ∑ _b ∈ S, (N : ℝ) ^ α := by
        rw [Finset.sum_const, nsmul_eq_mul, hS_card]; push_cast; rfl
    _ ≤ ∑ b ∈ S, (K_pos : ℝ) * ∑ y ∈ basin b, ((finiteOrbitMinC c T y : ℕ) : ℝ) ^ α :=
        Finset.sum_le_sum hper_b
    _ = (K_pos : ℝ) * ∑ b ∈ S, ∑ y ∈ basin b, ((finiteOrbitMinC c T y : ℕ) : ℝ) ^ α :=
        (Finset.mul_sum ..).symm
    _ = (K_pos : ℝ) * ∑ y ∈ S.biUnion basin, ((finiteOrbitMinC c T y : ℕ) : ℝ) ^ α := by
        rw [Finset.sum_biUnion hbasin_disj]
    _ ≤ (K_pos : ℝ) * ∑ y ∈ Finset.Ico 1 (N + 1), ((finiteOrbitMinC c T y : ℕ) : ℝ) ^ α :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
          (Nat.cast_nonneg _)

/-- **Zero-hypothesis unconditional `α = 2/5` multi-orbit escape bound (`K_pos = 600`, `C_scale = 1`):**
    requires NO `OddCEntryAtom` assumption for any odd `c ≥ 1` with `3 ∤ c`. -/
theorem odd_c_unconditional_multi_orbit_two_fifths_escape
    {c r B k N T : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (xs : Fin r → ℕ)
    (hodd : ∀ i, xs i % 2 = 1) (hpos : ∀ i, 1 ≤ xs i)
    (hbd : ∀ i, max (xs i) c ≤ B)
    (hinj : ∀ i s t, Nat.iterate (syrOddStepC c) s (xs i) = Nat.iterate (syrOddStepC c) t (xs i) → s = t)
    (hdisj : ∀ i j, i ≠ j → ∀ s t, Nat.iterate (syrOddStepC c) s (xs i) ≠ Nat.iterate (syrOddStepC c) t (xs j))
    (hN : B * 2 ^ k ≤ N) :
    (r * k : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 5) ≤
      600 * ∑ y ∈ Finset.Ico 1 (N + 1), ((finiteOrbitMinC c T y : ℕ) : ℝ) ^ ((2 : ℝ) / 5) := by
  exact odd_c_multi_orbit_pow_cost_of_escape (α := (2 : ℝ) / 5) (K_pos := 600) (C_scale := 1)
    hc_odd hc3 (by norm_num) (by norm_num)
    (odd_c_entry_atom_pow_two_fifths_unconditional hc_odd hc3)
    xs hodd hpos hbd hinj hdisj (by simpa using hN)

/-! ## 4. Certified Separation Foils (`3x + 5`, `3x + 3`, `5x + 1`) -/

private lemma syrOddStepC_eq_of_pow2 {c x a u : ℕ} (hx : 1 ≤ x) (hu_odd : u % 2 = 1)
    (_hu_pos : 1 ≤ u) (h : 3 * x + c = 2 ^ a * u) : syrOddStepC c x = u := by
  have hv_zero : v2 u = 0 := by
    by_contra hne
    have h2u : 2 ∣ u := dvd_trans (dvd_pow_self 2 hne) (two_pow_v2_dvd (by omega))
    omega
  have hv_eq : ∀ k, v2 (2 ^ k * u) = k := fun k => by
    induction k with
    | zero => simpa using hv_zero
    | succ k ih =>
      rw [pow_succ', mul_assoc, v2_two_mul (Nat.mul_pos (Nat.two_pow_pos k) (by omega)), ih]; omega
  unfold syrOddStepC
  simp only [show x ≠ 0 by omega, ↓reduceIte, h, hv_eq a,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos a)]

/-- `3x + 5` exact `5 * m` scaling + non-vacuous `SyrReachesAsMinC 5 5` witnesses (`5`, `25`). -/
theorem three_x_plus_5_scaling_and_nonvacuity :
    (∀ m : ℕ, syrOddStepC 5 (5 * m) = 5 * syrOddStepC 1 m) ∧
    IsSyrBottomC 5 5 ∧ SyrReachesAsMinC 5 5 5 ∧ SyrReachesAsMinC 5 5 25 := by
  have hsc : ∀ m : ℕ, syrOddStepC 5 (5 * m) = 5 * syrOddStepC 1 m := fun m =>
    syrOddStepC_mul_scaling (c := 5) (x := m) (by decide)
  have h5_fix : syrOddStepC 5 5 = 5 :=
    syrOddStepC_eq_of_pow2 (a := 2) (by decide) (by decide) (by decide) (by norm_num)
  have h25_to_5 : syrOddStepC 5 25 = 5 :=
    syrOddStepC_eq_of_pow2 (a := 4) (by decide) (by decide) (by decide) (by norm_num)
  have hiter5 : ∀ j : ℕ, Nat.iterate (syrOddStepC 5) j 5 = 5 := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, h5_fix]
  have hbot5 : IsSyrBottomC 5 5 := ⟨by decide, by decide, fun j => by rw [hiter5 j]⟩
  have hmin25 : SyrReachesAsMinC 5 5 25 := by
    refine ⟨⟨1, by simpa using h25_to_5⟩, fun j => ?_⟩
    cases j with
    | zero => decide
    | succ j =>
      rw [Function.iterate_succ_apply, h25_to_5, hiter5 j]
  exact ⟨hsc, hbot5, ⟨⟨0, rfl⟩, fun j => by rw [hiter5 j]⟩, hmin25⟩

/-- `3x + 3` exact `3 * m` scaling showing `3 ∤ c` is necessary for `odd_c_div3_bottom_basin_card_eq_one`. -/
theorem three_x_plus_3_div3_scaling_shows_coprime3_necessary :
    (∀ m : ℕ, syrOddStepC 3 (3 * m) = 3 * syrOddStepC 1 m) ∧
    IsSyrBottomC 3 3 ∧
    2 ≤ ((Finset.Ico 1 16).filter (fun y => y % 2 = 1 ∧ SyrReachesAsMinC 3 3 y)).card := by
  have hsc : ∀ m : ℕ, syrOddStepC 3 (3 * m) = 3 * syrOddStepC 1 m := fun m =>
    syrOddStepC_mul_scaling (c := 3) (x := m) (by decide)
  have h3_fix : syrOddStepC 3 3 = 3 :=
    syrOddStepC_eq_of_pow2 (a := 2) (by decide) (by decide) (by decide) (by norm_num)
  have h15_to_3 : syrOddStepC 3 15 = 3 :=
    syrOddStepC_eq_of_pow2 (a := 4) (by decide) (by decide) (by decide) (by norm_num)
  have hiter3 : ∀ j : ℕ, Nat.iterate (syrOddStepC 3) j 3 = 3 := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, h3_fix]
  have hbot3 : IsSyrBottomC 3 3 := ⟨by decide, by decide, fun j => by rw [hiter3 j]⟩
  have hmin15 : SyrReachesAsMinC 3 3 15 := by
    refine ⟨⟨1, by simpa using h15_to_3⟩, fun j => ?_⟩
    cases j with
    | zero => decide
    | succ j => rw [Function.iterate_succ_apply, h15_to_3, hiter3 j]
  have hsub : ({3, 15} : Finset ℕ) ⊆
      (Finset.Ico 1 16).filter (fun y => y % 2 = 1 ∧ SyrReachesAsMinC 3 3 y) := fun y hy => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by decide, by decide⟩, by decide,
        ⟨⟨0, rfl⟩, fun j => by rw [hiter3 j]⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by decide, by decide⟩, by decide, hmin15⟩
  exact ⟨hsc, hbot3, le_trans (by decide : 2 ≤ ({3, 15} : Finset ℕ).card) (Finset.card_le_card hsub)⟩

/-! ## 5. Principal Declaration `#308` (`collatz_conjecture_closed = false`) -/

/-- **Principal Declaration `#308` (`odd_c_entry_atom_pow_and_dirichlet_ceiling_core`):**
    Zero-`PT #298` unconditional closure bundling:
    1. `3 ∣ b` entry-atom sharpness refutation + 1-step `3 ∤ b` fix;
    2. Unconditional `α = 2/5`, `K_pos = 600`, `C_scale = 1` strictly-above-bottom backward-tree
       entry-atom instantiation across all odd `c ≥ 1` with `3 ∤ c`;
    3. Exact finite-`N` Abel summation lower-bound transfer (`σ ≥ 0`), divergence (`σ ∈ [0, 1]`),
       and Dirichlet/logarithmic-density fixed-ceiling bridge (`σ ∈ [0, 1]`);
    4. Multi-orbit `α`-moment cost-of-escape (`α ∈ (0, 1]`) and zero-hypothesis `α = 2/5` escape;
    5. Certified `3x + 5`, `3x + 3`, and `5x + 1` separation foils (`collatz_conjecture_closed = false`). -/
theorem odd_c_entry_atom_pow_and_dirichlet_ceiling_core :
    (∀ {c K_pos C_scale b : ℕ}, c % 3 ≠ 0 → IsSyrBottomC c b → 3 ∣ b →
      ¬ OddCEntryAtom c K_pos C_scale) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 → OddCEntryAtomPow c ((2 : ℝ) / 5) 600 1) ∧
    (∀ {S : Set ℕ} {σ δ : ℝ} {N₀ N : ℕ}, 0 ≤ σ → 0 ≤ δ → 1 ≤ N₀ → N₀ ≤ N →
      (∀ n, N₀ ≤ n → n ≤ N → δ * (n : ℝ) ≤ (natCount S n : ℝ)) →
      δ * (1 - dirichletNorm σ (N₀ - 1) / dirichletNorm σ N) ≤ dirichletDensityAt S σ N) ∧
    (∀ {σ : ℝ}, 0 ≤ σ → σ ≤ 1 → Filter.Tendsto (dirichletNorm σ) Filter.atTop Filter.atTop) ∧
    (∀ {c K_pos C_scale M : ℕ} {σ : ℝ}, c % 2 = 1 → c % 3 ≠ 0 → 0 ≤ σ → σ ≤ 1 →
      OddCEntryAtomCoprime3 c K_pos C_scale →
      Filter.Tendsto (fun N : ℕ => dirichletDensityAt {y : ℕ | LandsBelowC c M y} σ N)
        Filter.atTop (𝓝 1) →
      ∀ x : ℕ, 1 ≤ x → LandsBelowC c M x) ∧
    (∀ {c r B k N T : ℕ}, c % 2 = 1 → c % 3 ≠ 0 → ∀ xs : Fin r → ℕ,
      (∀ i, xs i % 2 = 1) → (∀ i, 1 ≤ xs i) → (∀ i, max (xs i) c ≤ B) →
      (∀ i s t, Nat.iterate (syrOddStepC c) s (xs i) = Nat.iterate (syrOddStepC c) t (xs i) → s = t) →
      (∀ i j, i ≠ j → ∀ s t, Nat.iterate (syrOddStepC c) s (xs i) ≠ Nat.iterate (syrOddStepC c) t (xs j)) →
      B * 2 ^ k ≤ N →
      (r * k : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 5) ≤
        600 * ∑ y ∈ Finset.Ico 1 (N + 1), ((finiteOrbitMinC c T y : ℕ) : ℝ) ^ ((2 : ℝ) / 5)) ∧
    ((∀ m : ℕ, syrOddStepC 5 (5 * m) = 5 * syrOddStepC 1 m) ∧
      IsSyrBottomC 5 5 ∧ SyrReachesAsMinC 5 5 5 ∧ SyrReachesAsMinC 5 5 25) ∧
    ((∀ m : ℕ, syrOddStepC 3 (3 * m) = 3 * syrOddStepC 1 m) ∧
      IsSyrBottomC 3 3 ∧
      2 ≤ ((Finset.Ico 1 16).filter (fun y => y % 2 = 1 ∧ SyrReachesAsMinC 3 3 y)).card) ∧
    ((1 < (5 : ℝ) / 4 ∧ 0 < (1 / 2 : ℝ) * Real.log (5 / 4)) ∧
      (PostTaoBridge.OddCQuantCesaroAndMomentMinimaBase.fiveShortcut^[5] 1 = 1 ∧
        PostTaoBridge.OddCQuantCesaroAndMomentMinimaBase.fiveShortcut^[7] 13 = 13)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun hc3 hb hd => not_odd_c_entry_atom_of_div3_bottom hc3 hb hd,
   fun hc hc3 => odd_c_entry_atom_pow_two_fifths_unconditional hc hc3,
   fun hσ hδ hN₀ hN hlb => dirichletDensityAt_ge_of_natDensity_ge hσ hδ hN₀ hN hlb,
   fun hσ0 hσ1 => dirichletNorm_tendsto_atTop_of_le_one hσ0 hσ1,
   fun hc hc3 hσ0 hσ1 ha hd => odd_c_dirichlet_fixed_ceiling_of_entry_atom_coprime3 hc hc3 hσ0 hσ1 ha hd,
   fun hc hc3 xs ho hp hb hi hd hN => odd_c_unconditional_multi_orbit_two_fifths_escape hc hc3 xs ho hp hb hi hd hN,
   three_x_plus_5_scaling_and_nonvacuity,
   three_x_plus_3_div3_scaling_shows_coprime3_necessary,
   ⟨five_x_plus_one_foil_dyadic_witness.1, five_x_plus_one_foil_dyadic_witness.2.1⟩,
   ⟨false, rfl⟩⟩

end PostTaoBridge.OddCEntryAtomPowAndDirichletCeilingCore

/- APAF Bioinformatics | OddCEntryAtomPowAndDirichletCeilingCore.lean | Approved | 2026-12-28 -/
