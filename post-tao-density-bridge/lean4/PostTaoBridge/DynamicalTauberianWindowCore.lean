/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.DyadicShellNaturalDensity
import PostTaoBridge.CondEntropyCarryFlattening
import PostTaoBridge.SyracuseSameKCollisionCore
import PostTaoBridge.SyrOrbitChernoffConcentration
import PostTaoBridge.SuffixMomentAndPointwiseFiber
import PostTaoBridge.WindowedSuffixCheckpoint
import PostTaoBridge.FixedFloorCheckpointHierarchy

/-!
# Campaign 12 Track 12B Part 1A: Multi-Window Dynamical Tauberian Geometry Core

Provides the reusable harmonic-shell comparison, `sparseDyadicUnion` sharpness estimates,
windowed Syracuse disjoint-target geometry (`taub_window_disjoint_y`, `taub_target_shell_in_ico`),
and union bad-event tail (`taub_odd_shell_bad_event_bound`) for `DynamicalTauberianWeightAbsorption`.
-/

namespace PostTaoBridge.DynamicalTauberianWeightAbsorption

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

/-! ## 1. Harmonic Shell Sum Bound & `sparseDyadicUnion` Sharpness Witness -/

private lemma taub_dyadicShell_disjoint (E : Set ℕ) (K : ℕ) :
    (Finset.range K : Set ℕ).PairwiseDisjoint (dyadicShell E) := by
  intro i _ j _ hij
  refine Finset.disjoint_left.mpr ?_
  intro n hi hj
  rw [dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hi hj
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · have hpow : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hlt
    omega
  · have hpow : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hlt
    omega

lemma taub_dyadicShell_sum_le_logDensityAt (E : Set ℕ) (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range (K + 1), dyadicShellDensity E k ≤
      2 * ((K + 1 : ℕ) : ℝ) * logDensityAt E (2 ^ (K + 1) - 1) := by
  have hsub : (Finset.range (K + 1)).biUnion (dyadicShell E) ⊆
      (Finset.Ico 1 (2 ^ (K + 1) - 1 + 1)).filter (· ∈ E) := by
    intro n hn
    rw [Finset.mem_biUnion] at hn
    rcases hn with ⟨k, hk, hnk⟩
    rw [Finset.mem_range] at hk
    rw [dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hnk
    have hk_pow : 2 ^ (k + 1) ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by decide) hk
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
    have hpow_pos : 1 ≤ 2 ^ (K + 1) := Nat.one_le_pow _ _ (by decide)
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨le_trans h1 hnk.1.1, by omega⟩, hnk.2⟩
  have hlogW_ge : ∑ k ∈ Finset.range (K + 1), ∑ n ∈ dyadicShell E k, (1 : ℝ) / (n : ℝ) ≤
      logWeight E (2 ^ (K + 1) - 1) := by
    have hbi : ∑ k ∈ Finset.range (K + 1), ∑ n ∈ dyadicShell E k, (1 : ℝ) / (n : ℝ) =
        ∑ n ∈ (Finset.range (K + 1)).biUnion (dyadicShell E), (1 : ℝ) / (n : ℝ) :=
      (Finset.sum_biUnion (taub_dyadicShell_disjoint E (K + 1))).symm
    have hfilt : logWeight E (2 ^ (K + 1) - 1) =
        ∑ n ∈ (Finset.Ico 1 (2 ^ (K + 1) - 1 + 1)).filter (· ∈ E), (1 : ℝ) / (n : ℝ) := by
      unfold logWeight; rw [← Finset.sum_filter]
    rw [hbi, hfilt]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hden_sum : ∑ k ∈ Finset.range (K + 1), dyadicShellDensity E k ≤
      2 * logWeight E (2 ^ (K + 1) - 1) := by
    have h1 : ∑ k ∈ Finset.range (K + 1), dyadicShellDensity E k ≤
        ∑ k ∈ Finset.range (K + 1), 2 * ∑ n ∈ dyadicShell E k, (1 : ℝ) / (n : ℝ) :=
      Finset.sum_le_sum fun k _ => by
        have hb := (dyadic_shell_logWeight_bounds E k (K + 1)).1.1; linarith
    rw [← Finset.mul_sum] at h1
    linarith [h1, hlogW_ge]
  have hK1 : 1 ≤ K + 1 := Nat.succ_le_succ (Nat.zero_le K)
  have hnorm_pos : 0 < logNorm (2 ^ (K + 1) - 1) := by
    have := (dyadic_shell_logWeight_bounds E 0 (K + 1)).2.1 hK1
    have : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) / 2 := by positivity
    linarith
  have hnorm_hi : logNorm (2 ^ (K + 1) - 1) ≤ ((K + 1 : ℕ) : ℝ) :=
    (dyadic_shell_logWeight_bounds E 0 (K + 1)).2.2 hK1
  have hW_nn : 0 ≤ logWeight E (2 ^ (K + 1) - 1) := by
    unfold logWeight; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hdiv : logWeight E (2 ^ (K + 1) - 1) ≤
      ((K + 1 : ℕ) : ℝ) * logDensityAt E (2 ^ (K + 1) - 1) := by
    unfold logDensityAt
    rw [← div_le_iff₀' (by positivity : (0 : ℝ) < ((K + 1 : ℕ) : ℝ))]
    exact div_le_div_of_nonneg_left hW_nn hnorm_pos hnorm_hi
  linarith [hden_sum, hdiv]

lemma taub_sparseDyadicUnion_shell_eq_one (j : ℕ) :
    dyadicShellDensity sparseDyadicUnion (2 ^ j) = 1 := by
  have hsh : dyadicShell sparseDyadicUnion (2 ^ j) = Finset.Ico (2 ^ (2 ^ j)) (2 ^ (2 ^ j + 1)) := by
    unfold dyadicShell; ext n; simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨fun h => h.1, fun h => ⟨h, j, h.1, h.2⟩⟩
  unfold dyadicShellDensity; rw [hsh]
  have hcard : (Finset.Ico (2 ^ (2 ^ j)) (2 ^ (2 ^ j + 1))).card = 2 ^ (2 ^ j) := by
    simp [Nat.pow_succ, Nat.mul_two]
  rw [hcard]; push_cast; exact div_self (by positivity)

private lemma taub_ico_one_biUnion (K : ℕ) (hK : 1 ≤ K) :
    Finset.Ico 1 (2 ^ K) = (Finset.range K).biUnion (fun k => Finset.Ico (2 ^ k) (2 ^ (k + 1))) := by
  induction K, hK using Nat.le_induction with
  | base =>
    ext n; simp
  | succ k hk ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ← ih]
    ext n; simp only [Finset.mem_Ico, Finset.mem_union]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
    omega

lemma taub_sparseDyadicUnion_logDensity_le (j : ℕ) (hj : 1 ≤ j) :
    logDensityAt sparseDyadicUnion (2 ^ (2 ^ j + 1) - 1) ≤
      4 * ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j := by
  let K := 2 ^ j + 1
  have hK : 1 ≤ K := Nat.le_add_left 1 _
  have hico : Finset.Ico 1 (2 ^ K - 1 + 1) =
      (Finset.range K).biUnion (fun k => Finset.Ico (2 ^ k) (2 ^ (k + 1))) := by
    rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
    exact taub_ico_one_biUnion K hK
  have hdisj_ico : (Finset.range K : Set ℕ).PairwiseDisjoint
      (fun k => Finset.Ico (2 ^ k) (2 ^ (k + 1))) := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun n ha hb => ?_
    rw [Finset.mem_Ico] at ha hb
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hlt; omega
    · have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hlt; omega
  have hlogW : logWeight sparseDyadicUnion (2 ^ K - 1) =
      ∑ k ∈ Finset.range K, ∑ n ∈ dyadicShell sparseDyadicUnion k, (1 : ℝ) / (n : ℝ) := by
    unfold logWeight; rw [hico, Finset.sum_biUnion hdisj_ico]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold dyadicShell; rw [← Finset.sum_filter]
  have hterm : ∀ k ∈ Finset.range K,
      (∑ n ∈ dyadicShell sparseDyadicUnion k, (1 : ℝ) / (n : ℝ)) ≤
        if k ∈ (Finset.range (j + 1)).image (fun i => 2 ^ i) then 1 else 0 := by
    intro k hk; rw [Finset.mem_range] at hk
    by_cases himg : k ∈ (Finset.range (j + 1)).image (fun i => 2 ^ i)
    · simp only [himg, ↓reduceIte]
      have hb := (dyadic_shell_logWeight_bounds sparseDyadicUnion k K).1.2
      have hden1 : dyadicShellDensity sparseDyadicUnion k ≤ 1 := by
        unfold dyadicShellDensity; rw [div_le_one (by positivity)]
        have hc := Finset.card_filter_le (Finset.Ico (2 ^ k) (2 ^ (k + 1))) (· ∈ sparseDyadicUnion)
        have heq : (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card = 2 ^ k := by simp [Nat.pow_succ, Nat.mul_two]
        exact_mod_cast (hc.trans_eq heq)
      exact hb.trans hden1
    · simp only [himg, ↓reduceIte]
      have hempty : dyadicShell sparseDyadicUnion k = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro n hn; rw [dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
        rcases hn.2 with ⟨i, hilo, _⟩
        have hlt_pow : 2 ^ i < 2 ^ j + 1 := by
          have : 2 ^ (2 ^ i) < 2 ^ (k + 1) := lt_of_le_of_lt hilo hn.1.2
          have hex : 2 ^ i < k + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp this
          dsimp only [K] at hk; omega
        have hi_le : i ≤ j := by
          by_contra hgt
          have hp : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_le hgt)
          rw [pow_succ'] at hp; have h2j : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide); omega
        have hpow_ne : k ≠ 2 ^ i := fun he =>
          himg (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le), he.symm⟩)
        rcases Nat.lt_or_gt_of_ne hpow_ne with hlt2 | hlt2
        · have : 2 ^ (k + 1) ≤ 2 ^ (2 ^ i) := Nat.pow_le_pow_right (by decide) hlt2; omega
        · have : 2 ^ (2 ^ i + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hlt2; omega
      rw [hempty, Finset.sum_empty]
  have hW_le : logWeight sparseDyadicUnion (2 ^ K - 1) ≤ ((j + 1 : ℕ) : ℝ) := by
    rw [hlogW]
    calc ∑ k ∈ Finset.range K, ∑ n ∈ dyadicShell sparseDyadicUnion k, (1 : ℝ) / (n : ℝ)
        ≤ ∑ k ∈ Finset.range K, if k ∈ (Finset.range (j + 1)).image (fun i => 2 ^ i) then (1 : ℝ) else 0 :=
          Finset.sum_le_sum hterm
      _ = (((Finset.range K).filter (· ∈ (Finset.range (j + 1)).image (fun i => 2 ^ i))).card : ℝ) := by
          rw [Finset.sum_boole]
      _ ≤ (((Finset.range (j + 1)).image (fun i => 2 ^ i)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)
      _ ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (Finset.card_image_le).trans (by simp)
  have hnorm_lo : (2 : ℝ) ^ j / 2 ≤ logNorm (2 ^ K - 1) := by
    have h1 := (dyadic_shell_logWeight_bounds sparseDyadicUnion 0 K).2.1 hK
    have h2 : (2 : ℝ) ^ j ≤ (K : ℝ) := by
      dsimp only [K]; exact_mod_cast (Nat.le_succ (2 ^ j))
    linarith
  have hnorm_pos : 0 < logNorm (2 ^ K - 1) := lt_of_lt_of_le (by positivity) hnorm_lo
  unfold logDensityAt
  calc logWeight sparseDyadicUnion (2 ^ K - 1) / logNorm (2 ^ K - 1)
      ≤ ((j + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ j / 2) :=
        div_le_div₀ (by positivity) hW_le (by positivity) hnorm_lo
    _ = 2 * ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j := by ring
    _ ≤ 4 * ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith

/-! ## 2. Windowed Odd-Shell Parameters & Disjoint-Range Geometry (`m ≥ 2 ^ 24`) -/

def taubVm (m : ℕ) : ℕ := Nat.log 2 m + 1
def taubW (m : ℕ) : ℕ := 8 * (256 * taubVm m)
def taubMdiv (m : ℕ) : ℕ := Nat.sqrt (m / (1024 * taubVm m))
def taubBmax (m : ℕ) : ℕ := (3 * m / 8) / taubMdiv m + 1
def taubDelta (m : ℕ) : ℕ := taubW m + 5 * (taubBmax m + 3)
def taubL (m : ℕ) : ℕ := (m / 4) / taubDelta m

lemma taub_pow2_log_ge_625_mul (t : ℕ) (ht : 24 ≤ t) :
    625 * 1024 * (t + 1) ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ']; omega

lemma taub_param_bounds (m : ℕ) (hm : 2 ^ 24 ≤ m) :
    625 * 1024 * taubVm m ≤ m ∧
    25 ≤ taubMdiv m ∧
    1024 * taubVm m * taubMdiv m * taubMdiv m ≤ m ∧
    taubBmax m ≤ 3 * m / 200 + 1 ∧
    2 * taubDelta m ≤ m / 4 ∧
    1 ≤ taubL m ∧
    m / 8 ≤ taubL m * taubDelta m ∧
    taubL m ≤ m ∧
    m < 2 ^ taubVm m := by
  have hm_pos : 0 < m := by omega
  have hlog24 : 24 ≤ Nat.log 2 m := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hm_pos.ne').mpr hm
  have hv_le : 625 * 1024 * taubVm m ≤ m := by
    have h1 := taub_pow2_log_ge_625_mul (Nat.log 2 m) hlog24
    have h2 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm_pos.ne'
    exact h1.trans h2
  have hm_div25 : 25 ≤ taubMdiv m := by
    have hq : 25 * 25 ≤ m / (1024 * taubVm m) := by
      rw [Nat.le_div_iff_mul_le (by dsimp [taubVm]; positivity)]; linarith
    dsimp [taubMdiv]; rw [Nat.le_sqrt]; exact hq
  have hsq : 1024 * taubVm m * taubMdiv m * taubMdiv m ≤ m := by
    have h1 : taubMdiv m * taubMdiv m ≤ m / (1024 * taubVm m) := Nat.sqrt_le (m / (1024 * taubVm m))
    have h2 := (Nat.le_div_iff_mul_le (by dsimp [taubVm]; positivity)).mp h1
    linarith
  have hB : taubBmax m ≤ 3 * m / 200 + 1 := by
    have h1 : (3 * m / 8) / taubMdiv m ≤ (3 * m / 8) / 25 := Nat.div_le_div_left hm_div25 (by decide)
    dsimp [taubBmax]; omega
  have hdelta : 2 * taubDelta m ≤ m / 4 := by
    have h2048 : taubW m ≤ 2 * m / 625 := by dsimp [taubW]; omega
    dsimp [taubDelta]; omega
  have hdelta_pos : 0 < taubDelta m := by dsimp [taubDelta, taubW, taubVm]; omega
  have hL1 : 1 ≤ taubL m := Nat.div_pos (by omega) hdelta_pos
  have hLmul : m / 8 ≤ taubL m * taubDelta m := by
    have hdm := Nat.div_add_mod (m / 4) (taubDelta m)
    rw [mul_comm] at hdm
    change taubL m * taubDelta m + (m / 4) % taubDelta m = m / 4 at hdm
    have hmod := Nat.mod_lt (m / 4) hdelta_pos
    omega
  have hLm : taubL m ≤ m := (Nat.div_le_self _ _).trans (by omega)
  exact ⟨hv_le, hm_div25, hsq, hB, hdelta, hL1, hLmul, hLm,
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) m⟩

private lemma taub_three_five_gap (d k : ℕ) (hk : 5 * k ≤ d) :
    3 ^ d * 2 ^ (2 * k) ≤ 2 ^ (2 * d) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h243 : (3 : ℕ) ^ 5 * 2 ^ 2 ≤ 2 ^ 10 := by decide
  have h1 : 3 ^ (5 * k) * 2 ^ (2 * k) ≤ 2 ^ (2 * (5 * k)) := by
    calc 3 ^ (5 * k) * 2 ^ (2 * k)
        = (3 ^ 5 * 2 ^ 2) ^ k := by rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ (2 ^ 10) ^ k := Nat.pow_le_pow_left h243 k
      _ = 2 ^ (2 * (5 * k)) := by rw [← pow_mul]; congr 1; ring
  have h2 : 3 ^ r ≤ 2 ^ (2 * r) := by
    calc 3 ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by decide : 3 ≤ 4) r
      _ = (2 ^ 2) ^ r := by norm_num
      _ = 2 ^ (2 * r) := by rw [← pow_mul]
  calc 3 ^ (5 * k + r) * 2 ^ (2 * k)
      = (3 ^ (5 * k) * 2 ^ (2 * k)) * 3 ^ r := by rw [pow_add]; ring
    _ ≤ 2 ^ (2 * (5 * k)) * 2 ^ (2 * r) := Nat.mul_le_mul h1 h2
    _ = 2 ^ (2 * (5 * k + r)) := by rw [← pow_add]; congr 1; ring

lemma taub_window_disjoint_y {m j₁ j₂ s₁ s₂ u₁ u₂ : ℕ} (hm : 2 ^ 24 ≤ m)
    (_hj₁ : j₁ < taubL m) (hj₂ : j₂ < taubL m) (hjlt : j₁ < j₂)
    (hs₁ : s₁ ∈ Finset.Icc (m / 8 + j₁ * taubDelta m) (m / 8 + j₁ * taubDelta m + taubW m))
    (hs₂ : s₂ ∈ Finset.Icc (m / 8 + j₂ * taubDelta m) (m / 8 + j₂ * taubDelta m + taubW m))
    (hu₁ : u₁ ∈ oddDyadicShell (m + 1)) (hu₂ : u₂ ∈ oddDyadicShell (m + 1))
    (hS₁ : 2 * s₁ - taubBmax m ≤ (syrHalvingTuple s₁ u₁).sum ∧
      (syrHalvingTuple s₁ u₁).sum ≤ 2 * s₁ + taubBmax m)
    (hS₂ : 2 * s₂ - taubBmax m ≤ (syrHalvingTuple s₂ u₂).sum ∧
      (syrHalvingTuple s₂ u₂).sum ≤ 2 * s₂ + taubBmax m)
    (hC₂ : syracuseTupleC (syrHalvingTuple s₂ u₂) < 16 * 2 ^ (syrHalvingTuple s₂ u₂).sum) :
    Nat.log 2 (Nat.iterate syrOddStep s₂ u₂) < Nat.log 2 (Nat.iterate syrOddStep s₁ u₁) := by
  obtain ⟨_, _, _, hB_le, _, _, _, _, _⟩ := taub_param_bounds m hm
  rw [Finset.mem_Icc] at hs₁ hs₂
  rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu₁ hu₂
  have hu₁_pos : 1 ≤ u₁ := le_trans (Nat.one_le_pow _ _ (by decide)) hu₁.1.1
  have hu₂_pos : 1 ≤ u₂ := le_trans (Nat.one_le_pow _ _ (by decide)) hu₂.1.1
  have haff₁ := syracuse_word_affine_identity s₁ u₁ hu₁_pos
  have haff₂ := syracuse_word_affine_identity s₂ u₂ hu₂_pos
  set S₁ := (syrHalvingTuple s₁ u₁).sum
  set S₂ := (syrHalvingTuple s₂ u₂).sum
  set y₁ := Nat.iterate syrOddStep s₁ u₁
  set y₂ := Nat.iterate syrOddStep s₂ u₂
  have hs_gap : 5 * (taubBmax m + 3) ≤ s₂ - s₁ := by
    have h2 : m / 8 + (j₁ + 1) * taubDelta m ≤ s₂ :=
      le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hjlt) _) hs₂.1
    rw [Nat.add_one_mul] at h2
    have hdef : taubDelta m = taubW m + 5 * (taubBmax m + 3) := rfl
    have hs1_ub : s₁ ≤ m / 8 + j₁ * taubDelta m + taubW m := hs₁.2
    have h3 : s₁ + 5 * (taubBmax m + 3) ≤
        m / 8 + j₁ * taubDelta m + (taubW m + 5 * (taubBmax m + 3)) := by omega
    rw [← hdef] at h3
    omega
  have hs₁_le_s₂ : s₁ ≤ s₂ := by omega
  have h_y₁_lb : 3 ^ s₁ * 2 ^ m ≤ 2 ^ (2 * s₁ + taubBmax m) * y₁ := by
    calc 3 ^ s₁ * 2 ^ m ≤ 3 ^ s₁ * u₁ := Nat.mul_le_mul_left _ hu₁.1.1
      _ ≤ 3 ^ s₁ * u₁ + syracuseTupleC (syrHalvingTuple s₁ u₁) := Nat.le_add_right _ _
      _ = 2 ^ S₁ * y₁ := haff₁.symm
      _ ≤ 2 ^ (2 * s₁ + taubBmax m) * y₁ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hS₁.2)
  have h16S₂ : 16 * 2 ^ S₂ ≤ 3 ^ s₂ * 2 ^ m := by
    have hS₂_m4 : S₂ + 4 ≤ m := by
      have hLd : (j₂ + 1) * taubDelta m ≤ taubL m * taubDelta m := Nat.mul_le_mul_right _ hj₂
      have hLm' : taubL m * taubDelta m ≤ m / 4 := Nat.div_mul_le_self _ _
      change taubL m * taubDelta m ≤ m / 4 at hLm'
      have hW_le : taubW m ≤ taubDelta m := by dsimp [taubDelta]; omega
      rw [Nat.add_one_mul] at hLd
      omega
    calc 16 * 2 ^ S₂ = 2 ^ (S₂ + 4) := by rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, add_comm]
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hS₂_m4
      _ ≤ 3 ^ s₂ * 2 ^ m := Nat.le_mul_of_pos_left _ (by positivity)
  have h_y₂_ub : 2 ^ (2 * s₂) * y₂ < 3 * 2 ^ taubBmax m * 3 ^ s₂ * 2 ^ m := by
    have h3u₂ : 3 ^ s₂ * u₂ < 2 * (3 ^ s₂ * 2 ^ m) := by
      have h2m1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
      have := Nat.mul_lt_mul_of_pos_left hu₂.1.2 (by positivity : 0 < 3 ^ s₂)
      rw [h2m1] at this; linarith
    have h2Sy₂ : 2 ^ S₂ * y₂ < 3 * (3 ^ s₂ * 2 ^ m) := by linarith [haff₂, hC₂, h16S₂, h3u₂]
    have h2B_le : 2 ^ (2 * s₂) ≤ 2 ^ taubBmax m * 2 ^ S₂ := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega : 2 * s₂ ≤ taubBmax m + S₂)
    calc 2 ^ (2 * s₂) * y₂ ≤ (2 ^ taubBmax m * 2 ^ S₂) * y₂ := Nat.mul_le_mul_right _ h2B_le
      _ = 2 ^ taubBmax m * (2 ^ S₂ * y₂) := by ring
      _ < 2 ^ taubBmax m * (3 * (3 ^ s₂ * 2 ^ m)) := Nat.mul_lt_mul_of_pos_left h2Sy₂ (by positivity)
      _ = 3 * 2 ^ taubBmax m * 3 ^ s₂ * 2 ^ m := by ring
  have hmul_comb : 3 ^ s₁ * 2 ^ (2 * s₂) * y₂ <
      3 * 2 ^ (2 * taubBmax m) * 3 ^ s₂ * 2 ^ (2 * s₁) * y₁ := by
    calc 3 ^ s₁ * 2 ^ (2 * s₂) * y₂ = 3 ^ s₁ * (2 ^ (2 * s₂) * y₂) := by ring
      _ < 3 ^ s₁ * (3 * 2 ^ taubBmax m * 3 ^ s₂ * 2 ^ m) := Nat.mul_lt_mul_of_pos_left h_y₂_ub (by positivity)
      _ = 3 * 2 ^ taubBmax m * 3 ^ s₂ * (3 ^ s₁ * 2 ^ m) := by ring
      _ ≤ 3 * 2 ^ taubBmax m * 3 ^ s₂ * (2 ^ (2 * s₁ + taubBmax m) * y₁) := Nat.mul_le_mul_left _ h_y₁_lb
      _ = 3 * 2 ^ (2 * taubBmax m) * 3 ^ s₂ * 2 ^ (2 * s₁) * y₁ := by
          rw [show 2 * taubBmax m = taubBmax m + taubBmax m by omega, pow_add, pow_add]; ring
  have hcancel : 2 ^ (2 * (s₂ - s₁)) * y₂ < 3 * 2 ^ (2 * taubBmax m) * 3 ^ (s₂ - s₁) * y₁ := by
    have hs₂_eq : 2 * s₂ = 2 * (s₂ - s₁) + 2 * s₁ := by omega
    have hs₂_eq1 : s₂ = (s₂ - s₁) + s₁ := (Nat.sub_add_cancel hs₁_le_s₂).symm
    have hL_eq : 3 ^ s₁ * 2 ^ (2 * s₂) * y₂ =
        (3 ^ s₁ * 2 ^ (2 * s₁)) * (2 ^ (2 * (s₂ - s₁)) * y₂) := by
      rw [hs₂_eq, pow_add]; ring
    have hR_eq : 3 * 2 ^ (2 * taubBmax m) * 3 ^ s₂ * 2 ^ (2 * s₁) * y₁ =
        (3 ^ s₁ * 2 ^ (2 * s₁)) * (3 * 2 ^ (2 * taubBmax m) * 3 ^ (s₂ - s₁) * y₁) := by
      conv_lhs => rw [hs₂_eq1, pow_add]
      ring
    rw [hL_eq, hR_eq] at hmul_comb
    exact Nat.lt_of_mul_lt_mul_left hmul_comb
  have hgap2 : 2 * (3 * 2 ^ (2 * taubBmax m) * 3 ^ (s₂ - s₁)) ≤ 2 ^ (2 * (s₂ - s₁)) := by
    have h3_le : 2 * (3 * 2 ^ (2 * taubBmax m)) ≤ 2 ^ (2 * (taubBmax m + 3)) := by
      rw [show 2 * (taubBmax m + 3) = 2 * taubBmax m + 6 by omega, pow_add]
      have : 6 ≤ 2 ^ 6 := by decide
      nlinarith [show 0 < 2 ^ (2 * taubBmax m) by positivity]
    calc 2 * (3 * 2 ^ (2 * taubBmax m) * 3 ^ (s₂ - s₁))
        = 3 ^ (s₂ - s₁) * (2 * (3 * 2 ^ (2 * taubBmax m))) := by ring
      _ ≤ 3 ^ (s₂ - s₁) * 2 ^ (2 * (taubBmax m + 3)) := Nat.mul_le_mul_left _ h3_le
      _ ≤ 2 ^ (2 * (s₂ - s₁)) := taub_three_five_gap (s₂ - s₁) (taubBmax m + 3) hs_gap
  have h_y2_lt_y1 : 2 * y₂ ≤ y₁ := by
    have hcmp : 2 ^ (2 * (s₂ - s₁)) * (2 * y₂) ≤ 2 ^ (2 * (s₂ - s₁)) * y₁ := by
      calc 2 ^ (2 * (s₂ - s₁)) * (2 * y₂) = 2 * (2 ^ (2 * (s₂ - s₁)) * y₂) := by ring
        _ ≤ 2 * (3 * 2 ^ (2 * taubBmax m) * 3 ^ (s₂ - s₁) * y₁) := Nat.mul_le_mul_left 2 hcancel.le
        _ = (2 * (3 * 2 ^ (2 * taubBmax m) * 3 ^ (s₂ - s₁))) * y₁ := by ring
        _ ≤ 2 ^ (2 * (s₂ - s₁)) * y₁ := Nat.mul_le_mul_right y₁ hgap2
    exact Nat.le_of_mul_le_mul_left hcmp (by positivity)
  have hy₂_pos : 0 < y₂ := by
    have : 0 < 2 ^ S₂ * y₂ := by rw [haff₂]; positivity
    exact Nat.pos_of_mul_pos_left this
  have hpow_y1 : 2 ^ (Nat.log 2 y₂ + 1) ≤ y₁ := by
    have hle2 : 2 ^ Nat.log 2 y₂ ≤ y₂ := Nat.pow_log_le_self 2 hy₂_pos.ne'
    rw [pow_succ']; omega
  have hy1_pos : 0 < y₁ := lt_of_lt_of_le (by positivity) hpow_y1
  have hk_le : Nat.log 2 y₂ + 1 ≤ Nat.log 2 y₁ :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) hy1_pos.ne').mpr hpow_y1
  omega

lemma taub_target_shell_in_ico {m s u : ℕ} (hm : 2 ^ 24 ≤ m)
    (f : ℕ → ℝ) (hf : Monotone f)
    (hu : u ∈ (oddDyadicShell (m + 1)).filter (· ∈ collatzExceptionalSet f))
    (hs : s ∈ Finset.Icc (m / 8) (m / 8 + m / 4))
    (hS_lo : 2 * s - taubBmax m ≤ (syrHalvingTuple s u).sum)
    (hS_hi : (syrHalvingTuple s u).sum ≤ 2 * s + taubBmax m)
    (hC_lt : syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum) :
    5 ≤ Nat.log 2 (Nat.iterate syrOddStep s u) ∧
    Nat.log 2 (Nat.iterate syrOddStep s u) < m ∧
    Nat.iterate syrOddStep s u ∈
      dyadicShell (collatzExceptionalSet f) (Nat.log 2 (Nat.iterate syrOddStep s u)) := by
  obtain ⟨_, _, _, hB_le, _, _, _, _, _⟩ := taub_param_bounds m hm
  rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu
  rcases hu with ⟨⟨⟨hu_lo, hu_hi⟩, hu_odd⟩, hu_E⟩
  rw [Finset.mem_Icc] at hs
  have hu_pos : 1 ≤ u := le_trans (Nat.one_le_pow _ _ (by decide)) hu_lo
  set S := (syrHalvingTuple s u).sum
  set y := Nat.iterate syrOddStep s u
  have haff := syracuse_word_affine_identity s u hu_pos
  have h3s_4_S : 4 * 3 ^ s ≤ 2 ^ S := by
    have h3s_le := three_pow_le_two_pow_eight_fifths s
    have hS_ge : 8 * (s / 5) + 9 ≤ S := by omega
    calc 4 * 3 ^ s ≤ 2 ^ 2 * 2 ^ (8 * (s / 5) + 7) := Nat.mul_le_mul_left 4 h3s_le
      _ = 2 ^ (8 * (s / 5) + 9) := by rw [← pow_add, show 2 + (8 * (s / 5) + 7) = 8 * (s / 5) + 9 by omega]
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS_ge
  have h16_le : 16 ≤ 2 ^ (m - 1) := (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hy_lt_m : y < 2 ^ m := by
    have hmul : 2 ^ S * y < 2 ^ S * 2 ^ m := by
      have h3u : 3 ^ s * u < 2 * (3 ^ s * 2 ^ m) := by
        have h2m1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
        have := Nat.mul_lt_mul_of_pos_left hu_hi (by positivity : 0 < 3 ^ s)
        rw [h2m1] at this; linarith
      have hm_split : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
      have hterm1 : 2 * (3 ^ s * 2 ^ m) ≤ 2 ^ S * 2 ^ (m - 1) := by
        calc 2 * (3 ^ s * 2 ^ m) = 2 * (3 ^ s * (2 * 2 ^ (m - 1))) := by rw [hm_split]
          _ = (4 * 3 ^ s) * 2 ^ (m - 1) := by ring
          _ ≤ 2 ^ S * 2 ^ (m - 1) := Nat.mul_le_mul_right _ h3s_4_S
      have hterm2 : 16 * 2 ^ S ≤ 2 ^ S * 2 ^ (m - 1) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ h16_le
      calc 2 ^ S * y = 3 ^ s * u + syracuseTupleC (syrHalvingTuple s u) := haff
        _ < 2 * (3 ^ s * 2 ^ m) + 16 * 2 ^ S := Nat.add_lt_add h3u hC_lt
        _ ≤ 2 ^ S * 2 ^ (m - 1) + 2 ^ S * 2 ^ (m - 1) := Nat.add_le_add hterm1 hterm2
        _ = 2 ^ S * (2 * 2 ^ (m - 1)) := by ring
        _ = 2 ^ S * 2 ^ m := by rw [← hm_split]
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hy_ge32 : 2 ^ 5 ≤ y := by
    have hmul : 2 ^ S * 2 ^ 5 ≤ 2 ^ S * y := by
      calc 2 ^ S * 2 ^ 5 = 2 ^ (S + 5) := (pow_add _ _ _).symm
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ 3 ^ s * 2 ^ m := Nat.le_mul_of_pos_left _ (by positivity)
        _ ≤ 3 ^ s * u := Nat.mul_le_mul_left _ hu_lo
        _ ≤ 3 ^ s * u + syracuseTupleC (syrHalvingTuple s u) := Nat.le_add_right _ _
        _ = 2 ^ S * y := haff.symm
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_ge32
  have hy_E : y ∈ collatzExceptionalSet f := by
    have hmin := ((collatzOrbitMin_syrOddStep_and_pow2_dominance u s 0).2.2.2 hu_pos hu_odd).2.2
    have hfu : f y ≤ f u := hf (lt_of_lt_of_le hy_lt_m hu_lo).le
    have hmin_R : (collatzOrbitMin u : ℝ) ≤ (collatzOrbitMin y : ℝ) := by exact_mod_cast hmin
    exact ⟨hy_pos, by linarith [hu_E.2]⟩
  refine ⟨(Nat.le_log_iff_pow_le (by decide : 1 < 2) hy_pos.ne').mpr hy_ge32,
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hy_pos.ne').mpr hy_lt_m, ?_⟩
  rw [dyadicShell, Finset.mem_filter, Finset.mem_Ico]
  exact ⟨⟨Nat.pow_log_le_self 2 hy_pos.ne', Nat.lt_pow_succ_log_self (by decide : 1 < 2) y⟩, hy_E⟩

/-! ## 3. Union Bad-Event Tail (`taub_odd_shell_bad_event_bound`) -/

noncomputable def taubBadAll (m : ℕ) : Finset ℕ :=
  (oddDyadicShell (m + 1)).filter (fun u => ∃ j ∈ Finset.range (taubL m), ¬ (
    (∀ s ∈ Finset.Icc (m / 8 + j * taubDelta m) (m / 8 + j * taubDelta m + taubW m),
      2 * s - taubBmax m ≤ (syrHalvingTuple s u).sum ∧ (syrHalvingTuple s u).sum ≤ 2 * s + taubBmax m) ∧
    (∃ s ∈ Finset.Icc (m / 8 + j * taubDelta m) (m / 8 + j * taubDelta m + taubW m),
      syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum)))

lemma mem_taubBadAll_iff (m u : ℕ) :
    u ∈ taubBadAll m ↔
      u ∈ oddDyadicShell (m + 1) ∧ ∃ j ∈ Finset.range (taubL m), ¬ (
        (∀ s ∈ Finset.Icc (m / 8 + j * taubDelta m) (m / 8 + j * taubDelta m + taubW m),
          2 * s - taubBmax m ≤ (syrHalvingTuple s u).sum ∧ (syrHalvingTuple s u).sum ≤ 2 * s + taubBmax m) ∧
        (∃ s ∈ Finset.Icc (m / 8 + j * taubDelta m) (m / 8 + j * taubDelta m + taubW m),
          syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum)) := by
  unfold taubBadAll
  convert Finset.mem_filter

private lemma taub_cher_slice_card_bd (m s : ℕ) (hm : 2 ^ 24 ≤ m)
    (hs : s ∈ Finset.Icc (m / 8) (3 * m / 8)) :
    (((oddDyadicShell (m + 1)).filter (fun u =>
      ¬ (2 * s - (s / taubMdiv m + 1) ≤ (syrHalvingTuple s u).sum ∧
        (syrHalvingTuple s u).sum ≤ 2 * s + (s / taubMdiv m + 1)))).card : ℝ) ≤
      (2 : ℝ) ^ m * ((m + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (8 * taubVm m) := by
  obtain ⟨_, hm_div25, hsq, _, _, _, _, _, _⟩ := taub_param_bounds m hm
  rw [Finset.mem_Icc] at hs
  have hm25 := Nat.div_le_div_left hm_div25 (by decide : 0 < 25) (a := s)
  have hcher := oddDyadicShell_syrHalvingTuple_symmetric_chernoff_tail m s (taubMdiv m)
    (by omega) (by omega) (by omega)
  have hS_le_2m : ((oddDyadicShell (m + 1)).card : ℝ) ≤ (2 : ℝ) ^ m := by
    rw [oddDyadicShell_card_local (by omega)]
    exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.sub_le m 1)
  have hcard_le : (((oddDyadicShell (m + 1)).filter (fun u =>
      ¬ (2 * s - (s / taubMdiv m + 1) ≤ (syrHalvingTuple s u).sum ∧
        (syrHalvingTuple s u).sum ≤ 2 * s + (s / taubMdiv m + 1)))).card : ℝ) ≤
      ((oddDyadicShell (m + 1)).card : ℝ) *
        (((s + 2 : ℕ) : ℝ) / (2 : ℝ) ^ ((s / taubMdiv m + 1) / (8 * taubMdiv m))) := by
    have hsub_lt : (((oddDyadicShell (m + 1)).filter (fun u =>
        ¬ (2 * s - (s / taubMdiv m + 1) ≤ (syrHalvingTuple s u).sum ∧
          (syrHalvingTuple s u).sum ≤ 2 * s + (s / taubMdiv m + 1)))).card : ℝ) ≤
        (((oddDyadicShell (m + 1)).filter (fun x =>
          ¬ ∃ S ∈ Finset.Icc (2 * s - (s / taubMdiv m + 1)) (2 * s + (s / taubMdiv m + 1)),
            syrHalvingTuple s x ∈ goodDriftSlice s S (s / taubMdiv m + 1))).card : ℝ) := by
      refine Nat.cast_le.mpr (Finset.card_le_card fun x hx => ?_)
      obtain ⟨hx_sh, hx_bad⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hx_sh, ?_⟩
      rintro ⟨S_v, hSv, hg⟩
      rw [goodDriftSlice, Finset.mem_filter, posTuplesLe_mem_iff] at hg
      rw [Finset.mem_Icc] at hSv; rw [← hg.2.1] at hSv; exact hx_bad hSv
    refine hsub_lt.trans ?_
    convert hcher
  have hB_exp : 8 * taubVm m ≤ (s / taubMdiv m + 1) / (8 * taubMdiv m) := by
    have hmul1 : 64 * taubVm m * taubMdiv m * taubMdiv m ≤ m / 8 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr (by linarith [hsq])
    have hmul2 : 64 * taubVm m * taubMdiv m ≤ s / taubMdiv m := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < taubMdiv m)]; exact le_trans hmul1 hs.1
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 8 * taubMdiv m)).mpr (by linarith)
  have h2pow : (2 : ℝ) ^ (8 * taubVm m) ≤ (2 : ℝ) ^ ((s / taubMdiv m + 1) / (8 * taubMdiv m)) :=
    pow_le_pow_right₀ (by norm_num) hB_exp
  have hs2_le : ((s + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : s + 2 ≤ m + 2)
  calc (((oddDyadicShell (m + 1)).filter (fun u =>
        ¬ (2 * s - (s / taubMdiv m + 1) ≤ (syrHalvingTuple s u).sum ∧
          (syrHalvingTuple s u).sum ≤ 2 * s + (s / taubMdiv m + 1)))).card : ℝ)
      ≤ (2 : ℝ) ^ m * (((m + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (8 * taubVm m)) :=
        hcard_le.trans (mul_le_mul hS_le_2m (div_le_div₀ (by positivity) hs2_le (by positivity) h2pow)
          (by positivity) (by positivity))
    _ = (2 : ℝ) ^ m * ((m + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (8 * taubVm m) := by ring

lemma taub_odd_shell_bad_event_bound (m : ℕ) (hm : 2 ^ 24 ≤ m) :
    ((taubBadAll m).card : ℝ) ≤ 17 * (2 : ℝ) ^ m / (2 : ℝ) ^ (3 * taubVm m) := by
  obtain ⟨_, hm_div25, hsq, _, _, _, _, hLm, hm_lt⟩ := taub_param_bounds m hm
  let S_sh := oddDyadicShell (m + 1)
  let w := 256 * taubVm m
  let I_s : Finset ℕ := Finset.Icc (m / 8) (3 * m / 8)
  let E_init : ℕ → Finset ℕ := fun j =>
    let t₀ := m / 8 + j * taubDelta m
    S_sh.filter (fun u => (syrHalvingTuple t₀ u).sum ≤ m - 1 ∧
      2 ^ ((syrHalvingTuple t₀ u).sum + 2 * w) ≤ syracuseTupleC (syrHalvingTuple t₀ u))
  let E_drop : ℕ → Finset ℕ := fun j =>
    let t₀ := m / 8 + j * taubDelta m
    S_sh.filter (fun u => (syrHalvingTuple (t₀ + taubW m) u).sum ≤ m - 1 ∧
      ((syrHalvingTuple (t₀ + taubW m) u).drop t₀).sum + 4 < 15 * w)
  let E_sum : ℕ → Finset ℕ := fun s =>
    S_sh.filter (fun u => ¬ (2 * s - (s / taubMdiv m + 1) ≤ (syrHalvingTuple s u).sum ∧
      (syrHalvingTuple s u).sum ≤ 2 * s + (s / taubMdiv m + 1)))
  have hsub : taubBadAll m ⊆ ((Finset.range (taubL m)).biUnion E_init) ∪
      ((Finset.range (taubL m)).biUnion E_drop) ∪ (I_s.biUnion E_sum) := by
    intro u hu; rw [mem_taubBadAll_iff] at hu
    obtain ⟨hu_sh, j, hj, hjbad⟩ := hu
    rw [Finset.mem_range] at hj
    let t₀ := m / 8 + j * taubDelta m
    have hW_le : taubW m ≤ taubDelta m := by dsimp [taubDelta]; omega
    have htw_le : t₀ + taubW m ≤ m / 8 + m / 4 := by
      have hLd : (j + 1) * taubDelta m ≤ taubL m * taubDelta m := Nat.mul_le_mul_right _ hj
      have hLm' : taubL m * taubDelta m ≤ m / 4 := Nat.div_mul_le_self _ _
      change taubL m * taubDelta m ≤ m / 4 at hLm'
      rw [Nat.add_one_mul] at hLd
      dsimp only [t₀]
      omega
    by_cases hsum_all : ∀ s ∈ Finset.Icc t₀ (t₀ + taubW m),
        2 * s - (s / taubMdiv m + 1) ≤ (syrHalvingTuple s u).sum ∧
        (syrHalvingTuple s u).sum ≤ 2 * s + (s / taubMdiv m + 1)
    · have hsum_B : ∀ s ∈ Finset.Icc t₀ (t₀ + taubW m),
          2 * s - taubBmax m ≤ (syrHalvingTuple s u).sum ∧
          (syrHalvingTuple s u).sum ≤ 2 * s + taubBmax m := by
        intro s hs; have h1 := hsum_all s hs; rw [Finset.mem_Icc] at hs
        have h2 : s / taubMdiv m + 1 ≤ taubBmax m :=
          Nat.add_le_add_right (Nat.div_le_div_right (by omega : s ≤ 3 * m / 8)) 1
        omega
      have ht₀_sum : (syrHalvingTuple t₀ u).sum ≤ m - 1 := by
        have h1 := (hsum_all t₀ (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right _ _⟩)).2
        have hm25 := Nat.div_le_div_left hm_div25 (by decide : 0 < 25) (a := t₀); omega
      have htW_sum : (syrHalvingTuple (t₀ + taubW m) u).sum ≤ m - 1 := by
        have h1 := (hsum_all (t₀ + taubW m) (Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, le_rfl⟩)).2
        have hm25 := Nat.div_le_div_left hm_div25 (by decide : 0 < 25) (a := t₀ + taubW m); omega
      by_cases hinit : 2 ^ ((syrHalvingTuple t₀ u).sum + 2 * w) ≤ syracuseTupleC (syrHalvingTuple t₀ u)
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, Finset.mem_filter.mpr ⟨hu_sh, ht₀_sum, hinit⟩⟩))))
      · have hmiss : ∀ s ∈ Finset.Icc t₀ (t₀ + 8 * w),
            16 * 2 ^ ((syrHalvingTuple (t₀ + taubW m) u).take s).sum ≤
              syracuseTupleC ((syrHalvingTuple (t₀ + taubW m) u).take s) := by
          intro s hs
          have hs_le : s ≤ t₀ + taubW m := by dsimp [taubW, w] at hs ⊢; exact (Finset.mem_Icc.mp hs).2
          rw [syrHalvingTuple_take (t₀ + taubW m) s u hs_le]
          by_contra hlt
          exact hjbad ⟨hsum_B, s, (by simpa [t₀, taubW, w] using hs), Nat.not_le.mp hlt⟩
        have hinit' : syracuseTupleC ((syrHalvingTuple (t₀ + taubW m) u).take t₀) <
            2 ^ (((syrHalvingTuple (t₀ + taubW m) u).take t₀).sum + 2 * w) := by
          rw [syrHalvingTuple_take (t₀ + taubW m) t₀ u (Nat.le_add_right _ _)]
          exact Nat.not_le.mp hinit
        have htel := checkpoint_window_telescoping_nat (syrHalvingTuple (t₀ + taubW m) u) t₀ w
          (by rw [syrHalvingTuple_length]; dsimp [taubW, w]; rfl) hinit' hmiss
        have hlen_drop : ((syrHalvingTuple (t₀ + taubW m) u).drop t₀).length ≤ 8 * w := by
          rw [List.length_drop, syrHalvingTuple_length]; dsimp [taubW, w]; omega
        rw [List.take_of_length_le hlen_drop] at htel
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, Finset.mem_filter.mpr ⟨hu_sh, htW_sum, htel⟩⟩))))
    · obtain ⟨s, hs⟩ := not_forall.mp hsum_all
      obtain ⟨hs_Icc, hs_bad⟩ := not_imp.mp hs
      have hs_I : s ∈ I_s := by rw [Finset.mem_Icc] at hs_Icc ⊢; dsimp only [t₀] at hs_Icc; omega
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨s, hs_I, Finset.mem_filter.mpr ⟨hu_sh, hs_bad⟩⟩))
  have hS_le_2m : (S_sh.card : ℝ) ≤ (2 : ℝ) ^ m := by
    dsimp [S_sh]; rw [oddDyadicShell_card_local (by omega)]
    exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.sub_le m 1)
  have hL_pow : (taubL m : ℝ) ≤ (2 : ℝ) ^ taubVm m := by
    exact_mod_cast (lt_of_le_of_lt hLm hm_lt).le
  have hinit_bd : ∀ j ∈ Finset.range (taubL m),
      ((E_init j).card : ℝ) ≤ 14 * (2 : ℝ) ^ m / (2 : ℝ) ^ (4 * taubVm m) := by
    intro j _
    let t₀ := m / 8 + j * taubDelta m
    have ht_mom := oddDyadicShell_suffix_height_sqrt_moment_tail m t₀ (m - 1) w (by omega) le_rfl
    have h2pow : (2 : ℝ) ^ (4 * taubVm m) ≤ (2 : ℝ) ^ w :=
      pow_le_pow_right₀ (by norm_num) (by dsimp [w]; omega)
    have hdiv := one_div_le_one_div_of_le (by positivity) h2pow
    have ht' : ((E_init j).card : ℝ) ≤ (S_sh.card : ℝ) * (14 * ((1 : ℝ) / (2 : ℝ) ^ w)) := by
      dsimp only [E_init, t₀, S_sh]; rw [div_eq_mul_one_div] at ht_mom; exact ht_mom
    calc ((E_init j).card : ℝ)
        ≤ (2 : ℝ) ^ m * (14 * ((1 : ℝ) / (2 : ℝ) ^ (4 * taubVm m))) :=
          ht'.trans (mul_le_mul hS_le_2m (mul_le_mul_of_nonneg_left hdiv (by norm_num))
            (by positivity) (by positivity))
      _ = 14 * (2 : ℝ) ^ m / (2 : ℝ) ^ (4 * taubVm m) := by ring
  have hdrop_bd : ∀ j ∈ Finset.range (taubL m),
      ((E_drop j).card : ℝ) ≤ (2 : ℝ) ^ m / (2 : ℝ) ^ (4 * taubVm m) := by
    intro j hj; rw [Finset.mem_range] at hj
    let t₀ := m / 8 + j * taubDelta m
    have hW_le : taubW m ≤ taubDelta m := by dsimp [taubDelta]; omega
    have htw_le : t₀ + 8 * w ≤ m - 1 := by
      have hLd : (j + 1) * taubDelta m ≤ taubL m * taubDelta m := Nat.mul_le_mul_right _ hj
      have hLm' : taubL m * taubDelta m ≤ m / 4 := Nat.div_mul_le_self _ _
      change taubL m * taubDelta m ≤ m / 4 at hLm'
      rw [Nat.add_one_mul] at hLd; dsimp only [t₀]
      have hw_eq : 8 * w = taubW m := rfl
      omega
    have hdr := oddDyadicShell_suffix_drop_tail m t₀ w (by omega) htw_le (by dsimp [w, taubVm]; omega)
    have hw_div : w / 64 = 4 * taubVm m := by dsimp [w]; omega
    rw [hw_div] at hdr
    exact hdr.trans (div_le_div_of_nonneg_right hS_le_2m (by positivity))
  have hsum_bd : ∀ s ∈ I_s,
      ((E_sum s).card : ℝ) ≤ (2 : ℝ) ^ m * ((m + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (8 * taubVm m) :=
    fun s hs => taub_cher_slice_card_bd m s hm hs
  have htot_nat : (taubBadAll m).card ≤ (∑ j ∈ Finset.range (taubL m), (E_init j).card) +
      (∑ j ∈ Finset.range (taubL m), (E_drop j).card) + (∑ s ∈ I_s, (E_sum s).card) :=
    (Finset.card_le_card hsub).trans ((le_trans (Finset.card_union_le _ _)
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)).trans
      (Nat.add_le_add (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le) Finset.card_biUnion_le))
  have hm2_pow : ((m + 2 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ taubVm m := by
    have : m + 2 ≤ 2 * 2 ^ taubVm m := by omega
    exact_mod_cast this
  have hIs_card : (I_s.card : ℝ) ≤ (2 : ℝ) ^ taubVm m := by
    have hc : I_s.card ≤ m := by dsimp [I_s]; rw [Nat.card_Icc]; omega
    exact_mod_cast (hc.trans hm_lt.le)
  have h4_eq : 4 * taubVm m = taubVm m + 3 * taubVm m := by omega
  have hsum1 : ∑ j ∈ Finset.range (taubL m), ((E_init j).card : ℝ) ≤ 14 * (2 : ℝ) ^ m / (2 : ℝ) ^ (3 * taubVm m) := by
    calc ∑ j ∈ Finset.range (taubL m), ((E_init j).card : ℝ)
        ≤ ∑ _j ∈ Finset.range (taubL m), 14 * (2 : ℝ) ^ m / (2 : ℝ) ^ (4 * taubVm m) :=
          Finset.sum_le_sum hinit_bd
      _ = (taubL m : ℝ) * (14 * (2 : ℝ) ^ m / (2 : ℝ) ^ (4 * taubVm m)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ taubVm m * (14 * (2 : ℝ) ^ m / (2 : ℝ) ^ (4 * taubVm m)) :=
          mul_le_mul_of_nonneg_right hL_pow (by positivity)
      _ = 14 * (2 : ℝ) ^ m / (2 : ℝ) ^ (3 * taubVm m) := by
          rw [h4_eq, pow_add]; field_simp
  have hsum2 : ∑ j ∈ Finset.range (taubL m), ((E_drop j).card : ℝ) ≤ (2 : ℝ) ^ m / (2 : ℝ) ^ (3 * taubVm m) := by
    calc ∑ j ∈ Finset.range (taubL m), ((E_drop j).card : ℝ)
        ≤ ∑ _j ∈ Finset.range (taubL m), (2 : ℝ) ^ m / (2 : ℝ) ^ (4 * taubVm m) := Finset.sum_le_sum hdrop_bd
      _ = (taubL m : ℝ) * ((2 : ℝ) ^ m / (2 : ℝ) ^ (4 * taubVm m)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ taubVm m * ((2 : ℝ) ^ m / (2 : ℝ) ^ (4 * taubVm m)) :=
          mul_le_mul_of_nonneg_right hL_pow (by positivity)
      _ = (2 : ℝ) ^ m / (2 : ℝ) ^ (3 * taubVm m) := by
          rw [h4_eq, pow_add]; field_simp
  have hsum3 : ∑ s ∈ I_s, ((E_sum s).card : ℝ) ≤ 2 * (2 : ℝ) ^ m / (2 : ℝ) ^ (3 * taubVm m) := by
    have hpow_3 : (2 : ℝ) ^ (2 * taubVm m) ≤ (2 : ℝ) ^ (5 * taubVm m) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc ∑ s ∈ I_s, ((E_sum s).card : ℝ)
        ≤ ∑ _s ∈ I_s, (2 : ℝ) ^ m * ((m + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (8 * taubVm m) := Finset.sum_le_sum hsum_bd
      _ = (I_s.card : ℝ) * ((2 : ℝ) ^ m * ((m + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (8 * taubVm m)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ taubVm m * ((2 : ℝ) ^ m * (2 * (2 : ℝ) ^ taubVm m) / (2 : ℝ) ^ (8 * taubVm m)) :=
          mul_le_mul hIs_card (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm2_pow (by positivity)) (by positivity))
            (by positivity) (by positivity)
      _ = (2 * (2 : ℝ) ^ m) * (2 : ℝ) ^ (2 * taubVm m) / (2 : ℝ) ^ (8 * taubVm m) := by
          rw [show 2 * taubVm m = taubVm m + taubVm m by omega, pow_add]; ring
      _ ≤ (2 * (2 : ℝ) ^ m) * (2 : ℝ) ^ (5 * taubVm m) / (2 : ℝ) ^ (8 * taubVm m) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_3 (by positivity)) (by positivity)
      _ = 2 * (2 : ℝ) ^ m / (2 : ℝ) ^ (3 * taubVm m) := by
          rw [show 8 * taubVm m = 5 * taubVm m + 3 * taubVm m by omega, pow_add]
          field_simp
  have htot_R : ((taubBadAll m).card : ℝ) ≤ (∑ j ∈ Finset.range (taubL m), ((E_init j).card : ℝ)) +
      (∑ j ∈ Finset.range (taubL m), ((E_drop j).card : ℝ)) + (∑ s ∈ I_s, ((E_sum s).card : ℝ)) := by
    exact_mod_cast htot_nat
  have hadd : 14 * (2 : ℝ) ^ m / (2 : ℝ) ^ (3 * taubVm m) + (2 : ℝ) ^ m / (2 : ℝ) ^ (3 * taubVm m) +
      2 * (2 : ℝ) ^ m / (2 : ℝ) ^ (3 * taubVm m) = 17 * (2 : ℝ) ^ m / (2 : ℝ) ^ (3 * taubVm m) := by ring
  linarith [htot_R, hsum1, hsum2, hsum3, hadd]

end PostTaoBridge.DynamicalTauberianWeightAbsorption

/- APAF Bioinformatics | DynamicalTauberianWindowCore.lean | Approved | 2026-12-06 -/
