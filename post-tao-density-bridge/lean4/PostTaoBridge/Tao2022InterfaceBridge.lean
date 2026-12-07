/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PostTaoBridge.TaoSyracuseRenewalCore

/-!
# Campaign 15 Phase 1: `Tao2022` API Translation & Projective Consistency of `stationarySyracuseMeasure`

Provides the exact, self-contained Lean 4 translation layer between `Tao2022`
(`unshortcutCollatz`, `unshortcutCollatzMin`, `harmonicReal`, `tao_theorem_1_3_harmonic`,
`tao_proposition_1_14`) and `PostTaoBridge` (`collatzShortcut`, `collatzOrbitMin`, `logNorm`,
`HasLogDensityZero`, `stationarySyracuseMeasure`):

1. **`unshortcutCollatzMin_eq_collatzOrbitMin`:**
   Proves that for every `1 ≤ n`, the forward orbit minimum under the unshortcut Collatz map
   `n ↦ n / 2` (even) / `3n + 1` (odd) equals `collatzOrbitMin n` under `collatzShortcut`
   (since every odd step satisfies `n < 3n + 1` and `(3n + 1) / 2` follows one step later).
2. **`harmonicReal_eq_logNorm_and_tao2022_log_density_bridge`:**
   Proves the exact identity `∀ N, harmonicReal N = logNorm N` between the `ℚ`-cast harmonic
   partial sum and `PostTaoBridge.DyadicShellNaturalDensity.logNorm`, together with the direct
   implication from `Tao2022`'s `tao_theorem_1_3_harmonic` statement to
   `∀ f, Tendsto f atTop atTop → HasLogDensityZero (collatzExceptionalSet f)`.
3. **`stationarySyracuseMeasure_projective_consistency`:**
   Proves that for every `1 ≤ k`, `marginal3 (k + 1) k (Nat.le_succ k)` intertwines
   `syracuseRenewalOp (k + 1)` with `syracuseRenewalOp k`, establishing exact projective
   consistency `marginal3 (k + 1) k _ (stationarySyracuseMeasure (k + 1)) = stationarySyracuseMeasure k`
   and finite-horizon stabilisation `(syracuseRenewalOp k)^[s] δ₀ = stationarySyracuseMeasure k`
   for all `1 ≤ k ≤ s`.
-/

namespace PostTaoBridge.Tao2022InterfaceBridge

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TaoSyracuseRenewalCore

/-! ## 1. Unshortcut vs Shortcut Collatz Orbit Minimum (`1 ≤ n`) -/

/-- Unshortcut Collatz step matching `Tao2022`'s `collatzStep`: `n / 2` if even, `3 * n + 1` if odd. -/
def unshortcutCollatz (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Unshortcut Collatz orbit infimum matching `Tao2022`'s `collatzMin`. -/
noncomputable def unshortcutCollatzMin (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ t : ℕ, Nat.iterate unshortcutCollatz t n = m}

/-- `ℚ`-cast harmonic partial sum matching `(harmonic N : ℝ)` in `Tao2022`. -/
noncomputable def harmonicReal (N : ℕ) : ℝ :=
  ((∑ i ∈ Finset.range N, (1 : ℚ) / ((i + 1 : ℕ) : ℚ)) : ℝ)

private lemma collatzShortcut_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ collatzShortcut n := by
  unfold collatzShortcut
  split_ifs with hev
  · omega
  · omega

private lemma collatzShortcut_iter_pos (t : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ Nat.iterate collatzShortcut t n := by
  induction t generalizing n with
  | zero => simpa using hn
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih (collatzShortcut_pos hn)

private lemma shortcut_step_as_unshortcut (n : ℕ) :
    ∃ d : ℕ, Nat.iterate unshortcutCollatz d n = collatzShortcut n := by
  unfold collatzShortcut
  by_cases hev : n % 2 = 0
  · refine ⟨1, ?_⟩
    simp [unshortcutCollatz, hev]
  · refine ⟨2, ?_⟩
    have hodd : ¬ (n % 2 = 0) := hev
    have hev2 : (3 * n + 1) % 2 = 0 := by omega
    simp [Function.iterate_succ_apply', unshortcutCollatz, hodd, hev2]

private lemma shortcut_iter_in_unshortcut_orbit (t n : ℕ) :
    ∃ u : ℕ, Nat.iterate unshortcutCollatz u n = Nat.iterate collatzShortcut t n := by
  induction t generalizing n with
  | zero => exact ⟨0, rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨d, hd⟩ := shortcut_step_as_unshortcut n
    obtain ⟨u, hu⟩ := ih (collatzShortcut n)
    refine ⟨u + d, ?_⟩
    rw [Function.iterate_add_apply, hd, hu]

private lemma unshortcut_iter_dichotomy (u : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ t : ℕ,
      Nat.iterate unshortcutCollatz u n = Nat.iterate collatzShortcut t n ∨
        (Nat.iterate collatzShortcut t n % 2 = 1 ∧
          Nat.iterate unshortcutCollatz u n = 3 * Nat.iterate collatzShortcut t n + 1) := by
  induction u generalizing n with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ u ih =>
    rw [Function.iterate_succ_apply']
    rcases ih hn with ⟨t, hcase | ⟨hodd, hcase⟩⟩
    · rw [hcase]
      by_cases hev : Nat.iterate collatzShortcut t n % 2 = 0
      · refine ⟨t + 1, Or.inl ?_⟩
        rw [Function.iterate_succ_apply']
        simp [unshortcutCollatz, collatzShortcut, hev]
      · refine ⟨t, Or.inr ⟨by omega, ?_⟩⟩
        simp [unshortcutCollatz, hev]
    · rw [hcase]
      have hev3 : (3 * Nat.iterate collatzShortcut t n + 1) % 2 = 0 := by omega
      have hnev : ¬ (Nat.iterate collatzShortcut t n % 2 = 0) := by omega
      refine ⟨t + 1, Or.inl ?_⟩
      rw [Function.iterate_succ_apply']
      simp [unshortcutCollatz, collatzShortcut, hev3, hnev]

/-- **Principal Declaration 1 (`unshortcutCollatzMin_eq_collatzOrbitMin`):**
For every `n ≥ 1`, the unshortcut Collatz orbit minimum coincides identically with the shortcut
orbit minimum `collatzOrbitMin n`. -/
theorem unshortcutCollatzMin_eq_collatzOrbitMin (n : ℕ) (hn : 1 ≤ n) :
    unshortcutCollatzMin n = collatzOrbitMin n := by
  let S_un : Set ℕ := {m : ℕ | ∃ u : ℕ, Nat.iterate unshortcutCollatz u n = m}
  let S_sh : Set ℕ := {m : ℕ | ∃ t : ℕ, Nat.iterate collatzShortcut t n = m}
  have hne_un : S_un.Nonempty := ⟨n, 0, rfl⟩
  have hne_sh : S_sh.Nonempty := ⟨n, 0, rfl⟩
  apply le_antisymm
  · obtain ⟨t₀, ht₀⟩ : sInf S_sh ∈ S_sh := Nat.sInf_mem hne_sh
    obtain ⟨u₀, hu₀⟩ := shortcut_iter_in_unshortcut_orbit t₀ n
    have hmem : sInf S_sh ∈ S_un := ⟨u₀, hu₀.trans ht₀⟩
    exact Nat.sInf_le hmem
  · obtain ⟨u₀, hu₀⟩ : sInf S_un ∈ S_un := Nat.sInf_mem hne_un
    obtain ⟨t₀, hcase | ⟨_, hcase⟩⟩ := unshortcut_iter_dichotomy u₀ hn
    · have hmem : sInf S_un ∈ S_sh := ⟨t₀, hcase.symm.trans hu₀⟩
      exact Nat.sInf_le hmem
    · have hm_mem : Nat.iterate collatzShortcut t₀ n ∈ S_sh := ⟨t₀, rfl⟩
      have hle1 : sInf S_sh ≤ Nat.iterate collatzShortcut t₀ n := Nat.sInf_le hm_mem
      have hle2 : Nat.iterate collatzShortcut t₀ n ≤ sInf S_un := by omega
      exact le_trans hle1 hle2

/-! ## 2. Exact Harmonic Normalisation & `Tao2022` `HasLogDensityZero` Bridge -/

/-- **Principal Declaration 2 (`harmonicReal_eq_logNorm_and_tao2022_log_density_bridge`):**
1. For all `N : ℕ`, `harmonicReal N = logNorm N` identically.
2. Any proof of `Tao2022`'s `tao_theorem_1_3_harmonic` (`logWeight {n | ¬ (unshortcutCollatzMin n < f n)} N / harmonicReal N → 0`
   for all diverging `f : ℕ → ℝ`) immediately yields `HasLogDensityZero (collatzExceptionalSet f)`
   for all diverging `f : ℕ → ℝ`. -/
theorem harmonicReal_eq_logNorm_and_tao2022_log_density_bridge :
    (∀ N : ℕ, harmonicReal N = logNorm N) ∧
    ((∀ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop Filter.atTop →
        Filter.Tendsto
          (fun N : ℕ => logWeight {n : ℕ | ¬ ((unshortcutCollatzMin n : ℝ) < f n)} N / harmonicReal N)
          Filter.atTop (nhds 0)) →
      ∀ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop Filter.atTop →
        HasLogDensityZero (collatzExceptionalSet f)) := by
  have hharm : ∀ N : ℕ, harmonicReal N = logNorm N := by
    intro N
    unfold harmonicReal logNorm
    push_cast
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.add_comm 1 i]
    push_cast
    rfl
  refine ⟨hharm, fun htao f hf => ?_⟩
  unfold HasLogDensityZero logDensityAt
  have hsub : ∀ N : ℕ,
      0 ≤ logWeight (collatzExceptionalSet f) N / logNorm N ∧
        logWeight (collatzExceptionalSet f) N / logNorm N ≤
          logWeight {n : ℕ | ¬ ((unshortcutCollatzMin n : ℝ) < f n)} N / harmonicReal N := by
    intro N
    have hnorm_nn : 0 ≤ logNorm N :=
      Finset.sum_nonneg fun n _ => by positivity
    have hw_nn : 0 ≤ logWeight (collatzExceptionalSet f) N :=
      Finset.sum_nonneg fun n _ => by split_ifs <;> positivity
    refine ⟨div_nonneg hw_nn hnorm_nn, ?_⟩
    rw [hharm N]
    refine div_le_div_of_nonneg_right ?_ hnorm_nn
    unfold logWeight
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    by_cases hmem : n ∈ collatzExceptionalSet f
    · have hnot : n ∈ {m : ℕ | ¬ ((unshortcutCollatzMin m : ℝ) < f m)} := by
        change ¬ ((unshortcutCollatzMin n : ℝ) < f n)
        rw [unshortcutCollatzMin_eq_collatzOrbitMin n hn1]
        have hf_lt : f n < (collatzOrbitMin n : ℝ) := hmem.2
        linarith
      simp only [hmem, hnot, ↓reduceIte]
      exact le_rfl
    · simp only [hmem, ↓reduceIte]
      split_ifs <;> positivity
  exact squeeze_zero (fun N => (hsub N).1) (fun N => (hsub N).2) (htao f hf)

/-! ## 3. Projective Consistency of `stationarySyracuseMeasure` (`k + 1 → k`) -/

private lemma syracuseWeight_three_fold_sum {k : ℕ} (hk : 1 ≤ k) (j : ℕ)
    (hj : j ∈ Finset.Icc 1 (syracusePeriod k)) :
    let L := syracusePeriod k
    syracuseWeight (k + 1) j + syracuseWeight (k + 1) (L + j) +
      syracuseWeight (k + 1) (2 * L + j) = syracuseWeight k j := by
  intro L
  rw [Finset.mem_Icc] at hj
  have hL_succ : syracusePeriod (k + 1) = 3 * L := syracusePeriod_succ hk
  unfold syracuseWeight
  rw [hL_succ]
  change (2 : ℝ) ^ (3 * L - j) / ((2 : ℝ) ^ (3 * L) - 1) +
      (2 : ℝ) ^ (3 * L - (L + j)) / ((2 : ℝ) ^ (3 * L) - 1) +
      (2 : ℝ) ^ (3 * L - (2 * L + j)) / ((2 : ℝ) ^ (3 * L) - 1) =
    (2 : ℝ) ^ (L - j) / ((2 : ℝ) ^ L - 1)
  have hL_pos : 1 ≤ L := syracusePeriod_pos k
  have h2L_gt1 : (1 : ℝ) < (2 : ℝ) ^ L := by
    have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hL_pos
    linarith
  have h2_3L_gt1 : (1 : ℝ) < (2 : ℝ) ^ (3 * L) := by
    have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (3 * L) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have he1 : 3 * L - j = 2 * L + (L - j) := by omega
  have he2 : 3 * L - (L + j) = L + (L - j) := by omega
  have he3 : 3 * L - (2 * L + j) = L - j := by omega
  rw [he1, he2, he3, pow_add, pow_add]
  have hcube : (2 : ℝ) ^ (3 * L) - 1 =
      ((2 : ℝ) ^ L - 1) * ((2 : ℝ) ^ (2 * L) + (2 : ℝ) ^ L + 1) := by
    have h2 : (2 : ℝ) ^ (2 * L) = ((2 : ℝ) ^ L) ^ 2 := by rw [← pow_mul, mul_comm]
    have h3 : (2 : ℝ) ^ (3 * L) = ((2 : ℝ) ^ L) ^ 3 := by rw [← pow_mul, mul_comm]
    rw [h2, h3]
    ring
  rw [hcube]
  have hden1 : (2 : ℝ) ^ L - 1 ≠ 0 := by linarith
  have hden2 : (2 : ℝ) ^ (2 * L) + (2 : ℝ) ^ L + 1 ≠ 0 := by positivity
  field_simp [hden1, hden2]

private lemma sum_Icc_three_mul (L : ℕ) (g : ℕ → ℝ) :
    ∑ r ∈ Finset.Icc 1 (3 * L), g r =
      ∑ j ∈ Finset.Icc 1 L, (g j + g (L + j) + g (2 * L + j)) := by
  have hpart1 : Finset.Icc 1 (3 * L) =
      Finset.Icc 1 (2 * L) ∪ Finset.Icc (2 * L + 1) (3 * L) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj1 : Disjoint (Finset.Icc 1 (2 * L)) (Finset.Icc (2 * L + 1) (3 * L)) := by
    rw [Finset.disjoint_left]; intro r h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
  have hpart2 : Finset.Icc 1 (2 * L) =
      Finset.Icc 1 L ∪ Finset.Icc (L + 1) (2 * L) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj2 : Disjoint (Finset.Icc 1 L) (Finset.Icc (L + 1) (2 * L)) := by
    rw [Finset.disjoint_left]; intro r h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
  rw [hpart1, Finset.sum_union hdisj1, hpart2, Finset.sum_union hdisj2]
  have hs2 : ∑ r ∈ Finset.Icc (L + 1) (2 * L), g r = ∑ j ∈ Finset.Icc 1 L, g (L + j) := by
    refine Finset.sum_bij (fun r _ => r - L) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
    · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨L + j, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro r hr; rw [Finset.mem_Icc] at hr; rw [show L + (r - L) = r by omega]
  have hs3 : ∑ r ∈ Finset.Icc (2 * L + 1) (3 * L), g r = ∑ j ∈ Finset.Icc 1 L, g (2 * L + j) := by
    refine Finset.sum_bij (fun r _ => r - 2 * L) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
    · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨2 * L + j, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro r hr; rw [Finset.mem_Icc] at hr; rw [show 2 * L + (r - 2 * L) = r by omega]
  rw [hs2, hs3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

private lemma marginal3_intertwines_syracuseRenewalOp {k : ℕ} (hk : 1 ≤ k)
    (q : ZMod (3 ^ (k + 1)) → ℝ) :
    marginal3 (k + 1) k (Nat.le_succ k) (syracuseRenewalOp (k + 1) q) =
      syracuseRenewalOp k (marginal3 (k + 1) k (Nat.le_succ k) q) := by
  let φ : ZMod (3 ^ (k + 1)) →+* ZMod (3 ^ k) :=
    ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k))
  let L := syracusePeriod k
  have hL_succ : syracusePeriod (k + 1) = 3 * L := syracusePeriod_succ hk
  have h2L_one : (2 : ZMod (3 ^ k)) ^ L = 1 := two_pow_syracusePeriod_eq_one hk
  have hcast_step : ∀ (x : ZMod (3 ^ (k + 1))) (m : ℕ) (j : ℕ),
      j ∈ Finset.Icc 1 L → m ≤ 2 →
      φ ((3 * x + 1) * (2 : ZMod (3 ^ (k + 1))) ^ (3 * L - (m * L + j))) =
        (3 * φ x + 1) * (2 : ZMod (3 ^ k)) ^ (L - j) := by
    intro x m j hj hm
    rw [Finset.mem_Icc] at hj
    have hexp : 3 * L - (m * L + j) = (2 - m) * L + (L - j) := by
      interval_cases m <;> simp <;> omega
    have hphi_eq : φ ((3 * x + 1) * (2 : ZMod (3 ^ (k + 1))) ^ (3 * L - (m * L + j))) =
        (3 * φ x + 1) * (2 : ZMod (3 ^ k)) ^ (3 * L - (m * L + j)) := by
      simp only [map_mul, map_add, map_one, map_pow, map_ofNat]
    have hpow_one : (2 : ZMod (3 ^ k)) ^ ((2 - m) * L + (L - j)) =
        (2 : ZMod (3 ^ k)) ^ (L - j) := by
      rw [pow_add, mul_comm (2 - m) L, pow_mul, h2L_one, one_pow, one_mul]
    rw [hphi_eq, hexp, hpow_one]
  funext z
  unfold marginal3 syracuseRenewalOp
  -- Left-hand side: sum over y : ZMod (3^(k+1)), x : ZMod (3^(k+1)), r ∈ Icc 1 (3*L)
  have hlhs : ∑ y : ZMod (3 ^ (k + 1)),
      (if φ y = z then
        ∑ x : ZMod (3 ^ (k + 1)), q x * ∑ r ∈ Finset.Icc 1 (syracusePeriod (k + 1)),
          (if (3 * x + 1) * (2 : ZMod (3 ^ (k + 1))) ^ (syracusePeriod (k + 1) - r) = y
           then syracuseWeight (k + 1) r else 0)
       else 0) =
      ∑ x : ZMod (3 ^ (k + 1)), ∑ r ∈ Finset.Icc 1 (3 * L),
        if φ ((3 * x + 1) * (2 : ZMod (3 ^ (k + 1))) ^ (3 * L - r)) = z
        then q x * syracuseWeight (k + 1) r else 0 := by
    rw [hL_succ]
    have hpush_q : ∀ (y x : ZMod (3 ^ (k + 1))),
        q x * (∑ r ∈ Finset.Icc 1 (3 * L),
          if (3 * x + 1) * (2 : ZMod (3 ^ (k + 1))) ^ (3 * L - r) = y
          then syracuseWeight (k + 1) r else 0) =
        ∑ r ∈ Finset.Icc 1 (3 * L),
          if (3 * x + 1) * (2 : ZMod (3 ^ (k + 1))) ^ (3 * L - r) = y
          then q x * syracuseWeight (k + 1) r else 0 := by
      intro y x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
    simp_rw [hpush_q]
    calc ∑ y : ZMod (3 ^ (k + 1)),
          (if φ y = z then
            ∑ x : ZMod (3 ^ (k + 1)), ∑ r ∈ Finset.Icc 1 (3 * L),
              (if (3 * x + 1) * (2 : ZMod (3 ^ (k + 1))) ^ (3 * L - r) = y
               then q x * syracuseWeight (k + 1) r else 0)
           else 0)
        = ∑ y : ZMod (3 ^ (k + 1)), ∑ x : ZMod (3 ^ (k + 1)), ∑ r ∈ Finset.Icc 1 (3 * L),
            if φ y = z ∧ (3 * x + 1) * (2 : ZMod (3 ^ (k + 1))) ^ (3 * L - r) = y
            then q x * syracuseWeight (k + 1) r else 0 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hy : φ y = z
          · simp [hy]
          · simp [hy]
      _ = ∑ x : ZMod (3 ^ (k + 1)), ∑ r ∈ Finset.Icc 1 (3 * L), ∑ y : ZMod (3 ^ (k + 1)),
            if (3 * x + 1) * (2 : ZMod (3 ^ (k + 1))) ^ (3 * L - r) = y
            then (if φ y = z then q x * syracuseWeight (k + 1) r else 0) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun y _ => ?_
          by_cases h1 : (3 * x + 1) * (2 : ZMod (3 ^ (k + 1))) ^ (3 * L - r) = y <;>
            by_cases h2 : φ y = z <;> simp [h1, h2]
      _ = ∑ x : ZMod (3 ^ (k + 1)), ∑ r ∈ Finset.Icc 1 (3 * L),
            if φ ((3 * x + 1) * (2 : ZMod (3 ^ (k + 1))) ^ (3 * L - r)) = z
            then q x * syracuseWeight (k + 1) r else 0 := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => ?_
          simp
  rw [hlhs]
  have hfold_x : ∀ x : ZMod (3 ^ (k + 1)),
      (∑ r ∈ Finset.Icc 1 (3 * L),
        if φ ((3 * x + 1) * (2 : ZMod (3 ^ (k + 1))) ^ (3 * L - r)) = z
        then q x * syracuseWeight (k + 1) r else 0) =
      q x * ∑ j ∈ Finset.Icc 1 L,
        if (3 * φ x + 1) * (2 : ZMod (3 ^ k)) ^ (L - j) = z
        then syracuseWeight k j else 0 := by
    intro x
    rw [sum_Icc_three_mul L]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hc0 := hcast_step x 0 j hj (by omega)
    have hc1 := hcast_step x 1 j hj (by omega)
    have hc2 := hcast_step x 2 j hj (by omega)
    simp only [zero_mul, zero_add, one_mul] at hc0 hc1
    rw [hc0, hc1, hc2]
    by_cases hcond : (3 * φ x + 1) * (2 : ZMod (3 ^ k)) ^ (L - j) = z
    · simp only [hcond, ↓reduceIte]
      have hw := syracuseWeight_three_fold_sum hk j hj
      dsimp only [L] at hw ⊢
      calc q x * syracuseWeight (k + 1) j + q x * syracuseWeight (k + 1) (syracusePeriod k + j) +
            q x * syracuseWeight (k + 1) (2 * syracusePeriod k + j)
          = q x * (syracuseWeight (k + 1) j + syracuseWeight (k + 1) (syracusePeriod k + j) +
              syracuseWeight (k + 1) (2 * syracusePeriod k + j)) := by ring
        _ = q x * syracuseWeight k j := by rw [hw]
    · simp [hcond]
  simp_rw [hfold_x]
  -- Group right-hand side by u = φ x : ZMod (3^k)
  calc ∑ x : ZMod (3 ^ (k + 1)), q x * ∑ j ∈ Finset.Icc 1 L,
        (if (3 * φ x + 1) * (2 : ZMod (3 ^ k)) ^ (L - j) = z then syracuseWeight k j else 0)
      = ∑ u : ZMod (3 ^ k), ∑ x : ZMod (3 ^ (k + 1)),
          (if φ x = u then q x else 0) * ∑ j ∈ Finset.Icc 1 L,
            (if (3 * u + 1) * (2 : ZMod (3 ^ k)) ^ (L - j) = z then syracuseWeight k j else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hsingle : ∑ u : ZMod (3 ^ k),
            (if φ x = u then q x else 0) * ∑ j ∈ Finset.Icc 1 L,
              (if (3 * u + 1) * (2 : ZMod (3 ^ k)) ^ (L - j) = z then syracuseWeight k j else 0) =
            ∑ u : ZMod (3 ^ k),
              if φ x = u then q x * ∑ j ∈ Finset.Icc 1 L,
                (if (3 * u + 1) * (2 : ZMod (3 ^ k)) ^ (L - j) = z then syracuseWeight k j else 0)
              else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          split_ifs <;> ring
        rw [hsingle]
        simp
    _ = ∑ u : ZMod (3 ^ k),
          (∑ x : ZMod (3 ^ (k + 1)), if φ x = u then q x else 0) *
            ∑ j ∈ Finset.Icc 1 L,
              (if (3 * u + 1) * (2 : ZMod (3 ^ k)) ^ (L - j) = z then syracuseWeight k j else 0) := by
        refine Finset.sum_congr rfl fun u _ => (Finset.sum_mul _ _ _).symm

private lemma marginal3_iter_syracuseRenewalOp {k : ℕ} (hk : 1 ≤ k) (t : ℕ)
    (q : ZMod (3 ^ (k + 1)) → ℝ) :
    marginal3 (k + 1) k (Nat.le_succ k) ((syracuseRenewalOp (k + 1))^[t] q) =
      (syracuseRenewalOp k)^[t] (marginal3 (k + 1) k (Nat.le_succ k) q) := by
  induction t generalizing q with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih,
      marginal3_intertwines_syracuseRenewalOp hk]

/-- **Principal Declaration 3 (`stationarySyracuseMeasure_projective_consistency`):**
1. For every `k ≥ 1`, pushing `stationarySyracuseMeasure (k + 1)` forward via `marginal3` to
   `ZMod (3^k)` yields `stationarySyracuseMeasure k` identically;
2. For every `1 ≤ k ≤ s`, `s` iterations of `syracuseRenewalOp k` from the point mass at `0`
   stabilise identically at `stationarySyracuseMeasure k` (matching `Tao2022`'s `syracIterDist s k`). -/
theorem stationarySyracuseMeasure_projective_consistency :
    (∀ k : ℕ, 1 ≤ k →
      marginal3 (k + 1) k (Nat.le_succ k) (stationarySyracuseMeasure (k + 1)) =
        stationarySyracuseMeasure k) ∧
    (∀ k s : ℕ, 1 ≤ k → k ≤ s →
      (syracuseRenewalOp k)^[s] (fun x : ZMod (3 ^ k) => if x = 0 then 1 else 0) =
        stationarySyracuseMeasure k) := by
  have hstab : ∀ k s : ℕ, 1 ≤ k → k ≤ s →
      (syracuseRenewalOp k)^[s] (fun x : ZMod (3 ^ k) => if x = 0 then 1 else 0) =
        stationarySyracuseMeasure k := by
    intro k s hk hks
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hks
    rw [Function.iterate_add_apply]
    have hd_prob : (∀ x, 0 ≤ (syracuseRenewalOp k)^[d] (fun x => if x = 0 then 1 else 0) x) ∧
        ∑ x, (syracuseRenewalOp k)^[d] (fun x => if x = 0 then 1 else 0) x = 1 := by
      have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩
      exact syracuseRenewalOp_iter_prob k d _
        (fun x => by split_ifs <;> norm_num) (by simp)
    exact syracuseRenewalOp_pow_eq_stationary_pi hk _ hd_prob.1 hd_prob.2
  refine ⟨fun k hk => ?_, hstab⟩
  unfold stationarySyracuseMeasure
  rw [marginal3_iter_syracuseRenewalOp hk (k + 1)]
  have hdelta : marginal3 (k + 1) k (Nat.le_succ k) (fun x => if x = 0 then 1 else 0) =
      (fun y : ZMod (3 ^ k) => if y = 0 then 1 else 0) := by
    funext y
    unfold marginal3
    have : NeZero (3 ^ (k + 1)) := ⟨pow_ne_zero (k + 1) (by decide)⟩
    have hsum : ∑ x : ZMod (3 ^ (k + 1)),
        (if (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k))) x = y then
          (if x = 0 then (1 : ℝ) else 0) else 0) =
        ∑ x : ZMod (3 ^ (k + 1)),
          if x = 0 then
            (if (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k))) x = y
             then (1 : ℝ) else 0)
          else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x = 0 <;> simp [hx]
    rw [hsum]
    simp
    by_cases hy : (0 : ZMod (3 ^ k)) = y
    · subst hy; simp
    · have hy' : y ≠ 0 := fun h => hy h.symm
      simp [hy, hy']
  rw [hdelta]
  exact hstab k (k + 1) hk (Nat.le_succ k)

end PostTaoBridge.Tao2022InterfaceBridge

/- APAF Bioinformatics | Tao2022InterfaceBridge.lean | Approved | 2026-12-07 -/
