/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.Tao2022InterfaceBridge
import PostTaoBridge.OddCFixedFloorCheckpointCore
import PostTaoBridge.OddCLogAveragingPassOptBase
import PostTaoBridge.OddCProjectiveRenewalDecayCore

/-!
# Odd-`c` `Tao2022` Unshortcut Interface & Projective Renewal Consistency (`PT #272`)

Universal odd-`c` (`c : ℕ`, `c % 2 = 1`, and `c : ℤ`, `c % 3 ≠ 0`) lift of
`PostTaoBridge.Tao2022InterfaceBridge`, reusing `harmonicReal`, `logNorm`, `collatzShortcutC`,
`collatzOrbitMinC`, `collatzExceptionalSetC`, `collatzExceptionalSetC_natCast_eq`,
`marginal3_intertwines_syracuseRenewalOp`, `syracuseRenewalOpC_pushforward`,
`stationarySyracuseMeasureC_mul`, `syracuseRenewalOpC_pow_eq_stationary_pi`,
`syracuseRenewalOpC_nonneg`, `syracuseRenewalOpC_sum_eq`, `projMod3Pow_mulOddC`,
`stationarySyracuseMeasure_one_vals`, and `syrOddStepC_five_trap_cycles_inv` with zero clones:

1. **`unshortcutCollatzC`, `unshortcutCollatzMinC`, `unshortcutCollatzMinC_eq_collatzOrbitMinC`:**
   For every odd `c : ℕ` and every `1 ≤ n`, the unshortcut orbit infimum under
   `n ↦ n / 2` (even) / `3 * n + c` (odd) coincides identically with `collatzOrbitMinC c n`.
2. **`harmonicReal_eq_logNorm_and_tao2022_log_density_bridge_odd_c`:**
   Exact identity `harmonicReal N = logNorm N` and universal odd-`c` reduction from `Tao2022`
   harmonic-density zero on `unshortcutCollatzMinC c` to `HasLogDensityZero` on both `#236`'s
   `OddCFixedFloorCheckpointCore.collatzExceptionalSetC c f` and `#229`'s
   `OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f`.
3. **`marginal3_intertwines_syracuseRenewalOpC` & `stationarySyracuseMeasureC_projective_consistency`:**
   For every `c : ℤ` with `c % 3 ≠ 0` and every `1 ≤ k`, `marginal3 (k + 1) k` intertwines
   `syracuseRenewalOpC c (k + 1)` with `syracuseRenewalOpC c k`, giving exact projective
   consistency `marginal3 (k + 1) k _ (stationarySyracuseMeasureC c (k + 1)) = stationarySyracuseMeasureC c k`
   and finite-horizon stabilisation `(syracuseRenewalOpC c k)^[s] δ₀ = stationarySyracuseMeasureC c k`
   for all `1 ≤ k ≤ s`.
4. **`tao2022_five_trap_and_sharpness_witness`:**
   Certifies `3x + 5` trap-cycle agreement `unshortcutCollatzMinC 5 x = collatzOrbitMinC 5 x = x`
   for `x ∈ {1, 19, 23}` (plus `unshortcutCollatzC 5 19 = 62`, `collatzShortcutC 5 19 = 31`),
   even-`c` sharpness `unshortcutCollatzMinC 2 3 = 3 ≠ 1 = collatzOrbitMinC 2 3`, and `c = 3`
   projective-collapse sharpness at `k = 1`.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCTao2022InterfaceAndProjectiveCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TaoSyracuseRenewalCore
open PostTaoBridge.Tao2022InterfaceBridge
open PostTaoBridge.FiniteCondEntropyCore
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCLogAveragingPassOptBase
open PostTaoBridge.OddCTwoThreeAdicResonanceDecouplingCore
open PostTaoBridge.OddCStationaryMomentsAndCheckpointCore
open PostTaoBridge.OddCProjectiveRenewalDecayCore

noncomputable section

/-! ## 1. Unshortcut vs Shortcut Odd-`c` Orbit Minimum (`c % 2 = 1`, `1 ≤ n`) -/

/-- Unshortcut odd-`c` Collatz step: `n / 2` if even, `3 * n + c` if odd. -/
def unshortcutCollatzC (c n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + c

/-- Unshortcut odd-`c` Collatz orbit infimum. -/
noncomputable def unshortcutCollatzMinC (c n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ t : ℕ, Nat.iterate (unshortcutCollatzC c) t n = m}

private lemma shortcut_step_as_unshortcutC {c : ℕ} (hc_odd : c % 2 = 1) (n : ℕ) :
    ∃ d : ℕ, Nat.iterate (unshortcutCollatzC c) d n = collatzShortcutC c n := by
  unfold collatzShortcutC
  by_cases hev : n % 2 = 0
  · exact ⟨1, by simp [unshortcutCollatzC, hev]⟩
  · have hev2 : (3 * n + c) % 2 = 0 := by omega
    refine ⟨2, ?_⟩
    simp [Function.iterate_succ_apply', unshortcutCollatzC, hev, hev2]

private lemma shortcut_iter_in_unshortcutC {c : ℕ} (hc_odd : c % 2 = 1) (t n : ℕ) :
    ∃ u : ℕ, Nat.iterate (unshortcutCollatzC c) u n = Nat.iterate (collatzShortcutC c) t n := by
  induction t generalizing n with
  | zero => exact ⟨0, rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨d, hd⟩ := shortcut_step_as_unshortcutC hc_odd n
    obtain ⟨u, hu⟩ := ih (collatzShortcutC c n)
    refine ⟨u + d, ?_⟩
    rw [Function.iterate_add_apply, hd, hu]

private lemma unshortcutC_iter_dichotomy {c : ℕ} (hc_odd : c % 2 = 1) (u : ℕ) (n : ℕ) :
    ∃ t : ℕ,
      Nat.iterate (unshortcutCollatzC c) u n = Nat.iterate (collatzShortcutC c) t n ∨
        (Nat.iterate (collatzShortcutC c) t n % 2 = 1 ∧
          Nat.iterate (unshortcutCollatzC c) u n = 3 * Nat.iterate (collatzShortcutC c) t n + c) := by
  induction u generalizing n with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ u ih =>
    rw [Function.iterate_succ_apply']
    rcases ih n with ⟨t, hcase | ⟨hodd, hcase⟩⟩
    · rw [hcase]
      by_cases hev : Nat.iterate (collatzShortcutC c) t n % 2 = 0
      · refine ⟨t + 1, Or.inl ?_⟩
        rw [Function.iterate_succ_apply']
        simp [unshortcutCollatzC, collatzShortcutC, hev]
      · refine ⟨t, Or.inr ⟨by omega, ?_⟩⟩
        simp [unshortcutCollatzC, hev]
    · rw [hcase]
      have hev3 : (3 * Nat.iterate (collatzShortcutC c) t n + c) % 2 = 0 := by omega
      have hnev : ¬ (Nat.iterate (collatzShortcutC c) t n % 2 = 0) := by omega
      refine ⟨t + 1, Or.inl ?_⟩
      rw [Function.iterate_succ_apply']
      simp [unshortcutCollatzC, collatzShortcutC, hev3, hnev]

/-- For every odd `c : ℕ` and every `1 ≤ n`, the unshortcut odd-`c` orbit minimum coincides
identically with `collatzOrbitMinC c n`. -/
theorem unshortcutCollatzMinC_eq_collatzOrbitMinC {c : ℕ} (hc_odd : c % 2 = 1) (n : ℕ)
    (_hn : 1 ≤ n) :
    unshortcutCollatzMinC c n = collatzOrbitMinC c n := by
  let S_un : Set ℕ := {m : ℕ | ∃ u : ℕ, Nat.iterate (unshortcutCollatzC c) u n = m}
  let S_sh : Set ℕ := Set.range (fun t : ℕ => Nat.iterate (collatzShortcutC c) t n)
  have hne_un : S_un.Nonempty := ⟨n, 0, rfl⟩
  have hne_sh : S_sh.Nonempty := ⟨n, 0, rfl⟩
  apply le_antisymm
  · obtain ⟨t₀, ht₀⟩ : sInf S_sh ∈ S_sh := Nat.sInf_mem hne_sh
    obtain ⟨u₀, hu₀⟩ := shortcut_iter_in_unshortcutC hc_odd t₀ n
    exact Nat.sInf_le ⟨u₀, hu₀.trans ht₀⟩
  · obtain ⟨u₀, hu₀⟩ : sInf S_un ∈ S_un := Nat.sInf_mem hne_un
    obtain ⟨t₀, hcase | ⟨_, hcase⟩⟩ := unshortcutC_iter_dichotomy hc_odd u₀ n
    · exact Nat.sInf_le ⟨t₀, hcase.symm.trans hu₀⟩
    · have hle1 : sInf S_sh ≤ Nat.iterate (collatzShortcutC c) t₀ n := Nat.sInf_le ⟨t₀, rfl⟩
      have hle2 : Nat.iterate (collatzShortcutC c) t₀ n ≤ sInf S_un := by omega
      exact le_trans hle1 hle2

/-! ## 2. Exact Odd-`c` `Tao2022` Harmonic-Density Bridge -/

/-- Exact identity `harmonicReal N = logNorm N` and odd-`c` reduction from `Tao2022`'s harmonic
density zero on `unshortcutCollatzMinC c` to `HasLogDensityZero` on both `#236` and `#229`
exceptional sets for every diverging `f : ℕ → ℝ`. -/
theorem harmonicReal_eq_logNorm_and_tao2022_log_density_bridge_odd_c {c : ℕ}
    (hc_odd : c % 2 = 1) :
    (∀ N : ℕ, harmonicReal N = logNorm N) ∧
    ((∀ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop Filter.atTop →
        Filter.Tendsto
          (fun N : ℕ =>
            logWeight {n : ℕ | ¬ ((unshortcutCollatzMinC c n : ℝ) < f n)} N / harmonicReal N)
          Filter.atTop (nhds 0)) →
      ∀ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop Filter.atTop →
        HasLogDensityZero (OddCFixedFloorCheckpointCore.collatzExceptionalSetC c f) ∧
        HasLogDensityZero (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f)) := by
  have hharm := harmonicReal_eq_logNorm_and_tao2022_log_density_bridge.1
  refine ⟨hharm, fun htao f hf => ?_⟩
  have hlog0 : HasLogDensityZero (OddCFixedFloorCheckpointCore.collatzExceptionalSetC c f) := by
    unfold HasLogDensityZero logDensityAt
    have hbd : ∀ N : ℕ,
        0 ≤ logWeight (OddCFixedFloorCheckpointCore.collatzExceptionalSetC c f) N / logNorm N ∧
          logWeight (OddCFixedFloorCheckpointCore.collatzExceptionalSetC c f) N / logNorm N ≤
            logWeight {n : ℕ | ¬ ((unshortcutCollatzMinC c n : ℝ) < f n)} N / harmonicReal N := by
      intro N
      have hnorm_nn : 0 ≤ logNorm N := Finset.sum_nonneg fun _ _ => by positivity
      refine ⟨div_nonneg (logWeight_nonneg _ N) hnorm_nn, ?_⟩
      rw [hharm N]
      refine div_le_div_of_nonneg_right ?_ hnorm_nn
      unfold logWeight
      refine Finset.sum_le_sum fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
      by_cases hmem : n ∈ OddCFixedFloorCheckpointCore.collatzExceptionalSetC c f
      · have hle : f n ≤ (unshortcutCollatzMinC c n : ℝ) := by
          have : ¬ ((unshortcutCollatzMinC c n : ℝ) < f n) := by
            rw [unshortcutCollatzMinC_eq_collatzOrbitMinC hc_odd n hn1]
            linarith [hmem.2]
          linarith
        simp [hmem, hle]
      · simp only [hmem, ↓reduceIte]; split_ifs <;> positivity
    exact squeeze_zero (fun N => (hbd N).1) (fun N => (hbd N).2) (htao f hf)
  exact ⟨hlog0, by rwa [collatzExceptionalSetC_natCast_eq c f]⟩

/-! ## 3. Odd-`c` Renewal Intertwining & Projective Consistency (`k + 1 → k`) -/

/-- For every `c : ℤ` with `c % 3 ≠ 0` and every `1 ≤ k`, `marginal3 (k + 1) k` intertwines
`syracuseRenewalOpC c (k + 1)` with `syracuseRenewalOpC c k`. -/
theorem marginal3_intertwines_syracuseRenewalOpC {c : ℤ} (hc : c % 3 ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (q : ZMod (3 ^ (k + 1)) → ℝ) :
    marginal3 (k + 1) k (Nat.le_succ k) (syracuseRenewalOpC c (k + 1) q) =
      syracuseRenewalOpC c k (marginal3 (k + 1) k (Nat.le_succ k) q) := by
  let ek1 := mulOddCEquiv c (k + 1) hc
  let ek := mulOddCEquiv c k hc
  let q₀ : ZMod (3 ^ (k + 1)) → ℝ := fun x => q (ek1 x)
  have hq_eq : q = fun x => q₀ (ek1.symm x) := funext fun x => by
    dsimp [q₀]; rw [ek1.apply_symm_apply]
  have hm_eq : ∀ (p : ZMod (3 ^ (k + 1)) → ℝ) (u : ZMod (3 ^ k)),
      marginal3 (k + 1) k (Nat.le_succ k) p (ek u) =
        marginal3 (k + 1) k (Nat.le_succ k) (fun x => p (ek1 x)) u := fun p u => by
    unfold marginal3
    rw [← Equiv.sum_comp ek1]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hproj : ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)) (ek1 x) =
        ek (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)) x) :=
      projMod3Pow_mulOddC c k (k + 1) (Nat.le_succ k) x
    simp only [hproj, ek.injective.eq_iff]
  funext z
  have hz : z = ek (ek.symm z) := (ek.apply_symm_apply z).symm
  rw [hz, hm_eq]
  have hlhs_fn : (fun x => syracuseRenewalOpC c (k + 1) q (ek1 x)) =
      syracuseRenewalOp (k + 1) q₀ := funext fun x => by
    rw [hq_eq]
    exact syracuseRenewalOpC_pushforward c (k + 1) hc q₀ x
  rw [hlhs_fn, marginal3_intertwines_syracuseRenewalOp hk q₀]
  have hrhs_m : marginal3 (k + 1) k (Nat.le_succ k) q =
      fun x => marginal3 (k + 1) k (Nat.le_succ k) q₀ (ek.symm x) := funext fun x => by
    have hx : x = ek (ek.symm x) := (ek.apply_symm_apply x).symm
    conv_lhs => rw [hx, hm_eq q (ek.symm x)]
  rw [hrhs_m]
  exact (syracuseRenewalOpC_pushforward c k hc (marginal3 (k + 1) k (Nat.le_succ k) q₀) (ek.symm z)).symm

private lemma marginal3_iter_syracuseRenewalOpC {c : ℤ} (hc : c % 3 ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (t : ℕ) (q : ZMod (3 ^ (k + 1)) → ℝ) :
    marginal3 (k + 1) k (Nat.le_succ k) ((syracuseRenewalOpC c (k + 1))^[t] q) =
      (syracuseRenewalOpC c k)^[t] (marginal3 (k + 1) k (Nat.le_succ k) q) := by
  induction t generalizing q with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih,
      marginal3_intertwines_syracuseRenewalOpC hc hk]

private lemma syracuseRenewalOpC_iter_prob {c : ℤ} (k t : ℕ) (p : ZMod (3 ^ k) → ℝ)
    (hp_nn : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1) :
    (∀ x, 0 ≤ (syracuseRenewalOpC c k)^[t] p x) ∧
      ∑ x, (syracuseRenewalOpC c k)^[t] p x = 1 := by
  induction t with
  | zero => exact ⟨hp_nn, hp_sum⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨syracuseRenewalOpC_nonneg c k _ ih.1,
      (syracuseRenewalOpC_sum_eq c k _).trans ih.2⟩

/-- Exact projective consistency of `stationarySyracuseMeasureC c` across `k + 1 → k` and
`s`-step stabilisation from Dirac `δ₀` for every `c : ℤ` with `c % 3 ≠ 0` and `1 ≤ k ≤ s`. -/
theorem stationarySyracuseMeasureC_projective_consistency {c : ℤ} (hc : c % 3 ≠ 0) :
    (∀ k : ℕ, 1 ≤ k →
      marginal3 (k + 1) k (Nat.le_succ k) (stationarySyracuseMeasureC c (k + 1)) =
        stationarySyracuseMeasureC c k) ∧
    (∀ k s : ℕ, 1 ≤ k → k ≤ s →
      (syracuseRenewalOpC c k)^[s] (fun x : ZMod (3 ^ k) => if x = 0 then 1 else 0) =
        stationarySyracuseMeasureC c k) := by
  have hstab : ∀ k s : ℕ, 1 ≤ k → k ≤ s →
      (syracuseRenewalOpC c k)^[s] (fun x : ZMod (3 ^ k) => if x = 0 then 1 else 0) =
        stationarySyracuseMeasureC c k := by
    intro k s hk hks
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hks
    rw [Function.iterate_add_apply]
    have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩
    have hd := syracuseRenewalOpC_iter_prob (c := c) k d
      (fun x : ZMod (3 ^ k) => if x = 0 then (1 : ℝ) else 0)
      (fun x => by split_ifs <;> norm_num) (by simp)
    exact syracuseRenewalOpC_pow_eq_stationary_pi hc hk _ hd.1 hd.2
  refine ⟨fun k hk => ?_, hstab⟩
  rw [← hstab (k + 1) (k + 1) (by omega) le_rfl, marginal3_iter_syracuseRenewalOpC hc hk (k + 1)]
  have hdelta : marginal3 (k + 1) k (Nat.le_succ k) (fun x => if x = 0 then 1 else 0) =
      (fun y : ZMod (3 ^ k) => if y = 0 then 1 else 0) := by
    funext y
    unfold marginal3
    have : NeZero (3 ^ (k + 1)) := ⟨pow_ne_zero (k + 1) (by decide)⟩
    have hsum : (∑ x : ZMod (3 ^ (k + 1)),
        if ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)) x = y then
          (if x = 0 then (1 : ℝ) else 0) else 0) =
        ∑ x : ZMod (3 ^ (k + 1)),
          if x = 0 then
            (if ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)) x = y
             then (1 : ℝ) else 0)
          else 0 := Finset.sum_congr rfl fun x _ => by by_cases hx : x = 0 <;> simp [hx]
    rw [hsum]; simp
    by_cases hy : (0 : ZMod (3 ^ k)) = y
    · subst hy; simp
    · simp [hy, Ne.symm hy]
  rw [hdelta]
  exact hstab k (k + 1) hk (Nat.le_succ k)

/-! ## 4. `3x + 5` Trap-Cycle Checks, Even-`c` / `c = 3` Sharpness, & Principal `#272` -/

private lemma collatzOrbitMinC_five_of_cycle {x P : ℕ} (hP : 1 ≤ P)
    (hper : Nat.iterate (collatzShortcutC 5) P x = x)
    (hmin : ∀ t < P, x ≤ Nat.iterate (collatzShortcutC 5) t x) :
    collatzOrbitMinC 5 x = x := by
  have hall : ∀ t : ℕ, x ≤ Nat.iterate (collatzShortcutC 5) t x := fun t => by
    have hdiv : ∀ q : ℕ, Nat.iterate (collatzShortcutC 5) (P * q) x = x := fun q => by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hper, ih]
    rw [show t = t % P + P * (t / P) from (Nat.mod_add_div t P).symm,
      Function.iterate_add_apply, hdiv]
    exact hmin (t % P) (Nat.mod_lt t hP)
  apply le_antisymm
  · exact Nat.sInf_le ⟨0, rfl⟩
  · exact le_csInf ⟨x, 0, rfl⟩ (by rintro _ ⟨t, rfl⟩; exact hall t)

/-- Certified `3x + 5` trap-cycle compatibility (`{1, 19, 23}`), even-`c` mismatch sharpness
(`unshortcutCollatzMinC 2 3 = 3 ≠ 1 = collatzOrbitMinC 2 3`), and `c = 3` projective-collapse
sharpness at `k = 1`. -/
theorem tao2022_five_trap_and_sharpness_witness :
    ((unshortcutCollatzMinC 5 1 = 1 ∧ collatzOrbitMinC 5 1 = 1) ∧
      (unshortcutCollatzMinC 5 19 = 19 ∧ collatzOrbitMinC 5 19 = 19) ∧
      (unshortcutCollatzMinC 5 23 = 23 ∧ collatzOrbitMinC 5 23 = 23) ∧
      unshortcutCollatzC 5 19 = 62 ∧ collatzShortcutC 5 19 = 31) ∧
    (unshortcutCollatzMinC 2 3 = 3 ∧ collatzOrbitMinC 2 3 = 1 ∧
      unshortcutCollatzMinC 2 3 ≠ collatzOrbitMinC 2 3) ∧
    (marginal3 2 1 (Nat.le_succ 1)
        (pushLaw (stationarySyracuseMeasure 2) (fun z => (3 : ZMod (3 ^ 2)) * z)) 0 = 1 ∧
      stationarySyracuseMeasure 1 0 = 0 ∧
      marginal3 2 1 (Nat.le_succ 1)
        (pushLaw (stationarySyracuseMeasure 2) (fun z => (3 : ZMod (3 ^ 2)) * z)) ≠
        stationarySyracuseMeasure 1) := by
  have hm1 : collatzOrbitMinC 5 1 = 1 :=
    collatzOrbitMinC_five_of_cycle (P := 3) (by decide) (by decide)
      (fun t ht => by interval_cases t <;> decide)
  have hm19 : collatzOrbitMinC 5 19 = 19 :=
    collatzOrbitMinC_five_of_cycle (P := 5) (by decide) (by decide)
      (fun t ht => by interval_cases t <;> decide)
  have hm23 : collatzOrbitMinC 5 23 = 23 :=
    collatzOrbitMinC_five_of_cycle (P := 5) (by decide) (by decide)
      (fun t ht => by interval_cases t <;> decide)
  have hu1 : unshortcutCollatzMinC 5 1 = 1 :=
    (unshortcutCollatzMinC_eq_collatzOrbitMinC (by decide) 1 (by decide)).trans hm1
  have hu19 : unshortcutCollatzMinC 5 19 = 19 :=
    (unshortcutCollatzMinC_eq_collatzOrbitMinC (by decide) 19 (by decide)).trans hm19
  have hu23 : unshortcutCollatzMinC 5 23 = 23 :=
    (unshortcutCollatzMinC_eq_collatzOrbitMinC (by decide) 23 (by decide)).trans hm23
  have hc2_un_ge : ∀ t : ℕ, 3 ≤ Nat.iterate (unshortcutCollatzC 2) t 3 ∧
      Nat.iterate (unshortcutCollatzC 2) t 3 % 2 = 1 := fun t => by
    induction t with
    | zero => exact ⟨le_rfl, rfl⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with ⟨h3, hodd⟩
      set m := Nat.iterate (unshortcutCollatzC 2) t 3
      have hstep : unshortcutCollatzC 2 m = 3 * m + 2 := by
        unfold unshortcutCollatzC
        simp [show ¬ (m % 2 = 0) by omega]
      rw [hstep]
      omega
  have hc2_un : unshortcutCollatzMinC 2 3 = 3 :=
    le_antisymm (Nat.sInf_le ⟨0, rfl⟩)
      (le_csInf ⟨3, 0, rfl⟩ (by rintro _ ⟨t, rfl⟩; exact (hc2_un_ge t).1))
  have hc2_sh : collatzOrbitMinC 2 3 = 1 :=
    le_antisymm (Nat.sInf_le ⟨5, by decide⟩)
      (le_csInf ⟨3, 0, rfl⟩ (by rintro _ ⟨t, rfl⟩; exact collatzShortcutC_iterate_pos 2 t (by decide)))
  have hpush3 : marginal3 2 1 (Nat.le_succ 1)
      (pushLaw (stationarySyracuseMeasure 2) (fun z : ZMod (3 ^ 2) => (3 : ZMod (3 ^ 2)) * z)) 0 = 1 := by
    unfold marginal3 pushLaw
    have hzero : ∀ z : ZMod (3 ^ 2),
        ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ 1)) (ZMod (3 ^ 1)) ((3 : ZMod (3 ^ 2)) * z) = 0 := by
      intro z
      simp only [map_mul, map_ofNat]
      have h30 : (3 : ZMod (3 ^ 1)) = 0 := by decide
      rw [h30, zero_mul]
    have hfull : ∀ x : ZMod (3 ^ 2),
        (if ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ 1)) (ZMod (3 ^ 1)) x = 0 then
          ∑ a : ZMod (3 ^ 2), if (3 : ZMod (3 ^ 2)) * a = x
            then stationarySyracuseMeasure 2 a else 0
         else 0) =
        ∑ a : ZMod (3 ^ 2), if (3 : ZMod (3 ^ 2)) * a = x
          then stationarySyracuseMeasure 2 a else 0 := fun x => by
      split_ifs with hx
      · rfl
      · symm
        refine Finset.sum_eq_zero fun a _ => ?_
        split_ifs with heq
        · exfalso; exact hx (heq ▸ hzero a)
        · rfl
    have hmain :
        (∑ x : ZMod (3 ^ 2),
          if ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ 1)) (ZMod (3 ^ 1)) x = 0 then
            ∑ a : ZMod (3 ^ 2), if (3 : ZMod (3 ^ 2)) * a = x
              then stationarySyracuseMeasure 2 a else 0
          else 0) = 1 := by
      rw [Finset.sum_congr rfl fun x _ => hfull x, Finset.sum_comm]
      have hcol : ∀ a : ZMod (3 ^ 2),
          (∑ x : ZMod (3 ^ 2), if (3 : ZMod (3 ^ 2)) * a = x
            then stationarySyracuseMeasure 2 a else 0) = stationarySyracuseMeasure 2 a := fun a => by
        rw [Finset.sum_eq_single ((3 : ZMod (3 ^ 2)) * a)
          (fun x _ hx => by split_ifs with h <;> [exact absurd h.symm hx; rfl])
          (fun h => absurd (Finset.mem_univ _) h)]
        split_ifs with h
        · rfl
        · exact absurd rfl h
      rw [Finset.sum_congr rfl fun a _ => hcol a]
      exact (stationarySyracuseMeasure_prob 2).2
    rw [← hmain]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · exact Finset.sum_congr rfl fun a _ => by split_ifs <;> rfl
    · rfl
  have hpi10 : stationarySyracuseMeasure 1 0 = 0 := stationarySyracuseMeasure_one_vals.1
  have hne3 : marginal3 2 1 (Nat.le_succ 1)
      (pushLaw (stationarySyracuseMeasure 2) (fun z => (3 : ZMod (3 ^ 2)) * z)) ≠
      stationarySyracuseMeasure 1 := fun heq => by
    have := congrFun heq 0
    rw [hpush3, hpi10] at this
    norm_num at this
  exact ⟨⟨⟨hu1, hm1⟩, ⟨hu19, hm19⟩, ⟨hu23, hm23⟩, by decide, by decide⟩,
    ⟨hc2_un, hc2_sh, by rw [hc2_un, hc2_sh]; decide⟩,
    ⟨hpush3, hpi10, hne3⟩⟩

/-- **PT `#272` (`odd_c_tao2022_interface_and_projective_consistency_core`):**
Universal odd-`c` (`c % 2 = 1` / `c % 3 ≠ 0`) lift of `Tao2022InterfaceBridge`, bundling exact
unshortcut-to-shortcut orbit-minimum equality, the `Tao2022` harmonic-density-to-`HasLogDensityZero`
bridge across both `#236` and `#229`, `marginal3` intertwining with `syracuseRenewalOpC`,
projective consistency and `s`-step stabilisation of `stationarySyracuseMeasureC`, `3x + 5`
trap-cycle checks (`{1, 19, 23}`), even-`c` and `c = 3` sharpness witnesses, and
`collatz_conjecture_closed = false`. -/
theorem odd_c_tao2022_interface_and_projective_consistency_core :
    (∀ c n : ℕ, c % 2 = 1 → 1 ≤ n → unshortcutCollatzMinC c n = collatzOrbitMinC c n) ∧
    (∀ c : ℕ, c % 2 = 1 →
      (∀ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop Filter.atTop →
        Filter.Tendsto
          (fun N : ℕ =>
            logWeight {n : ℕ | ¬ ((unshortcutCollatzMinC c n : ℝ) < f n)} N / harmonicReal N)
          Filter.atTop (nhds 0)) →
      ∀ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop Filter.atTop →
        HasLogDensityZero (OddCFixedFloorCheckpointCore.collatzExceptionalSetC c f) ∧
        HasLogDensityZero (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f)) ∧
    (∀ (c : ℤ), c % 3 ≠ 0 → ∀ (k : ℕ), 1 ≤ k →
      (∀ q : ZMod (3 ^ (k + 1)) → ℝ,
        marginal3 (k + 1) k (Nat.le_succ k) (syracuseRenewalOpC c (k + 1) q) =
          syracuseRenewalOpC c k (marginal3 (k + 1) k (Nat.le_succ k) q)) ∧
      marginal3 (k + 1) k (Nat.le_succ k) (stationarySyracuseMeasureC c (k + 1)) =
        stationarySyracuseMeasureC c k ∧
      (∀ s : ℕ, k ≤ s →
        (syracuseRenewalOpC c k)^[s] (fun x : ZMod (3 ^ k) => if x = 0 then 1 else 0) =
          stationarySyracuseMeasureC c k)) ∧
    (unshortcutCollatzMinC 5 1 = 1 ∧ unshortcutCollatzMinC 5 19 = 19 ∧
      unshortcutCollatzMinC 5 23 = 23 ∧
      unshortcutCollatzMinC 2 3 ≠ collatzOrbitMinC 2 3 ∧
      marginal3 2 1 (Nat.le_succ 1)
        (pushLaw (stationarySyracuseMeasure 2) (fun z => (3 : ZMod (3 ^ 2)) * z)) ≠
        stationarySyracuseMeasure 1) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun _ n hc hn => unshortcutCollatzMinC_eq_collatzOrbitMinC hc n hn,
   fun _ hc => (harmonicReal_eq_logNorm_and_tao2022_log_density_bridge_odd_c hc).2,
   fun _ hc k hk =>
     ⟨marginal3_intertwines_syracuseRenewalOpC hc hk,
      (stationarySyracuseMeasureC_projective_consistency hc).1 k hk,
      fun s hks => (stationarySyracuseMeasureC_projective_consistency hc).2 k s hk hks⟩,
   ⟨tao2022_five_trap_and_sharpness_witness.1.1.1,
    tao2022_five_trap_and_sharpness_witness.1.2.1.1,
    tao2022_five_trap_and_sharpness_witness.1.2.2.1.1,
    tao2022_five_trap_and_sharpness_witness.2.1.2.2,
    tao2022_five_trap_and_sharpness_witness.2.2.2.2⟩,
   ⟨false, rfl⟩⟩

end

end PostTaoBridge.OddCTao2022InterfaceAndProjectiveCore

/- APAF Bioinformatics | OddCTao2022InterfaceAndProjectiveCore.lean | Approved | 2026-12-26 -/
