/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.OrderOfElement
import PostTaoBridge.OddCUniversalPAndLogDensityBase

/-!
# Odd-`p ≥ 5` Mod-`ord_p(2)` Full-Basin Decay & Intrinsic-Horizon Density (`PT #313` Core)

Completes `PT #313` on top of `OddCUniversalPAndLogDensityBase`, with zero `PT #298` imports,
zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`, zero `Lean.ofReduceBool`, and
zero `maxHeartbeats` overrides:

1. **Mod-`ord_p(2)` stars-and-bars bounded-step full-basin decay**
   (`all_odd_p_bounded_step_full_basin_upper_bound`), sharp `p = 3` phase transition
   (`alphaSharpP 3 = 1`), and monotonic envelope `deltaMonoP p → 1/3`.
2. **Intrinsic horizon `k(x) = Nat.log 2 x / 3`** (`S3DropSet`, `SpEscSet`, `SpEscStarSet`,
   `SpAvoidSet`): convergent reciprocal sums, `O(1 / log(N + 1))` Tao logarithmic density,
   all-`σ ∈ [0, 1)` density-`1` limits, and pointwise multi-prime ratio separation.
3. **Multi-prime witnesses** (`p ∈ {3, 5, 7, 11, 13}`, `c ∈ {1, 3, 5, 7}`) and principal
   bundle **`odd_c_universal_p_and_log_density_core`**.

**Scope limit:** Bounds forward trajectories over the finite intrinsic horizon
`k(x) = ⌊log_2 x / 3⌋` only. Does not rule out zero-density divergent orbits or nontrivial
cycles of `3x + 1`, and does not close the Collatz conjecture or Wall 3 Q1.
-/

namespace PostTaoBridge.OddCUniversalPAndLogDensityCore

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCForwardLargeDeviationSlopeDichotomyCore
open PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityBase
open PostTaoBridge.OddCUniversalPAndLogDensityBase

/-! ## 1. Universal Mod-`ord_p(2)` Stars-and-Bars Bounded-Step Full-Basin Decay -/

/-- Binary bit-length ceiling `mP p = Nat.log 2 p + 1` satisfying `p + 1 ≤ 2^(mP p)`. -/
def mP (p : ℕ) : ℕ := Nat.log 2 p + 1

/-- Multiplicative order `dP p = orderOf (2 : ZMod p)`. -/
noncomputable def dP (p : ℕ) : ℕ := orderOf (2 : ZMod p)

/-- Sharp mod-`ord_p(2)` full-basin exponent `1/3 + (mP p + 2) / (3 * dP p)`. -/
noncomputable def alphaSharpP (p : ℕ) : ℝ :=
  1 / 3 + ((mP p + 2 : ℕ) : ℝ) / (3 * (dP p : ℝ))

/-- Monotonic decay-gap lower envelope `1/3 - 2 / (3 * mP p)`. -/
noncomputable def deltaMonoP (p : ℕ) : ℝ :=
  1 / 3 - 2 / (3 * (mP p : ℝ))

lemma mP_le_dP {p : ℕ} (hp_odd : p % 2 = 1) (hp3 : 3 ≤ p) :
    p + 1 ≤ 2 ^ mP p ∧ 1 ≤ dP p ∧ mP p ≤ dP p := by
  have : NeZero p := ⟨by omega⟩
  have hcop : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime 2 hcop
  have hd_eq : dP p = orderOf u := orderOf_units (y := u)
  have hd_pos : 1 ≤ dP p := hd_eq ▸ orderOf_pos u
  have hpow1 : (2 : ZMod p) ^ dP p = 1 := pow_orderOf_eq_one (2 : ZMod p)
  have hdvd : p ∣ 2 ^ dP p - 1 := by
    have h1 : ((2 ^ dP p - 1 : ℕ) : ZMod p) = 0 := by
      have hge1 : 1 ≤ 2 ^ dP p := Nat.one_le_pow _ 2 (by decide)
      rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow1, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ p).mp h1
  have h2d_gt1 : 1 < 2 ^ dP p := Nat.one_lt_pow (by omega) (by decide)
  have hp_le_2d : p + 1 ≤ 2 ^ dP p := by have := Nat.le_of_dvd (by omega) hdvd; omega
  have hlog_lt : Nat.log 2 p < dP p := by
    by_contra h
    have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : dP p ≤ Nat.log 2 p)
    have := Nat.pow_log_le_self 2 (by omega : p ≠ 0)
    omega
  exact ⟨Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide) p), hd_pos, by unfold mP; omega⟩

/-- Sharp `p = 3` phase transition (`alphaSharpP 3 = 1`) and monotonic envelope `deltaMonoP → 1/3`. -/
theorem alphaSharpP_phase_transition_and_monotonic_envelope :
    alphaSharpP 3 = 1 ∧
    (∀ p : ℕ, p % 2 = 1 → 5 ≤ p →
      alphaSharpP p ≤ 2 / 3 + 2 / (3 * (mP p : ℝ)) ∧
      1 / 9 ≤ deltaMonoP p ∧ deltaMonoP p ≤ 1 - alphaSharpP p) ∧
    Tendsto (fun n : ℕ => deltaMonoP (2 * n + 5)) atTop (nhds ((1 : ℝ) / 3)) := by
  have hd3 : dP 3 = 2 := orderOf_eq_prime (by decide) (by decide)
  have h3 : alphaSharpP 3 = 1 := by
    unfold alphaSharpP mP; rw [hd3, show Nat.log 2 3 = 1 by decide]; norm_num
  have hall : ∀ p : ℕ, p % 2 = 1 → 5 ≤ p →
      alphaSharpP p ≤ 2 / 3 + 2 / (3 * (mP p : ℝ)) ∧
      1 / 9 ≤ deltaMonoP p ∧ deltaMonoP p ≤ 1 - alphaSharpP p := fun p hp_odd hp5 => by
    obtain ⟨_, _, hmd⟩ := mP_le_dP hp_odd (by omega)
    have hm3 : 3 ≤ mP p := by
      unfold mP; have : 2 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 2 ≤ p)
      omega
    have hm_r : (3 : ℝ) ≤ (mP p : ℝ) := by exact_mod_cast hm3
    have hmd_r : (mP p : ℝ) ≤ (dP p : ℝ) := by exact_mod_cast hmd
    have hbound : alphaSharpP p ≤ 2 / 3 + 2 / (3 * (mP p : ℝ)) := by
      unfold alphaSharpP
      have h1 : ((mP p + 2 : ℕ) : ℝ) / (3 * (dP p : ℝ)) ≤
          ((mP p + 2 : ℕ) : ℝ) / (3 * (mP p : ℝ)) := by gcongr
      have h2 : ((mP p + 2 : ℕ) : ℝ) / (3 * (mP p : ℝ)) = 1 / 3 + 2 / (3 * (mP p : ℝ)) := by
        push_cast; field_simp [show (mP p : ℝ) ≠ 0 by linarith]
      linarith
    have hdm : 1 / 9 ≤ deltaMonoP p := by
      unfold deltaMonoP
      have : 2 / (3 * (mP p : ℝ)) ≤ 2 / 9 := by
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      linarith
    exact ⟨hbound, hdm, by unfold deltaMonoP; linarith⟩
  have ht : Tendsto (fun n : ℕ => deltaMonoP (2 * n + 5)) atTop (nhds ((1 : ℝ) / 3)) := by
    have hm_top : Tendsto (fun n : ℕ => (mP (2 * n + 5) : ℝ)) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun b => ⟨2 ^ Nat.ceil b, fun n hn => ?_⟩
      have hle : Nat.ceil b ≤ Nat.log 2 (2 * n + 5) := Nat.le_log_of_pow_le (by omega) (by omega)
      have hb : b ≤ (Nat.ceil b : ℝ) := Nat.le_ceil b
      have hm : (Nat.ceil b : ℝ) ≤ (mP (2 * n + 5) : ℝ) := by unfold mP; exact_mod_cast (by omega)
      linarith
    have hzero : Tendsto (fun n : ℕ => 2 / (3 * (mP (2 * n + 5) : ℝ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (hm_top.const_mul_atTop (by norm_num : (0 : ℝ) < 3))
    simpa [deltaMonoP] using tendsto_const_nhds.sub hzero
  exact ⟨h3, hall, ht⟩

private lemma backward_reconstruct_inj_mod_dP {p c t x x' : ℕ}
    (hp_odd : p % 2 = 1) (hp3 : 3 ≤ p) (hc_odd : c % 2 = 1) (hcop : Nat.Coprime p c)
    (hx_odd : x % 2 = 1) (hx'_odd : x' % 2 = 1)
    (hy : (syrOddStepP p c)^[t] x = (syrOddStepP p c)^[t] x')
    (hq : ∀ j : Fin t, (valVecP p c x t j - 1) / dP p = (valVecP p c x' t j - 1) / dP p) :
    x = x' := by
  induction t generalizing x x' with
  | zero => simpa using hy
  | succ t ih =>
    have hlast_y : syrOddStepP p c ((syrOddStepP p c)^[t] x) =
        syrOddStepP p c ((syrOddStepP p c)^[t] x') := by
      simpa [Function.iterate_succ_apply'] using hy
    set xt := (syrOddStepP p c)^[t] x
    set xt' := (syrOddStepP p c)^[t] x'
    have hxt_odd := syrOddStepP_iter_odd (k := t) hp_odd hc_odd hx_odd
    have hxt'_odd := syrOddStepP_iter_odd (k := t) hp_odd hc_odd hx'_odd
    obtain ⟨hv1, hm1, _⟩ := syrOddStepP_spec hp_odd hc_odd hxt_odd
    obtain ⟨hv1', hm1', _⟩ := syrOddStepP_spec hp_odd hc_odd hxt'_odd
    set v := padicValNat 2 (p * xt + c)
    set v' := padicValNat 2 (p * xt' + c)
    set y := syrOddStepP p c xt
    rw [← hlast_y] at hm1'
    have hcy : Nat.Coprime y p := Nat.Coprime.of_dvd_right (dvd_refl p) <| by
      refine Nat.coprime_of_dvd fun q hqp hqy hqp' => ?_
      have hqc : q ∣ c := (Nat.dvd_add_right (dvd_mul_of_dvd_left hqp' xt)).mp
        (hm1 ▸ dvd_mul_of_dvd_right hqy _)
      exact hqp.not_dvd_one (hcop ▸ Nat.dvd_gcd hqp' hqc)
    have : NeZero p := ⟨by omega⟩
    have hcop2 : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hmod_eq : (2 : ZMod p) ^ v * (y : ZMod p) = (2 : ZMod p) ^ v' * (y : ZMod p) := by
      have h1 : ((2 ^ v * y : ℕ) : ZMod p) = (c : ZMod p) := by rw [hm1]; simp
      have h2 : ((2 ^ v' * y : ℕ) : ZMod p) = (c : ZMod p) := by rw [hm1']; simp
      simpa using h1.trans h2.symm
    have hpow_eq : (2 : ZMod p) ^ v = (2 : ZMod p) ^ v' :=
      ((ZMod.isUnit_iff_coprime y p).mpr hcy).mul_right_cancel hmod_eq
    let u : (ZMod p)ˣ := ZMod.unitOfCoprime 2 hcop2
    have hu_pow : u ^ v = u ^ v' := Units.ext (by simpa [u] using hpow_eq)
    have hv_mod : v % dP p = v' % dP p := by
      have hd_eq : dP p = orderOf u := orderOf_units (y := u)
      exact (hd_eq ▸ pow_eq_pow_iff_modEq.mp hu_pow : v ≡ v' [MOD dP p])
    have hv_sub_mod : (v - 1) % dP p = (v' - 1) % dP p := by
      have hme : (v - 1) + 1 ≡ (v' - 1) + 1 [MOD dP p] := by
        change ((v - 1) + 1) % dP p = ((v' - 1) + 1) % dP p
        rw [show (v - 1) + 1 = v by omega, show (v' - 1) + 1 = v' by omega]; exact hv_mod
      exact Nat.ModEq.add_right_cancel' 1 hme
    have hv_q : (v - 1) / dP p = (v' - 1) / dP p := by
      simpa [valVecP, xt, xt', v, v'] using hq ⟨t, Nat.lt_succ_self t⟩
    have hv_eq : v = v' := by
      have h1 := Nat.div_add_mod (v - 1) (dP p)
      have h2 := Nat.div_add_mod (v' - 1) (dP p)
      rw [hv_q, hv_sub_mod] at h1; omega
    have hxt_eq : xt = xt' := by
      have : p * xt = p * xt' := by linarith [hm1, hm1', congrArg (fun m => 2 ^ m * y) hv_eq]
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    exact ih hx_odd hx'_odd hxt_eq fun j => by
      simpa [valVecP] using hq ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩

private lemma card_tuples_sum_le_two_pow (t Q : ℕ) :
    ((Fintype.piFinset (fun _ : Fin t => Finset.range (Q + 1))).filter
      (fun q => (∑ j : Fin t, q j) ≤ Q)).card ≤ 2 ^ (Q + t) := by
  let S := (Fintype.piFinset (fun _ : Fin t => Finset.range (Q + 1))).filter
    (fun q => (∑ j : Fin t, q j) ≤ Q)
  let psum (q : Fin t → ℕ) (i : Fin t) : ℕ := ∑ j : Fin t, if j ≤ i then q j else 0
  let Φ (q : Fin t → ℕ) : Finset ℕ := Finset.univ.image (fun i : Fin t => i.val + psum q i)
  have hmono : ∀ q : Fin t → ℕ, StrictMono (fun i : Fin t => i.val + psum q i) :=
    fun q a b hab => by
      have hsum : psum q a ≤ psum q b := Finset.sum_le_sum fun j _ => by
        by_cases h1 : j ≤ a
        · simp [h1, le_trans h1 hab.le]
        · simp [h1]
      exact Nat.add_lt_add_of_lt_of_le hab hsum
  have hsm_inj : ∀ {f g : Fin t → ℕ}, StrictMono f → StrictMono g →
      Finset.univ.image f = Finset.univ.image g → f = g := by
    intro f g hf hg himg
    have hstep : ∀ i : ℕ, (hi : i < t) → f ⟨i, hi⟩ = g ⟨i, hi⟩ := fun i => by
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ (⟨i, hi⟩ : Fin t)))
        obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (himg.symm ▸ Finset.mem_image_of_mem g (Finset.mem_univ (⟨i, hi⟩ : Fin t)))
        have ha_ge : i ≤ a.val := by
          by_contra hlt; push Not at hlt
          have h2 : f a < f ⟨i, hi⟩ := hf hlt
          rw [ih a.val hlt a.isLt, ha] at h2; exact lt_irrefl _ h2
        have hb_ge : i ≤ b.val := by
          by_contra hlt; push Not at hlt
          have h2 : g b < g ⟨i, hi⟩ := hg hlt
          rw [← ih b.val hlt b.isLt, hb] at h2; exact lt_irrefl _ h2
        exact le_antisymm (hb ▸ hf.monotone (show (⟨i, hi⟩ : Fin t) ≤ b from hb_ge))
          (ha ▸ hg.monotone (show (⟨i, hi⟩ : Fin t) ≤ a from ha_ge))
    funext ⟨i, hi⟩; exact hstep i hi
  have hsub : S.card ≤ (Finset.range (Q + t)).powerset.card := by
    refine Finset.card_le_card_of_injOn Φ (fun q hq => ?_) (fun q1 _ q2 _ heq => ?_)
    · simp only [S, Finset.mem_coe, Finset.mem_filter] at hq
      simp only [Φ, Finset.mem_coe, Finset.mem_powerset, Finset.subset_iff,
        Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
      rintro _ ⟨i, rfl⟩
      have hps : psum q i ≤ ∑ j : Fin t, q j :=
        Finset.sum_le_sum fun j _ => by split_ifs <;> omega
      omega
    · have hf := hsm_inj (hmono q1) (hmono q2) heq
      have hps : ∀ i : Fin t, psum q1 i = psum q2 i := fun i => by have := congrFun hf i; omega
      funext ⟨i, hi⟩
      cases i with
      | zero =>
        have hsing : ∀ q : Fin t → ℕ, psum q ⟨0, hi⟩ = q ⟨0, hi⟩ := fun q =>
          (Finset.sum_eq_single ⟨0, hi⟩
            (fun j _ hj => by
              have : ¬ j ≤ ⟨0, hi⟩ := fun h => hj (Fin.ext (Nat.eq_zero_of_le_zero h))
              simp [this])
            (by simp)).trans (by simp)
        simpa [hsing] using hps ⟨0, hi⟩
      | succ i' =>
        have hdiff : ∀ q : Fin t → ℕ,
            psum q ⟨i' + 1, hi⟩ = psum q ⟨i', Nat.lt_of_succ_lt hi⟩ + q ⟨i' + 1, hi⟩ := fun q => by
          have : ∀ j : Fin t, (if j ≤ ⟨i' + 1, hi⟩ then q j else 0) =
              (if j ≤ ⟨i', Nat.lt_of_succ_lt hi⟩ then q j else 0) +
                (if j = ⟨i' + 1, hi⟩ then q j else 0) := fun j => by
            by_cases hj1 : j = ⟨i' + 1, hi⟩
            · subst hj1; simp [Fin.le_def]
            · have : j ≤ ⟨i' + 1, hi⟩ ↔ j ≤ ⟨i', Nat.lt_of_succ_lt hi⟩ := by
                simp only [Fin.le_def]; have : j.val ≠ i' + 1 := fun h => hj1 (Fin.ext h); omega
              simp [hj1, this]
          unfold psum; simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]; simp
        have h1 := hps ⟨i' + 1, hi⟩
        rw [hdiff q1, hdiff q2, hps ⟨i', Nat.lt_of_succ_lt hi⟩] at h1; omega
  calc S.card ≤ (Finset.range (Q + t)).powerset.card := hsub
    _ = 2 ^ (Q + t) := by simp [Finset.card_powerset, Finset.card_range]

/-- Universal all-odd `p ≥ 5` bounded-step full-basin decay via mod-`ord_p(2)` stars-and-bars. -/
theorem all_odd_p_bounded_step_full_basin_upper_bound {p c B N : ℕ}
    (hp_odd : p % 2 = 1) (hp5 : 5 ≤ p) (hc_odd : c % 2 = 1) (_hc_pos : 1 ≤ c)
    (hcop : Nat.Coprime p c) (_hB : 1 ≤ B) (hN : 16 ≤ N) :
    let k := Nat.log 2 N / 3
    (((Finset.Icc 1 N).filter (fun x : ℕ => x % 2 = 1 ∧
        ∃ t ≤ k, (syrOddStepP p c)^[t] x ≤ B)).card : ℝ) ≤
      (max B c : ℝ) * ((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ alphaSharpP p := by
  intro k
  set B' := max B c
  set L := Nat.log 2 N
  obtain ⟨hp_le_m, hd_pos, _⟩ := mP_le_dP hp_odd (by omega)
  let Qfun (t : ℕ) : ℕ := (L + (mP p - 1) * t) / dP p
  let Yset := (Finset.Icc 1 B').filter (fun y => y % 2 = 1)
  have hYcard : Yset.card ≤ B' := by
    have := Finset.card_filter_le (Finset.Icc 1 B') (fun y => y % 2 = 1)
    simpa [Nat.card_Icc] using this
  let fibre (t y : ℕ) := (Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧
    (syrOddStepP p c)^[t] x = y ∧ (∀ j < t, B' < (syrOddStepP p c)^[j] x))
  have hsub : (Finset.Icc 1 N).filter (fun x : ℕ => x % 2 = 1 ∧ ∃ t ≤ k, (syrOddStepP p c)^[t] x ≤ B) ⊆
      (Finset.range (k + 1)).biUnion (fun t => Yset.biUnion (fun y => fibre t y)) := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    have hex : ∃ t, t ≤ k ∧ (syrOddStepP p c)^[t] x ≤ B' := by
      obtain ⟨t, htk, htB⟩ := hx.2.2; exact ⟨t, htk, le_trans htB (le_max_left _ _)⟩
    let t0 := Nat.find hex
    obtain ⟨ht0k, ht0B⟩ := Nat.find_spec hex
    have hmin : ∀ j < t0, B' < (syrOddStepP p c)^[j] x := fun j hj => by
      by_contra hle; exact Nat.find_min hex hj ⟨le_trans (le_of_lt hj) ht0k, by omega⟩
    have hy_odd := syrOddStepP_iter_odd (k := t0) hp_odd hc_odd hx.2.1
    simp only [Finset.mem_biUnion, Finset.mem_range, Yset, fibre, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨t0, Nat.lt_succ_of_le ht0k, (syrOddStepP p c)^[t0] x, ⟨⟨by omega, ht0B⟩, hy_odd⟩,
      hx.1, hx.2.1, rfl, hmin⟩
  have hfibre_le : ∀ t ∈ Finset.range (k + 1), ∀ y ∈ Yset,
      (fibre t y).card ≤ 2 ^ (Qfun t + t) := fun t _ht y _hy => by
    let Q := Qfun t
    let Tset := (Fintype.piFinset (fun _ : Fin t => Finset.range (Q + 1))).filter
      (fun q => (∑ j : Fin t, q j) ≤ Q)
    have hq_sum_le : ∀ x ∈ fibre t y, (∑ j : Fin t, (valVecP p c x t j - 1) / dP p) ≤ Q :=
      fun x hx => by
        simp only [fibre, Finset.mem_filter, Finset.mem_Icc] at hx
        have hstep_le : ∀ m ≤ t, 2 ^ syrValSumP p c x m * (syrOddStepP p c)^[m] x ≤
            2 ^ (mP p * m) * x := fun m hm => by
          induction m with
          | zero => simp [syrValSumP]
          | succ m ih =>
            have hxm_odd := syrOddStepP_iter_odd (k := m) hp_odd hc_odd hx.2.1
            have hxm_gt : c < (syrOddStepP p c)^[m] x :=
              lt_of_le_of_lt (le_max_right B c) (hx.2.2.2 m (by omega))
            have hm1 := (syrOddStepP_spec hp_odd hc_odd hxm_odd).2.1
            have hle1 : 2 ^ padicValNat 2 (p * (syrOddStepP p c)^[m] x + c) *
                syrOddStepP p c ((syrOddStepP p c)^[m] x) ≤
                2 ^ mP p * (syrOddStepP p c)^[m] x := by
              rw [hm1]
              exact le_trans (by nlinarith) (Nat.mul_le_mul_right _ hp_le_m)
            rw [syrValSumP_succ_right, pow_add, Function.iterate_succ_apply']
            calc 2 ^ syrValSumP p c x m *
                    2 ^ padicValNat 2 (p * (syrOddStepP p c)^[m] x + c) *
                    syrOddStepP p c ((syrOddStepP p c)^[m] x)
                = 2 ^ syrValSumP p c x m * (2 ^ padicValNat 2 (p * (syrOddStepP p c)^[m] x + c) *
                    syrOddStepP p c ((syrOddStepP p c)^[m] x)) := by ring
              _ ≤ 2 ^ syrValSumP p c x m * (2 ^ mP p * (syrOddStepP p c)^[m] x) :=
                    Nat.mul_le_mul_left _ hle1
              _ = 2 ^ mP p * (2 ^ syrValSumP p c x m * (syrOddStepP p c)^[m] x) := by ring
              _ ≤ 2 ^ mP p * (2 ^ (mP p * m) * x) := Nat.mul_le_mul_left _ (ih (by omega))
              _ = 2 ^ (mP p * (m + 1)) * x := by rw [← mul_assoc, ← pow_add]; congr 2; ring
        have hS_ub : syrValSumP p c x t ≤ mP p * t + L := by
          have hy1 : 1 ≤ (syrOddStepP p c)^[t] x := by
            have := syrOddStepP_iter_odd (k := t) hp_odd hc_odd hx.2.1; omega
          have h1 := le_trans (Nat.le_mul_of_pos_right _ hy1) (hstep_le t le_rfl)
          have h2 : 2 ^ (mP p * t) * x < 2 ^ (mP p * t + L + 1) := by
            rw [show mP p * t + L + 1 = mP p * t + (L + 1) by omega, pow_add]
            exact Nat.mul_lt_mul_of_pos_left
              (lt_of_le_of_lt hx.1.2 (Nat.lt_pow_succ_log_self (by decide) N)) (by positivity)
          have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 h2)
          omega
        have hq_lb : t + dP p * (∑ j : Fin t, (valVecP p c x t j - 1) / dP p) ≤ syrValSumP p c x t := by
          calc t + dP p * (∑ j : Fin t, (valVecP p c x t j - 1) / dP p)
              = (∑ _j : Fin t, (1 : ℕ)) + ∑ j : Fin t, dP p * ((valVecP p c x t j - 1) / dP p) := by simp [Finset.mul_sum]
            _ = ∑ j : Fin t, (1 + dP p * ((valVecP p c x t j - 1) / dP p)) := Finset.sum_add_distrib.symm
            _ ≤ ∑ j : Fin t, valVecP p c x t j := Finset.sum_le_sum fun j _ => by
                  have hv1 := (syrOddStepP_spec hp_odd hc_odd (syrOddStepP_iter_odd (k := j.val) hp_odd hc_odd hx.2.1)).1
                  have hdm := Nat.div_mul_le_self (valVecP p c x t j - 1) (dP p)
                  have := mul_comm (dP p) ((valVecP p c x t j - 1) / dP p)
                  change 1 ≤ valVecP p c x t j at hv1; omega
            _ = syrValSumP p c x t := (syrValSumP_eq_sum_valVec p c x t).symm
        have hmul : dP p * (∑ j : Fin t, (valVecP p c x t j - 1) / dP p) ≤
            L + (mP p - 1) * t := by
          have hm1 : 1 ≤ mP p := Nat.succ_le_succ (Nat.zero_le _)
          have hsub_t : (mP p - 1) * t + t = mP p * t := by
            rw [show (mP p - 1) * t + t = ((mP p - 1) + 1) * t by ring, Nat.sub_add_cancel hm1]
          omega
        exact (Nat.le_div_iff_mul_le hd_pos).mpr
          (by rw [mul_comm]; exact hmul)
    have hinj : (fibre t y).card ≤ Tset.card :=
      Finset.card_le_card_of_injOn (fun x j => (valVecP p c x t j - 1) / dP p)
        (fun x hx => by
          have hs := hq_sum_le x hx
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr ?_, hs⟩
          have hle := Finset.single_le_sum (f := fun j => (valVecP p c x t j - 1) / dP p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          dsimp only; omega)
        (fun x1 hx1 x2 hx2 heq => by
          simp only [fibre, Finset.mem_coe, Finset.mem_filter] at hx1 hx2
          exact backward_reconstruct_inj_mod_dP hp_odd (by omega) hc_odd hcop hx1.2.1 hx2.2.1
            (hx1.2.2.1.trans hx2.2.2.1.symm) (fun j => congrFun heq j))
    exact le_trans hinj (card_tuples_sum_le_two_pow t Q)
  have h2_le_N : ∀ t ∈ Finset.range (k + 1),
      ((2 ^ (Qfun t + t) : ℕ) : ℝ) ≤ (N : ℝ) ^ alphaSharpP p := fun t ht => by
    have htk : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have ht_ub : (t : ℝ) ≤ (L : ℝ) / 3 := by
      have : 3 * (t : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 3 * t ≤ L by omega)
      linarith
    have hQ_ub : (Qfun t : ℝ) ≤ ((L : ℝ) + ((mP p - 1 : ℕ) : ℝ) * (t : ℝ)) / (dP p : ℝ) := by
      have : (Qfun t * dP p : ℝ) ≤ ((L + (mP p - 1) * t : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (L + (mP p - 1) * t) (dP p)
      push_cast at this; exact (le_div_iff₀ (by exact_mod_cast hd_pos)).mpr this
    have hexp_le : ((Qfun t + t : ℕ) : ℝ) ≤ alphaSharpP p * (L : ℝ) := by
      have hdp : (0 : ℝ) < (dP p : ℝ) := by exact_mod_cast hd_pos
      have hm1 : ((mP p - 1 : ℕ) : ℝ) = (mP p : ℝ) - 1 := by
        rw [Nat.cast_sub (by unfold mP; omega), Nat.cast_one]
      have hal : alphaSharpP p = 1 / (dP p : ℝ) + ((mP p : ℝ) - 1 + (dP p : ℝ)) / (3 * (dP p : ℝ)) := by
        unfold alphaSharpP; push_cast; field_simp [hdp.ne']; ring
      have hcoef_nn : 0 ≤ ((mP p : ℝ) - 1 + (dP p : ℝ)) / (dP p : ℝ) := by
        have : (1 : ℝ) ≤ (mP p : ℝ) := by unfold mP; exact_mod_cast (by omega : 1 ≤ Nat.log 2 p + 1)
        exact div_nonneg (by linarith) hdp.le
      rw [Nat.cast_add, hal]
      have h1 : ((L : ℝ) + ((mP p - 1 : ℕ) : ℝ) * (t : ℝ)) / (dP p : ℝ) + (t : ℝ) =
          (L : ℝ) / (dP p : ℝ) + (((mP p : ℝ) - 1 + (dP p : ℝ)) / (dP p : ℝ)) * (t : ℝ) := by rw [hm1]; field_simp [hdp.ne']; ring
      have h2 := mul_le_mul_of_nonneg_left ht_ub hcoef_nn
      have h3 : (1 / (dP p : ℝ) + ((mP p : ℝ) - 1 + (dP p : ℝ)) / (3 * (dP p : ℝ))) * (L : ℝ) =
          (L : ℝ) / (dP p : ℝ) + (((mP p : ℝ) - 1 + (dP p : ℝ)) / (dP p : ℝ)) * ((L : ℝ) / 3) := by field_simp [hdp.ne']
      linarith
    have ha_nn : 0 ≤ alphaSharpP p := by unfold alphaSharpP; positivity
    have h2L : (2 : ℝ) ^ L ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    calc ((2 ^ (Qfun t + t) : ℕ) : ℝ) = (2 : ℝ) ^ ((Qfun t + t : ℕ) : ℝ) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ (alphaSharpP p * (L : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = ((2 : ℝ) ^ L) ^ alphaSharpP p := by
            rw [← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
      _ ≤ (N : ℝ) ^ alphaSharpP p := Real.rpow_le_rpow (by positivity) h2L ha_nn
  calc (((Finset.Icc 1 N).filter (fun x : ℕ => x % 2 = 1 ∧ ∃ t ≤ k, (syrOddStepP p c)^[t] x ≤ B)).card : ℝ)
      ≤ ∑ t ∈ Finset.range (k + 1), ∑ y ∈ Yset, ((fibre t y).card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hsub)
            (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
    _ ≤ ∑ t ∈ Finset.range (k + 1), ∑ _y ∈ Yset, (N : ℝ) ^ alphaSharpP p :=
          Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun y hy =>
            le_trans (by exact_mod_cast hfibre_le t ht y hy) (h2_le_N t ht)
    _ = (Yset.card : ℝ) * ((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ alphaSharpP p := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (max B c : ℝ) * ((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ alphaSharpP p := by
          have : (Yset.card : ℝ) ≤ (max B c : ℝ) := by exact_mod_cast hYcard
          gcongr

/-! ## 2. Intrinsic Horizon `k(x) = Nat.log 2 x / 3`, All-`σ` Density-1 & Ratio Separation -/

/-- Intrinsic per-integer horizon `k(x) = Nat.log 2 x / 3` (independent of any cutoff `N`). -/
def intrinsicK (x : ℕ) : ℕ := Nat.log 2 x / 3

def S3DropSet (c : ℕ) : Set ℕ :=
  {x : ℕ | (16 ≤ x ∧ x % 2 = 1) →
    ((syrOddStepP 3 c)^[intrinsicK x] x : ℝ) ≤
      2 * (x : ℝ) ^ ((19 : ℝ) / 20) + 6 * (c : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 40)}

def SpEscSet (p c : ℕ) : Set ℕ :=
  {x : ℕ | (16 ≤ x ∧ x % 2 = 1) →
    (2 / (p : ℝ)) * (x : ℝ) ^ (1 + epsEscP p) < ((syrOddStepP p c)^[intrinsicK x] x : ℝ)}

def SpEscStarSet (p c : ℕ) : Set ℕ :=
  {x : ℕ | (16 ≤ x ∧ x % 2 = 1) →
    (1 / (p : ℝ)) * (x : ℝ) ^ (1 + (Real.log (p : ℝ) / Real.log 2 - 3) / 3) <
      ((syrOddStepP p c)^[intrinsicK x] x : ℝ)}

def SpAvoidSet (p c B : ℕ) : Set ℕ :=
  {x : ℕ | (16 ≤ x ∧ x % 2 = 1) → ∀ t ≤ intrinsicK x, B < (syrOddStepP p c)^[t] x}

private lemma shell_log_eq_and_bounds {M x : ℕ} (hx : x ∈ Finset.Ico (2 ^ M) (2 ^ (M + 1))) :
    let NM := 2 ^ (M + 1) - 1
    Nat.log 2 x = M ∧ Nat.log 2 NM = M ∧ x ≤ NM ∧ NM ≤ 2 * x ∧ NM ≤ 2 * 2 ^ M := by
  have ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hx
  have h1 : 1 ≤ 2 ^ M := Nat.one_le_pow M 2 (by decide)
  have hNM_hi : 2 ^ (M + 1) - 1 < 2 ^ (M + 1) := by omega
  have hNM_lo : 2 ^ M ≤ 2 ^ (M + 1) - 1 := by rw [pow_succ]; omega
  refine ⟨Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hhi)) (Nat.le_log_of_pow_le (by decide) hlo),
    Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hNM_hi)) (Nat.le_log_of_pow_le (by decide) hNM_lo),
    by omega, by rw [pow_succ] at *; omega, by rw [pow_succ]; omega⟩

private lemma shell_nm_ge16 {M : ℕ} (hM : ¬ M < 4) : 16 ≤ 2 ^ (M + 1) - 1 := by
  have h1 : 2 ^ 4 ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ^ (M + 1) = 2 ^ M * 2 := pow_succ 2 M
  omega

private lemma shell_density_zero_of_lt4 {E : Set ℕ} {C0 C1 δ : ℝ} (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1)
    {M : ℕ} (hM : M < 4) (hsub : ∀ x ∈ E, 16 ≤ x) :
    dyadicShellDensity E M ≤ (C0 + C1 * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * δ) := by
  have hempty : dyadicShell E M = ∅ := by
    ext x; simp only [dyadicShell, Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]
    rintro ⟨⟨_, hhi⟩, hxE⟩
    have := hsub x hxE
    have : 2 ^ (M + 1) ≤ 16 := Nat.pow_le_pow_right (by omega) (by omega : M + 1 ≤ 4)
    omega
  unfold dyadicShellDensity; rw [hempty]; simp; positivity

private lemma rpow_two_mul_le {M : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ((2 ^ (M + 1) - 1 : ℕ) : ℝ) ^ α / (2 : ℝ) ^ M ≤ 2 * (2 : ℝ) ^ (-(M : ℝ) * (1 - α)) := by
  have hle : ((2 ^ (M + 1) - 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ M := by
    exact_mod_cast (show 2 ^ (M + 1) - 1 ≤ 2 * 2 ^ M by rw [pow_succ]; omega)
  have h1 : ((2 ^ (M + 1) - 1 : ℕ) : ℝ) ^ α ≤ (2 : ℝ) ^ α * ((2 : ℝ) ^ M) ^ α := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]; exact Real.rpow_le_rpow (by positivity) hle hα0
  have h2α : (2 : ℝ) ^ α ≤ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1
    simpa [Real.rpow_one] using h
  have hdiv : ((2 : ℝ) ^ M) ^ α / (2 : ℝ) ^ M = (2 : ℝ) ^ (-(M : ℝ) * (1 - α)) := by
    rw [← Real.rpow_natCast (2 : ℝ) M, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  calc ((2 ^ (M + 1) - 1 : ℕ) : ℝ) ^ α / (2 : ℝ) ^ M
      ≤ (2 * ((2 : ℝ) ^ M) ^ α) / (2 : ℝ) ^ M :=
        div_le_div_of_nonneg_right (le_trans h1 (mul_le_mul_of_nonneg_right h2α (by positivity))) (by positivity)
    _ = 2 * (((2 : ℝ) ^ M) ^ α / (2 : ℝ) ^ M) := mul_div_assoc _ _ _
    _ = 2 * (2 : ℝ) ^ (-(M : ℝ) * (1 - α)) := by rw [hdiv]

/-- Dyadic-shell decay bounds for all four intrinsic-horizon exception sets. -/
theorem intrinsic_horizon_shell_decay_bounds {p c B : ℕ}
    (hp_odd : p % 2 = 1) (hp5 : 5 ≤ p) (hc_odd : c % 2 = 1) (hc_pos : 1 ≤ c)
    (hcop : Nat.Coprime p c) (hB : 1 ≤ B) :
    (∀ M : ℕ, dyadicShellDensity (S3DropSet c)ᶜ M ≤ (6 + (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * (1 / 120))) ∧
    (∀ M : ℕ, dyadicShellDensity (SpEscSet p c)ᶜ M ≤ 4 * (2 : ℝ) ^ (-(M : ℝ) * (1 / 192))) ∧
    (9 ≤ p → ∀ M : ℕ, dyadicShellDensity (SpEscStarSet p c)ᶜ M ≤ 2 * (2 : ℝ) ^ (-(M : ℝ) * (1 / 13))) ∧
    (∀ M : ℕ, dyadicShellDensity (SpAvoidSet p c B)ᶜ M ≤
      (2 * (max B c : ℝ) + 2 * (max B c : ℝ) * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * (1 - alphaSharpP p))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M; by_cases hM : M < 4
    · simpa using shell_density_zero_of_lt4 (E := (S3DropSet c)ᶜ) (C0 := 6) (C1 := 1) (δ := 1 / 120)
        (by norm_num) (by norm_num) hM fun x hx => by by_contra h; exact hx fun ⟨h16, _⟩ => absurd h16 h
    · set NM := 2 ^ (M + 1) - 1
      have hNM16 : 16 ≤ NM := shell_nm_ge16 hM
      have hsub : dyadicShell (S3DropSet c)ᶜ M ⊆ (Finset.Icc 1 NM).filter (fun x : ℕ => x % 2 = 1 ∧
          2 * (x : ℝ) * (NM : ℝ) ^ (-(1 : ℝ) / 20) + 3 * (c : ℝ) * (NM : ℝ) ^ ((1 : ℝ) / 40) <
            ((syrOddStepP 3 c)^[Nat.log 2 NM / 3] x : ℝ)) := by
        intro x hx; simp only [dyadicShell, Finset.mem_filter, Set.mem_compl_iff, S3DropSet,
          Set.mem_ofPred_eq, not_imp, not_le] at hx ⊢
        obtain ⟨hlx, hlN, hxN, hN2x, _⟩ := shell_log_eq_and_bounds hx.1
        obtain ⟨⟨h16, hodd⟩, hgt⟩ := hx.2
        refine ⟨Finset.mem_Icc.mpr ⟨by omega, hxN⟩, hodd, ?_⟩
        have h1 : 2 * (x : ℝ) * (NM : ℝ) ^ (-(1 : ℝ) / 20) ≤ 2 * (x : ℝ) ^ ((19 : ℝ) / 20) := by
          have hp := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < x)
            (show (x : ℝ) ≤ (NM : ℝ) by exact_mod_cast hxN) (by norm_num : -(1 : ℝ) / 20 ≤ 0)
          have hxm : (x : ℝ) * (x : ℝ) ^ (-(1 : ℝ) / 20) = (x : ℝ) ^ ((19 : ℝ) / 20) := by
            have := (Real.rpow_add (by positivity : (0 : ℝ) < x) 1 (-(1 : ℝ) / 20)).symm
            rw [Real.rpow_one] at this
            simpa [show (1 : ℝ) + -(1 : ℝ) / 20 = 19 / 20 by norm_num] using this
          nlinarith
        have h2 : 3 * (c : ℝ) * (NM : ℝ) ^ ((1 : ℝ) / 40) ≤ 6 * (c : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 40) := by
          have hp : (NM : ℝ) ^ ((1 : ℝ) / 40) ≤ (2 : ℝ) ^ ((1 : ℝ) / 40) * (x : ℝ) ^ ((1 : ℝ) / 40) := by
            rw [← Real.mul_rpow (by norm_num) (by positivity)]
            exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN2x) (by norm_num)
          have h240 : (2 : ℝ) ^ ((1 : ℝ) / 40) ≤ 2 := by
            have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) / 40 ≤ 1)
            simpa [Real.rpow_one] using h
          nlinarith [show (0 : ℝ) ≤ (c : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 40) by positivity]
        rw [hlN]; rw [intrinsicK, hlx] at hgt; linarith
      have hb : ((dyadicShell (S3DropSet c)ᶜ M).card : ℝ) ≤
          3 * (NM : ℝ) ^ ((119 : ℝ) / 120) + ((Nat.log 2 NM / 3 : ℕ) : ℝ) * (NM : ℝ) ^ ((99 : ℝ) / 100) :=
        le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
          (three_x_c_forward_contraction_power_law hc_odd hNM16)
      have hlogM : Nat.log 2 NM = M := (shell_log_eq_and_bounds (M := M) (x := 2 ^ M) (Finset.mem_Ico.mpr ⟨le_rfl, by rw [pow_succ]; have := Nat.one_le_pow M 2 (by decide); omega⟩)).2.1
      have hkM : ((Nat.log 2 NM / 3 : ℕ) : ℝ) ≤ (M : ℝ) / 3 := by
        rw [hlogM]; have : (3 : ℝ) * ((M / 3 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 3 * (M / 3) ≤ M by omega)
        linarith
      have hpow99 : (NM : ℝ) ^ ((99 : ℝ) / 100) ≤ (NM : ℝ) ^ ((119 : ℝ) / 120) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ NM)) (by norm_num)
      have hdiv := rpow_two_mul_le (M := M) (α := (119 : ℝ) / 120) (by norm_num) (by norm_num)
      unfold dyadicShellDensity
      calc ((dyadicShell (S3DropSet c)ᶜ M).card : ℝ) / (2 : ℝ) ^ M
          ≤ ((3 + (M : ℝ) / 3) * (NM : ℝ) ^ ((119 : ℝ) / 120)) / (2 : ℝ) ^ M := by
              refine div_le_div_of_nonneg_right (le_trans hb ?_) (by positivity)
              nlinarith [show (0 : ℝ) ≤ (NM : ℝ) ^ ((119 : ℝ) / 120) by positivity]
        _ = (3 + (M : ℝ) / 3) * ((NM : ℝ) ^ ((119 : ℝ) / 120) / (2 : ℝ) ^ M) := mul_div_assoc _ _ _
        _ ≤ (3 + (M : ℝ) / 3) * (2 * (2 : ℝ) ^ (-(M : ℝ) * (1 - 119 / 120))) := by gcongr
        _ ≤ (6 + (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * (1 / 120)) := by
              rw [show (1 : ℝ) - 119 / 120 = 1 / 120 by norm_num]
              nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(M : ℝ) * (1 / 120)) by positivity]
  · intro M; by_cases hM : M < 4
    · simpa using shell_density_zero_of_lt4 (E := (SpEscSet p c)ᶜ) (C0 := 4) (C1 := 0) (δ := 1 / 192)
        (by norm_num) (by norm_num) hM fun x hx => by by_contra h; exact hx fun ⟨h16, _⟩ => absurd h16 h
    · set NM := 2 ^ (M + 1) - 1
      have hNM16 : 16 ≤ NM := shell_nm_ge16 hM
      have hsub : dyadicShell (SpEscSet p c)ᶜ M ⊆ (Finset.Icc 1 NM).filter (fun x : ℕ => x % 2 = 1 ∧
          ((syrOddStepP p c)^[Nat.log 2 NM / 3] x : ℝ) ≤ (2 / (p : ℝ)) * (x : ℝ) * (NM : ℝ) ^ epsEscP p) := by
        intro x hx; simp only [dyadicShell, Finset.mem_filter, Set.mem_compl_iff, SpEscSet,
          Set.mem_ofPred_eq, not_imp, not_lt] at hx ⊢
        obtain ⟨hlx, hlN, hxN, _, _⟩ := shell_log_eq_and_bounds hx.1
        obtain ⟨⟨h16, hodd⟩, hle⟩ := hx.2
        refine ⟨Finset.mem_Icc.mpr ⟨by omega, hxN⟩, hodd, ?_⟩
        rw [hlN]; rw [intrinsicK, hlx] at hle
        have hpos_eps := (epsEscP_pos_and_strictMono.1 p hp5).le
        have hsplit : (x : ℝ) ^ (1 + epsEscP p) = (x : ℝ) * (x : ℝ) ^ epsEscP p := by
          rw [Real.rpow_add (by positivity), Real.rpow_one]
        have hrp : (x : ℝ) ^ epsEscP p ≤ (NM : ℝ) ^ epsEscP p := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hxN) hpos_eps
        rw [hsplit] at hle; exact le_trans hle (by rw [mul_assoc]; gcongr)
      have hb : ((dyadicShell (SpEscSet p c)ᶜ M).card : ℝ) ≤ 2 * (NM : ℝ) ^ ((191 : ℝ) / 192) :=
        le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
          (all_odd_p_forward_escape_power_law hp_odd hp5 hc_odd hc_pos hNM16)
      have hdiv := rpow_two_mul_le (M := M) (α := (191 : ℝ) / 192) (by norm_num) (by norm_num)
      unfold dyadicShellDensity
      calc _ ≤ (2 * (NM : ℝ) ^ ((191 : ℝ) / 192)) / (2 : ℝ) ^ M :=
              div_le_div_of_nonneg_right hb (by positivity)
        _ = 2 * ((NM : ℝ) ^ ((191 : ℝ) / 192) / (2 : ℝ) ^ M) := mul_div_assoc _ _ _
        _ ≤ 2 * (2 * (2 : ℝ) ^ (-(M : ℝ) * (1 - 191 / 192))) := by gcongr
        _ = 4 * (2 : ℝ) ^ (-(M : ℝ) * (1 / 192)) := by norm_num; ring
  · intro hp9 M; by_cases hM : M < 4
    · simpa using shell_density_zero_of_lt4 (E := (SpEscStarSet p c)ᶜ) (C0 := 2) (C1 := 0) (δ := 1 / 13)
        (by norm_num) (by norm_num) hM fun x hx => by by_contra h; exact hx fun ⟨h16, _⟩ => absurd h16 h
    · set NM := 2 ^ (M + 1) - 1
      have hNM16 : 16 ≤ NM := shell_nm_ge16 hM
      have hsub : dyadicShell (SpEscStarSet p c)ᶜ M ⊆ (Finset.Icc 1 NM).filter (fun x : ℕ => x % 2 = 1 ∧
          ((syrOddStepP p c)^[Nat.log 2 NM / 3] x : ℝ) ≤
            (1 / (p : ℝ)) * (x : ℝ) * (NM : ℝ) ^ ((Real.log (p : ℝ) / Real.log 2 - 3) / 3)) := by
        intro x hx; simp only [dyadicShell, Finset.mem_filter, Set.mem_compl_iff, SpEscStarSet,
          Set.mem_ofPred_eq, not_imp, not_lt] at hx ⊢
        obtain ⟨hlx, hlN, hxN, _, _⟩ := shell_log_eq_and_bounds hx.1
        obtain ⟨⟨h16, hodd⟩, hle⟩ := hx.2
        refine ⟨Finset.mem_Icc.mpr ⟨by omega, hxN⟩, hodd, ?_⟩
        rw [hlN]; rw [intrinsicK, hlx] at hle
        have hexp_nn : 0 ≤ (Real.log (p : ℝ) / Real.log 2 - 3) / 3 := by
          have h8 : (3 : ℝ) * Real.log 2 = Real.log 8 := by
            rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
          have : (3 : ℝ) ≤ Real.log (p : ℝ) / Real.log 2 := (le_div_iff₀ (Real.log_pos (by norm_num))).mpr
            (by linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 8) (show (8 : ℝ) ≤ (p : ℝ) by exact_mod_cast (by omega : 8 ≤ p))])
          linarith
        have hsplit : (x : ℝ) ^ (1 + (Real.log (p : ℝ) / Real.log 2 - 3) / 3) = (x : ℝ) * (x : ℝ) ^ ((Real.log (p : ℝ) / Real.log 2 - 3) / 3) := by rw [Real.rpow_add (by positivity), Real.rpow_one]
        have hrp : (x : ℝ) ^ ((Real.log (p : ℝ) / Real.log 2 - 3) / 3) ≤ (NM : ℝ) ^ ((Real.log (p : ℝ) / Real.log 2 - 3) / 3) := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hxN) hexp_nn
        rw [hsplit] at hle; exact le_trans hle (by rw [mul_assoc]; gcongr)
      have hb : ((dyadicShell (SpEscStarSet p c)ᶜ M).card : ℝ) ≤ (NM : ℝ) ^ ((12 : ℝ) / 13) :=
        le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
          (all_odd_p_ge9_escape_fast_decay hp_odd hp9 hc_odd hc_pos hNM16)
      have hdiv := rpow_two_mul_le (M := M) (α := (12 : ℝ) / 13) (by norm_num) (by norm_num)
      unfold dyadicShellDensity
      simpa [show (1 : ℝ) - 12 / 13 = 1 / 13 by norm_num] using
        le_trans (div_le_div_of_nonneg_right hb (by positivity)) hdiv
  · intro M; by_cases hM : M < 4
    · exact shell_density_zero_of_lt4 (E := (SpAvoidSet p c B)ᶜ)
        (C0 := 2 * (max B c : ℝ)) (C1 := 2 * (max B c : ℝ)) (δ := 1 - alphaSharpP p)
        (by positivity) (by positivity) hM fun x hx => by by_contra h; exact hx fun ⟨h16, _⟩ => absurd h16 h
    · set NM := 2 ^ (M + 1) - 1
      have hNM16 : 16 ≤ NM := shell_nm_ge16 hM
      have hsub : dyadicShell (SpAvoidSet p c B)ᶜ M ⊆ (Finset.Icc 1 NM).filter (fun x : ℕ => x % 2 = 1 ∧
          ∃ t ≤ Nat.log 2 NM / 3, (syrOddStepP p c)^[t] x ≤ B) := by
        intro x hx; simp only [dyadicShell, Finset.mem_filter, Set.mem_compl_iff, SpAvoidSet,
          Set.mem_ofPred_eq, not_imp, not_forall, not_lt] at hx ⊢
        obtain ⟨hlx, hlN, hxN, _, _⟩ := shell_log_eq_and_bounds hx.1
        obtain ⟨⟨h16, hodd⟩, t, htk, htB⟩ := hx.2
        rw [hlN]; rw [intrinsicK, hlx] at htk
        exact ⟨Finset.mem_Icc.mpr ⟨by omega, hxN⟩, hodd, t, htk, htB⟩
      have hb : ((dyadicShell (SpAvoidSet p c B)ᶜ M).card : ℝ) ≤
          (max B c : ℝ) * ((Nat.log 2 NM / 3 + 1 : ℕ) : ℝ) * (NM : ℝ) ^ alphaSharpP p :=
        le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
          (all_odd_p_bounded_step_full_basin_upper_bound hp_odd hp5 hc_odd hc_pos hcop hB hNM16)
      have hlogM : Nat.log 2 NM = M := (shell_log_eq_and_bounds (M := M) (x := 2 ^ M) (Finset.mem_Ico.mpr ⟨le_rfl, by rw [pow_succ]; have := Nat.one_le_pow M 2 (by decide); omega⟩)).2.1
      have hk1_le : ((Nat.log 2 NM / 3 + 1 : ℕ) : ℝ) ≤ (M : ℝ) + 1 := by
        rw [hlogM]; exact_mod_cast (by omega : M / 3 + 1 ≤ M + 1)
      have hα := alphaSharpP_phase_transition_and_monotonic_envelope.2.1 p hp_odd hp5
      have hdiv := rpow_two_mul_le (M := M) (α := alphaSharpP p)
        (by unfold alphaSharpP; positivity) (by linarith [hα.2.1, hα.2.2])
      unfold dyadicShellDensity
      calc _ ≤ ((max B c : ℝ) * ((M : ℝ) + 1) * (NM : ℝ) ^ alphaSharpP p) / (2 : ℝ) ^ M := by
              refine div_le_div_of_nonneg_right (le_trans hb ?_) (by positivity); gcongr
        _ = (max B c : ℝ) * ((M : ℝ) + 1) * ((NM : ℝ) ^ alphaSharpP p / (2 : ℝ) ^ M) := mul_div_assoc _ _ _
        _ ≤ (max B c : ℝ) * ((M : ℝ) + 1) * (2 * (2 : ℝ) ^ (-(M : ℝ) * (1 - alphaSharpP p))) := by gcongr
        _ = (2 * (max B c : ℝ) + 2 * (max B c : ℝ) * (M : ℝ)) *
              (2 : ℝ) ^ (-(M : ℝ) * (1 - alphaSharpP p)) := by ring

/-- Pointwise multi-prime ratio separation on `S3DropSet c ∩ SpEscSet p c` (`x ≥ 36 c^2`). -/
theorem intrinsic_ratio_separation_pointwise {p c x : ℕ}
    (hp5 : 5 ≤ p) (hc_pos : 1 ≤ c) (hx_odd : x % 2 = 1) (hx_ge : 36 * c ^ 2 ≤ x)
    (h3 : x ∈ S3DropSet c) (hp : x ∈ SpEscSet p c) :
    (2 / (3 * (p : ℝ))) * (x : ℝ) ^ ((1 : ℝ) / 20 + epsEscP p) *
        ((syrOddStepP 3 c)^[intrinsicK x] x : ℝ) <
      ((syrOddStepP p c)^[intrinsicK x] x : ℝ) := by
  have hx16 : 16 ≤ x := by nlinarith
  have h3x := h3 ⟨hx16, hx_odd⟩
  have hpx := hp ⟨hx16, hx_odd⟩
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
  have h6c : 6 * (c : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 40) ≤ (x : ℝ) ^ ((19 : ℝ) / 20) := by
    have h1 : 6 * (c : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsq : (6 * (c : ℝ)) ^ 2 ≤ (x : ℝ) := by exact_mod_cast (by nlinarith : (6 * c) ^ 2 ≤ x)
      have h := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)] at h; norm_num at h; exact h
    have h2 : (x : ℝ) ^ ((1 : ℝ) / 2) ≤ (x : ℝ) ^ ((37 : ℝ) / 40) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ x)) (by norm_num)
    have h3m := mul_le_mul_of_nonneg_right (le_trans h1 h2) (by positivity : (0 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 40))
    rw [← Real.rpow_add hx_pos] at h3m; norm_num at h3m; exact h3m
  have h3bd : ((syrOddStepP 3 c)^[intrinsicK x] x : ℝ) ≤ 3 * (x : ℝ) ^ ((19 : ℝ) / 20) := by linarith
  have hfac_eq : (2 / (3 * (p : ℝ))) * (x : ℝ) ^ ((1 : ℝ) / 20 + epsEscP p) *
      (3 * (x : ℝ) ^ ((19 : ℝ) / 20)) = (2 / (p : ℝ)) * (x : ℝ) ^ (1 + epsEscP p) := by
    have : (x : ℝ) ^ ((1 : ℝ) / 20 + epsEscP p) * (x : ℝ) ^ ((19 : ℝ) / 20) =
        (x : ℝ) ^ (1 + epsEscP p) := by rw [← Real.rpow_add hx_pos]; congr 1; ring
    have hpne : (p : ℝ) ≠ 0 := by positivity
    calc _ = (2 / (p : ℝ)) * ((x : ℝ) ^ ((1 : ℝ) / 20 + epsEscP p) * (x : ℝ) ^ ((19 : ℝ) / 20)) := by field_simp [hpne]
      _ = _ := by rw [this]
  calc _ ≤ (2 / (3 * (p : ℝ))) * (x : ℝ) ^ ((1 : ℝ) / 20 + epsEscP p) *
            (3 * (x : ℝ) ^ ((19 : ℝ) / 20)) := by gcongr
    _ = (2 / (p : ℝ)) * (x : ℝ) ^ (1 + epsEscP p) := hfac_eq
    _ < ((syrOddStepP p c)^[intrinsicK x] x : ℝ) := hpx

/-- Convergent reciprocal sums, `O(1 / log(N + 1))` Tao log density, and all-`σ ∈ [0, 1)` density-`1`. -/
theorem intrinsic_horizon_all_sigma_density_one_and_reciprocal_sum {p c B : ℕ}
    (hp_odd : p % 2 = 1) (hp5 : 5 ≤ p) (hc_odd : c % 2 = 1) (hc_pos : 1 ≤ c)
    (hcop : Nat.Coprime p c) (hB : 1 ≤ B) :
    (∑' x : ℕ, if x ∈ (S3DropSet c)ᶜ then (x : ℝ)⁻¹ else 0) ≤ 59040 ∧
    (∑' x : ℕ, if x ∈ (SpEscSet p c)ᶜ then (x : ℝ)⁻¹ else 0) ≤ 1536 ∧
    (∑' x : ℕ, if x ∈ (SpAvoidSet p c B)ᶜ then (x : ℝ)⁻¹ else 0) ≤ 684 * (max B c : ℝ) ∧
    (∑' x : ℕ, if x ∈ (S3DropSet c)ᶜ ∪ (SpEscSet p c)ᶜ then (x : ℝ)⁻¹ else 0) ≤ 151296 ∧
    (∀ N : ℕ, 2 ≤ N →
      logDensityAt (SpEscSet p c)ᶜ N ≤ 1536 / Real.log ((N + 1 : ℕ) : ℝ) ∧
      logDensityAt (SpAvoidSet p c B)ᶜ N ≤
        (684 * (max B c : ℝ)) / Real.log ((N + 1 : ℕ) : ℝ)) ∧
    (∀ σ : ℝ, 0 ≤ σ → σ < 1 →
      Tendsto (fun N : ℕ => dirichletDensityAt (S3DropSet c) σ N) atTop (nhds 1) ∧
      Tendsto (fun N : ℕ => dirichletDensityAt (SpEscSet p c) σ N) atTop (nhds 1) ∧
      Tendsto (fun N : ℕ => dirichletDensityAt (SpAvoidSet p c B) σ N) atTop (nhds 1)) := by
  obtain ⟨h3, hp, _, hav⟩ := intrinsic_horizon_shell_decay_bounds hp_odd hp5 hc_odd hc_pos hcop hB
  have hd3 := dirichlet_and_reciprocal_sum_of_dyadic_shell_decay (C0 := 6) (C1 := 1) (δ := 1 / 120)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun M => by simpa using h3 M)
  have hdp := dirichlet_and_reciprocal_sum_of_dyadic_shell_decay (C0 := 4) (C1 := 0) (δ := 1 / 192)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun M => by simpa using hp M)
  have hα := alphaSharpP_phase_transition_and_monotonic_envelope.2.1 p hp_odd hp5
  have hav_19 : ∀ M : ℕ, dyadicShellDensity (SpAvoidSet p c B)ᶜ M ≤
      (2 * (max B c : ℝ) + 2 * (max B c : ℝ) * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * (1 / 9)) :=
    fun M => le_trans (hav M) (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [hα.2.1, hα.2.2])) (by positivity))
  have hdav := dirichlet_and_reciprocal_sum_of_dyadic_shell_decay
    (C0 := 2 * (max B c : ℝ)) (C1 := 2 * (max B c : ℝ)) (δ := 1 / 9)
    (by positivity) (by positivity) (by norm_num) (by norm_num) hav_19
  have hunion : ∀ M : ℕ, dyadicShellDensity ((S3DropSet c)ᶜ ∪ (SpEscSet p c)ᶜ) M ≤
      (10 + 1 * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * (1 / 192)) := fun M => by
    have hcard : (dyadicShell ((S3DropSet c)ᶜ ∪ (SpEscSet p c)ᶜ) M).card ≤
        (dyadicShell (S3DropSet c)ᶜ M).card + (dyadicShell (SpEscSet p c)ᶜ M).card := by
      refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
      intro x hx; simp only [dyadicShell, Finset.mem_filter, Set.mem_union, Finset.mem_union] at hx ⊢
      exact hx.2.imp (fun h => ⟨hx.1, h⟩) (fun h => ⟨hx.1, h⟩)
    have hle : dyadicShellDensity ((S3DropSet c)ᶜ ∪ (SpEscSet p c)ᶜ) M ≤
        dyadicShellDensity (S3DropSet c)ᶜ M + dyadicShellDensity (SpEscSet p c)ᶜ M := by
      unfold dyadicShellDensity; rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    have hm : (2 : ℝ) ^ (-(M : ℝ) * (1 / 120)) ≤ (2 : ℝ) ^ (-(M : ℝ) * (1 / 192)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    linarith [h3 M, hp M, mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 6 + (M : ℝ))]
  have hdu := dirichlet_and_reciprocal_sum_of_dyadic_shell_decay (C0 := 10) (C1 := 1) (δ := 1 / 192)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hunion
  have hc120 : (6 : ℝ) * (2 / ((1 : ℝ) / 120)) + 1 * (2 / ((1 : ℝ) / 120)) ^ 2 = 59040 := by norm_num
  have hc192 : (4 : ℝ) * (2 / ((1 : ℝ) / 192)) + 0 * (2 / ((1 : ℝ) / 192)) ^ 2 = 1536 := by norm_num
  have hcB : 2 * (max B c : ℝ) * (2 / ((1 : ℝ) / 9)) + 2 * (max B c : ℝ) * (2 / ((1 : ℝ) / 9)) ^ 2 = 684 * (max B c : ℝ) := by ring
  have hcU : (10 : ℝ) * (2 / ((1 : ℝ) / 192)) + 1 * (2 / ((1 : ℝ) / 192)) ^ 2 = 151296 := by norm_num
  refine ⟨le_trans (le_of_eq (tsum_congr fun x => by by_cases h : x ∈ (S3DropSet c)ᶜ <;> simp [h])) (hc120 ▸ hd3.2.1),
    le_trans (le_of_eq (tsum_congr fun x => by by_cases h : x ∈ (SpEscSet p c)ᶜ <;> simp [h])) (hc192 ▸ hdp.2.1),
    le_trans (le_of_eq (tsum_congr fun x => by by_cases h : x ∈ (SpAvoidSet p c B)ᶜ <;> simp [h])) (hcB ▸ hdav.2.1),
    le_trans (le_of_eq (tsum_congr fun x => by by_cases h : x ∈ (S3DropSet c)ᶜ ∪ (SpEscSet p c)ᶜ <;> simp [h])) (hcU ▸ hdu.2.1),
    fun N hN => ⟨by have h := hdp.2.2.1 N hN; rw [hc192] at h; simpa [Nat.cast_add, Nat.cast_one] using h,
      by have h := hdav.2.2.1 N hN; rw [hcB] at h; simpa [Nat.cast_add, Nat.cast_one] using h⟩,
    fun σ hσ0 hσ1 => ⟨by simpa using hd3.2.2.2 σ hσ0 hσ1, by simpa using hdp.2.2.2 σ hσ0 hσ1, by simpa using hdav.2.2.2 σ hσ0 hσ1⟩⟩

/-! ## 3. Multi-Prime Witnesses & Principal Bundle (`PT #313`) -/

private lemma exact_dP_eq {p d : ℕ} (hd : 1 ≤ d) (h1 : (2 : ZMod p) ^ d = 1)
    (hmin : ∀ k, 1 ≤ k → k < d → (2 : ZMod p) ^ k ≠ 1) : dP p = d := by
  have hdvd : dP p ∣ d := orderOf_dvd_of_pow_eq_one h1
  have hpos : 1 ≤ dP p := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hle : dP p ≤ d := Nat.le_of_dvd (by omega) hdvd
  by_contra hne
  exact hmin (dP p) hpos (lt_of_le_of_ne hle hne) (pow_orderOf_eq_one (2 : ZMod p))

/-- Multi-prime non-vacuity and foil witnesses across `p ∈ {3, 5, 7, 11, 13}`, `c ∈ {1, 3, 5, 7}`. -/
theorem pt313_multi_prime_nonvacuity_and_foil_witnesses :
    (dP 5 = 4 ∧ alphaSharpP 5 = 3 / 4 ∧ dP 7 = 3 ∧ alphaSharpP 7 = 8 / 9 ∧
      dP 11 = 10 ∧ alphaSharpP 11 = 8 / 15 ∧ dP 13 = 12 ∧ alphaSharpP 13 = 1 / 2) ∧
    (syrOddStepP 7 1 1 = 1 ∧ syrOddStepP 7 3 3 = 3 ∧ (syrOddStepP 7 5)^[2] 3 = 3 ∧
      syrOddStepP 11 5 1 = 1 ∧ (syrOddStepP 11 7)^[2] 13 = 13 ∧ syrOddStepP 13 3 1 = 1) ∧
    (∀ p : ℕ, p % 2 = 1 → ∀ x, syrOddStepP p p (p * x) = p * syrOddStepP p 1 x) := by
  have hd5 : dP 5 = 4 := exact_dP_eq (by decide) (by decide) (by decide)
  have hd7 : dP 7 = 3 := exact_dP_eq (by decide) (by decide) (by decide)
  have hd11 : dP 11 = 10 := exact_dP_eq (by decide) (by decide) (by decide)
  have hd13 : dP 13 = 12 := exact_dP_eq (by decide) (by decide) (by decide)
  have h75 : (syrOddStepP 7 5)^[2] 3 = 3 := by
    simp [Function.iterate_succ_apply,
      syrOddStepP_eq_of_factor (p := 7) (c := 5) (x := 3) (v := 1) (y := 13) (by decide) (by norm_num),
      syrOddStepP_eq_of_factor (p := 7) (c := 5) (x := 13) (v := 5) (y := 3) (by decide) (by norm_num)]
  have h117 : (syrOddStepP 11 7)^[2] 13 = 13 := by
    simp [Function.iterate_succ_apply,
      syrOddStepP_eq_of_factor (p := 11) (c := 7) (x := 13) (v := 1) (y := 75) (by decide) (by norm_num),
      syrOddStepP_eq_of_factor (p := 11) (c := 7) (x := 75) (v := 6) (y := 13) (by decide) (by norm_num)]
  refine ⟨⟨hd5, by unfold alphaSharpP mP; rw [hd5, show Nat.log 2 5 = 2 by decide]; norm_num,
      hd7, by unfold alphaSharpP mP; rw [hd7, show Nat.log 2 7 = 2 by decide]; norm_num,
      hd11, by unfold alphaSharpP mP; rw [hd11, show Nat.log 2 11 = 3 by decide]; norm_num,
      hd13, by unfold alphaSharpP mP; rw [hd13, show Nat.log 2 13 = 3 by decide]; norm_num⟩,
    ⟨syrOddStepP_eq_of_factor (v := 3) (by decide) (by norm_num),
      syrOddStepP_eq_of_factor (v := 3) (by decide) (by norm_num), h75,
      syrOddStepP_eq_of_factor (v := 4) (by decide) (by norm_num), h117,
      syrOddStepP_eq_of_factor (v := 4) (by decide) (by norm_num)⟩,
    fun p hp x => by simpa using syrOddStepP_scale_odd (p := p) (c := 1) (x := x) hp⟩

/-- Principal bundled `PT #313` theorem uniting universal odd-`p ≥ 5` forward escape,
`p ≥ 9` fast-decay escape, mod-`ord_p(2)` bounded-step full-basin decay, sharp `p = 3`
phase transition, and intrinsic-horizon convergent reciprocal sums and all-`σ ∈ [0, 1]`
density-`1` theorems. -/
theorem odd_c_universal_p_and_log_density_core :
    (∀ (p c N : ℕ), p % 2 = 1 → 5 ≤ p → c % 2 = 1 → 1 ≤ c → 16 ≤ N →
      let k := Nat.log 2 N / 3
      (((Finset.Icc 1 N).filter (fun x : ℕ => x % 2 = 1 ∧
          ((syrOddStepP p c)^[k] x : ℝ) ≤ (2 / (p : ℝ)) * (x : ℝ) * (N : ℝ) ^ epsEscP p)).card : ℝ) ≤
        2 * (N : ℝ) ^ ((191 : ℝ) / 192)) ∧
    (∀ (p c N : ℕ), p % 2 = 1 → 9 ≤ p → c % 2 = 1 → 1 ≤ c → 16 ≤ N →
      let k := Nat.log 2 N / 3
      (((Finset.Icc 1 N).filter (fun x : ℕ => x % 2 = 1 ∧
          ((syrOddStepP p c)^[k] x : ℝ) ≤
            (1 / (p : ℝ)) * (x : ℝ) * (N : ℝ) ^ ((Real.log (p : ℝ) / Real.log 2 - 3) / 3))).card : ℝ) ≤
        (N : ℝ) ^ ((12 : ℝ) / 13)) ∧
    (∀ (p c B N : ℕ), p % 2 = 1 → 5 ≤ p → c % 2 = 1 → 1 ≤ c → Nat.Coprime p c → 1 ≤ B → 16 ≤ N →
      let k := Nat.log 2 N / 3
      (((Finset.Icc 1 N).filter (fun x : ℕ => x % 2 = 1 ∧
          ∃ t ≤ k, (syrOddStepP p c)^[t] x ≤ B)).card : ℝ) ≤
        (max B c : ℝ) * ((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ alphaSharpP p) ∧
    (alphaSharpP 3 = 1 ∧
      Tendsto (fun n : ℕ => deltaMonoP (2 * n + 5)) atTop (nhds ((1 : ℝ) / 3))) ∧
    (∀ (p c B : ℕ), p % 2 = 1 → 5 ≤ p → c % 2 = 1 → 1 ≤ c → Nat.Coprime p c → 1 ≤ B →
      (∑' x : ℕ, if x ∈ (S3DropSet c)ᶜ then (x : ℝ)⁻¹ else 0) ≤ 59040 ∧
      (∑' x : ℕ, if x ∈ (SpEscSet p c)ᶜ then (x : ℝ)⁻¹ else 0) ≤ 1536 ∧
      (∑' x : ℕ, if x ∈ (SpAvoidSet p c B)ᶜ then (x : ℝ)⁻¹ else 0) ≤ 684 * (max B c : ℝ) ∧
      (∑' x : ℕ, if x ∈ (S3DropSet c)ᶜ ∪ (SpEscSet p c)ᶜ then (x : ℝ)⁻¹ else 0) ≤ 151296) :=
  ⟨fun _ _ _ hp hp5 hc hc1 hN => all_odd_p_forward_escape_power_law hp hp5 hc hc1 hN,
   fun _ _ _ hp hp9 hc hc1 hN => all_odd_p_ge9_escape_fast_decay hp hp9 hc hc1 hN,
   fun _ _ _ _ hp hp5 hc hc1 hcop hB hN =>
     all_odd_p_bounded_step_full_basin_upper_bound hp hp5 hc hc1 hcop hB hN,
   ⟨alphaSharpP_phase_transition_and_monotonic_envelope.1,
     alphaSharpP_phase_transition_and_monotonic_envelope.2.2⟩,
   fun _ _ _ hp hp5 hc hc1 hcop hB => by
     have h := intrinsic_horizon_all_sigma_density_one_and_reciprocal_sum hp hp5 hc hc1 hcop hB
     exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩⟩

end PostTaoBridge.OddCUniversalPAndLogDensityCore

/- APAF Bioinformatics | OddCUniversalPAndLogDensityCore.lean | Approved | 2026-12-28 -/
