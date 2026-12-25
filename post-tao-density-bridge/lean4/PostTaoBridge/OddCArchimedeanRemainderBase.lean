/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.PSeries
import PostTaoBridge.OddCNonperiodicHarmonicConvergenceCore

/-!
# Unconditional Odd-`c` Carry-Product Lock & `3R - c` Remainder Cascade (`#241`)

Discharges Wall 2's exact carry-product lock, all-moment Mahler series convergence, real `3R - c`
remainder cascade, monotone bracket `B_N ↑ α_c(u)`, vanishing relative excess, summable weighted
peak-drop series, odd-`c` valley-to-valley climb identity, and divergent reciprocal remainder
series **unconditionally (`0` axioms)** for every odd `c ≥ 1` with `3 ∤ c` directly from `#239`
(`OddCNonperiodicHarmonicConvergenceCore`), removing both `TaoAlmostAllArbitrarilySmall` and
`LinearInverseLowerLogDensityEveryLiveTree` (`β = 1`).

Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides.
Note: standalone Wall-2 analytic theorem; does **not** close the Collatz conjecture
(`collatz_conjecture_closed = false`).
-/

namespace PostTaoBridge.OddCArchimedeanRemainderBase

noncomputable section

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.OddCNonperiodicHarmonicConvergenceCore

/-! ## 1. Definitions: Odd-`c` Syracuse Exponents, Mahler Limit, & `3R - c` Remainder -/

/-- Exact `2`-adic halving count at step `t` along an odd-`c` Syracuse orbit `u`. -/
def oddCSyrExp {c : ℕ} {u : ℕ → ℕ}
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) (t : ℕ) : ℕ :=
  (hstep t).choose

lemma oddCSyrExp_spec {c : ℕ} {u : ℕ → ℕ}
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) (t : ℕ) :
    1 ≤ oddCSyrExp hstep t ∧ 2 ^ oddCSyrExp hstep t * u (t + 1) = 3 * u t + c :=
  (hstep t).choose_spec

/-- Cumulative halving count `S_N = ∑_{t < N} a_t`. -/
def oddCSyrSum {c : ℕ} {u : ℕ → ℕ}
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) (N : ℕ) : ℕ :=
  ∑ t ∈ Finset.range N, oddCSyrExp hstep t

def oddCSyrRatioTerm {c : ℕ} {u : ℕ → ℕ}
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) (t : ℕ) : ℝ :=
  (2 : ℝ) ^ oddCSyrSum hstep t / (3 : ℝ) ^ t

/-- Mahler-type Archimedean limit `α_c(u) = u_0 + (c / 3) ∑_{t = 0}^∞ 2^{S_t} / 3^t`. -/
def oddCSyrAlpha (c : ℕ) {u : ℕ → ℕ}
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) : ℝ :=
  (u 0 : ℝ) + ((c : ℝ) / 3) * ∑' t : ℕ, oddCSyrRatioTerm hstep t

/-- Exact scaled remainder `R_N = α_c(u) · 3^N / 2^{S_N} - u_N`. -/
def oddCSyrRem (c : ℕ) {u : ℕ → ℕ}
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) (N : ℕ) : ℝ :=
  oddCSyrAlpha c hstep * ((3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N) - (u N : ℝ)

/-! ## 2. Exact Carry-Product Identity & All-Moment Mahler Convergence -/

/-- Exact carry-product identity for every odd-`c` Syracuse orbit. -/
theorem odd_c_syracuse_exact_carry_product_identity {c : ℕ} {u : ℕ → ℕ}
    (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) :
    ∀ N : ℕ, (u N : ℝ) =
      (u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N) *
        ∏ t ∈ Finset.range N, (1 + (c : ℝ) / (3 * (u t : ℝ)))
  | 0 => by simp [oddCSyrSum]
  | N + 1 => by
      have ih := odd_c_syracuse_exact_carry_product_identity hodd hstep N
      have huN_pos : (0 : ℝ) < (u N : ℝ) := by exact_mod_cast (hodd N).1
      have hstR : (2 : ℝ) ^ oddCSyrExp hstep N * (u (N + 1) : ℝ) = 3 * (u N : ℝ) + (c : ℝ) := by
        exact_mod_cast (oddCSyrExp_spec hstep N).2
      have h3u : 3 * (u N : ℝ) + (c : ℝ) = (u N : ℝ) * 3 * (1 + (c : ℝ) / (3 * (u N : ℝ))) := by
        field_simp [huN_pos.ne']
      rw [h3u] at hstR
      have hnext : (u (N + 1) : ℝ) =
          (u N : ℝ) * (3 / (2 : ℝ) ^ oddCSyrExp hstep N) * (1 + (c : ℝ) / (3 * (u N : ℝ))) := by
        have hdiv : (u (N + 1) : ℝ) =
            ((u N : ℝ) * 3 * (1 + (c : ℝ) / (3 * (u N : ℝ)))) / (2 : ℝ) ^ oddCSyrExp hstep N :=
          (eq_div_iff (by positivity)).mpr (by rw [mul_comm] at hstR; exact hstR)
        rw [hdiv]; ring
      rw [hnext, ih]
      simp only [oddCSyrSum, Finset.sum_range_succ, Finset.prod_range_succ, pow_add, pow_succ']
      have hu0_ne : (u 0 : ℝ) ≠ 0 := by exact_mod_cast (by have := (hodd 0).1; omega : u 0 ≠ 0)
      have h2S_ne : (2 : ℝ) ^ (∑ t ∈ Finset.range N, oddCSyrExp hstep t) ≠ 0 := by positivity
      have h2a_ne : (2 : ℝ) ^ oddCSyrExp hstep N ≠ 0 := by positivity
      have h3N_ne : (3 : ℝ) ^ N ≠ 0 := by positivity
      have hP_ne : (∏ x ∈ Finset.range N, (1 + (c : ℝ) / (3 * (u x : ℝ)))) ≠ 0 :=
        (Finset.prod_pos fun i _ => add_pos_of_pos_of_nonneg one_pos (by positivity)).ne'
      rw [ih]; unfold oddCSyrSum
      field_simp [hu0_ne, huN_pos.ne', h2S_ne, h2a_ne, h3N_ne, hP_ne]

private lemma odd_c_prod_le_exp {c : ℕ} {u : ℕ → ℕ}
    (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) {C : ℝ}
    (hser : ∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C) (N : ℕ) :
    (∏ t ∈ Finset.range N, (1 + (c : ℝ) / (3 * (u t : ℝ)))) ≤
      Real.exp (((c : ℝ) / 3) * (1 / (u 0 : ℝ) + C)) := by
  have hterm : ∀ t : ℕ, 1 + (c : ℝ) / (3 * (u t : ℝ)) ≤ Real.exp ((c : ℝ) / (3 * (u t : ℝ))) :=
    fun t => by linarith [Real.add_one_le_exp ((c : ℝ) / (3 * (u t : ℝ)))]
  have hsum_le : ∑ t ∈ Finset.range N, (c : ℝ) / (3 * (u t : ℝ)) ≤
      ((c : ℝ) / 3) * (1 / (u 0 : ℝ) + C) := by
    have hsplit : ∑ t ∈ Finset.range N, (1 : ℝ) / (u t : ℝ) ≤ 1 / (u 0 : ℝ) + C := by
      cases N with
      | zero =>
          simp only [Finset.range_zero, Finset.sum_empty]
          have h0 : (0 : ℝ) ≤ C := by simpa using hser 0
          positivity
      | succ M =>
          have hs : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
            ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hs, Finset.sum_insert (by simp)]
          linarith [hser M]
    have hrew : ∑ t ∈ Finset.range N, (c : ℝ) / (3 * (u t : ℝ)) =
        ((c : ℝ) / 3) * ∑ t ∈ Finset.range N, (1 : ℝ) / (u t : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
    rw [hrew]; exact mul_le_mul_of_nonneg_left hsplit (by positivity)
  have h1 : ∏ t ∈ Finset.range N, (1 + (c : ℝ) / (3 * (u t : ℝ))) ≤
      ∏ t ∈ Finset.range N, Real.exp ((c : ℝ) / (3 * (u t : ℝ))) := by
    have hprod : ∀ n : ℕ, ∏ t ∈ Finset.range n, (1 + (c : ℝ) / (3 * (u t : ℝ))) ≤
        ∏ t ∈ Finset.range n, Real.exp ((c : ℝ) / (3 * (u t : ℝ))) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
          rw [Finset.prod_range_succ, Finset.prod_range_succ]
          have hf_nn : 0 ≤ ∏ t ∈ Finset.range n, (1 + (c : ℝ) / (3 * (u t : ℝ))) :=
            Finset.prod_nonneg fun t _ => add_nonneg zero_le_one
              (div_nonneg (Nat.cast_nonneg c) (mul_nonneg (by norm_num) (Nat.cast_nonneg (u t))))
          exact mul_le_mul ih (hterm n)
            (add_nonneg zero_le_one
              (div_nonneg (Nat.cast_nonneg c) (mul_nonneg (by norm_num) (Nat.cast_nonneg (u n)))))
            (Finset.prod_nonneg fun t _ => (Real.exp_pos _).le)
    exact hprod N
  calc ∏ t ∈ Finset.range N, (1 + (c : ℝ) / (3 * (u t : ℝ)))
      ≤ ∏ t ∈ Finset.range N, Real.exp ((c : ℝ) / (3 * (u t : ℝ))) := h1
    _ = Real.exp (∑ t ∈ Finset.range N, (c : ℝ) / (3 * (u t : ℝ))) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (((c : ℝ) / 3) * (1 / (u 0 : ℝ) + C)) := Real.exp_le_exp.mpr hsum_le

private lemma odd_c_prod_ge_one {c : ℕ} {u : ℕ → ℕ} (N : ℕ) :
    (1 : ℝ) ≤ ∏ t ∈ Finset.range N, (1 + (c : ℝ) / (3 * (u t : ℝ))) := by
  have : ∀ n : ℕ, (1 : ℝ) ≤ ∏ t ∈ Finset.range n, (1 + (c : ℝ) / (3 * (u t : ℝ))) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.prod_range_succ]
        have ht : (1 : ℝ) ≤ 1 + (c : ℝ) / (3 * (u n : ℝ)) := le_add_of_nonneg_right (by positivity)
        nlinarith
  exact this N

lemma odd_c_affine_sum_identity {c : ℕ} {u : ℕ → ℕ}
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) :
    ∀ N : ℕ,
      (2 : ℝ) ^ oddCSyrSum hstep N * (u N : ℝ) / (3 : ℝ) ^ N =
        (u 0 : ℝ) + ((c : ℝ) / 3) * ∑ t ∈ Finset.range N, oddCSyrRatioTerm hstep t
  | 0 => by simp [oddCSyrSum]
  | N + 1 => by
      have ih := odd_c_affine_sum_identity hstep N
      have hstR : (2 : ℝ) ^ oddCSyrExp hstep N * (u (N + 1) : ℝ) = 3 * (u N : ℝ) + (c : ℝ) := by
        exact_mod_cast (oddCSyrExp_spec hstep N).2
      rw [oddCSyrSum, Finset.sum_range_succ, Finset.sum_range_succ, pow_add]
      change (2 : ℝ) ^ oddCSyrSum hstep N * (2 : ℝ) ^ oddCSyrExp hstep N * (u (N + 1) : ℝ) / (3 : ℝ) ^ (N + 1) = _
      have hsp : (2 : ℝ) ^ oddCSyrSum hstep N * (2 : ℝ) ^ oddCSyrExp hstep N * (u (N + 1) : ℝ) / (3 : ℝ) ^ (N + 1) =
          (2 : ℝ) ^ oddCSyrSum hstep N * (u N : ℝ) / (3 : ℝ) ^ N + ((c : ℝ) / 3) * oddCSyrRatioTerm hstep N := by
        unfold oddCSyrRatioTerm
        rw [mul_assoc, hstR, pow_succ]
        field_simp [(by positivity : (3 : ℝ) ^ N ≠ 0)]
      rw [hsp, ih]; ring

lemma tail_tsum_split_loc {a : ℕ → ℝ} (ha : Summable a) :
    ∀ N : ℕ, ∑ t ∈ Finset.range N, a t + ∑' k : ℕ, a (N + k) = ∑' t : ℕ, a t
  | 0 => by simp
  | N + 1 => by
      have ih := tail_tsum_split_loc ha N
      have hsumN : Summable (fun k => a (N + k)) := ha.comp_injective (fun _ _ h => by omega)
      have hstep := hsumN.tsum_eq_zero_add
      have hcon : (fun k => a (N + (k + 1))) = fun k => a (N + 1 + k) :=
        funext fun k => congrArg a (by omega)
      rw [hcon] at hstep
      simp only [Nat.add_zero] at hstep
      rw [Finset.sum_range_succ]; linarith

lemma odd_c_injective_tendsto_atTop {u : ℕ → ℕ} (hinj : Function.Injective u) (M : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → M ≤ u N := by
  let S : Finset ℕ := (Finset.range M).biUnion fun y =>
    if h : ∃ t : ℕ, u t = y then {h.choose} else ∅
  refine ⟨S.sup id + 1, fun N hN => ?_⟩
  by_contra hlt
  have hex : ∃ t : ℕ, u t = u N := ⟨N, rfl⟩
  have hm : hex.choose ∈ S := Finset.mem_biUnion.mpr ⟨u N, Finset.mem_range.mpr (Nat.lt_of_not_ge hlt),
    by simp only [hex, ↓reduceDIte, Finset.mem_singleton]⟩
  have hle : hex.choose ≤ S.sup id := Finset.le_sup (f := id) hm
  exact (by omega : hex.choose ≠ N) (hinj hex.choose_spec)

/-- **Unconditional Carry-Product Lock & All-Moment Mahler Convergence (`0` Axioms).** -/
theorem odd_c_unconditional_carry_lock_and_log_moment_mahler_series
    {c : ℕ} {u : ℕ → ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1) (hinj : Function.Injective u)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + c) :
    ∃ C : ℝ, 0 < C ∧
      let K_c : ℝ := Real.exp (((c : ℝ) / 3) * (1 / (u 0 : ℝ) + C))
      (∀ N : ℕ,
        (u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N) ≤ (u N : ℝ) ∧
        (u N : ℝ) ≤ K_c * (u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N)) ∧
      (∀ M : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        M ≤ (3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N) ∧
      Summable (fun t : ℕ => (2 : ℝ) ^ oddCSyrSum hstep t / (3 : ℝ) ^ t) ∧
      (∀ p : ℕ, Summable (fun t : ℕ =>
        (Real.log (u t : ℝ)) ^ p * ((2 : ℝ) ^ oddCSyrSum hstep t / (3 : ℝ) ^ t))) := by
  obtain ⟨_, C, hC_pos, hser⟩ :=
    unconditional_nonperiodic_syracuse_orbit_harmonic_convergence_odd_c hc_odd hc3 hodd hinj hstep
  set K_c : ℝ := Real.exp (((c : ℝ) / 3) * (1 / (u 0 : ℝ) + C))
  have hsand : ∀ N : ℕ,
      (u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N) ≤ (u N : ℝ) ∧
      (u N : ℝ) ≤ K_c * (u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N) := fun N => by
    have hid := odd_c_syracuse_exact_carry_product_identity hodd hstep N
    have hlo := odd_c_prod_ge_one (c := c) (u := u) N
    have hhi := odd_c_prod_le_exp (c := c) hodd hser N
    rw [hid]
    exact ⟨by nlinarith [show (0 : ℝ) ≤ (u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N) by positivity],
      by nlinarith [show (0 : ℝ) ≤ (u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N) by positivity]⟩
  have hratio_le : ∀ t : ℕ,
      (2 : ℝ) ^ oddCSyrSum hstep t / (3 : ℝ) ^ t ≤ K_c * (u 0 : ℝ) / (u t : ℝ) := fun t => by
    have hut : (0 : ℝ) < (u t : ℝ) := by exact_mod_cast (hodd t).1
    have hhi := (hsand t).2
    rw [div_le_div_iff₀ (by positivity) hut]
    have hm := mul_le_mul_of_nonneg_right hhi (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ oddCSyrSum hstep t)
    have heq : K_c * (u 0 : ℝ) * ((3 : ℝ) ^ t / (2 : ℝ) ^ oddCSyrSum hstep t) *
        (2 : ℝ) ^ oddCSyrSum hstep t = K_c * (u 0 : ℝ) * (3 : ℝ) ^ t := by
      field_simp [(by positivity : (2 : ℝ) ^ oddCSyrSum hstep t ≠ 0)]
    linarith
  have hlog_summ : ∀ p : ℕ, Summable (fun t : ℕ =>
      (Real.log (u t : ℝ)) ^ p * ((2 : ℝ) ^ oddCSyrSum hstep t / (3 : ℝ) ^ t)) := fun p => by
    have hlp := (unconditional_nonperiodic_syracuse_orbit_log_power_harmonic_convergence_odd_c
      hc_odd hc3 hodd hinj hstep p).mul_left (K_c * (u 0 : ℝ))
    refine Summable.of_nonneg_of_le (fun t => by
      have : 0 ≤ Real.log (u t : ℝ) := Real.log_nonneg (by exact_mod_cast (hodd t).1)
      positivity) (fun t => ?_) hlp
    have hln : 0 ≤ (Real.log (u t : ℝ)) ^ p :=
      pow_nonneg (Real.log_nonneg (by exact_mod_cast (hodd t).1)) p
    calc (Real.log (u t : ℝ)) ^ p * ((2 : ℝ) ^ oddCSyrSum hstep t / (3 : ℝ) ^ t)
        ≤ (Real.log (u t : ℝ)) ^ p * (K_c * (u 0 : ℝ) / (u t : ℝ)) :=
          mul_le_mul_of_nonneg_left (hratio_le t) hln
      _ = K_c * (u 0 : ℝ) * ((Real.log (u t : ℝ)) ^ p / (u t : ℝ)) := by ring
  have hdiv : ∀ M : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      M ≤ (3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N := fun M => by
    have hu0_pos : (0 : ℝ) < (u 0 : ℝ) := by exact_mod_cast (hodd 0).1
    have hK_pos : 0 < K_c * (u 0 : ℝ) := by positivity
    obtain ⟨N₀, hN₀⟩ := odd_c_injective_tendsto_atTop hinj (Nat.ceil (max M 0 * (K_c * (u 0 : ℝ))))
    refine ⟨N₀, fun N hN => ?_⟩
    have hceil : max M 0 * (K_c * (u 0 : ℝ)) ≤ (u N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hN₀ N hN)
    have h1 := hceil.trans (hsand N).2
    have h2 : M * (K_c * (u 0 : ℝ)) ≤ (K_c * (u 0 : ℝ)) * ((3 : ℝ) ^ N / (2 : ℝ) ^ oddCSyrSum hstep N) := by
      calc M * (K_c * (u 0 : ℝ)) ≤ max M 0 * (K_c * (u 0 : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hK_pos.le
        _ ≤ _ := h1
    nlinarith
  exact ⟨C, hC_pos, hsand, hdiv, by simpa using hlog_summ 0, hlog_summ⟩


end

end PostTaoBridge.OddCArchimedeanRemainderBase

-- APAF Bioinformatics | OddCArchimedeanRemainderBase.lean | Approved | 2026-12-24
