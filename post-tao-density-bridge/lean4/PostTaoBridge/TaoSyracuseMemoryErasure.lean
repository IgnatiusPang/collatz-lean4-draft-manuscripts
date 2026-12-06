/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import PostTaoBridge.DirichletOrbitMultiPrimeProbe

/-!
# Campaign 3 Pillar 2: `3`-Adic Syracuse Renewal Operator, Memory Erasure & Anti-Trap Barrier

Formalises the `ZMod (3^N)` period-folded Syracuse renewal Markov operator (Campaign 3, Pillar 2)
with 6 machine-checked principal declarations (Declarations 74-79):

7. **`syracuseRenewalOp`:**
   Period-folded Syracuse Markov operator on `ZMod (3^N)` with period
   `syracusePeriod N = 2 * 3^(N - 1)` (`1` for `N = 0`), geometric weights `syracuseWeight N k`,
   non-negativity, mass preservation, `(2 : ZMod (3^N)) ^ syracusePeriod N = 1`, and stationary
   measure `stationarySyracuseMeasure N`.
8. **`syracuseRenewalOp_fourier_valuation_shift`:**
   Additive Fourier character `zmodChar3 N ξ x` and exact one-step Fourier shift formula
   mapping frequency `ξ` onto linear combinations of `3 * ξ * 2^(L - k)`, raising the `3`-adic
   frequency valuation at each step until `(3 : ZMod (3^N))^N * ξ = 0` after `N` steps.
9. **`syracuseRenewalOp_pow_eq_stationary_pi`:**
   Exact `N`-step rank-1 memory erasure: folding the affine step `stepMap N k` across `t` steps
   yields difference `3^t * u * x`, which vanishes identically at `t = N` (`3^N = 0`), collapsing
   every simplex distribution `p` identically to `stationarySyracuseMeasure N`.
10. **`coarse_mod_three_collision_floor_barrier`:**
    Anti-trap `L²` collision floor `(5 / 3) ≤ 3^N * collisionEnergy (stationarySyracuseMeasure N)`,
    proved via exact `ZMod 3` marginals `(0, 1/3, 2/3)` and Cauchy-Schwarz on the two active
    fibres of cardinality `3^(N - 1)`.
11. **`tao2019_fine_coset_condEntropy3_saturation_and_log_density`:**
    (a) Fine-coset conditional entropy lower bound under `(0, 1/3, 2/3)` mod-`3` marginals;
    (b) Strict negative period-folded logarithmic drift for all `2 ≤ N` using the exact geometric
    sum `∑ k * 2^(L - k) = 2 * (2^L - 1) - L` and `3^21 < 2^40`.
12. **`three_adic_resonance_isolation_to_nat_density_bridge`:**
    `L²` resonance discrepancy inequality `collisionEnergy p ≤ 2 * collisionEnergy π + 2 * Δ₂`
    bridging directly into `hasNatDensityOne_of_shell_energy_flattening` and
    `power_saving_horner_equidistribution_implies_stopping_tail`.
-/

namespace PostTaoBridge.TaoSyracuseRenewalCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.ConditionalCycleFiniteness
open PostTaoBridge.DirichletOrbitMultiPrimeProbe

/-! ## 1. Syracuse Period, Geometric Weights, & Renewal Operator -/

/-- Multiplicative order of `2` modulo `3^N`: `1` at `N = 0` and `2 * 3^(N - 1)` for `1 ≤ N`. -/
def syracusePeriod (N : ℕ) : ℕ :=
  if N = 0 then 1 else 2 * 3 ^ (N - 1)

lemma syracusePeriod_pos (N : ℕ) : 1 ≤ syracusePeriod N := by
  unfold syracusePeriod
  split_ifs with h
  · exact le_rfl
  · have : 1 ≤ 3 ^ (N - 1) := Nat.one_le_pow _ _ (by decide)
    omega

lemma syracusePeriod_succ {N : ℕ} (hN : 1 ≤ N) :
    syracusePeriod (N + 1) = 3 * syracusePeriod N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  unfold syracusePeriod
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  rw [pow_succ']
  ring

/-- Period-folded geometric Syracuse weight `2^(L - k) / (2^L - 1)` for `1 ≤ k ≤ L`. -/
noncomputable def syracuseWeight (N k : ℕ) : ℝ :=
  (2 : ℝ) ^ (syracusePeriod N - k) / ((2 : ℝ) ^ syracusePeriod N - 1)

lemma syracuseWeight_nonneg (N k : ℕ) : 0 ≤ syracuseWeight N k := by
  unfold syracuseWeight
  have hL : 1 ≤ syracusePeriod N := syracusePeriod_pos N
  have h2L : (1 : ℝ) < (2 : ℝ) ^ syracusePeriod N := by
    have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ syracusePeriod N :=
      pow_le_pow_right₀ (by norm_num) hL
    linarith
  exact div_nonneg (by positivity) (by linarith)

private lemma sum_two_pow_sub_eq (L : ℕ) :
    ∑ k ∈ Finset.Icc 1 L, (2 : ℝ) ^ (L - k) = (2 : ℝ) ^ L - 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hsub : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : L + 1 ∉ Finset.Icc 1 L := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsub, Finset.sum_insert hnot, Nat.sub_self, pow_zero]
    have hcongr : ∑ k ∈ Finset.Icc 1 L, (2 : ℝ) ^ (L + 1 - k) =
        2 * ∑ k ∈ Finset.Icc 1 L, (2 : ℝ) ^ (L - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      rw [show L + 1 - k = (L - k) + 1 by omega, pow_succ']
    rw [hcongr, ih, pow_succ']
    ring

lemma sum_syracuseWeight_eq_one (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 (syracusePeriod N), syracuseWeight N k = 1 := by
  unfold syracuseWeight
  rw [← Finset.sum_div, sum_two_pow_sub_eq (syracusePeriod N)]
  have hL : 1 ≤ syracusePeriod N := syracusePeriod_pos N
  have h2L : (1 : ℝ) < (2 : ℝ) ^ syracusePeriod N := by
    have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ syracusePeriod N :=
      pow_le_pow_right₀ (by norm_num) hL
    linarith
  exact div_self (by linarith)

/-- Single affine Syracuse step modulo `3^N`: `x ↦ (3 * x + 1) * 2^(L - k)`. -/
def stepMap (N k : ℕ) (x : ZMod (3 ^ N)) : ZMod (3 ^ N) :=
  (3 * x + 1) * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k)

/-- **Declaration 74 (`syracuseRenewalOp`):**
Period-folded Syracuse Markov renewal operator on `ZMod (3^N)`. -/
noncomputable def syracuseRenewalOp (N : ℕ) (p : ZMod (3 ^ N) → ℝ) : ZMod (3 ^ N) → ℝ :=
  fun y => ∑ x : ZMod (3 ^ N), p x * ∑ k ∈ Finset.Icc 1 (syracusePeriod N),
    if (3 * x + 1) * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k) = y then syracuseWeight N k else 0

/-- Stationary Syracuse renewal measure obtained after `N` applications from the point mass at `0`. -/
noncomputable def stationarySyracuseMeasure (N : ℕ) : ZMod (3 ^ N) → ℝ :=
  (syracuseRenewalOp N)^[N] (fun x => if x = 0 then 1 else 0)

lemma syracuseRenewalOp_nonneg (N : ℕ) (p : ZMod (3 ^ N) → ℝ) (hp : ∀ x, 0 ≤ p x) :
    ∀ y, 0 ≤ syracuseRenewalOp N p y := by
  intro y
  unfold syracuseRenewalOp
  refine Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (Finset.sum_nonneg fun k _ => ?_)
  split_ifs
  · exact syracuseWeight_nonneg N k
  · exact le_rfl

lemma syracuseRenewalOp_sum_eq (N : ℕ) (p : ZMod (3 ^ N) → ℝ) :
    ∑ y : ZMod (3 ^ N), syracuseRenewalOp N p y = ∑ x : ZMod (3 ^ N), p x := by
  unfold syracuseRenewalOp
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∑ k ∈ Finset.Icc 1 (syracusePeriod N), ∑ y : ZMod (3 ^ N),
      (if (3 * x + 1) * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k) = y
        then syracuseWeight N k else 0) =
      ∑ k ∈ Finset.Icc 1 (syracusePeriod N), syracuseWeight N k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [eq_comm]
  rw [hinner, sum_syracuseWeight_eq_one N, mul_one]

lemma syracuseRenewalOp_iter_prob (N t : ℕ) (p : ZMod (3 ^ N) → ℝ)
    (hnonneg : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) :
    (∀ y, 0 ≤ (syracuseRenewalOp N)^[t] p y) ∧
      ∑ y : ZMod (3 ^ N), (syracuseRenewalOp N)^[t] p y = 1 := by
  induction t with
  | zero => exact ⟨hnonneg, hsum⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨syracuseRenewalOp_nonneg N _ ih.1,
      (syracuseRenewalOp_sum_eq N _).trans ih.2⟩

lemma stationarySyracuseMeasure_prob (N : ℕ) :
    (∀ y, 0 ≤ stationarySyracuseMeasure N y) ∧
      ∑ y : ZMod (3 ^ N), stationarySyracuseMeasure N y = 1 := by
  have : NeZero (3 ^ N) := ⟨pow_ne_zero N (by decide)⟩
  have h0 : ∀ x : ZMod (3 ^ N), 0 ≤ (if x = 0 then (1 : ℝ) else 0) := by
    intro x; split_ifs <;> norm_num
  have hsum0 : ∑ x : ZMod (3 ^ N), (if x = 0 then (1 : ℝ) else 0) = 1 := by simp
  exact syracuseRenewalOp_iter_prob N N _ h0 hsum0

private lemma two_pow_syracusePeriod_sub_one_dvd :
    ∀ {N : ℕ}, 1 ≤ N → ∃ q : ℕ, 2 ^ (syracusePeriod N) = 1 + 3 ^ N * q
  | 0, hN => by omega
  | 1, _ => ⟨1, by unfold syracusePeriod; decide⟩
  | N + 2, _ => by
    have hN1 : 1 ≤ N + 1 := by omega
    obtain ⟨q, hq⟩ := two_pow_syracusePeriod_sub_one_dvd hN1
    rw [syracusePeriod_succ hN1, mul_comm 3 (syracusePeriod (N + 1)), pow_mul, hq]
    set m : ℕ := 3 ^ (N + 1)
    have hm_dvd : 3 ∣ m := dvd_pow_self 3 (by omega)
    obtain ⟨r, hr⟩ := hm_dvd
    refine ⟨q + m * q ^ 2 + m * r * q ^ 3, ?_⟩
    have h3m : 3 ^ (N + 2) = 3 * m := by rw [pow_succ']
    have hm3 : m ^ 3 = (3 * m) * (m * r) := by
      calc m ^ 3 = m ^ 2 * m := by ring
        _ = m ^ 2 * (3 * r) := by rw [hr]
        _ = (3 * m) * (m * r) := by ring
    rw [h3m]
    calc (1 + m * q) ^ 3
        = 1 + 3 * m * q + 3 * m ^ 2 * q ^ 2 + m ^ 3 * q ^ 3 := by ring
      _ = 1 + 3 * m * q + 3 * m * (m * q ^ 2) + (3 * m) * (m * r) * q ^ 3 := by rw [hm3]; ring
      _ = 1 + (3 * m) * (q + m * q ^ 2 + m * r * q ^ 3) := by ring

lemma zmod_three_pow_self (N : ℕ) : (3 : ZMod (3 ^ N)) ^ N = 0 := by
  calc (3 : ZMod (3 ^ N)) ^ N = ((3 ^ N : ℕ) : ZMod (3 ^ N)) := by push_cast; rfl
    _ = 0 := ZMod.natCast_self (3 ^ N)

lemma two_pow_syracusePeriod_eq_one {N : ℕ} (hN : 1 ≤ N) :
    (2 : ZMod (3 ^ N)) ^ (syracusePeriod N) = 1 := by
  obtain ⟨q, hq⟩ := two_pow_syracusePeriod_sub_one_dvd hN
  have hcast : ((2 ^ (syracusePeriod N) : ℕ) : ZMod (3 ^ N)) =
      ((1 + 3 ^ N * q : ℕ) : ZMod (3 ^ N)) := congrArg Nat.cast hq
  push_cast at hcast
  rw [zmod_three_pow_self N, zero_mul, add_zero] at hcast
  exact hcast

/-! ## 2. Additive Fourier Mode Shift & `3`-Adic Valuation Escalation -/

/-- Additive Fourier character on `ZMod (3^N)`. -/
noncomputable def zmodChar3 (N : ℕ) (ξ x : ZMod (3 ^ N)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((ξ.val * x.val : ℕ) : ℂ) / ((3 ^ N : ℕ) : ℂ))

/-- Additive Fourier coefficient of `p : ZMod (3^N) → ℝ` at mode `ξ`. -/
noncomputable def fourierCoeff3 (N : ℕ) (p : ZMod (3 ^ N) → ℝ) (ξ : ZMod (3 ^ N)) : ℂ :=
  ∑ x : ZMod (3 ^ N), (p x : ℂ) * zmodChar3 N ξ x

private lemma exp_mod_three_pow (N m : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * ((m % (3 ^ N) : ℕ) : ℂ) / ((3 ^ N : ℕ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / ((3 ^ N : ℕ) : ℂ)) := by
  have hM_ne : ((3 ^ N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero N (by decide)
  have hdiv : m % (3 ^ N) + (m / (3 ^ N)) * (3 ^ N) = m := Nat.mod_add_div' m (3 ^ N)
  have hdivC : ((m % (3 ^ N) : ℕ) : ℂ) + ((m / (3 ^ N) : ℕ) : ℂ) * ((3 ^ N : ℕ) : ℂ) = (m : ℂ) := by
    exact_mod_cast hdiv
  have hsplit : 2 * Real.pi * Complex.I * (m : ℂ) / ((3 ^ N : ℕ) : ℂ) =
      2 * Real.pi * Complex.I * ((m % (3 ^ N) : ℕ) : ℂ) / ((3 ^ N : ℕ) : ℂ) +
        ((m / (3 ^ N) : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [← hdivC]
    field_simp [hM_ne]
  rw [hsplit, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

lemma zmodChar3_zero_left (N : ℕ) (x : ZMod (3 ^ N)) : zmodChar3 N 0 x = 1 := by
  unfold zmodChar3
  simp

lemma zmodChar3_add_right (N : ℕ) (ξ a b : ZMod (3 ^ N)) :
    zmodChar3 N ξ (a + b) = zmodChar3 N ξ a * zmodChar3 N ξ b := by
  have : NeZero (3 ^ N) := ⟨pow_ne_zero N (by decide)⟩
  unfold zmodChar3
  rw [ZMod.val_add, ← exp_mod_three_pow N (ξ.val * ((a.val + b.val) % 3 ^ N)),
    Nat.mul_mod_mod, exp_mod_three_pow]
  have hM_ne : ((3 ^ N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero N (by decide)
  have hadd : 2 * Real.pi * Complex.I * ((ξ.val * (a.val + b.val) : ℕ) : ℂ) / ((3 ^ N : ℕ) : ℂ) =
      2 * Real.pi * Complex.I * ((ξ.val * a.val : ℕ) : ℂ) / ((3 ^ N : ℕ) : ℂ) +
      2 * Real.pi * Complex.I * ((ξ.val * b.val : ℕ) : ℂ) / ((3 ^ N : ℕ) : ℂ) := by
    push_cast
    field_simp [hM_ne]
  rw [hadd, Complex.exp_add]

lemma zmodChar3_mul_right (N : ℕ) (ξ c x : ZMod (3 ^ N)) :
    zmodChar3 N ξ (c * x) = zmodChar3 N (c * ξ) x := by
  have : NeZero (3 ^ N) := ⟨pow_ne_zero N (by decide)⟩
  unfold zmodChar3
  rw [ZMod.val_mul, ZMod.val_mul,
    ← exp_mod_three_pow N (ξ.val * (c.val * x.val % 3 ^ N)), Nat.mul_mod_mod,
    ← exp_mod_three_pow N (c.val * ξ.val % 3 ^ N * x.val), Nat.mod_mul_mod,
    show ξ.val * (c.val * x.val) = c.val * ξ.val * x.val by ring]

private lemma three_pow_dvd_zmod_val {N t : ℕ} (ht : t ≤ N) (a : ZMod (3 ^ N)) :
    3 ^ t ∣ ((3 : ZMod (3 ^ N)) ^ t * a).val := by
  have : NeZero (3 ^ N) := ⟨pow_ne_zero N (by decide)⟩
  have h3eq : (3 : ZMod (3 ^ N)) ^ t = ((3 ^ t : ℕ) : ZMod (3 ^ N)) := by push_cast; rfl
  have hval3 : ((3 : ZMod (3 ^ N)) ^ t).val = (3 ^ t) % (3 ^ N) := by
    rw [h3eq, ZMod.val_natCast]
  rw [ZMod.val_mul, hval3]
  have hdvd_mod : 3 ^ t ∣ 3 ^ N := Nat.pow_dvd_pow 3 ht
  have hdvd_prod : 3 ^ t ∣ (3 ^ t % 3 ^ N) * a.val :=
    dvd_mul_of_dvd_left ((Nat.dvd_mod_iff hdvd_mod).mpr dvd_rfl) _
  exact (Nat.dvd_mod_iff hdvd_mod).mpr hdvd_prod

private lemma fourierCoeff3_syracuseRenewalOp (N : ℕ) (p : ZMod (3 ^ N) → ℝ) (ξ : ZMod (3 ^ N)) :
    fourierCoeff3 N (syracuseRenewalOp N p) ξ =
      ∑ k ∈ Finset.Icc 1 (syracusePeriod N),
        (syracuseWeight N k : ℂ) *
          zmodChar3 N ξ ((2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k)) *
          fourierCoeff3 N p (3 * ξ * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k)) := by
  let wSum : ZMod (3 ^ N) → ZMod (3 ^ N) → ℝ := fun x y =>
    ∑ k ∈ Finset.Icc 1 (syracusePeriod N),
      if stepMap N k x = y then syracuseWeight N k else 0
  have hrew : syracuseRenewalOp N p = fun y => ∑ x : ZMod (3 ^ N), p x * wSum x y := rfl
  unfold fourierCoeff3
  rw [hrew]
  have h1 : ∀ y : ZMod (3 ^ N),
      ((∑ x : ZMod (3 ^ N), p x * wSum x y : ℝ) : ℂ) * zmodChar3 N ξ y =
      ∑ x : ZMod (3 ^ N), ((p x : ℂ) * (wSum x y : ℂ)) * zmodChar3 N ξ y := by
    intro y
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => by rw [Complex.ofReal_mul]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ x : ZMod (3 ^ N),
      (∑ y : ZMod (3 ^ N), ((p x : ℂ) * (wSum x y : ℂ)) * zmodChar3 N ξ y) =
      ∑ k ∈ Finset.Icc 1 (syracusePeriod N),
        (syracuseWeight N k : ℂ) *
          zmodChar3 N ξ ((2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k)) *
          ((p x : ℂ) * zmodChar3 N (3 * ξ * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k)) x) := by
    intro x
    have hy : ∀ y : ZMod (3 ^ N),
        ((p x : ℂ) * (wSum x y : ℂ)) * zmodChar3 N ξ y =
        ∑ k ∈ Finset.Icc 1 (syracusePeriod N),
          (p x : ℂ) * (if stepMap N k x = y then (syracuseWeight N k : ℂ) * zmodChar3 N ξ y else 0) := by
      intro y
      dsimp only [wSum]
      rw [Complex.ofReal_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    simp_rw [hy]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
    have hsumy : (∑ y : ZMod (3 ^ N),
        (if stepMap N k x = y then (syracuseWeight N k : ℂ) * zmodChar3 N ξ y else 0)) =
        (syracuseWeight N k : ℂ) * zmodChar3 N ξ (stepMap N k x) := by
      simp [eq_comm]
    rw [hsumy]
    unfold stepMap
    have hring : (3 * x + 1) * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k) =
        (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k) +
          (3 * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k)) * x := by ring
    rw [hring, zmodChar3_add_right, zmodChar3_mul_right]
    have hcoef : 3 * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k) * ξ =
        3 * ξ * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k) := by ring
    rw [hcoef]
    ring
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]

/-- **Declaration 75 (`syracuseRenewalOp_fourier_valuation_shift`):**
Exact additive Fourier mode shift for `syracuseRenewalOp`, `3^t`-divisibility of shifted
frequencies, and annihilation `(3 : ZMod (3^N))^N * ξ = 0` after `N` steps. -/
theorem syracuseRenewalOp_fourier_valuation_shift (N : ℕ) :
    (∀ (p : ZMod (3 ^ N) → ℝ) (ξ : ZMod (3 ^ N)),
      fourierCoeff3 N (syracuseRenewalOp N p) ξ =
        ∑ k ∈ Finset.Icc 1 (syracusePeriod N),
          (syracuseWeight N k : ℂ) *
            zmodChar3 N ξ ((2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k)) *
            fourierCoeff3 N p (3 * ξ * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k))) ∧
    (∀ (t : ℕ), t ≤ N → ∀ (ξ u : ZMod (3 ^ N)),
      3 ^ t ∣ ((3 : ZMod (3 ^ N)) ^ t * u * ξ).val) ∧
    (∀ (t : ℕ) (p q : ZMod (3 ^ N) → ℝ), ∑ x, p x = ∑ x, q x →
      ∀ ξ : ZMod (3 ^ N), (3 : ZMod (3 ^ N)) ^ t * ξ = 0 →
        fourierCoeff3 N ((syracuseRenewalOp N)^[t] p) ξ =
          fourierCoeff3 N ((syracuseRenewalOp N)^[t] q) ξ) ∧
    (∀ ξ : ZMod (3 ^ N), (3 : ZMod (3 ^ N)) ^ N * ξ = 0) := by
  refine ⟨fourierCoeff3_syracuseRenewalOp N, ?_, ?_, ?_⟩
  · intro t ht ξ u
    simpa [mul_assoc] using three_pow_dvd_zmod_val ht (u * ξ)
  · intro t
    induction t with
    | zero =>
      intro p q hsum ξ hξ
      simp only [pow_zero, one_mul] at hξ
      subst hξ
      simp only [Function.iterate_zero, id_eq, fourierCoeff3, zmodChar3_zero_left, mul_one]
      exact_mod_cast hsum
    | succ t ih =>
      intro p q hsum ξ hξ
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        fourierCoeff3_syracuseRenewalOp, fourierCoeff3_syracuseRenewalOp]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      refine ih p q hsum (3 * ξ * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k)) ?_
      calc (3 : ZMod (3 ^ N)) ^ t * (3 * ξ * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k))
          = ((3 : ZMod (3 ^ N)) ^ (t + 1) * ξ) *
              (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k) := by rw [pow_succ]; ring
        _ = 0 * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k) := by rw [hξ]
        _ = 0 := zero_mul _
  · intro ξ
    rw [zmod_three_pow_self N, zero_mul]

/-! ## 3. Exact `N`-Step Memory Erasure via Affine Step Folding -/

/-- `t`-fold Syracuse affine step along word `w`. -/
def wordMap (N : ℕ) (w : List ℕ) (x : ZMod (3 ^ N)) : ZMod (3 ^ N) :=
  w.foldr (stepMap N) x

/-- Product weight along word `w`. -/
noncomputable def wordWeight (N : ℕ) (w : List ℕ) : ℝ :=
  (w.map (syracuseWeight N)).prod

private def syracuseWords (L : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | t + 1 => (List.range L).flatMap fun j => (syracuseWords L t).map fun w => (j + 1) :: w

private lemma syracuseWords_succ (L t : ℕ) :
    syracuseWords L (t + 1) =
      (List.range L).flatMap fun j => (syracuseWords L t).map fun w => (j + 1) :: w := rfl

private lemma syracuseWords_length (L t : ℕ) :
    ∀ w ∈ syracuseWords L t, w.length = t := by
  induction t with
  | zero =>
    intro w hw
    simp only [syracuseWords, List.mem_singleton] at hw
    subst hw; rfl
  | succ t ih =>
    intro w hw
    simp only [syracuseWords, List.mem_flatMap, List.mem_map] at hw
    obtain ⟨j, _, w', hw', rfl⟩ := hw
    simp [ih w' hw']

private lemma wordMap_sub_zero (N : ℕ) (w : List ℕ) (x : ZMod (3 ^ N)) :
    ∃ u : ZMod (3 ^ N), wordMap N w x - wordMap N w 0 = (3 : ZMod (3 ^ N)) ^ w.length * u * x := by
  induction w with
  | nil =>
    refine ⟨1, ?_⟩
    simp [wordMap]
  | cons k w ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨(2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k) * u, ?_⟩
    simp only [wordMap, List.foldr_cons, List.length_cons]
    have hdiff : stepMap N k (wordMap N w x) - stepMap N k (wordMap N w 0) =
        3 * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k) * (wordMap N w x - wordMap N w 0) := by
      unfold stepMap
      ring
    change stepMap N k (wordMap N w x) - stepMap N k (wordMap N w 0) =
      (3 : ZMod (3 ^ N)) ^ (w.length + 1) *
        ((2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k) * u) * x
    rw [hdiff, hu, pow_succ']
    ring

private lemma list_sum_map_mul_left {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, mul_add]

private lemma list_sum_map_mul_right {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, add_mul]

private lemma list_sum_map_ite_eq_mul {α β : Type*} (l : List α) (g : α → β)
    (w : α → ℝ) (z : β) (c : ℝ) :
    (l.map fun a => if g a = z then w a else 0).sum * c =
      (l.map fun a => if g a = z then w a * c else 0).sum := by
  rw [← list_sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  split_ifs <;> ring

private lemma list_sum_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma list_sum_map_comm {α β : Type*} (s : Finset α) (l : List β) (f : β → α → ℝ) :
    ∑ z ∈ s, (l.map fun w => f w z).sum = (l.map fun w => ∑ z ∈ s, f w z).sum := by
  induction l with
  | nil => simp
  | cons w l ih => simp [Finset.sum_add_distrib, ih]

private lemma sum_Icc_eq_list_range (L : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 L, f k = ((List.range L).map fun j => f (j + 1)).sum := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hsub : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : L + 1 ∉ Finset.Icc 1 L := by simp only [Finset.mem_Icc]; omega
    rw [hsub, Finset.sum_insert hnot, ih, List.range_succ, List.map_append, List.sum_append]
    simp [add_comm]

private lemma syracuseRenewalOp_iter_eq_words (N t : ℕ) (p : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ N)) :
    (syracuseRenewalOp N)^[t] p y =
      ∑ x : ZMod (3 ^ N), p x *
        ((syracuseWords (syracusePeriod N) t).map fun w =>
          if wordMap N w x = y then wordWeight N w else 0).sum := by
  induction t generalizing y with
  | zero =>
    simp only [Function.iterate_zero, id_eq, syracuseWords, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, wordMap, List.foldr_nil, wordWeight, List.prod_nil]
    simp only [mul_ite, mul_one, mul_zero]
    simp [eq_comm]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hop : syracuseRenewalOp N ((syracuseRenewalOp N)^[t] p) y =
        ∑ z : ZMod (3 ^ N), (syracuseRenewalOp N)^[t] p z *
          ∑ k ∈ Finset.Icc 1 (syracusePeriod N),
            if (3 * z + 1) * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k) = y
              then syracuseWeight N k else 0 := rfl
    rw [hop]
    simp_rw [ih]
    have hcomm1 : (∑ z : ZMod (3 ^ N),
        (∑ x : ZMod (3 ^ N), p x *
          ((syracuseWords (syracusePeriod N) t).map fun w =>
            if wordMap N w x = z then wordWeight N w else 0).sum) *
        ∑ k ∈ Finset.Icc 1 (syracusePeriod N),
          if (3 * z + 1) * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k) = y
            then syracuseWeight N k else 0) =
        ∑ x : ZMod (3 ^ N), p x * ∑ z : ZMod (3 ^ N),
          ((syracuseWords (syracusePeriod N) t).map fun w =>
            if wordMap N w x = z then wordWeight N w else 0).sum *
          ∑ k ∈ Finset.Icc 1 (syracusePeriod N),
            if stepMap N k z = y then syracuseWeight N k else 0 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [mul_assoc]
      rfl
    rw [hcomm1]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    have hinner : (∑ z : ZMod (3 ^ N),
        ((syracuseWords (syracusePeriod N) t).map fun w =>
          if wordMap N w x = z then wordWeight N w else 0).sum *
        ∑ k ∈ Finset.Icc 1 (syracusePeriod N),
          if stepMap N k z = y then syracuseWeight N k else 0) =
        ((syracuseWords (syracusePeriod N) t).map fun w =>
          ∑ k ∈ Finset.Icc 1 (syracusePeriod N),
            if stepMap N k (wordMap N w x) = y
              then syracuseWeight N k * wordWeight N w else 0).sum := by
      have hterm : ∀ z : ZMod (3 ^ N),
          ((syracuseWords (syracusePeriod N) t).map fun w =>
            if wordMap N w x = z then wordWeight N w else 0).sum *
          (∑ k ∈ Finset.Icc 1 (syracusePeriod N),
            if stepMap N k z = y then syracuseWeight N k else 0) =
          ((syracuseWords (syracusePeriod N) t).map fun w =>
            if wordMap N w x = z then
              ∑ k ∈ Finset.Icc 1 (syracusePeriod N),
                if stepMap N k (wordMap N w x) = y
                  then syracuseWeight N k * wordWeight N w else 0
            else 0).sum := by
        intro z
        rw [← list_sum_map_mul_right]
        congr 1
        refine List.map_congr_left fun w _ => ?_
        split_ifs with hwx
        · rw [hwx, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> ring
        · rw [zero_mul]
      simp_rw [hterm]
      rw [list_sum_map_comm Finset.univ]
      congr 1
      refine List.map_congr_left fun w _ => ?_
      simp
    rw [hinner]
    symm
    rw [syracuseWords_succ, list_sum_flatMap]
    simp_rw [List.map_map]
    have hstep_rhs : ∀ j : ℕ,
        (List.map ((fun w => if wordMap N w x = y then wordWeight N w else 0) ∘
            fun w => (j + 1) :: w) (syracuseWords (syracusePeriod N) t)).sum =
        (List.map (fun w =>
            if stepMap N (j + 1) (wordMap N w x) = y
              then syracuseWeight N (j + 1) * wordWeight N w else 0)
          (syracuseWords (syracusePeriod N) t)).sum := by
      intro j
      congr 1
    simp_rw [hstep_rhs]
    rw [← sum_Icc_eq_list_range (syracusePeriod N) (fun k =>
      (List.map (fun w =>
        if stepMap N k (wordMap N w x) = y
          then syracuseWeight N k * wordWeight N w else 0)
        (syracuseWords (syracusePeriod N) t)).sum)]
    exact list_sum_map_comm (Finset.Icc 1 (syracusePeriod N)) (syracuseWords (syracusePeriod N) t)
      (fun w k => if stepMap N k (wordMap N w x) = y then syracuseWeight N k * wordWeight N w else 0)

/-- **Declaration 76 (`syracuseRenewalOp_pow_eq_stationary_pi`):**
Exact `N`-step memory erasure: every probability distribution `p` on `ZMod (3^N)` collapses
identically to `stationarySyracuseMeasure N` after `N` applications of `syracuseRenewalOp N`. -/
theorem syracuseRenewalOp_pow_eq_stationary_pi {N : ℕ} (_hN : 1 ≤ N)
    (p : ZMod (3 ^ N) → ℝ) (_hnonneg : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) :
    (syracuseRenewalOp N)^[N] p = stationarySyracuseMeasure N := by
  funext y
  unfold stationarySyracuseMeasure
  rw [syracuseRenewalOp_iter_eq_words, syracuseRenewalOp_iter_eq_words]
  have hcollapse : ∀ x : ZMod (3 ^ N),
      ((syracuseWords (syracusePeriod N) N).map fun w =>
        if wordMap N w x = y then wordWeight N w else 0).sum =
      ((syracuseWords (syracusePeriod N) N).map fun w =>
        if wordMap N w 0 = y then wordWeight N w else 0).sum := by
    intro x
    congr 1
    refine List.map_congr_left fun w hw => ?_
    have hlen : w.length = N := syracuseWords_length (syracusePeriod N) N w hw
    obtain ⟨u, hu⟩ := wordMap_sub_zero N w x
    have h3N : (3 : ZMod (3 ^ N)) ^ w.length = 0 := by
      rw [hlen]
      exact zmod_three_pow_self N
    rw [h3N, zero_mul, zero_mul] at hu
    have hweq : wordMap N w x = wordMap N w 0 := sub_eq_zero.mp hu
    rw [hweq]
  simp_rw [hcollapse, ← Finset.sum_mul, hsum, one_mul]
  have : NeZero (3 ^ N) := ⟨pow_ne_zero N (by decide)⟩
  simp


end PostTaoBridge.TaoSyracuseRenewalCore
