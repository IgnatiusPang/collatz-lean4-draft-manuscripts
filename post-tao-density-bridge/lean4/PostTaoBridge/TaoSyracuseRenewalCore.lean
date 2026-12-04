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

/-! ## 4. Coarse Mod-`3` Anti-Trap Collision Floor (`5 / 3`) -/

private lemma sum_Icc_two_mul_mod3 (M : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 (2 * M),
      if (2 : ZMod 3) ^ (2 * M - k) = (1 : ZMod 3) then f k else 0) =
      ∑ m ∈ Finset.Icc 1 M, f (2 * m) ∧
    (∑ k ∈ Finset.Icc 1 (2 * M),
      if (2 : ZMod 3) ^ (2 * M - k) = (2 : ZMod 3) then f k else 0) =
      ∑ m ∈ Finset.Icc 1 M, f (2 * m - 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc_step : Finset.Icc 1 (2 * (M + 1)) =
        insert (2 * M + 2) (insert (2 * M + 1) (Finset.Icc 1 (2 * M))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : 2 * M + 1 ∉ Finset.Icc 1 (2 * M) := by simp
    have hnot2 : 2 * M + 2 ∉ insert (2 * M + 1) (Finset.Icc 1 (2 * M)) := by simp
    have hIccM : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotM : M + 1 ∉ Finset.Icc 1 M := by simp
    have hpow2 : ∀ k ∈ Finset.Icc 1 (2 * M),
        (2 : ZMod 3) ^ (2 * (M + 1) - k) = (2 : ZMod 3) ^ (2 * M - k) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [show 2 * (M + 1) - k = (2 * M - k) + 2 by omega, pow_add,
        show (2 : ZMod 3) ^ 2 = 1 by decide, mul_one]
    have hc1 : (2 : ZMod 3) ^ (2 * (M + 1) - (2 * M + 2)) = (1 : ZMod 3) := by
      rw [show 2 * (M + 1) - (2 * M + 2) = 0 by omega]; decide
    have hc2 : (2 : ZMod 3) ^ (2 * (M + 1) - (2 * M + 1)) = (2 : ZMod 3) := by
      rw [show 2 * (M + 1) - (2 * M + 1) = 1 by omega]; decide
    have h12 : (1 : ZMod 3) ≠ 2 := by decide
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    constructor
    · rw [hIcc_step, Finset.sum_insert hnot2, Finset.sum_insert hnot1, hc1, hc2, hIccM,
        Finset.sum_insert hnotM]
      simp only [↓reduceIte, h21, zero_add]
      have hcong : ∑ k ∈ Finset.Icc 1 (2 * M),
          (if (2 : ZMod 3) ^ (2 * (M + 1) - k) = 1 then f k else 0) =
          ∑ k ∈ Finset.Icc 1 (2 * M),
            (if (2 : ZMod 3) ^ (2 * M - k) = 1 then f k else 0) :=
        Finset.sum_congr rfl fun k hk => by rw [hpow2 k hk]
      rw [hcong, ih.1]
      ring
    · rw [hIcc_step, Finset.sum_insert hnot2, Finset.sum_insert hnot1, hc1, hc2, hIccM,
        Finset.sum_insert hnotM]
      simp only [h12, ↓reduceIte, zero_add]
      have hcong : ∑ k ∈ Finset.Icc 1 (2 * M),
          (if (2 : ZMod 3) ^ (2 * (M + 1) - k) = 2 then f k else 0) =
          ∑ k ∈ Finset.Icc 1 (2 * M),
            (if (2 : ZMod 3) ^ (2 * M - k) = 2 then f k else 0) :=
        Finset.sum_congr rfl fun k hk => by rw [hpow2 k hk]
      rw [hcong, ih.2, show 2 * (M + 1) - 1 = 2 * M + 1 by omega]

private lemma zmod3_univ_eq : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide

private lemma sum_zmod3 (f : ZMod 3 → ℝ) :
    ∑ z : ZMod 3, f z = f 0 + f 1 + f 2 := by
  rw [zmod3_univ_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ring

private lemma marginal3_syracuseRenewalOp {N : ℕ} (hN : 1 ≤ N)
    (q : ZMod (3 ^ N) → ℝ) (hq_sum : ∑ x, q x = 1) :
    marginal3 N 1 hN (syracuseRenewalOp N q) 0 = 0 ∧
      marginal3 N 1 hN (syracuseRenewalOp N q) 1 = 1 / 3 ∧
      marginal3 N 1 hN (syracuseRenewalOp N q) 2 = 2 / 3 := by
  let φ : ZMod (3 ^ N) →+* ZMod 3 :=
    ZMod.castHom (by simpa using Nat.pow_dvd_pow 3 hN) (ZMod 3)
  have hcast_step : ∀ (x : ZMod (3 ^ N)) (k : ℕ),
      φ (stepMap N k x) = (2 : ZMod 3) ^ (syracusePeriod N - k) := by
    intro x k
    unfold stepMap
    rw [map_mul, map_add, map_mul, map_pow, map_one, map_ofNat, map_ofNat]
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [h3, zero_mul, zero_add, one_mul]
  have hmarg_z : ∀ z : ZMod 3,
      marginal3 N 1 hN (syracuseRenewalOp N q) z =
        ∑ k ∈ Finset.Icc 1 (syracusePeriod N),
          if (2 : ZMod 3) ^ (syracusePeriod N - k) = z then syracuseWeight N k else 0 := by
    intro z
    unfold marginal3 syracuseRenewalOp
    have hsplit : ∀ y : ZMod (3 ^ N),
        (if ZMod.castHom (Nat.pow_dvd_pow 3 hN) (ZMod (3 ^ 1)) y = z then
          ∑ x : ZMod (3 ^ N), q x * ∑ k ∈ Finset.Icc 1 (syracusePeriod N),
            if (3 * x + 1) * (2 : ZMod (3 ^ N)) ^ (syracusePeriod N - k) = y
              then syracuseWeight N k else 0
        else 0) =
        ∑ x : ZMod (3 ^ N), q x * ∑ k ∈ Finset.Icc 1 (syracusePeriod N),
          if stepMap N k x = y then
            if φ (stepMap N k x) = z then syracuseWeight N k else 0
          else 0 := by
      intro y
      split_ifs with hy
      · refine Finset.sum_congr rfl fun x _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold stepMap
        split_ifs with hxy hphi
        · rfl
        · exfalso; apply hphi; rw [hxy]; exact hy
        · rfl
      · symm
        refine Finset.sum_eq_zero fun x _ => ?_
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
        split_ifs with hxy hphi
        · exfalso; apply hy; rw [← hxy]; exact hphi
        · rfl
        · rfl
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    have hinner : ∀ x : ZMod (3 ^ N),
        (∑ y : ZMod (3 ^ N), q x * ∑ k ∈ Finset.Icc 1 (syracusePeriod N),
          if stepMap N k x = y then
            if φ (stepMap N k x) = z then syracuseWeight N k else 0
          else 0) =
        q x * ∑ k ∈ Finset.Icc 1 (syracusePeriod N),
          if (2 : ZMod 3) ^ (syracusePeriod N - k) = z then syracuseWeight N k else 0 := by
      intro x
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hcast_step x k]
      simp [eq_comm]
    simp_rw [hinner, ← Finset.sum_mul, hq_sum, one_mul]
  have h0 : marginal3 N 1 hN (syracuseRenewalOp N q) 0 = 0 := by
    rw [hmarg_z 0]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : (2 : ZMod 3) ^ (syracusePeriod N - k) ≠ 0 := by
      intro hz
      have : IsUnit (2 : ZMod 3) := by decide
      exact (this.pow (syracusePeriod N - k)).ne_zero hz
    simp [hne]
  have hL : syracusePeriod N = 2 * 3 ^ (N - 1) := by
    unfold syracusePeriod
    simp [show N ≠ 0 by omega]
  set M := 3 ^ (N - 1)
  have h12_pair := sum_Icc_two_mul_mod3 M (syracuseWeight N)
  have hS1 : marginal3 N 1 hN (syracuseRenewalOp N q) 1 =
      ∑ m ∈ Finset.Icc 1 M, syracuseWeight N (2 * m) := by
    rw [hmarg_z 1, hL]
    exact h12_pair.1
  have hS2 : marginal3 N 1 hN (syracuseRenewalOp N q) 2 =
      ∑ m ∈ Finset.Icc 1 M, syracuseWeight N (2 * m - 1) := by
    rw [hmarg_z 2, hL]
    exact h12_pair.2
  have hdouble : marginal3 N 1 hN (syracuseRenewalOp N q) 2 =
      2 * marginal3 N 1 hN (syracuseRenewalOp N q) 1 := by
    rw [hS1, hS2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    unfold syracuseWeight
    rw [hL, show 2 * M - (2 * m - 1) = (2 * M - 2 * m) + 1 by omega, pow_succ']
    ring
  have htot : marginal3 N 1 hN (syracuseRenewalOp N q) 0 +
      marginal3 N 1 hN (syracuseRenewalOp N q) 1 +
      marginal3 N 1 hN (syracuseRenewalOp N q) 2 = 1 := by
    have hsum1 : ∑ z : ZMod 3, marginal3 N 1 hN (syracuseRenewalOp N q) z = 1 := by
      have hq1 := (syracuseRenewalOp_sum_eq N q).trans hq_sum
      unfold marginal3
      rw [Finset.sum_comm]
      calc ∑ x : ZMod (3 ^ N), ∑ z : ZMod (3 ^ 1),
            (if ZMod.castHom (Nat.pow_dvd_pow 3 hN) (ZMod (3 ^ 1)) x = z
              then syracuseRenewalOp N q x else 0)
          = ∑ x : ZMod (3 ^ N), syracuseRenewalOp N q x := by
            refine Finset.sum_congr rfl fun x _ => by simp [eq_comm]
        _ = 1 := hq1
    rw [sum_zmod3] at hsum1
    exact hsum1
  refine ⟨h0, by linarith, by linarith⟩

lemma marginal3_stationary_vals {N : ℕ} (hN : 1 ≤ N) :
    marginal3 N 1 hN (stationarySyracuseMeasure N) 0 = 0 ∧
      marginal3 N 1 hN (stationarySyracuseMeasure N) 1 = 1 / 3 ∧
      marginal3 N 1 hN (stationarySyracuseMeasure N) 2 = 2 / 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have : NeZero (3 ^ (m + 1)) := ⟨pow_ne_zero (m + 1) (by decide)⟩
  have hsum0 : ∑ x : ZMod (3 ^ (m + 1)), (if x = 0 then (1 : ℝ) else 0) = 1 := by simp
  have h0 : ∀ x : ZMod (3 ^ (m + 1)), 0 ≤ (if x = 0 then (1 : ℝ) else 0) := by
    intro x; split_ifs <;> norm_num
  have hprob := syracuseRenewalOp_iter_prob (m + 1) m _ h0 hsum0
  have hstat : stationarySyracuseMeasure (m + 1) =
      syracuseRenewalOp (m + 1)
        ((syracuseRenewalOp (m + 1))^[m] (fun x => if x = 0 then 1 else 0)) := by
    unfold stationarySyracuseMeasure
    rw [Function.iterate_succ_apply']
  rw [hstat]
  exact marginal3_syracuseRenewalOp hN _ hprob.2

lemma stationarySyracuseMeasure_one_vals :
    stationarySyracuseMeasure 1 0 = 0 ∧
      stationarySyracuseMeasure 1 1 = 1 / 3 ∧
      stationarySyracuseMeasure 1 2 = 2 / 3 := by
  have hm := marginal3_stationary_vals (N := 1) le_rfl
  have hid : ∀ z : ZMod 3, marginal3 1 1 le_rfl (stationarySyracuseMeasure 1) z =
      stationarySyracuseMeasure 1 z := by
    intro z
    unfold marginal3
    have hcast_id : ∀ x : ZMod (3 ^ 1),
        ZMod.castHom (Nat.pow_dvd_pow 3 le_rfl) (ZMod (3 ^ 1)) x = x := by
      intro x
      rw [ZMod.castHom_self]
      rfl
    simp_rw [hcast_id]
    simp [eq_comm]
  simpa [hid] using hm

lemma marginal3_stationary_eq_one {N : ℕ} (hN : 1 ≤ N) :
    marginal3 N 1 hN (stationarySyracuseMeasure N) = stationarySyracuseMeasure 1 := by
  funext z
  have hm := marginal3_stationary_vals hN
  have h1 := stationarySyracuseMeasure_one_vals
  fin_cases z
  · exact hm.1.trans h1.1.symm
  · exact hm.2.1.trans h1.2.1.symm
  · exact hm.2.2.trans h1.2.2.symm

private lemma fibre_card_eq_three_pow_pred {N : ℕ} (hN : 1 ≤ N) (z : ZMod 3) :
    ((Finset.univ : Finset (ZMod (3 ^ N))).filter
      (fun y => ZMod.castHom (Nat.pow_dvd_pow 3 hN) (ZMod (3 ^ 1)) y = z)).card = 3 ^ (N - 1) := by
  let φ := ZMod.castHom (Nat.pow_dvd_pow 3 hN) (ZMod (3 ^ 1))
  let F : ZMod 3 → Finset (ZMod (3 ^ N)) :=
    fun w => (Finset.univ : Finset (ZMod (3 ^ N))).filter (fun y => φ y = w)
  have hbij : ∀ w : ZMod 3, (F w).card = (F 0).card := by
    intro w
    refine Finset.card_bij (fun y _ => y - (w.val : ZMod (3 ^ N))) ?_ ?_ ?_
    · intro y hy
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [map_sub, hy, map_natCast, ZMod.natCast_zmod_val, sub_self]
    · intro y₁ _ y₂ _ heq
      exact sub_left_injective heq
    · intro y hy
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨y + (w.val : ZMod (3 ^ N)), ?_, by ring⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [map_add, hy, zero_add, map_natCast, ZMod.natCast_zmod_val]
  have hz3_cases : ∀ w : ZMod 3, w = 0 ∨ w = 1 ∨ w = 2 := by decide
  have hpart : (Finset.univ : Finset (ZMod (3 ^ N))) = F 0 ∪ F 1 ∪ F 2 := by
    ext y
    simp only [F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    rcases hz3_cases (φ y) with h | h | h <;> simp [h]
  have hd01 : Disjoint (F 0) (F 1) := by
    rw [Finset.disjoint_left]
    intro y h0 h1
    simp only [F, Finset.mem_filter] at h0 h1
    have : (0 : ZMod 3) = 1 := h0.2.symm.trans h1.2
    exact absurd this (by decide)
  have hd012 : Disjoint (F 0 ∪ F 1) (F 2) := by
    rw [Finset.disjoint_left]
    intro y h01 h2
    simp only [F, Finset.mem_union, Finset.mem_filter] at h01 h2
    rcases h01 with h0 | h1
    · exact absurd (h0.2.symm.trans h2.2) (by decide)
    · exact absurd (h1.2.symm.trans h2.2) (by decide)
  have hsum_card : (F 0).card + (F 1).card + (F 2).card = 3 ^ N := by
    have : NeZero (3 ^ N) := ⟨pow_ne_zero N (by decide)⟩
    calc (F 0).card + (F 1).card + (F 2).card
        = (F 0 ∪ F 1).card + (F 2).card := by rw [Finset.card_union_of_disjoint hd01]
      _ = (F 0 ∪ F 1 ∪ F 2).card := by rw [Finset.card_union_of_disjoint hd012]
      _ = (Finset.univ : Finset (ZMod (3 ^ N))).card := by rw [← hpart]
      _ = 3 ^ N := ZMod.card (3 ^ N)
  rw [hbij 1, hbij 2] at hsum_card
  have h3pow : 3 ^ N = 3 * 3 ^ (N - 1) := by
    nth_rw 1 [show N = (N - 1) + 1 by omega]
    rw [pow_succ']
  rw [hbij z]
  omega

/-- **Declaration 77 (`coarse_mod_three_collision_floor_barrier`):**
Anti-trap collision floor: for every `1 ≤ N`, `stationarySyracuseMeasure N` cannot flatten
below `(5 / 3) / 3^N`, because its mod-`3` marginal `(0, 1/3, 2/3)` forces
`(5 / 3) ≤ (3^N : ℝ) * collisionEnergy (stationarySyracuseMeasure N)`. -/
theorem coarse_mod_three_collision_floor_barrier {N : ℕ} (hN : 1 ≤ N) :
    (5 / 3 : ℝ) ≤ (3 ^ N : ℝ) * collisionEnergy (stationarySyracuseMeasure N) := by
  let μ := stationarySyracuseMeasure N
  let φ := ZMod.castHom (Nat.pow_dvd_pow 3 hN) (ZMod (3 ^ 1))
  let F₁ : Finset (ZMod (3 ^ N)) := Finset.univ.filter (fun y => φ y = 1)
  let F₂ : Finset (ZMod (3 ^ N)) := Finset.univ.filter (fun y => φ y = 2)
  have hm := marginal3_stationary_vals hN
  have hsum1 : ∑ y ∈ F₁, μ y = 1 / 3 := by
    have heq : ∑ y ∈ F₁, μ y = marginal3 N 1 hN μ 1 := by
      unfold marginal3
      rw [← Finset.sum_filter]
    exact heq.trans hm.2.1
  have hsum2 : ∑ y ∈ F₂, μ y = 2 / 3 := by
    have heq : ∑ y ∈ F₂, μ y = marginal3 N 1 hN μ 2 := by
      unfold marginal3
      rw [← Finset.sum_filter]
    exact heq.trans hm.2.2
  have hcs1 : (1 / 3 : ℝ) ^ 2 ≤ (3 ^ (N - 1) : ℝ) * ∑ y ∈ F₁, (μ y) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq F₁ (fun _ => (1 : ℝ)) μ
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    rw [hsum1, fibre_card_eq_three_pow_pred hN 1, Nat.cast_pow, Nat.cast_ofNat] at hcs
    exact hcs
  have hcs2 : (2 / 3 : ℝ) ^ 2 ≤ (3 ^ (N - 1) : ℝ) * ∑ y ∈ F₂, (μ y) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq F₂ (fun _ => (1 : ℝ)) μ
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    rw [hsum2, fibre_card_eq_three_pow_pred hN 2, Nat.cast_pow, Nat.cast_ofNat] at hcs
    exact hcs
  have hdisj : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    simp only [F₁, F₂, Finset.mem_filter] at h1 h2
    exact absurd (h1.2.symm.trans h2.2) (by decide)
  have hsub_col : ∑ y ∈ F₁, (μ y) ^ 2 + ∑ y ∈ F₂, (μ y) ^ 2 ≤ collisionEnergy μ := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_univ_sum_of_nonneg (fun y => sq_nonneg (μ y))
  have hpred_nn : (0 : ℝ) ≤ (3 : ℝ) ^ (N - 1) := by positivity
  have h59 : (5 / 9 : ℝ) ≤ (3 : ℝ) ^ (N - 1) * collisionEnergy μ := by
    have hmul := mul_le_mul_of_nonneg_left hsub_col hpred_nn
    linarith
  have h3pow : (3 : ℝ) ^ N = 3 * (3 : ℝ) ^ (N - 1) := by
    nth_rw 1 [show N = (N - 1) + 1 by omega]
    rw [pow_succ']
  rw [h3pow]
  change (5 / 3 : ℝ) ≤ (3 * (3 : ℝ) ^ (N - 1)) * collisionEnergy μ
  linarith

/-! ## 5. Fine-Coset `condEntropy3` Saturation & Strict Negative Logarithmic Drift -/

private lemma finEntropy_stationarySyracuseMeasure_one :
    finEntropy (stationarySyracuseMeasure 1) = Real.log 3 - (2 / 3 : ℝ) * Real.log 2 := by
  have h1 := stationarySyracuseMeasure_one_vals
  unfold finEntropy
  have huni1 : (Finset.univ : Finset (ZMod (3 ^ 1))) = {0, 1, 2} := by decide
  rw [huni1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  rw [h1.1, h1.2.1, h1.2.2]
  have h13_ne : (1 / 3 : ℝ) ≠ 0 := by norm_num
  have h23_ne : (2 / 3 : ℝ) ≠ 0 := by norm_num
  simp only [↓reduceIte, h13_ne, h23_ne]
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
    Real.log_one]
  ring

private lemma sum_k_mul_two_pow_sub_eq (L : ℕ) :
    ∑ k ∈ Finset.Icc 1 L, (k : ℝ) * (2 : ℝ) ^ (L - k) = 2 * ((2 : ℝ) ^ L - 1) - (L : ℝ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hsub : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : L + 1 ∉ Finset.Icc 1 L := by simp only [Finset.mem_Icc]; omega
    rw [hsub, Finset.sum_insert hnot, Nat.sub_self, pow_zero, mul_one]
    have hcongr : ∑ k ∈ Finset.Icc 1 L, (k : ℝ) * (2 : ℝ) ^ (L + 1 - k) =
        2 * ∑ k ∈ Finset.Icc 1 L, (k : ℝ) * (2 : ℝ) ^ (L - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      rw [show L + 1 - k = (L - k) + 1 by omega, pow_succ']
      ring
    rw [hcongr, ih, pow_succ']
    push_cast
    ring

private lemma twenty_one_mul_le_two_mul_two_pow_sub_one {L : ℕ} (hL : 6 ≤ L) :
    21 * L ≤ 2 * (2 ^ L - 1) := by
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ L hL ih =>
    have hpow : 64 ≤ 2 ^ L := by
      calc 64 = 2 ^ 6 := by decide
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL
    have h1 : 1 ≤ 2 ^ L := by omega
    have h2 : 1 ≤ 2 ^ (L + 1) := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ']
    omega

/-- **Declaration 78 (`tao2019_fine_coset_condEntropy3_saturation_and_log_density`):**
(a) Fine-coset conditional entropy lower bound under mod-`3` stationary marginal `(0, 1/3, 2/3)`:
    `((N - 1 : ℕ) : ℝ) * log 3 + (2/3 * log 2 - log (5/3)) - log (1 + ε) ≤ condEntropy3 N 1 hN p`.
(b) Strict negative period-folded logarithmic drift for every `2 ≤ N`:
    `∑ k ∈ Icc 1 (syracusePeriod N), syracuseWeight N k * (log 3 - k * log 2) < 0`. -/
theorem tao2019_fine_coset_condEntropy3_saturation_and_log_density :
    (∀ {N : ℕ} (hN : 1 ≤ N) (p : ZMod (3 ^ N) → ℝ),
      (∀ x, 0 ≤ p x) → (∑ x, p x = 1) →
      marginal3 N 1 hN p = stationarySyracuseMeasure 1 →
      ∀ {ε : ℝ}, 0 ≤ ε →
      collisionEnergy p ≤ (5 / 3 : ℝ) * (1 + ε) / (3 : ℝ) ^ N →
      ((N - 1 : ℕ) : ℝ) * Real.log 3 + ((2 / 3 : ℝ) * Real.log 2 - Real.log (5 / 3)) -
        Real.log (1 + ε) ≤ condEntropy3 N 1 hN p) ∧
    (∀ {N : ℕ}, 2 ≤ N →
      ∑ k ∈ Finset.Icc 1 (syracusePeriod N),
        syracuseWeight N k * (Real.log 3 - (k : ℝ) * Real.log 2) < 0) := by
  constructor
  · intro N hN p hnonneg hsum hmarg ε hε hE
    have hE_pos : 0 < collisionEnergy p := by
      by_contra hle
      have h0 : collisionEnergy p = 0 :=
        le_antisymm (le_of_not_gt hle) (Finset.sum_nonneg fun x _ => sq_nonneg _)
      have hall0 : ∀ x, p x = 0 := fun x => sq_eq_zero_iff.mp (le_antisymm
        (h0 ▸ Finset.single_le_sum (fun y _ => sq_nonneg (p y)) (Finset.mem_univ x))
        (sq_nonneg _))
      linarith [show ∑ x, p x = 0 from Finset.sum_eq_zero fun x _ => hall0 x]
    have hlow := neg_log_collisionEnergy_le_finEntropy p hnonneg hsum
    have hlog_E : Real.log (collisionEnergy p) ≤
        Real.log (5 / 3) + Real.log (1 + ε) - (N : ℝ) * Real.log 3 := by
      have h1 := Real.log_le_log hE_pos hE
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by linarith), Real.log_pow] at h1
      exact h1
    unfold condEntropy3
    rw [hmarg, finEntropy_stationarySyracuseMeasure_one]
    have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN]; norm_num
    rw [hN1]
    linarith
  · intro N hN
    set L := syracusePeriod N
    have hL6 : 6 ≤ L := by
      dsimp only [L]
      unfold syracusePeriod
      have hN0 : N ≠ 0 := by omega
      simp only [hN0, ↓reduceIte]
      have h3 : 3 ≤ 3 ^ (N - 1) := by
        calc 3 = 3 ^ 1 := by decide
          _ ≤ 3 ^ (N - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hsum_w : ∑ k ∈ Finset.Icc 1 L, syracuseWeight N k = 1 := sum_syracuseWeight_eq_one N
    have hden_pos : 0 < (2 : ℝ) ^ L - 1 := by
      have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hsum_kw : ∑ k ∈ Finset.Icc 1 L, syracuseWeight N k * (k : ℝ) =
        2 - (L : ℝ) / ((2 : ℝ) ^ L - 1) := by
      have h1 : ∑ k ∈ Finset.Icc 1 L, syracuseWeight N k * (k : ℝ) =
          (∑ k ∈ Finset.Icc 1 L, (k : ℝ) * (2 : ℝ) ^ (L - k)) / ((2 : ℝ) ^ L - 1) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold syracuseWeight
        ring
      rw [h1, sum_k_mul_two_pow_sub_eq L]
      field_simp [hden_pos.ne']
    have h21_nat : 21 * L ≤ 2 * (2 ^ L - 1) := twenty_one_mul_le_two_mul_two_pow_sub_one hL6
    have h21_real : 21 * (L : ℝ) ≤ 2 * ((2 : ℝ) ^ L - 1) := by
      have h1_le : 1 ≤ 2 ^ L := Nat.one_le_pow _ _ (by decide)
      have := (Nat.cast_le (α := ℝ)).mpr h21_nat
      push_cast [h1_le] at this
      exact this
    have hfrac_le : (L : ℝ) / ((2 : ℝ) ^ L - 1) ≤ 2 / 21 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num)]
      linarith
    have h40_le : (40 / 21 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 L, syracuseWeight N k * (k : ℝ) := by
      rw [hsum_kw]
      linarith
    have hlog32 : Real.log 3 < (40 / 21 : ℝ) * Real.log 2 := by
      have hpow : (3 : ℝ) ^ 21 < (2 : ℝ) ^ 40 := by norm_num
      have hlog := Real.log_lt_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow] at hlog
      push_cast at hlog
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsplit : ∑ k ∈ Finset.Icc 1 L,
        syracuseWeight N k * (Real.log 3 - (k : ℝ) * Real.log 2) =
        (∑ k ∈ Finset.Icc 1 L, syracuseWeight N k) * Real.log 3 -
          (∑ k ∈ Finset.Icc 1 L, syracuseWeight N k * (k : ℝ)) * Real.log 2 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
    rw [hsplit, hsum_w, one_mul]
    nlinarith

/-! ## 6. `3`-Adic Resonance Isolation to `HasNatDensityOne` Bridge -/

/-- `L²` discrepancy between `p` and the `N`-step stationary Syracuse measure on `ZMod (3^N)`. -/
noncomputable def resonanceDiscrepancyL2 (N : ℕ) (p : ZMod (3 ^ N) → ℝ) : ℝ :=
  ∑ x : ZMod (3 ^ N), (p x - stationarySyracuseMeasure N x) ^ 2

lemma collisionEnergy_le_two_mul_stationary_add_discrepancy (N : ℕ) (p : ZMod (3 ^ N) → ℝ) :
    collisionEnergy p ≤
      2 * collisionEnergy (stationarySyracuseMeasure N) + 2 * resonanceDiscrepancyL2 N p := by
  unfold collisionEnergy resonanceDiscrepancyL2
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have hsq : 0 ≤ (2 * stationarySyracuseMeasure N x - p x) ^ 2 := sq_nonneg _
  linarith

/-- **Declaration 79 (`three_adic_resonance_isolation_to_nat_density_bridge`):**
Combines the `L²` resonance discrepancy bound against `stationarySyracuseMeasure N` with
`hasNatDensityOne_of_shell_energy_flattening` and
`power_saving_horner_equidistribution_implies_stopping_tail` to yield `HasNatDensityOne` and
bounded minimal periodic cycle lengths `minimalShortcutPeriod n ≤ S_max`. -/
theorem three_adic_resonance_isolation_to_nat_density_bridge
    (N k : ℕ) (hk : k ≤ N) (p : ZMod (3 ^ N) → ℝ)
    (hnonneg : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (η : ℝ) (hE : collisionEnergy p ≤ (1 + (3 : ℝ) ^ (-η * (N : ℝ))) / (3 : ℝ) ^ N)
    (P : ℕ → Prop) (ε : ℕ → ℝ)
    (hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hshell : ∀ m : ℕ, dyadicShellDensity {n : ℕ | ¬ P n} m ≤ ε m)
    (k₁ : ℕ) (δ : ℝ) (hδ : 1 < δ)
    (hflat : ∀ m ≥ k₁,
      (((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter
        (fun n => ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)).card : ℝ) ≤
        (2 : ℝ) ^ ((1 - δ) * (m : ℝ))) :
    collisionEnergy p ≤
        2 * collisionEnergy (stationarySyracuseMeasure N) + 2 * resonanceDiscrepancyL2 N p ∧
      (HasDyadicShellDecay {n : ℕ | ¬ P n} ∧ HasNatDensityOne P) ∧
      (((N - k : ℕ) : ℝ) * Real.log 3 - (3 : ℝ) ^ (-η * (N : ℝ)) ≤ condEntropy3 N k hk p ∧
        HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ ∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n)) ∧
        ∃ S_max : ℕ, ∀ n S : ℕ, 1 ≤ n → 1 ≤ S →
          Nat.iterate collatzShortcut S n = n →
          (∀ t : ℕ, n ≤ Nat.iterate collatzShortcut t n) →
          minimalShortcutPeriod n ≤ S_max) :=
  ⟨collisionEnergy_le_two_mul_stationary_add_discrepancy N p,
   hasNatDensityOne_of_shell_energy_flattening P ε hε_tendsto hshell,
   power_saving_horner_equidistribution_implies_stopping_tail
     N k hk p hnonneg hsum η hE k₁ δ hδ hflat⟩

end PostTaoBridge.TaoSyracuseRenewalCore
