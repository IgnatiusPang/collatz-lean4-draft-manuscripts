/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import KrasikovLagarias.MellinDualLPTheorem

/-!
# Track `R2.4`: `ZMod (3^k)` Character Diagonalisation, Spectral Barrier & Symbolic `∀ k` Lifting

Targets Wall 3 (`Krasikov–Lagarias` symbolic duals across all `k ≥ 2`):

1. **`ZMod M` DFT & Parseval (`stdChar`, `zmodFT`, `parseval_zmodFT`):**
   Self-contained discrete Fourier transform and character orthogonality on `ZMod M`, proving
   `∑ a : ZMod M, ‖zmodFT M f a‖ ^ 2 = (M : ℝ) * ∑ x : ZMod M, (f x) ^ 2`.
2. **Exact 0-th Fourier Mode Conservation Law (`kl_zeroth_mode_conservation`):**
   For every `k ≥ 2`, `α : ℝ`, and arbitrary weight tables `lam mu : ℕ → ℝ`, sums over
   `coprimeClasses k` telescope via `mul2Mod_injOn`, `oddChildMod_injOn`, and `coprimeLifts`
   multiplicities into the exact spectral curve `2^(-α) + (1/3) * (3/2)^α - 1`.
3. **Universal Mean-Field Feasibility & `α ∈ [1, 2]` Spectral Barrier (`kl_mean_field_pos_of_lt_one`,
   `kl_mean_field_le_one_on_one_two`, `kl_dual_lp_infeasible_on_one_two`):**
   From strict convexity (`strictConvexOn_exp`) anchored at `f(1) = f(2) = 1`, proves `1 < f(α)`
   for every `α < 1` and `f(α) ≤ 1` on `[1, 2]`, establishing an exact **Side B Universal Barrier**:
   no non-negative `(lam, mu)` can satisfy the strict dual LP inequalities at ANY `k ≥ 2` when
   `α ∈ [1, 2]`.
4. **Universal `∀ k ≥ k₀` Certificate Lifting (`kl_cert_lifts_to_all_ge`) & Mod-9 Symbolic Bound
   (`kl_symbolic_all_k_mod9_reachability`):**
   Proves that any feasible `k₀`-level certificate (`2 ≤ k₀`) lifts modularly (`% 3^(k₀-1)` and
   `% 3^k₀`) to a valid Krasikov–Lagarias dual weight for **every `k ≥ k₀`**, instantiated with
   explicit mod-9 weights (`α = 43/100`).
-/

namespace KrasikovLagarias.ZModSpectralDual

open scoped BigOperators Classical
open Real Complex
open KrasikovLagarias.ExactTreeIdentities
open KrasikovLagarias.MellinDualLPTheorem

/-! ## 1. Self-Contained `ZMod M` Fourier Transform & Parseval Identity -/

/-- Additive character `a ↦ exp(2π i a x / M)` on `ZMod M`. -/
noncomputable def stdChar (M : ℕ) (a x : ZMod M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a.val * x.val : ℕ) : ℂ) / (M : ℂ))

/-- Discrete Fourier transform on `ZMod M`. -/
noncomputable def zmodFT (M : ℕ) [NeZero M] (f : ZMod M → ℝ) (a : ZMod M) : ℂ :=
  ∑ x : ZMod M, (f x : ℂ) * stdChar M a x

private lemma stdChar_mul_conj_eq (M : ℕ) [NeZero M] (a x y : ZMod M) :
    stdChar M a y * star (stdChar M a x) =
      (Complex.exp (2 * Real.pi * Complex.I * (((y.val : ℤ) - (x.val : ℤ) : ℤ) : ℂ) / (M : ℂ))) ^
        a.val := by
  unfold stdChar
  have hconj : star (Complex.exp (2 * Real.pi * Complex.I * ((a.val * x.val : ℕ) : ℂ) / (M : ℂ))) =
      Complex.exp (-(2 * Real.pi * Complex.I * ((a.val * x.val : ℕ) : ℂ) / (M : ℂ))) := by
    rw [RCLike.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast,
      map_ofNat]
    ring
  rw [hconj, ← Complex.exp_add, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Character orthogonality: `∑ a : ZMod M, stdChar M a y * star (stdChar M a x) = M` if `x = y`,
and `0` if `x ≠ y`. -/
theorem sum_stdChar_eq (M : ℕ) [NeZero M] (hM : 1 ≤ M) (x y : ZMod M) :
    ∑ a : ZMod M, stdChar M a y * star (stdChar M a x) = if x = y then (M : ℂ) else 0 := by
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((y.val : ℤ) - (x.val : ℤ) : ℤ) : ℂ) / (M : ℂ))
  have hterm : ∀ a : ZMod M, stdChar M a y * star (stdChar M a x) = w ^ a.val :=
    fun a => stdChar_mul_conj_eq M a x y
  simp_rw [hterm]
  have hsum_range : ∑ a : ZMod M, w ^ a.val = ∑ k ∈ Finset.range M, w ^ k := by
    rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne M) with ⟨n, rfl⟩
    have hval : ∀ a : ZMod (n + 1), w ^ a.val = w ^ (a : Fin (n + 1)).val := fun a => rfl
    change ∑ a : Fin (n + 1), w ^ a.val = ∑ k ∈ Finset.range (n + 1), w ^ k
    exact Fin.sum_univ_eq_sum_range (fun k => w ^ k) (n + 1)
  rw [hsum_range]
  by_cases hxy : x = y
  · subst hxy
    have hw1 : w = 1 := by simp [w]
    simp [hw1]
  · rw [show (if x = y then (M : ℂ) else 0) = 0 from by
      by_cases h : x = y
      · exact absurd h hxy
      · simp [h]]
    have hval_ne : x.val ≠ y.val := fun h => hxy (ZMod.val_injective M h)
    have hx_lt : x.val < M := ZMod.val_lt x
    have hy_lt : y.val < M := ZMod.val_lt y
    have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    have hw_pow : w ^ M = 1 := by
      dsimp [w]
      rw [← Complex.exp_nat_mul]
      have hexp : (M : ℂ) * (2 * Real.pi * Complex.I * (((y.val : ℤ) - (x.val : ℤ) : ℤ) : ℂ) / (M : ℂ)) =
          (((y.val : ℤ) - (x.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hM_ne]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    have hw_ne : w ≠ 1 := by
      intro hw1
      rw [Complex.exp_eq_one_iff] at hw1
      rcases hw1 with ⟨k, hk⟩
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero]
      have hdiv : (((y.val : ℤ) - (x.val : ℤ) : ℤ) : ℂ) / (M : ℂ) = (k : ℂ) := by
        have hk' : (2 * Real.pi * Complex.I) * ((((y.val : ℤ) - (x.val : ℤ) : ℤ) : ℂ) / (M : ℂ)) =
            (2 * Real.pi * Complex.I) * (k : ℂ) := by
          calc _ = 2 * Real.pi * Complex.I * (((y.val : ℤ) - (x.val : ℤ) : ℤ) : ℂ) / (M : ℂ) := by ring
            _ = k * (2 * Real.pi * Complex.I) := hk
            _ = (2 * Real.pi * Complex.I) * (k : ℂ) := by ring
        exact mul_left_cancel₀ h2piI hk'
      have hm := (div_eq_iff hM_ne).mp hdiv
      have hmulZ : (y.val : ℤ) - (x.val : ℤ) = k * (M : ℤ) := by
        exact_mod_cast hm
      have hnegM : -(M : ℤ) < (y.val : ℤ) - (x.val : ℤ) := by omega
      have hposM : (y.val : ℤ) - (x.val : ℤ) < (M : ℤ) := by omega
      have hk0 : k = 0 := by nlinarith
      rw [hk0, zero_mul] at hmulZ
      omega
    rw [geom_sum_eq hw_ne M, hw_pow, sub_self, zero_div]

/-- **Parseval Identity on `ZMod M` (`parseval_zmodFT`):**
`∑ a : ZMod M, ‖zmodFT M f a‖ ^ 2 = (M : ℝ) * ∑ x : ZMod M, (f x) ^ 2`. -/
theorem parseval_zmodFT (M : ℕ) [NeZero M] (hM : 1 ≤ M) (f : ZMod M → ℝ) :
    ∑ a : ZMod M, ‖zmodFT M f a‖ ^ 2 = (M : ℝ) * ∑ x : ZMod M, (f x) ^ 2 := by
  have hnorm_eq : ∀ z : ℂ, (‖z‖ ^ 2 : ℂ) = z * star z := fun z => by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hC : ((∑ a : ZMod M, ‖zmodFT M f a‖ ^ 2 : ℝ) : ℂ) =
      (((M : ℝ) * ∑ x : ZMod M, (f x) ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp_rw [hnorm_eq, zmodFT]
    calc ∑ a : ZMod M,
          (∑ y : ZMod M, (f y : ℂ) * stdChar M a y) *
            star (∑ x : ZMod M, (f x : ℂ) * stdChar M a x)
        = ∑ a : ZMod M, ∑ y : ZMod M, ∑ x : ZMod M,
            ((f y : ℂ) * (f x : ℂ)) * (stdChar M a y * star (stdChar M a x)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [RCLike.star_def, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [map_mul, Complex.conj_ofReal, ← RCLike.star_def]
          ring
      _ = ∑ y : ZMod M, ∑ x : ZMod M, ((f y : ℂ) * (f x : ℂ)) *
            ∑ a : ZMod M, stdChar M a y * star (stdChar M a x) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum]
      _ = ∑ y : ZMod M, ∑ x : ZMod M, ((f y : ℂ) * (f x : ℂ)) *
            (if x = y then (M : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
          rw [sum_stdChar_eq M hM x y]
      _ = (M : ℂ) * ∑ x : ZMod M, (f x : ℂ) ^ 2 := by
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
  exact Complex.ofReal_injective hC

/-! ## 2. Exact 0-th Fourier Mode Conservation Law for Krasikov–Lagarias (`∀ k ≥ 2`) -/

/-- Generic real-valued Krasikov–Lagarias dual coefficient `A_r = λ_{r mod 3^(k-1)} + μ_r`. -/
def dualAReal (k : ℕ) (lam mu : ℕ → ℝ) (r : ℕ) : ℝ :=
  lam (r % 3 ^ (k - 1)) + mu r

/-- Generic real-valued odd-child multiplier `C_r = λ_{(2r-1)/3 mod 3^(k-1)}` on `isOddChildClass r`. -/
def dualCReal (k : ℕ) (lam : ℕ → ℝ) (r : ℕ) : ℝ :=
  if isOddChildClass r then lam (((2 * r - 1) / 3) % 3 ^ (k - 1)) else 0

private lemma image_mul2Mod_eq {k : ℕ} (hk : 1 ≤ k) :
    (coprimeClasses k).image (mul2Mod k) = coprimeClasses k := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨r, hr, rfl⟩
    exact mul2Mod_mem_coprimeClasses hk hr
  · rw [Finset.card_image_of_injOn (mul2Mod_injOn k)]

private lemma sum_coprimeLifts_const_eq {k r₀ : ℕ} (hk : 2 ≤ k) (hr₀ : r₀ ∈ coprimeClasses (k - 1))
    (c : ℝ) (f : ℕ → ℝ) (hf : ∀ r ∈ coprimeLifts k r₀, f r = c) :
    ∑ r ∈ coprimeLifts k r₀, f r = 3 * c := by
  have hr₀' := hr₀
  rw [coprimeClasses, Finset.mem_filter, Finset.mem_range] at hr₀'
  have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  have h3pow_mod : 3 ^ (k - 1) % 3 = 0 := by
    have hk1 : 1 ≤ k - 1 := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk1
    rw [hm, pow_succ]
    omega
  have hpos : 0 < 3 ^ (k - 1) := Nat.pow_pos (by decide)
  have hset : coprimeLifts k r₀ = {r₀, r₀ + 3 ^ (k - 1), r₀ + 2 * 3 ^ (k - 1)} := by
    ext r
    rw [lifts_mem_iff, coprimeClasses, Finset.mem_filter, Finset.mem_range,
      Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hlt, _⟩, hmod⟩
      set q := r / 3 ^ (k - 1)
      have hdiv := Nat.div_add_mod r (3 ^ (k - 1))
      have hq_lt : q < 3 := by
        rw [hpow] at hlt
        dsimp [q]
        nlinarith
      rw [hmod] at hdiv
      have hq : q = 0 ∨ q = 1 ∨ q = 2 :=
        (by decide : ∀ n : ℕ, n < 3 → n = 0 ∨ n = 1 ∨ n = 2) q hq_lt
      rcases hq with hq0 | hq1 | hq2
      · left; change 3 ^ (k - 1) * q + r₀ = r at hdiv; rw [hq0, mul_zero, zero_add] at hdiv; exact hdiv.symm
      · right; left; change 3 ^ (k - 1) * q + r₀ = r at hdiv; rw [hq1, mul_one, add_comm] at hdiv; exact hdiv.symm
      · right; right; change 3 ^ (k - 1) * q + r₀ = r at hdiv; rw [hq2, mul_comm, add_comm] at hdiv; exact hdiv.symm
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨by rw [hpow]; omega, hr₀'.2⟩, Nat.mod_eq_of_lt hr₀'.1⟩
      · refine ⟨⟨by rw [hpow]; omega, ?_⟩, ?_⟩
        · rw [Nat.add_mod, h3pow_mod, add_zero, Nat.mod_mod]
          exact hr₀'.2
        · rw [add_comm, show 3 ^ (k - 1) + r₀ = 1 * 3 ^ (k - 1) + r₀ by ring,
            Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₀'.1]
      · refine ⟨⟨by rw [hpow]; omega, ?_⟩, ?_⟩
        · rw [Nat.add_mod, Nat.mul_mod, h3pow_mod, mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod]
          exact hr₀'.2
        · rw [add_comm, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₀'.1]
  have hc_sum : ∑ r ∈ coprimeLifts k r₀, f r = ∑ _ ∈ coprimeLifts k r₀, c :=
    Finset.sum_congr rfl hf
  have hne1 : r₀ ∉ ({r₀ + 3 ^ (k - 1), r₀ + 2 * 3 ^ (k - 1)} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hne2 : r₀ + 3 ^ (k - 1) ∉ ({r₀ + 2 * 3 ^ (k - 1)} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  rw [hc_sum, hset, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
  ring

private lemma oddChild_filter_sum_eq {k : ℕ} (hk : 2 ≤ k) (lam : ℕ → ℝ) :
    ∑ r ∈ coprimeClasses k, dualCReal k lam r = ∑ r₀ ∈ coprimeClasses (k - 1), lam r₀ := by
  have hsplit : ∑ r ∈ coprimeClasses k, dualCReal k lam r =
      ∑ r ∈ (coprimeClasses k).filter (fun r => isOddChildClass r = true), dualCReal k lam r := by
    rw [← Finset.sum_filter_add_sum_filter_not (coprimeClasses k) (fun r => isOddChildClass r = true)]
    have hzero : ∑ r ∈ (coprimeClasses k).filter (fun r => ¬ isOddChildClass r = true),
        dualCReal k lam r = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [Finset.mem_filter] at hr
      simp [dualCReal, Bool.eq_false_iff.mpr hr.2]
    rw [hzero, add_zero]
  have himg : (coprimeClasses (k - 1)).image (oddChildMod k) =
      (coprimeClasses k).filter (fun r => isOddChildClass r = true) := by
    ext r
    rw [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨r₀, hr₀, rfl⟩
      have hchild := oddChildMod_mem_and_mod3 (k := k) (r₀ := r₀) hk
      rw [coprimeClasses, Finset.mem_filter, Finset.mem_range] at hr₀
      have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      let m := oddChildMod k r₀
      let p := (2 * m - 1) / 3
      have h3p1 : 3 * p + 1 = 2 * m := by dsimp [m, p]; have := hchild.2.1; omega
      have hmod_2m : (2 * m) % 3 ^ k = (3 * r₀ + 1) % 3 ^ k := two_mul_oddChildMod_modEq
      have hmod_lhs : (3 * p + 1) % 3 ^ k = 3 * (p % 3 ^ (k - 1)) + 1 := by
        have hdiv := Nat.div_add_mod p (3 ^ (k - 1))
        have hlt_rem : p % 3 ^ (k - 1) < 3 ^ (k - 1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
        have hrearr : 3 * p + 1 = (p / 3 ^ (k - 1)) * 3 ^ k + (3 * (p % 3 ^ (k - 1)) + 1) := by
          rw [hpow]; linarith
        rw [hrearr, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by rw [hpow]; omega)]
      have hmod_rhs : (3 * r₀ + 1) % 3 ^ k = 3 * r₀ + 1 := Nat.mod_eq_of_lt (by rw [hpow]; omega)
      have hmod_pred : p % 3 ^ (k - 1) = r₀ := by
        rw [← h3p1] at hmod_2m
        rw [hmod_lhs, hmod_rhs] at hmod_2m
        omega
      have hp3 : p % 3 ≠ 0 := by
        have h3pow : 3 ∣ 3 ^ (k - 1) := dvd_pow_self 3 (by omega)
        have hmod3 : p % 3 = (p % 3 ^ (k - 1)) % 3 := (Nat.mod_mod_of_dvd p h3pow).symm
        rw [hmod3, hmod_pred]
        exact hr₀.2
      refine ⟨hchild.1, ?_⟩
      unfold isOddChildClass
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨hchild.2.1, hp3⟩
    · rintro ⟨hr, his⟩
      rw [coprimeClasses, Finset.mem_filter, Finset.mem_range] at hr
      unfold isOddChildClass at his
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at his
      let p := (2 * r - 1) / 3
      let r₀ := p % 3 ^ (k - 1)
      have h3p1 : 3 * p + 1 = 2 * r := by omega
      have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      have h3pow : 3 ∣ 3 ^ (k - 1) := dvd_pow_self 3 (by omega)
      have hr₀_mem : r₀ ∈ coprimeClasses (k - 1) := by
        rw [coprimeClasses, Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_⟩
        have hm3 : r₀ % 3 = p % 3 := Nat.mod_mod_of_dvd p h3pow
        rw [hm3]; exact his.2
      refine ⟨r₀, hr₀_mem, ?_⟩
      have hdiv := Nat.div_add_mod p (3 ^ (k - 1))
      have hcong : (3 * r₀ + 1) % 3 ^ k = (2 * r) % 3 ^ k := by
        rw [← h3p1]
        have hrearr : 3 * p + 1 = (p / 3 ^ (k - 1)) * 3 ^ k + (3 * r₀ + 1) := by
          calc 3 * p + 1
              = 3 * (3 ^ (k - 1) * (p / 3 ^ (k - 1)) + r₀) + 1 := by
                  dsimp [r₀]; rw [hdiv]
            _ = (p / 3 ^ (k - 1)) * (3 * 3 ^ (k - 1)) + (3 * r₀ + 1) := by ring
            _ = (p / 3 ^ (k - 1)) * 3 ^ k + (3 * r₀ + 1) := by rw [← hpow]
        rw [hrearr, Nat.mul_add_mod_self_right]
      have h2m := two_mul_oddChildMod_modEq (k := k) (r₀ := r₀)
      have hmod_eq : (2 * oddChildMod k r₀) % 3 ^ k = (2 * r) % 3 ^ k := h2m.trans hcong
      have h1 : oddChildMod k r₀ < 3 ^ k := by
        unfold oddChildMod; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hinv : (2 * oddChildMod k r₀ * inv2Mod3Pow k) % 3 ^ k =
          (2 * r * inv2Mod3Pow k) % 3 ^ k := by
        rw [Nat.mul_mod (2 * oddChildMod k r₀), hmod_eq, ← Nat.mul_mod]
      have hl : (2 * oddChildMod k r₀ * inv2Mod3Pow k) % 3 ^ k = oddChildMod k r₀ := by
        have heq : 2 * oddChildMod k r₀ * inv2Mod3Pow k =
            oddChildMod k r₀ * 3 ^ k + oddChildMod k r₀ := by
          calc _ = oddChildMod k r₀ * (2 * inv2Mod3Pow k) := by ring
            _ = oddChildMod k r₀ * (3 ^ k + 1) := by rw [two_mul_inv2Mod3Pow]
            _ = _ := by ring
        rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h1]
      have hr' : (2 * r * inv2Mod3Pow k) % 3 ^ k = r := by
        have heq : 2 * r * inv2Mod3Pow k = r * 3 ^ k + r := by
          calc _ = r * (2 * inv2Mod3Pow k) := by ring
            _ = r * (3 ^ k + 1) := by rw [two_mul_inv2Mod3Pow]
            _ = _ := by ring
        rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr.1]
      rw [hl, hr'] at hinv
      exact hinv
  rw [hsplit, ← himg, Finset.sum_image (fun x hx y hy hxy => oddChildMod_injOn hk hx hy hxy)]
  refine Finset.sum_congr rfl fun r₀ hr₀ => ?_
  have hchild := oddChildMod_mem_and_mod3 (k := k) (r₀ := r₀) hk
  rw [coprimeClasses, Finset.mem_filter, Finset.mem_range] at hr₀
  have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  let m := oddChildMod k r₀
  let p := (2 * m - 1) / 3
  have h3p1 : 3 * p + 1 = 2 * m := by dsimp [m, p]; have := hchild.2.1; omega
  have hmod_2m : (2 * m) % 3 ^ k = (3 * r₀ + 1) % 3 ^ k := two_mul_oddChildMod_modEq
  have hmod_lhs : (3 * p + 1) % 3 ^ k = 3 * (p % 3 ^ (k - 1)) + 1 := by
    have hdiv := Nat.div_add_mod p (3 ^ (k - 1))
    have hlt_rem : p % 3 ^ (k - 1) < 3 ^ (k - 1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hrearr : 3 * p + 1 = (p / 3 ^ (k - 1)) * 3 ^ k + (3 * (p % 3 ^ (k - 1)) + 1) := by
      rw [hpow]; linarith
    rw [hrearr, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by rw [hpow]; omega)]
  have hmod_rhs : (3 * r₀ + 1) % 3 ^ k = 3 * r₀ + 1 := Nat.mod_eq_of_lt (by rw [hpow]; omega)
  have hmod_pred : p % 3 ^ (k - 1) = r₀ := by
    rw [← h3p1] at hmod_2m
    rw [hmod_lhs, hmod_rhs] at hmod_2m
    omega
  have hp3 : p % 3 ≠ 0 := by
    have h3pow : 3 ∣ 3 ^ (k - 1) := dvd_pow_self 3 (by omega)
    have hmod3 : p % 3 = (p % 3 ^ (k - 1)) % 3 := (Nat.mod_mod_of_dvd p h3pow).symm
    rw [hmod3, hmod_pred]
    exact hr₀.2
  have his : isOddChildClass m = true := by
    unfold isOddChildClass
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨hchild.2.1, hp3⟩
  unfold dualCReal
  simp [m, p, his, hmod_pred]

/-- **Exact 0-th Fourier Mode Conservation Law (`kl_zeroth_mode_conservation`):**
Across EVERY level `k ≥ 2`, EVERY exponent `α : ℝ`, and arbitrary weights `lam mu : ℕ → ℝ`,
`∑ r ∈ coprimeClasses k, (2^(-α) * A(mul2Mod k r) + (3/2)^α * C r - A r) =
  (2^(-α) + (1/3) * (3/2)^α - 1) * (∑ r ∈ coprimeClasses k, A r) -
  (1/3) * (3/2)^α * (∑ r ∈ coprimeClasses k, mu r)`. -/
theorem kl_zeroth_mode_conservation (k : ℕ) (hk : 2 ≤ k) (α : ℝ) (lam mu : ℕ → ℝ) :
    ∑ r ∈ coprimeClasses k,
        ((2 : ℝ) ^ (-α) * dualAReal k lam mu (mul2Mod k r) +
          (3 / 2 : ℝ) ^ α * dualCReal k lam r - dualAReal k lam mu r) =
      ((2 : ℝ) ^ (-α) + (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ α - 1) *
          (∑ r ∈ coprimeClasses k, dualAReal k lam mu r) -
        (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ α * (∑ r ∈ coprimeClasses k, mu r) := by
  have h2_sum : ∑ r ∈ coprimeClasses k, dualAReal k lam mu (mul2Mod k r) =
      ∑ r ∈ coprimeClasses k, dualAReal k lam mu r := by
    nth_rw 2 [← image_mul2Mod_eq (by omega)]
    rw [Finset.sum_image (fun x hx y hy hxy => mul2Mod_injOn k hx hy hxy)]
  have hlam_sum : ∑ r ∈ coprimeClasses k, lam (r % 3 ^ (k - 1)) =
      3 * ∑ r₀ ∈ coprimeClasses (k - 1), lam r₀ := by
    nth_rw 1 [← biUnion_coprimeLifts_eq hk]
    rw [Finset.sum_biUnion pairwiseDisjoint_coprimeLifts, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₀ hr₀ => ?_
    exact sum_coprimeLifts_const_eq hk hr₀ (lam r₀) (fun r => lam (r % 3 ^ (k - 1))) fun r hr => by
      rw [(lifts_mem_iff.mp hr).2]
  have hC_sum : ∑ r ∈ coprimeClasses k, dualCReal k lam r = ∑ r₀ ∈ coprimeClasses (k - 1), lam r₀ :=
    oddChild_filter_sum_eq hk lam
  have hA_eq : ∑ r ∈ coprimeClasses k, dualAReal k lam mu r =
      3 * ∑ r₀ ∈ coprimeClasses (k - 1), lam r₀ + ∑ r ∈ coprimeClasses k, mu r := by
    unfold dualAReal
    rw [Finset.sum_add_distrib, hlam_sum]
  have hlam_s : ∑ r₀ ∈ coprimeClasses (k - 1), lam r₀ =
      (1 / 3 : ℝ) * (∑ r ∈ coprimeClasses k, dualAReal k lam mu r - ∑ r ∈ coprimeClasses k, mu r) := by
    linarith [hA_eq]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    h2_sum, hC_sum, hlam_s]
  ring

/-! ## 3. Universal Mean-Field Curve & Side B `α ∈ [1, 2]` Spectral Barrier -/

/-- Krasikov–Lagarias 0-th Fourier mode curve `f(t) = 2^(-t) + (1/3) * (3/2)^t`. -/
noncomputable def klMeanFieldCurve (t : ℝ) : ℝ :=
  (2 : ℝ) ^ (-t) + (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ t

private lemma klMeanFieldCurve_eq_exp (t : ℝ) :
    klMeanFieldCurve t = Real.exp ((-Real.log 2) * t) + (1 / 3 : ℝ) * Real.exp ((Real.log (3 / 2)) * t) := by
  unfold klMeanFieldCurve
  rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by norm_num)]
  ring_nf

private lemma klMeanFieldCurve_strictConvexOn : StrictConvexOn ℝ Set.univ klMeanFieldCurve := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  rw [klMeanFieldCurve_eq_exp, klMeanFieldCurve_eq_exp, klMeanFieldCurve_eq_exp]
  have hlog2_ne : (-Real.log 2 : ℝ) ≠ 0 := neg_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  have hne_exp : (-Real.log 2) * x ≠ (-Real.log 2) * y := fun h => hxy (mul_left_cancel₀ hlog2_ne h)
  have h1 := strictConvexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hne_exp ha hb hab
  have h2 := convexOn_exp.2 (Set.mem_univ (Real.log (3 / 2) * x)) (Set.mem_univ (Real.log (3 / 2) * y))
    ha.le hb.le hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  have h1' : Real.exp (-Real.log 2 * (a * x + b * y)) <
      a * Real.exp (-Real.log 2 * x) + b * Real.exp (-Real.log 2 * y) := by
    calc Real.exp (-Real.log 2 * (a * x + b * y))
        = Real.exp (a * (-Real.log 2 * x) + b * (-Real.log 2 * y)) := by ring_nf
      _ < a * Real.exp (-Real.log 2 * x) + b * Real.exp (-Real.log 2 * y) := h1
  have h2' : (1 / 3 : ℝ) * Real.exp (Real.log (3 / 2) * (a * x + b * y)) ≤
      a * ((1 / 3 : ℝ) * Real.exp (Real.log (3 / 2) * x)) +
        b * ((1 / 3 : ℝ) * Real.exp (Real.log (3 / 2) * y)) := by
    have hs : Real.exp (Real.log (3 / 2) * (a * x + b * y)) ≤
        a * Real.exp (Real.log (3 / 2) * x) + b * Real.exp (Real.log (3 / 2) * y) := by
      calc Real.exp (Real.log (3 / 2) * (a * x + b * y))
          = Real.exp (a * (Real.log (3 / 2) * x) + b * (Real.log (3 / 2) * y)) := by ring_nf
        _ ≤ a * Real.exp (Real.log (3 / 2) * x) + b * Real.exp (Real.log (3 / 2) * y) := h2
    linarith
  linarith

private lemma klMeanFieldCurve_one : klMeanFieldCurve 1 = 1 := by
  unfold klMeanFieldCurve; norm_num

private lemma klMeanFieldCurve_two : klMeanFieldCurve 2 = 1 := by
  unfold klMeanFieldCurve; norm_num

/-- **Universal Mean-Field Feasibility on `α < 1` (`kl_mean_field_pos_of_lt_one`):**
For EVERY `α < 1`, `1 < 2^(-α) + (1/3) * (3/2)^α`. -/
theorem kl_mean_field_pos_of_lt_one {α : ℝ} (hα : α < 1) :
    1 < (2 : ℝ) ^ (-α) + (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ α := by
  change 1 < klMeanFieldCurve α
  have h2α : 0 < 2 - α := by linarith
  have ha_pos : 0 < (1 : ℝ) / (2 - α) := div_pos zero_lt_one h2α
  have hb_pos : 0 < (1 - α) / (2 - α) := div_pos (by linarith) h2α
  have hab : (1 : ℝ) / (2 - α) + (1 - α) / (2 - α) = 1 := by
    field_simp [h2α.ne']; ring
  have hcomb : ((1 : ℝ) / (2 - α)) • α + ((1 - α) / (2 - α)) • (2 : ℝ) = 1 := by
    simp only [smul_eq_mul]
    field_simp [h2α.ne']
    ring
  have hsc := klMeanFieldCurve_strictConvexOn.2 (Set.mem_univ α) (Set.mem_univ (2 : ℝ))
    (by linarith) ha_pos hb_pos hab
  change klMeanFieldCurve (((1 : ℝ) / (2 - α)) • α + ((1 - α) / (2 - α)) • (2 : ℝ)) <
    ((1 : ℝ) / (2 - α)) • klMeanFieldCurve α + ((1 - α) / (2 - α)) • klMeanFieldCurve (2 : ℝ) at hsc
  rw [hcomb, klMeanFieldCurve_one, klMeanFieldCurve_two] at hsc
  simp only [smul_eq_mul] at hsc
  have hlt : (1 : ℝ) / (2 - α) * 1 < (1 : ℝ) / (2 - α) * klMeanFieldCurve α := by
    linarith
  exact (mul_lt_mul_iff_right₀ ha_pos).mp hlt

/-- For EVERY `α ∈ [1, 2]`, `2^(-α) + (1/3) * (3/2)^α ≤ 1`. -/
theorem kl_mean_field_le_one_on_one_two {α : ℝ} (h1 : 1 ≤ α) (h2 : α ≤ 2) :
    (2 : ℝ) ^ (-α) + (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ α ≤ 1 := by
  change klMeanFieldCurve α ≤ 1
  rcases eq_or_lt_of_le h1 with rfl | h1'
  · exact le_of_eq klMeanFieldCurve_one
  rcases eq_or_lt_of_le h2 with rfl | h2'
  · exact le_of_eq klMeanFieldCurve_two
  have ha_pos : 0 < 2 - α := by linarith
  have hb_pos : 0 < α - 1 := by linarith
  have hab : (2 - α) + (α - 1) = 1 := by ring
  have hcomb : (2 - α) • (1 : ℝ) + (α - 1) • (2 : ℝ) = α := by
    simp only [smul_eq_mul]; ring
  have hsc := klMeanFieldCurve_strictConvexOn.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (2 : ℝ))
    (by norm_num) ha_pos hb_pos hab
  change klMeanFieldCurve ((2 - α) • (1 : ℝ) + (α - 1) • (2 : ℝ)) <
    (2 - α) • klMeanFieldCurve (1 : ℝ) + (α - 1) • klMeanFieldCurve (2 : ℝ) at hsc
  rw [hcomb, klMeanFieldCurve_one, klMeanFieldCurve_two] at hsc
  simp only [smul_eq_mul] at hsc
  linarith

/-- **Side B Universal Spectral Barrier (`kl_dual_lp_infeasible_on_one_two`):**
For EVERY modulus level `k ≥ 2`, EVERY exponent `α ∈ [1, 2]`, and ALL non-negative weights
`lam mu : ℕ → ℝ`, it is **impossible** for every `r ∈ coprimeClasses k` to satisfy the strict
Krasikov–Lagarias dual inequality `A_r < 2^(-α) A_{2r} + (3/2)^α C_r`. -/
theorem kl_dual_lp_infeasible_on_one_two (k : ℕ) (hk : 2 ≤ k) (α : ℝ) (h1 : 1 ≤ α) (h2 : α ≤ 2)
    (lam mu : ℕ → ℝ) (hlam : ∀ r₀, 0 ≤ lam r₀) (hmu : ∀ r, 0 ≤ mu r) :
    ¬ ∀ r ∈ coprimeClasses k,
        dualAReal k lam mu r <
          (2 : ℝ) ^ (-α) * dualAReal k lam mu (mul2Mod k r) + (3 / 2 : ℝ) ^ α * dualCReal k lam r := by
  intro hall
  have hnonempty : (coprimeClasses k).Nonempty := by
    refine ⟨1, ?_⟩
    rw [coprimeClasses, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.one_lt_pow (by omega) (by decide), by decide⟩
  have hsum_pos : 0 < ∑ r ∈ coprimeClasses k,
      ((2 : ℝ) ^ (-α) * dualAReal k lam mu (mul2Mod k r) +
        (3 / 2 : ℝ) ^ α * dualCReal k lam r - dualAReal k lam mu r) :=
    Finset.sum_pos (fun r hr => sub_pos.mpr (hall r hr)) hnonempty
  rw [kl_zeroth_mode_conservation k hk α lam mu] at hsum_pos
  have hf_le : (2 : ℝ) ^ (-α) + (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ α - 1 ≤ 0 := by
    linarith [kl_mean_field_le_one_on_one_two h1 h2]
  have hA_nonneg : 0 ≤ ∑ r ∈ coprimeClasses k, dualAReal k lam mu r :=
    Finset.sum_nonneg fun r _ => add_nonneg (hlam _) (hmu _)
  have hmu_nonneg : 0 ≤ ∑ r ∈ coprimeClasses k, mu r := Finset.sum_nonneg fun r _ => hmu _
  have h32_pos : 0 ≤ (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ α := by positivity
  have ht1 : ((2 : ℝ) ^ (-α) + (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ α - 1) *
      (∑ r ∈ coprimeClasses k, dualAReal k lam mu r) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hf_le hA_nonneg
  have ht2 : 0 ≤ (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ α * (∑ r ∈ coprimeClasses k, mu r) :=
    mul_nonneg h32_pos hmu_nonneg
  linarith

/-! ## 4. Universal Symbolic `k₀ → k ≥ k₀` Certificate Lifting & Mod-9 Analytic Reachability -/

private lemma coprime_mod_lower {k₀ k r : ℕ} (hk₀ : 1 ≤ k₀) (_hle : k₀ ≤ k)
    (hr : r ∈ coprimeClasses k) : r % 3 ^ k₀ ∈ coprimeClasses k₀ := by
  rw [coprimeClasses, Finset.mem_filter, Finset.mem_range] at hr ⊢
  refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_⟩
  have hdvd : 3 ∣ 3 ^ k₀ := dvd_pow_self 3 (by omega)
  rw [Nat.mod_mod_of_dvd r hdvd]
  exact hr.2

private lemma mul2Mod_mod_lower {k₀ k r : ℕ} (hle : k₀ ≤ k) :
    mul2Mod k r % 3 ^ k₀ = mul2Mod k₀ (r % 3 ^ k₀) := by
  unfold mul2Mod
  have hdvd : 3 ^ k₀ ∣ 3 ^ k := Nat.pow_dvd_pow 3 hle
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod 2 r, Nat.mul_mod 2 (r % 3 ^ k₀), Nat.mod_mod]

private lemma isOddChildClass_mod_lower {k₀ _k r : ℕ} (hk₀ : 2 ≤ k₀) :
    isOddChildClass r = isOddChildClass (r % 3 ^ k₀) := by
  have hdvd3 : 3 ∣ 3 ^ k₀ := dvd_pow_self 3 (by omega)
  have hdvd9 : 9 ∣ 3 ^ k₀ := by
    have : 3 ^ 2 ∣ 3 ^ k₀ := Nat.pow_dvd_pow 3 hk₀
    simpa using this
  have hmod3 : (r % 3 ^ k₀) % 3 = r % 3 := Nat.mod_mod_of_dvd r hdvd3
  have hmod9 : (r % 3 ^ k₀) % 9 = r % 9 := Nat.mod_mod_of_dvd r hdvd9
  unfold isOddChildClass
  rw [hmod3]
  by_cases hr3 : r % 3 = 2
  · have hdiv : ((2 * r - 1) / 3) % 3 = ((2 * (r % 3 ^ k₀) - 1) / 3) % 3 := by
      have hr9 : r = 9 * (r / 9) + r % 9 := (Nat.div_add_mod r 9).symm
      have hr0_9 : r % 3 ^ k₀ = 9 * ((r % 3 ^ k₀) / 9) + r % 9 := by
        rw [← hmod9]; exact (Nat.div_add_mod (r % 3 ^ k₀) 9).symm
      have hr9_mod3 : (r % 9) % 3 = 2 := by omega
      have h2r : (2 * r - 1) / 3 = 6 * (r / 9) + (2 * (r % 9) - 1) / 3 := by omega
      have h2r0 : (2 * (r % 3 ^ k₀) - 1) / 3 = 6 * ((r % 3 ^ k₀) / 9) + (2 * (r % 9) - 1) / 3 := by
        omega
      rw [h2r, h2r0]
      omega
    rw [hdiv]
  · simp [hr3]

private lemma oddChild_pred_mod_lower {k₀ r : ℕ} (hk₀ : 2 ≤ k₀) (hr3 : r % 3 = 2) :
    ((2 * r - 1) / 3) % 3 ^ (k₀ - 1) = ((2 * (r % 3 ^ k₀) - 1) / 3) % 3 ^ (k₀ - 1) := by
  have hpow : 3 ^ k₀ = 3 * 3 ^ (k₀ - 1) := by
    conv_lhs => rw [show k₀ = (k₀ - 1) + 1 by omega, pow_succ, mul_comm]
  have hdiv : r = 3 ^ k₀ * (r / 3 ^ k₀) + r % 3 ^ k₀ := (Nat.div_add_mod r (3 ^ k₀)).symm
  have hr0_3 : (r % 3 ^ k₀) % 3 = 2 := by
    rw [Nat.mod_mod_of_dvd r (dvd_pow_self 3 (by omega))]; exact hr3
  have hlt : 1 ≤ 2 * (r % 3 ^ k₀) := by omega
  have hlt_r : 1 ≤ 2 * r := by omega
  have h3p1 : 2 * r - 1 = 3 * (2 * (r / 3 ^ k₀) * 3 ^ (k₀ - 1)) + (2 * (r % 3 ^ k₀) - 1) := by
    zify [hlt, hlt_r]
    nth_rw 1 [hdiv, hpow]
    push_cast
    ring
  have h2r_eq : (2 * r - 1) / 3 = 2 * (r / 3 ^ k₀) * 3 ^ (k₀ - 1) + (2 * (r % 3 ^ k₀) - 1) / 3 := by
    rw [h3p1, Nat.mul_add_div (by decide)]
  rw [h2r_eq, Nat.mul_add_mod_self_right]

/-- **Universal Symbolic Certificate Lifting (`kl_cert_lifts_to_all_ge`):**
Any feasible integer dual LP certificate at base level `k₀ ≥ 2` (`checkBinPow (lpRowCheck k₀ ...) d₀ 0 = true`)
lifts modulo `3^(k₀-1)` and `3^k₀` to satisfy EVERY dual LP row invariant for **every `k ≥ k₀`**. -/
theorem kl_cert_lifts_to_all_ge {k₀ d₀ D N₂ N₃₂ maxA : ℕ}
    (hk₀ : 2 ≤ k₀) (hB : 3 ^ k₀ ≤ 2 ^ d₀)
    (lamTree muTree : BitTrie ℕ)
    (hcert : checkBinPow (lpRowCheck k₀ D N₂ N₃₂ maxA lamTree muTree) d₀ 0 = true) :
    ∀ k : ℕ, k₀ ≤ k → ∀ r ∈ coprimeClasses k,
      let A_lift := fun m => trieGet lamTree ((m % 3 ^ k₀) % 3 ^ (k₀ - 1)) + trieGet muTree (m % 3 ^ k₀)
      let C_lift := fun m =>
        if isOddChildClass m then trieGet lamTree (((2 * m - 1) / 3) % 3 ^ (k₀ - 1)) else 0
      A_lift r ≤ maxA ∧ D * A_lift r + 1 ≤ N₂ * A_lift (mul2Mod k r) + N₃₂ * C_lift r := by
  intro k hle r hr
  have hr₀_mem := coprime_mod_lower (by omega : 1 ≤ k₀) hle hr
  rw [coprimeClasses, Finset.mem_filter, Finset.mem_range] at hr₀_mem
  have hr₀_flt := hr₀_mem.1
  have hr₀_mod3 := hr₀_mem.2
  have hrow := checkBinPow_lt_bound hcert hB (r % 3 ^ k₀) hr₀_flt
  unfold lpRowCheck at hrow
  have hcond : (decide (r % 3 ^ k₀ < 3 ^ k₀) && decide ((r % 3 ^ k₀) % 3 ≠ 0)) = true := by
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true hr₀_flt, decide_eq_true hr₀_mod3⟩
  simp only [hcond, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hrow
  have hA_r : trieGet lamTree ((r % 3 ^ k₀) % 3 ^ (k₀ - 1)) + trieGet muTree (r % 3 ^ k₀) =
      dualA k₀ lamTree muTree (r % 3 ^ k₀) := rfl
  have hA_2r : trieGet lamTree (((mul2Mod k r) % 3 ^ k₀) % 3 ^ (k₀ - 1)) +
      trieGet muTree ((mul2Mod k r) % 3 ^ k₀) =
      dualA k₀ lamTree muTree ((2 * (r % 3 ^ k₀)) % 3 ^ k₀) := by
    rw [mul2Mod_mod_lower hle]; rfl
  have hC_r : (if isOddChildClass r then trieGet lamTree (((2 * r - 1) / 3) % 3 ^ (k₀ - 1)) else 0) =
      dualC k₀ lamTree (r % 3 ^ k₀) := by
    rw [isOddChildClass_mod_lower (_k := k) hk₀]
    unfold dualC
    split_ifs with his
    · unfold isOddChildClass at his
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at his
      have hdvd_k0 : 3 ∣ 3 ^ k₀ := dvd_pow_self 3 (show k₀ ≠ 0 by omega)
      have hr3 : r % 3 = 2 := by
        rw [← Nat.mod_mod_of_dvd r hdvd_k0]; exact his.1
      rw [oddChild_pred_mod_lower hk₀ hr3]
    · rfl
  dsimp only
  rw [hA_r, hA_2r, hC_r]
  exact hrow

private def symLamMod9 : BitTrie ℕ :=
  (.node (.leaf 2516) (.leaf 1858))

private def symMuMod9 : BitTrie ℕ :=
  (.node (.node (.node (.leaf 1848) (.leaf 1372)) (.leaf 2082)) (.node (.node (.leaf 1546) .empty) .empty))

private theorem sym_mod9_cert_ok :
    checkBinPow (lpRowCheck 2 1000000 742261 1190472 4598 symLamMod9 symMuMod9) 4 0 = true := by
  rfl

/-- **Symbolic `∀ k ≥ 2` Mod-9 Lifted Dual & Analytic Reachability (`kl_symbolic_all_k_mod9_reachability`):**
Establishes BOTH:
1. For **every `k ≥ 2`** and every `r ∈ coprimeClasses k`, the lifted 6-value mod-9 weight satisfies
   `A r ≤ 4598` and `1000000 * A r + 1 ≤ 742261 * A (mul2Mod k r) + 1190472 * C r`;
2. Unconditional reachability lower bound `reachCount X ≥ (1 / (1000000 * 4598)) * X^(43/100)` for all `X ≥ 1`. -/
theorem kl_symbolic_all_k_mod9_reachability :
    (∀ k : ℕ, 2 ≤ k → ∀ r ∈ coprimeClasses k,
      let A_lift := fun m => trieGet symLamMod9 ((m % 9) % 3) + trieGet symMuMod9 (m % 9)
      let C_lift := fun m =>
        if isOddChildClass m then trieGet symLamMod9 (((2 * m - 1) / 3) % 3) else 0
      A_lift r ≤ 4598 ∧ 1000000 * A_lift r + 1 ≤ 742261 * A_lift (mul2Mod k r) + 1190472 * C_lift r) ∧
    (∀ X : ℕ, 1 ≤ X →
      ((1 : ℝ) / ((1000000 : ℝ) * (4598 : ℝ))) * (X : ℝ) ^ ((43 : ℝ) / (100 : ℝ)) ≤
        (reachCount X : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro k hk r hr
    simpa using kl_cert_lifts_to_all_ge (k₀ := 2) (d₀ := 4) (D := 1000000)
      (N₂ := 742261) (N₃₂ := 1190472) (maxA := 4598)
      (by decide) (by decide) symLamMod9 symMuMod9 sym_mod9_cert_ok k hk r hr
  · exact krasikov_lagarias_dual_lp_reachability_bound
      2 4 1000000 742261 1190472 4598 43 100 symLamMod9 symMuMod9
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by norm_num) (by norm_num) sym_mod9_cert_ok

end KrasikovLagarias.ZModSpectralDual
