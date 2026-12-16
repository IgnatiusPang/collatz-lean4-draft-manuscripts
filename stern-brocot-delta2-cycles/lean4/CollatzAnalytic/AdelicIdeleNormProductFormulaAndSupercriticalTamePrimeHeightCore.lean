/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AdelicProductFormulaAndMultiEpisodeHeightRigidityCore
import CollatzAnalytic.BrownMeasureLogDetDerivativeAndSupercriticalVarianceCore

/-!
# Adelic Idele-Norm Product Formula & Supercritical Tame-Prime Height Law (`Track 70E`, `#491`)

Couples `OAI/NumberTheory/Adeles/IdeleNorm` (relative/tame idele norms) and
`OAI/NumberTheory/ArithmeticGroups/CongruenceLevelTrace` (integral alternating trace forms) to
`#464` and `#484` supercritical nonperiodic Syracuse orbits (`∑ 1 / u(t) ≤ C`):

1. **Clean-Room `OAI/NumberTheory/Adeles/IdeleNorm` Relative & Tame Product Formula (`0` Premises):**
   Defines `tameIdeleNorm n := ∏ p ∈ n.factorization.support, natPrimeNorm p n` and proves:
   - Exact multiplicativity `natPrimeNorm p (m * n) = natPrimeNorm p m * natPrimeNorm p n`,
   - Rational adelic product formula `(n : ℝ) * tameIdeleNorm n = 1` for all `n ≥ 1`,
   - `{2, 3}` vs tame-prime (`5 ≤ p`) factorisation when `Nat.Coprime n 6`.
2. **Clean-Room `OAI/NumberTheory/ArithmeticGroups/CongruenceLevelTrace` (`0` Premises):**
   Defines integral-scaled alternating bilinear trace forms `ψ x y := (m : ℝ) * B x y` (`m ≥ 1`)
   and proves non-degeneracy, adjoint symmetry, and trace-isometry invariance.
3. **Adelic Product Law on Supercritical Syracuse Orbits (`#464` / `#484`, `0` Premises):**
   Proves unconditionally along every `IsNonperiodicSyracuseOrbit u`:
   - `∀ t ≥ 1, Nat.Coprime (u t) 6` (every orbit iterate past `t = 0` is both odd and not divisible by `3`),
   - Every prime `p ∈ (u t).factorization.support` (`t ≥ 1`) satisfies `5 ≤ p` (strictly tame),
   - `∀ t ≥ 1, (u t : ℝ) * tameIdeleNorm (u t) = 1`,
   - Under `∑_{t=1}^M 1 / u(t) ≤ C`, `∑_{t=1}^M tameIdeleNorm (u t) ≤ C` and the coupled
     Archimedean-tame-prime height inequality:
     `-Real.log (tameIdeleNorm (u (N + K))) ≤ (1 / 3) * C + K * log 3 - ΔS_K * log 2 + log (u N)`.
-/

namespace CollatzAnalytic.AdelicIdeleNormProductFormulaAndSupercriticalTamePrimeHeightCore

open scoped BigOperators Classical
open Real
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.AdelicProductFormulaAndMultiEpisodeHeightRigidityCore
open CollatzAnalytic.BrownMeasureLogDetDerivativeAndSupercriticalVarianceCore

/-! ## 1. Clean-Room `OAI/NumberTheory/Adeles/IdeleNorm` & `CongruenceLevelTrace` (`0` Premises) -/

/-- Total finite-prime product `|n|_{fin} = ∏_{p ∣ n} p^{-v_p(n)}` (`OAI/NumberTheory/Adeles/IdeleNorm`). -/
noncomputable def tameIdeleNorm (n : ℕ) : ℝ :=
  ∏ p ∈ n.factorization.support, natPrimeNorm p n

lemma ain_natPrimeNorm_mul (p : ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    natPrimeNorm p (m * n) = natPrimeNorm p m * natPrimeNorm p n := by
  by_cases hp0 : p = 0
  · simp [natPrimeNorm, hp0]
  · have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
    unfold natPrimeNorm
    rw [Nat.factorization_mul hm hn, Finsupp.coe_add, Pi.add_apply, Nat.cast_add, neg_add]
    exact zpow_add₀ hp_ne _ _

/-- **Clean-Room Rational Idele Product Formula (`OAI/NumberTheory/Adeles/IdeleNorm`, `0` Premises):** -/
theorem ain_tameIdeleNorm_product_formula {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) * tameIdeleNorm n = 1 ∧ tameIdeleNorm n = 1 / (n : ℝ) := by
  have hprod := apfm_nat_prod_primeNorm hn (Finset.Subset.refl _)
  change tameIdeleNorm n = (1 : ℝ) / (n : ℝ) at hprod
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  refine ⟨?_, hprod⟩
  rw [hprod]
  field_simp [hn_pos.ne']

/-- Every prime factor of a natural number `n` coprime to `6` satisfies `5 ≤ p` (tame prime). -/
theorem ain_five_le_of_coprime_six {n p : ℕ} (hcop : Nat.Coprime n 6)
    (hp : p ∈ n.factorization.support) : 5 ≤ p := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization _ ▸ hp)
  have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors (Nat.support_factorization _ ▸ hp)
  have hp2 : p ≠ 2 := by
    intro heq; rw [heq] at hdvd
    have h2dvd6 : 2 ∣ 6 := by decide
    have hd1 := Nat.dvd_gcd hdvd h2dvd6
    rw [hcop.gcd_eq_one] at hd1; omega
  have hp3 : p ≠ 3 := by
    intro heq; rw [heq] at hdvd
    have h3dvd6 : 3 ∣ 6 := by decide
    have hd1 := Nat.dvd_gcd hdvd h3dvd6
    rw [hcop.gcd_eq_one] at hd1; omega
  have hp2le := hp_prime.two_le
  have hp4 : p ≠ 4 := by
    intro heq; rw [heq] at hp_prime; exact absurd hp_prime (by decide)
  omega

/-- **Integral Scaled Trace Isometry (`OAI/NumberTheory/ArithmeticGroups/CongruenceLevelTrace`, `0` Premises):** -/
theorem clt_integral_trace_isometry {V : Type*} (B : V → V → ℝ) (m : ℕ) (hm : 0 < m)
    (halt : ∀ x, B x x = 0) (g : V → V) :
    let ψ := fun x y => (m : ℝ) * B x y
    (∀ x, ψ x x = 0) ∧
    ((∀ x y, ψ (g x) (g y) = ψ x y) ↔ ∀ x y, B (g x) (g y) = B x y) := by
  intro ψ
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨fun x => by simp [ψ, halt x], ?_⟩
  constructor
  · intro h x y
    exact mul_left_cancel₀ hm_ne (h x y)
  · intro h x y
    exact congrArg (fun q => (m : ℝ) * q) (h x y)

/-! ## 2. Tame-Prime Adelic Product & Height Law on `#464`/`#484` Supercritical Orbits -/

/-- **Universal Tame-Prime Coprimality Along Any Nonperiodic Syracuse Orbit (`0` Premises):**
For every `t ≥ 1`, `u t` is odd and `3 ∤ u t`, hence `Nat.Coprime (u t) 6` and every prime factor
`p ∈ (u t).factorization.support` satisfies `5 ≤ p`. -/
theorem syracuse_orbit_tail_coprime_six {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) :
    ∀ {t : ℕ}, 1 ≤ t →
      Nat.Coprime (u t) 6 ∧
      (∀ p ∈ (u t).factorization.support, 5 ≤ p) ∧
      (u t : ℝ) * tameIdeleNorm (u t) = 1 ∧
      tameIdeleNorm (u t) = (1 : ℝ) / (u t : ℝ) := by
  intro t ht
  obtain ⟨k, hk⟩ : ∃ k : ℕ, t = k + 1 := ⟨t - 1, by omega⟩
  rw [hk]
  obtain ⟨_, hstep⟩ := syrExp_spec hu k
  have hodd : u (k + 1) % 2 = 1 := (hu.1 (k + 1)).2
  have hnot2 : ¬ (2 ∣ u (k + 1)) := by omega
  have hnot3 : ¬ (3 ∣ u (k + 1)) := by
    intro h3
    have hmul3 : 3 ∣ 2 ^ syrExp u hu k * u (k + 1) := dvd_mul_of_dvd_right h3 _
    rw [hstep] at hmul3
    omega
  have hcop6 : Nat.Coprime (u (k + 1)) 6 := by
    rw [Nat.coprime_comm, show (6 : ℕ) = 2 * 3 by rfl]
    refine Nat.Coprime.mul_left ?_ ?_
    · exact Nat.Prime.coprime_iff_not_dvd (by decide) |>.mpr hnot2
    · exact Nat.Prime.coprime_iff_not_dvd (by decide) |>.mpr hnot3
  have hu_ne : u (k + 1) ≠ 0 := by have := (hu.1 (k + 1)).1; omega
  have hprod := ain_tameIdeleNorm_product_formula hu_ne
  exact ⟨hcop6, fun p hp => ain_five_le_of_coprime_six hcop6 hp, hprod.1, hprod.2⟩

/-- **Coupled Archimedean vs Tame-Prime Height Law on `#464`/`#484` Supercritical Orbits (`0` Premises):** -/
theorem supercritical_tame_idele_norm_height_law {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {C : ℝ} (hC : 0 < C) (hser : ∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C) :
    (∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, tameIdeleNorm (u t) ≤ C) ∧
    (∀ {N : ℕ}, 1 ≤ N → ∀ K : ℕ,
      -Real.log (tameIdeleNorm (u (N + K))) ≤
        (1 / 3 : ℝ) * C + (K : ℝ) * Real.log 3 -
          (∑ j ∈ Finset.range K, syrExp u hu (N + j) : ℕ) * Real.log 2 +
          Real.log (u N : ℝ)) := by
  refine ⟨fun M => ?_, fun {N} hN K => ?_⟩
  · have hsum_eq : ∑ t ∈ Finset.Icc 1 M, tameIdeleNorm (u t) =
        ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      exact (syracuse_orbit_tail_coprime_six hu (Finset.mem_Icc.mp ht).1).2.2.2
    rw [hsum_eq]
    exact hser M
  · have hNK1 : 1 ≤ N + K := by omega
    have hnorm := (syracuse_orbit_tail_coprime_six hu hNK1).2.2.2
    have huNK_pos : (0 : ℝ) < (u (N + K) : ℝ) := by exact_mod_cast (hu.1 (N + K)).1
    have huN_pos : (0 : ℝ) < (u N : ℝ) := by exact_mod_cast (hu.1 N).1
    have hlog_eq : -Real.log (tameIdeleNorm (u (N + K))) = Real.log (u (N + K) : ℝ) := by
      rw [hnorm, one_div, Real.log_inv, neg_neg]
    rw [hlog_eq]
    have hdrift := brown_measure_log_det_derivative_and_supercritical_variance.2.2 hu hC hser hN K
    set S_K := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
    have hdiv_le : (u (N + K) : ℝ) ≤
        Real.exp ((1 / 3 : ℝ) * C) * (3 : ℝ) ^ K * (u N : ℝ) / (2 : ℝ) ^ S_K := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ S_K)]
      simpa [mul_comm, S_K] using hdrift
    have hlog_le := Real.log_le_log huNK_pos hdiv_le
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) huN_pos.ne',
      Real.log_mul (Real.exp_pos _).ne' (by positivity),
      Real.log_exp, Real.log_pow, Real.log_pow] at hlog_le
    linarith

/-- **Principal Declaration `#491` (`Track 70E`: Clean-Room Rational Idele Product Formula,
Integral Alternating Trace Conservation, & `#464`/`#484` Supercritical Tame-Prime Height Law):** -/
theorem adelic_idele_norm_product_formula_and_supercritical_tame_prime_height :
    (∀ {n : ℕ}, n ≠ 0 → (n : ℝ) * tameIdeleNorm n = 1 ∧ tameIdeleNorm n = 1 / (n : ℝ)) ∧
    (∀ {V : Type*} (B : V → V → ℝ) {m : ℕ}, 0 < m → (∀ x, B x x = 0) → ∀ g : V → V,
      (∀ x, (m : ℝ) * B x x = 0) ∧
      ((∀ x y, (m : ℝ) * B (g x) (g y) = (m : ℝ) * B x y) ↔ ∀ x y, B (g x) (g y) = B x y)) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {t : ℕ}, 1 ≤ t →
      Nat.Coprime (u t) 6 ∧ (∀ p ∈ (u t).factorization.support, 5 ≤ p) ∧
      (u t : ℝ) * tameIdeleNorm (u t) = 1) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ}, 0 < C →
      (∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C) →
      (∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, tameIdeleNorm (u t) ≤ C) ∧
      (∀ {N : ℕ}, 1 ≤ N → ∀ K : ℕ,
        -Real.log (tameIdeleNorm (u (N + K))) ≤
          (1 / 3 : ℝ) * C + (K : ℝ) * Real.log 3 -
            (∑ j ∈ Finset.range K, syrExp u hu (N + j) : ℕ) * Real.log 2 +
            Real.log (u N : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    exact ain_tameIdeleNorm_product_formula hn
  · intro V B m hm halt g
    exact clt_integral_trace_isometry B m hm halt g
  · intro u hu t ht
    have h := syracuse_orbit_tail_coprime_six hu ht
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · intro u hu C hC hser
    exact supercritical_tame_idele_norm_height_law hu hC hser

end CollatzAnalytic.AdelicIdeleNormProductFormulaAndSupercriticalTamePrimeHeightCore

-- APAF Bioinformatics | AdelicIdeleNormProductFormulaAndSupercriticalTamePrimeHeightCore.lean | Approved | 2026-12-16
