/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.KirchhoffOperatorNilpotencyBase
import CollatzAnalytic.ModThreePowMartingaleOrthogonalityAndSingularityCore

/-!
# Universal `r`-Step Rank-`1` Nilpotency, Spectrum `{1, 0}`, & `#389` Bridge (`#623`)

Completes Extension A on top of `KirchhoffOperatorNilpotencyBase` and
`ModThreePowMartingaleOrthogonalityAndSingularityCore` (`#389`) unconditionally (`0` extra axioms,
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides) for all `r ≥ 1` and all
`c : ℤ` with `c % 3 ≠ 0`:

1. **`kirchhoffOp_preserves_coprimeMean`:** Exact mean conservation under `K_r^{(c)}`.
2. **`kirchhoffOp_iterate_r_eq_rank_one`, `kirchhoffOp_iterate_idempotent`, &
   `kirchhoffOp_spectrum_zero_or_one`:** `r`-step rank-`1` nilpotency
   `(K_r^{(c)})^[r] f y = h_r^{(c)}(y) * coprimeMean r f`, idempotency, fixed-point invariance,
   and exact spectrum `{1, 0, ..., 0}`.
3. **`kirchhoffWeight_odd_c_conjugacy` & `kirchhoffWeight_pos_one_eq_two_div_21_towerEigVec`:**
   Proves `h_r^{(c)}(c y mod 3^r) = h_r^{(+1)}(y)` and `h_r^{(+1)}(y) = (2 / 21) * towerEigVec r y`,
   inheriting `#389` / `DE-0136` exponential growth `max h_r^{(c)} ≥ (44 / 21) * (3 / 2)^(r - 2)`
   for every `3 ∤ c` and `r ≥ 2`.
4. **Principal Declaration `#623`:**
   `kirchhoff_operator_universal_nilpotency_conjugacy_and_tower_bridge_core` (with explicit
   `collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.KirchhoffOperatorNilpotencyCore

open scoped BigOperators
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.TwoPowOrderModThreePowLTEBase
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.ModThreePowMartingaleOrthogonalityAndSingularityCore
open CollatzAnalytic.KirchhoffOperatorNilpotencyBase

/-! ## 1. Stationary Weight `h_r^{(c)}` & `r = 1` Base Case -/

/-- Exact stationary density vector `h_r^{(c)} = (K_r^{(c)})^[r] 1`. -/
noncomputable def kirchhoffWeight (c : ℤ) (r : ℕ) : ℕ → ℝ :=
  (kirchhoffOp c r)^[r] (fun _ => 1)

lemma coprimeMean_fibreAvg {r : ℕ} (hr : 1 ≤ r) (f : ℕ → ℝ) :
    coprimeMean r (fibreAvg (r + 1) f) = coprimeMean (r + 1) f := by
  have hsum : ∑ r₀ ∈ coprimeClasses r, fibreAvg (r + 1) f r₀ =
      (1 / 3 : ℝ) * ∑ x ∈ coprimeClasses (r + 1), f x := by
    rw [sum_coprimeClasses_succ hr f, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₀ hr₀ => ?_
    have hlt : r₀ < 3 ^ r := (mem_coprimeClasses_iff.mp hr₀).1
    unfold fibreAvg
    rw [Nat.add_sub_cancel, Nat.mod_eq_of_lt hlt]
  have hcard_r : (coprimeClasses r).card = 2 * 3 ^ (r - 1) := coprimeClasses_card hr
  have hcard_r1 : (coprimeClasses (r + 1)).card = 2 * 3 ^ r := coprimeClasses_card (by omega)
  have hcard_rel : ((coprimeClasses (r + 1)).card : ℝ) = 3 * ((coprimeClasses r).card : ℝ) := by
    rw [hcard_r, hcard_r1]; push_cast
    have hr_eq : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hr_eq, pow_succ']
    ring
  have hne : ((coprimeClasses r).card : ℝ) ≠ 0 := by rw [hcard_r]; positivity
  unfold coprimeMean
  rw [hsum, hcard_rel]
  field_simp [hne]

lemma kirchhoffOp_one_pos_one_formula (f : ℕ → ℝ) (y : ℕ) :
    kirchhoffOp 1 1 f y =
      (match y % 3 with | 1 => (2 / 3 : ℝ) | 2 => (4 / 3 : ℝ) | _ => 0) * coprimeMean 1 f := by
  have hc1 : coprimeClasses 1 = {1, 2} := by decide
  have hmean : coprimeMean 1 f = (f 1 + f 2) / 2 := by
    unfold coprimeMean; rw [hc1, Finset.sum_insert (by simp), Finset.sum_singleton]
    norm_num
  have hrange3 : (Finset.range 3 : Finset ℕ) = {0, 1, 2} := by decide
  have hIcc6 : (Finset.Icc 1 6 : Finset ℕ) = {1, 2, 3, 4, 5, 6} := by decide
  rw [hmean]
  unfold kirchhoffOp
  simp only [pow_one, show (2 * 3 : ℕ) = 6 by decide, hrange3, hIcc6,
    Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4, 5, 6} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5, 6} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5, 6} : Finset ℕ)),
    Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6} : Finset ℕ)),
    Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6} : Finset ℕ)),
    Finset.sum_singleton]
  have hy_cases : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  rcases hy_cases with h | h | h <;> simp [h, intModThreePow] <;> ring

lemma kirchhoffWeight_one_pos_one (y : ℕ) :
    kirchhoffWeight 1 1 y =
      match y % 3 with | 1 => (2 / 3 : ℝ) | 2 => (4 / 3 : ℝ) | _ => 0 := by
  unfold kirchhoffWeight
  simp only [Function.iterate_one]
  rw [kirchhoffOp_one_pos_one_formula]
  have hc1 : coprimeClasses 1 = {1, 2} := by decide
  simp [coprimeMean, hc1]

lemma coprimeMean_conj {c : ℤ} {r : ℕ} (hr : 1 ≤ r) (hc : c % 3 ≠ 0) (f : ℕ → ℝ) :
    coprimeMean r (fun x => f (mulModThreePow c r x)) = coprimeMean r f := by
  unfold coprimeMean
  congr 1
  refine Finset.sum_bij (fun x _ => mulModThreePow c r x) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx; exact mulModThreePow_mem_coprimeClasses hr hc (mem_coprimeClasses_iff.mp hx).2
  · intro x₁ hx₁ x₂ hx₂ heq
    have hm1 := mem_coprimeClasses_iff.mp hx₁
    have hm2 := mem_coprimeClasses_iff.mp hx₂
    have hZ : (c * (x₁ : ℤ)) % (3 : ℤ) ^ r = (c * (x₂ : ℤ)) % (3 : ℤ) ^ r :=
      intModThreePow_eq_iff.mp heq
    have hdvd : (3 : ℤ) ^ r ∣ c * ((x₁ : ℤ) - (x₂ : ℤ)) := by
      have : (c * (x₁ : ℤ) - c * (x₂ : ℤ)) % (3 : ℤ) ^ r = 0 := by rw [Int.sub_emod, hZ, sub_self, Int.zero_emod]
      rw [show c * ((x₁ : ℤ) - (x₂ : ℤ)) = c * (x₁ : ℤ) - c * (x₂ : ℤ) by ring]
      exact Int.dvd_of_emod_eq_zero this
    have hcop : IsCoprime ((3 : ℤ) ^ r) c := by
      have h3c : IsCoprime (3 : ℤ) c := by
        refine (Int.isCoprime_iff_gcd_eq_one).mpr ?_
        have hd := Nat.gcd_dvd_left 3 c.natAbs
        have hd2 := Nat.gcd_dvd_right 3 c.natAbs
        have hle : Nat.gcd 3 c.natAbs ≤ 3 := Nat.le_of_dvd (by decide) hd
        have hnd3 : ¬ (3 ∣ c.natAbs) := by omega
        have hcases : Nat.gcd 3 c.natAbs = 0 ∨ Nat.gcd 3 c.natAbs = 1 ∨
            Nat.gcd 3 c.natAbs = 2 ∨ Nat.gcd 3 c.natAbs = 3 := by omega
        rcases hcases with h | h | h | h
        · rw [h] at hd; omega
        · exact h
        · rw [h] at hd; omega
        · rw [h] at hd2; exact absurd hd2 hnd3
      exact h3c.pow_left
    have hdx : (3 : ℤ) ^ r ∣ ((x₁ : ℤ) - (x₂ : ℤ)) := hcop.dvd_of_dvd_mul_left hdvd
    have hQ : (0 : ℤ) < (3 : ℤ) ^ r := by positivity
    have hlt1 : (x₁ : ℤ) < (3 : ℤ) ^ r := by exact_mod_cast hm1.1
    have hlt2 : (x₂ : ℤ) < (3 : ℤ) ^ r := by exact_mod_cast hm2.1
    obtain ⟨k, hk⟩ := hdx
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    omega
  · intro z hz
    have hm := mem_coprimeClasses_iff.mp hz
    have hcop : IsCoprime c ((3 : ℤ) ^ r) := by
      have h3 : IsCoprime (3 : ℤ) c := by
        refine (Int.isCoprime_iff_gcd_eq_one).mpr ?_
        have hd1 := Nat.gcd_dvd_left 3 c.natAbs
        have hd2 := Nat.gcd_dvd_right 3 c.natAbs
        have hle : Nat.gcd 3 c.natAbs ≤ 3 := Nat.le_of_dvd (by decide) hd1
        have hnd3 : ¬ (3 ∣ c.natAbs) := by omega
        have hcases : Nat.gcd 3 c.natAbs = 0 ∨ Nat.gcd 3 c.natAbs = 1 ∨
            Nat.gcd 3 c.natAbs = 2 ∨ Nat.gcd 3 c.natAbs = 3 := by omega
        rcases hcases with h | h | h | h
        · rw [h] at hd1; omega
        · exact h
        · rw [h] at hd1; omega
        · rw [h] at hd2; exact absurd hd2 hnd3
      exact h3.symm.pow_right
    obtain ⟨u, v, huv⟩ := hcop
    let x : ℕ := intModThreePow r (u * (z : ℤ))
    have hmul : mulModThreePow c r x = z := by
      unfold mulModThreePow
      have hZ : intModThreePow r (c * (x : ℤ)) = intModThreePow r (z : ℤ) := by
        rw [intModThreePow_eq_iff, Int.mul_emod, intModThreePow_coe, Int.emod_emod, ← Int.mul_emod]
        have : c * (u * (z : ℤ)) = (z : ℤ) + (-v * (z : ℤ)) * (3 : ℤ) ^ r := by
          have h1 : c * u = 1 - v * (3 : ℤ) ^ r := by linarith only [huv]
          rw [← mul_assoc, h1]; ring
        rw [this, Int.add_mul_emod_self_right]
      rw [hZ]; unfold intModThreePow
      have hltZ : (z : ℤ) < (3 : ℤ) ^ r := by exact_mod_cast hm.1
      rw [Int.emod_eq_of_lt (by omega) hltZ]; simp
    have hx_mem : x ∈ coprimeClasses r := by
      rw [mem_coprimeClasses_iff]
      refine ⟨intModThreePow_lt r _, fun hx0 => hm.2 ?_⟩
      have hZ := intModThreePow_mod_three hr (c * (x : ℤ))
      change (mulModThreePow c r x) % 3 = _ at hZ
      rw [hmul, Int.mul_emod, (show (x : ℤ) % 3 = 0 by exact_mod_cast hx0), mul_zero,
        Int.zero_emod] at hZ
      simpa using hZ
    exact ⟨x, hx_mem, hmul⟩

lemma kirchhoffWeight_odd_c_conjugacy {c : ℤ} {r : ℕ} (hr : 1 ≤ r) (hc : c % 3 ≠ 0) (y : ℕ) :
    kirchhoffWeight c r (mulModThreePow c r y) = kirchhoffWeight 1 r y := by
  unfold kirchhoffWeight
  exact kirchhoffOp_iterate_odd_c_conjugacy hr hc r (fun _ => 1) y

private lemma kirchhoffOp_one_eq_rank_one {c : ℤ} (hc : c % 3 ≠ 0) (f : ℕ → ℝ) (y : ℕ) :
    kirchhoffOp c 1 f y = kirchhoffWeight c 1 y * coprimeMean 1 f := by
  have hcm : c % 3 = 1 ∨ c % 3 = 2 := by omega
  have h1 : ∀ z : ℕ, mulModThreePow c 1 (mulModThreePow c 1 z) = z % 3 := by
    intro z; unfold mulModThreePow
    have hZ : intModThreePow 1 (c * (intModThreePow 1 (c * (z : ℤ)) : ℤ)) = intModThreePow 1 (z : ℤ) := by
      rw [intModThreePow_eq_iff, Int.mul_emod, intModThreePow_coe, Int.emod_emod, ← Int.mul_emod]
      have hsq : (c * c) % 3 = 1 := by rw [Int.mul_emod]; rcases hcm with h | h <;> simp [h]
      have h3 : (3 : ℤ) ^ 1 = 3 := by norm_num
      rw [h3, show c * (c * (z : ℤ)) = (c * c) * (z : ℤ) by ring, Int.mul_emod, hsq, one_mul, Int.emod_emod]
    rw [hZ]; unfold intModThreePow
    have h3 : (3 : ℤ) ^ 1 = 3 := by norm_num
    rw [h3]; omega
  let y₀ := mulModThreePow c 1 y
  have hy_eq : mulModThreePow c 1 y₀ = y % 3 := h1 y
  have hstep := kirchhoffOp_odd_c_conjugacy (by decide : 1 ≤ 1) hc f y₀
  have hwt := kirchhoffWeight_odd_c_conjugacy (by decide : 1 ≤ 1) hc y₀
  rw [hy_eq] at hstep hwt
  rw [← kirchhoffOp_mod_eq c 1 f y, show 3 ^ 1 = 3 by norm_num, hstep,
    kirchhoffOp_one_pos_one_formula, ← kirchhoffWeight_one_pos_one,
    coprimeMean_conj (by decide : 1 ≤ 1) hc f, ← hwt]
  unfold kirchhoffWeight
  simp only [Function.iterate_one]
  exact congrArg (· * coprimeMean 1 f) (by
    have hmod := kirchhoffOp_mod_eq c 1 (fun _ => 1) y
    simpa [pow_one] using hmod)

/-! ## 2. Mean Conservation, `r`-Step Rank-`1` Nilpotency, & Spectrum `{1, 0}` -/

/-- Exact conservation of `coprimeMean` under `K_r^{(c)}` (`∀ r ≥ 1, ∀ c % 3 ≠ 0`). -/
theorem kirchhoffOp_preserves_coprimeMean {c : ℤ} {r : ℕ} (hr : 1 ≤ r) (hc : c % 3 ≠ 0)
    (f : ℕ → ℝ) :
    coprimeMean r (kirchhoffOp c r f) = coprimeMean r f := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  clear hr
  induction m generalizing f with
  | zero =>
      have h1 : ∀ y, kirchhoffOp c 1 f y = kirchhoffWeight c 1 y * coprimeMean 1 f :=
        kirchhoffOp_one_eq_rank_one hc f
      have hwt_mean : coprimeMean 1 (kirchhoffWeight c 1) = 1 := by
        have hconj := coprimeMean_conj (by decide : 1 ≤ 1) hc (kirchhoffWeight c 1)
        have hfun : (fun x => kirchhoffWeight c 1 (mulModThreePow c 1 x)) = kirchhoffWeight 1 1 :=
          funext (kirchhoffWeight_odd_c_conjugacy (by decide : 1 ≤ 1) hc)
        rw [hfun] at hconj
        rw [← hconj]
        have hc1 : coprimeClasses 1 = {1, 2} := by decide
        simp [coprimeMean, hc1, kirchhoffWeight_one_pos_one]; norm_num
      unfold coprimeMean at hwt_mean ⊢
      simp_rw [h1, ← Finset.sum_mul]
      calc (∑ r ∈ coprimeClasses 1, kirchhoffWeight c 1 r) * coprimeMean 1 f /
            ((coprimeClasses 1).card : ℝ)
          = ((∑ r ∈ coprimeClasses 1, kirchhoffWeight c 1 r) /
              ((coprimeClasses 1).card : ℝ)) * coprimeMean 1 f := by ring
        _ = 1 * coprimeMean 1 f := by rw [hwt_mean]
        _ = (∑ r ∈ coprimeClasses 1, f r) / ((coprimeClasses 1).card : ℝ) := by
            rw [one_mul]; rfl
  | succ n ih =>
      rw [← coprimeMean_fibreAvg (by omega : 1 ≤ n + 1)]
      have hcomm : fibreAvg (n + 2) (kirchhoffOp c (n + 2) f) =
          kirchhoffOp c (n + 1) (fibreAvg (n + 2) f) :=
        funext (fibreAvg_kirchhoffOp_eq (by omega : 2 ≤ n + 2) f)
      rw [hcomm, ih, coprimeMean_fibreAvg (by omega : 1 ≤ n + 1)]

private lemma fibreAvg_kirchhoffOp_iterate {c : ℤ} {r : ℕ} (hr : 2 ≤ r) :
    ∀ n : ℕ, ∀ f : ℕ → ℝ, ∀ y : ℕ,
      fibreAvg r ((kirchhoffOp c r)^[n] f) y =
        ((kirchhoffOp c (r - 1))^[n] (fibreAvg r f)) y
  | 0, _, _ => rfl
  | n + 1, f, y => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fibreAvg_kirchhoffOp_eq hr]
      have hfn : fibreAvg r ((kirchhoffOp c r)^[n] f) =
          (kirchhoffOp c (r - 1))^[n] (fibreAvg r f) :=
        funext (fibreAvg_kirchhoffOp_iterate hr n f)
      rw [hfn]

/-- Exact level-to-level recursion `h_{r+1}^{(c)} = K_{r+1}^{(c)} h_r^{(c)}`. -/
theorem kirchhoffWeight_succ_eq {c : ℤ} {r : ℕ} (hr : 1 ≤ r) (y : ℕ) :
    kirchhoffWeight c (r + 1) y = kirchhoffOp c (r + 1) (kirchhoffWeight c r) y := by
  unfold kirchhoffWeight
  rw [Function.iterate_succ_apply', kirchhoffOp_eq_of_fibreAvg (by omega : 2 ≤ r + 1)]
  have hfib : fibreAvg (r + 1) ((kirchhoffOp c (r + 1))^[r] (fun _ => 1)) =
      (kirchhoffOp c r)^[r] (fibreAvg (r + 1) (fun _ => 1)) := by
    have := funext (fibreAvg_kirchhoffOp_iterate (c := c) (r := r + 1) (by omega) r (fun _ => 1))
    simpa [Nat.add_sub_cancel] using this
  have hone : fibreAvg (r + 1) (fun _ => (1 : ℝ)) = fun _ => 1 := by
    funext x; unfold fibreAvg; ring
  rw [hfib, hone]

/-- **Theorem 3 (Universal `r`-Step Rank-`1` Nilpotency, `∀ r ≥ 1, ∀ c % 3 ≠ 0`):**
`(K_r^{(c)})^[r] f y = h_r^{(c)}(y) * coprimeMean r f` for every function `f : ℕ → ℝ`. -/
theorem kirchhoffOp_iterate_r_eq_rank_one {c : ℤ} {r : ℕ} (hr : 1 ≤ r) (hc : c % 3 ≠ 0)
    (f : ℕ → ℝ) (y : ℕ) :
    ((kirchhoffOp c r)^[r] f) y = kirchhoffWeight c r y * coprimeMean r f := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  clear hr
  induction m generalizing f y with
  | zero =>
      rw [Function.iterate_one]
      exact kirchhoffOp_one_eq_rank_one hc f y
  | succ n ih =>
      rw [Function.iterate_succ_apply', kirchhoffOp_eq_of_fibreAvg (by omega : 2 ≤ n + 2)]
      have hfib : fibreAvg (n + 2) ((kirchhoffOp c (n + 2))^[n + 1] f) =
          (kirchhoffOp c (n + 1))^[n + 1] (fibreAvg (n + 2) f) :=
        funext (fibreAvg_kirchhoffOp_iterate (c := c) (r := n + 2) (by omega) (n + 1) f)
      rw [hfib]
      have hrk : ((kirchhoffOp c (n + 1))^[n + 1] (fibreAvg (n + 2) f)) =
          fun x => coprimeMean (n + 2) f * kirchhoffWeight c (n + 1) x := by
        funext x
        rw [ih (fibreAvg (n + 2) f) x, coprimeMean_fibreAvg (by omega : 1 ≤ n + 1)]
        ring
      rw [hrk, kirchhoffOp_smul, ← kirchhoffWeight_succ_eq (by omega : 1 ≤ n + 1) y]
      ring

theorem kirchhoffWeight_fixed {c : ℤ} {r : ℕ} (hr : 1 ≤ r) (hc : c % 3 ≠ 0) (y : ℕ) :
    kirchhoffOp c r (kirchhoffWeight c r) y = kirchhoffWeight c r y := by
  have h1 : kirchhoffOp c r (kirchhoffWeight c r) y = ((kirchhoffOp c r)^[r + 1] (fun _ => 1)) y := by
    unfold kirchhoffWeight; rw [Function.iterate_succ_apply']
  rw [h1, Function.iterate_succ_apply,
    kirchhoffOp_iterate_r_eq_rank_one hr hc, kirchhoffOp_preserves_coprimeMean hr hc]
  have hmean1 : coprimeMean r (fun _ => (1 : ℝ)) = 1 := by
    unfold coprimeMean
    have hne : ((coprimeClasses r).card : ℝ) ≠ 0 := by rw [coprimeClasses_card hr]; positivity
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, div_self hne]
  rw [hmean1, mul_one]

theorem coprimeMean_kirchhoffWeight {c : ℤ} {r : ℕ} (hr : 1 ≤ r) (hc : c % 3 ≠ 0) :
    coprimeMean r (kirchhoffWeight c r) = 1 := by
  have hmean1 : coprimeMean r (fun _ => (1 : ℝ)) = 1 := by
    unfold coprimeMean
    have hne : ((coprimeClasses r).card : ℝ) ≠ 0 := by rw [coprimeClasses_card hr]; positivity
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, div_self hne]
  have hiter : ∀ n : ℕ, coprimeMean r ((kirchhoffOp c r)^[n] (fun _ => 1)) = 1 := by
    intro n
    induction n with
    | zero => exact hmean1
    | succ k ih => rw [Function.iterate_succ_apply', kirchhoffOp_preserves_coprimeMean hr hc, ih]
  exact hiter r

theorem kirchhoffOp_iterate_idempotent {c : ℤ} {r : ℕ} (hr : 1 ≤ r) (hc : c % 3 ≠ 0)
    (f : ℕ → ℝ) (y : ℕ) :
    ((kirchhoffOp c r)^[r + 1] f) y = ((kirchhoffOp c r)^[r] f) y := by
  rw [Function.iterate_succ_apply',
    show (kirchhoffOp c r)^[r] f = fun x => coprimeMean r f * kirchhoffWeight c r x from
      funext (fun x => by rw [kirchhoffOp_iterate_r_eq_rank_one hr hc f x]; ring),
    kirchhoffOp_smul, kirchhoffWeight_fixed hr hc y]

/-- **Exact Eigenvalue Spectrum `{1, 0, ..., 0}` (`∀ r ≥ 1, ∀ c % 3 ≠ 0`):**
Every non-trivial eigenvector of `K_r^{(c)}` on `(ℤ / 3^r ℤ)^×` has eigenvalue `λ = 1`
(spanning `h_r^{(c)}`) or `λ = 0` (mean-zero subspace). -/
theorem kirchhoffOp_spectrum_zero_or_one {c : ℤ} {r : ℕ} (hr : 1 ≤ r) (hc : c % 3 ≠ 0)
    {f : ℕ → ℝ} {lam : ℝ}
    (hnonzero : ∃ y ∈ coprimeClasses r, f y ≠ 0)
    (heig : ∀ y ∈ coprimeClasses r, kirchhoffOp c r f y = lam * f y) :
    (lam = 1 ∧ ∀ y ∈ coprimeClasses r, f y = coprimeMean r f * kirchhoffWeight c r y) ∨
    (lam = 0 ∧ coprimeMean r f = 0) := by
  have hiter : ∀ n : ℕ, ∀ y ∈ coprimeClasses r, ((kirchhoffOp c r)^[n] f) y = lam ^ n * f y := by
    intro n
    induction n with
    | zero => intro y _; simp
    | succ k ih =>
        intro y hy
        rw [Function.iterate_succ_apply',
          kirchhoffOp_congr_mod (fun x hx_lt hx3 => ih x (mem_coprimeClasses_iff.mpr ⟨hx_lt, hx3⟩)) y,
          kirchhoffOp_smul, heig y hy, pow_succ']
        ring
  have hlam_r : ∀ y ∈ coprimeClasses r, lam ^ r * f y = kirchhoffWeight c r y * coprimeMean r f := by
    intro y hy
    rw [← hiter r y hy, kirchhoffOp_iterate_r_eq_rank_one hr hc f y]
  have hmean_eq : coprimeMean r f = lam * coprimeMean r f := by
    have h1 := kirchhoffOp_preserves_coprimeMean hr hc f
    have h2 : coprimeMean r (kirchhoffOp c r f) = lam * coprimeMean r f := by
      unfold coprimeMean
      rw [Finset.sum_congr rfl heig, ← Finset.mul_sum]; ring
    linarith only [h1, h2]
  by_cases hlam1 : lam = 1
  · left
    refine ⟨hlam1, fun y hy => ?_⟩
    have := hlam_r y hy
    rw [hlam1, one_pow, one_mul] at this
    linarith only [this]
  · right
    have hm0 : coprimeMean r f = 0 := by
      have : (1 - lam) * coprimeMean r f = 0 := by linarith only [hmean_eq]
      exact eq_zero_of_ne_zero_of_mul_left_eq_zero (sub_ne_zero.mpr (Ne.symm hlam1)) this
    obtain ⟨y₀, hy₀, hfy₀⟩ := hnonzero
    have hpow0 : lam ^ r * f y₀ = 0 := by rw [hlam_r y₀ hy₀, hm0, mul_zero]
    have hlam0 : lam = 0 := by
      have : lam ^ r = 0 := eq_zero_of_ne_zero_of_mul_right_eq_zero hfy₀ hpow0
      exact eq_zero_of_pow_eq_zero this
    exact ⟨hlam0, hm0⟩

/-! ## 3. Exact `#389` `towerEigVec` Bridge & Universal `DE-0136` Inheritance -/

/-- **Theorem 5 (`#389` Bridge, `∀ r ≥ 1, ∀ y : ℕ`):**
`h_r^{(+1)}(y) = (2 / 21) * towerEigVec r y`. -/
theorem kirchhoffWeight_pos_one_eq_two_div_21_towerEigVec :
    ∀ r : ℕ, 1 ≤ r → ∀ y : ℕ, kirchhoffWeight 1 r y = (2 / 21 : ℝ) * towerEigVec r y := by
  intro r hr
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  clear hr
  induction m with
  | zero =>
      intro y
      rw [kirchhoffWeight_one_pos_one]
      have hy_cases : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
      rcases hy_cases with h | h | h <;>
        simp [h, towerEigVec, towerBaseV1,
          CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase.modThreeFibreAvg] <;>
        norm_num
  | succ n ih =>
      intro y
      let k := n + 1
      have hk1 : 1 ≤ k := by omega
      rw [kirchhoffWeight_succ_eq hk1 y]
      rw [kirchhoffOp_congr_mod (fun x _ _ => ih x) y, kirchhoffOp_smul]
      rw [towerEigVec_succ_eq hk1 y]
      congr 1
      -- Reduce period `2 * 3^(k+1)` to `P = 2 * 3^k` via `kirchhoffOp_eq_of_fibreAvg` collapse
      let P : ℕ := 2 * 3 ^ k
      have hP_pos : 1 ≤ P := Nat.mul_pos (by decide) (pow_pos (by decide) k)
      have hmod_tw : ∀ x, towerEigVec k (x % 3 ^ k) = towerEigVec k x := towerEigVec_mod_eq hk1
      rw [show kirchhoffOp 1 (k + 1) (towerEigVec k) y =
          ∑ b ∈ Finset.Icc 1 P,
            let num₀ : ℤ := (2 : ℤ) ^ b * ((y % 3 ^ (k + 1) : ℕ) : ℤ) - 1
            if num₀ % 3 = 0 ∧ intModThreePow k (num₀ / 3) % 3 ≠ 0 then
              (3 * (2 : ℝ) ^ (P - b) / ((2 : ℝ) ^ P - 1)) * towerEigVec k (intModThreePow k (num₀ / 3))
            else 0 from by
        have hcol := kirchhoffOp_eq_of_fibreAvg (c := 1) (r := k + 1) (by omega) (towerEigVec k) y
        rw [hcol]
        have hfib_eq : fibreAvg (k + 1) (towerEigVec k) = towerEigVec k := by
          funext x; unfold fibreAvg
          rw [Nat.add_sub_cancel, ← hmod_tw (x % 3 ^ k + 3 ^ k), Nat.add_mod_right,
            ← hmod_tw (x % 3 ^ k + 2 * 3 ^ k), Nat.add_mul_mod_self_right, Nat.mod_mod, hmod_tw]
          ring
        rw [hfib_eq]
        unfold kirchhoffOp
        dsimp only
        rw [Finset.sum_comm, Finset.mul_sum]
        have hP_eq : 2 * 3 ^ (k + 1) = 3 * P := by dsimp [P]; rw [pow_succ']; ring
        have hQ_eq : (3 : ℤ) ^ (k + 1) = 3 * (3 : ℤ) ^ k := by rw [pow_succ']
        have h2P_mod : (2 : ℤ) ^ P % (3 : ℤ) ^ (k + 1) = 1 := by
          have hn := two_pow_period_mod_three_pow (by omega : 1 ≤ k + 1)
          rw [Nat.add_sub_cancel] at hn
          exact_mod_cast hn
        have hinner : ∀ a ∈ Finset.Icc 1 (2 * 3 ^ (k + 1)),
            (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
              (let num : ℤ := (2 : ℤ) ^ a * (((y % 3 ^ (k + 1) : ℕ) : ℤ) + (j : ℤ) * (3 : ℤ) ^ (k + 1)) - 1
               if num % 3 = 0 ∧ intModThreePow (k + 1) (num / 3) % 3 ≠ 0 then
                 (3 * (2 : ℝ) ^ (2 * 3 ^ (k + 1) - a) / ((2 : ℝ) ^ (2 * 3 ^ (k + 1)) - 1)) *
                   towerEigVec k (intModThreePow (k + 1) (num / 3))
               else 0) =
            (let num₀ : ℤ := (2 : ℤ) ^ a * ((y % 3 ^ (k + 1) : ℕ) : ℤ) - 1
             if num₀ % 3 = 0 ∧ intModThreePow k (num₀ / 3) % 3 ≠ 0 then
               (3 * (2 : ℝ) ^ (2 * 3 ^ (k + 1) - a) / ((2 : ℝ) ^ (2 * 3 ^ (k + 1)) - 1)) *
                 towerEigVec k (intModThreePow k (num₀ / 3))
             else 0) := by
          intro a _
          set ym : ℤ := ((y % 3 ^ (k + 1) : ℕ) : ℤ)
          set num₀ : ℤ := (2 : ℤ) ^ a * ym - 1
          have hj_eq : ∀ j : ℕ, (2 : ℤ) ^ a * (ym + (j : ℤ) * (3 : ℤ) ^ (k + 1)) - 1 =
              num₀ + 3 * ((j : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ k) := fun j => by
            dsimp [num₀]; rw [hQ_eq]; ring
          have hdiv : ∀ j : ℕ, ((2 : ℤ) ^ a * (ym + (j : ℤ) * (3 : ℤ) ^ (k + 1)) - 1) / 3 =
              num₀ / 3 + (j : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ k := fun j => by
            rw [hj_eq j, Int.add_mul_ediv_left _ _ (by decide : (3 : ℤ) ≠ 0)]
          have hmod3 : ∀ j : ℕ, ((2 : ℤ) ^ a * (ym + (j : ℤ) * (3 : ℤ) ^ (k + 1)) - 1) % 3 = num₀ % 3 := fun j => by
            rw [hj_eq j, Int.add_mul_emod_self_left]
          have hx_mod : ∀ j : ℕ, intModThreePow (k + 1) (num₀ / 3 + (j : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ k) % 3 ^ k =
              intModThreePow k (num₀ / 3) := fun j => by
            rw [intModThreePow_mod_eq (by omega : k ≤ k + 1),
              show (j : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ k = ((j : ℤ) * (2 : ℤ) ^ a) * (3 : ℤ) ^ k by ring,
              intModThreePow_add_mul]
          have hx3 : ∀ j : ℕ, intModThreePow (k + 1) (num₀ / 3 + (j : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ k) % 3 =
              intModThreePow k (num₀ / 3) % 3 := fun j => by
            have hdvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
            rw [← Nat.mod_mod_of_dvd _ hdvd, hx_mod j]
          have htw_eq : ∀ j : ℕ, towerEigVec k (intModThreePow (k + 1) (num₀ / 3 + (j : ℤ) * (2 : ℤ) ^ a * (3 : ℤ) ^ k)) =
              towerEigVec k (intModThreePow k (num₀ / 3)) := fun j => by
            rw [← hmod_tw, hx_mod j]
          simp_rw [hdiv, hmod3, hx3, htw_eq]
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          split_ifs <;> ring
        rw [Finset.sum_congr rfl hinner, hP_eq]
        have hsplit : ∑ a ∈ Finset.Icc 1 (3 * P),
              (let num₀ : ℤ := (2 : ℤ) ^ a * ((y % 3 ^ (k + 1) : ℕ) : ℤ) - 1
               if num₀ % 3 = 0 ∧ intModThreePow k (num₀ / 3) % 3 ≠ 0 then
                 (3 * (2 : ℝ) ^ (3 * P - a) / ((2 : ℝ) ^ (3 * P) - 1)) *
                   towerEigVec k (intModThreePow k (num₀ / 3))
               else 0) =
            ∑ p ∈ Finset.Icc 1 P ×ˢ Finset.range 3,
              (let a := p.1 + p.2 * P
               let num₀ : ℤ := (2 : ℤ) ^ a * ((y % 3 ^ (k + 1) : ℕ) : ℤ) - 1
               if num₀ % 3 = 0 ∧ intModThreePow k (num₀ / 3) % 3 ≠ 0 then
                 (3 * (2 : ℝ) ^ (3 * P - a) / ((2 : ℝ) ^ (3 * P) - 1)) *
                   towerEigVec k (intModThreePow k (num₀ / 3))
               else 0) := by
          symm
          refine Finset.sum_bij (fun p _ => p.1 + p.2 * P) ?_ ?_ ?_ (fun _ _ => rfl)
          · rintro ⟨b, q⟩ hp; rcases Finset.mem_product.mp hp with ⟨hb, hq⟩
            rw [Finset.mem_Icc] at hb ⊢; rw [Finset.mem_range] at hq
            dsimp only
            exact ⟨by omega, by nlinarith⟩
          · rintro ⟨b₁, q₁⟩ hp₁ ⟨b₂, q₂⟩ hp₂ heq
            rcases Finset.mem_product.mp hp₁ with ⟨hb₁, _⟩; rcases Finset.mem_product.mp hp₂ with ⟨hb₂, _⟩
            rw [Finset.mem_Icc] at hb₁ hb₂
            dsimp only at heq
            have : q₁ = q₂ := by nlinarith
            subst this; exact Prod.ext (by omega) rfl
          · intro a ha; rw [Finset.mem_Icc] at ha
            have hdm := Nat.div_add_mod (a - 1) P
            have hq_lt : (a - 1) / P < 3 := by
              by_contra hge
              have : 3 * P ≤ P * ((a - 1) / P) := by nlinarith
              omega
            refine ⟨((a - 1) % P + 1, (a - 1) / P), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by
                have := Nat.mod_lt (a - 1) hP_pos; omega⟩, Finset.mem_range.mpr hq_lt⟩, ?_⟩
            dsimp only
            have hm : (a - 1) % P + (a - 1) / P * P = a - 1 := by linarith only [hdm]
            omega
        rw [hsplit, Finset.sum_product]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hb_m := Finset.mem_Icc.mp hb
        set ym : ℤ := ((y % 3 ^ (k + 1) : ℕ) : ℤ)
        set num_b : ℤ := (2 : ℤ) ^ b * ym - 1
        have hq_rel : ∀ q : ℕ, ∃ t : ℤ,
            (2 : ℤ) ^ (b + q * P) * ym - 1 = num_b + t * (3 : ℤ) ^ (k + 1) := by
          intro q
          have hpow_q : ((2 : ℤ) ^ P) ^ q % (3 : ℤ) ^ (k + 1) = 1 := by
            have hn : (2 ^ P) ^ q % 3 ^ (k + 1) = 1 := by
              have hp := two_pow_period_mod_three_pow (by omega : 1 ≤ k + 1)
              rw [Nat.add_sub_cancel] at hp
              rw [Nat.pow_mod, hp, one_pow]
              exact Nat.mod_eq_of_lt (by
                have : 3 ≤ 3 ^ (k + 1) := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
                omega)
            exact_mod_cast hn
          have hdiv := Int.mul_ediv_add_emod (((2 : ℤ) ^ P) ^ q) ((3 : ℤ) ^ (k + 1))
          rw [hpow_q] at hdiv
          set tq : ℤ := ((2 : ℤ) ^ P) ^ q / (3 : ℤ) ^ (k + 1)
          refine ⟨tq * (2 : ℤ) ^ b * ym, ?_⟩
          have h2 : (2 : ℤ) ^ (b + q * P) = (2 : ℤ) ^ b * ((2 : ℤ) ^ P) ^ q := by
            rw [pow_add, mul_comm q P, pow_mul]
          dsimp [num_b]; rw [h2]
          have : ((2 : ℤ) ^ P) ^ q = 1 + tq * (3 : ℤ) ^ (k + 1) := by
            dsimp [tq]; linarith only [hdiv]
          rw [this]; ring
        have hq_eq_term : ∀ q : ℕ,
            (((2 : ℤ) ^ (b + q * P) * ym - 1) % 3 = num_b % 3) ∧
            (intModThreePow k (((2 : ℤ) ^ (b + q * P) * ym - 1) / 3) = intModThreePow k (num_b / 3)) := by
          intro q; obtain ⟨t, ht⟩ := hq_rel q
          rw [ht, show num_b + t * (3 : ℤ) ^ (k + 1) = num_b + 3 * (t * (3 : ℤ) ^ k) by rw [hQ_eq]; ring]
          exact ⟨Int.add_mul_emod_self_left _ _ _, by
            rw [Int.add_mul_ediv_left _ _ (by decide : (3 : ℤ) ≠ 0), intModThreePow_add_mul]⟩
        simp_rw [(hq_eq_term _).1, (hq_eq_term _).2]
        by_cases hc_b : num_b % 3 = 0 ∧ intModThreePow k (num_b / 3) % 3 ≠ 0
        · have hterm : ∀ q ∈ Finset.range 3,
              (if num_b % 3 = 0 ∧ intModThreePow k (num_b / 3) % 3 ≠ 0 then
                (3 * (2 : ℝ) ^ (3 * P - (b + q * P)) / ((2 : ℝ) ^ (3 * P) - 1)) *
                  towerEigVec k (intModThreePow k (num_b / 3))
               else 0) =
              (3 * (2 : ℝ) ^ (3 * P - (b + q * P)) / ((2 : ℝ) ^ (3 * P) - 1)) *
                towerEigVec k (intModThreePow k (num_b / 3)) := fun _ _ => ite_eq_left hc_b
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ite_eq_left hc_b]
          have hr3 : (Finset.range 3 : Finset ℕ) = {0, 1, 2} := by decide
          rw [hr3, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
          have h2P : (1 : ℝ) < (2 : ℝ) ^ P := by
            have : (2 : ℕ) ≤ 2 ^ P := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hP_pos)
            exact_mod_cast (by omega : 1 < 2 ^ P)
          have hden1 : (2 : ℝ) ^ P - 1 ≠ 0 := by linarith
          have hden3 : (2 : ℝ) ^ (3 * P) - 1 ≠ 0 := by
            have : (2 : ℝ) ^ (3 * P) = ((2 : ℝ) ^ P) ^ 3 := by rw [← pow_mul, mul_comm]
            rw [this]; nlinarith [sq_nonneg ((2 : ℝ) ^ P)]
          have he0 : (2 : ℝ) ^ (3 * P - (b + 0 * P)) = (2 : ℝ) ^ (P - b) * ((2 : ℝ) ^ P) ^ 2 := by
            rw [← pow_mul, ← pow_add]; congr 1; omega
          have he1 : (2 : ℝ) ^ (3 * P - (b + 1 * P)) = (2 : ℝ) ^ (P - b) * (2 : ℝ) ^ P := by
            rw [← pow_add]; congr 1; omega
          have he2 : (2 : ℝ) ^ (3 * P - (b + 2 * P)) = (2 : ℝ) ^ (P - b) := by congr 1; omega
          have h3p : (2 : ℝ) ^ (3 * P) = ((2 : ℝ) ^ P) ^ 3 := by rw [← pow_mul, mul_comm]
          congr 1; rw [he0, he1, he2, h3p]
          have hden3' : ((2 : ℝ) ^ P) ^ 3 - 1 ≠ 0 := by rwa [← h3p]
          field_simp [hden1, hden3']; ring
        · rw [Finset.sum_eq_zero (fun _ _ => ite_eq_right hc_b), ite_eq_right hc_b]]
      -- Match `b ∈ Icc 1 P` to `t ∈ range P` with `b = t + 1`
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun b _ => b - 1) ?_ ?_ ?_ ?_
      · intro b hb; rw [Finset.mem_Icc] at hb; rw [Finset.mem_range]; omega
      · intro b₁ hb₁ b₂ hb₂ heq; rw [Finset.mem_Icc] at hb₁ hb₂; omega
      · intro t ht; rw [Finset.mem_range] at ht; exact ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro b hb
        have hb_m := Finset.mem_Icc.mp hb
        let t := b - 1
        have hbt : b = t + 1 := by omega
        have h2t_mod : ((2 ^ t * y) % 3 ^ (k + 1) : ℕ) % 3 ^ (k + 1) = (2 ^ t * y) % 3 ^ (k + 1) := Nat.mod_mod _ _
        have hrm_eq : (2 : ℤ) * ((2 ^ t * y % 3 ^ (k + 1) : ℕ) : ℤ) % (3 : ℤ) ^ (k + 1) =
            ((2 : ℤ) ^ b * ((y % 3 ^ (k + 1) : ℕ) : ℤ)) % (3 : ℤ) ^ (k + 1) := by
          have hnat : (2 * (2 ^ t * y % 3 ^ (k + 1))) % 3 ^ (k + 1) =
              (2 ^ b * (y % 3 ^ (k + 1))) % 3 ^ (k + 1) := by
            rw [Nat.mul_mod_mod, ← mul_assoc, ← pow_succ', ← hbt, Nat.mul_mod_mod]
          exact_mod_cast hnat
        have h2P_gt : (1 : ℝ) < (2 : ℝ) ^ P := by
          have : (2 : ℕ) ≤ 2 ^ P := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hP_pos)
          exact_mod_cast (by omega : 1 < 2 ^ P)
        have h2b_ne : (2 : ℝ) ^ b ≠ 0 := by positivity
        have hden_ne : (2 : ℝ) ^ P - 1 ≠ 0 := by linarith
        have hw_eq : (3 : ℝ) * (2 : ℝ) ^ (P - b) / ((2 : ℝ) ^ P - 1) =
            ((2 : ℝ) ^ P / ((2 : ℝ) ^ P - 1)) * (1 / 2 : ℝ) ^ t * (3 / 2 : ℝ) := by
          have hpowP : (2 : ℝ) ^ P = (2 : ℝ) ^ (P - b) * (2 : ℝ) ^ b := by rw [← pow_add, Nat.sub_add_cancel hb_m.2]
          have hpowb : (2 : ℝ) ^ b = 2 * (2 : ℝ) ^ t := by rw [hbt, pow_succ']
          rw [one_div_pow, hpowP, hpowb]
          field_simp [hden_ne]
        let rm : ℕ := (2 ^ t * y) % 3 ^ (k + 1)
        have hrm_ge : ∀ hr3 : rm % 3 = 2, 1 ≤ 2 * rm := fun hr3 => by omega
        have hnum_match : ∃ s : ℤ,
            (2 : ℤ) ^ b * ((y % 3 ^ (k + 1) : ℕ) : ℤ) - 1 = (2 * (rm : ℤ) - 1) + s * (3 : ℤ) ^ (k + 1) := by
          have hsub : ((2 : ℤ) ^ b * ((y % 3 ^ (k + 1) : ℕ) : ℤ) - (2 * (rm : ℤ))) % (3 : ℤ) ^ (k + 1) = 0 := by
            rw [Int.sub_emod, ← hrm_eq, sub_self, Int.zero_emod]
          obtain ⟨s, hs⟩ := Int.dvd_of_emod_eq_zero hsub
          exact ⟨s, by linarith⟩
        obtain ⟨s, hs⟩ := hnum_match
        have hQ_eq : (3 : ℤ) ^ (k + 1) = 3 * (3 : ℤ) ^ k := by rw [pow_succ']
        have hcond_m : ((2 : ℤ) ^ b * ((y % 3 ^ (k + 1) : ℕ) : ℤ) - 1) % 3 = rm % 3 |> (fun _ =>
            ((2 : ℤ) ^ b * ((y % 3 ^ (k + 1) : ℕ) : ℤ) - 1) % 3 = (2 * (rm : ℤ) - 1) % 3) := by
          rw [hs, show (2 * (rm : ℤ) - 1) + s * (3 : ℤ) ^ (k + 1) = (2 * (rm : ℤ) - 1) + 3 * (s * (3 : ℤ) ^ k) by
            rw [hQ_eq]; ring, Int.add_mul_emod_self_left]
        have hdiv_m : intModThreePow k (((2 : ℤ) ^ b * ((y % 3 ^ (k + 1) : ℕ) : ℤ) - 1) / 3) =
            intModThreePow k ((2 * (rm : ℤ) - 1) / 3) := by
          rw [hs, show (2 * (rm : ℤ) - 1) + s * (3 : ℤ) ^ (k + 1) = (2 * (rm : ℤ) - 1) + 3 * (s * (3 : ℤ) ^ k) by
            rw [hQ_eq]; ring, Int.add_mul_ediv_left _ _ (by decide : (3 : ℤ) ≠ 0), intModThreePow_add_mul]
        unfold towerRHS
        dsimp only
        rw [Nat.mod_mod]
        change (if ((2 : ℤ) ^ b * ((y % 3 ^ (k + 1) : ℕ) : ℤ) - 1) % 3 = 0 ∧
            intModThreePow k (((2 : ℤ) ^ b * ((y % 3 ^ (k + 1) : ℕ) : ℤ) - 1) / 3) % 3 ≠ 0 then
            (3 * (2 : ℝ) ^ (P - b) / ((2 : ℝ) ^ P - 1)) *
              towerEigVec k (intModThreePow k (((2 : ℤ) ^ b * ((y % 3 ^ (k + 1) : ℕ) : ℤ) - 1) / 3))
          else 0) =
          (2 : ℝ) ^ P / ((2 : ℝ) ^ P - 1) * ((1 / 2 : ℝ) ^ t *
            if rm % 3 = 2 ∧ ((2 * rm - 1) / 3) % 3 ≠ 0 then
              (3 / 2 : ℝ) * towerEigVec k (((2 * rm - 1) / 3) % 3 ^ k)
            else 0)
        rw [hcond_m, hdiv_m]
        by_cases hrm2 : rm % 3 = 2
        · have hnat_div : (2 * (rm : ℤ) - 1) / 3 = (((2 * rm - 1) / 3 : ℕ) : ℤ) := by omega
          have hmod_nat : intModThreePow k ((2 * (rm : ℤ) - 1) / 3) = ((2 * rm - 1) / 3) % 3 ^ k := by
            rw [hnat_div]; unfold intModThreePow
            have hZ : (((((2 * rm - 1) / 3 : ℕ) : ℤ) % (3 : ℤ) ^ k).toNat : ℤ) =
                ((((2 * rm - 1) / 3) % 3 ^ k : ℕ) : ℤ) := by
              rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)), Int.natCast_emod]; push_cast; rfl
            exact_mod_cast hZ
          have hmod3_nat : intModThreePow k ((2 * (rm : ℤ) - 1) / 3) % 3 = ((2 * rm - 1) / 3) % 3 := by
            rw [hmod_nat, mod_three_of_mod_three_pow _ k hk1]
          have h2m1_0 : (2 * (rm : ℤ) - 1) % 3 = 0 := by omega
          rw [h2m1_0, hmod3_nat, hmod_nat]
          by_cases hnd3 : ((2 * rm - 1) / 3) % 3 ≠ 0
          · rw [ite_eq_left ⟨rfl, hnd3⟩, ite_eq_left ⟨hrm2, hnd3⟩, hw_eq]; ring
          · rw [ite_eq_right (fun h => hnd3 h.2), ite_eq_right (fun h => hnd3 h.2), mul_zero, mul_zero]
        · have h2m1_ne0 : (2 * (rm : ℤ) - 1) % 3 ≠ 0 := by omega
          simp only [h2m1_ne0, hrm2, false_and, ↓reduceIte, mul_zero]

/-- **Universal `DE-0136` Exponential Growth Inheritance (`∀ r ≥ 2, ∀ c : ℤ, c % 3 ≠ 0`).** -/
theorem kirchhoffWeight_geom_lower_all_c {c : ℤ} {r : ℕ} (hr : 2 ≤ r) (hc : c % 3 ≠ 0) :
    (44 / 21 : ℝ) * (3 / 2 : ℝ) ^ (r - 2) ≤
      (coprimeClasses r).sup' (coprimeClasses_nonempty (by omega : 1 ≤ r)) (kirchhoffWeight c r) := by
  have hsup_eq : ∀ y ∈ coprimeClasses r,
      kirchhoffWeight 1 r y ≤
        (coprimeClasses r).sup' (coprimeClasses_nonempty (by omega : 1 ≤ r)) (kirchhoffWeight c r) := by
    intro y hy
    rw [← kirchhoffWeight_odd_c_conjugacy (by omega : 1 ≤ r) hc y]
    exact Finset.le_sup' (kirchhoffWeight c r)
      (mulModThreePow_mem_coprimeClasses (by omega : 1 ≤ r) hc (mem_coprimeClasses_iff.mp hy).2)
  have hpos_le : (2 / 21 : ℝ) * towerSupMax r ≤
      (coprimeClasses r).sup' (coprimeClasses_nonempty (by omega : 1 ≤ r)) (kirchhoffWeight c r) := by
    unfold towerSupMax
    simp only [show 1 ≤ r by omega, ↓reduceDIte]
    have hsup1 : (coprimeClasses r).sup' (coprimeClasses_nonempty (by omega : 1 ≤ r)) (towerEigVec r) =
        towerEigVec r ( Classical.choose (Finset.exists_mem_eq_sup' (coprimeClasses_nonempty (by omega : 1 ≤ r)) (towerEigVec r)) ) :=
      (Classical.choose_spec (Finset.exists_mem_eq_sup' (coprimeClasses_nonempty (by omega : 1 ≤ r)) (towerEigVec r))).2
    have hmem1 := (Classical.choose_spec (Finset.exists_mem_eq_sup' (coprimeClasses_nonempty (by omega : 1 ≤ r)) (towerEigVec r))).1
    rw [hsup1, ← kirchhoffWeight_pos_one_eq_two_div_21_towerEigVec r (by omega)]
    exact hsup_eq _ hmem1
  have hlow := towerSupMax_geom_lower hr
  linarith only [hpos_le, hlow]

/-! ## 4. Principal `#623` Bundle (`0` Axioms, Honest Non-Closure) -/

/-- **Principal `#623` Bundle (`0` Axioms, `Side A` / `Side B`):**
Universal `∀ r ≥ 1`, `∀ c : ℤ` (`3 ∤ c`) theory of the backward `3`-adic Kirchhoff operator
`K_r^{(c)}`: top-trit fibre factorisation, exact projection commutation, `r`-step rank-`1`
nilpotency, idempotency, eigenvalue spectrum `{1, 0, ..., 0}`, odd-`c` automorphism conjugacy,
exact `#389` `towerEigVec` bridge (`h_r^{(+1)} = (2 / 21) * towerEigVec r`), universal `DE-0136`
exponential growth inheritance for all `3 ∤ c`, and explicit `collatz_conjecture_closed = false`. -/
theorem kirchhoff_operator_universal_nilpotency_conjugacy_and_tower_bridge_core :
    (∀ (c : ℤ) (r : ℕ), 2 ≤ r → ∀ (f : ℕ → ℝ) (y : ℕ),
      kirchhoffOp c r f y = kirchhoffOp c r (fibreAvg r f) y) ∧
    (∀ (c : ℤ) (r : ℕ), 2 ≤ r → ∀ (f : ℕ → ℝ) (y : ℕ),
      fibreAvg r (kirchhoffOp c r f) y = kirchhoffOp c (r - 1) (fibreAvg r f) y) ∧
    (∀ (c : ℤ) (r : ℕ), 1 ≤ r → c % 3 ≠ 0 → ∀ (f : ℕ → ℝ) (y : ℕ),
      ((kirchhoffOp c r)^[r] f) y = kirchhoffWeight c r y * coprimeMean r f ∧
      ((kirchhoffOp c r)^[r + 1] f) y = ((kirchhoffOp c r)^[r] f) y) ∧
    (∀ (c : ℤ) (r : ℕ), 1 ≤ r → c % 3 ≠ 0 →
      coprimeMean r (kirchhoffWeight c r) = 1 ∧
      ∀ (f : ℕ → ℝ) (lam : ℝ),
        (∃ y ∈ coprimeClasses r, f y ≠ 0) →
        (∀ y ∈ coprimeClasses r, kirchhoffOp c r f y = lam * f y) →
        (lam = 1 ∧ ∀ y ∈ coprimeClasses r, f y = coprimeMean r f * kirchhoffWeight c r y) ∨
        (lam = 0 ∧ coprimeMean r f = 0)) ∧
    (∀ (c : ℤ) (r : ℕ), 1 ≤ r → c % 3 ≠ 0 → ∀ (f : ℕ → ℝ) (y : ℕ),
      kirchhoffOp c r f (mulModThreePow c r y) =
        kirchhoffOp 1 r (fun x => f (mulModThreePow c r x)) y ∧
      kirchhoffWeight c r (mulModThreePow c r y) = kirchhoffWeight 1 r y) ∧
    (∀ (r : ℕ), 1 ≤ r → ∀ (y : ℕ),
      kirchhoffWeight 1 r y = (2 / 21 : ℝ) * towerEigVec r y) ∧
    (∀ (c : ℤ) (r : ℕ) (hr : 2 ≤ r), c % 3 ≠ 0 →
      (44 / 21 : ℝ) * (3 / 2 : ℝ) ^ (r - 2) ≤
        (coprimeClasses r).sup' (coprimeClasses_nonempty (by omega : 1 ≤ r)) (kirchhoffWeight c r)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun _ _ hr f y => kirchhoffOp_eq_of_fibreAvg hr f y,
   fun _ _ hr f y => fibreAvg_kirchhoffOp_eq hr f y,
   fun _ _ hr hc f y => ⟨kirchhoffOp_iterate_r_eq_rank_one hr hc f y,
     kirchhoffOp_iterate_idempotent hr hc f y⟩,
   fun _ _ hr hc => ⟨coprimeMean_kirchhoffWeight hr hc,
     fun _ _ hnz heig => kirchhoffOp_spectrum_zero_or_one hr hc hnz heig⟩,
   fun _ _ hr hc f y => ⟨kirchhoffOp_odd_c_conjugacy hr hc f y,
     kirchhoffWeight_odd_c_conjugacy hr hc y⟩,
   fun _ hr y => kirchhoffWeight_pos_one_eq_two_div_21_towerEigVec _ hr y,
   fun _ _ hr hc => kirchhoffWeight_geom_lower_all_c hr hc,
   ⟨false, rfl⟩⟩

end CollatzAnalytic.KirchhoffOperatorNilpotencyCore

-- APAF Bioinformatics | KirchhoffOperatorNilpotencyCore.lean | Approved | 2026-12-23
