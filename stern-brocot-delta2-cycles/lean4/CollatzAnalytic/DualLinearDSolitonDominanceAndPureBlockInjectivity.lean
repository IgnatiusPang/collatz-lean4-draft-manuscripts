/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.GeneralPeriodicBlockCentreBase
import CollatzAnalytic.NonCovariantSlopePinchingAndCyclotomicBase
import CollatzAnalytic.AllKBlockPeriodicFinitenessBase
import CollatzAnalytic.UniversalSlopeConesGFloorAndDispersionBase

/-!
# Dual Linear-`d` Bounds, `#617`-Soliton Dominance & Zero-Hypothesis Pure-Block Injectivity (`SB #744`)

Pure-Mathlib, zero-axiom companion module completing Flagship 3 milestone `SB #744` (zero legacy
`#613`/`#614`/`#689` hub imports, zero `MeasureTheory`, zero `maxHeartbeats` overrides, zero
`sorryAx`, zero `Lean.ofReduceBool`; excludes `W91-C1c` Side B; `collatz_conjecture_closed = false`):

1. **`W90-C3a_reconciled`:** dual-side linear-in-`d` theorem (`0^B`-free and `1^A`-free) plus
   `W90-C3b` `c = 5` (`d_2 = 5 ∣ c`) divisibility note.
2. **`W91-C1a`:** exact `11`-free positive cycle classification (`x_j ≤ c`, `x_j % 4 = c % 4`,
   `x_j ≤ c - 12` when non-constant, `c = 1 → x_j = 1 ∧ r_j = 1`, sharp witness `3x + 17@1`).
3. **`W91-C1b`:** exact `111`-free `#617`-soliton `(2, 1)` dominance across all six rational slope
   cones (`x0 ≥ 3, 7, 33, 147, 387, 1193`), asymptotic real lower bounds, and sharp witnesses.
4. **`W91-C3a`:** denominator-cleared `2`-adic strict injectivity of `x*(1^u 0^r)` for all
   `u ≥ 1, r ≥ 1`, exact `r = 0` degeneracy at `-1`, non-zero `3`-term switch identity, and the
   zero-hypothesis simple-cycle upgrade of `SB #742` (`AllKBlockPeriodicFinitenessBase`).
5. **Principal `SB #744` bundle** (`w91_f3_slope_cones_g_floor_and_zero_hyp_pure_block_core`).
-/

namespace CollatzAnalytic.DualLinearDSolitonDominanceAndPureBlockInjectivity

noncomputable section

open scoped BigOperators
open CollatzAnalytic.GeneralPeriodicBlockCentreBase
open CollatzAnalytic.NonCovariantSlopePinchingAndCyclotomicBase
open CollatzAnalytic.AllKBlockPeriodicFinitenessBase
open CollatzAnalytic.UniversalSlopeConesGFloorAndDispersionBase

/-! ## 1. Dual-Side Linear-in-`d` Theorem & `c = 5` Divisibility Note (`W90-C3a_reconciled`) -/

/-- Dual-side linear-in-`d` bounds for any positive `3x + c` cycle decomposed into `d`
`(1^{u_j} 0^{r_j})` run-pairs (`U = ∑ u_j`, `R = ∑ r_j`, `S = U + R`). -/
theorem dual_side_linear_d_of_slope_pinching
    {c x0 : ℤ} {d : ℕ} (u r : Fin d → ℕ)
    (hc : 1 ≤ c) (_hx0 : 1 ≤ x0) (hd : 1 ≤ d) (hu : ∀ j, 1 ≤ u j)
    (hlo : (3 : ℤ) ^ (∑ j : Fin d, u j) < (2 : ℤ) ^ ((∑ j : Fin d, u j) + ∑ j : Fin d, r j))
    (hhi : (2 : ℤ) ^ ((∑ j : Fin d, u j) + ∑ j : Fin d, r j) * x0 ^ (∑ j : Fin d, u j) ≤
      (3 * x0 + c) ^ (∑ j : Fin d, u j)) :
    let U := ∑ j : Fin d, u j; let R := ∑ j : Fin d, r j; let S := U + R
    U < 2 * R ∧ S < 3 * R ∧
    (∀ B : ℕ, (∀ j, r j ≤ B) → U < 2 * B * d ∧ S < 3 * B * d) ∧
    (∀ p q : ℕ, q < p → q * S < p * U → q * R < (p - q) * U ∧
      (∀ A : ℕ, (∀ j, u j ≤ A) → q * R < (p - q) * A * d ∧ q * S < p * A * d)) ∧
    (c = 1 → 3 ≤ x0 → ∀ A : ℕ, (∀ j, u j ≤ A) → 4 * R < 3 * A * d ∧ 4 * S < 7 * A * d) := by
  intro U R S
  have hU_pos : 1 ≤ U := (hu ⟨0, by omega⟩).trans
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin d)))
  have hU_lt_2R : U < 2 * R := by
    by_contra hge; push Not at hge
    have hpow2 : ((2 : ℤ) ^ S) ^ 2 ≤ (2 : ℤ) ^ (3 * U) := by
      rw [← pow_mul, mul_comm S 2]; exact pow_le_pow_right₀ (by norm_num) (by dsimp [S]; omega)
    have h8_lt_9 : (2 : ℤ) ^ (3 * U) < ((3 : ℤ) ^ U) ^ 2 := by
      rw [← pow_mul, mul_comm U 2, pow_mul, pow_mul]
      exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    linarith [pow_lt_pow_left₀ hlo (by positivity) (by decide : 2 ≠ 0)]
  have hcone_fn : ∀ p q : ℕ, q < p → q * S < p * U → q * R < (p - q) * U ∧
      (∀ A : ℕ, (∀ j, u j ≤ A) → q * R < (p - q) * A * d ∧ q * S < p * A * d) := by
    intro p q hqp hqS
    have hqR : q * R < (p - q) * U := by
      have h1 : q * S = q * U + q * R := by dsimp [S]; ring
      have h2 : p * U = q * U + (p - q) * U := by rw [← Nat.add_mul, Nat.add_sub_of_le hqp.le]
      omega
    refine ⟨hqR, fun A hA => ?_⟩
    have hU_le : U ≤ A * d := calc U ≤ ∑ _j : Fin d, A := Finset.sum_le_sum fun j _ => hA j
      _ = A * d := by simp [Nat.mul_comm]
    exact ⟨hqR.trans_le (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hU_le),
      hqS.trans_le (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hU_le)⟩
  refine ⟨hU_lt_2R, by dsimp [S]; omega, fun B hB => ?_, hcone_fn, fun hc1 hx3 A hA => ?_⟩
  · have hR_le : R ≤ B * d := calc R ≤ ∑ _j : Fin d, B := Finset.sum_le_sum fun j _ => hB j
      _ = B * d := by simp [Nat.mul_comm]
    exact ⟨by nlinarith, by dsimp [S]; nlinarith⟩
  · subst hc1
    exact (hcone_fn 7 4 (by decide) ((upper_cone_ladder_c1_pure_int hU_pos hhi).2.1 hx3)).2 A hA

/-- Exact coprimality `gcd(2^(r+1) - 3, 6) = 1` and `W90-C3b` `c = 5` (`d_2 = 5 ∣ c`) caveat. -/
theorem dr_coprime_six_and_c5_divisibility_caveat :
    (∀ r : ℕ, Int.gcd ((2 : ℤ) ^ (r + 1) - 3) 6 = 1) ∧
    (2 : ℤ) ^ 3 - 3 = 5 ∧ (2 : ℤ) ^ 7 - 3 = 125 ∧ ((5 : ℤ) ∣ (2 : ℤ) ^ 3 - 3) ∧
    ∀ z_mid : ℤ, ((2 : ℤ) ^ 3 - 3) * z_mid - 5 = 5 * (z_mid - 1) := by
  refine ⟨fun r => ?_, by norm_num, by norm_num, by norm_num, fun z => by ring⟩
  have h2e : (2 : ℤ) ^ (r + 1) % 2 = 0 := by rw [pow_succ']; omega
  have h2m3_all : ∀ k : ℕ, (2 : ℤ) ^ (k + 1) % 3 = 1 ∨ (2 : ℤ) ^ (k + 1) % 3 = 2 := fun k => by
    induction k with | zero => right; norm_num | succ _ ih =>
      rw [pow_succ']; rcases ih with h | h <;> [right; left] <;> omega
  have h2m3 := h2m3_all r
  have hg : Int.gcd ((2 : ℤ) ^ (r + 1) - 3) 6 ∣ 6 := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
  have hnd2 : ¬ (2 ∣ Int.gcd ((2 : ℤ) ^ (r + 1) - 3) 6) := fun hd => by
    have : (2 : ℤ) ∣ ((2 : ℤ) ^ (r + 1) - 3) := dvd_trans (Int.natCast_dvd_natCast.mpr hd) (Int.gcd_dvd_left _ _)
    omega
  have hnd3 : ¬ (3 ∣ Int.gcd ((2 : ℤ) ^ (r + 1) - 3) 6) := fun hd => by
    have : (3 : ℤ) ∣ ((2 : ℤ) ^ (r + 1) - 3) := dvd_trans (Int.natCast_dvd_natCast.mpr hd) (Int.gcd_dvd_left _ _)
    rcases h2m3 with h | h <;> omega
  have hle := Nat.le_of_dvd (by decide) hg
  have hpos := Nat.pos_of_dvd_of_pos hg (by decide)
  interval_cases h : Int.gcd ((2 : ℤ) ^ (r + 1) - 3) 6 <;> simp_all

/-! ## 2. Exact `11`-Free Positive Cycle Classification (`W91-C1a`) -/

/-- Exact `11`-free positive cycle classification (`W91-C1a`, `0` axioms). -/
theorem eleven_free_pos_cycle_classification
    {c : ℤ} {m : ℕ} (hc : 1 ≤ c) (hm : 1 ≤ m)
    (r : Fin m → ℕ) (x : Fin m → ℤ)
    (hr : ∀ j, 1 ≤ r j) (hx : ∀ j, 1 ≤ x j)
    (hstep : ∀ j : Fin m, (2 : ℤ) ^ (r j + 1) * x ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩ = 3 * x j + c) :
    (∀ j, x j ≤ c) ∧ (∀ j, x j % 4 = c % 4) ∧
    ((∃ i j, x i ≠ x j) → ∀ j, x j ≤ c - 12) ∧
    (c = 1 → ∀ j, x j = 1 ∧ r j = 1) ∧
    ((c = 5 ∨ c = 9 ∨ c = 13) → ∀ j, x j = x ⟨0, hm⟩) := by
  have hdiv4 : ∀ j, (4 : ℤ) ∣ (3 * x j + c) := fun j => by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ r j + 1 by have := hr j; omega)
    rw [← hstep j]; exact dvd_mul_of_dvd_left ⟨(2 : ℤ) ^ k, by rw [hk, pow_add]; norm_num⟩ _
  have hmod4 : ∀ j, x j % 4 = c % 4 := fun j => by obtain ⟨t, ht⟩ := hdiv4 j; omega
  obtain ⟨jmax, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m)) x ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let prev : Fin m := ⟨(jmax.1 + m - 1) % m, Nat.mod_lt _ hm⟩
  have hprev_next : (⟨(prev.1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = jmax := Fin.ext (by
    dsimp [prev]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show jmax.1 + m - 1 + 1 = jmax.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt jmax.2])
  have h4le : 4 * x jmax ≤ 3 * x prev + c := by
    have h2ge : (4 : ℤ) ≤ (2 : ℤ) ^ (r prev + 1) := by
      have hnat : 2 ^ 2 ≤ 2 ^ (r prev + 1) := Nat.pow_le_pow_right (by decide) (by have := hr prev; omega)
      exact_mod_cast hnat
    have hst := hstep prev; rw [hprev_next] at hst
    linarith [mul_le_mul_of_nonneg_right h2ge (by have := hx jmax; omega : 0 ≤ x jmax)]
  have hall_le : ∀ j, x j ≤ c := fun j => (hmax j (Finset.mem_univ _)).trans (by linarith [hmax prev (Finset.mem_univ _)])
  have hnonconst : (∃ i j, x i ≠ x j) → ∀ j, x j ≤ c - 12 := fun ⟨i, j, hij⟩ => by
    have hex_lt : ∃ k : Fin m, x k < x jmax := by
      by_contra hno; push Not at hno
      have hall_eq : ∀ k, x k = x jmax := fun k => le_antisymm (hmax k (Finset.mem_univ _)) (hno k)
      exact hij (by rw [hall_eq i, hall_eq j])
    obtain ⟨jmax', hmax'_eq⟩ : ∃ j1 : Fin m, x j1 = x jmax ∧
        x ⟨(j1.1 + m - 1) % m, Nat.mod_lt _ hm⟩ < x jmax := by
      by_contra hno; push Not at hno
      have hall : ∀ n ≤ m, x ⟨(jmax.1 + m - n) % m, Nat.mod_lt _ hm⟩ = x jmax := fun n => by
        induction n with
        | zero => intro _; simp [Nat.mod_eq_of_lt jmax.2]
        | succ n ih =>
            intro hn
            set cur : Fin m := ⟨(jmax.1 + m - n) % m, Nat.mod_lt _ hm⟩
            have hp_eq : (⟨(cur.1 + m - 1) % m, Nat.mod_lt _ hm⟩ : Fin m) =
                ⟨(jmax.1 + m - (n + 1)) % m, Nat.mod_lt _ hm⟩ := Fin.ext (by
              dsimp [cur]
              by_cases hle : m ≤ jmax.1 + m - n
              · have h1 : (jmax.1 + m - n) % m = jmax.1 - n := by
                  rw [show jmax.1 + m - n = (jmax.1 - n) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [h1, show jmax.1 - n + m - 1 = jmax.1 + m - (n + 1) by omega]
              · have h1 : (jmax.1 + m - n) % m = jmax.1 + m - n := Nat.mod_eq_of_lt (by omega)
                rw [h1, show jmax.1 + m - n + m - 1 = (jmax.1 + m - (n + 1)) + m by omega, Nat.add_mod_right])
            have hge := hno cur (ih (by omega)); rw [hp_eq] at hge
            exact le_antisymm (hmax _ (Finset.mem_univ _)) hge
      obtain ⟨k, hk⟩ := hex_lt
      have hidx : (⟨(jmax.1 + m - ((jmax.1 + m - k.1) % m)) % m, Nat.mod_lt _ hm⟩ : Fin m) = k := Fin.ext (by
        by_cases hle : k.1 ≤ jmax.1
        · have h1 : (jmax.1 + m - k.1) % m = jmax.1 - k.1 := by
            rw [show jmax.1 + m - k.1 = (jmax.1 - k.1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          simp only [h1, show jmax.1 + m - (jmax.1 - k.1) = k.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
        · have h1 : (jmax.1 + m - k.1) % m = jmax.1 + m - k.1 := Nat.mod_eq_of_lt (by omega)
          simp only [h1, show jmax.1 + m - (jmax.1 + m - k.1) = k.1 by omega, Nat.mod_eq_of_lt k.2])
      have ht := hall ((jmax.1 + m - k.1) % m) (Nat.le_of_lt (Nat.mod_lt _ hm))
      rw [hidx] at ht; omega
    let p' : Fin m := ⟨(jmax'.1 + m - 1) % m, Nat.mod_lt _ hm⟩
    have hp'_next : (⟨(p'.1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = jmax' := Fin.ext (by
      dsimp [p']; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show jmax'.1 + m - 1 + 1 = jmax'.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt jmax'.2])
    have h4le' : 4 * x jmax ≤ 3 * x p' + c := by
      have h2ge : (4 : ℤ) ≤ (2 : ℤ) ^ (r p' + 1) := by
        have hnat : 2 ^ 2 ≤ 2 ^ (r p' + 1) := Nat.pow_le_pow_right (by decide) (by have := hr p'; omega)
        exact_mod_cast hnat
      have hst := hstep p'; rw [hp'_next, hmax'_eq.1] at hst
      linarith [mul_le_mul_of_nonneg_right h2ge (by have := hx jmax; omega : 0 ≤ x jmax)]
    have hmod_eq : x p' % 4 = x jmax % 4 := by rw [hmod4 p', hmod4 jmax]
    have hlt_p' : x p' < x jmax := hmax'_eq.2
    intro j; exact (hmax j (Finset.mem_univ _)).trans (by omega)
  refine ⟨hall_le, hmod4, hnonconst, fun hc1 j => ?_, fun hcs j => ?_⟩
  · subst hc1
    have hx1 : x j = 1 := le_antisymm (hall_le j) (hx j)
    have hx1' : x ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩ = 1 := le_antisymm (hall_le _) (hx _)
    have hst := hstep j; rw [hx1, hx1'] at hst
    have h2eq : r j + 1 = 2 := (pow_right_inj₀ (by norm_num : (0 : ℤ) < 2) (by norm_num : (2 : ℤ) ≠ 1)).mp
      (by linarith : (2 : ℤ) ^ (r j + 1) = (2 : ℤ) ^ (2 : ℕ))
    exact ⟨hx1, by omega⟩
  · by_contra hne_j
    have hbdj := hnonconst ⟨j, ⟨0, hm⟩, hne_j⟩ j; have hbd0 := hnonconst ⟨j, ⟨0, hm⟩, hne_j⟩ ⟨0, hm⟩
    have hxj := hx j; have hx0 := hx ⟨0, hm⟩; rcases hcs with rfl | rfl | rfl <;> omega

/-- Sharp non-constant `11`-free witness at `c = 17`: `1 → 5 → 1` (`1010000`, `x_max = 5 = 17 - 12`). -/
theorem witness_11free_3x17_at_1 :
    (2 : ℤ) ^ (1 + 1) * 5 = 3 * 1 + 17 ∧ (2 : ℤ) ^ (4 + 1) * 1 = 3 * 5 + 17 ∧
    (5 : ℤ) = 17 - 12 ∧ (1 : ℤ) % 4 = 17 % 4 ∧ (5 : ℤ) % 4 = 17 % 4 := by norm_num

/-! ## 3. `111`-Free `#617`-Soliton `(2, 1)` Dominance (`W91-C1b`) -/

/-- Exact pure-integer `111`-free `(2, 1)` dominance inequality (`W91-C1b`). -/
theorem triple_free_soliton_21_dominance_int
    {a b d1 d21 d2ge2 e' : ℕ} (hba : b < a) (h2b : a < 2 * b)
    (hcone : a * (d1 + d21 + 2 * d2ge2 + e') < b * (d1 + 2 * d21 + 2 * d2ge2)) :
    let d := d1 + d21 + d2ge2
    let S := (d1 + 2 * d21 + 2 * d2ge2) + (d1 + d21 + 2 * d2ge2 + e')
    (a - b) * d1 + 2 * (a - b) * d2ge2 + a * e' < (2 * b - a) * d21 ∧
    (a - b) * d < b * d21 ∧ 3 * (a - b) * S < (a + b) * (3 * d21) := by
  intro d S
  have h1 : (a - b) * d1 + 2 * (a - b) * d2ge2 + a * e' < (2 * b - a) * d21 := by
    have hL : ((a - b) * d1 + 2 * (a - b) * d2ge2 + a * e') + (b * d1 + 2 * b * d2ge2 + a * d21) =
        a * (d1 + d21 + 2 * d2ge2 + e') := by have := Nat.sub_add_cancel hba.le; nlinarith
    have hR : (2 * b - a) * d21 + (b * d1 + 2 * b * d2ge2 + a * d21) =
        b * (d1 + 2 * d21 + 2 * d2ge2) := by have := Nat.sub_add_cancel h2b.le; nlinarith
    omega
  have h2 : (a - b) * d < b * d21 := by
    have hadd : (a - b) * d = (a - b) * d1 + (a - b) * d2ge2 + (a - b) * d21 := by dsimp [d]; ring
    have hrhs : (2 * b - a) * d21 + (a - b) * d21 = b * d21 := by
      rw [← Nat.add_mul, show (2 * b - a) + (a - b) = b by omega]
    have hle2 : (a - b) * d2ge2 ≤ 2 * (a - b) * d2ge2 := by
      rw [show 2 * (a - b) * d2ge2 = (a - b) * d2ge2 + (a - b) * d2ge2 by ring]; omega
    omega
  have h3 : 3 * (a - b) * S < (a + b) * (3 * d21) := by
    have hS : S = 2 * d1 + 3 * d21 + 4 * d2ge2 + e' := by dsimp [S]; ring
    have hstep1 : 3 * (a - b) * (2 * d1 + 3 * d21 + 4 * d2ge2 + e') ≤
        6 * ((a - b) * d1 + 2 * (a - b) * d2ge2 + a * e') + 9 * (a - b) * d21 := by
      have hle_e : 3 * (a - b) ≤ 6 * a := by omega
      nlinarith [Nat.mul_le_mul_right e' hle_e]
    have hrhs : 6 * (2 * b - a) * d21 + 9 * (a - b) * d21 = (a + b) * (3 * d21) := by
      have hcoef : 6 * (2 * b - a) + 9 * (a - b) = 3 * (a + b) := by omega
      calc 6 * (2 * b - a) * d21 + 9 * (a - b) * d21 = (6 * (2 * b - a) + 9 * (a - b)) * d21 := by ring
        _ = (3 * (a + b)) * d21 := by rw [hcoef]
        _ = (a + b) * (3 * d21) := by ring
    rw [hS]; nlinarith
  exact ⟨h1, h2, h3⟩

/-- Instantiation across all six rational slope cones (`x0 ≥ 3, 7, 33, 147, 387, 1193`). -/
theorem triple_free_soliton_21_slope_cone_ladder {d1 d21 d2ge2 e' : ℕ} :
    let d := d1 + d21 + d2ge2; let U := d1 + 2 * d21 + 2 * d2ge2
    let R := d1 + d21 + 2 * d2ge2 + e'; let S := U + R
    (4 * R < 3 * U → d < 3 * d21 ∧ S < 7 * d21) ∧
    (3 * R < 2 * U → d < 2 * d21 ∧ S < 5 * d21) ∧
    (5 * R < 3 * U → 2 * d < 3 * d21 ∧ 3 * S < 4 * (3 * d21)) ∧
    (17 * R < 10 * U → 7 * d < 10 * d21 ∧ 7 * S < 9 * (3 * d21)) ∧
    (29 * R < 17 * U → 12 * d < 17 * d21 ∧ 18 * S < 23 * (3 * d21)) ∧
    (41 * R < 24 * U → 17 * d < 24 * d21 ∧ 51 * S < 65 * (3 * d21)) := by
  intro d U R S
  exact ⟨fun h => by have t := triple_free_soliton_21_dominance_int (by decide) (by decide) h; exact ⟨by omega, by omega⟩,
    fun h => by have t := triple_free_soliton_21_dominance_int (by decide) (by decide) h; exact ⟨by omega, by omega⟩,
    fun h => by have t := triple_free_soliton_21_dominance_int (by decide) (by decide) h; exact ⟨by omega, by omega⟩,
    fun h => by have t := triple_free_soliton_21_dominance_int (by decide) (by decide) h; exact ⟨by omega, by omega⟩,
    fun h => by have t := triple_free_soliton_21_dominance_int (by decide) (by decide) h; exact ⟨by omega, by omega⟩,
    fun h => by have t := triple_free_soliton_21_dominance_int (by decide) (by decide) h; exact ⟨by omega, by omega⟩⟩

/-- Asymptotic real lower bounds under the exact slope-cone condition
`R < (α - 1) * U` (`α = log 3 / log 2`, matching `R / U < α - 1`). -/
theorem triple_free_soliton_21_asymptotic_real_bounds
    {d1 d21 d2ge2 e' : ℕ} (hd : 1 ≤ d1 + d21 + d2ge2)
    (hR_lt : ((d1 + d21 + 2 * d2ge2 + e' : ℕ) : ℝ) <
      (Real.log 3 / Real.log 2 - 1) * ((d1 + 2 * d21 + 2 * d2ge2 : ℕ) : ℝ)) :
    let α : ℝ := Real.log 3 / Real.log 2
    let d : ℝ := ((d1 + d21 + d2ge2 : ℕ) : ℝ)
    let S : ℝ := (((d1 + 2 * d21 + 2 * d2ge2) + (d1 + d21 + 2 * d2ge2 + e') : ℕ) : ℝ)
    (2 - α) / (α - 1) < (d21 : ℝ) / d ∧ 3 * (2 - α) / α < 3 * (d21 : ℝ) / S := by
  intro α d S
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα_gt1 : 1 < α := (one_lt_div hlog2).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  have hα_lt2 : α < 2 := (div_lt_iff₀ hlog2).mpr (by
    rw [show (2 : ℝ) * Real.log 2 = Real.log 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring]
    exact Real.log_lt_log (by norm_num) (by norm_num))
  have hd_pos : 0 < d := by dsimp [d]; exact_mod_cast (by omega : 0 < d1 + d21 + d2ge2)
  have hS_pos : 0 < S := by
    have : 0 < (d1 + 2 * d21 + 2 * d2ge2) + (d1 + d21 + 2 * d2ge2 + e') := by omega
    dsimp [S]; exact_mod_cast this
  have hR_lt' : (d1 : ℝ) + (d21 : ℝ) + 2 * (d2ge2 : ℝ) + (e' : ℝ) <
      (α - 1) * ((d1 : ℝ) + 2 * (d21 : ℝ) + 2 * (d2ge2 : ℝ)) := by
    push_cast at hR_lt; exact hR_lt
  have hbase : (2 - α) * (d1 : ℝ) + 2 * (2 - α) * (d2ge2 : ℝ) + (e' : ℝ) < (2 * α - 3) * (d21 : ℝ) := by
    linarith
  have hd_eq : d = (d1 : ℝ) + (d21 : ℝ) + (d2ge2 : ℝ) := by dsimp [d]; push_cast; ring
  have hS_eq : S = 2 * (d1 : ℝ) + 3 * (d21 : ℝ) + 4 * (d2ge2 : ℝ) + (e' : ℝ) := by dsimp [S]; push_cast; ring
  have h2n : (0 : ℝ) ≤ (d2ge2 : ℝ) := Nat.cast_nonneg d2ge2
  have hen : (0 : ℝ) ≤ (e' : ℝ) := Nat.cast_nonneg e'
  have hcore : (2 - α) * d < (α - 1) * (d21 : ℝ) := by nlinarith
  have hscore : 3 * (2 - α) * S < 3 * α * (d21 : ℝ) := by nlinarith
  exact ⟨by rw [div_lt_div_iff₀ (by linarith) hd_pos]; linarith,
    by rw [div_lt_div_iff₀ (by linarith) hS_pos]; linarith⟩

/-! ## 4. Pure-Block `2`-Adic Injectivity & Zero-Hypothesis `SB #742` Upgrade (`W91-C3a`) -/

/-- Pure shortcut block `1^u 0^r` matching head-first `blockCarry`. -/
def pureBlock (u r : ℕ) : List Bool := List.replicate u true ++ List.replicate r false

/-- Exact closed forms for `pureBlock u r`. -/
lemma pureBlock_closed_forms (u r : ℕ) :
    (pureBlock u r).length = u + r ∧ blockOnes (pureBlock u r) = u ∧
    blockCarry (pureBlock u r) = (3 : ℤ) ^ u - (2 : ℤ) ^ u ∧
    blockDenom (pureBlock u r) = (2 : ℤ) ^ (u + r) - (3 : ℤ) ^ u ∧
    blockDenom (pureBlock u r) + blockCarry (pureBlock u r) = (2 : ℤ) ^ u * ((2 : ℤ) ^ r - 1) := by
  have hlen : (pureBlock u r).length = u + r := by simp [pureBlock]
  have hones_f : ∀ k : ℕ, blockOnes (List.replicate k false) = 0 := fun k => by
    induction k with | zero => rfl | succ _ ih => simp [List.replicate_succ, blockOnes, ih]
  have hones_t : ∀ k : ℕ, blockOnes (List.replicate k true) = k := fun k => by
    induction k with | zero => rfl | succ _ ih => simp [List.replicate_succ, blockOnes, ih]; omega
  have happ : ∀ l1 l2 : List Bool, blockOnes (l1 ++ l2) = blockOnes l1 + blockOnes l2 := fun l1 l2 => by
    induction l1 with | nil => simp [blockOnes] | cons _ _ ih => simp [blockOnes, ih]; omega
  have hones : blockOnes (pureBlock u r) = u := by simp [pureBlock, happ, hones_t, hones_f]
  have hcarry_f : ∀ k : ℕ, blockCarry (List.replicate k false) = 0 := fun k => by
    induction k with | zero => rfl | succ _ ih => simp [List.replicate_succ, blockCarry, ih]
  have hcarry_t : ∀ k : ℕ, blockCarry (List.replicate k true) = (3 : ℤ) ^ k - (2 : ℤ) ^ k := fun k => by
    induction k with
    | zero => simp [blockCarry]
    | succ _ ih => simp only [List.replicate_succ, blockCarry, ↓reduceIte, ih, hones_t, pow_succ']; ring
  have hcarry : blockCarry (pureBlock u r) = (3 : ℤ) ^ u - (2 : ℤ) ^ u := by
    unfold pureBlock; rw [blockCarry_append, hones_f, hcarry_f, hcarry_t]; simp
  have hdenom : blockDenom (pureBlock u r) = (2 : ℤ) ^ (u + r) - (3 : ℤ) ^ u := by
    unfold blockDenom; rw [hlen, hones]
  exact ⟨hlen, hones, hcarry, hdenom, by rw [hdenom, hcarry, pow_add]; ring⟩

/-- Universal `gcd(d_{u,r}, 6) = 1` and `gcd(3^u - 2^u, d_{u,r}) = gcd(3^u - 2^u, 2^r - 1)`. -/
theorem pureBlock_gcd_identities {u r : ℕ} (hu : 1 ≤ u) :
    Int.gcd (blockDenom (pureBlock u r)) 6 = 1 ∧
    Int.gcd ((3 : ℤ) ^ u - (2 : ℤ) ^ u) (blockDenom (pureBlock u r)) =
      Int.gcd ((3 : ℤ) ^ u - (2 : ℤ) ^ u) ((2 : ℤ) ^ r - 1) := by
  obtain ⟨_, _, hC, hD, hsum⟩ := pureBlock_closed_forms u r
  have h2u : (2 : ℤ) ^ u % 2 = 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0); rw [hk, pow_succ']; omega
  have h2e : (2 : ℤ) ^ (u + r) % 2 = 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u + r ≠ 0); rw [hk, pow_succ']; omega
  have h3o : ∀ k : ℕ, (3 : ℤ) ^ k % 2 = 1 := fun k => by
    induction k with | zero => norm_num | succ _ ih => rw [pow_succ']; omega
  have h2m3 : ∀ k : ℕ, (2 : ℤ) ^ k % 3 = 1 ∨ (2 : ℤ) ^ k % 3 = 2 := fun k => by
    induction k with | zero => left; norm_num | succ _ ih =>
      rw [pow_succ']; rcases ih with h | h <;> [right; left] <;> omega
  have h3m : (3 : ℤ) ^ u % 3 = 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0); rw [hk, pow_succ']; omega
  have hg6 : Int.gcd (blockDenom (pureBlock u r)) 6 = 1 := by
    have hg : Int.gcd (blockDenom (pureBlock u r)) 6 ∣ 6 := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
    have hnd2 : ¬ (2 ∣ Int.gcd (blockDenom (pureBlock u r)) 6) := fun hd => by
      have : (2 : ℤ) ∣ blockDenom (pureBlock u r) := dvd_trans (Int.natCast_dvd_natCast.mpr hd) (Int.gcd_dvd_left _ _)
      rw [hD] at this; have := h3o u; omega
    have hnd3 : ¬ (3 ∣ Int.gcd (blockDenom (pureBlock u r)) 6) := fun hd => by
      have : (3 : ℤ) ∣ blockDenom (pureBlock u r) := dvd_trans (Int.natCast_dvd_natCast.mpr hd) (Int.gcd_dvd_left _ _)
      rw [hD] at this; rcases h2m3 (u + r) with h | h <;> omega
    have hle := Nat.le_of_dvd (by decide) hg; have hpos := Nat.pos_of_dvd_of_pos hg (by decide)
    interval_cases h : Int.gcd (blockDenom (pureBlock u r)) 6 <;> simp_all
  refine ⟨hg6, ?_⟩
  set C : ℤ := (3 : ℤ) ^ u - (2 : ℤ) ^ u; set D : ℤ := blockDenom (pureBlock u r)
  have h1 : Int.gcd C D = Int.gcd C (D + C) := Nat.dvd_antisymm
    (Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (by simpa using Int.gcd_dvd_left C D))
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (dvd_add (Int.gcd_dvd_right C D) (Int.gcd_dvd_left C D)))))
    (Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (by simpa using Int.gcd_dvd_left C (D + C)))
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (by simpa using dvd_sub (Int.gcd_dvd_right C (D + C)) (Int.gcd_dvd_left C (D + C))))))
  have hC_odd : C % 2 = 1 := by dsimp [C]; have := h3o u; omega
  have hcop2C : Nat.Coprime C.natAbs (2 ^ u) :=
    (Nat.coprime_comm.mp (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
      have : (2 : ℤ) ∣ C := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd); omega)).pow_right u
  rw [h1, ← hC, hsum]; unfold Int.gcd
  rw [Int.natAbs_mul, show ((2 : ℤ) ^ u).natAbs = 2 ^ u by rw [Int.natAbs_pow]; norm_num,
      Nat.gcd_comm (blockCarry (pureBlock u r)).natAbs,
      Nat.gcd_comm (blockCarry (pureBlock u r)).natAbs, hC]
  exact hcop2C.symm.gcd_mul_left_cancel ((2 : ℤ) ^ r - 1).natAbs

/-- Exact `r = 0` degeneracy (`x*(1^u 0^0) = -1`) and positivity non-degeneracy (`< 0 ≠ 0`). -/
theorem pureBlock_r0_degeneracy_and_pos_nondegen {u : ℕ} {c x : ℤ}
    (hu : 1 ≤ u) (hc : 1 ≤ c) (hx : 1 ≤ x) :
    blockDenom (pureBlock u 0) = -blockCarry (pureBlock u 0) ∧
    blockDenom (pureBlock u 0) * x - c * blockCarry (pureBlock u 0) = -((3 : ℤ) ^ u - (2 : ℤ) ^ u) * (x + c) ∧
    blockDenom (pureBlock u 0) * x - c * blockCarry (pureBlock u 0) < 0 := by
  obtain ⟨_, _, hC, hD, _⟩ := pureBlock_closed_forms u 0
  have hpos : (0 : ℤ) < (3 : ℤ) ^ u - (2 : ℤ) ^ u :=
    sub_pos.mpr (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega))
  exact ⟨by rw [hD, hC]; simp, by rw [hD, hC]; simp; ring, by rw [hD, hC]; simp; nlinarith⟩

/-- **Denominator-cleared `2`-adic strict injectivity of `x*(1^u 0^r)` (`W91-C3a`, `0` axioms).** -/
theorem pureBlock_fixed_point_injective_cleared
    {ua ra ub rb : ℕ} (hua : 1 ≤ ua) (hra : 1 ≤ ra) (hub : 1 ≤ ub) (hrb : 1 ≤ rb)
    (heq : ((3 : ℤ) ^ ua - (2 : ℤ) ^ ua) * ((2 : ℤ) ^ (ub + rb) - (3 : ℤ) ^ ub) =
      ((3 : ℤ) ^ ub - (2 : ℤ) ^ ub) * ((2 : ℤ) ^ (ua + ra) - (3 : ℤ) ^ ua)) :
    ua = ub ∧ ra = rb := by
  have hcross : (2 : ℤ) ^ ub * ((3 : ℤ) ^ ua - (2 : ℤ) ^ ua) * ((2 : ℤ) ^ rb - 1) =
      (2 : ℤ) ^ ua * ((3 : ℤ) ^ ub - (2 : ℤ) ^ ub) * ((2 : ℤ) ^ ra - 1) := by
    have ha : (2 : ℤ) ^ (ua + ra) - (3 : ℤ) ^ ua = (2 : ℤ) ^ ua * ((2 : ℤ) ^ ra - 1) - ((3 : ℤ) ^ ua - (2 : ℤ) ^ ua) := by
      rw [pow_add]; ring
    have hb : (2 : ℤ) ^ (ub + rb) - (3 : ℤ) ^ ub = (2 : ℤ) ^ ub * ((2 : ℤ) ^ rb - 1) - ((3 : ℤ) ^ ub - (2 : ℤ) ^ ub) := by
      rw [pow_add]; ring
    rw [ha, hb] at heq; linarith
  have hodd_32r : ∀ u r : ℕ, 1 ≤ u → 1 ≤ r →
      (((3 : ℤ) ^ u - (2 : ℤ) ^ u) % 2 = 1) ∧ (((2 : ℤ) ^ r - 1) % 2 = 1) := fun u r hu hr => by
    have h2u : (2 : ℤ) ^ u % 2 = 0 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0); rw [hk, pow_succ']; omega
    have h2r : (2 : ℤ) ^ r % 2 = 0 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0); rw [hk, pow_succ']; omega
    have h3u : ∀ k : ℕ, (3 : ℤ) ^ k % 2 = 1 := fun k => by
      induction k with | zero => norm_num | succ _ ih => rw [pow_succ']; omega
    exact ⟨by have := h3u u; omega, by omega⟩
  have ⟨h32a_o, h2ra_o⟩ := hodd_32r ua ra hua hra
  have ⟨h32b_o, h2rb_o⟩ := hodd_32r ub rb hub hrb
  have hu_eq : ua = ub := by
    have hoddL : (((3 : ℤ) ^ ua - (2 : ℤ) ^ ua) * ((2 : ℤ) ^ rb - 1)) % 2 = 1 :=
      Int.odd_iff.mp ((Int.odd_iff.mpr h32a_o).mul (Int.odd_iff.mpr h2rb_o))
    have hoddR : (((3 : ℤ) ^ ub - (2 : ℤ) ^ ub) * ((2 : ℤ) ^ ra - 1)) % 2 = 1 :=
      Int.odd_iff.mp ((Int.odd_iff.mpr h32b_o).mul (Int.odd_iff.mpr h2ra_o))
    have hno_lt : ∀ {u1 r1 u2 r2 : ℕ}, u1 < u2 →
        (2 : ℤ) ^ u2 * ((3 : ℤ) ^ u1 - (2 : ℤ) ^ u1) * ((2 : ℤ) ^ r2 - 1) =
          (2 : ℤ) ^ u1 * ((3 : ℤ) ^ u2 - (2 : ℤ) ^ u2) * ((2 : ℤ) ^ r1 - 1) →
        (((3 : ℤ) ^ u2 - (2 : ℤ) ^ u2) * ((2 : ℤ) ^ r1 - 1)) % 2 = 1 → False := by
      intro u1 r1 u2 r2 hlt hc ho
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hlt
      have h2p : (2 : ℤ) ^ u2 = (2 : ℤ) ^ u1 * (2 : ℤ) ^ (t + 1) := by rw [show u2 = u1 + (t + 1) by omega, pow_add]
      have hmul_eq : (2 : ℤ) ^ u1 * ((2 : ℤ) ^ (t + 1) * (((3 : ℤ) ^ u1 - (2 : ℤ) ^ u1) * ((2 : ℤ) ^ r2 - 1))) =
          (2 : ℤ) ^ u1 * (((3 : ℤ) ^ u2 - (2 : ℤ) ^ u2) * ((2 : ℤ) ^ r1 - 1)) := by
        calc (2 : ℤ) ^ u1 * ((2 : ℤ) ^ (t + 1) * (((3 : ℤ) ^ u1 - (2 : ℤ) ^ u1) * ((2 : ℤ) ^ r2 - 1)))
            = ((2 : ℤ) ^ u1 * (2 : ℤ) ^ (t + 1)) * ((3 : ℤ) ^ u1 - (2 : ℤ) ^ u1) * ((2 : ℤ) ^ r2 - 1) := by ring
          _ = (2 : ℤ) ^ u2 * ((3 : ℤ) ^ u1 - (2 : ℤ) ^ u1) * ((2 : ℤ) ^ r2 - 1) := by rw [← h2p]
          _ = (2 : ℤ) ^ u1 * ((3 : ℤ) ^ u2 - (2 : ℤ) ^ u2) * ((2 : ℤ) ^ r1 - 1) := hc
          _ = (2 : ℤ) ^ u1 * (((3 : ℤ) ^ u2 - (2 : ℤ) ^ u2) * ((2 : ℤ) ^ r1 - 1)) := by ring
      have hdiv := mul_left_cancel₀ (pow_ne_zero u1 (by norm_num : (2 : ℤ) ≠ 0)) hmul_eq
      have : (((3 : ℤ) ^ u2 - (2 : ℤ) ^ u2) * ((2 : ℤ) ^ r1 - 1)) % 2 = 0 := by
        rw [← hdiv]; exact Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left ⟨(2 : ℤ) ^ t, by rw [pow_succ']⟩ _)
      omega
    rcases lt_trichotomy ua ub with hlt | he | hgt
    · exact (hno_lt hlt hcross hoddR).elim
    · exact he
    · exact (hno_lt hgt hcross.symm hoddL).elim
  subst hu_eq
  have hcancel := mul_left_cancel₀ (pow_ne_zero ua (by norm_num : (2 : ℤ) ≠ 0))
    (by linarith [hcross] : (2 : ℤ) ^ ua * (((3 : ℤ) ^ ua - (2 : ℤ) ^ ua) * ((2 : ℤ) ^ rb - 1)) =
      (2 : ℤ) ^ ua * (((3 : ℤ) ^ ua - (2 : ℤ) ^ ua) * ((2 : ℤ) ^ ra - 1)))
  have h32_pos : (0 : ℤ) < (3 : ℤ) ^ ua - (2 : ℤ) ^ ua :=
    sub_pos.mpr (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega))
  have hr_pow : (2 : ℤ) ^ rb = (2 : ℤ) ^ ra := by linarith [mul_left_cancel₀ h32_pos.ne' hcancel]
  exact ⟨rfl, ((pow_right_inj₀ (by norm_num : (0 : ℤ) < 2) (by norm_num : (2 : ℤ) ≠ 1)).mp hr_pow).symm⟩

/-- **Exact non-zero `3`-term switch identity for distinct pure blocks (`W91-C3a`, `0` axioms).** -/
theorem pureBlock_three_term_switch_identity
    {ua ra ub rb ka kb : ℕ} {c z_mid αa βb : ℤ}
    (hua : 1 ≤ ua) (hub : 1 ≤ ub) (hc : 1 ≤ c)
    (hne : ¬ (ua = ub ∧ ra = rb)) (hnot00 : ¬ (ra = 0 ∧ rb = 0))
    (h1 : blockDenom (pureBlock ua ra) * z_mid - c * blockCarry (pureBlock ua ra) = (3 : ℤ) ^ (ua * ka) * αa)
    (h2 : blockDenom (pureBlock ub rb) * z_mid - c * blockCarry (pureBlock ub rb) = (2 : ℤ) ^ ((ub + rb) * kb) * βb) :
    let rhs := c * ((2 : ℤ) ^ ub * ((2 : ℤ) ^ rb - 1) * ((3 : ℤ) ^ ua - (2 : ℤ) ^ ua) -
      (2 : ℤ) ^ ua * ((2 : ℤ) ^ ra - 1) * ((3 : ℤ) ^ ub - (2 : ℤ) ^ ub))
    blockDenom (pureBlock ua ra) * (2 : ℤ) ^ ((ub + rb) * kb) * βb -
      blockDenom (pureBlock ub rb) * (3 : ℤ) ^ (ua * ka) * αa = rhs ∧ rhs ≠ 0 := by
  obtain ⟨_, _, hCa, _, hsuma⟩ := pureBlock_closed_forms ua ra
  obtain ⟨_, _, hCb, _, hsumb⟩ := pureBlock_closed_forms ub rb
  intro rhs
  have hdet_eq : blockDenom (pureBlock ub rb) * blockCarry (pureBlock ua ra) -
      blockDenom (pureBlock ua ra) * blockCarry (pureBlock ub rb) =
      (2 : ℤ) ^ ub * ((2 : ℤ) ^ rb - 1) * ((3 : ℤ) ^ ua - (2 : ℤ) ^ ua) -
        (2 : ℤ) ^ ua * ((2 : ℤ) ^ ra - 1) * ((3 : ℤ) ^ ub - (2 : ℤ) ^ ub) := by
    have ha : blockDenom (pureBlock ua ra) = (2 : ℤ) ^ ua * ((2 : ℤ) ^ ra - 1) - blockCarry (pureBlock ua ra) := by linarith
    have hb : blockDenom (pureBlock ub rb) = (2 : ℤ) ^ ub * ((2 : ℤ) ^ rb - 1) - blockCarry (pureBlock ub rb) := by linarith
    rw [ha, hb, hCa, hCb]; ring
  have hid : blockDenom (pureBlock ua ra) * (2 : ℤ) ^ ((ub + rb) * kb) * βb -
      blockDenom (pureBlock ub rb) * (3 : ℤ) ^ (ua * ka) * αa = rhs := by
    have h1' := congrArg (blockDenom (pureBlock ub rb) * ·) h1
    have h2' := congrArg (blockDenom (pureBlock ua ra) * ·) h2
    dsimp [rhs]; rw [← hdet_eq]; linarith
  refine ⟨hid, fun hzero => ?_⟩
  have hdet0 : (2 : ℤ) ^ ub * ((2 : ℤ) ^ rb - 1) * ((3 : ℤ) ^ ua - (2 : ℤ) ^ ua) =
      (2 : ℤ) ^ ua * ((2 : ℤ) ^ ra - 1) * ((3 : ℤ) ^ ub - (2 : ℤ) ^ ub) := by
    have := (mul_eq_zero.mp hzero).resolve_left (by omega); linarith
  have hpos_t : ∀ u r : ℕ, 1 ≤ u → 1 ≤ r → 0 < (2 : ℤ) ^ u * ((2 : ℤ) ^ r - 1) := fun u r _ hr =>
    mul_pos (by positivity) (by
      have : (2 : ℤ) ≤ (2 : ℤ) ^ r := by exact_mod_cast (by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr)
      omega)
  by_cases hra0 : ra = 0
  · have := mul_pos (hpos_t ub rb hub (by omega))
      (sub_pos.mpr (pow_lt_pow_left₀ (by norm_num : (2 : ℤ) < 3) (by norm_num : (0 : ℤ) ≤ 2) (by omega : ua ≠ 0)))
    rw [hra0, pow_zero, sub_self, mul_zero, zero_mul] at hdet0; linarith
  · by_cases hrb0 : rb = 0
    · have := mul_pos (hpos_t ua ra hua (by omega))
        (sub_pos.mpr (pow_lt_pow_left₀ (by norm_num : (2 : ℤ) < 3) (by norm_num : (0 : ℤ) ≤ 2) (by omega : ub ≠ 0)))
      rw [hrb0, pow_zero, sub_self, mul_zero, zero_mul] at hdet0; linarith
    · exact hne (pureBlock_fixed_point_injective_cleared hua (by omega) hub (by omega) (by rw [pow_add, pow_add]; linarith))

/-- **Zero-hypothesis simple-cycle upgrade of `SB #742` (`W91-C3a`, Caveat 4, `0` axioms).** -/
theorem all_simple_pureBlock_pos_cycles_finite_zero_hyp
    (c : ℤ) (hc : 1 ≤ c) (params : List (ℕ × ℕ)) (hne : params ≠ []) (hu : ∀ p ∈ params, 1 ≤ p.1) :
    ∃ (S_star X_star : ℕ),
      ∀ (L : Fin params.length → ℕ) (x : Fin (params.length + 1) → ℤ),
        (∀ j, 1 ≤ L j) → (∀ j, 1 ≤ x j) →
        (∀ j : Fin params.length, x ⟨j.1 + 1, by omega⟩ ≠ x ⟨j.1, by omega⟩) →
        x ⟨params.length, Nat.lt_succ_self _⟩ = x ⟨0, Nat.pos_of_ne_zero (by simp [hne])⟩ →
        (∀ j : Fin params.length,
          let P := pureBlock (params.get j).1 (params.get j).2
          (2 : ℤ) ^ (P.length * L j) * (blockDenom P * x ⟨j.1 + 1, by omega⟩ - c * blockCarry P) =
            (3 : ℤ) ^ (blockOnes P * L j) * (blockDenom P * x ⟨j.1, by omega⟩ - c * blockCarry P)) →
        (∑ j : Fin params.length, ((params.get j).1 + (params.get j).2) * L j) ≤ S_star ∧
        (∀ j, x j ≤ (X_star : ℤ)) := by
  let blocks : List (List Bool) := params.map fun p => pureBlock p.1 p.2
  have hbne : blocks ≠ [] := by simp [blocks, hne]
  have hbpos : ∀ P ∈ blocks, 1 ≤ P.length := fun P hP => by
    simp only [blocks, List.mem_map] at hP; obtain ⟨p, hp, rfl⟩ := hP
    rw [(pureBlock_closed_forms p.1 p.2).1]; have := hu p hp; omega
  obtain ⟨S_star, X_star, hfin⟩ := all_kBlock_nondegen_pos_cycles_finite_unconditional c hc blocks hbne hbpos
  have hblen : blocks.length = params.length := List.length_map _
  refine ⟨S_star, X_star, fun L x hL hx hdiff hcyc hrec => ?_⟩
  let castF : Fin blocks.length ≃ Fin params.length := finCongr hblen
  have hnd_auto : ∀ j : Fin blocks.length,
      blockDenom (blocks.get j) * x ⟨(castF j).1, by omega⟩ ≠ c * blockCarry (blocks.get j) := fun j hhit => by
    set P := blocks.get j
    have hP_eq : P = pureBlock (params.get (castF j)).1 (params.get (castF j)).2 := by simp [P, blocks, castF]
    have hP_len : 1 ≤ P.length := hbpos P (List.get_mem blocks j)
    have hstep := hrec (castF j); dsimp only at hstep; rw [← hP_eq] at hstep
    rw [sub_eq_zero.mpr hhit, mul_zero] at hstep
    have hlhs0 := (mul_eq_zero.mp hstep).resolve_left (pow_ne_zero _ (by norm_num))
    exact hdiff (castF j) (mul_left_cancel₀ (block_denom_odd_and_ne_zero hP_len).2 (by linarith))
  have hcyc' : x ⟨blocks.length, by omega⟩ = x ⟨0, Nat.pos_of_ne_zero (by simp [hne])⟩ := by simp [hblen, hcyc]
  have hres := hfin (fun j => L (castF j)) (fun i => x ⟨i.1, by omega⟩)
    (fun j => hL (castF j)) (fun i => hx ⟨i.1, by omega⟩) hcyc'
    (fun j => by simpa [blocks, castF] using hrec (castF j)) hnd_auto
  refine ⟨?_, fun i => hres.2 ⟨i.1, by omega⟩⟩
  have hsum_eq : (∑ j : Fin blocks.length, (blocks.get j).length * L (castF j)) =
      ∑ j : Fin params.length, ((params.get j).1 + (params.get j).2) * L j :=
    Fintype.sum_equiv castF _ _ fun j => by simp [blocks, castF, (pureBlock_closed_forms _ _).1]
  exact hsum_eq ▸ hres.1

/-! ## 5. Non-Vacuity & Foil Witnesses + Principal `SB #744` Bundle -/

/-- Concrete non-vacuity and multi-foil witnesses for `SB #744`. -/
theorem w91_f3_nonvacuity_and_foil_witnesses :
    (blockDenom (pureBlock 1 1) = 1 ∧ blockCarry (pureBlock 1 1) = 1 ∧
      blockDenom (pureBlock 1 1) * 1 = 1 * blockCarry (pureBlock 1 1)) ∧
    ((2 : ℤ) ^ 2 * 5 = 3 * 1 + 17 ∧ (2 : ℤ) ^ 5 * 1 = 3 * 5 + 17) ∧
    (blockCarry [true, true, false, true, false] = 23 ∧
      (2 : ℤ) ^ 5 * 23 - (3 : ℤ) ^ 3 * 23 = 5 * 23 ∧ 2 * (1 : ℕ) = 1 + 1 ∧ 5 * (3 : ℕ) = 3 * 5) ∧
    (blockCarry word3x13at131 = 24469883 ∧
      blockCarry word3x13at131 - 905 * cyclotomicQuot 3 ((2 : ℤ) ^ 8) ((3 : ℤ) ^ 5) = -144577782) ∧
    (blockCarry [true, true, false, true, true, false, true, false] = 319 ∧
      (2 : ℤ) ^ 8 - (3 : ℤ) ^ 5 = 13 ∧ 3 * (2 : ℕ) = 2 * 3 ∧ 4 * (3 : ℕ) = 3 * 4) ∧
    ((2 : ℤ) ^ 11 - (3 : ℤ) ^ 7 = -139) ∧
    (blockDenom (pureBlock 2 1) = -1 ∧ blockCarry (pureBlock 2 1) = 5 ∧
      blockDenom (pureBlock 2 1) * (-5) = 1 * blockCarry (pureBlock 2 1)) :=
  ⟨by simp [pureBlock, blockDenom, blockCarry, blockOnes], by norm_num, by decide,
    ⟨witness_3x13_at_131_dispersion_and_mod_D0.2.2.1,
      witness_3x13_at_131_dispersion_and_mod_D0.2.2.2.1⟩,
    by decide, by norm_num, by simp [pureBlock, blockDenom, blockCarry, blockOnes]⟩

/-- **Principal `SB #744` Bundle (`w91_f3_slope_cones_g_floor_and_zero_hyp_pure_block_core`, `0` Axioms).**
Assembles all seven Gate-5-approved Side-A items, excludes `W91-C1c` (Side B), and records
`collatz_conjecture_closed = false`. -/
theorem w91_f3_slope_cones_g_floor_and_zero_hyp_pure_block_core :
    (IsExactOddThreshold 2 1 13 15 ∧ IsExactOddThreshold 7 4 13 37 ∧
     IsExactOddThreshold 46 29 13 5023 ∧ IsExactOddThreshold 65 41 13 15499 ∧
     IsExactOddThreshold 485 306 13 1297151) ∧
    (IsExactRayCeilingC1 2 1 1 ∧ IsExactRayCeilingC1 5 3 5 ∧ IsExactRayCeilingC1 8 5 31 ∧
     IsExactRayCeilingC1 27 17 146 ∧ IsExactRayCeilingC1 46 29 386 ∧
     IsExactRayCeilingC1 65 41 1192 ∧ IsExactRayCeilingC1 485 306 99780) ∧
    (∃ C₉ : ℝ, CollatzAnalytic.HasTwoLogMeasure 9 C₉ ∧
      ∀ (c x0 : ℤ) (g s0 m0 : ℕ), 1 ≤ c → 1 ≤ x0 → 1 ≤ g → 1 ≤ m0 → m0 ≤ s0 →
        (3 : ℤ) ^ m0 < (2 : ℤ) ^ s0 → (2 : ℤ) ^ s0 * x0 ^ m0 ≤ (3 * x0 + c) ^ m0 →
        let base : ℝ := (3 * (x0 : ℝ)) / (C₉ * (c : ℝ))
        0 < base ∧ base ^ ((1 : ℝ) / 10) ≤ (s0 : ℝ)) ∧
    (∀ (s0 m0 M : ℕ), 1 ≤ m0 → ∀ (blocks : List (List Bool)),
      (∀ B ∈ blocks, B.length = s0) →
      (∀ j : Fin blocks.length, (blocks.length - 1 - j.1) * m0 ≤ tailOnes blocks j.1 + M) →
      let g := blocks.length; let D0 : ℤ := (2 : ℤ) ^ s0 - (3 : ℤ) ^ m0
      let S_res : ℤ := ∑ j : Fin g,
        (3 : ℤ) ^ (tailOnes blocks j.1 + M - (g - 1 - j.1) * m0) * blockCarry (blocks.get j)
      (D0 ∣ blockCarry blocks.flatten ↔ D0 ∣ S_res) ∧
      Int.gcd D0 (cyclotomicQuot g ((2 : ℤ) ^ s0) ((3 : ℤ) ^ m0)) = Int.gcd D0 (g : ℤ)) ∧
    (∀ {c : ℤ} {m : ℕ} (hm : 1 ≤ m), 1 ≤ c → ∀ (r : Fin m → ℕ) (x : Fin m → ℤ),
      (∀ j, 1 ≤ r j) → (∀ j, 1 ≤ x j) →
      (∀ j : Fin m, (2 : ℤ) ^ (r j + 1) * x ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩ = 3 * x j + c) →
      (∀ j, x j ≤ c) ∧ (∀ j, x j % 4 = c % 4) ∧ (c = 1 → ∀ j, x j = 1 ∧ r j = 1)) ∧
    (∀ {ua ra ub rb : ℕ}, 1 ≤ ua → 1 ≤ ra → 1 ≤ ub → 1 ≤ rb →
      ((3 : ℤ) ^ ua - (2 : ℤ) ^ ua) * ((2 : ℤ) ^ (ub + rb) - (3 : ℤ) ^ ub) =
        ((3 : ℤ) ^ ub - (2 : ℤ) ^ ub) * ((2 : ℤ) ^ (ua + ra) - (3 : ℤ) ^ ua) →
      ua = ub ∧ ra = rb) ∧
    (∃ w91_c1c_side_b_excluded : Bool, w91_c1c_side_b_excluded = true) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  have ht := reconciled_x_odd_c13_and_485_306_table
  obtain ⟨C₉, hmeas, hfl⟩ := exists_wu_kappa9_reduced_period_floor
  exact ⟨⟨ht.1, ht.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.1⟩,
    reduced_ray_c1_exact_ceilings,
    ⟨C₉, hmeas, fun c x0 g s0 m0 hc hx hg hm hle hlo hhi =>
      let r := hfl c x0 g s0 m0 hc hx hg hm hle hlo hhi; ⟨r.1, r.2.1⟩⟩,
    fun s0 m0 M hm0 blocks hlen hM =>
      let r := blockCarry_dispersion_mod_D0_and_dvd_iff s0 m0 M hm0 blocks hlen hM; ⟨r.2.1, r.2.2⟩,
    fun hm hc r x hr hx hs =>
      let c := eleven_free_pos_cycle_classification hc hm r x hr hx hs; ⟨c.1, c.2.1, c.2.2.2.1⟩,
    pureBlock_fixed_point_injective_cleared,
    ⟨true, rfl⟩, ⟨false, rfl⟩⟩

end

end CollatzAnalytic.DualLinearDSolitonDominanceAndPureBlockInjectivity

/- APAF Bioinformatics | DualLinearDSolitonDominanceAndPureBlockInjectivity.lean | Approved | 2026-12-30 -/
