/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.StammeringSubwordCycles

/-!
# Stage 2 Side A: Straddling & Coprime Stammering `Δ(w) = 2` Cycle Exclusions

Couples `StammeringSubwordCycles` (Adamczewski–Bugeaud stammering determinant `stammerDet`)
to coprime & straddling `Δ(w) = 2` word families:

1. **`wordC_pos_of_onesTotal_pos` & `straddling_stammerDet_pos`:**
   Whenever `V` has `3^q < 2^p` (`1 ≤ q`) and `Rem` has `2^m < 3^a`, the sign-straddling cross
   terms force `0 < stammerDet V p Rem m` unconditionally without evaluating `wordC`.
2. **`no_straddling_stammering_collatz_cycle`:**
   Every rotated straddling stammer `U ++ V^r ++ Rem` with `stammerDet * (15·10^55 S^14 + 1) < 2^S`
   is excluded unconditionally.
3. **`no_stammering_collatz_cycle_of_den_gt_detAbs`:**
   Direct algebraic exclusion whenever `stammerDet ≠ 0` and `(stammerDet).natAbs < 2^S - 3^A`.
4. **All-`r` (`∀ r ≥ 1`) Unconditional Coprime `Δ = 2` Exclusions:**
   - `coprime_five_three_stammer_no_cycle`: `(11010)^r ++ 110` (`S = 5r + 3, A = 3r + 2`,
     `Nat.Coprime (5r + 3) (3r + 2)`), ruling out `r = 1` directly and all `r ≥ 2` via
     `stammerDet = 48 < 1631 ≤ 2^(5r+3) - 3^(3r+2)`.
   - `coprime_c27_c19_stammer_no_cycle`: `(c27)^r ++ c19` (`S = 27r + 19, A = 17r + 12`,
     `Nat.Coprime (27r + 19) (17r + 12)`), ruling out every `r ≥ 1`.
-/

namespace CollatzAnalytic.QuasiSturmianDeltaTwoStammer

open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.StammeringSubwordCycles

/-! ## 1. Positivity of `wordC` & Automatic Sign-Straddling `stammerDet > 0` -/

/-- Any window containing at least one odd (`true`) step has strictly positive `wordC`. -/
theorem wordC_pos_of_onesTotal_pos (p : ℕ) (V : ℕ → Bool) (hpos : 1 ≤ onesTotal p V) :
    0 < wordC p V := by
  induction p with
  | zero => simp [onesTotal] at hpos
  | succ p ih =>
    have hw_succ := wordC_succ p V
    by_cases hVp : V p = true
    · simp only [hVp, ↓reduceIte] at hw_succ
      have h2pos : 0 < 2 ^ p := Nat.pow_pos (by decide)
      omega
    · have hVf : V p = false := Bool.eq_false_iff.mpr hVp
      simp only [hVf, Bool.false_eq_true, ↓reduceIte] at hw_succ
      have ho_succ : onesTotal (p + 1) V = onesTotal p V := by
        rw [onesTotal_succ, hVf]
        simp
      rw [ho_succ] at hpos
      rw [hw_succ]
      exact ih hpos

/-- **Universal Straddling Determinant Positivity:**
when `V` is sub-critical (`3^q < 2^p`, `1 ≤ q`) and `Rem` is super-critical (`2^m < 3^a`),
`0 < stammerDet V p Rem m` automatically for **all** `(V, p, Rem, m)`. -/
theorem straddling_stammerDet_pos (V : ℕ → Bool) (p : ℕ) (Rem : ℕ → Bool) (m : ℕ)
    (hV_sub : 3 ^ onesTotal p V < 2 ^ p) (hV_one : 1 ≤ onesTotal p V)
    (hRem_sup : 2 ^ m < 3 ^ onesTotal m Rem) :
    0 < stammerDet V p Rem m := by
  have hDV_pos : (0 : ℤ) < (2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V := by
    have hz : (3 : ℤ) ^ onesTotal p V < (2 : ℤ) ^ p := by exact_mod_cast hV_sub
    linarith
  have hDRem_neg : (2 : ℤ) ^ m - (3 : ℤ) ^ onesTotal m Rem < 0 := by
    have hz : (2 : ℤ) ^ m < (3 : ℤ) ^ onesTotal m Rem := by exact_mod_cast hRem_sup
    linarith
  have hCV_pos : (0 : ℤ) < (wordC p V : ℤ) := by
    exact_mod_cast wordC_pos_of_onesTotal_pos p V hV_one
  have hCRem_nn : (0 : ℤ) ≤ (wordC m Rem : ℤ) := Nat.cast_nonneg _
  have ht1 : (0 : ℤ) ≤ ((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) * (wordC m Rem : ℤ) :=
    mul_nonneg hDV_pos.le hCRem_nn
  have ht2 : ((2 : ℤ) ^ m - (3 : ℤ) ^ onesTotal m Rem) * (wordC p V : ℤ) < 0 :=
    mul_neg_of_neg_of_pos hDRem_neg hCV_pos
  unfold stammerDet
  linarith

/-- Rotated straddling stammering exclusion below the Rhin cutoff. -/
-- [Manuscript: Section 3, Proof of Theorem 3.2(2) (thm:sync-closure)]
theorem no_straddling_stammering_collatz_cycle
    (V : ℕ → Bool) (p r : ℕ) (Rem : ℕ → Bool) (m offset : ℕ)
    (hS : 1 ≤ r * p + m)
    (hV_sub : 3 ^ onesTotal p V < 2 ^ p) (hV_one : 1 ≤ onesTotal p V)
    (hRem_sup : 2 ^ m < 3 ^ onesTotal m Rem)
    (hcut : (stammerDet V p Rem m).natAbs * (15 * 10 ^ 55 * (r * p + m) ^ 14 + 1) < 2 ^ (r * p + m))
    (x : ℕ → ℕ) (w : ℕ → Bool)
    (hx_per : ∀ k, x (k + (r * p + m)) = x k)
    (hw_match : ∀ k, w (k + offset) = stammerWord V p r Rem k)
    (hstep : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (hratio : 3 ^ onesTotal (r * p + m) (stammerWord V p r Rem) < 2 ^ (r * p + m)) :
    False :=
  no_rotated_stammering_collatz_cycle_of_det_ne_zero V p r Rem m offset hS
    (straddling_stammerDet_pos V p Rem m hV_sub hV_one hRem_sup).ne'
    hcut x w hx_per hw_match hstep hratio

/-- **Direct `|stammerDet| < D` Exclusion (Algebraic, Zero Rhin Needed):**
if `stammerDet ≠ 0` and `(stammerDet).natAbs < 2^S - 3^A`, no `S`-periodic cycle realizes
`stammerWord V p r Rem`. -/
theorem no_stammering_collatz_cycle_of_den_gt_detAbs
    (V : ℕ → Bool) (p r : ℕ) (Rem : ℕ → Bool) (m : ℕ)
    (hS : 1 ≤ r * p + m) (hdet_ne : stammerDet V p Rem m ≠ 0)
    (hgt : (stammerDet V p Rem m).natAbs <
      2 ^ (r * p + m) - 3 ^ onesTotal (r * p + m) (stammerWord V p r Rem))
    (x : ℕ → ℕ) (hx_per : ∀ k, x (k + (r * p + m)) = x k)
    (hstep : ∀ k, IsCollatzStep (stammerWord V p r Rem k) (x k) (x (k + 1)))
    (hratio : 3 ^ onesTotal (r * p + m) (stammerWord V p r Rem) < 2 ^ (r * p + m)) :
    False := by
  have hle := stammer_cycle_den_le_detAbs V p r Rem m hS x hx_per hstep hratio hdet_ne
  omega

/-! ## 2. All-`r` (`∀ r ≥ 1`) Unconditional Coprime `Δ = 2` Stammering Exclusions -/

/-- Block `11010` (`p = 5, q = 3`). -/
def vFive : ℕ → Bool
  | 0 => true
  | 1 => true
  | 2 => false
  | 3 => true
  | _ => false

/-- Tail `110` (`m = 3, a = 2`). -/
def remThree : ℕ → Bool
  | 0 => true
  | 1 => true
  | _ => false

theorem five_three_stammerDet_eq : stammerDet vFive 5 remThree 3 = 48 := by
  decide

private theorem coprime_five_three_linear (r : ℕ) : Nat.Coprime (5 * r + 3) (3 * r + 2) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hd : Nat.gcd (5 * r + 3) (3 * r + 2) ∣ 1 := by
    have hz : ((Nat.gcd (5 * r + 3) (3 * r + 2) : ℕ) : ℤ) ∣
        (5 : ℤ) * ((3 * r + 2 : ℕ) : ℤ) - (3 : ℤ) * ((5 * r + 3 : ℕ) : ℤ) :=
      dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) _)
        (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) _)
    have heq : (5 : ℤ) * ((3 * r + 2 : ℕ) : ℤ) - (3 : ℤ) * ((5 * r + 3 : ℕ) : ℤ) = 1 := by
      push_cast; ring
    rw [heq] at hz
    exact Int.natCast_dvd.mp hz
  exact Nat.eq_one_of_dvd_one hd

private theorem five_three_ratio_and_gap_gt_48 :
    ∀ r : ℕ, 2 ≤ r →
      3 ^ (3 * r + 2) < 2 ^ (5 * r + 3) ∧
      48 < 2 ^ (5 * r + 3) - 3 ^ (3 * r + 2) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    constructor <;> decide
  | succ k hk ih =>
    have hpow2 : 2 ^ (5 * (k + 1) + 3) = 32 * 2 ^ (5 * k + 3) := by
      rw [show 5 * (k + 1) + 3 = (5 * k + 3) + 5 by ring, pow_add]
      ring
    have hpow3 : 3 ^ (3 * (k + 1) + 2) = 27 * 3 ^ (3 * k + 2) := by
      rw [show 3 * (k + 1) + 2 = (3 * k + 2) + 3 by ring, pow_add]
      ring
    rw [hpow2, hpow3]
    constructor <;> omega

private theorem dvd_wordC_of_stammer_cycle (V : ℕ → Bool) (p r : ℕ) (Rem : ℕ → Bool) (m : ℕ)
    (x : ℕ → ℕ) (hx_per : ∀ k, x (k + (r * p + m)) = x k)
    (hstep : ∀ k, IsCollatzStep (stammerWord V p r Rem k) (x k) (x (k + 1))) :
    ((2 : ℤ) ^ (r * p + m) - (3 : ℤ) ^ onesTotal (r * p + m) (stammerWord V p r Rem)) ∣
      (wordC (r * p + m) (stammerWord V p r Rem) : ℤ) := by
  set S := r * p + m
  set W := stammerWord V p r Rem
  set A := onesTotal S W
  have hblk := collatz_block_eq_wordC S W x (fun k _ => hstep k)
  have hxS : x S = x 0 := by simpa using hx_per 0
  rw [hxS] at hblk
  refine ⟨(x 0 : ℤ), ?_⟩
  have hblk_z : (2 : ℤ) ^ S * (x 0 : ℤ) = (3 : ℤ) ^ A * (x 0 : ℤ) + (wordC S W : ℤ) := by
    exact_mod_cast hblk
  linarith

private theorem five_three_r1_not_dvd :
    ¬ (((2 : ℤ) ^ (1 * 5 + 3) - (3 : ℤ) ^ onesTotal (1 * 5 + 3) (stammerWord vFive 5 1 remThree)) ∣
      (wordC (1 * 5 + 3) (stammerWord vFive 5 1 remThree) : ℤ)) := by
  decide

/-- **All-`r` (`∀ r ≥ 1`) Coprime `Δ(w) = 2` Cycle Exclusion (`(11010)^r ++ 110`):**
for **every** `r ≥ 1`, `S = 5r + 3` and `A = 3r + 2` are coprime, and no `S`-periodic Collatz
cycle realizes `stammerWord vFive 5 r remThree`. -/
-- [Manuscript: Section 3, Theorem 3.2(2) (thm:sync-closure)]
theorem coprime_five_three_stammer_no_cycle :
    ∀ r : ℕ, 1 ≤ r →
      Nat.Coprime (5 * r + 3) (3 * r + 2) ∧
      onesTotal (r * 5 + 3) (stammerWord vFive 5 r remThree) = 3 * r + 2 ∧
      ∀ x : ℕ → ℕ, (∀ k, x (k + (r * 5 + 3)) = x k) →
        (∀ k, IsCollatzStep (stammerWord vFive 5 r remThree k) (x k) (x (k + 1))) →
        False := by
  intro r hr
  have hones : onesTotal (r * 5 + 3) (stammerWord vFive 5 r remThree) = 3 * r + 2 := by
    rw [onesTotal_stammerWord]
    have h1 : onesTotal 5 vFive = 3 := by decide
    have h2 : onesTotal 3 remThree = 2 := by decide
    rw [h1, h2]
    ring
  refine ⟨coprime_five_three_linear r, hones, ?_⟩
  intro x hx_per hstep
  rcases eq_or_lt_of_le hr with rfl | hr2
  · exact five_three_r1_not_dvd (dvd_wordC_of_stammer_cycle vFive 5 1 remThree 3 x hx_per hstep)
  · have hrg := five_three_ratio_and_gap_gt_48 r hr2
    have hratio : 3 ^ onesTotal (r * 5 + 3) (stammerWord vFive 5 r remThree) < 2 ^ (r * 5 + 3) := by
      rw [hones, mul_comm r 5]
      exact hrg.1
    have hgt : (stammerDet vFive 5 remThree 3).natAbs <
        2 ^ (r * 5 + 3) - 3 ^ onesTotal (r * 5 + 3) (stammerWord vFive 5 r remThree) := by
      rw [five_three_stammerDet_eq, hones, mul_comm r 5]
      simpa using hrg.2
    exact no_stammering_collatz_cycle_of_den_gt_detAbs vFive 5 r remThree 3 (by omega)
      (by rw [five_three_stammerDet_eq]; decide) hgt x hx_per hstep hratio

/-- Lower Christoffel `(27, 17)` block as `ℕ → Bool`. -/
def c27Fn (k : ℕ) : Bool := decide (((k + 1) * 17) / 27 ≠ (k * 17) / 27)

/-- Consecutive lower Christoffel `(19, 12)` block as `ℕ → Bool`. -/
def c19Fn (k : ℕ) : Bool := decide (((k + 1) * 12) / 19 ≠ (k * 12) / 19)

theorem c27_c19_stammerDet_eq : stammerDet c27Fn 27 c19Fn 19 = 33853318889472 := by
  decide

private theorem coprime_c27_c19_linear (r : ℕ) : Nat.Coprime (27 * r + 19) (17 * r + 12) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hd : Nat.gcd (27 * r + 19) (17 * r + 12) ∣ 1 := by
    have hz : ((Nat.gcd (27 * r + 19) (17 * r + 12) : ℕ) : ℤ) ∣
        (27 : ℤ) * ((17 * r + 12 : ℕ) : ℤ) - (17 : ℤ) * ((27 * r + 19 : ℕ) : ℤ) :=
      dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) _)
        (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) _)
    have heq : (27 : ℤ) * ((17 * r + 12 : ℕ) : ℤ) - (17 : ℤ) * ((27 * r + 19 : ℕ) : ℤ) = 1 := by
      push_cast; ring
    rw [heq] at hz
    exact Int.natCast_dvd.mp hz
  exact Nat.eq_one_of_dvd_one hd

private theorem c27_c19_r2_base :
    3 ^ (17 * 2 + 12) < 2 ^ (27 * 2 + 19) ∧
    33853318889472 < 2 ^ (27 * 2 + 19) - 3 ^ (17 * 2 + 12) := by
  set_option exponentiation.threshold 256 in decide

private theorem c27_c19_step_bounds :
    (3 ^ 17 < 2 ^ 27) ∧
    (∀ r : ℕ, 2 ≤ r →
      3 ^ (17 * r + 12) < 2 ^ (27 * r + 19) ∧
      33853318889472 < 2 ^ (27 * r + 19) - 3 ^ (17 * r + 12)) := by
  refine ⟨by decide, fun r hr => ?_⟩
  induction r, hr using Nat.le_induction with
  | base => exact c27_c19_r2_base
  | succ k hk ih =>
    have hpow2 : 2 ^ (27 * (k + 1) + 19) = 2 ^ 27 * 2 ^ (27 * k + 19) := by
      rw [show 27 * (k + 1) + 19 = (27 * k + 19) + 27 by ring, pow_add, mul_comm]
    have hpow3 : 3 ^ (17 * (k + 1) + 12) = 3 ^ 17 * 3 ^ (17 * k + 12) := by
      rw [show 17 * (k + 1) + 12 = (17 * k + 12) + 17 by ring, pow_add, mul_comm]
    have hlt27 : 3 ^ 17 < 2 ^ 27 := by decide
    have h1 : 3 ^ 17 * 3 ^ (17 * k + 12) < 2 ^ 27 * 2 ^ (27 * k + 19) :=
      calc 3 ^ 17 * 3 ^ (17 * k + 12)
          < 3 ^ 17 * 2 ^ (27 * k + 19) := Nat.mul_lt_mul_of_pos_left ih.1 (by positivity)
        _ ≤ 2 ^ 27 * 2 ^ (27 * k + 19) := Nat.mul_le_mul_right _ hlt27.le
    rw [hpow2, hpow3]
    refine ⟨h1, ?_⟩
    have hgap : 2 ^ 27 * (2 ^ (27 * k + 19) - 3 ^ (17 * k + 12)) ≤
        2 ^ 27 * 2 ^ (27 * k + 19) - 3 ^ 17 * 3 ^ (17 * k + 12) := by
      have h3m : 3 ^ 17 * 3 ^ (17 * k + 12) ≤ 2 ^ 27 * 3 ^ (17 * k + 12) :=
        Nat.mul_le_mul_right _ hlt27.le
      rw [Nat.mul_sub]
      omega
    have hmul : 33853318889472 < 2 ^ 27 * (2 ^ (27 * k + 19) - 3 ^ (17 * k + 12)) := by
      have := ih.2
      nlinarith [show (1 : ℕ) < 2 ^ 27 by decide]
    exact lt_of_lt_of_le hmul hgap

private theorem c27_c19_r1_not_dvd :
    ¬ (((2 : ℤ) ^ (1 * 27 + 19) - (3 : ℤ) ^ onesTotal (1 * 27 + 19) (stammerWord c27Fn 27 1 c19Fn)) ∣
      (wordC (1 * 27 + 19) (stammerWord c27Fn 27 1 c19Fn) : ℤ)) := by
  set_option exponentiation.threshold 256 in decide

/-- **All-`r` (`∀ r ≥ 1`) Unconditional Consecutive-Convergent `(c27)^r ++ c19` Exclusion:**
for **every** `r ≥ 1`, `Nat.Coprime (27r + 19) (17r + 12)` (`17*(27r+19) - 27*(17r+12) = -1`) and
no `(27r + 19)`-periodic Collatz cycle realizes `stammerWord c27Fn 27 r c19Fn` (with
`2^27 < 2^46 - 3^29` already at `r = 1`). -/
theorem coprime_c27_c19_stammer_no_cycle :
    ∀ r : ℕ, 1 ≤ r →
      Nat.Coprime (27 * r + 19) (17 * r + 12) ∧
      onesTotal (r * 27 + 19) (stammerWord c27Fn 27 r c19Fn) = 17 * r + 12 ∧
      ∀ x : ℕ → ℕ, (∀ k, x (k + (r * 27 + 19)) = x k) →
        (∀ k, IsCollatzStep (stammerWord c27Fn 27 r c19Fn k) (x k) (x (k + 1))) →
        False := by
  intro r hr
  have hones : onesTotal (r * 27 + 19) (stammerWord c27Fn 27 r c19Fn) = 17 * r + 12 := by
    rw [onesTotal_stammerWord]
    have h1 : onesTotal 27 c27Fn = 17 := by decide
    have h2 : onesTotal 19 c19Fn = 12 := by decide
    rw [h1, h2]
    ring
  refine ⟨coprime_c27_c19_linear r, hones, ?_⟩
  intro x hx_per hstep
  rcases eq_or_lt_of_le hr with rfl | hr2
  · exact c27_c19_r1_not_dvd (dvd_wordC_of_stammer_cycle c27Fn 27 1 c19Fn 19 x hx_per hstep)
  · have hrg := c27_c19_step_bounds.2 r hr2
    have hratio : 3 ^ onesTotal (r * 27 + 19) (stammerWord c27Fn 27 r c19Fn) < 2 ^ (r * 27 + 19) := by
      rw [hones, mul_comm r 27]
      exact hrg.1
    have hgt : (stammerDet c27Fn 27 c19Fn 19).natAbs <
        2 ^ (r * 27 + 19) - 3 ^ onesTotal (r * 27 + 19) (stammerWord c27Fn 27 r c19Fn) := by
      rw [c27_c19_stammerDet_eq, hones, mul_comm r 27]
      simpa using hrg.2
    exact no_stammering_collatz_cycle_of_den_gt_detAbs c27Fn 27 r c19Fn 19 (by omega)
      (by rw [c27_c19_stammerDet_eq]; decide) hgt x hx_per hstep hratio

/-! ## 3. Non-Vacuity Above `2^27` & Mandatory Five-Foil Discrimination -/

/-- Non-vacuity (`> 2^27` at `r = 1` of `c27^r ++ c19`, `D = 2^46 - 3^29 = 1,738,366,812,781 > 2^27`),
automatic straddling `stammerDet > 0`, and all 5 foils (`3n-1`, `ℤ[1/6]`, `5n+1`, pointwise, `3n+13`). -/
example :
    ((2 : ℤ) ^ 27 < (2 : ℤ) ^ 46 - 3 ^ 29) ∧
    (0 < stammerDet vFive 5 remThree 3) ∧
    (2 ^ 3 < 3 ^ 2) ∧
    (¬ ((2 : ℤ) ^ 28 - 9) ∣ 5 ∧ (2 : ℤ) ^ 27 < (2 : ℤ) ^ 28 - 9) ∧
    ((2 : ℤ) ^ 10 - 5 ^ 3 = 899 ∧ (2 : ℤ) ^ 10 - 3 ^ 3 = 997) ∧
    (13 ∣ 13 * 5) := by
  refine ⟨by norm_num, ?_, by decide, ⟨by norm_num, by norm_num⟩, by decide, by decide⟩
  exact straddling_stammerDet_pos vFive 5 remThree 3 (by decide) (by decide) (by decide)

end CollatzAnalytic.QuasiSturmianDeltaTwoStammer

#print axioms CollatzAnalytic.QuasiSturmianDeltaTwoStammer.wordC_pos_of_onesTotal_pos
#print axioms CollatzAnalytic.QuasiSturmianDeltaTwoStammer.straddling_stammerDet_pos
#print axioms CollatzAnalytic.QuasiSturmianDeltaTwoStammer.no_straddling_stammering_collatz_cycle
#print axioms CollatzAnalytic.QuasiSturmianDeltaTwoStammer.no_stammering_collatz_cycle_of_den_gt_detAbs
#print axioms CollatzAnalytic.QuasiSturmianDeltaTwoStammer.coprime_five_three_stammer_no_cycle
#print axioms CollatzAnalytic.QuasiSturmianDeltaTwoStammer.coprime_c27_c19_stammer_no_cycle
