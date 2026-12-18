/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import CollatzAnalytic.MultiCutTowerAndBoundedZeroRunGhostEvacuationCore
import CollatzAnalytic.DivergenceUpwardExitFrequentShellCore

/-!
# Odd-Quotient Run-Pair Recurrence, Universal `k`-Run Dichotomy, Exponential Upward-Exit Split, & Carry-Free `2`-Block Convolution (`#583`)

Formalises the four unconditional (`0`-premise) structural theorems discovered in the post-`#582`
climb towards Wall 1 (`WALL1_NEW_AVENUES_CLIMB_PLAN_20261218.md`):

1. **Exact Odd-Quotient Run-Pair Recurrence, Sign-Asymmetric Drift, & `3`-Adic Valuation Lock (`∀ c` odd):**
   At any odd run `[H_prev, S_prev)` (`u_prev ≥ 1`), zero-run `[S_prev, H_cur)` (`r ≥ 1`), and odd
   run `[H_cur, S_cur)` (`u_cur ≥ 1`), the odd cut quotients `q_prev, q_cur` satisfy
   `2 ^ (r + u_cur) * q_cur - 3 ^ u_prev * q_prev = c * (2 ^ r - 1)`, with positive vs. negative
   drift for `c = +1` vs. `c = -1`, plus exact `3`-adic valuation inheritance from `(2^r - 1)`.
2. **Universal `∀ k` Peak-Altitude vs. Zero-Run Count Dichotomy (`∀ B ≥ 6, ∀ k`):**
   Lifting `#582` from fixed `k = 4` to arbitrary `k`, every Wall-1 target-shell witness obeying
   peak log-altitude `3 ^ onesTotal t w ≤ 2 ^ (t + H)` satisfies `r + u ≤ H + B + 2` at every
   interior run-pair, forcing `21 * B ≤ (k + 1) * (H + B + 2)` universally for every cut chain.
3. **Exponential-Horizon Upgrade of `#579` Divergence Split:**
   For **every** horizon `1 ≤ L` obeying Wu's sub-polynomial cap `C₉ * L^10 < 3 * 2^B` (extending
   up to `L = ⌊c₀ * 2 ^ (B / 10)⌋ ≫ 21 * B`), `upwardExitFinset B L ⊆ ballotWitnessFinset (2^B) (2^(B+1)) L`,
   simultaneously tightening `#564`'s dual `3`-adic short-interval compression to `2^(L - B) * T^L(x₀) < 3 * 3^m`.
4. **Carry-Free `2`-Block `3`-Adic Additive Convolution & Bohr-Grid Distinctness (`Avenue 1`):**
   Concatenating `u` (`B₁` steps, `a₁` ones) and `v` (`B₂` steps, `a₂` ones) splits `wordC` and
   decomposes `2^-(B₁+B₂) * wordC (B₁ + B₂) (concatNatWord B₁ u v)` carry-free in `ZMod (3^(a₁ + a₂))`
   without `2`-adic carries, while `r ↦ 2^(-k) * r` is injective on `[0, 2^k)` in `ZMod (3^a₁)` once
   `2^k < 3^a₁`.
-/

namespace CollatzAnalytic.OddQuotientRunPairAndExponentialHorizonUpwardExitCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.UnifiedBallotConeCollatzReductionCore
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.LinearHorizonSubShellExtinctionCore
open CollatzAnalytic.RationalGhostTopologicalDensityCore
open CollatzAnalytic.ShiftedEvenDefectValuationAndSubcriticalShellGapCore
open CollatzAnalytic.SupercriticalSubhorizonGhostEvacuationAndOffsetDominanceCore
open CollatzAnalytic.MultiCutTowerAndBoundedZeroRunGhostEvacuationCore
open CollatzAnalytic.DivergenceUpwardExitFrequentShellCore

/-! ## 1. Odd-Quotient Run-Pair Recurrence, Sign-Asymmetric Drift, & `3`-Adic Valuation Lock -/

private lemma iterOffsetShortcut_add_steps (c : ℤ) (a b : ℕ) (x : ℤ) :
    iterOffsetShortcut c (a + b) x = iterOffsetShortcut c b (iterOffsetShortcut c a x) := by
  induction b with
  | zero => rfl
  | succ b ih =>
      rw [← Nat.add_assoc, iterOffsetShortcut, iterOffsetShortcut, ih]

private lemma onesTotal_offsetWord_shift_zeros (c : ℤ) (S₀ r : ℕ) (x₀ : ℤ)
    (hfalse : ∀ j : ℕ, S₀ ≤ j → j < S₀ + r → offsetWord c x₀ j = false) :
    onesTotal r (offsetWord c (iterOffsetShortcut c S₀ x₀)) = 0 ∧
      zeroWordC r (offsetWord c (iterOffsetShortcut c S₀ x₀)) = 2 ^ r - 1 := by
  have hz_all : ∀ j < r, offsetWord c (iterOffsetShortcut c S₀ x₀) j = false := by
    intro j hj
    have h := hfalse (S₀ + j) (by omega) (by omega)
    simpa [offsetWord, iterOffsetShortcut_add_steps] using h
  have ho : onesTotal r (offsetWord c (iterOffsetShortcut c S₀ x₀)) = 0 := by
    unfold onesTotal
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj
    have hjr : j < r := Finset.mem_range.mp hj
    simp [hz_all j hjr]
  have hz := zeroWordC_zeros_run 0 r (offsetWord c (iterOffsetShortcut c S₀ x₀))
    (fun j _ hj => hz_all j (by omega))
  simpa [zeroWordC] using And.intro ho hz.2

private lemma onesTotal_offsetWord_shift_ones (c : ℤ) (H u : ℕ) (x₀ : ℤ)
    (htrue : ∀ j : ℕ, H ≤ j → j < H + u → offsetWord c x₀ j = true) :
    onesTotal u (offsetWord c (iterOffsetShortcut c H x₀)) = u ∧
      zeroWordC u (offsetWord c (iterOffsetShortcut c H x₀)) = 0 := by
  have ht_all : ∀ j < u, offsetWord c (iterOffsetShortcut c H x₀) j = true := by
    intro j hj
    have h := htrue (H + j) (by omega) (by omega)
    simpa [offsetWord, iterOffsetShortcut_add_steps] using h
  have hz := trailing_ones_onesTotal_and_zeroWordC 0 u (offsetWord c (iterOffsetShortcut c H x₀))
    (fun j _ hj => ht_all j (by omega))
  simpa [onesTotal, zeroWordC] using hz

private lemma three_dvd_two_pow_even_sub_one {r : ℕ} (hr : Even r) :
    (3 : ℤ) ∣ (2 : ℤ) ^ r - 1 := by
  rcases hr with ⟨k, rfl⟩
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [show (2 : ZMod 3) ^ (k + k) = ((2 : ZMod 3) ^ 2) ^ k by rw [← two_mul, pow_mul]]
  have h4 : (2 : ZMod 3) ^ 2 = 1 := by decide
  rw [h4, one_pow, sub_self]

private lemma three_not_dvd_two_pow_odd_sub_one {r : ℕ} (hr : Odd r) :
    ¬ ((3 : ℤ) ∣ (2 : ℤ) ^ r - 1) := by
  rcases hr with ⟨k, rfl⟩
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [pow_add, pow_mul, pow_one]
  have h4 : (2 : ZMod 3) ^ 2 = 1 := by decide
  rw [h4, one_pow, one_mul]
  decide

/-- If `offsetWord c x₀` is `true` on `[H, H + u)`, then `2 ^ u ∣ iterOffsetShortcut c H x₀ + c`
in `ℤ`, so an exact integer cut quotient `q` with `iterOffsetShortcut c H x₀ + c = 2 ^ u * q` always exists. -/
theorem odd_run_cut_quotient_exists {c x₀ : ℤ} (hc : c % 2 = 1) {H u : ℕ}
    (htrue : ∀ j : ℕ, H ≤ j → j < H + u → offsetWord c x₀ j = true) :
    (2 : ℤ) ^ u ∣ iterOffsetShortcut c H x₀ + c := by
  have htel := iterOffsetShortcut_add_offset_block_eq hc u (iterOffsetShortcut c H x₀)
  obtain ⟨ho, hz⟩ := onesTotal_offsetWord_shift_ones c H u x₀ htrue
  rw [ho, hz] at htel
  have hdvd_3 : (2 : ℤ) ^ u ∣
      (3 : ℤ) ^ u * (iterOffsetShortcut c H x₀ + c) := by
    refine ⟨iterOffsetShortcut c (H + u) x₀ + c, ?_⟩
    rw [← iterOffsetShortcut_add_steps, Nat.cast_zero, mul_zero, add_zero] at htel
    exact htel.symm
  have hcop : IsCoprime ((2 : ℤ) ^ u) ((3 : ℤ) ^ u) :=
    (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩).pow
  exact hcop.dvd_of_dvd_mul_left hdvd_3

/-- **Exact Odd-Quotient Run-Pair Recurrence, Sign-Asymmetric Drift, & `3`-Adic Valuation Lock:**
Along an odd run `[H_prev, S_prev)` (`u_prev ≥ 1`), zero-run `[S_prev, H_cur)` (`r ≥ 1`), and odd
run `[H_cur, S_cur)` (`u_cur ≥ 1`), any cut quotients `q_prev, q_cur` satisfy
`2 ^ (r + u_cur) * q_cur - 3 ^ u_prev * q_prev = c * (2 ^ r - 1)`, with opposite-sign drift
and exact `3`-adic valuation inheritance from `2 ^ r - 1`. -/
theorem odd_quotient_run_pair_recurrence_and_locks {c x₀ q_prev q_cur : ℤ} (hc : c % 2 = 1)
    {H_prev S_prev H_cur u_cur : ℕ}
    (hHS_prev : H_prev ≤ S_prev) (hSH : S_prev ≤ H_cur) (hr : 1 ≤ H_cur - S_prev)
    (htrue_prev : ∀ j : ℕ, H_prev ≤ j → j < S_prev → offsetWord c x₀ j = true)
    (hfalse_zero : ∀ j : ℕ, S_prev ≤ j → j < H_cur → offsetWord c x₀ j = false)
    (hq_prev : iterOffsetShortcut c H_prev x₀ + c = (2 : ℤ) ^ (S_prev - H_prev) * q_prev)
    (hq_cur : iterOffsetShortcut c H_cur x₀ + c = (2 : ℤ) ^ u_cur * q_cur) :
    let u_prev := S_prev - H_prev
    let r := H_cur - S_prev
    (2 : ℤ) ^ (r + u_cur) * q_cur - (3 : ℤ) ^ u_prev * q_prev = c * ((2 : ℤ) ^ r - 1) ∧
    (c = 1 → (3 : ℤ) ^ u_prev * q_prev < (2 : ℤ) ^ (r + u_cur) * q_cur) ∧
    (c = -1 → (2 : ℤ) ^ (r + u_cur) * q_cur < (3 : ℤ) ^ u_prev * q_prev) ∧
    (1 ≤ u_prev → ¬ ((3 : ℤ) ∣ c) → Odd r → ¬ ((3 : ℤ) ∣ q_cur)) ∧
    (1 ≤ u_prev → Even r → (3 : ℤ) ∣ q_cur) ∧
    (∀ e : ℕ, e < u_prev → ¬ ((3 : ℤ) ∣ c) →
      (3 : ℤ) ^ e ∣ ((2 : ℤ) ^ r - 1) → ¬ ((3 : ℤ) ^ (e + 1) ∣ ((2 : ℤ) ^ r - 1)) →
      (3 : ℤ) ^ e ∣ q_cur ∧ ¬ ((3 : ℤ) ^ (e + 1) ∣ q_cur)) := by
  intro u_prev r
  have hS_eq : H_prev + u_prev = S_prev := Nat.add_sub_cancel' hHS_prev
  have hH_eq : S_prev + r = H_cur := Nat.add_sub_cancel' hSH
  have htel_prev := iterOffsetShortcut_add_offset_block_eq hc u_prev (iterOffsetShortcut c H_prev x₀)
  obtain ⟨ho1, hz1⟩ := onesTotal_offsetWord_shift_ones c H_prev u_prev x₀
    (fun j hj1 hj2 => htrue_prev j hj1 (by omega))
  rw [ho1, hz1, Nat.cast_zero, mul_zero, add_zero, ← iterOffsetShortcut_add_steps, hS_eq] at htel_prev
  have hpos_2up : (0 : ℤ) < (2 : ℤ) ^ u_prev := by positivity
  have h_mid : iterOffsetShortcut c S_prev x₀ + c = (3 : ℤ) ^ u_prev * q_prev := by
    apply mul_left_cancel₀ hpos_2up.ne'
    calc (2 : ℤ) ^ u_prev * (iterOffsetShortcut c S_prev x₀ + c)
        = (3 : ℤ) ^ u_prev * (iterOffsetShortcut c H_prev x₀ + c) := htel_prev
      _ = (3 : ℤ) ^ u_prev * ((2 : ℤ) ^ u_prev * q_prev) := by rw [hq_prev]
      _ = (2 : ℤ) ^ u_prev * ((3 : ℤ) ^ u_prev * q_prev) := by ring
  have htel_zero := iterOffsetShortcut_add_offset_block_eq hc r (iterOffsetShortcut c S_prev x₀)
  obtain ⟨ho0, hz0⟩ := onesTotal_offsetWord_shift_zeros c S_prev r x₀
    (fun j hj1 hj2 => hfalse_zero j hj1 (by omega))
  rw [ho0, hz0, pow_zero, one_mul, ← iterOffsetShortcut_add_steps, hH_eq] at htel_zero
  have h2r_sub : ((2 ^ r - 1 : ℕ) : ℤ) = (2 : ℤ) ^ r - 1 := by
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    rw [Int.ofNat_sub h1]
    push_cast
    rfl
  rw [h2r_sub] at htel_zero
  have hrec : (2 : ℤ) ^ (r + u_cur) * q_cur - (3 : ℤ) ^ u_prev * q_prev = c * ((2 : ℤ) ^ r - 1) := by
    have h_lhs : (2 : ℤ) ^ r * ((2 : ℤ) ^ u_cur * q_cur) =
        (3 : ℤ) ^ u_prev * q_prev + c * ((2 : ℤ) ^ r - 1) := by
      rw [← hq_cur, htel_zero, h_mid]
    rw [← mul_assoc, ← pow_add] at h_lhs
    linarith
  have h2r_gt1 : (1 : ℤ) < (2 : ℤ) ^ r := by
    have h2 : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ r :=
      pow_le_pow_right₀ (by norm_num) hr
    linarith
  have hcop32_pow : ∀ (k m : ℕ), IsCoprime ((3 : ℤ) ^ k) ((2 : ℤ) ^ m) := fun k m =>
    (show IsCoprime (3 : ℤ) 2 from ⟨1, -1, by norm_num⟩).pow
  refine ⟨hrec, fun hc1 => ?_, fun hcm1 => ?_, fun hu1 hnc hodd => ?_, fun hu1 heven => ?_, ?_⟩
  · subst hc1
    linarith
  · subst hcm1
    linarith
  · have h3_ndvd : ¬ ((3 : ℤ) ∣ (2 : ℤ) ^ r - 1) := three_not_dvd_two_pow_odd_sub_one hodd
    have h3_dvd_lhs : (3 : ℤ) ∣ (3 : ℤ) ^ u_prev * q_prev :=
      dvd_mul_of_dvd_left (dvd_pow_self (3 : ℤ) (by omega)) _
    intro h3q
    have h3_dvd_mul : (3 : ℤ) ∣ c * ((2 : ℤ) ^ r - 1) := by
      have h1 : (3 : ℤ) ∣ (2 : ℤ) ^ (r + u_cur) * q_cur := dvd_mul_of_dvd_right h3q _
      rw [← hrec]
      exact dvd_sub h1 h3_dvd_lhs
    have hcop3c : IsCoprime (3 : ℤ) c := Int.prime_three.coprime_iff_not_dvd.mpr hnc
    exact h3_ndvd (hcop3c.dvd_of_dvd_mul_left h3_dvd_mul)
  · have h3_dvd_2r : (3 : ℤ) ∣ (2 : ℤ) ^ r - 1 := three_dvd_two_pow_even_sub_one heven
    have h3_dvd_sum : (3 : ℤ) ∣ (2 : ℤ) ^ (r + u_cur) * q_cur := by
      have h1 : (3 : ℤ) ∣ (3 : ℤ) ^ u_prev * q_prev :=
        dvd_mul_of_dvd_left (dvd_pow_self (3 : ℤ) (by omega)) _
      have h2 : (3 : ℤ) ∣ c * ((2 : ℤ) ^ r - 1) := dvd_mul_of_dvd_right h3_dvd_2r _
      have hadd := dvd_add h1 h2
      rwa [← hrec, add_sub_cancel] at hadd
    simpa using (hcop32_pow 1 (r + u_cur)).dvd_of_dvd_mul_left h3_dvd_sum
  · intro e he hnc he_dvd he1_ndvd
    have h3_dvd_term1 : (3 : ℤ) ^ e ∣ (3 : ℤ) ^ u_prev * q_prev :=
      dvd_mul_of_dvd_left (pow_dvd_pow (3 : ℤ) (by omega)) _
    have h3_dvd_term1_succ : (3 : ℤ) ^ (e + 1) ∣ (3 : ℤ) ^ u_prev * q_prev :=
      dvd_mul_of_dvd_left (pow_dvd_pow (3 : ℤ) (by omega)) _
    have he_lhs : (3 : ℤ) ^ e ∣ (2 : ℤ) ^ (r + u_cur) * q_cur := by
      have hadd := dvd_add h3_dvd_term1 (dvd_mul_of_dvd_right he_dvd c)
      rwa [← hrec, add_sub_cancel] at hadd
    have hq_e : (3 : ℤ) ^ e ∣ q_cur := (hcop32_pow e (r + u_cur)).dvd_of_dvd_mul_left he_lhs
    refine ⟨hq_e, fun hq_e1 => ?_⟩
    have h_dvd_mul : (3 : ℤ) ^ (e + 1) ∣ c * ((2 : ℤ) ^ r - 1) := by
      have h1 : (3 : ℤ) ^ (e + 1) ∣ (2 : ℤ) ^ (r + u_cur) * q_cur := dvd_mul_of_dvd_right hq_e1 _
      rw [← hrec]
      exact dvd_sub h1 h3_dvd_term1_succ
    have hcop_pow : IsCoprime ((3 : ℤ) ^ (e + 1)) c :=
      (Int.prime_three.coprime_iff_not_dvd.mpr hnc).pow_left
    exact he1_ndvd (hcop_pow.dvd_of_dvd_mul_left h_dvd_mul)

/-! ## 2. Universal `∀ k` Peak-Altitude vs. Zero-Run Count Dichotomy (`∀ B ≥ 6, ∀ k`) -/

private lemma twentyone_mul_lt_two_pow_succ_univ {B : ℕ} (hB : 6 ≤ B) :
    21 * B < 2 ^ (B + 1) := by
  induction B, hB using Nat.le_induction with
  | base => decide
  | succ B hB ih =>
      have h2B : 128 ≤ 2 ^ (B + 1) :=
        le_trans (by decide : 128 ≤ 2 ^ (6 + 1)) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [pow_succ']
      omega

private lemma iterOffsetShortcut_one_eq_univ (k x₀ : ℕ) :
    iterOffsetShortcut (1 : ℤ) k (x₀ : ℤ) = (iterShortcut k x₀ : ℤ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [iterOffsetShortcut, iterShortcut_succ_right, ih, offsetShortcutStep, shortcutStep]
      by_cases h : iterShortcut k x₀ % 2 = 1
      · have hz : (iterShortcut k x₀ : ℤ) % 2 = 1 := by omega
        simp [h, hz]
      · have hev : iterShortcut k x₀ % 2 = 0 := by omega
        have hzn : (iterShortcut k x₀ : ℤ) % 2 ≠ 1 := by omega
        simp [hev, hzn]

/-- **Universal Interior Run-Pair Altitude Ceiling (`∀ B ≥ 6, ∀ S_prev, r, u`):**
On any Wall-1 target-shell witness `x₀ ∈ ballotWitnessFinset (2^B) (2^(B+1)) (21 * B)` obeying
peak log-altitude bound `3 ^ onesTotal t w ≤ 2 ^ (t + H)`, every interior zero/one run-pair
`(r, u)` satisfies `r + u ≤ H + B + 2`, independent of `k`. -/
theorem target_shell_interior_run_pair_le_altitude {B x₀ H S_prev r u : ℕ}
    (hB : 6 ≤ B) (hx_mem : x₀ ∈ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B))
    (hu : 1 ≤ u) (hS_le : S_prev ≤ 21 * B) (hS_cur_le : S_prev + r + u ≤ 21 * B)
    (halt : ∀ t ≤ 21 * B, 3 ^ onesTotal t (fun k => (iterShortcut k x₀ % 2 == 1)) ≤ 2 ^ (t + H))
    (hfalse : ∀ j : ℕ, S_prev ≤ j → j < S_prev + r → (iterShortcut j x₀ % 2 == 1) = false)
    (htrue : ∀ j : ℕ, S_prev + r ≤ j → j < S_prev + r + u → (iterShortcut j x₀ % 2 == 1) = true) :
    r + u ≤ H + B + 2 := by
  have hx_mem' := hx_mem
  rw [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico] at hx_mem'
  rcases hx_mem' with ⟨⟨_hx_lo, hx_hi⟩, hw_wit⟩
  set w : ℕ → Bool := fun k => (iterShortcut k x₀ % 2 == 1)
  have hw_strict : IsStrictBallotWord (21 * B) w :=
    (isBallotCongruenceWitness_iff_isStrictBallotWord (21 * B) x₀).mp hw_wit
  have hoff_eq : offsetWord (1 : ℤ) (x₀ : ℤ) = w := by
    funext k
    simp [offsetWord, w, iterOffsetShortcut_one_eq_univ]
    norm_cast
  have hdvd_z := multi_cut_divisibility_tower_orbit (c := (1 : ℤ)) (by decide) (x₀ := (x₀ : ℤ))
    (Hⱼ := S_prev + r) (Sⱼ := S_prev + r + u) (L := 21 * B) (by omega) hS_cur_le
    (fun j hj1 hj2 => by rw [hoff_eq]; exact htrue j hj1 hj2)
  rw [hoff_eq] at hdvd_z
  dsimp only at hdvd_z
  rw [one_mul] at hdvd_z
  have hdvd_nat : 2 ^ (S_prev + r + u) ∣
      3 ^ onesTotal (S_prev + r) w * (x₀ + 1) + zeroWordC (S_prev + r) w := by
    exact_mod_cast hdvd_z
  obtain ⟨hones_r, _⟩ := zeroWordC_zeros_run S_prev r w hfalse
  rw [hones_r] at hdvd_nat
  have hceil := multi_cut_interior_step_ceiling hu hx_hi hfalse hdvd_nat
  set m_prev := onesTotal S_prev w
  have hm_le_S : m_prev ≤ S_prev := onesTotal_le_len S_prev w
  have hm_lt_pow : m_prev < 2 ^ (B + 1) :=
    lt_of_le_of_lt (le_trans hm_le_S hS_le) (twentyone_mul_lt_two_pow_succ_univ hB)
  have hz_lt : zeroWordC S_prev w < 3 ^ m_prev * 2 ^ (B + 1) := by
    rcases Nat.eq_zero_or_pos S_prev with hS0 | hS_pos
    · subst hS0
      simp [zeroWordC, m_prev, onesTotal]
    · have hw_sub : IsStrictBallotWord S_prev w := fun t ht1 htt => hw_strict t ht1 (le_trans htt hS_le)
      have h3z := strictBallotWord_three_mul_zeroWordC_lt hS_pos hw_sub
      change 3 * zeroWordC S_prev w < m_prev * 3 ^ m_prev at h3z
      have h3pos : 1 ≤ 3 ^ m_prev := Nat.one_le_pow m_prev 3 (by decide)
      nlinarith
  change 2 ^ (S_prev + r + u - 1) < 3 ^ m_prev * 2 ^ (B + 1) + zeroWordC S_prev w at hceil
  have hceil2 : 2 ^ (S_prev + r + u - 1) < 3 ^ m_prev * 2 ^ (B + 2) := by
    have h2b2 : 2 ^ (B + 2) = 2 ^ (B + 1) + 2 ^ (B + 1) := by
      rw [show B + 2 = (B + 1) + 1 by ring, pow_succ']; omega
    rw [h2b2, mul_add]
    omega
  have halt_prev : 3 ^ m_prev ≤ 2 ^ (S_prev + H) := halt S_prev hS_le
  have hpow_lt : 2 ^ (S_prev + r + u - 1) < 2 ^ (S_prev + H + B + 2) := by
    calc 2 ^ (S_prev + r + u - 1)
        < 3 ^ m_prev * 2 ^ (B + 2) := hceil2
      _ ≤ 2 ^ (S_prev + H) * 2 ^ (B + 2) := Nat.mul_le_mul_right _ halt_prev
      _ = 2 ^ (S_prev + H + B + 2) := by
          rw [← pow_add, show S_prev + H + (B + 2) = S_prev + H + B + 2 by ring]
  have hexp : S_prev + r + u - 1 < S_prev + H + B + 2 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
  omega

/-- **Universal `∀ k` Cut-Chain Horizon Bound (`21 * B ≤ (k + 1) * (H + B + 2)`):**
For **every** `k : ℕ` and cut sequence `S : ℕ → ℕ` with `S 0 ≤ B + 1`, `L ≤ S k`, and step gaps
`S (j + 1) ≤ S j + (H + B + 2)` for `j < k`, strictly `L ≤ (k + 1) * (H + B + 2)` universally. -/
theorem universal_k_cut_chain_horizon_le (k L B H : ℕ) (S : ℕ → ℕ)
    (hS0 : S 0 ≤ B + 1) (hSk : L ≤ S k)
    (hstep : ∀ j < k, S (j + 1) ≤ S j + (H + B + 2)) :
    L ≤ (k + 1) * (H + B + 2) := by
  have hSk_le : ∀ n : ℕ, (∀ j < n, S (j + 1) ≤ S j + (H + B + 2)) →
      S n ≤ (n + 1) * (H + B + 2) := by
    intro n hn
    induction n with
    | zero =>
        simp only [zero_add, one_mul]
        omega
    | succ n ih =>
        have ih' := ih (fun j hj => hn j (Nat.lt_succ_of_lt hj))
        have hn_step := hn n (Nat.lt_succ_self n)
        have hmul : (n + 1) * (H + B + 2) + (H + B + 2) = (n + 1 + 1) * (H + B + 2) := by ring
        omega
  exact le_trans hSk (hSk_le k hstep)

/-! ## 3. Exponential-Horizon Upgrade of `#579` Divergence Split -/

private lemma wu_kappa9_upwardExit_subset_of_bound {C₉ : ℝ} (hC9_pos : 0 < C₉)
    (hlf_all : ∀ L A : ℕ, 1 ≤ L → A ≤ L →
      (1 : ℝ) ≤ |(L : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3| * (C₉ * (L : ℝ) ^ (9 : ℝ)))
    {B L : ℕ} (hB1 : 1 ≤ B) (hL1 : 1 ≤ L) (hLt : C₉ * (L : ℝ) ^ (10 : ℕ) < 3 * (2 ^ B : ℝ)) :
    upwardExitFinset B L ⊆ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) L := by
  intro x hx
  have hup : IsUpwardExit B L x := (mem_upwardExitFinset_iff B L x).mp hx
  have htop := isUpwardExit_odd_and_top_third hL1 hup
  have hx_gt_2B : 2 ^ B < x := htop.2.2.2 hB1
  have hx3 : 3 ≤ x := by
    have h2B_ge2 : 2 ≤ 2 ^ B := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB1
    omega
  simp only [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨le_of_lt hx_gt_2B, hup.1⟩, ?_⟩
  rw [isBallotCongruenceWitness_iff_isStrictBallotWord]
  intro t ht1 htL
  have hmin_t : ∀ s : ℕ, s ≤ t → x ≤ iterShortcut s x := by
    intro s hs
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · simp [iterShortcut]
    · exact le_trans (le_of_lt hup.1) (hup.2 s hs_pos (le_trans hs htL))
  set m := onesTotal t (fun k => (iterShortcut k x % 2 == 1))
  have hm_le : m ≤ t := onesTotal_parity_le x t
  have hlf := hlf_all t m ht1 hm_le
  have hgap := finite_prefix_min_log_cap hx3 hmin_t
  have ht_pow_le : ((t : ℝ) ^ (10 : ℕ)) ≤ ((L : ℝ) ^ (10 : ℕ)) :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast htL) 10
  have hx_real_ge : (2 ^ B : ℝ) ≤ (x : ℝ) := by exact_mod_cast (le_of_lt hx_gt_2B)
  have ht_wu : C₉ * (t : ℝ) ^ (10 : ℕ) < 3 * (x : ℝ) := by
    calc C₉ * (t : ℝ) ^ (10 : ℕ)
        ≤ C₉ * ((L : ℝ) ^ (10 : ℕ)) := mul_le_mul_of_nonneg_left ht_pow_le (le_of_lt hC9_pos)
      _ < 3 * (2 ^ B : ℝ) := hLt
      _ ≤ 3 * (x : ℝ) := by linarith
  by_contra hnot
  rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt
  · have hev : (2 ^ t) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
    have hodd : (3 ^ m) % 2 = 1 := three_pow_mod_two m
    omega
  · have h3_lt_2 : (3 : ℝ) ^ m < (2 : ℝ) ^ t := by exact_mod_cast hlt
    have hlin_pos : 0 < (t : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
      have hl := Real.log_lt_log (by positivity) h3_lt_2
      rw [Real.log_pow, Real.log_pow] at hl
      linarith
    rw [abs_of_pos hlin_pos] at hlf
    have hmul : 1 ≤ ((t : ℝ) / (3 * (x : ℝ))) * (C₉ * (t : ℝ) ^ (9 : ℝ)) :=
      hlf.trans (mul_le_mul_of_nonneg_right hgap (by positivity))
    have hLp : (t : ℝ) * (t : ℝ) ^ (9 : ℝ) = (t : ℝ) ^ (10 : ℕ) := by
      rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    have hrew : ((t : ℝ) / (3 * (x : ℝ))) * (C₉ * (t : ℝ) ^ (9 : ℝ)) =
        (C₉ * (t : ℝ) ^ (10 : ℕ)) / (3 * (x : ℝ)) := by
      calc ((t : ℝ) / (3 * (x : ℝ))) * (C₉ * (t : ℝ) ^ (9 : ℝ))
          = C₉ * ((t : ℝ) * (t : ℝ) ^ (9 : ℝ)) / (3 * (x : ℝ)) := by ring
        _ = (C₉ * (t : ℝ) ^ (10 : ℕ)) / (3 * (x : ℝ)) := by rw [hLp]
    have hx_pos : (0 : ℝ) < 3 * (x : ℝ) := by positivity
    rw [hrew, one_le_div hx_pos] at hmul
    linarith

private lemma two_mul_add_two_lt_two_pow {m : ℕ} (hm : 4 ≤ m) : 2 * m + 2 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
      have h2m : 4 ≤ 2 ^ m :=
        le_trans (by decide : 4 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hm)
      rw [pow_succ']
      omega

private lemma nat_linear_lt_two_pow_div (K : ℕ) :
    ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B →
      K * (21 * B + 2) < 2 ^ (B / 10) := by
  set Q := max 4 (K * 210 + 1)
  refine ⟨10 * (2 * Q + 8), fun B hB => ?_⟩
  set q := B / 10
  set m := q / 2
  have hm4 : 4 ≤ m := by omega
  have hQm : Q ≤ m := by omega
  have hq_lt : q + 1 < 2 ^ m := by
    have hm_lt := two_mul_add_two_lt_two_pow hm4
    omega
  have hQ_lt : K * 210 + 1 < 2 ^ m := by
    have hQ2 : Q < 2 ^ Q := Nat.lt_two_pow_self
    have hpow : 2 ^ Q ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hQm
    omega
  have hmul : (K * 210 + 1) * (q + 1) < 2 ^ m * 2 ^ m :=
    Nat.mul_lt_mul_of_le_of_lt' (le_of_lt hQ_lt) hq_lt (by positivity)
  have h2m_le : 2 ^ m * 2 ^ m ≤ 2 ^ q := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hB_le : B ≤ 10 * q + 9 := by omega
  have hK_le : K * (21 * B + 2) ≤ (K * 210 + 1) * (q + 1) := by nlinarith
  omega

/-- **Exponential-Horizon Upgrade of `#579` Divergence Split & Dual `3`-Adic Compression:**
1. For **every** horizon `1 ≤ L` obeying `C₉ * L^10 < 3 * 2^B`, `upwardExitFinset B L ⊆ ballotWitnessFinset (2^B) (2^(B+1)) L`.
2. Explicitly for `L := ⌊c₀ * 2 ^ (B / 10)⌋` (`0 < c₀`, `B ≥ B_exp`), `21 * B < L < 3 * 2^B`, the upward-exit
   strict-ballot inclusion holds up to exponential horizon `2 ^ (B / 10)`, and every `x₀ ∈ upwardExitFinset B L`
   obeys compressed dual `3`-adic short-interval containment `2 ^ (L - B) * T^L(x₀) < 3 * 3^m`. -/
theorem exponential_horizon_upwardExit_ballot_upgrade :
    (∃ C₉ : ℝ, 0 < C₉ ∧ ∀ {B L : ℕ}, 1 ≤ B → 1 ≤ L →
      C₉ * (L : ℝ) ^ (10 : ℕ) < 3 * (2 ^ B : ℝ) →
      upwardExitFinset B L ⊆ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) L) ∧
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∃ B_exp : ℕ, ∀ B : ℕ, B_exp ≤ B →
      let L : ℕ := Nat.floor (c₀ * (2 : ℝ) ^ ((B : ℝ) / 10))
      21 * B < L ∧ L < 3 * 2 ^ B ∧
      upwardExitFinset B L ⊆ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) L ∧
      ∀ x₀ ∈ upwardExitFinset B L,
        2 ^ (L - B) * iterShortcut L x₀ <
          3 * 3 ^ onesTotal L (fun k => (iterShortcut k x₀ % 2 == 1))) := by
  obtain ⟨C₉, hmeas9⟩ := linear_form_two_log_kappa9_unconditional
  have hC9_pos : 0 < C₉ := hmeas9.2.1
  have h1 : ∀ {B L : ℕ}, 1 ≤ B → 1 ≤ L →
      C₉ * (L : ℝ) ^ (10 : ℕ) < 3 * (2 ^ B : ℝ) →
      upwardExitFinset B L ⊆ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) L :=
    fun hB1 hL1 hLt => wu_kappa9_upwardExit_subset_of_bound hC9_pos hmeas9.2.2 hB1 hL1 hLt
  refine ⟨⟨C₉, hC9_pos, @h1⟩, ?_⟩
  set c₀ : ℝ := 1 / max 1 C₉
  have hc0_def : c₀ = 1 / max 1 C₉ := rfl
  have hc0_pos : 0 < c₀ := by positivity
  have hc0_le1 : c₀ ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact le_max_left 1 C₉
  have hC9_c0_le1 : C₉ * c₀ ≤ 1 := by
    have hmax : C₉ ≤ max 1 C₉ := le_max_right 1 C₉
    calc C₉ * c₀ = C₉ / max 1 C₉ := by rw [hc0_def, mul_one_div]
      _ ≤ 1 := (div_le_one (by positivity)).mpr hmax
  set K : ℕ := Nat.ceil (max 1 C₉)
  have hK_ge : (1 / c₀) ≤ (K : ℝ) := by
    rw [hc0_def, one_div_one_div]
    exact Nat.le_ceil (max 1 C₉)
  have hK_pos : 1 ≤ K := by
    have h1r : (1 : ℝ) ≤ max 1 C₉ := le_max_left 1 C₉
    exact_mod_cast le_trans h1r (Nat.le_ceil _)
  obtain ⟨B₀, hB₀⟩ := nat_linear_lt_two_pow_div K
  refine ⟨c₀, hc0_pos, max 6 B₀, fun B hB => ?_⟩
  have hB6 : 6 ≤ B := le_trans (le_max_left _ _) hB
  have hBB₀ : B₀ ≤ B := le_trans (le_max_right _ _) hB
  set L : ℕ := Nat.floor (c₀ * (2 : ℝ) ^ ((B : ℝ) / 10))
  have h2pow_q_le : ((2 ^ (B / 10) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((B : ℝ) / 10) := by
    have hq_real : ((B / 10 : ℕ) : ℝ) ≤ (B : ℝ) / 10 := by
      have hdiv_le : 10 * (B / 10) ≤ B := by omega
      have hdiv_r : (10 : ℝ) * ((B / 10 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hdiv_le
      linarith
    calc ((2 ^ (B / 10) : ℕ) : ℝ)
        = (2 : ℝ) ^ (B / 10 : ℕ) := by push_cast; rfl
      _ = (2 : ℝ) ^ ((B / 10 : ℕ) : ℝ) := (Real.rpow_natCast 2 (B / 10)).symm
      _ ≤ (2 : ℝ) ^ ((B : ℝ) / 10) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hq_real
  have h_21B_lt_real : ((21 * B + 1 : ℕ) : ℝ) < c₀ * (2 : ℝ) ^ ((B : ℝ) / 10) := by
    have hnat : K * (21 * B + 2) < 2 ^ (B / 10) := hB₀ B hBB₀
    have hnat_r : (K : ℝ) * ((21 * B + 2 : ℕ) : ℝ) < ((2 ^ (B / 10) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hdiv_r : ((21 * B + 2 : ℕ) : ℝ) < c₀ * ((2 ^ (B / 10) : ℕ) : ℝ) := by
      have hK_pos_r : (0 : ℝ) < (K : ℝ) := by positivity
      have hc0_inv : (1 : ℝ) / (K : ℝ) ≤ c₀ := by
        rw [one_div_le hK_pos_r hc0_pos]
        simpa [c₀] using hK_ge
      calc ((21 * B + 2 : ℕ) : ℝ)
          = (1 / (K : ℝ)) * ((K : ℝ) * ((21 * B + 2 : ℕ) : ℝ)) := by field_simp [hK_pos_r.ne']
        _ < (1 / (K : ℝ)) * ((2 ^ (B / 10) : ℕ) : ℝ) := mul_lt_mul_of_pos_left hnat_r (by positivity)
        _ ≤ c₀ * ((2 ^ (B / 10) : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hc0_inv (by positivity)
    calc ((21 * B + 1 : ℕ) : ℝ)
        < ((21 * B + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 21 * B + 1 < 21 * B + 2)
      _ < c₀ * ((2 ^ (B / 10) : ℕ) : ℝ) := hdiv_r
      _ ≤ c₀ * (2 : ℝ) ^ ((B : ℝ) / 10) :=
          mul_le_mul_of_nonneg_left h2pow_q_le (le_of_lt hc0_pos)
  have h21B_lt_L : 21 * B < L := by
    have hle_fl : 21 * B + 1 ≤ L := Nat.le_floor h_21B_lt_real.le
    omega
  have hL_le_real : (L : ℝ) ≤ c₀ * (2 : ℝ) ^ ((B : ℝ) / 10) := Nat.floor_le (by positivity)
  have h2_B10_le_2B : (2 : ℝ) ^ ((B : ℝ) / 10) ≤ (2 : ℝ) ^ (B : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [show (0 : ℝ) ≤ (B : ℝ) by positivity])
  have hL_lt_3pow : L < 3 * 2 ^ B := by
    have hL_le_2B : (L : ℝ) ≤ (2 ^ B : ℝ) := by
      calc (L : ℝ) ≤ c₀ * (2 : ℝ) ^ ((B : ℝ) / 10) := hL_le_real
        _ ≤ 1 * (2 : ℝ) ^ ((B : ℝ) / 10) := mul_le_mul_of_nonneg_right hc0_le1 (by positivity)
        _ ≤ (2 : ℝ) ^ (B : ℝ) := by simpa using h2_B10_le_2B
        _ = (2 ^ B : ℝ) := by rw [Real.rpow_natCast]
    have hL_nat : L ≤ 2 ^ B := by exact_mod_cast hL_le_2B
    have h2pos : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by decide)
    omega
  have hWu_lt : C₉ * (L : ℝ) ^ (10 : ℕ) < 3 * (2 ^ B : ℝ) := by
    have hL_pow10 : (L : ℝ) ^ (10 : ℕ) ≤ c₀ ^ (10 : ℕ) * (2 ^ B : ℝ) := by
      have h1_le : (L : ℝ) ^ (10 : ℕ) ≤ (c₀ * (2 : ℝ) ^ ((B : ℝ) / 10)) ^ (10 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hL_le_real 10
      have h2_eq : ((2 : ℝ) ^ ((B : ℝ) / 10)) ^ (10 : ℕ) = (2 ^ B : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        simp [Real.rpow_natCast]
      calc (L : ℝ) ^ (10 : ℕ)
          ≤ (c₀ * (2 : ℝ) ^ ((B : ℝ) / 10)) ^ (10 : ℕ) := h1_le
        _ = c₀ ^ (10 : ℕ) * ((2 : ℝ) ^ ((B : ℝ) / 10)) ^ (10 : ℕ) := by rw [mul_pow]
        _ = c₀ ^ (10 : ℕ) * (2 ^ B : ℝ) := by rw [h2_eq]
    have hc0_9 : c₀ ^ (9 : ℕ) ≤ 1 := pow_le_one₀ (le_of_lt hc0_pos) hc0_le1
    have hC9_c10 : C₉ * c₀ ^ (10 : ℕ) ≤ 1 := by
      calc C₉ * c₀ ^ (10 : ℕ) = (C₉ * c₀) * c₀ ^ (9 : ℕ) := by ring
        _ ≤ 1 * 1 := mul_le_mul hC9_c0_le1 hc0_9 (by positivity) (by norm_num)
        _ = 1 := by norm_num
    have h2pos_r : (0 : ℝ) < (2 ^ B : ℝ) := by positivity
    calc C₉ * (L : ℝ) ^ (10 : ℕ)
        ≤ C₉ * (c₀ ^ (10 : ℕ) * (2 ^ B : ℝ)) := mul_le_mul_of_nonneg_left hL_pow10 (le_of_lt hC9_pos)
      _ = (C₉ * c₀ ^ (10 : ℕ)) * (2 ^ B : ℝ) := by ring
      _ ≤ 1 * (2 ^ B : ℝ) := mul_le_mul_of_nonneg_right hC9_c10 (le_of_lt h2pos_r)
      _ < 3 * (2 ^ B : ℝ) := by linarith
  have hsub : upwardExitFinset B L ⊆ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) L :=
    h1 (by omega) (by omega) hWu_lt
  refine ⟨h21B_lt_L, hL_lt_3pow, hsub, fun x₀ hx₀ => ?_⟩
  have hmem := hsub hx₀
  rw [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico] at hmem
  rcases hmem with ⟨⟨_hx_lo, hx_hi⟩, hw_wit⟩
  set w : ℕ → Bool := fun k => (iterShortcut k x₀ % 2 == 1)
  have hw_strict : IsStrictBallotWord L w :=
    (isBallotCongruenceWitness_iff_isStrictBallotWord L x₀).mp hw_wit
  have h3C_le : 3 * wordC L w ≤ L * 3 ^ onesTotal L w := by
    have h1s := strictBallotWord_three_mul_wordC_le hw_strict
    have h2s : onesTotal L w ≤ L := onesTotal_le_len L w
    exact h1s.trans (Nat.mul_le_mul_right _ h2s)
  have hblock := collatz_block_eq_wordC L w (fun k => iterShortcut k x₀) fun k _hk => by
    simpa [w, iterShortcut_succ_right] using isCollatzStep_shortcutStep (iterShortcut k x₀)
  dsimp [iterShortcut] at hblock
  have hBL : B ≤ L := by omega
  have hpow_split : 2 ^ B * 2 ^ (L - B) = 2 ^ L := by
    rw [← pow_add, Nat.add_sub_cancel' hBL]
  have h2B_lt :
      3 * 2 ^ B * (2 ^ (L - B) * iterShortcut L x₀) < 3 * 2 ^ B * (3 * 3 ^ onesTotal L w) := by
    have hx_2B : x₀ < 2 * 2 ^ B := by simpa [pow_succ'] using hx_hi
    have hL_mul : L * 3 ^ onesTotal L w < 3 * 2 ^ B * 3 ^ onesTotal L w :=
      Nat.mul_lt_mul_of_pos_right hL_lt_3pow (by positivity)
    calc 3 * 2 ^ B * (2 ^ (L - B) * iterShortcut L x₀)
        = 3 * (2 ^ L * iterShortcut L x₀) := by rw [← hpow_split]; ring
      _ = 3 * (3 ^ onesTotal L w * x₀ + wordC L w) := by rw [hblock]
      _ = 3 * 3 ^ onesTotal L w * x₀ + 3 * wordC L w := by ring
      _ < 3 * 3 ^ onesTotal L w * (2 * 2 ^ B) + 3 * 2 ^ B * 3 ^ onesTotal L w := by nlinarith
      _ = 3 * 2 ^ B * (3 * 3 ^ onesTotal L w) := by ring
  exact Nat.lt_of_mul_lt_mul_left h2B_lt

/-! ## 4. Carry-Free `2`-Block `3`-Adic Additive Convolution & Bohr-Grid Distinctness -/

/-- Concatenation `u ⧺ v` on `ℕ → Bool` at boundary `B₁`. -/
def concatNatWord (B₁ : ℕ) (u v : ℕ → Bool) : ℕ → Bool :=
  fun t => if t < B₁ then u t else v (t - B₁)

private lemma concatNatWord_prefix (B₁ : ℕ) (u v : ℕ → Bool) {k : ℕ} (hk : k < B₁) :
    concatNatWord B₁ u v k = u k := by
  simp [concatNatWord, hk]

private lemma concatNatWord_shift (B₁ : ℕ) (u v : ℕ → Bool) (k : ℕ) :
    concatNatWord B₁ u v (k + B₁) = v k := by
  have hn : ¬ (k + B₁ < B₁) := by omega
  simp [concatNatWord, hn]

private instance instNeZeroThreePow (M : ℕ) : NeZero (3 ^ M) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 3) M)⟩

/-- Unit inverse of `2` in `ZMod (3 ^ M)`. -/
noncomputable def inv2ThreePow (M : ℕ) : ZMod (3 ^ M) :=
  (((ZMod.unitOfCoprime 2 (Nat.Coprime.pow_right M (by decide : Nat.Coprime 2 3)))⁻¹ :
    (ZMod (3 ^ M))ˣ) : ZMod (3 ^ M))

private lemma two_mul_inv2ThreePow (M : ℕ) : (2 : ZMod (3 ^ M)) * inv2ThreePow M = 1 := by
  have hcop : Nat.Coprime 2 (3 ^ M) := Nat.Coprime.pow_right M (by decide : Nat.Coprime 2 3)
  let u := ZMod.unitOfCoprime 2 hcop
  change (u : ZMod (3 ^ M)) * ((u⁻¹ : (ZMod (3 ^ M))ˣ) : ZMod (3 ^ M)) = 1
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

private lemma two_pow_mul_inv2ThreePow_pow (M k : ℕ) :
    (2 : ZMod (3 ^ M)) ^ k * (inv2ThreePow M) ^ k = 1 := by
  rw [← mul_pow, two_mul_inv2ThreePow, one_pow]

/-- **Carry-Free `2`-Block `3`-Adic Additive Convolution & Bohr-Grid Distinctness:**
1. Exact `onesTotal` and `wordC` splitting across `concatNatWord B₁ u v`.
2. Exact carry-free modular decomposition in `ZMod (3 ^ (a₁ + a₂))` upon multiplying by `2^-(B₁ + B₂)`.
3. Bohr-grid distinctness in `ZMod (3 ^ a₁)`: `r ↦ 2^(-k) * r` is injective on `Finset.range (2^k)`
   whenever `2 ^ k < 3 ^ a₁`. -/
theorem two_block_carry_free_convolution_and_bohr_grid_inj :
    (∀ (B₁ B₂ : ℕ) (u v : ℕ → Bool),
      onesTotal (B₁ + B₂) (concatNatWord B₁ u v) = onesTotal B₁ u + onesTotal B₂ v ∧
      wordC (B₁ + B₂) (concatNatWord B₁ u v) =
        3 ^ onesTotal B₂ v * wordC B₁ u + 2 ^ B₁ * wordC B₂ v ∧
      (let a₁ := onesTotal B₁ u
       let a₂ := onesTotal B₂ v
       (inv2ThreePow (a₁ + a₂)) ^ (B₁ + B₂) *
           (wordC (B₁ + B₂) (concatNatWord B₁ u v) : ZMod (3 ^ (a₁ + a₂))) =
         (3 : ZMod (3 ^ (a₁ + a₂))) ^ a₂ *
             ((inv2ThreePow (a₁ + a₂)) ^ (B₁ + B₂) * (wordC B₁ u : ZMod (3 ^ (a₁ + a₂)))) +
           (inv2ThreePow (a₁ + a₂)) ^ B₂ * (wordC B₂ v : ZMod (3 ^ (a₁ + a₂))))) ∧
    (∀ (a₁ k : ℕ), 2 ^ k < 3 ^ a₁ →
      Set.InjOn (fun r : ℕ => (inv2ThreePow a₁) ^ k * (r : ZMod (3 ^ a₁)))
        (Finset.range (2 ^ k) : Set ℕ)) := by
  refine ⟨fun B₁ B₂ u v => ?_, fun a₁ k hlt r₁ hr₁ r₂ hr₂ heq => ?_⟩
  · have ho : onesTotal (B₁ + B₂) (concatNatWord B₁ u v) = onesTotal B₁ u + onesTotal B₂ v := by
      rw [onesTotal_append B₁ B₂ (concatNatWord B₁ u v),
        onesTotal_congr fun k hk => concatNatWord_prefix B₁ u v hk,
        onesTotal_congr fun k _ => concatNatWord_shift B₁ u v k]
    have hC : wordC (B₁ + B₂) (concatNatWord B₁ u v) =
        3 ^ onesTotal B₂ v * wordC B₁ u + 2 ^ B₁ * wordC B₂ v := by
      rw [wordC_append B₁ B₂ (concatNatWord B₁ u v),
        onesTotal_congr fun k _ => concatNatWord_shift B₁ u v k,
        wordC_congr fun k hk => concatNatWord_prefix B₁ u v hk,
        wordC_congr fun k _ => concatNatWord_shift B₁ u v k]
    refine ⟨ho, hC, ?_⟩
    dsimp only
    set a₁ := onesTotal B₁ u
    set a₂ := onesTotal B₂ v
    set inv := inv2ThreePow (a₁ + a₂)
    rw [hC]
    push_cast
    have hcancel : (inv ^ (B₁ + B₂)) * (2 : ZMod (3 ^ (a₁ + a₂))) ^ B₁ = inv ^ B₂ := by
      have hpow_inv : inv ^ (B₁ + B₂) = inv ^ B₂ * inv ^ B₁ := by
        rw [Nat.add_comm B₁ B₂]
        exact pow_add inv B₂ B₁
      calc inv ^ (B₁ + B₂) * (2 : ZMod (3 ^ (a₁ + a₂))) ^ B₁
          = inv ^ B₂ * ((2 : ZMod (3 ^ (a₁ + a₂))) ^ B₁ * inv ^ B₁) := by
              rw [hpow_inv]; ring
        _ = inv ^ B₂ * 1 := by rw [two_pow_mul_inv2ThreePow_pow]
        _ = inv ^ B₂ := mul_one _
    calc inv ^ (B₁ + B₂) *
          ((3 : ZMod (3 ^ (a₁ + a₂))) ^ a₂ * (wordC B₁ u : ZMod (3 ^ (a₁ + a₂))) +
            (2 : ZMod (3 ^ (a₁ + a₂))) ^ B₁ * (wordC B₂ v : ZMod (3 ^ (a₁ + a₂))))
        = (3 : ZMod (3 ^ (a₁ + a₂))) ^ a₂ * (inv ^ (B₁ + B₂) * (wordC B₁ u : ZMod (3 ^ (a₁ + a₂)))) +
            (inv ^ (B₁ + B₂) * (2 : ZMod (3 ^ (a₁ + a₂))) ^ B₁) * (wordC B₂ v : ZMod (3 ^ (a₁ + a₂))) := by
              ring
      _ = (3 : ZMod (3 ^ (a₁ + a₂))) ^ a₂ * (inv ^ (B₁ + B₂) * (wordC B₁ u : ZMod (3 ^ (a₁ + a₂)))) +
            inv ^ B₂ * (wordC B₂ v : ZMod (3 ^ (a₁ + a₂))) := by rw [hcancel]
  · have hr1_lt : r₁ < 3 ^ a₁ := lt_trans (Finset.mem_range.mp (Finset.mem_coe.mp hr₁)) hlt
    have hr2_lt : r₂ < 3 ^ a₁ := lt_trans (Finset.mem_range.mp (Finset.mem_coe.mp hr₂)) hlt
    have hmul := congr_arg (fun z : ZMod (3 ^ a₁) => (2 : ZMod (3 ^ a₁)) ^ k * z) heq
    have hmod_eq : (r₁ : ZMod (3 ^ a₁)) = (r₂ : ZMod (3 ^ a₁)) := by
      calc (r₁ : ZMod (3 ^ a₁))
          = ((2 : ZMod (3 ^ a₁)) ^ k * (inv2ThreePow a₁) ^ k) * (r₁ : ZMod (3 ^ a₁)) := by
              rw [two_pow_mul_inv2ThreePow_pow, one_mul]
        _ = (2 : ZMod (3 ^ a₁)) ^ k * ((inv2ThreePow a₁) ^ k * (r₁ : ZMod (3 ^ a₁))) := by ring
        _ = (2 : ZMod (3 ^ a₁)) ^ k * ((inv2ThreePow a₁) ^ k * (r₂ : ZMod (3 ^ a₁))) := hmul
        _ = ((2 : ZMod (3 ^ a₁)) ^ k * (inv2ThreePow a₁) ^ k) * (r₂ : ZMod (3 ^ a₁)) := by ring
        _ = (r₂ : ZMod (3 ^ a₁)) := by rw [two_pow_mul_inv2ThreePow_pow, one_mul]
    have hval := congr_arg ZMod.val hmod_eq
    rwa [ZMod.val_natCast_of_lt hr1_lt, ZMod.val_natCast_of_lt hr2_lt] at hval

/-! ## 5. Packaged Principal Declaration (`#583`) -/

/-- **Principal Declaration `#583`:** Unconditional (`0`-premise) Odd-Quotient Run-Pair
Recurrence, Universal `∀ k` Peak-Altitude Dichotomy, Exponential-Horizon `#579` Upgrade, &
Carry-Free `2`-Block `3`-Adic Convolution Theorem:
1. Cut quotient existence `2 ^ u ∣ iterOffsetShortcut c H x₀ + c` and exact run-pair recurrence
   `2 ^ (r + u_cur) * q_cur - 3 ^ u_prev * q_prev = c * (2 ^ r - 1)` with sign-asymmetric drift
   and exact `3`-adic valuation inheritance.
2. Universal `∀ B ≥ 6` interior segment altitude bound `r + u ≤ H + B + 2` and `∀ k` cut-chain
   horizon cap `L ≤ (k + 1) * (H + B + 2)`.
3. Exponential-horizon `#579` inclusion up to `L = ⌊c₀ * 2 ^ (B / 10)⌋ ≫ 21 * B` with `#564` dual
   `3`-adic short-interval compression `2 ^ (L - B) * T^L(x₀) < 3 * 3 ^ m`.
4. Exact carry-free `2`-block `3`-adic additive convolution modulo `3^(a₁ + a₂)` and injective Bohr
   grid in `ZMod (3 ^ a₁)` whenever `2 ^ k < 3 ^ a₁`. -/
theorem odd_quotient_run_pair_exponential_upward_exit_and_two_block_convolution :
    (∀ {c x₀ : ℤ}, c % 2 = 1 → ∀ {H u : ℕ},
      (∀ j : ℕ, H ≤ j → j < H + u → offsetWord c x₀ j = true) →
      (2 : ℤ) ^ u ∣ iterOffsetShortcut c H x₀ + c) ∧
    (∀ {c x₀ q_prev q_cur : ℤ}, c % 2 = 1 → ∀ {H_prev S_prev H_cur u_cur : ℕ},
      H_prev ≤ S_prev → S_prev ≤ H_cur → 1 ≤ H_cur - S_prev →
      (∀ j : ℕ, H_prev ≤ j → j < S_prev → offsetWord c x₀ j = true) →
      (∀ j : ℕ, S_prev ≤ j → j < H_cur → offsetWord c x₀ j = false) →
      iterOffsetShortcut c H_prev x₀ + c = (2 : ℤ) ^ (S_prev - H_prev) * q_prev →
      iterOffsetShortcut c H_cur x₀ + c = (2 : ℤ) ^ u_cur * q_cur →
      let u_prev := S_prev - H_prev
      let r := H_cur - S_prev
      (2 : ℤ) ^ (r + u_cur) * q_cur - (3 : ℤ) ^ u_prev * q_prev = c * ((2 : ℤ) ^ r - 1) ∧
      (c = 1 → (3 : ℤ) ^ u_prev * q_prev < (2 : ℤ) ^ (r + u_cur) * q_cur) ∧
      (c = -1 → (2 : ℤ) ^ (r + u_cur) * q_cur < (3 : ℤ) ^ u_prev * q_prev) ∧
      (1 ≤ u_prev → ¬ ((3 : ℤ) ∣ c) → Odd r → ¬ ((3 : ℤ) ∣ q_cur)) ∧
      (1 ≤ u_prev → Even r → (3 : ℤ) ∣ q_cur) ∧
      (∀ e : ℕ, e < u_prev → ¬ ((3 : ℤ) ∣ c) →
        (3 : ℤ) ^ e ∣ ((2 : ℤ) ^ r - 1) → ¬ ((3 : ℤ) ^ (e + 1) ∣ ((2 : ℤ) ^ r - 1)) →
        (3 : ℤ) ^ e ∣ q_cur ∧ ¬ ((3 : ℤ) ^ (e + 1) ∣ q_cur))) ∧
    ((∀ {B x₀ H S_prev r u : ℕ},
      6 ≤ B → x₀ ∈ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B) →
      1 ≤ u → S_prev ≤ 21 * B → S_prev + r + u ≤ 21 * B →
      (∀ t ≤ 21 * B, 3 ^ onesTotal t (fun k => (iterShortcut k x₀ % 2 == 1)) ≤ 2 ^ (t + H)) →
      (∀ j : ℕ, S_prev ≤ j → j < S_prev + r → (iterShortcut j x₀ % 2 == 1) = false) →
      (∀ j : ℕ, S_prev + r ≤ j → j < S_prev + r + u → (iterShortcut j x₀ % 2 == 1) = true) →
      r + u ≤ H + B + 2) ∧
      (∀ k L B H : ℕ, ∀ S : ℕ → ℕ, S 0 ≤ B + 1 → L ≤ S k →
        (∀ j < k, S (j + 1) ≤ S j + (H + B + 2)) → L ≤ (k + 1) * (H + B + 2))) ∧
    ((∃ C₉ : ℝ, 0 < C₉ ∧ ∀ {B L : ℕ}, 1 ≤ B → 1 ≤ L →
        C₉ * (L : ℝ) ^ (10 : ℕ) < 3 * (2 ^ B : ℝ) →
        upwardExitFinset B L ⊆ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) L) ∧
      (∃ c₀ : ℝ, 0 < c₀ ∧ ∃ B_exp : ℕ, ∀ B : ℕ, B_exp ≤ B →
        let L : ℕ := Nat.floor (c₀ * (2 : ℝ) ^ ((B : ℝ) / 10))
        21 * B < L ∧ L < 3 * 2 ^ B ∧
        upwardExitFinset B L ⊆ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) L ∧
        ∀ x₀ ∈ upwardExitFinset B L,
          2 ^ (L - B) * iterShortcut L x₀ <
            3 * 3 ^ onesTotal L (fun k => (iterShortcut k x₀ % 2 == 1)))) ∧
    ((∀ (B₁ B₂ : ℕ) (u v : ℕ → Bool),
        onesTotal (B₁ + B₂) (concatNatWord B₁ u v) = onesTotal B₁ u + onesTotal B₂ v ∧
        wordC (B₁ + B₂) (concatNatWord B₁ u v) =
          3 ^ onesTotal B₂ v * wordC B₁ u + 2 ^ B₁ * wordC B₂ v ∧
        (let a₁ := onesTotal B₁ u
         let a₂ := onesTotal B₂ v
         (inv2ThreePow (a₁ + a₂)) ^ (B₁ + B₂) *
             (wordC (B₁ + B₂) (concatNatWord B₁ u v) : ZMod (3 ^ (a₁ + a₂))) =
           (3 : ZMod (3 ^ (a₁ + a₂))) ^ a₂ *
               ((inv2ThreePow (a₁ + a₂)) ^ (B₁ + B₂) * (wordC B₁ u : ZMod (3 ^ (a₁ + a₂)))) +
             (inv2ThreePow (a₁ + a₂)) ^ B₂ * (wordC B₂ v : ZMod (3 ^ (a₁ + a₂))))) ∧
      (∀ (a₁ k : ℕ), 2 ^ k < 3 ^ a₁ →
        Set.InjOn (fun r : ℕ => (inv2ThreePow a₁) ^ k * (r : ZMod (3 ^ a₁)))
          (Finset.range (2 ^ k) : Set ℕ))) :=
  ⟨fun {_c _x₀} hc {_H _u} ht => odd_run_cut_quotient_exists hc ht,
   fun {_c _x₀ _qp _qc} hc {_Hp _Sp _Hc _uc} hHS hSH hr ht hf hqp hqc =>
     odd_quotient_run_pair_recurrence_and_locks hc hHS hSH hr ht hf hqp hqc,
   ⟨fun hB hm hu hSp hSc halt hf ht =>
      target_shell_interior_run_pair_le_altitude hB hm hu hSp hSc halt hf ht,
    universal_k_cut_chain_horizon_le⟩,
   exponential_horizon_upwardExit_ballot_upgrade,
   two_block_carry_free_convolution_and_bohr_grid_inj⟩

end CollatzAnalytic.OddQuotientRunPairAndExponentialHorizonUpwardExitCore

-- APAF Bioinformatics | OddQuotientRunPairAndExponentialHorizonUpwardExitCore.lean | Approved | 2026-12-18