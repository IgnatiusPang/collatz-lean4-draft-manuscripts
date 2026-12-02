/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.DiophantineCycleBounds
import CollatzAnalytic.AsyncSmoothDetFloor
import CollatzAnalytic.StammeringSubwordCycles
import CollatzAnalytic.QuasiSturmianDeltaTwoStammer

/-!
# Subshift-Free Stern–Brocot Junction Floors & Unrestricted Subword Caps

Formalises two complementary subshift-free exclusion mechanisms:

1. **Part 1 — Subshift-Free Local Two-Block Stern–Brocot Junction Floor (Path #1):**
   * `local_block_lagarias_shift_eq`, `local_block_lagarias_div_three`,
     `local_block_lagarias_div_two_pow`: exact local Lagarias shift identity along any finite
     Collatz parity block `U`, yielding `3^|U|₁ ∣ (D_U x_{|U|} - d_U)` and
     `2^|U| ∣ (D_U x₀ - d_U)` without periodicity or subshift hypotheses.
   * `subshift_free_lower_sternBrocot_junction_abs_floor` &
     `subshift_free_lower_sternBrocot_junction_floor`: for **any** lower Stern–Brocot pair `(U, V)`
     and **any** trajectory executing `U ++ V` (no `{U, V}^*` subshift assumption and no
     periodicity assumption), cancelling `x_{|U|}` against `listStammerDet U V = 2^(|V|-1) * 3^|U|₁`
     forces `2^(|V|-1) * 3^|U|₁ ∣ (D_U x_{|U|} - d_U)` with non-zero remainder, yielding
     `2^(|V|-1) * 3^|U|₁ + d_U ≤ D_U x_{|U|}` whenever `3^|U|₁ < 2^|U|` and `d_U < 2^(|V|-1) * 3^|U|₁`.
   * Concrete trajectory-level instantiations `c27_c19_subshift_free_junction_floor` (`6,667,547 ≤ x 27`)
     and `c485_c84_subshift_free_junction_floor` (`2^92 ≤ x 485`), plus cycle-level bounded-spread
     exclusions `subshift_free_bounded_spread_sternBrocot_no_cycle` and
     `c485_c1054_subshift_free_spread_four_no_cycle` (ruling out every strict-spread-`< 4` cycle
     of period `S ≤ 2^57` containing `c485List ++ c1054List` anywhere along its orbit).

2. **Part 2 — Unrestricted Periodic-Subword Critical-Exponent Caps (Path #2):**
   * `wordC_add_two_pow_le_two_pow_sub_ones_mul_three_pow'`: tight structural bound
     `wordC t w + 2^t ≤ 2^(t - onesTotal t w) * 3^(onesTotal t w)`.
   * `unrestricted_cycle_state_bound` & `unrestricted_cycle_zero_run_cap`: without any spread or
     subshift bound, every state `x k` on a sub-critical `S`-periodic Collatz cycle satisfies
     `2^A * x k < 3^A * (15 * 10^55 * S^14 + 1)`, capping any contiguous run of `r` `false` steps.
   * `unrestricted_supercritical_stammerDet_neg`,
     `unrestricted_supercritical_stammerDet_natAbs_lt`, and
     `unrestricted_supercritical_stammer_no_cycle`: unrestricted periodic repetition of any
     super-critical block `V` (`2^p < 3^q`) with an arbitrary unstructured remainder `Rem`.
   * `unrestricted_subcritical_stammer_no_cycle`: `r`-fold Lagarias shift exclusion for any
     non-ghost sub-critical block `V` (`3^q < 2^p`, `D_V ∤ wordC p V` or `q = 0`) repeated `r` times
     inside an arbitrary `S`-periodic positive Collatz cycle.
   * Explicit non-vacuity (`D > 2^27`) and `sparseGhostWord400` (`110^{398}` at `S = 400`) witnesses.
-/

namespace CollatzAnalytic.SubshiftFreeSubwordVise

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.AsyncSmoothDetFloor
open CollatzAnalytic.StammeringSubwordCycles
open CollatzAnalytic.QuasiSturmianDeltaTwoStammer
open CollatzAnalytic.DiophantineCycleBounds

/-! ## 1. Local Lagarias Shift Identity & Divisibility (Path #1) -/

private lemma block_lagarias_shift_eq_fn (V : ℕ → Bool) (p : ℕ) (x : ℕ → ℕ)
    (hstep : ∀ k < p, IsCollatzStep (V k) (x k) (x (k + 1))) :
    (2 : ℤ) ^ p * (((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) * (x p : ℤ) - (wordC p V : ℤ)) =
      (3 : ℤ) ^ onesTotal p V *
        (((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) * (x 0 : ℤ) - (wordC p V : ℤ)) := by
  have hblk := collatz_block_eq_wordC p V x hstep
  have hblkz : (2 : ℤ) ^ p * (x p : ℤ) = (3 : ℤ) ^ onesTotal p V * (x 0 : ℤ) + (wordC p V : ℤ) := by
    exact_mod_cast hblk
  calc (2 : ℤ) ^ p * (((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) * (x p : ℤ) - (wordC p V : ℤ))
      = ((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) * ((2 : ℤ) ^ p * (x p : ℤ)) -
          (2 : ℤ) ^ p * (wordC p V : ℤ) := by ring
    _ = ((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) *
          ((3 : ℤ) ^ onesTotal p V * (x 0 : ℤ) + (wordC p V : ℤ)) -
          (2 : ℤ) ^ p * (wordC p V : ℤ) := by rw [hblkz]
    _ = (3 : ℤ) ^ onesTotal p V *
          (((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) * (x 0 : ℤ) - (wordC p V : ℤ)) := by ring

/-- **Local Block Lagarias Shift Identity:** along any finite parity block `U : List Bool`
executed by `x` (without periodicity or subshift hypotheses),
`2^|U| * (D_U * x_|U| - d_U) = 3^|U|₁ * (D_U * x_0 - d_U)`. -/
-- [Manuscript: Section 4, Subshift-Free Stern–Brocot Vise (subsec:subshift-free)]
theorem local_block_lagarias_shift_eq (U : List Bool) (x : ℕ → ℕ)
    (hstep : ∀ k < U.length, IsCollatzStep (wordAt U k) (x k) (x (k + 1))) :
    (2 : ℤ) ^ U.length *
        (((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x U.length : ℤ) -
          (shortcutWordDrift U : ℤ)) =
      (3 : ℤ) ^ shortcutOnes U *
        (((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x 0 : ℤ) -
          (shortcutWordDrift U : ℤ)) := by
  have h := block_lagarias_shift_eq_fn (wordAt U) U.length x hstep
  rwa [onesTotal_eq_shortcutOnes U, wordC_eq_shortcutWordDrift U] at h

private lemma isCoprime_two_pow_three_pow (a b : ℕ) :
    IsCoprime ((2 : ℤ) ^ a) ((3 : ℤ) ^ b) := by
  have hnat : Nat.Coprime (2 ^ a) (3 ^ b) := Nat.Coprime.pow a b (by decide)
  exact hnat.isCoprime

/-- **Local `3^|U|₁` Divisibility at Block Exit:** `3^|U|₁ ∣ (D_U * x_|U| - d_U)`. -/
-- [Manuscript: Section 4, Subshift-Free Stern–Brocot Vise (subsec:subshift-free)]
theorem local_block_lagarias_div_three (U : List Bool) (x : ℕ → ℕ)
    (hstep : ∀ k < U.length, IsCollatzStep (wordAt U k) (x k) (x (k + 1))) :
    (3 : ℤ) ^ shortcutOnes U ∣
      (((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x U.length : ℤ) -
        (shortcutWordDrift U : ℤ)) := by
  have hshift := local_block_lagarias_shift_eq U x hstep
  have hdvd : (3 : ℤ) ^ shortcutOnes U ∣
      (2 : ℤ) ^ U.length *
        (((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x U.length : ℤ) -
          (shortcutWordDrift U : ℤ)) := by
    rw [hshift]
    exact dvd_mul_right _ _
  have hcop : IsCoprime ((3 : ℤ) ^ shortcutOnes U) ((2 : ℤ) ^ U.length) :=
    (isCoprime_two_pow_three_pow U.length (shortcutOnes U)).symm
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- **Local `2^|U|` Divisibility at Block Entry:** `2^|U| ∣ (D_U * x_0 - d_U)`. -/
-- [Manuscript: Section 4, Subshift-Free Stern–Brocot Vise (subsec:subshift-free)]
theorem local_block_lagarias_div_two_pow (U : List Bool) (x : ℕ → ℕ)
    (hstep : ∀ k < U.length, IsCollatzStep (wordAt U k) (x k) (x (k + 1))) :
    (2 : ℤ) ^ U.length ∣
      (((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x 0 : ℤ) -
        (shortcutWordDrift U : ℤ)) := by
  have hshift := local_block_lagarias_shift_eq U x hstep
  have hdvd : (2 : ℤ) ^ U.length ∣
      (3 : ℤ) ^ shortcutOnes U *
        (((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x 0 : ℤ) -
          (shortcutWordDrift U : ℤ)) := by
    rw [← hshift]
    exact dvd_mul_right _ _
  have hcop : IsCoprime ((2 : ℤ) ^ U.length) ((3 : ℤ) ^ shortcutOnes U) :=
    isCoprime_two_pow_three_pow U.length (shortcutOnes U)
  exact hcop.dvd_of_dvd_mul_left hdvd

/-! ## 2. Subshift-Free Two-Block Stern–Brocot Junction Floor -/

private lemma lowerSternBrocotPair_lengths_pos {U V : List Bool}
    (hsb : IsLowerSternBrocotPair U V) : 1 ≤ U.length ∧ 1 ≤ V.length := by
  induction hsb with
  | base => simp
  | left _ ih => simp only [List.length_append]; omega
  | right _ ih => simp only [List.length_append]; omega

private lemma two_pow_sub_three_pow_odd_int {S A : ℕ} (hS : 1 ≤ S) :
    ((2 : ℤ) ^ S - (3 : ℤ) ^ A) % 2 ≠ 0 := by
  obtain ⟨S', rfl⟩ : ∃ S', S = S' + 1 := ⟨S - 1, by omega⟩
  have h2 : ((2 : ℤ) ^ (S' + 1)) % 2 = 0 := by
    rw [pow_succ']
    omega
  have h3 : ((3 : ℤ) ^ A) % 2 = 1 := by
    induction A with
    | zero => norm_num
    | succ a ih =>
      rw [pow_succ']
      omega
  omega

/-- **Subshift-Free Lower Stern–Brocot Junction Divisibility & Absolute Floor:**
for **any** lower Stern–Brocot pair `(U, V)` and **any** trajectory `x` executing `U ++ V`
(no `{U, V}^*` subshift assumption and no periodicity assumption),
`2^(|V| - 1) * 3^|U|₁ ∣ (D_U * x_|U| - d_U)` with `D_U * x_|U| - d_U ≠ 0`, forcing
`2^(|V| - 1) * 3^|U|₁ ≤ |D_U * x_|U| - d_U|`. -/
-- [Manuscript: Section 4, Subshift-Free Stern–Brocot Vise (subsec:subshift-free)]
theorem subshift_free_lower_sternBrocot_junction_abs_floor
    (U V : List Bool) (hsb : IsLowerSternBrocotPair U V) (x : ℕ → ℕ)
    (hstep : ∀ k < (U ++ V).length, IsCollatzStep (wordAt (U ++ V) k) (x k) (x (k + 1))) :
    let L : ℤ := ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x U.length : ℤ) -
      (shortcutWordDrift U : ℤ)
    L ≠ 0 ∧ (2 : ℤ) ^ (V.length - 1) * (3 : ℤ) ^ shortcutOnes U ∣ L ∧
      2 ^ (V.length - 1) * 3 ^ shortcutOnes U ≤ Int.natAbs L := by
  have hV_len : 1 ≤ V.length := (lowerSternBrocotPair_lengths_pos hsb).2
  have hU_step : ∀ k < U.length, IsCollatzStep (wordAt U k) (x k) (x (k + 1)) := by
    intro k hk
    have hk_uv : k < (U ++ V).length := by simp only [List.length_append]; omega
    have hs := hstep k hk_uv
    rwa [wordAt_append_lt hk] at hs
  have hV_step : ∀ k < V.length,
      IsCollatzStep (wordAt V k) (x (k + U.length)) (x (k + U.length + 1)) := by
    intro k hk
    have hk_uv : k + U.length < (U ++ V).length := by simp only [List.length_append]; omega
    have hs := hstep (k + U.length) hk_uv
    rw [wordAt_append_ge (by omega : U.length ≤ k + U.length),
      show k + U.length - U.length = k by omega] at hs
    exact hs
  have hdiv3 : (3 : ℤ) ^ shortcutOnes U ∣
      (((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x U.length : ℤ) -
        (shortcutWordDrift U : ℤ)) :=
    local_block_lagarias_div_three U x hU_step
  have hdiv2V : (2 : ℤ) ^ V.length ∣
      (((2 : ℤ) ^ V.length - (3 : ℤ) ^ shortcutOnes V) * (x U.length : ℤ) -
        (shortcutWordDrift V : ℤ)) := by
    have h := local_block_lagarias_div_two_pow V (fun k => x (k + U.length))
      (fun k hk => by
        rw [show k + 1 + U.length = k + U.length + 1 by ring]
        exact hV_step k hk)
    simpa only [Nat.zero_add] using h
  set DU : ℤ := (2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U
  set DV : ℤ := (2 : ℤ) ^ V.length - (3 : ℤ) ^ shortcutOnes V
  set L : ℤ := DU * (x U.length : ℤ) - (shortcutWordDrift U : ℤ)
  set R : ℤ := DV * (x U.length : ℤ) - (shortcutWordDrift V : ℤ)
  have hdet_eq : DV * L - DU * R = (2 : ℤ) ^ (V.length - 1) * (3 : ℤ) ^ shortcutOnes U := by
    have hdet_sb := lowerSternBrocotPair_stammerDet hsb
    have hcomb : DV * L - DU * R = listStammerDet U V := by
      dsimp only [DV, DU, L, R, listStammerDet]
      ring
    rw [hcomb, hdet_sb]
  have hV_sub : V.length = (V.length - 1) + 1 := by omega
  have hL_ne : L ≠ 0 := by
    intro hL0
    rw [hL0, mul_zero, zero_sub] at hdet_eq
    have hdvd_det : (2 : ℤ) ^ V.length ∣ (2 : ℤ) ^ (V.length - 1) * (3 : ℤ) ^ shortcutOnes U := by
      rw [← hdet_eq]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right hdiv2V DU)
    have hdvd2 : (2 : ℤ) ^ (V.length - 1) * 2 ∣ (2 : ℤ) ^ (V.length - 1) * (3 : ℤ) ^ shortcutOnes U := by
      rwa [hV_sub, pow_succ] at hdvd_det
    have h2pos : (0 : ℤ) < (2 : ℤ) ^ (V.length - 1) := by positivity
    have hdvd_3 : (2 : ℤ) ∣ (3 : ℤ) ^ shortcutOnes U :=
      (mul_dvd_mul_iff_left h2pos.ne').mp hdvd2
    have h3odd : ((3 : ℤ) ^ shortcutOnes U) % 2 = 1 := by
      induction shortcutOnes U with
      | zero => norm_num
      | succ n ih => rw [pow_succ']; omega
    omega
  have hdiv2V_sub : (2 : ℤ) ^ (V.length - 1) ∣ R := by
    have h2dvd : (2 : ℤ) ^ (V.length - 1) ∣ (2 : ℤ) ^ V.length := by
      rw [hV_sub, pow_succ]
      exact dvd_mul_right _ _
    exact dvd_trans h2dvd hdiv2V
  have hdvd_DVL : (2 : ℤ) ^ (V.length - 1) ∣ DV * L := by
    have hsum : DV * L = DU * R + (2 : ℤ) ^ (V.length - 1) * (3 : ℤ) ^ shortcutOnes U := by
      linarith
    rw [hsum]
    exact dvd_add (dvd_mul_of_dvd_right hdiv2V_sub DU) (dvd_mul_right _ _)
  have hDV_odd : DV % 2 ≠ 0 := two_pow_sub_three_pow_odd_int hV_len
  have hcop_2_DV : IsCoprime ((2 : ℤ) ^ (V.length - 1)) DV := by
    have hbase : IsCoprime (2 : ℤ) DV := ⟨-(DV / 2), 1, by omega⟩
    exact hbase.pow_left
  have hdiv2 : (2 : ℤ) ^ (V.length - 1) ∣ L := hcop_2_DV.dvd_of_dvd_mul_left hdvd_DVL
  have hdiv_prod : (2 : ℤ) ^ (V.length - 1) * (3 : ℤ) ^ shortcutOnes U ∣ L :=
    (isCoprime_two_pow_three_pow (V.length - 1) (shortcutOnes U)).mul_dvd hdiv2 hdiv3
  have hdvd_abs : 2 ^ (V.length - 1) * 3 ^ shortcutOnes U ∣ L.natAbs := by
    have hcast : (((2 ^ (V.length - 1) * 3 ^ shortcutOnes U : ℕ) : ℤ)) ∣ L := by
      push_cast; exact hdiv_prod
    exact Int.natCast_dvd.mp hcast
  have hpos_abs : 0 < L.natAbs := Int.natAbs_pos.mpr hL_ne
  exact ⟨hL_ne, hdiv_prod, Nat.le_of_dvd hpos_abs hdvd_abs⟩

/-- **Subshift-Free Lower Stern–Brocot Junction Floor:**
for **any** lower Stern–Brocot pair `(U, V)` with `3^|U|₁ < 2^|U|` and `d_U < 2^(|V|-1) * 3^|U|₁`,
**any** trajectory `x` executing `U ++ V` (no `{U, V}^*` subshift assumption and no periodicity)
satisfies `2^(|V| - 1) * 3^|U|₁ + d_U ≤ (2^|U| - 3^|U|₁) * x_|U|`. -/
-- [Manuscript: Section 4, Subshift-Free Stern–Brocot Vise (subsec:subshift-free)]
theorem subshift_free_lower_sternBrocot_junction_floor
    (U V : List Bool) (hsb : IsLowerSternBrocotPair U V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length)
    (hdrift_lt : shortcutWordDrift U < 2 ^ (V.length - 1) * 3 ^ shortcutOnes U)
    (x : ℕ → ℕ)
    (hstep : ∀ k < (U ++ V).length, IsCollatzStep (wordAt (U ++ V) k) (x k) (x (k + 1))) :
    2 ^ (V.length - 1) * 3 ^ shortcutOnes U + shortcutWordDrift U ≤
      (2 ^ U.length - 3 ^ shortcutOnes U) * x U.length := by
  have h_abs := subshift_free_lower_sternBrocot_junction_abs_floor U V hsb x hstep
  set L : ℤ := ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x U.length : ℤ) -
    (shortcutWordDrift U : ℤ)
  have hle_abs : 2 ^ (V.length - 1) * 3 ^ shortcutOnes U ≤ L.natAbs := h_abs.2.2
  have hDU_pos : (0 : ℤ) ≤ (2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U := by
    have h : (3 : ℤ) ^ shortcutOnes U < (2 : ℤ) ^ U.length := by exact_mod_cast hU_sub
    linarith
  have hL_nn : 0 ≤ L := by
    by_contra hneg
    push Not at hneg
    have hL_abs_le : (L.natAbs : ℤ) ≤ (shortcutWordDrift U : ℤ) := by
      have hmul_nn : 0 ≤ ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x U.length : ℤ) :=
        mul_nonneg hDU_pos (Nat.cast_nonneg _)
      have habs : (L.natAbs : ℤ) = -L := by
        rw [Int.natCast_natAbs, abs_of_neg hneg]
      linarith
    have hnat : L.natAbs ≤ shortcutWordDrift U := by exact_mod_cast hL_abs_le
    omega
  have hL_eq : (L.natAbs : ℤ) = L := Int.natAbs_of_nonneg hL_nn
  have hsub_cast : ((2 ^ U.length - 3 ^ shortcutOnes U : ℕ) : ℤ) =
      (2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U := by
    rw [Nat.cast_sub hU_sub.le]
    push_cast
    rfl
  have hz : ((2 ^ (V.length - 1) * 3 ^ shortcutOnes U + shortcutWordDrift U : ℕ) : ℤ) ≤
      (((2 ^ U.length - 3 ^ shortcutOnes U) * x U.length : ℕ) : ℤ) := by
    have h1 : ((2 ^ (V.length - 1) * 3 ^ shortcutOnes U : ℕ) : ℤ) ≤ L := by
      rw [← hL_eq]
      exact_mod_cast hle_abs
    push_cast at h1 ⊢
    rw [hsub_cast]
    dsimp only [L] at h1
    linarith
  exact_mod_cast hz

/-! ## 3. Concrete Subshift-Free Trajectory Floors & Bounded-Spread Cycle Exclusions -/

/-- **Subshift-Free `(c27List, c19List)` Junction Floor:** any trajectory `x` executing
`c27List ++ c19List` satisfies `6,667,547 ≤ x 27`. -/
-- [Manuscript: Section 4, Subshift-Free Stern–Brocot Vise (subsec:subshift-free)]
theorem c27_c19_subshift_free_junction_floor (x : ℕ → ℕ)
    (hstep : ∀ k < (c27List ++ c19List).length,
      IsCollatzStep (wordAt (c27List ++ c19List) k) (x k) (x (k + 1))) :
    6667547 ≤ x 27 := by
  have hs := c27_c19_list_specs
  have hsb : IsLowerSternBrocotPair c27List c19List := cf_tower_levels_sternBrocot_witnesses.2.1
  have hdrift_lt : shortcutWordDrift c27List <
      2 ^ (c19List.length - 1) * 3 ^ shortcutOnes c27List := by
    rw [hs.2.1, hs.2.2.1]
    have h1 := hs.2.2.2.2.2.2.2
    omega
  have hfl := subshift_free_lower_sternBrocot_junction_floor c27List c19List hsb
    (by rw [hs.1, hs.2.1]; exact hs.2.2.2.2.1) hdrift_lt x hstep
  rw [hs.1, hs.2.1, hs.2.2.1] at hfl
  have hcalc : (2 ^ 27 - 3 ^ 17) * 6667546 < 2 ^ (19 - 1) * 3 ^ 17 + shortcutWordDrift c27List := by
    have hdr_val : shortcutWordDrift c27List = 1583289514 := by
      rw [← fastOnesDrift_snd c27List]
      decide
    rw [hdr_val]
    norm_num
  have hD_pos : 0 < 2 ^ 27 - 3 ^ 17 := by decide
  nlinarith

/-- **Subshift-Free `(c485List, c84List)` Junction Floor:** any trajectory `x` executing
`c485List ++ c84List` satisfies `2^92 ≤ x 485` and `2^71 < x 485`. -/
-- [Manuscript: Section 4, Subshift-Free Stern–Brocot Vise (subsec:subshift-free)]
theorem c485_c84_subshift_free_junction_floor (x : ℕ → ℕ)
    (hstep : ∀ k < (c485List ++ c84List).length,
      IsCollatzStep (wordAt (c485List ++ c84List) k) (x k) (x (k + 1))) :
    2 ^ 92 ≤ x 485 ∧ 2 ^ 71 < x 485 := by
  have hs := c485_c84_fast_specs
  have h485_ones : shortcutOnes c485List = 306 := (fastOnesDrift_fst c485List).symm.trans hs.2.1
  have h485_dr : shortcutWordDrift c485List = (fastOnesDrift c485List).2 :=
    (fastOnesDrift_snd c485List).symm
  have hsb : IsLowerSternBrocotPair c485List c84List := cf_tower_levels_sternBrocot_witnesses.2.2
  have hineq := hs.2.2.2.2.2.2.2.2
  have hdrift_lt : shortcutWordDrift c485List <
      2 ^ (c84List.length - 1) * 3 ^ shortcutOnes c485List := by
    rw [hs.2.2.1, show 84 - 1 = 83 by decide, h485_ones, h485_dr]
    have hD_pos : 0 < 2 ^ 485 - 3 ^ 306 := Nat.sub_pos_of_lt hs.2.2.2.2.1
    have h2_92_pos : 0 < 2 ^ 92 * (2 ^ 485 - 3 ^ 306) :=
      Nat.mul_pos (Nat.pow_pos (by decide)) hD_pos
    exact lt_of_lt_of_le (Nat.lt_add_of_pos_left h2_92_pos) hineq
  have hU_sub : 3 ^ shortcutOnes c485List < 2 ^ c485List.length := by
    rw [hs.1, h485_ones]
    exact hs.2.2.2.2.1
  have hfl := by
    set_option maxRecDepth 8192 in
    exact subshift_free_lower_sternBrocot_junction_floor c485List c84List hsb
      hU_sub hdrift_lt x hstep
  rw [hs.1, h485_ones, hs.2.2.1, show 84 - 1 = 83 by decide] at hfl
  have hD_pos : 0 < 2 ^ 485 - 3 ^ 306 := Nat.sub_pos_of_lt hs.2.2.2.2.1
  have hmul : (2 ^ 485 - 3 ^ 306) * 2 ^ 92 ≤ (2 ^ 485 - 3 ^ 306) * x 485 := by
    have h92 : (2 ^ 485 - 3 ^ 306) * 2 ^ 92 + (fastOnesDrift c485List).2 ≤
        2 ^ 83 * 3 ^ 306 := by
      calc (2 ^ 485 - 3 ^ 306) * 2 ^ 92 + (fastOnesDrift c485List).2
          = 2 ^ 92 * (2 ^ 485 - 3 ^ 306) + (fastOnesDrift c485List).2 := by ring
        _ ≤ 2 ^ 83 * 3 ^ 306 := hineq
    rw [← h485_dr] at h92
    exact le_trans (Nat.le_add_right _ _) (le_trans h92 (le_trans (Nat.le_add_right _ _) hfl))
  have hx92 : 2 ^ 92 ≤ x 485 := Nat.le_of_mul_le_mul_left hmul hD_pos
  have hx71 : 2 ^ 71 < x 485 := lt_of_lt_of_le (by decide : 2 ^ 71 < 2 ^ 92) hx92
  exact ⟨hx92, hx71⟩

/-- **Subshift-Free Bounded-Spread Stern–Brocot Cycle Exclusion (Tight Form):**
if **any** cyclic rotation of an arbitrary word `w` (`1 ≤ shortcutOnes w`, `3^|w|₁ < 2^|w|`)
has prefix `U ++ V` for a lower Stern–Brocot pair `(U, V)` (`3^|U|₁ < 2^|U|`,
`d_U < 2^(|V|-1) * 3^|U|₁`), then no `|w|`-periodic `IsCollatzStep` trajectory with bounded
spread `∀ i j, x i ≤ K * x j` exists whenever
`(2^|U| - 3^|U|₁) * K * (5 * 10^55 * |w|^15) < 2^(|V|-1) * 3^|U|₁ + d_U`. -/
-- [Manuscript: Section 4, Subshift-Free Stern–Brocot Vise (subsec:subshift-free)]
theorem subshift_free_bounded_spread_sternBrocot_no_cycle_tight
    (w U V : List Bool) (K : ℕ)
    (hones : 1 ≤ shortcutOnes w) (hratio : 3 ^ shortcutOnes w < 2 ^ w.length)
    (hsb : IsLowerSternBrocotPair U V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length)
    (hdrift_lt : shortcutWordDrift U < 2 ^ (V.length - 1) * 3 ^ shortcutOnes U)
    (hcap : (2 ^ U.length - 3 ^ shortcutOnes U) * K * (5 * 10 ^ 55 * w.length ^ 15) <
      2 ^ (V.length - 1) * 3 ^ shortcutOnes U + shortcutWordDrift U)
    (r : ℕ) (hwin : (rotateWordLeft r w).take (U ++ V).length = U ++ V)
    (x : ℕ → ℕ) (hx_per : ∀ k, x (k + w.length) = x k)
    (hstep : ∀ k, IsCollatzStep (wordAt w (k % w.length)) (x k) (x (k + 1)))
    (hspread : ∀ i j, x i ≤ K * x j) :
    False := by
  have hw_pos : 0 < w.length := by
    have hle := shortcutOnes_le_length w
    omega
  have huv_le : (U ++ V).length ≤ w.length := by
    have hlen : ((rotateWordLeft r w).take (U ++ V).length).length = (U ++ V).length := by
      rw [hwin]
    rw [List.length_take, rotateWordLeft_length] at hlen
    omega
  have huv_step : ∀ k < (U ++ V).length,
      IsCollatzStep (wordAt (U ++ V) k) (x (r + k)) (x (r + k + 1)) := by
    intro k hk
    have hk_w : k < w.length := lt_of_lt_of_le hk huv_le
    have hwat : wordAt (U ++ V) k = wordAt w ((r + k) % w.length) := by
      rw [← hwin, wordAt_take hk, wordAt_rotateWordLeft r hk_w, Nat.add_comm k r]
    rw [hwat]
    exact hstep (r + k)
  have hfl := subshift_free_lower_sternBrocot_junction_floor U V hsb hU_sub hdrift_lt
    (fun k => x (r + k)) (fun k hk => by
      rw [show r + (k + 1) = r + k + 1 by ring]
      exact huv_step k hk)
  obtain ⟨r₀, _, _, hr₀_poly⟩ := baker_rhin_cycle_min_poly_bound w hones hratio x hx_per hstep
  have hxr_le : x (r + U.length) ≤ K * (5 * 10 ^ 55 * w.length ^ 15) := by
    calc x (r + U.length) ≤ K * x r₀ := hspread (r + U.length) r₀
      _ ≤ K * (5 * 10 ^ 55 * w.length ^ 15) := Nat.mul_le_mul_left K hr₀_poly
  have hmul_le : (2 ^ U.length - 3 ^ shortcutOnes U) * x (r + U.length) ≤
      (2 ^ U.length - 3 ^ shortcutOnes U) * K * (5 * 10 ^ 55 * w.length ^ 15) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hxr_le
  exact absurd (lt_of_le_of_lt (le_trans hfl hmul_le) hcap) (lt_irrefl _)

/-- **Subshift-Free Bounded-Spread Stern–Brocot Cycle Exclusion:**
under `2^|U| ≤ 2 * 3^|U|₁` and `K * (5 * 10^55 * |w|^15) < 2^(|V|-1)`, any `|w|`-periodic
`IsCollatzStep` trajectory on `w` with spread `≤ K` containing `U ++ V` as a contiguous
cyclic window is impossible. -/
-- [Manuscript: Section 4, Subshift-Free Stern–Brocot Vise (subsec:subshift-free)]
theorem subshift_free_bounded_spread_sternBrocot_no_cycle
    (w U V : List Bool) (K : ℕ)
    (hones : 1 ≤ shortcutOnes w) (hratio : 3 ^ shortcutOnes w < 2 ^ w.length)
    (hsb : IsLowerSternBrocotPair U V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length)
    (hU_two : 2 ^ U.length ≤ 2 * 3 ^ shortcutOnes U)
    (hdrift_lt : shortcutWordDrift U < 2 ^ (V.length - 1) * 3 ^ shortcutOnes U)
    (hcap : K * (5 * 10 ^ 55 * w.length ^ 15) < 2 ^ (V.length - 1))
    (r : ℕ) (hwin : (rotateWordLeft r w).take (U ++ V).length = U ++ V)
    (x : ℕ → ℕ) (hx_per : ∀ k, x (k + w.length) = x k)
    (hstep : ∀ k, IsCollatzStep (wordAt w (k % w.length)) (x k) (x (k + 1)))
    (hspread : ∀ i j, x i ≤ K * x j) :
    False := by
  have hDU_le : 2 ^ U.length - 3 ^ shortcutOnes U ≤ 3 ^ shortcutOnes U := by omega
  have hcap_tight : (2 ^ U.length - 3 ^ shortcutOnes U) * K * (5 * 10 ^ 55 * w.length ^ 15) <
      2 ^ (V.length - 1) * 3 ^ shortcutOnes U + shortcutWordDrift U := by
    have h3pos : 0 < 3 ^ shortcutOnes U := Nat.pow_pos (by decide)
    have hmul1 : (2 ^ U.length - 3 ^ shortcutOnes U) * (K * (5 * 10 ^ 55 * w.length ^ 15)) ≤
        3 ^ shortcutOnes U * (K * (5 * 10 ^ 55 * w.length ^ 15)) :=
      Nat.mul_le_mul_right _ hDU_le
    have hmul2 : 3 ^ shortcutOnes U * (K * (5 * 10 ^ 55 * w.length ^ 15)) <
        3 ^ shortcutOnes U * 2 ^ (V.length - 1) :=
      Nat.mul_lt_mul_of_pos_left hcap h3pos
    have hmul3 : (2 ^ U.length - 3 ^ shortcutOnes U) * K * (5 * 10 ^ 55 * w.length ^ 15) <
        2 ^ (V.length - 1) * 3 ^ shortcutOnes U := by
      calc (2 ^ U.length - 3 ^ shortcutOnes U) * K * (5 * 10 ^ 55 * w.length ^ 15)
          = (2 ^ U.length - 3 ^ shortcutOnes U) * (K * (5 * 10 ^ 55 * w.length ^ 15)) := by ring
        _ < 3 ^ shortcutOnes U * 2 ^ (V.length - 1) := lt_of_le_of_lt hmul1 hmul2
        _ = 2 ^ (V.length - 1) * 3 ^ shortcutOnes U := by ring
    exact lt_of_lt_of_le hmul3 (Nat.le_add_right _ _)
  exact subshift_free_bounded_spread_sternBrocot_no_cycle_tight w U V K hones hratio hsb
    hU_sub hdrift_lt hcap_tight r hwin x hx_per hstep hspread

private theorem c1054List_eq_append_aux :
    c485List ++ (c485List ++ c84List) = c1054List := by
  set_option maxRecDepth 8192 in decide

private theorem c1054List_specs_aux :
    c1054List.length = 1054 ∧ (fastOnesDrift c1054List).1 = 665 := by
  set_option maxRecDepth 8192 in decide

/-- **Subshift-Free `(c485List, c1054List)` Strict-Spread-`< 4` Exclusion up to `S ≤ 2^57`:**
every positive `|w|`-periodic `IsCollatzStep` trajectory on **any** parity word `w : List Bool`
(no `{c485List, c1054List}^*` subshift assumption!) with `1 ≤ shortcutOnes w`,
`3^|w|₁ < 2^|w|`, `|w| ≤ 2^57`, strict spread `< 4` (`∀ k, x k < 4 * x_min`), and containing
`c485List ++ c1054List` as a contiguous cyclic window anywhere along its orbit is impossible. -/
-- [Manuscript: Section 4, Subshift-Free Stern–Brocot Vise (subsec:subshift-free)]
theorem c485_c1054_subshift_free_spread_four_no_cycle
    (w : List Bool)
    (hones : 1 ≤ shortcutOnes w) (hratio : 3 ^ shortcutOnes w < 2 ^ w.length)
    (hS_le : w.length ≤ 2 ^ 57)
    (hwin : ∃ r, (rotateWordLeft r w).take (485 + 1054) = c485List ++ c1054List)
    (x : ℕ → ℕ) (hx_per : ∀ k, x (k + w.length) = x k)
    (hstep : ∀ k, IsCollatzStep (wordAt w (k % w.length)) (x k) (x (k + 1)))
    (x_min : ℕ) (hmin : ∀ k, x_min ≤ x k) (hspread : ∀ k, x k < 4 * x_min) :
    False := by
  obtain ⟨r, hr_win⟩ := hwin
  have hs := c485_c84_fast_specs
  have h1054 := c1054List_specs_aux
  have h485_ones : shortcutOnes c485List = 306 := (fastOnesDrift_fst c485List).symm.trans hs.2.1
  have h485_dr : shortcutWordDrift c485List = (fastOnesDrift c485List).2 :=
    (fastOnesDrift_snd c485List).symm
  have hsb : IsLowerSternBrocotPair c485List c1054List := by
    rw [← c1054List_eq_append_aux]
    exact .right (.right cf_tower_levels_sternBrocot_witnesses.2.2)
  have hU_sub : 3 ^ shortcutOnes c485List < 2 ^ c485List.length := by
    rw [hs.1, h485_ones]; exact hs.2.2.2.2.1
  have hU_two : 2 ^ c485List.length ≤ 2 * 3 ^ shortcutOnes c485List := by
    rw [hs.1, h485_ones]
    set_option exponentiation.threshold 1024 in decide
  have hdrift_lt : shortcutWordDrift c485List <
      2 ^ (c1054List.length - 1) * 3 ^ shortcutOnes c485List := by
    rw [h1054.1, show 1054 - 1 = 1053 by decide, h485_ones, h485_dr]
    have h83_lt : 2 ^ 83 * 3 ^ 306 < 2 ^ 1053 * 3 ^ 306 := by
      have hpow : 2 ^ 83 < 2 ^ 1053 := by
        set_option exponentiation.threshold 2048 in
        exact Nat.pow_lt_pow_right (by decide) (by decide)
      set_option exponentiation.threshold 512 in
      exact Nat.mul_lt_mul_of_pos_right hpow (Nat.pow_pos (by decide))
    have hineq := hs.2.2.2.2.2.2.2.2
    have hle : (fastOnesDrift c485List).2 ≤ 2 ^ 83 * 3 ^ 306 :=
      le_trans (Nat.le_add_left _ _) hineq
    exact lt_of_le_of_lt hle h83_lt
  have hcap : 4 * (5 * 10 ^ 55 * w.length ^ 15) < 2 ^ (c1054List.length - 1) := by
    set_option exponentiation.threshold 2048 in
    rw [h1054.1]
    have hconst : 4 * (5 * 10 ^ 55) < 2 ^ 189 := by norm_num
    have hpow15 : w.length ^ 15 ≤ (2 ^ 57) ^ 15 := Nat.pow_le_pow_left hS_le 15
    have h2pos : 0 < (2 ^ 57) ^ 15 := by positivity
    calc 4 * (5 * 10 ^ 55 * w.length ^ 15)
        = (4 * (5 * 10 ^ 55)) * w.length ^ 15 := by ring
      _ ≤ (4 * (5 * 10 ^ 55)) * (2 ^ 57) ^ 15 := Nat.mul_le_mul_left _ hpow15
      _ < 2 ^ 189 * (2 ^ 57) ^ 15 := Nat.mul_lt_mul_of_pos_right hconst h2pos
      _ = 2 ^ 1044 := by rw [← Nat.pow_mul, ← Nat.pow_add]
      _ ≤ 2 ^ (1054 - 1) := by
          set_option exponentiation.threshold 2048 in
          exact Nat.pow_le_pow_right (by decide) (by decide)
  have hlen_uv : (c485List ++ c1054List).length = 485 + 1054 := by
    rw [List.length_append, hs.1, h1054.1]
  have hr_win' : (rotateWordLeft r w).take (c485List ++ c1054List).length = c485List ++ c1054List := by
    rw [hlen_uv]; exact hr_win
  have hspread' : ∀ i j, x i ≤ 4 * x j := by
    intro i j
    have hi : x i ≤ 4 * x_min := (hspread i).le
    have hj : 4 * x_min ≤ 4 * x j := Nat.mul_le_mul_left 4 (hmin j)
    exact le_trans hi hj
  exact subshift_free_bounded_spread_sternBrocot_no_cycle w c485List c1054List 4
    hones hratio hsb hU_sub hU_two hdrift_lt hcap r hr_win' x hx_per hstep hspread'

/-! ## 4. Tight `wordC` Bound & Unrestricted Cycle State / Zero-Run Caps (Path #2) -/

private lemma onesTotal_le (t : ℕ) (w : ℕ → Bool) : onesTotal t w ≤ t := by
  induction t with
  | zero => simp [onesTotal]
  | succ t ih =>
    rw [onesTotal_succ]
    cases w t <;> simp <;> omega

private lemma onesTotal_congr_fn {S : ℕ} {u v : ℕ → Bool} (h : ∀ k < S, u k = v k) :
    onesTotal S u = onesTotal S v := by
  induction S with
  | zero => simp [onesTotal]
  | succ t ih =>
    rw [onesTotal_succ, onesTotal_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)),
      h t (Nat.lt_succ_self t)]

private lemma onesTotal_append_fn (S₁ S₂ : ℕ) (w : ℕ → Bool) :
    onesTotal (S₁ + S₂) w = onesTotal S₁ w + onesTotal S₂ (fun k => w (k + S₁)) := by
  induction S₂ with
  | zero => simp [onesTotal]
  | succ t ih =>
    rw [← Nat.add_assoc, onesTotal_succ, onesTotal_succ, ih, Nat.add_comm S₁ t]
    ring

/-- **Tight Universal `wordC` Upper Bound:**
for every `t : ℕ` and `w : ℕ → Bool`, `wordC t w + 2^t ≤ 2^(t - onesTotal t w) * 3^(onesTotal t w)`. -/
-- [Manuscript: Section 4, Subshift-Free Stern–Brocot Vise (subsec:subshift-free)]
theorem wordC_add_two_pow_le_two_pow_sub_ones_mul_three_pow' (t : ℕ) (w : ℕ → Bool) :
    wordC t w + 2 ^ t ≤ 2 ^ (t - onesTotal t w) * 3 ^ onesTotal t w := by
  induction t with
  | zero => simp [wordC, onesTotal]
  | succ t ih =>
    have ha_le : onesTotal t w ≤ t := onesTotal_le t w
    rw [onesTotal_succ, wordC_succ]
    cases hwt : w t
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      have h23 : 2 ^ onesTotal t w ≤ 3 ^ onesTotal t w :=
        Nat.pow_le_pow_left (by decide) (onesTotal t w)
      have h2t_le : 2 ^ t ≤ 2 ^ (t - onesTotal t w) * 3 ^ onesTotal t w := by
        calc 2 ^ t = 2 ^ (t - onesTotal t w + onesTotal t w) := by congr 1; omega
          _ = 2 ^ (t - onesTotal t w) * 2 ^ onesTotal t w := Nat.pow_add _ _ _
          _ ≤ 2 ^ (t - onesTotal t w) * 3 ^ onesTotal t w := Nat.mul_le_mul_left _ h23
      have hsucc : t + 1 - onesTotal t w = t - onesTotal t w + 1 := by omega
      calc wordC t w + 2 ^ (t + 1)
          = (wordC t w + 2 ^ t) + 2 ^ t := by rw [pow_succ]; ring
        _ ≤ 2 ^ (t - onesTotal t w) * 3 ^ onesTotal t w +
              2 ^ (t - onesTotal t w) * 3 ^ onesTotal t w := Nat.add_le_add ih h2t_le
        _ = 2 ^ (t + 1 - onesTotal t w) * 3 ^ onesTotal t w := by
            rw [hsucc, pow_succ]; ring
    · simp only [↓reduceIte]
      have hsucc : t + 1 - (onesTotal t w + 1) = t - onesTotal t w := by omega
      calc 3 * wordC t w + 2 ^ t + 2 ^ (t + 1)
          = 3 * (wordC t w + 2 ^ t) := by rw [pow_succ]; ring
        _ ≤ 3 * (2 ^ (t - onesTotal t w) * 3 ^ onesTotal t w) := Nat.mul_le_mul_left 3 ih
        _ = 2 ^ (t + 1 - (onesTotal t w + 1)) * 3 ^ (onesTotal t w + 1) := by
            rw [hsucc, pow_succ (3 : ℕ)]; ring

private theorem three_pow_le_gap_mul_tight {A S : ℕ} (hS : 1 ≤ S) (hlt : 3 ^ A < 2 ^ S) :
    3 ^ A ≤ (2 ^ S - 3 ^ A) * (15 * 10 ^ 55 * S ^ 14) := by
  have hAS := CollatzAnalytic.exponent_lt A S hlt
  have hpos := CollatzAnalytic.linear_form_pos A S hlt
  have hb := CollatzAnalytic.linear_form_kappa14_tight_small S A hS hAS.le
  rw [abs_of_pos hpos] at hb
  have hb' : (1 : ℝ) ≤ ((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) *
      ((15 * 10 ^ 55 * S ^ 14 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
    exact hb
  exact CollatzAnalytic.nat_bound_of_linear_form A S (15 * 10 ^ 55 * S ^ 14) hlt hb'

private lemma onesTotal_shift_periodic {S : ℕ} (w : ℕ → Bool)
    (hw_per : ∀ k, w (k + S) = w k) (k₀ : ℕ) :
    onesTotal S (fun j => w (k₀ + j)) = onesTotal S w := by
  have h1 : onesTotal (k₀ + S) w = onesTotal k₀ w + onesTotal S (fun j => w (j + k₀)) :=
    onesTotal_append_fn k₀ S w
  have h2 : onesTotal (k₀ + S) w = onesTotal S w + onesTotal k₀ (fun j => w (j + S)) := by
    rw [Nat.add_comm k₀ S]
    exact onesTotal_append_fn S k₀ w
  have hper_congr : onesTotal k₀ (fun j => w (j + S)) = onesTotal k₀ w :=
    onesTotal_congr_fn fun j _ => hw_per j
  have hcomm_congr : onesTotal S (fun j => w (j + k₀)) = onesTotal S (fun j => w (k₀ + j)) :=
    onesTotal_congr_fn fun j _ => by rw [Nat.add_comm]
  rw [hper_congr] at h2
  rw [hcomm_congr] at h1
  omega

/-- **Unrestricted Cycle State Bound (Functional Form):**
without any spread or subshift assumption, every element `x k` of an `S`-periodic Collatz cycle
(`1 ≤ S`, `3^A < 2^S`) obeys `2^A * x k < 3^A * (15 * 10^55 * S^14 + 1)`. -/
-- [Manuscript: Section 4, Subshift-Free Stern–Brocot Vise (subsec:subshift-free)]
theorem unrestricted_cycle_state_bound_fn (S : ℕ) (hS : 1 ≤ S) (w : ℕ → Bool)
    (hw_per : ∀ k, w (k + S) = w k)
    (hratio : 3 ^ onesTotal S w < 2 ^ S)
    (x : ℕ → ℕ) (hx_per : ∀ k, x (k + S) = x k)
    (hstep : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) (k : ℕ) :
    2 ^ onesTotal S w * x k < 3 ^ onesTotal S w * (15 * 10 ^ 55 * S ^ 14 + 1) := by
  set A := onesTotal S w
  have hAS : A < S := CollatzAnalytic.exponent_lt A S hratio
  have hblk := collatz_block_eq_wordC S (fun j => w (k + j)) (fun j => x (k + j))
    (fun j _ => by
      rw [show k + (j + 1) = k + j + 1 by ring]
      exact hstep (k + j))
  simp only [Nat.add_zero] at hblk
  have hxk_eq : x (k + S) = x k := hx_per k
  have hones_eq : onesTotal S (fun j => w (k + j)) = A := onesTotal_shift_periodic w hw_per k
  rw [hxk_eq, hones_eq] at hblk
  have hDx : (2 ^ S - 3 ^ A) * x k = wordC S (fun j => w (k + j)) := by
    have hblk_z : (2 : ℤ) ^ S * (x k : ℤ) =
        (3 : ℤ) ^ A * (x k : ℤ) + (wordC S (fun j => w (k + j)) : ℤ) := by
      exact_mod_cast hblk
    have hdz : ((2 ^ S - 3 ^ A : ℕ) : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ A := by
      rw [Nat.cast_sub hratio.le]; push_cast; rfl
    have hz : ((2 ^ S - 3 ^ A : ℕ) : ℤ) * (x k : ℤ) = (wordC S (fun j => w (k + j)) : ℤ) := by
      rw [hdz]; linarith
    exact_mod_cast hz
  have hwc := wordC_add_two_pow_le_two_pow_sub_ones_mul_three_pow' S (fun j => w (k + j))
  rw [hones_eq] at hwc
  have h2S_eq : 2 ^ A * 2 ^ (S - A) = 2 ^ S := by
    rw [← Nat.pow_add]; congr 1; omega
  have h2A_pos : 0 < 2 ^ A := Nat.pow_pos (by decide)
  have h2S_pos : 0 < 2 ^ S := Nat.pow_pos (by decide)
  have hmul_strict : 2 ^ A * wordC S (fun j => w (k + j)) < 2 ^ S * 3 ^ A := by
    have h1 : 2 ^ A * (wordC S (fun j => w (k + j)) + 2 ^ S) ≤ 2 ^ A * (2 ^ (S - A) * 3 ^ A) :=
      Nat.mul_le_mul_left _ hwc
    have h2 : 2 ^ A * (2 ^ (S - A) * 3 ^ A) = 2 ^ S * 3 ^ A := by
      rw [← Nat.mul_assoc, h2S_eq]
    have h3 : 0 < 2 ^ A * 2 ^ S := Nat.mul_pos h2A_pos h2S_pos
    nlinarith
  have hgap := three_pow_le_gap_mul_tight hS hratio
  have h2S_le : 2 ^ S ≤ (2 ^ S - 3 ^ A) * (15 * 10 ^ 55 * S ^ 14 + 1) := by
    calc 2 ^ S = (2 ^ S - 3 ^ A) + 3 ^ A := by omega
      _ ≤ (2 ^ S - 3 ^ A) + (2 ^ S - 3 ^ A) * (15 * 10 ^ 55 * S ^ 14) :=
          Nat.add_le_add_left hgap _
      _ = (2 ^ S - 3 ^ A) * (15 * 10 ^ 55 * S ^ 14 + 1) := by ring
  have hprod_lt : (2 ^ S - 3 ^ A) * (2 ^ A * x k) <
      (2 ^ S - 3 ^ A) * (3 ^ A * (15 * 10 ^ 55 * S ^ 14 + 1)) := by
    calc (2 ^ S - 3 ^ A) * (2 ^ A * x k)
        = 2 ^ A * ((2 ^ S - 3 ^ A) * x k) := by ring
      _ = 2 ^ A * wordC S (fun j => w (k + j)) := by rw [hDx]
      _ < 2 ^ S * 3 ^ A := hmul_strict
      _ ≤ (2 ^ S - 3 ^ A) * (15 * 10 ^ 55 * S ^ 14 + 1) * 3 ^ A :=
          Nat.mul_le_mul_right _ h2S_le
      _ = (2 ^ S - 3 ^ A) * (3 ^ A * (15 * 10 ^ 55 * S ^ 14 + 1)) := by ring
  exact Nat.lt_of_mul_lt_mul_left hprod_lt

/-- **Unrestricted Cycle State Bound (`List Bool` Form):**
without any spread or subshift assumption, every element `x k` of a sub-critical `|w|`-periodic
Collatz cycle (`1 ≤ |w|`, `3^|w|₁ < 2^|w|`) satisfies
`2^(onesTotal w.length (wordAt w)) * x k < 3^(onesTotal w.length (wordAt w)) * (15 * 10^55 * |w|^14 + 1)`. -/
-- [Manuscript: Section 4, Subshift-Free Stern–Brocot Vise (subsec:subshift-free)]
theorem unrestricted_cycle_state_bound (w : List Bool) (hw_pos : 1 ≤ w.length)
    (hratio : 3 ^ shortcutOnes w < 2 ^ w.length)
    (x : ℕ → ℕ) (hx_per : ∀ k, x (k + w.length) = x k)
    (hstep : ∀ k, IsCollatzStep (wordAt w (k % w.length)) (x k) (x (k + 1))) (k : ℕ) :
    2 ^ onesTotal w.length (wordAt w) * x k <
      3 ^ onesTotal w.length (wordAt w) * (15 * 10 ^ 55 * w.length ^ 14 + 1) := by
  let wf : ℕ → Bool := fun j => wordAt w (j % w.length)
  have hwf_per : ∀ j, wf (j + w.length) = wf j := fun j => by
    simp only [wf, Nat.add_mod_right]
  have hones_wf : onesTotal w.length wf = onesTotal w.length (wordAt w) :=
    onesTotal_congr_fn fun j hj => by simp only [wf, Nat.mod_eq_of_lt hj]
  have hratio_wf : 3 ^ onesTotal w.length wf < 2 ^ w.length := by
    rwa [hones_wf, onesTotal_eq_shortcutOnes]
  have hbound := unrestricted_cycle_state_bound_fn w.length hw_pos wf hwf_per hratio_wf
    x hx_per hstep k
  rwa [hones_wf] at hbound

private lemma onesTotal_eq_zero_iff_all_false {t : ℕ} {w : ℕ → Bool} :
    onesTotal t w = 0 ↔ ∀ j < t, w j = false := by
  induction t with
  | zero => simp [onesTotal]
  | succ t ih =>
    rw [onesTotal_succ]
    constructor
    · intro h j hj
      cases hwt : w t
      · simp only [hwt, Bool.false_eq_true, ↓reduceIte, add_zero] at h
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact (ih.mp h) j hlt
        · exact hwt
      · simp only [hwt, ↓reduceIte] at h
        omega
    · intro h
      have ht : w t = false := h t (Nat.lt_succ_self t)
      simp only [ht, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ih.mpr fun j hj => h j (Nat.lt_succ_of_lt hj)

private lemma wordC_eq_zero_of_all_false {t : ℕ} {w : ℕ → Bool}
    (h : ∀ j < t, w j = false) : wordC t w = 0 := by
  induction t with
  | zero => simp [wordC]
  | succ t ih =>
    rw [wordC_succ, h t (Nat.lt_succ_self t)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ih fun j hj => h j (Nat.lt_succ_of_lt hj)

/-- **Universal Unrestricted Zero-Run Cap:**
if any cyclic rotation of `w : List Bool` starts at offset `k₀` with `r` consecutive `false`
steps (`∀ j < r, wordAt w ((k₀ + j) % w.length) = false`), then any positive `|w|`-periodic
`IsCollatzStep` trajectory on `w` (`3^|w|₁ < 2^|w|`) forces
`2^r * 2^A < 3^A * (15 * 10^55 * |w|^14 + 1)`. -/
-- [Manuscript: Section 4, Subshift-Free Stern–Brocot Vise (subsec:subshift-free)]
theorem unrestricted_cycle_zero_run_cap (w : List Bool) (hw_pos : 1 ≤ w.length)
    (hratio : 3 ^ shortcutOnes w < 2 ^ w.length)
    (x : ℕ → ℕ) (hx_pos : ∀ k, 1 ≤ x k) (hx_per : ∀ k, x (k + w.length) = x k)
    (hstep : ∀ k, IsCollatzStep (wordAt w (k % w.length)) (x k) (x (k + 1)))
    (k₀ r : ℕ) (hzeros : ∀ j < r, wordAt w ((k₀ + j) % w.length) = false) :
    2 ^ r * 2 ^ onesTotal w.length (wordAt w) <
      3 ^ onesTotal w.length (wordAt w) * (15 * 10 ^ 55 * w.length ^ 14 + 1) := by
  have hblk := collatz_block_eq_wordC r (fun j => wordAt w ((k₀ + j) % w.length))
    (fun j => x (k₀ + j)) (fun j _ => by
      rw [show k₀ + (j + 1) = k₀ + j + 1 by ring]
      exact hstep (k₀ + j))
  have ho0 : onesTotal r (fun j => wordAt w ((k₀ + j) % w.length)) = 0 :=
    onesTotal_eq_zero_iff_all_false.mpr hzeros
  have hc0 : wordC r (fun j => wordAt w ((k₀ + j) % w.length)) = 0 :=
    wordC_eq_zero_of_all_false hzeros
  simp only [ho0, hc0, pow_zero, one_mul, add_zero] at hblk
  have h2r_le : 2 ^ r ≤ x k₀ := by
    calc 2 ^ r = 2 ^ r * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ r * x (k₀ + r) := Nat.mul_le_mul_left _ (hx_pos (k₀ + r))
      _ = x k₀ := hblk
  have hstate := unrestricted_cycle_state_bound w hw_pos hratio x hx_per hstep k₀
  have hmul : 2 ^ r * 2 ^ onesTotal w.length (wordAt w) ≤
      2 ^ onesTotal w.length (wordAt w) * x k₀ := by
    rw [Nat.mul_comm (2 ^ r)]
    exact Nat.mul_le_mul_left _ h2r_le
  exact lt_of_le_of_lt hmul hstate

/-! ## 5. Unrestricted Super-Critical & Sub-Critical Stammering Exclusions -/

private lemma rem_subcritical_of_stammer_subcritical (V : ℕ → Bool) (p r : ℕ)
    (Rem : ℕ → Bool) (m : ℕ) (hV_sup : 2 ^ p < 3 ^ onesTotal p V)
    (hratio : 3 ^ (r * onesTotal p V + onesTotal m Rem) < 2 ^ (r * p + m)) :
    3 ^ onesTotal m Rem < 2 ^ m := by
  by_contra hge
  push Not at hge
  have hV_pow : 2 ^ (r * p) ≤ 3 ^ (r * onesTotal p V) := by
    rw [Nat.mul_comm r p, Nat.mul_comm r (onesTotal p V), Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left hV_sup.le r
  have hprod : 2 ^ (r * p + m) ≤ 3 ^ (r * onesTotal p V + onesTotal m Rem) := by
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul hV_pow hge
  omega

/-- **Unrestricted Super-Critical Stammering Determinant Negativity:**
for any super-critical `V` (`1 ≤ p`, `2^p < 3^onesTotal p V`), any `r : ℕ`, and any unstructured
remainder `Rem` of length `m` satisfying `3^(r * q + a) < 2^(r * p + m)`, `stammerDet V p Rem m < 0`. -/
-- [Manuscript: Section 4, Subshift-Free Stern–Brocot Vise (subsec:subshift-free)]
theorem unrestricted_supercritical_stammerDet_neg (V : ℕ → Bool) (p r : ℕ)
    (Rem : ℕ → Bool) (m : ℕ) (hp : 1 ≤ p) (hV_sup : 2 ^ p < 3 ^ onesTotal p V)
    (hratio : 3 ^ (r * onesTotal p V + onesTotal m Rem) < 2 ^ (r * p + m)) :
    stammerDet V p Rem m < 0 := by
  have hRem_sub : 3 ^ onesTotal m Rem < 2 ^ m :=
    rem_subcritical_of_stammer_subcritical V p r Rem m hV_sup hratio
  have hV_one : 1 ≤ onesTotal p V := by
    by_contra h0
    have hq0 : onesTotal p V = 0 := by omega
    rw [hq0, pow_zero] at hV_sup
    have h2p : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega) 2
    omega
  have hCV_pos : (0 : ℤ) < (wordC p V : ℤ) := by
    exact_mod_cast wordC_pos_of_onesTotal_pos p V hV_one
  have hDV_neg : (2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V < 0 := by
    have hz : (2 : ℤ) ^ p < (3 : ℤ) ^ onesTotal p V := by exact_mod_cast hV_sup
    linarith
  have hDRem_pos : (0 : ℤ) < (2 : ℤ) ^ m - (3 : ℤ) ^ onesTotal m Rem := by
    have hz : (3 : ℤ) ^ onesTotal m Rem < (2 : ℤ) ^ m := by exact_mod_cast hRem_sub
    linarith
  have ht1 : ((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) * (wordC m Rem : ℤ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hDV_neg.le (Nat.cast_nonneg _)
  have ht2 : 0 < ((2 : ℤ) ^ m - (3 : ℤ) ^ onesTotal m Rem) * (wordC p V : ℤ) :=
    mul_pos hDRem_pos hCV_pos
  unfold stammerDet
  linarith

/-- **Unrestricted Super-Critical Stammering Determinant Magnitude Bound:**
for any super-critical `V` (`1 ≤ p`, `2^p < 3^q`), any `r : ℕ`, and any unstructured remainder
`Rem` of length `m` (`a = onesTotal m Rem`, `3^(r*q + a) < 2^(r*p + m)`),
`2^a * (stammerDet V p Rem m).natAbs < 2^m * ((3^q - 2^p) * 3^a + 2^a * wordC p V)`. -/
-- [Manuscript: Section 4, Subshift-Free Stern–Brocot Vise (subsec:subshift-free)]
theorem unrestricted_supercritical_stammerDet_natAbs_lt (V : ℕ → Bool) (p r : ℕ)
    (Rem : ℕ → Bool) (m : ℕ) (hp : 1 ≤ p) (hV_sup : 2 ^ p < 3 ^ onesTotal p V)
    (hratio : 3 ^ (r * onesTotal p V + onesTotal m Rem) < 2 ^ (r * p + m)) :
    2 ^ onesTotal m Rem * (stammerDet V p Rem m).natAbs <
      2 ^ m * ((3 ^ onesTotal p V - 2 ^ p) * 3 ^ onesTotal m Rem +
        2 ^ onesTotal m Rem * wordC p V) := by
  set q := onesTotal p V
  set a := onesTotal m Rem
  have hneg := unrestricted_supercritical_stammerDet_neg V p r Rem m hp hV_sup hratio
  have hRem_sub : 3 ^ a < 2 ^ m :=
    rem_subcritical_of_stammer_subcritical V p r Rem m hV_sup hratio
  have ha_le : a ≤ m := onesTotal_le m Rem
  have hdet_eq : ((stammerDet V p Rem m).natAbs : ℤ) =
      (((3 ^ q - 2 ^ p : ℕ) : ℤ) * (wordC m Rem : ℤ) +
        ((2 ^ m - 3 ^ a : ℕ) : ℤ) * (wordC p V : ℤ)) := by
    have habs : ((stammerDet V p Rem m).natAbs : ℤ) = -stammerDet V p Rem m := by
      rw [Int.natCast_natAbs, abs_of_neg hneg]
    rw [habs, Nat.cast_sub hV_sup.le, Nat.cast_sub hRem_sub.le]
    push_cast
    unfold stammerDet
    ring
  have hdet_nat : (stammerDet V p Rem m).natAbs =
      (3 ^ q - 2 ^ p) * wordC m Rem + (2 ^ m - 3 ^ a) * wordC p V := by
    exact_mod_cast hdet_eq
  have hwc := wordC_add_two_pow_le_two_pow_sub_ones_mul_three_pow' m Rem
  have h2m_eq : 2 ^ a * 2 ^ (m - a) = 2 ^ m := by
    rw [← Nat.pow_add]; congr 1; omega
  have h2a_pos : 0 < 2 ^ a := Nat.pow_pos (by decide)
  have h2m_pos : 0 < 2 ^ m := Nat.pow_pos (by decide)
  have hRem_strict : 2 ^ a * wordC m Rem < 2 ^ m * 3 ^ a := by
    have h1 : 2 ^ a * (wordC m Rem + 2 ^ m) ≤ 2 ^ a * (2 ^ (m - a) * 3 ^ a) :=
      Nat.mul_le_mul_left _ hwc
    have h2 : 2 ^ a * (2 ^ (m - a) * 3 ^ a) = 2 ^ m * 3 ^ a := by
      rw [← Nat.mul_assoc, h2m_eq]
    have h3 : 0 < 2 ^ a * 2 ^ m := Nat.mul_pos h2a_pos h2m_pos
    nlinarith
  have hterm1 : 2 ^ a * ((3 ^ q - 2 ^ p) * wordC m Rem) < (3 ^ q - 2 ^ p) * (2 ^ m * 3 ^ a) := by
    have hpos : 0 < 3 ^ q - 2 ^ p := Nat.sub_pos_of_lt hV_sup
    calc 2 ^ a * ((3 ^ q - 2 ^ p) * wordC m Rem)
        = (3 ^ q - 2 ^ p) * (2 ^ a * wordC m Rem) := by ring
      _ < (3 ^ q - 2 ^ p) * (2 ^ m * 3 ^ a) := Nat.mul_lt_mul_of_pos_left hRem_strict hpos
  have hterm2 : 2 ^ a * ((2 ^ m - 3 ^ a) * wordC p V) ≤ 2 ^ a * (2 ^ m * wordC p V) := by
    apply Nat.mul_le_mul_left
    exact Nat.mul_le_mul_right _ (Nat.sub_le (2 ^ m) (3 ^ a))
  calc 2 ^ a * (stammerDet V p Rem m).natAbs
      = 2 ^ a * ((3 ^ q - 2 ^ p) * wordC m Rem) + 2 ^ a * ((2 ^ m - 3 ^ a) * wordC p V) := by
        rw [hdet_nat, Nat.mul_add]
    _ < (3 ^ q - 2 ^ p) * (2 ^ m * 3 ^ a) + 2 ^ a * (2 ^ m * wordC p V) :=
        Nat.add_lt_add_of_lt_of_le hterm1 hterm2
    _ = 2 ^ m * ((3 ^ q - 2 ^ p) * 3 ^ a + 2 ^ a * wordC p V) := by ring

/-- **Unrestricted Super-Critical Stammering Cycle Exclusion:**
for **any** super-critical block `V` (`1 ≤ p`, `2^p < 3^q`), **any** `r : ℕ`, and **any**
unstructured remainder `Rem` of length `m` (`1 ≤ r * p + m`, `3^(r*q + a) < 2^(r*p + m)`),
whenever
`((3^q - 2^p) * 3^a + 2^a * wordC p V) * (15 * 10^55 * (r * p + m)^14 + 1) ≤ 2^(r * p + a)`,
no `(r * p + m)`-periodic `IsCollatzStep` trajectory on **any** parity word `w` matching
`stammerWord V p r Rem` on a cyclic window of length `r * p + m` exists (zero spread and zero
subshift hypotheses). -/
-- [Manuscript: Section 4, Subshift-Free Stern–Brocot Vise (subsec:subshift-free)]
theorem unrestricted_supercritical_stammer_no_cycle
    (V : ℕ → Bool) (p r : ℕ) (Rem : ℕ → Bool) (m offset : ℕ)
    (hp : 1 ≤ p) (hS : 1 ≤ r * p + m)
    (hV_sup : 2 ^ p < 3 ^ onesTotal p V)
    (hratio : 3 ^ (r * onesTotal p V + onesTotal m Rem) < 2 ^ (r * p + m))
    (hcut : ((3 ^ onesTotal p V - 2 ^ p) * 3 ^ onesTotal m Rem +
        2 ^ onesTotal m Rem * wordC p V) * (15 * 10 ^ 55 * (r * p + m) ^ 14 + 1) ≤
      2 ^ (r * p + onesTotal m Rem))
    (x : ℕ → ℕ) (w : ℕ → Bool)
    (hx_per : ∀ k, x (k + (r * p + m)) = x k)
    (hw_match : ∀ k < r * p + m, w (k + offset) = stammerWord V p r Rem k)
    (hstep : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) :
    False := by
  set S := r * p + m
  set W := stammerWord V p r Rem
  set A := onesTotal S W
  have hA_eq : A = r * onesTotal p V + onesTotal m Rem := onesTotal_stammerWord V p r Rem m
  have hratioW : 3 ^ A < 2 ^ S := by rwa [hA_eq]
  have hdet_neg := unrestricted_supercritical_stammerDet_neg V p r Rem m hp hV_sup hratio
  have hdet_ne : stammerDet V p Rem m ≠ 0 := hdet_neg.ne
  have hdet_lt := unrestricted_supercritical_stammerDet_natAbs_lt V p r Rem m hp hV_sup hratio
  have hx_shift_step : ∀ k < S, IsCollatzStep (W k) (x (k + offset)) (x (k + 1 + offset)) := by
    intro k hk
    rw [← hw_match k hk, show k + 1 + offset = k + offset + 1 by ring]
    exact hstep (k + offset)
  have hden_le : 2 ^ S - 3 ^ A ≤ (stammerDet V p Rem m).natAbs := by
    have hblk := collatz_block_eq_wordC S W (fun k => x (k + offset)) hx_shift_step
    have hxS : x (S + offset) = x offset := by
      rw [Nat.add_comm]
      exact hx_per offset
    rw [hxS] at hblk
    simp only [Nat.zero_add] at hblk
    change 2 ^ S * x offset = 3 ^ A * x offset + wordC S W at hblk
    have hdvd : ((2 : ℤ) ^ S - (3 : ℤ) ^ A) ∣ (wordC S W : ℤ) := by
      refine ⟨(x offset : ℤ), ?_⟩
      have hblk_z : (2 : ℤ) ^ S * (x offset : ℤ) =
          (3 : ℤ) ^ A * (x offset : ℤ) + (wordC S W : ℤ) := by
        exact_mod_cast hblk
      linarith
    have hdvd_det := stammer_cycle_den_dvd_det V p r Rem m hS hdvd
    have hcast : ((2 ^ S - 3 ^ A : ℕ) : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ A := by
      rw [Nat.cast_sub hratioW.le]; push_cast; rfl
    have hdvd_z : ((2 ^ S - 3 ^ A : ℕ) : ℤ) ∣ stammerDet V p Rem m := by
      rw [hcast]; exact hdvd_det
    have hdvd_abs : (2 ^ S - 3 ^ A) ∣ (stammerDet V p Rem m).natAbs :=
      Int.natCast_dvd.mp hdvd_z
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hdet_ne) hdvd_abs
  have hgap := three_pow_le_gap_mul_tight hS hratioW
  have h2S_le : 2 ^ S ≤ (stammerDet V p Rem m).natAbs * (15 * 10 ^ 55 * S ^ 14 + 1) := by
    calc 2 ^ S = (2 ^ S - 3 ^ A) + 3 ^ A := by omega
      _ ≤ (2 ^ S - 3 ^ A) + (2 ^ S - 3 ^ A) * (15 * 10 ^ 55 * S ^ 14) :=
          Nat.add_le_add_left hgap _
      _ = (2 ^ S - 3 ^ A) * (15 * 10 ^ 55 * S ^ 14 + 1) := by ring
      _ ≤ (stammerDet V p Rem m).natAbs * (15 * 10 ^ 55 * S ^ 14 + 1) :=
          Nat.mul_le_mul_right _ hden_le
  have hK_pos : 0 < 15 * 10 ^ 55 * S ^ 14 + 1 := by positivity
  have h2aS_lt : 2 ^ onesTotal m Rem * 2 ^ S < 2 ^ onesTotal m Rem * 2 ^ S := by
    calc 2 ^ onesTotal m Rem * 2 ^ S
        ≤ 2 ^ onesTotal m Rem * ((stammerDet V p Rem m).natAbs * (15 * 10 ^ 55 * S ^ 14 + 1)) :=
          Nat.mul_le_mul_left _ h2S_le
      _ = (2 ^ onesTotal m Rem * (stammerDet V p Rem m).natAbs) * (15 * 10 ^ 55 * S ^ 14 + 1) := by
          ring
      _ < (2 ^ m * ((3 ^ onesTotal p V - 2 ^ p) * 3 ^ onesTotal m Rem +
            2 ^ onesTotal m Rem * wordC p V)) * (15 * 10 ^ 55 * S ^ 14 + 1) :=
          Nat.mul_lt_mul_of_pos_right hdet_lt hK_pos
      _ = 2 ^ m * (((3 ^ onesTotal p V - 2 ^ p) * 3 ^ onesTotal m Rem +
            2 ^ onesTotal m Rem * wordC p V) * (15 * 10 ^ 55 * S ^ 14 + 1)) := by ring
      _ ≤ 2 ^ m * 2 ^ (r * p + onesTotal m Rem) := Nat.mul_le_mul_left _ hcut
      _ = 2 ^ onesTotal m Rem * 2 ^ S := by
          rw [show S = r * p + m by rfl, pow_add, pow_add]; ring
  exact Nat.lt_irrefl _ h2aS_lt

private lemma block_lagarias_shift_iter (V : ℕ → Bool) (p r : ℕ) (x : ℕ → ℕ)
    (hstep : ∀ k < r * p, IsCollatzStep (V (k % p)) (x k) (x (k + 1))) :
    (2 : ℤ) ^ (r * p) *
        (((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) * (x (r * p) : ℤ) - (wordC p V : ℤ)) =
      (3 : ℤ) ^ (r * onesTotal p V) *
        (((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) * (x 0 : ℤ) - (wordC p V : ℤ)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep_r : ∀ k < r * p, IsCollatzStep (V (k % p)) (x k) (x (k + 1)) :=
      fun k hk => hstep k (by nlinarith)
    have ih_r := ih hstep_r
    have hstep_last : ∀ k < p, IsCollatzStep (V k) (x (r * p + k)) (x (r * p + k + 1)) := by
      intro k hk
      have hlt : r * p + k < (r + 1) * p := by nlinarith
      have hs := hstep (r * p + k) hlt
      have hmod : (r * p + k) % p = k := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
      rwa [hmod] at hs
    have hblk := block_lagarias_shift_eq_fn V p (fun k => x (r * p + k))
      (fun k hk => by
        rw [show r * p + (k + 1) = r * p + k + 1 by ring]
        exact hstep_last k hk)
    simp only [Nat.add_zero] at hblk
    rw [show r * p + p = (r + 1) * p by ring] at hblk
    rw [show (r + 1) * p = r * p + p by ring,
      show (r + 1) * onesTotal p V = r * onesTotal p V + onesTotal p V by ring,
      pow_add, pow_add]
    calc (2 : ℤ) ^ (r * p) * (2 : ℤ) ^ p *
          (((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) * (x (r * p + p) : ℤ) - (wordC p V : ℤ))
        = (2 : ℤ) ^ (r * p) * ((2 : ℤ) ^ p *
            (((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) * (x ((r + 1) * p) : ℤ) -
              (wordC p V : ℤ))) := by rw [show r * p + p = (r + 1) * p by ring]; ring
      _ = (2 : ℤ) ^ (r * p) * ((3 : ℤ) ^ onesTotal p V *
            (((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) * (x (r * p) : ℤ) -
              (wordC p V : ℤ))) := by rw [hblk]
      _ = (3 : ℤ) ^ onesTotal p V * ((2 : ℤ) ^ (r * p) *
            (((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) * (x (r * p) : ℤ) -
              (wordC p V : ℤ))) := by ring
      _ = (3 : ℤ) ^ onesTotal p V * ((3 : ℤ) ^ (r * onesTotal p V) *
            (((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) * (x 0 : ℤ) - (wordC p V : ℤ))) := by
          rw [ih_r]
      _ = (3 : ℤ) ^ (r * onesTotal p V) * (3 : ℤ) ^ onesTotal p V *
            (((2 : ℤ) ^ p - (3 : ℤ) ^ onesTotal p V) * (x 0 : ℤ) - (wordC p V : ℤ)) := by ring

/-- **Unrestricted Sub-Critical Stammering Cycle Exclusion:**
for **any** sub-critical block `V : ℕ → Bool` (`1 ≤ p`, `3^q < 2^p`) that is either non-ghost
(`(2^p - 3^q) ∤ wordC p V`) or all-`false` (`q = 0`), if any cyclic shift of an `S`-periodic
positive Collatz cycle (`1 ≤ S`, `3^A < 2^S`) begins with `r` copies of `V` (`∀ k < r * p, w (offset + k) = V (k % p)`),
then `2^(r * p) * 2^A < ((2^p - 3^q) * 3^A + 2^A * wordC p V) * (15 * 10^55 * S^14 + 1)`. -/
-- [Manuscript: Section 4, Subshift-Free Stern–Brocot Vise (subsec:subshift-free)]
theorem unrestricted_subcritical_stammer_no_cycle
    (V : ℕ → Bool) (p r S offset : ℕ)
    (hp : 1 ≤ p) (hS : 1 ≤ S)
    (hV_sub : 3 ^ onesTotal p V < 2 ^ p)
    (hnd_or_zero : ¬ ((2 ^ p - 3 ^ onesTotal p V) ∣ wordC p V) ∨ onesTotal p V = 0)
    (w : ℕ → Bool) (hw_per : ∀ k, w (k + S) = w k)
    (hratio : 3 ^ onesTotal S w < 2 ^ S)
    (hw_match : ∀ k < r * p, w (offset + k) = V (k % p))
    (x : ℕ → ℕ) (hx_pos : ∀ k, 1 ≤ x k) (hx_per : ∀ k, x (k + S) = x k)
    (hstep : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) :
    2 ^ (r * p) * 2 ^ onesTotal S w <
      ((2 ^ p - 3 ^ onesTotal p V) * 3 ^ onesTotal S w + 2 ^ onesTotal S w * wordC p V) *
        (15 * 10 ^ 55 * S ^ 14 + 1) := by
  set q := onesTotal p V
  set A := onesTotal S w
  have hshift_step : ∀ k < r * p,
      IsCollatzStep (V (k % p)) (x (offset + k)) (x (offset + k + 1)) := by
    intro k hk
    rw [← hw_match k hk]
    exact hstep (offset + k)
  have hiter := block_lagarias_shift_iter V p r (fun k => x (offset + k))
    (fun k hk => by
      rw [show offset + (k + 1) = offset + k + 1 by ring]
      exact hshift_step k hk)
  simp only [Nat.add_zero] at hiter
  set L : ℤ := ((2 : ℤ) ^ p - (3 : ℤ) ^ q) * (x offset : ℤ) - (wordC p V : ℤ)
  have hL_ne : L ≠ 0 := by
    intro hL0
    have hD_cast : ((2 ^ p - 3 ^ q : ℕ) : ℤ) = (2 : ℤ) ^ p - (3 : ℤ) ^ q := by
      rw [Nat.cast_sub hV_sub.le]; push_cast; rfl
    have heq : (2 ^ p - 3 ^ q) * x offset = wordC p V := by
      have hz : ((2 ^ p - 3 ^ q : ℕ) : ℤ) * (x offset : ℤ) = (wordC p V : ℤ) := by
        rw [hD_cast]; dsimp only [L] at hL0; linarith
      exact_mod_cast hz
    rcases hnd_or_zero with hnd | hq0
    · exact hnd ⟨x offset, heq.symm⟩
    · have hfalse : ∀ j < p, V j = false := onesTotal_eq_zero_iff_all_false.mp hq0
      have hc0 : wordC p V = 0 := wordC_eq_zero_of_all_false hfalse
      have h2p : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega) 2
      have hx_ge : 1 ≤ x offset := hx_pos offset
      have hD_ge : 1 ≤ 2 ^ p - 3 ^ q := by rw [hq0, pow_zero]; omega
      have hmul_ge : 1 ≤ (2 ^ p - 3 ^ q) * x offset := Nat.mul_pos hD_ge hx_ge
      omega
  have hdvd : (2 : ℤ) ^ (r * p) ∣ (3 : ℤ) ^ (r * q) * L := by
    rw [← hiter]
    exact dvd_mul_right _ _
  have hdiv2 : (2 : ℤ) ^ (r * p) ∣ L :=
    (isCoprime_two_pow_three_pow (r * p) (r * q)).dvd_of_dvd_mul_left hdvd
  have hdvd_abs : 2 ^ (r * p) ∣ L.natAbs := by
    have hcast : (((2 ^ (r * p) : ℕ) : ℤ)) ∣ L := by push_cast; exact hdiv2
    exact Int.natCast_dvd.mp hcast
  have h2rp_le : 2 ^ (r * p) ≤ L.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hL_ne) hdvd_abs
  have hL_abs_le : L.natAbs ≤ (2 ^ p - 3 ^ q) * x offset + wordC p V := by
    have hD_cast : ((2 ^ p - 3 ^ q : ℕ) : ℤ) = (2 : ℤ) ^ p - (3 : ℤ) ^ q := by
      rw [Nat.cast_sub hV_sub.le]; push_cast; rfl
    have hpos1 : (0 : ℤ) ≤ ((2 ^ p - 3 ^ q : ℕ) : ℤ) * (x offset : ℤ) :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hpos2 : (0 : ℤ) ≤ (wordC p V : ℤ) := Nat.cast_nonneg _
    have habs_le : |L| ≤ ((2 ^ p - 3 ^ q : ℕ) : ℤ) * (x offset : ℤ) + (wordC p V : ℤ) := by
      rw [hD_cast]
      rw [hD_cast] at hpos1
      exact abs_le.mpr ⟨by dsimp only [L]; linarith, by dsimp only [L]; linarith⟩
    have hz : ((L.natAbs : ℕ) : ℤ) ≤ (((2 ^ p - 3 ^ q) * x offset + wordC p V : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      push_cast at habs_le ⊢
      exact habs_le
    exact_mod_cast hz
  have hstate := unrestricted_cycle_state_bound_fn S hS w hw_per hratio x hx_per hstep offset
  have hD_pos : 0 < 2 ^ p - 3 ^ q := Nat.sub_pos_of_lt hV_sub
  have hmul_state : (2 ^ p - 3 ^ q) * (2 ^ A * x offset) <
      (2 ^ p - 3 ^ q) * (3 ^ A * (15 * 10 ^ 55 * S ^ 14 + 1)) :=
    Nat.mul_lt_mul_of_pos_left hstate hD_pos
  have hmul_tail : 2 ^ A * wordC p V ≤ 2 ^ A * wordC p V * (15 * 10 ^ 55 * S ^ 14 + 1) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  calc 2 ^ (r * p) * 2 ^ A
      ≤ ((2 ^ p - 3 ^ q) * x offset + wordC p V) * 2 ^ A :=
        Nat.mul_le_mul_right _ (le_trans h2rp_le hL_abs_le)
    _ = (2 ^ p - 3 ^ q) * (2 ^ A * x offset) + 2 ^ A * wordC p V := by ring
    _ < (2 ^ p - 3 ^ q) * (3 ^ A * (15 * 10 ^ 55 * S ^ 14 + 1)) +
          2 ^ A * wordC p V * (15 * 10 ^ 55 * S ^ 14 + 1) :=
        Nat.add_lt_add_of_lt_of_le hmul_state hmul_tail
    _ = ((2 ^ p - 3 ^ q) * 3 ^ A + 2 ^ A * wordC p V) * (15 * 10 ^ 55 * S ^ 14 + 1) := by ring

/-! ## 6. Explicit `> 2^27` Non-Vacuity & `sparseGhostWord400` (`110^{398}`) Witnesses -/

/-- Sparse ghost parity word `110^{398}` at period `S = 400`, `A = 2` (`k = 0, 1` odd). -/
def sparseGhostWord400 (k : ℕ) : Bool := decide (k < 2)

private lemma sparseGhostWord400_wordC_ge_two :
    ∀ n : ℕ, 2 ≤ n → wordC n sparseGhostWord400 = 5 := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hn with h2 | hlt
    · have hn1 : n = 1 := by omega
      subst hn1
      decide
    · rw [wordC_succ]
      have hf : sparseGhostWord400 n = false := by
        simp only [sparseGhostWord400, decide_eq_false_iff_not]; omega
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact ih (by omega)

private lemma sparseGhostWord400_wordC : wordC 400 sparseGhostWord400 = 5 :=
  sparseGhostWord400_wordC_ge_two 400 (by decide)

private def sparseGhostList400 : List Bool := [true, true] ++ List.replicate 398 false

private lemma shortcutOnes_replicate_false (n : ℕ) :
    shortcutOnes (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    simp only [shortcutOnes, Bool.false_eq_true, ↓reduceIte, zero_add]
    exact ih

private lemma wordAt_replicate_false (n i : ℕ) :
    wordAt (List.replicate n false) i = false := by
  induction n generalizing i with
  | zero => simp [wordAt]
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private lemma sparseGhostList400_specs :
    sparseGhostList400.length = 400 ∧ shortcutOnes sparseGhostList400 = 2 ∧
      (∀ j < 400, wordAt sparseGhostList400 j = sparseGhostWord400 j) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [sparseGhostList400]
    rw [List.length_append, List.length_replicate]
    decide
  · dsimp only [sparseGhostList400]
    rw [shortcutOnes_append, shortcutOnes_replicate_false]
    decide
  · intro j hj
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j =>
        have hge : [true, true].length ≤ j + 2 := by simp
        dsimp only [sparseGhostList400]
        rw [wordAt_append_ge hge, wordAt_replicate_false]
        unfold sparseGhostWord400
        simp

/-- **Non-Vacuity & `sparseGhostWord400` (`110^{398}` at `S = 400`) Witness Suite:**
1. `sparseGhostWord400` (`110^{398}`) has `D = 2^400 - 3^2 > 2^27`, fails `D ∣ 5`, and exceeds the
   `unrestricted_cycle_zero_run_cap` (`r = 398` zeros, `3^2 * (15 * 10^55 * 400^14 + 1) < 2^398 * 2^2`),
   so no `400`-periodic positive Collatz cycle realises it.
2. Non-subshift witness `w_non := c485List ++ c1054List ++ [false]` (`S = 1540, A = 971`) has
   `2^27 < cycleDen w_non` and is excluded for strict spread `< 4` by
   `c485_c1054_subshift_free_spread_four_no_cycle`.
3. Non-vacuous super-critical stammering (`p = 2, q = 2, r = 170, m = 250, S = 590`) and
   sub-critical stammering (`p = 5, q = 2, r = 120, m = 10, S = 610`) witnesses above `2^27`. -/
-- [Manuscript: Section 4, Subshift-Free Stern–Brocot Vise (subsec:subshift-free)]
theorem subshift_free_vise_nonvacuity_witnesses :
    (2 ^ 27 < 2 ^ 400 - 3 ^ 2 ∧
      ¬ ((2 ^ 400 - 3 ^ 2) ∣ wordC 400 sparseGhostWord400) ∧
      3 ^ 2 * (15 * 10 ^ 55 * 400 ^ 14 + 1) < 2 ^ 398 * 2 ^ 2 ∧
      (∀ x : ℕ → ℕ, (∀ k, x (k + 400) = x k) →
        (∀ k, IsCollatzStep (sparseGhostWord400 (k % 400)) (x k) (x (k + 1))) → False)) ∧
    (let w_non := c485List ++ c1054List ++ [false];
      w_non.length = 1540 ∧ shortcutOnes w_non = 971 ∧
      3 ^ 971 < 2 ^ 1540 ∧ 2 ^ 27 < cycleDen w_non ∧
      (∀ x : ℕ → ℕ, (∀ k, x (k + w_non.length) = x k) →
        (∀ k, IsCollatzStep (wordAt w_non (k % w_non.length)) (x k) (x (k + 1))) →
        ∀ x_min, (∀ k, x_min ≤ x k) → (∀ k, x k < 4 * x_min) → False)) ∧
    (2 ^ 27 < 2 ^ (170 * 2 + 250) - 3 ^ (170 * 2) ∧
      ((3 ^ 2 - 2 ^ 2) * 3 ^ 0 + 2 ^ 0 * 5) * (15 * 10 ^ 55 * (170 * 2 + 250) ^ 14 + 1) ≤
        2 ^ (170 * 2 + 0)) ∧
    (2 ^ 27 < 2 ^ (120 * 5 + 10) - 3 ^ (120 * 2) ∧
      ((2 ^ 5 - 3 ^ 2) * 3 ^ (120 * 2) + 2 ^ (120 * 2) * 5) *
        (15 * 10 ^ 55 * (120 * 5 + 10) ^ 14 + 1) ≤ 2 ^ (120 * 5) * 2 ^ (120 * 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hwc : wordC 400 sparseGhostWord400 = 5 := sparseGhostWord400_wordC
    have hD_gt : 2 ^ 27 < 2 ^ 400 - 3 ^ 2 := by
      set_option exponentiation.threshold 512 in norm_num
    have hD_gt5 : 5 < 2 ^ 400 - 3 ^ 2 := by
      have h5 : 5 < 2 ^ 27 := by decide
      exact lt_trans h5 hD_gt
    have hnd : ¬ ((2 ^ 400 - 3 ^ 2) ∣ wordC 400 sparseGhostWord400) := by
      rw [hwc]
      intro hdvd
      have hle := Nat.le_of_dvd (by decide) hdvd
      omega
    have hcap : 3 ^ 2 * (15 * 10 ^ 55 * 400 ^ 14 + 1) < 2 ^ 398 * 2 ^ 2 := by
      set_option exponentiation.threshold 512 in norm_num
    refine ⟨hD_gt, hnd, hcap, ?_⟩
    intro x hx_per hstep
    have hsp := sparseGhostList400_specs
    have hL_len : sparseGhostList400.length = 400 := hsp.1
    have hL_ones : shortcutOnes sparseGhostList400 = 2 := hsp.2.1
    have hL_wat : ∀ j < 400, wordAt sparseGhostList400 j = sparseGhostWord400 j := hsp.2.2
    have hstepL : ∀ k, IsCollatzStep (wordAt sparseGhostList400 (k % sparseGhostList400.length))
        (x k) (x (k + 1)) := by
      intro k
      rw [hL_len, hL_wat (k % 400) (Nat.mod_lt _ (by decide))]
      exact hstep k
    have hx_pos : ∀ k, 1 ≤ x k := periodic_collatz_pos_of_ones_pos sparseGhostList400
      (by rw [hL_ones]; decide) x hstepL
    have hzeros : ∀ j < 398, wordAt sparseGhostList400 ((2 + j) % sparseGhostList400.length) = false := by
      intro j hj
      rw [hL_len]
      have hlt : 2 + j < 400 := by omega
      rw [Nat.mod_eq_of_lt hlt, hL_wat (2 + j) hlt]
      simp only [sparseGhostWord400, decide_eq_false_iff_not]
      omega
    have hratioL : 3 ^ shortcutOnes sparseGhostList400 < 2 ^ sparseGhostList400.length := by
      rw [hL_len, hL_ones]
      set_option exponentiation.threshold 512 in norm_num
    have hzr := unrestricted_cycle_zero_run_cap sparseGhostList400 (by rw [hL_len]; decide)
      hratioL x hx_pos (by simpa [hL_len] using hx_per) hstepL 2 398 hzeros
    have honesL : onesTotal sparseGhostList400.length (wordAt sparseGhostList400) = 2 := by
      rw [onesTotal_eq_shortcutOnes, hL_ones]
    rw [hL_len] at honesL
    rw [hL_len, honesL] at hzr
    exact absurd (lt_trans hzr hcap) (lt_irrefl _)
  · set w_non := c485List ++ c1054List ++ [false]
    have hs := c485_c84_fast_specs
    have h1054 := c1054List_specs_aux
    have h485_ones : shortcutOnes c485List = 306 := (fastOnesDrift_fst c485List).symm.trans hs.2.1
    have h1054_ones : shortcutOnes c1054List = 665 := (fastOnesDrift_fst c1054List).symm.trans h1054.2
    have hlen : w_non.length = 1540 := by
      dsimp only [w_non]
      rw [List.length_append, List.length_append, hs.1, h1054.1]
      decide
    have hones : shortcutOnes w_non = 971 := by
      dsimp only [w_non]
      rw [shortcutOnes_append, shortcutOnes_append, h485_ones, h1054_ones]
      decide
    have hw1539 := c485_c84_async_floor_gt_two_pow_71.2.2
    have hpow971 : 3 ^ 971 < 2 ^ 1540 := by
      have h1 : 3 ^ 971 < 2 ^ 1539 := hw1539.2.2.2.1
      have h2 : 2 ^ 1539 ≤ 2 ^ 1540 := by
        set_option exponentiation.threshold 2048 in
        exact Nat.pow_le_pow_right (by decide) (by decide)
      exact lt_of_lt_of_le h1 h2
    have hpow_diff : 2 ^ 27 < 2 ^ 1540 - 3 ^ 971 := by
      have h1 : 2 ^ 27 < cycleDen (asyncBlocksWord c485List c84List [false, false, false, true]) :=
        hw1539.2.2.2.2
      unfold cycleDen at h1
      rw [hw1539.1, hw1539.2.1] at h1
      have h2 : 2 ^ 1539 ≤ 2 ^ 1540 := by
        set_option exponentiation.threshold 2048 in
        exact Nat.pow_le_pow_right (by decide) (by decide)
      omega
    have hden_gt : 2 ^ 27 < cycleDen w_non := by
      unfold cycleDen
      rw [hlen, hones]
      exact hpow_diff
    refine ⟨hlen, hones, hpow971, hden_gt, ?_⟩
    intro x hx_per hstep x_min hmin hspread
    have hwin : ∃ r, (rotateWordLeft r w_non).take (485 + 1054) = c485List ++ c1054List := by
      refine ⟨0, ?_⟩
      dsimp only [w_non, rotateWordLeft]
      have hlen_pre : (c485List ++ c1054List).length = 485 + 1054 := by
        rw [List.length_append, hs.1, h1054.1]
      rw [← hlen_pre, List.take_left]
    have hones_pos : 1 ≤ shortcutOnes w_non := by rw [hones]; decide
    have hratio_w : 3 ^ shortcutOnes w_non < 2 ^ w_non.length := by
      rw [hlen, hones]; exact hpow971
    have hS_le : w_non.length ≤ 2 ^ 57 := by rw [hlen]; norm_num
    set_option maxRecDepth 8192 in
    exact c485_c1054_subshift_free_spread_four_no_cycle w_non
      hones_pos hratio_w hS_le hwin x hx_per hstep x_min hmin hspread
  · set_option exponentiation.threshold 1024 in
    exact ⟨by norm_num, by norm_num⟩
  · set_option exponentiation.threshold 1024 in
    exact ⟨by norm_num, by norm_num⟩

end CollatzAnalytic.SubshiftFreeSubwordVise

#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.local_block_lagarias_shift_eq
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.local_block_lagarias_div_three
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.local_block_lagarias_div_two_pow
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.subshift_free_lower_sternBrocot_junction_abs_floor
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.subshift_free_lower_sternBrocot_junction_floor
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.c27_c19_subshift_free_junction_floor
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.c485_c84_subshift_free_junction_floor
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.subshift_free_bounded_spread_sternBrocot_no_cycle_tight
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.subshift_free_bounded_spread_sternBrocot_no_cycle
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.c485_c1054_subshift_free_spread_four_no_cycle
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.wordC_add_two_pow_le_two_pow_sub_ones_mul_three_pow'
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.unrestricted_cycle_state_bound_fn
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.unrestricted_cycle_state_bound
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.unrestricted_cycle_zero_run_cap
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.unrestricted_supercritical_stammerDet_neg
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.unrestricted_supercritical_stammerDet_natAbs_lt
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.unrestricted_supercritical_stammer_no_cycle
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.unrestricted_subcritical_stammer_no_cycle
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.subshift_free_vise_nonvacuity_witnesses
