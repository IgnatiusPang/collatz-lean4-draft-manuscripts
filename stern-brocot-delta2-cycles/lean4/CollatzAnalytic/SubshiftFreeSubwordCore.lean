/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.DiophantineCycleBounds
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

lemma block_lagarias_shift_eq_fn (V : ℕ → Bool) (p : ℕ) (x : ℕ → ℕ)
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

lemma isCoprime_two_pow_three_pow (a b : ℕ) :
    IsCoprime ((2 : ℤ) ^ a) ((3 : ℤ) ^ b) := by
  have hnat : Nat.Coprime (2 ^ a) (3 ^ b) := Nat.Coprime.pow a b (by decide)
  exact hnat.isCoprime

/-- **Local `3^|U|₁` Divisibility at Block Exit:** `3^|U|₁ ∣ (D_U * x_|U| - d_U)`. -/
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

theorem c1054List_specs_aux :
    c1054List.length = 1054 ∧ (fastOnesDrift c1054List).1 = 665 := by
  set_option maxRecDepth 8192 in decide

/-- **Subshift-Free `(c485List, c1054List)` Strict-Spread-`< 4` Exclusion up to `S ≤ 2^57`:**
every positive `|w|`-periodic `IsCollatzStep` trajectory on **any** parity word `w : List Bool`
(no `{c485List, c1054List}^*` subshift assumption!) with `1 ≤ shortcutOnes w`,
`3^|w|₁ < 2^|w|`, `|w| ≤ 2^57`, strict spread `< 4` (`∀ k, x k < 4 * x_min`), and containing
`c485List ++ c1054List` as a contiguous cyclic window anywhere along its orbit is impossible. -/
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


end CollatzAnalytic.SubshiftFreeSubwordVise
