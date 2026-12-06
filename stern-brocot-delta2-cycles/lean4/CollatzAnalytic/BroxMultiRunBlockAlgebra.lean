/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.SubshiftFreeSubwordVise
import CollatzAnalytic.ParameterizedDiophantineTower
import CollatzAnalytic.CycleWordFoundations

/-!
# Trajectory-Local Multi-Run Valley Divisibility & Renormalised Brox Cascade (`C01`)

Unifies multi-run `{2, 3}`-smooth Stern–Brocot valley divisibility along arbitrary `U^a ++ V^b`
trajectory windows (zero periodicity or subshift assumptions) with the effective Padé/Rhin
two-logarithm ceiling (`TwoLogMeasureSharp`, `κ = 14`), establishing:

1. **Multi-Run `{2, 3}`-Smooth Valley Divisibility (`multirun_smooth_det_valley_divisibility`):**
   Along any integer trajectory executing `U^a ++ V^b` (`1 ≤ a`, `1 ≤ b`), at the `U^a → V^b` valley
   `y := x (a * |U|)`, setting `L := (2^|U| - 3^|U|₁) * y - d_U` and
   `absR := (3^|V|₁ - 2^|V|) * y + d_V`:
   `2^(min (b*|V|) α) * 3^(a*|U|₁) ∣ L` and `2^(b*|V|) * 3^(min (a*|U|₁) β) ∣ absR`
   whenever `listStammerDet U V = ± 2^α * 3^β`.
   Specialised to any `IsLowerSternBrocotPair U V` (`multirun_lower_sternBrocot_valley_bounds`),
   this yields both `2^(|V|-1) * 3^(a*|U|₁) + d_U ≤ D_U * y` and `2^(b*|V|) * 3^|U|₁ ≤ absR`.
2. **Problem II Stopping-Time Switch Bound (`nonperiodic_level0_stopping_time_circuit_lower_bound`):**
   Every non-periodic Collatz trajectory starting at `x₀ ≥ 1` and staying `≥ x₀` across `m`
   Level-0 `[1^b, 0^a]` circuits executes total length
   `S ≤ 2 * m * (log 3 / log 2)^(m - 1) * log₂ (x₀ + 1)`.
3. **Unconditional Effective Brox (`brox2000`) Cycle Theorem (`effective_brox_level0_cycle_bound`):**
   Axiom-free, ineffective-Subspace-free Level-0 bound
   `S * log 2 ≤ 2 * m * (log 3 / log 2)^(m - 1) * log (5 * 10^55 * S^15 + 1)`.
4. **Universal Level-`n` Stern–Brocot Renormalised Brox Cascade (`renormalized_sternBrocot_brox_cycle_bound`):**
   Excludes cycles in `{U, V}^*` as `S → ∞` with `m_{U,V}(w) < c_n * log S` for every lower
   Stern–Brocot convergent pair `(U, V)` (`mech01_011`, `c27_c19`, `c485_c84`), plus explicit
   `> 2^27` non-vacuity witnesses (`renormalized_brox_nonvacuity_witness`).
-/

namespace CollatzAnalytic.RenormalizedBroxCascade

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.SynchronousBlockSubshiftClosure
open CollatzAnalytic.AsyncSmoothDetFloor
open CollatzAnalytic.DiophantineCycleBounds
open CollatzAnalytic.ParameterizedDiophantineTower
open CollatzAnalytic.SubshiftFreeSubwordVise
open CollatzAnalytic.AffineSternBrocotCocycle
open CollatzAnalytic.CycleWordFoundations

export CollatzAnalytic.CycleWordFoundations (repeatBlock)

/-! ## 1. Multi-Run Block Algebra & `{2, 3}`-Smooth Valley Divisibility -/

theorem shortcutOnes_pos_imp_drift_pos :
    ∀ w : List Bool, 1 ≤ shortcutOnes w → 1 ≤ shortcutWordDrift w
  | [], h => by simp [shortcutOnes] at h
  | false :: bs, h => by
    simp only [shortcutOnes, Bool.false_eq_true, ↓reduceIte, zero_add] at h
    have ih := shortcutOnes_pos_imp_drift_pos bs h
    simp only [shortcutWordDrift]
    omega
  | true :: bs, _ => by
    simp only [shortcutWordDrift]
    have hpow : 1 ≤ 3 ^ shortcutOnes bs := Nat.one_le_pow _ _ (by decide)
    omega

private theorem pow_isCoprime_two_three (a b : ℕ) :
    IsCoprime ((2 : ℤ) ^ a) ((3 : ℤ) ^ b) :=
  (Nat.Coprime.pow a b (by decide)).isCoprime

private theorem two_pow_sub_three_pow_mod_three_z {S A : ℕ} (hA : 1 ≤ A) :
    ((2 : ℤ) ^ S - (3 : ℤ) ^ A) % 3 ≠ 0 := by
  obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
  have h3 : ((3 : ℤ) ^ (A' + 1)) % 3 = 0 := by rw [pow_succ']; omega
  have h2 : ((2 : ℤ) ^ S) % 3 = 1 ∨ ((2 : ℤ) ^ S) % 3 = 2 := by
    induction S with
    | zero => norm_num
    | succ s ih =>
      rw [pow_succ']
      rcases ih with h | h <;> omega
  omega

private theorem isCoprime_three_pow_sub_of_ones_pos {S A m : ℕ} (hA : 1 ≤ A) :
    IsCoprime ((3 : ℤ) ^ m) ((2 : ℤ) ^ S - (3 : ℤ) ^ A) := by
  have hmod := two_pow_sub_three_pow_mod_three_z (S := S) hA
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ A
  have hbase : IsCoprime (3 : ℤ) D := by
    rcases show D % 3 = 1 ∨ D % 3 = 2 by omega with h1 | h2
    · exact ⟨-(D / 3), 1, by omega⟩
    · exact ⟨-(2 * (D / 3) + 1), 2, by omega⟩
  exact hbase.pow_left

private theorem isCoprime_two_pow_sub_of_len_pos {S A m : ℕ} (hS : 1 ≤ S) :
    IsCoprime ((2 : ℤ) ^ m) ((2 : ℤ) ^ S - (3 : ℤ) ^ A) := by
  have hmod := two_pow_sub_three_pow_int_odd (A := A) hS
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ A
  have hbase : IsCoprime (2 : ℤ) D := ⟨-(D / 2), 1, by omega⟩
  exact hbase.pow_left

theorem list_block_step_eq (B : List Bool) (x : ℕ → ℕ)
    (hstep : ∀ k < B.length, IsCollatzStep (wordAt B k) (x k) (x (k + 1))) :
    (2 : ℤ) ^ B.length * (x B.length : ℤ) =
      (3 : ℤ) ^ shortcutOnes B * (x 0 : ℤ) + (shortcutWordDrift B : ℤ) := by
  have h := collatz_block_eq_wordC B.length (wordAt B) x hstep
  rw [onesTotal_eq_shortcutOnes B, wordC_eq_shortcutWordDrift B] at h
  exact_mod_cast h

/-- **Multi-Run Lagarias Shift Identity:** along any `n`-fold repetition `repeatBlock U n`
executed by `x` (without periodicity assumptions),
`2^(n*|U|) * (D_U * x (n*|U|) - d_U) = 3^(n*|U|₁) * (D_U * x 0 - d_U)`. -/
theorem repeatBlock_lagarias_shift_eq (U : List Bool) (n : ℕ) (x : ℕ → ℕ)
    (hstep : ∀ k < (repeatBlock U n).length,
      IsCollatzStep (wordAt (repeatBlock U n) k) (x k) (x (k + 1))) :
    (2 : ℤ) ^ (n * U.length) *
        (((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x (n * U.length) : ℤ) -
          (shortcutWordDrift U : ℤ)) =
      (3 : ℤ) ^ (n * shortcutOnes U) *
        (((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x 0 : ℤ) -
          (shortcutWordDrift U : ℤ)) := by
  induction n generalizing x with
  | zero =>
    simp
  | succ n ih =>
    have hrep_len : (repeatBlock U (n + 1)).length = U.length + (repeatBlock U n).length := by
      simp only [repeatBlock, List.length_append]
    have hhead : ∀ k < U.length, IsCollatzStep (wordAt U k) (x k) (x (k + 1)) := by
      intro k hk
      have hk' : k < (repeatBlock U (n + 1)).length := by omega
      have hs := hstep k hk'
      change IsCollatzStep (wordAt (U ++ repeatBlock U n) k) (x k) (x (k + 1)) at hs
      rwa [wordAt_append_lt hk] at hs
    have htail : ∀ k < (repeatBlock U n).length,
        IsCollatzStep (wordAt (repeatBlock U n) k) (x (U.length + k)) (x (U.length + k + 1)) := by
      intro k hk
      have hk' : U.length + k < (repeatBlock U (n + 1)).length := by omega
      have hs := hstep (U.length + k) hk'
      change IsCollatzStep (wordAt (U ++ repeatBlock U n) (U.length + k))
        (x (U.length + k)) (x (U.length + k + 1)) at hs
      rw [wordAt_append_ge (Nat.le_add_right U.length k),
        Nat.add_sub_cancel_left] at hs
      exact hs
    have h1 := local_block_lagarias_shift_eq U x hhead
    have h2 := ih (fun k => x (U.length + k)) (fun k hk => by
      rw [show U.length + (k + 1) = U.length + k + 1 by ring]
      exact htail k hk)
    rw [Nat.add_zero] at h2
    rw [show U.length + n * U.length = (n + 1) * U.length by ring] at h2
    set DU : ℤ := (2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U
    set dU : ℤ := (shortcutWordDrift U : ℤ)
    calc (2 : ℤ) ^ ((n + 1) * U.length) * (DU * (x ((n + 1) * U.length) : ℤ) - dU)
        = (2 : ℤ) ^ U.length * ((2 : ℤ) ^ (n * U.length) * (DU * (x ((n + 1) * U.length) : ℤ) - dU)) := by
            rw [Nat.succ_mul, Nat.add_comm (n * U.length), pow_add]; ring
      _ = (2 : ℤ) ^ U.length * ((3 : ℤ) ^ (n * shortcutOnes U) * (DU * (x U.length : ℤ) - dU)) := by
            rw [h2]
      _ = (3 : ℤ) ^ (n * shortcutOnes U) * ((2 : ℤ) ^ U.length * (DU * (x U.length : ℤ) - dU)) := by ring
      _ = (3 : ℤ) ^ (n * shortcutOnes U) * ((3 : ℤ) ^ shortcutOnes U * (DU * (x 0 : ℤ) - dU)) := by
            rw [h1]
      _ = (3 : ℤ) ^ ((n + 1) * shortcutOnes U) * (DU * (x 0 : ℤ) - dU) := by
            rw [Nat.succ_mul, pow_add]; ring

private theorem repeatBlock_lagarias_div_three (U : List Bool) (n : ℕ) (x : ℕ → ℕ)
    (hstep : ∀ k < (repeatBlock U n).length,
      IsCollatzStep (wordAt (repeatBlock U n) k) (x k) (x (k + 1))) :
    (3 : ℤ) ^ (n * shortcutOnes U) ∣
      (((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x (n * U.length) : ℤ) -
        (shortcutWordDrift U : ℤ)) := by
  have hshift := repeatBlock_lagarias_shift_eq U n x hstep
  have hdvd : (3 : ℤ) ^ (n * shortcutOnes U) ∣
      (2 : ℤ) ^ (n * U.length) *
        (((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x (n * U.length) : ℤ) -
          (shortcutWordDrift U : ℤ)) := by
    rw [hshift]; exact dvd_mul_right _ _
  exact (pow_isCoprime_two_three (n * U.length) (n * shortcutOnes U)).symm.dvd_of_dvd_mul_left hdvd

theorem repeatBlock_lagarias_div_two_pow (U : List Bool) (n : ℕ) (x : ℕ → ℕ)
    (hstep : ∀ k < (repeatBlock U n).length,
      IsCollatzStep (wordAt (repeatBlock U n) k) (x k) (x (k + 1))) :
    (2 : ℤ) ^ (n * U.length) ∣
      (((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x 0 : ℤ) -
        (shortcutWordDrift U : ℤ)) := by
  have hshift := repeatBlock_lagarias_shift_eq U n x hstep
  have hdvd : (2 : ℤ) ^ (n * U.length) ∣
      (3 : ℤ) ^ (n * shortcutOnes U) *
        (((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x 0 : ℤ) -
          (shortcutWordDrift U : ℤ)) := by
    rw [← hshift]; exact dvd_mul_right _ _
  exact (pow_isCoprime_two_three (n * U.length) (n * shortcutOnes U)).dvd_of_dvd_mul_left hdvd

/-- **Trajectory-Local Multi-Run `{2, 3}`-Smooth Valley Divisibility:**
for **any** generator pair `(U, V)` with `1 ≤ |U|`, `1 ≤ |V|`, `1 ≤ |V|₁`, `2^|V| < 3^|V|₁`,
and `listStammerDet U V = ± 2^α * 3^β`, along **any** integer trajectory `x` executing
`repeatBlock U a ++ repeatBlock V b` (`1 ≤ a`, `1 ≤ b`), at valley `y := x (a * |U|)`:
setting `L := (2^|U| - 3^|U|₁) * y - d_U` and `absR := (3^|V|₁ - 2^|V|) * y + d_V`:
1. `0 < absR`;
2. `2^(min (b*|V|) α) * 3^(a*|U|₁) ∣ L`;
3. `2^(b*|V|) * 3^(min (a*|U|₁) β) ∣ absR` (and `≤ absR`);
4. whenever `α < b * |V|`, `L ≠ 0` and `2^α * 3^(a*|U|₁) ≤ L.natAbs`. -/
theorem multirun_smooth_det_valley_divisibility
    (U V : List Bool) (α β a b : ℕ)
    (_hU_len : 1 ≤ U.length) (hV_len : 1 ≤ V.length) (hV_ones : 1 ≤ shortcutOnes V)
    (hV_sup : 2 ^ V.length < 3 ^ shortcutOnes V)
    (hsmooth : listStammerDet U V = (2 : ℤ) ^ α * (3 : ℤ) ^ β ∨
      listStammerDet U V = -((2 : ℤ) ^ α * (3 : ℤ) ^ β))
    (_ha : 1 ≤ a) (_hb : 1 ≤ b)
    (x : ℕ → ℕ)
    (hstep : ∀ k < (repeatBlock U a ++ repeatBlock V b).length,
      IsCollatzStep (wordAt (repeatBlock U a ++ repeatBlock V b) k) (x k) (x (k + 1))) :
    let y := x (a * U.length)
    let L : ℤ := ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (y : ℤ) -
      (shortcutWordDrift U : ℤ)
    let absR : ℕ := (3 ^ shortcutOnes V - 2 ^ V.length) * y + shortcutWordDrift V
    0 < absR ∧
    (2 : ℤ) ^ (min (b * V.length) α) * (3 : ℤ) ^ (a * shortcutOnes U) ∣ L ∧
    2 ^ (b * V.length) * 3 ^ (min (a * shortcutOnes U) β) ∣ absR ∧
    2 ^ (b * V.length) * 3 ^ (min (a * shortcutOnes U) β) ≤ absR ∧
    (α < b * V.length → L ≠ 0 ∧ 2 ^ α * 3 ^ (a * shortcutOnes U) ≤ L.natAbs) := by
  have hUa_len : (repeatBlock U a).length = a * U.length := repeatBlock_length U a
  have hVb_len : (repeatBlock V b).length = b * V.length := repeatBlock_length V b
  have hUa_step : ∀ k < (repeatBlock U a).length,
      IsCollatzStep (wordAt (repeatBlock U a) k) (x k) (x (k + 1)) := by
    intro k hk
    have hk' : k < (repeatBlock U a ++ repeatBlock V b).length := by
      rw [List.length_append]; omega
    have hs := hstep k hk'
    rwa [wordAt_append_lt hk] at hs
  have hVb_step : ∀ k < (repeatBlock V b).length,
      IsCollatzStep (wordAt (repeatBlock V b) k) (x (k + a * U.length))
        (x (k + a * U.length + 1)) := by
    intro k hk
    have hk' : a * U.length + k < (repeatBlock U a ++ repeatBlock V b).length := by
      rw [List.length_append, hUa_len]; omega
    have hs := hstep (a * U.length + k) hk'
    rw [wordAt_append_ge (by omega : (repeatBlock U a).length ≤ a * U.length + k),
      hUa_len, Nat.add_sub_cancel_left] at hs
    simpa [Nat.add_comm k (a * U.length), Nat.add_assoc] using hs
  have hdiv3_L : (3 : ℤ) ^ (a * shortcutOnes U) ∣
      (((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x (a * U.length) : ℤ) -
        (shortcutWordDrift U : ℤ)) :=
    repeatBlock_lagarias_div_three U a x hUa_step
  have hdiv2_R : (2 : ℤ) ^ (b * V.length) ∣
      (((2 : ℤ) ^ V.length - (3 : ℤ) ^ shortcutOnes V) * (x (a * U.length) : ℤ) -
        (shortcutWordDrift V : ℤ)) := by
    have h := repeatBlock_lagarias_div_two_pow V b (fun k => x (k + a * U.length))
      (fun k hk => by
        rw [show k + 1 + a * U.length = k + a * U.length + 1 by ring]
        exact hVb_step k hk)
    simpa only [Nat.zero_add] using h
  set y := x (a * U.length)
  set DU : ℤ := (2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U
  set DV : ℤ := (2 : ℤ) ^ V.length - (3 : ℤ) ^ shortcutOnes V
  set L : ℤ := DU * (y : ℤ) - (shortcutWordDrift U : ℤ)
  set R : ℤ := DV * (y : ℤ) - (shortcutWordDrift V : ℤ)
  set absR : ℕ := (3 ^ shortcutOnes V - 2 ^ V.length) * y + shortcutWordDrift V
  have hdV_pos : 1 ≤ shortcutWordDrift V := shortcutOnes_pos_imp_drift_pos V hV_ones
  have habsR_pos : 0 < absR := by
    dsimp only [absR]; omega
  have habsR_eq_negR : (absR : ℤ) = -R := by
    have hV_cast : ((3 ^ shortcutOnes V - 2 ^ V.length : ℕ) : ℤ) =
        (3 : ℤ) ^ shortcutOnes V - (2 : ℤ) ^ V.length := by
      rw [Nat.cast_sub hV_sup.le]; push_cast; rfl
    dsimp only [absR, R, DV]
    push_cast [hV_cast]
    ring
  have hdiv2_absR : (2 : ℤ) ^ (b * V.length) ∣ (absR : ℤ) := by
    rw [habsR_eq_negR]; exact dvd_neg.mpr hdiv2_R
  have hdet_rel : DV * L + DU * (absR : ℤ) = listStammerDet U V := by
    rw [habsR_eq_negR]
    dsimp only [listStammerDet, DV, DU, L, R]
    ring
  set m2 := min (b * V.length) α
  set m3 := min (a * shortcutOnes U) β
  have hdvd_det2 : (2 : ℤ) ^ m2 ∣ listStammerDet U V := by
    have h2m : (2 : ℤ) ^ m2 ∣ (2 : ℤ) ^ α := pow_dvd_pow 2 (min_le_right _ _)
    have hmul : (2 : ℤ) ^ m2 ∣ (2 : ℤ) ^ α * (3 : ℤ) ^ β := dvd_mul_of_dvd_left h2m _
    rcases hsmooth with hp | hn
    · rw [hp]; exact hmul
    · rw [hn]; exact dvd_neg.mpr hmul
  have hdiv2_absR_m2 : (2 : ℤ) ^ m2 ∣ (absR : ℤ) :=
    dvd_trans (pow_dvd_pow 2 (min_le_left _ _)) hdiv2_absR
  have hdiv2_DVL : (2 : ℤ) ^ m2 ∣ DV * L := by
    have heq : DV * L = listStammerDet U V - DU * (absR : ℤ) := by linarith
    rw [heq]
    exact dvd_sub hdvd_det2 (dvd_mul_of_dvd_right hdiv2_absR_m2 DU)
  have hdiv2_L : (2 : ℤ) ^ m2 ∣ L :=
    (isCoprime_two_pow_sub_of_len_pos (A := shortcutOnes V) hV_len).dvd_of_dvd_mul_left hdiv2_DVL
  have hdiv_L : (2 : ℤ) ^ m2 * (3 : ℤ) ^ (a * shortcutOnes U) ∣ L :=
    (pow_isCoprime_two_three m2 (a * shortcutOnes U)).mul_dvd hdiv2_L hdiv3_L
  have hdiv3_absR : (3 : ℤ) ^ m3 ∣ (absR : ℤ) := by
    by_cases hm3 : m3 = 0
    · rw [hm3, pow_zero]; exact one_dvd _
    · have haU_pos : 1 ≤ a * shortcutOnes U := by omega
      have hU_ones_pos : 1 ≤ shortcutOnes U := by
        by_contra h0
        have h0' : shortcutOnes U = 0 := by omega
        rw [h0', mul_zero] at haU_pos; omega
      have hdvd_det3 : (3 : ℤ) ^ m3 ∣ listStammerDet U V := by
        have h3m : (3 : ℤ) ^ m3 ∣ (3 : ℤ) ^ β := pow_dvd_pow 3 (min_le_right _ _)
        have hmul : (3 : ℤ) ^ m3 ∣ (2 : ℤ) ^ α * (3 : ℤ) ^ β := dvd_mul_of_dvd_right h3m _
        rcases hsmooth with hp | hn
        · rw [hp]; exact hmul
        · rw [hn]; exact dvd_neg.mpr hmul
      have hdiv3_L_m3 : (3 : ℤ) ^ m3 ∣ L :=
        dvd_trans (pow_dvd_pow 3 (min_le_left _ _)) hdiv3_L
      have hdiv3_DUabsR : (3 : ℤ) ^ m3 ∣ DU * (absR : ℤ) := by
        have heq : DU * (absR : ℤ) = listStammerDet U V - DV * L := by linarith
        rw [heq]
        exact dvd_sub hdvd_det3 (dvd_mul_of_dvd_right hdiv3_L_m3 DV)
      exact (isCoprime_three_pow_sub_of_ones_pos (S := U.length) hU_ones_pos).dvd_of_dvd_mul_left hdiv3_DUabsR
  have hdiv_absRZ : (2 : ℤ) ^ (b * V.length) * (3 : ℤ) ^ m3 ∣ (absR : ℤ) :=
    (pow_isCoprime_two_three (b * V.length) m3).mul_dvd hdiv2_absR hdiv3_absR
  have hdiv_absR : 2 ^ (b * V.length) * 3 ^ m3 ∣ absR := by
    have hcast : ((2 ^ (b * V.length) * 3 ^ m3 : ℕ) : ℤ) ∣ (absR : ℤ) := by
      push_cast; exact hdiv_absRZ
    exact Int.natCast_dvd.mp hcast
  have hle_absR : 2 ^ (b * V.length) * 3 ^ m3 ≤ absR := Nat.le_of_dvd habsR_pos hdiv_absR
  refine ⟨habsR_pos, hdiv_L, hdiv_absR, hle_absR, ?_⟩
  intro hlt_α
  have hm2_eq : m2 = α := Nat.min_eq_right hlt_α.le
  have hL_ne : L ≠ 0 := by
    intro hL0
    rw [hL0, mul_zero, zero_add] at hdet_rel
    have hdet_abs : (DU * (absR : ℤ)).natAbs = (listStammerDet U V).natAbs :=
      congrArg Int.natAbs hdet_rel
    have hdet_nat : (listStammerDet U V).natAbs = 2 ^ α * 3 ^ β := by
      rcases hsmooth with hp | hn
      · rw [hp]; exact Int.natAbs_natCast _
      · rw [hn, Int.natAbs_neg]; exact Int.natAbs_natCast _
    have hdvd2_det : 2 ^ (b * V.length) ∣ 2 ^ α * 3 ^ β := by
      rw [← hdet_nat, ← hdet_abs, Int.natAbs_mul]
      have hnat2 : 2 ^ (b * V.length) ∣ absR := by
        exact_mod_cast hdiv2_absR
      exact dvd_mul_of_dvd_right (by simpa [Int.natAbs_natCast] using hnat2) _
    have hcop : Nat.Coprime (2 ^ (b * V.length)) (3 ^ β) := Nat.Coprime.pow _ _ (by decide)
    have h2_dvd : 2 ^ (b * V.length) ∣ 2 ^ α := hcop.dvd_of_dvd_mul_right hdvd2_det
    have h2_le : 2 ^ (b * V.length) ≤ 2 ^ α := Nat.le_of_dvd (Nat.pow_pos (by decide)) h2_dvd
    have h_bad : b * V.length ≤ α := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2_le
    omega
  have hdvd_Lα : (2 : ℤ) ^ α * (3 : ℤ) ^ (a * shortcutOnes U) ∣ L := by
    rwa [← hm2_eq]
  have hcast : ((2 ^ α * 3 ^ (a * shortcutOnes U) : ℕ) : ℤ) ∣ L := by
    push_cast; exact hdvd_Lα
  have hdvd_absL : 2 ^ α * 3 ^ (a * shortcutOnes U) ∣ L.natAbs := Int.natCast_dvd.mp hcast
  exact ⟨hL_ne, Nat.le_of_dvd (Int.natAbs_pos.mpr hL_ne) hdvd_absL⟩

/-- **Multi-Run Lower Stern–Brocot Valley Floor & Peak-Exit Bound:**
for **any** lower Stern–Brocot pair `(U, V)` (`1 ≤ |U|₁`, `1 ≤ |V|₁`, `3^|U|₁ < 2^|U|`,
`2^|V| < 3^|V|₁`, `d_U < 2^(|V|-1) * 3^|U|₁`), along **any** trajectory `x` executing
`repeatBlock U a ++ repeatBlock V b` (`1 ≤ a`, `1 ≤ b`), at valley `y := x (a * |U|)`:
- `2^(|V| - 1) * 3^(a * |U|₁) + d_U ≤ (2^|U| - 3^|U|₁) * y`,
- `d_U ≤ (2^|U| - 3^|U|₁) * y`, and
- `2^(b * |V|) * 3^|U|₁ ≤ (3^|V|₁ - 2^|V|) * y + d_V`. -/
theorem multirun_lower_sternBrocot_valley_bounds
    (U V : List Bool) (hsb : IsLowerSternBrocotPair U V)
    (hU_ones : 1 ≤ shortcutOnes U) (hV_ones : 1 ≤ shortcutOnes V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length)
    (hV_sup : 2 ^ V.length < 3 ^ shortcutOnes V)
    (hdrift_lt : shortcutWordDrift U < 2 ^ (V.length - 1) * 3 ^ shortcutOnes U)
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (x : ℕ → ℕ)
    (hstep : ∀ k < (repeatBlock U a ++ repeatBlock V b).length,
      IsCollatzStep (wordAt (repeatBlock U a ++ repeatBlock V b) k) (x k) (x (k + 1))) :
    let y := x (a * U.length)
    2 ^ (V.length - 1) * 3 ^ (a * shortcutOnes U) + shortcutWordDrift U ≤
      (2 ^ U.length - 3 ^ shortcutOnes U) * y ∧
    shortcutWordDrift U ≤ (2 ^ U.length - 3 ^ shortcutOnes U) * y ∧
    2 ^ (b * V.length) * 3 ^ shortcutOnes U ≤
      (3 ^ shortcutOnes V - 2 ^ V.length) * y + shortcutWordDrift V := by
  have hU_len : 1 ≤ U.length := le_trans hU_ones (shortcutOnes_le_length U)
  have hV_len : 1 ≤ V.length := le_trans hV_ones (shortcutOnes_le_length V)
  have hdet := lowerSternBrocotPair_stammerDet hsb
  have hmult := multirun_smooth_det_valley_divisibility U V (V.length - 1) (shortcutOnes U) a b
    hU_len hV_len hV_ones hV_sup (Or.inl hdet) ha hb x hstep
  have hα_lt : V.length - 1 < b * V.length := by
    have hmul : V.length ≤ b * V.length := by
      calc V.length = 1 * V.length := (Nat.one_mul _).symm
        _ ≤ b * V.length := Nat.mul_le_mul_right _ hb
    omega
  have hm3_eq : min (a * shortcutOnes U) (shortcutOnes U) = shortcutOnes U :=
    Nat.min_eq_right (Nat.le_mul_of_pos_left _ ha)
  have hR_bound : 2 ^ (b * V.length) * 3 ^ shortcutOnes U ≤
      (3 ^ shortcutOnes V - 2 ^ V.length) * x (a * U.length) + shortcutWordDrift V := by
    have h1 := hmult.2.2.2.1
    rwa [hm3_eq] at h1
  obtain ⟨hL_ne, hL_floor⟩ := hmult.2.2.2.2 hα_lt
  set y := x (a * U.length)
  set L : ℤ := ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (y : ℤ) -
    (shortcutWordDrift U : ℤ)
  have hDU_pos : (0 : ℤ) ≤ (2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U := by
    have h : (3 : ℤ) ^ shortcutOnes U < (2 : ℤ) ^ U.length := by exact_mod_cast hU_sub
    linarith
  have hL_nn : 0 ≤ L := by
    by_contra hneg
    push Not at hneg
    have habs : (L.natAbs : ℤ) = -L := by
      rw [Int.natCast_natAbs, abs_of_neg hneg]
    have hmul_nn : 0 ≤ ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (y : ℤ) :=
      mul_nonneg hDU_pos (Nat.cast_nonneg _)
    have hL_abs_le : L.natAbs ≤ shortcutWordDrift U := by
      have h1 : (L.natAbs : ℤ) ≤ (shortcutWordDrift U : ℤ) := by linarith
      exact_mod_cast h1
    have h3_mono : 3 ^ shortcutOnes U ≤ 3 ^ (a * shortcutOnes U) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ ha)
    have h23_le : 2 ^ (V.length - 1) * 3 ^ shortcutOnes U ≤
        2 ^ (V.length - 1) * 3 ^ (a * shortcutOnes U) :=
      Nat.mul_le_mul_left _ h3_mono
    omega
  have hL_eq : (L.natAbs : ℤ) = L := Int.natAbs_of_nonneg hL_nn
  have hsub_cast : ((2 ^ U.length - 3 ^ shortcutOnes U : ℕ) : ℤ) =
      (2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U := by
    rw [Nat.cast_sub hU_sub.le]; push_cast; rfl
  have hz : ((2 ^ (V.length - 1) * 3 ^ (a * shortcutOnes U) + shortcutWordDrift U : ℕ) : ℤ) ≤
      (((2 ^ U.length - 3 ^ shortcutOnes U) * y : ℕ) : ℤ) := by
    have h1 : ((2 ^ (V.length - 1) * 3 ^ (a * shortcutOnes U) : ℕ) : ℤ) ≤ L := by
      rw [← hL_eq]; exact_mod_cast hL_floor
    push_cast at h1 ⊢
    rw [hsub_cast]
    dsimp only [L] at h1
    linarith
  have hfl : 2 ^ (V.length - 1) * 3 ^ (a * shortcutOnes U) + shortcutWordDrift U ≤
      (2 ^ U.length - 3 ^ shortcutOnes U) * y := by exact_mod_cast hz
  exact ⟨hfl, le_trans (Nat.le_add_left _ _) hfl, hR_bound⟩


end CollatzAnalytic.RenormalizedBroxCascade
