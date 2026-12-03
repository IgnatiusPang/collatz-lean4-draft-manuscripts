/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.SubshiftFreeSubwordVise
import CollatzAnalytic.ParameterizedDiophantineTower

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

/-! ## 1. Multi-Run Block Algebra & `{2, 3}`-Smooth Valley Divisibility -/

/-- Concatenate `n` copies of a parity block `B : List Bool`. -/
def repeatBlock (B : List Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => B ++ repeatBlock B n

private theorem repeatBlock_length (B : List Bool) (n : ℕ) :
    (repeatBlock B n).length = n * B.length := by
  induction n with
  | zero => simp [repeatBlock]
  | succ n ih =>
    simp only [repeatBlock, List.length_append, ih, Nat.succ_mul, Nat.add_comm B.length]

private theorem repeatBlock_shortcutOnes (B : List Bool) (n : ℕ) :
    shortcutOnes (repeatBlock B n) = n * shortcutOnes B := by
  induction n with
  | zero => simp [repeatBlock, shortcutOnes]
  | succ n ih =>
    simp only [repeatBlock, shortcutOnes_append, ih, Nat.succ_mul, Nat.add_comm (shortcutOnes B)]

private theorem repeatBlock_succ_right (B : List Bool) (n : ℕ) :
    repeatBlock B (n + 1) = repeatBlock B n ++ B := by
  induction n with
  | zero => simp [repeatBlock]
  | succ n ih =>
    calc repeatBlock B (n + 2)
        = B ++ repeatBlock B (n + 1) := rfl
      _ = B ++ (repeatBlock B n ++ B) := by rw [ih]
      _ = (B ++ repeatBlock B n) ++ B := (List.append_assoc _ _ _).symm
      _ = repeatBlock B (n + 1) ++ B := rfl

private theorem shortcutOnes_pos_imp_drift_pos :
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

private theorem two_pow_sub_three_pow_odd_z {S A : ℕ} (hS : 1 ≤ S) :
    ((2 : ℤ) ^ S - (3 : ℤ) ^ A) % 2 ≠ 0 := by
  obtain ⟨S', rfl⟩ : ∃ S', S = S' + 1 := ⟨S - 1, by omega⟩
  have h2 : ((2 : ℤ) ^ (S' + 1)) % 2 = 0 := by rw [pow_succ']; omega
  have h3 : ((3 : ℤ) ^ A) % 2 = 1 := by
    induction A with
    | zero => norm_num
    | succ a ih => rw [pow_succ']; omega
  omega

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
  have hmod := two_pow_sub_three_pow_odd_z (A := A) hS
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ A
  have hbase : IsCoprime (2 : ℤ) D := ⟨-(D / 2), 1, by omega⟩
  exact hbase.pow_left

private theorem list_block_step_eq (B : List Bool) (x : ℕ → ℕ)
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

private theorem repeatBlock_lagarias_div_two_pow (U : List Bool) (n : ℕ) (x : ℕ → ℕ)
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

/-! ## 2. Circuit Word Decomposition & Trajectory-Local `Real.log` Cascade -/

/-- Concatenate alternating `V^b ++ U^a` circuits into a single shortcut parity word. -/
def circuitWord (U V : List Bool) : List (ℕ × ℕ) → List Bool
  | [] => []
  | (b, a) :: rest => repeatBlock V b ++ repeatBlock U a ++ circuitWord U V rest

/-- Step offset of the `r`-th valley (`r = circuits.length` is total word length). -/
def circuitValleyOffset (U V : List Bool) : List (ℕ × ℕ) → ℕ → ℕ
  | _, 0 => 0
  | [], _ + 1 => 0
  | (b, a) :: rest, r + 1 => b * V.length + a * U.length + circuitValleyOffset U V rest r

private theorem circuitWord_append (U V : List Bool) (c₁ c₂ : List (ℕ × ℕ)) :
    circuitWord U V (c₁ ++ c₂) = circuitWord U V c₁ ++ circuitWord U V c₂ := by
  induction c₁ with
  | nil => simp [circuitWord]
  | cons p rest ih =>
    rcases p with ⟨b, a⟩
    simp only [List.cons_append, circuitWord, ih, List.append_assoc]

private theorem circuitWord_length (U V : List Bool) (circuits : List (ℕ × ℕ)) :
    (circuitWord U V circuits).length =
      (circuits.map fun p => p.1 * V.length + p.2 * U.length).sum := by
  induction circuits with
  | nil => simp [circuitWord]
  | cons p rest ih =>
    rcases p with ⟨b, a⟩
    simp only [circuitWord, List.length_append, repeatBlock_length, ih, List.map_cons,
      List.sum_cons, Nat.add_assoc]

private theorem circuitWord_shortcutOnes (U V : List Bool) (circuits : List (ℕ × ℕ)) :
    shortcutOnes (circuitWord U V circuits) =
      (circuits.map fun p => p.1 * shortcutOnes V + p.2 * shortcutOnes U).sum := by
  induction circuits with
  | nil => simp [circuitWord, shortcutOnes]
  | cons p rest ih =>
    rcases p with ⟨b, a⟩
    simp only [circuitWord, shortcutOnes_append, repeatBlock_shortcutOnes, ih, List.map_cons,
      List.sum_cons, Nat.add_assoc]

private theorem circuitValleyOffset_le_len (U V : List Bool) (circuits : List (ℕ × ℕ)) (r : ℕ) :
    circuitValleyOffset U V circuits r ≤ (circuitWord U V circuits).length := by
  induction circuits generalizing r with
  | nil => cases r <;> simp [circuitValleyOffset, circuitWord]
  | cons p rest ih =>
    rcases p with ⟨b, a⟩
    cases r with
    | zero => simp [circuitValleyOffset]
    | succ r =>
      have ih' := ih r
      simp only [circuitValleyOffset, circuitWord, List.length_append, repeatBlock_length]
      omega

private theorem circuitValleyOffset_len (U V : List Bool) (circuits : List (ℕ × ℕ)) :
    circuitValleyOffset U V circuits circuits.length = (circuitWord U V circuits).length := by
  induction circuits with
  | nil => simp [circuitValleyOffset, circuitWord]
  | cons p rest ih =>
    rcases p with ⟨b, a⟩
    simp only [List.length_cons, circuitValleyOffset, circuitWord, List.length_append,
      repeatBlock_length, ih, Nat.add_assoc]

private theorem circuitValleyOffset_succ_add {U V : List Bool} {circuits : List (ℕ × ℕ)} {r : ℕ}
    (hr : r < circuits.length) :
    circuitValleyOffset U V circuits (r + 1) =
      circuitValleyOffset U V circuits r +
        ((circuits[r]).1 * V.length + (circuits[r]).2 * U.length) := by
  induction circuits generalizing r with
  | nil => simp at hr
  | cons p rest ih =>
    rcases p with ⟨b, a⟩
    cases r with
    | zero =>
      simp [circuitValleyOffset]
    | succ r =>
      simp only [List.length_cons] at hr
      have ih' := ih (by omega : r < rest.length)
      simp only [circuitValleyOffset, List.getElem_cons_succ]
      omega

private theorem circuitWord_slice_eq {U V : List Bool} :
    ∀ (circuits : List (ℕ × ℕ)) (r : ℕ), r < circuits.length →
      ∃ pref suf : List Bool,
        pref.length = circuitValleyOffset U V circuits r ∧
        circuitWord U V circuits =
          pref ++ (repeatBlock V (circuits[r]!).1 ++ repeatBlock U (circuits[r]!).2) ++ suf := by
  intro circuits
  induction circuits with
  | nil => intro r hr; simp at hr
  | cons p rest ih =>
    rcases p with ⟨b, a⟩
    intro r hr
    cases r with
    | zero =>
      refine ⟨[], circuitWord U V rest, rfl, ?_⟩
      simp [circuitWord, List.append_assoc]
    | succ r =>
      simp only [List.length_cons] at hr
      obtain ⟨pref', suf', hpref', hsplit'⟩ := ih r (by omega)
      refine ⟨repeatBlock V b ++ repeatBlock U a ++ pref', suf', ?_, ?_⟩
      · simp only [circuitValleyOffset, List.length_append, repeatBlock_length, hpref', Nat.add_assoc]
      · simp only [circuitWord, hsplit', List.getElem!_cons_succ, List.append_assoc]

private theorem circuitWord_step_slice {U V : List Bool} (circuits : List (ℕ × ℕ)) (r : ℕ)
    (hr : r < circuits.length) (x : ℕ → ℕ)
    (hstep : ∀ k < (circuitWord U V circuits).length,
      IsCollatzStep (wordAt (circuitWord U V circuits) k) (x k) (x (k + 1))) :
    ∀ k < (repeatBlock V (circuits[r]).1 ++ repeatBlock U (circuits[r]).2).length,
      IsCollatzStep
        (wordAt (repeatBlock V (circuits[r]).1 ++ repeatBlock U (circuits[r]).2) k)
        (x (circuitValleyOffset U V circuits r + k))
        (x (circuitValleyOffset U V circuits r + k + 1)) := by
  obtain ⟨pref, suf, hpref, hsplit⟩ := circuitWord_slice_eq (U := U) (V := V) circuits r hr
  have hget : circuits[r]! = circuits[r] := by simp [hr]
  rw [hget] at hsplit
  intro k hk
  have hlt_tot : circuitValleyOffset U V circuits r + k < (circuitWord U V circuits).length := by
    rw [hsplit, List.length_append, List.length_append, hpref]
    omega
  have hwat : wordAt (circuitWord U V circuits) (circuitValleyOffset U V circuits r + k) =
      wordAt (repeatBlock V (circuits[r]).1 ++ repeatBlock U (circuits[r]).2) k := by
    rw [hsplit, ← hpref, List.append_assoc pref, wordAt_append_ge (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, wordAt_append_lt hk]
  have hs := hstep (circuitValleyOffset U V circuits r + k) hlt_tot
  rwa [hwat] at hs

private theorem repeatBlock_add (B : List Bool) (k d : ℕ) :
    repeatBlock B (k + d) = repeatBlock B k ++ repeatBlock B d := by
  induction d with
  | zero => simp [repeatBlock]
  | succ d ih =>
    rw [← Nat.add_assoc, repeatBlock_succ_right, repeatBlock_succ_right, ih, List.append_assoc]

private theorem repeatBlock_sup_strict_inc (V : List Bool) (_hV_len : 1 ≤ V.length)
    (hV_ones : 1 ≤ shortcutOnes V) (hV_sup : 2 ^ V.length < 3 ^ shortcutOnes V) :
    ∀ k (x : ℕ → ℕ),
      (∀ t < (repeatBlock V k).length,
        IsCollatzStep (wordAt (repeatBlock V k) t) (x t) (x (t + 1))) →
      x 0 ≤ x (k * V.length) := by
  intro k
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hstep
    have hhead : ∀ t < V.length, IsCollatzStep (wordAt V t) (x t) (x (t + 1)) := by
      intro t ht
      have hs := hstep t (by simp only [repeatBlock, List.length_append]; omega)
      change IsCollatzStep (wordAt (V ++ repeatBlock V k) t) (x t) (x (t + 1)) at hs
      rwa [wordAt_append_lt ht] at hs
    have htail : ∀ t < (repeatBlock V k).length,
        IsCollatzStep (wordAt (repeatBlock V k) t) (x (V.length + t)) (x (V.length + t + 1)) := by
      intro t ht
      have hs := hstep (V.length + t) (by simp only [repeatBlock, List.length_append]; omega)
      change IsCollatzStep (wordAt (V ++ repeatBlock V k) (V.length + t))
        (x (V.length + t)) (x (V.length + t + 1)) at hs
      rw [wordAt_append_ge (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hs
      simpa [Nat.add_assoc] using hs
    have h1 := list_block_step_eq V x hhead
    have hd_pos : 1 ≤ shortcutWordDrift V := shortcutOnes_pos_imp_drift_pos V hV_ones
    have hx_inc : x 0 ≤ x V.length := by
      have hV_supZ : (2 : ℤ) ^ V.length < (3 : ℤ) ^ shortcutOnes V := by exact_mod_cast hV_sup
      have h2pos : (0 : ℤ) < (2 : ℤ) ^ V.length := by positivity
      have hmul : (2 : ℤ) ^ V.length * (x 0 : ℤ) ≤ (2 : ℤ) ^ V.length * (x V.length : ℤ) := by
        nlinarith
      exact_mod_cast le_of_mul_le_mul_left hmul h2pos
    have hx_tail := ih (fun t => x (V.length + t)) htail
    rw [show V.length + k * V.length = (k + 1) * V.length by ring] at hx_tail
    exact le_trans hx_inc hx_tail

private theorem repeatBlock_sub_noninc (U : List Bool) (_hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length) :
    ∀ a (x : ℕ → ℕ),
      (∀ t < (repeatBlock U a).length,
        IsCollatzStep (wordAt (repeatBlock U a) t) (x t) (x (t + 1))) →
      (shortcutWordDrift U : ℤ) ≤
        ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x (a * U.length) : ℤ) →
      x (a * U.length) ≤ x 0 := by
  intro a
  induction a with
  | zero => intro x _ _; simp
  | succ a ih =>
    intro x hstep hpos_exit
    have hhead : ∀ t < U.length, IsCollatzStep (wordAt U t) (x t) (x (t + 1)) := by
      intro t ht
      have hs := hstep t (by simp only [repeatBlock, List.length_append]; omega)
      change IsCollatzStep (wordAt (U ++ repeatBlock U a) t) (x t) (x (t + 1)) at hs
      rwa [wordAt_append_lt ht] at hs
    have htail : ∀ t < (repeatBlock U a).length,
        IsCollatzStep (wordAt (repeatBlock U a) t) (x (U.length + t)) (x (U.length + t + 1)) := by
      intro t ht
      have hs := hstep (U.length + t) (by simp only [repeatBlock, List.length_append]; omega)
      change IsCollatzStep (wordAt (U ++ repeatBlock U a) (U.length + t))
        (x (U.length + t)) (x (U.length + t + 1)) at hs
      rw [wordAt_append_ge (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hs
      simpa [Nat.add_assoc] using hs
    have hpos_exit' : (shortcutWordDrift U : ℤ) ≤
        ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x (U.length + a * U.length) : ℤ) := by
      simpa [Nat.succ_mul, Nat.add_comm (a * U.length)] using hpos_exit
    have ih_tail := ih (fun t => x (U.length + t)) htail hpos_exit'
    have hshift_a := repeatBlock_lagarias_shift_eq U a (fun t => x (U.length + t)) (fun t ht => by
      rw [show U.length + (t + 1) = U.length + t + 1 by ring]; exact htail t ht)
    have h0_exit : (shortcutWordDrift U : ℤ) ≤
        ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x U.length : ℤ) := by
      have h2_pos : (0 : ℤ) ≤ (2 : ℤ) ^ (a * U.length) := by positivity
      have h3_pos : (0 : ℤ) < (3 : ℤ) ^ (a * shortcutOnes U) := by positivity
      have hlhs_nn : 0 ≤ (2 : ℤ) ^ (a * U.length) *
          (((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x (U.length + a * U.length) : ℤ) -
            (shortcutWordDrift U : ℤ)) :=
        mul_nonneg h2_pos (by linarith)
      rw [hshift_a, Nat.add_zero] at hlhs_nn
      have hnonneg : 0 ≤ ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x U.length : ℤ) -
          (shortcutWordDrift U : ℤ) := by nlinarith
      linarith
    have h1 := list_block_step_eq U x hhead
    have h1_shift := local_block_lagarias_shift_eq U x hhead
    have h0_entry : (shortcutWordDrift U : ℤ) ≤
        ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x 0 : ℤ) := by
      have h2_pos : (0 : ℤ) ≤ (2 : ℤ) ^ U.length := by positivity
      have h3_pos : (0 : ℤ) < (3 : ℤ) ^ shortcutOnes U := by positivity
      have hlhs_nn : 0 ≤ (2 : ℤ) ^ U.length *
          (((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x U.length : ℤ) -
            (shortcutWordDrift U : ℤ)) := mul_nonneg h2_pos (by linarith)
      rw [h1_shift] at hlhs_nn
      have hnonneg : 0 ≤ ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x 0 : ℤ) -
          (shortcutWordDrift U : ℤ) := by nlinarith
      linarith
    have hx_dec : x U.length ≤ x 0 := by
      have h2pos : (0 : ℤ) < (2 : ℤ) ^ U.length := by positivity
      have hmul : (2 : ℤ) ^ U.length * (x U.length : ℤ) ≤ (2 : ℤ) ^ U.length * (x 0 : ℤ) := by
        linarith
      exact_mod_cast le_of_mul_le_mul_left hmul h2pos
    have hx_tail' : x ((a + 1) * U.length) ≤ x U.length := by
      simpa [Nat.succ_mul, Nat.add_comm (a * U.length)] using ih_tail
    exact le_trans hx_tail' hx_dec

private theorem single_circuit_valley_log_step
    (U V : List Bool) (b a : ℕ)
    (_hb : 1 ≤ b) (hV_len : 1 ≤ V.length) (hV_ones : 1 ≤ shortcutOnes V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length) (hV_sup : 2 ^ V.length < 3 ^ shortcutOnes V)
    (x : ℕ → ℕ)
    (hstep : ∀ k < (repeatBlock V b ++ repeatBlock U a).length,
      IsCollatzStep (wordAt (repeatBlock V b ++ repeatBlock U a) k) (x k) (x (k + 1)))
    (hdescent : shortcutWordDrift U ≤
      (2 ^ U.length - 3 ^ shortcutOnes U) * x (b * V.length + a * U.length)) :
    let W := fun z : ℕ => (3 ^ shortcutOnes V - 2 ^ V.length) * z + shortcutWordDrift V
    let γV := ((shortcutOnes V : ℝ) * Real.log 3) / ((V.length : ℝ) * Real.log 2)
    2 ^ (b * V.length) ≤ W (x 0) ∧
    (b : ℝ) * (V.length : ℝ) * Real.log 2 ≤ Real.log (W (x 0) : ℝ) ∧
    Real.log (W (x (b * V.length + a * U.length)) : ℝ) ≤ γV * Real.log (W (x 0) : ℝ) := by
  have hVb_len : (repeatBlock V b).length = b * V.length := repeatBlock_length V b
  have hUa_len : (repeatBlock U a).length = a * U.length := repeatBlock_length U a
  have hVb_step : ∀ k < (repeatBlock V b).length,
      IsCollatzStep (wordAt (repeatBlock V b) k) (x k) (x (k + 1)) := by
    intro k hk
    have hk' : k < (repeatBlock V b ++ repeatBlock U a).length := by rw [List.length_append]; omega
    have hs := hstep k hk'
    rwa [wordAt_append_lt hk] at hs
  have hUa_step : ∀ k < (repeatBlock U a).length,
      IsCollatzStep (wordAt (repeatBlock U a) k) (x (b * V.length + k))
        (x (b * V.length + k + 1)) := by
    intro k hk
    have hk' : b * V.length + k < (repeatBlock V b ++ repeatBlock U a).length := by
      rw [List.length_append, hVb_len]; omega
    have hs := hstep (b * V.length + k) hk'
    rw [wordAt_append_ge (by omega : (repeatBlock V b).length ≤ b * V.length + k),
      hVb_len, Nat.add_sub_cancel_left] at hs
    simpa [Nat.add_assoc] using hs
  set W := fun z : ℕ => (3 ^ shortcutOnes V - 2 ^ V.length) * z + shortcutWordDrift V
  have hdV_pos : 1 ≤ shortcutWordDrift V := shortcutOnes_pos_imp_drift_pos V hV_ones
  have hW_pos : ∀ z, 0 < W z := fun z => by dsimp only [W]; omega
  have hshift_V := repeatBlock_lagarias_shift_eq V b x hVb_step
  have hdiv2_V := repeatBlock_lagarias_div_two_pow V b x hVb_step
  have hV_cast : ((3 ^ shortcutOnes V - 2 ^ V.length : ℕ) : ℤ) =
      (3 : ℤ) ^ shortcutOnes V - (2 : ℤ) ^ V.length := by
    rw [Nat.cast_sub hV_sup.le]; push_cast; rfl
  have hW_neg : ∀ z : ℕ, (W z : ℤ) =
      -(((2 : ℤ) ^ V.length - (3 : ℤ) ^ shortcutOnes V) * (z : ℤ) - (shortcutWordDrift V : ℤ)) := by
    intro z; dsimp only [W]; push_cast [hV_cast]; ring
  have hdiv_W0 : 2 ^ (b * V.length) ∣ W (x 0) := by
    have hZ : ((2 ^ (b * V.length) : ℕ) : ℤ) ∣ (W (x 0) : ℤ) := by
      rw [hW_neg]; exact dvd_neg.mpr hdiv2_V
    exact Int.natCast_dvd.mp hZ
  have hpow_le_W0 : 2 ^ (b * V.length) ≤ W (x 0) := Nat.le_of_dvd (hW_pos (x 0)) hdiv_W0
  have hW_eq : (2 : ℝ) ^ (b * V.length) * (W (x (b * V.length)) : ℝ) =
      (3 : ℝ) ^ (b * shortcutOnes V) * (W (x 0) : ℝ) := by
    have hZ : (2 : ℤ) ^ (b * V.length) * (W (x (b * V.length)) : ℤ) =
        (3 : ℤ) ^ (b * shortcutOnes V) * (W (x 0) : ℤ) := by
      rw [hW_neg (x (b * V.length)), hW_neg (x 0)]
      have hh := congrArg Neg.neg hshift_V
      linarith [hh]
    exact_mod_cast hZ
  have hsub_cast : ((2 ^ U.length - 3 ^ shortcutOnes U : ℕ) : ℤ) =
      (2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U := by
    rw [Nat.cast_sub hU_sub.le]; push_cast; rfl
  have hy_le_p : x (b * V.length + a * U.length) ≤ x (b * V.length) := by
    have hdec := repeatBlock_sub_noninc U hU_sub a (fun k => x (b * V.length + k))
      (fun k hk => by rw [show b * V.length + (k + 1) = b * V.length + k + 1 by ring]; exact hUa_step k hk)
      (by
        have hdz : (shortcutWordDrift U : ℤ) ≤
            ((2 ^ U.length - 3 ^ shortcutOnes U : ℕ) : ℤ) *
              (x (b * V.length + a * U.length) : ℤ) := by exact_mod_cast hdescent
        rwa [hsub_cast] at hdz)
    simpa only [Nat.add_zero] using hdec
  have hW_y_le_p : W (x (b * V.length + a * U.length)) ≤ W (x (b * V.length)) := by
    dsimp only [W]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hy_le_p) _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hW0_posR : (0 : ℝ) < (W (x 0) : ℝ) := by exact_mod_cast hW_pos (x 0)
  have hlog_pow : (b : ℝ) * (V.length : ℝ) * Real.log 2 ≤ Real.log (W (x 0) : ℝ) := by
    have hpowR : ((2 ^ (b * V.length) : ℕ) : ℝ) ≤ (W (x 0) : ℝ) := by exact_mod_cast hpow_le_W0
    have hlog := Real.log_le_log (by positivity) hpowR
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul] at hlog
    linarith
  have hlog_step : Real.log (W (x (b * V.length + a * U.length)) : ℝ) ≤
      Real.log (W (x (b * V.length)) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hW_pos _) (by exact_mod_cast hW_y_le_p)
  have hlog_eq : Real.log (W (x (b * V.length)) : ℝ) =
      Real.log (W (x 0) : ℝ) +
        (b : ℝ) * ((shortcutOnes V : ℝ) * Real.log 3 - (V.length : ℝ) * Real.log 2) := by
    have hWp_posR : (0 : ℝ) < (W (x (b * V.length)) : ℝ) := by exact_mod_cast hW_pos _
    have hlog := congrArg Real.log hW_eq
    rw [Real.log_mul (by positivity) hWp_posR.ne',
      Real.log_mul (by positivity) hW0_posR.ne',
      Real.log_pow, Real.log_pow, Nat.cast_mul, Nat.cast_mul] at hlog
    linarith
  have hdiff_pos : 0 ≤ (shortcutOnes V : ℝ) * Real.log 3 - (V.length : ℝ) * Real.log 2 := by
    have hsupR : (2 : ℝ) ^ V.length < (3 : ℝ) ^ shortcutOnes V := by exact_mod_cast hV_sup
    have hl := Real.log_le_log (by positivity) hsupR.le
    rw [Real.log_pow, Real.log_pow] at hl
    linarith
  have hV_lenR_pos : (0 : ℝ) < (V.length : ℝ) * Real.log 2 := by
    have hV1 : (0 : ℝ) < (V.length : ℝ) := by exact_mod_cast hV_len
    exact mul_pos hV1 hlog2_pos
  have hb_le : (b : ℝ) ≤ Real.log (W (x 0) : ℝ) / ((V.length : ℝ) * Real.log 2) :=
    (le_div_iff₀ hV_lenR_pos).mpr (by linarith)
  have hmul_b := mul_le_mul_of_nonneg_right hb_le hdiff_pos
  have hcomb : Real.log (W (x 0) : ℝ) +
      (Real.log (W (x 0) : ℝ) / ((V.length : ℝ) * Real.log 2)) *
        ((shortcutOnes V : ℝ) * Real.log 3 - (V.length : ℝ) * Real.log 2) =
      ((shortcutOnes V : ℝ) * Real.log 3 / ((V.length : ℝ) * Real.log 2)) *
        Real.log (W (x 0) : ℝ) := by
    field_simp
    ring
  refine ⟨hpow_le_W0, hlog_pow, ?_⟩
  linarith

/-- **Trajectory-Local Circuit Valley `Real.log` Cascade:**
for any trajectory `x` executing `circuitWord U V circuits` (`∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2`)
with descent condition `d_U ≤ D_U * y_{r+1}` at every circuit exit `r < circuits.length`:
for every `r < circuits.length`, setting `y_r := x (circuitValleyOffset U V circuits r)` and
`W(z) := (3^|V|₁ - 2^|V|) * z + d_V`, `γ_V := (|V|₁ * log 3) / (|V| * log 2)`:
1. `Real.log (W y_r) ≤ γ_V ^ r * Real.log (W (x 0))`;
2. `((circuits[r]).1 : ℝ) * |V| * log 2 ≤ γ_V ^ r * Real.log (W (x 0))`;
3. `1 ≤ γ_V` and `0 < Real.log (W (x 0))`. -/
theorem circuit_valley_log_cascade
    (U V : List Bool) (circuits : List (ℕ × ℕ))
    (hc_ne : 1 ≤ circuits.length)
    (hV_len : 1 ≤ V.length) (hV_ones : 1 ≤ shortcutOnes V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length) (hV_sup : 2 ^ V.length < 3 ^ shortcutOnes V)
    (hne : ∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2)
    (x : ℕ → ℕ)
    (hstep : ∀ k < (circuitWord U V circuits).length,
      IsCollatzStep (wordAt (circuitWord U V circuits) k) (x k) (x (k + 1)))
    (hdescent : ∀ r < circuits.length,
      shortcutWordDrift U ≤
        (2 ^ U.length - 3 ^ shortcutOnes U) * x (circuitValleyOffset U V circuits (r + 1))) :
    let W := fun z : ℕ => (3 ^ shortcutOnes V - 2 ^ V.length) * z + shortcutWordDrift V
    let γV := ((shortcutOnes V : ℝ) * Real.log 3) / ((V.length : ℝ) * Real.log 2)
    1 ≤ γV ∧
    0 < Real.log (W (x 0) : ℝ) ∧
    (∀ r ≤ circuits.length,
      Real.log (W (x (circuitValleyOffset U V circuits r)) : ℝ) ≤ γV ^ r * Real.log (W (x 0) : ℝ)) ∧
    (∀ r < circuits.length,
      ((circuits[r]!).1 : ℝ) * (V.length : ℝ) * Real.log 2 ≤ γV ^ r * Real.log (W (x 0) : ℝ)) := by
  set W := fun z : ℕ => (3 ^ shortcutOnes V - 2 ^ V.length) * z + shortcutWordDrift V
  set γV := ((shortcutOnes V : ℝ) * Real.log 3) / ((V.length : ℝ) * Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hV_lenR_pos : (0 : ℝ) < (V.length : ℝ) * Real.log 2 :=
    mul_pos (by exact_mod_cast hV_len) hlog2_pos
  have hγ_ge_1 : 1 ≤ γV := by
    have hsupR : (2 : ℝ) ^ V.length < (3 : ℝ) ^ shortcutOnes V := by exact_mod_cast hV_sup
    have hl := Real.log_le_log (by positivity) hsupR.le
    rw [Real.log_pow, Real.log_pow] at hl
    exact (one_le_div hV_lenR_pos).mpr hl
  have hW_lt : ∀ r ≤ circuits.length,
      Real.log (W (x (circuitValleyOffset U V circuits r)) : ℝ) ≤
        γV ^ r * Real.log (W (x 0) : ℝ) := by
    intro r hr
    induction r with
    | zero =>
      simp [circuitValleyOffset]
    | succ r ih =>
      have hr_lt : r < circuits.length := by omega
      have ih' := ih hr_lt.le
      have hne_r := hne (circuits[r]) (List.getElem_mem hr_lt)
      have hstep_r := circuitWord_step_slice circuits r hr_lt x hstep
      have hdesc_r : shortcutWordDrift U ≤
          (2 ^ U.length - 3 ^ shortcutOnes U) *
            x (circuitValleyOffset U V circuits r +
              ((circuits[r]).1 * V.length + (circuits[r]).2 * U.length)) := by
        rw [← circuitValleyOffset_succ_add hr_lt]
        exact hdescent r hr_lt
      have hsing := single_circuit_valley_log_step U V (circuits[r]).1 (circuits[r]).2
        hne_r.1 hV_len hV_ones hU_sub hV_sup
        (fun k => x (circuitValleyOffset U V circuits r + k))
        (fun k hk => by
          rw [show circuitValleyOffset U V circuits r + (k + 1) =
            circuitValleyOffset U V circuits r + k + 1 by ring]
          exact hstep_r k hk)
        (by simpa [Nat.add_assoc] using hdesc_r)
      have hγ_nn : 0 ≤ γV := le_trans (by norm_num) hγ_ge_1
      have hstep_log : Real.log (W (x (circuitValleyOffset U V circuits (r + 1))) : ℝ) ≤
          γV * Real.log (W (x (circuitValleyOffset U V circuits r)) : ℝ) := by
        rw [circuitValleyOffset_succ_add hr_lt]
        exact hsing.2.2
      calc Real.log (W (x (circuitValleyOffset U V circuits (r + 1))) : ℝ)
          ≤ γV * Real.log (W (x (circuitValleyOffset U V circuits r)) : ℝ) := hstep_log
        _ ≤ γV * (γV ^ r * Real.log (W (x 0) : ℝ)) :=
            mul_le_mul_of_nonneg_left ih' hγ_nn
        _ = γV ^ (r + 1) * Real.log (W (x 0) : ℝ) := by
            rw [pow_succ]; ring
  have hlogW0_pos : 0 < Real.log (W (x 0) : ℝ) := by
    have h0_lt : 0 < circuits.length := hc_ne
    set p := circuits[0]
    have hne0 := hne p (List.getElem_mem h0_lt)
    have hstep0 := circuitWord_step_slice circuits 0 h0_lt x hstep
    have hdesc0 : shortcutWordDrift U ≤
        (2 ^ U.length - 3 ^ shortcutOnes U) *
          x (circuitValleyOffset U V circuits 0 + (p.1 * V.length + p.2 * U.length)) := by
      rw [← circuitValleyOffset_succ_add h0_lt]
      exact hdescent 0 h0_lt
    have hsing0 := single_circuit_valley_log_step U V p.1 p.2
      hne0.1 hV_len hV_ones hU_sub hV_sup
      (fun k => x (circuitValleyOffset U V circuits 0 + k))
      (fun k hk => by
        rw [show circuitValleyOffset U V circuits 0 + (k + 1) =
          circuitValleyOffset U V circuits 0 + k + 1 by ring]
        exact hstep0 k hk)
      (by simpa [Nat.add_assoc] using hdesc0)
    have hb_posR : (0 : ℝ) < (p.1 : ℝ) * (V.length : ℝ) * Real.log 2 := by
      have hp1 : (0 : ℝ) < (p.1 : ℝ) * (V.length : ℝ) :=
        mul_pos (by exact_mod_cast hne0.1) (by exact_mod_cast hV_len)
      exact mul_pos hp1 hlog2_pos
    have hlog_p : (p.1 : ℝ) * (V.length : ℝ) * Real.log 2 ≤ Real.log (W (x 0) : ℝ) := by
      dsimp only [W]
      simpa [circuitValleyOffset] using hsing0.2.1
    exact lt_of_lt_of_le hb_posR hlog_p
  have hbr_bound : ∀ r < circuits.length,
      ((circuits[r]!).1 : ℝ) * (V.length : ℝ) * Real.log 2 ≤ γV ^ r * Real.log (W (x 0) : ℝ) := by
    intro r hr
    have hget : circuits[r]! = circuits[r] := by simp [hr]
    rw [hget]
    have hne_r := hne (circuits[r]) (List.getElem_mem hr)
    have hstep_r := circuitWord_step_slice circuits r hr x hstep
    have hdesc_r : shortcutWordDrift U ≤
        (2 ^ U.length - 3 ^ shortcutOnes U) *
          x (circuitValleyOffset U V circuits r +
            ((circuits[r]).1 * V.length + (circuits[r]).2 * U.length)) := by
      rw [← circuitValleyOffset_succ_add hr]
      exact hdescent r hr
    have hsing := single_circuit_valley_log_step U V (circuits[r]).1 (circuits[r]).2
      hne_r.1 hV_len hV_ones hU_sub hV_sup
      (fun k => x (circuitValleyOffset U V circuits r + k))
      (fun k hk => by
        rw [show circuitValleyOffset U V circuits r + (k + 1) =
          circuitValleyOffset U V circuits r + k + 1 by ring]
        exact hstep_r k hk)
      (by simpa [Nat.add_assoc] using hdesc_r)
    exact le_trans hsing.2.1 (hW_lt r hr.le)
  exact ⟨hγ_ge_1, hlogW0_pos, hW_lt, hbr_bound⟩

private theorem list_sum_map_eq_finset_sum {α : Type*} [Inhabited α] (l : List α) (f : α → ℕ) :
    (l.map f).sum = ∑ r ∈ Finset.range l.length, f l[r]! := by
  induction l with
  | nil => simp
  | cons a as ih =>
    calc (List.map f (a :: as)).sum
        = f a + (as.map f).sum := rfl
      _ = (∑ r ∈ Finset.range as.length, f as[r]!) + f a := by rw [ih, add_comm]
      _ = ∑ r ∈ Finset.range (a :: as).length, f (a :: as)[r]! := by
          rw [List.length_cons, Finset.sum_range_succ']
          congr 1

private theorem level0_circuitWord_shortcutOnes (circuits : List (ℕ × ℕ)) :
    shortcutOnes (circuitWord [false] [true] circuits) = (circuits.map Prod.fst).sum := by
  rw [circuitWord_shortcutOnes]
  congr 1
  induction circuits with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨b, a⟩
    simp only [List.map_cons, shortcutOnes, List.cons.injEq]
    exact ⟨by simp, ih⟩

/-- **Problem II Bridge — Non-Periodic Stopping-Time / Divergence Circuit Lower Bound:**
for **any** positive trajectory (`1 ≤ x 0`, no periodicity assumption) starting at `x 0` and
executing `w = circuitWord [false] [true] circuits` (`1 ≤ m := circuits.length`,
`∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2`) without dropping below `x 0` (`∀ k ≤ w.length, x 0 ≤ x k`):
`w.length * log 2 ≤ 2 * m * (log 3 / log 2)^(m - 1) * log (x 0 + 1)`.
Equivalently, any non-dropping trajectory of length `S` executes at least
`Ω(log (S / log₂ (x 0 + 1)))` `[1^b, 0^a]` circuits. -/
theorem nonperiodic_level0_stopping_time_circuit_lower_bound
    (circuits : List (ℕ × ℕ)) (hc_ne : 1 ≤ circuits.length)
    (hne : ∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2)
    (x : ℕ → ℕ) (hx0 : 1 ≤ x 0)
    (hstay : ∀ k ≤ (circuitWord [false] [true] circuits).length, x 0 ≤ x k)
    (hstep : ∀ k < (circuitWord [false] [true] circuits).length,
      IsCollatzStep (wordAt (circuitWord [false] [true] circuits) k) (x k) (x (k + 1))) :
    let w := circuitWord [false] [true] circuits
    (w.length : ℝ) * Real.log 2 ≤
      2 * (circuits.length : ℝ) * (Real.log 3 / Real.log 2) ^ (circuits.length - 1) *
        Real.log ((x 0 + 1 : ℕ) : ℝ) := by
  set w := circuitWord [false] [true] circuits
  set A := shortcutOnes w
  have hpow_le := collatz_list_pow_le_succ_mul w (x 0) x (fun k hk => hstay k hk.le) hstep
  have hx_end : x 0 ≤ x w.length := hstay w.length le_rfl
  have h3x : 3 * x 0 + 1 ≤ 4 * x 0 := by omega
  have hpow_four : 2 ^ w.length * (x 0) ^ A * x 0 ≤ (4 * x 0) ^ A * x 0 := by
    have hmul_l : 2 ^ w.length * (x 0) ^ A * x 0 ≤ 2 ^ w.length * (x 0) ^ A * x w.length :=
      Nat.mul_le_mul_left _ hx_end
    have hmul_r : (3 * x 0 + 1) ^ A * x 0 ≤ (4 * x 0) ^ A * x 0 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h3x A)
    exact le_trans hmul_l (le_trans hpow_le hmul_r)
  have h4x_eq : (4 * x 0) ^ A * x 0 = 2 ^ (2 * A) * ((x 0) ^ A * x 0) := by
    rw [Nat.mul_pow, show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_mul]; ring
  have hxpow_pos : 0 < (x 0) ^ A * x 0 := Nat.mul_pos (Nat.pow_pos hx0) hx0
  have h2_le : 2 ^ w.length ≤ 2 ^ (2 * A) := by
    rw [h4x_eq, Nat.mul_assoc] at hpow_four
    exact Nat.le_of_mul_le_mul_right hpow_four hxpow_pos
  have hw_le_2A : w.length ≤ 2 * A := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2_le
  have hcas := circuit_valley_log_cascade [false] [true] circuits hc_ne (by decide)
    (by decide : 1 ≤ shortcutOnes [true]) (by decide) (by decide) hne x hstep
    (fun r _ => by simp [shortcutWordDrift])
  have hγ_ge_1 : 1 ≤ Real.log 3 / Real.log 2 := by simpa [shortcutOnes] using hcas.1
  have hlogW0_nn : 0 ≤ Real.log ((x 0 + 1 : ℕ) : ℝ) := by
    have h1 : 0 < Real.log ((((3 ^ shortcutOnes [true] - 2 ^ ([true] : List Bool).length) * x 0 +
        shortcutWordDrift [true] : ℕ) : ℝ)) := hcas.2.1
    have hW : ((3 ^ shortcutOnes [true] - 2 ^ ([true] : List Bool).length) * x 0 +
        shortcutWordDrift [true]) = x 0 + 1 := by
      simp [shortcutOnes, shortcutWordDrift]
    rw [hW] at h1
    exact h1.le
  have hsum_ones : (A : ℝ) * Real.log 2 ≤
      (circuits.length : ℝ) * (Real.log 3 / Real.log 2) ^ (circuits.length - 1) *
        Real.log ((x 0 + 1 : ℕ) : ℝ) := by
    have hA_sum : A = ∑ r ∈ Finset.range circuits.length, (circuits[r]!).1 := by
      dsimp only [A, w]
      rw [level0_circuitWord_shortcutOnes circuits, list_sum_map_eq_finset_sum]
    have hterm : ∀ r ∈ Finset.range circuits.length,
        ((circuits[r]!).1 : ℝ) * Real.log 2 ≤
          (Real.log 3 / Real.log 2) ^ (circuits.length - 1) * Real.log ((x 0 + 1 : ℕ) : ℝ) := by
      intro r hr
      have hr_lt : r < circuits.length := Finset.mem_range.mp hr
      have hbr := hcas.2.2.2 r hr_lt
      have hW : (3 ^ shortcutOnes [true] - 2 ^ ([true] : List Bool).length) * x 0 +
          shortcutWordDrift [true] = x 0 + 1 := by
        simp [shortcutOnes, shortcutWordDrift]
      have hr_le : r ≤ circuits.length - 1 := by omega
      have hpow_mono : (Real.log 3 / Real.log 2) ^ r ≤
          (Real.log 3 / Real.log 2) ^ (circuits.length - 1) :=
        pow_le_pow_right₀ hγ_ge_1 hr_le
      have hbr' : ((circuits[r]!).1 : ℝ) * Real.log 2 ≤
          (Real.log 3 / Real.log 2) ^ r * Real.log ((x 0 + 1 : ℕ) : ℝ) := by
        simpa [shortcutOnes, shortcutWordDrift, List.length_singleton, Nat.cast_one, mul_one] using hbr
      exact le_trans hbr' (mul_le_mul_of_nonneg_right hpow_mono hlogW0_nn)
    have hsum_le := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul] at hsum_le
    have hsum_eq : (∑ r ∈ Finset.range circuits.length, ((circuits[r]!).1 : ℝ)) = (A : ℝ) := by
      calc (∑ r ∈ Finset.range circuits.length, ((circuits[r]!).1 : ℝ))
          = ((∑ r ∈ Finset.range circuits.length, (circuits[r]!).1 : ℕ) : ℝ) := (Nat.cast_sum _ _).symm
        _ = (A : ℝ) := by rw [← hA_sum]
    rw [hsum_eq] at hsum_le
    nlinarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw_leR : (w.length : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast hw_le_2A
  calc (w.length : ℝ) * Real.log 2
      ≤ (2 * (A : ℝ)) * Real.log 2 := mul_le_mul_of_nonneg_right hw_leR hlog2_pos.le
    _ = 2 * ((A : ℝ) * Real.log 2) := by ring
    _ ≤ 2 * ((circuits.length : ℝ) * (Real.log 3 / Real.log 2) ^ (circuits.length - 1) *
          Real.log ((x 0 + 1 : ℕ) : ℝ)) := by linarith
    _ = 2 * (circuits.length : ℝ) * (Real.log 3 / Real.log 2) ^ (circuits.length - 1) *
          Real.log ((x 0 + 1 : ℕ) : ℝ) := by ring

/-! ## 3. Rotation, Step Bounds & Unconditional Effective Brox (`brox2000`) -/

private def rotateCircuits (j : ℕ) (circuits : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  circuits.drop j ++ circuits.take j

private theorem rotateCircuits_length (j : ℕ) (circuits : List (ℕ × ℕ)) :
    (rotateCircuits j circuits).length = circuits.length := by
  simp only [rotateCircuits, List.length_append, List.length_drop, List.length_take]
  omega

private theorem mem_rotateCircuits_iff {j : ℕ} {circuits : List (ℕ × ℕ)} {c : ℕ × ℕ} :
    c ∈ rotateCircuits j circuits ↔ c ∈ circuits := by
  unfold rotateCircuits
  constructor
  · intro hc
    rcases List.mem_append.mp hc with hd | ht
    · exact List.mem_of_mem_drop hd
    · exact List.mem_of_mem_take ht
  · intro hc
    have hsplit : circuits.take j ++ circuits.drop j = circuits := List.take_append_drop j circuits
    have hc' : c ∈ circuits.take j ++ circuits.drop j := by rwa [hsplit]
    rcases List.mem_append.mp hc' with ht | hd
    · exact List.mem_append.mpr (Or.inr ht)
    · exact List.mem_append.mpr (Or.inl hd)

private theorem rotateWordLeft_length_append' (u v : List Bool) :
    rotateWordLeft u.length (u ++ v) = v ++ u := by
  induction u generalizing v with
  | nil => simp [rotateWordLeft]
  | cons x xs ih =>
    simp only [List.length_cons, rotateWordLeft, rotateWordLeft1, List.cons_append,
      List.append_assoc]
    simpa [List.append_assoc] using ih (v ++ [x])

private theorem circuitValleyOffset_eq_take_length (U V : List Bool) :
    ∀ (j : ℕ) (circuits : List (ℕ × ℕ)), j ≤ circuits.length →
      circuitValleyOffset U V circuits j = (circuitWord U V (circuits.take j)).length
  | 0, _, _ => by simp [circuitValleyOffset, circuitWord]
  | _ + 1, [], hj => by simp at hj
  | j + 1, (b, a) :: rest, hj => by
    simp only [List.length_cons] at hj
    have ih := circuitValleyOffset_eq_take_length U V j rest (by omega)
    simp only [circuitValleyOffset, List.take_succ_cons, circuitWord, List.length_append,
      repeatBlock_length, ih, Nat.add_assoc]

private theorem rotateWordLeft_circuitValleyOffset (U V : List Bool)
    (j : ℕ) (circuits : List (ℕ × ℕ)) (hj : j ≤ circuits.length) :
    rotateWordLeft (circuitValleyOffset U V circuits j) (circuitWord U V circuits) =
      circuitWord U V (rotateCircuits j circuits) := by
  have hsplit : circuitWord U V circuits =
      circuitWord U V (circuits.take j) ++ circuitWord U V (circuits.drop j) := by
    rw [← circuitWord_append, List.take_append_drop]
  rw [circuitValleyOffset_eq_take_length U V j circuits hj]
  conv_lhs => rw [hsplit]
  rw [rotateWordLeft_length_append', ← circuitWord_append]
  rfl

private theorem isCollatzStep_le_two_mul {b : Bool} {u v : ℕ} (hu : 1 ≤ u)
    (hs : IsCollatzStep b u v) : v ≤ 2 * u := by
  unfold IsCollatzStep at hs
  cases b <;> simp at hs <;> omega

private theorem isCollatzStep_prev_le_two_mul {b : Bool} {u v : ℕ}
    (hs : IsCollatzStep b u v) : u ≤ 2 * v := by
  unfold IsCollatzStep at hs
  cases b <;> simp at hs <;> omega

private theorem isCollatzStep_forward_pow {w : ℕ → Bool} {x : ℕ → ℕ}
    (hx_pos : ∀ k, 1 ≤ x k) (hstep : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) :
    ∀ d k : ℕ, x (k + d) ≤ 2 ^ d * x k := by
  intro d
  induction d with
  | zero => intro k; simp
  | succ d ih =>
    intro k
    have h1 := isCollatzStep_le_two_mul (hx_pos (k + d)) (hstep (k + d))
    have h2 := ih k
    rw [← Nat.add_assoc, pow_succ]
    calc x (k + d + 1) ≤ 2 * x (k + d) := h1
      _ ≤ 2 * (2 ^ d * x k) := Nat.mul_le_mul_left 2 h2
      _ = 2 ^ d * 2 * x k := by ring

private theorem isCollatzStep_backward_pow {w : ℕ → Bool} {x : ℕ → ℕ}
    (hstep : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) :
    ∀ d k : ℕ, x k ≤ 2 ^ d * x (k + d) := by
  intro d
  induction d with
  | zero => intro k; simp
  | succ d ih =>
    intro k
    have h1 := ih k
    have h2 := isCollatzStep_prev_le_two_mul (hstep (k + d))
    rw [← Nat.add_assoc, pow_succ]
    calc x k ≤ 2 ^ d * x (k + d) := h1
      _ ≤ 2 ^ d * (2 * x (k + d + 1)) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ d * 2 * x (k + d + 1) := by ring

private theorem circuit_valley_partition (U V : List Bool)
    (circuits : List (ℕ × ℕ)) (r₀ : ℕ) (hr₀ : r₀ < (circuitWord U V circuits).length) :
    ∃ j < circuits.length,
      circuitValleyOffset U V circuits j ≤ r₀ ∧
      r₀ < circuitValleyOffset U V circuits (j + 1) := by
  induction circuits generalizing r₀ with
  | nil => simp [circuitWord] at hr₀
  | cons p rest ih =>
    rcases p with ⟨b, a⟩
    have hw_len : (circuitWord U V ((b, a) :: rest)).length =
        (b * V.length + a * U.length) + (circuitWord U V rest).length := by
      simp [circuitWord, List.length_append, repeatBlock_length, Nat.add_assoc]
    by_cases hlt : r₀ < b * V.length + a * U.length
    · refine ⟨0, by simp, by simp [circuitValleyOffset], by simpa [circuitValleyOffset] using hlt⟩
    · have hr₀' : r₀ - (b * V.length + a * U.length) < (circuitWord U V rest).length := by
        omega
      obtain ⟨j, hj_lt, hj_le, hj_lt2⟩ := ih (r₀ - (b * V.length + a * U.length)) hr₀'
      refine ⟨j + 1, by simp; omega, ?_, ?_⟩
      · simp only [circuitValleyOffset]; omega
      · simp only [circuitValleyOffset]; omega

private theorem repeatBlock_sup_all_boundaries (V : List Bool)
    (hV_len : 1 ≤ V.length) (hV_ones : 1 ≤ shortcutOnes V)
    (hV_sup : 2 ^ V.length < 3 ^ shortcutOnes V) (b k : ℕ) (hk : k ≤ b)
    (x : ℕ → ℕ)
    (hstep : ∀ t < (repeatBlock V b).length,
      IsCollatzStep (wordAt (repeatBlock V b) t) (x t) (x (t + 1))) :
    x 0 ≤ x (k * V.length) := by
  have hpref : ∀ t < (repeatBlock V k).length,
      IsCollatzStep (wordAt (repeatBlock V k) t) (x t) (x (t + 1)) := by
    intro t ht
    have hsplit : repeatBlock V b = repeatBlock V k ++ repeatBlock V (b - k) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [Nat.add_sub_cancel_left]
      exact repeatBlock_add V k d
    have ht' : t < (repeatBlock V b).length := by
      rw [hsplit, List.length_append]; omega
    have hs := hstep t ht'
    have hwat : wordAt (repeatBlock V b) t = wordAt (repeatBlock V k) t := by
      rw [hsplit, wordAt_append_lt ht]
    rwa [hwat] at hs
  exact repeatBlock_sup_strict_inc V hV_len hV_ones hV_sup k x hpref

private theorem repeatBlock_sub_all_boundaries (U : List Bool)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length) (a k : ℕ) (hk : k ≤ a)
    (x : ℕ → ℕ)
    (hstep : ∀ t < (repeatBlock U a).length,
      IsCollatzStep (wordAt (repeatBlock U a) t) (x t) (x (t + 1)))
    (hdescent : shortcutWordDrift U ≤ (2 ^ U.length - 3 ^ shortcutOnes U) * x (a * U.length)) :
    x (a * U.length) ≤ x (k * U.length) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hsplit : repeatBlock U (k + d) = repeatBlock U k ++ repeatBlock U d := repeatBlock_add U k d
  have hsuf : ∀ t < (repeatBlock U d).length,
      IsCollatzStep (wordAt (repeatBlock U d) t) (x (k * U.length + t))
        (x (k * U.length + t + 1)) := by
    intro t ht
    have hlen_k : (repeatBlock U k).length = k * U.length := repeatBlock_length U k
    have ht' : k * U.length + t < (repeatBlock U (k + d)).length := by
      rw [hsplit, List.length_append, hlen_k]; omega
    have hs := hstep (k * U.length + t) ht'
    have hwat : wordAt (repeatBlock U (k + d)) (k * U.length + t) = wordAt (repeatBlock U d) t := by
      rw [hsplit, wordAt_append_ge (by omega : (repeatBlock U k).length ≤ k * U.length + t),
        hlen_k, Nat.add_sub_cancel_left]
    rwa [hwat] at hs
  have hdesc' : (shortcutWordDrift U : ℤ) ≤
      ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (x (k * U.length + d * U.length) : ℤ) := by
    have hsub_cast : ((2 ^ U.length - 3 ^ shortcutOnes U : ℕ) : ℤ) =
        (2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U := by
      rw [Nat.cast_sub hU_sub.le]; push_cast; rfl
    have hz : ((shortcutWordDrift U : ℕ) : ℤ) ≤
        (((2 ^ U.length - 3 ^ shortcutOnes U) * x ((k + d) * U.length) : ℕ) : ℤ) := by
      exact_mod_cast hdescent
    push_cast [hsub_cast, Nat.add_mul] at hz
    exact hz
  have hdec := repeatBlock_sub_noninc U hU_sub d (fun t => x (k * U.length + t))
    (fun t ht => by rw [show k * U.length + (t + 1) = k * U.length + t + 1 by ring]; exact hsuf t ht)
    hdesc'
  simpa [Nat.add_mul] using hdec

private theorem wordAt_repeatBlock_mod (B : List Bool) (n q s : ℕ)
    (hs : s < B.length) (hq : q < n) :
    wordAt (repeatBlock B n) (q * B.length + s) = wordAt B s := by
  induction q generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.zero_mul, Nat.zero_add, repeatBlock]
      exact wordAt_append_lt hs
  | succ q ih =>
    cases n with
    | zero => omega
    | succ m =>
      have hqm : q < m := by omega
      simp only [repeatBlock, Nat.succ_mul]
      rw [show q * B.length + B.length + s = B.length + (q * B.length + s) by ring,
        wordAt_append_ge (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact ih m hqm

private theorem circuit_cycle_exists_valley_le_mul_min
    (U V : List Bool) (circuits : List (ℕ × ℕ)) (hc_ne : 1 ≤ circuits.length)
    (hU_len : 1 ≤ U.length) (hV_len : 1 ≤ V.length) (hV_ones : 1 ≤ shortcutOnes V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length) (hV_sup : 2 ^ V.length < 3 ^ shortcutOnes V)
    (_hne : ∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2)
    (x : ℕ → ℕ) (hx_pos : ∀ k, 1 ≤ x k)
    (hx_per : ∀ k, x (k + (circuitWord U V circuits).length) = x k)
    (hstep : ∀ k, IsCollatzStep
      (wordAt (circuitWord U V circuits) (k % (circuitWord U V circuits).length))
      (x k) (x (k + 1)))
    (hdescent : ∀ j < circuits.length,
      shortcutWordDrift U ≤
        (2 ^ U.length - 3 ^ shortcutOnes U) * x (circuitValleyOffset U V circuits (j + 1)))
    (r₀ : ℕ) (hr₀ : r₀ < (circuitWord U V circuits).length) :
    ∃ j₀ < circuits.length,
      x (circuitValleyOffset U V circuits j₀) ≤ 2 ^ max U.length V.length * x r₀ := by
  set w := circuitWord U V circuits
  obtain ⟨j, hj_lt, hj_le, hj_lt2⟩ := circuit_valley_partition U V circuits r₀ hr₀
  set b := (circuits[j]).1
  set a := (circuits[j]).2
  have hj_succ := circuitValleyOffset_succ_add (U := U) (V := V) hj_lt
  set off := circuitValleyOffset U V circuits j
  set t := r₀ - off
  have ht_eq : r₀ = off + t := by omega
  have ht_lt : t < b * V.length + a * U.length := by
    rw [hj_succ] at hj_lt2
    dsimp only [off, b, a, t] at *
    omega
  have hstep_mod : ∀ k < w.length, IsCollatzStep (wordAt w k) (x k) (x (k + 1)) := by
    intro k hk
    have hs := hstep k
    rwa [Nat.mod_eq_of_lt hk] at hs
  have hslice := circuitWord_step_slice circuits j hj_lt x hstep_mod
  by_cases hV_half : t < b * V.length
  · set q := t / V.length
    set s := t % V.length
    have hs_lt : s < V.length := Nat.mod_lt t hV_len
    have hq_lt : q < b := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have ht_decomp : t = q * V.length + s := by
      have h := Nat.div_add_mod t V.length
      rw [Nat.mul_comm] at h; exact h.symm
    have hback := isCollatzStep_backward_pow hstep s (off + q * V.length)
    have hr₀_eq' : off + q * V.length + s = r₀ := by omega
    rw [hr₀_eq'] at hback
    have h2_le : 2 ^ s ≤ 2 ^ max U.length V.length :=
      Nat.pow_le_pow_right (by decide) (le_trans hs_lt.le (le_max_right _ _))
    have hmid_le : x (off + q * V.length) ≤ 2 ^ max U.length V.length * x r₀ :=
      le_trans hback (Nat.mul_le_mul_right _ h2_le)
    have hVb_step : ∀ u < (repeatBlock V b).length,
        IsCollatzStep (wordAt (repeatBlock V b) u) (x (off + u)) (x (off + u + 1)) := by
      intro u hu
      have hu' : u < (repeatBlock V b ++ repeatBlock U a).length := by
        rw [List.length_append]; omega
      have hs := hslice u hu'
      rwa [wordAt_append_lt hu] at hs
    have hinc := repeatBlock_sup_all_boundaries V hV_len hV_ones hV_sup b q hq_lt.le
      (fun u => x (off + u)) (fun u hu => by
        rw [show off + (u + 1) = off + u + 1 by ring]; exact hVb_step u hu)
    simp only [Nat.add_zero] at hinc
    exact ⟨j, hj_lt, le_trans hinc hmid_le⟩
  · set t' := t - b * V.length
    have ht'_lt : t' < a * U.length := by omega
    set q := t' / U.length
    set s := t' % U.length
    have hs_lt : s < U.length := Nat.mod_lt t' hU_len
    have hq_lt : q < a := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have ht'_decomp : t' = q * U.length + s := by
      have h := Nat.div_add_mod t' U.length
      rw [Nat.mul_comm] at h; exact h.symm
    set d := U.length - s
    have hd_le : d ≤ U.length := Nat.sub_le _ _
    have hfwd := isCollatzStep_forward_pow hx_pos hstep d r₀
    have h2_le : 2 ^ d ≤ 2 ^ max U.length V.length :=
      Nat.pow_le_pow_right (by decide) (le_trans hd_le (le_max_left _ _))
    have hstep_pos : off + b * V.length + (q + 1) * U.length = r₀ + d := by
      have : r₀ = off + b * V.length + t' := by omega
      rw [this, ht'_decomp]
      dsimp only [d]
      rw [Nat.succ_mul]
      omega
    have hq1_le : q + 1 ≤ a := by omega
    have hUa_step : ∀ u < (repeatBlock U a).length,
        IsCollatzStep (wordAt (repeatBlock U a) u) (x (off + b * V.length + u))
          (x (off + b * V.length + u + 1)) := by
      intro u hu
      have hVb_len : (repeatBlock V b).length = b * V.length := repeatBlock_length V b
      have hu' : b * V.length + u < (repeatBlock V b ++ repeatBlock U a).length := by
        rw [List.length_append, hVb_len]; omega
      have hs := hslice (b * V.length + u) hu'
      rw [wordAt_append_ge (by omega : (repeatBlock V b).length ≤ b * V.length + u),
        hVb_len, Nat.add_sub_cancel_left] at hs
      simpa [Nat.add_assoc] using hs
    have hdesc_j : shortcutWordDrift U ≤
        (2 ^ U.length - 3 ^ shortcutOnes U) * x (off + b * V.length + a * U.length) := by
      have h := hdescent j hj_lt
      rwa [hj_succ, ← Nat.add_assoc] at h
    have hdec := repeatBlock_sub_all_boundaries U hU_sub a (q + 1) hq1_le
      (fun u => x (off + b * V.length + u))
      (fun u hu => by
        rw [show off + b * V.length + (u + 1) = off + b * V.length + u + 1 by ring]
        exact hUa_step u hu)
      hdesc_j
    have hnext_valley : x (circuitValleyOffset U V circuits (j + 1)) ≤
        2 ^ max U.length V.length * x r₀ := by
      rw [hj_succ]
      have : x (off + (b * V.length + a * U.length)) ≤ x (off + b * V.length + (q + 1) * U.length) := by
        simpa [Nat.add_assoc] using hdec
      rw [hstep_pos] at this
      exact le_trans this (le_trans hfwd (Nat.mul_le_mul_right _ h2_le))
    by_cases hj_last : j + 1 < circuits.length
    · exact ⟨j + 1, hj_last, hnext_valley⟩
    · have hj_eq : j + 1 = circuits.length := by omega
      have h0_eq : x (circuitValleyOffset U V circuits 0) =
          x (circuitValleyOffset U V circuits (j + 1)) := by
        rw [hj_eq, circuitValleyOffset_len, circuitValleyOffset]
        have hper0 := hx_per 0
        simpa [Nat.zero_add] using hper0.symm
      refine ⟨0, hc_ne, ?_⟩
      rwa [h0_eq]

private theorem isCollatzStep_to_genAffine {b : Bool} {u v : ℕ}
    (hs : IsCollatzStep b u v) : IsGenAffineStep 2 3 1 b (u : ℤ) (v : ℤ) := by
  unfold IsCollatzStep at hs
  unfold IsGenAffineStep
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
    exact_mod_cast hs.2
  · simp only [↓reduceIte] at hs ⊢
    exact_mod_cast hs.2

private theorem level0_cycle_min_at_valley
    (circuits : List (ℕ × ℕ)) (_hc_ne : 1 ≤ circuits.length)
    (hne : ∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2)
    (x : ℕ → ℕ) (hx_pos : ∀ k, 1 ≤ x k)
    (hstep : ∀ k < (circuitWord [false] [true] circuits).length,
      IsCollatzStep (wordAt (circuitWord [false] [true] circuits) k) (x k) (x (k + 1)))
    (r₀ : ℕ) (hr₀ : r₀ < (circuitWord [false] [true] circuits).length)
    (hmin : ∀ k, x r₀ ≤ x k) :
    ∃ j₀ < circuits.length, x (circuitValleyOffset [false] [true] circuits j₀) = x r₀ := by
  obtain ⟨j, hj_lt, hj_le, hj_lt2⟩ := circuit_valley_partition [false] [true] circuits r₀ hr₀
  set off := circuitValleyOffset [false] [true] circuits j
  set b := (circuits[j]).1
  set a := (circuits[j]).2
  have hne_j := hne (circuits[j]) (List.getElem_mem hj_lt)
  have hj_succ := circuitValleyOffset_succ_add (U := [false]) (V := [true]) hj_lt
  simp only [List.length_singleton, mul_one] at hj_succ
  have hslice := circuitWord_step_slice circuits j hj_lt x hstep
  by_cases h0 : r₀ = off
  · exact ⟨j, hj_lt, by rw [h0]⟩
  · exfalso
    by_cases hV_half : r₀ - off < b
    · have hk_prev : 0 < r₀ - off := by omega
      set u := r₀ - off - 1
      have hu_lt : u < b := by omega
      have hu_len : u < (repeatBlock [true] b).length := by
        rw [repeatBlock_length, List.length_singleton, mul_one]; exact hu_lt
      have hu_tot : u < (repeatBlock [true] b ++ repeatBlock [false] a).length := by
        rw [List.length_append]; omega
      have hs := hslice u hu_tot
      have hwat : wordAt (repeatBlock [true] b ++ repeatBlock [false] a) u = true := by
        rw [wordAt_append_lt hu_len]
        have h1 := wordAt_repeatBlock_mod [true] b u 0 (by decide) hu_lt
        rw [List.length_singleton, Nat.mul_one, Nat.add_zero] at h1
        rw [h1]; decide
      rw [hwat] at hs
      simp only [IsCollatzStep, ↓reduceIte] at hs
      have hoff_u : off + u + 1 = r₀ := by dsimp only [u]; omega
      rw [hoff_u] at hs
      have hx_u : 1 ≤ x (off + u) := hx_pos (off + u)
      have hmin_u : x r₀ ≤ x (off + u) := hmin (off + u)
      linarith [hs.2]
    · set u := r₀ - off - b
      have hu_lt : u < a := by omega
      have hVb_len : (repeatBlock [true] b).length = b := by
        rw [repeatBlock_length, List.length_singleton, mul_one]
      have hu_tot : b + u < (repeatBlock [true] b ++ repeatBlock [false] a).length := by
        rw [List.length_append, hVb_len, repeatBlock_length, List.length_singleton, mul_one]
        omega
      have hs := hslice (b + u) hu_tot
      have hwat : wordAt (repeatBlock [true] b ++ repeatBlock [false] a) (b + u) = false := by
        have hge : (repeatBlock [true] b).length ≤ b + u := by omega
        rw [wordAt_append_ge hge, hVb_len, Nat.add_sub_cancel_left]
        have h1 := wordAt_repeatBlock_mod [false] a u 0 (by decide) hu_lt
        rw [List.length_singleton, Nat.mul_one, Nat.add_zero] at h1
        rw [h1]; decide
      rw [hwat] at hs
      simp only [IsCollatzStep, Bool.false_eq_true, ↓reduceIte] at hs
      have hoff_bu : off + (b + u) = r₀ := by omega
      rw [hoff_bu] at hs
      have hxr : 1 ≤ x r₀ := hx_pos r₀
      have hmin_n : x r₀ ≤ x (r₀ + 1) := hmin (r₀ + 1)
      linarith [hs.2]

/-- **Parameterized Effective Brox (`brox2000`) Cycle Theorem (Level 0):**
for **any** logarithmic linear-form measure `HasLogMeasure 2 3 C κ` (`0 < C ≤ K`) and **any**
positive `w.length`-periodic `IsCollatzStep` cycle on `w = circuitWord [false] [true] circuits`
(`1 ≤ m := circuits.length`, `∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2`, `3^|w|₁ < 2^|w|`):
`w.length * log 2 ≤ 2 * m * (log 3 / log 2)^(m - 1) * log (K * w.length ^ (κ + 1) + 1)`. -/
theorem gen_measure_effective_brox_level0_bound
    (K κ : ℕ) (C : ℝ) (hC_pos : 0 < C) (hC_le : C ≤ (K : ℝ)) (hmeas : HasLogMeasure 2 3 C κ)
    (circuits : List (ℕ × ℕ)) (hc_ne : 1 ≤ circuits.length)
    (hne : ∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2)
    (hratio : 3 ^ shortcutOnes (circuitWord [false] [true] circuits) <
      2 ^ (circuitWord [false] [true] circuits).length)
    (x : ℕ → ℕ)
    (hx_per : ∀ k, x (k + (circuitWord [false] [true] circuits).length) = x k)
    (hstep : ∀ k, IsCollatzStep
      (wordAt (circuitWord [false] [true] circuits)
        (k % (circuitWord [false] [true] circuits).length))
      (x k) (x (k + 1))) :
    let w := circuitWord [false] [true] circuits
    (w.length : ℝ) * Real.log 2 ≤
      2 * (circuits.length : ℝ) * (Real.log 3 / Real.log 2) ^ (circuits.length - 1) *
        Real.log ((K * w.length ^ (κ + 1) + 1 : ℕ) : ℝ) := by
  set w := circuitWord [false] [true] circuits
  have h0_mem : circuits[0] ∈ circuits := List.getElem_mem hc_ne
  have hw_ones : 1 ≤ shortcutOnes w := by
    rw [level0_circuitWord_shortcutOnes]
    cases circuits with
    | nil => simp at hc_ne
    | cons p rest =>
      simp only [List.map_cons, List.sum_cons]
      have hp := hne p (by simp)
      omega
  have hx_pos := periodic_collatz_pos_of_ones_pos w hw_ones x hstep
  have hmin_poly := gen_log_measure_cycle_min_poly_bound (a := 2) (b := 3) (K := K) (κ := κ)
    (by decide) (by decide) hC_pos hC_le hmeas w hw_ones hratio x hx_pos hx_per
    (fun k => isCollatzStep_to_genAffine (hstep k))
  obtain ⟨r₀, hr₀_lt, hr₀_min, h3xr₀_le⟩ := hmin_poly
  have hxr₀_le : x r₀ ≤ K * w.length ^ (κ + 1) := by omega
  have hstep_w : ∀ k < w.length, IsCollatzStep (wordAt w k) (x k) (x (k + 1)) := by
    intro k hk; simpa [Nat.mod_eq_of_lt hk] using hstep k
  obtain ⟨j₀, hj₀_lt, hj₀_eq⟩ := level0_cycle_min_at_valley circuits hc_ne hne x hx_pos
    hstep_w r₀ hr₀_lt hr₀_min
  set off := circuitValleyOffset [false] [true] circuits j₀
  set c' := rotateCircuits j₀ circuits
  set w' := circuitWord [false] [true] c'
  have hw'_eq : w' = rotateWordLeft off w :=
    (rotateWordLeft_circuitValleyOffset [false] [true] j₀ circuits hj₀_lt.le).symm
  have hw'_len : w'.length = w.length := by rw [hw'_eq, rotateWordLeft_length]
  have hc'_len : c'.length = circuits.length := rotateCircuits_length j₀ circuits
  have hc'_ne : 1 ≤ c'.length := by omega
  have hc'_pos : ∀ c ∈ c', 1 ≤ c.1 ∧ 1 ≤ c.2 := fun c hc =>
    hne c (mem_rotateCircuits_iff.mp hc)
  let x' : ℕ → ℕ := fun k => x (off + k)
  have hx'_pos : 1 ≤ x' 0 := hx_pos off
  have hstay : ∀ k ≤ w'.length, x' 0 ≤ x' k := fun k _ => by
    dsimp only [x']; rw [Nat.add_zero, hj₀_eq]; exact hr₀_min (off + k)
  have hstep' : ∀ k < w'.length, IsCollatzStep (wordAt w' k) (x' k) (x' (k + 1)) := by
    intro k hk
    have hk_w : k < w.length := by omega
    have hwat : wordAt w' k = wordAt w ((off + k) % w.length) := by
      rw [hw'_eq, wordAt_rotateWordLeft off hk_w, Nat.add_comm k off]
    rw [hwat]
    simpa [x', Nat.add_assoc] using hstep (off + k)
  have hnon := nonperiodic_level0_stopping_time_circuit_lower_bound c' hc'_ne hc'_pos x' hx'_pos
    hstay hstep'
  dsimp only at hnon
  rw [hw'_len, hc'_len] at hnon
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hγ_nn : 0 ≤ (Real.log 3 / Real.log 2) ^ (circuits.length - 1) := by positivity
  have hx0_le : x' 0 + 1 ≤ K * w.length ^ (κ + 1) + 1 := by
    have hx0_eq : x' 0 = x r₀ := by simpa [x'] using hj₀_eq
    omega
  have hx0_posR : (0 : ℝ) < ((x' 0 + 1 : ℕ) : ℝ) := by positivity
  have hlog_le : Real.log ((x' 0 + 1 : ℕ) : ℝ) ≤
      Real.log ((K * w.length ^ (κ + 1) + 1 : ℕ) : ℝ) :=
    Real.log_le_log hx0_posR (by exact_mod_cast hx0_le)
  have hfac_nn : 0 ≤ 2 * (circuits.length : ℝ) * (Real.log 3 / Real.log 2) ^ (circuits.length - 1) := by
    positivity
  exact le_trans hnon (mul_le_mul_of_nonneg_left hlog_le hfac_nn)

/-- **Unconditional Effective Brox (`brox2000`) Cycle Theorem:**
using only our machine-checked Padé/Rhin measure (`TwoLogMeasureSharp`, `κ = 14`, `K = 15 * 10^55`),
every positive `w.length`-periodic Collatz trajectory on `w = circuitWord [false] [true] circuits`
(`1 ≤ m := circuits.length`, `3^|w|₁ < 2^|w|`) satisfies:
`w.length * log 2 ≤ 2 * m * (log 3 / log 2)^(m - 1) * log (5 * 10^55 * w.length^15 + 1)`.
Equivalently, every non-trivial cycle requires `m ≥ (2.17 - o(1)) * log S`. -/
theorem effective_brox_level0_cycle_bound
    (circuits : List (ℕ × ℕ)) (hc_ne : 1 ≤ circuits.length)
    (hne : ∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2)
    (hratio : 3 ^ shortcutOnes (circuitWord [false] [true] circuits) <
      2 ^ (circuitWord [false] [true] circuits).length)
    (x : ℕ → ℕ)
    (hx_per : ∀ k, x (k + (circuitWord [false] [true] circuits).length) = x k)
    (hstep : ∀ k, IsCollatzStep
      (wordAt (circuitWord [false] [true] circuits)
        (k % (circuitWord [false] [true] circuits).length))
      (x k) (x (k + 1))) :
    let w := circuitWord [false] [true] circuits
    (w.length : ℝ) * Real.log 2 ≤
      2 * (circuits.length : ℝ) * (Real.log 3 / Real.log 2) ^ (circuits.length - 1) *
        Real.log ((5 * 10 ^ 55 * w.length ^ 15 + 1 : ℕ) : ℝ) := by
  set w := circuitWord [false] [true] circuits
  have h0_mem : circuits[0] ∈ circuits := List.getElem_mem hc_ne
  have hw_ones : 1 ≤ shortcutOnes w := by
    rw [level0_circuitWord_shortcutOnes]
    cases circuits with
    | nil => simp at hc_ne
    | cons p rest =>
      simp only [List.map_cons, List.sum_cons]
      have hp := hne p (by simp)
      omega
  have hx_pos := periodic_collatz_pos_of_ones_pos w hw_ones x hstep
  obtain ⟨r₀, hr₀_lt, hr₀_min, hxr₀_le⟩ :=
    baker_rhin_cycle_min_poly_bound w hw_ones hratio x hx_per hstep
  have hstep_w : ∀ k < w.length, IsCollatzStep (wordAt w k) (x k) (x (k + 1)) := by
    intro k hk; simpa [Nat.mod_eq_of_lt hk] using hstep k
  obtain ⟨j₀, hj₀_lt, hj₀_eq⟩ := level0_cycle_min_at_valley circuits hc_ne hne x hx_pos
    hstep_w r₀ hr₀_lt hr₀_min
  set off := circuitValleyOffset [false] [true] circuits j₀
  set c' := rotateCircuits j₀ circuits
  set w' := circuitWord [false] [true] c'
  have hw'_eq : w' = rotateWordLeft off w :=
    (rotateWordLeft_circuitValleyOffset [false] [true] j₀ circuits hj₀_lt.le).symm
  have hw'_len : w'.length = w.length := by rw [hw'_eq, rotateWordLeft_length]
  have hc'_len : c'.length = circuits.length := rotateCircuits_length j₀ circuits
  have hc'_ne : 1 ≤ c'.length := by omega
  have hc'_pos : ∀ c ∈ c', 1 ≤ c.1 ∧ 1 ≤ c.2 := fun c hc =>
    hne c (mem_rotateCircuits_iff.mp hc)
  let x' : ℕ → ℕ := fun k => x (off + k)
  have hstay : ∀ k ≤ w'.length, x' 0 ≤ x' k := fun k _ => by
    dsimp only [x']; rw [Nat.add_zero, hj₀_eq]; exact hr₀_min (off + k)
  have hstep' : ∀ k < w'.length, IsCollatzStep (wordAt w' k) (x' k) (x' (k + 1)) := by
    intro k hk
    have hk_w : k < w.length := by omega
    have hwat : wordAt w' k = wordAt w ((off + k) % w.length) := by
      rw [hw'_eq, wordAt_rotateWordLeft off hk_w, Nat.add_comm k off]
    rw [hwat]
    simpa [x', Nat.add_assoc] using hstep (off + k)
  have hnon := nonperiodic_level0_stopping_time_circuit_lower_bound c' hc'_ne hc'_pos x'
    (hx_pos off) hstay hstep'
  dsimp only at hnon
  rw [hw'_len, hc'_len] at hnon
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hx0_le : x' 0 + 1 ≤ 5 * 10 ^ 55 * w.length ^ 15 + 1 := by
    have hx0_eq : x' 0 = x r₀ := by simpa [x'] using hj₀_eq
    omega
  have hlog_le : Real.log ((x' 0 + 1 : ℕ) : ℝ) ≤
      Real.log ((5 * 10 ^ 55 * w.length ^ 15 + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hx0_le)
  have hfac_nn : 0 ≤ 2 * (circuits.length : ℝ) * (Real.log 3 / Real.log 2) ^ (circuits.length - 1) := by
    positivity
  exact le_trans hnon (mul_le_mul_of_nonneg_left hlog_le hfac_nn)

/-! ## 4. Universal Level-`n` Stern–Brocot Renormalised Brox Cycle Cascade -/

private theorem periodic_circuit_lowerSB_valley_floors
    (U V : List Bool) (hsb : IsLowerSternBrocotPair U V)
    (hU_ones : 1 ≤ shortcutOnes U) (hV_ones : 1 ≤ shortcutOnes V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length) (hV_sup : 2 ^ V.length < 3 ^ shortcutOnes V)
    (hdrift_lt : shortcutWordDrift U < 2 ^ (V.length - 1) * 3 ^ shortcutOnes U)
    (circuits : List (ℕ × ℕ)) (hc_ne : 1 ≤ circuits.length)
    (hne : ∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2)
    (x : ℕ → ℕ) (hx_per : ∀ k, x (k + (circuitWord U V circuits).length) = x k)
    (hstep : ∀ k, IsCollatzStep
      (wordAt (circuitWord U V circuits) (k % (circuitWord U V circuits).length))
      (x k) (x (k + 1))) :
    ∀ r < circuits.length,
      2 ^ (V.length - 1) * 3 ^ ((circuits[r]!).2 * shortcutOnes U) + shortcutWordDrift U ≤
        (2 ^ U.length - 3 ^ shortcutOnes U) * x (circuitValleyOffset U V circuits (r + 1)) ∧
      shortcutWordDrift U ≤
        (2 ^ U.length - 3 ^ shortcutOnes U) * x (circuitValleyOffset U V circuits (r + 1)) := by
  intro r hr
  have hget_r : circuits[r]! = circuits[r] := by simp [hr]
  rw [hget_r]
  set w := circuitWord U V circuits
  have hstep_w : ∀ k < w.length, IsCollatzStep (wordAt w k) (x k) (x (k + 1)) := by
    intro k hk; simpa [Nat.mod_eq_of_lt hk] using hstep k
  set off := circuitValleyOffset U V circuits r
  set b_r := (circuits[r]).1
  set a_r := (circuits[r]).2
  have hne_r := hne _ (List.getElem_mem hr)
  have hj_succ := circuitValleyOffset_succ_add (U := U) (V := V) hr
  set nxt := (r + 1) % circuits.length
  have hnxt_lt : nxt < circuits.length := Nat.mod_lt _ hc_ne
  set b_next := (circuits[nxt]).1
  set x_sub : ℕ → ℕ := fun k => x (off + b_r * V.length + k)
  have hstep_win : ∀ k < (repeatBlock U a_r ++ repeatBlock V b_next).length,
      IsCollatzStep (wordAt (repeatBlock U a_r ++ repeatBlock V b_next) k)
        (x_sub k) (x_sub (k + 1)) := by
    intro k hk
    have hUa_len : (repeatBlock U a_r).length = a_r * U.length := repeatBlock_length U a_r
    have hVb_next_len : (repeatBlock V b_next).length = b_next * V.length :=
      repeatBlock_length V b_next
    by_cases hk1 : k < a_r * U.length
    · have hslice := circuitWord_step_slice circuits r hr x hstep_w
      have hVb_len : (repeatBlock V b_r).length = b_r * V.length := repeatBlock_length V b_r
      have hidx : b_r * V.length + k < (repeatBlock V b_r ++ repeatBlock U a_r).length := by
        rw [List.length_append, hVb_len, hUa_len]; omega
      have hs := hslice (b_r * V.length + k) hidx
      have hwat_l : wordAt (repeatBlock V b_r ++ repeatBlock U a_r) (b_r * V.length + k) =
          wordAt (repeatBlock U a_r) k := by
        rw [wordAt_append_ge (by omega : (repeatBlock V b_r).length ≤ b_r * V.length + k),
          hVb_len, Nat.add_sub_cancel_left]
      have hwat_r : wordAt (repeatBlock U a_r ++ repeatBlock V b_next) k =
          wordAt (repeatBlock U a_r) k := by
        rw [wordAt_append_lt (by omega : k < (repeatBlock U a_r).length)]
      rw [hwat_l] at hs
      rw [hwat_r]
      simpa [x_sub, Nat.add_assoc] using hs
    · set t := k - a_r * U.length
      have ht_lt : t < b_next * V.length := by
        rw [List.length_append, hUa_len, hVb_next_len] at hk
        omega
      have hwat_r : wordAt (repeatBlock U a_r ++ repeatBlock V b_next) k =
          wordAt (repeatBlock V b_next) t := by
        rw [wordAt_append_ge (by omega : (repeatBlock U a_r).length ≤ k), hUa_len]
      rw [hwat_r]
      by_cases hr1 : r + 1 < circuits.length
      · have hnxt_eq : nxt = r + 1 := Nat.mod_eq_of_lt hr1
        have hslice_n := circuitWord_step_slice circuits (r + 1) hr1 x hstep_w
        have hb_n_eq : b_next = (circuits[r + 1]).1 := by simp [b_next, hnxt_eq]
        have ht_len : t < (repeatBlock V b_next).length := by rw [hVb_next_len]; exact ht_lt
        have ht_tot : t < (repeatBlock V (circuits[r + 1]).1 ++
            repeatBlock U (circuits[r + 1]).2).length := by
          rw [List.length_append, repeatBlock_length, ← hb_n_eq]; omega
        have hs := hslice_n t ht_tot
        have hwat_l : wordAt (repeatBlock V (circuits[r + 1]).1 ++
            repeatBlock U (circuits[r + 1]).2) t = wordAt (repeatBlock V b_next) t := by
          rw [← hb_n_eq, wordAt_append_lt ht_len]
        rw [hwat_l] at hs
        have hpos1 : circuitValleyOffset U V circuits (r + 1) + t = off + b_r * V.length + k := by
          have ht_add : a_r * U.length + t = k := Nat.add_sub_of_le (Nat.le_of_not_lt hk1)
          rw [hj_succ]
          dsimp only [off, b_r, a_r] at ht_add ⊢
          omega
        have hpos2 : circuitValleyOffset U V circuits (r + 1) + t + 1 =
            off + b_r * V.length + (k + 1) := by
          rw [hpos1]; ring
        dsimp only [x_sub]
        rw [← hpos1, ← hpos2]
        exact hs
      · have hr1_eq : r + 1 = circuits.length := by omega
        have hnxt_eq : nxt = 0 := by simp [nxt, hr1_eq]
        have hslice0 := circuitWord_step_slice circuits 0 hc_ne x hstep_w
        have hb_n_eq : b_next = (circuits[0]).1 := by simp [b_next, hnxt_eq]
        have ht_len : t < (repeatBlock V b_next).length := by rw [hVb_next_len]; exact ht_lt
        have ht_tot : t < (repeatBlock V (circuits[0]).1 ++
            repeatBlock U (circuits[0]).2).length := by
          rw [List.length_append, repeatBlock_length, ← hb_n_eq]; omega
        have hs := hslice0 t ht_tot
        have hwat_l : wordAt (repeatBlock V (circuits[0]).1 ++
            repeatBlock U (circuits[0]).2) t = wordAt (repeatBlock V b_next) t := by
          rw [← hb_n_eq, wordAt_append_lt ht_len]
        rw [hwat_l] at hs
        simp only [circuitValleyOffset, Nat.zero_add] at hs
        have hlen_succ : off + (b_r * V.length + a_r * U.length) = w.length := by
          dsimp only [off, b_r, a_r]
          rw [← hj_succ, hr1_eq, circuitValleyOffset_len]
        have ht_add : a_r * U.length + t = k := Nat.add_sub_of_le (Nat.le_of_not_lt hk1)
        have hpos1 : off + b_r * V.length + k = t + w.length := by omega
        have hpos2 : off + b_r * V.length + (k + 1) = (t + 1) + w.length := by omega
        dsimp only [x_sub]
        rw [hpos1, hpos2, hx_per t, hx_per (t + 1)]
        exact hs
  have hne_nxt := hne _ (List.getElem_mem (Nat.mod_lt (r + 1) hc_ne))
  have hm := multirun_lower_sternBrocot_valley_bounds U V hsb hU_ones hV_ones hU_sub hV_sup
    hdrift_lt a_r b_next hne_r.2 hne_nxt.1 x_sub hstep_win
  have hy_eq : x_sub (a_r * U.length) = x (circuitValleyOffset U V circuits (r + 1)) := by
    dsimp only [x_sub]; rw [hj_succ, Nat.add_assoc]
  rw [hy_eq] at hm
  exact ⟨hm.1, hm.2.1⟩

private theorem multirun_circuit_cascade_aux
    (U V : List Bool) (hsb : IsLowerSternBrocotPair U V)
    (hU_ones : 1 ≤ shortcutOnes U) (hV_ones : 1 ≤ shortcutOnes V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length) (hV_sup : 2 ^ V.length < 3 ^ shortcutOnes V)
    (hdrift_lt : shortcutWordDrift U < 2 ^ (V.length - 1) * 3 ^ shortcutOnes U)
    (circuits : List (ℕ × ℕ)) (hc_ne : 1 ≤ circuits.length)
    (hne : ∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2)
    (x : ℕ → ℕ)
    (hx_per : ∀ k, x (k + (circuitWord U V circuits).length) = x k)
    (hstep : ∀ k, IsCollatzStep
      (wordAt (circuitWord U V circuits) (k % (circuitWord U V circuits).length))
      (x k) (x (k + 1)))
    (W_cap : ℕ)
    (hW0_cap : (3 ^ shortcutOnes V - 2 ^ V.length) * x 0 + shortcutWordDrift V ≤ W_cap) :
    let w := circuitWord U V circuits
    let γV := ((shortcutOnes V : ℝ) * Real.log 3) / ((V.length : ℝ) * Real.log 2)
    let DU : ℕ := 2 ^ U.length - 3 ^ shortcutOnes U
    (w.length : ℝ) ≤
      (circuits.length : ℝ) *
        (γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ) / Real.log 2 +
          (U.length : ℝ) * (Real.log (DU : ℝ) + γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ)) /
            ((shortcutOnes U : ℝ) * Real.log 3)) := by
  set w := circuitWord U V circuits
  set W := fun z : ℕ => (3 ^ shortcutOnes V - 2 ^ V.length) * z + shortcutWordDrift V
  set γV := ((shortcutOnes V : ℝ) * Real.log 3) / ((V.length : ℝ) * Real.log 2)
  set DU : ℕ := 2 ^ U.length - 3 ^ shortcutOnes U
  have hU_len : 1 ≤ U.length := le_trans hU_ones (shortcutOnes_le_length U)
  have hV_len : 1 ≤ V.length := le_trans hV_ones (shortcutOnes_le_length V)
  have hstep_w : ∀ k < w.length, IsCollatzStep (wordAt w k) (x k) (x (k + 1)) := by
    intro k hk; simpa [Nat.mod_eq_of_lt hk] using hstep k
  have hfloors := periodic_circuit_lowerSB_valley_floors U V hsb hU_ones hV_ones hU_sub hV_sup
    hdrift_lt circuits hc_ne hne x hx_per hstep
  have hcas := circuit_valley_log_cascade U V circuits hc_ne hV_len hV_ones hU_sub hV_sup
    hne x hstep_w (fun r hr => (hfloors r hr).2)
  have hγ_ge_1 : 1 ≤ γV := hcas.1
  have hlogW0_pos : 0 < Real.log (W (x 0) : ℝ) := hcas.2.1
  have hW0_pos : 0 < W (x 0) := by
    dsimp only [W]
    have hdV : 1 ≤ shortcutWordDrift V := shortcutOnes_pos_imp_drift_pos V hV_ones
    omega
  have hlogW_cap : Real.log (W (x 0) : ℝ) ≤ Real.log (W_cap : ℝ) :=
    Real.log_le_log (by exact_mod_cast hW0_pos) (by exact_mod_cast hW0_cap)
  have hlogWcap_nn : 0 ≤ Real.log (W_cap : ℝ) := le_trans hlogW0_pos.le hlogW_cap
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hDU_posR : (0 : ℝ) < (DU : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hU_sub
  have hDU_ge_1 : (1 : ℝ) ≤ (DU : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hU_sub
  have hlogDU_nn : 0 ≤ Real.log (DU : ℝ) := Real.log_nonneg hDU_ge_1
  have hU1_log3_pos : (0 : ℝ) < (shortcutOnes U : ℝ) * Real.log 3 :=
    mul_pos (by exact_mod_cast hU_ones) hlog3_pos
  have hterm : ∀ r ∈ Finset.range circuits.length,
      (((circuits[r]!).1 * V.length + (circuits[r]!).2 * U.length : ℕ) : ℝ) ≤
        γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ) / Real.log 2 +
          (U.length : ℝ) * (Real.log (DU : ℝ) + γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ)) /
            ((shortcutOnes U : ℝ) * Real.log 3) := by
    intro r hr
    have hr_lt : r < circuits.length := Finset.mem_range.mp hr
    have hget : circuits[r]! = circuits[r] := by simp [hr_lt]
    rw [hget]
    set b_r := (circuits[r]).1
    set a_r := (circuits[r]).2
    have hbr_log := hcas.2.2.2 r hr_lt
    rw [hget] at hbr_log
    have hγ_pow_r : γV ^ r ≤ γV ^ (circuits.length - 1) := pow_le_pow_right₀ hγ_ge_1 (by omega)
    have hbr_real : (b_r : ℝ) * (V.length : ℝ) ≤
        γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ) / Real.log 2 := by
      refine (le_div_iff₀ hlog2_pos).mpr ?_
      have h1 := le_trans hbr_log (mul_le_mul_of_nonneg_right hγ_pow_r hlogW0_pos.le)
      have h2 := mul_le_mul_of_nonneg_left hlogW_cap (by positivity : 0 ≤ γV ^ (circuits.length - 1))
      exact le_trans h1 h2
    have hfl_r := (hfloors r hr_lt).1
    rw [hget] at hfl_r
    have h3pow_le : 3 ^ (a_r * shortcutOnes U) ≤ DU * W (x (circuitValleyOffset U V circuits (r + 1))) := by
      have h1_le : 1 ≤ 2 ^ (V.length - 1) := Nat.one_le_pow _ _ (by decide)
      have hW_ge_y : x (circuitValleyOffset U V circuits (r + 1)) ≤
          W (x (circuitValleyOffset U V circuits (r + 1))) := by
        dsimp only [W]
        have hd : 1 ≤ shortcutWordDrift V := shortcutOnes_pos_imp_drift_pos V hV_ones
        have hdiff : 1 ≤ 3 ^ shortcutOnes V - 2 ^ V.length := by omega
        nlinarith
      have hDU_eq : DU = 2 ^ U.length - 3 ^ shortcutOnes U := rfl
      rw [← hDU_eq] at hfl_r
      have ha_eq : circuits[r].2 = a_r := rfl
      rw [ha_eq] at hfl_r
      have hle_pow : 3 ^ (a_r * shortcutOnes U) ≤ 2 ^ (V.length - 1) * 3 ^ (a_r * shortcutOnes U) := by
        simpa using Nat.mul_le_mul_right (3 ^ (a_r * shortcutOnes U)) h1_le
      have h3le : 3 ^ (a_r * shortcutOnes U) ≤ DU * x (circuitValleyOffset U V circuits (r + 1)) := by
        omega
      exact le_trans h3le (Nat.mul_le_mul_left DU hW_ge_y)
    have hW_nxt_pos : 0 < W (x (circuitValleyOffset U V circuits (r + 1))) := by
      dsimp only [W]
      have hd : 1 ≤ shortcutWordDrift V := shortcutOnes_pos_imp_drift_pos V hV_ones
      omega
    have hlog3_pow : (a_r : ℝ) * (shortcutOnes U : ℝ) * Real.log 3 ≤
        Real.log (DU : ℝ) + Real.log (W (x (circuitValleyOffset U V circuits (r + 1))) : ℝ) := by
      have hpowR : ((3 ^ (a_r * shortcutOnes U) : ℕ) : ℝ) ≤
          (DU : ℝ) * (W (x (circuitValleyOffset U V circuits (r + 1))) : ℝ) := by
        exact_mod_cast h3pow_le
      have hW_posR : (0 : ℝ) < (W (x (circuitValleyOffset U V circuits (r + 1))) : ℝ) := by
        exact_mod_cast hW_nxt_pos
      have hl := Real.log_le_log (by positivity) hpowR
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul,
        Real.log_mul hDU_posR.ne' hW_posR.ne'] at hl
      linarith
    have hlogW_nxt : Real.log (W (x (circuitValleyOffset U V circuits (r + 1))) : ℝ) ≤
        γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ) := by
      by_cases hr1 : r + 1 < circuits.length
      · have hw1 := hcas.2.2.1 (r + 1) hr1.le
        have hγ_pow1 : γV ^ (r + 1) ≤ γV ^ (circuits.length - 1) :=
          pow_le_pow_right₀ hγ_ge_1 (by omega)
        have h1 := le_trans hw1 (mul_le_mul_of_nonneg_right hγ_pow1 hlogW0_pos.le)
        exact le_trans h1 (mul_le_mul_of_nonneg_left hlogW_cap (by positivity))
      · have hr1_eq : r + 1 = circuits.length := by omega
        have hx_cyc : x (circuitValleyOffset U V circuits (r + 1)) = x 0 := by
          rw [hr1_eq, circuitValleyOffset_len]
          simpa using hx_per 0
        rw [hx_cyc]
        have h1_le_γ : 1 ≤ γV ^ (circuits.length - 1) := one_le_pow₀ hγ_ge_1
        calc Real.log (W (x 0) : ℝ) ≤ 1 * Real.log (W_cap : ℝ) := by linarith
          _ ≤ γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ) :=
              mul_le_mul_of_nonneg_right h1_le_γ hlogWcap_nn
    have har_real : (a_r : ℝ) * (U.length : ℝ) ≤
        (U.length : ℝ) * (Real.log (DU : ℝ) + γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ)) /
          ((shortcutOnes U : ℝ) * Real.log 3) := by
      have ha_le : (a_r : ℝ) ≤
          (Real.log (DU : ℝ) + γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ)) /
            ((shortcutOnes U : ℝ) * Real.log 3) := by
        refine (le_div_iff₀ hU1_log3_pos).mpr ?_
        calc (a_r : ℝ) * ((shortcutOnes U : ℝ) * Real.log 3)
            = (a_r : ℝ) * (shortcutOnes U : ℝ) * Real.log 3 := by ring
          _ ≤ Real.log (DU : ℝ) + γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ) := by linarith
      calc (a_r : ℝ) * (U.length : ℝ)
          ≤ ((Real.log (DU : ℝ) + γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ)) /
              ((shortcutOnes U : ℝ) * Real.log 3)) * (U.length : ℝ) :=
              mul_le_mul_of_nonneg_right ha_le (Nat.cast_nonneg _)
        _ = (U.length : ℝ) * (Real.log (DU : ℝ) + γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ)) /
              ((shortcutOnes U : ℝ) * Real.log 3) := by ring
    push_cast
    linarith
  have hsum_le := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
  have hlen_sum : (w.length : ℝ) =
      ∑ r ∈ Finset.range circuits.length,
        (((circuits[r]!).1 * V.length + (circuits[r]!).2 * U.length : ℕ) : ℝ) := by
    dsimp only [w]
    rw [circuitWord_length, list_sum_map_eq_finset_sum, Nat.cast_sum]
  linarith

/-- **Universal Level-`n` Stern–Brocot Renormalised Brox Cycle Cascade:**
for **any** lower Stern–Brocot convergent pair `(U, V)` (`1 ≤ |U|₁`, `1 ≤ |V|₁`, `3^|U|₁ < 2^|U|`,
`2^|V| < 3^|V|₁`, `d_U < 2^(|V|-1) * 3^|U|₁`), **any** two-logarithm measure `HasLogMeasure 2 3 C κ`
(`0 < C ≤ K`), and **any** positive `w.length`-periodic trajectory on `w = circuitWord U V circuits`
(`1 ≤ m := circuits.length`, `∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2`, `3^|w|₁ < 2^|w|`):
with `W_cap := (3^|V|₁ - 2^|V|) * (2 ^ max |U| |V| * (K * w.length ^ (κ + 1))) + d_V`,
`γ_V := (|V|₁ * log 3) / (|V| * log 2)`, and `D_U := 2^|U| - 3^|U|₁`:
`w.length ≤ m * (γ_V^(m-1) * log W_cap / log 2 + |U| * (log D_U + γ_V^(m-1) * log W_cap) / (|U|₁ * log 3))`. -/
theorem renormalized_sternBrocot_brox_cycle_bound
    (K κ : ℕ) (C : ℝ) (hC_pos : 0 < C) (hC_le : C ≤ (K : ℝ)) (hmeas : HasLogMeasure 2 3 C κ)
    (U V : List Bool) (hsb : IsLowerSternBrocotPair U V)
    (hU_ones : 1 ≤ shortcutOnes U) (hV_ones : 1 ≤ shortcutOnes V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length) (hV_sup : 2 ^ V.length < 3 ^ shortcutOnes V)
    (hdrift_lt : shortcutWordDrift U < 2 ^ (V.length - 1) * 3 ^ shortcutOnes U)
    (circuits : List (ℕ × ℕ)) (hc_ne : 1 ≤ circuits.length)
    (hne : ∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2)
    (hratio : 3 ^ shortcutOnes (circuitWord U V circuits) <
      2 ^ (circuitWord U V circuits).length)
    (x : ℕ → ℕ)
    (hx_per : ∀ k, x (k + (circuitWord U V circuits).length) = x k)
    (hstep : ∀ k, IsCollatzStep
      (wordAt (circuitWord U V circuits) (k % (circuitWord U V circuits).length))
      (x k) (x (k + 1))) :
    let w := circuitWord U V circuits
    let γV := ((shortcutOnes V : ℝ) * Real.log 3) / ((V.length : ℝ) * Real.log 2)
    let DU : ℕ := 2 ^ U.length - 3 ^ shortcutOnes U
    let W_cap := (3 ^ shortcutOnes V - 2 ^ V.length) *
      (2 ^ max U.length V.length * (K * w.length ^ (κ + 1))) + shortcutWordDrift V
    (w.length : ℝ) ≤
      (circuits.length : ℝ) *
        (γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ) / Real.log 2 +
          (U.length : ℝ) * (Real.log (DU : ℝ) + γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ)) /
            ((shortcutOnes U : ℝ) * Real.log 3)) := by
  set w := circuitWord U V circuits
  have hU_len : 1 ≤ U.length := le_trans hU_ones (shortcutOnes_le_length U)
  have hV_len : 1 ≤ V.length := le_trans hV_ones (shortcutOnes_le_length V)
  have hw_ones : 1 ≤ shortcutOnes w := by
    dsimp only [w]; rw [circuitWord_shortcutOnes]
    cases circuits with
    | nil => simp at hc_ne
    | cons p rest =>
      simp only [List.map_cons, List.sum_cons]
      have hne0 := hne p (by simp)
      have hpos_p : 1 ≤ p.1 * shortcutOnes V := Nat.mul_pos hne0.1 hV_ones
      omega
  have hx_pos := periodic_collatz_pos_of_ones_pos w hw_ones x hstep
  obtain ⟨r₀, hr₀_lt, _, h3xr₀_le⟩ := gen_log_measure_cycle_min_poly_bound (a := 2) (b := 3)
    (K := K) (κ := κ) (by decide) (by decide) hC_pos hC_le hmeas w hw_ones hratio x hx_pos
    hx_per (fun k => isCollatzStep_to_genAffine (hstep k))
  have hxr₀_le : x r₀ ≤ K * w.length ^ (κ + 1) := by omega
  have hfloors := periodic_circuit_lowerSB_valley_floors U V hsb hU_ones hV_ones hU_sub hV_sup
    hdrift_lt circuits hc_ne hne x hx_per hstep
  obtain ⟨j₀, hj₀_lt, hj₀_le⟩ := circuit_cycle_exists_valley_le_mul_min U V circuits hc_ne
    hU_len hV_len hV_ones hU_sub hV_sup hne x hx_pos hx_per hstep (fun r hr => (hfloors r hr).2)
    r₀ hr₀_lt
  set off := circuitValleyOffset U V circuits j₀
  set c' := rotateCircuits j₀ circuits
  set w' := circuitWord U V c'
  have hw'_eq : w' = rotateWordLeft off w :=
    (rotateWordLeft_circuitValleyOffset U V j₀ circuits hj₀_lt.le).symm
  have hw'_len : w'.length = w.length := by rw [hw'_eq, rotateWordLeft_length]
  have hc'_len : c'.length = circuits.length := rotateCircuits_length j₀ circuits
  have hc'_ne : 1 ≤ c'.length := by omega
  have hc'_pos : ∀ c ∈ c', 1 ≤ c.1 ∧ 1 ≤ c.2 := fun c hc =>
    hne c (mem_rotateCircuits_iff.mp hc)
  let x' : ℕ → ℕ := fun k => x (off + k)
  have hx'_per : ∀ k, x' (k + w'.length) = x' k := fun k => by
    dsimp only [x']
    rw [hw'_len, ← Nat.add_assoc, hx_per]
  have hstep' : ∀ k, IsCollatzStep (wordAt w' (k % w'.length)) (x' k) (x' (k + 1)) := by
    intro k
    have hw_pos : 0 < w.length := Nat.lt_of_lt_of_le hw_ones (shortcutOnes_le_length w)
    have hmod_lt : k % w'.length < w.length := by rw [← hw'_len]; exact Nat.mod_lt k (by omega)
    have hwat : wordAt w' (k % w'.length) = wordAt w ((off + k) % w.length) := by
      calc wordAt w' (k % w'.length)
          = wordAt (rotateWordLeft off w) (k % w'.length) := by rw [hw'_eq]
        _ = wordAt w (((k % w'.length) + off) % w.length) := wordAt_rotateWordLeft off hmod_lt
        _ = wordAt w ((off + k) % w.length) := by
            rw [hw'_len, Nat.add_comm (k % w.length) off, Nat.add_mod_mod]
    rw [hwat]
    simpa [x', Nat.add_assoc] using hstep (off + k)
  set W_cap := (3 ^ shortcutOnes V - 2 ^ V.length) *
    (2 ^ max U.length V.length * (K * w.length ^ (κ + 1))) + shortcutWordDrift V
  have hW0_cap : (3 ^ shortcutOnes V - 2 ^ V.length) * x' 0 + shortcutWordDrift V ≤ W_cap := by
    dsimp only [x', W_cap]
    rw [Nat.add_zero]
    have hmul : x off ≤ 2 ^ max U.length V.length * (K * w.length ^ (κ + 1)) :=
      le_trans hj₀_le (Nat.mul_le_mul_left _ hxr₀_le)
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hmul) _
  have hcas := multirun_circuit_cascade_aux U V hsb hU_ones hV_ones hU_sub hV_sup hdrift_lt
    c' hc'_ne hc'_pos x' hx'_per hstep' W_cap hW0_cap
  dsimp only at hcas
  rwa [hw'_len, hc'_len] at hcas

/-- **Level-2 Unconditional `{01, 011}^*` Renormalised Brox Cycle Exclusion (`γ₂ ≈ 1.05664`):**
every positive periodic Collatz cycle in `{[false, true], [false, true, true]}^*` violating the
Level-2 Renormalised Brox growth bound under `κ = 14` Padé (`K = 15 * 10^55`) is impossible. -/
theorem mech01_011_renormalized_brox_no_cycle
    (circuits : List (ℕ × ℕ)) (hc_ne : 1 ≤ circuits.length)
    (hne : ∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2)
    (hratio : 3 ^ shortcutOnes (circuitWord [false, true] [false, true, true] circuits) <
      2 ^ (circuitWord [false, true] [false, true, true] circuits).length)
    (hlt :
      let w := circuitWord [false, true] [false, true, true] circuits
      let γV := ((2 : ℝ) * Real.log 3) / ((3 : ℝ) * Real.log 2)
      let W_cap : ℕ := 1 * (8 * (15 * 10 ^ 55 * w.length ^ 15)) + 10
      (circuits.length : ℝ) *
        (γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ) / Real.log 2 +
          (2 : ℝ) * (Real.log ((1 : ℕ) : ℝ) + γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ)) /
            ((1 : ℝ) * Real.log 3)) < (w.length : ℝ)) :
    ∀ x : ℕ → ℕ,
      (∀ k, x (k + (circuitWord [false, true] [false, true, true] circuits).length) = x k) →
      (∀ k, IsCollatzStep
        (wordAt (circuitWord [false, true] [false, true, true] circuits)
          (k % (circuitWord [false, true] [false, true, true] circuits).length))
        (x k) (x (k + 1))) →
      False := by
  intro x hx_per hstep
  have hsb : IsLowerSternBrocotPair [false, true] [false, true, true] := .right (.left .base)
  have hspecs : shortcutOnes [false, true] = 1 ∧ shortcutOnes [false, true, true] = 2 ∧
      3 ^ 1 < 2 ^ ([false, true] : List Bool).length ∧
      2 ^ ([false, true, true] : List Bool).length < 3 ^ 2 ∧
      shortcutWordDrift [false, true] < 2 ^ (3 - 1) * 3 ^ 1 ∧
      shortcutWordDrift [false, true, true] = 10 ∧
      2 ^ ([false, true] : List Bool).length - 3 ^ 1 = 1 ∧
      3 ^ 2 - 2 ^ ([false, true, true] : List Bool).length = 1 ∧
      2 ^ max ([false, true] : List Bool).length ([false, true, true] : List Bool).length = 8 := by
    decide
  have hbd := renormalized_sternBrocot_brox_cycle_bound (15 * 10 ^ 55) 14 (15 * (10 : ℝ) ^ 55)
    (by positivity) (by norm_num) pade_kappa14_hasLogMeasure [false, true] [false, true, true] hsb
    (by omega) (by omega) (by rw [hspecs.1]; exact hspecs.2.2.1)
    (by rw [hspecs.2.1]; exact hspecs.2.2.2.1) (by rw [hspecs.1]; exact hspecs.2.2.2.2.1)
    circuits hc_ne hne hratio x hx_per hstep
  dsimp only at hbd hlt
  have hlen2 : ([false, true] : List Bool).length = 2 := rfl
  have hlen3 : ([false, true, true] : List Bool).length = 3 := rfl
  rw [hspecs.1, hspecs.2.1, hspecs.2.2.2.2.2.1, hspecs.2.2.2.2.2.2.1,
    hspecs.2.2.2.2.2.2.2.1, hspecs.2.2.2.2.2.2.2.2, hlen2, hlen3] at hbd
  norm_num at hbd hlt
  linarith

/-- **Level-3 Unconditional `{c27List, c19List}^*` Renormalised Brox Cycle Exclusion (`γ₃ ≈ 1.00103`):**
every positive periodic Collatz cycle in `{c27List, c19List}^*` violating the Level-3 Renormalised
Brox growth bound under `κ = 14` Padé (`K = 15 * 10^55`) is impossible. -/
theorem c27_c19_renormalized_brox_no_cycle
    (circuits : List (ℕ × ℕ)) (hc_ne : 1 ≤ circuits.length)
    (hne : ∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2)
    (hratio : 3 ^ shortcutOnes (circuitWord c27List c19List circuits) <
      2 ^ (circuitWord c27List c19List circuits).length)
    (hlt :
      let w := circuitWord c27List c19List circuits
      let γV := ((12 : ℝ) * Real.log 3) / ((19 : ℝ) * Real.log 2)
      let DU : ℕ := 2 ^ 27 - 3 ^ 17
      let W_cap : ℕ := (3 ^ 12 - 2 ^ 19) *
        (2 ^ 27 * (15 * 10 ^ 55 * w.length ^ 15)) + shortcutWordDrift c19List
      (circuits.length : ℝ) *
        (γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ) / Real.log 2 +
          (27 : ℝ) * (Real.log (DU : ℝ) + γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ)) /
            ((17 : ℝ) * Real.log 3)) < (w.length : ℝ)) :
    ∀ x : ℕ → ℕ,
      (∀ k, x (k + (circuitWord c27List c19List circuits).length) = x k) →
      (∀ k, IsCollatzStep
        (wordAt (circuitWord c27List c19List circuits)
          (k % (circuitWord c27List c19List circuits).length))
        (x k) (x (k + 1))) →
      False := by
  intro x hx_per hstep
  have hs := c27_c19_list_specs
  have hsb : IsLowerSternBrocotPair c27List c19List := cf_tower_levels_sternBrocot_witnesses.2.1
  have h19_sup : 2 ^ c19List.length < 3 ^ shortcutOnes c19List := by
    rw [hs.2.2.1, hs.2.2.2.1]; decide
  have hdrift_lt : shortcutWordDrift c27List < 2 ^ (c19List.length - 1) * 3 ^ shortcutOnes c27List := by
    rw [hs.2.1, hs.2.2.1]
    have h1 := hs.2.2.2.2.2.2.2
    omega
  have hbd := renormalized_sternBrocot_brox_cycle_bound (15 * 10 ^ 55) 14 (15 * (10 : ℝ) ^ 55)
    (by positivity) (by norm_num) pade_kappa14_hasLogMeasure c27List c19List hsb
    (by rw [hs.2.1]; decide) (by rw [hs.2.2.2.1]; decide)
    (by rw [hs.1, hs.2.1]; exact hs.2.2.2.2.1) h19_sup hdrift_lt
    circuits hc_ne hne hratio x hx_per hstep
  dsimp only at hbd hlt
  rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1] at hbd
  simp only [show max 27 19 = 27 by decide, show 14 + 1 = 15 by decide, Nat.cast_ofNat] at hbd
  linarith

/-- **Level-4 Unconditional `{c485List, c84List}^*` Renormalised Brox Cycle Exclusion (`γ₄ ≈ 1.000036`):**
every positive periodic Collatz cycle in `{c485List, c84List}^*` violating the Level-4 Renormalised
Brox growth bound under `κ = 14` Padé (`K = 15 * 10^55`) is impossible. -/
theorem c485_c84_renormalized_brox_no_cycle
    (circuits : List (ℕ × ℕ)) (hc_ne : 1 ≤ circuits.length)
    (hne : ∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2)
    (hratio : 3 ^ shortcutOnes (circuitWord c485List c84List circuits) <
      2 ^ (circuitWord c485List c84List circuits).length)
    (hlt :
      let w := circuitWord c485List c84List circuits
      let γV := ((53 : ℝ) * Real.log 3) / ((84 : ℝ) * Real.log 2)
      let DU : ℕ := 2 ^ 485 - 3 ^ 306
      let W_cap : ℕ := (3 ^ 53 - 2 ^ 84) *
        (2 ^ 485 * (15 * 10 ^ 55 * w.length ^ 15)) + shortcutWordDrift c84List
      (circuits.length : ℝ) *
        (γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ) / Real.log 2 +
          (485 : ℝ) * (Real.log (DU : ℝ) + γV ^ (circuits.length - 1) * Real.log (W_cap : ℝ)) /
            ((306 : ℝ) * Real.log 3)) < (w.length : ℝ)) :
    ∀ x : ℕ → ℕ,
      (∀ k, x (k + (circuitWord c485List c84List circuits).length) = x k) →
      (∀ k, IsCollatzStep
        (wordAt (circuitWord c485List c84List circuits)
          (k % (circuitWord c485List c84List circuits).length))
        (x k) (x (k + 1))) →
      False := by
  intro x hx_per hstep
  have hs := c485_c84_fast_specs
  have h485_ones : shortcutOnes c485List = 306 := (fastOnesDrift_fst c485List).symm.trans hs.2.1
  have h84_ones : shortcutOnes c84List = 53 := (fastOnesDrift_fst c84List).symm.trans hs.2.2.2.1
  have h485_dr : shortcutWordDrift c485List = (fastOnesDrift c485List).2 :=
    (fastOnesDrift_snd c485List).symm
  have hsb : IsLowerSternBrocotPair c485List c84List := cf_tower_levels_sternBrocot_witnesses.2.2
  have hdrift_lt : shortcutWordDrift c485List <
      2 ^ (c84List.length - 1) * 3 ^ shortcutOnes c485List := by
    rw [hs.2.2.1, show 84 - 1 = 83 by decide, h485_ones, h485_dr]
    have hD_pos : 0 < 2 ^ 485 - 3 ^ 306 := Nat.sub_pos_of_lt hs.2.2.2.2.1
    have h92_pos : 0 < 2 ^ 92 * (2 ^ 485 - 3 ^ 306) :=
      Nat.mul_pos (Nat.pow_pos (by decide)) hD_pos
    exact lt_of_lt_of_le (Nat.lt_add_of_pos_left h92_pos) hs.2.2.2.2.2.2.2.2
  have hbd := renormalized_sternBrocot_brox_cycle_bound (15 * 10 ^ 55) 14 (15 * (10 : ℝ) ^ 55)
    (by positivity) (by norm_num) pade_kappa14_hasLogMeasure c485List c84List hsb
    (by rw [h485_ones]; decide) (by rw [h84_ones]; decide)
    (by rw [hs.1, h485_ones]; exact hs.2.2.2.2.1)
    (by rw [hs.2.2.1, h84_ones]; exact hs.2.2.2.2.2.1)
    hdrift_lt circuits hc_ne hne hratio x hx_per hstep
  dsimp only at hbd hlt
  rw [hs.1, h485_ones, hs.2.2.1, h84_ones] at hbd
  simp only [show max 485 84 = 485 by decide, show 14 + 1 = 15 by decide, Nat.cast_ofNat] at hbd
  linarith

private lemma mul_pow_split (k b m n s : ℕ) (h : m + n = s) :
    k * b ^ s = (k * b ^ m) * b ^ n := by
  subst h
  rw [Nat.pow_add, Nat.mul_assoc]

private lemma le_three_mul (n : ℕ) : n ≤ 3 * n := by omega

private lemma two_le_two_pow (n : ℕ) (hn : 1 ≤ n) : 2 ≤ 2 ^ n := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  simpa only [pow_one] using this

private lemma two_pow_mul_eq (a b c : ℕ) (h : a + b = c) : 2 ^ a * 2 ^ b = 2 ^ c := by
  subst h
  rw [← Nat.pow_add]

private lemma two_pow_add_one_le (n : ℕ) : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by
  rw [Nat.pow_succ, mul_two]
  exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by decide)) _

private lemma two_pow_double_lt (n m : ℕ) (h : n + 1 < m) : 2 ^ n + 2 ^ n < 2 ^ m := by
  rw [← two_mul, ← Nat.pow_succ']
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) h

private lemma two_pow_lt_two_pow (m n : ℕ) (h : m < n) : 2 ^ m < 2 ^ n :=
  Nat.pow_lt_pow_right (by decide : 1 < 2) h

private lemma two_pow_sq (n m : ℕ) (h : n * 2 = m) : (2 ^ n) ^ 2 = 2 ^ m := by
  subst h
  rw [← Nat.pow_mul]

private lemma nat_sq_lt_two_pow_double (a n m : ℕ) (h : a < 2 ^ n) (hm : n * 2 < m) :
    a ^ 2 < 2 ^ m :=
  lt_trans (lt_of_lt_of_eq (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0))
    (two_pow_sq n (n * 2) rfl)) (two_pow_lt_two_pow (n * 2) m hm)

private lemma pow2_mul20_eq (n m : ℕ) (h : n + 19 = m) :
    2 ^ n * 2 ^ 20 = 2 * 2 ^ m := by
  subst h
  have h20 : 2 ^ 20 = 2 ^ 19 * 2 := by decide
  rw [h20, ← Nat.mul_assoc, ← Nat.pow_add, Nat.mul_comm]

private lemma real_log_two_pow (n : ℕ) : Real.log ((2 ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log 2 := by
  rw [Nat.cast_pow, Real.log_pow]
  norm_num

private theorem level0_nonvacuity_witness_aux :
    (let c0 : List (ℕ × ℕ) := [(630, 370)]
     let w0 := circuitWord [false] [true] c0
     w0.length = 1000 ∧ shortcutOnes w0 = 630 ∧ 2 ^ 27 < cycleDen w0 ∧
     ∀ x : ℕ → ℕ, (∀ k, x (k + w0.length) = x k) →
       (∀ k, IsCollatzStep (wordAt w0 (k % w0.length)) (x k) (x (k + 1))) → False) := by
  set c0 : List (ℕ × ℕ) := [(630, 370)]
  set w0 := circuitWord [false] [true] c0
  have hw0_len : w0.length = 1000 := by
    dsimp only [w0, c0]; rw [circuitWord_length]; decide
  have hw0_ones : shortcutOnes w0 = 630 := by
    dsimp only [w0, c0]; rw [level0_circuitWord_shortcutOnes]; decide
  have hpow0 : 3 ^ 630 < 2 ^ 1000 ∧ 2 ^ 27 < 2 ^ 1000 - 3 ^ 630 := by
    have h21 : 3 ^ 21 * 4 < 5 * 2 ^ 33 := by decide
    have hcub : 64 * 3 ^ 63 < 125 * 2 ^ 99 := by
      have h1 := Nat.pow_lt_pow_left h21 (by decide : 3 ≠ 0)
      have hl : (3 ^ 21 * 4) ^ 3 = 64 * 3 ^ 63 := by
        rw [Nat.mul_pow, ← Nat.pow_mul, mul_comm _ 64]
      have hr : (5 * 2 ^ 33) ^ 3 = 125 * 2 ^ 99 := by
        rw [Nat.mul_pow, ← Nat.pow_mul]
      rw [hl, hr] at h1
      exact h1
    have h63_sharp : 128 * 3 ^ 63 < 125 * 2 ^ 100 := by
      have h2 := Nat.mul_lt_mul_of_pos_left hcub (by decide : 0 < 2)
      have hl : 2 * (64 * 3 ^ 63) = 128 * 3 ^ 63 := by ring
      have hr : 2 * (125 * 2 ^ 99) = 125 * 2 ^ 100 := by
        rw [mul_left_comm, ← Nat.pow_succ']
      rw [hl, hr] at h2
      exact h2
    have h63 : 3 ^ 63 < 2 ^ 100 := by
      have h1 : 125 * 3 ^ 63 < 128 * 3 ^ 63 :=
        Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      have h2 := lt_trans h1 h63_sharp
      exact Nat.lt_of_mul_lt_mul_left h2
    have h567 : 3 ^ 567 < 2 ^ 900 := by
      have h1 := Nat.pow_lt_pow_left h63 (by decide : 9 ≠ 0)
      rw [show (567 : ℕ) = 63 * 9 by rfl, show (900 : ℕ) = 100 * 9 by rfl, Nat.pow_mul, Nat.pow_mul]
      exact h1
    have h630_sharp : 128 * 3 ^ 630 < 125 * 2 ^ 1000 := by
      have h1 := Nat.mul_lt_mul'' h63_sharp h567
      rw [mul_pow_split 128 3 63 567 630 rfl, mul_pow_split 125 2 100 900 1000 rfl]
      exact h1
    have h630 : 3 ^ 630 < 2 ^ 1000 := by
      have h1 : 125 * 3 ^ 630 < 128 * 3 ^ 630 :=
        Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      exact Nat.lt_of_mul_lt_mul_left (lt_trans h1 h630_sharp)
    have hgap : 2 ^ 27 < 2 ^ 1000 - 3 ^ 630 := by
      have h27 : 128 * 2 ^ 27 < 3 * 2 ^ 1000 := by
        have h34 : 128 * 2 ^ 27 = 2 ^ 34 := by
          rw [show (128 : ℕ) = 2 ^ 7 by rfl, ← Nat.pow_add]
        have hlt : 2 ^ 34 < 2 ^ 1000 := two_pow_lt_two_pow 34 1000 (by decide)
        have hmul : 2 ^ 1000 ≤ 3 * 2 ^ 1000 := le_three_mul (2 ^ 1000)
        rw [h34]
        exact lt_of_lt_of_le hlt hmul
      have hsum : 128 * (3 ^ 630 + 2 ^ 27) < 128 * 2 ^ 1000 := by
        calc 128 * (3 ^ 630 + 2 ^ 27)
            = 128 * 3 ^ 630 + 128 * 2 ^ 27 := mul_add 128 (3 ^ 630) (2 ^ 27)
          _ < 125 * 2 ^ 1000 + 3 * 2 ^ 1000 := Nat.add_lt_add h630_sharp h27
          _ = 128 * 2 ^ 1000 := by rw [← add_mul]
      have hlt := Nat.lt_of_mul_lt_mul_left hsum
      exact Nat.lt_sub_iff_add_lt.mpr (by rw [add_comm]; exact hlt)
    exact ⟨h630, hgap⟩
  have hden0 : 2 ^ 27 < cycleDen w0 := by
    unfold cycleDen; rw [hw0_len, hw0_ones]; exact hpow0.2
  refine ⟨hw0_len, hw0_ones, hden0, ?_⟩
  intro x hx_per hstep
  have hbd := effective_brox_level0_cycle_bound c0 (by decide)
    (fun c hc => by simp only [c0, List.mem_singleton] at hc; subst hc; decide)
    (by rw [hw0_len, hw0_ones]; exact hpow0.1) x hx_per hstep
  dsimp only at hbd
  rw [hw0_len] at hbd
  simp only [c0, List.length_singleton, Nat.sub_self, pow_zero, Nat.cast_one, mul_one] at hbd
  have h10_54 : 10 ^ 54 < 2 ^ 180 := by
    have h1 := Nat.pow_lt_pow_left (by decide : 10 ^ 3 < 2 ^ 10) (by decide : 18 ≠ 0)
    rw [← Nat.pow_mul, ← Nat.pow_mul] at h1
    exact h1
  have h1000_15 : 1000 ^ 15 < 2 ^ 150 := by
    have h1 := Nat.pow_lt_pow_left (by decide : 1000 < 2 ^ 10) (by decide : 15 ≠ 0)
    rw [← Nat.pow_mul] at h1
    exact h1
  have h50 : 50 * 10 ^ 54 < 2 ^ 186 := by
    have h1 := Nat.mul_lt_mul_of_pos_left h10_54 (by decide : 0 < 50)
    have h2 : 50 * 2 ^ 180 < 64 * 2 ^ 180 :=
      Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    have h3 : 64 * 2 ^ 180 = 2 ^ 186 := by
      rw [show (64 : ℕ) = 2 ^ 6 by rfl, ← Nat.pow_add]
    exact h3 ▸ lt_trans h1 h2
  have hprod : 5 * 10 ^ 55 * 1000 ^ 15 < 2 ^ 336 := by
    have heq : 5 * 10 ^ 55 * 1000 ^ 15 = (50 * 10 ^ 54) * 1000 ^ 15 := by
      rw [show (55 : ℕ) = 1 + 54 by rfl, Nat.pow_add, pow_one, ← mul_assoc 5 10 (10 ^ 54),
        show (5 * 10 : ℕ) = 50 by rfl]
    have h2 := Nat.mul_lt_mul'' h50 h1000_15
    rw [heq]
    exact lt_of_lt_of_eq h2 (two_pow_mul_eq 186 150 336 rfl)
  have hbase : 5 * 10 ^ 55 * 1000 ^ 15 + 1 < 2 ^ 337 :=
    lt_of_lt_of_le (Nat.add_lt_add_right hprod 1) (two_pow_add_one_le 336)
  have hpow_nat : (5 * 10 ^ 55 * 1000 ^ 15 + 1) ^ 2 < 2 ^ 1000 :=
    nat_sq_lt_two_pow_double (5 * 10 ^ 55 * 1000 ^ 15 + 1) 337 1000 hbase (by decide)
  have hl := Real.log_lt_log (Nat.cast_pos.mpr (Nat.pow_pos (Nat.succ_pos _))) (Nat.cast_lt.mpr hpow_nat)
  rw [Nat.cast_pow, Real.log_pow, real_log_two_pow 1000] at hl
  have h2R : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have h1000R : ((1000 : ℕ) : ℝ) = 1000 := by norm_num
  rw [h2R, h1000R] at hl
  rw [h1000R] at hbd
  change 2 * Real.log ((5 * 10 ^ 55 * 1000 ^ 15 + 1 : ℕ) : ℝ) < 1000 * Real.log 2 at hl
  linarith

private theorem level3_nonvacuity_witness_aux :
    (let c3 : List (ℕ × ℕ) := [(1, 40), (1, 40)]
     let w3 := circuitWord c27List c19List c3
     w3.length = 2198 ∧ shortcutOnes w3 = 1384 ∧ 2 ^ 27 < cycleDen w3 ∧
     ∀ x : ℕ → ℕ, (∀ k, x (k + w3.length) = x k) →
       (∀ k, IsCollatzStep (wordAt w3 (k % w3.length)) (x k) (x (k + 1))) → False) := by
  set c3 : List (ℕ × ℕ) := [(1, 40), (1, 40)]
  set w3 := circuitWord c27List c19List c3
  have hs := c27_c19_list_specs
  have hw3_len : w3.length = 2198 := by
    dsimp only [w3, c3]; rw [circuitWord_length, hs.1, hs.2.2.1]; decide
  have hw3_ones : shortcutOnes w3 = 1384 := by
    dsimp only [w3, c3]; rw [circuitWord_shortcutOnes, hs.2.1, hs.2.2.2.1]; decide
  have hpow3 : 3 ^ 1384 < 2 ^ 2198 ∧ 2 ^ 27 < 2 ^ 2198 - 3 ^ 1384 := by
    have h3_17_33 : 3 ^ 17 * 33 < 2 ^ 32 := by decide
    have h33_23 : 2 * 32 ^ 23 < 33 ^ 23 := by decide
    have h23 : 2 * (3 ^ 17) ^ 23 < 2 ^ (23 * 27) := by
      have h1 : 2 * 32 ^ 23 * (3 ^ 17) ^ 23 < 33 ^ 23 * (3 ^ 17) ^ 23 :=
        Nat.mul_lt_mul_of_pos_right h33_23 (by positivity)
      have h2 : (3 ^ 17 * 33) ^ 23 < (2 ^ 32) ^ 23 := Nat.pow_lt_pow_left h3_17_33 (by decide)
      have hl1 : 2 * 32 ^ 23 * (3 ^ 17) ^ 23 = (2 * (3 ^ 17) ^ 23) * (2 ^ 5) ^ 23 := by
        rw [show (32 : ℕ) = 2 ^ 5 by rfl]; ring
      have hr1 : 33 ^ 23 * (3 ^ 17) ^ 23 = (3 ^ 17 * 33) ^ 23 := by
        rw [Nat.mul_pow, mul_comm]
      have hr2 : (2 ^ 32) ^ 23 = (2 ^ (23 * 27)) * (2 ^ 5) ^ 23 := by
        have h5 : (2 ^ 32) ^ 23 = (2 ^ 27 * 2 ^ 5) ^ 23 := by
          rw [← Nat.pow_add]
        rw [h5, Nat.mul_pow, ← Nat.pow_mul, mul_comm 27 23]
      rw [hl1, hr1] at h1
      rw [hr2] at h2
      exact Nat.lt_of_mul_lt_mul_right (lt_trans h1 h2)
    have h17 : (3 ^ 17) ^ 17 < 2 ^ (17 * 27) := by
      have h1 := Nat.pow_lt_pow_left hs.2.2.2.2.1 (by decide : 17 ≠ 0)
      have h2 : (2 ^ 27) ^ 17 = 2 ^ (17 * 27) := by rw [← Nat.pow_mul, mul_comm 27 17]
      exact lt_of_lt_of_eq h1 h2
    have h680 : 2 * 3 ^ 680 < 2 ^ 1080 := by
      have h1 := Nat.mul_lt_mul'' h23 h17
      have hl : 2 * 3 ^ 680 = (2 * (3 ^ 17) ^ 23) * (3 ^ 17) ^ 17 := by
        rw [mul_assoc (2 : ℕ) ((3 ^ 17) ^ 23) ((3 ^ 17) ^ 17), ← pow_add,
          show (23 + 17 : ℕ) = 40 by rfl, ← Nat.pow_mul, show (17 * 40 : ℕ) = 680 by rfl]
      have hr : 2 ^ 1080 = 2 ^ (23 * 27) * 2 ^ (17 * 27) := by
        rw [← Nat.pow_add]
      rw [hl, hr]
      exact h1
    have h12 : 3 ^ 12 < 2 ^ 20 := by decide
    have h692 : 3 ^ 692 < 2 ^ 1099 := by
      have h1 := Nat.mul_lt_mul'' h680 h12
      rw [← mul_pow_split 2 3 680 12 692 rfl, pow2_mul20_eq 1080 1099 rfl] at h1
      exact Nat.lt_of_mul_lt_mul_left h1
    have h1384 : 3 ^ 1384 < 2 ^ 2198 := by
      have h1 := Nat.pow_lt_pow_left h692 (by decide : 2 ≠ 0)
      have hl : 3 ^ 1384 = (3 ^ 692) ^ 2 := by rw [← Nat.pow_mul]
      have hr : 2 ^ 2198 = (2 ^ 1099) ^ 2 := by rw [← Nat.pow_mul]
      rw [hl, hr]
      exact h1
    have hgap : 2 ^ 27 < 2 ^ 2198 - 3 ^ 1384 := by
      have h1099 : 2 ≤ 2 ^ 1099 := two_le_two_pow 1099 (by decide)
      have h27 : 2 ^ 27 < 2 ^ 1099 := two_pow_lt_two_pow 27 1099 (by decide)
      set k := 2 ^ 1099 - 1
      have hk1 : k + 1 = 2 ^ 1099 := Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) h1099)
      have hk_pos : 1 ≤ k := by omega
      have hle : 3 ^ 692 ≤ k := by omega
      have hsq : (3 ^ 692) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hle 2
      have h3eq : 3 ^ 1384 = (3 ^ 692) ^ 2 := by rw [← Nat.pow_mul]
      have h2198 : 2 ^ 2198 = (k + 1) ^ 2 := by rw [hk1, ← Nat.pow_mul]
      have hquad : k ^ 2 + (k + 1) < (k + 1) ^ 2 := by
        rw [show (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 by ring]
        omega
      omega
    exact ⟨h1384, hgap⟩
  have hden3 : 2 ^ 27 < cycleDen w3 := by
    unfold cycleDen; rw [hw3_len, hw3_ones]; exact hpow3.2
  refine ⟨hw3_len, hw3_ones, hden3, ?_⟩
  have hlt3 :
      (c3.length : ℝ) *
        ((((12 : ℝ) * Real.log 3) / ((19 : ℝ) * Real.log 2)) ^ (c3.length - 1) *
            Real.log (((3 ^ 12 - 2 ^ 19) * (2 ^ 27 * (15 * 10 ^ 55 * w3.length ^ 15)) +
              shortcutWordDrift c19List : ℕ) : ℝ) / Real.log 2 +
          (27 : ℝ) * (Real.log ((2 ^ 27 - 3 ^ 17 : ℕ) : ℝ) +
            (((12 : ℝ) * Real.log 3) / ((19 : ℝ) * Real.log 2)) ^ (c3.length - 1) *
              Real.log (((3 ^ 12 - 2 ^ 19) * (2 ^ 27 * (15 * 10 ^ 55 * w3.length ^ 15)) +
                shortcutWordDrift c19List : ℕ) : ℝ)) /
            ((17 : ℝ) * Real.log 3)) < (w3.length : ℝ) := by
    rw [hw3_len]
    simp only [c3, List.length_cons, List.length_nil, Nat.add_one_sub_one, pow_one]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hlog2_lb : (0.692 : ℝ) < Real.log 2 := by
      have hexp2 : (Real.exp 1) ^ 9 < (2 : ℝ) ^ 13 := by
        have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        have h2 : (Real.exp 1) ^ 9 < (2.7182818286 : ℝ) ^ 9 :=
          pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide)
        have h3 : (2.7182818286 : ℝ) ^ 9 < (2 : ℝ) ^ 13 := by norm_num
        exact lt_trans h2 h3
      have h13 : 9 < 13 * Real.log 2 := by
        have hl := Real.log_lt_log (by positivity) hexp2
        rw [Real.log_pow, Real.log_exp, Real.log_pow] at hl
        simpa using hl
      linarith
    have hdiff_log : 12 * Real.log 3 - 19 * Real.log 2 ≤ (7153 : ℝ) / 524288 := by
      have hpos : (0 : ℝ) < (531441 : ℝ) / 524288 := by positivity
      have hle := Real.log_le_sub_one_of_pos hpos
      have h12 : Real.log ((531441 : ℝ) / 524288) = 12 * Real.log 3 - 19 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num),
          show (531441 : ℝ) = 3 ^ 12 by norm_num,
          show (524288 : ℝ) = 2 ^ 19 by norm_num,
          Real.log_pow, Real.log_pow]
        ring
      linarith
    set γ := ((12 : ℝ) * Real.log 3) / ((19 : ℝ) * Real.log 2)
    have hγ_ub : γ < 1.002 := by
      have hden_pos : (0 : ℝ) < 19 * Real.log 2 := mul_pos (by norm_num) hlog2_pos
      have h1 : γ - 1 = (12 * Real.log 3 - 19 * Real.log 2) / (19 * Real.log 2) := by
        dsimp only [γ]; field_simp [hden_pos.ne']
      have hstep1 : (7153 : ℝ) / 524288 < (0.002 : ℝ) * (19 * 0.692) := by norm_num
      have hstep2 : (0.002 : ℝ) * (19 * 0.692) < (0.002 : ℝ) * (19 * Real.log 2) := by linarith
      have hnum_le : 12 * Real.log 3 - 19 * Real.log 2 < (0.002 : ℝ) * (19 * Real.log 2) :=
        lt_of_le_of_lt hdiff_log (lt_trans hstep1 hstep2)
      have h2 : γ - 1 < 0.002 := h1 ▸ (div_lt_iff₀ hden_pos).mpr hnum_le
      linarith
    have hlog3_gt : 3 * Real.log 2 < 2 * Real.log 3 := by
      have hl := Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) ^ 3 < (3 : ℝ) ^ 2)
      rw [Real.log_pow, Real.log_pow] at hl
      exact hl
    have hdc19 : shortcutWordDrift c19List < 2 ^ 30 := by
      rw [← fastOnesDrift_snd c19List]
      decide
    set Wcap3 : ℕ := (3 ^ 12 - 2 ^ 19) * (2 ^ 27 * (15 * 10 ^ 55 * 2198 ^ 15)) +
      shortcutWordDrift c19List
    have h10_54' : 10 ^ 54 < 2 ^ 180 := by
      have h1 := Nat.pow_lt_pow_left (by decide : 10 ^ 3 < 2 ^ 10) (by decide : 18 ≠ 0)
      rw [← Nat.pow_mul, ← Nat.pow_mul] at h1
      exact h1
    have h150' : 15 * 10 ^ 55 < 2 ^ 188 := by
      have heq : 15 * 10 ^ 55 = 150 * 10 ^ 54 := by
        rw [show (55 : ℕ) = 1 + 54 by rfl, Nat.pow_add, ← mul_assoc]; rfl
      have h1 := Nat.mul_lt_mul_of_pos_left h10_54' (by decide : 0 < 150)
      have h2 : 150 * 2 ^ 180 < 256 * 2 ^ 180 :=
        Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      have h3 : 256 * 2 ^ 180 = 2 ^ 188 := by
        rw [show (256 : ℕ) = 2 ^ 8 by rfl, ← Nat.pow_add]
      rw [heq]
      exact h3 ▸ lt_trans h1 h2
    have h2198_15 : 2198 ^ 15 < 2 ^ 180 := by
      have h1 := Nat.pow_lt_pow_left (by decide : 2198 < 2 ^ 12) (by decide : 15 ≠ 0)
      rwa [← Nat.pow_mul] at h1
    have h312 : 3 ^ 12 - 2 ^ 19 < 2 ^ 13 := by decide
    have hWcap_lt : Wcap3 < 2 ^ 412 := by
      have hprod1 : 15 * 10 ^ 55 * 2198 ^ 15 < 2 ^ 368 :=
        lt_of_lt_of_eq (Nat.mul_lt_mul'' h150' h2198_15) (two_pow_mul_eq 188 180 368 rfl)
      have hprod2 : 2 ^ 27 * (15 * 10 ^ 55 * 2198 ^ 15) < 2 ^ 395 :=
        lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left hprod1 (by decide)) (two_pow_mul_eq 27 368 395 rfl)
      have hprod3 : (3 ^ 12 - 2 ^ 19) * (2 ^ 27 * (15 * 10 ^ 55 * 2198 ^ 15)) < 2 ^ 408 :=
        lt_of_lt_of_eq (Nat.mul_lt_mul'' h312 hprod2) (two_pow_mul_eq 13 395 408 rfl)
      have h230 : 2 ^ 30 < 2 ^ 408 := two_pow_lt_two_pow 30 408 (by decide)
      have h2408 : 2 ^ 408 + 2 ^ 408 < 2 ^ 412 := two_pow_double_lt 408 412 (by decide)
      exact lt_trans (Nat.add_lt_add hprod3 (lt_trans hdc19 h230)) h2408
    have hWcap_pos : 0 < Wcap3 := by
      dsimp only [Wcap3]
      have h531 : 0 < 3 ^ 12 - 2 ^ 19 := by decide
      have h2198_pos : 0 < 2198 ^ 15 := Nat.pow_pos (by decide)
      have h10_pos : 0 < 10 ^ 55 := Nat.pow_pos (by decide)
      have h15_pos : 0 < 15 * 10 ^ 55 * 2198 ^ 15 :=
        Nat.mul_pos (Nat.mul_pos (by decide) h10_pos) h2198_pos
      have h27_pos : 0 < 2 ^ 27 * (15 * 10 ^ 55 * 2198 ^ 15) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) h15_pos
      exact Nat.add_pos_left (Nat.mul_pos h531 h27_pos) _
    have hWcap_log : Real.log (Wcap3 : ℝ) < 412 * Real.log 2 := by
      have hpos : (0 : ℝ) < (Wcap3 : ℝ) := Nat.cast_pos.mpr hWcap_pos
      have hl := Real.log_lt_log hpos (Nat.cast_lt.mpr hWcap_lt)
      rw [real_log_two_pow 412, show ((412 : ℕ) : ℝ) = 412 by norm_num] at hl
      exact hl
    have hDU_lt : 2 ^ 27 - 3 ^ 17 < 2 ^ 23 := by decide
    have hDU_log : Real.log ((2 ^ 27 - 3 ^ 17 : ℕ) : ℝ) < 23 * Real.log 2 := by
      have hltR : ((2 ^ 27 - 3 ^ 17 : ℕ) : ℝ) < (2 : ℝ) ^ 23 := by exact_mod_cast hDU_lt
      have hl := Real.log_lt_log (by positivity) hltR
      rwa [Real.log_pow] at hl
    have hWcap_log_nn : 0 ≤ Real.log (Wcap3 : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr hWcap_pos)
    have hmul_W : γ * Real.log (Wcap3 : ℝ) < (1.002 : ℝ) * (412 * Real.log 2) :=
      mul_lt_mul' hγ_ub.le hWcap_log hWcap_log_nn (by norm_num)
    have hmul_W2 : γ * Real.log (Wcap3 : ℝ) < 413 * Real.log 2 :=
      lt_trans hmul_W (by linarith : (1.002 : ℝ) * (412 * Real.log 2) < 413 * Real.log 2)
    have hterm1 : γ * Real.log (Wcap3 : ℝ) / Real.log 2 < 413 :=
      (div_lt_iff₀ hlog2_pos).mpr hmul_W2
    have hterm2 : (27 : ℝ) * (Real.log ((2 ^ 27 - 3 ^ 17 : ℕ) : ℝ) +
        γ * Real.log (Wcap3 : ℝ)) / ((17 : ℝ) * Real.log 3) < 462 := by
      have hden : (0 : ℝ) < (17 : ℝ) * Real.log 3 := by positivity
      refine (div_lt_iff₀ hden).mpr ?_
      have hsum_log : Real.log ((2 ^ 27 - 3 ^ 17 : ℕ) : ℝ) + γ * Real.log (Wcap3 : ℝ) <
          436 * Real.log 2 := by
        linarith
      have h27 : (27 : ℝ) * (Real.log ((2 ^ 27 - 3 ^ 17 : ℕ) : ℝ) + γ * Real.log (Wcap3 : ℝ)) <
          (27 : ℝ) * (436 * Real.log 2) := mul_lt_mul_of_pos_left hsum_log (by norm_num)
      linarith
    have hcomb : ((2 : ℕ) : ℝ) *
        (γ * Real.log (Wcap3 : ℝ) / Real.log 2 +
          (27 : ℝ) * (Real.log ((2 ^ 27 - 3 ^ 17 : ℕ) : ℝ) + γ * Real.log (Wcap3 : ℝ)) /
            ((17 : ℝ) * Real.log 3)) < ((2198 : ℕ) : ℝ) := by
      have hsum : γ * Real.log (Wcap3 : ℝ) / Real.log 2 +
          (27 : ℝ) * (Real.log ((2 ^ 27 - 3 ^ 17 : ℕ) : ℝ) + γ * Real.log (Wcap3 : ℝ)) /
            ((17 : ℝ) * Real.log 3) < 413 + 462 := add_lt_add hterm1 hterm2
      have h2mul : ((2 : ℕ) : ℝ) * (413 + 462) < ((2198 : ℕ) : ℝ) := by norm_num
      exact lt_trans (mul_lt_mul_of_pos_left hsum (by positivity)) h2mul
    exact hcomb
  exact c27_c19_renormalized_brox_no_cycle c3 (by decide)
    (fun c hc => by simp only [c3, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl <;> decide)
    (by rw [hw3_len, hw3_ones]; exact hpow3.1) hlt3

/-- **Non-Vacuity Witnesses (`> 2^27`, zero `native_decide`):**
exhibits explicit infinite-regime exclusions at both Level 0 (`S = 1000, A = 630, m = 1`) and
Level 3 `{c27List, c19List}^*` (`S = 2198, A = 1384, m = 2`), verifying `2^27 < cycleDen w`
and strict cycle exclusion for both witnesses. -/
theorem renormalized_brox_nonvacuity_witness :
    (let c0 : List (ℕ × ℕ) := [(630, 370)]
     let w0 := circuitWord [false] [true] c0
     w0.length = 1000 ∧ shortcutOnes w0 = 630 ∧ 2 ^ 27 < cycleDen w0 ∧
     ∀ x : ℕ → ℕ, (∀ k, x (k + w0.length) = x k) →
       (∀ k, IsCollatzStep (wordAt w0 (k % w0.length)) (x k) (x (k + 1))) → False) ∧
    (let c3 : List (ℕ × ℕ) := [(1, 40), (1, 40)]
     let w3 := circuitWord c27List c19List c3
     w3.length = 2198 ∧ shortcutOnes w3 = 1384 ∧ 2 ^ 27 < cycleDen w3 ∧
     ∀ x : ℕ → ℕ, (∀ k, x (k + w3.length) = x k) →
       (∀ k, IsCollatzStep (wordAt w3 (k % w3.length)) (x k) (x (k + 1))) → False) :=
  ⟨level0_nonvacuity_witness_aux, level3_nonvacuity_witness_aux⟩



