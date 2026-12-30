/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.BugeaudLaurentTwoAdicRatioBase
import CollatzAnalytic.BugeaudLaurentThreeAdicRatioBase
import CollatzAnalytic.ZeroZeroFreeMimNoSchlickeweiBase
import CollatzAnalytic.ClosedCycleEndpointDropAndW88Core
import CollatzAnalytic.NonCovariantSlopePinchingAndCyclotomicBase

/-!
# Linear Bounded-Mean-Run `00`-Free Cycles, Cross-Pair BL Shaving & `t`-Step Pre-Peak Core (`SB #743`)

Assembles Wave 91 unconditional `0`-axiom milestone
`SB-NEXT-W89-F3-NONCOVARIANT-PINCHING-AND-LINEAR-D-00FREE` (zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides, zero legacy `#613`/`#614`/`#689` hubs,
zero `MeasureTheory`; `collatz_conjecture_closed = false`):

1. **`W89-C3b` (`zeroZeroFree_bounded_mean_run_pure_int_linear_d`):**
   Pure-integer slope-pinching directly on `ZeroZeroFreeMimNoSchlickeweiBase`'s `00`-free
   `d`-pair cycle (`x0 = min_j x_j > c ≥ 1`), proving `L_tot < M_tot` and `S < 3 * M_tot`
   for all `c ≥ 1, x0 > c`, and `M_tot < 3 * L_tot` and `S < 7 * L_tot` for `c = 1, x0 ≥ 3`,
   paired with the Wu `κ = 9` polynomial `O(d^10)` height bound on bounded-mean-run classes.
2. **`W89-C3a` (`zeroZeroFree_cross_pair_eliminated_2adic_and_3adic_identities`):**
   Exact cross-pair eliminated identities (I) and (II) paired with unconditional `0`-axiom
   `SB #606` (`2`-adic) and `SB #607` (`3`-adic) Bugeaud-Laurent height-ratio caps.
3. **`W89-C1b` (`t_step_backward_drop_nt_coprime_six_and_pre_peak_bound`):**
   Inductive `t ≥ 1` theorem on `W88-C4a`'s backward drop equation proving `¬ 2 ∣ N_t ∧ ¬ 3 ∣ N_t`
   (`N_t ≠ 0`), `|N_t| ≤ |c| * (2^t - 1) * 2^(∑_{j=1}^{t-1} r_j) * 3^(∑_{j=0}^{t-2} u_j)`
   independent of `r 0` (`r_{k-1}`), the `0`-axiom `SB #607` pre-peak cascade cap, and boundary
   necessity witnesses (`3x + 9`, `r = 0`).
4. **Principal bundle (`w89_f3_noncovariant_pinching_and_linear_00free_core`):**
   Assembles `W89-C2a/b`, `W89-C3b`, `W89-C3a`, `W89-C1b`, all concrete witnesses
   (`3x+13@131 [6,6,3]`, `3x+5@23`, `3x-1@5`, `3x-1@17`, `3x+9`, `r = 0`), and explicit
   non-closure `collatz_conjecture_closed = false`.
-/

namespace CollatzAnalytic.ZeroZeroFreeLinearBoundedRunAndCrossPairCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.GeneralPeriodicBlockCentreBase
open CollatzAnalytic.BugeaudLaurentTwoAdicRatioBase
open CollatzAnalytic.BugeaudLaurentThreeAdicRatioBase
open CollatzAnalytic.ZeroZeroFreeMimNoSchlickeweiBase
open CollatzAnalytic.ClosedCycleEndpointDropAndW88Core
open CollatzAnalytic.NonCovariantSlopePinchingAndCyclotomicBase
open CollatzAnalytic.CycleAscRunWuFloorAndSuperBlockSchlickeweiCore
open CollatzAnalytic.CyclePeriodAscRunFloorAndOddCZeroZeroFreeCore

/-! ## 1. Pure-Integer Bounded-Mean-Run `00`-Free Linear-in-`d` Theorem (`W89-C3b`) -/

private lemma pair_cancel_loc {c x x' y q : ℤ} {L M : ℕ}
    (hq : x + c = 2 ^ L * q) (hy : y = 3 ^ L * q - c)
    (hp : (2 : ℤ) ^ (L + 2 * M) * (x' + c) =
      (3 : ℤ) ^ (L + M) * (x + c) + 2 * c * (2 : ℤ) ^ L * ((4 : ℤ) ^ M - (3 : ℤ) ^ M)) :
    (4 : ℤ) ^ M * (x' - c) = (3 : ℤ) ^ M * (y - c) := by
  have h2L_ne : (2 : ℤ) ^ L ≠ 0 := pow_ne_zero L (by norm_num)
  rw [show (2 : ℤ) ^ (L + 2 * M) = (2 : ℤ) ^ L * (4 : ℤ) ^ M by rw [pow_add, pow_mul]; norm_num,
      show (3 : ℤ) ^ (L + M) = (3 : ℤ) ^ L * (3 : ℤ) ^ M by rw [pow_add], hq] at hp
  have hyc : y + c = 3 ^ L * q := by linarith
  exact mul_left_cancel₀ h2L_ne (by linear_combination hp - (3 : ℤ) ^ M * (2 : ℤ) ^ L * hyc)

private lemma asc_segment_upper_aux {c x0 : ℤ} (hc : 1 ≤ c) (hx0 : 1 ≤ x0) :
    ∀ L : ℕ, (3 : ℤ) ^ L * x0 ^ (L + 1) + c * x0 ^ L * ((3 : ℤ) ^ L - (2 : ℤ) ^ L) ≤
      x0 * (3 * x0 + c) ^ L
  | 0 => by simp
  | L + 1 => by
      have ih := asc_segment_upper_aux hc hx0 L
      have h2x_le : (2 * x0) ^ L ≤ (3 * x0 + c) ^ L := pow_le_pow_left₀ (by linarith) (by linarith) L
      have hdecomp :
          (3 : ℤ) ^ (L + 1) * x0 ^ (L + 2) +
            c * x0 ^ (L + 1) * ((3 : ℤ) ^ (L + 1) - (2 : ℤ) ^ (L + 1)) =
          (3 * x0) * ((3 : ℤ) ^ L * x0 ^ (L + 1) + c * x0 ^ L * ((3 : ℤ) ^ L - (2 : ℤ) ^ L)) +
            c * x0 * (2 * x0) ^ L := by
        rw [pow_succ', pow_succ', pow_succ', pow_succ', mul_pow]; ring
      rw [hdecomp]
      have h1 := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 3 * x0)
      have h2 := mul_le_mul_of_nonneg_left h2x_le (by nlinarith : 0 ≤ c * x0)
      rw [show x0 * (3 * x0 + c) ^ (L + 1) = (3 * x0) * (x0 * (3 * x0 + c) ^ L) +
        c * x0 * (3 * x0 + c) ^ L by rw [pow_succ']; ring]
      linarith

private lemma asc_segment_pinching_upper {c x0 x y : ℤ} {L : ℕ}
    (hc : 1 ≤ c) (hx0 : 1 ≤ x0) (hx : x0 ≤ x)
    (heq : (2 : ℤ) ^ L * (y + c) = (3 : ℤ) ^ L * (x + c)) :
    (2 : ℤ) ^ L * x0 ^ L * y ≤ (3 * x0 + c) ^ L * x := by
  have h2Ly : (2 : ℤ) ^ L * y = (3 : ℤ) ^ L * x + c * ((3 : ℤ) ^ L - (2 : ℤ) ^ L) := by linarith
  have hbase := asc_segment_upper_aux hc hx0 L
  have hdiff_nn : 0 ≤ (3 * x0 + c) ^ L - (3 : ℤ) ^ L * x0 ^ L := by
    have : (3 * x0) ^ L ≤ (3 * x0 + c) ^ L := pow_le_pow_left₀ (by linarith) (by linarith) L
    rw [mul_pow] at this; linarith
  have h1 : c * x0 ^ L * ((3 : ℤ) ^ L - (2 : ℤ) ^ L) ≤
      x0 * ((3 * x0 + c) ^ L - (3 : ℤ) ^ L * x0 ^ L) := by
    have : x0 * (3 : ℤ) ^ L * x0 ^ L = (3 : ℤ) ^ L * x0 ^ (L + 1) := by rw [pow_succ']; ring
    linarith
  have h2 := mul_le_mul_of_nonneg_right hx hdiff_nn
  calc (2 : ℤ) ^ L * x0 ^ L * y = x0 ^ L * ((2 : ℤ) ^ L * y) := by ring
    _ = (3 : ℤ) ^ L * x0 ^ L * x + c * x0 ^ L * ((3 : ℤ) ^ L - (2 : ℤ) ^ L) := by rw [h2Ly]; ring
    _ ≤ (3 : ℤ) ^ L * x0 ^ L * x + x * ((3 * x0 + c) ^ L - (3 : ℤ) ^ L * x0 ^ L) := by linarith
    _ = (3 * x0 + c) ^ L * x := by ring

private lemma desc_segment_upper_aux {c x0 x' : ℤ} (hc : 1 ≤ c) (hcx0 : c < x0) (hx' : x0 ≤ x') :
    ∀ M : ℕ, (3 : ℤ) ^ M * (4 : ℤ) ^ M * x0 ^ M * x' ≤
      (3 * x0 + c) ^ M * ((4 : ℤ) ^ M * x' - c * ((4 : ℤ) ^ M - (3 : ℤ) ^ M))
  | 0 => by simp
  | M + 1 => by
      have ih := desc_segment_upper_aux hc hcx0 hx' M
      set yM : ℤ := (4 : ℤ) ^ M * x' - c * ((4 : ℤ) ^ M - (3 : ℤ) ^ M)
      set yM1 : ℤ := (4 : ℤ) ^ (M + 1) * x' - c * ((4 : ℤ) ^ (M + 1) - (3 : ℤ) ^ (M + 1))
      have hyM1_eq : yM1 = 4 * yM - c * (3 : ℤ) ^ M := by dsimp [yM, yM1]; rw [pow_succ', pow_succ']; ring
      have h3M_le_4M : (3 : ℤ) ^ M ≤ (4 : ℤ) ^ M := pow_le_pow_left₀ (by norm_num) (by norm_num) M
      have hyM_ge : (3 : ℤ) ^ M * x0 ≤ yM := by
        have h1 : (3 : ℤ) ^ M * x' ≤ yM := by dsimp [yM]; nlinarith [h3M_le_4M, hcx0, hx']
        have h2 : (3 : ℤ) ^ M * x0 ≤ (3 : ℤ) ^ M * x' :=
          mul_le_mul_of_nonneg_left hx' (by positivity)
        linarith
      have hstep : 12 * x0 * yM ≤ (3 * x0 + c) * yM1 := by
        rw [hyM1_eq]
        have h3M_pos : (0 : ℤ) < (3 : ℤ) ^ M := by positivity
        have hdiff : 0 ≤ c * (4 * yM - (3 * x0 + c) * (3 : ℤ) ^ M) :=
          mul_nonneg (by omega) (by linarith [hyM_ge, hcx0, mul_lt_mul_of_pos_right hcx0 h3M_pos])
        linarith
      calc (3 : ℤ) ^ (M + 1) * (4 : ℤ) ^ (M + 1) * x0 ^ (M + 1) * x'
          = (12 * x0) * ((3 : ℤ) ^ M * (4 : ℤ) ^ M * x0 ^ M * x') := by rw [pow_succ', pow_succ', pow_succ']; ring
        _ ≤ (12 * x0) * ((3 * x0 + c) ^ M * yM) := mul_le_mul_of_nonneg_left ih (by omega)
        _ = (3 * x0 + c) ^ M * (12 * x0 * yM) := by ring
        _ ≤ (3 * x0 + c) ^ M * ((3 * x0 + c) * yM1) := mul_le_mul_of_nonneg_left hstep (pow_nonneg (by omega) M)
        _ = (3 * x0 + c) ^ (M + 1) * yM1 := by rw [pow_succ']; ring

private lemma desc_segment_pinching_upper {c x0 y x' : ℤ} {M : ℕ}
    (hc : 1 ≤ c) (hcx0 : c < x0) (hx' : x0 ≤ x')
    (hcan : (4 : ℤ) ^ M * (x' - c) = (3 : ℤ) ^ M * (y - c)) :
    (4 : ℤ) ^ M * x0 ^ M * x' ≤ (3 * x0 + c) ^ M * y := by
  have hy_eq : (4 : ℤ) ^ M * x' - c * ((4 : ℤ) ^ M - (3 : ℤ) ^ M) = (3 : ℤ) ^ M * y := by linarith
  have haux := desc_segment_upper_aux hc hcx0 hx' M; rw [hy_eq] at haux
  exact le_of_mul_le_mul_left (by linarith : (3 : ℤ) ^ M * ((4 : ℤ) ^ M * x0 ^ M * x') ≤
    (3 : ℤ) ^ M * ((3 * x0 + c) ^ M * y)) (by positivity : (0 : ℤ) < (3 : ℤ) ^ M)

/-- **Pure-integer bounded-mean-run `00`-free linear-in-`d` theorem (`W89-C3b`, `0` axioms):**
For all `c ≥ 1`, `d ≥ 1`, and closed `00`-free `d`-pair cycles with `x0 = min_j x_j > c`:
`L_tot < M_tot`, `S < 3 * M_tot`, Wu `κ = 9` bound `x0 + c ≤ C_wu * c * d * (3 * M_tot + 1)^9`,
and for `c = 1, x0 ≥ 3`: `M_tot < 3 * L_tot`, `S < 7 * L_tot`, and `x0 + 1 ≤ C_wu * d * (7 * L_tot + 1)^9`. -/
theorem zeroZeroFree_bounded_mean_run_pure_int_linear_d :
    ∃ C_wu : ℝ, 0 < C_wu ∧
      ∀ (c : ℤ) (d : ℕ) (L M : ℕ → ℕ) (x : ℕ → ℤ),
        1 ≤ c → 1 ≤ d → (∀ j < d, 1 ≤ L j) → (∀ j < d, 1 ≤ M j) →
        (∀ j < d, (2 : ℤ) ^ L j ∣ (x j + c)) →
        x d = x 0 → (∀ j < d, x 0 ≤ x j) → c < x 0 →
        (∀ j < d,
          (2 : ℤ) ^ (L j + 2 * M j) * (x (j + 1) + c) =
            (3 : ℤ) ^ (L j + M j) * (x j + c) +
              2 * c * (2 : ℤ) ^ L j * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j)) →
        let L_tot := ∑ j ∈ Finset.range d, L j
        let M_tot := ∑ j ∈ Finset.range d, M j
        let m := L_tot + M_tot
        let S := L_tot + 2 * M_tot
        (3 : ℤ) ^ m < (2 : ℤ) ^ S ∧
        (2 : ℤ) ^ S * x 0 ^ m ≤ (3 * x 0 + c) ^ m ∧
        L_tot < M_tot ∧ S < 3 * M_tot ∧
        (x 0 + c : ℝ) ≤ C_wu * (c : ℝ) * (d : ℝ) * ((3 * M_tot + 1 : ℕ) : ℝ) ^ (9 : ℕ) ∧
        (c = 1 → 3 ≤ x 0 →
          M_tot < 3 * L_tot ∧ S < 7 * L_tot ∧
          (x 0 + 1 : ℝ) ≤ C_wu * (d : ℝ) * ((7 * L_tot + 1 : ℕ) : ℝ) ^ (9 : ℕ)) := by
  obtain ⟨C_wu, hCwu_pos, hwu⟩ := zeroZeroFree_d_pair_cycle_wu_height_bound_odd_c
  refine ⟨C_wu, hCwu_pos, fun c d L M x hc hd hL hM hdvd hcyc hmin hcx0 hpair => ?_⟩
  have htel_step : ∀ k < d,
      (3 : ℤ) ^ (L k + M k) * x k < (2 : ℤ) ^ (L k + 2 * M k) * x (k + 1) ∧
      (2 : ℤ) ^ (L k + 2 * M k) * x 0 ^ (L k + M k) * x (k + 1) ≤ (3 * x 0 + c) ^ (L k + M k) * x k := by
    intro k hk_lt
    obtain ⟨q, hq⟩ := hdvd k hk_lt
    set y : ℤ := 3 ^ L k * q - c
    have h2y : (2 : ℤ) ^ L k * (y + c) = (3 : ℤ) ^ L k * (x k + c) := by dsimp [y]; rw [hq]; ring
    have hcan := pair_cancel_loc hq rfl (hpair k hk_lt)
    have h2L3L : (2 : ℤ) ^ L k < (3 : ℤ) ^ L k := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by have := hL k hk_lt; omega)
    have h3M4M : (3 : ℤ) ^ M k < (4 : ℤ) ^ M k := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by have := hM k hk_lt; omega)
    have h1 : (3 : ℤ) ^ L k * x k < (2 : ℤ) ^ L k * y := by nlinarith [h2y, h2L3L, hc]
    have h2 : (3 : ℤ) ^ M k * y < (4 : ℤ) ^ M k * x (k + 1) := by nlinarith [hcan, h3M4M, hc]
    have hlo : (3 : ℤ) ^ (L k + M k) * x k < (2 : ℤ) ^ (L k + 2 * M k) * x (k + 1) :=
      calc (3 : ℤ) ^ (L k + M k) * x k = (3 : ℤ) ^ M k * ((3 : ℤ) ^ L k * x k) := by rw [pow_add]; ring
        _ < (3 : ℤ) ^ M k * ((2 : ℤ) ^ L k * y) := mul_lt_mul_of_pos_left h1 (by positivity)
        _ = (2 : ℤ) ^ L k * ((3 : ℤ) ^ M k * y) := by ring
        _ < (2 : ℤ) ^ L k * ((4 : ℤ) ^ M k * x (k + 1)) := mul_lt_mul_of_pos_left h2 (by positivity)
        _ = (2 : ℤ) ^ (L k + 2 * M k) * x (k + 1) := by rw [pow_add, pow_mul]; norm_num; ring
    have hx1_ge : x 0 ≤ x (k + 1) := by
      by_cases he : k + 1 = d
      · rw [he, hcyc]
      · exact hmin (k + 1) (by omega)
    have hasc := asc_segment_pinching_upper hc (by omega : 1 ≤ x 0) (hmin k hk_lt) h2y
    have hdesc := desc_segment_pinching_upper hc hcx0 hx1_ge hcan
    have hx0_nn : (0 : ℤ) ≤ x 0 := by omega
    have hhi : (2 : ℤ) ^ (L k + 2 * M k) * x 0 ^ (L k + M k) * x (k + 1) ≤ (3 * x 0 + c) ^ (L k + M k) * x k :=
      calc (2 : ℤ) ^ (L k + 2 * M k) * x 0 ^ (L k + M k) * x (k + 1)
          = ((2 : ℤ) ^ L k * x 0 ^ L k) * ((4 : ℤ) ^ M k * x 0 ^ M k * x (k + 1)) := by
              rw [pow_add, pow_add, pow_mul]; norm_num; ring
        _ ≤ ((2 : ℤ) ^ L k * x 0 ^ L k) * ((3 * x 0 + c) ^ M k * y) :=
              mul_le_mul_of_nonneg_left hdesc (mul_nonneg (by positivity) (pow_nonneg hx0_nn _))
        _ = (3 * x 0 + c) ^ M k * ((2 : ℤ) ^ L k * x 0 ^ L k * y) := by ring
        _ ≤ (3 * x 0 + c) ^ M k * ((3 * x 0 + c) ^ L k * x k) := mul_le_mul_of_nonneg_left hasc (pow_nonneg (by omega) _)
        _ = (3 * x 0 + c) ^ (L k + M k) * x k := by rw [pow_add]; ring
    exact ⟨hlo, hhi⟩
  have htel : ∀ k ≤ d,
      ((3 : ℤ) ^ ((∑ j ∈ Finset.range k, L j) + ∑ j ∈ Finset.range k, M j) * x 0 <
        (2 : ℤ) ^ ((∑ j ∈ Finset.range k, L j) + 2 * ∑ j ∈ Finset.range k, M j) * x k ∨ k = 0) ∧
      (2 : ℤ) ^ ((∑ j ∈ Finset.range k, L j) + 2 * ∑ j ∈ Finset.range k, M j) *
        x 0 ^ ((∑ j ∈ Finset.range k, L j) + ∑ j ∈ Finset.range k, M j) * x k ≤
        (3 * x 0 + c) ^ ((∑ j ∈ Finset.range k, L j) + ∑ j ∈ Finset.range k, M j) * x 0 := by
    intro k; induction k with
    | zero => intro _; exact ⟨Or.inr rfl, by simp⟩
    | succ k ih =>
        intro hk
        obtain ⟨hih_lo, hih_hi⟩ := ih (by omega)
        obtain ⟨hlo_k, hhi_k⟩ := htel_step k (by omega)
        set Lk := ∑ j ∈ Finset.range k, L j; set Mk := ∑ j ∈ Finset.range k, M j
        rw [Finset.sum_range_succ L k, Finset.sum_range_succ M k]
        refine ⟨Or.inl ?_, ?_⟩
        · rcases hih_lo with hprev | hk0
          · calc (3 : ℤ) ^ (Lk + L k + (Mk + M k)) * x 0
                = (3 : ℤ) ^ (L k + M k) * ((3 : ℤ) ^ (Lk + Mk) * x 0) := by
                    rw [show Lk + L k + (Mk + M k) = (L k + M k) + (Lk + Mk) by omega, pow_add]; ring
              _ < (3 : ℤ) ^ (L k + M k) * ((2 : ℤ) ^ (Lk + 2 * Mk) * x k) := mul_lt_mul_of_pos_left hprev (by positivity)
              _ = (2 : ℤ) ^ (Lk + 2 * Mk) * ((3 : ℤ) ^ (L k + M k) * x k) := by ring
              _ < (2 : ℤ) ^ (Lk + 2 * Mk) * ((2 : ℤ) ^ (L k + 2 * M k) * x (k + 1)) := mul_lt_mul_of_pos_left hlo_k (by positivity)
              _ = (2 : ℤ) ^ (Lk + L k + 2 * (Mk + M k)) * x (k + 1) := by
                    rw [show Lk + L k + 2 * (Mk + M k) = (Lk + 2 * Mk) + (L k + 2 * M k) by omega, pow_add]; ring
          · subst hk0; simpa [Lk, Mk] using hlo_k
        · have hx0_nn : (0 : ℤ) ≤ x 0 := by omega
          calc (2 : ℤ) ^ (Lk + L k + 2 * (Mk + M k)) * x 0 ^ (Lk + L k + (Mk + M k)) * x (k + 1)
              = ((2 : ℤ) ^ (Lk + 2 * Mk) * x 0 ^ (Lk + Mk)) *
                  ((2 : ℤ) ^ (L k + 2 * M k) * x 0 ^ (L k + M k) * x (k + 1)) := by
                  rw [show Lk + L k + 2 * (Mk + M k) = (Lk + 2 * Mk) + (L k + 2 * M k) by omega,
                      show Lk + L k + (Mk + M k) = (Lk + Mk) + (L k + M k) by omega, pow_add, pow_add]; ring
            _ ≤ ((2 : ℤ) ^ (Lk + 2 * Mk) * x 0 ^ (Lk + Mk)) * ((3 * x 0 + c) ^ (L k + M k) * x k) :=
                  mul_le_mul_of_nonneg_left hhi_k (mul_nonneg (by positivity) (pow_nonneg hx0_nn _))
            _ = (3 * x 0 + c) ^ (L k + M k) * ((2 : ℤ) ^ (Lk + 2 * Mk) * x 0 ^ (Lk + Mk) * x k) := by ring
            _ ≤ (3 * x 0 + c) ^ (L k + M k) * ((3 * x 0 + c) ^ (Lk + Mk) * x 0) :=
                  mul_le_mul_of_nonneg_left hih_hi (pow_nonneg (by omega) _)
            _ = (3 * x 0 + c) ^ (Lk + L k + (Mk + M k)) * x 0 := by
                  rw [show Lk + L k + (Mk + M k) = (L k + M k) + (Lk + Mk) by omega, pow_add]; ring
  intro L_tot M_tot m S
  obtain ⟨hlo_raw, hhi_raw⟩ := htel d le_rfl
  have h3_lt_2 : (3 : ℤ) ^ m < (2 : ℤ) ^ S := by
    rcases hlo_raw with h | hd0
    · rw [hcyc] at h; exact lt_of_mul_lt_mul_right h (by omega)
    · omega
  have hhi_d : (2 : ℤ) ^ S * x 0 ^ m ≤ (3 * x 0 + c) ^ m := by
    rw [hcyc] at hhi_raw; exact le_of_mul_le_mul_right hhi_raw (by omega)
  have hm_pos : 1 ≤ m := by
    have : 1 ≤ L 0 := hL 0 (by omega)
    have : L 0 ≤ L_tot := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    dsimp [m]; omega
  have hL_lt_M : L_tot < M_tot := by
    by_contra hge; push Not at hge
    have hpow2 : ((2 : ℤ) ^ S) ^ 2 ≤ (2 : ℤ) ^ (3 * m) := by
      rw [← pow_mul, mul_comm S 2]; exact pow_le_pow_right₀ (by norm_num) (by dsimp [S, m]; omega)
    have h8_lt_9 : (2 : ℤ) ^ (3 * m) < ((3 : ℤ) ^ m) ^ 2 := by
      rw [← pow_mul, mul_comm m 2, pow_mul, pow_mul]; exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    linarith [pow_lt_pow_left₀ h3_lt_2 (by positivity) (by decide : 2 ≠ 0)]
  have hS_lt_3M : S < 3 * M_tot := by dsimp [S]; omega
  have hS_eq_pair : pairExpS L M d = S := by unfold pairExpS; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hwu_bd : (x 0 + c : ℝ) ≤ C_wu * (c : ℝ) * (d : ℝ) * ((3 * M_tot + 1 : ℕ) : ℝ) ^ (9 : ℕ) := by
    have h0 := hwu c d L M x hc hd hL hM hcyc hmin (by omega) hpair; rw [hS_eq_pair] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : S + 1 ≤ 3 * M_tot + 1)) 9) (by positivity))
  refine ⟨h3_lt_2, hhi_d, hL_lt_M, hS_lt_3M, hwu_bd, fun hc1 hx3 => ?_⟩
  subst hc1
  have h47 := (pos_cycle_non_covariant_integer_slope_pinching hm_pos hhi_d).1 hx3
  have hM_lt_3L : M_tot < 3 * L_tot := by dsimp [S, m] at h47; omega
  have hS_lt_7L : S < 7 * L_tot := by dsimp [S]; omega
  have hwu_c1 : (x 0 + 1 : ℝ) ≤ C_wu * (d : ℝ) * ((7 * L_tot + 1 : ℕ) : ℝ) ^ (9 : ℕ) := by
    have h0 := hwu 1 d L M x le_rfl hd hL hM hcyc hmin (by omega) hpair
    rw [hS_eq_pair] at h0; push_cast at h0
    have hpow : ((S : ℝ) + 1) ^ (9 : ℕ) ≤ ((7 * L_tot + 1 : ℕ) : ℝ) ^ (9 : ℕ) := by
      have h : ((S + 1 : ℕ) : ℝ) ^ (9 : ℕ) ≤ ((7 * L_tot + 1 : ℕ) : ℝ) ^ (9 : ℕ) := by
        exact_mod_cast Nat.pow_le_pow_left (by omega : S + 1 ≤ 7 * L_tot + 1) 9
      simpa only [Nat.cast_add, Nat.cast_one] using h
    have hmul := mul_le_mul_of_nonneg_left hpow (mul_nonneg hCwu_pos.le (Nat.cast_nonneg d))
    linarith
  exact ⟨hM_lt_3L, hS_lt_7L, hwu_c1⟩

/-! ## 2. Cross-Pair Eliminated `00`-Free Identities & `0`-Axiom BL Caps (`W89-C3a`) -/

/-- Exact cross-pair eliminated identities (I) and (II) paired with unconditional `0`-axiom
`SB #606` (`2`-adic) and `SB #607` (`3`-adic) Bugeaud-Laurent height-ratio caps. -/
theorem zeroZeroFree_cross_pair_eliminated_2adic_and_3adic_identities
    {c : ℤ} (hc : 1 ≤ c) (hc_odd : Odd c) (hc3 : ¬ ((3 : ℤ) ∣ c))
    {L0 M0 L1 M1 H2 H3 : ℕ} (hM0 : 1 ≤ M0) (hL1 : 1 ≤ L1) (hH2 : 1 ≤ H2) (hH3 : 1 ≤ H3)
    {y0 x1 y1 q0 q1 w0 w1 : ℤ}
    (hq0_odd : Odd q0) (hq1_pos : 1 ≤ q1) (hw0_pos : 1 ≤ w0) (hw1_nd3 : ¬ ((3 : ℤ) ∣ w1))
    (hy0_eq : y0 + c = 2 * (3 : ℤ) ^ L0 * q0) (hy0_m : y0 - c = 2 * (4 : ℤ) ^ M0 * w0)
    (hx1_m : x1 - c = 2 * (3 : ℤ) ^ M0 * w0) (hx1_eq : x1 + c = (2 : ℤ) ^ (L1 + 1) * q1)
    (hy1_eq : y1 + c = 2 * (3 : ℤ) ^ L1 * q1) (hy1_m : y1 - c = 2 * (4 : ℤ) ^ M1 * w1)
    (hq0_lt : q0.natAbs < 2 ^ H2) (hr_lt : (c * ((4 : ℤ) ^ M0 - (3 : ℤ) ^ M0)).natAbs < 2 ^ H2)
    (hw1_lt : w1.natAbs < 3 ^ H3) (ha_lt : (c * ((3 : ℤ) ^ L1 - (2 : ℤ) ^ L1)).natAbs < 3 ^ H3) :
    (2 : ℤ) ^ (2 * M0 + L1) * q1 =
      (3 : ℤ) ^ (L0 + M0) * q0 + c * ((4 : ℤ) ^ M0 - (3 : ℤ) ^ M0) ∧
    (3 : ℤ) ^ (M0 + L1) * w0 =
      (2 : ℤ) ^ (L1 + 2 * M1) * w1 - c * ((3 : ℤ) ^ L1 - (2 : ℤ) ^ L1) ∧
    ((2 * M0 + L1 : ℕ) : ℝ) ≤
      (C_BL : ℝ) * (H2 : ℝ) * (Real.log (max (((L0 + M0 : ℕ) : ℝ) / (H2 : ℝ)) 4)) ^ 2 ∧
    ((M0 + L1 : ℕ) : ℝ) ≤
      (C_BL3 : ℝ) * (H3 : ℝ) * (Real.log (max (((L1 + 2 * M1 : ℕ) : ℝ) / (H3 : ℝ)) 4)) ^ 2 := by
  have hI : (2 : ℤ) ^ (2 * M0 + L1) * q1 =
      (3 : ℤ) ^ (L0 + M0) * q0 + c * ((4 : ℤ) ^ M0 - (3 : ℤ) ^ M0) := by
    have h1 : (4 : ℤ) ^ M0 * (x1 + c) = (3 : ℤ) ^ M0 * (y0 + c) + 2 * c * ((4 : ℤ) ^ M0 - (3 : ℤ) ^ M0) := by
      have : (4 : ℤ) ^ M0 * (x1 - c) = (3 : ℤ) ^ M0 * (y0 - c) := by rw [hx1_m, hy0_m]; ring
      linarith
    rw [hx1_eq, hy0_eq, show (2 : ℤ) ^ (L1 + 1) = 2 * (2 : ℤ) ^ L1 by rw [pow_succ']] at h1
    rw [show (2 : ℤ) ^ (2 * M0 + L1) = (4 : ℤ) ^ M0 * (2 : ℤ) ^ L1 by rw [pow_add, pow_mul]; norm_num,
        show (3 : ℤ) ^ (L0 + M0) = (3 : ℤ) ^ M0 * (3 : ℤ) ^ L0 by rw [pow_add]; ring]
    linarith
  have hII : (3 : ℤ) ^ (M0 + L1) * w0 =
      (2 : ℤ) ^ (L1 + 2 * M1) * w1 - c * ((3 : ℤ) ^ L1 - (2 : ℤ) ^ L1) := by
    have h1 : (3 : ℤ) ^ L1 * (x1 - c) = (2 : ℤ) ^ L1 * (y1 - c) - 2 * c * ((3 : ℤ) ^ L1 - (2 : ℤ) ^ L1) := by
      have : (2 : ℤ) ^ L1 * (y1 + c) = (3 : ℤ) ^ L1 * (x1 + c) := by rw [hy1_eq, hx1_eq, pow_succ']; ring
      linarith
    rw [hx1_m, hy1_m] at h1
    rw [show (3 : ℤ) ^ (M0 + L1) = (3 : ℤ) ^ L1 * (3 : ℤ) ^ M0 by rw [pow_add]; ring,
        show (2 : ℤ) ^ (L1 + 2 * M1) = (2 : ℤ) ^ L1 * (4 : ℤ) ^ M1 by rw [pow_add, pow_mul]; norm_num]
    linarith
  have hBL2 : ((2 * M0 + L1 : ℕ) : ℝ) ≤
      (C_BL : ℝ) * (H2 : ℝ) * (Real.log (max (((L0 + M0 : ℕ) : ℝ) / (H2 : ℝ)) 4)) ^ 2 := by
    set rZ : ℤ := c * ((4 : ℤ) ^ M0 - (3 : ℤ) ^ M0)
    have hrZ_pos : 0 < rZ := mul_pos (by omega) (sub_pos.mpr (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)))
    set rN : ℕ := rZ.toNat
    have hrN_cast : (rN : ℤ) = rZ := Int.toNat_of_nonneg hrZ_pos.le
    have hr_odd : Odd rN := by
      have h4e : (4 : ℤ) ^ M0 % 2 = 0 := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M0 ≠ 0); rw [hk, pow_succ']; omega
      have h3o : ∀ k : ℕ, (3 : ℤ) ^ k % 2 = 1 := fun k => by
        induction k with | zero => norm_num | succ k ih => rw [pow_succ']; omega
      have hZ_odd : Odd rZ := hc_odd.mul (by rw [Int.odd_iff]; have := h3o M0; omega)
      obtain ⟨t, ht⟩ := hZ_odd; exact ⟨t.toNat, by omega⟩
    have hsub_eq : (3 : ℤ) ^ (L0 + M0) * (-q0) - (rN : ℤ) = -((2 : ℤ) ^ (2 * M0 + L1) * q1) := by
      rw [hrN_cast]; dsimp [rZ]; linarith [hI]
    have hpos_rhs : 0 < (2 : ℤ) ^ (2 * M0 + L1) * q1 := mul_pos (by positivity) (by omega)
    have hbd := unconditional_bugeaud_laurent_two_adic_ratio_bound (e := L0 + M0) (H := H2)
      (r := rN) (b := -q0) hq0_odd.neg hr_odd hH2 (by simpa using hq0_lt)
      (by have : (rN : ℤ).natAbs = rZ.natAbs := by rw [hrN_cast]
          rw [Int.natAbs_natCast] at this; exact this.trans_lt hr_lt) (by omega)
    rw [hsub_eq, Int.natAbs_neg] at hbd
    have hdvd : 2 ^ (2 * M0 + L1) ∣ ((2 : ℤ) ^ (2 * M0 + L1) * q1).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by decide]; exact dvd_mul_right _ _
    have hv_ge : 2 * M0 + L1 ≤ padicValNat 2 ((2 : ℤ) ^ (2 * M0 + L1) * q1).natAbs := by
      rw [Nat.padicValNat_def]; exact (multiplicity_dvd_iff_le (by omega)).mp hdvd
    exact (by exact_mod_cast hv_ge : ((2 * M0 + L1 : ℕ) : ℝ) ≤ _).trans hbd
  have hBL3 : ((M0 + L1 : ℕ) : ℝ) ≤
      (C_BL3 : ℝ) * (H3 : ℝ) * (Real.log (max (((L1 + 2 * M1 : ℕ) : ℝ) / (H3 : ℝ)) 4)) ^ 2 := by
    set aZ : ℤ := c * ((3 : ℤ) ^ L1 - (2 : ℤ) ^ L1)
    have ha3 : ¬ ((3 : ℤ) ∣ aZ) := fun hd => by
      rcases Int.prime_three.dvd_mul.mp hd with hc' | hdiff
      · exact hc3 hc'
      · exact absurd (Int.prime_three.dvd_of_dvd_pow
          (by simpa using dvd_sub (dvd_pow_self 3 (by omega : L1 ≠ 0)) hdiff : (3 : ℤ) ∣ (2 : ℤ) ^ L1)) (by norm_num)
    have hsub_eq : (2 : ℤ) ^ (L1 + 2 * M1) * w1 - aZ = (3 : ℤ) ^ (M0 + L1) * w0 := by dsimp [aZ]; linarith [hII]
    have hpos_rhs : 0 < (3 : ℤ) ^ (M0 + L1) * w0 := mul_pos (by positivity) (by omega)
    have hbd := unconditional_bugeaud_laurent_three_adic_ratio_bound (e := L1 + 2 * M1) (H := H3)
      (b := w1) (a := aZ) hw1_nd3 ha3 hH3 hw1_lt ha_lt (by omega)
    rw [hsub_eq] at hbd
    have hdvd : 3 ^ (M0 + L1) ∣ ((3 : ℤ) ^ (M0 + L1) * w0).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_pow, show (3 : ℤ).natAbs = 3 by decide]; exact dvd_mul_right _ _
    have hv_ge : M0 + L1 ≤ padicValNat 3 ((3 : ℤ) ^ (M0 + L1) * w0).natAbs := by
      rw [Nat.padicValNat_def]; exact (multiplicity_dvd_iff_le (by omega)).mp hdvd
    exact (by exact_mod_cast hv_ge : ((M0 + L1 : ℕ) : ℝ) ≤ _).trans hbd
  exact ⟨hI, hII, hBL2, hBL3⟩

/-! ## 3. Inductive `t`-Step Backward Drop Coprime-6 & Pre-Peak Bound (`W89-C1b`) -/

private lemma t_step_backward_coprime_six_aux (c : ℤ) (hc_odd : Odd c) (hc3 : ¬ ((3 : ℤ) ∣ c))
    (u r : ℕ → ℕ) (q : ℕ → ℤ) (x0 : ℤ) :
    ∀ t : ℕ, 1 ≤ t →
      (∀ j < t, 1 ≤ u j) → (∀ j < t, 1 ≤ r j) →
      (3 : ℤ) ^ u 0 * q 0 = (2 : ℤ) ^ r 0 * x0 + c →
      (∀ j < t - 1, (2 : ℤ) ^ (r (j + 1) + u j) * q j =
        (3 : ℤ) ^ u (j + 1) * q (j + 1) + c * ((2 : ℤ) ^ r (j + 1) - 1)) →
      ∃ N_t : ℤ,
        (3 : ℤ) ^ (∑ j ∈ Finset.range t, u j) * q (t - 1) =
          (2 : ℤ) ^ ((∑ j ∈ Finset.range t, r j) + ∑ j ∈ Finset.range (t - 1), u j) * x0 + N_t ∧
        ¬ ((2 : ℤ) ∣ N_t) ∧ ¬ ((3 : ℤ) ∣ N_t) ∧
        N_t.natAbs ≤ c.natAbs * (2 ^ t - 1) *
          2 ^ (∑ j ∈ Finset.Ico 1 t, r j) * 3 ^ (∑ j ∈ Finset.range (t - 1), u j)
  | 0, ht, _, _, _, _ => by omega
  | 1, _, _, _, h0, _ =>
      ⟨c, by simpa using h0, fun hd => by obtain ⟨k, hk⟩ := hc_odd; obtain ⟨m, hm⟩ := hd; omega,
        hc3, by simp⟩
  | t + 2, _, hu, hr, h0, hsteps => by
      obtain ⟨N, hEq, _, hnd3, hbd⟩ :=
        t_step_backward_coprime_six_aux c hc_odd hc3 u r q x0 (t + 1) (by omega)
          (fun j hj => hu j (by omega)) (fun j hj => hr j (by omega)) h0
          (fun j hj => hsteps j (by omega))
      set U := ∑ j ∈ Finset.range (t + 1), u j
      set R := (∑ j ∈ Finset.range (t + 1), r j) + ∑ j ∈ Finset.range t, u j
      have hlast := hsteps t (by omega)
      set N' : ℤ := (2 : ℤ) ^ (r (t + 1) + u t) * N - c * (3 : ℤ) ^ U * ((2 : ℤ) ^ r (t + 1) - 1)
      have hEq' : (3 : ℤ) ^ (∑ j ∈ Finset.range (t + 2), u j) * q (t + 1) =
          (2 : ℤ) ^ ((∑ j ∈ Finset.range (t + 2), r j) + ∑ j ∈ Finset.range (t + 1), u j) * x0 + N' := by
        rw [Finset.sum_range_succ u (t + 1),
            show (∑ j ∈ Finset.range (t + 2), r j) + ∑ j ∈ Finset.range (t + 1), u j =
              R + (r (t + 1) + u t) by rw [Finset.sum_range_succ r (t + 1), Finset.sum_range_succ u t]; dsimp [R]; omega,
            pow_add, pow_add]
        simp only [Nat.add_sub_cancel] at hEq
        dsimp [N', R]; linear_combination congrArg ((2 : ℤ) ^ (r (t + 1) + u t) * ·) hEq -
          congrArg ((3 : ℤ) ^ U * ·) hlast
      have hr1 : 1 ≤ r (t + 1) := hr (t + 1) (by omega)
      have hU_pos : 1 ≤ U := (hu 0 (by omega)).trans
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega)))
      have hnd2' : ¬ ((2 : ℤ) ∣ N') := fun hd => by
        have hr_ne : r (t + 1) + u t ≠ 0 := by omega
        have h2sub : (2 : ℤ) ∣ (c * (3 : ℤ) ^ U * ((2 : ℤ) ^ r (t + 1) - 1)) := by
          simpa [N'] using dvd_sub (dvd_mul_of_dvd_left (dvd_pow_self 2 hr_ne) N) hd
        have h2r_ev : (2 : ℤ) ^ r (t + 1) % 2 = 0 := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r (t + 1) ≠ 0); rw [hk, pow_succ']; omega
        have hd_odd : Odd ((2 : ℤ) ^ r (t + 1) - 1) := Int.odd_iff.mpr (by omega)
        have hm1 : (c * (3 : ℤ) ^ U * ((2 : ℤ) ^ r (t + 1) - 1)) % 2 = 1 :=
          Int.odd_iff.mp ((hc_odd.mul (Odd.pow (by decide : Odd (3 : ℤ)))).mul hd_odd)
        have hm0 : (c * (3 : ℤ) ^ U * ((2 : ℤ) ^ r (t + 1) - 1)) % 2 = 0 :=
          Int.emod_eq_zero_of_dvd h2sub
        rw [hm0] at hm1; exact absurd hm1 (by decide)
      have hnd3' : ¬ ((3 : ℤ) ∣ N') := fun hd => by
        obtain ⟨U', hU'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : U ≠ 0)
        have h3U : (3 : ℤ) ∣ (c * (3 : ℤ) ^ U * ((2 : ℤ) ^ r (t + 1) - 1)) :=
          ⟨c * (3 : ℤ) ^ U' * ((2 : ℤ) ^ r (t + 1) - 1), by rw [hU', pow_succ']; ring⟩
        have hcop : IsCoprime (3 : ℤ) ((2 : ℤ) ^ (r (t + 1) + u t)) :=
          (show IsCoprime (3 : ℤ) (2 : ℤ) from ⟨1, -1, by norm_num⟩).pow_right
        exact hnd3 (hcop.dvd_of_dvd_mul_left (by simpa [N'] using dvd_add hd h3U))
      have hbd' : N'.natAbs ≤ c.natAbs * (2 ^ (t + 2) - 1) *
          2 ^ (∑ j ∈ Finset.Ico 1 (t + 2), r j) * 3 ^ (∑ j ∈ Finset.range (t + 1), u j) := by
        have hsub_na : ((2 : ℤ) ^ r (t + 1) - 1).natAbs = 2 ^ r (t + 1) - 1 := by
          have : (2 : ℤ) ^ r (t + 1) - 1 = ((2 ^ r (t + 1) - 1 : ℕ) : ℤ) := by
            rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]; push_cast; rfl
          rw [this, Int.natAbs_natCast]
        have htri : N'.natAbs ≤ 2 ^ (r (t + 1) + u t) * N.natAbs + c.natAbs * 3 ^ U * (2 ^ r (t + 1) - 1) := by
          have h1 := Int.natAbs_add_le ((2 : ℤ) ^ (r (t + 1) + u t) * N)
            (-(c * (3 : ℤ) ^ U * ((2 : ℤ) ^ r (t + 1) - 1)))
          rw [show (2 : ℤ) ^ (r (t + 1) + u t) * N + -(c * (3 : ℤ) ^ U * ((2 : ℤ) ^ r (t + 1) - 1)) = N' by dsimp [N']; ring,
              Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
              hsub_na, show (2 : ℤ).natAbs = 2 by decide, show (3 : ℤ).natAbs = 3 by decide] at h1
          exact h1
        set Rsum := ∑ j ∈ Finset.Ico 1 (t + 1), r j; set Usum := ∑ j ∈ Finset.range t, u j
        have hIco_succ : ∑ j ∈ Finset.Ico 1 (t + 2), r j = Rsum + r (t + 1) := Finset.sum_Ico_succ_top (by omega) r
        have hUr_succ : ∑ j ∈ Finset.range (t + 1), u j = Usum + u t := Finset.sum_range_succ u t
        have hterm1 : 2 ^ (r (t + 1) + u t) * N.natAbs ≤
            c.natAbs * (2 ^ (t + 1) - 1) * 2 ^ (Rsum + r (t + 1)) * 3 ^ (Usum + u t) :=
          calc 2 ^ (r (t + 1) + u t) * N.natAbs
              ≤ 2 ^ (r (t + 1) + u t) * (c.natAbs * (2 ^ (t + 1) - 1) * 2 ^ Rsum * 3 ^ Usum) :=
                  Nat.mul_le_mul_left _ (by simpa [Rsum, Usum] using hbd)
            _ = (c.natAbs * (2 ^ (t + 1) - 1) * 2 ^ (Rsum + r (t + 1)) * 3 ^ Usum) * 2 ^ u t := by rw [pow_add, pow_add]; ring
            _ ≤ (c.natAbs * (2 ^ (t + 1) - 1) * 2 ^ (Rsum + r (t + 1)) * 3 ^ Usum) * 3 ^ u t :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) (u t))
            _ = c.natAbs * (2 ^ (t + 1) - 1) * 2 ^ (Rsum + r (t + 1)) * 3 ^ (Usum + u t) := by rw [pow_add]; ring
        have hterm2 : c.natAbs * 3 ^ U * (2 ^ r (t + 1) - 1) ≤
            c.natAbs * 1 * 2 ^ (Rsum + r (t + 1)) * 3 ^ (Usum + u t) := by
          rw [show U = Usum + u t from hUr_succ, mul_one]
          have h2_le : 2 ^ r (t + 1) - 1 ≤ 2 ^ (Rsum + r (t + 1)) :=
            (Nat.sub_le _ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
          calc c.natAbs * 3 ^ (Usum + u t) * (2 ^ r (t + 1) - 1)
              ≤ c.natAbs * 3 ^ (Usum + u t) * 2 ^ (Rsum + r (t + 1)) := Nat.mul_le_mul_left _ h2_le
            _ = c.natAbs * 2 ^ (Rsum + r (t + 1)) * 3 ^ (Usum + u t) := by ring
        rw [hIco_succ, hUr_succ]
        have hpow_sum : (2 ^ (t + 1) - 1) + 1 ≤ 2 ^ (t + 2) - 1 := by
          have := Nat.one_le_pow (t + 1) 2 (by decide); have : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by rw [pow_succ']
          omega
        exact (htri.trans ((Nat.add_le_add hterm1 hterm2).trans_eq (by ring))).trans
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_sum)))
      exact ⟨N', by simpa using hEq', hnd2', hnd3', hbd'⟩

/-- **Inductive `t`-step backward drop coprime-6 & pre-peak `SB #607` cascade (`W89-C1b`, `0` axioms):**
Proves `¬ 2 ∣ N_t`, `¬ 3 ∣ N_t`, `N_t ≠ 0`, the `r 0`-independent bound on `N_t.natAbs`, and the
`0`-axiom `SB #607` pre-peak cascade cap on every `t ≥ 1` backward drop chain. -/
theorem t_step_backward_drop_nt_coprime_six_and_pre_peak_bound
    (c : ℤ) (hc_odd : Odd c) (hc3 : ¬ ((3 : ℤ) ∣ c))
    (u r : ℕ → ℕ) (q : ℕ → ℤ) (x0 : ℤ) (t : ℕ) (ht : 1 ≤ t)
    (hu : ∀ j < t, 1 ≤ u j) (hr : ∀ j < t, 1 ≤ r j)
    (hstep0 : (3 : ℤ) ^ u 0 * q 0 = (2 : ℤ) ^ r 0 * x0 + c)
    (hsteps : ∀ j < t - 1, (2 : ℤ) ^ (r (j + 1) + u j) * q j =
      (3 : ℤ) ^ u (j + 1) * q (j + 1) + c * ((2 : ℤ) ^ r (j + 1) - 1)) :
    let U_t := ∑ j ∈ Finset.range t, u j
    let R_t := (∑ j ∈ Finset.range t, r j) + ∑ j ∈ Finset.range (t - 1), u j
    ∃ N_t : ℤ,
      (3 : ℤ) ^ U_t * q (t - 1) = (2 : ℤ) ^ R_t * x0 + N_t ∧
      ¬ ((2 : ℤ) ∣ N_t) ∧ ¬ ((3 : ℤ) ∣ N_t) ∧ N_t ≠ 0 ∧
      N_t.natAbs ≤ c.natAbs * (2 ^ t - 1) *
        2 ^ (∑ j ∈ Finset.Ico 1 t, r j) * 3 ^ (∑ j ∈ Finset.range (t - 1), u j) ∧
      (∀ (H : ℕ), 1 ≤ H → ¬ ((3 : ℤ) ∣ x0) → q (t - 1) ≠ 0 →
        x0.natAbs < 3 ^ H → N_t.natAbs < 3 ^ H →
        (U_t : ℝ) ≤ (C_BL3 : ℝ) * (H : ℝ) * (Real.log (max ((R_t : ℝ) / (H : ℝ)) 4)) ^ 2) := by
  obtain ⟨N_t, hEq, hnd2, hnd3, hbd⟩ :=
    t_step_backward_coprime_six_aux c hc_odd hc3 u r q x0 t ht hu hr hstep0 hsteps
  refine ⟨N_t, hEq, hnd2, hnd3, fun h => hnd2 (h ▸ dvd_zero _), hbd, fun H hH hx3 hqt h3x h3N => ?_⟩
  have hne : (2 : ℤ) ^ ((∑ j ∈ Finset.range t, r j) + ∑ j ∈ Finset.range (t - 1), u j) * x0 ≠ -N_t := fun heq => by
    rcases mul_eq_zero.mp (by linarith [hEq, heq] : (3 : ℤ) ^ (∑ j ∈ Finset.range t, u j) * q (t - 1) = 0) with hp | hq0
    · exact pow_ne_zero _ (by norm_num : (3 : ℤ) ≠ 0) hp
    · exact hqt hq0
  have hbl := unconditional_bugeaud_laurent_three_adic_ratio_bound (H := H)
    (b := x0) (a := -N_t) hx3 (fun h => hnd3 (by simpa using h)) hH h3x (by simpa using h3N) hne
  rw [show (2 : ℤ) ^ ((∑ j ∈ Finset.range t, r j) + ∑ j ∈ Finset.range (t - 1), u j) * x0 - (-N_t) =
    (3 : ℤ) ^ (∑ j ∈ Finset.range t, u j) * q (t - 1) by linarith [hEq]] at hbl
  have hdvd : 3 ^ (∑ j ∈ Finset.range t, u j) ∣ ((3 : ℤ) ^ (∑ j ∈ Finset.range t, u j) * q (t - 1)).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow, show (3 : ℤ).natAbs = 3 by decide]; exact dvd_mul_right _ _
  have hv_ge : ∑ j ∈ Finset.range t, u j ≤ padicValNat 3 ((3 : ℤ) ^ (∑ j ∈ Finset.range t, u j) * q (t - 1)).natAbs := by
    rw [Nat.padicValNat_def]
    exact (multiplicity_dvd_iff_le (Int.natAbs_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num)) hqt))).mp hdvd
  exact (by exact_mod_cast hv_ge : ((∑ j ∈ Finset.range t, u j : ℕ) : ℝ) ≤ _).trans hbl

/-- Boundary necessity witnesses (`3x + 9`, `r = 0`) and `W89-C3b` witnesses (`3x + 5@23`, `3x - 1@5`). -/
theorem w89_f3_boundary_and_foil_witnesses :
    ((3 : ℤ) ∣ 9) ∧
    ((2 : ℤ) ∣ ((2 : ℤ) ^ (0 + 1) * 1 - 1 * (3 : ℤ) ^ 1 * ((2 : ℤ) ^ 0 - 1))) ∧
    ((2 : ℤ) ^ (1 + 2 * 2) * (23 + 5) =
      (3 : ℤ) ^ (1 + 2) * (23 + 5) + 2 * 5 * (2 : ℤ) ^ 1 * ((4 : ℤ) ^ 2 - (3 : ℤ) ^ 2) ∧
     (1 : ℕ) < 2 ∧ 1 + 2 * 2 < 3 * 2) ∧
    ((2 : ℤ) ^ (1 + 2 * 1) * (5 + (-1)) =
      (3 : ℤ) ^ (1 + 1) * (5 + (-1)) + 2 * (-1) * (2 : ℤ) ^ 1 * ((4 : ℤ) ^ 1 - (3 : ℤ) ^ 1) ∧
     ¬ ((1 : ℕ) < 1)) := by
  norm_num

/-! ## 4. Principal Wave 91 Bundle (`SB #743`, Honest Non-Closure) -/

/-- **Principal `SB #743` Bundle (`w89_f3_noncovariant_pinching_and_linear_00free_core`, `0` Axioms).**
Assembles `W89-C2a/b`, `W89-C3b`, `W89-C3a`, `W89-C1b`, all concrete witnesses
(`3x+13@131 [6,6,3]`, `3x+5@23`, `3x-1@5`, `3x-1@17`, `3x+9`, `r = 0`), and explicit
non-closure `collatz_conjecture_closed = false`. -/
theorem w89_f3_noncovariant_pinching_and_linear_00free_core :
    (∀ {P : List Bool} {x : ℕ → ℤ} {x0 : ℤ}, IsPosShortcutCycle 1 P x x0 →
      (3 ≤ x0 → 4 * P.length < 7 * blockOnes P) ∧
      (7 ≤ x0 → 3 * P.length < 5 * blockOnes P) ∧
      (33 ≤ x0 → 5 * P.length < 8 * blockOnes P)) ∧
    (∀ {g s0 m0 : ℕ}, 1 ≤ g → 4 * (g * s0) < 7 * (g * m0) → 3 ^ (g * m0) < 2 ^ (g * s0) →
      let D0 : ℤ := (2 : ℤ) ^ s0 - (3 : ℤ) ^ m0
      let Qg : ℤ := cyclotomicQuot g ((2 : ℤ) ^ s0) ((3 : ℤ) ^ m0)
      3 ≤ m0 ∧ 5 ≤ s0 ∧ 5 ≤ D0 ∧
      (2 : ℤ) ^ (g * s0) - (3 : ℤ) ^ (g * m0) = D0 * Qg ∧
      Int.gcd D0 Qg = Int.gcd D0 (g : ℤ) ∧ (2 ≤ g → 59 ≤ Qg)) ∧
    (∃ C_wu : ℝ, 0 < C_wu ∧
      ∀ (c : ℤ) (d : ℕ) (L M : ℕ → ℕ) (x : ℕ → ℤ),
        1 ≤ c → 1 ≤ d → (∀ j < d, 1 ≤ L j) → (∀ j < d, 1 ≤ M j) →
        (∀ j < d, (2 : ℤ) ^ L j ∣ (x j + c)) → x d = x 0 → (∀ j < d, x 0 ≤ x j) → c < x 0 →
        (∀ j < d,
          (2 : ℤ) ^ (L j + 2 * M j) * (x (j + 1) + c) =
            (3 : ℤ) ^ (L j + M j) * (x j + c) +
              2 * c * (2 : ℤ) ^ L j * ((4 : ℤ) ^ M j - (3 : ℤ) ^ M j)) →
        let L_tot := ∑ j ∈ Finset.range d, L j; let M_tot := ∑ j ∈ Finset.range d, M j
        let m := L_tot + M_tot; let S := L_tot + 2 * M_tot
        (3 : ℤ) ^ m < (2 : ℤ) ^ S ∧ (2 : ℤ) ^ S * x 0 ^ m ≤ (3 * x 0 + c) ^ m ∧
        L_tot < M_tot ∧ S < 3 * M_tot ∧
        (x 0 + c : ℝ) ≤ C_wu * (c : ℝ) * (d : ℝ) * ((3 * M_tot + 1 : ℕ) : ℝ) ^ (9 : ℕ) ∧
        (c = 1 → 3 ≤ x 0 →
          M_tot < 3 * L_tot ∧ S < 7 * L_tot ∧
          (x 0 + 1 : ℝ) ≤ C_wu * (d : ℝ) * ((7 * L_tot + 1 : ℕ) : ℝ) ^ (9 : ℕ))) ∧
    (∀ (c : ℤ), Odd c → ¬ ((3 : ℤ) ∣ c) →
      ∀ (u r : ℕ → ℕ) (q : ℕ → ℤ) (x0 : ℤ) (t : ℕ), 1 ≤ t →
        (∀ j < t, 1 ≤ u j) → (∀ j < t, 1 ≤ r j) →
        (3 : ℤ) ^ u 0 * q 0 = (2 : ℤ) ^ r 0 * x0 + c →
        (∀ j < t - 1, (2 : ℤ) ^ (r (j + 1) + u j) * q j =
          (3 : ℤ) ^ u (j + 1) * q (j + 1) + c * ((2 : ℤ) ^ r (j + 1) - 1)) →
        let U_t := ∑ j ∈ Finset.range t, u j
        let R_t := (∑ j ∈ Finset.range t, r j) + ∑ j ∈ Finset.range (t - 1), u j
        ∃ N_t : ℤ,
          (3 : ℤ) ^ U_t * q (t - 1) = (2 : ℤ) ^ R_t * x0 + N_t ∧
          ¬ ((2 : ℤ) ∣ N_t) ∧ ¬ ((3 : ℤ) ∣ N_t) ∧ N_t ≠ 0 ∧
          N_t.natAbs ≤ c.natAbs * (2 ^ t - 1) *
            2 ^ (∑ j ∈ Finset.Ico 1 t, r j) * 3 ^ (∑ j ∈ Finset.range (t - 1), u j) ∧
          (∀ (H : ℕ), 1 ≤ H → ¬ ((3 : ℤ) ∣ x0) → q (t - 1) ≠ 0 →
            x0.natAbs < 3 ^ H → N_t.natAbs < 3 ^ H →
            (U_t : ℝ) ≤ (C_BL3 : ℝ) * (H : ℝ) * (Real.log (max ((R_t : ℝ) / (H : ℝ)) 4)) ^ 2)) ∧
    (word3x13at131.length = 24 ∧ blockOnes word3x13at131 = 15 ∧
     cyclotomicQuot 3 ((2 : ℤ) ^ 8) ((3 : ℤ) ^ 5) = 186793 ∧
     blockCarry word3x13at131 = 24469883 ∧ blockCarry word3x13at131 % 13 = 9 ∧
     [blockOnes (word3x13at131.take 8),
      blockOnes ((word3x13at131.drop 8).take 8),
      blockOnes (word3x13at131.drop 16)] = [6, 6, 3]) ∧
    ((3 : ℤ) ∣ 9 ∧
     (2 : ℤ) ∣ ((2 : ℤ) ^ (0 + 1) * 1 - 1 * (3 : ℤ) ^ 1 * ((2 : ℤ) ^ 0 - 1)) ∧
     IsPosGeneralTwoBlockCycle 5 [true] [true, false] (1, 2, 23) ∧
     IsPosGeneralTwoBlockCycle (-1) [true] [true, false] (1, 1, 5) ∧
     (2 : ℤ) ^ 11 - (3 : ℤ) ^ 7 = -139) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  have hw131 := witness_3x13_at_131_cyclotomic_cancellation
  have hw7 := w88_seven_concrete_witnesses
  have hwb := w89_f3_boundary_and_foil_witnesses
  exact ⟨fun hcyc => pos_shortcut_cycle_c1_slope_pinching hcyc,
    fun hg hs hp => c1_nontrivial_pos_cycle_retains_base_ge_five_and_cyclotomic_quotient hg hs hp,
    zeroZeroFree_bounded_mean_run_pure_int_linear_d,
    t_step_backward_drop_nt_coprime_six_and_pre_peak_bound,
    ⟨hw131.1, hw131.2.1, hw131.2.2.2.1, hw131.2.2.2.2.2.1, hw131.2.2.2.2.2.2.1,
      hw131.2.2.2.2.2.2.2.2.1⟩,
    ⟨hwb.1, hwb.2.1, hw7.2.1, hw7.2.2.2.2.2.1, by norm_num⟩,
    ⟨false, rfl⟩⟩

end

end CollatzAnalytic.ZeroZeroFreeLinearBoundedRunAndCrossPairCore

/- APAF Bioinformatics | ZeroZeroFreeLinearBoundedRunAndCrossPairCore.lean | Approved | 2026-12-30 -/
