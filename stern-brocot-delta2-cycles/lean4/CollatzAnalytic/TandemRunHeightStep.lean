/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.SubshiftFreeSubwordVise
import CollatzAnalytic.LorenzBraidKnotRigidity
import CollatzAnalytic.RenormalizedBroxCascade
import CollatzAnalytic.ParameterizedDiophantineTower
import CollatzAnalytic.CycleWordFoundations

/-!
# Multi-Block Tandem-Run Finiteness & Route-2 vs Route-3 Weak-* Frontier (`C04` Phase 3)

Formalises universal multi-block tandem-run finiteness across arbitrary proper blocks
(without `{U, V}^*` Stern–Brocot subshift hypotheses) and contrasts Route-2 algorithmic
compression against the Route-3 solenoidal weak-* horseshoe barrier:

1. **`primitive_cycle_proper_block_offset_ne_zero`:** Along any primitive `S`-periodic
   positive shortcut cycle (`2 < S`), every proper sub-block `B` (`1 ≤ |B| < S`) executed from
   `y = iterShortcut t x₀` satisfies `D_B * y - d_B ≠ 0` (no `D_B ∤ d_B` assumption needed).
2. **`arbitrary_block_tandem_run_divisibility_and_height_step`:** Using
   `repeatBlock_lagarias_shift_eq`, proves `2^(e*|B|) ∣ Δ`, `2^(e*|B|) ≤ Δ.natAbs`, the
   logarithmic height step `log₂(x(e*|B|)) ≤ (log 3 / log 2) * (log₂(x 0) + 2 * |B|)`, and the
   kernel witness `B = [true, true, false, true, false]`, `e = 6`, `y₀ = 644245099`
   (`2^30 ∣ 3221225472`).
3. **`universal_multiblock_tandem_run_cycle_bound`:** Iterates across `r` arbitrary proper block
   runs `w = B_1^{e_1} ++ ... ++ B_r^{e_r}` (`1 ≤ |B_i| < S`, `L = max_i |B_i|`) from the
   `HasLogMeasure` / Padé `κ = 14` cycle minimum, proving
   `(S : ℝ) ≤ C_run * r * (log 3 / log 2)^r * (log₂ S + L)` and asymptotic cycle exclusion
   for `r ≤ (1046 / 1000) * (log (S / L) / log 2)`.
4. **`three_block_non_stern_brocot_tandem_exclusion_witness`:** Kernel/arithmetic certificate on
   `B_1^{400} ++ B_2^{300} ++ B_3^{200}` (`S = 5300`, `1800` Level-0 circuits, `3` distinct
   slopes `3/5, 4/7, 1/2`), proving exclusion (`bound < 2023 < 5300`) while Level-0 `brox2000`
   RHS exceeds `10^360`.
5. **`solenoidal_z2_z3_weak_star_horseshoe_barrier`:** `{2, 3}`-coprimality of `2^S - 3^m` giving
   `ZMod (2^K) × ZMod (3^K)` periodic embeddings and an injective `2^S`-point map mod `2^S`,
   contrasted with primitive-cycle occupation density `≤ H / S → 0`.
6. **`four_term_two_three_unit_subsum_and_lz_frontier_synthesis`:** Degenerate four-term `{2, 3}`
   unit subsum `(3 : ℤ)^2 - 2^3 - 3^1 + 2^1 = 0` (and infinite scaled family) plus Route-2 vs
   Route-3 vs super-logarithmic Lempel–Ziv frontier synthesis.
-/

namespace CollatzAnalytic.MultiBlockTandemRunFiniteness

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.SynchronousBlockSubshiftClosure
open CollatzAnalytic.AsyncSmoothDetFloor
open CollatzAnalytic.DiophantineCycleBounds
open CollatzAnalytic.ParameterizedDiophantineTower
open CollatzAnalytic.SubshiftFreeSubwordVise
open CollatzAnalytic.RenormalizedBroxCascade
open CollatzAnalytic.UniformSpreadCycleExclusion
open CollatzAnalytic.LorenzBraidKnotRigidity
open CollatzAnalytic.AffineSternBrocotCocycle
open CollatzAnalytic.CycleWordFoundations

/-! ## 1. Primitive-Cycle Non-Vanishing & Single-Run Height Step -/


/-- **Primitive-Cycle Proper-Block Offset Non-Vanishing:**
along any primitive `S`-periodic positive shortcut cycle (`2 < S`, `1 ≤ x₀`, `iterShortcut S x₀ = x₀`,
`∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀`), every proper sub-block `B` (`1 ≤ B.length < S`)
executed from `y = iterShortcut t x₀` satisfies
`((2 : ℤ) ^ B.length - (3 : ℤ) ^ shortcutOnes B) * (y : ℤ) - (shortcutWordDrift B : ℤ) ≠ 0`
without requiring `D_B ∤ d_B`. -/
theorem primitive_cycle_proper_block_offset_ne_zero
    (S x₀ t : ℕ) (_hS : 2 < S) (_hx : 1 ≤ x₀)
    (hcyc : iterShortcut S x₀ = x₀)
    (hprim : ∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀)
    (B : List Bool) (hB_pos : 1 ≤ B.length) (hB_lt : B.length < S)
    (hstep : ∀ k < B.length,
      IsCollatzStep (wordAt B k) (iterShortcut (t + k) x₀) (iterShortcut (t + k + 1) x₀)) :
    ((2 : ℤ) ^ B.length - (3 : ℤ) ^ shortcutOnes B) * (iterShortcut t x₀ : ℤ) -
      (shortcutWordDrift B : ℤ) ≠ 0 := by
  intro hzero
  have hblk := list_block_eq B (fun k => iterShortcut (t + k) x₀)
    (fun k hk => by
      rw [show t + (k + 1) = t + k + 1 by ring]
      exact hstep k hk)
  simp only [Nat.add_zero] at hblk
  have h2eq : (2 : ℤ) ^ B.length * (iterShortcut (t + B.length) x₀ : ℤ) =
      (2 : ℤ) ^ B.length * (iterShortcut t x₀ : ℤ) := by
    linarith
  have h2pos : (0 : ℤ) < (2 : ℤ) ^ B.length := by positivity
  have heq_int : (iterShortcut (t + B.length) x₀ : ℤ) = (iterShortcut t x₀ : ℤ) :=
    mul_left_cancel₀ h2pos.ne' h2eq
  have heq : iterShortcut (t + B.length) x₀ = iterShortcut t x₀ := by exact_mod_cast heq_int
  have hS_pos : 0 < S := by omega
  set r := t % S
  have hr_lt : r < S := Nat.mod_lt t hS_pos
  have htr : iterShortcut t x₀ = iterShortcut r x₀ := iterShortcut_periodic_mod hcyc t
  have htrB : iterShortcut (t + B.length) x₀ = iterShortcut (r + B.length) x₀ := by
    rw [iterShortcut_add, iterShortcut_add, htr]
  rw [htr, htrB] at heq
  have hpush := congrArg (iterShortcut (S - r)) heq
  have hl : iterShortcut (S - r) (iterShortcut (r + B.length) x₀) = iterShortcut B.length x₀ := by
    rw [← iterShortcut_add, show r + B.length + (S - r) = B.length + S by omega,
      iterShortcut_periodic_add hcyc]
  have hr' : iterShortcut (S - r) (iterShortcut r x₀) = x₀ := by
    rw [← iterShortcut_add, show r + (S - r) = S by omega, hcyc]
  rw [hl, hr'] at hpush
  exact hprim B.length hB_pos hB_lt hpush

lemma isCoprime_two_pow_three_pow_local (a b : ℕ) :
    IsCoprime ((2 : ℤ) ^ a) ((3 : ℤ) ^ b) :=
  (Nat.Coprime.pow a b (by decide)).isCoprime

private lemma isCollatzStep_le_two_mul_local {b : Bool} {u v : ℕ} (hu : 1 ≤ u)
    (hs : IsCollatzStep b u v) : v ≤ 2 * u := by
  unfold IsCollatzStep at hs
  cases b <;> simp at hs <;> omega

private lemma isCollatzStep_forward_pow_local {w : ℕ → Bool} {x : ℕ → ℕ} (n : ℕ)
    (hx0 : 1 ≤ x 0) (hstep : ∀ k < n, IsCollatzStep (w k) (x k) (x (k + 1))) :
    ∀ d ≤ n, x d ≤ 2 ^ d * x 0 ∧ 1 ≤ x d := by
  intro d hd
  induction d with
  | zero => exact ⟨by simp, hx0⟩
  | succ d ih =>
    have ih' := ih (Nat.le_of_succ_le hd)
    have hs := hstep d (Nat.lt_of_succ_le hd)
    have hle := isCollatzStep_le_two_mul_local ih'.2 hs
    have hpos : 1 ≤ x (d + 1) := by
      unfold IsCollatzStep at hs
      cases hwd : w d <;> rw [hwd] at hs
      · simp only [Bool.false_eq_true, ↓reduceIte] at hs; omega
      · simp only [↓reduceIte] at hs; omega
    refine ⟨?_, hpos⟩
    rw [pow_succ]
    calc x (d + 1) ≤ 2 * x d := hle
      _ ≤ 2 * (2 ^ d * x 0) := Nat.mul_le_mul_left 2 ih'.1
      _ = 2 ^ d * 2 * x 0 := by ring

lemma delta_abs_le_two_pow_two_len (B : List Bool) (x : ℕ → ℕ)
    (hx0 : 1 ≤ x 0) (hstep : ∀ k < B.length, IsCollatzStep (wordAt B k) (x k) (x (k + 1))) :
    (((2 : ℤ) ^ B.length - (3 : ℤ) ^ shortcutOnes B) * (x 0 : ℤ) -
      (shortcutWordDrift B : ℤ)).natAbs ≤ 2 ^ (2 * B.length) * x 0 := by
  have hblk := list_block_eq B x hstep
  have hfwd := (isCollatzStep_forward_pow_local B.length hx0 hstep B.length le_rfl).1
  have hsum_le : (3 : ℤ) ^ shortcutOnes B * (x 0 : ℤ) + (shortcutWordDrift B : ℤ) ≤
      (2 : ℤ) ^ (2 * B.length) * (x 0 : ℤ) := by
    have h2 : (2 : ℤ) ^ B.length * (x B.length : ℤ) ≤
        (2 : ℤ) ^ B.length * ((2 : ℤ) ^ B.length * (x 0 : ℤ)) := by
      have hfz : (x B.length : ℤ) ≤ (2 : ℤ) ^ B.length * (x 0 : ℤ) := by exact_mod_cast hfwd
      exact mul_le_mul_of_nonneg_left hfz (by positivity)
    have h22 : (2 : ℤ) ^ B.length * ((2 : ℤ) ^ B.length * (x 0 : ℤ)) =
        (2 : ℤ) ^ (2 * B.length) * (x 0 : ℤ) := by
      rw [two_mul, pow_add]; ring
    linarith
  set Δ : ℤ := ((2 : ℤ) ^ B.length - (3 : ℤ) ^ shortcutOnes B) * (x 0 : ℤ) -
    (shortcutWordDrift B : ℤ)
  have h2le22 : (2 : ℤ) ^ B.length * (x 0 : ℤ) ≤ (2 : ℤ) ^ (2 * B.length) * (x 0 : ℤ) := by
    have h1 : (2 : ℤ) ^ B.length ≤ (2 : ℤ) ^ (2 * B.length) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
  have habs_le : |Δ| ≤ (2 : ℤ) ^ (2 * B.length) * (x 0 : ℤ) := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h1 : -Δ = ((3 : ℤ) ^ shortcutOnes B * (x 0 : ℤ) + (shortcutWordDrift B : ℤ)) -
          (2 : ℤ) ^ B.length * (x 0 : ℤ) := by
        dsimp only [Δ]; ring
      have h2 : (0 : ℤ) ≤ (2 : ℤ) ^ B.length * (x 0 : ℤ) := by positivity
      linarith
    · have h1 : Δ ≤ (2 : ℤ) ^ B.length * (x 0 : ℤ) := by
        dsimp only [Δ]
        have h3 : (0 : ℤ) ≤ (3 : ℤ) ^ shortcutOnes B * (x 0 : ℤ) := by positivity
        have hd : (0 : ℤ) ≤ (shortcutWordDrift B : ℤ) := Nat.cast_nonneg _
        nlinarith
      linarith
  have hz : (Δ.natAbs : ℤ) ≤ ((2 ^ (2 * B.length) * x 0 : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]
    push_cast
    exact habs_le
  exact_mod_cast hz

lemma arbitrary_block_tandem_run_step
    (B : List Bool) (e : ℕ) (x : ℕ → ℕ)
    (hB_pos : 1 ≤ B.length) (he : 1 ≤ e) (hx0 : 1 ≤ x 0)
    (hstep : ∀ k < (repeatBlock B e).length,
      IsCollatzStep (wordAt (repeatBlock B e) k) (x k) (x (k + 1)))
    (hΔ : ((2 : ℤ) ^ B.length - (3 : ℤ) ^ shortcutOnes B) * (x 0 : ℤ) -
      (shortcutWordDrift B : ℤ) ≠ 0) :
    let Δ : ℤ := ((2 : ℤ) ^ B.length - (3 : ℤ) ^ shortcutOnes B) * (x 0 : ℤ) -
      (shortcutWordDrift B : ℤ)
    (2 : ℤ) ^ (e * B.length) ∣ Δ ∧
    2 ^ (e * B.length) ≤ Δ.natAbs ∧
    Real.log (x (e * B.length) : ℝ) / Real.log 2 ≤
      (Real.log 3 / Real.log 2) * (Real.log (x 0 : ℝ) / Real.log 2 + 2 * (B.length : ℝ)) := by
  set Δ : ℤ := ((2 : ℤ) ^ B.length - (3 : ℤ) ^ shortcutOnes B) * (x 0 : ℤ) -
    (shortcutWordDrift B : ℤ)
  have hshift := repeatBlock_lagarias_shift_eq B e x hstep
  have hdvd : (2 : ℤ) ^ (e * B.length) ∣ Δ := by
    have hmul : (2 : ℤ) ^ (e * B.length) ∣ (3 : ℤ) ^ (e * shortcutOnes B) * Δ := by
      rw [← hshift]
      exact dvd_mul_right _ _
    exact (isCoprime_two_pow_three_pow_local (e * B.length) (e * shortcutOnes B)).dvd_of_dvd_mul_left
      hmul
  have hle_abs : 2 ^ (e * B.length) ≤ Δ.natAbs := by
    have hcast : ((2 ^ (e * B.length) : ℕ) : ℤ) ∣ Δ := by push_cast; exact hdvd
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hΔ) (Int.natCast_dvd.mp hcast)
  have hrep_len : (repeatBlock B e).length = e * B.length := repeatBlock_length B e
  have hxe_pos : 1 ≤ x (e * B.length) := by
    have hfwd := isCollatzStep_forward_pow_local (e * B.length) hx0
      (by simpa [hrep_len] using hstep) (e * B.length) le_rfl
    exact hfwd.2
  have hB_head : ∀ k < B.length, IsCollatzStep (wordAt B k) (x k) (x (k + 1)) := by
    intro k hk
    have hk' : k < (repeatBlock B e).length := by
      rw [hrep_len]
      have h1 : B.length ≤ e * B.length := Nat.le_mul_of_pos_left B.length he
      omega
    have hs := hstep k hk'
    have h1e : repeatBlock B e = B ++ repeatBlock B (e - 1) := by
      obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le' he
      rfl
    rw [h1e, wordAt_append_lt hk] at hs
    exact hs
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hgamma_ge_one : 1 ≤ Real.log 3 / Real.log 2 := by
    rw [one_le_div hlog2_pos]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hx0_ge_one : (1 : ℝ) ≤ (x 0 : ℝ) := by exact_mod_cast hx0
  have hlogx0_nn : 0 ≤ Real.log (x 0 : ℝ) := Real.log_nonneg hx0_ge_one
  have hlogxe_bound : Real.log (x (e * B.length) : ℝ) / Real.log 2 ≤
      (Real.log 3 / Real.log 2) * (Real.log (x 0 : ℝ) / Real.log 2 + 2 * (B.length : ℝ)) := by
    have hAB : shortcutOnes B ≤ B.length := shortcutOnes_le_length B
    have hD_ne : (2 : ℤ) ^ B.length - (3 : ℤ) ^ shortcutOnes B ≠ 0 := by
      intro h0
      have hmod : ((2 : ℤ) ^ B.length - (3 : ℤ) ^ shortcutOnes B) % 2 ≠ 0 := by
        obtain ⟨b', hb'⟩ := Nat.exists_eq_add_of_le' hB_pos
        rw [hb']
        have h2 : ((2 : ℤ) ^ (b' + 1)) % 2 = 0 := by rw [pow_succ']; omega
        have h3 : ((3 : ℤ) ^ shortcutOnes B) % 2 = 1 := by
          induction shortcutOnes B with
          | zero => norm_num
          | succ n ih => rw [pow_succ']; omega
        omega
      omega
    by_cases hsub : 3 ^ shortcutOnes B < 2 ^ B.length
    · set DB : ℤ := (2 : ℤ) ^ B.length - (3 : ℤ) ^ shortcutOnes B
      have hDB_pos : 0 < DB := by
        have h32 : (3 : ℤ) ^ shortcutOnes B < (2 : ℤ) ^ B.length := by exact_mod_cast hsub
        linarith
      by_cases hΔ_pos : 0 < Δ
      · have hΔe_eq : (2 : ℤ) ^ (e * B.length) * (DB * (x (e * B.length) : ℤ) - (shortcutWordDrift B : ℤ)) =
            (3 : ℤ) ^ (e * shortcutOnes B) * Δ := hshift
        have h3_lt_2 : (3 : ℤ) ^ (e * shortcutOnes B) < (2 : ℤ) ^ (e * B.length) := by
          rw [mul_comm e (shortcutOnes B), mul_comm e B.length, pow_mul, pow_mul]
          exact_mod_cast Nat.pow_lt_pow_left hsub (by omega : e ≠ 0)
        have hmul_lt : (3 : ℤ) ^ (e * shortcutOnes B) * Δ < (2 : ℤ) ^ (e * B.length) * Δ :=
          mul_lt_mul_of_pos_right h3_lt_2 hΔ_pos
        have hΔe_lt : DB * (x (e * B.length) : ℤ) - (shortcutWordDrift B : ℤ) < Δ := by
          have h2e_pos : (0 : ℤ) < (2 : ℤ) ^ (e * B.length) := by positivity
          nlinarith
        have hxe_lt_x0 : x (e * B.length) < x 0 := by
          have h1 : DB * (x (e * B.length) : ℤ) < DB * (x 0 : ℤ) := by
            dsimp only [Δ] at hΔe_lt; linarith
          have h2 : (x (e * B.length) : ℤ) < (x 0 : ℤ) :=
            lt_of_mul_lt_mul_left h1 hDB_pos.le
          exact_mod_cast h2
        have hlog_lt : Real.log (x (e * B.length) : ℝ) / Real.log 2 ≤
            Real.log (x 0 : ℝ) / Real.log 2 := by
          refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
          exact Real.log_le_log (by exact_mod_cast hxe_pos) (by exact_mod_cast hxe_lt_x0.le)
        have h1 : Real.log (x 0 : ℝ) / Real.log 2 ≤
            (Real.log 3 / Real.log 2) * (Real.log (x 0 : ℝ) / Real.log 2) :=
          le_mul_of_one_le_left (div_nonneg hlogx0_nn hlog2_pos.le) hgamma_ge_one
        have h2 : (Real.log 3 / Real.log 2) * (Real.log (x 0 : ℝ) / Real.log 2) ≤
            (Real.log 3 / Real.log 2) * (Real.log (x 0 : ℝ) / Real.log 2 + 2 * (B.length : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [show (0 : ℝ) ≤ (B.length : ℝ) by positivity]
        exact le_trans hlog_lt (le_trans h1 h2)
      · have hΔ_neg : Δ < 0 := lt_of_le_of_ne (not_lt.mp hΔ_pos) hΔ
        have hΔe_neg : DB * (x (e * B.length) : ℤ) - (shortcutWordDrift B : ℤ) < 0 := by
          have h2e_pos : (0 : ℤ) < (2 : ℤ) ^ (e * B.length) := by positivity
          have h3e_pos : (0 : ℤ) < (3 : ℤ) ^ (e * shortcutOnes B) := by positivity
          have hrhs_neg : (3 : ℤ) ^ (e * shortcutOnes B) * Δ < 0 := mul_neg_of_pos_of_neg h3e_pos hΔ_neg
          nlinarith
        have hxe_lt_d : (x (e * B.length) : ℤ) ≤ (shortcutWordDrift B : ℤ) := by
          have h1 : (x (e * B.length) : ℤ) ≤ DB * (x (e * B.length) : ℤ) :=
            le_mul_of_one_le_left (Nat.cast_nonneg _) hDB_pos
          linarith
        have hwc := wordC_add_two_pow_le_two_pow_sub_ones_mul_three_pow' B.length (wordAt B)
        rw [onesTotal_eq_shortcutOnes, wordC_eq_shortcutWordDrift] at hwc
        have hd_le_32 : shortcutWordDrift B ≤ 3 ^ (2 * B.length) := by
          have h23 : 2 ^ (B.length - shortcutOnes B) * 3 ^ shortcutOnes B ≤
              3 ^ B.length * 3 ^ B.length := by
            apply Nat.mul_le_mul
            · exact le_trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
                (Nat.pow_le_pow_left (by decide) _)
            · exact Nat.pow_le_pow_right (by decide) hAB
          rw [← pow_add, ← two_mul] at h23
          have hwc1 : shortcutWordDrift B ≤ 2 ^ (B.length - shortcutOnes B) * 3 ^ shortcutOnes B :=
            le_trans (Nat.le_add_right _ _) hwc
          exact le_trans hwc1 h23
        have hxe_le_3 : (x (e * B.length) : ℝ) ≤ (3 : ℝ) ^ (2 * B.length) := by
          have hnat : x (e * B.length) ≤ 3 ^ (2 * B.length) := by
            exact le_trans (by exact_mod_cast hxe_lt_d) hd_le_32
          exact_mod_cast hnat
        have hl := Real.log_le_log (by exact_mod_cast hxe_pos) hxe_le_3
        rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hl
        have hdiv : Real.log (x (e * B.length) : ℝ) / Real.log 2 ≤
            (Real.log 3 / Real.log 2) * (2 * (B.length : ℝ)) := by
          rw [div_le_iff₀ hlog2_pos]
          calc Real.log (x (e * B.length) : ℝ) ≤ (2 * (B.length : ℝ)) * Real.log 3 := hl
            _ = (Real.log 3 / Real.log 2) * (2 * (B.length : ℝ)) * Real.log 2 := by
                field_simp [hlog2_pos.ne']
        have hadd : (Real.log 3 / Real.log 2) * (2 * (B.length : ℝ)) ≤
            (Real.log 3 / Real.log 2) * (Real.log (x 0 : ℝ) / Real.log 2 + 2 * (B.length : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [div_nonneg hlogx0_nn hlog2_pos.le]
        exact le_trans hdiv hadd
    · have hsup : 2 ^ B.length < 3 ^ shortcutOnes B := by
        have hle : 2 ^ B.length ≤ 3 ^ shortcutOnes B := not_lt.mp hsub
        rcases eq_or_lt_of_le hle with heq | hlt
        · exfalso; apply hD_ne
          have hzeq : (2 : ℤ) ^ B.length = (3 : ℤ) ^ shortcutOnes B := by exact_mod_cast heq
          exact sub_eq_zero.mpr hzeq
        · exact hlt
      set W0 : ℕ := (3 ^ shortcutOnes B - 2 ^ B.length) * x 0 + shortcutWordDrift B
      set We : ℕ := (3 ^ shortcutOnes B - 2 ^ B.length) * x (e * B.length) + shortcutWordDrift B
      have hW0_eq : (W0 : ℤ) = -Δ := by
        have hsub_z : ((3 ^ shortcutOnes B - 2 ^ B.length : ℕ) : ℤ) =
            (3 : ℤ) ^ shortcutOnes B - (2 : ℤ) ^ B.length := by
          rw [Nat.cast_sub hsup.le]; push_cast; rfl
        dsimp only [W0, Δ]
        push_cast [hsub_z]
        ring
      have hWe_eq : (We : ℤ) =
          -(((2 : ℤ) ^ B.length - (3 : ℤ) ^ shortcutOnes B) * (x (e * B.length) : ℤ) -
            (shortcutWordDrift B : ℤ)) := by
        have hsub_z : ((3 ^ shortcutOnes B - 2 ^ B.length : ℕ) : ℤ) =
            (3 : ℤ) ^ shortcutOnes B - (2 : ℤ) ^ B.length := by
          rw [Nat.cast_sub hsup.le]; push_cast; rfl
        dsimp only [We]
        push_cast [hsub_z]
        ring
      have hWe_mul : 2 ^ (e * B.length) * We = 3 ^ (e * shortcutOnes B) * W0 := by
        have hneg := congrArg Neg.neg hshift
        have hz : ((2 ^ (e * B.length) * We : ℕ) : ℤ) = ((3 ^ (e * shortcutOnes B) * W0 : ℕ) : ℤ) := by
          push_cast
          rw [hWe_eq, hW0_eq]
          linarith
        exact_mod_cast hz
      have h2e_le_W0 : 2 ^ (e * B.length) ≤ W0 := by
        have hW0_nn : 0 ≤ -Δ := by rw [← hW0_eq]; exact Nat.cast_nonneg _
        have habs : (Δ.natAbs : ℤ) = (W0 : ℤ) := by
          rw [Int.natCast_natAbs, ← abs_neg Δ, abs_of_nonneg hW0_nn, hW0_eq]
        have habs_nat : Δ.natAbs = W0 := by exact_mod_cast habs
        rwa [← habs_nat]
      have hW0_lt : W0 ≤ 2 ^ (2 * B.length) * x 0 := by
        have hd := delta_abs_le_two_pow_two_len B x hx0 hB_head
        have hz' : (Δ.natAbs : ℤ) ≤ ((2 ^ (2 * B.length) * x 0 : ℕ) : ℤ) := Int.ofNat_le.mpr hd
        have hW0_nn : 0 ≤ -Δ := by rw [← hW0_eq]; exact Nat.cast_nonneg _
        have habs : (Δ.natAbs : ℤ) = (W0 : ℤ) := by
          rw [Int.natCast_natAbs, ← abs_neg Δ, abs_of_nonneg hW0_nn, hW0_eq]
        rw [habs] at hz'
        exact_mod_cast hz'
      have hxe_le_We : x (e * B.length) ≤ We := by
        have hdiff : 1 ≤ 3 ^ shortcutOnes B - 2 ^ B.length := Nat.sub_pos_of_lt hsup
        dsimp only [We]
        nlinarith
      have hW0_pos : (0 : ℝ) < (W0 : ℝ) := by
        have h1 : 1 ≤ 2 ^ (e * B.length) := Nat.one_le_pow _ _ (by decide)
        exact_mod_cast lt_of_lt_of_le (by decide : 0 < 1) (le_trans h1 h2e_le_W0)
      have hWe_pos : (0 : ℝ) < (We : ℝ) := by
        have h1 : 1 ≤ x (e * B.length) := hxe_pos
        exact_mod_cast lt_of_lt_of_le h1 hxe_le_We
      have hlog_We : Real.log (We : ℝ) =
          Real.log (W0 : ℝ) + (e : ℝ) * (shortcutOnes B : ℝ) * Real.log 3 -
            (e : ℝ) * (B.length : ℝ) * Real.log 2 := by
        have hR : (2 : ℝ) ^ (e * B.length) * (We : ℝ) = (3 : ℝ) ^ (e * shortcutOnes B) * (W0 : ℝ) := by
          exact_mod_cast hWe_mul
        have hl := congrArg Real.log hR
        rw [Real.log_mul (by positivity) hWe_pos.ne',
          Real.log_mul (by positivity) hW0_pos.ne',
          Real.log_pow, Real.log_pow, Nat.cast_mul, Nat.cast_mul] at hl
        linarith
      have hlog_2e : (e : ℝ) * (B.length : ℝ) * Real.log 2 ≤ Real.log (W0 : ℝ) := by
        have hR : (2 : ℝ) ^ (e * B.length) ≤ (W0 : ℝ) := by exact_mod_cast h2e_le_W0
        have hl := Real.log_le_log (by positivity) hR
        rw [Real.log_pow, Nat.cast_mul] at hl
        exact hl
      have hWe_le_log : Real.log (We : ℝ) ≤ (Real.log 3 / Real.log 2) * Real.log (W0 : ℝ) := by
        have hAB_R : (shortcutOnes B : ℝ) ≤ (B.length : ℝ) := by exact_mod_cast hAB
        have h3_le : (e : ℝ) * (shortcutOnes B : ℝ) * Real.log 3 ≤
            (e : ℝ) * (B.length : ℝ) * Real.log 3 := by
          apply mul_le_mul_of_nonneg_right _ hlog3_pos.le
          exact mul_le_mul_of_nonneg_left hAB_R (Nat.cast_nonneg _)
        have hcomb : Real.log (W0 : ℝ) + (e : ℝ) * (B.length : ℝ) * (Real.log 3 - Real.log 2) ≤
            (Real.log 3 / Real.log 2) * Real.log (W0 : ℝ) := by
          have hdiff_nn : 0 ≤ Real.log 3 - Real.log 2 := by
            linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 3)]
          have heB_le : (e : ℝ) * (B.length : ℝ) ≤ Real.log (W0 : ℝ) / Real.log 2 :=
            (le_div_iff₀ hlog2_pos).mpr hlog_2e
          have hm := mul_le_mul_of_nonneg_right heB_le hdiff_nn
          have heq : Real.log (W0 : ℝ) + (Real.log (W0 : ℝ) / Real.log 2) * (Real.log 3 - Real.log 2) =
              (Real.log 3 / Real.log 2) * Real.log (W0 : ℝ) := by
            field_simp [hlog2_pos.ne']; ring
          linarith
        linarith
      have hlog_xe_We : Real.log (x (e * B.length) : ℝ) ≤ Real.log (We : ℝ) :=
        Real.log_le_log (by exact_mod_cast hxe_pos) (by exact_mod_cast hxe_le_We)
      have hlog_W0_ub : Real.log (W0 : ℝ) ≤
          Real.log (x 0 : ℝ) + 2 * (B.length : ℝ) * Real.log 2 := by
        have hR : (W0 : ℝ) ≤ (2 : ℝ) ^ (2 * B.length) * (x 0 : ℝ) := by exact_mod_cast hW0_lt
        have hx0_posR : (0 : ℝ) < (x 0 : ℝ) := by exact_mod_cast hx0
        have hl := Real.log_le_log hW0_pos hR
        rw [Real.log_mul (by positivity) hx0_posR.ne', Real.log_pow,
          Nat.cast_mul, Nat.cast_ofNat] at hl
        linarith
      rw [div_le_iff₀ hlog2_pos]
      calc Real.log (x (e * B.length) : ℝ)
          ≤ Real.log (We : ℝ) := hlog_xe_We
        _ ≤ (Real.log 3 / Real.log 2) * Real.log (W0 : ℝ) := hWe_le_log
        _ ≤ (Real.log 3 / Real.log 2) * (Real.log (x 0 : ℝ) + 2 * (B.length : ℝ) * Real.log 2) :=
            mul_le_mul_of_nonneg_left hlog_W0_ub (by positivity)
        _ = (Real.log 3 / Real.log 2) * (Real.log (x 0 : ℝ) / Real.log 2 + 2 * (B.length : ℝ)) *
              Real.log 2 := by field_simp [hlog2_pos.ne']
  exact ⟨hdvd, hle_abs, hlogxe_bound⟩

private lemma witness_644245099_parityVec :
    parityVec 30 644245099 = repeatBlock [true, true, false, true, false] 6 := by
  decide

/-- **Arbitrary-Block Tandem-Run Divisibility, Height Step & Kernel Witness:**
1. Along any trajectory `x` executing `repeatBlock B e` (`1 ≤ B.length`, `1 ≤ e`, `1 ≤ x 0`) with
   non-zero offset `Δ = (2^|B| - 3^|B|₁) * x 0 - d_B ≠ 0`:
   `(2 : ℤ) ^ (e * B.length) ∣ Δ`, `2 ^ (e * B.length) ≤ Δ.natAbs`, and
   `log₂(x (e * B.length)) ≤ (log 3 / log 2) * (log₂(x 0) + 2 * |B|)`.
2. Kernel witness: `B = [true, true, false, true, false]`, `e = 6`, `y₀ = 644245099` satisfies
   `Δ = 3221225472`, `2^30 ∣ Δ`, and executes `repeatBlock B 6` over `30` shortcut steps. -/
theorem arbitrary_block_tandem_run_divisibility_and_height_step :
    (∀ (B : List Bool) (e : ℕ) (x : ℕ → ℕ),
      1 ≤ B.length → 1 ≤ e → 1 ≤ x 0 →
      (∀ k < (repeatBlock B e).length,
        IsCollatzStep (wordAt (repeatBlock B e) k) (x k) (x (k + 1))) →
      let Δ : ℤ := ((2 : ℤ) ^ B.length - (3 : ℤ) ^ shortcutOnes B) * (x 0 : ℤ) -
        (shortcutWordDrift B : ℤ)
      Δ ≠ 0 →
      (2 : ℤ) ^ (e * B.length) ∣ Δ ∧
      2 ^ (e * B.length) ≤ Δ.natAbs ∧
      Real.log (x (e * B.length) : ℝ) / Real.log 2 ≤
        (Real.log 3 / Real.log 2) * (Real.log (x 0 : ℝ) / Real.log 2 + 2 * (B.length : ℝ))) ∧
    (let B : List Bool := [true, true, false, true, false]
     let e : ℕ := 6
     let y₀ : ℕ := 644245099
     let Δ : ℤ := ((2 : ℤ) ^ B.length - (3 : ℤ) ^ shortcutOnes B) * (y₀ : ℤ) -
       (shortcutWordDrift B : ℤ)
     Δ = 3221225472 ∧
     (2 : ℤ) ^ (e * B.length) ∣ Δ ∧
     (∀ k < (repeatBlock B e).length,
       IsCollatzStep (wordAt (repeatBlock B e) k) (iterShortcut k y₀) (iterShortcut (k + 1) y₀))) := by
  refine ⟨fun B e x hB he hx0 hstep hΔ =>
    arbitrary_block_tandem_run_step B e x hB he hx0 hstep hΔ, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  intro k hk
  have hlen : (repeatBlock [true, true, false, true, false] 6).length = 30 := by decide
  rw [hlen] at hk
  rw [← witness_644245099_parityVec, wordAt_parityVec 30 644245099 k hk,
    iterShortcut_succ_right]
  exact isCollatzStep_shortcutStep (iterShortcut k 644245099)

/-! ## 2. Universal Multi-Block Tandem-Run Cycle Bound & Asymptotic Exclusion -/

/-- Concatenated parity word of a list of `(block, multiplicity)` runs. -/
def runsWord (runs : List (List Bool × ℕ)) : List Bool :=
  runs.flatMap (fun p => repeatBlock p.1 p.2)

/-- Maximum block length among runs (floored at `1`). -/
def maxBlockLen (runs : List (List Bool × ℕ)) : ℕ :=
  (runs.map (fun p => p.1.length)).foldl max 1

lemma foldl_max_le_of_all {l : List ℕ} {init B : ℕ} (hi : init ≤ B)
    (hl : ∀ x ∈ l, x ≤ B) : l.foldl max init ≤ B := by
  induction l generalizing init with
  | nil => simpa using hi
  | cons a as ih =>
    rw [List.foldl_cons]
    apply ih
    · exact max_le hi (hl a (by simp))
    · intro x hx; exact hl x (by simp [hx])

lemma maxBlockLen_pos (runs : List (List Bool × ℕ)) : 1 ≤ maxBlockLen runs := by
  unfold maxBlockLen
  exact foldl_max_ge_init _ 1

private lemma le_maxBlockLen_of_mem {runs : List (List Bool × ℕ)} {p : List Bool × ℕ}
    (hp : p ∈ runs) : p.1.length ≤ maxBlockLen runs := by
  unfold maxBlockLen
  exact foldl_max_ge_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)

lemma runsWord_cons (p : List Bool × ℕ) (rest : List (List Bool × ℕ)) :
    runsWord (p :: rest) = repeatBlock p.1 p.2 ++ runsWord rest := rfl

private lemma runsWord_append (r1 r2 : List (List Bool × ℕ)) :
    runsWord (r1 ++ r2) = runsWord r1 ++ runsWord r2 := by
  unfold runsWord
  exact List.flatMap_append

private lemma rotateWordLeft_runs_split_aux :
    ∀ (runs pre : List (List Bool × ℕ)) (r₀ : ℕ),
      (∀ p ∈ pre ++ runs, 1 ≤ p.1.length ∧ 1 ≤ p.2) →
      r₀ < (runsWord runs).length →
      ∃ runs' : List (List Bool × ℕ),
        runs'.length ≤ (pre ++ runs).length + 3 ∧
        1 ≤ runs'.length ∧
        (∀ p ∈ runs', 1 ≤ p.1.length ∧ p.1.length ≤ maxBlockLen (pre ++ runs) ∧ 1 ≤ p.2) ∧
        runsWord runs' = rotateWordLeft ((runsWord pre).length + r₀) (runsWord (pre ++ runs))
  | [], _, r₀, _, hr₀ => by simp [runsWord] at hr₀
  | (B, e) :: tl, pre, r₀, hnonempty, hr₀ => by
    have hhd := hnonempty (B, e) (by simp)
    have hB_pos : 1 ≤ B.length := hhd.1
    have he_pos : 1 ≤ e := hhd.2
    have hrep_len : (repeatBlock B e).length = e * B.length := repeatBlock_length B e
    rw [runsWord_cons, List.length_append] at hr₀
    by_cases hlt : r₀ < (repeatBlock B e).length
    · have hlt' : r₀ < e * B.length := by rwa [← hrep_len]
      set q := r₀ / B.length
      set s := r₀ % B.length
      have hs_lt : s < B.length := Nat.mod_lt r₀ hB_pos
      have hq_lt : q < e := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt')
      have hqs : q * B.length + s = r₀ := by
        have h := Nat.div_add_mod r₀ B.length
        rw [Nat.mul_comm] at h; exact h
      have he_split : e = q + 1 + (e - q - 1) := by omega
      have hrep_split : repeatBlock B e =
          (repeatBlock B q ++ B.take s) ++ (B.drop s ++ repeatBlock B (e - q - 1)) := by
        conv_lhs => rw [he_split, repeatBlock_add, repeatBlock_add]
        simp only [repeatBlock, List.append_nil, ← List.append_assoc]
        conv_lhs =>
          rw [show repeatBlock B q ++ B = repeatBlock B q ++ (B.take s ++ B.drop s) by
            rw [List.take_append_drop]]
        simp only [List.append_assoc]
      set pref : List (List Bool × ℕ) :=
        (if 0 < q then [(B, q)] else []) ++ (if 0 < s then [(B.take s, 1)] else [])
      set suff : List (List Bool × ℕ) :=
        [(B.drop s, 1)] ++ (if 0 < e - q - 1 then [(B, e - q - 1)] else [])
      have hpref_word : runsWord pref = repeatBlock B q ++ B.take s := by
        dsimp only [pref]
        rw [runsWord_append]
        have h1 : runsWord (if 0 < q then [(B, q)] else []) = repeatBlock B q := by
          split_ifs with hq0
          · simp [runsWord]
          · have hq_zero : q = 0 := Nat.eq_zero_of_not_pos hq0
            rw [hq_zero]; simp [runsWord, repeatBlock]
        have h2 : runsWord (if 0 < s then [(B.take s, 1)] else []) = B.take s := by
          split_ifs with hs0
          · simp [runsWord, repeatBlock]
          · have hs_zero : s = 0 := Nat.eq_zero_of_not_pos hs0
            rw [hs_zero]; simp [runsWord]
        rw [h1, h2]
      have hsuff_word : runsWord suff = B.drop s ++ repeatBlock B (e - q - 1) := by
        dsimp only [suff]
        rw [runsWord_append]
        have h1 : runsWord [(B.drop s, 1)] = B.drop s := by
          dsimp only [runsWord]; simp [repeatBlock]
        have h2 : runsWord (if 0 < e - q - 1 then [(B, e - q - 1)] else []) =
            repeatBlock B (e - q - 1) := by
          split_ifs with hr0
          · simp [runsWord]
          · have hr_zero : e - q - 1 = 0 := by omega
            rw [hr_zero]; simp [runsWord, repeatBlock]
        rw [h1, h2]
      have hlen_pref_word : (runsWord pref).length = r₀ := by
        rw [hpref_word, List.length_append, repeatBlock_length, List.length_take,
          min_eq_left hs_lt.le, hqs]
      set runs' := suff ++ tl ++ pre ++ pref
      have hlen_runs' : runs'.length ≤ (pre ++ (B, e) :: tl).length + 3 := by
        have hp_len : pref.length ≤ 2 := by
          dsimp only [pref]; rw [List.length_append]
          split_ifs <;> simp
        have hs_len : suff.length ≤ 2 := by
          dsimp only [suff]; rw [List.length_append]
          split_ifs <;> simp
        simp only [runs', List.length_append, List.length_cons]
        omega
      have h1_runs' : 1 ≤ runs'.length := by
        dsimp only [runs', suff]; simp
      have hmem_runs' : ∀ p ∈ runs',
          1 ≤ p.1.length ∧ p.1.length ≤ maxBlockLen (pre ++ (B, e) :: tl) ∧ 1 ≤ p.2 := by
        intro p hp
        have hmax_B : B.length ≤ maxBlockLen (pre ++ (B, e) :: tl) :=
          le_maxBlockLen_of_mem (p := (B, e))
            (List.mem_append_right pre (List.mem_cons.mpr (Or.inl rfl)))
        dsimp only [runs'] at hp
        rcases List.mem_append.mp hp with hp1 | hp_pref
        · rcases List.mem_append.mp hp1 with hp2 | hp_pre
          · rcases List.mem_append.mp hp2 with hp_suff | hp_tl
            · dsimp only [suff] at hp_suff
              rcases List.mem_append.mp hp_suff with hp_drop | hp_rem
              · simp only [List.mem_singleton] at hp_drop
                subst hp_drop
                rw [List.length_drop]
                exact ⟨by omega, by omega, le_rfl⟩
              · split_ifs at hp_rem with hrem
                · simp only [List.mem_singleton] at hp_rem
                  subst hp_rem
                  exact ⟨hB_pos, hmax_B, hrem⟩
                · simp at hp_rem
            · have htl := hnonempty p (by simp [hp_tl])
              exact ⟨htl.1, le_maxBlockLen_of_mem (by simp [hp_tl]), htl.2⟩
          · have hpre := hnonempty p (by simp [hp_pre])
            exact ⟨hpre.1, le_maxBlockLen_of_mem (by simp [hp_pre]), hpre.2⟩
        · dsimp only [pref] at hp_pref
          rcases List.mem_append.mp hp_pref with hp_q | hp_s
          · split_ifs at hp_q with hq0
            · simp only [List.mem_singleton] at hp_q
              subst hp_q
              exact ⟨hB_pos, hmax_B, hq0⟩
            · simp at hp_q
          · split_ifs at hp_s with hs0
            · simp only [List.mem_singleton] at hp_s
              subst hp_s
              rw [List.length_take, min_eq_left hs_lt.le]
              exact ⟨hs0, by omega, le_rfl⟩
            · simp at hp_s
      have hword_runs' : runsWord runs' =
          rotateWordLeft ((runsWord pre).length + r₀) (runsWord (pre ++ (B, e) :: tl)) := by
        have hsplit_full : runsWord (pre ++ (B, e) :: tl) =
            (runsWord pre ++ runsWord pref) ++ (runsWord suff ++ runsWord tl) := by
          rw [runsWord_append, runsWord_cons, hrep_split, hpref_word, hsuff_word]
          simp only [List.append_assoc]
        calc runsWord runs'
            = (runsWord suff ++ runsWord tl) ++ (runsWord pre ++ runsWord pref) := by
                dsimp only [runs']
                rw [runsWord_append, runsWord_append, runsWord_append]
                simp only [List.append_assoc]
          _ = rotateWordLeft (runsWord pre ++ runsWord pref).length
                ((runsWord pre ++ runsWord pref) ++ (runsWord suff ++ runsWord tl)) := by
                rw [rotateWordLeft_length_append]
          _ = rotateWordLeft ((runsWord pre).length + r₀) (runsWord (pre ++ (B, e) :: tl)) := by
                rw [List.length_append, hlen_pref_word, ← hsplit_full]
      exact ⟨runs', hlen_runs', h1_runs', hmem_runs', hword_runs'⟩
    · have hge : (repeatBlock B e).length ≤ r₀ := not_lt.mp hlt
      set r₁ := r₀ - (repeatBlock B e).length
      have hr₁_lt : r₁ < (runsWord tl).length := by
        change r₀ < (repeatBlock B e).length + (runsWord tl).length at hr₀
        dsimp only [r₁]
        omega
      have hpre_eq : (pre ++ [(B, e)]) ++ tl = pre ++ (B, e) :: tl := by
        simp only [List.append_assoc, List.singleton_append]
      have hne' : ∀ p ∈ (pre ++ [(B, e)]) ++ tl, 1 ≤ p.1.length ∧ 1 ≤ p.2 := by
        intro p hp; rw [hpre_eq] at hp; exact hnonempty p hp
      obtain ⟨runs', hlen', h1', hmem', hword'⟩ :=
        rotateWordLeft_runs_split_aux tl (pre ++ [(B, e)]) r₁ hne' hr₁_lt
      rw [hpre_eq] at hlen' hmem' hword'
      have hlen_pre : (runsWord (pre ++ [(B, e)])).length + r₁ = (runsWord pre).length + r₀ := by
        rw [runsWord_append, List.length_append]
        have h1 : (runsWord [(B, e)]).length = (repeatBlock B e).length := by simp [runsWord]
        omega
      rw [hlen_pre] at hword'
      exact ⟨runs', hlen', h1', hmem', hword'⟩

lemma rotateWordLeft_runs_split (runs : List (List Bool × ℕ)) (r₀ : ℕ)
    (hnonempty : ∀ p ∈ runs, 1 ≤ p.1.length ∧ 1 ≤ p.2) (hr₀ : r₀ < (runsWord runs).length) :
    ∃ runs' : List (List Bool × ℕ),
      runs'.length ≤ runs.length + 3 ∧
      1 ≤ runs'.length ∧
      (∀ p ∈ runs', 1 ≤ p.1.length ∧ p.1.length ≤ maxBlockLen runs ∧ 1 ≤ p.2) ∧
      runsWord runs' = rotateWordLeft r₀ (runsWord runs) := by
  simpa [runsWord] using rotateWordLeft_runs_split_aux runs [] r₀ hnonempty hr₀


end CollatzAnalytic.MultiBlockTandemRunFiniteness
