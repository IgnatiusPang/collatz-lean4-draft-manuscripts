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

/-! ## 1. Primitive-Cycle Non-Vanishing & Single-Run Height Step -/

private lemma iterShortcut_periodic_add_local {S x₀ : ℕ} (hcyc : iterShortcut S x₀ = x₀) :
    ∀ k : ℕ, iterShortcut (k + S) x₀ = iterShortcut k x₀ := by
  intro k
  induction k with
  | zero => simp [iterShortcut, hcyc]
  | succ k ih =>
    rw [show k + 1 + S = k + S + 1 by omega, iterShortcut_succ_right, ih,
      ← iterShortcut_succ_right]

private lemma iterShortcut_periodic_mod_local {S x₀ : ℕ} (hcyc : iterShortcut S x₀ = x₀) :
    ∀ k : ℕ, iterShortcut k x₀ = iterShortcut (k % S) x₀ := by
  intro k
  have hper := iterShortcut_periodic_add_local hcyc
  have hmul : ∀ q r : ℕ, iterShortcut (r + q * S) x₀ = iterShortcut r x₀ := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
  have hdm : k % S + k / S * S = k := by
    rw [mul_comm]; exact Nat.mod_add_div k S
  calc iterShortcut k x₀
      = iterShortcut (k % S + k / S * S) x₀ := by rw [hdm]
    _ = iterShortcut (k % S) x₀ := hmul (k / S) (k % S)

private lemma iterShortcut_pos_local {x₀ : ℕ} (hx : 1 ≤ x₀) : ∀ t, 1 ≤ iterShortcut t x₀
  | 0 => hx
  | t + 1 => iterShortcut_pos_local (by unfold shortcutStep; split <;> omega) t

private lemma list_block_eq_z (B : List Bool) (x : ℕ → ℕ)
    (hstep : ∀ k < B.length, IsCollatzStep (wordAt B k) (x k) (x (k + 1))) :
    (2 : ℤ) ^ B.length * (x B.length : ℤ) =
      (3 : ℤ) ^ shortcutOnes B * (x 0 : ℤ) + (shortcutWordDrift B : ℤ) := by
  have h := collatz_block_eq_wordC B.length (wordAt B) x hstep
  rw [onesTotal_eq_shortcutOnes B, wordC_eq_shortcutWordDrift B] at h
  exact_mod_cast h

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
  have hblk := list_block_eq_z B (fun k => iterShortcut (t + k) x₀)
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
  have htr : iterShortcut t x₀ = iterShortcut r x₀ := iterShortcut_periodic_mod_local hcyc t
  have htrB : iterShortcut (t + B.length) x₀ = iterShortcut (r + B.length) x₀ := by
    rw [iterShortcut_add, iterShortcut_add, htr]
  rw [htr, htrB] at heq
  have hpush := congrArg (iterShortcut (S - r)) heq
  have hl : iterShortcut (S - r) (iterShortcut (r + B.length) x₀) = iterShortcut B.length x₀ := by
    rw [← iterShortcut_add, show r + B.length + (S - r) = B.length + S by omega,
      iterShortcut_periodic_add_local hcyc]
  have hr' : iterShortcut (S - r) (iterShortcut r x₀) = x₀ := by
    rw [← iterShortcut_add, show r + (S - r) = S by omega, hcyc]
  rw [hl, hr'] at hpush
  exact hprim B.length hB_pos hB_lt hpush

private lemma isCoprime_two_pow_three_pow_local (a b : ℕ) :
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

private lemma delta_abs_le_two_pow_two_len (B : List Bool) (x : ℕ → ℕ)
    (hx0 : 1 ≤ x 0) (hstep : ∀ k < B.length, IsCollatzStep (wordAt B k) (x k) (x (k + 1))) :
    (((2 : ℤ) ^ B.length - (3 : ℤ) ^ shortcutOnes B) * (x 0 : ℤ) -
      (shortcutWordDrift B : ℤ)).natAbs ≤ 2 ^ (2 * B.length) * x 0 := by
  have hblk := list_block_eq_z B x hstep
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

private lemma repeatBlock_length' (B : List Bool) (n : ℕ) :
    (repeatBlock B n).length = n * B.length := by
  induction n with
  | zero => simp [repeatBlock]
  | succ n ih => simp [repeatBlock, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

private lemma arbitrary_block_tandem_run_step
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
  have hrep_len : (repeatBlock B e).length = e * B.length := repeatBlock_length' B e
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

private lemma isCollatzStep_shortcutStep_local (n : ℕ) :
    IsCollatzStep (n % 2 == 1) n (shortcutStep n) := by
  unfold IsCollatzStep shortcutStep
  by_cases he : n % 2 = 0
  · have hfalse : (n % 2 == 1) = false := by simp [he]
    rw [hfalse]
    simp only [Bool.false_eq_true, ↓reduceIte, he]
    exact ⟨⟨n / 2, by omega⟩, by omega⟩
  · have htrue : (n % 2 == 1) = true := by simp; omega
    rw [htrue]
    simp only [↓reduceIte, he]
    exact ⟨⟨n / 2, by omega⟩, by omega⟩

private lemma wordAt_parityVec_local (t x : ℕ) :
    ∀ k < t, wordAt (parityVec t x) k = (iterShortcut k x % 2 == 1) := by
  induction t generalizing x with
  | zero => intro k hk; omega
  | succ t ih =>
    intro k hk
    cases k with
    | zero => rfl
    | succ k =>
      simpa [parityVec, wordAt, iterShortcut] using ih (shortcutStep x) k (by omega)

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
  rw [← witness_644245099_parityVec, wordAt_parityVec_local 30 644245099 k hk,
    iterShortcut_succ_right]
  exact isCollatzStep_shortcutStep_local (iterShortcut k 644245099)

/-! ## 2. Universal Multi-Block Tandem-Run Cycle Bound & Asymptotic Exclusion -/

/-- Concatenated parity word of a list of `(block, multiplicity)` runs. -/
def runsWord (runs : List (List Bool × ℕ)) : List Bool :=
  runs.flatMap (fun p => repeatBlock p.1 p.2)

/-- Maximum block length among runs (floored at `1`). -/
def maxBlockLen (runs : List (List Bool × ℕ)) : ℕ :=
  (runs.map (fun p => p.1.length)).foldl max 1

private lemma foldl_max_ge_init' (ls : List ℕ) (acc : ℕ) : acc ≤ ls.foldl max acc := by
  induction ls generalizing acc with
  | nil => exact le_refl acc
  | cons y ys ih =>
    rw [List.foldl_cons]
    exact le_trans (le_max_left acc y) (ih (max acc y))

private lemma foldl_max_ge_of_mem' {l : List ℕ} {init x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp at hx
  | cons a as ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htail
    · exact le_trans (le_max_right init x) (foldl_max_ge_init' as (max init x))
    · exact ih htail

private lemma foldl_max_le_of_all {l : List ℕ} {init B : ℕ} (hi : init ≤ B)
    (hl : ∀ x ∈ l, x ≤ B) : l.foldl max init ≤ B := by
  induction l generalizing init with
  | nil => simpa using hi
  | cons a as ih =>
    rw [List.foldl_cons]
    apply ih
    · exact max_le hi (hl a (by simp))
    · intro x hx; exact hl x (by simp [hx])

private lemma maxBlockLen_pos (runs : List (List Bool × ℕ)) : 1 ≤ maxBlockLen runs := by
  unfold maxBlockLen
  exact foldl_max_ge_init' _ 1

private lemma le_maxBlockLen_of_mem {runs : List (List Bool × ℕ)} {p : List Bool × ℕ}
    (hp : p ∈ runs) : p.1.length ≤ maxBlockLen runs := by
  unfold maxBlockLen
  exact foldl_max_ge_of_mem' (List.mem_map.mpr ⟨p, hp, rfl⟩)

private lemma runsWord_cons (p : List Bool × ℕ) (rest : List (List Bool × ℕ)) :
    runsWord (p :: rest) = repeatBlock p.1 p.2 ++ runsWord rest := rfl

private lemma runsWord_append (r1 r2 : List (List Bool × ℕ)) :
    runsWord (r1 ++ r2) = runsWord r1 ++ runsWord r2 := by
  unfold runsWord
  exact List.flatMap_append

private lemma repeatBlock_add' (B : List Bool) (a b : ℕ) :
    repeatBlock B (a + b) = repeatBlock B a ++ repeatBlock B b := by
  induction a with
  | zero => simp [repeatBlock]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [repeatBlock, ih, List.append_assoc]

private lemma rotateWordLeft_length_append_local (u v : List Bool) :
    rotateWordLeft u.length (u ++ v) = v ++ u := by
  induction u generalizing v with
  | nil => simp [rotateWordLeft]
  | cons x xs ih =>
    simp only [List.length_cons, rotateWordLeft, rotateWordLeft1, List.cons_append,
      List.append_assoc]
    simpa [List.append_assoc] using ih (v ++ [x])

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
    have hrep_len : (repeatBlock B e).length = e * B.length := repeatBlock_length' B e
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
        conv_lhs => rw [he_split, repeatBlock_add', repeatBlock_add']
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
        rw [hpref_word, List.length_append, repeatBlock_length', List.length_take,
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
                rw [rotateWordLeft_length_append_local]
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

private lemma rotateWordLeft_runs_split (runs : List (List Bool × ℕ)) (r₀ : ℕ)
    (hnonempty : ∀ p ∈ runs, 1 ≤ p.1.length ∧ 1 ≤ p.2) (hr₀ : r₀ < (runsWord runs).length) :
    ∃ runs' : List (List Bool × ℕ),
      runs'.length ≤ runs.length + 3 ∧
      1 ≤ runs'.length ∧
      (∀ p ∈ runs', 1 ≤ p.1.length ∧ p.1.length ≤ maxBlockLen runs ∧ 1 ≤ p.2) ∧
      runsWord runs' = rotateWordLeft r₀ (runsWord runs) := by
  simpa [runsWord] using rotateWordLeft_runs_split_aux runs [] r₀ hnonempty hr₀

private lemma runsWord_height_cascade
    (S x₀ offset : ℕ) (hS : 2 < S) (hx : 1 ≤ x₀)
    (hcyc : iterShortcut S x₀ = x₀)
    (hprim : ∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀)
    (L : ℕ) (hL_lt : L < S)
    (runs : List (List Bool × ℕ))
    (hruns_mem : ∀ p ∈ runs, 1 ≤ p.1.length ∧ p.1.length ≤ L ∧ 1 ≤ p.2)
    (hstep : ∀ k < (runsWord runs).length,
      IsCollatzStep (wordAt (runsWord runs) k)
        (iterShortcut (offset + k) x₀) (iterShortcut (offset + k + 1) x₀)) :
    let γ : ℝ := Real.log 3 / Real.log 2
    let u₀ : ℝ := Real.log (iterShortcut offset x₀ : ℝ) / Real.log 2
    Real.log (iterShortcut (offset + (runsWord runs).length) x₀ : ℝ) / Real.log 2 ≤
      γ ^ runs.length * u₀ + 6 * (L : ℝ) * γ ^ runs.length ∧
    ((runsWord runs).length : ℝ) ≤
      (runs.length : ℝ) * (γ ^ runs.length * (u₀ + 6 * (L : ℝ)) + 2 * (L : ℝ)) := by
  set γ : ℝ := Real.log 3 / Real.log 2
  set u₀ : ℝ := Real.log (iterShortcut offset x₀ : ℝ) / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ_ge_3_2 : (3 / 2 : ℝ) ≤ γ := by
    have hlt : Real.log ((2 : ℝ) ^ 3) < Real.log ((3 : ℝ) ^ 2) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlt
    dsimp only [γ]
    rw [le_div_iff₀ hlog2_pos]
    norm_num at hlt
    linarith
  have hγ_ge_1 : 1 ≤ γ := le_trans (by norm_num) hγ_ge_3_2
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
  induction runs generalizing offset with
  | nil =>
    simp only [runsWord, List.flatMap_nil, List.length_nil, Nat.add_zero, pow_zero, one_mul,
      CharP.cast_eq_zero, zero_mul, le_refl, and_true]
    have hu0_nn : 0 ≤ Real.log (iterShortcut offset x₀ : ℝ) / Real.log 2 := by
      refine div_nonneg (Real.log_nonneg ?_) hlog2_pos.le
      exact_mod_cast iterShortcut_pos_local hx offset
    dsimp only [u₀]
    linarith
  | cons p rest ih =>
    have hu0_nn : 0 ≤ u₀ := by
      dsimp only [u₀]
      refine div_nonneg (Real.log_nonneg ?_) hlog2_pos.le
      exact_mod_cast iterShortcut_pos_local hx offset
    rcases p with ⟨B, e⟩
    have hp := hruns_mem (B, e) (by simp)
    have hB_pos : 1 ≤ B.length := hp.1
    have hB_le : B.length ≤ L := hp.2.1
    have he_pos : 1 ≤ e := hp.2.2
    have hB_lt : B.length < S := lt_of_le_of_lt hB_le hL_lt
    have hrep_len : (repeatBlock B e).length = e * B.length := repeatBlock_length' B e
    have hlen_cons : (runsWord ((B, e) :: rest)).length = e * B.length + (runsWord rest).length := by
      rw [runsWord_cons, List.length_append, hrep_len]
    have hrep_step : ∀ k < (repeatBlock B e).length,
        IsCollatzStep (wordAt (repeatBlock B e) k)
          (iterShortcut (offset + k) x₀) (iterShortcut (offset + k + 1) x₀) := by
      intro k hk
      have hk' : k < (runsWord ((B, e) :: rest)).length := by
        rw [hlen_cons]; omega
      have hs := hstep k hk'
      rw [runsWord_cons, wordAt_append_lt hk] at hs
      exact hs
    have hB_step : ∀ k < B.length,
        IsCollatzStep (wordAt B k) (iterShortcut (offset + k) x₀) (iterShortcut (offset + k + 1) x₀) := by
      intro k hk
      have hk' : k < (repeatBlock B e).length := by
        rw [hrep_len]
        have h1 : B.length ≤ e * B.length := Nat.le_mul_of_pos_left B.length he_pos
        omega
      have hs := hrep_step k hk'
      have h1e : repeatBlock B e = B ++ repeatBlock B (e - 1) := by
        obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le' he_pos
        rfl
      rw [h1e, wordAt_append_lt hk] at hs
      exact hs
    have hΔ_ne := primitive_cycle_proper_block_offset_ne_zero S x₀ offset hS hx hcyc hprim
      B hB_pos hB_lt hB_step
    have hrun := arbitrary_block_tandem_run_step B e (fun k => iterShortcut (offset + k) x₀)
      hB_pos he_pos (iterShortcut_pos_local hx offset)
      (fun k hk => by
        rw [show offset + (k + 1) = offset + k + 1 by ring]
        exact hrep_step k hk)
      hΔ_ne
    have hΔ_ub := delta_abs_le_two_pow_two_len B (fun k => iterShortcut (offset + k) x₀)
      (iterShortcut_pos_local hx offset)
      (fun k hk => by
        rw [show offset + (k + 1) = offset + k + 1 by ring]
        exact hB_step k hk)
    simp only [Nat.add_zero] at hrun hΔ_ub
    have h2e_le : 2 ^ (e * B.length) ≤ 2 ^ (2 * B.length) * iterShortcut offset x₀ :=
      le_trans hrun.2.1 hΔ_ub
    have hlen_run_real : ((e * B.length : ℕ) : ℝ) ≤
        Real.log (iterShortcut offset x₀ : ℝ) / Real.log 2 + 2 * (L : ℝ) := by
      have hR : ((2 ^ (e * B.length) : ℕ) : ℝ) ≤
          ((2 ^ (2 * B.length) * iterShortcut offset x₀ : ℕ) : ℝ) := by exact_mod_cast h2e_le
      have hxoff_pos : (0 : ℝ) < (iterShortcut offset x₀ : ℝ) := by
        exact_mod_cast iterShortcut_pos_local hx offset
      have hl := Real.log_le_log (by positivity) hR
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul,
        Nat.cast_mul, Real.log_mul (by positivity) hxoff_pos.ne',
        Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hl
      have h1 : ((e * B.length : ℕ) : ℝ) * Real.log 2 ≤
          Real.log (iterShortcut offset x₀ : ℝ) + 2 * (B.length : ℝ) * Real.log 2 := by
        push_cast at hl ⊢; linarith
      rw [← le_div_iff₀ hlog2_pos] at h1
      have hdiv_eq : (Real.log (iterShortcut offset x₀ : ℝ) + 2 * (B.length : ℝ) * Real.log 2) /
          Real.log 2 = Real.log (iterShortcut offset x₀ : ℝ) / Real.log 2 + 2 * (B.length : ℝ) := by
        field_simp [hlog2_pos.ne']
      have hB_leR : (B.length : ℝ) ≤ (L : ℝ) := by exact_mod_cast hB_le
      linarith
    have hlog_step1 : Real.log (iterShortcut (offset + e * B.length) x₀ : ℝ) / Real.log 2 ≤
        γ * (Real.log (iterShortcut offset x₀ : ℝ) / Real.log 2 + 2 * (L : ℝ)) := by
      have hB_leR : (B.length : ℝ) ≤ (L : ℝ) := by exact_mod_cast hB_le
      have h1 : Real.log (iterShortcut (offset + e * B.length) x₀ : ℝ) / Real.log 2 ≤
          γ * (Real.log (iterShortcut offset x₀ : ℝ) / Real.log 2 + 2 * (B.length : ℝ)) := hrun.2.2
      have h2 : γ * (Real.log (iterShortcut offset x₀ : ℝ) / Real.log 2 + 2 * (B.length : ℝ)) ≤
          γ * (Real.log (iterShortcut offset x₀ : ℝ) / Real.log 2 + 2 * (L : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact le_trans h1 h2
    have hrest_step : ∀ k < (runsWord rest).length,
        IsCollatzStep (wordAt (runsWord rest) k)
          (iterShortcut (offset + e * B.length + k) x₀)
          (iterShortcut (offset + e * B.length + k + 1) x₀) := by
      intro k hk
      have hk' : e * B.length + k < (runsWord ((B, e) :: rest)).length := by
        rw [hlen_cons]; omega
      have hs := hstep (e * B.length + k) hk'
      rw [runsWord_cons, wordAt_append_ge (by omega : (repeatBlock B e).length ≤ e * B.length + k),
        hrep_len, Nat.add_sub_cancel_left] at hs
      simpa [Nat.add_assoc] using hs
    have ih_rest := ih (offset + e * B.length)
      (fun q hq => hruns_mem q (by simp [hq])) hrest_step
    dsimp only at ih_rest
    set u₁ := Real.log (iterShortcut (offset + e * B.length) x₀ : ℝ) / Real.log 2
    have hcons_len_real : ((runsWord ((B, e) :: rest)).length : ℝ) =
        (e * B.length : ℝ) + ((runsWord rest).length : ℝ) := by
      rw [hlen_cons]; push_cast; rfl
    have hpow_succ : γ ^ (rest.length + 1) = γ ^ rest.length * γ := pow_succ γ rest.length
    have hstep_comb : γ ^ rest.length * u₁ + 6 * (L : ℝ) * γ ^ rest.length ≤
        γ ^ (rest.length + 1) * u₀ + 6 * (L : ℝ) * γ ^ (rest.length + 1) := by
      have h1 : γ ^ rest.length * u₁ ≤ γ ^ rest.length * (γ * (u₀ + 2 * (L : ℝ))) :=
        mul_le_mul_of_nonneg_left hlog_step1 (by positivity)
      have h2 : γ ^ rest.length * (γ * (u₀ + 2 * (L : ℝ))) + 6 * (L : ℝ) * γ ^ rest.length =
          γ ^ (rest.length + 1) * u₀ + (2 * γ + 6) * (L : ℝ) * γ ^ rest.length := by
        rw [hpow_succ]; ring
      have h3 : (2 * γ + 6) ≤ 6 * γ := by linarith
      have h4 : (2 * γ + 6) * (L : ℝ) * γ ^ rest.length ≤ 6 * γ * (L : ℝ) * γ ^ rest.length := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right h3 hL_nn
      have h5 : 6 * γ * (L : ℝ) * γ ^ rest.length = 6 * (L : ℝ) * γ ^ (rest.length + 1) := by
        rw [hpow_succ]; ring
      linarith
    refine ⟨?_, ?_⟩
    · rw [hlen_cons, ← Nat.add_assoc, List.length_cons]
      exact le_trans ih_rest.1 hstep_comb
    · rw [hcons_len_real, List.length_cons]
      have hγ_pow_mono : γ ^ rest.length ≤ γ ^ (rest.length + 1) := by
        rw [hpow_succ]; exact le_mul_of_one_le_right (by positivity) hγ_ge_1
      have hhead_le : ((e * B.length : ℕ) : ℝ) ≤
          γ ^ (rest.length + 1) * (u₀ + 6 * (L : ℝ)) + 2 * (L : ℝ) := by
        have h1 : u₀ ≤ γ ^ (rest.length + 1) * (u₀ + 6 * (L : ℝ)) := by
          have h11 : 1 ≤ γ ^ (rest.length + 1) := one_le_pow₀ hγ_ge_1
          have h12 : u₀ ≤ u₀ + 6 * (L : ℝ) := by linarith
          calc u₀ ≤ u₀ + 6 * (L : ℝ) := h12
            _ = 1 * (u₀ + 6 * (L : ℝ)) := (one_mul _).symm
            _ ≤ γ ^ (rest.length + 1) * (u₀ + 6 * (L : ℝ)) :=
                mul_le_mul_of_nonneg_right h11 (by linarith)
        linarith
      have htail_le : ((runsWord rest).length : ℝ) ≤
          (rest.length : ℝ) * (γ ^ (rest.length + 1) * (u₀ + 6 * (L : ℝ)) + 2 * (L : ℝ)) := by
        have h1 : γ ^ rest.length * (u₁ + 6 * (L : ℝ)) ≤
            γ ^ (rest.length + 1) * (u₀ + 6 * (L : ℝ)) := by
          calc γ ^ rest.length * (u₁ + 6 * (L : ℝ))
              = γ ^ rest.length * u₁ + 6 * (L : ℝ) * γ ^ rest.length := by ring
            _ ≤ γ ^ (rest.length + 1) * u₀ + 6 * (L : ℝ) * γ ^ (rest.length + 1) := hstep_comb
            _ = γ ^ (rest.length + 1) * (u₀ + 6 * (L : ℝ)) := by ring
        have h2 : γ ^ rest.length * (u₁ + 6 * (L : ℝ)) + 2 * (L : ℝ) ≤
            γ ^ (rest.length + 1) * (u₀ + 6 * (L : ℝ)) + 2 * (L : ℝ) := by linarith
        have h3 : (rest.length : ℝ) * (γ ^ rest.length * (u₁ + 6 * (L : ℝ)) + 2 * (L : ℝ)) ≤
            (rest.length : ℝ) * (γ ^ (rest.length + 1) * (u₀ + 6 * (L : ℝ)) + 2 * (L : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        exact le_trans ih_rest.2 h3
      have hadd_le : ((e * B.length : ℕ) : ℝ) + ((runsWord rest).length : ℝ) ≤
          ((rest.length : ℝ) + 1) * (γ ^ (rest.length + 1) * (u₀ + 6 * (L : ℝ)) + 2 * (L : ℝ)) := by
        linarith
      push_cast at hadd_le ⊢
      exact hadd_le

private lemma isCollatzStep_to_genAffine_local {b : Bool} {u v : ℕ}
    (hs : IsCollatzStep b u v) : IsGenAffineStep 2 3 1 b (u : ℤ) (v : ℤ) := by
  unfold IsCollatzStep at hs
  unfold IsGenAffineStep
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢; exact_mod_cast hs.2
  · simp only [↓reduceIte] at hs ⊢; exact_mod_cast hs.2

private lemma real_log_rpow_bound_aux {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 20 * x ^ ((1 : ℝ) / 20) := by
  have hx0 : 0 < x := by linarith
  have hpow_pos : 0 < x ^ ((1 : ℝ) / 20) := Real.rpow_pos_of_pos hx0 _
  have hle := Real.log_le_sub_one_of_pos hpow_pos
  rw [Real.log_rpow hx0] at hle
  linarith

/-- **Universal Multi-Block Tandem-Run Cycle Bound & Asymptotic Exclusion:**
For any logarithmic linear-form measure `HasLogMeasure 2 3 C κ` (`0 < C ≤ K`),
1. There exists `C_run > 0` such that along any primitive `S`-periodic positive shortcut
   cycle (`2 < S`) partitioned into `r ≥ 1` arbitrary proper block runs `w = B_1^{e_1} ++ ... ++ B_r^{e_r}`
   (`1 ≤ |B_i| < S`, `L = max_i |B_i|`),
   `(S : ℝ) ≤ C_run * r * (Real.log 3 / Real.log 2) ^ r * (Real.log S / Real.log 2 + L)`.
2. There exists `M₀ ≥ 1` such that whenever `M₀ ≤ (S : ℝ) / (L : ℝ)` and
   `r ≤ (1046 / 1000) * (Real.log (S / L) / Real.log 2)`, no such cycle exists. -/
theorem universal_multiblock_tandem_run_cycle_bound
    (K κ : ℕ) (C : ℝ) (hC_pos : 0 < C) (hC_le : C ≤ (K : ℝ))
    (hmeas : HasLogMeasure 2 3 C κ) :
    (∃ C_run : ℝ, 0 < C_run ∧
      ∀ (S x₀ : ℕ) (runs : List (List Bool × ℕ)),
        2 < S → 1 ≤ x₀ →
        iterShortcut S x₀ = x₀ →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
        1 ≤ runs.length →
        (∀ p ∈ runs, 1 ≤ p.1.length ∧ p.1.length < S ∧ 1 ≤ p.2) →
        (runsWord runs).length = S →
        (∀ k < S, IsCollatzStep (wordAt (runsWord runs) k) (iterShortcut k x₀) (iterShortcut (k + 1) x₀)) →
        (S : ℝ) ≤ C_run * (runs.length : ℝ) * (Real.log 3 / Real.log 2) ^ runs.length *
          (Real.log (S : ℝ) / Real.log 2 + (maxBlockLen runs : ℝ))) ∧
    (∃ M₀ : ℝ, 1 ≤ M₀ ∧
      ∀ (S x₀ : ℕ) (runs : List (List Bool × ℕ)),
        2 < S → 1 ≤ x₀ →
        iterShortcut S x₀ = x₀ →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
        1 ≤ runs.length →
        (∀ p ∈ runs, 1 ≤ p.1.length ∧ p.1.length < S ∧ 1 ≤ p.2) →
        (runsWord runs).length = S →
        (∀ k < S, IsCollatzStep (wordAt (runsWord runs) k) (iterShortcut k x₀) (iterShortcut (k + 1) x₀)) →
        (runs.length : ℝ) ≤ (1046 / 1000 : ℝ) * (Real.log ((S : ℝ) / (maxBlockLen runs : ℝ)) / Real.log 2) →
        M₀ ≤ (S : ℝ) / (maxBlockLen runs : ℝ) →
        False) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set γ : ℝ := Real.log 3 / Real.log 2
  have hγ_ge_1 : 1 ≤ γ := by
    rw [one_le_div hlog2_pos]; exact Real.log_le_log (by norm_num) (by norm_num)
  have hγ_lt_2 : γ < 2 := by
    dsimp only [γ]
    rw [div_lt_iff₀ hlog2_pos]
    have h1 : Real.log 3 < Real.log ((2 : ℝ) ^ 2) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h1
    norm_num at h1
    linarith
  have hK_ge_1 : 1 ≤ K := by
    have hKR : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le hC_pos hC_le
    exact_mod_cast hKR
  set A₀ : ℝ := Real.log (K : ℝ) / Real.log 2 + ((κ + 1 : ℕ) : ℝ) + 6
  have hA0_pos : 0 < A₀ := by
    dsimp only [A₀]
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge_1
    have hlogK : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg hK1
    positivity
  set C_run : ℝ := 32 * (A₀ + 2)
  have hCrun_pos : 0 < C_run := by dsimp only [C_run]; positivity
  have hbound :
      ∀ (S x₀ : ℕ) (runs : List (List Bool × ℕ)),
        2 < S → 1 ≤ x₀ →
        iterShortcut S x₀ = x₀ →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
        1 ≤ runs.length →
        (∀ p ∈ runs, 1 ≤ p.1.length ∧ p.1.length < S ∧ 1 ≤ p.2) →
        (runsWord runs).length = S →
        (∀ k < S, IsCollatzStep (wordAt (runsWord runs) k) (iterShortcut k x₀) (iterShortcut (k + 1) x₀)) →
        (S : ℝ) ≤ C_run * (runs.length : ℝ) * γ ^ runs.length *
          (Real.log (S : ℝ) / Real.log 2 + (maxBlockLen runs : ℝ)) := by
    intro S x₀ runs hS hx hcyc hprim hr_pos hruns_mem hw_len hstep
    set w := runsWord runs
    have hper_x : ∀ k, iterShortcut (k + S) x₀ = iterShortcut k x₀ :=
      iterShortcut_periodic_add_local hcyc
    have hstep_mod : ∀ k, IsCollatzStep (wordAt w (k % w.length))
        (iterShortcut k x₀) (iterShortcut (k + 1) x₀) := by
      intro k
      have hk_lt : k % w.length < S := by rw [hw_len]; exact Nat.mod_lt k (by omega)
      have hs := hstep (k % w.length) hk_lt
      rw [hw_len] at hs ⊢
      have hkm : iterShortcut (k % S) x₀ = iterShortcut k x₀ :=
        (iterShortcut_periodic_mod_local hcyc k).symm
      have hkm1 : iterShortcut (k % S + 1) x₀ = iterShortcut (k + 1) x₀ := by
        rw [iterShortcut_succ_right, iterShortcut_succ_right, hkm]
      rwa [hkm, hkm1] at hs
    have hw_ones : 1 ≤ shortcutOnes w := by
      by_contra h0
      have h0' : shortcutOnes w = 0 := by omega
      have hblk := list_block_eq_z w (fun k => iterShortcut k x₀) (by rwa [hw_len])
      rw [hw_len, h0', pow_zero, one_mul] at hblk
      have hdw0 : shortcutWordDrift w = 0 := by
        have hw_false : ∀ u : List Bool, shortcutOnes u = 0 → ∀ b ∈ u, b = false := by
          intro u hu
          induction u with
          | nil => simp
          | cons b bs ih =>
            simp only [shortcutOnes] at hu
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hu
              intro x hx'
              rcases List.mem_cons.mp hx' with rfl | hmem
              · rfl
              · exact ih hu x hmem
            · simp at hu
        have hd_zero : ∀ u : List Bool, (∀ b ∈ u, b = false) → shortcutWordDrift u = 0 := by
          intro u hu
          induction u with
          | nil => simp [shortcutWordDrift]
          | cons b bs ih =>
            have hb : b = false := hu b (by simp)
            subst hb
            simp [shortcutWordDrift, ih (fun x hx' => hu x (by simp [hx']))]
        exact hd_zero w (hw_false w h0')
      rw [hdw0, Nat.cast_zero, add_zero] at hblk
      have hcyc' : iterShortcut S x₀ = x₀ := hcyc
      have h0x : iterShortcut 0 x₀ = x₀ := rfl
      rw [hcyc', h0x] at hblk
      have h2S : (2 : ℤ) ^ S = 1 := by
        have hxpos : (0 : ℤ) < (x₀ : ℤ) := by exact_mod_cast hx
        nlinarith
      have h2S_gt : (1 : ℤ) < (2 : ℤ) ^ S := by
        have h1 : 1 < 2 ^ S := by
          calc 1 < 2 ^ 1 := by decide
            _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) (by omega)
        exact_mod_cast h1
      omega
    have hratio : 3 ^ shortcutOnes w < 2 ^ w.length := by
      have hblk := list_block_eq_z w (fun k => iterShortcut k x₀) (by rwa [hw_len])
      have h0x : iterShortcut 0 x₀ = x₀ := rfl
      change (2 : ℤ) ^ w.length * (iterShortcut w.length x₀ : ℤ) =
          (3 : ℤ) ^ shortcutOnes w * (iterShortcut 0 x₀ : ℤ) + (shortcutWordDrift w : ℤ) at hblk
      rw [hw_len, hcyc, h0x] at hblk
      have hdw_pos : 1 ≤ shortcutWordDrift w := by
        have hdw_fn : ∀ u : List Bool, 1 ≤ shortcutOnes u → 1 ≤ shortcutWordDrift u := by
          intro u hu
          induction u with
          | nil => simp [shortcutOnes] at hu
          | cons b bs ih =>
            cases b
            · simp only [shortcutOnes, Bool.false_eq_true, ↓reduceIte, zero_add] at hu
              simp only [shortcutWordDrift]
              have := ih hu
              omega
            · simp only [shortcutWordDrift]
              have hp : 1 ≤ 3 ^ shortcutOnes bs := Nat.one_le_pow _ _ (by decide)
              omega
        exact hdw_fn w hw_ones
      have h32 : (3 : ℤ) ^ shortcutOnes w * (x₀ : ℤ) < (2 : ℤ) ^ S * (x₀ : ℤ) := by
        have hd : (0 : ℤ) < (shortcutWordDrift w : ℤ) := by exact_mod_cast hdw_pos
        linarith
      have hnat : 3 ^ shortcutOnes w * x₀ < 2 ^ S * x₀ := by exact_mod_cast h32
      rw [hw_len]
      exact Nat.lt_of_mul_lt_mul_right hnat
    have hmin_poly := gen_log_measure_cycle_min_poly_bound (a := 2) (b := 3) (K := K) (κ := κ)
      (by decide) (by decide) hC_pos hC_le hmeas w hw_ones hratio
      (fun k => iterShortcut k x₀) (iterShortcut_pos_local hx)
      (by simpa [hw_len] using hper_x)
      (fun k => isCollatzStep_to_genAffine_local (hstep_mod k))
    obtain ⟨r₀, hr₀_lt, _, h3xr₀_le⟩ := hmin_poly
    have hxr₀_le : iterShortcut r₀ x₀ ≤ K * S ^ (κ + 1) := by
      rw [hw_len] at h3xr₀_le; omega
    obtain ⟨runs', hruns'_le, hruns'_pos, hruns'_mem, hruns'_word⟩ :=
      rotateWordLeft_runs_split runs r₀ (fun p hp =>
        let h := hruns_mem p hp; ⟨h.1, h.2.2⟩) hr₀_lt
    have hL_lt : maxBlockLen runs < S := by
      have hL_le : maxBlockLen runs ≤ S - 1 := by
        unfold maxBlockLen
        apply foldl_max_le_of_all (by omega)
        intro x hx'
        rcases List.mem_map.mp hx' with ⟨p, hp, rfl⟩
        have hlt := (hruns_mem p hp).2.1
        omega
      omega
    have hruns'_len : (runsWord runs').length = S := by
      rw [hruns'_word, rotateWordLeft_length, hw_len]
    have hruns'_step : ∀ k < (runsWord runs').length,
        IsCollatzStep (wordAt (runsWord runs') k)
          (iterShortcut (r₀ + k) x₀) (iterShortcut (r₀ + k + 1) x₀) := by
      intro k hk
      have hk_w : k < w.length := by
        change k < (runsWord runs).length
        rw [hw_len, ← hruns'_len]; exact hk
      have hwat : wordAt (runsWord runs') k = wordAt w ((r₀ + k) % w.length) := by
        rw [hruns'_word]
        change wordAt (rotateWordLeft r₀ (runsWord runs)) k =
          wordAt (runsWord runs) ((r₀ + k) % (runsWord runs).length)
        rw [wordAt_rotateWordLeft r₀ hk_w, Nat.add_comm k r₀]
      rw [hwat]
      simpa [Nat.add_assoc] using hstep_mod (r₀ + k)
    have hcas := runsWord_height_cascade S x₀ r₀ hS hx hcyc hprim (maxBlockLen runs) hL_lt
      runs' hruns'_mem hruns'_step
    dsimp only at hcas
    rw [hruns'_len] at hcas
    have hu0_le : Real.log (iterShortcut r₀ x₀ : ℝ) / Real.log 2 ≤
        A₀ * (Real.log (S : ℝ) / Real.log 2) := by
      have hR : (iterShortcut r₀ x₀ : ℝ) ≤ (K : ℝ) * (S : ℝ) ^ (κ + 1) := by
        exact_mod_cast hxr₀_le
      have hx_posR : (0 : ℝ) < (iterShortcut r₀ x₀ : ℝ) := by
        exact_mod_cast iterShortcut_pos_local hx r₀
      have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_ge_1
      have hS_posR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
      have hl := Real.log_le_log hx_posR hR
      rw [Real.log_mul hK_posR.ne' (by positivity), Real.log_pow] at hl
      have hlogS_ge_1 : 1 ≤ Real.log (S : ℝ) / Real.log 2 := by
        rw [one_le_div hlog2_pos]
        exact Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ S))
      have h1 : Real.log (iterShortcut r₀ x₀ : ℝ) / Real.log 2 ≤
          Real.log (K : ℝ) / Real.log 2 + ((κ + 1 : ℕ) : ℝ) * (Real.log (S : ℝ) / Real.log 2) := by
        rw [div_le_iff₀ hlog2_pos]
        have heq : (Real.log (K : ℝ) / Real.log 2 +
            ((κ + 1 : ℕ) : ℝ) * (Real.log (S : ℝ) / Real.log 2)) * Real.log 2 =
            Real.log (K : ℝ) + ((κ + 1 : ℕ) : ℝ) * Real.log (S : ℝ) := by
          field_simp [hlog2_pos.ne']
        linarith
      have hlogK_nn : 0 ≤ Real.log (K : ℝ) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast hK_ge_1)) hlog2_pos.le
      dsimp only [A₀]
      nlinarith
    have hL_nn : (0 : ℝ) ≤ (maxBlockLen runs : ℝ) := Nat.cast_nonneg _
    have hS_log_nn : 0 ≤ Real.log (S : ℝ) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ S))) hlog2_pos.le
    have h1 : γ ^ runs'.length * (Real.log (iterShortcut r₀ x₀ : ℝ) / Real.log 2 + 6 * (maxBlockLen runs : ℝ)) +
          2 * (maxBlockLen runs : ℝ) ≤
        γ ^ runs'.length * (A₀ + 2) * (Real.log (S : ℝ) / Real.log 2 + (maxBlockLen runs : ℝ)) := by
      have h_inner : Real.log (iterShortcut r₀ x₀ : ℝ) / Real.log 2 + 6 * (maxBlockLen runs : ℝ) ≤
          A₀ * (Real.log (S : ℝ) / Real.log 2 + (maxBlockLen runs : ℝ)) := by
        have hA0_ge6 : 6 ≤ A₀ := by
          dsimp only [A₀]
          have hlogK_nn : 0 ≤ Real.log (K : ℝ) / Real.log 2 :=
            div_nonneg (Real.log_nonneg (by exact_mod_cast hK_ge_1)) hlog2_pos.le
          linarith [show (0 : ℝ) ≤ ((κ + 1 : ℕ) : ℝ) by positivity]
        nlinarith
      have h1_le_g : 1 ≤ γ ^ runs'.length := one_le_pow₀ hγ_ge_1
      have hmul := mul_le_mul_of_nonneg_left h_inner (by positivity : 0 ≤ γ ^ runs'.length)
      have h2_le : 2 * (maxBlockLen runs : ℝ) ≤
          γ ^ runs'.length * (2 * (Real.log (S : ℝ) / Real.log 2 + (maxBlockLen runs : ℝ))) := by
        have h2a : (maxBlockLen runs : ℝ) ≤ Real.log (S : ℝ) / Real.log 2 + (maxBlockLen runs : ℝ) := by
          linarith
        calc 2 * (maxBlockLen runs : ℝ)
            ≤ 1 * (2 * (Real.log (S : ℝ) / Real.log 2 + (maxBlockLen runs : ℝ))) := by linarith
          _ ≤ γ ^ runs'.length * (2 * (Real.log (S : ℝ) / Real.log 2 + (maxBlockLen runs : ℝ))) :=
              mul_le_mul_of_nonneg_right h1_le_g (by positivity)
      linarith
    have hr'_le : (runs'.length : ℝ) ≤ 4 * (runs.length : ℝ) := by
      have h1 : runs'.length ≤ 4 * runs.length := by omega
      exact_mod_cast h1
    have hγ_pow_le : γ ^ runs'.length ≤ 8 * γ ^ runs.length := by
      have h1 : γ ^ runs'.length ≤ γ ^ (runs.length + 3) :=
        pow_le_pow_right₀ hγ_ge_1 hruns'_le
      have h2 : γ ^ (runs.length + 3) = γ ^ 3 * γ ^ runs.length := by
        rw [pow_add]; ring
      have h3 : γ ^ 3 ≤ 8 := by
        have : γ ^ 3 ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hγ_lt_2.le 3
        linarith
      have h4 : γ ^ 3 * γ ^ runs.length ≤ 8 * γ ^ runs.length :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      linarith
    have hcomb1 : (runs'.length : ℝ) *
          (γ ^ runs'.length * (Real.log (iterShortcut r₀ x₀ : ℝ) / Real.log 2 + 6 * (maxBlockLen runs : ℝ)) +
            2 * (maxBlockLen runs : ℝ)) ≤
        (runs'.length : ℝ) *
          (γ ^ runs'.length * (A₀ + 2) * (Real.log (S : ℝ) / Real.log 2 + (maxBlockLen runs : ℝ))) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    have hcomb2 : (runs'.length : ℝ) *
          (γ ^ runs'.length * (A₀ + 2) * (Real.log (S : ℝ) / Real.log 2 + (maxBlockLen runs : ℝ))) ≤
        C_run * (runs.length : ℝ) * γ ^ runs.length *
          (Real.log (S : ℝ) / Real.log 2 + (maxBlockLen runs : ℝ)) := by
      dsimp only [C_run]
      have hfac_nn : 0 ≤ (A₀ + 2) * (Real.log (S : ℝ) / Real.log 2 + (maxBlockLen runs : ℝ)) := by
        positivity
      have hm := mul_le_mul hr'_le hγ_pow_le (by positivity) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hm hfac_nn
      linarith
    exact le_trans hcas.2 (le_trans hcomb1 hcomb2)
  refine ⟨⟨C_run, hCrun_pos, hbound⟩, ?_⟩
  have hlog_g_lt : Real.log γ < (3 / 4 : ℝ) * Real.log 2 := by
    have h58 : γ < 8 / 5 := by
      dsimp only [γ]
      rw [div_lt_iff₀ hlog2_pos]
      have hl : Real.log ((3 : ℝ) ^ 5) < Real.log ((2 : ℝ) ^ 8) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_pow, Real.log_pow] at hl
      norm_num at hl
      linarith
    have h85 : Real.log ((8 / 5 : ℝ) ^ 4) < Real.log ((2 : ℝ) ^ 3) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h85
    have hγ_pos : 0 < γ := div_pos hlog3_pos hlog2_pos
    have hl : Real.log γ < Real.log (8 / 5) := Real.log_lt_log hγ_pos h58
    norm_num at h85
    linarith
  set B_const : ℝ := C_run * (1046 / 1000 : ℝ) * (20 / Real.log 2) * (20 / Real.log 2 + 3) + 1
  have hB_pos : 1 ≤ B_const := by
    dsimp only [B_const]
    linarith [show (0 : ℝ) ≤ C_run * (1046 / 1000 : ℝ) * (20 / Real.log 2) * (20 / Real.log 2 + 3) by
      positivity]
  set M₀ : ℝ := max 2 (B_const ^ 10)
  have hM0_ge_2 : 2 ≤ M₀ := le_max_left _ _
  refine ⟨M₀, by linarith, ?_⟩
  intro S x₀ runs hS hx hcyc hprim hr_pos hruns_mem hw_len hstep hr_le hM_ge
  have hbd := hbound S x₀ runs hS hx hcyc hprim hr_pos hruns_mem hw_len hstep
  set L : ℕ := maxBlockLen runs
  have hL_pos : 1 ≤ L := maxBlockLen_pos runs
  have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hL_ge1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
  set M : ℝ := (S : ℝ) / (L : ℝ)
  have hM_ge2 : 2 ≤ M := le_trans hM0_ge_2 hM_ge
  have hM_pos : 0 < M := by linarith
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have hγr_le : γ ^ runs.length ≤ M ^ ((4 : ℝ) / 5) := by
    have hr_nn : (0 : ℝ) ≤ (runs.length : ℝ) := Nat.cast_nonneg _
    have hγ_pos : 0 < γ := by positivity
    rw [← Real.rpow_natCast γ runs.length, Real.rpow_def_of_pos hγ_pos,
      Real.rpow_def_of_pos hM_pos]
    apply Real.exp_le_exp.mpr
    have hlog_g_nn : 0 ≤ Real.log γ := Real.log_nonneg hγ_ge_1
    have h1 : (runs.length : ℝ) * Real.log γ ≤
        ((1046 / 1000 : ℝ) * (Real.log M / Real.log 2)) * ((3 / 4 : ℝ) * Real.log 2) := by
      exact mul_le_mul hr_le hlog_g_lt.le hlog_g_nn (by positivity)
    have h2 : ((1046 / 1000 : ℝ) * (Real.log M / Real.log 2)) * ((3 / 4 : ℝ) * Real.log 2) =
        (3138 / 4000 : ℝ) * Real.log M := by
      field_simp [hlog2_pos.ne']; ring
    have h3 : (3138 / 4000 : ℝ) * Real.log M ≤ (4 / 5 : ℝ) * Real.log M := by
      exact mul_le_mul_of_nonneg_right (by norm_num) hlogM_nn
    linarith
  have hlogSL_le : Real.log (S : ℝ) / Real.log 2 + (L : ℝ) ≤
      (Real.log M / Real.log 2 + 3) * (L : ℝ) := by
    have hS_eq : (S : ℝ) = M * (L : ℝ) := by
      dsimp only [M]; field_simp [hL_posR.ne']
    have hlogS : Real.log (S : ℝ) = Real.log M + Real.log (L : ℝ) := by
      rw [hS_eq, Real.log_mul hM_pos.ne' hL_posR.ne']
    have hlogL_le : Real.log (L : ℝ) ≤ (L : ℝ) := by
      have := Real.log_le_sub_one_of_pos hL_posR
      linarith
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogL_div : Real.log (L : ℝ) / Real.log 2 ≤ 2 * (L : ℝ) := by
      rw [div_le_iff₀ hlog2_pos]
      have hL_nn : (0 : ℝ) ≤ (L : ℝ) := hL_posR.le
      nlinarith
    have hdiv_le : Real.log M / Real.log 2 ≤ (Real.log M / Real.log 2) * (L : ℝ) :=
      le_mul_of_one_le_right (div_nonneg hlogM_nn hlog2_pos.le) hL_ge1R
    rw [hlogS, add_div]
    linarith
  have hlogM_rpow : Real.log M ≤ 20 * M ^ ((1 : ℝ) / 20) :=
    real_log_rpow_bound_aux (by linarith)
  have hM_rpow1 : 1 ≤ M ^ ((1 : ℝ) / 20) := Real.one_le_rpow (by linarith) (by norm_num)
  have hRHS_bound : C_run * (runs.length : ℝ) * γ ^ runs.length *
        (Real.log (S : ℝ) / Real.log 2 + (L : ℝ)) ≤
      (B_const - 1) * M ^ ((9 : ℝ) / 10) * (L : ℝ) := by
    have hterm_r : (runs.length : ℝ) ≤ (1046 / 1000 : ℝ) * (20 / Real.log 2) * M ^ ((1 : ℝ) / 20) := by
      have h1 : Real.log M / Real.log 2 ≤ (20 / Real.log 2) * M ^ ((1 : ℝ) / 20) := by
        rw [div_eq_mul_inv, show (20 / Real.log 2) * M ^ ((1 : ℝ) / 20) =
            (20 * M ^ ((1 : ℝ) / 20)) * (Real.log 2)⁻¹ by ring]
        exact mul_le_mul_of_nonneg_right hlogM_rpow (inv_nonneg.mpr hlog2_pos.le)
      have h2 : (1046 / 1000 : ℝ) * (Real.log M / Real.log 2) ≤
          (1046 / 1000 : ℝ) * ((20 / Real.log 2) * M ^ ((1 : ℝ) / 20)) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
      linarith
    have hterm_log : Real.log M / Real.log 2 + 3 ≤
        (20 / Real.log 2 + 3) * M ^ ((1 : ℝ) / 20) := by
      have h1 : Real.log M / Real.log 2 ≤ (20 / Real.log 2) * M ^ ((1 : ℝ) / 20) := by
        rw [div_eq_mul_inv, show (20 / Real.log 2) * M ^ ((1 : ℝ) / 20) =
            (20 * M ^ ((1 : ℝ) / 20)) * (Real.log 2)⁻¹ by ring]
        exact mul_le_mul_of_nonneg_right hlogM_rpow (inv_nonneg.mpr hlog2_pos.le)
      linarith
    have hrpow_sum : M ^ ((1 : ℝ) / 20) * M ^ ((4 : ℝ) / 5) * M ^ ((1 : ℝ) / 20) =
        M ^ ((9 : ℝ) / 10) := by
      rw [← Real.rpow_add hM_pos, ← Real.rpow_add hM_pos]
      congr 1; norm_num
    have h1 : C_run * (runs.length : ℝ) * γ ^ runs.length ≤
        C_run * ((1046 / 1000 : ℝ) * (20 / Real.log 2) * M ^ ((1 : ℝ) / 20)) * M ^ ((4 : ℝ) / 5) := by
      apply mul_le_mul _ hγr_le (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hterm_r hCrun_pos.le
    have h2 : Real.log (S : ℝ) / Real.log 2 + (L : ℝ) ≤
        ((20 / Real.log 2 + 3) * M ^ ((1 : ℝ) / 20)) * (L : ℝ) := by
      exact le_trans hlogSL_le (mul_le_mul_of_nonneg_right hterm_log hL_posR.le)
    have h3 : C_run * (runs.length : ℝ) * γ ^ runs.length *
          (Real.log (S : ℝ) / Real.log 2 + (L : ℝ)) ≤
        (C_run * ((1046 / 1000 : ℝ) * (20 / Real.log 2) * M ^ ((1 : ℝ) / 20)) * M ^ ((4 : ℝ) / 5)) *
          (((20 / Real.log 2 + 3) * M ^ ((1 : ℝ) / 20)) * (L : ℝ)) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : (C_run * ((1046 / 1000 : ℝ) * (20 / Real.log 2) * M ^ ((1 : ℝ) / 20)) * M ^ ((4 : ℝ) / 5)) *
          (((20 / Real.log 2 + 3) * M ^ ((1 : ℝ) / 20)) * (L : ℝ)) =
        (B_const - 1) * M ^ ((9 : ℝ) / 10) * (L : ℝ) := by
      dsimp only [B_const]
      calc (C_run * ((1046 / 1000 : ℝ) * (20 / Real.log 2) * M ^ ((1 : ℝ) / 20)) * M ^ ((4 : ℝ) / 5)) *
            (((20 / Real.log 2 + 3) * M ^ ((1 : ℝ) / 20)) * (L : ℝ))
          = (C_run * (1046 / 1000 : ℝ) * (20 / Real.log 2) * (20 / Real.log 2 + 3)) *
              (M ^ ((1 : ℝ) / 20) * M ^ ((4 : ℝ) / 5) * M ^ ((1 : ℝ) / 20)) * (L : ℝ) := by ring
        _ = (C_run * (1046 / 1000 : ℝ) * (20 / Real.log 2) * (20 / Real.log 2 + 3)) *
              M ^ ((9 : ℝ) / 10) * (L : ℝ) := by rw [hrpow_sum]
        _ = (C_run * (1046 / 1000 : ℝ) * (20 / Real.log 2) * (20 / Real.log 2 + 3) + 1 - 1) *
              M ^ ((9 : ℝ) / 10) * (L : ℝ) := by ring
    exact le_trans h3 (le_of_eq h4)
  have hB_lt_M10 : B_const - 1 < M ^ ((1 : ℝ) / 10) := by
    have hB_nn : 0 ≤ B_const := by linarith
    have hM_ge_B10 : B_const ^ (10 : ℝ) ≤ M := by
      have h1 : B_const ^ (10 : ℕ) ≤ M := le_trans (le_max_right _ _) hM_ge
      simpa [Real.rpow_natCast] using h1
    have h1 : (B_const ^ (10 : ℝ)) ^ ((1 : ℝ) / 10) ≤ M ^ ((1 : ℝ) / 10) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hB_nn _) hM_ge_B10 (by norm_num)
    rw [← Real.rpow_mul hB_nn, show (10 : ℝ) * (1 / 10 : ℝ) = 1 by norm_num,
      Real.rpow_one] at h1
    exact lt_of_lt_of_le (sub_one_lt B_const) h1
  have hstrict : (B_const - 1) * M ^ ((9 : ℝ) / 10) * (L : ℝ) < (S : ℝ) := by
    have h1 : (B_const - 1) * M ^ ((9 : ℝ) / 10) < M ^ ((1 : ℝ) / 10) * M ^ ((9 : ℝ) / 10) :=
      mul_lt_mul_of_pos_right hB_lt_M10 (Real.rpow_pos_of_pos hM_pos _)
    have h2 : M ^ ((1 : ℝ) / 10) * M ^ ((9 : ℝ) / 10) = M := by
      rw [← Real.rpow_add hM_pos, show (1 / 10 : ℝ) + 9 / 10 = 1 by norm_num, Real.rpow_one]
    rw [h2] at h1
    have h3 : (B_const - 1) * M ^ ((9 : ℝ) / 10) * (L : ℝ) < M * (L : ℝ) :=
      mul_lt_mul_of_pos_right h1 hL_posR
    have h4 : M * (L : ℝ) = (S : ℝ) := by dsimp only [M]; field_simp [hL_posR.ne']
    exact lt_of_lt_of_eq h3 h4
  exact absurd (le_trans hbd hRHS_bound) (not_le_of_gt hstrict)

/-! ## 3. Three-Block Non-Stern–Brocot Witness (`S = 5300`, `1800` Circuits) -/

private def b1_5300 : List Bool := [true, true, false, true, false]
private def b2_5300 : List Bool := [true, true, true, false, true, false, false]
private def b3_5300 : List Bool := [true, false, true, true, false, false]

private def w5300 : List Bool :=
  repeatBlock b1_5300 400 ++ repeatBlock b2_5300 300 ++ repeatBlock b3_5300 200

private def repeatCircuits5300 : List (ℕ × ℕ) → ℕ → List (ℕ × ℕ)
  | _, 0 => []
  | c, n + 1 => c ++ repeatCircuits5300 c n

private lemma repeatCircuits5300_length (c : List (ℕ × ℕ)) (n : ℕ) :
    (repeatCircuits5300 c n).length = n * c.length := by
  induction n with
  | zero => simp [repeatCircuits5300]
  | succ n ih => simp [repeatCircuits5300, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

private lemma circuitWord_level0_append (c₁ c₂ : List (ℕ × ℕ)) :
    circuitWord [false] [true] (c₁ ++ c₂) =
      circuitWord [false] [true] c₁ ++ circuitWord [false] [true] c₂ := by
  induction c₁ with
  | nil => simp [circuitWord]
  | cons p rest ih =>
    rcases p with ⟨b, a⟩
    simp only [List.cons_append, circuitWord, ih, List.append_assoc]

private lemma circuitWord_level0_repeat (c : List (ℕ × ℕ)) (n : ℕ) :
    circuitWord [false] [true] (repeatCircuits5300 c n) =
      repeatBlock (circuitWord [false] [true] c) n := by
  induction n with
  | zero => simp [repeatCircuits5300, circuitWord, repeatBlock]
  | succ n ih =>
    simp only [repeatCircuits5300, repeatBlock]
    rw [circuitWord_level0_append, ih]

private def circuits5300 : List (ℕ × ℕ) :=
  repeatCircuits5300 [(2, 1), (1, 1)] 400 ++
  repeatCircuits5300 [(3, 1), (1, 2)] 300 ++
  repeatCircuits5300 [(1, 1), (2, 2)] 200

private lemma w5300_eq_circuitWord : w5300 = circuitWord [false] [true] circuits5300 := by
  have hb1 : b1_5300 = circuitWord [false] [true] [(2, 1), (1, 1)] := by decide
  have hb2 : b2_5300 = circuitWord [false] [true] [(3, 1), (1, 2)] := by decide
  have hb3 : b3_5300 = circuitWord [false] [true] [(1, 1), (2, 2)] := by decide
  unfold w5300 circuits5300
  rw [circuitWord_level0_append, circuitWord_level0_append,
    circuitWord_level0_repeat, circuitWord_level0_repeat, circuitWord_level0_repeat,
    ← hb1, ← hb2, ← hb3]

private lemma w5300_specs :
    w5300.length = 5300 ∧ shortcutOnes w5300 = 3000 ∧ circuits5300.length = 1800 ∧
      3 ^ 3000 < 2 ^ 5300 := by
  have hlen : w5300.length = 5300 := by
    unfold w5300
    rw [List.length_append, List.length_append, repeatBlock_length', repeatBlock_length',
      repeatBlock_length']
    decide
  have hones : shortcutOnes w5300 = 3000 := by
    have hrep_ones : ∀ B n, shortcutOnes (repeatBlock B n) = n * shortcutOnes B := by
      intro B n
      induction n with
      | zero => simp [repeatBlock, shortcutOnes]
      | succ n ih => simp [repeatBlock, shortcutOnes_append, ih, Nat.succ_mul, Nat.add_comm]
    unfold w5300
    rw [shortcutOnes_append, shortcutOnes_append, hrep_ones, hrep_ones, hrep_ones]
    decide
  have hclen : circuits5300.length = 1800 := by
    unfold circuits5300
    rw [List.length_append, List.length_append, repeatCircuits5300_length,
      repeatCircuits5300_length, repeatCircuits5300_length]
    decide
  have hpow30 : 3 ^ 30 < 2 ^ 53 := by decide
  have hpow3000 : 3 ^ 3000 < 2 ^ 5300 := by
    have h := Nat.pow_lt_pow_left hpow30 (by decide : 100 ≠ 0)
    rw [← Nat.pow_mul, ← Nat.pow_mul] at h
    exact h
  exact ⟨hlen, hones, hclen, hpow3000⟩

private lemma repeatBlock_sub_strict_dec (B : List Bool) (hB_sub : 3 ^ shortcutOnes B < 2 ^ B.length)
    (n : ℕ) (hn : 1 ≤ n) (x : ℕ → ℕ)
    (hstep : ∀ k < (repeatBlock B n).length,
      IsCollatzStep (wordAt (repeatBlock B n) k) (x k) (x (k + 1)))
    (hpos_Δ : (shortcutWordDrift B : ℤ) <
      ((2 : ℤ) ^ B.length - (3 : ℤ) ^ shortcutOnes B) * (x 0 : ℤ)) :
    x (n * B.length) < x 0 := by
  have hshift := repeatBlock_lagarias_shift_eq B n x hstep
  set DB : ℤ := (2 : ℤ) ^ B.length - (3 : ℤ) ^ shortcutOnes B
  have hDB_pos : 0 < DB := by
    have h32 : (3 : ℤ) ^ shortcutOnes B < (2 : ℤ) ^ B.length := by exact_mod_cast hB_sub
    linarith
  have h3_lt_2 : (3 : ℤ) ^ (n * shortcutOnes B) < (2 : ℤ) ^ (n * B.length) := by
    rw [mul_comm n (shortcutOnes B), mul_comm n B.length, pow_mul, pow_mul]
    exact_mod_cast Nat.pow_lt_pow_left hB_sub (by omega : n ≠ 0)
  have hΔ_pos : 0 < DB * (x 0 : ℤ) - (shortcutWordDrift B : ℤ) := by linarith
  have hmul : (3 : ℤ) ^ (n * shortcutOnes B) * (DB * (x 0 : ℤ) - (shortcutWordDrift B : ℤ)) <
      (2 : ℤ) ^ (n * B.length) * (DB * (x 0 : ℤ) - (shortcutWordDrift B : ℤ)) :=
    mul_lt_mul_of_pos_right h3_lt_2 hΔ_pos
  have h2n_pos : (0 : ℤ) < (2 : ℤ) ^ (n * B.length) := by positivity
  have hΔn_lt : DB * (x (n * B.length) : ℤ) - (shortcutWordDrift B : ℤ) <
      DB * (x 0 : ℤ) - (shortcutWordDrift B : ℤ) := by
    nlinarith
  have hx_lt : (x (n * B.length) : ℤ) < (x 0 : ℤ) :=
    lt_of_mul_lt_mul_left (by linarith) hDB_pos.le
  exact_mod_cast hx_lt

private lemma nat_le_4_cases_local {n : ℕ} (h1 : 1 ≤ n) (h5 : n < 5) :
    n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by
  omega

private lemma w5300_no_cycle (x : ℕ → ℕ) (hx_pos : ∀ k, 1 ≤ x k)
    (hx_per : ∀ k, x (k + 5300) = x k)
    (hstep : ∀ k, IsCollatzStep (wordAt w5300 (k % 5300)) (x k) (x (k + 1))) : False := by
  have hlen1 : (repeatBlock b1_5300 400).length = 2000 := by
    rw [repeatBlock_length']; decide
  have hlen2 : (repeatBlock b2_5300 300).length = 2100 := by
    rw [repeatBlock_length']; decide
  have hlen3 : (repeatBlock b3_5300 200).length = 1200 := by
    rw [repeatBlock_length']; decide
  have hs1 : ∀ k < (repeatBlock b1_5300 400).length,
      IsCollatzStep (wordAt (repeatBlock b1_5300 400) k) (x k) (x (k + 1)) := by
    intro k hk
    have hk5300 : k < 5300 := by omega
    have hs := hstep k
    rw [Nat.mod_eq_of_lt hk5300] at hs
    have hwat : wordAt w5300 k = wordAt (repeatBlock b1_5300 400) k := by
      unfold w5300; rw [List.append_assoc, wordAt_append_lt hk]
    rwa [hwat] at hs
  have hs2 : ∀ k < (repeatBlock b2_5300 300).length,
      IsCollatzStep (wordAt (repeatBlock b2_5300 300) k) (x (2000 + k)) (x (2000 + k + 1)) := by
    intro k hk
    have hk5300 : 2000 + k < 5300 := by omega
    have hs := hstep (2000 + k)
    rw [Nat.mod_eq_of_lt hk5300] at hs
    have hwat : wordAt w5300 (2000 + k) = wordAt (repeatBlock b2_5300 300) k := by
      unfold w5300
      rw [wordAt_append_lt (by rw [List.length_append, hlen1, hlen2]; omega)]
      rw [wordAt_append_ge (by omega : (repeatBlock b1_5300 400).length ≤ 2000 + k),
        hlen1, Nat.add_sub_cancel_left]
    rwa [hwat] at hs
  have hs3 : ∀ k < (repeatBlock b3_5300 200).length,
      IsCollatzStep (wordAt (repeatBlock b3_5300 200) k) (x (4100 + k)) (x (4100 + k + 1)) := by
    intro k hk
    have hk5300 : 4100 + k < 5300 := by omega
    have hs := hstep (4100 + k)
    rw [Nat.mod_eq_of_lt hk5300] at hs
    have hwat : wordAt w5300 (4100 + k) = wordAt (repeatBlock b3_5300 200) k := by
      unfold w5300
      have hlen12 : (repeatBlock b1_5300 400 ++ repeatBlock b2_5300 300).length = 4100 := by
        rw [List.length_append, hlen1, hlen2]
      rw [wordAt_append_ge (by omega : (repeatBlock b1_5300 400 ++ repeatBlock b2_5300 300).length ≤ 4100 + k),
        hlen12, Nat.add_sub_cancel_left]
    rwa [hwat] at hs
  have hshift1 := repeatBlock_lagarias_shift_eq b1_5300 400 x hs1
  have hdiv1 : (2 : ℤ) ^ 2000 ∣ (5 * (x 0 : ℤ) - 23) := by
    have hspec1 : b1_5300.length = 5 ∧ shortcutOnes b1_5300 = 3 ∧ shortcutWordDrift b1_5300 = 23 := by
      decide
    have hmul : (2 : ℤ) ^ 2000 ∣ (3 : ℤ) ^ 1200 * (5 * (x 0 : ℤ) - 23) := by
      have h' : (2 : ℤ) ^ (400 * 5) * (5 * (x (400 * 5) : ℤ) - 23) =
          (3 : ℤ) ^ (400 * 3) * (5 * (x 0 : ℤ) - 23) := by
        simpa [hspec1.1, hspec1.2.1, hspec1.2.2] using hshift1
      rw [show (400 * 5 : ℕ) = 2000 by decide, show (400 * 3 : ℕ) = 1200 by decide] at h'
      rw [← h']
      exact dvd_mul_right _ _
    exact (isCoprime_two_pow_three_pow_local 2000 1200).dvd_of_dvd_mul_left hmul
  have hx0_ge5 : 5 ≤ x 0 := by
    by_contra hlt5
    have h32 : (2 : ℤ) ^ 5 ∣ (5 * (x 0 : ℤ) - 23) :=
      dvd_trans (pow_dvd_pow 2 (by decide : 5 ≤ 2000)) hdiv1
    have hx_pos0 : 1 ≤ x 0 := hx_pos 0
    rcases nat_le_4_cases_local hx_pos0 (Nat.lt_of_not_ge hlt5) with h | h | h | h <;>
      rw [h] at h32 <;> norm_num at h32
  have hx2000_lt : x 2000 < x 0 := by
    have hdec := repeatBlock_sub_strict_dec b1_5300 (by decide) 400 (by decide) x hs1 (by
      have hspec1 : b1_5300.length = 5 ∧ shortcutOnes b1_5300 = 3 ∧ shortcutWordDrift b1_5300 = 23 := by
        decide
      rw [hspec1.1, hspec1.2.1, hspec1.2.2]
      rw [show ((2 : ℤ) ^ 5 - (3 : ℤ) ^ 3) = 5 by decide]
      have hx0_z : (5 : ℤ) ≤ (x 0 : ℤ) := by exact_mod_cast hx0_ge5
      exact lt_of_lt_of_le (by decide : (23 : ℤ) < 5 * 5)
        (mul_le_mul_of_nonneg_left hx0_z (by decide)))
    simpa [show b1_5300.length = 5 by decide] using hdec
  have hshift2 := repeatBlock_lagarias_shift_eq b2_5300 300 (fun k => x (2000 + k)) (fun k hk => by
    rw [show 2000 + (k + 1) = 2000 + k + 1 by ring]; exact hs2 k hk)
  have hdiv2 : (2 : ℤ) ^ 2100 ∣ (47 * (x 2000 : ℤ) - 73) := by
    have hspec2 : b2_5300.length = 7 ∧ shortcutOnes b2_5300 = 4 ∧ shortcutWordDrift b2_5300 = 73 := by
      decide
    have hmul : (2 : ℤ) ^ 2100 ∣ (3 : ℤ) ^ 1200 * (47 * (x 2000 : ℤ) - 73) := by
      have h' : (2 : ℤ) ^ (300 * 7) * (47 * (x (2000 + 300 * 7) : ℤ) - 73) =
          (3 : ℤ) ^ (300 * 4) * (47 * (x 2000 : ℤ) - 73) := by
        simpa [hspec2.1, hspec2.2.1, hspec2.2.2] using hshift2
      rw [show (300 * 7 : ℕ) = 2100 by decide, show (300 * 4 : ℕ) = 1200 by decide] at h'
      rw [← h']
      exact dvd_mul_right _ _
    exact (isCoprime_two_pow_three_pow_local 2100 1200).dvd_of_dvd_mul_left hmul
  have hx2000_ge2 : 2 ≤ x 2000 := by
    by_contra hlt2
    have h2 : (2 : ℤ) ^ 7 ∣ (47 * (x 2000 : ℤ) - 73) :=
      dvd_trans (pow_dvd_pow 2 (by decide : 7 ≤ 2100)) hdiv2
    have hx_pos2 : 1 ≤ x 2000 := hx_pos 2000
    have heq1 : x 2000 = 1 :=
      Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt2)) hx_pos2
    rw [heq1] at h2
    norm_num at h2
  have hx4100_lt : x 4100 < x 2000 := by
    have hdec := repeatBlock_sub_strict_dec b2_5300 (by decide) 300 (by decide)
      (fun k => x (2000 + k))
      (fun k hk => by rw [show 2000 + (k + 1) = 2000 + k + 1 by ring]; exact hs2 k hk)
      (by
        have hspec2 : b2_5300.length = 7 ∧ shortcutOnes b2_5300 = 4 ∧ shortcutWordDrift b2_5300 = 73 := by
          decide
        rw [hspec2.1, hspec2.2.1, hspec2.2.2]
        rw [show ((2 : ℤ) ^ 7 - (3 : ℤ) ^ 4) = 47 by decide]
        have hx2_z : (2 : ℤ) ≤ (x 2000 : ℤ) := by exact_mod_cast hx2000_ge2
        exact lt_of_lt_of_le (by decide : (73 : ℤ) < 47 * 2)
          (mul_le_mul_of_nonneg_left hx2_z (by decide)))
    simpa [show b2_5300.length = 7 by decide] using hdec
  have hx5300_lt : x 5300 < x 4100 := by
    have hdec := repeatBlock_sub_strict_dec b3_5300 (by decide) 200 (by decide)
      (fun k => x (4100 + k))
      (fun k hk => by rw [show 4100 + (k + 1) = 4100 + k + 1 by ring]; exact hs3 k hk)
      (by
        have hspec3 : b3_5300.length = 6 ∧ shortcutOnes b3_5300 = 3 ∧ shortcutWordDrift b3_5300 = 29 := by
          decide
        rw [hspec3.1, hspec3.2.1, hspec3.2.2]
        rw [show ((2 : ℤ) ^ 6 - (3 : ℤ) ^ 3) = 37 by decide]
        have hx4_z : (1 : ℤ) ≤ (x 4100 : ℤ) := by exact_mod_cast hx_pos 4100
        exact lt_of_lt_of_le (by decide : (29 : ℤ) < 37 * 1)
          (mul_le_mul_of_nonneg_left hx4_z (by decide)))
    simpa [show b3_5300.length = 6 by decide] using hdec
  have hper0 : x 5300 = x 0 := by simpa using hx_per 0
  exact absurd hper0 (ne_of_lt (lt_trans hx5300_lt (lt_trans hx4100_lt hx2000_lt)))

/-- **Three-Block Non-Stern–Brocot Tandem Exclusion Witness (`S = 5300`, `1800` Circuits):**
Certifies on `w5300 = B_1^{400} ++ B_2^{300} ++ B_3^{200}` (`B_1 = [1,1,0,1,0]`,
`B_2 = [1,1,1,0,1,0,0]`, `B_3 = [1,0,1,1,0,0]`):
1. `w5300.length = 5300`, `shortcutOnes w5300 = 3000`, `3^3000 < 2^5300`, `1800` Level-0 circuits,
   and `3` distinct block slopes `(3 : ℚ) / 5`, `(4 : ℚ) / 7`, `(1 : ℚ) / 2`.
2. Three-block tandem-run upper bound from `u₀ = log₂(5 * 10^55 * 5300^15)` satisfies
   `bound < 2023 < 5300`, and no `5300`-periodic positive `IsCollatzStep` trajectory realises `w5300`.
3. Meanwhile the Level-0 `brox2000` RHS `2 * 1800 * (log 3 / log 2)^1799 * log(5 * 10^55 * 5300^15 + 1)`
   strictly exceeds `10^360`. -/
private lemma three_block_tandem_bound_lt_2023 :
    let γ : ℝ := Real.log 3 / Real.log 2
    let u₀ : ℝ := Real.log ((5 * 10 ^ 55 * 5300 ^ 15 : ℕ) : ℝ) / Real.log 2
    let u₁ : ℝ := γ * (u₀ + 2 * 5)
    let u₂ : ℝ := γ * (u₁ + 2 * 7)
    (u₀ + 2 * 5) + (u₁ + 2 * 7) + (u₂ + 2 * 6) < 2023 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h10_11 : 10 ^ 11 < 2 ^ 37 := by decide
  have h10_55 : 10 ^ 55 < 2 ^ 185 := by
    have h := Nat.pow_lt_pow_left h10_11 (by decide : 5 ≠ 0)
    rw [← Nat.pow_mul, ← Nat.pow_mul] at h
    exact h
  have h5300_5 : 5300 ^ 5 < 2 ^ 62 := by decide
  have h5300_15 : 5300 ^ 15 < 2 ^ 186 := by
    have h := Nat.pow_lt_pow_left h5300_5 (by decide : 3 ≠ 0)
    rw [← Nat.pow_mul, ← Nat.pow_mul] at h
    exact h
  have h5_10 : 5 * 10 ^ 55 < 2 ^ 188 := by
    calc 5 * 10 ^ 55 < 5 * 2 ^ 185 := Nat.mul_lt_mul_of_pos_left h10_55 (by decide)
      _ < 2 ^ 3 * 2 ^ 185 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ = 2 ^ 188 := by rw [← Nat.pow_add]
  have hcap_lt : 5 * 10 ^ 55 * 5300 ^ 15 < (2 ^ 34) ^ 11 := by
    have h1 : 5 * 10 ^ 55 * 5300 ^ 15 < 2 ^ 188 * 2 ^ 186 := Nat.mul_lt_mul'' h5_10 h5300_15
    have h2 : 2 ^ 188 * 2 ^ 186 = (2 ^ 34) ^ 11 := by
      rw [← Nat.pow_add, ← Nat.pow_mul]
    exact lt_of_lt_of_eq h1 h2
  have hu0_lt : Real.log ((5 * 10 ^ 55 * 5300 ^ 15 : ℕ) : ℝ) / Real.log 2 < 374 := by
    have hR : ((5 * 10 ^ 55 * 5300 ^ 15 : ℕ) : ℝ) < ((2 : ℝ) ^ 34) ^ 11 := by
      have h := (Nat.cast_lt (α := ℝ)).mpr hcap_lt
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
    have hl := Real.log_lt_log (Nat.cast_pos.mpr (by positivity)) hR
    rw [Real.log_pow, Real.log_pow] at hl
    rw [div_lt_iff₀ hlog2_pos]
    have h374 : ((11 : ℕ) : ℝ) * (((34 : ℕ) : ℝ) * Real.log 2) = 374 * Real.log 2 := by
      norm_num; ring
    exact lt_of_lt_of_eq hl h374
  have hγ_lt : Real.log 3 / Real.log 2 < (27 : ℝ) / 17 := by
    have hR : (3 : ℝ) ^ 17 < (2 : ℝ) ^ 27 := by norm_num
    have hl := Real.log_lt_log (by positivity) hR
    rw [Real.log_pow, Real.log_pow] at hl
    norm_num at hl
    rw [div_lt_iff₀ hlog2_pos]
    linarith only [hl]
  have hu0_nn : 0 ≤ Real.log ((5 * 10 ^ 55 * 5300 ^ 15 : ℕ) : ℝ) / Real.log 2 := by
    refine div_nonneg (Real.log_nonneg ?_) hlog2_pos.le
    exact Nat.one_le_cast.mpr (Nat.succ_le_of_lt (by positivity))
  set γ : ℝ := Real.log 3 / Real.log 2
  set u₀ : ℝ := Real.log ((5 * 10 ^ 55 * 5300 ^ 15 : ℕ) : ℝ) / Real.log 2
  have hγ_pos : 0 < γ := div_pos (Real.log_pos (by norm_num)) hlog2_pos
  have hu1_lt : γ * (u₀ + 2 * 5) < (27 / 17 : ℝ) * (374 + 10) :=
    mul_lt_mul hγ_lt (by linarith only [hu0_lt]) (by linarith only [hu0_nn]) (by norm_num)
  have hu2_lt : γ * (γ * (u₀ + 2 * 5) + 2 * 7) <
      (27 / 17 : ℝ) * ((27 / 17 : ℝ) * (374 + 10) + 14) :=
    mul_lt_mul hγ_lt (by linarith only [hu1_lt]) (by positivity) (by norm_num)
  have hterm1 : u₀ + 2 * 5 < 384 := by linarith only [hu0_lt]
  have hterm2 : γ * (u₀ + 2 * 5) + 2 * 7 < (27 / 17 : ℝ) * 384 + 14 := by linarith only [hu1_lt]
  have hterm3 : γ * (γ * (u₀ + 2 * 5) + 2 * 7) + 2 * 6 <
      (27 / 17 : ℝ) * ((27 / 17 : ℝ) * 384 + 14) + 12 := by linarith only [hu2_lt]
  have hnum : (384 : ℝ) + ((27 / 17 : ℝ) * 384 + 14) +
      ((27 / 17 : ℝ) * ((27 / 17 : ℝ) * 384 + 14) + 12) < 2023 := by norm_num
  calc (u₀ + 2 * 5) + (γ * (u₀ + 2 * 5) + 2 * 7) +
        (γ * (γ * (u₀ + 2 * 5) + 2 * 7) + 2 * 6)
      < 384 + ((27 / 17 : ℝ) * 384 + 14) +
          ((27 / 17 : ℝ) * ((27 / 17 : ℝ) * 384 + 14) + 12) :=
        add_lt_add (add_lt_add hterm1 hterm2) hterm3
    _ < 2023 := hnum

private lemma three_block_brox_rhs_gt_10_360 :
    let γ : ℝ := Real.log 3 / Real.log 2
    (((10 : ℝ) ^ 6) ^ 6) ^ 10 <
      2 * (1800 : ℝ) * ((((γ ^ 11) ^ 11) ^ 14) * ((γ ^ 10) ^ 10 * γ ^ 5)) *
        Real.log ((5 * 10 ^ 55 * 5300 ^ 15 + 1 : ℕ) : ℝ) := by
  intro γ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ_gt : (19 : ℝ) / 12 < γ := by
    have hR : (2 : ℝ) ^ 19 < (3 : ℝ) ^ 12 := by norm_num
    have hl := Real.log_lt_log (by positivity) hR
    rw [Real.log_pow, Real.log_pow] at hl
    norm_num at hl
    dsimp only [γ]
    rw [lt_div_iff₀ hlog2_pos]
    linarith only [hl]
  have hlog_cap : (240 : ℝ) < Real.log ((5 * 10 ^ 55 * 5300 ^ 15 + 1 : ℕ) : ℝ) := by
    have h16 : 2 ^ 16 < 10 ^ 5 := by decide
    have h176 : 2 ^ 176 < 10 ^ 55 := by
      have h := Nat.pow_lt_pow_left h16 (by decide : 11 ≠ 0)
      rw [← Nat.pow_mul, ← Nat.pow_mul] at h; exact h
    have h178 : 2 ^ 178 < 5 * 10 ^ 55 := by
      rw [show (178 : ℕ) = 2 + 176 by decide, pow_add]
      have h1 : 4 * 2 ^ 176 < 4 * 10 ^ 55 := Nat.mul_lt_mul_of_pos_left h176 (by decide)
      omega
    have h37 : 2 ^ 37 < 5300 ^ 3 := by decide
    have h185 : 2 ^ 185 < 5300 ^ 15 := by
      have h := Nat.pow_lt_pow_left h37 (by decide : 5 ≠ 0)
      rw [← Nat.pow_mul, ← Nat.pow_mul] at h; exact h
    have h2_360 : (2 ^ 36) ^ 10 < 5 * 10 ^ 55 * 5300 ^ 15 + 1 := by
      have h363 := Nat.mul_lt_mul'' h178 h185
      rw [← Nat.pow_add] at h363
      have h360 : (2 ^ 36) ^ 10 ≤ 2 ^ 363 := by
        rw [← Nat.pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by decide)
      omega
    have hR : ((2 : ℝ) ^ 36) ^ 10 < ((5 * 10 ^ 55 * 5300 ^ 15 + 1 : ℕ) : ℝ) := by
      have h := (Nat.cast_lt (α := ℝ)).mpr h2_360
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
    have hl := Real.log_lt_log (pow_pos (pow_pos (by norm_num) 36) 10) hR
    rw [Real.log_pow, Real.log_pow] at hl
    have hlog2_gt := Real.log_two_gt_d9
    have h240 : (240 : ℝ) < ((10 : ℕ) : ℝ) * (((36 : ℕ) : ℝ) * Real.log 2) := by
      have h1 : (240 : ℝ) < 360 * (0.6931471803 : ℝ) := by norm_num
      have h2 : 360 * (0.6931471803 : ℝ) < 360 * Real.log 2 :=
        mul_lt_mul_of_pos_left hlog2_gt (by norm_num)
      have h3 : 360 * Real.log 2 = ((10 : ℕ) : ℝ) * (((36 : ℕ) : ℝ) * Real.log 2) := by
        norm_num; ring
      exact lt_of_lt_of_eq (lt_trans h1 h2) h3
    exact lt_trans h240 hl
  have hγ_pos : 0 < γ := div_pos (Real.log_pos (by norm_num)) hlog2_pos
  have hcap_pos : 0 < Real.log ((5 * 10 ^ 55 * 5300 ^ 15 + 1 : ℕ) : ℝ) :=
    lt_trans (by norm_num) hlog_cap
  have h10_pos : (0 : ℝ) < (((10 : ℝ) ^ 6) ^ 6) ^ 10 := by positivity
  have hγ_split_pos : 0 < (((γ ^ 11) ^ 11) ^ 14) * ((γ ^ 10) ^ 10 * γ ^ 5) := by positivity
  have hRHS_pos : 0 < 2 * (1800 : ℝ) * ((((γ ^ 11) ^ 11) ^ 14) * ((γ ^ 10) ^ 10 * γ ^ 5)) *
      Real.log ((5 * 10 ^ 55 * 5300 ^ 15 + 1 : ℕ) : ℝ) := by positivity
  refine (Real.log_lt_log_iff h10_pos hRHS_pos).mp ?_
  have hlog_lhs : Real.log ((((10 : ℝ) ^ 6) ^ 6) ^ 10) = (360 : ℝ) * Real.log 10 := by
    rw [Real.log_pow, Real.log_pow, Real.log_pow]; norm_num; ring
  have hlog_rhs : Real.log (2 * (1800 : ℝ) * ((((γ ^ 11) ^ 11) ^ 14) * ((γ ^ 10) ^ 10 * γ ^ 5)) *
        Real.log ((5 * 10 ^ 55 * 5300 ^ 15 + 1 : ℕ) : ℝ)) =
      Real.log (3600 : ℝ) + (1799 : ℝ) * Real.log γ +
        Real.log (Real.log ((5 * 10 ^ 55 * 5300 ^ 15 + 1 : ℕ) : ℝ)) := by
    rw [Real.log_mul (by positivity) hcap_pos.ne',
      Real.log_mul (by norm_num) hγ_split_pos.ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow,
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num; ring
  rw [hlog_lhs, hlog_rhs]
  have hlog10_lt : (360 : ℝ) * Real.log 10 < 832 := by
    have h10_3 : (10 : ℝ) ^ 3 < (2 : ℝ) ^ 10 := by norm_num
    have hl := Real.log_lt_log (by positivity) h10_3
    rw [Real.log_pow, Real.log_pow] at hl
    have hlog2_lt := Real.log_two_lt_d9
    norm_num at hl
    have h1 : (360 : ℝ) * Real.log 10 < 1200 * Real.log 2 := by linarith only [hl]
    have h2 : (1200 : ℝ) * Real.log 2 < 1200 * (0.6931471808 : ℝ) :=
      mul_lt_mul_of_pos_left hlog2_lt (by norm_num)
    have h3 : (1200 : ℝ) * (0.6931471808 : ℝ) < 832 := by norm_num
    linarith only [h1, h2, h3]
  have hlog_γ_lb : (21 : ℝ) / 46 < Real.log γ := by
    have hexp : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have hpow : (2.7182818286 : ℝ) ^ 21 < ((19 : ℝ) / 12) ^ 46 := by norm_num
    have hexp21 : Real.exp 21 < ((19 : ℝ) / 12) ^ 46 := by
      have heq : Real.exp 21 = (Real.exp 1) ^ 21 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [heq]
      exact lt_trans (pow_lt_pow_left₀ hexp (Real.exp_pos 1).le (by decide : 21 ≠ 0)) hpow
    have hl := Real.log_lt_log (Real.exp_pos 21) hexp21
    rw [Real.log_exp, Real.log_pow] at hl
    have hlog_lt : (21 : ℝ) / 46 < Real.log ((19 : ℝ) / 12) := by
      norm_num at hl; linarith only [hl]
    exact lt_trans hlog_lt (Real.log_lt_log (by norm_num) hγ_gt)
  have hlog_3600_lb : (8 : ℝ) < Real.log (3600 : ℝ) := by
    have hexp : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have hpow : (2.7182818286 : ℝ) ^ 8 < (3600 : ℝ) := by norm_num
    have hexp8 : Real.exp 8 < (3600 : ℝ) := by
      have heq : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
      rw [heq]
      exact lt_trans (pow_lt_pow_left₀ hexp (Real.exp_pos 1).le (by decide : 8 ≠ 0)) hpow
    have hl := Real.log_lt_log (Real.exp_pos 8) hexp8
    rwa [Real.log_exp] at hl
  have hlog_240_lb : (5 : ℝ) < Real.log (Real.log ((5 * 10 ^ 55 * 5300 ^ 15 + 1 : ℕ) : ℝ)) := by
    have hexp : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have h5 : (2.7182818286 : ℝ) ^ 5 < (240 : ℝ) := by norm_num
    have hexp5 : Real.exp 5 < (240 : ℝ) := by
      have heq : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      rw [heq]
      exact lt_trans (pow_lt_pow_left₀ hexp (Real.exp_pos 1).le (by decide : 5 ≠ 0)) h5
    have hl := Real.log_lt_log (Real.exp_pos 5) hexp5
    rw [Real.log_exp] at hl
    exact lt_trans hl (Real.log_lt_log (by norm_num) hlog_cap)
  have hmul_γ : (1799 : ℝ) * ((21 : ℝ) / 46) < (1799 : ℝ) * Real.log γ :=
    mul_lt_mul_of_pos_left hlog_γ_lb (by norm_num)
  have hmul_num : (821 : ℝ) < (1799 : ℝ) * Real.log γ :=
    lt_trans (by norm_num) hmul_γ
  linarith only [hlog10_lt, hlog_3600_lb, hlog_240_lb, hmul_num]

private lemma three_block_witness_body (w : List Bool) (hw : w = w5300) :
    let γ : ℝ := Real.log 3 / Real.log 2
    let u₀ : ℝ := Real.log ((5 * 10 ^ 55 * 5300 ^ 15 : ℕ) : ℝ) / Real.log 2
    let u₁ : ℝ := γ * (u₀ + 2 * 5)
    let u₂ : ℝ := γ * (u₁ + 2 * 7)
    let tandemBound : ℝ := (u₀ + 2 * 5) + (u₁ + 2 * 7) + (u₂ + 2 * 6)
    w.length = 5300 ∧
    shortcutOnes w = 3000 ∧
    3 ^ 3000 < 2 ^ 5300 ∧
    (∃ circuits : List (ℕ × ℕ), circuits.length = 1800 ∧
      (∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2) ∧ w = circuitWord [false] [true] circuits) ∧
    ((3 : ℚ) / 5 ≠ 4 / 7 ∧ (4 : ℚ) / 7 ≠ 3 / 6 ∧ (3 : ℚ) / 5 ≠ 3 / 6) ∧
    tandemBound < 2023 ∧ (2023 : ℝ) < 5300 ∧
    (∀ x : ℕ → ℕ, (∀ k, 1 ≤ x k) → (∀ k, x (k + 5300) = x k) →
      (∀ k, IsCollatzStep (wordAt w (k % 5300)) (x k) (x (k + 1))) → False) ∧
    (10 : ℝ) ^ 360 <
      2 * (1800 : ℝ) * γ ^ 1799 * Real.log ((5 * 10 ^ 55 * 5300 ^ 15 + 1 : ℕ) : ℝ) := by
  subst hw
  have hsp := w5300_specs
  refine ⟨hsp.1, hsp.2.1, hsp.2.2.2, ?_, by norm_num, three_block_tandem_bound_lt_2023,
    by norm_num, w5300_no_cycle, ?_⟩
  · refine ⟨circuits5300, hsp.2.2.1, ?_, w5300_eq_circuitWord⟩
    intro c hc
    unfold circuits5300 at hc
    have hmem_rep : ∀ (l : List (ℕ × ℕ)) (n : ℕ), (∀ x ∈ l, 1 ≤ x.1 ∧ 1 ≤ x.2) →
        ∀ x ∈ repeatCircuits5300 l n, 1 ≤ x.1 ∧ 1 ≤ x.2 := by
      intro l n hl x hx
      induction n with
      | zero => simp [repeatCircuits5300] at hx
      | succ n ih =>
        simp only [repeatCircuits5300, List.mem_append] at hx
        rcases hx with hx1 | hx2
        · exact hl x hx1
        · exact ih hx2
    rcases List.mem_append.mp hc with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact hmem_rep _ 400 (by simp) c h1
      · exact hmem_rep _ 300 (by simp) c h2
    · exact hmem_rep _ 200 (by simp) c h3
  · have h10_split : (10 : ℝ) ^ 360 = (((10 : ℝ) ^ 6) ^ 6) ^ 10 := by
      calc (10 : ℝ) ^ 360 = (10 : ℝ) ^ (6 * 6 * 10) :=
            congrArg (fun n : ℕ => (10 : ℝ) ^ n) (by decide)
        _ = (((10 : ℝ) ^ 6) ^ 6) ^ 10 := by rw [pow_mul, pow_mul]
    have hγ_split : (Real.log 3 / Real.log 2) ^ 1799 =
        ((((Real.log 3 / Real.log 2) ^ 11) ^ 11) ^ 14) *
          (((Real.log 3 / Real.log 2) ^ 10) ^ 10 * (Real.log 3 / Real.log 2) ^ 5) := by
      calc (Real.log 3 / Real.log 2) ^ 1799 =
            (Real.log 3 / Real.log 2) ^ (11 * 11 * 14 + (10 * 10 + 5)) :=
            congrArg (fun n : ℕ => (Real.log 3 / Real.log 2) ^ n) (by decide)
        _ = ((((Real.log 3 / Real.log 2) ^ 11) ^ 11) ^ 14) *
              (((Real.log 3 / Real.log 2) ^ 10) ^ 10 * (Real.log 3 / Real.log 2) ^ 5) := by
            rw [pow_add, pow_add, pow_mul, pow_mul, pow_mul]
    rw [h10_split, hγ_split]
    exact three_block_brox_rhs_gt_10_360

theorem three_block_non_stern_brocot_tandem_exclusion_witness :
    let w := repeatBlock [true, true, false, true, false] 400 ++
      repeatBlock [true, true, true, false, true, false, false] 300 ++
      repeatBlock [true, false, true, true, false, false] 200
    let γ : ℝ := Real.log 3 / Real.log 2
    let u₀ : ℝ := Real.log ((5 * 10 ^ 55 * 5300 ^ 15 : ℕ) : ℝ) / Real.log 2
    let u₁ : ℝ := γ * (u₀ + 2 * 5)
    let u₂ : ℝ := γ * (u₁ + 2 * 7)
    let tandemBound : ℝ := (u₀ + 2 * 5) + (u₁ + 2 * 7) + (u₂ + 2 * 6)
    w.length = 5300 ∧
    shortcutOnes w = 3000 ∧
    3 ^ 3000 < 2 ^ 5300 ∧
    (∃ circuits : List (ℕ × ℕ), circuits.length = 1800 ∧
      (∀ c ∈ circuits, 1 ≤ c.1 ∧ 1 ≤ c.2) ∧ w = circuitWord [false] [true] circuits) ∧
    ((3 : ℚ) / 5 ≠ 4 / 7 ∧ (4 : ℚ) / 7 ≠ 3 / 6 ∧ (3 : ℚ) / 5 ≠ 3 / 6) ∧
    tandemBound < 2023 ∧ (2023 : ℝ) < 5300 ∧
    (∀ x : ℕ → ℕ, (∀ k, 1 ≤ x k) → (∀ k, x (k + 5300) = x k) →
      (∀ k, IsCollatzStep (wordAt w (k % 5300)) (x k) (x (k + 1))) → False) ∧
    (10 : ℝ) ^ 360 <
      2 * (1800 : ℝ) * γ ^ 1799 * Real.log ((5 * 10 ^ 55 * 5300 ^ 15 + 1 : ℕ) : ℝ) := by
  refine three_block_witness_body _ ?_
  have hb1 : [true, true, false, true, false] = b1_5300 := rfl
  have hb2 : [true, true, true, false, true, false, false] = b2_5300 := rfl
  have hb3 : [true, false, true, true, false, false] = b3_5300 := rfl
  rw [hb1, hb2, hb3]
  rfl

/-! ## 4. Route-3 Solenoidal `ℤ₂ × ℤ₃` Weak-* Horseshoe Barrier & Four-Term Synthesis -/

private lemma two_pow_sub_three_pow_int_coprime_two {S m : ℕ} (hS : 1 ≤ S) :
    IsCoprime ((2 : ℤ) ^ S - (3 : ℤ) ^ m) 2 := by
  obtain ⟨S', rfl⟩ := Nat.exists_eq_add_of_le' hS
  have h2 : ((2 : ℤ) ^ (S' + 1)) % 2 = 0 := by rw [pow_succ']; omega
  have h3 : ((3 : ℤ) ^ m) % 2 = 1 := by
    induction m with
    | zero => norm_num
    | succ a ih => rw [pow_succ']; omega
  set D : ℤ := (2 : ℤ) ^ (S' + 1) - (3 : ℤ) ^ m
  have hmod : D % 2 ≠ 0 := by omega
  exact ⟨1, -(D / 2), by omega⟩

private lemma two_pow_sub_three_pow_int_coprime_three {S m : ℕ} (hm : 1 ≤ m) :
    IsCoprime ((2 : ℤ) ^ S - (3 : ℤ) ^ m) 3 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h3 : ((3 : ℤ) ^ (m' + 1)) % 3 = 0 := by rw [pow_succ']; omega
  have h2 : ((2 : ℤ) ^ S) % 3 = 1 ∨ ((2 : ℤ) ^ S) % 3 = 2 := by
    induction S with
    | zero => norm_num
    | succ s ih => rw [pow_succ']; rcases ih with h | h <;> omega
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ (m' + 1)
  have hmod : D % 3 ≠ 0 := by omega
  rcases show D % 3 = 1 ∨ D % 3 = 2 by omega with h1 | h2
  · exact ⟨1, -(D / 3), by omega⟩
  · exact ⟨2, -(2 * (D / 3) + 1), by omega⟩

private lemma isUnit_int_zmod_of_coprime {D : ℤ} {M : ℕ} (hcop : Nat.Coprime D.natAbs M) :
    IsUnit (D : ZMod M) := by
  have hu : IsUnit ((D.natAbs : ℕ) : ZMod M) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
  rcases Int.natAbs_eq D with hpos | hneg
  · have hc : (D : ZMod M) = ((D.natAbs : ℕ) : ZMod M) := by
      conv_lhs => rw [hpos]
      simp
    rwa [hc]
  · have hc : (D : ZMod M) = -((D.natAbs : ℕ) : ZMod M) := by
      conv_lhs => rw [hneg]
      simp
    rw [hc]
    exact hu.neg

private lemma rational_point_zmod_two_pow_inj (S : ℕ) :
    ∀ u v : List Bool, u.length = S → v.length = S →
      (shortcutWordDrift u : ZMod (2 ^ S)) *
          (((2 : ℤ) ^ S - (3 : ℤ) ^ shortcutOnes u : ℤ) : ZMod (2 ^ S))⁻¹ =
        (shortcutWordDrift v : ZMod (2 ^ S)) *
          (((2 : ℤ) ^ S - (3 : ℤ) ^ shortcutOnes v : ℤ) : ZMod (2 ^ S))⁻¹ →
      u = v := by
  induction S with
  | zero =>
    intro u v hu hv _
    rw [List.length_eq_zero_iff] at hu hv
    rw [hu, hv]
  | succ S ih =>
    intro u v hu hv heq
    cases u with
    | nil => simp at hu
    | cons bu us =>
      cases v with
      | nil => simp at hv
      | cons bv vs =>
        have hus : us.length = S := by simpa using hu
        have hvs : vs.length = S := by simpa using hv
        have hunit : ∀ w : List Bool,
            IsUnit ((((2 : ℤ) ^ (S + 1) - (3 : ℤ) ^ shortcutOnes w : ℤ) : ZMod (2 ^ (S + 1)))) := by
          intro w
          have hcop2 : Nat.Coprime (((2 : ℤ) ^ (S + 1) - (3 : ℤ) ^ shortcutOnes w).natAbs) 2 := by
            have hc := Int.isCoprime_iff_nat_coprime.mp
              (two_pow_sub_three_pow_int_coprime_two (S := S + 1) (m := shortcutOnes w) (Nat.succ_pos S))
            simpa using hc
          exact isUnit_int_zmod_of_coprime (hcop2.pow_right (S + 1))
        set z : ZMod (2 ^ (S + 1)) :=
          (shortcutWordDrift (bu :: us) : ZMod (2 ^ (S + 1))) *
            (((2 : ℤ) ^ (S + 1) - (3 : ℤ) ^ shortcutOnes (bu :: us) : ℤ) : ZMod (2 ^ (S + 1)))⁻¹
        have hzu : (((2 : ℤ) ^ (S + 1) - (3 : ℤ) ^ shortcutOnes (bu :: us) : ℤ) : ZMod (2 ^ (S + 1))) * z =
            (shortcutWordDrift (bu :: us) : ZMod (2 ^ (S + 1))) := by
          dsimp only [z]
          rw [mul_left_comm, ZMod.mul_inv_of_unit _ (hunit _), mul_one]
        have hzv : (((2 : ℤ) ^ (S + 1) - (3 : ℤ) ^ shortcutOnes (bv :: vs) : ℤ) : ZMod (2 ^ (S + 1))) * z =
            (shortcutWordDrift (bv :: vs) : ZMod (2 ^ (S + 1))) := by
          rw [heq]
          rw [mul_left_comm, ZMod.mul_inv_of_unit _ (hunit _), mul_one]
        have h2pow_zero : ((2 : ZMod (2 ^ (S + 1))) ^ (S + 1)) = 0 := by
          norm_cast
          exact ZMod.natCast_self _
        have heq_u : ((3 : ℤ) ^ shortcutOnes (bu :: us) : ZMod (2 ^ (S + 1))) * z +
            (shortcutWordDrift (bu :: us) : ZMod (2 ^ (S + 1))) = 0 := by
          have hsub : (((2 : ℤ) ^ (S + 1) - (3 : ℤ) ^ shortcutOnes (bu :: us) : ℤ) : ZMod (2 ^ (S + 1))) =
              -((3 : ℤ) ^ shortcutOnes (bu :: us) : ZMod (2 ^ (S + 1))) := by
            push_cast; rw [h2pow_zero, zero_sub]
          rw [hsub, neg_mul] at hzu
          linear_combination -hzu
        have heq_v : ((3 : ℤ) ^ shortcutOnes (bv :: vs) : ZMod (2 ^ (S + 1))) * z +
            (shortcutWordDrift (bv :: vs) : ZMod (2 ^ (S + 1))) = 0 := by
          have hsub : (((2 : ℤ) ^ (S + 1) - (3 : ℤ) ^ shortcutOnes (bv :: vs) : ℤ) : ZMod (2 ^ (S + 1))) =
              -((3 : ℤ) ^ shortcutOnes (bv :: vs) : ZMod (2 ^ (S + 1))) := by
            push_cast; rw [h2pow_zero, zero_sub]
          rw [hsub, neg_mul] at hzv
          linear_combination -hzv
        set n := z.val
        have hn_cast : (n : ZMod (2 ^ (S + 1))) = z := ZMod.natCast_zmod_val z
        have hdvd_u : (2 : ℕ) ^ (S + 1) ∣ (3 ^ shortcutOnes (bu :: us) * n + shortcutWordDrift (bu :: us)) := by
          rw [← ZMod.natCast_eq_zero_iff]
          have hc : ((3 ^ shortcutOnes (bu :: us) * n + shortcutWordDrift (bu :: us) : ℕ) : ZMod (2 ^ (S + 1))) =
              ((3 : ℤ) ^ shortcutOnes (bu :: us) : ZMod (2 ^ (S + 1))) * z +
                (shortcutWordDrift (bu :: us) : ZMod (2 ^ (S + 1))) := by
            push_cast; rw [hn_cast]
          rw [hc, heq_u]
        have hdvd_v : (2 : ℕ) ^ (S + 1) ∣ (3 ^ shortcutOnes (bv :: vs) * n + shortcutWordDrift (bv :: vs)) := by
          rw [← ZMod.natCast_eq_zero_iff]
          have hc : ((3 ^ shortcutOnes (bv :: vs) * n + shortcutWordDrift (bv :: vs) : ℕ) : ZMod (2 ^ (S + 1))) =
              ((3 : ℤ) ^ shortcutOnes (bv :: vs) : ZMod (2 ^ (S + 1))) * z +
                (shortcutWordDrift (bv :: vs) : ZMod (2 ^ (S + 1))) := by
            push_cast; rw [hn_cast]
          rw [hc, heq_v]
        have h2_dvd_u : 2 ∣ (3 ^ shortcutOnes (bu :: us) * n + shortcutWordDrift (bu :: us)) :=
          dvd_trans (pow_dvd_pow 2 (Nat.le_add_left 1 S)) hdvd_u
        have h2_dvd_v : 2 ∣ (3 ^ shortcutOnes (bv :: vs) * n + shortcutWordDrift (bv :: vs)) :=
          dvd_trans (pow_dvd_pow 2 (Nat.le_add_left 1 S)) hdvd_v
        have h3_odd : ∀ m, 3 ^ m % 2 = 1 := fun m => by
          induction m with
          | zero => decide
          | succ m ih => rw [pow_succ, Nat.mul_mod, ih]
        have hb_eq : bu = bv := by
          cases bu <;> cases bv <;>
            simp only [shortcutOnes, shortcutWordDrift, Bool.false_eq_true, ↓reduceIte, zero_add] at h2_dvd_u h2_dvd_v
          · rfl
          · exfalso
            have hu_m := Nat.dvd_iff_mod_eq_zero.mp h2_dvd_u
            have hv_m := Nat.dvd_iff_mod_eq_zero.mp h2_dvd_v
            rw [Nat.add_mod, Nat.mul_mod, h3_odd (shortcutOnes us), Nat.mul_mod] at hu_m
            rw [Nat.add_mod, Nat.mul_mod, h3_odd (1 + shortcutOnes vs),
              Nat.add_mod (3 ^ shortcutOnes vs), h3_odd (shortcutOnes vs), Nat.mul_mod] at hv_m
            omega
          · exfalso
            have hu_m := Nat.dvd_iff_mod_eq_zero.mp h2_dvd_u
            have hv_m := Nat.dvd_iff_mod_eq_zero.mp h2_dvd_v
            rw [Nat.add_mod, Nat.mul_mod, h3_odd (1 + shortcutOnes us),
              Nat.add_mod (3 ^ shortcutOnes us), h3_odd (shortcutOnes us), Nat.mul_mod] at hu_m
            rw [Nat.add_mod, Nat.mul_mod, h3_odd (shortcutOnes vs), Nat.mul_mod] at hv_m
            omega
          · rfl
        subst hb_eq
        congr 1
        have hstep_z : ∀ (w : List Bool),
            (2 : ℕ) ^ (S + 1) ∣ (3 ^ shortcutOnes (bu :: w) * n + shortcutWordDrift (bu :: w)) →
            (2 : ℕ) ^ S ∣ (3 ^ shortcutOnes w * shortcutStep n + shortcutWordDrift w) := by
          intro w hd
          have h2_dvd : 2 ∣ (3 ^ shortcutOnes (bu :: w) * n + shortcutWordDrift (bu :: w)) :=
            dvd_trans (pow_dvd_pow 2 (Nat.le_add_left 1 S)) hd
          have hmul2 : 2 * (3 ^ shortcutOnes w * shortcutStep n + shortcutWordDrift w) =
              3 ^ shortcutOnes (bu :: w) * n + shortcutWordDrift (bu :: w) := by
            cases bu
            · simp only [shortcutOnes, Bool.false_eq_true, ↓reduceIte, zero_add, shortcutWordDrift]
              have hn_even : n % 2 = 0 := by
                have hm := Nat.dvd_iff_mod_eq_zero.mp h2_dvd
                simp only [shortcutOnes, Bool.false_eq_true, ↓reduceIte, zero_add, shortcutWordDrift] at hm
                rw [Nat.add_mod, Nat.mul_mod, h3_odd (shortcutOnes w), Nat.mul_mod] at hm
                omega
              have hs_eq : 2 * shortcutStep n = n := by unfold shortcutStep; simp [hn_even]; omega
              calc 2 * (3 ^ shortcutOnes w * shortcutStep n + shortcutWordDrift w)
                  = 3 ^ shortcutOnes w * (2 * shortcutStep n) + 2 * shortcutWordDrift w := by ring
                _ = 3 ^ shortcutOnes w * n + 2 * shortcutWordDrift w := by rw [hs_eq]
            · simp only [shortcutOnes, ↓reduceIte, shortcutWordDrift]
              have hn_odd : n % 2 = 1 := by
                have hm := Nat.dvd_iff_mod_eq_zero.mp h2_dvd
                simp only [shortcutOnes, ↓reduceIte, shortcutWordDrift] at hm
                rw [Nat.add_mod, Nat.mul_mod, h3_odd (1 + shortcutOnes w),
                  Nat.add_mod (3 ^ shortcutOnes w), h3_odd (shortcutOnes w), Nat.mul_mod] at hm
                omega
              have hs_eq : 2 * shortcutStep n = 3 * n + 1 := by
                unfold shortcutStep; simp [hn_odd]; omega
              calc 2 * (3 ^ shortcutOnes w * shortcutStep n + shortcutWordDrift w)
                  = 3 ^ shortcutOnes w * (2 * shortcutStep n) + 2 * shortcutWordDrift w := by ring
                _ = 3 ^ shortcutOnes w * (3 * n + 1) + 2 * shortcutWordDrift w := by rw [hs_eq]
                _ = 3 ^ (1 + shortcutOnes w) * n + (3 ^ shortcutOnes w + 2 * shortcutWordDrift w) := by
                    rw [Nat.add_comm 1 (shortcutOnes w), pow_succ]; ring
          rw [← hmul2, pow_succ'] at hd
          exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd
        have hdu_S := hstep_z us hdvd_u
        have hdv_S := hstep_z vs hdvd_v
        set n' := shortcutStep n
        have hz_eq_inv : ∀ w : List Bool, w.length = S →
            (2 : ℕ) ^ S ∣ (3 ^ shortcutOnes w * n' + shortcutWordDrift w) →
            (shortcutWordDrift w : ZMod (2 ^ S)) *
                (((2 : ℤ) ^ S - (3 : ℤ) ^ shortcutOnes w : ℤ) : ZMod (2 ^ S))⁻¹ =
              (n' : ZMod (2 ^ S)) := by
          intro w hw hdw
          have hunit_S : IsUnit ((((2 : ℤ) ^ S - (3 : ℤ) ^ shortcutOnes w : ℤ) : ZMod (2 ^ S))) := by
            rcases Nat.eq_zero_or_pos S with rfl | hS_pos
            · exact isUnit_int_zmod_of_coprime (by simp)
            · have hcop2 : Nat.Coprime (((2 : ℤ) ^ S - (3 : ℤ) ^ shortcutOnes w).natAbs) 2 := by
                have hc := Int.isCoprime_iff_nat_coprime.mp
                  (two_pow_sub_three_pow_int_coprime_two (S := S) (m := shortcutOnes w) hS_pos)
                simpa using hc
              exact isUnit_int_zmod_of_coprime (hcop2.pow_right S)
          have hmod0 : ((3 ^ shortcutOnes w * n' + shortcutWordDrift w : ℕ) : ZMod (2 ^ S)) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).mpr hdw
          have h2S_0 : (2 : ZMod (2 ^ S)) ^ S = 0 := by
            norm_cast
            exact ZMod.natCast_self _
          have hdw_eq : (shortcutWordDrift w : ZMod (2 ^ S)) =
              (((2 : ℤ) ^ S - (3 : ℤ) ^ shortcutOnes w : ℤ) : ZMod (2 ^ S)) * (n' : ZMod (2 ^ S)) := by
            push_cast at hmod0 ⊢
            rw [h2S_0, zero_sub, neg_mul]
            linear_combination hmod0
          rw [hdw_eq, mul_comm ((((2 : ℤ) ^ S - (3 : ℤ) ^ shortcutOnes w : ℤ) : ZMod (2 ^ S))),
            mul_assoc, ZMod.mul_inv_of_unit _ hunit_S, mul_one]
        apply ih us vs hus hvs
        rw [hz_eq_inv us hus hdu_S, hz_eq_inv vs hvs hdv_S]

private lemma primitive_cycle_orbit_injOn {S x₀ : ℕ} (_hS : 1 ≤ S)
    (hcyc : iterShortcut S x₀ = x₀)
    (hprim : ∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) :
    Set.InjOn (fun t => iterShortcut t x₀) (Finset.range S : Set ℕ) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have ht1 : t₁ < S := Finset.mem_range.mp ht₁
  have ht2 : t₂ < S := Finset.mem_range.mp ht₂
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exfalso
    have hpush := congrArg (iterShortcut (S - t₁)) heq
    have hl : iterShortcut (S - t₁) (iterShortcut t₁ x₀) = x₀ := by
      rw [← iterShortcut_add, show t₁ + (S - t₁) = S by omega, hcyc]
    have hr : iterShortcut (S - t₁) (iterShortcut t₂ x₀) = iterShortcut (t₂ - t₁) x₀ := by
      rw [← iterShortcut_add, show t₂ + (S - t₁) = (t₂ - t₁) + S by omega,
        iterShortcut_periodic_add_local hcyc]
    rw [hl, hr] at hpush
    exact hprim (t₂ - t₁) (by omega) (by omega) hpush.symm
  · rfl
  · exfalso
    have hpush := congrArg (iterShortcut (S - t₂)) heq
    have hl : iterShortcut (S - t₂) (iterShortcut t₁ x₀) = iterShortcut (t₁ - t₂) x₀ := by
      rw [← iterShortcut_add, show t₁ + (S - t₂) = (t₁ - t₂) + S by omega,
        iterShortcut_periodic_add_local hcyc]
    have hr : iterShortcut (S - t₂) (iterShortcut t₂ x₀) = x₀ := by
      rw [← iterShortcut_add, show t₂ + (S - t₂) = S by omega, hcyc]
    rw [hl, hr] at hpush
    exact hprim (t₁ - t₂) (by omega) (by omega) hpush

/-- **Route-3 Solenoidal `ℤ₂ × ℤ₃` Weak-* Horseshoe Barrier:**
1. **(a) Solenoidal Dense Periodic Embedding:** For every word `w` (`1 ≤ w.length`, `1 ≤ shortcutOnes w`),
   `Nat.Coprime ((2 : ℤ) ^ w.length - (3 : ℤ) ^ shortcutOnes w).natAbs 6`, so the rational
   periodic point `x* = d_w / (2^S - 3^m)` embeds into `ZMod (2^K) × ZMod (3^K)` for every
   `K ≥ 1`, and for every `S : ℕ` the map `w ↦ x*(w) mod 2^S` is injective on all `2^S` words of
   length `S`.
2. **(b) Occupation Density Decay:** On any primitive `S`-cycle with `x₀ ≥ 1`, every height cut
   `H : ℕ` satisfies `((Finset.range S).filter (fun t => iterShortcut t x₀ ≤ H)).card ≤ H`,
   forcing occupation density `≤ H / S → 0` as `S → ∞`. -/
theorem solenoidal_z2_z3_weak_star_horseshoe_barrier :
    (∀ (w : List Bool), 1 ≤ w.length → 1 ≤ shortcutOnes w →
      Nat.Coprime ((2 : ℤ) ^ w.length - (3 : ℤ) ^ shortcutOnes w).natAbs 6 ∧
      ∀ K : ℕ, 1 ≤ K →
        ∃ (z₂ : ZMod (2 ^ K)) (z₃ : ZMod (3 ^ K)),
          (((2 : ℤ) ^ w.length - (3 : ℤ) ^ shortcutOnes w : ℤ) : ZMod (2 ^ K)) * z₂ =
            (shortcutWordDrift w : ZMod (2 ^ K)) ∧
          (((2 : ℤ) ^ w.length - (3 : ℤ) ^ shortcutOnes w : ℤ) : ZMod (3 ^ K)) * z₃ =
            (shortcutWordDrift w : ZMod (3 ^ K))) ∧
    (∀ (S : ℕ) (u v : List Bool), u.length = S → v.length = S →
      (shortcutWordDrift u : ZMod (2 ^ S)) *
          (((2 : ℤ) ^ S - (3 : ℤ) ^ shortcutOnes u : ℤ) : ZMod (2 ^ S))⁻¹ =
        (shortcutWordDrift v : ZMod (2 ^ S)) *
          (((2 : ℤ) ^ S - (3 : ℤ) ^ shortcutOnes v : ℤ) : ZMod (2 ^ S))⁻¹ →
      u = v) ∧
    (∀ (S x₀ H : ℕ), 1 ≤ S → 1 ≤ x₀ →
      iterShortcut S x₀ = x₀ →
      (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
      ((Finset.range S).filter (fun t => iterShortcut t x₀ ≤ H)).card ≤ H ∧
      (((Finset.range S).filter (fun t => iterShortcut t x₀ ≤ H)).card : ℝ) / (S : ℝ) ≤
        (H : ℝ) / (S : ℝ)) ∧
    (∀ H : ℕ, Filter.Tendsto (fun S : ℕ => (H : ℝ) / (S : ℝ)) Filter.atTop (nhds 0)) := by
  refine ⟨?_, rational_point_zmod_two_pow_inj, ?_, ?_⟩
  · intro w hw hones
    set D : ℤ := (2 : ℤ) ^ w.length - (3 : ℤ) ^ shortcutOnes w
    have hcop2 : Nat.Coprime D.natAbs 2 := by
      have hc := Int.isCoprime_iff_nat_coprime.mp
        (two_pow_sub_three_pow_int_coprime_two (S := w.length) (m := shortcutOnes w) hw)
      simpa using hc
    have hcop3 : Nat.Coprime D.natAbs 3 := by
      have hc := Int.isCoprime_iff_nat_coprime.mp
        (two_pow_sub_three_pow_int_coprime_three (S := w.length) (m := shortcutOnes w) hones)
      simpa using hc
    have hcop6 : Nat.Coprime D.natAbs 6 := by
      rw [show (6 : ℕ) = 2 * 3 by decide]
      exact hcop2.mul_right hcop3
    refine ⟨hcop6, fun K _ => ?_⟩
    have hunit2 : IsUnit (D : ZMod (2 ^ K)) := isUnit_int_zmod_of_coprime (hcop2.pow_right K)
    have hunit3 : IsUnit (D : ZMod (3 ^ K)) := isUnit_int_zmod_of_coprime (hcop3.pow_right K)
    refine ⟨(shortcutWordDrift w : ZMod (2 ^ K)) * (D : ZMod (2 ^ K))⁻¹,
      (shortcutWordDrift w : ZMod (3 ^ K)) * (D : ZMod (3 ^ K))⁻¹, ?_, ?_⟩
    · rw [mul_left_comm, ZMod.mul_inv_of_unit _ hunit2, mul_one]
    · rw [mul_left_comm, ZMod.mul_inv_of_unit _ hunit3, mul_one]
  · intro S x₀ H hS hx hcyc hprim
    set F := (Finset.range S).filter (fun t => iterShortcut t x₀ ≤ H)
    have hinj : Set.InjOn (fun t => iterShortcut t x₀) (F : Set ℕ) := by
      intro a ha b hb hab
      exact primitive_cycle_orbit_injOn hS hcyc hprim
        (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
    have himg_sub : F.image (fun t => iterShortcut t x₀) ⊆ Finset.Icc 1 H := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
      have htf := Finset.mem_filter.mp ht
      exact Finset.mem_Icc.mpr ⟨iterShortcut_pos_local hx t, htf.2⟩
    have hcard_le : F.card ≤ H := by
      calc F.card = (F.image (fun t => iterShortcut t x₀)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 H).card := Finset.card_le_card himg_sub
        _ = H := by simp
    refine ⟨hcard_le, ?_⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
  · intro H
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- **Four-Term `{2, 3}`-Unit Subsum Degeneracy & Route-2 vs Route-3 / LZ Frontier Synthesis:**
1. Exact degenerate four-term `{2, 3}`-unit identity `(3 : ℤ)^2 - 2^3 - 3^1 + 2^1 = 0` and its
   infinite `(2^a * 3^b)`-scaled family.
2. Unconditional Route-2 `r ≤ (1046 / 1000) * log₂(S / L)` multi-block tandem-run cycle exclusion
   via `TwoLogMeasureSharp` (`κ = 14`, `K = 15 * 10^55`).
3. Route-3 solenoidal weak-* horseshoe barrier (`2^S` `ZMod (2^S)` periodic points vs occupation
   density `≤ H / S → 0`).
4. Super-logarithmic Lempel–Ziv / block-run frontier witness (`w5300` at `S = 5300`, `1800`
   circuits, `3` slopes). -/
theorem four_term_two_three_unit_subsum_and_lz_frontier_synthesis :
    ((3 : ℤ) ^ 2 - (2 : ℤ) ^ 3 - (3 : ℤ) ^ 1 + (2 : ℤ) ^ 1 = 0) ∧
    (∀ a b : ℕ,
      (2 : ℤ) ^ a * (3 : ℤ) ^ (b + 2) - (2 : ℤ) ^ (a + 3) * (3 : ℤ) ^ b -
        (2 : ℤ) ^ a * (3 : ℤ) ^ (b + 1) + (2 : ℤ) ^ (a + 1) * (3 : ℤ) ^ b = 0) ∧
    (∃ M₀ : ℝ, 1 ≤ M₀ ∧
      ∀ (S x₀ : ℕ) (runs : List (List Bool × ℕ)),
        2 < S → 1 ≤ x₀ → iterShortcut S x₀ = x₀ →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
        1 ≤ runs.length →
        (∀ p ∈ runs, 1 ≤ p.1.length ∧ p.1.length < S ∧ 1 ≤ p.2) →
        (runsWord runs).length = S →
        (∀ k < S, IsCollatzStep (wordAt (runsWord runs) k) (iterShortcut k x₀) (iterShortcut (k + 1) x₀)) →
        (runs.length : ℝ) ≤ (1046 / 1000 : ℝ) * (Real.log ((S : ℝ) / (maxBlockLen runs : ℝ)) / Real.log 2) →
        M₀ ≤ (S : ℝ) / (maxBlockLen runs : ℝ) → False) ∧
    (∀ (S x₀ H : ℕ), 1 ≤ S → 1 ≤ x₀ → iterShortcut S x₀ = x₀ →
      (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
      ((Finset.range S).filter (fun t => iterShortcut t x₀ ≤ H)).card ≤ H) ∧
    (w5300.length = 5300 ∧ shortcutOnes w5300 = 3000 ∧ 3 ^ 3000 < 2 ^ 5300 ∧
      (∀ x : ℕ → ℕ, (∀ k, 1 ≤ x k) → (∀ k, x (k + 5300) = x k) →
        (∀ k, IsCollatzStep (wordAt w5300 (k % 5300)) (x k) (x (k + 1))) → False)) := by
  have hroute2 := (universal_multiblock_tandem_run_cycle_bound
    (15 * 10 ^ 55) 14 (15 * (10 : ℝ) ^ 55) (by positivity) (by norm_num)
    pade_kappa14_hasLogMeasure).2
  have hbar := solenoidal_z2_z3_weak_star_horseshoe_barrier
  have hwit := three_block_non_stern_brocot_tandem_exclusion_witness
  refine ⟨by norm_num, ?_, hroute2, fun S x₀ H hS hx hcyc hprim => (hbar.2.2.1 S x₀ H hS hx hcyc hprim).1,
    hwit.1, hwit.2.1, hwit.2.2.1, hwit.2.2.2.2.2.2.2.1⟩
  intro a b
  have heq : (2 : ℤ) ^ a * (3 : ℤ) ^ (b + 2) - (2 : ℤ) ^ (a + 3) * (3 : ℤ) ^ b -
      (2 : ℤ) ^ a * (3 : ℤ) ^ (b + 1) + (2 : ℤ) ^ (a + 1) * (3 : ℤ) ^ b =
      (2 : ℤ) ^ a * (3 : ℤ) ^ b * ((3 : ℤ) ^ 2 - (2 : ℤ) ^ 3 - (3 : ℤ) ^ 1 + (2 : ℤ) ^ 1) := by
    rw [pow_add, pow_add, pow_add, pow_add]
    ring
  rw [heq]
  norm_num

end CollatzAnalytic.MultiBlockTandemRunFiniteness
