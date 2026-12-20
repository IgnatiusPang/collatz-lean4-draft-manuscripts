/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import CollatzAnalytic.PositiveOffsetCycleExitAndFoil1dBase
import CollatzAnalytic.AperiodicReductionAndArbitraryKTelescopingCore
import CollatzAnalytic.SubspaceNonDegeneracyAndSuperlogZeroRunCore

/-!
# Constructive `iterShortcut` Run-Pair Extraction & Ordered `2d`-Term Block Spec (`#599` Base 1)

Constructs exact `(u_n, r_n, q_n, valleyState, valleyTime)` directly on actual `iterShortcut`
(`3x + 1`) orbits (`x₀ ≥ 1` odd), proving unconditionally (`0` axioms):

1. `runPair_step_spec`: exact `#583` recurrence
   `2^(r + u') * q' - 3^u * q = 2^r - 1` and `iterShortcut (u + r) x = runPairNext x`.
2. `valleyState_spec`: inductive validity for all `n : ℕ`, with `2 * n ≤ valleyTime x₀ n`.
3. `valley_log_altitude_drift_bounds`: exact log-altitude recurrence with strict drift
   `0 < δ_orb x₀ n ∧ δ_orb x₀ n < 1`.
4. `strict_ballot_valleyState_ge_seed`: strict-ballot monotonicity `x₀ ≤ valleyState x₀ n`
   whenever `valleyTime x₀ n ≤ L`.
5. `multirun_block_terms_spec`: exact `2d`-element `List OrderedUnitTerm` on any block
   `[m₀, m₀ + d]` with `IsOrderedSlack 0 T_d`, `E₀ = 0`, `2^(T_d - E_last) * q_d = valleyState + 1`,
   odd `X₀`, and height bound `≤ 2 * 2^T_d * q_d`.
-/

namespace CollatzAnalytic.IterShortcutRunPairExtractionBase

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.SupercriticalSubhorizonGhostEvacuationAndOffsetDominanceCore
open CollatzAnalytic.PositiveOffsetCycleExitAndFoil1dBase
open CollatzAnalytic.TwoAdicValuationPeelingBase
open CollatzAnalytic.MultiRunAdelicProductSubspaceCeilingAndMitmCore
open CollatzAnalytic.SubspaceNonDegeneracyAndSuperlogZeroRunCore

/-! ## 1. Public `c = 1` Shortcut Compatibility Bridges -/

lemma iterShortcut_eq_iterOffsetShortcut_one (k x₀ : ℕ) :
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

lemma offsetWord_one_eq_shortcutWord (x₀ : ℕ) :
    offsetWord (1 : ℤ) (x₀ : ℤ) = (fun k => (iterShortcut k x₀ % 2 == 1)) := by
  funext k
  simp only [offsetWord, iterShortcut_eq_iterOffsetShortcut_one]
  by_cases h : iterShortcut k x₀ % 2 = 1
  · have hz : (iterShortcut k x₀ : ℤ) % 2 = 1 := by omega
    simp [h, hz]
  · have hz : (iterShortcut k x₀ : ℤ) % 2 ≠ 1 := by omega
    simp [h, hz]

/-! ## 2. Constructive Run-Pair Extractor on Actual `iterShortcut` Orbits -/

/-- Exact length `u ≥ 1` of the leading `1`-run (`x + 1 = 2^u * q`, `q` odd). -/
noncomputable def runPairU (x : ℕ) : ℕ :=
  multiplicity 2 (x + 1)

/-- Exact odd quotient `q = (x + 1) / 2^u`. -/
noncomputable def runPairQ (x : ℕ) : ℕ :=
  (x + 1) / 2 ^ runPairU x

/-- Exact length `r ≥ 1` of the following `0`-run (`3^u * q - 1 = 2^r * x'`, `x'` odd). -/
noncomputable def runPairR (x : ℕ) : ℕ :=
  multiplicity 2 (3 ^ runPairU x * runPairQ x - 1)

/-- Next odd valley state after one complete `1^u 0^r` run-pair. -/
noncomputable def runPairNext (x : ℕ) : ℕ :=
  (3 ^ runPairU x * runPairQ x - 1) / 2 ^ runPairR x

/-- Sequence of odd valley states starting at `x₀`. -/
noncomputable def valleyState (x₀ : ℕ) : ℕ → ℕ
  | 0 => x₀
  | n + 1 => runPairNext (valleyState x₀ n)

/-- Cumulative shortcut step count to reach `valleyState x₀ n`. -/
noncomputable def valleyTime (x₀ : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => valleyTime x₀ n + runPairU (valleyState x₀ n) + runPairR (valleyState x₀ n)

/-- `n`-th odd-run length `u_n`. -/
noncomputable def orbitRunU (x₀ n : ℕ) : ℕ :=
  runPairU (valleyState x₀ n)

/-- `n`-th odd cut quotient `q_n`. -/
noncomputable def orbitRunQ (x₀ n : ℕ) : ℕ :=
  runPairQ (valleyState x₀ n)

/-- `n`-th zero-run length `r_n`. -/
noncomputable def orbitRunR (x₀ n : ℕ) : ℕ :=
  runPairR (valleyState x₀ n)

/-- Log-2 shifted valley altitude `A_orb x₀ n = log₂ (valleyState x₀ n + 1)`. -/
noncomputable def orbitLogAlt (x₀ n : ℕ) : ℝ :=
  Real.log ((valleyState x₀ n + 1 : ℕ) : ℝ) / Real.log 2

private lemma two_pow_mult_div_odd {n : ℕ} (hn : n ≠ 0) :
    2 ^ multiplicity 2 n * (n / 2 ^ multiplicity 2 n) = n ∧
      (n / 2 ^ multiplicity 2 n) % 2 = 1 := by
  have hdvd : 2 ^ multiplicity 2 n ∣ n := pow_multiplicity_dvd 2 n
  have hmul : 2 ^ multiplicity 2 n * (n / 2 ^ multiplicity 2 n) = n := Nat.mul_div_cancel' hdvd
  refine ⟨hmul, ?_⟩
  by_contra hnot
  have h2dvd : 2 ∣ n / 2 ^ multiplicity 2 n := by omega
  rcases h2dvd with ⟨k, hk⟩
  have hpow : 2 ^ (multiplicity 2 n + 1) ∣ n := ⟨k, by
    rw [pow_succ, mul_assoc, ← hk, hmul]⟩
  have hle : multiplicity 2 n + 1 ≤ multiplicity 2 n :=
    (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) hn).mp hpow
  omega

private lemma iterShortcut_succ_l (n x : ℕ) :
    iterShortcut (n + 1) x = iterShortcut n (shortcutStep x) := by
  rw [show n + 1 = 1 + n by omega, iterShortcut_add]
  rfl

private lemma iterShortcut_ones_step (u q : ℕ) (hq : 1 ≤ q) :
    iterShortcut u (2 ^ u * q - 1) = 3 ^ u * q - 1 := by
  induction u generalizing q with
  | zero => simp [iterShortcut]
  | succ u ih =>
      have hp : 1 ≤ 2 ^ u * q := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) hq
      have h2 : 2 ^ (u + 1) * q = 2 * (2 ^ u * q) := by rw [pow_succ']; ring
      have hev : (2 * (2 ^ u * q) - 1) % 2 ≠ 0 := by omega
      have hstep : shortcutStep (2 ^ (u + 1) * q - 1) = 2 ^ u * (3 * q) - 1 := by
        simp only [shortcutStep, h2, hev, ↓reduceIte]
        have hmul_eq : 2 ^ u * (3 * q) = 3 * (2 ^ u * q) := by ring
        rw [hmul_eq]; omega
      rw [iterShortcut_succ_l, hstep, ih (3 * q) (by omega)]
      have h3 : 3 ^ (u + 1) * q = 3 ^ u * (3 * q) := by rw [pow_succ]; ring
      rw [h3]

private lemma iterShortcut_zeros_step (r y : ℕ) :
    iterShortcut r (2 ^ r * y) = y := by
  induction r generalizing y with
  | zero => simp [iterShortcut]
  | succ r ih =>
      have h2 : 2 ^ (r + 1) * y = 2 * (2 ^ r * y) := by rw [pow_succ']; ring
      have hstep : shortcutStep (2 ^ (r + 1) * y) = 2 ^ r * y := by
        simp only [shortcutStep, h2]
        have hev : (2 * (2 ^ r * y)) % 2 = 0 := by omega
        simp only [hev, ↓reduceIte]
        omega
      rw [iterShortcut_succ_l, hstep, ih y]

/-- **Theorem 1 (`runPair_step_spec`):** For every odd `x ≥ 1`, one constructive run-pair step
yields odd `q ≥ 1`, odd `x' ≥ 1`, `u ≥ 1`, `r ≥ 1`, exact shortcut identity
`iterShortcut (u + r) x = x'`, and `#583`'s exact recurrence in `ℤ`. -/
theorem runPair_step_spec {x : ℕ} (hx_pos : 1 ≤ x) (hx_odd : x % 2 = 1) :
    let u := runPairU x
    let q := runPairQ x
    let r := runPairR x
    let x' := runPairNext x
    1 ≤ u ∧ 1 ≤ q ∧ q % 2 = 1 ∧ x + 1 = 2 ^ u * q ∧
    1 ≤ r ∧ 1 ≤ x' ∧ x' % 2 = 1 ∧ 3 ^ u * q - 1 = 2 ^ r * x' ∧
    iterShortcut (u + r) x = x' ∧
    (2 : ℤ) ^ (r + runPairU x') * (runPairQ x' : ℤ) - (3 : ℤ) ^ u * (q : ℤ) =
      (2 : ℤ) ^ r - 1 := by
  intro u q r x'
  have hu_ge1 : 1 ≤ u := by
    have h2dvd : 2 ^ 1 ∣ x + 1 := by omega
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) (by omega : x + 1 ≠ 0)).mp h2dvd
  obtain ⟨hq_mul, hq_odd⟩ := two_pow_mult_div_odd (n := x + 1) (by omega)
  have hq_odd' : q % 2 = 1 := hq_odd
  have hq_ge1 : 1 ≤ q := by omega
  have hxp1 : x + 1 = 2 ^ u * q := hq_mul.symm
  have h3q_odd : (3 ^ u * q) % 2 = 1 := by
    have h3 : (3 ^ u) % 2 = 1 := by
      induction u with
      | zero => rfl
      | succ u ih => rw [pow_succ, Nat.mul_mod, ih]
    rw [Nat.mul_mod, h3, hq_odd']
  have h3q_ge3 : 3 ≤ 3 ^ u * q := by
    have h3u : 3 ≤ 3 ^ u := calc
      3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ u := Nat.pow_le_pow_right (by decide) hu_ge1
    nlinarith
  have hnum_pos : 1 ≤ 3 ^ u * q - 1 := by omega
  have hr_ge1 : 1 ≤ r := by
    have h2dvd : 2 ^ 1 ∣ 3 ^ u * q - 1 := by omega
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) (by omega : 3 ^ u * q - 1 ≠ 0)).mp h2dvd
  obtain ⟨hr_mul, hx'_odd⟩ := two_pow_mult_div_odd (n := 3 ^ u * q - 1) (by omega)
  have hx'_odd' : x' % 2 = 1 := hx'_odd
  have hx'_ge1 : 1 ≤ x' := by omega
  have hnum_eq : 3 ^ u * q - 1 = 2 ^ r * x' := hr_mul.symm
  have hiter_eq : iterShortcut (u + r) x = x' := by
    rw [iterShortcut_add]
    have hx_eq : x = 2 ^ u * q - 1 := by omega
    rw [hx_eq, iterShortcut_ones_step u q hq_ge1, hnum_eq, iterShortcut_zeros_step r x']
  obtain ⟨hq'_mul, _⟩ := two_pow_mult_div_odd (n := x' + 1) (by omega)
  have hx'p1 : x' + 1 = 2 ^ runPairU x' * runPairQ x' := hq'_mul.symm
  have hrec : (2 : ℤ) ^ (r + runPairU x') * (runPairQ x' : ℤ) - (3 : ℤ) ^ u * (q : ℤ) =
      (2 : ℤ) ^ r - 1 := by
    have hnat : 2 ^ (r + runPairU x') * runPairQ x' = 3 ^ u * q + (2 ^ r - 1) := by
      have h1 : 2 ^ (r + runPairU x') * runPairQ x' = 2 ^ r * (x' + 1) := by
        rw [pow_add, mul_assoc, ← hx'p1]
      rw [h1, mul_add, mul_one, ← hnum_eq]
      have h2r_pos : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by decide)
      omega
    have hz : ((2 ^ (r + runPairU x') * runPairQ x' : ℕ) : ℤ) =
        ((3 ^ u * q + (2 ^ r - 1) : ℕ) : ℤ) := by exact_mod_cast hnat
    have h2r_pos : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by decide)
    push_cast [Nat.cast_sub h2r_pos] at hz
    linarith
  exact ⟨hu_ge1, hq_ge1, hq_odd, hxp1, hr_ge1, hx'_ge1, hx'_odd, hnum_eq, hiter_eq, hrec⟩

/-- **Theorem 2 (`valleyState_spec`):** Inductive validity of the run-pair sequence for all `n`. -/
theorem valleyState_spec {x₀ : ℕ} (hx₀_pos : 1 ≤ x₀) (hx₀_odd : x₀ % 2 = 1) (n : ℕ) :
    1 ≤ valleyState x₀ n ∧
    valleyState x₀ n % 2 = 1 ∧
    iterShortcut (valleyTime x₀ n) x₀ = valleyState x₀ n ∧
    2 * n ≤ valleyTime x₀ n ∧
    1 ≤ orbitRunU x₀ n ∧
    1 ≤ orbitRunR x₀ n ∧
    1 ≤ orbitRunQ x₀ n ∧
    orbitRunQ x₀ n % 2 = 1 ∧
    valleyState x₀ n + 1 = 2 ^ orbitRunU x₀ n * orbitRunQ x₀ n ∧
    (2 : ℤ) ^ (orbitRunR x₀ n + orbitRunU x₀ (n + 1)) * (orbitRunQ x₀ (n + 1) : ℤ) -
      (3 : ℤ) ^ orbitRunU x₀ n * (orbitRunQ x₀ n : ℤ) = (2 : ℤ) ^ orbitRunR x₀ n - 1 := by
  have hbase : ∀ k : ℕ, 1 ≤ valleyState x₀ k ∧ valleyState x₀ k % 2 = 1 ∧
      iterShortcut (valleyTime x₀ k) x₀ = valleyState x₀ k ∧ 2 * k ≤ valleyTime x₀ k := by
    intro k
    induction k with
    | zero => exact ⟨hx₀_pos, hx₀_odd, rfl, le_rfl⟩
    | succ k ih =>
        have hst := runPair_step_spec ih.1 ih.2.1
        dsimp only at hst
        refine ⟨hst.2.2.2.2.2.1, hst.2.2.2.2.2.2.1, ?_, ?_⟩
        · change iterShortcut (valleyTime x₀ k + runPairU (valleyState x₀ k) +
              runPairR (valleyState x₀ k)) x₀ = runPairNext (valleyState x₀ k)
          rw [add_assoc, iterShortcut_add, ih.2.2.1]
          exact hst.2.2.2.2.2.2.2.2.1
        · change 2 * (k + 1) ≤ valleyTime x₀ k + runPairU (valleyState x₀ k) +
              runPairR (valleyState x₀ k)
          have hu := hst.1
          have hr := hst.2.2.2.2.1
          omega
  obtain ⟨hpos, hodd, hit, htm⟩ := hbase n
  have hst := runPair_step_spec hpos hodd
  dsimp only at hst
  exact ⟨hpos, hodd, hit, htm, hst.1, hst.2.2.2.2.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.2.2.2.2.2⟩

/-- **Theorem 3 (`valley_log_altitude_drift_bounds`):** Exact log-altitude drift equation
with strict bounds `0 < δ_n < 1` and `0 ≤ u_n ≤ A_n` for every `n : ℕ`. -/
theorem valley_log_altitude_drift_bounds {x₀ : ℕ} (hx₀_pos : 1 ≤ x₀) (hx₀_odd : x₀ % 2 = 1) (n : ℕ) :
    let δ_n := orbitLogAlt x₀ (n + 1) - orbitLogAlt x₀ n -
      (Real.log 3 / Real.log 2 - 1) * (orbitRunU x₀ n : ℝ) + (orbitRunR x₀ n : ℝ)
    0 ≤ orbitLogAlt x₀ n ∧
    (orbitRunU x₀ n : ℝ) ≤ orbitLogAlt x₀ n ∧
    orbitLogAlt x₀ (n + 1) =
      orbitLogAlt x₀ n + (Real.log 3 / Real.log 2 - 1) * (orbitRunU x₀ n : ℝ) -
        (orbitRunR x₀ n : ℝ) + δ_n ∧
    0 < δ_n ∧ δ_n < 1 := by
  intro δ_n
  have hsp := valleyState_spec hx₀_pos hx₀_odd n
  have hsp1 := valleyState_spec hx₀_pos hx₀_odd (n + 1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx_ge2 : (2 : ℝ) ≤ ((valleyState x₀ n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ valleyState x₀ n + 1)
  have hA_nn : 0 ≤ orbitLogAlt x₀ n := div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le
  have h2u_le : (2 : ℝ) ^ orbitRunU x₀ n ≤ ((valleyState x₀ n + 1 : ℕ) : ℝ) := by
    have hnat : 2 ^ orbitRunU x₀ n ≤ valleyState x₀ n + 1 := by
      rw [hsp.2.2.2.2.2.2.2.2.1]; exact Nat.le_mul_of_pos_right _ hsp.2.2.2.2.2.2.1
    exact_mod_cast hnat
  have hu_le_A : (orbitRunU x₀ n : ℝ) ≤ orbitLogAlt x₀ n := by
    rw [orbitLogAlt, le_div_iff₀ hlog2_pos]
    have hlg := Real.log_le_log (by positivity) h2u_le
    rwa [Real.log_pow] at hlg
  have hrec := hsp.2.2.2.2.2.2.2.2.2
  have hxp1_n : ((valleyState x₀ n + 1 : ℕ) : ℝ) = (2 : ℝ) ^ orbitRunU x₀ n * (orbitRunQ x₀ n : ℝ) := by
    exact_mod_cast hsp.2.2.2.2.2.2.2.2.1
  have hxp1_n1 : ((valleyState x₀ (n + 1) + 1 : ℕ) : ℝ) =
      (2 : ℝ) ^ orbitRunU x₀ (n + 1) * (orbitRunQ x₀ (n + 1) : ℝ) := by
    exact_mod_cast hsp1.2.2.2.2.2.2.2.2.1
  have hq_pos : (0 : ℝ) < (orbitRunQ x₀ n : ℝ) := by exact_mod_cast hsp.2.2.2.2.2.2.1
  have hq1_pos : (0 : ℝ) < (orbitRunQ x₀ (n + 1) : ℝ) := by exact_mod_cast hsp1.2.2.2.2.2.2.1
  have hrel : (2 : ℝ) ^ orbitRunR x₀ n * ((valleyState x₀ (n + 1) + 1 : ℕ) : ℝ) =
      (3 : ℝ) ^ orbitRunU x₀ n * (orbitRunQ x₀ n : ℝ) + ((2 : ℝ) ^ orbitRunR x₀ n - 1) := by
    have hrz : (2 : ℝ) ^ (orbitRunR x₀ n + orbitRunU x₀ (n + 1)) * (orbitRunQ x₀ (n + 1) : ℝ) -
        (3 : ℝ) ^ orbitRunU x₀ n * (orbitRunQ x₀ n : ℝ) = (2 : ℝ) ^ orbitRunR x₀ n - 1 := by
      exact_mod_cast hrec
    have hlhs : (2 : ℝ) ^ orbitRunR x₀ n * ((valleyState x₀ (n + 1) + 1 : ℕ) : ℝ) =
        (2 : ℝ) ^ (orbitRunR x₀ n + orbitRunU x₀ (n + 1)) * (orbitRunQ x₀ (n + 1) : ℝ) := by
      rw [hxp1_n1, pow_add]; ring
    linarith
  have h2r_gt1 : (1 : ℝ) < (2 : ℝ) ^ orbitRunR x₀ n :=
    one_lt_pow₀ (by norm_num) (by omega : orbitRunR x₀ n ≠ 0)
  have h3q_ge : (1 : ℝ) ≤ (3 : ℝ) ^ orbitRunU x₀ n * (orbitRunQ x₀ n : ℝ) := by
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ orbitRunU x₀ n := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (orbitRunQ x₀ n : ℝ) := by exact_mod_cast hsp.2.2.2.2.2.2.1
    nlinarith
  have hnum_gt : (3 : ℝ) ^ orbitRunU x₀ n * (orbitRunQ x₀ n : ℝ) <
      (2 : ℝ) ^ orbitRunR x₀ n * ((valleyState x₀ (n + 1) + 1 : ℕ) : ℝ) := by linarith
  have hnum_lt : (2 : ℝ) ^ orbitRunR x₀ n * ((valleyState x₀ (n + 1) + 1 : ℕ) : ℝ) <
      2 * ((3 : ℝ) ^ orbitRunU x₀ n * (orbitRunQ x₀ n : ℝ)) := by
    have hst := runPair_step_spec hsp.1 hsp.2.1
    dsimp only at hst
    have hmul : 2 ^ orbitRunR x₀ n * runPairNext (valleyState x₀ n) =
        3 ^ orbitRunU x₀ n * orbitRunQ x₀ n - 1 := hst.2.2.2.2.2.2.2.1.symm
    have h2r_le_nat : 2 ^ orbitRunR x₀ n ≤ 3 ^ orbitRunU x₀ n * orbitRunQ x₀ n - 1 := by
      rw [← hmul]; exact Nat.le_mul_of_pos_right _ hst.2.2.2.2.2.1
    have hpos3 : 1 ≤ 3 ^ orbitRunU x₀ n * orbitRunQ x₀ n :=
      Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) hsp.2.2.2.2.2.2.1
    have h2rR : (2 : ℝ) ^ orbitRunR x₀ n ≤ (3 : ℝ) ^ orbitRunU x₀ n * (orbitRunQ x₀ n : ℝ) - 1 := by
      have hz : ((2 ^ orbitRunR x₀ n : ℕ) : ℝ) ≤ ((3 ^ orbitRunU x₀ n * orbitRunQ x₀ n - 1 : ℕ) : ℝ) := by
        exact_mod_cast h2r_le_nat
      rw [Nat.cast_sub hpos3] at hz; push_cast at hz; linarith
    have hxp1_eq : (2 : ℝ) ^ orbitRunR x₀ n * ((valleyState x₀ (n + 1) + 1 : ℕ) : ℝ) =
        (3 : ℝ) ^ orbitRunU x₀ n * (orbitRunQ x₀ n : ℝ) + ((2 : ℝ) ^ orbitRunR x₀ n - 1) := hrel
    linarith [hxp1_eq, h2rR]
  have hlog_eq : δ_n * Real.log 2 =
      Real.log ((2 : ℝ) ^ orbitRunR x₀ n * ((valleyState x₀ (n + 1) + 1 : ℕ) : ℝ)) -
      Real.log ((3 : ℝ) ^ orbitRunU x₀ n * (orbitRunQ x₀ n : ℝ)) := by
    have hln_n : Real.log ((valleyState x₀ n + 1 : ℕ) : ℝ) =
        (orbitRunU x₀ n : ℝ) * Real.log 2 + Real.log (orbitRunQ x₀ n : ℝ) := by
      rw [hxp1_n, Real.log_mul (by positivity) (ne_of_gt hq_pos), Real.log_pow]
    have hln_lhs : Real.log ((2 : ℝ) ^ orbitRunR x₀ n * ((valleyState x₀ (n + 1) + 1 : ℕ) : ℝ)) =
        (orbitRunR x₀ n : ℝ) * Real.log 2 + Real.log ((valleyState x₀ (n + 1) + 1 : ℕ) : ℝ) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hln_rhs : Real.log ((3 : ℝ) ^ orbitRunU x₀ n * (orbitRunQ x₀ n : ℝ)) =
        (orbitRunU x₀ n : ℝ) * Real.log 3 + Real.log (orbitRunQ x₀ n : ℝ) := by
      rw [Real.log_mul (by positivity) (ne_of_gt hq_pos), Real.log_pow]
    dsimp only [δ_n, orbitLogAlt]
    have hmul_sub : (Real.log ((valleyState x₀ (n + 1) + 1 : ℕ) : ℝ) / Real.log 2 -
        Real.log ((valleyState x₀ n + 1 : ℕ) : ℝ) / Real.log 2 -
        (Real.log 3 / Real.log 2 - 1) * (orbitRunU x₀ n : ℝ) + (orbitRunR x₀ n : ℝ)) * Real.log 2 =
        Real.log ((valleyState x₀ (n + 1) + 1 : ℕ) : ℝ) -
        Real.log ((valleyState x₀ n + 1 : ℕ) : ℝ) -
        (Real.log 3 - Real.log 2) * (orbitRunU x₀ n : ℝ) + (orbitRunR x₀ n : ℝ) * Real.log 2 := by
      field_simp [ne_of_gt hlog2_pos]
    rw [hmul_sub, hln_n, hln_lhs, hln_rhs]
    ring
  have hδ_pos : 0 < δ_n := by
    have hlg : 0 < δ_n * Real.log 2 := by
      rw [hlog_eq, sub_pos]; exact Real.log_lt_log (by positivity) hnum_gt
    exact pos_of_mul_pos_left hlg hlog2_pos.le
  have hδ_lt1 : δ_n < 1 := by
    have hlg : δ_n * Real.log 2 < 1 * Real.log 2 := by
      rw [hlog_eq, one_mul]
      have h1 := Real.log_lt_log (by positivity) hnum_lt
      have hmul2 : Real.log (2 * ((3 : ℝ) ^ orbitRunU x₀ n * (orbitRunQ x₀ n : ℝ))) =
          Real.log 2 + Real.log ((3 : ℝ) ^ orbitRunU x₀ n * (orbitRunQ x₀ n : ℝ)) :=
        Real.log_mul (by norm_num) (by positivity)
      linarith [h1, hmul2]
    exact lt_of_mul_lt_mul_right hlg hlog2_pos.le
  exact ⟨hA_nn, hu_le_A, by dsimp only [δ_n]; ring, hδ_pos, hδ_lt1⟩

/-- **Theorem 4 (`strict_ballot_valleyState_ge_seed`):** On any strict-ballot `iterShortcut`
prefix of length `L`, every valley state at `valleyTime x₀ n ≤ L` satisfies `x₀ ≤ valleyState x₀ n`. -/
theorem strict_ballot_valleyState_ge_seed {x₀ L n : ℕ}
    (hx₀_pos : 1 ≤ x₀) (hx₀_odd : x₀ % 2 = 1)
    (hballot : IsStrictBallotWord L (fun k => (iterShortcut k x₀ % 2 == 1)))
    (htime : valleyTime x₀ n ≤ L) :
    x₀ ≤ valleyState x₀ n := by
  have hsp := valleyState_spec hx₀_pos hx₀_odd n
  cases hvn : valleyTime x₀ n with
  | zero =>
      have : n = 0 := by omega
      subst this; rfl
  | succ t' =>
      have ht1 : 1 ≤ valleyTime x₀ n := by omega
      have hbal_off : IsStrictBallotWord L (offsetWord (1 : ℤ) (x₀ : ℤ)) := by
        rwa [offsetWord_one_eq_shortcutWord]
      have hgt := positive_offset_strict_ballot_forces_strict_growth
        (by norm_num : (0 : ℤ) < 1) (by norm_num : (1 : ℤ) % 2 = 1)
        (by omega : (0 : ℤ) ≤ (x₀ : ℤ)) ht1 (by
          rw [offsetWord_one_eq_shortcutWord]; exact hballot _ ht1 htime)
      rw [iterShortcut_eq_iterOffsetShortcut_one, hsp.2.2.1] at hgt
      omega

/-- Exact `2d`-element `List OrderedUnitTerm` for block `[m₀, m₀ + d]` on an `iterShortcut` orbit. -/
noncomputable def blockTerms (x₀ m₀ d : ℕ) : List OrderedUnitTerm :=
  let u : ℕ → ℕ := fun i => orbitRunU x₀ (m₀ + i)
  let r : ℕ → ℕ := fun i => orbitRunR x₀ (m₀ + i)
  let U : ℕ → ℕ := fun m => ∑ i ∈ Finset.range m, u i
  let T : ℕ → ℕ := fun m => ∑ i ∈ Finset.range m, (r i + u (i + 1))
  (List.range d).flatMap fun i =>
    [⟨-1, U d - U (i + 1), T i⟩, ⟨1, U d - U (i + 1), T i + r i⟩]

/-- Expected `2d`-element coefficient list `[-1, 1, -1, 1, ..., -1, 1]`. -/
def blockCoeffs (d : ℕ) : List ℤ :=
  (List.replicate d [-1, 1]).flatten

/-- **Theorem 5 (`multirun_block_terms_spec`):** For every odd `x₀ ≥ 1`, block start `m₀`, and
`d ≥ 1`, `blockTerms x₀ m₀ d` satisfies `IsOrderedSlack 0 T_d`, `E₀ = 0`,
`2^(T_d - E_last) * q_d = valleyState x₀ (m₀ + d) + 1`, odd `X₀`, exact unit sum, and coordinate
height bound `≤ 2 * 2^T_d * q_d`. -/
theorem multirun_block_terms_spec {x₀ : ℕ} (hx₀_pos : 1 ≤ x₀) (hx₀_odd : x₀ % 2 = 1)
    (m₀ d : ℕ) (hd : 1 ≤ d) :
    let u : ℕ → ℕ := fun i => orbitRunU x₀ (m₀ + i)
    let r : ℕ → ℕ := fun i => orbitRunR x₀ (m₀ + i)
    let q : ℕ → ℤ := fun i => (orbitRunQ x₀ (m₀ + i) : ℤ)
    let U : ℕ → ℕ := fun m => ∑ i ∈ Finset.range m, u i
    let T : ℕ → ℕ := fun m => ∑ i ∈ Finset.range m, (r i + u (i + 1))
    let ts := blockTerms x₀ m₀ d
    let X₀ : ℤ := (3 : ℤ) ^ U d * q 0
    ts.map (·.coeff) = blockCoeffs d ∧
    IsOrderedSlack 0 (T d) ts ∧
    (∀ h0 : 0 < ts.length, (ts[0]'h0).E = 0) ∧
    (∀ hl : ts.length - 1 < ts.length, T d - (ts[ts.length - 1]'hl).E = u d) ∧
    X₀ % 2 = 1 ∧
    X₀ + unitSum ts = (2 : ℤ) ^ T d * q d ∧
    (∀ t ∈ ts, |(t.eval : ℝ)| ≤ 2 * (2 : ℝ) ^ T d * |(q d : ℝ)|) := by
  intro u r q U T ts X₀
  have hrec : ∀ i < d, (2 : ℤ) ^ (r i + u (i + 1)) * q (i + 1) - (3 : ℤ) ^ u i * q i =
      (1 : ℤ) * ((2 : ℤ) ^ r i - 1) := by
    intro i _hi
    have hsp := (valleyState_spec hx₀_pos hx₀_odd (m₀ + i)).2.2.2.2.2.2.2.2.2
    simpa [u, r, q, add_assoc] using hsp
  have hU_mono : ∀ i j : ℕ, i ≤ j → U i ≤ U j := fun i j hij =>
    Finset.sum_le_sum_of_subset (Finset.range_mono hij)
  have hT_mono : ∀ i j : ℕ, i ≤ j → T i ≤ T j := fun i j hij =>
    Finset.sum_le_sum_of_subset (Finset.range_mono hij)
  have hT_succ : ∀ i : ℕ, T (i + 1) = T i + (r i + u (i + 1)) := fun i => Finset.sum_range_succ _ i
  have hU_succ : ∀ i : ℕ, U (i + 1) = U i + u i := fun i => Finset.sum_range_succ _ i
  have hr_pos : ∀ i : ℕ, 1 ≤ r i := fun i => (valleyState_spec hx₀_pos hx₀_odd (m₀ + i)).2.2.2.2.2.1
  have hu_pos : ∀ i : ℕ, 1 ≤ u i := fun i => (valleyState_spec hx₀_pos hx₀_odd (m₀ + i)).2.2.2.2.1
  have hq0_pos : 1 ≤ q 0 := by
    have h := (valleyState_spec hx₀_pos hx₀_odd m₀).2.2.2.2.2.2.1
    change (1 : ℤ) ≤ (orbitRunQ x₀ m₀ : ℤ)
    exact_mod_cast h
  have hq0_odd : q 0 % 2 = 1 := by
    have ho : orbitRunQ x₀ m₀ % 2 = 1 := (valleyState_spec hx₀_pos hx₀_odd m₀).2.2.2.2.2.2.2.1
    change ((orbitRunQ x₀ m₀ : ℤ) % 2 = 1)
    omega
  have hpair_map : ∀ (l : List ℕ),
      (l.flatMap fun i =>
        [({ coeff := -1, e := U d - U (i + 1), E := T i } : OrderedUnitTerm),
         { coeff := 1, e := U d - U (i + 1), E := T i + r i }]).map (·.coeff) =
      (List.replicate l.length [-1, 1]).flatten := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih => simp [List.flatMap_cons, List.replicate_succ, ih]
  have hcoeff : ts.map (·.coeff) = blockCoeffs d := by
    simpa [ts, blockTerms, blockCoeffs] using hpair_map (List.range d)
  have hslack_from : ∀ (k : ℕ), k < d →
      IsOrderedSlack 0 (T d) (((List.range' k (d - k)).flatMap fun i =>
        [({ coeff := -1, e := U d - U (i + 1), E := T i } : OrderedUnitTerm),
         { coeff := 1, e := U d - U (i + 1), E := T i + r i }])) := by
    intro k hk
    have hdec : ∀ (len : ℕ) (start : ℕ), start + len = d → 1 ≤ len →
        IsOrderedSlack 0 (T d) ((List.range' start len).flatMap fun i =>
          [({ coeff := -1, e := U d - U (i + 1), E := T i } : OrderedUnitTerm),
           { coeff := 1, e := U d - U (i + 1), E := T i + r i }]) := by
      intro len
      induction len with
      | zero => intro _ _ hl; omega
      | succ len ih =>
          intro start hsum _
          cases len with
          | zero =>
              have hsd : start + 1 = d := by omega
              have hTstep : T d = T start + r start + u d := by
                rw [← hsd, hT_succ]; omega
              have hrp := hr_pos start
              have hup := hu_pos d
              simp only [List.range'_succ, List.range'_zero, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, IsOrderedSlack, hsd]
              exact ⟨by norm_num, by omega, le_rfl, by omega, by norm_num, by omega, by omega⟩
          | succ len' =>
              have h1 : IsOrderedSlack 0 (T d) ((List.range' (start + 1) (len' + 1)).flatMap fun i =>
                  [({ coeff := -1, e := U d - U (i + 1), E := T i } : OrderedUnitTerm),
                   { coeff := 1, e := U d - U (i + 1), E := T i + r i }]) :=
                ih (start + 1) (by omega) (by omega)
              have hTnext : T (start + 1) = T start + r start + u (start + 1) := by
                rw [hT_succ]; omega
              have hUnext : U (start + 2) = U (start + 1) + u (start + 1) := hU_succ (start + 1)
              have hUle1 : U (start + 1) ≤ U (start + 2) := hU_mono _ _ (by omega)
              have hUle2 : U (start + 2) ≤ U d := hU_mono _ _ (by omega)
              have hTle : T (start + 1) < T d := by
                have h1' := isOrderedSlack_E_lt_T h1 0 (by simp)
                simp [List.range'_succ] at h1'; exact h1'
              have hrp := hr_pos start
              have hup := hu_pos (start + 1)
              have h1_hd : (List.range' (start + 1) (len' + 1)).flatMap (fun i =>
                  [({ coeff := -1, e := U d - U (i + 1), E := T i } : OrderedUnitTerm),
                   { coeff := 1, e := U d - U (i + 1), E := T i + r i }]) =
                  { coeff := -1, e := U d - U (start + 2), E := T (start + 1) } ::
                  { coeff := 1, e := U d - U (start + 2), E := T (start + 1) + r (start + 1) } ::
                  (List.range' (start + 2) len').flatMap (fun i =>
                    [({ coeff := -1, e := U d - U (i + 1), E := T i } : OrderedUnitTerm),
                     { coeff := 1, e := U d - U (i + 1), E := T i + r i }]) := by
                rw [List.range'_succ, List.flatMap_cons]; rfl
              rw [List.range'_succ, List.flatMap_cons, h1_hd]
              rw [h1_hd] at h1
              refine ⟨by norm_num, ?_, ?_, ?_, by norm_num, ?_, ?_, ?_, h1⟩
              · change T start < T start + r start; omega
              · exact le_rfl
              · change U d - U (start + 1) - (U d - U (start + 1)) ≤ (T start + r start) - T start + 0; omega
              · change T start + r start < T (start + 1); omega
              · change U d - U (start + 2) ≤ U d - U (start + 1); omega
              · change U d - U (start + 1) - (U d - U (start + 2)) ≤ T (start + 1) - (T start + r start) + 0; omega
    exact hdec (d - k) k (by omega) (by omega)
  have hslack : IsOrderedSlack 0 (T d) ts := by
    simpa [ts, blockTerms, List.range_eq_range'] using hslack_from 0 (by omega)
  have hE0 : ∀ h0 : 0 < ts.length, (ts[0]'h0).E = 0 := by
    intro h0
    have hcons : List.range d = 0 :: List.range' 1 (d - 1) := by
      rw [List.range_eq_range']; cases d with | zero => omega | succ d' => rfl
    simp only [ts, blockTerms, hcons, List.flatMap_cons, List.cons_append, List.nil_append,
      List.getElem_cons_zero]
    simp
  have hElast : ∀ hl : ts.length - 1 < ts.length, T d - (ts[ts.length - 1]'hl).E = u d := by
    have hlast_gen : ∀ (l : List ℕ) (hne : l ≠ []),
        let f : ℕ → List OrderedUnitTerm := fun i =>
          [⟨-1, U d - U (i + 1), T i⟩, ⟨1, U d - U (i + 1), T i + r i⟩]
        let lst := l.flatMap f
        ∀ hl : lst.length - 1 < lst.length,
          (lst[lst.length - 1]'hl).E = T (l.getLast hne) + r (l.getLast hne) := by
      intro l
      induction l with
      | nil => intro hne; exact absurd rfl hne
      | cons a as ih =>
          intro _ f lst hl
          cases as with
          | nil => simp [lst, f]
          | cons b bs =>
              have hrest := ih (List.cons_ne_nil b bs)
              dsimp only [f] at hrest
              have hlen_pos : 0 < ((b :: bs).flatMap f).length := by simp [f]
              have hget : lst[lst.length - 1]'hl =
                  ((b :: bs).flatMap f)[((b :: bs).flatMap f).length - 1]'(by omega) := by
                have heq : lst = f a ++ (b :: bs).flatMap f := List.flatMap_cons
                rw [List.getElem_of_eq heq (by rw [heq]; simp [f])]
                have hl_eq : lst.length - 1 = (f a).length + (((b :: bs).flatMap f).length - 1) := by
                  rw [heq, List.length_append]; omega
                simp only [hl_eq, List.getElem_append_right (Nat.le_add_right _ _)]
                congr 1; omega
              rw [hget, hrest]; simp
    intro hl
    have hne : List.range d ≠ [] := by simp; omega
    have hgl : (List.range d).getLast hne = d - 1 := by
      rw [List.getLast_eq_getElem]; simp
    have hval := hlast_gen (List.range d) hne hl
    rw [hgl] at hval
    have hTd : T d = T (d - 1) + r (d - 1) + u d := by
      have hdm : d - 1 + 1 = d := Nat.sub_add_cancel hd
      conv_lhs => rw [← hdm, hT_succ]
      rw [hdm]; omega
    change T d - (ts[ts.length - 1]'hl).E = u d
    change (ts[ts.length - 1]'hl).E = T (d - 1) + r (d - 1) at hval
    omega
  have hX0_odd : X₀ % 2 = 1 := by
    have h3 : (3 : ℤ) ^ U d % 2 = 1 := by
      induction (U d) with
      | zero => rfl
      | succ e ih => rw [pow_succ, Int.mul_emod, ih]; norm_num
    rw [Int.mul_emod, h3, hq0_odd]; norm_num
  have hsum_eq : ∀ (l : List ℕ),
      unitSum (l.flatMap fun i =>
        [({ coeff := -1, e := U d - U (i + 1), E := T i } : OrderedUnitTerm),
         { coeff := 1, e := U d - U (i + 1), E := T i + r i }]) =
      (l.map fun i => (3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ T i * ((2 : ℤ) ^ r i - 1)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, unitSum_cons, ih,
          List.map_cons, List.sum_cons, OrderedUnitTerm.eval, pow_add]
        ring
  have hunit_sum : unitSum ts =
      (1 : ℤ) * ∑ i ∈ Finset.range d,
        (3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ T i * ((2 : ℤ) ^ r i - 1) := by
    have h1 := hsum_eq (List.range d)
    have hmap_sum : ∀ n : ℕ,
        ((List.range n).map fun i => (3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ T i * ((2 : ℤ) ^ r i - 1)).sum =
        ∑ i ∈ Finset.range n, (3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ T i * ((2 : ℤ) ^ r i - 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn => rw [List.range_succ, List.map_append, List.sum_append, ihn, Finset.sum_range_succ]; simp
    rw [one_mul]; exact h1.trans (hmap_sum d)
  have hprod := multirun_d_step_elimination_and_exact_s_adic_product hrec
  have htot : X₀ + unitSum ts = (2 : ℤ) ^ T d * q d := by
    have he := hprod.1; dsimp only at he; rw [hunit_sum]; linarith
  have hht_base := (multirun_pos_offset_height_bound_and_primitive_gcd
    (by norm_num : (1 : ℤ) ≤ 1) hq0_pos (fun i _ => hr_pos i) hrec).1
  have hqd_nn : 0 ≤ (q d : ℝ) := by
    dsimp only [q]; positivity
  have hht : ∀ t ∈ ts, |(t.eval : ℝ)| ≤ 2 * (2 : ℝ) ^ T d * |(q d : ℝ)| := by
    intro t ht
    simp only [ts, blockTerms, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at ht
    obtain ⟨i, hi, rfl | rfl⟩ := ht
    · have hb := hht_base.2.2 i hi
      have hle : |(-(1 : ℤ) * (3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ T i)| <
          2 * ((2 : ℤ) ^ T d * q d) := by
        have h1 : |(-(1 : ℤ) * (3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ T i)| =
            |(-((1 : ℤ) * (3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ T i))| := by ring_nf
        rw [h1]; exact lt_trans hb.1 hb.2
      have hcast : |((-(1 : ℤ) * (3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ T i : ℤ) : ℝ)| ≤
          2 * (2 : ℝ) ^ T d * (q d : ℝ) := by
        have hz : ((|(-(1 : ℤ) * (3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ T i)| : ℤ) : ℝ) ≤
            ((2 * ((2 : ℤ) ^ T d * q d) : ℤ) : ℝ) := Int.cast_le.mpr (le_of_lt hle)
        rw [Int.cast_abs] at hz
        have hrhs : ((2 * ((2 : ℤ) ^ T d * q d) : ℤ) : ℝ) = 2 * (2 : ℝ) ^ T d * (q d : ℝ) := by
          push_cast; ring
        rwa [hrhs] at hz
      rw [abs_of_nonneg hqd_nn]
      simpa [OrderedUnitTerm.eval] using hcast
    · have hb := hht_base.2.2 i hi
      have hle : |(1 : ℤ) * (3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ (T i + r i)| <
          2 * ((2 : ℤ) ^ T d * q d) := hb.2
      have hcast : |(((1 : ℤ) * (3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ (T i + r i) : ℤ) : ℝ)| ≤
          2 * (2 : ℝ) ^ T d * (q d : ℝ) := by
        have hz : ((|(1 : ℤ) * (3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ (T i + r i)| : ℤ) : ℝ) ≤
            ((2 * ((2 : ℤ) ^ T d * q d) : ℤ) : ℝ) := Int.cast_le.mpr (le_of_lt hle)
        rw [Int.cast_abs] at hz
        have hrhs : ((2 * ((2 : ℤ) ^ T d * q d) : ℤ) : ℝ) = 2 * (2 : ℝ) ^ T d * (q d : ℝ) := by
          push_cast; ring
        rwa [hrhs] at hz
      rw [abs_of_nonneg hqd_nn]
      simpa [OrderedUnitTerm.eval] using hcast
  exact ⟨hcoeff, hslack, hE0, hElast, hX0_odd, htot, hht⟩

end

end CollatzAnalytic.IterShortcutRunPairExtractionBase

/- APAF Bioinformatics | IterShortcutRunPairExtractionBase.lean | Approved | 2026-12-19 -/
