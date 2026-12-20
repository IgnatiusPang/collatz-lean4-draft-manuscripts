/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SubspaceNonDegeneracyAndSuperlogZeroRunCore
import CollatzAnalytic.IterShortcutRunPairExtractionBase
import CollatzAnalytic.UnitCompressedSUnitAndKrasikovBarrierBase

/-!
# Actual-Orbit Schlickewei Super-Logarithmic Zero-Run Discharge & Bi-Radix Krasikov Barrier (`#599`)

Synthesises the Round-5 structural advance across `IterShortcutRunPairExtractionBase`,
`UnitCompressedSUnitAndKrasikovBarrierBase`, `#596`, and `#598`:

1. **Actual Divergent-Orbit Discharge (`schlickewei_actual_divergent_orbit_superlog_zero_runs`):**
   Chains `SchlickeweiSAdicSubspaceProp` through `#598` directly onto actual divergent
   `iterShortcut` orbits (`x₀ ≥ 1` odd). Divergence refutes `#598` Disjunct 1 for all `m ≥ N_d`
   (absorbing finitely many `m < N_d` into `C'_d`), yielding `A_orb x₀ n ≤ C_γ * γ^n` (`∀ γ > 1`)
   and `k(L) / log₂ L → ∞`.
2. **Actual Strict-Ballot Discharge & `#596` Collatz Reduction
   (`schlickewei_actual_strict_ballot_superlog_zero_runs_and_collatz_reduction`):**
   For any fixed `K : ℝ` (`d = ⌈max 0 K⌉ + 1`), strict-ballot monotonicity `x₀ ≤ valleyState`
   eliminates Disjunct 1 uniformly for all odd `x₀ ≥ ⌈C_d⌉ + 1`. Chained into `#596`, textbook
   Schlickewei (1977) reduces the entire Collatz conjecture to ruling out aperiodic strict-ballot
   orbits with `3 * x₀ ≤ C₉ * (L + 1)^10` **and** super-logarithmic zero-runs
   `K * (log L / log 2) ≤ M * d`.
3. **Principal Declaration (`#599`):**
   `actual_orbit_schlickewei_superlog_zero_runs_and_krasikov_barrier_core`, bundling actual-orbit
   extraction, `r_i ∈ {1, 2}` `K = 0` unit compression, the universal bi-radix Krasikov-Lagarias
   supercritical-word & `1^{S-1} 0` fugacity barrier, and both Schlickewei actual-orbit theorems.

Scientific scope: `Side A` unconditional run-pair extraction, unit compression, and textbook
Schlickewei (1977) discharge onto actual `iterShortcut` orbits, plus a concise `Side B`
universal bi-radix Krasikov-Lagarias barrier. Explicitly **NOT** a closure of the open
Regime-B aperiodic bulk (`DE-0247`--`DE-0255`).
-/

namespace CollatzAnalytic.ActualOrbitSchlickeweiAndKrasikovBarrierCore

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.TwoAdicValuationPeelingBase
open CollatzAnalytic.SchlickeweiOrderedSlackBase
open CollatzAnalytic.AperiodicReductionAndArbitraryKTelescopingCore
open CollatzAnalytic.SubspaceNonDegeneracyAndSuperlogZeroRunCore
open CollatzAnalytic.IterShortcutRunPairExtractionBase
open CollatzAnalytic.UnitCompressedSUnitAndKrasikovBarrierBase

/-! ## 1. Shared Block Inequality Helper (Disjunct 2 -> `19/20` Log Inequality) -/

private lemma block_sub_bound_of_schlickewei_disjunct2
    {x₀ d m : ℕ} {C_d : ℝ}
    (hx₀_pos : 1 ≤ x₀) (hx₀_odd : x₀ % 2 = 1) (hCd_pos : 0 < C_d)
    (hgt : C_d < ((valleyState x₀ ((m + 1) * d) + 1 : ℕ) : ℝ))
    (hdisj : ∀ (T : ℕ) (X₀ q_d q₀ : ℤ) (ts : List OrderedUnitTerm),
      1 ≤ T → X₀ % 2 = 1 → 1 ≤ |q₀| → 1 ≤ |q_d| →
      (∃ e₀ : ℕ, X₀ = (3 : ℤ) ^ e₀ * q₀) →
      ts.map (·.coeff) = blockCoeffs d → IsOrderedSlack 0 T ts →
      (∀ h : 0 < ts.length, (ts[0]'h).E = 0) →
      X₀ + unitSum ts = (2 : ℤ) ^ T * q_d →
      (∀ t ∈ ts, |(t.eval : ℝ)| ≤ 2 * (2 : ℝ) ^ T * |(q_d : ℝ)|) →
      (∃ hl : ts.length - 1 < ts.length,
        ((2 : ℝ) ^ (T - (ts[ts.length - 1]'hl).E)) * |(q_d : ℝ)| ≤ C_d) ∨
      (2 : ℝ) ^ T ≤ C_d * |(q₀ : ℝ)| * ((2 : ℝ) ^ T * |(q_d : ℝ)|) ^ (1 / 20 : ℝ))
    (hd : 1 ≤ d) :
    (19 / 20 : ℝ) * ((orbitRunU x₀ (m * d) : ℝ) +
      ∑ i ∈ Finset.range d, ((orbitRunR x₀ (m * d + i) : ℝ) + (orbitRunU x₀ (m * d + i + 1) : ℝ))) ≤
      orbitLogAlt x₀ (m * d) + (1 / 20 : ℝ) * orbitLogAlt x₀ ((m + 1) * d) +
        max 0 (Real.log C_d / Real.log 2) := by
  have hblk := multirun_block_terms_spec hx₀_pos hx₀_odd (m * d) d hd
  dsimp only at hblk
  set T_d : ℕ := ∑ i ∈ Finset.range d, (orbitRunR x₀ (m * d + i) + orbitRunU x₀ (m * d + (i + 1)))
  set q0_n : ℕ := orbitRunQ x₀ (m * d)
  set qd_n : ℕ := orbitRunQ x₀ (m * d + d)
  set u0_n : ℕ := orbitRunU x₀ (m * d)
  set ud_n : ℕ := orbitRunU x₀ (m * d + d)
  have hmd_eq : m * d + d = (m + 1) * d := by ring
  have hsp0 := valleyState_spec hx₀_pos hx₀_odd (m * d)
  have hspd := valleyState_spec hx₀_pos hx₀_odd (m * d + d)
  have hTd_ge1 : 1 ≤ T_d := by
    have h0 : 0 ∈ Finset.range d := Finset.mem_range.mpr hd
    have hle : orbitRunR x₀ (m * d) + orbitRunU x₀ (m * d + 1) ≤ T_d := by
      simpa using Finset.single_le_sum (f := fun i => orbitRunR x₀ (m * d + i) + orbitRunU x₀ (m * d + (i + 1)))
        (fun _ _ => Nat.zero_le _) h0
    have hr0 : 1 ≤ orbitRunR x₀ (m * d) := hsp0.2.2.2.2.2.1
    omega
  have hq0_ge1 : (1 : ℤ) ≤ |(q0_n : ℤ)| := by
    have : 1 ≤ q0_n := hsp0.2.2.2.2.2.2.1; rw [abs_of_nonneg (by positivity)]; exact_mod_cast this
  have hqd_ge1 : (1 : ℤ) ≤ |(qd_n : ℤ)| := by
    have : 1 ≤ qd_n := hspd.2.2.2.2.2.2.1; rw [abs_of_nonneg (by positivity)]; exact_mod_cast this
  have hres := hdisj T_d _ (qd_n : ℤ) (q0_n : ℤ) (blockTerms x₀ (m * d) d)
    hTd_ge1 hblk.2.2.2.2.1 hq0_ge1 hqd_ge1 ⟨_, rfl⟩ hblk.1 hblk.2.1 hblk.2.2.1 hblk.2.2.2.2.2.1 hblk.2.2.2.2.2.2
  have hd2 : (2 : ℝ) ^ T_d ≤ C_d * (q0_n : ℝ) * ((2 : ℝ) ^ T_d * (qd_n : ℝ)) ^ (1 / 20 : ℝ) := by
    rcases hres with ⟨hl, hbd⟩ | hrh
    · exfalso
      have hdiff := hblk.2.2.2.1 hl
      have hsub_eq : T_d - ((blockTerms x₀ (m * d) d)[(blockTerms x₀ (m * d) d).length - 1]'hl).E = ud_n := hdiff
      rw [hsub_eq] at hbd
      have hval : ((2 : ℝ) ^ ud_n) * (qd_n : ℝ) = ((valleyState x₀ ((m + 1) * d) + 1 : ℕ) : ℝ) := by
        rw [← hmd_eq]; exact_mod_cast hspd.2.2.2.2.2.2.2.2.1.symm
      have hbd' : (2 : ℝ) ^ ud_n * (qd_n : ℝ) ≤ C_d := by
        simpa [Int.cast_natCast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (qd_n : ℝ))] using hbd
      linarith [hbd', hval, hgt]
    · simpa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q0_n : ℝ)),
             abs_of_nonneg (by positivity : (0 : ℝ) ≤ (qd_n : ℝ))] using hrh
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq0_pos : (0 : ℝ) < (q0_n : ℝ) := by exact_mod_cast hsp0.2.2.2.2.2.2.1
  have hqd_pos : (0 : ℝ) < (qd_n : ℝ) := by exact_mod_cast hspd.2.2.2.2.2.2.1
  have hqd_le : (qd_n : ℝ) ≤ ((valleyState x₀ ((m + 1) * d) + 1 : ℕ) : ℝ) := by
    rw [← hmd_eq, hspd.2.2.2.2.2.2.2.2.1]
    have h2u : 1 ≤ 2 ^ ud_n := Nat.one_le_pow _ _ (by decide)
    exact_mod_cast (by nlinarith : qd_n ≤ 2 ^ ud_n * qd_n)
  have hmul : (2 : ℝ) ^ (u0_n + T_d) ≤
      C_d * ((valleyState x₀ (m * d) + 1 : ℕ) : ℝ) *
        ((2 : ℝ) ^ T_d * ((valleyState x₀ ((m + 1) * d) + 1 : ℕ) : ℝ)) ^ (1 / 20 : ℝ) := by
    have h2u0 : (2 : ℝ) ^ (u0_n + T_d) = (2 : ℝ) ^ u0_n * (2 : ℝ) ^ T_d := pow_add _ _ _
    have hxp0 : ((valleyState x₀ (m * d) + 1 : ℕ) : ℝ) = (2 : ℝ) ^ u0_n * (q0_n : ℝ) := by
      exact_mod_cast hsp0.2.2.2.2.2.2.2.2.1
    have hpow_le : ((2 : ℝ) ^ T_d * (qd_n : ℝ)) ^ (1 / 20 : ℝ) ≤
        ((2 : ℝ) ^ T_d * ((valleyState x₀ ((m + 1) * d) + 1 : ℕ) : ℝ)) ^ (1 / 20 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hqd_le (by positivity)) (by norm_num)
    rw [h2u0]
    calc (2 : ℝ) ^ u0_n * (2 : ℝ) ^ T_d
        ≤ (2 : ℝ) ^ u0_n * (C_d * (q0_n : ℝ) * ((2 : ℝ) ^ T_d * (qd_n : ℝ)) ^ (1 / 20 : ℝ)) :=
          mul_le_mul_of_nonneg_left hd2 (by positivity)
      _ = C_d * ((2 : ℝ) ^ u0_n * (q0_n : ℝ)) * ((2 : ℝ) ^ T_d * (qd_n : ℝ)) ^ (1 / 20 : ℝ) := by ring
      _ = C_d * ((valleyState x₀ (m * d) + 1 : ℕ) : ℝ) *
            ((2 : ℝ) ^ T_d * (qd_n : ℝ)) ^ (1 / 20 : ℝ) := by rw [hxp0]
      _ ≤ C_d * ((valleyState x₀ (m * d) + 1 : ℕ) : ℝ) *
            ((2 : ℝ) ^ T_d * ((valleyState x₀ ((m + 1) * d) + 1 : ℕ) : ℝ)) ^ (1 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hlog := Real.log_le_log (by positivity) hmul
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (ne_of_gt hCd_pos) (by positivity),
      Real.log_rpow (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at hlog
  have hdiv : ((u0_n + T_d : ℕ) : ℝ) ≤
      Real.log C_d / Real.log 2 + orbitLogAlt x₀ (m * d) +
        (1 / 20 : ℝ) * ((T_d : ℝ) + orbitLogAlt x₀ ((m + 1) * d)) := by
    have hlog' := div_le_div_of_nonneg_right hlog hlog2_pos.le
    dsimp only [orbitLogAlt]
    field_simp [ne_of_gt hlog2_pos] at hlog' ⊢
    linarith
  have hTd_cast : (T_d : ℝ) = ∑ i ∈ Finset.range d,
      ((orbitRunR x₀ (m * d + i) : ℝ) + (orbitRunU x₀ (m * d + i + 1) : ℝ)) := by
    dsimp only [T_d]; push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [add_assoc]
  have hu0_nn : (0 : ℝ) ≤ (u0_n : ℝ) := Nat.cast_nonneg _
  have hmax_le : Real.log C_d / Real.log 2 ≤ max 0 (Real.log C_d / Real.log 2) := le_max_right _ _
  push_cast at hdiv
  rw [← hTd_cast]
  linarith

private lemma blockCoeffs_props (d : ℕ) (hd : 1 ≤ d) :
    blockCoeffs d ≠ [] ∧ ∀ c ∈ blockCoeffs d, c ≠ 0 := by
  constructor
  · cases d with
    | zero => omega
    | succ d' => simp [blockCoeffs, List.replicate_succ]
  · intro c hc
    simp only [blockCoeffs, List.mem_flatten, List.mem_replicate] at hc
    obtain ⟨l, ⟨_, rfl⟩, hcl⟩ := hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl <;> norm_num

/-! ## 2. Pillar 1: Actual Divergent-Orbit Discharge -/

/-- **Pillar 1 (`schlickewei_actual_divergent_orbit_superlog_zero_runs`):**
Under textbook Schlickewei (1977), every divergent odd `iterShortcut` orbit satisfies
`orbitLogAlt x₀ n ≤ C_γ * γ ^ n` for every `γ > 1`, and `k(L) / log₂ L → ∞`. -/
theorem schlickewei_actual_divergent_orbit_superlog_zero_runs
    (hSch : SchlickeweiSAdicSubspaceProp)
    {x₀ : ℕ} (hx₀_pos : 1 ≤ x₀) (hx₀_odd : x₀ % 2 = 1)
    (hdiv : Filter.Tendsto (fun t : ℕ => iterShortcut t x₀) Filter.atTop Filter.atTop) :
    (∀ γ : ℝ, 1 < γ → ∃ C_γ : ℝ, 0 ≤ C_γ ∧ ∀ n : ℕ, orbitLogAlt x₀ n ≤ C_γ * γ ^ n) ∧
    (∀ K : ℝ, ∃ L₀ : ℝ, 1 ≤ L₀ ∧
      ∀ (L : ℝ) (M d : ℕ), L₀ ≤ L → d = Nat.ceil (max 0 K) + 1 →
        L ≤ (valleyTime x₀ (M * d) : ℝ) + (orbitRunU x₀ (M * d) : ℝ) →
        K * (Real.log L / Real.log 2) ≤ ((M * d : ℕ) : ℝ)) := by
  let A : ℕ → ℝ := fun n => orbitLogAlt x₀ n
  let u : ℕ → ℝ := fun n => (orbitRunU x₀ n : ℝ)
  let r : ℕ → ℝ := fun n => (orbitRunR x₀ n : ℝ)
  let S : ℕ → ℝ := fun n => (valleyTime x₀ n : ℝ) + u n
  let δ : ℕ → ℝ := fun n =>
    A (n + 1) - A n - (Real.log 3 / Real.log 2 - 1) * u n + r n
  have hS0 : 0 ≤ S 0 := by dsimp only [S, u]; positivity
  have hstepS : ∀ j : ℕ, S (j + 1) = S j + r j + u (j + 1) := by
    intro j; dsimp only [S, u, r, valleyTime, orbitRunU, orbitRunR]; push_cast; ring
  have hsub_block : ∀ d : ℕ, 1 ≤ d → ∃ C_d : ℝ, 0 ≤ C_d ∧
      ∀ m : ℕ, (19 / 20 : ℝ) * (u (m * d) + ∑ i ∈ Finset.range d, (r (m * d + i) + u (m * d + i + 1))) ≤
        A (m * d) + (1 / 20 : ℝ) * A ((m + 1) * d) + C_d := by
    intro d hd
    obtain ⟨hne, hnz⟩ := blockCoeffs_props d hd
    obtain ⟨C_raw, hC_pos, hdisj⟩ := schlickewei_discharges_ordered_slack_system
      hSch (blockCoeffs d) 0 2 (1 / 20) hne hnz (by norm_num) (by norm_num)
    obtain ⟨T_cut, hT_cut⟩ := Filter.eventually_atTop.mp
      (Filter.tendsto_atTop.mp hdiv (Nat.ceil C_raw + 1))
    let C_tail : ℝ := max 0 (Real.log C_raw / Real.log 2)
    let lhs_of : ℕ → ℝ := fun m =>
      (19 / 20 : ℝ) * (u (m * d) + ∑ i ∈ Finset.range d, (r (m * d + i) + u (m * d + i + 1)))
    let C_fin : ℝ := (Finset.range T_cut).fold max C_tail lhs_of
    have hfold_ge_tail : C_tail ≤ C_fin := by
      have hgen : ∀ (s : Finset ℕ), C_tail ≤ s.fold max C_tail lhs_of := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => rw [Finset.fold_cons]; exact le_trans ih (le_max_right _ _)
      exact hgen (Finset.range T_cut)
    have hfold_ge_mem : ∀ m ∈ Finset.range T_cut, lhs_of m ≤ C_fin := by
      intro m hm
      have hgen : ∀ (s : Finset ℕ), m ∈ s → lhs_of m ≤ s.fold max C_tail lhs_of := by
        intro s
        induction s using Finset.cons_induction with
        | empty => intro h; simp at h
        | cons a s ha ih =>
            intro h
            rw [Finset.fold_cons]
            rcases Finset.mem_cons.mp h with rfl | hs
            · exact le_max_left _ _
            · exact le_trans (ih hs) (le_max_right _ _)
      exact hgen (Finset.range T_cut) hm
    refine ⟨C_fin, le_trans (le_max_left _ _) hfold_ge_tail, fun m => ?_⟩
    by_cases hm : m < T_cut
    · have h1 := hfold_ge_mem m (Finset.mem_range.mpr hm)
      have hA1 : 0 ≤ A (m * d) := (valley_log_altitude_drift_bounds hx₀_pos hx₀_odd (m * d)).1
      have hA2 : 0 ≤ A ((m + 1) * d) :=
        (valley_log_altitude_drift_bounds hx₀_pos hx₀_odd ((m + 1) * d)).1
      dsimp only [lhs_of] at h1; linarith
    · push Not at hm
      have htm : T_cut ≤ valleyTime x₀ ((m + 1) * d) := by
        have h2 := (valleyState_spec hx₀_pos hx₀_odd ((m + 1) * d)).2.2.2.1
        have hmul : (m + 1) ≤ (m + 1) * d := Nat.le_mul_of_pos_right _ hd
        omega
      have hval_ge : Nat.ceil C_raw + 1 ≤ valleyState x₀ ((m + 1) * d) := by
        have hhit := (valleyState_spec hx₀_pos hx₀_odd ((m + 1) * d)).2.2.1
        rw [← hhit]; exact hT_cut _ htm
      have hgt : C_raw < ((valleyState x₀ ((m + 1) * d) + 1 : ℕ) : ℝ) := by
        have h1 : C_raw ≤ (Nat.ceil C_raw : ℝ) := Nat.le_ceil C_raw
        have h2 : (Nat.ceil C_raw : ℝ) < ((valleyState x₀ ((m + 1) * d) + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil C_raw < valleyState x₀ ((m + 1) * d) + 1)
        linarith
      have hbd := block_sub_bound_of_schlickewei_disjunct2 hx₀_pos hx₀_odd hC_pos hgt hdisj hd
      exact le_trans hbd (by linarith [hfold_ge_tail])
  have hmain := schlickewei_discharges_hblock_and_superlog_zero_runs
    A S u r δ
    (valley_log_altitude_drift_bounds hx₀_pos hx₀_odd 0).1
    hS0
    (fun j => (valley_log_altitude_drift_bounds hx₀_pos hx₀_odd j).1)
    (fun j => Nat.cast_nonneg _)
    (fun j => (valley_log_altitude_drift_bounds hx₀_pos hx₀_odd j).2.1)
    (fun j => Nat.cast_nonneg _)
    (fun j => le_of_lt (valley_log_altitude_drift_bounds hx₀_pos hx₀_odd j).2.2.2.2)
    (fun j => (valley_log_altitude_drift_bounds hx₀_pos hx₀_odd j).2.2.1)
    hstepS
    hsub_block
  exact hmain.2

/-! ## 3. Pillar 2: Actual Strict-Ballot Discharge & `#596` Collatz Reduction -/

/-- **Pillar 2a (Exact Wu-Tube Strict-Ballot Super-Logarithmic Zero-Runs):**
On any strict-ballot prefix satisfying `orbitLogAlt x₀ 0 ≤ (L : ℝ) ^ (1 / 2 : ℝ)` (in particular
any `#596` Wu-horizon orbit `3 * x₀ ≤ C₉ * (L + 1)^10` for large `L`), textbook Schlickewei (1977)
forces `K * (log L / log 2) ≤ M * d`. -/
theorem schlickewei_strict_ballot_superlog_zero_runs_of_log_alt_cap
    (hSch : SchlickeweiSAdicSubspaceProp) (K : ℝ) :
    ∃ (X₁ : ℕ) (L₀ : ℝ), 1 ≤ X₁ ∧ 1 ≤ L₀ ∧
      ∀ (x₀ L M d : ℕ), X₁ ≤ x₀ → x₀ % 2 = 1 → L₀ ≤ (L : ℝ) →
        d = Nat.ceil (max 0 (4 * K)) + 1 →
        Real.log ((x₀ + 1 : ℕ) : ℝ) / Real.log 2 ≤ (L : ℝ) ^ (1 / 2 : ℝ) →
        IsStrictBallotWord L (fun k => (iterShortcut k x₀ % 2 == 1)) →
        valleyTime x₀ (M * d) ≤ L →
        (L : ℝ) ≤ (valleyTime x₀ (M * d) : ℝ) + (orbitRunU x₀ (M * d) : ℝ) →
        K * (Real.log (L : ℝ) / Real.log 2) ≤ ((M * d : ℕ) : ℝ) := by
  let d_fix : ℕ := Nat.ceil (max 0 (4 * K)) + 1
  have hd_ge1 : 1 ≤ d_fix := by omega
  obtain ⟨hne, hnz⟩ := blockCoeffs_props d_fix hd_ge1
  obtain ⟨C_raw, hC_pos, hdisj⟩ := schlickewei_discharges_ordered_slack_system
    hSch (blockCoeffs d_fix) 0 2 (1 / 20) hne hnz (by norm_num) (by norm_num)
  let C_tail : ℝ := max 0 (Real.log C_raw / Real.log 2)
  let C' : ℝ := 2 * C_tail + 2 * (d_fix : ℝ)
  let X₁ : ℕ := Nat.ceil C_raw + 1
  -- Pick L₀ so that for all L ≥ L₀, (1 + C') * 2 * sqrt(L) ≤ L^(3/4) and (3/4)*log2(L) - log2(2*(1+C')) ≥ (1/2)*log2(L).
  set B_const : ℝ := 2 * (1 + C')
  have hB_pos : 0 < B_const := by positivity
  set L₀ : ℝ := max 4 (B_const ^ (4 : ℕ))
  refine ⟨X₁, L₀, by omega, by linarith [le_max_left (4 : ℝ) (B_const ^ (4 : ℕ))], ?_⟩
  intro x₀ L M d hx₀_ge hx₀_odd hL_ge hd_eq hA0_cap hballot htm_le hL_le
  have hx₀_pos : 1 ≤ x₀ := by omega
  subst hd_eq
  let A_t : ℕ → ℝ := fun n => orbitLogAlt x₀ n
  let u_t : ℕ → ℝ := fun n => (orbitRunU x₀ n : ℝ)
  let r_t : ℕ → ℝ := fun n => (orbitRunR x₀ n : ℝ)
  let S_t : ℕ → ℝ := fun n => (valleyTime x₀ n : ℝ) + u_t n
  have hA_nn : ∀ n : ℕ, 0 ≤ A_t n := fun n => (valley_log_altitude_drift_bounds hx₀_pos hx₀_odd n).1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hstep_AB : ∀ m : ℕ, m < M →
      A_t ((m + 1) * d_fix) ≤ 2 * A_t (m * d_fix) + C' ∧
      S_t ((m + 1) * d_fix) ≤ S_t (m * d_fix) + 2 * A_t (m * d_fix) + C' := by
    intro m hm
    have htm_m : valleyTime x₀ ((m + 1) * d_fix) ≤ L := by
      have hmono : ∀ a b : ℕ, a ≤ b → valleyTime x₀ a ≤ valleyTime x₀ b := fun a b hab => by
        induction hab with
        | refl => exact le_rfl
        | step _ ih => change valleyTime x₀ _ ≤ valleyTime x₀ _ + _ + _; omega
      exact le_trans (hmono _ _ (Nat.mul_le_mul_right d_fix (by omega))) htm_le
    have hge_x0 := strict_ballot_valleyState_ge_seed hx₀_pos hx₀_odd hballot htm_m
    have hgt : C_raw < ((valleyState x₀ ((m + 1) * d_fix) + 1 : ℕ) : ℝ) := by
      have h1 : C_raw ≤ (Nat.ceil C_raw : ℝ) := Nat.le_ceil C_raw
      have h2 : (Nat.ceil C_raw : ℝ) < ((valleyState x₀ ((m + 1) * d_fix) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil C_raw < valleyState x₀ ((m + 1) * d_fix) + 1)
      linarith
    have hbm := block_sub_bound_of_schlickewei_disjunct2 hx₀_pos hx₀_odd hC_pos hgt hdisj hd_ge1
    have hAtel : A_t ((m + 1) * d_fix) - A_t (m * d_fix) ≤
        (Real.log 3 / Real.log 2 - 1) * (∑ i ∈ Finset.range d_fix, u_t (m * d_fix + i)) + (d_fix : ℝ) := by
      have htel : ∀ k : ℕ, A_t (m * d_fix + k) - A_t (m * d_fix) ≤
          (Real.log 3 / Real.log 2 - 1) * (∑ i ∈ Finset.range k, u_t (m * d_fix + i)) + (k : ℝ) := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
            have hd := valley_log_altitude_drift_bounds hx₀_pos hx₀_odd (m * d_fix + k)
            rw [show m * d_fix + (k + 1) = (m * d_fix + k) + 1 by omega, Finset.sum_range_succ]
            have hrnn : (0 : ℝ) ≤ r_t (m * d_fix + k) := Nat.cast_nonneg _
            push_cast; dsimp only [A_t, u_t, r_t] at ihk ⊢; linarith [hd.2.2.1, hd.2.2.2.2]
      simpa [show (m + 1) * d_fix = m * d_fix + d_fix by ring] using htel d_fix
    have hStel : S_t ((m + 1) * d_fix) - S_t (m * d_fix) =
        ∑ i ∈ Finset.range d_fix, (r_t (m * d_fix + i) + u_t (m * d_fix + i + 1)) := by
      have htel : ∀ k : ℕ, S_t (m * d_fix + k) - S_t (m * d_fix) =
          ∑ i ∈ Finset.range k, (r_t (m * d_fix + i) + u_t (m * d_fix + i + 1)) := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
            rw [show m * d_fix + (k + 1) = (m * d_fix + k) + 1 by omega, Finset.sum_range_succ]
            dsimp only [S_t, u_t, r_t, valleyTime, orbitRunU, orbitRunR] at ihk ⊢
            push_cast; linarith
      simpa [show (m + 1) * d_fix = m * d_fix + d_fix by ring] using htel d_fix
    have hsum_u : ∑ i ∈ Finset.range d_fix, u_t (m * d_fix + i) ≤
        u_t (m * d_fix) + ∑ i ∈ Finset.range d_fix, (r_t (m * d_fix + i) + u_t (m * d_fix + i + 1)) := by
      cases hd' : d_fix with
      | zero => omega
      | succ d' =>
          have hsh : ∑ i ∈ Finset.range (d' + 1), u_t (m * (d' + 1) + i) =
              u_t (m * (d' + 1)) + ∑ i ∈ Finset.range d', u_t (m * (d' + 1) + i + 1) := by
            rw [Finset.sum_range_succ', add_zero, add_comm]; simp only [add_assoc]
          have ht : ∑ i ∈ Finset.range d', u_t (m * (d' + 1) + i + 1) ≤
              ∑ i ∈ Finset.range (d' + 1), (r_t (m * (d' + 1) + i) + u_t (m * (d' + 1) + i + 1)) := by
            rw [Finset.sum_range_succ]
            have h1 := Finset.sum_le_sum (s := Finset.range d') fun i _ =>
              (by linarith [show (0 : ℝ) ≤ r_t (m * (d' + 1) + i) from Nat.cast_nonneg _] :
                u_t (m * (d' + 1) + i + 1) ≤ r_t (m * (d' + 1) + i) + u_t (m * (d' + 1) + i + 1))
            linarith [show (0 : ℝ) ≤ r_t (m * (d' + 1) + d') from Nat.cast_nonneg _,
                      show (0 : ℝ) ≤ u_t (m * (d' + 1) + d' + 1) from Nat.cast_nonneg _]
          linarith
    have hβ_lt : Real.log 3 / Real.log 2 - 1 < 6 / 10 := by
      have hlg := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ (5 : ℕ) < (2 : ℝ) ^ (8 : ℕ))
      rw [Real.log_pow, Real.log_pow] at hlg; norm_num at hlg
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hlog2_pos]; linarith
    have hβ_pos : 0 < Real.log 3 / Real.log 2 - 1 := by
      have hlg := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) < 3)
      rw [sub_pos, one_lt_div hlog2_pos]; exact hlg
    dsimp only [A_t, u_t, r_t, S_t, C', C_tail] at hAtel hStel hsum_u hbm ⊢
    have hsu_nn : 0 ≤ ∑ i ∈ Finset.range d_fix, (orbitRunU x₀ (m * d_fix + i) : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hsru_nn : 0 ≤ ∑ i ∈ Finset.range d_fix,
        ((orbitRunR x₀ (m * d_fix + i) : ℝ) + (orbitRunU x₀ (m * d_fix + i + 1) : ℝ)) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hA_d : orbitLogAlt x₀ ((m + 1) * d_fix) - orbitLogAlt x₀ (m * d_fix) ≤
        (6 / 10 : ℝ) * ((orbitRunU x₀ (m * d_fix) : ℝ) + ∑ i ∈ Finset.range d_fix,
          ((orbitRunR x₀ (m * d_fix + i) : ℝ) + (orbitRunU x₀ (m * d_fix + i + 1) : ℝ))) +
        (d_fix : ℝ) := by
      have h1 : (Real.log 3 / Real.log 2 - 1) * ∑ i ∈ Finset.range d_fix, (orbitRunU x₀ (m * d_fix + i) : ℝ) ≤
          (6 / 10 : ℝ) * ((orbitRunU x₀ (m * d_fix) : ℝ) + ∑ i ∈ Finset.range d_fix,
            ((orbitRunR x₀ (m * d_fix + i) : ℝ) + (orbitRunU x₀ (m * d_fix + i + 1) : ℝ))) :=
        le_trans (mul_le_mul_of_nonneg_right hβ_lt.le hsu_nn)
          (mul_le_mul_of_nonneg_left hsum_u (by norm_num))
      linarith
    have hA_le : orbitLogAlt x₀ ((m + 1) * d_fix) ≤
        2 * orbitLogAlt x₀ (m * d_fix) + (2 * max 0 (Real.log C_raw / Real.log 2) + 2 * (d_fix : ℝ)) := by
      have htot_nn : 0 ≤ (orbitRunU x₀ (m * d_fix) : ℝ) + ∑ i ∈ Finset.range d_fix,
          ((orbitRunR x₀ (m * d_fix + i) : ℝ) + (orbitRunU x₀ (m * d_fix + i + 1) : ℝ)) := by
        linarith [hsru_nn, show (0 : ℝ) ≤ (orbitRunU x₀ (m * d_fix) : ℝ) from Nat.cast_nonneg _]
      have hX_le : (6 / 10 : ℝ) * ((orbitRunU x₀ (m * d_fix) : ℝ) + ∑ i ∈ Finset.range d_fix,
          ((orbitRunR x₀ (m * d_fix + i) : ℝ) + (orbitRunU x₀ (m * d_fix + i + 1) : ℝ))) ≤
          orbitLogAlt x₀ (m * d_fix) + (1 / 20 : ℝ) * orbitLogAlt x₀ ((m + 1) * d_fix) +
            max 0 (Real.log C_raw / Real.log 2) := by
        linarith [hbm, htot_nn]
      linarith [hA_d, hX_le, hA_nn (m * d_fix), hA_nn ((m + 1) * d_fix),
                show (0 : ℝ) ≤ max 0 (Real.log C_raw / Real.log 2) from le_max_left _ _,
                show (0 : ℝ) ≤ (d_fix : ℝ) from Nat.cast_nonneg _]
    refine ⟨hA_le, ?_⟩
    linarith [hA_le, hStel, hbm, hA_nn (m * d_fix),
              show (0 : ℝ) ≤ (orbitRunU x₀ (m * d_fix) : ℝ) from Nat.cast_nonneg _,
              show (0 : ℝ) ≤ max 0 (Real.log C_raw / Real.log 2) from le_max_left _ _,
              show (0 : ℝ) ≤ (d_fix : ℝ) from Nat.cast_nonneg _]
  have hS_bound : S_t (M * d_fix) ≤ (A_t 0 + C') * (2 : ℝ) ^ (M + 1) := by
    have hA_mul : ∀ k : ℕ, k ≤ M → A_t (k * d_fix) + C' ≤ (A_t 0 + C') * (2 : ℝ) ^ k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ihk =>
          rw [pow_succ]; linarith [(hstep_AB k (by omega)).1, ihk (by omega)]
    have hS_ind : ∀ m : ℕ, m ≤ M → S_t (m * d_fix) ≤ (A_t 0 + C') * (2 : ℝ) ^ (m + 1) := by
      intro m hm
      induction m with
      | zero =>
          simp only [zero_mul, S_t, valleyTime, Nat.cast_zero, zero_add, pow_one]
          linarith [(valley_log_altitude_drift_bounds hx₀_pos hx₀_odd 0).2.1, show 0 ≤ C' by positivity]
      | succ m ihm =>
          have h1 := (hstep_AB m (by omega)).2
          have h2 := hA_mul m (by omega)
          have h3 := ihm (by omega)
          have hp : (2 : ℝ) ^ (m + 1 + 1) = (2 : ℝ) ^ (m + 1) + 2 * (2 : ℝ) ^ m := by
            rw [pow_succ, pow_succ]; ring
          rw [hp]
          have hC'nn : 0 ≤ C' := by positivity
          nlinarith
    exact hS_ind M le_rfl
  have hL_ge4 : (4 : ℝ) ≤ (L : ℝ) := le_trans (le_max_left _ _) hL_ge
  have hL_geB : B_const ^ (4 : ℕ) ≤ (L : ℝ) := le_trans (le_max_right _ _) hL_ge
  have hsqrt_ge1 : (1 : ℝ) ≤ (L : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hAC_le : A_t 0 + C' ≤ (1 + C') * (L : ℝ) ^ (1 / 2 : ℝ) := by
    have hA0 : A_t 0 ≤ (L : ℝ) ^ (1 / 2 : ℝ) := hA0_cap
    have hC'nn : 0 ≤ C' := by positivity
    nlinarith
  have hB_le_L14 : B_const ≤ (L : ℝ) ^ (1 / 4 : ℝ) := by
    have hr := Real.rpow_le_rpow (by positivity) hL_geB (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hpow : (B_const ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = B_const := by
      rw [← Real.rpow_natCast B_const 4, ← Real.rpow_mul hB_pos.le]; norm_num
    rwa [hpow] at hr
  have hL_le_2M : (L : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ M := by
    have h1 : (L : ℝ) ≤ B_const * (L : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ M := by
      calc (L : ℝ) ≤ S_t (M * d_fix) := hL_le
        _ ≤ (A_t 0 + C') * (2 : ℝ) ^ (M + 1) := hS_bound
        _ ≤ ((1 + C') * (L : ℝ) ^ (1 / 2 : ℝ)) * (2 * (2 : ℝ) ^ M) := by
            rw [pow_succ']
            exact mul_le_mul_of_nonneg_right hAC_le (by positivity)
        _ = B_const * (L : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ M := by ring
    have h2 : B_const * (L : ℝ) ^ (1 / 2 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ) := by
      calc B_const * (L : ℝ) ^ (1 / 2 : ℝ)
          ≤ (L : ℝ) ^ (1 / 4 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hB_le_L14 (by positivity)
        _ = (L : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add (by linarith)]; norm_num
    have h3 : (L : ℝ) = (L : ℝ) ^ (1 / 4 : ℝ) * (L : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have hL34_pos : 0 < (L : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have h4 : (L : ℝ) ^ (1 / 4 : ℝ) * (L : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ M * (L : ℝ) ^ (3 / 4 : ℝ) := by
      have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ M)
      linarith
    exact le_of_mul_le_mul_right h4 hL34_pos
  have hlg := Real.log_le_log (by positivity) hL_le_2M
  rw [Real.log_rpow (by linarith), Real.log_pow] at hlg
  have hM_ge : (1 / 4 : ℝ) * (Real.log (L : ℝ) / Real.log 2) ≤ (M : ℝ) := by
    have := div_le_div_of_nonneg_right hlg hlog2_pos.le
    field_simp [ne_of_gt hlog2_pos] at this ⊢; linarith
  have hlogL_nn : 0 ≤ Real.log (L : ℝ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le
  have hd_ge_4K : 4 * K ≤ (d_fix : ℝ) := by
    have hceil : max 0 (4 * K) ≤ (Nat.ceil (max 0 (4 * K)) : ℝ) := Nat.le_ceil _
    have hd_r : (d_fix : ℝ) = (Nat.ceil (max 0 (4 * K)) : ℝ) + 1 := by exact_mod_cast rfl
    have hK_le : 4 * K ≤ max 0 (4 * K) := le_max_right _ _
    linarith [hceil, hd_r, hK_le]
  have hK_bound : K * (Real.log (L : ℝ) / Real.log 2) ≤
      (d_fix : ℝ) * ((1 / 4 : ℝ) * (Real.log (L : ℝ) / Real.log 2)) := by
    nlinarith
  have hcast_Md : ((M * d_fix : ℕ) : ℝ) = (M : ℝ) * (d_fix : ℝ) := Nat.cast_mul _ _
  rw [hcast_Md]
  nlinarith

/-- **Pillar 2b (`schlickewei_wu_horizon_superlog_zero_runs`):**
On any strict-ballot orbit of length `L ≥ L₀` inside Wu's band
`C₉ * L^10 < 3 * x₀ ≤ C₉ * (L + 1)^10`, `x₀ % 2 = 1`, `X₁ ≤ x₀`, and
`log₂ (x₀ + 1) ≤ L^(1/2)` hold automatically, so textbook Schlickewei (1977) forces
`K * (log L / log 2) ≤ M * d` with `d = ⌈max 0 (4 * K)⌉ + 1`. -/
theorem schlickewei_wu_horizon_superlog_zero_runs
    (hSch : SchlickeweiSAdicSubspaceProp) {C₉ : ℝ} (hC9 : 0 < C₉) (K : ℝ) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧
      ∀ (x₀ L M d : ℕ), L₀ ≤ L →
        C₉ * (L : ℝ) ^ (10 : ℕ) < 3 * (x₀ : ℝ) →
        3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
        d = Nat.ceil (max 0 (4 * K)) + 1 →
        IsStrictBallotWord L (fun k => (iterShortcut k x₀ % 2 == 1)) →
        valleyTime x₀ (M * d) ≤ L →
        (L : ℝ) ≤ (valleyTime x₀ (M * d) : ℝ) + (orbitRunU x₀ (M * d) : ℝ) →
        K * (Real.log (L : ℝ) / Real.log 2) ≤ ((M * d : ℕ) : ℝ) := by
  obtain ⟨X₁, L₁, hX₁, hL₁, hsb⟩ := schlickewei_strict_ballot_superlog_zero_runs_of_log_alt_cap hSch K
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set A_c : ℝ := C₉ * (2 : ℝ) ^ (10 : ℕ) + 1
  have hAc_pos : 0 < A_c := by positivity
  set M_cap : ℝ := (Real.log A_c + 40) / Real.log 2
  refine ⟨max 1 (max (Nat.ceil L₁) (max (Nat.ceil (3 * (X₁ : ℝ) / C₉) + 1)
    (Nat.ceil (max 1 M_cap ^ (4 : ℕ)) + 1))), le_max_left _ _, ?_⟩
  intro x₀ L M d hL_ge hwu_lo hwu_hi hd_eq hballot htm_le hL_le
  have hL_ge1 : 1 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL_ge_L1 : L₁ ≤ (L : ℝ) :=
    le_trans (Nat.le_ceil L₁) (by exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL_ge))
  have hx₀_ge : X₁ ≤ x₀ := by
    have hL_big : Nat.ceil (3 * (X₁ : ℝ) / C₉) + 1 ≤ L :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL_ge))
    have h1 : 3 * (X₁ : ℝ) / C₉ ≤ (L : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil (3 * (X₁ : ℝ) / C₉) ≤ L))
    have h2 : (L : ℝ) ≤ (L : ℝ) ^ (10 : ℕ) := by
      have hLr : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge1
      simpa using pow_le_pow_right₀ hLr (by decide : 1 ≤ 10)
    have h3 : 3 * (X₁ : ℝ) ≤ C₉ * (L : ℝ) ^ (10 : ℕ) := by
      have := (div_le_iff₀ hC9).mp (le_trans h1 h2); linarith
    exact_mod_cast (by linarith : (X₁ : ℝ) ≤ (x₀ : ℝ))
  have hx₀_odd : x₀ % 2 = 1 := by
    have hb1 := hballot 1 (by omega) hL_ge1
    have hlt : 2 < 3 ^ onesTotal 1 (fun k => (iterShortcut k x₀ % 2 == 1)) := by simpa using hb1
    have hm1 : 1 ≤ onesTotal 1 (fun k => (iterShortcut k x₀ % 2 == 1)) := by
      by_contra h0; have : onesTotal 1 (fun k => (iterShortcut k x₀ % 2 == 1)) = 0 := by omega
      rw [this, pow_zero] at hlt; omega
    have hmod : (iterShortcut 0 x₀ % 2 == 1) = true := by
      by_contra hf
      have hne1 : iterShortcut 0 x₀ % 2 ≠ 1 := by simpa using hf
      have h0 : iterShortcut 0 x₀ % 2 = 0 := by omega
      have : onesTotal 1 (fun k => (iterShortcut k x₀ % 2 == 1)) = 0 := by
        simp [onesTotal, h0]
      omega
    simpa [iterShortcut] using hmod
  have hlog_cap : Real.log ((x₀ + 1 : ℕ) : ℝ) / Real.log 2 ≤ (L : ℝ) ^ (1 / 2 : ℝ) := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_ge1
    have hL_ge1r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge1
    have hxp1_le : ((x₀ + 1 : ℕ) : ℝ) ≤ A_c * (L : ℝ) ^ (10 : ℕ) := by
      have hL1_le : ((L + 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (by omega : L + 1 ≤ 2 * L)
      have hpow : ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) ≤ (2 : ℝ) ^ (10 : ℕ) * (L : ℝ) ^ (10 : ℕ) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hL1_le 10
      have hmul := mul_le_mul_of_nonneg_left hpow hC9.le
      have h1L : (1 : ℝ) ≤ (L : ℝ) ^ (10 : ℕ) := one_le_pow₀ hL_ge1r
      push_cast; dsimp only [A_c]; linarith
    have hlog_L : Real.log (L : ℝ) ≤ 4 * (L : ℝ) ^ (1 / 4 : ℝ) := by
      have hpos := Real.rpow_pos_of_pos hL_pos (1 / 4 : ℝ)
      have h := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_rpow hL_pos] at h; linarith
    have hlog_ub : Real.log ((x₀ + 1 : ℕ) : ℝ) / Real.log 2 ≤ M_cap * (L : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hxp1_le
      rw [Real.log_mul (ne_of_gt hAc_pos) (by positivity), Real.log_pow] at h1
      have hL14_ge1 : (1 : ℝ) ≤ (L : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hL_ge1r (by norm_num)
      have hlogAc_nn : 0 ≤ Real.log A_c := Real.log_nonneg (by dsimp only [A_c]; linarith)
      have h2 : Real.log A_c + 10 * Real.log (L : ℝ) ≤ (Real.log A_c + 40) * (L : ℝ) ^ (1 / 4 : ℝ) := by
        nlinarith
      rw [div_le_iff₀ hlog2_pos]
      have hMc : M_cap * (L : ℝ) ^ (1 / 4 : ℝ) * Real.log 2 =
          (Real.log A_c + 40) * (L : ℝ) ^ (1 / 4 : ℝ) := by
        dsimp only [M_cap]; field_simp [ne_of_gt hlog2_pos]
      have h1' : Real.log ((x₀ + 1 : ℕ) : ℝ) ≤ Real.log A_c + 10 * Real.log (L : ℝ) := by
        simpa using h1
      linarith [h1', h2, hMc]
    have hL_Mcap : max 1 M_cap ^ (4 : ℕ) ≤ (L : ℝ) := by
      have hnat : Nat.ceil (max 1 M_cap ^ (4 : ℕ)) ≤ L := by
        have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL_ge))
        omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hnat)
    have hMc_le : M_cap ≤ (L : ℝ) ^ (1 / 4 : ℝ) := by
      have hmax_pos : 0 < max 1 M_cap := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hr := Real.rpow_le_rpow (by positivity) hL_Mcap (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have hpow : (max 1 M_cap ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = max 1 M_cap := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hmax_pos.le]; norm_num
      rw [hpow] at hr
      exact le_trans (le_max_right _ _) hr
    calc Real.log ((x₀ + 1 : ℕ) : ℝ) / Real.log 2
        ≤ M_cap * (L : ℝ) ^ (1 / 4 : ℝ) := hlog_ub
      _ ≤ (L : ℝ) ^ (1 / 4 : ℝ) * (L : ℝ) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hMc_le (by positivity)
      _ = (L : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
  exact hsb x₀ L M d hx₀_ge hx₀_odd hL_ge_L1 hd_eq hlog_cap hballot htm_le hL_le

/-! ## 4. Principal Declaration (`#599`) -/

/-- **Principal Declaration (`#599`):** Constructive `iterShortcut` run-pair extraction with
exact `0 < δ_n < 1` drift and strict-ballot monotonicity, `0`-axiom `r_i ∈ {1, 2}` atomic
`{2, 3}`-unit compression (`K = 0`), universal `Side B` bi-radix Krasikov-Lagarias
supercritical-word & `1^{S-1} 0` fugacity barrier, and textbook Schlickewei (1977) end-to-end
discharge onto actual divergent and Wu-band strict-ballot Collatz orbits. -/
theorem actual_orbit_schlickewei_superlog_zero_runs_and_krasikov_barrier_core :
    (∀ {x : ℕ}, 1 ≤ x → x % 2 = 1 →
      let u := runPairU x
      let q := runPairQ x
      let r := runPairR x
      let x' := runPairNext x
      1 ≤ u ∧ 1 ≤ q ∧ q % 2 = 1 ∧ x + 1 = 2 ^ u * q ∧
      1 ≤ r ∧ 1 ≤ x' ∧ x' % 2 = 1 ∧ 3 ^ u * q - 1 = 2 ^ r * x' ∧
      iterShortcut (u + r) x = x' ∧
      (2 : ℤ) ^ (r + runPairU x') * (runPairQ x' : ℤ) - (3 : ℤ) ^ u * (q : ℤ) =
        (2 : ℤ) ^ r - 1) ∧
    (∀ (c : ℤ) (u r : ℕ → ℕ) (d : ℕ), c ≠ 0 → 1 ≤ d →
      (∀ i < d, 1 ≤ r i) → (∀ i ≤ d, 1 ≤ u i) →
      let U : ℕ → ℕ := fun m => ∑ i ∈ Finset.range m, u i
      let T : ℕ → ℕ := fun m => ∑ i ∈ Finset.range m, (r i + u (i + 1))
      (compressRunPairTerms c u r d).length =
        d + ((Finset.range d).filter (fun i => 3 ≤ r i)).card ∧
      unitSum (compressRunPairTerms c u r d) =
        c * ∑ i ∈ Finset.range d,
          (3 : ℤ) ^ (U d - U (i + 1)) * (2 : ℤ) ^ T i * ((2 : ℤ) ^ r i - 1) ∧
      IsOrderedSlack 0 (T d) (compressRunPairTerms c u r d)) ∧
    (∀ (S : ℕ) (w : ℕ → Bool), 1 ≤ S → 2 ^ S < 3 ^ onesTotal S w →
      ∀ (J K : ℕ) (α : ℝ), 0 < α →
      let m := onesTotal S w
      let D := 3 ^ m - 2 ^ S
      Nat.Coprime D (2 ^ J) ∧ Nat.Coprime D (3 ^ K) ∧
      (∃ x₂ : ZMod (2 ^ J), (D : ZMod (2 ^ J)) * x₂ + (wordC S w : ZMod (2 ^ J)) = 0) ∧
      (∃ x₃ : ZMod (3 ^ K), (D : ZMod (3 ^ K)) * x₃ + (wordC S w : ZMod (3 ^ K)) = 0) ∧
      1 < ((3 : ℝ) ^ m / (2 : ℝ) ^ S) ^ (α / (S : ℝ))) ∧
    (∀ (α lam : ℝ), 0 < α → 0 < lam →
      ∃ S₀ : ℕ, 2 ≤ S₀ ∧ ∀ S : ℕ, S₀ ≤ S →
        1 < (2 : ℝ) ^ (-α) * ((3 / 2 : ℝ) ^ α) ^ (S - 1) * lam) ∧
    (SchlickeweiSAdicSubspaceProp →
      (∀ {x₀ : ℕ}, 1 ≤ x₀ → x₀ % 2 = 1 →
        Filter.Tendsto (fun t : ℕ => iterShortcut t x₀) Filter.atTop Filter.atTop →
        (∀ γ : ℝ, 1 < γ → ∃ C_γ : ℝ, 0 ≤ C_γ ∧ ∀ n : ℕ, orbitLogAlt x₀ n ≤ C_γ * γ ^ n) ∧
        (∀ K : ℝ, ∃ L₀ : ℝ, 1 ≤ L₀ ∧
          ∀ (L : ℝ) (M d : ℕ), L₀ ≤ L → d = Nat.ceil (max 0 K) + 1 →
            L ≤ (valleyTime x₀ (M * d) : ℝ) + (orbitRunU x₀ (M * d) : ℝ) →
            K * (Real.log L / Real.log 2) ≤ ((M * d : ℕ) : ℝ))) ∧
      (∀ {C₉ : ℝ}, 0 < C₉ → ∀ K : ℝ, ∃ L₀ : ℕ, 1 ≤ L₀ ∧
        ∀ (x₀ L M d : ℕ), L₀ ≤ L →
          C₉ * (L : ℝ) ^ (10 : ℕ) < 3 * (x₀ : ℝ) →
          3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
          d = Nat.ceil (max 0 (4 * K)) + 1 →
          IsStrictBallotWord L (fun k => (iterShortcut k x₀ % 2 == 1)) →
          valleyTime x₀ (M * d) ≤ L →
          (L : ℝ) ≤ (valleyTime x₀ (M * d) : ℝ) + (orbitRunU x₀ (M * d) : ℝ) →
          K * (Real.log (L : ℝ) / Real.log 2) ≤ ((M * d : ℕ) : ℝ))) :=
  ⟨fun hx hp => runPair_step_spec hx hp,
   fun c u r d hc hd hr hu =>
     ⟨(compressRunPairTerms_length_eq c u r d hr).1,
      compressRunPairTerms_unitSum_eq c u r d,
      compressRunPairTerms_isOrderedSlack_zero hc hd hr hu⟩,
   fun S w hS hsup J K α hα =>
     let h := supercritical_word_bi_radix_cycle_and_mellin_mean_gt_one S w hS hsup J K α hα
     ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩,
   single_zero_run_fugacity_blowup,
   fun hSch =>
     ⟨fun hx hp hdiv => schlickewei_actual_divergent_orbit_superlog_zero_runs hSch hx hp hdiv,
      fun hC9 K => schlickewei_wu_horizon_superlog_zero_runs hSch hC9 K⟩⟩

end

end CollatzAnalytic.ActualOrbitSchlickeweiAndKrasikovBarrierCore

/- APAF Bioinformatics | ActualOrbitSchlickeweiAndKrasikovBarrierCore.lean | Approved | 2026-12-19 -/
