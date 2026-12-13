/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.DyadicKirchhoffShellTelescopingAndAlphaOneBase
import CollatzAnalytic.TailRecordSideRootAntiStarvationCore
import CollatzAnalytic.UnconditionalTailRecordAndTrapFreeCesaroCascadeCore

/-!
# Post-Record Top-Trit Zero-Drift Budget & `Tao 2019 + Wu κ = 9` Closure (`Track 53C` Part 2)

Connects the dyadic Kirchhoff linear divergence theorem (`DyadicKirchhoffShellTelescopingAndAlphaOneBase`)
to the post-record trap-free Cesàro cascade (`UnconditionalTailRecordAndTrapFreeCesaroCascadeCore`):

1. **`post_record_sideRoot_kirchhoff_eligible`:** Every post-record side-branch root
   `w = orbitLiveSideRoot u t` (`t ≥ N_rec + 1`) satisfies `3 ≤ w`, `w % 2 = 1`, `w % 3 ≠ 0`,
   and non-periodicity `∀ k ≥ 1, iterShortcut k w ≠ w`.
2. **`PostRecordOddTopTritZeroDriftBudget` & `post_record_top_trit_zero_drift_implies_trap_free_cesaro`:**
   Reduces `PostRecordTrapFreeCesaroValleyLogDensity` cleanly to `∑_{j < J} ∑ oddTopTritFluc ≥ -J / w`.
3. **`tao_2019_plus_top_trit_zero_drift_drives_wu_baker_cascade`:** Chains `TaoAlmostAllArbitrarilySmall`
   with `PostRecordOddTopTritZeroDriftBudget` to drive the coupled `Wu κ = 9` Baker horizon and
   side-root anti-starvation cascade on every `UnboundedOrbit`.
-/

namespace CollatzAnalytic.PostRecordTopTritEquidistributionTaoClosureCore

open scoped BigOperators Classical
open Real Filter
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.TriadicSyracuseSpineAndMultigenTreeCore
open CollatzAnalytic.ForwardInvariantBoundaryAntichainCore
open CollatzAnalytic.TailRecordSideRootAntiStarvationCore
open CollatzAnalytic.ValleyOnlyHarmonicEquivalenceAndInfiniteProductCore
open CollatzAnalytic.DualRemainderInfiniteProductAndCesaroValleyCore
open CollatzAnalytic.UnconditionalTailRecordAndTrapFreeCesaroCascadeCore
open CollatzAnalytic.ModNineKirchhoffHarmonicFluxAndZeroDriftCore
open CollatzAnalytic.DyadicKirchhoffShellTelescopingAndAlphaOneBase
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
open CollatzAnalytic.SyracuseAntichainPowerDecayRefutationCore
open CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore

/-! ## 1. Post-Record Side-Root Eligibility & Top-Trit Zero-Drift Reduction -/

private lemma prt_syrStepNat_one : syrStepNat 1 = 1 := by
  obtain ⟨hmul, _, hodd⟩ := fiba_syrStepNat_spec (show 1 ≤ 1 by decide)
  change 2 ^ padicValNat 2 4 * syrStepNat 1 = 4 at hmul
  rcases Nat.lt_trichotomy (padicValNat 2 4) 2 with hlt | heq | hgt
  · have : padicValNat 2 4 = 0 ∨ padicValNat 2 4 = 1 := by omega
    rcases this with h | h <;> rw [h] at hmul <;> omega
  · rw [heq] at hmul; omega
  · have : 2 ^ 3 ≤ 2 ^ padicValNat 2 4 := Nat.pow_le_pow_right (by decide) (by omega)
    have : 1 ≤ syrStepNat 1 := by omega
    nlinarith

/-- **Post-Record Side-Root Kirchhoff Eligibility (`Track 53C`):**
For every strict tail record `N_rec` and every `t ≥ N_rec + 1`, the live side-branch root
`w = orbitLiveSideRoot u t` satisfies `3 ≤ w`, `w % 2 = 1`, `w % 3 ≠ 0`, and non-periodicity
`∀ k ≥ 1, iterShortcut k w ≠ w`. -/
theorem post_record_sideRoot_kirchhoff_eligible
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N_rec : ℕ)
    (hrec : ∀ m : ℕ, N_rec < m → u N_rec + 2 ≤ u m)
    {t : ℕ} (ht : N_rec + 1 ≤ t) :
    let w := orbitLiveSideRoot u t
    3 ≤ w ∧ w % 2 = 1 ∧ w % 3 ≠ 0 ∧ (∀ k : ℕ, 1 ≤ k → iterShortcut k w ≠ w) := by
  intro w
  have hside := (nonperiodic_orbit_live_sideBranch_disjoint_trees hu).1 t (by omega)
  have hu3 : u t % 3 ≠ 0 := hside.1
  have hnp_u : ∀ s : ℕ, 1 ≤ s → iterShortcut s (u t) ≠ u t := hside.2.1
  have hw1 : 1 ≤ w := hside.2.2.1
  have hw_odd : w % 2 = 1 := hside.2.2.2.1
  have hw_cop3 : w % 3 ≠ 0 := hside.2.2.2.2.1
  have htr := (live_syracuseSpineBranch_nonperiodic_and_multigen_tree 1 (u t) (hu.1 t).1 (hu.1 t).2 hu3 hnp_u).2.1
  have hnp_w : ∀ k : ℕ, 1 ≤ k → iterShortcut k w ≠ w := by
    have hf0 := (htr (fun _ : Fin 1 => false)).2.2.2.1
    have hf1 := (htr (fun _ : Fin 1 => true)).2.2.2.1
    have hnd0 : multigenSyracuseNode (u t) (List.ofFn (fun _ : Fin 1 => false)) = triadicLiveChild false (u t) := by
      simp [List.ofFn_succ, multigenSyracuseNode]
    have hnd1 : multigenSyracuseNode (u t) (List.ofFn (fun _ : Fin 1 => true)) = triadicLiveChild true (u t) := by
      simp [List.ofFn_succ, multigenSyracuseNode]
    rw [hnd0] at hf0; rw [hnd1] at hf1
    dsimp [w, orbitLiveSideRoot]; split_ifs
    · exact hf1
    · exact hf0
  have hw_ne1 : w ≠ 1 := by
    intro h1
    have hs := orbitLiveSideRoot_syrStepNat_eq hu (t - 1)
    rw [show t - 1 + 1 = t by omega] at hs
    change syrStepNat w = u t at hs
    rw [h1, prt_syrStepNat_one] at hs
    have hge3 : u N_rec + 2 ≤ u t := hrec t (by omega)
    have hN1 : 1 ≤ u N_rec := (hu.1 N_rec).1
    omega
  exact ⟨by omega, hw_odd, hw_cop3, hnp_w⟩

/-- Dyadic post-record top-trit zero-drift fluctuation budget along live side-branch roots:
for every `t ≥ N_rec + 1` with `w = orbitLiveSideRoot u t`, eventually for large `X`,
`-((Nat.log 2 (X / w) : ℝ) / w) ≤ ∑_{j < Nat.log 2 (X / w)} ∑_{n ∈ oddInSet w (2^j * w)} oddTopTritFluc n`. -/
def PostRecordOddTopTritZeroDriftBudget : Prop :=
  ∀ (u : ℕ → ℕ) (_hu : IsNonperiodicSyracuseOrbit u) (N_rec : ℕ)
    (_hrec : ∀ m : ℕ, N_rec < m → u N_rec + 2 ≤ u m) (t : ℕ), N_rec + 1 ≤ t →
    let w := orbitLiveSideRoot u t
    ∃ X_drift : ℕ, ∀ X : ℕ, X_drift ≤ X →
      let J := Nat.log 2 (X / w);
      -((J : ℝ) / (w : ℝ)) ≤ ∑ j ∈ Finset.range J, ∑ n ∈ oddInSet w (2 ^ j * w), oddTopTritFluc n

/-- **Top-Trit Zero-Drift Implies Trap-Free Cesàro (`Track 53C`):**
Every post-record top-trit zero-drift budget implies `PostRecordTrapFreeCesaroValleyLogDensity`
with explicit universal constant `c₀ = 1 / (22 * Real.log 2) > 0`. -/
theorem post_record_top_trit_zero_drift_implies_trap_free_cesaro
    (hdrift : PostRecordOddTopTritZeroDriftBudget) :
    PostRecordTrapFreeCesaroValleyLogDensity := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold PostRecordOddTopTritZeroDriftBudget at hdrift
  refine ⟨1 / (22 * Real.log 2), by positivity, fun u hu N_rec hrec F N => ?_⟩
  dsimp only
  let T := ((Finset.Icc (N_rec + 1) N).filter (isSyrValleyEntry u hu)).filter (· ∉ F)
  let X_req : ℕ → ℕ := fun t =>
    if h : N_rec + 1 ≤ t then
      max ((hdrift u hu N_rec hrec t h).choose) (4 * (orbitLiveSideRoot u t) ^ 2 + 2 * orbitLiveSideRoot u t)
    else 0
  let X₀ := T.sup X_req + 4
  refine ⟨X₀, fun X hX => ?_⟩
  have hterm : ∀ t ∈ T,
      (1 / (22 * Real.log 2)) * ((1 : ℝ) / (orbitLiveSideRoot u t : ℝ)) * Real.log (X : ℝ) ≤
        logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X := by
    intro t ht
    have htIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
    have ht_rec : N_rec + 1 ≤ t := htIcc.1
    have helig := post_record_sideRoot_kirchhoff_eligible hu N_rec hrec ht_rec
    dsimp only at helig
    rcases helig with ⟨hw3, hw_odd, hw_cop3, hw_np⟩
    let w := orbitLiveSideRoot u t
    have hreq_le : X_req t ≤ X := (Finset.le_sup (f := X_req) ht).trans (by omega)
    have hreq_unfold : X_req t = max ((hdrift u hu N_rec hrec t ht_rec).choose) (4 * w ^ 2 + 2 * w) := by
      simp only [X_req, ht_rec, ↓reduceDIte]; rfl
    have hX_drift : (hdrift u hu N_rec hrec t ht_rec).choose ≤ X :=
      (le_max_left _ _).trans (hreq_unfold.symm.trans_le hreq_le)
    have hX_quad : 4 * w ^ 2 + 2 * w ≤ X :=
      (le_max_right _ _).trans (hreq_unfold.symm.trans_le hreq_le)
    have hfluc := (hdrift u hu N_rec hrec t ht_rec).choose_spec X hX_drift
    have halpha1 := dyadic_kirchhoff_alpha_one_linear_divergence hw3 hw_odd hw_cop3 hw_np (by omega : 2 * w ≤ X) hfluc
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hlog_half : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log ((X : ℝ) / (w : ℝ)) - Real.log 2 := by
      have hsq : ((2 * (w : ℝ)) ^ 2) ≤ (X : ℝ) := by
        have : (2 * w) ^ 2 ≤ X := by nlinarith
        exact_mod_cast this
      have hl_sq := Real.log_le_log (by positivity) hsq
      rw [Real.log_pow] at hl_sq
      have hlog_2w : Real.log (2 * (w : ℝ)) ≤ (1 / 2 : ℝ) * Real.log (X : ℝ) := by push_cast at hl_sq; linarith
      rw [Real.log_mul (by norm_num) hw_pos.ne'] at hlog_2w
      rw [Real.log_div hX_pos.ne' hw_pos.ne']
      linarith
    have hm := mul_le_mul_of_nonneg_left hlog_half (by positivity : 0 ≤ (1 / (11 * Real.log 2)) * ((1 : ℝ) / (w : ℝ)))
    calc (1 / (22 * Real.log 2)) * ((1 : ℝ) / (w : ℝ)) * Real.log (X : ℝ)
        = (1 / (11 * Real.log 2)) * ((1 : ℝ) / (w : ℝ)) * ((1 / 2 : ℝ) * Real.log (X : ℝ)) := by ring
      _ ≤ (1 / (11 * Real.log 2)) * ((1 : ℝ) / (w : ℝ)) * (Real.log ((X : ℝ) / (w : ℝ)) - Real.log 2) := hm
      _ ≤ logHarmonicSum (ReachesSeed w) X := halpha1
  have hsum := Finset.sum_le_sum hterm
  simpa [Finset.mul_sum, Finset.sum_mul, mul_assoc] using hsum

/-! ## 2. Main `Track 53C` Tao + Top-Trit Zero-Drift Wu-Baker Closure -/

/-- **Tao (2019) + Post-Record Top-Trit Zero-Drift Closure (`Track 53C`):**
Under `TaoAlmostAllArbitrarilySmall` and `PostRecordOddTopTritZeroDriftBudget`, every unbounded
Collatz orbit `UnboundedOrbit x₀` (`1 ≤ x₀`) drives harmonic convergence, the dual remainder
infinite-product envelope (`R_N / u_N → 0`), and infinitely many coupled `Wu κ = 9` Baker horizons
with post-record side-root anti-starvation. -/
theorem tao_2019_plus_top_trit_zero_drift_drives_wu_baker_cascade
    (htao : TaoAlmostAllArbitrarilySmall) (hdrift : PostRecordOddTopTritZeroDriftBudget)
    {x₀ : ℕ} (hx0 : 1 ≤ x₀) (hunb : UnboundedOrbit x₀) :
    ∃ (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u) (C C₉ : ℝ), 0 < C ∧ 0 < C₉ ∧
      HasTwoLogMeasure 9 C₉ ∧
      (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) ∧
      (∀ N : ℕ, (2 : ℝ) ^ (∑ i ∈ Finset.range N, syrExp u hu i) *
          ((u N : ℝ) + syrArchimedeanRemainder u hu N) =
        (3 : ℝ) ^ N * syrArchimedeanLimit u hu) ∧
      (∀ N : ℕ, 1 < syrArchimedeanRemainder u hu N) ∧
      (∀ N : ℕ, 1 + syrArchimedeanRemainder u hu N / (u N : ℝ) ≤
        Real.exp (syrHarmonicTail u N / 3)) ∧
      Tendsto (fun N : ℕ => syrArchimedeanRemainder u hu N / (u N : ℝ)) atTop (nhds 0) ∧
      (∀ N m : ℕ, (3 / 5 : ℝ) ^ m * syrHarmonicTail u N ≤ syrHarmonicTail u (N + m)) ∧
      Tendsto u atTop atTop ∧
      Tendsto (syrValleyHarmonicTail u hu) atTop (nhds 0) ∧
      ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ (∀ M : ℕ, N < M → u N + 2 ≤ u M) ∧
        0 < syrValleyHarmonicTail u hu N ∧
        (∀ k : ℕ, 1 ≤ k →
          let ΔS := ∑ j ∈ Finset.range k, syrExp u hu (N + j)
          ((ΔS : ℝ) ^ 9 * (C₉ * syrValleyHarmonicTail u hu N) ≤ 1 → 2 ^ ΔS < 3 ^ k) ∧
          (3 ^ k < 2 ^ ΔS → 1 < C₉ * syrValleyHarmonicTail u hu N * (ΔS : ℝ) ^ 9)) ∧
        (∀ t : ℕ, N ≤ t →
          let w_t := orbitLiveSideRoot u (t + 1)
          syrStepNat w_t = u (t + 1) ∧
          u N + 2 ≤ syrStepNat w_t ∧
          (∀ k : ℕ, 1 ≤ k → w_t ≠ fourPowLiveRoot k) ∧
          (∀ F : Set ℕ, (∀ x ∈ F, syrStepNat x ∈ F) → (∀ x ∈ F, x ≤ u N + 1) → w_t ∉ F)) ∧
        (∀ t₁ t₂ : ℕ, N ≤ t₁ → N ≤ t₂ → t₁ ≠ t₂ → ∀ n : ℕ,
          ¬ (ReachesSeed (orbitLiveSideRoot u (t₁ + 1)) n ∧
             ReachesSeed (orbitLiveSideRoot u (t₂ + 1)) n)) :=
  tao_2019_plus_trap_free_cesaro_drives_coupled_wu_horizon_and_escape
    htao (post_record_top_trit_zero_drift_implies_trap_free_cesaro hdrift) hx0 hunb

end CollatzAnalytic.PostRecordTopTritEquidistributionTaoClosureCore

-- APAF Bioinformatics | PostRecordTopTritEquidistributionTaoClosureCore.lean | Approved | 2026-12-14
