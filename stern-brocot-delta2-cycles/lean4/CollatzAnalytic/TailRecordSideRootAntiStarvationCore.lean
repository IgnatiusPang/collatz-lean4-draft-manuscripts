import CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
import CollatzAnalytic.TriadicSyracuseSpineAndMultigenTreeCore
import CollatzAnalytic.ForwardInvariantBoundaryAntichainCore
import CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore
import CollatzAnalytic.TailRecordWuSupercriticalHorizonAndFirstPeakLockCore

/-!
# Post-Record Side-Root Anti-Starvation & Coupled Wu-Horizon Escape (`Track 51C`)

Proves unconditionally that after every strict tail-record valley `u N` of an unbounded
Syracuse orbit (`∀ m > N, u N + 2 ≤ u m`), 100% of subsequent live (`3 ∤ w`) odd
side-branch roots `w_t = orbitLiveSideRoot u (t + 1)` (`t ≥ N`) satisfy
`syrStepNat w_t = u (t + 1) ≥ u N + 2`, escaping both `DE-0109` `(4^k - 1) / 3` roots
and `DE-0111` bounded `syrStepNat`-forward-invariant sets `F ⊆ [1, u N + 1]` across
pairwise disjoint backward Syracuse subtrees.
-/

namespace CollatzAnalytic.TailRecordSideRootAntiStarvationCore

open Filter
open CollatzLean
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
open CollatzAnalytic.SyracuseAntichainPowerDecayRefutationCore
open CollatzAnalytic.SyracuseSpineKirchhoffAndAffineSteinerCore
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.TriadicSyracuseSpineAndMultigenTreeCore
open CollatzAnalytic.ForwardInvariantBoundaryAntichainCore
open CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore
open CollatzAnalytic.TailRecordWuSupercriticalHorizonAndFirstPeakLockCore

private lemma eq_of_two_pow_mul_eq_odd {a b x y : ℕ}
    (hx_odd : x % 2 = 1) (hy_odd : y % 2 = 1) (h : 2 ^ a * x = 2 ^ b * y) :
    x = y := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hmul : 2 ^ a * x = 2 ^ a * (2 ^ (b - a) * y) := by
      rw [h, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hab.le]
    have hx_eq : x = 2 ^ (b - a) * y := Nat.mul_left_cancel (pow_pos (by decide : 0 < 2) a) hmul
    have hpow : 2 ^ (b - a) = 2 * 2 ^ (b - a - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ b - a)]
    rw [hx_eq, hpow, mul_assoc] at hx_odd
    omega
  · exact Nat.mul_left_cancel (pow_pos (by decide : 0 < 2) a) h
  · have hmul : 2 ^ b * (2 ^ (a - b) * x) = 2 ^ b * y := by
      rw [← h, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hba.le]
    have hy_eq : 2 ^ (a - b) * x = y := Nat.mul_left_cancel (pow_pos (by decide : 0 < 2) b) hmul
    have hpow : 2 ^ (a - b) = 2 * 2 ^ (a - b - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ a - b)]
    rw [← hy_eq, hpow, mul_assoc] at hy_odd
    omega

private lemma four_pow_mod3 : ∀ k : ℕ, 4 ^ k % 3 = 1
  | 0 => by decide
  | k + 1 => by
      have ih := four_pow_mod3 k
      rw [pow_succ', Nat.mul_mod, ih]

/-- Every live (`3 ∤ w`) odd side-branch root `orbitLiveSideRoot u (t + 1)` transitions
in one exact `syrStepNat` step onto the main orbit node `u (t + 1)`. -/
theorem orbitLiveSideRoot_syrStepNat_eq {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (t : ℕ) :
    syrStepNat (orbitLiveSideRoot u (t + 1)) = u (t + 1) := by
  have hu1 := (hu.1 (t + 1)).1
  have hu_odd := (hu.1 (t + 1)).2
  have hside := (nonperiodic_orbit_live_sideBranch_disjoint_trees hu).1 (t + 1) (by omega)
  have hu3 : u (t + 1) % 3 ≠ 0 := hside.1
  have hnp : ∀ s : ℕ, 1 ≤ s → iterShortcut s (u (t + 1)) ≠ u (t + 1) := hside.2.1
  have hw1 : 1 ≤ orbitLiveSideRoot u (t + 1) := hside.2.2.1
  have hw_odd : orbitLiveSideRoot u (t + 1) % 2 = 1 := hside.2.2.2.1
  have hex_j : ∃ j : ℕ, orbitLiveSideRoot u (t + 1) = syracuseSpineBranch (u (t + 1)) j := by
    unfold orbitLiveSideRoot
    split_ifs <;> exact ⟨_, rfl⟩
  rcases hex_j with ⟨j, hw_eq⟩
  have hprops := (odd_coprime3_syracuse_spine_kirchhoff_split hu1 hu_odd hu3 hnp (j + 1)).1 j
  let k : ℕ := if u (t + 1) % 3 = 1 then 2 * j + 1 else 2 * j
  have hsc : shortcutStep (orbitLiveSideRoot u (t + 1)) = 2 ^ k * u (t + 1) := by
    rw [hw_eq]
    have hkeq :
        (if u (t + 1) % 3 = 1 then 2 ^ (2 * j + 1) * u (t + 1) else 2 ^ (2 * j) * u (t + 1)) =
          2 ^ k * u (t + 1) := by
      by_cases h : u (t + 1) % 3 = 1 <;> simp [k, h]
    exact hprops.2.2.trans hkeq
  have h3w1 : 3 * orbitLiveSideRoot u (t + 1) + 1 = 2 ^ (k + 1) * u (t + 1) := by
    have hsc_def : shortcutStep (orbitLiveSideRoot u (t + 1)) =
        (3 * orbitLiveSideRoot u (t + 1) + 1) / 2 := by
      unfold shortcutStep
      simp only [show orbitLiveSideRoot u (t + 1) % 2 ≠ 0 by omega, ↓reduceIte]
    rw [hsc_def] at hsc
    have hmul2 : 3 * orbitLiveSideRoot u (t + 1) + 1 = 2 * (2 ^ k * u (t + 1)) := by omega
    rw [hmul2, ← mul_assoc, ← pow_succ']
  have hspec := fiba_syrStepNat_spec hw1
  exact eq_of_two_pow_mul_eq_odd hspec.2.2 hu_odd (hspec.1.trans h3w1)

/-- Every `DE-0109` live root `fourPowLiveRoot k = (4^k - 1) / 3` (`k ≥ 1`) collapses
to `1` in a single `syrStepNat` step. -/
theorem fourPowLiveRoot_syrStepNat_eq_one {k : ℕ} (hk : 1 ≤ k) :
    syrStepNat (fourPowLiveRoot k) = 1 := by
  have h4k : 4 ≤ 4 ^ k :=
    le_trans (by decide : 4 ≤ 4 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 4) hk)
  have hm3 : 4 ^ k % 3 = 1 := four_pow_mod3 k
  have hroot1 : 1 ≤ fourPowLiveRoot k := by unfold fourPowLiveRoot; omega
  have h3r1 : 3 * fourPowLiveRoot k + 1 = 2 ^ (2 * k) * 1 := by
    unfold fourPowLiveRoot
    have hdiv : 3 * ((4 ^ k - 1) / 3) + 1 = 4 ^ k := by omega
    rw [hdiv, mul_one, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  have hspec := fiba_syrStepNat_spec hroot1
  exact eq_of_two_pow_mul_eq_odd hspec.2.2 (by decide) (hspec.1.trans h3r1)

/-- **Post-Record Side-Root Anti-Starvation (`Track 51C`):**
At any strict tail-record valley `N` (`∀ m > N, u N + 2 ≤ u m`), 100% of future side-branch
roots `w_t = orbitLiveSideRoot u (t + 1)` (`t ≥ N`) satisfy:
1. `syrStepNat w_t = u (t + 1)` and `u N + 2 ≤ syrStepNat w_t`,
2. `∀ k ≥ 1, w_t ≠ fourPowLiveRoot k` (escaping `DE-0109` `(4^k - 1) / 3` roots),
3. `∀ F : Set ℕ, (∀ x ∈ F, syrStepNat x ∈ F) → (∀ x ∈ F, x ≤ u N + 1) → w_t ∉ F`
   (escaping every `DE-0111` bounded `syrStepNat`-forward-invariant set `F ⊆ [1, u N + 1]`),
4. pairwise disjoint backward Syracuse subtrees across all `t ≥ N`. -/
theorem tail_record_side_root_anti_starvation {u : ℕ → ℕ}
    (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ)
    (hrec : ∀ M : ℕ, N < M → u N + 2 ≤ u M) :
    (∀ t : ℕ, N ≤ t →
      let w_t := orbitLiveSideRoot u (t + 1)
      syrStepNat w_t = u (t + 1) ∧
      u N + 2 ≤ syrStepNat w_t ∧
      (∀ k : ℕ, 1 ≤ k → w_t ≠ fourPowLiveRoot k) ∧
      (∀ F : Set ℕ, (∀ x ∈ F, syrStepNat x ∈ F) → (∀ x ∈ F, x ≤ u N + 1) → w_t ∉ F)) ∧
    (∀ t₁ t₂ : ℕ, N ≤ t₁ → N ≤ t₂ → t₁ ≠ t₂ → ∀ n : ℕ,
      ¬ (ReachesSeed (orbitLiveSideRoot u (t₁ + 1)) n ∧
         ReachesSeed (orbitLiveSideRoot u (t₂ + 1)) n)) := by
  have huN1 := (hu.1 N).1
  refine ⟨fun t ht => ?_, fun t₁ t₂ _ _ hne n => ?_⟩
  · dsimp only
    have hsyr : syrStepNat (orbitLiveSideRoot u (t + 1)) = u (t + 1) :=
      orbitLiveSideRoot_syrStepNat_eq hu t
    have hge : u N + 2 ≤ syrStepNat (orbitLiveSideRoot u (t + 1)) := by
      rw [hsyr]; exact hrec (t + 1) (by omega)
    refine ⟨hsyr, hge, fun k hk heq => ?_, fun F hF_inv hF_bd hwF => ?_⟩
    · have h1 := fourPowLiveRoot_syrStepNat_eq_one hk
      rw [← heq, hsyr] at h1
      have h3 : 3 ≤ u (t + 1) := le_trans (by omega : 3 ≤ u N + 2) (hrec (t + 1) (by omega))
      omega
    · have hstepF : syrStepNat (orbitLiveSideRoot u (t + 1)) ∈ F := hF_inv _ hwF
      have hbd := hF_bd _ hstepF
      omega
  · exact (nonperiodic_orbit_live_sideBranch_disjoint_trees hu).2.1
      (t₁ + 1) (t₂ + 1) (by omega) (by omega) (by omega) n

/-- **Coupled Wu `κ = 9` Supercritical Horizon & Post-Record Side-Root Escape (`Track 51C`):**
For every nonperiodic orbit with convergent inverse series `∑ 1 / u_t ≤ C`, infinitely many
strict tail-record indices `N ≥ N₀` simultaneously lock the `Wu κ = 9` Baker horizon and
enforce 100% anti-starvation on every post-record side root `t ≥ N`. -/
theorem tail_record_wu_horizon_and_side_root_anti_starvation_coupled
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) :
    ∃ C₉ : ℝ, 0 < C₉ ∧ HasTwoLogMeasure 9 C₉ ∧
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
             ReachesSeed (orbitLiveSideRoot u (t₂ + 1)) n)) := by
  obtain ⟨C₉, hC9_pos, hC9_meas, hu_top, hV_tend, hrec_wu⟩ :=
    syr_tail_record_wu_baker_supercritical_horizon_lock hu hC hser
  refine ⟨C₉, hC9_pos, hC9_meas, hu_top, hV_tend, fun N₀ => ?_⟩
  obtain ⟨N, hNN₀, hrec, hV_pos, hhor⟩ := hrec_wu N₀
  have hanti := tail_record_side_root_anti_starvation hu N hrec
  exact ⟨N, hNN₀, hrec, hV_pos, hhor, hanti.1, hanti.2⟩

end CollatzAnalytic.TailRecordSideRootAntiStarvationCore

-- APAF Bioinformatics | TailRecordSideRootAntiStarvationCore.lean | Approved | 2026-12-13
