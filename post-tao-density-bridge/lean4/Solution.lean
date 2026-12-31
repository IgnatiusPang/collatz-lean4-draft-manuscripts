/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PostTaoBridge.OddCTier3SharpCramerHeadlineCore

/-!
# Zero-`sorry` Solution Bridge for `post-tao-density-bridge` (`Solution`)

Discharges every theorem in the Mathlib-only contract `Challenge.lean` via thin definitional
bridges to `PostTaoBridge.OddCTier3SharpCramerHeadlineCore` (`PT #337`), with zero `sorry`,
zero `native_decide`, zero top-level `open Classical`, and permitted axioms
`[propext, Quot.sound, Classical.choice]`.

Note: `#print axioms` is omitted intentionally so `AXIOM_AUDIT_LOG.txt` stays pinned to the
canonical principal declarations; `lake comparator` checks `permitted_axioms` independently.
-/

namespace PostTaoChallenge

private lemma set_ncard_icc_eq_finset_filter_card (X : ℕ) (P Q : ℕ → Prop)
    (inst : DecidablePred Q) (hPQ : ∀ N, P N ↔ Q N) :
    ({N : ℕ | 1 ≤ N ∧ N ≤ X ∧ P N}.ncard : ℝ) =
      ((@Finset.filter ℕ Q inst (Finset.Icc 1 X)).card : ℝ) := by
  have hset : {N : ℕ | 1 ≤ N ∧ N ≤ X ∧ P N} = ↑(@Finset.filter ℕ Q inst (Finset.Icc 1 X)) := by
    ext N
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, hPQ, and_assoc]
  rw [hset, Set.ncard_coe_finset]

private lemma textbook_cramer_eq_ceiling :
    let p : ℝ := Real.log 2 / Real.log 3
    1 + (p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2 =
      PostTaoBridge.OddCSharpCramerFixedBarrierCore.cramerPowerSavingCeiling := by
  dsimp only
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hl3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'
  unfold PostTaoBridge.OddCSharpCramerFixedBarrierCore.cramerPowerSavingCeiling
    PostTaoBridge.OddCSharpCramerFixedBarrierCore.cramerFixedBarrierCeiling
    PostTaoBridge.OddCShaikEntropyBarrierBase.binaryBarrierRate
    PostTaoBridge.OddCShaikEnvelopeBase.logTwoThree
    Real.binEntropy
  have hp : 1 / 2 + (1 / (Real.log 3 / Real.log 2) - 1 / 2) = Real.log 2 / Real.log 3 := by
    field_simp [hl2, hl3]
    ring
  rw [hp, Real.log_inv, Real.log_inv]
  field_simp [hl2]
  ring

/-- **Theorem 1 (`PT #337`, Literal `3n + 1`, Rational `c' = 1 / 20`):**
Unconditional uniform-in-`(N0, X)` fixed-barrier power saving at explicit rational exponent
`1 / 20 = 0.05` (`> 14,260x` Nashida `r8`, `15.6x` Banthia `1 / 312`) for the literal textbook
Collatz map `n ↦ n / 2` (even) or `3 * n + 1` (odd). -/
theorem collatz_fixed_barrier_rational_one_twentieth :
    let collatz : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else 3 * n + 1
    ∃ K : ℝ, 0 < K ∧
      ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
        (({N : ℕ | 1 ≤ N ∧ N ≤ X ∧ ∀ m : ℕ, N0 < collatz^[m] N}.ncard : ℝ)) ≤
          K * (N0 : ℝ) ^ (-(1 / 20 : ℝ)) * (X : ℝ) := by
  dsimp only
  obtain ⟨K, hK, hbd⟩ :=
    PostTaoBridge.OddCTier3SharpCramerHeadlineCore.collatzStep_tier3_rational_uncond
  refine ⟨K, hK, fun N0 hN0 X hX => ?_⟩
  have hcard := set_ncard_icc_eq_finset_filter_card X
    (fun N => ∀ m : ℕ, N0 < (fun n : ℕ => if n % 2 = 0 then n / 2 else 3 * n + 1)^[m] N)
    (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)
    (Classical.decPred _) (fun _ => Iff.rfl)
  rw [hcard]
  simpa only [PostTaoBridge.OddCTier3CramerRationalBoundsBase.cPrimeTier3Rational] using
    hbd N0 hN0 X hX

/-- **Theorem 2 (`PT #337`, Literal `3n + 1`, Sharp Terras/Cramér Ceiling):**
Unconditional uniform-in-`(N0, X)` fixed-barrier power saving at exponent
`1 - h_2(1 / log_2 3) - eps` for every `eps > 0` (`≈ 0.05004447 - eps`, `14,273x` Nashida `r8`)
for the literal textbook Collatz map. -/
theorem collatz_fixed_barrier_sharp_cramer_ceiling :
    let collatz : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else 3 * n + 1
    let p : ℝ := Real.log 2 / Real.log 3
    let cStar : ℝ := 1 + (p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2
    ∀ eps : ℝ, 0 < eps →
      ∃ K : ℝ, 0 < K ∧
        ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
          (({N : ℕ | 1 ≤ N ∧ N ≤ X ∧ ∀ m : ℕ, N0 < collatz^[m] N}.ncard : ℝ)) ≤
            K * (N0 : ℝ) ^ (-(cStar - eps)) * (X : ℝ) := by
  dsimp only
  intro eps heps
  obtain ⟨K, hK, hbd⟩ :=
    PostTaoBridge.OddCTier3SharpCramerHeadlineCore.collatzStep_tier3_uncond eps heps
  refine ⟨K, hK, fun N0 hN0 X hX => ?_⟩
  have hcard := set_ncard_icc_eq_finset_filter_card X
    (fun N => ∀ m : ℕ, N0 < (fun n : ℕ => if n % 2 = 0 then n / 2 else 3 * n + 1)^[m] N)
    (fun N => ∀ m : ℕ, N0 < PostTaoBridge.OddCSharpCramerFixedBarrierCore.collatzStep^[m] N)
    (Classical.decPred _) (fun _ => Iff.rfl)
  rw [hcard, textbook_cramer_eq_ceiling]
  exact hbd N0 hN0 X hX

/-- **Theorem 3 (`PT #337`, All Odd `c ≥ 1, 3 ∤ c`, Rational `c' = 1 / 20`):**
Unconditional uniform-in-`(N0, X)` fixed-barrier power saving at explicit rational exponent
`1 / 20 = 0.05` for every odd-`c` shortcut Collatz map with `3 ∤ c`. -/
theorem odd_c_shortcut_fixed_barrier_rational_one_twentieth :
    ∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2
      ∃ K : ℝ, 0 < K ∧
        ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
          (({N : ℕ | 1 ≤ N ∧ N ≤ X ∧ ∀ k : ℕ, N0 < shortcut^[k] N}.ncard : ℝ)) ≤
            K * (N0 : ℝ) ^ (-(1 / 20 : ℝ)) * (X : ℝ) := by
  intro c hc_odd hc3
  dsimp only
  obtain ⟨K, hK, hbd⟩ :=
    PostTaoBridge.OddCTier3SharpCramerHeadlineCore.odd_c_shortcut_tier3_rational_uncond hc_odd hc3
  refine ⟨K, hK, fun N0 hN0 X hX => ?_⟩
  have hcard := set_ncard_icc_eq_finset_filter_card X
    (fun N => ∀ k : ℕ, N0 < (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[k] N)
    (PostTaoBridge.OddCShaikMazurTwoPieceStitchCore.ExcShortcutC c N0)
    (Classical.decPred _) (fun _ => Iff.rfl)
  rw [hcard]
  simpa only [PostTaoBridge.OddCTier3CramerRationalBoundsBase.cPrimeTier3Rational] using
    hbd N0 hN0 X hX

/-- **Theorem 4 (`PT #337`, All Odd `c ≥ 1, 3 ∤ c`, Sharp Terras/Cramér Ceiling):**
Unconditional uniform-in-`(N0, X)` fixed-barrier power saving at exponent
`1 - h_2(1 / log_2 3) - eps` for every `eps > 0` and every odd-`c` shortcut Collatz map with
`3 ∤ c`. -/
theorem odd_c_shortcut_fixed_barrier_sharp_cramer_ceiling :
    ∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2
      let p : ℝ := Real.log 2 / Real.log 3
      let cStar : ℝ := 1 + (p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2
      ∀ eps : ℝ, 0 < eps →
        ∃ K : ℝ, 0 < K ∧
          ∀ N0 : ℕ, 1 ≤ N0 → ∀ X : ℕ, 1 ≤ X →
            (({N : ℕ | 1 ≤ N ∧ N ≤ X ∧ ∀ k : ℕ, N0 < shortcut^[k] N}.ncard : ℝ)) ≤
              K * (N0 : ℝ) ^ (-(cStar - eps)) * (X : ℝ) := by
  intro c hc_odd hc3
  dsimp only
  intro eps heps
  obtain ⟨K, hK, hbd⟩ :=
    PostTaoBridge.OddCTier3SharpCramerHeadlineCore.odd_c_shortcut_tier3_uncond hc_odd hc3 eps heps
  refine ⟨K, hK, fun N0 hN0 X hX => ?_⟩
  have hcard := set_ncard_icc_eq_finset_filter_card X
    (fun N => ∀ k : ℕ, N0 < (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[k] N)
    (PostTaoBridge.OddCShaikMazurTwoPieceStitchCore.ExcShortcutC c N0)
    (Classical.decPred _) (fun _ => Iff.rfl)
  rw [hcard, textbook_cramer_eq_ceiling]
  exact hbd N0 hN0 X hX

/-- **Theorem 5 (`PT #336`/`#337`, Pure-Kernel Rational Enclosure of `cStar`):**
Certifies inside the Lean kernel (`< 8e-9` width) that the textbook constant
`cStar = 1 - h_2(1 / log_2 3)` satisfies `0.050044468 ≤ cStar ≤ 0.050044476`,
strictly exceeds `1 / 20`, and remains strictly below `1 / 10 < 1`. -/
theorem cramer_power_saving_ceiling_certified_bracket :
    let p : ℝ := Real.log 2 / Real.log 3
    let cStar : ℝ := 1 + (p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2
    (50044468 / 1000000000 : ℝ) ≤ cStar ∧
      cStar ≤ (50044476 / 1000000000 : ℝ) ∧
      (1 / 20 : ℝ) < cStar ∧
      cStar < (1 / 10 : ℝ) := by
  dsimp only
  rw [textbook_cramer_eq_ceiling]
  have hb := PostTaoBridge.OddCTier3CramerRationalBoundsBase.cramerPowerSavingCeiling_rational_bounds
  have ht := PostTaoBridge.OddCTier3CramerRationalBoundsBase.tier3_cramer_nashida_comparisons
  exact ⟨hb.1, hb.2, ht.1, ht.2.2.1⟩

/-- **Theorem 6 (Non-Vacuity & Multi-Foil Separation Witnesses):**
Confirms concrete dynamics for literal `3n + 1`, non-trivial cycles on `3n + 5` (`19`, `23`),
`3n - 1` (`5`), and `5n + 1` (`13`), and exact `c = 3` scaling degeneracy. -/
theorem fixed_barrier_multi_foil_nonvacuity_witnesses :
    let collatz : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else 3 * n + 1
    let shortcut : ℕ → ℕ → ℕ := fun c n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2
    collatz 1 = 4 ∧
      collatz 4 = 2 ∧
      collatz 2 = 1 ∧
      (shortcut 5)^[5] 19 = 19 ∧
      (shortcut 5)^[5] 23 = 23 ∧
      (∀ n : ℕ, shortcut 3 (3 * n) = 3 * shortcut 1 n) ∧
      ((fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n - 1) / 2)^[3] 5 = 5) ∧
      ((fun n : ℕ => if n % 2 = 0 then n / 2 else (5 * n + 1) / 2)^[7] 13 = 13) := by
  have hw := PostTaoBridge.OddCSharpCramerFixedBarrierCore.three_x_plus_5_cramer_nonvacuity_witness
  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2⟩

end PostTaoChallenge

/- APAF Bioinformatics | Solution.lean | Approved | 2026-12-31 -/
