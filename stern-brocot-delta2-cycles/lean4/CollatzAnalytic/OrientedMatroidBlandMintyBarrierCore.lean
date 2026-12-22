/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.BitAdderPolytopeFormalModelBase
import CollatzAnalytic.BitAdderPolytopeSoundnessBase
import CollatzAnalytic.TwoThirdsBitPolytopePhantomCore
import CollatzAnalytic.OrientedMatroidFullAdderSignBase

/-!
# Oriented-Matroid Bland-Minty & Full-Adder Sign-Collapse Barrier (`#619`, Side B)

Lifts `#617`'s exact `2/3`-stationary rational phantom `twoThirdsPhantomPoint B L hB` into
oriented-matroid duality (`DE-0312`, Round 8; `0` extra axioms, zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides):

1. Homogenised slack vector `homSlack` and phantom sign vector `phantomSignVector` on
   `Option ι` (`none` = homogenising coordinate `+1`, `some j` = slack `b j - f j P ≥ 0`).
2. Universal Bland-Minty oriented-matroid impossibility (`∀ B ≥ 4, ∀ L ≥ 1`): zero nonnegative
   sign vectors `Y` with `Y none > 0` are sign-orthogonal to `phantomSignVector`, and every
   realisable dual combination `∑ k, y k * homSlack k = 0` with `y (some j) ≥ 0` forces
   `y none ≤ 0` (with exact complementary slackness when `y none = 0`).
3. Certified `(B, L) = (4, 7)` binary-empty vs. zero-positive-cocircuit oriented-matroid gap.
4. Principal Declaration `#619` `oriented_matroid_bland_minty_and_full_adder_sign_collapse_barrier`
   unifying Bland-Minty impossibility, the `(4, 7)` gap, `K2` pure-sign full-adder collapse,
   `K4a` reorientation invariance (`ThreeTermGP`), and `K4b` `c ≡ 1 (mod 8)` / `5x + 1` Config `1A`
   hyperplane identity.

Honest scope: Side-B impossibility theorem (`collatz_conjecture_closed = False`). Does **not**
close the Collatz conjecture.
-/

namespace CollatzAnalytic.OrientedMatroidBlandMintyBarrierCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.BitAdderPolytopeFormalModelBase
open CollatzAnalytic.BitAdderPolytopeSoundnessBase
open CollatzAnalytic.TwoThirdsBitPolytopePhantomCore
open CollatzAnalytic.OrientedMatroidFullAdderSignBase

/-! ## 1. Homogenised Slack & Phantom Sign Vector on `CollatzMod3PolytopePoint B L` -/

/-- Homogenised slack vector on `Option ι`: `none ↦ 1`, `some j ↦ b j - f j P`. -/
def homSlack {B L : ℕ} {ι : Type*}
    (f : ι → CollatzMod3PolytopePoint B L → ℝ) (b : ι → ℝ)
    (P : CollatzMod3PolytopePoint B L) : Option ι → ℝ
  | none => 1
  | some j => b j - f j P

/-- Finite homogenised index set `{none} ∪ {some j | j ∈ J}`. -/
def homIndexSet {ι : Type*} [DecidableEq ι] (J : Finset ι) : Finset (Option ι) :=
  insert none (J.image some)

/-- Sign vector of the homogenised slack evaluated at `#617`'s `twoThirdsPhantomPoint`. -/
def phantomSignVector {B L : ℕ} (hB : 4 ≤ B) {ι : Type*}
    (f : ι → CollatzMod3PolytopePoint B L → ℝ) (b : ι → ℝ) : Option ι → ℤ :=
  fun k => realSign (homSlack f b (twoThirdsPhantomPoint B L hB) k)

lemma phantomSignVector_none {B L : ℕ} (hB : 4 ≤ B) {ι : Type*}
    (f : ι → CollatzMod3PolytopePoint B L → ℝ) (b : ι → ℝ) :
    phantomSignVector hB f b none = 1 := by
  simp [phantomSignVector, homSlack, realSign]

lemma phantomSignVector_nonneg {B L : ℕ} (hB : 4 ≤ B) {ι : Type*} [DecidableEq ι]
    (J : Finset ι) (f : ι → CollatzMod3PolytopePoint B L → ℝ) (b : ι → ℝ)
    (hvalid : ∀ j ∈ J, ∀ P : CollatzMod3PolytopePoint B L, f j P ≤ b j) :
    ∀ k ∈ homIndexSet J, 0 ≤ phantomSignVector hB f b k := by
  intro k hk
  simp only [homIndexSet, Finset.mem_insert, Finset.mem_image] at hk
  rcases hk with rfl | ⟨j, hj, rfl⟩
  · rw [phantomSignVector_none]; norm_num
  · simp only [phantomSignVector, homSlack, realSign_nonneg_iff]
    linarith [hvalid j hj (twoThirdsPhantomPoint B L hB)]

/-! ## 2. Universal Bland-Minty Oriented-Matroid Impossibility -/

/-- **Universal Bland-Minty Oriented-Matroid Impossibility (`∀ B ≥ 4, ∀ L ≥ 1`):**
No nonnegative sign covector `Y` with strictly positive homogenising entry `Y none > 0`
can be sign-orthogonal to `phantomSignVector` for any finite valid inequality system on
`CollatzMod3PolytopePoint B L`. -/
theorem no_positive_oriented_matroid_cocircuit_collatz_mod3
    {B L : ℕ} (hB : 4 ≤ B) {ι : Type*} [DecidableEq ι]
    (J : Finset ι) (f : ι → CollatzMod3PolytopePoint B L → ℝ) (b : ι → ℝ)
    (hvalid : ∀ j ∈ J, ∀ P : CollatzMod3PolytopePoint B L, f j P ≤ b j)
    (Y : Option ι → ℤ)
    (hY_nn : ∀ j ∈ J, 0 ≤ Y (some j))
    (hY_pos : 0 < Y none) :
    ¬ SignOrthogonal (homIndexSet J) (phantomSignVector hB f b) Y := by
  have hY_all : ∀ k ∈ homIndexSet J, 0 ≤ Y k := by
    intro k hk
    simp only [homIndexSet, Finset.mem_insert, Finset.mem_image] at hk
    rcases hk with rfl | ⟨j, hj, rfl⟩
    · exact le_of_lt hY_pos
    · exact hY_nn j hj
  exact not_signOrthogonal_of_nonneg_and_pos_overlap
    (i₀ := none) (Finset.mem_insert_self none _)
    (phantomSignVector_nonneg hB J f b hvalid)
    hY_all
    (by rw [phantomSignVector_none]; norm_num)
    hY_pos

/-- Realisable dual version: any dual vector `y` orthogonal to `homSlack` at
`twoThirdsPhantomPoint` with `y (some j) ≥ 0` forces `y none ≤ 0` (so its sign covector
cannot certify infeasibility), and `y none = 0` forces complementary slackness. -/
theorem realisable_dual_no_positive_cocircuit_collatz_mod3
    {B L : ℕ} (hB : 4 ≤ B) {ι : Type*} [DecidableEq ι]
    (J : Finset ι) (f : ι → CollatzMod3PolytopePoint B L → ℝ) (b : ι → ℝ)
    (hvalid : ∀ j ∈ J, ∀ P : CollatzMod3PolytopePoint B L, f j P ≤ b j)
    (y : Option ι → ℝ)
    (hy_nn : ∀ j ∈ J, 0 ≤ y (some j))
    (horth : ∑ k ∈ homIndexSet J, y k * homSlack f b (twoThirdsPhantomPoint B L hB) k = 0) :
    y none ≤ 0 ∧ realSign (y none) ≤ 0 ∧
      (0 ≤ y none → y none = 0 ∧
        ∀ j ∈ J, y (some j) * (b j - f j (twoThirdsPhantomPoint B L hB)) = 0) := by
  have hnone_not_mem : none ∉ J.image some := by simp
  have hsum_split : y none +
      ∑ j ∈ J, y (some j) * (b j - f j (twoThirdsPhantomPoint B L hB)) = 0 := by
    rw [homIndexSet, Finset.sum_insert hnone_not_mem, Finset.sum_image (by intro _ _ _ _ h; exact Option.some.inj h)] at horth
    simpa [homSlack] using horth
  have htail_nn : 0 ≤ ∑ j ∈ J, y (some j) * (b j - f j (twoThirdsPhantomPoint B L hB)) :=
    Finset.sum_nonneg fun j hj =>
      mul_nonneg (hy_nn j hj) (by linarith [hvalid j hj (twoThirdsPhantomPoint B L hB)])
  have hy_le : y none ≤ 0 := by linarith
  have hs_le : realSign (y none) ≤ 0 := by
    unfold realSign; split_ifs with h1 h2 <;> linarith
  refine ⟨hy_le, hs_le, fun hy_ge => ?_⟩
  have hy0 : y none = 0 := le_antisymm hy_le hy_ge
  have htail0 : ∑ j ∈ J, y (some j) * (b j - f j (twoThirdsPhantomPoint B L hB)) = 0 := by linarith
  refine ⟨hy0, fun j hj => ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j' hj' =>
    mul_nonneg (hy_nn j' hj') (by linarith [hvalid j' hj' (twoThirdsPhantomPoint B L hB)])).mp htail0 j hj

/-- **Certified `(B, L) = (4, 7)` Gap:** Zero binary points exist in `CollatzMod3PolytopePoint 4 7`,
yet every finite valid inequality system has zero positive oriented-matroid refutation cocircuits. -/
theorem oriented_matroid_phantom_covector_gap_B4_L7 :
    (¬ ∃ P : CollatzMod3PolytopePoint 4 7, ∀ t i, P.x t i = 0 ∨ P.x t i = 1) ∧
    (∀ (J : Finset ℕ) (f : ℕ → CollatzMod3PolytopePoint 4 7 → ℝ) (b : ℕ → ℝ),
      (∀ j ∈ J, ∀ P : CollatzMod3PolytopePoint 4 7, f j P ≤ b j) →
      ∀ Y : Option ℕ → ℤ, (∀ j ∈ J, 0 ≤ Y (some j)) → 0 < Y none →
        ¬ SignOrthogonal (homIndexSet J) (phantomSignVector (by decide) f b) Y) :=
  ⟨no_binary_polytope_point_B4_L7,
    fun J f b hvalid Y hY_nn hY_pos =>
      no_positive_oriented_matroid_cocircuit_collatz_mod3 (by decide) J f b hvalid Y hY_nn hY_pos⟩

/-! ## 3. Principal Declaration `#619` -/

/-- **Principal Declaration `#619` (`0` Extra Axioms, Side B):**
Oriented-matroid Bland-Minty impossibility, `(4, 7)` empty-binary vs. phantom-covector gap,
`K2` full-adder pure-sign abstraction collapse, `K4a` universal reorientation invariance
preserving 3-term Grassmann-Plücker syzygies, and `K4b` `c ≡ 1 (mod 8)` / `5x + 1` local
Config `1A` hyperplane normal identity (`DE-0312`). -/
theorem oriented_matroid_bland_minty_and_full_adder_sign_collapse_barrier :
    (∀ B L : ℕ, ∀ (hB : 4 ≤ B), 1 ≤ L →
      ∀ (J : Finset ℕ) (f : ℕ → CollatzMod3PolytopePoint B L → ℝ) (b : ℕ → ℝ),
        (∀ j ∈ J, ∀ P : CollatzMod3PolytopePoint B L, f j P ≤ b j) →
        (∀ Y : Option ℕ → ℤ, (∀ j ∈ J, 0 ≤ Y (some j)) → 0 < Y none →
          ¬ SignOrthogonal (homIndexSet J) (phantomSignVector hB f b) Y) ∧
        (∀ y : Option ℕ → ℝ, (∀ j ∈ J, 0 ≤ y (some j)) →
          ∑ k ∈ homIndexSet J, y k * homSlack f b (twoThirdsPhantomPoint B L hB) k = 0 →
          y none ≤ 0 ∧ realSign (y none) ≤ 0)) ∧
    ((¬ ∃ P : CollatzMod3PolytopePoint 4 7, ∀ t i, P.x t i = 0 ∨ P.x t i = 1) ∧
      (∀ (J : Finset ℕ) (f : ℕ → CollatzMod3PolytopePoint 4 7 → ℝ) (b : ℕ → ℝ),
        (∀ j ∈ J, ∀ P : CollatzMod3PolytopePoint 4 7, f j P ≤ b j) →
        ∀ Y : Option ℕ → ℤ, (∀ j ∈ J, 0 ≤ Y (some j)) → 0 < Y none →
          ¬ SignOrthogonal (homIndexSet J) (phantomSignVector (by decide) f b) Y)) ∧
    ((∀ a b k : ℕ, a ≤ 1 → b ≤ 1 → k ≤ 1 →
        FullAdderHull (a : ℝ) (b : ℝ) (k : ℝ)
          (((a + b + k) % 2 : ℕ) : ℝ) (((a + b + k) / 2 : ℕ) : ℝ) ∧
        FullAdderSignAbstraction (a : ℝ) (b : ℝ) (k : ℝ)
          (((a + b + k) % 2 : ℕ) : ℝ) (((a + b + k) / 2 : ℕ) : ℝ)) ∧
      (FullAdderSignAbstraction 1 1 1 0 1 ∧ ¬ FullAdderHull 1 1 1 0 1) ∧
      (FullAdderSignAbstraction 1 1 0 1 1 ∧ ¬ FullAdderHull 1 1 0 1 1)) ∧
    ((∀ (n r : ℕ) (A : Finset (Fin n)) (χ : (Fin (r + 2) → Fin n) → ℤ),
        ThreeTermGP (reorientChiro A χ) ↔ ThreeTermGP χ) ∧
      (∀ (n : ℕ) (A S : Finset (Fin n)) (X Y : Fin n → ℤ),
        SignOrthogonal S (reorientVec A X) (reorientVec A Y) ↔ SignOrthogonal S X Y) ∧
      (∀ (c : ℤ), c % 8 = 1 → ∀ (dyadicShell : Bool) (mMinParity : ℤ),
        config1ACol 3 c dyadicShell mMinParity = config1ACol 3 1 dyadicShell mMinParity ∧
        config1ACol 5 1 dyadicShell mMinParity = config1ACol 3 1 dyadicShell mMinParity ∧
        localCIn 3 (-1) ≠ localCIn 3 1)) := by
  refine ⟨fun _ _ hB _ J f b hvalid =>
      ⟨fun Y hY_nn hY_pos =>
          no_positive_oriented_matroid_cocircuit_collatz_mod3 hB J f b hvalid Y hY_nn hY_pos,
        fun y hy_nn horth =>
          let h := realisable_dual_no_positive_cocircuit_collatz_mod3 hB J f b hvalid y hy_nn horth
          ⟨h.1, h.2.1⟩⟩,
    oriented_matroid_phantom_covector_gap_B4_L7,
    ⟨fullAdder_valid_binary_eight, fullAdderSignAbstraction_leaks_invalid_binary⟩,
    ⟨fun _ _ A χ => reorientChiro_preserves_threeTermGP A χ,
      fun _ A S X Y => reorientVec_preserves_orthogonal A S X Y,
      fun c hc dyadicShell mMinParity => config1A_identical_mod8_and_5x1 c hc dyadicShell mMinParity⟩⟩

end

end CollatzAnalytic.OrientedMatroidBlandMintyBarrierCore

/- APAF Bioinformatics | OrientedMatroidBlandMintyBarrierCore.lean | Approved | 2026-12-22 -/
