/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.MirrorShellReciprocityAndTopObstructionCore
import CollatzAnalytic.KorecPowerSavingAndPhaseTransitionCore
import CollatzAnalytic.BackwardPreimageHalfBitAndThreeAdicPhaseLockCore

/-!
# Strict-Ballot `3`-Adic Fiber Collapse & Equal-Weight Collision Pinch (`#577`)

Establishes an unconditional (`0`-premise) structural analysis of equal-weight `3`-adic
collisions `iterShortcut L x₁ = iterShortcut L x₂` (`wordC L w₁ ≡ wordC L w₂ [MOD 3^m]`) across
strict forward-ballot witnesses and Wall-1 linear-horizon fibers:

1. **Opposite-Sign Mod-`4` Strict-Ballot Phase Lock (`2 ≤ L`):**
   Every strict forward-ballot witness of length `2 ≤ L` obeys `x₀ % 4 = 3` under `3x + 1`
   (forcing `4 ∣ (x₂ - x₁)` on any pair `x₁ ≤ x₂`) versus `x₀ % 4 = 1` under `3x - 1`.
2. **Zero-Wrap Equal-Weight Collision Equivalence & Carry-Sandwich Gap Law:**
   Across `x₁, x₂ < 2^L` with equal odd-step count `onesTotal L w₁ = onesTotal L w₂ = m`,
   `iterShortcut L x₁ = iterShortcut L x₂ ↔ wordC L w₁ % 3^m = wordC L w₂ % 3^m`. Moreover, at
   arbitrary height `x₁ < x₂`, any equal-weight strict-ballot collision obeys `4 ∣ (x₂ - x₁)`,
   `3 * (x₂ - x₁) + 3 ≤ m`, `15 ≤ m`, and `15 ≤ L`.
3. **Sharp Weight Threshold (`m ≤ 14` Injectivity vs. `> 2^42` Equal-Weight Collision):**
   For every horizon `L : ℕ` and every weight `m ≤ 14`, `w ↦ wordC L w % 3^m` is injective on
   length-`L` strict forward-ballot words. Contrasting sharply with `0` collisions observed across
   `L ≤ 28`, the explicit pair `(7546248626171, 7546248626175)` in `[2^42, 2^43)` (`2^27 < 2^42`,
   `x₂ - x₁ = 4`) hits identical output `iterShortcut 43 xᵢ = 19626209408962` with identical odd
   weight `m = 28`, distinct parity words, and `wordC 43 w₁ % 3^28 = wordC 43 w₂ % 3^28`.
4. **Wall-1 `k = 1` Monochromatic Weight Lock & Linear `≤ 2 * B` Fiber Collapse:**
   For every shell `6 ≤ B` and `L = 21 * B`, `#568`'s `(3^m, 3^(m+1))` bands force every output
   fiber `wall1OutputFiber B y` to be monochromatic in odd-step weight `m`, collapsing fiber
   multiplicity from `O(2^(10.5 * B))` (`#576`) down to `(wall1OutputFiber B y).card ≤ 2 * B` and
   `(ballotWitnessFinset (2^B) (2^(B+1)) (21*B)).card ≤ 2 * B * ((...).image (iterShortcut (21*B))).card`.
-/

namespace CollatzAnalytic.StrictBallotThreeAdicFiberCollapseAndCollisionPinchCore

open scoped BigOperators Classical
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.LinearHorizonSubShellExtinctionCore
open CollatzAnalytic.CarryActiveDensityBallotBridge
open CollatzAnalytic.PuncturedShellLagariasUnificationCore
open CollatzAnalytic.MirrorShellReciprocityAndTopObstructionCore
open CollatzAnalytic.GarnerTerrasStoppingTimeCore
open CollatzAnalytic.KorecPowerSavingAndPhaseTransitionCore

/-! ## 1. Opposite-Sign Mod-`4` Strict-Ballot Phase Lock (`2 ≤ L`) -/

private lemma fiberCollapse_leading_two_ones {L : ℕ} {w : ℕ → Bool}
    (hL : 2 ≤ L) (hw : IsStrictBallotWord L w) :
    w 0 = true ∧ w 1 = true := by
  have h1 : 2 ^ 1 < 3 ^ onesTotal 1 w := hw 1 le_rfl (by omega)
  have hw0 : w 0 = true := by
    rw [onesTotal_succ] at h1
    cases h0 : w 0
    · simp [onesTotal, h0] at h1
    · rfl
  have h2 : 2 ^ 2 < 3 ^ onesTotal 2 w := hw 2 (by omega) hL
  have hw1 : w 1 = true := by
    rw [onesTotal_succ, onesTotal_succ, hw0] at h2
    cases h1b : w 1
    · simp [onesTotal, h1b] at h2
    · rfl
  exact ⟨hw0, hw1⟩

/-- Every strict forward-ballot orbit of `3x + 1` through horizon `2 ≤ L` starts at `x₀ % 4 = 3`. -/
theorem strictBallot_mod_four_eq_three {L x₀ : ℕ} (hL : 2 ≤ L)
    (hstrict : IsStrictBallotWord L (fun k => (iterShortcut k x₀ % 2 == 1))) :
    x₀ % 4 = 3 := by
  obtain ⟨hw0, hw1⟩ := fiberCollapse_leading_two_ones hL hstrict
  have hx_odd : x₀ % 2 = 1 := by
    have h0 : (iterShortcut 0 x₀ % 2 == 1) = true := hw0
    simpa [iterShortcut] using h0
  have hs_odd : shortcutStep x₀ % 2 = 1 := by
    have h1 : (iterShortcut 1 x₀ % 2 == 1) = true := hw1
    simpa [iterShortcut] using h1
  have hx0_ne : ¬ x₀ % 2 = 0 := by omega
  unfold shortcutStep at hs_odd
  simp only [hx0_ne, ↓reduceIte] at hs_odd
  omega

/-- Every strict forward-ballot orbit of `3x - 1` (`1 ≤ x₀`) through horizon `2 ≤ L` starts at
`x₀ % 4 = 1`. -/
theorem minusStrictBallot_mod_four_eq_one {L x₀ : ℕ} (hL : 2 ≤ L)
    (hstrict : IsStrictBallotWord L (fun k => (iterMinusShortcut k x₀ % 2 == 1))) :
    x₀ % 4 = 1 := by
  obtain ⟨hw0, hw1⟩ := fiberCollapse_leading_two_ones hL hstrict
  have hx_odd : x₀ % 2 = 1 := by
    have h0 : (iterMinusShortcut 0 x₀ % 2 == 1) = true := hw0
    simpa [iterMinusShortcut] using h0
  have hs_odd : shortcutMinusStep x₀ % 2 = 1 := by
    have h1 : (iterMinusShortcut 1 x₀ % 2 == 1) = true := hw1
    simpa [iterMinusShortcut] using h1
  unfold shortcutMinusStep at hs_odd
  simp only [hx_odd, ↓reduceIte] at hs_odd
  omega

lemma strictBallot_onesTotal_le (L : ℕ) (w : ℕ → Bool) : onesTotal L w ≤ L := by
  induction L with
  | zero => simp [onesTotal]
  | succ L ih => rw [onesTotal_succ]; cases w L <;> simp <;> omega

/-! ## 2. Zero-Wrap Equal-Weight Equivalence & Carry-Sandwich Gap Law -/

/-- Across zero-wrap seeds `x₁, x₂ < 2^L` with equal odd-step count `m`, trajectory output
equality `iterShortcut L x₁ = iterShortcut L x₂` holds iff `wordC L w₁ % 3^m = wordC L w₂ % 3^m`. -/
theorem equalWeight_iterShortcut_eq_iff_wordC_mod_three_pow {L x₁ x₂ m : ℕ}
    (hx1 : x₁ < 2 ^ L) (hx2 : x₂ < 2 ^ L)
    (hm1 : onesTotal L (fun k => (iterShortcut k x₁ % 2 == 1)) = m)
    (hm2 : onesTotal L (fun k => (iterShortcut k x₂ % 2 == 1)) = m) :
    iterShortcut L x₁ = iterShortcut L x₂ ↔
      wordC L (fun k => (iterShortcut k x₁ % 2 == 1)) % 3 ^ m =
        wordC L (fun k => (iterShortcut k x₂ % 2 == 1)) % 3 ^ m := by
  set w₁ : ℕ → Bool := fun k => (iterShortcut k x₁ % 2 == 1)
  set w₂ : ℕ → Bool := fun k => (iterShortcut k x₂ % 2 == 1)
  have htel1 : 2 ^ L * iterShortcut L x₁ = 3 ^ m * x₁ + wordC L w₁ := by
    simpa [w₁, hm1] using iterShortcut_block_eq L x₁
  have htel2 : 2 ^ L * iterShortcut L x₂ = 3 ^ m * x₂ + wordC L w₂ := by
    simpa [w₂, hm2] using iterShortcut_block_eq L x₂
  have hy1_lt : iterShortcut L x₁ < 3 ^ m := by
    simpa [w₁, hm1] using iterShortcut_lt_three_pow_onesTotal hx1
  have hy2_lt : iterShortcut L x₂ < 3 ^ m := by
    simpa [w₂, hm2] using iterShortcut_lt_three_pow_onesTotal hx2
  constructor
  · intro heq
    have hmul_eq : 3 ^ m * x₁ + wordC L w₁ = 3 ^ m * x₂ + wordC L w₂ := by
      rw [← htel1, ← htel2, heq]
    have hmod1 : (3 ^ m * x₁ + wordC L w₁) % 3 ^ m = wordC L w₁ % 3 ^ m := by
      rw [Nat.mul_add_mod]
    have hmod2 : (3 ^ m * x₂ + wordC L w₂) % 3 ^ m = wordC L w₂ % 3 ^ m := by
      rw [Nat.mul_add_mod]
    rw [← hmod1, hmul_eq, hmod2]
  · intro hmod
    have hmod1 : 2 ^ L * iterShortcut L x₁ ≡ wordC L w₁ [MOD 3 ^ m] := by
      rw [htel1, Nat.ModEq, Nat.mul_add_mod]
    have hmod2 : 2 ^ L * iterShortcut L x₂ ≡ wordC L w₂ [MOD 3 ^ m] := by
      rw [htel2, Nat.ModEq, Nat.mul_add_mod]
    have hcongr : 2 ^ L * iterShortcut L x₁ ≡ 2 ^ L * iterShortcut L x₂ [MOD 3 ^ m] :=
      hmod1.trans (Nat.ModEq.trans hmod hmod2.symm)
    have hcop : Nat.Coprime (2 ^ L) (3 ^ m) := Nat.Coprime.pow L m (by decide : Nat.Coprime 2 3)
    have hy_mod : iterShortcut L x₁ ≡ iterShortcut L x₂ [MOD 3 ^ m] :=
      Nat.ModEq.cancel_left_of_coprime hcop.symm hcongr
    have hy_eq_mod : iterShortcut L x₁ % 3 ^ m = iterShortcut L x₂ % 3 ^ m := hy_mod
    rwa [Nat.mod_eq_of_lt hy1_lt, Nat.mod_eq_of_lt hy2_lt] at hy_eq_mod

private lemma fiberCollapse_three_mul_two_pow_lt_three_pow {m : ℕ} (hm : 3 ≤ m) :
    3 * 2 ^ m < 3 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      calc
        3 * 2 ^ (k + 1) = 2 * (3 * 2 ^ k) := by rw [pow_succ']; ring
        _ < 2 * 3 ^ k := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ < 3 * 3 ^ k := by
          have hpos : 0 < 3 ^ k := pow_pos (by decide) k
          omega
        _ = 3 ^ (k + 1) := by rw [pow_succ']

/-- Universal carry-sandwich collision gap law: at arbitrary height `x₁ < x₂`, any equal-weight
strict forward-ballot collision `iterShortcut L x₁ = iterShortcut L x₂` forces `4 ∣ (x₂ - x₁)`,
`3 * (x₂ - x₁) + 3 ≤ m`, `15 ≤ m`, and `15 ≤ L`. -/
theorem strictBallot_equalWeight_collision_gap_bound {L x₁ x₂ m : ℕ}
    (hlt : x₁ < x₂)
    (hs1 : IsStrictBallotWord L (fun k => (iterShortcut k x₁ % 2 == 1)))
    (hs2 : IsStrictBallotWord L (fun k => (iterShortcut k x₂ % 2 == 1)))
    (hm1 : onesTotal L (fun k => (iterShortcut k x₁ % 2 == 1)) = m)
    (hm2 : onesTotal L (fun k => (iterShortcut k x₂ % 2 == 1)) = m)
    (heq : iterShortcut L x₁ = iterShortcut L x₂) :
    4 ∣ (x₂ - x₁) ∧ 3 * (x₂ - x₁) + 3 ≤ m ∧ 15 ≤ m ∧ 15 ≤ L := by
  set w₁ : ℕ → Bool := fun k => (iterShortcut k x₁ % 2 == 1)
  set w₂ : ℕ → Bool := fun k => (iterShortcut k x₂ % 2 == 1)
  have hL2 : 2 ≤ L := by
    by_contra hlt2
    have hL_cases : L = 0 ∨ L = 1 := by omega
    rcases hL_cases with rfl | rfl
    · simp [iterShortcut] at heq; omega
    · have hw1_0 : w₁ 0 = true := by
        have h1 := hs1 1 le_rfl le_rfl
        rw [onesTotal_succ] at h1
        cases h0 : w₁ 0 <;> simp [onesTotal, h0] at h1 ⊢
      have hw2_0 : w₂ 0 = true := by
        have h2 := hs2 1 le_rfl le_rfl
        rw [onesTotal_succ] at h2
        cases h0 : w₂ 0 <;> simp [onesTotal, h0] at h2 ⊢
      have hx1_ne : ¬ x₁ % 2 = 0 := by
        have h0 : (iterShortcut 0 x₁ % 2 == 1) = true := hw1_0
        simpa [iterShortcut] using h0
      have hx2_ne : ¬ x₂ % 2 = 0 := by
        have h0 : (iterShortcut 0 x₂ % 2 == 1) = true := hw2_0
        simpa [iterShortcut] using h0
      simp only [iterShortcut, shortcutStep, hx1_ne, hx2_ne, ↓reduceIte] at heq
      omega
  have hx1_mod : x₁ % 4 = 3 := strictBallot_mod_four_eq_three hL2 hs1
  have hx2_mod : x₂ % 4 = 3 := strictBallot_mod_four_eq_three hL2 hs2
  have hdvd4 : 4 ∣ (x₂ - x₁) := by omega
  have hdiff4 : 4 ≤ x₂ - x₁ := by omega
  have htel1 : 2 ^ L * iterShortcut L x₁ = 3 ^ m * x₁ + wordC L w₁ := by
    simpa [w₁, hm1] using iterShortcut_block_eq L x₁
  have htel2 : 2 ^ L * iterShortcut L x₂ = 3 ^ m * x₂ + wordC L w₂ := by
    simpa [w₂, hm2] using iterShortcut_block_eq L x₂
  have hdiff_eq : 3 ^ m * (x₂ - x₁) + wordC L w₂ = wordC L w₁ := by
    have hmul : 3 ^ m * x₁ + wordC L w₁ = 3 ^ m * x₂ + wordC L w₂ := by
      rw [← htel1, ← htel2, heq]
    have hx_sub : 3 ^ m * (x₂ - x₁) + 3 ^ m * x₁ = 3 ^ m * x₂ := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hlt.le]
    omega
  have hL1 : 1 ≤ L := by omega
  have hw2_0 : w₂ 0 = true := (fiberCollapse_leading_two_ones hL2 hs2).1
  have hC2_pos : 1 ≤ wordC L w₂ := wordC_ge_one_of_w_zero hw2_0 L hL1
  have hC1_up : 3 * wordC L w₁ ≤ m * 3 ^ m := by
    simpa [w₁, hm1] using strictBallotWord_three_mul_wordC_le hs1
  have hm_pos : 0 < 3 ^ m := pow_pos (by decide) m
  have hboot : 3 * (x₂ - x₁) * 3 ^ m < m * 3 ^ m := by
    calc
      3 * (x₂ - x₁) * 3 ^ m < 3 * (3 ^ m * (x₂ - x₁) + wordC L w₂) := by
        have : 3 * (x₂ - x₁) * 3 ^ m = 3 * (3 ^ m * (x₂ - x₁)) := by ring
        omega
      _ = 3 * wordC L w₁ := by rw [hdiff_eq]
      _ ≤ m * 3 ^ m := hC1_up
  have hm_boot : 3 * (x₂ - x₁) < m := Nat.lt_of_mul_lt_mul_right hboot
  have hm3 : 3 ≤ m := by omega
  have hC2_lo : 3 ^ m ≤ wordC L w₂ + 2 ^ m := by
    simpa [w₂, hm2] using three_pow_le_wordC_add_two_pow L w₂
  have h3_2m : 3 * 2 ^ m < 3 ^ m := fiberCollapse_three_mul_two_pow_lt_three_pow hm3
  have h3C2 : 2 * 3 ^ m < 3 * wordC L w₂ := by omega
  have hsharp_mul : (3 * (x₂ - x₁) + 2) * 3 ^ m < m * 3 ^ m := by
    calc
      (3 * (x₂ - x₁) + 2) * 3 ^ m
          = 3 * (3 ^ m * (x₂ - x₁)) + 2 * 3 ^ m := by ring
      _ < 3 * (3 ^ m * (x₂ - x₁)) + 3 * wordC L w₂ := Nat.add_lt_add_left h3C2 _
      _ = 3 * (3 ^ m * (x₂ - x₁) + wordC L w₂) := by ring
      _ = 3 * wordC L w₁ := by rw [hdiff_eq]
      _ ≤ m * 3 ^ m := hC1_up
  have hsharp : 3 * (x₂ - x₁) + 2 < m := Nat.lt_of_mul_lt_mul_right hsharp_mul
  have hgap : 3 * (x₂ - x₁) + 3 ≤ m := by omega
  have hm15 : 15 ≤ m := by omega
  have hm_le_L : m ≤ L := by
    rw [← hm1]
    exact strictBallot_onesTotal_le L w₁
  exact ⟨hdvd4, hgap, hm15, le_trans hm15 hm_le_L⟩

/-! ## 3. Universal `m ≤ 14` Injectivity vs. `> 2^42` Equal-Weight Collision Pinch -/

/-- Universal `3`-adic injectivity for `m ≤ 14`: for every horizon `L : ℕ` and every odd-step weight
`m ≤ 14`, `w ↦ wordC L w % 3^m` is injective on length-`L` strict forward-ballot words. -/
theorem strictBallotWord_wordC_mod_three_pow_injective_of_le_fourteen
    {L m : ℕ} (hm : m ≤ 14) {w₁ w₂ : ℕ → Bool}
    (hs1 : IsStrictBallotWord L w₁) (hs2 : IsStrictBallotWord L w₂)
    (hm1 : onesTotal L w₁ = m) (hm2 : onesTotal L w₂ = m)
    (hmod : wordC L w₁ % 3 ^ m = wordC L w₂ % 3 ^ m) :
    ∀ k : ℕ, k < L → w₁ k = w₂ k := by
  cases L with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ L' =>
      set L := L' + 1
      obtain ⟨x₁, ⟨hx1_ico, hx1_par⟩, _⟩ :=
        shell_parity_word_exists_unique 0 L (fun i : Fin L => w₁ i.1)
      obtain ⟨x₂, ⟨hx2_ico, hx2_par⟩, _⟩ :=
        shell_parity_word_exists_unique 0 L (fun i : Fin L => w₂ i.1)
      have hx1_lt : x₁ < 2 ^ L := by simpa using (Finset.mem_Ico.mp hx1_ico).2
      have hx2_lt : x₂ < 2 ^ L := by simpa using (Finset.mem_Ico.mp hx2_ico).2
      set v₁ : ℕ → Bool := fun k => (iterShortcut k x₁ % 2 == 1)
      set v₂ : ℕ → Bool := fun k => (iterShortcut k x₂ % 2 == 1)
      have hv1_eq : ∀ k < L, v₁ k = w₁ k := fun k hk => hx1_par ⟨k, hk⟩
      have hv2_eq : ∀ k < L, v₂ k = w₂ k := fun k hk => hx2_par ⟨k, hk⟩
      have hvs1 : IsStrictBallotWord L v₁ := isStrictBallotWord_congr (fun k hk => (hv1_eq k hk).symm) hs1
      have hvs2 : IsStrictBallotWord L v₂ := isStrictBallotWord_congr (fun k hk => (hv2_eq k hk).symm) hs2
      have hvm1 : onesTotal L v₁ = m := by rw [onesTotal_congr hv1_eq, hm1]
      have hvm2 : onesTotal L v₂ = m := by rw [onesTotal_congr hv2_eq, hm2]
      have hvmod : wordC L v₁ % 3 ^ m = wordC L v₂ % 3 ^ m := by
        rw [wordC_congr hv1_eq, wordC_congr hv2_eq]
        exact hmod
      have hy_eq : iterShortcut L x₁ = iterShortcut L x₂ :=
        (equalWeight_iterShortcut_eq_iff_wordC_mod_three_pow hx1_lt hx2_lt hvm1 hvm2).mpr hvmod
      have hx_eq : x₁ = x₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h12 | h21
        · obtain ⟨_, _, hm15, _⟩ :=
            strictBallot_equalWeight_collision_gap_bound h12 hvs1 hvs2 hvm1 hvm2 hy_eq
          omega
        · obtain ⟨_, _, hm15, _⟩ :=
            strictBallot_equalWeight_collision_gap_bound h21 hvs2 hvs1 hvm2 hvm1 hy_eq.symm
          omega
      subst hx_eq
      intro k hk
      rw [← hv1_eq k hk, ← hv2_eq k hk]

/-- Computable linear-time strict forward-ballot scanner starting from arbitrary offset power pair
`(p2, p3)`. -/
def checkStrictBallotAux : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | r + 1, cur, p2, p3 =>
      let b := cur % 2 == 1
      let np2 := 2 * p2
      let np3 := if b then 3 * p3 else p3
      decide (np2 < np3) && checkStrictBallotAux r (shortcutStep cur) np2 np3

private lemma checkStrictBallotAux_iff_from (x₀ : ℕ) :
    ∀ (r t₀ : ℕ),
      checkStrictBallotAux r (iterShortcut t₀ x₀) (2 ^ t₀)
        (3 ^ onesTotal t₀ (fun k => (iterShortcut k x₀ % 2 == 1))) = true ↔
        ∀ k : ℕ, 1 ≤ k → k ≤ r →
          2 ^ (t₀ + k) < 3 ^ onesTotal (t₀ + k) (fun k => (iterShortcut k x₀ % 2 == 1))
  | 0, t₀ => by
      simp [checkStrictBallotAux]
      omega
  | r + 1, t₀ => by
      set w : ℕ → Bool := fun k => (iterShortcut k x₀ % 2 == 1)
      have hsucc_2 : 2 * 2 ^ t₀ = 2 ^ (t₀ + 1) := by rw [pow_succ']
      have hsucc_3 :
          (if (iterShortcut t₀ x₀ % 2 == 1) then 3 * 3 ^ onesTotal t₀ w else 3 ^ onesTotal t₀ w) =
            3 ^ onesTotal (t₀ + 1) w := by
        rw [onesTotal_succ]
        change (if w t₀ = true then 3 * 3 ^ onesTotal t₀ w else 3 ^ onesTotal t₀ w) = _
        cases hwt : w t₀
        · simp
        · simp [pow_succ']
      have ih := checkStrictBallotAux_iff_from x₀ r (t₀ + 1)
      rw [iterShortcut_succ_right] at ih
      unfold checkStrictBallotAux
      simp only [Bool.and_eq_true, decide_eq_true_eq, hsucc_2]
      change (2 ^ (t₀ + 1) < (if w t₀ = true then 3 * 3 ^ onesTotal t₀ w else 3 ^ onesTotal t₀ w) ∧
          checkStrictBallotAux r (shortcutStep (iterShortcut t₀ x₀)) (2 ^ (t₀ + 1))
            (if w t₀ = true then 3 * 3 ^ onesTotal t₀ w else 3 ^ onesTotal t₀ w) = true) ↔ _
      rw [hsucc_3, ih]
      constructor
      · rintro ⟨h1, htail⟩ k hk1 hkr
        rcases eq_or_lt_of_le hk1 with rfl | hk2
        · exact h1
        · have hsub := htail (k - 1) (by omega) (by omega)
          rwa [show t₀ + 1 + (k - 1) = t₀ + k by omega] at hsub
      · intro hall
        refine ⟨hall 1 le_rfl (by omega), fun k hk1 hkr => ?_⟩
        have hk := hall (k + 1) (by omega) (by omega)
        rwa [show t₀ + (k + 1) = t₀ + 1 + k by omega] at hk

private lemma isStrictBallotWord_of_checkStrictBallotAux {L x₀ : ℕ}
    (hc : checkStrictBallotAux L x₀ 1 1 = true) :
    IsStrictBallotWord L (fun k => (iterShortcut k x₀ % 2 == 1)) := by
  have h := (checkStrictBallotAux_iff_from x₀ L 0).mp (by simpa [iterShortcut, onesTotal] using hc)
  intro t ht1 htL
  simpa using h t ht1 htL

/-- Explicit `> 2^42 > 2^27` counterexample to global strict-ballot `wordC L w % 3^m` injectivity:
the `[2^42, 2^43)` pair `(7546248626171, 7546248626175)` (`x₂ - x₁ = 4`) hits equal output
`19626209408962` at horizon `L = 43` with equal odd weight `m = 28`, distinct parity words, and
`wordC 43 w₁ % 3^28 = wordC 43 w₂ % 3^28`. -/
theorem exists_gt_two_pow_42_equalWeight_strictBallot_collision :
    ∃ x₁ x₂ : ℕ,
      2 ^ 27 < 2 ^ 42 ∧ 2 ^ 42 ≤ x₁ ∧ x₁ < x₂ ∧ x₂ < 2 ^ 43 ∧ x₂ - x₁ = 4 ∧
      x₁ ∈ ballotWitnessFinset (2 ^ 42) (2 ^ 43) 43 ∧
      x₂ ∈ ballotWitnessFinset (2 ^ 42) (2 ^ 43) 43 ∧
      let w₁ : ℕ → Bool := fun k => (iterShortcut k x₁ % 2 == 1)
      let w₂ : ℕ → Bool := fun k => (iterShortcut k x₂ % 2 == 1)
      onesTotal 43 w₁ = 28 ∧ onesTotal 43 w₂ = 28 ∧
      iterShortcut 43 x₁ = 19626209408962 ∧ iterShortcut 43 x₂ = 19626209408962 ∧
      (∃ k < 43, w₁ k ≠ w₂ k) ∧
      wordC 43 w₁ % 3 ^ 28 = wordC 43 w₂ % 3 ^ 28 := by
  refine ⟨7546248626171, 7546248626175, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · have hc1 : checkStrictBallotAux 43 7546248626171 1 1 = true := by decide
    have hst1 := isStrictBallotWord_of_checkStrictBallotAux hc1
    rw [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by decide, by decide⟩,
      (isBallotCongruenceWitness_iff_isStrictBallotWord 43 7546248626171).mpr hst1⟩
  · have hc2 : checkStrictBallotAux 43 7546248626175 1 1 = true := by decide
    have hst2 := isStrictBallotWord_of_checkStrictBallotAux hc2
    rw [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by decide, by decide⟩,
      (isBallotCongruenceWitness_iff_isStrictBallotWord 43 7546248626175).mpr hst2⟩
  · have hm1 : onesTotal 43 (fun k => (iterShortcut k 7546248626171 % 2 == 1)) = 28 := by decide
    have hm2 : onesTotal 43 (fun k => (iterShortcut k 7546248626175 % 2 == 1)) = 28 := by decide
    have hy1 : iterShortcut 43 7546248626171 = 19626209408962 := by decide
    have hy2 : iterShortcut 43 7546248626175 = 19626209408962 := by decide
    have hne2 : (iterShortcut 2 7546248626171 % 2 == 1) ≠
        (iterShortcut 2 7546248626175 % 2 == 1) := by decide
    have hx1_lt : (7546248626171 : ℕ) < 2 ^ 43 := by decide
    have hx2_lt : (7546248626175 : ℕ) < 2 ^ 43 := by decide
    have hmod :=
      (equalWeight_iterShortcut_eq_iff_wordC_mod_three_pow hx1_lt hx2_lt hm1 hm2).mp
        (hy1.trans hy2.symm)
    exact ⟨hm1, hm2, hy1, hy2, ⟨2, by decide, hne2⟩, hmod⟩

/-! ## 4. Wall-1 `k = 1` Monochromatic Weight Lock & Linear `≤ 2 * B` Fiber Collapse -/

/-- Exact Wall-1 output fiber in dyadic shell `[2^B, 2^(B+1))` mapping to `y` at horizon
`21 * B`. -/
noncomputable def wall1OutputFiber (B y : ℕ) : Finset ℕ :=
  (ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B)).filter
    (fun x₀ => iterShortcut (21 * B) x₀ = y)

private lemma fiberCollapse_wall1_band_monochromatic {B x₀ : ℕ} (hB : 6 ≤ B)
    (hx : x₀ ∈ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B)) :
    let m := onesTotal (21 * B) (fun j => (iterShortcut j x₀ % 2 == 1))
    3 ^ m < 2 ^ (20 * B) * iterShortcut (21 * B) x₀ ∧
      2 ^ (20 * B) * iterShortcut (21 * B) x₀ < 3 ^ (m + 1) := by
  have hk1 : 1 < 2 ^ (20 * B) := by
    have h1 : 1 ≤ 20 * B := by omega
    exact one_lt_pow₀ (by norm_num) (by omega)
  have hx' : x₀ ∈ ballotWitnessFinset (1 * 2 ^ B) ((1 + 1) * 2 ^ B) (21 * B) := by
    simpa [one_mul, pow_succ', two_mul] using hx
  have hband := translated_shell_three_adic_band_localisation B 1 x₀ hB hk1 hx'
  simpa [pow_succ'] using hband

/-- Every Wall-1 output fiber in `[2^B, 2^(B+1))` (`6 ≤ B`) is monochromatic in odd-step weight `m`
and collapses to cardinality `≤ 2 * B`. -/
theorem wall1OutputFiber_monochromatic_and_card_le {B : ℕ} (hB : 6 ≤ B) :
    (∀ y x₁ x₂ : ℕ, x₁ ∈ wall1OutputFiber B y → x₂ ∈ wall1OutputFiber B y →
      onesTotal (21 * B) (fun k => (iterShortcut k x₁ % 2 == 1)) =
        onesTotal (21 * B) (fun k => (iterShortcut k x₂ % 2 == 1))) ∧
    (∀ y : ℕ, (wall1OutputFiber B y).card ≤ 2 * B) ∧
    (ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B)).card ≤
      2 * B * ((ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B)).image
        (iterShortcut (21 * B))).card := by
  have hmono :
      ∀ y x₁ x₂ : ℕ, x₁ ∈ wall1OutputFiber B y → x₂ ∈ wall1OutputFiber B y →
        onesTotal (21 * B) (fun k => (iterShortcut k x₁ % 2 == 1)) =
          onesTotal (21 * B) (fun k => (iterShortcut k x₂ % 2 == 1)) := by
    intro y x₁ x₂ hx1 hx2
    rw [wall1OutputFiber, Finset.mem_filter] at hx1 hx2
    obtain ⟨hlo1, hhi1⟩ := fiberCollapse_wall1_band_monochromatic hB hx1.1
    obtain ⟨hlo2, hhi2⟩ := fiberCollapse_wall1_band_monochromatic hB hx2.1
    rw [hx1.2] at hlo1 hhi1
    rw [hx2.2] at hlo2 hhi2
    set m₁ := onesTotal (21 * B) (fun k => (iterShortcut k x₁ % 2 == 1))
    set m₂ := onesTotal (21 * B) (fun k => (iterShortcut k x₂ % 2 == 1))
    have hlt1 : 3 ^ m₁ < 3 ^ (m₂ + 1) := lt_trans hlo1 hhi2
    have hlt2 : 3 ^ m₂ < 3 ^ (m₁ + 1) := lt_trans hlo2 hhi1
    have hle1 : m₁ < m₂ + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hlt1
    have hle2 : m₂ < m₁ + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hlt2
    omega
  have hcard : ∀ y : ℕ, (wall1OutputFiber B y).card ≤ 2 * B := by
    intro y
    by_cases hne : (wall1OutputFiber B y).Nonempty
    · set F := wall1OutputFiber B y
      set xmin := F.min' hne
      have hxmin_mem : xmin ∈ F := F.min'_mem hne
      have hL2 : 2 ≤ 21 * B := by omega
      have hxmin_strict :
          IsStrictBallotWord (21 * B) (fun k => (iterShortcut k xmin % 2 == 1)) := by
        have h1 := (Finset.mem_filter.mp hxmin_mem).1
        rw [ballotWitnessFinset, Finset.mem_filter] at h1
        exact (isBallotCongruenceWitness_iff_isStrictBallotWord (21 * B) xmin).mp h1.2
      have hxmin_mod : xmin % 4 = 3 := strictBallot_mod_four_eq_three hL2 hxmin_strict
      have hxmin_y : iterShortcut (21 * B) xmin = y := (Finset.mem_filter.mp hxmin_mem).2
      have hinj_map : ∀ x ∈ F, (x - xmin) / 4 ∈ Finset.range (2 * B) := by
        intro x hx
        rw [Finset.mem_range]
        by_cases heq_x : x = xmin
        · subst heq_x; simp; omega
        · have hle_x : xmin ≤ x := F.min'_le x hx
          have hlt_x : xmin < x := lt_of_le_of_ne hle_x (Ne.symm heq_x)
          have hx_strict :
              IsStrictBallotWord (21 * B) (fun k => (iterShortcut k x % 2 == 1)) := by
            have h1 := (Finset.mem_filter.mp hx).1
            rw [ballotWitnessFinset, Finset.mem_filter] at h1
            exact (isBallotCongruenceWitness_iff_isStrictBallotWord (21 * B) x).mp h1.2
          have hm_eq := hmono y xmin x hxmin_mem hx
          set m := onesTotal (21 * B) (fun k => (iterShortcut k x % 2 == 1))
          have hy_eq : iterShortcut (21 * B) xmin = iterShortcut (21 * B) x := by
            rw [hxmin_y, (Finset.mem_filter.mp hx).2]
          obtain ⟨_, hgap, _, _⟩ :=
            strictBallot_equalWeight_collision_gap_bound hlt_x hxmin_strict hx_strict hm_eq rfl hy_eq
          have hm_le : m ≤ 21 * B := strictBallot_onesTotal_le (21 * B) _
          omega
      have hcard_le : F.card ≤ (Finset.range (2 * B)).card := by
        refine Finset.card_le_card_of_injOn (fun x => (x - xmin) / 4) hinj_map ?_
        intro x₁ hx1 x₂ hx2 heq
        have hle1 : xmin ≤ x₁ := F.min'_le x₁ hx1
        have hle2 : xmin ≤ x₂ := F.min'_le x₂ hx2
        have hs1 : IsStrictBallotWord (21 * B) (fun k => (iterShortcut k x₁ % 2 == 1)) := by
          have h1 := (Finset.mem_filter.mp hx1).1
          rw [ballotWitnessFinset, Finset.mem_filter] at h1
          exact (isBallotCongruenceWitness_iff_isStrictBallotWord (21 * B) x₁).mp h1.2
        have hs2 : IsStrictBallotWord (21 * B) (fun k => (iterShortcut k x₂ % 2 == 1)) := by
          have h1 := (Finset.mem_filter.mp hx2).1
          rw [ballotWitnessFinset, Finset.mem_filter] at h1
          exact (isBallotCongruenceWitness_iff_isStrictBallotWord (21 * B) x₂).mp h1.2
        have hmod1 : x₁ % 4 = 3 := strictBallot_mod_four_eq_three hL2 hs1
        have hmod2 : x₂ % 4 = 3 := strictBallot_mod_four_eq_three hL2 hs2
        have hsub1 : (x₁ - xmin) % 4 = 0 := by omega
        have hsub2 : (x₂ - xmin) % 4 = 0 := by omega
        have heq_sub : x₁ - xmin = x₂ - xmin := by
          dsimp only at heq
          have hd1 := Nat.div_add_mod (x₁ - xmin) 4
          have hd2 := Nat.div_add_mod (x₂ - xmin) 4
          rw [heq] at hd1
          omega
        omega
      simpa using hcard_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  have hglobal :
      (ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B)).card ≤
        2 * B * ((ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B)).image
          (iterShortcut (21 * B))).card := by
    set Sset := ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B)
    have hsplit : Sset = (Sset.image (iterShortcut (21 * B))).biUnion (wall1OutputFiber B) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_image, wall1OutputFiber, Finset.mem_filter]
      constructor
      · intro hx
        exact ⟨iterShortcut (21 * B) x, ⟨x, hx, rfl⟩, hx, rfl⟩
      · rintro ⟨y, _hy, hx, _hxy⟩
        exact hx
    calc
      Sset.card = ((Sset.image (iterShortcut (21 * B))).biUnion (wall1OutputFiber B)).card := by
        rw [← hsplit]
      _ ≤ ∑ y ∈ Sset.image (iterShortcut (21 * B)), (wall1OutputFiber B y).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ Sset.image (iterShortcut (21 * B)), (2 * B) :=
        Finset.sum_le_sum fun y _hy => hcard y
      _ = 2 * B * (Sset.image (iterShortcut (21 * B))).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact ⟨hmono, hcard, hglobal⟩

/-- **Principal Declaration `#577` (`StrictBallotThreeAdicFiberCollapseAndCollisionPinchCore`):**
Zero-premise unconditional theorem unifying:
1. Opposite-sign mod-`4` strict-ballot phase lock (`x₀ % 4 = 3` vs `x₀ % 4 = 1`, `2 ≤ L`).
2. Zero-wrap equal-weight collision equivalence (`x₁, x₂ < 2^L`) and universal carry-sandwich
   collision gap law (`4 ∣ (x₂ - x₁)`, `3 * (x₂ - x₁) + 3 ≤ m`, `15 ≤ m`, `15 ≤ L`).
3. Sharp weight threshold: universal strict-ballot `wordC L w % 3^m` injectivity for `m ≤ 14`
   contrasted against an explicit `> 2^42 > 2^27` equal-weight strict-ballot collision in
   `[2^42, 2^43)` at `(L = 43, m = 28)`.
4. Wall-1 `k = 1` (`6 ≤ B`) monochromatic odd-weight fiber lock and linear `≤ 2 * B` fiber collapse. -/
theorem strict_ballot_three_adic_fiber_collapse_and_collision_pinch :
    ((∀ {L x₀ : ℕ}, 2 ≤ L →
        IsStrictBallotWord L (fun k => (iterShortcut k x₀ % 2 == 1)) → x₀ % 4 = 3) ∧
      (∀ {L x₀ : ℕ}, 2 ≤ L →
        IsStrictBallotWord L (fun k => (iterMinusShortcut k x₀ % 2 == 1)) → x₀ % 4 = 1)) ∧
    ((∀ {L x₁ x₂ m : ℕ}, x₁ < 2 ^ L → x₂ < 2 ^ L →
        onesTotal L (fun k => (iterShortcut k x₁ % 2 == 1)) = m →
        onesTotal L (fun k => (iterShortcut k x₂ % 2 == 1)) = m →
        (iterShortcut L x₁ = iterShortcut L x₂ ↔
          wordC L (fun k => (iterShortcut k x₁ % 2 == 1)) % 3 ^ m =
            wordC L (fun k => (iterShortcut k x₂ % 2 == 1)) % 3 ^ m)) ∧
      (∀ {L x₁ x₂ m : ℕ}, x₁ < x₂ →
        IsStrictBallotWord L (fun k => (iterShortcut k x₁ % 2 == 1)) →
        IsStrictBallotWord L (fun k => (iterShortcut k x₂ % 2 == 1)) →
        onesTotal L (fun k => (iterShortcut k x₁ % 2 == 1)) = m →
        onesTotal L (fun k => (iterShortcut k x₂ % 2 == 1)) = m →
        iterShortcut L x₁ = iterShortcut L x₂ →
        4 ∣ (x₂ - x₁) ∧ 3 * (x₂ - x₁) + 3 ≤ m ∧ 15 ≤ m ∧ 15 ≤ L)) ∧
    ((∀ {L m : ℕ}, m ≤ 14 → ∀ {w₁ w₂ : ℕ → Bool},
        IsStrictBallotWord L w₁ → IsStrictBallotWord L w₂ →
        onesTotal L w₁ = m → onesTotal L w₂ = m →
        wordC L w₁ % 3 ^ m = wordC L w₂ % 3 ^ m → ∀ k < L, w₁ k = w₂ k) ∧
      ∃ x₁ x₂ : ℕ,
        2 ^ 27 < 2 ^ 42 ∧ 2 ^ 42 ≤ x₁ ∧ x₁ < x₂ ∧ x₂ < 2 ^ 43 ∧ x₂ - x₁ = 4 ∧
        x₁ ∈ ballotWitnessFinset (2 ^ 42) (2 ^ 43) 43 ∧
        x₂ ∈ ballotWitnessFinset (2 ^ 42) (2 ^ 43) 43 ∧
        let w₁ : ℕ → Bool := fun k => (iterShortcut k x₁ % 2 == 1)
        let w₂ : ℕ → Bool := fun k => (iterShortcut k x₂ % 2 == 1)
        onesTotal 43 w₁ = 28 ∧ onesTotal 43 w₂ = 28 ∧
        iterShortcut 43 x₁ = 19626209408962 ∧ iterShortcut 43 x₂ = 19626209408962 ∧
        (∃ k < 43, w₁ k ≠ w₂ k) ∧
        wordC 43 w₁ % 3 ^ 28 = wordC 43 w₂ % 3 ^ 28) ∧
    (∀ {B : ℕ}, 6 ≤ B →
      (∀ y x₁ x₂ : ℕ, x₁ ∈ wall1OutputFiber B y → x₂ ∈ wall1OutputFiber B y →
        onesTotal (21 * B) (fun k => (iterShortcut k x₁ % 2 == 1)) =
          onesTotal (21 * B) (fun k => (iterShortcut k x₂ % 2 == 1))) ∧
      (∀ y : ℕ, (wall1OutputFiber B y).card ≤ 2 * B) ∧
      (ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B)).card ≤
        2 * B * ((ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B)).image
          (iterShortcut (21 * B))).card) :=
  ⟨⟨@strictBallot_mod_four_eq_three, @minusStrictBallot_mod_four_eq_one⟩,
   ⟨@equalWeight_iterShortcut_eq_iff_wordC_mod_three_pow,
    @strictBallot_equalWeight_collision_gap_bound⟩,
   ⟨@strictBallotWord_wordC_mod_three_pow_injective_of_le_fourteen,
    exists_gt_two_pow_42_equalWeight_strictBallot_collision⟩,
   @wall1OutputFiber_monochromatic_and_card_le⟩

end CollatzAnalytic.StrictBallotThreeAdicFiberCollapseAndCollisionPinchCore

-- APAF Bioinformatics | StrictBallotThreeAdicFiberCollapseAndCollisionPinchCore.lean | Approved | 2026-12-18