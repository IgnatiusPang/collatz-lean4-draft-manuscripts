/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.Nat.Fib.Basic
import CollatzAnalytic.BackwardPreimageHalfBitAndThreeAdicPhaseLockCore
import CollatzAnalytic.DiophantineBallotExitDropAndPolylogTotalStoppingCore

/-!
# Backward-Preimage Half-Fibonacci Floor, Bipartite `1`-Basin Duality, & Wall-1 Absorption (`#578`)

Establishes the unconditional (`0`-premise) lower-envelope dual to `#576`'s upper preimage
rigidity theorem, the sign-asymmetric `1`-basin topology between `3x + 1` and `3x - 1`, and the
backward-basin dyadic shell absorption upgrade of Wall 1 (`#562` / `#573`):

1. **`Fin 27` Super-Additive Transfer, Half-Speed Fibonacci Floor, & `L ≥ 9` Permanent Jump:**
   Formalises the exact `mod 27` backward lower-envelope operator `loMod27` and its
   `0 mod 3`-homogenised minorant `loMod27Zero` (evaluated linearly via memoised `List ℕ` vectors).
   Super-additivity of `stepLoMod27Zero` paired with finite `Fin 27` certificates proves:
   - `∀ L y : ℕ, y % 3 ≠ 0 → Nat.fib (L / 2 + 2) ≤ (shortcutPreimages L y).card`,
   - exact saturation `card = Nat.fib (L / 2 + 2)` at `(0..3, 1)`, `(4, 5)`, `(5, 7)`, `(6, 7)`, `(8, 25)`,
   - strict odd jump at `L = 7` (`∀ y, y % 3 ≠ 0 → Nat.fib 5 < (shortcutPreimages 7 y).card`, `(7, 7) -> 6`),
   - permanent strict jump `Nat.fib (L / 2 + 2) < (shortcutPreimages L y).card` for all `9 ≤ L`
     and `y % 3 ≠ 0` (witnessed by `(9, 25) -> 10` and `(10, 34) -> 14`).
2. **Sign-Asymmetric Ground-State `1`-Basin Decomposition (`1 ↔ 2` Bipartite vs. `1 → 1` Fixed):**
   Defines `minusShortcutPreimages L y` (`1 ≤ y`, `1 ≤ x₀`), proving completeness, `y % 3 = 1`
   branching, and `{2^L * y}` unbranched `0 mod 3` rays. Contrasts `3x - 1`'s nested cumulative
   layers `minusShortcutPreimages L 1 ⊂ minusShortcutPreimages (L + 1) 1` directly against
   `3x + 1`'s bipartite `1 ↔ 2` period-`2` decomposition: adjacent layers are disjoint, parity-`2`
   layers nest (`shortcutPreimages L 1 ⊂ shortcutPreimages (L + 2) 1`), and `cumShortcutBasinOne L`
   equals `{x₀ | ∃ t ≤ L, iterShortcut t x₀ = 1}` with exact additive cardinality (`1 ≤ L`).
3. **Polylogarithmic Backward-Basin Dyadic Shell Absorption Upgrade of Wall 1 (`#562` / `#573`):**
   Every Wall-1 proof (`LinearHorizonBallotDisjoint (fun B => 21 * B) B₀` plus finite drop
   verification below `2 ^ max B₀ B_poly`) unconditionally yields `1 ≤ C_tot` absorbing every
   dyadic shell `[2^B, 2^(B+1))` into `cumShortcutBasinOne (C_tot * (B + 1) ^ 11)`, whereas for
   `3x - 1` every shell `B ≥ 5` contains distinct permanent `1`-basin escapees `5 * 2^(B - 2)` and
   `17 * 2^(B - 4)` outside `minusShortcutPreimages L 1` for all `L : ℕ`.
-/

namespace CollatzAnalytic.BackwardPreimageHalfFibonacciFloorAndBipartiteBasinCore

open scoped BigOperators Classical
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.CarryActiveDensityBallotBridge
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.PuncturedShellLagariasUnificationCore
open CollatzAnalytic.DiophantineBallotExitDropAndPolylogTotalStoppingCore
open CollatzAnalytic.BackwardPreimageHalfBitAndThreeAdicPhaseLockCore

/-! ## 1. `Fin 27` Super-Additive Transfer & Half-Speed Fibonacci Lower Floor -/

/-- One-step `mod 27` backward lower-bound operator keeping `1` on multiples of `3`. -/
def stepLoMod27 (v : Fin 27 → ℕ) (r : Fin 27) : ℕ :=
  if r.1 % 3 = 0 then 1
  else if r.1 % 3 = 1 then v ⟨(2 * r.1) % 27, Nat.mod_lt _ (by decide)⟩
  else
    let b := (2 * r.1 - 1) / 3
    v ⟨(2 * r.1) % 27, Nat.mod_lt _ (by decide)⟩ +
      min (min (v ⟨b % 27, Nat.mod_lt _ (by decide)⟩)
               (v ⟨(b + 9) % 27, Nat.mod_lt _ (by decide)⟩))
          (v ⟨(b + 18) % 27, Nat.mod_lt _ (by decide)⟩)

/-- `L`-step iterated `mod 27` backward lower-bound vector initialised at `1`. -/
def loMod27 : ℕ → Fin 27 → ℕ
  | 0 => fun _ => 1
  | L + 1 => stepLoMod27 (loMod27 L)

/-- Homogenised `mod 27` backward lower-bound operator zeroing out `0 mod 3` entries. -/
def stepLoMod27Zero (v : Fin 27 → ℕ) (r : Fin 27) : ℕ :=
  if r.1 % 3 = 0 then 0
  else if r.1 % 3 = 1 then v ⟨(2 * r.1) % 27, Nat.mod_lt _ (by decide)⟩
  else
    let b := (2 * r.1 - 1) / 3
    v ⟨(2 * r.1) % 27, Nat.mod_lt _ (by decide)⟩ +
      min (min (v ⟨b % 27, Nat.mod_lt _ (by decide)⟩)
               (v ⟨(b + 9) % 27, Nat.mod_lt _ (by decide)⟩))
          (v ⟨(b + 18) % 27, Nat.mod_lt _ (by decide)⟩)

/-- `L`-step iterated homogenised `mod 27` lower-bound vector initialised at `1_{% 3 ≠ 0}`. -/
def loMod27Zero : ℕ → Fin 27 → ℕ
  | 0 => fun r => if r.1 % 3 = 0 then 0 else 1
  | L + 1 => stepLoMod27Zero (loMod27Zero L)

/-- Memoised `List ℕ` evaluator for `loMod27 L`. -/
def loMod27List : ℕ → List ℕ
  | 0 => List.replicate 27 1
  | L + 1 => List.ofFn (fun r : Fin 27 => stepLoMod27 (fun i => (loMod27List L).getD i.1 0) r)

/-- Memoised `List ℕ` evaluator for `loMod27Zero L`. -/
def loMod27ZeroList : ℕ → List ℕ
  | 0 => List.ofFn (fun r : Fin 27 => if r.1 % 3 = 0 then 0 else 1)
  | L + 1 => List.ofFn (fun r : Fin 27 => stepLoMod27Zero (fun i => (loMod27ZeroList L).getD i.1 0) r)

private lemma halfFib_getD_ofFn (f : Fin 27 → ℕ) (i : Fin 27) : (List.ofFn f).getD i.1 0 = f i := by
  fin_cases i <;> rfl

private lemma loMod27List_getD (L : ℕ) (r : Fin 27) : (loMod27List L).getD r.1 0 = loMod27 L r := by
  induction L generalizing r with
  | zero => dsimp [loMod27List, loMod27]; fin_cases r <;> rfl
  | succ L ih =>
      dsimp only [loMod27List, loMod27]; rw [halfFib_getD_ofFn]
      have hfn : (fun i : Fin 27 => (loMod27List L).getD i.1 0) = loMod27 L := funext ih
      rw [hfn]

private lemma loMod27ZeroList_getD (L : ℕ) (r : Fin 27) :
    (loMod27ZeroList L).getD r.1 0 = loMod27Zero L r := by
  induction L generalizing r with
  | zero => exact halfFib_getD_ofFn _ r
  | succ L ih =>
      dsimp only [loMod27ZeroList, loMod27Zero]; rw [halfFib_getD_ofFn]
      have hfn : (fun i : Fin 27 => (loMod27ZeroList L).getD i.1 0) = loMod27Zero L := funext ih
      rw [hfn]

private lemma halfFib_min3_mono {a0 a1 a2 b0 b1 b2 : ℕ}
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) :
    min (min a0 a1) a2 ≤ min (min b0 b1) b2 := by omega

private lemma halfFib_min3_add {a0 a1 a2 b0 b1 b2 : ℕ} :
    min (min a0 a1) a2 + min (min b0 b1) b2 ≤ min (min (a0 + b0) (a1 + b1)) (a2 + b2) := by omega

private lemma stepLoMod27Zero_mono {u w : Fin 27 → ℕ} (h : ∀ r, u r ≤ w r) (r : Fin 27) :
    stepLoMod27Zero u r ≤ stepLoMod27Zero w r := by
  unfold stepLoMod27Zero
  split_ifs
  · exact le_rfl
  · exact h _
  · exact Nat.add_le_add (h _) (halfFib_min3_mono (h _) (h _) (h _))

private lemma stepLoMod27Zero_superadd (u w : Fin 27 → ℕ) (r : Fin 27) :
    stepLoMod27Zero u r + stepLoMod27Zero w r ≤ stepLoMod27Zero (fun i => u i + w i) r := by
  unfold stepLoMod27Zero
  split_ifs
  · simp
  · exact le_rfl
  · dsimp only
    calc
      u ⟨(2 * r.1) % 27, Nat.mod_lt _ (by decide)⟩ +
          min (min (u ⟨((2 * r.1 - 1) / 3) % 27, _⟩) (u ⟨((2 * r.1 - 1) / 3 + 9) % 27, _⟩))
              (u ⟨((2 * r.1 - 1) / 3 + 18) % 27, _⟩) +
        (w ⟨(2 * r.1) % 27, Nat.mod_lt _ (by decide)⟩ +
          min (min (w ⟨((2 * r.1 - 1) / 3) % 27, _⟩) (w ⟨((2 * r.1 - 1) / 3 + 9) % 27, _⟩))
              (w ⟨((2 * r.1 - 1) / 3 + 18) % 27, _⟩))
          = (u ⟨(2 * r.1) % 27, Nat.mod_lt _ (by decide)⟩ + w ⟨(2 * r.1) % 27, Nat.mod_lt _ (by decide)⟩) +
            (min (min (u ⟨((2 * r.1 - 1) / 3) % 27, _⟩) (u ⟨((2 * r.1 - 1) / 3 + 9) % 27, _⟩))
                 (u ⟨((2 * r.1 - 1) / 3 + 18) % 27, _⟩) +
             min (min (w ⟨((2 * r.1 - 1) / 3) % 27, _⟩) (w ⟨((2 * r.1 - 1) / 3 + 9) % 27, _⟩))
                 (w ⟨((2 * r.1 - 1) / 3 + 18) % 27, _⟩)) := by ring
      _ ≤ (u ⟨(2 * r.1) % 27, Nat.mod_lt _ (by decide)⟩ + w ⟨(2 * r.1) % 27, Nat.mod_lt _ (by decide)⟩) +
            min (min (u ⟨((2 * r.1 - 1) / 3) % 27, _⟩ + w ⟨((2 * r.1 - 1) / 3) % 27, _⟩)
                     (u ⟨((2 * r.1 - 1) / 3 + 9) % 27, _⟩ + w ⟨((2 * r.1 - 1) / 3 + 9) % 27, _⟩))
                (u ⟨((2 * r.1 - 1) / 3 + 18) % 27, _⟩ + w ⟨((2 * r.1 - 1) / 3 + 18) % 27, _⟩) :=
          Nat.add_le_add_left halfFib_min3_add _

private lemma stepLoMod27Zero_two_superadd (u w : Fin 27 → ℕ) (r : Fin 27) :
    stepLoMod27Zero (stepLoMod27Zero u) r + stepLoMod27Zero (stepLoMod27Zero w) r ≤
      stepLoMod27Zero (stepLoMod27Zero (fun i => u i + w i)) r :=
  le_trans (stepLoMod27Zero_superadd _ _ r)
    (stepLoMod27Zero_mono (stepLoMod27Zero_superadd u w) r)

/-- Exact pointwise domination `loMod27Zero L ≤ loMod27 L` across all horizons `L : ℕ`. -/
lemma loMod27Zero_le_loMod27 : ∀ (L : ℕ) (r : Fin 27), loMod27Zero L r ≤ loMod27 L r
  | 0, r => by simp [loMod27Zero, loMod27]; split_ifs <;> omega
  | L + 1, r => by
      have ih := loMod27Zero_le_loMod27 L
      dsimp only [loMod27Zero, loMod27]; unfold stepLoMod27Zero stepLoMod27
      split_ifs
      · exact Nat.zero_le _
      · exact ih _
      · exact Nat.add_le_add (ih _) (halfFib_min3_mono (ih _) (ih _) (ih _))

private lemma halfFib_mod27_mod3 (y : ℕ) : (y % 27) % 3 = y % 3 :=
  Nat.mod_mod_of_dvd y (by decide : 3 ∣ 27)

private lemma mod27_odd_child_cases {y : ℕ} (hy : y % 3 = 2) :
    let b := (2 * (y % 27) - 1) / 3
    ((2 * y - 1) / 3) % 27 = b % 27 ∨ ((2 * y - 1) / 3) % 27 = (b + 9) % 27 ∨
      ((2 * y - 1) / 3) % 27 = (b + 18) % 27 := by
  set q := y / 27; set r := y % 27; set b := (2 * r - 1) / 3
  have hy_decomp : y = 27 * q + r := (Nat.div_add_mod y 27).symm
  have hr_mod2 : r % 3 = 2 := by rw [halfFib_mod27_mod3, hy]
  have hb_eq : 3 * b + 1 = 2 * r := by omega
  set k := q / 3
  have hqr : q = 3 * k ∨ q = 3 * k + 1 ∨ q = 3 * k + 2 := by omega
  rcases hqr with h0 | h1 | h2
  · left; have hd : 2 * y - 1 = 3 * (54 * k + b) := by omega
    rw [hd, Nat.mul_div_right _ (by decide : 0 < 3)]; omega
  · right; right; have hd : 2 * y - 1 = 3 * (54 * k + (b + 18)) := by omega
    rw [hd, Nat.mul_div_right _ (by decide : 0 < 3)]; omega
  · right; left; have hd : 2 * y - 1 = 3 * (27 * (2 * k + 1) + (b + 9)) := by omega
    rw [hd, Nat.mul_div_right _ (by decide : 0 < 3)]; omega

/-- Every `L`-step backward preimage count `(shortcutPreimages L y).card` dominates `loMod27 L (y % 27)`. -/
theorem loMod27_le_shortcutPreimages_card :
    ∀ (L y : ℕ), loMod27 L ⟨y % 27, Nat.mod_lt y (by decide)⟩ ≤ (shortcutPreimages L y).card
  | 0, y => by simp [loMod27, shortcutPreimages_zero_eq]
  | L + 1, y => by
      dsimp only [loMod27]; unfold stepLoMod27
      have hy0_iff : (y % 27) % 3 = 0 ↔ y % 3 = 0 := by rw [halfFib_mod27_mod3]
      have hy1_iff : (y % 27) % 3 = 1 ↔ y % 3 = 1 := by rw [halfFib_mod27_mod3]
      have h2y_idx : (⟨(2 * (y % 27)) % 27, Nat.mod_lt _ (by decide)⟩ : Fin 27) =
          ⟨(2 * y) % 27, Nat.mod_lt _ (by decide)⟩ := by
        apply Fin.ext; dsimp only; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      by_cases hy0 : y % 3 = 0
      · simp only [hy0_iff.mpr hy0, ↓reduceIte]
        rw [shortcutPreimages_mod_three_zero_eq_singleton (L + 1) y hy0]; simp
      · rw [shortcutPreimages_card_succ]
        by_cases hy1 : y % 3 = 1
        · have hne2 : y % 3 ≠ 2 := by omega
          simp only [hy1_iff.mpr hy1, hne2, ↓reduceIte]
          rw [h2y_idx]; exact loMod27_le_shortcutPreimages_card L (2 * y)
        · have hy2 : y % 3 = 2 := by omega
          have hr0 : (y % 27) % 3 ≠ 0 := by omega
          have hr1 : (y % 27) % 3 ≠ 1 := by omega
          simp only [hr0, hr1, hy2, ↓reduceIte]
          have hev_le : loMod27 L ⟨(2 * (y % 27)) % 27, Nat.mod_lt _ (by decide)⟩ ≤
              (shortcutPreimages L (2 * y)).card := by
            rw [h2y_idx]; exact loMod27_le_shortcutPreimages_card L (2 * y)
          set b := (2 * (y % 27) - 1) / 3
          have hodd_le :
              min (min (loMod27 L ⟨b % 27, Nat.mod_lt _ (by decide)⟩)
                       (loMod27 L ⟨(b + 9) % 27, Nat.mod_lt _ (by decide)⟩))
                  (loMod27 L ⟨(b + 18) % 27, Nat.mod_lt _ (by decide)⟩) ≤
                (shortcutPreimages L ((2 * y - 1) / 3)).card := by
            rcases mod27_odd_child_cases hy2 with hc0 | hc1 | hc2
            · refine le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) ?_
              rw [show (⟨b % 27, Nat.mod_lt _ (by decide)⟩ : Fin 27) =
                ⟨((2 * y - 1) / 3) % 27, Nat.mod_lt _ (by decide)⟩ from Fin.ext hc0.symm]
              exact loMod27_le_shortcutPreimages_card L ((2 * y - 1) / 3)
            · refine le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) ?_
              rw [show (⟨(b + 9) % 27, Nat.mod_lt _ (by decide)⟩ : Fin 27) =
                ⟨((2 * y - 1) / 3) % 27, Nat.mod_lt _ (by decide)⟩ from Fin.ext hc1.symm]
              exact loMod27_le_shortcutPreimages_card L ((2 * y - 1) / 3)
            · refine le_trans (min_le_right _ _) ?_
              rw [show (⟨(b + 18) % 27, Nat.mod_lt _ (by decide)⟩ : Fin 27) =
                ⟨((2 * y - 1) / 3) % 27, Nat.mod_lt _ (by decide)⟩ from Fin.ext hc2.symm]
              exact loMod27_le_shortcutPreimages_card L ((2 * y - 1) / 3)
          exact Nat.add_le_add hev_le hodd_le

private lemma loMod27Zero_two_step_eq (L : ℕ) :
    loMod27Zero (L + 2) = stepLoMod27Zero (stepLoMod27Zero (loMod27Zero L)) := rfl

private lemma loMod27Zero_superadd_of_base {L₀ : ℕ}
    (hbase : ∀ r : Fin 27, loMod27Zero L₀ r + loMod27Zero (L₀ + 2) r ≤ loMod27Zero (L₀ + 4) r) :
    ∀ k : ℕ, ∀ r : Fin 27,
      loMod27Zero (L₀ + 2 * k) r + loMod27Zero (L₀ + 2 * (k + 1)) r ≤ loMod27Zero (L₀ + 2 * (k + 2)) r
  | 0, r => by simpa using hbase r
  | k + 1, r => by
      have ih := loMod27Zero_superadd_of_base hbase k
      rw [show L₀ + 2 * (k + 1) = (L₀ + 2 * k) + 2 by ring,
          show L₀ + 2 * (k + 1 + 1) = (L₀ + 2 * (k + 1)) + 2 by ring,
          show L₀ + 2 * (k + 1 + 2) = (L₀ + 2 * (k + 2)) + 2 by ring,
          loMod27Zero_two_step_eq, loMod27Zero_two_step_eq, loMod27Zero_two_step_eq]
      exact le_trans (stepLoMod27Zero_two_superadd _ _ r) (stepLoMod27Zero_mono (stepLoMod27Zero_mono ih) r)

private lemma loMod27Zero_strict_fib_of_base {L₀ : ℕ}
    (hsuper : ∀ r : Fin 27, loMod27Zero L₀ r + loMod27Zero (L₀ + 2) r ≤ loMod27Zero (L₀ + 4) r)
    (hfib0 : ∀ r : Fin 27, r.1 % 3 ≠ 0 → Nat.fib 15 < loMod27Zero L₀ r)
    (hfib1 : ∀ r : Fin 27, r.1 % 3 ≠ 0 → Nat.fib 16 < loMod27Zero (L₀ + 2) r) :
    ∀ k : ℕ, ∀ r : Fin 27, r.1 % 3 ≠ 0 →
      Nat.fib (k + 15) < loMod27Zero (L₀ + 2 * k) r ∧
        Nat.fib (k + 16) < loMod27Zero (L₀ + 2 * (k + 1)) r := by
  intro k
  induction k with
  | zero => intro r hr; simpa using And.intro (hfib0 r hr) (hfib1 r hr)
  | succ k ih =>
      intro r hr
      obtain ⟨hk0, hk1⟩ := ih r hr
      refine ⟨hk1, ?_⟩
      have hfib_step : Nat.fib (k + 1 + 16) = Nat.fib (k + 15) + Nat.fib (k + 16) := by
        simpa [Nat.add_assoc] using Nat.fib_add_two (n := k + 15)
      have hsup := loMod27Zero_superadd_of_base hsuper k r
      rw [show L₀ + 2 * (k + 1 + 1) = L₀ + 2 * (k + 2) by ring]
      omega

private lemma cert_loMod27List_lt_26_le :
    ∀ L : Fin 26, ∀ r : Fin 27, r.1 % 3 ≠ 0 →
      Nat.fib (L.1 / 2 + 2) ≤ (loMod27List L.1).getD r.1 0 := by decide

private lemma cert_loMod27List_seven_lt :
    ∀ r : Fin 27, r.1 % 3 ≠ 0 → Nat.fib 5 < (loMod27List 7).getD r.1 0 := by decide

private lemma cert_loMod27List_nine_to_25_lt :
    ∀ L : Fin 26, 9 ≤ L.1 → ∀ r : Fin 27, r.1 % 3 ≠ 0 →
      Nat.fib (L.1 / 2 + 2) < (loMod27List L.1).getD r.1 0 := by decide

private lemma cert_loMod27ZeroList_26_superadd :
    ∀ r : Fin 27, (loMod27ZeroList 26).getD r.1 0 + (loMod27ZeroList 28).getD r.1 0 ≤
      (loMod27ZeroList 30).getD r.1 0 := by decide

private lemma cert_loMod27ZeroList_27_superadd :
    ∀ r : Fin 27, (loMod27ZeroList 27).getD r.1 0 + (loMod27ZeroList 29).getD r.1 0 ≤
      (loMod27ZeroList 31).getD r.1 0 := by decide

private lemma cert_loMod27ZeroList_26_fib :
    ∀ r : Fin 27, r.1 % 3 ≠ 0 →
      Nat.fib 15 < (loMod27ZeroList 26).getD r.1 0 ∧
        Nat.fib 16 < (loMod27ZeroList 28).getD r.1 0 := by decide

private lemma cert_loMod27ZeroList_27_fib :
    ∀ r : Fin 27, r.1 % 3 ≠ 0 →
      Nat.fib 15 < (loMod27ZeroList 27).getD r.1 0 ∧
        Nat.fib 16 < (loMod27ZeroList 29).getD r.1 0 := by decide

/-- Universal half-Fibonacci lower floor and `L ≥ 9` permanent strict jump for every `y % 3 ≠ 0`,
paired with exact finite saturation and minimal jump witnesses. -/
theorem shortcutPreimages_half_fibonacci_floor_and_saturation :
    (∀ L y : ℕ, y % 3 ≠ 0 → Nat.fib (L / 2 + 2) ≤ (shortcutPreimages L y).card) ∧
    (∀ y : ℕ, y % 3 ≠ 0 → Nat.fib 5 < (shortcutPreimages 7 y).card) ∧
    (∀ L y : ℕ, 9 ≤ L → y % 3 ≠ 0 → Nat.fib (L / 2 + 2) < (shortcutPreimages L y).card) ∧
    ((shortcutPreimages 0 1).card = Nat.fib 2 ∧ (shortcutPreimages 1 1).card = Nat.fib 2 ∧
      (shortcutPreimages 2 1).card = Nat.fib 3 ∧ (shortcutPreimages 3 1).card = Nat.fib 3 ∧
      (shortcutPreimages 4 5).card = Nat.fib 4 ∧ (shortcutPreimages 5 7).card = Nat.fib 4 ∧
      (shortcutPreimages 6 7).card = Nat.fib 5 ∧ (shortcutPreimages 8 25).card = Nat.fib 6 ∧
      (shortcutPreimages 7 7).card = 6 ∧ (shortcutPreimages 9 25).card = 10 ∧
      (shortcutPreimages 10 34).card = 14) := by
  have hsup26 : ∀ r : Fin 27, loMod27Zero 26 r + loMod27Zero 28 r ≤ loMod27Zero 30 r := fun r => by
    have h := cert_loMod27ZeroList_26_superadd r
    rwa [loMod27ZeroList_getD, loMod27ZeroList_getD, loMod27ZeroList_getD] at h
  have hsup27 : ∀ r : Fin 27, loMod27Zero 27 r + loMod27Zero 29 r ≤ loMod27Zero 31 r := fun r => by
    have h := cert_loMod27ZeroList_27_superadd r
    rwa [loMod27ZeroList_getD, loMod27ZeroList_getD, loMod27ZeroList_getD] at h
  have hfib26 : ∀ r : Fin 27, r.1 % 3 ≠ 0 → Nat.fib 15 < loMod27Zero 26 r ∧ Nat.fib 16 < loMod27Zero 28 r :=
    fun r hr => by
      have h := cert_loMod27ZeroList_26_fib r hr
      rwa [loMod27ZeroList_getD, loMod27ZeroList_getD] at h
  have hfib27 : ∀ r : Fin 27, r.1 % 3 ≠ 0 → Nat.fib 15 < loMod27Zero 27 r ∧ Nat.fib 16 < loMod27Zero 29 r :=
    fun r hr => by
      have h := cert_loMod27ZeroList_27_fib r hr
      rwa [loMod27ZeroList_getD, loMod27ZeroList_getD] at h
  have hge9_lt : ∀ L y : ℕ, 9 ≤ L → y % 3 ≠ 0 → Nat.fib (L / 2 + 2) < (shortcutPreimages L y).card := by
    intro L y hL9 hy3
    have hry3 : (⟨y % 27, Nat.mod_lt y (by decide)⟩ : Fin 27).1 % 3 ≠ 0 := by
      dsimp only; rw [halfFib_mod27_mod3]; exact hy3
    have hcard := loMod27_le_shortcutPreimages_card L y
    rcases lt_or_ge L 26 with hlt26 | hge26
    · have hbase := cert_loMod27List_nine_to_25_lt ⟨L, hlt26⟩ hL9 ⟨y % 27, Nat.mod_lt y (by decide)⟩ hry3
      rw [loMod27List_getD] at hbase; exact lt_of_lt_of_le hbase hcard
    · rcases Nat.even_or_odd (L - 26) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have htail := (loMod27Zero_strict_fib_of_base hsup26 (fun r hr => (hfib26 r hr).1)
          (fun r hr => (hfib26 r hr).2) k ⟨y % 27, Nat.mod_lt y (by decide)⟩ hry3).1
        rw [← (by omega : L = 26 + 2 * k), ← (by omega : L / 2 + 2 = k + 15)] at htail
        exact lt_of_lt_of_le htail (le_trans (loMod27Zero_le_loMod27 L _) hcard)
      · have htail := (loMod27Zero_strict_fib_of_base hsup27 (fun r hr => (hfib27 r hr).1)
          (fun r hr => (hfib27 r hr).2) k ⟨y % 27, Nat.mod_lt y (by decide)⟩ hry3).1
        rw [← (by omega : L = 27 + 2 * k), ← (by omega : L / 2 + 2 = k + 15)] at htail
        exact lt_of_lt_of_le htail (le_trans (loMod27Zero_le_loMod27 L _) hcard)
  have hfloor : ∀ L y : ℕ, y % 3 ≠ 0 → Nat.fib (L / 2 + 2) ≤ (shortcutPreimages L y).card := by
    intro L y hy3
    rcases lt_or_ge L 26 with hlt26 | hge26
    · have hry3 : (⟨y % 27, Nat.mod_lt y (by decide)⟩ : Fin 27).1 % 3 ≠ 0 := by
        dsimp only; rw [halfFib_mod27_mod3]; exact hy3
      have hbase := cert_loMod27List_lt_26_le ⟨L, hlt26⟩ ⟨y % 27, Nat.mod_lt y (by decide)⟩ hry3
      rw [loMod27List_getD] at hbase; exact le_trans hbase (loMod27_le_shortcutPreimages_card L y)
    · exact le_of_lt (hge9_lt L y (by omega) hy3)
  have h7 : ∀ y : ℕ, y % 3 ≠ 0 → Nat.fib 5 < (shortcutPreimages 7 y).card := by
    intro y hy3
    have hry3 : (⟨y % 27, Nat.mod_lt y (by decide)⟩ : Fin 27).1 % 3 ≠ 0 := by
      dsimp only; rw [halfFib_mod27_mod3]; exact hy3
    have hbase := cert_loMod27List_seven_lt ⟨y % 27, Nat.mod_lt y (by decide)⟩ hry3
    rw [loMod27List_getD] at hbase; exact lt_of_lt_of_le hbase (loMod27_le_shortcutPreimages_card 7 y)
  have hsat :
      (shortcutPreimages 0 1).card = Nat.fib 2 ∧ (shortcutPreimages 1 1).card = Nat.fib 2 ∧
        (shortcutPreimages 2 1).card = Nat.fib 3 ∧ (shortcutPreimages 3 1).card = Nat.fib 3 ∧
        (shortcutPreimages 4 5).card = Nat.fib 4 ∧ (shortcutPreimages 5 7).card = Nat.fib 4 ∧
        (shortcutPreimages 6 7).card = Nat.fib 5 ∧ (shortcutPreimages 8 25).card = Nat.fib 6 ∧
        (shortcutPreimages 7 7).card = 6 ∧ (shortcutPreimages 9 25).card = 10 ∧
        (shortcutPreimages 10 34).card = 14 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [shortcutPreimages_card_succ, shortcutPreimages_zero_eq, Nat.fib]
  exact ⟨hfloor, h7, hge9_lt, hsat⟩

/-! ## 2. Sign-Asymmetric Ground-State `1`-Basin Duality (`1 ↔ 2` Bipartite vs. `1 → 1` Fixed) -/

/-- Exact finite set of positive `L`-step backward `iterMinusShortcut` preimages of `y` (`1 ≤ y`). -/
def minusShortcutPreimages (L y : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ L * y + 1)).filter (fun x₀ => 1 ≤ x₀ ∧ iterMinusShortcut L x₀ = y)

private lemma le_two_mul_shortcutMinusStep {n : ℕ} (hn : 1 ≤ n) : n ≤ 2 * shortcutMinusStep n := by
  unfold shortcutMinusStep; split_ifs <;> omega

private lemma le_two_pow_mul_iterMinusShortcut {x₀ : ℕ} (hx : 1 ≤ x₀) :
    ∀ L : ℕ, x₀ ≤ 2 ^ L * iterMinusShortcut L x₀
  | 0 => by simp [iterMinusShortcut]
  | L + 1 => by
      rw [iterMinusShortcut_succ_right, pow_succ]
      have hst := le_two_mul_shortcutMinusStep (iterMinusShortcut_pos hx L)
      have ih := le_two_pow_mul_iterMinusShortcut hx L
      calc
        x₀ ≤ 2 ^ L * iterMinusShortcut L x₀ := ih
        _ ≤ 2 ^ L * (2 * shortcutMinusStep (iterMinusShortcut L x₀)) := Nat.mul_le_mul_left _ hst
        _ = 2 ^ L * 2 * shortcutMinusStep (iterMinusShortcut L x₀) := by ring

/-- Exact backward preimage completeness for `3x - 1` (`1 ≤ y`). -/
theorem mem_minusShortcutPreimages_iff (L y x₀ : ℕ) :
    x₀ ∈ minusShortcutPreimages L y ↔ 1 ≤ x₀ ∧ iterMinusShortcut L x₀ = y := by
  rw [minusShortcutPreimages, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h => h.2, fun ⟨hx1, heq⟩ => ⟨?_, hx1, heq⟩⟩
  have hle := le_two_pow_mul_iterMinusShortcut hx1 L; rw [heq] at hle; omega

private lemma shortcutMinusStep_eq_iff {z y : ℕ} (hz : 1 ≤ z) (_hy : 1 ≤ y) :
    shortcutMinusStep z = y ↔ z = 2 * y ∨ (y % 3 = 1 ∧ z = (2 * y + 1) / 3) := by
  constructor
  · intro hst; unfold shortcutMinusStep at hst
    by_cases hodd : z % 2 = 1
    · simp only [hodd, ↓reduceIte] at hst; exact Or.inr ⟨by omega, by omega⟩
    · simp only [hodd, ↓reduceIte] at hst; exact Or.inl (by omega)
  · rintro (rfl | ⟨hy3, rfl⟩)
    · unfold shortcutMinusStep
      have hne : (2 * y) % 2 ≠ 1 := by omega
      simp only [hne, ↓reduceIte]; omega
    · unfold shortcutMinusStep
      have hodd : ((2 * y + 1) / 3) % 2 = 1 := by omega
      simp only [hodd, ↓reduceIte]; omega

private lemma minusShortcutPreimages_succ_of_ne_one {L y : ℕ} (hy : 1 ≤ y) (hne : y % 3 ≠ 1) :
    minusShortcutPreimages (L + 1) y = minusShortcutPreimages L (2 * y) := by
  ext x₀
  rw [mem_minusShortcutPreimages_iff, mem_minusShortcutPreimages_iff, iterMinusShortcut_succ_right]
  constructor
  · rintro ⟨hx1, hstep⟩
    rcases (shortcutMinusStep_eq_iff (iterMinusShortcut_pos hx1 L) hy).mp hstep with hz | ⟨hy_bad, _⟩
    · exact ⟨hx1, hz⟩
    · exact absurd hy_bad hne
  · rintro ⟨hx1, hz⟩
    exact ⟨hx1, (shortcutMinusStep_eq_iff (iterMinusShortcut_pos hx1 L) hy).mpr (Or.inl hz)⟩

/-- Recursive branching and `0 mod 3` singleton ray for `minusShortcutPreimages` (`1 ≤ y`). -/
theorem minusShortcutPreimages_recursion_and_ray :
    (∀ y : ℕ, 1 ≤ y → minusShortcutPreimages 0 y = {y}) ∧
    (∀ L y : ℕ, 1 ≤ y →
      (minusShortcutPreimages (L + 1) y).card =
        if y % 3 = 1 then
          (minusShortcutPreimages L (2 * y)).card + (minusShortcutPreimages L ((2 * y + 1) / 3)).card
        else (minusShortcutPreimages L (2 * y)).card) ∧
    (∀ L y : ℕ, 1 ≤ y → y % 3 = 0 → minusShortcutPreimages L y = {2 ^ L * y}) := by
  have hzero : ∀ y : ℕ, 1 ≤ y → minusShortcutPreimages 0 y = {y} := by
    intro y _hy; ext x₀; rw [mem_minusShortcutPreimages_iff, Finset.mem_singleton]
    simp only [iterMinusShortcut]; omega
  have hsucc : ∀ L y : ℕ, 1 ≤ y →
      (minusShortcutPreimages (L + 1) y).card =
        if y % 3 = 1 then
          (minusShortcutPreimages L (2 * y)).card + (minusShortcutPreimages L ((2 * y + 1) / 3)).card
        else (minusShortcutPreimages L (2 * y)).card := by
    intro L y hy
    by_cases hy1 : y % 3 = 1
    · have hEq : minusShortcutPreimages (L + 1) y =
          minusShortcutPreimages L (2 * y) ∪ minusShortcutPreimages L ((2 * y + 1) / 3) := by
        ext x₀
        rw [Finset.mem_union, mem_minusShortcutPreimages_iff, mem_minusShortcutPreimages_iff,
          mem_minusShortcutPreimages_iff, iterMinusShortcut_succ_right]
        constructor
        · rintro ⟨hx1, hstep⟩
          rcases (shortcutMinusStep_eq_iff (iterMinusShortcut_pos hx1 L) hy).mp hstep with hz | ⟨_, hz⟩
          · exact Or.inl ⟨hx1, hz⟩
          · exact Or.inr ⟨hx1, hz⟩
        · rintro (⟨hx1, hz⟩ | ⟨hx1, hz⟩)
          · exact ⟨hx1, (shortcutMinusStep_eq_iff (iterMinusShortcut_pos hx1 L) hy).mpr (Or.inl hz)⟩
          · exact ⟨hx1, (shortcutMinusStep_eq_iff (iterMinusShortcut_pos hx1 L) hy).mpr (Or.inr ⟨hy1, hz⟩)⟩
      have hdisj : Disjoint (minusShortcutPreimages L (2 * y))
          (minusShortcutPreimages L ((2 * y + 1) / 3)) := by
        rw [Finset.disjoint_left]; intro x₀ h1 h2; rw [mem_minusShortcutPreimages_iff] at h1 h2; omega
      simp only [hy1, ↓reduceIte, hEq]; exact Finset.card_union_of_disjoint hdisj
    · simp only [hy1, ↓reduceIte, minusShortcutPreimages_succ_of_ne_one hy hy1]
  have hray : ∀ L y : ℕ, 1 ≤ y → y % 3 = 0 → minusShortcutPreimages L y = {2 ^ L * y} := by
    intro L
    induction L with
    | zero => intro y hy _; simpa using hzero y hy
    | succ L ih =>
        intro y hy hy3
        rw [minusShortcutPreimages_succ_of_ne_one hy (by omega), ih (2 * y) (by omega) (by omega)]
        congr 1; rw [pow_succ']; ring
  exact ⟨hzero, hsucc, hray⟩

/-- Cumulative `3x + 1` ground-state `1`-basin up to depth `L` (`1 ↔ 2` bipartite oscillator). -/
def cumShortcutBasinOne (L : ℕ) : Finset ℕ :=
  if L = 0 then shortcutPreimages 0 1 else shortcutPreimages L 1 ∪ shortcutPreimages (L - 1) 1

private lemma iterShortcut_one_even_odd :
    ∀ k : ℕ, iterShortcut (2 * k) 1 = 1 ∧ iterShortcut (2 * k + 1) 1 = 2
  | 0 => by decide
  | k + 1 => by
      obtain ⟨_he, ho⟩ := iterShortcut_one_even_odd k
      have h1 : iterShortcut (2 * (k + 1)) 1 = shortcutStep (iterShortcut (2 * k + 1) 1) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, iterShortcut_succ_right]
      have h2 : iterShortcut (2 * (k + 1) + 1) 1 = shortcutStep (iterShortcut (2 * (k + 1)) 1) := by
        rw [iterShortcut_succ_right]
      rw [ho] at h1
      have h1' : iterShortcut (2 * (k + 1)) 1 = 1 := by rw [h1]; decide
      rw [h1'] at h2
      have h2' : iterShortcut (2 * (k + 1) + 1) 1 = 2 := by rw [h2]; decide
      exact ⟨h1', h2'⟩

private lemma iterMinusShortcut_one_all : ∀ k : ℕ, iterMinusShortcut k 1 = 1
  | 0 => rfl
  | k + 1 => by rw [iterMinusShortcut_succ_right, iterMinusShortcut_one_all k]; decide

private lemma halfFib_pow_mul_iterMinusShortcut : ∀ m x : ℕ, iterMinusShortcut m (2 ^ m * x) = x
  | 0, x => by simp [iterMinusShortcut]
  | m + 1, x => by
      have hdecomp : 2 ^ (m + 1) * x = 2 * (2 ^ m * x) := by rw [pow_succ']; ring
      have hstep : shortcutMinusStep (2 * (2 ^ m * x)) = 2 ^ m * x := by
        unfold shortcutMinusStep
        have hne : (2 * (2 ^ m * x)) % 2 ≠ 1 := by omega
        simp only [hne, ↓reduceIte]; omega
      calc
        iterMinusShortcut (m + 1) (2 ^ (m + 1) * x)
            = iterMinusShortcut m (shortcutMinusStep (2 ^ (m + 1) * x)) := by
              simp [iterMinusShortcut]
        _ = iterMinusShortcut m (2 ^ m * x) := by rw [hdecomp, hstep]
        _ = x := halfFib_pow_mul_iterMinusShortcut m x

private lemma halfFib_pow_mul_iterShortcut : ∀ m x : ℕ, iterShortcut m (2 ^ m * x) = x
  | 0, x => by simp [iterShortcut]
  | m + 1, x => by
      have hdecomp : 2 ^ (m + 1) * x = 2 * (2 ^ m * x) := by rw [pow_succ']; ring
      have hstep : shortcutStep (2 * (2 ^ m * x)) = 2 ^ m * x := by
        unfold shortcutStep; simp [show (2 * (2 ^ m * x)) % 2 = 0 by omega]
      calc
        iterShortcut (m + 1) (2 ^ (m + 1) * x)
            = iterShortcut m (shortcutStep (2 ^ (m + 1) * x)) := by
              simp [iterShortcut]
        _ = iterShortcut m (2 ^ m * x) := by rw [hdecomp, hstep]
        _ = x := halfFib_pow_mul_iterShortcut m x

/-- Opposite-sign ground-state `1`-basin duality (`3x - 1` fixed point vs `3x + 1` bipartite `1 ↔ 2`). -/
theorem ground_state_one_basin_bipartite_duality :
    ((∀ L : ℕ, minusShortcutPreimages L 1 ⊂ minusShortcutPreimages (L + 1) 1) ∧
      (∀ L x₀ : ℕ, x₀ ∈ minusShortcutPreimages L 1 ↔
        1 ≤ x₀ ∧ ∃ t : ℕ, t ≤ L ∧ iterMinusShortcut t x₀ = 1)) ∧
    ((∀ L : ℕ, Disjoint (shortcutPreimages L 1) (shortcutPreimages (L + 1) 1)) ∧
      (∀ k : ℕ, 1 ∈ shortcutPreimages (2 * k) 1 ∧ 1 ∉ shortcutPreimages (2 * k + 1) 1) ∧
      (∀ L : ℕ, shortcutPreimages L 1 ⊂ shortcutPreimages (L + 2) 1) ∧
      (∀ L x₀ : ℕ, x₀ ∈ cumShortcutBasinOne L ↔ ∃ t : ℕ, t ≤ L ∧ iterShortcut t x₀ = 1) ∧
      (∀ L : ℕ, 1 ≤ L →
        (cumShortcutBasinOne L).card = (shortcutPreimages L 1).card + (shortcutPreimages (L - 1) 1).card)) := by
  have hminus_nest : ∀ L : ℕ, minusShortcutPreimages L 1 ⊂ minusShortcutPreimages (L + 1) 1 := by
    intro L
    have hsub : minusShortcutPreimages L 1 ⊆ minusShortcutPreimages (L + 1) 1 := by
      intro x₀ hx₀; rw [mem_minusShortcutPreimages_iff] at hx₀ ⊢
      exact ⟨hx₀.1, by rw [iterMinusShortcut_succ_right, hx₀.2]; decide⟩
    rw [Finset.ssubset_iff_of_subset hsub]
    refine ⟨2 ^ (L + 1), ?_, ?_⟩
    · rw [mem_minusShortcutPreimages_iff]
      exact ⟨Nat.one_le_pow (L + 1) 2 (by decide), by simpa using halfFib_pow_mul_iterMinusShortcut (L + 1) 1⟩
    · rw [mem_minusShortcutPreimages_iff]; intro ⟨_, heq⟩
      have hle := le_two_pow_mul_iterMinusShortcut (Nat.one_le_pow (L + 1) 2 (by decide)) L
      rw [heq, mul_one] at hle
      have hpow_lt : 2 ^ L < 2 ^ (L + 1) := by rw [pow_succ']; have := Nat.one_le_pow L 2 (by decide); omega
      omega
  have hminus_cum : ∀ L x₀ : ℕ, x₀ ∈ minusShortcutPreimages L 1 ↔
      1 ≤ x₀ ∧ ∃ t : ℕ, t ≤ L ∧ iterMinusShortcut t x₀ = 1 := by
    intro L x₀; rw [mem_minusShortcutPreimages_iff]
    constructor
    · rintro ⟨hx1, heq⟩; exact ⟨hx1, L, le_rfl, heq⟩
    · rintro ⟨hx1, t, htL, heq⟩; refine ⟨hx1, ?_⟩
      rw [show L = t + (L - t) by omega, iterMinusShortcut_add, heq]
      exact iterMinusShortcut_one_all (L - t)
  have hdisj : ∀ L : ℕ, Disjoint (shortcutPreimages L 1) (shortcutPreimages (L + 1) 1) := by
    intro L; rw [Finset.disjoint_left]; intro x₀ h1 h2
    rw [mem_shortcutPreimages_iff] at h1 h2; rw [iterShortcut_succ_right, h1] at h2; revert h2; decide
  have h1_par : ∀ k : ℕ, 1 ∈ shortcutPreimages (2 * k) 1 ∧ 1 ∉ shortcutPreimages (2 * k + 1) 1 := by
    intro k; rw [mem_shortcutPreimages_iff, mem_shortcutPreimages_iff]
    obtain ⟨he, ho⟩ := iterShortcut_one_even_odd k; exact ⟨he, by omega⟩
  have hplus_nest : ∀ L : ℕ, shortcutPreimages L 1 ⊂ shortcutPreimages (L + 2) 1 := by
    intro L
    have hsub : shortcutPreimages L 1 ⊆ shortcutPreimages (L + 2) 1 := by
      intro x₀ hx₀; rw [mem_shortcutPreimages_iff] at hx₀ ⊢
      rw [show L + 2 = L + 2 by rfl, iterShortcut_add, hx₀]; decide
    rw [Finset.ssubset_iff_of_subset hsub]
    refine ⟨2 ^ (L + 2), ?_, ?_⟩
    · rw [mem_shortcutPreimages_iff]; simpa using halfFib_pow_mul_iterShortcut (L + 2) 1
    · rw [mem_shortcutPreimages_iff]; intro heq
      have hmem := (Finset.mem_filter.mp ((mem_shortcutPreimages_iff L 1 (2 ^ (L + 2))).mpr heq)).1
      rw [Finset.mem_range] at hmem
      have hpow_lt : 2 ^ L < 2 ^ (L + 2) := by
        rw [pow_add, show (2 : ℕ) ^ 2 = 4 by decide]; have := Nat.one_le_pow L 2 (by decide); omega
      omega
  have hplus_cum : ∀ L x₀ : ℕ, x₀ ∈ cumShortcutBasinOne L ↔ ∃ t : ℕ, t ≤ L ∧ iterShortcut t x₀ = 1 := by
    intro L x₀
    cases L with
    | zero =>
        simp only [cumShortcutBasinOne, ↓reduceIte, mem_shortcutPreimages_iff]
        exact ⟨fun h => ⟨0, le_rfl, h⟩, fun ⟨t, ht, h⟩ => by rwa [show t = 0 by omega] at h⟩
    | succ L =>
        have hne : L + 1 ≠ 0 := by omega
        simp only [cumShortcutBasinOne, hne, ↓reduceIte, Nat.add_sub_cancel, Finset.mem_union,
          mem_shortcutPreimages_iff]
        constructor
        · rintro (h | h); exacts [⟨L + 1, le_rfl, h⟩, ⟨L, Nat.le_succ L, h⟩]
        · rintro ⟨t, ht, h⟩
          rcases Nat.even_or_odd (L + 1 - t) with ⟨k, hk⟩ | ⟨k, hk⟩
          · left; rw [show L + 1 = t + 2 * k by omega, iterShortcut_add, h]
            exact (iterShortcut_one_even_odd k).1
          · right; rw [show L = t + 2 * k by omega, iterShortcut_add, h]
            exact (iterShortcut_one_even_odd k).1
  have hplus_card : ∀ L : ℕ, 1 ≤ L →
      (cumShortcutBasinOne L).card = (shortcutPreimages L 1).card + (shortcutPreimages (L - 1) 1).card := by
    intro L hL
    cases L with
    | zero => omega
    | succ L =>
        have hne : L + 1 ≠ 0 := by omega
        simp only [cumShortcutBasinOne, hne, ↓reduceIte, Nat.add_sub_cancel]
        rw [Finset.union_comm, Finset.card_union_of_disjoint (hdisj L), Nat.add_comm]
  exact ⟨⟨hminus_nest, hminus_cum⟩, ⟨hdisj, h1_par, hplus_nest, hplus_cum, hplus_card⟩⟩

/-! ## 3. Polylogarithmic Backward-Basin Dyadic Shell Absorption Upgrade of Wall 1 -/

private lemma minus_dyadic_shift_ge {c d B : ℕ}
    (hc : ∀ t : ℕ, c ≤ iterMinusShortcut t c) (L : ℕ) :
    c ≤ iterMinusShortcut L (c * 2 ^ (B - d)) := by
  rcases le_or_gt (B - d) L with hle | hlt
  · have hsplit : L = (B - d) + (L - (B - d)) := by omega
    rw [hsplit, iterMinusShortcut_add, mul_comm c _, halfFib_pow_mul_iterMinusShortcut]
    exact hc (L - (B - d))
  · have hp : 2 ^ (B - d) = 2 ^ L * 2 ^ (B - d - L) := by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le]
    rw [show c * 2 ^ (B - d) = 2 ^ L * (c * 2 ^ (B - d - L)) by rw [hp]; ring,
      halfFib_pow_mul_iterMinusShortcut]
    have hpow1 : 1 ≤ 2 ^ (B - d - L) := Nat.one_le_pow _ 2 (by decide)
    exact Nat.le_mul_of_pos_right c hpow1

/-- Under `LinearHorizonBallotDisjoint (fun B => 21 * B) B₀` plus finite verification below
`2 ^ max B₀ B_poly`, `∃ C_tot ≥ 1` absorbs every dyadic shell `[2^B, 2^(B+1))` into
`cumShortcutBasinOne (C_tot * (B + 1) ^ 11)`, whereas for `3x - 1` every shell `B ≥ 5` contains
distinct permanent escapees `5 * 2^(B - 2)` and `17 * 2^(B - 4)` outside
`minusShortcutPreimages L 1` for all `L : ℕ`. -/
theorem wall1_polylog_backward_basin_absorption_and_minus_escapes :
    (∃ B_poly : ℕ, 1 ≤ B_poly ∧
      ∀ B₀ : ℕ, LinearHorizonBallotDisjoint (fun B => 21 * B) B₀ →
        (∀ x : ℕ, 2 ≤ x → x < 2 ^ max B₀ B_poly → ∃ t : ℕ, iterShortcut t x < x) →
        ∃ C_tot : ℕ, 1 ≤ C_tot ∧ ∀ B x₀ : ℕ, 2 ^ B ≤ x₀ → x₀ < 2 ^ (B + 1) →
          x₀ ∈ cumShortcutBasinOne (C_tot * (B + 1) ^ 11)) ∧
    (∀ B : ℕ, 5 ≤ B →
      5 * 2 ^ (B - 2) ∈ Finset.Ico (2 ^ B) (2 ^ (B + 1)) ∧
      17 * 2 ^ (B - 4) ∈ Finset.Ico (2 ^ B) (2 ^ (B + 1)) ∧
      5 * 2 ^ (B - 2) ≠ 17 * 2 ^ (B - 4) ∧
      (∀ L : ℕ, 5 * 2 ^ (B - 2) ∉ minusShortcutPreimages L 1 ∧
        17 * 2 ^ (B - 4) ∉ minusShortcutPreimages L 1)) := by
  have hwall : ∃ B_poly : ℕ, 1 ≤ B_poly ∧
      ∀ B₀ : ℕ, LinearHorizonBallotDisjoint (fun B => 21 * B) B₀ →
        (∀ x : ℕ, 2 ≤ x → x < 2 ^ max B₀ B_poly → ∃ t : ℕ, iterShortcut t x < x) →
        ∃ C_tot : ℕ, 1 ≤ C_tot ∧ ∀ B x₀ : ℕ, 2 ^ B ≤ x₀ → x₀ < 2 ^ (B + 1) →
          x₀ ∈ cumShortcutBasinOne (C_tot * (B + 1) ^ 11) := by
    obtain ⟨B_poly, hBp, hpoly⟩ := linear_horizon_disjointness_implies_polylog_total_stopping_time
    refine ⟨B_poly, hBp, fun B₀ hdisj hfin => ?_⟩
    obtain ⟨C_tot, hC, hreach⟩ := hpoly B₀ hdisj hfin
    refine ⟨C_tot, hC, fun B x₀ hlo hhi => ?_⟩
    have hx1 : 1 ≤ x₀ := le_trans (Nat.one_le_pow B 2 (by decide)) hlo
    have hlog : Nat.log 2 x₀ = B := by
      have hge := Nat.le_log_of_pow_le (by decide : 1 < 2) hlo
      have hlt := Nat.log_lt_of_lt_pow (by omega : x₀ ≠ 0) hhi
      omega
    obtain ⟨t, ht, h1⟩ := hreach x₀ hx1
    rw [hlog] at ht
    exact (ground_state_one_basin_bipartite_duality.2.2.2.2.1 (C_tot * (B + 1) ^ 11) x₀).mpr ⟨t, ht, h1⟩
  have hminus : ∀ B : ℕ, 5 ≤ B →
      5 * 2 ^ (B - 2) ∈ Finset.Ico (2 ^ B) (2 ^ (B + 1)) ∧
      17 * 2 ^ (B - 4) ∈ Finset.Ico (2 ^ B) (2 ^ (B + 1)) ∧
      5 * 2 ^ (B - 2) ≠ 17 * 2 ^ (B - 4) ∧
      (∀ L : ℕ, 5 * 2 ^ (B - 2) ∉ minusShortcutPreimages L 1 ∧
        17 * 2 ^ (B - 4) ∉ minusShortcutPreimages L 1) := by
    intro B hB5
    have hB_eq2 : 2 ^ B = 4 * 2 ^ (B - 2) := by
      have hs : 2 + (B - 2) = B := by omega
      calc 2 ^ B = 2 ^ (2 + (B - 2)) := by rw [hs]
        _ = 4 * 2 ^ (B - 2) := by rw [pow_add]; norm_num
    have hB_eq4 : 2 ^ B = 16 * 2 ^ (B - 4) := by
      have hs : 4 + (B - 4) = B := by omega
      calc 2 ^ B = 2 ^ (4 + (B - 4)) := by rw [hs]
        _ = 16 * 2 ^ (B - 4) := by rw [pow_add]; norm_num
    have h5_ico : 5 * 2 ^ (B - 2) ∈ Finset.Ico (2 ^ B) (2 ^ (B + 1)) := by
      rw [Finset.mem_Ico]
      have hhi : 2 ^ (B + 1) = 8 * 2 ^ (B - 2) := by rw [pow_succ', hB_eq2]; ring
      have hp : 0 < 2 ^ (B - 2) := pow_pos (by decide) _
      rw [hB_eq2, hhi]; constructor <;> omega
    have h17_ico : 17 * 2 ^ (B - 4) ∈ Finset.Ico (2 ^ B) (2 ^ (B + 1)) := by
      rw [Finset.mem_Ico]
      have hhi : 2 ^ (B + 1) = 32 * 2 ^ (B - 4) := by rw [pow_succ', hB_eq4]; ring
      have hp : 0 < 2 ^ (B - 4) := pow_pos (by decide) _
      rw [hB_eq4, hhi]; constructor <;> omega
    have hne : 5 * 2 ^ (B - 2) ≠ 17 * 2 ^ (B - 4) := by
      have hp2 : 2 ^ (B - 2) = 4 * 2 ^ (B - 4) := by
        have hs : 2 + (B - 4) = B - 2 := by omega
        calc 2 ^ (B - 2) = 2 ^ (2 + (B - 4)) := by rw [hs]
          _ = 4 * 2 ^ (B - 4) := by rw [pow_add]; norm_num
      rw [hp2]; have hp : 0 < 2 ^ (B - 4) := pow_pos (by decide) _; omega
    have h5_ge := minus_dyadic_shift_ge (c := 5) (d := 2) (B := B)
      (fun t => (foil_minus_infinite_ballot_cone_and_lagarias_punctured_shell_unification.2.1.2 t).1)
    have h17_ge := minus_dyadic_shift_ge (c := 17) (d := 4) (B := B)
      (fun t => (foil_minus_infinite_ballot_cone_and_lagarias_punctured_shell_unification.2.1.2 t).2)
    refine ⟨h5_ico, h17_ico, hne, fun L => ⟨?_, ?_⟩⟩
    · rw [mem_minusShortcutPreimages_iff]; intro ⟨_, h1⟩; have := h5_ge L; omega
    · rw [mem_minusShortcutPreimages_iff]; intro ⟨_, h1⟩; have := h17_ge L; omega
  exact ⟨hwall, hminus⟩

/-- **Principal Declaration `#578` (`BackwardPreimageHalfFibonacciFloorAndBipartiteBasinCore`):**
Zero-premise unconditional theorem unifying:
1. Universal `Fin 27` half-speed Fibonacci lower floor `Nat.fib (L / 2 + 2) ≤ (shortcutPreimages L y).card`
   (`y % 3 ≠ 0`), exact saturation at `(0..3, 1)`, `(4, 5)`, `(5, 7)`, `(6, 7)`, `(8, 25)`, strict
   odd jump at `L = 7`, and permanent strict jump `Nat.fib (L / 2 + 2) < card` for all `9 ≤ L`.
2. Exact `minusShortcutPreimages` completeness/recursion/`0 mod 3` singleton ray and sign-asymmetric
   `1`-basin duality (`3x - 1` nested `minusShortcutPreimages L 1` vs `3x + 1` disjoint alternating
   layers and additive `cumShortcutBasinOne L`).
3. Polylogarithmic backward-basin dyadic shell absorption upgrade of Wall 1 (`#562` / `#573`)
   contrasted against permanent `{5 * 2^(B - 2), 17 * 2^(B - 4)}` `3x - 1` escapes (`∀ B ≥ 5`). -/
theorem backward_preimage_half_fibonacci_floor_and_bipartite_basin :
    ((∀ L y : ℕ, y % 3 ≠ 0 → Nat.fib (L / 2 + 2) ≤ (shortcutPreimages L y).card) ∧
      (∀ y : ℕ, y % 3 ≠ 0 → Nat.fib 5 < (shortcutPreimages 7 y).card) ∧
      (∀ L y : ℕ, 9 ≤ L → y % 3 ≠ 0 → Nat.fib (L / 2 + 2) < (shortcutPreimages L y).card) ∧
      ((shortcutPreimages 0 1).card = Nat.fib 2 ∧ (shortcutPreimages 1 1).card = Nat.fib 2 ∧
        (shortcutPreimages 2 1).card = Nat.fib 3 ∧ (shortcutPreimages 3 1).card = Nat.fib 3 ∧
        (shortcutPreimages 4 5).card = Nat.fib 4 ∧ (shortcutPreimages 5 7).card = Nat.fib 4 ∧
        (shortcutPreimages 6 7).card = Nat.fib 5 ∧ (shortcutPreimages 8 25).card = Nat.fib 6 ∧
        (shortcutPreimages 7 7).card = 6 ∧ (shortcutPreimages 9 25).card = 10 ∧
        (shortcutPreimages 10 34).card = 14)) ∧
    ((∀ y : ℕ, 1 ≤ y → minusShortcutPreimages 0 y = {y}) ∧
      (∀ L y : ℕ, 1 ≤ y →
        (minusShortcutPreimages (L + 1) y).card =
          if y % 3 = 1 then
            (minusShortcutPreimages L (2 * y)).card + (minusShortcutPreimages L ((2 * y + 1) / 3)).card
          else (minusShortcutPreimages L (2 * y)).card) ∧
      (∀ L y : ℕ, 1 ≤ y → y % 3 = 0 → minusShortcutPreimages L y = {2 ^ L * y})) ∧
    (((∀ L : ℕ, minusShortcutPreimages L 1 ⊂ minusShortcutPreimages (L + 1) 1) ∧
        (∀ L x₀ : ℕ, x₀ ∈ minusShortcutPreimages L 1 ↔
          1 ≤ x₀ ∧ ∃ t : ℕ, t ≤ L ∧ iterMinusShortcut t x₀ = 1)) ∧
      ((∀ L : ℕ, Disjoint (shortcutPreimages L 1) (shortcutPreimages (L + 1) 1)) ∧
        (∀ k : ℕ, 1 ∈ shortcutPreimages (2 * k) 1 ∧ 1 ∉ shortcutPreimages (2 * k + 1) 1) ∧
        (∀ L : ℕ, shortcutPreimages L 1 ⊂ shortcutPreimages (L + 2) 1) ∧
        (∀ L x₀ : ℕ, x₀ ∈ cumShortcutBasinOne L ↔ ∃ t : ℕ, t ≤ L ∧ iterShortcut t x₀ = 1) ∧
        (∀ L : ℕ, 1 ≤ L →
          (cumShortcutBasinOne L).card =
            (shortcutPreimages L 1).card + (shortcutPreimages (L - 1) 1).card))) ∧
    ((∃ B_poly : ℕ, 1 ≤ B_poly ∧
        ∀ B₀ : ℕ, LinearHorizonBallotDisjoint (fun B => 21 * B) B₀ →
          (∀ x : ℕ, 2 ≤ x → x < 2 ^ max B₀ B_poly → ∃ t : ℕ, iterShortcut t x < x) →
          ∃ C_tot : ℕ, 1 ≤ C_tot ∧ ∀ B x₀ : ℕ, 2 ^ B ≤ x₀ → x₀ < 2 ^ (B + 1) →
            x₀ ∈ cumShortcutBasinOne (C_tot * (B + 1) ^ 11)) ∧
      (∀ B : ℕ, 5 ≤ B →
        5 * 2 ^ (B - 2) ∈ Finset.Ico (2 ^ B) (2 ^ (B + 1)) ∧
        17 * 2 ^ (B - 4) ∈ Finset.Ico (2 ^ B) (2 ^ (B + 1)) ∧
        5 * 2 ^ (B - 2) ≠ 17 * 2 ^ (B - 4) ∧
        (∀ L : ℕ, 5 * 2 ^ (B - 2) ∉ minusShortcutPreimages L 1 ∧
          17 * 2 ^ (B - 4) ∉ minusShortcutPreimages L 1))) :=
  ⟨shortcutPreimages_half_fibonacci_floor_and_saturation,
   minusShortcutPreimages_recursion_and_ray,
   ground_state_one_basin_bipartite_duality,
   wall1_polylog_backward_basin_absorption_and_minus_escapes⟩

end CollatzAnalytic.BackwardPreimageHalfFibonacciFloorAndBipartiteBasinCore

-- APAF Bioinformatics | BackwardPreimageHalfFibonacciFloorAndBipartiteBasinCore.lean | Approved | 2026-12-18