/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.UniformSpreadCycleExclusion

/-!
# Pillar 2: Birman–Williams Lorenz Braid & Torus-Knot Rigidity (`LorenzBraidKnotRigidity`)

Maps every periodic Collatz orbit `orb t = T^[t](x₀)` (`T(n) = n / 2` even, `(3n + 1) / 2` odd)
onto its Birman–Williams Lorenz template permutation over two monotone branches (`0`-branch even
halving and `1`-branch odd expansion) and counts exact strand crossings (`lorenzBraidWrithe`) vs
torus-braid defects (`lorenzUnderDefect` and `lorenzOverDefect`).

Formalises `8` universal (`∀`) principal theorems with zero `sorryAx` and zero
`Lean.ofReduceBool`:
1. `lorenz_intrabranch_crossings_zero`: exact intra-branch monotonicity (`W_00 = 0`, `W_11 = 0`).
2. `lorenz_writhe_plus_defects_partition`: exact crossing-defect partition
   `W + δ_under + δ_over = z * m`.
3. `periodic_shortcutStep_injective_on_orbit`: cyclic determinism (`T(x_u) = T(x_v) → x_u = x_v`).
4. `nontrivial_cycle_max_gt_three_min_add_one`: global extremum gap `x_u ≥ 3 x_v + 3` for
   every non-trivial cycle (`x₀ ∉ {1, 2}`).
5. `unknot_unique_torus_braid_collatz_cycle`: exact topological classification
   `W = z * m ↔ x₀ ∈ {1, 2}` (only the trivial `{1, 2}` cycle realises a pure torus braid).
6. `lorenz_torus_saturation_forces_threshold_separation`: torus saturation forces pure
   branch threshold separation `x_v < x_u` and `T(x_u) < T(x_v)`.
7. `dyadic_spread_lorenz_overshoot_lower_bound`: every `2^d`-fold overshoot forces at least
   `d + 1` top crossings into `δ_over` (lowering braid writhe at least linearly in `log₂ spread`).
8. `f1_three_n_minus_one_torus_braid_foil_sharpness`: Foil `F1` (`3n - 1`) integer 3-cycle
   `(5, 7, 10)` realises exact `0`-defect torus-braid saturation `W_- = 2 = 1 * 2`.
-/

namespace CollatzAnalytic.LorenzBraidKnotRigidity

open CollatzAnalytic.UniformSpreadCycleExclusion

/-- Number of even (`0`-branch) steps in `Finset.range S`. -/
def lorenzZeroCount (S : ℕ) (x : ℕ → ℕ) : ℕ :=
  ((Finset.range S).filter (fun u => x u % 2 = 0)).card

/-- Number of odd (`1`-branch) steps in `Finset.range S`. -/
def lorenzOneCount (S : ℕ) (x : ℕ → ℕ) : ℕ :=
  ((Finset.range S).filter (fun v => x v % 2 = 1)).card

/-- Ordered inversions strictly inside the even (`0`) branch. -/
def lorenzEvenCrossings (S : ℕ) (x : ℕ → ℕ) : ℕ :=
  ((Finset.range S ×ˢ Finset.range S).filter (fun p =>
    x p.1 % 2 = 0 ∧ x p.2 % 2 = 0 ∧ x p.2 < x p.1 ∧
      shortcutStep (x p.1) ≤ shortcutStep (x p.2))).card

/-- Ordered inversions strictly inside the odd (`1`) branch. -/
def lorenzOddCrossings (S : ℕ) (x : ℕ → ℕ) : ℕ :=
  ((Finset.range S ×ˢ Finset.range S).filter (fun p =>
    x p.1 % 2 = 1 ∧ x p.2 % 2 = 1 ∧ x p.2 < x p.1 ∧
      shortcutStep (x p.1) ≤ shortcutStep (x p.2))).card

/-- Lorenz template inter-branch crossing writhe `W(x)` on `Finset.range S`. -/
def lorenzBraidWrithe (S : ℕ) (x : ℕ → ℕ) : ℕ :=
  ((Finset.range S ×ˢ Finset.range S).filter (fun p =>
    x p.1 % 2 = 0 ∧ x p.2 % 2 = 1 ∧ x p.2 < x p.1 ∧ x p.1 < 3 * x p.2 + 1)).card

/-- Under-branch braid defect `δ_under` (`x_u ≤ x_v`, `0`-strand below `1`-strand). -/
def lorenzUnderDefect (S : ℕ) (x : ℕ → ℕ) : ℕ :=
  ((Finset.range S ×ˢ Finset.range S).filter (fun p =>
    x p.1 % 2 = 0 ∧ x p.2 % 2 = 1 ∧ x p.1 ≤ x p.2)).card

/-- Over-branch braid defect `δ_over` (`3 x_v + 1 ≤ x_u`, top shell overshoot). -/
def lorenzOverDefect (S : ℕ) (x : ℕ → ℕ) : ℕ :=
  ((Finset.range S ×ˢ Finset.range S).filter (fun p =>
    x p.1 % 2 = 0 ∧ x p.2 % 2 = 1 ∧ 3 * x p.2 + 1 ≤ x p.1)).card

/-- Foil `F1` (`3n - 1`) compressed shortcut map. -/
def shortcutStepMinus (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n - 1) / 2

/-- Iterated `F1` (`3n - 1`) shortcut map. -/
def iterShortcutMinus : ℕ → ℕ → ℕ
  | 0, x => x
  | t + 1, x => iterShortcutMinus t (shortcutStepMinus x)

/-- Foil `F1` (`3n - 1`) inter-branch Lorenz writhe `W_-(x)`. -/
def lorenzBraidWritheMinus (S : ℕ) (x : ℕ → ℕ) : ℕ :=
  ((Finset.range S ×ˢ Finset.range S).filter (fun p =>
    x p.1 % 2 = 0 ∧ x p.2 % 2 = 1 ∧ x p.2 < x p.1 ∧ x p.1 < 3 * x p.2 - 1)).card

private lemma card_filter_split {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun a => ¬p a)).card = s.card := by
  have hsum := Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
  exact hsum

/-- **Theorem 1 (Exact Intra-Branch Monotonicity):**
Both branches of the Birman–Williams Collatz template are strictly order-preserving:
`lorenzEvenCrossings S x = 0` and `lorenzOddCrossings S x = 0`. -/
theorem lorenz_intrabranch_crossings_zero (S : ℕ) (x : ℕ → ℕ) :
    lorenzEvenCrossings S x = 0 ∧ lorenzOddCrossings S x = 0 := by
  constructor
  · unfold lorenzEvenCrossings
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨u, v⟩ _ ⟨hu, hv, hlt, hstep⟩
    dsimp only at hu hv hlt hstep
    have hsu : shortcutStep (x u) = x u / 2 := by simp [shortcutStep, hu]
    have hsv : shortcutStep (x v) = x v / 2 := by simp [shortcutStep, hv]
    rw [hsu, hsv] at hstep
    omega
  · unfold lorenzOddCrossings
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨u, v⟩ _ ⟨hu, hv, hlt, hstep⟩
    dsimp only at hu hv hlt hstep
    have hu_ne : x u % 2 ≠ 0 := by omega
    have hv_ne : x v % 2 ≠ 0 := by omega
    have hsu : shortcutStep (x u) = (3 * x u + 1) / 2 := by simp [shortcutStep, hu_ne]
    have hsv : shortcutStep (x v) = (3 * x v + 1) / 2 := by simp [shortcutStep, hv_ne]
    rw [hsu, hsv] at hstep
    omega

/-- **Theorem 2 (Exact Crossing-Defect Partition Identity):**
`lorenzBraidWrithe S x + lorenzUnderDefect S x + lorenzOverDefect S x = z * m`. -/
theorem lorenz_writhe_plus_defects_partition (S : ℕ) (x : ℕ → ℕ) :
    lorenzBraidWrithe S x + lorenzUnderDefect S x + lorenzOverDefect S x =
      lorenzZeroCount S x * lorenzOneCount S x := by
  let P := (Finset.range S ×ˢ Finset.range S).filter (fun p => x p.1 % 2 = 0 ∧ x p.2 % 2 = 1)
  have hP_card : P.card = lorenzZeroCount S x * lorenzOneCount S x := by
    have hset : P = (Finset.range S).filter (fun u => x u % 2 = 0) ×ˢ
        (Finset.range S).filter (fun v => x v % 2 = 1) := by
      ext ⟨u, v⟩
      simp only [P, Finset.mem_filter, Finset.mem_product]
      tauto
    rw [hset, Finset.card_product]
    rfl
  have h1 := card_filter_split P (fun p => x p.1 ≤ x p.2)
  have hnot1 : P.filter (fun p => x p.1 ≤ x p.2) =
      (Finset.range S ×ˢ Finset.range S).filter (fun p => x p.1 % 2 = 0 ∧ x p.2 % 2 = 1 ∧ x p.1 ≤ x p.2) := by
    ext p; simp only [P, Finset.mem_filter]; tauto
  have hgt1 : P.filter (fun p => ¬(x p.1 ≤ x p.2)) =
      P.filter (fun p => x p.2 < x p.1) := by
    ext p; simp only [Finset.mem_filter, not_le]
  let Q := P.filter (fun p => x p.2 < x p.1)
  have h2 := card_filter_split Q (fun p => x p.1 < 3 * x p.2 + 1)
  have hQ_writhe : Q.filter (fun p => x p.1 < 3 * x p.2 + 1) =
      (Finset.range S ×ˢ Finset.range S).filter (fun p =>
        x p.1 % 2 = 0 ∧ x p.2 % 2 = 1 ∧ x p.2 < x p.1 ∧ x p.1 < 3 * x p.2 + 1) := by
    ext p; simp only [Q, P, Finset.mem_filter]; tauto
  have hQ_over : Q.filter (fun p => ¬(x p.1 < 3 * x p.2 + 1)) =
      (Finset.range S ×ˢ Finset.range S).filter (fun p =>
        x p.1 % 2 = 0 ∧ x p.2 % 2 = 1 ∧ 3 * x p.2 + 1 ≤ x p.1) := by
    ext p
    simp only [Q, P, Finset.mem_filter, not_lt]
    constructor
    · rintro ⟨⟨⟨hm, h0, h1⟩, _⟩, hle⟩; exact ⟨hm, h0, h1, hle⟩
    · rintro ⟨hm, h0, h1, hle⟩; exact ⟨⟨⟨hm, h0, h1⟩, by omega⟩, hle⟩
  rw [hnot1, hgt1] at h1
  change lorenzUnderDefect S x + Q.card = P.card at h1
  rw [hQ_writhe, hQ_over] at h2
  change lorenzBraidWrithe S x + lorenzOverDefect S x = Q.card at h2
  rw [← hP_card]
  omega

private lemma iterShortcut_periodic_add {S x₀ : ℕ} (hcyc : iterShortcut S x₀ = x₀) :
    ∀ k : ℕ, iterShortcut (k + S) x₀ = iterShortcut k x₀ := by
  intro k
  induction k with
  | zero => simpa [iterShortcut] using hcyc
  | succ k ih =>
    rw [show k + 1 + S = k + S + 1 by omega, iterShortcut_succ_right, ih, ← iterShortcut_succ_right]

private lemma iterShortcut_periodic_mod {S x₀ : ℕ} (hcyc : iterShortcut S x₀ = x₀) :
    ∀ k : ℕ, iterShortcut k x₀ = iterShortcut (k % S) x₀ := by
  intro k
  have hper := iterShortcut_periodic_add hcyc
  have hmul : ∀ q r : ℕ, iterShortcut (r + q * S) x₀ = iterShortcut r x₀ := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
  have hdm : k % S + k / S * S = k := by
    rw [mul_comm]; exact Nat.mod_add_div k S
  calc
    iterShortcut k x₀ = iterShortcut (k % S + k / S * S) x₀ := by rw [hdm]
    _ = iterShortcut (k % S) x₀ := hmul (k / S) (k % S)

/-- **Theorem 3 (Cyclic Determinism / Shortcut Injectivity on Periodic Orbits):**
On any positive periodic orbit of length `S ≥ 1`, `shortcutStep` is injective across orbit states. -/
theorem periodic_shortcutStep_injective_on_orbit {S x₀ : ℕ} (hS : 1 ≤ S)
    (hcyc : iterShortcut S x₀ = x₀) {u v : ℕ}
    (heq : shortcutStep (iterShortcut u x₀) = shortcutStep (iterShortcut v x₀)) :
    iterShortcut u x₀ = iterShortcut v x₀ := by
  have hper_self : ∀ k : ℕ, iterShortcut S (iterShortcut k x₀) = iterShortcut k x₀ := by
    intro k
    rw [← iterShortcut_add, iterShortcut_periodic_add hcyc k]
  have hu : iterShortcut S (iterShortcut u x₀) =
      iterShortcut (S - 1) (shortcutStep (iterShortcut u x₀)) := by
    have hS1 : S = 1 + (S - 1) := by omega
    conv_lhs => rw [hS1, iterShortcut_add]
    rfl
  have hv : iterShortcut S (iterShortcut v x₀) =
      iterShortcut (S - 1) (shortcutStep (iterShortcut v x₀)) := by
    have hS1 : S = 1 + (S - 1) := by omega
    conv_lhs => rw [hS1, iterShortcut_add]
    rfl
  calc
    iterShortcut u x₀ = iterShortcut S (iterShortcut u x₀) := (hper_self u).symm
    _ = iterShortcut (S - 1) (shortcutStep (iterShortcut u x₀)) := hu
    _ = iterShortcut (S - 1) (shortcutStep (iterShortcut v x₀)) := by rw [heq]
    _ = iterShortcut S (iterShortcut v x₀) := hv.symm
    _ = iterShortcut v x₀ := hper_self v

private lemma iterShortcut_pos {x₀ : ℕ} (hx : 1 ≤ x₀) : ∀ t, 1 ≤ iterShortcut t x₀ := by
  intro t
  induction t generalizing x₀ with
  | zero => exact hx
  | succ t ih =>
    apply ih
    unfold shortcutStep
    split <;> omega

/-- **Theorem 4 (Global Cycle Extremum Gap `x_u ≥ 3 x_v + 3`):**
Every non-trivial Collatz cycle (`x₀ ∉ {1, 2}`) admits an even orbit element `x_u` and an odd
orbit element `x_v` with `3 * x_v + 3 ≤ x_u`, strictly forbidding collision at `3 * x_v + 1`. -/
theorem nontrivial_cycle_max_gt_three_min_add_one (S x₀ : ℕ) (hS : 1 ≤ S) (hx : 1 ≤ x₀)
    (hcyc : iterShortcut S x₀ = x₀) (hnontriv : ¬(x₀ = 1 ∨ x₀ = 2)) :
    ∃ u < S, ∃ v < S,
      iterShortcut u x₀ % 2 = 0 ∧
      iterShortcut v x₀ % 2 = 1 ∧
      3 * iterShortcut v x₀ + 3 ≤ iterShortcut u x₀ := by
  classical
  have hne : (Finset.range S).Nonempty := ⟨0, Finset.mem_range.mpr hS⟩
  obtain ⟨u, hu_mem, hu_max⟩ := (Finset.range S).exists_max_image (fun k => iterShortcut k x₀) hne
  obtain ⟨v, hv_mem, hv_min⟩ := (Finset.range S).exists_min_image (fun k => iterShortcut k x₀) hne
  have hu_lt : u < S := Finset.mem_range.mp hu_mem
  have hv_lt : v < S := Finset.mem_range.mp hv_mem
  have hu_all : ∀ k, iterShortcut k x₀ ≤ iterShortcut u x₀ := fun k => by
    rw [iterShortcut_periodic_mod hcyc k]
    exact hu_max (k % S) (Finset.mem_range.mpr (Nat.mod_lt k hS))
  have hv_all : ∀ k, iterShortcut v x₀ ≤ iterShortcut k x₀ := fun k => by
    rw [iterShortcut_periodic_mod hcyc k]
    exact hv_min (k % S) (Finset.mem_range.mpr (Nat.mod_lt k hS))
  obtain ⟨i, j, hij⟩ := nontrivial_cycle_spread_gt_three S x₀ hS hx hcyc hnontriv
  have hi_le : iterShortcut i x₀ ≤ iterShortcut u x₀ := hu_all i
  have hj_ge : iterShortcut v x₀ ≤ iterShortcut j x₀ := hv_all j
  have hspread : 3 * iterShortcut v x₀ < iterShortcut u x₀ := by omega
  have hu_even : iterShortcut u x₀ % 2 = 0 := by
    by_contra hodd
    have hnxt_le : iterShortcut (u + 1) x₀ ≤ iterShortcut u x₀ := hu_all (u + 1)
    rw [iterShortcut_succ_right] at hnxt_le
    unfold shortcutStep at hnxt_le
    simp only [hodd, ↓reduceIte] at hnxt_le
    have hup : 1 ≤ iterShortcut u x₀ := iterShortcut_pos hx u
    omega
  have hv_odd : iterShortcut v x₀ % 2 = 1 := by
    by_contra hnodd
    have hveven : iterShortcut v x₀ % 2 = 0 := by omega
    have hnxt_ge : iterShortcut v x₀ ≤ iterShortcut (v + 1) x₀ := hv_all (v + 1)
    rw [iterShortcut_succ_right] at hnxt_ge
    unfold shortcutStep at hnxt_ge
    simp only [hveven, ↓reduceIte] at hnxt_ge
    have hvp : 1 ≤ iterShortcut v x₀ := iterShortcut_pos hx v
    omega
  have hne_step : iterShortcut u x₀ ≠ 3 * iterShortcut v x₀ + 1 := by
    intro heq
    have hstep_eq : shortcutStep (iterShortcut u x₀) = shortcutStep (iterShortcut v x₀) := by
      have hv_ne0 : iterShortcut v x₀ % 2 ≠ 0 := by omega
      have hsu : shortcutStep (iterShortcut u x₀) = iterShortcut u x₀ / 2 := by
        simp [shortcutStep, hu_even]
      have hsv : shortcutStep (iterShortcut v x₀) = (3 * iterShortcut v x₀ + 1) / 2 := by
        simp [shortcutStep, hv_ne0]
      rw [hsu, hsv, heq]
    have huv_eq := periodic_shortcutStep_injective_on_orbit hS hcyc hstep_eq
    omega
  refine ⟨u, hu_lt, v, hv_lt, hu_even, hv_odd, ?_⟩
  omega

/-- **Theorem 5 (Unknot / Pure Torus-Braid Characterisation of the `{1, 2}` Orbit):**
A positive Collatz cycle realises a zero-defect Lorenz torus braid (`W(orb) = z * m`) if and
only if it is the trivial unknot `{1, 2}`. -/
theorem unknot_unique_torus_braid_collatz_cycle (S x₀ : ℕ) (hS : 1 ≤ S) (hx : 1 ≤ x₀)
    (hcyc : iterShortcut S x₀ = x₀) :
    (lorenzBraidWrithe S (fun t => iterShortcut t x₀) =
        lorenzZeroCount S (fun t => iterShortcut t x₀) *
          lorenzOneCount S (fun t => iterShortcut t x₀)) ↔
      (x₀ = 1 ∨ x₀ = 2) := by
  set orb := fun t => iterShortcut t x₀
  have hpart := lorenz_writhe_plus_defects_partition S orb
  constructor
  · intro hsat
    by_contra hnontriv
    obtain ⟨u, hu, v, hv, hu_even, hv_odd, hgap⟩ :=
      nontrivial_cycle_max_gt_three_min_add_one S x₀ hS hx hcyc hnontriv
    have hmem : (u, v) ∈ (Finset.range S ×ˢ Finset.range S).filter (fun p =>
        orb p.1 % 2 = 0 ∧ orb p.2 % 2 = 1 ∧ 3 * orb p.2 + 1 ≤ orb p.1) := by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨hu, hv⟩, hu_even, hv_odd, ?_⟩
      change 3 * iterShortcut v x₀ + 1 ≤ iterShortcut u x₀
      omega
    have hpos : 1 ≤ lorenzOverDefect S orb := Finset.card_pos.mpr ⟨(u, v), hmem⟩
    change lorenzBraidWrithe S orb = lorenzZeroCount S orb * lorenzOneCount S orb at hsat
    omega
  · intro htriv
    have h_vals : ∀ t, orb t = 1 ∨ orb t = 2 := by
      intro t
      induction t with
      | zero => exact htriv
      | succ t ih =>
        dsimp [orb] at ih ⊢
        rw [iterShortcut_succ_right]
        rcases ih with ht | ht <;> rw [ht] <;> decide
    have hunder0 : lorenzUnderDefect S orb = 0 := by
      unfold lorenzUnderDefect
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨u, v⟩ _ ⟨hu, hv, hle⟩
      dsimp only at hu hv hle
      rcases h_vals u with h1 | h2 <;> rcases h_vals v with hv1 | hv2 <;> omega
    have hover0 : lorenzOverDefect S orb = 0 := by
      unfold lorenzOverDefect
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨u, v⟩ _ ⟨hu, hv, hle⟩
      dsimp only at hu hv hle
      rcases h_vals u with h1 | h2 <;> rcases h_vals v with hv1 | hv2 <;> omega
    change lorenzBraidWrithe S orb = lorenzZeroCount S orb * lorenzOneCount S orb
    omega

/-- **Theorem 6 (Torus-Braid Saturation Forces Complete Branch Threshold Separation):**
Whenever `lorenzBraidWrithe S x = z * m`, every even element dominates every odd element and
the Lorenz images strictly cross (`T(x_u) < T(x_v)`). -/
theorem lorenz_torus_saturation_forces_threshold_separation (S : ℕ) (x : ℕ → ℕ)
    (hsat : lorenzBraidWrithe S x = lorenzZeroCount S x * lorenzOneCount S x) :
    ∀ u < S, ∀ v < S, x u % 2 = 0 → x v % 2 = 1 →
      x v < x u ∧ shortcutStep (x u) < shortcutStep (x v) := by
  have hpart := lorenz_writhe_plus_defects_partition S x
  have hunder0 : lorenzUnderDefect S x = 0 := by omega
  have hover0 : lorenzOverDefect S x = 0 := by omega
  rw [lorenzUnderDefect, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hunder0
  rw [lorenzOverDefect, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hover0
  intro u hu v hv hu0 hv1
  have hmem : (u, v) ∈ Finset.range S ×ˢ Finset.range S :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hu, Finset.mem_range.mpr hv⟩
  have hnot_le : ¬(x u ≤ x v) := fun h => hunder0 hmem ⟨hu0, hv1, h⟩
  have hnot_ge : ¬(3 * x v + 1 ≤ x u) := fun h => hover0 hmem ⟨hu0, hv1, h⟩
  have hsu : shortcutStep (x u) = x u / 2 := by simp [shortcutStep, hu0]
  have hsv : shortcutStep (x v) = (3 * x v + 1) / 2 := by
    simp [shortcutStep, show x v % 2 ≠ 0 by omega]
  have h3v1_even : (3 * x v + 1) % 2 = 0 := by omega
  rw [hsu, hsv]
  refine ⟨by omega, by omega⟩

private lemma exists_downward_crossing (f : ℕ → ℕ) (a b M : ℕ)
    (hstart : M < f a) (hend : f (a + b) ≤ M) :
    ∃ t < b, M < f (a + t) ∧ f (a + t + 1) ≤ M := by
  induction b with
  | zero =>
    exfalso
    rw [add_zero] at hend
    omega
  | succ b ih =>
    by_cases hmid : f (a + b) ≤ M
    · obtain ⟨t, ht, h1, h2⟩ := ih hmid
      exact ⟨t, by omega, h1, h2⟩
    · exact ⟨b, by omega, by omega, by simpa [add_assoc] using hend⟩

/-- **Theorem 7 (Dyadic-Shell Lorenz Overshoot Lower Bound):**
Every `2^d`-fold spread above `3 * x_min + 1` forces at least `d + 1` distinct dyadic-shell
overshoot crossings into `lorenzOverDefect`, bounding braid writhe strictly below torus saturation. -/
theorem dyadic_spread_lorenz_overshoot_lower_bound (S x₀ d : ℕ) (hS : 1 ≤ S) (hx : 1 ≤ x₀)
    (hcyc : iterShortcut S x₀ = x₀) {u₀ v₀ : ℕ} (hu₀ : u₀ < S) (hv₀ : v₀ < S)
    (hv_min : ∀ k < S, iterShortcut v₀ x₀ ≤ iterShortcut k x₀)
    (hspread : 2 ^ d * (3 * iterShortcut v₀ x₀ + 1) < iterShortcut u₀ x₀) :
    d + 1 ≤ lorenzOverDefect S (fun t => iterShortcut t x₀) ∧
    lorenzBraidWrithe S (fun t => iterShortcut t x₀) + (d + 1) ≤
      lorenzZeroCount S (fun t => iterShortcut t x₀) *
        lorenzOneCount S (fun t => iterShortcut t x₀) := by
  set orb := fun t => iterShortcut t x₀
  have hv_all : ∀ k, orb v₀ ≤ orb k := fun k => by
    dsimp [orb]
    rw [iterShortcut_periodic_mod hcyc k]
    exact hv_min (k % S) (Nat.mod_lt k hS)
  have hv_odd : orb v₀ % 2 = 1 := by
    by_contra hnodd
    have hveven : iterShortcut v₀ x₀ % 2 = 0 := by
      dsimp [orb] at hnodd
      omega
    have hnxt : iterShortcut v₀ x₀ ≤ iterShortcut (v₀ + 1) x₀ := hv_all (v₀ + 1)
    have hstep_half : shortcutStep (iterShortcut v₀ x₀) = iterShortcut v₀ x₀ / 2 := by
      simp [shortcutStep, hveven]
    rw [iterShortcut_succ_right, hstep_half] at hnxt
    have hvp : 1 ≤ iterShortcut v₀ x₀ := iterShortcut_pos hx v₀
    omega
  let B := 3 * orb v₀ + 1
  let k_span := S + v₀ - u₀
  have hk_eq : u₀ + k_span = v₀ + S := by omega
  have hend_v : orb (u₀ + k_span) = orb v₀ := by
    dsimp [orb]
    rw [hk_eq, iterShortcut_periodic_add hcyc v₀]
  have hshell : ∀ j : ℕ,
      ∃ r : ℕ, r < S ∧ (j ≤ d →
        orb r % 2 = 0 ∧ 2 ^ j * B < orb r ∧ orb r ≤ 2 ^ (j + 1) * B) := by
    intro j
    by_cases hj_le : j ≤ d
    · have hpow_le : 2 ^ j ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hj_le
      have hM_start : 2 ^ j * B < orb u₀ := by
        have hm : 2 ^ j * B ≤ 2 ^ d * B := Nat.mul_le_mul_right B hpow_le
        exact lt_of_le_of_lt hm hspread
      have hM_end : orb (u₀ + k_span) ≤ 2 ^ j * B := by
        rw [hend_v]
        have hp : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
        have hB1 : orb v₀ ≤ B := by dsimp [B]; omega
        calc
          orb v₀ ≤ B := hB1
          _ = 1 * B := (one_mul B).symm
          _ ≤ 2 ^ j * B := Nat.mul_le_mul_right B hp
      obtain ⟨t, _, hgt, hnxt_le⟩ :=
        exists_downward_crossing orb u₀ k_span (2 ^ j * B) hM_start hM_end
      have ht_even : orb (u₀ + t) % 2 = 0 := by
        by_contra hnot
        have hstep_ge : orb (u₀ + t) ≤ orb (u₀ + t + 1) := by
          dsimp [orb]
          rw [iterShortcut_succ_right]
          unfold shortcutStep
          have hne0 : iterShortcut (u₀ + t) x₀ % 2 ≠ 0 := hnot
          simp only [hne0, ↓reduceIte]
          have hpos : 1 ≤ iterShortcut (u₀ + t) x₀ := iterShortcut_pos hx (u₀ + t)
          omega
        omega
      have ht_le_2M : orb (u₀ + t) ≤ 2 ^ (j + 1) * B := by
        have hhalf : orb (u₀ + t) / 2 ≤ 2 ^ j * B := by
          have hstep_half :
              shortcutStep (iterShortcut (u₀ + t) x₀) = iterShortcut (u₀ + t) x₀ / 2 := by
            simp [shortcutStep, show iterShortcut (u₀ + t) x₀ % 2 = 0 from ht_even]
          dsimp [orb] at hnxt_le
          rw [iterShortcut_succ_right, hstep_half] at hnxt_le
          exact hnxt_le
        rw [pow_succ', mul_assoc]
        omega
      refine ⟨(u₀ + t) % S, Nat.mod_lt (u₀ + t) hS, fun _ => ⟨?_, ?_, ?_⟩⟩
      · dsimp [orb]; rw [← iterShortcut_periodic_mod hcyc (u₀ + t)]; exact ht_even
      · dsimp [orb]; rw [← iterShortcut_periodic_mod hcyc (u₀ + t)]; exact hgt
      · dsimp [orb]; rw [← iterShortcut_periodic_mod hcyc (u₀ + t)]; exact ht_le_2M
    · exact ⟨0, hS, fun h => absurd h hj_le⟩
  choose r hr_lt hr_spec using hshell
  let targetFinset := (Finset.range S ×ˢ Finset.range S).filter (fun p =>
    orb p.1 % 2 = 0 ∧ orb p.2 % 2 = 1 ∧ 3 * orb p.2 + 1 ≤ orb p.1)
  have hcard : d + 1 ≤ targetFinset.card := by
    have hsub := Finset.card_le_card_of_injOn (fun j => (r j, v₀))
      (s := Finset.range (d + 1)) (t := targetFinset)
    rw [Finset.card_range] at hsub
    refine hsub ?_ ?_
    · intro j hj
      have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      obtain ⟨hr_even, hr_gt, _⟩ := hr_spec j hj_le
      have hp1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
      have hB_le : B ≤ 2 ^ j * B := by
        calc B = 1 * B := (one_mul B).symm
          _ ≤ 2 ^ j * B := Nat.mul_le_mul_right B hp1
      have hgt_B := lt_of_le_of_lt hB_le hr_gt
      simp only [Finset.mem_coe, targetFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨hr_lt j, hv₀⟩, hr_even, hv_odd, ?_⟩
      dsimp [B] at hgt_B
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      have hj₁_le : j₁ ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
      have hj₂_le : j₂ ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
      have hr_eq : r j₁ = r j₂ := (Prod.ext_iff.mp heq).1
      by_contra hne
      have hcases : j₁ < j₂ ∨ j₂ < j₁ := by omega
      rcases hcases with hlt | hlt
      · have hp_le : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by decide) hlt
        obtain ⟨_, _, h1⟩ := hr_spec j₁ hj₁_le
        obtain ⟨_, h2, _⟩ := hr_spec j₂ hj₂_le
        have hmid : 2 ^ (j₁ + 1) * B ≤ 2 ^ j₂ * B := Nat.mul_le_mul_right B hp_le
        rw [hr_eq] at h1
        omega
      · have hp_le : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by decide) hlt
        obtain ⟨_, _, h1⟩ := hr_spec j₂ hj₂_le
        obtain ⟨_, h2, _⟩ := hr_spec j₁ hj₁_le
        have hmid : 2 ^ (j₂ + 1) * B ≤ 2 ^ j₁ * B := Nat.mul_le_mul_right B hp_le
        rw [hr_eq] at h2
        omega
  have hpart := lorenz_writhe_plus_defects_partition S orb
  change d + 1 ≤ lorenzOverDefect S orb at hcard
  have hfin : lorenzBraidWrithe S orb + (d + 1) ≤
      lorenzZeroCount S orb * lorenzOneCount S orb := by omega
  exact ⟨hcard, hfin⟩

/-- **Theorem 8 (Foil `F1` (`3n - 1`) Non-Trivial Torus-Braid Saturation Sharpness):**
Under the `F1` (`3n - 1`) sign-flipped dynamics, the genuine integer 3-cycle `(5, 7, 10)`
saturates the `F1` torus-braid identity `lorenzBraidWritheMinus 3 orbMinus = 2 = 1 * 2`. -/
theorem f1_three_n_minus_one_torus_braid_foil_sharpness :
    let orbMinus := fun t => iterShortcutMinus t 5
    iterShortcutMinus 3 5 = 5 ∧
    orbMinus 0 = 5 ∧ orbMinus 1 = 7 ∧ orbMinus 2 = 10 ∧
    lorenzBraidWritheMinus 3 orbMinus =
      lorenzZeroCount 3 orbMinus * lorenzOneCount 3 orbMinus := by
  decide

end CollatzAnalytic.LorenzBraidKnotRigidity
