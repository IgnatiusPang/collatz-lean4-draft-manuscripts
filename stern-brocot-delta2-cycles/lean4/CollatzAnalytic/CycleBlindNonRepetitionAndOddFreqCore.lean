/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.BackwardTreeKirchhoffAndOddCore
import CollatzAnalytic.SeedInvariantKrasikovCert

/-!
# Cycle-Blind Non-Repetition (`H-B2*`), Rho-Orbit Equivalence, & Odd-Frequency Exclusion (`Track 34B`)

Formalises the finite-horizon cycle-blind non-repetition framework (`H-B2*`) and odd-frequency
barriers (`H-B3`) screened in Campaign 34 Phase 0 (`T3`, `T4`):

1. **`unboundedOrbit_injective_and_subset_window`:** Every `UnboundedOrbit n` is globally
   injective (`Function.Injective (fun t => iterShortcut t n)`), giving the unconditional
   inclusion `seedReachCount UnboundedOrbit X ≤ (windowInjectiveFinset A W X).card` (`H-B2*`).
2. **`rho_orbit_window_injective_iff`:** Exact rho-orbit window non-repetition characterisation
   `(∀ t₁ t₂ ∈ [A, A + W], f^[t₁] x = f^[t₂] x → t₁ = t₂) ↔ A + W < max A τ + p`.
3. **`hb2_star_standalone_and_paired_close_tier3c`:** Both Standalone Mode (`HB2StarStandalone C B`,
   `< X^(81/100)`) and Paired Mode (`HasOddCoprime3SeedDensity ∧ HB2StarSublinear C B`) imply
   `Tier3C_NoUnboundedOrbits`.
4. **`no_surplus_window_into_one` & `hb3_liminf_excludes_unbounded`:** Elementary integer proof
   that no positive-surplus window `3^(ΔA) ≥ 2^(Δt)` crosses a first arrival `T` at `1` (`T4`),
   plus proof that `HB3_SubcriticalOddFreqLiminf` (`liminf A_t / t < log_3 2`) excludes all
   unbounded shortcut orbits (`Tier3C_NoUnboundedOrbits`).
-/

namespace CollatzAnalytic.CycleBlindNonRepetitionAndOddFreqCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.Tier3CNoSkippingValleyLadder
open CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore
open CollatzAnalytic.BackwardTreeKirchhoffAndOddCore

/-! ## 1. Window-Injective Finite Horizon (`H-B2*`) & Global Orbit Injectivity -/

/-- Set of integers `1 ≤ n ≤ X` whose shortcut trajectory `[A, A + W]` has no repeated values. -/
noncomputable def windowInjectiveFinset (A W X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter fun n =>
    ∀ t₁ ∈ Finset.Icc A (A + W), ∀ t₂ ∈ Finset.Icc A (A + W),
      iterShortcut t₁ n = iterShortcut t₂ n → t₁ = t₂

/-- Standalone Mode `H-B2*` at `(C, B)`: `#N_{C, B}(X) = o(X^(81/100))` along window length
`K = Nat.log 2 X + 1`. -/
def HB2StarStandalone (C B : ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    let K := Nat.log 2 X + 1
    ((windowInjectiveFinset (C * K) (B * K) X).card : ℝ) < c * (X : ℝ) ^ ((81 : ℝ) / 100)

/-- Paired Mode `H-B2*` at `(C, B)`: `#N_{C, B}(X) = o(X)` along window length `K = Nat.log 2 X + 1`. -/
def HB2StarSublinear (C B : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    let K := Nat.log 2 X + 1
    ((windowInjectiveFinset (C * K) (B * K) X).card : ℝ) ≤ ε * (X : ℝ)

private lemma iterShortcut_tail_mod_of_eq {n t₁ t₂ : ℕ} (hlt : t₁ < t₂)
    (heq : iterShortcut t₁ n = iterShortcut t₂ n) :
    ∀ u : ℕ, iterShortcut (t₁ + u) n = iterShortcut (t₁ + u % (t₂ - t₁)) n := by
  let p := t₂ - t₁
  have hp : 1 ≤ p := by omega
  have hcyc : iterShortcut p (iterShortcut t₁ n) = iterShortcut t₁ n := by
    rw [← iterShortcut_add, show t₁ + p = t₂ by omega, ← heq]
  intro u
  rw [iterShortcut_add, iterShortcut_add, iterShortcut_periodic_mod hcyc u]

/-- Every unbounded shortcut orbit is globally injective (`t₁ ≠ t₂ → T^[t₁](n) ≠ T^[t₂](n)`), and
therefore contributes to `windowInjectiveFinset A W X` for all `A, W, X`. -/
theorem unboundedOrbit_injective_and_subset_window (A W X : ℕ) :
    (∀ n : ℕ, UnboundedOrbit n → Function.Injective (fun t : ℕ => iterShortcut t n)) ∧
    seedReachCount UnboundedOrbit X ≤ (windowInjectiveFinset A W X).card := by
  have hinj : ∀ n : ℕ, UnboundedOrbit n → Function.Injective (fun t : ℕ => iterShortcut t n) := by
    intro n hunb t₁ t₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmod := iterShortcut_tail_mod_of_eq hlt heq
      let B : ℕ := (Finset.range t₂).sup (fun s => iterShortcut s n)
      rcases hunb B with ⟨t, ht⟩
      have hle : iterShortcut t n ≤ B := by
        by_cases ht1 : t < t₁
        · exact Finset.le_sup (f := fun s => iterShortcut s n) (Finset.mem_range.mpr (by omega))
        · have hsub : t = t₁ + (t - t₁) := by omega
          have hmem : t₁ + (t - t₁) % (t₂ - t₁) < t₂ := by
            have := Nat.mod_lt (t - t₁) (by omega : 0 < t₂ - t₁)
            omega
          rw [hsub, hmod (t - t₁)]
          exact Finset.le_sup (f := fun s => iterShortcut s n) (Finset.mem_range.mpr hmem)
      omega
    · have hmod := iterShortcut_tail_mod_of_eq hgt heq.symm
      let B : ℕ := (Finset.range t₁).sup (fun s => iterShortcut s n)
      rcases hunb B with ⟨t, ht⟩
      have hle : iterShortcut t n ≤ B := by
        by_cases ht2 : t < t₂
        · exact Finset.le_sup (f := fun s => iterShortcut s n) (Finset.mem_range.mpr (by omega))
        · have hsub : t = t₂ + (t - t₂) := by omega
          have hmem : t₂ + (t - t₂) % (t₁ - t₂) < t₁ := by
            have := Nat.mod_lt (t - t₂) (by omega : 0 < t₁ - t₂)
            omega
          rw [hsub, hmod (t - t₂)]
          exact Finset.le_sup (f := fun s => iterShortcut s n) (Finset.mem_range.mpr hmem)
      omega
  refine ⟨hinj, ?_⟩
  unfold seedReachCount windowInjectiveFinset
  apply Finset.card_le_card
  intro n hn
  rw [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, fun t₁ _ t₂ _ heq => hinj n hn.2 heq⟩

/-! ## 2. Closed-Form Rho-Orbit Window Non-Repetition Equivalence -/

private lemma iterate_tau_add_mul_period {f : ℕ → ℕ} {x τ p : ℕ}
    (hper : f^[τ + p] x = f^[τ] x) (q r : ℕ) :
    f^[τ + (q * p + r)] x = f^[τ + r] x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show τ + ((q + 1) * p + r) = (q * p + r) + (τ + p) by ring, Function.iterate_add_apply,
      hper, ← Function.iterate_add_apply, show (q * p + r) + τ = τ + (q * p + r) by ring]
    exact ih

private lemma iterate_mod_of_ge {f : ℕ → ℕ} {x τ p : ℕ} (_hp : 1 ≤ p)
    (hper : f^[τ + p] x = f^[τ] x) {k : ℕ} (hk : τ ≤ k) :
    f^[k] x = f^[τ + (k - τ) % p] x := by
  have hdiv : (k - τ) / p * p + (k - τ) % p = k - τ := by
    rw [mul_comm]; exact Nat.div_add_mod (k - τ) p
  have hadd : τ + ((k - τ) / p * p + (k - τ) % p) = k := by omega
  calc f^[k] x = f^[τ + ((k - τ) / p * p + (k - τ) % p)] x := by rw [hadd]
    _ = f^[τ + (k - τ) % p] x := iterate_tau_add_mul_period hper ((k - τ) / p) ((k - τ) % p)

private lemma rho_orbit_eq_iff {f : ℕ → ℕ} {x τ p : ℕ} (hp : 1 ≤ p)
    (hinj : ∀ i < τ + p, ∀ j < τ + p, f^[i] x = f^[j] x → i = j)
    (hper : f^[τ + p] x = f^[τ] x) {i j : ℕ} (hij : i ≤ j) :
    f^[i] x = f^[j] x ↔ i = j ∨ (τ ≤ i ∧ p ∣ (j - i)) := by
  constructor
  · intro heq
    by_cases hlt : j < τ + p
    · left; exact hinj i (by omega) j hlt heq
    · have hj_ge : τ ≤ j := by omega
      have hjm := iterate_mod_of_ge hp hper hj_ge
      have hi_ge : τ ≤ i := by
        by_contra hilt
        have hi_lt : i < τ := by omega
        have hr_lt : τ + (j - τ) % p < τ + p := by
          have := Nat.mod_lt (j - τ) (by omega : 0 < p); omega
        have heq_r : f^[i] x = f^[τ + (j - τ) % p] x := heq.trans hjm
        have heq_idx := hinj i (by omega) (τ + (j - τ) % p) hr_lt heq_r
        omega
      right
      refine ⟨hi_ge, ?_⟩
      have him := iterate_mod_of_ge hp hper hi_ge
      have hr1 : τ + (i - τ) % p < τ + p := by
        have := Nat.mod_lt (i - τ) (by omega : 0 < p); omega
      have hr2 : τ + (j - τ) % p < τ + p := by
        have := Nat.mod_lt (j - τ) (by omega : 0 < p); omega
      have hmod_eq : (i - τ) % p = (j - τ) % p := by
        have h1 := hinj _ hr1 _ hr2 (him.symm.trans (heq.trans hjm))
        omega
      have hdiv1 := Nat.div_add_mod (i - τ) p
      have hdiv2 := Nat.div_add_mod (j - τ) p
      have hdiff : j - i = p * ((j - τ) / p - (i - τ) / p) := by
        have hq : (i - τ) / p ≤ (j - τ) / p := Nat.div_le_div_right (by omega : i - τ ≤ j - τ)
        calc j - i = (j - τ) - (i - τ) := by omega
          _ = (p * ((j - τ) / p) + (j - τ) % p) - (p * ((i - τ) / p) + (i - τ) % p) := by
              rw [hdiv1, hdiv2]
          _ = p * ((j - τ) / p - (i - τ) / p) := by
              rw [hmod_eq, Nat.add_sub_add_right, Nat.mul_sub]
      exact ⟨(j - τ) / p - (i - τ) / p, hdiff⟩
  · rintro (rfl | ⟨hi_ge, ⟨c, hdiv⟩⟩)
    · rfl
    · have hj_eq : j = τ + (c * p + (i - τ)) := by
        rw [Nat.mul_comm] at hdiv; omega
      rw [hj_eq, iterate_tau_add_mul_period hper c (i - τ), show τ + (i - τ) = i by omega]

/-- **Rho-Orbit Window Non-Repetition Law:**
For any ultimate cycle of transient `τ` and primitive period `p ≥ 1`, window `[A, A + W]` avoids
repetitions if and only if `A + W < max A τ + p`. -/
theorem rho_orbit_window_injective_iff (f : ℕ → ℕ) (x τ p : ℕ) (hp : 1 ≤ p)
    (hinj : ∀ i < τ + p, ∀ j < τ + p, f^[i] x = f^[j] x → i = j)
    (hper : f^[τ + p] x = f^[τ] x) (A W : ℕ) :
    (∀ t₁ ∈ Finset.Icc A (A + W), ∀ t₂ ∈ Finset.Icc A (A + W),
      f^[t₁] x = f^[t₂] x → t₁ = t₂) ↔
      A + W < max A τ + p := by
  constructor
  · intro hw
    by_contra hnot
    have hle : max A τ + p ≤ A + W := by omega
    have h1 : max A τ ∈ Finset.Icc A (A + W) :=
      Finset.mem_Icc.mpr ⟨le_max_left _ _, by omega⟩
    have h2 : max A τ + p ∈ Finset.Icc A (A + W) :=
      Finset.mem_Icc.mpr ⟨le_trans (le_max_left _ _) (Nat.le_add_right _ _), hle⟩
    have heq : f^[max A τ] x = f^[max A τ + p] x :=
      (rho_orbit_eq_iff hp hinj hper (Nat.le_add_right _ _)).mpr
        (Or.inr ⟨le_max_right _ _, ⟨1, by omega⟩⟩)
    have hsame := hw (max A τ) h1 (max A τ + p) h2 heq
    omega
  · intro hlt t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_Icc] at ht₁ ht₂
    rcases le_total t₁ t₂ with h12 | h21
    · rcases (rho_orbit_eq_iff hp hinj hper h12).mp heq with rfl | ⟨hτ, ⟨c, hdiv⟩⟩
      · rfl
      · cases c with
        | zero => simp at hdiv; omega
        | succ c' =>
          have hpt : p ≤ t₂ - t₁ := by rw [hdiv]; nlinarith
          have hmax : max A τ ≤ t₁ := max_le ht₁.1 hτ
          omega
    · rcases (rho_orbit_eq_iff hp hinj hper h21).mp heq.symm with rfl | ⟨hτ, ⟨c, hdiv⟩⟩
      · rfl
      · cases c with
        | zero => simp at hdiv; omega
        | succ c' =>
          have hpt : p ≤ t₁ - t₂ := by rw [hdiv]; nlinarith
          have hmax : max A τ ≤ t₂ := max_le ht₂.1 hτ
          omega

/-! ## 3. Standalone and Paired `H-B2*` Closures of `Tier3C_NoUnboundedOrbits` -/

private lemma exists_bound_of_not_unbounded {x : ℕ} (hnot : ¬ UnboundedOrbit x) :
    ∃ B : ℕ, ∀ t : ℕ, iterShortcut t x ≤ B := by
  unfold UnboundedOrbit at hnot
  push Not at hnot
  exact hnot

/-- Both Standalone Mode (`HB2StarStandalone C B`) and Paired Mode (`HasOddCoprime3SeedDensity ∧
HB2StarSublinear C B`) unconditionally imply `Tier3C_NoUnboundedOrbits`. -/
theorem hb2_star_standalone_and_paired_close_tier3c :
    ((∃ C B : ℕ, HB2StarStandalone C B) → Tier3C_NoUnboundedOrbits) ∧
    (HasOddCoprime3SeedDensity → (∃ C B : ℕ, HB2StarSublinear C B) → Tier3C_NoUnboundedOrbits) := by
  constructor
  · rintro ⟨C, B, hst⟩ x₀ hx0
    refine exists_bound_of_not_unbounded (unbounded_orbit_o_pow81_extinction (fun c hc => ?_) x₀ hx0)
    obtain ⟨X₀, hX₀⟩ := hst c hc
    refine ⟨X₀, fun X hX => ?_⟩
    have hcard : (seedReachCount UnboundedOrbit X : ℝ) ≤
        ((windowInjectiveFinset (C * (Nat.log 2 X + 1)) (B * (Nat.log 2 X + 1)) X).card : ℝ) :=
      Nat.cast_le.mpr (unboundedOrbit_injective_and_subset_window _ _ _).2
    exact lt_of_le_of_lt hcard (hX₀ X hX)
  · rintro hodd ⟨C, B, hsub⟩
    have hpos : HasPositiveBackwardTreeDensity :=
      hasPositiveBackwardTreeDensity_iff_odd_coprime3_seeds.mpr hodd
    have haa : AlmostAllBoundedOrbits := by
      intro ε hε
      obtain ⟨X₀, hX₀⟩ := hsub ε hε
      refine ⟨X₀, fun X hX => ?_⟩
      have hcard : (seedReachCount UnboundedOrbit X : ℝ) ≤
          ((windowInjectiveFinset (C * (Nat.log 2 X + 1)) (B * (Nat.log 2 X + 1)) X).card : ℝ) :=
        Nat.cast_le.mpr (unboundedOrbit_injective_and_subset_window _ _ _).2
      exact le_trans hcard (hX₀ X hX)
    exact positive_backward_density_excludes_unbounded_under_almost_all hpos haa

/-! ## 4. Pre-`1` Odd-Frequency Window Barrier & `H-B3` `liminf` Exclusion (`T4`) -/

/-- Number of odd shortcut steps along `0, 1, ..., t - 1` starting from `n`. -/
def oddStepsTo (t n : ℕ) : ℕ :=
  onesTotal t (fun k => iterShortcut k n % 2 == 1)

private lemma oddStepsTo_succ (t n : ℕ) :
    oddStepsTo (t + 1) n = oddStepsTo t n + if iterShortcut t n % 2 = 1 then 1 else 0 := by
  unfold oddStepsTo onesTotal
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases hmod : iterShortcut t n % 2 = 1
  · have hb : (iterShortcut t n % 2 == 1) = true := by simp [hmod]
    simp only [hmod, ↓reduceIte]
    exact Finset.card_insert_of_notMem (by simp)
  · have hb : (iterShortcut t n % 2 == 1) = false := by simp [hmod]
    simp [hb, hmod]

private lemma oddStepsTo_add (t u n : ℕ) :
    oddStepsTo (t + u) n = oddStepsTo t n + oddStepsTo u (iterShortcut t n) := by
  induction u with
  | zero => simp [oddStepsTo, onesTotal]
  | succ u ih =>
    rw [← Nat.add_assoc, oddStepsTo_succ, oddStepsTo_succ, ih, iterShortcut_add]
    omega

private lemma pre_one_pow_ineq (y : ℕ) : ∀ u : ℕ, 3 ^ oddStepsTo u y * y ≤ 2 ^ u * iterShortcut u y
  | 0 => by simp [oddStepsTo, onesTotal, iterShortcut]
  | u + 1 => by
    have ih := pre_one_pow_ineq y u
    let z := iterShortcut u y
    rw [oddStepsTo_succ, iterShortcut_succ_right]
    change 3 ^ (oddStepsTo u y + if z % 2 = 1 then 1 else 0) * y ≤ 2 ^ (u + 1) * shortcutStep z
    by_cases hodd : z % 2 = 1
    · have hs : 2 * shortcutStep z = 3 * z + 1 := by
        unfold shortcutStep
        have hne : z % 2 ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        omega
      simp only [hodd, ↓reduceIte]
      rw [pow_add, pow_one, mul_comm (3 ^ oddStepsTo u y) 3, mul_assoc 3,
        pow_succ, mul_assoc (2 ^ u) 2, hs]
      change 3 * (3 ^ oddStepsTo u y * y) ≤ 2 ^ u * (3 * z + 1)
      have ihz : 3 ^ oddStepsTo u y * y ≤ 2 ^ u * z := ih
      calc 3 * (3 ^ oddStepsTo u y * y) ≤ 3 * (2 ^ u * z) := Nat.mul_le_mul_left 3 ihz
        _ = 2 ^ u * (3 * z) := by ring
        _ ≤ 2 ^ u * (3 * z + 1) := Nat.mul_le_mul_left (2 ^ u) (by omega)
    · have hs : 2 * shortcutStep z = z := by
        unfold shortcutStep
        have hev : z % 2 = 0 := by omega
        simp only [hev, ↓reduceIte]
        omega
      simp only [hodd, ↓reduceIte, add_zero]
      rw [pow_succ, mul_assoc (2 ^ u) 2, hs]
      exact ih

private lemma one_orbit_oddStepsTo_bound : ∀ v : ℕ,
    2 * 3 ^ oddStepsTo v 1 ≤ (if v % 2 = 0 then 2 else 3) * 2 ^ v
  | 0 => by decide
  | v + 1 => by
    have ih := one_orbit_oddStepsTo_bound v
    have hpar_eq : iterShortcut v 1 = if v % 2 = 0 then 1 else 2 := by
      clear ih
      induction v with
      | zero => decide
      | succ k ihk =>
        rw [iterShortcut_succ_right, ihk]
        by_cases hk : k % 2 = 0
        · have hk1 : (k + 1) % 2 ≠ 0 := by omega
          simp only [hk, hk1, ↓reduceIte]; decide
        · have hk1 : (k + 1) % 2 = 0 := by omega
          simp only [hk, hk1, ↓reduceIte]; decide
    rw [oddStepsTo_succ, hpar_eq]
    by_cases hv : v % 2 = 0
    · have hv1 : (v + 1) % 2 ≠ 0 := by omega
      simp only [hv, hv1, ↓reduceIte] at ih ⊢
      rw [pow_add, pow_one, pow_succ]
      omega
    · have hv1 : (v + 1) % 2 = 0 := by omega
      have h2mod : (2 : ℕ) % 2 ≠ 1 := by decide
      simp only [hv, hv1, h2mod, ↓reduceIte, add_zero] at ih ⊢
      rw [pow_succ]
      omega

/-- **Pre-`1` Odd-Frequency Window Barrier (`T4`):**
No window `[t₁, t₂]` starting before first arrival `T` at `1` and ending at `t₂ ≥ T` can attain
`3 ^ (oddStepsTo t₂ n - oddStepsTo t₁ n) ≥ 2 ^ (t₂ - t₁)`. -/
theorem no_surplus_window_into_one {n T : ℕ} (hT1 : iterShortcut T n = 1)
    (hpre : ∀ s < T, 2 ≤ iterShortcut s n) {t₁ t₂ : ℕ} (ht1 : t₁ < T) (ht2 : T ≤ t₂) :
    3 ^ (oddStepsTo t₂ n - oddStepsTo t₁ n) < 2 ^ (t₂ - t₁) := by
  let u := T - t₁
  let v := t₂ - T
  have huT : t₁ + u = T := by omega
  have hvt2 : T + v = t₂ := by omega
  have hdiff_t : t₂ - t₁ = u + v := by omega
  have ho_u : oddStepsTo T n = oddStepsTo t₁ n + oddStepsTo u (iterShortcut t₁ n) := by
    rw [← huT, oddStepsTo_add]
  have ho_v : oddStepsTo t₂ n = oddStepsTo T n + oddStepsTo v 1 := by
    rw [← hvt2, oddStepsTo_add, hT1]
  have ho_diff : oddStepsTo t₂ n - oddStepsTo t₁ n = oddStepsTo u (iterShortcut t₁ n) + oddStepsTo v 1 := by
    omega
  have h1 := pre_one_pow_ineq (iterShortcut t₁ n) u
  have hy2 : 2 ≤ iterShortcut t₁ n := hpre t₁ ht1
  have hiter_u : iterShortcut u (iterShortcut t₁ n) = 1 := by
    rw [← iterShortcut_add, huT, hT1]
  rw [hiter_u, mul_one] at h1
  have h1' : 2 * 3 ^ oddStepsTo u (iterShortcut t₁ n) ≤ 2 ^ u := by
    rw [mul_comm]
    exact le_trans (Nat.mul_le_mul_left _ hy2) h1
  have h2 := one_orbit_oddStepsTo_bound v
  have h2' : 2 * 3 ^ oddStepsTo v 1 ≤ 3 * 2 ^ v := by
    refine le_trans h2 (Nat.mul_le_mul_right _ ?_)
    split_ifs <;> decide
  have hmul : 4 * (3 ^ oddStepsTo u (iterShortcut t₁ n) * 3 ^ oddStepsTo v 1) ≤ 3 * (2 ^ u * 2 ^ v) := by
    calc 4 * (3 ^ oddStepsTo u (iterShortcut t₁ n) * 3 ^ oddStepsTo v 1)
        = (2 * 3 ^ oddStepsTo u (iterShortcut t₁ n)) * (2 * 3 ^ oddStepsTo v 1) := by ring
      _ ≤ 2 ^ u * (3 * 2 ^ v) := Nat.mul_le_mul h1' h2'
      _ = 3 * (2 ^ u * 2 ^ v) := by ring
  have hpow2_pos : 0 < 2 ^ u * 2 ^ v := Nat.mul_pos (pow_pos (by decide) u) (pow_pos (by decide) v)
  rw [ho_diff, hdiff_t, pow_add, pow_add]
  omega

/-- Target `H-B3`: every positive seed has odd-step `liminf` strictly below `log 2 / log 3`. -/
def HB3_SubcriticalOddFreqLiminf : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ ρ : ℝ, ρ < Real.log 2 / Real.log 3 ∧
    ∀ T₀ : ℕ, ∃ t : ℕ, T₀ ≤ t ∧ (oddStepsTo t n : ℝ) ≤ ρ * (t : ℝ)

private lemma real_tail_pow_ineq {B : ℕ} (hB : 1 ≤ B) {y : ℕ}
    (hall : ∀ s : ℕ, B ≤ iterShortcut s y) :
    ∀ u : ℕ, ((3 : ℝ) + 1 / (B : ℝ)) ^ oddStepsTo u y * (y : ℝ) ≥
      (2 : ℝ) ^ u * (iterShortcut u y : ℝ)
  | 0 => by simp [oddStepsTo, onesTotal, iterShortcut]
  | u + 1 => by
    have ih := real_tail_pow_ineq hB hall u
    let z := iterShortcut u y
    have hzB : (B : ℝ) ≤ (z : ℝ) := by exact_mod_cast hall u
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    rw [oddStepsTo_succ, iterShortcut_succ_right]
    change ((3 : ℝ) + 1 / (B : ℝ)) ^ (oddStepsTo u y + if z % 2 = 1 then 1 else 0) * (y : ℝ) ≥
      (2 : ℝ) ^ (u + 1) * (shortcutStep z : ℝ)
    by_cases hodd : z % 2 = 1
    · have hs : (2 : ℝ) * (shortcutStep z : ℝ) = 3 * (z : ℝ) + 1 := by
        have hnat : 2 * shortcutStep z = 3 * z + 1 := by
          unfold shortcutStep
          have hne : z % 2 ≠ 0 := by omega
          simp only [hne, ↓reduceIte]
          omega
        exact_mod_cast hnat
      have h1z : (1 : ℝ) ≤ (z : ℝ) / (B : ℝ) := (one_le_div hB_pos).mpr hzB
      have hz_step : 3 * (z : ℝ) + 1 ≤ ((3 : ℝ) + 1 / (B : ℝ)) * (z : ℝ) := by
        calc 3 * (z : ℝ) + 1 ≤ 3 * (z : ℝ) + (z : ℝ) / (B : ℝ) := by linarith
          _ = ((3 : ℝ) + 1 / (B : ℝ)) * (z : ℝ) := by ring
      simp only [hodd, ↓reduceIte]
      rw [pow_add, pow_one, mul_comm _ ((3 : ℝ) + 1 / (B : ℝ)), mul_assoc,
        pow_succ, mul_assoc ((2 : ℝ) ^ u) 2, hs]
      calc ((2 : ℝ) ^ u * (3 * (z : ℝ) + 1))
          ≤ (2 : ℝ) ^ u * (((3 : ℝ) + 1 / (B : ℝ)) * (z : ℝ)) :=
            mul_le_mul_of_nonneg_left hz_step (by positivity)
        _ = ((3 : ℝ) + 1 / (B : ℝ)) * ((2 : ℝ) ^ u * (z : ℝ)) := by ring
        _ ≤ ((3 : ℝ) + 1 / (B : ℝ)) * (((3 : ℝ) + 1 / (B : ℝ)) ^ oddStepsTo u y * (y : ℝ)) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
    · have hs : (2 : ℝ) * (shortcutStep z : ℝ) = (z : ℝ) := by
        have hnat : 2 * shortcutStep z = z := by
          unfold shortcutStep
          have hev : z % 2 = 0 := by omega
          simp only [hev, ↓reduceIte]
          omega
        exact_mod_cast hnat
      simp only [hodd, ↓reduceIte, add_zero]
      rw [pow_succ, mul_assoc ((2 : ℝ) ^ u) 2, hs]
      exact ih

/-- **`H-B3` Exclusion of Unbounded Orbits:**
Any unbounded shortcut orbit has asymptotic odd-step density `≥ log 2 / log 3`; hence
`HB3_SubcriticalOddFreqLiminf` implies `Tier3C_NoUnboundedOrbits`. -/
theorem hb3_liminf_excludes_unbounded :
    (∀ {n : ℕ}, 1 ≤ n → UnboundedOrbit n → ∀ ρ : ℝ, ρ < Real.log 2 / Real.log 3 →
      ∃ T₀ : ℕ, ∀ t : ℕ, T₀ ≤ t → ρ * (t : ℝ) < (oddStepsTo t n : ℝ)) ∧
    (HB3_SubcriticalOddFreqLiminf → Tier3C_NoUnboundedOrbits) := by
  have hmain : ∀ {n : ℕ}, 1 ≤ n → UnboundedOrbit n → ∀ ρ : ℝ, ρ < Real.log 2 / Real.log 3 →
      ∃ T₀ : ℕ, ∀ t : ℕ, T₀ ≤ t → ρ * (t : ℝ) < (oddStepsTo t n : ℝ) := by
    intro n hn hunb ρ hρ
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hhalf_lt : (1 / 2 : ℝ) < Real.log 2 / Real.log 3 := by
      rw [lt_div_iff₀ hlog3]
      have h43 : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
      have h22 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith
    let ρ' : ℝ := max ρ (1 / 2)
    have hρ'_lt : ρ' < Real.log 2 / Real.log 3 := max_lt hρ hhalf_lt
    have hρ'_pos : 0 < ρ' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hρ'_lt1 : ρ' < 1 := lt_trans hρ'_lt ((div_lt_one hlog3).mpr (Real.log_lt_log (by norm_num) (by norm_num)))
    let δ : ℝ := Real.log 2 - ρ' * Real.log 3
    have hδ : 0 < δ := by dsimp [δ]; rw [sub_pos, ← lt_div_iff₀ hlog3]; exact hρ'_lt
    obtain ⟨B, hB⟩ := exists_nat_gt (1 / δ)
    have hB_pos : 1 ≤ B := by
      have : (0 : ℝ) < (B : ℝ) := lt_trans (by positivity) hB
      exact_mod_cast (by
        by_contra h0
        have hBz : B = 0 := by omega
        subst hBz; norm_num at this)
    have hB_inv : 1 / (3 * (B : ℝ)) ≤ δ / 2 := by
      have hBr : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
      have h1 : 1 ≤ δ * (B : ℝ) := (div_lt_iff₀' hδ).mp hB |>.le
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    obtain ⟨T, hT⟩ := (unbounded_orbit_tends_to_atTop_and_valley_mod4.1 n hunb B)
    have htail : ∀ s : ℕ, B ≤ iterShortcut s (iterShortcut T n) := fun s => by
      rw [← iterShortcut_add]
      exact (hT (T + s) (by omega)).le
    let C₀ : ℝ := Real.log (iterShortcut T n : ℝ) + (T : ℝ) * Real.log 2
    obtain ⟨U₀, hU₀⟩ := exists_nat_gt (C₀ / (δ / 2))
    refine ⟨T + U₀, fun t ht => ?_⟩
    let u := t - T
    have htu : T + u = t := by omega
    have hu_U0 : (U₀ : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by omega : U₀ ≤ u)
    have h1 := real_tail_pow_ineq hB_pos htail u
    have hiter_T_pos : (1 : ℝ) ≤ (iterShortcut T n : ℝ) := by exact_mod_cast iterShortcut_pos hn T
    have hiter_Tu_pos : (1 : ℝ) ≤ (iterShortcut u (iterShortcut T n) : ℝ) := by
      exact_mod_cast le_trans hB_pos (htail u)
    have h2u_le : (2 : ℝ) ^ u ≤ ((3 : ℝ) + 1 / (B : ℝ)) ^ oddStepsTo u (iterShortcut T n) * (iterShortcut T n : ℝ) := by
      calc (2 : ℝ) ^ u = (2 : ℝ) ^ u * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ u * (iterShortcut u (iterShortcut T n) : ℝ) := mul_le_mul_of_nonneg_left hiter_Tu_pos (by positivity)
        _ ≤ _ := h1
    have h3B_pos : (0 : ℝ) < (3 : ℝ) + 1 / (B : ℝ) := by positivity
    have hlog_ineq : (u : ℝ) * Real.log 2 ≤ Real.log (iterShortcut T n : ℝ) +
        (oddStepsTo u (iterShortcut T n) : ℝ) * Real.log ((3 : ℝ) + 1 / (B : ℝ)) := by
      have hlog := Real.log_le_log (by positivity) h2u_le
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
      linarith
    have hlog3B : Real.log ((3 : ℝ) + 1 / (B : ℝ)) ≤ Real.log 3 + δ / 2 := by
      have hBr : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
      have hsplit : (3 : ℝ) + 1 / (B : ℝ) = 3 * (1 + 1 / (3 * (B : ℝ))) := by field_simp
      rw [hsplit, Real.log_mul (by norm_num) (by positivity)]
      have hsub := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * (B : ℝ)) by positivity)
      linarith
    have ho_le : (oddStepsTo u (iterShortcut T n) : ℝ) ≤ (oddStepsTo t n : ℝ) := by
      have hnat : oddStepsTo t n = oddStepsTo T n + oddStepsTo u (iterShortcut T n) := by
        rw [← htu, oddStepsTo_add]
      exact_mod_cast (by omega : oddStepsTo u (iterShortcut T n) ≤ oddStepsTo t n)
    have hlog_final : (u : ℝ) * Real.log 2 ≤
        Real.log (iterShortcut T n : ℝ) + (oddStepsTo t n : ℝ) * (Real.log 3 + δ / 2) := by
      have h3B_nn : 0 ≤ Real.log ((3 : ℝ) + 1 / (B : ℝ)) :=
        Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 1 / (B : ℝ) by positivity])
      calc (u : ℝ) * Real.log 2
          ≤ Real.log (iterShortcut T n : ℝ) +
              (oddStepsTo u (iterShortcut T n) : ℝ) * Real.log ((3 : ℝ) + 1 / (B : ℝ)) := hlog_ineq
        _ ≤ Real.log (iterShortcut T n : ℝ) + (oddStepsTo t n : ℝ) * Real.log ((3 : ℝ) + 1 / (B : ℝ)) := by
            gcongr
        _ ≤ Real.log (iterShortcut T n : ℝ) + (oddStepsTo t n : ℝ) * (Real.log 3 + δ / 2) := by
            gcongr
    have h_not_le : ¬ ((oddStepsTo t n : ℝ) ≤ ρ' * (t : ℝ)) := by
      intro hle
      have hcomb : ρ' * (Real.log 3 + δ / 2) ≤ Real.log 2 - δ / 2 := by
        dsimp [δ]; nlinarith
      have ht_eq : (t : ℝ) = (T : ℝ) + (u : ℝ) := by exact_mod_cast htu.symm
      have hbound : (u : ℝ) * Real.log 2 ≤ Real.log (iterShortcut T n : ℝ) +
          ((T : ℝ) + (u : ℝ)) * (Real.log 2 - δ / 2) := by
        calc (u : ℝ) * Real.log 2
            ≤ Real.log (iterShortcut T n : ℝ) + (oddStepsTo t n : ℝ) * (Real.log 3 + δ / 2) := hlog_final
          _ ≤ Real.log (iterShortcut T n : ℝ) + (ρ' * (t : ℝ)) * (Real.log 3 + δ / 2) := by
              gcongr
          _ = Real.log (iterShortcut T n : ℝ) + (t : ℝ) * (ρ' * (Real.log 3 + δ / 2)) := by ring
          _ ≤ Real.log (iterShortcut T n : ℝ) + (t : ℝ) * (Real.log 2 - δ / 2) := by
              gcongr
          _ = Real.log (iterShortcut T n : ℝ) + ((T : ℝ) + (u : ℝ)) * (Real.log 2 - δ / 2) := by rw [ht_eq]
      have hC_lt : C₀ < (δ / 2) * (u : ℝ) := by
        have h1' : C₀ < (δ / 2) * (U₀ : ℝ) := (div_lt_iff₀' (by positivity : 0 < δ / 2)).mp hU₀
        have h2' : (δ / 2) * (U₀ : ℝ) ≤ (δ / 2) * (u : ℝ) := mul_le_mul_of_nonneg_left hu_U0 (by positivity)
        linarith
      have hTδ : 0 ≤ (T : ℝ) * (δ / 2) := by positivity
      dsimp [C₀] at hC_lt
      linarith
    have hρ_le_ρ' : ρ * (t : ℝ) ≤ ρ' * (t : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
    linarith [lt_of_not_ge h_not_le]
  refine ⟨hmain, fun hhb3 n hn => ?_⟩
  by_contra hnot
  have hunb : UnboundedOrbit n := by
    unfold UnboundedOrbit
    push Not at hnot
    exact hnot
  obtain ⟨ρ, hρ, hall⟩ := hhb3 n hn
  obtain ⟨T₀, hT₀⟩ := hmain hn hunb ρ hρ
  obtain ⟨t, ht, hle⟩ := hall T₀
  linarith [hT₀ t ht]

end CollatzAnalytic.CycleBlindNonRepetitionAndOddFreqCore

-- APAF Bioinformatics | CycleBlindNonRepetitionAndOddFreqCore.lean | Approved | 2026-12-11
