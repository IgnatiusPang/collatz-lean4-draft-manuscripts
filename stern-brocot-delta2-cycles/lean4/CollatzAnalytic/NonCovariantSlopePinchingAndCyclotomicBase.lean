/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.GeneralPeriodicBlockCentreBase

/-!
# Non-Covariant Slope Pinching & Cyclotomic Base Retention (`W89-C2a`, `W89-C2b`)

Establishes two unconditional, pure-integer results (zero `Real.log`, zero `MeasureTheory`,
zero legacy `#613`/`#614`/`#689` hubs, zero `maxHeartbeats` overrides;
`collatz_conjecture_closed = false`):

1. **Non-covariant pure-integer slope pinching (`W89-C2a`):**
   - `pos_shortcut_cycle_slope_pinching_bounds`: derives
     `3^m * x0^m < 2^S * x0^m ∧ 2^S * x0^m ≤ (3 * x0 + c)^m` directly from a positive
     periodic shortcut orbit of `3x + c` (`c ≥ 1`, `S ≥ 1`, global odd minimum `x0 ≥ 1`).
   - `pos_cycle_rational_cone_exclusion`: `(3 * x0 + c)^q < x0^q * 2^p → q * S < p * m`.
   - `pos_cycle_non_covariant_integer_slope_pinching`: for `c = 1`, pure-integer ray exclusions
     `x0 ≥ 3 → 4 * S < 7 * m`, `x0 ≥ 7 → 3 * S < 5 * m` (killing `(5g, 3g)`), and
     `x0 ≥ 33 → 5 * S < 8 * m` (killing `(8g, 5g)`, covering `3x+13@131` and `3x+13@283,319`),
     paired with sharpness witnesses at `x0 = 1, 5, 31` and widening witness on `3x+13@131`.
2. **Cyclotomic base-quotient retention (`W89-C2b`):**
   - `cyclotomic_base_quotient_factor_eq` and `cyclotomic_base_quotient_gcd_eq`:
     `2^(g * s0) - 3^(g * m0) = (2^s0 - 3^m0) * Q_g(2^s0, 3^m0)` and
     `Int.gcd D0 Q_g = Int.gcd D0 g` for every `g ≥ 1` (and `g = 0`).
   - `c1_nontrivial_pos_cycle_retains_base_ge_five_and_cyclotomic_quotient`:
     `4 * s0 < 7 * m0` and `3^m0 < 2^s0` force `m0 ≥ 3`, `s0 ≥ 5`, and `D0 ≥ 5`, contrasted
     with the concrete `3x+13@131` cancellation witness (`S = 24, m = 15, g = 3, D0 = 13 = c`,
     `Q_3 = 186793`, `C(w) = 24469883`, `C(w) % 13 = 9`, 8-bit block weights `[6, 6, 3]`).
-/

namespace CollatzAnalytic.NonCovariantSlopePinchingAndCyclotomicBase

open scoped BigOperators
open CollatzAnalytic.GeneralPeriodicBlockCentreBase

/-! ## 1. Pure-Integer Non-Covariant Slope Pinching (`W89-C2a`) -/

/-- A positive periodic shortcut orbit of `x ↦ (3x + c)/2` (`true`) and `x ↦ x/2` (`false`)
with period `S = P.length`, odd count `m = blockOnes P`, and global minimum `x0`. -/
def IsPosShortcutCycle (c : ℤ) (P : List Bool) (x : ℕ → ℤ) (x0 : ℤ) : Prop :=
  1 ≤ P.length ∧
  1 ≤ x0 ∧
  x P.length = x 0 ∧
  (∀ t < P.length, x0 ≤ x t) ∧
  (∀ t (ht : t < P.length),
    if P[t] then 2 * x (t + 1) = 3 * x t + c else 2 * x (t + 1) = x t)

/-- Telescoping product inequality along the first `k` steps of a positive shortcut orbit,
deriving both lower (with strict inequality once an odd step occurs) and upper pinching bounds
directly from the recurrence. -/
private lemma shortcut_prefix_pinching {c : ℤ} {P : List Bool} {x : ℕ → ℤ} {x0 : ℤ}
    (hc : 1 ≤ c) (hcyc : IsPosShortcutCycle c P x x0) :
    ∀ k ≤ P.length,
      let mk := blockOnes (P.take k)
      (3 : ℤ) ^ mk * x 0 ≤ (2 : ℤ) ^ k * x k ∧
      (1 ≤ mk → (3 : ℤ) ^ mk * x 0 < (2 : ℤ) ^ k * x k) ∧
      (2 : ℤ) ^ k * x0 ^ mk * x k ≤ (3 * x0 + c) ^ mk * x 0 := by
  intro k
  induction k with
  | zero =>
      intro _
      simp [blockOnes]
  | succ k ih =>
      intro hk
      have hk_lt : k < P.length := by omega
      have hih := ih (by omega)
      dsimp only at hih ⊢
      set mk := blockOnes (P.take k)
      have htake : P.take (k + 1) = P.take k ++ [P[k]] := by
        simpa only [] using List.take_succ_eq_append_getElem hk_lt
      have hones_app : ∀ (l₁ l₂ : List Bool), blockOnes (l₁ ++ l₂) = blockOnes l₁ + blockOnes l₂ := by
        intro l₁ l₂
        induction l₁ with
        | nil => simp [blockOnes]
        | cons b bs ihb =>
            simp only [List.cons_append, blockOnes, ihb]
            omega
      have hmk_succ : blockOnes (P.take (k + 1)) = mk + (if P[k] then 1 else 0) := by
        rw [htake, hones_app]; simp [mk, blockOnes]
      have hstep := hcyc.2.2.2.2 k hk_lt
      have hxk_ge : x0 ≤ x k := hcyc.2.2.2.1 k hk_lt
      have hx0_pos : 0 < x0 := by linarith [hcyc.2.1]
      have h2k_pos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
      have h3mk_pos : (0 : ℤ) < (3 : ℤ) ^ mk := by positivity
      have hx0mk_pos : (0 : ℤ) < x0 ^ mk := pow_pos hx0_pos mk
      have h3c_pos : 0 < 3 * x0 + c := by linarith
      rw [hmk_succ]
      cases hb : P[k] with
      | false =>
          rw [hb] at hstep
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hstep ⊢
          refine ⟨?_, ?_, ?_⟩
          · rw [pow_succ', show (2 : ℤ) * (2 : ℤ) ^ k * x (k + 1) =
              (2 : ℤ) ^ k * (2 * x (k + 1)) by ring, hstep]; linarith [hih.1]
          · intro hmk_pos
            rw [pow_succ', show (2 : ℤ) * (2 : ℤ) ^ k * x (k + 1) =
              (2 : ℤ) ^ k * (2 * x (k + 1)) by ring, hstep]; linarith [hih.2.1 hmk_pos]
          · rw [pow_succ', show (2 : ℤ) * (2 : ℤ) ^ k * x0 ^ mk * x (k + 1) =
              (2 : ℤ) ^ k * x0 ^ mk * (2 * x (k + 1)) by ring, hstep]
            exact hih.2.2
      | true =>
          rw [hb] at hstep
          simp only [↓reduceIte] at hstep ⊢
          have hlo : (3 : ℤ) ^ (mk + 1) * x 0 < (2 : ℤ) ^ (k + 1) * x (k + 1) := by
            rw [pow_succ', pow_succ', show 2 * (2 : ℤ) ^ k * x (k + 1) =
              (2 : ℤ) ^ k * (2 * x (k + 1)) by ring, hstep]
            have h1 : 3 * ((3 : ℤ) ^ mk * x 0) ≤ 3 * ((2 : ℤ) ^ k * x k) :=
              mul_le_mul_of_nonneg_left hih.1 (by norm_num)
            have h2 : 3 * ((2 : ℤ) ^ k * x k) < (2 : ℤ) ^ k * (3 * x k + c) := by
              nlinarith [h2k_pos, hc]
            linarith
          have hhi : (2 : ℤ) ^ (k + 1) * x0 ^ (mk + 1) * x (k + 1) ≤
              (3 * x0 + c) ^ (mk + 1) * x 0 := by
            have hlocal : x0 * (2 * x (k + 1)) ≤ (3 * x0 + c) * x k := by
              rw [hstep]; nlinarith [hxk_ge, hc]
            calc (2 : ℤ) ^ (k + 1) * x0 ^ (mk + 1) * x (k + 1)
                = ((2 : ℤ) ^ k * x0 ^ mk) * (x0 * (2 * x (k + 1))) := by
                    rw [pow_succ', pow_succ']; ring
              _ ≤ ((2 : ℤ) ^ k * x0 ^ mk) * ((3 * x0 + c) * x k) :=
                    mul_le_mul_of_nonneg_left hlocal (mul_pos h2k_pos hx0mk_pos).le
              _ = (3 * x0 + c) * ((2 : ℤ) ^ k * x0 ^ mk * x k) := by ring
              _ ≤ (3 * x0 + c) * ((3 * x0 + c) ^ mk * x 0) :=
                    mul_le_mul_of_nonneg_left hih.2.2 h3c_pos.le
              _ = (3 * x0 + c) ^ (mk + 1) * x 0 := by rw [pow_succ']; ring
          exact ⟨hlo.le, fun _ => hlo, hhi⟩

/-- Derives the pure-integer slope-pinching inequalities directly from any positive periodic
shortcut cycle of `3x + c` (`c ≥ 1`). Also proves automatically that `1 ≤ blockOnes P`. -/
theorem pos_shortcut_cycle_slope_pinching_bounds
    {c : ℤ} (hc : 1 ≤ c) {P : List Bool} {x : ℕ → ℤ} {x0 : ℤ}
    (hcyc : IsPosShortcutCycle c P x x0) :
    let S := P.length
    let m := blockOnes P
    1 ≤ m ∧
    (3 : ℤ) ^ m < (2 : ℤ) ^ S ∧
    (3 : ℤ) ^ m * x0 ^ m < (2 : ℤ) ^ S * x0 ^ m ∧
    (2 : ℤ) ^ S * x0 ^ m ≤ (3 * x0 + c) ^ m := by
  have hfull := shortcut_prefix_pinching hc hcyc P.length le_rfl
  dsimp only at hfull
  rw [List.take_length, hcyc.2.2.1] at hfull
  intro S m
  have hx0_pos : 0 < x0 := by linarith [hcyc.2.1]
  have hx0_val_pos : 0 < x 0 := lt_of_lt_of_le hx0_pos (hcyc.2.2.2.1 0 (by linarith [hcyc.1]))
  have hS_pos : 1 ≤ S := hcyc.1
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hmz : blockOnes P = 0 := by omega
    have hhi := hfull.2.2
    rw [hmz, pow_zero, pow_zero, mul_one, one_mul] at hhi
    have h2S_ge2 : (2 : ℤ) ≤ (2 : ℤ) ^ S := by
      have hnat : 2 ≤ 2 ^ S := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hS_pos
      exact_mod_cast hnat
    nlinarith [hx0_val_pos, h2S_ge2, hhi]
  have h3_lt_2 : (3 : ℤ) ^ m < (2 : ℤ) ^ S :=
    lt_of_mul_lt_mul_right (hfull.2.1 hm_pos) hx0_val_pos.le
  have hlo_x0 : (3 : ℤ) ^ m * x0 ^ m < (2 : ℤ) ^ S * x0 ^ m :=
    mul_lt_mul_of_pos_right h3_lt_2 (pow_pos hx0_pos m)
  have hhi_x0 : (2 : ℤ) ^ S * x0 ^ m ≤ (3 * x0 + c) ^ m :=
    le_of_mul_le_mul_right hfull.2.2 hx0_val_pos
  exact ⟨hm_pos, h3_lt_2, hlo_x0, hhi_x0⟩

/-- **General pure-integer rational cone theorem (`W89-C2a`):**
On any positive `3x + c` cycle (or any `(S, m, x0)` satisfying the slope-pinching upper bound),
`(3 * x0 + c)^q < x0^q * 2^p` forces `q * S < p * m` with zero `Real.log`. -/
theorem pos_cycle_rational_cone_exclusion
    {c x0 : ℤ} {S m p q : ℕ}
    (hc : 1 ≤ c) (hx0 : 1 ≤ x0) (hm : 1 ≤ m) (_hq : 1 ≤ q)
    (hupper : (2 : ℤ) ^ S * x0 ^ m ≤ (3 * x0 + c) ^ m)
    (hcone : (3 * x0 + c) ^ q < x0 ^ q * (2 : ℤ) ^ p) :
    q * S < p * m := by
  have hx0_pos : 0 < x0 := by omega
  have h3c_nn : 0 ≤ 3 * x0 + c := by omega
  have hpow_hi : ((2 : ℤ) ^ S * x0 ^ m) ^ q ≤ ((3 * x0 + c) ^ m) ^ q :=
    pow_le_pow_left₀ (by positivity) hupper q
  have hpow_cone : ((3 * x0 + c) ^ q) ^ m < (x0 ^ q * (2 : ℤ) ^ p) ^ m :=
    pow_lt_pow_left₀ hcone (pow_nonneg h3c_nn q) (by omega)
  have hchain : (2 : ℤ) ^ (q * S) * x0 ^ (q * m) < (2 : ℤ) ^ (p * m) * x0 ^ (q * m) := by
    calc (2 : ℤ) ^ (q * S) * x0 ^ (q * m)
        = ((2 : ℤ) ^ S * x0 ^ m) ^ q := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm S q, mul_comm m q]
      _ ≤ ((3 * x0 + c) ^ m) ^ q := hpow_hi
      _ = ((3 * x0 + c) ^ q) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm m q]
      _ < (x0 ^ q * (2 : ℤ) ^ p) ^ m := hpow_cone
      _ = (2 : ℤ) ^ (p * m) * x0 ^ (q * m) := by
            rw [mul_pow, ← pow_mul, ← pow_mul]; ring
  have h2_lt : (2 : ℤ) ^ (q * S) < (2 : ℤ) ^ (p * m) :=
    lt_of_mul_lt_mul_right hchain (pow_pos hx0_pos (q * m)).le
  exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).mp h2_lt

/-- Monotonicity of `(3 * x0 + c)^q < x0^q * 2^p` in `x0` for all `c ≥ 1`. -/
lemma rational_cone_mono_x0 {c X0 x0 : ℤ} {p q : ℕ}
    (hc : 1 ≤ c) (hX0 : 1 ≤ X0) (hle : X0 ≤ x0) (_hq : 1 ≤ q)
    (hbase : (3 * X0 + c) ^ q < X0 ^ q * (2 : ℤ) ^ p) :
    (3 * x0 + c) ^ q < x0 ^ q * (2 : ℤ) ^ p := by
  have hX0_pos : 0 < X0 := by omega
  have hx0_pos : 0 < x0 := by omega
  have hlin : X0 * (3 * x0 + c) ≤ x0 * (3 * X0 + c) := by nlinarith
  have hpow : X0 ^ q * (3 * x0 + c) ^ q ≤ x0 ^ q * (3 * X0 + c) ^ q := by
    rw [← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hlin q
  have hstrict : x0 ^ q * (3 * X0 + c) ^ q < x0 ^ q * (X0 ^ q * (2 : ℤ) ^ p) :=
    mul_lt_mul_of_pos_left hbase (pow_pos hx0_pos q)
  have hmul : X0 ^ q * (3 * x0 + c) ^ q < X0 ^ q * (x0 ^ q * (2 : ℤ) ^ p) := by
    have hr : x0 ^ q * (X0 ^ q * (2 : ℤ) ^ p) = X0 ^ q * (x0 ^ q * (2 : ℤ) ^ p) := by ring
    exact lt_of_le_of_lt hpow (hr ▸ hstrict)
  exact lt_of_mul_lt_mul_left hmul (pow_pos hX0_pos q).le

/-- **Explicit `c = 1` non-covariant pure-integer slope pinching (`W89-C2a`, `0` axioms):**
For any `(S, m, x0)` satisfying `2^S * x0^m ≤ (3 * x0 + 1)^m` with `m ≥ 1`:
- `x0 ≥ 3 → 4 * S < 7 * m` (from `10^4 = 10000 < 10368 = 3^4 * 2^7`);
- `x0 ≥ 7 → 3 * S < 5 * m` (from `22^3 = 10648 < 10976 = 7^3 * 2^5`, killing `(5g, 3g)`);
- `x0 ≥ 33 → 5 * S < 8 * m` (from `100^5 < 33^5 * 2^8`, killing `(8g, 5g)`). -/
theorem pos_cycle_non_covariant_integer_slope_pinching
    {S m : ℕ} {x0 : ℤ} (hm : 1 ≤ m)
    (hupper : (2 : ℤ) ^ S * x0 ^ m ≤ (3 * x0 + 1) ^ m) :
    (3 ≤ x0 → 4 * S < 7 * m) ∧
    (7 ≤ x0 → 3 * S < 5 * m) ∧
    (33 ≤ x0 → 5 * S < 8 * m) ∧
    (∀ g : ℕ, 1 ≤ g → 7 ≤ x0 → ¬ (S = 5 * g ∧ m = 3 * g)) ∧
    (∀ g : ℕ, 1 ≤ g → 33 ≤ x0 → ¬ (S = 8 * g ∧ m = 5 * g)) := by
  have h47 : 3 ≤ x0 → 4 * S < 7 * m := fun hx =>
    pos_cycle_rational_cone_exclusion le_rfl (by omega) hm (by decide) hupper
      (rational_cone_mono_x0 le_rfl (by decide : (1 : ℤ) ≤ 3) hx (by decide) (by norm_num))
  have h35 : 7 ≤ x0 → 3 * S < 5 * m := fun hx =>
    pos_cycle_rational_cone_exclusion le_rfl (by omega) hm (by decide) hupper
      (rational_cone_mono_x0 le_rfl (by decide : (1 : ℤ) ≤ 7) hx (by decide) (by norm_num))
  have h58 : 33 ≤ x0 → 5 * S < 8 * m := fun hx =>
    pos_cycle_rational_cone_exclusion le_rfl (by omega) hm (by decide) hupper
      (rational_cone_mono_x0 le_rfl (by decide : (1 : ℤ) ≤ 33) hx (by decide) (by norm_num))
  refine ⟨h47, h35, h58, ?_, ?_⟩
  · intro g _ hx ⟨hS, hm'⟩
    have := h35 hx; omega
  · intro g _ hx ⟨hS, hm'⟩
    have := h58 hx; omega

/-- Corollary connecting `IsPosShortcutCycle 1 P x x0` directly to `pos_cycle_non_covariant_integer_slope_pinching`. -/
theorem pos_shortcut_cycle_c1_slope_pinching
    {P : List Bool} {x : ℕ → ℤ} {x0 : ℤ}
    (hcyc : IsPosShortcutCycle 1 P x x0) :
    (3 ≤ x0 → 4 * P.length < 7 * blockOnes P) ∧
    (7 ≤ x0 → 3 * P.length < 5 * blockOnes P) ∧
    (33 ≤ x0 → 5 * P.length < 8 * blockOnes P) := by
  obtain ⟨hm, _, _, hhi⟩ := pos_shortcut_cycle_slope_pinching_bounds le_rfl hcyc
  have hp := pos_cycle_non_covariant_integer_slope_pinching hm hhi
  exact ⟨hp.1, hp.2.1, hp.2.2.1⟩

/-- Odd-threshold sharpness witnesses for `c = 1` at `x0 = 1, 5, 31` and widening witness on
`3x + 13@131` (`406^5 > 131^5 * 2^8`, allowing the `(24, 15) = (8*3, 5*3)` ray). -/
theorem slope_pinching_sharpness_and_widening_witnesses :
    (3 * (3 : ℤ) + 1) ^ 4 < (3 : ℤ) ^ 4 * (2 : ℤ) ^ 7 ∧
    (3 * (1 : ℤ) + 1) ^ 4 > (1 : ℤ) ^ 4 * (2 : ℤ) ^ 7 ∧
    (3 * (7 : ℤ) + 1) ^ 3 < (7 : ℤ) ^ 3 * (2 : ℤ) ^ 5 ∧
    (3 * (5 : ℤ) + 1) ^ 3 > (5 : ℤ) ^ 3 * (2 : ℤ) ^ 5 ∧
    (3 * (33 : ℤ) + 1) ^ 5 < (33 : ℤ) ^ 5 * (2 : ℤ) ^ 8 ∧
    (3 * (31 : ℤ) + 1) ^ 5 > (31 : ℤ) ^ 5 * (2 : ℤ) ^ 8 ∧
    (3 * (131 : ℤ) + 13) ^ 5 > (131 : ℤ) ^ 5 * (2 : ℤ) ^ 8 := by
  norm_num

/-! ## 2. Cyclotomic Base-Quotient Factorisation & Base Retention (`W89-C2b`) -/

/-- Exact cyclotomic quotient `Q_g(a, b) = ∑_{i=0}^{g-1} a^i b^{g - 1 - i}`. -/
def cyclotomicQuot (g : ℕ) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.range g, a ^ i * b ^ (g - 1 - i)

/-- Telescoping polynomial identity `a^g - b^g = (a - b) * cyclotomicQuot g a b`. -/
theorem pow_sub_pow_eq_mul_cyclotomicQuot (a b : ℤ) :
    ∀ g : ℕ, a ^ g - b ^ g = (a - b) * cyclotomicQuot g a b
  | 0 => by simp [cyclotomicQuot]
  | g + 1 => by
      have ih := pow_sub_pow_eq_mul_cyclotomicQuot a b g
      have hQ : cyclotomicQuot (g + 1) a b = a ^ g + b * cyclotomicQuot g a b := by
        unfold cyclotomicQuot
        rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one,
          Finset.mul_sum, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_lt : i < g := Finset.mem_range.mp hi
        have he : g - i = (g - 1 - i) + 1 := by omega
        rw [he, pow_succ']
        ring
      rw [hQ]
      calc a ^ (g + 1) - b ^ (g + 1)
          = a ^ g * (a - b) + b * (a ^ g - b ^ g) := by ring
        _ = a ^ g * (a - b) + b * ((a - b) * cyclotomicQuot g a b) := by rw [ih]
        _ = (a - b) * (a ^ g + b * cyclotomicQuot g a b) := by ring

/-- Exact cyclotomic base-quotient factorisation `2^(g * s0) - 3^(g * m0) = D0 * Q_g`. -/
theorem cyclotomic_base_quotient_factor_eq (g s0 m0 : ℕ) :
    (2 : ℤ) ^ (g * s0) - (3 : ℤ) ^ (g * m0) =
      ((2 : ℤ) ^ s0 - (3 : ℤ) ^ m0) * cyclotomicQuot g ((2 : ℤ) ^ s0) ((3 : ℤ) ^ m0) := by
  rw [mul_comm g s0, mul_comm g m0, pow_mul, pow_mul]
  exact pow_sub_pow_eq_mul_cyclotomicQuot ((2 : ℤ) ^ s0) ((3 : ℤ) ^ m0) g

/-- Congruence `(a - b) ∣ (cyclotomicQuot g a b - g * b^(g - 1))`. -/
private lemma sub_dvd_cyclotomicQuot_sub_mul_pow (a b : ℤ) (g : ℕ) :
    (a - b) ∣ (cyclotomicQuot g a b - (g : ℤ) * b ^ (g - 1)) := by
  unfold cyclotomicQuot
  have hsum : (g : ℤ) * b ^ (g - 1) = ∑ _i ∈ Finset.range g, b ^ (g - 1) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i hi => ?_
  have hi_lt : i < g := Finset.mem_range.mp hi
  have hsplit : b ^ (g - 1) = b ^ i * b ^ (g - 1 - i) := by
    rw [← pow_add, show i + (g - 1 - i) = g - 1 by omega]
  rw [hsplit, ← sub_mul]
  refine dvd_mul_of_dvd_left ?_ _
  rw [pow_sub_pow_eq_mul_cyclotomicQuot]
  exact dvd_mul_right _ _

/-- **Exact cyclotomic gcd identity (`W89-C2b`, `0` axioms):**
Whenever `IsCoprime a b`, `Int.gcd (a - b) (cyclotomicQuot g a b) = Int.gcd (a - b) g`. -/
theorem int_gcd_sub_cyclotomicQuot_eq (a b : ℤ) (g : ℕ) (hcop : IsCoprime a b) :
    Int.gcd (a - b) (cyclotomicQuot g a b) = Int.gcd (a - b) (g : ℤ) := by
  set d : ℤ := a - b
  have hdiff : d ∣ (cyclotomicQuot g a b - (g : ℤ) * b ^ (g - 1)) :=
    sub_dvd_cyclotomicQuot_sub_mul_pow a b g
  obtain ⟨k, hk⟩ := hdiff
  have heq_Q : cyclotomicQuot g a b = (g : ℤ) * b ^ (g - 1) + d * k := by linarith
  have hgcd1 : Int.gcd d (cyclotomicQuot g a b) = Int.gcd d ((g : ℤ) * b ^ (g - 1)) := by
    rw [heq_Q, show (g : ℤ) * b ^ (g - 1) + d * k = d * k + (g : ℤ) * b ^ (g - 1) by ring]
    exact Nat.dvd_antisymm
      (Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (by simpa using Int.gcd_dvd_left d (d * k + (g : ℤ) * b ^ (g - 1))))
        (Int.natCast_dvd_natCast.mp (by
          have hd1 : (Int.gcd d (d * k + (g : ℤ) * b ^ (g - 1)) : ℤ) ∣ d := Int.gcd_dvd_left _ _
          have hd2 : (Int.gcd d (d * k + (g : ℤ) * b ^ (g - 1)) : ℤ) ∣ (d * k + (g : ℤ) * b ^ (g - 1)) :=
            Int.gcd_dvd_right _ _
          exact Int.dvd_natAbs.mpr (by simpa using dvd_sub hd2 (dvd_mul_of_dvd_left hd1 k)))))
      (Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (by simpa using Int.gcd_dvd_left d ((g : ℤ) * b ^ (g - 1))))
        (Int.natCast_dvd_natCast.mp (by
          have hd1 : (Int.gcd d ((g : ℤ) * b ^ (g - 1)) : ℤ) ∣ d := Int.gcd_dvd_left _ _
          have hd2 : (Int.gcd d ((g : ℤ) * b ^ (g - 1)) : ℤ) ∣ (g : ℤ) * b ^ (g - 1) :=
            Int.gcd_dvd_right _ _
          exact Int.dvd_natAbs.mpr (dvd_add (dvd_mul_of_dvd_left hd1 k) hd2))))
  have hdb_cop : IsCoprime d b := by
    obtain ⟨u, v, huv⟩ := hcop
    exact ⟨u, u + v, by dsimp [d]; linarith⟩
  have hdbpow : IsCoprime d (b ^ (g - 1)) := hdb_cop.pow_right
  have hnat_cop : Nat.Coprime d.natAbs (b ^ (g - 1)).natAbs :=
    Int.isCoprime_iff_gcd_eq_one.mp hdbpow
  rw [hgcd1]
  unfold Int.gcd
  rw [Int.natAbs_mul, Nat.mul_comm]
  exact hnat_cop.symm.gcd_mul_left_cancel_right (g : ℤ).natAbs

/-- Instantiation of `int_gcd_sub_cyclotomicQuot_eq` at `(2^s0, 3^m0)`. -/
theorem cyclotomic_base_quotient_gcd_eq (g s0 m0 : ℕ) :
    let D0 : ℤ := (2 : ℤ) ^ s0 - (3 : ℤ) ^ m0
    let Qg : ℤ := cyclotomicQuot g ((2 : ℤ) ^ s0) ((3 : ℤ) ^ m0)
    (2 : ℤ) ^ (g * s0) - (3 : ℤ) ^ (g * m0) = D0 * Qg ∧
    Int.gcd D0 Qg = Int.gcd D0 (g : ℤ) := by
  have hcop23 : IsCoprime ((2 : ℤ) ^ s0) ((3 : ℤ) ^ m0) :=
    (show IsCoprime (2 : ℤ) (3 : ℤ) from ⟨-1, 1, by norm_num⟩).pow
  exact ⟨cyclotomic_base_quotient_factor_eq g s0 m0,
    int_gcd_sub_cyclotomicQuot_eq ((2 : ℤ) ^ s0) ((3 : ℤ) ^ m0) g hcop23⟩

/-- Elementary mod-`8` proof that `2^s0 - 3^m0 ≠ 1` for all `s0 ≥ 3`. -/
lemma two_pow_sub_three_pow_ne_one_of_ge_three {s0 m0 : ℕ} (hs : 3 ≤ s0) :
    (2 : ℤ) ^ s0 - (3 : ℤ) ^ m0 ≠ 1 := by
  intro heq
  have h2m : (2 : ℤ) ^ s0 % 8 = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
    rw [pow_add]; norm_num
  have h3m : ∀ k : ℕ, (3 : ℤ) ^ k % 8 = 1 ∨ (3 : ℤ) ^ k % 8 = 3 := fun k => by
    induction k with
    | zero => left; norm_num
    | succ k ih =>
        rw [pow_succ']
        rcases ih with h | h <;> [right; left] <;> omega
  have h3m0 := h3m m0
  omega

/-- **`c = 1` nontrivial base-retention theorem (`W89-C2b`, `0` axioms):**
Under `g ≥ 1`, `4 * (g * s0) < 7 * (g * m0)`, and `3^(g * m0) < 2^(g * s0)`, the primitive
parameters satisfy `m0 ≥ 3`, `s0 ≥ 5`, `D0 = 2^s0 - 3^m0 ≥ 5`, and `Q_g ≥ 1` (with `Q_g ≥ 59`
for `g ≥ 2`), so `D = D0 * Q_g` retains both `D0 ≥ 5` and `Q_g`. -/
theorem c1_nontrivial_pos_cycle_retains_base_ge_five_and_cyclotomic_quotient
    {g s0 m0 : ℕ} (_hg : 1 ≤ g)
    (hslope : 4 * (g * s0) < 7 * (g * m0))
    (hpos : 3 ^ (g * m0) < 2 ^ (g * s0)) :
    let D0 : ℤ := (2 : ℤ) ^ s0 - (3 : ℤ) ^ m0
    let Qg : ℤ := cyclotomicQuot g ((2 : ℤ) ^ s0) ((3 : ℤ) ^ m0)
    3 ≤ m0 ∧ 5 ≤ s0 ∧ 5 ≤ D0 ∧
    (2 : ℤ) ^ (g * s0) - (3 : ℤ) ^ (g * m0) = D0 * Qg ∧
    Int.gcd D0 Qg = Int.gcd D0 (g : ℤ) ∧
    (2 ≤ g → 59 ≤ Qg) := by
  have hs47 : 4 * s0 < 7 * m0 := by nlinarith
  have h3_lt_2 : 3 ^ m0 < 2 ^ s0 := by
    by_contra hge
    push Not at hge
    have hp : (2 ^ s0) ^ g ≤ (3 ^ m0) ^ g := Nat.pow_le_pow_left hge g
    rw [← pow_mul, ← pow_mul, mul_comm s0 g, mul_comm m0 g] at hp
    exact absurd hpos (not_lt_of_ge hp)
  have hm0_ge3 : 3 ≤ m0 := by
    by_contra hlt
    interval_cases m0
    · norm_num at h3_lt_2; omega
    · have : s0 ≤ 1 := by omega
      interval_cases s0 <;> norm_num at h3_lt_2
    · have : s0 ≤ 3 := by omega
      interval_cases s0 <;> norm_num at h3_lt_2
  have hs0_ge5 : 5 ≤ s0 := by
    by_contra hlt
    have h27 : 27 ≤ 3 ^ m0 := (by norm_num : 27 = 3 ^ 3) ▸ Nat.pow_le_pow_right (by decide : 1 ≤ 3) hm0_ge3
    have h16 : 2 ^ s0 ≤ 16 := (by norm_num : 16 = 2 ^ 4) ▸ Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    omega
  intro D0 Qg
  have hD0_pos : 0 < D0 := by
    have : (3 : ℤ) ^ m0 < (2 : ℤ) ^ s0 := by exact_mod_cast h3_lt_2
    dsimp [D0]; linarith
  have hD0_odd : D0 % 2 = 1 := by
    have h2e : (2 : ℤ) ^ s0 % 2 = 0 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s0 ≠ 0)
      rw [hk, pow_succ']; omega
    have h3o : ∀ k : ℕ, (3 : ℤ) ^ k % 2 = 1 := fun k => by
      induction k with
      | zero => norm_num
      | succ k ih => rw [pow_succ']; omega
    have h3m := h3o m0
    dsimp [D0]; omega
  have hD0_nd3 : D0 % 3 ≠ 0 := by
    have h3m : (3 : ℤ) ^ m0 % 3 = 0 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m0 ≠ 0)
      rw [hk, pow_succ']; omega
    have h2m : ∀ k : ℕ, (2 : ℤ) ^ k % 3 ≠ 0 := fun k => by
      induction k with
      | zero => norm_num
      | succ k ih => rw [pow_succ']; omega
    have h2s := h2m s0
    dsimp [D0]; omega
  have hD0_ne1 : D0 ≠ 1 := two_pow_sub_three_pow_ne_one_of_ge_three (by omega)
  have hD0_ge5 : 5 ≤ D0 := by omega
  have hfac := cyclotomic_base_quotient_gcd_eq g s0 m0
  have hQg_ge59 : 2 ≤ g → 59 ≤ Qg := fun hg2 => by
    have h01 : Finset.range 2 ⊆ Finset.range g := Finset.range_mono hg2
    have hnn : ∀ i ∈ Finset.range g,
        (0 : ℤ) ≤ ((2 : ℤ) ^ s0) ^ i * ((3 : ℤ) ^ m0) ^ (g - 1 - i) := fun i _ => by positivity
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg h01 (fun i hi _ => hnn i hi)
    change ∑ i ∈ Finset.range 2, ((2 : ℤ) ^ s0) ^ i * ((3 : ℤ) ^ m0) ^ (g - 1 - i) ≤ Qg at hsub
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hsub
    have h2_32 : (32 : ℤ) ≤ (2 : ℤ) ^ s0 := by
      have : 32 ≤ 2 ^ s0 := (by norm_num : 32 = 2 ^ 5) ▸ Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs0_ge5
      exact_mod_cast this
    have h3_27 : (27 : ℤ) ≤ (3 : ℤ) ^ m0 := by
      have : 27 ≤ 3 ^ m0 := (by norm_num : 27 = 3 ^ 3) ▸ Nat.pow_le_pow_right (by decide : 1 ≤ 3) hm0_ge3
      exact_mod_cast this
    have ht0 : (27 : ℤ) ≤ ((2 : ℤ) ^ s0) ^ 0 * ((3 : ℤ) ^ m0) ^ (g - 1 - 0) := by
      rw [pow_zero, one_mul]
      exact h3_27.trans (le_self_pow₀ (by linarith) (by omega))
    have ht1 : (32 : ℤ) ≤ ((2 : ℤ) ^ s0) ^ 1 * ((3 : ℤ) ^ m0) ^ (g - 1 - 1) := by
      rw [pow_one]
      have h3p : (1 : ℤ) ≤ ((3 : ℤ) ^ m0) ^ (g - 1 - 1) :=
        one_le_pow₀ (by linarith only [h3_27])
      exact h2_32.trans (le_mul_of_one_le_right (by linarith only [h2_32]) h3p)
    linarith
  exact ⟨hm0_ge3, hs0_ge5, hD0_ge5, hfac.1, hfac.2, hQg_ge59⟩

/-- Exact parity word of the positive foil `3x + 13@131` (`S = 24, m = 15, g = 3`). -/
def word3x13at131 : List Bool :=
  [true, true, true, true, false, false, true, true,
   true, true, true, true, false, true, true, false,
   true, true, false, true, false, false, false, false]

/-- Concrete cyclotomic cancellation witness on `3x + 13@131`:
`S = 24, m = 15, g = 3, (s0, m0) = (8, 5)`, `D0 = 2^8 - 3^5 = 13 = c`,
`Q_3 = 186793`, `D = 2428309 = 13 * 186793`, `C(w) = 24469883`, `C(w) % 13 = 9`,
`D * 131 = 13 * C(w)`, and 8-bit block weights `[6, 6, 3]`. -/
theorem witness_3x13_at_131_cyclotomic_cancellation :
    let w := word3x13at131
    w.length = 24 ∧
    blockOnes w = 15 ∧
    (2 : ℤ) ^ 8 - (3 : ℤ) ^ 5 = 13 ∧
    cyclotomicQuot 3 ((2 : ℤ) ^ 8) ((3 : ℤ) ^ 5) = 186793 ∧
    (2 : ℤ) ^ 24 - (3 : ℤ) ^ 15 = 13 * 186793 ∧
    blockCarry w = 24469883 ∧
    blockCarry w % 13 = 9 ∧
    ((2 : ℤ) ^ 24 - (3 : ℤ) ^ 15) * 131 = 13 * blockCarry w ∧
    [blockOnes (w.take 8), blockOnes ((w.drop 8).take 8), blockOnes (w.drop 16)] = [6, 6, 3] ∧
    Int.gcd 13 (cyclotomicQuot 3 ((2 : ℤ) ^ 8) ((3 : ℤ) ^ 5)) = 1 := by
  decide

end CollatzAnalytic.NonCovariantSlopePinchingAndCyclotomicBase

/- APAF Bioinformatics | NonCovariantSlopePinchingAndCyclotomicBase.lean | Approved | 2026-12-30 -/
