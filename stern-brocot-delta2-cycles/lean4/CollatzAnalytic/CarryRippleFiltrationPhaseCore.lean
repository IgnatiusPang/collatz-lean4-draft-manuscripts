/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.CarryRippleFiltrationCore

/-!
# Carry-Ripple Filtration Phase Transition Core (`#555`–`#557`)

Formalises the general `r`-round binary carry-ripple operator `truncatedCarryStep r x`
interpolating between `carryFreeShortcutStep` (`r = 0`, `#553`), `oneBitCarryShortcutStep`
(`r = 1`, `#554`), and the full Collatz shortcut map `shortcutStep` (`r → ∞`), together with:

1. **Universal Finite-Horizon Carry Convergence (`#555`):**
   `truncatedCarryStep r x = shortcutStep x` for every `x : ℕ` whenever `Nat.log 2 x + 2 ≤ r`.
2. **Sharp `r* = 2` Phase Transition & Exact `4`-Bit Cellular-Automaton Law (`#556`):**
   Exact local Boolean update law for `truncatedCarryStep 2 x` (`∀ k ≥ 2`) together with the
   verified non-trivial period-`4` cycle `[7, 11, 9, 14]` (`iterTruncatedCarry 2 4 7 = 7`).
3. **Universal Odd-Depth (`r = 3`) Cusp-Crush Theorem (`#557`):**
   For every `k : ℕ` and every odd `x ∈ [11 · 2^k, 12 · 2^k)`, carry truncation drops the top
   overflow carry at round `3`, forcing `truncatedCarryStep 3 x < 2 ^ (k + 1)` and hence
   `11 * truncatedCarryStep 3 x < 2 * x` (shattering spurious `T₂` / `T₄` cycles via a
   shrinking boundary-truncation band).
-/

namespace CollatzAnalytic.CarryRippleFiltrationPhaseCore

open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.CarryRippleFiltrationCore

/-! ## 1. General `r`-Round Binary Carry-Ripple State & Step Operator -/

/-- State tracker returning `(s_r, c_r)` after `r` binary half-adder carry-ripple rounds. -/
def carryRippleState : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, s, c => (s, c)
  | r + 1, s, c => carryRippleState r (s ^^^ c) (2 * (s &&& c))

/-- General `r`-bit carry-truncated Collatz shortcut step `T_r(x)`. -/
def truncatedCarryStep (r x : ℕ) : ℕ :=
  if x % 2 = 1 then (carryRippleState r (x ^^^ (x / 2)) (2 * (x &&& (x / 2)) + 1)).1 else x / 2

/-- Iterated `r`-bit carry-truncated shortcut map `T_r^[t](x)`. -/
def iterTruncatedCarry (r : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | t + 1, x => iterTruncatedCarry r t (truncatedCarryStep r x)

@[simp]
lemma carryRippleState_zero (s c : ℕ) : carryRippleState 0 s c = (s, c) := rfl

@[simp]
lemma carryRippleState_succ (r s c : ℕ) :
    carryRippleState (r + 1) s c = carryRippleState r (s ^^^ c) (2 * (s &&& c)) := rfl

/-! ## 2. Conservation, `2^r` Carry Alignment, & Universal Convergence (`#555`) -/

/-- Every ripple round conserves the integer sum `s + c`. -/
lemma carryRippleState_sum_eq (r s c : ℕ) :
    (carryRippleState r s c).1 + (carryRippleState r s c).2 = s + c := by
  induction r generalizing s c with
  | zero => rfl
  | succ r ih =>
    rw [carryRippleState_succ, ih]
    exact (nat_add_eq_xor_add_two_mul_and s c).symm

/-- If `2 ^ k ∣ c`, then `2 ^ k ∣ (s &&& c)`. -/
private lemma two_pow_dvd_and_of_dvd_right {k s c : ℕ} (hc : 2 ^ k ∣ c) :
    2 ^ k ∣ (s &&& c) := by
  rw [Nat.dvd_iff_mod_eq_zero] at hc ⊢
  have htest : ∀ j : ℕ, j < k → (s &&& c).testBit j = false := by
    intro j hj
    rw [Nat.testBit_and]
    have hcj : c.testBit j = false := by
      have hpow : c.testBit j = (c % 2 ^ k).testBit j := by
        rw [Nat.testBit_mod_two_pow]
        simp [hj]
      rw [hpow, hc]
      simp
    simp [hcj]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.zero_testBit, Nat.testBit_mod_two_pow]
  by_cases hj : j < k
  · simp [hj, htest j hj]
  · simp [hj]

private lemma carryRippleState_two_pow_dvd_aux (r k s c : ℕ) (hc : 2 ^ k ∣ c) :
    2 ^ (r + k) ∣ (carryRippleState r s c).2 := by
  induction r generalizing k s c with
  | zero => simpa using hc
  | succ r ih =>
    rw [carryRippleState_succ, show r + 1 + k = r + (k + 1) by omega]
    have hstep : 2 ^ (k + 1) ∣ 2 * (s &&& c) := by
      rw [Nat.pow_succ']
      exact Nat.mul_dvd_mul_left 2 (two_pow_dvd_and_of_dvd_right hc)
    exact ih (k + 1) (s ^^^ c) (2 * (s &&& c)) hstep

/-- After `r` ripple rounds, the remaining carry word is divisible by `2 ^ r`. -/
theorem carryRippleState_two_pow_dvd (r s c : ℕ) :
    2 ^ r ∣ (carryRippleState r s c).2 := by
  have h := carryRippleState_two_pow_dvd_aux r 0 s c (by simp)
  simpa using h

/-- Monotonicity upper bound: `truncatedCarryStep r x ≤ shortcutStep x` for all `r, x : ℕ`. -/
theorem truncatedCarryStep_le_shortcutStep (r x : ℕ) :
    truncatedCarryStep r x ≤ shortcutStep x := by
  unfold truncatedCarryStep
  by_cases hodd : x % 2 = 1
  · simp only [hodd, ↓reduceIte]
    have hsum := carryRippleState_sum_eq r (x ^^^ (x / 2)) (2 * (x &&& (x / 2)) + 1)
    have hsplit : shortcutStep x = (x ^^^ (x / 2)) + (2 * (x &&& (x / 2)) + 1) := by
      simpa [carryFreeShortcutStep, exactCarry, hodd] using
        shortcutStep_eq_carryFree_add_exactCarry x
    omega
  · simp only [hodd, ↓reduceIte, shortcutStep]
    split_ifs <;> omega

/-- Exact coincidence at `r = 0`: `truncatedCarryStep 0 x = carryFreeShortcutStep x`. -/
theorem truncatedCarryStep_zero (x : ℕ) :
    truncatedCarryStep 0 x = carryFreeShortcutStep x := by
  unfold truncatedCarryStep carryFreeShortcutStep
  rfl

/-- Exact coincidence at `r = 1`: `truncatedCarryStep 1 x = oneBitCarryShortcutStep x`. -/
theorem truncatedCarryStep_one (x : ℕ) :
    truncatedCarryStep 1 x = oneBitCarryShortcutStep x := by
  unfold truncatedCarryStep oneBitCarryShortcutStep
  rfl

/-- Universal finite-depth carry convergence: `T_r(x) = T(x)` once `r ≥ Nat.log 2 x + 2`. -/
theorem truncatedCarryStep_eq_shortcutStep_of_le (x r : ℕ) (hr : Nat.log 2 x + 2 ≤ r) :
    truncatedCarryStep r x = shortcutStep x := by
  unfold truncatedCarryStep
  by_cases hodd : x % 2 = 1
  · simp only [hodd, ↓reduceIte]
    set s₀ := x ^^^ (x / 2)
    set c₀ := 2 * (x &&& (x / 2)) + 1
    have hsum : (carryRippleState r s₀ c₀).1 + (carryRippleState r s₀ c₀).2 = shortcutStep x := by
      rw [carryRippleState_sum_eq]
      simpa [carryFreeShortcutStep, exactCarry, hodd] using
        (shortcutStep_eq_carryFree_add_exactCarry x).symm
    have hx_lt : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by omega) x
    have hsh_lt : shortcutStep x < 2 ^ r := by
      have hx1 : 1 ≤ x := by omega
      have hnot0 : ¬(x % 2 = 0) := by omega
      have hx_pos : shortcutStep x = (3 * x + 1) / 2 := by
        unfold shortcutStep
        simp [hnot0]
      have hpow_le : 2 ^ (Nat.log 2 x + 2) ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
      have hstep_le : shortcutStep x ≤ 2 * x := by
        rw [hx_pos]
        omega
      have htwo_lt : 2 * x < 2 ^ (Nat.log 2 x + 2) := by
        have hx_exp : x < 2 ^ Nat.log 2 x * 2 := by
          simpa [Nat.pow_succ] using hx_lt
        rw [Nat.pow_add]
        omega
      omega
    have hc_lt : (carryRippleState r s₀ c₀).2 < 2 ^ r := by omega
    have hc_dvd : 2 ^ r ∣ (carryRippleState r s₀ c₀).2 := carryRippleState_two_pow_dvd r s₀ c₀
    have hc_zero : (carryRippleState r s₀ c₀).2 = 0 := Nat.eq_zero_of_dvd_of_lt hc_dvd hc_lt
    omega
  · simp only [hodd, ↓reduceIte, shortcutStep]
    split_ifs <;> omega

/-- Principal Declaration `#555`: Joint interpolation and universal finite-horizon convergence
connecting `#552`–`#554` cleanly to full `shortcutStep`. -/
theorem truncatedCarryStep_filtration_convergence :
    (∀ x : ℕ, truncatedCarryStep 0 x = carryFreeShortcutStep x) ∧
    (∀ x : ℕ, truncatedCarryStep 1 x = oneBitCarryShortcutStep x) ∧
    (∀ x r : ℕ, truncatedCarryStep r x ≤ shortcutStep x) ∧
    (∀ x r : ℕ, Nat.log 2 x + 2 ≤ r → truncatedCarryStep r x = shortcutStep x) :=
  ⟨truncatedCarryStep_zero, truncatedCarryStep_one,
   fun x r => truncatedCarryStep_le_shortcutStep r x, truncatedCarryStep_eq_shortcutStep_of_le⟩

/-! ## 3. Sharp `r* = 2` Phase Transition & Exact `4`-Bit Cellular-Automaton Law (`#556`) -/

private lemma testBit_two_mul (n j : ℕ) :
    (2 * n).testBit (j + 1) = n.testBit j := by
  rw [Nat.testBit_succ]
  congr 1
  omega

/-- Exact universal `4`-bit cellular-automaton rule governing interior bits `k ≥ 2` under `T₂`. -/
theorem truncatedCarryStep_two_local_ca (x k : ℕ) (hodd : x % 2 = 1) (hk : 2 ≤ k) :
    (truncatedCarryStep 2 x).testBit k =
      xor (x.testBit (k + 1))
        (xor (x.testBit k && !(x.testBit (k - 1)))
          ((!(x.testBit k) && x.testBit (k - 1)) && x.testBit (k - 2))) := by
  unfold truncatedCarryStep
  simp only [hodd, ↓reduceIte, carryRippleState_succ, carryRippleState_zero]
  set j := k - 2
  have hk_eq : k = j + 2 := by omega
  have hkm1 : k - 1 = j + 1 := by omega
  rw [hkm1, hk_eq]
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_div_two,
    testBit_two_mul, testBit_two_mul_add_one_succ]
  cases x.testBit (j + 3) <;> cases x.testBit (j + 2) <;>
    cases x.testBit (j + 1) <;> cases x.testBit j <;> rfl

/-- Explicit non-trivial period-`4` cycle `[7, 11, 9, 14]` under `T₂`. -/
theorem truncatedCarryStep_two_period4_cycle :
    iterTruncatedCarry 2 4 7 = 7 ∧
    iterTruncatedCarry 2 1 7 = 11 ∧
    iterTruncatedCarry 2 2 7 = 9 ∧
    iterTruncatedCarry 2 3 7 = 14 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Principal Declaration `#556`: Sharp `r* = 2` phase transition combining the universal
`4`-bit local transition law with the exact `7 → 11 → 9 → 14 → 7` non-trivial cycle. -/
theorem truncatedCarryStep_two_sharp_phase_transition :
    (∀ x k : ℕ, x % 2 = 1 → 2 ≤ k →
      (truncatedCarryStep 2 x).testBit k =
        xor (x.testBit (k + 1))
          (xor (x.testBit k && !(x.testBit (k - 1)))
            ((!(x.testBit k) && x.testBit (k - 1)) && x.testBit (k - 2)))) ∧
    (iterTruncatedCarry 2 4 7 = 7 ∧ truncatedCarryStep 2 7 = 11 ∧
      truncatedCarryStep 2 11 = 9 ∧ truncatedCarryStep 2 9 = 14 ∧
      truncatedCarryStep 2 14 = 7) :=
  ⟨truncatedCarryStep_two_local_ca,
   ⟨by decide, by decide, by decide, by decide, by decide⟩⟩

/-! ## 4. Universal Odd-Depth (`r = 3`) Cusp-Crush Theorem (`#557`) -/

private lemma cusp_bit_constraints {k x : ℕ} (hlo : 11 * 2 ^ k ≤ x) (hhi : x < 12 * 2 ^ k) :
    x.testBit k = true ∧
    x.testBit (k + 1) = true ∧
    x.testBit (k + 2) = false ∧
    x.testBit (k + 3) = true ∧
    (∀ j : ℕ, k + 4 ≤ j → x.testBit j = false) := by
  have hpow : 0 < 2 ^ k := by positivity
  have hq : x / 2 ^ k = 11 := by
    have hq_lo : 11 ≤ x / 2 ^ k := (Nat.le_div_iff_mul_le hpow).mpr hlo
    have hq_hi : x / 2 ^ k < 12 := Nat.div_lt_of_lt_mul (by linarith)
    omega
  have hbit : ∀ m : ℕ, x.testBit (m + k) = Nat.testBit 11 m := by
    intro m
    rw [Nat.add_comm m k, ← Nat.testBit_shiftRight, Nat.shiftRight_eq_div_pow, hq]
  have hb0 : x.testBit k = true := by simpa using hbit 0
  have hb1 : x.testBit (k + 1) = true := by
    rw [Nat.add_comm k 1]
    exact (hbit 1).trans (by decide)
  have hb2 : x.testBit (k + 2) = false := by
    rw [Nat.add_comm k 2]
    exact (hbit 2).trans (by decide)
  have hb3 : x.testBit (k + 3) = true := by
    rw [Nat.add_comm k 3]
    exact (hbit 3).trans (by decide)
  refine ⟨hb0, hb1, hb2, hb3, fun j hj => ?_⟩
  have hlt_pow : x < 2 ^ j := by
    have h1 : 12 * 2 ^ k < 16 * 2 ^ k := by omega
    have h16 : 16 * 2 ^ k = 2 ^ (k + 4) := by
      rw [Nat.pow_add]
      norm_num
      ring
    have hj_pow : 2 ^ (k + 4) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
    omega
  exact Nat.testBit_lt_two_pow hlt_pow

/-- Universal `r = 3` boundary-cusp crush: every odd `x ∈ [11 · 2^k, 12 · 2^k)` drops
strictly below `2 ^ (k + 1)` in a single `T₃` step. -/
theorem truncatedCarryStep_three_cusp_crush (k x : ℕ) (hodd : x % 2 = 1)
    (hlo : 11 * 2 ^ k ≤ x) (hhi : x < 12 * 2 ^ k) :
    truncatedCarryStep 3 x < 2 ^ (k + 1) := by
  have hy_lt : truncatedCarryStep 3 x < 2 ^ (k + 5) := by
    have hle := truncatedCarryStep_le_shortcutStep 3 x
    have hx1 : 1 ≤ x := by omega
    have hnot0 : ¬(x % 2 = 0) := by omega
    have hsh : shortcutStep x < 2 * x := by
      unfold shortcutStep
      simp only [hnot0, ↓reduceIte]
      omega
    have hpow5 : 2 * (12 * 2 ^ k) ≤ 2 ^ (k + 5) := by
      rw [Nat.pow_add]
      norm_num
      ring_nf
      omega
    omega
  rcases lt_or_ge k 3 with hk_small | hk3
  · interval_cases k
    · have hx : x = 11 := by omega
      subst hx; decide
    · have hx : x = 23 := by omega
      subst hx; decide
    · have hx : x = 45 ∨ x = 47 := by omega
      rcases hx with rfl | rfl <;> decide
  · obtain ⟨hb0, hb1, hb2, hb3, hbhi⟩ := cusp_bit_constraints hlo hhi
    set m := k - 3
    have hk_eq : k = m + 3 := by omega
    have hm3 : x.testBit (m + 3) = true := by simpa [hk_eq] using hb0
    have hm4 : x.testBit (m + 4) = true := by simpa [hk_eq] using hb1
    have hm5 : x.testBit (m + 5) = false := by simpa [hk_eq] using hb2
    have hm6 : x.testBit (m + 6) = true := by simpa [hk_eq] using hb3
    have hm7 : x.testBit (m + 7) = false := by simpa [hk_eq] using hbhi (m + 7) (by omega)
    have hm8 : x.testBit (m + 8) = false := by simpa [hk_eq] using hbhi (m + 8) (by omega)
    have hm9 : x.testBit (m + 9) = false := by simpa [hk_eq] using hbhi (m + 9) (by omega)
    have hm10 : x.testBit (m + 10) = false := by simpa [hk_eq] using hbhi (m + 10) (by omega)
    set y := truncatedCarryStep 3 x
    have hbit_zero : ∀ j : ℕ, j = m + 4 ∨ j = m + 5 ∨ j = m + 6 ∨ j = m + 7 →
        y.testBit j = false := by
      intro j hj
      dsimp [y, truncatedCarryStep]
      simp only [hodd, ↓reduceIte]
      rcases hj with rfl | rfl | rfl | rfl
      · simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_div_two,
          testBit_two_mul, testBit_two_mul_add_one_succ,
          hm3, hm4, hm5]
        cases x.testBit (m + 2) <;> cases x.testBit (m + 1) <;> rfl
      · simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_div_two,
          testBit_two_mul, testBit_two_mul_add_one_succ,
          hm3, hm4, hm5, hm6]
        cases x.testBit (m + 2) <;> rfl
      · simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_div_two,
          testBit_two_mul, testBit_two_mul_add_one_succ,
          hm3, hm4, hm5, hm6, hm7]
        rfl
      · simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_div_two,
          testBit_two_mul, testBit_two_mul_add_one_succ,
          hm4, hm5, hm6, hm7, hm8]
        rfl
    have h4 : y < 2 ^ (m + 7) :=
      lt_two_pow_of_lt_succ_of_testBit_false (by simpa [hk_eq] using hy_lt)
        (hbit_zero (m + 7) (Or.inr (Or.inr (Or.inr rfl))))
    have h3 : y < 2 ^ (m + 6) :=
      lt_two_pow_of_lt_succ_of_testBit_false h4 (hbit_zero (m + 6) (Or.inr (Or.inr (Or.inl rfl))))
    have h2 : y < 2 ^ (m + 5) :=
      lt_two_pow_of_lt_succ_of_testBit_false h3 (hbit_zero (m + 5) (Or.inr (Or.inl rfl)))
    have h1 : y < 2 ^ (m + 4) :=
      lt_two_pow_of_lt_succ_of_testBit_false h2 (hbit_zero (m + 4) (Or.inl rfl))
    simpa [hk_eq] using h1

/-- Multiplicative contraction corollary: on `[11 · 2^k, 12 · 2^k)`, `11 * T₃(x) < 2 * x`. -/
theorem truncatedCarryStep_three_cusp_mul_drop (k x : ℕ) (hodd : x % 2 = 1)
    (hlo : 11 * 2 ^ k ≤ x) (hhi : x < 12 * 2 ^ k) :
    11 * truncatedCarryStep 3 x < 2 * x := by
  have hlt := truncatedCarryStep_three_cusp_crush k x hodd hlo hhi
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ']
  omega

/-- Principal Declaration `#557`: Universal odd-depth (`r = 3`) `0b1011` boundary-cusp crush,
explaining why `T₃` annihilates spurious cycles from `r* = 2` via a `2^(-4)` truncation sink. -/
theorem truncatedCarryStep_three_universal_cusp_crush :
    (∀ k x : ℕ, x % 2 = 1 → 11 * 2 ^ k ≤ x → x < 12 * 2 ^ k →
      truncatedCarryStep 3 x < 2 ^ (k + 1)) ∧
    (∀ k x : ℕ, x % 2 = 1 → 11 * 2 ^ k ≤ x → x < 12 * 2 ^ k →
      11 * truncatedCarryStep 3 x < 2 * x) :=
  ⟨truncatedCarryStep_three_cusp_crush, truncatedCarryStep_three_cusp_mul_drop⟩

end CollatzAnalytic.CarryRippleFiltrationPhaseCore

/- APAF Bioinformatics | CarryRippleFiltrationPhaseCore.lean | Approved | 2026-12-17 -/
