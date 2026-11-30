import CollatzLean.SuperConvergentOctillion

/-!
# Phase 35F: How Weak a Two-Logarithm Bound Suffices

`EffectiveLaurent23` asks for `|2^S - 3^A| ≥ 3^A / 2^(30 * bitLen(A)^2)`, a quasi-polynomial
loss. This module shows that it follows from **any** polynomial loss `A^κ` with `κ ≤ 420`:

1. `EffectivePoly23 κ`: `3^A ≤ (2^S - 3^A) * A^κ` for all `A ≥ 11801` with `3^A < 2^S`.
2. `effectivePoly23_implies_laurent`: `EffectivePoly23 κ → EffectiveLaurent23` whenever `κ ≤ 420`.
3. `EffectiveRhinForm23`: `3^A ≤ (2^S - 3^A) * S^14`. This is the integer consequence of Rhin's
   bound `|u₀ + u₁ log 2 + u₂ log 3| ≥ H^(-13.3)` with `H = max(|u₁|, |u₂|) = S ≥ 2`
   (as quoted in the Collatz-cycle literature; see `references.md`), using `S^13.3 ≤ S^14`
   and `2^S - 3^A ≥ 3^A * (S log 2 - A log 3)`.
4. `rhinForm_implies_poly17`, `rhinForm_implies_laurent`: that shape gives `EffectivePoly23 17`,
   hence `EffectiveLaurent23`.
5. `rhinForm_implies_finiteness_for_every_m`: so every Laurent-conditional circuit theorem already
   follows from a bound of Rhin's shape, with no appeal to the exponent-`10` `EffectiveBaker23`.

6. `rhinForm_implies_no_nontrivial_le_eighteen_circuits`: the Rhin-form hypothesis alone excludes
   nontrivial cycles with at most `18` circuits.

None of the three hypotheses is proved here. The point is the target for a future analytic proof:
an effective irrationality measure for `log 3 / log 2` with *any* exponent up to `420` is enough.
-/

namespace CollatzLean

/-- Polynomial-loss two-logarithm hypothesis with exponent `κ`. -/
def EffectivePoly23 (κ : Nat) : Prop :=
  ∀ A S : Nat, 11801 ≤ A → 3 ^ A < 2 ^ S → 3 ^ A ≤ (2 ^ S - 3 ^ A) * A ^ κ

/-- Integer form of Rhin's bound: exponent `14` (rounding `13.3` up) in the larger exponent `S`. -/
def EffectiveRhinForm23 : Prop :=
  ∀ A S : Nat, 11801 ≤ A → 3 ^ A < 2 ^ S → 3 ^ A ≤ (2 ^ S - 3 ^ A) * S ^ 14

theorem effectivePoly23_mono {κ κ' : Nat} (h : κ ≤ κ') (hp : EffectivePoly23 κ) :
    EffectivePoly23 κ' := by
  intro A S hA hlt
  have h1 := hp A S hA hlt
  have h2 : A ^ κ ≤ A ^ κ' := Nat.pow_le_pow_right (by omega) h
  exact Nat.le_trans h1 (Nat.mul_le_mul_left _ h2)

theorem bitLen_ge_fourteen (A : Nat) (hA : 11801 ≤ A) : 14 ≤ bitLen A := by
  apply Classical.byContradiction
  intro hlt
  have h1 := lt_two_pow_bitLen A
  have h2 : 2 ^ bitLen A ≤ 2 ^ 13 := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 ^ 13 = 8192 := by decide
  omega

/-- **Any polynomial loss up to exponent `420` implies the Laurent hypothesis.** -/
theorem effectivePoly23_implies_laurent (κ : Nat) (hκ : κ ≤ 420) (hp : EffectivePoly23 κ) :
    EffectiveLaurent23 := by
  intro A S hA hlt
  have h1 := hp A S hA hlt
  have hb := bitLen_ge_fourteen A hA
  have hA2 : A ≤ 2 ^ bitLen A := Nat.le_of_lt (lt_two_pow_bitLen A)
  have h2 : A ^ κ ≤ (2 ^ bitLen A) ^ κ := Nat.pow_le_pow_left hA2 κ
  rw [← Nat.pow_mul] at h2
  have h3 : bitLen A * κ ≤ 30 * (bitLen A) ^ 2 := by
    have e : 30 * (bitLen A) ^ 2 = bitLen A * (30 * bitLen A) := by
      rw [Nat.pow_two]; grind
    rw [e]
    exact Nat.mul_le_mul_left _ (by omega)
  have h4 : 2 ^ (bitLen A * κ) ≤ 2 ^ (30 * (bitLen A) ^ 2) :=
    Nat.pow_le_pow_right (by omega) h3
  exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (Nat.le_trans h2 h4))

/-- **A Rhin-shaped bound implies polynomial loss with exponent `17` in `A`.** -/
theorem rhinForm_implies_poly17 (hr : EffectiveRhinForm23) : EffectivePoly23 17 := by
  intro A S hA hlt
  have hApos : 1 ≤ A ^ 17 := Nat.pow_pos (by omega)
  rcases Nat.lt_or_ge (2 ^ S) (2 * 3 ^ A) with hsmall | hbig
  · have h1 := hr A S hA hlt
    have h34 : 3 ^ A ≤ 4 ^ A := Nat.pow_le_pow_left (by omega) A
    have h4 : (4 : Nat) ^ A = 2 ^ (2 * A) := by
      rw [Nat.pow_mul]
    have hS : S ≤ 2 * A := by
      have h5 : 2 ^ S < 2 ^ (2 * A + 1) := by rw [Nat.pow_succ]; omega
      have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h5
      omega
    have h6 : S ^ 14 ≤ (2 * A) ^ 14 := Nat.pow_le_pow_left hS 14
    rw [Nat.mul_pow] at h6
    have h7 : (26 : Nat) ^ 3 ≤ A ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h8 : 2 ^ 14 ≤ A ^ 3 := Nat.le_trans (by decide) h7
    have h9 : S ^ 14 ≤ A ^ 17 := by
      calc S ^ 14 ≤ 2 ^ 14 * A ^ 14 := h6
        _ ≤ A ^ 3 * A ^ 14 := Nat.mul_le_mul_right _ h8
        _ = A ^ 17 := by rw [← Nat.pow_add]
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ h9)
  · have h1 : 3 ^ A ≤ 2 ^ S - 3 ^ A := by omega
    have h2 := Nat.mul_le_mul h1 hApos
    omega

theorem rhinForm_implies_laurent (hr : EffectiveRhinForm23) : EffectiveLaurent23 :=
  effectivePoly23_implies_laurent 17 (by omega) (rhinForm_implies_poly17 hr)

/-- A Rhin-shaped bound excludes nontrivial `1`-circuit cycles (Steiner's theorem). -/
theorem rhinForm_implies_no_nontrivial_one_circuit (hr : EffectiveRhinForm23) :
    NoNontrivialOneCircuitCycles :=
  laurent_implies_no_nontrivial_one_circuit (rhinForm_implies_laurent hr)

/-- A Rhin-shaped bound gives finiteness of `m`-circuit cycles for every `m`. -/
theorem rhinForm_implies_finiteness_for_every_m (hr : EffectiveRhinForm23)
    (cs : List (Nat × Nat)) (x₀ : Nat)
    (hne : cs ≠ []) (hx₀ : 1 ≤ x₀)
    (hv : ValidCircuits cs x₀) (hcyc : iterShortcut (totalStepsCircuits cs) x₀ = x₀)
    (hnontriv : ¬ (x₀ = 1 ∨ x₀ = 2 ∨ x₀ = 4)) :
    totalOddCircuits cs < 2 ^ (2 * cs.length + 32) :=
  (laurent_implies_finiteness_for_every_m (rhinForm_implies_laurent hr)
    cs x₀ hne hx₀ hv hcyc hnontriv).1

/-- **Simons–de Weger style exclusion from the Rhin form alone.** Assuming only the integer form
    of Rhin's bound, no nontrivial cycle has `18` or fewer circuits. -/
theorem rhinForm_implies_no_nontrivial_le_eighteen_circuits (hr : EffectiveRhinForm23) :
    ∀ (cs : List (Nat × Nat)) (n : Nat),
      cs ≠ [] → cs.length ≤ 18 → 1 ≤ n → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → n = 1 ∨ n = 2 ∨ n = 4 :=
  laurent_implies_no_nontrivial_le_eighteen_circuits (rhinForm_implies_laurent hr)

/-- Rhin-shaped bound with an explicit constant `K` and exponent `κ` (Phase 38). This is the
    integer statement produced by the Padé criterion in `CollatzAnalytic/PadeCriterion.lean`. -/
def ScaledRhinForm23 (K κ : Nat) : Prop :=
  ∀ A S : Nat, 11801 ≤ A → 3 ^ A < 2 ^ S → 3 ^ A ≤ (2 ^ S - 3 ^ A) * (K * S ^ κ)

/-- A scaled Rhin form with `K ≤ 11801 ^ j` gives polynomial loss with exponent `2 κ + j`. -/
theorem scaledRhinForm_implies_poly (K κ j : Nat) (hK : K ≤ 11801 ^ j)
    (hs : ScaledRhinForm23 K κ) : EffectivePoly23 (2 * κ + j) := by
  intro A S hA hlt
  have hApos : 1 ≤ A ^ (2 * κ + j) := Nat.pow_pos (by omega)
  rcases Nat.lt_or_ge (2 ^ S) (2 * 3 ^ A) with hsmall | hbig
  · have h1 := hs A S hA hlt
    have h34 : 3 ^ A ≤ 4 ^ A := Nat.pow_le_pow_left (by omega) A
    have h4 : (4 : Nat) ^ A = 2 ^ (2 * A) := by
      rw [Nat.pow_mul]
    have hS : S ≤ 2 * A := by
      have h5 : 2 ^ S < 2 ^ (2 * A + 1) := by rw [Nat.pow_succ]; omega
      have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h5
      omega
    have h2A : 2 * A ≤ A * A := Nat.mul_le_mul_right A (by omega)
    have h6 : S ^ κ ≤ (A * A) ^ κ := Nat.pow_le_pow_left (Nat.le_trans hS h2A) κ
    have h8 : (A * A) ^ κ = A ^ (2 * κ) := by
      rw [← Nat.pow_two, ← Nat.pow_mul]
    have h9 : K ≤ A ^ j := Nat.le_trans hK (Nat.pow_le_pow_left hA j)
    have h10 : K * S ^ κ ≤ A ^ (2 * κ + j) := by
      calc K * S ^ κ ≤ A ^ j * A ^ (2 * κ) := Nat.mul_le_mul h9 (h8 ▸ h6)
        _ = A ^ (2 * κ + j) := by rw [← Nat.pow_add, Nat.add_comm]
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ h10)
  · have h1 : 3 ^ A ≤ 2 ^ S - 3 ^ A := by omega
    have h2 := Nat.mul_le_mul h1 hApos
    omega

/-- **Scaled Rhin form implies the Laurent hypothesis** when `2 κ + j ≤ 420`. -/
theorem scaledRhinForm_implies_laurent (K κ j : Nat) (hK : K ≤ 11801 ^ j)
    (hκ : 2 * κ + j ≤ 420) (hs : ScaledRhinForm23 K κ) : EffectiveLaurent23 :=
  effectivePoly23_implies_laurent (2 * κ + j) hκ (scaledRhinForm_implies_poly K κ j hK hs)

/-- Scaled Rhin form excludes nontrivial cycles with at most `18` circuits. -/
theorem scaledRhinForm_implies_no_nontrivial_le_eighteen_circuits (K κ j : Nat)
    (hK : K ≤ 11801 ^ j) (hκ : 2 * κ + j ≤ 420) (hs : ScaledRhinForm23 K κ) :
    ∀ (cs : List (Nat × Nat)) (n : Nat),
      cs ≠ [] → cs.length ≤ 18 → 1 ≤ n → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → n = 1 ∨ n = 2 ∨ n = 4 :=
  laurent_implies_no_nontrivial_le_eighteen_circuits
    (scaledRhinForm_implies_laurent K κ j hK hκ hs)

end CollatzLean
