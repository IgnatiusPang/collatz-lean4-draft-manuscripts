import CollatzLean.StreamSieve268MF
import CollatzLean.ExcursionCascade28Cond

namespace CollatzLean

/-!
# Phase 65: kernel sieve floor 2^28 and unconditional m ≤ 29 circuit closure (sieve side)

`StreamSieve268MA` … `StreamSieve268MF` kernel-verify (pure kernel `rfl` shards) that
every `1 ≤ n ≤ 2^28 = 268,435,456` reaches `1`. This discharges the `SieveFloor (2 ^ 28)`
hypothesis of `ExcursionCascade28Cond`:

1. **`sieveFloor_two_pow_28 : SieveFloor (2 ^ 28)`.**
2. **`laurent_implies_no_nontrivial_le_twenty_nine_circuits`** and
   **`scaledRhinForm_implies_no_nontrivial_le_twenty_nine_circuits`:** the `m ≤ 29` circuit
   closures of `ExcursionCascade28Cond` with the sieve-floor hypothesis removed.

Scope: "unconditional" refers to the sieve floor only. Both corollaries still assume their
transcendence-side hypothesis (`EffectiveLaurent23`, resp. `ScaledRhinForm23 K κ`), exactly as in
`ExcursionCascade28Cond`; nothing here proves either of those.
-/

/-- The kernel-verified sieve floor at `2^28 = 268,435,456`. -/
theorem sieveFloor_two_pow_28 : SieveFloor (2 ^ 28) := by
  intro n hn1 hn_le
  have h228 : (2 : Nat) ^ 28 = 268435456 := rfl
  exact collatz_verified_up_to_268435456 n hn1 (by omega)

/-- `m ≤ 29` circuit closure under `EffectiveLaurent23` alone (sieve floor `2^28` discharged). -/
theorem laurent_implies_no_nontrivial_le_twenty_nine_circuits (hlaurent : EffectiveLaurent23) :
    ∀ (cs : List (Nat × Nat)) (n : Nat),
      cs ≠ [] → cs.length ≤ 29 → 1 ≤ n → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → n = 1 ∨ n = 2 ∨ n = 4 :=
  sieve2_28_laurent_no_nontrivial_cycles_le_29 sieveFloor_two_pow_28 hlaurent

/-- `m ≤ 29` circuit closure under `ScaledRhinForm23 K κ` alone (sieve floor `2^28` discharged). -/
theorem scaledRhinForm_implies_no_nontrivial_le_twenty_nine_circuits
    (K κ j : Nat) (hK : K ≤ 11801 ^ j) (hκ : 2 * κ + j ≤ 420) (hs : ScaledRhinForm23 K κ) :
    ∀ (cs : List (Nat × Nat)) (n : Nat),
      cs ≠ [] → cs.length ≤ 29 → 1 ≤ n → ValidCircuits cs n →
      iterShortcut (totalStepsCircuits cs) n = n → n = 1 ∨ n = 2 ∨ n = 4 :=
  sieve2_28_scaledRhinForm_no_nontrivial_cycles_le_29 sieveFloor_two_pow_28 K κ j hK hκ hs

/-! ### Non-vacuity

The sieve floor is inhabited strictly above the previous `2^27` level, and the cycle-side
hypotheses of the closures are jointly satisfiable (the trivial cycle `n = 1`, circuit `[(1, 1)]`). -/
example : ∃ n, 134217728 < n ∧ n ≤ 2 ^ 28 ∧ CollatzReachesOne n :=
  ⟨200000001, by decide, by decide, sieveFloor_two_pow_28 200000001 (by decide) (by decide)⟩

example :
    ∃ (cs : List (Nat × Nat)) (n : Nat),
      cs ≠ [] ∧ cs.length ≤ 29 ∧ 1 ≤ n ∧ ValidCircuits cs n ∧
        iterShortcut (totalStepsCircuits cs) n = n ∧ (n = 1 ∨ n = 2 ∨ n = 4) :=
  ⟨[(1, 1)], 1, by decide, by decide, by decide,
    by simp [ValidCircuits, AllOddSteps, AllEvenSteps, iterShortcut, shortcutStep],
    by simp [totalStepsCircuits, iterShortcut, shortcutStep], Or.inl rfl⟩

end CollatzLean
