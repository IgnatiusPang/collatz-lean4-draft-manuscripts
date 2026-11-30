import CollatzLean.EffectiveMeasureHierarchy
import CollatzLean.ExcursionCascade26
import CollatzLean.TwoSwapCycles
import CollatzLean.ChainOfMinimaHercher
import CollatzLean.ExcursionCascade28Cond
import CollatzLean.SieveFloor28
import CollatzLean.ExcursionCascade28Pairs
import CollatzAnalytic.TwoLogMeasure
import CollatzAnalytic.TwoLogMeasureSharp

/-!
# Phase 40E: the cycle results without Rhin's hypothesis

`scaledRhinForm23_unconditional` (Phase 40D) is fed into the Mathlib-free main library. Every
statement here has no hypothesis beyond the ones displayed.
-/

namespace CollatzAnalytic

open CollatzLean

/-- The main library's `ScaledRhinForm23`, proved. -/
theorem scaledRhinForm23_main : CollatzLean.ScaledRhinForm23 (11801 ^ 28) 85 :=
  scaledRhinForm23_unconditional

/-- Sharpened `κ = 14` unconditional Rhin form (`Phase 52`, matching Rhin 1987's exponent). -/
theorem scaledRhinForm23_kappa14_main : CollatzLean.ScaledRhinForm23 (11801 ^ 22890) 14 :=
  scaledRhinForm23_kappa14

/-- `EffectiveLaurent23` holds. -/
theorem effectiveLaurent23_unconditional : EffectiveLaurent23 :=
  scaledRhinForm_implies_laurent (11801 ^ 28) 85 28 (Nat.le_refl _) (by decide)
    scaledRhinForm23_main

/-- **No nontrivial Collatz cycle has a single circuit** (Steiner's theorem). -/
theorem no_nontrivial_one_circuit_cycles : NoNontrivialOneCircuitCycles :=
  laurent_implies_no_nontrivial_one_circuit effectiveLaurent23_unconditional

/-- **No nontrivial Collatz cycle has at most `18` circuits.** -/
theorem no_nontrivial_cycles_le_eighteen_circuits (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hlen : cs.length ≤ 18) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n) : n = 1 ∨ n = 2 ∨ n = 4 :=
  scaledRhinForm_implies_no_nontrivial_le_eighteen_circuits (11801 ^ 28) 85 28 (Nat.le_refl _)
    (by decide) scaledRhinForm23_main cs n hne hlen hn hv hcyc

/-- **No nontrivial Collatz cycle has at most `26` circuits** (Phase 47 two-tier excursion
    staircase + three-tier `Meff_26 = 2,147,483,664` squeeze + `2^27` sieve, unconditional). -/
theorem no_nontrivial_cycles_le_twenty_six_circuits (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hlen : cs.length ≤ 26) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n) : n = 1 ∨ n = 2 ∨ n = 4 :=
  CollatzLean.scaledRhinForm_implies_no_nontrivial_le_twenty_six_circuits (11801 ^ 28) 85 28
    (Nat.le_refl _) (by decide) scaledRhinForm23_main cs n hne hlen hn hv hcyc

/-- **Finiteness for every circuit count `m`:** explicit bounds on any nontrivial cycle. -/
theorem cycle_bounds_for_every_m (cs : List (Nat × Nat)) (x₀ : Nat)
    (hne : cs ≠ []) (hx₀ : 1 ≤ x₀)
    (hv : ValidCircuits cs x₀) (hcyc : iterShortcut (totalStepsCircuits cs) x₀ = x₀)
    (hnontriv : ¬ (x₀ = 1 ∨ x₀ = 2 ∨ x₀ = 4)) :
    totalOddCircuits cs < 2 ^ (2 * cs.length + 32) ∧
    totalStepsCircuits cs < cs.length + 2 * 2 ^ (2 * cs.length + 32) ∧
    x₀ < 2 ^ (2 ^ cs.length * (2 * cs.length + 33 + 30 * (2 * cs.length + 33) ^ 2)) :=
  laurent_implies_finiteness_for_every_m effectiveLaurent23_unconditional cs x₀ hne hx₀ hv hcyc
    hnontriv

/-- **Unconditional Result A (Phase 49):**
    No nontrivial shortcut cycle (`x ∉ {1, 2}`) of any period `S ≥ 1` and any balance profile
    can have a cyclic shift differing by two disjoint adjacent transpositions `10 <-> 01`. -/
theorem no_nontrivial_two_swap_cycles (S x r : ℕ)
    (hS : 1 ≤ S) (hx : 1 ≤ x) (hcyc : CollatzLean.iterShortcut S x = x)
    (hswap : CollatzLean.CircularTwoSwap (CollatzLean.parityVec S x)
      (CollatzLean.rotateWordLeft r (CollatzLean.parityVec S x))) :
    x = 1 ∨ x = 2 :=
  CollatzLean.scaledRhinForm_implies_no_two_swap_cycles (Nat.le_refl _) (by decide : 85 ≤ 85)
    scaledRhinForm23_main S x r hS hx hcyc hswap

/-- **Unconditional Quasi-Balanced `k`-Swap Exponential Bound (Phase 49):** -/
theorem quasi_balanced_k_swap_cycle_exp_bound (S x r k D₀ : ℕ)
    (hS : 1 ≤ S) (hx : 1 ≤ x) (hk : 1 ≤ k)
    (hcyc : CollatzLean.iterShortcut S x = x)
    (hnontriv : ¬ (x = 1 ∨ x = 2))
    (hdisc : CollatzLean.HasWordDiscrepancy D₀ (CollatzLean.parityVec S x))
    (hswap : CollatzLean.CircularKSwapBlocks k (CollatzLean.parityVec S x)
      (CollatzLean.rotateWordLeft r (CollatzLean.parityVec S x))) :
    2 * k ≤ S ∧
    2 ^ ((S + k - 1) / k) ≤ k * 3 ^ D₀ * (11801 ^ 28 * S ^ 85 + 1) ∧
    2 ^ (S / k) ≤ k * 3 ^ D₀ * (11801 ^ 28 * S ^ 85 + 1) :=
  CollatzLean.scaledRhinForm_quasi_balanced_k_swap_bound scaledRhinForm23_main S x r k D₀
    hS hx hk hcyc hnontriv hdisc hswap

/-- **Unconditional Result B (Phase 49):**
    No nontrivial shortcut cycle of circular discrepancy `≤ D₀` admits a circular `k`-swap shift
    whenever `86 * bitLen S + 2 * D₀ + 393 ≤ S / k`. -/
theorem no_nontrivial_quasi_balanced_k_swap_cycles (S x r k D₀ : ℕ)
    (hS : 1 ≤ S) (hx : 1 ≤ x) (hk : 1 ≤ k)
    (hcyc : CollatzLean.iterShortcut S x = x)
    (hdisc : CollatzLean.HasWordDiscrepancy D₀ (CollatzLean.parityVec S x))
    (hswap : CollatzLean.CircularKSwapBlocks k (CollatzLean.parityVec S x)
      (CollatzLean.rotateWordLeft r (CollatzLean.parityVec S x)))
    (hgap : 86 * CollatzLean.bitLen S + 2 * D₀ + 393 ≤ S / k) :
    x = 1 ∨ x = 2 :=
  CollatzLean.scaledRhinForm_implies_no_quasi_balanced_k_swap_cycles (Nat.le_refl _)
    (by decide : 85 ≤ 85) scaledRhinForm23_main S x r k D₀ hS hx hk hcyc hdisc hswap hgap

/-- **Simons–de Weger (`m ≤ 68` under `SieveFloor (2 ^ 68)`, Phase 51B):**
    `EffectiveLaurent23` is discharged unconditionally via `effectiveLaurent23_unconditional`. -/
theorem sieve2_68_no_nontrivial_cycles_le_68
    (hfloor : CollatzLean.SieveFloor (2 ^ 68))
    (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hlen : cs.length ≤ 68) (hn : 1 ≤ n) (hv : CollatzLean.ValidCircuits cs n)
    (hcyc : CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits cs) n = n) :
    n = 1 ∨ n = 2 ∨ n = 4 :=
  CollatzLean.sieve2_68_laurent_no_nontrivial_cycles_le_68
    hfloor effectiveLaurent23_unconditional cs n hne hlen hn hv hcyc

/-- **Hercher (`m ≤ 92` under `SieveFloor (2 ^ 68)`, Phase 51B):**
    `EffectiveLaurent23` is discharged unconditionally via `effectiveLaurent23_unconditional`. -/
theorem sieve2_68_no_nontrivial_cycles_le_92
    (hfloor : CollatzLean.SieveFloor (2 ^ 68))
    (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hlen : cs.length ≤ 92) (hn : 1 ≤ n) (hv : CollatzLean.ValidCircuits cs n)
    (hcyc : CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits cs) n = n) :
    n = 1 ∨ n = 2 ∨ n = 4 :=
  CollatzLean.sieve2_68_laurent_no_nontrivial_cycles_le_92
    hfloor effectiveLaurent23_unconditional cs n hne hlen hn hv hcyc

/-- **Hercher (`m ≤ 91` under `SieveFloor (2 ^ 68)`, Phase 51B):**
    `EffectiveLaurent23` is discharged unconditionally via `effectiveLaurent23_unconditional`. -/
theorem sieve2_68_no_nontrivial_cycles_le_91
    (hfloor : CollatzLean.SieveFloor (2 ^ 68))
    (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hlen : cs.length ≤ 91) (hn : 1 ≤ n) (hv : CollatzLean.ValidCircuits cs n)
    (hcyc : CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits cs) n = n) :
    n = 1 ∨ n = 2 ∨ n = 4 :=
  CollatzLean.sieve2_68_laurent_no_nontrivial_cycles_le_91
    hfloor effectiveLaurent23_unconditional cs n hne hlen hn hv hcyc

/-- **Barina–Hercher (`m ≤ 95` under `SieveFloor (2 ^ 71)`, Phase 51B):**
    `EffectiveLaurent23` is discharged unconditionally via `effectiveLaurent23_unconditional`. -/
theorem sieve2_71_no_nontrivial_cycles_le_95
    (hfloor : CollatzLean.SieveFloor (2 ^ 71))
    (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hlen : cs.length ≤ 95) (hn : 1 ≤ n) (hv : CollatzLean.ValidCircuits cs n)
    (hcyc : CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits cs) n = n) :
    n = 1 ∨ n = 2 ∨ n = 4 :=
  CollatzLean.sieve2_71_laurent_no_nontrivial_cycles_le_95
    hfloor effectiveLaurent23_unconditional cs n hne hlen hn hv hcyc

/-- **Two-Tier `AllPairs` Hercher (`m ≤ 101` under `SieveFloor (2 ^ 71)` + `AllPairsListValid pairs101`, Phase 51B):** -/
theorem sieve2_71_allPairs101_no_nontrivial_cycles_le_101
    (hfloor : CollatzLean.SieveFloor (2 ^ 71))
    (hpairs : CollatzLean.AllPairsListValid CollatzLean.pairs101)
    (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hlen : cs.length ≤ 101) (hn : 1 ≤ n) (hv : CollatzLean.ValidCircuits cs n)
    (hcyc : CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits cs) n = n) :
    n = 1 ∨ n = 2 ∨ n = 4 :=
  CollatzLean.sieve2_71_allPairs101_laurent_no_nontrivial_cycles_le_101
    hfloor effectiveLaurent23_unconditional hpairs cs n hne hlen hn hv hcyc

/-- **Two-Tier `AllPairs` Hercher (`m ≤ 111` under `SieveFloor (2 ^ 71)` + `AllPairsListValid pairs111`, Phase 51B):** -/
theorem sieve2_71_allPairs111_no_nontrivial_cycles_le_111
    (hfloor : CollatzLean.SieveFloor (2 ^ 71))
    (hpairs : CollatzLean.AllPairsListValid CollatzLean.pairs111)
    (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hlen : cs.length ≤ 111) (hn : 1 ≤ n) (hv : CollatzLean.ValidCircuits cs n)
    (hcyc : CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits cs) n = n) :
    n = 1 ∨ n = 2 ∨ n = 4 :=
  CollatzLean.sieve2_71_allPairs111_laurent_no_nontrivial_cycles_le_111
    hfloor effectiveLaurent23_unconditional hpairs cs n hne hlen hn hv hcyc

/-- **Parametric one-bit-ahead closure (`m ≤ 29` under `SieveFloor (2 ^ 28)`, Phase 64):**
    the Rhin hypothesis is discharged unconditionally via `scaledRhinForm23_main`
    (`K = 11801^28`, `κ = 85`). The kernel-verified sieve floor is `2^27` (ceiling `m = 26`); one
    more verified bit of sieve closes `m ≤ 29`. -/
theorem sieve2_28_no_nontrivial_cycles_le_29
    (hfloor : CollatzLean.SieveFloor (2 ^ 28))
    (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hlen : cs.length ≤ 29) (hn : 1 ≤ n) (hv : CollatzLean.ValidCircuits cs n)
    (hcyc : CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits cs) n = n) :
    n = 1 ∨ n = 2 ∨ n = 4 :=
  CollatzLean.sieve2_28_scaledRhinForm_no_nontrivial_cycles_le_29 hfloor (11801 ^ 28) 85 28
    (Nat.le_refl _) (by decide) scaledRhinForm23_main cs n hne hlen hn hv hcyc

/-- **`m ≤ 28` under `SieveFloor (2 ^ 28)` (Phase 64 Milestone 5 target statement).** -/
theorem sieve2_28_no_nontrivial_cycles_le_28
    (hfloor : CollatzLean.SieveFloor (2 ^ 28))
    (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hlen : cs.length ≤ 28) (hn : 1 ≤ n) (hv : CollatzLean.ValidCircuits cs n)
    (hcyc : CollatzLean.iterShortcut (CollatzLean.totalStepsCircuits cs) n = n) :
    n = 1 ∨ n = 2 ∨ n = 4 :=
  sieve2_28_no_nontrivial_cycles_le_29 hfloor cs n hne (by omega) hn hv hcyc

/-- **No nontrivial Collatz cycle has at most `29` circuits** (Phase 65: kernel-verified `2^28`
    sieve floor `sieveFloor_two_pow_28` + the `2^28` excursion cascade + `scaledRhinForm23_main`).
    No hypothesis beyond the ones displayed; supersedes the `m ≤ 26` record. -/
theorem no_nontrivial_cycles_le_twenty_nine_circuits (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hlen : cs.length ≤ 29) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n) : n = 1 ∨ n = 2 ∨ n = 4 :=
  sieve2_28_no_nontrivial_cycles_le_29 CollatzLean.sieveFloor_two_pow_28 cs n hne hlen hn hv hcyc

/-- **No nontrivial Collatz cycle has at most `34` circuits** (Phase 66: kernel-verified `2^28`
    sieve floor + the two-rise `AllPairs` chain cascade `ExcursionCascade28Pairs` starting at
    `allPairs39 : AllPairs 39 45` + `scaledRhinForm23_main`). No hypothesis beyond the ones
    displayed; supersedes the `m ≤ 29` record. -/
theorem no_nontrivial_cycles_le_thirty_four_circuits (cs : List (Nat × Nat)) (n : Nat)
    (hne : cs ≠ []) (hlen : cs.length ≤ 34) (hn : 1 ≤ n) (hv : ValidCircuits cs n)
    (hcyc : iterShortcut (totalStepsCircuits cs) n = n) : n = 1 ∨ n = 2 ∨ n = 4 :=
  CollatzLean.sieve2_28_pairs_scaledRhinForm_no_nontrivial_cycles_le_34
    CollatzLean.sieveFloor_two_pow_28 (11801 ^ 28) 85 28 (Nat.le_refl _) (by decide)
    scaledRhinForm23_main cs n hne hlen hn hv hcyc

end CollatzAnalytic
