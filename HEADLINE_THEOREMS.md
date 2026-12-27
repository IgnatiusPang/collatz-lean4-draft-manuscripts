# Headline Theorems

This file collects 10 curated flagship statements for external reviewers inspecting `collatz-lean4-draft-manuscripts` (release `v1.80.0`, `1,015 = 710 SB + 305 PT` kernel-checked Lean `v4.36.0` declarations). Every Lean signature below is copied verbatim from the Mathlib-only comparator contract [Challenge.lean](file:///Users/ignatiuspang/Workings/2026/collatz-lean4-draft-manuscripts/stern-brocot-delta2-cycles/lean4/Challenge.lean) (and verified identical up to whitespace in [Solution.lean](file:///Users/ignatiuspang/Workings/2026/collatz-lean4-draft-manuscripts/stern-brocot-delta2-cycles/lean4/Solution.lean)), except items 2 and 10, which are copied from their `PostTaoBridge` and `CollatzAnalytic` source modules. All 10 declarations depend only on `[propext, Quot.sound, Classical.choice]`, with zero `sorryAx` and zero `Lean.ofReduceBool`. The repository does **not** prove the Collatz conjecture (`collatz_conjecture_closed = false`).

| # | Name | Status | Comparator Coverage |
| :- | :- | :- | :- |
| 1 | `tao_remark_1_16_unconditional_natural_density_one` | Unconditional | Challenge Theorem 5 |
| 2 | `odd_c_tao_remark_1_16_unconditional` | Unconditional | Not in comparator contract |
| 3 | `unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop` | Unconditional | Challenge Theorem 4 |
| 4 | `shortcut_cycle_kappa9_polynomial_min_bound` | Unconditional | Challenge Theorem 6 |
| 5 | `nonperiodic_shortcut_orbit_nineteen_twentieths_summable` | Unconditional | Challenge Theorem 2 |
| 6 | `adjacent_swap_christoffel_effective_finiteness` | Unconditional | Challenge Theorem 3 |
| 7 | `christoffel_closed_form_monomial_mod_cycle_den` | Unconditional | Challenge Theorem 1 |
| 8 | `unconditional_zero_axiom_blockcount_wu_floor_exclusion` | Unconditional | Challenge Theorem 10 |
| 9 | `shortcut_no_cycles_implies_textbook_collatz_no_nontrivial_cycles` | Reduction | Challenge Theorem 7 |
| 10 | `fekete_floor_one_iff_eventually_subexp_min_stat` | Equivalence | Not in comparator contract |

## 1. Natural Density One for the Textbook Map

**Status:** Unconditional. **Comparator:** Challenge Theorem 5. **Lean source:** [`tao_remark_1_16_unconditional_natural_density_one`](file:///Users/ignatiuspang/Workings/2026/collatz-lean4-draft-manuscripts/stern-brocot-delta2-cycles/lean4/Challenge.lean#L89).

For every function `f : ℕ → ℝ` tending to infinity, the proportion of integers `n` in `{1, ..., N}` whose textbook `3n + 1` orbit visits a value strictly below `f n` tends to `1` as `N → ∞` (natural density, upgrading the logarithmic-density statement of `tao2019` Remark 1.16).

```lean
theorem tao_remark_1_16_unconditional_natural_density_one (f : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    let collatz : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else 3 * n + 1
    Filter.Tendsto
      (fun N : ℕ =>
        (({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ k : ℕ, ((collatz^[k] n : ℕ) : ℝ) < f n}).ncard : ℝ) /
          (N : ℝ))
      Filter.atTop (nhds 1)
```

## 2. Natural Density One for Odd `c` with `3 ∤ c`

**Status:** Unconditional. **Comparator:** Not in comparator contract. **Lean source:** [`odd_c_tao_remark_1_16_unconditional`](file:///Users/ignatiuspang/Workings/2026/collatz-lean4-draft-manuscripts/post-tao-density-bridge/lean4/PostTaoBridge/OddCTwistedProposition117Core.lean#L235).

For every odd natural number `c` not divisible by `3` and every diverging `f : ℕ → ℝ`, the `3n + c` orbit minimum `collatzOrbitAbsMinC (c : ℤ) n` lies strictly below `f n` on a set of natural density `1`. Because the full theorem bundles six conjuncts (including Green-transfer bounds and `3x + 5` trap-cycle compatibility), only the binder line and the `HasNatDensityOne` conjunct are excerpted below.

```lean
-- Excerpt: binder line and natural-density-one conjunct of the 6-conjunct statement.
theorem odd_c_tao_remark_1_16_unconditional {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    ...
    (∀ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop Filter.atTop →
      HasDyadicShellDecay (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) ∧
      HasNaturalDensityZero (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) ∧
      HasNatDensityOne (fun n => (collatzOrbitAbsMinC (c : ℤ) n : ℝ) < f n))
```

## 3. Greatest Prime Factor Growth of `2^S - 3^A`

**Status:** Unconditional. **Comparator:** Challenge Theorem 4. **Lean source:** [`unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop`](file:///Users/ignatiuspang/Workings/2026/collatz-lean4-draft-manuscripts/stern-brocot-delta2-cycles/lean4/Challenge.lean#L82).

For every threshold `B`, there exists `S₀` such that whenever `S ≥ S₀`, `A ≥ 1`, and `3^A < 2^S`, the integer `2^S - 3^A` has a prime divisor strictly larger than `B`. The threshold `S₀` is existential rather than explicit.

```lean
theorem unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop :
    ∀ B : ℕ, ∃ S₀ : ℕ, ∀ S A : ℕ, S₀ ≤ S → 1 ≤ A → 3 ^ A < 2 ^ S →
      ∃ q : ℕ, q.Prime ∧ B < q ∧ q ∣ (2 ^ S - 3 ^ A)
```

## 4. Polynomial Cycle-Minimum Bound (`S^10`)

**Status:** Unconditional. **Comparator:** Challenge Theorem 6. **Lean source:** [`shortcut_cycle_kappa9_polynomial_min_bound`](file:///Users/ignatiuspang/Workings/2026/collatz-lean4-draft-manuscripts/stern-brocot-delta2-cycles/lean4/Challenge.lean#L101).

There exists a positive constant `C₉` such that every positive periodic orbit of the shortcut map of period `S ≥ 1` has minimum element `x_min ≤ (C₉ / 3) * S ^ 10`. The constant `C₉` is existential and **not** explicit in this statement.

```lean
theorem shortcut_cycle_kappa9_polynomial_min_bound :
    let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
    ∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ S x_min : ℕ, 1 ≤ S → 1 ≤ x_min →
        shortcut^[S] x_min = x_min →
        (∀ t : ℕ, x_min ≤ shortcut^[t] x_min) →
        (x_min : ℝ) ≤ (C₉ / 3) * (S : ℝ) ^ (10 : ℝ)
```

## 5. Uniform `(19 / 20)`-Power Summability on Non-Periodic Orbits

**Status:** Unconditional. **Comparator:** Challenge Theorem 2. **Lean source:** [`nonperiodic_shortcut_orbit_nineteen_twentieths_summable`](file:///Users/ignatiuspang/Workings/2026/collatz-lean4-draft-manuscripts/stern-brocot-delta2-cycles/lean4/Challenge.lean#L56).

There exists a single positive constant `C` such that for every `x₀ ≥ 1` whose shortcut orbit is injective (non-periodic), the series `∑ 1 / (shortcut^[n] x₀)^(19/20)` converges and every finite partial sum is bounded above by `C`.

```lean
theorem nonperiodic_shortcut_orbit_nineteen_twentieths_summable :
    let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
    ∃ C : ℝ, 0 < C ∧
      ∀ {x₀ : ℕ}, 1 ≤ x₀ → Function.Injective (fun n : ℕ => shortcut^[n] x₀) →
        Summable (fun n : ℕ => (1 : ℝ) / (shortcut^[n] x₀ : ℝ) ^ (19 / 20 : ℝ)) ∧
        ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 : ℝ) / (shortcut^[n] x₀ : ℝ) ^ (19 / 20 : ℝ) ≤ C
```

## 6. Effective Finiteness of Adjacent-Swap Christoffel Cycles

**Status:** Unconditional. **Comparator:** Challenge Theorem 3. **Lean source:** [`adjacent_swap_christoffel_effective_finiteness`](file:///Users/ignatiuspang/Workings/2026/collatz-lean4-draft-manuscripts/stern-brocot-delta2-cycles/lean4/Challenge.lean#L66).

There exists `S₀` such that for all coprime `2 ≤ A < S` with `S ≥ S₀`, `3^A < 2^S`, and `c ≤ S - 2`, swapping the first two distinct entries of the mechanical Christoffel word produces a word sum that is not divisible by `2^S - 3^A`.

```lean
theorem adjacent_swap_christoffel_effective_finiteness :
    ∃ S₀ : ℕ, ∀ (A S c : ℕ), S₀ ≤ S → 2 ≤ A → A < S → c ≤ S - 2 →
      Nat.Coprime A S → 3 ^ A < 2 ^ S →
      let wc : ℕ → Bool := fun k => decide (S ≤ ((k % S) * A + (S - 1 - c)) % S + A)
      let swap01 : ℕ → Bool :=
        fun k => if k % S = 0 then wc 1 else if k % S = 1 then wc 0 else wc k
      let onesAfter : ℕ → ℕ :=
        fun k => ((Finset.Ioo k S).filter (fun i => swap01 i = true)).card
      let wordSum : ℕ :=
        ∑ k ∈ Finset.range S, if swap01 k = true then 3 ^ onesAfter k * 2 ^ k else 0
      wc 0 ≠ wc 1 →
      ¬ ((2 ^ S - 3 ^ A) ∣ wordSum)
```

## 7. Closed-Form Christoffel Congruence Modulo `2^S - 3^A`

**Status:** Unconditional. **Comparator:** Challenge Theorem 1. **Lean source:** [`christoffel_closed_form_monomial_mod_cycle_den`](file:///Users/ignatiuspang/Workings/2026/collatz-lean4-draft-manuscripts/stern-brocot-delta2-cycles/lean4/Challenge.lean#L43).

For coprime `1 ≤ A < S`, shift `c ≤ S - 2`, and the canonical modular inverses `r` and `jStar`, multiplying the mechanical Christoffel sum by `3^{A_r} - 2^r` reduces modulo `2^S - 3^A` to a single monomial.

```lean
theorem christoffel_closed_form_monomial_mod_cycle_den (A S c r jStar : ℕ)
    (hA : 1 ≤ A) (hAS : A < S) (hc : c ≤ S - 2) (hcop : Nat.Coprime A S)
    (hr : r < S) (hrm : (r * A) % S = S - 1)
    (hjStar : jStar < A) (hjStar_mod : (jStar * S + c) % A = A - 1) :
    let A_r := (r * A + 1) / S
    let christoffelSum : ℕ := ∑ j ∈ Finset.range A, 3 ^ (A - 1 - j) * 2 ^ ((j * S + c) / A)
    ((3 : ℤ) ^ A_r - (2 : ℤ) ^ r) * (christoffelSum : ℤ) ≡
      (3 : ℤ) ^ (A - 1 - jStar) * (2 : ℤ) ^ (r + (jStar * S + c) / A)
        [ZMOD ((2 : ℤ) ^ S - (3 : ℤ) ^ A)]
```

## 8. Alternating-Run Block-Count Exclusion

**Status:** Unconditional. **Comparator:** Challenge Theorem 10. **Lean source:** [`unconditional_zero_axiom_blockcount_wu_floor_exclusion`](file:///Users/ignatiuspang/Workings/2026/collatz-lean4-draft-manuscripts/stern-brocot-delta2-cycles/lean4/Challenge.lean#L230).

For every even `r ≥ 2`, `v_3(2^r - 1) = 1 + v_3(r)`. Moreover, there exists `C₉ > 0` such that for sufficiently large `L`, no strict-ballot shortcut orbit word starting at `3 x₀ ≤ C₉ (L + 1)^10` can have alternating-run count at most `c log L` (for any fixed `c ≤ 2 / log(log 3 / log 2)`) or at most any fixed constant `K`.

```lean
theorem unconditional_zero_axiom_blockcount_wu_floor_exclusion :
    let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
    let parityWord : ℕ → ℕ → Bool := fun x₀ k => decide (shortcut^[k] x₀ % 2 = 1)
    let onesTotal : ℕ → (ℕ → Bool) → ℕ :=
      fun t w => ((Finset.range t).filter (fun i => w i = true)).card
    let isStrictBallot : ℕ → (ℕ → Bool) → Prop :=
      fun L w => ∀ t : ℕ, 1 ≤ t → t ≤ L → 2 ^ t < 3 ^ onesTotal t w
    let altRunCount : ℕ → (ℕ → Bool) → ℕ :=
      fun L w => if L = 0 then 0 else 1 + ((Finset.range (L - 1)).filter (fun t => w (t + 1) ≠ w t)).card
    (∀ r : ℕ, 2 ≤ r → 2 ∣ r → padicValNat 3 (2 ^ r - 1) = 1 + padicValNat 3 r) ∧
    (∃ C₉ : ℝ, 0 < C₉ ∧
      (∀ c : ℝ, c ≤ 2 / Real.log (Real.log 3 / Real.log 2) →
        ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ x₀ : ℕ,
          3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
          isStrictBallot L (parityWord x₀) →
          ¬ ((altRunCount L (parityWord x₀) : ℝ) ≤ c * Real.log (L : ℝ))) ∧
      (∀ K : ℕ, ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ x₀ : ℕ,
        3 * (x₀ : ℝ) ≤ C₉ * ((L + 1 : ℕ) : ℝ) ^ (10 : ℕ) →
        isStrictBallot L (parityWord x₀) →
        ¬ (altRunCount L (parityWord x₀) ≤ K)))
```

## 9. Shortcut-to-Textbook Cycle Reduction

**Status:** Reduction. **Comparator:** Challenge Theorem 7. **Lean source:** [`shortcut_no_cycles_implies_textbook_collatz_no_nontrivial_cycles`](file:///Users/ignatiuspang/Workings/2026/collatz-lean4-draft-manuscripts/stern-brocot-delta2-cycles/lean4/Challenge.lean#L113).

If every positive periodic point of the compressed shortcut map lies in `{1, 2}`, then every positive periodic point of the textbook `3n + 1` map lies in `{1, 2, 4}`. This theorem does not prove that no non-trivial cycles exist.

```lean
theorem shortcut_no_cycles_implies_textbook_collatz_no_nontrivial_cycles :
    let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
    let collatz : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else 3 * n + 1
    (∀ S m : ℕ, 1 ≤ S → 1 ≤ m → shortcut^[S] m = m → m = 1 ∨ m = 2) →
      ∀ n ≥ 1, ∀ k ≥ 1, collatz^[k] n = n → n = 1 ∨ n = 2 ∨ n = 4
```

## 10. Wall 3 `Q1` Sub-Exponential Minimum Equivalence

**Status:** Equivalence. **Comparator:** Not in comparator contract. **Lean source:** [`fekete_floor_one_iff_eventually_subexp_min_stat`](file:///Users/ignatiuspang/Workings/2026/collatz-lean4-draft-manuscripts/stern-brocot-delta2-cycles/lean4/CollatzAnalytic/KrasikovSubexpMinToQ1Bridge.lean#L371).

Under odd prime `p`, `α > 0`, and positive minimum densities, the Fekete-Krasikov floor equals `1` if and only if the minimum stationary Syracuse density admits an eventually positive sub-exponential lower bound `f M` with `(f M)^(1/M) → 1`. This reformulates Wall 3 `Q1` and does **not** prove `Q1`.

```lean
theorem fekete_floor_one_iff_eventually_subexp_min_stat {p : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hpos : ∀ M : ℕ, 1 ≤ M → 0 < minSyracuseDensity p 1 α M) :
    feketeKrasikovFloor p α = 1 ↔
      ∃ f : ℕ → ℝ, (∀ᶠ M : ℕ in atTop, 0 < f M) ∧
        Tendsto (fun M : ℕ => (f M) ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1) ∧
        (∀ᶠ M : ℕ in atTop, ∀ r ∈ coprimeModP p (1 + M),
          f M ≤ statSyracuseDensity p 1 α M r)
```

## What Is Not Proved

- The full Collatz conjecture (`collatz_conjecture_closed = false`).
- The absence of non-trivial positive cycles under either the shortcut or textbook map.
- Wall 3 `Q1` (`ρ_*(3, 1) = 1`), and hence any `X^{1 - ε}` Krasikov-Lagarias bound for `3x + 1`.
- Positive natural or logarithmic density of orbits that reach `1`.
- For refuted strategies and barriers recorded across the project (`DE-0001..DE-0544`), see [DEAD_ENDS_AND_TREADMILL_CATALOGUE.md](file:///Users/ignatiuspang/Workings/2026/collatz-lean4-draft-manuscripts/DEAD_ENDS_AND_TREADMILL_CATALOGUE.md).

## Relation to Other Lean Formalisations

- **`tao-collatz-lean`** (cited in [references.md](file:///Users/ignatiuspang/Workings/2026/collatz-lean4-draft-manuscripts/references.md), Apache-2.0, Lean `v4.31.0`, copyright Trevor Morris): formalises `tao2019` Theorem 1.3 (`TaoCollatz.tao_collatz`, logarithmic density for any diverging `f`) and Theorem 3.1 (`TaoCollatz.tao_collatz_quantitative`, quantitative log-probability bound `1 - C / (log N₀)^c`), sorry-free with axioms `[propext, Classical.choice, Quot.sound]` across `114` blueprint declarations, verified by `leanprover/comparator` with the independent `nanoda` kernel under `landrun` sandboxing.
- **This repository:** Item 1 (`Challenge.lean` Theorem 5) states the natural-density form corresponding to `tao2019` Remark 1.16 (also mirrored in standalone `tao2022-remark116-natural-density`), developed independently. Item 2 extends the natural-density result to every odd `c` with `3 ∤ c`. Items 3 to 8 address the cycle-exclusion and `(2, 3)` Diophantine side (Christoffel congruences, adjacent-swap finiteness, GPF growth, `S^10` cycle-minimum bound, and `19/20` summability), which lie outside `tao2019`.
- **No priority claim:** Readers seeking a compact, paper-faithful Lean 4 formalisation of `tao2019` Theorem 1.3 and Theorem 3.1 should consult `tao-collatz-lean`. We welcome independent statement-fidelity review and cross-checking between the two developments.

## How to Verify

Inside `stern-brocot-delta2-cycles/lean4/`:

```bash
lake comparator --config comparator.json --paranoid
lake comparator --config comparator_full.json --paranoid
python3 ../simulations/verify_lean4_kernel.py --incremental
```

Inside `post-tao-density-bridge/lean4/`:

```bash
lake build OddCFrontier
python3 ../simulations/verify_lean4_kernel.py --incremental
```

<!-- APAF Bioinformatics | HEADLINE_THEOREMS.md | Approved | 2026-12-28 -->
