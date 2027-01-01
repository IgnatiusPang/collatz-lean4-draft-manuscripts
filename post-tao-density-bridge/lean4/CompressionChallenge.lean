/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Mathlib-Only Reviewer Contract for Paper 4 (`CompressionChallenge`)

Self-contained specification module importing **only** Mathlib and Lean Core (zero imports from
`PostTaoBridge`, `CollatzAnalytic`, `PostTaoCore`, `OddCFrontier`, `KernelVerification`,
`Challenge`, `Solution`, or `CompressionSolution`). Every theorem is phrased directly with inline
textbook definitions (`shortcut`, `oddCount`, parity words, Walsh-Hadamard characters, total
variation distance, base-`4` carry digits, ternary phases, the `collatz_518` sublinear scale
`U(n)`, and the Terras/Cramér exponent `cStar = 1 - h_2(1 / log_2 3)`) using `Set.ncard` so no
`Classical` instance appears in any theorem signature.

```bash
lake comparator --config comparator_compression.json --paranoid
```

## Scope, Attribution & Honest Closure Disclosure (Gate D8 / Sin 41)
- Theorems 1 to 6 certify the unconditional `PT #340` to `PT #342` interval-compression,
  separated base-`4` carry, bit-`2` overlap wall, mod-`3^k` ternary-phase invariance, Wu
  `kappa = 9` two-logarithm carry gap, `U(n) / n -> 0` sublinear honesty, fibre-aligned
  super-Cramér compression, conditional Walsh-Fourier TV upgrade interface, and non-aligned
  arbitrary-interval `[x0, x0 + m)` extreme-point remainder bounds (`4.0x` threshold reduction
  and `ratio = 1` sharpness for `c = 1, 5, 7`), with zero `MeasureTheory`, zero `sorry` in
  `CompressionSolution`, zero `native_decide`, zero `set_option maxHeartbeats`, zero top-level
  `open Classical`, and permitted axioms `["propext", "Quot.sound", "Classical.choice"]`.
- External attribution: the analytic interval-compression and sublinear `U(n)` framework
  substantively credits `hailstone_trio` (`rStation collatz_518`); the two-logarithm gap
  builds on Wu's `kappa = 9` irrationality measure for `log_2 3` (`PT #333`), alongside the
  Cramér fixed-barrier baseline (`PT #337`).
- Honest closure flags: `collatz_conjecture_closed = false`,
  `unconditional_c_prime_gt_cramer_achieved = false`. In particular, `U(n) / n -> 0` and exact
  mod-`3^k` ternary-phase invariance explain why separated base-`4` carries do not raise the
  unconditional fixed-barrier exponent above `cStar = 0.05004447...`.
- All `sorry` bodies below are intentional comparator contract holes; `CompressionChallenge` is
  excluded from `defaultTargets` in `lakefile.toml` so plain `lake build` remains strictly
  zero-`sorry`.
-/

namespace CompressionChallenge

open scoped BigOperators

/-- **Theorem 1 (`PT #340`, Parity-Word Single-Arc Translate Bijection & Affine Shift):**
For every odd `c >= 1`, every length `n`, and every translate base `x0`, offsets in
`[x0, x0 + 2^n)` biject onto `{0, 1}^n` via their `n`-step parity word, shifting `x` by
`q * 2^n` shifts `shortcut^[n] x` by `q * 3^(oddCount x n)` with unchanged odd count, and any
two starts sharing an `n`-step parity word satisfy the exact affine relation. Credits
`hailstone_trio` (`collatz_518`). -/
theorem odd_c_parity_word_interval_bijection_and_translate_shift :
    ∀ c : ℕ, c % 2 = 1 →
      let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2
      let oddCount : ℕ → ℕ → ℕ := fun x k => ∑ i ∈ Finset.range k, shortcut^[i] x % 2
      (∀ n x0 : ℕ, Function.Bijective (fun r : Fin (2 ^ n) =>
        (fun i : Fin n => decide (shortcut^[i.val] (x0 + r.val) % 2 = 1)))) ∧
      (∀ n x q : ℕ,
        shortcut^[n] (x + q * 2 ^ n) = shortcut^[n] x + q * 3 ^ (oddCount x n) ∧
        oddCount (x + q * 2 ^ n) n = oddCount x n) ∧
      (∀ n x y : ℕ,
        (fun i : Fin n => decide (shortcut^[i.val] x % 2 = 1)) =
          (fun i : Fin n => decide (shortcut^[i.val] y % 2 = 1)) →
        2 ^ n * shortcut^[n] x + 3 ^ (oddCount x n) * y =
          2 ^ n * shortcut^[n] y + 3 ^ (oddCount x n) * x) := by
  sorry

/-- **Theorem 2 (`PT #340`, Uniform-in-Translate Depth-Shifted Cramér Interval Compression):**
For every odd `c >= 1` with `3 ∤ c`, every chunk size `n`, every depth `J >= 1`, every translate
`x0`, and every barrier shift profile with `0 ≤ shift 1`, the horizon-`(n * J)` labelled image
`(shortcut^[n * J] x, oddCount x (n * J))` of the surviving subset of `[x0, x0 + 2^n)` is
bounded uniformly in `x0` and `J` by `2^(shift 1) * 2^((1 - cStar) * n)`, where
`cStar = 1 - h_2(1 / log_2 3)`. Includes the unconditional `2^n` cap and concrete `c = 1, 5`
non-vacuity witnesses. Credits `hailstone_trio` (`collatz_518`). -/
theorem odd_c_depth_shifted_cramer_interval_compression_uniform :
    let p : ℝ := Real.log 2 / Real.log 3
    let cStar : ℝ := 1 + (p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2
    (∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2
      let oddCount : ℕ → ℕ → ℕ := fun x k => ∑ i ∈ Finset.range k, shortcut^[i] x % 2
      ∀ n J x0 : ℕ, 1 ≤ J → ∀ shift : ℕ → ℝ, 0 ≤ shift 1 →
        let S : Set ℕ := {x : ℕ | x0 ≤ x ∧ x < x0 + 2 ^ n ∧
          ∀ j : ℕ, 1 ≤ j → j ≤ J →
            ((n * j : ℕ) : ℝ) * p - shift j ≤ (oddCount x (n * j) : ℝ)}
        (({z : ℕ × ℕ | ∃ x ∈ S, z = (shortcut^[n * J] x, oddCount x (n * J))}).ncard : ℝ) ≤
          (2 : ℝ) ^ (shift 1) * (2 : ℝ) ^ ((1 - cStar) * (n : ℝ))) ∧
    (∀ c h x0 n : ℕ,
      let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2
      let oddCount : ℕ → ℕ → ℕ := fun x k => ∑ i ∈ Finset.range k, shortcut^[i] x % 2
      ({z : ℕ × ℕ | ∃ x : ℕ, x0 ≤ x ∧ x < x0 + 2 ^ n ∧
        z = (shortcut^[h] x, oddCount x h)}).ncard ≤ 2 ^ n) ∧
    ((fun n => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[2] 1 = 1 ∧
      (fun n => if n % 2 = 0 then n / 2 else (3 * n + 5) / 2)^[5] 19 = 19) := by
  sorry

/-- **Theorem 3 (`PT #341`, Separated Base-`4` Carry Independence vs. Bit-`2` Overlap Wall):**
On fixed-word translate fibres `{x + q * 2^n | q < 2^m}`, any separated bit windows
`y % 2^k` and `(y / 2^shift) % 2^w` (`k ≤ shift`) factor exactly as `(1 / 2^k) * (1 / 2^w)`
(specialised to parity bit `0` and the base-`4` carry digit `(y / 4) % 4`, exact `1 / 8`),
whereas overlapping bit `2` with the low bit of `(y / 4) % 4` produces exact total variation
distance `1 / 2` from uniform on `{0, 1}^2` for every odd `c >= 1`, `n`, and `x`. Credits
`hailstone_trio` (`collatz_518`). -/
theorem odd_c_separated_base4_carry_independence_and_bit2_wall :
    ∀ c : ℕ, c % 2 = 1 →
      let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2
      let tvUnif2 : ((Fin 2 → Bool) → ℝ) → ℝ :=
        fun μ => (1 / 2 : ℝ) * ∑ v : Fin 2 → Bool, |μ v - 1 / (2 : ℝ) ^ 2|
      (∀ n x k shift w : ℕ, k ≤ shift → ∀ u : Fin (2 ^ k), ∀ d : Fin (2 ^ w),
        let F : Set ℕ := {y : ℕ | ∃ q : ℕ, q < 2 ^ (shift + w) ∧ y = x + q * 2 ^ n}
        (({y : ℕ | y ∈ F ∧ shortcut^[n] y % 2 ^ k = u.val ∧
          (shortcut^[n] y / 2 ^ shift) % 2 ^ w = d.val}).ncard : ℝ) / (F.ncard : ℝ) =
          (1 / (2 : ℝ) ^ k) * (1 / (2 : ℝ) ^ w)) ∧
      (∀ n x : ℕ, ∀ b : Fin 2, ∀ d : Fin 4,
        let F4 : Set ℕ := {y : ℕ | ∃ q : ℕ, q < 2 ^ 4 ∧ y = x + q * 2 ^ n}
        (({y : ℕ | y ∈ F4 ∧ shortcut^[n] y % 2 = b.val ∧
          (shortcut^[n] y / 4) % 4 = d.val}).ncard : ℝ) / (F4.ncard : ℝ) =
          (1 / 2 : ℝ) * (1 / 4 : ℝ)) ∧
      (∀ n x : ℕ,
        let F3 : Set ℕ := {y : ℕ | ∃ q : ℕ, q < 2 ^ 3 ∧ y = x + q * 2 ^ n}
        let joint : ℕ → (Fin 2 → Bool) := fun y i =>
          if i.val = 0 then ((shortcut^[n] y / 4) % 2 == 1)
          else (((shortcut^[n] y / 4) % 4) % 2 == 1)
        let emp : (Fin 2 → Bool) → ℝ := fun v =>
          (({y : ℕ | y ∈ F3 ∧ joint y = v}).ncard : ℝ) / (F3.ncard : ℝ)
        tvUnif2 emp = 1 / 2) ∧
      (∀ y : ℕ, y % 4 = 0 →
        decide (shortcut^[2] y % 2 = 1) = (((y / 4) % 4) % 2 == 1)) := by
  sorry

/-- **Theorem 4 (`PT #341`, Mod-`3^k` Ternary-Phase Invariance, Wu `kappa = 9` Gap, & `U(n)/n -> 0`):**
For every odd `c >= 1`, any two starts sharing an `n`-step parity word (and in particular every
fixed-word translate `x + q * 2^n`) have identical `shortcut^[n] y % 3^k` whenever
`k ≤ oddCount x n`. Unconditionally, `|3^k / 2^n - 1| ≥ c_gap * k^(-9)` (Wu `kappa = 9`,
`PT #333`), and the `collatz_518` scale `U(n) = log n / log (200 * (log n + 2)^2)` satisfies
`U(n) / n -> 0` as `n -> ∞` (no exponent gain above `cStar`). Credits `hailstone_trio`
(`collatz_518`). -/
theorem odd_c_ternary_phase_invariance_kappa9_and_u_sublinear :
    (∀ c : ℕ, c % 2 = 1 →
      let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2
      let oddCount : ℕ → ℕ → ℕ := fun x k => ∑ i ∈ Finset.range k, shortcut^[i] x % 2
      (∀ n x q k : ℕ, k ≤ oddCount x n →
        shortcut^[n] (x + q * 2 ^ n) % 3 ^ k = shortcut^[n] x % 3 ^ k) ∧
      (∀ n x y k : ℕ,
        (fun i : Fin n => decide (shortcut^[i.val] x % 2 = 1)) =
          (fun i : Fin n => decide (shortcut^[i.val] y % 2 = 1)) →
        k ≤ oddCount x n →
        shortcut^[n] x % 3 ^ k = shortcut^[n] y % 3 ^ k)) ∧
    (∃ cGap : ℝ, 0 < cGap ∧ ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      cGap * (k : ℝ) ^ (-(9 : ℝ)) ≤ |(3 : ℝ) ^ k / (2 : ℝ) ^ n - 1|) ∧
    (Filter.Tendsto
      (fun n : ℕ =>
        (Real.log (n : ℝ) / Real.log (200 * (Real.log (n : ℝ) + 2) ^ 2)) / (n : ℝ))
      Filter.atTop (nhds 0)) := by
  sorry

/-- **Theorem 5 (`PT #340` to `PT #341`, Fibre-Aligned Super-Cramér & Walsh-Fourier TV Interface):**
1. On every fixed-word translate fibre of size `2^s`, all nonempty Walsh-Fourier coefficients
   and the total variation distance from uniform of the next `s` parity bits vanish identically.
2. Unconditional fibre-aligned multi-block super-Cramér compression contracts by
   `2^(-(cStar * r * s)) < 1` on the fibre-saturated surviving set `S0`.
3. Conditional Walsh-Fourier `L^2` to super-Cramér TV upgrade interface: if
   `∑_{T ≠ ∅} (walshCoeff μ T)^2 ≤ 4 * delta^2` on `multiChunkSurvivingC` for
   `0 ≤ delta < 1 - 2^(-(cStar * s))`, then the `(n * J + s)`-step labelled image contracts by
   `2^(-(cStar * s)) + delta < 1`. Credits `hailstone_trio` (`collatz_518`). -/
theorem odd_c_fibre_aligned_super_cramer_and_walsh_tv_interface :
    let p : ℝ := Real.log 2 / Real.log 3
    let cStar : ℝ := 1 + (p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2
    let walshChar : {s : ℕ} → Finset (Fin s) → (Fin s → Bool) → ℝ :=
      fun T v => ∏ i ∈ T, if v i then (-1 : ℝ) else 1
    let walshCoeff : {s : ℕ} → ((Fin s → Bool) → ℝ) → Finset (Fin s) → ℝ :=
      fun g T => ∑ v : Fin _ → Bool, g v * walshChar T v
    let tvUnif : {s : ℕ} → ((Fin s → Bool) → ℝ) → ℝ :=
      fun {s} μ => (1 / 2 : ℝ) * ∑ v : Fin s → Bool, |μ v - 1 / (2 : ℝ) ^ s|
    (∀ c : ℕ, c % 2 = 1 →
      let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2
      ∀ n x s : ℕ,
        let F : Set ℕ := {y : ℕ | ∃ q : ℕ, q < 2 ^ s ∧ y = x + q * 2 ^ n}
        let nextBits : ℕ → (Fin s → Bool) := fun y i =>
          decide (shortcut^[i.val] (shortcut^[n] y) % 2 = 1)
        let emp : (Fin s → Bool) → ℝ := fun v =>
          (({y : ℕ | y ∈ F ∧ nextBits y = v}).ncard : ℝ) / (F.ncard : ℝ)
        (∀ T : Finset (Fin s), T.Nonempty → walshCoeff emp T = 0) ∧
        tvUnif emp = 0) ∧
    (∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2
      let oddCount : ℕ → ℕ → ℕ := fun x k => ∑ i ∈ Finset.range k, shortcut^[i] x % 2
      ∀ n J r s x0 : ℕ, 1 ≤ J → 1 ≤ r → 1 ≤ s → ∀ shift : ℕ → ℝ, 0 ≤ shift 1 →
        let B : Set ℕ := {x : ℕ | x0 ≤ x ∧ x < x0 + 2 ^ n ∧
          ∀ j : ℕ, 1 ≤ j → j ≤ J →
            ((n * j : ℕ) : ℝ) * p - shift j ≤ (oddCount x (n * j) : ℝ)}
        let S0 : Set ℕ := {y : ℕ | ∃ x ∈ B, ∃ q : ℕ, q < 2 ^ (r * s) ∧ y = x + q * 2 ^ (n * J)}
        let Sr : Set ℕ := {y : ℕ | y ∈ S0 ∧ ∀ i : ℕ, i < r →
          (s : ℝ) * p ≤ (oddCount (shortcut^[n * J + i * s] y) s : ℝ)}
        (2 : ℝ) ^ (-(cStar * ((r * s : ℕ) : ℝ))) < 1 ∧
        (({z : ℕ × ℕ | ∃ y ∈ Sr,
          z = (shortcut^[n * J + r * s] y, oddCount y (n * J + r * s))}).ncard : ℝ) ≤
          (2 : ℝ) ^ (-(cStar * ((r * s : ℕ) : ℝ))) * (S0.ncard : ℝ) ∧
        (S0.ncard : ℝ) ≤
          (2 : ℝ) ^ ((r * s : ℕ) : ℝ) *
            ((2 : ℝ) ^ (shift 1) * (2 : ℝ) ^ ((1 - cStar) * (n : ℝ)))) ∧
    (∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2
      let oddCount : ℕ → ℕ → ℕ := fun x k => ∑ i ∈ Finset.range k, shortcut^[i] x % 2
      ∀ n J s x0 : ℕ, 1 ≤ J → ∀ shift : ℕ → ℝ, 0 ≤ shift 1 →
        ∀ delta : ℝ, 0 ≤ delta → delta < 1 - (2 : ℝ) ^ (-(cStar * (s : ℝ))) →
        let S : Set ℕ := {x : ℕ | x0 ≤ x ∧ x < x0 + 2 ^ n ∧
          ∀ j : ℕ, 1 ≤ j → j ≤ J →
            ((n * j : ℕ) : ℝ) * p - shift j ≤ (oddCount x (n * j) : ℝ)}
        let nextBits : ℕ → (Fin s → Bool) := fun y i =>
          decide (shortcut^[i.val] (shortcut^[n * J] y) % 2 = 1)
        let emp : (Fin s → Bool) → ℝ := fun v =>
          (({y : ℕ | y ∈ S ∧ nextBits y = v}).ncard : ℝ) / (S.ncard : ℝ)
        (S.Nonempty →
          ∑ T ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
            (walshCoeff emp T) ^ 2 ≤ 4 * delta ^ 2) →
        (2 : ℝ) ^ (-(cStar * (s : ℝ))) + delta < 1 ∧
        (({z : ℕ × ℕ | ∃ x ∈ S, (s : ℝ) * p ≤ (oddCount (shortcut^[n * J] x) s : ℝ) ∧
          z = (shortcut^[n * J + s] x, oddCount x (n * J + s))}).ncard : ℝ) ≤
          ((2 : ℝ) ^ (-(cStar * (s : ℝ))) + delta) *
            ((2 : ℝ) ^ (shift 1) * (2 : ℝ) ^ ((1 - cStar) * (n : ℝ)))) := by
  sorry

/-- **Theorem 6 (`PT #342`, Non-Aligned Interval Extreme-Point Remainder & `4.0x` Threshold):**
For every odd `c >= 1`, all `n, s, x0`, and `m > 0`, letting `L = 2^(n + s)` and `R = m mod L`:
1. The empirical total variation distance of the next `s` parity bits on `[x0, x0 + m)` satisfies
   `tvUnif ≤ exactExtreme ≤ smoothConcave ≤ L / (4 * m)` and `smoothConcave ≤ R / m`, where
   `smoothConcave = R * (L - R) / (m * L)`.
2. The `(n + s)`-step labelled image of the barrier-surviving subset obeys the same monotone
   chain, collapsing to zero remainder when `L ∣ m`.
3. The threshold `thr342 = L / (4 * (1 - 2^(-(cStar * s))))` achieves an exact `4.0x` reduction
   over `PT #341`'s threshold while guaranteeing strict contraction above `thr342`.
4. Exact sharpness (`ratio = 1`, `tvUnif = exactExtreme = (1 - 1 / 2^s) / m`) holds universally
   at `R = 1` and `R = L - 1`, verified concretely for `c = 1, 5, 7` at `n = 2, s = 2, x0 = 1`
   with `m = 17, 31`, together with the `m = 100` threshold-separation witness. Credits
   `hailstone_trio` (`collatz_518`). -/
theorem odd_c_nonaligned_interval_extreme_remainder_and_fourfold_threshold :
    let p : ℝ := Real.log 2 / Real.log 3
    let cStar : ℝ := 1 + (p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2
    let tvUnif : {s : ℕ} → ((Fin s → Bool) → ℝ) → ℝ :=
      fun {s} μ => (1 / 2 : ℝ) * ∑ v : Fin s → Bool, |μ v - 1 / (2 : ℝ) ^ s|
    let exactExt : ℕ → ℕ → ℕ → ℝ := fun n s m =>
      let R := m % 2 ^ (n + s)
      let mu := (R : ℝ) / (2 : ℝ) ^ s
      (((R / 2 ^ n : ℕ) : ℝ) * ((2 : ℝ) ^ n - mu) + max (((R % 2 ^ n : ℕ) : ℝ) - mu) 0) / (m : ℝ)
    let smoothConc : ℕ → ℕ → ℕ → ℝ := fun n s m =>
      let L := (2 : ℝ) ^ (n + s)
      let R := ((m % 2 ^ (n + s) : ℕ) : ℝ)
      R * (L - R) / ((m : ℝ) * L)
    let thr341 : ℕ → ℕ → ℝ := fun n s =>
      (2 : ℝ) ^ (n + s) / (1 - (2 : ℝ) ^ (-(cStar * (s : ℝ))))
    let thr342 : ℕ → ℕ → ℝ := fun n s => thr341 n s / 4
    (∀ c : ℕ, c % 2 = 1 →
      let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2
      let oddCount : ℕ → ℕ → ℕ := fun x k => ∑ i ∈ Finset.range k, shortcut^[i] x % 2
      ∀ n s x0 m : ℕ, 0 < m →
        let I : Set ℕ := {x : ℕ | x0 ≤ x ∧ x < x0 + m}
        let nextBits : ℕ → (Fin s → Bool) := fun y i =>
          decide (shortcut^[i.val] (shortcut^[n] y) % 2 = 1)
        let emp : (Fin s → Bool) → ℝ := fun v =>
          (({y : ℕ | y ∈ I ∧ nextBits y = v}).ncard : ℝ) / (I.ncard : ℝ)
        let imgCard : ℝ := (({z : ℕ × ℕ | ∃ x ∈ I,
          (s : ℝ) * p ≤ (oddCount (shortcut^[n] x) s : ℝ) ∧
          z = (shortcut^[n + s] x, oddCount x (n + s))}).ncard : ℝ)
        tvUnif emp ≤ exactExt n s m ∧
        exactExt n s m ≤ smoothConc n s m ∧
        smoothConc n s m ≤ (2 : ℝ) ^ (n + s) / (4 * (m : ℝ)) ∧
        smoothConc n s m ≤ ((m % 2 ^ (n + s) : ℕ) : ℝ) / (m : ℝ) ∧
        imgCard ≤ ((2 : ℝ) ^ (-(cStar * (s : ℝ))) + exactExt n s m) * (m : ℝ) ∧
        (2 ^ (n + s) ∣ m → exactExt n s m = 0 ∧ tvUnif emp = 0) ∧
        ((m % 2 ^ (n + s) = 1 ∨ m % 2 ^ (n + s) = 2 ^ (n + s) - 1) →
          tvUnif emp = exactExt n s m ∧ exactExt n s m = (1 - 1 / (2 : ℝ) ^ s) / (m : ℝ))) ∧
    ((∀ n s : ℕ, thr341 n s = 4 * thr342 n s) ∧
      (∀ n s m : ℕ, 1 ≤ s → thr342 n s < (m : ℝ) →
        (2 : ℝ) ^ (-(cStar * (s : ℝ))) + (2 : ℝ) ^ (n + s) / (4 * (m : ℝ)) < 1 ∧
        (2 : ℝ) ^ (-(cStar * (s : ℝ))) + smoothConc n s m < 1 ∧
        (2 : ℝ) ^ (-(cStar * (s : ℝ))) + exactExt n s m < 1)) ∧
    ((∀ c ∈ ({1, 5, 7} : Finset ℕ),
      let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2
      let nextBits : ℕ → (Fin 2 → Bool) := fun y i =>
        decide (shortcut^[i.val] (shortcut^[2] y) % 2 = 1)
      let emp17 : (Fin 2 → Bool) → ℝ := fun v =>
        (({y : ℕ | 1 ≤ y ∧ y < 1 + 17 ∧ nextBits y = v}).ncard : ℝ) /
          (({y : ℕ | 1 ≤ y ∧ y < 1 + 17}).ncard : ℝ)
      let emp31 : (Fin 2 → Bool) → ℝ := fun v =>
        (({y : ℕ | 1 ≤ y ∧ y < 1 + 31 ∧ nextBits y = v}).ncard : ℝ) /
          (({y : ℕ | 1 ≤ y ∧ y < 1 + 31}).ncard : ℝ)
      tvUnif emp17 = exactExt 2 2 17 ∧ exactExt 2 2 17 = (1 - 1 / (2 : ℝ) ^ 2) / 17 ∧
      tvUnif emp31 = exactExt 2 2 31 ∧ exactExt 2 2 31 = (1 - 1 / (2 : ℝ) ^ 2) / 31) ∧
    (thr342 2 2 < (100 : ℝ) ∧
      (100 : ℝ) < thr341 2 2 ∧
      (2 : ℝ) ^ (-(cStar * 2)) + smoothConc 2 2 100 < 1 ∧
      1 < (2 : ℝ) ^ (-(cStar * 2)) + (2 : ℝ) ^ (2 + 2) / (100 : ℝ))) := by
  sorry

end CompressionChallenge

/- APAF Bioinformatics | CompressionChallenge.lean | Approved | 2027-01-01 -/
