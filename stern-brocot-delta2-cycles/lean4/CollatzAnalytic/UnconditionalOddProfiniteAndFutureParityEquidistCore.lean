/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SubexpOddRationalRayVanishingBase
import CollatzAnalytic.UnconditionalOddProfiniteBallotEquidistBase
import CollatzAnalytic.LiftedTailSupermartingaleAndFutureParityBase
import CollatzAnalytic.LiftedTailSupermartingaleBase
import CollatzAnalytic.LiftedTailVanishingBase
import CollatzAnalytic.FutureParityEquidistBase

/-!
# Odd-Profinite Rational-Ray Clearance & Post-Horizon Future-Parity Core (`#613`)

Principal Declaration **`#613`** (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`,
zero `maxHeartbeats` overrides) on the actual unweighted Collatz strict-ballot tree `C_L`:

1. **Pillar 1 (`SubexpOddRationalRayVanishingBase`):**
   - Elementary odd-divisor phase floor `2^L ≤ 2 * q₀ * dist_{2^L}(3^m * r, 0)`
     (`elementary_odd_divisibility_phase_floor`).
   - Uniform subexponential / quasi-linear odd rational-ray vanishing
     `‖ballotNu 0 0 L r‖ → 0` over all odd `1 ≤ q < 2^(K L)` and `0 < |b| < 2^(K L)` with
     `q * r = b` whenever `log(L / (K L + 1)) / log log L → ∞`
     (`unconditional_subexp_odd_rational_ray_vanishing`).
2. **Pillar 2 (`UnconditionalOddProfiniteBallotEquidistBase`):**
   - Full joint `ℝ/ℤ × ℤ/qℤ` exponential-sum vanishing directly on actual unweighted `C_L`
     for every odd modulus `q ≥ 3`, `¬ (q ∣ a)`, and `s : ℤ`
     (`unconditional_actual_ballot_joint_real_odd_profinite_vanishing`).
   - Exact `q⁻¹` residue equidistribution of `z_L(w) % q` for every odd `q ≥ 1`
     (`unconditional_actual_ballot_odd_modulus_equidist`).
3. **Pillar 3 (`LiftedTailSupermartingaleAndFutureParityBase`, `LiftedTailSupermartingaleBase`,
   `FutureParityEquidistBase`):**
   - Exact `3`-adic reflection duality `z3Output L w + xNegEnd L w = 3^(finOnes L w)`.
   - Exact future-parity lift bijection
     `parityWordOfNat k (z3Output L w) = u ↔ (zPreimage (L + k) (appendBits L k w u)).val < 2^L`.
   - Unconditional lifted-tail Fourier vanishing (`liftedTailNu_tendsto_zero`) and
     `2^{-k}` post-horizon equidistribution of `z3Output L w % 2^k` on actual `C_L`
     (`unconditional_z3Output_two_adic_future_parity_equidist`).
   - Exact `r ∈ {1, 2}` Bézout coprimality on positive `3x + 1` run-pair transitions
     (`run_pair_small_r_bezout_coprimality`).

Honest scope: this `Side A` unconditional package does **not** bypass `#595`'s linear `δ = 0.06`
`L^2` ceiling (`96.693%`, `DE-0272`), `DE-0219`'s `0.475 L` Parseval ceiling, `#612`'s Poisson
variance floor, Regime-B `h_min = 2` linear-arity chains, or prove `3 z_L^{+1}(w) > C_9 (L + 1)^{10}`
on `C_L^{aper}`.
-/

namespace CollatzAnalytic.UnconditionalOddProfiniteAndFutureParityEquidistCore

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.SubexpOddRationalRayVanishingBase
open CollatzAnalytic.UnconditionalOddProfiniteBallotEquidistBase
open CollatzAnalytic.LiftedTailSupermartingaleAndFutureParityBase
open CollatzAnalytic.LiftedTailSupermartingaleBase
open CollatzAnalytic.LiftedTailVanishingBase
open CollatzAnalytic.FutureParityEquidistBase

/-- **Principal Declaration `#613` (`0` Extra Axioms, `Side A` Unconditional Package):**
Bundles the elementary odd-divisor phase floor, uniform subexponential odd rational-ray
vanishing, full odd-profinite `ℝ/ℤ × ℤ/qℤ` equidistribution on actual unweighted `C_L`,
exact `3`-adic reflection duality, future-parity lift bijection, lifted-tail Fourier
vanishing, unconditional `2^{-k}` post-horizon equidistribution of `z3Output L w % 2^k`,
and exact `r ∈ {1, 2}` Bézout coprimality on positive `3x + 1` run-pair transitions. -/
theorem unconditional_odd_profinite_and_future_parity_equidist_core :
    (∀ L q₀ v m : ℕ, ∀ b : ℤ, ∀ r : ZMod (2 ^ L),
      2 ≤ L → 2 ≤ q₀ → ¬ (2 ∣ q₀) → ¬ (3 ∣ q₀) → v ≤ m →
      Nat.Coprime b.natAbs q₀ →
      (((3 ^ v * q₀ : ℕ) : ZMod (2 ^ L)) * r = (b : ZMod (2 ^ L))) →
      b.natAbs * 3 ^ (m - v) < 2 ^ (L - 1) →
      2 ^ L ≤ 2 * q₀ * min ((3 : ZMod (2 ^ L)) ^ m * r).val
        (2 ^ L - ((3 : ZMod (2 ^ L)) ^ m * r).val)) ∧
    (∀ K : ℕ → ℕ, (∀ L : ℕ, 1 ≤ K L) →
      Filter.Tendsto
        (fun L : ℕ => Real.log ((L : ℝ) / ((K L : ℝ) + 1)) / Real.log (Real.log (L : ℝ)))
        Filter.atTop Filter.atTop →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in Filter.atTop,
        ∀ q : ℕ, Odd q → q < 2 ^ K L →
        ∀ b : ℤ, b ≠ 0 → b.natAbs < 2 ^ K L →
        ∀ r : ZMod (2 ^ L), (q : ZMod (2 ^ L)) * r = (b : ZMod (2 ^ L)) →
          ‖ballotNu 0 0 L r‖ < ε) ∧
    (∀ q a : ℕ, Odd q → 3 ≤ q → ¬ (q ∣ a) → ∀ s : ℤ,
      Filter.Tendsto
        (fun L : ℕ =>
          ‖(∑ w ∈ ballotFinset 0 0 L,
              eReal ((s : ℝ) * ((zPreimage L w).val : ℝ) / (2 : ℝ) ^ L +
                     (a : ℝ) * ((zPreimage L w).val : ℝ) / (q : ℝ))) /
            ((ballotCount 0 0 L : ℝ) : ℂ)‖)
        Filter.atTop (nhds 0)) ∧
    (∀ q c : ℕ, Odd q → c < q →
      Filter.Tendsto
        (fun L : ℕ =>
          (((ballotFinset 0 0 L).filter (fun w => (zPreimage L w).val % q = c)).card : ℝ) /
            (ballotCount 0 0 L : ℝ))
        Filter.atTop (nhds ((q : ℝ)⁻¹))) ∧
    (∀ L : ℕ, 1 ≤ L → ∀ w ∈ ballotFinset 0 0 L,
      finWordC L w < 3 ^ finOnes L w * zNegSeed L w ∧
      2 ^ L ∣ (3 ^ finOnes L w * zNegSeed L w - finWordC L w) ∧
      z3Output L w + xNegEnd L w = 3 ^ finOnes L w) ∧
    (∀ L k : ℕ, 1 ≤ L → 1 ≤ k → ∀ w ∈ ballotFinset 0 0 L, ∀ u : Fin k → Bool,
      parityWordOfNat k (z3Output L w) = u ↔
        (zPreimage (L + k) (appendBits L k w u)).val < 2 ^ L) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ u : Fin k → Bool, ∀ r : ℤ, r ≠ 0 →
      Filter.Tendsto
        (fun L : ℕ => ‖liftedTailNu L k u (r : ZMod (2 ^ (L + k)))‖)
        Filter.atTop (nhds 0)) ∧
    (∀ k c : ℕ, 1 ≤ k → c < 2 ^ k →
      Filter.Tendsto
        (fun L : ℕ =>
          (((ballotFinset 0 0 L).filter (fun w => z3Output L w % 2 ^ k = c)).card : ℝ) /
            (ballotCount 0 0 L : ℝ))
        Filter.atTop (nhds ((2 : ℝ) ^ (-(k : ℤ))))) ∧
    (∀ u r u' q q' : ℕ, 1 ≤ u → Odd q → Odd q' →
      2 ^ (r + u') * q' = 3 ^ u * q + (2 ^ r - 1) →
      (r = 1 → Nat.Coprime q q') ∧ (r = 2 → 3 ∣ q' ∧ Nat.Coprime q (q' / 3))) :=
  ⟨fun _ _ _ _ _ _ hL hq₀ h2q h3q hvm hcop hreq hsmall =>
      elementary_odd_divisibility_phase_floor hL hq₀ h2q h3q hvm hcop hreq hsmall,
   fun K hK1 hg => unconditional_subexp_odd_rational_ray_vanishing K hK1 hg,
   fun _ _ hq hq3 ha s => unconditional_actual_ballot_joint_real_odd_profinite_vanishing hq hq3 ha s,
   fun _ _ hq hc => unconditional_actual_ballot_odd_modulus_equidist hq hc,
   fun _ hL _ hw => exact_three_adic_reflection_duality hL hw,
   fun _ _ hL hk _ hw u => z3Output_next_bits_iff_lifted_zPreimage_lt hL hk hw u,
   fun _ hk u _ hr => liftedTailNu_tendsto_zero hk u hr,
   fun _ _ hk hc => unconditional_z3Output_two_adic_future_parity_equidist hk hc,
   fun _ _ _ _ _ hu hq hq' hrec => run_pair_small_r_bezout_coprimality hu hq hq' hrec⟩

end

end CollatzAnalytic.UnconditionalOddProfiniteAndFutureParityEquidistCore

/- APAF Bioinformatics | UnconditionalOddProfiniteAndFutureParityEquidistCore.lean | Approved | 2026-12-20 -/
