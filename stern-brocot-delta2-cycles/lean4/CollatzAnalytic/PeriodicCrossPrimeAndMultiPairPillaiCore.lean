/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SyracuseStepAlgebraAndAltCentreChainCore
import CollatzAnalytic.PeriodicKirchhoffMultiplierBase
import CollatzAnalytic.CrossPrimeCompositeKirchhoffBase

/-!
# Periodic-Multiplier Algebra, Cross-Prime Equilibrium, & `00`-Free `{2, 3}`-Pillai Core (`#631`)

Unconditionally packages all three pillars (`0` extra axioms, zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; `collatz_conjecture_closed = false`):

1. **Pillar 1 (`PeriodicKirchhoffMultiplierBase`):** Infinite-horizon `d`-periodic multiplier
   step algebra, `r`-step rank-`≤ 1` collapse, degree-`r` resolvent, and strict root-of-unity
   halving-time contraction `1 / (5 - 4 cos(2 π k / d)) < 1` (`λ = -1 / 3` at `d = 2`).
2. **Pillar 2 (`CrossPrimeCompositeKirchhoffBase`):** Joint composite-modulus Kirchhoff
   operator on `(ℤ / p^r ℤ)^× × (ℤ / q ℤ)` (`gcd(q, 2p) = 1`), `r`-step `Π_q` collapse,
   intertwining with doubly-stochastic `Q_{p, q}^{(c)}(1)`, unique uniform mod-`q` harmonic
   fixed space for `IsUnit (c : ZMod q)`, and Foil-3 invariant split for `(c : ZMod q) = 0`.
3. **Pillar 3 (`00`-Free `{2, 3}`-Pillai & `k`-Pair Block-Horner Package):**
   - Universal `1`-pair coprime `{2, 3}`-Pillai dual divisibility lock (`2^{L+1} ∣ (x₀ + c)`,
     `3^M ∣ (x₀ - c)`, `2^{L+1} q - 3^M u = 2c`, and exponential lower bound).
   - Elementary all-`L` `(1^L, 2^1)` and all-`M` `(1^2, 2^M)` positive `3x + 1` cycle exclusions
     (contrasted with the `3x - 1@5` witness).
   - Inductive `k`-pair `00`-free block-Horner telescoping identity (`∀ k : ℕ`).
-/

namespace CollatzAnalytic.PeriodicCrossPrimeAndMultiPairPillaiCore

open CollatzAnalytic.GeneralPrimeKirchhoffOperatorBase
open CollatzAnalytic.SyracuseStepAlgebraAndAltCentreChainCore
open CollatzAnalytic.PeriodicKirchhoffMultiplierBase
open CollatzAnalytic.CrossPrimeCompositeKirchhoffBase

/-! ## 1. Universal `1`-Pair `{2, 3}`-Pillai Dual Divisibility Lock -/

/-- **Universal `1`-Pair `{2, 3}`-Pillai Dual Divisibility Lock (`L, M ≥ 1`).** -/
theorem zeroZeroFreeOnePair_pillai_dual_divisibility_lock {L M : ℕ} (hL : 1 ≤ L) (hM : 1 ≤ M)
    (c x0 : ℤ)
    (hplus : (2 : ℤ) ^ (L + 2 * M) * (x0 + c) =
      (3 : ℤ) ^ (L + M) * (x0 + c) + 2 * c * (2 : ℤ) ^ L * ((4 : ℤ) ^ M - (3 : ℤ) ^ M))
    (hminus : (2 : ℤ) ^ (L + 2 * M) * (x0 - c) =
      (3 : ℤ) ^ (L + M) * (x0 - c) + 2 * c * (3 : ℤ) ^ M * ((3 : ℤ) ^ L - (2 : ℤ) ^ L)) :
    ((2 : ℤ) ^ (L + 1)) ∣ (x0 + c) ∧
    ((3 : ℤ) ^ M) ∣ (x0 - c) ∧
    (∃ q u : ℤ,
      x0 + c = (2 : ℤ) ^ (L + 1) * q ∧
      x0 - c = (3 : ℤ) ^ M * u ∧
      (2 : ℤ) ^ (L + 1) * q - (3 : ℤ) ^ M * u = 2 * c ∧
      ((2 : ℤ) ^ (L + 2 * M) - (3 : ℤ) ^ (L + M)) * q = c * ((4 : ℤ) ^ M - (3 : ℤ) ^ M) ∧
      ((2 : ℤ) ^ (L + 2 * M) - (3 : ℤ) ^ (L + M)) * u = 2 * c * ((3 : ℤ) ^ L - (2 : ℤ) ^ L)) ∧
    (0 < c → c < x0 → max ((2 : ℤ) ^ (L + 1) - c) ((3 : ℤ) ^ M + c) ≤ x0) := by
  set D : ℤ := (2 : ℤ) ^ (L + 2 * M) - (3 : ℤ) ^ (L + M)
  have hD_p : D * (x0 + c) = (2 : ℤ) ^ (L + 1) * (c * ((4 : ℤ) ^ M - (3 : ℤ) ^ M)) := by
    have hpow : (2 : ℤ) ^ (L + 1) = 2 * (2 : ℤ) ^ L := by rw [pow_succ']
    dsimp [D]; rw [hpow]; linarith
  have hD_m : D * (x0 - c) = (3 : ℤ) ^ M * (2 * c * ((3 : ℤ) ^ L - (2 : ℤ) ^ L)) := by
    dsimp [D]; linarith
  have hcop2 : IsCoprime ((2 : ℤ) ^ (L + 1)) D := by
    have h23 : IsCoprime ((2 : ℤ) ^ (L + 1)) ((3 : ℤ) ^ (L + M)) :=
      (show IsCoprime (2 : ℤ) 3 by decide).pow
    have h2_dvd : ((2 : ℤ) ^ (L + 1)) ∣ (2 : ℤ) ^ (L + 2 * M) :=
      pow_dvd_pow (2 : ℤ) (by omega)
    rcases h2_dvd with ⟨t, ht⟩
    have hneg : IsCoprime ((2 : ℤ) ^ (L + 1)) (-(3 : ℤ) ^ (L + M)) := h23.neg_right
    have hDeq : D = -(3 : ℤ) ^ (L + M) + t * (2 : ℤ) ^ (L + 1) := by dsimp [D]; linarith
    rcases hneg with ⟨a, b, hab⟩
    exact ⟨a - b * t, b, by rw [hDeq]; linear_combination hab⟩
  have hcop3 : IsCoprime ((3 : ℤ) ^ M) D := by
    have h32 : IsCoprime ((3 : ℤ) ^ M) ((2 : ℤ) ^ (L + 2 * M)) :=
      (show IsCoprime (3 : ℤ) 2 by decide).pow
    have h3_dvd : ((3 : ℤ) ^ M) ∣ (3 : ℤ) ^ (L + M) :=
      pow_dvd_pow (3 : ℤ) (by omega)
    rcases h3_dvd with ⟨t, ht⟩
    have hDeq : D = (2 : ℤ) ^ (L + 2 * M) + (-t) * (3 : ℤ) ^ M := by dsimp [D]; linarith
    rcases h32 with ⟨a, b, hab⟩
    exact ⟨a + b * t, b, by rw [hDeq]; linear_combination hab⟩
  have hdvd2 : ((2 : ℤ) ^ (L + 1)) ∣ (x0 + c) :=
    hcop2.dvd_of_dvd_mul_left ⟨c * ((4 : ℤ) ^ M - (3 : ℤ) ^ M), hD_p⟩
  have hdvd3 : ((3 : ℤ) ^ M) ∣ (x0 - c) :=
    hcop3.dvd_of_dvd_mul_left ⟨2 * c * ((3 : ℤ) ^ L - (2 : ℤ) ^ L), hD_m⟩
  rcases hdvd2 with ⟨q, hq⟩
  rcases hdvd3 with ⟨u, hu⟩
  have hq_eq : D * q = c * ((4 : ℤ) ^ M - (3 : ℤ) ^ M) := by
    have hne : (2 : ℤ) ^ (L + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    calc (2 : ℤ) ^ (L + 1) * (D * q) = D * ((2 : ℤ) ^ (L + 1) * q) := by ring
      _ = D * (x0 + c) := by rw [hq]
      _ = (2 : ℤ) ^ (L + 1) * (c * ((4 : ℤ) ^ M - (3 : ℤ) ^ M)) := hD_p
  have hu_eq : D * u = 2 * c * ((3 : ℤ) ^ L - (2 : ℤ) ^ L) := by
    have hne : (3 : ℤ) ^ M ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    calc (3 : ℤ) ^ M * (D * u) = D * ((3 : ℤ) ^ M * u) := by ring
      _ = D * (x0 - c) := by rw [hu]
      _ = (3 : ℤ) ^ M * (2 * c * ((3 : ℤ) ^ L - (2 : ℤ) ^ L)) := hD_m
  refine ⟨⟨q, hq⟩, ⟨u, hu⟩, ⟨q, u, hq, hu, by linarith, hq_eq, hu_eq⟩, ?_⟩
  intro hc_pos hcx
  have hq_pos : 1 ≤ q := by
    have hpos : (0 : ℤ) < (2 : ℤ) ^ (L + 1) * q := by linarith
    have h2pos : (0 : ℤ) < (2 : ℤ) ^ (L + 1) := by positivity
    nlinarith
  have hu_pos : 1 ≤ u := by
    have hpos : (0 : ℤ) < (3 : ℤ) ^ M * u := by linarith
    have h3pos : (0 : ℤ) < (3 : ℤ) ^ M := by positivity
    nlinarith
  have h2pos : (0 : ℤ) < (2 : ℤ) ^ (L + 1) := by positivity
  have h3pos : (0 : ℤ) < (3 : ℤ) ^ M := by positivity
  exact max_le (by nlinarith) (by nlinarith)

/-! ## 2. Elementary All-`L` `(1^L, 2^1)` & All-`M` `(1^2, 2^M)` Exclusions -/

/-- **All-`L` `(1^L, 2^1)` Positive `3x + 1` Cycle Exclusion vs. `3x - 1@5`.** -/
theorem v1_run_one_step_v2_no_pos_3x1_cycle_vs_3xm1_five :
    (∀ (L : ℕ) (x0 : ℤ), 1 ≤ L → 1 ≤ x0 →
      (2 : ℤ) ^ (L + 2 * 1) * (x0 + 1) ≠
        (3 : ℤ) ^ (L + 1) * (x0 + 1) +
          2 * (1 : ℤ) * (2 : ℤ) ^ L * ((4 : ℤ) ^ 1 - (3 : ℤ) ^ 1)) ∧
    ((2 : ℤ) ^ (1 + 2 * 1) * (5 + (-1 : ℤ)) =
      (3 : ℤ) ^ (1 + 1) * (5 + (-1 : ℤ)) +
        2 * (-1 : ℤ) * (2 : ℤ) ^ 1 * ((4 : ℤ) ^ 1 - (3 : ℤ) ^ 1)) := by
  constructor
  · intro L x0 hL hx0 heq
    have hlt : (2 : ℤ) ^ (L + 2) < (3 : ℤ) ^ (L + 1) := by
      clear heq hx0 x0
      induction L, hL using Nat.le_induction with
      | base => norm_num
      | succ k _ ih =>
          calc (2 : ℤ) ^ (k + 1 + 2) = 2 * (2 : ℤ) ^ (k + 2) := by rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']
            _ < 2 * (3 : ℤ) ^ (k + 1) := by linarith
            _ < 3 * (3 : ℤ) ^ (k + 1) := by
                have : (0 : ℤ) < (3 : ℤ) ^ (k + 1) := by positivity
                linarith
            _ = (3 : ℤ) ^ (k + 1 + 1) := by rw [← pow_succ']
    have h2pos : (0 : ℤ) < (2 : ℤ) ^ L := by positivity
    have hxpos : (0 : ℤ) < x0 + 1 := by linarith
    have heq' : (2 : ℤ) ^ (L + 2) * (x0 + 1) = (3 : ℤ) ^ (L + 1) * (x0 + 1) + 2 * (2 : ℤ) ^ L := by
      simpa using heq
    nlinarith
  · norm_num

/-- **All-`M` `(1^2, 2^M)` Positive `3x + 1` Cycle Exclusion.** -/
theorem two_step_v1_v2_run_no_pos_3x1_cycle :
    ∀ (M : ℕ) (x0 : ℤ), 1 ≤ M → 1 ≤ x0 →
      (2 : ℤ) ^ (2 + 2 * M) * (x0 + 1) ≠
        (3 : ℤ) ^ (2 + M) * (x0 + 1) +
          2 * (1 : ℤ) * (2 : ℤ) ^ 2 * ((4 : ℤ) ^ M - (3 : ℤ) ^ M) := by
  intro M x0 hM hx0 heq
  have h4 : (2 : ℤ) ^ (2 * M) = (4 : ℤ) ^ M := by rw [pow_mul]; norm_num
  have h2p : (2 : ℤ) ^ (2 + 2 * M) = 4 * (4 : ℤ) ^ M := by rw [pow_add, h4]; norm_num
  have h3p : (3 : ℤ) ^ (2 + M) = 9 * (3 : ℤ) ^ M := by rw [pow_add]; norm_num
  rw [h2p, h3p] at heq
  set D : ℤ := 4 * (4 : ℤ) ^ M - 9 * (3 : ℤ) ^ M
  have hD_eq : D * (x0 + 1) = 8 * ((4 : ℤ) ^ M - (3 : ℤ) ^ M) := by dsimp [D]; linarith
  have hcop : IsCoprime (8 : ℤ) D := by
    have h4dvd : (8 : ℤ) ∣ 4 * (4 : ℤ) ^ M := by
      have hMsplit : (4 : ℤ) ^ M = 4 * (4 : ℤ) ^ (M - 1) := by
        calc (4 : ℤ) ^ M = (4 : ℤ) ^ ((M - 1) + 1) := by congr 1; omega
          _ = 4 * (4 : ℤ) ^ (M - 1) := pow_succ' 4 (M - 1)
      rw [hMsplit]; exact ⟨2 * (4 : ℤ) ^ (M - 1), by ring⟩
    have h89 : IsCoprime (8 : ℤ) (-(9 * (3 : ℤ) ^ M)) := by
      have hpow : IsCoprime ((2 : ℤ) ^ 3) ((3 : ℤ) ^ (M + 2)) :=
        (show IsCoprime (2 : ℤ) 3 by decide).pow
      rw [show (2 : ℤ) ^ 3 = 8 by norm_num,
        show (3 : ℤ) ^ (M + 2) = 9 * (3 : ℤ) ^ M by rw [pow_add]; ring] at hpow
      exact hpow.neg_right
    rcases h4dvd with ⟨t, ht⟩
    rcases h89 with ⟨a, b, hab⟩
    exact ⟨a - b * t, b, by dsimp [D]; linear_combination hab + b * ht⟩
  rcases hcop.dvd_of_dvd_mul_left ⟨(4 : ℤ) ^ M - (3 : ℤ) ^ M, hD_eq⟩ with ⟨q, hq⟩
  have hq_pos : 1 ≤ q := by omega
  have hq_eq : D * q = (4 : ℤ) ^ M - (3 : ℤ) ^ M := by
    apply mul_left_cancel₀ (by norm_num : (8 : ℤ) ≠ 0)
    calc (8 : ℤ) * (D * q) = D * (8 * q) := by ring
      _ = D * (x0 + 1) := by rw [hq]
      _ = 8 * ((4 : ℤ) ^ M - (3 : ℤ) ^ M) := hD_eq
  have hcases : M = 1 ∨ M = 2 ∨ M = 3 ∨ 4 ≤ M := by omega
  rcases hcases with rfl | rfl | rfl | hM4
  · dsimp [D] at hq_eq; norm_num at hq_eq; omega
  · dsimp [D] at hq_eq; omega
  · dsimp [D] at hq_eq; norm_num at hq_eq; omega
  · have hgt : 8 * (3 : ℤ) ^ M < 3 * (4 : ℤ) ^ M := by
      clear hq_eq hD_eq hcop hq hq_pos heq hM hx0 x0 q D h4 h2p h3p
      induction M, hM4 using Nat.le_induction with
      | base => norm_num
      | succ k _ ih =>
          calc 8 * (3 : ℤ) ^ (k + 1) = 3 * (8 * (3 : ℤ) ^ k) := by rw [pow_succ]; ring
            _ < 3 * (3 * (4 : ℤ) ^ k) := by linarith
            _ < 4 * (3 * (4 : ℤ) ^ k) := by
                have : (0 : ℤ) < (4 : ℤ) ^ k := by positivity
                linarith
            _ = 3 * (4 : ℤ) ^ (k + 1) := by rw [pow_succ]; ring
    have hgap : (4 : ℤ) ^ M - (3 : ℤ) ^ M < D := by dsimp [D]; linarith
    have hD_pos : 0 < D := by
      have : (3 : ℤ) ^ M < (4 : ℤ) ^ M := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
      linarith
    nlinarith

/-! ## 3. Inductive `k`-Pair `00`-Free Block-Horner Telescoping Identity -/

/-- Cumulative halving count `S_k = ∑_{i < k} (L_i + 2 M_i)`. -/
def multiPairHalvingSum (L M : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => multiPairHalvingSum L M k + (L k + 2 * M k)

/-- Cumulative odd-step count `N_k = ∑_{i < k} (L_i + M_i)`. -/
def multiPairStepSum (L M : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => multiPairStepSum L M k + (L k + M k)

/-- Cumulative block-Horner impulse accumulator `B_k(L, M)`. -/
def multiPairImpulseAccum (L M : ℕ → ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 =>
      (3 : ℤ) ^ (L k + M k) * multiPairImpulseAccum L M k +
        (2 : ℤ) ^ (multiPairHalvingSum L M k + L k) * ((4 : ℤ) ^ (M k) - (3 : ℤ) ^ (M k))

/-- **Inductive `k`-Pair `00`-Free Block-Horner Telescoping Identity (`∀ k : ℕ`).** -/
theorem zeroZeroFreeMultiPair_block_horner_identity (c : ℤ) (L M : ℕ → ℕ) (y : ℕ → ℤ) :
    ∀ k : ℕ,
      (∀ i < k,
        (2 : ℤ) ^ (L i + 2 * M i) * (y (i + 1) + c) =
          (3 : ℤ) ^ (L i + M i) * (y i + c) +
            2 * c * (2 : ℤ) ^ (L i) * ((4 : ℤ) ^ (M i) - (3 : ℤ) ^ (M i))) →
      (2 : ℤ) ^ (multiPairHalvingSum L M k) * (y k + c) =
        (3 : ℤ) ^ (multiPairStepSum L M k) * (y 0 + c) +
          2 * c * multiPairImpulseAccum L M k
  | 0, _ => by simp [multiPairHalvingSum, multiPairStepSum, multiPairImpulseAccum]
  | k + 1, hsteps => by
      have ih := zeroZeroFreeMultiPair_block_horner_identity c L M y k
        (fun i hi => hsteps i (by omega))
      have hlast := hsteps k (by omega)
      simp only [multiPairHalvingSum, multiPairStepSum, multiPairImpulseAccum]
      rw [pow_add (2 : ℤ) (multiPairHalvingSum L M k) (L k + 2 * M k),
        pow_add (3 : ℤ) (multiPairStepSum L M k) (L k + M k)]
      calc (2 : ℤ) ^ (multiPairHalvingSum L M k) * (2 : ℤ) ^ (L k + 2 * M k) * (y (k + 1) + c)
          = (2 : ℤ) ^ (multiPairHalvingSum L M k) * ((2 : ℤ) ^ (L k + 2 * M k) * (y (k + 1) + c)) := by
              ring
        _ = (2 : ℤ) ^ (multiPairHalvingSum L M k) *
              ((3 : ℤ) ^ (L k + M k) * (y k + c) +
                2 * c * (2 : ℤ) ^ (L k) * ((4 : ℤ) ^ (M k) - (3 : ℤ) ^ (M k))) := by rw [hlast]
        _ = (3 : ℤ) ^ (L k + M k) * ((2 : ℤ) ^ (multiPairHalvingSum L M k) * (y k + c)) +
              2 * c * ((2 : ℤ) ^ (multiPairHalvingSum L M k) * (2 : ℤ) ^ (L k)) *
                ((4 : ℤ) ^ (M k) - (3 : ℤ) ^ (M k)) := by ring
        _ = (3 : ℤ) ^ (L k + M k) *
              ((3 : ℤ) ^ (multiPairStepSum L M k) * (y 0 + c) +
                2 * c * multiPairImpulseAccum L M k) +
              2 * c * (2 : ℤ) ^ (multiPairHalvingSum L M k + L k) *
                ((4 : ℤ) ^ (M k) - (3 : ℤ) ^ (M k)) := by
              rw [ih, pow_add (2 : ℤ) (multiPairHalvingSum L M k) (L k)]
        _ = (3 : ℤ) ^ (multiPairStepSum L M k) * (3 : ℤ) ^ (L k + M k) * (y 0 + c) +
              2 * c * ((3 : ℤ) ^ (L k + M k) * multiPairImpulseAccum L M k +
                (2 : ℤ) ^ (multiPairHalvingSum L M k + L k) *
                  ((4 : ℤ) ^ (M k) - (3 : ℤ) ^ (M k))) := by ring

/-! ## 4. Principal Declaration `#631` -/

/-- **Principal Theorem `#631`:** Infinite-horizon `d`-periodic multiplier Kirchhoff algebra
(consistency with `#625`, `r`-step rank-`≤ 1` collapse, degree-`r` resolvent, and strict
root-of-unity halving-time contraction), composite-modulus cross-prime Kirchhoff collapse &
unique uniform mod-`q` equilibrium (vs. Foil-3 split), and `00`-free `{2, 3}`-Pillai dual
divisibility lock, `(1^L, 2^1)` / `(1^2, 2^M)` exclusions, and `k`-pair block-Horner law
(`collatz_conjecture_closed = false`). -/
theorem periodic_cross_prime_kirchhoff_and_multi_pair_pillai_core :
    (∀ (p d r : ℕ) (_hp : Nat.Prime p) (_hp2 : p ≠ 2) (c : ℤ) (_hc : c % (p : ℤ) ≠ 0)
        (s : ℝ) (_hs : 0 < s) (_hd : 1 ≤ d) (_hr : 1 ≤ r) (ψ : ℕ → ℝ)
        (_hψ : ∀ a, ψ (a + d) = ψ a) (f : ℕ → ℝ) (y : ℕ),
      ((primePeriodicStepOp p c s d r ψ)^[r] f) y =
        ((primePeriodicStepOp p c s d r ψ)^[r] (fun _ => 1) y) * primeCoprimeMean p r f ∧
      ((primePeriodicStepOp p c s d r ψ)^[r + 1] f) y =
        primePeriodicEigenval p s d ψ * ((primePeriodicStepOp p c s d r ψ)^[r] f) y ∧
      (primePeriodicEigenval p s d ψ ≠ 1 →
        primePeriodicResolventOp p c s d r ψ f y -
          primePeriodicStepOp p c s d r ψ (primePeriodicResolventOp p c s d r ψ f) y = f y ∧
        primePeriodicResolventOp p c s d r ψ
          (fun x => f x - primePeriodicStepOp p c s d r ψ f x) y = f y)) ∧
    (∀ (p d k : ℕ) (_hp : 0 < p) (_hd : 2 ≤ d) (_hk1 : 1 ≤ k) (_hk2 : k < d),
      let θ : ℝ := 2 * Real.pi * (k : ℝ) / (d : ℝ)
      (primePeriodicEigenval p 1 d (fun a => Real.cos ((a : ℝ) * θ))) ^ 2 +
        (primePeriodicEigenval p 1 d (fun a => Real.sin ((a : ℝ) * θ))) ^ 2 =
          1 / (5 - 4 * Real.cos θ) ∧
        1 / (5 - 4 * Real.cos θ) < 1) ∧
    (∀ (p : ℕ) (_hp : 0 < p), primePeriodicEigenval p 1 2 (fun a => (-1 : ℝ) ^ a) = -1 / 3) ∧
    (∀ (p q r : ℕ) [NeZero q] (_hp : Nat.Prime p) (_hp2 : p ≠ 2) (_hq3 : 3 ≤ q)
        (hpq : Nat.Coprime p q) (_h2q : Nat.Coprime 2 q)
        (c : ℤ) (_hr : 1 ≤ r) (_hc : c % (p : ℤ) ≠ 0),
      (∀ (f : ℕ → ZMod q → ℝ) (u : ℕ) (v : ZMod q),
        ((crossPrimeKirchhoffOp p q hpq c 1 r)^[r] f) u v =
          ((crossPrimeKirchhoffOp p q hpq c 1 r)^[r] (crossPrimeModQProj p q r f)) u v) ∧
      (∀ (f : ℕ → ZMod q → ℝ) (v : ZMod q),
        primeCoprimeMean p r (fun u => crossPrimeKirchhoffOp p q hpq c 1 r f u v) =
          reducedModQKirchhoffOp p q hpq c 1
            (fun v' => primeCoprimeMean p r (fun u' => f u' v')) v) ∧
      (IsUnit (c : ZMod q) →
        ∀ f : ℕ → ZMod q → ℝ,
          (∀ u v, crossPrimeKirchhoffOp p q hpq c 1 r f u v = f u v) →
          ∀ u v, f u v = primeCoprimeMean p r (fun u' => f u' 0) * primeKirchhoffWeight p c 1 r u) ∧
      ((c : ZMod q) = 0 →
        ∀ u v,
          crossPrimeKirchhoffOp p q hpq c 1 r
            (fun u' v' => (if v' = 0 then (1 : ℝ) else 0) * primeKirchhoffWeight p c 1 r u') u v =
            (if v = 0 then (1 : ℝ) else 0) * primeKirchhoffWeight p c 1 r u ∧
          crossPrimeKirchhoffOp p q hpq c 1 r
            (fun u' v' => (if v' ≠ 0 then (1 : ℝ) else 0) * primeKirchhoffWeight p c 1 r u') u v =
            (if v ≠ 0 then (1 : ℝ) else 0) * primeKirchhoffWeight p c 1 r u)) ∧
    (∀ (L M : ℕ) (_hL : 1 ≤ L) (_hM : 1 ≤ M) (c x0 : ℤ),
      (2 : ℤ) ^ (L + 2 * M) * (x0 + c) =
        (3 : ℤ) ^ (L + M) * (x0 + c) + 2 * c * (2 : ℤ) ^ L * ((4 : ℤ) ^ M - (3 : ℤ) ^ M) →
      (2 : ℤ) ^ (L + 2 * M) * (x0 - c) =
        (3 : ℤ) ^ (L + M) * (x0 - c) + 2 * c * (3 : ℤ) ^ M * ((3 : ℤ) ^ L - (2 : ℤ) ^ L) →
      ((2 : ℤ) ^ (L + 1)) ∣ (x0 + c) ∧ ((3 : ℤ) ^ M) ∣ (x0 - c)) ∧
    (∀ (L : ℕ) (x0 : ℤ), 1 ≤ L → 1 ≤ x0 →
      (2 : ℤ) ^ (L + 2 * 1) * (x0 + 1) ≠
        (3 : ℤ) ^ (L + 1) * (x0 + 1) + 2 * (1 : ℤ) * (2 : ℤ) ^ L * ((4 : ℤ) ^ 1 - (3 : ℤ) ^ 1)) ∧
    (∀ (M : ℕ) (x0 : ℤ), 1 ≤ M → 1 ≤ x0 →
      (2 : ℤ) ^ (2 + 2 * M) * (x0 + 1) ≠
        (3 : ℤ) ^ (2 + M) * (x0 + 1) + 2 * (1 : ℤ) * (2 : ℤ) ^ 2 * ((4 : ℤ) ^ M - (3 : ℤ) ^ M)) ∧
    (∀ (c : ℤ) (L M : ℕ → ℕ) (y : ℕ → ℤ) (k : ℕ),
      (∀ i < k,
        (2 : ℤ) ^ (L i + 2 * M i) * (y (i + 1) + c) =
          (3 : ℤ) ^ (L i + M i) * (y i + c) +
            2 * c * (2 : ℤ) ^ (L i) * ((4 : ℤ) ^ (M i) - (3 : ℤ) ^ (M i))) →
      (2 : ℤ) ^ (multiPairHalvingSum L M k) * (y k + c) =
        (3 : ℤ) ^ (multiPairStepSum L M k) * (y 0 + c) +
          2 * c * multiPairImpulseAccum L M k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    v1_run_one_step_v2_no_pos_3x1_cycle_vs_3xm1_five.1,
    two_step_v1_v2_run_no_pos_3x1_cycle,
    zeroZeroFreeMultiPair_block_horner_identity⟩
  · intro p d r hp hp2 c hc s hs hd hr ψ hψ f y
    exact ⟨primePeriodicStepOp_iterate_r_eq_rank_le_one hp hp2 hr hc ψ f y,
      primePeriodicStepOp_iterate_succ_eq_smul hp hp2 hs hd hr hc hψ f y,
      fun hlam =>
        ⟨primePeriodicResolventOp_right_inv hp hp2 hs hd hr hc hψ hlam f y,
          primePeriodicResolventOp_left_inv hp hp2 hs hd hr hc hψ hlam f y⟩⟩
  · intro p d k hp hd hk1 hk2
    exact primePeriodicEigenval_root_of_unity_lt_one hp hd hk1 hk2
  · intro p hp
    exact primePeriodicEigenval_alt_d2_eq hp
  · intro p q r _ hp hp2 hq3 hpq h2q c hr hc
    exact ⟨fun f u v => crossPrimeKirchhoffOp_iterate_collapse hp hp2 hpq hc hr f u v,
      fun f v => primeCoprimeMean_crossPrimeKirchhoffOp_eq hp hp2 (by omega) hpq h2q one_pos hr hc f v,
      fun hunit f hfix u v =>
        crossPrimeKirchhoffOp_fixed_unique_uniform hp hp2 hq3 hpq h2q hr hc hunit hfix u v,
      fun hc0 u v =>
        crossPrimeKirchhoffOp_foil3_zero_split hp hp2 (by omega) hpq h2q hr hc hc0 u v⟩
  · intro L M hL hM c x0 hp hm
    have h := zeroZeroFreeOnePair_pillai_dual_divisibility_lock hL hM c x0 hp hm
    exact ⟨h.1, h.2.1⟩

end CollatzAnalytic.PeriodicCrossPrimeAndMultiPairPillaiCore

-- APAF Bioinformatics | PeriodicCrossPrimeAndMultiPairPillaiCore.lean | Approved | 2026-12-24
