/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.FixedTotalShellDeadCosetBase
import CollatzAnalytic.FixedTotalShellCosetRecursionBase
import Mathlib.Tactic

/-!
# Four-Regime Fixed-Total Shell Phase Dichotomy and `SB #763` Core (`SB #763`, File 4)

Unconditional formalisation (no additional axioms beyond Mathlib's standard axioms, zero `sorry`,
zero `native_decide`, zero `maxHeartbeats` overrides) closing the `SB #763` Track 1 (`F2-A` &
`F2-B`) formalisation with sharp four-regime exponential shell discrimination and non-vacuous
Artin-primitive witnesses:

1. **Elementary binomial envelopes (`choose_mul_lower_bound`, `choose_mul_upper_bound`,
   `choose_pred_mul_bounds`):** self-contained max-term and single-term binomial bounds without
   Stirling's formula.
2. **Unfrozen-regime exponential Poisson-baseline contraction (`shellRandPrimL2Sq` → `0`):**
   - `p = 3`, central slope `s = 2 n`: `≤ (8 (2 n + 1) / 9) * (3 / 4)^n → 0`.
   - `p = 3`, subcritical slope `s = 3 n`: `≤ (4 (3 n + 1) / 3) * (4 / 9)^n → 0`.
   - `p = 5`, `p5_twin` off-central slope `n = 4 k, s = 11 k` (`γ = 2.75 ≈ μ_{s_*(5)} = 2.7539`):
     `≤ (44 (11 k + 1) / 25) * (131766880000 / 285311670611)^k → 0`, contrasting sharply with
     `SB #731`'s mixture `L²` divergence (`q_*(5) < 2`).
3. **Frozen-regime unconditional `L²` blow-up and zero-mass obstruction:**
   - Integrality lower bound `shellFullL2Sq p c n s ≥ φ(p^n) / choose(s - 1, n - 1)` and
     pigeonhole dead-unit existence whenever `choose(s - 1, n - 1) < φ(p^n)`.
   - Frozen `(5, 1)` (`s = 2 n`): `shellFullL2Sq 5 c n (2 n) ≥ (8 / 5) * (5 / 4)^n → +∞` and
     permanent zero-mass residue for every `n ≥ 1`.
   - Frozen `(3, 2)` (`n = 3 k, s = 4 k`): `shellFullL2Sq 3 c (3 k) (4 k) ≥ (8 / 9) * (729 / 256)^k → +∞`
     and permanent zero-mass residue for every `k ≥ 1`.
4. **Principal `SB #763` bundle (`sb763_fixed_total_shell_dead_coset_and_anticluster_core`):**
   assembles zero-Jacobian conditioning, non-primitive-root dead-coset vanishing and unit-circle
   locking, exact `n = 2` closed-form anti-clustering, all-`n` coset-orthogonal diagonal
   `p`-cancellation and short-excess Poisson identity, sharp four-regime discrimination, and
   explicit Artin-primitive witnesses for `p = 3` and `p = 5`.

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`.
-/

namespace CollatzAnalytic

open Finset Filter
open scoped BigOperators Topology

/-! ## Section 1: Elementary Binomial Lower/Upper Envelopes and Exponential Limits -/

private lemma binom_term_le_peak (a b k : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∀ j ≤ (a + b) * k,
      (Nat.choose ((a + b) * k) j : ℝ) * (a : ℝ) ^ j * (b : ℝ) ^ ((a + b) * k - j) ≤
        (Nat.choose ((a + b) * k) (a * k) : ℝ) * (a : ℝ) ^ (a * k) * (b : ℝ) ^ (b * k) := by
  set N := (a + b) * k
  set t : ℕ → ℝ := fun j => (Nat.choose N j : ℝ) * (a : ℝ) ^ j * (b : ℝ) ^ (N - j)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hstep : ∀ j < N, ((j + 1 : ℕ) : ℝ) * (b : ℝ) * t (j + 1) =
      ((N - j : ℕ) : ℝ) * (a : ℝ) * t j := fun j hj => by
    dsimp only [t]
    have hch : (j + 1) * Nat.choose N (j + 1) = (N - j) * Nat.choose N j := by
      have h2 := Nat.choose_succ_right_eq N j
      linarith
    have hchR : ((j + 1 : ℕ) : ℝ) * (Nat.choose N (j + 1) : ℝ) =
        ((N - j : ℕ) : ℝ) * (Nat.choose N j : ℝ) := by exact_mod_cast hch
    have hpow_a : (a : ℝ) ^ (j + 1) = (a : ℝ) * (a : ℝ) ^ j := pow_succ' (a : ℝ) j
    have hpow_b : (b : ℝ) ^ (N - j) = (b : ℝ) * (b : ℝ) ^ (N - (j + 1)) := by
      rw [show N - j = (N - (j + 1)) + 1 by omega, pow_succ']
    calc ((j + 1 : ℕ) : ℝ) * (b : ℝ) *
          ((Nat.choose N (j + 1) : ℝ) * (a : ℝ) ^ (j + 1) * (b : ℝ) ^ (N - (j + 1)))
        = (((j + 1 : ℕ) : ℝ) * (Nat.choose N (j + 1) : ℝ)) * (a : ℝ) ^ (j + 1) *
            ((b : ℝ) * (b : ℝ) ^ (N - (j + 1))) := by ring
      _ = (((N - j : ℕ) : ℝ) * (Nat.choose N j : ℝ)) * ((a : ℝ) * (a : ℝ) ^ j) *
            (b : ℝ) ^ (N - j) := by rw [hchR, hpow_a, ← hpow_b]
      _ = ((N - j : ℕ) : ℝ) * (a : ℝ) *
            ((Nat.choose N j : ℝ) * (a : ℝ) ^ j * (b : ℝ) ^ (N - j)) := by ring
  have hup : ∀ j ≤ a * k, t j ≤ t (a * k) := by
    intro j hj
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
    induction d generalizing j with
    | zero => rw [show j = a * k by omega]
    | succ d ih =>
      have hj_lt : j < a * k := by omega
      have hj_lt_N : j < N := by dsimp only [N]; nlinarith
      have hjb_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) * (b : ℝ) := by positivity
      have hcoef : (j + 1) * b ≤ (N - j) * a := by
        have hN : N = a * k + b * k := by dsimp only [N]; ring
        have h1 : (j + 1) * b + j * a ≤ a * k * b + a * k * a := by nlinarith
        have h2 : (N - j) * a + j * a = N * a := by
          rw [← add_mul, Nat.sub_add_cancel hj_lt_N.le]
        nlinarith
      have hcoefR : ((j + 1 : ℕ) : ℝ) * (b : ℝ) ≤ ((N - j : ℕ) : ℝ) * (a : ℝ) := by
        exact_mod_cast hcoef
      have htj_nn : 0 ≤ t j := by dsimp only [t]; positivity
      have hmul : ((j + 1 : ℕ) : ℝ) * (b : ℝ) * t j ≤ ((j + 1 : ℕ) : ℝ) * (b : ℝ) * t (j + 1) := by
        rw [hstep j hj_lt_N]; exact mul_le_mul_of_nonneg_right hcoefR htj_nn
      exact (le_of_mul_le_mul_left hmul hjb_pos).trans (ih (j + 1) (by omega) (by omega))
  have hdown : ∀ d, a * k + d ≤ N → t (a * k + d) ≤ t (a * k) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hdN
      have hj_lt_N : a * k + d < N := by omega
      have hjb_pos : (0 : ℝ) < ((a * k + d + 1 : ℕ) : ℝ) * (b : ℝ) := by positivity
      have hcoef : (N - (a * k + d)) * a ≤ (a * k + d + 1) * b := by
        have hN : N = a * k + b * k := by dsimp only [N]; ring
        have h2 : (N - (a * k + d)) * a + (a * k + d) * a = N * a := by
          rw [← add_mul, Nat.sub_add_cancel hj_lt_N.le]
        nlinarith
      have hcoefR : ((N - (a * k + d) : ℕ) : ℝ) * (a : ℝ) ≤ ((a * k + d + 1 : ℕ) : ℝ) * (b : ℝ) := by
        exact_mod_cast hcoef
      have htj_nn : 0 ≤ t (a * k + d) := by dsimp only [t]; positivity
      have hmul : ((a * k + d + 1 : ℕ) : ℝ) * (b : ℝ) * t (a * k + d + 1) ≤
          ((a * k + d + 1 : ℕ) : ℝ) * (b : ℝ) * t (a * k + d) := by
        rw [hstep (a * k + d) hj_lt_N]; exact mul_le_mul_of_nonneg_right hcoefR htj_nn
      have hstep_le : t (a * k + (d + 1)) ≤ t (a * k + d) := by
        rw [show a * k + (d + 1) = a * k + d + 1 by omega]
        exact le_of_mul_le_mul_left hmul hjb_pos
      exact hstep_le.trans (ih (by omega))
  intro j hjN
  have hsub : N - a * k = b * k := by dsimp only [N]; rw [add_mul]; omega
  change t j ≤ (Nat.choose N (a * k) : ℝ) * (a : ℝ) ^ (a * k) * (b : ℝ) ^ (b * k)
  rw [← hsub]
  rcases le_total j (a * k) with hle | hge
  · exact hup j hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
    exact hdown d hjN

/-- Elementary max-term binomial lower bound (zero Stirling). -/
theorem choose_mul_lower_bound {a b k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (((a + b : ℝ) ^ (a + b)) / ((a : ℝ) ^ a * (b : ℝ) ^ b)) ^ k / (((a + b) * k + 1 : ℕ) : ℝ) ≤
      (Nat.choose ((a + b) * k) (a * k) : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hden_pos : (0 : ℝ) < (a : ℝ) ^ (a * k) * (b : ℝ) ^ (b * k) := by positivity
  have hN1_pos : (0 : ℝ) < (((a + b) * k + 1 : ℕ) : ℝ) := by positivity
  have hsum : ((a : ℝ) + (b : ℝ)) ^ ((a + b) * k) =
      ∑ j ∈ Finset.range ((a + b) * k + 1),
        (Nat.choose ((a + b) * k) j : ℝ) * (a : ℝ) ^ j * (b : ℝ) ^ ((a + b) * k - j) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hle : ((a : ℝ) + (b : ℝ)) ^ ((a + b) * k) ≤
      (((a + b) * k + 1 : ℕ) : ℝ) *
        ((Nat.choose ((a + b) * k) (a * k) : ℝ) * (a : ℝ) ^ (a * k) * (b : ℝ) ^ (b * k)) := by
    rw [hsum]
    calc ∑ j ∈ Finset.range ((a + b) * k + 1),
          (Nat.choose ((a + b) * k) j : ℝ) * (a : ℝ) ^ j * (b : ℝ) ^ ((a + b) * k - j)
        ≤ ∑ _j ∈ Finset.range ((a + b) * k + 1),
          ((Nat.choose ((a + b) * k) (a * k) : ℝ) * (a : ℝ) ^ (a * k) * (b : ℝ) ^ (b * k)) :=
            Finset.sum_le_sum fun j hj => binom_term_le_peak a b k ha hb j
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = (((a + b) * k + 1 : ℕ) : ℝ) *
          ((Nat.choose ((a + b) * k) (a * k) : ℝ) * (a : ℝ) ^ (a * k) * (b : ℝ) ^ (b * k)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hpow_rew : (((a + b : ℝ) ^ (a + b)) / ((a : ℝ) ^ a * (b : ℝ) ^ b)) ^ k =
      ((a : ℝ) + (b : ℝ)) ^ ((a + b) * k) / ((a : ℝ) ^ (a * k) * (b : ℝ) ^ (b * k)) := by
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  rw [hpow_rew, div_le_iff₀ hN1_pos, div_le_iff₀ hden_pos]
  linarith

/-- Elementary single-term binomial upper bound (zero Stirling). -/
theorem choose_mul_upper_bound {a b k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (Nat.choose ((a + b) * k) (a * k) : ℝ) ≤
      (((a + b : ℝ) ^ (a + b)) / ((a : ℝ) ^ a * (b : ℝ) ^ b)) ^ k := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hden_pos : (0 : ℝ) < (a : ℝ) ^ (a * k) * (b : ℝ) ^ (b * k) := by positivity
  have hsum : ((a : ℝ) + (b : ℝ)) ^ ((a + b) * k) =
      ∑ j ∈ Finset.range ((a + b) * k + 1),
        (Nat.choose ((a + b) * k) j : ℝ) * (a : ℝ) ^ j * (b : ℝ) ^ ((a + b) * k - j) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hmem : a * k ∈ Finset.range ((a + b) * k + 1) :=
    Finset.mem_range.mpr (by nlinarith)
  have hsub : (a + b) * k - a * k = b * k := by rw [add_mul]; omega
  have hsingle : (Nat.choose ((a + b) * k) (a * k) : ℝ) * (a : ℝ) ^ (a * k) * (b : ℝ) ^ (b * k) ≤
      ((a : ℝ) + (b : ℝ)) ^ ((a + b) * k) := by
    rw [hsum, ← hsub]
    exact Finset.single_le_sum
      (f := fun j => (Nat.choose ((a + b) * k) j : ℝ) * (a : ℝ) ^ j * (b : ℝ) ^ ((a + b) * k - j))
      (fun j _ => by positivity) hmem
  have hpow_rew : (((a + b : ℝ) ^ (a + b)) / ((a : ℝ) ^ a * (b : ℝ) ^ b)) ^ k =
      ((a : ℝ) + (b : ℝ)) ^ ((a + b) * k) / ((a : ℝ) ^ (a * k) * (b : ℝ) ^ (b * k)) := by
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  rw [hpow_rew, le_div_iff₀ hden_pos]
  linarith

/-- Exact identity relating `choose((a + b) * k - 1, a * k - 1)` to `choose((a + b) * k, a * k)`. -/
lemma choose_pred_mul_eq {a b k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : 1 ≤ k) :
    (Nat.choose ((a + b) * k - 1) (a * k - 1) : ℝ) =
      ((a : ℝ) / ((a : ℝ) + (b : ℝ))) * (Nat.choose ((a + b) * k) (a * k) : ℝ) := by
  have h1 : 1 ≤ a * k := Nat.mul_pos ha hk
  have h2 : 1 ≤ (a + b) * k := Nat.mul_pos (by omega) hk
  have hnat : ((a + b) * k) * Nat.choose ((a + b) * k - 1) (a * k - 1) =
      (a * k) * Nat.choose ((a + b) * k) (a * k) := by
    have h := Nat.add_one_mul_choose_eq ((a + b) * k - 1) (a * k - 1)
    rw [Nat.sub_add_cancel h2, Nat.sub_add_cancel h1] at h
    linarith
  have hR : (((a + b) * k : ℕ) : ℝ) * (Nat.choose ((a + b) * k - 1) (a * k - 1) : ℝ) =
      ((a * k : ℕ) : ℝ) * (Nat.choose ((a + b) * k) (a * k) : ℝ) := by exact_mod_cast hnat
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hab_pos : (0 : ℝ) < (a : ℝ) + (b : ℝ) := by
    have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  push_cast at hR
  field_simp [hab_pos.ne']
  nlinarith

/-- Self-contained exponential limit `C * (A * k + B) * r^k → 0` for `0 ≤ r < 1`. -/
lemma tendsto_linear_mul_pow_zero {C A B r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun k : ℕ => C * (A * (k : ℝ) + B) * r ^ k) atTop (nhds 0) := by
  have hpow : Tendsto (fun k : ℕ => r ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hlin : Tendsto (fun k : ℕ => (k : ℝ) * r ^ k) atTop (nhds 0) := by
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      rw [zero_pow (by omega), mul_zero]
    · set u : ℝ := 1 / r - 1
      have hu_pos : 0 < u := by
        dsimp only [u]; rw [sub_pos, lt_div_iff₀ hr_pos, one_mul]; exact hr1
      have h1u : 1 + u = 1 / r := by dsimp only [u]; ring
      have hdom : ∀ k : ℕ, 2 ≤ k → (k : ℝ) * r ^ k ≤ (2 / u ^ 2) / ((k : ℝ) - 1) := by
        intro k hk
        have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
          linarith [show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
        have hbin : (Nat.choose k 2 : ℝ) * u ^ 2 ≤ (1 + u) ^ k := by
          have hsum : (1 + u) ^ k = ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * u ^ j := by
            rw [add_comm, add_pow]; refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
          rw [hsum]
          exact Finset.single_le_sum
            (f := fun j => (Nat.choose k j : ℝ) * u ^ j)
            (fun j _ => by positivity) (Finset.mem_range.mpr (by omega))
        have hch2 : (Nat.choose k 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
          have hnat : 2 * Nat.choose k 2 = k * (k - 1) := Nat.choose_two_right k ▸
            Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
          have hR : (2 : ℝ) * (Nat.choose k 2 : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
            exact_mod_cast hnat
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hR
          linarith
        have hquad : (k : ℝ) * ((k : ℝ) - 1) * u ^ 2 / 2 ≤ (1 / r) ^ k := by
          rw [← h1u]; linarith [hch2 ▸ hbin]
        have hinv : (1 / r) ^ k = 1 / r ^ k := by rw [one_div, inv_pow, one_div]
        rw [hinv] at hquad
        have hrk_pos : 0 < r ^ k := pow_pos hr_pos k
        rw [le_div_iff₀ hk1]
        have hmul := (le_div_iff₀ hrk_pos).mp hquad
        have hu2_pos : 0 < u ^ 2 := by positivity
        rw [div_mul_eq_mul_div, le_div_iff₀ hu2_pos] at *
        nlinarith
      have hupper : Tendsto (fun k : ℕ => (2 / u ^ 2) / ((k : ℝ) - 1)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact squeeze_zero' (Eventually.of_forall fun k => by positivity)
        (by filter_upwards [eventually_ge_atTop 2] with k hk; exact hdom k hk) hupper
  have hcomb : Tendsto (fun k : ℕ => C * A * ((k : ℝ) * r ^ k) + C * B * r ^ k) atTop
      (nhds (C * A * 0 + C * B * 0)) :=
    (hlin.const_mul (C * A)).add (hpow.const_mul (C * B))
  simpa [mul_add, add_mul, mul_assoc, mul_left_comm, mul_comm] using hcomb

/-- Self-contained exponential blow-up `C * r^k → +∞` for `C > 0` and `r > 1`. -/
lemma tendsto_const_mul_pow_atTop {C r : ℝ} (hC : 0 < C) (hr : 1 < r) :
    Tendsto (fun k : ℕ => C * r ^ k) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt hr).const_mul_atTop hC

/-! ## Section 2: Unfrozen-Regime Exponential Poisson-Baseline Contraction -/

/-- **Unfrozen Regime 1 (`p = 3`, central `α = 1` shell `s = 2 n`):**
`shellRandPrimL2Sq 3 n (2 * n) ≤ (8 * (2 * n + 1) / 9) * (3 / 4)^n → 0`. -/
theorem shellRandPrimL2Sq_p3_central_tendsto_zero :
    (∀ n ≥ 2, shellRandPrimL2Sq 3 n (2 * n) ≤
      (8 / 9 : ℝ) * (2 * (n : ℝ) + 1) * (3 / 4 : ℝ) ^ n) ∧
    Tendsto (fun n : ℕ => shellRandPrimL2Sq 3 n (2 * n)) atTop (nhds 0) := by
  have hbound : ∀ n ≥ 2, shellRandPrimL2Sq 3 n (2 * n) ≤
      (8 / 9 : ℝ) * (2 * (n : ℝ) + 1) * (3 / 4 : ℝ) ^ n := by
    intro n hn
    have hlow := choose_mul_lower_bound (a := 1) (b := 1) (k := n) le_rfl le_rfl
    have hpred := choose_pred_mul_eq (a := 1) (b := 1) (k := n) le_rfl le_rfl (by omega)
    have hch_low : (4 : ℝ) ^ n / (2 * (2 * (n : ℝ) + 1)) ≤ (Nat.choose (2 * n - 1) (n - 1) : ℝ) := by
      have h2 : ((1 + 1) * n : ℕ) = 2 * n := by omega
      have h3 : (1 * n : ℕ) = n := one_mul n
      rw [h2, h3] at hlow hpred
      norm_num at hlow hpred
      have hdiv : (4 : ℝ) ^ n / (2 * (2 * (n : ℝ) + 1)) =
          (1 / 2 : ℝ) * ((4 : ℝ) ^ n / (2 * (n : ℝ) + 1)) := by field_simp
      rw [hpred, hdiv]
      exact mul_le_mul_of_nonneg_left hlow (by norm_num)
    have h3pow : (3 : ℝ) ^ (n - 2) = (3 : ℝ) ^ n / 9 := by
      have h1 : (3 : ℝ) ^ n = 9 * (3 : ℝ) ^ (n - 2) := by
        conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
        norm_num; ring
      linarith
    unfold shellRandPrimL2Sq
    have hnum : (((3 : ℕ) : ℝ) - 1) ^ 2 * ((3 : ℕ) : ℝ) ^ (n - 2) = (4 / 9 : ℝ) * (3 : ℝ) ^ n := by
      push_cast; rw [h3pow]; ring
    rw [hnum]
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ n / (2 * (2 * (n : ℝ) + 1)) := by positivity
    calc (4 / 9 : ℝ) * (3 : ℝ) ^ n / (Nat.choose (2 * n - 1) (n - 1) : ℝ)
        ≤ (4 / 9 : ℝ) * (3 : ℝ) ^ n / ((4 : ℝ) ^ n / (2 * (2 * (n : ℝ) + 1))) :=
            div_le_div_of_nonneg_left (by positivity) h4pos hch_low
      _ = (8 / 9 : ℝ) * (2 * (n : ℝ) + 1) * (3 / 4 : ℝ) ^ n := by
            rw [div_pow]; field_simp; ring
  refine ⟨hbound, ?_⟩
  exact squeeze_zero'
    (Eventually.of_forall fun n => by unfold shellRandPrimL2Sq; positivity)
    (by filter_upwards [eventually_ge_atTop 2] with n hn; exact hbound n hn)
    (tendsto_linear_mul_pow_zero (by norm_num) (by norm_num))

/-- **Unfrozen Regime 2 (`p = 3`, subcritical off-central shell `s = 3 n`):**
`shellRandPrimL2Sq 3 n (3 * n) ≤ (4 * (3 * n + 1) / 3) * (4 / 9)^n → 0`. -/
theorem shellRandPrimL2Sq_p3_subcrit_tendsto_zero :
    (∀ n ≥ 2, shellRandPrimL2Sq 3 n (3 * n) ≤
      (4 / 3 : ℝ) * (3 * (n : ℝ) + 1) * (4 / 9 : ℝ) ^ n) ∧
    Tendsto (fun n : ℕ => shellRandPrimL2Sq 3 n (3 * n)) atTop (nhds 0) := by
  have hbound : ∀ n ≥ 2, shellRandPrimL2Sq 3 n (3 * n) ≤
      (4 / 3 : ℝ) * (3 * (n : ℝ) + 1) * (4 / 9 : ℝ) ^ n := by
    intro n hn
    have hlow := choose_mul_lower_bound (a := 1) (b := 2) (k := n) le_rfl (by omega)
    have hpred := choose_pred_mul_eq (a := 1) (b := 2) (k := n) le_rfl (by omega) (by omega)
    have hch_low : (27 / 4 : ℝ) ^ n / (3 * (3 * (n : ℝ) + 1)) ≤
        (Nat.choose (3 * n - 1) (n - 1) : ℝ) := by
      have h2 : ((1 + 2) * n : ℕ) = 3 * n := by omega
      have h3 : (1 * n : ℕ) = n := one_mul n
      rw [h2, h3] at hlow hpred
      norm_num at hlow hpred
      have hdiv : (27 / 4 : ℝ) ^ n / (3 * (3 * (n : ℝ) + 1)) =
          (1 / 3 : ℝ) * ((27 / 4 : ℝ) ^ n / (3 * (n : ℝ) + 1)) := by field_simp
      rw [hpred, hdiv]
      exact mul_le_mul_of_nonneg_left hlow (by norm_num)
    have h3pow : (3 : ℝ) ^ (n - 2) = (3 : ℝ) ^ n / 9 := by
      have h1 : (3 : ℝ) ^ n = 9 * (3 : ℝ) ^ (n - 2) := by
        conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
        norm_num; ring
      linarith
    unfold shellRandPrimL2Sq
    have hnum : (((3 : ℕ) : ℝ) - 1) ^ 2 * ((3 : ℕ) : ℝ) ^ (n - 2) = (4 / 9 : ℝ) * (3 : ℝ) ^ n := by
      push_cast; rw [h3pow]; ring
    rw [hnum]
    have hden_pos : (0 : ℝ) < (27 / 4 : ℝ) ^ n / (3 * (3 * (n : ℝ) + 1)) := by positivity
    calc (4 / 9 : ℝ) * (3 : ℝ) ^ n / (Nat.choose (3 * n - 1) (n - 1) : ℝ)
        ≤ (4 / 9 : ℝ) * (3 : ℝ) ^ n / ((27 / 4 : ℝ) ^ n / (3 * (3 * (n : ℝ) + 1))) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hch_low
      _ = (4 / 3 : ℝ) * (3 * (n : ℝ) + 1) * (4 / 9 : ℝ) ^ n := by
            have hrat : (3 : ℝ) ^ n / (27 / 4 : ℝ) ^ n = (4 / 9 : ℝ) ^ n := by
              rw [← div_pow]; congr 1; norm_num
            calc (4 / 9 : ℝ) * (3 : ℝ) ^ n / ((27 / 4 : ℝ) ^ n / (3 * (3 * (n : ℝ) + 1)))
                = (4 / 3 : ℝ) * (3 * (n : ℝ) + 1) * ((3 : ℝ) ^ n / (27 / 4 : ℝ) ^ n) := by
                    field_simp; ring
              _ = (4 / 3 : ℝ) * (3 * (n : ℝ) + 1) * (4 / 9 : ℝ) ^ n := by rw [hrat]
  refine ⟨hbound, ?_⟩
  exact squeeze_zero'
    (Eventually.of_forall fun n => by unfold shellRandPrimL2Sq; positivity)
    (by filter_upwards [eventually_ge_atTop 2] with n hn; exact hbound n hn)
    (tendsto_linear_mul_pow_zero (by norm_num) (by norm_num))

/-- **Unfrozen Regime 3 (`p = 5`, `p5_twin` off-central shell `n = 4 k, s = 11 k`, slope `2.75`):**
`shellRandPrimL2Sq 5 (4 * k) (11 * k) ≤ (44 * (11 * k + 1) / 25) * (131766880000 / 285311670611)^k → 0`.
Whereas the unconditioned `p = 5` `s_*(5)` mixture diverges in `L²` (`SB #731`, `q_*(5) < 2`),
every fixed-total shell along the `p5_twin` mean slope has exponentially decaying Poisson baseline. -/
theorem shellRandPrimL2Sq_p5_twin_tendsto_zero :
    (∀ k ≥ 1, shellRandPrimL2Sq 5 (4 * k) (11 * k) ≤
      (44 / 25 : ℝ) * (11 * (k : ℝ) + 1) * (131766880000 / 285311670611 : ℝ) ^ k) ∧
    Tendsto (fun k : ℕ => shellRandPrimL2Sq 5 (4 * k) (11 * k)) atTop (nhds 0) := by
  have hbound : ∀ k ≥ 1, shellRandPrimL2Sq 5 (4 * k) (11 * k) ≤
      (44 / 25 : ℝ) * (11 * (k : ℝ) + 1) * (131766880000 / 285311670611 : ℝ) ^ k := by
    intro k hk
    have hlow := choose_mul_lower_bound (a := 4) (b := 7) (k := k) (by omega) (by omega)
    have hpred := choose_pred_mul_eq (a := 4) (b := 7) (k := k) (by omega) (by omega) hk
    have hch_low : (4 / 11 : ℝ) * ((285311670611 / 210827008 : ℝ) ^ k / (11 * (k : ℝ) + 1)) ≤
        (Nat.choose (11 * k - 1) (4 * k - 1) : ℝ) := by
      have h2 : ((4 + 7) * k : ℕ) = 11 * k := by omega
      rw [h2] at hlow hpred
      norm_num at hlow hpred
      rw [hpred]
      exact mul_le_mul_of_nonneg_left hlow (by norm_num)
    have h5pow : (5 : ℝ) ^ (4 * k - 2) = (625 : ℝ) ^ k / 25 := by
      have h1 : (5 : ℝ) ^ (4 * k) = 25 * (5 : ℝ) ^ (4 * k - 2) := by
        conv_lhs => rw [show 4 * k = (4 * k - 2) + 2 by omega, pow_add]
        norm_num; ring
      have h2 : (5 : ℝ) ^ (4 * k) = (625 : ℝ) ^ k := by
        rw [pow_mul]; norm_num
      linarith
    unfold shellRandPrimL2Sq
    have hnum : (((5 : ℕ) : ℝ) - 1) ^ 2 * ((5 : ℕ) : ℝ) ^ (4 * k - 2) = (16 / 25 : ℝ) * (625 : ℝ) ^ k := by
      push_cast; rw [h5pow]; ring
    rw [hnum]
    have hden_pos : (0 : ℝ) < (4 / 11 : ℝ) * ((285311670611 / 210827008 : ℝ) ^ k / (11 * (k : ℝ) + 1)) := by
      positivity
    calc (16 / 25 : ℝ) * (625 : ℝ) ^ k / (Nat.choose (11 * k - 1) (4 * k - 1) : ℝ)
        ≤ (16 / 25 : ℝ) * (625 : ℝ) ^ k /
            ((4 / 11 : ℝ) * ((285311670611 / 210827008 : ℝ) ^ k / (11 * (k : ℝ) + 1))) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hch_low
      _ = (44 / 25 : ℝ) * (11 * (k : ℝ) + 1) * (131766880000 / 285311670611 : ℝ) ^ k := by
            have hrat : (625 : ℝ) ^ k / (285311670611 / 210827008 : ℝ) ^ k =
                (131766880000 / 285311670611 : ℝ) ^ k := by
              rw [← div_pow]; congr 1; norm_num
            calc (16 / 25 : ℝ) * (625 : ℝ) ^ k /
                  ((4 / 11 : ℝ) * ((285311670611 / 210827008 : ℝ) ^ k / (11 * (k : ℝ) + 1)))
                = (44 / 25 : ℝ) * (11 * (k : ℝ) + 1) *
                    ((625 : ℝ) ^ k / (285311670611 / 210827008 : ℝ) ^ k) := by
                    field_simp; ring
              _ = (44 / 25 : ℝ) * (11 * (k : ℝ) + 1) * (131766880000 / 285311670611 : ℝ) ^ k := by
                    rw [hrat]
  refine ⟨hbound, ?_⟩
  exact squeeze_zero'
    (Eventually.of_forall fun k => by unfold shellRandPrimL2Sq; positivity)
    (by filter_upwards [eventually_ge_atTop 1] with k hk; exact hbound k hk)
    (tendsto_linear_mul_pow_zero (by norm_num) (by norm_num))

/-! ## Section 3: Integrality Blow-Up, Pigeonhole Dead Units, and Frozen Regimes -/

/-- **Integrality `L²` Lower Bound:** because integer counts satisfy `N(r) ≤ N(r)^2`, every
fixed-total shell satisfies `shellFullL2Sq p c n s ≥ φ(p^n) / choose(s - 1, n - 1)`. -/
theorem shellFullL2Sq_ge_phi_div_choose {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n s : ℕ} (hn : 1 ≤ n) (hns : n ≤ s) :
    (phiPPow p n : ℝ) / (Nat.choose (s - 1) (n - 1) : ℝ) ≤ shellFullL2Sq p c n s := by
  have hcard : (posComps n s).card = Nat.choose (s - 1) (n - 1) :=
    card_posComps_eq_choose n s hn hns
  have hch_pos : (0 : ℝ) < (Nat.choose (s - 1) (n - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : n - 1 ≤ s - 1)
  have hsum_ge : (Nat.choose (s - 1) (n - 1) : ℝ) ≤
      ∑ r ∈ unitModPPow p n, ((shellCountP p c n s r : ℝ) ^ 2) := by
    have hnat : Nat.choose (s - 1) (n - 1) ≤ ∑ r ∈ unitModPPow p n, (shellCountP p c n s r) ^ 2 := by
      rw [← sum_shellCountP_eq_choose hp hp_odd hc hn hns]
      exact Finset.sum_le_sum fun r _ => by
        simpa [sq] using Nat.le_mul_self (shellCountP p c n s r)
    exact_mod_cast hnat
  unfold shellFullL2Sq shellProbP
  rw [hcard]
  have hrew : ∑ r ∈ unitModPPow p n, ((shellCountP p c n s r : ℝ) / (Nat.choose (s - 1) (n - 1) : ℝ)) ^ 2 =
      (∑ r ∈ unitModPPow p n, (shellCountP p c n s r : ℝ) ^ 2) / (Nat.choose (s - 1) (n - 1) : ℝ) ^ 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun r _ => div_pow _ _ 2
  rw [hrew]
  have hphi_nn : (0 : ℝ) ≤ (phiPPow p n : ℝ) := by positivity
  calc (phiPPow p n : ℝ) / (Nat.choose (s - 1) (n - 1) : ℝ)
      = (phiPPow p n : ℝ) * ((Nat.choose (s - 1) (n - 1) : ℝ) / (Nat.choose (s - 1) (n - 1) : ℝ) ^ 2) := by
          field_simp [hch_pos.ne']
    _ ≤ (phiPPow p n : ℝ) * ((∑ r ∈ unitModPPow p n, (shellCountP p c n s r : ℝ) ^ 2) /
          (Nat.choose (s - 1) (n - 1) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum_ge (by positivity)) hphi_nn

/-- **Pigeonhole Zero-Mass Obstruction:** whenever `choose(s - 1, n - 1) < φ(p^n)`, at least one
unit residue `r ∈ unitModPPow p n` carries strictly zero shell mass. -/
theorem shellCountP_zero_of_choose_lt_phi {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) {n s : ℕ} (hn : 1 ≤ n) (hns : n ≤ s)
    (hlt : Nat.choose (s - 1) (n - 1) < phiPPow p n) :
    ∃ r ∈ unitModPPow p n,
      shellCountP p c n s r = 0 ∧ shellProbP p c n s r = 0 ∧ shellDensityP p c n s r = 0 := by
  by_contra hall
  push Not at hall
  have hge1 : ∀ r ∈ unitModPPow p n, 1 ≤ shellCountP p c n s r := fun r hr => by
    by_contra h0
    have hcnt0 : shellCountP p c n s r = 0 := by omega
    have hprob0 : shellProbP p c n s r = 0 := by unfold shellProbP; simp [hcnt0]
    have hdens0 : shellDensityP p c n s r = 0 := by unfold shellDensityP; simp [hprob0]
    exact (hall r hr hcnt0 hprob0) hdens0
  have hsum : phiPPow p n ≤ Nat.choose (s - 1) (n - 1) := by
    calc phiPPow p n
        = (unitModPPow p n).card := (card_unitModPPow p n hp hn).symm
      _ = ∑ _r ∈ unitModPPow p n, 1 := by simp
      _ ≤ ∑ r ∈ unitModPPow p n, shellCountP p c n s r := Finset.sum_le_sum hge1
      _ = Nat.choose (s - 1) (n - 1) := sum_shellCountP_eq_choose hp hp_odd hc hn hns
  omega

/-- **Frozen Regime 4 (`p = 5`, `α = 1`, `s = 2 n`):** unconditional exponential `L²` blow-up
`shellFullL2Sq 5 c n (2 * n) ≥ (8 / 5) * (5 / 4)^n → +∞` AND permanent zero-mass unit residue
for every `5 ∤ c` and every `n ≥ 1`. -/
theorem shellFullL2Sq_frozen_p5_a1_blowup {c : ℤ} (hc : ¬ ((5 : ℤ) ∣ c)) :
    (∀ n ≥ 1, (8 / 5 : ℝ) * (5 / 4 : ℝ) ^ n ≤ shellFullL2Sq 5 c n (2 * n)) ∧
    Tendsto (fun n : ℕ => shellFullL2Sq 5 c n (2 * n)) atTop atTop ∧
    (∀ n ≥ 1, ∃ r ∈ unitModPPow 5 n,
      shellCountP 5 c n (2 * n) r = 0 ∧ shellProbP 5 c n (2 * n) r = 0) := by
  have hp5 : Nat.Prime 5 := by decide
  have hupper_ch : ∀ n ≥ 1, (Nat.choose (2 * n - 1) (n - 1) : ℝ) ≤ (1 / 2 : ℝ) * (4 : ℝ) ^ n := by
    intro n hn
    have hup := choose_mul_upper_bound (a := 1) (b := 1) (k := n) le_rfl le_rfl
    have hpred := choose_pred_mul_eq (a := 1) (b := 1) (k := n) le_rfl le_rfl hn
    have h2 : ((1 + 1) * n : ℕ) = 2 * n := by omega
    have h3 : (1 * n : ℕ) = n := one_mul n
    rw [h2, h3] at hup hpred
    norm_num at hup hpred
    rw [hpred]; linarith
  have hphi5 : ∀ n ≥ 1, (phiPPow 5 n : ℝ) = (4 / 5 : ℝ) * (5 : ℝ) ^ n := by
    intro n hn
    unfold phiPPow
    have h5p : (5 : ℝ) ^ n = 5 * (5 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    push_cast; norm_num; linarith
  have hlb : ∀ n ≥ 1, (8 / 5 : ℝ) * (5 / 4 : ℝ) ^ n ≤ shellFullL2Sq 5 c n (2 * n) := by
    intro n hn
    have hcs := shellFullL2Sq_ge_phi_div_choose hp5 (by decide) hc hn (by omega : n ≤ 2 * n)
    have hch_pos : (0 : ℝ) < (Nat.choose (2 * n - 1) (n - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : n - 1 ≤ 2 * n - 1)
    calc (8 / 5 : ℝ) * (5 / 4 : ℝ) ^ n
        = ((4 / 5 : ℝ) * (5 : ℝ) ^ n) / ((1 / 2 : ℝ) * (4 : ℝ) ^ n) := by
            rw [div_pow]; field_simp; ring
      _ = (phiPPow 5 n : ℝ) / ((1 / 2 : ℝ) * (4 : ℝ) ^ n) := by rw [hphi5 n hn]
      _ ≤ (phiPPow 5 n : ℝ) / (Nat.choose (2 * n - 1) (n - 1) : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hch_pos (hupper_ch n hn)
      _ ≤ shellFullL2Sq 5 c n (2 * n) := hcs
  refine ⟨hlb, ?_, ?_⟩
  · exact tendsto_atTop_mono' atTop
      (by filter_upwards [eventually_ge_atTop 1] with n hn; exact hlb n hn)
      (tendsto_const_mul_pow_atTop (by norm_num) (by norm_num))
  · intro n hn
    have hlt_R : (Nat.choose (2 * n - 1) (n - 1) : ℝ) < (phiPPow 5 n : ℝ) := by
      have hpow_ge : (1 : ℝ) ≤ (5 / 4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have h1 : (1 / 2 : ℝ) * (4 : ℝ) ^ n < (4 / 5 : ℝ) * (5 : ℝ) ^ n := by
        have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
        have h54 : (4 : ℝ) ^ n ≤ (5 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
        linarith
      linarith [hupper_ch n hn, hphi5 n hn]
    have hlt : Nat.choose (2 * n - 1) (n - 1) < phiPPow 5 n := by exact_mod_cast hlt_R
    obtain ⟨r, hr, h0, hp0, _⟩ :=
      shellCountP_zero_of_choose_lt_phi hp5 (by decide) hc hn (by omega : n ≤ 2 * n) hlt
    exact ⟨r, hr, h0, hp0⟩

/-- **Frozen Regime 5 (`p = 3`, `α = 2`, `n = 3 k, s = 4 k`, slope `4 / 3`):** unconditional
exponential `L²` blow-up `shellFullL2Sq 3 c (3 * k) (4 * k) ≥ (8 / 9) * (729 / 256)^k → +∞` AND
permanent zero-mass unit residue for every `3 ∤ c` and every `k ≥ 1`. -/
theorem shellFullL2Sq_frozen_p3_a2_blowup {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) :
    (∀ k ≥ 1, (8 / 9 : ℝ) * (729 / 256 : ℝ) ^ k ≤ shellFullL2Sq 3 c (3 * k) (4 * k)) ∧
    Tendsto (fun k : ℕ => shellFullL2Sq 3 c (3 * k) (4 * k)) atTop atTop ∧
    (∀ k ≥ 1, ∃ r ∈ unitModPPow 3 (3 * k),
      shellCountP 3 c (3 * k) (4 * k) r = 0 ∧ shellProbP 3 c (3 * k) (4 * k) r = 0) := by
  have hp3 : Nat.Prime 3 := by decide
  have hupper_ch : ∀ k ≥ 1,
      (Nat.choose (4 * k - 1) (3 * k - 1) : ℝ) ≤ (3 / 4 : ℝ) * (256 / 27 : ℝ) ^ k := by
    intro k hk
    have hup := choose_mul_upper_bound (a := 3) (b := 1) (k := k) (by omega) le_rfl
    have hpred := choose_pred_mul_eq (a := 3) (b := 1) (k := k) (by omega) le_rfl hk
    have h2 : ((3 + 1) * k : ℕ) = 4 * k := by omega
    rw [h2] at hup hpred
    norm_num at hup hpred
    rw [hpred]
    exact mul_le_mul_of_nonneg_left hup (by norm_num)
  have hphi3 : ∀ k ≥ 1, (phiPPow 3 (3 * k) : ℝ) = (2 / 3 : ℝ) * (27 : ℝ) ^ k := by
    intro k hk
    unfold phiPPow
    have h3p : (3 : ℝ) ^ (3 * k) = 3 * (3 : ℝ) ^ (3 * k - 1) := by
      conv_lhs => rw [show 3 * k = (3 * k - 1) + 1 by omega, pow_succ']
    have h27 : (3 : ℝ) ^ (3 * k) = (27 : ℝ) ^ k := by rw [pow_mul]; norm_num
    push_cast; norm_num; linarith
  have hlb : ∀ k ≥ 1, (8 / 9 : ℝ) * (729 / 256 : ℝ) ^ k ≤ shellFullL2Sq 3 c (3 * k) (4 * k) := by
    intro k hk
    have hcs := shellFullL2Sq_ge_phi_div_choose hp3 (by decide) hc
      (n := 3 * k) (s := 4 * k) (by omega) (by omega)
    have hch_pos : (0 : ℝ) < (Nat.choose (4 * k - 1) (3 * k - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : 3 * k - 1 ≤ 4 * k - 1)
    have hrat : (27 : ℝ) ^ k / (256 / 27 : ℝ) ^ k = (729 / 256 : ℝ) ^ k := by
      rw [← div_pow]; congr 1; norm_num
    calc (8 / 9 : ℝ) * (729 / 256 : ℝ) ^ k
        = ((2 / 3 : ℝ) * (27 : ℝ) ^ k) / ((3 / 4 : ℝ) * (256 / 27 : ℝ) ^ k) := by
            rw [← hrat]; ring
      _ = (phiPPow 3 (3 * k) : ℝ) / ((3 / 4 : ℝ) * (256 / 27 : ℝ) ^ k) := by rw [hphi3 k hk]
      _ ≤ (phiPPow 3 (3 * k) : ℝ) / (Nat.choose (4 * k - 1) (3 * k - 1) : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hch_pos (hupper_ch k hk)
      _ ≤ shellFullL2Sq 3 c (3 * k) (4 * k) := hcs
  refine ⟨hlb, ?_, ?_⟩
  · exact tendsto_atTop_mono' atTop
      (by filter_upwards [eventually_ge_atTop 1] with k hk; exact hlb k hk)
      (tendsto_const_mul_pow_atTop (by norm_num) (by norm_num))
  · intro k hk
    have hlt_R : (Nat.choose (4 * k - 1) (3 * k - 1) : ℝ) < (phiPPow 3 (3 * k) : ℝ) := by
      have hpow_ge : (729 / 256 : ℝ) ≤ (729 / 256 : ℝ) ^ k := by
        calc (729 / 256 : ℝ) = (729 / 256 : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (729 / 256 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
      have hratio_gt : (1 : ℝ) < (8 / 9 : ℝ) * (729 / 256 : ℝ) ^ k := by linarith
      have hrat : (27 : ℝ) ^ k / (256 / 27 : ℝ) ^ k = (729 / 256 : ℝ) ^ k := by
        rw [← div_pow]; congr 1; norm_num
      have hden_pos : (0 : ℝ) < (3 / 4 : ℝ) * (256 / 27 : ℝ) ^ k := by positivity
      have hstrict : (3 / 4 : ℝ) * (256 / 27 : ℝ) ^ k < (2 / 3 : ℝ) * (27 : ℝ) ^ k := by
        have h1 : (1 : ℝ) < ((2 / 3 : ℝ) * (27 : ℝ) ^ k) / ((3 / 4 : ℝ) * (256 / 27 : ℝ) ^ k) := by
          have : ((2 / 3 : ℝ) * (27 : ℝ) ^ k) / ((3 / 4 : ℝ) * (256 / 27 : ℝ) ^ k) =
              (8 / 9 : ℝ) * (729 / 256 : ℝ) ^ k := by rw [← hrat]; ring
          linarith
        rwa [one_lt_div hden_pos] at h1
      linarith [hupper_ch k hk, hphi3 k hk]
    have hlt : Nat.choose (4 * k - 1) (3 * k - 1) < phiPPow 3 (3 * k) := by exact_mod_cast hlt_R
    obtain ⟨r, hr, h0, hp0, _⟩ :=
      shellCountP_zero_of_choose_lt_phi hp3 (by decide) hc (by omega) (by omega) hlt
    exact ⟨r, hr, h0, hp0⟩

/-! ## Section 4: Concrete Artin-Primitive Witnesses (`p = 3, 5`) and `SB #763` Core Bundle -/

lemma orderOf_two_zmod_nine : orderOf (2 : ZMod (3 ^ 2)) = 3 * (3 - 1) := by
  have h6 : (2 : ZMod (3 ^ 2)) ^ 6 = 1 := by decide
  have hdvd : orderOf (2 : ZMod (3 ^ 2)) ∣ 6 := orderOf_dvd_of_pow_eq_one h6
  have hpos : 0 < orderOf (2 : ZMod (3 ^ 2)) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by decide, h6⟩)
  have hle : orderOf (2 : ZMod (3 ^ 2)) ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  have h1 : (2 : ZMod (3 ^ 2)) ^ 1 ≠ 1 := by decide
  have h2 : (2 : ZMod (3 ^ 2)) ^ 2 ≠ 1 := by decide
  have h3 : (2 : ZMod (3 ^ 2)) ^ 3 ≠ 1 := by decide
  interval_cases h : orderOf (2 : ZMod (3 ^ 2))
  · exact absurd (by simpa [h] using pow_orderOf_eq_one (2 : ZMod (3 ^ 2))) h1
  · exact absurd (by simpa [h] using pow_orderOf_eq_one (2 : ZMod (3 ^ 2))) h2
  · exact absurd (by simpa [h] using pow_orderOf_eq_one (2 : ZMod (3 ^ 2))) h3
  · exfalso; norm_num at hdvd
  · exfalso; norm_num at hdvd
  · rfl

lemma orderOf_two_zmod_twentyfive : orderOf (2 : ZMod (5 ^ 2)) = 5 * (5 - 1) := by
  have h20 : (2 : ZMod (5 ^ 2)) ^ 20 = 1 := by decide
  have hdvd : orderOf (2 : ZMod (5 ^ 2)) ∣ 20 := orderOf_dvd_of_pow_eq_one h20
  have hpos : 0 < orderOf (2 : ZMod (5 ^ 2)) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨20, by decide, h20⟩)
  have hle : orderOf (2 : ZMod (5 ^ 2)) ≤ 20 := Nat.le_of_dvd (by decide) hdvd
  have hne : ∀ k ∈ ({1, 2, 4, 5, 10} : Finset ℕ), (2 : ZMod (5 ^ 2)) ^ k ≠ 1 := by decide
  interval_cases h : orderOf (2 : ZMod (5 ^ 2))
  · exact absurd (by simpa [h] using pow_orderOf_eq_one (2 : ZMod (5 ^ 2))) (hne 1 (by decide))
  · exact absurd (by simpa [h] using pow_orderOf_eq_one (2 : ZMod (5 ^ 2))) (hne 2 (by decide))
  · exfalso; norm_num at hdvd
  · exact absurd (by simpa [h] using pow_orderOf_eq_one (2 : ZMod (5 ^ 2))) (hne 4 (by decide))
  · exact absurd (by simpa [h] using pow_orderOf_eq_one (2 : ZMod (5 ^ 2))) (hne 5 (by decide))
  · exfalso; norm_num at hdvd
  · exfalso; norm_num at hdvd
  · exfalso; norm_num at hdvd
  · exfalso; norm_num at hdvd
  · exact absurd (by simpa [h] using pow_orderOf_eq_one (2 : ZMod (5 ^ 2))) (hne 10 (by decide))
  · exfalso; norm_num at hdvd
  · exfalso; norm_num at hdvd
  · exfalso; norm_num at hdvd
  · exfalso; norm_num at hdvd
  · exfalso; norm_num at hdvd
  · exfalso; norm_num at hdvd
  · exfalso; norm_num at hdvd
  · exfalso; norm_num at hdvd
  · exfalso; norm_num at hdvd
  · rfl

/-- **Principal `SB #763` Core Theorem (Track 1 `F2-A` & `F2-B` Fixed-Total Shell Atlas):**
unconditionally packages (no additional axioms beyond Mathlib's standard axioms):
1. **Zero-Jacobian Conditioning (Refuting `DE-0664`):** for every `α > 0`, `n ≥ 1`, `c : ℤ`, `r`,
   the `α`-tilted `n`-step Syracuse law disintegrates unconditionally into negative-binomial weights
   times the `α`-independent uniform shell `U_{p, c, n, n + k}`, transferring any per-shell window
   floor directly to the tilted mixture with zero Jacobian loss.
2. **Non-Primitive-Root Dead-Coset Vanishing & Unit-Circle Locking:** whenever `ord_p(2) < p - 1`,
   at least `φ(p^n) / 2` units carry zero shell mass at every `(n, s)` and every `2`-invariant
   character locks at `‖∑ U(r) χ(r)‖ = 1` (with certified witnesses at `p = 7, 17, 23, 31` plus
   exact Legendre unit-circle locking at `p = 7`).
3. **Exact `n = 2` Sub-Poissonian Anti-Clustering & `O(s^{-2})` Decay:** for every Artin-primitive
   odd prime `p`, `p ∤ c`, `s ≥ 2`, `shellPrimL2Sq ≤ shellRandPrimL2Sq`, strict `< ↔ p + 1 ≤ s`,
   full-period extinction `= 0` at `s = m * p * (p - 1) + 1`, and `≤ (p(p - 1))^2 / (4(s - 1)^2)`
   (with non-vacuous witnesses at `p = 3` and `p = 5`).
4. **All-`n` Coset-Orthogonal Diagonal `p`-Cancellation & Short-Excess Exact Poisson Identity:**
   exact step Fourier factorisation, diagonal convex-average identity with `p`-cancellation, and
   exact all-`n` identity `shellPrimL2Sq p c n s = shellRandPrimL2Sq p n s` for `n ≤ s < n + p - 1`.
5. **Sharp Four-Regime Exponential Discrimination:** unfrozen Poisson-baseline decay on `(3, 1)`
   (`(3/4)^n`), subcritical `p = 3` (`(4/9)^n`), and `p5_twin` (`(131766880000/285311670611)^k`),
   versus frozen unconditional `L²` blow-up and permanent zero-mass units on `(5, 1)` (`(5/4)^n`)
   and `(3, 2)` (`(729/256)^k`).

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`. -/
theorem sb763_fixed_total_shell_dead_coset_and_anticluster_core :
    -- (1) Zero-Jacobian negative-binomial shell disintegration and window-floor transfer
    (∀ (p : ℕ) (c : ℤ) (α : ℝ) (_hα : 0 < α) (n : ℕ) (_hn : 1 ≤ n) (r : ℕ),
      HasSum (fun k : ℕ => negBinomShellWeight α n (n + k) * shellProbP p c n (n + k) r)
        (tiltedSyracuseLawP p c α n r) ∧
      (∀ (δ ℓ : ℝ) (W : Finset ℕ), 0 ≤ ℓ →
        δ ≤ ∑ k ∈ W, negBinomShellWeight α n (n + k) →
        (∀ k ∈ W, ℓ ≤ shellDensityP p c n (n + k) r) →
        δ * ℓ ≤ (p : ℝ) ^ n * tiltedSyracuseLawP p c α n r)) ∧
    -- (2) Non-primitive-root dead-coset vanishing (`≥ φ(p^n)/2` dead units) + `p ∈ {7, 17, 23, 31}`
    ((∀ (p : ℕ) (_hp : p.Prime) (_hp_odd : p % 2 = 1)
        (_hnot : orderOf (2 : ZMod p) < p - 1)
        (c : ℤ) (n s : ℕ) (_hn : 1 ≤ n),
        phiPPow p n ≤ 2 * (deadCosetUnitsP p c n).card ∧
        ∃ r ∈ unitModPPow p n,
          shellCountP p c n s r = 0 ∧ shellProbP p c n s r = 0 ∧
          shellDensityP p c n s r = 0 ∧ ∀ α : ℝ, tiltedSyracuseLawP p c α n r = 0) ∧
     ((∀ (c : ℤ) (n s : ℕ), 1 ≤ n → n ≤ s → ¬ ((7 : ℤ) ∣ c) →
        phiPPow 7 n ≤ 2 * (deadCosetUnitsP 7 c n).card ∧
        ‖∑ r ∈ unitModPPow 7 n,
          if hr : ¬ (7 ∣ r) then (shellProbP 7 c n s r : ℂ) *
            legendreChar7 (toUnitZModP (by decide) r hr) else 0‖ = 1) ∧
      (∀ (c : ℤ) (n s : ℕ), 1 ≤ n → phiPPow 17 n ≤ 2 * (deadCosetUnitsP 17 c n).card ∧
        ∃ r ∈ unitModPPow 17 n, shellCountP 17 c n s r = 0) ∧
      (∀ (c : ℤ) (n s : ℕ), 1 ≤ n → phiPPow 23 n ≤ 2 * (deadCosetUnitsP 23 c n).card ∧
        ∃ r ∈ unitModPPow 23 n, shellCountP 23 c n s r = 0) ∧
      (∀ (c : ℤ) (n s : ℕ), 1 ≤ n → 25 * 31 ^ (n - 1) ≤ (deadCosetUnitsP 31 c n).card ∧
        ∃ r ∈ unitModPPow 31 n, shellCountP 31 c n s r = 0))) ∧
    -- (3) Exact `n = 2` sub-Poissonian anti-clustering + `p = 3, 5` Artin-primitive witnesses
    ((∀ (p : ℕ) (_hp : p.Prime) (_hp_odd : p % 2 = 1)
        (_hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
        (c : ℤ) (_hc : ¬ ((p : ℤ) ∣ c)) (s : ℕ) (_hs : 2 ≤ s),
        shellPrimL2Sq p c 2 s ≤ shellRandPrimL2Sq p 2 s ∧
        (shellPrimL2Sq p c 2 s < shellRandPrimL2Sq p 2 s ↔ p + 1 ≤ s) ∧
        (∀ m ≥ 1, shellPrimL2Sq p c 2 (m * p * (p - 1) + 1) = 0) ∧
        shellPrimL2Sq p c 2 s ≤ ((p : ℝ) * (p - 1 : ℝ)) ^ 2 / (4 * ((s - 1 : ℝ) ^ 2))) ∧
     (orderOf (2 : ZMod (3 ^ 2)) = 3 * (3 - 1) ∧
      orderOf (2 : ZMod (5 ^ 2)) = 5 * (5 - 1))) ∧
    -- (4) All-`n` diagonal `p`-cancellation convex average & short-excess exact Poisson identity
    (∀ (p : ℕ) (_hp : p.Prime) (_hp_odd : p % 2 = 1)
        (_hord : orderOf (2 : ZMod (p ^ 2)) = p * (p - 1))
        (c : ℤ) (_hc : ¬ ((p : ℤ) ∣ c)),
      (∀ n ≥ 2, ∀ s ≥ n + 1,
        shellDiagPrimL2Sq p n s / shellRandPrimL2Sq p (n + 1) s =
          ∑ a ∈ Finset.Icc 1 (s - n),
            shellStepWeight n s a *
              (shellPrimL2Sq p c n (s - a) / shellRandPrimL2Sq p n (s - a))) ∧
      (∀ n ≥ 2, ∀ s, n ≤ s → s - n < p - 1 →
        shellPrimL2Sq p c n s = shellRandPrimL2Sq p n s)) ∧
    -- (5) Sharp four-regime exponential discrimination (3 unfrozen decay vs 2 frozen blow-up)
    ((Tendsto (fun n : ℕ => shellRandPrimL2Sq 3 n (2 * n)) atTop (nhds 0) ∧
      Tendsto (fun n : ℕ => shellRandPrimL2Sq 3 n (3 * n)) atTop (nhds 0) ∧
      Tendsto (fun k : ℕ => shellRandPrimL2Sq 5 (4 * k) (11 * k)) atTop (nhds 0)) ∧
     ((∀ c : ℤ, ¬ ((5 : ℤ) ∣ c) →
        Tendsto (fun n : ℕ => shellFullL2Sq 5 c n (2 * n)) atTop atTop ∧
        ∀ n ≥ 1, ∃ r ∈ unitModPPow 5 n, shellCountP 5 c n (2 * n) r = 0) ∧
      (∀ c : ℤ, ¬ ((3 : ℤ) ∣ c) →
        Tendsto (fun k : ℕ => shellFullL2Sq 3 c (3 * k) (4 * k)) atTop atTop ∧
        ∀ k ≥ 1, ∃ r ∈ unitModPPow 3 (3 * k), shellCountP 3 c (3 * k) (4 * k) r = 0))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p c α hα n hn r
    exact ⟨(summable_shell_disintegration (p := p) (c := c) hα hn r).hasSum,
      fun δ ℓ W hℓ hmass hfl => shell_window_floor_implies_mixture_floor hα hℓ hn r W hmass hfl⟩
  · refine ⟨?_, dead_coset_shell_witnesses_p7_p17_p23_p31⟩
    intro p hp hp_odd hnot c n s hn
    exact non_primitive_root_dead_coset_shell_zero hp hp_odd hnot c hn
  · refine ⟨?_, ⟨orderOf_two_zmod_nine, orderOf_two_zmod_twentyfive⟩⟩
    intro p hp hp_odd hord c hc s hs
    exact shell_n2_sub_poissonian_anti_clustering hp hp_odd hord hc hs
  · intro p hp hp_odd hord c hc
    exact ⟨fun n hn s hns => shellPrimL2Sq_diag_poisson_ratio_convex_avg hp hp_odd hord hc hn hns,
      shellPrimL2Sq_eq_rand_of_excess_lt hp hp_odd hord hc⟩
  · refine ⟨⟨shellRandPrimL2Sq_p3_central_tendsto_zero.2,
             shellRandPrimL2Sq_p3_subcrit_tendsto_zero.2,
             shellRandPrimL2Sq_p5_twin_tendsto_zero.2⟩,
            ⟨fun c hc => ⟨(shellFullL2Sq_frozen_p5_a1_blowup hc).2.1,
                          fun n hn => let ⟨r, hr, h0, _⟩ := (shellFullL2Sq_frozen_p5_a1_blowup hc).2.2 n hn
                                      ⟨r, hr, h0⟩⟩,
             fun c hc => ⟨(shellFullL2Sq_frozen_p3_a2_blowup hc).2.1,
                          fun k hk => let ⟨r, hr, h0, _⟩ := (shellFullL2Sq_frozen_p3_a2_blowup hc).2.2 k hk
                                      ⟨r, hr, h0⟩⟩⟩⟩

end CollatzAnalytic

/- APAF Bioinformatics | FixedTotalShellFourRegimePhaseCore.lean | Approved | 2027-01-01 -/
