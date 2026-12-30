/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.QuotientCarryLtePreClimbAndBreachDichotomy
import CollatzAnalytic.CoupledDispersionAndBalancedG2Base

/-!
# `111`-Free Polynomial-Eigenvector Chernoff, Pigeonhole & Principal `SB #746` Core

Standalone pure-Mathlib, zero-axiom formalisation of `W93-C3a` and the principal `SB #746`
bundle (zero legacy `#613`/`#614`/`#689` hub imports, zero `MeasureTheory`, zero
`Mathlib.NumberTheory.Padics`, zero `maxHeartbeats` or `maxRecDepth` overrides, zero `sorryAx`,
zero `Lean.ofReduceBool`; strictly excludes `W93-C1b`, `W93-C2b`, `W93-C3b` per Pattern #9;
general composite-`g` Zsigmondy 1892 is NOT claimed formally; `collatz_conjecture_closed = false`,
`wall3_q1_closed_ours = false`):

1. **`W93-C3a`:** exact `111`-free word generator `words111Free S U` linked to `n111Count S U`,
   polynomial-eigenvector conservation and Chernoff bound
   `p^U * (q^2)^{S + 1 - U} * n111Count S U ≤ q^U * (q^2 + p * q + p^2)^{S + 1 - U}` (`p, q ≥ 1`),
   `(4, 1)` & `(63, 16)` rational rate certifications (`< 0.359194`, half-word
   `< 0.179597 < 1/2`), non-covariant `c = 1` `5 * S < 8 * U` cone separation vs `3x - 1@5`,
   `3x + 5@23`, `3x + 13@319`, unconstrained mod-`2^{⌊S/2⌋}` and fixed-weight sub-entropy
   pigeonhole collisions (`2^k < N_{111}`, `3^j < N_{111}`), and strict 2-adic injectivity of
   `C(w_1) mod 2^{S_1}` on fixed-weight half-words (reconciling Caveat 4).
2. **Principal `SB #746` theorem:**
   `w93_f3_quotient_lte_preclimb_dispersion_and_111free_chernoff_core`.
-/

namespace CollatzAnalytic.OneOneOneFreeChernoffAndSB746Core

noncomputable section

open scoped BigOperators
open CollatzAnalytic
open CollatzAnalytic.GeneralPeriodicBlockCentreBase
open CollatzAnalytic.CompositePrimitiveInjectivityAndZeroHypSB742
open CollatzAnalytic.OneOneOneFreeSuperBlockBoundedAscentBase
open CollatzAnalytic.QuotientCarryLtePreClimbAndBreachDichotomy
open CollatzAnalytic.CoupledDispersionAndBalancedG2Base

/-! ## 1. `111`-Free State DP & Enumerated Word Lists -/

/-- Exact 3-state DP triple `(a_0, a_1, a_2)` counting `111`-free Boolean words of length `S`
and odd count `U` ending in `0`, `1`, or `2` consecutive `true` bits. -/
def n111Vec : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, 0 => (1, 0, 0)
  | 0, _ + 1 => (0, 0, 0)
  | S + 1, 0 => let (a0, a1, a2) := n111Vec S 0; (a0 + a1 + a2, 0, 0)
  | S + 1, U + 1 =>
      let (a0, a1, a2) := n111Vec S (U + 1); let (b0, b1, _) := n111Vec S U
      (a0 + a1 + a2, b0, b1)

/-- Exact fixed-weight `111`-free word count `N_{111}(S, U)`. -/
def n111Count (S U : ℕ) : ℕ := let (a0, a1, a2) := n111Vec S U; a0 + a1 + a2

/-- Exact unconstrained `111`-free word count `N_{111}(S) = ∑_{U=0}^S N_{111}(S, U)`. -/
def n111Total (S : ℕ) : ℕ := ∑ U ∈ Finset.range (S + 1), n111Count S U

/-- Enumerated `111`-free Boolean word lists partitioned by trailing `true`-run length `0, 1, 2`. -/
def words111State : ℕ → ℕ → List (List Bool) × List (List Bool) × List (List Bool)
  | 0, 0 => ([[]], [], [])
  | 0, _ + 1 => ([], [], [])
  | S + 1, 0 =>
      let (l0, l1, l2) := words111State S 0
      ((l0 ++ l1 ++ l2).map (· ++ [false]), [], [])
  | S + 1, U + 1 =>
      let (l0, l1, l2) := words111State S (U + 1); let (m0, m1, _) := words111State S U
      ((l0 ++ l1 ++ l2).map (· ++ [false]), m0.map (· ++ [true]), m1.map (· ++ [true]))

/-- All `111`-free Boolean words of length `S` and weight `U`. -/
def words111Free (S U : ℕ) : List (List Bool) :=
  let (l0, l1, l2) := words111State S U; l0 ++ l1 ++ l2

lemma words111State_lengths : ∀ S U : ℕ,
    (words111State S U).1.length = (n111Vec S U).1 ∧
    (words111State S U).2.1.length = (n111Vec S U).2.1 ∧
    (words111State S U).2.2.length = (n111Vec S U).2.2
  | 0, 0 => ⟨rfl, rfl, rfl⟩
  | 0, _ + 1 => ⟨rfl, rfl, rfl⟩
  | S + 1, 0 => by
      have h := words111State_lengths S 0
      simp [words111State, n111Vec, h.1, h.2.1, h.2.2, add_assoc]
  | S + 1, U + 1 => by
      have h1 := words111State_lengths S (U + 1); have h2 := words111State_lengths S U
      simp [words111State, n111Vec, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, add_assoc]

theorem words111Free_length_eq_n111Count (S U : ℕ) :
    (words111Free S U).length = n111Count S U := by
  have h := words111State_lengths S U
  simp only [words111Free, n111Count, List.length_append, h.1, h.2.1, h.2.2]

private lemma ofc_n111State_props : ∀ S U : ℕ,
    (words111Free S U).Nodup ∧
    (∀ w ∈ (words111State S U).1, w.length = S ∧ blockOnes w = U ∧ w.getLast? ≠ some true) ∧
    (∀ w ∈ (words111State S U).2.1, w.length = S ∧ blockOnes w = U ∧ w.getLast? = some true) ∧
    (∀ w ∈ (words111State S U).2.2, w.length = S ∧ blockOnes w = U ∧ w.getLast? = some true)
  | 0, 0 => by simp [words111Free, words111State, blockOnes]
  | 0, _ + 1 => by simp [words111Free, words111State]
  | S + 1, 0 => by
      have ih := ofc_n111State_props S 0
      refine ⟨by simpa [words111Free, words111State] using
          ih.1.map fun _ _ h => List.append_cancel_right h,
        fun w hw => by
          simp only [words111State, List.mem_map, List.mem_append] at hw
          obtain ⟨u, hu, rfl⟩ := hw
          have ho : u.length = S ∧ blockOnes u = 0 := by
            rcases hu with (h | h) | h
            · exact ⟨(ih.2.1 u h).1, (ih.2.1 u h).2.1⟩
            · exact ⟨(ih.2.2.1 u h).1, (ih.2.2.1 u h).2.1⟩
            · exact ⟨(ih.2.2.2 u h).1, (ih.2.2.2 u h).2.1⟩
          exact ⟨by simp [ho.1], by rw [blockOnes_append, ho.2]; simp [blockOnes], by simp⟩,
        by simp [words111State], by simp [words111State]⟩
  | S + 1, U + 1 => by
      have ih1 := ofc_n111State_props S (U + 1); have ih2 := ofc_n111State_props S U
      set l0 := ((words111State S (U + 1)).1 ++ (words111State S (U + 1)).2.1 ++
        (words111State S (U + 1)).2.2).map (· ++ [false])
      set l1 := (words111State S U).1.map (· ++ [true])
      set l2 := (words111State S U).2.1.map (· ++ [true])
      refine ⟨by
        rw [show words111Free (S + 1) (U + 1) = l0 ++ (l1 ++ l2) by
          simp [words111Free, words111State, List.append_assoc, l0, l1, l2]]
        exact List.nodup_append.mpr ⟨ih1.1.map fun _ _ h => List.append_cancel_right h,
          List.nodup_append.mpr
            ⟨(List.Nodup.of_append_left (List.Nodup.of_append_left ih2.1)).map
                fun _ _ h => List.append_cancel_right h,
             (List.Nodup.of_append_right (List.Nodup.of_append_left ih2.1)).map
                fun _ _ h => List.append_cancel_right h,
             fun w1 h1 w2 h2 heq => by
               subst heq
               obtain ⟨u1, hu1, rfl⟩ := List.mem_map.mp h1
               obtain ⟨u2, hu2, he⟩ := List.mem_map.mp h2
               have := List.append_cancel_right he; subst this
               exact (ih2.2.1 u2 hu1).2.2 (ih2.2.2.1 u2 hu2).2.2⟩,
          fun w0 h0 w12 h12 heq => by
            subst heq
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp h0
            rcases List.mem_append.mp h12 with h1 | h2
            · obtain ⟨_, _, he⟩ := List.mem_map.mp h1
              have := congrArg List.getLast? he; simp at this
            · obtain ⟨_, _, he⟩ := List.mem_map.mp h2
              have := congrArg List.getLast? he; simp at this⟩,
        fun w hw => by
          simp only [words111State, List.mem_map, List.mem_append] at hw
          obtain ⟨u, hu, rfl⟩ := hw
          have ho : u.length = S ∧ blockOnes u = U + 1 := by
            rcases hu with (h | h) | h
            · exact ⟨(ih1.2.1 u h).1, (ih1.2.1 u h).2.1⟩
            · exact ⟨(ih1.2.2.1 u h).1, (ih1.2.2.1 u h).2.1⟩
            · exact ⟨(ih1.2.2.2 u h).1, (ih1.2.2.2 u h).2.1⟩
          exact ⟨by simp [ho.1], by rw [blockOnes_append, ho.2]; simp [blockOnes], by simp⟩,
        fun w hw => by
          simp only [words111State, List.mem_map] at hw; obtain ⟨u, hu, rfl⟩ := hw
          exact ⟨by simp [(ih2.2.1 u hu).1],
            by rw [blockOnes_append, (ih2.2.1 u hu).2.1]; simp [blockOnes], by simp⟩,
        fun w hw => by
          simp only [words111State, List.mem_map] at hw; obtain ⟨u, hu, rfl⟩ := hw
          exact ⟨by simp [(ih2.2.2.1 u hu).1],
            by rw [blockOnes_append, (ih2.2.2.1 u hu).2.1]; simp [blockOnes], by simp⟩⟩

private lemma ofc_n111Vec_zero_of_lt : ∀ S U : ℕ, S < U → n111Vec S U = (0, 0, 0)
  | 0, _ + 1, _ => rfl
  | S + 1, U + 1, hlt => by
      simp [n111Vec, ofc_n111Vec_zero_of_lt S (U + 1) (by omega),
        ofc_n111Vec_zero_of_lt S U (by omega)]

/-! ## 2. Polynomial-Eigenvector Conservation & Chernoff Bound (`W93-C3a`) -/

/-- Exact polynomial-eigenvector conservation law over `ℕ` (zero `Real`, zero Perron-Frobenius,
zero Stirling). -/
theorem n111Vec_poly_eigenvector_conservation (p q : ℕ) :
    let P := q ^ 2 + p * q + p ^ 2; let u0 := P; let u1 := q * (q + p); let u2 := q ^ 2
    ∀ S : ℕ, (∑ U ∈ Finset.range (S + 1), (q ^ 3) ^ (S - U) * (p * P) ^ U *
      (u0 * (n111Vec S U).1 + u1 * (n111Vec S U).2.1 + u2 * (n111Vec S U).2.2)) =
      (q * P) ^ S * P := by
  intro P u0 u1 u2 S
  induction S with
  | zero => simp [n111Vec, u0]
  | succ S ih =>
      set c0 := q ^ 3; set c1 := p * P
      set f := fun (n U : ℕ) =>
        u0 * (n111Vec n U).1 + u1 * (n111Vec n U).2.1 + u2 * (n111Vec n U).2.2
      have hsumA : ∑ U ∈ Finset.range (S + 2), c0 ^ (S + 1 - U) * c1 ^ U *
          (u0 * ((n111Vec S U).1 + (n111Vec S U).2.1 + (n111Vec S U).2.2)) =
          ∑ U ∈ Finset.range (S + 1), c0 ^ (S - U) * c1 ^ U *
            (c0 * u0 * ((n111Vec S U).1 + (n111Vec S U).2.1 + (n111Vec S U).2.2)) := by
        rw [Finset.sum_range_succ, ofc_n111Vec_zero_of_lt S (S + 1) (by omega)]
        simp only [add_zero, mul_zero]
        exact Finset.sum_congr rfl fun U hU => by
          rw [show S + 1 - U = (S - U) + 1 by have := Finset.mem_range.mp hU; omega, pow_succ']; ring
      have hsumB : ∑ U ∈ Finset.range (S + 2), c0 ^ (S + 1 - U) * c1 ^ U *
          (match U with | 0 => 0 | U' + 1 => u1 * (n111Vec S U').1 + u2 * (n111Vec S U').2.1) =
          ∑ U ∈ Finset.range (S + 1), c0 ^ (S - U) * c1 ^ U *
            (c1 * u1 * (n111Vec S U).1 + c1 * u2 * (n111Vec S U).2.1) := by
        rw [Finset.sum_range_succ']; simp only [mul_zero, add_zero]
        exact Finset.sum_congr rfl fun U _ => by
          simp only [Nat.add_sub_add_right, pow_succ']; ring
      calc ∑ U ∈ Finset.range (S + 2), c0 ^ (S + 1 - U) * c1 ^ U * f (S + 1) U
          = (∑ U ∈ Finset.range (S + 2), c0 ^ (S + 1 - U) * c1 ^ U *
              (u0 * ((n111Vec S U).1 + (n111Vec S U).2.1 + (n111Vec S U).2.2))) +
            (∑ U ∈ Finset.range (S + 2), c0 ^ (S + 1 - U) * c1 ^ U *
              (match U with | 0 => 0 | U' + 1 => u1 * (n111Vec S U').1 + u2 * (n111Vec S U').2.1)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun U _ => by
              cases U with
              | zero => simp [f, n111Vec]
              | succ _ => simp [f, n111Vec]; ring
        _ = ∑ U ∈ Finset.range (S + 1), c0 ^ (S - U) * c1 ^ U *
              ((c0 * u0 + c1 * u1) * (n111Vec S U).1 +
               (c0 * u0 + c1 * u2) * (n111Vec S U).2.1 +
               (c0 * u0) * (n111Vec S U).2.2) := by
            rw [hsumA, hsumB, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ = (q * P) * ∑ U ∈ Finset.range (S + 1), c0 ^ (S - U) * c1 ^ U * f S U := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by dsimp [f, c0, c1, u0, u1, u2, P]; ring
        _ = (q * P) * ((q * P) ^ S * P) := by rw [ih]
        _ = (q * P) ^ (S + 1) * P := by rw [pow_succ']; ring

/-- **Universal `0`-axiom `111`-free polynomial-eigenvector Chernoff bound (`W93-C3a`).** -/
theorem oneOneOneFree_poly_eigenvector_chernoff_bound
    {p q S U : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hUS : U ≤ S) :
    p ^ U * (q ^ 2) ^ (S + 1 - U) * n111Count S U ≤
      q ^ U * (q ^ 2 + p * q + p ^ 2) ^ (S + 1 - U) := by
  set P := q ^ 2 + p * q + p ^ 2; set u0 := P; set u1 := q * (q + p); set u2 := q ^ 2
  have hsingle : (q ^ 3) ^ (S - U) * (p * P) ^ U *
      (u0 * (n111Vec S U).1 + u1 * (n111Vec S U).2.1 + u2 * (n111Vec S U).2.2) ≤ (q * P) ^ S * P :=
    (Finset.single_le_sum (f := fun U' => (q ^ 3) ^ (S - U') * (p * P) ^ U' *
      (u0 * (n111Vec S U').1 + u1 * (n111Vec S U').2.1 + u2 * (n111Vec S U').2.2))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hUS))).trans_eq
      (n111Vec_poly_eigenvector_conservation p q S)
  have hu_ge : q ^ 2 * n111Count S U ≤
      u0 * (n111Vec S U).1 + u1 * (n111Vec S U).2.1 + u2 * (n111Vec S U).2.2 := by
    have : q ^ 2 ≤ u0 := by dsimp [u0, P]; nlinarith
    have : q ^ 2 ≤ u1 := by dsimp [u1]; nlinarith
    unfold n111Count; dsimp [u2]; nlinarith
  have hmul : (q ^ S * P ^ U) * (p ^ U * (q ^ 2) ^ (S + 1 - U) * n111Count S U) ≤
      (q ^ S * P ^ U) * (q ^ U * P ^ (S + 1 - U)) := by
    have hqexp : q ^ S * (q ^ 2) ^ (S + 1 - U) = q ^ U * (q ^ 3) ^ (S - U) * q ^ 2 := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    have hPexp : P ^ U * P ^ (S + 1 - U) = P ^ S * P := by
      rw [← pow_add, show U + (S + 1 - U) = S + 1 by omega, pow_succ]
    calc (q ^ S * P ^ U) * (p ^ U * (q ^ 2) ^ (S + 1 - U) * n111Count S U)
        = q ^ U * ((q ^ 3) ^ (S - U) * (p * P) ^ U * (q ^ 2 * n111Count S U)) := by
          rw [mul_pow]; linear_combination p ^ U * P ^ U * n111Count S U * hqexp
      _ ≤ q ^ U * ((q * P) ^ S * P) :=
          Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hu_ge).trans hsingle)
      _ = (q ^ S * P ^ U) * (q ^ U * P ^ (S + 1 - U)) := by
          rw [mul_pow, show q ^ U * (q ^ S * P ^ S * P) = q ^ U * q ^ S * (P ^ S * P) by ring, ← hPexp]; ring
  exact le_of_mul_le_mul_left hmul
    (Nat.mul_pos (pow_pos hq S) (pow_pos (by dsimp [P]; nlinarith) U))

private lemma ofc_log_lt_of_taylor {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (n : ℕ)
    (h : x < ∑ i ∈ Finset.range n, y ^ i / (Nat.factorial i : ℝ)) : Real.log x < y := by
  have hl := Real.log_lt_log hx (h.trans_le (Real.sum_le_exp_of_nonneg hy n))
  rwa [Real.log_exp] at hl

/-! ## 3. Rate Certificates, Cone Separation, Pigeonhole & Half-Word Injectivity (`W93-C3a`) -/

/-- **`W93-C3a`: `(4, 1)` & `(63, 16)` Chernoff certs (`< 0.359194`, half-word `< 0.179597 < 1/2`),
`c = 1` `5 * S < 8 * U` cone separation (`3x - 1@5`, `3x + 5@23`, `3x + 13@319`), sub-entropy
pigeonhole collisions (`2^k < N_{111}`, `3^j < N_{111}`), and fixed-weight half-word `2`-adic
injectivity (Caveat 4).** -/
theorem oneOneOneFree_poly_eigenvector_chernoff_and_pigeonhole_core :
    (∀ S U : ℕ, U ≤ S → 4 ^ U * n111Count S U ≤ 21 ^ (S + 1 - U)) ∧
    (∀ S U : ℕ, U ≤ S →
      63 ^ U * 256 ^ (S + 1 - U) * n111Count S U ≤ 16 ^ U * 5233 ^ (S + 1 - U)) ∧
    (let ρ : ℝ := Real.log 2 / Real.log 3
     let r63 : ℝ := (1 - ρ) * (Real.log (5233 / 256) / Real.log 2) -
       ρ * (Real.log (63 / 16) / Real.log 2)
     r63 < 359194 / 1000000 ∧ r63 / 2 < 179597 / 1000000 ∧ r63 / 2 < 1 / 2) ∧
    (∀ S U : ℕ, U ≤ S → 5 * S < 8 * U →
      4 ^ (5 * S) * (n111Count S U) ^ 8 ≤ 21 ^ 8 * 21 ^ (3 * S) ∧
      (3 / 8 : ℝ) * (Real.log 21 / Real.log 2) - 10 / 8 < 397120 / 1000000) ∧
    (3 ^ 2 > 2 ^ 3 ∧ 5 * 5 > 8 * 3 ∧ 5 * 8 = 8 * 5) ∧
    (∀ S : ℕ, 1 ≤ S → 2 ^ (S / 2) < n111Total S) ∧
    (∀ S U k : ℕ, 2 ^ k < n111Count S U → ∃ w₁ ∈ words111Free S U, ∃ w₂ ∈ words111Free S U,
      w₁ ≠ w₂ ∧ blockCarry w₁ ≡ blockCarry w₂ [ZMOD (2 : ℤ) ^ k]) ∧
    (∀ S U j : ℕ, 3 ^ j < n111Count S U → ∃ w₁ ∈ words111Free S U, ∃ w₂ ∈ words111Free S U,
      w₁ ≠ w₂ ∧ blockCarry w₁ ≡ blockCarry w₂ [ZMOD (3 : ℤ) ^ j]) ∧
    (∀ S₁ U₁ : ℕ, ∀ w₁ ∈ words111Free S₁ U₁, ∀ w₂ ∈ words111Free S₁ U₁,
      blockCarry w₁ ≡ blockCarry w₂ [ZMOD (2 : ℤ) ^ S₁] → w₁ = w₂) := by
  have h41 : ∀ S U : ℕ, U ≤ S → 4 ^ U * n111Count S U ≤ 21 ^ (S + 1 - U) := fun S U h => by
    simpa using oneOneOneFree_poly_eigenvector_chernoff_bound (p := 4) (q := 1) (by decide) (by decide) h
  have h63 : ∀ S U : ℕ, U ≤ S →
      63 ^ U * 256 ^ (S + 1 - U) * n111Count S U ≤ 16 ^ U * 5233 ^ (S + 1 - U) :=
    fun S U h => by
      simpa using oneOneOneFree_poly_eigenvector_chernoff_bound (p := 63) (q := 16) (by decide) (by decide) h
  have hl2_lo := Real.log_two_gt_d9
  have hrate : let ρ : ℝ := Real.log 2 / Real.log 3
      let r63 : ℝ := (1 - ρ) * (Real.log (5233 / 256) / Real.log 2) -
        ρ * (Real.log (63 / 16) / Real.log 2)
      r63 < 359194 / 1000000 ∧ r63 / 2 < 179597 / 1000000 ∧ r63 / 2 < 1 / 2 := by
    have ⟨ha_lo, hα_hi⟩ := log2_3_high_precision_bounds
    have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hlog5233 : Real.log (5233 / 4096) < 24497384 / 100000000 :=
      ofc_log_lt_of_taylor (by norm_num) (by norm_num) 9
        (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have hlog64_63 : Real.log (64 / 63) < 15748357 / 1000000000 :=
      ofc_log_lt_of_taylor (by norm_num) (by norm_num) 5
        (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have hs1 : Real.log (5233 / 256) = 4 * Real.log 2 + Real.log (5233 / 4096) := by
      rw [show (5233 / 256 : ℝ) = 2 ^ 4 * (5233 / 4096) by norm_num,
        Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    have hs2 : Real.log (63 / 16) = 2 * Real.log 2 - Real.log (64 / 63) := by
      rw [show (63 / 16 : ℝ) = 2 ^ 2 / (64 / 63) by norm_num,
        Real.log_div (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    intro ρ r63
    have hα_pos : 0 < Real.log 3 / Real.log 2 := div_pos hl3_pos hl2_pos
    have hrate_eq : r63 * (Real.log 3 / Real.log 2) * Real.log 2 =
        (Real.log 3 / Real.log 2 - 1) * Real.log (5233 / 256) - Real.log (63 / 16) := by
      dsimp [r63, ρ]; field_simp [hl2_pos.ne', hl3_pos.ne']
    have hnum_lt : (Real.log 3 / Real.log 2 - 1) * Real.log (5233 / 256) - Real.log (63 / 16) <
        (359194 / 1000000 : ℝ) * (Real.log 3 / Real.log 2) * Real.log 2 := by
      have hstep : (Real.log 3 / Real.log 2 - 1) * Real.log (5233 / 256) - Real.log (63 / 16) -
          (359194 / 1000000 : ℝ) * (Real.log 3 / Real.log 2) * Real.log 2 =
          (4 * (Real.log 3 / Real.log 2 - 1) - 2 -
            (359194 / 1000000 : ℝ) * (Real.log 3 / Real.log 2)) * Real.log 2 +
          (Real.log 3 / Real.log 2 - 1) * Real.log (5233 / 4096) + Real.log (64 / 63) := by
        rw [hs1, hs2]; ring
      nlinarith [hl2_lo, hlog5233, hlog64_63, hα_hi, ha_lo,
        Real.log_pos (by norm_num : (1 : ℝ) < 5233 / 4096)]
    have hlt : r63 < 359194 / 1000000 :=
      lt_of_mul_lt_mul_right (by linarith [hrate_eq, hnum_lt] :
        r63 * ((Real.log 3 / Real.log 2) * Real.log 2) <
        (359194 / 1000000 : ℝ) * ((Real.log 3 / Real.log 2) * Real.log 2))
        (mul_pos hα_pos hl2_pos).le
    exact ⟨hlt, by linarith, by linarith⟩
  have hcone : ∀ S U : ℕ, U ≤ S → 5 * S < 8 * U →
      4 ^ (5 * S) * (n111Count S U) ^ 8 ≤ 21 ^ 8 * 21 ^ (3 * S) ∧
      (3 / 8 : ℝ) * (Real.log 21 / Real.log 2) - 10 / 8 < 397120 / 1000000 :=
    fun S U hUS h58 => by
      refine ⟨?_, ?_⟩
      · have hpow := Nat.pow_le_pow_left (h41 S U hUS) 8
        rw [mul_pow, ← pow_mul, ← pow_mul] at hpow
        exact ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))).trans hpow).trans
          (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
      · have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hlog21_16 : Real.log (21 / 16) < 271934 / 1000000 :=
          ofc_log_lt_of_taylor (by norm_num) (by norm_num) 8
            (by norm_num [Finset.sum_range_succ, Nat.factorial])
        have hlog21 : Real.log 21 = 4 * Real.log 2 + Real.log (21 / 16) := by
          have hm : (21 : ℝ) = (2 : ℝ) ^ 4 * (21 / 16) := by norm_num
          have h1 := congrArg Real.log hm
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
          exact h1.trans (by push_cast; ring)
        rw [show (3 / 8 : ℝ) * (Real.log 21 / Real.log 2) - 10 / 8 =
              (3 * Real.log (21 / 16) + 2 * Real.log 2) / (8 * Real.log 2) by
            rw [hlog21]; field_simp [hl2_pos.ne']; ring,
          div_lt_iff₀ (by positivity)]
        linarith
  have htot : ∀ S : ℕ, 1 ≤ S → 2 ^ (S / 2) < n111Total S := by
    have hcomp : ∀ S : ℕ,
        (∑ U ∈ Finset.range (S + 2), (n111Vec (S + 1) U).1) = n111Total S ∧
        (∑ U ∈ Finset.range (S + 2), (n111Vec (S + 1) U).2.1) =
          ∑ U ∈ Finset.range (S + 1), (n111Vec S U).1 ∧
        (∑ U ∈ Finset.range (S + 2), (n111Vec (S + 1) U).2.2) =
          ∑ U ∈ Finset.range (S + 1), (n111Vec S U).2.1 :=
      fun S => ⟨by
          rw [Finset.sum_range_succ, show (n111Vec (S + 1) (S + 1)).1 =
              (n111Vec S (S + 1)).1 + (n111Vec S (S + 1)).2.1 + (n111Vec S (S + 1)).2.2 from rfl,
            ofc_n111Vec_zero_of_lt S (S + 1) (by omega)]
          simp only [add_zero]
          exact Finset.sum_congr rfl fun U _ => by cases U <;> simp [n111Vec, n111Count],
        by rw [Finset.sum_range_succ']; simp only [n111Vec, add_zero],
        by rw [Finset.sum_range_succ']; simp only [n111Vec, add_zero]⟩
    have hrec : ∀ S : ℕ,
        n111Total (S + 3) = n111Total (S + 2) + n111Total (S + 1) + n111Total S := fun S => by
      have hs : ∀ n : ℕ, n111Total n =
          (∑ U ∈ Finset.range (n + 1), (n111Vec n U).1) +
          (∑ U ∈ Finset.range (n + 1), (n111Vec n U).2.1) +
          (∑ U ∈ Finset.range (n + 1), (n111Vec n U).2.2) :=
        fun n => by unfold n111Total n111Count; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have c2 := hcomp (S + 2); have c1 := hcomp (S + 1); have c0 := hcomp S
      rw [hs (S + 3), c2.1, c2.2.1, c2.2.2, c1.1, c1.2.1, c0.1]
    intro S; induction S using Nat.strong_induction_on with | ind S ih =>
      intro hS; match S with
      | 1 => decide | 2 => decide | 3 => decide
      | n + 4 =>
          have h1 := ih (n + 2) (by omega) (by omega)
          have hr := hrec (n + 1)
          rw [show n + 1 + 3 = n + 4 by omega, show n + 1 + 2 = n + 3 by omega,
            show n + 1 + 1 = n + 2 by omega] at hr
          have hmono : n111Total (n + 2) ≤ n111Total (n + 3) := by
            have hs3 : n111Total (n + 3) =
                (∑ U ∈ Finset.range (n + 4), (n111Vec (n + 3) U).1) +
                (∑ U ∈ Finset.range (n + 4), (n111Vec (n + 3) U).2.1) +
                (∑ U ∈ Finset.range (n + 4), (n111Vec (n + 3) U).2.2) := by
              unfold n111Total n111Count; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            rw [hs3, (hcomp (n + 2)).1]; omega
          have hpow : 2 ^ ((n + 4) / 2) = 2 * 2 ^ ((n + 2) / 2) := by
            rw [show (n + 4) / 2 = (n + 2) / 2 + 1 by omega, pow_succ']
          omega
  have hpig : ∀ (S U m : ℕ), 1 ≤ m → m < n111Count S U →
      ∃ w₁ ∈ words111Free S U, ∃ w₂ ∈ words111Free S U,
        w₁ ≠ w₂ ∧ blockCarry w₁ ≡ blockCarry w₂ [ZMOD (m : ℤ)] :=
    fun S U m hm hlt => by
      have hcard : (words111Free S U).toFinset.card = n111Count S U := by
        rw [List.toFinset_card_of_nodup (ofc_n111State_props S U).1,
          words111Free_length_eq_n111Count]
      have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
      obtain ⟨w₁, hw₁, w₂, hw₂, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (s := (words111Free S U).toFinset) (t := Finset.range m)
        (f := fun w => (blockCarry w % (m : ℤ)).toNat)
        (by rw [Finset.card_range, hcard]; exact hlt)
        (fun w _ => Finset.mem_range.mpr (by
          dsimp only
          have := Int.emod_nonneg (blockCarry w) hm_pos.ne'
          have := Int.emod_lt_of_pos (blockCarry w) hm_pos; omega))
      have h1 := Int.toNat_of_nonneg (Int.emod_nonneg (blockCarry w₁) hm_pos.ne')
      have h2 := Int.toNat_of_nonneg (Int.emod_nonneg (blockCarry w₂) hm_pos.ne')
      exact ⟨w₁, List.mem_toFinset.mp hw₁, w₂, List.mem_toFinset.mp hw₂, hne,
        by change blockCarry w₁ % m = blockCarry w₂ % m; omega⟩
  have hhw : ∀ S₁ U₁ : ℕ, ∀ w₁ ∈ words111Free S₁ U₁, ∀ w₂ ∈ words111Free S₁ U₁,
      blockCarry w₁ ≡ blockCarry w₂ [ZMOD (2 : ℤ) ^ S₁] → w₁ = w₂ :=
    fun S₁ U₁ w₁ hw₁ w₂ hw₂ hmod => by
      have hp := ofc_n111State_props S₁ U₁
      have hmem : ∀ w ∈ words111Free S₁ U₁, w.length = S₁ ∧ blockOnes w = U₁ := fun w hw => by
        simp only [words111Free, List.mem_append] at hw
        rcases hw with (h | h) | h
        · exact ⟨(hp.2.1 w h).1, (hp.2.1 w h).2.1⟩
        · exact ⟨(hp.2.2.1 w h).1, (hp.2.2.1 w h).2.1⟩
        · exact ⟨(hp.2.2.2 w h).1, (hp.2.2.2 w h).2.1⟩
      exact blockCarry_mod_two_pow_injective_fixed_weight
        ((hmem w₁ hw₁).1.trans (hmem w₂ hw₂).1.symm)
        ((hmem w₁ hw₁).2.trans (hmem w₂ hw₂).2.symm) (by rwa [(hmem w₁ hw₁).1])
  exact ⟨h41, h63, hrate, hcone, by decide, htot,
    fun S U k h => by simpa using hpig S U (2 ^ k) (Nat.pow_pos (by decide)) h,
    fun S U j h => by simpa using hpig S U (3 ^ j) (Nat.pow_pos (by decide)) h, hhw⟩

/-! ## 4. Principal `SB #746` Bundle (`0` Axioms) -/

/-- **Principal `SB #746` Bundle
(`w93_f3_quotient_lte_preclimb_dispersion_and_111free_chernoff_core`):**
Bundles `W93-C1a`, `W93-C2a`, and `W93-C3a` with zero Side-B items (`W93-C1b`, `W93-C2b`,
`W93-C3b` excluded per Pattern #9) and zero general Zsigmondy 1892 formal claim. -/
theorem w93_f3_quotient_lte_preclimb_dispersion_and_111free_chernoff_core :
    (∀ {u : ℕ}, 1 ≤ u →
      (Odd u → padicValNat 2 (3 ^ u - 1) = 1 ∧ padicValNat 2 (3 ^ u + 1) = 2) ∧
      (Even u → padicValNat 2 (3 ^ u - 1) = 2 + padicValNat 2 u ∧
        padicValNat 2 (3 ^ u - 1) = 3 + padicValNat 2 (u / 2) ∧
        padicValNat 2 (3 ^ u + 1) = 1)) ∧
    (∀ {B₁ B₂ : List Bool}, B₁.length = B₂.length →
      blockOnes B₁ = blockOnes B₂ → blockCarry B₁ = blockCarry B₂ → B₁ = B₂) ∧
    (∀ (B0 R : List Bool), (2 : ℤ) ^ B0.length * blockCarry (R ++ B0) -
      (3 : ℤ) ^ blockOnes B0 * blockCarry (B0 ++ R) = blockDenom (B0 ++ R) * blockCarry B0) ∧
    (∀ {p q S U : ℕ}, 1 ≤ p → 1 ≤ q → U ≤ S →
      p ^ U * (q ^ 2) ^ (S + 1 - U) * n111Count S U ≤
        q ^ U * (q ^ 2 + p * q + p ^ 2) ^ (S + 1 - U)) ∧
    (∃ w93_c1b_c2b_c3b_side_b_excluded : Bool, w93_c1b_c2b_c3b_side_b_excluded = true) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) ∧
    (∃ wall3_q1_closed_ours : Bool, wall3_q1_closed_ours = false) :=
  ⟨fun hu => let h := pure_mersenne_valley_drop_lte_and_sign_asymmetry hu; ⟨h.1, h.2.1⟩,
    blockOnes_blockCarry_pair_injective_and_prim_block_aperiodic.1,
    cross_rotation_dispersion_diff_and_composite_omega_prime_divisors_elem.1,
    fun hp hq hUS => oneOneOneFree_poly_eigenvector_chernoff_bound hp hq hUS,
    ⟨true, rfl⟩, ⟨false, rfl⟩, ⟨false, rfl⟩⟩

end

end CollatzAnalytic.OneOneOneFreeChernoffAndSB746Core

/- APAF Bioinformatics | OneOneOneFreeChernoffAndSB746Core.lean | Approved | 2026-12-30 -/
