/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Topology.Order.IntermediateValue
import InvariantFilterSoundness.SyracuseCarryConservation
import InvariantFilterSoundness.ArchimedeanCarryIslands

/-!
# Pillar 1: Scheme-Theoretic `{0, 1}[X]` Frey–Carry Curve (`FreyCarryPolynomialCurve`)

Lifts every odd Syracuse transition `n ↦ T_odd(n) = (3n + 1) / 2^{v₂(3n+1)}` from an
elementary arithmetic equation in `ℤ` to an exact polynomial identity over `ℤ[X]` (just as the
Frey curve lifts an additive ABC / Fermat identity into an elliptic curve whose conductor and
specialisations unify distinct invariants):

`(X + 1) * f_n(X) + 1 - X^k * f_{T_odd(n)}(X) = (2 - X) * Q_n(X)`,

where `f_m(X) ∈ {0, 1}[X]` is the binary generating polynomial of `m`, `k = v₂(3n + 1)`, and
`Q_n(X) ∈ {0, 1}[X]` is the unique ripple-carry curve with `Q_n(0) = 1`.

Formalises `9` universal (`∀`) principal theorems with zero `sorryAx` and zero
`Lean.ofReduceBool`:
1. `binPoly_coeff_zero_or_one_and_evals`: coefficient `{0, 1}` stiffness and simultaneous
   specialisations at `X ∈ {2, 1, 0, -1}` (`n`, `s₂(n)`, parity, `mod 3`).
2. `binPoly_add_rippleCarry_curve_eq`: general `ℕ`-addition Frey–carry curve over `ℤ[X]`.
3. `syracuse_frey_carry_curve_identity_and_unique`: existence, uniqueness, and constant term `1`.
4. `syracuse_frey_curve_multifiber_unification`: `X = 1` recovers Hamming-carry conservation
   (`popcount2 (syracuseCarryInt n) = carries₂(2n, n+1) + v₂(n+1)`) and `X = -1` gives the
   `3`-adic parity obstruction.
5. `syracuse_carry_cyclotomic_prefix_decomp`: exact `v₂(3n + 1)` cyclotomic trailing-ones
   prefix `Q_n(X) = (∑_{j<k} X^j) + X^k * R_n(X)` and `2^k ∣ syracuseCarryInt n + 1`.
6. `syracuse_zariski_tangent_jet_step_conservation`: `X = 2` Zariski tangent jet identity.
7. `syracuse_cycle_curve_and_zariski_jet_divisibility`: `m`-step cycle polynomial identity and
   exact `(2^S - 3^m)` Zariski jet divisibility.
8. `perron_frobenius_characteristic_root_unique`: unique real `(X + 1)^m = X^S` root in `(1, 2)`.
9. `f1_minus_foil_fibbinary_carry_free_iff`: Foil `F1` (`3n - 1`) signed curve with `Q_n^-(0) = 0`
   and exact carry-free witnesses (`n ∈ {5, 17, 37}`).
-/

namespace InvariantFilterSoundness

open scoped BigOperators
open Polynomial

/-- Binary generating polynomial `f_n(X) ∈ {0, 1}[X]` (`f_n(2) = n`, `f_n(1) = s₂(n)`). -/
noncomputable def binPoly (n : ℕ) : Polynomial ℤ :=
  if h : n = 0 then 0
  else Polynomial.C ((n % 2 : ℕ) : ℤ) + Polynomial.X * binPoly (n / 2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- Integer encoding the bit-by-bit ripple carries out of bit positions `0, 1, ...`
when adding `a + b + (if c then 1 else 0)`. -/
def rippleCarryBits (a b : ℕ) (c : Bool) : ℕ :=
  if h : a = 0 ∧ b = 0 then 0
  else
    let sum := a % 2 + b % 2 + (if c then 1 else 0)
    let c' := decide (2 ≤ sum)
    (if c' then 1 else 0) + 2 * rippleCarryBits (a / 2) (b / 2) c'
termination_by a + b
decreasing_by
  have ha_or_hb : 0 < a ∨ 0 < b := by omega
  rcases ha_or_hb with ha | hb
  · have hda : a / 2 < a := Nat.div_lt_self ha (by decide)
    have hdb : b / 2 ≤ b := Nat.div_le_self b 2
    omega
  · have _hda : a / 2 ≤ a := Nat.div_le_self a 2
    have hdb : b / 2 < b := Nat.div_lt_self hb (by decide)
    omega

/-- Ripple-carry integer for `2n + n + 1 = 3n + 1`. -/
def syracuseCarryInt (n : ℕ) : ℕ := rippleCarryBits (2 * n) n true

/-- The `{0, 1}[X]` Frey–carry polynomial `Q_n(X)` of an odd Syracuse step. -/
noncomputable def syracuseCarryPoly (n : ℕ) : Polynomial ℤ := binPoly (syracuseCarryInt n)

/-- Cyclotomic geometric prefix `∑_{j < k} X^j` in `ℤ[X]`. -/
noncomputable def geomPoly : ℕ → Polynomial ℤ
  | 0 => 0
  | k + 1 => 1 + Polynomial.X * geomPoly k

/-- Foil `F1` (`3n - 1`) ripple-carry integer for `2n + (n - 1) + 0 = 3n - 1`. -/
def f1CarryInt (n : ℕ) : ℕ := rippleCarryBits (2 * n) (n - 1) false

/-- Foil `F1` (`3n - 1`) Frey–carry polynomial `Q_n^-(X)`. -/
noncomputable def f1CarryPoly (n : ℕ) : Polynomial ℤ := binPoly (f1CarryInt n)

@[simp] lemma binPoly_zero : binPoly 0 = 0 := by rw [binPoly]; simp

lemma binPoly_ne_zero_eq {n : ℕ} (hn : n ≠ 0) :
    binPoly n = Polynomial.C ((n % 2 : ℕ) : ℤ) + Polynomial.X * binPoly (n / 2) := by
  conv_lhs => rw [binPoly]
  simp [hn]

lemma binPoly_two_mul (k : ℕ) : binPoly (2 * k) = Polynomial.X * binPoly k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [binPoly_ne_zero_eq (by omega)]
    have hm : (2 * k) % 2 = 0 := by omega
    have hd : (2 * k) / 2 = k := by omega
    simp [hm, hd]

lemma binPoly_two_mul_add_one (k : ℕ) :
    binPoly (2 * k + 1) = 1 + Polynomial.X * binPoly k := by
  rw [binPoly_ne_zero_eq (by omega)]
  have hm : (2 * k + 1) % 2 = 1 := by omega
  have hd : (2 * k + 1) / 2 = k := by omega
  simp [hm, hd]

lemma binPoly_two_pow_mul (k m : ℕ) :
    binPoly (2 ^ k * m) = Polynomial.X ^ k * binPoly m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, binPoly_two_mul, ih, ← mul_assoc, ← pow_succ']

lemma binPoly_step_decomp (n : ℕ) :
    binPoly n = Polynomial.C ((n % 2 : ℕ) : ℤ) + Polynomial.X * binPoly (n / 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact binPoly_ne_zero_eq hn

@[simp] lemma rippleCarryBits_zero_zero (c : Bool) : rippleCarryBits 0 0 c = 0 := by
  rw [rippleCarryBits]; simp

lemma rippleCarryBits_step {a b : ℕ} (h : ¬(a = 0 ∧ b = 0)) (c : Bool) :
    rippleCarryBits a b c =
      (if decide (2 ≤ a % 2 + b % 2 + if c then 1 else 0) then 1 else 0) +
        2 * rippleCarryBits (a / 2) (b / 2)
          (decide (2 ≤ a % 2 + b % 2 + if c then 1 else 0)) := by
  conv_lhs => rw [rippleCarryBits]
  simp [h]

/-- **Theorem 1 (Coefficient `{0, 1}` Stiffness & Multi-Fibre Evaluation):**
Every `binPoly n` has coefficients in `{0, 1}` and simultaneously evaluates to `n` at `X = 2`,
`s₂(n)` at `X = 1`, `n mod 2` at `X = 0`, and `≡ n (mod 3)` at `X = -1`. -/
theorem binPoly_coeff_zero_or_one_and_evals (n : ℕ) :
    (∀ i, (binPoly n).coeff i = 0 ∨ (binPoly n).coeff i = 1) ∧
    (binPoly n).eval 2 = (n : ℤ) ∧
    (binPoly n).eval 1 = (popcount2 n : ℤ) ∧
    (binPoly n).eval 0 = ((n % 2 : ℕ) : ℤ) ∧
    ((binPoly n).eval (-1) - (n : ℤ)) % 3 = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [popcount2_zero]
    · obtain ⟨ih_coeff, ih2, ih1, _, ihm1⟩ := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))
      rw [binPoly_ne_zero_eq hn]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i
        cases i with
        | zero =>
          simp only [coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]
          have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
          rcases hmod with h0 | h1
          · left; simp [h0]
          · right; simp [h1]
        | succ i =>
          simp only [coeff_add, coeff_C_succ, coeff_X_mul, zero_add]
          exact ih_coeff i
      · simp only [eval_add, eval_C, eval_mul, eval_X, ih2]
        omega
      · have hpop : popcount2 n = n % 2 + popcount2 (n / 2) := by
          conv_lhs => rw [popcount2]
          simp [hn]
        simp only [eval_add, eval_C, eval_mul, eval_X, ih1, hpop]
        omega
      · simp only [eval_add, eval_C, eval_mul, eval_X, zero_mul, add_zero]
      · simp only [eval_add, eval_C, eval_mul, eval_X]
        have hn_eq : (n : ℤ) = (n % 2 : ℕ) + 2 * ((n / 2 : ℕ) : ℤ) := by omega
        have hstep :
            ((n % 2 : ℕ) : ℤ) + (-1) * (binPoly (n / 2)).eval (-1) - (n : ℤ) =
              -((binPoly (n / 2)).eval (-1) - ((n / 2 : ℕ) : ℤ)) - 3 * ((n / 2 : ℕ) : ℤ) := by
          rw [hn_eq]; ring
        rw [hstep]
        omega

/-- **Theorem 2 (General Ripple-Carry Frey Curve Equation in `ℤ[X]`):**
For all `a b : ℕ` and carry-in `c : Bool`,
`f_a(X) + f_b(X) + c - f_{a + b + c}(X) = (2 - X) * f_{rippleCarryBits a b c}(X)`. -/
theorem binPoly_add_rippleCarry_curve_eq (a b : ℕ) (c : Bool) :
    binPoly a + binPoly b + (if c then (1 : Polynomial ℤ) else 0) -
        binPoly (a + b + if c then 1 else 0) =
      (2 - Polynomial.X) * binPoly (rippleCarryBits a b c) := by
  induction ha_ind : a + b using Nat.strongRecOn generalizing a b c with
  | ind N ih =>
    subst ha_ind
    by_cases h0 : a = 0 ∧ b = 0
    · rcases h0 with ⟨rfl, rfl⟩
      have hb1 : binPoly 1 = 1 := by simpa using binPoly_two_mul_add_one 0
      cases c <;> simp [hb1]
    · have hsum_lt : a / 2 + b / 2 < a + b := by
        have : 0 < a ∨ 0 < b := by omega
        rcases this with ha | hb <;> omega
      let cin : ℕ := if c then 1 else 0
      let sum := a % 2 + b % 2 + cin
      let c' : Bool := decide (2 ≤ sum)
      let cout : ℕ := if c' then 1 else 0
      have ih_sub := ih (a / 2 + b / 2) hsum_lt (a / 2) (b / 2) c' rfl
      have hr : rippleCarryBits a b c = cout + 2 * rippleCarryBits (a / 2) (b / 2) c' := by
        exact rippleCarryBits_step h0 c
      have hbin_r :
          binPoly (rippleCarryBits a b c) =
            Polynomial.C (cout : ℤ) + Polynomial.X * binPoly (rippleCarryBits (a / 2) (b / 2) c') := by
        rw [hr]
        by_cases hc' : c' = true
        · have hcout : cout = 1 := by simp [cout, hc']
          rw [hc', hcout, add_comm 1 _, binPoly_two_mul_add_one]
          simp
        · have hc'f : c' = false := Bool.eq_false_iff.mpr hc'
          have hcout : cout = 0 := by simp [cout, hc'f]
          rw [hc'f, hcout, zero_add, binPoly_two_mul]
          simp
      have ha_dec : binPoly a = Polynomial.C ((a % 2 : ℕ) : ℤ) + Polynomial.X * binPoly (a / 2) :=
        binPoly_step_decomp a
      have hb_dec : binPoly b = Polynomial.C ((b % 2 : ℕ) : ℤ) + Polynomial.X * binPoly (b / 2) :=
        binPoly_step_decomp b
      have hbit : sum % 2 + 2 * cout = sum := by
        dsimp [cout, c', sum, cin]
        rcases c <;> rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [ha, hb]
      have htot_eq :
          a + b + cin = (sum % 2) + 2 * (a / 2 + b / 2 + cout) := by
        dsimp [sum]; omega
      have htot_mod : (a + b + cin) % 2 = sum % 2 := by omega
      have htot_div : (a + b + cin) / 2 = a / 2 + b / 2 + cout := by omega
      have hbin_sum :
          binPoly (a + b + cin) =
            Polynomial.C ((sum % 2 : ℕ) : ℤ) + Polynomial.X * binPoly (a / 2 + b / 2 + cout) := by
        rw [binPoly_step_decomp (a + b + cin), htot_mod, htot_div]
      have hc_eq : (if c then (1 : Polynomial ℤ) else 0) = Polynomial.C (cin : ℤ) := by
        cases c <;> simp [cin]
      have hcin_eq : (if c' then (1 : Polynomial ℤ) else 0) = Polynomial.C (cout : ℤ) := by
        dsimp [cout]
        by_cases hcs : c' = true <;> simp [hcs]
      have hC_sum :
          Polynomial.C ((a % 2 : ℕ) : ℤ) + Polynomial.C ((b % 2 : ℕ) : ℤ) +
              Polynomial.C (cin : ℤ) - Polynomial.C ((sum % 2 : ℕ) : ℤ) =
            2 * Polynomial.C (cout : ℤ) := by
        simp only [← map_add, ← map_sub]
        have hZ : ((a % 2 : ℕ) : ℤ) + ((b % 2 : ℕ) : ℤ) + (cin : ℤ) - ((sum % 2 : ℕ) : ℤ) =
            2 * (cout : ℤ) := by
          dsimp [sum] at hbit ⊢
          omega
        rw [hZ, show (2 : ℤ) * (cout : ℤ) = ((2 : ℕ) : ℤ) * (cout : ℤ) by norm_num,
          map_mul, show Polynomial.C ((2 : ℕ) : ℤ) = (2 : Polynomial ℤ) by norm_num]
      have ih_sub' :
          binPoly (a / 2) + binPoly (b / 2) + Polynomial.C (cout : ℤ) -
              binPoly (a / 2 + b / 2 + cout) =
            (2 - Polynomial.X) * binPoly (rippleCarryBits (a / 2) (b / 2) c') := by
        have hcout_nat : (if c' = true then 1 else 0) = cout := rfl
        rw [hcout_nat] at ih_sub
        rw [hcin_eq] at ih_sub
        exact ih_sub
      calc
        binPoly a + binPoly b + (if c then (1 : Polynomial ℤ) else 0) -
            binPoly (a + b + if c then 1 else 0)
            = (Polynomial.C ((a % 2 : ℕ) : ℤ) + Polynomial.C ((b % 2 : ℕ) : ℤ) +
                Polynomial.C (cin : ℤ) - Polynomial.C ((sum % 2 : ℕ) : ℤ)) +
              Polynomial.X * (binPoly (a / 2) + binPoly (b / 2) +
                Polynomial.C (cout : ℤ) - binPoly (a / 2 + b / 2 + cout)) -
              Polynomial.X * Polynomial.C (cout : ℤ) := by
              rw [ha_dec, hb_dec, hc_eq, show (if c then 1 else 0) = cin from rfl, hbin_sum]
              ring
        _ = 2 * Polynomial.C (cout : ℤ) +
              Polynomial.X * ((2 - Polynomial.X) * binPoly (rippleCarryBits (a / 2) (b / 2) c')) -
              Polynomial.X * Polynomial.C (cout : ℤ) := by
              rw [hC_sum, ih_sub']
        _ = (2 - Polynomial.X) *
              (Polynomial.C (cout : ℤ) + Polynomial.X * binPoly (rippleCarryBits (a / 2) (b / 2) c')) := by
              ring
        _ = (2 - Polynomial.X) * binPoly (rippleCarryBits a b c) := by
              rw [← hbin_r]

private lemma two_sub_X_ne_zero : (2 - Polynomial.X : Polynomial ℤ) ≠ 0 := by
  intro h
  have hev := congrArg (Polynomial.eval 0) h
  simp at hev

/-- **Theorem 3 (Syracuse Frey–Carry Curve Existence, Uniqueness & Constant Term `1`):**
For every odd `n`, `syracuseCarryPoly n` is the unique solution `Q ∈ ℤ[X]` to
`(X + 1) * f_n(X) + 1 - X^{v₂(3n+1)} * f_{T_odd(n)}(X) = (2 - X) * Q(X)`, and `Q_n(0) = 1`. -/
theorem syracuse_frey_carry_curve_identity_and_unique {n : ℕ} (hodd : n % 2 = 1) :
    ((Polynomial.X + 1) * binPoly n + 1 -
        Polynomial.X ^ padicValNat 2 (3 * n + 1) * binPoly (syracuseOdd n) =
      (2 - Polynomial.X) * syracuseCarryPoly n) ∧
    (∀ Q : Polynomial ℤ,
      (Polynomial.X + 1) * binPoly n + 1 -
          Polynomial.X ^ padicValNat 2 (3 * n + 1) * binPoly (syracuseOdd n) =
        (2 - Polynomial.X) * Q → Q = syracuseCarryPoly n) ∧
    (syracuseCarryPoly n).eval 0 = 1 := by
  have hcurve := binPoly_add_rippleCarry_curve_eq (2 * n) n true
  have h2n_eq : binPoly (2 * n) + binPoly n + 1 = (Polynomial.X + 1) * binPoly n + 1 := by
    rw [binPoly_two_mul]; ring
  have hdiv2 : 2 ^ padicValNat 2 (3 * n + 1) ∣ 3 * n + 1 := by
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mpr le_rfl
  have h3n_eq : 2 ^ padicValNat 2 (3 * n + 1) * syracuseOdd n = 3 * n + 1 := by
    unfold syracuseOdd
    exact Nat.mul_div_cancel' hdiv2
  have hrhs_pow :
      binPoly (2 * n + n + 1) =
        Polynomial.X ^ padicValNat 2 (3 * n + 1) * binPoly (syracuseOdd n) := by
    conv_lhs => rw [show 2 * n + n + 1 = 3 * n + 1 by ring, ← h3n_eq, binPoly_two_pow_mul]
  have hid :
      (Polynomial.X + 1) * binPoly n + 1 -
          Polynomial.X ^ padicValNat 2 (3 * n + 1) * binPoly (syracuseOdd n) =
        (2 - Polynomial.X) * syracuseCarryPoly n := by
    unfold syracuseCarryPoly syracuseCarryInt
    simpa [h2n_eq, hrhs_pow] using hcurve
  refine ⟨hid, ?_, ?_⟩
  · intro Q hQ
    have hmul : (2 - Polynomial.X) * Q = (2 - Polynomial.X) * syracuseCarryPoly n :=
      hQ.symm.trans hid
    exact mul_left_cancel₀ two_sub_X_ne_zero hmul
  · have hn0 : ¬(2 * n = 0 ∧ n = 0) := by omega
    have hr := rippleCarryBits_step hn0 true
    have hc' : decide (2 ≤ (2 * n) % 2 + n % 2 + if true = true then 1 else 0) = true := by
      simp [hodd]
    have hmod_c : syracuseCarryInt n % 2 = 1 := by
      unfold syracuseCarryInt
      rw [hr, hc']
      simp
    have hev := (binPoly_coeff_zero_or_one_and_evals (syracuseCarryInt n)).2.2.2.1
    unfold syracuseCarryPoly
    rw [hev, hmod_c]
    rfl

/-- **Theorem 4 (Multi-Fibre Unification at `X = 1` and `X = -1`):**
Specialising the curve `syracuseCarryPoly n` to `X = 1` recovers exact Hamming-carry
conservation (`s₂(syracuseCarryInt n) = carries₂(2n, n+1) + v₂(n+1)`), and specialising to
`X = -1` yields `3 * Q_n(-1) = 1 - (-1)^k * f_{T_odd(n)}(-1)`. -/
theorem syracuse_frey_curve_multifiber_unification {n : ℕ} (hodd : n % 2 = 1) :
    popcount2 (syracuseCarryInt n) = carries2 (2 * n) (n + 1) + padicValNat 2 (n + 1) ∧
    3 * (syracuseCarryPoly n).eval (-1) =
      1 - (-1 : ℤ) ^ padicValNat 2 (3 * n + 1) * (binPoly (syracuseOdd n)).eval (-1) := by
  obtain ⟨hid, _, _⟩ := syracuse_frey_carry_curve_identity_and_unique hodd
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  have hcons := syracuse_hamming_carry_run_conservation m
  have hev1 := congrArg (Polynomial.eval 1) hid
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat, one_pow] at hev1
  have hf1_n : (binPoly (2 * m + 1)).eval 1 = (popcount2 (2 * m + 1) : ℤ) :=
    (binPoly_coeff_zero_or_one_and_evals (2 * m + 1)).2.2.1
  have hf1_t : (binPoly (syracuseOdd (2 * m + 1))).eval 1 =
      (popcount2 (syracuseOdd (2 * m + 1)) : ℤ) :=
    (binPoly_coeff_zero_or_one_and_evals (syracuseOdd (2 * m + 1))).2.2.1
  have hf1_c : (syracuseCarryPoly (2 * m + 1)).eval 1 =
      (popcount2 (syracuseCarryInt (2 * m + 1)) : ℤ) :=
    (binPoly_coeff_zero_or_one_and_evals (syracuseCarryInt (2 * m + 1))).2.2.1
  rw [hf1_n, hf1_t, hf1_c] at hev1
  have hconsZ :
      (popcount2 (syracuseOdd (2 * m + 1)) : ℤ) + (padicValNat 2 (2 * m + 2) : ℤ) +
          (carries2 (2 * (2 * m + 1)) (2 * m + 2) : ℤ) =
        2 * (popcount2 (2 * m + 1) : ℤ) + 1 := by
    exact_mod_cast hcons
  have hpopZ : (popcount2 (syracuseCarryInt (2 * m + 1)) : ℤ) =
      (carries2 (2 * (2 * m + 1)) (2 * m + 1 + 1) : ℤ) + (padicValNat 2 (2 * m + 1 + 1) : ℤ) := by
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring]
    linarith
  have hpop : popcount2 (syracuseCarryInt (2 * m + 1)) =
      carries2 (2 * (2 * m + 1)) (2 * m + 1 + 1) + padicValNat 2 (2 * m + 1 + 1) := by
    exact_mod_cast hpopZ
  refine ⟨hpop, ?_⟩
  have hevm1 := congrArg (Polynomial.eval (-1)) hid
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] at hevm1
  linarith

private lemma rippleCarryBits_trailing_ones_of_dvd :
    ∀ k a b : ℕ, 2 ^ k ∣ a + b + 1 → rippleCarryBits a b true % 2 ^ k = 2 ^ k - 1
  | 0, a, b, _ => Nat.mod_one (rippleCarryBits a b true)
  | k + 1, a, b, hdvd => by
    have h2 : 2 ∣ a + b + 1 :=
      dvd_trans (dvd_pow_self 2 (by omega : k + 1 ≠ 0)) hdvd
    have hpar : a % 2 + b % 2 = 1 := by omega
    have hne : ¬(a = 0 ∧ b = 0) := by omega
    have hstep := rippleCarryBits_step hne true
    have hc' : decide (2 ≤ a % 2 + b % 2 + if true = true then 1 else 0) = true := by
      simp [hpar]
    have hdvd' : 2 ^ k ∣ a / 2 + b / 2 + 1 := by
      rw [pow_succ'] at hdvd
      have hab_eq : a + b + 1 = 2 * (a / 2 + b / 2 + 1) := by omega
      rw [hab_eq] at hdvd
      exact (Nat.mul_dvd_mul_iff_left (by decide)).mp hdvd
    have ih := rippleCarryBits_trailing_ones_of_dvd k (a / 2) (b / 2) hdvd'
    rw [hstep, hc']
    simp only [↓reduceIte]
    have hp1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hr := Nat.div_add_mod (rippleCarryBits (a / 2) (b / 2) true) (2 ^ k)
    have hmod_lt : rippleCarryBits (a / 2) (b / 2) true % 2 ^ k < 2 ^ k := Nat.mod_lt _ hp1
    rw [ih] at hr
    set q := rippleCarryBits (a / 2) (b / 2) true / 2 ^ k
    have hexpr : 1 + 2 * rippleCarryBits (a / 2) (b / 2) true =
        (2 * 2 ^ k) * q + (2 * 2 ^ k - 1) := by
      have hmul_assoc : 2 * (2 ^ k * q) = (2 * 2 ^ k) * q := by ring
      calc 1 + 2 * rippleCarryBits (a / 2) (b / 2) true
          = 1 + 2 * (2 ^ k * q + (2 ^ k - 1)) := by rw [← hr]
        _ = (2 * 2 ^ k) * q + (2 * 2 ^ k - 1) := by omega
    rw [pow_succ', hexpr, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private lemma binPoly_geom_prefix_of_mod_eq (k m : ℕ) (hmod : m % 2 ^ k = 2 ^ k - 1) :
    binPoly m = geomPoly k + Polynomial.X ^ k * binPoly (m / 2 ^ k) := by
  induction k generalizing m with
  | zero => simp [geomPoly]
  | succ k ih =>
    have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hm_mod2k1 : m % (2 * 2 ^ k) = 2 * 2 ^ k - 1 := by
      simpa [pow_succ'] using hmod
    have hm_split := Nat.div_add_mod m (2 * 2 ^ k)
    rw [hm_mod2k1] at hm_split
    set Q := m / (2 * 2 ^ k)
    have hmul_assoc : 2 * 2 ^ k * Q = 2 * (2 ^ k * Q) := by ring
    have hm_decomp : m = 2 * (2 ^ k * Q + (2 ^ k - 1)) + 1 := by
      calc m = 2 * 2 ^ k * Q + (2 * 2 ^ k - 1) := hm_split.symm
        _ = 2 * (2 ^ k * Q + (2 ^ k - 1)) + 1 := by omega
    have hm_odd : m % 2 = 1 := by omega
    have hm_half : m / 2 = 2 ^ k * Q + (2 ^ k - 1) := by omega
    have hm_div_mod : (m / 2) % 2 ^ k = 2 ^ k - 1 := by
      rw [hm_half, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hm_div_div : (m / 2) / 2 ^ k = m / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [binPoly_ne_zero_eq (by omega), hm_odd, ih (m / 2) hm_div_mod, hm_div_div]
    simp only [Nat.cast_one, map_one, geomPoly]
    rw [pow_succ']
    ring

/-- **Theorem 5 (Exact Cyclotomic `v₂(3n + 1)` Prefix & Divisibility):**
For every odd `n` with `k = v₂(3n + 1)`, the lowest `k` coefficients of `Q_n(X)` are all `1`:
`Q_n(X) = geomPoly k + X^k * binPoly (syracuseCarryInt n / 2^k)` and `2^k ∣ syracuseCarryInt n + 1`. -/
theorem syracuse_carry_cyclotomic_prefix_decomp {n : ℕ} (hodd : n % 2 = 1) :
    syracuseCarryPoly n =
      geomPoly (padicValNat 2 (3 * n + 1)) +
        Polynomial.X ^ padicValNat 2 (3 * n + 1) *
          binPoly (syracuseCarryInt n / 2 ^ padicValNat 2 (3 * n + 1)) ∧
    2 ^ padicValNat 2 (3 * n + 1) ∣ syracuseCarryInt n + 1 ∧
    2 ^ padicValNat 2 (3 * n + 1) - 1 ≤ syracuseCarryInt n := by
  let k := padicValNat 2 (3 * n + 1)
  have hdvd : 2 ^ k ∣ 2 * n + n + 1 := by
    rw [show 2 * n + n + 1 = 3 * n + 1 by ring]
    dsimp [k]
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mpr le_rfl
  have hmod : syracuseCarryInt n % 2 ^ k = 2 ^ k - 1 :=
    rippleCarryBits_trailing_ones_of_dvd k (2 * n) n hdvd
  have hpoly : syracuseCarryPoly n =
      geomPoly k + Polynomial.X ^ k * binPoly (syracuseCarryInt n / 2 ^ k) :=
    binPoly_geom_prefix_of_mod_eq k (syracuseCarryInt n) hmod
  have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hdiv_mod := Nat.div_add_mod (syracuseCarryInt n) (2 ^ k)
  rw [hmod] at hdiv_mod
  have hmul_s : 2 ^ k * (syracuseCarryInt n / 2 ^ k + 1) =
      2 ^ k * (syracuseCarryInt n / 2 ^ k) + 2 ^ k := by ring
  have hsuc_eq : syracuseCarryInt n + 1 = 2 ^ k * (syracuseCarryInt n / 2 ^ k + 1) := by
    omega
  have hdvd_c : 2 ^ k ∣ syracuseCarryInt n + 1 := ⟨syracuseCarryInt n / 2 ^ k + 1, hsuc_eq⟩
  have hle_c : 2 ^ k - 1 ≤ syracuseCarryInt n := by omega
  exact ⟨hpoly, hdvd_c, hle_c⟩

private lemma padicValNat_three_mul_add_one_pos {n : ℕ} (hodd : n % 2 = 1) :
    1 ≤ padicValNat 2 (3 * n + 1) := by
  have hdvd : 2 ^ 1 ∣ 3 * n + 1 := by omega
  rw [Nat.padicValNat_def]
  exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp hdvd

/-- **Theorem 6 (Zariski Tangent Jet Conservation at `X = 2`):**
Differentiating the Frey–carry curve at `X = 2` yields the exact differential–arithmetic law:
`syracuseCarryInt n + n + 3 * f_n'(2) = k * 2^(k-1) * T_odd(n) + 2^k * f_{T_odd(n)}'(2)`. -/
theorem syracuse_zariski_tangent_jet_step_conservation {n : ℕ} (hodd : n % 2 = 1) :
    (syracuseCarryInt n : ℤ) + (n : ℤ) + 3 * (Polynomial.derivative (binPoly n)).eval 2 =
      (padicValNat 2 (3 * n + 1) : ℤ) * 2 ^ (padicValNat 2 (3 * n + 1) - 1) *
          (syracuseOdd n : ℤ) +
        2 ^ padicValNat 2 (3 * n + 1) *
          (Polynomial.derivative (binPoly (syracuseOdd n))).eval 2 := by
  let k := padicValNat 2 (3 * n + 1)
  have hk_pos : 1 ≤ k := padicValNat_three_mul_add_one_pos hodd
  obtain ⟨hid, _, _⟩ := syracuse_frey_carry_curve_identity_and_unique hodd
  have hdiff := congrArg (fun p => (Polynomial.derivative p).eval 2) hid
  have hderiv_l :
      (Polynomial.derivative
          ((Polynomial.X + 1) * binPoly n + 1 -
            Polynomial.X ^ k * binPoly (syracuseOdd n))).eval 2 =
        (n : ℤ) + 3 * (Polynomial.derivative (binPoly n)).eval 2 -
          ((k : ℤ) * 2 ^ (k - 1) * (syracuseOdd n : ℤ) +
            2 ^ k * (Polynomial.derivative (binPoly (syracuseOdd n))).eval 2) := by
    simp only [map_sub, map_add, Polynomial.derivative_one, Polynomial.derivative_mul,
      Polynomial.derivative_X_pow, Polynomial.derivative_X]
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_zero]
    have hfn2 : (binPoly n).eval 2 = (n : ℤ) := (binPoly_coeff_zero_or_one_and_evals n).2.1
    have hftn2 : (binPoly (syracuseOdd n)).eval 2 = (syracuseOdd n : ℤ) :=
      (binPoly_coeff_zero_or_one_and_evals (syracuseOdd n)).2.1
    rw [hfn2, hftn2]
    ring
  have hderiv_r :
      (Polynomial.derivative ((2 - Polynomial.X) * syracuseCarryPoly n)).eval 2 =
        -(syracuseCarryInt n : ℤ) := by
    have hd2X : Polynomial.derivative (2 - Polynomial.X : Polynomial ℤ) = -1 := by
      simp
    simp only [Polynomial.derivative_mul, hd2X, eval_add, eval_mul, eval_sub, eval_ofNat, eval_X,
      eval_neg, eval_one]
    have hq2 : (syracuseCarryPoly n).eval 2 = (syracuseCarryInt n : ℤ) :=
      (binPoly_coeff_zero_or_one_and_evals (syracuseCarryInt n)).2.1
    rw [hq2]
    ring
  rw [hderiv_l, hderiv_r] at hdiff
  linarith

/-- Open `t`-step odd Syracuse polynomial trajectory curve over `ℤ[X]`. -/
lemma syracuse_open_trajectory_curve (x : ℕ → ℕ)
    (hodd : ∀ t, x t % 2 = 1) (hstep : ∀ t, x (t + 1) = syracuseOdd (x t)) :
    ∀ t : ℕ,
      (Polynomial.X + 1) ^ t * binPoly (x 0) +
          (∑ j ∈ Finset.range t,
            (Polynomial.X + 1) ^ (t - 1 - j) *
              Polynomial.X ^ (∑ i ∈ Finset.range j, padicValNat 2 (3 * x i + 1))) -
          Polynomial.X ^ (∑ i ∈ Finset.range t, padicValNat 2 (3 * x i + 1)) * binPoly (x t) =
        (2 - Polynomial.X) *
          (∑ j ∈ Finset.range t,
            (Polynomial.X + 1) ^ (t - 1 - j) *
              Polynomial.X ^ (∑ i ∈ Finset.range j, padicValNat 2 (3 * x i + 1)) *
              syracuseCarryPoly (x j)) := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    let P := fun u => ∑ i ∈ Finset.range u, padicValNat 2 (3 * x i + 1)
    let B : ℕ → Polynomial ℤ := fun u =>
      ∑ j ∈ Finset.range u, (Polynomial.X + 1) ^ (u - 1 - j) * Polynomial.X ^ P j
    let Q : ℕ → Polynomial ℤ := fun u =>
      ∑ j ∈ Finset.range u,
        (Polynomial.X + 1) ^ (u - 1 - j) * Polynomial.X ^ P j * syracuseCarryPoly (x j)
    have hP_succ : P (t + 1) = P t + padicValNat 2 (3 * x t + 1) := by
      simp [P, Finset.sum_range_succ]
    have hB_succ : B (t + 1) = (Polynomial.X + 1) * B t + Polynomial.X ^ P t := by
      simp only [B]
      rw [Finset.sum_range_succ, show t + 1 - 1 - t = 0 by omega, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hj_lt : j < t := Finset.mem_range.mp hj
      have hsub : t - j = (t - 1 - j) + 1 := by omega
      rw [show t + 1 - 1 - j = t - j by omega, hsub, pow_succ', mul_assoc]
    have hQ_succ :
        Q (t + 1) = (Polynomial.X + 1) * Q t + Polynomial.X ^ P t * syracuseCarryPoly (x t) := by
      simp only [Q]
      rw [Finset.sum_range_succ, show t + 1 - 1 - t = 0 by omega, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hj_lt : j < t := Finset.mem_range.mp hj
      have hsub : t - j = (t - 1 - j) + 1 := by omega
      rw [show t + 1 - 1 - j = t - j by omega, hsub, pow_succ']
      ring
    obtain ⟨hid_t, _, _⟩ := syracuse_frey_carry_curve_identity_and_unique (hodd t)
    rw [← hstep t] at hid_t
    change (Polynomial.X + 1) ^ t * binPoly (x 0) + B t - Polynomial.X ^ P t * binPoly (x t) =
        (2 - Polynomial.X) * Q t at ih
    change (Polynomial.X + 1) ^ (t + 1) * binPoly (x 0) + B (t + 1) -
        Polynomial.X ^ P (t + 1) * binPoly (x (t + 1)) =
      (2 - Polynomial.X) * Q (t + 1)
    rw [hB_succ, hQ_succ, hP_succ, pow_succ', pow_add]
    calc
      (Polynomial.X + 1) * (Polynomial.X + 1) ^ t * binPoly (x 0) +
          ((Polynomial.X + 1) * B t + Polynomial.X ^ P t) -
          Polynomial.X ^ P t * Polynomial.X ^ padicValNat 2 (3 * x t + 1) * binPoly (x (t + 1))
          = (Polynomial.X + 1) * ((Polynomial.X + 1) ^ t * binPoly (x 0) + B t -
              Polynomial.X ^ P t * binPoly (x t)) +
            Polynomial.X ^ P t * ((Polynomial.X + 1) * binPoly (x t) + 1 -
              Polynomial.X ^ padicValNat 2 (3 * x t + 1) * binPoly (x (t + 1))) := by ring
      _ = (Polynomial.X + 1) * ((2 - Polynomial.X) * Q t) +
            Polynomial.X ^ P t * ((2 - Polynomial.X) * syracuseCarryPoly (x t)) := by
            rw [ih, hid_t]
      _ = (2 - Polynomial.X) *
            ((Polynomial.X + 1) * Q t + Polynomial.X ^ P t * syracuseCarryPoly (x t)) := by ring

/-- **Theorem 7 (Cycle Polynomial Equation & Zariski Jet Divisibility):**
Along any periodic odd Syracuse orbit `x` of period `m ≥ 1` (`x m = x 0`), the step curves
telescope to an exact cycle identity over `ℤ[X]`, and differentiating at `X = 2` forces
`((2 : ℤ)^S - 3^m) ∣ ((S * 2^(S-1) - m * 3^(m-1)) * x 0 - cycleBohmPoly'(2) - cycleCarryPoly(2))`. -/
theorem syracuse_cycle_curve_and_zariski_jet_divisibility (m : ℕ) (hm : 1 ≤ m)
    (x : ℕ → ℕ) (hodd : ∀ t, x t % 2 = 1)
    (hstep : ∀ t, x (t + 1) = syracuseOdd (x t)) (hper : x m = x 0) :
    let partHalving := fun t => ∑ j ∈ Finset.range t, padicValNat 2 (3 * x j + 1)
    let S := partHalving m
    let cycleBohmPoly :=
      ∑ t ∈ Finset.range m, (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ partHalving t
    let cycleCarryPoly :=
      ∑ t ∈ Finset.range m,
        (Polynomial.X + 1) ^ (m - 1 - t) * Polynomial.X ^ partHalving t * syracuseCarryPoly (x t)
    (((Polynomial.X + 1) ^ m - Polynomial.X ^ S) * binPoly (x 0) + cycleBohmPoly =
        (2 - Polynomial.X) * cycleCarryPoly) ∧
    (((2 : ℤ) ^ S - (3 : ℤ) ^ m) ∣
      (((S : ℤ) * 2 ^ (S - 1) - (m : ℤ) * 3 ^ (m - 1)) * (x 0 : ℤ) -
        (Polynomial.derivative cycleBohmPoly).eval 2 - cycleCarryPoly.eval 2)) := by
  intro partHalving S cycleBohmPoly cycleCarryPoly
  have hopen := syracuse_open_trajectory_curve x hodd hstep m
  rw [hper] at hopen
  have hcyc :
      ((Polynomial.X + 1) ^ m - Polynomial.X ^ S) * binPoly (x 0) + cycleBohmPoly =
        (2 - Polynomial.X) * cycleCarryPoly := by
    dsimp [S, partHalving, cycleBohmPoly, cycleCarryPoly]
    linear_combination hopen
  refine ⟨hcyc, ?_⟩
  have hS_pos : 1 ≤ S := by
    have h0 := padicValNat_three_mul_add_one_pos (hodd 0)
    have hsplit : ∑ j ∈ Finset.range m, padicValNat 2 (3 * x j + 1) =
        padicValNat 2 (3 * x 0 + 1) +
          ∑ j ∈ Finset.range (m - 1), padicValNat 2 (3 * x (j + 1) + 1) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, Finset.sum_range_succ']
      omega
    dsimp [S, partHalving]
    omega
  have hdiff := congrArg (fun p => (Polynomial.derivative p).eval 2) hcyc
  have hd2X : Polynomial.derivative (2 - Polynomial.X : Polynomial ℤ) = -1 := by simp
  have hderiv_r :
      (Polynomial.derivative ((2 - Polynomial.X) * cycleCarryPoly)).eval 2 =
        -cycleCarryPoly.eval 2 := by
    simp only [Polynomial.derivative_mul, hd2X, eval_add, eval_mul, eval_sub, eval_ofNat,
      eval_X, eval_neg, eval_one]
    ring
  have hfx0 : (binPoly (x 0)).eval 2 = (x 0 : ℤ) :=
    (binPoly_coeff_zero_or_one_and_evals (x 0)).2.1
  have hd_xp1 :
      Polynomial.derivative ((Polynomial.X + 1 : Polynomial ℤ) ^ m) =
        Polynomial.C (m : ℤ) * (Polynomial.X + 1) ^ (m - 1) := by
    have hm1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm1, Polynomial.derivative_pow]
    have hd1 : Polynomial.derivative (Polynomial.X + 1 : Polynomial ℤ) = 1 := by simp
    rw [hd1, mul_one, ← hm1, Polynomial.C_eq_natCast]
  have hderiv_l :
      (Polynomial.derivative
          (((Polynomial.X + 1) ^ m - Polynomial.X ^ S) * binPoly (x 0) + cycleBohmPoly)).eval 2 =
        ((m : ℤ) * 3 ^ (m - 1) - (S : ℤ) * 2 ^ (S - 1)) * (x 0 : ℤ) +
          ((3 : ℤ) ^ m - (2 : ℤ) ^ S) * (Polynomial.derivative (binPoly (x 0))).eval 2 +
          (Polynomial.derivative cycleBohmPoly).eval 2 := by
    simp only [map_add, Polynomial.derivative_mul, map_sub, Polynomial.derivative_X_pow, hd_xp1]
    simp only [eval_add, eval_mul, eval_sub, eval_C, eval_pow, eval_X, eval_one]
    rw [hfx0]
    ring
  rw [hderiv_l, hderiv_r] at hdiff
  refine ⟨-(Polynomial.derivative (binPoly (x 0))).eval 2, ?_⟩
  linarith

/-- **Theorem 8 (Perron–Frobenius / Mahler Characteristic Root Uniqueness):**
For any `m ≥ 1` and `3^m < 2^S`, the equation `ρ^S = (ρ + 1)^m` has a unique positive real
root `ρ > 0`, and this root lies strictly in `(1, 2)`. -/
theorem perron_frobenius_characteristic_root_unique {S m : ℕ} (hm : 1 ≤ m)
    (hgt : 3 ^ m < 2 ^ S) :
    (∃! ρ : ℝ, 0 < ρ ∧ ρ ^ S = (ρ + 1) ^ m) ∧
    (∃ ρ : ℝ, 1 < ρ ∧ ρ < 2 ∧ ρ ^ S = (ρ + 1) ^ m) := by
  have hm_lt_S : m < S := by
    by_contra hle
    have hSm : S ≤ m := by omega
    have h2S : 2 ^ S ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hSm
    have h23 : 2 ^ m < 3 ^ m := Nat.pow_lt_pow_left (by decide) (by omega)
    omega
  let g : ℝ → ℝ := fun x => x ^ S - (x + 1) ^ m
  have hg_cont : ContinuousOn g (Set.Icc (1 : ℝ) 2) :=
    ((continuous_pow S).sub ((continuous_id.add continuous_const).pow m)).continuousOn
  have hg1 : g 1 < 0 := by
    dsimp [g]
    have hp1 : (1 : ℝ) < 2 ^ m := by
      exact_mod_cast (show 1 < 2 ^ m by
        have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
        omega)
    norm_num
    linarith
  have hg2 : 0 < g 2 := by
    dsimp [g]
    have hgtR : (3 : ℝ) ^ m < (2 : ℝ) ^ S := by exact_mod_cast hgt
    norm_num
    linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g 1) (g 2) := ⟨le_of_lt hg1, le_of_lt hg2⟩
  obtain ⟨ρ, hρ_mem, hρ_eq⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hg_cont h0_mem
  have hρ_sol : ρ ^ S = (ρ + 1) ^ m := by dsimp [g] at hρ_eq; linarith
  have hρ_ne1 : ρ ≠ 1 := by rintro rfl; linarith
  have hρ_ne2 : ρ ≠ 2 := by rintro rfl; linarith
  have hρ_gt1 : 1 < ρ := lt_of_le_of_ne hρ_mem.1 hρ_ne1.symm
  have hρ_lt2 : ρ < 2 := lt_of_le_of_ne hρ_mem.2 hρ_ne2
  have hstrict : ∀ x y : ℝ, 0 < x → x < y →
      (x / (x + 1)) ^ m * x ^ (S - m) < (y / (y + 1)) ^ m * y ^ (S - m) := by
    intro x y hx hxy
    have hx1 : 0 < x + 1 := by linarith
    have hy1 : 0 < y + 1 := by linarith
    have hfrac_lt : x / (x + 1) < y / (y + 1) := by
      rw [div_lt_div_iff₀ hx1 hy1]
      linarith
    have hfrac_nn : 0 ≤ x / (x + 1) := by positivity
    have hpow1 : (x / (x + 1)) ^ m < (y / (y + 1)) ^ m := pow_lt_pow_left₀ hfrac_lt hfrac_nn (by omega)
    have hpow2 : x ^ (S - m) < y ^ (S - m) := pow_lt_pow_left₀ hxy (le_of_lt hx) (by omega)
    exact mul_lt_mul' (le_of_lt hpow1) hpow2 (pow_nonneg (le_of_lt hx) _)
      (pow_pos (div_pos (by linarith) hy1) _)
  have huniq : ∀ x y : ℝ, 0 < x → x ^ S = (x + 1) ^ m → 0 < y → y ^ S = (y + 1) ^ m → x = y := by
    intro x y hx hxe hy hye
    have ratio_one : ∀ u : ℝ, 0 < u → u ^ S = (u + 1) ^ m →
        (u / (u + 1)) ^ m * u ^ (S - m) = 1 := by
      intro u hu hue
      have hu1 : u + 1 ≠ 0 := by linarith
      have hSsplit : u ^ S = u ^ m * u ^ (S - m) := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hm_lt_S)]
      calc
        (u / (u + 1)) ^ m * u ^ (S - m)
            = (u ^ m / (u + 1) ^ m) * u ^ (S - m) := by rw [div_pow]
        _ = (u ^ m * u ^ (S - m)) / (u + 1) ^ m := by ring
        _ = u ^ S / (u + 1) ^ m := by rw [← hSsplit]
        _ = (u + 1) ^ m / (u + 1) ^ m := by rw [hue]
        _ = 1 := div_self (pow_ne_zero m hu1)
    rcases lt_trichotomy x y with hlt | heq | hgt'
    · have h1 := ratio_one x hx hxe
      have h2 := ratio_one y hy hye
      have hlt' := hstrict x y hx hlt
      linarith
    · exact heq
    · have h1 := ratio_one x hx hxe
      have h2 := ratio_one y hy hye
      have hlt' := hstrict y x hy hgt'
      linarith
  refine ⟨⟨ρ, ⟨by linarith, hρ_sol⟩, ?_⟩, ⟨ρ, hρ_gt1, hρ_lt2, hρ_sol⟩⟩
  rintro x ⟨hx, hxs⟩
  exact huniq x ρ hx hxs (by linarith) hρ_sol

/-- **Theorem 9 (Foil `F1` (`3n - 1`) Signed Curve & Fibbinary Carry-Free Witnesses):**
Replacing `+1` by `-1` yields `(X + 1) * f_n(X) - 1 - f_{3n-1}(X) = (2 - X) * Q_n^-(X)`
with `Q_n^-(0) = 0`, vanishing identically on fibbinary integers (`n ∈ {5, 17, 37}`). -/
theorem f1_minus_foil_fibbinary_carry_free_iff {n : ℕ} (hodd : n % 2 = 1) :
    ((Polynomial.X + 1) * binPoly n - 1 - binPoly (3 * n - 1) =
      (2 - Polynomial.X) * f1CarryPoly n) ∧
    (f1CarryPoly n).eval 0 = 0 ∧
    (f1CarryPoly n = 0 ↔ f1CarryInt n = 0) ∧
    f1CarryInt 5 = 0 ∧ f1CarryInt 17 = 0 ∧ f1CarryInt 37 = 0 := by
  have hcurve := binPoly_add_rippleCarry_curve_eq (2 * n) (n - 1) false
  have h2n : binPoly (2 * n) = Polynomial.X * binPoly n := binPoly_two_mul n
  have hnm1 : binPoly (n - 1) + 1 = binPoly n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    rw [show 2 * m + 1 - 1 = 2 * m by omega, binPoly_two_mul, binPoly_two_mul_add_one]
    ring
  have hrhs : 2 * n + (n - 1) + (if false then 1 else 0) = 3 * n - 1 := by
    simp; omega
  have h_id : (Polynomial.X + 1) * binPoly n - 1 - binPoly (3 * n - 1) =
      (2 - Polynomial.X) * f1CarryPoly n := by
    unfold f1CarryPoly f1CarryInt
    rw [hrhs] at hcurve
    have hcf : (if false then (1 : Polynomial ℤ) else 0) = 0 := rfl
    rw [hcf, add_zero] at hcurve
    rw [← hcurve, h2n, ← hnm1]
    ring
  have h_ev0 : (f1CarryPoly n).eval 0 = 0 := by
    have hev := congrArg (Polynomial.eval 0) h_id
    simp only [eval_sub, eval_add, eval_mul, eval_X, eval_one, eval_ofNat] at hev
    have hn0 : (binPoly n).eval 0 = 1 := by
      rw [(binPoly_coeff_zero_or_one_and_evals n).2.2.2.1, hodd]; simp
    have h3n_even : (3 * n - 1) % 2 = 0 := by omega
    have h3n0 : (binPoly (3 * n - 1)).eval 0 = 0 := by
      rw [(binPoly_coeff_zero_or_one_and_evals (3 * n - 1)).2.2.2.1, h3n_even]; simp
    rw [hn0, h3n0] at hev
    linarith
  have h_iff : f1CarryPoly n = 0 ↔ f1CarryInt n = 0 := by
    constructor
    · intro h0
      have hev2 := congrArg (Polynomial.eval 2) h0
      unfold f1CarryPoly at hev2
      rw [eval_zero, (binPoly_coeff_zero_or_one_and_evals (f1CarryInt n)).2.1] at hev2
      exact Nat.cast_eq_zero.mp hev2
    · intro h0
      unfold f1CarryPoly
      rw [h0, binPoly_zero]
  refine ⟨h_id, h_ev0, h_iff, ?_, ?_, ?_⟩
  · unfold f1CarryInt
    repeat (rw [rippleCarryBits_step (by omega) _]; norm_num)
  · unfold f1CarryInt
    repeat (rw [rippleCarryBits_step (by omega) _]; norm_num)
  · unfold f1CarryInt
    repeat (rw [rippleCarryBits_step (by omega) _]; norm_num)

end InvariantFilterSoundness
