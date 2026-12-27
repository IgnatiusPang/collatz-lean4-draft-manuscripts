/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Truncation-Tail Shift Identity & Entry/Lift Operators (`SB #693` Base)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; pure Mathlib, zero legacy `#613`/`#614`/`#689`
hub imports) foundational definitions for `SB #693`:

1. Canonical reductions `redP`, `redP2` and state types `EntryState p B`, `LiftState p B`.
2. Multiplication by `2 ^ k` on `LiftState` (`mulPow2Lift`), Euler periodicity
   `mulPow2Lift_period`, and unique step-exponent map `stepJ`, `stepEntry`, `stepBaseTerm`.
3. `mod p ^ 2` congruence lemmas (`val_div_p_mod_p_congr_of_redP2_eq`,
   `stepBaseTerm_ones_congr_mod_p2`, `stepJOfLift_congr_mod_p2`).
4. Infinite-series operators `fullEntryOp`, `truncTailOp`, policy evaluator `policyApply`,
   geometric domination `summable_fullEntry_norm`, and closed finite-sum identity
   `fullEntryOp_eq_finite_sum` matching `trunc_tax_dual_followup.py`.
-/

namespace CollatzAnalytic.KrasikovTruncationTailShiftAndSandwichBase

noncomputable section

open scoped BigOperators Classical
open Real

/-! ## 1. Entry/Lift States & Canonical Reductions -/

/-- Canonical reduction from `ZMod (p ^ k)` to `ZMod p` (trivial at `k = 0`). -/
def redP (p k : ℕ) (x : ZMod (p ^ k)) : ZMod p :=
  if h : k = 0 then 1 else ZMod.castHom (dvd_pow_self p h) (ZMod p) x

/-- Canonical reduction from `ZMod (p ^ B)` to `ZMod (p ^ 2)` (defined when `2 ≤ B`). -/
def redP2 (p B : ℕ) (x : ZMod (p ^ B)) : ZMod (p ^ 2) :=
  if h : 2 ≤ B then ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ 2)) x else 0

lemma redP_one (p k : ℕ) : redP p k 1 = 1 := by
  unfold redP
  by_cases h : k = 0
  · simp [h]
  · simp only [dite_eq_right h]; exact map_one _

lemma redP_mul (p k : ℕ) (x y : ZMod (p ^ k)) :
    redP p k (x * y) = redP p k x * redP p k y := by
  unfold redP
  by_cases h : k = 0
  · simp [h]
  · simp only [dite_eq_right h]; exact map_mul _ x y

lemma redP_pow (p k : ℕ) (x : ZMod (p ^ k)) (n : ℕ) :
    redP p k (x ^ n) = (redP p k x) ^ n := by
  induction n with
  | zero => simp [redP_one]
  | succ n ih => rw [pow_succ, redP_mul, ih, pow_succ]

lemma redP_natCast (p k : ℕ) (hk : k ≠ 0) (n : ℕ) :
    redP p k (n : ZMod (p ^ k)) = (n : ZMod p) := by
  unfold redP; rw [dite_eq_right hk]; exact map_natCast _ n

lemma redP2_mul (p B : ℕ) (hB : 2 ≤ B) (x y : ZMod (p ^ B)) :
    redP2 p B (x * y) = redP2 p B x * redP2 p B y := by
  unfold redP2; simp only [dite_eq_left hB]; exact map_mul _ x y

lemma redP2_pow (p B : ℕ) (hB : 2 ≤ B) (x : ZMod (p ^ B)) (n : ℕ) :
    redP2 p B (x ^ n) = (redP2 p B x) ^ n := by
  unfold redP2; simp only [dite_eq_left hB]; exact map_pow _ x n

lemma redP2_natCast (p B : ℕ) (hB : 2 ≤ B) (n : ℕ) :
    redP2 p B (n : ZMod (p ^ B)) = (n : ZMod (p ^ 2)) := by
  unfold redP2; simp only [dite_eq_left hB]; exact map_natCast _ n

/-- Entry-band states `E_{B - 1} = {v ∈ ℤ / p^{B - 1} ℤ : v ≡ 1 (mod p)}`. -/
abbrev EntryState (p B : ℕ) : Type :=
  { v : ZMod (p ^ (B - 1)) // redP p (B - 1) v = 1 }

/-- Lift-band states `E_B = {u ∈ ℤ / p^B ℤ : u ≡ 1 (mod p)}`. -/
abbrev LiftState (p B : ℕ) : Type :=
  { u : ZMod (p ^ B) // redP p B u = 1 }

lemma coprime_two_pow_odd {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Nat.Coprime 2 (p ^ k) :=
  (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
    rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega).pow_right k

/-- `2` as a unit modulo `p ^ k` for odd primes `p ≥ 3`. -/
def twoUnitMod (p k : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) : (ZMod (p ^ k))ˣ :=
  ZMod.unitOfCoprime 2 (coprime_two_pow_odd hp hp3)

lemma two_pow_pred_eq_one_zmod {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (2 : ZMod p) ^ (p - 1) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd
    omega
  exact ZMod.pow_card_sub_one_eq_one h2ne

/-- Multiplication by `2 ^ k` on `LiftState p B` when `(2 : ZMod p) ^ k = 1` (identity otherwise). -/
def mulPow2Lift (p B k : ℕ) (u : LiftState p B) : LiftState p B :=
  if h : (2 : ZMod p) ^ k = 1 ∧ B ≠ 0 then
    ⟨(2 : ZMod (p ^ B)) ^ k * u.1, by
      rw [redP_mul, redP_pow, u.2, mul_one]
      have h2 : redP p B (2 : ZMod (p ^ B)) = (2 : ZMod p) := by
        simpa using redP_natCast p B h.2 2
      rw [h2, h.1]⟩
  else u

lemma mulPow2Lift_val_eq {p B k : ℕ} (hB : B ≠ 0) (hk : (2 : ZMod p) ^ k = 1) (u : LiftState p B) :
    (mulPow2Lift p B k u).1 = (2 : ZMod (p ^ B)) ^ k * u.1 := by
  unfold mulPow2Lift; rw [dite_eq_left ⟨hk, hB⟩]

lemma mulPow2Lift_add {p B k₁ k₂ : ℕ} (hB : B ≠ 0)
    (hk₁ : (2 : ZMod p) ^ k₁ = 1) (hk₂ : (2 : ZMod p) ^ k₂ = 1) (u : LiftState p B) :
    mulPow2Lift p B (k₁ + k₂) u = mulPow2Lift p B k₁ (mulPow2Lift p B k₂ u) := by
  apply Subtype.ext
  have hk12 : (2 : ZMod p) ^ (k₁ + k₂) = 1 := by rw [pow_add, hk₁, hk₂, mul_one]
  rw [mulPow2Lift_val_eq hB hk12, mulPow2Lift_val_eq hB hk₁, mulPow2Lift_val_eq hB hk₂,
      pow_add, mul_assoc]

lemma mulPow2Lift_period {p B : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hB : B ≠ 0)
    (u : LiftState p B) :
    mulPow2Lift p B ((p - 1) * p ^ (B - 1)) u = u := by
  apply Subtype.ext
  have hk : (2 : ZMod p) ^ ((p - 1) * p ^ (B - 1)) = 1 := by
    rw [pow_mul, two_pow_pred_eq_one_zmod hp hp3, one_pow]
  rw [mulPow2Lift_val_eq hB hk]
  have htot : Nat.totient (p ^ B) = (p - 1) * p ^ (B - 1) := by
    rw [Nat.totient_prime_pow hp (Nat.pos_of_ne_zero hB), mul_comm]
  have hunit : (twoUnitMod p B hp hp3) ^ ((p - 1) * p ^ (B - 1)) = 1 := by
    have : NeZero (p ^ B) := ⟨pow_ne_zero B hp.ne_zero⟩
    rw [← htot, ← ZMod.card_units_eq_totient]
    exact pow_card_eq_one
  have hpow : (2 : ZMod (p ^ B)) ^ ((p - 1) * p ^ (B - 1)) = 1 := by
    have := congrArg Units.val hunit
    simpa [twoUnitMod, Units.val_pow_eq_pow_val] using this
  rw [hpow, one_mul]

/-! ## 2. Step Exponent, Entry Target, & `mod p ^ 2` Congruence -/

/-- Unique exponent `j ∈ {0, ..., p - 2}` with `2 ^ j ≡ y (mod p)` (defaults to `0`). -/
def stepJ (p y : ℕ) : ℕ :=
  if h : ∃ j : Fin (p - 1), (2 : ZMod p) ^ j.val = (y : ZMod p) then
    (Classical.choose h).val
  else 0

lemma stepJ_lt {p y : ℕ} (hp3 : 3 ≤ p) : stepJ p y < p - 1 := by
  unfold stepJ
  split_ifs with h
  · exact (Classical.choose h).isLt
  · omega

lemma stepJ_congr {p y₁ y₂ : ℕ} (h : (y₁ : ZMod p) = (y₂ : ZMod p)) :
    stepJ p y₁ = stepJ p y₂ := by
  unfold stepJ; simp only [h]

lemma exists_stepJ_of_mod_ne_zero {p y : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hy : y % p ≠ 0) :
    ∃ j : Fin (p - 1), (2 : ZMod p) ^ j.val = (y : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2u : IsUnit (2 : ZMod p) := by
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd; omega
  have hyne : (y : ZMod p) ≠ 0 := by
    intro h0
    exact hy (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff y p).mp h0))
  let f : Fin (p - 1) → (ZMod p)ˣ := fun j => h2u.unit ^ j.val
  have hinj : Function.Injective f := by
    intro a b hab
    have hpow : (2 : ZMod p) ^ a.val = (2 : ZMod p) ^ b.val := by
      have := congrArg Units.val hab
      simpa [f, Units.val_pow_eq_pow_val] using this
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul : (2 : ZMod p) ^ (b.val - a.val) * (2 : ZMod p) ^ a.val =
          1 * (2 : ZMod p) ^ a.val := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt), one_mul, hpow]
      have h1 : (2 : ZMod p) ^ (b.val - a.val) = 1 :=
        mul_right_cancel₀ (pow_ne_zero a.val h2u.ne_zero) hmul
      have hdvd := orderOf_dvd_of_pow_eq_one h1
      rw [hprim] at hdvd
      have hle := Nat.le_of_dvd (by omega : 0 < b.val - a.val) hdvd
      omega
    · have hmul : (2 : ZMod p) ^ (a.val - b.val) * (2 : ZMod p) ^ b.val =
          1 * (2 : ZMod p) ^ b.val := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hgt), one_mul, hpow]
      have h1 : (2 : ZMod p) ^ (a.val - b.val) = 1 :=
        mul_right_cancel₀ (pow_ne_zero b.val h2u.ne_zero) hmul
      have hdvd := orderOf_dvd_of_pow_eq_one h1
      rw [hprim] at hdvd
      have hle := Nat.le_of_dvd (by omega : 0 < a.val - b.val) hdvd
      omega
  have hcard : Fintype.card (Fin (p - 1)) = Fintype.card (ZMod p)ˣ := by
    rw [Fintype.card_fin, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hsurj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩ |>.2
  obtain ⟨j, hj⟩ := hsurj (Units.mk0 (y : ZMod p) hyne)
  exact ⟨j, by simpa [f, Units.val_pow_eq_pow_val] using congrArg Units.val hj⟩

lemma two_pow_stepJ_eq {p y : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hy : y % p ≠ 0) :
    (2 : ZMod p) ^ stepJ p y = (y : ZMod p) := by
  have hex := exists_stepJ_of_mod_ne_zero hp hp3 hprim hy
  unfold stepJ; rw [dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Entry state `2^{-j} y mod p^{B - 1}` (defaults to `1` outside the valid branch). -/
def stepEntry (p B y j : ℕ) : EntryState p B :=
  if h : (y : ZMod p) = (2 : ZMod p) ^ j ∧ 2 ≤ B ∧ p.Prime ∧ 3 ≤ p then
    let u := (twoUnitMod p (B - 1) h.2.2.1 h.2.2.2)⁻¹ ^ j
    ⟨(u : ZMod (p ^ (B - 1))) * (y : ZMod (p ^ (B - 1))), by
      have hne : B - 1 ≠ 0 := by omega
      have hmul_one : redP p (B - 1) ((u : ZMod (p ^ (B - 1))) *
          ((twoUnitMod p (B - 1) h.2.2.1 h.2.2.2 ^ j : (ZMod (p ^ (B - 1)))ˣ) :
            ZMod (p ^ (B - 1)))) = 1 := by
        have h1 : (u : ZMod (p ^ (B - 1))) *
            ((twoUnitMod p (B - 1) h.2.2.1 h.2.2.2 ^ j : (ZMod (p ^ (B - 1)))ˣ) :
              ZMod (p ^ (B - 1))) = 1 := by
          rw [← Units.val_mul]
          dsimp only [u]
          rw [inv_pow, inv_mul_cancel, Units.val_one]
        rw [h1, redP_one]
      have h2eq : redP p (B - 1)
          ((twoUnitMod p (B - 1) h.2.2.1 h.2.2.2 ^ j : (ZMod (p ^ (B - 1)))ˣ) :
            ZMod (p ^ (B - 1))) = (2 : ZMod p) ^ j := by
        rw [Units.val_pow_eq_pow_val, redP_pow]
        have : redP p (B - 1) (2 : ZMod (p ^ (B - 1))) = (2 : ZMod p) := by
          simpa using redP_natCast p (B - 1) hne 2
        simpa [twoUnitMod] using congrArg (· ^ j) this
      rw [redP_mul, redP_natCast p (B - 1) hne y, h.1, ← h2eq, ← redP_mul]
      exact hmul_one⟩
  else ⟨1, redP_one p (B - 1)⟩

/-- Helper extracting `j` from a lift state `w`. -/
def stepJOfLift (p B : ℕ) (w : LiftState p B) : ℕ :=
  stepJ p ((w.1.val - 1) / p)

/-- Base step weight `q ^ (p - 2 - j) * v(i)` (zero when `p ∣ y`). -/
def stepBaseTerm (p B : ℕ) (q : ℝ) (v : EntryState p B → ℝ) (w : LiftState p B) : ℝ :=
  let y : ℕ := (w.1.val - 1) / p
  if y % p = 0 then 0
  else
    let j := stepJ p y
    q ^ (p - 2 - j) * v (stepEntry p B y j)

lemma val_div_p_mod_p_congr_of_redP2_eq {p B : ℕ} (hp : p.Prime) (hB : 2 ≤ B)
    {w₁ w₂ : LiftState p B} (h12 : redP2 p B w₁.1 = redP2 p B w₂.1) :
    ((w₁.1.val - 1) / p) % p = ((w₂.1.val - 1) / p) % p := by
  have : NeZero (p ^ B) := ⟨pow_ne_zero B hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have hmod_p : ∀ w : LiftState p B, w.1.val % p = 1 := fun w => by
    have hne : B ≠ 0 := by omega
    have hz : (w.1.val : ZMod p) = (1 : ZMod p) := by
      have hc : redP p B (w.1.val : ZMod (p ^ B)) = (w.1.val : ZMod p) :=
        redP_natCast p B hne _
      rw [ZMod.natCast_zmod_val, w.2] at hc
      exact hc.symm
    have hv := congrArg ZMod.val hz
    rwa [ZMod.val_natCast, ZMod.val_one] at hv
  have hmod_p2 : w₁.1.val % p ^ 2 = w₂.1.val % p ^ 2 := by
    have hcast : ∀ w : LiftState p B, redP2 p B w.1 = (w.1.val : ZMod (p ^ 2)) := fun w => by
      have := redP2_natCast p B hB w.1.val
      rwa [ZMod.natCast_zmod_val] at this
    rw [hcast w₁, hcast w₂] at h12
    have hv : (w₁.1.val : ZMod (p ^ 2)).val = (w₂.1.val : ZMod (p ^ 2)).val :=
      congrArg ZMod.val h12
    rw [ZMod.val_natCast, ZMod.val_natCast] at hv
    exact hv
  have hsplit : ∀ n : ℕ, n % p = 1 → ((n - 1) / p) % p = ((n % p ^ 2) - 1) / p := fun n hn => by
    set q := n / (p * p)
    set r := n % (p * p)
    have hdiv : n = p * p * q + r := (Nat.div_add_mod n (p * p)).symm
    have hr_lt : r < p * p := Nat.mod_lt n (mul_pos hp.pos hp.pos)
    have hr_mod : r % p = 1 := by
      rw [← hn, show r = n % (p * p) from rfl, Nat.mod_mod_of_dvd n (dvd_mul_right p p)]
    have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, Nat.zero_mod] at hr_mod; exact zero_ne_one hr_mod
    have hsub : n - 1 = p * (p * q) + (r - 1) := by
      rw [hdiv]
      calc p * p * q + r - 1 = p * (p * q) + r - 1 := by rw [mul_assoc]
        _ = p * (p * q) + (r - 1) := by omega
    rw [hsub, Nat.mul_add_div hp.pos, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
    have hq_lt : (r - 1) / p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
    rw [Nat.mod_eq_of_lt hq_lt, sq]
  rw [hsplit w₁.1.val (hmod_p w₁), hsplit w₂.1.val (hmod_p w₂), hmod_p2]

lemma stepBaseTerm_ones_congr_mod_p2 {p B : ℕ} {q : ℝ} (hp : p.Prime) (hB : 2 ≤ B)
    {w₁ w₂ : LiftState p B} (h12 : redP2 p B w₁.1 = redP2 p B w₂.1) :
    stepBaseTerm p B q (fun _ => 1) w₁ = stepBaseTerm p B q (fun _ => 1) w₂ := by
  have hy := val_div_p_mod_p_congr_of_redP2_eq hp hB h12
  have hz : (((w₁.1.val - 1) / p : ℕ) : ZMod p) = (((w₂.1.val - 1) / p : ℕ) : ZMod p) := by
    calc (((w₁.1.val - 1) / p : ℕ) : ZMod p)
        = ((((w₁.1.val - 1) / p) % p : ℕ) : ZMod p) := (ZMod.natCast_mod _ p).symm
      _ = ((((w₂.1.val - 1) / p) % p : ℕ) : ZMod p) := by rw [hy]
      _ = (((w₂.1.val - 1) / p : ℕ) : ZMod p) := ZMod.natCast_mod _ p
  unfold stepBaseTerm
  simp only [hy, stepJ_congr hz]

lemma stepJOfLift_congr_mod_p2 {p B : ℕ} (hp : p.Prime) (hB : 2 ≤ B)
    {w₁ w₂ : LiftState p B} (h12 : redP2 p B w₁.1 = redP2 p B w₂.1) :
    stepJOfLift p B w₁ = stepJOfLift p B w₂ := by
  have hy := val_div_p_mod_p_congr_of_redP2_eq hp hB h12
  have hz : (((w₁.1.val - 1) / p : ℕ) : ZMod p) = (((w₂.1.val - 1) / p : ℕ) : ZMod p) := by
    calc (((w₁.1.val - 1) / p : ℕ) : ZMod p)
        = ((((w₁.1.val - 1) / p) % p : ℕ) : ZMod p) := (ZMod.natCast_mod _ p).symm
      _ = ((((w₂.1.val - 1) / p) % p : ℕ) : ZMod p) := by rw [hy]
      _ = (((w₂.1.val - 1) / p : ℕ) : ZMod p) := ZMod.natCast_mod _ p
  exact stepJ_congr hz

/-! ## 3. Full Entry Operator, Tail Operator, & Closed Geometric Sum -/

/-- Full unnormalised entry-band operator `(L_B^{(∞)} v)(u)`. -/
def fullEntryOp (p B : ℕ) (q : ℝ) (v : EntryState p B → ℝ) (u : LiftState p B) : ℝ :=
  (p : ℝ) * (1 - q) * ∑' t : ℕ,
    q ^ ((p - 1) * t) * stepBaseTerm p B q v (mulPow2Lift p B ((p - 1) * (t + 1)) u)

/-- Exact tail operator `Δ_B^{(K)} v u` keeping steps `k = d(t + 1) - j(u, t) > K`. -/
def truncTailOp (p B : ℕ) (q : ℝ) (K : ℕ) (v : EntryState p B → ℝ) (u : LiftState p B) : ℝ :=
  (p : ℝ) * (1 - q) * ∑' t : ℕ,
    if K < (p - 1) * (t + 1) - stepJOfLift p B (mulPow2Lift p B ((p - 1) * (t + 1)) u)
    then q ^ ((p - 1) * t) * stepBaseTerm p B q v (mulPow2Lift p B ((p - 1) * (t + 1)) u)
    else 0

/-- Policy evaluation `(P_σ w)(i) = w(i, σ i)`. -/
def policyApply {ι : Type*} {p : ℕ} (σ : ι → Fin p) (w : ι × Fin p → ℝ) (i : ι) : ℝ :=
  w (i, σ i)

lemma summable_fullEntry_norm {p B : ℕ} {q : ℝ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq0 : 0 < q) (hq1 : q < 1) (v : EntryState p B → ℝ) (u : LiftState p B) :
    Summable (fun t : ℕ =>
      ‖q ^ ((p - 1) * t) * stepBaseTerm p B q v (mulPow2Lift p B ((p - 1) * (t + 1)) u)‖) := by
  have : NeZero (p ^ B) := ⟨pow_ne_zero B hp.ne_zero⟩
  have hne : (Finset.univ : Finset (LiftState p B)).Nonempty := ⟨u, Finset.mem_univ u⟩
  let C : ℝ := (Finset.univ : Finset (LiftState p B)).sup' hne (fun w => |stepBaseTerm p B q v w|)
  have hC : ∀ w : LiftState p B, |stepBaseTerm p B q v w| ≤ C := fun w =>
    Finset.le_sup' (fun w => |stepBaseTerm p B q v w|) (Finset.mem_univ w)
  have hqpow_lt : q ^ (p - 1) < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega)
  have hgeom : Summable (fun t : ℕ => (q ^ (p - 1)) ^ t * C) :=
    (summable_geometric_of_lt_one (pow_nonneg (le_of_lt hq0) _) hqpow_lt).mul_right C
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun t => ?_) hgeom
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hq0) _), pow_mul]
  exact mul_le_mul_of_nonneg_left (hC _) (pow_nonneg (pow_nonneg (le_of_lt hq0) _) _)

lemma summable_fullEntry_terms {p B : ℕ} {q : ℝ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq0 : 0 < q) (hq1 : q < 1) (v : EntryState p B → ℝ) (u : LiftState p B) :
    Summable (fun t : ℕ =>
      q ^ ((p - 1) * t) * stepBaseTerm p B q v (mulPow2Lift p B ((p - 1) * (t + 1)) u)) :=
  (summable_fullEntry_norm hp hp3 hq0 hq1 v u).of_norm

/-- Generic block-grouping identity for a summable series `f : ℕ → ℝ` over blocks of length `m`. -/
lemma tsum_nat_mul_block {m : ℕ} (hm : 0 < m) {f : ℕ → ℝ} (hsum : Summable f) :
    ∑' t : ℕ, f t = ∑' r : ℕ, ∑ s ∈ Finset.range m, f (r * m + s) := by
  let e : ℕ × Fin m ≃ ℕ := {
    toFun := fun x => x.1 * m + x.2.val
    invFun := fun t => (t / m, ⟨t % m, Nat.mod_lt t hm⟩)
    left_inv := fun ⟨r, s⟩ => by
      ext
      · dsimp only
        rw [mul_comm r m, Nat.mul_add_div hm, Nat.div_eq_of_lt s.isLt, add_zero]
      · dsimp only
        rw [mul_comm r m, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
    right_inv := fun t => by
      dsimp only; rw [mul_comm, Nat.div_add_mod]
  }
  have h1 : ∑' t : ℕ, f t = ∑' x : ℕ × Fin m, f (e x) := (e.tsum_eq f).symm
  have hsum_prod : Summable (fun x : ℕ × Fin m => f (e x)) := e.summable_iff.mpr hsum
  rw [h1, hsum_prod.tsum_prod]
  refine tsum_congr fun r => ?_
  rw [tsum_fintype, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- Closed finite geometric-sum identity for `fullEntryOp` matching `trunc_tax_dual_followup.py`. -/
theorem fullEntryOp_eq_finite_sum {p B : ℕ} {q : ℝ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hB : 2 ≤ B) (hq0 : 0 < q) (hq1 : q < 1) (v : EntryState p B → ℝ) (u : LiftState p B) :
    fullEntryOp p B q v u =
      ((p : ℝ) * (1 - q) / (1 - q ^ ((p - 1) * p ^ (B - 1)))) *
        ∑ s ∈ Finset.range (p ^ (B - 1)),
          q ^ ((p - 1) * s) * stepBaseTerm p B q v (mulPow2Lift p B ((p - 1) * (s + 1)) u) := by
  let d := p - 1
  let n_l := p ^ (B - 1)
  have hnl_pos : 0 < n_l := pow_pos hp.pos (B - 1)
  let f : ℕ → ℝ := fun t =>
    q ^ (d * t) * stepBaseTerm p B q v (mulPow2Lift p B (d * (t + 1)) u)
  have hsum : Summable f := summable_fullEntry_terms hp hp3 hq0 hq1 v u
  have hper : ∀ r s : ℕ, f (r * n_l + s) = (q ^ (d * n_l)) ^ r * f s := by
    intro r s
    have hd_one : (2 : ZMod p) ^ d = 1 := two_pow_pred_eq_one_zmod hp hp3
    have hr_one : (2 : ZMod p) ^ (d * (r * n_l)) = 1 := by rw [pow_mul, hd_one, one_pow]
    have hshift : mulPow2Lift p B (d * (r * n_l + s + 1)) u =
        mulPow2Lift p B (d * (s + 1)) u := by
      have harg : d * (r * n_l + s + 1) = d * (s + 1) + d * (r * n_l) := by ring
      rw [harg, mulPow2Lift_add (by omega) (by rw [pow_mul, hd_one, one_pow]) hr_one]
      have hkill : ∀ k : ℕ, mulPow2Lift p B (d * (k * n_l)) u = u := by
        intro k
        induction k with
        | zero =>
            apply Subtype.ext
            simp [mulPow2Lift_val_eq (by omega : B ≠ 0)]
        | succ k ih =>
            have hk_one : (2 : ZMod p) ^ (d * (k * n_l)) = 1 := by rw [pow_mul, hd_one, one_pow]
            have h1_one : (2 : ZMod p) ^ (d * n_l) = 1 := by rw [pow_mul, hd_one, one_pow]
            have heq : d * ((k + 1) * n_l) = d * n_l + d * (k * n_l) := by ring
            rw [heq, mulPow2Lift_add (by omega) h1_one hk_one, ih]
            exact mulPow2Lift_period hp hp3 (by omega) u
      rw [hkill r]
    dsimp only [f]
    rw [hshift]
    have hexp : d * (r * n_l + s) = d * n_l * r + d * s := by ring
    rw [hexp, pow_add, pow_mul, mul_assoc]
  have htsum_split : ∑' t : ℕ, f t =
      ∑' r : ℕ, ∑ s ∈ Finset.range n_l, f (r * n_l + s) :=
    tsum_nat_mul_block hnl_pos hsum
  have hqdn_lt : q ^ (d * n_l) < 1 :=
    pow_lt_one₀ (le_of_lt hq0) hq1 (mul_ne_zero (by omega) hnl_pos.ne')
  have htsum_eq : ∑' t : ℕ, f t =
      (1 - q ^ (d * n_l))⁻¹ * ∑ s ∈ Finset.range n_l, f s := by
    rw [htsum_split]
    have hrw : ∀ r : ℕ, ∑ s ∈ Finset.range n_l, f (r * n_l + s) =
        (q ^ (d * n_l)) ^ r * ∑ s ∈ Finset.range n_l, f s := fun r => by
      simp_rw [hper r, ← Finset.mul_sum]
    simp_rw [hrw]
    rw [tsum_mul_right, tsum_geometric_of_lt_one (pow_nonneg (le_of_lt hq0) _) hqdn_lt]
  unfold fullEntryOp
  change (p : ℝ) * (1 - q) * ∑' t : ℕ, f t =
    ((p : ℝ) * (1 - q) / (1 - q ^ (d * n_l))) * ∑ s ∈ Finset.range n_l, f s
  rw [htsum_eq, div_eq_mul_inv]
  ring

/-! ## 4. Exact Truncation-Tail Shift Identity (`T1`) -/

/-- Exact tail shift identity: `Δ_B^{(d M)} v u = q ^ (d M) * (L_∞ v) (2 ^ (d M) * u)`. -/
theorem truncTailOp_mul_shift_eq {p B : ℕ} {q : ℝ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hB : 2 ≤ B) (hq0 : 0 < q) (hq1 : q < 1)
    (M : ℕ) (v : EntryState p B → ℝ) (u : LiftState p B) :
    truncTailOp p B q ((p - 1) * M) v u =
      q ^ ((p - 1) * M) * fullEntryOp p B q v (mulPow2Lift p B ((p - 1) * M) u) := by
  let d := p - 1
  let g : ℕ → ℝ := fun t =>
    if d * M < d * (t + 1) - stepJOfLift p B (mulPow2Lift p B (d * (t + 1)) u)
    then q ^ (d * t) * stepBaseTerm p B q v (mulPow2Lift p B (d * (t + 1)) u)
    else 0
  have hcond : ∀ t : ℕ,
      (d * M < d * (t + 1) - stepJOfLift p B (mulPow2Lift p B (d * (t + 1)) u)) ↔ M ≤ t := by
    intro t
    have hj : stepJOfLift p B (mulPow2Lift p B (d * (t + 1)) u) < d := stepJ_lt hp3
    constructor
    · intro hlt
      by_contra hnot
      have hmul : d * (t + 1) ≤ d * M := Nat.mul_le_mul_left d (by omega)
      omega
    · intro hle
      have hmul : d * (M + 1) ≤ d * (t + 1) := Nat.mul_le_mul_left d (by omega)
      have : d * (M + 1) = d * M + d := by ring
      omega
  have hg_eq : ∀ t : ℕ, g t =
      if M ≤ t then q ^ (d * t) * stepBaseTerm p B q v (mulPow2Lift p B (d * (t + 1)) u)
      else 0 := fun t => by
    dsimp only [g]; simp only [hcond t]
  have hsum_g : Summable g := by
    refine Summable.of_norm_bounded (summable_fullEntry_norm hp hp3 hq0 hq1 v u) fun t => ?_
    rw [hg_eq t]
    split_ifs
    · exact le_rfl
    · simp; positivity
  have hprefix : ∑ i ∈ Finset.range M, g i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hg_eq i, ite_eq_right (by have := Finset.mem_range.mp hi; omega)]
  have htail : ∑' t : ℕ, g t = ∑' s : ℕ, g (s + M) := by
    linarith [hsum_g.sum_add_tsum_nat_add M, hprefix]
  have hd_one : (2 : ZMod p) ^ d = 1 := two_pow_pred_eq_one_zmod hp hp3
  have hshift_term : ∀ s : ℕ, g (s + M) =
      q ^ (d * M) * (q ^ (d * s) *
        stepBaseTerm p B q v (mulPow2Lift p B (d * (s + 1)) (mulPow2Lift p B (d * M) u))) := by
    intro s
    rw [hg_eq (s + M), ite_eq_left (by omega : M ≤ s + M)]
    have hpow : q ^ (d * (s + M)) = q ^ (d * M) * q ^ (d * s) := by
      rw [← pow_add]; congr 1; ring
    have harg : d * (s + M + 1) = d * (s + 1) + d * M := by ring
    have hl : mulPow2Lift p B (d * (s + M + 1)) u =
        mulPow2Lift p B (d * (s + 1)) (mulPow2Lift p B (d * M) u) := by
      rw [harg, mulPow2Lift_add (by omega)
        (by rw [pow_mul, hd_one, one_pow]) (by rw [pow_mul, hd_one, one_pow])]
    rw [hpow, hl, mul_assoc]
  unfold truncTailOp fullEntryOp
  change (p : ℝ) * (1 - q) * ∑' t : ℕ, g t = _
  rw [htail]
  simp_rw [hshift_term]
  rw [tsum_mul_left]
  ring

end

end CollatzAnalytic.KrasikovTruncationTailShiftAndSandwichBase
