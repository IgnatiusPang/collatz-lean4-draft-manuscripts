/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Shifted-Prefix Non-Matching Cancellation and Mod-`p` `a₁` Parity Rule (`SB-736` File 3 of 4)

Unconditional, non-closing finite-ring Ramanujan zero-sum cancellation and mod-`p` one-step
`a₁` selection rules for all odd primes `p ≥ 3`, all levels `k ≥ 2`, and all integer shifts `c`
(`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`; zero `MeasureTheory`,
zero `Padic`, zero legacy `#613`/`#614`/`#689` hub imports, zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `maxHeartbeats`).

Main results:
- `ramanujan_sum_prime_pow_eq_zero_of_not_dvd`: for every prime `p`, every `k ≥ 2`, and every
  `u : ℤ` with `¬ (p : ℤ) ∣ u`, the primitive-frequency sum over `ξ ∈ primFreqs p k` of
  `exp(2 π i ξ u / p^k)` vanishes identically.
- `nonmatch_pair_primitive_sum_eq_zero` and `nonmatch_total_primitive_sum_eq_zero`: exact
  primitive-frequency cancellation for every weighted collection of non-matching pairs
  `c + 2^(Δ - a) - 2^(-a') ≢ 0 (mod p)`.
- `modp_one_step_a1_unique_vanishing_class`: when `2` is a primitive root modulo an odd prime `p`,
  `p ∤ c`, and `Δ : ℕ`, there is a unique residue class `r₀ < p - 1` modulo `p - 1` whose pairs
  `(a₁, a')` never match modulo `p`.
- Concrete rules `p3_a1_even_vanishes_identically`, `p5_twin_a1_three_mod_four_vanishes_identically`,
  and `p5_delta1_c3_a1_zero_mod_four_vanishes_identically`.
-/

namespace CollatzAnalytic.ShiftedPrefixNonMatchAndA1ParityRuleBase

noncomputable section

open scoped BigOperators

/-! ## 1. Primitive Frequencies and Additive Character on `ZMod (p ^ k)` -/

/-- Primitive frequency set `{ξ ∈ ZMod (p ^ k) | p ∤ ξ.val}`, defined via `Finset.range` so no
external `[NeZero (p ^ k)]` instance is required at call sites. -/
def primFreqs (p k : ℕ) : Finset (ZMod (p ^ k)) :=
  ((Finset.range (p ^ k)).filter (fun j => ¬ p ∣ j)).image (Nat.cast (R := ZMod (p ^ k)))

/-- Divisible frequency set `{ξ ∈ ZMod (p ^ k) | p ∣ ξ.val}`. -/
def divFreqs (p k : ℕ) : Finset (ZMod (p ^ k)) :=
  ((Finset.range (p ^ k)).filter (fun j => p ∣ j)).image (Nat.cast (R := ZMod (p ^ k)))

/-- Standard complex additive phase `exp(2 π i x / p^k)`. -/
def ePrimePow (p k : ℕ) (x : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) / ((p ^ k : ℕ) : ℂ))

/-- Geometric sum of `N`-th roots of unity vanishes whenever `N ∤ u`. -/
lemma geom_sum_exp_div_eq_zero {N : ℕ} (hN : 0 < N) (u : ℤ) (hndvd : ¬ (N : ℤ) ∣ u) :
    ∑ j ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I * (((j : ℕ) : ℂ) * (u : ℂ)) / (N : ℂ)) = 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) / (N : ℂ)) with hζ_def
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hterm : ∀ j : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (((j : ℕ) : ℂ) * (u : ℂ)) / (N : ℂ)) = ζ ^ j := by
    intro j
    rw [hζ_def, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  have hζ_ne_one : ζ ≠ 1 := by
    intro h1
    rw [hζ_def, Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨n, hn⟩
    have h2piI_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul : (u : ℂ) = (n : ℂ) * (N : ℂ) := by
      have h' : 2 * Real.pi * Complex.I * (u : ℂ) =
          (n : ℂ) * (2 * Real.pi * Complex.I) * (N : ℂ) := (div_eq_iff hN_ne).mp hn
      have h'' : 2 * Real.pi * Complex.I * (u : ℂ) =
          2 * Real.pi * Complex.I * ((n : ℂ) * (N : ℂ)) := by rw [h']; ring
      exact mul_left_cancel₀ h2piI_ne h''
    have hint : u = (N : ℤ) * n := by
      have : (u : ℂ) = (((N : ℤ) * n : ℤ) : ℂ) := by push_cast; rw [hmul]; ring
      exact_mod_cast this
    exact hndvd ⟨n, hint⟩
  have hζ_pow : ζ ^ N = 1 := by
    rw [hζ_def, ← Complex.exp_nat_mul]
    have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (u : ℂ) / (N : ℂ)) =
        (u : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hN_ne]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  rw [geom_sum_eq hζ_ne_one, hζ_pow, sub_self, zero_div]

private lemma natCast_injOn_range {N : ℕ} (hN : 0 < N) :
    Set.InjOn (fun j : ℕ => (j : ZMod N)) (Finset.range N : Set ℕ) := by
  have : NeZero N := ⟨hN.ne'⟩
  intro a ha b hb h
  have ha' : a < N := Finset.mem_range.mp ha
  have hb' : b < N := Finset.mem_range.mp hb
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hv

/-- Membership characterisation of `primFreqs`. -/
lemma mem_primFreqs_iff {p k : ℕ} (hp : p.Prime) {ξ : ZMod (p ^ k)} :
    ξ ∈ primFreqs p k ↔ ¬ p ∣ ξ.val := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  unfold primFreqs
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨j, ⟨hj, hnd⟩, rfl⟩
    rwa [ZMod.val_natCast_of_lt hj]
  · intro hnd
    exact ⟨ξ.val, ⟨ξ.val_lt, hnd⟩, ZMod.natCast_zmod_val ξ⟩

/-- Sum over `primFreqs` plus `divFreqs` equals the full range sum. -/
lemma sum_prim_add_sum_div {p k : ℕ} (hp : p.Prime) (u : ℤ) :
    ∑ ξ ∈ primFreqs p k, ePrimePow p k ((ξ.val : ℤ) * u) +
      ∑ ξ ∈ divFreqs p k, ePrimePow p k ((ξ.val : ℤ) * u) =
    ∑ j ∈ Finset.range (p ^ k),
      Complex.exp (2 * Real.pi * Complex.I * (((j : ℕ) : ℂ) * (u : ℂ)) / ((p ^ k : ℕ) : ℂ)) := by
  have hpos : 0 < p ^ k := pow_pos hp.pos k
  have : NeZero (p ^ k) := ⟨hpos.ne'⟩
  have hinj := natCast_injOn_range hpos
  unfold primFreqs divFreqs
  rw [Finset.sum_image (hinj.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1)),
      Finset.sum_image (hinj.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1))]
  have hsimp : ∀ j ∈ Finset.range (p ^ k),
      ePrimePow p k (((j : ZMod (p ^ k)).val : ℤ) * u) =
        Complex.exp (2 * Real.pi * Complex.I * (((j : ℕ) : ℂ) * (u : ℂ)) / ((p ^ k : ℕ) : ℂ)) := by
    intro j hj
    unfold ePrimePow
    rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)]
    push_cast
    rfl
  rw [Finset.sum_congr rfl (fun j hj => hsimp j (Finset.mem_filter.mp hj).1),
      Finset.sum_congr rfl (fun j hj => hsimp j (Finset.mem_filter.mp hj).1)]
  simpa [not_not] using Finset.sum_filter_add_sum_filter_not
    (Finset.range (p ^ k)) (fun j => ¬ p ∣ j)
    (fun j => Complex.exp (2 * Real.pi * Complex.I * (((j : ℕ) : ℂ) * (u : ℂ)) /
      ((p ^ k : ℕ) : ℂ)))

/-- Divisible-frequency sum over `divFreqs p k` vanishes for `k ≥ 2` and `¬ (p : ℤ) ∣ u`. -/
lemma div_sum_prime_pow_eq_zero {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) {u : ℤ}
    (hu : ¬ (p : ℤ) ∣ u) :
    ∑ ξ ∈ divFreqs p k, ePrimePow p k ((ξ.val : ℤ) * u) = 0 := by
  have hpos_k : 0 < p ^ k := pow_pos hp.pos k
  have : NeZero (p ^ k) := ⟨hpos_k.ne'⟩
  have hk1_pos : 1 ≤ k - 1 := by omega
  have hpos : 0 < p ^ (k - 1) := pow_pos hp.pos (k - 1)
  have hpk_eq : p ^ k = p * p ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hndvd : ¬ ((p ^ (k - 1) : ℕ) : ℤ) ∣ u := by
    intro hd
    have hp_dvd : (p : ℤ) ∣ ((p ^ (k - 1) : ℕ) : ℤ) := by
      exact_mod_cast dvd_pow_self p (Nat.pos_iff_ne_zero.mp hk1_pos)
    exact hu (dvd_trans hp_dvd hd)
  have hinj := natCast_injOn_range hpos_k
  unfold divFreqs
  rw [Finset.sum_image (hinj.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1))]
  have hbij :
      ∑ j ∈ (Finset.range (p ^ k)).filter (fun j => p ∣ j),
          ePrimePow p k (((j : ZMod (p ^ k)).val : ℤ) * u) =
        ∑ m ∈ Finset.range (p ^ (k - 1)),
          Complex.exp
            (2 * Real.pi * Complex.I * (((m : ℕ) : ℂ) * (u : ℂ)) / ((p ^ (k - 1) : ℕ) : ℂ)) := by
    refine Finset.sum_bij (fun j _ => j / p) ?_ ?_ ?_ ?_
    · intro j hj
      have hlt : j < p * p ^ (k - 1) := hpk_eq ▸ Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by rw [mul_comm]; exact hlt))
    · intro j₁ hj₁ j₂ hj₂ h
      have h1 : p ∣ j₁ := (Finset.mem_filter.mp hj₁).2
      have h2 : p ∣ j₂ := (Finset.mem_filter.mp hj₂).2
      calc j₁ = p * (j₁ / p) := (Nat.mul_div_cancel' h1).symm
        _ = p * (j₂ / p) := by rw [h]
        _ = j₂ := Nat.mul_div_cancel' h2
    · intro m hm
      have hlt : p * m < p ^ k := by
        rw [hpk_eq]; exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hm) hp.pos
      exact ⟨p * m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, dvd_mul_right p m⟩,
        Nat.mul_div_cancel_left m hp.pos⟩
    · intro j hj
      have hlt : j < p ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hdiv : p ∣ j := (Finset.mem_filter.mp hj).2
      have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hjc : (j : ℂ) = (p : ℂ) * ((j / p : ℕ) : ℂ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdiv).symm
      have hpkc : (p : ℂ) ^ k = (p : ℂ) * (p : ℂ) ^ (k - 1) := by
        exact_mod_cast hpk_eq
      unfold ePrimePow
      rw [ZMod.val_natCast_of_lt hlt]
      push_cast
      rw [hjc, hpkc]
      congr 1
      field_simp [hp_ne]
  rw [hbij]
  exact geom_sum_exp_div_eq_zero hpos u hndvd

/-- Exact Ramanujan zero-sum identity: for every prime `p` (in particular every odd prime `p ≥ 3`),
every `k ≥ 2`, and every `u : ℤ` with `¬ (p : ℤ) ∣ u`, the primitive-frequency sum vanishes. -/
theorem ramanujan_sum_prime_pow_eq_zero_of_not_dvd
    {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) :
    ∑ ξ ∈ primFreqs p k, ePrimePow p k ((ξ.val : ℤ) * u) = 0 := by
  have hsplit := sum_prim_add_sum_div hp (k := k) u
  have hndvd : ¬ ((p ^ k : ℕ) : ℤ) ∣ u := by
    intro hd
    have hpk : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by
      exact_mod_cast dvd_pow_self p (by omega : k ≠ 0)
    exact hu (dvd_trans hpk hd)
  rw [geom_sum_exp_div_eq_zero (pow_pos hp.pos k) u hndvd,
      div_sum_prime_pow_eq_zero hp hk hu, add_zero] at hsplit
  exact hsplit

/-! ## 2. Shifted-Prefix Non-Matching Cancellation Across All Odd Primes `p ≥ 3` -/

/-- `2` as a unit in `ZMod p` for odd `p`. -/
def twoUnitModP (p : ℕ) (hp_odd : p % 2 = 1) : (ZMod p)ˣ :=
  ZMod.unitOfCoprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))

/-- `2` as a unit in `ZMod (p ^ k)` for odd `p`. -/
def twoUnitPow (p k : ℕ) (hp_odd : p % 2 = 1) : (ZMod (p ^ k))ˣ :=
  ZMod.unitOfCoprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h2 => by
    have hp2 : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
    omega))

/-- Shifted-prefix pair difference `c + 2^(Δ - a) - 2^(-a')` in `ZMod (p ^ k)`, using unit
`zpow` so no `Nat` subtraction occurs. -/
def shiftedPairDiff (p k : ℕ) (hp_odd : p % 2 = 1) (c : ℤ) (Δ a a' : ℕ) : ZMod (p ^ k) :=
  (c : ZMod (p ^ k)) +
    ((twoUnitPow p k hp_odd ^ ((Δ : ℤ) - (a : ℤ)) : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) -
    ((twoUnitPow p k hp_odd ^ (-(a' : ℤ)) : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))

/-- Mod-`p` pair difference `c + 2^(Δ - a) - 2^(-a')` in `ZMod p`. -/
def shiftedPairDiffModP (p : ℕ) (hp_odd : p % 2 = 1) (c : ℤ) (Δ a a' : ℕ) : ZMod p :=
  (c : ZMod p) +
    ((twoUnitModP p hp_odd ^ ((Δ : ℤ) - (a : ℤ)) : (ZMod p)ˣ) : ZMod p) -
    ((twoUnitModP p hp_odd ^ (-(a' : ℤ)) : (ZMod p)ˣ) : ZMod p)

/-- Non-matching predicate modulo `p`: `p ∤ (c + 2^(Δ - a) - 2^(-a'))`. -/
def isNonMatchModP (p : ℕ) (hp_odd : p % 2 = 1) (c : ℤ) (Δ a a' : ℕ) : Prop :=
  shiftedPairDiffModP p hp_odd c Δ a a' ≠ 0

/-- Matching predicate modulo `p` for a given `a₁`: there exists `a' : ℕ` cancelling the diff. -/
def hasMatchingA' (p : ℕ) (hp_odd : p % 2 = 1) (c : ℤ) (Δ a₁ : ℕ) : Prop :=
  ∃ a' : ℕ, shiftedPairDiffModP p hp_odd c Δ a₁ a' = 0

/-- Reduction of `shiftedPairDiff` modulo `p` equals `shiftedPairDiffModP`. -/
lemma castHom_shiftedPairDiff {p k : ℕ} (hp_odd : p % 2 = 1) (hk : 1 ≤ k)
    (c : ℤ) (Δ a a' : ℕ) :
    ZMod.castHom (dvd_pow_self p (Nat.pos_iff_ne_zero.mp hk)) (ZMod p)
      (shiftedPairDiff p k hp_odd c Δ a a') = shiftedPairDiffModP p hp_odd c Δ a a' := by
  set φ := ZMod.castHom (dvd_pow_self p (Nat.pos_iff_ne_zero.mp hk)) (ZMod p)
  have hunit_eq : Units.map φ.toMonoidHom (twoUnitPow p k hp_odd) = twoUnitModP p hp_odd := by
    ext; change φ 2 = 2; exact map_ofNat φ 2
  have hu : ∀ n : ℤ,
      φ ((twoUnitPow p k hp_odd ^ n : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) =
        ((twoUnitModP p hp_odd ^ n : (ZMod p)ˣ) : ZMod p) := fun n => by
    have hmap := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p))
      (show (Units.map φ.toMonoidHom (twoUnitPow p k hp_odd)) ^ n = twoUnitModP p hp_odd ^ n by
        rw [hunit_eq])
    simpa [← map_zpow] using hmap
  unfold shiftedPairDiff shiftedPairDiffModP
  rw [map_sub, map_add, map_intCast, hu, hu]

/-- For `k ≥ 1`, non-matching modulo `p` implies `¬ (p : ℤ) ∣ (shiftedPairDiff ...).val`. -/
lemma not_dvd_shiftedPairDiff_val_of_nonmatch
    {p k : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k)
    {c : ℤ} {Δ a a' : ℕ} (hnm : isNonMatchModP p hp_odd c Δ a a') :
    ¬ (p : ℤ) ∣ ((shiftedPairDiff p k hp_odd c Δ a a').val : ℤ) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  intro hdvd
  have hnat : p ∣ (shiftedPairDiff p k hp_odd c Δ a a').val := by exact_mod_cast hdvd
  have hzero :
      ZMod.castHom (dvd_pow_self p (Nat.pos_iff_ne_zero.mp hk)) (ZMod p)
        (shiftedPairDiff p k hp_odd c Δ a a') = 0 := by
    have hcast :
        ZMod.castHom (dvd_pow_self p (Nat.pos_iff_ne_zero.mp hk)) (ZMod p)
          (((shiftedPairDiff p k hp_odd c Δ a a').val : ℕ) : ZMod (p ^ k)) =
        ((shiftedPairDiff p k hp_odd c Δ a a').val : ZMod p) := by simp
    rw [ZMod.natCast_zmod_val] at hcast
    rw [hcast, ZMod.natCast_eq_zero_iff]
    exact hnat
  rw [castHom_shiftedPairDiff hp_odd hk] at hzero
  exact hnm hzero

/-- Exact primitive-frequency cancellation for any single non-matching pair `(a, a')`. -/
theorem nonmatch_pair_primitive_sum_eq_zero
    {p k : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 2 ≤ k)
    (c : ℤ) (Δ a a' : ℕ) (hnm : isNonMatchModP p hp_odd c Δ a a') :
    ∑ ξ ∈ primFreqs p k,
      ePrimePow p k ((ξ.val : ℤ) * ((shiftedPairDiff p k hp_odd c Δ a a').val : ℤ)) = 0 :=
  ramanujan_sum_prime_pow_eq_zero_of_not_dvd hp hk
    (not_dvd_shiftedPairDiff_val_of_nonmatch hp hp_odd (by omega) hnm)

/-- Scaled version: multiplying the non-matching pair difference by any integer `m` with `p ∤ m`
still yields zero primitive-frequency sum. -/
theorem nonmatch_pair_scaled_primitive_sum_eq_zero
    {p k : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 2 ≤ k)
    (c m : ℤ) (hm : ¬ (p : ℤ) ∣ m) (Δ a a' : ℕ) (hnm : isNonMatchModP p hp_odd c Δ a a') :
    ∑ ξ ∈ primFreqs p k,
      ePrimePow p k ((ξ.val : ℤ) * (m * ((shiftedPairDiff p k hp_odd c Δ a a').val : ℤ))) = 0 := by
  have hu := not_dvd_shiftedPairDiff_val_of_nonmatch hp hp_odd (Nat.le_of_succ_le hk) hnm
  have hmul : ¬ (p : ℤ) ∣ m * ((shiftedPairDiff p k hp_odd c Δ a a').val : ℤ) := by
    intro hdiv
    rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd hdiv with h1 | h2
    · exact hm h1
    · exact hu h2
  exact ramanujan_sum_prime_pow_eq_zero_of_not_dvd hp hk hmul

/-- Exact primitive-frequency cancellation summed over any finite weighted family of non-matching
pairs `(a, a') ∈ S`. -/
theorem nonmatch_total_primitive_sum_eq_zero
    {p k : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 2 ≤ k)
    (c : ℤ) (Δ : ℕ) (S : Finset (ℕ × ℕ)) (wt : ℕ × ℕ → ℂ)
    (hnm : ∀ pair ∈ S, isNonMatchModP p hp_odd c Δ pair.1 pair.2) :
    ∑ ξ ∈ primFreqs p k,
      ∑ pair ∈ S,
        wt pair * ePrimePow p k
          ((ξ.val : ℤ) * ((shiftedPairDiff p k hp_odd c Δ pair.1 pair.2).val : ℤ)) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro pair hpair
  rw [← Finset.mul_sum,
      nonmatch_pair_primitive_sum_eq_zero hp hp_odd hk c Δ pair.1 pair.2 (hnm pair hpair)]
  simp

/-! ## 3. Universal Mod-`p` One-Step `a₁` Vanishing Residue Class Rule -/

/-- When `2` is a primitive root modulo an odd prime `p`, every unit in `(ZMod p)ˣ` equals
`2^(-a')` for some `a' : ℕ`. -/
lemma exists_neg_pow_two_eq_unit
    {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (twoUnitModP p hp_odd) = p - 1) (x : (ZMod p)ˣ) :
    ∃ a' : ℕ, twoUnitModP p hp_odd ^ (-(a' : ℤ)) = x := by
  have : Fact p.Prime := ⟨hp⟩
  set u := twoUnitModP p hp_odd
  have htop : Subgroup.zpowers u = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hprim, Nat.card_eq_fintype_card, ZMod.card_units p]
  have hx : x ∈ Subgroup.zpowers u := by rw [htop]; trivial
  rcases Subgroup.mem_zpowers_iff.mp hx with ⟨n, hn⟩
  have hord_pos : 0 < orderOf u := by rw [hprim]; have := hp.two_le; omega
  set r : ℤ := (-n) % (orderOf u : ℤ)
  have hr_nn : 0 ≤ r := Int.emod_nonneg (-n) (by omega)
  refine ⟨r.toNat, ?_⟩
  have hr_eq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nn
  rw [← hn, hr_eq]
  apply zpow_eq_zpow_iff_modEq.mpr
  have hm : (-n) % (orderOf u : ℤ) ≡ -n [ZMOD (orderOf u : ℤ)] := Int.mod_modEq (-n) (orderOf u)
  simpa [r, neg_neg] using hm.neg

/-- Characterisation of non-matching `a₁` when `2` is a primitive root modulo `p`. -/
lemma not_hasMatchingA'_iff_eq_neg_c
    {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (twoUnitModP p hp_odd) = p - 1)
    (c : ℤ) (Δ a₁ : ℕ) :
    (¬ hasMatchingA' p hp_odd c Δ a₁) ↔
      ((twoUnitModP p hp_odd ^ ((Δ : ℤ) - (a₁ : ℤ)) : (ZMod p)ˣ) : ZMod p) = -(c : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hno
    by_contra hne
    have hsum_ne :
        (c : ZMod p) + ((twoUnitModP p hp_odd ^ ((Δ : ℤ) - (a₁ : ℤ)) : (ZMod p)ˣ) : ZMod p) ≠ 0 :=
      fun hz => hne (eq_neg_of_add_eq_zero_right hz)
    let x : (ZMod p)ˣ := Units.mk0 _ hsum_ne
    rcases exists_neg_pow_two_eq_unit hp hp_odd hprim x with ⟨a', ha'⟩
    apply hno
    refine ⟨a', ?_⟩
    unfold shiftedPairDiffModP
    rw [congrArg (fun v : (ZMod p)ˣ => (v : ZMod p)) ha']
    exact sub_self _
  · intro heq ⟨a', ha'⟩
    unfold shiftedPairDiffModP at ha'
    rw [heq, add_neg_cancel, zero_sub, neg_eq_zero] at ha'
    exact (Units.ne_zero (twoUnitModP p hp_odd ^ (-(a' : ℤ)))) ha'

/-- Helper certifying a specific vanishing residue class `r₀ < p - 1` from `u^(Δ - r₀) = -c`. -/
lemma vanishing_class_eq_of_prim_root
    {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (twoUnitModP p hp_odd) = p - 1)
    (c : ℤ) (Δ r₀ : ℕ) (hr₀ : r₀ < p - 1)
    (heq : ((twoUnitModP p hp_odd ^ ((Δ : ℤ) - (r₀ : ℤ)) : (ZMod p)ˣ) : ZMod p) = -(c : ZMod p)) :
    ∀ a₁ : ℕ, (¬ hasMatchingA' p hp_odd c Δ a₁) ↔ a₁ % (p - 1) = r₀ := by
  have : Fact p.Prime := ⟨hp⟩
  set u := twoUnitModP p hp_odd
  intro a₁
  rw [not_hasMatchingA'_iff_eq_neg_c hp hp_odd hprim c Δ a₁]
  constructor
  · intro h1
    have hu_eq : u ^ ((Δ : ℤ) - (a₁ : ℤ)) = u ^ ((Δ : ℤ) - (r₀ : ℤ)) := by ext; rw [h1, heq]
    have hmod : ((Δ : ℤ) - (a₁ : ℤ)) ≡ ((Δ : ℤ) - (r₀ : ℤ)) [ZMOD (orderOf u : ℤ)] :=
      zpow_eq_zpow_iff_modEq.mp hu_eq
    rw [hprim] at hmod
    have hsub : (-(a₁ : ℤ)) ≡ (-(r₀ : ℤ)) [ZMOD ((p - 1 : ℕ) : ℤ)] := by
      have h' := hmod.add_left (-(Δ : ℤ))
      convert h' using 1 <;> ring
    have hmod' : (a₁ : ℤ) ≡ (r₀ : ℤ) [ZMOD ((p - 1 : ℕ) : ℤ)] := by
      convert hsub.neg using 1 <;> ring
    have hnat : a₁ % (p - 1) = r₀ % (p - 1) := by
      exact_mod_cast (show (a₁ : ℤ) % ((p - 1 : ℕ) : ℤ) = (r₀ : ℤ) % ((p - 1 : ℕ) : ℤ) from hmod')
    rwa [Nat.mod_eq_of_lt hr₀] at hnat
  · intro hmod
    have hpow : u ^ ((Δ : ℤ) - (a₁ : ℤ)) = u ^ ((Δ : ℤ) - (r₀ : ℤ)) := by
      apply zpow_eq_zpow_iff_modEq.mpr
      rw [hprim]
      have ha : (a₁ : ℤ) ≡ (r₀ : ℤ) [ZMOD ((p - 1 : ℕ) : ℤ)] := by
        change (a₁ : ℤ) % ((p - 1 : ℕ) : ℤ) = (r₀ : ℤ) % ((p - 1 : ℕ) : ℤ)
        exact_mod_cast (by rw [hmod, Nat.mod_eq_of_lt hr₀])
      exact ha.neg.add_left (Δ : ℤ)
    rw [congrArg (fun v : (ZMod p)ˣ => (v : ZMod p)) hpow, heq]

/-- Universal mod-`p` one-step `a₁` selection rule: if `p` is an odd prime with `2` a primitive
root modulo `p` and `p ∤ c`, then for every `Δ : ℕ` there exists a unique residue class
`r₀ < p - 1` modulo `p - 1` such that `¬ hasMatchingA' p hp_odd c Δ a₁ ↔ a₁ % (p - 1) = r₀`. -/
theorem modp_one_step_a1_unique_vanishing_class
    {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hprim : orderOf (twoUnitModP p hp_odd) = p - 1)
    (c : ℤ) (hc : (c : ZMod p) ≠ 0) (Δ : ℕ) :
    ∃! r₀ : ℕ, r₀ < p - 1 ∧
      ∀ a₁ : ℕ, (¬ hasMatchingA' p hp_odd c Δ a₁) ↔ a₁ % (p - 1) = r₀ := by
  have : Fact p.Prime := ⟨hp⟩
  set u := twoUnitModP p hp_odd
  have hpm1_pos : 0 < p - 1 := by have := hp.two_le; omega
  have hneg_c_ne : -(c : ZMod p) ≠ 0 := neg_ne_zero.mpr hc
  let target : (ZMod p)ˣ := u ^ (Δ : ℤ) * (Units.mk0 (-(c : ZMod p)) hneg_c_ne)⁻¹
  rcases exists_neg_pow_two_eq_unit hp hp_odd hprim target⁻¹ with ⟨r_raw, hr_raw⟩
  set r₀ : ℕ := r_raw % (p - 1)
  have hr₀_lt : r₀ < p - 1 := Nat.mod_lt r_raw hpm1_pos
  have hu_r₀ : u ^ (r₀ : ℤ) = target := by
    have hinv : u ^ (r_raw : ℤ) = target := by
      have := congrArg Inv.inv hr_raw
      simpa [zpow_neg] using this
    rw [← hinv]
    apply zpow_eq_zpow_iff_modEq.mpr
    rw [hprim]
    change ((r_raw % (p - 1) : ℕ) : ℤ) % ((p - 1 : ℕ) : ℤ) = (r_raw : ℤ) % ((p - 1 : ℕ) : ℤ)
    rw [Int.natCast_emod, Int.emod_emod]
  have heq : ((u ^ ((Δ : ℤ) - (r₀ : ℤ)) : (ZMod p)ˣ) : ZMod p) = -(c : ZMod p) := by
    have hunit : u ^ ((Δ : ℤ) - (r₀ : ℤ)) = Units.mk0 (-(c : ZMod p)) hneg_c_ne := by
      rw [zpow_sub, hu_r₀]
      dsimp only [target]
      rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_comm (u ^ (Δ : ℤ)), mul_assoc,
          mul_inv_cancel, mul_one]
    exact congrArg (fun v : (ZMod p)ˣ => (v : ZMod p)) hunit
  have hiff := vanishing_class_eq_of_prim_root hp hp_odd hprim c Δ r₀ hr₀_lt heq
  refine ⟨r₀, ⟨hr₀_lt, hiff⟩, ?_⟩
  intro r₁ ⟨hr₁_lt, hiff₁⟩
  have h1 : r₁ % (p - 1) = r₀ := (hiff r₁).mp ((hiff₁ r₁).mpr (Nat.mod_eq_of_lt hr₁_lt))
  rwa [Nat.mod_eq_of_lt hr₁_lt] at h1

/-- Vanishing primitive-frequency corollary for any `a₁` with `¬ hasMatchingA'`. -/
lemma nonmatch_a1_weighted_sum_eq_zero
    {p k : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 2 ≤ k)
    (c : ℤ) (Δ a₁ : ℕ) (hno : ¬ hasMatchingA' p hp_odd c Δ a₁)
    (S' : Finset ℕ) (wt : ℕ → ℂ) :
    ∑ ξ ∈ primFreqs p k,
      ∑ a' ∈ S',
        wt a' * ePrimePow p k
          ((ξ.val : ℤ) * ((shiftedPairDiff p k hp_odd c Δ a₁ a').val : ℤ)) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro a' _
  rw [← Finset.mul_sum]
  have hnm : isNonMatchModP p hp_odd c Δ a₁ a' := fun hz => hno ⟨a', hz⟩
  rw [nonmatch_pair_primitive_sum_eq_zero hp hp_odd hk c Δ a₁ a' hnm]
  simp

/-! ## 4. Concrete Universal Residue-Class Rules (`p = 3, 5`) -/

/-- Order of `2` modulo `3` is `2`. -/
lemma orderOf_twoUnitModP_three : orderOf (twoUnitModP 3 (by decide)) = 2 := by
  set u := twoUnitModP 3 (by decide)
  have hdvd : orderOf u ∣ 2 := orderOf_dvd_of_pow_eq_one (by decide)
  have hne1 : orderOf u ≠ 1 := fun h => absurd (orderOf_eq_one_iff.mp h) (by decide)
  have hpos : 0 < orderOf u := orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)
  have hle : orderOf u ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- Order of `2` modulo `5` is `4`. -/
lemma orderOf_twoUnitModP_five : orderOf (twoUnitModP 5 (by decide)) = 4 := by
  set u := twoUnitModP 5 (by decide)
  have hdvd : orderOf u ∣ 4 := orderOf_dvd_of_pow_eq_one (by decide)
  have hne1 : orderOf u ≠ 1 := fun h => absurd (orderOf_eq_one_iff.mp h) (by decide)
  have hne2 : orderOf u ≠ 2 := fun h => by
    have hpow := pow_orderOf_eq_one u
    rw [h] at hpow
    exact absurd hpow (by decide)
  have hpos : 0 < orderOf u := orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)
  have hle : orderOf u ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  interval_cases hord : orderOf u
  · exact absurd rfl hne1
  · exact absurd rfl hne2
  · exact absurd hdvd (by decide)
  · rfl

/-- At `p = 3, Δ = 1, c = 1`, all even `a₁` vanish identically across every `k ≥ 2`. -/
theorem p3_a1_even_vanishes_identically :
    (∀ a₁ : ℕ, (¬ hasMatchingA' 3 (by decide) 1 1 a₁) ↔ a₁ % 2 = 0) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ a₁ : ℕ, a₁ % 2 = 0 →
      ∀ S' : Finset ℕ, ∀ wt : ℕ → ℂ,
        ∑ ξ ∈ primFreqs 3 k,
          ∑ a' ∈ S',
            wt a' * ePrimePow 3 k
              ((ξ.val : ℤ) * ((shiftedPairDiff 3 k (by decide) 1 1 a₁ a').val : ℤ)) = 0) := by
  have hclass := vanishing_class_eq_of_prim_root (by decide : Nat.Prime 3) (by decide)
    orderOf_twoUnitModP_three 1 1 0 (by decide) (by decide)
  refine ⟨hclass, fun k hk a₁ ha₁ S' wt =>
    nonmatch_a1_weighted_sum_eq_zero (by decide) (by decide) hk 1 1 a₁
      ((hclass a₁).mpr ha₁) S' wt⟩

/-- At `p = 5, Δ = 4, c = 3`, all `a₁ ≡ 3 (mod 4)` vanish identically across every `k ≥ 2`. -/
theorem p5_twin_a1_three_mod_four_vanishes_identically :
    (∀ a₁ : ℕ, (¬ hasMatchingA' 5 (by decide) 3 4 a₁) ↔ a₁ % 4 = 3) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ a₁ : ℕ, a₁ % 4 = 3 →
      ∀ S' : Finset ℕ, ∀ wt : ℕ → ℂ,
        ∑ ξ ∈ primFreqs 5 k,
          ∑ a' ∈ S',
            wt a' * ePrimePow 5 k
              ((ξ.val : ℤ) * ((shiftedPairDiff 5 k (by decide) 3 4 a₁ a').val : ℤ)) = 0) := by
  have hclass := vanishing_class_eq_of_prim_root (by decide : Nat.Prime 5) (by decide)
    orderOf_twoUnitModP_five 3 4 3 (by decide) (by decide)
  refine ⟨hclass, fun k hk a₁ ha₁ S' wt =>
    nonmatch_a1_weighted_sum_eq_zero (by decide) (by decide) hk 3 4 a₁
      ((hclass a₁).mpr ha₁) S' wt⟩

/-- At `p = 5, Δ = 1, c = 3`, all `a₁ ≡ 0 (mod 4)` vanish identically across every `k ≥ 2`. -/
theorem p5_delta1_c3_a1_zero_mod_four_vanishes_identically :
    (∀ a₁ : ℕ, (¬ hasMatchingA' 5 (by decide) 3 1 a₁) ↔ a₁ % 4 = 0) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ a₁ : ℕ, a₁ % 4 = 0 →
      ∀ S' : Finset ℕ, ∀ wt : ℕ → ℂ,
        ∑ ξ ∈ primFreqs 5 k,
          ∑ a' ∈ S',
            wt a' * ePrimePow 5 k
              ((ξ.val : ℤ) * ((shiftedPairDiff 5 k (by decide) 3 1 a₁ a').val : ℤ)) = 0) := by
  have hclass := vanishing_class_eq_of_prim_root (by decide : Nat.Prime 5) (by decide)
    orderOf_twoUnitModP_five 3 1 0 (by decide) (by decide)
  refine ⟨hclass, fun k hk a₁ ha₁ S' wt =>
    nonmatch_a1_weighted_sum_eq_zero (by decide) (by decide) hk 3 1 a₁
      ((hclass a₁).mpr ha₁) S' wt⟩

end

end CollatzAnalytic.ShiftedPrefixNonMatchAndA1ParityRuleBase
