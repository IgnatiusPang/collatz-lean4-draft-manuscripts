/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AsyncSmoothDetFloor
import CollatzAnalytic.ParameterizedDiophantineTower

/-!
# Positive-Entropy Asynchronous Cycle Exception Decay (`C05A`)

Proves unconditional **exponential cycle-exception decay** across positive-entropy asynchronous
block subshifts `w = asyncBlocksWord U V (List.ofFn f)` (`f : Fin N → Bool`) with `m = Θ(S)`
circuits, complementing the sub-logarithmic pointwise cascade of `RenormalizedBroxCascade.lean`:

1. **Strict Slice Injectivity (`asyncSelPoly_injective_on_slice`):**
   On every fixed-count slice `s.count false = n₀ ∧ s.count true = n₁` (`1 ≤ |U|`, `1 ≤ |V|`), the
   asynchronous selector polynomial `asyncSelPoly U V s` uniquely determines `s` (mod-`2` head-bit
   separation + `asyncBlocksWord_shortcutOnes` on `true` heads).
2. **Sorted Closed Form & Upper Bound (`asyncSelPoly_sorted_closed_form`,
   `asyncSelPoly_le_sorted_bound`):**
   When `0 < listStammerDet U V`, `3^|U|₁ < 2^|U|`, and `2^|V| < 3^|V|₁`,
   `(3^|V|₁ - 2^|V|) * asyncSelPoly U V s < 2^(n₀ * |U|) * 3^(n₁ * |V|₁)`.
3. **Smooth-`det` Divisibility & Effective Log-Measure Denominator Bound:**
   Whenever `listStammerDet U V = 2^a * 3^b`, any integer cycle `D_w ∣ drift(w)` with `1 ≤ n₁`
   forces `D_w ∣ asyncSelPoly U V s` (`0 < asyncSelPoly U V s`), while any `HasLogMeasure 2 3 C κ`
   (`0 < C ≤ K`) yields `2^S ≤ 2 * K * S^κ * D_w`.
4. **Unconditional Exponential Exception Decay (`async_slice_cycle_count_le`,
   `async_subshift_cycle_exception_density_le`, `async_subshift_cycle_exception_density_tendsto_zero`):**
   Injection `f ↦ asyncSelPoly U V (List.ofFn f) / D_w` into `Icc 1 (M / (d_V * D_w))` forces
   the fraction of cycle-admitting selectors in `{U, V}^N` (`1 ≤ n₁`) to decay exponentially as
   `O(K * N^(κ+1)) * (3^|V|₁ / 2^(|V|+1))^N → 0` whenever `3^|V|₁ < 2^(|V|+1)`, unconditionally
   instantiated with Padé `κ = 14` (`K = 15 * 10^55`) on `{11010, 110}^N` (`(9/16)^N < 2^(-0.83 N)`),
   `{c27List, c19List}^N`, `{c485List, c84List}^N`, and a `> 2^27` non-vacuity witness at `N = 500`.
-/

namespace CollatzAnalytic.AsyncPositiveEntropyDensity

open CollatzLean
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.SynchronousBlockSubshiftClosure
open CollatzAnalytic.AsyncSmoothDetFloor
open CollatzAnalytic.ParameterizedDiophantineTower

/-! ## 1. Fixed-Count Definitions & Strict Mod-`2` Injectivity of `asyncSelPoly` -/

/-- Number of `false` entries in `f : Fin N → Bool`. -/
private def countFalse {N : ℕ} (f : Fin N → Bool) : ℕ := (List.ofFn f).count false

/-- Number of `true` entries in `f : Fin N → Bool`. -/
private def countTrue {N : ℕ} (f : Fin N → Bool) : ℕ := (List.ofFn f).count true

/-- Fixed-count slice of selectors `f : Fin (n₀ + n₁) → Bool` with `n₀` `false`s and `n₁` `true`s. -/
private def sliceFunSet (n₀ n₁ : ℕ) : Finset (Fin (n₀ + n₁) → Bool) :=
  Finset.univ.filter fun f => countFalse f = n₀ ∧ countTrue f = n₁

/-- Subset of `sliceFunSet n₀ n₁` whose asynchronous block words admit `3^A < 2^S` and `cycleDen ∣ drift`. -/
def cycleSlice (U V : List Bool) (n₀ n₁ : ℕ) : Finset (Fin (n₀ + n₁) → Bool) :=
  (sliceFunSet n₀ n₁).filter fun f =>
    let w := asyncBlocksWord U V (List.ofFn f)
    3 ^ shortcutOnes w < 2 ^ w.length ∧ cycleDen w ∣ shortcutWordDrift w

/-- Set of non-constant-`U` selectors `f : Fin N → Bool` (`1 ≤ countTrue f`) admitting an integer cycle. -/
def cycleExceptions (U V : List Bool) (N : ℕ) : Finset (Fin N → Bool) :=
  Finset.univ.filter fun f =>
    1 ≤ countTrue f ∧
    let w := asyncBlocksWord U V (List.ofFn f)
    3 ^ shortcutOnes w < 2 ^ w.length ∧ cycleDen w ∣ shortcutWordDrift w

private lemma count_false_add_count_true (s : List Bool) :
    s.count false + s.count true = s.length := by
  induction s with
  | nil => simp
  | cons b bs ih =>
    cases b <;> simp only [List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true),
      List.count_cons_of_ne (by decide : true ≠ false), List.length_cons] <;> omega

private lemma three_pow_mod_two (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma two_pow_mod_two {k : ℕ} (hk : 1 ≤ k) : 2 ^ k % 2 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp [pow_succ]

private lemma asyncSelPoly_false_even (U V bs : List Bool) (hU : 1 ≤ U.length) :
    asyncSelPoly U V (false :: bs) % 2 = 0 := by
  simp only [asyncSelPoly, Nat.mul_mod, two_pow_mod_two hU, zero_mul, Nat.zero_mod]

private lemma asyncSelPoly_true_odd (U V bs : List Bool) (hV : 1 ≤ V.length) :
    asyncSelPoly U V (true :: bs) % 2 = 1 := by
  simp only [asyncSelPoly, Nat.add_mod, Nat.mul_mod, three_pow_mod_two, two_pow_mod_two hV,
    zero_mul, Nat.zero_mod, add_zero]

/-- **Strict Slice Injectivity of `asyncSelPoly`:**
for any blocks `(U, V)` of positive length and any two selectors `s₁, s₂ : List Bool` with the
same `(false, true)` counts, `asyncSelPoly U V s₁ = asyncSelPoly U V s₂` implies `s₁ = s₂`. -/
theorem asyncSelPoly_injective_on_slice (U V : List Bool)
    (hU : 1 ≤ U.length) (hV : 1 ≤ V.length)
    (s₁ s₂ : List Bool)
    (hc0 : s₁.count false = s₂.count false)
    (hc1 : s₁.count true = s₂.count true)
    (hval : asyncSelPoly U V s₁ = asyncSelPoly U V s₂) : s₁ = s₂ := by
  induction s₁ generalizing s₂ with
  | nil =>
    have hlen : s₂.length = 0 := by
      have hs := count_false_add_count_true s₂
      simp only [List.count_nil] at hc0 hc1
      omega
    exact (List.length_eq_zero_iff.mp hlen).symm
  | cons b₁ t₁ ih =>
    cases s₂ with
    | nil =>
      have hs := count_false_add_count_true (b₁ :: t₁)
      simp only [List.count_nil] at hc0 hc1
      simp only [List.length_cons] at hs
      omega
    | cons b₂ t₂ =>
      cases b₁ <;> cases b₂
      · simp only [List.count_cons_self,
          List.count_cons_of_ne (by decide : false ≠ true)] at hc0 hc1
        simp only [asyncSelPoly] at hval
        have ht : asyncSelPoly U V t₁ = asyncSelPoly U V t₂ :=
          Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hval
        exact congrArg (false :: ·) (ih t₂ (by omega) (by omega) ht)
      · have h0 := asyncSelPoly_false_even U V t₁ hU
        have h1 := asyncSelPoly_true_odd U V t₂ hV
        omega
      · have h0 := asyncSelPoly_true_odd U V t₁ hV
        have h1 := asyncSelPoly_false_even U V t₂ hU
        omega
      · simp only [List.count_cons_self,
          List.count_cons_of_ne (by decide : true ≠ false)] at hc0 hc1
        have hones : shortcutOnes (asyncBlocksWord U V t₁) =
            shortcutOnes (asyncBlocksWord U V t₂) := by
          rw [asyncBlocksWord_shortcutOnes, asyncBlocksWord_shortcutOnes]
          have hf : t₁.count false = t₂.count false := hc0
          have ht : t₁.count true = t₂.count true := by omega
          rw [hf, ht]
        simp only [asyncSelPoly] at hval
        rw [hones] at hval
        have hmul : 2 ^ V.length * asyncSelPoly U V t₁ = 2 ^ V.length * asyncSelPoly U V t₂ := by
          omega
        have ht : asyncSelPoly U V t₁ = asyncSelPoly U V t₂ :=
          Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hmul
        exact congrArg (true :: ·) (ih t₂ hc0 (by omega) ht)

/-! ## 2. Sorted Closed Form & Extremal Upper Bound for `asyncSelPoly` -/

private lemma asyncSelPoly_replicate_false (U V : List Bool) (n₀ : ℕ) (bs : List Bool) :
    asyncSelPoly U V (List.replicate n₀ false ++ bs) =
      2 ^ (n₀ * U.length) * asyncSelPoly U V bs := by
  induction n₀ with
  | zero => simp
  | succ n₀ ih =>
    rw [List.replicate_succ, List.cons_append, asyncSelPoly, ih, Nat.succ_mul, Nat.add_comm,
      pow_add, mul_assoc]

private lemma asyncSelPoly_replicate_true_closed (U V : List Bool) (n₁ : ℕ)
    (hV_sup : 2 ^ V.length < 3 ^ shortcutOnes V) :
    (3 ^ shortcutOnes V - 2 ^ V.length) * asyncSelPoly U V (List.replicate n₁ true) =
      3 ^ (n₁ * shortcutOnes V) - 2 ^ (n₁ * V.length) := by
  induction n₁ with
  | zero => simp [asyncSelPoly]
  | succ n₁ ih =>
    rw [List.replicate_succ, asyncSelPoly]
    have hones : shortcutOnes (asyncBlocksWord U V (List.replicate n₁ true)) =
        n₁ * shortcutOnes V := by
      rw [asyncBlocksWord_shortcutOnes, List.count_replicate, List.count_replicate]
      simp [mul_comm]
    rw [hones]
    have hpow_le : 2 ^ (n₁ * V.length) ≤ 3 ^ (n₁ * shortcutOnes V) := by
      rw [Nat.mul_comm n₁ V.length, Nat.mul_comm n₁ (shortcutOnes V), pow_mul, pow_mul]
      exact Nat.pow_le_pow_left hV_sup.le n₁
    have hpow_le_succ : 2 ^ ((n₁ + 1) * V.length) ≤ 3 ^ ((n₁ + 1) * shortcutOnes V) := by
      rw [Nat.mul_comm (n₁ + 1) V.length, Nat.mul_comm (n₁ + 1) (shortcutOnes V), pow_mul, pow_mul]
      exact Nat.pow_le_pow_left hV_sup.le (n₁ + 1)
    zify [hV_sup.le, hpow_le, hpow_le_succ] at ih ⊢
    rw [Nat.succ_mul, Nat.succ_mul, pow_add, pow_add]
    calc ((3 : ℤ) ^ shortcutOnes V - (2 : ℤ) ^ V.length) *
          ((3 : ℤ) ^ (n₁ * shortcutOnes V) +
            (2 : ℤ) ^ V.length * (asyncSelPoly U V (List.replicate n₁ true) : ℤ))
        = ((3 : ℤ) ^ shortcutOnes V - (2 : ℤ) ^ V.length) * (3 : ℤ) ^ (n₁ * shortcutOnes V) +
            (2 : ℤ) ^ V.length * (((3 : ℤ) ^ shortcutOnes V - (2 : ℤ) ^ V.length) *
              (asyncSelPoly U V (List.replicate n₁ true) : ℤ)) := by ring
      _ = ((3 : ℤ) ^ shortcutOnes V - (2 : ℤ) ^ V.length) * (3 : ℤ) ^ (n₁ * shortcutOnes V) +
            (2 : ℤ) ^ V.length * ((3 : ℤ) ^ (n₁ * shortcutOnes V) - (2 : ℤ) ^ (n₁ * V.length)) := by
            rw [ih]
      _ = (3 : ℤ) ^ (n₁ * shortcutOnes V) * (3 : ℤ) ^ shortcutOnes V -
            (2 : ℤ) ^ (n₁ * V.length) * (2 : ℤ) ^ V.length := by ring

/-- **Sorted Closed Form:**
on the sorted selector `U^{n₀} V^{n₁}`, `(3^|V|₁ - 2^|V|) * asyncSelPoly` evaluates in exact
closed form to `2^(n₀ * |U|) * (3^(n₁ * |V|₁) - 2^(n₁ * |V|))`. -/
theorem asyncSelPoly_sorted_closed_form (U V : List Bool) (n₀ n₁ : ℕ)
    (hV_sup : 2 ^ V.length < 3 ^ shortcutOnes V) :
    (3 ^ shortcutOnes V - 2 ^ V.length) *
        asyncSelPoly U V (List.replicate n₀ false ++ List.replicate n₁ true) =
      2 ^ (n₀ * U.length) * (3 ^ (n₁ * shortcutOnes V) - 2 ^ (n₁ * V.length)) := by
  rw [asyncSelPoly_replicate_false, mul_left_comm, asyncSelPoly_replicate_true_closed U V n₁ hV_sup]

/-- **Sorted Upper Bound on `asyncSelPoly`:**
when `0 < listStammerDet U V`, `3^|U|₁ < 2^|U|`, and `2^|V| < 3^|V|₁`, every selector `s`
obeys `(3^|V|₁ - 2^|V|) * asyncSelPoly U V s < 2^(s.count false * |U|) * 3^(s.count true * |V|₁)`. -/
theorem asyncSelPoly_le_sorted_bound (U V s : List Bool)
    (hdet : 0 < listStammerDet U V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length)
    (hV_sup : 2 ^ V.length < 3 ^ shortcutOnes V) :
    (3 ^ shortcutOnes V - 2 ^ V.length) * asyncSelPoly U V s <
      2 ^ (s.count false * U.length) * 3 ^ (s.count true * shortcutOnes V) := by
  set n₀ := s.count false
  set n₁ := s.count true
  set s_sort := List.replicate n₀ false ++ List.replicate n₁ true
  have hdrift_le := asyncBlocksWord_drift_le_sorted U V hdet.le s
  have hid_s := asyncBlocksWord_drift_det_identity U V s
  have hid_sort := asyncBlocksWord_drift_det_identity U V s_sort
  have hlen_eq : (asyncBlocksWord U V s).length = (asyncBlocksWord U V s_sort).length := by
    rw [asyncBlocksWord_length, asyncBlocksWord_length]
    simp [s_sort, List.count_append, List.count_replicate, n₀, n₁]
  have hones_eq : shortcutOnes (asyncBlocksWord U V s) =
      shortcutOnes (asyncBlocksWord U V s_sort) := by
    rw [asyncBlocksWord_shortcutOnes, asyncBlocksWord_shortcutOnes]
    simp [s_sort, List.count_append, List.count_replicate, n₀, n₁]
  have hDU_pos : (0 : ℤ) < (2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U := by
    have hltZ : (3 : ℤ) ^ shortcutOnes U < (2 : ℤ) ^ U.length := by exact_mod_cast hU_sub
    linarith
  have hmul_poly : listStammerDet U V * (asyncSelPoly U V s : ℤ) ≤
      listStammerDet U V * (asyncSelPoly U V s_sort : ℤ) := by
    rw [← hid_s, ← hid_sort, hlen_eq, hones_eq]
    have hdz : (shortcutWordDrift (asyncBlocksWord U V s) : ℤ) ≤
        (shortcutWordDrift (asyncBlocksWord U V s_sort) : ℤ) := by exact_mod_cast hdrift_le
    nlinarith
  have hpoly_le : asyncSelPoly U V s ≤ asyncSelPoly U V s_sort := by
    exact_mod_cast le_of_mul_le_mul_left hmul_poly hdet
  have hmul_le := Nat.mul_le_mul_left (3 ^ shortcutOnes V - 2 ^ V.length) hpoly_le
  rw [asyncSelPoly_sorted_closed_form U V n₀ n₁ hV_sup] at hmul_le
  have hsub_lt : 3 ^ (n₁ * shortcutOnes V) - 2 ^ (n₁ * V.length) < 3 ^ (n₁ * shortcutOnes V) := by
    have hpos : 0 < 2 ^ (n₁ * V.length) := Nat.pow_pos (by decide)
    have hle : 2 ^ (n₁ * V.length) ≤ 3 ^ (n₁ * shortcutOnes V) := by
      rw [Nat.mul_comm n₁ V.length, Nat.mul_comm n₁ (shortcutOnes V), pow_mul, pow_mul]
      exact Nat.pow_le_pow_left hV_sup.le n₁
    omega
  exact lt_of_le_of_lt hmul_le (Nat.mul_lt_mul_of_pos_left hsub_lt (Nat.pow_pos (by decide)))

/-! ## 3. Cycle Divisibility of `asyncSelPoly` & Effective Log-Measure Lower Bound -/

private lemma coprime_cycleDen_two_pow_three_pow {S A a b : ℕ}
    (hS : 1 ≤ S) (hA : 1 ≤ A) (hratio : 3 ^ A < 2 ^ S) :
    Nat.Coprime (2 ^ S - 3 ^ A) (2 ^ a * 3 ^ b) := by
  have h2dvd : 2 ∣ 2 ^ S := dvd_pow_self 2 (by omega)
  have h3dvd : 3 ∣ 3 ^ A := dvd_pow_self 3 (by omega)
  have hD_odd : (2 ^ S - 3 ^ A) % 2 = 1 := by
    obtain ⟨m, hm⟩ := h2dvd
    have h3o := three_pow_mod_two A
    omega
  have hc2 : Nat.Coprime (2 ^ S - 3 ^ A) 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hd => by
      have := Nat.mod_eq_zero_of_dvd hd; omega).symm
  have h2_ndvd3 : ¬ 3 ∣ 2 ^ S := fun hd =>
    Nat.Prime.not_dvd_one Nat.prime_three
      ((Nat.Coprime.gcd_eq_one ((by decide : Nat.Coprime 2 3).pow_left S)) ▸
        Nat.dvd_gcd hd (dvd_refl 3))
  have hD_n3 : ¬ 3 ∣ (2 ^ S - 3 ^ A) := by
    intro hd
    obtain ⟨m, hm⟩ := h3dvd
    have hmod : (2 ^ S - 3 ^ A) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
    have hle : 3 ^ A ≤ 2 ^ S := hratio.le
    apply h2_ndvd3
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hc3 : Nat.Coprime (2 ^ S - 3 ^ A) 3 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hD_n3).symm
  exact (hc2.pow_right a).mul_right (hc3.pow_right b)

/-- **Cycle Divisibility of `asyncSelPoly`:**
when `listStammerDet U V = 2^a * 3^b`, `1 ≤ s.count true`, `1 ≤ shortcutOnes V`, `3^A < 2^S`,
and `cycleDen w ∣ shortcutWordDrift w`, we have `cycleDen w ∣ asyncSelPoly U V s` and
`0 < asyncSelPoly U V s`. -/
theorem cycle_forces_cycleDen_dvd_asyncSelPoly (U V : List Bool) (a b : ℕ)
    (hsmooth : listStammerDet U V = (2 : ℤ) ^ a * (3 : ℤ) ^ b)
    (s : List Bool) (hs1 : 1 ≤ s.count true) (hV_ones : 1 ≤ shortcutOnes V)
    (hratio : 3 ^ shortcutOnes (asyncBlocksWord U V s) < 2 ^ (asyncBlocksWord U V s).length)
    (hdvd : cycleDen (asyncBlocksWord U V s) ∣ shortcutWordDrift (asyncBlocksWord U V s)) :
    cycleDen (asyncBlocksWord U V s) ∣ asyncSelPoly U V s ∧ 0 < asyncSelPoly U V s := by
  have hmem : true ∈ s := by
    by_contra hnot
    have hc0 : s.count true = 0 := List.count_eq_zero.mpr hnot
    omega
  have hpoly_pos : 0 < asyncSelPoly U V s := (asyncSelPoly_pos_iff U V s).mpr hmem
  set w := asyncBlocksWord U V s
  have hV_len : 1 ≤ V.length := le_trans hV_ones (shortcutOnes_le_length V)
  have hw_len : 1 ≤ w.length := by
    change 1 ≤ (asyncBlocksWord U V s).length
    rw [asyncBlocksWord_length]
    nlinarith
  have hw_ones : 1 ≤ shortcutOnes w := by
    change 1 ≤ shortcutOnes (asyncBlocksWord U V s)
    rw [asyncBlocksWord_shortcutOnes]
    nlinarith
  have hD_lt : 3 ^ shortcutOnes w < 2 ^ w.length := hratio
  have hD_def : ((cycleDen w : ℕ) : ℤ) = (2 : ℤ) ^ w.length - (3 : ℤ) ^ shortcutOnes w := by
    unfold cycleDen; rw [Nat.cast_sub hD_lt.le]; push_cast; rfl
  have hdvdZ : ((cycleDen w : ℕ) : ℤ) ∣ (shortcutWordDrift w : ℤ) := by exact_mod_cast hdvd
  have hid := asyncBlocksWord_drift_det_identity U V s
  change ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (shortcutWordDrift w : ℤ) -
      (shortcutWordDrift U : ℤ) * ((2 : ℤ) ^ w.length - (3 : ℤ) ^ shortcutOnes w) =
      listStammerDet U V * (asyncSelPoly U V s : ℤ) at hid
  rw [hsmooth, ← hD_def] at hid
  have hmul_dvdZ : ((cycleDen w : ℕ) : ℤ) ∣
      ((2 ^ a * 3 ^ b : ℕ) : ℤ) * (asyncSelPoly U V s : ℤ) := by
    have hlhs : ((cycleDen w : ℕ) : ℤ) ∣
        ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (shortcutWordDrift w : ℤ) -
          (shortcutWordDrift U : ℤ) * (cycleDen w : ℤ) :=
      dvd_sub (dvd_mul_of_dvd_right hdvdZ _) (dvd_mul_left _ _)
    rw [hid] at hlhs
    simpa [Nat.cast_mul, Nat.cast_pow] using hlhs
  have hmul_dvdN : cycleDen w ∣ (2 ^ a * 3 ^ b) * asyncSelPoly U V s := by
    exact_mod_cast hmul_dvdZ
  have hcop : Nat.Coprime (cycleDen w) (2 ^ a * 3 ^ b) := by
    unfold cycleDen; exact coprime_cycleDen_two_pow_three_pow hw_len hw_ones hD_lt
  exact ⟨hcop.dvd_of_dvd_mul_left hmul_dvdN, hpoly_pos⟩

/-- **Effective Log-Measure Denominator Lower Bound:**
any `HasLogMeasure 2 3 C κ` (`0 < C ≤ K`) implies `2^S ≤ 2 * K * S^κ * (2^S - 3^A)` for all
`1 ≤ A` with `3^A < 2^S`. -/
theorem log_measure_cycleDen_lower_bound (K κ : ℕ) (C : ℝ)
    (hC_pos : 0 < C) (hC_le : C ≤ (K : ℝ)) (hmeas : HasLogMeasure 2 3 C κ)
    (S A : ℕ) (hA : 1 ≤ A) (hratio : 3 ^ A < 2 ^ S) :
    2 ^ S ≤ 2 * K * S ^ κ * (2 ^ S - 3 ^ A) := by
  have hK_pos : 1 ≤ K := by
    by_contra hK0
    have hKz : K = 0 := by omega
    rw [hKz, Nat.cast_zero] at hC_le
    linarith
  have hS_pos : 1 ≤ S := by
    have h3 : 3 ^ 1 ≤ 3 ^ A := Nat.pow_le_pow_right (by decide) hA
    by_contra hS0
    have hSz : S = 0 := by omega
    rw [hSz] at hratio
    omega
  by_cases h2 : 2 * 3 ^ A ≤ 2 ^ S
  · have hD : 2 ^ S ≤ 2 * (2 ^ S - 3 ^ A) := by omega
    have hKS : 1 ≤ K * S ^ κ := Nat.mul_pos hK_pos (Nat.pow_pos hS_pos)
    have hfac : 2 ≤ 2 * K * S ^ κ := by nlinarith
    exact le_trans hD (Nat.mul_le_mul_right _ hfac)
  · have h2_gt : 2 ^ S < 2 * 3 ^ A := by omega
    have hlf := hmeas S A hA hratio
    have hlog_eq : (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 =
        Real.log (((2 : ℝ) ^ S) / ((3 : ℝ) ^ A)) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hu_pos : (0 : ℝ) < ((2 : ℝ) ^ S) / ((3 : ℝ) ^ A) := by positivity
    have hlog_ub := Real.log_le_sub_one_of_pos hu_pos
    have hsub_eq : ((2 : ℝ) ^ S) / ((3 : ℝ) ^ A) - 1 =
        ((2 ^ S - 3 ^ A : ℕ) : ℝ) / ((3 : ℝ) ^ A) := by
      rw [Nat.cast_sub hratio.le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
      field_simp
    have h3_gt : (2 : ℝ) ^ S / 2 < (3 : ℝ) ^ A := by
      have h2R : (2 : ℝ) ^ S < 2 * (3 : ℝ) ^ A := by exact_mod_cast h2_gt
      linarith
    have hD_posR : (0 : ℝ) < ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt hratio
    have hdiv_ub : ((2 ^ S - 3 ^ A : ℕ) : ℝ) / ((3 : ℝ) ^ A) ≤
        2 * ((2 ^ S - 3 ^ A : ℕ) : ℝ) / ((2 : ℝ) ^ S) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hCS_pos : (0 : ℝ) < C * (S : ℝ) ^ κ := by positivity
    have hKS_le : C * (S : ℝ) ^ κ ≤ (K : ℝ) * (S : ℝ) ^ κ :=
      mul_le_mul_of_nonneg_right hC_le (by positivity)
    have hinv_le : 1 / ((K : ℝ) * (S : ℝ) ^ κ) ≤ 1 / (C * (S : ℝ) ^ κ) :=
      one_div_le_one_div_of_le hCS_pos hKS_le
    have hcomb : 1 / ((K : ℝ) * (S : ℝ) ^ κ) ≤
        2 * ((2 ^ S - 3 ^ A : ℕ) : ℝ) / ((2 : ℝ) ^ S) := by
      linarith
    have h2S_posR : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
    have hKS_posR : (0 : ℝ) < (K : ℝ) * (S : ℝ) ^ κ := by positivity
    have hfinalR : (2 : ℝ) ^ S ≤ 2 * (K : ℝ) * (S : ℝ) ^ κ * ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by
      have h1 := (div_le_div_iff₀ hKS_posR h2S_posR).mp hcomb
      linarith
    exact_mod_cast hfinalR

/-! ## 4. Fixed-Slice Counting & Subshift-Wide Exponential Exception Decay -/

/-- **Fixed-Slice Cycle Count Bound:**
every slice `cycleSlice U V n₀ n₁` (`1 ≤ n₁`) satisfies
`card (cycleSlice U V n₀ n₁) * (3^|V|₁ - 2^|V|) * 2^(n₁ * |V|) ≤ 2 * K * S^κ * 3^(n₁ * |V|₁)`. -/
theorem async_slice_cycle_count_le (K κ : ℕ) (C : ℝ)
    (hC_pos : 0 < C) (hC_le : C ≤ (K : ℝ)) (hmeas : HasLogMeasure 2 3 C κ)
    (U V : List Bool) (a b : ℕ)
    (hsmooth : listStammerDet U V = (2 : ℤ) ^ a * (3 : ℤ) ^ b)
    (hU_ones : 1 ≤ shortcutOnes U) (hV_ones : 1 ≤ shortcutOnes V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length) (hV_sup : 2 ^ V.length < 3 ^ shortcutOnes V)
    (n₀ n₁ : ℕ) (hn₁ : 1 ≤ n₁) :
    (cycleSlice U V n₀ n₁).card * (3 ^ shortcutOnes V - 2 ^ V.length) * 2 ^ (n₁ * V.length) ≤
      2 * K * (n₀ * U.length + n₁ * V.length) ^ κ * 3 ^ (n₁ * shortcutOnes V) := by
  have hU_len : 1 ≤ U.length := le_trans hU_ones (shortcutOnes_le_length U)
  have hV_len : 1 ≤ V.length := le_trans hV_ones (shortcutOnes_le_length V)
  have hdet_pos : 0 < listStammerDet U V := by
    rw [hsmooth]; positivity
  set S_sl := n₀ * U.length + n₁ * V.length
  set A_sl := n₀ * shortcutOnes U + n₁ * shortcutOnes V
  by_cases hratio_sl : 3 ^ A_sl < 2 ^ S_sl
  · set D := 2 ^ S_sl - 3 ^ A_sl
    have hD_pos : 0 < D := Nat.sub_pos_of_lt hratio_sl
    have hA_pos : 1 ≤ A_sl := by
      have hm : 1 ≤ n₁ * shortcutOnes V := Nat.mul_pos hn₁ hV_ones
      omega
    have hD_lb : 2 ^ S_sl ≤ 2 * K * S_sl ^ κ * D :=
      log_measure_cycleDen_lower_bound K κ C hC_pos hC_le hmeas S_sl A_sl hA_pos hratio_sl
    set dV := 3 ^ shortcutOnes V - 2 ^ V.length
    have hdV_pos : 0 < dV := Nat.sub_pos_of_lt hV_sup
    set M := 2 ^ (n₀ * U.length) * 3 ^ (n₁ * shortcutOnes V)
    have hslice_spec : ∀ f ∈ cycleSlice U V n₀ n₁,
        countFalse f = n₀ ∧ countTrue f = n₁ ∧
        (asyncBlocksWord U V (List.ofFn f)).length = S_sl ∧
        shortcutOnes (asyncBlocksWord U V (List.ofFn f)) = A_sl ∧
        cycleDen (asyncBlocksWord U V (List.ofFn f)) = D ∧
        D ∣ asyncSelPoly U V (List.ofFn f) ∧
        0 < asyncSelPoly U V (List.ofFn f) ∧
        dV * asyncSelPoly U V (List.ofFn f) < M := by
      intro f hf
      simp only [cycleSlice, sliceFunSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rcases hf with ⟨⟨hc0, hc1⟩, hrat_f, hdvd_f⟩
      have hc0' : (List.ofFn f).count false = n₀ := hc0
      have hc1' : (List.ofFn f).count true = n₁ := hc1
      have hlen_f : (asyncBlocksWord U V (List.ofFn f)).length = S_sl := by
        rw [asyncBlocksWord_length, hc0', hc1']
        dsimp only [S_sl]
        ring
      have hones_f : shortcutOnes (asyncBlocksWord U V (List.ofFn f)) = A_sl := by
        rw [asyncBlocksWord_shortcutOnes, hc0', hc1']
        dsimp only [A_sl]
        ring
      have hden_f : cycleDen (asyncBlocksWord U V (List.ofFn f)) = D := by
        unfold cycleDen; rw [hlen_f, hones_f]
      have hdvd_poly := cycle_forces_cycleDen_dvd_asyncSelPoly U V a b hsmooth (List.ofFn f)
        (by rw [hc1']; exact hn₁) hV_ones hrat_f hdvd_f
      rw [hden_f] at hdvd_poly
      have hbd := asyncSelPoly_le_sorted_bound U V (List.ofFn f) hdet_pos hU_sub hV_sup
      change dV * asyncSelPoly U V (List.ofFn f) <
        2 ^ (countFalse f * U.length) * 3 ^ (countTrue f * shortcutOnes V) at hbd
      rw [hc0, hc1] at hbd
      exact ⟨hc0, hc1, hlen_f, hones_f, hden_f, hdvd_poly.1, hdvd_poly.2, hbd⟩
    let q : (Fin (n₀ + n₁) → Bool) → ℕ := fun f => asyncSelPoly U V (List.ofFn f) / D
    have hq_mem : ∀ f ∈ cycleSlice U V n₀ n₁,
        q f ∈ Finset.Icc 1 (M / (dV * D)) := by
      intro f hf
      obtain ⟨_, _, _, _, _, hdvd_p, hpos_p, hlt_M⟩ := hslice_spec f hf
      have hmul_q : D * q f = asyncSelPoly U V (List.ofFn f) :=
        Nat.mul_div_cancel' hdvd_p
      have hq_pos : 1 ≤ q f := by
        by_contra hq0
        have hqz : q f = 0 := by omega
        rw [hqz, mul_zero] at hmul_q
        omega
      have hq_ub : (dV * D) * q f ≤ M := by
        rw [mul_assoc, hmul_q]
        exact hlt_M.le
      have hq_div : q f ≤ M / (dV * D) :=
        (Nat.le_div_iff_mul_le (Nat.mul_pos hdV_pos hD_pos)).mpr (by rw [mul_comm]; exact hq_ub)
      exact Finset.mem_Icc.mpr ⟨hq_pos, hq_div⟩
    have hq_inj : Set.InjOn q (cycleSlice U V n₀ n₁ : Set (Fin (n₀ + n₁) → Bool)) := by
      intro f₁ hf₁ f₂ hf₂ heq
      obtain ⟨hc0_1, hc1_1, _, _, _, hdvd_1, _, _⟩ := hslice_spec f₁ hf₁
      obtain ⟨hc0_2, hc1_2, _, _, _, hdvd_2, _, _⟩ := hslice_spec f₂ hf₂
      have h1 : D * q f₁ = asyncSelPoly U V (List.ofFn f₁) := Nat.mul_div_cancel' hdvd_1
      have h2 : D * q f₂ = asyncSelPoly U V (List.ofFn f₂) := Nat.mul_div_cancel' hdvd_2
      have hpoly_eq : asyncSelPoly U V (List.ofFn f₁) = asyncSelPoly U V (List.ofFn f₂) := by
        rw [← h1, ← h2, heq]
      have hlist_eq : List.ofFn f₁ = List.ofFn f₂ :=
        asyncSelPoly_injective_on_slice U V hU_len hV_len (List.ofFn f₁) (List.ofFn f₂)
          (by change countFalse f₁ = countFalse f₂; omega)
          (by change countTrue f₁ = countTrue f₂; omega) hpoly_eq
      exact List.ofFn_injective hlist_eq
    have hcard_le : (cycleSlice U V n₀ n₁).card ≤ M / (dV * D) := by
      have hle := Finset.card_le_card_of_injOn q hq_mem hq_inj
      simpa using hle
    have hcard_mul : (cycleSlice U V n₀ n₁).card * dV * D ≤ M := by
      rw [mul_assoc]
      exact (Nat.le_div_iff_mul_le (Nat.mul_pos hdV_pos hD_pos)).mp hcard_le
    have hmul_tot : ((cycleSlice U V n₀ n₁).card * dV * 2 ^ (n₁ * V.length)) * D ≤
        (2 * K * S_sl ^ κ * 3 ^ (n₁ * shortcutOnes V)) * D := by
      calc ((cycleSlice U V n₀ n₁).card * dV * 2 ^ (n₁ * V.length)) * D
          = ((cycleSlice U V n₀ n₁).card * dV * D) * 2 ^ (n₁ * V.length) := by ring
        _ ≤ M * 2 ^ (n₁ * V.length) := Nat.mul_le_mul_right _ hcard_mul
        _ = (2 ^ (n₀ * U.length) * 2 ^ (n₁ * V.length)) * 3 ^ (n₁ * shortcutOnes V) := by
            dsimp only [M]; ring
        _ = 2 ^ S_sl * 3 ^ (n₁ * shortcutOnes V) := by
            dsimp only [S_sl]; rw [pow_add]
        _ ≤ (2 * K * S_sl ^ κ * D) * 3 ^ (n₁ * shortcutOnes V) :=
            Nat.mul_le_mul_right _ hD_lb
        _ = (2 * K * S_sl ^ κ * 3 ^ (n₁ * shortcutOnes V)) * D := by ring
    exact Nat.le_of_mul_le_mul_right hmul_tot hD_pos
  · have hempty : cycleSlice U V n₀ n₁ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro f hf
      simp only [cycleSlice, sliceFunSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      have hlen_f : (asyncBlocksWord U V (List.ofFn f)).length = S_sl := by
        rw [asyncBlocksWord_length]
        change U.length * countFalse f + V.length * countTrue f = n₀ * U.length + n₁ * V.length
        rw [hf.1.1, hf.1.2]; ring
      have hones_f : shortcutOnes (asyncBlocksWord U V (List.ofFn f)) = A_sl := by
        rw [asyncBlocksWord_shortcutOnes]
        change shortcutOnes U * countFalse f + shortcutOnes V * countTrue f =
          n₀ * shortcutOnes U + n₁ * shortcutOnes V
        rw [hf.1.1, hf.1.2]; ring
      rw [hlen_f, hones_f] at hf
      exact hratio_sl hf.2.1
    rw [hempty]
    simp

private def castPermSlice (n₁ N : ℕ) (hn₁ : n₁ ≤ N)
    (f : Fin (N - n₁ + n₁) → Bool) : Fin N → Bool :=
  fun i => f ⟨i.1, by omega⟩

private lemma castPermSlice_injective (n₁ N : ℕ) (hn₁ : n₁ ≤ N) :
    Function.Injective (castPermSlice n₁ N hn₁) := by
  intro f₁ f₂ heq
  funext j
  have hj := congrFun heq ⟨j.1, by omega⟩
  simpa [castPermSlice] using hj

private lemma list_ofFn_castPermSlice (n₁ N : ℕ) (hn₁ : n₁ ≤ N) (f : Fin (N - n₁ + n₁) → Bool) :
    List.ofFn (castPermSlice n₁ N hn₁ f) = List.ofFn f := by
  have hlen : (List.ofFn (castPermSlice n₁ N hn₁ f)).length = (List.ofFn f).length := by
    simp; omega
  refine List.ext_getElem hlen fun i h1 h2 => ?_
  simp [castPermSlice]

/-- **Unconditional Positive-Entropy Exponential Exception Density Bound (`m = Θ(S)`):**
for any `{2, 3}`-smooth positive-`det` pair `(U, V)` (`listStammerDet U V = 2^a * 3^b`, `3^|U|₁ < 2^|U|`,
`2^|V| < 3^|V|₁`) and any two-logarithm measure `HasLogMeasure 2 3 C κ` (`0 < C ≤ K`), the fraction of
non-constant-`U` selectors in `Fin N → Bool` (`1 ≤ countTrue`) admitting an integer cycle satisfies
`card (cycleExceptions U V N) / 2^N ≤ (2 * K * N * (N * max |U| |V|)^κ / (3^|V|₁ - 2^|V|)) * (3^|V|₁ / 2^(|V|+1))^N`. -/
theorem async_subshift_cycle_exception_density_le (K κ : ℕ) (C : ℝ)
    (hC_pos : 0 < C) (hC_le : C ≤ (K : ℝ)) (hmeas : HasLogMeasure 2 3 C κ)
    (U V : List Bool) (a b : ℕ)
    (hsmooth : listStammerDet U V = (2 : ℤ) ^ a * (3 : ℤ) ^ b)
    (hU_ones : 1 ≤ shortcutOnes U) (hV_ones : 1 ≤ shortcutOnes V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length) (hV_sup : 2 ^ V.length < 3 ^ shortcutOnes V)
    (N : ℕ) :
    ((cycleExceptions U V N).card : ℝ) / (2 : ℝ) ^ N ≤
      (2 * (K : ℝ) * (N : ℝ) * ((N * max U.length V.length : ℕ) : ℝ) ^ κ /
        ((3 ^ shortcutOnes V - 2 ^ V.length : ℕ) : ℝ)) *
        (((3 ^ shortcutOnes V : ℕ) : ℝ) / ((2 ^ (V.length + 1) : ℕ) : ℝ)) ^ N := by
  have hU_len : 1 ≤ U.length := le_trans hU_ones (shortcutOnes_le_length U)
  have hV_len : 1 ≤ V.length := le_trans hV_ones (shortcutOnes_le_length V)
  have hdV_pos : (0 : ℝ) < ((3 ^ shortcutOnes V - 2 ^ V.length : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hV_sup
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hempty : cycleExceptions U V 0 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro f hf
      simp only [cycleExceptions, Finset.mem_filter] at hf
      have hc0 : countTrue f = 0 := by simp [countTrue, List.ofFn_zero]
      omega
    rw [hempty]
    simp
  · have hcover : cycleExceptions U V N ⊆
        (Finset.Icc 1 N).biUnion fun n₁ =>
          if hn₁ : n₁ ≤ N then (cycleSlice U V (N - n₁) n₁).map
            ⟨castPermSlice n₁ N hn₁, castPermSlice_injective n₁ N hn₁⟩
          else ∅ := by
      intro f hf
      simp only [cycleExceptions, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rcases hf with ⟨hct1, hrat, hdvd⟩
      have hct_sum := count_false_add_count_true (List.ofFn f)
      simp only [List.length_ofFn] at hct_sum
      set n₁ := countTrue f
      have hn₁_le : n₁ ≤ N := by change (List.ofFn f).count true ≤ N; omega
      have hn₁_mem : n₁ ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hct1, hn₁_le⟩
      rw [Finset.mem_biUnion]
      refine ⟨n₁, hn₁_mem, ?_⟩
      simp only [hn₁_le, ↓reduceDIte, Finset.mem_map]
      refine ⟨fun i => f ⟨i.1, by omega⟩, ?_, ?_⟩
      · simp only [cycleSlice, sliceFunSet, Finset.mem_filter, Finset.mem_univ, true_and]
        have hlist_eq : List.ofFn (fun i : Fin (N - n₁ + n₁) => f ⟨i.1, by omega⟩) =
            List.ofFn f := by
          have hlen : (List.ofFn (fun i : Fin (N - n₁ + n₁) => f ⟨i.1, by omega⟩)).length =
              (List.ofFn f).length := by simp; omega
          exact List.ext_getElem hlen fun i h1 h2 => by simp
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · change (List.ofFn _).count false = N - n₁
          rw [hlist_eq]; change countFalse f = N - n₁; dsimp only [n₁, countFalse, countTrue]; omega
        · change (List.ofFn _).count true = n₁
          rw [hlist_eq]; rfl
        · rw [hlist_eq]; exact hrat
        · rw [hlist_eq]; exact hdvd
      · ext i; rfl
    have hcard_sum : (cycleExceptions U V N).card ≤
        ∑ n₁ ∈ Finset.Icc 1 N, (cycleSlice U V (N - n₁) n₁).card := by
      have h1 := Finset.card_le_card hcover
      have h2 := Finset.card_biUnion_le (s := Finset.Icc 1 N) (t := fun n₁ =>
        if hn₁ : n₁ ≤ N then (cycleSlice U V (N - n₁) n₁).map
          ⟨castPermSlice n₁ N hn₁, castPermSlice_injective n₁ N hn₁⟩
        else ∅)
      refine le_trans h1 (le_trans h2 (Finset.sum_le_sum fun n₁ hn₁ => ?_))
      have hn₁_le : n₁ ≤ N := (Finset.mem_Icc.mp hn₁).2
      simp only [hn₁_le, ↓reduceDIte, Finset.card_map]
      exact le_rfl
    have hterm_le : ∀ n₁ ∈ Finset.Icc 1 N,
        ((cycleSlice U V (N - n₁) n₁).card : ℝ) / (2 : ℝ) ^ N ≤
          (2 * (K : ℝ) * ((N * max U.length V.length : ℕ) : ℝ) ^ κ /
            ((3 ^ shortcutOnes V - 2 ^ V.length : ℕ) : ℝ)) *
            (((3 ^ shortcutOnes V : ℕ) : ℝ) / ((2 ^ (V.length + 1) : ℕ) : ℝ)) ^ N := by
      intro n₁ hn₁
      obtain ⟨hn₁_ge, hn₁_le⟩ := Finset.mem_Icc.mp hn₁
      have hsl := async_slice_cycle_count_le K κ C hC_pos hC_le hmeas U V a b hsmooth
        hU_ones hV_ones hU_sub hV_sup (N - n₁) n₁ hn₁_ge
      have hslR : ((cycleSlice U V (N - n₁) n₁).card : ℝ) *
            ((3 ^ shortcutOnes V - 2 ^ V.length : ℕ) : ℝ) * (2 : ℝ) ^ (n₁ * V.length) ≤
          2 * (K : ℝ) * (((N - n₁) * U.length + n₁ * V.length : ℕ) : ℝ) ^ κ *
            (3 : ℝ) ^ (n₁ * shortcutOnes V) := by
        exact_mod_cast hsl
      have hS_le : (N - n₁) * U.length + n₁ * V.length ≤ N * max U.length V.length := by
        calc (N - n₁) * U.length + n₁ * V.length
            ≤ (N - n₁) * max U.length V.length + n₁ * max U.length V.length := by
              exact Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_left _ _))
                (Nat.mul_le_mul_left _ (le_max_right _ _))
          _ = (N - n₁ + n₁) * max U.length V.length := by rw [← add_mul]
          _ = N * max U.length V.length := by rw [Nat.sub_add_cancel hn₁_le]
      have hS_leR : (((N - n₁) * U.length + n₁ * V.length : ℕ) : ℝ) ^ κ ≤
          ((N * max U.length V.length : ℕ) : ℝ) ^ κ :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hS_le) κ
      have hr_ge_1 : (1 : ℝ) ≤ (3 : ℝ) ^ shortcutOnes V / (2 : ℝ) ^ V.length := by
        rw [one_le_div (by positivity)]
        exact_mod_cast hV_sup.le
      have hpow_r : ((3 : ℝ) ^ shortcutOnes V / (2 : ℝ) ^ V.length) ^ n₁ ≤
          ((3 : ℝ) ^ shortcutOnes V / (2 : ℝ) ^ V.length) ^ N :=
        pow_le_pow_right₀ hr_ge_1 hn₁_le
      have hdiv1 : ((cycleSlice U V (N - n₁) n₁).card : ℝ) ≤
          (2 * (K : ℝ) * ((N * max U.length V.length : ℕ) : ℝ) ^ κ /
            ((3 ^ shortcutOnes V - 2 ^ V.length : ℕ) : ℝ)) *
            ((3 : ℝ) ^ shortcutOnes V / (2 : ℝ) ^ V.length) ^ N := by
        have hpow_div : (3 : ℝ) ^ (n₁ * shortcutOnes V) / (2 : ℝ) ^ (n₁ * V.length) =
            ((3 : ℝ) ^ shortcutOnes V / (2 : ℝ) ^ V.length) ^ n₁ := by
          rw [mul_comm n₁, mul_comm n₁ V.length, pow_mul, pow_mul, div_pow]
        have hLHS_pos : (0 : ℝ) < ((3 ^ shortcutOnes V - 2 ^ V.length : ℕ) : ℝ) *
            (2 : ℝ) ^ (n₁ * V.length) := by positivity
        have hsl2 : ((cycleSlice U V (N - n₁) n₁).card : ℝ) *
              (((3 ^ shortcutOnes V - 2 ^ V.length : ℕ) : ℝ) * (2 : ℝ) ^ (n₁ * V.length)) ≤
            2 * (K : ℝ) * ((N * max U.length V.length : ℕ) : ℝ) ^ κ *
              (3 : ℝ) ^ (n₁ * shortcutOnes V) := by
          have h1 : 2 * (K : ℝ) * (((N - n₁) * U.length + n₁ * V.length : ℕ) : ℝ) ^ κ *
                (3 : ℝ) ^ (n₁ * shortcutOnes V) ≤
              2 * (K : ℝ) * ((N * max U.length V.length : ℕ) : ℝ) ^ κ *
                (3 : ℝ) ^ (n₁ * shortcutOnes V) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS_leR (by positivity)) (by positivity)
          exact le_trans (le_trans (le_of_eq (by ring)) hslR) h1
        have hsl3 := (le_div_iff₀ hLHS_pos).mpr hsl2
        calc ((cycleSlice U V (N - n₁) n₁).card : ℝ)
            ≤ (2 * (K : ℝ) * ((N * max U.length V.length : ℕ) : ℝ) ^ κ *
                (3 : ℝ) ^ (n₁ * shortcutOnes V)) /
                (((3 ^ shortcutOnes V - 2 ^ V.length : ℕ) : ℝ) * (2 : ℝ) ^ (n₁ * V.length)) := hsl3
          _ = (2 * (K : ℝ) * ((N * max U.length V.length : ℕ) : ℝ) ^ κ /
                ((3 ^ shortcutOnes V - 2 ^ V.length : ℕ) : ℝ)) *
                ((3 : ℝ) ^ (n₁ * shortcutOnes V) / (2 : ℝ) ^ (n₁ * V.length)) := by ring
          _ = (2 * (K : ℝ) * ((N * max U.length V.length : ℕ) : ℝ) ^ κ /
                ((3 ^ shortcutOnes V - 2 ^ V.length : ℕ) : ℝ)) *
                ((3 : ℝ) ^ shortcutOnes V / (2 : ℝ) ^ V.length) ^ n₁ := by rw [hpow_div]
          _ ≤ (2 * (K : ℝ) * ((N * max U.length V.length : ℕ) : ℝ) ^ κ /
                ((3 ^ shortcutOnes V - 2 ^ V.length : ℕ) : ℝ)) *
                ((3 : ℝ) ^ shortcutOnes V / (2 : ℝ) ^ V.length) ^ N :=
              mul_le_mul_of_nonneg_left hpow_r (by positivity)
      have hpow_comb : ((3 : ℝ) ^ shortcutOnes V / (2 : ℝ) ^ V.length) ^ N / (2 : ℝ) ^ N =
          (((3 ^ shortcutOnes V : ℕ) : ℝ) / ((2 ^ (V.length + 1) : ℕ) : ℝ)) ^ N := by
        rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, pow_succ, ← div_pow,
          ← div_div]
      calc ((cycleSlice U V (N - n₁) n₁).card : ℝ) / (2 : ℝ) ^ N
          ≤ ((2 * (K : ℝ) * ((N * max U.length V.length : ℕ) : ℝ) ^ κ /
              ((3 ^ shortcutOnes V - 2 ^ V.length : ℕ) : ℝ)) *
              ((3 : ℝ) ^ shortcutOnes V / (2 : ℝ) ^ V.length) ^ N) / (2 : ℝ) ^ N :=
            div_le_div_of_nonneg_right hdiv1 (by positivity)
        _ = (2 * (K : ℝ) * ((N * max U.length V.length : ℕ) : ℝ) ^ κ /
              ((3 ^ shortcutOnes V - 2 ^ V.length : ℕ) : ℝ)) *
              (((3 : ℝ) ^ shortcutOnes V / (2 : ℝ) ^ V.length) ^ N / (2 : ℝ) ^ N) := by ring
        _ = (2 * (K : ℝ) * ((N * max U.length V.length : ℕ) : ℝ) ^ κ /
              ((3 ^ shortcutOnes V - 2 ^ V.length : ℕ) : ℝ)) *
              (((3 ^ shortcutOnes V : ℕ) : ℝ) / ((2 ^ (V.length + 1) : ℕ) : ℝ)) ^ N := by
            rw [hpow_comb]
    have hsumR := Finset.sum_le_sum hterm_le
    rw [Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul] at hsumR
    have hcardR : ((cycleExceptions U V N).card : ℝ) / (2 : ℝ) ^ N ≤
        ∑ n₁ ∈ Finset.Icc 1 N, ((cycleSlice U V (N - n₁) n₁).card : ℝ) / (2 : ℝ) ^ N := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_sum) (by positivity)
    refine le_trans hcardR (le_trans hsumR (le_of_eq ?_))
    ring

/-- **Asymptotic Exponential Decay to Zero:**
whenever `3^|V|₁ < 2^(|V|+1)`, the cycle exception density on `{U, V}^N` converges to `0` as `N → ∞`. -/
theorem async_subshift_cycle_exception_density_tendsto_zero (K κ : ℕ) (C : ℝ)
    (hC_pos : 0 < C) (hC_le : C ≤ (K : ℝ)) (hmeas : HasLogMeasure 2 3 C κ)
    (U V : List Bool) (a b : ℕ)
    (hsmooth : listStammerDet U V = (2 : ℤ) ^ a * (3 : ℤ) ^ b)
    (hU_ones : 1 ≤ shortcutOnes U) (hV_ones : 1 ≤ shortcutOnes V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length) (hV_sup : 2 ^ V.length < 3 ^ shortcutOnes V)
    (hdecay : 3 ^ shortcutOnes V < 2 ^ (V.length + 1)) :
    Filter.Tendsto (fun N : ℕ => ((cycleExceptions U V N).card : ℝ) / (2 : ℝ) ^ N)
      Filter.atTop (nhds 0) := by
  set dV := ((3 ^ shortcutOnes V - 2 ^ V.length : ℕ) : ℝ)
  set M₀ := max U.length V.length
  set r : ℝ := ((3 ^ shortcutOnes V : ℕ) : ℝ) / ((2 ^ (V.length + 1) : ℕ) : ℝ)
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := by
    dsimp only [r]
    rw [div_lt_one (by positivity)]
    exact_mod_cast hdecay
  have hbound : ∀ N : ℕ,
      ((cycleExceptions U V N).card : ℝ) / (2 : ℝ) ^ N ≤
        (2 * (K : ℝ) * (M₀ : ℝ) ^ κ / dV) * ((N : ℝ) ^ (κ + 1) * r ^ N) := by
    intro N
    have hle := async_subshift_cycle_exception_density_le K κ C hC_pos hC_le hmeas U V a b hsmooth
      hU_ones hV_ones hU_sub hV_sup N
    have heq : (2 * (K : ℝ) * (N : ℝ) * ((N * M₀ : ℕ) : ℝ) ^ κ / dV) * r ^ N =
        (2 * (K : ℝ) * (M₀ : ℝ) ^ κ / dV) * ((N : ℝ) ^ (κ + 1) * r ^ N) := by
      rw [Nat.cast_mul, mul_pow, pow_succ]
      ring
    exact hle.trans_eq heq
  have hpoly_exp : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (κ + 1) * r ^ N)
      Filter.atTop (nhds 0) := by
    simpa [r] using tendsto_pow_const_mul_const_pow_of_abs_lt_one (κ + 1) (abs_lt.mpr ⟨by linarith, hr_lt⟩)
  have hconst_tend : Filter.Tendsto
      (fun N : ℕ => (2 * (K : ℝ) * (M₀ : ℝ) ^ κ / dV) * ((N : ℝ) ^ (κ + 1) * r ^ N))
      Filter.atTop (nhds 0) := by
    simpa using hpoly_exp.const_mul (2 * (K : ℝ) * (M₀ : ℝ) ^ κ / dV)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconst_tend
    (fun N => div_nonneg (Nat.cast_nonneg _) (by positivity)) hbound

/-! ## 5. Unconditional Padé `κ = 14` Instantiations & `> 2^27` Non-Vacuity Witness -/

/-- **Theorem (`{11010, 110}^N` Unconditional Exponential Decay `(9/16)^N`):**
across `{block5Base, tail3}^N` (`{11010, 110}^N`), the cycle exception density decays as
`O(N^15) * (9 / 16)^N → 0` (exponent `≈ 2^(-0.83007 N)`). -/
theorem five_three_async_exponential_cycle_decay :
    (∀ N : ℕ, ((cycleExceptions block5Base tail3 N).card : ℝ) / (2 : ℝ) ^ N ≤
      (30 * (10 : ℝ) ^ 55 * (N : ℝ) * ((5 * N : ℕ) : ℝ) ^ 14) * ((9 : ℝ) / 16) ^ N) ∧
    Filter.Tendsto (fun N : ℕ => ((cycleExceptions block5Base tail3 N).card : ℝ) / (2 : ℝ) ^ N)
      Filter.atTop (nhds 0) := by
  have hspec : block5Base.length = 5 ∧ shortcutOnes block5Base = 3 ∧
      tail3.length = 3 ∧ shortcutOnes tail3 = 2 ∧
      listStammerDet block5Base tail3 = (2 : ℤ) ^ 4 * (3 : ℤ) ^ 1 ∧
      3 ^ 3 < 2 ^ 5 ∧ 2 ^ 3 < 3 ^ 2 ∧ 3 ^ 2 < 2 ^ (3 + 1) := by decide
  refine ⟨?_, ?_⟩
  · intro N
    have hbd := async_subshift_cycle_exception_density_le (15 * 10 ^ 55) 14 (15 * (10 : ℝ) ^ 55)
      (by positivity) (by norm_num) pade_kappa14_hasLogMeasure block5Base tail3 4 1
      hspec.2.2.2.2.1 (by rw [hspec.2.1]; decide) (by rw [hspec.2.2.2.1]; decide)
      (by rw [hspec.1, hspec.2.1]; exact hspec.2.2.2.2.2.1)
      (by rw [hspec.2.2.1, hspec.2.2.2.1]; exact hspec.2.2.2.2.2.2.1) N
    rw [hspec.1, hspec.2.2.1, hspec.2.2.2.1] at hbd
    have hmax : max 5 3 = 5 := by decide
    have hsub : 3 ^ 2 - 2 ^ 3 = 1 := by decide
    have h15 : ((15 * 10 ^ 55 : ℕ) : ℝ) = 15 * (10 : ℝ) ^ 55 := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    have h916 : (((3 ^ 2 : ℕ) : ℝ) / ((2 ^ (3 + 1) : ℕ) : ℝ)) = (9 : ℝ) / 16 := by norm_num
    have hdiv1 : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
    rw [hmax, hsub, h15, mul_comm N 5, h916, hdiv1] at hbd
    exact hbd.trans_eq (by ring)
  · exact async_subshift_cycle_exception_density_tendsto_zero (15 * 10 ^ 55) 14
      (15 * (10 : ℝ) ^ 55) (by positivity) (by norm_num) pade_kappa14_hasLogMeasure
      block5Base tail3 4 1 hspec.2.2.2.2.1 (by rw [hspec.2.1]; decide)
      (by rw [hspec.2.2.2.1]; decide)
      (by rw [hspec.1, hspec.2.1]; exact hspec.2.2.2.2.2.1)
      (by rw [hspec.2.2.1, hspec.2.2.2.1]; exact hspec.2.2.2.2.2.2.1)
      (by rw [hspec.2.2.1, hspec.2.2.2.1]; exact hspec.2.2.2.2.2.2.2)

/-- **Levels 3 & 4 Unconditional Exponential Cycle Decay:**
both `{c27List, c19List}^N` (`(3^12 / 2^20)^N`, exponent `≈ 2^(-0.9804 N)`) and
`{c485List, c84List}^N` (`(3^53 / 2^85)^N`, exponent `≈ 2^(-0.99997 N)`) obey unconditional
exponential cycle exception decay converging to `0` as `N → ∞`. -/
theorem c27_c19_and_c485_c84_exponential_cycle_decay :
    ((∀ N : ℕ, ((cycleExceptions c27List c19List N).card : ℝ) / (2 : ℝ) ^ N ≤
      (2 * ((15 * 10 ^ 55 : ℕ) : ℝ) * (N : ℝ) * ((27 * N : ℕ) : ℝ) ^ 14 /
        ((3 ^ 12 - 2 ^ 19 : ℕ) : ℝ)) *
        (((3 ^ 12 : ℕ) : ℝ) / ((2 ^ 20 : ℕ) : ℝ)) ^ N) ∧
     Filter.Tendsto (fun N : ℕ => ((cycleExceptions c27List c19List N).card : ℝ) / (2 : ℝ) ^ N)
       Filter.atTop (nhds 0)) ∧
    ((∀ N : ℕ, ((cycleExceptions c485List c84List N).card : ℝ) / (2 : ℝ) ^ N ≤
      (2 * ((15 * 10 ^ 55 : ℕ) : ℝ) * (N : ℝ) * ((485 * N : ℕ) : ℝ) ^ 14 /
        ((3 ^ 53 - 2 ^ 84 : ℕ) : ℝ)) *
        (((3 ^ 53 : ℕ) : ℝ) / ((2 ^ 85 : ℕ) : ℝ)) ^ N) ∧
     Filter.Tendsto (fun N : ℕ => ((cycleExceptions c485List c84List N).card : ℝ) / (2 : ℝ) ^ N)
       Filter.atTop (nhds 0)) := by
  have hs3 := c27_c19_list_specs
  have h3_sup : 2 ^ 19 < 3 ^ 12 := by decide
  have h3_dec : 3 ^ 12 < 2 ^ (19 + 1) := by decide
  have hs4 := c485_c84_fast_specs
  have h485_ones : shortcutOnes c485List = 306 := (fastOnesDrift_fst c485List).symm.trans hs4.2.1
  have h84_ones : shortcutOnes c84List = 53 := (fastOnesDrift_fst c84List).symm.trans hs4.2.2.2.1
  have h4_det : listStammerDet c485List c84List = (2 : ℤ) ^ 83 * (3 : ℤ) ^ 306 := by
    rw [← fastListStammerDet_eq]; exact hs4.2.2.2.2.2.2.1
  have h4_dec : 3 ^ 53 < 2 ^ (84 + 1) := by decide
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro N
    have hbd := async_subshift_cycle_exception_density_le (15 * 10 ^ 55) 14 (15 * (10 : ℝ) ^ 55)
      (by positivity) (by norm_num) pade_kappa14_hasLogMeasure c27List c19List 18 17
      hs3.2.2.2.2.2.1 (by rw [hs3.2.1]; decide) (by rw [hs3.2.2.2.1]; decide)
      (by rw [hs3.1, hs3.2.1]; exact hs3.2.2.2.2.1)
      (by rw [hs3.2.2.1, hs3.2.2.2.1]; exact h3_sup) N
    rw [hs3.1, hs3.2.2.1, hs3.2.2.2.1] at hbd
    rw [show max 27 19 = 27 by decide, mul_comm N 27, show 19 + 1 = 20 by decide] at hbd
    exact hbd
  · exact async_subshift_cycle_exception_density_tendsto_zero (15 * 10 ^ 55) 14
      (15 * (10 : ℝ) ^ 55) (by positivity) (by norm_num) pade_kappa14_hasLogMeasure
      c27List c19List 18 17 hs3.2.2.2.2.2.1 (by rw [hs3.2.1]; decide)
      (by rw [hs3.2.2.2.1]; decide)
      (by rw [hs3.1, hs3.2.1]; exact hs3.2.2.2.2.1)
      (by rw [hs3.2.2.1, hs3.2.2.2.1]; exact h3_sup)
      (by rw [hs3.2.2.1, hs3.2.2.2.1]; exact h3_dec)
  · intro N
    have hbd := async_subshift_cycle_exception_density_le (15 * 10 ^ 55) 14 (15 * (10 : ℝ) ^ 55)
      (by positivity) (by norm_num) pade_kappa14_hasLogMeasure c485List c84List 83 306
      h4_det (by rw [h485_ones]; decide) (by rw [h84_ones]; decide)
      (by rw [hs4.1, h485_ones]; exact hs4.2.2.2.2.1)
      (by rw [hs4.2.2.1, h84_ones]; exact hs4.2.2.2.2.2.1) N
    rw [hs4.1, hs4.2.2.1, h84_ones] at hbd
    rw [show max 485 84 = 485 by decide, mul_comm N 485, show 84 + 1 = 85 by decide] at hbd
    exact hbd
  · exact async_subshift_cycle_exception_density_tendsto_zero (15 * 10 ^ 55) 14
      (15 * (10 : ℝ) ^ 55) (by positivity) (by norm_num) pade_kappa14_hasLogMeasure
      c485List c84List 83 306 h4_det (by rw [h485_ones]; decide) (by rw [h84_ones]; decide)
      (by rw [hs4.1, h485_ones]; exact hs4.2.2.2.2.1)
      (by rw [hs4.2.2.1, h84_ones]; exact hs4.2.2.2.2.2.1)
      (by rw [hs4.2.2.1, h84_ones]; exact h4_dec)

private lemma pow_add_mul_split (a b m n s : ℕ) (h : m + n = s) :
    a * b ^ s = (a * b ^ m) * b ^ n := by
  subst h
  rw [pow_add, mul_assoc]

private lemma pow_mul_split (b m n s : ℕ) (h : m * n = s) : (b ^ m) ^ n = b ^ s := by
  subst h
  rw [← Nat.pow_mul]

private lemma pow_lt_pow_scaled {b₁ b₂ k e₁ e₂ : ℕ}
    (hb : b₁ < b₂) (hk : k ≠ 0) (h1 : b₁ ^ k = e₁) (h2 : b₂ ^ k = e₂) : e₁ < e₂ := by
  subst h1; subst h2
  exact Nat.pow_lt_pow_left hb hk

private lemma two_pow_lt_of_exp {m n : ℕ} (h : m < n) : 2 ^ m < 2 ^ n :=
  Nat.pow_lt_pow_right (by decide : 1 < 2) h

private lemma pow_split_prod (b m n s : ℕ) (h : m + n = s) : b ^ m * b ^ n = b ^ s := by
  subst h
  rw [← Nat.pow_add]

private lemma mul_pow_lt_mul_left_split {b₁ b₂ c k m s n : ℕ}
    (hb₁ : 0 < b₁) (hm : k + m = s) (hc : b₁ ^ k = c) (h : b₁ ^ m < b₂ ^ n) :
    b₁ ^ s < c * b₂ ^ n := by
  subst hm; subst hc
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos hb₁)

private lemma two_pow_lt_two_pow {a b : ℕ} (h : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by decide) h

private lemma lt_sub_of_lt_pow_half {a b d e c : ℕ} (ha : a < 2 ^ d) (hb : b < 2 ^ d)
    (hd : d + 1 ≤ c) (hc : 2 ^ c = e) : a < e - b := by
  have hsum : a + b < 2 ^ (d + 1) := by
    have h2 : 2 ^ d + 2 ^ d = 2 ^ (d + 1) := by rw [← Nat.mul_two, Nat.pow_succ]
    exact lt_of_lt_of_eq (Nat.add_lt_add ha hb) h2
  have hle : 2 ^ (d + 1) ≤ e := hc ▸ Nat.pow_le_pow_right (by decide) hd
  exact Nat.lt_sub_of_add_lt (lt_of_lt_of_le hsum hle)

private lemma nat_nonvac_pow_gap : 3 ^ 1250 < 2 ^ 2000 ∧ 2 ^ 27 < 2 ^ 2000 - 3 ^ 1250 := by
  have h1241 : 3 ^ 1241 < 2 ^ 1971 :=
    pow_lt_pow_scaled (by decide : 3 ^ 17 < 2 ^ 27) (by decide : 73 ≠ 0)
      (pow_mul_split 3 17 73 1241 rfl) (pow_mul_split 2 27 73 1971 rfl)
  have h9 : 3 ^ 9 < 2 ^ 15 := by decide
  have h1250 : 3 ^ 1250 < 2 ^ 1986 :=
    lt_of_eq_of_lt (pow_split_prod 3 1241 9 1250 rfl).symm
      (lt_of_lt_of_eq (Nat.mul_lt_mul'' h1241 h9) (pow_split_prod 2 1971 15 1986 rfl))
  have h27 : 2 ^ 27 < 2 ^ 1986 := two_pow_lt_two_pow (by decide)
  exact ⟨lt_trans h1250 (two_pow_lt_two_pow (by decide)),
    lt_sub_of_lt_pow_half h27 h1250 (by decide : 1986 + 1 ≤ 2000) rfl⟩

private lemma pow_mul_add_eq (x : ℝ) {a b c d e : ℕ} (h : a * b + c = d * e) :
    (x ^ a) ^ b * x ^ c = (x ^ d) ^ e := by
  rw [← pow_mul, ← pow_mul, ← pow_add, h]

private lemma real_pow_add_mul_split (x : ℝ) {a b c k : ℕ} (h : c = a * b) :
    x ^ (c + k) = (x ^ a) ^ b * x ^ k := by
  rw [h, pow_add, pow_mul]

private lemma pow_three_mul_eq (x : ℝ) {a b c d e f g : ℕ} (h : a + b * c + d * e = f * g) :
    (x ^ a * (x ^ b) ^ c) * (x ^ d) ^ e = (x ^ f) ^ g := by
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, h]

private lemma pow_div_lt_helper {x y : ℝ} {n : ℕ} (hx : 0 ≤ x) (hn : n ≠ 0) (h : x < (1 : ℝ) / y) :
    x ^ n < (1 : ℝ) / y ^ n := by
  have h1 := pow_lt_pow_left₀ h hx hn
  rwa [div_pow, one_pow] at h1

private lemma prod_div_eq_inv {a b c : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) (h : a * c = b) :
    a * ((1 : ℝ) / b) = (1 : ℝ) / c := by
  rw [mul_one_div, div_eq_div_iff hb hc, one_mul, h]

private lemma real_ratio_50_lt :
    ((9 : ℝ) / 16) ^ 50 < (1 : ℝ) / (2 : ℝ) ^ 41 := by
  have h3_17 : (3 : ℕ) ^ 17 < 2 ^ 27 := by decide
  have h3_85 : (3 : ℕ) ^ 85 < 2 ^ 135 :=
    pow_lt_pow_scaled h3_17 (by decide : 5 ≠ 0)
      (pow_mul_split 3 17 5 85 rfl) (pow_mul_split 2 27 5 135 rfl)
  have h3_15 : (3 : ℕ) ^ 15 < 2 ^ 24 := by decide
  have h3_100 : (3 : ℕ) ^ 100 < 2 ^ 159 :=
    lt_of_eq_of_lt (pow_split_prod 3 85 15 100 rfl).symm
      (lt_of_lt_of_eq (Nat.mul_lt_mul'' h3_85 h3_15) (pow_split_prod 2 135 24 159 rfl))
  have h9_50N : (9 : ℕ) ^ 50 * 2 ^ 41 < 16 ^ 50 := by
    have h9eq : (9 : ℕ) ^ 50 = 3 ^ 100 :=
      (congrArg (· ^ 50) (by decide : 9 = 3 ^ 2)).trans (pow_mul_split 3 2 50 100 rfl)
    have h16eq : (2 : ℕ) ^ 200 = 16 ^ 50 :=
      (pow_mul_split 2 4 50 200 rfl).symm.trans (congrArg (· ^ 50) (by decide : 2 ^ 4 = 16))
    have h200 : (2 : ℕ) ^ 159 * 2 ^ 41 = 16 ^ 50 :=
      (pow_split_prod 2 159 41 200 rfl).trans h16eq
    exact lt_of_eq_of_lt (congrArg (· * 2 ^ 41) h9eq)
      (lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right h3_100 (Nat.pow_pos (by decide))) h200)
  have hnat : ((9 ^ 50 * 2 ^ 41 : ℕ) : ℝ) < ((16 ^ 50 : ℕ) : ℝ) := Nat.cast_lt.mpr h9_50N
  have hreal : (9 : ℝ) ^ 50 * (2 : ℝ) ^ 41 < (16 : ℝ) ^ 50 := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hnat
  rw [div_pow, div_lt_div_iff₀ (pow_pos (by norm_num) 50) (pow_pos (by norm_num) 41), one_mul]
  exact hreal

private lemma async_nonvac_word_2000 :
    let w := asyncBlocksWord block5Base tail3 (List.replicate 250 false ++ List.replicate 250 true)
    w.length = 2000 ∧ shortcutOnes w = 1250 ∧ 2 ^ 27 < cycleDen w := by
  have h5_len : block5Base.length = 5 := rfl
  have h5_ones : shortcutOnes block5Base = 3 := by decide
  have h3_len : tail3.length = 3 := rfl
  have h3_ones : shortcutOnes tail3 = 2 := by decide
  have hw_len : (asyncBlocksWord block5Base tail3
      (List.replicate 250 false ++ List.replicate 250 true)).length = 2000 := by
    rw [asyncBlocksWord_length, h5_len, h3_len]
    simp only [List.count_append, List.count_replicate]
    decide
  have hw_ones : shortcutOnes (asyncBlocksWord block5Base tail3
      (List.replicate 250 false ++ List.replicate 250 true)) = 1250 := by
    rw [asyncBlocksWord_shortcutOnes, h5_ones, h3_ones]
    simp only [List.count_append, List.count_replicate]
    decide
  have hpow := nat_nonvac_pow_gap
  exact ⟨hw_len, hw_ones, by unfold cycleDen; rw [hw_len, hw_ones]; exact hpow.2⟩

private lemma async_nonvac_density_ge_500 (N : ℕ) (hN : 500 ≤ N) :
    ((cycleExceptions block5Base tail3 N).card : ℝ) / (2 : ℝ) ^ N < (1 : ℝ) / (2 : ℝ) ^ 50 := by
  have hbd := five_three_async_exponential_cycle_decay.1 N
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  have hratio_step : ((500 + k : ℕ) : ℝ) / 500 ≤ ((501 : ℝ) / 500) ^ k := by
    have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ (1 : ℝ) / 500) k
    have h1 : ((500 + k : ℕ) : ℝ) / 500 = 1 + (k : ℝ) * ((1 : ℝ) / 500) := by
      push_cast; ring
    have h2 : (1 : ℝ) + (1 : ℝ) / 500 = (501 : ℝ) / 500 := by norm_num
    rw [h1, ← h2]
    exact hb
  have hpow15 : (((500 + k : ℕ) : ℝ) / 500) ^ 15 ≤ ((16 : ℝ) / 9) ^ k := by
    have h15 : (((500 + k : ℕ) : ℝ) / 500) ^ 15 ≤ (((501 : ℝ) / 500) ^ k) ^ 15 :=
      pow_le_pow_left₀ (by positivity) hratio_step 15
    have hbase : ((501 : ℝ) / 500) ^ 15 ≤ (16 : ℝ) / 9 := by norm_num
    have h2 : (((501 : ℝ) / 500) ^ 15) ^ k ≤ ((16 : ℝ) / 9) ^ k :=
      pow_le_pow_left₀ (by positivity) hbase k
    rw [← pow_mul, mul_comm k 15, pow_mul] at h15
    exact h15.trans h2
  have hmono : ((500 + k : ℕ) : ℝ) * ((5 * (500 + k) : ℕ) : ℝ) ^ 14 * ((9 : ℝ) / 16) ^ k ≤
      ((500 : ℕ) : ℝ) * ((5 * 500 : ℕ) : ℝ) ^ 14 := by
    have hrewrite : ((500 + k : ℕ) : ℝ) * ((5 * (500 + k) : ℕ) : ℝ) ^ 14 * ((9 : ℝ) / 16) ^ k =
        ((500 : ℕ) : ℝ) * ((5 * 500 : ℕ) : ℝ) ^ 14 *
          ((((500 + k : ℕ) : ℝ) / 500) ^ 15 * ((9 : ℝ) / 16) ^ k) := by
      push_cast; ring
    rw [hrewrite]
    have hprod1 : (((500 + k : ℕ) : ℝ) / 500) ^ 15 * ((9 : ℝ) / 16) ^ k ≤ 1 := by
      calc
        (((500 + k : ℕ) : ℝ) / 500) ^ 15 * ((9 : ℝ) / 16) ^ k
            ≤ ((16 : ℝ) / 9) ^ k * ((9 : ℝ) / 16) ^ k :=
          mul_le_mul_of_nonneg_right hpow15 (by positivity)
        _ = (((16 : ℝ) / 9) * ((9 : ℝ) / 16)) ^ k := (mul_pow _ _ k).symm
        _ = 1 := by norm_num
    calc
      ((500 : ℕ) : ℝ) * ((5 * 500 : ℕ) : ℝ) ^ 14 *
          ((((500 + k : ℕ) : ℝ) / 500) ^ 15 * ((9 : ℝ) / 16) ^ k)
          ≤ ((500 : ℕ) : ℝ) * ((5 * 500 : ℕ) : ℝ) ^ 14 * 1 :=
        mul_le_mul_of_nonneg_left hprod1 (by positivity)
      _ = ((500 : ℕ) : ℝ) * ((5 * 500 : ℕ) : ℝ) ^ 14 := mul_one _
  have hpow10 := pow_div_lt_helper (pow_nonneg (by norm_num : (0 : ℝ) ≤ (9 : ℝ) / 16) 50)
    (by decide : 10 ≠ 0) real_ratio_50_lt
  have hsplit := real_pow_add_mul_split ((9 : ℝ) / 16) (a := 50) (b := 10) (c := 500) (k := k) rfl
  rw [hsplit] at hbd
  have hle : (30 * (10 : ℝ) ^ 55 * ((500 + k : ℕ) : ℝ) * ((5 * (500 + k) : ℕ) : ℝ) ^ 14) *
        ((((9 : ℝ) / 16) ^ 50) ^ 10 * ((9 : ℝ) / 16) ^ k) ≤
      (30 * (10 : ℝ) ^ 55 * ((500 : ℕ) : ℝ) * ((5 * 500 : ℕ) : ℝ) ^ 14) *
        (((9 : ℝ) / 16) ^ 50) ^ 10 := by
    have hrearr1 :
        (30 * (10 : ℝ) ^ 55 * ((500 + k : ℕ) : ℝ) * ((5 * (500 + k) : ℕ) : ℝ) ^ 14) *
          ((((9 : ℝ) / 16) ^ 50) ^ 10 * ((9 : ℝ) / 16) ^ k) =
        (30 * (10 : ℝ) ^ 55 * (((9 : ℝ) / 16) ^ 50) ^ 10) *
          (((500 + k : ℕ) : ℝ) * ((5 * (500 + k) : ℕ) : ℝ) ^ 14 * ((9 : ℝ) / 16) ^ k) := by ring
    have hrearr2 :
        (30 * (10 : ℝ) ^ 55 * ((500 : ℕ) : ℝ) * ((5 * 500 : ℕ) : ℝ) ^ 14) *
          (((9 : ℝ) / 16) ^ 50) ^ 10 =
        (30 * (10 : ℝ) ^ 55 * (((9 : ℝ) / 16) ^ 50) ^ 10) *
          (((500 : ℕ) : ℝ) * ((5 * 500 : ℕ) : ℝ) ^ 14) := by ring
    rw [hrearr1, hrearr2]
    exact mul_le_mul_of_nonneg_left hmono
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) 55))
        (pow_nonneg (pow_nonneg (by norm_num) 50) 10))
  have hpref : 30 * (10 : ℝ) ^ 55 * ((500 : ℕ) : ℝ) * ((5 * 500 : ℕ) : ℝ) ^ 14 <
      ((2 : ℝ) ^ 18) ^ 20 := by
    have h10_11 : (10 : ℝ) ^ 11 < (2 : ℝ) ^ 37 := by norm_num
    have h10_55 : (10 : ℝ) ^ 55 < ((2 : ℝ) ^ 37) ^ 5 := by
      rw [show (55 : ℕ) = 11 * 5 by decide, pow_mul]
      exact pow_lt_pow_left₀ h10_11 (by positivity) (by decide)
    have h15000 : 30 * ((500 : ℕ) : ℝ) < (2 : ℝ) ^ 14 := by norm_num
    have h2500_2 : ((5 * 500 : ℕ) : ℝ) ^ 2 < (2 : ℝ) ^ 23 := by norm_num
    have h2500_14 : ((5 * 500 : ℕ) : ℝ) ^ 14 < ((2 : ℝ) ^ 23) ^ 7 := by
      rw [show (14 : ℕ) = 2 * 7 by decide, pow_mul]
      exact pow_lt_pow_left₀ h2500_2 (by positivity) (by decide)
    have h1 : 30 * (10 : ℝ) ^ 55 * ((500 : ℕ) : ℝ) < (2 : ℝ) ^ 14 * ((2 : ℝ) ^ 37) ^ 5 := by
      calc
        30 * (10 : ℝ) ^ 55 * ((500 : ℕ) : ℝ) = (30 * ((500 : ℕ) : ℝ)) * (10 : ℝ) ^ 55 := by ring
        _ < (2 : ℝ) ^ 14 * ((2 : ℝ) ^ 37) ^ 5 :=
          mul_lt_mul' h15000.le h10_55 (by positivity) (by positivity)
    have h2 := mul_lt_mul' h1.le h2500_14 (by positivity) (by positivity)
    exact lt_of_lt_of_eq h2 (pow_three_mul_eq (2 : ℝ) (by decide : 14 + 37 * 5 + 23 * 7 = 18 * 20))
  have hprod := mul_lt_mul' hpref.le hpow10
    (pow_nonneg (pow_nonneg (by norm_num) 50) 10) (pow_pos (pow_pos (by norm_num) 18) 20)
  have hrhs := prod_div_eq_inv
    (ne_of_gt (pow_pos (pow_pos (by norm_num : (0 : ℝ) < 2) 41) 10))
    (ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 2) 50))
    (pow_mul_add_eq (2 : ℝ) (by decide : 18 * 20 + 50 = 41 * 10))
  exact lt_of_le_of_lt (hbd.trans hle) (lt_of_lt_of_eq hprod hrhs)

/-- **Explicit `> 2^27` Non-Vacuity & Tail Sub-`2^(-50)` Density Witness (`∀ N ≥ 500` on `{11010, 110}^N`):**
verifies that the balanced `N = 500` slice (`n₀ = 250, n₁ = 250`, `S = 2000, A = 1250`) satisfies
`2^27 < 2^2000 - 3^1250`, and that `card (cycleExceptions block5Base tail3 N) / 2^N < 2^(-50)` for all `N ≥ 500`. -/
theorem async_positive_entropy_nonvacuity_witness :
    (let w := asyncBlocksWord block5Base tail3 (List.replicate 250 false ++ List.replicate 250 true)
     w.length = 2000 ∧ shortcutOnes w = 1250 ∧ 2 ^ 27 < cycleDen w) ∧
    (∀ N : ℕ, 500 ≤ N →
      ((cycleExceptions block5Base tail3 N).card : ℝ) / (2 : ℝ) ^ N < (1 : ℝ) / (2 : ℝ) ^ 50) :=
  ⟨async_nonvac_word_2000, async_nonvac_density_ge_500⟩

end CollatzAnalytic.AsyncPositiveEntropyDensity
