/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AsyncSmoothDetFloor
import CollatzAnalytic.ParameterizedDiophantineTower
import CollatzAnalytic.CycleWordFoundations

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
open CollatzAnalytic.CycleWordFoundations

/-! ## 1. Fixed-Count Definitions & Strict Mod-`2` Injectivity of `asyncSelPoly` -/

/-- Number of `false` entries in `f : Fin N → Bool`. -/
def countFalse {N : ℕ} (f : Fin N → Bool) : ℕ := (List.ofFn f).count false

/-- Number of `true` entries in `f : Fin N → Bool`. -/
def countTrue {N : ℕ} (f : Fin N → Bool) : ℕ := (List.ofFn f).count true

/-- Fixed-count slice of selectors `f : Fin (n₀ + n₁) → Bool` with `n₀` `false`s and `n₁` `true`s. -/
def sliceFunSet (n₀ n₁ : ℕ) : Finset (Fin (n₀ + n₁) → Bool) :=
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

lemma count_false_add_count_true (s : List Bool) :
    s.count false + s.count true = s.length := by
  induction s with
  | nil => simp
  | cons b bs ih =>
    cases b <;> simp only [List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true),
      List.count_cons_of_ne (by decide : true ≠ false), List.length_cons] <;> omega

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


end CollatzAnalytic.AsyncPositiveEntropyDensity
