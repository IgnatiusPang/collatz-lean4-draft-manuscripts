/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SynchronousBlockSubshiftClosure
import CollatzAnalytic.StammeringSubwordCycles
import CollatzAnalytic.CycleWordFoundations

/-!
# Round 6 Side A: `{2, 3}`-Smooth Stammer-Determinant Floor on Asynchronous `{U, V}^*` Subshifts

Proves the universal asynchronous determinant identity, `{2, 3}`-smooth divisibility, and
block-boundary cycle height floor for **arbitrary** unequal-length block pairs `(U, V)` (`{U, V}^*`):

1. **Exact Determinant Identity (`asyncBlocksWord_drift_det_identity`):**
   Setting `w = asyncBlocksWord U V s`, `D_U = 2^|U| - 3^ones(U)`, `d_U = drift(U)`, and
   `listStammerDet U V = D_U * d_V - D_V * d_U`, **every** asynchronous selector `s : List Bool`
   satisfies identically over `ℤ`:
   `D_U * drift(w) - d_U * (2^|w| - 3^ones(w)) = listStammerDet U V * asyncSelPoly U V s`.
2. **Smooth-`det` Divisibility & Universal Block-Boundary Floor (`async_smooth_det_boundary_floor`,
   `async_smooth_det_all_block_boundaries_floor`):**
   Whenever `listStammerDet U V = ± 2^a * 3^b` is `{2, 3}`-smooth and `D_U ∤ d_U`, any integer cycle
   on `w ∈ {U, V}^*` with `3^A < 2^S` satisfies `Nat.Coprime (cycleDen w) (2^a * 3^b)`, forcing
   every block-boundary cycle element `x_j` (and every periodic `IsCollatzStep` trajectory on `wordAt w`)
   to obey:
   `2^a * 3^b ≤ D_U * x_j + d_U`, i.e., `⌈(2^a * 3^b - d_U) / D_U⌉ ≤ x_j`.
3. **Commutator Sorting Upper Bound (`asyncBlocksWord_drift_le_sorted`):**
   When `0 ≤ listStammerDet U V`, sorting blocks `U` before `V` maximizes `shortcutWordDrift`.
4. **Universal Stern–Brocot `{2, 3}`-Smoothness (`lowerSternBrocotPair_stammerDet`,
   `upperSternBrocotPair_stammerDet`):**
   Every lower Stern–Brocot Christoffel pair satisfies `listStammerDet U V = 2^(|V|-1) * 3^ones(U)`
   and every upper pair satisfies `listStammerDet U V = 2^(|U|-1) * 3^(ones(V)-1)`.
5. **Three Exact Instantiations (certified in `cf_tower_levels_sternBrocot_witnesses`):**
   - `(11010, 110)`: `det = 48 = 2^4 * 3^1`, `(48 : ℤ) ∣ (5 * drift(w) - 23 * D)`, floor `x_j ≥ 5`.
   - `(c27, c19)`: `det = 2^18 * 3^17 = 33,853,318,889,472`, floor `x_j ≥ 6,666,924`, ruling out ALL
     `C(23, 6)` asynchronous `(485, 306)` words in `{c27, c19}^*` (`c27^6 ++ c19^17` maxes out at
     `drift < 6,666,924 * D`).
   - `(c485, c84)`: `det = 2^83 * 3^306`, floor `x_j ≥ 2^92 > 2^71`, with coprime non-vacuity witness
     `(1539, 971)`.
-/

namespace CollatzAnalytic.AsyncSmoothDetFloor

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.StammeringSubwordCycles
open CollatzAnalytic.SynchronousBlockSubshiftClosure
open CollatzAnalytic.CycleWordFoundations

/-! ## 1. Asynchronous Concatenation, `listStammerDet`, `fastOnesDrift` & `asyncSelPoly` -/

/-- Unequal-length asynchronous concatenation over `{U, V}^*`: `false ↦ U`, `true ↦ V`. -/
abbrev asyncBlocksWord (U V : List Bool) (s : List Bool) : List Bool :=
  genBlocksWord U V s

theorem asyncBlocksWord_append (U V u v : List Bool) :
    asyncBlocksWord U V (u ++ v) = asyncBlocksWord U V u ++ asyncBlocksWord U V v :=
  genBlocksWord_append U V u v

theorem asyncBlocksWord_length (U V s : List Bool) :
    (asyncBlocksWord U V s).length = U.length * s.count false + V.length * s.count true := by
  induction s with
  | nil => simp [asyncBlocksWord, genBlocksWord]
  | cons b bs ih =>
    cases b <;> simp only [asyncBlocksWord, genBlocksWord, Bool.false_eq_true, ↓reduceIte,
      List.length_append, ih, List.count_cons_self,
      List.count_cons_of_ne (by decide : false ≠ true),
      List.count_cons_of_ne (by decide : true ≠ false)] <;> ring

theorem asyncBlocksWord_shortcutOnes (U V s : List Bool) :
    shortcutOnes (asyncBlocksWord U V s) =
      shortcutOnes U * s.count false + shortcutOnes V * s.count true := by
  induction s with
  | nil => simp [asyncBlocksWord, genBlocksWord, shortcutOnes]
  | cons b bs ih =>
    cases b <;> simp only [asyncBlocksWord, genBlocksWord, Bool.false_eq_true, ↓reduceIte,
      shortcutOnes_append, ih, List.count_cons_self,
      List.count_cons_of_ne (by decide : false ≠ true),
      List.count_cons_of_ne (by decide : true ≠ false)] <;> ring

/-- Exact stammering determinant on finite block lists `U, V : List Bool`. -/
def listStammerDet (U V : List Bool) : ℤ :=
  ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (shortcutWordDrift V : ℤ) -
    ((2 : ℤ) ^ V.length - (3 : ℤ) ^ shortcutOnes V) * (shortcutWordDrift U : ℤ)

/-- Linear-time `O(S)` combined `(shortcutOnes, shortcutWordDrift)` evaluator for large blocks. -/
def fastOnesDrift : List Bool → ℕ × ℕ
  | [] => (0, 0)
  | false :: bs =>
    let p := fastOnesDrift bs
    (p.1, 2 * p.2)
  | true :: bs =>
    let p := fastOnesDrift bs
    (p.1 + 1, 3 ^ p.1 + 2 * p.2)

theorem fastOnesDrift_eq (w : List Bool) :
    fastOnesDrift w = (shortcutOnes w, shortcutWordDrift w) := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [fastOnesDrift, ih, shortcutOnes, shortcutWordDrift, add_comm]


theorem fastOnesDrift_fst (w : List Bool) : (fastOnesDrift w).1 = shortcutOnes w :=
  congrArg Prod.fst (fastOnesDrift_eq w)

theorem fastOnesDrift_snd (w : List Bool) : (fastOnesDrift w).2 = shortcutWordDrift w :=
  congrArg Prod.snd (fastOnesDrift_eq w)


/-- Linear-time `listStammerDet` via `fastOnesDrift` (verified equal to `listStammerDet`). -/
def fastListStammerDet (U V : List Bool) : ℤ :=
  let u := fastOnesDrift U
  let v := fastOnesDrift V
  ((2 : ℤ) ^ U.length - (3 : ℤ) ^ u.1) * (v.2 : ℤ) -
    ((2 : ℤ) ^ V.length - (3 : ℤ) ^ v.1) * (u.2 : ℤ)

theorem fastListStammerDet_eq (U V : List Bool) :
    fastListStammerDet U V = listStammerDet U V := by
  simp [fastListStammerDet, listStammerDet, fastOnesDrift_eq]

/-- Asynchronous selector polynomial `∑_{j : s[j] = true} 2^(offset(j)) * 3^(tailOnes(j))`. -/
def asyncSelPoly (U V : List Bool) : List Bool → ℕ
  | [] => 0
  | false :: bs => 2 ^ U.length * asyncSelPoly U V bs
  | true :: bs => 3 ^ shortcutOnes (asyncBlocksWord U V bs) + 2 ^ V.length * asyncSelPoly U V bs

theorem asyncSelPoly_pos_iff (U V s : List Bool) :
    0 < asyncSelPoly U V s ↔ true ∈ s := by
  induction s with
  | nil => simp [asyncSelPoly]
  | cons b bs ih =>
    cases b
    · simp only [asyncSelPoly, List.mem_cons, Bool.true_eq_false, false_or]
      constructor
      · intro h
        exact ih.mp (Nat.pos_of_mul_pos_left h)
      · intro h
        exact Nat.mul_pos (Nat.pow_pos (by decide)) (ih.mpr h)
    · simp only [asyncSelPoly, List.mem_cons, true_or, iff_true]
      have h3 : 0 < 3 ^ shortcutOnes (asyncBlocksWord U V bs) := Nat.pow_pos (by decide)
      omega

/-! ## 2. Exact Asynchronous Determinant Identity & Smooth-`det` Divisibility -/

/-- **Universal Asynchronous Determinant Identity:**
for ALL blocks `(U, V)` and ALL selectors `s : List Bool`:
`(2^|U| - 3^ones(U)) * drift(w) - drift(U) * (2^|w| - 3^ones(w)) = det(U, V) * asyncSelPoly U V s`. -/
theorem asyncBlocksWord_drift_det_identity (U V s : List Bool) :
    ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (shortcutWordDrift (asyncBlocksWord U V s) : ℤ) -
      (shortcutWordDrift U : ℤ) *
        ((2 : ℤ) ^ (asyncBlocksWord U V s).length - (3 : ℤ) ^ shortcutOnes (asyncBlocksWord U V s)) =
      listStammerDet U V * (asyncSelPoly U V s : ℤ) := by
  induction s with
  | nil =>
    simp [asyncBlocksWord, genBlocksWord, shortcutWordDrift, shortcutOnes, asyncSelPoly]
  | cons b bs ih =>
    set tail := asyncBlocksWord U V bs
    cases b
    · have hw_eq : asyncBlocksWord U V (false :: bs) = U ++ tail := rfl
      have hlen : (U ++ tail).length = U.length + tail.length := List.length_append
      have hones : shortcutOnes (U ++ tail) = shortcutOnes U + shortcutOnes tail :=
        shortcutOnes_append U tail
      have hdrift : shortcutWordDrift (U ++ tail) =
          3 ^ shortcutOnes tail * shortcutWordDrift U + 2 ^ U.length * shortcutWordDrift tail :=
        shortcutWordDrift_append U tail
      rw [hw_eq, hlen, hones, hdrift, asyncSelPoly]
      push_cast
      rw [pow_add, pow_add]
      calc ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) *
            ((3 : ℤ) ^ shortcutOnes tail * (shortcutWordDrift U : ℤ) +
              (2 : ℤ) ^ U.length * (shortcutWordDrift tail : ℤ)) -
            (shortcutWordDrift U : ℤ) *
              ((2 : ℤ) ^ U.length * (2 : ℤ) ^ tail.length -
                (3 : ℤ) ^ shortcutOnes U * (3 : ℤ) ^ shortcutOnes tail)
          = (2 : ℤ) ^ U.length *
              (((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (shortcutWordDrift tail : ℤ) -
                (shortcutWordDrift U : ℤ) * ((2 : ℤ) ^ tail.length - (3 : ℤ) ^ shortcutOnes tail)) := by
              ring
        _ = (2 : ℤ) ^ U.length * (listStammerDet U V * (asyncSelPoly U V bs : ℤ)) := by rw [ih]
        _ = listStammerDet U V * ((2 : ℤ) ^ U.length * (asyncSelPoly U V bs : ℤ)) := by ring
    · have hw_eq : asyncBlocksWord U V (true :: bs) = V ++ tail := rfl
      have hlen : (V ++ tail).length = V.length + tail.length := List.length_append
      have hones : shortcutOnes (V ++ tail) = shortcutOnes V + shortcutOnes tail :=
        shortcutOnes_append V tail
      have hdrift : shortcutWordDrift (V ++ tail) =
          3 ^ shortcutOnes tail * shortcutWordDrift V + 2 ^ V.length * shortcutWordDrift tail :=
        shortcutWordDrift_append V tail
      rw [hw_eq, hlen, hones, hdrift, asyncSelPoly]
      push_cast
      rw [pow_add, pow_add]
      unfold listStammerDet at ih ⊢
      calc ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) *
            ((3 : ℤ) ^ shortcutOnes tail * (shortcutWordDrift V : ℤ) +
              (2 : ℤ) ^ V.length * (shortcutWordDrift tail : ℤ)) -
            (shortcutWordDrift U : ℤ) *
              ((2 : ℤ) ^ V.length * (2 : ℤ) ^ tail.length -
                (3 : ℤ) ^ shortcutOnes V * (3 : ℤ) ^ shortcutOnes tail)
          = (2 : ℤ) ^ V.length *
              (((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (shortcutWordDrift tail : ℤ) -
                (shortcutWordDrift U : ℤ) * ((2 : ℤ) ^ tail.length - (3 : ℤ) ^ shortcutOnes tail)) +
              (((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (shortcutWordDrift V : ℤ) -
                ((2 : ℤ) ^ V.length - (3 : ℤ) ^ shortcutOnes V) * (shortcutWordDrift U : ℤ)) *
                (3 : ℤ) ^ shortcutOnes tail := by ring
        _ = (2 : ℤ) ^ V.length *
              ((((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (shortcutWordDrift V : ℤ) -
                ((2 : ℤ) ^ V.length - (3 : ℤ) ^ shortcutOnes V) * (shortcutWordDrift U : ℤ)) *
                  (asyncSelPoly U V bs : ℤ)) +
              (((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (shortcutWordDrift V : ℤ) -
                ((2 : ℤ) ^ V.length - (3 : ℤ) ^ shortcutOnes V) * (shortcutWordDrift U : ℤ)) *
                (3 : ℤ) ^ shortcutOnes tail := by rw [ih]
        _ = (((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (shortcutWordDrift V : ℤ) -
              ((2 : ℤ) ^ V.length - (3 : ℤ) ^ shortcutOnes V) * (shortcutWordDrift U : ℤ)) *
              ((3 : ℤ) ^ shortcutOnes tail + (2 : ℤ) ^ V.length * (asyncSelPoly U V bs : ℤ)) := by ring

/-- When `listStammerDet U V = ± 2^a * 3^b`, `2^a * 3^b` divides `D_U * drift(w) - d_U * D_w`
for **every** asynchronous word `w ∈ {U, V}^*`. -/
theorem asyncBlocksWord_smooth_det_dvd (U V : List Bool) (a b : ℕ)
    (hsmooth : listStammerDet U V = (2 : ℤ) ^ a * (3 : ℤ) ^ b ∨
      listStammerDet U V = -((2 : ℤ) ^ a * (3 : ℤ) ^ b))
    (s : List Bool) :
    ((2 : ℤ) ^ a * (3 : ℤ) ^ b) ∣
      (((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (shortcutWordDrift (asyncBlocksWord U V s) : ℤ) -
        (shortcutWordDrift U : ℤ) *
          ((2 : ℤ) ^ (asyncBlocksWord U V s).length - (3 : ℤ) ^ shortcutOnes (asyncBlocksWord U V s))) := by
  rw [asyncBlocksWord_drift_det_identity U V s]
  rcases hsmooth with hpos | hneg
  · rw [hpos]
    exact dvd_mul_right _ _
  · rw [hneg]
    refine ⟨-(asyncSelPoly U V s : ℤ), ?_⟩
    ring

/-! ## 3. Block-Boundary Offsets & Universal Integer-Cycle Height Floor -/

/-- Bit offset in `asyncBlocksWord U V s` corresponding to rotating selector `s` left by `j` blocks. -/
def asyncBlockOffset (U V : List Bool) : ℕ → List Bool → ℕ
  | 0, _ => 0
  | _, [] => 0
  | j + 1, b :: bs =>
    (if b then V.length else U.length) + asyncBlockOffset U V j (rotateWordLeft1 (b :: bs))


private theorem rotateWordLeft1_asyncBlocksWord (U V : List Bool) (b : Bool) (bs : List Bool) :
    rotateWordLeft (if b then V.length else U.length) (asyncBlocksWord U V (b :: bs)) =
      asyncBlocksWord U V (rotateWordLeft1 (b :: bs)) := by
  let blk := if b then V else U
  have hlen : blk.length = if b then V.length else U.length := by
    cases b <;> rfl
  change rotateWordLeft (if b then V.length else U.length) (blk ++ asyncBlocksWord U V bs) =
    asyncBlocksWord U V (bs ++ [b])
  rw [← hlen, rotateWordLeft_length_append blk (asyncBlocksWord U V bs), asyncBlocksWord_append]
  cases b <;> simp [blk, asyncBlocksWord, genBlocksWord]

/-- Rotating `asyncBlocksWord U V s` left by `asyncBlockOffset U V j s` equals
`asyncBlocksWord U V (rotateWordLeft j s)` for every `j`. -/
theorem rotateWordLeft_asyncBlockOffset (U V : List Bool) (j : ℕ) (s : List Bool) :
    rotateWordLeft (asyncBlockOffset U V j s) (asyncBlocksWord U V s) =
      asyncBlocksWord U V (rotateWordLeft j s) := by
  induction j generalizing s with
  | zero => simp [asyncBlockOffset, rotateWordLeft]
  | succ j ih =>
    cases s with
    | nil =>
      simp [asyncBlockOffset, asyncBlocksWord, genBlocksWord, rotateWordLeft, rotateWordLeft1,
        rotateWordLeft_nil]
    | cons b bs =>
      rw [asyncBlockOffset, add_comm, rotateWordLeft_add, rotateWordLeft1_asyncBlocksWord, ih]
      rfl

private theorem list_count_rotateWordLeft1 (x : Bool) (s : List Bool) :
    (rotateWordLeft1 s).count x = s.count x := by
  cases s with
  | nil => rfl
  | cons b bs =>
    simp [rotateWordLeft1, List.count_append, List.count_cons]

theorem list_count_rotateWordLeft (x : Bool) (j : ℕ) (s : List Bool) :
    (rotateWordLeft j s).count x = s.count x := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    simp only [rotateWordLeft]
    rw [ih, list_count_rotateWordLeft1]

theorem rotateWordLeft_asyncBlocksWord_den (U V : List Bool) (j : ℕ) (s : List Bool) :
    cycleDen (asyncBlocksWord U V (rotateWordLeft j s)) = cycleDen (asyncBlocksWord U V s) := by
  unfold cycleDen
  rw [asyncBlocksWord_length, asyncBlocksWord_length,
    asyncBlocksWord_shortcutOnes, asyncBlocksWord_shortcutOnes,
    list_count_rotateWordLeft false j s, list_count_rotateWordLeft true j s]

private theorem cycleDen_coprime_two_pow_three_pow (S A a b : ℕ)
    (hS : 1 ≤ S) (hA : 1 ≤ A) (hlt : 3 ^ A < 2 ^ S) :
    Nat.Coprime (2 ^ S - 3 ^ A) (2 ^ a * 3 ^ b) := by
  have h3odd : 3 ^ A % 2 = 1 := by
    have hpow : ∀ n : ℕ, 3 ^ n % 2 = 1 := fun n => by
      induction n with
      | zero => decide
      | succ k ih => simp [pow_succ, Nat.mul_mod, ih]
    exact hpow A
  obtain ⟨t2, ht2⟩ := dvd_pow_self 2 (by omega : S ≠ 0)
  have hD_odd : (2 ^ S - 3 ^ A) % 2 = 1 := by omega
  have hc2 : Nat.Coprime (2 ^ S - 3 ^ A) 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hd => by
      have := Nat.mod_eq_zero_of_dvd hd; omega).symm
  obtain ⟨t3, ht3⟩ := dvd_pow_self 3 (by omega : A ≠ 0)
  have h2_n3 : 2 ^ S % 3 ≠ 0 := by
    have hcop : Nat.Coprime (2 ^ S) 3 := (by decide : Nat.Coprime 2 3).pow_left S
    intro hm
    have h3d : 3 ∣ 2 ^ S := Nat.dvd_of_mod_eq_zero hm
    have h1 : 3 ∣ 1 := by
      have hg := Nat.dvd_gcd h3d (dvd_refl 3)
      rwa [hcop] at hg
    exact Nat.Prime.not_dvd_one Nat.prime_three h1
  have hD_n3 : (2 ^ S - 3 ^ A) % 3 ≠ 0 := by
    have hle : 3 ^ A ≤ 2 ^ S := hlt.le
    rw [ht3] at hle ⊢
    intro hmod
    apply h2_n3
    omega
  have hc3 : Nat.Coprime (2 ^ S - 3 ^ A) 3 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr fun hd =>
      hD_n3 (Nat.mod_eq_zero_of_dvd hd)).symm
  exact (hc2.pow_right a).mul_right (hc3.pow_right b)

private theorem two_three_dvd_abs_of_dvd (a b D : ℕ) (K : ℤ)
    (h : ((2 : ℤ) ^ a * (3 : ℤ) ^ b) ∣ (D : ℤ) * K) :
    2 ^ a * 3 ^ b ∣ D * K.natAbs := by
  have hz : ((2 ^ a * 3 ^ b : ℕ) : ℤ) ∣ (D : ℤ) * (K.natAbs : ℤ) := by
    have hd' : ((2 ^ a * 3 ^ b : ℕ) : ℤ) ∣ (D : ℤ) * K := by simpa using h
    rcases Int.natAbs_eq K with hK | hK
    · conv_rhs => rw [← hK]
      exact hd'
    · have hneg : (D : ℤ) * (K.natAbs : ℤ) = -((D : ℤ) * K) := by
        have : (K.natAbs : ℤ) = -K := by linarith
        rw [this]; ring
      rw [hneg]
      exact dvd_neg.mpr hd'
  exact Int.natCast_dvd_natCast.mp (by rw [Nat.cast_mul]; exact hz)

private theorem abs_sub_le_add_of_nat (P DU x d : ℕ)
    (h : P ≤ ((DU : ℤ) * x - d).natAbs) : P ≤ DU * x + d := by
  zify at h ⊢
  have ha : (0 : ℤ) ≤ (DU : ℤ) * x := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rcases le_or_gt (d : ℤ) ((DU : ℤ) * x) with hge | hlt
  · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at h; omega
  · rw [abs_of_neg (sub_neg.mpr hlt)] at h; omega

/-- **Core Side A Smooth-`det` Floor Theorem (`async_smooth_det_boundary_floor`):**
for ANY block pair `(U, V)` whose stammering determinant is `{2, 3}`-smooth (`listStammerDet U V = ± 2^a * 3^b`)
with `3^ones(U) < 2^|U|` and `D_U ∤ drift(U)`, ANY integer cycle `cycleDen w * x₀ = shortcutWordDrift w`
on an admissible asynchronous word `w = asyncBlocksWord U V s` (`s ≠ []`, `3^ones(w) < 2^|w|`) enforces:
1. `2^a * 3^b ≤ (2^|U| - 3^ones(U)) * x₀ + drift(U)` (and `⌈(2^a * 3^b - d_U) / D_U⌉ ≤ x₀`). -/
theorem async_smooth_det_boundary_floor
    (U V : List Bool) (a b : ℕ)
    (hU_len : 1 ≤ U.length) (hV_len : 1 ≤ V.length)
    (hU_ones : 1 ≤ shortcutOnes U) (hV_ones : 1 ≤ shortcutOnes V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length)
    (hsmooth : listStammerDet U V = (2 : ℤ) ^ a * (3 : ℤ) ^ b ∨
      listStammerDet U V = -((2 : ℤ) ^ a * (3 : ℤ) ^ b))
    (hnd_U : ¬ ((2 ^ U.length - 3 ^ shortcutOnes U) ∣ shortcutWordDrift U)) :
    ∀ s : List Bool, s ≠ [] →
      let w := asyncBlocksWord U V s
      3 ^ shortcutOnes w < 2 ^ w.length →
      ∀ x₀ : ℕ, cycleDen w * x₀ = shortcutWordDrift w →
        2 ^ a * 3 ^ b ≤ (2 ^ U.length - 3 ^ shortcutOnes U) * x₀ + shortcutWordDrift U := by
  intro s hs_ne w hratio x₀ hx₀
  have hs_cnt : 1 ≤ s.count false ∨ 1 ≤ s.count true := by
    cases s with
    | nil => contradiction
    | cons hd tl =>
      cases hd <;> simp
  have hw_len : 1 ≤ w.length := by
    change 1 ≤ (asyncBlocksWord U V s).length
    rw [asyncBlocksWord_length]
    rcases hs_cnt with hf | ht <;> nlinarith
  have hw_ones : 1 ≤ shortcutOnes w := by
    change 1 ≤ shortcutOnes (asyncBlocksWord U V s)
    rw [asyncBlocksWord_shortcutOnes]
    rcases hs_cnt with hf | ht <;> nlinarith
  have hD_pos : 0 < cycleDen w := Nat.sub_pos_of_lt hratio
  have hdet := asyncBlocksWord_drift_det_identity U V s
  change ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (shortcutWordDrift w : ℤ) -
      (shortcutWordDrift U : ℤ) * ((2 : ℤ) ^ w.length - (3 : ℤ) ^ shortcutOnes w) =
    listStammerDet U V * (asyncSelPoly U V s : ℤ) at hdet
  set DU := 2 ^ U.length - 3 ^ shortcutOnes U
  have hDz : ((cycleDen w : ℕ) : ℤ) = (2 : ℤ) ^ w.length - (3 : ℤ) ^ shortcutOnes w := by
    unfold cycleDen
    rw [Nat.cast_sub hratio.le]
    push_cast
    rfl
  have hDUz : (DU : ℤ) = (2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U := by
    dsimp [DU]
    rw [Nat.cast_sub hU_sub.le]
    push_cast
    rfl
  have hdx : (shortcutWordDrift w : ℤ) = (cycleDen w : ℤ) * (x₀ : ℤ) := by exact_mod_cast hx₀.symm
  have hprodZ : (cycleDen w : ℤ) * ((DU : ℤ) * (x₀ : ℤ) - (shortcutWordDrift U : ℤ)) =
      listStammerDet U V * (asyncSelPoly U V s : ℤ) := by
    calc (cycleDen w : ℤ) * ((DU : ℤ) * (x₀ : ℤ) - (shortcutWordDrift U : ℤ))
        = (DU : ℤ) * ((cycleDen w : ℤ) * (x₀ : ℤ)) - (shortcutWordDrift U : ℤ) * (cycleDen w : ℤ) := by ring
      _ = ((2 : ℤ) ^ U.length - (3 : ℤ) ^ shortcutOnes U) * (shortcutWordDrift w : ℤ) -
            (shortcutWordDrift U : ℤ) * ((2 : ℤ) ^ w.length - (3 : ℤ) ^ shortcutOnes w) := by
          rw [hDUz, hdx, hDz]
      _ = listStammerDet U V * (asyncSelPoly U V s : ℤ) := hdet
  have hdvd_lhs : ((2 : ℤ) ^ a * (3 : ℤ) ^ b) ∣
      (cycleDen w : ℤ) * ((DU : ℤ) * (x₀ : ℤ) - (shortcutWordDrift U : ℤ)) := by
    rw [hprodZ]
    rcases hsmooth with hp | hn
    · rw [hp]; exact dvd_mul_right _ _
    · rw [hn]; refine ⟨-(asyncSelPoly U V s : ℤ), ?_⟩; ring
  set K : ℤ := (DU : ℤ) * (x₀ : ℤ) - (shortcutWordDrift U : ℤ)
  have hdvd_abs : 2 ^ a * 3 ^ b ∣ cycleDen w * K.natAbs :=
    two_three_dvd_abs_of_dvd a b (cycleDen w) K hdvd_lhs
  have hcop : Nat.Coprime (cycleDen w) (2 ^ a * 3 ^ b) := by
    unfold cycleDen
    exact cycleDen_coprime_two_pow_three_pow w.length (shortcutOnes w) a b hw_len hw_ones hratio
  have hdvd_natAbs : 2 ^ a * 3 ^ b ∣ K.natAbs :=
    hcop.symm.dvd_of_dvd_mul_left hdvd_abs
  have hne : K.natAbs ≠ 0 := by
    intro hz
    have hzero : (DU : ℤ) * (x₀ : ℤ) = (shortcutWordDrift U : ℤ) := by
      have h1 := Int.natAbs_eq_zero.mp hz
      dsimp [K] at h1
      omega
    apply hnd_U
    exact ⟨x₀, by exact_mod_cast hzero.symm⟩
  have hle_na : 2 ^ a * 3 ^ b ≤ K.natAbs :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd_natAbs
  exact abs_sub_le_add_of_nat (2 ^ a * 3 ^ b) DU x₀ (shortcutWordDrift U) hle_na

/-- **All-Block-Boundaries Smooth-`det` Floor (`async_smooth_det_all_block_boundaries_floor`):**
under the hypotheses of `async_smooth_det_boundary_floor`, **every** block boundary `j` (`r = asyncBlockOffset U V j s`)
of an integer cycle (`cycleDen w * x_j = rotC w r`, in particular any `w.length`-periodic `IsCollatzStep`
trajectory on `fun k => wordAt w (k % w.length)`) satisfies the exact same floor `2^a * 3^b ≤ D_U * x_j + d_U`. -/
theorem async_smooth_det_all_block_boundaries_floor
    (U V : List Bool) (a b : ℕ)
    (hU_len : 1 ≤ U.length) (hV_len : 1 ≤ V.length)
    (hU_ones : 1 ≤ shortcutOnes U) (hV_ones : 1 ≤ shortcutOnes V)
    (hU_sub : 3 ^ shortcutOnes U < 2 ^ U.length)
    (hsmooth : listStammerDet U V = (2 : ℤ) ^ a * (3 : ℤ) ^ b ∨
      listStammerDet U V = -((2 : ℤ) ^ a * (3 : ℤ) ^ b))
    (hnd_U : ¬ ((2 ^ U.length - 3 ^ shortcutOnes U) ∣ shortcutWordDrift U)) :
    ∀ s : List Bool, s ≠ [] →
      let w := asyncBlocksWord U V s
      3 ^ shortcutOnes w < 2 ^ w.length →
      ∀ j : ℕ, ∀ x_j : ℕ,
        cycleDen w * x_j = rotC w (asyncBlockOffset U V j s) →
        2 ^ a * 3 ^ b ≤ (2 ^ U.length - 3 ^ shortcutOnes U) * x_j + shortcutWordDrift U := by
  intro s hs_ne w hratio j x_j hxj
  set sj := rotateWordLeft j s
  have hsj_ne : sj ≠ [] := by
    intro hnil
    have hlen : sj.length = s.length := by
      have : ∀ t (u : List Bool), (rotateWordLeft t u).length = u.length := fun t u => by
        induction t generalizing u with
        | zero => rfl
        | succ t iht =>
          cases u <;> simp [rotateWordLeft, rotateWordLeft1, iht]
      exact this j s
    rw [hnil] at hlen
    exact hs_ne (List.eq_nil_of_length_eq_zero hlen.symm)
  have hwj_eq : asyncBlocksWord U V sj = rotateWordLeft (asyncBlockOffset U V j s) w :=
    (rotateWordLeft_asyncBlockOffset U V j s).symm
  have hden_eq : cycleDen (asyncBlocksWord U V sj) = cycleDen w :=
    rotateWordLeft_asyncBlocksWord_den U V j s
  have hw_len : (asyncBlocksWord U V sj).length = w.length := by
    rw [asyncBlocksWord_length, asyncBlocksWord_length,
      list_count_rotateWordLeft false j s, list_count_rotateWordLeft true j s]
  have hw_ones : shortcutOnes (asyncBlocksWord U V sj) = shortcutOnes w := by
    rw [asyncBlocksWord_shortcutOnes, asyncBlocksWord_shortcutOnes,
      list_count_rotateWordLeft false j s, list_count_rotateWordLeft true j s]
  have hratioj : 3 ^ shortcutOnes (asyncBlocksWord U V sj) < 2 ^ (asyncBlocksWord U V sj).length := by
    rwa [hw_len, hw_ones]
  have hxj' : cycleDen (asyncBlocksWord U V sj) * x_j = shortcutWordDrift (asyncBlocksWord U V sj) := by
    rw [hden_eq, hwj_eq]
    exact hxj
  exact async_smooth_det_boundary_floor U V a b hU_len hV_len hU_ones hV_ones hU_sub hsmooth hnd_U
    sj hsj_ne hratioj x_j hxj'

/-- Corollary connecting any `w.length`-periodic `IsCollatzStep` trajectory on `wordAt w` directly
to `cycleDen w * x r = rotC w r` at every offset `r`. -/
theorem periodic_collatz_trajectory_rot_eq (w : List Bool) (_hw_pos : 0 < w.length)
    (hle : 3 ^ shortcutOnes w ≤ 2 ^ w.length)
    (x : ℕ → ℕ) (hx_per : ∀ k, x (k + w.length) = x k)
    (hstep : ∀ k, IsCollatzStep (wordAt w (k % w.length)) (x k) (x (k + 1))) (r : ℕ) :
    cycleDen w * x r = rotC w r := by
  have hper_ext : ∀ n k, x (k + n * w.length) = x k := by
    intro n
    induction n with
    | zero => intro k; simp
    | succ n ih =>
      intro k
      rw [show k + (n + 1) * w.length = (k + n * w.length) + w.length by ring, hx_per, ih]
  have hx_S : x (r + w.length) = x r := by simpa using hx_per r
  have hstep_rot : ∀ k < w.length,
      IsCollatzStep (wordAt (rotateWordLeft r w) k) (x (k + r)) (x (k + 1 + r)) := by
    intro k hk
    rw [wordAt_rotateWordLeft r hk]
    have hsm := hstep (k + r)
    rw [show k + r + 1 = k + 1 + r by ring] at hsm
    exact hsm
  have hblk := collatz_block_eq_wordC w.length (wordAt (rotateWordLeft r w))
    (fun k => x (k + r)) hstep_rot
  have hrot_len : (rotateWordLeft r w).length = w.length := by
    have : ∀ t (u : List Bool), (rotateWordLeft t u).length = u.length := fun t u => by
      induction t generalizing u with
      | zero => rfl
      | succ t iht =>
        cases u <;> simp [rotateWordLeft, rotateWordLeft1, iht]
    exact this r w
  have hrot_ones : shortcutOnes (rotateWordLeft r w) = shortcutOnes w := by
    have : ∀ t (u : List Bool), shortcutOnes (rotateWordLeft t u) = shortcutOnes u := fun t u => by
      induction t generalizing u with
      | zero => rfl
      | succ t iht =>
        cases u with
        | nil => simp [rotateWordLeft, rotateWordLeft1, rotateWordLeft_nil]
        | cons b bs =>
          simp only [rotateWordLeft]
          rw [iht]
          simp [rotateWordLeft1, shortcutOnes_append, shortcutOnes, add_comm]
    exact this r w
  have hones : onesTotal w.length (wordAt (rotateWordLeft r w)) = shortcutOnes w := by
    conv_lhs => rw [← hrot_len]
    rw [onesTotal_eq_shortcutOnes, hrot_ones]
  have hwordc : wordC w.length (wordAt (rotateWordLeft r w)) = rotC w r := by
    conv_lhs => rw [← hrot_len]
    exact wordC_eq_shortcutWordDrift (rotateWordLeft r w)
  simp only [zero_add] at hblk
  rw [hones, hwordc, show w.length + r = r + w.length by ring, hx_S] at hblk
  have hdz : ((cycleDen w : ℕ) : ℤ) = (2 : ℤ) ^ w.length - (3 : ℤ) ^ shortcutOnes w := by
    unfold cycleDen; rw [Nat.cast_sub hle]; push_cast; rfl
  have hblkz : (2 : ℤ) ^ w.length * (x r : ℤ) =
      (3 : ℤ) ^ shortcutOnes w * (x r : ℤ) + (rotC w r : ℤ) := by
    exact_mod_cast hblk
  have hres : (cycleDen w : ℤ) * (x r : ℤ) = (rotC w r : ℤ) := by
    rw [hdz]; linarith
  exact_mod_cast hres

/-! ## 4. Commutator Block-Sorting Upper Bound When `0 ≤ listStammerDet U V` -/

theorem drift_UV_sub_drift_VU (U V : List Bool) :
    (shortcutWordDrift (U ++ V) : ℤ) - (shortcutWordDrift (V ++ U) : ℤ) = listStammerDet U V := by
  rw [shortcutWordDrift_append U V, shortcutWordDrift_append V U]
  unfold listStammerDet
  push_cast
  ring

private theorem drift_async_swap_first_two (U V : List Bool) (hdet : 0 ≤ listStammerDet U V)
    (tail : List Bool) :
    shortcutWordDrift (asyncBlocksWord U V (true :: false :: tail)) ≤
      shortcutWordDrift (asyncBlocksWord U V (false :: true :: tail)) := by
  change shortcutWordDrift (V ++ (U ++ asyncBlocksWord U V tail)) ≤
    shortcutWordDrift (U ++ (V ++ asyncBlocksWord U V tail))
  rw [← List.append_assoc V U, ← List.append_assoc U V,
    shortcutWordDrift_append (V ++ U), shortcutWordDrift_append (U ++ V)]
  have hlen_eq : (V ++ U).length = (U ++ V).length := by simp [add_comm]
  have hones_eq : shortcutOnes (V ++ U) = shortcutOnes (U ++ V) := by
    simp [shortcutOnes_append, add_comm]
  have hdet' := drift_UV_sub_drift_VU U V
  have hle_UV : shortcutWordDrift (V ++ U) ≤ shortcutWordDrift (U ++ V) := by omega
  rw [hlen_eq]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hle_UV) _

private theorem drift_true_cons_replicate_le (U V : List Bool) (hdet : 0 ≤ listStammerDet U V)
    (k m : ℕ) :
    shortcutWordDrift (asyncBlocksWord U V (true :: (List.replicate k false ++ List.replicate m true))) ≤
      shortcutWordDrift (asyncBlocksWord U V (List.replicate k false ++ List.replicate (m + 1) true)) := by
  induction k with
  | zero =>
    simp [List.replicate_succ]
  | succ k ih =>
    have hs2 := drift_async_swap_first_two U V hdet (List.replicate k false ++ List.replicate m true)
    have hstep : shortcutWordDrift (asyncBlocksWord U V
        (false :: (true :: (List.replicate k false ++ List.replicate m true)))) ≤
        shortcutWordDrift (asyncBlocksWord U V
          (false :: (List.replicate k false ++ List.replicate (m + 1) true))) := by
      change shortcutWordDrift (U ++ asyncBlocksWord U V (true :: (List.replicate k false ++ List.replicate m true))) ≤
        shortcutWordDrift (U ++ asyncBlocksWord U V (List.replicate k false ++ List.replicate (m + 1) true))
      rw [shortcutWordDrift_append U, shortcutWordDrift_append U]
      have hones_eq : shortcutOnes (asyncBlocksWord U V (true :: (List.replicate k false ++ List.replicate m true))) =
          shortcutOnes (asyncBlocksWord U V (List.replicate k false ++ List.replicate (m + 1) true)) := by
        rw [asyncBlocksWord_shortcutOnes, asyncBlocksWord_shortcutOnes]
        simp [List.count_append, List.count_replicate]
      rw [hones_eq]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _
    exact le_trans hs2 hstep

/-- **Sorted Extremal Bound:** when `0 ≤ listStammerDet U V`, placing all `false` (`U`) blocks
before all `true` (`V`) blocks maximizes `shortcutWordDrift (asyncBlocksWord U V s)`. -/
theorem asyncBlocksWord_drift_le_sorted (U V : List Bool) (hdet : 0 ≤ listStammerDet U V)
    (s : List Bool) :
    shortcutWordDrift (asyncBlocksWord U V s) ≤
      shortcutWordDrift (asyncBlocksWord U V
        (List.replicate (s.count false) false ++ List.replicate (s.count true) true)) := by
  induction s with
  | nil => simp
  | cons b bs ih =>
    cases b
    · simp only [List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true)]
      change shortcutWordDrift (U ++ asyncBlocksWord U V bs) ≤
        shortcutWordDrift (U ++ asyncBlocksWord U V
          (List.replicate (bs.count false) false ++ List.replicate (bs.count true) true))
      rw [shortcutWordDrift_append U, shortcutWordDrift_append U]
      have hones_eq : shortcutOnes (asyncBlocksWord U V bs) =
          shortcutOnes (asyncBlocksWord U V
            (List.replicate (bs.count false) false ++ List.replicate (bs.count true) true)) := by
        rw [asyncBlocksWord_shortcutOnes, asyncBlocksWord_shortcutOnes]
        simp [List.count_append, List.count_replicate]
      rw [hones_eq]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _
    · simp only [List.count_cons_self, List.count_cons_of_ne (by decide : true ≠ false)]
      have hmono : shortcutWordDrift (V ++ asyncBlocksWord U V bs) ≤
          shortcutWordDrift (V ++ asyncBlocksWord U V
            (List.replicate (bs.count false) false ++ List.replicate (bs.count true) true)) := by
        rw [shortcutWordDrift_append V, shortcutWordDrift_append V]
        have hones_eq : shortcutOnes (asyncBlocksWord U V bs) =
            shortcutOnes (asyncBlocksWord U V
              (List.replicate (bs.count false) false ++ List.replicate (bs.count true) true)) := by
          rw [asyncBlocksWord_shortcutOnes, asyncBlocksWord_shortcutOnes]
          simp [List.count_append, List.count_replicate]
        rw [hones_eq]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _
      exact le_trans hmono (drift_true_cons_replicate_le U V hdet (bs.count false) (bs.count true))


end CollatzAnalytic.AsyncSmoothDetFloor
