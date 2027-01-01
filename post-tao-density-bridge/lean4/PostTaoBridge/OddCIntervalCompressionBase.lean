/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCFixedFloorCheckpointCore
import PostTaoBridge.OddCShaikParityAndAffineBase
import PostTaoBridge.OddCShaikEntropyBarrierBase
import PostTaoBridge.OddCSharpCramerFixedBarrierCore
import PostTaoBridge.OddCTier3CramerRationalBoundsBase

/-!
# Odd-`c` Uniform Interval Labelled-Image Compression Base (`PT #340`, File 1/2)

Standalone, `MeasureTheory`-free, `native_decide`-free, `sorryAx`-free foundation for
uniform-in-translate labelled-image compression of the odd-`c` shortcut map
`PostTaoBridge.OddCFixedFloorCheckpointCore.collatzShortcutC` (all odd `c >= 1`, `3 ∤ c`).

## External Attribution
- `hailstone_trio` / `rStation collatz_518`: uniform labelled-image compression framing
  `G_h(2^n)`, single-arc parity-word translate bijection, chunk-endpoint barrier decomposition,
  and Cramér envelope `2 ^ (H_2(log_3 2) * n)`.
- Reuses `OddCShaikParityAndAffineBase`, `OddCShaikEntropyBarrierBase`,
  `OddCSharpCramerFixedBarrierCore`, and `OddCTier3CramerRationalBoundsBase` (zero duplicated
  definitions).

## Scope & Closure Posture
File 1 of 2 for `PT #340`. Proves exact single-arc parity-word bijection on `[x0, x0 + 2 ^ n)`,
exact translate shift identity and mod-`2 ^ n` injectivity for fixed words, exact sub-additivity
and horizon-composition inequalities for `labelledImageCountC`, chunk-endpoint barrier
decomposition, exact one-sided exponential-tilt Cramér surviving-word cardinality bounds
(plus depth-shifted bounds and a bridge to `barrierHitCount_le_binaryEntropy`), and elementary
Cramér envelopes. Closure posture: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCIntervalCompressionBase

open scoped BigOperators Classical
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCShaikParityAndAffineBase
open PostTaoBridge.OddCShaikEntropyBarrierBase
open PostTaoBridge.OddCShaikEnvelopeBase
open PostTaoBridge.OddCSharpCramerFixedBarrierCore
open PostTaoBridge.OddCTier3CramerRationalBoundsBase

/-! ## 1. Labelled Orbit Pairs, Image Sets, and Parity-Word Weights -/

/-- Labelled orbit pair `(T_c^h(x), oddCountC c x h)` at horizon `h`. -/
def labelledPairC (c h x : ℕ) : ℕ × ℕ :=
  (orbitC c h x, oddCountC c x h)

/-- Image of a finite set `S` under the horizon-`h` labelled pair map. -/
def labelledImageOnC (c h : ℕ) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  S.image (labelledPairC c h)

/-- Cardinality of the horizon-`h` labelled image of a finite set `S`. -/
def labelledImageCountOnC (c h : ℕ) (S : Finset ℕ) : ℕ :=
  (labelledImageOnC c h S).card

/-- Image of the interval `[x0, x0 + m)` under `labelledPairC c h`. -/
def labelledImageC (c h x0 m : ℕ) : Finset (ℕ × ℕ) :=
  labelledImageOnC c h (Finset.Ico x0 (x0 + m))

/-- Cardinality `G_h(x0, m)` of the horizon-`h` labelled image of `[x0, x0 + m)`. -/
def labelledImageCountC (c h x0 m : ℕ) : ℕ :=
  labelledImageCountOnC c h (Finset.Ico x0 (x0 + m))

/-- Hamming weight (number of `true` / odd steps) of a Boolean parity word. -/
def boolWordWeight {n : ℕ} (w : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if w i then 1 else 0

/-- Hamming weight of `boolParityWordC c n x` equals `oddCountC c x n`. -/
theorem boolWordWeight_boolParityWordC (c n x : ℕ) :
    boolWordWeight (boolParityWordC c n x) = oddCountC c x n := by
  unfold boolWordWeight boolParityWordC oddCountC
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hb : parityBitC c x i = ⟨0, by omega⟩ ∨ parityBitC c x i = ⟨1, by omega⟩ := by
    rcases Nat.mod_two_eq_zero_or_one (orbitC c i x) with h | h
    · left; exact Fin.ext h
    · right; exact Fin.ext h
  rcases hb with h | h <;> simp [h, finTwoEquiv]

/-- Equal `n`-step Boolean parity words force equal odd counts up to step `n`. -/
theorem oddCountC_eq_of_boolParityWordC_eq {c n x y : ℕ}
    (hw : boolParityWordC c n x = boolParityWordC c n y) :
    oddCountC c x n = oddCountC c y n := by
  rw [← boolWordWeight_boolParityWordC c n x, ← boolWordWeight_boolParityWordC c n y, hw]

/-- Equal `n`-step Boolean parity words force equal odd counts at every prefix `i <= n`. -/
theorem oddCountC_prefix_eq_of_boolParityWordC_eq {c n x y : ℕ}
    (hw : boolParityWordC c n x = boolParityWordC c n y) {i : ℕ} (hi : i ≤ n) :
    oddCountC c x i = oddCountC c y i := by
  unfold oddCountC
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j < n := lt_of_lt_of_le (Finset.mem_range.mp hj) hi
  have hbit := congrFun hw ⟨j, hjn⟩
  dsimp [boolParityWordC] at hbit
  exact congrArg Fin.val (finTwoEquiv.injective hbit)

/-- Equal `n`-step Boolean parity words force equal affine correction terms at horizon `n`. -/
theorem affineCorrectionC_eq_of_boolParityWordC_eq {c n x y : ℕ}
    (hw : boolParityWordC c n x = boolParityWordC c n y) :
    affineCorrectionC c x n = affineCorrectionC c y n := by
  unfold affineCorrectionC affineCorrectionBaseC
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i < n := Finset.mem_range.mp hi
  have hbit : (parityBitC c x i : ℕ) = (parityBitC c y i : ℕ) := by
    have h := congrFun hw ⟨i, hin⟩
    dsimp [boolParityWordC] at h
    exact congrArg Fin.val (finTwoEquiv.injective h)
  rw [hbit, oddCountC_eq_of_boolParityWordC_eq hw,
    oddCountC_prefix_eq_of_boolParityWordC_eq hw (Nat.succ_le_of_lt hin)]

/-- Two starting values with the same `n`-step parity word satisfy the exact affine relation. -/
theorem exact_affine_same_word_scaled_c {c n x y : ℕ} (hc : c % 2 = 1)
    (hw : boolParityWordC c n x = boolParityWordC c n y) :
    2 ^ n * orbitC c n x + 3 ^ (oddCountC c x n) * y =
      2 ^ n * orbitC c n y + 3 ^ (oddCountC c x n) * x := by
  have hx := exact_affine_iterate_scaled_c hc x n
  have hy := exact_affine_iterate_scaled_c hc y n
  rw [← oddCountC_eq_of_boolParityWordC_eq hw,
    ← affineCorrectionC_eq_of_boolParityWordC_eq hw] at hy
  omega

/-- Real-valued slope identity for any two starts sharing an `n`-step parity word. -/
theorem exact_affine_same_word_real_c {c n x y : ℕ} (hc : c % 2 = 1)
    (hw : boolParityWordC c n x = boolParityWordC c n y) :
    (orbitC c n x : ℝ) - (orbitC c n y : ℝ) =
      (3 : ℝ) ^ (oddCountC c x n) / (2 : ℝ) ^ n * ((x : ℝ) - (y : ℝ)) := by
  have hs : (2 : ℝ) ^ n * (orbitC c n x : ℝ) + (3 : ℝ) ^ (oddCountC c x n) * (y : ℝ) =
      (2 : ℝ) ^ n * (orbitC c n y : ℝ) + (3 : ℝ) ^ (oddCountC c x n) * (x : ℝ) := by
    exact_mod_cast exact_affine_same_word_scaled_c hc hw
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h2]
  linarith

/-! ## 2. Single-Arc Translate Identity and Parity-Word Bijection on `[x0, x0 + 2 ^ n)` -/

/-- Exact parity-word invariance under shifts by multiples of `2 ^ n`. -/
theorem boolParityWordC_add_mul_pow_two {c : ℕ} (hc : c % 2 = 1) (n x q : ℕ) :
    boolParityWordC c n (x + q * 2 ^ n) = boolParityWordC c n x := by
  apply boolParityWordC_congr hc
  rw [Nat.ModEq]
  simp [Nat.add_mul_mod_self_right]

/-- Exact single-arc translate shift identity: shifting `x` by `q * 2 ^ n` shifts `orbitC c n x`
by `q * 3 ^ (oddCountC c x n)` with unchanged odd count and correction term. -/
theorem orbitC_word_translate_exact {c : ℕ} (hc : c % 2 = 1) (n x q : ℕ) :
    orbitC c n (x + q * 2 ^ n) = orbitC c n x + q * 3 ^ (oddCountC c x n) ∧
    oddCountC c (x + q * 2 ^ n) n = oddCountC c x n := by
  have hw := boolParityWordC_add_mul_pow_two hc n x q
  have hk := oddCountC_eq_of_boolParityWordC_eq hw
  have hs := exact_affine_same_word_scaled_c hc hw
  refine ⟨?_, hk⟩
  have hpow : 0 < 2 ^ n := pow_pos (by omega) n
  have hmul : 2 ^ n * orbitC c n (x + q * 2 ^ n) =
      2 ^ n * (orbitC c n x + q * 3 ^ (oddCountC c x n)) := by
    rw [hk] at hs
    nlinarith
  exact Nat.eq_of_mul_eq_mul_left hpow hmul

/-- Injectivity of the translate orbit map `q |-> orbitC c n (x + q * 2 ^ n)` modulo `2 ^ n`. -/
theorem orbitC_word_translate_injective_mod {c : ℕ} (hc : c % 2 = 1) (n x q1 q2 : ℕ)
    (hmod : orbitC c n (x + q1 * 2 ^ n) ≡ orbitC c n (x + q2 * 2 ^ n) [MOD 2 ^ n]) :
    q1 ≡ q2 [MOD 2 ^ n] := by
  rw [(orbitC_word_translate_exact hc n x q1).1,
    (orbitC_word_translate_exact hc n x q2).1] at hmod
  have hmul : q1 * 3 ^ (oddCountC c x n) ≡ q2 * 3 ^ (oddCountC c x n) [MOD 2 ^ n] :=
    Nat.ModEq.add_left_cancel' (orbitC c n x) hmod
  have hcop : Nat.Coprime (2 ^ n) (3 ^ (oddCountC c x n)) :=
    (by norm_num : Nat.Coprime 2 3).pow n (oddCountC c x n)
  exact hmul.cancel_right_of_coprime hcop

/-- For fixed `n`-step parity word, `orbitC c n` is strictly increasing on starts in that fibre. -/
theorem orbitC_lt_of_same_word_lt {c n x y : ℕ} (hc : c % 2 = 1)
    (hw : boolParityWordC c n x = boolParityWordC c n y) (hxy : x < y) :
    orbitC c n x < orbitC c n y := by
  have hs := exact_affine_same_word_scaled_c hc hw
  have h3 : 0 < 3 ^ (oddCountC c x n) := pow_pos (by omega) _
  have hlt : 2 ^ n * orbitC c n x < 2 ^ n * orbitC c n y := by nlinarith
  exact lt_of_mul_lt_mul_left hlt (Nat.zero_le _)

/-- Parity word of the offset `r : Fin (2 ^ n)` inside the translate interval `[x0, x0 + 2 ^ n)`. -/
def intervalParityWordC (c n x0 : ℕ) (r : Fin (2 ^ n)) : Fin n → Bool :=
  boolParityWordC c n (x0 + r.val)

/-- On every translate interval `[x0, x0 + 2 ^ n)`, offsets map bijectively onto `{0, 1} ^ n`. -/
theorem intervalParityWordC_bijective {c : ℕ} (hc : c % 2 = 1) (n x0 : ℕ) :
    Function.Bijective (intervalParityWordC c n x0) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun r s hrs => ?_, by simp⟩
  have hmod : x0 + r.val ≡ x0 + s.val [MOD 2 ^ n] :=
    modEq_of_same_parity_prefix_c hc n (x0 + r.val) (x0 + s.val) fun i hi => by
      have h := congrFun hrs ⟨i, hi⟩
      dsimp [intervalParityWordC, boolParityWordC] at h
      exact congrArg Fin.val (finTwoEquiv.injective h)
  have hres : r.val ≡ s.val [MOD 2 ^ n] := Nat.ModEq.add_left_cancel' x0 hmod
  exact Fin.ext (hres.eq_of_lt_of_lt r.isLt s.isLt)

/-- Packaged equivalence between offsets in `[x0, x0 + 2 ^ n)` and `n`-step Boolean parity words. -/
noncomputable def intervalParityEquivC (c : ℕ) (hc : c % 2 = 1) (n x0 : ℕ) :
    Fin (2 ^ n) ≃ (Fin n → Bool) :=
  Equiv.ofBijective (intervalParityWordC c n x0) (intervalParityWordC_bijective hc n x0)

/-- Exact single-arc bijection: every word `w : Fin n → Bool` is realised by a unique element of
`Finset.Ico x0 (x0 + 2 ^ n)`. -/
theorem exists_unique_in_interval_of_word {c : ℕ} (hc : c % 2 = 1) (n x0 : ℕ)
    (w : Fin n → Bool) :
    ∃! x : ℕ, x ∈ Finset.Ico x0 (x0 + 2 ^ n) ∧ boolParityWordC c n x = w := by
  let e := intervalParityEquivC c hc n x0
  let r := e.symm w
  refine ⟨x0 + r.val, ⟨Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩, e.apply_symm_apply w⟩,
    fun y ⟨hy, hyw⟩ => ?_⟩
  have hyb := Finset.mem_Ico.mp hy
  let s : Fin (2 ^ n) := ⟨y - x0, by omega⟩
  have hs_eq : e s = w := by
    show boolParityWordC c n (x0 + (y - x0)) = w
    rwa [Nat.add_sub_of_le hyb.1]
  have hsr : s = r := e.injective (hs_eq.trans (e.apply_symm_apply w).symm)
  have hval : y - x0 = r.val := congrArg Fin.val hsr
  omega

/-- Exact cardinality transfer from any word predicate `P` on `Fin n → Bool` to every translate
interval `Finset.Ico x0 (x0 + 2 ^ n)`. -/
theorem card_interval_filter_word_eq {c : ℕ} (hc : c % 2 = 1) (n x0 : ℕ)
    (P : (Fin n → Bool) → Prop) :
    ((Finset.Ico x0 (x0 + 2 ^ n)).filter (fun x => P (boolParityWordC c n x))).card =
      (Finset.univ.filter P).card := by
  apply Finset.card_bij
    (fun x _ => boolParityWordC c n x)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  · intro x hx y hy hxy
    have hxb := Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1
    have hyb := Finset.mem_Ico.mp (Finset.mem_filter.mp hy).1
    have hmod : x ≡ y [MOD 2 ^ n] :=
      modEq_of_same_parity_prefix_c hc n x y fun i hi => by
        have h := congrFun hxy ⟨i, hi⟩
        dsimp [boolParityWordC] at h
        exact congrArg Fin.val (finTwoEquiv.injective h)
    have hsub : x - x0 ≡ y - x0 [MOD 2 ^ n] :=
      Nat.ModEq.add_left_cancel' x0 (by rwa [Nat.add_sub_of_le hxb.1, Nat.add_sub_of_le hyb.1])
    have heq : x - x0 = y - x0 := hsub.eq_of_lt_of_lt (by omega) (by omega)
    omega
  · intro w hw
    obtain ⟨x, ⟨hxmem, hxword⟩, _⟩ := exists_unique_in_interval_of_word hc n x0 w
    exact ⟨x, Finset.mem_filter.mpr ⟨hxmem, hxword ▸ (Finset.mem_filter.mp hw).2⟩, hxword⟩

/-! ## 3. Exact Sub-Additivity, Horizon Composition, and Barrier Decomposition -/

theorem labelledImageCountOnC_le_card (c h : ℕ) (S : Finset ℕ) :
    labelledImageCountOnC c h S ≤ S.card :=
  Finset.card_image_le

theorem labelledImageCountC_le_len (c h x0 m : ℕ) :
    labelledImageCountC c h x0 m ≤ m :=
  (labelledImageCountOnC_le_card c h _).trans (by simp)

/-- Elementary Cramér counting envelope `G_h(x0, 2 ^ n) <= 2 ^ n` for all `c, h, x0, n`. -/
theorem labelledImageCountC_le_two_pow (c h x0 n : ℕ) :
    labelledImageCountC c h x0 (2 ^ n) ≤ 2 ^ n :=
  labelledImageCountC_le_len c h x0 (2 ^ n)

theorem labelledImageCountOnC_mono {c h : ℕ} {S T : Finset ℕ} (hST : S ⊆ T) :
    labelledImageCountOnC c h S ≤ labelledImageCountOnC c h T :=
  Finset.card_le_card (Finset.image_subset_image hST)

theorem labelledImageCountOnC_union_le (c h : ℕ) (S T : Finset ℕ) :
    labelledImageCountOnC c h (S ∪ T) ≤
      labelledImageCountOnC c h S + labelledImageCountOnC c h T := by
  unfold labelledImageCountOnC labelledImageOnC
  rw [Finset.image_union]
  exact Finset.card_union_le _ _

/-- Exact sub-additivity of `labelledImageCountC` across adjacent intervals. -/
theorem labelledImageCountC_add_len_le (c h x0 m1 m2 : ℕ) :
    labelledImageCountC c h x0 (m1 + m2) ≤
      labelledImageCountC c h x0 m1 + labelledImageCountC c h (x0 + m1) m2 := by
  have hunion : Finset.Ico x0 (x0 + (m1 + m2)) =
      Finset.Ico x0 (x0 + m1) ∪ Finset.Ico (x0 + m1) (x0 + m1 + m2) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  unfold labelledImageCountC
  rw [hunion]
  exact labelledImageCountOnC_union_le c h _ _

/-- Exact horizon-composition image identity for `labelledImageOnC`. -/
theorem labelledImageOnC_add_eq_image (c h1 h2 : ℕ) (S : Finset ℕ) :
    labelledImageOnC c (h1 + h2) S =
      (labelledImageOnC c h1 S).image
        (fun p => (orbitC c h2 p.1, p.2 + oddCountC c p.1 h2)) := by
  unfold labelledImageOnC
  rw [Finset.image_image]
  refine Finset.image_congr fun x _ => ?_
  dsimp [labelledPairC]
  rw [show h1 + h2 = h2 + h1 by omega, orbitC_add,
    show h2 + h1 = h1 + h2 by omega, oddCountC_add]

/-- Horizon monotonicity: labelled image count is non-increasing in the horizon `h`. -/
theorem labelledImageCountOnC_add_le (c h1 h2 : ℕ) (S : Finset ℕ) :
    labelledImageCountOnC c (h1 + h2) S ≤ labelledImageCountOnC c h1 S := by
  unfold labelledImageCountOnC
  rw [labelledImageOnC_add_eq_image]
  exact Finset.card_image_le

theorem labelledImageCountOnC_mono_horizon {c h1 h2 : ℕ} (hle : h1 ≤ h2) (S : Finset ℕ) :
    labelledImageCountOnC c h2 S ≤ labelledImageCountOnC c h1 S := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact labelledImageCountOnC_add_le c h1 d S

theorem labelledImageCountC_mono_horizon {c h1 h2 : ℕ} (hle : h1 ≤ h2) (x0 m : ℕ) :
    labelledImageCountC c h2 x0 m ≤ labelledImageCountC c h1 x0 m :=
  labelledImageCountOnC_mono_horizon hle _

/-- Horizon composition bounded by an orbit-endpoint interval cover of length `m`. -/
theorem labelledImageCountOnC_le_mul_of_orbit_cover {c h1 h2 m : ℕ}
    {S A : Finset ℕ}
    (hcov : ∀ x ∈ S, ∃ a ∈ A, orbitC c h1 x ∈ Finset.Ico a (a + m)) :
    labelledImageCountOnC c (h1 + h2) S ≤
      (h1 + 1) * ∑ a ∈ A, labelledImageCountC c h2 a m := by
  let F : ℕ × ℕ → ℕ × ℕ := fun p => (orbitC c h2 p.1, p.2 + oddCountC c p.1 h2)
  have hsub : labelledImageOnC c (h1 + h2) S ⊆
      A.biUnion (fun a => (Finset.range (h1 + 1)).biUnion (fun k =>
        (labelledImageC c h2 a m).image (fun q => (q.1, k + q.2)))) := by
    intro z hz
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨a, haA, hxa⟩ := hcov x hxS
    refine Finset.mem_biUnion.mpr ⟨a, haA, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨oddCountC c x h1, ?_, ?_⟩
    · refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
      have hle : oddCountC c x h1 ≤ ∑ _i ∈ Finset.range h1, 1 := by
        unfold oddCountC
        exact Finset.sum_le_sum fun i _ => parityBitC_le_one c x i
      simpa using hle
    · refine Finset.mem_image.mpr ⟨labelledPairC c h2 (orbitC c h1 x), ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨orbitC c h1 x, hxa, rfl⟩
      · dsimp [labelledPairC]
        rw [show h1 + h2 = h2 + h1 by omega, orbitC_add,
          show h2 + h1 = h1 + h2 by omega, oddCountC_add]
  calc labelledImageCountOnC c (h1 + h2) S
      ≤ (A.biUnion (fun a => (Finset.range (h1 + 1)).biUnion (fun k =>
          (labelledImageC c h2 a m).image (fun q => (q.1, k + q.2))))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ a ∈ A, ((Finset.range (h1 + 1)).biUnion (fun k =>
          (labelledImageC c h2 a m).image (fun q => (q.1, k + q.2)))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ a ∈ A, ∑ k ∈ Finset.range (h1 + 1),
          ((labelledImageC c h2 a m).image (fun q => (q.1, k + q.2))).card :=
        Finset.sum_le_sum fun a _ => Finset.card_biUnion_le
    _ ≤ ∑ a ∈ A, ∑ _k ∈ Finset.range (h1 + 1), labelledImageCountC c h2 a m :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun k _ => Finset.card_image_le
    _ = (h1 + 1) * ∑ a ∈ A, labelledImageCountC c h2 a m := by
        simp [Finset.mul_sum]

/-- Chunk-endpoint surviving subset of `S` staying above a real odd-count threshold `thresh`. -/
noncomputable def survivingAboveC (c n : ℕ) (thresh : ℝ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun x => thresh ≤ (oddCountC c x n : ℝ))

/-- Chunk-endpoint dropping subset of `S` falling strictly below `thresh`. -/
noncomputable def droppingBelowC (c n : ℕ) (thresh : ℝ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun x => (oddCountC c x n : ℝ) < thresh)

/-- Exact partition of `S` into dropping and surviving subsets at a chunk endpoint. -/
theorem chunk_barrier_split_union (c n : ℕ) (thresh : ℝ) (S : Finset ℕ) :
    S = droppingBelowC c n thresh S ∪ survivingAboveC c n thresh S ∧
    Disjoint (droppingBelowC c n thresh S) (survivingAboveC c n thresh S) := by
  refine ⟨?_, ?_⟩
  · ext x; simp only [droppingBelowC, survivingAboveC, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx; by_cases h : (oddCountC c x n : ℝ) < thresh <;> [exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, le_of_not_gt h⟩]
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · rw [Finset.disjoint_left]
    intro x h1 h2
    have hlt := (Finset.mem_filter.mp h1).2
    have hge := (Finset.mem_filter.mp h2).2
    linarith

/-- Exact chunk-endpoint barrier decomposition inequality for labelled image counts. -/
theorem labelledImageCountC_chunk_barrier_le (c h n x0 m : ℕ) (thresh : ℝ) :
    labelledImageCountC c h x0 m ≤
      labelledImageCountOnC c h (droppingBelowC c n thresh (Finset.Ico x0 (x0 + m))) +
      labelledImageCountOnC c h (survivingAboveC c n thresh (Finset.Ico x0 (x0 + m))) := by
  have hsp := (chunk_barrier_split_union c n thresh (Finset.Ico x0 (x0 + m))).1
  unfold labelledImageCountC
  conv_lhs => rw [hsp]
  exact labelledImageCountOnC_union_le c h _ _

/-! ## 4. Sharp One-Sided Exponential-Tilt Cramér Bound and Depth-Shifted Envelopes -/

/-- Exact product identity for the exponential moment generating function on `{0, 1} ^ n`. -/
theorem sum_exp_boolWordWeight (n : ℕ) (θ : ℝ) :
    ∑ w : Fin n → Bool, Real.exp (θ * (boolWordWeight w : ℝ)) =
      (1 + Real.exp θ) ^ n := by
  have hterm : ∀ w : Fin n → Bool,
      Real.exp (θ * (boolWordWeight w : ℝ)) =
        ∏ i : Fin n, Real.exp (if w i then θ else 0) := fun w => by
    unfold boolWordWeight
    push_cast
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : w i <;> simp [h]
  calc ∑ w : Fin n → Bool, Real.exp (θ * (boolWordWeight w : ℝ))
      = ∑ w : Fin n → Bool, ∏ i : Fin n, Real.exp (if w i then θ else 0) :=
        Finset.sum_congr rfl fun w _ => hterm w
    _ = ∏ _i : Fin n, ∑ b : Bool, Real.exp (if b then θ else 0) := by
        simpa using (Fintype.prod_sum (fun (_i : Fin n) (b : Bool) => Real.exp (if b then θ else 0))).symm
    _ = (1 + Real.exp θ) ^ n := by
        simp [add_comm]

/-- Exact sharp one-sided Chernoff / entropy bound on `{w : Fin n → Bool | t <= |w|_1}` for
every `p ∈ (1/2, 1)` and arbitrary real threshold `t` (zero factor-of-2 loss). -/
theorem card_boolWords_weight_ge_le_entropy (n : ℕ) {p : ℝ} (hp12 : (1 / 2 : ℝ) < p)
    (hp1 : p < 1) (t : ℝ) :
    ((Finset.univ.filter (fun w : Fin n → Bool => t ≤ (boolWordWeight w : ℝ))).card : ℝ) ≤
      (p / (1 - p)) ^ (p * (n : ℝ) - t) * Real.exp ((n : ℝ) * Real.binEntropy p) := by
  have hp0 : 0 < p := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hr : 1 < p / (1 - p) := (one_lt_div h1p).mpr (by linarith)
  set θ : ℝ := Real.log (p / (1 - p))
  have hθ : 0 < θ := Real.log_pos hr
  have hexpθ : Real.exp θ = p / (1 - p) := Real.exp_log (div_pos hp0 h1p)
  have h1exp : 1 + Real.exp θ = (1 - p)⁻¹ := by
    rw [hexpθ]; field_simp [h1p.ne']; ring
  have hmarkov :
      ((Finset.univ.filter (fun w : Fin n → Bool => t ≤ (boolWordWeight w : ℝ))).card : ℝ) *
        Real.exp (θ * t) ≤
      (1 + Real.exp θ) ^ n := by
    rw [← sum_exp_boolWordWeight n θ]
    calc ((Finset.univ.filter (fun w : Fin n → Bool => t ≤ (boolWordWeight w : ℝ))).card : ℝ) *
            Real.exp (θ * t)
        = ∑ _w ∈ Finset.univ.filter (fun w : Fin n → Bool => t ≤ (boolWordWeight w : ℝ)),
            Real.exp (θ * t) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool => t ≤ (boolWordWeight w : ℝ)),
            Real.exp (θ * (boolWordWeight w : ℝ)) :=
          Finset.sum_le_sum fun w hw => Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hw).2 hθ.le)
      _ ≤ ∑ w : Fin n → Bool, Real.exp (θ * (boolWordWeight w : ℝ)) :=
          Finset.sum_le_univ_sum_of_nonneg fun w => (Real.exp_pos _).le
  have hdiv :
      ((Finset.univ.filter (fun w : Fin n → Bool => t ≤ (boolWordWeight w : ℝ))).card : ℝ) ≤
        (1 + Real.exp θ) ^ n * Real.exp (-(θ * t)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact hmarkov
  refine hdiv.trans_eq ?_
  rw [h1exp, Real.rpow_def_of_pos (div_pos hp0 h1p), ← Real.exp_add]
  have hpow : ((1 - p)⁻¹ : ℝ) ^ n = Real.exp ((n : ℝ) * (-Real.log (1 - p))) := by
    rw [← Real.exp_log (inv_pos.mpr h1p), Real.log_inv, ← Real.exp_nat_mul]
  rw [hpow, ← Real.exp_add]
  congr 1
  unfold Real.binEntropy
  have hlog : Real.log (p / (1 - p)) = Real.log p - Real.log (1 - p) :=
    Real.log_div hp0.ne' h1p.ne'
  rw [Real.log_inv, Real.log_inv]
  dsimp only [θ]
  rw [hlog]
  ring

/-- Identity `1 - cramerPowerSavingCeiling = Real.binEntropy (1 / logTwoThree) / Real.log 2`. -/
theorem one_sub_cramerPowerSavingCeiling_eq :
    1 - cramerPowerSavingCeiling = Real.binEntropy (1 / logTwoThree) / Real.log 2 := by
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  unfold cramerPowerSavingCeiling cramerFixedBarrierCeiling binaryBarrierRate
  rw [show (1 / 2 : ℝ) + (1 / logTwoThree - 1 / 2) = 1 / logTwoThree by ring]
  field_simp [hl2]
  ring

/-- Identity `2 ^ ((1 - cramerPowerSavingCeiling) * n) = exp (n * binEntropy (1 / logTwoThree))`. -/
theorem two_rpow_cramer_entropy_eq_exp (n : ℕ) :
    (2 : ℝ) ^ ((1 - cramerPowerSavingCeiling) * (n : ℝ)) =
      Real.exp ((n : ℝ) * Real.binEntropy (1 / logTwoThree)) := by
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), one_sub_cramerPowerSavingCeiling_eq]
  congr 1
  field_simp [hl2]

/-- Identity `2 ^ (-cramerPowerSavingCeiling * n) = exp (-(n * cramerFixedBarrierCeiling))`. -/
theorem two_rpow_neg_cramer_eq_exp (n : ℕ) :
    (2 : ℝ) ^ (-(cramerPowerSavingCeiling * (n : ℝ))) =
      Real.exp (-((n : ℝ) * cramerFixedBarrierCeiling)) := by
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  unfold cramerPowerSavingCeiling
  congr 1
  field_simp [hl2]

/-- Sharp identity `1 / logTwoThree = Real.log 2 / Real.log 3`. -/
theorem one_div_logTwoThree_eq : 1 / logTwoThree = Real.log 2 / Real.log 3 := by
  unfold logTwoThree
  rw [one_div_div]

/-- Exact base-Cramér bound on words surviving the unshifted slope-1 barrier `k >= n / log_2 3`,
with prefactor literally `1`. -/
theorem card_boolWords_cramer_le (n : ℕ) :
    ((Finset.univ.filter (fun w : Fin n → Bool =>
        (n : ℝ) / logTwoThree ≤ (boolWordWeight w : ℝ))).card : ℝ) ≤
      (2 : ℝ) ^ ((1 - cramerPowerSavingCeiling) * (n : ℝ)) := by
  have hp12 : (1 / 2 : ℝ) < 1 / logTwoThree := by linarith [cramerDisplacement_pos]
  have hp1 : 1 / logTwoThree < 1 := by linarith [cramerDisplacement_lt_half]
  have h := card_boolWords_weight_ge_le_entropy n hp12 hp1 ((n : ℝ) / logTwoThree)
  rw [show (1 / logTwoThree) * (n : ℝ) - (n : ℝ) / logTwoThree = 0 by ring,
    Real.rpow_zero, one_mul, ← two_rpow_cramer_entropy_eq_exp n] at h
  exact h

/-- Sharp bound `(1 / logTwoThree) / (1 - 1 / logTwoThree) <= 2`. -/
theorem cramer_tilt_base_le_two :
    (1 / logTwoThree) / (1 - 1 / logTwoThree) ≤ 2 := by
  have ht : (19 / 12 : ℝ) < logTwoThree := logTwoThree_gt_nineteen_twelfths
  have htpos : 0 < logTwoThree := logTwoThree_pos
  have h1p : 0 < 1 - 1 / logTwoThree := by linarith [cramerDisplacement_lt_half]
  rw [div_le_iff₀ h1p]
  have hmul : logTwoThree * (1 / logTwoThree) = 1 := by field_simp [htpos.ne']
  nlinarith

/-- Depth-shifted Cramér surviving-word bound uniformly over all translates `x0 : ℕ` and all
non-negative barrier shifts `d >= 0`: `#{x ∈ [x0, x0 + 2^n) | oddCountC c x n >= n / log_2 3 - d}
<= 2 ^ d * 2 ^ ((1 - cramerPowerSavingCeiling) * n)`. -/
theorem card_survivingAboveC_shifted_le_cramer {c : ℕ} (hc : c % 2 = 1)
    (n x0 : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    ((survivingAboveC c n ((n : ℝ) / logTwoThree - d) (Finset.Ico x0 (x0 + 2 ^ n))).card : ℝ) ≤
      (2 : ℝ) ^ d * (2 : ℝ) ^ ((1 - cramerPowerSavingCeiling) * (n : ℝ)) := by
  have heq : survivingAboveC c n ((n : ℝ) / logTwoThree - d) (Finset.Ico x0 (x0 + 2 ^ n)) =
      (Finset.Ico x0 (x0 + 2 ^ n)).filter
        (fun x => (n : ℝ) / logTwoThree - d ≤ (boolWordWeight (boolParityWordC c n x) : ℝ)) := by
    ext x
    simp [survivingAboveC, boolWordWeight_boolParityWordC]
  rw [heq, card_interval_filter_word_eq hc n x0
    (fun w => (n : ℝ) / logTwoThree - d ≤ (boolWordWeight w : ℝ))]
  have hp12 : (1 / 2 : ℝ) < 1 / logTwoThree := by linarith [cramerDisplacement_pos]
  have hp1 : 1 / logTwoThree < 1 := by linarith [cramerDisplacement_lt_half]
  have h := card_boolWords_weight_ge_le_entropy n hp12 hp1 ((n : ℝ) / logTwoThree - d)
  rw [show (1 / logTwoThree) * (n : ℝ) - ((n : ℝ) / logTwoThree - d) = d by ring,
    ← two_rpow_cramer_entropy_eq_exp n] at h
  have hbase_nn : 0 ≤ (1 / logTwoThree) / (1 - 1 / logTwoThree) :=
    div_nonneg (by linarith) (by linarith)
  exact h.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hbase_nn cramer_tilt_base_le_two hd) (by positivity))

/-- Unshifted Cramér surviving-word bound uniformly over all translates `x0 : ℕ` (prefactor `1`). -/
theorem card_survivingAboveC_le_cramer {c : ℕ} (hc : c % 2 = 1) (n x0 : ℕ) :
    ((survivingAboveC c n ((n : ℝ) / logTwoThree) (Finset.Ico x0 (x0 + 2 ^ n))).card : ℝ) ≤
      (2 : ℝ) ^ ((1 - cramerPowerSavingCeiling) * (n : ℝ)) := by
  simpa using card_survivingAboveC_shifted_le_cramer hc n x0 (d := 0) le_rfl

/-- Bridge to Shaik's two-sided pruned-tree maximal barrier (`OddCShaikEntropyBarrierBase`):
for any displacement `t ∈ [0, 1 / logTwoThree - 1 / 2)`, every unshifted surviving word hits
the two-sided barrier `2 * t * n` and is bounded via `barrierHitCount_le_binaryEntropy`. -/
theorem card_survivingAboveC_le_shaik_entropy {c : ℕ} (hc : c % 2 = 1)
    (n x0 : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (htlt : t < 1 / logTwoThree - 1 / 2) :
    ((survivingAboveC c n ((n : ℝ) / logTwoThree) (Finset.Ico x0 (x0 + 2 ^ n))).card : ℝ) ≤
      (2 : ℝ) ^ (n + 1) * Real.exp (-((n : ℝ) * binaryBarrierRate t)) := by
  by_cases hn : n = 0
  · subst hn
    have hcard : (survivingAboveC c 0 ((0 : ℝ) / logTwoThree) (Finset.Ico x0 (x0 + 2 ^ 0))).card ≤ 1 := by
      exact (Finset.card_filter_le _ _).trans (by simp)
    norm_num at hcard ⊢
    omega
  have heq : survivingAboveC c n ((n : ℝ) / logTwoThree) (Finset.Ico x0 (x0 + 2 ^ n)) =
      (Finset.Ico x0 (x0 + 2 ^ n)).filter
        (fun x => (n : ℝ) / logTwoThree ≤ (boolWordWeight (boolParityWordC c n x) : ℝ)) := by
    ext x; simp [survivingAboveC, boolWordWeight_boolParityWordC]
  rw [heq, card_interval_filter_word_eq hc n x0
    (fun w => (n : ℝ) / logTwoThree ≤ (boolWordWeight w : ℝ))]
  have hsub : Finset.univ.filter (fun w : Fin n → Bool =>
        (n : ℝ) / logTwoThree ≤ (boolWordWeight w : ℝ)) ⊆
      Finset.univ.filter (hitsBarrierFrom (2 * t * n) n 0) := by
    intro w hw
    have hw_ge := (Finset.mem_filter.mp hw).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hnot
    have hpos : ∀ {r : ℕ} {v : Fin r → Bool} {a : ℝ} {y : ℤ},
        ¬hitsBarrierFrom a r y v →
        |(y : ℝ) + 2 * (boolWordWeight v : ℝ) - (r : ℝ)| ≤ a := by
      intro r
      induction r with
      | zero =>
        intro v a y hs
        have hy : ¬a < |(y : ℝ)| := by simpa [hitsBarrierFrom] using hs
        have : boolWordWeight v = 0 := by simp [boolWordWeight]
        simpa [this] using le_of_not_gt hy
      | succ r ih =>
        intro v a y hs
        have hdec : ¬a < |(y : ℝ)| ∧
            ¬hitsBarrierFrom a r (y + boolWalkStep (v 0)) (fun i => v i.succ) := by
          simpa [hitsBarrierFrom] using hs
        have hchild := ih hdec.2
        have hwt : (boolWordWeight v : ℝ) =
            (if v 0 then (1 : ℝ) else 0) + (boolWordWeight (fun i => v i.succ) : ℝ) := by
          unfold boolWordWeight
          rw [Fin.sum_univ_succ]
          push_cast
          by_cases h0 : v 0 <;> simp [h0]
        have hst : (boolWalkStep (v 0) : ℝ) = if v 0 then (1 : ℝ) else -1 := by
          by_cases h0 : v 0 <;> simp [h0, boolWalkStep]
        convert hchild using 1
        congr 1
        push_cast
        rw [hwt, hst]
        by_cases h0 : v 0 <;> simp [h0] <;> ring
    have hb := hpos hnot
    rw [Int.cast_zero] at hb
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hgt : 2 * t * (n : ℝ) < 2 * (boolWordWeight w : ℝ) - (n : ℝ) := by
      have h1 : (1 / 2 + t) * (n : ℝ) < (n : ℝ) / logTwoThree := by
        have : 1 / 2 + t < 1 / logTwoThree := by linarith
        have := mul_lt_mul_of_pos_right this hnpos
        simpa [div_eq_mul_inv, mul_comm] using this
      linarith
    have habs : 2 * (boolWordWeight w : ℝ) - (n : ℝ) ≤
        |(0 : ℝ) + 2 * (boolWordWeight w : ℝ) - (n : ℝ)| := by
      simpa using le_abs_self (2 * (boolWordWeight w : ℝ) - (n : ℝ))
    linarith
  have hcard : ((Finset.univ.filter (fun w : Fin n → Bool =>
        (n : ℝ) / logTwoThree ≤ (boolWordWeight w : ℝ))).card : ℝ) ≤
      (barrierHitCount (2 * t * n) n 0 : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcard.trans (barrierHitCount_le_binaryEntropy t n ht0
    (lt_trans htlt cramerDisplacement_lt_half))

/-- Explicit rational upper bound on the Cramér entropy exponent `1 - cramerPowerSavingCeiling < 19 / 20`. -/
theorem one_sub_cramerPowerSavingCeiling_lt_rational :
    1 - cramerPowerSavingCeiling < (19 / 20 : ℝ) := by
  have hb := cramerPowerSavingCeiling_rational_bounds
  linarith [hb.1]

/-- Exact algebraic equivalence between surviving the slope-1 barrier and `2 ^ n <= 3 ^ k`. -/
theorem two_pow_le_three_pow_iff_oddCount_ge (n k : ℕ) :
    2 ^ n ≤ 3 ^ k ↔ (n : ℝ) / logTwoThree ≤ (k : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlt : 0 < logTwoThree := logTwoThree_pos
  rw [div_le_iff₀ hlt]
  constructor
  · intro h
    have hlog : Real.log ((2 : ℝ) ^ n) ≤ Real.log ((3 : ℝ) ^ k) :=
      Real.log_le_log (by positivity) (by exact_mod_cast h)
    rw [Real.log_pow, Real.log_pow] at hlog
    unfold logTwoThree
    rw [mul_div_assoc', le_div_iff₀ hl2]
    linarith
  · intro h
    unfold logTwoThree at h
    rw [mul_div_assoc', le_div_iff₀ hl2] at h
    have hlog : Real.log ((2 : ℝ) ^ n) ≤ Real.log ((3 : ℝ) ^ k) := by
      rw [Real.log_pow, Real.log_pow]; linarith
    have hr : (2 : ℝ) ^ n ≤ (3 : ℝ) ^ k :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog
    exact_mod_cast hr

end PostTaoBridge.OddCIntervalCompressionBase

-- <!-- APAF Bioinformatics | OddCIntervalCompressionBase.lean | Approved | 2027-01-01 -->
