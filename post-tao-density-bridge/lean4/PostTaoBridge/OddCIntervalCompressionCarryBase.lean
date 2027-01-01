/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCIntervalCompressionCore
import PostTaoBridge.OddCTwoLogWuKappa9Adapter

/-!
# Odd-`c` Separated Base-4 Carry, Walsh Block Factorisation & Two-Log Gap (`PT #341`, File 1/2)

Standalone, `MeasureTheory`-free (in theorem statements), `native_decide`-free, `sorryAx`-free
foundation proving unconditionally for all odd `c >= 1` (`3 ∤ c`):
1. Separated base-`4` carry digit extraction (`base4CarryDigit`, `base4DigitAt`,
   `orbitBase4CarryC`), ternary phase modulo `3 ^ k` (`ternaryPhaseC`), and fixed-word translate
   fibres `wordFibreTranslateSet c n x s = {x + q * 2 ^ n | q ∈ [0, 2 ^ s)}`.
2. Exact `2 ^ s`-block Walsh-Fourier character factorisation and orthogonality of
   `nextParityBitsC c n s` on every fixed-word translate fibre (and any disjoint union of such
   fibres): bijection `Fin (2 ^ s) ≃ (Fin s → Bool)`, exact uniform empirical law, vanishing
   non-empty Walsh coefficients, and `tvDistUnif = 0`.
3. Separated-carry decoupling (zero TV discrepancy for non-overlapping bit windows, including
   parity bit `0` vs `base4CarryDigit` bits `[2, 4)`) contrasted with the exact bit-`2` overlap
   collision (`DE-0688` boundary, exact `TV = 1 / 2`) and exact `mod 3 ^ k` `x`-annihilation
   invariance of `ternaryPhaseC` whenever `k <= oddCountC c x n`.
4. Unconditional two-logarithm irrationality-measure carry-gap bridge from `PT #333` (Wu `κ = 9`),
   yielding both `|k * logTwoThree - n| >= c_gap * k ^ (-9)` and
   `|3 ^ k / 2 ^ n - 1| >= c_gap' * k ^ (-9)` for all `n >= 1`, `k >= 1`.

## External Attribution
- `hailstone_trio` / `rStation collatz_518`: uniform interval labelled-image compression framing.
- `PT #333` (`CollatzAnalytic.TwoLogWuPadeKappa9` via `OddCTwoLogWuKappa9Adapter`): unconditional
  Wu `κ = 9` / Baker linear forms in two logarithms.
- Reuses `OddCIntervalCompressionBase` and `OddCIntervalCompressionCore` with zero duplicated
  definitions.

## Scope & Closure Posture
`collatz_conjecture_closed = false`, `unconditional_c_prime_gt_cramer_achieved = false`.
-/

namespace PostTaoBridge.OddCIntervalCompressionCarryBase

open scoped BigOperators Classical
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCShaikParityAndAffineBase
open PostTaoBridge.OddCShaikEnvelopeBase
open PostTaoBridge.OddCIntervalCompressionBase
open PostTaoBridge.OddCIntervalCompressionCore
open PostTaoBridge.OddCTwoLogWuKappa9Adapter

/-! ## 1. Separated Base-4 Carry Digits, Ternary Phase, and Translate Fibres -/

/-- Base-`4` digit at position `k` (bits `[2k, 2k + 2)`). -/
def base4DigitAt (k x : ℕ) : ℕ :=
  (x / 4 ^ k) % 4

/-- Separated base-`4` carry digit `(x / 4) % 4` (bits `[2, 4)`). -/
def base4CarryDigit (x : ℕ) : ℕ :=
  (x / 4) % 4

/-- Separated base-`4` carry digit of `orbitC c n x`. -/
def orbitBase4CarryC (c n x : ℕ) : ℕ :=
  base4CarryDigit (orbitC c n x)

/-- Ternary phase of `orbitC c n x` modulo `3 ^ k`. -/
def ternaryPhaseC (c n k x : ℕ) : ℕ :=
  orbitC c n x % 3 ^ k

/-- Fixed-word translate progression `q ↦ x + q * 2 ^ n`. -/
def wordFibreTranslateSeq (_c n x _s q : ℕ) : ℕ :=
  x + q * 2 ^ n

/-- Fixed `n`-step parity-word translate fibre `{x + q * 2 ^ n | q ∈ [0, 2 ^ s)}`. -/
def wordFibreTranslateSet (c n x s : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ s)).image (wordFibreTranslateSeq c n x s)

theorem base4CarryDigit_eq_base4DigitAt_one (x : ℕ) :
    base4CarryDigit x = base4DigitAt 1 x := by simp [base4CarryDigit, base4DigitAt]
theorem base4DigitAt_lt_four (k x : ℕ) : base4DigitAt k x < 4 := Nat.mod_lt _ (by omega)
theorem base4CarryDigit_lt_four (x : ℕ) : base4CarryDigit x < 4 := Nat.mod_lt _ (by omega)

theorem base4DigitAt_add_mul_pow_two (k x q m : ℕ) (hm : 2 * k + 2 ≤ m) :
    base4DigitAt k (x + q * 2 ^ m) = base4DigitAt k x := by
  unfold base4DigitAt
  have hpow : 2 ^ m = 4 ^ k * 4 * 2 ^ (m - (2 * k + 2)) := by
    have h4 : 4 ^ k = 2 ^ (2 * k) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
    congr 1; omega
  rw [hpow, show x + q * (4 ^ k * 4 * 2 ^ (m - (2 * k + 2))) =
    x + (q * 4 * 2 ^ (m - (2 * k + 2))) * 4 ^ k by ring,
    Nat.add_mul_div_right _ _ (by positivity : 0 < 4 ^ k),
    show q * 4 * 2 ^ (m - (2 * k + 2)) = (q * 2 ^ (m - (2 * k + 2))) * 4 by ring,
    Nat.add_mul_mod_self_right]

theorem base4CarryDigit_add_mul_pow_two (x q m : ℕ) (hm : 4 ≤ m) :
    base4CarryDigit (x + q * 2 ^ m) = base4CarryDigit x := by
  rw [base4CarryDigit_eq_base4DigitAt_one, base4CarryDigit_eq_base4DigitAt_one]
  exact base4DigitAt_add_mul_pow_two 1 x q m hm

theorem wordFibreTranslateSeq_injective (c n x s : ℕ) :
    Function.Injective (wordFibreTranslateSeq c n x s) := by
  intro q1 q2 h
  dsimp [wordFibreTranslateSeq] at h
  have hmul : q1 * 2 ^ n = q2 * 2 ^ n := Nat.add_left_cancel h
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (by omega) n) hmul

theorem wordFibreTranslateSet_card (c n x s : ℕ) :
    (wordFibreTranslateSet c n x s).card = 2 ^ s := by
  unfold wordFibreTranslateSet
  rw [Finset.card_image_of_injective _ (wordFibreTranslateSeq_injective c n x s), Finset.card_range]
theorem wordFibreTranslateSet_nonempty (c n x s : ℕ) :
    (wordFibreTranslateSet c n x s).Nonempty := by
  rw [← Finset.card_pos, wordFibreTranslateSet_card]; exact pow_pos (by omega) s
theorem mem_wordFibreTranslateSet_iff {c n x s y : ℕ} :
    y ∈ wordFibreTranslateSet c n x s ↔ ∃ q < 2 ^ s, y = x + q * 2 ^ n := by
  unfold wordFibreTranslateSet wordFibreTranslateSeq; simp [eq_comm]

theorem wordFibreTranslateSet_subset_Ico (c n x s : ℕ) :
    wordFibreTranslateSet c n x s ⊆ Finset.Ico x (x + 2 ^ (n + s)) := by
  intro y hy
  obtain ⟨q, hq, rfl⟩ := mem_wordFibreTranslateSet_iff.mp hy
  refine Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, ?_⟩
  have hpow : 2 ^ (n + s) = 2 ^ s * 2 ^ n := by rw [pow_add, mul_comm]
  rw [hpow]
  have hlt : q * 2 ^ n < 2 ^ s * 2 ^ n := Nat.mul_lt_mul_of_pos_right hq (pow_pos (by omega) n)
  omega

theorem wordFibreTranslateSet_boolParityWordC_eq {c : ℕ} (hc : c % 2 = 1)
    (n x s : ℕ) {y : ℕ} (hy : y ∈ wordFibreTranslateSet c n x s) :
    boolParityWordC c n y = boolParityWordC c n x := by
  obtain ⟨q, _, rfl⟩ := mem_wordFibreTranslateSet_iff.mp hy
  exact boolParityWordC_add_mul_pow_two hc n x q

/-- Exact disjoint decomposition of `[x0, x0 + 2 ^ (n + s))` into `2 ^ n` fixed-word translate
fibres of size `2 ^ s`. -/
theorem Ico_eq_biUnion_wordFibreTranslateSet (c n x0 s : ℕ) :
    Finset.Ico x0 (x0 + 2 ^ (n + s)) =
      (Finset.Ico x0 (x0 + 2 ^ n)).biUnion (fun x => wordFibreTranslateSet c n x s) := by
  ext y
  simp only [Finset.mem_Ico, Finset.mem_biUnion, mem_wordFibreTranslateSet_iff]
  constructor
  · intro ⟨hlo, hhi⟩
    have hpow_pos : 0 < 2 ^ n := pow_pos (by omega) n
    let r := (y - x0) % 2 ^ n
    let q := (y - x0) / 2 ^ n
    have hr : r < 2 ^ n := Nat.mod_lt _ hpow_pos
    have hdiv : y - x0 = q * 2 ^ n + r := by
      have := Nat.div_add_mod (y - x0) (2 ^ n)
      rw [mul_comm] at this; exact this.symm
    have hq : q < 2 ^ s := by
      have hpow : 2 ^ (n + s) = 2 ^ s * 2 ^ n := by rw [pow_add, mul_comm]
      have hlt : q * 2 ^ n < 2 ^ s * 2 ^ n := by omega
      exact lt_of_mul_lt_mul_right hlt (Nat.zero_le _)
    exact ⟨x0 + r, ⟨by omega, by omega⟩, q, hq, by omega⟩
  · rintro ⟨x, ⟨hx1, hx2⟩, q, hq, rfl⟩
    have hpow : 2 ^ (n + s) = 2 ^ s * 2 ^ n := by rw [pow_add, mul_comm]
    have hle : q * 2 ^ n + 2 ^ n ≤ 2 ^ s * 2 ^ n := by
      have : (q + 1) * 2 ^ n ≤ 2 ^ s * 2 ^ n := Nat.mul_le_mul_right _ hq
      linarith
    exact ⟨by omega, by omega⟩

theorem pairwiseDisjoint_wordFibreTranslateSet (c n x0 s : ℕ) :
    Set.PairwiseDisjoint (Finset.Ico x0 (x0 + 2 ^ n) : Set ℕ)
      (fun x => wordFibreTranslateSet c n x s) := by
  intro x1 hx1 x2 hx2 hne
  change Disjoint (wordFibreTranslateSet c n x1 s) (wordFibreTranslateSet c n x2 s)
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  obtain ⟨q1, _, rfl⟩ := mem_wordFibreTranslateSet_iff.mp hy1
  obtain ⟨q2, _, heq⟩ := mem_wordFibreTranslateSet_iff.mp hy2
  have hb1 := Finset.mem_Ico.mp hx1
  have hb2 := Finset.mem_Ico.mp hx2
  have hmod : x1 ≡ x2 [MOD 2 ^ n] := by
    change x1 % 2 ^ n = x2 % 2 ^ n
    have h1 : (x1 + q1 * 2 ^ n) % 2 ^ n = x1 % 2 ^ n := Nat.add_mul_mod_self_right _ _ _
    have h2 : (x2 + q2 * 2 ^ n) % 2 ^ n = x2 % 2 ^ n := Nat.add_mul_mod_self_right _ _ _
    rw [← h1, heq, h2]
  have hsub : x1 - x0 ≡ x2 - x0 [MOD 2 ^ n] :=
    Nat.ModEq.add_left_cancel' x0 (by rwa [Nat.add_sub_of_le hb1.1, Nat.add_sub_of_le hb2.1])
  have heqx : x1 - x0 = x2 - x0 := hsub.eq_of_lt_of_lt (by omega) (by omega)
  exact hne (by omega)

/-! ## 2. Exact `2 ^ s`-Block Walsh-Fourier Character Factorisation & Orthogonality -/

/-- Exact residue bijection: on every fixed `n`-step parity-word translate fibre of length `2 ^ M`,
`q ↦ orbitC c n (x + q * 2 ^ n) % 2 ^ M` is a bijection on `Fin (2 ^ M)`. -/
theorem orbitC_word_translate_mod_bijective {c : ℕ} (hc : c % 2 = 1) (n x M : ℕ) :
    Function.Bijective (fun q : Fin (2 ^ M) =>
      (⟨orbitC c n (x + q.val * 2 ^ n) % 2 ^ M, Nat.mod_lt _ (pow_pos (by omega) M)⟩ : Fin (2 ^ M))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun q1 q2 h => ?_, rfl⟩
  have hmod : orbitC c n (x + q1.val * 2 ^ n) ≡ orbitC c n (x + q2.val * 2 ^ n) [MOD 2 ^ M] :=
    congrArg Fin.val h
  rw [(orbitC_word_translate_exact hc n x q1.val).1,
    (orbitC_word_translate_exact hc n x q2.val).1] at hmod
  have hmul : q1.val * 3 ^ (oddCountC c x n) ≡ q2.val * 3 ^ (oddCountC c x n) [MOD 2 ^ M] :=
    Nat.ModEq.add_left_cancel' (orbitC c n x) hmod
  have hcop : Nat.Coprime (2 ^ M) (3 ^ (oddCountC c x n)) :=
    (by norm_num : Nat.Coprime 2 3).pow M (oddCountC c x n)
  exact Fin.ext ((hmul.cancel_right_of_coprime hcop).eq_of_lt_of_lt q1.isLt q2.isLt)

/-- Exact `2 ^ s`-block bijection: `q ↦ nextParityBitsC c n s (x + q * 2 ^ n)` is a bijection
`Fin (2 ^ s) → (Fin s → Bool)` for every odd `c >= 1`, `n`, `x`, and `s`. -/
theorem nextParityBitsC_word_translate_bijective {c : ℕ} (hc : c % 2 = 1) (n x s : ℕ) :
    Function.Bijective (fun q : Fin (2 ^ s) => nextParityBitsC c n s (x + q.val * 2 ^ n)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun q1 q2 h => ?_, by simp⟩
  have hmod : orbitC c n (x + q1.val * 2 ^ n) ≡ orbitC c n (x + q2.val * 2 ^ n) [MOD 2 ^ s] :=
    modEq_of_same_parity_prefix_c hc s _ _ fun i hi => by
      have hb := congrFun h ⟨i, hi⟩
      dsimp [nextParityBitsC, boolParityWordC] at hb
      exact congrArg Fin.val (finTwoEquiv.injective hb)
  have hres := (orbitC_word_translate_mod_bijective hc n x s).1 (Fin.ext hmod)
  exact hres

/-- Equivalence `Fin (2 ^ s) ≃ (Fin s → Bool)` induced by `nextParityBitsC` on a word fibre. -/
noncomputable def nextParityBitsFibreEquivC (c : ℕ) (hc : c % 2 = 1) (n x s : ℕ) :
    Fin (2 ^ s) ≃ (Fin s → Bool) :=
  Equiv.ofBijective (fun q : Fin (2 ^ s) => nextParityBitsC c n s (x + q.val * 2 ^ n))
    (nextParityBitsC_word_translate_bijective hc n x s)

/-- On every fixed-word translate fibre, each `v : Fin s → Bool` occurs with exact count `1`. -/
theorem card_wordFibreTranslateSet_filter_nextParityBitsC {c : ℕ} (hc : c % 2 = 1)
    (n x s : ℕ) (v : Fin s → Bool) :
    ((wordFibreTranslateSet c n x s).filter (fun y => nextParityBitsC c n s y = v)).card = 1 := by
  let e := nextParityBitsFibreEquivC c hc n x s
  let q := e.symm v
  have hsing : (wordFibreTranslateSet c n x s).filter (fun y => nextParityBitsC c n s y = v) =
      {x + q.val * 2 ^ n} := by
    ext y
    simp only [Finset.mem_filter, mem_wordFibreTranslateSet_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨q', hq', rfl⟩, hv⟩
      have heq : e ⟨q', hq'⟩ = e q := by
        simpa [e, nextParityBitsFibreEquivC, q] using hv
      have hqv : q' = q.val := congrArg Fin.val (e.injective heq)
      rw [hqv]
    · rintro rfl
      refine ⟨⟨q.val, q.isLt, rfl⟩, ?_⟩
      change e q = v
      exact e.apply_symm_apply v
  rw [hsing, Finset.card_singleton]

/-- Exact uniform empirical law of `nextParityBitsC c n s` on every fixed-word translate fibre. -/
theorem empiricalLaw_wordFibreTranslateSet_nextParityBitsC_eq_unif {c : ℕ} (hc : c % 2 = 1)
    (n x s : ℕ) (v : Fin s → Bool) :
    empiricalLaw (wordFibreTranslateSet c n x s) (nextParityBitsC c n s) v = 1 / (2 : ℝ) ^ s := by
  unfold empiricalLaw
  rw [card_wordFibreTranslateSet_filter_nextParityBitsC hc n x s v,
    wordFibreTranslateSet_card]
  push_cast
  rfl

/-- Exact vanishing of every non-empty Walsh-Fourier coefficient on any uniformly distributed
empirical law on `{0, 1} ^ s`. -/
theorem walshCoeff_eq_zero_of_unif {s : ℕ} {μ : (Fin s → Bool) → ℝ}
    (hμ : ∀ v : Fin s → Bool, μ v = 1 / (2 : ℝ) ^ s)
    {T : Finset (Fin s)} (hT : T.Nonempty) :
    walshCoeff μ T = 0 := by
  unfold walshCoeff
  have : ∑ v : Fin s → Bool, μ v * walshChar T v =
      (1 / (2 : ℝ) ^ s) * ∑ v : Fin s → Bool, walshChar T v := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [hμ v]
  rw [this, sum_walshChar_eq_zero_of_nonempty hT, mul_zero]

theorem tvDistUnif_eq_zero_of_unif {s : ℕ} {μ : (Fin s → Bool) → ℝ}
    (hμ : ∀ v : Fin s → Bool, μ v = 1 / (2 : ℝ) ^ s) :
    tvDistUnif μ = 0 := by
  unfold tvDistUnif
  simp [hμ]

/-- Exact Walsh-Fourier orthogonality on every fixed-word translate fibre: `walshCoeff = 0` for
every `T ≠ ∅`. -/
theorem walshCoeff_wordFibreTranslateSet_nextParityBitsC_eq_zero {c : ℕ} (hc : c % 2 = 1)
    (n x s : ℕ) {T : Finset (Fin s)} (hT : T.Nonempty) :
    walshCoeff (empiricalLaw (wordFibreTranslateSet c n x s) (nextParityBitsC c n s)) T = 0 :=
  walshCoeff_eq_zero_of_unif (empiricalLaw_wordFibreTranslateSet_nextParityBitsC_eq_unif hc n x s) hT

/-- Exact vanishing of the Walsh-Fourier `L^2` energy on every fixed-word translate fibre. -/
theorem walsh_l2_wordFibreTranslateSet_nextParityBitsC_eq_zero {c : ℕ} (hc : c % 2 = 1)
    (n x s : ℕ) :
    ∑ T ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
      (walshCoeff (empiricalLaw (wordFibreTranslateSet c n x s) (nextParityBitsC c n s)) T) ^ 2 = 0 := by
  refine Finset.sum_eq_zero fun T hT => ?_
  have hne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hT)
  rw [walshCoeff_wordFibreTranslateSet_nextParityBitsC_eq_zero hc n x s hne, sq, mul_zero]

/-- Exact zero TV discrepancy of `nextParityBitsC c n s` on every fixed-word translate fibre. -/
theorem tvDistUnif_wordFibreTranslateSet_nextParityBitsC_eq_zero {c : ℕ} (hc : c % 2 = 1)
    (n x s : ℕ) :
    tvDistUnif (empiricalLaw (wordFibreTranslateSet c n x s) (nextParityBitsC c n s)) = 0 :=
  tvDistUnif_eq_zero_of_unif (empiricalLaw_wordFibreTranslateSet_nextParityBitsC_eq_unif hc n x s)

/-- Exact closure of uniform empirical laws under arbitrary nonempty pairwise-disjoint unions:
any disjoint union of uniformly distributed fibres retains an identically uniform empirical law
(hence zero non-empty Walsh coefficients and `TV = 0`). -/
theorem empiricalLaw_biUnion_eq_unif {α : Type*} {s : ℕ}
    {A : Finset α} {F : α → Finset ℕ} {V : ℕ → (Fin s → Bool)}
    (hdisj : Set.PairwiseDisjoint (A : Set α) F)
    (hunif : ∀ a ∈ A, ∀ v : Fin s → Bool,
      ((F a).filter (fun y => V y = v)).card * 2 ^ s = (F a).card)
    (hne : (A.biUnion F).Nonempty) (v : Fin s → Bool) :
    empiricalLaw (A.biUnion F) V v = 1 / (2 : ℝ) ^ s := by
  have hcard_pos : (0 : ℝ) < ((A.biUnion F).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hne
  have hfilt : (A.biUnion F).filter (fun y => V y = v) =
      A.biUnion (fun a => (F a).filter (fun y => V y = v)) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ⟨⟨a, ha, hy⟩, hv⟩ => ⟨a, ha, hy, hv⟩, fun ⟨a, ha, hy, hv⟩ => ⟨⟨a, ha, hy⟩, hv⟩⟩
  have hdisj_f : Set.PairwiseDisjoint (A : Set α) (fun a => (F a).filter (fun y => V y = v)) :=
    fun a ha b hb hab => Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (hdisj ha hb hab)
  have hmul_nat : ((A.biUnion F).filter (fun y => V y = v)).card * 2 ^ s = (A.biUnion F).card := by
    rw [hfilt, Finset.card_biUnion hdisj_f, Finset.card_biUnion hdisj, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a ha => hunif a ha v
  have hmul : (((A.biUnion F).filter (fun y => V y = v)).card : ℝ) * (2 : ℝ) ^ s =
      ((A.biUnion F).card : ℝ) := by exact_mod_cast hmul_nat
  unfold empiricalLaw
  have h2 : (2 : ℝ) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
  rw [div_eq_div_iff hcard_pos.ne' h2]
  linarith

/-- Any nonempty disjoint union of complete `2 ^ s`-translate fibres `wordFibreTranslateSet c n x s`
has exact zero non-empty Walsh coefficients and exact zero TV distance. -/
theorem walsh_and_tv_biUnion_wordFibre_eq_zero {c : ℕ} (hc : c % 2 = 1)
    {n s : ℕ} {B : Finset ℕ}
    (hdisj : Set.PairwiseDisjoint (B : Set ℕ) (fun x => wordFibreTranslateSet c n x s))
    (hB : B.Nonempty) :
    let S := B.biUnion (fun x => wordFibreTranslateSet c n x s)
    (∀ v : Fin s → Bool, empiricalLaw S (nextParityBitsC c n s) v = 1 / (2 : ℝ) ^ s) ∧
    (∑ T ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
      (walshCoeff (empiricalLaw S (nextParityBitsC c n s)) T) ^ 2 = 0) ∧
    tvDistUnif (empiricalLaw S (nextParityBitsC c n s)) = 0 := by
  intro S
  have hSne : S.Nonempty := by
    obtain ⟨b, hb⟩ := hB
    obtain ⟨y, hy⟩ := wordFibreTranslateSet_nonempty c n b s
    exact ⟨y, Finset.mem_biUnion.mpr ⟨b, hb, hy⟩⟩
  have hunif : ∀ v : Fin s → Bool,
      empiricalLaw S (nextParityBitsC c n s) v = 1 / (2 : ℝ) ^ s :=
    empiricalLaw_biUnion_eq_unif hdisj (fun a _ v => by
      rw [card_wordFibreTranslateSet_filter_nextParityBitsC hc n a s v,
        wordFibreTranslateSet_card, one_mul]) hSne
  refine ⟨hunif, ?_, tvDistUnif_eq_zero_of_unif hunif⟩
  refine Finset.sum_eq_zero fun T hT => ?_
  have hne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hT)
  rw [walshCoeff_eq_zero_of_unif hunif hne, sq, mul_zero]

/-! ## 3. Separated-Carry Decoupling, Bit-`2` Overlap (`DE-0688` `TV = 1/2`) & `mod 3 ^ k` Invariance -/

/-- Exact bit-window counting lemma on `Fin (2 ^ (shift + w))`: whenever `k <= shift`, the low
`k`-bit window `a % 2 ^ k` and the separated `w`-bit carry window `(a / 2 ^ shift) % 2 ^ w` are
exactly independent, with every pair `(u, d)` occurring exactly `2 ^ (shift - k)` times. -/
theorem card_separated_bit_windows_eq (k shift w : ℕ) (hks : k ≤ shift)
    (u : Fin (2 ^ k)) (d : Fin (2 ^ w)) :
    ((Finset.univ : Finset (Fin (2 ^ (shift + w)))).filter
      (fun a => a.val % 2 ^ k = u.val ∧ (a.val / 2 ^ shift) % 2 ^ w = d.val)).card =
        2 ^ (shift - k) := by
  let f : Fin (2 ^ (shift - k)) → Fin (2 ^ (shift + w)) := fun t =>
    ⟨u.val + t.val * 2 ^ k + d.val * 2 ^ shift, by
      have h1 : u.val + t.val * 2 ^ k < 2 ^ shift := by
        have hpow : 2 ^ shift = 2 ^ (shift - k) * 2 ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hks]
        rw [hpow]
        have := Nat.mul_le_mul_right (2 ^ k) (Nat.succ_le_of_lt t.isLt)
        have hu := u.isLt
        linarith
      have h2 : 2 ^ (shift + w) = 2 ^ w * 2 ^ shift := by rw [pow_add, mul_comm]
      rw [h2]
      have := Nat.mul_le_mul_right (2 ^ shift) (Nat.succ_le_of_lt d.isLt)
      linarith⟩
  have hfinj : Function.Injective f := fun t1 t2 h => by
    have hv : u.val + t1.val * 2 ^ k + d.val * 2 ^ shift =
        u.val + t2.val * 2 ^ k + d.val * 2 ^ shift := congrArg Fin.val h
    have hmul : t1.val * 2 ^ k = t2.val * 2 ^ k := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (pow_pos (by omega) k) hmul)
  have hpow_sk : 2 ^ shift = 2 ^ (shift - k) * 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hks]
  have himg : (Finset.univ.filter (fun a : Fin (2 ^ (shift + w)) =>
      a.val % 2 ^ k = u.val ∧ (a.val / 2 ^ shift) % 2 ^ w = d.val)) =
      Finset.univ.image f := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hu, hd⟩
      have hlow_lt : a.val % 2 ^ shift < 2 ^ shift := Nat.mod_lt _ (pow_pos (by omega) shift)
      have hdiv_d : a.val / 2 ^ shift = d.val := by
        have hlt : a.val / 2 ^ shift < 2 ^ w := by
          have : a.val < 2 ^ w * 2 ^ shift := by
            simpa [pow_add, mul_comm] using a.isLt
          exact Nat.div_lt_of_lt_mul (by rwa [mul_comm] at this)
        exact (Nat.mod_eq_of_lt hlt).symm.trans hd
      let t_val := (a.val % 2 ^ shift) / 2 ^ k
      have ht_lt : t_val < 2 ^ (shift - k) := by
        have hlt' : a.val % 2 ^ shift < 2 ^ (shift - k) * 2 ^ k := by rwa [← hpow_sk]
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hlt')
      refine ⟨⟨t_val, ht_lt⟩, Fin.ext ?_⟩
      dsimp [f]
      have hu_mod : (a.val % 2 ^ shift) % 2 ^ k = u.val := by
        rw [Nat.mod_mod_of_dvd a.val (pow_dvd_pow 2 hks), hu]
      have hdecomp1 : a.val % 2 ^ shift = u.val + t_val * 2 ^ k := by
        have h1 := Nat.div_add_mod (a.val % 2 ^ shift) (2 ^ k)
        dsimp only [t_val]; rw [mul_comm] at h1; linarith
      have hdecomp2 : a.val = a.val % 2 ^ shift + d.val * 2 ^ shift := by
        have h2 := Nat.div_add_mod a.val (2 ^ shift)
        rw [hdiv_d, mul_comm] at h2; linarith
      linarith
    · rintro ⟨t, rfl⟩
      dsimp [f]
      have hlow_lt : u.val + t.val * 2 ^ k < 2 ^ shift := by
        rw [hpow_sk]
        have := Nat.mul_le_mul_right (2 ^ k) (Nat.succ_le_of_lt t.isLt)
        have hu := u.isLt
        linarith
      constructor
      · rw [hpow_sk, show u.val + t.val * 2 ^ k + d.val * (2 ^ (shift - k) * 2 ^ k) =
          u.val + (t.val + d.val * 2 ^ (shift - k)) * 2 ^ k by ring,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt]
      · rw [Nat.add_mul_div_right _ _ (pow_pos (by omega) shift),
          Nat.div_eq_of_lt hlow_lt, zero_add, Nat.mod_eq_of_lt d.isLt]
  rw [himg, Finset.card_image_of_injective _ hfinj, Finset.card_fin]

private lemma mod_pow_add_div_eq (t shift w : ℕ) :
    (t % 2 ^ (shift + w)) / 2 ^ shift = (t / 2 ^ shift) % 2 ^ w := by
  rw [pow_add, Nat.mod_mul_right_div_self]

/-- Exact separated-carry independence on every fixed-word translate fibre `2 ^ (n + shift + w)`:
whenever `k <= shift`, `(orbitC c n y % 2 ^ k, (orbitC c n y / 2 ^ shift) % 2 ^ w)` factors
exactly as `(1 / 2 ^ k) * (1 / 2 ^ w)`. -/
theorem separated_bit_carry_exact_independence {c : ℕ} (hc : c % 2 = 1)
    (n x k shift w : ℕ) (hks : k ≤ shift) (u : Fin (2 ^ k)) (d : Fin (2 ^ w)) :
    (((wordFibreTranslateSet c n x (shift + w)).filter
      (fun y => orbitC c n y % 2 ^ k = u.val ∧ (orbitC c n y / 2 ^ shift) % 2 ^ w = d.val)).card : ℝ) /
      ((wordFibreTranslateSet c n x (shift + w)).card : ℝ) =
        (1 / (2 : ℝ) ^ k) * (1 / (2 : ℝ) ^ w) := by
  let M := shift + w
  let e : Fin (2 ^ M) ≃ Fin (2 ^ M) :=
    Equiv.ofBijective
      (fun q : Fin (2 ^ M) =>
        (⟨orbitC c n (x + q.val * 2 ^ n) % 2 ^ M, Nat.mod_lt _ (pow_pos (by omega) M)⟩ : Fin (2 ^ M)))
      (orbitC_word_translate_mod_bijective hc n x M)
  have hcard_eq :
      ((wordFibreTranslateSet c n x M).filter
        (fun y => orbitC c n y % 2 ^ k = u.val ∧ (orbitC c n y / 2 ^ shift) % 2 ^ w = d.val)).card =
      ((Finset.univ : Finset (Fin (2 ^ M))).filter
        (fun a => a.val % 2 ^ k = u.val ∧ (a.val / 2 ^ shift) % 2 ^ w = d.val)).card := by
    apply Finset.card_bij
      (fun y _ => ⟨orbitC c n y % 2 ^ M, Nat.mod_lt _ (pow_pos (by omega) M)⟩)
    · intro y hy
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hy).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · change (orbitC c n y % 2 ^ M) % 2 ^ k = u.val
        rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : k ≤ M)), h1]
      · change ((orbitC c n y % 2 ^ M) / 2 ^ shift) % 2 ^ w = d.val
        rw [mod_pow_add_div_eq, Nat.mod_mod, h2]
    · intro y1 hy1 y2 hy2 heq
      obtain ⟨q1, hq1, rfl⟩ := mem_wordFibreTranslateSet_iff.mp (Finset.mem_filter.mp hy1).1
      obtain ⟨q2, hq2, rfl⟩ := mem_wordFibreTranslateSet_iff.mp (Finset.mem_filter.mp hy2).1
      have hqv : q1 = q2 := congrArg Fin.val (e.injective heq : (⟨q1, hq1⟩ : Fin (2 ^ M)) = ⟨q2, hq2⟩)
      rw [hqv]
    · intro a ha
      let q := e.symm a
      have ha_eq : e q = a := e.apply_symm_apply a
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp ha).2
      have hmod : orbitC c n (x + q.val * 2 ^ n) % 2 ^ M = a.val := congrArg Fin.val ha_eq
      have hslice : (orbitC c n (x + q.val * 2 ^ n) % 2 ^ M) / 2 ^ shift =
          (orbitC c n (x + q.val * 2 ^ n) / 2 ^ shift) % 2 ^ w :=
        mod_pow_add_div_eq _ shift w
      have ha_div_lt : a.val / 2 ^ shift < 2 ^ w :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq a.isLt (by dsimp [M]; rw [pow_add]))
      refine ⟨x + q.val * 2 ^ n, Finset.mem_filter.mpr
        ⟨mem_wordFibreTranslateSet_iff.mpr ⟨q.val, q.isLt, rfl⟩, ?_, ?_⟩, ha_eq⟩
      · rw [← Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : k ≤ M)), hmod, h1]
      · rw [← hslice, hmod, ← Nat.mod_eq_of_lt ha_div_lt, h2]
  rw [hcard_eq, card_separated_bit_windows_eq k shift w hks u d, wordFibreTranslateSet_card]
  push_cast
  have h2 : (2 : ℝ) ^ (shift + w) = (2 : ℝ) ^ (shift - k) * (2 : ℝ) ^ k * (2 : ℝ) ^ w := by
    rw [← pow_add, Nat.sub_add_cancel hks, ← pow_add]
  rw [h2]
  field_simp [pow_ne_zero (shift - k) (by norm_num : (2 : ℝ) ≠ 0),
    pow_ne_zero k (by norm_num : (2 : ℝ) ≠ 0), pow_ne_zero w (by norm_num : (2 : ℝ) ≠ 0)]

/-- Specialisation: parity bit `0` (`orbitC c n y % 2`) and the separated base-`4` carry digit
`orbitBase4CarryC c n y` (bits `[2, 4)`) are exactly independent (`1 / 8 = (1 / 2) * (1 / 4)`)
on every `2 ^ (n + 4)`-translate fibre for every odd `c >= 1`, `n`, and `x`. -/
theorem parity_bit0_and_base4Carry_independent {c : ℕ} (hc : c % 2 = 1)
    (n x : ℕ) (b : Fin 2) (d : Fin 4) :
    (((wordFibreTranslateSet c n x 4).filter
      (fun y => orbitC c n y % 2 = b.val ∧ orbitBase4CarryC c n y = d.val)).card : ℝ) /
      ((wordFibreTranslateSet c n x 4).card : ℝ) = (1 / 2 : ℝ) * (1 / 4 : ℝ) := by
  have h := separated_bit_carry_exact_independence hc n x 1 2 2 (by omega) b d
  have h1 : (1 / (2 : ℝ) ^ 1) * (1 / (2 : ℝ) ^ 2) = (1 / 2 : ℝ) * (1 / 4 : ℝ) := by norm_num
  rw [h1] at h
  exact h

/-- Joint pair encoding into `Fin 2 → Bool` for the bit-`2` overlap boundary (`DE-0688`). -/
def bit2OverlapJointC (c n y : ℕ) : Fin 2 → Bool :=
  fun i => if i.val = 0 then ((orbitC c n y / 4) % 2 == 1)
    else (orbitBase4CarryC c n y % 2 == 1)

/-- At every state divisible by `4`, parity bit `2` of `nextParityBitsC c 0 3` equals the low bit
of `base4CarryDigit` (explicit deterministic bit-`2` overlap). -/
theorem bit2_overlap_eq_base4Carry_mod_two (c y : ℕ) (hy4 : y % 4 = 0) :
    nextParityBitsC c 0 3 y ⟨2, by omega⟩ = (base4CarryDigit y % 2 == 1) := by
  have hy0 : y % 2 = 0 := by omega
  have h1 : orbitC c 1 y = y / 2 := by
    simp [orbitC_succ, orbitC_zero, collatzShortcutC_of_even hy0]
  have hy2 : (y / 2) % 2 = 0 := by omega
  have h2 : orbitC c 2 y = y / 4 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, orbitC_succ, h1, collatzShortcutC_of_even hy2]
    omega
  have hbit : (parityBitC c y 2 : ℕ) = base4CarryDigit y % 2 := by
    simp only [parityBitC, h2, base4CarryDigit, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]
  dsimp [nextParityBitsC, boolParityWordC]
  rw [orbitC_zero]
  rcases Nat.mod_two_eq_zero_or_one (base4CarryDigit y) with h0 | h1b
  · have hp0 : parityBitC c y 2 = ⟨0, by omega⟩ := Fin.ext (hbit.trans h0)
    rw [hp0, h0]; rfl
  · have hp1 : parityBitC c y 2 = ⟨1, by omega⟩ := Fin.ext (hbit.trans h1b)
    rw [hp1, h1b]; rfl

/-- **Exact `DE-0688` Bit-`2` Overlap Collision (`TV = 1 / 2`)**:
For every odd `c >= 1`, every `n`, and every `x`, the joint empirical law of bit `2` of
`orbitC c n y` and the low bit of `orbitBase4CarryC c n y` over `wordFibreTranslateSet c n x 3`
has exact total variation distance `1 / 2` from the uniform product law on `{0, 1} ^ 2`. -/
theorem bit2_overlap_joint_tv_eq_half {c : ℕ} (hc : c % 2 = 1) (n x : ℕ) :
    tvDistUnif (empiricalLaw (wordFibreTranslateSet c n x 3) (bit2OverlapJointC c n)) =
      (1 / 2 : ℝ) := by
  have hcard_bit : ∀ b : Bool,
      ((wordFibreTranslateSet c n x 3).filter
        (fun y => ((orbitC c n y / 4) % 2 == 1) = b)).card = 4 := by
    intro b
    let u : Fin 2 := if b then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have heq_pred : ∀ y, ((orbitC c n y / 4) % 2 == 1) = b ↔
        (orbitC c n y / 4) % 2 = u.val := by
      intro y
      rcases Nat.mod_two_eq_zero_or_one (orbitC c n y / 4) with h | h <;>
        cases b <;> simp [u, h]
    have hcard_eq : ((wordFibreTranslateSet c n x 3).filter
        (fun y => (orbitC c n y / 4) % 2 = u.val)).card =
        ((Finset.univ : Finset (Fin (2 ^ 3))).filter
          (fun a => (a.val / 4) % 2 = u.val)).card := by
      have hbij := orbitC_word_translate_mod_bijective hc n x 3
      apply Finset.card_bij
        (fun y _ => ⟨orbitC c n y % 8, Nat.mod_lt _ (by omega)⟩)
      · intro y hy
        have h := (Finset.mem_filter.mp hy).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change ((orbitC c n y % 8) / 4) % 2 = u.val
        have : (orbitC c n y % 8) / 4 = (orbitC c n y / 4) % 2 := by
          rw [show (8 : ℕ) = 4 * 2 by norm_num, Nat.mod_mul_right_div_self]
        rw [this, Nat.mod_mod, h]
      · intro y1 hy1 y2 hy2 heq
        obtain ⟨q1, hq1, rfl⟩ := mem_wordFibreTranslateSet_iff.mp (Finset.mem_filter.mp hy1).1
        obtain ⟨q2, hq2, rfl⟩ := mem_wordFibreTranslateSet_iff.mp (Finset.mem_filter.mp hy2).1
        have hqeq : (⟨q1, hq1⟩ : Fin (2 ^ 3)) = ⟨q2, hq2⟩ := hbij.1 heq
        have hqv : q1 = q2 := congrArg Fin.val hqeq
        rw [hqv]
      · intro a ha
        obtain ⟨q, hq⟩ := hbij.2 a
        refine ⟨x + q.val * 2 ^ n, Finset.mem_filter.mpr ⟨?_, ?_⟩, hq⟩
        · exact mem_wordFibreTranslateSet_iff.mpr ⟨q.val, q.isLt, rfl⟩
        · have hv := congrArg Fin.val hq
          change orbitC c n (x + q.val * 2 ^ n) % 8 = a.val at hv
          have ha2 := (Finset.mem_filter.mp ha).2
          have : (orbitC c n (x + q.val * 2 ^ n) % 8) / 4 =
              (orbitC c n (x + q.val * 2 ^ n) / 4) % 2 := by
            rw [show (8 : ℕ) = 4 * 2 by norm_num, Nat.mod_mul_right_div_self]
          rw [← Nat.mod_mod ((orbitC c n (x + q.val * 2 ^ n) / 4)) 2, ← this, hv, ha2]
    have hfilt_eq : (wordFibreTranslateSet c n x 3).filter
        (fun y => ((orbitC c n y / 4) % 2 == 1) = b) =
        (wordFibreTranslateSet c n x 3).filter (fun y => (orbitC c n y / 4) % 2 = u.val) := by
      ext y; simp [heq_pred y]
    rw [hfilt_eq, hcard_eq]
    have h4 : ∀ u0 : Fin 2,
        ((Finset.univ : Finset (Fin (2 ^ 3))).filter (fun a => (a.val / 4) % 2 = u0.val)).card = 4 := by
      decide
    exact h4 u
  have hlaw : ∀ v : Fin 2 → Bool,
      empiricalLaw (wordFibreTranslateSet c n x 3) (bit2OverlapJointC c n) v =
        if v 0 = v 1 then (1 / 2 : ℝ) else 0 := by
    intro v
    have heq_joint : ∀ y, (bit2OverlapJointC c n y = v) ↔
        (v 0 = v 1 ∧ ((orbitC c n y / 4) % 2 == 1) = v 0) := by
      intro y
      have hsame : orbitBase4CarryC c n y % 2 = (orbitC c n y / 4) % 2 := by
        unfold orbitBase4CarryC base4CarryDigit
        exact Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)
      constructor
      · intro hv
        have h0 := congrFun hv ⟨0, by omega⟩
        have h1 := congrFun hv ⟨1, by omega⟩
        dsimp [bit2OverlapJointC] at h0 h1
        rw [hsame] at h1
        exact ⟨h0.symm.trans h1, h0⟩
      · rintro ⟨h01, h0⟩
        funext i
        fin_cases i
        · dsimp [bit2OverlapJointC]; exact h0
        · dsimp [bit2OverlapJointC]; rw [hsame]; exact h0.trans h01
    unfold empiricalLaw
    by_cases hv : v 0 = v 1
    · have hf : (wordFibreTranslateSet c n x 3).filter (fun y => bit2OverlapJointC c n y = v) =
          (wordFibreTranslateSet c n x 3).filter
            (fun y => ((orbitC c n y / 4) % 2 == 1) = v 0) := by
        ext y; simp [heq_joint y, hv]
      rw [hf, hcard_bit (v 0), wordFibreTranslateSet_card]
      simp [hv]; norm_num
    · have hf : (wordFibreTranslateSet c n x 3).filter (fun y => bit2OverlapJointC c n y = v) = ∅ := by
        ext y; simp [heq_joint y, hv]
      rw [hf, Finset.card_empty, Nat.cast_zero, zero_div]
      simp only [hv, ↓reduceIte]
  unfold tvDistUnif
  have hsum : ∑ v : Fin 2 → Bool,
      |empiricalLaw (wordFibreTranslateSet c n x 3) (bit2OverlapJointC c n) v - 1 / (2 : ℝ) ^ 2| = 1 := by
    let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
      { toFun := fun p i => if i.val = 0 then p.1 else p.2
        invFun := fun v => (v 0, v 1)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun v => by funext i; fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e]
    have hterm_eq : ∀ p : Bool × Bool,
        |empiricalLaw (wordFibreTranslateSet c n x 3) (bit2OverlapJointC c n) (e p) - 1 / (2 : ℝ) ^ 2| =
          (1 / 4 : ℝ) := fun p => by
      rw [hlaw (e p)]
      change |(if p.1 = p.2 then (1 / 2 : ℝ) else 0) - 1 / (2 : ℝ) ^ 2| = 1 / 4
      cases p.1 <;> cases p.2 <;> norm_num
    rw [Finset.sum_congr rfl fun p _ => hterm_eq p]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
    norm_num
  rw [hsum]
  norm_num

/-- Exact `mod 3 ^ k` `x`-annihilation invariance along fixed-word translates:
`ternaryPhaseC c n k (x + q * 2 ^ n) = ternaryPhaseC c n k x` whenever `k <= oddCountC c x n`. -/
theorem ternaryPhaseC_word_translate_eq {c : ℕ} (hc : c % 2 = 1)
    (n x q k : ℕ) (hk : k ≤ oddCountC c x n) :
    ternaryPhaseC c n k (x + q * 2 ^ n) = ternaryPhaseC c n k x := by
  unfold ternaryPhaseC
  rw [(orbitC_word_translate_exact hc n x q).1]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  rw [hd, pow_add, show orbitC c n x + q * (3 ^ k * 3 ^ d) =
    orbitC c n x + (q * 3 ^ d) * 3 ^ k by ring, Nat.add_mul_mod_self_right]

/-- Stronger word-level `x`-annihilation: ANY two starts `x, y` sharing the same `n`-step parity
word have identical `ternaryPhaseC c n k` whenever `k <= oddCountC c x n`. -/
theorem ternaryPhaseC_eq_of_same_word {c n x y k : ℕ} (hc : c % 2 = 1)
    (hw : boolParityWordC c n x = boolParityWordC c n y) (hk : k ≤ oddCountC c x n) :
    ternaryPhaseC c n k x = ternaryPhaseC c n k y := by
  have hs := exact_affine_same_word_scaled_c hc hw
  have hmod : 2 ^ n * orbitC c n x ≡ 2 ^ n * orbitC c n y [MOD 3 ^ k] := by
    have hdvd : 3 ^ k ∣ 3 ^ (oddCountC c x n) := pow_dvd_pow 3 hk
    have h1 : (2 ^ n * orbitC c n x + 3 ^ (oddCountC c x n) * y) % 3 ^ k =
        (2 ^ n * orbitC c n x) % 3 ^ k := by
      obtain ⟨t, ht⟩ := hdvd
      rw [ht, show 2 ^ n * orbitC c n x + 3 ^ k * t * y =
        2 ^ n * orbitC c n x + (t * y) * 3 ^ k by ring, Nat.add_mul_mod_self_right]
    have h2 : (2 ^ n * orbitC c n y + 3 ^ (oddCountC c x n) * x) % 3 ^ k =
        (2 ^ n * orbitC c n y) % 3 ^ k := by
      obtain ⟨t, ht⟩ := hdvd
      rw [ht, show 2 ^ n * orbitC c n y + 3 ^ k * t * x =
        2 ^ n * orbitC c n y + (t * x) * 3 ^ k by ring, Nat.add_mul_mod_self_right]
    change (2 ^ n * orbitC c n x) % 3 ^ k = (2 ^ n * orbitC c n y) % 3 ^ k
    rw [← h1, hs, h2]
  have hcop : Nat.Coprime (2 ^ n) (3 ^ k) := (by norm_num : Nat.Coprime 2 3).pow n k
  exact hmod.cancel_left_of_coprime hcop.symm

/-! ## 4. Two-Logarithm Separated-Carry Lower Bound Bridge (`PT #333` Wu `κ = 9`) -/

/-- Elementary lower bound `|(exp u) - 1| >= (1 / 2) * min |u| 1` for all `u : ℝ`. -/
theorem abs_exp_sub_one_ge_half_min (u : ℝ) :
    (1 / 2 : ℝ) * min |u| 1 ≤ |Real.exp u - 1| := by
  by_cases hu : 0 ≤ u
  · have h1 : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
    rw [abs_of_nonneg hu, abs_of_nonneg (by linarith)]
    linarith [min_le_left u 1]
  · push Not at hu
    set t : ℝ := -u
    have ht : 0 < t := by linarith
    have heq : |Real.exp u - 1| = 1 - Real.exp (-t) := by
      rw [show u = -t by ring, abs_of_neg (by linarith [Real.exp_lt_one_iff.mpr (by linarith : -t < 0)])]
      ring
    rw [show |u| = t by rw [abs_of_neg hu], heq]
    by_cases ht1 : 1 ≤ t
    · have hexp1 : (2 : ℝ) ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      have hinv : Real.exp (-t) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) hexp1
      linarith [min_le_right t 1]
    · push Not at ht1
      have hexpt : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      have hinv : Real.exp (-t) ≤ (1 + t)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ (by linarith) hexpt
      have hfrac : t / 2 ≤ 1 - (1 + t)⁻¹ := by
        have hpos : 0 < 1 + t := by linarith
        have : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp [hpos.ne']; ring
        rw [this, div_le_div_iff₀ (by norm_num) hpos]
        nlinarith
      linarith [min_le_left t 1]

theorem twoLog_carry_exponent_gap_kappa9 :
    ∃ c_gap : ℝ, 0 < c_gap ∧ ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      c_gap * (k : ℝ) ^ (-(9 : ℝ)) ≤ |(k : ℝ) * logTwoThree - (n : ℝ)| := by
  obtain ⟨c_irr, hc_pos, hbound⟩ := log2_3_irrationality_measure_9_uncond
  exact ⟨c_irr, hc_pos, fun n k _ hk => by simpa [logTwoThree] using hbound k hk (n : ℤ)⟩
theorem twoLog_dyadic_ternary_ratio_gap_kappa9 :
    ∃ c_gap' : ℝ, 0 < c_gap' ∧ ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      c_gap' * (k : ℝ) ^ (-(9 : ℝ)) ≤ |(3 : ℝ) ^ k / (2 : ℝ) ^ n - 1| := by
  obtain ⟨c_gap, hc_pos, hgap⟩ := twoLog_carry_exponent_gap_kappa9
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c_gap' : ℝ := (1 / 2 : ℝ) * min (c_gap * Real.log 2) 1
  have hc' : 0 < c_gap' := by dsimp [c_gap']; positivity
  refine ⟨c_gap', hc', fun n k hn hk => ?_⟩
  let u : ℝ := ((k : ℝ) * logTwoThree - (n : ℝ)) * Real.log 2
  have hexp_u : Real.exp u = (3 : ℝ) ^ k / (2 : ℝ) ^ n := by
    have hu_eq : u = (k : ℝ) * Real.log 3 - (n : ℝ) * Real.log 2 := by
      dsimp only [u]; unfold logTwoThree; field_simp [hl2.ne']
    rw [hu_eq, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 3), Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hu_ge : c_gap * Real.log 2 * (k : ℝ) ^ (-(9 : ℝ)) ≤ |u| := by
    have h1 := hgap n k hn hk; dsimp only [u]; rw [abs_mul, abs_of_pos hl2]; nlinarith
  have hk_rpow_le1 : (k : ℝ) ^ (-(9 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk) (by norm_num)
  have hmin : c_gap' * (k : ℝ) ^ (-(9 : ℝ)) ≤ (1 / 2 : ℝ) * min |u| 1 := by
    dsimp only [c_gap']; rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (by norm_num)
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hu_ge
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (by linarith)
  rw [← hexp_u]; exact hmin.trans (abs_exp_sub_one_ge_half_min u)
theorem twoLog_abs_scale_gap_kappa9 :
    ∃ c_gap' : ℝ, 0 < c_gap' ∧ ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      c_gap' * (k : ℝ) ^ (-(9 : ℝ)) * (2 : ℝ) ^ n ≤ |(3 : ℝ) ^ k - (2 : ℝ) ^ n| := by
  obtain ⟨c_gap', hc', hgap'⟩ := twoLog_dyadic_ternary_ratio_gap_kappa9
  refine ⟨c_gap', hc', fun n k hn hk => ?_⟩
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h := mul_le_mul_of_nonneg_right (hgap' n k hn hk) h2pos.le
  have heq : |(3 : ℝ) ^ k / (2 : ℝ) ^ n - 1| * (2 : ℝ) ^ n = |(3 : ℝ) ^ k - (2 : ℝ) ^ n| := by
    calc |(3 : ℝ) ^ k / (2 : ℝ) ^ n - 1| * (2 : ℝ) ^ n
        = |(3 : ℝ) ^ k / (2 : ℝ) ^ n - 1| * |(2 : ℝ) ^ n| := by rw [abs_of_pos h2pos]
      _ = |((3 : ℝ) ^ k / (2 : ℝ) ^ n - 1) * (2 : ℝ) ^ n| := (abs_mul _ _).symm
      _ = |(3 : ℝ) ^ k - (2 : ℝ) ^ n| := by rw [sub_mul, div_mul_cancel₀ _ h2pos.ne', one_mul]
  rwa [heq] at h

end PostTaoBridge.OddCIntervalCompressionCarryBase

-- <!-- APAF Bioinformatics | OddCIntervalCompressionCarryBase.lean | Approved | 2027-01-01 -->
