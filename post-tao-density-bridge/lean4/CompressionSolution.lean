/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import PostTaoBridge.OddCIntervalCompressionBase
import PostTaoBridge.OddCIntervalCompressionCore
import PostTaoBridge.OddCIntervalCompressionCarryBase
import PostTaoBridge.OddCIntervalCompressionSuperCramerCore
import PostTaoBridge.OddCIntervalCompressionNonAlignedBase
import PostTaoBridge.OddCIntervalCompressionNonAlignedCore

/-!
# Zero-`sorry` Solution Bridge for Paper 4 (`CompressionSolution`)

Discharges every theorem in the Mathlib-only contract `CompressionChallenge.lean` via thin
definitional bridges to `PostTaoBridge.OddCIntervalCompression*` (`PT #340` to `PT #342`), with
zero `sorry`, zero `native_decide`, zero `set_option maxHeartbeats`, zero `MeasureTheory`, zero
top-level `open Classical`, and permitted axioms `["propext", "Quot.sound", "Classical.choice"]`.

Credits `hailstone_trio` (`rStation collatz_518`) for the analytic interval-compression and
sublinear `U(n)` framework. Closure posture: `collatz_conjecture_closed = false`,
`unconditional_c_prime_gt_cramer_achieved = false`.

Note: `#print axioms` is omitted intentionally; `lake comparator` and transient
`lake env lean --stdin` checks enforce `permitted_axioms` independently.
-/

namespace CompressionChallenge

open scoped BigOperators

private lemma textbook_cramer_eq_ceiling :
    let p : ℝ := Real.log 2 / Real.log 3
    1 + (p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2 =
      PostTaoBridge.OddCSharpCramerFixedBarrierCore.cramerPowerSavingCeiling := by
  dsimp only
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hl3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'
  unfold PostTaoBridge.OddCSharpCramerFixedBarrierCore.cramerPowerSavingCeiling
    PostTaoBridge.OddCSharpCramerFixedBarrierCore.cramerFixedBarrierCeiling
    PostTaoBridge.OddCShaikEntropyBarrierBase.binaryBarrierRate
    PostTaoBridge.OddCShaikEnvelopeBase.logTwoThree
    Real.binEntropy
  have hp : 1 / 2 + (1 / (Real.log 3 / Real.log 2) - 1 / 2) = Real.log 2 / Real.log 3 := by
    field_simp [hl2, hl3]
    ring
  rw [hp, Real.log_inv, Real.log_inv]
  field_simp [hl2]
  ring

private lemma textbook_p_eq_inv_logTwoThree :
    Real.log 2 / Real.log 3 = 1 / PostTaoBridge.OddCShaikEnvelopeBase.logTwoThree :=
  PostTaoBridge.OddCIntervalCompressionBase.one_div_logTwoThree_eq.symm

private lemma decide_mod_two_eq_finTwoEquiv (m : ℕ) :
    decide (m % 2 = 1) = finTwoEquiv (⟨m % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h, finTwoEquiv]

private lemma word_eq_boolParityWordC (c n x : ℕ) :
    (fun i : Fin n =>
      decide ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i.val] x % 2 = 1)) =
      PostTaoBridge.OddCShaikParityAndAffineBase.boolParityWordC c n x := by
  funext i
  exact decide_mod_two_eq_finTwoEquiv
    (PostTaoBridge.OddCShaikParityAndAffineBase.orbitC c i.val x)

private lemma oddCount_eq_oddCountC (c x k : ℕ) :
    (∑ i ∈ Finset.range k,
      (fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i] x % 2) =
      PostTaoBridge.OddCShaikParityAndAffineBase.oddCountC c x k := rfl

private lemma ncard_set_eq_finset_card {α : Type*} (s : Set α) (t : Finset α)
    (h : ∀ x, x ∈ s ↔ x ∈ t) : s.ncard = t.card := by
  have hst : s = (t : Set α) := Set.ext h
  rw [hst, Set.ncard_coe_finset]

private lemma ncard_image_eq_labelledImageCountOnC (c h : ℕ) (S : Set ℕ) (F : Finset ℕ)
    (hSF : ∀ x, x ∈ S ↔ x ∈ F) :
    ({z : ℕ × ℕ | ∃ x ∈ S, z = ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[h] x,
      ∑ i ∈ Finset.range h,
        (fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i] x % 2)}).ncard =
      PostTaoBridge.OddCIntervalCompressionBase.labelledImageCountOnC c h F := by
  apply ncard_set_eq_finset_card
  intro z
  simp only [PostTaoBridge.OddCIntervalCompressionBase.labelledImageOnC,
    PostTaoBridge.OddCIntervalCompressionBase.labelledPairC, Finset.mem_image, hSF]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩

private lemma emp_eq_empiricalLaw {s : ℕ} (S : Set ℕ) (F : Finset ℕ)
    (hSF : ∀ x, x ∈ S ↔ x ∈ F) (V W : ℕ → (Fin s → Bool)) (hVW : ∀ x, V x = W x) :
    (fun v : Fin s → Bool =>
      (({y : ℕ | y ∈ S ∧ V y = v}).ncard : ℝ) / (S.ncard : ℝ)) =
      PostTaoBridge.OddCIntervalCompressionCore.empiricalLaw F W := by
  funext v
  unfold PostTaoBridge.OddCIntervalCompressionCore.empiricalLaw
  have hF : S.ncard = F.card := ncard_set_eq_finset_card S F hSF
  have hFv : ({y : ℕ | y ∈ S ∧ V y = v}).ncard = (@Finset.filter ℕ (fun y => W y = v)
      (Classical.decPred _) F).card := by
    apply ncard_set_eq_finset_card
    intro y
    simp only [Set.mem_ofPred_eq, Finset.mem_filter, hSF, hVW]
  have hinst : @Finset.filter ℕ (fun y => W y = v) (Classical.decPred _) F =
      @Finset.filter ℕ (fun y => W y = v) _ F := by
    ext y; simp
  rw [hF, hFv, hinst]

private lemma mem_fibre_iff_wordFibreTranslateSet (c n x s y : ℕ) :
    y ∈ {y : ℕ | ∃ q : ℕ, q < 2 ^ s ∧ y = x + q * 2 ^ n} ↔
      y ∈ PostTaoBridge.OddCIntervalCompressionCarryBase.wordFibreTranslateSet c n x s := by
  rw [PostTaoBridge.OddCIntervalCompressionCarryBase.mem_wordFibreTranslateSet_iff]
  rfl

private lemma mem_multiChunk_iff (c n J x0 : ℕ) (shift : ℕ → ℝ) (x : ℕ) :
    x ∈ {x : ℕ | x0 ≤ x ∧ x < x0 + 2 ^ n ∧ ∀ j : ℕ, 1 ≤ j → j ≤ J →
      ((n * j : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - shift j ≤
        (∑ i ∈ Finset.range (n * j),
          (fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i] x % 2 : ℕ)} ↔
      x ∈ PostTaoBridge.OddCIntervalCompressionCore.multiChunkSurvivingC c n J x0 shift := by
  rw [textbook_p_eq_inv_logTwoThree]
  simp only [Set.mem_ofPred_eq, PostTaoBridge.OddCIntervalCompressionCore.multiChunkSurvivingC,
    Finset.mem_filter, Finset.mem_Ico, mul_one_div, oddCount_eq_oddCountC]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

private lemma nextBits_eq_nextParityBitsC (c h s y : ℕ) :
    (fun i : Fin s =>
      decide ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i.val]
        ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[h] y) % 2 = 1)) =
      PostTaoBridge.OddCIntervalCompressionCore.nextParityBitsC c h s y :=
  word_eq_boolParityWordC c s (PostTaoBridge.OddCShaikParityAndAffineBase.orbitC c h y)

/-- **Theorem 1 (`PT #340`, Parity-Word Single-Arc Translate Bijection & Affine Shift):**
For every odd `c >= 1`, every length `n`, and every translate base `x0`, offsets in
`[x0, x0 + 2^n)` biject onto `{0, 1}^n` via their `n`-step parity word, shifting `x` by
`q * 2^n` shifts `shortcut^[n] x` by `q * 3^(oddCount x n)` with unchanged odd count, and any
two starts sharing an `n`-step parity word satisfy the exact affine relation. Credits
`hailstone_trio` (`collatz_518`). -/
theorem odd_c_parity_word_interval_bijection_and_translate_shift :
    ∀ c : ℕ, c % 2 = 1 →
      let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2
      let oddCount : ℕ → ℕ → ℕ := fun x k => ∑ i ∈ Finset.range k, shortcut^[i] x % 2
      (∀ n x0 : ℕ, Function.Bijective (fun r : Fin (2 ^ n) =>
        (fun i : Fin n => decide (shortcut^[i.val] (x0 + r.val) % 2 = 1)))) ∧
      (∀ n x q : ℕ,
        shortcut^[n] (x + q * 2 ^ n) = shortcut^[n] x + q * 3 ^ (oddCount x n) ∧
        oddCount (x + q * 2 ^ n) n = oddCount x n) ∧
      (∀ n x y : ℕ,
        (fun i : Fin n => decide (shortcut^[i.val] x % 2 = 1)) =
          (fun i : Fin n => decide (shortcut^[i.val] y % 2 = 1)) →
        2 ^ n * shortcut^[n] x + 3 ^ (oddCount x n) * y =
          2 ^ n * shortcut^[n] y + 3 ^ (oddCount x n) * x) := by
  intro c hc
  dsimp only
  refine ⟨fun n x0 => ?_, fun n x q => ?_, fun n x y hw => ?_⟩
  · have hfun : (fun r : Fin (2 ^ n) =>
        (fun i : Fin n =>
          decide ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i.val]
            (x0 + r.val) % 2 = 1))) =
        PostTaoBridge.OddCIntervalCompressionBase.intervalParityWordC c n x0 := by
      funext r
      exact word_eq_boolParityWordC c n (x0 + r.val)
    rw [hfun]
    exact PostTaoBridge.OddCIntervalCompressionBase.intervalParityWordC_bijective hc n x0
  · exact PostTaoBridge.OddCIntervalCompressionBase.orbitC_word_translate_exact hc n x q
  · rw [word_eq_boolParityWordC c n x, word_eq_boolParityWordC c n y] at hw
    exact PostTaoBridge.OddCIntervalCompressionBase.exact_affine_same_word_scaled_c hc hw

/-- **Theorem 2 (`PT #340`, Uniform-in-Translate Depth-Shifted Cramér Interval Compression):**
For every odd `c >= 1` with `3 ∤ c`, every chunk size `n`, every depth `J >= 1`, every translate
`x0`, and every barrier shift profile with `0 ≤ shift 1`, the horizon-`(n * J)` labelled image
`(shortcut^[n * J] x, oddCount x (n * J))` of the surviving subset of `[x0, x0 + 2^n)` is
bounded uniformly in `x0` and `J` by `2^(shift 1) * 2^((1 - cStar) * n)`, where
`cStar = 1 - h_2(1 / log_2 3)`. Includes the unconditional `2^n` cap and concrete `c = 1, 5`
non-vacuity witnesses. Credits `hailstone_trio` (`collatz_518`). -/
theorem odd_c_depth_shifted_cramer_interval_compression_uniform :
    let p : ℝ := Real.log 2 / Real.log 3
    let cStar : ℝ := 1 + (p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2
    (∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2
      let oddCount : ℕ → ℕ → ℕ := fun x k => ∑ i ∈ Finset.range k, shortcut^[i] x % 2
      ∀ n J x0 : ℕ, 1 ≤ J → ∀ shift : ℕ → ℝ, 0 ≤ shift 1 →
        let S : Set ℕ := {x : ℕ | x0 ≤ x ∧ x < x0 + 2 ^ n ∧
          ∀ j : ℕ, 1 ≤ j → j ≤ J →
            ((n * j : ℕ) : ℝ) * p - shift j ≤ (oddCount x (n * j) : ℝ)}
        (({z : ℕ × ℕ | ∃ x ∈ S, z = (shortcut^[n * J] x, oddCount x (n * J))}).ncard : ℝ) ≤
          (2 : ℝ) ^ (shift 1) * (2 : ℝ) ^ ((1 - cStar) * (n : ℝ))) ∧
    (∀ c h x0 n : ℕ,
      let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2
      let oddCount : ℕ → ℕ → ℕ := fun x k => ∑ i ∈ Finset.range k, shortcut^[i] x % 2
      ({z : ℕ × ℕ | ∃ x : ℕ, x0 ≤ x ∧ x < x0 + 2 ^ n ∧
        z = (shortcut^[h] x, oddCount x h)}).ncard ≤ 2 ^ n) ∧
    ((fun n => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)^[2] 1 = 1 ∧
      (fun n => if n % 2 = 0 then n / 2 else (3 * n + 5) / 2)^[5] 19 = 19) := by
  dsimp only
  refine ⟨fun c hc hc3 n J x0 hJ shift hshift1 => ?_, fun c h x0 n => ?_, ?_⟩
  · have hnc := ncard_image_eq_labelledImageCountOnC c (n * J) _
      (PostTaoBridge.OddCIntervalCompressionCore.multiChunkSurvivingC c n J x0 shift)
      (mem_multiChunk_iff c n J x0 shift)
    rw [hnc, textbook_cramer_eq_ceiling]
    exact PostTaoBridge.OddCIntervalCompressionCore.multiChunk_interval_compression_cramer_uniform
      hc hc3 n J x0 hJ shift hshift1
  · have hnc := ncard_image_eq_labelledImageCountOnC c h (Set.Ico x0 (x0 + 2 ^ n))
      (Finset.Ico x0 (x0 + 2 ^ n)) (fun x => by simp [Finset.mem_Ico, Set.mem_Ico])
    have heq : {z : ℕ × ℕ | ∃ x : ℕ, x0 ≤ x ∧ x < x0 + 2 ^ n ∧
        z = ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[h] x,
          ∑ i ∈ Finset.range h,
            (fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i] x % 2)} =
      {z : ℕ × ℕ | ∃ x ∈ Set.Ico x0 (x0 + 2 ^ n),
        z = ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[h] x,
          ∑ i ∈ Finset.range h,
            (fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i] x % 2)} := by
      ext z; simp [Set.mem_Ico, and_assoc]
    rw [heq, hnc]
    exact PostTaoBridge.OddCIntervalCompressionBase.labelledImageCountC_le_two_pow c h x0 n
  · exact PostTaoBridge.OddCIntervalCompressionCore.pt340_nonvacuity_and_sharpness_witnesses.2.2.2.2.2

/-- **Theorem 3 (`PT #341`, Separated Base-`4` Carry Independence vs. Bit-`2` Overlap Wall):**
On fixed-word translate fibres `{x + q * 2^n | q < 2^m}`, any separated bit windows
`y % 2^k` and `(y / 2^shift) % 2^w` (`k ≤ shift`) factor exactly as `(1 / 2^k) * (1 / 2^w)`
(specialised to parity bit `0` and the base-`4` carry digit `(y / 4) % 4`, exact `1 / 8`),
whereas overlapping bit `2` with the low bit of `(y / 4) % 4` produces exact total variation
distance `1 / 2` from uniform on `{0, 1}^2` for every odd `c >= 1`, `n`, and `x`. Credits
`hailstone_trio` (`collatz_518`). -/
theorem odd_c_separated_base4_carry_independence_and_bit2_wall :
    ∀ c : ℕ, c % 2 = 1 →
      let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2
      let tvUnif2 : ((Fin 2 → Bool) → ℝ) → ℝ :=
        fun μ => (1 / 2 : ℝ) * ∑ v : Fin 2 → Bool, |μ v - 1 / (2 : ℝ) ^ 2|
      (∀ n x k shift w : ℕ, k ≤ shift → ∀ u : Fin (2 ^ k), ∀ d : Fin (2 ^ w),
        let F : Set ℕ := {y : ℕ | ∃ q : ℕ, q < 2 ^ (shift + w) ∧ y = x + q * 2 ^ n}
        (({y : ℕ | y ∈ F ∧ shortcut^[n] y % 2 ^ k = u.val ∧
          (shortcut^[n] y / 2 ^ shift) % 2 ^ w = d.val}).ncard : ℝ) / (F.ncard : ℝ) =
          (1 / (2 : ℝ) ^ k) * (1 / (2 : ℝ) ^ w)) ∧
      (∀ n x : ℕ, ∀ b : Fin 2, ∀ d : Fin 4,
        let F4 : Set ℕ := {y : ℕ | ∃ q : ℕ, q < 2 ^ 4 ∧ y = x + q * 2 ^ n}
        (({y : ℕ | y ∈ F4 ∧ shortcut^[n] y % 2 = b.val ∧
          (shortcut^[n] y / 4) % 4 = d.val}).ncard : ℝ) / (F4.ncard : ℝ) =
          (1 / 2 : ℝ) * (1 / 4 : ℝ)) ∧
      (∀ n x : ℕ,
        let F3 : Set ℕ := {y : ℕ | ∃ q : ℕ, q < 2 ^ 3 ∧ y = x + q * 2 ^ n}
        let joint : ℕ → (Fin 2 → Bool) := fun y i =>
          if i.val = 0 then ((shortcut^[n] y / 4) % 2 == 1)
          else (((shortcut^[n] y / 4) % 4) % 2 == 1)
        let emp : (Fin 2 → Bool) → ℝ := fun v =>
          (({y : ℕ | y ∈ F3 ∧ joint y = v}).ncard : ℝ) / (F3.ncard : ℝ)
        tvUnif2 emp = 1 / 2) ∧
      (∀ y : ℕ, y % 4 = 0 →
        decide (shortcut^[2] y % 2 = 1) = (((y / 4) % 4) % 2 == 1)) := by
  intro c hc
  dsimp only
  refine ⟨fun n x k shift w hks u d => ?_, fun n x b d => ?_, fun n x => ?_, fun y hy4 => ?_⟩
  · have hF := ncard_set_eq_finset_card _
      (PostTaoBridge.OddCIntervalCompressionCarryBase.wordFibreTranslateSet c n x (shift + w))
      (mem_fibre_iff_wordFibreTranslateSet c n x (shift + w))
    have hnum := ncard_set_eq_finset_card
      {y : ℕ | y ∈ {y : ℕ | ∃ q : ℕ, q < 2 ^ (shift + w) ∧ y = x + q * 2 ^ n} ∧
        (fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[n] y % 2 ^ k = u.val ∧
        ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[n] y / 2 ^ shift) % 2 ^ w = d.val}
      (@Finset.filter ℕ
        (fun y => PostTaoBridge.OddCShaikParityAndAffineBase.orbitC c n y % 2 ^ k = u.val ∧
          (PostTaoBridge.OddCShaikParityAndAffineBase.orbitC c n y / 2 ^ shift) % 2 ^ w = d.val)
        _
        (PostTaoBridge.OddCIntervalCompressionCarryBase.wordFibreTranslateSet c n x (shift + w)))
      (fun y => by
        rw [Finset.mem_filter]
        exact and_congr (mem_fibre_iff_wordFibreTranslateSet c n x (shift + w) y) Iff.rfl)
    rw [hnum, hF]
    exact PostTaoBridge.OddCIntervalCompressionCarryBase.separated_bit_carry_exact_independence
      hc n x k shift w hks u d
  · have hF := ncard_set_eq_finset_card _
      (PostTaoBridge.OddCIntervalCompressionCarryBase.wordFibreTranslateSet c n x 4)
      (mem_fibre_iff_wordFibreTranslateSet c n x 4)
    have hnum := ncard_set_eq_finset_card
      {y : ℕ | y ∈ {y : ℕ | ∃ q : ℕ, q < 2 ^ 4 ∧ y = x + q * 2 ^ n} ∧
        (fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[n] y % 2 = b.val ∧
        ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[n] y / 4) % 4 = d.val}
      (@Finset.filter ℕ
        (fun y => PostTaoBridge.OddCShaikParityAndAffineBase.orbitC c n y % 2 = b.val ∧
          PostTaoBridge.OddCIntervalCompressionCarryBase.orbitBase4CarryC c n y = d.val)
        _
        (PostTaoBridge.OddCIntervalCompressionCarryBase.wordFibreTranslateSet c n x 4))
      (fun y => by
        rw [Finset.mem_filter]
        exact and_congr (mem_fibre_iff_wordFibreTranslateSet c n x 4 y) Iff.rfl)
    rw [hnum, hF]
    exact PostTaoBridge.OddCIntervalCompressionCarryBase.parity_bit0_and_base4Carry_independent
      hc n x b d
  · have hemp := emp_eq_empiricalLaw _
      (PostTaoBridge.OddCIntervalCompressionCarryBase.wordFibreTranslateSet c n x 3)
      (mem_fibre_iff_wordFibreTranslateSet c n x 3)
      (fun y i =>
        if i.val = 0 then (((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[n] y / 4) % 2 == 1)
        else ((((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[n] y / 4) % 4) % 2 == 1))
      (PostTaoBridge.OddCIntervalCompressionCarryBase.bit2OverlapJointC c n)
      (fun _ => rfl)
    simp_rw [congrFun hemp]
    exact PostTaoBridge.OddCIntervalCompressionCarryBase.bit2_overlap_joint_tv_eq_half hc n x
  · have h := PostTaoBridge.OddCIntervalCompressionCarryBase.bit2_overlap_eq_base4Carry_mod_two c y hy4
    exact (decide_mod_two_eq_finTwoEquiv
      (PostTaoBridge.OddCShaikParityAndAffineBase.orbitC c 2 y)).trans h

/-- **Theorem 4 (`PT #341`, Mod-`3^k` Ternary-Phase Invariance, Wu `kappa = 9` Gap, & `U(n)/n -> 0`):**
For every odd `c >= 1`, any two starts sharing an `n`-step parity word (and in particular every
fixed-word translate `x + q * 2^n`) have identical `shortcut^[n] y % 3^k` whenever
`k ≤ oddCount x n`. Unconditionally, `|3^k / 2^n - 1| ≥ c_gap * k^(-9)` (Wu `kappa = 9`,
`PT #333`), and the `collatz_518` scale `U(n) = log n / log (200 * (log n + 2)^2)` satisfies
`U(n) / n -> 0` as `n -> ∞` (no exponent gain above `cStar`). Credits `hailstone_trio`
(`collatz_518`). -/
theorem odd_c_ternary_phase_invariance_kappa9_and_u_sublinear :
    (∀ c : ℕ, c % 2 = 1 →
      let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2
      let oddCount : ℕ → ℕ → ℕ := fun x k => ∑ i ∈ Finset.range k, shortcut^[i] x % 2
      (∀ n x q k : ℕ, k ≤ oddCount x n →
        shortcut^[n] (x + q * 2 ^ n) % 3 ^ k = shortcut^[n] x % 3 ^ k) ∧
      (∀ n x y k : ℕ,
        (fun i : Fin n => decide (shortcut^[i.val] x % 2 = 1)) =
          (fun i : Fin n => decide (shortcut^[i.val] y % 2 = 1)) →
        k ≤ oddCount x n →
        shortcut^[n] x % 3 ^ k = shortcut^[n] y % 3 ^ k)) ∧
    (∃ cGap : ℝ, 0 < cGap ∧ ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      cGap * (k : ℝ) ^ (-(9 : ℝ)) ≤ |(3 : ℝ) ^ k / (2 : ℝ) ^ n - 1|) ∧
    (Filter.Tendsto
      (fun n : ℕ =>
        (Real.log (n : ℝ) / Real.log (200 * (Real.log (n : ℝ) + 2) ^ 2)) / (n : ℝ))
      Filter.atTop (nhds 0)) := by
  refine ⟨fun c hc => ?_,
    PostTaoBridge.OddCIntervalCompressionCarryBase.twoLog_dyadic_ternary_ratio_gap_kappa9,
    PostTaoBridge.OddCIntervalCompressionSuperCramerCore.tendsto_uCollatz518_div_nat_zero⟩
  dsimp only
  refine ⟨fun n x q k hk =>
    PostTaoBridge.OddCIntervalCompressionCarryBase.ternaryPhaseC_word_translate_eq hc n x q k hk,
    fun n x y k hw hk => ?_⟩
  rw [word_eq_boolParityWordC c n x, word_eq_boolParityWordC c n y] at hw
  exact PostTaoBridge.OddCIntervalCompressionCarryBase.ternaryPhaseC_eq_of_same_word hc hw hk

/-- **Theorem 5 (`PT #340` to `PT #341`, Fibre-Aligned Super-Cramér & Walsh-Fourier TV Interface):**
1. On every fixed-word translate fibre of size `2^s`, all nonempty Walsh-Fourier coefficients
   and the total variation distance from uniform of the next `s` parity bits vanish identically.
2. Unconditional fibre-aligned multi-block super-Cramér compression contracts by
   `2^(-(cStar * r * s)) < 1` on the fibre-saturated surviving set `S0`.
3. Conditional Walsh-Fourier `L^2` to super-Cramér TV upgrade interface: if
   `∑_{T ≠ ∅} (walshCoeff μ T)^2 ≤ 4 * delta^2` on `multiChunkSurvivingC` for
   `0 ≤ delta < 1 - 2^(-(cStar * s))`, then the `(n * J + s)`-step labelled image contracts by
   `2^(-(cStar * s)) + delta < 1`. Credits `hailstone_trio` (`collatz_518`). -/
theorem odd_c_fibre_aligned_super_cramer_and_walsh_tv_interface :
    let p : ℝ := Real.log 2 / Real.log 3
    let cStar : ℝ := 1 + (p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2
    let walshChar : {s : ℕ} → Finset (Fin s) → (Fin s → Bool) → ℝ :=
      fun T v => ∏ i ∈ T, if v i then (-1 : ℝ) else 1
    let walshCoeff : {s : ℕ} → ((Fin s → Bool) → ℝ) → Finset (Fin s) → ℝ :=
      fun g T => ∑ v : Fin _ → Bool, g v * walshChar T v
    let tvUnif : {s : ℕ} → ((Fin s → Bool) → ℝ) → ℝ :=
      fun {s} μ => (1 / 2 : ℝ) * ∑ v : Fin s → Bool, |μ v - 1 / (2 : ℝ) ^ s|
    (∀ c : ℕ, c % 2 = 1 →
      let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2
      ∀ n x s : ℕ,
        let F : Set ℕ := {y : ℕ | ∃ q : ℕ, q < 2 ^ s ∧ y = x + q * 2 ^ n}
        let nextBits : ℕ → (Fin s → Bool) := fun y i =>
          decide (shortcut^[i.val] (shortcut^[n] y) % 2 = 1)
        let emp : (Fin s → Bool) → ℝ := fun v =>
          (({y : ℕ | y ∈ F ∧ nextBits y = v}).ncard : ℝ) / (F.ncard : ℝ)
        (∀ T : Finset (Fin s), T.Nonempty → walshCoeff emp T = 0) ∧
        tvUnif emp = 0) ∧
    (∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2
      let oddCount : ℕ → ℕ → ℕ := fun x k => ∑ i ∈ Finset.range k, shortcut^[i] x % 2
      ∀ n J r s x0 : ℕ, 1 ≤ J → 1 ≤ r → 1 ≤ s → ∀ shift : ℕ → ℝ, 0 ≤ shift 1 →
        let B : Set ℕ := {x : ℕ | x0 ≤ x ∧ x < x0 + 2 ^ n ∧
          ∀ j : ℕ, 1 ≤ j → j ≤ J →
            ((n * j : ℕ) : ℝ) * p - shift j ≤ (oddCount x (n * j) : ℝ)}
        let S0 : Set ℕ := {y : ℕ | ∃ x ∈ B, ∃ q : ℕ, q < 2 ^ (r * s) ∧ y = x + q * 2 ^ (n * J)}
        let Sr : Set ℕ := {y : ℕ | y ∈ S0 ∧ ∀ i : ℕ, i < r →
          (s : ℝ) * p ≤ (oddCount (shortcut^[n * J + i * s] y) s : ℝ)}
        (2 : ℝ) ^ (-(cStar * ((r * s : ℕ) : ℝ))) < 1 ∧
        (({z : ℕ × ℕ | ∃ y ∈ Sr,
          z = (shortcut^[n * J + r * s] y, oddCount y (n * J + r * s))}).ncard : ℝ) ≤
          (2 : ℝ) ^ (-(cStar * ((r * s : ℕ) : ℝ))) * (S0.ncard : ℝ) ∧
        (S0.ncard : ℝ) ≤
          (2 : ℝ) ^ ((r * s : ℕ) : ℝ) *
            ((2 : ℝ) ^ (shift 1) * (2 : ℝ) ^ ((1 - cStar) * (n : ℝ)))) ∧
    (∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2
      let oddCount : ℕ → ℕ → ℕ := fun x k => ∑ i ∈ Finset.range k, shortcut^[i] x % 2
      ∀ n J s x0 : ℕ, 1 ≤ J → ∀ shift : ℕ → ℝ, 0 ≤ shift 1 →
        ∀ delta : ℝ, 0 ≤ delta → delta < 1 - (2 : ℝ) ^ (-(cStar * (s : ℝ))) →
        let S : Set ℕ := {x : ℕ | x0 ≤ x ∧ x < x0 + 2 ^ n ∧
          ∀ j : ℕ, 1 ≤ j → j ≤ J →
            ((n * j : ℕ) : ℝ) * p - shift j ≤ (oddCount x (n * j) : ℝ)}
        let nextBits : ℕ → (Fin s → Bool) := fun y i =>
          decide (shortcut^[i.val] (shortcut^[n * J] y) % 2 = 1)
        let emp : (Fin s → Bool) → ℝ := fun v =>
          (({y : ℕ | y ∈ S ∧ nextBits y = v}).ncard : ℝ) / (S.ncard : ℝ)
        (S.Nonempty →
          ∑ T ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
            (walshCoeff emp T) ^ 2 ≤ 4 * delta ^ 2) →
        (2 : ℝ) ^ (-(cStar * (s : ℝ))) + delta < 1 ∧
        (({z : ℕ × ℕ | ∃ x ∈ S, (s : ℝ) * p ≤ (oddCount (shortcut^[n * J] x) s : ℝ) ∧
          z = (shortcut^[n * J + s] x, oddCount x (n * J + s))}).ncard : ℝ) ≤
          ((2 : ℝ) ^ (-(cStar * (s : ℝ))) + delta) *
            ((2 : ℝ) ^ (shift 1) * (2 : ℝ) ^ ((1 - cStar) * (n : ℝ)))) := by
  dsimp only
  refine ⟨fun c hc n x s => ?_, fun c hc hc3 n J r s x0 hJ hr hs shift hshift1 => ?_,
    fun c hc hc3 n J s x0 hJ shift hshift1 delta hδ0 hδlt hwalsh => ?_⟩
  · have hemp := emp_eq_empiricalLaw _
      (PostTaoBridge.OddCIntervalCompressionCarryBase.wordFibreTranslateSet c n x s)
      (mem_fibre_iff_wordFibreTranslateSet c n x s)
      (fun y i =>
        decide ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i.val]
          ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[n] y) % 2 = 1))
      (PostTaoBridge.OddCIntervalCompressionCore.nextParityBitsC c n s)
      (nextBits_eq_nextParityBitsC c n s)
    simp_rw [congrFun hemp]
    exact ⟨fun T hT =>
        PostTaoBridge.OddCIntervalCompressionCarryBase.walshCoeff_wordFibreTranslateSet_nextParityBitsC_eq_zero
          hc n x s hT,
      PostTaoBridge.OddCIntervalCompressionCarryBase.tvDistUnif_wordFibreTranslateSet_nextParityBitsC_eq_zero
        hc n x s⟩
  · let B_fin := PostTaoBridge.OddCIntervalCompressionCore.multiChunkSurvivingC c n J x0 shift
    let S0_fin := PostTaoBridge.OddCIntervalCompressionSuperCramerCore.fibreSaturatedSet c (n * J) (r * s) B_fin
    let Sr_fin := @Finset.filter ℕ
      (fun x => ∀ i : ℕ, i < r →
        (s : ℝ) / PostTaoBridge.OddCShaikEnvelopeBase.logTwoThree ≤
          (PostTaoBridge.OddCShaikParityAndAffineBase.oddCountC c
            (PostTaoBridge.OddCShaikParityAndAffineBase.orbitC c (n * J + i * s) x) s : ℝ))
      (Classical.decPred _) S0_fin
    have hS0_mem : ∀ y,
        y ∈ {y : ℕ | ∃ x ∈ {x : ℕ | x0 ≤ x ∧ x < x0 + 2 ^ n ∧
          ∀ j : ℕ, 1 ≤ j → j ≤ J →
            ((n * j : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - shift j ≤
              (∑ i ∈ Finset.range (n * j),
                (fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i] x % 2 : ℕ)},
          ∃ q : ℕ, q < 2 ^ (r * s) ∧ y = x + q * 2 ^ (n * J)} ↔ y ∈ S0_fin := fun y => by
      simp only [Set.mem_ofPred_eq, S0_fin,
        PostTaoBridge.OddCIntervalCompressionSuperCramerCore.fibreSaturatedSet,
        Finset.mem_biUnion, B_fin]
      exact exists_congr fun x => and_congr (mem_multiChunk_iff c n J x0 shift x)
        (mem_fibre_iff_wordFibreTranslateSet c (n * J) x (r * s) y)
    have hSr_mem : ∀ y,
        y ∈ {y : ℕ | y ∈ {y : ℕ | ∃ x ∈ {x : ℕ | x0 ≤ x ∧ x < x0 + 2 ^ n ∧
          ∀ j : ℕ, 1 ≤ j → j ≤ J →
            ((n * j : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - shift j ≤
              (∑ i ∈ Finset.range (n * j),
                (fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i] x % 2 : ℕ)},
          ∃ q : ℕ, q < 2 ^ (r * s) ∧ y = x + q * 2 ^ (n * J)} ∧
          ∀ i : ℕ, i < r → (s : ℝ) * (Real.log 2 / Real.log 3) ≤
            (∑ j ∈ Finset.range s,
              (fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[j]
                ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[n * J + i * s] y) % 2 : ℕ)} ↔
          y ∈ Sr_fin := fun y => by
      simp only [Set.mem_ofPred_eq, Sr_fin, Finset.mem_filter]
      refine and_congr (hS0_mem y) ?_
      rw [textbook_p_eq_inv_logTwoThree]
      simp only [mul_one_div, oddCount_eq_oddCountC]
      rfl
    have hS0_card := ncard_set_eq_finset_card _ S0_fin hS0_mem
    have hSr_img := ncard_image_eq_labelledImageCountOnC c (n * J + r * s) _ Sr_fin hSr_mem
    have hSr_eq : @Finset.filter ℕ
        (fun x => ∀ i : ℕ, i < r →
          (s : ℝ) / PostTaoBridge.OddCShaikEnvelopeBase.logTwoThree ≤
            (PostTaoBridge.OddCShaikParityAndAffineBase.oddCountC c
              (PostTaoBridge.OddCShaikParityAndAffineBase.orbitC c (n * J + i * s) x) s : ℝ))
        (Classical.decPred _) S0_fin =
      @Finset.filter ℕ
        (fun x => ∀ i : ℕ, i < r →
          (s : ℝ) / PostTaoBridge.OddCShaikEnvelopeBase.logTwoThree ≤
            (PostTaoBridge.OddCShaikParityAndAffineBase.oddCountC c
              (PostTaoBridge.OddCShaikParityAndAffineBase.orbitC c (n * J + i * s) x) s : ℝ))
        _ S0_fin := by ext y; simp
    rw [hS0_card, hSr_img, textbook_cramer_eq_ceiling]
    have hres :=
      PostTaoBridge.OddCIntervalCompressionSuperCramerCore.unconditional_superCramer_multiblock_aligned
        hc hc3 n J r s x0 hJ hr hs shift hshift1
    simpa only [Sr_fin, hSr_eq] using hres
  · let S_fin := PostTaoBridge.OddCIntervalCompressionCore.multiChunkSurvivingC c n J x0 shift
    let Sf_fin := @Finset.filter ℕ
      (fun x => (s : ℝ) / PostTaoBridge.OddCShaikEnvelopeBase.logTwoThree ≤
        (PostTaoBridge.OddCShaikParityAndAffineBase.oddCountC c
          (PostTaoBridge.OddCShaikParityAndAffineBase.orbitC c (n * J) x) s : ℝ))
      (Classical.decPred _) S_fin
    have hemp := emp_eq_empiricalLaw _ S_fin (mem_multiChunk_iff c n J x0 shift)
      (fun y i =>
        decide ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i.val]
          ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[n * J] y) % 2 = 1))
      (PostTaoBridge.OddCIntervalCompressionCore.nextParityBitsC c (n * J) s)
      (nextBits_eq_nextParityBitsC c (n * J) s)
    rw [textbook_cramer_eq_ceiling] at hδlt ⊢
    have hwalsh' : S_fin.Nonempty →
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
          (PostTaoBridge.OddCIntervalCompressionCore.walshCoeff
            (PostTaoBridge.OddCIntervalCompressionCore.empiricalLaw S_fin
              (PostTaoBridge.OddCIntervalCompressionCore.nextParityBitsC c (n * J) s)) T) ^ 2 ≤
          4 * delta ^ 2 := by
      intro hne
      have hne_set : ({x : ℕ | x0 ≤ x ∧ x < x0 + 2 ^ n ∧
          ∀ j : ℕ, 1 ≤ j → j ≤ J →
            ((n * j : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - shift j ≤
              (∑ i ∈ Finset.range (n * j),
                (fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i] x % 2 : ℕ)}).Nonempty := by
        obtain ⟨x, hx⟩ := hne
        exact ⟨x, (mem_multiChunk_iff c n J x0 shift x).mpr hx⟩
      have hw := hwalsh hne_set
      simp_rw [congrFun hemp] at hw
      exact hw
    have hres :=
      PostTaoBridge.OddCIntervalCompressionCore.conditional_superCramer_upgrade_from_walsh_uniform
        hc hc3 n J s x0 hJ shift hshift1 hδ0 hδlt hwalsh'
    have hSf_mem : ∀ x,
        x ∈ {x : ℕ | (x0 ≤ x ∧ x < x0 + 2 ^ n ∧
          ∀ j : ℕ, 1 ≤ j → j ≤ J →
            ((n * j : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - shift j ≤
              (∑ i ∈ Finset.range (n * j),
                (fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i] x % 2 : ℕ)) ∧
          (s : ℝ) * (Real.log 2 / Real.log 3) ≤
            (∑ i ∈ Finset.range s,
              (fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i]
                ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[n * J] x) % 2 : ℕ)} ↔
          x ∈ Sf_fin := fun x => by
      simp only [Set.mem_ofPred_eq, Sf_fin, Finset.mem_filter]
      refine and_congr (mem_multiChunk_iff c n J x0 shift x) ?_
      rw [textbook_p_eq_inv_logTwoThree]
      simp only [mul_one_div, oddCount_eq_oddCountC]
      rfl
    have himg := ncard_image_eq_labelledImageCountOnC c (n * J + s) _ Sf_fin hSf_mem
    have heq_set : {z : ℕ × ℕ | ∃ x ∈ {x : ℕ | x0 ≤ x ∧ x < x0 + 2 ^ n ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ J →
          ((n * j : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - shift j ≤
            (∑ i ∈ Finset.range (n * j),
              (fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i] x % 2 : ℕ)},
        (s : ℝ) * (Real.log 2 / Real.log 3) ≤
          (∑ i ∈ Finset.range s,
            (fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i]
              ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[n * J] x) % 2 : ℕ) ∧
        z = ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[n * J + s] x,
          ∑ i ∈ Finset.range (n * J + s),
            (fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i] x % 2)} =
      {z : ℕ × ℕ | ∃ x ∈ {x : ℕ | (x0 ≤ x ∧ x < x0 + 2 ^ n ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ J →
          ((n * j : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - shift j ≤
            (∑ i ∈ Finset.range (n * j),
              (fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i] x % 2 : ℕ)) ∧
        (s : ℝ) * (Real.log 2 / Real.log 3) ≤
          (∑ i ∈ Finset.range s,
            (fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i]
              ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[n * J] x) % 2 : ℕ)},
        z = ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[n * J + s] x,
          ∑ i ∈ Finset.range (n * J + s),
            (fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i] x % 2)} := by
      ext z; simp [and_assoc]
    rw [heq_set, himg]
    have hSf_eq : Sf_fin = @Finset.filter ℕ
        (fun x => (s : ℝ) / PostTaoBridge.OddCShaikEnvelopeBase.logTwoThree ≤
          (PostTaoBridge.OddCShaikParityAndAffineBase.oddCountC c
            (PostTaoBridge.OddCShaikParityAndAffineBase.orbitC c (n * J) x) s : ℝ))
        _ S_fin := by ext x; simp [Sf_fin]
    rw [hSf_eq]
    exact hres

/-- **Theorem 6 (`PT #342`, Non-Aligned Interval Extreme-Point Remainder & `4.0x` Threshold):**
For every odd `c >= 1`, all `n, s, x0`, and `m > 0`, letting `L = 2^(n + s)` and `R = m mod L`:
1. The empirical total variation distance of the next `s` parity bits on `[x0, x0 + m)` satisfies
   `tvUnif ≤ exactExtreme ≤ smoothConcave ≤ L / (4 * m)` and `smoothConcave ≤ R / m`, where
   `smoothConcave = R * (L - R) / (m * L)`.
2. The `(n + s)`-step labelled image of the barrier-surviving subset obeys the same monotone
   chain, collapsing to zero remainder when `L ∣ m`.
3. The threshold `thr342 = L / (4 * (1 - 2^(-(cStar * s))))` achieves an exact `4.0x` reduction
   over `PT #341`'s threshold while guaranteeing strict contraction above `thr342`.
4. Exact sharpness (`ratio = 1`, `tvUnif = exactExtreme = (1 - 1 / 2^s) / m`) holds universally
   at `R = 1` and `R = L - 1`, verified concretely for `c = 1, 5, 7` at `n = 2, s = 2, x0 = 1`
   with `m = 17, 31`, together with the `m = 100` threshold-separation witness. Credits
   `hailstone_trio` (`collatz_518`). -/
theorem odd_c_nonaligned_interval_extreme_remainder_and_fourfold_threshold :
    let p : ℝ := Real.log 2 / Real.log 3
    let cStar : ℝ := 1 + (p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2
    let tvUnif : {s : ℕ} → ((Fin s → Bool) → ℝ) → ℝ :=
      fun {s} μ => (1 / 2 : ℝ) * ∑ v : Fin s → Bool, |μ v - 1 / (2 : ℝ) ^ s|
    let exactExt : ℕ → ℕ → ℕ → ℝ := fun n s m =>
      let R := m % 2 ^ (n + s)
      let mu := (R : ℝ) / (2 : ℝ) ^ s
      (((R / 2 ^ n : ℕ) : ℝ) * ((2 : ℝ) ^ n - mu) + max (((R % 2 ^ n : ℕ) : ℝ) - mu) 0) / (m : ℝ)
    let smoothConc : ℕ → ℕ → ℕ → ℝ := fun n s m =>
      let L := (2 : ℝ) ^ (n + s)
      let R := ((m % 2 ^ (n + s) : ℕ) : ℝ)
      R * (L - R) / ((m : ℝ) * L)
    let thr341 : ℕ → ℕ → ℝ := fun n s =>
      (2 : ℝ) ^ (n + s) / (1 - (2 : ℝ) ^ (-(cStar * (s : ℝ))))
    let thr342 : ℕ → ℕ → ℝ := fun n s => thr341 n s / 4
    (∀ c : ℕ, c % 2 = 1 →
      let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2
      let oddCount : ℕ → ℕ → ℕ := fun x k => ∑ i ∈ Finset.range k, shortcut^[i] x % 2
      ∀ n s x0 m : ℕ, 0 < m →
        let I : Set ℕ := {x : ℕ | x0 ≤ x ∧ x < x0 + m}
        let nextBits : ℕ → (Fin s → Bool) := fun y i =>
          decide (shortcut^[i.val] (shortcut^[n] y) % 2 = 1)
        let emp : (Fin s → Bool) → ℝ := fun v =>
          (({y : ℕ | y ∈ I ∧ nextBits y = v}).ncard : ℝ) / (I.ncard : ℝ)
        let imgCard : ℝ := (({z : ℕ × ℕ | ∃ x ∈ I,
          (s : ℝ) * p ≤ (oddCount (shortcut^[n] x) s : ℝ) ∧
          z = (shortcut^[n + s] x, oddCount x (n + s))}).ncard : ℝ)
        tvUnif emp ≤ exactExt n s m ∧
        exactExt n s m ≤ smoothConc n s m ∧
        smoothConc n s m ≤ (2 : ℝ) ^ (n + s) / (4 * (m : ℝ)) ∧
        smoothConc n s m ≤ ((m % 2 ^ (n + s) : ℕ) : ℝ) / (m : ℝ) ∧
        imgCard ≤ ((2 : ℝ) ^ (-(cStar * (s : ℝ))) + exactExt n s m) * (m : ℝ) ∧
        (2 ^ (n + s) ∣ m → exactExt n s m = 0 ∧ tvUnif emp = 0) ∧
        ((m % 2 ^ (n + s) = 1 ∨ m % 2 ^ (n + s) = 2 ^ (n + s) - 1) →
          tvUnif emp = exactExt n s m ∧ exactExt n s m = (1 - 1 / (2 : ℝ) ^ s) / (m : ℝ))) ∧
    ((∀ n s : ℕ, thr341 n s = 4 * thr342 n s) ∧
      (∀ n s m : ℕ, 1 ≤ s → thr342 n s < (m : ℝ) →
        (2 : ℝ) ^ (-(cStar * (s : ℝ))) + (2 : ℝ) ^ (n + s) / (4 * (m : ℝ)) < 1 ∧
        (2 : ℝ) ^ (-(cStar * (s : ℝ))) + smoothConc n s m < 1 ∧
        (2 : ℝ) ^ (-(cStar * (s : ℝ))) + exactExt n s m < 1)) ∧
    ((∀ c ∈ ({1, 5, 7} : Finset ℕ),
      let shortcut : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2
      let nextBits : ℕ → (Fin 2 → Bool) := fun y i =>
        decide (shortcut^[i.val] (shortcut^[2] y) % 2 = 1)
      let emp17 : (Fin 2 → Bool) → ℝ := fun v =>
        (({y : ℕ | 1 ≤ y ∧ y < 1 + 17 ∧ nextBits y = v}).ncard : ℝ) /
          (({y : ℕ | 1 ≤ y ∧ y < 1 + 17}).ncard : ℝ)
      let emp31 : (Fin 2 → Bool) → ℝ := fun v =>
        (({y : ℕ | 1 ≤ y ∧ y < 1 + 31 ∧ nextBits y = v}).ncard : ℝ) /
          (({y : ℕ | 1 ≤ y ∧ y < 1 + 31}).ncard : ℝ)
      tvUnif emp17 = exactExt 2 2 17 ∧ exactExt 2 2 17 = (1 - 1 / (2 : ℝ) ^ 2) / 17 ∧
      tvUnif emp31 = exactExt 2 2 31 ∧ exactExt 2 2 31 = (1 - 1 / (2 : ℝ) ^ 2) / 31) ∧
    (thr342 2 2 < (100 : ℝ) ∧
      (100 : ℝ) < thr341 2 2 ∧
      (2 : ℝ) ^ (-(cStar * 2)) + smoothConc 2 2 100 < 1 ∧
      1 < (2 : ℝ) ^ (-(cStar * 2)) + (2 : ℝ) ^ (2 + 2) / (100 : ℝ))) := by
  dsimp only
  have hce : (1 + ((Real.log 2 / Real.log 3) * Real.log (Real.log 2 / Real.log 3) +
      (1 - Real.log 2 / Real.log 3) * Real.log (1 - Real.log 2 / Real.log 3)) / Real.log 2) =
      PostTaoBridge.OddCSharpCramerFixedBarrierCore.cramerPowerSavingCeiling :=
    textbook_cramer_eq_ceiling
  rw [hce]
  refine ⟨fun c hc n s x0 m hm => ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hemp := emp_eq_empiricalLaw {x : ℕ | x0 ≤ x ∧ x < x0 + m} (Finset.Ico x0 (x0 + m))
      (fun x => by simp [Finset.mem_Ico])
      (fun y i =>
        decide ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i.val]
          ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[n] y) % 2 = 1))
      (PostTaoBridge.OddCIntervalCompressionCore.nextParityBitsC c n s)
      (nextBits_eq_nextParityBitsC c n s)
    let If_fin := @Finset.filter ℕ
      (fun x => (s : ℝ) / PostTaoBridge.OddCShaikEnvelopeBase.logTwoThree ≤
        (PostTaoBridge.OddCShaikParityAndAffineBase.oddCountC c
          (PostTaoBridge.OddCShaikParityAndAffineBase.orbitC c n x) s : ℝ))
      (Classical.decPred _) (Finset.Ico x0 (x0 + m))
    have hIf_mem : ∀ x,
        x ∈ {x : ℕ | (x0 ≤ x ∧ x < x0 + m) ∧
          (s : ℝ) * (Real.log 2 / Real.log 3) ≤
            (∑ i ∈ Finset.range s,
              (fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i]
                ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[n] x) % 2 : ℕ)} ↔
          x ∈ If_fin := fun x => by
      rw [textbook_p_eq_inv_logTwoThree]
      simp only [Set.mem_ofPred_eq, If_fin, Finset.mem_filter, Finset.mem_Ico, mul_one_div,
        oddCount_eq_oddCountC]
      rfl
    have himg := ncard_image_eq_labelledImageCountOnC c (n + s) _ If_fin hIf_mem
    have heq_set : {z : ℕ × ℕ | ∃ x ∈ {x : ℕ | x0 ≤ x ∧ x < x0 + m},
        (s : ℝ) * (Real.log 2 / Real.log 3) ≤
          (∑ i ∈ Finset.range s,
            (fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i]
              ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[n] x) % 2 : ℕ) ∧
        z = ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[n + s] x,
          ∑ i ∈ Finset.range (n + s),
            (fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i] x % 2)} =
      {z : ℕ × ℕ | ∃ x ∈ {x : ℕ | (x0 ≤ x ∧ x < x0 + m) ∧
        (s : ℝ) * (Real.log 2 / Real.log 3) ≤
          (∑ i ∈ Finset.range s,
            (fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i]
              ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[n] x) % 2 : ℕ)},
        z = ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[n + s] x,
          ∑ i ∈ Finset.range (n + s),
            (fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i] x % 2)} := by
      ext z; simp [and_assoc]
    have hIf_eq : If_fin = @Finset.filter ℕ
        (fun x => (s : ℝ) / PostTaoBridge.OddCShaikEnvelopeBase.logTwoThree ≤
          (PostTaoBridge.OddCShaikParityAndAffineBase.oddCountC c
            (PostTaoBridge.OddCShaikParityAndAffineBase.orbitC c n x) s : ℝ))
        _ (Finset.Ico x0 (x0 + m)) := by ext x; simp [If_fin]
    simp_rw [congrFun hemp]
    rw [heq_set, himg, hIf_eq]
    have hcomp :=
      (PostTaoBridge.OddCIntervalCompressionNonAlignedCore.nonaligned_interval_labelledImage_compression
        hc n s x0 m hm).1
    refine ⟨PostTaoBridge.OddCIntervalCompressionNonAlignedBase.tvDistUnif_interval_nextParityBitsC_le_exactExtreme
        hc n s x0 m hm,
      PostTaoBridge.OddCIntervalCompressionNonAlignedBase.exactExtremeTVBound_le_smoothConcave n s m,
      PostTaoBridge.OddCIntervalCompressionNonAlignedBase.smoothConcaveTVBound_le_quarter_L_div_m n s m,
      PostTaoBridge.OddCIntervalCompressionNonAlignedBase.smoothConcaveTVBound_le_rem_div_m n s m,
      hcomp,
      fun hdvd =>
        let hz := PostTaoBridge.OddCIntervalCompressionNonAlignedCore.aligned_interval_zero_remainder_compression
          hc n s x0 m hm hdvd
        ⟨hz.1, hz.2.1⟩,
      fun hR => hR.elim
        (PostTaoBridge.OddCIntervalCompressionNonAlignedBase.tvDistUnif_interval_sharp_rem_one hc n s x0 m hm)
        (PostTaoBridge.OddCIntervalCompressionNonAlignedBase.tvDistUnif_interval_sharp_rem_max hc n s x0 m hm)⟩
  · intro n s
    exact PostTaoBridge.OddCIntervalCompressionNonAlignedCore.pt341IntervalThreshold_eq_four_mul_pt342 n s
  · intro n s m hs hm
    exact PostTaoBridge.OddCIntervalCompressionNonAlignedCore.superCramerFactor_lt_one_of_pt342_threshold hs hm
  · intro c hc
    have hw := PostTaoBridge.OddCIntervalCompressionNonAlignedCore.pt342_nonvacuity_and_sharpness_witnesses.2.1 c hc
    have hemp17 := emp_eq_empiricalLaw {y : ℕ | 1 ≤ y ∧ y < 1 + 17} (Finset.Ico 1 (1 + 17))
      (fun y => by simp [Finset.mem_Ico])
      (fun y i =>
        decide ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i.val]
          ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[2] y) % 2 = 1))
      (PostTaoBridge.OddCIntervalCompressionCore.nextParityBitsC c 2 2)
      (nextBits_eq_nextParityBitsC c 2 2)
    have hemp31 := emp_eq_empiricalLaw {y : ℕ | 1 ≤ y ∧ y < 1 + 31} (Finset.Ico 1 (1 + 31))
      (fun y => by simp [Finset.mem_Ico])
      (fun y i =>
        decide ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i.val]
          ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[2] y) % 2 = 1))
      (PostTaoBridge.OddCIntervalCompressionCore.nextParityBitsC c 2 2)
      (nextBits_eq_nextParityBitsC c 2 2)
    have h17' : (fun v : Fin 2 → Bool =>
        (({y : ℕ | 1 ≤ y ∧ y < 1 + 17 ∧
          (fun i : Fin 2 =>
            decide ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i.val]
              ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[2] y) % 2 = 1)) = v}).ncard : ℝ) /
        (({y : ℕ | 1 ≤ y ∧ y < 1 + 17}).ncard : ℝ)) =
      PostTaoBridge.OddCIntervalCompressionCore.empiricalLaw (Finset.Ico 1 (1 + 17))
        (PostTaoBridge.OddCIntervalCompressionCore.nextParityBitsC c 2 2) := by
      rw [← hemp17]; funext v; simp [and_assoc]
    have h31' : (fun v : Fin 2 → Bool =>
        (({y : ℕ | 1 ≤ y ∧ y < 1 + 31 ∧
          (fun i : Fin 2 =>
            decide ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[i.val]
              ((fun n => if n % 2 = 0 then n / 2 else (3 * n + c) / 2)^[2] y) % 2 = 1)) = v}).ncard : ℝ) /
        (({y : ℕ | 1 ≤ y ∧ y < 1 + 31}).ncard : ℝ)) =
      PostTaoBridge.OddCIntervalCompressionCore.empiricalLaw (Finset.Ico 1 (1 + 31))
        (PostTaoBridge.OddCIntervalCompressionCore.nextParityBitsC c 2 2) := by
      rw [← hemp31]; funext v; simp [and_assoc]
    simp_rw [congrFun h17', congrFun h31']
    exact ⟨hw.1.1, hw.1.2, hw.2.1, hw.2.2⟩
  · exact PostTaoBridge.OddCIntervalCompressionNonAlignedCore.pt342_nonvacuity_and_sharpness_witnesses.2.2

end CompressionChallenge

/- APAF Bioinformatics | CompressionSolution.lean | Approved | 2027-01-01 -/
