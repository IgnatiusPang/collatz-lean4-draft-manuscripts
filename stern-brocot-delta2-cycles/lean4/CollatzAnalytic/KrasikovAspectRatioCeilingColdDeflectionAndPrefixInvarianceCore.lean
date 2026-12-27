/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovAspectRatioCeilingColdDeflectionAndPrefixInvarianceBase
import CollatzAnalytic.KrasikovReverseDepthPartitionAndSubexpThresholdCore
import Mathlib.Tactic

/-!
# Prefix-Invariance of Reverse-Depth Collisions & `SB #720` Synthesis (`SB #720` Core)

Unconditional, non-closing Side-A synthesis (`collatz_conjecture_closed = false`; pure
`Finset`/`Nat`/`Int`/`Real`/`ZMod`, zero `MeasureTheory`, zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides, zero legacy `#613`/`#614`/`#686`/`#689`
hub imports, zero private helper clones):

1. **Pillar 3: Exact length-`k` prefix-invariance of reverse-depth fine-carry collisions and
   fine-carry deficit `D_k(T)`** (directly reusing `SB #719` `syrPrefixRes_sameSum_lcp_eq_iff_dvd`):
   - Concatenation word `concatWord`, exact suffix-sum preservation, and `revDepth = k` iff
     `wordLcp s₁ s₂ = 0`.
   - Exact collision equivalence mod `p^(b+e)` iff suffix collision mod `p^(k+e)` (both fine
     `e ≥ 1` and coarse `e = 0`).
   - Exact Cartesian product factorisation `|Coarse(Pref × Suff)| = |Pref| * |Coarse(Suff)|` and
     `|Fine(Pref × Suff)| = |Pref| * |Fine(Suff)|`.
   - Exact prefix-invariance of conditional fine-carry ratio `|Fine| / |Coarse|` and deficit
     `D_k(T) = 1 / p^e - |Fine| / |Coarse|` for every nonempty `Pref`, independent of `b`, `S`,
     and `Pref`.
2. **Explicit non-vacuity witnesses** for all three pillars.
3. **Principal theorem `krasikov_aspect_ratio_ceiling_cold_deflection_and_prefix_invariance_core`.**
-/

namespace CollatzAnalytic.KrasikovAspectRatioCeilingColdDeflectionAndPrefixInvarianceCore

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovReversibleStationaryChainCheegerCore
open CollatzAnalytic.KrasikovMultiStepForwardKernelDoeblinCore
open CollatzAnalytic.KrasikovSingleSpeedHolderReductionBase
open CollatzAnalytic.KrasikovWindowedParsevalCarryShellBase
open CollatzAnalytic.KrasikovOffDiagCarryCovarianceAndHalvingInvarianceBase
open CollatzAnalytic.KrasikovSameSumInjectivityAndArchimedeanAntiCollisionBase
open CollatzAnalytic.KrasikovReverseDepthPartitionAndSubexpThresholdBase
open CollatzAnalytic.KrasikovReverseDepthPartitionAndSubexpThresholdCore
open CollatzAnalytic.KrasikovAspectRatioCeilingColdDeflectionAndPrefixInvarianceBase

/-! ## 1. Pillar 3: Exact Length-`k` Prefix-Invariance & Fine-Carry Deficit `D_k(T)` -/

/-- Concatenate a length-`(b - k)` prefix `u` with a length-`k` suffix `s` into a length-`b` word. -/
def concatWord {b k : ℕ} (hkb : k ≤ b) (u : Fin (b - k) → ℕ) (s : Fin k → ℕ) : Fin b → ℕ :=
  fun i => if h : i.val < b - k then u ⟨i.val, h⟩ else s ⟨i.val - (b - k), by have := i.isLt; omega⟩

/-- Prefix entries of `concatWord` recover `u`. -/
lemma concatWord_prefix {b k : ℕ} (hkb : k ≤ b) (u : Fin (b - k) → ℕ) (s : Fin k → ℕ)
    {i : Fin b} (hi : i.val < b - k) :
    concatWord hkb u s i = u ⟨i.val, hi⟩ := by
  simp [concatWord, hi]

/-- Suffix entries of `concatWord` recover `s`. -/
lemma concatWord_suffix {b k : ℕ} (hkb : k ≤ b) (u : Fin (b - k) → ℕ) (s : Fin k → ℕ)
    (t : Fin k) :
    concatWord hkb u s ⟨b - k + t.val, by have := t.isLt; omega⟩ = s t := by
  unfold concatWord
  have hnot : ¬ (b - k + t.val < b - k) := by omega
  simp only [hnot, ↓reduceDIte]
  congr 1; ext; dsimp only; omega

/-- Two `concatWord`s with the same prefix `u` agree on all indices `< b - k`. -/
lemma concatWord_agree_prefix {b k : ℕ} (hkb : k ≤ b) (u : Fin (b - k) → ℕ)
    (s₁ s₂ : Fin k → ℕ) {i : Fin b} (hi : i.val < b - k) :
    concatWord hkb u s₁ i = concatWord hkb u s₂ i := by
  rw [concatWord_prefix hkb u s₁ hi, concatWord_prefix hkb u s₂ hi]

/-- Exact sum additivity for `concatWord`. -/
theorem concatWord_sum_eq {b k : ℕ} (hkb : k ≤ b) (u : Fin (b - k) → ℕ) (s : Fin k → ℕ) :
    ∑ i : Fin b, concatWord hkb u s i = (∑ i : Fin (b - k), u i) + (∑ t : Fin k, s t) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin b => i.val < b - k)]
  congr 1
  · symm
    refine Finset.sum_nbij (fun i : Fin (b - k) => (⟨i.val, by have := i.isLt; omega⟩ : Fin b))
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi => ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ => (concatWord_prefix hkb u s (i := ⟨i.val, by have := i.isLt; omega⟩) i.isLt).symm)
  · symm
    refine Finset.sum_nbij (fun t : Fin k => (⟨b - k + t.val, by have := t.isLt; omega⟩ : Fin b))
      (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
      (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
      (fun i hi => by
        have hge : b - k ≤ i.val := by
          have := (Finset.mem_filter.mp hi).2; omega
        refine ⟨⟨i.val - (b - k), by have := i.isLt; omega⟩, Finset.mem_univ _,
          Fin.ext (by dsimp only; omega)⟩)
      (fun t _ => (concatWord_suffix hkb u s t).symm)

/-- Exact suffix-sum invariance under arbitrary prefix prepending. -/
theorem suffixSum_concatWord_tail {b k : ℕ} (hkb : k ≤ b) (u : Fin (b - k) → ℕ)
    (s : Fin k → ℕ) (t : Fin k) :
    suffixSum (concatWord hkb u s) ⟨b - k + t.val, by have := t.isLt; omega⟩ = suffixSum s t := by
  unfold suffixSum
  symm
  refine Finset.sum_nbij (fun j : Fin k => (⟨b - k + j.val, by have := j.isLt; omega⟩ : Fin b))
    (fun j hj => by
      have htj : t.val < j.val := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change b - k + t.val < b - k + j.val; omega⟩)
    (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
    (fun i hi => by
      have hgt : b - k + t.val < i.val := (Finset.mem_filter.mp hi).2
      refine ⟨⟨i.val - (b - k), by have := i.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change t.val < i.val - (b - k); omega⟩,
        Fin.ext (by dsimp only; omega)⟩)
    (fun j _ => (concatWord_suffix hkb u s j).symm)

/-- Exact reverse-depth characterisation for concatenated words sharing prefix `u`:
`revDepth (concatWord hkb u s₁) (concatWord hkb u s₂) = k ↔ s₁ ⟨0, _⟩ ≠ s₂ ⟨0, _⟩`. -/
theorem revDepth_concatWord_eq_k_iff {b k : ℕ} (hk : 1 ≤ k) (hkb : k ≤ b)
    (u : Fin (b - k) → ℕ) (s₁ s₂ : Fin k → ℕ) :
    revDepth (concatWord hkb u s₁) (concatWord hkb u s₂) = k ↔
      s₁ ⟨0, by omega⟩ ≠ s₂ ⟨0, by omega⟩ := by
  have hge_lcp : b - k ≤ wordLcp (concatWord hkb u s₁) (concatWord hkb u s₂) := by
    by_contra hlt; push Not at hlt
    have hne_w : concatWord hkb u s₁ ≠ concatWord hkb u s₂ := fun heq => by
      have := (wordLcp_eq_self_iff _ _).mpr heq; omega
    have hdis := ne_at_wordLcp hne_w
    exact hdis (concatWord_agree_prefix hkb u s₁ s₂ hlt)
  have hlcp_iff : wordLcp (concatWord hkb u s₁) (concatWord hkb u s₂) = b - k ↔
      s₁ ⟨0, by omega⟩ ≠ s₂ ⟨0, by omega⟩ := by
    constructor
    · intro heq
      have hne_w : concatWord hkb u s₁ ≠ concatWord hkb u s₂ := fun hw => by
        have := (wordLcp_eq_self_iff _ _).mpr hw; omega
      have hdis := ne_at_wordLcp hne_w
      have hidx : (⟨wordLcp (concatWord hkb u s₁) (concatWord hkb u s₂), wordLcp_lt_of_ne hne_w⟩ : Fin b) =
          ⟨b - k + 0, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx, concatWord_suffix hkb u s₁ ⟨0, by omega⟩,
        concatWord_suffix hkb u s₂ ⟨0, by omega⟩] at hdis
      exact hdis
    · intro hne0
      have hidx_ne : concatWord hkb u s₁ ⟨b - k, by omega⟩ ≠ concatWord hkb u s₂ ⟨b - k, by omega⟩ := by
        have h1 := concatWord_suffix hkb u s₁ ⟨0, by omega⟩
        have h2 := concatWord_suffix hkb u s₂ ⟨0, by omega⟩
        simpa [add_zero] using show concatWord hkb u s₁ ⟨b - k + 0, by omega⟩ ≠
          concatWord hkb u s₂ ⟨b - k + 0, by omega⟩ by rwa [h1, h2]
      have hne_w : concatWord hkb u s₁ ≠ concatWord hkb u s₂ := fun hw =>
        hidx_ne (congrFun hw _)
      by_contra hne_lcp
      have hgt : b - k < wordLcp (concatWord hkb u s₁) (concatWord hkb u s₂) := by omega
      exact hidx_ne (eq_of_lt_wordLcp hgt)
  unfold revDepth
  rw [show b - wordLcp (concatWord hkb u s₁) (concatWord hkb u s₂) = k ↔
    wordLcp (concatWord hkb u s₁) (concatWord hkb u s₂) = b - k by
    have := wordLcp_le (concatWord hkb u s₁) (concatWord hkb u s₂); omega]
  exact hlcp_iff

/-- **Exact length-`k` prefix-invariance of same-sum collisions (via `SB #719`):**
for every odd prime `p`, `2 ≤ k ≤ b`, `e : ℕ`, prefix `u : Fin (b - k) → ℕ`, and same-sum
suffixes `s₁, s₂ : Fin k → ℕ`, `concatWord u s₁` and `concatWord u s₂` collide mod `p^(b + e)`
iff `s₁` and `s₂` collide mod `p^(k + e)`. -/
theorem concatWord_sameSum_collision_iff_suffix {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {b k e : ℕ} (hk2 : 2 ≤ k) (hkb : k ≤ b) (u : Fin (b - k) → ℕ)
    {s₁ s₂ : Fin k → ℕ} (hsum : ∑ t : Fin k, s₁ t = ∑ t : Fin k, s₂ t) :
    syrPrefixRes p hp2 b (b + e) (concatWord hkb u s₁) =
        syrPrefixRes p hp2 b (b + e) (concatWord hkb u s₂) ↔
      syrPrefixRes p hp2 k (k + e) s₁ = syrPrefixRes p hp2 k (k + e) s₂ := by
  have hfull_sum : ∑ i : Fin b, concatWord hkb u s₁ i = ∑ i : Fin b, concatWord hkb u s₂ i := by
    rw [concatWord_sum_eq, concatWord_sum_eq, hsum]
  rw [syrPrefixRes_sameSum_lcp_eq_iff_dvd hp2 hk2 hkb hfull_sum
        (fun _ hi => concatWord_agree_prefix hkb u s₁ s₂ hi),
      syrPrefixRes_sameSum_lcp_eq_iff_dvd hp2 hk2 le_rfl hsum
        (fun _ hi => by omega)]
  have hsum_eq :
      (∑ t : Fin (k - 1), (p : ℤ) ^ t.val *
        ((2 : ℤ) ^ suffixSum (concatWord hkb u s₁) ⟨b - k + t.val, by have := t.isLt; omega⟩ -
         (2 : ℤ) ^ suffixSum (concatWord hkb u s₂) ⟨b - k + t.val, by have := t.isLt; omega⟩)) =
      (∑ t : Fin (k - 1), (p : ℤ) ^ t.val *
        ((2 : ℤ) ^ suffixSum s₁ ⟨k - k + t.val, by have := t.isLt; omega⟩ -
         (2 : ℤ) ^ suffixSum s₂ ⟨k - k + t.val, by have := t.isLt; omega⟩)) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    have h1 := suffixSum_concatWord_tail hkb u s₁ ⟨t.val, by have := t.isLt; omega⟩
    have h2 := suffixSum_concatWord_tail hkb u s₂ ⟨t.val, by have := t.isLt; omega⟩
    rw [h1, h2]
    congr 2 <;> congr 1 <;> congr 1 <;> (ext; dsimp only; omega)
  rw [hsum_eq]

/-- Reverse-depth-`k` suffix collision pairs modulo `p^(k + e)`. -/
noncomputable def suffixCollPairs (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {k : ℕ} (e : ℕ)
    (Suff : Finset (Fin k → ℕ)) : Finset ((Fin k → ℕ) × (Fin k → ℕ)) :=
  (Suff ×ˢ Suff).filter fun ss =>
    (∀ h : 0 < k, ss.1 ⟨0, h⟩ ≠ ss.2 ⟨0, h⟩) ∧
      syrPrefixRes p hp2 k (k + e) ss.1 = syrPrefixRes p hp2 k (k + e) ss.2

/-- Reverse-depth-`k` collision triples on the Cartesian prefix-suffix slice `Pref × Suff`. -/
noncomputable def prefixSliceCollTriples (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {b k : ℕ}
    (hkb : k ≤ b) (e : ℕ)
    (Pref : Finset (Fin (b - k) → ℕ)) (Suff : Finset (Fin k → ℕ)) :
    Finset ((Fin (b - k) → ℕ) × ((Fin k → ℕ) × (Fin k → ℕ))) :=
  (Pref ×ˢ (Suff ×ˢ Suff)).filter fun uss =>
    revDepth (concatWord hkb uss.1 uss.2.1) (concatWord hkb uss.1 uss.2.2) = k ∧
      syrPrefixRes p hp2 b (b + e) (concatWord hkb uss.1 uss.2.1) =
        syrPrefixRes p hp2 b (b + e) (concatWord hkb uss.1 uss.2.2)

/-- **Exact Cartesian product factorisation of reverse-depth-`k` collisions** (covers both
coarse `e = 0` and fine `e ≥ 1` simultaneously!). -/
theorem prefixSliceCollTriples_eq_product {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {b k e T : ℕ} (hk2 : 2 ≤ k) (hkb : k ≤ b)
    (Pref : Finset (Fin (b - k) → ℕ)) (Suff : Finset (Fin k → ℕ))
    (hSuff : ∀ s ∈ Suff, ∑ t : Fin k, s t = T) :
    prefixSliceCollTriples p hp2 hkb e Pref Suff = Pref ×ˢ suffixCollPairs p hp2 e Suff := by
  ext ⟨u, s₁, s₂⟩
  simp only [prefixSliceCollTriples, suffixCollPairs, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨hu, hs₁, hs₂⟩, hrev, hcoll⟩
    have hsum : ∑ t : Fin k, s₁ t = ∑ t : Fin k, s₂ t := (hSuff s₁ hs₁).trans (hSuff s₂ hs₂).symm
    refine ⟨hu, ⟨⟨hs₁, hs₂⟩, ?_, ?_⟩⟩
    · intro _; exact (revDepth_concatWord_eq_k_iff (by omega) hkb u s₁ s₂).mp hrev
    · exact (concatWord_sameSum_collision_iff_suffix hp2 hk2 hkb u hsum).mp hcoll
  · rintro ⟨hu, ⟨hs₁, hs₂⟩, hne0, hcoll⟩
    have hsum : ∑ t : Fin k, s₁ t = ∑ t : Fin k, s₂ t := (hSuff s₁ hs₁).trans (hSuff s₂ hs₂).symm
    refine ⟨⟨hu, hs₁, hs₂⟩, ?_, ?_⟩
    · exact (revDepth_concatWord_eq_k_iff (by omega) hkb u s₁ s₂).mpr (hne0 (by omega))
    · exact (concatWord_sameSum_collision_iff_suffix hp2 hk2 hkb u hsum).mpr hcoll

/-- **Exact cardinality factorisation for both coarse (`e = 0`) and fine (`e ≥ 1`) collisions.** -/
theorem prefixSlice_coarse_and_fine_card_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {b k e T : ℕ} (hk2 : 2 ≤ k) (hkb : k ≤ b)
    (Pref : Finset (Fin (b - k) → ℕ)) (Suff : Finset (Fin k → ℕ))
    (hSuff : ∀ s ∈ Suff, ∑ t : Fin k, s t = T) :
    (prefixSliceCollTriples p hp2 hkb 0 Pref Suff).card =
      Pref.card * (suffixCollPairs p hp2 0 Suff).card ∧
    (prefixSliceCollTriples p hp2 hkb e Pref Suff).card =
      Pref.card * (suffixCollPairs p hp2 e Suff).card := by
  rw [prefixSliceCollTriples_eq_product hp2 hk2 hkb Pref Suff hSuff,
    prefixSliceCollTriples_eq_product hp2 hk2 hkb Pref Suff hSuff,
    Finset.card_product, Finset.card_product]
  exact ⟨rfl, rfl⟩

/-- Suffix-level fine-carry deficit `D_k(T) = 1 / p^e - |Fine_k| / |Coarse_k|`. -/
noncomputable def suffixFineCarryDeficit (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {k : ℕ} (e : ℕ)
    (Suff : Finset (Fin k → ℕ)) : ℝ :=
  1 / (p : ℝ) ^ e -
    ((suffixCollPairs p hp2 e Suff).card : ℝ) / ((suffixCollPairs p hp2 0 Suff).card : ℝ)

/-- **Exact length-`k` prefix-invariance of conditional fine-carry ratio and deficit `D_k(T)`:**
for every odd prime `p`, `2 ≤ k ≤ b`, `e ≥ 1`, ambient sum `S` (with prefix sum `S - T`),
suffix sum `T`, and every nonempty prefix set `Pref`, both the conditional fine-carry ratio
and the deficit `D_k(T)` on `Pref × Suff` are strictly independent of `b`, `S`, and `Pref`. -/
theorem prefixSlice_fine_ratio_and_deficit_invariant {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {b k e S T : ℕ} (hk2 : 2 ≤ k) (hkb : k ≤ b) (_he : 1 ≤ e)
    (Pref : Finset (Fin (b - k) → ℕ)) (hPref_ne : Pref.Nonempty)
    (_hPref_sum : ∀ u ∈ Pref, ∑ i : Fin (b - k), u i = S - T)
    (Suff : Finset (Fin k → ℕ)) (hSuff : ∀ s ∈ Suff, ∑ t : Fin k, s t = T) :
    ((prefixSliceCollTriples p hp2 hkb e Pref Suff).card : ℝ) /
        ((prefixSliceCollTriples p hp2 hkb 0 Pref Suff).card : ℝ) =
      ((suffixCollPairs p hp2 e Suff).card : ℝ) / ((suffixCollPairs p hp2 0 Suff).card : ℝ) ∧
    (1 / (p : ℝ) ^ e -
        ((prefixSliceCollTriples p hp2 hkb e Pref Suff).card : ℝ) /
          ((prefixSliceCollTriples p hp2 hkb 0 Pref Suff).card : ℝ)) =
      suffixFineCarryDeficit p hp2 e Suff := by
  have ⟨hc0, hce⟩ := prefixSlice_coarse_and_fine_card_eq hp2 (e := e) hk2 hkb Pref Suff hSuff
  have hP_ne : (Pref.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hPref_ne).ne'
  have hratio : ((prefixSliceCollTriples p hp2 hkb e Pref Suff).card : ℝ) /
        ((prefixSliceCollTriples p hp2 hkb 0 Pref Suff).card : ℝ) =
      ((suffixCollPairs p hp2 e Suff).card : ℝ) / ((suffixCollPairs p hp2 0 Suff).card : ℝ) := by
    rw [hce, hc0, Nat.cast_mul, Nat.cast_mul]
    exact mul_div_mul_left _ _ hP_ne
  exact ⟨hratio, by unfold suffixFineCarryDeficit; rw [hratio]⟩

/-! ## 2. Explicit Non-Vacuity Witnesses (All Three Pillars) -/

/-- Witness 1 (Pillar 1): Concrete `renyi_two_p3_a1_zero_budget` and `unsigned_holder_shrinking_feasibility`
instance on `W = X = Fin 3, G = Unit` (`C_2 = 1`, `b = 1`, `d = 0`, `γ = 0`, uniform law `1/3`)
plus frozen controls. -/
example :
    ((1 - (0 : ℝ)) * (0 : ℝ) ≤ Real.log (1 : ℝ) / Real.log 3) ∧
    ((renyiCap 3 2 2 - 1) * (1 : ℝ) < 0 ∧ (renyiCap 5 1 2 - 1) * (1 : ℝ) < 0) ∧
    (((2 : ℝ) - 1) / 2 * ((1 / 4 : ℝ) - 1 / 2) * 4 < 0) := by
  refine ⟨?_, renyi_two_frozen_controls_neg_budget one_pos, ?_⟩
  · have hfilt : ∀ x : Fin 3, (Finset.univ.filter (fun w : Fin 3 => w = x)) = {x} := fun x => by
      ext w; simp
    have h := renyi_two_p3_a1_zero_budget (W := Fin 3) (X := Fin 3) (G := Unit)
      (C2 := 1) (b := 1) (d := 0) (γ := 0) one_pos
      (pW := fun _ => (1 / 3 : ℝ)) (fun _ => by norm_num) id (fun _ => ())
      (by simp [renyiCap_three_one_two]; norm_num)
      (by simp [hfilt]; norm_num)
      (fun x _ => by simp [hfilt])
    exact h
  · exact (unsigned_holder_shrinking_feasibility (p := 3) (by norm_num) (q := 2) (CB := 1)
      (σ := 1 / 2) (γ := 1 / 4) (sq := 3 / 2) (b := 1) (d := 4)
      (by norm_num) one_pos (by norm_num) one_pos (by norm_num)).2.1.mpr (by norm_num)

/-- Witness 2 (Pillar 2): Concrete `syrH` `7 mod 9` annihilation at `l = 0, q = 1/2, y = 7 mod 9`
and unique `565 mod 729` deflection confluence. -/
example :
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let u2 := twoUnit 3 2 (by decide)
    let y : (ZMod (3 ^ 2))ˣ := ((ZMod.isUnit_iff_coprime 7 (3 ^ 2)).mpr (by decide)).unit
    (syrH 3 (by decide) (1 / 2) 1 y =
        (1 / 2 : ℝ) ^ 3 * syrH 3 (by decide) (1 / 2) 1 (u2 ^ 3 * y)) ∧
    ((40 : ZMod 729) * 565 = 1 ∧ 16 % 9 = 7 ∧ (5 : ZMod 81) * 65 = 1 ∧ (-5 : ZMod 81) * 16 = 1) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let y : (ZMod (3 ^ 2))ˣ := ((ZMod.isUnit_iff_coprime 7 (3 ^ 2)).mpr (by decide)).unit
  have hy : y.val.val % 9 = 7 := by
    have hv : y.val = ((7 : ℕ) : ZMod (3 ^ 2)) := rfl
    rw [hv, ZMod.val_natCast_of_lt (by norm_num)]
  have h := syrH_seven_mod_nine_annihilation_and_lifts 0 (q := 1 / 2) (by norm_num) (by norm_num) y hy
  exact ⟨h.2.1, ⟨confluence_565_mod_729.1.1, confluence_565_mod_729.2.2.1.2.2.2.2,
    confluence_565_mod_729.2.2.2.1.2.2.2, confluence_565_mod_729.2.2.1.2.2.2.1⟩⟩

/-- Witness 3 (Pillar 3): Concrete `p = 3, b = 5, k = 3, e = 1, S = 24, T = 21` prefix-invariance
witness with same-sum nonempty `Pref = {![1, 2], ![2, 1]}` and strictly positive coarse collision
pair count (`ord_27(2) = 18`, `s₁ = ![1, 19, 1]`, `s₂ = ![19, 1, 1]`). -/
example :
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let Pref : Finset (Fin 2 → ℕ) := {![1, 2], ![2, 1]}
    let s₁ : Fin 3 → ℕ := ![1, 19, 1]
    let s₂ : Fin 3 → ℕ := ![19, 1, 1]
    let Suff : Finset (Fin 3 → ℕ) := {s₁, s₂}
    0 < (suffixCollPairs 3 (by decide) 0 Suff).card ∧
    ((prefixSliceCollTriples 3 (by decide) (by norm_num : 3 ≤ 5) 1 Pref Suff).card =
      2 * (suffixCollPairs 3 (by decide) 1 Suff).card) ∧
    (1 / (3 : ℝ) ^ 1 -
        ((prefixSliceCollTriples 3 (by decide) (by norm_num : 3 ≤ 5) 1 Pref Suff).card : ℝ) /
          ((prefixSliceCollTriples 3 (by decide) (by norm_num : 3 ≤ 5) 0 Pref Suff).card : ℝ) =
      suffixFineCarryDeficit 3 (by decide) 1 Suff) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro _ Pref s₁ s₂ Suff
  have hSuff : ∀ s ∈ Suff, ∑ t : Fin 3, s t = 21 := fun s hs => by
    simp only [Suff, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> rw [Fin.sum_univ_three] <;> decide
  have hPref_sum : ∀ u ∈ Pref, ∑ i : Fin 2, u i = 24 - 21 := fun u hu => by
    simp only [Pref, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> rw [Fin.sum_univ_two] <;> decide
  have hcoll0 : syrPrefixRes 3 (by decide) 3 3 s₁ = syrPrefixRes 3 (by decide) 3 3 s₂ := by
    have hsum : ∑ t : Fin 3, s₁ t = ∑ t : Fin 3, s₂ t :=
      (hSuff s₁ (by simp [Suff])).trans (hSuff s₂ (by simp [Suff])).symm
    rw [syrPrefixRes_sameSum_lcp_eq_iff_dvd (p := 3) (by decide) (b := 3) (k := 3) (e := 0)
      (by norm_num) le_rfl hsum (fun _ hi => by omega)]
    rw [Fin.sum_univ_two]
    decide
  have hmem_c : (s₁, s₂) ∈ suffixCollPairs 3 (by decide) 0 Suff := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by simp [Suff], by simp [Suff]⟩, ?_, hcoll0⟩
    intro _
    change s₁ ⟨0, by norm_num⟩ ≠ s₂ ⟨0, by norm_num⟩
    decide
  have hcard_pos : 0 < (suffixCollPairs 3 (by decide) 0 Suff).card :=
    Finset.card_pos.mpr ⟨(s₁, s₂), hmem_c⟩
  have hPcard : Pref.card = 2 := by
    have hne : (![1, 2] : Fin 2 → ℕ) ≠ ![2, 1] := fun h => by
      have := congrFun h ⟨0, by norm_num⟩; norm_num at this
    simp [Pref, hne]
  have hfact := prefixSlice_coarse_and_fine_card_eq (p := 3) (by decide) (b := 5) (k := 3) (e := 1)
    (T := 21) (by norm_num) (by norm_num) Pref Suff hSuff
  have hinv := prefixSlice_fine_ratio_and_deficit_invariant (p := 3) (by decide) (b := 5) (k := 3)
    (e := 1) (S := 24) (T := 21) (by norm_num) (by norm_num) (by norm_num)
    Pref ⟨![1, 2], by simp [Pref]⟩ hPref_sum Suff hSuff
  exact ⟨hcard_pos, by rw [hfact.2, hPcard], hinv.2⟩

/-! ## 3. Principal Theorem (`SB #720`) -/

/-- **Principal Theorem (`SB #720`, `KrasikovAspectRatioCeilingColdDeflectionAndPrefixInvarianceCore`):**
Unconditional, non-closing Side-A synthesis (`collatz_conjecture_closed = false`) bundling:
1. Universal Rényi-`q` data-processing inequality, aspect-ratio ceiling (explaining `DE-0551`
   and the `s_2(3, 1) = 1` zero-budget specialisation), and scale-`d` unsigned Hölder dichotomy.
2. Exact 3-adic `7 mod 9` backward-lift annihilation on `SB #712` `syrH`, universal `1/40`
   two-branch algebraic confluence (`∀ M ≥ 2`), and unique `565 mod 729` specialisation.
3. Exact length-`k` prefix-invariance of reverse-depth coarse/fine carry collisions and deficit
   `D_k(T)` on arbitrary nonempty Cartesian slices `Pref × Suff` (via `SB #719`). -/
theorem krasikov_aspect_ratio_ceiling_cold_deflection_and_prefix_invariance_core :
    (∀ {W X G : Type*} [Fintype W] [Fintype X] [Fintype G] {p : ℕ}, 2 ≤ p →
      ∀ {q Cq b d sq γ : ℝ}, 1 < q → 0 < Cq →
      ∀ {pW : W → ℝ}, (∀ w, 0 ≤ pW w) → ∀ (τ : W → X) (ψ : W → G),
      (p : ℝ) ^ (-(q - 1) * sq * b) ≤ ∑ w : W, (pW w) ^ q →
      ∑ x : X, (∑ w ∈ Finset.univ.filter (fun w => τ w = x), pW w) ^ q ≤
        Cq * (p : ℝ) ^ (-(q - 1) * b) →
      (∀ x : X,
        let νx := ∑ w ∈ Finset.univ.filter (fun w => τ w = x), pW w
        0 < νx →
        ∑ g : G, ((∑ w ∈ Finset.univ.filter (fun w => τ w = x ∧ ψ w = g), pW w) / νx) ^ q ≤
          (p : ℝ) ^ (-(q - 1) * (1 - γ) * d)) →
      (1 - γ) * d ≤ (sq - 1) * b + Real.log Cq / ((q - 1) * Real.log p)) ∧
    (∀ {p : ℕ}, 2 ≤ p → ∀ {q CB σ γ sq b d : ℝ},
      1 < q → 0 < CB → σ < 1 → 0 < b → 0 < d →
      (((q - 1) / q) * (γ - σ) * d < 0 ↔ γ < σ) ∧
      (γ < σ → (1 - γ) * d ≤ (sq - 1) * b → d / b < (sq - 1) / (1 - σ))) ∧
    (∀ (l : ℕ) {q : ℝ}, 0 < q → q < 1 →
      ∀ (y : (ZMod (3 ^ (l + 2)))ˣ), y.val.val % 9 = 7 →
      let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      let u2 := twoUnit 3 (l + 2) (by decide)
      (∀ k : ℕ, (k % 2 = 1 ∨ k % 6 = 2) → ∀ v : (ZMod (3 ^ (l + 1)))ˣ, u2 ^ k * y ≠ syrNextLift 3 l v) ∧
      syrH 3 (by decide) q (l + 1) y = q ^ 3 * syrH 3 (by decide) q (l + 1) (u2 ^ 3 * y)) ∧
    (∀ (M : ℕ), 2 ≤ M → ∀ {y x₄ x₆ x₆₁ : ℤ},
      3 * x₄ + 1 ≡ 16 * y [ZMOD (3 : ℤ) ^ (M + 2)] →
      3 * x₆ + 1 ≡ 64 * y [ZMOD (3 : ℤ) ^ (M + 2)] →
      3 * x₆₁ + 1 ≡ 2 * x₆ [ZMOD (3 : ℤ) ^ (M + 1)] →
      (x₄ ≡ x₆₁ [ZMOD (3 : ℤ) ^ M] ↔ 40 * y ≡ 1 [ZMOD (3 : ℤ) ^ (M + 2)])) ∧
    (((40 : ZMod 729) * 565 = 1 ∧
        ∀ y : ZMod 729, y.val % 243 = 79 → (40 : ZMod 729) * y = 1 → y = 565) ∧
      (3 * 3013 + 1 = 16 * 565 ∧ 3013 % 243 = 97 ∧ 97 % 81 = 16 ∧ (-5 : ZMod 81) * 16 = 1) ∧
      (3 * 12053 + 1 = 64 * 565 ∧ 12053 % 243 = 146 ∧ 146 % 81 = 65 ∧ (5 : ZMod 81) * 65 = 1)) ∧
    (∀ {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {b k e S T : ℕ}, 2 ≤ k → ∀ (hkb : k ≤ b), 1 ≤ e →
      ∀ (Pref : Finset (Fin (b - k) → ℕ)), Pref.Nonempty →
      (∀ u ∈ Pref, ∑ i : Fin (b - k), u i = S - T) →
      ∀ (Suff : Finset (Fin k → ℕ)), (∀ s ∈ Suff, ∑ t : Fin k, s t = T) →
      ((prefixSliceCollTriples p hp2 hkb e Pref Suff).card : ℝ) /
          ((prefixSliceCollTriples p hp2 hkb 0 Pref Suff).card : ℝ) =
        ((suffixCollPairs p hp2 e Suff).card : ℝ) / ((suffixCollPairs p hp2 0 Suff).card : ℝ) ∧
      (1 / (p : ℝ) ^ e -
          ((prefixSliceCollTriples p hp2 hkb e Pref Suff).card : ℝ) /
            ((prefixSliceCollTriples p hp2 hkb 0 Pref Suff).card : ℝ)) =
        suffixFineCarryDeficit p hp2 e Suff) :=
  ⟨fun {_ _ _ _ _ _ _} hp {_ _ _ _ _ _} hq hCq {_} hpW τ ψ hw hpar hcar =>
      renyi_q_aspect_ratio_ceiling hp hq hCq hpW τ ψ hw hpar hcar,
    fun {_} hp {_ _ _ _ sq _ _} hq hCB hσ1 hb hd =>
      ⟨(unsigned_holder_shrinking_feasibility (sq := sq) hp hq hCB hσ1 hb hd).2.1,
       (unsigned_holder_shrinking_feasibility (sq := sq) hp hq hCB hσ1 hb hd).2.2⟩,
    fun l {_} hq0 hq1 y hy =>
      ⟨(syrH_seven_mod_nine_annihilation_and_lifts l hq0 hq1 y hy).1,
       (syrH_seven_mod_nine_annihilation_and_lifts l hq0 hq1 y hy).2.1⟩,
    fun M hM {_ _ _ _} hx₄ hx₆ hx₆₁ =>
      (one_fortieth_confluence_all_M M hM hx₄ hx₆ hx₆₁).1.trans
        (one_fortieth_confluence_all_M M hM hx₄ hx₆ hx₆₁).2,
    ⟨confluence_565_mod_729.1,
      ⟨confluence_565_mod_729.2.2.1.1, confluence_565_mod_729.2.2.1.2.1,
       confluence_565_mod_729.2.2.1.2.2.1, confluence_565_mod_729.2.2.1.2.2.2.1⟩,
      ⟨confluence_565_mod_729.2.2.2.1.1, confluence_565_mod_729.2.2.2.1.2.1,
       confluence_565_mod_729.2.2.2.1.2.2.1, confluence_565_mod_729.2.2.2.1.2.2.2⟩⟩,
    fun {_} _ hp2 {_ _ _ _ _} hk2 hkb he Pref hPne hPsum Suff hSsum =>
      prefixSlice_fine_ratio_and_deficit_invariant hp2 hk2 hkb he Pref hPne hPsum Suff hSsum⟩

end CollatzAnalytic.KrasikovAspectRatioCeilingColdDeflectionAndPrefixInvarianceCore

/- APAF Bioinformatics | KrasikovAspectRatioCeilingColdDeflectionAndPrefixInvarianceCore.lean | Approved | 2026-12-28 -/
