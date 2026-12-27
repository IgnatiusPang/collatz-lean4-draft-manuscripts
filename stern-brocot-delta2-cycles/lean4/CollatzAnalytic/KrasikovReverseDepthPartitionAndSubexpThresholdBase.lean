/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovSingleSumCarryFloorAndHalvingSpikeCeilingBase
import Mathlib.Tactic

/-!
# Reverse-Depth Carry Partition & Nested-Projection Convex Laws (`SB #719` Base)

Unconditional, non-closing Side-A foundations for Wave 9 (`collatz_conjecture_closed = false`;
pure `Finset`/`Nat`/`Int`/`Real`/`ZMod`, zero `MeasureTheory`, zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides, zero legacy `#613`/`#614`/`#686`/`#689`
hub imports, zero private helper clones):

1. **Exact reverse-depth (`k = b - wordLcp u v`) additive partition** of `offDiagCarryCov` and
   `carryCovRatio` over `Finset.Icc 1 b`, together with **exact `k = 1` vanishing on any
   constant-sum slice `W_S`** (reducing both sums to `Finset.Icc 2 b`).
2. **Exact multi-shell nested-projection telescoping & strictly positive convex-combination law**
   for `offDiagCarryCov` and `carryCovRatio` (with explicit `(3/4, 1/4)` weights at `p = 3`,
   `(5/6, 1/6)` weights at `p = 5`, and immediate upper-bound / non-positivity propagation).
-/

namespace CollatzAnalytic.KrasikovReverseDepthPartitionAndSubexpThresholdBase

open scoped BigOperators Classical
open CollatzAnalytic.KrasikovWindowedParsevalCarryShellBase
open CollatzAnalytic.KrasikovOffDiagCarryCovarianceAndHalvingInvarianceBase
open CollatzAnalytic.KrasikovSingleSumCarryFloorAndHalvingSpikeCeilingBase

/-! ## 1. Longest Common Prefix, Reverse-Depth Partition & `k = 1` Same-Sum Vanishing -/

/-- Longest common prefix length of two length-`b` natural-number words (`0 ≤ lcp ≤ b`). -/
noncomputable def wordLcp {b : ℕ} (u v : Fin b → ℕ) : ℕ :=
  if h : ∃ i : Fin b, u i ≠ v i then
    ((Finset.univ.filter fun i : Fin b => u i ≠ v i).min' (by
      rcases h with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)).val
  else b

/-- Always satisfies `wordLcp u v ≤ b`. -/
lemma wordLcp_le {b : ℕ} (u v : Fin b → ℕ) : wordLcp u v ≤ b := by
  unfold wordLcp
  split_ifs with h
  · exact ((Finset.univ.filter fun i : Fin b => u i ≠ v i).min' _).isLt.le
  · exact le_rfl

/-- Exact equality characterisation: `wordLcp u v = b ↔ u = v`. -/
theorem wordLcp_eq_self_iff {b : ℕ} (u v : Fin b → ℕ) : wordLcp u v = b ↔ u = v := by
  unfold wordLcp
  split_ifs with h
  · constructor
    · intro heq
      have hne_set : (Finset.univ.filter fun i : Fin b => u i ≠ v i).Nonempty := by
        rcases h with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      have hlt := ((Finset.univ.filter fun i : Fin b => u i ≠ v i).min' hne_set).isLt
      omega
    · intro heq; rcases h with ⟨i, hi⟩; exact absurd (congrFun heq i) hi
  · constructor
    · intro _; funext i; by_contra hi; exact h ⟨i, hi⟩
    · intro _; rfl

/-- Distinct words satisfy `wordLcp u v < b`. -/
lemma wordLcp_lt_of_ne {b : ℕ} {u v : Fin b → ℕ} (hne : u ≠ v) : wordLcp u v < b :=
  lt_of_le_of_ne (wordLcp_le u v) fun heq => hne ((wordLcp_eq_self_iff u v).mp heq)

/-- All indices strictly before `wordLcp u v` agree. -/
theorem eq_of_lt_wordLcp {b : ℕ} {u v : Fin b → ℕ} {i : Fin b} (hi : i.val < wordLcp u v) :
    u i = v i := by
  unfold wordLcp at hi
  split_ifs at hi with h
  · by_contra hne
    have hmem : i ∈ Finset.univ.filter fun j : Fin b => u j ≠ v j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    have hmin_le : ((Finset.univ.filter fun j : Fin b => u j ≠ v j).min' _).val ≤ i.val :=
      Finset.min'_le _ i hmem
    omega
  · by_contra hne; exact h ⟨i, hne⟩

/-- Distinct words disagree at index `wordLcp u v`. -/
theorem ne_at_wordLcp {b : ℕ} {u v : Fin b → ℕ} (hne : u ≠ v) :
    u ⟨wordLcp u v, wordLcp_lt_of_ne hne⟩ ≠ v ⟨wordLcp u v, wordLcp_lt_of_ne hne⟩ := by
  have h : ∃ i : Fin b, u i ≠ v i := by
    by_contra hc; apply hne; funext i; by_contra hi; exact hc ⟨i, hi⟩
  have hne_set : (Finset.univ.filter fun i : Fin b => u i ≠ v i).Nonempty := by
    rcases h with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hmem := Finset.min'_mem (Finset.univ.filter fun i : Fin b => u i ≠ v i) hne_set
  have hne' : u ((Finset.univ.filter fun i : Fin b => u i ≠ v i).min' hne_set) ≠
      v ((Finset.univ.filter fun i : Fin b => u i ≠ v i).min' hne_set) :=
    (Finset.mem_filter.mp hmem).2
  have hidx : (⟨wordLcp u v, wordLcp_lt_of_ne hne⟩ : Fin b) =
      (Finset.univ.filter fun i : Fin b => u i ≠ v i).min' hne_set := by
    apply Fin.ext; simp [wordLcp, h]
  rwa [hidx]

/-- Symmetry of `wordLcp`. -/
lemma wordLcp_symm {b : ℕ} (u v : Fin b → ℕ) : wordLcp u v = wordLcp v u := by
  unfold wordLcp
  have hex : (∃ i : Fin b, u i ≠ v i) ↔ (∃ i : Fin b, v i ≠ u i) :=
    exists_congr fun _ => ne_comm
  by_cases h : ∃ i : Fin b, u i ≠ v i
  · have h' : ∃ i : Fin b, v i ≠ u i := hex.mp h
    simp only [h, h', ↓reduceDIte]
    congr 1
    have hfilt : (Finset.univ.filter fun i : Fin b => u i ≠ v i) =
        (Finset.univ.filter fun i : Fin b => v i ≠ u i) := by
      ext i; simp [ne_comm]
    simp_rw [hfilt]
  · have h' : ¬ ∃ i : Fin b, v i ≠ u i := fun hc => h (hex.mpr hc)
    simp only [h, h', ↓reduceDIte]

/-- Reverse depth `k = b - wordLcp u v` (`0` iff `u = v`; in `[1, b]` iff `u ≠ v`). -/
noncomputable def revDepth {b : ℕ} (u v : Fin b → ℕ) : ℕ := b - wordLcp u v

/-- Exact zero characterisation: `revDepth u v = 0 ↔ u = v`. -/
lemma revDepth_eq_zero_iff {b : ℕ} (u v : Fin b → ℕ) : revDepth u v = 0 ↔ u = v := by
  unfold revDepth
  have hle := wordLcp_le u v
  rw [show b - wordLcp u v = 0 ↔ wordLcp u v = b by omega]
  exact wordLcp_eq_self_iff u v

/-- Distinct words have reverse depth in `Finset.Icc 1 b`. -/
lemma revDepth_mem_Icc_of_ne {b : ℕ} {u v : Fin b → ℕ} (hne : u ≠ v) :
    revDepth u v ∈ Finset.Icc 1 b := by
  unfold revDepth
  have hlt := wordLcp_lt_of_ne hne
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- Symmetry of `revDepth`. -/
lemma revDepth_symm {b : ℕ} (u v : Fin b → ℕ) : revDepth u v = revDepth v u := by
  unfold revDepth; rw [wordLcp_symm]

/-- Reverse-depth-`k` slice of `offDiagCarryCov`. -/
noncomputable def revDepthCarryCov {b : ℕ} {G H : Type*} (p d : ℕ)
    (W_I : Finset (Fin b → ℕ)) (w : (Fin b → ℕ) → ℝ)
    (τ : (Fin b → ℕ) → G) (π : G → H) (k : ℕ) : ℝ :=
  ∑ u ∈ W_I, ∑ v ∈ (W_I.erase u).filter (fun v => revDepth u v = k),
    w u * w v *
      ((if τ u = τ v then (1 : ℝ) else 0) -
        (1 / (p : ℝ) ^ d) * (if π (τ u) = π (τ v) then (1 : ℝ) else 0))

/-- Reverse-depth-`k` slice of `carryCovRatio`. -/
noncomputable def revDepthCarryCovRatio {b : ℕ} {G H : Type*} (p d : ℕ)
    (W_I : Finset (Fin b → ℕ)) (w : (Fin b → ℕ) → ℝ)
    (τ : (Fin b → ℕ) → G) (π : G → H) (k : ℕ) : ℝ :=
  revDepthCarryCov p d W_I w τ π k / ((1 - 1 / (p : ℝ) ^ d) * diagEnergy W_I w)

/-- **Exact reverse-depth additive partition of `offDiagCarryCov`:**
`offDiagCarryCov = ∑ k ∈ Icc 1 b, revDepthCarryCov k`. -/
theorem offDiagCarryCov_eq_sum_revDepth {b : ℕ} {G H : Type*} (p d : ℕ)
    (W_I : Finset (Fin b → ℕ)) (w : (Fin b → ℕ) → ℝ)
    (τ : (Fin b → ℕ) → G) (π : G → H) :
    offDiagCarryCov p d W_I w τ π =
      ∑ k ∈ Finset.Icc 1 b, revDepthCarryCov p d W_I w τ π k := by
  unfold offDiagCarryCov revDepthCarryCov
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hfib := (Finset.sum_fiberwise_of_maps_to
    (s := W_I.erase u) (t := Finset.Icc 1 b) (g := revDepth u)
    (fun v hv => revDepth_mem_Icc_of_ne (Finset.mem_erase.mp hv).1.symm)
    (fun v => w u * w v *
      ((if τ u = τ v then (1 : ℝ) else 0) -
        (1 / (p : ℝ) ^ d) * (if π (τ u) = π (τ v) then (1 : ℝ) else 0)))).symm
  refine (Finset.sum_congr (by ext v; simp) (fun _ _ => rfl)).trans (hfib.trans ?_)
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr (by ext v; simp) (fun _ _ => rfl)

/-- **Exact reverse-depth additive partition of `carryCovRatio`:**
`carryCovRatio = ∑ k ∈ Icc 1 b, revDepthCarryCovRatio k`. -/
theorem carryCovRatio_eq_sum_revDepth {b : ℕ} {G H : Type*} (p d : ℕ)
    (W_I : Finset (Fin b → ℕ)) (w : (Fin b → ℕ) → ℝ)
    (τ : (Fin b → ℕ) → G) (π : G → H) :
    carryCovRatio p d W_I w τ π =
      ∑ k ∈ Finset.Icc 1 b, revDepthCarryCovRatio p d W_I w τ π k := by
  unfold carryCovRatio revDepthCarryCovRatio
  rw [← Finset.sum_div, offDiagCarryCov_eq_sum_revDepth]

/-- Same-sum words with `b - 1 ≤ wordLcp u v` must be identical. -/
theorem eq_of_sameSum_of_sub_one_le_wordLcp {b : ℕ} {u v : Fin b → ℕ}
    (hsum : ∑ j : Fin b, u j = ∑ j : Fin b, v j) (hlcp : b - 1 ≤ wordLcp u v) :
    u = v := by
  by_cases hb : b = 0
  · subst hb; funext j; exact j.elim0
  let lastIdx : Fin b := ⟨b - 1, by omega⟩
  have hpre : ∀ j : Fin b, j ≠ lastIdx → u j = v j := fun j hj => by
    have hj_lt : j.val < b - 1 := by
      have : j.val ≠ b - 1 := fun h => hj (Fin.ext h)
      omega
    exact eq_of_lt_wordLcp (by omega)
  rw [← Finset.add_sum_erase _ u (Finset.mem_univ lastIdx),
    ← Finset.add_sum_erase _ v (Finset.mem_univ lastIdx)] at hsum
  have hrest : ∑ j ∈ Finset.univ.erase lastIdx, u j = ∑ j ∈ Finset.univ.erase lastIdx, v j :=
    Finset.sum_congr rfl fun j hj => hpre j (Finset.mem_erase.mp hj).1
  have hlast : u lastIdx = v lastIdx := by omega
  funext j
  by_cases hj : j = lastIdx
  · rwa [hj]
  · exact hpre j hj

/-- **Exact `k = 1` vanishing of `revDepthCarryCov` on any constant-sum slice `W_S`.** -/
theorem revDepthCarryCov_one_eq_zero_of_sameSum {b S : ℕ} {G H : Type*} (p d : ℕ)
    (W_S : Finset (Fin b → ℕ)) (hsum : ∀ u ∈ W_S, ∑ j : Fin b, u j = S)
    (w : (Fin b → ℕ) → ℝ) (τ : (Fin b → ℕ) → G) (π : G → H) :
    revDepthCarryCov p d W_S w τ π 1 = 0 := by
  unfold revDepthCarryCov
  refine Finset.sum_eq_zero fun u hu => ?_
  have hemp : (W_S.erase u).filter (fun v => revDepth u v = 1) = ∅ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
    intro ⟨hne, hv⟩ hk
    unfold revDepth at hk
    have hlcp : b - 1 ≤ wordLcp u v := by have := wordLcp_le u v; omega
    exact hne (eq_of_sameSum_of_sub_one_le_wordLcp ((hsum u hu).trans (hsum v hv).symm) hlcp).symm
  rw [hemp, Finset.sum_empty]

/-- Exact `k = 1` vanishing of `revDepthCarryCovRatio` on any constant-sum slice `W_S`. -/
theorem revDepthCarryCovRatio_one_eq_zero_of_sameSum {b S : ℕ} {G H : Type*} (p d : ℕ)
    (W_S : Finset (Fin b → ℕ)) (hsum : ∀ u ∈ W_S, ∑ j : Fin b, u j = S)
    (w : (Fin b → ℕ) → ℝ) (τ : (Fin b → ℕ) → G) (π : G → H) :
    revDepthCarryCovRatio p d W_S w τ π 1 = 0 := by
  unfold revDepthCarryCovRatio
  rw [revDepthCarryCov_one_eq_zero_of_sameSum p d W_S hsum w τ π, zero_div]

/-- Constant-sum slice reduction: `offDiagCarryCov = ∑ k ∈ Icc 2 b, revDepthCarryCov k`. -/
theorem offDiagCarryCov_sameSum_eq_sum_revDepth_Icc_two {b S : ℕ} {G H : Type*} (p d : ℕ)
    (W_S : Finset (Fin b → ℕ)) (hsum : ∀ u ∈ W_S, ∑ j : Fin b, u j = S)
    (w : (Fin b → ℕ) → ℝ) (τ : (Fin b → ℕ) → G) (π : G → H) :
    offDiagCarryCov p d W_S w τ π =
      ∑ k ∈ Finset.Icc 2 b, revDepthCarryCov p d W_S w τ π k := by
  rw [offDiagCarryCov_eq_sum_revDepth]
  by_cases hb : b = 0
  · subst hb; simp
  · have hsplit : Finset.Icc 1 b = insert 1 (Finset.Icc 2 b) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp),
      revDepthCarryCov_one_eq_zero_of_sameSum p d W_S hsum w τ π, zero_add]

/-- Constant-sum slice reduction: `carryCovRatio = ∑ k ∈ Icc 2 b, revDepthCarryCovRatio k`. -/
theorem carryCovRatio_sameSum_eq_sum_revDepth_Icc_two {b S : ℕ} {G H : Type*} (p d : ℕ)
    (W_S : Finset (Fin b → ℕ)) (hsum : ∀ u ∈ W_S, ∑ j : Fin b, u j = S)
    (w : (Fin b → ℕ) → ℝ) (τ : (Fin b → ℕ) → G) (π : G → H) :
    carryCovRatio p d W_S w τ π =
      ∑ k ∈ Finset.Icc 2 b, revDepthCarryCovRatio p d W_S w τ π k := by
  unfold carryCovRatio revDepthCarryCovRatio
  rw [← Finset.sum_div, offDiagCarryCov_sameSum_eq_sum_revDepth_Icc_two p d W_S hsum]

/-! ## 2. Exact Multi-Shell Nested-Projection Telescoping & Convex-Combination Law -/

/-- **Exact multi-shell nested-projection telescoping identity for `offDiagCarryCov`:**
for arbitrary projections `π₁ : G₂ → G₁`, `π₀ : G₁ → H` and scales `d₁, d₂ : ℕ`,
`offDiagCarryCov p (d₁ + d₂) (π₀ ∘ π₁) = offDiagCarryCov p d₂ π₁ + p^(-d₂) * offDiagCarryCov p d₁ (π₁ ∘ τ) π₀`. -/
theorem offDiagCarryCov_nested_add {W G₁ G₂ H : Type*} (p d₁ d₂ : ℕ)
    (W_I : Finset W) (w : W → ℝ) (τ : W → G₂) (π₁ : G₂ → G₁) (π₀ : G₁ → H) :
    offDiagCarryCov p (d₁ + d₂) W_I w τ (π₀ ∘ π₁) =
      offDiagCarryCov p d₂ W_I w τ π₁ +
        (1 / (p : ℝ) ^ d₂) * offDiagCarryCov p d₁ W_I w (π₁ ∘ τ) π₀ := by
  unfold offDiagCarryCov
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  dsimp only [Function.comp_apply]
  have hpow : (1 / (p : ℝ) ^ (d₁ + d₂)) = (1 / (p : ℝ) ^ d₂) * (1 / (p : ℝ) ^ d₁) := by
    rw [pow_add, one_div_mul_one_div, mul_comm ((p : ℝ) ^ d₂)]
  rw [hpow]
  ring

/-- Nested weight for the inner `d₂`-shell in `carryCovRatio_nested_convex_comb`. -/
noncomputable def nestedWeightInner (p d₁ d₂ : ℕ) : ℝ :=
  (1 - 1 / (p : ℝ) ^ d₂) / (1 - 1 / (p : ℝ) ^ (d₁ + d₂))

/-- Nested weight for the outer `d₁`-shell in `carryCovRatio_nested_convex_comb`. -/
noncomputable def nestedWeightOuter (p d₁ d₂ : ℕ) : ℝ :=
  ((1 / (p : ℝ) ^ d₂) * (1 - 1 / (p : ℝ) ^ d₁)) / (1 - 1 / (p : ℝ) ^ (d₁ + d₂))

/-- Positivity and unit-sum normalisation of `nestedWeightInner` and `nestedWeightOuter`. -/
theorem nestedWeights_pos_and_sum_one {p d₁ d₂ : ℕ} (hp : 2 ≤ p) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    0 < nestedWeightInner p d₁ d₂ ∧
    0 < nestedWeightOuter p d₁ d₂ ∧
    nestedWeightInner p d₁ d₂ + nestedWeightOuter p d₁ d₂ = 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hpd1 : (1 : ℝ) < (p : ℝ) ^ d₁ := one_lt_pow₀ hp1 (by omega)
  have hpd2 : (1 : ℝ) < (p : ℝ) ^ d₂ := one_lt_pow₀ hp1 (by omega)
  have hpd12 : (1 : ℝ) < (p : ℝ) ^ (d₁ + d₂) := one_lt_pow₀ hp1 (by omega)
  have h1 : 0 < 1 - 1 / (p : ℝ) ^ d₁ := by
    have := (div_lt_one (by linarith : (0 : ℝ) < (p : ℝ) ^ d₁)).mpr hpd1; linarith
  have h2 : 0 < 1 - 1 / (p : ℝ) ^ d₂ := by
    have := (div_lt_one (by linarith : (0 : ℝ) < (p : ℝ) ^ d₂)).mpr hpd2; linarith
  have h12 : 0 < 1 - 1 / (p : ℝ) ^ (d₁ + d₂) := by
    have := (div_lt_one (by linarith : (0 : ℝ) < (p : ℝ) ^ (d₁ + d₂))).mpr hpd12; linarith
  have hinv2 : 0 < 1 / (p : ℝ) ^ d₂ := div_pos one_pos (by linarith)
  refine ⟨div_pos h2 h12, div_pos (mul_pos hinv2 h1) h12, ?_⟩
  unfold nestedWeightInner nestedWeightOuter
  rw [← add_div, div_eq_one_iff_eq h12.ne', pow_add]
  have hpd1_ne : (p : ℝ) ^ d₁ ≠ 0 := by linarith
  have hpd2_ne : (p : ℝ) ^ d₂ ≠ 0 := by linarith
  field_simp [hpd1_ne, hpd2_ne]
  ring

/-- **Exact convex-combination identity for `carryCovRatio`:**
for `p ≥ 2`, `d₁ ≥ 1`, `d₂ ≥ 1`,
`carryCovRatio p (d₁ + d₂) (π₀ ∘ π₁) = w₂ * carryCovRatio p d₂ π₁ + w₁ * carryCovRatio p d₁ (π₁ ∘ τ) π₀`. -/
theorem carryCovRatio_nested_convex_comb {W G₁ G₂ H : Type*} {p d₁ d₂ : ℕ}
    (hp : 2 ≤ p) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (W_I : Finset W) (w : W → ℝ) (τ : W → G₂) (π₁ : G₂ → G₁) (π₀ : G₁ → H) :
    carryCovRatio p (d₁ + d₂) W_I w τ (π₀ ∘ π₁) =
      nestedWeightInner p d₁ d₂ * carryCovRatio p d₂ W_I w τ π₁ +
        nestedWeightOuter p d₁ d₂ * carryCovRatio p d₁ W_I w (π₁ ∘ τ) π₀ := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have h1 : 1 - 1 / (p : ℝ) ^ d₁ ≠ 0 := by
    have := (div_lt_one (by linarith [one_lt_pow₀ hp1 (by omega : d₁ ≠ 0)] :
      (0 : ℝ) < (p : ℝ) ^ d₁)).mpr (one_lt_pow₀ hp1 (by omega))
    linarith
  have h2 : 1 - 1 / (p : ℝ) ^ d₂ ≠ 0 := by
    have := (div_lt_one (by linarith [one_lt_pow₀ hp1 (by omega : d₂ ≠ 0)] :
      (0 : ℝ) < (p : ℝ) ^ d₂)).mpr (one_lt_pow₀ hp1 (by omega))
    linarith
  have h12 : 1 - 1 / (p : ℝ) ^ (d₁ + d₂) ≠ 0 := by
    have := (div_lt_one (by linarith [one_lt_pow₀ hp1 (by omega : d₁ + d₂ ≠ 0)] :
      (0 : ℝ) < (p : ℝ) ^ (d₁ + d₂))).mpr (one_lt_pow₀ hp1 (by omega))
    linarith
  unfold carryCovRatio nestedWeightInner nestedWeightOuter
  rw [offDiagCarryCov_nested_add]
  by_cases hdiag : diagEnergy W_I w = 0
  · simp [hdiag]
  · have hpd1_sub : (p : ℝ) ^ d₁ - 1 ≠ 0 := by
      have := one_lt_pow₀ hp1 (by omega : d₁ ≠ 0); linarith
    have hpd2_sub : (p : ℝ) ^ d₂ - 1 ≠ 0 := by
      have := one_lt_pow₀ hp1 (by omega : d₂ ≠ 0); linarith
    field_simp [h1, h2, h12, hdiag, hpd1_sub, hpd2_sub]

/-- Explicit `p = 3, d₁ = d₂ = 1` weights: `3/4 * ρ₂ + 1/4 * ρ₁`. -/
theorem carryCovRatio_nested_p3_d1_d1 {W G₁ G₂ H : Type*}
    (W_I : Finset W) (w : W → ℝ) (τ : W → G₂) (π₁ : G₂ → G₁) (π₀ : G₁ → H) :
    carryCovRatio 3 2 W_I w τ (π₀ ∘ π₁) =
      (3 / 4 : ℝ) * carryCovRatio 3 1 W_I w τ π₁ +
        (1 / 4 : ℝ) * carryCovRatio 3 1 W_I w (π₁ ∘ τ) π₀ := by
  have h := carryCovRatio_nested_convex_comb (p := 3) (d₁ := 1) (d₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) W_I w τ π₁ π₀
  have hw2 : nestedWeightInner 3 1 1 = 3 / 4 := by unfold nestedWeightInner; norm_num
  have hw1 : nestedWeightOuter 3 1 1 = 1 / 4 := by unfold nestedWeightOuter; norm_num
  simpa only [hw2, hw1] using h

/-- Explicit `p = 5, d₁ = d₂ = 1` weights: `5/6 * ρ₂ + 1/6 * ρ₁`. -/
theorem carryCovRatio_nested_p5_d1_d1 {W G₁ G₂ H : Type*}
    (W_I : Finset W) (w : W → ℝ) (τ : W → G₂) (π₁ : G₂ → G₁) (π₀ : G₁ → H) :
    carryCovRatio 5 2 W_I w τ (π₀ ∘ π₁) =
      (5 / 6 : ℝ) * carryCovRatio 5 1 W_I w τ π₁ +
        (1 / 6 : ℝ) * carryCovRatio 5 1 W_I w (π₁ ∘ τ) π₀ := by
  have h := carryCovRatio_nested_convex_comb (p := 5) (d₁ := 1) (d₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) W_I w τ π₁ π₀
  have hw2 : nestedWeightInner 5 1 1 = 5 / 6 := by unfold nestedWeightInner; norm_num
  have hw1 : nestedWeightOuter 5 1 1 = 1 / 6 := by unfold nestedWeightOuter; norm_num
  simpa only [hw2, hw1] using h

/-- Upper-bound propagation through nested shells. -/
theorem carryCovRatio_nested_le_of_le {W G₁ G₂ H : Type*} {p d₁ d₂ : ℕ}
    (hp : 2 ≤ p) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (W_I : Finset W) (w : W → ℝ) (τ : W → G₂) (π₁ : G₂ → G₁) (π₀ : G₁ → H)
    {C : ℝ}
    (hinner : carryCovRatio p d₂ W_I w τ π₁ ≤ C)
    (houter : carryCovRatio p d₁ W_I w (π₁ ∘ τ) π₀ ≤ C) :
    carryCovRatio p (d₁ + d₂) W_I w τ (π₀ ∘ π₁) ≤ C := by
  obtain ⟨hw2_pos, hw1_pos, hsum⟩ := nestedWeights_pos_and_sum_one hp hd₁ hd₂
  rw [carryCovRatio_nested_convex_comb hp hd₁ hd₂ W_I w τ π₁ π₀]
  calc nestedWeightInner p d₁ d₂ * carryCovRatio p d₂ W_I w τ π₁ +
          nestedWeightOuter p d₁ d₂ * carryCovRatio p d₁ W_I w (π₁ ∘ τ) π₀
      ≤ nestedWeightInner p d₁ d₂ * C + nestedWeightOuter p d₁ d₂ * C :=
        add_le_add (mul_le_mul_of_nonneg_left hinner hw2_pos.le)
          (mul_le_mul_of_nonneg_left houter hw1_pos.le)
    _ = (nestedWeightInner p d₁ d₂ + nestedWeightOuter p d₁ d₂) * C := by ring
    _ = C := by rw [hsum, one_mul]

/-- Non-positivity propagation through nested shells (`C = 0`). -/
theorem carryCovRatio_nested_nonpos_of_nonpos {W G₁ G₂ H : Type*} {p d₁ d₂ : ℕ}
    (hp : 2 ≤ p) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (W_I : Finset W) (w : W → ℝ) (τ : W → G₂) (π₁ : G₂ → G₁) (π₀ : G₁ → H)
    (hinner : carryCovRatio p d₂ W_I w τ π₁ ≤ 0)
    (houter : carryCovRatio p d₁ W_I w (π₁ ∘ τ) π₀ ≤ 0) :
    carryCovRatio p (d₁ + d₂) W_I w τ (π₀ ∘ π₁) ≤ 0 :=
  carryCovRatio_nested_le_of_le hp hd₁ hd₂ W_I w τ π₁ π₀ hinner houter

/-- Composition law for `addProj`: `addProj p b d₁ ∘ addProj p (b + d₁) d₂ = addProj p b (d₁ + d₂)`. -/
lemma addProj_comp_addProj (p b d₁ d₂ : ℕ) (y : ZMod (p ^ (b + d₁ + d₂))) :
    addProj p b d₁ (addProj p (b + d₁) d₂ y) =
      ZMod.castHom (pow_dvd_pow p (by omega : b ≤ b + d₁ + d₂)) (ZMod (p ^ b)) y := by
  unfold addProj
  have hd1 : p ^ b ∣ p ^ (b + d₁) := pow_dvd_pow p (Nat.le_add_right b d₁)
  have hd2 : p ^ (b + d₁) ∣ p ^ (b + d₁ + d₂) := pow_dvd_pow p (Nat.le_add_right (b + d₁) d₂)
  exact DFunLike.congr_fun (ZMod.castHom_comp hd1 hd2) y

end CollatzAnalytic.KrasikovReverseDepthPartitionAndSubexpThresholdBase

/- APAF Bioinformatics | KrasikovReverseDepthPartitionAndSubexpThresholdBase.lean | Approved | 2026-12-28 -/
