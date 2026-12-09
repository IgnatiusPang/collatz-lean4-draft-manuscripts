/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CollatzAnalytic.TwoSwapCutRotation

/-!
# Carry-Mode Flip Linearisation & Zero-Drift Cramér Tilt (`SharpEntropyCarryAndTilt`)

Supporting module for Campaign 18B (`SharpEntropyValleyAndCarryModes`), isolating the
two exact carry-mode / Cramér-tilted renewal identities:

1. **`adjacent_pair_flip_wordC_and_two_adic_lift_step` (Method 1 Rademacher Linearisation):**
   Flipping an adjacent `{10 ↦ 01}` pair `(w p = true, w (p+1) = false)` preserves
   `onesTotal K` and downstream `onesAfter K · (p+1)`, shifts `wordC K` by
   `3 ^ onesAfter K w (p + 1) * 2 ^ p`, and linearises the `ZMod (2 ^ (K + M))` carry lift
   into an additive step `-3 ^ onesAfter K w (p + 1) * 2 ^ p`.
2. **`tilted_geom_zero_drift_and_pair_sum_uniformity` (Method 2 Cramér Tilt):**
   At critical tilt `cramerZeroDriftTilt = 1 - log 2 / log 3`, the geometric mean halving
   equals `log 3 / log 2`, while conditional pair-sum weights remain identically `1 / (c - 1)`
   for every `q ∈ (0, 1)`.
-/

namespace CollatzAnalytic.SharpEntropyCarryAndTilt

open scoped BigOperators
open Real
open CollatzAnalytic.TwoSwapCutRotation

/-! ## 1. Method 1: Adjacent `{10 ↦ 01}` Flip Linearisation in `wordC` & `ZMod (2^(K+M))` -/

/-- Flips an adjacent `(true, false)` pair at `(p, p + 1)` to `(false, true)`. -/
def flipAdjPair (p : ℕ) (w : ℕ → Bool) : ℕ → Bool :=
  fun i => if i = p then false else if i = p + 1 then true else w i

private lemma flipAdjPair_onesTotal_eq (K p : ℕ) (w : ℕ → Bool)
    (hp : p + 1 < K) (hwp : w p = true) (hwp1 : w (p + 1) = false) :
    onesTotal K (flipAdjPair p w) = onesTotal K w := by
  let S_orig := (Finset.range K).filter (fun i => w i = true)
  let S_flip := (Finset.range K).filter (fun i => flipAdjPair p w i = true)
  let σ : ℕ → ℕ := fun i => if i = p then p + 1 else if i = p + 1 then p else i
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    rcases hi with ⟨hiK, hfi⟩
    by_cases hip : i = p
    · simp only [flipAdjPair, hip, ↓reduceIte] at hfi
      exact False.elim (Bool.false_ne_true hfi)
    · by_cases hip1 : i = p + 1
      · simp only [σ, hip1, show p + 1 ≠ p by omega, ↓reduceIte]
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hwp⟩
      · have hwi : w i = true := by
          simp only [flipAdjPair, hip, hip1, ↓reduceIte] at hfi
          exact hfi
        simp only [σ, hip, hip1, ↓reduceIte]
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiK, hwi⟩
  · intro a _ b _ hab
    dsimp only [σ] at hab
    split_ifs at hab <;> omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    rcases hj with ⟨hjK, hwj⟩
    by_cases hjp : j = p
    · refine ⟨p + 1, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, by simp [flipAdjPair]⟩
      · simp [σ, hjp]
    · have hjp1 : j ≠ p + 1 := by
        intro heq; rw [heq] at hwj; simp [hwj] at hwp1
      refine ⟨j, ?_, ?_⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hjK, by simp [flipAdjPair, hjp, hjp1, hwj]⟩
      · simp [σ, hjp, hjp1]

private lemma flipAdjPair_onesAfter_eq_of_le (K p k : ℕ) (w : ℕ → Bool)
    (hp : p + 1 < K) (hwp : w p = true) (hwp1 : w (p + 1) = false)
    (hk : k < p ∨ p + 1 ≤ k) :
    onesAfter K (flipAdjPair p w) k = onesAfter K w k := by
  let S_orig := (Finset.Ioo k K).filter (fun i => w i = true)
  let S_flip := (Finset.Ioo k K).filter (fun i => flipAdjPair p w i = true)
  let σ : ℕ → ℕ := fun i => if i = p then p + 1 else if i = p + 1 then p else i
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hi
    rcases hi with ⟨⟨hki, hiK⟩, hfi⟩
    by_cases hip : i = p
    · simp only [flipAdjPair, hip, ↓reduceIte] at hfi
      exact False.elim (Bool.false_ne_true hfi)
    · by_cases hip1 : i = p + 1
      · have hkp : k < p := by omega
        simp only [σ, hip1, show p + 1 ≠ p by omega, ↓reduceIte]
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hkp, by omega⟩, hwp⟩
      · have hwi : w i = true := by
          simp only [flipAdjPair, hip, hip1, ↓reduceIte] at hfi
          exact hfi
        simp only [σ, hip, hip1, ↓reduceIte]
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hki, hiK⟩, hwi⟩
  · intro a _ b _ hab
    dsimp only [σ] at hab
    split_ifs at hab <;> omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hj
    rcases hj with ⟨⟨hkj, hjK⟩, hwj⟩
    by_cases hjp : j = p
    · have hkp1 : k < p + 1 := by omega
      refine ⟨p + 1, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hkp1, hp⟩, by simp [flipAdjPair]⟩
      · simp [σ, hjp]
    · have hjp1 : j ≠ p + 1 := by
        intro heq; rw [heq] at hwj; simp [hwj] at hwp1
      refine ⟨j, ?_, ?_⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_Ioo.mpr ⟨hkj, hjK⟩, by simp [flipAdjPair, hjp, hjp1, hwj]⟩
      · simp [σ, hjp, hjp1]

private lemma onesAfter_eq_succ_of_false (K p : ℕ) (w : ℕ → Bool)
    (hwp1 : w (p + 1) = false) :
    onesAfter K w p = onesAfter K w (p + 1) := by
  unfold onesAfter
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_Ioo]
  constructor
  · rintro ⟨⟨hpi, hiK⟩, hwi⟩
    have hne : i ≠ p + 1 := by intro heq; rw [heq] at hwi; simp [hwi] at hwp1
    exact ⟨⟨by omega, hiK⟩, hwi⟩
  · rintro ⟨⟨hp1i, hiK⟩, hwi⟩
    exact ⟨⟨by omega, hiK⟩, hwi⟩

theorem adjacent_pair_flip_wordC_and_two_adic_lift_step (K M p : ℕ) (w : ℕ → Bool)
    (hp : p + 1 < K) (hwp : w p = true) (hwp1 : w (p + 1) = false)
    (u₁ u₂ : ℕ)
    (hdvd₁ : 2 ^ (K + M) ∣ 3 ^ onesTotal K w * u₁ + wordC K w)
    (hdvd₂ : 2 ^ (K + M) ∣ 3 ^ onesTotal K (flipAdjPair p w) * u₂ + wordC K (flipAdjPair p w)) :
    onesTotal K (flipAdjPair p w) = onesTotal K w ∧
    onesAfter K (flipAdjPair p w) (p + 1) = onesAfter K w (p + 1) ∧
    wordC K (flipAdjPair p w) = wordC K w + 3 ^ onesAfter K w (p + 1) * 2 ^ p ∧
    (3 : ZMod (2 ^ (K + M))) ^ onesTotal K w *
        (((u₂ : ℕ) : ZMod (2 ^ (K + M))) - ((u₁ : ℕ) : ZMod (2 ^ (K + M)))) =
      -(((3 ^ onesAfter K w (p + 1) * 2 ^ p : ℕ) : ZMod (2 ^ (K + M)))) := by
  have htot := flipAdjPair_onesTotal_eq K p w hp hwp hwp1
  have hoap1 := flipAdjPair_onesAfter_eq_of_le K p (p + 1) w hp hwp hwp1 (Or.inr le_rfl)
  have hfalse_oa := onesAfter_eq_succ_of_false K p w hwp1
  let f : ℕ → ℕ := fun k => if w k then 3 ^ onesAfter K w k * 2 ^ k else 0
  let g : ℕ → ℕ :=
    fun k => if flipAdjPair p w k then 3 ^ onesAfter K (flipAdjPair p w) k * 2 ^ k else 0
  have hdiff_pts : ∀ k ∈ Finset.range K, k ≠ p → k ≠ p + 1 → g k = f k := by
    intro k _ hkp hkp1
    have hoa := flipAdjPair_onesAfter_eq_of_le K p k w hp hwp hwp1 (by omega)
    dsimp only [f, g, flipAdjPair]
    simp only [hkp, hkp1, ↓reduceIte, hoa]
  have hp_mem : p ∈ Finset.range K := Finset.mem_range.mpr (by omega)
  have hp1_mem : p + 1 ∈ (Finset.range K).erase p :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hp⟩
  have hword_orig : wordC K w =
      f p + f (p + 1) + ∑ k ∈ ((Finset.range K).erase p).erase (p + 1), f k := by
    change ∑ k ∈ Finset.range K, f k = _
    rw [← Finset.add_sum_erase (Finset.range K) f hp_mem,
      ← Finset.add_sum_erase ((Finset.range K).erase p) f hp1_mem]
    ring
  have hword_flip : wordC K (flipAdjPair p w) =
      g p + g (p + 1) + ∑ k ∈ ((Finset.range K).erase p).erase (p + 1), g k := by
    change ∑ k ∈ Finset.range K, g k = _
    rw [← Finset.add_sum_erase (Finset.range K) g hp_mem,
      ← Finset.add_sum_erase ((Finset.range K).erase p) g hp1_mem]
    ring
  have hsum_rest :
      ∑ k ∈ ((Finset.range K).erase p).erase (p + 1), g k =
        ∑ k ∈ ((Finset.range K).erase p).erase (p + 1), f k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    exact hdiff_pts k hk.2.2 hk.2.1 hk.1
  have hfp : f p = 3 ^ onesAfter K w (p + 1) * 2 ^ p := by
    dsimp only [f]; simp [hwp, hfalse_oa]
  have hfp1 : f (p + 1) = 0 := by dsimp only [f]; simp [hwp1]
  have hgp : g p = 0 := by dsimp only [g, flipAdjPair]; simp
  have hgp1 : g (p + 1) = 2 * (3 ^ onesAfter K w (p + 1) * 2 ^ p) := by
    dsimp only [g, flipAdjPair]
    simp only [show p + 1 ≠ p by omega, ↓reduceIte, hoap1, pow_succ]
    ring
  have hword_eq : wordC K (flipAdjPair p w) = wordC K w + 3 ^ onesAfter K w (p + 1) * 2 ^ p := by
    rw [hword_flip, hword_orig, hsum_rest, hfp, hfp1, hgp, hgp1]
    ring
  have hz1 : ((3 ^ onesTotal K w * u₁ + wordC K w : ℕ) : ZMod (2 ^ (K + M))) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd₁
  have hz2 : ((3 ^ onesTotal K (flipAdjPair p w) * u₂ +
      wordC K (flipAdjPair p w) : ℕ) : ZMod (2 ^ (K + M))) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd₂
  rw [htot, hword_eq] at hz2
  refine ⟨htot, hoap1, hword_eq, ?_⟩
  push_cast at hz1 hz2 ⊢
  linear_combination hz2 - hz1

/-! ## 2. Method 2: Zero-Drift Cramér Tilt & Pair-Sum Uniformity -/

/-- Exact Cramér exponential tilt giving mean halving `E[k] = log 3 / log 2`. -/
noncomputable def cramerZeroDriftTilt : ℝ :=
  1 - Real.log 2 / Real.log 3

private lemma tilted_geom_mean_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' k : ℕ, ((k + 1 : ℝ) * ((1 - q) * q ^ k))) = 1 / (1 - q) := by
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  have hs1 : HasSum (fun k : ℕ => (1 - q) * ((k : ℝ) * q ^ k)) ((1 - q) * (q / (1 - q) ^ 2)) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left (1 - q)
  have hs2 : HasSum (fun k : ℕ => (1 - q) * q ^ k) ((1 - q) * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 hq1).mul_left (1 - q)
  have hadd := hs1.add hs2
  have hfun : (fun k : ℕ => (1 - q) * ((k : ℝ) * q ^ k) + (1 - q) * q ^ k) =
      fun k : ℕ => (k + 1 : ℝ) * ((1 - q) * q ^ k) := by
    funext k; ring
  rw [hfun] at hadd
  rw [hadd.tsum_eq]
  have hne : 1 - q ≠ 0 := by linarith
  field_simp [hne]
  ring

theorem tilted_geom_zero_drift_and_pair_sum_uniformity :
    (0 < cramerZeroDriftTilt ∧ cramerZeroDriftTilt < 1) ∧
    (∑' k : ℕ, ((k + 1 : ℝ) * ((1 - cramerZeroDriftTilt) * cramerZeroDriftTilt ^ k))) =
      Real.log 3 / Real.log 2 ∧
    (∀ (q : ℝ) (c k₁ : ℕ), 0 < q → q < 1 → 2 ≤ c → 1 ≤ k₁ → k₁ < c →
      (((1 - q) * q ^ (k₁ - 1)) * ((1 - q) * q ^ (c - k₁ - 1))) /
        (∑ j ∈ Finset.Ico 1 c, ((1 - q) * q ^ (j - 1)) * ((1 - q) * q ^ (c - j - 1))) =
        1 / ((c - 1 : ℕ) : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlt : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hratio0 : 0 < Real.log 2 / Real.log 3 := div_pos hlog2 hlog3
  have hratio1 : Real.log 2 / Real.log 3 < 1 := (div_lt_one hlog3).mpr hlt
  have hq_bounds : 0 < cramerZeroDriftTilt ∧ cramerZeroDriftTilt < 1 := by
    unfold cramerZeroDriftTilt
    constructor <;> linarith
  have hmean :
      (∑' k : ℕ, ((k + 1 : ℝ) * ((1 - cramerZeroDriftTilt) * cramerZeroDriftTilt ^ k))) =
        Real.log 3 / Real.log 2 := by
    rw [tilted_geom_mean_eq hq_bounds.1.le hq_bounds.2]
    unfold cramerZeroDriftTilt
    have h1m : 1 - (1 - Real.log 2 / Real.log 3) = Real.log 2 / Real.log 3 := by ring
    rw [h1m, one_div_div]
  refine ⟨hq_bounds, hmean, ?_⟩
  intro q c k₁ hq0 hq1 hc hk₁ hk₁c
  have hterm_eq : ∀ j : ℕ, 1 ≤ j → j < c →
      ((1 - q) * q ^ (j - 1)) * ((1 - q) * q ^ (c - j - 1)) = (1 - q) ^ 2 * q ^ (c - 2) := by
    intro j hj1 hjc
    have hexp : (j - 1) + (c - j - 1) = c - 2 := by omega
    calc ((1 - q) * q ^ (j - 1)) * ((1 - q) * q ^ (c - j - 1))
        = (1 - q) ^ 2 * (q ^ (j - 1) * q ^ (c - j - 1)) := by ring
      _ = (1 - q) ^ 2 * q ^ ((j - 1) + (c - j - 1)) := by rw [pow_add]
      _ = (1 - q) ^ 2 * q ^ (c - 2) := by rw [hexp]
  have hnum := hterm_eq k₁ hk₁ hk₁c
  have hsum : ∑ j ∈ Finset.Ico 1 c, ((1 - q) * q ^ (j - 1)) * ((1 - q) * q ^ (c - j - 1)) =
      ((c - 1 : ℕ) : ℝ) * ((1 - q) ^ 2 * q ^ (c - 2)) := by
    have hcongr : ∑ j ∈ Finset.Ico 1 c, ((1 - q) * q ^ (j - 1)) * ((1 - q) * q ^ (c - j - 1)) =
        ∑ _j ∈ Finset.Ico 1 c, (1 - q) ^ 2 * q ^ (c - 2) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      exact hterm_eq j hj.1 hj.2
    rw [hcongr, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [hnum, hsum]
  have h1mq_ne : (1 - q) ≠ 0 := by linarith
  have hq_ne : q ≠ 0 := hq0.ne'
  have hc1_ne : ((c - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < c - 1 := by omega
    exact Nat.cast_ne_zero.mpr this.ne'
  field_simp [h1mq_ne, hq_ne, hc1_ne]

end CollatzAnalytic.SharpEntropyCarryAndTilt
