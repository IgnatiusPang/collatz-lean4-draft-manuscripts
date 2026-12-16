/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.OneBlockDispersionHoverExpulsionAndGlobal35TubeCore

/-!
# Tube Drift Linearity, First-Divergence Valuation, & Exact `wordShortcutOut` Fibre Cap (`Track 61C`, `#436`)

Advances `Tier 3A` (`TubeOutputModTwoPowL2Bound`) unconditionally (`0` extra premises):

1. **`tube_strip_wordC_linear_bound`:**
   For every word `u : Fin K → Bool` in `inFixedStrip (log 2 / log 3) a_base W_strip K`
   (`0 ≤ W_strip`), collapses `wordC K (extendWord K u)` from `O(3^A * 2^K)` down to the
   sharp linear bound `(wordC K (extendWord K u) : ℝ) ≤ (3 : ℝ) ^ W_strip * (K : ℝ) * (2 : ℝ) ^ K`.
2. **`first_divergence_wordC_two_adic_valuation`:**
   For any `u₁ u₂ : Fin K → Bool` sharing `onesTotal K (extendWord K u₁) = onesTotal K (extendWord K u₂)`
   whose first differing bit is `j_* < K`, proves exact `2`-adic valuation lock
   `2^j_* ∣ (wordC K w₁ : ℤ) - (wordC K w₂ : ℤ)` and `¬ 2^(j_* + 1) ∣ (wordC K w₁ : ℤ) - (wordC K w₂ : ℤ)`.
3. **`exact_wordShortcutOut_tube_fibre_linear_cap` & `large_modulus_tube_output_l2_unconditional` (`#436`):**
   Proves every exact integer fibre `{u ∈ U | wordShortcutOut K (extendWord K u) = y}` has size
   `≤ 3^(W_strip - a_base) * K + 1` (`0` premises), immediately discharging `L²` dispersion
   whenever `3^A + 3^W_strip * K + 1 ≤ 2^M`.
-/

namespace CollatzAnalytic.TubeDriftLinearityAndExactShortcutFibreLogCapCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SpitzerBallotCore
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase
open CollatzAnalytic.ZeroCarryHighWordPointConvolutionCore
open CollatzAnalytic.HighCarryShortcutOutputFibreMultiplicityCore

/-! ## 1. Prefix-Suffix `ones` Split & Tube Drift Linearity (`wordC ≤ 3^W * K * 2^K`) -/

lemma finOnesPrefix_eq_onesTotal_extend (K : ℕ) (u : Fin K → Bool) :
    finOnesPrefix K u = onesTotal K (extendWord K u) := by
  unfold finOnesPrefix onesTotal
  refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
  · intro i hi
    have hfi := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, by simpa [extendWord, i.2] using hfi.2⟩
  · intro i₁ _ i₂ _ h; exact Fin.ext h
  · intro j hj
    have hfj := Finset.mem_filter.mp hj
    have hjK : j < K := Finset.mem_range.mp hfj.1
    exact ⟨⟨j, hjK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjK,
      by simpa [extendWord, hjK] using hfj.2⟩, rfl⟩

lemma finOnesPrefix_add_onesAfter_eq (K k : ℕ) (hk : k < K) (u : Fin K → Bool) :
    finOnesPrefix (k + 1) u + onesAfter K (extendWord K u) k = finOnesPrefix K u := by
  have hdisj : Disjoint ((Finset.range (k + 1)).filter (fun i => extendWord K u i = true))
      ((Finset.Ioo k K).filter (fun i => extendWord K u i = true)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi1).1
    have h2 := Finset.mem_Ioo.mp (Finset.mem_filter.mp hi2).1
    omega
  have hunion : (Finset.range (k + 1)).filter (fun i => extendWord K u i = true) ∪
      (Finset.Ioo k K).filter (fun i => extendWord K u i = true) =
      (Finset.range K).filter (fun i => extendWord K u i = true) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]
    constructor
    · rintro (⟨h, hw⟩ | ⟨h, hw⟩) <;> exact ⟨by omega, hw⟩
    · rintro ⟨h, hw⟩
      by_cases hik : i < k + 1
      · exact Or.inl ⟨hik, hw⟩
      · exact Or.inr ⟨⟨by omega, h⟩, hw⟩
  have hcard_pref : finOnesPrefix (k + 1) u =
      ((Finset.range (k + 1)).filter (fun i => extendWord K u i = true)).card := by
    unfold finOnesPrefix
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi
      have hfi := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hfi.1, by simpa [extendWord, i.2] using hfi.2⟩
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro j hj
      have hfj := Finset.mem_filter.mp hj
      have hj1 : j < k + 1 := Finset.mem_range.mp hfj.1
      have hjK : j < K := by omega
      exact ⟨⟨j, hjK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1,
        by simpa [extendWord, hjK] using hfj.2⟩, rfl⟩
  rw [finOnesPrefix_eq_onesTotal_extend, hcard_pref]
  unfold onesAfter onesTotal
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma three_rpow_log2_div_log3_eq_two (x : ℝ) :
    (3 : ℝ) ^ (x * (Real.log 2 / Real.log 3)) = (2 : ℝ) ^ x := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by norm_num)]
  congr 1
  field_simp [hl3.ne']

/-- **Tube Strip Linear Drift Ceiling (`0` Premises, `Track 61C`, `#436`):**
Inside `inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip K`, every step weight `3^(onesAfter) * 2^k`
is bounded by `3^W_strip * 2^K`, collapsing `wordC K (extendWord K u)` to `≤ 3^W_strip * K * 2^K`. -/
theorem tube_strip_wordC_linear_bound (a_base W_strip : ℝ) (_hW_nn : 0 ≤ W_strip)
    (K : ℕ) (u : Fin K → Bool)
    (hstrip : inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip K u) :
    (wordC K (extendWord K u) : ℝ) ≤ (3 : ℝ) ^ W_strip * (K : ℝ) * (2 : ℝ) ^ K := by
  have hK_bd := hstrip K le_rfl
  have hterm : ∀ k ∈ Finset.range K,
      (if extendWord K u k then (3 : ℝ) ^ onesAfter K (extendWord K u) k * (2 : ℝ) ^ k else 0) ≤
        (3 : ℝ) ^ W_strip * (2 : ℝ) ^ K := fun k hk => by
    have hk_lt : k < K := Finset.mem_range.mp hk
    split_ifs
    · have hk1_bd := hstrip (k + 1) (by omega)
      have hsplit := finOnesPrefix_add_onesAfter_eq K k hk_lt u
      have hsplit_R : (finOnesPrefix (k + 1) u : ℝ) + (onesAfter K (extendWord K u) k : ℝ) =
          (finOnesPrefix K u : ℝ) := by exact_mod_cast hsplit
      let α : ℝ := Real.log 2 / Real.log 3
      have hα_nn : 0 ≤ α := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
      have hoa_le : (onesAfter K (extendWord K u) k : ℝ) ≤
          W_strip + ((K : ℝ) - (k : ℝ)) * α := by
        have hk_le1 : ((k : ℝ)) * α ≤ ((k + 1 : ℕ) : ℝ) * α := by
          push_cast; exact mul_le_mul_of_nonneg_right (by linarith) hα_nn
        linarith only [hK_bd.2, hk1_bd.1, hsplit_R, hk_le1]
      have hpow_le : (3 : ℝ) ^ (onesAfter K (extendWord K u) k : ℝ) ≤
          (3 : ℝ) ^ (W_strip + ((K : ℝ) - (k : ℝ)) * α) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hoa_le
      have hrpow_id : (3 : ℝ) ^ (W_strip + ((K : ℝ) - (k : ℝ)) * α) * (2 : ℝ) ^ k =
          (3 : ℝ) ^ W_strip * (2 : ℝ) ^ K := by
        rw [Real.rpow_add (by norm_num), three_rpow_log2_div_log3_eq_two,
          Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
        have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [h2k_ne]
      calc (3 : ℝ) ^ onesAfter K (extendWord K u) k * (2 : ℝ) ^ k
          = (3 : ℝ) ^ (onesAfter K (extendWord K u) k : ℝ) * (2 : ℝ) ^ k := by rw [Real.rpow_natCast]
        _ ≤ (3 : ℝ) ^ (W_strip + ((K : ℝ) - (k : ℝ)) * α) * (2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hpow_le (by positivity)
        _ = (3 : ℝ) ^ W_strip * (2 : ℝ) ^ K := hrpow_id
    · positivity
  unfold wordC
  push_cast
  calc ∑ k ∈ Finset.range K,
        (if extendWord K u k then (3 : ℝ) ^ onesAfter K (extendWord K u) k * (2 : ℝ) ^ k else 0)
      ≤ ∑ _k ∈ Finset.range K, ((3 : ℝ) ^ W_strip * (2 : ℝ) ^ K) := Finset.sum_le_sum hterm
    _ = (3 : ℝ) ^ W_strip * (K : ℝ) * (2 : ℝ) ^ K := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-! ## 2. First-Divergence `2`-Adic Valuation Lock on `wordC(u₁) - wordC(u₂)` -/

private lemma tdl_onesAfter_prefix_eq {K : ℕ} {w₁ w₂ : ℕ → Bool} (hA : onesTotal K w₁ = onesTotal K w₂)
    {j : ℕ} (hj : ∀ i < j, w₁ i = w₂ i) {k : ℕ} (hk : k < j) (hkK : k < K) :
    onesAfter K w₁ k = onesAfter K w₂ k := by
  have hpref : ∀ w : ℕ → Bool, ((Finset.range (k + 1)).filter (fun i => w i = true)).card +
      onesAfter K w k = onesTotal K w := fun w => by
    have hd : Disjoint ((Finset.range (k + 1)).filter (fun i => w i = true))
        ((Finset.Ioo k K).filter (fun i => w i = true)) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi1).1
      have h2 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hi2).1).1
      omega
    have hu : (Finset.range (k + 1)).filter (fun i => w i = true) ∪
        (Finset.Ioo k K).filter (fun i => w i = true) =
        (Finset.range K).filter (fun i => w i = true) := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]
      constructor
      · rintro (⟨h, hw⟩ | ⟨h, hw⟩) <;> exact ⟨by omega, hw⟩
      · rintro ⟨h, hw⟩
        by_cases hik : i < k + 1
        · exact Or.inl ⟨hik, hw⟩
        · exact Or.inr ⟨⟨by omega, h⟩, hw⟩
    unfold onesAfter onesTotal; rw [← Finset.card_union_of_disjoint hd, hu]
  have hp_eq : ((Finset.range (k + 1)).filter (fun i => w₁ i = true)).card =
      ((Finset.range (k + 1)).filter (fun i => w₂ i = true)).card := by
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨hi, hw⟩ => ⟨hi, by rwa [← hj i (by omega)]⟩,
           fun ⟨hi, hw⟩ => ⟨hi, by rwa [hj i (by omega)]⟩⟩
  have h1 := hpref w₁; have h2 := hpref w₂
  omega

/-- **First-Divergence `2`-Adic Valuation Lock (`0` Premises, `Track 61C`, `#436`):**
For any words `u₁, u₂` of equal `onesTotal` first differing at index `j_* < K`,
`2^j_* ∣ (wordC K w₁ : ℤ) - (wordC K w₂ : ℤ)` and `¬ 2^(j_* + 1) ∣ (wordC K w₁ : ℤ) - (wordC K w₂ : ℤ)`. -/
theorem first_divergence_wordC_two_adic_valuation (K jStar : ℕ) (hjK : jStar < K)
    (u₁ u₂ : Fin K → Bool)
    (hA : onesTotal K (extendWord K u₁) = onesTotal K (extendWord K u₂))
    (hpre : ∀ i < jStar, extendWord K u₁ i = extendWord K u₂ i)
    (hdiff : extendWord K u₁ jStar ≠ extendWord K u₂ jStar) :
    ((2 : ℤ) ^ jStar ∣ ((wordC K (extendWord K u₁) : ℤ) - (wordC K (extendWord K u₂) : ℤ))) ∧
    ¬ ((2 : ℤ) ^ (jStar + 1) ∣ ((wordC K (extendWord K u₁) : ℤ) - (wordC K (extendWord K u₂) : ℤ))) := by
  let w₁ := extendWord K u₁
  let w₂ := extendWord K u₂
  let f : (ℕ → Bool) → ℕ → ℤ := fun w k =>
    if w k then (3 : ℤ) ^ onesAfter K w k * (2 : ℤ) ^ k else 0
  have hsplit : ∀ w : ℕ → Bool, (wordC K w : ℤ) =
      (∑ k ∈ Finset.range jStar, f w k) + f w jStar + ∑ k ∈ Finset.Ioo jStar K, f w k := fun w => by
    unfold wordC
    have hdisj1 : Disjoint (Finset.range jStar) (Finset.Ioo jStar K) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      have h1 := Finset.mem_range.mp hi1; have h2 := (Finset.mem_Ioo.mp hi2).1; omega
    have hnot : jStar ∉ Finset.Ioo jStar K := by simp
    have hset : Finset.range K = insert jStar (Finset.range jStar ∪ Finset.Ioo jStar K) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioo]; omega
    have hnot_u : jStar ∉ Finset.range jStar ∪ Finset.Ioo jStar K := by
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioo]; omega
    push_cast
    rw [hset, Finset.sum_insert hnot_u, Finset.sum_union hdisj1]
    change f w jStar + (∑ k ∈ Finset.range jStar, f w k + ∑ k ∈ Finset.Ioo jStar K, f w k) = _
    ring
  have hpre_eq : ∑ k ∈ Finset.range jStar, f w₁ k = ∑ k ∈ Finset.range jStar, f w₂ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkj : k < jStar := Finset.mem_range.mp hk
    dsimp [f, w₁, w₂]
    rw [hpre k hkj, tdl_onesAfter_prefix_eq hA hpre hkj (hkj.trans hjK)]
  have htail_dvd : ∀ w : ℕ → Bool, (2 : ℤ) ^ (jStar + 1) ∣ ∑ k ∈ Finset.Ioo jStar K, f w k := fun w => by
    refine Finset.dvd_sum fun k hk => ?_
    have hjk : jStar + 1 ≤ k := (Finset.mem_Ioo.mp hk).1
    dsimp [f]
    split_ifs
    · exact dvd_mul_of_dvd_right (pow_dvd_pow (2 : ℤ) hjk) _
    · exact dvd_zero _
  have hdiff_eq : (wordC K w₁ : ℤ) - (wordC K w₂ : ℤ) =
      (f w₁ jStar - f w₂ jStar) + (∑ k ∈ Finset.Ioo jStar K, f w₁ k - ∑ k ∈ Finset.Ioo jStar K, f w₂ k) := by
    rw [hsplit w₁, hsplit w₂, hpre_eq]; ring
  have htail_diff_dvd : (2 : ℤ) ^ (jStar + 1) ∣
      ∑ k ∈ Finset.Ioo jStar K, f w₁ k - ∑ k ∈ Finset.Ioo jStar K, f w₂ k :=
    dvd_sub (htail_dvd w₁) (htail_dvd w₂)
  have hj_dvd_tail : (2 : ℤ) ^ jStar ∣
      ∑ k ∈ Finset.Ioo jStar K, f w₁ k - ∑ k ∈ Finset.Ioo jStar K, f w₂ k :=
    (pow_dvd_pow (2 : ℤ) (Nat.le_succ jStar)).trans htail_diff_dvd
  have h3pow_mod2 : ∀ m : ℕ, (3 : ℤ) ^ m % 2 = 1 := fun m => by
    induction m with
    | zero => norm_num
    | succ s ih => rw [pow_succ, Int.mul_emod, ih]; norm_num
  have hodd_pow3 : ∀ m : ℕ, ¬ ((2 : ℤ) ∣ (3 : ℤ) ^ m) := fun m ⟨q, hq⟩ => by
    have := h3pow_mod2 m
    omega
  have hj_eq_alt : (f w₁ jStar - f w₂ jStar = (3 : ℤ) ^ onesAfter K w₁ jStar * (2 : ℤ) ^ jStar) ∨
      (f w₁ jStar - f w₂ jStar = -((3 : ℤ) ^ onesAfter K w₂ jStar * (2 : ℤ) ^ jStar)) := by
    dsimp [f]
    cases h1 : w₁ jStar <;> cases h2 : w₂ jStar
    · exact absurd (h1.trans h2.symm) hdiff
    · right; simp
    · left; simp
    · exact absurd (h1.trans h2.symm) hdiff
  have hj_dvd_mid : (2 : ℤ) ^ jStar ∣ f w₁ jStar - f w₂ jStar := by
    rcases hj_eq_alt with h | h <;> rw [h]
    · exact dvd_mul_left _ _
    · exact dvd_neg.mpr (dvd_mul_left _ _)
  have hj_ndvd_mid : ¬ ((2 : ℤ) ^ (jStar + 1) ∣ f w₁ jStar - f w₂ jStar) := by
    intro hd
    have hcore : ∀ m : ℕ, ¬ ((2 : ℤ) ^ (jStar + 1) ∣ (3 : ℤ) ^ m * (2 : ℤ) ^ jStar) := fun m hdm => by
      rw [pow_succ] at hdm
      have hnz : (2 : ℤ) ^ jStar ≠ 0 := by positivity
      have hmul : (2 : ℤ) ∣ (3 : ℤ) ^ m := by
        obtain ⟨q, hq⟩ := hdm
        refine ⟨q, ?_⟩
        exact mul_right_cancel₀ hnz (by linear_combination hq)
      exact hodd_pow3 m hmul
    rcases hj_eq_alt with h | h <;> rw [h] at hd
    · exact hcore _ hd
    · exact hcore _ (dvd_neg.mp hd)
  refine ⟨?_, ?_⟩
  · rw [hdiff_eq]; exact dvd_add hj_dvd_mid hj_dvd_tail
  · intro hd_all
    rw [hdiff_eq] at hd_all
    exact hj_ndvd_mid ((dvd_add_left htail_diff_dvd).mp hd_all)

/-! ## 3. Exact `O(K)` Fibre Cap & Large-`M` Unconditional `L²` Dispersion (`#436`) -/

/-- **Exact `wordShortcutOut` Integer Fibre `O(K)` Cap & Large-`M` `L²` Dispersion (`0` Premises, `#436`):** -/
theorem exact_wordShortcutOut_tube_fibre_linear_cap (a_base W_strip : ℝ) (hW_nn : 0 ≤ W_strip)
    (K A : ℕ) :
    let U := (Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip K)).filter
      (fun u => onesTotal K (extendWord K u) = A)
    (∀ u ∈ U, (3 : ℝ) ^ a_base * (2 : ℝ) ^ K ≤ (3 : ℝ) ^ A ∧
      (wordShortcutOut K (extendWord K u) : ℝ) < (3 : ℝ) ^ A + (3 : ℝ) ^ W_strip * (K : ℝ) + 1) ∧
    (∀ y : ℕ, ((U.filter (fun u => wordShortcutOut K (extendWord K u) = y)).card : ℝ) ≤
      (3 : ℝ) ^ (W_strip - a_base) * (K : ℝ) + 1) ∧
    (∀ M : ℕ, (3 : ℝ) ^ A + (3 : ℝ) ^ W_strip * (K : ℝ) + 1 ≤ (2 : ℝ) ^ M →
      ∑ x : ZMod (2 ^ M),
        (((U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ)) ^ 2 ≤
        ((3 : ℝ) ^ (W_strip - a_base) * (K : ℝ) + 1) * (U.card : ℝ)) := by
  intro U
  have h3a_pos : (0 : ℝ) < (3 : ℝ) ^ a_base := Real.rpow_pos_of_pos (by norm_num) _
  have h3A_pos : (0 : ℝ) < (3 : ℝ) ^ A := by positivity
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have h3A_base : ∀ u ∈ U, (3 : ℝ) ^ a_base * (2 : ℝ) ^ K ≤ (3 : ℝ) ^ A := fun u hu => by
    have hu_mem := Finset.mem_filter.mp hu
    have hstrip := (Finset.mem_filter.mp hu_mem.1).2
    have hK_bd := (hstrip K le_rfl).1
    rw [finOnesPrefix_eq_onesTotal_extend, hu_mem.2] at hK_bd
    have hle_exp : a_base + (K : ℝ) * (Real.log 2 / Real.log 3) ≤ (A : ℝ) := by linarith only [hK_bd]
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hle_exp
    rw [Real.rpow_add (by norm_num), three_rpow_log2_div_log3_eq_two,
      Real.rpow_natCast, Real.rpow_natCast] at hpow
    exact hpow
  have hwo_ub : ∀ u ∈ U,
      (wordShortcutOut K (extendWord K u) : ℝ) < (3 : ℝ) ^ A + (3 : ℝ) ^ W_strip * (K : ℝ) + 1 := fun u hu => by
    have hstrip := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
    have hA_eq := (Finset.mem_filter.mp hu).2
    have hC_bd := tube_strip_wordC_linear_bound a_base W_strip hW_nn K u hstrip
    have hdiv_eq : (2 : ℝ) ^ K * (wordShortcutOut K (extendWord K u) : ℝ) =
        (3 : ℝ) ^ A * ((wordLift K (extendWord K u)).val : ℝ) + (wordC K (extendWord K u) : ℝ) := by
      have hm := wordShortcutOut_mul_two_pow K (extendWord K u)
      rw [hA_eq] at hm
      exact_mod_cast hm
    have hx_lt : ((wordLift K (extendWord K u)).val : ℝ) < (2 : ℝ) ^ K := by
      exact_mod_cast ZMod.val_lt (wordLift K (extendWord K u))
    have hmul_lt : (2 : ℝ) ^ K * (wordShortcutOut K (extendWord K u) : ℝ) <
        ((3 : ℝ) ^ A + (3 : ℝ) ^ W_strip * (K : ℝ)) * (2 : ℝ) ^ K := by
      have hm1 : (3 : ℝ) ^ A * ((wordLift K (extendWord K u)).val : ℝ) < (3 : ℝ) ^ A * (2 : ℝ) ^ K :=
        mul_lt_mul_of_pos_left hx_lt h3A_pos
      linarith only [hdiv_eq, hm1, hC_bd]
    have hlt_main : (wordShortcutOut K (extendWord K u) : ℝ) < (3 : ℝ) ^ A + (3 : ℝ) ^ W_strip * (K : ℝ) := by
      nlinarith only [hmul_lt, h2K_pos]
    linarith only [hlt_main]
  have hfib_cap : ∀ y : ℕ, ((U.filter (fun u => wordShortcutOut K (extendWord K u) = y)).card : ℝ) ≤
      (3 : ℝ) ^ (W_strip - a_base) * (K : ℝ) + 1 := fun y => by
    let F := U.filter (fun u => wordShortcutOut K (extendWord K u) = y)
    let x_hi : ℕ := (2 ^ K * y) / 3 ^ A
    let W_nat : ℕ := Nat.floor ((3 : ℝ) ^ (W_strip - a_base) * (K : ℝ))
    have hmaps : Set.MapsTo (fun u : Fin K → Bool => (wordLift K (extendWord K u)).val)
        (F : Set (Fin K → Bool)) ((Finset.Icc (x_hi - W_nat) x_hi : Finset ℕ) : Set ℕ) := by
      intro u hu
      have huF := Finset.mem_filter.mp (Finset.mem_coe.mp hu)
      have huU := huF.1
      have hy_eq : wordShortcutOut K (extendWord K u) = y := huF.2
      have hstrip := (Finset.mem_filter.mp (Finset.mem_filter.mp huU).1).2
      have hA_eq := (Finset.mem_filter.mp huU).2
      set x := (wordLift K (extendWord K u)).val
      have hm_eq : 2 ^ K * y = 3 ^ A * x + wordC K (extendWord K u) := by
        have hm := wordShortcutOut_mul_two_pow K (extendWord K u)
        rw [hA_eq, hy_eq] at hm; exact hm
      have hx_le_hi : x ≤ x_hi := by
        refine (Nat.le_div_iff_mul_le (pow_pos (by decide : 0 < 3) A)).mpr ?_
        rw [mul_comm]; omega
      have hC_bd := tube_strip_wordC_linear_bound a_base W_strip hW_nn K u hstrip
      have hbase_bd := h3A_base u huU
      have hdiff_R : ((x_hi - x : ℕ) : ℝ) * (3 : ℝ) ^ A ≤
          (wordC K (extendWord K u) : ℝ) := by
        have hhi_mul : (x_hi : ℝ) * (3 : ℝ) ^ A ≤ (2 : ℝ) ^ K * (y : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self (2 ^ K * y) (3 ^ A)
        have hm_R : (2 : ℝ) ^ K * (y : ℝ) =
            (3 : ℝ) ^ A * (x : ℝ) + (wordC K (extendWord K u) : ℝ) := by
          exact_mod_cast hm_eq
        rw [Nat.cast_sub hx_le_hi]
        linarith only [hhi_mul, hm_R]
      have hC_3A : (wordC K (extendWord K u) : ℝ) ≤
          ((3 : ℝ) ^ (W_strip - a_base) * (K : ℝ)) * (3 : ℝ) ^ A := by
        have h3split : (3 : ℝ) ^ W_strip = (3 : ℝ) ^ (W_strip - a_base) * (3 : ℝ) ^ a_base := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        calc (wordC K (extendWord K u) : ℝ)
            ≤ (3 : ℝ) ^ W_strip * (K : ℝ) * (2 : ℝ) ^ K := hC_bd
          _ = ((3 : ℝ) ^ (W_strip - a_base) * (K : ℝ)) * ((3 : ℝ) ^ a_base * (2 : ℝ) ^ K) := by
              rw [h3split]; ring
          _ ≤ ((3 : ℝ) ^ (W_strip - a_base) * (K : ℝ)) * (3 : ℝ) ^ A :=
              mul_le_mul_of_nonneg_left hbase_bd (by positivity)
      have hdiff_le : ((x_hi - x : ℕ) : ℝ) ≤
          (3 : ℝ) ^ (W_strip - a_base) * (K : ℝ) := by
        nlinarith only [hdiff_R, hC_3A, h3A_pos]
      have hlt_fl : ((x_hi - x : ℕ) : ℝ) < (W_nat : ℝ) + 1 :=
        lt_of_le_of_lt hdiff_le (Nat.lt_floor_add_one _)
      have hdiff_nat : x_hi - x ≤ W_nat := by
        have : x_hi - x < W_nat + 1 := by exact_mod_cast hlt_fl
        omega
      have hlo_x : x_hi - W_nat ≤ x := by omega
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hlo_x, hx_le_hi⟩)
    have hinj : Set.InjOn (fun u : Fin K → Bool => (wordLift K (extendWord K u)).val)
        (F : Set (Fin K → Bool)) := fun u₁ _ u₂ _ heq => by
      exact wordLift_inj K (ZMod.val_injective _ heq)
    have hcard_le : F.card ≤ W_nat + 1 := by
      have h1 := Finset.card_le_card_of_injOn _ hmaps hinj
      have h2 : (Finset.Icc (x_hi - W_nat) x_hi).card ≤ W_nat + 1 := by
        rw [Nat.card_Icc]; omega
      exact h1.trans h2
    have hW_fl : (W_nat : ℝ) ≤ (3 : ℝ) ^ (W_strip - a_base) * (K : ℝ) :=
      Nat.floor_le (by positivity)
    calc (F.card : ℝ) ≤ (W_nat : ℝ) + 1 := by exact_mod_cast hcard_le
      _ ≤ (3 : ℝ) ^ (W_strip - a_base) * (K : ℝ) + 1 := by linarith only [hW_fl]
  refine ⟨fun u hu => ⟨h3A_base u hu, hwo_ub u hu⟩, hfib_cap, fun M hM_ge => ?_⟩
  have hfib_mod : ∀ x : ZMod (2 ^ M),
      ((U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ) ≤
        (3 : ℝ) ^ (W_strip - a_base) * (K : ℝ) + 1 := fun x => by
    have heq_set : U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x) =
        U.filter (fun u => wordShortcutOut K (extendWord K u) = x.val) := by
      ext u; simp only [Finset.mem_filter, and_congr_right_iff]; intro hu
      have hlt_R := lt_of_lt_of_le (hwo_ub u hu) hM_ge
      have hlt_M : wordShortcutOut K (extendWord K u) < 2 ^ M := by exact_mod_cast hlt_R
      constructor
      · intro hx_z
        have hv := congrArg ZMod.val hx_z
        rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_M] at hv
      · intro hx_n; rw [hx_n, ZMod.natCast_zmod_val]
    rw [heq_set]
    exact hfib_cap x.val
  have hsum_card : ∑ x : ZMod (2 ^ M),
      ((U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ) = (U.card : ℝ) := by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (f := fun u : Fin K → Bool => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)))
      (s := U) (t := (Finset.univ : Finset (ZMod (2 ^ M)))) (fun _ _ => Finset.mem_univ _)
    exact_mod_cast hcard.symm
  calc ∑ x : ZMod (2 ^ M),
        (((U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ)) ^ 2
      ≤ ∑ x : ZMod (2 ^ M), ((3 : ℝ) ^ (W_strip - a_base) * (K : ℝ) + 1) *
          ((U.filter (fun u => (wordShortcutOut K (extendWord K u) : ZMod (2 ^ M)) = x)).card : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hfib_mod x) (Nat.cast_nonneg _)
    _ = ((3 : ℝ) ^ (W_strip - a_base) * (K : ℝ) + 1) * (U.card : ℝ) := by
          rw [← Finset.mul_sum, hsum_card]

/-- **Principal Declaration `#436` (`Track 61C`: Unconditional Tube Drift Linearity,
First-Divergence `2`-Adic Valuation Lock, & `O(K)` Exact `wordShortcutOut` Fibre Cap):** -/
theorem unconditional_tube_drift_linearity_and_exact_shortcut_fibre_log_cap :
    (∀ (a_base W_strip : ℝ), 0 ≤ W_strip → ∀ (K : ℕ) (u : Fin K → Bool),
      inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip K u →
      (wordC K (extendWord K u) : ℝ) ≤ (3 : ℝ) ^ W_strip * (K : ℝ) * (2 : ℝ) ^ K) ∧
    (∀ (K jStar : ℕ), jStar < K → ∀ (u₁ u₂ : Fin K → Bool),
      onesTotal K (extendWord K u₁) = onesTotal K (extendWord K u₂) →
      (∀ i < jStar, extendWord K u₁ i = extendWord K u₂ i) →
      extendWord K u₁ jStar ≠ extendWord K u₂ jStar →
      ((2 : ℤ) ^ jStar ∣ ((wordC K (extendWord K u₁) : ℤ) - (wordC K (extendWord K u₂) : ℤ))) ∧
      ¬ ((2 : ℤ) ^ (jStar + 1) ∣ ((wordC K (extendWord K u₁) : ℤ) - (wordC K (extendWord K u₂) : ℤ)))) ∧
    (∀ (a_base W_strip : ℝ), 0 ≤ W_strip → ∀ (K A y : ℕ),
      let U := (Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) a_base W_strip K)).filter
        (fun u => onesTotal K (extendWord K u) = A)
      ((U.filter (fun u => wordShortcutOut K (extendWord K u) = y)).card : ℝ) ≤
        (3 : ℝ) ^ (W_strip - a_base) * (K : ℝ) + 1) :=
  ⟨fun ab Ws hW K u hs => tube_strip_wordC_linear_bound ab Ws hW K u hs,
   fun K j hj u₁ u₂ hA hp hd => first_divergence_wordC_two_adic_valuation K j hj u₁ u₂ hA hp hd,
   fun ab Ws hW K A y => (exact_wordShortcutOut_tube_fibre_linear_cap ab Ws hW K A).2.1 y⟩

end CollatzAnalytic.TubeDriftLinearityAndExactShortcutFibreLogCapCore

-- APAF Bioinformatics | TubeDriftLinearityAndExactShortcutFibreLogCapCore.lean | Approved | 2026-12-16
