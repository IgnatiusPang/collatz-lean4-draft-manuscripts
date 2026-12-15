/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzLean.SyracuseCore
import CollatzAnalytic.SyracuseValuationCylinders
import CollatzAnalytic.SyracuseGeomExpectation
import CollatzAnalytic.Section6PrefixInjectivity
import CollatzSynthesis.TwistedZModFourierCore
import CollatzSynthesis.TwistedZModKLCore
import CollatzSynthesis.TwistedMultiscaleL1Core
import CollatzSynthesis.TwistedMultiscaleDFT
import CollatzSynthesis.PreExhaustionNegBinCore

/-!
# `CollatzSynthesis.PreExhaustionDriftWeight`
-/

namespace CollatzSynthesis.Tier3BClosure

open scoped BigOperators Classical
open CollatzLean CollatzAnalytic CollatzSynthesis
noncomputable section

private lemma t22Drift_same_y_linear_separation {K s₀ a₀ s a y : ℕ}
    (ha₀K : a₀ ≤ K) (haK : a ≤ K)
    (h₀ : inHarmonicBin K s₀ a₀ y) (h₁ : inHarmonicBin K s a y) :
    2 * Int.natAbs ((s : ℤ) - (s₀ : ℤ)) ≤
      5 * Int.natAbs ((a₀ : ℤ) - 2 * (s₀ : ℤ)) +
        5 * Int.natAbs ((a : ℤ) - 2 * (s : ℤ)) + 10 := by
  have hdir : ∀ {u₀ b₀ u b : ℕ}, b₀ ≤ K → b ≤ K →
      inHarmonicBin K u₀ b₀ y → inHarmonicBin K u b y → u₀ ≤ u →
      2 * (u - u₀) ≤
        5 * Int.natAbs ((b₀ : ℤ) - 2 * (u₀ : ℤ)) +
          5 * Int.natAbs ((b : ℤ) - 2 * (u : ℤ)) + 10 := by
    intro u₀ b₀ u b hb₀K hbK hu₀ hu hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hlt_y : 3 ^ u₀ * 2 ^ (K - b₀) < 4 * 3 ^ (u₀ + d) * 2 ^ (K - b) :=
      lt_of_le_of_lt hu₀.1 hu.2
    have hpow_mul : 3 ^ u₀ * 2 ^ K * 2 ^ b < 3 ^ u₀ * 2 ^ K * (4 * 3 ^ d * 2 ^ b₀) := by
      have h1 : (3 ^ u₀ * 2 ^ (K - b₀)) * (2 ^ b₀ * 2 ^ b) <
          (4 * 3 ^ (u₀ + d) * 2 ^ (K - b)) * (2 ^ b₀ * 2 ^ b) :=
        Nat.mul_lt_mul_of_pos_right hlt_y (by positivity)
      have he1 : (3 ^ u₀ * 2 ^ (K - b₀)) * (2 ^ b₀ * 2 ^ b) = 3 ^ u₀ * 2 ^ K * 2 ^ b := by
        calc (3 ^ u₀ * 2 ^ (K - b₀)) * (2 ^ b₀ * 2 ^ b)
            = 3 ^ u₀ * (2 ^ (K - b₀) * 2 ^ b₀) * 2 ^ b := by ring
          _ = 3 ^ u₀ * 2 ^ K * 2 ^ b := by rw [← pow_add, Nat.sub_add_cancel hb₀K]
      have he2 : (4 * 3 ^ (u₀ + d) * 2 ^ (K - b)) * (2 ^ b₀ * 2 ^ b) =
          3 ^ u₀ * 2 ^ K * (4 * 3 ^ d * 2 ^ b₀) := by
        calc (4 * 3 ^ (u₀ + d) * 2 ^ (K - b)) * (2 ^ b₀ * 2 ^ b)
            = 4 * (3 ^ u₀ * 3 ^ d) * (2 ^ (K - b) * 2 ^ b) * 2 ^ b₀ := by rw [pow_add]; ring
          _ = 3 ^ u₀ * 2 ^ K * (4 * 3 ^ d * 2 ^ b₀) := by
              rw [← pow_add 2 (K - b) b, Nat.sub_add_cancel hbK]; ring
      rwa [he1, he2] at h1
    have h2b_lt : 2 ^ b < 4 * 3 ^ d * 2 ^ b₀ :=
      (Nat.mul_lt_mul_left (by positivity : 0 < 3 ^ u₀ * 2 ^ K)).mp hpow_mul
    have h5pow : 2 ^ (5 * b) < 2 ^ (5 * b₀ + 8 * d + 10) := by
      calc 2 ^ (5 * b) = (2 ^ b) ^ 5 := by rw [mul_comm, pow_mul]
        _ < (4 * 3 ^ d * 2 ^ b₀) ^ 5 :=
            Nat.pow_lt_pow_left h2b_lt (by decide : 5 ≠ 0)
        _ = 2 ^ 10 * (3 ^ 5) ^ d * 2 ^ (5 * b₀) := by
            rw [mul_pow, mul_pow, show 4 ^ 5 = 2 ^ 10 by decide,
              ← pow_mul 3 d 5, mul_comm d 5, pow_mul 3 5 d, ← pow_mul 2 b₀ 5, mul_comm b₀ 5]
        _ ≤ 2 ^ 10 * (2 ^ 8) ^ d * 2 ^ (5 * b₀) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) d))
        _ = 2 ^ (5 * b₀ + 8 * d + 10) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
    have hexp_lt : 5 * b < 5 * b₀ + 8 * d + 10 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h5pow
    omega
  by_cases hle : s₀ ≤ s
  · have h := hdir ha₀K haK h₀ h₁ hle; omega
  · have h := hdir haK ha₀K h₁ h₀ (by omega); omega

private lemma t22Drift_hit_a_card_le_two_of_le_K {K s y : ℕ}
    (haK_all : ∀ a ∈ canonicalDriftSlice s, a ≤ K) :
    ((canonicalDriftSlice s).filter (fun a => inHarmonicBin K s a y)).card ≤ 2 := by
  set H_a := (canonicalDriftSlice s).filter (fun a => inHarmonicBin K s a y)
  by_cases hne : H_a.Nonempty
  · let a_min := H_a.min' hne
    have hmin_mem : a_min ∈ H_a := H_a.min'_mem hne
    have hsub : H_a ⊆ Finset.Icc a_min (a_min + 1) := by
      intro a ha
      have hle1 : a_min ≤ a := H_a.min'_le a ha
      rcases Finset.mem_filter.mp hmin_mem with ⟨hmin_F, hbin_min⟩
      rcases Finset.mem_filter.mp ha with ⟨ha_F, hbin_a⟩
      have hminK : a_min ≤ K := haK_all a_min hmin_F
      have haK : a ≤ K := haK_all a ha_F
      have hmul : 3 ^ s * 2 ^ (K - a_min) < 3 ^ s * 2 ^ (K - a + 2) := by
        calc 3 ^ s * 2 ^ (K - a_min) < 4 * 3 ^ s * 2 ^ (K - a) :=
              lt_of_le_of_lt hbin_min.1 hbin_a.2
          _ = 3 ^ s * 2 ^ (K - a + 2) := by rw [pow_add]; ring
      have hdiff : K - a_min < K - a + 2 :=
        (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
          ((Nat.mul_lt_mul_left (by positivity : 0 < 3 ^ s)).mp hmul)
      exact Finset.mem_Icc.mpr ⟨hle1, by omega⟩
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; decide

private lemma t22Drift_harmonic_two_pow_le (K : ℕ) (hK : 1 ≤ K) :
    (harmonic (2 ^ (K + 1) - 1) : ℝ) ≤ (K : ℝ) + 2 := by
  set N := 2 ^ (K + 1) - 1
  have h2pow : 2 ≤ 2 ^ (K + 1) :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by dsimp [N]; omega)
  have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ (K + 1) := by
    have : N ≤ 2 ^ (K + 1) := by dsimp [N]; omega
    exact_mod_cast this
  have h1 := harmonic_le_one_add_log N
  have hlog : Real.log (N : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by
    calc Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (K + 1)) := Real.log_le_log hN_pos hN_le
      _ = ((K + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (K + 1)
      _ ≤ ((K + 1 : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left
            ((Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num))
            (by positivity)
      _ = ((K + 1 : ℕ) : ℝ) := mul_one _
  push_cast at hlog
  linarith

/-- **Uniform Joint `(s, a)` Drift-Weight Ceiling (`drift_weight_sum_uniform_bound`).** -/
theorem drift_weight_sum_uniform_bound (K y : ℕ) (hK : 2000 ≤ K) :
    (∑ s ∈ preExhaustionWindow K, ∑ a ∈ canonicalDriftSlice s, driftWeight K s a y) ≤ 30000 := by
  have hK_not : ¬ K < 2000 := by omega
  have hW_eq : preExhaustionWindow K = Finset.Icc (K / 10) ((3 * K) / 10) := by
    simp [preExhaustionWindow, hK_not]
  have hW_card_ge : (K : ℝ) / 5 ≤ ((preExhaustionWindow K).card : ℝ) := by
    have hc5 : K ≤ 5 * (preExhaustionWindow K).card := by rw [hW_eq, Nat.card_Icc]; omega
    have hcr5 : (K : ℝ) ≤ 5 * ((preExhaustionWindow K).card : ℝ) := by exact_mod_cast hc5
    linarith
  have hlog_le : (harmonic (2 ^ (K + 1) - 1) : ℝ) ≤ (K : ℝ) + 2 :=
    t22Drift_harmonic_two_pow_le K (by omega)
  have hpref_le : 4 * (harmonic (2 ^ (K + 1) - 1) : ℝ) / ((preExhaustionWindow K).card : ℝ) ≤ 25 := by
    have hW_pos : (0 : ℝ) < ((preExhaustionWindow K).card : ℝ) := by
      have : (0 : ℝ) < (K : ℝ) / 5 := by positivity
      linarith
    rw [div_le_iff₀ hW_pos]
    have hK_pos : (2000 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hq_nn : ∀ s a, 0 ≤ syrSliceQ s (canonicalDriftSlice s) (boundedJointLaw s (3 * s + 1)) a :=
    fun s a => Finset.sum_nonneg fun w _ => boundedJointLaw_nonneg s (3 * s + 1) a w
  have hpull : (∑ s ∈ preExhaustionWindow K, ∑ a ∈ canonicalDriftSlice s, driftWeight K s a y) ≤
      25 * ∑ s ∈ preExhaustionWindow K, ∑ a ∈ canonicalDriftSlice s,
        if inHarmonicBin K s a y then
          syrSliceQ s (canonicalDriftSlice s) (boundedJointLaw s (3 * s + 1)) a
        else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    unfold driftWeight
    split_ifs with hbin
    · exact mul_le_mul_of_nonneg_right hpref_le (hq_nn s a)
    · simp
  refine hpull.trans ?_
  suffices hhit_sum : (∑ s ∈ preExhaustionWindow K, ∑ a ∈ canonicalDriftSlice s,
      if inHarmonicBin K s a y then
        syrSliceQ s (canonicalDriftSlice s) (boundedJointLaw s (3 * s + 1)) a
      else 0) ≤ 1200 by linarith
  set W := preExhaustionWindow K
  let Hit : Finset (ℕ × ℕ) :=
    (W.biUnion fun s => (canonicalDriftSlice s).image fun a => (s, a)).filter
      (fun sa => inHarmonicBin K sa.1 sa.2 y)
  by_cases hHit : Hit.Nonempty
  · obtain ⟨sa₀, hsa₀_mem, hsa₀_min⟩ :=
      Hit.exists_min_image (fun sa => Int.natAbs ((sa.2 : ℤ) - 2 * (sa.1 : ℤ))) hHit
    set s₀ := sa₀.1; set a₀ := sa₀.2
    have hmem_sa : ∀ {s a : ℕ}, s ∈ W → a ∈ canonicalDriftSlice s → inHarmonicBin K s a y →
        (s, a) ∈ Hit := fun hs ha hbin =>
      Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨_, hs, Finset.mem_image.mpr ⟨_, ha, rfl⟩⟩, hbin⟩
    have ha_le_K_of_W : ∀ {s a : ℕ}, s ∈ W → a ∈ canonicalDriftSlice s → a ≤ K := by
      intro s a hs ha
      have hs' : s ∈ W := hs
      rw [hW_eq, Finset.mem_Icc] at hs'
      have := (Finset.mem_filter.mp ha).2.2; omega
    have hsa₀_W : s₀ ∈ W ∧ a₀ ∈ canonicalDriftSlice s₀ ∧ inHarmonicBin K s₀ a₀ y := by
      rcases Finset.mem_filter.mp hsa₀_mem with ⟨hbi, hbin⟩
      rcases Finset.mem_biUnion.mp hbi with ⟨s', hs', himg⟩
      rcases Finset.mem_image.mp himg with ⟨a', ha', heq⟩
      have hs_eq : s' = s₀ := congrArg Prod.fst heq
      have ha_eq : a' = a₀ := congrArg Prod.snd heq
      exact ⟨hs_eq ▸ hs', ha_eq ▸ hs_eq ▸ ha', hbin⟩
    have hsep : ∀ {s a : ℕ}, s ∈ W → a ∈ canonicalDriftSlice s → inHarmonicBin K s a y →
        Int.natAbs ((s : ℤ) - (s₀ : ℤ)) ≤ 5 * Int.natAbs ((a : ℤ) - 2 * (s : ℤ)) + 5 := by
      intro s a hs ha hbin
      have h2 := t22Drift_same_y_linear_separation
        (ha_le_K_of_W hsa₀_W.1 hsa₀_W.2.1) (ha_le_K_of_W hs ha) hsa₀_W.2.2 hbin
      have hmin := hsa₀_min (s, a) (hmem_sa hs ha hbin)
      dsimp at hmin; omega
    set D_cut : ℕ := 20 * (Nat.sqrt K + 1)
    let W_near := W.filter (fun s : ℕ => Int.natAbs ((s : ℤ) - (s₀ : ℤ)) ≤ D_cut)
    let W_far := W.filter (fun s : ℕ => ¬ Int.natAbs ((s : ℤ) - (s₀ : ℤ)) ≤ D_cut)
    have hW_part : W = W_near ∪ W_far := by
      ext s; simp only [W_near, W_far, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hs
        by_cases h : Int.natAbs ((s : ℤ) - (s₀ : ℤ)) ≤ D_cut
        · exact Or.inl ⟨hs, h⟩
        · exact Or.inr ⟨hs, h⟩
      · intro h; exact h.elim And.left And.left
    have hW_disj : Disjoint W_near W_far := by
      rw [Finset.disjoint_left]; intro s h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    let rowSum : ℕ → ℝ := fun s => ∑ a ∈ canonicalDriftSlice s,
      if inHarmonicBin K s a y then
        syrSliceQ s (canonicalDriftSlice s) (boundedJointLaw s (3 * s + 1)) a
      else 0
    change ∑ s ∈ W, rowSum s ≤ 1200
    rw [hW_part, Finset.sum_union hW_disj]
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hsqrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
    have hnear_bd : ∑ s ∈ W_near, rowSum s ≤ 656 := by
      have hrow_near : ∀ s ∈ W_near, rowSum s ≤ 8 / Real.sqrt (K : ℝ) := by
        intro s hs_n
        have hs_W : s ∈ W := (Finset.mem_filter.mp hs_n).1
        have hs_mem : s ∈ W := hs_W
        rw [hW_eq, Finset.mem_Icc] at hs_mem
        have hs1 : 1 ≤ s := by omega
        have hcard2 : ((canonicalDriftSlice s).filter (fun a => inHarmonicBin K s a y)).card ≤ 2 :=
          t22Drift_hit_a_card_le_two_of_le_K (fun a ha => ha_le_K_of_W hs_W ha)
        have hsqrt_s : Real.sqrt (K : ℝ) / 4 ≤ Real.sqrt (s : ℝ) := by
          have h16 : (K : ℝ) / 16 ≤ (s : ℝ) := by
            have hr : (K : ℝ) ≤ 16 * (s : ℝ) := by exact_mod_cast (show K ≤ 16 * s by omega)
            linarith
          exact Real.le_sqrt_of_sq_le (by rw [div_pow, Real.sq_sqrt hK_pos.le]; norm_num; exact h16)
        have hpt_a : ∀ a ∈ (canonicalDriftSlice s).filter (fun a => inHarmonicBin K s a y),
            syrSliceQ s (canonicalDriftSlice s) (boundedJointLaw s (3 * s + 1)) a ≤
              4 / Real.sqrt (K : ℝ) := by
          intro a ha_f
          have ha_flt := Finset.mem_filter.mp (Finset.mem_filter.mp ha_f).1
          have hsa : s ≤ a := by omega
          have haM : a ≤ 3 * s + 1 := (Finset.mem_range.mp ha_flt.1).le
          rw [syrSliceQ_boundedJointLaw_eq_negBinProb hs1 hsa haM]
          refine (negBinProb_peak_le_inv_sqrt hs1 hsa).trans ?_
          rw [show 4 / Real.sqrt (K : ℝ) = 1 / (Real.sqrt (K : ℝ) / 4) by ring]
          exact one_div_le_one_div_of_le (by positivity) hsqrt_s
        dsimp [rowSum]; rw [← Finset.sum_filter]
        calc ∑ a ∈ (canonicalDriftSlice s).filter (fun a => inHarmonicBin K s a y),
              syrSliceQ s (canonicalDriftSlice s) (boundedJointLaw s (3 * s + 1)) a
            ≤ ∑ _a ∈ (canonicalDriftSlice s).filter (fun a => inHarmonicBin K s a y),
                (4 / Real.sqrt (K : ℝ)) := Finset.sum_le_sum hpt_a
          _ = (((canonicalDriftSlice s).filter (fun a => inHarmonicBin K s a y)).card : ℝ) *
                (4 / Real.sqrt (K : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * (4 / Real.sqrt (K : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard2) (by positivity)
          _ = 8 / Real.sqrt (K : ℝ) := by ring
      have hcard_Wnear : W_near.card ≤ 2 * D_cut + 1 := by
        have hsub : W_near ⊆ Finset.Icc (s₀ - D_cut) (s₀ + D_cut) := fun s hs => by
          have hd := (Finset.mem_filter.mp hs).2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        refine (Finset.card_le_card hsub).trans ?_; rw [Nat.card_Icc]; omega
      have hns_le : (Nat.sqrt K : ℝ) ≤ Real.sqrt (K : ℝ) :=
        Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le K)
      have h1_le_sq : (1 : ℝ) ≤ Real.sqrt (K : ℝ) :=
        Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ K))
      have hD_le : ((2 * D_cut + 1 : ℕ) : ℝ) ≤ 82 * Real.sqrt (K : ℝ) := by
        dsimp [D_cut]; push_cast; linarith
      calc ∑ s ∈ W_near, rowSum s
          ≤ ∑ _s ∈ W_near, (8 / Real.sqrt (K : ℝ)) := Finset.sum_le_sum hrow_near
        _ = (W_near.card : ℝ) * (8 / Real.sqrt (K : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (82 * Real.sqrt (K : ℝ)) * (8 / Real.sqrt (K : ℝ)) :=
            mul_le_mul_of_nonneg_right ((by exact_mod_cast hcard_Wnear : (W_near.card : ℝ) ≤ _).trans hD_le) (by positivity)
        _ = 656 := by field_simp [hsqrtK_pos.ne']; ring
    have hfar_bd : ∑ s ∈ W_far, rowSum s ≤ 540 := by
      have hrow_far : ∀ s ∈ W_far,
          rowSum s ≤ (108000 * (K : ℝ)) / ((Int.natAbs ((s : ℤ) - (s₀ : ℤ)) : ℝ) ^ 3) := by
        intro s hs_f
        rcases Finset.mem_filter.mp hs_f with ⟨hs_W, hgt⟩
        have hs_mem : s ∈ W := hs_W
        rw [hW_eq, Finset.mem_Icc] at hs_mem
        have hs1 : 1 ≤ s := by omega
        set d : ℕ := Int.natAbs ((s : ℤ) - (s₀ : ℤ))
        have hd_gt : D_cut < d := Nat.lt_of_not_ge hgt
        have hcard2 : ((canonicalDriftSlice s).filter (fun a => inHarmonicBin K s a y)).card ≤ 2 :=
          t22Drift_hit_a_card_le_two_of_le_K (fun a ha => ha_le_K_of_W hs_W ha)
        have hpt_a : ∀ a ∈ (canonicalDriftSlice s).filter (fun a => inHarmonicBin K s a y),
            syrSliceQ s (canonicalDriftSlice s) (boundedJointLaw s (3 * s + 1)) a ≤
              (54000 * (K : ℝ)) / ((d : ℝ) ^ 3) := by
          intro a ha_f
          rcases Finset.mem_filter.mp ha_f with ⟨ha_F, hbin⟩
          have ha_flt := Finset.mem_filter.mp ha_F
          have hsa : s ≤ a := by omega
          have haM : a ≤ 3 * s + 1 := (Finset.mem_range.mp ha_flt.1).le
          rw [syrSliceQ_boundedJointLaw_eq_negBinProb hs1 hsa haM]
          have hsp := hsep hs_W ha_F hbin
          set Δ' : ℕ := (d - 5) / 5
          have hd40 : 40 ≤ d := by
            have : 1 ≤ Nat.sqrt K := Nat.sqrt_pos.mpr (by omega)
            dsimp [D_cut] at hd_gt; omega
          have hΔ'3 : 3 ≤ Δ' := by dsimp [Δ']; omega
          have hΔ'_dev : Δ' ≤ Int.natAbs ((a : ℤ) - 2 * (s : ℤ)) := by dsimp [Δ']; omega
          have hcub' := negBinProb_cubic_tail hs1 hsa hΔ'3 hΔ'_dev
          have hd_10 : (d : ℝ) / 10 ≤ (Δ' : ℝ) := by
            have hr : (d : ℝ) ≤ 10 * (Δ' : ℝ) := by exact_mod_cast (show d ≤ 10 * Δ' by dsimp [Δ']; omega)
            linarith
          have hs_le_K : (s : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show s ≤ K by omega)
          calc negBinProb s a ≤ 54 * (s : ℝ) / ((Δ' : ℝ) ^ 3) := hcub'
            _ ≤ 54 * (K : ℝ) / (((d : ℝ) / 10) ^ 3) :=
                div_le_div₀ (by positivity) (by linarith) (pow_pos (by positivity) 3)
                  (pow_le_pow_left₀ (by positivity) hd_10 3)
            _ = (54000 * (K : ℝ)) / ((d : ℝ) ^ 3) := by ring
        dsimp [rowSum]; rw [← Finset.sum_filter]
        calc ∑ a ∈ (canonicalDriftSlice s).filter (fun a => inHarmonicBin K s a y),
              syrSliceQ s (canonicalDriftSlice s) (boundedJointLaw s (3 * s + 1)) a
            ≤ ∑ _a ∈ (canonicalDriftSlice s).filter (fun a => inHarmonicBin K s a y),
                ((54000 * (K : ℝ)) / ((d : ℝ) ^ 3)) := Finset.sum_le_sum hpt_a
          _ = (((canonicalDriftSlice s).filter (fun a => inHarmonicBin K s a y)).card : ℝ) *
                ((54000 * (K : ℝ)) / ((d : ℝ) ^ 3)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * ((54000 * (K : ℝ)) / ((d : ℝ) ^ 3)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard2) (by positivity)
          _ = (108000 * (K : ℝ)) / ((d : ℝ) ^ 3) := by ring
      let W_far_hi := W_far.filter (fun s : ℕ => s₀ ≤ s)
      let W_far_lo := W_far.filter (fun s : ℕ => ¬ s₀ ≤ s)
      have hfar_part : W_far = W_far_hi ∪ W_far_lo := by
        ext s; simp only [W_far_hi, W_far_lo, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun hs => by by_cases h : s₀ ≤ s <;> [exact Or.inl ⟨hs, h⟩; exact Or.inr ⟨hs, h⟩],
          fun h => h.elim And.left And.left⟩
      have hfar_disj : Disjoint W_far_hi W_far_lo := by
        rw [Finset.disjoint_left]; intro s h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hhalf_far : ∀ S_sub : Finset ℕ, S_sub ⊆ W_far →
          (∃ g : ℕ → ℕ, Set.InjOn g S_sub ∧ ∀ s ∈ S_sub,
            g s = Int.natAbs ((s : ℤ) - (s₀ : ℤ)) ∧ g s ∈ Finset.Ico (D_cut + 1) (K + 1)) →
          ∑ s ∈ S_sub, rowSum s ≤ 270 := by
        intro S_sub hsub_f ⟨g, hinj, hg⟩
        have h1 : ∑ s ∈ S_sub, rowSum s ≤
            ∑ d ∈ Finset.Ico (D_cut + 1) (K + 1), (108000 * (K : ℝ)) / ((d : ℝ) ^ 3) := by
          calc ∑ s ∈ S_sub, rowSum s
              ≤ ∑ s ∈ S_sub, (108000 * (K : ℝ)) / ((g s : ℝ) ^ 3) :=
                Finset.sum_le_sum fun s hs => by rw [(hg s hs).1]; exact hrow_far s (hsub_f hs)
            _ = ∑ d ∈ S_sub.image g, (108000 * (K : ℝ)) / ((d : ℝ) ^ 3) :=
                (Finset.sum_image
                  (f := fun d : ℕ => (108000 * (K : ℝ)) / ((d : ℝ) ^ 3)) hinj).symm
            _ ≤ ∑ d ∈ Finset.Ico (D_cut + 1) (K + 1), (108000 * (K : ℝ)) / ((d : ℝ) ^ 3) :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun d hd => by rcases Finset.mem_image.mp hd with ⟨s, hs, rfl⟩; exact (hg s hs).2)
                  (fun _ _ _ => by positivity)
        refine h1.trans ?_
        by_cases hDK : K + 1 ≤ D_cut + 1
        · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; norm_num
        · have hD_lt : D_cut + 1 ≤ K + 1 := by omega
          have hpt_tel : ∀ d ∈ Finset.Ico (D_cut + 1) (K + 1),
              (108000 * (K : ℝ)) / ((d : ℝ) ^ 3) ≤
                ((108000 * (K : ℝ)) / (D_cut : ℝ)) * (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) := by
            intro d hd
            have hd_ge : D_cut + 1 ≤ d := (Finset.mem_Ico.mp hd).1
            have hD_pos : (0 : ℝ) < (D_cut : ℝ) := by dsimp [D_cut]; positivity
            have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
            have hdm1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
              exact_mod_cast (by dsimp [D_cut] at hd_ge; omega : 0 < d - 1)
            have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
              rw [Nat.cast_sub (by dsimp [D_cut] at hd_ge; omega : 1 ≤ d), Nat.cast_one]
            have hinv : 1 / ((d : ℝ) ^ 3) ≤
                (1 / (D_cut : ℝ)) * (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) := by
              rw [hsub] at hdm1_pos ⊢
              rw [div_sub_div _ _ hdm1_pos.ne' hd_pos.ne',
                show (1 * (d : ℝ) - ((d : ℝ) - 1) * 1) = (1 : ℝ) by ring,
                one_div_mul_one_div]
              refine one_div_le_one_div_of_le (by positivity) ?_
              have hDd : (D_cut : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : D_cut ≤ d)
              have hprod : ((d : ℝ) - 1) * (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
              calc (D_cut : ℝ) * (((d : ℝ) - 1) * (d : ℝ))
                  ≤ (d : ℝ) * (d : ℝ) ^ 2 := mul_le_mul hDd hprod (by positivity) hd_pos.le
                _ = (d : ℝ) ^ 3 := by ring
            calc (108000 * (K : ℝ)) / ((d : ℝ) ^ 3)
                = (108000 * (K : ℝ)) * (1 / ((d : ℝ) ^ 3)) := by ring
              _ ≤ (108000 * (K : ℝ)) * ((1 / (D_cut : ℝ)) * (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ))) :=
                  mul_le_mul_of_nonneg_left hinv (by positivity)
              _ = ((108000 * (K : ℝ)) / (D_cut : ℝ)) * (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) := by ring
          have htel : ∀ n : ℕ, D_cut + 1 ≤ n →
              ∑ d ∈ Finset.Ico (D_cut + 1) n, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) =
                1 / (D_cut : ℝ) - 1 / ((n - 1 : ℕ) : ℝ) := by
            intro n hn; induction n, hn using Nat.le_induction with
            | base => simp
            | succ m hm ih =>
              rw [Finset.sum_Ico_succ_top hm, ih, show (m + 1 - 1 : ℕ) = m by omega]; ring
          have hD_sq_ge : 400 * (K : ℝ) ≤ (D_cut : ℝ) ^ 2 := by
            have hlt : (K : ℝ) ≤ ((Nat.sqrt K + 1 : ℕ) : ℝ) ^ 2 := by
              rw [sq]; exact_mod_cast (Nat.lt_succ_sqrt K).le
            have hD_eq : (D_cut : ℝ) ^ 2 = 400 * ((Nat.sqrt K + 1 : ℕ) : ℝ) ^ 2 := by
              dsimp [D_cut]; push_cast; ring
            linarith
          have hD_pos : (0 : ℝ) < (D_cut : ℝ) := by dsimp [D_cut]; positivity
          calc ∑ d ∈ Finset.Ico (D_cut + 1) (K + 1), (108000 * (K : ℝ)) / ((d : ℝ) ^ 3)
              ≤ ((108000 * (K : ℝ)) / (D_cut : ℝ)) *
                  ∑ d ∈ Finset.Ico (D_cut + 1) (K + 1), (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) := by
                rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt_tel
            _ = ((108000 * (K : ℝ)) / (D_cut : ℝ)) * (1 / (D_cut : ℝ) - 1 / (K : ℝ)) := by
                rw [htel (K + 1) hD_lt, Nat.add_sub_cancel]
            _ ≤ (108000 * (K : ℝ)) / ((D_cut : ℝ) ^ 2) := by
                have hnn : 0 ≤ ((108000 * (K : ℝ)) / (D_cut : ℝ)) * (1 / (K : ℝ)) := by positivity
                have heq : ((108000 * (K : ℝ)) / (D_cut : ℝ)) * (1 / (D_cut : ℝ)) =
                    (108000 * (K : ℝ)) / ((D_cut : ℝ) ^ 2) := by ring
                rw [mul_sub, heq]; linarith
            _ ≤ 270 := by rw [div_le_iff₀ (pow_pos hD_pos 2)]; linarith
      have hhi_bd := hhalf_far W_far_hi (Finset.filter_subset _ _)
        ⟨fun s => s - s₀, fun s₁ h₁ s₂ h₂ heq => by
          dsimp at heq
          have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2; omega,
         fun s hs => by
          rcases Finset.mem_filter.mp hs with ⟨hs_f, hle⟩
          rcases Finset.mem_filter.mp hs_f with ⟨hs_W, hgt⟩
          have hs_mem : s ∈ W := hs_W; rw [hW_eq, Finset.mem_Icc] at hs_mem
          have hs0_mem : s₀ ∈ W := hsa₀_W.1; rw [hW_eq, Finset.mem_Icc] at hs0_mem
          dsimp; exact ⟨by omega, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩⟩
      have hlo_bd := hhalf_far W_far_lo (Finset.filter_subset _ _)
        ⟨fun s => s₀ - s, fun s₁ h₁ s₂ h₂ heq => by
          dsimp at heq
          have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2; omega,
         fun s hs => by
          rcases Finset.mem_filter.mp hs with ⟨hs_f, hnot⟩
          rcases Finset.mem_filter.mp hs_f with ⟨hs_W, hgt⟩
          have hs_mem : s ∈ W := hs_W; rw [hW_eq, Finset.mem_Icc] at hs_mem
          have hs0_mem : s₀ ∈ W := hsa₀_W.1; rw [hW_eq, Finset.mem_Icc] at hs0_mem
          dsimp; exact ⟨by omega, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩⟩
      rw [hfar_part, Finset.sum_union hfar_disj]; linarith
    linarith
  · have hzero : ∀ s ∈ W, ∀ a ∈ canonicalDriftSlice s,
        (if inHarmonicBin K s a y then
          syrSliceQ s (canonicalDriftSlice s) (boundedJointLaw s (3 * s + 1)) a
        else 0) = 0 := by
      intro s hs a ha
      by_cases hbin : inHarmonicBin K s a y
      · exfalso; apply hHit
        exact ⟨(s, a), Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
          ⟨s, hs, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩, hbin⟩⟩
      · simp [hbin]
    rw [Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun a ha => hzero s hs a ha]; norm_num

/-- Good odd seeds in `oddDyadicShell (K + 1)` whose halving sum stays inside `canonicalDriftSlice s`
    across every step `s ∈ preExhaustionWindow K` (`∅` for `K < 2000`). -/
def preExhaustionGoodSeeds (K : ℕ) : Finset ℕ :=
  if K < 2000 then ∅
  else (oddDyadicShell (K + 1)).filter fun x =>
    ∀ s ∈ preExhaustionWindow K, sumSyracuseVal s x ∈ canonicalDriftSlice s

theorem preExhaustion_goodSeeds_invariants (K : ℕ) (_hK1 : 1 ≤ K) :
    (preExhaustionWindow K).Nonempty ∧
      preExhaustionGoodSeeds K ⊆ oddDyadicShell (K + 1) ∧
      ∀ x ∈ preExhaustionGoodSeeds K, ∀ s ∈ preExhaustionWindow K,
        iterSyracuse s x ≤ x := by
  by_cases hlt : K < 2000
  · simp [preExhaustionWindow, preExhaustionGoodSeeds, hlt]
  · have hK : 2000 ≤ K := by omega
    have hW_ne : (preExhaustionWindow K).Nonempty := by
      simp only [preExhaustionWindow, hlt, ↓reduceIte]
      exact ⟨K / 10, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have hsub : preExhaustionGoodSeeds K ⊆ oddDyadicShell (K + 1) := by
      simp only [preExhaustionGoodSeeds, hlt, ↓reduceIte]
      exact Finset.filter_subset _ _
    refine ⟨hW_ne, hsub, fun x hx s hs => ?_⟩
    simp only [preExhaustionGoodSeeds, hlt, ↓reduceIte, Finset.mem_filter] at hx
    exact (preExhaustion_hit_bin_and_contraction hK hx.1 hs (hx.2 s hs)).2.2.1

private lemma t22Drift_oddDyadicShell_cylinder_card {K : ℕ} (hK1 : 1 ≤ K)
    (as : List ℕ) (has : ∀ c ∈ as, 1 ≤ c) (hsum : as.sum ≤ K - 1) :
    ((oddDyadicShell (K + 1)).filter (fun n => syracuseValTuple as.length n = as)).card =
      2 ^ (K - 1 - as.sum) := by
  let C₁ := (Finset.range (2 ^ (K + 1))).filter
    (fun n => n % 2 = 1 ∧ syracuseValTuple as.length n = as)
  let C₀ := (Finset.range (2 ^ K)).filter
    (fun n => n % 2 = 1 ∧ syracuseValTuple as.length n = as)
  let C_sh := (oddDyadicShell (K + 1)).filter (fun n => syracuseValTuple as.length n = as)
  have hpart : C₁ = C₀ ∪ C_sh := by
    ext n
    simp only [C₁, C₀, C_sh, oddDyadicShell, Nat.add_sub_cancel, Finset.mem_union,
      Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases hlt : n < 2 ^ K
      · exact Or.inl ⟨hlt, h2, h3⟩
      · exact Or.inr ⟨⟨⟨by omega, h1⟩, h2⟩, h3⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨⟨⟨hlo, hhi⟩, h2⟩, h3⟩)
      · have hle : 2 ^ K ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ K)
        exact ⟨by omega, h2, h3⟩
      · exact ⟨hhi, h2, h3⟩
  have hdisj : Disjoint C₀ C_sh := by
    rw [Finset.disjoint_left]; intro n h0 hsh
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp h0).1
    have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hsh).1).1
    simp only [Nat.add_sub_cancel] at h2; omega
  have hcard1 : C₁.card = 2 ^ (K - as.sum) :=
    card_syracuse_cylinder_eq_two_pow as has K (by omega)
  have hcard0 : C₀.card = 2 ^ (K - 1 - as.sum) := by
    have hc := card_syracuse_cylinder_eq_two_pow as has (K - 1) hsum
    rwa [show K - 1 + 1 = K by omega] at hc
  have hunion : C₁.card = C₀.card + C_sh.card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hpow2 : 2 ^ (K - as.sum) = 2 * 2 ^ (K - 1 - as.sum) := by
    rw [show K - as.sum = (K - 1 - as.sum) + 1 by omega, pow_succ]; ring
  change C_sh.card = 2 ^ (K - 1 - as.sum)
  omega

private lemma preExhaustion_shell_remainder_linear_chernoff (K : ℕ) (hK : 2000 ≤ K) :
    ((oddDyadicShell (K + 1) \ preExhaustionGoodSeeds K).card : ℝ) / (2 : ℝ) ^ K ≤
      (3 / 2 : ℝ) * (K : ℝ) * (18 / 19 : ℝ) ^ (K / 40) := by
  have hK_not : ¬ K < 2000 := by omega
  have hK1 : 1 ≤ K := by omega
  let S := oddDyadicShell (K + 1)
  let W := preExhaustionWindow K
  have hS_card : S.card = 2 ^ (K - 1) := by
    have hc := t22Drift_oddDyadicShell_cylinder_card hK1 [] (by simp) (by simp)
    simpa [S, syracuseValTuple] using hc
  let badAt : ℕ → Finset ℕ := fun s => S.filter (fun x => sumSyracuseVal s x ∉ canonicalDriftSlice s)
  have hsdiff_sub : S \ preExhaustionGoodSeeds K ⊆ W.biUnion badAt := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxS, hx_not⟩
    simp only [preExhaustionGoodSeeds, hK_not, ↓reduceIte, Finset.mem_filter] at hx_not
    push Not at hx_not
    rcases hx_not hxS with ⟨s, hsW, hbad⟩
    exact Finset.mem_biUnion.mpr ⟨s, hsW, Finset.mem_filter.mpr ⟨hxS, hbad⟩⟩
  have hbad_s : ∀ s ∈ W, ((badAt s).card : ℝ) ≤
      (2 : ℝ) ^ (K - 1) * (3 * (18 / 19 : ℝ) ^ (K / 40)) := by
    intro s hsW
    have hs_mem := hsW
    simp only [W, preExhaustionWindow, hK_not, ↓reduceIte, Finset.mem_Icc] at hs_mem
    let F := canonicalDriftSlice s
    let M := 3 * s + 1
    let GoodTuples := (boundedTuples M s).filter (fun l => l.sum ∈ F)
    let goodSeeds := S.filter (fun x => sumSyracuseVal s x ∈ F)
    have hcomp_card : goodSeeds.card + (badAt s).card = 2 ^ (K - 1) := by
      have hun : goodSeeds ∪ badAt s = S := by
        ext x; simp only [goodSeeds, badAt, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => h.elim And.left And.left,
          fun hx => by by_cases h : sumSyracuseVal s x ∈ F <;> [exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩]⟩
      have hdj : Disjoint goodSeeds (badAt s) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [← Finset.card_union_of_disjoint hdj, hun, hS_card]
    have hgood_sub : GoodTuples.biUnion
        (fun as => S.filter (fun n => syracuseValTuple s n = as)) ⊆ goodSeeds := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨as, has_gt, hx_cyl⟩
      rcases Finset.mem_filter.mp hx_cyl with ⟨hxS, htup⟩
      refine Finset.mem_filter.mpr ⟨hxS, ?_⟩
      rw [← syracuseValTuple_sum s x, htup]
      exact (Finset.mem_filter.mp has_gt).2
    have hdisj_gt : (GoodTuples : Set (List ℕ)).PairwiseDisjoint
        (fun as => S.filter (fun n => syracuseValTuple s n = as)) := by
      intro u _ v _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x hu hv; exact hne ((Finset.mem_filter.mp hu).2.symm.trans (Finset.mem_filter.mp hv).2)
    have hgood_ge : (2 : ℝ) ^ (K - 1) * (∑ a ∈ F, syrSliceQ s F (boundedJointLaw s M) a) ≤
        (goodSeeds.card : ℝ) := by
      have hbi_card : ∑ as ∈ GoodTuples, (S.filter (fun n => syracuseValTuple s n = as)).card ≤
          goodSeeds.card := by
        rw [← Finset.card_biUnion hdisj_gt]; exact Finset.card_le_card hgood_sub
      have hbi_r : (∑ as ∈ GoodTuples, ((S.filter (fun n => syracuseValTuple s n = as)).card : ℝ)) ≤
          (goodSeeds.card : ℝ) := by exact_mod_cast hbi_card
      refine le_trans ?_ hbi_r
      have hcyl_r : ∀ as ∈ GoodTuples,
          (2 : ℝ) ^ (K - 1) * (1 / 2 : ℝ) ^ as.sum =
            ((S.filter (fun n => syracuseValTuple s n = as)).card : ℝ) := by
        intro as has_gt
        rcases Finset.mem_filter.mp has_gt with ⟨has_bt, has_F⟩
        rcases mem_boundedTuples_iff.mp has_bt with ⟨hlen, hbd⟩
        have has_F' := (Finset.mem_filter.mp has_F).2.2
        have hsum_K : as.sum ≤ K - 1 := by omega
        have hcc := t22Drift_oddDyadicShell_cylinder_card hK1 as (fun c hc => (hbd c hc).1) hsum_K
        rw [hlen] at hcc
        change _ = ((S.filter (fun n => syracuseValTuple s n = as)).card : ℝ)
        rw [hcc, Nat.cast_pow, Nat.cast_ofNat]
        have hpow_split : (2 : ℝ) ^ (K - 1) = (2 : ℝ) ^ (K - 1 - as.sum) * (2 : ℝ) ^ as.sum := by
          rw [← pow_add, Nat.sub_add_cancel hsum_K]
        rw [hpow_split, mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
          one_pow, mul_one]
      rw [← Finset.sum_congr rfl hcyl_r, ← Finset.mul_sum]
      refine le_of_eq ?_
      congr 1
      have hgt_part : GoodTuples = F.biUnion (fun a => (boundedTuples M s).filter (fun l => l.sum = a)) := by
        ext l; simp only [GoodTuples, Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨fun h => ⟨l.sum, h.2, h.1, rfl⟩, fun ⟨_, ha, hbt, heq⟩ => ⟨hbt, heq ▸ ha⟩⟩
      have hgt_disj : (F : Set ℕ).PairwiseDisjoint
          (fun a => (boundedTuples M s).filter (fun l => l.sum = a)) := by
        intro a₁ _ a₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro l h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hgt_part, Finset.sum_biUnion hgt_disj]
      refine Finset.sum_congr rfl fun a haF => ?_
      have haM : a ≤ M := (Finset.mem_range.mp (Finset.mem_filter.mp haF).1).le
      rw [(syrSliceQ_boundedJointLaw s M a haM F).1]
      have hc : ∀ l ∈ (boundedTuples M s).filter (fun l => l.sum = a),
          (1 / 2 : ℝ) ^ l.sum = (1 / 2 : ℝ) ^ a := fun l hl => by rw [(Finset.mem_filter.mp hl).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    have hbad_r : ((badAt s).card : ℝ) = (2 : ℝ) ^ (K - 1) - (goodSeeds.card : ℝ) := by
      have hcr : (goodSeeds.card : ℝ) + ((badAt s).card : ℝ) = (2 : ℝ) ^ (K - 1) := by
        exact_mod_cast hcomp_card
      linarith
    have htail := canonicalDriftSlice_tail_decay s
    have hpow_le : (18 / 19 : ℝ) ^ (s / 4) ≤ (18 / 19 : ℝ) ^ (K / 40) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [hbad_r]
    calc (2 : ℝ) ^ (K - 1) - (goodSeeds.card : ℝ)
        ≤ (2 : ℝ) ^ (K - 1) * (1 - ∑ a ∈ F, syrSliceQ s F (boundedJointLaw s M) a) := by
          nlinarith [hgood_ge]
      _ ≤ (2 : ℝ) ^ (K - 1) * (3 * (18 / 19 : ℝ) ^ (s / 4)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ ≤ (2 : ℝ) ^ (K - 1) * (3 * (18 / 19 : ℝ) ^ (K / 40)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) (by positivity)
  have hW_card_le : (W.card : ℝ) ≤ (K : ℝ) := by
    have : W.card ≤ K := by
      simp only [W, preExhaustionWindow, hK_not, ↓reduceIte, Nat.card_Icc]; omega
    exact_mod_cast this
  have htot_bad : ((S \ preExhaustionGoodSeeds K).card : ℝ) ≤
      (K : ℝ) * ((2 : ℝ) ^ (K - 1) * (3 * (18 / 19 : ℝ) ^ (K / 40))) := by
    have h1 : ((S \ preExhaustionGoodSeeds K).card : ℝ) ≤ ∑ s ∈ W, ((badAt s).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsdiff_sub).trans Finset.card_biUnion_le
    calc ((S \ preExhaustionGoodSeeds K).card : ℝ)
        ≤ ∑ s ∈ W, ((badAt s).card : ℝ) := h1
      _ ≤ ∑ _s ∈ W, (2 : ℝ) ^ (K - 1) * (3 * (18 / 19 : ℝ) ^ (K / 40)) :=
          Finset.sum_le_sum hbad_s
      _ = (W.card : ℝ) * ((2 : ℝ) ^ (K - 1) * (3 * (18 / 19 : ℝ) ^ (K / 40))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * ((2 : ℝ) ^ (K - 1) * (3 * (18 / 19 : ℝ) ^ (K / 40))) :=
          mul_le_mul_of_nonneg_right hW_card_le (by positivity)
  have h2K_split : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
    conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ]
    ring
  have h2Km1_ne : (2 : ℝ) ^ (K - 1) ≠ 0 := by positivity
  calc ((S \ preExhaustionGoodSeeds K).card : ℝ) / (2 : ℝ) ^ K
      ≤ ((K : ℝ) * ((2 : ℝ) ^ (K - 1) * (3 * (18 / 19 : ℝ) ^ (K / 40)))) / (2 : ℝ) ^ K :=
        div_le_div_of_nonneg_right htot_bad (by positivity)
    _ = (3 / 2 : ℝ) * (K : ℝ) * (18 / 19 : ℝ) ^ (K / 40) := by
        rw [h2K_split]; field_simp [h2Km1_ne]

/-- Exponential tail bound `(K^2) / 2^(K / 2000)` on the odd-shell remainder outside
    `preExhaustionGoodSeeds K` for `2000 ≤ K`. -/
theorem preExhaustion_shell_remainder_exp_bound (K : ℕ) (hK : 2000 ≤ K) :
    ((oddDyadicShell (K + 1) \ preExhaustionGoodSeeds K).card : ℝ) / (2 : ℝ) ^ K ≤
      (K : ℝ) ^ 2 / (2 : ℝ) ^ (K / 2000) := by
  have hlin := preExhaustion_shell_remainder_linear_chernoff K hK
  have h50 : (18 / 19 : ℝ) ^ 50 ≤ 1 / 2 := by norm_num
  have hq : 50 * (K / 2000) ≤ K / 40 := by omega
  have hpow_le : (18 / 19 : ℝ) ^ (K / 40) ≤ (1 / 2 : ℝ) ^ (K / 2000) := by
    calc (18 / 19 : ℝ) ^ (K / 40) ≤ (18 / 19 : ℝ) ^ (50 * (K / 2000)) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hq
      _ = ((18 / 19 : ℝ) ^ 50) ^ (K / 2000) := pow_mul _ _ _
      _ ≤ (1 / 2 : ℝ) ^ (K / 2000) := pow_le_pow_left₀ (by positivity) h50 _
  have hK_ge2 : (3 / 2 : ℝ) ≤ (K : ℝ) := by
    have : (2000 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  calc ((oddDyadicShell (K + 1) \ preExhaustionGoodSeeds K).card : ℝ) / (2 : ℝ) ^ K
      ≤ (3 / 2 : ℝ) * (K : ℝ) * (18 / 19 : ℝ) ^ (K / 40) := hlin
    _ ≤ ((K : ℝ) * (K : ℝ)) * (1 / 2 : ℝ) ^ (K / 2000) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hK_ge2 hK_pos.le) hpow_le (by positivity) (by positivity)
    _ = (K : ℝ) ^ 2 / (2 : ℝ) ^ (K / 2000) := by
        rw [sq, one_div, inv_pow, div_eq_mul_inv]

/-- Exponential-to-zero decay of the odd-shell remainder outside `preExhaustionGoodSeeds K`. -/
theorem preExhaustion_shell_remainder_tendsto_zero :
    Filter.Tendsto
      (fun K : ℕ => ((oddDyadicShell (K + 1) \ preExhaustionGoodSeeds K).card : ℝ) / (2 : ℝ) ^ K)
      Filter.atTop (nhds 0) := by
  obtain ⟨C_p, hCp_pos, hCp⟩ := exp_mul_poly_le_const (r := (37 / 38 : ℝ))
    (by norm_num) (by norm_num) 1
  have hbd_ev : ∀ K : ℕ, 2000 ≤ K →
      ((oddDyadicShell (K + 1) \ preExhaustionGoodSeeds K).card : ℝ) / (2 : ℝ) ^ K ≤
        (60 * C_p) * (37 / 38 : ℝ) ^ (K / 40) := by
    intro K hK
    have hdiv_le := preExhaustion_shell_remainder_linear_chernoff K hK
    refine hdiv_le.trans ?_
    set q := K / 40
    have hK_40 : (K : ℝ) ≤ 40 * ((q + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show K ≤ 40 * (q + 1) by dsimp [q]; omega)
    have h18_sq : (18 / 19 : ℝ) ^ q ≤ (37 / 38 : ℝ) ^ q * (37 / 38 : ℝ) ^ q := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) q
    calc (3 / 2 : ℝ) * (K : ℝ) * (18 / 19 : ℝ) ^ q
        ≤ (3 / 2 : ℝ) * (40 * ((q + 1 : ℕ) : ℝ)) * ((37 / 38 : ℝ) ^ q * (37 / 38 : ℝ) ^ q) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left hK_40 (by norm_num))
            h18_sq (by positivity) (by positivity)
      _ = 60 * ((((q + 1 : ℕ) : ℝ) ^ 1) * (37 / 38 : ℝ) ^ q) * (37 / 38 : ℝ) ^ q := by ring
      _ ≤ 60 * C_p * (37 / 38 : ℝ) ^ q :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCp q) (by norm_num)) (by positivity)
  have hdiv40 : Filter.Tendsto (fun K : ℕ => K / 40) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨40 * b, fun K hK => by omega⟩
  have hrhs_tend : Filter.Tendsto (fun K : ℕ => (60 * C_p) * (37 / 38 : ℝ) ^ (K / 40))
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 37 / 38)
        (by norm_num : (37 / 38 : ℝ) < 1)).comp hdiv40).const_mul (60 * C_p)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
    (Filter.Eventually.of_forall fun _ => by positivity)
    (Filter.eventually_atTop.mpr ⟨2000, hbd_ev⟩)

end
end CollatzSynthesis.Tier3BClosure

/- APAF Bioinformatics | PreExhaustionDriftWeight.lean | Approved | 2026-12-07 -/
