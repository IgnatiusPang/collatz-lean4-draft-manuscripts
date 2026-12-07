/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import PostTaoBridge.PreExhaustionNegBinCore

/-!
# Campaign 16 Phase 3 (Part 1B): Log-Free Linear Drift Separation & Uniform `Ω_K(y) ≤ 30000` Bound

Uses `3^5 = 243 ≤ 256 = 2^8` together with `negBinProb_peak_le_inv_sqrt` and `negBinProb_cubic_tail`
to prove a uniform `(K, y)`-independent ceiling `Ω_K(y) ≤ 30000` on the joint `(s, a)` drift weights
for all `K ≥ 2000`.
-/

namespace PostTaoBridge.PreExhaustionCosetDriftWeight

open scoped BigOperators Classical
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.SyracuseMutualInfoCriteria
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.TwistedMultiscaleL1Decay
open PostTaoBridge.UnifiedSyracuseFrontierBridge

noncomputable section

private lemma preDrift_same_y_linear_separation {K s₀ a₀ s a y : ℕ}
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
  · have h := hdir ha₀K haK h₀ h₁ hle
    omega
  · have h := hdir haK ha₀K h₁ h₀ (by omega)
    omega

private lemma preDrift_hit_a_card_le_two_of_le_K {K s y : ℕ}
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

/-- **Uniform Joint `(s, a)` Drift-Weight Ceiling (`drift_weight_sum_uniform_bound`):**
    For every `K ≥ 2000` and every target integer `y : ℕ`,
    `∑ s ∈ preExhaustionWindow K, ∑ a ∈ canonicalDriftSlice s, driftWeight K s a y ≤ 30000`. -/
theorem drift_weight_sum_uniform_bound (K y : ℕ) (hK : 2000 ≤ K) :
    (∑ s ∈ preExhaustionWindow K, ∑ a ∈ canonicalDriftSlice s, driftWeight K s a y) ≤ 30000 := by
  have hK_not : ¬ K < 2000 := by omega
  have hW_eq : preExhaustionWindow K = Finset.Icc (K / 10) ((3 * K) / 10) := by
    simp [preExhaustionWindow, hK_not]
  have hW_card_ge : (K : ℝ) / 5 ≤ ((preExhaustionWindow K).card : ℝ) := by
    have hc5 : K ≤ 5 * (preExhaustionWindow K).card := by rw [hW_eq, Nat.card_Icc]; omega
    have hcr5 : (K : ℝ) ≤ 5 * ((preExhaustionWindow K).card : ℝ) := by exact_mod_cast hc5
    linarith
  have hlog_le : logNorm (2 ^ (K + 1) - 1) ≤ ((K + 1 : ℕ) : ℝ) :=
    (dyadic_shell_logWeight_bounds Set.univ 0 (K + 1)).2.2 (by omega)
  have hpref_le : 4 * logNorm (2 ^ (K + 1) - 1) / ((preExhaustionWindow K).card : ℝ) ≤ 25 := by
    have hW_pos : (0 : ℝ) < ((preExhaustionWindow K).card : ℝ) := by
      have : (0 : ℝ) < (K : ℝ) / 5 := by positivity
      linarith
    rw [div_le_iff₀ hW_pos]
    have hK_pos : (2000 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    push_cast at hlog_le
    linarith
  have hq_nn : ∀ s a, 0 ≤ syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a :=
    fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hpull : (∑ s ∈ preExhaustionWindow K, ∑ a ∈ canonicalDriftSlice s, driftWeight K s a y) ≤
      25 * ∑ s ∈ preExhaustionWindow K, ∑ a ∈ canonicalDriftSlice s,
        if inHarmonicBin K s a y then
          syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a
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
        syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a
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
      have h2 := preDrift_same_y_linear_separation
        (ha_le_K_of_W hsa₀_W.1 hsa₀_W.2.1) (ha_le_K_of_W hs ha) hsa₀_W.2.2 hbin
      have hmin := hsa₀_min (s, a) (hmem_sa hs ha hbin)
      dsimp at hmin
      omega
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
        syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a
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
          preDrift_hit_a_card_le_two_of_le_K (fun a ha => ha_le_K_of_W hs_W ha)
        have hsqrt_s : Real.sqrt (K : ℝ) / 4 ≤ Real.sqrt (s : ℝ) := by
          have h16 : (K : ℝ) / 16 ≤ (s : ℝ) := by
            have : K ≤ 16 * s := by omega
            have hr : (K : ℝ) ≤ 16 * (s : ℝ) := by exact_mod_cast this
            linarith
          have hsq : (Real.sqrt (K : ℝ) / 4) ^ 2 ≤ (s : ℝ) := by
            rw [div_pow, Real.sq_sqrt hK_pos.le]; norm_num; exact h16
          exact Real.le_sqrt_of_sq_le hsq
        have hpt_a : ∀ a ∈ (canonicalDriftSlice s).filter (fun a => inHarmonicBin K s a y),
            syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a ≤
              4 / Real.sqrt (K : ℝ) := by
          intro a ha_f
          have ha_F := (Finset.mem_filter.mp ha_f).1
          have ha_flt := Finset.mem_filter.mp ha_F
          have hsa : s ≤ a := by omega
          have haM : a ≤ 3 * s + 1 := (Finset.mem_range.mp ha_flt.1).le
          rw [syrSliceQ_eq_negBinProb hs1 hsa haM]
          refine (negBinProb_peak_le_inv_sqrt hs1 hsa).trans ?_
          have : 1 / (Real.sqrt (K : ℝ) / 4) = 4 / Real.sqrt (K : ℝ) := by ring
          rw [← this]
          exact one_div_le_one_div_of_le (by positivity) hsqrt_s
        dsimp [rowSum]
        rw [← Finset.sum_filter]
        calc ∑ a ∈ (canonicalDriftSlice s).filter (fun a => inHarmonicBin K s a y),
              syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a
            ≤ ∑ _a ∈ (canonicalDriftSlice s).filter (fun a => inHarmonicBin K s a y),
                (4 / Real.sqrt (K : ℝ)) := Finset.sum_le_sum hpt_a
          _ = (((canonicalDriftSlice s).filter (fun a => inHarmonicBin K s a y)).card : ℝ) *
                (4 / Real.sqrt (K : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * (4 / Real.sqrt (K : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard2) (by positivity)
          _ = 8 / Real.sqrt (K : ℝ) := by ring
      have hcard_Wnear : W_near.card ≤ 2 * D_cut + 1 := by
        have hsub : W_near ⊆ Finset.Icc (s₀ - D_cut) (s₀ + D_cut) := by
          intro s hs; have hd := (Finset.mem_filter.mp hs).2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        refine (Finset.card_le_card hsub).trans ?_
        rw [Nat.card_Icc]; omega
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
          preDrift_hit_a_card_le_two_of_le_K (fun a ha => ha_le_K_of_W hs_W ha)
        have hpt_a : ∀ a ∈ (canonicalDriftSlice s).filter (fun a => inHarmonicBin K s a y),
            syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a ≤
              (54000 * (K : ℝ)) / ((d : ℝ) ^ 3) := by
          intro a ha_f
          rcases Finset.mem_filter.mp ha_f with ⟨ha_F, hbin⟩
          have ha_flt := Finset.mem_filter.mp ha_F
          have hsa : s ≤ a := by omega
          have haM : a ≤ 3 * s + 1 := (Finset.mem_range.mp ha_flt.1).le
          rw [syrSliceQ_eq_negBinProb hs1 hsa haM]
          have hsp := hsep hs_W ha_F hbin
          set Δ' : ℕ := (d - 5) / 5
          have hd40 : 40 ≤ d := by
            have : 1 ≤ Nat.sqrt K := Nat.sqrt_pos.mpr (by omega)
            dsimp [D_cut] at hd_gt; omega
          have hΔ'3 : 3 ≤ Δ' := by dsimp [Δ']; omega
          have hΔ'_dev : Δ' ≤ Int.natAbs ((a : ℤ) - 2 * (s : ℤ)) := by dsimp [Δ']; omega
          have hcub' := negBinProb_cubic_tail hs1 hsa hΔ'3 hΔ'_dev
          have hd_10 : (d : ℝ) / 10 ≤ (Δ' : ℝ) := by
            have hnat : d ≤ 10 * Δ' := by dsimp [Δ']; omega
            have hr : (d : ℝ) ≤ 10 * (Δ' : ℝ) := by exact_mod_cast hnat
            linarith
          have hs_le_K : (s : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show s ≤ K by omega)
          calc negBinProb s a ≤ 54 * (s : ℝ) / ((Δ' : ℝ) ^ 3) := hcub'
            _ ≤ 54 * (K : ℝ) / (((d : ℝ) / 10) ^ 3) :=
                div_le_div₀ (by positivity) (by linarith) (pow_pos (by positivity) 3)
                  (pow_le_pow_left₀ (by positivity) hd_10 3)
            _ = (54000 * (K : ℝ)) / ((d : ℝ) ^ 3) := by ring
        dsimp [rowSum]
        rw [← Finset.sum_filter]
        calc ∑ a ∈ (canonicalDriftSlice s).filter (fun a => inHarmonicBin K s a y),
              syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a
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
        constructor
        · intro hs
          by_cases h : s₀ ≤ s
          · exact Or.inl ⟨hs, h⟩
          · exact Or.inr ⟨hs, h⟩
        · intro h; exact h.elim And.left And.left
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
              ≤ ∑ s ∈ S_sub, (108000 * (K : ℝ)) / ((g s : ℝ) ^ 3) := by
                refine Finset.sum_le_sum fun s hs => ?_
                rw [(hg s hs).1]; exact hrow_far s (hsub_f hs)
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
            _ ≤ 270 := by
                rw [div_le_iff₀ (pow_pos hD_pos 2)]; linarith
      have hhi_bd := hhalf_far W_far_hi (Finset.filter_subset _ _)
        ⟨fun s => s - s₀, fun s₁ h₁ s₂ h₂ heq => by
          dsimp at heq
          have := (Finset.mem_filter.mp h₁).2
          have := (Finset.mem_filter.mp h₂).2; omega,
         fun s hs => by
          rcases Finset.mem_filter.mp hs with ⟨hs_f, hle⟩
          rcases Finset.mem_filter.mp hs_f with ⟨hs_W, hgt⟩
          have hs_mem : s ∈ W := hs_W
          rw [hW_eq, Finset.mem_Icc] at hs_mem
          have hs0_mem : s₀ ∈ W := hsa₀_W.1
          rw [hW_eq, Finset.mem_Icc] at hs0_mem
          dsimp
          refine ⟨by omega, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩⟩
      have hlo_bd := hhalf_far W_far_lo (Finset.filter_subset _ _)
        ⟨fun s => s₀ - s, fun s₁ h₁ s₂ h₂ heq => by
          dsimp at heq
          have := (Finset.mem_filter.mp h₁).2
          have := (Finset.mem_filter.mp h₂).2; omega,
         fun s hs => by
          rcases Finset.mem_filter.mp hs with ⟨hs_f, hnot⟩
          rcases Finset.mem_filter.mp hs_f with ⟨hs_W, hgt⟩
          have hs_mem : s ∈ W := hs_W
          rw [hW_eq, Finset.mem_Icc] at hs_mem
          have hs0_mem : s₀ ∈ W := hsa₀_W.1
          rw [hW_eq, Finset.mem_Icc] at hs0_mem
          dsimp
          refine ⟨by omega, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩⟩
      rw [hfar_part, Finset.sum_union hfar_disj]; linarith
    linarith
  · have hzero : ∀ s ∈ W, ∀ a ∈ canonicalDriftSlice s,
        (if inHarmonicBin K s a y then
          syrSliceQ s (canonicalDriftSlice s) (syrTupleJointLaw s (3 * s + 1)) a
        else 0) = 0 := by
      intro s hs a ha
      by_cases hbin : inHarmonicBin K s a y
      · exfalso; apply hHit
        exact ⟨(s, a), Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
          ⟨s, hs, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩, hbin⟩⟩
      · simp [hbin]
    rw [Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun a ha => hzero s hs a ha]
    norm_num

end
end PostTaoBridge.PreExhaustionCosetDriftWeight

/- APAF Bioinformatics | PreExhaustionCosetDriftWeight.lean | Approved | 2026-12-07 -/
