/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.EvenToOddShellAndBaseRelay

/-!
# Campaign 9 Part 3: Multi-Leg Pre-Exhaustion Exponential Hierarchy

Proves `multileg_relay_dyadic_shell_exponential_hierarchy` via `odd_inductive_step_decay` (`θ_r = (9/10)^(r+1)`, `L_r = 4^(r+2)`, universal prefactor `2^18`).
-/

namespace PostTaoBridge.SubpolynomialNaturalDensityRelay

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SyracusePreExhaustionCoalescence
open PostTaoBridge.MultiLegKorecPreExhaustionRelay

private lemma odd_inductive_step_decay (r : ℕ)
    (ih : ∀ K : ℕ,
      dyadicShellDensity (collatzExceptionalSet (fun n => (n : ℝ) ^ ((9 / 10 : ℝ) ^ (r + 1)))) K ≤
        (2 ^ 18 : ℝ) * (2 : ℝ) ^ (-(K : ℝ) / (2 ^ (4 ^ (r + 2)) : ℝ))) :
    ∀ m : ℕ,
      (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
          (u : ℝ) ^ ((9 / 10 : ℝ) ^ (r + 2)) < (collatzOrbitMin u : ℝ))).card : ℝ) ≤
        (2 ^ 16 : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(1 / (2 ^ (3 * 4 ^ (r + 2)) : ℕ) : ℝ) * (m : ℝ)) := by
  intro m
  let L := 4 ^ (r + 2)
  have hL16 : 16 ≤ L := by
    have : 4 ^ 2 ≤ 4 ^ (r + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    exact this
  by_cases hm : m < 2 ^ (3 * L + 4)
  · have hcard : ((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
        (u : ℝ) ^ ((9 / 10 : ℝ) ^ (r + 2)) < (collatzOrbitMin u : ℝ))).card ≤ 2 ^ m := by
      have h1 : ((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
          (u : ℝ) ^ ((9 / 10 : ℝ) ^ (r + 2)) < (collatzOrbitMin u : ℝ))).card ≤ (oddDyadicShell (m + 1)).card :=
        Finset.card_filter_le _ _
      have h2 : (oddDyadicShell (m + 1)).card ≤ (Finset.Ico (2 ^ m) (2 ^ (m + 1))).card := by
        rw [oddDyadicShell, Nat.add_sub_cancel]
        exact Finset.card_filter_le _ _
      have h3 : (Finset.Ico (2 ^ m) (2 ^ (m + 1))).card = 2 ^ m := by
        rw [Nat.card_Ico, pow_succ', Nat.two_mul, Nat.add_sub_cancel]
      exact le_trans h1 (le_trans h2 h3.le)
    have hpow_ge : (1 : ℝ) ≤ (2 ^ 16 : ℝ) * (2 : ℝ) ^ (-(1 / (2 ^ (3 * L) : ℕ) : ℝ) * (m : ℝ)) := by
      have hm_R : (m : ℝ) ≤ ((2 ^ (3 * L + 4) : ℕ) : ℝ) := by exact_mod_cast hm.le
      have h2_eq : ((2 ^ (3 * L + 4) : ℕ) : ℝ) = 16 * ((2 ^ (3 * L) : ℕ) : ℝ) := by
        rw [pow_add]
        push_cast
        ring
      have hdiv_le : (m : ℝ) / ((2 ^ (3 * L) : ℕ) : ℝ) ≤ 16 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [h2_eq]
      have hexp : (-16 : ℝ) ≤ -(1 / (2 ^ (3 * L) : ℕ) : ℝ) * (m : ℝ) := by
        calc (-16 : ℝ) ≤ -((m : ℝ) / ((2 ^ (3 * L) : ℕ) : ℝ)) := by linarith
          _ = -(1 / (2 ^ (3 * L) : ℕ) : ℝ) * (m : ℝ) := by ring
      have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
      have hprod : (2 ^ 16 : ℝ) * (2 : ℝ) ^ (-16 : ℝ) = 1 := by
        rw [show (2 ^ 16 : ℝ) = (2 : ℝ) ^ (16 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
        norm_num
      linarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (2 ^ 16 : ℝ))]
    calc (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
          (u : ℝ) ^ ((9 / 10 : ℝ) ^ (r + 2)) < (collatzOrbitMin u : ℝ))).card : ℝ)
        ≤ (2 : ℝ) ^ m := by exact_mod_cast hcard
      _ = (2 : ℝ) ^ m * 1 := (mul_one _).symm
      _ ≤ (2 : ℝ) ^ m * ((2 ^ 16 : ℝ) * (2 : ℝ) ^ (-(1 / (2 ^ (3 * L) : ℕ) : ℝ) * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow_ge (by positivity)
      _ = (2 ^ 16 : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(1 / (2 ^ (3 * L) : ℕ) : ℝ) * (m : ℝ)) := by ring
  · have hm_ge : 2 ^ (3 * L + 4) ≤ m := Nat.not_lt.mp hm
    have hm_220 : 220 ≤ m := by
      have h52 : 2 ^ 52 ≤ 2 ^ (3 * L + 4) := Nat.pow_le_pow_right (by decide) (by omega)
      have h220 : 220 ≤ 2 ^ 52 := by decide
      exact le_trans (le_trans h220 h52) hm_ge
    have hm1_ge2 : 2 ≤ m + 1 := le_trans (by decide : 2 ≤ 220) (le_trans hm_220 (Nat.le_succ m))
    let m_drift := 2 ^ (L + 2)
    have hmd_ge16 : 16 ≤ m_drift := by
      have : 2 ^ 4 ≤ 2 ^ (L + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      exact this
    let q := m / 22
    let t := 10 * q
    let B := t / m_drift + 1
    have hwin := good_slice_drop_and_window m m_drift hm_220 hmd_ge16
    let θr : ℝ := (9 / 10 : ℝ) ^ (r + 1)
    let θr1 : ℝ := (9 / 10 : ℝ) ^ (r + 2)
    have hθr1_eq : θr1 = (9 / 10 : ℝ) * θr := by dsimp [θr, θr1]; rw [pow_succ]; ring
    let E_odd : Finset ℕ :=
      (oddDyadicShell (m + 1)).filter (fun u : ℕ => (u : ℝ) ^ θr1 < (collatzOrbitMin u : ℝ))
    let E_tail : Finset ℕ := (oddDyadicShell (m + 1)).filter (fun u : ℕ =>
      ¬ ∃ S ∈ Finset.Icc (2 * t - B) (2 * t + B), syrHalvingTuple t u ∈ goodDriftSlice t S B)
    let E_slice : ℕ → Finset ℕ := fun S =>
      (oddDyadicShell (m + 1)).filter (fun u : ℕ =>
        syrHalvingTuple t u ∈ goodDriftSlice t S B ∧ (u : ℝ) ^ θr1 < (collatzOrbitMin u : ℝ))
    have hpart : E_odd ⊆ E_tail ∪ (Finset.Icc (2 * t - B) (2 * t + B)).biUnion E_slice := by
      intro u hu
      simp only [E_odd, E_tail, E_slice, Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion] at hu ⊢
      by_cases hex : ∃ S ∈ Finset.Icc (2 * t - B) (2 * t + B), syrHalvingTuple t u ∈ goodDriftSlice t S B
      · rcases hex with ⟨S, hS, hgood⟩
        exact Or.inr ⟨S, hS, hu.1, hgood, hu.2⟩
      · exact Or.inl ⟨hu.1, hex⟩
    let k_tgt_fn : ℕ → ℕ := fun S => Nat.log 2 ((3 ^ t * 2 ^ m) / 2 ^ S)
    have hslice_bd : ∀ S ∈ Finset.Icc (2 * t - B) (2 * t + B),
        ((E_slice S).card : ℝ) ≤
          (2 ^ 14 : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) := by
      intro S hS
      let G := goodDriftSlice t S B
      let S_slice := (oddDyadicShell (m + 1)).filter (fun u => syrHalvingTuple t u ∈ G)
      let k_tgt := k_tgt_fn S
      let E_bad := collatzExceptionalSet (fun n => (n : ℝ) ^ θr)
      let Y_bad := dyadicShell E_bad k_tgt ∪ dyadicShell E_bad (k_tgt + 1) ∪ dyadicShell E_bad (k_tgt + 2)
      let M := (4 ^ t * 2 ^ B) / 3 ^ t + 1
      let W := 2 ^ (m - 1 - S)
      have hM_pos : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
      have hS_pos : ∀ u ∈ S_slice, 1 ≤ u := by
        intro u hu
        rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu
        exact le_trans (Nat.one_le_pow _ _ (by decide)) hu.1.1.1
      have hS_word : ∀ u ∈ S_slice, syrHalvingTuple t u ∈ G := by
        intro u hu
        exact (Finset.mem_filter.mp hu).2
      have hG_pos : ∀ ks ∈ G, ∀ c ∈ ks, 1 ≤ c := by
        intro ks hks
        dsimp only [G] at hks
        rw [goodDriftSlice, Finset.mem_filter, posTuplesLe_mem_iff] at hks
        exact hks.1.2.1
      have hG_len : ∀ ks ∈ G, ks.length = t := by
        intro ks hks
        dsimp only [G] at hks
        rw [goodDriftSlice, Finset.mem_filter, posTuplesLe_mem_iff] at hks
        exact hks.1.1
      have hG_sum : ∀ ks ∈ G, ks.sum = S := by
        intro ks hks
        dsimp only [G] at hks
        rw [goodDriftSlice, Finset.mem_filter] at hks
        exact hks.2.1
      have hG_lt : ∀ ks ∈ G, syracuseTupleC ks < M * 3 ^ t := by
        intro ks hks
        have hks' := hks
        dsimp only [G] at hks'
        rw [goodDriftSlice, Finset.mem_filter] at hks'
        have hdr := syracuseTupleC_prefix_drift_archimedean_bound ks B (by rw [hG_len ks hks]; exact hks'.2.2)
        rw [hG_len ks hks] at hdr
        have hdm : 4 ^ t * 2 ^ B < M * 3 ^ t := by
          have := Nat.div_add_mod (4 ^ t * 2 ^ B) (3 ^ t)
          have hmod := Nat.mod_lt (4 ^ t * 2 ^ B) (by positivity : 0 < 3 ^ t)
          dsimp [M]; nlinarith
        exact lt_trans hdr.2 hdm
      have hS_le_m2 : S ≤ m - 2 := le_trans (Finset.mem_Icc.mp hS).2 hwin.1
      have hS_le_m1 : S ≤ m - 1 := le_trans hS_le_m2 (Nat.sub_le_sub_left (by decide : 1 ≤ 2) m)
      have hcyl : ∀ ks ∈ G, (S_slice.filter (fun u => syrHalvingTuple t u = ks)).card ≤ W := by
        intro ks hks
        have hsub_cyl : S_slice.filter (fun u => syrHalvingTuple t u = ks) ⊆
            (oddDyadicShell (m + 1)).filter (fun u => syrHalvingTuple t u = ks) := by
          intro u hu
          rw [Finset.mem_filter] at hu ⊢
          exact ⟨(Finset.mem_filter.mp hu.1).1, hu.2⟩
        have hS_le : ks.sum ≤ (m + 1) - 2 := by
          rw [hG_sum ks hks]
          exact le_trans hS_le_m2 (Nat.sub_le_sub_right (Nat.le_succ m) 2)
        have hdisc := dyadic_shell_halving_tuple_uniform_discrepancy (m + 1) hm1_ge2 ks
          (hG_pos ks hks) hS_le
        have hcard_cyl := hdisc.2.1
        rw [hG_len ks hks] at hcard_cyl
        have hW_eq : (m + 1) - 2 - ks.sum = m - 1 - S := by
          rw [hG_sum ks hks, Nat.succ_sub_succ_eq_sub]
        rw [hW_eq] at hcard_cyl
        exact (Finset.card_le_card hsub_cyl).trans hcard_cyl.le
      have hbridge := (pre_exhaustion_slice_coalescence_contraction_bridge S_slice Y_bad G t S M W
        hM_pos hS_pos hS_word hG_pos hG_len hG_sum hG_lt hcyl).2
      have hE_sub : E_slice S ⊆ S_slice.filter (fun u => Nat.iterate syrOddStep t u ∈ Y_bad) := by
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        rcases hx with ⟨hx_odd, hgood, hx_exc⟩
        refine ⟨Finset.mem_filter.mpr ⟨hx_odd, hgood⟩, ?_⟩
        have hx_mem := hx_odd
        rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hx_mem
        have hx_pos : 1 ≤ x := le_trans (Nat.one_le_pow _ _ (by decide)) hx_mem.1.1
        have hxw := hwin.2 S hS x hx_odd hgood
        let y := Nat.iterate syrOddStep t x
        have hy_pos : 1 ≤ y := iterate_syrOddStep_pos hx_pos
        have hy_lt : (y : ℝ) < (2 : ℝ) ^ ((9 / 10 : ℝ) * (m : ℝ)) := hxw.1
        have hθr_pos : 0 < θr := by positivity
        have hy_rpow_lt : (y : ℝ) ^ θr < ((2 : ℝ) ^ ((9 / 10 : ℝ) * (m : ℝ))) ^ θr :=
          Real.rpow_lt_rpow (Nat.cast_nonneg y) hy_lt hθr_pos
        have hrhs_eq : ((2 : ℝ) ^ ((9 / 10 : ℝ) * (m : ℝ))) ^ θr = (2 : ℝ) ^ (θr1 * (m : ℝ)) := by
          rw [← Real.rpow_mul (by norm_num), hθr1_eq]; ring_nf
        have h2m_le_x : (2 : ℝ) ^ (θr1 * (m : ℝ)) ≤ (x : ℝ) ^ θr1 := by
          have h1 : (2 : ℝ) ^ m ≤ (x : ℝ) := by exact_mod_cast hx_mem.1.1
          have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ θr1)
          rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num), mul_comm (m : ℝ)] at h2
          exact h2
        have hmin_le : collatzOrbitMin x ≤ collatzOrbitMin y :=
          ((collatzOrbitMin_syrOddStep_and_pow2_dominance x t 0).2.2.2 hx_pos hx_mem.2).2.2
        have hy_bad_mem : y ∈ E_bad := by
          refine ⟨hy_pos, ?_⟩
          have hminR : (collatzOrbitMin x : ℝ) ≤ (collatzOrbitMin y : ℝ) := Nat.cast_le.mpr hmin_le
          linarith [hy_rpow_lt, hrhs_eq, h2m_le_x, hx_exc]
        have hy_ico := hxw.2.2.2
        rw [Finset.mem_Ico] at hy_ico
        rw [Finset.mem_union, Finset.mem_union]
        by_cases h1 : y < 2 ^ (k_tgt + 1)
        · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hy_ico.1, h1⟩, hy_bad_mem⟩))
        · by_cases h2 : y < 2 ^ (k_tgt + 2)
          · exact Or.inl (Or.inr (Finset.mem_filter.mpr
              ⟨Finset.mem_Ico.mpr ⟨Nat.not_lt.mp h1, h2⟩, hy_bad_mem⟩))
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.not_lt.mp h2, hy_ico.2⟩, hy_bad_mem⟩)
      have hk_tgt_ge : m / 2 ≤ k_tgt := by
        have h3_10_lo : 2 ^ 15 ≤ 3 ^ 10 := by decide
        have h3t_lo : 2 ^ (15 * q) ≤ 3 ^ t := by
          dsimp [t]
          calc 2 ^ (15 * q) = (2 ^ 15) ^ q := by rw [pow_mul]
            _ ≤ (3 ^ 10) ^ q := Nat.pow_le_pow_left h3_10_lo q
            _ = 3 ^ (10 * q) := by rw [← pow_mul]
        have hB_le : B ≤ q + 1 := by
          have h1 : t / m_drift ≤ t / 16 := Nat.div_le_div_left hmd_ge16 (by decide)
          have h2 : (10 * q) / 16 ≤ q := by
            have : 10 * q ≤ 16 * q := Nat.mul_le_mul_right q (by decide : 10 ≤ 16)
            exact (Nat.div_le_iff_le_mul_add_pred (by decide : 0 < 16)).mpr (le_trans this (Nat.le_add_right _ _))
          dsimp [B]
          exact Nat.succ_le_succ (le_trans h1 (by simpa [t] using h2))
        have hS2 : S ≤ 20 * q + B := by
          have hS2' := (Finset.mem_Icc.mp hS).2
          dsimp only [t] at hS2'
          omega
        have hdiv_ge : 2 ^ (m / 2) ≤ (3 ^ t * 2 ^ m) / 2 ^ S := by
          rw [Nat.le_div_iff_mul_le (by positivity)]
          have h2S_le : 2 ^ S ≤ 2 ^ (20 * q + B) := Nat.pow_le_pow_right (by decide) hS2
          have h2m2 : m / 2 + (20 * q + B) ≤ 15 * q + m :=
            odd_slice_exp_lin m B hm_220 hB_le
          calc 2 ^ (m / 2) * 2 ^ S ≤ 2 ^ (m / 2) * 2 ^ (20 * q + B) := Nat.mul_le_mul_left _ h2S_le
            _ = 2 ^ (m / 2 + (20 * q + B)) := by rw [← pow_add]
            _ ≤ 2 ^ (15 * q + m) := Nat.pow_le_pow_right (by decide) h2m2
            _ = 2 ^ (15 * q) * 2 ^ m := by rw [pow_add]
            _ ≤ 3 ^ t * 2 ^ m := Nat.mul_le_mul_right _ h3t_lo
        exact (Nat.le_log_iff_pow_le (by decide : 1 < 2)
          (lt_of_lt_of_le (by positivity) hdiv_ge).ne').mpr hdiv_ge
      have hk2S_le : 2 ^ k_tgt * 2 ^ S ≤ 3 ^ t * 2 ^ m := by
        have h2S_le : 2 ^ S ≤ 2 ^ m :=
          Nat.pow_le_pow_right (by decide) (le_trans hS_le_m2 (Nat.sub_le m 2))
        have h3t_hi : 2 ^ m ≤ 3 ^ t * 2 ^ m := Nat.le_mul_of_pos_left _ (by positivity)
        have hdiv_pos : 0 < (3 ^ t * 2 ^ m) / 2 ^ S :=
          Nat.div_pos (le_trans h2S_le h3t_hi) (by positivity)
        have h1 : 2 ^ k_tgt ≤ (3 ^ t * 2 ^ m) / 2 ^ S := Nat.pow_log_le_self 2 hdiv_pos.ne'
        exact (Nat.le_div_iff_mul_le (by positivity)).mp h1
      have hY_card : (Y_bad.card : ℝ) ≤
          7 * (2 ^ 18 : ℝ) * (2 ^ k_tgt : ℝ) * (2 : ℝ) ^ (-(k_tgt : ℝ) / (2 ^ L : ℝ)) := by
        have hstep_ih := fun d => ih (k_tgt + d)
        have hdyad : ∀ d : ℕ, (d ≤ 2) → ((dyadicShell E_bad (k_tgt + d)).card : ℝ) ≤
            (2 ^ 18 : ℝ) * (2 : ℝ) ^ d * (2 ^ k_tgt : ℝ) * (2 : ℝ) ^ (-(k_tgt : ℝ) / (2 ^ L : ℝ)) := by
          intro d hd
          have h1 := hstep_ih d
          unfold dyadicShellDensity at h1
          rw [div_le_iff₀ (by positivity)] at h1
          have hpow_le : (2 : ℝ) ^ (-((k_tgt + d : ℕ) : ℝ) / (2 ^ L : ℝ)) ≤
              (2 : ℝ) ^ (-(k_tgt : ℝ) / (2 ^ L : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hle : (k_tgt : ℝ) ≤ ((k_tgt + d : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right k_tgt d
            have hdiv := div_le_div_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ (2 ^ L : ℝ))
            rw [neg_div, neg_div]
            exact neg_le_neg hdiv
          calc ((dyadicShell E_bad (k_tgt + d)).card : ℝ)
              ≤ (2 ^ 18 : ℝ) * (2 : ℝ) ^ (-((k_tgt + d : ℕ) : ℝ) / (2 ^ L : ℝ)) * (2 : ℝ) ^ (k_tgt + d) := h1
            _ ≤ (2 ^ 18 : ℝ) * (2 : ℝ) ^ (-(k_tgt : ℝ) / (2 ^ L : ℝ)) * ((2 ^ k_tgt : ℝ) * (2 : ℝ) ^ d) := by
                refine (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow_le (by positivity))
                  (by positivity)).trans_eq ?_
                rw [pow_add]
            _ = (2 ^ 18 : ℝ) * (2 : ℝ) ^ d * (2 ^ k_tgt : ℝ) * (2 : ℝ) ^ (-(k_tgt : ℝ) / (2 ^ L : ℝ)) := by ring
        have hunion_nat : Y_bad.card ≤
            (dyadicShell E_bad k_tgt).card + (dyadicShell E_bad (k_tgt + 1)).card +
              (dyadicShell E_bad (k_tgt + 2)).card :=
          le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        have hunion_R : (Y_bad.card : ℝ) ≤
            ((dyadicShell E_bad k_tgt).card : ℝ) + ((dyadicShell E_bad (k_tgt + 1)).card : ℝ) +
              ((dyadicShell E_bad (k_tgt + 2)).card : ℝ) := by exact_mod_cast hunion_nat
        have hd0 := hdyad 0 (by decide)
        have hd1 := hdyad 1 (by decide)
        have hd2 := hdyad 2 (by decide)
        norm_num at hd0 hd1 hd2
        linarith
      have hG_le_2S : G.card ≤ 2 ^ S := by
        have hpart_G : S_slice = G.biUnion (fun ks => S_slice.filter (fun u => syrHalvingTuple t u = ks)) := by
          ext u
          simp only [Finset.mem_biUnion, Finset.mem_filter, S_slice]
          exact ⟨fun hu => ⟨syrHalvingTuple t u, hu.2, hu, rfl⟩, fun ⟨ks, _, hu, _⟩ => hu⟩
        have hdisj_G : Set.PairwiseDisjoint (G : Set (List ℕ))
            (fun ks => S_slice.filter (fun u => syrHalvingTuple t u = ks)) := by
          intro ks₁ _ ks₂ _ hne
          refine Finset.disjoint_left.mpr ?_
          intro u h1 h2
          simp only [Finset.mem_filter] at h1 h2
          exact hne (h1.2.symm.trans h2.2)
        have hcyl_eq : ∀ ks ∈ G, (S_slice.filter (fun u => syrHalvingTuple t u = ks)).card = W := by
          intro ks hks
          have hsame : S_slice.filter (fun u => syrHalvingTuple t u = ks) =
              (oddDyadicShell (m + 1)).filter (fun u => syrHalvingTuple t u = ks) := by
            ext u
            simp only [Finset.mem_filter, S_slice]
            exact ⟨fun ⟨⟨hu, _⟩, heq⟩ => ⟨hu, heq⟩, fun ⟨hu, heq⟩ => ⟨⟨hu, by rwa [heq]⟩, heq⟩⟩
          have hS_le : ks.sum ≤ (m + 1) - 2 := by
            rw [hG_sum ks hks]
            exact le_trans hS_le_m2 (Nat.sub_le_sub_right (Nat.le_succ m) 2)
          have hdisc := dyadic_shell_halving_tuple_uniform_discrepancy (m + 1) hm1_ge2 ks
            (hG_pos ks hks) hS_le
          have hc := hdisc.2.1
          rw [hG_len ks hks, hG_sum ks hks, Nat.succ_sub_succ_eq_sub] at hc
          rw [hsame, hc]
        have hcard_S : S_slice.card = G.card * W := by
          conv_lhs => rw [hpart_G]
          rw [Finset.card_biUnion hdisj_G]
          calc ∑ ks ∈ G, (S_slice.filter (fun u => syrHalvingTuple t u = ks)).card
              = ∑ _ks ∈ G, W := Finset.sum_congr rfl hcyl_eq
            _ = G.card * W := by rw [Finset.sum_const, smul_eq_mul]
        have hS_card_le : S_slice.card ≤ 2 ^ (m - 1) := by
          calc S_slice.card ≤ (oddDyadicShell (m + 1)).card := Finset.card_filter_le _ _
            _ = 2 ^ (m - 1) := by simpa [Nat.succ_sub_succ_eq_sub] using oddDyadicShell_card_local hm1_ge2
        have hW_mul : 2 ^ (m - 1) = 2 ^ S * W := by
          dsimp [W]
          rw [← pow_add, Nat.add_sub_cancel' hS_le_m1]
        have hW_pos : 0 < W := by positivity
        have hGW : G.card * W ≤ 2 ^ S * W := by rw [← hcard_S, ← hW_mul]; exact hS_card_le
        exact Nat.le_of_mul_le_mul_right hGW hW_pos
      have hWG_le : W * G.card ≤ 2 ^ (m - 1) := by
        have hW_mul : W * 2 ^ S = 2 ^ (m - 1) := by
          dsimp [W]
          rw [← pow_add, Nat.sub_add_cancel hS_le_m1]
        calc W * G.card ≤ W * 2 ^ S := Nat.mul_le_mul_left W hG_le_2S
          _ = 2 ^ (m - 1) := hW_mul
      have h2M_le : (2 * M - 1) * 3 ^ t ≤ 3 * (4 ^ t * 2 ^ B) := by
        have hdiv_le : M - 1 = (4 ^ t * 2 ^ B) / 3 ^ t := Nat.add_sub_cancel _ 1
        have hmul : (M - 1) * 3 ^ t ≤ 4 ^ t * 2 ^ B := by
          rw [hdiv_le]
          exact Nat.div_mul_le_self _ _
        have h2M_eq : 2 * M - 1 = 2 * (M - 1) + 1 := (fun n (hn : 1 ≤ n) => by omega) M hM_pos
        have h3t_le : 3 ^ t ≤ 4 ^ t * 2 ^ B := by
          calc 3 ^ t ≤ 4 ^ t := Nat.pow_le_pow_left (by decide) t
            _ = 4 ^ t * 1 := (mul_one _).symm
            _ ≤ 4 ^ t * 2 ^ B := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide))
        calc (2 * M - 1) * 3 ^ t = 2 * ((M - 1) * 3 ^ t) + 3 ^ t := by rw [h2M_eq]; ring
          _ ≤ 2 * (4 ^ t * 2 ^ B) + 4 ^ t * 2 ^ B := Nat.add_le_add (Nat.mul_le_mul_left 2 hmul) h3t_le
          _ = 3 * (4 ^ t * 2 ^ B) := by ring
      have h4t_le : 4 ^ t ≤ 2 ^ S * 2 ^ B := by
        have h4t : 4 ^ t = 2 ^ (2 * t) := by
          calc 4 ^ t = (2 ^ 2) ^ t := by norm_num
            _ = 2 ^ (2 * t) := by rw [← pow_mul]
        have h2t_le : 2 * t ≤ S + B := Nat.sub_le_iff_le_add.mp (Finset.mem_Icc.mp hS).1
        calc 4 ^ t = 2 ^ (2 * t) := h4t
          _ ≤ 2 ^ (S + B) := Nat.pow_le_pow_right (by decide) h2t_le
          _ = 2 ^ S * 2 ^ B := by rw [pow_add]
      have hcomb_nat : 2 ^ k_tgt * (W * (G.card * (2 * M - 1))) ≤ 6 * (2 ^ m) ^ 2 * 2 ^ (2 * B) := by
        have h3t2S_pos : 0 < 3 ^ t * 2 ^ S := by positivity
        have hstep1 : (3 ^ t * 2 ^ S) * (2 ^ k_tgt * (W * (G.card * (2 * M - 1)))) ≤
            (3 ^ t * 2 ^ S) * (6 * (2 ^ m) ^ 2 * 2 ^ (2 * B)) := by
          calc (3 ^ t * 2 ^ S) * (2 ^ k_tgt * (W * (G.card * (2 * M - 1))))
              = (2 ^ k_tgt * 2 ^ S) * (W * G.card) * ((2 * M - 1) * 3 ^ t) := by ring
            _ ≤ (3 ^ t * 2 ^ m) * 2 ^ (m - 1) * (3 * (4 ^ t * 2 ^ B)) := by
                refine Nat.mul_le_mul (Nat.mul_le_mul hk2S_le hWG_le) h2M_le
            _ ≤ (3 ^ t * 2 ^ m) * 2 ^ m * (3 * ((2 ^ S * 2 ^ B) * 2 ^ B)) := by
                have hm1 : 2 ^ (m - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (Nat.sub_le m 1)
                refine Nat.mul_le_mul (Nat.mul_le_mul_left _ hm1)
                  (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ h4t_le))
            _ = (3 ^ t * 2 ^ S) * (3 * ((2 ^ m) ^ 2 * 2 ^ (2 * B))) := by
                rw [two_mul, pow_add]; ring
            _ ≤ (3 ^ t * 2 ^ S) * (6 * (2 ^ m) ^ 2 * 2 ^ (2 * B)) := by
                rw [mul_assoc 6]
                exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide : 3 ≤ 6))
        exact Nat.le_of_mul_le_mul_left hstep1 h3t2S_pos
      have hsq_bd : ((E_slice S).card : ℝ) ^ 2 ≤
          7 * (2 ^ 18 : ℝ) * 6 * ((2 : ℝ) ^ m) ^ 2 * (2 : ℝ) ^ (2 * B) *
            (2 : ℝ) ^ (-(k_tgt : ℝ) / (2 ^ L : ℝ)) := by
        have hE_card : ((E_slice S).card : ℝ) ≤
            ((S_slice.filter (fun u => Nat.iterate syrOddStep t u ∈ Y_bad)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hE_sub
        have hsq1 : ((E_slice S).card : ℝ) ^ 2 ≤
            (Y_bad.card : ℝ) * ((W * (G.card * (2 * M - 1)) : ℕ) : ℝ) :=
          le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hE_card 2) hbridge
        have hcomb_R : (2 ^ k_tgt : ℝ) * ((W * (G.card * (2 * M - 1)) : ℕ) : ℝ) ≤
            6 * ((2 : ℝ) ^ m) ^ 2 * (2 : ℝ) ^ (2 * B) := by
          exact_mod_cast hcomb_nat
        calc ((E_slice S).card : ℝ) ^ 2
            ≤ (Y_bad.card : ℝ) * ((W * (G.card * (2 * M - 1)) : ℕ) : ℝ) := hsq1
          _ ≤ (7 * (2 ^ 18 : ℝ) * (2 ^ k_tgt : ℝ) * (2 : ℝ) ^ (-(k_tgt : ℝ) / (2 ^ L : ℝ))) *
                ((W * (G.card * (2 * M - 1)) : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hY_card (Nat.cast_nonneg _)
          _ = 7 * (2 ^ 18 : ℝ) * (2 : ℝ) ^ (-(k_tgt : ℝ) / (2 ^ L : ℝ)) *
                ((2 ^ k_tgt : ℝ) * ((W * (G.card * (2 * M - 1)) : ℕ) : ℝ)) := by ring
          _ ≤ 7 * (2 ^ 18 : ℝ) * (2 : ℝ) ^ (-(k_tgt : ℝ) / (2 ^ L : ℝ)) *
                (6 * ((2 : ℝ) ^ m) ^ 2 * (2 : ℝ) ^ (2 * B)) :=
              mul_le_mul_of_nonneg_left hcomb_R (by positivity)
          _ = 7 * (2 ^ 18 : ℝ) * 6 * ((2 : ℝ) ^ m) ^ 2 * (2 : ℝ) ^ (2 * B) *
                (2 : ℝ) ^ (-(k_tgt : ℝ) / (2 ^ L : ℝ)) := by ring
      have hexp_comb : ((2 * B : ℕ) : ℝ) - (k_tgt : ℝ) / (2 ^ L : ℝ) ≤
          3 - (m : ℝ) / ((2 ^ (L + 2) : ℕ) : ℝ) := by
        have hB_ub : (B : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ (L + 3) + 1 := by
          have ht_le : t ≤ m / 2 := by
            have hq22 : 22 * (m / 22) ≤ m := Nat.mul_div_le m 22
            have h2t_m : 2 * t ≤ m := by
              dsimp [t, q]
              rw [← mul_assoc]
              exact le_trans (Nat.mul_le_mul_right (m / 22) (by decide : 2 * 10 ≤ 22)) hq22
            exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by rw [mul_comm]; exact h2t_m)
          have ht_div : t / m_drift ≤ m / (2 * m_drift) := by
            calc t / m_drift ≤ (m / 2) / m_drift := Nat.div_le_div_right ht_le
              _ = m / (2 * m_drift) := Nat.div_div_eq_div_mul m 2 m_drift
          have h2m_drift : 2 * m_drift = 2 ^ (L + 3) := by
            dsimp [m_drift]; rw [← pow_succ']
          have hdiv_R : ((t / m_drift : ℕ) : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ (L + 3) := by
            have h1 : ((t / m_drift : ℕ) : ℝ) ≤ ((m / (2 * m_drift) : ℕ) : ℝ) := by exact_mod_cast ht_div
            have h2 : ((m / (2 * m_drift) : ℕ) : ℝ) * ((2 * m_drift : ℕ) : ℝ) ≤ (m : ℝ) := by
              exact_mod_cast Nat.div_mul_le_self m (2 * m_drift)
            have h3 : ((m / (2 * m_drift) : ℕ) : ℝ) ≤ (m : ℝ) / ((2 * m_drift : ℕ) : ℝ) :=
              (le_div_iff₀ (by positivity)).mpr h2
            have h13 : ((t / m_drift : ℕ) : ℝ) ≤ (m : ℝ) / ((2 * m_drift : ℕ) : ℝ) := h1.trans h3
            rwa [h2m_drift, Nat.cast_pow, Nat.cast_ofNat] at h13
          dsimp [B]; push_cast; linarith
        have hk_lb : (m : ℝ) / 2 - 1 ≤ (k_tgt : ℝ) := by
          have hmod : m % 2 < 2 := Nat.mod_lt m (by decide)
          have hnat : m ≤ 2 * (m / 2) + 1 := by
            have hdiv := Nat.div_add_mod m 2
            exact le_trans (le_of_eq hdiv.symm) (Nat.add_le_add_left (Nat.lt_succ_iff.mp hmod) _)
          have hR : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
          have hkr : ((m / 2 : ℕ) : ℝ) ≤ (k_tgt : ℝ) := by exact_mod_cast hk_tgt_ge
          linarith
        have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
        have h1L : 1 / (2 : ℝ) ^ L ≤ 1 := by
          rw [div_le_one h2L_pos]
          exact_mod_cast Nat.one_le_pow L 2 (by decide)
        have hB2 : (2 : ℝ) * (B : ℝ) ≤ (m : ℝ) / (4 * (2 : ℝ) ^ L) + 2 := by
          have h8 : (2 : ℝ) ^ (L + 3) = 8 * (2 : ℝ) ^ L := by rw [pow_add]; norm_num; ring
          rw [h8] at hB_ub
          calc (2 : ℝ) * (B : ℝ) ≤ 2 * ((m : ℝ) / (8 * (2 : ℝ) ^ L) + 1) := by linarith
            _ = (m : ℝ) / (4 * (2 : ℝ) ^ L) + 2 := by ring
        have hk2 : (m : ℝ) / (2 * (2 : ℝ) ^ L) - 1 ≤ (k_tgt : ℝ) / (2 : ℝ) ^ L := by
          have hdiv := div_le_div_of_nonneg_right hk_lb h2L_pos.le
          have h1 : ((m : ℝ) / 2 - 1) / (2 : ℝ) ^ L = (m : ℝ) / (2 * (2 : ℝ) ^ L) - 1 / (2 : ℝ) ^ L := by ring
          rw [h1] at hdiv
          linarith
        have h4 : ((2 ^ (L + 2) : ℕ) : ℝ) = 4 * (2 : ℝ) ^ L := by
          rw [pow_add]; push_cast; ring
        rw [h4]
        have hm_half : (m : ℝ) / (4 * (2 : ℝ) ^ L) = (m : ℝ) / (2 * (2 : ℝ) ^ L) - (m : ℝ) / (4 * (2 : ℝ) ^ L) := by ring
        push_cast
        linarith
      have hpow_comb : (2 : ℝ) ^ (2 * B) * (2 : ℝ) ^ (-(k_tgt : ℝ) / (2 ^ L : ℝ)) ≤
          (2 : ℝ) ^ 3 * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 2) : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) (2 * B), ← Real.rpow_add (by norm_num),
          neg_div, ← sub_eq_add_neg]
        have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_comb
        have hrhs : (2 : ℝ) ^ (3 - (m : ℝ) / ((2 ^ (L + 2) : ℕ) : ℝ)) =
            (2 : ℝ) ^ 3 * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 2) : ℕ) : ℝ)) := by
          rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_ofNat, ← neg_div]
        exact hle.trans_eq hrhs
      have htarget_nn : 0 ≤ (2 ^ 14 : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) :=
        mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) m))
          (Real.rpow_pos_of_pos (by norm_num) _).le
      have hsq_le_target : ((E_slice S).card : ℝ) ^ 2 ≤
          ((2 ^ 14 : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ))) ^ 2 := by
        have hnum_le : 7 * (2 ^ 18 : ℝ) * 6 * (2 : ℝ) ^ 3 ≤ (2 ^ 14 : ℝ) ^ 2 := by norm_num
        have h2pow_sq : ((2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ))) ^ 2 =
            (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 2) : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num), pow_succ']
          congr 1; push_cast; ring
        have hsq_rhs_nn : 0 ≤ ((2 : ℝ) ^ m) ^ 2 * ((2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ))) ^ 2 :=
          mul_nonneg (sq_nonneg _) (sq_nonneg _)
        calc ((E_slice S).card : ℝ) ^ 2
            ≤ (7 * (2 ^ 18 : ℝ) * 6) * ((2 : ℝ) ^ m) ^ 2 *
                ((2 : ℝ) ^ (2 * B) * (2 : ℝ) ^ (-(k_tgt : ℝ) / (2 ^ L : ℝ))) := by
              refine hsq_bd.trans_eq ?_
              ring
          _ ≤ (7 * (2 ^ 18 : ℝ) * 6) * ((2 : ℝ) ^ m) ^ 2 *
                ((2 : ℝ) ^ 3 * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 2) : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left hpow_comb (by positivity)
          _ = (7 * (2 ^ 18 : ℝ) * 6 * (2 : ℝ) ^ 3) *
                (((2 : ℝ) ^ m) ^ 2 * ((2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ))) ^ 2) := by
              rw [h2pow_sq]; ring
          _ ≤ (2 ^ 14 : ℝ) ^ 2 *
                (((2 : ℝ) ^ m) ^ 2 * ((2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ))) ^ 2) :=
              mul_le_mul_of_nonneg_right hnum_le hsq_rhs_nn
          _ = ((2 ^ 14 : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ))) ^ 2 := by ring
      exact (abs_le_of_sq_le_sq' hsq_le_target htarget_nn).2
    have htail_bd : (E_tail.card : ℝ) ≤
        2 * (m : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (2 * L + 9) : ℕ) : ℝ)) := by
      have hch := oddDyadicShell_syrHalvingTuple_symmetric_chernoff_tail m t m_drift
        (le_trans (by decide : 1 ≤ 220) hm_220)
        (le_trans (by decide : 2 ≤ 16) hmd_ge16)
        (le_trans hwin.1 (Nat.sub_le_sub_left (by decide : 1 ≤ 2) m))
      have hshell_le : ((oddDyadicShell (m + 1)).card : ℝ) ≤ (2 : ℝ) ^ m := by
        have h1 : (oddDyadicShell (m + 1)).card ≤ 2 ^ m := by
          rw [oddDyadicShell_card_local hm1_ge2, Nat.succ_sub_succ_eq_sub]
          exact Nat.pow_le_pow_right (by decide) (Nat.sub_le m 1)
        exact_mod_cast h1
      have ht2_le : ((t + 2 : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast ((fun m' (_ : 220 ≤ m') => show 10 * (m' / 22) + 2 ≤ m' by omega) m hm_220)
      have hs_ge : m / 2 ^ (2 * L + 9) ≤ B / (8 * m_drift) := by
        have h8m : 8 * m_drift = 2 ^ (L + 5) := by
          dsimp [m_drift]
          calc 8 * 2 ^ (L + 2) = 2 ^ 3 * 2 ^ (L + 2) := by norm_num
            _ = 2 ^ (3 + (L + 2)) := (pow_add 2 3 (L + 2)).symm
            _ = 2 ^ (L + 5) := by congr 1; omega
        have h2B_mul : 2 ^ (2 * L + 9) = 2 ^ (L + 4) * 2 ^ (L + 5) := by
          rw [← pow_add]; congr 1; exact (fun x => by omega) L
        have ht_lb : m / 3 ≤ t :=
          (fun m' (_ : 220 ≤ m') => show m' / 3 ≤ 10 * (m' / 22) by omega) m hm_220
        have hB_lb : m / 2 ^ (L + 4) ≤ B := by
          have h3_le : 3 * m_drift ≤ 2 ^ (L + 4) := by
            have h4_eq : 2 ^ (L + 4) = 4 * 2 ^ (L + 2) := by
              rw [show L + 4 = 2 + (L + 2) by omega, pow_add]; norm_num
            dsimp [m_drift]
            rw [h4_eq]
            exact Nat.mul_le_mul_right _ (by decide : 3 ≤ 4)
          calc m / 2 ^ (L + 4) ≤ m / (3 * m_drift) := Nat.div_le_div_left h3_le (by positivity)
            _ = (m / 3) / m_drift := (Nat.div_div_eq_div_mul m 3 m_drift).symm
            _ ≤ t / m_drift := Nat.div_le_div_right ht_lb
            _ ≤ B := Nat.le_succ _
        rw [h8m, h2B_mul, ← Nat.div_div_eq_div_mul]
        exact Nat.div_le_div_right hB_lb
      have hinv_pow : (1 : ℝ) / (2 : ℝ) ^ (B / (8 * m_drift)) ≤
          2 * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (2 * L + 9) : ℕ) : ℝ)) := by
        have hm_exp : (m : ℝ) / ((2 ^ (2 * L + 9) : ℕ) : ℝ) - 1 ≤ ((m / 2 ^ (2 * L + 9) : ℕ) : ℝ) := by
          have hdiv := Nat.div_add_mod m (2 ^ (2 * L + 9))
          have hmod := Nat.mod_lt m (by positivity : 0 < 2 ^ (2 * L + 9))
          rw [mul_comm] at hdiv
          have h1 : m ≤ (m / 2 ^ (2 * L + 9)) * 2 ^ (2 * L + 9) + 2 ^ (2 * L + 9) :=
            le_trans (le_of_eq hdiv.symm) (Nat.add_le_add_left hmod.le _)
          have h1R : (m : ℝ) ≤ ((m / 2 ^ (2 * L + 9) : ℕ) : ℝ) * ((2 ^ (2 * L + 9) : ℕ) : ℝ) +
              ((2 ^ (2 * L + 9) : ℕ) : ℝ) := by exact_mod_cast h1
          rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
          linarith
        have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hm_exp
        have h2' : (2 : ℝ) ^ ((m : ℝ) / ((2 ^ (2 * L + 9) : ℕ) : ℝ)) / 2 ≤
            (2 : ℝ) ^ (m / 2 ^ (2 * L + 9)) := by
          rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_natCast] at h2
          exact h2
        have h3 : (2 : ℝ) ^ (m / 2 ^ (2 * L + 9)) ≤ (2 : ℝ) ^ (B / (8 * m_drift)) := by
          exact_mod_cast Nat.pow_le_pow_right (by decide) hs_ge
        have hinv := one_div_le_one_div_of_le (by positivity) (h2'.trans h3)
        have hneg : (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (2 * L + 9) : ℕ) : ℝ)) =
            1 / (2 : ℝ) ^ ((m : ℝ) / ((2 ^ (2 * L + 9) : ℕ) : ℝ)) := by
          rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]
        calc (1 : ℝ) / (2 : ℝ) ^ (B / (8 * m_drift))
            ≤ 1 / ((2 : ℝ) ^ ((m : ℝ) / ((2 ^ (2 * L + 9) : ℕ) : ℝ)) / 2) := hinv
          _ = 2 * (1 / (2 : ℝ) ^ ((m : ℝ) / ((2 ^ (2 * L + 9) : ℕ) : ℝ))) := by ring
          _ = 2 * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (2 * L + 9) : ℕ) : ℝ)) := by rw [hneg]
      calc (E_tail.card : ℝ)
          ≤ ((oddDyadicShell (m + 1)).card : ℝ) * (((t + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (B / (8 * m_drift))) := by
            convert hch
        _ ≤ (2 : ℝ) ^ m * ((m : ℝ) * (2 * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (2 * L + 9) : ℕ) : ℝ)))) := by
            refine mul_le_mul hshell_le ?_ (by positivity) (by positivity)
            rw [div_eq_mul_one_div]
            exact mul_le_mul ht2_le hinv_pow (by positivity) (by positivity)
        _ = 2 * (m : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (2 * L + 9) : ℕ) : ℝ)) := by ring
    have hcard_comb : (E_odd.card : ℝ) ≤
        (2 ^ 15 : ℝ) * (m : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (2 * L + 9) : ℕ) : ℝ)) := by
      have hbi : ((Finset.Icc (2 * t - B) (2 * t + B)).biUnion E_slice).card ≤
          ∑ S ∈ Finset.Icc (2 * t - B) (2 * t + B), (E_slice S).card := Finset.card_biUnion_le
      have htot_nat : E_odd.card ≤ E_tail.card +
          ∑ S ∈ Finset.Icc (2 * t - B) (2 * t + B), (E_slice S).card :=
        le_trans (Finset.card_le_card hpart) (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left hbi _))
      have htot_R : (E_odd.card : ℝ) ≤ (E_tail.card : ℝ) +
          ∑ S ∈ Finset.Icc (2 * t - B) (2 * t + B), ((E_slice S).card : ℝ) := by exact_mod_cast htot_nat
      have hIcc_le : ((Finset.Icc (2 * t - B) (2 * t + B)).card : ℝ) ≤ (m : ℝ) := by
        have h1 : (Finset.Icc (2 * t - B) (2 * t + B)).card ≤ 2 * B + 1 := by
          rw [Nat.card_Icc]
          exact (fun a b => show a + b + 1 - (a - b) ≤ 2 * b + 1 by omega) (2 * t) B
        have hB_q1 : B ≤ q + 1 := by
          have h1' : t / m_drift ≤ t / 16 := Nat.div_le_div_left hmd_ge16 (by decide)
          have h2' : (10 * q) / 16 ≤ q := (fun q' => show (10 * q') / 16 ≤ q' by omega) q
          dsimp [B]
          exact Nat.succ_le_succ (le_trans h1' (by simpa [t] using h2'))
        have h2 : 2 * B + 1 ≤ m := icc_card_le_m m B hm_220 hB_q1
        exact_mod_cast h1.trans h2
      have hslice_exp : ∀ S ∈ Finset.Icc (2 * t - B) (2 * t + B),
          ((E_slice S).card : ℝ) ≤
            (2 ^ 14 : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (2 * L + 9) : ℕ) : ℝ)) := by
        intro S hS
        have h1 := hslice_bd S hS
        have hpow := rpow_neg_div_nat_pow_le ((fun x => show x + 3 ≤ 2 * x + 9 by omega) L) m
        exact h1.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
      have hsum_slice : ∑ S ∈ Finset.Icc (2 * t - B) (2 * t + B), ((E_slice S).card : ℝ) ≤
          (2 ^ 14 : ℝ) * (m : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (2 * L + 9) : ℕ) : ℝ)) := by
        calc ∑ S ∈ Finset.Icc (2 * t - B) (2 * t + B), ((E_slice S).card : ℝ)
            ≤ ∑ _S ∈ Finset.Icc (2 * t - B) (2 * t + B),
                (2 ^ 14 : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (2 * L + 9) : ℕ) : ℝ)) :=
              Finset.sum_le_sum hslice_exp
          _ = ((Finset.Icc (2 * t - B) (2 * t + B)).card : ℝ) *
                ((2 ^ 14 : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (2 * L + 9) : ℕ) : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (m : ℝ) * ((2 ^ 14 : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (2 * L + 9) : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right hIcc_le (by positivity)
          _ = (2 ^ 14 : ℝ) * (m : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (2 * L + 9) : ℕ) : ℝ)) := by ring
      linarith [htot_R, htail_bd, hsum_slice]
    have hcomb_rpow := m_le_rpow_two_pow L m hL16 hm_ge
    calc (E_odd.card : ℝ)
        ≤ (2 ^ 15 : ℝ) * (2 : ℝ) ^ m * ((m : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (2 * L + 9) : ℕ) : ℝ))) := by
          refine hcard_comb.trans_eq ?_
          ring
      _ ≤ (2 ^ 15 : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(1 / (2 ^ (3 * L) : ℕ) : ℝ) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hcomb_rpow (by positivity)
      _ ≤ (2 ^ 16 : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(1 / (2 ^ (3 * L) : ℕ) : ℝ) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num : (2 ^ 15 : ℝ) ≤ (2 ^ 16 : ℝ)) (by positivity))
            (by positivity)

/-- **Principal Declaration 3 (`multileg_relay_dyadic_shell_exponential_hierarchy`):**
By chaining `pre_exhaustion_slice_coalescence_contraction_bridge`, rational Bernoulli-Chernoff
concentration, and `even_to_odd_dyadic_shell_power_lift` across `r` relay legs, establishes for all
`r K : ℕ`:
`dyadicShellDensity (collatzExceptionalSet (fun n => (n : ℝ) ^ ((9 / 10 : ℝ) ^ (r + 1)))) K ≤ (2 ^ 18 : ℝ) * (2 : ℝ) ^ (-(K : ℝ) / (2 ^ (4 ^ (r + 2)) : ℝ))`. -/
theorem multileg_relay_dyadic_shell_exponential_hierarchy :
    ∀ (r K : ℕ),
      dyadicShellDensity
          (collatzExceptionalSet (fun n => (n : ℝ) ^ ((9 / 10 : ℝ) ^ (r + 1)))) K ≤
        (2 ^ 18 : ℝ) * (2 : ℝ) ^ (-(K : ℝ) / (2 ^ (4 ^ (r + 2)) : ℝ)) := by
  intro r
  induction r with
  | zero =>
    intro K
    have hlift := even_to_odd_dyadic_shell_power_lift (9 / 10 : ℝ) (1 / (2 ^ 14 : ℕ) : ℝ)
      (2 ^ 16 : ℝ) (by norm_num) (by norm_num) (by positivity) (by norm_num) (by positivity)
      odd_base_case_decay K
    have hC : 4 * (2 ^ 16 : ℝ) = (2 ^ 18 : ℝ) := by norm_num
    have hδ_le : (1 : ℝ) / ((2 ^ 16 : ℕ) : ℝ) ≤ (9 / 10 : ℝ) * (1 / (2 ^ 14 : ℕ) : ℝ) := by norm_num
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show -((9 / 10 : ℝ) * (1 / (2 ^ 14 : ℕ) : ℝ)) * (K : ℝ) ≤ -(K : ℝ) / (2 ^ (4 ^ (0 + 2)) : ℝ) by
        have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        have h4 : (2 ^ (4 ^ (0 + 2)) : ℝ) = ((2 ^ 16 : ℕ) : ℝ) := by norm_num
        rw [h4]
        have hmul := mul_le_mul_of_nonneg_right hδ_le hK_nn
        have hrew : (K : ℝ) / ((2 ^ 16 : ℕ) : ℝ) = ((1 : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) * (K : ℝ) := by ring
        have hlhs : -((9 / 10 : ℝ) * (1 / (2 ^ 14 : ℕ) : ℝ)) * (K : ℝ) =
            -(((9 / 10 : ℝ) * (1 / (2 ^ 14 : ℕ) : ℝ)) * (K : ℝ)) := by ring
        rw [hlhs, neg_div]
        exact neg_le_neg (hrew.trans_le hmul))
    calc dyadicShellDensity (collatzExceptionalSet (fun n => (n : ℝ) ^ ((9 / 10 : ℝ) ^ 1))) K
        = dyadicShellDensity (collatzExceptionalSet (fun n => (n : ℝ) ^ (9 / 10 : ℝ))) K := by
          rw [pow_one]
      _ ≤ 4 * (2 ^ 16 : ℝ) * (2 : ℝ) ^ (-((9 / 10 : ℝ) * (1 / (2 ^ 14 : ℕ) : ℝ)) * (K : ℝ)) := hlift
      _ ≤ (2 ^ 18 : ℝ) * (2 : ℝ) ^ (-(K : ℝ) / (2 ^ (4 ^ (0 + 2)) : ℝ)) := by
          rw [hC]; exact mul_le_mul_of_nonneg_left hpow (by positivity)
  | succ r ih =>
    intro K
    let L := 4 ^ (r + 2)
    have hodd := odd_inductive_step_decay r ih
    have hθ_pos : (0 : ℝ) < (9 / 10 : ℝ) ^ (r + 2) := by positivity
    have hθ_lt : (9 / 10 : ℝ) ^ (r + 2) < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hδ_pos : (0 : ℝ) < (1 / (2 ^ (3 * L) : ℕ) : ℝ) := by positivity
    have hδ_le : (1 / (2 ^ (3 * L) : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.one_le_pow (3 * L) 2 (by decide)
    have hlift := even_to_odd_dyadic_shell_power_lift ((9 / 10 : ℝ) ^ (r + 2))
      (1 / (2 ^ (3 * L) : ℕ) : ℝ) (2 ^ 16 : ℝ) hθ_pos hθ_lt hδ_pos hδ_le (by positivity) hodd K
    have hC : 4 * (2 ^ 16 : ℝ) = (2 ^ 18 : ℝ) := by norm_num
    have h910_ge : (1 / 2 : ℝ) ^ (r + 2) ≤ (9 / 10 : ℝ) ^ (r + 2) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) (r + 2)
    have hrL : 3 * L + (r + 2) ≤ 4 * L := by
      have hr2_le : r + 2 ≤ 4 ^ (r + 2) := by
        clear hodd hlift h910_ge hδ_le hδ_pos hθ_lt hθ_pos ih
        induction r with
        | zero => decide
        | succ r ihr =>
          rw [show r + 1 + 2 = (r + 2) + 1 by omega, pow_succ]
          omega
      dsimp [L] at hr2_le ⊢
      omega
    have h2pow_cmp : (2 ^ (3 * L + (r + 2)) : ℝ) ≤ (2 ^ (4 ^ (r + 3)) : ℝ) := by
      have h4L : 4 * L = 4 ^ (r + 3) := by dsimp [L]; rw [show r + 3 = (r + 2) + 1 by omega, pow_succ]; ring
      rw [← h4L]
      exact_mod_cast Nat.pow_le_pow_right (by decide) hrL
    have hδ_cmp : (1 : ℝ) / (2 ^ (4 ^ (r + 3)) : ℝ) ≤
        (9 / 10 : ℝ) ^ (r + 2) * (1 / (2 ^ (3 * L) : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) / (2 ^ (4 ^ (r + 3)) : ℝ) ≤ (1 : ℝ) / (2 ^ (3 * L + (r + 2)) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) h2pow_cmp
      have h2 : (1 : ℝ) / (2 ^ (3 * L + (r + 2)) : ℝ) =
          (1 / 2 : ℝ) ^ (r + 2) * (1 / (2 ^ (3 * L) : ℕ) : ℝ) := by
        rw [pow_add, one_div_pow]
        push_cast; ring
      have h3 : (1 / 2 : ℝ) ^ (r + 2) * (1 / (2 ^ (3 * L) : ℕ) : ℝ) ≤
          (9 / 10 : ℝ) ^ (r + 2) * (1 / (2 ^ (3 * L) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right h910_ge (by positivity)
      exact h1.trans (h2.trans_le h3)
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show -((9 / 10 : ℝ) ^ (r + 2) * (1 / (2 ^ (3 * L) : ℕ) : ℝ)) * (K : ℝ) ≤
          -(K : ℝ) / (2 ^ (4 ^ (r + 3)) : ℝ) by
        have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        have hmul := mul_le_mul_of_nonneg_right hδ_cmp hK_nn
        have hrew : (K : ℝ) / (2 ^ (4 ^ (r + 3)) : ℝ) = ((1 : ℝ) / (2 ^ (4 ^ (r + 3)) : ℝ)) * (K : ℝ) := by ring
        have hlhs : -((9 / 10 : ℝ) ^ (r + 2) * (1 / (2 ^ (3 * L) : ℕ) : ℝ)) * (K : ℝ) =
            -(((9 / 10 : ℝ) ^ (r + 2) * (1 / (2 ^ (3 * L) : ℕ) : ℝ)) * (K : ℝ)) := by ring
        rw [hlhs, neg_div]
        exact neg_le_neg (hrew.trans_le hmul))
    calc dyadicShellDensity (collatzExceptionalSet (fun n => (n : ℝ) ^ ((9 / 10 : ℝ) ^ (r + 1 + 1)))) K
        ≤ 4 * (2 ^ 16 : ℝ) * (2 : ℝ) ^ (-((9 / 10 : ℝ) ^ (r + 2) * (1 / (2 ^ (3 * L) : ℕ) : ℝ)) * (K : ℝ)) :=
          hlift
      _ ≤ (2 ^ 18 : ℝ) * (2 : ℝ) ^ (-(K : ℝ) / (2 ^ (4 ^ (r + 3)) : ℝ)) := by
          rw [hC]; exact mul_le_mul_of_nonneg_left hpow (by positivity)

end PostTaoBridge.SubpolynomialNaturalDensityRelay

/- APAF Bioinformatics | MultiLegRelayExponentialHierarchy.lean | Approved | 2026-12-06 -/
