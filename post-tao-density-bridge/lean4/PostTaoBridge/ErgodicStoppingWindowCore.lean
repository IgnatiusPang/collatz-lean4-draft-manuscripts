/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.SuffixMomentAndPointwiseFiber
import PostTaoBridge.FixedFloorCheckpointHierarchy
import PostTaoBridge.LinearStoppingTimeQuasiPolylog

/-!
# Campaign 13 Track 13B Core: Parameterised Checkpoint Window & Ergodic Step Budget

Generalises the fixed-tolerance (`M = 16`) windowing of `WindowedSuffixCheckpoint` and
`FixedFloorCheckpointHierarchy` to arbitrary Chernoff drift parameter `M ≥ 16`, proving:
1. `parameterised_checkpoint_window_and_ergodic_step_budget`: for every `ε > 0`, choosing explicit
   `M ≥ 16` and `m_min ≥ 4096 * M^2`, the `(m, s, S_val)` checkpoint window satisfies the exact
   telescoping step budget `S_val + (γ_short + ε) * (k_tgt + d) ≤ (γ_short + ε) * m` with
   `γ_short = 2 / (2 - log 3 / log 2)` (`≈ 4.81884`) and exponential failure tail `2 ^ (-m / (128 * M^2))`.
2. `odd_ergodic_stopping_hierarchy`: `r`-level odd-shell exceptional set bound for arbitrary step
   budget `t ≤ ⌊α * m⌋` whenever the checkpoint step budget holds above `m_min`.
-/

namespace PostTaoBridge.ErgodicStoppingWindowCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.SuffixMomentAndPointwiseFiber
open PostTaoBridge.WindowedSuffixCheckpoint
open PostTaoBridge.FixedFloorCheckpointHierarchy
open PostTaoBridge.LinearStoppingTimeQuasiPolylog

/-! ## 1. Ergodic Stopping-Time Constant `γ_short = 2 / (2 - log₂ 3)` -/

noncomputable def ergodicGamma : ℝ :=
  2 / (2 - Real.log 3 / Real.log 2)

lemma erg_log2_3_bounds :
    (3 : ℝ) / 2 < Real.log 3 / Real.log 2 ∧ Real.log 3 / Real.log 2 < 8 / 5 := by
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 3 * Real.log 2 < 2 * Real.log 3 := by
    simpa [Real.log_pow] using Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ 3 < 3 ^ 2)
  have h2 : 5 * Real.log 3 < 8 * Real.log 2 := by
    simpa [Real.log_pow] using Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ 5 < 2 ^ 8)
  exact ⟨(lt_div_iff₀ hl2).mpr (by linarith), (div_lt_iff₀ hl2).mpr (by linarith)⟩

lemma erg_gamma_bounds :
    4 < ergodicGamma ∧ ergodicGamma < 5 ∧
    (2 : ℝ) / 5 < 2 - Real.log 3 / Real.log 2 ∧ 2 - Real.log 3 / Real.log 2 < 1 / 2 := by
  obtain ⟨hlo, hhi⟩ := erg_log2_3_bounds
  have hg_lo : (2 : ℝ) / 5 < 2 - Real.log 3 / Real.log 2 := by linarith
  have hg_hi : 2 - Real.log 3 / Real.log 2 < 1 / 2 := by linarith
  have hpos : (0 : ℝ) < 2 - Real.log 3 / Real.log 2 := by linarith
  refine ⟨?_, ?_, hg_lo, hg_hi⟩
  · unfold ergodicGamma; rw [lt_div_iff₀ hpos]; linarith
  · unfold ergodicGamma; rw [div_lt_iff₀ hpos]; linarith

/-! ## 2. Parameterised Bad-Window Event & Exponential Tail -/

noncomputable def ergodicWinBad (M m : ℕ) : Finset ℕ :=
  let t := 10 * (m / 22); let t₀ := t - 8 * (m / 512)
  (oddDyadicShell (m + 1)).filter (fun u => ¬ (
    (∀ s ∈ Finset.Icc t₀ t,
      2 * s - (s / M + 1) ≤ (syrHalvingTuple s u).sum ∧
      (syrHalvingTuple s u).sum ≤ 2 * s + (s / M + 1)) ∧
    (∃ s ∈ Finset.Icc t₀ t,
      syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum)))

lemma mem_ergodicWinBad_iff {M m u : ℕ} :
    u ∈ ergodicWinBad M m ↔ u ∈ oddDyadicShell (m + 1) ∧
      ¬ ((∀ s ∈ Finset.Icc (10 * (m / 22) - 8 * (m / 512)) (10 * (m / 22)),
          2 * s - (s / M + 1) ≤ (syrHalvingTuple s u).sum ∧
          (syrHalvingTuple s u).sum ≤ 2 * s + (s / M + 1)) ∧
        (∃ s ∈ Finset.Icc (10 * (m / 22) - 8 * (m / 512)) (10 * (m / 22)),
          syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum)) := by
  unfold ergodicWinBad; simp [Finset.mem_filter]

private lemma erg_rpow_neg_div_le (m D e : ℕ) (hD : 0 < D) (he : m / D ≤ e) :
    (1 : ℝ) / (2 : ℝ) ^ e ≤ 2 * (2 : ℝ) ^ (-(m : ℝ) / (D : ℝ)) := by
  have he_ge : (m : ℝ) / (D : ℝ) - 1 ≤ (e : ℝ) := by
    have hdm := Nat.div_add_mod m D
    have hmod := Nat.mod_lt m hD
    have hmul : D * (m / D) ≤ D * e := Nat.mul_le_mul_left D he
    have hnat' : m ≤ e * D + D := by nlinarith
    have hR : (m : ℝ) ≤ (e : ℝ) * (D : ℝ) + (D : ℝ) := by exact_mod_cast hnat'
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity : (0 : ℝ) < (D : ℝ))]; linarith
  have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) he_ge
  rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_natCast] at h2
  have hinv := one_div_le_one_div_of_le (by positivity) h2
  have hrneg : (2 : ℝ) ^ (-(m : ℝ) / (D : ℝ)) = 1 / (2 : ℝ) ^ ((m : ℝ) / (D : ℝ)) := by
    rw [neg_div, Real.rpow_neg (by norm_num), one_div]
  rw [hrneg]
  calc (1 : ℝ) / (2 : ℝ) ^ e ≤ 1 / ((2 : ℝ) ^ ((m : ℝ) / (D : ℝ)) / 2) := hinv
    _ = 2 * (1 / (2 : ℝ) ^ ((m : ℝ) / (D : ℝ))) := by ring

private lemma erg_chernoff_exp_le (m M s : ℕ) (hM : 16 ≤ M) (hs : m / 3 ≤ s) :
    m / (128 * M ^ 2) ≤ (s / M + 1) / (8 * M) := by
  have hM24 : 0 < 24 * M ^ 2 := by positivity
  have hdm := Nat.div_mul_le_self m (24 * M ^ 2)
  have h1 : ((m / (24 * M ^ 2)) * (8 * M ^ 2)) * 3 ≤ m := by
    calc ((m / (24 * M ^ 2)) * (8 * M ^ 2)) * 3 = (m / (24 * M ^ 2)) * (24 * M ^ 2) := by ring
      _ ≤ m := hdm
  have h2 : (m / (24 * M ^ 2)) * (8 * M ^ 2) ≤ s :=
    le_trans ((Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr h1) hs
  have h3 : (m / (24 * M ^ 2)) * (M * (8 * M)) ≤ s := by
    calc (m / (24 * M ^ 2)) * (M * (8 * M)) = (m / (24 * M ^ 2)) * (8 * M ^ 2) := by ring
      _ ≤ s := h2
  have h4 : m / (24 * M ^ 2) ≤ (s / M) / (8 * M) := by
    rw [Nat.div_div_eq_div_mul]; exact (Nat.le_div_iff_mul_le (by positivity : 0 < M * (8 * M))).mpr h3
  have h5 : m / (128 * M ^ 2) ≤ m / (24 * M ^ 2) :=
    Nat.div_le_div_left (by nlinarith) hM24
  exact le_trans (le_trans h5 h4) (Nat.div_le_div_right (Nat.le_succ _))

lemma ergodicWinBad_card_bound (M m : ℕ) (hM : 16 ≤ M) (hm : 4096 * M ^ 2 ≤ m) :
    ((ergodicWinBad M m).card : ℝ) ≤
      ((2 * m ^ 2 + 40 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ)) := by
  let q := m / 22; let t := 10 * q; let w := m / 512; let W := 8 * w; let t₀ := t - W
  let S := oddDyadicShell (m + 1)
  have hM2 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hm_ge : 4096 ≤ m := by nlinarith
  have hm_1 : 1 ≤ m := by omega
  have hw2 : 2 ≤ w := by dsimp [w]; omega
  have htw : t₀ + W = t := by dsimp [t₀, t, W, w, q]; omega
  have hs_lo_all : ∀ s ∈ Finset.Icc t₀ t, m / 3 ≤ s := by
    intro s hs; rw [Finset.mem_Icc] at hs; dsimp [t₀, t, W, w, q] at hs; omega
  let E_init := S.filter (fun u =>
    (syrHalvingTuple t₀ u).sum ≤ m - 1 ∧
    2 ^ ((syrHalvingTuple t₀ u).sum + 2 * w) ≤ syracuseTupleC (syrHalvingTuple t₀ u))
  let E_drop := S.filter (fun u =>
    (syrHalvingTuple t u).sum ≤ m - 1 ∧ ((syrHalvingTuple t u).drop t₀).sum + 4 < 15 * w)
  let E_sum : ℕ → Finset ℕ := fun s => S.filter (fun u => ¬ (
    2 * s - (s / M + 1) ≤ (syrHalvingTuple s u).sum ∧
    (syrHalvingTuple s u).sum ≤ 2 * s + (s / M + 1)))
  have hpart : ergodicWinBad M m ⊆ ((Finset.Icc t₀ t).biUnion E_sum) ∪ E_init ∪ E_drop := by
    intro u hu; rw [mem_ergodicWinBad_iff] at hu; rcases hu with ⟨hu_S, hu_not⟩
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hsum_all : ∀ s ∈ Finset.Icc t₀ t,
        2 * s - (s / M + 1) ≤ (syrHalvingTuple s u).sum ∧
        (syrHalvingTuple s u).sum ≤ 2 * s + (s / M + 1)
    · have ht0_in : t₀ ∈ Finset.Icc t₀ t := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have ht_in : t ∈ Finset.Icc t₀ t := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have ht_divM : t / M ≤ t / 16 := Nat.div_le_div_left hM (by decide)
      have ht0_divM : t₀ / M ≤ t₀ / 16 := Nat.div_le_div_left hM (by decide)
      have ht_sum : (syrHalvingTuple t u).sum ≤ m - 1 := by
        have h1 := (hsum_all t ht_in).2; dsimp [t, q] at h1 ht_divM ⊢; omega
      have ht0_sum : (syrHalvingTuple t₀ u).sum ≤ m - 1 := by
        have h1 := (hsum_all t₀ ht0_in).2; dsimp [t₀, t, W, w, q] at h1 ht0_divM ⊢; omega
      by_cases hinit : 2 ^ ((syrHalvingTuple t₀ u).sum + 2 * w) ≤ syracuseTupleC (syrHalvingTuple t₀ u)
      · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hu_S, ht0_sum, hinit⟩))
      · right
        have hmiss : ∀ s ∈ Finset.Icc t₀ (t₀ + 8 * w),
            16 * 2 ^ ((syrHalvingTuple t u).take s).sum ≤ syracuseTupleC ((syrHalvingTuple t u).take s) := by
          intro s hs; rw [show t₀ + 8 * w = t from htw] at hs
          have hs_le : s ≤ t := (Finset.mem_Icc.mp hs).2
          rw [syrHalvingTuple_take t s u hs_le]
          by_contra hlt; apply hu_not; exact ⟨hsum_all, s, hs, Nat.not_le.mp hlt⟩
        have hinit' : syracuseTupleC ((syrHalvingTuple t u).take t₀) <
            2 ^ (((syrHalvingTuple t u).take t₀).sum + 2 * w) := by
          rw [syrHalvingTuple_take t t₀ u (by omega)]; exact Nat.not_le.mp hinit
        have htel := checkpoint_window_telescoping_nat (syrHalvingTuple t u) t₀ w
          (by rw [syrHalvingTuple_length]; omega) hinit' hmiss
        have hlen_drop : ((syrHalvingTuple t u).drop t₀).length ≤ 8 * w := by
          rw [List.length_drop, syrHalvingTuple_length]; omega
        rw [List.take_of_length_le hlen_drop] at htel
        exact Finset.mem_filter.mpr ⟨hu_S, ht_sum, htel⟩
    · left; left
      obtain ⟨s, hsbad⟩ := not_forall.mp hsum_all
      obtain ⟨hs, hsbad'⟩ := not_imp.mp hsbad
      exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hu_S, hsbad'⟩⟩
  have hS_card : (S.card : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
    rw [oddDyadicShell_card_local (by omega)]; push_cast; rfl
  have hpow2_m : (2 : ℝ) ^ (m - 1) * 2 = (2 : ℝ) ^ m := by rw [← pow_succ]; congr 1; omega
  have hD_pos : 0 < 128 * M ^ 2 := by positivity
  have hsum_term : ∀ s ∈ Finset.Icc t₀ t,
      ((E_sum s).card : ℝ) ≤
        ((m + 2 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ)) := by
    intro s hs
    have hs_mem := hs; rw [Finset.mem_Icc] at hs
    have hhor : 2 * s + (s / M + 1) ≤ m - 1 := by
      have hm16 : s / M ≤ s / 16 := Nat.div_le_div_left hM (by decide)
      dsimp [t, q] at hs hm16; omega
    have hcher := oddDyadicShell_syrHalvingTuple_symmetric_chernoff_tail m s M hm_1 (by omega) hhor
    have hsub_le : ((E_sum s).card : ℝ) ≤
        (((oddDyadicShell (m + 1)).filter (fun x => ¬ ∃ S_v ∈ Finset.Icc (2 * s - (s / M + 1))
          (2 * s + (s / M + 1)), syrHalvingTuple s x ∈ goodDriftSlice s S_v (s / M + 1))).card : ℝ) := by
      refine Nat.cast_le.mpr (Finset.card_le_card fun x hx => ?_)
      obtain ⟨hx_sh, hx_bad⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hx_sh, ?_⟩
      rintro ⟨S_v, hSv, hg⟩
      rw [goodDriftSlice, Finset.mem_filter, posTuplesLe_mem_iff] at hg
      rw [Finset.mem_Icc] at hSv; rw [← hg.2.1] at hSv; exact hx_bad hSv
    have hcher' : (((oddDyadicShell (m + 1)).filter (fun x => ¬ ∃ S_v ∈ Finset.Icc (2 * s - (s / M + 1))
        (2 * s + (s / M + 1)), syrHalvingTuple s x ∈ goodDriftSlice s S_v (s / M + 1))).card : ℝ) ≤
        ((oddDyadicShell (m + 1)).card : ℝ) * (((s + 2 : ℕ) : ℝ) / (2 : ℝ) ^ ((s / M + 1) / (8 * M))) := by
      convert hcher
    have hcher_bd : ((E_sum s).card : ℝ) ≤
        (S.card : ℝ) * (((m + 2 : ℕ) : ℝ) / (2 : ℝ) ^ ((s / M + 1) / (8 * M))) := by
      have hs2 : ((s + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by dsimp [t, q] at hs; omega : s + 2 ≤ m + 2)
      exact (hsub_le.trans hcher').trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hs2 (by positivity)) (by positivity))
    have hinv := erg_rpow_neg_div_le m (128 * M ^ 2) ((s / M + 1) / (8 * M)) hD_pos
      (erg_chernoff_exp_le m M s hM (hs_lo_all s hs_mem))
    calc ((E_sum s).card : ℝ)
        ≤ (S.card : ℝ) * (((m + 2 : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ ((s / M + 1) / (8 * M)))) := by
          rw [← div_eq_mul_one_div]; exact hcher_bd
      _ ≤ (2 : ℝ) ^ (m - 1) * (((m + 2 : ℕ) : ℝ) * (2 * (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ)))) :=
          mul_le_mul hS_card (mul_le_mul_of_nonneg_left hinv (by positivity)) (by positivity) (by positivity)
      _ = ((m + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ (m - 1) * 2) * (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ)) := by ring
      _ = ((m + 2 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ)) := by rw [hpow2_m]
  have hinit_bd : (E_init.card : ℝ) ≤ 14 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ)) := by
    have ht_mom := oddDyadicShell_suffix_height_sqrt_moment_tail m t₀ (m - 1) w hm_1 le_rfl
    have hw_exp : m / (128 * M ^ 2) ≤ w :=
      Nat.div_le_div_left (by nlinarith : 512 ≤ 128 * M ^ 2) (by decide)
    have hinv := erg_rpow_neg_div_le m (128 * M ^ 2) w hD_pos hw_exp
    calc (E_init.card : ℝ) ≤ (S.card : ℝ) * (14 * ((1 : ℝ) / (2 : ℝ) ^ w)) := by
          rw [← div_eq_mul_one_div]; exact ht_mom
      _ ≤ (2 : ℝ) ^ (m - 1) * (14 * (2 * (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ)))) :=
          mul_le_mul hS_card (mul_le_mul_of_nonneg_left hinv (by positivity)) (by positivity) (by positivity)
      _ = 14 * ((2 : ℝ) ^ (m - 1) * 2) * (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ)) := by ring
      _ = 14 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ)) := by rw [hpow2_m]
  have hdrop_bd : (E_drop.card : ℝ) ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ)) := by
    have hd : (E_drop.card : ℝ) ≤ (S.card : ℝ) / (2 : ℝ) ^ (w / 64) := by
      simpa [E_drop, S, W, htw] using oddDyadicShell_suffix_drop_tail m t₀ w hm_ge (by omega) hw2
    have hw_exp : m / (128 * M ^ 2) ≤ w / 64 := by
      rw [show w / 64 = m / 32768 by dsimp [w]; rw [Nat.div_div_eq_div_mul]]
      exact Nat.div_le_div_left (by nlinarith : 32768 ≤ 128 * M ^ 2) (by decide)
    have hinv := erg_rpow_neg_div_le m (128 * M ^ 2) (w / 64) hD_pos hw_exp
    calc (E_drop.card : ℝ) ≤ (S.card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (w / 64)) := by
          rw [← div_eq_mul_one_div]; exact hd
      _ ≤ (2 : ℝ) ^ (m - 1) * (2 * (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ))) :=
          mul_le_mul hS_card hinv (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ (m - 1) * 2) * (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ)) := by ring
      _ = (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ)) := by rw [hpow2_m]
  have hIcc_le : ((Finset.Icc t₀ t).card : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (by rw [Nat.card_Icc]; dsimp [t₀, t, W, w, q]; omega : (Finset.Icc t₀ t).card ≤ m)
  have hbi_bd : ∑ s ∈ Finset.Icc t₀ t, ((E_sum s).card : ℝ) ≤
      (m : ℝ) * ((m + 2 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ)) := by
    calc ∑ s ∈ Finset.Icc t₀ t, ((E_sum s).card : ℝ)
        ≤ ∑ _s ∈ Finset.Icc t₀ t,
            ((m + 2 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hsum_term
      _ = ((Finset.Icc t₀ t).card : ℝ) *
            (((m + 2 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (((m + 2 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hIcc_le (by positivity)
      _ = (m : ℝ) * ((m + 2 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ)) := by ring
  have htot_R : ((ergodicWinBad M m).card : ℝ) ≤
      (∑ s ∈ Finset.Icc t₀ t, ((E_sum s).card : ℝ)) + (E_init.card : ℝ) + (E_drop.card : ℝ) := by
    have h1 := (Finset.card_le_card hpart).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right Finset.card_biUnion_le _)) _))
    exact_mod_cast h1
  have hpoly : (m : ℝ) * ((m + 2 : ℕ) : ℝ) + 15 ≤ ((2 * m ^ 2 + 40 : ℕ) : ℝ) := by
    have hm_R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
    push_cast; nlinarith
  have htail_nn : 0 ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ)) := by positivity
  calc ((ergodicWinBad M m).card : ℝ)
      ≤ ((m : ℝ) * ((m + 2 : ℕ) : ℝ) + 15) *
          ((2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ))) := by linarith
    _ ≤ ((2 * m ^ 2 + 40 : ℕ) : ℝ) *
          ((2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_right hpoly htail_nn
    _ = ((2 * m ^ 2 + 40 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ)) := by ring

/-! ## 3. Exact Ergodic Step Budget `S_val + (γ_short + ε) * k ≤ (γ_short + ε) * m` -/

/-- **Principal Declaration 1 (`parameterised_checkpoint_window_and_ergodic_step_budget`):**
For every `ε > 0`, produces explicit `(M, m_min)` (`M ≥ 16`, `m_min ≥ 4096 * M^2`) such that for
every `m ≥ m_min`, checkpoint `s ∈ Icc (10*(m/22) - 8*(m/512)) (10*(m/22))`, and Chernoff band
`S_val ∈ Icc (2*s - (s/M + 1)) (2*s + (s/M + 1))`, the target odd shell `k_tgt + d` (`d ≤ 2`) obeys:
1. `((ergodicWinBad M m).card : ℝ) ≤ (2 * m^2 + 40) * 2^m * 2^(-m / (128 * M^2))`,
2. `10 * (k_tgt + d) ≤ 9 * m` and target odd-shell containment, and
3. `(S_val : ℝ) + (ergodicGamma + ε) * (k_tgt + d) ≤ (ergodicGamma + ε) * m` and the integer
   `Nat.floor` relay budget `S_val + ⌊(ergodicGamma + ε) * (k_tgt + d)⌋₊ ≤ ⌊(ergodicGamma + ε) * m⌋₊`. -/
theorem parameterised_checkpoint_window_and_ergodic_step_budget (ε : ℝ) (hε : 0 < ε) :
    ∃ (M m_min : ℕ), 16 ≤ M ∧ 4096 * M ^ 2 ≤ m_min ∧
    (∀ m : ℕ, m_min ≤ m →
      let t₀ := 10 * (m / 22) - 8 * (m / 512)
      let t := 10 * (m / 22)
      (((ergodicWinBad M m).card : ℝ) ≤
          ((2 * m ^ 2 + 40 : ℕ) : ℝ) * (2 : ℝ) ^ m *
            (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ))) ∧
      (∀ s ∈ Finset.Icc t₀ t, ∀ S_val ∈ Finset.Icc (2 * s - (s / M + 1)) (2 * s + (s / M + 1)),
        let k_tgt := Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val)
        (∀ d : ℕ, d ≤ 2 →
          10 * (k_tgt + 3) ≤ 9 * m ∧
          (S_val : ℝ) + (ergodicGamma + ε) * ((k_tgt + d : ℕ) : ℝ) ≤
            (ergodicGamma + ε) * (m : ℝ) ∧
          S_val + Nat.floor ((ergodicGamma + ε) * ((k_tgt + d : ℕ) : ℝ)) ≤
            Nat.floor ((ergodicGamma + ε) * (m : ℝ))) ∧
        2 ^ k_tgt * 2 ^ S_val ≤ 3 ^ s * 2 ^ m ∧
        (∀ u ∈ oddDyadicShell (m + 1), (syrHalvingTuple s u).sum = S_val →
          syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ S_val →
          Nat.iterate syrOddStep s u ∈
            oddDyadicShell (k_tgt + 1) ∪ oddDyadicShell (k_tgt + 2) ∪
              oddDyadicShell (k_tgt + 3)))) := by
  obtain ⟨_, hgam_lt5, hgap_lo, _⟩ := erg_gamma_bounds
  let ε' : ℝ := min ε 1
  let gap : ℝ := 2 - Real.log 3 / Real.log 2
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hgap_pos : 0 < gap := lt_trans (by norm_num) hgap_lo
  let M : ℕ := max 16 (Nat.ceil (20 / (ε' * gap)) + 1)
  let m_min : ℕ := max (4096 * M ^ 2) (Nat.ceil (600 / (ε' * gap)) + 4096)
  refine ⟨M, m_min, le_max_left _ _, le_max_left _ _, fun m hm => ?_⟩
  have hM : 16 ≤ M := le_max_left _ _
  have hm4096M : 4096 * M ^ 2 ≤ m := le_trans (le_max_left _ _) hm
  have hM2 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hm4096 : 4096 ≤ m := by nlinarith
  refine ⟨ergodicWinBad_card_bound M m hM hm4096M, ?_⟩
  intro s hs S_val hS
  rw [Finset.mem_Icc] at hs hS
  have hm16 : s / M ≤ s / 16 := Nat.div_le_div_left hM (by decide)
  have hdrop := checkpoint_drop_and_window m s S_val hm4096 hs.1 hs.2 (by omega) (by omega)
  dsimp only at hdrop
  rcases hdrop with ⟨_, _, hk10, hk2S_le, hwin⟩
  let k_tgt := Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val)
  have hl2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hkS_R : ((k_tgt : ℕ) : ℝ) + (S_val : ℝ) ≤ (m : ℝ) + (Real.log 3 / Real.log 2) * (s : ℝ) := by
    have hpow : (2 : ℝ) ^ (k_tgt + S_val) ≤ (3 : ℝ) ^ s * (2 : ℝ) ^ m := by
      rw [pow_add]; exact_mod_cast hk2S_le
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    have hdiv := (div_le_div_iff_of_pos_right hl2_pos).mpr hlog
    have hrew1 : ((k_tgt + S_val : ℕ) : ℝ) * Real.log 2 / Real.log 2 = (k_tgt : ℝ) + (S_val : ℝ) := by
      push_cast; field_simp
    have hrew2 : ((s : ℝ) * Real.log 3 + (m : ℝ) * Real.log 2) / Real.log 2 =
        (m : ℝ) + (Real.log 3 / Real.log 2) * (s : ℝ) := by field_simp; ring
    linarith
  have hbudget : ∀ d : ℕ, d ≤ 2 →
      10 * (k_tgt + 3) ≤ 9 * m ∧
      (S_val : ℝ) + (ergodicGamma + ε) * ((k_tgt + d : ℕ) : ℝ) ≤ (ergodicGamma + ε) * (m : ℝ) ∧
      S_val + Nat.floor ((ergodicGamma + ε) * ((k_tgt + d : ℕ) : ℝ)) ≤
        Nat.floor ((ergodicGamma + ε) * (m : ℝ)) := by
    intro d hd
    have hk_d10 : 10 * (k_tgt + 3) ≤ 9 * m := hk10
    have hS_lb_R : 2 * (s : ℝ) - ((s / M : ℕ) : ℝ) - 1 ≤ (S_val : ℝ) := by
      have h1_R : 2 * (s : ℝ) ≤ (S_val : ℝ) + ((s / M : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : 2 * s ≤ S_val + s / M + 1)
      linarith
    have hS_ub_R : (S_val : ℝ) ≤ 2 * (s : ℝ) + ((s / M : ℕ) : ℝ) + 1 := by exact_mod_cast hS.2
    have hkd_R : ((k_tgt + d : ℕ) : ℝ) ≤ (m : ℝ) - gap * (s : ℝ) + ((s / M : ℕ) : ℝ) + 3 := by
      have hd2 : (d : ℝ) ≤ 2 := by exact_mod_cast hd
      have hgap_def : gap = 2 - Real.log 3 / Real.log 2 := rfl
      push_cast; linarith [hkS_R, hS_lb_R, hgap_def]
    have hs_divM_R : ((s / M : ℕ) : ℝ) ≤ (s : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < M))]; exact_mod_cast Nat.div_mul_le_self s M
    have hM_ge : 20 / (ε' * gap) ≤ (M : ℝ) := by
      have hM_ceil : Nat.ceil (20 / (ε' * gap)) ≤ M := by
        have h1 : Nat.ceil (20 / (ε' * gap)) + 1 ≤ M := le_max_right _ _
        omega
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hM_ceil)
    have hm_ge_600 : 600 / (ε' * gap) ≤ (m : ℝ) := by
      have hm_ceil : Nat.ceil (600 / (ε' * gap)) ≤ m := by
        have h1 : Nat.ceil (600 / (ε' * gap)) + 4096 ≤ m := le_trans (le_max_right _ _) hm
        omega
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hm_ceil)
    have hs_ge_m3 : (m : ℝ) / 3 ≤ (s : ℝ) := by
      have hm3s : (m : ℝ) ≤ 3 * (s : ℝ) := by exact_mod_cast (by omega : m ≤ 3 * s)
      linarith
    have hs_ge_200 : 200 / (ε' * gap) ≤ (s : ℝ) := by
      have h600_eq : 200 / (ε' * gap) = (600 / (ε' * gap)) / 3 := by ring
      linarith [hm_ge_600, hs_ge_m3, h600_eq]
    have hs_ge_100 : (100 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 100 ≤ s)
    have h_part1 : 6 * ((s : ℝ) / (M : ℝ)) + 16 ≤ (1 / 2 : ℝ) * ε * gap * (s : ℝ) := by
      have hsm : (s : ℝ) / (M : ℝ) ≤ (s : ℝ) * (ε' * gap / 20) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (M : ℝ))]
        calc (s : ℝ) = (s : ℝ) * (ε' * gap / 20) * (20 / (ε' * gap)) := by field_simp
          _ ≤ (s : ℝ) * (ε' * gap / 20) * (M : ℝ) := mul_le_mul_of_nonneg_left hM_ge (by positivity)
      have h200' : (200 : ℝ) ≤ ε' * gap * (s : ℝ) := by
        have := (div_le_iff₀ (by positivity : 0 < ε' * gap)).mp hs_ge_200; linarith
      have heps_s : ε' * gap * (s : ℝ) ≤ ε * gap * (s : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε'_le hgap_pos.le) (by positivity)
      linarith
    have h_part2 : (s : ℝ) / (M : ℝ) + 3 ≤ (1 / 2 : ℝ) * gap * (s : ℝ) := by
      have hsM16 : (s : ℝ) / (M : ℝ) ≤ (s : ℝ) / 16 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast hM)
      have hgap_s : (2 / 5 : ℝ) * (s : ℝ) ≤ gap * (s : ℝ) :=
        mul_le_mul_of_nonneg_right hgap_lo.le (by positivity)
      linarith [hsM16, hs_ge_100, hgap_s]
    have hslack : (1 + (ergodicGamma + ε)) * ((s / M : ℕ) : ℝ) +
        (1 + 3 * (ergodicGamma + ε)) ≤ ε * gap * (s : ℝ) := by
      have h_mul1 : (1 + (ergodicGamma + ε)) * ((s / M : ℕ) : ℝ) ≤ (6 + ε) * ((s : ℝ) / (M : ℝ)) :=
        mul_le_mul (by linarith) hs_divM_R (by positivity) (by positivity)
      have h_eps2 := mul_le_mul_of_nonneg_left h_part2 hε.le
      nlinarith [h_part1, h_eps2]
    have hmain_R : (S_val : ℝ) + (ergodicGamma + ε) * ((k_tgt + d : ℕ) : ℝ) ≤
        (ergodicGamma + ε) * (m : ℝ) := by
      have hα_nn : 0 ≤ ergodicGamma + ε := by linarith [erg_gamma_bounds.1]
      have hmul := mul_le_mul_of_nonneg_left hkd_R hα_nn
      have hgam_gap : ergodicGamma * gap = 2 := by
        unfold ergodicGamma; change (2 / gap) * gap = 2; exact div_mul_cancel₀ _ hgap_pos.ne'
      have hrew : (ergodicGamma + ε) * ((m : ℝ) - gap * (s : ℝ) + ((s / M : ℕ) : ℝ) + 3) =
          (ergodicGamma + ε) * (m : ℝ) - 2 * (s : ℝ) - ε * gap * (s : ℝ) +
            (ergodicGamma + ε) * ((s / M : ℕ) : ℝ) + 3 * (ergodicGamma + ε) := by
        calc (ergodicGamma + ε) * ((m : ℝ) - gap * (s : ℝ) + ((s / M : ℕ) : ℝ) + 3)
            = (ergodicGamma + ε) * (m : ℝ) - (ergodicGamma * gap) * (s : ℝ) - ε * gap * (s : ℝ) +
                (ergodicGamma + ε) * ((s / M : ℕ) : ℝ) + 3 * (ergodicGamma + ε) := by ring
          _ = (ergodicGamma + ε) * (m : ℝ) - 2 * (s : ℝ) - ε * gap * (s : ℝ) +
                (ergodicGamma + ε) * ((s / M : ℕ) : ℝ) + 3 * (ergodicGamma + ε) := by rw [hgam_gap]
      linarith
    have hfloor_N : S_val + Nat.floor ((ergodicGamma + ε) * ((k_tgt + d : ℕ) : ℝ)) ≤
        Nat.floor ((ergodicGamma + ε) * (m : ℝ)) := by
      refine Nat.le_floor ?_
      have h1 : (Nat.floor ((ergodicGamma + ε) * ((k_tgt + d : ℕ) : ℝ)) : ℝ) ≤
          (ergodicGamma + ε) * ((k_tgt + d : ℕ) : ℝ) := Nat.floor_le (by positivity)
      rw [Nat.cast_add S_val]; linarith [h1, hmain_R]
    exact ⟨hk_d10, hmain_R, hfloor_N⟩
  exact ⟨hbudget, hk2S_le, hwin⟩

/-! ## 4. Odd-Shell Stopping-Time `r`-Induction for Arbitrary Budget `⌊α * m⌋` -/

private lemma erg_odd_stop_empty_below (α : ℝ) (m₀ k : ℕ) (hkm : k < m₀) :
    (oddDyadicShell (k + 1)).filter (fun u : ℕ =>
      ∀ t ≤ Nat.floor (α * (k : ℝ)), 2 ^ m₀ < Nat.iterate collatzShortcut t u) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
  rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico, Nat.add_sub_cancel] at hu
  have h0 := hu.2 0 (Nat.zero_le _); rw [Function.iterate_zero_apply] at h0
  have hu_lt : u < 2 ^ m₀ := lt_of_lt_of_le hu.1.1.2 (Nat.pow_le_pow_right (by decide) (by omega))
  omega

private lemma erg_slice_stop_fixed_floor_card_bound (α : ℝ) (M m₀ m s S_val k_tgt : ℕ)
    (P : ℝ) (hP_ge1 : 1 ≤ P) (hM : 16 ≤ M) (hm : 4096 * M ^ 2 ≤ m)
    (hs_lo : 10 * (m / 22) - 8 * (m / 512) ≤ s) (hs_hi : s ≤ 10 * (m / 22))
    (hS_lo : 2 * s - (s / M + 1) ≤ S_val) (hS_hi : S_val ≤ 2 * s + (s / M + 1))
    (hk_eq : k_tgt = Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val))
    (hstep : ∀ d : ℕ, d ≤ 2 → S_val + Nat.floor (α * ((k_tgt + d : ℕ) : ℝ)) ≤ Nat.floor (α * (m : ℝ)))
    (hy_bd : ∀ d : ℕ, d ≤ 2 →
      (((oddDyadicShell (k_tgt + d + 1)).filter (fun y : ℕ =>
          ∀ t₂ ≤ Nat.floor (α * ((k_tgt + d : ℕ) : ℝ)),
            2 ^ m₀ < Nat.iterate collatzShortcut t₂ y)).card : ℝ) ≤
        P * (2 : ℝ) ^ (k_tgt + d) * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ))) :
    (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
        (syrHalvingTuple s u).sum = S_val ∧
        syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ S_val ∧
        ∀ t ≤ Nat.floor (α * (m : ℝ)), 2 ^ m₀ < Nat.iterate collatzShortcut t u)).card : ℝ) ≤
      119 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) := by
  have _hP := hP_ge1
  have hM2 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hm4096 : 4096 ≤ m := by nlinarith
  have hm16 : s / M ≤ s / 16 := Nat.div_le_div_left hM (by decide)
  have hdrop := checkpoint_drop_and_window m s S_val hm4096 hs_lo hs_hi (by omega) (by omega)
  dsimp only at hdrop; rw [← hk_eq] at hdrop
  rcases hdrop with ⟨_, _, _, hk2S_le, hy_sh⟩
  let S_slice := (oddDyadicShell (m + 1)).filter (fun u =>
    (syrHalvingTuple s u).sum = S_val ∧ syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ S_val)
  let E_y : ℕ → Finset ℕ := fun k => (oddDyadicShell (k + 1)).filter (fun y : ℕ =>
    ∀ t₂ ≤ Nat.floor (α * (k : ℝ)), 2 ^ m₀ < Nat.iterate collatzShortcut t₂ y)
  let Y_bad : Finset ℕ := E_y k_tgt ∪ E_y (k_tgt + 1) ∪ E_y (k_tgt + 2)
  let M_cap := (16 * 2 ^ S_val) / 3 ^ s + 1
  have hS_pos : ∀ u ∈ S_slice, 1 ≤ u := by
    intro u hu; rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu
    exact le_trans (Nat.one_le_pow _ _ (by decide)) hu.1.1.1
  have hS_lt : ∀ u ∈ S_slice, syracuseTupleC (syrHalvingTuple s u) < M_cap * 3 ^ s := by
    intro u hu; have h1 := (Finset.mem_filter.mp hu).2.2
    have hdm : (16 * 2 ^ S_val) / 3 ^ s * 3 ^ s + (16 * 2 ^ S_val) % 3 ^ s = 16 * 2 ^ S_val := Nat.div_add_mod' _ _
    have hmod := Nat.mod_lt (16 * 2 ^ S_val) (by positivity : 0 < 3 ^ s)
    dsimp only [M_cap]; rw [Nat.add_mul, one_mul]; omega
  have hfib := (syracuse_pointwise_fiber_bound S_slice Y_bad s S_val M_cap
    (Nat.succ_le_succ (Nat.zero_le _)) hS_pos (fun u hu => (Finset.mem_filter.mp hu).2.1) hS_lt).2
  have hsub : (oddDyadicShell (m + 1)).filter (fun u =>
      (syrHalvingTuple s u).sum = S_val ∧
      syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ S_val ∧
      ∀ t ≤ Nat.floor (α * (m : ℝ)), 2 ^ m₀ < Nat.iterate collatzShortcut t u) ⊆
      S_slice.filter (fun u => Nat.iterate syrOddStep s u ∈ Y_bad) := by
    intro u hu; rw [Finset.mem_filter] at hu ⊢
    rcases hu with ⟨hu_sh, hsum_u, hC_u, hstop_u⟩
    refine ⟨Finset.mem_filter.mpr ⟨hu_sh, hsum_u, hC_u⟩, ?_⟩
    have hu_mem := hu_sh; rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu_mem
    have hu_pos : 1 ≤ u := le_trans (Nat.one_le_pow _ _ (by decide)) hu_mem.1.1
    have hiter_S : Nat.iterate collatzShortcut S_val u = Nat.iterate syrOddStep s u := by
      rw [← hsum_u]; exact iterate_collatzShortcut_halvingTuple_sum s u hu_pos hu_mem.2
    have hy_not_le : ∀ d : ℕ, d ≤ 2 →
        ∀ t₂ ≤ Nat.floor (α * ((k_tgt + d : ℕ) : ℝ)),
          2 ^ m₀ < Nat.iterate collatzShortcut t₂ (Nat.iterate syrOddStep s u) := by
      intro d hd t₂ ht₂
      have hst := hstop_u (t₂ + S_val) (le_trans (by omega) (hstep d hd))
      rwa [Function.iterate_add_apply, hiter_S] at hst
    rcases hy_sh u hu_sh hsum_u hC_u |> fun h => by
        rw [Finset.mem_union, Finset.mem_union] at h; exact h with (hy1 | hy2) | hy3
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hy1, hy_not_le 0 (by decide)⟩))))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hy2, hy_not_le 1 (by decide)⟩))))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hy3, hy_not_le 2 (by decide)⟩))
  have hM_3s : M_cap * 3 ^ s ≤ 17 * 2 ^ S_val := by
    have hdiv_le := Nat.div_mul_le_self (16 * 2 ^ S_val) (3 ^ s)
    dsimp only [M_cap]; rw [Nat.add_mul, one_mul]; omega
  have hM_2k : M_cap * 2 ^ k_tgt ≤ 17 * 2 ^ m := by
    have hstep_nat : (3 ^ s * 2 ^ S_val) * (M_cap * 2 ^ k_tgt) ≤ (3 ^ s * 2 ^ S_val) * (17 * 2 ^ m) :=
      calc (3 ^ s * 2 ^ S_val) * (M_cap * 2 ^ k_tgt) = (M_cap * 3 ^ s) * (2 ^ k_tgt * 2 ^ S_val) := by ring
        _ ≤ (17 * 2 ^ S_val) * (3 ^ s * 2 ^ m) := Nat.mul_le_mul hM_3s hk2S_le
        _ = (3 ^ s * 2 ^ S_val) * (17 * 2 ^ m) := by ring
    exact Nat.le_of_mul_le_mul_left hstep_nat (by positivity)
  have hY_bd : (Y_bad.card : ℝ) ≤
      7 * P * (2 : ℝ) ^ k_tgt * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) := by
    have hR : (Y_bad.card : ℝ) ≤
        ((E_y k_tgt).card : ℝ) + ((E_y (k_tgt + 1)).card : ℝ) + ((E_y (k_tgt + 2)).card : ℝ) := by
      exact_mod_cast (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have h0 := hy_bd 0 (by decide)
    have h1 := hy_bd 1 (by decide)
    have h2 := hy_bd 2 (by decide)
    rw [pow_add, show (2 : ℝ) ^ 1 = 2 by norm_num] at h1
    rw [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num] at h2
    simp only [Nat.add_zero] at h0
    linarith
  have hcard_R : (((oddDyadicShell (m + 1)).filter (fun u =>
      (syrHalvingTuple s u).sum = S_val ∧ syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ S_val ∧
      ∀ t ≤ Nat.floor (α * (m : ℝ)), 2 ^ m₀ < Nat.iterate collatzShortcut t u)).card : ℝ) ≤
      (M_cap : ℝ) * (Y_bad.card : ℝ) := by exact_mod_cast (Finset.card_le_card hsub).trans hfib
  have hM2k_R : (M_cap : ℝ) * (2 : ℝ) ^ k_tgt ≤ 17 * (2 : ℝ) ^ m := by exact_mod_cast hM_2k
  calc (((oddDyadicShell (m + 1)).filter (fun u =>
          (syrHalvingTuple s u).sum = S_val ∧ syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ S_val ∧
          ∀ t ≤ Nat.floor (α * (m : ℝ)), 2 ^ m₀ < Nat.iterate collatzShortcut t u)).card : ℝ)
      ≤ (M_cap : ℝ) * (Y_bad.card : ℝ) := hcard_R
    _ ≤ (M_cap : ℝ) * (7 * P * (2 : ℝ) ^ k_tgt * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hY_bd (Nat.cast_nonneg _)
    _ = 7 * P * ((M_cap : ℝ) * (2 : ℝ) ^ k_tgt) * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) := by ring
    _ ≤ 7 * P * (17 * (2 : ℝ) ^ m) * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM2k_R (by positivity)) (by positivity)
    _ = 119 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) := by ring

lemma odd_ergodic_stopping_hierarchy (α : ℝ) (M m_min : ℕ) (hM : 16 ≤ M)
    (hm_min : 4096 * M ^ 2 ≤ m_min)
    (hstep_budget : ∀ m : ℕ, m_min ≤ m →
      ∀ s ∈ Finset.Icc (10 * (m / 22) - 8 * (m / 512)) (10 * (m / 22)),
      ∀ S_val ∈ Finset.Icc (2 * s - (s / M + 1)) (2 * s + (s / M + 1)),
      ∀ d : ℕ, d ≤ 2 →
        10 * (Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val) + 3) ≤ 9 * m ∧
        S_val + Nat.floor (α * ((Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val) + d : ℕ) : ℝ)) ≤
          Nat.floor (α * (m : ℝ))) :
    ∀ (r K m₀ m : ℕ), m_min ≤ m₀ → m ≤ K →
      9 ^ (r + 1) * m ≤ 10 ^ (r + 1) * m₀ →
      (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
          ∀ t ≤ Nat.floor (α * (m : ℝ)), 2 ^ m₀ < Nat.iterate collatzShortcut t u)).card : ℝ) ≤
        ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1) *
          (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) := by
  intro r
  induction r with
  | zero =>
    intro K m₀ m hm₀ hmK hguard
    by_cases hm_lt : m < m₀
    · rw [erg_odd_stop_empty_below α m₀ m hm_lt, Finset.card_empty, Nat.cast_zero]; positivity
    · have hm_ge_min : m_min ≤ m := le_trans hm₀ (Nat.not_lt.mp hm_lt)
      have hm_4096M : 4096 * M ^ 2 ≤ m := le_trans hm_min hm_ge_min
      have hM2 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ (by omega)
      have hm_ge : 4096 ≤ m := by nlinarith
      have hguard0 : 9 * m ≤ 10 * m₀ := by simpa using hguard
      let q := m / 22; let t := 10 * q; let w := m / 512; let W := 8 * w; let t₀ := t - W
      have hpart : (oddDyadicShell (m + 1)).filter (fun u : ℕ =>
            ∀ t_s ≤ Nat.floor (α * (m : ℝ)), 2 ^ m₀ < Nat.iterate collatzShortcut t_s u) ⊆
          ergodicWinBad M m := by
        intro u hu; rw [Finset.mem_filter] at hu; rw [mem_ergodicWinBad_iff]
        refine ⟨hu.1, fun ⟨hsum_all, s, hs, hC_lt⟩ => ?_⟩
        rw [Finset.mem_Icc] at hs
        have hs_S := hsum_all s (Finset.mem_Icc.mpr hs)
        have hk_b := hstep_budget m hm_ge_min s (Finset.mem_Icc.mpr hs) _ (Finset.mem_Icc.mpr hs_S) 2 le_rfl
        have hk_lt_m0 : Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ (syrHalvingTuple s u).sum) + 2 < m₀ := by omega
        have hm16 : s / M ≤ s / 16 := Nat.div_le_div_left hM (by decide)
        have hdrop := checkpoint_drop_and_window m s (syrHalvingTuple s u).sum hm_ge hs.1 hs.2 (by omega) (by omega)
        have hy_sh := hdrop.2.2.2.2 u hu.1 rfl hC_lt
        have hu_mem := hu.1; rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu_mem
        have hu_pos : 1 ≤ u := le_trans (Nat.one_le_pow _ _ (by decide)) hu_mem.1.1
        have hstop_s := hu.2 (syrHalvingTuple s u).sum (le_trans (Nat.le_add_right _ _) hk_b.2)
        rw [iterate_collatzShortcut_halvingTuple_sum s u hu_pos hu_mem.2] at hstop_s
        have hy_lt : Nat.iterate syrOddStep s u < 2 ^ m₀ := by
          rw [Finset.mem_union, Finset.mem_union] at hy_sh
          rcases hy_sh with (h1 | h2) | h3
          · rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at h1
            exact lt_of_lt_of_le h1.1.2 (Nat.pow_le_pow_right (by decide) (by omega))
          · rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at h2
            exact lt_of_lt_of_le h2.1.2 (Nat.pow_le_pow_right (by decide) (by omega))
          · rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at h3
            exact lt_of_lt_of_le h3.1.2 (Nat.pow_le_pow_right (by decide) (by omega))
        omega
      have hcard_R := (Nat.cast_le.mpr (Finset.card_le_card hpart)).trans (ergodicWinBad_card_bound M m hM hm_4096M)
      have h2m40 : ((2 * m ^ 2 + 40 : ℕ) : ℝ) ≤ ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ 1 := by
        have hmK2 : m ^ 2 ≤ (K + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hK1 : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow 2 (K + 1) (by omega)
        have hnat : 2 * m ^ 2 + 40 ≤ 2 ^ 15 * (K + 1) ^ 2 :=
          calc 2 * m ^ 2 + 40 ≤ 2 * (K + 1) ^ 2 + 40 * (K + 1) ^ 2 :=
                Nat.add_le_add (Nat.mul_le_mul_left 2 hmK2) (by simpa using Nat.mul_le_mul_left 40 hK1)
            _ = 42 * (K + 1) ^ 2 := by ring
            _ ≤ 2 ^ 15 * (K + 1) ^ 2 := Nat.mul_le_mul_right _ (by decide)
        exact (Nat.cast_le.mpr hnat).trans_eq (by simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_one])
      have hexp_le : (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ)) ≤
          (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hm0_le_m : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.not_lt.mp hm_lt
        have h256 : ((256 * M ^ 2 : ℕ) : ℝ) = 2 * ((128 * M ^ 2 : ℕ) : ℝ) := by
          rw [show 256 * M ^ 2 = 2 * (128 * M ^ 2) by ring, Nat.cast_mul]; norm_num
        have hhalf : (m : ℝ) / (2 * ((128 * M ^ 2 : ℕ) : ℝ)) =
            ((m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ)) / 2 := by ring
        have hm_nn : 0 ≤ (m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ) := by positivity
        have hm_div2 : (m₀ : ℝ) / (2 * ((128 * M ^ 2 : ℕ) : ℝ)) ≤
            (m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ) :=
          le_trans (div_le_div_of_nonneg_right hm0_le_m (by positivity)) (by linarith)
        rw [h256, neg_div, neg_div]; linarith [hm_div2]
      calc (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
              ∀ t_s ≤ Nat.floor (α * (m : ℝ)), 2 ^ m₀ < Nat.iterate collatzShortcut t_s u)).card : ℝ)
          ≤ ((2 * m ^ 2 + 40 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ)) := hcard_R
        _ ≤ ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ 1 * (2 : ℝ) ^ m *
              (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h2m40 (by positivity)) hexp_le (by positivity) (by positivity)
  | succ r ih =>
    intro K m₀ m hm₀ hmK hguard
    by_cases hm_lt : m < m₀
    · rw [erg_odd_stop_empty_below α m₀ m hm_lt, Finset.card_empty, Nat.cast_zero]; positivity
    · have hm_ge_min : m_min ≤ m := le_trans hm₀ (Nat.not_lt.mp hm_lt)
      have hm_4096M : 4096 * M ^ 2 ≤ m := le_trans hm_min hm_ge_min
      have hM2 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ (by omega)
      have hm4096 : 4096 ≤ m := by nlinarith
      let P : ℝ := ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1)
      have hP_ge1 : 1 ≤ P := one_le_pow₀ (by
        have : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K + 1)
        nlinarith [show (1 : ℝ) ≤ (2 ^ 15 : ℝ) by norm_num])
      let q := m / 22; let t := 10 * q; let w := m / 512; let W := 8 * w; let t₀ := t - W
      let S_shell := oddDyadicShell (m + 1)
      let E_bad := S_shell.filter (fun u : ℕ =>
        ∀ t_s ≤ Nat.floor (α * (m : ℝ)), 2 ^ m₀ < Nat.iterate collatzShortcut t_s u)
      let E_pair : ℕ × ℕ → Finset ℕ := fun p => S_shell.filter (fun u : ℕ =>
        (syrHalvingTuple p.1 u).sum = p.2 ∧ syracuseTupleC (syrHalvingTuple p.1 u) < 16 * 2 ^ p.2 ∧
        ∀ t_s ≤ Nat.floor (α * (m : ℝ)), 2 ^ m₀ < Nat.iterate collatzShortcut t_s u)
      let B_box := (Finset.Icc t₀ t).biUnion fun s =>
        (Finset.Icc (2 * s - (s / M + 1)) (2 * s + (s / M + 1))).image (fun S_val => (s, S_val))
      have hpart : E_bad ⊆ ergodicWinBad M m ∪ B_box.biUnion E_pair := by
        intro u hu; dsimp only [E_bad] at hu; rw [Finset.mem_filter] at hu
        rw [Finset.mem_union]
        by_cases hgood : (∀ s ∈ Finset.Icc t₀ t,
            2 * s - (s / M + 1) ≤ (syrHalvingTuple s u).sum ∧
            (syrHalvingTuple s u).sum ≤ 2 * s + (s / M + 1)) ∧
            (∃ s ∈ Finset.Icc t₀ t, syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum)
        · right; rcases hgood with ⟨hsum_all, s, hs, hC_lt⟩; rw [Finset.mem_biUnion]
          refine ⟨(s, (syrHalvingTuple s u).sum), ?_, Finset.mem_filter.mpr ⟨hu.1, rfl, hC_lt, hu.2⟩⟩
          exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨_, Finset.mem_Icc.mpr (hsum_all s hs), rfl⟩⟩
        · exact Or.inl (mem_ergodicWinBad_iff.mpr ⟨hu.1, hgood⟩)
      have hpair_bd : ∀ p ∈ B_box, ((E_pair p).card : ℝ) ≤
            119 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) := by
        rintro ⟨s, S_val⟩ hp; dsimp only [B_box] at hp; rw [Finset.mem_biUnion] at hp
        rcases hp with ⟨s', hs', hp_img⟩; rw [Finset.mem_image] at hp_img
        rcases hp_img with ⟨S', hS', heq⟩; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq.symm
        rw [Finset.mem_Icc] at hs' hS'
        have hm16 : s / M ≤ s / 16 := Nat.div_le_div_left hM (by decide)
        refine erg_slice_stop_fixed_floor_card_bound α M m₀ m s S_val _ P hP_ge1 hM hm_4096M
          hs'.1 hs'.2 hS'.1 hS'.2 rfl
          (fun d hd => (hstep_budget m hm_ge_min s (Finset.mem_Icc.mpr hs') S_val
            (Finset.mem_Icc.mpr hS') d hd).2) (fun d hd => ?_)
        by_cases hk_lt : Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val) + d < m₀
        · rw [erg_odd_stop_empty_below α m₀ _ hk_lt, Finset.card_empty, Nat.cast_zero]; positivity
        · have hk10 : 10 * (Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val) + d) ≤ 9 * m := by
            have h3 := (hstep_budget m hm_ge_min s (Finset.mem_Icc.mpr hs') S_val (Finset.mem_Icc.mpr hS') d hd).1
            omega
          have hguard_k : 9 ^ (r + 1) * (Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val) + d) ≤ 10 ^ (r + 1) * m₀ := by
            have hstep_m : 10 * (9 ^ (r + 1) * (Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val) + d)) ≤
                10 * (10 ^ (r + 1) * m₀) :=
              calc 10 * (9 ^ (r + 1) * (Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val) + d))
                  = 9 ^ (r + 1) * (10 * (Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val) + d)) := by ring
                _ ≤ 9 ^ (r + 1) * (9 * m) := Nat.mul_le_mul_left _ hk10
                _ = 9 ^ (r + 2) * m := by rw [pow_succ]; ring
                _ ≤ 10 ^ (r + 2) * m₀ := hguard
                _ = 10 * (10 ^ (r + 1) * m₀) := by rw [pow_succ]; ring
            omega
          exact ih K m₀ _ hm₀ (by omega) hguard_k
      have hB_card : (B_box.card : ℝ) ≤ 2 * ((K + 1 : ℕ) : ℝ) ^ 2 := by
        have hlen_s : (Finset.Icc t₀ t).card ≤ K + 1 := by
          rw [Nat.card_Icc]; dsimp [t₀, t, W, w, q]; omega
        have h_each : ∀ s ∈ Finset.Icc t₀ t,
            ((Finset.Icc (2 * s - (s / M + 1)) (2 * s + (s / M + 1))).image (fun S_val => (s, S_val))).card ≤
              2 * (K + 1) := by
          intro s hs; rw [Finset.mem_Icc] at hs; refine (Finset.card_image_le).trans ?_
          have hm16 : s / M ≤ s / 16 := Nat.div_le_div_left hM (by decide)
          rw [Nat.card_Icc]; dsimp [t₀, t, W, w, q] at hs; omega
        have htot : B_box.card ≤ (K + 1) * (2 * (K + 1)) := le_trans Finset.card_biUnion_le
          (le_trans (Finset.sum_le_sum h_each) (by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hlen_s))
        exact_mod_cast (by linarith [show (K + 1) * (2 * (K + 1)) = 2 * (K + 1) ^ 2 by ring] : B_box.card ≤ 2 * (K + 1) ^ 2)
      have hwin_bd : ((ergodicWinBad M m).card : ℝ) ≤
          ((2 * m ^ 2 + 40 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) := by
        have hexp_le : (2 : ℝ) ^ (-(m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ)) ≤
            (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hm0_le_m : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.not_lt.mp hm_lt
          have h256 : ((256 * M ^ 2 : ℕ) : ℝ) = 2 * ((128 * M ^ 2 : ℕ) : ℝ) := by
            rw [show 256 * M ^ 2 = 2 * (128 * M ^ 2) by ring, Nat.cast_mul]; norm_num
          have hhalf : (m : ℝ) / (2 * ((128 * M ^ 2 : ℕ) : ℝ)) =
              ((m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ)) / 2 := by ring
          have hm_nn : 0 ≤ (m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ) := by positivity
          have hm_div2 : (m₀ : ℝ) / (2 * ((128 * M ^ 2 : ℕ) : ℝ)) ≤
              (m : ℝ) / ((128 * M ^ 2 : ℕ) : ℝ) :=
            le_trans (div_le_div_of_nonneg_right hm0_le_m (by positivity)) (by linarith)
          rw [h256, neg_div, neg_div]; linarith [hm_div2]
        exact (ergodicWinBad_card_bound M m hM hm_4096M).trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
      have htot_R : (E_bad.card : ℝ) ≤ ((ergodicWinBad M m).card : ℝ) + ∑ p ∈ B_box, ((E_pair p).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hpart).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left Finset.card_biUnion_le _))
      have hsum_pair : ∑ p ∈ B_box, ((E_pair p).card : ℝ) ≤
          238 * ((K + 1 : ℕ) : ℝ) ^ 2 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) :=
        calc ∑ p ∈ B_box, ((E_pair p).card : ℝ)
            ≤ ∑ _p ∈ B_box, 119 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) :=
              Finset.sum_le_sum hpair_bd
          _ = (B_box.card : ℝ) * (119 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * ((K + 1 : ℕ) : ℝ) ^ 2) * (119 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right hB_card (by positivity)
          _ = 238 * ((K + 1 : ℕ) : ℝ) ^ 2 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) := by ring
      have hwin_absorb : ((2 * m ^ 2 + 40 : ℕ) : ℝ) ≤ 42 * ((K + 1 : ℕ) : ℝ) ^ 2 * P := by
        have hmK2 : m ^ 2 ≤ (K + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hK1 : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow 2 (K + 1) (by omega)
        have hnat : 2 * m ^ 2 + 40 ≤ 42 * (K + 1) ^ 2 :=
          calc 2 * m ^ 2 + 40 ≤ 2 * (K + 1) ^ 2 + 40 * (K + 1) ^ 2 :=
                Nat.add_le_add (Nat.mul_le_mul_left 2 hmK2) (by simpa using Nat.mul_le_mul_left 40 hK1)
            _ = 42 * (K + 1) ^ 2 := by ring
        have hR : ((2 * m ^ 2 + 40 : ℕ) : ℝ) ≤ 42 * ((K + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hnat
        calc ((2 * m ^ 2 + 40 : ℕ) : ℝ) ≤ 42 * ((K + 1 : ℕ) : ℝ) ^ 2 * 1 := by linarith
          _ ≤ 42 * ((K + 1 : ℕ) : ℝ) ^ 2 * P := mul_le_mul_of_nonneg_left hP_ge1 (by positivity)
      have hwin_step : ((2 * m ^ 2 + 40 : ℕ) : ℝ) * (2 : ℝ) ^ m *
            (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) ≤
          (42 * ((K + 1 : ℕ) : ℝ) ^ 2 * P) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwin_absorb (by positivity)) (by positivity)
      have hfin_mul : (280 * ((K + 1 : ℕ) : ℝ) ^ 2 * P) * (2 : ℝ) ^ m *
            (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) ≤
          ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1 + 1) * (2 : ℝ) ^ m *
            (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) := by
        rw [pow_succ' _ (r + 1)]
        have hcoeff : (280 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2 * P ≤ ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) * P := by
          linarith [mul_le_mul_of_nonneg_right (by norm_num : (280 : ℝ) ≤ 2 ^ 15)
            (by positivity : 0 ≤ ((K + 1 : ℕ) : ℝ) ^ 2 * P)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (by positivity)) (by positivity)
      linarith [htot_R, hwin_bd, hsum_pair, hwin_step, hfin_mul]

end PostTaoBridge.ErgodicStoppingWindowCore

/- APAF Bioinformatics | ErgodicStoppingWindowCore.lean | Approved | 2026-12-07 -/
