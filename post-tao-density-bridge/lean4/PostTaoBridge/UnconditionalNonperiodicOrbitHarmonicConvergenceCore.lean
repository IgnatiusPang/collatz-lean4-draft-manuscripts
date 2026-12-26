/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.PSeries
import PostTaoBridge.ExactErgodicStoppingTimeLaw
import PostTaoBridge.UnconditionalNonperiodicOrbitHarmonicConvergenceBase

/-!
# Track 84A: Unconditional Harmonic Convergence of Non-Periodic Collatz & Syracuse Orbits

Combines forward orbit injectivity with `PostTaoBridge.ExactErgodicStoppingTimeLaw` across
dyadic shells `[2^K, 2^(K+1))` to close **Tier 3C Stage 1** unconditionally with zero extra
axioms (`[propext, Classical.choice, Quot.sound]`), re-exporting the summability and
Syracuse-embedding helpers from `UnconditionalNonperiodicOrbitHarmonicConvergenceBase`.
-/

namespace PostTaoBridge.UnconditionalNonperiodicOrbitHarmonicConvergenceCore

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.ExactErgodicStoppingTimeLaw

/-! ## 3. Core Dyadic-Shell Cardinality Bound & Harmonic Convergence (`0` Extra Axioms) -/

private lemma nat_log_two_eq_of_mem_dyadic {K y : ℕ} (hlo : 2 ^ K ≤ y) (hhi : y < 2 ^ (K + 1)) :
    Nat.log 2 y = K := by
  apply le_antisymm
  · rw [← Nat.lt_add_one_iff]
    exact (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by
      have := Nat.pow_pos (by decide : 0 < 2) (n := K); omega)).mpr hhi
  · exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by
      have := Nat.pow_pos (by decide : 0 < 2) (n := K); omega)).mpr hlo

theorem nonperiodic_orbit_dyadic_shell_card_bound {x₀ : ℕ} (hx : 1 ≤ x₀)
    (hinj : Function.Injective (fun n : ℕ => collatzShortcut^[n] x₀)) :
    ∃ C_ε : ℝ, 0 < C_ε ∧
      ∀ (N K : ℕ), 4 ≤ K →
        let M_K : ℝ := Real.exp (C_ε * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ))
        let S_K := (Finset.range N).filter (fun n =>
          2 ^ K ≤ collatzShortcut^[n] x₀ ∧ collatzShortcut^[n] x₀ < 2 ^ (K + 1))
        (S_K.card : ℝ) ≤
          (2 : ℝ) ^ K * (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ)) +
          (M_K + 1) * ((5 * K + 1 : ℕ) : ℝ) := by
  obtain ⟨C_ε, hC_pos, hspec⟩ :=
    unconditional_collatz_exact_ergodic_stopping_upper_bound (1 / 10) (by norm_num)
  dsimp only at hspec
  rcases hspec with ⟨hshell, _, _, _⟩
  refine ⟨C_ε, hC_pos, fun N K hK => ?_⟩
  intro M_K S_K
  let α : ℝ := 2 / (2 - Real.log 3 / Real.log 2) + 1 / 10
  let f_ε : ℕ → ℝ := fun n => Real.exp (C_ε * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))
  let τ_ε : ℕ → ℕ := fun n => Nat.floor (α * (Nat.log 2 n : ℝ))
  let E_ε : Set ℕ := {n : ℕ | 1 ≤ n ∧ ∀ t ≤ τ_ε n, f_ε n < ((Nat.iterate collatzShortcut t n : ℕ) : ℝ)}
  let S_bad := S_K.filter (fun n => collatzShortcut^[n] x₀ ∈ E_ε)
  let S_good := S_K.filter (fun n => collatzShortcut^[n] x₀ ∉ E_ε)
  have hS_split : S_K.card = S_bad.card + S_good.card :=
    (Finset.card_filter_add_card_filter_not (s := S_K) (p := fun n => collatzShortcut^[n] x₀ ∈ E_ε)).symm
  have hbad_le : S_bad.card ≤ (dyadicShell E_ε K).card := by
    unfold dyadicShell
    refine Finset.card_le_card_of_injOn (fun n => collatzShortcut^[n] x₀)
      (fun n hn => ?_) (fun n₁ _ n₂ _ heq => hinj heq)
    have hn' := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
    have hKmem := (Finset.mem_filter.mp hn'.1).2
    have hm_set : collatzShortcut^[n] x₀ ∈ E_ε := hn'.2
    exact Finset.mem_coe.mpr (by convert Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hKmem, hm_set⟩)
  have hbad_R : (S_bad.card : ℝ) ≤
      (2 : ℝ) ^ K * (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ)) := by
    have hbad1 : (S_bad.card : ℝ) ≤ ((dyadicShell E_ε K).card : ℝ) := by exact_mod_cast hbad_le
    have hdens := hshell K hK
    unfold dyadicShellDensity at hdens
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)] at hdens
    linarith
  have hgood_hex : ∀ n ∈ S_good,
      ∃ r : ℕ, r < 5 * K + 1 ∧ collatzShortcut^[n + r] x₀ < Nat.floor M_K + 1 := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hKmem := (Finset.mem_filter.mp hn'.1).2
    have hy_pos : 1 ≤ collatzShortcut^[n] x₀ := collatzShortcut_iterate_pos n hx
    have hnotE : ¬ (1 ≤ collatzShortcut^[n] x₀ ∧
        ∀ t ≤ τ_ε (collatzShortcut^[n] x₀),
          f_ε (collatzShortcut^[n] x₀) < ((Nat.iterate collatzShortcut t (collatzShortcut^[n] x₀) : ℕ) : ℝ)) :=
      hn'.2
    have hex_t : ∃ t ≤ τ_ε (collatzShortcut^[n] x₀),
        ((Nat.iterate collatzShortcut t (collatzShortcut^[n] x₀) : ℕ) : ℝ) ≤
          f_ε (collatzShortcut^[n] x₀) := by
      by_contra hnone
      push Not at hnone
      exact hnotE ⟨hy_pos, hnone⟩
    rcases hex_t with ⟨r, hr_le, hr_val⟩
    have hlog_eq : Nat.log 2 (collatzShortcut^[n] x₀) = K :=
      nat_log_two_eq_of_mem_dyadic hKmem.1 hKmem.2
    have hr_lt_5K : r < 5 * K + 1 := by
      have hα_lt : α < 5 := ergodic_gamma_add_tenth_lt_five
      have hα_nn : 0 ≤ α := by
        have hden : 0 < 2 - Real.log 3 / Real.log 2 := by
          have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
          have hpow : (3 : ℝ) ^ 17 < (2 : ℝ) ^ 27 := by norm_num
          have hlog : 17 * Real.log 3 < 27 * Real.log 2 := by
            have hl := Real.log_lt_log (by positivity) hpow
            rwa [Real.log_pow, Real.log_pow] at hl
          have hratio : Real.log 3 / Real.log 2 < 27 / 17 :=
            (div_lt_iff₀ hl2).mpr (by linarith)
          linarith
        dsimp [α]; positivity
      have hmul_lt : α * (Nat.log 2 (collatzShortcut^[n] x₀) : ℝ) < ((5 * K + 1 : ℕ) : ℝ) := by
        rw [hlog_eq]
        have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        have h1 : α * (K : ℝ) ≤ 5 * (K : ℝ) := mul_le_mul_of_nonneg_right hα_lt.le hK_nn
        push_cast; linarith
      have hfl : τ_ε (collatzShortcut^[n] x₀) < 5 * K + 1 :=
        (Nat.floor_lt (by positivity)).mpr hmul_lt
      omega
    have hf_le_MK : f_ε (collatzShortcut^[n] x₀) ≤ M_K := by
      have hy_ge16 : (16 : ℝ) ≤ (collatzShortcut^[n] x₀ : ℝ) := by
        have h16 : 16 ≤ 2 ^ K := by
          calc 16 = 2 ^ 4 := by norm_num
            _ ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hK
        exact_mod_cast h16.trans hKmem.1
      have hy_lt : (collatzShortcut^[n] x₀ : ℝ) < (2 : ℝ) ^ (K + 1) := by exact_mod_cast hKmem.2
      have hlog_ge : 1 < Real.log (collatzShortcut^[n] x₀ : ℝ) := by
        have hexp_lt16 : Real.exp 1 < 16 := lt_trans exp_one_lt_four (by norm_num)
        have h1 : Real.exp 1 < (collatzShortcut^[n] x₀ : ℝ) := lt_of_lt_of_le hexp_lt16 hy_ge16
        have hl := Real.log_lt_log (Real.exp_pos 1) h1
        rwa [Real.log_exp] at hl
      have hlog_lt : Real.log (collatzShortcut^[n] x₀ : ℝ) < ((K + 1 : ℕ) : ℝ) * Real.log 2 := by
        have hl := Real.log_lt_log (by positivity) hy_lt
        rwa [Real.log_pow] at hl
      have hlog2_pos : 0 < Real.log (Real.log (collatzShortcut^[n] x₀ : ℝ)) :=
        Real.log_pos hlog_ge
      have hlog2_le : Real.log (Real.log (collatzShortcut^[n] x₀ : ℝ)) ≤
          Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2) :=
        Real.log_le_log (by linarith) hlog_lt.le
      have hsq_le : (Real.log (Real.log (collatzShortcut^[n] x₀ : ℝ))) ^ (2 : ℝ) ≤
          (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ) :=
        Real.rpow_le_rpow hlog2_pos.le hlog2_le (by norm_num)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq_le hC_pos.le)
    have hr_val' : ((collatzShortcut^[n + r] x₀ : ℕ) : ℝ) ≤ M_K := by
      have hadd : Nat.iterate collatzShortcut r (collatzShortcut^[n] x₀) = collatzShortcut^[n + r] x₀ := by
        rw [← Function.iterate_add_apply, add_comm r n]
      rw [← hadd]
      exact hr_val.trans hf_le_MK
    have hr_floor : collatzShortcut^[n + r] x₀ ≤ Nat.floor M_K :=
      (Nat.le_floor_iff (Real.exp_pos _).le).mpr hr_val'
    exact ⟨r, hr_lt_5K, by omega⟩
  let phi : ℕ → ℕ × ℕ := fun n =>
    if h : n ∈ S_good then
      let r := (hgood_hex n h).choose
      (collatzShortcut^[n + r] x₀, r)
    else (0, 0)
  have hmaps : Set.MapsTo phi (S_good : Set ℕ)
      ((Finset.range (Nat.floor M_K + 1) ×ˢ Finset.range (5 * K + 1) : Finset (ℕ × ℕ)) : Set _) := by
    intro n hn
    have hn' := Finset.mem_coe.mp hn
    simp only [phi, hn', ↓reduceDIte]
    have hsp := (hgood_hex n hn').choose_spec
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hsp.2, Finset.mem_range.mpr hsp.1⟩)
  have hinj_phi : Set.InjOn phi (S_good : Set ℕ) := by
    intro n₁ hn1 n₂ hn2 heq
    have hn1' := Finset.mem_coe.mp hn1
    have hn2' := Finset.mem_coe.mp hn2
    simp only [phi, hn1', hn2', ↓reduceDIte] at heq
    rw [Prod.mk.injEq] at heq
    have hr_eq : (hgood_hex n₁ hn1').choose = (hgood_hex n₂ hn2').choose := heq.2
    have hy_eq : collatzShortcut^[n₁ + (hgood_hex n₁ hn1').choose] x₀ =
        collatzShortcut^[n₂ + (hgood_hex n₁ hn1').choose] x₀ :=
      heq.1.trans (congrArg (fun k => collatzShortcut^[n₂ + k] x₀) hr_eq.symm)
    have hsum_eq := hinj hy_eq
    omega
  have hgood_card : S_good.card ≤ (Nat.floor M_K + 1) * (5 * K + 1) := by
    have hle := Finset.card_le_card_of_injOn phi hmaps hinj_phi
    simpa [Finset.card_product, Finset.card_range] using hle
  have hgood_R : (S_good.card : ℝ) ≤ (M_K + 1) * ((5 * K + 1 : ℕ) : ℝ) := by
    have h1 : (S_good.card : ℝ) ≤ ((Nat.floor M_K + 1 : ℕ) : ℝ) * ((5 * K + 1 : ℕ) : ℝ) := by
      exact_mod_cast hgood_card
    have hfl_le : (Nat.floor M_K : ℝ) ≤ M_K := Nat.floor_le (Real.exp_pos _).le
    have hfl1 : ((Nat.floor M_K + 1 : ℕ) : ℝ) ≤ M_K + 1 := by push_cast; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hfl1 (Nat.cast_nonneg _))
  have htot : (S_K.card : ℝ) = (S_bad.card : ℝ) + (S_good.card : ℝ) := by exact_mod_cast hS_split
  linarith

private lemma nonperiodic_shortcut_orbit_log_pow_harmonic_summable {x₀ : ℕ} (hx : 1 ≤ x₀)
    (hinj : Function.Injective (fun n : ℕ => collatzShortcut^[n] x₀)) (p : ℕ) :
    Summable (fun n : ℕ => (Real.log ((collatzShortcut^[n] x₀ : ℕ) : ℝ)) ^ p /
        ((collatzShortcut^[n] x₀ : ℕ) : ℝ)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      ∑ n ∈ Finset.range N, (Real.log ((collatzShortcut^[n] x₀ : ℕ) : ℝ)) ^ p /
        ((collatzShortcut^[n] x₀ : ℕ) : ℝ) ≤ C := by
  obtain ⟨C_ε, hC_pos, hshell_bd⟩ := nonperiodic_orbit_dyadic_shell_card_bound hx hinj
  let g_bad : ℕ → ℝ := fun K =>
    (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p * (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ))
  let g_good : ℕ → ℝ := fun K =>
    (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
      ((Real.exp (C_ε * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) + 1) *
        ((5 * K + 1 : ℕ) : ℝ) / (2 : ℝ) ^ K)
  have hg_bad_sum : Summable g_bad := bad_shell_log_pow_density_summable p
  have hg_good_sum : Summable g_good :=
    good_shell_log_pow_quasi_polylog_div_two_pow_summable C_ε hC_pos p
  let C_bound : ℝ := 16 * (Real.log 16) ^ p + (∑' K : ℕ, g_bad K) + (∑' K : ℕ, g_good K) + 1
  have hC_bound_pos : 0 < C_bound := by
    have hlog16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    have hb : 0 ≤ ∑' K : ℕ, g_bad K := tsum_nonneg (fun _ => by positivity)
    have hg : 0 ≤ ∑' K : ℕ, g_good K := tsum_nonneg (fun _ => by positivity)
    dsimp [C_bound]; positivity
  have hterm_nn : ∀ n : ℕ,
      0 ≤ (Real.log ((collatzShortcut^[n] x₀ : ℕ) : ℝ)) ^ p / ((collatzShortcut^[n] x₀ : ℕ) : ℝ) := by
    intro n
    have hy1 : (1 : ℝ) ≤ (collatzShortcut^[n] x₀ : ℝ) := by
      exact_mod_cast collatzShortcut_iterate_pos n hx
    have hlog_nn : 0 ≤ Real.log ((collatzShortcut^[n] x₀ : ℕ) : ℝ) := Real.log_nonneg hy1
    positivity
  have hrange_le : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, (Real.log ((collatzShortcut^[n] x₀ : ℕ) : ℝ)) ^ p /
        ((collatzShortcut^[n] x₀ : ℕ) : ℝ) ≤ C_bound := by
    intro N
    let maxVal := (Finset.range N).sup (fun n => collatzShortcut^[n] x₀)
    let Kmax := Nat.log 2 maxVal + 1
    let S_low := (Finset.range N).filter (fun n => collatzShortcut^[n] x₀ < 16)
    let S_sh : ℕ → Finset ℕ := fun K => (Finset.range N).filter (fun n =>
      2 ^ K ≤ collatzShortcut^[n] x₀ ∧ collatzShortcut^[n] x₀ < 2 ^ (K + 1))
    have hpart : (Finset.range N : Finset ℕ) = S_low ∪ (Finset.Ico 4 Kmax).biUnion S_sh := by
      ext n; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ico,
        Finset.mem_range, S_low, S_sh]
      refine ⟨fun hn => ?_, fun h => ?_⟩
      · by_cases hlt16 : collatzShortcut^[n] x₀ < 16
        · exact Or.inl ⟨hn, hlt16⟩
        · right
          let K := Nat.log 2 (collatzShortcut^[n] x₀)
          have hy_pos : 0 < collatzShortcut^[n] x₀ := collatzShortcut_iterate_pos n hx
          have hK4 : 4 ≤ K := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hy_pos.ne').mpr (by omega)
          have hle_max : collatzShortcut^[n] x₀ ≤ maxVal :=
            Finset.le_sup (f := fun m => collatzShortcut^[m] x₀) (Finset.mem_range.mpr hn)
          have hK_lt : K < Kmax := by
            have hmono := Nat.log_mono_right (b := 2) hle_max
            dsimp [K, Kmax]; omega
          exact ⟨K, ⟨hK4, hK_lt⟩, hn, Nat.pow_log_le_self 2 hy_pos.ne',
            Nat.lt_pow_succ_log_self (by decide : 1 < 2) _⟩
      · rcases h with ⟨hn, _⟩ | ⟨_, _, hn, _⟩ <;> exact hn
    have hdisj_low : Disjoint S_low ((Finset.Ico 4 Kmax).biUnion S_sh) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      have h16 := (Finset.mem_filter.mp hn1).2
      rcases Finset.mem_biUnion.mp hn2 with ⟨K, hK, hnK⟩
      have hK4 : 4 ≤ K := (Finset.mem_Ico.mp hK).1
      have hlo := (Finset.mem_filter.mp hnK).2.1
      have h2K : 16 ≤ 2 ^ K := calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hK4
      omega
    have hdisj_sh : Set.PairwiseDisjoint (Finset.Ico 4 Kmax : Set ℕ) S_sh := by
      intro K₁ _ K₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      have h1 := (Finset.mem_filter.mp hn1).2
      have h2 := (Finset.mem_filter.mp hn2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpow : 2 ^ (K₁ + 1) ≤ 2 ^ K₂ := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · have hpow : 2 ^ (K₂ + 1) ≤ 2 ^ K₁ := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    have hsum_eq :
        ∑ n ∈ Finset.range N, (Real.log ((collatzShortcut^[n] x₀ : ℕ) : ℝ)) ^ p /
            ((collatzShortcut^[n] x₀ : ℕ) : ℝ) =
          ∑ n ∈ S_low, (Real.log ((collatzShortcut^[n] x₀ : ℕ) : ℝ)) ^ p /
              ((collatzShortcut^[n] x₀ : ℕ) : ℝ) +
            ∑ K ∈ Finset.Ico 4 Kmax, ∑ n ∈ S_sh K,
              (Real.log ((collatzShortcut^[n] x₀ : ℕ) : ℝ)) ^ p /
                ((collatzShortcut^[n] x₀ : ℕ) : ℝ) := by
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hdisj_low, Finset.sum_biUnion hdisj_sh]
    have hlow_le : ∑ n ∈ S_low, (Real.log ((collatzShortcut^[n] x₀ : ℕ) : ℝ)) ^ p /
        ((collatzShortcut^[n] x₀ : ℕ) : ℝ) ≤ 16 * (Real.log 16) ^ p := by
      have hcard_low : S_low.card ≤ 16 := by
        have hmaps : Set.MapsTo (fun n => collatzShortcut^[n] x₀) (S_low : Set ℕ)
            ((Finset.range 16 : Finset ℕ) : Set ℕ) := fun n hn => by
          have h16 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr h16)
        have hle := Finset.card_le_card_of_injOn (fun n => collatzShortcut^[n] x₀) hmaps
          (fun n₁ _ n₂ _ heq => hinj heq)
        simpa [Finset.card_range] using hle
      have hterm : ∑ n ∈ S_low, (Real.log ((collatzShortcut^[n] x₀ : ℕ) : ℝ)) ^ p /
          ((collatzShortcut^[n] x₀ : ℕ) : ℝ) ≤ (S_low.card : ℝ) * (Real.log 16) ^ p := by
        calc ∑ n ∈ S_low, (Real.log ((collatzShortcut^[n] x₀ : ℕ) : ℝ)) ^ p /
              ((collatzShortcut^[n] x₀ : ℕ) : ℝ)
            ≤ ∑ _n ∈ S_low, (Real.log 16) ^ p := Finset.sum_le_sum fun n hn => by
                have hy1 : (1 : ℝ) ≤ (collatzShortcut^[n] x₀ : ℝ) := by
                  exact_mod_cast collatzShortcut_iterate_pos n hx
                have hy_lt : (collatzShortcut^[n] x₀ : ℝ) ≤ 16 := by
                  exact_mod_cast (Finset.mem_filter.mp hn).2.le
                have hlog_le : Real.log ((collatzShortcut^[n] x₀ : ℕ) : ℝ) ≤ Real.log 16 :=
                  Real.log_le_log (by positivity) hy_lt
                have hlog_nn : 0 ≤ Real.log ((collatzShortcut^[n] x₀ : ℕ) : ℝ) := Real.log_nonneg hy1
                have hpow_le : (Real.log ((collatzShortcut^[n] x₀ : ℕ) : ℝ)) ^ p ≤ (Real.log 16) ^ p :=
                  pow_le_pow_left₀ hlog_nn hlog_le p
                exact (div_le_self (by positivity) hy1).trans hpow_le
          _ = (S_low.card : ℝ) * (Real.log 16) ^ p := by rw [Finset.sum_const, nsmul_eq_mul]
      have hcR : (S_low.card : ℝ) ≤ 16 := by exact_mod_cast hcard_low
      exact hterm.trans (mul_le_mul_of_nonneg_right hcR (by positivity))
    have hsh_le : ∀ K ∈ Finset.Ico 4 Kmax,
        ∑ n ∈ S_sh K, (Real.log ((collatzShortcut^[n] x₀ : ℕ) : ℝ)) ^ p /
            ((collatzShortcut^[n] x₀ : ℕ) : ℝ) ≤ g_bad K + g_good K := by
      intro K hKmem
      have hK4 : 4 ≤ K := (Finset.mem_Ico.mp hKmem).1
      have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      have hterm : ∑ n ∈ S_sh K, (Real.log ((collatzShortcut^[n] x₀ : ℕ) : ℝ)) ^ p /
            ((collatzShortcut^[n] x₀ : ℕ) : ℝ) ≤
          (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p * (((S_sh K).card : ℝ) / (2 : ℝ) ^ K) := by
        calc ∑ n ∈ S_sh K, (Real.log ((collatzShortcut^[n] x₀ : ℕ) : ℝ)) ^ p /
              ((collatzShortcut^[n] x₀ : ℕ) : ℝ)
            ≤ ∑ _n ∈ S_sh K, (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p / (2 : ℝ) ^ K :=
                Finset.sum_le_sum fun n hn => by
                  have hmem := (Finset.mem_filter.mp hn).2
                  have hlo : (2 : ℝ) ^ K ≤ (collatzShortcut^[n] x₀ : ℝ) := by exact_mod_cast hmem.1
                  have hhi : (collatzShortcut^[n] x₀ : ℝ) < (2 : ℝ) ^ (K + 1) := by exact_mod_cast hmem.2
                  have hy_pos : (0 : ℝ) < (collatzShortcut^[n] x₀ : ℝ) := by
                    exact_mod_cast collatzShortcut_iterate_pos n hx
                  have hlog_nn : 0 ≤ Real.log ((collatzShortcut^[n] x₀ : ℕ) : ℝ) := by
                    apply Real.log_nonneg; exact_mod_cast collatzShortcut_iterate_pos n hx
                  have hlog_le : Real.log ((collatzShortcut^[n] x₀ : ℕ) : ℝ) ≤
                      ((K + 1 : ℕ) : ℝ) * Real.log 2 := by
                    have hl := Real.log_lt_log hy_pos hhi
                    rw [Real.log_pow] at hl
                    exact hl.le
                  have hpow_le : (Real.log ((collatzShortcut^[n] x₀ : ℕ) : ℝ)) ^ p ≤
                      (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p := pow_le_pow_left₀ hlog_nn hlog_le p
                  exact div_le_div₀ (by positivity) hpow_le h2K_pos hlo
          _ = (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p * (((S_sh K).card : ℝ) / (2 : ℝ) ^ K) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hbd := div_le_div_of_nonneg_right (hshell_bd N K hK4) h2K_pos.le
      have hmul := mul_le_mul_of_nonneg_left hbd
        (show 0 ≤ (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p by positivity)
      have hrew : (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
          (((2 : ℝ) ^ K * (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ)) +
            (Real.exp (C_ε * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) + 1) *
              ((5 * K + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ K) = g_bad K + g_good K := by
        dsimp [g_bad, g_good]
        field_simp [h2K_pos.ne']
      exact hterm.trans (hmul.trans_eq hrew)
    have hsum_sh_le :
        ∑ K ∈ Finset.Ico 4 Kmax, ∑ n ∈ S_sh K,
            (Real.log ((collatzShortcut^[n] x₀ : ℕ) : ℝ)) ^ p / ((collatzShortcut^[n] x₀ : ℕ) : ℝ) ≤
          (∑' K : ℕ, g_bad K) + (∑' K : ℕ, g_good K) := by
      calc ∑ K ∈ Finset.Ico 4 Kmax, ∑ n ∈ S_sh K,
            (Real.log ((collatzShortcut^[n] x₀ : ℕ) : ℝ)) ^ p / ((collatzShortcut^[n] x₀ : ℕ) : ℝ)
          ≤ ∑ K ∈ Finset.Ico 4 Kmax, (g_bad K + g_good K) := Finset.sum_le_sum hsh_le
        _ = (∑ K ∈ Finset.Ico 4 Kmax, g_bad K) + (∑ K ∈ Finset.Ico 4 Kmax, g_good K) :=
            Finset.sum_add_distrib
        _ ≤ (∑' K : ℕ, g_bad K) + (∑' K : ℕ, g_good K) :=
            add_le_add (hg_bad_sum.sum_le_tsum (Finset.Ico 4 Kmax) (fun _ _ => by positivity))
              (hg_good_sum.sum_le_tsum (Finset.Ico 4 Kmax) (fun _ _ => by positivity))
    rw [hsum_eq]
    dsimp [C_bound]
    linarith
  exact ⟨summable_of_sum_range_le hterm_nn hrange_le, C_bound, hC_bound_pos, hrange_le⟩

/-- **Principal Declaration (`Track 84A`): Unconditional Shortcut Orbit Harmonic Convergence:**
Every non-periodic `collatzShortcut` orbit (`Function.Injective (fun n => collatzShortcut^[n] x₀)`)
has convergent reciprocal series `∑_{n=0}^∞ 1 / collatzShortcut^[n] x₀ < ∞`. -/
theorem unconditional_nonperiodic_shortcut_orbit_harmonic_convergence {x₀ : ℕ} (hx : 1 ≤ x₀)
    (hinj : Function.Injective (fun n : ℕ => collatzShortcut^[n] x₀)) :
    Summable (fun n : ℕ => (1 : ℝ) / ((collatzShortcut^[n] x₀ : ℕ) : ℝ)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      ∑ n ∈ Finset.range N, (1 : ℝ) / ((collatzShortcut^[n] x₀ : ℕ) : ℝ) ≤ C := by
  simpa using nonperiodic_shortcut_orbit_log_pow_harmonic_summable hx hinj 0

/-- **Principal Declaration (`Track 84A`): Unconditional Tier 3C Stage 1 Syracuse Harmonic Convergence:**
Every non-periodic odd Syracuse orbit `u : ℕ → ℕ` unconditionally satisfies
`Summable (fun t => 1 / u(t))` and `∃ C > 0, ∀ M, ∑_{t ∈ [1, M]} 1 / u(t) ≤ C`,
resolving Tier 3C Stage 1 with zero extra hypotheses. -/
theorem unconditional_nonperiodic_syracuse_orbit_harmonic_convergence {u : ℕ → ℕ}
    (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1)
    (hinj : Function.Injective u)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + 1) :
    Summable (fun t : ℕ => (1 : ℝ) / (u t : ℝ)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C := by
  obtain ⟨idx, hstrict, hemb, hinj_sc⟩ := syracuse_orbit_embeds_strictMono_into_shortcut hodd hinj hstep
  obtain ⟨hsumm, C, hC_pos, hbd⟩ :=
    unconditional_nonperiodic_shortcut_orbit_harmonic_convergence (hodd 0).1 hinj_sc
  have hsumm_u : Summable (fun t : ℕ => (1 : ℝ) / (u t : ℝ)) := by
    have hcomp := hsumm.comp_injective hstrict.injective
    refine Summable.congr hcomp fun t => ?_
    simp [Function.comp_apply, hemb t]
  have hC_bd : ∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C := by
    intro M
    let N := idx M + 1
    have hsub : Finset.image idx (Finset.Icc 1 M) ⊆ Finset.range N := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      have ht_le := (Finset.mem_Icc.mp ht).2
      exact Finset.mem_range.mpr (by have := hstrict.monotone ht_le; dsimp [N]; omega)
    calc ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ)
        = ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / ((collatzShortcut^[idx t] (u 0) : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun t _ => ?_; rw [hemb t]
      _ = ∑ n ∈ Finset.image idx (Finset.Icc 1 M), (1 : ℝ) / ((collatzShortcut^[n] (u 0) : ℕ) : ℝ) := by
            symm; exact Finset.sum_image fun a _ b _ hab => hstrict.injective hab
      _ ≤ ∑ n ∈ Finset.range N, (1 : ℝ) / ((collatzShortcut^[n] (u 0) : ℕ) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ C := hbd N
  exact ⟨hsumm_u, C, hC_pos, hC_bd⟩

/-- **Principal Declaration (`Track 84A`): Log-Power Reciprocal Summability:**
For every non-periodic Syracuse orbit `u` and every `p : ℕ`,
`∑_{t=0}^∞ (log u(t))^p / u(t) < ∞` unconditionally. -/
theorem unconditional_nonperiodic_syracuse_orbit_log_power_harmonic_convergence {u : ℕ → ℕ}
    (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1)
    (hinj : Function.Injective u)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + 1)
    (p : ℕ) :
    Summable (fun t : ℕ => (Real.log (u t : ℝ)) ^ p / (u t : ℝ)) := by
  obtain ⟨idx, hstrict, hemb, hinj_sc⟩ := syracuse_orbit_embeds_strictMono_into_shortcut hodd hinj hstep
  obtain ⟨hsumm, _⟩ := nonperiodic_shortcut_orbit_log_pow_harmonic_summable (hodd 0).1 hinj_sc p
  have hcomp := hsumm.comp_injective hstrict.injective
  refine Summable.congr hcomp fun t => ?_
  simp [Function.comp_apply, hemb t]

/-- **Bonus Tier 3A Corollary (`periodic_cycle_superpoly_shell_forced_into_ergodic_exceptional_set`):**
For any periodic `collatzShortcut` orbit with minimum `x_min ≥ 3`, every point of the orbit
lying in a dyadic shell `[2^K, 2^(K+1))` (`K ≥ 4`) whose quasi-polylogarithmic target
`M(K)` sits strictly below `x_min` must belong to `E_ε`. -/
theorem periodic_cycle_superpoly_shell_forced_into_ergodic_exceptional_set :
    ∃ C_ε : ℝ, 0 < C_ε ∧
      let α : ℝ := 2 / (2 - Real.log 3 / Real.log 2) + 1 / 10
      let f_ε : ℕ → ℝ := fun n => Real.exp (C_ε * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))
      let τ_ε : ℕ → ℕ := fun n => Nat.floor (α * (Nat.log 2 n : ℝ))
      let E_ε : Set ℕ := {n : ℕ | 1 ≤ n ∧ ∀ t ≤ τ_ε n, f_ε n < ((Nat.iterate collatzShortcut t n : ℕ) : ℝ)}
      (∀ K : ℕ, 4 ≤ K →
        dyadicShellDensity E_ε K ≤ (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ))) ∧
      ∀ {S x_min : ℕ}, 1 ≤ S → 3 ≤ x_min →
        collatzShortcut^[S] x_min = x_min →
        (∀ t : ℕ, x_min ≤ collatzShortcut^[t] x_min) →
        ∀ K t : ℕ, 4 ≤ K →
          Real.exp (C_ε * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) < (x_min : ℝ) →
          2 ^ K ≤ collatzShortcut^[t] x_min → collatzShortcut^[t] x_min < 2 ^ (K + 1) →
          collatzShortcut^[t] x_min ∈ E_ε := by
  obtain ⟨C_ε, hC_pos, hspec⟩ :=
    unconditional_collatz_exact_ergodic_stopping_upper_bound (1 / 10) (by norm_num)
  dsimp only at hspec
  rcases hspec with ⟨hshell, _, _, _⟩
  refine ⟨C_ε, hC_pos, hshell, ?_⟩
  intro S x_min _ hx_min _ hmin K t hK hMK hlo hhi
  have hy_pos : 1 ≤ collatzShortcut^[t] x_min := by have := hmin t; omega
  refine ⟨hy_pos, fun r _ => ?_⟩
  have h16 : (16 : ℝ) ≤ (collatzShortcut^[t] x_min : ℝ) := by
    have h2K : 16 ≤ 2 ^ K := calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hK
    exact_mod_cast h2K.trans hlo
  have hlog_ge : 1 < Real.log (collatzShortcut^[t] x_min : ℝ) := by
    have hexp_lt16 : Real.exp 1 < 16 := lt_trans exp_one_lt_four (by norm_num)
    have h1 : Real.exp 1 < (collatzShortcut^[t] x_min : ℝ) := lt_of_lt_of_le hexp_lt16 h16
    have hl := Real.log_lt_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at hl
  have hlog_lt : Real.log (collatzShortcut^[t] x_min : ℝ) < ((K + 1 : ℕ) : ℝ) * Real.log 2 := by
    have hy_lt : (collatzShortcut^[t] x_min : ℝ) < (2 : ℝ) ^ (K + 1) := by exact_mod_cast hhi
    have hl := Real.log_lt_log (by positivity) hy_lt
    rwa [Real.log_pow] at hl
  have hsq_le : (Real.log (Real.log (collatzShortcut^[t] x_min : ℝ))) ^ (2 : ℝ) ≤
      (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ) :=
    Real.rpow_le_rpow (Real.log_pos hlog_ge).le
      (Real.log_le_log (by linarith) hlog_lt.le) (by norm_num)
  have hf_le : Real.exp (C_ε * (Real.log (Real.log (collatzShortcut^[t] x_min : ℝ))) ^ (2 : ℝ)) ≤
      Real.exp (C_ε * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq_le hC_pos.le)
  have hmin_r : (x_min : ℝ) ≤ ((Nat.iterate collatzShortcut r (collatzShortcut^[t] x_min) : ℕ) : ℝ) := by
    have hadd : Nat.iterate collatzShortcut r (collatzShortcut^[t] x_min) = collatzShortcut^[t + r] x_min := by
      rw [← Function.iterate_add_apply, add_comm r t]
    rw [hadd]
    exact_mod_cast hmin (t + r)
  exact (hf_le.trans_lt hMK).trans_le hmin_r

end PostTaoBridge.UnconditionalNonperiodicOrbitHarmonicConvergenceCore

/- APAF Bioinformatics | UnconditionalNonperiodicOrbitHarmonicConvergenceCore.lean | Approved | 2026-12-26 -/
