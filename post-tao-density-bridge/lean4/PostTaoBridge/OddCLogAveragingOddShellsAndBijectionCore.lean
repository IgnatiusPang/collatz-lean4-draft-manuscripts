/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PostTaoBridge.OddCLogAveragingPassOptBase

/-!
# Odd-`c` Log-Averaging Odd-Shell Reduction & Syracuse Bijection (`1A-ii` Phase 1 / `#250`)

Completes Layer 0B (`LogAveragingOddShells.lean`), Layer 0C (`TaoTheorem13Harmonic.lean`), and
Layer 1A (`FirstPassageBijection.lean`) for every odd `c ≥ 1` (`3 ∤ c` for the `mulOddCEquiv`
form of `backward_syracuse_bijection_odd_c`), reusing `#229`, `#231`, `#236`, and
`DyadicShellNaturalDensity` without duplication.

Honest scope: `collatz_conjecture_closed = false`. The remaining `11` internal `FirstPassage*`
files stay isolated behind `SyracuseFirstPassageStabilizationC c`.
-/

namespace PostTaoBridge.OddCLogAveragingOddShellsAndBijectionCore

open scoped BigOperators Classical
open Filter
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCLogAveragingPassOptBase

noncomputable section

/-! ## 1. Harmonic-Shell & Arithmetic-Progression Bounds (`c`-Invariant) -/

private theorem log_step_sandwich (n : ℕ) (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ∧
    Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  constructor
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hn_pos h1_pos)
    have hinv : Real.log ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) = -Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
      rw [← Real.log_inv, inv_div]
    have hd : 1 - (n : ℝ) / ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ)⁻¹ := by
      push_cast; field_simp [h1_pos.ne']; ring
    linarith
  · have hlog := Real.log_le_sub_one_of_pos (div_pos h1_pos hn_pos)
    have hd : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = (n : ℝ)⁻¹ := by
      push_cast; field_simp [hn_pos.ne']; ring
    linarith

private theorem sum_Ico_succ_inv_le_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico (a + 1) (b + 1), (n : ℝ)⁻¹ ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    simp [div_self ha_pos.ne']
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top (by omega : a + 1 ≤ b + 1)]
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb1_pos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
    have hm := Real.log_mul (div_pos hb_pos ha_pos).ne' (div_pos hb1_pos hb_pos).ne'
    rw [show ((b : ℝ) / (a : ℝ)) * (((b + 1 : ℕ) : ℝ) / (b : ℝ)) = ((b + 1 : ℕ) : ℝ) / (a : ℝ) by
      field_simp [ha_pos.ne', hb_pos.ne']] at hm
    linarith [(log_step_sandwich b (by omega)).1]

theorem sum_Ico_inv_le_log_add {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (n : ℝ)⁻¹ ≤ Real.log ((b : ℝ) / (a : ℝ)) + (a : ℝ)⁻¹ := by
  have hsplit : Finset.Ico a (b + 1) = insert a (Finset.Ico (a + 1) (b + 1)) := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hsub : ∑ n ∈ Finset.Ico a b, (n : ℝ)⁻¹ ≤ ∑ n ∈ Finset.Ico a (b + 1), (n : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (Nat.le_succ b))
      (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [hsplit, Finset.sum_insert (by simp)] at hsub
  linarith [sum_Ico_succ_inv_le_log ha hab]

theorem sum_Ico_inv_ge_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log ((b : ℝ) / (a : ℝ)) ≤ ∑ n ∈ Finset.Ico a b, (n : ℝ)⁻¹ := by
  induction b, hab using Nat.le_induction with
  | base =>
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    simp [div_self ha_pos.ne']
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab]
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb1_pos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
    have hm := Real.log_mul (div_pos hb_pos ha_pos).ne' (div_pos hb1_pos hb_pos).ne'
    rw [show ((b : ℝ) / (a : ℝ)) * (((b + 1 : ℕ) : ℝ) / (b : ℝ)) = ((b + 1 : ℕ) : ℝ) / (a : ℝ) by
      field_simp [ha_pos.ne', hb_pos.ne']] at hm
    linarith [(log_step_sandwich b (by omega)).2]

theorem log_le_logNorm {N : ℕ} (hN : 1 ≤ N) : Real.log (N : ℝ) ≤ logNorm N := by
  have h1 := sum_Ico_inv_ge_log (a := 1) (b := N + 1) le_rfl (by omega)
  have hlog : Real.log (N : ℝ) ≤ Real.log (((N + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) := by
    simp only [Nat.cast_one, div_one]
    exact Real.log_le_log (Nat.cast_pos.mpr hN) (by exact_mod_cast Nat.le_succ N)
  have heq : ∑ n ∈ Finset.Ico 1 (N + 1), (n : ℝ)⁻¹ = logNorm N := by
    unfold logNorm; exact Finset.sum_congr rfl fun n _ => by simp [one_div]
  linarith

theorem logNorm_le_one_add_log {N : ℕ} (hN : 1 ≤ N) : logNorm N ≤ 1 + Real.log (N : ℝ) := by
  have hsplit : Finset.Ico 1 (N + 1) = insert 1 (Finset.Ico 2 (N + 1)) := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have heq : logNorm N = 1 + ∑ n ∈ Finset.Ico 2 (N + 1), (n : ℝ)⁻¹ := by
    unfold logNorm; rw [hsplit, Finset.sum_insert (by simp)]; simp only [Nat.cast_one, div_one, one_div]
  have hbd := sum_Ico_succ_inv_le_log (a := 1) (b := N) le_rfl hN
  simp only [Nat.cast_one, div_one] at hbd; linarith

private theorem oddShell_nat_sandwich (a b : ℕ) (ha : 2 ≤ a) (hgap : a + 4 ≤ b) :
    let S : Finset ℕ := (Finset.Ico a b).filter (fun n => n % 2 = 1)
    let W : ℝ := ∑ n ∈ S, (n : ℝ)⁻¹
    ∑ n ∈ Finset.Ico (a + 1) (b - 1), (n : ℝ)⁻¹ ≤ 2 * W ∧
      2 * W ≤ (∑ n ∈ Finset.Ico a b, (n : ℝ)⁻¹) + 2 * (a : ℝ)⁻¹ := by
  intro S W
  have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ)⁻¹ := fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  constructor
  · let O := (Finset.Ico (a + 1) (b - 1)).filter (fun n => n % 2 = 1)
    let E := (Finset.Ico (a + 1) (b - 1)).filter (fun n => n % 2 = 0)
    have hdisj : Disjoint O E := Finset.disjoint_left.mpr fun n h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion : O ∪ E = Finset.Ico (a + 1) (b - 1) := by
      ext n; simp only [O, E, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨fun h => h.elim And.left And.left, fun h => by
        by_cases hm : n % 2 = 1 <;> [exact Or.inl ⟨h, hm⟩; exact Or.inr ⟨h, by omega⟩]⟩
    have hO : ∑ n ∈ O, (n : ℝ)⁻¹ ≤ W := Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => by
      have ⟨h1, h2⟩ := Finset.mem_filter.mp hn; have := Finset.mem_Ico.mp h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, h2⟩) (fun _ _ _ => hnn _)
    have hE : ∑ n ∈ E, (n : ℝ)⁻¹ ≤ W := by
      have himg : E ⊆ S.image Nat.succ := fun n hn => by
        have ⟨h1, h2⟩ := Finset.mem_filter.mp hn; have := Finset.mem_Ico.mp h1
        exact Finset.mem_image.mpr ⟨n - 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩, by omega⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => hnn _)).trans <|
        (Finset.sum_image fun _ _ _ _ h => Nat.succ_inj.mp h).trans_le <|
          Finset.sum_le_sum fun k hk => inv_anti₀
            (Nat.cast_pos.mpr (by have := Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1; omega))
            (by exact_mod_cast Nat.le_succ k)
    rw [← hunion, Finset.sum_union hdisj]; linarith
  · let T := S.filter (fun k => a + 1 ≤ k)
    let T' := T.image (fun k => k - 1)
    have hdisj : Disjoint T T' := Finset.disjoint_left.mpr fun n h1 h2 => by
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      rcases Finset.mem_image.mp h2 with ⟨k, hk, rfl⟩
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
      have := (Finset.mem_filter.mp hk).2; omega
    have hunion : T ∪ T' ⊆ Finset.Ico a b := fun n hn => by
      rcases Finset.mem_union.mp hn with h1 | h2
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
      · rcases Finset.mem_image.mp h2 with ⟨k, hk, rfl⟩
        have ⟨h1, h2⟩ := Finset.mem_filter.mp hk; have := Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have himg : ∑ k ∈ T, (k : ℝ)⁻¹ ≤ ∑ n ∈ T', (n : ℝ)⁻¹ := by
      rw [Finset.sum_image fun x hx y hy hxy => by
        have := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
        have := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2; omega]
      exact Finset.sum_le_sum fun k hk => by
        have := (Finset.mem_filter.mp hk).2
        exact inv_anti₀ (by exact_mod_cast (by omega : 0 < k - 1)) (by exact_mod_cast (by omega : k - 1 ≤ k))
    have htail : 2 * ∑ k ∈ T, (k : ℝ)⁻¹ ≤ ∑ n ∈ Finset.Ico a b, (n : ℝ)⁻¹ := by
      calc 2 * ∑ k ∈ T, (k : ℝ)⁻¹ = ∑ k ∈ T, (k : ℝ)⁻¹ + ∑ k ∈ T, (k : ℝ)⁻¹ := by ring
        _ ≤ ∑ k ∈ T, (k : ℝ)⁻¹ + ∑ n ∈ T', (n : ℝ)⁻¹ := add_le_add le_rfl himg
        _ = ∑ n ∈ T ∪ T', (n : ℝ)⁻¹ := (Finset.sum_union hdisj).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hunion (fun _ _ _ => hnn _)
    have hsub : S ⊆ insert a T := fun k hk => by
      by_cases hka : k = a
      · exact Finset.mem_insert.mpr (Or.inl hka)
      · have := Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hk, by omega⟩))
    have hW : W ≤ (∑ k ∈ T, (k : ℝ)⁻¹) + (a : ℝ)⁻¹ := by
      calc W ≤ ∑ k ∈ insert a T, (k : ℝ)⁻¹ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hnn _)
        _ = (∑ k ∈ T, (k : ℝ)⁻¹) + (a : ℝ)⁻¹ := by
            rw [Finset.sum_insert (fun hm => by have := (Finset.mem_filter.mp hm).2; omega), add_comm]
    linarith

theorem oddShellWeight_bounds {Y α : ℝ} (hY : 2 ≤ Y) (hα : 1 < α)
    (hgap : ⌈Y⌉₊ + 4 ≤ ⌈Y ^ α⌉₊) :
    ((α - 1) * Real.log Y) / 2 - 4 / Y ≤ oddShellWeight Y α ∧
      oddShellWeight Y α ≤ ((α - 1) * Real.log Y) / 2 + 4 / Y := by
  let a : ℕ := ⌈Y⌉₊; let b : ℕ := ⌈Y ^ α⌉₊
  have ha_ge2 : 2 ≤ a := by exact_mod_cast le_trans hY (Nat.le_ceil Y)
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hY_pos : (0 : ℝ) < Y := by linarith
  have hYr_pos : (0 : ℝ) < Y ^ α := Real.rpow_pos_of_pos hY_pos α
  have hYa_ge : Y ≤ Y ^ α := by
    calc Y = Y ^ (1 : ℝ) := (Real.rpow_one Y).symm
      _ ≤ Y ^ α := Real.rpow_le_rpow_of_exponent_le (by linarith) hα.le
  have hlog_eq : Real.log (Y ^ α / Y) = (α - 1) * Real.log Y := by
    rw [Real.log_div hYr_pos.ne' hY_pos.ne', Real.log_rpow hY_pos]; ring
  have hsand := oddShell_nat_sandwich a b ha_ge2 hgap
  have hcY : (a : ℝ) < Y + 1 := Nat.ceil_lt_add_one hY_pos.le
  have hcb : (b : ℝ) < Y ^ α + 1 := Nat.ceil_lt_add_one hYr_pos.le
  have hlY : Y ≤ (a : ℝ) := Nat.le_ceil Y
  have hlYa : Y ^ α ≤ (b : ℝ) := Nat.le_ceil (Y ^ α)
  have hlo : Real.log ((b : ℝ) / (a : ℝ)) ≤ (α - 1) * Real.log Y + 2 * (1 / Y) := by
    have ha1 := (div_le_div_of_nonneg_right hcb.le ha_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hY_pos hlY)
    have hlog1 := Real.log_le_log (div_pos (by exact_mod_cast (by omega : 0 < b)) ha_pos) ha1
    rw [show (Y ^ α + 1) / Y = (Y ^ α / Y) * (1 + 1 / Y ^ α) by field_simp [hY_pos.ne', hYr_pos.ne'],
      Real.log_mul (div_pos hYr_pos hY_pos).ne' (by positivity), hlog_eq] at hlog1
    have hlog3 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / Y ^ α)
    linarith [one_div_le_one_div_of_le hY_pos hYa_ge, show (0 : ℝ) ≤ 1 / Y by positivity]
  have hhi : (α - 1) * Real.log Y - 4 * (1 / Y) ≤
      Real.log (((b - 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) := by
    have hbm1 : Y ^ α - 1 ≤ ((b - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]; linarith
    have hp : 0 < 1 - 1 / Y ^ α := by
      linarith [show 1 / Y ^ α ≤ 1 / 2 by rw [one_div_le_one_div hYr_pos (by norm_num)]; linarith]
    have hnum := (div_le_div_of_nonneg_right hbm1 (by positivity : (0 : ℝ) ≤ Y + 2)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity : (0 : ℝ) < ((a + 1 : ℕ) : ℝ))
        (by push_cast; linarith))
    have hlog1 := Real.log_le_log (div_pos (by linarith) (by positivity)) hnum
    rw [show (Y ^ α - 1) / (Y + 2) = (Y ^ α / Y) * ((1 - 1 / Y ^ α) * (Y / (Y + 2))) by
        field_simp [hY_pos.ne', hYr_pos.ne', (by positivity : Y + 2 ≠ 0)],
      Real.log_mul (div_pos hYr_pos hY_pos).ne' (mul_pos hp (div_pos hY_pos (by positivity))).ne',
      Real.log_mul hp.ne' (div_pos hY_pos (by positivity)).ne', hlog_eq] at hlog1
    have h1a : -(2 / Y ^ α) ≤ Real.log (1 - 1 / Y ^ α) := by
      have hrec := Real.log_le_sub_one_of_pos (inv_pos.mpr hp); rw [Real.log_inv] at hrec
      have hhalf : 1 / 2 ≤ 1 - 1 / Y ^ α := by
        linarith [show 1 / Y ^ α ≤ 1 / 2 by rw [one_div_le_one_div hYr_pos (by norm_num)]; linarith]
      have hinv : (1 - 1 / Y ^ α)⁻¹ - 1 ≤ 2 / Y ^ α := by
        rw [show (1 - 1 / Y ^ α)⁻¹ - 1 = (1 / Y ^ α) / (1 - 1 / Y ^ α) by
          rw [eq_div_iff hp.ne', sub_mul, inv_mul_cancel₀ hp.ne', one_mul]; ring,
          div_le_div_iff₀ hp hYr_pos]
        nlinarith [one_div_mul_cancel hYr_pos.ne']
      linarith
    have h1b : -(2 * (1 / Y)) ≤ Real.log (Y / (Y + 2)) := by
      have hrec := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < Y + 2) hY_pos)
      rw [show (Y + 2) / Y - 1 = 2 * (1 / Y) by field_simp [hY_pos.ne']; ring] at hrec
      rw [show Real.log ((Y + 2) / Y) = -Real.log (Y / (Y + 2)) by rw [← Real.log_inv, inv_div]] at hrec
      linarith
    have hinvY : 2 / Y ^ α ≤ 2 * (1 / Y) := by
      rw [show 2 / Y ^ α = 2 * (1 / Y ^ α) from div_eq_mul_one_div _ _]
      linarith [one_div_le_one_div_of_le hY_pos hYa_ge]
    linarith
  have ha_inv : (a : ℝ)⁻¹ ≤ 1 / Y := by rw [one_div]; exact inv_anti₀ hY_pos hlY
  have hlo_s : ∑ n ∈ Finset.Ico (a + 1) (b - 1), (n : ℝ)⁻¹ ≤ 2 * oddShellWeight Y α := hsand.1
  have hhi_s : 2 * oddShellWeight Y α ≤ (∑ n ∈ Finset.Ico a b, (n : ℝ)⁻¹) + 2 * (a : ℝ)⁻¹ := hsand.2
  have h0Y : (0 : ℝ) ≤ 1 / Y := by positivity
  rw [show (4 / Y : ℝ) = 4 * (1 / Y) by ring]
  exact ⟨by linarith [hlo_s, sum_Ico_inv_ge_log (a := a + 1) (b := b - 1) (by omega) (by omega)],
         by linarith [hhi_s, sum_Ico_inv_le_log_add (a := a) (b := b) (by omega) (by omega)]⟩

theorem sum_mod_step_inv_le {a b Q : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hQ : 1 ≤ Q) (r : ℕ) :
    ∑ n ∈ (Finset.Ico a b).filter (fun n => n % Q = r % Q), (n : ℝ)⁻¹ ≤
      (1 / (Q : ℝ)) * (Real.log ((b : ℝ) / (a : ℝ)) + 2 * (Q : ℝ) / (a : ℝ)) := by
  let S := (Finset.Ico a b).filter (fun n => n % Q = r % Q)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  by_cases hS : S.Nonempty
  · let n₀ : ℕ := S.min' hS
    have hn₀_mem : n₀ ∈ S := Finset.min'_mem S hS
    have hn₀_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hn₀_mem).1
    have hn₀_mod : n₀ % Q = r % Q := (Finset.mem_filter.mp hn₀_mem).2
    let M : ℕ := (b - n₀ - 1) / Q + 1
    have hsub : S ⊆ (Finset.range M).image (fun q => n₀ + Q * q) := fun n hn => by
      have hn_le := Finset.min'_le S n hn
      have := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
      obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hn_le).mp ((Finset.mem_filter.mp hn).2.trans hn₀_mod.symm).symm
      have hq_le : q ≤ (b - n₀ - 1) / Q := (Nat.le_div_iff_mul_le hQ).mpr (by rw [mul_comm]; omega)
      exact Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr (by omega), by omega⟩
    have hsum_le : ∑ n ∈ S, (n : ℝ)⁻¹ ≤ (n₀ : ℝ)⁻¹ + ∑ q ∈ Finset.Ico 1 M, ((n₀ + Q * q : ℕ) : ℝ)⁻¹ := by
      calc ∑ n ∈ S, (n : ℝ)⁻¹
          ≤ ∑ n ∈ (Finset.range M).image (fun q => n₀ + Q * q), (n : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = ∑ q ∈ Finset.range M, ((n₀ + Q * q : ℕ) : ℝ)⁻¹ :=
            Finset.sum_image fun _ _ _ _ h => Nat.mul_left_cancel hQ (add_left_cancel h)
        _ = _ := by
            have hM_pos : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
            rw [show Finset.range M = insert 0 (Finset.Ico 1 M) by
              ext q; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
              Finset.sum_insert (by simp), mul_zero, add_zero]
    let fLog : ℕ → ℝ := fun q => Real.log ((a + Q * q : ℕ) : ℝ)
    have htail : ∑ q ∈ Finset.Ico 1 M, ((n₀ + Q * q : ℕ) : ℝ)⁻¹ ≤ (1 / (Q : ℝ)) * Real.log ((b : ℝ) / (a : ℝ)) := by
      have hterm : ∀ q ∈ Finset.Ico 1 M, ((n₀ + Q * q : ℕ) : ℝ)⁻¹ ≤ (1 / (Q : ℝ)) * (fLog q - fLog (q - 1)) := by
        intro q hq; have hq1 := (Finset.mem_Ico.mp hq).1
        let u : ℝ := ((a + Q * (q - 1) : ℕ) : ℝ)
        let v : ℝ := ((a + Q * q : ℕ) : ℝ)
        have hu_pos : 0 < u := by positivity
        have hv_pos : 0 < v := by positivity
        have huv : v = u + (Q : ℝ) := by
          dsimp [u, v]; exact_mod_cast (by calc a + Q * q = a + Q * ((q - 1) + 1) := by rw [Nat.sub_add_cancel hq1]
            _ = a + Q * (q - 1) + Q := by rw [Nat.mul_add, mul_one]; ring)
        have hlog := Real.log_le_sub_one_of_pos (div_pos hu_pos hv_pos)
        rw [Real.log_div hu_pos.ne' hv_pos.ne', huv, show u / (u + Q) - 1 = -((Q : ℝ) / (u + Q)) by field_simp [(by linarith : u + Q ≠ 0)]; ring] at hlog
        rw [← huv] at hlog
        exact (inv_anti₀ hv_pos (by dsimp only [v]; exact_mod_cast Nat.add_le_add_right hn₀_ico.1 (Q * q))).trans
          (by rw [show v⁻¹ = (1 / (Q : ℝ)) * ((Q : ℝ) / v) by field_simp [hQ_pos.ne']]
              exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      have htele : ∑ q ∈ Finset.Ico 1 M, (fLog q - fLog (q - 1)) = fLog (M - 1) - fLog 0 := by
        have hbij : ∑ q ∈ Finset.Ico 1 M, (fLog q - fLog (q - 1)) = ∑ k ∈ Finset.range (M - 1), (fLog (k + 1) - fLog k) :=
          Finset.sum_bij (fun q _ => q - 1)
            (fun q hq => by have := Finset.mem_Ico.mp hq; exact Finset.mem_range.mpr (by omega))
            (fun q₁ h₁ q₂ h₂ h => by have := Finset.mem_Ico.mp h₁; have := Finset.mem_Ico.mp h₂; omega)
            (fun k hk => by have := Finset.mem_range.mp hk; exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩)
            (fun q hq => by
              have hq1 := (Finset.mem_Ico.mp hq).1
              change fLog q - fLog (q - 1) = fLog ((q - 1) + 1) - fLog (q - 1)
              rw [Nat.sub_add_cancel hq1])
        rw [hbij, Finset.sum_range_sub fLog (M - 1)]
      have hlast : a + Q * (M - 1) ≤ b := by
        have : Q * (M - 1) ≤ b - n₀ - 1 := by rw [show M - 1 = (b - n₀ - 1) / Q from Nat.add_sub_cancel _ 1, mul_comm]; exact Nat.div_mul_le_self _ _
        omega
      have hlog_bd : fLog (M - 1) - fLog 0 ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
        dsimp only [fLog]; simp only [mul_zero, add_zero]
        rw [← Real.log_div (Nat.cast_pos.mpr (by omega : 0 < a + Q * (M - 1))).ne' ha_pos.ne']
        exact Real.log_le_log (div_pos (Nat.cast_pos.mpr (by omega)) ha_pos)
          (div_le_div_of_nonneg_right (by exact_mod_cast hlast) ha_pos.le)
      exact (Finset.sum_le_sum hterm).trans (by rw [← Finset.mul_sum, htele]; exact mul_le_mul_of_nonneg_left hlog_bd (by positivity))
    have hn₀_inv : (n₀ : ℝ)⁻¹ ≤ (1 / (Q : ℝ)) * (2 * (Q : ℝ) / (a : ℝ)) := by
      have h1 := inv_anti₀ ha_pos (by exact_mod_cast hn₀_ico.1 : (a : ℝ) ≤ (n₀ : ℝ))
      rw [show (1 / (Q : ℝ)) * (2 * (Q : ℝ) / (a : ℝ)) = 2 * (a : ℝ)⁻¹ by field_simp [hQ_pos.ne', ha_pos.ne']]
      linarith [show (0 : ℝ) ≤ (a : ℝ)⁻¹ by positivity]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS; change ∑ n ∈ S, (n : ℝ)⁻¹ ≤ _; rw [hS, Finset.sum_empty]
    have := Real.log_nonneg ((one_le_div ha_pos).mpr (by exact_mod_cast hab : (a : ℝ) ≤ b)); positivity

/-! ## 2. Layer 0B: Odd-Shell Log-Averaging Reduction -/

private theorem one_add_mul_le_rpow_nat (α : ℝ) (hα : 1 < α) (k : ℕ) :
    1 + (k : ℝ) * (α - 1) ≤ α ^ (k : ℝ) := by
  rw [Real.rpow_natCast]; induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have hnn : 0 ≤ (k : ℝ) * (α - 1) := mul_nonneg (Nat.cast_nonneg k) (by linarith)
    exact le_trans (by push_cast; nlinarith) (mul_le_mul_of_nonneg_right ih (by linarith))

/-- Stabilisation of odd-`c` Syracuse first passage implies `OddSyracuseTightnessC c`. -/
theorem firstPassageStabilizationC_implies_oddSyracuseTightnessC (c : ℕ)
    (hStab : SyracuseFirstPassageStabilizationC c) : OddSyracuseTightnessC c := by
  intro ε hε
  obtain ⟨α, β, C, X₀, hα, hβ, hC, hX₀, hprop⟩ := hStab
  have hα_pos : 0 < α := by linarith
  have hr_lt : α ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hα (by linarith)
  let M_geo : ℝ := 1 + (1 - α ^ (-β))⁻¹
  have hM_pos : 0 < M_geo := by linarith [inv_pos.mpr (by linarith : 0 < 1 - α ^ (-β))]
  let δ : ℝ := ε / (4 * α); have hδ_pos : 0 < δ := by positivity
  let target : ℝ := δ / (C * M_geo)
  obtain ⟨L₁, hL₁⟩ := Metric.tendsto_atTop.mp (tendsto_rpow_neg_atTop hβ) target (by positivity)
  let L₀ : ℝ := max (max (Real.log X₀) 4) (max L₁ (4 / (α - 1)))
  have hL₀_ge4 : 4 ≤ L₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hL₀_gap : 4 / (α - 1) ≤ L₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  let x₀ : ℝ := Real.exp L₀
  have hx₀_ge_X₀ : X₀ ≤ x₀ := by
    simpa [x₀, Real.exp_log (by linarith : 0 < X₀)] using
      Real.exp_le_exp.mpr (le_trans (le_max_left _ _) (le_max_left _ _) : Real.log X₀ ≤ L₀)
  have hx₀_gt1 : 1 < x₀ := by dsimp [x₀]; rw [Real.one_lt_exp_iff]; linarith
  have hx₀_pos : 0 < x₀ := by linarith
  have hlog_x₀ : Real.log x₀ = L₀ := Real.log_exp L₀
  have hlog_pow_le : (Real.log x₀) ^ (-β) ≤ target := by
    rw [hlog_x₀]
    have hd := hL₁ L₀ (le_trans (le_max_left _ _) (le_max_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hd; exact hd.le
  let x_j : ℕ → ℝ := fun j => x₀ ^ (α ^ (j : ℝ))
  let B : ℕ := ⌊x₀⌋₊
  have hx_ge : ∀ j : ℕ, x₀ ≤ x_j j := fun j =>
    calc x₀ = x₀ ^ (1 : ℝ) := (Real.rpow_one x₀).symm
      _ ≤ x₀ ^ (α ^ (j : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx₀_gt1.le
          (by rw [Real.rpow_natCast]; exact one_le_pow₀ hα.le)
  have hx_mono : ∀ j : ℕ, x_j j ≤ x_j (j + 1) := fun j => by
    dsimp [x_j]; rw [← rpow_alpha_succ_of_one_lt hx₀_pos hα j]
    exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith [hx_ge j]) hα.le)
  let P : ℕ → Option ℕ → ℝ := fun j => passDistC c B (oddShellPMF (x_j (j + 1)) α) (oddShell (x_j (j + 1)) α)
  have hstep_tv : ∀ r : ℕ, optTvDist B (P r) (P (r + 1)) ≤ C * (Real.log x₀) ^ (-β) * (α ^ (-β)) ^ r := by
    intro r; let B₁ := ⌊x_j r⌋₊; have hB_le : B ≤ B₁ := Nat.floor_mono (hx_ge r)
    have hPr : P r = bindPassC c B B₁ (passDistC c B₁ (oddShellPMF (x_j (r + 1)) α) (oddShell (x_j (r + 1)) α)) :=
      funext (passDistC_bind_eq c hB_le _ _)
    have hPr1 : P (r + 1) = bindPassC c B B₁ (passDistC c B₁ (oddShellPMF (x_j (r + 2)) α) (oddShell (x_j (r + 2)) α)) :=
      funext (passDistC_bind_eq c hB_le _ _)
    have hstab := (hprop (x_j r) (le_trans hx₀_ge_X₀ (hx_ge r))).2
    rw [rpow_alpha_succ_of_one_lt hx₀_pos hα r, rpow_alpha_sq_of_one_lt hx₀_pos hα r] at hstab
    have hlog_neg : (Real.log (x_j r)) ^ (-β) = (Real.log x₀) ^ (-β) * (α ^ (-β)) ^ r := by
      rw [show Real.log (x_j r) = α ^ (r : ℝ) * Real.log x₀ from Real.log_rpow hx₀_pos _,
        Real.mul_rpow (Real.rpow_nonneg hα_pos.le _) (by rw [hlog_x₀]; linarith),
        show (α ^ (r : ℝ)) ^ (-β) = (α ^ (-β)) ^ r by
          rw [← Real.rpow_mul hα_pos.le, mul_comm (r : ℝ) (-β), Real.rpow_mul hα_pos.le, Real.rpow_natCast],
        mul_comm]
    rw [hPr, hPr1]
    exact (optTvDist_bind_passOptC_le c B B₁ _ _).trans (hstab.trans_eq (by rw [hlog_neg]; ring))
  have hPj_tv : ∀ j : ℕ, optTvDist B (P 0) (P j) ≤ ∑ r ∈ Finset.range j, optTvDist B (P r) (P (r + 1)) := fun j => by
    induction j with
    | zero => simp [optTvDist]
    | succ j ih => rw [Finset.sum_range_succ]; exact (optTvDist_triangle B _ _ _).trans (add_le_add ih le_rfl)
  have hPj_none : ∀ j : ℕ, P j none ≤ δ := fun j => by
    have hP0 : P 0 none ≤ C * (Real.log x₀) ^ (-β) := by simpa [P, B, x_j] using (hprop x₀ hx₀_ge_X₀).1
    have hdiff : P j none ≤ P 0 none + optTvDist B (P 0) (P j) := by
      linarith [(abs_le.mp (abs_sub_none_le_optTvDist B (P 0) (P j))).1]
    have hsum := ((Finset.sum_le_sum fun r (_ : r ∈ Finset.range j) => hstep_tv r).trans_eq
      (Finset.mul_sum _ _ _).symm).trans (mul_le_mul_of_nonneg_left (geom_alpha_pow_sum_bound α β hα hβ j)
      (mul_nonneg hC.le (Real.rpow_nonneg (by rw [hlog_x₀]; linarith) _)))
    have hCM : C * (Real.log x₀) ^ (-β) * M_geo ≤ δ := by
      calc C * (Real.log x₀) ^ (-β) * M_geo = C * M_geo * (Real.log x₀) ^ (-β) := by ring
        _ ≤ C * M_geo * target := mul_le_mul_of_nonneg_left hlog_pow_le (by positivity)
        _ = δ := by dsimp [target]; field_simp
    dsimp [M_geo] at hCM; linarith [hPj_tv j]
  have hshell_bad : ∀ j : ℕ,
      (∑ n ∈ oddShell (x_j (j + 1)) α, if ¬ ∃ t : ℕ, (syrOddStepC c)^[t] n ≤ B then (n : ℝ)⁻¹ else 0) ≤
        δ * oddShellWeight (x_j (j + 1)) α := fun j => by
    have hgap' : ⌈x_j (j + 1)⌉₊ + 2 ≤ ⌈(x_j (j + 1)) ^ α⌉₊ := by
      rw [rpow_alpha_succ_of_one_lt hx₀_pos hα (j + 1)]
      have hlog_j1 : 4 / (α - 1) ≤ Real.log (x_j (j + 1)) := by
        rw [show Real.log (x_j (j + 1)) = α ^ ((j + 1 : ℕ) : ℝ) * Real.log x₀ from Real.log_rpow hx₀_pos _, hlog_x₀]
        nlinarith [hL₀_gap, show 0 ≤ 4 / (α - 1) by positivity,
          show 1 ≤ α ^ ((j + 1 : ℕ) : ℝ) by rw [Real.rpow_natCast]; exact one_le_pow₀ hα.le]
      have hmul_sub : 4 ≤ (α - 1) * Real.log (x_j (j + 1)) := by
        have := mul_le_mul_of_nonneg_left hlog_j1 (by linarith : 0 ≤ α - 1)
        have : (α - 1) * (4 / (α - 1)) = 4 := by field_simp
        linarith
      have hexp4 : (5 : ℝ) ≤ x_j (j + 1) ^ (α - 1) := by
        have he := Real.exp_le_exp.mpr hmul_sub
        rw [← Real.log_rpow (by linarith [hx_ge (j + 1)] : 0 < x_j (j + 1)),
          Real.exp_log (Real.rpow_pos_of_pos (by linarith [hx_ge (j + 1)] : 0 < x_j (j + 1)) _)] at he
        linarith [Real.add_one_lt_exp (by norm_num : (4 : ℝ) ≠ 0)]
      have hprod : x_j (j + 2) = x_j (j + 1) * x_j (j + 1) ^ (α - 1) := by
        dsimp [x_j]; rw [← rpow_alpha_succ_of_one_lt hx₀_pos hα (j + 1)]
        have hpx : 0 < x₀ ^ α ^ ((j + 1 : ℕ) : ℝ) := by linarith [hx_ge (j + 1)]
        rw [show (x₀ ^ α ^ ((j + 1 : ℕ) : ℝ)) ^ α = (x₀ ^ α ^ ((j + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) + (α - 1)) by congr 1; ring,
          Real.rpow_add hpx, Real.rpow_one]
      have hc1 : (⌈x_j (j + 1)⌉₊ : ℝ) < x_j (j + 1) + 1 := Nat.ceil_lt_add_one (by linarith [hx_ge (j + 1)])
      have hreal : (⌈x_j (j + 1)⌉₊ : ℝ) + 2 ≤ (⌈x_j (j + 2)⌉₊ : ℝ) := by
        nlinarith [hx_ge (j + 1), Nat.le_ceil (x_j (j + 2))]
      have hnat : ⌈x_j (j + 1)⌉₊ + 2 ≤ ⌈x_j (j + 2)⌉₊ := by exact_mod_cast hreal
      exact hnat
    have hw_pos := oddShellWeight_pos (by linarith [hx_ge (j + 1)]) hgap'
    have hP_eq : P j none * oddShellWeight (x_j (j + 1)) α =
        ∑ n ∈ oddShell (x_j (j + 1)) α, if ¬ ∃ t : ℕ, (syrOddStepC c)^[t] n ≤ B then (n : ℝ)⁻¹ else 0 := by
      dsimp [P, passDistC, oddShellPMF]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      by_cases hnone : passOptC c B n = none
      · have hw_ne := hw_pos.ne'
        simp [hnone, hn, (passOptC_eq_none_iff c B n).mp hnone]; field_simp
      · have hex : ∃ t : ℕ, (syrOddStepC c)^[t] n ≤ B := by
          by_contra hc_not; exact hnone ((passOptC_eq_none_iff c B n).mpr hc_not)
        simp [hnone, hex]
    rw [← hP_eq]; exact mul_le_mul_of_nonneg_right (hPj_none j) hw_pos.le
  let C_pref : ℝ := logNorm ⌈x_j 1⌉₊ + 2 * δ
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp tendsto_logNorm_atTop (4 * C_pref / ε))
  refine ⟨B, max (⌈x_j 1⌉₊ + 1) (max N₂ 2), fun N hN => ?_⟩
  have hN_x1 : ⌈x_j 1⌉₊ + 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_N₂ : N₂ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN_2 : 2 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hx1_lt_N : x_j 1 < (N : ℝ) := by
    have : (⌈x_j 1⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN_x1
    linarith [Nat.le_ceil (x_j 1)]
  have hex_gt : ∃ k : ℕ, (N : ℝ) < x_j (k + 1) := by
    let M_k : ℕ := Nat.ceil (((N : ℝ) / L₀) / (α - 1)) + 1; refine ⟨M_k, ?_⟩
    have hpos1 : 0 < α - 1 := by linarith
    have hpos2 : 0 < L₀ := by linarith
    have h1 : (N : ℝ) < (M_k : ℝ) * (α - 1) * L₀ := by
      have : ((N : ℝ) / L₀) / (α - 1) < (M_k : ℝ) := by
        dsimp [M_k]; push_cast; linarith [Nat.le_ceil (((N : ℝ) / L₀) / (α - 1))]
      calc (N : ℝ) = (((N : ℝ) / L₀) / (α - 1)) * (α - 1) * L₀ := by field_simp
        _ < _ := by nlinarith [mul_pos hpos1 hpos2]
    have h2 : (M_k : ℝ) * (α - 1) * L₀ < α ^ ((M_k + 1 : ℕ) : ℝ) * L₀ :=
      mul_lt_mul_of_pos_right (by have := one_add_mul_le_rpow_nat α hα (M_k + 1); push_cast at this ⊢; linarith) hpos2
    have hlog_x : Real.log (x_j (M_k + 1)) = α ^ ((M_k + 1 : ℕ) : ℝ) * L₀ := by
      dsimp [x_j]; rw [Real.log_rpow hx₀_pos, hlog_x₀]
    exact (Real.log_lt_log_iff (by positivity) (by linarith [hx_ge (M_k + 1)])).mp
      (by linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < N)])
  let J := Nat.find hex_gt
  have hJ_gt : (N : ℝ) < x_j (J + 1) := Nat.find_spec hex_gt
  have hJ_pos : 1 ≤ J := by by_contra h0; rw [show J = 0 by omega, zero_add] at hJ_gt; linarith
  have hxJ_le_N : x_j J ≤ (N : ℝ) := by
    by_contra hgt; have := Nat.find_min hex_gt (show J - 1 < J by omega)
    rw [show J - 1 + 1 = J by omega] at this; exact this (not_le.mp hgt)
  have hN_lt_ceil : N < ⌈x_j (J + 1)⌉₊ := by exact_mod_cast lt_of_lt_of_le hJ_gt (Nat.le_ceil _)
  let OddBad : Set ℕ := {n : ℕ | n % 2 = 1 ∧ ¬ ∃ t : ℕ, (syrOddStepC c)^[t] n ≤ B}
  have hc_mono : ∀ r : ℕ, ⌈x_j r⌉₊ ≤ ⌈x_j (r + 1)⌉₊ := fun r => Nat.ceil_mono (hx_mono r)
  have hpref1 : 1 ≤ ⌈x_j 1⌉₊ := by exact_mod_cast le_trans (by linarith [hx_ge 1] : (1 : ℝ) ≤ x_j 1) (Nat.le_ceil _)
  have hle_1_J1 : ⌈x_j 1⌉₊ ≤ ⌈x_j (J + 1)⌉₊ := by
    have : ∀ d : ℕ, ⌈x_j 1⌉₊ ≤ ⌈x_j (1 + d)⌉₊ := fun d => by
      induction d with | zero => simp | succ d ih => exact ih.trans (hc_mono _)
    simpa [Nat.add_comm] using this J
  have hblocks : ∀ (g : ℕ → ℝ) (K : ℕ), 1 ≤ K →
      ∑ n ∈ Finset.Ico ⌈x_j 1⌉₊ ⌈x_j (K + 1)⌉₊, g n =
        ∑ j ∈ Finset.range K, ∑ n ∈ Finset.Ico ⌈x_j (j + 1)⌉₊ ⌈x_j (j + 2)⌉₊, g n := fun g K hK => by
    induction K with
    | zero => omega
    | succ K ih =>
      rcases Nat.eq_or_lt_of_le hK with h1 | hgt
      · rw [show K = 0 by omega]; simp
      · rw [Finset.sum_range_succ, ← ih (by omega)]
        have hle1 : ⌈x_j 1⌉₊ ≤ ⌈x_j (K + 1)⌉₊ := by
          clear ih hK hgt; induction K with | zero => exact le_rfl | succ K ihk => exact ihk.trans (hc_mono _)
        exact (Finset.sum_Ico_consecutive g hle1 (hc_mono _)).symm
  have hmonoN : logWeight OddBad N ≤ ∑ n ∈ Finset.Ico 1 ⌈x_j (J + 1)⌉₊, if n ∈ OddBad then (n : ℝ)⁻¹ else 0 := by
    unfold logWeight
    calc _ = ∑ n ∈ Finset.Ico 1 (N + 1), (if n ∈ OddBad then (n : ℝ)⁻¹ else 0) :=
          Finset.sum_congr rfl fun n _ => by by_cases h : n ∈ OddBad <;> simp [h, one_div]
      _ ≤ ∑ n ∈ Finset.Ico 1 ⌈x_j (J + 1)⌉₊, (if n ∈ OddBad then (n : ℝ)⁻¹ else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (Nat.succ_le_of_lt hN_lt_ceil))
            (fun _ _ _ => by split_ifs; positivity; exact le_rfl)
  have hpref_harm : ∑ n ∈ Finset.Ico 1 ⌈x_j 1⌉₊, (if n ∈ OddBad then (n : ℝ)⁻¹ else 0) ≤ logNorm ⌈x_j 1⌉₊ := by
    unfold logNorm
    exact (Finset.sum_le_sum fun _ _ => by split_ifs; rw [one_div]; positivity).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega)) (fun _ _ _ => by positivity))
  have hw_sum : ∑ j ∈ Finset.range J, oddShellWeight (x_j (j + 1)) α ≤ logNorm ⌈x_j (J + 1)⌉₊ := by
    calc ∑ j ∈ Finset.range J, oddShellWeight (x_j (j + 1)) α
        ≤ ∑ j ∈ Finset.range J, ∑ n ∈ Finset.Ico ⌈x_j (j + 1)⌉₊ ⌈x_j (j + 2)⌉₊, (n : ℝ)⁻¹ :=
          Finset.sum_le_sum fun j _ => by
            dsimp [oddShellWeight, oddShell]; rw [rpow_alpha_succ_of_one_lt hx₀_pos hα (j + 1)]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = ∑ n ∈ Finset.Ico ⌈x_j 1⌉₊ ⌈x_j (J + 1)⌉₊, (n : ℝ)⁻¹ := (hblocks _ J hJ_pos).symm
      _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hpref1 (by omega)) (fun _ _ _ => by positivity)).trans_eq
            (Finset.sum_congr rfl fun n _ => by simp [one_div])
  have hshells_bd : ∑ j ∈ Finset.range J, ∑ n ∈ Finset.Ico ⌈x_j (j + 1)⌉₊ ⌈x_j (j + 2)⌉₊,
      (if n ∈ OddBad then (n : ℝ)⁻¹ else 0) ≤ δ * logNorm ⌈x_j (J + 1)⌉₊ := by
    calc _ = ∑ j ∈ Finset.range J, ∑ n ∈ oddShell (x_j (j + 1)) α,
              if ¬ ∃ t : ℕ, (syrOddStepC c)^[t] n ≤ B then (n : ℝ)⁻¹ else 0 :=
            Finset.sum_congr rfl fun j _ => by
              dsimp [oddShell, OddBad]; rw [rpow_alpha_succ_of_one_lt hx₀_pos hα (j + 1), Finset.sum_filter]
              exact Finset.sum_congr rfl fun n _ => by
                by_cases ho : n % 2 = 1 <;> by_cases hb : ¬ ∃ t : ℕ, (syrOddStepC c)^[t] n ≤ B <;> simp [ho, hb]
      _ ≤ ∑ j ∈ Finset.range J, δ * oddShellWeight (x_j (j + 1)) α := Finset.sum_le_sum fun j _ => hshell_bad j
      _ ≤ δ * logNorm ⌈x_j (J + 1)⌉₊ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hw_sum hδ_pos.le
  rw [← Finset.sum_Ico_consecutive _ hpref1 hle_1_J1, hblocks _ J hJ_pos] at hmonoN
  have hlog_c : Real.log (⌈x_j (J + 1)⌉₊ : ℝ) ≤ 1 + α * logNorm N := by
    have h1 := Real.log_le_log (by linarith [hx_ge (J + 1), Nat.le_ceil (x_j (J + 1))])
      (by linarith [hx_ge (J + 1), Nat.ceil_lt_add_one (by linarith [hx_ge (J + 1)] : 0 ≤ x_j (J + 1))] :
        (⌈x_j (J + 1)⌉₊ : ℝ) ≤ 2 * x_j (J + 1))
    rw [Real.log_mul (by norm_num) (by linarith [hx_ge (J + 1)]),
      show Real.log (x_j (J + 1)) = α * Real.log (x_j J) by
        dsimp [x_j]; rw [← rpow_alpha_succ_of_one_lt hx₀_pos hα J]
        exact Real.log_rpow (by linarith [hx_ge J]) α] at h1
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_le_mul_of_nonneg_left ((Real.log_le_log (by linarith [hx_ge J]) hxJ_le_N).trans
        (log_le_logNorm (by omega : 1 ≤ N))) hα_pos.le]
  have hδ_mul : δ * logNorm ⌈x_j (J + 1)⌉₊ ≤ 2 * δ + (ε / 4) * logNorm N := by
    have h1 := logNorm_le_one_add_log (by omega : 1 ≤ ⌈x_j (J + 1)⌉₊)
    have : δ * (α * logNorm N) = (ε / 4) * logNorm N := by dsimp [δ]; have := hα_pos.ne'; field_simp
    linarith [mul_le_mul_of_nonneg_left (by linarith : logNorm ⌈x_j (J + 1)⌉₊ ≤ 2 + α * logNorm N) hδ_pos.le]
  have hCp : C_pref ≤ (ε / 4) * logNorm N := by
    have : (ε / 4) * (4 * C_pref / ε) = C_pref := by have := hε.ne'; field_simp
    linarith [mul_le_mul_of_nonneg_left (hN₂ N hN_N₂) (by linarith : 0 ≤ ε / 4)]
  dsimp [C_pref] at hCp
  linarith [mul_nonneg hε.le (logNorm_pos_of_pos (by omega : 1 ≤ N)).le]

/-- Layer 0 closure: `SyracuseFirstPassageStabilizationC c → TaoTheorem13HarmonicC (c : ℤ)`. -/
theorem firstPassageStabilizationC_implies_taoTheorem13HarmonicC {c : ℕ}
    (hc_odd : c % 2 = 1) (hStab : SyracuseFirstPassageStabilizationC c) :
    TaoTheorem13HarmonicC (c : ℤ) :=
  taoTightnessC_implies_taoTheorem13HarmonicC c
    (oddSyracuseTightnessC_implies_taoTightnessC hc_odd
      (firstPassageStabilizationC_implies_oddSyracuseTightnessC c hStab))

/-! ## 3. Layer 1A: Exact Odd-`c` Forward & Backward Syracuse Bijection -/

/-- Forward odd-`c` scaled Syracuse identity (reusing `#231`). -/
theorem forward_syracuse_scaled_eq_odd_c (c m n : ℕ) (hn : 1 ≤ n) :
    2 ^ (syrHalvingTupleC c m n).sum * (syrOddStepC c)^[m] n =
      3 ^ m * n + syracuseTupleCC c (syrHalvingTupleC c m n) :=
  syracuse_tuple_affine_eq_c c m n hn

private lemma three_pow_mod_two (e : ℕ) : 3 ^ e % 2 = 1 := by
  induction e with | zero => decide | succ e ih => rw [pow_succ]; omega

theorem syracuseTupleC_odd_of_ne_nil {l : List ℕ} (hl : l ≠ []) (hpos : ∀ a ∈ l, 1 ≤ a) :
    syracuseTupleC l % 2 = 1 := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a rest =>
    rw [syracuseTupleC]
    have h2 : (2 ^ a * syracuseTupleC rest) % 2 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (pow_dvd_pow 2 (hpos a (by simp))) _)
    have h3 := three_pow_mod_two rest.length; omega

theorem syracuseTupleC_zmod_eq_offset_reverse (k : ℕ) (l : List ℕ) :
    ((syracuseTupleC l : ℕ) : ZMod (3 ^ k)) =
      (2 : ZMod (3 ^ k)) ^ l.sum * syracIterOffset (halfMod3Pow k) l.reverse := by
  induction l with
  | nil => simp [syracuseTupleC]
  | cons a rest ih =>
    rw [syracuseTupleC, List.sum_cons, List.reverse_cons, syracIterOffset_snoc,
      List.length_reverse, List.sum_reverse, mul_add, pow_add]
    have hcancel : (2 : ZMod (3 ^ k)) ^ a * (2 : ZMod (3 ^ k)) ^ rest.sum *
        (3 ^ rest.length * halfMod3Pow k ^ (rest.sum + a)) = (3 : ZMod (3 ^ k)) ^ rest.length := by
      have hpow : (2 : ZMod (3 ^ k)) ^ (rest.sum + a) * halfMod3Pow k ^ (rest.sum + a) = 1 := by
        rw [← mul_pow, two_mul_halfMod3Pow, one_pow]
      calc _ = 3 ^ rest.length * ((2 : ZMod (3 ^ k)) ^ (rest.sum + a) * halfMod3Pow k ^ (rest.sum + a)) := by
              rw [pow_add]; ring
        _ = 3 ^ rest.length := by rw [hpow, mul_one]
    rw [hcancel]; push_cast; rw [ih]; ring

theorem syracuseTupleCC_zmod_eq_offset_reverse (c k : ℕ) (l : List ℕ) :
    ((syracuseTupleCC c l : ℕ) : ZMod (3 ^ k)) =
      (2 : ZMod (3 ^ k)) ^ l.sum *
        syracIterOffsetC (c : ZMod (3 ^ k)) (halfMod3Pow k) l.reverse := by
  rw [syracuseTupleCC, Nat.cast_mul, syracuseTupleC_zmod_eq_offset_reverse k l, syracIterOffsetC_eq_mul]; ring

theorem backward_syracuse_converse_odd_c {c : ℕ} (hc_odd : c % 2 = 1) :
    ∀ (l : List ℕ) (n z : ℕ), 1 ≤ n → n % 2 = 1 → 1 ≤ z → z % 2 = 1 →
      (∀ a ∈ l, 1 ≤ a) →
      3 ^ l.length * n + syracuseTupleCC c l = 2 ^ l.sum * z →
      syrHalvingTupleC c l.length n = l ∧ (syrOddStepC c)^[l.length] n = z := by
  intro l; induction l with
  | nil =>
    intro n z _ _ _ _ _ h
    simp only [List.length_nil, pow_zero, one_mul, List.sum_nil, syracuseTupleCC, syracuseTupleC, mul_zero, add_zero] at h
    exact ⟨rfl, h⟩
  | cons a rest ih =>
    intro n z hn_pos _ hz_pos hz_odd hpos h
    have ha : 1 ≤ a := hpos a (by simp)
    have hpos' : ∀ b ∈ rest, 1 ≤ b := fun b hb => hpos b (by simp [hb])
    simp only [List.length_cons, List.sum_cons, syracuseTupleCC, syracuseTupleC] at h
    have hpow : 2 ^ (a + rest.sum) * z = 2 ^ a * (2 ^ rest.sum * z) := by rw [pow_add]; ring
    rw [hpow] at h
    have h2S_gt : syracuseTupleCC c rest < 2 ^ rest.sum * z := by
      unfold syracuseTupleCC
      have h3p : 0 < 3 ^ (rest.length + 1) * n := Nat.mul_pos (Nat.pow_pos (by decide)) hn_pos
      by_contra hle
      have hmul_le := Nat.mul_le_mul_left (2 ^ a) (by omega : 2 ^ rest.sum * z ≤ c * syracuseTupleC rest)
      have hrhs_le : 2 ^ a * (c * syracuseTupleC rest) ≤
          c * (3 ^ rest.length + 2 ^ a * syracuseTupleC rest) := by
        calc 2 ^ a * (c * syracuseTupleC rest)
            ≤ c * 3 ^ rest.length + 2 ^ a * (c * syracuseTupleC rest) := Nat.le_add_left _ _
          _ = c * (3 ^ rest.length + 2 ^ a * syracuseTupleC rest) := by ring
      omega
    have hsub_odd : (2 ^ rest.sum * z - syracuseTupleCC c rest) % 2 = 1 := by
      cases rest with
      | nil => simp [syracuseTupleCC, syracuseTupleC, hz_odd]
      | cons b rest' =>
        have hsum_pos : 1 ≤ (b :: rest').sum := by
          have hb := hpos' b (by simp); simp only [List.sum_cons]; omega
        have h2e : (2 ^ (b :: rest').sum * z) % 2 = 0 :=
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_trans (by decide : 2 ∣ 2 ^ 1) (pow_dvd_pow 2 hsum_pos)) z)
        have hso : syracuseTupleCC c (b :: rest') % 2 = 1 := by
          rw [syracuseTupleCC, Nat.mul_mod, hc_odd, syracuseTupleC_odd_of_ne_nil (by simp) hpos']
        omega
    have hmul_eq : 3 ^ rest.length * (3 * n + c) = 2 ^ a * (2 ^ rest.sum * z - syracuseTupleCC c rest) := by
      rw [pow_succ'] at h; rw [Nat.mul_sub_left_distrib]
      have hcc : syracuseTupleCC c rest = c * syracuseTupleC rest := rfl
      rw [hcc]
      have : 3 ^ rest.length * (3 * n + c) + 2 ^ a * (c * syracuseTupleC rest) =
          3 * 3 ^ rest.length * n + c * (3 ^ rest.length + 2 ^ a * syracuseTupleC rest) := by ring
      omega
    obtain ⟨n', hn'_eq⟩ := ((by decide : Nat.Coprime 3 2).pow rest.length a).dvd_of_dvd_mul_left ⟨3 * n + c, hmul_eq.symm⟩
    have hn'_odd : n' % 2 = 1 := by
      have h3o := three_pow_mod_two rest.length; by_contra hev
      have hme : (3 ^ rest.length * n') % 2 = 0 := by rw [Nat.mul_mod, show n' % 2 = 0 by omega, mul_zero, Nat.zero_mod]
      rw [← hn'_eq] at hme; omega
    have hstep_eq : 3 * n + c = 2 ^ a * n' := Nat.mul_left_cancel (Nat.pow_pos (by decide) : 0 < 3 ^ rest.length) (by
      calc 3 ^ rest.length * (3 * n + c) = 2 ^ a * (2 ^ rest.sum * z - syracuseTupleCC c rest) := hmul_eq
        _ = 2 ^ a * (3 ^ rest.length * n') := by rw [hn'_eq]
        _ = 3 ^ rest.length * (2 ^ a * n') := by ring)
    have hv2_eq : v2 (3 * n + c) = a := by rw [hstep_eq, v2_pow_two_mul_odd a n' hn'_odd]
    have hs_eq : syrOddStepC c n = n' := by
      unfold syrOddStepC; simp only [show n ≠ 0 by omega, ↓reduceIte, hstep_eq]
      rw [v2_pow_two_mul_odd a n' hn'_odd]
      exact Nat.mul_div_cancel_left n' (Nat.pow_pos (by decide))
    obtain ⟨htup, hiter⟩ := ih (syrOddStepC c n) z (syrOddStepC_pos hn_pos) (syrOddStepC_odd hn_pos)
      hz_pos hz_odd hpos' (by rw [hs_eq, ← hn'_eq]; omega)
    exact ⟨by rw [List.length_cons, syrHalvingTupleC, hv2_eq, htup],
      by rw [List.length_cons, Function.iterate_succ_apply]; exact hiter⟩

theorem backward_syracuse_bijection_odd_c {c m z : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (hm : 1 ≤ m) (hz_pos : 1 ≤ z) (hz_odd : z % 2 = 1)
    (l : List ℕ) (hl : l.length = m) (hpos : ∀ a ∈ l, 1 ≤ a) :
    letI : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
    ((∃ n : ℕ, 1 ≤ n ∧ n % 2 = 1 ∧ syrHalvingTupleC c m n = l ∧ (syrOddStepC c)^[m] n = z) ↔
      ((mulOddCEquiv (c : ℤ) m (by omega)).symm (z : ZMod (3 ^ m)) =
          syracIterOffset (halfMod3Pow m) l.reverse ∧
        syracuseTupleCC c l < 2 ^ l.sum * z)) ∧
    (∀ n : ℕ, 1 ≤ n → n % 2 = 1 → syrHalvingTupleC c m n = l → (syrOddStepC c)^[m] n = z →
      n = (2 ^ l.sum * z - syracuseTupleCC c l) / 3 ^ m) := by
  have : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  have hcz3 : (c : ℤ) % 3 ≠ 0 := by omega
  subst hl; constructor
  · constructor
    · rintro ⟨n, hn_pos, _, htup, hiter⟩
      have hsc := forward_syracuse_scaled_eq_odd_c c l.length n hn_pos; rw [htup, hiter] at hsc
      have hlt : syracuseTupleCC c l < 2 ^ l.sum * z := by
        have := Nat.mul_pos (Nat.pow_pos (by decide) : 0 < 3 ^ l.length) hn_pos; omega
      have hz_sc : (2 : ZMod (3 ^ l.length)) ^ l.sum * (z : ZMod (3 ^ l.length)) =
          (2 : ZMod (3 ^ l.length)) ^ l.sum *
            ((c : ZMod (3 ^ l.length)) * syracIterOffset (halfMod3Pow l.length) l.reverse) := by
        have hcast : ((2 ^ l.sum * z : ℕ) : ZMod (3 ^ l.length)) =
            ((syracuseTupleCC c l : ℕ) : ZMod (3 ^ l.length)) := by
          rw [hsc, Nat.cast_add, Nat.cast_mul, show ((3 ^ l.length : ℕ) : ZMod (3 ^ l.length)) = 0 from ZMod.natCast_self _,
            zero_mul, zero_add]
        rw [syracuseTupleCC_zmod_eq_offset_reverse c l.length l, syracIterOffsetC_eq_mul] at hcast
        simpa [Nat.cast_mul, Nat.cast_pow] using hcast
      have hz_eq : (z : ZMod (3 ^ l.length)) =
          (c : ZMod (3 ^ l.length)) * syracIterOffset (halfMod3Pow l.length) l.reverse := by
        have hmul := congrArg (halfMod3Pow l.length ^ l.sum * ·) hz_sc
        have h1 : halfMod3Pow l.length ^ l.sum * (2 : ZMod (3 ^ l.length)) ^ l.sum = 1 := by
          rw [← mul_pow, mul_comm, two_mul_halfMod3Pow, one_pow]
        simpa [← mul_assoc, h1] using hmul
      exact ⟨(Equiv.symm_apply_eq (mulOddCEquiv (c : ℤ) l.length hcz3)).mpr
        (by simpa [mulOddCEquiv] using hz_eq), hlt⟩
    · rintro ⟨hzmod, hlt⟩
      have hne : l ≠ [] := by intro h; simp [h] at hm
      have hz_eq : (z : ZMod (3 ^ l.length)) =
          (c : ZMod (3 ^ l.length)) * syracIterOffset (halfMod3Pow l.length) l.reverse := by
        simpa [mulOddCEquiv] using (Equiv.symm_apply_eq (mulOddCEquiv (c : ℤ) l.length hcz3)).mp hzmod
      have hz_sc : ((2 ^ l.sum * z : ℕ) : ZMod (3 ^ l.length)) =
          ((syracuseTupleCC c l : ℕ) : ZMod (3 ^ l.length)) := by
        rw [syracuseTupleCC_zmod_eq_offset_reverse c l.length l, syracIterOffsetC_eq_mul]; push_cast; rw [hz_eq]
      obtain ⟨n, hn_eq⟩ := (ZMod.natCast_eq_zero_iff _ _).mp
        (show ((2 ^ l.sum * z - syracuseTupleCC c l : ℕ) : ZMod (3 ^ l.length)) = 0 by
          rw [Nat.cast_sub hlt.le, hz_sc, sub_self])
      have hn_pos : 1 ≤ n := by by_contra h0; rw [show n = 0 by omega, mul_zero] at hn_eq; omega
      have hS_pos : 1 ≤ l.sum := by
        cases l with | nil => exact absurd rfl hne | cons a rest => have := hpos a (by simp); simp; omega
      have h2e : (2 ^ l.sum * z) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (pow_dvd_pow 2 hS_pos) z)
      have hso : syracuseTupleCC c l % 2 = 1 := by
        rw [syracuseTupleCC, Nat.mul_mod, hc_odd, syracuseTupleC_odd_of_ne_nil hne hpos]
      have hn_odd : n % 2 = 1 := by
        by_contra hev; have hme : (3 ^ l.length * n) % 2 = 0 := by rw [Nat.mul_mod, show n % 2 = 0 by omega, mul_zero, Nat.zero_mod]
        rw [← hn_eq] at hme; omega
      obtain ⟨htup, hiter⟩ := backward_syracuse_converse_odd_c hc_odd l n z hn_pos hn_odd hz_pos hz_odd hpos (by rw [← hn_eq]; omega)
      exact ⟨n, hn_pos, hn_odd, htup, hiter⟩
  · intro n hn_pos _ htup hiter
    have hsc := forward_syracuse_scaled_eq_odd_c c l.length n hn_pos; rw [htup, hiter] at hsc
    rw [show 2 ^ l.sum * z - syracuseTupleCC c l = n * 3 ^ l.length by
      rw [hsc, mul_comm (3 ^ l.length) n]; exact Nat.add_sub_cancel _ _,
      Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]

/-! ## 4. Principal Declaration `#250` (`0` Extra Axioms, Honest Scope) -/

/-- **Principal Declaration `#250` (`0` Extra Axioms, Open Problem I vs. II Calibrated):**
Bundles the odd-`c` (`3 ∤ c`) Phase 1 port of Layer 0 (`LogAveragingPassOpt`,
`LogAveragingOddShells`, `TaoTheorem13Harmonic`) and Layer 1A (`FirstPassageBijection`),
the three disjoint `3x + 5` trap witnesses `{1, 19, 23}` (`passOptC 5 19 23 = none`),
and `collatz_conjecture_closed = false`. -/
theorem odd_c_log_averaging_first_passage_and_bijection_phase1_core :
    (∀ c n : ℕ, collatzOrbitAbsMinC (c : ℤ) n = collatzOrbitMinC c n) ∧
    (∀ (c : ℕ), c % 2 = 1 →
      SyracuseFirstPassageStabilizationC c → TaoTheorem13HarmonicC (c : ℤ)) ∧
    (∀ (c B₀ B₁ : ℕ), B₀ ≤ B₁ → ∀ n : ℕ,
      passOptC c B₀ n = (passOptC c B₁ n).bind (passOptC c B₀)) ∧
    (∀ (c B₀ B₁ : ℕ) (P Q : Option ℕ → ℝ),
      optTvDist B₀ (bindPassC c B₀ B₁ P) (bindPassC c B₀ B₁ Q) ≤ optTvDist B₁ P Q) ∧
    (∀ (c m n : ℕ), 1 ≤ n →
      2 ^ (syrHalvingTupleC c m n).sum * (syrOddStepC c)^[m] n =
        3 ^ m * n + syracuseTupleCC c (syrHalvingTupleC c m n)) ∧
    (∀ (c m z : ℕ), c % 2 = 1 → (hc3 : c % 3 ≠ 0) → 1 ≤ m → 1 ≤ z → z % 2 = 1 →
      ∀ (l : List ℕ), l.length = m → (∀ a ∈ l, 1 ≤ a) →
        letI : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
        ((∃ n : ℕ, 1 ≤ n ∧ n % 2 = 1 ∧ syrHalvingTupleC c m n = l ∧ (syrOddStepC c)^[m] n = z) ↔
          ((mulOddCEquiv (c : ℤ) m (by omega)).symm (z : ZMod (3 ^ m)) =
              syracIterOffset (halfMod3Pow m) l.reverse ∧
            syracuseTupleCC c l < 2 ^ l.sum * z)) ∧
        (∀ n : ℕ, 1 ≤ n → n % 2 = 1 → syrHalvingTupleC c m n = l → (syrOddStepC c)^[m] n = z →
          n = (2 ^ l.sum * z - syracuseTupleCC c l) / 3 ^ m)) ∧
    (∀ (Y α : ℝ), 2 ≤ Y → 1 < α → ⌈Y⌉₊ + 4 ≤ ⌈Y ^ α⌉₊ →
      ((α - 1) * Real.log Y) / 2 - 4 / Y ≤ oddShellWeight Y α ∧
        oddShellWeight Y α ≤ ((α - 1) * Real.log Y) / 2 + 4 / Y) ∧
    (∀ (a b Q r : ℕ), 1 ≤ a → a ≤ b → 1 ≤ Q →
      ∑ n ∈ (Finset.Ico a b).filter (fun n => n % Q = r % Q), (n : ℝ)⁻¹ ≤
        (1 / (Q : ℝ)) * (Real.log ((b : ℝ) / (a : ℝ)) + 2 * (Q : ℝ) / (a : ℝ))) ∧
    (collatzOrbitMinC 5 1 = 1 ∧ collatzOrbitMinC 5 19 = 19 ∧ collatzOrbitMinC 5 23 = 23 ∧
      passOptC 5 19 23 = none) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨collatzOrbitAbsMinC_natCast_eq,
   fun _ hc hStab => firstPassageStabilizationC_implies_taoTheorem13HarmonicC hc hStab,
   fun c _ _ hB n => passOptC_bind c hB n,
   optTvDist_bind_passOptC_le,
   forward_syracuse_scaled_eq_odd_c,
   fun _ _ _ hc hc3 hm hz hzo l hl hp =>
     backward_syracuse_bijection_odd_c hc hc3 hm hz hzo l hl hp,
   fun _ _ hY hα hg => oddShellWeight_bounds hY hα hg,
   fun _ _ _ r ha hab hQ => sum_mod_step_inv_le ha hab hQ r,
   ⟨collatzOrbitMinC_five_one, collatzOrbitMinC_five_nineteen, collatzOrbitMinC_five_twentythree,
     passOptC_five_trap_witnesses.2.2.1⟩,
   ⟨false, rfl⟩⟩

end
end PostTaoBridge.OddCLogAveragingOddShellsAndBijectionCore

-- APAF Bioinformatics | OddCLogAveragingOddShellsAndBijectionCore.lean | Approved | 2026-12-26
