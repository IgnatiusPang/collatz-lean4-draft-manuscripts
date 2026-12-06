/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.QuasiPolylogCheckpointRelay
import PostTaoBridge.ErgodicStoppingWindowCore

/-!
# Campaign 13 Track 13B Part 1: Exact Ergodic Stopping-Time Law (`γ_short = 2 / (2 - log₂ 3)`)

Establishes the unconditional two-sided ergodic stopping-time law for `collatzShortcut`:
1. **`unconditional_collatz_exact_ergodic_stopping_upper_bound`:**
   For every `ε > 0`, almost all `n : ℕ` (`HasNatDensityOne` with super-polynomial shell decay
   `2 ^ (-(Nat.log 2 K + 1)^2)` and `HasNaturalDensityZero` of the exceptional set) reach
   `T^t(n) ≤ exp (C_ε * (log (log n)) ^ 2)` within `t ≤ ⌊(2 / (2 - log₂ 3) + ε) * log₂ n⌋₊`.
2. **`pre_exhaustion_ergodic_drift_lower_concentration`:**
   Matching unconditional `HasNatDensityOne` lower-drift concentration proving
   `1 / ergodicGamma = 1 - (1 / 2) * log₂ 3` is sharp over `t = ⌊β * log₂ n⌋₊` (`0 < β < 1`).
-/

namespace PostTaoBridge.ExactErgodicStoppingTimeLaw

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SyracusePreExhaustionCoalescence
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.SuffixMomentAndPointwiseFiber
open PostTaoBridge.WindowedSuffixCheckpoint
open PostTaoBridge.FixedFloorCheckpointHierarchy
open PostTaoBridge.QuasiPolylogCheckpointRelay
open PostTaoBridge.ErgodicStoppingWindowCore

/-! ## 1. Diagonalisation Helpers & Exact Ergodic Upper Stopping-Time Law -/

private lemma exactErg_two_mul_nine_pow8 : 2 * 9 ^ 8 ≤ 10 ^ 8 := by decide

private lemma exactErg_diag_guard (B_ε K m : ℕ) (hB : 1 ≤ B_ε) (hmK : m ≤ K) :
    let v := Nat.log 2 K; let r := 8 * (v + 1); let m₀ := B_ε * (v + 1) ^ 2
    9 ^ (r + 1) * m ≤ 10 ^ (r + 1) * m₀ := by
  intro v r m₀
  have hm_lt : m < 2 ^ (v + 1) := by
    by_cases hK : K = 0
    · subst hK; simp only [Nat.le_zero] at hmK; subst hmK; simp [v]
    · exact lt_of_le_of_lt hmK (Nat.lt_pow_succ_log_self (by decide : 1 < 2) K)
  have hm₀_pos : 1 ≤ m₀ := Nat.mul_pos hB (Nat.one_le_pow _ _ (by omega))
  have hpow_cmp : (9 ^ 8) ^ (v + 1) * 2 ^ (v + 1) ≤ (10 ^ 8) ^ (v + 1) := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by rw [mul_comm]; exact exactErg_two_mul_nine_pow8) (v + 1)
  have h9r : 9 ^ (r + 1) * m ≤ 9 * (9 ^ 8) ^ (v + 1) * 2 ^ (v + 1) := by
    rw [show r + 1 = 1 + 8 * (v + 1) by dsimp [r]; omega, pow_add, pow_one, pow_mul]
    exact Nat.mul_le_mul_left _ hm_lt.le
  calc 9 ^ (r + 1) * m ≤ 9 * (9 ^ 8) ^ (v + 1) * 2 ^ (v + 1) := h9r
    _ = 9 * ((9 ^ 8) ^ (v + 1) * 2 ^ (v + 1)) := by ring
    _ ≤ 9 * (10 ^ 8) ^ (v + 1) := Nat.mul_le_mul_left 9 hpow_cmp
    _ ≤ 10 * 10 ^ (8 * (v + 1)) := by rw [← pow_mul]; exact Nat.mul_le_mul_right _ (by decide)
    _ = 10 ^ (r + 1) := by rw [← pow_succ']
    _ ≤ 10 ^ (r + 1) * m₀ := Nat.le_mul_of_pos_right _ hm₀_pos

private lemma exactErg_exp_absorption (K M B_ε : ℕ) (hM : 16 ≤ M) (hB : 65536 * M ^ 2 ≤ B_ε) :
    let v := Nat.log 2 K; let r := 8 * (v + 1); let m₀ : ℕ := B_ε * (v + 1) ^ 2
    4 * ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1) *
        (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (-(((v + 1) ^ 2 : ℕ) : ℝ)) := by
  intro v r m₀
  have hM_pos : (0 : ℝ) < ((256 * M ^ 2 : ℕ) : ℝ) := by positivity
  have hm0_ge : ((256 * (v + 1) ^ 2 : ℕ) : ℝ) ≤ (m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hM_pos]
    exact_mod_cast (by calc 256 * (v + 1) ^ 2 * (256 * M ^ 2) = (65536 * M ^ 2) * (v + 1) ^ 2 := by ring
      _ ≤ B_ε * (v + 1) ^ 2 := Nat.mul_le_mul_right _ hB)
  have hexp_le : (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (-((256 * (v + 1) ^ 2 : ℕ) : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [neg_div]; linarith [hm0_ge]
  have hbase := diag_exp_absorption K
  dsimp only at hbase
  have hm0_eq : ((2 ^ 24 * (Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ) / ((2 ^ 16 : ℕ) : ℝ) =
      ((256 * (v + 1) ^ 2 : ℕ) : ℝ) := by
    have hnat : 2 ^ 24 * (v + 1) ^ 2 = 256 * (v + 1) ^ 2 * 2 ^ 16 := by
      rw [show (256 : ℕ) = 2 ^ 8 by decide]; ring
    dsimp only [v]; rw [hnat, Nat.cast_mul]; exact mul_div_cancel_right₀ _ (by positivity)
  rw [neg_div, hm0_eq] at hbase
  exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans hbase

private lemma exactErg_pow2_m0_le_exp (B_ε K n : ℕ) (hK : 4 ≤ K) (hn_lo : 2 ^ K ≤ n) :
    let v := Nat.log 2 K; let m₀ := B_ε * (v + 1) ^ 2
    ((2 ^ m₀ : ℕ) : ℝ) ≤ Real.exp ((36 * (B_ε : ℝ)) * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ)) := by
  intro v m₀
  have h2m0_eq : ((2 ^ m₀ : ℕ) : ℝ) = Real.exp ((m₀ : ℝ) * Real.log 2) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) m₀,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [h2m0_eq]; apply Real.exp_le_exp.mpr
  have hv_ge : 2 ≤ v := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hK
  have hlogn_ge : (2 : ℝ) ^ (v - 1) ≤ Real.log (n : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ K) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hn_lo)
    rw [Real.log_pow] at h1
    have hK_ge_2v : (2 : ℝ) ^ v ≤ (K : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h2v_mul : (2 : ℝ) ^ (v - 1) = (2 : ℝ) ^ v * (1 / 2 : ℝ) := by
      have hv1 : v = (v - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      (conv_rhs => rw [hv1, pow_succ]); ring
    have hmul : (2 : ℝ) ^ v * (1 / 2 : ℝ) ≤ (K : ℝ) * Real.log 2 :=
      mul_le_mul hK_ge_2v (le_of_lt real_log_two_ge_half) (by norm_num) (by positivity)
    linarith [h1, h2v_mul, hmul]
  have hloglog_ge : ((v - 1 : ℕ) : ℝ) / 2 ≤ Real.log (Real.log (n : ℝ)) := by
    have h1 : Real.log ((2 : ℝ) ^ (v - 1)) ≤ Real.log (Real.log (n : ℝ)) :=
      Real.log_le_log (by positivity) hlogn_ge
    rw [Real.log_pow] at h1
    have hmul : ((v - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ≤ ((v - 1 : ℕ) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left (le_of_lt real_log_two_ge_half) (Nat.cast_nonneg _)
    linarith [h1, hmul]
  have hv_lin : (v + 1 : ℝ) ≤ 6 * Real.log (Real.log (n : ℝ)) := by
    have hR : ((v + 1 : ℕ) : ℝ) ≤ 3 * ((v - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : v + 1 ≤ 3 * (v - 1))
    push_cast at hR; linarith
  have hv_sq : ((v + 1 : ℝ)) ^ 2 ≤ 36 * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ) := by
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (v + 1 : ℝ)) hv_lin 2
    rw [mul_pow, show (6 : ℝ) ^ 2 = 36 by norm_num,
      ← Real.rpow_natCast (Real.log (Real.log (n : ℝ))) 2] at hsq
    exact hsq
  have hm0_R : (m₀ : ℝ) = (B_ε : ℝ) * (v + 1 : ℝ) ^ 2 := by
    dsimp only [m₀]; rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  calc (m₀ : ℝ) * Real.log 2 ≤ (m₀ : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (le_of_lt real_log_two_lt_one) (Nat.cast_nonneg _)
    _ = (B_ε : ℝ) * (v + 1 : ℝ) ^ 2 := by rw [mul_one, hm0_R]
    _ ≤ (B_ε : ℝ) * (36 * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hv_sq (by positivity)
    _ = (36 * (B_ε : ℝ)) * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ) := by ring

private lemma exactErg_sum_pow2_ico (K v : ℕ) (hv : v ≤ K) :
    ∑ a ∈ Finset.Ico v (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ (K - v) := by
  have hgeom : ∀ N : ℕ, ∑ b ∈ Finset.range (N + 1), 2 ^ b + 1 = 2 ^ (N + 1) := by
    intro N; induction N with | zero => decide | succ k ih => rw [Finset.sum_range_succ, pow_succ']; omega
  have hnat : ∑ a ∈ Finset.Ico v (K + 1), 2 ^ (K - a) ≤ 2 * 2 ^ (K - v) := by
    have hsum_eq : ∑ a ∈ Finset.Ico v (K + 1), 2 ^ (K - a) = ∑ b ∈ Finset.range (K - v + 1), 2 ^ b := by
      refine Finset.sum_nbij' (fun a => K - a) (fun b => K - b) ?_ ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_Ico] at ha; rw [Finset.mem_range]; omega
      · intro b hb; rw [Finset.mem_range] at hb; rw [Finset.mem_Ico]; omega
      · intro a ha; rw [Finset.mem_Ico] at ha; omega
      · intro b hb; rw [Finset.mem_range] at hb; omega
      · intro _ _; rfl
    rw [hsum_eq]; have hg := hgeom (K - v); rw [pow_succ'] at hg; omega
  exact_mod_cast hnat

private lemma exactErg_v2_shell_split_density_le (E : Set ℕ) (K v : ℕ) (hv : v ≤ K + 1)
    (ρ_main ρ_tail : ℝ) (hρm : 0 ≤ ρ_main) (hρt : 0 ≤ ρ_tail)
    (hmain : ∀ a ∈ Finset.range v,
      (((dyadicShell E K).filter (fun n => v2 n = a)).card : ℝ) ≤ (2 : ℝ) ^ (K - a) * ρ_main)
    (htail : ∀ a ∈ Finset.Ico v (K + 1),
      (((dyadicShell E K).filter (fun n => v2 n = a)).card : ℝ) ≤ (2 : ℝ) ^ (K - a) * ρ_tail) :
    dyadicShellDensity E K ≤ 2 * ρ_main + 2 * ρ_tail / (2 : ℝ) ^ v := by
  let fiber : ℕ → Finset ℕ := fun a => (dyadicShell E K).filter (fun n => v2 n = a)
  have hpart : dyadicShell E K = (Finset.range (K + 1)).biUnion fiber := by
    ext n; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, fiber]
    constructor
    · intro hn; have hm := hn; rw [dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hm
      have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by decide)) hm.1.1
      have hv_lt : v2 n < K + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        (lt_of_le_of_lt (Nat.le_of_dvd hn_pos (two_pow_v2_dvd hn_pos)) hm.1.2)
      exact ⟨v2 n, hv_lt, hn, rfl⟩
    · rintro ⟨_, _, hn, _⟩; exact hn
  have hsum_all_two : ∑ a ∈ Finset.range (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ K := by
    rw [show Finset.range (K + 1) = Finset.Ico 0 (K + 1) by ext a; simp]
    simpa using exactErg_sum_pow2_ico K 0 (Nat.zero_le K)
  have hsum_tail_two : ∑ a ∈ Finset.Ico v (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v := by
    by_cases hvK : v = K + 1
    · subst hvK; simp; positivity
    · have hR := exactErg_sum_pow2_ico K v (by omega)
      have hpow : (2 : ℝ) ^ K = (2 : ℝ) ^ (K - v) * (2 : ℝ) ^ v := by
        conv_lhs => rw [show K = (K - v) + v by omega, pow_add]
      have hne : (2 : ℝ) ^ v ≠ 0 := by positivity
      rw [hpow]; calc _ ≤ 2 * (2 : ℝ) ^ (K - v) := hR
        _ = 2 * ((2 : ℝ) ^ (K - v) * (2 : ℝ) ^ v) / (2 : ℝ) ^ v := by field_simp
  have hsplit : Finset.range (K + 1) = Finset.range v ∪ Finset.Ico v (K + 1) := by
    ext a; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range v) (Finset.Ico v (K + 1)) := by
    rw [Finset.disjoint_left]; intro a h1 h2; rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  have hR_tot : ((dyadicShell E K).card : ℝ) ≤
      (∑ a ∈ Finset.range v, ((fiber a).card : ℝ)) + ∑ a ∈ Finset.Ico v (K + 1), ((fiber a).card : ℝ) := by
    have hR : ((dyadicShell E K).card : ℝ) ≤ ∑ a ∈ Finset.range (K + 1), ((fiber a).card : ℝ) := by
      exact_mod_cast (by rw [hpart]; exact Finset.card_biUnion_le)
    rwa [hsplit, Finset.sum_union hdisj] at hR
  have h1 : ∑ a ∈ Finset.range v, ((fiber a).card : ℝ) ≤ 2 * ρ_main * (2 : ℝ) ^ K :=
    calc _ ≤ ∑ a ∈ Finset.range v, (2 : ℝ) ^ (K - a) * ρ_main := Finset.sum_le_sum hmain
      _ = (∑ a ∈ Finset.range v, (2 : ℝ) ^ (K - a)) * ρ_main := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ a ∈ Finset.range (K + 1), (2 : ℝ) ^ (K - a)) * ρ_main :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
            (fun a ha => by rw [Finset.mem_range] at ha ⊢; omega) fun _ _ _ => by positivity) hρm
      _ ≤ (2 * (2 : ℝ) ^ K) * ρ_main := mul_le_mul_of_nonneg_right hsum_all_two hρm
      _ = 2 * ρ_main * (2 : ℝ) ^ K := by ring
  have h2 : ∑ a ∈ Finset.Ico v (K + 1), ((fiber a).card : ℝ) ≤ (2 * ρ_tail / (2 : ℝ) ^ v) * (2 : ℝ) ^ K :=
    calc _ ≤ ∑ a ∈ Finset.Ico v (K + 1), (2 : ℝ) ^ (K - a) * ρ_tail := Finset.sum_le_sum htail
      _ = (∑ a ∈ Finset.Ico v (K + 1), (2 : ℝ) ^ (K - a)) * ρ_tail := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * (2 : ℝ) ^ K / (2 : ℝ) ^ v) * ρ_tail := mul_le_mul_of_nonneg_right hsum_tail_two hρt
      _ = (2 * ρ_tail / (2 : ℝ) ^ v) * (2 : ℝ) ^ K := by ring
  unfold dyadicShellDensity; rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)]; linarith [hR_tot, h1, h2]

private lemma exactErg_v2_injOn (E : Set ℕ) (K a : ℕ) :
    Set.InjOn (fun n => n / 2 ^ a) (((dyadicShell E K).filter (fun n => v2 n = a)) : Set ℕ) := by
  intro n₁ hn₁ n₂ hn₂ heq
  rw [Finset.mem_coe, Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂
  have hp₁ : 0 < n₁ := lt_of_lt_of_le (Nat.pow_pos (by decide)) hn₁.1.1.1
  have hp₂ : 0 < n₂ := lt_of_lt_of_le (Nat.pow_pos (by decide)) hn₂.1.1.1
  have hd₁ : 2 ^ a ∣ n₁ := by rw [← hn₁.2]; exact two_pow_v2_dvd hp₁
  have hd₂ : 2 ^ a ∣ n₂ := by rw [← hn₂.2]; exact two_pow_v2_dvd hp₂
  change n₁ / 2 ^ a = n₂ / 2 ^ a at heq
  calc n₁ = 2 ^ a * (n₁ / 2 ^ a) := (Nat.mul_div_cancel' hd₁).symm
    _ = 2 ^ a * (n₂ / 2 ^ a) := by rw [heq]
    _ = n₂ := Nat.mul_div_cancel' hd₂

private lemma exactErg_v2_quot_bounds (E : Set ℕ) (K a n : ℕ) (ha : a ≤ K)
    (hn : n ∈ (dyadicShell E K).filter (fun n => v2 n = a)) :
    2 ^ K ≤ n ∧ n < 2 ^ (K + 1) ∧ 1 ≤ n ∧ n ∈ E ∧ 2 ^ a * (n / 2 ^ a) = n ∧
    (n / 2 ^ a) % 2 = 1 ∧ 2 ^ (K - a) ≤ n / 2 ^ a ∧ n / 2 ^ a < 2 ^ (K - a + 1) := by
  rw [Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
  rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, hn_E⟩, hvn⟩
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by decide)) hn_lo
  have hn_eq : 2 ^ a * (n / 2 ^ a) = n := Nat.mul_div_cancel' (by rw [← hvn]; exact two_pow_v2_dvd hn_pos)
  have h2Ka : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' ha]
  have h2Ka1 : 2 ^ (K + 1) = 2 ^ a * 2 ^ (K - a + 1) := by rw [← pow_add]; congr 1; omega
  exact ⟨hn_lo, hn_hi, hn_pos, hn_E, hn_eq, by rw [← hvn]; exact div_two_pow_v2_odd hn_pos,
    Nat.le_of_mul_le_mul_left (by rw [← h2Ka, hn_eq]; exact hn_lo) (by positivity),
    Nat.lt_of_mul_lt_mul_left (by rw [hn_eq, ← h2Ka1]; exact hn_hi)⟩

private lemma exactErg_v2_tail_fiber_le (E : Set ℕ) (K a : ℕ) (ha : a ≤ K) :
    (((dyadicShell E K).filter (fun n => v2 n = a)).card : ℝ) ≤ (2 : ℝ) ^ (K - a) * 1 := by
  rw [mul_one]
  have hmaps : ∀ n ∈ (dyadicShell E K).filter (fun n => v2 n = a),
      n / 2 ^ a ∈ Finset.Ico (2 ^ (K - a)) (2 ^ (K - a + 1)) := fun n hn => by
    obtain ⟨_, _, _, _, _, _, hlo, hhi⟩ := exactErg_v2_quot_bounds E K a n ha hn
    exact Finset.mem_Ico.mpr ⟨hlo, hhi⟩
  exact_mod_cast (Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps (exactErg_v2_injOn E K a)).trans_eq
    (by simp [Nat.pow_succ, Nat.mul_two] : (Finset.Ico (2 ^ (K - a)) (2 ^ (K - a + 1))).card = 2 ^ (K - a))

private lemma exactErg_even_to_odd_lift (α : ℝ) (hα : 1 ≤ α) (m₀ K : ℕ) (f : ℕ → ℝ) (E : Set ℕ)
    (C ρ : ℝ) (hC_nn : 0 ≤ C) (hρ_nn : 0 ≤ ρ)
    (hE_spec : ∀ n ∈ E, 1 ≤ n ∧ ∀ t ≤ Nat.floor (α * (Nat.log 2 n : ℝ)),
      f n < ((Nat.iterate collatzShortcut t n : ℕ) : ℝ))
    (hfloor : ∀ n : ℕ, 2 ^ K ≤ n → ((2 ^ m₀ : ℕ) : ℝ) ≤ f n)
    (hodd_bd : ∀ m : ℕ, m ≤ K →
      (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
          ∀ t ≤ Nat.floor (α * (m : ℝ)), 2 ^ m₀ < Nat.iterate collatzShortcut t u)).card : ℝ) ≤
        C * (2 : ℝ) ^ m * ρ) :
    dyadicShellDensity E K ≤ 4 * C * ρ := by
  have hmain : ∀ a ∈ Finset.range (K + 1),
      (((dyadicShell E K).filter (fun n => v2 n = a)).card : ℝ) ≤ (2 : ℝ) ^ (K - a) * (C * ρ) := by
    intro a ha; rw [Finset.mem_range] at ha; have ha_le : a ≤ K := Nat.lt_succ_iff.mp ha
    have hmaps : ∀ n ∈ (dyadicShell E K).filter (fun n => v2 n = a), n / 2 ^ a ∈
        (oddDyadicShell (K - a + 1)).filter (fun u : ℕ =>
          ∀ t_u ≤ Nat.floor (α * ((K - a : ℕ) : ℝ)), 2 ^ m₀ < Nat.iterate collatzShortcut t_u u) := by
      intro n hn
      obtain ⟨hn_lo, hn_hi, _, hn_E, hn_eq, hu_odd, hu_lo, hu_hi⟩ := exactErg_v2_quot_bounds E K a n ha_le hn
      have hlog_n : Nat.log 2 n = K := Nat.log_eq_of_pow_le_of_lt_pow hn_lo hn_hi
      have hu_exc_all : ∀ t_u ≤ Nat.floor (α * ((K - a : ℕ) : ℝ)), 2 ^ m₀ < Nat.iterate collatzShortcut t_u (n / 2 ^ a) := by
        intro t_u ht_u
        have ht_n : t_u + a ≤ Nat.floor (α * (Nat.log 2 n : ℝ)) := by
          rw [hlog_n]; refine Nat.le_floor ?_
          have ht_R : (t_u : ℝ) ≤ α * ((K - a : ℕ) : ℝ) := (Nat.cast_le.mpr ht_u).trans (Nat.floor_le (by positivity))
          have ha_R : (a : ℝ) ≤ α * (a : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) a]
          have hKa_R : ((K - a : ℕ) : ℝ) + (a : ℝ) = (K : ℝ) := by exact_mod_cast Nat.sub_add_cancel ha_le
          rw [Nat.cast_add]
          calc (t_u : ℝ) + (a : ℝ) ≤ α * ((K - a : ℕ) : ℝ) + α * (a : ℝ) := add_le_add ht_R ha_R
            _ = α * (K : ℝ) := by rw [← mul_add, hKa_R]
        have hstep := (hE_spec n hn_E).2 (t_u + a) ht_n
        have hiter : Nat.iterate collatzShortcut (t_u + a) n = Nat.iterate collatzShortcut t_u (n / 2 ^ a) := by
          rw [Function.iterate_add_apply, ← hn_eq, Nat.mul_div_right _ (by positivity), iterate_collatzShortcut_pow2_mul]
        rw [hiter] at hstep; exact Nat.cast_lt.mp (lt_of_le_of_lt (hfloor n hn_lo) hstep)
      rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico]
      simp only [Nat.add_sub_cancel]; exact ⟨⟨⟨hu_lo, hu_hi⟩, hu_odd⟩, hu_exc_all⟩
    have hcard_le : (((dyadicShell E K).filter (fun n => v2 n = a)).card : ℝ) ≤
        (((oddDyadicShell (K - a + 1)).filter (fun u : ℕ =>
          ∀ t_u ≤ Nat.floor (α * ((K - a : ℕ) : ℝ)), 2 ^ m₀ < Nat.iterate collatzShortcut t_u u)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps (exactErg_v2_injOn E K a)
    exact hcard_le.trans ((hodd_bd (K - a) (Nat.sub_le K a)).trans_eq (by ring))
  have hsp := exactErg_v2_shell_split_density_le E K (K + 1) le_rfl (C * ρ) 0 (mul_nonneg hC_nn hρ_nn) le_rfl
    hmain (fun a ha => by rw [Finset.mem_Ico] at ha; omega)
  have h1 : 2 * (C * ρ) + 2 * 0 / (2 : ℝ) ^ (K + 1) = 2 * C * ρ := by ring
  rw [h1] at hsp; linarith [hsp, mul_nonneg hC_nn hρ_nn]

/-- **Principal Declaration 2 (`unconditional_collatz_exact_ergodic_stopping_upper_bound`):**
For every `ε > 0`, there exists `C_ε > 0` such that almost all `n : ℕ` (`HasNatDensityOne`
together with `HasDyadicShellDecay` and `HasNaturalDensityZero` of the exceptional set) drop
below `exp (C_ε * (log (log n)) ^ 2)` within the exact ergodic stopping time
`t ≤ ⌊(2 / (2 - log 3 / log 2) + ε) * log₂ n⌋₊`. -/
theorem unconditional_collatz_exact_ergodic_stopping_upper_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C_ε : ℝ, 0 < C_ε ∧
    let α := ergodicGamma + ε
    let f : ℕ → ℝ := fun n => Real.exp (C_ε * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))
    let E_stop : Set ℕ := {n : ℕ | 1 ≤ n ∧
      ∀ t ≤ Nat.floor (α * (Nat.log 2 n : ℝ)), f n < ((Nat.iterate collatzShortcut t n : ℕ) : ℝ)}
    (∀ K : ℕ, 4 ≤ K →
      dyadicShellDensity E_stop K ≤ (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ))) ∧
    HasDyadicShellDecay E_stop ∧
    HasNaturalDensityZero E_stop ∧
    HasNatDensityOne (fun n => ¬ (1 ≤ n ∧
      ∀ t ≤ Nat.floor (α * (Nat.log 2 n : ℝ)), f n < ((Nat.iterate collatzShortcut t n : ℕ) : ℝ))) := by
  obtain ⟨M, m_min, hM, hm_min, hwin⟩ := parameterised_checkpoint_window_and_ergodic_step_budget ε hε
  let B_ε : ℕ := max (65536 * M ^ 2) m_min
  let C_ε : ℝ := 36 * (B_ε : ℝ)
  have hB_pos : 1 ≤ B_ε := le_trans (by nlinarith : 1 ≤ 65536 * M ^ 2) (le_max_left _ _)
  have hC_pos : 0 < C_ε := by dsimp [C_ε]; positivity
  refine ⟨C_ε, hC_pos, ?_⟩
  intro α f E_stop
  have hα_ge : 1 ≤ α := by linarith [erg_gamma_bounds.1]
  have hstep_budget : ∀ m : ℕ, m_min ≤ m →
      ∀ s ∈ Finset.Icc (10 * (m / 22) - 8 * (m / 512)) (10 * (m / 22)),
      ∀ S_val ∈ Finset.Icc (2 * s - (s / M + 1)) (2 * s + (s / M + 1)),
      ∀ d : ℕ, d ≤ 2 →
        10 * (Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val) + 3) ≤ 9 * m ∧
        S_val + Nat.floor (α * ((Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val) + d : ℕ) : ℝ)) ≤
          Nat.floor (α * (m : ℝ)) := fun m hm s hs S_val hS d hd =>
    let h1 := ((hwin m hm).2 s hs S_val hS).1 d hd; ⟨h1.1, h1.2.2⟩
  have hshell : ∀ K : ℕ, 4 ≤ K →
      dyadicShellDensity E_stop K ≤ (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ)) := by
    intro K hK
    let v := Nat.log 2 K; let r := 8 * (v + 1); let m₀ := B_ε * (v + 1) ^ 2
    have hm₀_min : m_min ≤ m₀ := by
      have h1 : 1 ≤ (v + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      calc m_min ≤ B_ε := le_max_right _ _
        _ = B_ε * 1 := (mul_one _).symm
        _ ≤ B_ε * (v + 1) ^ 2 := Nat.mul_le_mul_left _ h1
    have hodd_bd : ∀ m : ℕ, m ≤ K →
        (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
          ∀ t ≤ Nat.floor (α * (m : ℝ)), 2 ^ m₀ < Nat.iterate collatzShortcut t u)).card : ℝ) ≤
          ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1) *
            (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ)) :=
      fun m hmK => odd_ergodic_stopping_hierarchy α M m_min hM hm_min hstep_budget r K m₀ m
        hm₀_min hmK (exactErg_diag_guard B_ε K m hB_pos hmK)
    have hlift := exactErg_even_to_odd_lift α hα_ge m₀ K f E_stop
      (((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1))
      ((2 : ℝ) ^ (-(m₀ : ℝ) / ((256 * M ^ 2 : ℕ) : ℝ))) (by positivity) (by positivity)
      (fun n hn => hn) (fun n hn => exactErg_pow2_m0_le_exp B_ε K n hK hn) hodd_bd
    exact hlift.trans (exactErg_exp_absorption K M B_ε hM (le_max_left _ _))
  have hdecay : HasDyadicShellDecay E_stop := by
    rw [HasDyadicShellDecay, Metric.tendsto_atTop]
    intro ε₁ hε₁
    obtain ⟨M₀, hM₀⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)) |> fun ht => Metric.tendsto_atTop.mp ht ε₁ hε₁
    refine ⟨max 4 (2 ^ M₀), fun K hK => ?_⟩
    have hK4 : 4 ≤ K := le_trans (le_max_left _ _) hK
    have hv_ge : M₀ ≤ (Nat.log 2 K + 1) ^ 2 := by
      have hlog : M₀ ≤ Nat.log 2 K := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr
        (le_trans (le_max_right _ _) hK)
      have h1 : 1 ≤ Nat.log 2 K + 1 := by omega
      calc M₀ ≤ Nat.log 2 K + 1 := by omega
        _ ≤ (Nat.log 2 K + 1) ^ 2 := by nlinarith
    have hm0 := hM₀ ((Nat.log 2 K + 1) ^ 2) hv_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm0
    have hb := hshell K hK4
    rw [show (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ)) = (1 / 2 : ℝ) ^ ((Nat.log 2 K + 1) ^ 2) by
      rw [← Real.rpow_natCast (1 / 2 : ℝ), one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]] at hb
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by unfold dyadicShellDensity; positivity)]
    exact hb.trans_lt hm0
  have hnat0 : HasNaturalDensityZero E_stop := dyadic_shell_decay_implies_natural_density_zero E_stop hdecay
  have hnat1 : HasNatDensityOne (fun n => ¬ (1 ≤ n ∧
      ∀ t ≤ Nat.floor (α * (Nat.log 2 n : ℝ)), f n < ((Nat.iterate collatzShortcut t n : ℕ) : ℝ))) := by
    have hP_eq : {n : ℕ | ¬ ¬ (1 ≤ n ∧
        ∀ t ≤ Nat.floor (α * (Nat.log 2 n : ℝ)), f n < ((Nat.iterate collatzShortcut t n : ℕ) : ℝ))} = E_stop := by
      ext n; simp [E_stop]
    unfold HasNatDensityOne; rwa [hP_eq]
  exact ⟨hshell, hdecay, hnat0, hnat1⟩

/-! ## 2. Pre-Exhaustion Lower-Drift Concentration (`1 - (1 / 2) * log₂ 3`) -/

private lemma exactErg_shortcut_pos {x : ℕ} (hx : 1 ≤ x) :
    ∀ d : ℕ, 1 ≤ Nat.iterate collatzShortcut d x := by
  intro d; induction d generalizing x with
  | zero => exact hx
  | succ d ih => rw [Function.iterate_succ_apply]; refine ih (by unfold collatzShortcut; split_ifs <;> omega)

private lemma exactErg_shortcut_lower_lipschitz (d x : ℕ) :
    x ≤ 2 ^ d * Nat.iterate collatzShortcut d x := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply, pow_succ]
    have h1 : x ≤ 2 * collatzShortcut x := by unfold collatzShortcut; split_ifs <;> omega
    exact le_trans h1 (le_trans (Nat.mul_le_mul_left 2 (ih _)) (by ring_nf; exact le_rfl))

private lemma exactErg_shortcut_upper_lipschitz (d x : ℕ) (hx : 1 ≤ x) :
    Nat.iterate collatzShortcut d x ≤ 2 ^ d * x := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply, pow_succ]
    have h1 : collatzShortcut x ≤ 2 * x := by unfold collatzShortcut; split_ifs <;> omega
    exact le_trans (ih _ (exactErg_shortcut_pos hx 1)) (le_trans (Nat.mul_le_mul_left _ h1) (by ring_nf; exact le_rfl))

private lemma exactErg_syracuse_to_shortcut_lower (s t' u : ℕ) (hu_pos : 1 ≤ u) (hu_odd : u % 2 = 1) :
    let S := (syrHalvingTuple s u).sum; let d := if t' ≤ S then S - t' else t' - S
    3 ^ s * u ≤ 2 ^ (S + d) * Nat.iterate collatzShortcut t' u := by
  intro S d
  have haff := syracuse_word_affine_identity s u hu_pos
  have hiter : Nat.iterate syrOddStep s u = Nat.iterate collatzShortcut S u :=
    (iterate_collatzShortcut_halvingTuple_sum s u hu_pos hu_odd).symm
  have hcmp : Nat.iterate collatzShortcut S u ≤ 2 ^ d * Nat.iterate collatzShortcut t' u := by
    by_cases hle : t' ≤ S
    · have hd : d = S - t' := by dsimp only [d]; simp [hle]
      rw [show S = d + t' by omega, Function.iterate_add_apply]
      exact exactErg_shortcut_upper_lipschitz d _ (exactErg_shortcut_pos hu_pos t')
    · have hd : d = t' - S := by dsimp only [d]; simp [hle]
      rw [show t' = d + S by omega, Function.iterate_add_apply]
      exact exactErg_shortcut_lower_lipschitz d _
  calc 3 ^ s * u ≤ 3 ^ s * u + syracuseTupleC (syrHalvingTuple s u) := Nat.le_add_right _ _
    _ = 2 ^ S * Nat.iterate syrOddStep s u := haff.symm
    _ = 2 ^ S * Nat.iterate collatzShortcut S u := by rw [hiter]
    _ ≤ 2 ^ S * (2 ^ d * Nat.iterate collatzShortcut t' u) := Nat.mul_le_mul_left _ hcmp
    _ = 2 ^ (S + d) * Nat.iterate collatzShortcut t' u := by rw [pow_add]; ring

private lemma exactErg_log_add_linear_cutoff (B : ℕ) :
    ∃ K₀ : ℕ, 16 ≤ K₀ ∧ ∀ K ≥ K₀, B * (Nat.log 2 K + 10) ≤ K := by
  have h2t : ∀ t : ℕ, 12 ≤ t → t + 10 ≤ 2 ^ (t / 2) := by
    intro t ht; induction t using Nat.strong_induction_on with
    | ind t ih =>
      by_cases ht14 : t < 14
      · interval_cases t <;> decide
      · have hprev := ih (t - 2) (by omega) (by omega)
        rw [show t / 2 = (t - 2) / 2 + 1 by omega, pow_succ']; omega
  let b := Nat.log 2 (B + 1) + 1
  refine ⟨2 ^ (max 12 (2 * b)), ?_, fun K hK => ?_⟩
  · exact le_trans (by decide : 16 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  · have hB_lt : B ≤ 2 ^ b := by
      have h1 : B + 1 < 2 ^ b := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (B + 1); omega
    have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) hK
    have hlogK_ge : max 12 (2 * b) ≤ Nat.log 2 K :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) hK_pos.ne').mpr hK
    have hlin := h2t (Nat.log 2 K) (le_trans (le_max_left _ _) hlogK_ge)
    have htb : 2 * b ≤ Nat.log 2 K := le_trans (le_max_right _ _) hlogK_ge
    calc B * (Nat.log 2 K + 10) ≤ 2 ^ b * 2 ^ (Nat.log 2 K / 2) := Nat.mul_le_mul hB_lt hlin
      _ = 2 ^ (b + Nat.log 2 K / 2) := (pow_add _ _ _).symm
      _ ≤ 2 ^ Nat.log 2 K := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ K := Nat.pow_log_le_self 2 hK_pos.ne'

private lemma exactErg_linear_div_two_pow_le (Q : ℕ) (hQ : 1 ≤ Q) :
    ∃ K₁ : ℕ, 16 ≤ K₁ ∧ ∀ K ≥ K₁,
      ((K + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (K / Q) ≤ ((16 * Q ^ 2 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) := by
  have hsq : ∀ t : ℕ, 4 ≤ t → t ^ 2 ≤ 2 ^ t := by
    intro t ht; induction t, ht using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hk4 : 4 ≤ k := hk
      rw [pow_succ]
      exact le_trans (by nlinarith : (k + 1) ^ 2 ≤ k ^ 2 * 2) (Nat.mul_le_mul_right 2 ih)
  refine ⟨max 16 (5 * Q), le_max_left _ _, fun K hK => ?_⟩
  have hK5Q : 5 * Q ≤ K := le_trans (le_max_right _ _) hK
  have ht4 : 4 ≤ K / Q := (Nat.le_div_iff_mul_le hQ).mpr (by nlinarith)
  have hK_le_2t : K + 1 ≤ 2 * Q * (K / Q) := by
    have hdm := Nat.div_add_mod K Q; have hmod := Nat.mod_lt K hQ
    have h1 : K + 1 ≤ Q * (K / Q) + Q := by omega
    nlinarith
  have hnat : (K + 2) * (K + 1) ≤ (16 * Q ^ 2) * 2 ^ (K / Q) := by
    have h2 : (K + 2) * (K + 1) ≤ 2 * (K + 1) ^ 2 := by nlinarith
    have h3 : (K + 1) ^ 2 ≤ (2 * Q * (K / Q)) ^ 2 := Nat.pow_le_pow_left hK_le_2t 2
    have h4 : (K / Q) ^ 2 ≤ 2 ^ (K / Q) := hsq (K / Q) ht4
    calc (K + 2) * (K + 1) ≤ 2 * (K + 1) ^ 2 := h2
      _ ≤ 2 * (2 * Q * (K / Q)) ^ 2 := Nat.mul_le_mul_left 2 h3
      _ = 8 * Q ^ 2 * (K / Q) ^ 2 := by ring
      _ ≤ 8 * Q ^ 2 * 2 ^ (K / Q) := Nat.mul_le_mul_left _ h4
      _ ≤ (16 * Q ^ 2) * 2 ^ (K / Q) := by nlinarith [show 0 < 2 ^ (K / Q) by positivity]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hnat

private lemma exactErg_good_orbit_above_floor (β η : ℝ) (hβ0 : 0 < β) (hη : 0 < η)
    (M K a n t s S d : ℕ) (hM : 8 / η ≤ (M : ℝ)) (hn_lo : 2 ^ K ≤ n) (hn_pos : 1 ≤ n)
    (ht_le : (t : ℝ) ≤ β * (K : ℝ)) (hs_lo : β * (K : ℝ) / 2 - ((Nat.log 2 K + 5 : ℕ) : ℝ) / 2 ≤ (s : ℝ))
    (hs_le : s ≤ K) (hS_le : S + d + a ≤ t + 2 * (s / M) + 4)
    (hK_v : ((Nat.log 2 K + 10 : ℕ) : ℝ) ≤ η / 4 * (K : ℝ))
    (hpow_orbit : 3 ^ s * n ≤ 2 ^ (S + d + a) * Nat.iterate collatzShortcut t n) :
    (n : ℝ) ^ (1 - β / ergodicGamma - η) ≤ ((Nat.iterate collatzShortcut t n : ℕ) : ℝ) := by
  have hl2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hL32_lt2 : Real.log 3 / Real.log 2 < 2 := by linarith [erg_log2_3_bounds.2]
  have hL32_pos : 0 < Real.log 3 / Real.log 2 := div_pos (Real.log_pos (by norm_num)) hl2_pos
  have h_rpow_eq : (2 : ℝ) ^ ((s : ℝ) * (Real.log 3 / Real.log 2) - ((S + d + a : ℕ) : ℝ)) =
      (3 : ℝ) ^ s / (2 : ℝ) ^ (S + d + a) := by
    have h2L : (2 : ℝ) ^ (Real.log 3 / Real.log 2) = 3 := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : Real.log 2 * (Real.log 3 / Real.log 2) = Real.log 3 := by field_simp
      rw [this, Real.exp_log (by norm_num)]
    rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, mul_comm (s : ℝ),
      Real.rpow_mul (by norm_num), h2L, Real.rpow_natCast]
  have hsM_le : ((s / M : ℕ) : ℝ) ≤ (η / 8) * (K : ℝ) := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith [div_pos (by norm_num : (0 : ℝ) < 8) hη]
    have h1 : ((s / M : ℕ) : ℝ) ≤ (s : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hM_pos]; exact_mod_cast Nat.div_mul_le_self s M
    have h2 : (s : ℝ) / (M : ℝ) ≤ (K : ℝ) / (8 / η) :=
      div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast hs_le) (div_pos (by norm_num) hη) hM
    have h3 : (K : ℝ) / (8 / η) = (η / 8) * (K : ℝ) := by field_simp
    linarith
  have hgam_eq : 1 / ergodicGamma = 1 - (1 / 2) * (Real.log 3 / Real.log 2) := by
    unfold ergodicGamma; rw [one_div_div]; ring
  have hexp_ge : -(β / ergodicGamma + η) * (K : ℝ) ≤
      (s : ℝ) * (Real.log 3 / Real.log 2) - ((S + d + a : ℕ) : ℝ) := by
    have hSda_R : ((S + d + a : ℕ) : ℝ) ≤ β * (K : ℝ) + 2 * ((s / M : ℕ) : ℝ) + 4 := by
      have h1 : ((S + d + a : ℕ) : ℝ) ≤ (t : ℝ) + 2 * ((s / M : ℕ) : ℝ) + 4 := by exact_mod_cast hS_le
      linarith
    have h_sL : (β * (K : ℝ) / 2) * (Real.log 3 / Real.log 2) -
        ((Nat.log 2 K + 5 : ℕ) : ℝ) ≤ (s : ℝ) * (Real.log 3 / Real.log 2) := by
      have hm1 := mul_le_mul_of_nonneg_right hs_lo hL32_pos.le
      have hm2 : ((Nat.log 2 K + 5 : ℕ) : ℝ) / 2 * (Real.log 3 / Real.log 2) ≤
          ((Nat.log 2 K + 5 : ℕ) : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 K + 5)]
      linarith
    have h_K_bg : (β / ergodicGamma) * (K : ℝ) = β * (K : ℝ) - (β * (K : ℝ) / 2) * (Real.log 3 / Real.log 2) := by
      rw [div_eq_mul_one_div, hgam_eq]; ring
    have hv4 : ((Nat.log 2 K + 5 : ℕ) : ℝ) + 4 ≤ ((Nat.log 2 K + 10 : ℕ) : ℝ) := by push_cast; linarith
    linarith [hSda_R, h_sL, hsM_le, hK_v, hv4, h_K_bg]
  have hn_pos_R : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have h_neg_exp : -(β / ergodicGamma + η) < 0 := by
    have : 0 < β / ergodicGamma := div_pos hβ0 (by linarith [erg_gamma_bounds.1]); linarith
  have hn_rpow_le : (n : ℝ) ^ (-(β / ergodicGamma + η)) ≤
      (2 : ℝ) ^ ((s : ℝ) * (Real.log 3 / Real.log 2) - ((S + d + a : ℕ) : ℝ)) := by
    have h1 : (n : ℝ) ^ (-(β / ergodicGamma + η)) ≤ ((2 : ℝ) ^ K) ^ (-(β / ergodicGamma + η)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hn_lo) h_neg_exp.le
    have h2 : ((2 : ℝ) ^ K) ^ (-(β / ergodicGamma + η)) = (2 : ℝ) ^ (-(β / ergodicGamma + η) * (K : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_mul (by norm_num), mul_comm]
    exact h1.trans (h2.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge))
  have hpow_R : (3 : ℝ) ^ s * (n : ℝ) ≤ (2 : ℝ) ^ (S + d + a) * ((Nat.iterate collatzShortcut t n : ℕ) : ℝ) := by
    exact_mod_cast hpow_orbit
  have hdiv_R : (n : ℝ) * ((3 : ℝ) ^ s / (2 : ℝ) ^ (S + d + a)) ≤ ((Nat.iterate collatzShortcut t n : ℕ) : ℝ) := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (S + d + a))]; linarith
  calc (n : ℝ) ^ (1 - β / ergodicGamma - η)
      = (n : ℝ) ^ ((1 : ℝ) + (-(β / ergodicGamma + η))) := by congr 1; ring
    _ = (n : ℝ) * (n : ℝ) ^ (-(β / ergodicGamma + η)) := by rw [Real.rpow_add hn_pos_R, Real.rpow_one]
    _ ≤ (n : ℝ) * (2 : ℝ) ^ ((s : ℝ) * (Real.log 3 / Real.log 2) - ((S + d + a : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hn_rpow_le hn_pos_R.le
    _ = (n : ℝ) * ((3 : ℝ) ^ s / (2 : ℝ) ^ (S + d + a)) := by rw [h_rpow_eq]
    _ ≤ ((Nat.iterate collatzShortcut t n : ℕ) : ℝ) := hdiv_R

private lemma exactErg_budget_nat_bound (t a s S_v M : ℕ)
    (ha_t : a ≤ t) (hs_eq : s = (t - a) / 2) (hS2 : S_v ≤ 2 * s + (s / M + 1)) :
    let t' := t - a; let d := if t' ≤ S_v then S_v - t' else t' - S_v
    S_v + d + a ≤ t + 2 * (s / M) + 4 := by
  intro t' d; dsimp only [d, t']; split_ifs with h <;> omega

private lemma exactErg_lower_fiber_params (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (M D_β Q K t a s : ℕ) (hM_beta : 2 / (1 - β) ≤ (M : ℝ)) (hD_ge : 4 / β ≤ (D_β : ℝ))
    (hQ_eq : Q = D_β * (8 * M ^ 2)) (ht_eq : t = Nat.floor (β * (K : ℝ)))
    (hlogK_le : Nat.log 2 K + 10 ≤ K) (h8M_log : 8 * M * (Nat.log 2 K + 10) ≤ K)
    (h4D_log : 4 * D_β * (Nat.log 2 K + 10) ≤ K) (ha_v : a ≤ Nat.log 2 K + 1)
    (ha_t : a ≤ t) (hs_eq : s = (t - a) / 2) :
    β * (K : ℝ) / 2 - ((Nat.log 2 K + 5 : ℕ) : ℝ) / 2 ≤ (s : ℝ) ∧
    2 * s + (s / M + 1) ≤ (K - a) - 1 ∧ K / Q ≤ (s / M + 1) / (8 * M) := by
  set t' := t - a
  have ht_R : (t : ℝ) ≤ β * (K : ℝ) := by rw [ht_eq]; exact Nat.floor_le (by positivity)
  have hs_lo_R : β * (K : ℝ) / 2 - ((Nat.log 2 K + 5 : ℕ) : ℝ) / 2 ≤ (s : ℝ) := by
    have h2 : β * (K : ℝ) < (t : ℝ) + 1 := by rw [ht_eq]; exact Nat.lt_floor_add_one _
    have h3 : (t' : ℝ) ≤ 2 * (s : ℝ) + 1 := by exact_mod_cast (by omega : t' ≤ 2 * s + 1)
    have h4 : (t : ℝ) ≤ (t' : ℝ) + (a : ℝ) := by exact_mod_cast (by omega : t ≤ t' + a)
    have ha_R : (a : ℝ) ≤ ((Nat.log 2 K + 1 : ℕ) : ℝ) := by exact_mod_cast ha_v
    have hlog5 : ((Nat.log 2 K + 1 : ℕ) : ℝ) + 2 ≤ ((Nat.log 2 K + 5 : ℕ) : ℝ) := by push_cast; linarith
    linarith
  have hhor : 2 * s + (s / M + 1) ≤ (K - a) - 1 := by
    have ht_K : t ≤ K := by exact_mod_cast le_trans ht_R (by nlinarith : β * (K : ℝ) ≤ (K : ℝ))
    have h2s_le : 2 * (s : ℝ) ≤ β * (K : ℝ) - (a : ℝ) := by
      have h1 : (2 * s : ℝ) ≤ (t' : ℝ) := by exact_mod_cast (by omega : 2 * s ≤ t')
      have h2 : (t' : ℝ) + (a : ℝ) = (t : ℝ) := by exact_mod_cast Nat.sub_add_cancel ha_t
      linarith
    have hsM_le : ((s / M : ℕ) : ℝ) ≤ (1 - β) / 4 * (K : ℝ) := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (div_pos (by norm_num) (by linarith)) hM_beta
      have h1 : ((s / M : ℕ) : ℝ) ≤ (s : ℝ) / (M : ℝ) := by rw [le_div_iff₀ hM_pos]; exact_mod_cast Nat.div_mul_le_self s M
      have h2sK : (s : ℝ) ≤ (K : ℝ) / 2 := by
        have : (2 : ℝ) * (s : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 2 * s ≤ K)
        linarith
      have h2 : (s : ℝ) / (M : ℝ) ≤ ((K : ℝ) / 2) / (2 / (1 - β)) :=
        div_le_div₀ (by positivity) h2sK (div_pos (by norm_num) (by linarith)) hM_beta
      have h3 : ((K : ℝ) / 2) / (2 / (1 - β)) = (1 - β) / 4 * (K : ℝ) := by field_simp; ring
      linarith
    have hgap_K : 3 ≤ (1 - β) / 2 * (K : ℝ) := by
      have h1 : 8 * (M : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < Nat.log 2 K + 10)) h8M_log
      have h2 : 8 * (2 / (1 - β)) ≤ 8 * (M : ℝ) := mul_le_mul_of_nonneg_left hM_beta (by norm_num)
      have h3 : 16 / (1 - β) ≤ (K : ℝ) := le_trans (le_trans (by ring_nf; exact le_rfl) h2) h1
      rw [div_le_iff₀ (by linarith)] at h3; linarith
    have hKa_R : ((K - a - 1 : ℕ) : ℝ) + (a : ℝ) + 1 = (K : ℝ) := by exact_mod_cast (by omega : K - a - 1 + a + 1 = K)
    exact_mod_cast (by push_cast; linarith : ((2 * s + (s / M + 1) : ℕ) : ℝ) ≤ ((K - a - 1 : ℕ) : ℝ))
  have hexp_Q : K / Q ≤ (s / M + 1) / (8 * M) := by
    have hs_D : K / D_β ≤ s := by
      have hD_pos : (0 : ℝ) < (D_β : ℝ) := lt_of_lt_of_le (div_pos (by norm_num) hβ0) hD_ge
      have h4bD : 4 ≤ (D_β : ℝ) * β := (div_le_iff₀ hβ0).mp hD_ge
      have h1 : (K : ℝ) / (D_β : ℝ) ≤ (β / 4) * (K : ℝ) := by rw [div_le_iff₀ hD_pos]; nlinarith
      have h3 : ((Nat.log 2 K + 5 : ℕ) : ℝ) ≤ (K : ℝ) / (4 * (D_β : ℝ)) := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact_mod_cast le_trans (Nat.mul_le_mul_left _ (by omega : Nat.log 2 K + 5 ≤ Nat.log 2 K + 10)) h4D_log
      have h4 : (K : ℝ) / (4 * (D_β : ℝ)) ≤ (β / 16) * (K : ℝ) := by rw [div_le_iff₀ (by positivity)]; nlinarith
      have hdiv_R : ((K / D_β : ℕ) : ℝ) ≤ (K : ℝ) / (D_β : ℝ) := by rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self K D_β
      exact_mod_cast hdiv_R.trans (by linarith : (K : ℝ) / (D_β : ℝ) ≤ (s : ℝ))
    have h1 : K / Q ≤ s / (8 * M ^ 2) := by rw [hQ_eq, ← Nat.div_div_eq_div_mul]; exact Nat.div_le_div_right hs_D
    have h2 : s / (8 * M ^ 2) = (s / M) / (8 * M) := by
      rw [Nat.div_div_eq_div_mul s M (8 * M), show M * (8 * M) = 8 * M ^ 2 by ring]
    rw [h2] at h1; exact le_trans h1 (Nat.div_le_div_right (Nat.le_succ _))
  exact ⟨hs_lo_R, hhor, hexp_Q⟩

private lemma exactErg_lower_fiber_bound (E : Set ℕ) (β η : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η)
    (M D_β Q K v t a : ℕ) (hM4 : 4 ≤ M) (hM_beta : 2 / (1 - β) ≤ (M : ℝ)) (hM_eta : 8 / η ≤ (M : ℝ))
    (hD_ge : 4 / β ≤ (D_β : ℝ)) (hQ_eq : Q = D_β * (8 * M ^ 2))
    (hv_eq : v = Nat.log 2 K + 1) (ht_eq : t = Nat.floor (β * (K : ℝ)))
    (hlogK_le : Nat.log 2 K + 10 ≤ K) (h8M_log : 8 * M * (Nat.log 2 K + 10) ≤ K)
    (h4D_log : 4 * D_β * (Nat.log 2 K + 10) ≤ K) (hK_eta : ((Nat.log 2 K + 10 : ℕ) : ℝ) ≤ η / 4 * (K : ℝ))
    (ht_ge_v : v ≤ t) (ha : a < v)
    (hE_spec : ∀ n ∈ E, 1 ≤ n ∧
      ((Nat.iterate collatzShortcut (Nat.floor (β * (Nat.log 2 n : ℝ))) n : ℕ) : ℝ) <
        (n : ℝ) ^ (1 - β / ergodicGamma - η)) :
    (((dyadicShell E K).filter (fun n => v2 n = a)).card : ℝ) ≤
      (2 : ℝ) ^ (K - a) * (((K + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (K / Q)) := by
  have ha_le : a ≤ K := by omega
  have hKa1 : 1 ≤ K - a := by omega
  set t' := t - a; set s := t' / 2
  have ht_R : (t : ℝ) ≤ β * (K : ℝ) := by rw [ht_eq]; exact Nat.floor_le (by positivity)
  have ht_le_K : t ≤ K := by exact_mod_cast le_trans ht_R (by nlinarith : β * (K : ℝ) ≤ (K : ℝ))
  have hs_le_K : s ≤ K := by omega
  obtain ⟨hs_lo_R, hhor, hexp_Q⟩ := exactErg_lower_fiber_params β hβ0 hβ1 M D_β Q K t a s
    hM_beta hD_ge hQ_eq ht_eq hlogK_le h8M_log h4D_log (by omega) (Nat.le_trans ha.le ht_ge_v) rfl
  have hmaps : ∀ n ∈ (dyadicShell E K).filter (fun n => v2 n = a), n / 2 ^ a ∈
      (oddDyadicShell (K - a + 1)).filter (fun x : ℕ =>
        ¬ ∃ S ∈ Finset.Icc (2 * s - (s / M + 1)) (2 * s + (s / M + 1)),
          syrHalvingTuple s x ∈ goodDriftSlice s S (s / M + 1)) := by
    intro n hn
    obtain ⟨hn_lo, hn_hi, hn_pos, hn_E, hn_eq, hu_odd, hu_lo, hu_hi⟩ := exactErg_v2_quot_bounds E K a n ha_le hn
    have hn_lt := (hE_spec n hn_E).2
    refine Finset.mem_filter.mpr ⟨by rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico, Nat.add_sub_cancel]; exact ⟨⟨hu_lo, hu_hi⟩, hu_odd⟩, ?_⟩
    rintro ⟨S_v, hSv, hg⟩; rw [goodDriftSlice, Finset.mem_filter, posTuplesLe_mem_iff] at hg; rw [Finset.mem_Icc] at hSv
    let d := if t' ≤ S_v then S_v - t' else t' - S_v
    have hu_pos : 1 ≤ n / 2 ^ a := le_trans (Nat.one_le_pow _ _ (by decide)) hu_lo
    have horb := exactErg_syracuse_to_shortcut_lower s t' (n / 2 ^ a) hu_pos hu_odd
    rw [hg.2.1] at horb
    have horb_n : 3 ^ s * n ≤ 2 ^ (S_v + d + a) * Nat.iterate collatzShortcut t n := by
      have ht_step : Nat.iterate collatzShortcut t n = Nat.iterate collatzShortcut t' (n / 2 ^ a) := by
        rw [show t = t' + a from (Nat.sub_add_cancel (by omega : a ≤ t)).symm, Function.iterate_add_apply,
          ← hn_eq, Nat.mul_div_right _ (by positivity), iterate_collatzShortcut_pow2_mul]
      rw [ht_step]; conv_lhs => rw [← hn_eq]
      calc 3 ^ s * (2 ^ a * (n / 2 ^ a)) = 2 ^ a * (3 ^ s * (n / 2 ^ a)) := by ring
        _ ≤ 2 ^ a * (2 ^ (S_v + d) * Nat.iterate collatzShortcut t' (n / 2 ^ a)) := Nat.mul_le_mul_left _ horb
        _ = 2 ^ (S_v + d + a) * Nat.iterate collatzShortcut t' (n / 2 ^ a) := by rw [pow_add, pow_add]; ring
    rw [Nat.log_eq_of_pow_le_of_lt_pow hn_lo hn_hi, ← ht_eq] at hn_lt
    have hS_bd := exactErg_budget_nat_bound t a s S_v M (Nat.le_trans ha.le ht_ge_v) rfl hSv.2
    have hge := exactErg_good_orbit_above_floor β η hβ0 hη M K a n t s S_v d hM_eta hn_lo hn_pos ht_R hs_lo_R hs_le_K
      hS_bd hK_eta horb_n
    linarith
  have hcard_inj : (((dyadicShell E K).filter (fun n => v2 n = a)).card : ℝ) ≤
      (((oddDyadicShell (K - a + 1)).filter (fun x =>
        ¬ ∃ S ∈ Finset.Icc (2 * s - (s / M + 1)) (2 * s + (s / M + 1)),
          syrHalvingTuple s x ∈ goodDriftSlice s S (s / M + 1))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps (exactErg_v2_injOn E K a)
  have hcher := oddDyadicShell_syrHalvingTuple_symmetric_chernoff_tail (K - a) s M hKa1 (by omega : 2 ≤ M) hhor
  dsimp only at hcher
  have hodd_card : ((oddDyadicShell (K - a + 1)).card : ℝ) ≤ (2 : ℝ) ^ (K - a) := by
    rw [oddDyadicShell_card_local (by omega)]
    exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega : K - a + 1 - 2 ≤ K - a)
  have hs2_le : ((s + 2 : ℕ) : ℝ) ≤ ((K + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : s + 2 ≤ K + 2)
  have hfrac_le : ((s + 2 : ℕ) : ℝ) / (2 : ℝ) ^ ((s / M + 1) / (8 * M)) ≤
      ((K + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (K / Q) :=
    div_le_div₀ (by positivity) hs2_le (by positivity) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp_Q)
  refine le_trans hcard_inj (le_trans (le_of_eq_of_le ?_ hcher) (mul_le_mul hodd_card hfrac_le (by positivity) (by positivity)))
  congr 1; apply congrArg Finset.card; ext x; simp only [Finset.mem_filter]

/-- **Principal Declaration 3 (`pre_exhaustion_ergodic_drift_lower_concentration`):**
Certifies `1 / ergodicGamma = 1 - (1 / 2) * (Real.log 3 / Real.log 2)` unconditionally and proves
that for every `β ∈ (0, 1)` and `η > 0`, `Nat.iterate collatzShortcut ⌊β * log₂ n⌋₊ n ≥ n ^ (1 - β / ergodicGamma - η)`
holds in full `HasNatDensityOne` (with `HasDyadicShellDecay` and `HasNaturalDensityZero` of the
exceptional set). -/
theorem pre_exhaustion_ergodic_drift_lower_concentration (β η : ℝ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hη : 0 < η) :
    let E_lo : Set ℕ := {n : ℕ | 1 ≤ n ∧
      ((Nat.iterate collatzShortcut (Nat.floor (β * (Nat.log 2 n : ℝ))) n : ℕ) : ℝ) <
        (n : ℝ) ^ (1 - β / ergodicGamma - η)}
    (1 / ergodicGamma = 1 - (1 / 2) * (Real.log 3 / Real.log 2)) ∧
    HasDyadicShellDecay E_lo ∧
    HasNaturalDensityZero E_lo ∧
    HasNatDensityOne (fun n => ¬ (1 ≤ n ∧
      ((Nat.iterate collatzShortcut (Nat.floor (β * (Nat.log 2 n : ℝ))) n : ℕ) : ℝ) <
        (n : ℝ) ^ (1 - β / ergodicGamma - η))) := by
  intro E_lo
  have hrate : 1 / ergodicGamma = 1 - (1 / 2) * (Real.log 3 / Real.log 2) := by
    unfold ergodicGamma; rw [one_div_div]; ring
  let M : ℕ := max 4 (max (Nat.ceil (2 / (1 - β)) + 1) (Nat.ceil (8 / η) + 1))
  have hM4 : 4 ≤ M := le_max_left _ _
  have hM_beta : 2 / (1 - β) ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_max_right 4 _))))
  have hM_eta : 8 / η ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_right 4 _))))
  let D_β : ℕ := Nat.ceil (4 / β) + 1
  have hD_ge : 4 / β ≤ (D_β : ℝ) := (Nat.le_ceil (4 / β)).trans (by exact_mod_cast Nat.le_succ _)
  have hD_pos : 1 ≤ D_β := by dsimp [D_β]; omega
  let Q : ℕ := D_β * (8 * M ^ 2)
  have hQ_pos : 1 ≤ Q := by dsimp [Q]; nlinarith [Nat.one_le_pow 2 M (by omega)]
  let B_cut : ℕ := max (8 * M) (max (Nat.ceil (4 / η) + 1) (4 * D_β))
  obtain ⟨K₀, hK0_16, hK0_cut⟩ := exactErg_log_add_linear_cutoff B_cut
  obtain ⟨K₁, hK1_16, hK1_div⟩ := exactErg_linear_div_two_pow_le Q hQ_pos
  have hshell_bound : ∀ K : ℕ, max K₀ K₁ ≤ K →
      dyadicShellDensity E_lo K ≤
        2 * (((16 * Q ^ 2 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)) + 2 / ((K + 1 : ℕ) : ℝ) := by
    intro K hK
    have hK_K0 : K₀ ≤ K := le_trans (le_max_left _ _) hK
    have hcut := hK0_cut K hK_K0
    have h8M_log : 8 * M * (Nat.log 2 K + 10) ≤ K := le_trans (Nat.mul_le_mul_right _ (le_max_left _ _)) hcut
    have hlogK_le : Nat.log 2 K + 10 ≤ K :=
      le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 8 * M)) h8M_log
    have h4D_log : 4 * D_β * (Nat.log 2 K + 10) ≤ K :=
      le_trans (Nat.mul_le_mul_right _ (le_trans (le_max_right _ _) (le_max_right (8 * M) _))) hcut
    have hK_eta : ((Nat.log 2 K + 10 : ℕ) : ℝ) ≤ η / 4 * (K : ℝ) := by
      have hceil_B : Nat.ceil (4 / η) ≤ B_cut :=
        le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_max_right (8 * M) _))
      have h1 : (Nat.ceil (4 / η) : ℝ) * ((Nat.log 2 K + 10 : ℕ) : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast le_trans (Nat.mul_le_mul_right _ hceil_B) hcut
      have h3 : (4 / η) * ((Nat.log 2 K + 10 : ℕ) : ℝ) ≤ (K : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)) h1
      rw [div_mul_eq_mul_div, div_le_iff₀ hη] at h3; linarith
    let v := Nat.log 2 K + 1; let t := Nat.floor (β * (K : ℝ))
    have ht_ge_v : v ≤ t := by
      have hR : 4 * (D_β : ℝ) * (v : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_trans (Nat.mul_le_mul_left _ (by dsimp [v]; omega)) h4D_log
      have hmul : (4 / β) * (v : ℝ) ≤ (K : ℝ) / 4 := le_trans (mul_le_mul_of_nonneg_right hD_ge (by positivity)) (by linarith)
      have hdiv : (v : ℝ) ≤ (β / 16) * (K : ℝ) := by rw [div_mul_eq_mul_div, div_le_iff₀ hβ0] at hmul; linarith
      have h4K : 4 * (D_β : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < Nat.log 2 K + 10)) h4D_log
      have h16b : 16 ≤ (K : ℝ) * β := (div_le_iff₀ hβ0).mp (by linarith [mul_le_mul_of_nonneg_left hD_ge (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) * (4 / β) = 16 / β by ring])
      exact Nat.le_floor (by linarith)
    have hmain : ∀ a ∈ Finset.range v,
        (((dyadicShell E_lo K).filter (fun n => v2 n = a)).card : ℝ) ≤ (2 : ℝ) ^ (K - a) * (((K + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (K / Q)) :=
      fun a ha => exactErg_lower_fiber_bound E_lo β η hβ0 hβ1 hη M D_β Q K v t a hM4 hM_beta hM_eta hD_ge rfl
        rfl rfl hlogK_le h8M_log h4D_log hK_eta ht_ge_v (Finset.mem_range.mp ha) (fun n hn => hn)
    have hsp := exactErg_v2_shell_split_density_le E_lo K v (by dsimp [v]; omega)
      (((K + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (K / Q)) 1 (by positivity) (by norm_num) hmain
      (fun a ha => exactErg_v2_tail_fiber_le E_lo K a (Nat.le_of_lt_succ (Finset.mem_Ico.mp ha).2))
    have hv_ge_K : ((K + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ v := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) K)
    linarith [hsp, mul_le_mul_of_nonneg_left (hK1_div K (le_trans (le_max_right _ _) hK)) (by norm_num : (0 : ℝ) ≤ 2),
      div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by positivity) hv_ge_K]
  have hrhs : Filter.Tendsto (fun K : ℕ => 2 * (((16 * Q ^ 2 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)) + 2 / ((K + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    have hK_top : Filter.Tendsto (fun K : ℕ => ((K + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]; intro b; obtain ⟨m, hm⟩ := exists_nat_ge b
      exact ⟨m, fun K hK => le_trans hm (by exact_mod_cast (by omega : m ≤ K + 1))⟩
    have hadd := (((tendsto_const_nhds (x := ((16 * Q ^ 2 : ℕ) : ℝ))).div_atTop hK_top).const_mul 2).add
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hK_top)
    rw [mul_zero, add_zero] at hadd; exact hadd
  have hdecay : HasDyadicShellDecay E_lo := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Filter.Eventually.of_forall fun K => by unfold dyadicShellDensity; positivity)
    (Filter.eventually_atTop.mpr ⟨max K₀ K₁, hshell_bound⟩)
  have hnat0 : HasNaturalDensityZero E_lo := dyadic_shell_decay_implies_natural_density_zero E_lo hdecay
  have hnat1 : HasNatDensityOne (fun n => ¬ (1 ≤ n ∧
      ((Nat.iterate collatzShortcut (Nat.floor (β * (Nat.log 2 n : ℝ))) n : ℕ) : ℝ) < (n : ℝ) ^ (1 - β / ergodicGamma - η))) := by
    have hP_eq : {n : ℕ | ¬ ¬ (1 ≤ n ∧ ((Nat.iterate collatzShortcut (Nat.floor (β * (Nat.log 2 n : ℝ))) n : ℕ) : ℝ) <
      (n : ℝ) ^ (1 - β / ergodicGamma - η))} = E_lo := by ext n; simp [E_lo]
    unfold HasNatDensityOne; rwa [hP_eq]
  exact ⟨hrate, hdecay, hnat0, hnat1⟩

end PostTaoBridge.ExactErgodicStoppingTimeLaw

/- APAF Bioinformatics | ExactErgodicStoppingTimeLaw.lean | Approved | 2026-12-07 -/
