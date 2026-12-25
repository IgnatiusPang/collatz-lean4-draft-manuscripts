/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.DyadicShellNaturalDensity
import PostTaoBridge.OddCHalvingTupleTransferBase
import PostTaoBridge.OddCFixedFloorCheckpointCore
import PostTaoBridge.OddCModularTwistedTransferCore

/-!
# Odd-`c` Log-Averaging First-Passage Base & Outer Reduction (`1A-ii` Phase 1)

Standalone odd-`c` port of Layer 0A (`LogAveragingPassOpt.lean`) and the `ℕ`-to-`ℤ` bridge
connecting `#236` (`collatzShortcutC`, `collatzOrbitMinC`) to `#229` (`collatzShortcutInt`,
`collatzOrbitAbsMinC`, `TaoTheorem13HarmonicC`), reusing `DyadicShellNaturalDensity.logWeight`
and `logNorm` directly over `Set ℕ → ℕ → ℝ`.

Honest scope: `collatz_conjecture_closed = false`. The remaining `11` internal `FirstPassage*`
files stay isolated behind `SyracuseFirstPassageStabilizationC c`.
-/

namespace PostTaoBridge.OddCLogAveragingPassOptBase

open scoped BigOperators Classical
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCModularTwistedTransferCore

noncomputable section

/-! ## 1. Exact `ℕ`-to-`ℤ` Shortcut & Orbit-Infimum Bridge -/

/-- Exact compatibility between signed-`ℤ` `collatzShortcutInt` and `ℕ`-valued `collatzShortcutC`. -/
theorem collatzShortcutInt_natCast_eq (c n : ℕ) :
    collatzShortcutInt (c : ℤ) (n : ℤ) = (collatzShortcutC c n : ℤ) := by
  unfold collatzShortcutInt collatzShortcutC
  by_cases h : n % 2 = 0
  · have hz : (n : ℤ) % 2 = 0 := by omega
    simp only [h, hz, ↓reduceIte]
    omega
  · have hz : (n : ℤ) % 2 ≠ 0 := by omega
    simp only [h, hz, ↓reduceIte]
    omega

/-- Iterated compatibility between `collatzShortcutInt` and `collatzShortcutC` on `ℕ`. -/
theorem collatzShortcutInt_iterate_natCast_eq (c t n : ℕ) :
    (collatzShortcutInt (c : ℤ))^[t] (n : ℤ) = ((collatzShortcutC c)^[t] n : ℤ) := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      collatzShortcutInt_natCast_eq, ih]

/-- Exact equality `collatzOrbitAbsMinC (c : ℤ) n = collatzOrbitMinC c n` for all `c, n : ℕ`. -/
theorem collatzOrbitAbsMinC_natCast_eq (c n : ℕ) :
    collatzOrbitAbsMinC (c : ℤ) n = collatzOrbitMinC c n := by
  unfold collatzOrbitAbsMinC collatzOrbitMinC
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_range, collatzShortcutInt_iterate_natCast_eq,
    Int.natAbs_natCast]

/-- Exact equality between `#229` and `#236` exceptional sets at natural `c : ℕ`. -/
theorem collatzExceptionalSetC_natCast_eq (c : ℕ) (f : ℕ → ℝ) :
    OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f =
      OddCFixedFloorCheckpointCore.collatzExceptionalSetC c f := by
  ext n
  simp only [OddCModularTwistedTransferCore.collatzExceptionalSetC,
    OddCFixedFloorCheckpointCore.collatzExceptionalSetC,
    Set.mem_ofPred_eq, collatzOrbitAbsMinC_natCast_eq]

/-! ## 2. Predicates, Harmonic-Weight Helpers, & First-Passage Objects -/

/-- Predicate asserting that the `collatzShortcutC c` orbit of `n` enters `[0, B]`. -/
def CollatzReachesLeC (c B n : ℕ) : Prop :=
  ∃ k : ℕ, (collatzShortcutC c)^[k] n ≤ B

/-- `CollatzReachesLeC c B n` holds iff `collatzOrbitMinC c n ≤ B`. -/
theorem collatzReachesLeC_iff_min_le (c B n : ℕ) :
    CollatzReachesLeC c B n ↔ collatzOrbitMinC c n ≤ B := by
  constructor
  · rintro ⟨k, hk⟩
    exact le_trans (collatzOrbitMinC_le_iterate c n k) hk
  · intro hmin
    have hne : (Set.range (fun t : ℕ => (collatzShortcutC c)^[t] n)).Nonempty :=
      ⟨n, 0, rfl⟩
    obtain ⟨k, hk⟩ := Nat.sInf_mem hne
    exact ⟨k, hk.le.trans hmin⟩

/-- Fixed-threshold logarithmic tightness for `collatzShortcutC c`. -/
def TaoTightnessC (c : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    logWeight {n : ℕ | ¬ CollatzReachesLeC c B n} N ≤ ε * logNorm N

/-- Odd-only Syracuse threshold tightness for `syrOddStepC c`. -/
def OddSyracuseTightnessC (c : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    logWeight {n : ℕ | n % 2 = 1 ∧ ¬ ∃ t : ℕ, (syrOddStepC c)^[t] n ≤ B} N ≤ ε * logNorm N

theorem logNorm_pos_of_pos {N : ℕ} (hN : 1 ≤ N) : 0 < logNorm N := by
  unfold logNorm
  have h1 : 1 ∈ Finset.Ico 1 (N + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hpos : (0 : ℝ) < (1 : ℝ) / ((1 : ℕ) : ℝ) := by norm_num
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) (fun _ _ => by positivity) h1)

theorem logNorm_mono {a b : ℕ} (hab : a ≤ b) : logNorm a ≤ logNorm b := by
  unfold logNorm
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ico_subset_Ico_right (Nat.add_le_add_right hab 1)) (fun _ _ _ => by positivity)

theorem logWeight_mono_set {E F : Set ℕ} (hEF : E ⊆ F) (N : ℕ) :
    logWeight E N ≤ logWeight F N := by
  unfold logWeight
  refine Finset.sum_le_sum fun n _ => ?_
  by_cases hn : n ∈ E
  · have hnf : n ∈ F := hEF hn
    simp [hn, hnf]
  · simp only [hn, ↓reduceIte]
    split_ifs <;> positivity

theorem logWeight_nonneg (E : Set ℕ) (N : ℕ) : 0 ≤ logWeight E N := by
  unfold logWeight
  exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

theorem logWeight_le_logNorm (E : Set ℕ) (N : ℕ) : logWeight E N ≤ logNorm N := by
  unfold logWeight logNorm
  exact Finset.sum_le_sum fun _ _ => by split_ifs; exact le_rfl; positivity

theorem logWeight_le_prefix_add (E F : Set ℕ) (M₀ : ℕ)
    (himp : ∀ n : ℕ, M₀ + 1 ≤ n → n ∈ E → n ∈ F) (N : ℕ) :
    logWeight E N ≤ logNorm M₀ + logWeight F N := by
  rcases Nat.le_total N M₀ with hNM | hMN
  · have h1 := logWeight_le_logNorm E N
    have h2 := logNorm_mono hNM
    have h3 := logWeight_nonneg F N
    linarith
  · unfold logWeight
    have hsplit : Finset.Ico 1 (N + 1) = Finset.Ico 1 (M₀ + 1) ∪ Finset.Ico (M₀ + 1) (N + 1) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ico 1 (M₀ + 1)) (Finset.Ico (M₀ + 1) (N + 1)) := by
      rw [Finset.disjoint_left]; intro n h1 h2; rw [Finset.mem_Ico] at h1 h2; omega
    have hhead : ∑ n ∈ Finset.Ico 1 (M₀ + 1), (if n ∈ E then (1 : ℝ) / (n : ℝ) else 0) ≤ logNorm M₀ := by
      unfold logNorm
      exact Finset.sum_le_sum fun _ _ => by split_ifs; exact le_rfl; positivity
    have htail : ∑ n ∈ Finset.Ico (M₀ + 1) (N + 1), (if n ∈ E then (1 : ℝ) / (n : ℝ) else 0) ≤
        ∑ n ∈ Finset.Ico 1 (N + 1), (if n ∈ F then (1 : ℝ) / (n : ℝ) else 0) :=
      (Finset.sum_le_sum fun n hn => by
        by_cases he : n ∈ E
        · simp [he, himp n (Finset.mem_Ico.mp hn).1 he]
        · simp only [he, ↓reduceIte]; split_ifs <;> positivity).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) le_rfl)
        (fun _ _ _ => by split_ifs <;> positivity))
    calc ∑ n ∈ Finset.Ico 1 (N + 1), (if n ∈ E then (1 : ℝ) / (n : ℝ) else 0)
        = (∑ n ∈ Finset.Ico 1 (M₀ + 1), if n ∈ E then (1 : ℝ) / (n : ℝ) else 0) +
          ∑ n ∈ Finset.Ico (M₀ + 1) (N + 1), if n ∈ E then (1 : ℝ) / (n : ℝ) else 0 := by
          rw [hsplit, Finset.sum_union hdisj]
      _ ≤ logNorm M₀ + ∑ n ∈ Finset.Ico 1 (N + 1), if n ∈ F then (1 : ℝ) / (n : ℝ) else 0 :=
          add_le_add hhead htail

/-- Divergence of `logNorm N = ∑_{1 ≤ n ≤ N} 1 / n` to `+∞`. -/
theorem tendsto_logNorm_atTop : Filter.Tendsto logNorm Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  let K : ℕ := max 1 (Nat.ceil (2 * max B 0))
  refine ⟨2 ^ K - 1, fun N hN => ?_⟩
  have hK1 : 1 ≤ K := le_max_left _ _
  have hbd := (dyadic_shell_logWeight_bounds Set.univ 0 K).2.1 hK1
  have hceil : 2 * B ≤ (K : ℝ) := by
    have h1 : 2 * max B 0 ≤ (Nat.ceil (2 * max B 0) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 * max B 0) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast le_max_right 1 (Nat.ceil (2 * max B 0))
    linarith [le_max_left B 0]
  have hmono : logNorm (2 ^ K - 1) ≤ logNorm N := logNorm_mono hN
  linarith

/-- First `syrOddStepC c` iterate entering `[0, B]`, or `none` if the orbit stays above `B`. -/
noncomputable def passOptC (c B n : ℕ) : Option ℕ :=
  if h : ∃ t : ℕ, (syrOddStepC c)^[t] n ≤ B
  then some ((syrOddStepC c)^[Nat.find h] n) else none

/-- Finite-range pushforward distribution of `μ` on `supp` under `passOptC c B`. -/
noncomputable def passDistC (c B : ℕ) (μ : ℕ → ℝ) (supp : Finset ℕ) : Option ℕ → ℝ
  | none => ∑ n ∈ supp, if passOptC c B n = none then μ n else 0
  | some y => ∑ n ∈ supp, if passOptC c B n = some y then μ n else 0

/-- Truncated `ℓ¹` total-variation distance on `Option ℕ` supported on `{none} ∪ some [0..B]`. -/
def optTvDist (B : ℕ) (P Q : Option ℕ → ℝ) : ℝ :=
  |P none - Q none| + ∑ y ∈ Finset.Icc 0 B, |P (some y) - Q (some y)|

/-- Pushforward of an `Option ℕ` signed measure supported on `{none} ∪ some [0..B₁]` along
`passOptC c B₀`. -/
noncomputable def bindPassC (c B₀ B₁ : ℕ) (P : Option ℕ → ℝ) : Option ℕ → ℝ
  | none => P none + ∑ y ∈ Finset.Icc 0 B₁, if passOptC c B₀ y = none then P (some y) else 0
  | some z => ∑ y ∈ Finset.Icc 0 B₁, if passOptC c B₀ y = some z then P (some y) else 0

/-- Odd integers in the multiplicative slab `[⌈y⌉₊, ⌈y^α⌉₊)`. -/
noncomputable def oddShell (y α : ℝ) : Finset ℕ :=
  (Finset.Ico ⌈y⌉₊ ⌈y ^ α⌉₊).filter (fun n => n % 2 = 1)

/-- Total harmonic weight of `oddShell y α`. -/
noncomputable def oddShellWeight (y α : ℝ) : ℝ :=
  ∑ n ∈ oddShell y α, (n : ℝ)⁻¹

/-- Normalised log-uniform probability distribution on `oddShell y α`. -/
noncomputable def oddShellPMF (y α : ℝ) (n : ℕ) : ℝ :=
  if n ∈ oddShell y α then (n : ℝ)⁻¹ / oddShellWeight y α else 0

/-- Odd-`c` analogue of Tao's Proposition 1.11 first-passage stabilisation (exponent renamed `β`
to avoid shadowing `c : ℕ`). -/
def SyracuseFirstPassageStabilizationC (c : ℕ) : Prop :=
  ∃ (α β C X₀ : ℝ), 1 < α ∧ 0 < β ∧ 0 < C ∧ 4 ≤ X₀ ∧
    ∀ x : ℝ, X₀ ≤ x →
      passDistC c ⌊x⌋₊ (oddShellPMF (x ^ α) α) (oddShell (x ^ α) α) none ≤
        C * (Real.log x) ^ (-β) ∧
      optTvDist ⌊x⌋₊
        (passDistC c ⌊x⌋₊ (oddShellPMF (x ^ α) α) (oddShell (x ^ α) α))
        (passDistC c ⌊x⌋₊ (oddShellPMF (x ^ (α ^ 2)) α) (oddShell (x ^ (α ^ 2)) α)) ≤
        C * (Real.log x) ^ (-β)

/-! ## 3. Universal Outer-Reduction & Total-Variation Contraction Theorems -/

/-- `TaoTightnessC c` implies signed-`ℤ` `TaoTheorem13HarmonicC (c : ℤ)` for every `c : ℕ`. -/
theorem taoTightnessC_implies_taoTheorem13HarmonicC (c : ℕ) (hT : TaoTightnessC c) :
    TaoTheorem13HarmonicC (c : ℤ) := by
  intro f hf
  rw [HasLogDensityZero, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B, N₁, hN₁⟩ := hT (ε / 2) (by linarith)
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hf (B : ℝ))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp tendsto_logNorm_atTop (4 * logNorm M₀ / ε))
  refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_pos : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hnorm_pos : 0 < logNorm N := logNorm_pos_of_pos hN_pos
  have himp : ∀ n : ℕ, M₀ + 1 ≤ n →
      n ∈ OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f →
      n ∈ {m : ℕ | ¬ CollatzReachesLeC c B m} := by
    intro n hn hmem hreach
    rw [collatzExceptionalSetC_natCast_eq] at hmem
    have hmin_le : collatzOrbitMinC c n ≤ B := (collatzReachesLeC_iff_min_le c B n).mp hreach
    have hmin_R : (collatzOrbitMinC c n : ℝ) ≤ (B : ℝ) := by exact_mod_cast hmin_le
    linarith [hM₀ n (by omega), hmem.2]
  have hsplit := logWeight_le_prefix_add _ _ M₀ himp N
  have hQ_bd := hN₁ N hN1
  have hM_bd : logNorm M₀ ≤ (ε / 4) * logNorm N := by
    have hhm := hN₂ N hN2
    calc logNorm M₀ = (ε / 4) * (4 * logNorm M₀ / ε) := by field_simp
      _ ≤ (ε / 4) * logNorm N := mul_le_mul_of_nonneg_left hhm (by linarith)
  have hnum_bd :
      logWeight (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) N ≤
        (3 * ε / 4) * logNorm N := by linarith
  have hdiv_nn : 0 ≤ logDensityAt
      (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) N :=
    div_nonneg (logWeight_nonneg _ N) hnorm_pos.le
  have hdiv_le : logDensityAt
      (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) N ≤ 3 * ε / 4 :=
    (div_le_iff₀ hnorm_pos).mpr hnum_bd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiv_nn]
  linarith

private lemma nat_lt_two_pow_self (a : ℕ) : a < 2 ^ a := by
  induction a with
  | zero => decide
  | succ a ih => rw [Nat.pow_succ]; omega

private lemma inv_two_pow_geom_sum_le_two (N : ℕ) :
    ∑ a ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ a ≤ 2 := by
  have hident : ∑ a ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ a = 2 - (1 / 2 : ℝ) ^ N := by
    induction N with
    | zero => norm_num
    | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [hident]
  linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N by positivity]

/-- Reduction from all-`ℕ` `TaoTightnessC c` to odd-`ℕ` `OddSyracuseTightnessC c` via `v2`. -/
theorem oddSyracuseTightnessC_implies_taoTightnessC {c : ℕ} (hc_odd : c % 2 = 1)
    (hOdd : OddSyracuseTightnessC c) : TaoTightnessC c := by
  intro ε hε
  obtain ⟨B, N₀, hN₀⟩ := hOdd (ε / 2) (by linarith)
  refine ⟨B, N₀, fun N hN => ?_⟩
  let Bad : Set ℕ := {n : ℕ | ¬ CollatzReachesLeC c B n}
  let OddBad : Set ℕ := {m : ℕ | m % 2 = 1 ∧ ¬ ∃ t : ℕ, (syrOddStepC c)^[t] m ≤ B}
  let oddSet : Finset ℕ := (Finset.Ico 1 (N + 1)).filter (· ∈ OddBad)
  let pairs : Finset (ℕ × ℕ) := oddSet ×ˢ Finset.range (N + 1)
  let g : ℕ → ℕ × ℕ := fun n => (n / 2 ^ v2 n, v2 n)
  let badSet : Finset ℕ := (Finset.Ico 1 (N + 1)).filter (· ∈ Bad)
  have hg_mem : ∀ n ∈ badSet, g n ∈ pairs := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    rcases hn with ⟨⟨hn_pos, hn_lt⟩, hn_bad⟩
    set a := v2 n
    set m := n / 2 ^ a
    have ha_eq : 2 ^ a * m = n := Nat.mul_div_cancel' (two_pow_v2_dvd hn_pos)
    have hm_odd : m % 2 = 1 := div_two_pow_v2_odd hn_pos
    have hm_pos : 1 ≤ m := by
      have : 0 < m := Nat.div_pos (Nat.le_of_dvd hn_pos (two_pow_v2_dvd hn_pos)) (by positivity)
      omega
    have hm_le : m ≤ N := by
      have h2a : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
      nlinarith [ha_eq]
    have ha_le : a ≤ N := by
      by_contra hgt
      have h2N : 2 ^ (N + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
      have hprod : 2 ^ a ≤ n := by nlinarith [ha_eq, hm_pos]
      have hNlt := nat_lt_two_pow_self (N + 1)
      omega
    have hm_bad : ¬ ∃ t : ℕ, (syrOddStepC c)^[t] m ≤ B := by
      rintro ⟨t, ht⟩
      have hmin_n : collatzOrbitMinC c n ≤ B := calc
        collatzOrbitMinC c n = collatzOrbitMinC c (2 ^ a * m) := by rw [ha_eq]
        _ ≤ collatzOrbitMinC c m := collatzOrbitMinC_pow2_mul_le c a m
        _ ≤ collatzOrbitMinC c ((syrOddStepC c)^[t] m) :=
            collatzOrbitMinC_le_syrOddStepC_iter hc_odd t m hm_pos hm_odd
        _ ≤ (syrOddStepC c)^[t] m := collatzOrbitMinC_le_iterate c _ 0
        _ ≤ B := ht
      exact hn_bad ((collatzReachesLeC_iff_min_le c B n).mpr hmin_n)
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm_pos, by dsimp [g]; exact Nat.lt_succ_of_le hm_le⟩,
          ⟨hm_odd, hm_bad⟩⟩,
        Finset.mem_range.mpr (by dsimp [g]; exact Nat.lt_succ_of_le ha_le)⟩
  have hg_inj : Set.InjOn g (badSet : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ hEq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂
    have h1 : 2 ^ (g n₁).2 * (g n₁).1 = n₁ := Nat.mul_div_cancel' (two_pow_v2_dvd hn₁.1.1)
    have h2 : 2 ^ (g n₂).2 * (g n₂).1 = n₂ := Nat.mul_div_cancel' (two_pow_v2_dvd hn₂.1.1)
    rw [← h1, hEq, h2]
  have hsum_le : logWeight Bad N ≤ ∑ p ∈ pairs, (1 : ℝ) / (p.1 : ℝ) * (1 / 2 : ℝ) ^ p.2 := by
    have hbad_eq : logWeight Bad N = ∑ n ∈ badSet, (1 : ℝ) / (n : ℝ) := by
      unfold logWeight; dsimp only [badSet]; rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun n _ => by by_cases h : n ∈ Bad <;> simp [h]
    rw [hbad_eq]
    have hterm : ∀ n ∈ badSet,
        (1 : ℝ) / (n : ℝ) = (1 : ℝ) / ((g n).1 : ℝ) * (1 / 2 : ℝ) ^ (g n).2 := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Ico] at hn
      have hfac : (n : ℝ) = (2 : ℝ) ^ (g n).2 * ((g n).1 : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (two_pow_v2_dvd hn.1.1)).symm
      rw [hfac, one_div, mul_inv, ← inv_pow, one_div, one_div, mul_comm]
    calc ∑ n ∈ badSet, (1 : ℝ) / (n : ℝ)
        = ∑ n ∈ badSet, (1 : ℝ) / ((g n).1 : ℝ) * (1 / 2 : ℝ) ^ (g n).2 :=
          Finset.sum_congr rfl hterm
      _ = ∑ p ∈ badSet.image g, (1 : ℝ) / (p.1 : ℝ) * (1 / 2 : ℝ) ^ p.2 :=
          (Finset.sum_image (f := fun p : ℕ × ℕ => (1 : ℝ) / (p.1 : ℝ) * (1 / 2 : ℝ) ^ p.2)
            fun x hx y hy => hg_inj hx hy).symm
      _ ≤ ∑ p ∈ pairs, (1 : ℝ) / (p.1 : ℝ) * (1 / 2 : ℝ) ^ p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr hg_mem) (fun _ _ _ => by positivity)
  have hprod_sum :
      ∑ p ∈ pairs, (1 : ℝ) / (p.1 : ℝ) * (1 / 2 : ℝ) ^ p.2 =
        logWeight OddBad N * ∑ a ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ a := by
    have hodd_eq : logWeight OddBad N = ∑ m ∈ oddSet, (1 : ℝ) / (m : ℝ) := by
      unfold logWeight; dsimp only [oddSet]; rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun n _ => by by_cases h : n ∈ OddBad <;> simp [h]
    dsimp only [pairs]
    rw [Finset.sum_product, hodd_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ =>
      (Finset.mul_sum (Finset.range (N + 1)) (fun a => (1 / 2 : ℝ) ^ a) ((1 : ℝ) / (m : ℝ))).symm
  calc logWeight Bad N
      ≤ logWeight OddBad N * ∑ a ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ a :=
        hprod_sum ▸ hsum_le
    _ ≤ logWeight OddBad N * 2 :=
        mul_le_mul_of_nonneg_left (inv_two_pow_geom_sum_le_two N) (logWeight_nonneg OddBad N)
    _ ≤ ((ε / 2) * logNorm N) * 2 :=
        mul_le_mul_of_nonneg_right (hN₀ N hN) (by norm_num)
    _ = ε * logNorm N := by ring

theorem passOptC_eq_none_iff (c B n : ℕ) :
    passOptC c B n = none ↔ ¬ ∃ t : ℕ, (syrOddStepC c)^[t] n ≤ B := by
  unfold passOptC; split_ifs with h <;> simp [h]

theorem passOptC_some_le {c B n y : ℕ} (h : passOptC c B n = some y) : y ≤ B := by
  unfold passOptC at h; split_ifs at h with hex; cases h; exact Nat.find_spec hex

/-- First-passage semigroup law (`B₀ ≤ B₁`). -/
theorem passOptC_bind (c : ℕ) {B₀ B₁ : ℕ} (hB : B₀ ≤ B₁) (n : ℕ) :
    passOptC c B₀ n = (passOptC c B₁ n).bind (passOptC c B₀) := by
  by_cases h0 : ∃ t : ℕ, (syrOddStepC c)^[t] n ≤ B₀
  · have h1 : ∃ t : ℕ, (syrOddStepC c)^[t] n ≤ B₁ :=
      let ⟨t, ht⟩ := h0; ⟨t, le_trans ht hB⟩
    let t₀ := Nat.find h0
    let t₁ := Nat.find h1
    have ht₀_spec : (syrOddStepC c)^[t₀] n ≤ B₀ := Nat.find_spec h0
    have ht₁_le_t₀ : t₁ ≤ t₀ := Nat.find_min' h1 (le_trans ht₀_spec hB)
    have hsplit : t₀ = (t₀ - t₁) + t₁ := (Nat.sub_add_cancel ht₁_le_t₀).symm
    have h0_sub : ∃ s : ℕ, (syrOddStepC c)^[s] ((syrOddStepC c)^[t₁] n) ≤ B₀ := by
      refine ⟨t₀ - t₁, ?_⟩
      rw [← Function.iterate_add_apply, ← hsplit]
      exact ht₀_spec
    let s₀ := Nat.find h0_sub
    have hs₀_spec : (syrOddStepC c)^[s₀] ((syrOddStepC c)^[t₁] n) ≤ B₀ := Nat.find_spec h0_sub
    have ht₀_le_sum : t₀ ≤ s₀ + t₁ := by
      refine Nat.find_min' h0 ?_
      rw [Function.iterate_add_apply]; exact hs₀_spec
    have hs₀_le_diff : s₀ ≤ t₀ - t₁ := by
      refine Nat.find_min' h0_sub ?_
      rw [← Function.iterate_add_apply, ← hsplit]; exact ht₀_spec
    have hs₀_eq : s₀ = t₀ - t₁ := by omega
    have hLHS : passOptC c B₀ n = some ((syrOddStepC c)^[t₀] n) := by
      unfold passOptC; simp [h0, t₀]
    have hP1 : passOptC c B₁ n = some ((syrOddStepC c)^[t₁] n) := by
      unfold passOptC; simp [h1, t₁]
    have hP01 : passOptC c B₀ ((syrOddStepC c)^[t₁] n) =
        some ((syrOddStepC c)^[s₀] ((syrOddStepC c)^[t₁] n)) := by
      unfold passOptC; simp [h0_sub, s₀]
    rw [hLHS, hP1, Option.bind_some, hP01, hs₀_eq, ← Function.iterate_add_apply, ← hsplit]
  · have hRHS_none : (passOptC c B₁ n).bind (passOptC c B₀) = none := by
      by_cases h1 : ∃ t : ℕ, (syrOddStepC c)^[t] n ≤ B₁
      · let t₁ := Nat.find h1
        have hP1 : passOptC c B₁ n = some ((syrOddStepC c)^[t₁] n) := by
          unfold passOptC; simp [h1, t₁]
        have hnot01 : ¬ ∃ s : ℕ, (syrOddStepC c)^[s] ((syrOddStepC c)^[t₁] n) ≤ B₀ := by
          rintro ⟨s, hs⟩
          exact h0 ⟨s + t₁, by rwa [Function.iterate_add_apply]⟩
        rw [hP1, Option.bind_some]
        exact (passOptC_eq_none_iff c B₀ ((syrOddStepC c)^[t₁] n)).mpr hnot01
      · rw [(passOptC_eq_none_iff c B₁ n).mpr h1]; rfl
    rw [(passOptC_eq_none_iff c B₀ n).mpr h0, hRHS_none]

theorem optTvDist_triangle (B : ℕ) (P Q R : Option ℕ → ℝ) :
    optTvDist B P R ≤ optTvDist B P Q + optTvDist B Q R := by
  unfold optTvDist
  have hnone := abs_sub_le (P none) (Q none) (R none)
  have hsum : ∑ y ∈ Finset.Icc 0 B, |P (some y) - R (some y)| ≤
      ∑ y ∈ Finset.Icc 0 B, |P (some y) - Q (some y)| +
        ∑ y ∈ Finset.Icc 0 B, |Q (some y) - R (some y)| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun y _ => abs_sub_le (P (some y)) (Q (some y)) (R (some y))
  linarith

theorem abs_sub_none_le_optTvDist (B : ℕ) (P Q : Option ℕ → ℝ) :
    |P none - Q none| ≤ optTvDist B P Q := by
  unfold optTvDist
  linarith [Finset.sum_nonneg (s := Finset.Icc 0 B) fun y _ => abs_nonneg (P (some y) - Q (some y))]

theorem passDistC_bind_eq (c : ℕ) {B₀ B₁ : ℕ} (hB : B₀ ≤ B₁) (μ : ℕ → ℝ) (supp : Finset ℕ) :
    ∀ o : Option ℕ, passDistC c B₀ μ supp o = bindPassC c B₀ B₁ (passDistC c B₁ μ supp) o
  | none => by
    unfold passDistC bindPassC
    have hpart : ∀ n ∈ supp,
        (if passOptC c B₀ n = none then μ n else 0) =
          (if passOptC c B₁ n = none then μ n else 0) +
            ∑ y ∈ Finset.Icc 0 B₁,
              if passOptC c B₀ y = none then (if passOptC c B₁ n = some y then μ n else 0) else 0 := by
      intro n _
      rw [passOptC_bind c hB n]
      cases h1 : passOptC c B₁ n with
      | none => simp
      | some y =>
        have hy_mem : y ∈ Finset.Icc 0 B₁ :=
          Finset.mem_Icc.mpr ⟨Nat.zero_le _, passOptC_some_le h1⟩
        simp only [Option.bind_some, Option.some.injEq, reduceCtorEq, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single y]
        · simp
        · intro y' _ hy'ne; simp [Ne.symm hy'ne]
        · intro hnot; exact absurd hy_mem hnot
    calc ∑ n ∈ supp, (if passOptC c B₀ n = none then μ n else 0)
        = (∑ n ∈ supp, if passOptC c B₁ n = none then μ n else 0) +
            ∑ n ∈ supp, ∑ y ∈ Finset.Icc 0 B₁,
              if passOptC c B₀ y = none then (if passOptC c B₁ n = some y then μ n else 0) else 0 := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hpart
      _ = (∑ n ∈ supp, if passOptC c B₁ n = none then μ n else 0) +
            ∑ y ∈ Finset.Icc 0 B₁, ∑ n ∈ supp,
              if passOptC c B₀ y = none then (if passOptC c B₁ n = some y then μ n else 0) else 0 := by
          congr 1; exact Finset.sum_comm
      _ = _ := by
          congr 1; refine Finset.sum_congr rfl fun y _ => ?_
          by_cases h0 : passOptC c B₀ y = none <;> simp [h0]
  | some z => by
    unfold passDistC bindPassC
    have hpart : ∀ n ∈ supp,
        (if passOptC c B₀ n = some z then μ n else 0) =
          ∑ y ∈ Finset.Icc 0 B₁,
            if passOptC c B₀ y = some z then (if passOptC c B₁ n = some y then μ n else 0) else 0 := by
      intro n _
      rw [passOptC_bind c hB n]
      cases h1 : passOptC c B₁ n with
      | none => simp
      | some y =>
        have hy_mem : y ∈ Finset.Icc 0 B₁ :=
          Finset.mem_Icc.mpr ⟨Nat.zero_le _, passOptC_some_le h1⟩
        simp only [Option.bind_some, Option.some.injEq]
        rw [Finset.sum_eq_single y]
        · simp
        · intro y' _ hy'ne; simp [Ne.symm hy'ne]
        · intro hnot; exact absurd hy_mem hnot
    calc ∑ n ∈ supp, (if passOptC c B₀ n = some z then μ n else 0)
        = ∑ y ∈ Finset.Icc 0 B₁, ∑ n ∈ supp,
            if passOptC c B₀ y = some z then (if passOptC c B₁ n = some y then μ n else 0) else 0 := by
          rw [Finset.sum_congr rfl hpart]; exact Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hz : passOptC c B₀ y = some z <;> simp [hz]

/-- Data-processing inequality for `optTvDist` under `bindPassC`. -/
theorem optTvDist_bind_passOptC_le (c B₀ B₁ : ℕ) (P Q : Option ℕ → ℝ) :
    optTvDist B₀ (bindPassC c B₀ B₁ P) (bindPassC c B₀ B₁ Q) ≤ optTvDist B₁ P Q := by
  unfold optTvDist bindPassC
  have hnone :
      |(P none + ∑ y ∈ Finset.Icc 0 B₁, if passOptC c B₀ y = none then P (some y) else 0) -
        (Q none + ∑ y ∈ Finset.Icc 0 B₁, if passOptC c B₀ y = none then Q (some y) else 0)| ≤
        |P none - Q none| +
          ∑ y ∈ Finset.Icc 0 B₁,
            if passOptC c B₀ y = none then |P (some y) - Q (some y)| else 0 := by
    have hsub :
        (P none + ∑ y ∈ Finset.Icc 0 B₁, if passOptC c B₀ y = none then P (some y) else 0) -
          (Q none + ∑ y ∈ Finset.Icc 0 B₁, if passOptC c B₀ y = none then Q (some y) else 0) =
          (P none - Q none) +
            ∑ y ∈ Finset.Icc 0 B₁,
              if passOptC c B₀ y = none then (P (some y) - Q (some y)) else 0 := by
      have hite :
          (∑ y ∈ Finset.Icc 0 B₁, if passOptC c B₀ y = none then P (some y) else 0) -
            (∑ y ∈ Finset.Icc 0 B₁, if passOptC c B₀ y = none then Q (some y) else 0) =
            ∑ y ∈ Finset.Icc 0 B₁,
              if passOptC c B₀ y = none then (P (some y) - Q (some y)) else 0 := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      linarith
    rw [hsub]
    refine le_trans (abs_add_le _ _) (add_le_add le_rfl ?_)
    exact le_trans (Finset.abs_sum_le_sum_abs _ _)
      (Finset.sum_le_sum fun y _ => by split_ifs <;> simp)
  have hsome :
      ∑ z ∈ Finset.Icc 0 B₀,
          |(∑ y ∈ Finset.Icc 0 B₁, if passOptC c B₀ y = some z then P (some y) else 0) -
            (∑ y ∈ Finset.Icc 0 B₁, if passOptC c B₀ y = some z then Q (some y) else 0)| ≤
        ∑ z ∈ Finset.Icc 0 B₀, ∑ y ∈ Finset.Icc 0 B₁,
          if passOptC c B₀ y = some z then |P (some y) - Q (some y)| else 0 := by
    refine Finset.sum_le_sum fun z _ => ?_
    have hsub :
        (∑ y ∈ Finset.Icc 0 B₁, if passOptC c B₀ y = some z then P (some y) else 0) -
          (∑ y ∈ Finset.Icc 0 B₁, if passOptC c B₀ y = some z then Q (some y) else 0) =
          ∑ y ∈ Finset.Icc 0 B₁,
            if passOptC c B₀ y = some z then (P (some y) - Q (some y)) else 0 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    rw [hsub]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _)
      (Finset.sum_le_sum fun y _ => by split_ifs <;> simp)
  have htot :
      (∑ y ∈ Finset.Icc 0 B₁, if passOptC c B₀ y = none then |P (some y) - Q (some y)| else 0) +
        (∑ z ∈ Finset.Icc 0 B₀, ∑ y ∈ Finset.Icc 0 B₁,
          if passOptC c B₀ y = some z then |P (some y) - Q (some y)| else 0) =
        ∑ y ∈ Finset.Icc 0 B₁, |P (some y) - Q (some y)| := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    cases hy : passOptC c B₀ y with
    | none => simp
    | some w =>
      have hw_mem : w ∈ Finset.Icc 0 B₀ :=
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, passOptC_some_le hy⟩
      simp only [reduceCtorEq, ↓reduceIte, zero_add, Option.some.injEq]
      rw [Finset.sum_eq_single w]
      · simp
      · intro z _ hzne; simp [Ne.symm hzne]
      · intro hnot; exact absurd hw_mem hnot
  linarith

theorem oddShell_pos {y α : ℝ} (hy : 2 ≤ y) {n : ℕ} (hn : n ∈ oddShell y α) : 1 ≤ n := by
  have hge : ⌈y⌉₊ ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
  have h2 : 2 ≤ ⌈y⌉₊ := by exact_mod_cast le_trans hy (Nat.le_ceil y)
  omega

theorem oddShellWeight_pos {y α : ℝ} (hy : 2 ≤ y) (hgap : ⌈y⌉₊ + 2 ≤ ⌈y ^ α⌉₊) :
    0 < oddShellWeight y α := by
  let n₀ : ℕ := if ⌈y⌉₊ % 2 = 1 then ⌈y⌉₊ else ⌈y⌉₊ + 1
  have hn₀_mem : n₀ ∈ oddShell y α := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩ <;> dsimp [n₀] <;> split_ifs <;> omega
  have hpos_term : 0 < (n₀ : ℝ)⁻¹ := by
    have _hn1 : 1 ≤ n₀ := oddShell_pos hy hn₀_mem
    positivity
  unfold oddShellWeight
  exact lt_of_lt_of_le hpos_term
    (Finset.single_le_sum (f := fun n : ℕ => (n : ℝ)⁻¹) (fun _ _ => by positivity) hn₀_mem)

theorem rpow_alpha_succ_of_one_lt {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 1 < α) (j : ℕ) :
    (x₀ ^ (α ^ (j : ℝ))) ^ α = x₀ ^ (α ^ ((j + 1 : ℕ) : ℝ)) := by
  rw [← Real.rpow_mul hx₀.le]
  congr 1
  rw [show ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 by push_cast; ring,
    Real.rpow_add (by linarith : 0 < α), Real.rpow_one]

theorem rpow_alpha_sq_of_one_lt {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 1 < α) (j : ℕ) :
    (x₀ ^ (α ^ (j : ℝ))) ^ (α ^ 2) = x₀ ^ (α ^ ((j + 2 : ℕ) : ℝ)) := by
  rw [← Real.rpow_mul hx₀.le]
  congr 1
  rw [show ((j + 2 : ℕ) : ℝ) = (j : ℝ) + 2 by push_cast; ring,
    Real.rpow_add (by linarith : 0 < α), Real.rpow_two]

theorem geom_alpha_pow_sum_bound (α β : ℝ) (hα : 1 < α) (hβ : 0 < β) (j : ℕ) :
    ∑ r ∈ Finset.range j, (α ^ (-β)) ^ r ≤ (1 - α ^ (-β))⁻¹ := by
  have hr_nn : 0 ≤ α ^ (-β) := Real.rpow_nonneg (by linarith) _
  have hr_lt : α ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hα (by linarith)
  have hts : Summable (fun r : ℕ => (α ^ (-β)) ^ r) :=
    summable_geometric_of_lt_one hr_nn hr_lt
  simpa [tsum_geometric_of_lt_one hr_nn hr_lt] using
    hts.sum_le_tsum (Finset.range j) (fun _ _ => pow_nonneg hr_nn _)

/-! ## 4. Exact `3x + 5` Disjoint Finite-Trap Non-Vacuity Witnesses (`{1, 19, 23}`) -/

private lemma v2_eq_of_eq {n k u : ℕ} (hu : u % 2 = 1) (h : n = 2 ^ k * u) : v2 n = k := by
  rw [h, v2_pow_two_mul_odd k u hu]

private lemma syrOddStepC_five_cycle23 :
    syrOddStepC 5 23 = 37 ∧ syrOddStepC 5 37 = 29 ∧ syrOddStepC 5 29 = 23 := by
  refine ⟨?_, ?_, ?_⟩
  · have hv : v2 74 = 1 := v2_eq_of_eq (u := 37) (by decide) (by decide)
    unfold syrOddStepC; simp [hv]
  · have hv : v2 116 = 2 := v2_eq_of_eq (u := 29) (by decide) (by decide)
    unfold syrOddStepC; simp [hv]
  · have hv : v2 92 = 2 := v2_eq_of_eq (u := 23) (by decide) (by decide)
    unfold syrOddStepC; simp [hv]

/-- Exact minimum `collatzOrbitMinC 5 1 = 1` on the trivial `3x + 5` cycle `1 → 4 → 2 → 1`. -/
theorem collatzOrbitMinC_five_one : collatzOrbitMinC 5 1 = 1 :=
  le_antisymm (collatzOrbitMinC_le_iterate 5 1 0)
    (le_csInf ⟨1, 0, rfl⟩ fun _ ⟨t, ht⟩ => ht ▸ collatzShortcutC_iterate_pos 5 t (by decide))

/-- Exact minimum `collatzOrbitMinC 5 19 = 19` on `19 → 31 → 49 → 76 → 38 → 19`. -/
theorem collatzOrbitMinC_five_nineteen : collatzOrbitMinC 5 19 = 19 := by
  have hs0 : collatzShortcutC 5 19 = 31 := by unfold collatzShortcutC; norm_num
  have hs1 : collatzShortcutC 5 31 = 49 := by unfold collatzShortcutC; norm_num
  have hs2 : collatzShortcutC 5 49 = 76 := by unfold collatzShortcutC; norm_num
  have hs3 : collatzShortcutC 5 76 = 38 := by unfold collatzShortcutC; norm_num
  have hs4 : collatzShortcutC 5 38 = 19 := by unfold collatzShortcutC; norm_num
  have hper : (collatzShortcutC 5)^[5] 19 = 19 := by
    change collatzShortcutC 5 (collatzShortcutC 5 (collatzShortcutC 5 (collatzShortcutC 5 (collatzShortcutC 5 19)))) = 19
    rw [hs0, hs1, hs2, hs3, hs4]
  have hmod : ∀ t : ℕ, (collatzShortcutC 5)^[t] 19 = (collatzShortcutC 5)^[t % 5] 19 := by
    intro t
    have hmul : ∀ q r : ℕ, (collatzShortcutC 5)^[r + 5 * q] 19 = (collatzShortcutC 5)^[r] 19 := by
      intro q r; induction q with
      | zero => simp
      | succ q ih =>
        rw [show r + 5 * (q + 1) = (r + 5 * q) + 5 by omega, Function.iterate_add_apply, hper, ih]
    conv_lhs => rw [show t = t % 5 + 5 * (t / 5) by omega]
    exact hmul (t / 5) (t % 5)
  refine le_antisymm (collatzOrbitMinC_le_iterate 5 19 0) (le_csInf ⟨19, 0, rfl⟩ ?_)
  rintro _ ⟨t, rfl⟩
  dsimp only
  rw [hmod t]
  have hr : t % 5 < 5 := Nat.mod_lt t (by decide)
  interval_cases (t % 5)
  · simp
  · simp [hs0]
  · change 19 ≤ collatzShortcutC 5 (collatzShortcutC 5 19); rw [hs0, hs1]; omega
  · change 19 ≤ collatzShortcutC 5 (collatzShortcutC 5 (collatzShortcutC 5 19)); rw [hs0, hs1, hs2]; omega
  · change 19 ≤ collatzShortcutC 5 (collatzShortcutC 5 (collatzShortcutC 5 (collatzShortcutC 5 19)))
    rw [hs0, hs1, hs2, hs3]; omega

/-- Exact minimum `collatzOrbitMinC 5 23 = 23` on `23 → 37 → 58 → 29 → 46 → 23`
(disjoint from the `19`-cycle, strictly above `19`). -/
theorem collatzOrbitMinC_five_twentythree : collatzOrbitMinC 5 23 = 23 := by
  have hs0 : collatzShortcutC 5 23 = 37 := by unfold collatzShortcutC; norm_num
  have hs1 : collatzShortcutC 5 37 = 58 := by unfold collatzShortcutC; norm_num
  have hs2 : collatzShortcutC 5 58 = 29 := by unfold collatzShortcutC; norm_num
  have hs3 : collatzShortcutC 5 29 = 46 := by unfold collatzShortcutC; norm_num
  have hs4 : collatzShortcutC 5 46 = 23 := by unfold collatzShortcutC; norm_num
  have hper : (collatzShortcutC 5)^[5] 23 = 23 := by
    change collatzShortcutC 5 (collatzShortcutC 5 (collatzShortcutC 5 (collatzShortcutC 5 (collatzShortcutC 5 23)))) = 23
    rw [hs0, hs1, hs2, hs3, hs4]
  have hmod : ∀ t : ℕ, (collatzShortcutC 5)^[t] 23 = (collatzShortcutC 5)^[t % 5] 23 := by
    intro t
    have hmul : ∀ q r : ℕ, (collatzShortcutC 5)^[r + 5 * q] 23 = (collatzShortcutC 5)^[r] 23 := by
      intro q r; induction q with
      | zero => simp
      | succ q ih =>
        rw [show r + 5 * (q + 1) = (r + 5 * q) + 5 by omega, Function.iterate_add_apply, hper, ih]
    conv_lhs => rw [show t = t % 5 + 5 * (t / 5) by omega]
    exact hmul (t / 5) (t % 5)
  refine le_antisymm (collatzOrbitMinC_le_iterate 5 23 0) (le_csInf ⟨23, 0, rfl⟩ ?_)
  rintro _ ⟨t, rfl⟩
  dsimp only
  rw [hmod t]
  have hr : t % 5 < 5 := Nat.mod_lt t (by decide)
  interval_cases (t % 5)
  · simp
  · simp [hs0]
  · change 23 ≤ collatzShortcutC 5 (collatzShortcutC 5 23); rw [hs0, hs1]; omega
  · change 23 ≤ collatzShortcutC 5 (collatzShortcutC 5 (collatzShortcutC 5 23)); rw [hs0, hs1, hs2]; omega
  · change 23 ≤ collatzShortcutC 5 (collatzShortcutC 5 (collatzShortcutC 5 (collatzShortcutC 5 23)))
    rw [hs0, hs1, hs2, hs3]; omega

/-- Exact `passOptC` evaluations confirming all three disjoint `3x + 5` trap cycles. -/
theorem passOptC_five_trap_witnesses :
    passOptC 5 1 1 = some 1 ∧
    passOptC 5 19 19 = some 19 ∧
    passOptC 5 19 23 = none ∧
    passOptC 5 23 23 = some 23 := by
  have h0_eq : ∀ {B n : ℕ}, n ≤ B → passOptC 5 B n = some n := by
    intro B n hle
    have hex : ∃ t : ℕ, (syrOddStepC 5)^[t] n ≤ B := ⟨0, by simpa using hle⟩
    have hf0 : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex (by simpa using hle))
    unfold passOptC; simp [hex, hf0]
  have h23_per : (syrOddStepC 5)^[3] 23 = 23 := by
    obtain ⟨h1, h2, h3⟩ := syrOddStepC_five_cycle23
    change syrOddStepC 5 (syrOddStepC 5 (syrOddStepC 5 23)) = 23
    rw [h1, h2, h3]
  have h23_mod : ∀ t : ℕ, (syrOddStepC 5)^[t] 23 = (syrOddStepC 5)^[t % 3] 23 := by
    intro t
    have hmul : ∀ q r : ℕ, (syrOddStepC 5)^[r + 3 * q] 23 = (syrOddStepC 5)^[r] 23 := by
      intro q r; induction q with
      | zero => simp
      | succ q ih =>
        rw [show r + 3 * (q + 1) = (r + 3 * q) + 3 by omega, Function.iterate_add_apply, h23_per, ih]
    conv_lhs => rw [show t = t % 3 + 3 * (t / 3) by omega]
    exact hmul (t / 3) (t % 3)
  have h23_none : passOptC 5 19 23 = none := by
    rw [passOptC_eq_none_iff]
    rintro ⟨t, ht⟩
    rw [h23_mod t] at ht
    obtain ⟨h1, h2, _⟩ := syrOddStepC_five_cycle23
    have hr : t % 3 < 3 := Nat.mod_lt t (by decide)
    interval_cases (t % 3)
    · simp at ht
    · simp [h1] at ht
    · change syrOddStepC 5 (syrOddStepC 5 23) ≤ 19 at ht; rw [h1, h2] at ht; omega
  exact ⟨h0_eq le_rfl, h0_eq le_rfl, h23_none, h0_eq le_rfl⟩

end
end PostTaoBridge.OddCLogAveragingPassOptBase

-- APAF Bioinformatics | OddCLogAveragingPassOptBase.lean | Approved | 2026-12-26
