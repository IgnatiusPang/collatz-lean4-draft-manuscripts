/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.KorecPowerSavingAndPhaseTransitionCore

/-!
# Translated-Shell Shift Identity, Near-Critical Band Pruning, & Negative-Power Bohr Phase Rigidity (`#581`)

Formalises the unconditional algebraic, combinatorial, and Diophantine core of Round 9 Track B
(`WALL1_ROUND9_DIVERGENCE_SPLIT_AND_HORIZON_EXTENSION_PLAN_20261218.md`, paired with `DE-0202`):

1. **Exact Translated-Shell Trajectory & Zero-Wrap Syracuse Identity (`∀ k B : ℕ, ∀ r < 2^B`):**
   Every seed `k * 2^B + r` (`r < 2^B`) shares the identical `B`-step parity word `w` with `r` and
   satisfies the exact `ℕ` identity
   `iterShortcut B (k * 2^B + r) = k * 3^(onesTotal B w) + iterShortcut B r`,
   where `iterShortcut B r < 3^(onesTotal B w)` is the exact least residue of `2^(-B) * wordC B w`
   modulo `3^(onesTotal B w)` (specialising at `k = 1` to `T^B(2^B + r) = 3^m₁ + T^B(r)`).
2. **Zero-Calculus Strict Anti-Monotonicity of `binaryEntropy` & High-Weight `16/25` Pruning:**
   Proves via Gibbs KL divergence (`Real.log_lt_sub_one_of_pos`, zero derivatives) that
   `binaryEntropy` is strictly decreasing on `(1 / 2, 1)`, establishes `log 2 / log 3 < 16 / 25`
   (`2^25 < 3^16`) and `binaryEntropy (16 / 25) < binaryEntropy (log 2 / log 3)`, and proves that
   high-weight shell witnesses (`16 * B ≤ 25 * m₁`) satisfy
   `card ≤ 2 ^ (binaryEntropy (16 / 25) * B)` at horizon `B` without needing continuation steps.
3. **Near-Critical Band Continuation Thinning (`14 * k < 25 * m₂`) & Cauchy-Schwarz `L²` Bound:**
   For every near-critical survivor (`25 * m₁ < 16 * B`) at horizon `B + k` with `B ≤ 4 * k`, pure
   `ℕ` power inequalities (`3^78 < 2^125` and `3^14 < 2^25`) force continuation odd-count
   `14 * k < 25 * m₂`, confining `(3^m₁ + iterShortcut B r) % 2^k` to `thinContResidues k` of size
   `≤ 2 ^ (binaryEntropy (14 / 25) * k)` (`binaryEntropy (14 / 25) < 1`), paired with the exact
   Cauchy-Schwarz `L²` fibre-collision bound.
4. **Negative-Power `3`-Adic Bohr `1/26` Phase-Run Integer Rigidity (`DE-0202` Core):**
   Along any monotone step-`{0, 1, 2}` level sequence `j` and signed `3^(j t + 1)` residues `u t` of
   `η * 2^(2 * t)`, `26 * |u t| < 3^(j t + 1)` across `t ∈ [a, b]` forces `u (t + 1) = 4 * u t` and
   `u b = 4^(b - a) * u a` in `ℤ`, collapsing `(3 : ℤ)^m₁ ∣ 2^(B + k) * η - ξ` onto the `3`-term
   `{2, 3}` divisibility `(3 : ℤ)^(j b + 1) ∣ 2^(B + k - 2 * a) * u a - ξ` and archimedean run cap
   `26 * (3^(j b + 1) - |ξ|) < 2^(B + k - 2 * a) * 3^(j a + 1)`.

Scope limit: As recorded in `DE-0202`, general non-`{2, 3}`-smooth cofactors in `u a` allow Ridout
slabs of height `O(δ * B)` (`O(1)` stitched runs), so unconditional sub-`H₂(log₃ 2)` closure across
the near-critical band remains open pending a sub-linear `3`-term slab bound.
-/

namespace CollatzAnalytic.ShellShiftNearCriticalBandAndBohrPhaseRigidityCore

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ZeroPremiseSubUnitOrbitEntropyBootstrapBase
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.LinearHorizonSubShellExtinctionCore
open CollatzAnalytic.KorecPowerSavingAndPhaseTransitionCore

/-! ## 1. Exact Translated-Shell Trajectory & Zero-Wrap Syracuse Identity -/

/-- Prefix-suffix additivity of `onesTotal` across `B + k` steps. -/
theorem onesTotal_add (B k : ℕ) (w : ℕ → Bool) :
    onesTotal (B + k) w = onesTotal B w + onesTotal k (fun t => w (B + t)) := by
  induction k with
  | zero => simp [onesTotal]
  | succ k ih =>
      rw [Nat.add_succ, onesTotal_succ, ih, onesTotal_succ]
      split_ifs <;> omega

/-- Exact translated-shell shift law: for every `B : ℕ`, `r < 2^B`, and shell index `k : ℕ`,
`k * 2^B + r` shares the `B`-step parity word of `r` and satisfies
`iterShortcut B (k * 2^B + r) = k * 3^(onesTotal B w) + iterShortcut B r` in `ℕ`, with
`iterShortcut B r < 3^(onesTotal B w)`. -/
theorem iterShortcut_translated_shell_eq {B r : ℕ} (hr : r < 2 ^ B) (k : ℕ) :
    let w : ℕ → Bool := fun t => (iterShortcut t r % 2 == 1)
    (∀ t < B, (iterShortcut t (k * 2 ^ B + r) % 2 == 1) = w t) ∧
      onesTotal B (fun t => (iterShortcut t (k * 2 ^ B + r) % 2 == 1)) = onesTotal B w ∧
      iterShortcut B (k * 2 ^ B + r) = k * 3 ^ onesTotal B w + iterShortcut B r ∧
      iterShortcut B r < 3 ^ onesTotal B w ∧
      (2 ^ B * iterShortcut B r) % 3 ^ onesTotal B w = wordC B w % 3 ^ onesTotal B w := by
  intro w
  have hblock_r := collatz_block_eq_wordC B w (fun t => iterShortcut t r) fun t _ht => by
    simpa [w, iterShortcut_succ_right] using isCollatzStep_shortcutStep (iterShortcut t r)
  dsimp only [iterShortcut] at hblock_r
  have hdvd_k : 2 ^ B ∣ 3 ^ onesTotal B w * (k * 2 ^ B + r) + wordC B w := by
    refine ⟨k * 3 ^ onesTotal B w + iterShortcut B r, ?_⟩
    calc 3 ^ onesTotal B w * (k * 2 ^ B + r) + wordC B w
        = 2 ^ B * (k * 3 ^ onesTotal B w) + (3 ^ onesTotal B w * r + wordC B w) := by ring
      _ = 2 ^ B * (k * 3 ^ onesTotal B w) + 2 ^ B * iterShortcut B r := by rw [← hblock_r]
      _ = 2 ^ B * (k * 3 ^ onesTotal B w + iterShortcut B r) := by ring
  obtain ⟨hpar_k, hval_k⟩ :=
    dvd_three_pow_mul_add_wordC_implies_parity_eq (k * 2 ^ B + r) B w hdvd_k
  have hpar_symm : ∀ t < B, (iterShortcut t (k * 2 ^ B + r) % 2 == 1) = w t :=
    fun t ht => (hpar_k t ht).symm
  have hones_eq : onesTotal B (fun t => (iterShortcut t (k * 2 ^ B + r) % 2 == 1)) = onesTotal B w :=
    onesTotal_congr hpar_symm
  have hpow2_pos : 0 < 2 ^ B := by positivity
  have hshift_eq : iterShortcut B (k * 2 ^ B + r) = k * 3 ^ onesTotal B w + iterShortcut B r := by
    apply Nat.eq_of_mul_eq_mul_left hpow2_pos
    calc 2 ^ B * iterShortcut B (k * 2 ^ B + r)
        = 3 ^ onesTotal B w * (k * 2 ^ B + r) + wordC B w := hval_k
      _ = 2 ^ B * (k * 3 ^ onesTotal B w) + (3 ^ onesTotal B w * r + wordC B w) := by ring
      _ = 2 ^ B * (k * 3 ^ onesTotal B w) + 2 ^ B * iterShortcut B r := by rw [← hblock_r]
      _ = 2 ^ B * (k * 3 ^ onesTotal B w + iterShortcut B r) := by ring
  have hlt_3m : iterShortcut B r < 3 ^ onesTotal B w :=
    iterShortcut_lt_three_pow_onesTotal hr
  have hmod_3m : (2 ^ B * iterShortcut B r) % 3 ^ onesTotal B w = wordC B w % 3 ^ onesTotal B w := by
    rw [hblock_r, Nat.mul_add_mod]
  exact ⟨hpar_symm, hones_eq, hshift_eq, hlt_3m, hmod_3m⟩

/-! ## 2. Zero-Calculus Strict Anti-Monotonicity of `binaryEntropy` & High-Weight `16/25` Pruning -/

/-- Zero-calculus Gibbs KL proof that `binaryEntropy` is strictly decreasing on `(1 / 2, 1)`. -/
theorem binaryEntropy_strictAnti_on_half_one {p q : ℝ}
    (hp : 1 / 2 < p) (hpq : p < q) (hq : q < 1) :
    binaryEntropy q < binaryEntropy p := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  have h1p_pos : 0 < 1 - p := by linarith
  have h1q_pos : 0 < 1 - q := by linarith
  have hpq_ne : p / q ≠ 1 := by
    intro heq
    have h1 : p = q := (div_eq_one_iff_eq hq_pos.ne').mp heq
    linarith
  have h1pq_ne : (1 - p) / (1 - q) ≠ 1 := by
    intro heq
    have h1 : 1 - p = 1 - q := (div_eq_one_iff_eq h1q_pos.ne').mp heq
    linarith
  have hkl1 := Real.log_lt_sub_one_of_pos (div_pos hp_pos hq_pos) hpq_ne
  have hkl2 := Real.log_lt_sub_one_of_pos (div_pos h1p_pos h1q_pos) h1pq_ne
  have hmul1 : q * Real.log (p / q) < p - q := by
    have h := mul_lt_mul_of_pos_left hkl1 hq_pos
    have hrhs : q * (p / q - 1) = p - q := by field_simp [hq_pos.ne']
    linarith
  have hmul2 : (1 - q) * Real.log ((1 - p) / (1 - q)) < q - p := by
    have h := mul_lt_mul_of_pos_left hkl2 h1q_pos
    have hrhs : (1 - q) * ((1 - p) / (1 - q) - 1) = q - p := by
      field_simp [h1q_pos.ne']
      ring
    linarith
  rw [Real.log_div hp_pos.ne' hq_pos.ne'] at hmul1
  rw [Real.log_div h1p_pos.ne' h1q_pos.ne'] at hmul2
  have hcross_lt : q * Real.log p + (1 - q) * Real.log (1 - p) <
      q * Real.log q + (1 - q) * Real.log (1 - q) := by linarith
  have hlog_ratio_pos : 0 < Real.log (p / (1 - p)) :=
    Real.log_pos ((one_lt_div h1p_pos).mpr (by linarith))
  rw [Real.log_div hp_pos.ne' h1p_pos.ne'] at hlog_ratio_pos
  have hdiff_pos : 0 < (q - p) * (Real.log p - Real.log (1 - p)) :=
    mul_pos (by linarith) hlog_ratio_pos
  have hp_lt_cross : p * Real.log p + (1 - p) * Real.log (1 - p) <
      q * Real.log p + (1 - q) * Real.log (1 - p) := by linarith
  have hneg_lt : -(q * Real.log q + (1 - q) * Real.log (1 - q)) <
      -(p * Real.log p + (1 - p) * Real.log (1 - p)) := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold binaryEntropy
  exact div_lt_div_of_pos_right hneg_lt hl2

/-- `log 2 / log 3 < 16 / 25` (from `2^25 = 33554432 < 43046721 = 3^16`). -/
theorem log2_div_log3_lt_sixteen_twentyfifths : Real.log 2 / Real.log 3 < 16 / 25 := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hpow : (2 : ℝ) ^ (25 : ℕ) < (3 : ℝ) ^ (16 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_cast at hlog
  rw [div_lt_div_iff₀ hl3 (by norm_num : (0 : ℝ) < 25)]
  linarith

/-- Strict entropy saving on high-weight prefixes: `H₂(16 / 25) < H₂(log 2 / log 3)`. -/
theorem binaryEntropy_sixteen_twentyfifths_lt_crit :
    binaryEntropy (16 / 25) < binaryEntropy (Real.log 2 / Real.log 3) :=
  binaryEntropy_strictAnti_on_half_one one_half_lt_log2_div_log3
    log2_div_log3_lt_sixteen_twentyfifths (by norm_num)

/-- High-weight (`16 * B ≤ 25 * m₁`) witnesses inside `ballotWitnessFinset (2^B) (2^(B+1)) L`. -/
noncomputable def highWeightShellWitnesses (B L : ℕ) : Finset ℕ :=
  (ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) L).filter
    (fun x₀ => 16 * B ≤ 25 * onesTotal B (fun t => (iterShortcut t x₀ % 2 == 1)))

/-- Near-critical (`25 * m₁ < 16 * B`) witnesses inside `ballotWitnessFinset (2^B) (2^(B+1)) L`. -/
noncomputable def nearCriticalShellWitnesses (B L : ℕ) : Finset ℕ :=
  (ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) L).filter
    (fun x₀ => 25 * onesTotal B (fun t => (iterShortcut t x₀ % 2 == 1)) < 16 * B)

/-- Exact partition of `ballotWitnessFinset (2^B) (2^(B+1)) L` and strict sub-`H₂(log₃ 2)` power
saving on `highWeightShellWitnesses B L` for all `B ≥ 1` and `L : ℕ`. -/
theorem highWeight_partition_and_strict_entropy_saving {B : ℕ} (hB : 1 ≤ B) (L : ℕ) :
    (ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) L).card =
        (highWeightShellWitnesses B L).card + (nearCriticalShellWitnesses B L).card ∧
      ((highWeightShellWitnesses B L).card : ℝ) ≤
        (2 : ℝ) ^ (binaryEntropy (16 / 25) * (B : ℝ)) ∧
      ((highWeightShellWitnesses B L).card : ℝ) <
        (2 : ℝ) ^ (binaryEntropy (Real.log 2 / Real.log 3) * (B : ℝ)) := by
  have hunion : highWeightShellWitnesses B L ∪ nearCriticalShellWitnesses B L =
      ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) L := by
    ext x₀
    simp only [highWeightShellWitnesses, nearCriticalShellWitnesses, Finset.mem_union,
      Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hx
      rcases le_or_gt (16 * B) (25 * onesTotal B (fun t => (iterShortcut t x₀ % 2 == 1))) with hle | hlt
      · exact Or.inl ⟨hx, hle⟩
      · exact Or.inr ⟨hx, hlt⟩
  have hdisj : Disjoint (highWeightShellWitnesses B L) (nearCriticalShellWitnesses B L) := by
    rw [Finset.disjoint_left]
    intro x₀ h1 h2
    have ha := (Finset.mem_filter.mp h1).2
    have hb := (Finset.mem_filter.mp h2).2
    omega
  have hcard_part : (ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) L).card =
      (highWeightShellWitnesses B L).card + (nearCriticalShellWitnesses B L).card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  let W_16 : Finset (Fin B → Bool) :=
    Finset.univ.filter (fun w =>
      (16 / 25 : ℝ) * (B : ℝ) ≤ ((Finset.univ.filter (fun i => w i = true)).card : ℝ))
  let phi : ℕ → (Fin B → Bool) := fun x₀ i => (iterShortcut i.1 x₀ % 2 == 1)
  have hmaps : Set.MapsTo phi (highWeightShellWitnesses B L : Set ℕ) (W_16 : Set (Fin B → Bool)) := by
    intro x₀ hx₀
    have hhi := (Finset.mem_filter.mp (Finset.mem_coe.mp hx₀)).2
    have hreal : (16 : ℝ) * (B : ℝ) ≤
        (25 : ℝ) * (onesTotal B (fun t => (iterShortcut t x₀ % 2 == 1)) : ℝ) := by
      exact_mod_cast hhi
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    change (16 / 25 : ℝ) * (B : ℝ) ≤
      ((Finset.univ.filter (fun i : Fin B => (iterShortcut i.1 x₀ % 2 == 1) = true)).card : ℝ)
    rw [card_fin_filter_orbit_odd_eq_onesTotal]
    linarith
  have hinj : Set.InjOn phi (highWeightShellWitnesses B L : Set ℕ) := by
    intro x₁ hx1 x₂ hx2 heq
    have hpow2 : 2 ^ B + 2 ^ B = 2 ^ (B + 1) := by rw [pow_succ]; ring
    have hx1_ico : x₁ ∈ Finset.Ico (2 ^ B) (2 ^ B + 2 ^ B) := by
      rw [hpow2]
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx1)).1).1
    have hx2_ico : x₂ ∈ Finset.Ico (2 ^ B) (2 ^ B + 2 ^ B) := by
      rw [hpow2]
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx2)).1).1
    let w : ℕ → Bool := fun t => (iterShortcut t x₁ % 2 == 1)
    have hpar_eq : ∀ t < B, (iterShortcut t x₂ % 2 == 1) = w t := fun t ht =>
      (congrFun heq ⟨t, ht⟩).symm
    have hdvd1 : 2 ^ B ∣ 3 ^ onesTotal B w * x₁ + wordC B w := iterShortcut_wordC_two_pow_dvd B x₁
    have hdvd2 : 2 ^ B ∣
        3 ^ onesTotal B (fun t => (iterShortcut t x₂ % 2 == 1)) * x₂ +
          wordC B (fun t => (iterShortcut t x₂ % 2 == 1)) :=
      iterShortcut_wordC_two_pow_dvd B x₂
    rw [onesTotal_congr hpar_eq, wordC_congr hpar_eq] at hdvd2
    have hcop : Nat.Coprime (2 ^ B) (3 ^ onesTotal B w) :=
      Nat.Coprime.pow B (onesTotal B w) (by decide : Nat.Coprime 2 3)
    exact eq_of_mem_Ico_add_of_dvd_mul_add hx1_ico hx2_ico hcop hdvd1 hdvd2
  have hle_W : ((highWeightShellWitnesses B L).card : ℝ) ≤ (W_16.card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn phi hmaps hinj
  have hW_bd : (W_16.card : ℝ) ≤ (2 : ℝ) ^ (binaryEntropy (16 / 25) * (B : ℝ)) :=
    bool_words_high_ones_card_le (by norm_num) (by norm_num)
  have hbd := hle_W.trans hW_bd
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hexp_lt : binaryEntropy (16 / 25) * (B : ℝ) <
      binaryEntropy (Real.log 2 / Real.log 3) * (B : ℝ) :=
    mul_lt_mul_of_pos_right binaryEntropy_sixteen_twentyfifths_lt_crit hB_pos
  exact ⟨hcard_part, hbd, lt_of_le_of_lt hbd (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_lt)⟩

/-! ## 3. Near-Critical Band Continuation Thinning (`14 * k < 25 * m₂`) & Cauchy-Schwarz `L²` Bound -/

/-- Residues `u ∈ [0, 2^k)` whose `k`-step shortcut parity word has `14 * k ≤ 25 * onesTotal k`. -/
def thinContResidues (k : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ k)).filter
    (fun u => 14 * k ≤ 25 * onesTotal k (fun t => (iterShortcut t u % 2 == 1)))

/-- Exponential thinning of `thinContResidues k`: `card ≤ 2 ^ (binaryEntropy (14 / 25) * k)` with
`binaryEntropy (14 / 25) < 1`. -/
theorem thinContResidues_card_le (k : ℕ) :
    ((thinContResidues k).card : ℝ) ≤ (2 : ℝ) ^ (binaryEntropy (14 / 25) * (k : ℝ)) ∧
      binaryEntropy (14 / 25) < 1 := by
  let P : (Fin k → Bool) → Prop := fun w =>
    (14 / 25 : ℝ) * (k : ℝ) ≤ ((Finset.univ.filter (fun i => w i = true)).card : ℝ)
  have hsub : thinContResidues k ⊆
      (Finset.Ico 0 (0 + 2 ^ k)).filter (fun u => P (fun i : Fin k => (iterShortcut i.1 u % 2 == 1))) := by
    intro u hu
    simp only [thinContResidues, Finset.mem_filter, Finset.mem_range] at hu
    simp only [Finset.mem_filter, Finset.mem_Ico, zero_add, zero_le, true_and, hu.1, P]
    rw [card_fin_filter_orbit_odd_eq_onesTotal]
    have hreal : (14 : ℝ) * (k : ℝ) ≤
        (25 : ℝ) * (onesTotal k (fun t => (iterShortcut t u % 2 == 1)) : ℝ) := by
      exact_mod_cast hu.2
    linarith
  have hbij := shell_parity_card_filter_eq 0 k P
  have hle1 : ((thinContResidues k).card : ℝ) ≤
      (((Finset.univ : Finset (Fin k → Bool)).filter P).card : ℝ) := by
    rw [← hbij]
    exact_mod_cast Finset.card_le_card hsub
  have hle2 := bool_words_high_ones_card_le (K := k) (p := (14 / 25 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨hle1.trans hle2, binaryEntropy_lt_one_of_mem_Ioo (by norm_num) (by norm_num)⟩

/-- Pure-`ℕ` near-critical continuation law: whenever `B ≤ 4 * k`, every witness
`x₀ ∈ nearCriticalShellWitnesses B (B + k)` (`x₀ = 2^B + r`) forces `14 * k < 25 * m₂` on its
`k`-step continuation and lands `(3^m₁ + iterShortcut B r) % 2^k` inside `thinContResidues k`. -/
theorem nearCritical_continuation_lands_in_thinContResidues {B k : ℕ} (hBk : B ≤ 4 * k)
    {x₀ : ℕ} (hx₀ : x₀ ∈ nearCriticalShellWitnesses B (B + k)) :
    let r : ℕ := x₀ - 2 ^ B
    let m₁ : ℕ := onesTotal B (fun t => (iterShortcut t r % 2 == 1))
    let m₂ : ℕ := onesTotal k (fun t => (iterShortcut t (3 ^ m₁ + iterShortcut B r) % 2 == 1))
    14 * k < 25 * m₂ ∧ (3 ^ m₁ + iterShortcut B r) % 2 ^ k ∈ thinContResidues k := by
  intro r m₁ m₂
  have hmem := Finset.mem_filter.mp hx₀
  have hbw := Finset.mem_filter.mp hmem.1
  have hico := Finset.mem_Ico.mp hbw.1
  have hpow2 : 2 ^ (B + 1) = 2 ^ B + 2 ^ B := by rw [pow_succ]; ring
  have hr_lt : r < 2 ^ B := by omega
  have hx₀_eq : x₀ = 1 * 2 ^ B + r := by omega
  have hsh := iterShortcut_translated_shell_eq hr_lt 1
  have hstrict : IsStrictBallotWord (B + k) (fun t => (iterShortcut t x₀ % 2 == 1)) :=
    (isBallotCongruenceWitness_iff_isStrictBallotWord (B + k) x₀).mp hbw.2
  have hm₁_eq : onesTotal B (fun t => (iterShortcut t x₀ % 2 == 1)) = m₁ := by
    rw [hx₀_eq]; exact hsh.2.1
  have hm₁_lt : 25 * m₁ < 16 * B := by rw [← hm₁_eq]; exact hmem.2
  have hB_iter : iterShortcut B x₀ = 3 ^ m₁ + iterShortcut B r := by
    rw [hx₀_eq]
    simpa only [one_mul] using hsh.2.2.1
  have hm_tot : onesTotal (B + k) (fun t => (iterShortcut t x₀ % 2 == 1)) = m₁ + m₂ := by
    rw [onesTotal_add, hm₁_eq]
    congr 1
    apply onesTotal_congr
    intro t _ht
    rw [iterShortcut_add, hB_iter]
  have hk_pos : 1 ≤ B + k := by
    rcases Nat.eq_zero_or_pos (B + k) with hzero | hpos
    · omega
    · exact hpos
  have h2Bk_lt : 2 ^ (B + k) < 3 ^ (m₁ + m₂) := by
    rw [← hm_tot]
    exact hstrict (B + k) hk_pos le_rfl
  have hm₂_gt : 14 * k < 25 * m₂ := by
    by_contra hnot
    have hsum_lt : 25 * (m₁ + m₂) < 16 * B + 14 * k := by omega
    have h4sum : 100 * (m₁ + m₂) ≤ 78 * B + 14 * (4 * k - B) := by omega
    have h4exp : 100 * (B + k) = 125 * B + 25 * (4 * k - B) := by omega
    have hp78 : 3 ^ 78 ≤ 2 ^ 125 := by norm_num
    have hp14 : 3 ^ 14 ≤ 2 ^ 25 := by norm_num
    have h3_le : 3 ^ (100 * (m₁ + m₂)) ≤ 2 ^ (100 * (B + k)) := by
      calc 3 ^ (100 * (m₁ + m₂))
          ≤ 3 ^ (78 * B + 14 * (4 * k - B)) := Nat.pow_le_pow_right (by omega) h4sum
        _ = (3 ^ 78) ^ B * (3 ^ 14) ^ (4 * k - B) := by
            rw [pow_add, ← pow_mul, ← pow_mul]
        _ ≤ (2 ^ 125) ^ B * (2 ^ 25) ^ (4 * k - B) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hp78 B) (Nat.pow_le_pow_left hp14 _)
        _ = 2 ^ (125 * B + 25 * (4 * k - B)) := by
            rw [← pow_mul, ← pow_mul, ← pow_add]
        _ = 2 ^ (100 * (B + k)) := by rw [← h4exp]
    have h2_lt : 2 ^ (100 * (B + k)) < 3 ^ (100 * (m₁ + m₂)) := by
      rw [Nat.mul_comm 100 (B + k), Nat.mul_comm 100 (m₁ + m₂), pow_mul, pow_mul]
      exact Nat.pow_lt_pow_left h2Bk_lt (by omega)
    omega
  refine ⟨hm₂_gt, ?_⟩
  let Y : ℕ := 3 ^ m₁ + iterShortcut B r
  let u : ℕ := Y % 2 ^ k
  have hu_lt : u < 2 ^ k := Nat.mod_lt Y (by positivity)
  have hY_eq : Y = (Y / 2 ^ k) * 2 ^ k + u := by
    dsimp only [u]
    have hdm := Nat.div_add_mod Y (2 ^ k)
    linarith
  have hsh_k := iterShortcut_translated_shell_eq hu_lt (Y / 2 ^ k)
  have hones_u : onesTotal k (fun t => (iterShortcut t ((3 ^ m₁ + iterShortcut B r) % 2 ^ k) % 2 == 1)) = m₂ := by
    change onesTotal k (fun t => (iterShortcut t u % 2 == 1)) =
      onesTotal k (fun t => (iterShortcut t Y % 2 == 1))
    rw [hY_eq]
    exact hsh_k.2.1.symm
  simp only [thinContResidues, Finset.mem_filter, Finset.mem_range]
  exact ⟨hu_lt, by omega⟩

/-- Exact Cauchy-Schwarz `L²` fibre-collision inequality for any map `f : ℕ → ℕ` sending a subset
of `S` into a thin target set `A`:
`(card {x ∈ S | f x ∈ A}) ^ 2 ≤ A.card * ∑ u ∈ A, (card {x ∈ S | f x = u}) ^ 2`. -/
theorem cauchy_schwarz_fiber_collision_sq_le (S A : Finset ℕ) (f : ℕ → ℕ) :
    ((S.filter (fun x => f x ∈ A)).card) ^ 2 ≤
      A.card * ∑ u ∈ A, ((S.filter (fun x => f x = u)).card) ^ 2 := by
  have hsum : (S.filter (fun x => f x ∈ A)).card =
      ∑ u ∈ A, (S.filter (fun x => f x = u)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun ⟨hxS, hfx⟩ => ⟨f x, hfx, hxS, rfl⟩,
        fun ⟨u, huA, hxS, hfx⟩ => ⟨hxS, hfx ▸ huA⟩⟩
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      exact hne (h1.symm.trans h2)
  rw [hsum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ))
    (fun u => ((S.filter (fun x => f x = u)).card : ℝ))
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at hcs
  exact_mod_cast hcs

/-! ## 4. Negative-Power `3`-Adic Bohr `1/26` Phase-Run Integer Rigidity (`DE-0202`) -/

/-- Single-step `1/26` zero-wrap Bohr phase rigidity over `ℤ`: if `u₁ ≡ η * 2^(2*t) (mod 3^(j+1))`
and `u₂ ≡ η * 2^(2*(t+1)) (mod 3^(j+δ+1))` (`δ ≤ 2`) both lie inside the `1/26` quiet threshold,
then `u₂ = 4 * u₁` identically in `ℤ`. -/
theorem bohr_phase_step_mul_four_eq {j δ t : ℕ} {η u₁ u₂ : ℤ} (hδ : δ ≤ 2)
    (hmod1 : (3 : ℤ) ^ (j + 1) ∣ u₁ - η * (2 : ℤ) ^ (2 * t))
    (hmod2 : (3 : ℤ) ^ (j + δ + 1) ∣ u₂ - η * (2 : ℤ) ^ (2 * (t + 1)))
    (h1 : 26 * |u₁| < (3 : ℤ) ^ (j + 1))
    (h2 : 26 * |u₂| < (3 : ℤ) ^ (j + δ + 1)) :
    u₂ = 4 * u₁ := by
  have hdvd_pow : (3 : ℤ) ^ (j + 1) ∣ (3 : ℤ) ^ (j + δ + 1) :=
    pow_dvd_pow (3 : ℤ) (by omega)
  have hmod2_low : (3 : ℤ) ^ (j + 1) ∣ u₂ - 4 * (η * (2 : ℤ) ^ (2 * t)) := by
    have h2_eq : η * (2 : ℤ) ^ (2 * (t + 1)) = 4 * (η * (2 : ℤ) ^ (2 * t)) := by
      rw [show 2 * (t + 1) = 2 * t + 2 by omega, pow_add]
      ring
    rw [← h2_eq]
    exact dvd_trans hdvd_pow hmod2
  have hmod1_four : (3 : ℤ) ^ (j + 1) ∣ 4 * u₁ - 4 * (η * (2 : ℤ) ^ (2 * t)) := by
    have hrew : 4 * u₁ - 4 * (η * (2 : ℤ) ^ (2 * t)) = 4 * (u₁ - η * (2 : ℤ) ^ (2 * t)) := by ring
    rw [hrew]
    exact dvd_mul_of_dvd_right hmod1 4
  have hdvd_diff : (3 : ℤ) ^ (j + 1) ∣ u₂ - 4 * u₁ := by
    have hsub := dvd_sub hmod2_low hmod1_four
    have hrew : (u₂ - 4 * (η * (2 : ℤ) ^ (2 * t))) - (4 * u₁ - 4 * (η * (2 : ℤ) ^ (2 * t))) =
        u₂ - 4 * u₁ := by ring
    rwa [hrew] at hsub
  have h3δ_le : (3 : ℤ) ^ δ ≤ 9 := by
    interval_cases δ <;> norm_num
  have h3_pos : (0 : ℤ) < (3 : ℤ) ^ (j + 1) := by positivity
  have h2_scaled : 26 * |u₂| < 9 * (3 : ℤ) ^ (j + 1) := by
    have hsplit : (3 : ℤ) ^ (j + δ + 1) = (3 : ℤ) ^ δ * (3 : ℤ) ^ (j + 1) := by
      rw [show j + δ + 1 = δ + (j + 1) by omega, pow_add]
    calc 26 * |u₂| < (3 : ℤ) ^ (j + δ + 1) := h2
      _ = (3 : ℤ) ^ δ * (3 : ℤ) ^ (j + 1) := hsplit
      _ ≤ 9 * (3 : ℤ) ^ (j + 1) := mul_le_mul_of_nonneg_right h3δ_le h3_pos.le
  have habs_lt : |u₂ - 4 * u₁| < (3 : ℤ) ^ (j + 1) := by
    have htri : |u₂ - 4 * u₁| ≤ |u₂| + 4 * |u₁| := by
      calc |u₂ - 4 * u₁| = |u₂ + -(4 * u₁)| := by ring_nf
        _ ≤ |u₂| + |-(4 * u₁)| := abs_add_le _ _
        _ = |u₂| + |(4 : ℤ)| * |u₁| := by rw [abs_neg, abs_mul]
        _ = |u₂| + 4 * |u₁| := by norm_num
    linarith
  have hzero : u₂ - 4 * u₁ = 0 := Int.eq_zero_of_abs_lt_dvd hdvd_diff habs_lt
  linarith

/-- Contiguous `1/26` quiet-run collapse (`a ≤ b`): forces `u b = 4^(b - a) * u a`, `3`-term
`{2, 3}` congruence `(3 : ℤ)^(j b + 1) ∣ 2^(B + k - 2 * a) * u a - ξ`, and unconditional
archimedean run ceiling whenever `2 * a + k < B` and `1 ≤ |ξ| ≤ 2^(2 * k)`. -/
theorem bohr_quiet_run_rigidity_and_three_term_cap {a b B k m₁ : ℕ} (hab : a ≤ b)
    (j : ℕ → ℕ) (u : ℕ → ℤ) (η ξ : ℤ)
    (hstep : ∀ t : ℕ, a ≤ t → t < b → j t ≤ j (t + 1) ∧ j (t + 1) ≤ j t + 2)
    (hmod : ∀ t : ℕ, a ≤ t → t ≤ b → (3 : ℤ) ^ (j t + 1) ∣ u t - η * (2 : ℤ) ^ (2 * t))
    (hquiet : ∀ t : ℕ, a ≤ t → t ≤ b → 26 * |u t| < (3 : ℤ) ^ (j t + 1)) :
    u b = (4 : ℤ) ^ (b - a) * u a ∧
      ((j b + 1 ≤ m₁ ∧ 2 * b ≤ B + k ∧ (3 : ℤ) ^ m₁ ∣ (2 : ℤ) ^ (B + k) * η - ξ) →
        (3 : ℤ) ^ (j b + 1) ∣ (2 : ℤ) ^ (B + k - 2 * a) * u a - ξ ∧
        (u a = 0 ∧ ξ ≠ 0 → (3 : ℤ) ^ (j b + 1) ≤ |ξ|) ∧
        (1 ≤ |ξ| ∧ |ξ| ≤ (2 : ℤ) ^ (2 * k) ∧ 2 * a + k < B →
          (2 : ℤ) ^ (B + k - 2 * a) * u a ≠ ξ ∧
          26 * ((3 : ℤ) ^ (j b + 1) - |ξ|) <
            (2 : ℤ) ^ (B + k - 2 * a) * (3 : ℤ) ^ (j a + 1))) := by
  have hub_eq : ∀ n : ℕ, a + n ≤ b → u (a + n) = (4 : ℤ) ^ n * u a := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
        intro hn
        have hprev := ih (by omega)
        have hst := hstep (a + n) (by omega) (by omega)
        let δ : ℕ := j (a + n + 1) - j (a + n)
        have hj_eq : j (a + n + 1) = j (a + n) + δ := by omega
        have hδ_le : δ ≤ 2 := by omega
        have hm2 := hmod (a + n + 1) (by omega) hn
        rw [hj_eq] at hm2
        have hq2 := hquiet (a + n + 1) (by omega) hn
        rw [hj_eq] at hq2
        have hmul4 := bohr_phase_step_mul_four_eq hδ_le
          (hmod (a + n) (by omega) (by omega)) hm2
          (hquiet (a + n) (by omega) (by omega)) hq2
        rw [show a + (n + 1) = a + n + 1 by omega, hmul4, hprev, pow_succ]
        ring
  have hmain_eq : u b = (4 : ℤ) ^ (b - a) * u a := by
    have h := hub_eq (b - a) (by omega)
    rwa [show a + (b - a) = b by omega] at h
  refine ⟨hmain_eq, ?_⟩
  rintro ⟨hjb_le, h2b_le, hbohr⟩
  have hdvd_jb_m1 : (3 : ℤ) ^ (j b + 1) ∣ (3 : ℤ) ^ m₁ := pow_dvd_pow (3 : ℤ) hjb_le
  have hbohr_jb : (3 : ℤ) ^ (j b + 1) ∣ (2 : ℤ) ^ (B + k) * η - ξ := dvd_trans hdvd_jb_m1 hbohr
  have hmod_b := hmod b hab le_rfl
  have hmul_b : (3 : ℤ) ^ (j b + 1) ∣
      (2 : ℤ) ^ (B + k - 2 * b) * (u b - η * (2 : ℤ) ^ (2 * b)) :=
    dvd_mul_of_dvd_right hmod_b _
  have h4_pow : (4 : ℤ) ^ (b - a) = (2 : ℤ) ^ (2 * (b - a)) := by
    rw [show (4 : ℤ) = (2 : ℤ) ^ (2 : ℕ) by norm_num, ← pow_mul]
  have hexp_rew1 : (2 : ℤ) ^ (B + k - 2 * b) * u b = (2 : ℤ) ^ (B + k - 2 * a) * u a := by
    rw [hmain_eq, h4_pow]
    have hcomb : (2 : ℤ) ^ (B + k - 2 * b) * (2 : ℤ) ^ (2 * (b - a)) =
        (2 : ℤ) ^ (B + k - 2 * a) := by
      rw [← pow_add]
      congr 1
      omega
    calc (2 : ℤ) ^ (B + k - 2 * b) * ((2 : ℤ) ^ (2 * (b - a)) * u a)
        = ((2 : ℤ) ^ (B + k - 2 * b) * (2 : ℤ) ^ (2 * (b - a))) * u a := by ring
      _ = (2 : ℤ) ^ (B + k - 2 * a) * u a := by rw [hcomb]
  have hexp_rew2 : (2 : ℤ) ^ (B + k - 2 * b) * (η * (2 : ℤ) ^ (2 * b)) =
      (2 : ℤ) ^ (B + k) * η := by
    have hcomb : (2 : ℤ) ^ (B + k - 2 * b) * (2 : ℤ) ^ (2 * b) = (2 : ℤ) ^ (B + k) := by
      rw [← pow_add]
      congr 1
      omega
    calc (2 : ℤ) ^ (B + k - 2 * b) * (η * (2 : ℤ) ^ (2 * b))
        = ((2 : ℤ) ^ (B + k - 2 * b) * (2 : ℤ) ^ (2 * b)) * η := by ring
      _ = (2 : ℤ) ^ (B + k) * η := by rw [hcomb]
  have hdvd_3term : (3 : ℤ) ^ (j b + 1) ∣ (2 : ℤ) ^ (B + k - 2 * a) * u a - ξ := by
    have hsum := dvd_add hmul_b hbohr_jb
    have hrew : (2 : ℤ) ^ (B + k - 2 * b) * (u b - η * (2 : ℤ) ^ (2 * b)) +
        ((2 : ℤ) ^ (B + k) * η - ξ) =
        (2 : ℤ) ^ (B + k - 2 * b) * u b - (2 : ℤ) ^ (B + k - 2 * b) * (η * (2 : ℤ) ^ (2 * b)) +
        ((2 : ℤ) ^ (B + k) * η - ξ) := by ring
    rw [hrew, hexp_rew1, hexp_rew2] at hsum
    have hsimpl : (2 : ℤ) ^ (B + k - 2 * a) * u a - (2 : ℤ) ^ (B + k) * η +
        ((2 : ℤ) ^ (B + k) * η - ξ) = (2 : ℤ) ^ (B + k - 2 * a) * u a - ξ := by ring
    rwa [hsimpl] at hsum
  refine ⟨hdvd_3term, ?_, ?_⟩
  · rintro ⟨hua0, hξ_ne⟩
    rw [hua0, mul_zero, zero_sub] at hdvd_3term
    have hdvd_abs : (3 : ℤ) ^ (j b + 1) ∣ |ξ| := by
      rcases abs_choice ξ with h | h
      · rw [h]; exact dvd_neg.mp hdvd_3term
      · rw [h]; exact hdvd_3term
    exact Int.le_of_dvd (abs_pos.mpr hξ_ne) hdvd_abs
  · rintro ⟨hξ_ge1, hξ_le, h2a_lt⟩
    have h2k_lt_r : 2 * k < B + k - 2 * a := by omega
    have hpow_gt : (2 : ℤ) ^ (2 * k) < (2 : ℤ) ^ (B + k - 2 * a) :=
      pow_lt_pow_right₀ (by norm_num) h2k_lt_r
    have hne : (2 : ℤ) ^ (B + k - 2 * a) * u a ≠ ξ := by
      intro heq
      rcases eq_or_ne (u a) 0 with hz | hnz
      · rw [hz, mul_zero] at heq
        have : |ξ| = 0 := by rw [← heq]; simp
        linarith
      · have hua_ge1 : 1 ≤ |u a| := Int.one_le_abs hnz
        have hlhs_abs : (2 : ℤ) ^ (B + k - 2 * a) ≤ |(2 : ℤ) ^ (B + k - 2 * a) * u a| := by
          rw [abs_mul, abs_of_pos (by positivity)]
          exact le_mul_of_one_le_right (by positivity) hua_ge1
        rw [heq] at hlhs_abs
        linarith
    refine ⟨hne, ?_⟩
    have hdiff_ne : (2 : ℤ) ^ (B + k - 2 * a) * u a - ξ ≠ 0 := sub_ne_zero.mpr hne
    have hdvd_abs : (3 : ℤ) ^ (j b + 1) ∣ |(2 : ℤ) ^ (B + k - 2 * a) * u a - ξ| := by
      rcases abs_choice ((2 : ℤ) ^ (B + k - 2 * a) * u a - ξ) with h | h
      · rw [h]; exact hdvd_3term
      · rw [h]; exact hdvd_3term.neg_right
    have hjb_le_abs : (3 : ℤ) ^ (j b + 1) ≤ |(2 : ℤ) ^ (B + k - 2 * a) * u a - ξ| :=
      Int.le_of_dvd (abs_pos.mpr hdiff_ne) hdvd_abs
    have htri : |(2 : ℤ) ^ (B + k - 2 * a) * u a - ξ| ≤
        (2 : ℤ) ^ (B + k - 2 * a) * |u a| + |ξ| := by
      calc |(2 : ℤ) ^ (B + k - 2 * a) * u a - ξ|
          = |(2 : ℤ) ^ (B + k - 2 * a) * u a + -ξ| := by ring_nf
        _ ≤ |(2 : ℤ) ^ (B + k - 2 * a) * u a| + |-ξ| := abs_add_le _ _
        _ = (2 : ℤ) ^ (B + k - 2 * a) * |u a| + |ξ| := by
            rw [abs_mul, abs_of_pos (by positivity), abs_neg]
    have hqa := hquiet a le_rfl hab
    have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ (B + k - 2 * a) := by positivity
    have hmul_qa : (2 : ℤ) ^ (B + k - 2 * a) * (26 * |u a|) <
        (2 : ℤ) ^ (B + k - 2 * a) * (3 : ℤ) ^ (j a + 1) :=
      mul_lt_mul_of_pos_left hqa hpow_pos
    linarith

/-! ## 5. Packaged Principal Theorem (`#581`) -/

/-- **Translated-Shell Shift Identity, Near-Critical Band Pruning, & Negative-Power Bohr Phase Rigidity (`#581`):**
Packages (1) the universal translated-shell `ℕ` trajectory shift law
`iterShortcut B (k * 2^B + r) = k * 3^m₁ + iterShortcut B r`, (2) zero-calculus strict
anti-monotonicity of `binaryEntropy` on `(1 / 2, 1)` and strict `H₂(16 / 25) < H₂(log 2 / log 3)`
power saving on `highWeightShellWitnesses`, (3) pure-`ℕ` near-critical continuation thinning
`14 * k < 25 * m₂` into `thinContResidues k` (`H₂(14 / 25) < 1`) with Cauchy-Schwarz `L²`
collision reduction (`B ≤ 4 * k`), and (4) `1/26` negative-power `3`-adic Bohr quiet-run integer
rigidity `u b = 4^(b - a) * u a` and `3`-term `{2, 3}` run ceiling (`DE-0202`). -/
theorem shell_shift_near_critical_band_and_bohr_phase_rigidity :
    (∀ {B r : ℕ}, r < 2 ^ B → ∀ k : ℕ,
      let w : ℕ → Bool := fun t => (iterShortcut t r % 2 == 1)
      (∀ t < B, (iterShortcut t (k * 2 ^ B + r) % 2 == 1) = w t) ∧
        iterShortcut B (k * 2 ^ B + r) = k * 3 ^ onesTotal B w + iterShortcut B r ∧
        iterShortcut B r < 3 ^ onesTotal B w) ∧
    ((∀ {p q : ℝ}, 1 / 2 < p → p < q → q < 1 → binaryEntropy q < binaryEntropy p) ∧
      binaryEntropy (16 / 25) < binaryEntropy (Real.log 2 / Real.log 3) ∧
      ∀ {B : ℕ}, 1 ≤ B → ∀ L : ℕ,
        (ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) L).card =
            (highWeightShellWitnesses B L).card + (nearCriticalShellWitnesses B L).card ∧
          ((highWeightShellWitnesses B L).card : ℝ) ≤
            (2 : ℝ) ^ (binaryEntropy (16 / 25) * (B : ℝ)) ∧
          ((highWeightShellWitnesses B L).card : ℝ) <
            (2 : ℝ) ^ (binaryEntropy (Real.log 2 / Real.log 3) * (B : ℝ))) ∧
    ((∀ k : ℕ, ((thinContResidues k).card : ℝ) ≤
        (2 : ℝ) ^ (binaryEntropy (14 / 25) * (k : ℝ)) ∧ binaryEntropy (14 / 25) < 1) ∧
      (∀ {B k : ℕ}, B ≤ 4 * k → ∀ {x₀ : ℕ}, x₀ ∈ nearCriticalShellWitnesses B (B + k) →
        let r : ℕ := x₀ - 2 ^ B
        let m₁ : ℕ := onesTotal B (fun t => (iterShortcut t r % 2 == 1))
        let m₂ : ℕ := onesTotal k (fun t => (iterShortcut t (3 ^ m₁ + iterShortcut B r) % 2 == 1))
        14 * k < 25 * m₂ ∧ (3 ^ m₁ + iterShortcut B r) % 2 ^ k ∈ thinContResidues k) ∧
      (∀ (S A : Finset ℕ) (f : ℕ → ℕ),
        ((S.filter (fun x => f x ∈ A)).card) ^ 2 ≤
          A.card * ∑ u ∈ A, ((S.filter (fun x => f x = u)).card) ^ 2)) ∧
    (∀ {a b B k m₁ : ℕ}, a ≤ b → ∀ (j : ℕ → ℕ) (u : ℕ → ℤ) (η ξ : ℤ),
      (∀ t : ℕ, a ≤ t → t < b → j t ≤ j (t + 1) ∧ j (t + 1) ≤ j t + 2) →
      (∀ t : ℕ, a ≤ t → t ≤ b → (3 : ℤ) ^ (j t + 1) ∣ u t - η * (2 : ℤ) ^ (2 * t)) →
      (∀ t : ℕ, a ≤ t → t ≤ b → 26 * |u t| < (3 : ℤ) ^ (j t + 1)) →
        u b = (4 : ℤ) ^ (b - a) * u a ∧
        ((j b + 1 ≤ m₁ ∧ 2 * b ≤ B + k ∧ (3 : ℤ) ^ m₁ ∣ (2 : ℤ) ^ (B + k) * η - ξ) →
          (3 : ℤ) ^ (j b + 1) ∣ (2 : ℤ) ^ (B + k - 2 * a) * u a - ξ ∧
          (1 ≤ |ξ| ∧ |ξ| ≤ (2 : ℤ) ^ (2 * k) ∧ 2 * a + k < B →
            (2 : ℤ) ^ (B + k - 2 * a) * u a ≠ ξ ∧
            26 * ((3 : ℤ) ^ (j b + 1) - |ξ|) <
              (2 : ℤ) ^ (B + k - 2 * a) * (3 : ℤ) ^ (j a + 1)))) := by
  refine ⟨fun hr k => ?_, ⟨fun hp hpq hq => binaryEntropy_strictAnti_on_half_one hp hpq hq,
    binaryEntropy_sixteen_twentyfifths_lt_crit,
    fun hB L => highWeight_partition_and_strict_entropy_saving hB L⟩,
    ⟨thinContResidues_card_le,
      fun {B k} hBk {x₀} hx₀ => nearCritical_continuation_lands_in_thinContResidues hBk hx₀,
      cauchy_schwarz_fiber_collision_sq_le⟩,
    fun {a b B k m₁} hab j u η ξ hstep hmod hquiet => ?_⟩
  · have h := iterShortcut_translated_shell_eq hr k
    exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩
  · have h := bohr_quiet_run_rigidity_and_three_term_cap (B := B) (k := k) (m₁ := m₁)
      hab j u η ξ hstep hmod hquiet
    exact ⟨h.1, fun hcond => ⟨(h.2 hcond).1, (h.2 hcond).2.2⟩⟩

end CollatzAnalytic.ShellShiftNearCriticalBandAndBohrPhaseRigidityCore

-- APAF Bioinformatics | ShellShiftNearCriticalBandAndBohrPhaseRigidityCore.lean | Approved | 2026-12-18
