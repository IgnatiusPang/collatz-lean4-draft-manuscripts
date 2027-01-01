/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCIntervalCompressionCarryBase

/-!
# Odd-`c` Unconditional Multi-Block Super-Cramér Interval Compression (`PT #341`, File 2/2)

Standalone, `MeasureTheory`-free (in theorem statements), `native_decide`-free, `sorryAx`-free
formalisation building on `PostTaoBridge.OddCIntervalCompressionCarryBase` and proving
unconditionally for all odd `c >= 1` (`3 ∤ c`):
1. The `collatz_518` scale function `uCollatz518 (n : ℕ) := log n / log (200 * (log n + 2) ^ 2)`,
   positivity `0 < uCollatz518 n` for all `n >= 2`, and the explicit `DE-0688` sublinear honesty
   theorem `Filter.Tendsto (fun n : ℕ => uCollatz518 n / (n : ℝ)) Filter.atTop (nhds 0)`.
2. Unconditional `2 ^ (h + r * s)`-aligned multi-block Walsh-Fourier decoupling (`delta = 0`),
   discharging `PT #340`'s `conditional_superCramer_step_from_tv` and
   `conditional_superCramer_multiblock_compounding` on every fibre-saturated surviving base
   `fibreSaturatedSet c (n * J) (r * s) (multiChunkSurvivingC c n J x0 shift)`, yielding exact
   geometric compression `(2 : ℝ) ^ (-(cramerPowerSavingCeiling * (r * s : ℕ)))` below the base
   Cramér envelope `2 ^ (shift 1) * 2 ^ ((1 - cramerPowerSavingCeiling) * n) * 2 ^ (r * s)`.
   (Note honestly: saturating to `[x0, x0 + 2 ^ (n * J + r * s))` matches the exact Cramér
   rate across the enlarged aligned domain and does NOT prove `c' > cramerPowerSavingCeiling`.)
3. Explicit shifted-interval / arbitrary-length TV-perturbation bound: for every interval
   `[x0, x0 + m)` (`m > 0`), `tvDistUnif (empiricalLaw I (nextParityBitsC c n s)) <= 2 ^ (n + s) / m`,
   so `superCramerFactor s (2 ^ (n + s) / m) < 1` unconditionally above the explicit threshold.
4. Pure-kernel non-vacuity and sharpness witnesses for `c = 1` (`3n + 1`) and `c = 5` (`3n + 5`)
   (zero `native_decide`), plus the principal bundle
   `pt341_odd_c_separated_carry_super_cramer_core`.

## External Attribution
- `hailstone_trio` / `rStation collatz_518`: uniform interval labelled-image compression framing
  and `U(n)` scale function.
- `PT #333` (`CollatzAnalytic.TwoLogWuPadeKappa9` via `OddCTwoLogWuKappa9Adapter`): unconditional
  Wu `κ = 9` / Baker linear forms in two logarithms.

## Scope & Closure Posture
`collatz_conjecture_closed = false`, `unconditional_c_prime_gt_cramer_achieved = false`.
-/

namespace PostTaoBridge.OddCIntervalCompressionSuperCramerCore

open Filter
open scoped BigOperators Classical Topology
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCShaikParityAndAffineBase
open PostTaoBridge.OddCShaikEnvelopeBase
open PostTaoBridge.OddCSharpCramerFixedBarrierCore
open PostTaoBridge.OddCTier3CramerRationalBoundsBase
open PostTaoBridge.OddCIntervalCompressionBase
open PostTaoBridge.OddCIntervalCompressionCore
open PostTaoBridge.OddCIntervalCompressionCarryBase

/-! ## 1. `uCollatz518` and Explicit `DE-0688` Sublinear Honesty Theorem -/

/-- Sublinear scale function `U(n) = log n / log (200 * (log n + 2) ^ 2)` from `collatz_518`. -/
noncomputable def uCollatz518 (n : ℕ) : ℝ :=
  Real.log (n : ℝ) / Real.log (200 * (Real.log (n : ℝ) + 2) ^ 2)

theorem uCollatz518_denom_gt_one (n : ℕ) (hn : 2 ≤ n) :
    1 < Real.log (200 * (Real.log (n : ℝ) + 2) ^ 2) := by
  have hn_pos : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos hn_pos
  have harg : (800 : ℝ) ≤ 200 * (Real.log (n : ℝ) + 2) ^ 2 := by nlinarith
  have he_lt : Real.exp 1 < 800 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 : 1 < Real.log (800 : ℝ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (800 : ℝ) := Real.log_lt_log (Real.exp_pos 1) he_lt
  exact lt_of_lt_of_le h1 (Real.log_le_log (by norm_num) harg)

theorem uCollatz518_pos (n : ℕ) (hn : 2 ≤ n) : 0 < uCollatz518 n := by
  unfold uCollatz518
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  exact div_pos (Real.log_pos hn1) (lt_trans zero_lt_one (uCollatz518_denom_gt_one n hn))

theorem uCollatz518_le_log (n : ℕ) (hn : 2 ≤ n) : uCollatz518 n ≤ Real.log (n : ℝ) := by
  unfold uCollatz518
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  exact div_le_self (Real.log_pos hn1).le (uCollatz518_denom_gt_one n hn).le

/-- **Explicit `DE-0688` Sublinear Honesty Theorem**:
`uCollatz518 n / n → 0` as `n → ∞`, confirming that sub-polynomial `exp(-c * U(n))` factors
yield zero asymptotic exponent increase above `cramerPowerSavingCeiling`. -/
theorem tendsto_uCollatz518_div_nat_zero :
    Tendsto (fun n : ℕ => uCollatz518 n / (n : ℝ)) atTop (nhds 0) := by
  have htop : Tendsto (fun n : ℕ => (2 : ℝ) / Real.sqrt (n : ℝ)) atTop (nhds 0) := by
    have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsqrt).const_mul (2 : ℝ)
  refine squeeze_zero' ?_ ?_ htop
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact div_nonneg (uCollatz518_pos n hn).le (by positivity)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have h1 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hsq_pos]
      have h2 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt hn_pos.le]
      linarith
    have hsq_eq : Real.sqrt (n : ℝ) / (n : ℝ) = 1 / Real.sqrt (n : ℝ) := by
      rw [div_eq_div_iff hn_pos.ne' hsq_pos.ne', one_mul, Real.mul_self_sqrt hn_pos.le]
    calc uCollatz518 n / (n : ℝ)
        ≤ Real.log (n : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right (uCollatz518_le_log n hn) hn_pos.le
      _ ≤ (2 * Real.sqrt (n : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hlog_le hn_pos.le
      _ = 2 / Real.sqrt (n : ℝ) := by
          rw [mul_div_assoc, hsq_eq]; ring

/-! ## 2. Unconditional Multi-Chunk Super-Cramér Compression on Aligned Fibres -/

/-- Fibre-saturated set obtained by attaching a complete `2 ^ L`-translate fibre at horizon `h`
to each representative `x ∈ B`. -/
def fibreSaturatedSet (c h L : ℕ) (B : Finset ℕ) : Finset ℕ :=
  B.biUnion (fun x => wordFibreTranslateSet c h x L)

theorem fibreSaturatedSet_card {c h L : ℕ} {B : Finset ℕ}
    (hdisj : Set.PairwiseDisjoint (B : Set ℕ) (fun x => wordFibreTranslateSet c h x L)) :
    (fibreSaturatedSet c h L B).card = B.card * 2 ^ L := by
  unfold fibreSaturatedSet
  rw [Finset.card_biUnion hdisj]
  simp [wordFibreTranslateSet_card]

theorem fibreSaturatedSet_subset_Ico {c h L x0 : ℕ} {B : Finset ℕ}
    (hB : B ⊆ Finset.Ico x0 (x0 + 2 ^ h)) :
    fibreSaturatedSet c h L B ⊆ Finset.Ico x0 (x0 + 2 ^ (h + L)) := by
  intro y hy
  obtain ⟨x, hxB, hyx⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨hx1, hx2⟩ := Finset.mem_Ico.mp (hB hxB)
  obtain ⟨q, hq, rfl⟩ := mem_wordFibreTranslateSet_iff.mp hyx
  refine Finset.mem_Ico.mpr ⟨by omega, ?_⟩
  have hpow : 2 ^ (h + L) = 2 ^ L * 2 ^ h := by rw [pow_add, mul_comm]
  have hle : q * 2 ^ h + 2 ^ h ≤ 2 ^ L * 2 ^ h := by
    have := Nat.mul_le_mul_right (2 ^ h) (Nat.succ_le_of_lt hq)
    linarith
  omega

/-- Any subset `B ⊆ [x0, x0 + 2 ^ h)` yields pairwise-disjoint `2 ^ L`-translate fibres. -/
theorem pairwiseDisjoint_of_subset_Ico (c h L x0 : ℕ) {B : Finset ℕ}
    (hB : B ⊆ Finset.Ico x0 (x0 + 2 ^ h)) :
    Set.PairwiseDisjoint (B : Set ℕ) (fun x => wordFibreTranslateSet c h x L) :=
  fun _x hx _y hy hne => pairwiseDisjoint_wordFibreTranslateSet c h x0 L (hB hx) (hB hy) hne

/-- Two-sided equivalence: `multiChunkSurvivingC c n J x0 shift` embeds into `[x0, x0 + 2 ^ (n * J))`
whenever `1 <= J`. -/
theorem multiChunkSurvivingC_subset_Ico_horiz (c n J x0 : ℕ) (hJ : 1 ≤ J) (shift : ℕ → ℝ) :
    multiChunkSurvivingC c n J x0 shift ⊆ Finset.Ico x0 (x0 + 2 ^ (n * J)) := by
  intro x hx
  have hmem := Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1
  have hpow : 2 ^ n ≤ 2 ^ (n * J) := Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right n hJ)
  exact Finset.mem_Ico.mpr ⟨hmem.1, by omega⟩

/-- **Unconditional Single-Block Super-Cramér Step (`delta = 0`)**:
For every odd `c >= 1`, `h, s : ℕ`, and any subset `B ⊆ [x0, x0 + 2 ^ h)`, the aligned saturated
set `S := fibreSaturatedSet c h s B` satisfies exact Walsh-Fourier orthogonality (`L^2 = 0`,
`TV = 0`), strict contraction `superCramerFactor s 0 < 1` (for `s >= 1`), and exact
`2 ^ (-(cramerPowerSavingCeiling * s))` compression via `PT #340`'s
`conditional_superCramer_step_from_tv`. -/
theorem unconditional_superCramer_step_aligned {c : ℕ} (hc : c % 2 = 1)
    (h s x0 : ℕ) {B : Finset ℕ} (hB : B ⊆ Finset.Ico x0 (x0 + 2 ^ h)) :
    let S := fibreSaturatedSet c h s B
    (S.Nonempty →
      ∑ T ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
        (walshCoeff (empiricalLaw S (nextParityBitsC c h s)) T) ^ 2 = 0 ∧
      tvDistUnif (empiricalLaw S (nextParityBitsC c h s)) = 0) ∧
    (1 ≤ s → superCramerFactor s 0 < 1) ∧
    (labelledImageCountOnC c (h + s)
      (S.filter (fun x => (s : ℝ) / logTwoThree ≤ (oddCountC c (orbitC c h x) s : ℝ))) : ℝ) ≤
      (2 : ℝ) ^ (-(cramerPowerSavingCeiling * (s : ℝ))) * (S.card : ℝ) := by
  intro S
  have hdisj := pairwiseDisjoint_of_subset_Ico c h s x0 hB
  have horth : S.Nonempty →
      ∑ T ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
        (walshCoeff (empiricalLaw S (nextParityBitsC c h s)) T) ^ 2 = 0 ∧
      tvDistUnif (empiricalLaw S (nextParityBitsC c h s)) = 0 := by
    intro hS
    have hBne : B.Nonempty := by
      obtain ⟨y, hy⟩ := hS
      obtain ⟨b, hb, _⟩ := Finset.mem_biUnion.mp hy
      exact ⟨b, hb⟩
    have hres := walsh_and_tv_biUnion_wordFibre_eq_zero hc hdisj hBne
    exact ⟨hres.2.1, hres.2.2⟩
  have hlt1 : 1 ≤ s → superCramerFactor s 0 < 1 := fun hs => by
    apply superCramerFactor_lt_one
    rw [sub_pos]
    have hc_pos : 0 < cramerPowerSavingCeiling :=
      lt_of_lt_of_le (by norm_num) cramerPowerSavingCeiling_rational_bounds.1
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)
  have hstep := conditional_superCramer_step_from_tv (c := c) (h := h) (s := s) (S := S)
    (delta := 0) le_rfl (fun hS => (horth hS).2.le)
  have hcard : (labelledImageCountOnC c (h + s)
      (S.filter (fun x => (s : ℝ) / logTwoThree ≤ (oddCountC c (orbitC c h x) s : ℝ))) : ℝ) ≤
      ((S.filter (fun x => (s : ℝ) / logTwoThree ≤
        (oddCountC c (orbitC c h x) s : ℝ))).card : ℝ) := by
    exact_mod_cast labelledImageCountOnC_le_card c (h + s) _
  exact ⟨horth, hlt1, hcard.trans (by simpa [superCramerFactor] using hstep)⟩

/-- Key structural lemma: any block-prefix filtered subset `Sj` of a `2 ^ (r * s)`-saturated set
`fibreSaturatedSet c h0 (r * s) B` (`j < r`) partitions into pairwise-disjoint complete
`wordFibreTranslateSet c (h0 + j * s) y s` fibres, hence has exact `TV = 0` for
`nextParityBitsC c (h0 + j * s) s`. -/
theorem tvDistUnif_multiblock_stage_eq_zero {c : ℕ} (hc : c % 2 = 1)
    {h0 r s j x0 : ℕ} (hj : j < r) {B : Finset ℕ}
    (hB : B ⊆ Finset.Ico x0 (x0 + 2 ^ h0)) :
    let S0 := fibreSaturatedSet c h0 (r * s) B
    let Sj := S0.filter (fun x => ∀ i : ℕ, i < j →
      (s : ℝ) / logTwoThree ≤ (oddCountC c (orbitC c (h0 + i * s) x) s : ℝ))
    Sj.Nonempty →
      tvDistUnif (empiricalLaw Sj (nextParityBitsC c (h0 + j * s) s)) = 0 := by
  intro S0 Sj hSj
  let h_j := h0 + j * s
  -- Representatives in `Sj` whose block-`j` base-`2^s` digit is `0`.
  let Dj := Sj.filter (fun y => (((y - x0) / 2 ^ h_j) % 2 ^ s) = 0)
  have hdiv_shift : ∀ (x q : ℕ), x0 ≤ x → x < x0 + 2 ^ h0 →
      (x + q * 2 ^ h0 - x0) / 2 ^ h_j = q / 2 ^ (j * s) := fun x q hx1 hx2 => by
    have hpow_js : 2 ^ h_j = 2 ^ (j * s) * 2 ^ h0 := by dsimp [h_j]; rw [pow_add, mul_comm]
    have hxlt : x - x0 < 2 ^ h0 := by omega
    have hsub : x + q * 2 ^ h0 - x0 = (x - x0) + (q % 2 ^ (j * s)) * 2 ^ h0 +
        (q / 2 ^ (j * s)) * (2 ^ (j * s) * 2 ^ h0) := by
      have h1 := Nat.div_add_mod q (2 ^ (j * s))
      have h2 : x + q * 2 ^ h0 - x0 = (x - x0) + q * 2 ^ h0 := by omega
      rw [h2]; nlinarith
    have hlow : (x - x0) + (q % 2 ^ (j * s)) * 2 ^ h0 < 2 ^ (j * s) * 2 ^ h0 := by
      have hm := Nat.mod_lt q (pow_pos (by omega : 0 < 2) (j * s))
      have hmul := Nat.mul_le_mul_right (2 ^ h0) (Nat.succ_le_of_lt hm)
      rw [Nat.succ_mul] at hmul; omega
    rw [hsub, hpow_js, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlow, zero_add]
  have hmem_fib : ∀ y ∈ Dj, ∀ z ∈ wordFibreTranslateSet c h_j y s, z ∈ Sj := by
    intro y hy z hz
    obtain ⟨hySj, hy0⟩ := Finset.mem_filter.mp hy
    obtain ⟨hyS0, hy_cond⟩ := Finset.mem_filter.mp hySj
    obtain ⟨x, hxB, hyx⟩ := Finset.mem_biUnion.mp hyS0
    obtain ⟨q, hq, rfl⟩ := mem_wordFibreTranslateSet_iff.mp hyx
    obtain ⟨q', hq', rfl⟩ := mem_wordFibreTranslateSet_iff.mp hz
    have hxb := Finset.mem_Ico.mp (hB hxB)
    have hpow_js : 2 ^ h_j = 2 ^ (j * s) * 2 ^ h0 := by dsimp [h_j]; rw [pow_add, mul_comm]
    have hzS0 : x + q * 2 ^ h0 + q' * 2 ^ h_j ∈ S0 := by
      refine Finset.mem_biUnion.mpr ⟨x, hxB, mem_wordFibreTranslateSet_iff.mpr ?_⟩
      refine ⟨q + q' * 2 ^ (j * s), ?_, by rw [hpow_js]; ring⟩
      rw [hdiv_shift x q hxb.1 hxb.2] at hy0
      have hq_decomp : q = q % 2 ^ (j * s) + (q / 2 ^ (j * s) / 2 ^ s) * (2 ^ (j * s) * 2 ^ s) := by
        have h1 := Nat.div_add_mod q (2 ^ (j * s))
        have h2 := Nat.div_add_mod (q / 2 ^ (j * s)) (2 ^ s)
        rw [hy0, add_zero] at h2
        calc q = 2 ^ (j * s) * (q / 2 ^ (j * s)) + q % 2 ^ (j * s) := h1.symm
          _ = 2 ^ (j * s) * (2 ^ s * (q / 2 ^ (j * s) / 2 ^ s)) + q % 2 ^ (j * s) := by rw [h2]
          _ = q % 2 ^ (j * s) + (q / 2 ^ (j * s) / 2 ^ s) * (2 ^ (j * s) * 2 ^ s) := by ring
      have hpow_r : 2 ^ (r * s) = 2 ^ ((r - (j + 1)) * s) * (2 ^ (j * s) * 2 ^ s) := by
        rw [← pow_add, ← pow_add]; congr 1
        have h1 : (r - (j + 1) + (j + 1)) * s = r * s := by rw [Nat.sub_add_cancel hj]
        linarith
      have hd_lt : q / 2 ^ (j * s) / 2 ^ s < 2 ^ ((r - (j + 1)) * s) := by
        have hq_div : q / 2 ^ (j * s) < 2 ^ ((r - (j + 1)) * s) * 2 ^ s := by
          apply Nat.div_lt_of_lt_mul
          have : q < 2 ^ (j * s) * (2 ^ ((r - (j + 1)) * s) * 2 ^ s) := by
            rw [show 2 ^ (j * s) * (2 ^ ((r - (j + 1)) * s) * 2 ^ s) = 2 ^ (r * s) by rw [hpow_r]; ring]
            exact hq
          exact this
        exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hq_div (mul_comm _ _))
      have hlow_sum : q % 2 ^ (j * s) + q' * 2 ^ (j * s) < 2 ^ (j * s) * 2 ^ s := by
        have hm := Nat.mod_lt q (pow_pos (by omega : 0 < 2) (j * s))
        have hmul := Nat.mul_le_mul_right (2 ^ (j * s)) (Nat.succ_le_of_lt hq')
        rw [Nat.succ_mul] at hmul; linarith
      have hstep := Nat.mul_le_mul_right (2 ^ (j * s) * 2 ^ s) (Nat.succ_le_of_lt hd_lt)
      rw [Nat.succ_mul] at hstep
      rw [hpow_r]
      calc q + q' * 2 ^ (j * s)
          = (q % 2 ^ (j * s) + q' * 2 ^ (j * s)) +
              (q / 2 ^ (j * s) / 2 ^ s) * (2 ^ (j * s) * 2 ^ s) := by
              conv_lhs => arg 1; rw [hq_decomp]
              ring
        _ < 2 ^ (j * s) * 2 ^ s + (q / 2 ^ (j * s) / 2 ^ s) * (2 ^ (j * s) * 2 ^ s) :=
            Nat.add_lt_add_right hlow_sum _
        _ ≤ 2 ^ ((r - (j + 1)) * s) * (2 ^ (j * s) * 2 ^ s) := by linarith
    refine Finset.mem_filter.mpr ⟨hzS0, fun i hi => ?_⟩
    have hword : boolParityWordC c h_j (x + q * 2 ^ h0 + q' * 2 ^ h_j) =
        boolParityWordC c h_j (x + q * 2 ^ h0) :=
      boolParityWordC_add_mul_pow_two hc h_j (x + q * 2 ^ h0) q'
    have hi_le : h0 + i * s + s ≤ h_j := by
      dsimp [h_j]
      have h1 : (i + 1) * s ≤ j * s := Nat.mul_le_mul_right s hi
      linarith
    have hodd_eq : oddCountC c (orbitC c (h0 + i * s) (x + q * 2 ^ h0 + q' * 2 ^ h_j)) s =
        oddCountC c (orbitC c (h0 + i * s) (x + q * 2 ^ h0)) s := by
      have hadd1 := oddCountC_add c (x + q * 2 ^ h0 + q' * 2 ^ h_j) (h0 + i * s) s
      have hadd2 := oddCountC_add c (x + q * 2 ^ h0) (h0 + i * s) s
      have hp1 := oddCountC_prefix_eq_of_boolParityWordC_eq hword (Nat.le_trans (Nat.le_add_right _ s) hi_le)
      have hp2 := oddCountC_prefix_eq_of_boolParityWordC_eq hword hi_le
      omega
    rw [hodd_eq]
    exact hy_cond i hi
  have hSj_eq : Sj = Dj.biUnion (fun y => wordFibreTranslateSet c h_j y s) := by
    ext z
    constructor
    · intro hz
      have hzS0 := (Finset.mem_filter.mp hz).1
      obtain ⟨x, hxB, hzx⟩ := Finset.mem_biUnion.mp hzS0
      obtain ⟨q, hq, rfl⟩ := mem_wordFibreTranslateSet_iff.mp hzx
      have hxb := Finset.mem_Ico.mp (hB hxB)
      have hpow_js : 2 ^ h_j = 2 ^ (j * s) * 2 ^ h0 := by dsimp [h_j]; rw [pow_add, mul_comm]
      let q_cur := (q / 2 ^ (j * s)) % 2 ^ s
      let q_base := q - q_cur * 2 ^ (j * s)
      have hq_base_le : q_base ≤ q := Nat.sub_le _ _
      have hq_cur_le : q_cur * 2 ^ (j * s) ≤ q :=
        (Nat.mul_le_mul_right _ (Nat.mod_le (q / 2 ^ (j * s)) (2 ^ s))).trans
          (Nat.div_mul_le_self q (2 ^ (j * s)))
      let y := x + q_base * 2 ^ h0
      have hzy : x + q * 2 ^ h0 = y + q_cur * 2 ^ h_j := by
        dsimp [y]; rw [hpow_js]
        have : q_base + q_cur * 2 ^ (j * s) = q := Nat.sub_add_cancel hq_cur_le
        calc x + q * 2 ^ h0 = x + (q_base + q_cur * 2 ^ (j * s)) * 2 ^ h0 := by rw [this]
          _ = x + q_base * 2 ^ h0 + q_cur * (2 ^ (j * s) * 2 ^ h0) := by ring
      have hyS0 : y ∈ S0 :=
        Finset.mem_biUnion.mpr ⟨x, hxB, mem_wordFibreTranslateSet_iff.mpr
          ⟨q_base, lt_of_le_of_lt hq_base_le hq, rfl⟩⟩
      have hySj : y ∈ Sj := by
        refine Finset.mem_filter.mpr ⟨hyS0, fun i hi => ?_⟩
        have hword : boolParityWordC c h_j (x + q * 2 ^ h0) = boolParityWordC c h_j y := by
          rw [hzy]; exact boolParityWordC_add_mul_pow_two hc h_j y q_cur
        have hi_le : h0 + i * s + s ≤ h_j := by
          dsimp [h_j]
          have : (i + 1) * s ≤ j * s := Nat.mul_le_mul_right s hi
          linarith
        have hodd_eq : oddCountC c (orbitC c (h0 + i * s) y) s =
            oddCountC c (orbitC c (h0 + i * s) (x + q * 2 ^ h0)) s := by
          have hadd1 := oddCountC_add c (x + q * 2 ^ h0) (h0 + i * s) s
          have hadd2 := oddCountC_add c y (h0 + i * s) s
          have hp1 := oddCountC_prefix_eq_of_boolParityWordC_eq hword
            (Nat.le_trans (Nat.le_add_right _ s) hi_le)
          have hp2 := oddCountC_prefix_eq_of_boolParityWordC_eq hword hi_le
          omega
        rw [hodd_eq]
        exact (Finset.mem_filter.mp hz).2 i hi
      have hy_digit : ((y - x0) / 2 ^ h_j) % 2 ^ s = 0 := by
        rw [show y = x + q_base * 2 ^ h0 from rfl, hdiv_shift x q_base hxb.1 hxb.2]
        have hq_eq : q_base = q % 2 ^ (j * s) + (q / 2 ^ (j * s) / 2 ^ s * 2 ^ s) * 2 ^ (j * s) := by
          have h1 := Nat.div_add_mod (q / 2 ^ (j * s)) (2 ^ s)
          have h2 := Nat.div_add_mod q (2 ^ (j * s))
          have hsum : q = (q % 2 ^ (j * s) + (q / 2 ^ (j * s) / 2 ^ s * 2 ^ s) * 2 ^ (j * s)) +
              q_cur * 2 ^ (j * s) := by
            dsimp [q_cur]
            calc q = 2 ^ (j * s) * (q / 2 ^ (j * s)) + q % 2 ^ (j * s) := h2.symm
              _ = 2 ^ (j * s) * (2 ^ s * (q / 2 ^ (j * s) / 2 ^ s) + q / 2 ^ (j * s) % 2 ^ s) +
                  q % 2 ^ (j * s) := by rw [h1]
              _ = (q % 2 ^ (j * s) + (q / 2 ^ (j * s) / 2 ^ s * 2 ^ s) * 2 ^ (j * s)) +
                  q / 2 ^ (j * s) % 2 ^ s * 2 ^ (j * s) := by ring
          exact Nat.sub_eq_of_eq_add hsum
        rw [hq_eq, Nat.add_mul_div_right _ _ (pow_pos (by omega : 0 < 2) (j * s)),
          Nat.div_eq_of_lt (Nat.mod_lt q (pow_pos (by omega : 0 < 2) (j * s))), zero_add,
          Nat.mul_mod_left]
      refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨hySj, hy_digit⟩,
        mem_wordFibreTranslateSet_iff.mpr ⟨q_cur, Nat.mod_lt _ (pow_pos (by omega) s), hzy⟩⟩
    · intro hz
      obtain ⟨y, hyDj, hzy⟩ := Finset.mem_biUnion.mp hz
      exact hmem_fib y hyDj z hzy
  have hdisj : Set.PairwiseDisjoint (Dj : Set ℕ) (fun y => wordFibreTranslateSet c h_j y s) := by
    intro y1 hy1 y2 hy2 hne
    change Disjoint (wordFibreTranslateSet c h_j y1 s) (wordFibreTranslateSet c h_j y2 s)
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨q1, hq1, rfl⟩ := mem_wordFibreTranslateSet_iff.mp hz1
    obtain ⟨q2, hq2, heq⟩ := mem_wordFibreTranslateSet_iff.mp hz2
    have h1_ge : x0 ≤ y1 := by
      have ⟨x, hxB, hyx⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy1).1).1
      obtain ⟨q, _, rfl⟩ := mem_wordFibreTranslateSet_iff.mp hyx
      have := (Finset.mem_Ico.mp (hB hxB)).1; omega
    have h2_ge : x0 ≤ y2 := by
      have ⟨x, hxB, hyx⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy2).1).1
      obtain ⟨q, _, rfl⟩ := mem_wordFibreTranslateSet_iff.mp hyx
      have := (Finset.mem_Ico.mp (hB hxB)).1; omega
    have h1_d := (Finset.mem_filter.mp hy1).2
    have h2_d := (Finset.mem_filter.mp hy2).2
    have hd_eq : q1 = q2 := by
      have hm1 : ((y1 + q1 * 2 ^ h_j - x0) / 2 ^ h_j) % 2 ^ s = q1 := by
        rw [show y1 + q1 * 2 ^ h_j - x0 = (y1 - x0) + q1 * 2 ^ h_j by omega,
          Nat.add_mul_div_right _ _ (pow_pos (by omega) h_j),
          show ((y1 - x0) / 2 ^ h_j + q1) % 2 ^ s = q1 % 2 ^ s by
            rw [Nat.add_mod, h1_d, zero_add, Nat.mod_mod], Nat.mod_eq_of_lt hq1]
      have hm2 : ((y2 + q2 * 2 ^ h_j - x0) / 2 ^ h_j) % 2 ^ s = q2 := by
        rw [show y2 + q2 * 2 ^ h_j - x0 = (y2 - x0) + q2 * 2 ^ h_j by omega,
          Nat.add_mul_div_right _ _ (pow_pos (by omega) h_j),
          show ((y2 - x0) / 2 ^ h_j + q2) % 2 ^ s = q2 % 2 ^ s by
            rw [Nat.add_mod, h2_d, zero_add, Nat.mod_mod], Nat.mod_eq_of_lt hq2]
      rw [← hm1, heq, hm2]
    subst hd_eq
    exact hne (Nat.add_right_cancel heq)
  have hDj_ne : Dj.Nonempty := by
    obtain ⟨z, hz⟩ := hSj
    rw [hSj_eq] at hz
    obtain ⟨y, hy, _⟩ := Finset.mem_biUnion.mp hz
    exact ⟨y, hy⟩
  rw [hSj_eq]
  exact (walsh_and_tv_biUnion_wordFibre_eq_zero hc hdisj hDj_ne).2.2

/-- **Unconditional Multi-Chunk Super-Cramér Interval Compression (`PT #341`, discharging `PT #340`)**:
For every odd `c >= 1` (`3 ∤ c`), every `n`, `J >= 1`, `r >= 1`, `s >= 1`, every translate `x0 : ℕ`,
and every shift profile with `0 <= shift 1`, unconditionally discharges
`PT #340`'s `conditional_superCramer_multiblock_compounding` with `delta = 0` on the aligned
fibre-saturated surviving set `S0 := fibreSaturatedSet c (n * J) (r * s) (multiChunkSurvivingC c n J x0 shift)`. -/
theorem unconditional_superCramer_multiblock_aligned
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (n J r s x0 : ℕ) (hJ : 1 ≤ J) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (shift : ℕ → ℝ) (hshift1 : 0 ≤ shift 1) :
    let B := multiChunkSurvivingC c n J x0 shift
    let S0 := fibreSaturatedSet c (n * J) (r * s) B
    let Sr := S0.filter (fun x => ∀ i : ℕ, i < r →
      (s : ℝ) / logTwoThree ≤ (oddCountC c (orbitC c (n * J + i * s) x) s : ℝ))
    (2 : ℝ) ^ (-(cramerPowerSavingCeiling * ((r * s : ℕ) : ℝ))) < 1 ∧
    (labelledImageCountOnC c (n * J + r * s) Sr : ℝ) ≤
      (2 : ℝ) ^ (-(cramerPowerSavingCeiling * ((r * s : ℕ) : ℝ))) * (S0.card : ℝ) ∧
    (S0.card : ℝ) ≤
      (2 : ℝ) ^ ((r * s : ℕ) : ℝ) *
        ((2 : ℝ) ^ (shift 1) * (2 : ℝ) ^ ((1 - cramerPowerSavingCeiling) * (n : ℝ))) := by
  have _ := hc3
  intro B S0 Sr
  have hB : B ⊆ Finset.Ico x0 (x0 + 2 ^ (n * J)) :=
    multiChunkSurvivingC_subset_Ico_horiz c n J x0 hJ shift
  have hcomp := conditional_superCramer_multiblock_compounding
    (c := c) (h0 := n * J) (s := s) (S0 := S0) (delta := 0) le_rfl r
    (fun j hj hSj => (tvDistUnif_multiblock_stage_eq_zero hc hj hB hSj).le)
  have hpow_eq : (superCramerFactor s 0) ^ r =
      (2 : ℝ) ^ (-(cramerPowerSavingCeiling * ((r * s : ℕ) : ℝ))) := by
    simp only [superCramerFactor, add_zero]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; push_cast; ring
  have hlt1 : (2 : ℝ) ^ (-(cramerPowerSavingCeiling * ((r * s : ℕ) : ℝ))) < 1 := by
    have hc_pos : 0 < cramerPowerSavingCeiling :=
      lt_of_lt_of_le (by norm_num) cramerPowerSavingCeiling_rational_bounds.1
    have hrs_pos : (0 : ℝ) < ((r * s : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by omega : 0 < r) (by omega : 0 < s)
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)
  have hcard_img : (labelledImageCountOnC c (n * J + r * s) Sr : ℝ) ≤ (Sr.card : ℝ) := by
    exact_mod_cast labelledImageCountOnC_le_card c (n * J + r * s) Sr
  have hS0_card : (S0.card : ℝ) ≤
      (2 : ℝ) ^ ((r * s : ℕ) : ℝ) *
        ((2 : ℝ) ^ (shift 1) * (2 : ℝ) ^ ((1 - cramerPowerSavingCeiling) * (n : ℝ))) := by
    have hdisj := pairwiseDisjoint_of_subset_Ico c (n * J) (r * s) x0 hB
    rw [fibreSaturatedSet_card hdisj]
    push_cast
    rw [show (2 : ℝ) ^ ((r : ℝ) * (s : ℝ)) = (2 : ℝ) ^ (r * s) by
      rw [← Nat.cast_mul, Real.rpow_natCast], mul_comm]
    have hB_le : (B.card : ℝ) ≤
        (2 : ℝ) ^ (shift 1) * (2 : ℝ) ^ ((1 - cramerPowerSavingCeiling) * (n : ℝ)) :=
      (by exact_mod_cast Finset.card_le_card (multiChunkSurvivingC_subset_first c n J x0 shift hJ) :
        (B.card : ℝ) ≤ _).trans (card_survivingAboveC_shifted_le_cramer hc n x0 hshift1)
    exact mul_le_mul_of_nonneg_left hB_le (by positivity)
  exact ⟨hlt1, hcard_img.trans (by rwa [hpow_eq] at hcomp), hS0_card⟩

/-! ## 3. Explicit Shifted-Interval / Arbitrary-Length TV-Perturbation Bound -/

/-- Exact TV-perturbation bound for `nextParityBitsC c n s` on any arbitrary-length interval
`[x0, x0 + m)` (`m > 0`): `tvDistUnif <= 2 ^ (n + s) / m`. -/
theorem tvDistUnif_interval_nextParityBitsC_le {c : ℕ} (hc : c % 2 = 1)
    (n s x0 m : ℕ) (hm : 0 < m) :
    tvDistUnif (empiricalLaw (Finset.Ico x0 (x0 + m)) (nextParityBitsC c n s)) ≤
      (2 : ℝ) ^ (n + s) / (m : ℝ) := by
  let L := 2 ^ (n + s)
  let Q := m / L
  let R := m % L
  let I := Finset.Ico x0 (x0 + m)
  let I_full := Finset.Ico x0 (x0 + Q * L)
  let I_rem := Finset.Ico (x0 + Q * L) (x0 + m)
  have hm_eq : Q * L + R = m := by
    have := Nat.div_add_mod m L; rw [mul_comm] at this; exact this
  have hR_lt : R < L := Nat.mod_lt m (pow_pos (by omega) (n + s))
  have hpart : I = I_full ∪ I_rem ∧ Disjoint I_full I_rem := by
    refine ⟨?_, ?_⟩
    · ext x; simp only [I, I_full, I_rem, Finset.mem_Ico, Finset.mem_union]; omega
    · rw [Finset.disjoint_left]; intro x h1 h2
      have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega
  have hfull_count : ∀ v : Fin s → Bool,
      (I_full.filter (fun x => nextParityBitsC c n s x = v)).card = Q * 2 ^ n := by
    intro v
    have hblocks : I_full = (Finset.range Q).biUnion
        (fun k => Finset.Ico (x0 + k * L) (x0 + k * L + L)) := by
      ext x; simp only [I_full, Finset.mem_Ico, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · intro ⟨hlo, hhi⟩
        have hLpos : 0 < L := pow_pos (by omega) (n + s)
        refine ⟨(x - x0) / L, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega), ?_, ?_⟩
        · have hdm := Nat.div_mul_le_self (x - x0) L; omega
        · have hdm := Nat.div_add_mod (x - x0) L
          have hmod := Nat.mod_lt (x - x0) hLpos
          rw [mul_comm] at hdm
          have : ((x - x0) / L) * L + L > x - x0 := by linarith
          omega
      · rintro ⟨k, hk, h1, h2⟩
        have hle : (k + 1) * L ≤ Q * L := Nat.mul_le_mul_right L hk
        rw [Nat.succ_mul] at hle
        exact ⟨by omega, by omega⟩
    have hdisj_b : Set.PairwiseDisjoint (Finset.range Q : Set ℕ)
        (fun k => Finset.Ico (x0 + k * L) (x0 + k * L + L)) := by
      intro k1 _ k2 _ hne
      change Disjoint (Finset.Ico (x0 + k1 * L) (x0 + k1 * L + L))
        (Finset.Ico (x0 + k2 * L) (x0 + k2 * L + L))
      rw [Finset.disjoint_left]; intro x h1 h2
      have hb1 := Finset.mem_Ico.mp h1; have hb2 := Finset.mem_Ico.mp h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (k1 + 1) * L ≤ k2 * L := Nat.mul_le_mul_right L hlt
        rw [Nat.succ_mul] at hle; omega
      · have hle : (k2 + 1) * L ≤ k1 * L := Nat.mul_le_mul_right L hgt
        rw [Nat.succ_mul] at hle; omega
    have hsingle : ∀ a : ℕ,
        ((Finset.Ico a (a + L)).filter (fun x => nextParityBitsC c n s x = v)).card = 2 ^ n := by
      intro a
      have hbi : Finset.Ico a (a + L) =
          (Finset.Ico a (a + 2 ^ n)).biUnion (fun x => wordFibreTranslateSet c n x s) :=
        Ico_eq_biUnion_wordFibreTranslateSet c n a s
      rw [hbi, Finset.filter_biUnion,
        Finset.card_biUnion (fun x hx y hy hne =>
          Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            (pairwiseDisjoint_wordFibreTranslateSet c n a s hx hy hne))]
      simp [card_wordFibreTranslateSet_filter_nextParityBitsC hc n _ s v]
    rw [hblocks, Finset.filter_biUnion,
      Finset.card_biUnion (fun k1 hk1 k2 hk2 hne =>
        Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hdisj_b hk1 hk2 hne))]
    simp [hsingle]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hI_card : I.card = m := by simp [I]
  have hIrem_card : I_rem.card = R := by simp [I_rem]; omega
  have hterm : ∀ v : Fin s → Bool,
      |empiricalLaw I (nextParityBitsC c n s) v - 1 / (2 : ℝ) ^ s| ≤
        (((I_rem.filter (fun x => nextParityBitsC c n s x = v)).card : ℝ) +
          (R : ℝ) / (2 : ℝ) ^ s) / (m : ℝ) := by
    intro v
    have hsplit_c : (I.filter (fun x => nextParityBitsC c n s x = v)).card =
        Q * 2 ^ n + (I_rem.filter (fun x => nextParityBitsC c n s x = v)).card := by
      rw [hpart.1, Finset.filter_union, Finset.card_union_of_disjoint
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hpart.2),
        hfull_count v]
    have hL_eq : (L : ℝ) = (2 : ℝ) ^ n * (2 : ℝ) ^ s := by
      dsimp only [L]; push_cast; rw [pow_add]
    have hm_real : (m : ℝ) = (Q : ℝ) * (2 : ℝ) ^ n * (2 : ℝ) ^ s + (R : ℝ) := by
      have : (m : ℝ) = (Q : ℝ) * (L : ℝ) + (R : ℝ) := by exact_mod_cast hm_eq.symm
      rw [this, hL_eq]; ring
    have heq : empiricalLaw I (nextParityBitsC c n s) v - 1 / (2 : ℝ) ^ s =
        (((I_rem.filter (fun x => nextParityBitsC c n s x = v)).card : ℝ) -
          (R : ℝ) / (2 : ℝ) ^ s) / (m : ℝ) := by
      unfold empiricalLaw
      rw [hsplit_c, hI_card]
      push_cast
      field_simp [hm_pos.ne', h2s_pos.ne']
      rw [hm_real]; ring
    rw [heq, abs_div, abs_of_pos hm_pos]
    refine div_le_div_of_nonneg_right ?_ hm_pos.le
    calc |((I_rem.filter _).card : ℝ) - (R : ℝ) / (2 : ℝ) ^ s|
        ≤ |((I_rem.filter _).card : ℝ)| + |(R : ℝ) / (2 : ℝ) ^ s| := abs_sub _ _
      _ = ((I_rem.filter _).card : ℝ) + (R : ℝ) / (2 : ℝ) ^ s := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hsum_r : ∑ v : Fin s → Bool,
      ((I_rem.filter (fun x => nextParityBitsC c n s x = v)).card : ℝ) = (R : ℝ) := by
    rw [← empirical_event_card_eq_sum I_rem (nextParityBitsC c n s) Finset.univ]
    have : I_rem.filter (fun x => nextParityBitsC c n s x ∈ Finset.univ) = I_rem := by ext x; simp
    rw [this, hIrem_card]
  have hsum_R : ∑ _v : Fin s → Bool, (R : ℝ) / (2 : ℝ) ^ s = (R : ℝ) := by
    simp [Fintype.card_bool, Fintype.card_fin]
    field_simp [h2s_pos.ne']
  unfold tvDistUnif
  calc (1 / 2 : ℝ) * ∑ v : Fin s → Bool,
        |empiricalLaw I (nextParityBitsC c n s) v - 1 / (2 : ℝ) ^ s|
      ≤ (1 / 2 : ℝ) * ∑ v : Fin s → Bool,
          (((I_rem.filter (fun x => nextParityBitsC c n s x = v)).card : ℝ) +
            (R : ℝ) / (2 : ℝ) ^ s) / (m : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => hterm v) (by norm_num)
    _ = (R : ℝ) / (m : ℝ) := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, hsum_r, hsum_R]; ring
    _ ≤ (2 : ℝ) ^ (n + s) / (m : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hR_lt.le) hm_pos.le

/-- Corollary: explicit length threshold guaranteeing strict super-Cramér contraction
`superCramerFactor s (2 ^ (n + s) / m) < 1` on any arbitrary-length shifted interval `[x0, x0 + m)`. -/
theorem superCramerFactor_lt_one_of_interval_len {s n m : ℕ} (hs : 1 ≤ s)
    (hm_gt : (2 : ℝ) ^ (n + s) / (1 - (2 : ℝ) ^ (-(cramerPowerSavingCeiling * (s : ℝ)))) < (m : ℝ)) :
    superCramerFactor s ((2 : ℝ) ^ (n + s) / (m : ℝ)) < 1 := by
  have hc_pos : 0 < cramerPowerSavingCeiling :=
    lt_of_lt_of_le (by norm_num) cramerPowerSavingCeiling_rational_bounds.1
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hden : 0 < 1 - (2 : ℝ) ^ (-(cramerPowerSavingCeiling * (s : ℝ))) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith))
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_trans (div_pos (by positivity) hden) hm_gt
  apply superCramerFactor_lt_one
  rw [div_lt_iff₀ hm_pos]
  rw [div_lt_iff₀ hden] at hm_gt
  linarith

/-! ## 4. Pure-Kernel `c = 1` (`3n + 1`) and `c = 5` (`3n + 5`) Non-Vacuity & Sharpness Witnesses -/

/-- Pure-kernel non-vacuity and sharpness witnesses for `c = 1` (`3n + 1`) and `c = 5` (`3n + 5`)
with zero `native_decide`. -/
theorem pt341_nonvacuity_and_sharpness_witnesses :
    tvDistUnif (empiricalLaw (wordFibreTranslateSet 1 2 1 2) (nextParityBitsC 1 2 2)) = 0 ∧
    tvDistUnif (empiricalLaw (wordFibreTranslateSet 5 2 1 2) (nextParityBitsC 5 2 2)) = 0 ∧
    ternaryPhaseC 1 2 1 (1 + 3 * 2 ^ 2) = ternaryPhaseC 1 2 1 1 ∧
    ternaryPhaseC 5 2 1 (1 + 3 * 2 ^ 2) = ternaryPhaseC 5 2 1 1 ∧
    (nextParityBitsC 1 0 3 4 ⟨2, by omega⟩ = (base4CarryDigit 4 % 2 == 1) ∧
      tvDistUnif (empiricalLaw (wordFibreTranslateSet 1 2 1 3) (bit2OverlapJointC 1 2)) = 1 / 2 ∧
      tvDistUnif (empiricalLaw (wordFibreTranslateSet 5 2 1 3) (bit2OverlapJointC 5 2)) = 1 / 2) ∧
    (0 < uCollatz518 10 ∧
      0 < (2 : ℝ) ^ (-(cramerPowerSavingCeiling * 2)) ∧
      (2 : ℝ) ^ (-(cramerPowerSavingCeiling * 2)) < 1) := by
  have hc1 : (1 : ℕ) % 2 = 1 := by decide
  have hc5 : (5 : ℕ) % 2 = 1 := by decide
  have hc_pos : 0 < cramerPowerSavingCeiling :=
    lt_of_lt_of_le (by norm_num) cramerPowerSavingCeiling_rational_bounds.1
  exact ⟨tvDistUnif_wordFibreTranslateSet_nextParityBitsC_eq_zero hc1 2 1 2,
    tvDistUnif_wordFibreTranslateSet_nextParityBitsC_eq_zero hc5 2 1 2,
    by decide, by decide,
    ⟨bit2_overlap_eq_base4Carry_mod_two 1 4 (by decide),
      bit2_overlap_joint_tv_eq_half hc1 2 1,
      bit2_overlap_joint_tv_eq_half hc5 2 1⟩,
    ⟨uCollatz518_pos 10 (by decide),
      Real.rpow_pos_of_pos (by norm_num) _,
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)⟩⟩

/-! ## 5. Principal Exported Bundle (`PT #341`) -/

/-- **Principal Declaration (`PT #341`)**: bundles all four unconditional pillars:
1. Exact `2 ^ s`-block Walsh-Fourier character factorisation & `TV = 0` on translate fibres.
2. Exact separated base-`4` carry independence (`bits {0}` vs `[2, 4)`), exact bit-`2` overlap
   `TV = 1 / 2` boundary (`DE-0688`), and `mod 3 ^ k` `x`-annihilation invariance.
3. Unconditional two-logarithm Wu `κ = 9` dyadic-vs-ternary carry ratio gap (`PT #333`).
4. `uCollatz518` sublinear honesty (`U(n) / n → 0`), unconditional multi-block aligned
   super-Cramér compression (discharging `PT #340`), shifted-interval TV-perturbation bound,
   and `c = 1, 5` pure-kernel witnesses.
Closure posture: `collatz_conjecture_closed = false`,
`unconditional_c_prime_gt_cramer_achieved = false`. -/
theorem pt341_odd_c_separated_carry_super_cramer_core :
    (∀ {c : ℕ}, c % 2 = 1 → ∀ n x s : ℕ,
      (∀ T : Finset (Fin s), T.Nonempty →
        walshCoeff (empiricalLaw (wordFibreTranslateSet c n x s) (nextParityBitsC c n s)) T = 0) ∧
      tvDistUnif (empiricalLaw (wordFibreTranslateSet c n x s) (nextParityBitsC c n s)) = 0) ∧
    (∀ {c : ℕ}, c % 2 = 1 → ∀ n x : ℕ,
      (∀ b : Fin 2, ∀ d : Fin 4,
        (((wordFibreTranslateSet c n x 4).filter
          (fun y => orbitC c n y % 2 = b.val ∧ orbitBase4CarryC c n y = d.val)).card : ℝ) /
          ((wordFibreTranslateSet c n x 4).card : ℝ) = (1 / 2 : ℝ) * (1 / 4 : ℝ)) ∧
      tvDistUnif (empiricalLaw (wordFibreTranslateSet c n x 3) (bit2OverlapJointC c n)) = 1 / 2 ∧
      (∀ q k : ℕ, k ≤ oddCountC c x n →
        ternaryPhaseC c n k (x + q * 2 ^ n) = ternaryPhaseC c n k x)) ∧
    (∃ c_gap' : ℝ, 0 < c_gap' ∧ ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      c_gap' * (k : ℝ) ^ (-(9 : ℝ)) ≤ |(3 : ℝ) ^ k / (2 : ℝ) ^ n - 1|) ∧
    (Tendsto (fun n : ℕ => uCollatz518 n / (n : ℝ)) atTop (nhds 0) ∧
      (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 →
        ∀ n J r s x0 : ℕ, 1 ≤ J → 1 ≤ r → 1 ≤ s → ∀ shift : ℕ → ℝ, 0 ≤ shift 1 →
        let S0 := fibreSaturatedSet c (n * J) (r * s) (multiChunkSurvivingC c n J x0 shift)
        let Sr := S0.filter (fun x => ∀ i : ℕ, i < r →
          (s : ℝ) / logTwoThree ≤ (oddCountC c (orbitC c (n * J + i * s) x) s : ℝ))
        (2 : ℝ) ^ (-(cramerPowerSavingCeiling * ((r * s : ℕ) : ℝ))) < 1 ∧
        (labelledImageCountOnC c (n * J + r * s) Sr : ℝ) ≤
          (2 : ℝ) ^ (-(cramerPowerSavingCeiling * ((r * s : ℕ) : ℝ))) * (S0.card : ℝ)) ∧
      (∀ {c : ℕ}, c % 2 = 1 → ∀ n s x0 m : ℕ, 0 < m →
        tvDistUnif (empiricalLaw (Finset.Ico x0 (x0 + m)) (nextParityBitsC c n s)) ≤
          (2 : ℝ) ^ (n + s) / (m : ℝ))) ∧
    (tvDistUnif (empiricalLaw (wordFibreTranslateSet 1 2 1 2) (nextParityBitsC 1 2 2)) = 0 ∧
      tvDistUnif (empiricalLaw (wordFibreTranslateSet 5 2 1 2) (nextParityBitsC 5 2 2)) = 0 ∧
      ternaryPhaseC 1 2 1 (1 + 3 * 2 ^ 2) = ternaryPhaseC 1 2 1 1 ∧
      ternaryPhaseC 5 2 1 (1 + 3 * 2 ^ 2) = ternaryPhaseC 5 2 1 1 ∧
      (nextParityBitsC 1 0 3 4 ⟨2, by omega⟩ = (base4CarryDigit 4 % 2 == 1) ∧
        tvDistUnif (empiricalLaw (wordFibreTranslateSet 1 2 1 3) (bit2OverlapJointC 1 2)) = 1 / 2 ∧
        tvDistUnif (empiricalLaw (wordFibreTranslateSet 5 2 1 3) (bit2OverlapJointC 5 2)) = 1 / 2) ∧
      (0 < uCollatz518 10 ∧
        0 < (2 : ℝ) ^ (-(cramerPowerSavingCeiling * 2)) ∧
        (2 : ℝ) ^ (-(cramerPowerSavingCeiling * 2)) < 1)) :=
  ⟨fun hc n x s =>
     ⟨fun _ hT => walshCoeff_wordFibreTranslateSet_nextParityBitsC_eq_zero hc n x s hT,
      tvDistUnif_wordFibreTranslateSet_nextParityBitsC_eq_zero hc n x s⟩,
   fun hc n x =>
     ⟨fun b d => parity_bit0_and_base4Carry_independent hc n x b d,
      bit2_overlap_joint_tv_eq_half hc n x,
      fun q k hk => ternaryPhaseC_word_translate_eq hc n x q k hk⟩,
   twoLog_dyadic_ternary_ratio_gap_kappa9,
   ⟨tendsto_uCollatz518_div_nat_zero,
    fun hc hc3 n J r s x0 hJ hr hs shift hs1 =>
      let res := unconditional_superCramer_multiblock_aligned hc hc3 n J r s x0 hJ hr hs shift hs1
      ⟨res.1, res.2.1⟩,
    fun hc n s x0 m hm => tvDistUnif_interval_nextParityBitsC_le hc n s x0 m hm⟩,
   pt341_nonvacuity_and_sharpness_witnesses⟩

end PostTaoBridge.OddCIntervalCompressionSuperCramerCore

-- <!-- APAF Bioinformatics | OddCIntervalCompressionSuperCramerCore.lean | Approved | 2027-01-01 -->
