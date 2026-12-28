/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import PostTaoBridge.OddCWienerHopfSpitzerMoments

/-!
# Universal `2`-Adic Chernoff Tail & Multi-Record Ladder Generating Functions (`PT #321` Base)

Foundational module for `OddCWienerHopfMultiLadderDescentCore` (`PT #321`):

1. **Shared cylinder helper** `val_fiber_card_real_eq` and **universal `2`-adic valuation-sum
   Chernoff tail** `cyl_valsum_gt_R_chernoff`:
   `P_cyl(S_K > R) ≤ 2^K * (3 / 4)^R` for all odd `p ≥ 3`, odd `c ≥ 1`, odd `x0, a`, and all
   `K, R : ℕ`, with finite-shell corollary `≤ (27 / 32)^K ≤ (18 / 19)^K ≤ (49 / 50)^K` under
   `3 * K ≤ M - 1`.
2. **Exact `r`-th strict ladder epochs** `rthDescStep`, `rthAscStep`, `rthDescTruncTau`, and
   `rthAscTruncTau` with exact equivalences against `descRecFrom`, `ascRecFrom`, and `firstDownStep`.
3. **`p = 3` exact `r`-fold descending super-unit generating function** (`S_K ≤ R`)
   `p3_cyl_desc_rth_superunit_gf` and rational certificate `C_3(sStarP 3) < 12 / 7` from
   `2^7 * 2^12 = 524288 < 531441 = 3^12` (gap `7153`).
4. **All odd `p ≥ 5` exact `r`-fold ascending super-unit generating function**
   `p_ge5_cyl_asc_rth_superunit_gf` (zero-overflow indicator form under `p^K ≤ lam * 2^R` and
   universal `S_K ≤ R` truncated form) plus rational certificate `50 / 49 < sStarP 5`.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCWienerHopfMultiLadderBase

open scoped BigOperators Classical
open Real
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCStopTimeShellAndStoppingDefs
open PostTaoBridge.OddCLundbergRuinBase
open PostTaoBridge.OddCTwoBarrierOvershootBase
open PostTaoBridge.OddCWienerHopfBase
open PostTaoBridge.OddCWienerHopfCramerSharpening
open PostTaoBridge.OddCWienerHopfP3Renewal
open PostTaoBridge.OddCWienerHopfSpitzerBase
open PostTaoBridge.OddCWienerHopfSpitzerMoments

/-! ## 1. Shared Cylinder Helpers & Universal `2`-Adic Valuation-Sum Chernoff Tail -/

/-- Exact real cardinality of a single-step `2`-adic valuation fibre inside `Finset.range (2^R)`. -/
lemma val_fiber_card_real_eq {p c R x0 a v : ℕ}
    (hp : p % 2 = 1) (hc : c % 2 = 1) (hx0 : x0 % 2 = 1) (ha : a % 2 = 1)
    (hv1 : 1 ≤ v) (hvR : v ≤ R) :
    (((Finset.range (2 ^ R)).filter
      (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card : ℝ) =
      (2 : ℝ) ^ R / (2 : ℝ) ^ v := by
  have hcard : ((Finset.range (2 ^ R)).filter
      (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card = 2 ^ (R - v) := by
    simpa [matchesValWord] using cylinder_word_card (p := p) (c := c) hp hc [v] R x0 a
      (by simp [hv1]) (by simp [hvR]) hx0 ha
  rw [hcard, eq_div_iff (by positivity)]
  exact_mod_cast (by rw [← pow_add, Nat.sub_add_cancel hvR] : 2 ^ (R - v) * 2 ^ v = 2 ^ R)

/-- Sum of `(2 / 3)^v` over `v ∈ [1, R]` equals `2 - 2 * (2 / 3)^R`. -/
lemma geom_two_thirds_sum_Icc (R : ℕ) :
    ∑ v ∈ Finset.Icc 1 R, ((2 : ℝ) / 3) ^ v = 2 - 2 * ((2 : ℝ) / 3) ^ R := by
  induction R with
  | zero => simp
  | succ R ih =>
      have hIcc : Finset.Icc 1 (R + 1) = insert (R + 1) (Finset.Icc 1 R) := by
        ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih, pow_succ]; ring

/-- Partition of a sum over `Finset.range (2^R)` into valuation fibres `v ∈ [1, R]` and
overflow `v ≥ R + 1`. -/
lemma cylinder_step_sum_split {p c R x0 a : ℕ}
    (hp : p % 2 = 1) (hc : c % 2 = 1) (hx0 : x0 % 2 = 1) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range (2 ^ R), f j =
      (∑ v ∈ Finset.Icc 1 R, ∑ j ∈ (Finset.range (2 ^ R)).filter
        (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v), f j) +
      ∑ j ∈ (Finset.range (2 ^ R)).filter
        (fun j => R + 1 ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c)), f j := by
  rw [← Finset.sum_biUnion (fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)),
    ← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 => by
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc] at h1 h2
      obtain ⟨_, _, _, e1⟩ := h1; omega)]
  congr 1; ext j
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun hj => ?_, by rintro (⟨_, _, hj, _⟩ | ⟨hj, _⟩) <;> exact hj⟩
  have hodd : (x0 + 2 * a * j) % 2 = 1 := by
    rw [Nat.add_mod, show 2 * a * j = 2 * (a * j) by ring, Nat.mul_mod_right, hx0]
  have hv1 := (syrOddStepP_spec hp hc hodd).1
  by_cases hle : padicValNat 2 (p * (x0 + 2 * a * j) + c) ≤ R
  · exact Or.inl ⟨_, ⟨hv1, hle⟩, hj, rfl⟩
  · exact Or.inr ⟨hj, by omega⟩

/-- Universal `2`-adic valuation-sum Chernoff tail on `Finset.range (2^R)`:
`P_cyl(S_K > R) ≤ 2^K * (3 / 4)^R` for all odd `p ≥ 3`, odd `c ≥ 1`, odd `x0, a`, all `K, R`. -/
theorem cyl_valsum_gt_R_chernoff {p c K R x0 a : ℕ}
    (hp : p % 2 = 1) (hp3 : 3 ≤ p) (hc : c % 2 = 1) (hx0 : x0 % 2 = 1) (ha : a % 2 = 1) :
    (((Finset.range (2 ^ R)).filter
      (fun j => R < syrValSumP p c (x0 + 2 * a * j) K)).card : ℝ) / (2 : ℝ) ^ R ≤
      (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ R := by
  have _ := hp3
  revert R x0 a
  induction K with
  | zero =>
      intro R x0 a _ _
      simp only [syrValSumP, Nat.not_lt_zero, Finset.filter_false, Finset.card_empty,
        Nat.cast_zero, zero_div, pow_zero, one_mul]
      positivity
  | succ K ih =>
      intro R x0 a hx0 ha
      obtain ⟨hfib, hov_le⟩ := two_adic_step_partition (p := p) (c := c) (x0 := x0) (a := a)
        (R := R) hp hc hx0 ha
      let f : ℕ → ℝ := fun j => if R < syrValSumP p c (x0 + 2 * a * j) (K + 1) then 1 else 0
      have hcard_eq : (((Finset.range (2 ^ R)).filter
          (fun j => R < syrValSumP p c (x0 + 2 * a * j) (K + 1))).card : ℝ) =
          ∑ j ∈ Finset.range (2 ^ R), f j := by
        dsimp [f]; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul, mul_one]
      have hfib_bd : ∀ v ∈ Finset.Icc 1 R,
          ∑ j ∈ (Finset.range (2 ^ R)).filter
            (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v), f j ≤
            (2 : ℝ) ^ K * (2 : ℝ) ^ R * (3 / 4 : ℝ) ^ R * ((2 : ℝ) / 3) ^ v := fun v hv => by
        obtain ⟨hv1, hvR⟩ := Finset.mem_Icc.mp hv
        obtain ⟨yv, hyv_odd, g, hg_map, hg_surj⟩ := hfib v hv
        have hsub : (Finset.range (2 ^ R)).filter
            (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v) =
            (Finset.range (2 ^ (R - v))).image g := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
          exact ⟨fun ⟨hj, hvj⟩ => let ⟨q, hq, hgq⟩ := hg_surj j hj hvj; ⟨q, hq, hgq⟩,
            by rintro ⟨q, hq, rfl⟩; exact ⟨(hg_map q hq).1, (hg_map q hq).2.1⟩⟩
        have hinj : Set.InjOn g (Finset.range (2 ^ (R - v)) : Set ℕ) :=
          Finset.injOn_of_card_image_eq (by
            rw [← hsub, show ((Finset.range (2 ^ R)).filter
              (fun j => padicValNat 2 (p * (x0 + 2 * a * j) + c) = v)).card = 2 ^ (R - v) by
                simpa [matchesValWord] using cylinder_word_card (p := p) (c := c) hp hc [v] R x0 a
                  (by simp [hv1]) (by simp [hvR]) hx0 ha]; simp)
        rw [hsub, Finset.sum_image hinj]
        have hrew : ∀ q ∈ Finset.range (2 ^ (R - v)),
            f (g q) = if R - v < syrValSumP p c (yv + 2 * (p * a) * q) K then 1 else 0 :=
          fun q hq => by
            have hm := hg_map q (Finset.mem_range.mp hq)
            dsimp [f]; simp only [syrValSumP, hm.2.1, hm.2.2]
            have hiff : R < v + syrValSumP p c (yv + 2 * (p * a) * q) K ↔
                R - v < syrValSumP p c (yv + 2 * (p * a) * q) K := by omega
            simp only [hiff]
        rw [Finset.sum_congr rfl hrew, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul, mul_one]
        have hih_q := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (R - v))).mp
          (ih (a := p * a) hyv_odd (by rw [Nat.mul_mod, hp, ha]) (R := R - v))
        have hpow_alg : (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ (R - v) * (2 : ℝ) ^ (R - v) =
            (2 : ℝ) ^ K * (2 : ℝ) ^ R * (3 / 4 : ℝ) ^ R * ((2 : ℝ) / 3) ^ v := by
          have h2R : (2 : ℝ) ^ R = (2 : ℝ) ^ (R - v) * (2 : ℝ) ^ v := by
            rw [← pow_add, Nat.sub_add_cancel hvR]
          have h34R : (3 / 4 : ℝ) ^ R = (3 / 4 : ℝ) ^ (R - v) * (3 / 4 : ℝ) ^ v := by
            rw [← pow_add, Nat.sub_add_cancel hvR]
          rw [h2R, h34R]
          have hcanc : (2 : ℝ) ^ v * (3 / 4 : ℝ) ^ v * ((2 : ℝ) / 3) ^ v = 1 := by
            rw [← mul_pow, ← mul_pow]; norm_num
          calc (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ (R - v) * (2 : ℝ) ^ (R - v)
              = (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ (R - v) * (2 : ℝ) ^ (R - v) * 1 := (mul_one _).symm
            _ = (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ (R - v) * (2 : ℝ) ^ (R - v) *
                  ((2 : ℝ) ^ v * (3 / 4 : ℝ) ^ v * ((2 : ℝ) / 3) ^ v) := by rw [hcanc]
            _ = _ := by ring
        linarith
      have hov_bd : ∑ j ∈ (Finset.range (2 ^ R)).filter
          (fun j => R + 1 ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c)), f j ≤
          (2 : ℝ) ^ K * (2 : ℝ) ^ R * (3 / 4 : ℝ) ^ R * ((2 : ℝ) / 3) ^ R := by
        have hle1 : ∑ j ∈ (Finset.range (2 ^ R)).filter
            (fun j => R + 1 ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c)), f j ≤ 1 := by
          calc _ ≤ ∑ _j ∈ (Finset.range (2 ^ R)).filter
                (fun j => R + 1 ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c)), (1 : ℝ) :=
                Finset.sum_le_sum fun j _ => by dsimp [f]; split_ifs <;> norm_num
            _ = (((Finset.range (2 ^ R)).filter
                (fun j => R + 1 ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c))).card : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ 1 := by exact_mod_cast hov_le
        have hprod1 : (2 : ℝ) ^ R * (3 / 4 : ℝ) ^ R * ((2 : ℝ) / 3) ^ R = 1 := by
          rw [← mul_pow, ← mul_pow]; norm_num
        have h2K : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
        calc _ ≤ 1 := hle1
          _ ≤ (2 : ℝ) ^ K * 1 := by linarith
          _ = (2 : ℝ) ^ K * ((2 : ℝ) ^ R * (3 / 4 : ℝ) ^ R * ((2 : ℝ) / 3) ^ R) := by rw [hprod1]
          _ = _ := by ring
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ R), hcard_eq,
        cylinder_step_sum_split hp hc hx0 f]
      have hsum1 := Finset.sum_le_sum hfib_bd
      rw [← Finset.mul_sum, geom_two_thirds_sum_Icc R] at hsum1
      have h23_nn : (0 : ℝ) ≤ ((2 : ℝ) / 3) ^ R := by positivity
      have hpre_nn : (0 : ℝ) ≤ (2 : ℝ) ^ K * (2 : ℝ) ^ R * (3 / 4 : ℝ) ^ R := by positivity
      have htot : (2 : ℝ) ^ K * (2 : ℝ) ^ R * (3 / 4 : ℝ) ^ R * (2 - 2 * ((2 : ℝ) / 3) ^ R) +
          (2 : ℝ) ^ K * (2 : ℝ) ^ R * (3 / 4 : ℝ) ^ R * ((2 : ℝ) / 3) ^ R ≤
          (2 : ℝ) ^ (K + 1) * (3 / 4 : ℝ) ^ R * (2 : ℝ) ^ R := by
        rw [pow_succ]; nlinarith
      linarith

/-- Finite-shell Chernoff corollary under `3 * K ≤ M - 1`. -/
lemma shell_valsum_gt_pred_chernoff_of_3K {p c M K : ℕ}
    (hp : p % 2 = 1) (hp3 : 3 ≤ p) (hc : c % 2 = 1) (hM : 1 ≤ M) (h3K : 3 * K ≤ M - 1) :
    (((dyadicOddShell M).filter (fun x => M - 1 < syrValSumP p c x K)).card : ℝ) /
      ((dyadicOddShell M).card : ℝ) ≤ (27 / 32 : ℝ) ^ K ∧
    (27 / 32 : ℝ) ^ K ≤ (18 / 19 : ℝ) ^ K ∧
    (18 / 19 : ℝ) ^ K ≤ (49 / 50 : ℝ) ^ K := by
  have h1 : (((dyadicOddShell M).filter (fun x => M - 1 < syrValSumP p c x K)).card : ℝ) /
      ((dyadicOddShell M).card : ℝ) ≤ (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ (M - 1) := by
    rw [oddShell_card_eq_range_filter hM, dyadicOddShell_card hM, Nat.cast_pow, Nat.cast_ofNat]
    have hch := cyl_valsum_gt_R_chernoff (p := p) (c := c) (K := K) (R := M - 1)
      (x0 := 2 ^ M + 1) (a := 1) hp hp3 hc
      (by have : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega); omega) (by decide)
    simpa only [one_mul] using hch
  have h34 : (3 / 4 : ℝ) ^ (M - 1) ≤ (3 / 4 : ℝ) ^ (3 * K) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h3K
  have h27 : (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ (3 * K) = (27 / 32 : ℝ) ^ K := by
    rw [pow_mul, ← mul_pow]; norm_num
  exact ⟨le_trans h1 (by nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ K by positivity]),
    pow_le_pow_left₀ (by norm_num) (by norm_num) K,
    pow_le_pow_left₀ (by norm_num) (by norm_num) K⟩

/-! ## 2. Exact `r`-th Strict Ladder Epochs & Equivalences -/

/-- Exact `r`-th strict descending ladder epoch in `{1, ..., K}` starting from `lam`
(`0` if fewer than `r` strict descending records occur). -/
noncomputable def rthDescStep (p c x r : ℕ) (lam : ℝ) : ℕ → ℕ
  | 0 => 0
  | K + 1 =>
      if r = 0 then 0
      else
        let v := padicValNat 2 (p * x + c)
        let lam' := lam * (2 : ℝ) ^ v / (p : ℝ)
        if 1 < lam' then
          if r = 1 then 1
          else
            let nxt := rthDescStep p c (syrOddStepP p c x) (r - 1) 1 K
            if nxt = 0 then 0 else nxt + 1
        else
          let nxt := rthDescStep p c (syrOddStepP p c x) r lam' K
          if nxt = 0 then 0 else nxt + 1

/-- Exact `r`-th strict ascending ladder epoch in `{1, ..., K}` starting from `lam`
(`0` if fewer than `r` strict ascending records occur). -/
noncomputable def rthAscStep (p c x r : ℕ) (lam : ℝ) : ℕ → ℕ
  | 0 => 0
  | K + 1 =>
      if r = 0 then 0
      else
        let v := padicValNat 2 (p * x + c)
        let lam' := lam * (2 : ℝ) ^ v / (p : ℝ)
        if lam' < 1 then
          if r = 1 then 1
          else
            let nxt := rthAscStep p c (syrOddStepP p c x) (r - 1) 1 K
            if nxt = 0 then 0 else nxt + 1
        else
          let nxt := rthAscStep p c (syrOddStepP p c x) r lam' K
          if nxt = 0 then 0 else nxt + 1

/-- Truncated `r`-th descending ladder epoch `tau_-^(r) ∧ K` (`0` for `r = 0`). -/
noncomputable def rthDescTruncTau (p c x r : ℕ) (lam : ℝ) (K : ℕ) : ℕ :=
  if r = 0 then 0 else let τ := rthDescStep p c x r lam K; if τ = 0 then K else τ

/-- Truncated `r`-th ascending ladder epoch `tau_+^(r) ∧ K` (`0` for `r = 0`). -/
noncomputable def rthAscTruncTau (p c x r : ℕ) (lam : ℝ) (K : ℕ) : ℕ :=
  if r = 0 then 0 else let τ := rthAscStep p c x r lam K; if τ = 0 then K else τ

lemma rthDescStep_le_steps (p c x r : ℕ) (lam : ℝ) (K : ℕ) :
    rthDescStep p c x r lam K ≤ K := by
  revert x r lam
  induction K with
  | zero => intro _ _ _; simp [rthDescStep]
  | succ K ih =>
      intro x r lam; simp only [rthDescStep]
      split_ifs
      · omega
      · omega
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (ih _ _ _)
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (ih _ _ _)

lemma rthAscStep_le_steps (p c x r : ℕ) (lam : ℝ) (K : ℕ) :
    rthAscStep p c x r lam K ≤ K := by
  revert x r lam
  induction K with
  | zero => intro _ _ _; simp [rthAscStep]
  | succ K ih =>
      intro x r lam; simp only [rthAscStep]
      split_ifs
      · omega
      · omega
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (ih _ _ _)
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (ih _ _ _)

lemma rthDescTruncTau_le_steps (p c x r : ℕ) (lam : ℝ) (K : ℕ) :
    rthDescTruncTau p c x r lam K ≤ K := by
  unfold rthDescTruncTau; dsimp only; split_ifs
  · exact Nat.zero_le K
  · exact le_rfl
  · exact rthDescStep_le_steps p c x r lam K

lemma rthDescTruncTau_gt_iff {p c x r : ℕ} {lam : ℝ} (hr : 1 ≤ r) :
    ∀ (K t : ℕ), t < K → (t < rthDescTruncTau p c x r lam K ↔ rthDescStep p c x r lam t = 0)
  | 0, _, ht => by omega
  | K + 1, 0, _ => by
      have hr0 : r ≠ 0 := by omega
      simp only [rthDescTruncTau, hr0, ↓reduceIte, rthDescStep, iff_true]
      split_ifs <;> omega
  | K + 1, t + 1, ht => by
      have hr0 : r ≠ 0 := by omega
      by_cases hrec : 1 < lam * (2 : ℝ) ^ padicValNat 2 (p * x + c) / (p : ℝ)
      · by_cases hr1 : r = 1
        · subst hr1
          simp [rthDescTruncTau, rthDescStep, hrec]
        · have ih := rthDescTruncTau_gt_iff (p := p) (c := c) (x := syrOddStepP p c x)
            (r := r - 1) (lam := 1) (by omega) K t (by omega)
          have hl : t + 1 < rthDescTruncTau p c x r lam (K + 1) ↔
              t < rthDescTruncTau p c (syrOddStepP p c x) (r - 1) 1 K := by
            simp only [rthDescTruncTau, hr0, show r - 1 ≠ 0 by omega, ↓reduceIte, rthDescStep,
              hrec, hr1]
            cases rthDescStep p c (syrOddStepP p c x) (r - 1) 1 K <;> simp
          have hrr : rthDescStep p c x r lam (t + 1) = 0 ↔
              rthDescStep p c (syrOddStepP p c x) (r - 1) 1 t = 0 := by
            simp only [rthDescStep, hr0, ↓reduceIte, hrec, hr1]
            cases rthDescStep p c (syrOddStepP p c x) (r - 1) 1 t <;> simp
          rw [hl, hrr, ih]
      · have ih := rthDescTruncTau_gt_iff (p := p) (c := c) (x := syrOddStepP p c x)
          (r := r) (lam := lam * (2 : ℝ) ^ padicValNat 2 (p * x + c) / (p : ℝ)) hr K t (by omega)
        have hl : t + 1 < rthDescTruncTau p c x r lam (K + 1) ↔
            t < rthDescTruncTau p c (syrOddStepP p c x) r
              (lam * (2 : ℝ) ^ padicValNat 2 (p * x + c) / (p : ℝ)) K := by
          simp only [rthDescTruncTau, hr0, ↓reduceIte, rthDescStep, hrec]
          cases rthDescStep p c (syrOddStepP p c x) r
            (lam * (2 : ℝ) ^ padicValNat 2 (p * x + c) / (p : ℝ)) K <;> simp
        have hrr : rthDescStep p c x r lam (t + 1) = 0 ↔
            rthDescStep p c (syrOddStepP p c x) r
              (lam * (2 : ℝ) ^ padicValNat 2 (p * x + c) / (p : ℝ)) t = 0 := by
          simp only [rthDescStep, hr0, ↓reduceIte, hrec]
          cases rthDescStep p c (syrOddStepP p c x) r
            (lam * (2 : ℝ) ^ padicValNat 2 (p * x + c) / (p : ℝ)) t <;> simp
        rw [hl, hrr, ih]

/-- Exact equivalence between `1 ≤ rthDescStep` and `r ≤ descRecFrom`. -/
theorem rthDescStep_pos_iff_le_descRecFrom {p c x r K : ℕ} {lam : ℝ}
    (hp : 1 ≤ p) (hr : 1 ≤ r) :
    1 ≤ rthDescStep p c x r lam K ↔ r ≤ descRecFrom p c x lam K := by
  have _ := hp
  revert x r lam
  induction K with
  | zero => intro x r lam hr; simp [rthDescStep, descRecFrom]; omega
  | succ K ih =>
      intro x r lam hr
      have hr0 : r ≠ 0 := by omega
      simp only [rthDescStep, descRecFrom, hr0, ↓reduceIte]
      by_cases hrec : 1 < lam * (2 : ℝ) ^ padicValNat 2 (p * x + c) / (p : ℝ)
      · simp only [hrec, ↓reduceIte]
        by_cases hr1 : r = 1
        · subst hr1; simp
        · simp only [hr1, ↓reduceIte]
          have h1 := ih (x := syrOddStepP p c x) (r := r - 1) (lam := 1) (by omega)
          cases hn : rthDescStep p c (syrOddStepP p c x) (r - 1) 1 K with
          | zero => simp only [hn, ↓reduceIte] at h1 ⊢; constructor <;> intro h <;> omega
          | succ n => simp only [hn, Nat.succ_ne_zero, ↓reduceIte] at h1 ⊢; constructor <;> intro h <;> omega
      · simp only [hrec, ↓reduceIte]
        have h1 := ih (x := syrOddStepP p c x) (r := r)
          (lam := lam * (2 : ℝ) ^ padicValNat 2 (p * x + c) / (p : ℝ)) hr
        cases hn : rthDescStep p c (syrOddStepP p c x) r
            (lam * (2 : ℝ) ^ padicValNat 2 (p * x + c) / (p : ℝ)) K with
        | zero => simp only [hn, ↓reduceIte] at h1 ⊢; exact h1
        | succ n => simp only [hn, Nat.succ_ne_zero, ↓reduceIte] at h1 ⊢; constructor <;> intro _ <;> omega

/-- Exact equivalence between `1 ≤ rthAscStep` and `r ≤ ascRecFrom`. -/
theorem rthAscStep_pos_iff_le_ascRecFrom {p c x r K : ℕ} {lam : ℝ}
    (hp : 1 ≤ p) (hr : 1 ≤ r) :
    1 ≤ rthAscStep p c x r lam K ↔ r ≤ ascRecFrom p c x lam K := by
  have _ := hp
  revert x r lam
  induction K with
  | zero => intro x r lam hr; simp [rthAscStep, ascRecFrom]; omega
  | succ K ih =>
      intro x r lam hr
      have hr0 : r ≠ 0 := by omega
      simp only [rthAscStep, ascRecFrom, hr0, ↓reduceIte]
      by_cases hrec : lam * (2 : ℝ) ^ padicValNat 2 (p * x + c) / (p : ℝ) < 1
      · simp only [hrec, ↓reduceIte]
        by_cases hr1 : r = 1
        · subst hr1; simp
        · simp only [hr1, ↓reduceIte]
          have h1 := ih (x := syrOddStepP p c x) (r := r - 1) (lam := 1) (by omega)
          cases hn : rthAscStep p c (syrOddStepP p c x) (r - 1) 1 K with
          | zero => simp only [hn, ↓reduceIte] at h1 ⊢; constructor <;> intro h <;> omega
          | succ n => simp only [hn, Nat.succ_ne_zero, ↓reduceIte] at h1 ⊢; constructor <;> intro h <;> omega
      · simp only [hrec, ↓reduceIte]
        have h1 := ih (x := syrOddStepP p c x) (r := r)
          (lam := lam * (2 : ℝ) ^ padicValNat 2 (p * x + c) / (p : ℝ)) hr
        cases hn : rthAscStep p c (syrOddStepP p c x) r
            (lam * (2 : ℝ) ^ padicValNat 2 (p * x + c) / (p : ℝ)) K with
        | zero => simp only [hn, ↓reduceIte] at h1 ⊢; exact h1
        | succ n => simp only [hn, Nat.succ_ne_zero, ↓reduceIte] at h1 ⊢; constructor <;> intro _ <;> omega

/-- Exact equality `rthDescStep p c x 1 1 K = firstDownStep p c x 1 K` for odd `p ≥ 3`. -/
lemma rthDescStep_one_one_eq_firstDownStep {p c : ℕ} (hp : p % 2 = 1) (hp3 : 3 ≤ p) :
    ∀ (K x : ℕ), rthDescStep p c x 1 1 K = firstDownStep p c x 1 K
  | 0, _ => rfl
  | K + 1, x => by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      set v := padicValNat 2 (p * x + c)
      have hgen : ∀ (n y : ℕ) (lam : ℝ), 0 < lam →
          (∀ t : ℕ, 1 ≤ t → lam * (2 : ℝ) ^ syrValSumP p c y t ≠ (p : ℝ) ^ t) →
          rthDescStep p c y 1 lam n = firstDownStep p c y (1 / lam) n := fun n => by
        induction n with
        | zero => intro _ _ _ _; rfl
        | succ n ih =>
            intro y lam hlam hne
            set vy := padicValNat 2 (p * y + c)
            set lam' := lam * (2 : ℝ) ^ vy / (p : ℝ)
            have hinv : (1 / lam) * (p : ℝ) / (2 : ℝ) ^ padicValNat 2 (p * y + c) =
                1 / (lam * (2 : ℝ) ^ padicValNat 2 (p * y + c) / (p : ℝ)) := by
              field_simp [hlam.ne', hp_pos.ne', (by positivity : (2 : ℝ) ^ padicValNat 2 (p * y + c) ≠ 0)]
            have hlam'_ne1 : lam * (2 : ℝ) ^ padicValNat 2 (p * y + c) / (p : ℝ) ≠ 1 := by
              intro heq; have h1 := hne 1 le_rfl
              simp only [syrValSumP, add_zero, pow_one] at h1
              exact h1 ((div_eq_one_iff_eq hp_pos.ne').mp heq)
            rw [rthDescStep, firstDownStep]; dsimp only
            simp only [one_ne_zero, ↓reduceIte, hinv]
            by_cases hgt : 1 < lam * (2 : ℝ) ^ padicValNat 2 (p * y + c) / (p : ℝ)
            · have hle : 1 / (lam * (2 : ℝ) ^ padicValNat 2 (p * y + c) / (p : ℝ)) ≤ 1 :=
                (div_le_one (by linarith)).mpr hgt.le
              simp only [hgt, hle, ↓reduceIte]
            · have hlt : lam * (2 : ℝ) ^ padicValNat 2 (p * y + c) / (p : ℝ) < 1 :=
                lt_of_le_of_ne (not_lt.mp hgt) hlam'_ne1
              have hnot_le : ¬ (1 / (lam * (2 : ℝ) ^ padicValNat 2 (p * y + c) / (p : ℝ)) ≤ 1) :=
                not_le.mpr ((one_lt_div (by positivity)).mpr hlt)
              have hne' : ∀ t : ℕ, 1 ≤ t →
                  (lam * (2 : ℝ) ^ padicValNat 2 (p * y + c) / (p : ℝ)) *
                    (2 : ℝ) ^ syrValSumP p c (syrOddStepP p c y) t ≠ (p : ℝ) ^ t := fun t ht heq => by
                apply hne (t + 1) (by omega)
                simp only [syrValSumP, pow_add, pow_succ']
                rw [div_mul_eq_mul_div, div_eq_iff hp_pos.ne'] at heq; linarith
              simp only [hgt, hnot_le, ↓reduceIte]
              exact congrArg (fun k => if k = 0 then 0 else k + 1)
                (ih (syrOddStepP p c y) _ (by positivity) hne')
      have hne0 : ∀ t : ℕ, 1 ≤ t → (1 : ℝ) * (2 : ℝ) ^ syrValSumP p c x t ≠ (p : ℝ) ^ t :=
        fun t ht heq => (odd_pow_ne_two_pow hp hp3 ht).1 (by
          rw [one_mul] at heq; exact_mod_cast heq.symm)
      simpa only [div_one] using hgen (K + 1) x 1 one_pos hne0

end PostTaoBridge.OddCWienerHopfMultiLadderBase

/- APAF Bioinformatics | OddCWienerHopfMultiLadderBase.lean | Approved | 2026-12-28 -/
