/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovFeketeSupermultBase
import CollatzAnalytic.SyracusePrimitive5AliasingAndCosetBase
import CollatzAnalytic.SyracuseMinEntropyTransitionBase
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# 5-Adic Syracuse Min-Entropy Critical Transition (`SB #757` Pillar 1)

Unconditional formalisation of the `p = 5` Syracuse min-entropy critical transition at
`α_crit^(5) = log_2(5 / 4)` (`z = 4 / 5`, `γ = 5`, `H_∞ = log 5`), mirroring
`SyracuseMinEntropyTransitionBase` (`p = 3`) while capturing the exact `p = 5` vs `p = 3` split:
1. Critical identities, `α_crit^(5) < α_crit^(3)`, and the rational subcritical band `(0, 1/4]`.
2. Subcritical strict contraction and single-defect exponential decay (reusing `syracuseWordWeight`).
3. Critical non-contraction (`= 1` on all-ones, `(4 / 5) * L` on single-defects).
4. True `j = 0` fixed point `r_k = -1/3 mod 5^k` (`≡ 3 mod 5`), exact `M = 1` value
   `156983531640625 / 94267920012849 > 1`, `j = 4` feeder linear growth, and supercritical blow-up.
5. Secondary `j = 1` fixed point `r = 5^(1+M) - 1` (not `j = 0`), quadratic growth window
   `(5 - √5)/10 < z < (5 + √5)/10`, and `p5_fekete_bddAbove`.

Credits `rStation collatz_489/491` (`cassian_mahler`) for the prose `5x + 1` lower exponent
`≥ s_*(5)`. Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`. Zero `sorry`, `native_decide`, `maxHeartbeats`, `MeasureTheory`.
-/

namespace CollatzAnalytic

open scoped BigOperators Classical
open Filter Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase

/-! ## Section 1: Core `p = 5` Definitions -/

/-- Critical exponent `α_crit^(5) = log_2(5 / 4) = log (5 / 4) / log 2`. -/
noncomputable def syracuseAlphaCrit5 : ℝ := Real.log (5 / 4) / Real.log 2

/-- Geometric step-count branching factor `γ_α = (1 - 2^(-α))⁻¹` for `p = 5`. -/
noncomputable def syracuseGamma5 (α : ℝ) : ℝ := (1 - (2 : ℝ) ^ (-α))⁻¹

/-- Canonical representative of `-1 / 3 mod 5^k` (`≡ 3 mod 5` for every `k ≥ 1`). -/
def syracuseNegThird5 (k : ℕ) : ℕ :=
  if k % 2 = 1 then (2 * 5 ^ k - 1) / 3 else (5 ^ k - 1) / 3

/-- Definitional bridge identifying `syracuseGamma5` with `syracuseGamma`. -/
lemma syracuseGamma5_eq (α : ℝ) : syracuseGamma5 α = syracuseGamma α := rfl

/-! ## Section 2: Critical-Point Identities and Subcritical / Supercritical Thresholds -/

/-- Exact identity `2^(-α_crit^(5)) = 4 / 5`. -/
theorem syracuseAlphaCrit5_two_rpow : (2 : ℝ) ^ (-syracuseAlphaCrit5) = 4 / 5 := by
  unfold syracuseAlphaCrit5
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [show Real.log 2 * -(Real.log (5 / 4) / Real.log 2) = -Real.log (5 / 4) by
    field_simp [hlog2_ne], Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 5 / 4)]
  norm_num

/-- Fundamental identities at `α_crit^(5) = log_2(5 / 4)`. -/
theorem critical_point_identities5 :
    0 < syracuseAlphaCrit5 ∧ syracuseAlphaCrit5 < 1 ∧
      (2 : ℝ) ^ (-syracuseAlphaCrit5) = 4 / 5 ∧
      syracuseGamma5 syracuseAlphaCrit5 = 5 ∧
      syracuseMinEntropy syracuseAlphaCrit5 = Real.log 5 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog54_pos : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num : (1 : ℝ) < 5 / 4)
  have hlog54_lt : Real.log (5 / 4) < Real.log 2 :=
    Real.log_lt_log (by norm_num : (0 : ℝ) < 5 / 4) (by norm_num : (5 / 4 : ℝ) < 2)
  have hpow := syracuseAlphaCrit5_two_rpow
  have hgamma : syracuseGamma5 syracuseAlphaCrit5 = 5 := by
    unfold syracuseGamma5; rw [hpow]; norm_num
  exact ⟨div_pos hlog54_pos hlog2_pos, (div_lt_one hlog2_pos).mpr hlog54_lt,
    hpow, hgamma, by unfold syracuseMinEntropy; rw [← syracuseGamma5_eq, hgamma]⟩

/-- Strict ordering `α_crit^(5) < α_crit^(3)` (`log_2(5 / 4) < log_2(3 / 2)`). -/
theorem syracuseAlphaCrit5_lt_syracuseAlphaCrit :
    syracuseAlphaCrit5 < syracuseAlphaCrit := by
  unfold syracuseAlphaCrit5 syracuseAlphaCrit
  exact div_lt_div_of_pos_right
    (Real.log_lt_log (by norm_num : (0 : ℝ) < 5 / 4) (by norm_num : (5 / 4 : ℝ) < 3 / 2))
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))

/-- Strict positivity of `syracuseGamma5 α` for `α > 0`. -/
lemma syracuseGamma5_pos {α : ℝ} (hα : 0 < α) : 0 < syracuseGamma5 α := syracuseGamma_pos hα

/-- Exact algebraic form `5 / γ_α = 5 * (1 - 2^(-α))`. -/
lemma five_div_syracuseGamma5 (α : ℝ) : 5 / syracuseGamma5 α = 5 * (1 - (2 : ℝ) ^ (-α)) := by
  unfold syracuseGamma5; rw [div_inv_eq_mul]

/-- Exact subcritical equivalence `4 / 5 < 2^(-α) ↔ α < α_crit^(5)`. -/
theorem two_rpow_neg_gt_four_fifths_iff {α : ℝ} :
    (4 / 5 : ℝ) < (2 : ℝ) ^ (-α) ↔ α < syracuseAlphaCrit5 := by
  rw [← syracuseAlphaCrit5_two_rpow, Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
  constructor <;> intro h <;> linarith

/-- Exact supercritical equivalence `2^(-α) < 4 / 5 ↔ α_crit^(5) < α`. -/
theorem two_rpow_neg_lt_four_fifths_iff {α : ℝ} :
    (2 : ℝ) ^ (-α) < 4 / 5 ↔ syracuseAlphaCrit5 < α := by
  rw [← syracuseAlphaCrit5_two_rpow, Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
  constructor <;> intro h <;> linarith

/-- Elementary bound `4 / 5 < 2^(-1/4)` (since `(4 / 5)^4 = 256 / 625 < 1 / 2`). -/
theorem two_rpow_neg_quarter_gt_four_fifths : (4 / 5 : ℝ) < (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hnn : 0 ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have h4 : ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  by_contra h; push Not at h
  have := pow_le_pow_left₀ hnn h 4; norm_num [h4] at this

/-- Every `α ∈ (0, 1 / 4]` lies strictly in the subcritical regime `α < α_crit^(5)`. -/
theorem subcritical_quarter_band5 (α : ℝ) (hα : 0 < α) (hle : α ≤ 1 / 4) :
    α < syracuseAlphaCrit5 ∧ 5 < syracuseGamma5 α := by
  have hmono : (2 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (2 : ℝ) ^ (-α) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
  have hgt : (4 / 5 : ℝ) < (2 : ℝ) ^ (-α) := lt_of_lt_of_le two_rpow_neg_quarter_gt_four_fifths hmono
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-α) := by linarith [(two_rpow_neg_bounds hα).2]
  exact ⟨two_rpow_neg_gt_four_fifths_iff.mp hgt, by
    unfold syracuseGamma5; rw [lt_inv_comm₀ (by norm_num : (0 : ℝ) < 5) hden_pos]; linarith⟩

/-! ## Section 3: Subcritical Strict Contraction and Single-Defect Exponential Decay -/

/-- Universal strict contraction across all word lengths `L ≥ 1` for `0 < α < α_crit^(5)`. -/
theorem subcritical_strict_contraction5 (α : ℝ) (hα : 0 < α) (hcrit : α < syracuseAlphaCrit5) :
    5 < syracuseGamma5 α ∧ Real.log 5 < syracuseMinEntropy α ∧
      ∀ L : ℕ, 1 ≤ L → ∀ a : Fin L → ℕ, (∀ i, 1 ≤ a i) →
        (5 : ℝ) ^ L * syracuseWordWeight α a ≤ (5 / syracuseGamma5 α) ^ L ∧
          (5 / syracuseGamma5 α) ^ L < 1 := by
  have hz_gt : (4 / 5 : ℝ) < (2 : ℝ) ^ (-α) := two_rpow_neg_gt_four_fifths_iff.mpr hcrit
  have hz_b := two_rpow_neg_bounds hα
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-α) := by linarith [hz_b.2]
  have hgamma : 5 < syracuseGamma5 α := by
    unfold syracuseGamma5; rw [lt_inv_comm₀ (by norm_num : (0 : ℝ) < 5) hden_pos]; linarith
  have hent : Real.log 5 < syracuseMinEntropy α := by
    unfold syracuseMinEntropy; rw [← syracuseGamma5_eq]
    exact Real.log_lt_log (by norm_num : (0 : ℝ) < 5) hgamma
  have hr_pos : 0 < 5 / syracuseGamma5 α := div_pos (by norm_num) (by linarith)
  have hr_lt : 5 / syracuseGamma5 α < 1 := (div_lt_one (by linarith)).mpr hgamma
  refine ⟨hgamma, hent, fun L hL a _ha => ⟨?_, pow_lt_one₀ hr_pos.le hr_lt (by omega)⟩⟩
  unfold syracuseWordWeight
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← mul_assoc, ← mul_pow, ← five_div_syracuseGamma5]
  have hprod_le : ∏ i : Fin L, ((2 : ℝ) ^ (-α)) ^ (a i - 1) ≤ 1 := by
    rw [Finset.prod_pow_eq_pow_sum]; exact pow_le_one₀ hz_b.1.le hz_b.2.le
  exact (mul_le_mul_of_nonneg_left hprod_le (pow_nonneg hr_pos.le L)).trans_eq (mul_one _)

/-- Exact closed form for the sum over all single-defect (`a_t = 2`, others `1`) words (`p = 5`). -/
theorem one_defect_word_sum_eq5 (α : ℝ) (L : ℕ) :
    ∑ t : Fin L, (5 : ℝ) ^ L * syracuseWordWeight α (fun i => if i = t then 2 else 1) =
      (L : ℝ) * (2 : ℝ) ^ (-α) * (5 / syracuseGamma5 α) ^ L := by
  have hterm : ∀ t : Fin L,
      (5 : ℝ) ^ L * syracuseWordWeight α (fun i => if i = t then 2 else 1) =
        (2 : ℝ) ^ (-α) * (5 / syracuseGamma5 α) ^ L := by
    intro t; unfold syracuseWordWeight
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i : Fin L => (1 - (2 : ℝ) ^ (-α)) * ((2 : ℝ) ^ (-α)) ^ ((if i = t then 2 else 1) - 1))
      (Finset.mem_univ t)]
    have hrest : ∏ i ∈ Finset.univ.erase t,
        (1 - (2 : ℝ) ^ (-α)) * ((2 : ℝ) ^ (-α)) ^ ((if i = t then 2 else 1) - 1) =
        (1 - (2 : ℝ) ^ (-α)) ^ (L - 1) := by
      rw [Finset.prod_congr rfl (g := fun _ => 1 - (2 : ℝ) ^ (-α)) fun i hi => by
            simp [Finset.ne_of_mem_erase hi],
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ t),
        Finset.card_univ, Fintype.card_fin]
    have hpowL : (1 - (2 : ℝ) ^ (-α)) * (1 - (2 : ℝ) ^ (-α)) ^ (L - 1) =
        (1 - (2 : ℝ) ^ (-α)) ^ L := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.succ_le_of_lt (Fin.pos t))]
    rw [hrest, five_div_syracuseGamma5]; simp only [↓reduceIte, Nat.reduceSub, pow_one]
    rw [show (5 : ℝ) ^ L * ((1 - (2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (-α) *
        (1 - (2 : ℝ) ^ (-α)) ^ (L - 1)) =
      (2 : ℝ) ^ (-α) * ((5 : ℝ) ^ L * ((1 - (2 : ℝ) ^ (-α)) *
        (1 - (2 : ℝ) ^ (-α)) ^ (L - 1))) by ring, hpowL, mul_pow]
  rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; ring

/-- Subcritical exponential decay of the single-defect word sum to `0` as `L → ∞` (`p = 5`). -/
theorem subcritical_one_defect_tendsto_zero5 (α : ℝ) (hα : 0 < α) (hcrit : α < syracuseAlphaCrit5) :
    Tendsto
      (fun L : ℕ =>
        ∑ t : Fin L, (5 : ℝ) ^ L * syracuseWordWeight α (fun i => if i = t then 2 else 1))
      atTop (nhds 0) := by
  have hsc := subcritical_strict_contraction5 α hα hcrit
  have hr_pos : 0 < 5 / syracuseGamma5 α := div_pos (by norm_num) (by linarith [hsc.1])
  have hr_lt : 5 / syracuseGamma5 α < 1 := (div_lt_one (by linarith [hsc.1])).mpr hsc.1
  rw [show (fun L : ℕ =>
      ∑ t : Fin L, (5 : ℝ) ^ L * syracuseWordWeight α (fun i => if i = t then 2 else 1)) =
      fun L : ℕ => (2 : ℝ) ^ (-α) * ((L : ℝ) ^ 1 * (5 / syracuseGamma5 α) ^ L) by
    ext L; rw [one_defect_word_sum_eq5, pow_one]; ring]
  simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 1 hr_pos.le hr_lt).const_mul
    ((2 : ℝ) ^ (-α))

/-! ## Section 4: Critical Non-Contraction, `-1/3` Fixed Point, and Supercritical Blow-Up -/

/-- At `α = α_crit^(5)`, every all-one word has scaled weight identically `1`. -/
theorem critical_all_one_word_eq_one5 (L : ℕ) :
    (5 : ℝ) ^ L * syracuseWordWeight syracuseAlphaCrit5 (L := L) (fun _ => 1) = 1 := by
  unfold syracuseWordWeight
  simp only [Nat.sub_self, pow_zero, mul_one, syracuseAlphaCrit5_two_rpow,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← mul_pow]; norm_num

/-- At `α = α_crit^(5)`, the sum over all single-defect words grows linearly as `(4 / 5) * L`. -/
theorem critical_one_defect_word_sum_eq5 (L : ℕ) :
    ∑ t : Fin L,
        (5 : ℝ) ^ L * syracuseWordWeight syracuseAlphaCrit5 (fun i => if i = t then 2 else 1) =
      (4 / 5 : ℝ) * (L : ℝ) := by
  have hci := critical_point_identities5
  rw [one_defect_word_sum_eq5, hci.2.2.1, hci.2.2.2.1]; norm_num; ring

private lemma kirchhoffLamP_five_eq {α : ℝ} (hα : 0 < α) :
    ((5 : ℝ) / 2) ^ α / kirchhoffLamP 5 α = 5 * (1 - (2 : ℝ) ^ (-α)) := by
  have h2p : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
  have h5p : (0 : ℝ) < (5 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
  have h2gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα
  unfold kirchhoffLamP
  rw [show ((5 : ℕ) : ℝ) = (5 : ℝ) by norm_num, Real.div_rpow (by norm_num) (by norm_num),
    Real.rpow_sub (by norm_num : (0 : ℝ) < 5), Real.rpow_one, Real.rpow_neg (by norm_num) α]
  field_simp [h2p.ne', h5p.ne', (by linarith : (2 : ℝ) ^ α - 1 ≠ 0)]

private lemma three_mul_syracuseNegThird5_add_one (k : ℕ) :
    3 * syracuseNegThird5 k + 1 = if k % 2 = 1 then 2 * 5 ^ k else 5 ^ k := by
  have hmod : 5 ^ k % 3 = if k % 2 = 1 then 2 else 1 := by
    induction k with
    | zero => decide
    | succ k ih =>
        rw [pow_succ, Nat.mul_mod, ih]
        by_cases hk : k % 2 = 1
        · simp [hk, show (k + 1) % 2 = 0 by omega]
        · simp [hk, show (k + 1) % 2 = 1 by omega]
  have hpos : 1 ≤ 5 ^ k := Nat.one_le_pow _ _ (by decide)
  unfold syracuseNegThird5
  by_cases hk : k % 2 = 1 <;> simp only [hk, ↓reduceIte] at hmod ⊢ <;> omega

/-- Exact congruence `syracuseNegThird5 k ≡ 3 (mod 5)` for every `k ≥ 1`. -/
lemma syracuseNegThird5_mod_five (k : ℕ) (hk : 1 ≤ k) : syracuseNegThird5 k % 5 = 3 := by
  have h := three_mul_syracuseNegThird5_add_one k
  have h5d : 5 ∣ 5 ^ k := dvd_pow_self 5 (by omega)
  have hmod5 : (3 * syracuseNegThird5 k + 1) % 5 = 0 := by rw [h]; split_ifs <;> omega
  omega

/-- Membership `syracuseNegThird5 k ∈ coprimeModP 5 k` for every `k ≥ 1`. -/
lemma syracuseNegThird5_mem_coprimeModP (k : ℕ) (hk : 1 ≤ k) :
    syracuseNegThird5 k ∈ coprimeModP 5 k := by
  have h3 := three_mul_syracuseNegThird5_add_one k
  have hpos : 1 ≤ 5 ^ k := Nat.one_le_pow _ _ (by decide)
  have hlt : syracuseNegThird5 k < 5 ^ k := by split_ifs at h3 <;> omega
  exact coprimeModP_mem_iff.mpr ⟨hlt, by have := syracuseNegThird5_mod_five k hk; omega⟩

private lemma oddChildModP_five_eq_of_two_mul {M r s : ℕ} (hs : s < 5 ^ (2 + M))
    (hdiv : ((5 ^ (2 + M) : ℕ) : ℤ) ∣ 2 * (s : ℤ) - (5 * (r : ℤ) + 1)) :
    oddChildModP 5 1 (2 + M) r = s := by
  set P : ℤ := ((5 ^ (2 + M) : ℕ) : ℤ) with hP_def
  set inv2 : ℤ := (((5 ^ (2 + M) + 1) / 2 : ℕ) : ℤ) with hinv_def
  have h2invZ : 2 * inv2 = P + 1 := by
    rw [hP_def, hinv_def]; exact_mod_cast two_mul_inv2_pow_p (p := 5) (k := 2 + M) (by decide)
  rcases hdiv with ⟨q, hq⟩
  have hZ : (((5 : ℕ) : ℤ) * (r : ℤ) + 1) * inv2 ≡ (s : ℤ) [ZMOD P] := by
    rw [show ((5 : ℕ) : ℤ) = 5 by norm_num, Int.modEq_iff_dvd]
    exact ⟨q * inv2 - (s : ℤ), by linear_combination -(s : ℤ) * h2invZ + inv2 * hq⟩
  have hcast := oddChildModP_cast_eq (p := 5) (k := 2 + M) 1 (by decide) r
  have hmod : (oddChildModP 5 1 (2 + M) r : ℤ) = (s : ℤ) := by
    rw [hcast, show ((((5 : ℕ) : ℤ) * (r : ℤ) + 1) * inv2) % P = (s : ℤ) % P from hZ,
      Int.emod_eq_of_lt (by positivity) (by rw [hP_def]; exact_mod_cast hs)]
  exact_mod_cast hmod

/-- Exact `j = 0` fixed-point transition for `r_k = -1 / 3 mod 5^k`. -/
lemma oddChildModP_five_neg_third (M : ℕ) :
    oddChildModP 5 1 (2 + M) (syracuseNegThird5 (1 + M)) = syracuseNegThird5 (2 + M) := by
  have hlt := (coprimeModP_mem_iff.mp (syracuseNegThird5_mem_coprimeModP (2 + M) (by omega))).1
  have h1 := three_mul_syracuseNegThird5_add_one (1 + M)
  have h2 := three_mul_syracuseNegThird5_add_one (2 + M)
  have h5pZ : (5 : ℤ) * ((5 ^ (1 + M) : ℕ) : ℤ) = ((5 ^ (2 + M) : ℕ) : ℤ) := by
    exact_mod_cast (by rw [show 2 + M = (1 + M) + 1 by omega, pow_succ'] :
      5 * 5 ^ (1 + M) = 5 ^ (2 + M))
  refine oddChildModP_five_eq_of_two_mul hlt ?_
  by_cases hodd : (1 + M) % 2 = 1
  · have heven : (2 + M) % 2 ≠ 1 := by omega
    simp only [hodd, heven, ↓reduceIte] at h1 h2
    have h1Z : (3 : ℤ) * (syracuseNegThird5 (1 + M) : ℤ) + 1 = 2 * ((5 ^ (1 + M) : ℕ) : ℤ) := by exact_mod_cast h1
    have h2Z : (3 : ℤ) * (syracuseNegThird5 (2 + M) : ℤ) + 1 = ((5 ^ (2 + M) : ℕ) : ℤ) := by exact_mod_cast h2
    exact ⟨0, by linarith⟩
  · have hodd2 : (2 + M) % 2 = 1 := by omega
    simp only [hodd, hodd2, ↓reduceIte] at h1 h2
    have h1Z : (3 : ℤ) * (syracuseNegThird5 (1 + M) : ℤ) + 1 = ((5 ^ (1 + M) : ℕ) : ℤ) := by exact_mod_cast h1
    have h2Z : (3 : ℤ) * (syracuseNegThird5 (2 + M) : ℤ) + 1 = 2 * ((5 ^ (2 + M) : ℕ) : ℤ) := by exact_mod_cast h2
    exact ⟨1, by linarith⟩

/-- Exact `j = 4` feeder transition: `r_0 = syracuseNegThird5 (1 + M) - 2 ≡ 1 (mod 5)` feeds
`mul2PowP 5 (2 + M) 4 (syracuseNegThird5 (2 + M))` for every `M : ℕ`. -/
lemma oddChildModP_five_neg_third_feeder (M : ℕ) :
    syracuseNegThird5 (1 + M) - 2 ∈ coprimeModP 5 (1 + M) ∧
    oddChildModP 5 1 (2 + M) (syracuseNegThird5 (1 + M) - 2) =
      mul2PowP 5 (2 + M) 4 (syracuseNegThird5 (2 + M)) := by
  have hmem1 := coprimeModP_mem_iff.mp (syracuseNegThird5_mem_coprimeModP (1 + M) (by omega))
  have hm1 := syracuseNegThird5_mod_five (1 + M) (by omega)
  refine ⟨coprimeModP_mem_iff.mpr ⟨by omega, by omega⟩, ?_⟩
  have h1 := three_mul_syracuseNegThird5_add_one (1 + M)
  have h2 := three_mul_syracuseNegThird5_add_one (2 + M)
  have h5pZ : (5 : ℤ) * ((5 ^ (1 + M) : ℕ) : ℤ) = ((5 ^ (2 + M) : ℕ) : ℤ) := by
    exact_mod_cast (by rw [show 2 + M = (1 + M) + 1 by omega, pow_succ'] :
      5 * 5 ^ (1 + M) = 5 ^ (2 + M))
  have h1Z : (3 : ℤ) * (syracuseNegThird5 (1 + M) : ℤ) + 1 =
      if (1 + M) % 2 = 1 then 2 * ((5 ^ (1 + M) : ℕ) : ℤ) else ((5 ^ (1 + M) : ℕ) : ℤ) := by
    split_ifs at h1 ⊢ <;> exact_mod_cast h1
  have h2Z : (3 : ℤ) * (syracuseNegThird5 (2 + M) : ℤ) + 1 =
      if (2 + M) % 2 = 1 then 2 * ((5 ^ (2 + M) : ℕ) : ℤ) else ((5 ^ (2 + M) : ℕ) : ℤ) := by
    split_ifs at h2 ⊢ <;> exact_mod_cast h2
  have hmZ : (mul2PowP 5 (2 + M) 4 (syracuseNegThird5 (2 + M)) : ℤ) =
      (16 * (syracuseNegThird5 (2 + M) : ℤ)) % ((5 ^ (2 + M) : ℕ) : ℤ) := by
    unfold mul2PowP; norm_cast
  have hsub_m : ((5 ^ (2 + M) : ℕ) : ℤ) ∣
      (mul2PowP 5 (2 + M) 4 (syracuseNegThird5 (2 + M)) : ℤ) -
        16 * (syracuseNegThird5 (2 + M) : ℤ) := by
    rw [hmZ]; refine ⟨-(16 * (syracuseNegThird5 (2 + M) : ℤ) / ((5 ^ (2 + M) : ℕ) : ℤ)), ?_⟩
    linarith [Int.emod_add_mul_ediv (16 * (syracuseNegThird5 (2 + M) : ℤ)) ((5 ^ (2 + M) : ℕ) : ℤ)]
  rcases hsub_m with ⟨t, ht⟩
  have hsub_r : ((syracuseNegThird5 (1 + M) - 2 : ℕ) : ℤ) = (syracuseNegThird5 (1 + M) : ℤ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ syracuseNegThird5 (1 + M))]; norm_num
  refine oddChildModP_five_eq_of_two_mul (Nat.mod_lt _ (pow_pos (by decide) _)) ?_
  by_cases hodd : (1 + M) % 2 = 1
  · have heven : (2 + M) % 2 ≠ 1 := by omega
    simp only [hodd, heven, ↓reduceIte] at h1Z h2Z
    exact ⟨2 * t + 10, by rw [hsub_r]; linarith⟩
  · have hodd2 : (2 + M) % 2 = 1 := by omega
    simp only [hodd, hodd2, ↓reduceIte] at h1Z h2Z
    exact ⟨2 * t + 21, by rw [hsub_r]; linarith⟩

private lemma mul2PowP_five_zero (k r : ℕ) (hr : r < 5 ^ k) : mul2PowP 5 k 0 r = r := by
  unfold mul2PowP; simp [Nat.mod_eq_of_lt hr]

private lemma dualCP_term_le5 {p k : ℕ} {c : ℤ} {lam : ℕ → ℝ} {r₀ s : ℕ}
    (hlam : ∀ u ∈ coprimeModP p (k - 1), 0 ≤ lam u)
    (hr₀ : r₀ ∈ coprimeModP p (k - 1)) (heq : oddChildModP p c k r₀ = s) :
    lam r₀ ≤ dualCP p c k lam s := by
  unfold dualCP
  simpa [heq] using Finset.single_le_sum
    (f := fun u => if oddChildModP p c k u = s then lam u else 0)
    (fun u hu => by split_ifs; exact hlam u hu; rfl) hr₀

private lemma klLiftIter_five_nonneg {α : ℝ} (hα : 0 < α) (M : ℕ) :
    ∀ u ∈ coprimeModP 5 (1 + M), 0 ≤ klLiftIter 5 1 α 1 (fun _ => 1) M u :=
  fun u hu => klLiftIter_nonneg_on (by decide : Nat.Prime 5) hα (k₀ := 1) (f := fun _ => 1)
    (fun _ _ => by norm_num) M u hu

private lemma totient_five_pow_eq (M : ℕ) : Nat.totient (5 ^ (2 + M)) = 4 * 5 ^ (1 + M) := by
  rw [Nat.totient_prime_pow (by decide : Nat.Prime 5) (by omega : 0 < 2 + M),
    show 2 + M - 1 = 1 + M by omega]; ring

private lemma rpow_neg_nat_mul5 (n : ℕ) (α : ℝ) :
    (2 : ℝ) ^ (-((n : ℕ) : ℝ) * α) = ((2 : ℝ) ^ (-α)) ^ n := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1; ring

private lemma klCycleSum_single_step_lb5 {α : ℝ} (hα : 0 < α) (M j r₀ r : ℕ)
    (hD : j < Nat.totient (5 ^ (2 + M))) (hr₀ : r₀ ∈ coprimeModP 5 (1 + M))
    (heq : oddChildModP 5 1 (2 + M) r₀ = mul2PowP 5 (2 + M) j r) :
    (5 * ((2 : ℝ) ^ (-α)) ^ j * (1 - (2 : ℝ) ^ (-α)) /
        (1 - ((2 : ℝ) ^ (-α)) ^ (4 * 5 ^ (M + 1)))) *
        normalizedSyracuseDensity 5 1 α M r₀ ≤
      normalizedSyracuseDensity 5 1 α (M + 1) r := by
  have hz_b := two_rpow_neg_bounds hα
  have hlam_pos := kirchhoffLamP_pos (by decide : Nat.Prime 5) hα
  have htot : Nat.totient (5 ^ (2 + M)) = 4 * 5 ^ (M + 1) := by
    rw [totient_five_pow_eq, show 1 + M = M + 1 by omega]
  have hden_pos : 0 < 1 - ((2 : ℝ) ^ (-α)) ^ (4 * 5 ^ (M + 1)) := by
    linarith [pow_lt_one₀ hz_b.1.le hz_b.2 (by positivity : 4 * 5 ^ (M + 1) ≠ 0)]
  have hterm :
      ((2 : ℝ) ^ (-α)) ^ j * ((5 : ℝ) / 2) ^ α * klLiftIter 5 1 α 1 (fun _ => 1) M r₀ ≤
        ∑ i ∈ Finset.range (4 * 5 ^ (M + 1)),
          (2 : ℝ) ^ (-((i : ℕ) : ℝ) * α) * ((5 : ℝ) / 2) ^ α *
            dualCP 5 1 (2 + M) (klLiftIter 5 1 α 1 (fun _ => 1) M) (mul2PowP 5 (2 + M) i r) := by
    rw [← htot]
    have hle := Finset.single_le_sum
      (s := Finset.range (Nat.totient (5 ^ (2 + M))))
      (f := fun i => (2 : ℝ) ^ (-((i : ℕ) : ℝ) * α) * ((5 : ℝ) / 2) ^ α *
        dualCP 5 1 (2 + M) (klLiftIter 5 1 α 1 (fun _ => 1) M) (mul2PowP 5 (2 + M) i r))
      (fun i _ => mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_nonneg (by norm_num) _))
        (dualCP_nonneg (by rw [show 2 + M - 1 = 1 + M by omega]; exact klLiftIter_five_nonneg hα M) _))
      (Finset.mem_range.mpr hD)
    have hdual := dualCP_term_le5
      (by rw [show 2 + M - 1 = 1 + M by omega]; exact klLiftIter_five_nonneg hα M)
      (by rw [show 2 + M - 1 = 1 + M by omega]; exact hr₀) heq
    rw [rpow_neg_nat_mul5 j α] at hle
    exact (mul_le_mul_of_nonneg_left hdual
      (mul_nonneg (pow_nonneg hz_b.1.le j) (Real.rpow_nonneg (by norm_num) _))).trans hle
  unfold normalizedSyracuseDensity
  change _ ≤ klCycleSum 5 1 (1 + M + 1) α (klLiftIter 5 1 α 1 (fun _ => 1) M) r /
      (kirchhoffLamP 5 α) ^ (M + 1)
  rw [show 1 + M + 1 = 2 + M by omega]; unfold klCycleSum; dsimp only
  rw [show ((5 : ℕ) : ℝ) = (5 : ℝ) by norm_num, htot, rpow_neg_nat_mul5]
  have hstep := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hterm (div_nonneg (inv_nonneg.mpr hden_pos.le) hlam_pos.le))
    (pow_nonneg hlam_pos.le M)
  have hgoal_eq :
      (1 - ((2 : ℝ) ^ (-α)) ^ (4 * 5 ^ (M + 1)))⁻¹ *
        (∑ i ∈ Finset.range (4 * 5 ^ (M + 1)),
          (2 : ℝ) ^ (-((i : ℕ) : ℝ) * α) * ((5 : ℝ) / 2) ^ α *
            dualCP 5 1 (2 + M) (klLiftIter 5 1 α 1 (fun _ => 1) M) (mul2PowP 5 (2 + M) i r)) /
        (kirchhoffLamP 5 α) ^ (M + 1) =
      (1 - ((2 : ℝ) ^ (-α)) ^ (4 * 5 ^ (M + 1)))⁻¹ / kirchhoffLamP 5 α *
        (∑ i ∈ Finset.range (4 * 5 ^ (M + 1)),
          (2 : ℝ) ^ (-((i : ℕ) : ℝ) * α) * ((5 : ℝ) / 2) ^ α *
            dualCP 5 1 (2 + M) (klLiftIter 5 1 α 1 (fun _ => 1) M) (mul2PowP 5 (2 + M) i r)) /
        (kirchhoffLamP 5 α) ^ M := by
    rw [pow_succ (kirchhoffLamP 5 α) M, mul_comm ((kirchhoffLamP 5 α) ^ M) (kirchhoffLamP 5 α),
      ← div_div, mul_div_right_comm]
  rw [hgoal_eq]
  have hlhs_eq :
      (1 - ((2 : ℝ) ^ (-α)) ^ (4 * 5 ^ (M + 1)))⁻¹ / kirchhoffLamP 5 α *
        (((2 : ℝ) ^ (-α)) ^ j * ((5 : ℝ) / 2) ^ α * klLiftIter 5 1 α 1 (fun _ => 1) M r₀) /
          (kirchhoffLamP 5 α) ^ M =
      (5 * ((2 : ℝ) ^ (-α)) ^ j * (1 - (2 : ℝ) ^ (-α)) /
        (1 - ((2 : ℝ) ^ (-α)) ^ (4 * 5 ^ (M + 1)))) *
        (klLiftIter 5 1 α 1 (fun _ => 1) M r₀ / (kirchhoffLamP 5 α) ^ M) := by
    rw [show 5 * ((2 : ℝ) ^ (-α)) ^ j * (1 - (2 : ℝ) ^ (-α)) =
      ((2 : ℝ) ^ (-α)) ^ j * (5 * (1 - (2 : ℝ) ^ (-α))) by ring, ← kirchhoffLamP_five_eq hα]
    field_simp [hlam_pos.ne', hden_pos.ne']
  rwa [hlhs_eq] at hstep

/-- Exact one-step `j = 0` recurrence for `normalizedSyracuseDensity 5 1 α M (syracuseNegThird5 (1 + M))`. -/
theorem syracuse_neg_one_third_recurrence5 (α : ℝ) (hα : 0 < α) (M : ℕ) :
    (5 * (1 - (2 : ℝ) ^ (-α)) / (1 - ((2 : ℝ) ^ (-α)) ^ (4 * 5 ^ (M + 1)))) *
        normalizedSyracuseDensity 5 1 α M (syracuseNegThird5 (1 + M)) ≤
      normalizedSyracuseDensity 5 1 α (M + 1) (syracuseNegThird5 (2 + M)) := by
  have hlt := (coprimeModP_mem_iff.mp (syracuseNegThird5_mem_coprimeModP (2 + M) (by omega))).1
  simpa using klCycleSum_single_step_lb5 hα M 0 (syracuseNegThird5 (1 + M)) (syracuseNegThird5 (2 + M))
    (by rw [totient_five_pow_eq]; positivity)
    (syracuseNegThird5_mem_coprimeModP (1 + M) (by omega))
    (by rw [oddChildModP_five_neg_third, mul2PowP_five_zero _ _ hlt])

private lemma critical_h1_eight5_eq :
    normalizedSyracuseDensity 5 1 syracuseAlphaCrit5 1 8 = 156983531640625 / 94267920012849 := by
  have hci := critical_point_identities5
  have hz : (2 : ℝ) ^ (-syracuseAlphaCrit5) = 4 / 5 := hci.2.2.1
  have hratio : ((5 : ℝ) / 2) ^ syracuseAlphaCrit5 / kirchhoffLamP 5 syracuseAlphaCrit5 = 1 := by
    rw [kirchhoffLamP_five_eq hci.1, hz]; norm_num
  have hd : ∀ j ∈ Finset.range 20,
      dualCP 5 1 2 (fun _ => 1) (mul2PowP 5 2 j 8) =
        if j = 0 ∨ j = 4 ∨ j = 8 ∨ j = 12 then (1 : ℝ) else 0 := by
    intro j hj; unfold dualCP
    rw [show 2 - 1 = 1 by decide, show coprimeModP 5 1 = {1, 2, 3, 4} by decide]
    simp only [Finset.mem_range] at hj
    interval_cases j <;> (simp [oddChildModP, mul2PowP]; first | done | decide)
  unfold normalizedSyracuseDensity
  change klCycleSum 5 1 2 syracuseAlphaCrit5 (fun _ => 1) 8 /
      (kirchhoffLamP 5 syracuseAlphaCrit5) ^ 1 = _
  unfold klCycleSum; dsimp only
  rw [pow_one, show ((5 : ℕ) : ℝ) = (5 : ℝ) by norm_num, show Nat.totient (5 ^ 2) = 20 by decide]
  have hsum :
      ∑ j ∈ Finset.range 20,
          (2 : ℝ) ^ (-((j : ℕ) : ℝ) * syracuseAlphaCrit5) * ((5 : ℝ) / 2) ^ syracuseAlphaCrit5 *
            dualCP 5 1 2 (fun _ => 1) (mul2PowP 5 2 j 8) =
        ((5 : ℝ) / 2) ^ syracuseAlphaCrit5 * (1 + (4 / 5 : ℝ) ^ 4 + (4 / 5 : ℝ) ^ 8 + (4 / 5 : ℝ) ^ 12) := by
    rw [Finset.sum_congr rfl fun j hj => by rw [hd j hj]]
    simp_rw [rpow_neg_nat_mul5, hz]; simp [Finset.sum_range_succ]; ring
  rw [hsum, rpow_neg_nat_mul5 20, hz,
    show (1 - (4 / 5 : ℝ) ^ 20)⁻¹ * (((5 : ℝ) / 2) ^ syracuseAlphaCrit5 *
          (1 + (4 / 5 : ℝ) ^ 4 + (4 / 5 : ℝ) ^ 8 + (4 / 5 : ℝ) ^ 12)) /
        kirchhoffLamP 5 syracuseAlphaCrit5 =
      (1 - (4 / 5 : ℝ) ^ 20)⁻¹ * (((5 : ℝ) / 2) ^ syracuseAlphaCrit5 /
        kirchhoffLamP 5 syracuseAlphaCrit5) *
          (1 + (4 / 5 : ℝ) ^ 4 + (4 / 5 : ℝ) ^ 8 + (4 / 5 : ℝ) ^ 12) by ring, hratio]
  norm_num

/-- Critical-point `r_k = -1 / 3 mod 5^k` growth bounds: `≥ 1` for all `M`, exact `M = 1` value
`156983531640625 / 94267920012849 > 1` for all `M ≥ 1`, and linear growth
`≥ 1 + (256 / 625) * c₀ * (M - 2)` under a uniform `j = 4` feeder floor. -/
theorem critical_syracuse_neg_one_third_growth5 :
    (∀ M : ℕ, 1 ≤ normalizedSyracuseDensity 5 1 syracuseAlphaCrit5 M (syracuseNegThird5 (1 + M))) ∧
    (normalizedSyracuseDensity 5 1 syracuseAlphaCrit5 1 8 = 156983531640625 / 94267920012849) ∧
    (∀ M : ℕ, 1 ≤ M →
      (156983531640625 / 94267920012849 : ℝ) ≤
        normalizedSyracuseDensity 5 1 syracuseAlphaCrit5 M (syracuseNegThird5 (1 + M))) ∧
    (∀ c₀ : ℝ, 0 < c₀ →
      (∀ M : ℕ, 2 ≤ M →
        c₀ ≤ normalizedSyracuseDensity 5 1 syracuseAlphaCrit5 M (syracuseNegThird5 (1 + M) - 2)) →
      ∀ M : ℕ, 2 ≤ M →
        1 + (256 / 625 : ℝ) * c₀ * ((M - 2 : ℕ) : ℝ) ≤
          normalizedSyracuseDensity 5 1 syracuseAlphaCrit5 M (syracuseNegThird5 (1 + M))) := by
  have hci := critical_point_identities5
  have hα : 0 < syracuseAlphaCrit5 := hci.1
  have hz : (2 : ℝ) ^ (-syracuseAlphaCrit5) = 4 / 5 := hci.2.2.1
  have hstep_ge : ∀ M : ℕ,
      normalizedSyracuseDensity 5 1 syracuseAlphaCrit5 M (syracuseNegThird5 (1 + M)) ≤
        normalizedSyracuseDensity 5 1 syracuseAlphaCrit5 (M + 1) (syracuseNegThird5 (2 + M)) := by
    intro M; have hrec := syracuse_neg_one_third_recurrence5 syracuseAlphaCrit5 hα M; rw [hz] at hrec
    have hden_pos : 0 < 1 - (4 / 5 : ℝ) ^ (4 * 5 ^ (M + 1)) := by
      linarith [pow_lt_one₀ (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num)
        (by positivity : 4 * 5 ^ (M + 1) ≠ 0)]
    have hfac : 1 ≤ 5 * (1 - (4 / 5 : ℝ)) / (1 - (4 / 5 : ℝ) ^ (4 * 5 ^ (M + 1))) := by
      rw [le_div_iff₀ hden_pos]; linarith [pow_pos (by norm_num : (0 : ℝ) < 4 / 5) (4 * 5 ^ (M + 1))]
    have hnn : 0 ≤ normalizedSyracuseDensity 5 1 syracuseAlphaCrit5 M (syracuseNegThird5 (1 + M)) :=
      div_nonneg (klLiftIter_five_nonneg hα M _ (syracuseNegThird5_mem_coprimeModP (1 + M) (by omega)))
        (pow_nonneg (kirchhoffLamP_pos (by decide : Nat.Prime 5) hα).le M)
    exact (le_mul_of_one_le_left hnn hfac).trans hrec
  have hge1 : ∀ M : ℕ, 1 ≤ normalizedSyracuseDensity 5 1 syracuseAlphaCrit5 M (syracuseNegThird5 (1 + M)) := by
    intro M; induction M with
    | zero => simp [normalizedSyracuseDensity, klLiftIter]
    | succ M ih => rw [show 1 + (M + 1) = 2 + M by omega]; exact ih.trans (hstep_ge M)
  have hge_m1 : ∀ M : ℕ, 1 ≤ M →
      (156983531640625 / 94267920012849 : ℝ) ≤
        normalizedSyracuseDensity 5 1 syracuseAlphaCrit5 M (syracuseNegThird5 (1 + M)) := by
    intro M hM; induction M with
    | zero => omega
    | succ M ih => cases M with
      | zero => rw [show syracuseNegThird5 (1 + 1) = 8 by decide, critical_h1_eight5_eq]
      | succ M' => rw [show 1 + (M' + 1 + 1) = 2 + (M' + 1) by omega]
                   exact (ih (by omega)).trans (hstep_ge (M' + 1))
  refine ⟨hge1, critical_h1_eight5_eq, hge_m1, fun c₀ hc₀ hfeed M hM => ?_⟩
  induction M with
  | zero => omega
  | succ M ih =>
      by_cases hM2 : M + 1 = 2
      · rw [hM2]; simp; exact hge1 2
      · have hMge2 : 2 ≤ M := by omega
        have hih := ih hMge2
        have hlam_pos := kirchhoffLamP_pos (by decide : Nat.Prime 5) hα
        have hratio' : (5 / 2 : ℝ) ^ syracuseAlphaCrit5 = kirchhoffLamP 5 syracuseAlphaCrit5 :=
          (div_eq_one_iff_eq hlam_pos.ne').mp (by rw [kirchhoffLamP_five_eq hα, hz]; norm_num)
        have hD_ge : 20 ≤ Nat.totient (5 ^ (2 + M)) := by
          rw [totient_five_pow_eq]
          have := Nat.pow_le_pow_right (by decide : 0 < 5) (show 1 ≤ 1 + M by omega); omega
        have hden_pos : 0 < 1 - (4 / 5 : ℝ) ^ (Nat.totient (5 ^ (2 + M))) := by
          linarith [pow_lt_one₀ (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num)
            (by omega : Nat.totient (5 ^ (2 + M)) ≠ 0)]
        have hden_le1 : 1 - (4 / 5 : ℝ) ^ (Nat.totient (5 ^ (2 + M))) ≤ 1 := by
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) (Nat.totient (5 ^ (2 + M)))]
        let f : ℕ → ℝ := fun j =>
          (2 : ℝ) ^ (-((j : ℕ) : ℝ) * syracuseAlphaCrit5) * ((5 : ℝ) / 2) ^ syracuseAlphaCrit5 *
            dualCP 5 1 (2 + M) (klLiftIter 5 1 syracuseAlphaCrit5 1 (fun _ => 1) M)
              (mul2PowP 5 (2 + M) j (syracuseNegThird5 (2 + M)))
        have hf_nn : ∀ j ∈ Finset.range (Nat.totient (5 ^ (2 + M))), 0 ≤ f j := fun j _ =>
          mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
            (Real.rpow_nonneg (by norm_num) _))
            (dualCP_nonneg (by rw [show 2 + M - 1 = 1 + M by omega]; exact klLiftIter_five_nonneg hα M) _)
        have hsum_pair : f 0 + f 4 ≤ ∑ j ∈ Finset.range (Nat.totient (5 ^ (2 + M))), f j := by
          rw [← Finset.sum_pair (by decide : (0 : ℕ) ≠ 4)]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j hj _ => hf_nn j hj)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          simp only [Finset.mem_range]; omega
        have hlt2 := (coprimeModP_mem_iff.mp (syracuseNegThird5_mem_coprimeModP (2 + M) (by omega))).1
        have hf0 : ((5 : ℝ) / 2) ^ syracuseAlphaCrit5 *
            klLiftIter 5 1 syracuseAlphaCrit5 1 (fun _ => 1) M (syracuseNegThird5 (1 + M)) ≤ f 0 := by
          dsimp only [f]; rw [show (2 : ℝ) ^ (-((0 : ℕ) : ℝ) * syracuseAlphaCrit5) = 1 by simp,
            one_mul, mul2PowP_five_zero _ _ hlt2]
          exact mul_le_mul_of_nonneg_left
            (dualCP_term_le5 (by rw [show 2 + M - 1 = 1 + M by omega]; exact klLiftIter_five_nonneg hα M)
              (by rw [show 2 + M - 1 = 1 + M by omega]; exact syracuseNegThird5_mem_coprimeModP (1 + M) (by omega))
              (oddChildModP_five_neg_third M)) (Real.rpow_nonneg (by norm_num) _)
        have hfeed_t := oddChildModP_five_neg_third_feeder M
        have hf4 : ((5 : ℝ) / 2) ^ syracuseAlphaCrit5 *
            ((256 / 625 : ℝ) *
              klLiftIter 5 1 syracuseAlphaCrit5 1 (fun _ => 1) M (syracuseNegThird5 (1 + M) - 2)) ≤ f 4 := by
          dsimp only [f]; rw [rpow_neg_nat_mul5 4, hz,
            show (4 / 5 : ℝ) ^ 4 * ((5 : ℝ) / 2) ^ syracuseAlphaCrit5 =
              ((5 : ℝ) / 2) ^ syracuseAlphaCrit5 * (256 / 625 : ℝ) by norm_num; ring, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (dualCP_term_le5 (by rw [show 2 + M - 1 = 1 + M by omega]; exact klLiftIter_five_nonneg hα M)
              (by rw [show 2 + M - 1 = 1 + M by omega]; exact hfeed_t.1) hfeed_t.2) (by norm_num))
            (Real.rpow_nonneg (by norm_num) _)
        have hstep_lin :
            normalizedSyracuseDensity 5 1 syracuseAlphaCrit5 M (syracuseNegThird5 (1 + M)) +
              (256 / 625 : ℝ) *
                normalizedSyracuseDensity 5 1 syracuseAlphaCrit5 M (syracuseNegThird5 (1 + M) - 2) ≤
            normalizedSyracuseDensity 5 1 syracuseAlphaCrit5 (M + 1) (syracuseNegThird5 (2 + M)) := by
          unfold normalizedSyracuseDensity
          change _ ≤ klCycleSum 5 1 (1 + M + 1) syracuseAlphaCrit5
              (klLiftIter 5 1 syracuseAlphaCrit5 1 (fun _ => 1) M) (syracuseNegThird5 (2 + M)) /
            (kirchhoffLamP 5 syracuseAlphaCrit5) ^ (M + 1)
          rw [show 1 + M + 1 = 2 + M by omega]; unfold klCycleSum; dsimp only
          rw [show ((5 : ℕ) : ℝ) = (5 : ℝ) by norm_num, rpow_neg_nat_mul5, hz]
          have h1 := le_mul_of_one_le_left (Finset.sum_nonneg hf_nn) ((one_le_inv₀ hden_pos).mpr hden_le1)
          have hpair : ((5 : ℝ) / 2) ^ syracuseAlphaCrit5 *
                (klLiftIter 5 1 syracuseAlphaCrit5 1 (fun _ => 1) M (syracuseNegThird5 (1 + M)) +
                  (256 / 625 : ℝ) *
                    klLiftIter 5 1 syracuseAlphaCrit5 1 (fun _ => 1) M (syracuseNegThird5 (1 + M) - 2)) ≤
              ∑ j ∈ Finset.range (Nat.totient (5 ^ (2 + M))), f j := by linarith [hf0, hf4, hsum_pair]
          have h3 := div_le_div_of_nonneg_right (hpair.trans h1) (pow_nonneg hlam_pos.le (M + 1))
          have hlhs_eq : ((5 : ℝ) / 2) ^ syracuseAlphaCrit5 *
                (klLiftIter 5 1 syracuseAlphaCrit5 1 (fun _ => 1) M (syracuseNegThird5 (1 + M)) +
                  (256 / 625 : ℝ) *
                    klLiftIter 5 1 syracuseAlphaCrit5 1 (fun _ => 1) M (syracuseNegThird5 (1 + M) - 2)) /
                (kirchhoffLamP 5 syracuseAlphaCrit5) ^ (M + 1) =
              klLiftIter 5 1 syracuseAlphaCrit5 1 (fun _ => 1) M (syracuseNegThird5 (1 + M)) /
                  (kirchhoffLamP 5 syracuseAlphaCrit5) ^ M +
                (256 / 625 : ℝ) *
                  (klLiftIter 5 1 syracuseAlphaCrit5 1 (fun _ => 1) M (syracuseNegThird5 (1 + M) - 2) /
                    (kirchhoffLamP 5 syracuseAlphaCrit5) ^ M) := by
            rw [pow_succ (kirchhoffLamP 5 syracuseAlphaCrit5) M, hratio']; field_simp [hlam_pos.ne']
          rwa [hlhs_eq] at h3
        have hfm := hfeed M hMge2
        have hcast_eq : ((M + 1 - 2 : ℕ) : ℝ) = ((M - 2 : ℕ) : ℝ) + 1 := by
          rw [show M + 1 - 2 = (M - 2) + 1 by omega]; push_cast; ring
        rw [show 1 + (M + 1) = 2 + M by omega, hcast_eq]; nlinarith

/-- Supercritical exponential blow-up of `normalizedSyracuseDensity 5 1 α M (syracuseNegThird5 (1 + M))`. -/
theorem supercritical_exponential_blowup5 (α : ℝ) (hcrit : syracuseAlphaCrit5 < α) :
    1 < 5 / syracuseGamma5 α ∧
      (∀ M : ℕ, (5 / syracuseGamma5 α) ^ M ≤
        normalizedSyracuseDensity 5 1 α M (syracuseNegThird5 (1 + M))) ∧
      Tendsto (fun M : ℕ => normalizedSyracuseDensity 5 1 α M (syracuseNegThird5 (1 + M)))
        atTop atTop := by
  have hα : 0 < α := critical_point_identities5.1.trans hcrit
  have hz_b := two_rpow_neg_bounds hα
  have hratio_gt : 1 < 5 / syracuseGamma5 α := by
    rw [five_div_syracuseGamma5]; linarith [two_rpow_neg_lt_four_fifths_iff.mpr hcrit]
  have hlb : ∀ M : ℕ, (5 / syracuseGamma5 α) ^ M ≤
      normalizedSyracuseDensity 5 1 α M (syracuseNegThird5 (1 + M)) := by
    intro M; induction M with
    | zero => simp [normalizedSyracuseDensity, klLiftIter]
    | succ M ih =>
        have hrec := syracuse_neg_one_third_recurrence5 α hα M
        have hden_pos : 0 < 1 - ((2 : ℝ) ^ (-α)) ^ (4 * 5 ^ (M + 1)) := by
          linarith [pow_lt_one₀ hz_b.1.le hz_b.2 (by positivity : 4 * 5 ^ (M + 1) ≠ 0)]
        have hfac_ge : 5 / syracuseGamma5 α ≤
            5 * (1 - (2 : ℝ) ^ (-α)) / (1 - ((2 : ℝ) ^ (-α)) ^ (4 * 5 ^ (M + 1))) := by
          rw [five_div_syracuseGamma5, le_div_iff₀ hden_pos]
          nlinarith [hz_b.2, pow_nonneg hz_b.1.le (4 * 5 ^ (M + 1))]
        rw [show 1 + (M + 1) = 2 + M by omega, pow_succ']
        exact (mul_le_mul hfac_ge ih (pow_nonneg (by linarith) M) (by linarith)).trans hrec
  exact ⟨hratio_gt, hlb, tendsto_atTop_mono hlb (tendsto_pow_atTop_atTop_of_one_lt hratio_gt)⟩

/-! ## Section 5: Secondary `j = 1` Fixed Point `r = 5^(1 + M) - 1` and `p = 5` Fekete Bound -/

/-- Secondary `j = 1` fixed point `r = 5^(1 + M) - 1`: maps to `j = 1` (never `j = 0`)
with recurrence multiplier `5 * z * (1 - z) / (1 - z^(4 * 5^(M + 1)))`. -/
theorem syracuse_neg_one_j1_recurrence5 (α : ℝ) (hα : 0 < α) (M : ℕ) :
    oddChildModP 5 1 (2 + M) (5 ^ (1 + M) - 1) = mul2PowP 5 (2 + M) 1 (5 ^ (2 + M) - 1) ∧
    oddChildModP 5 1 (2 + M) (5 ^ (1 + M) - 1) ≠ 5 ^ (2 + M) - 1 ∧
    (5 * (2 : ℝ) ^ (-α) * (1 - (2 : ℝ) ^ (-α)) /
        (1 - ((2 : ℝ) ^ (-α)) ^ (4 * 5 ^ (M + 1)))) *
        normalizedSyracuseDensity 5 1 α M (5 ^ (1 + M) - 1) ≤
      normalizedSyracuseDensity 5 1 α (M + 1) (5 ^ (2 + M) - 1) := by
  have hp1 : 5 ≤ 5 ^ (1 + M) := by simpa using Nat.pow_le_pow_right (by decide : 0 < 5) (show 1 ≤ 1 + M by omega)
  have hp2 : 25 ≤ 5 ^ (2 + M) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 5) (show 2 ≤ 2 + M by omega); norm_num at this; exact this
  have h5pZ : (5 : ℤ) * ((5 ^ (1 + M) : ℕ) : ℤ) = ((5 ^ (2 + M) : ℕ) : ℤ) := by
    exact_mod_cast (by rw [show 2 + M = (1 + M) + 1 by omega, pow_succ'] :
      5 * 5 ^ (1 + M) = 5 ^ (2 + M))
  have hm1_eq : mul2PowP 5 (2 + M) 1 (5 ^ (2 + M) - 1) = 5 ^ (2 + M) - 2 := by
    unfold mul2PowP
    rw [show 2 ^ 1 * (5 ^ (2 + M) - 1) = 5 ^ (2 + M) * 1 + (5 ^ (2 + M) - 2) by omega,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hodd_eq : oddChildModP 5 1 (2 + M) (5 ^ (1 + M) - 1) =
      mul2PowP 5 (2 + M) 1 (5 ^ (2 + M) - 1) := by
    rw [hm1_eq]
    refine oddChildModP_five_eq_of_two_mul (by omega) ⟨1, ?_⟩
    rw [Nat.cast_sub (by omega : 2 ≤ 5 ^ (2 + M)), Nat.cast_sub (by omega : 1 ≤ 5 ^ (1 + M))]
    push_cast at h5pZ ⊢; linarith
  have hmem_r : 5 ^ (1 + M) - 1 ∈ coprimeModP 5 (1 + M) :=
    coprimeModP_mem_iff.mpr ⟨by omega, by have := dvd_pow_self 5 (by omega : 1 + M ≠ 0); omega⟩
  have hstep := klCycleSum_single_step_lb5 hα M 1 (5 ^ (1 + M) - 1) (5 ^ (2 + M) - 1)
    (by rw [totient_five_pow_eq]; have := Nat.pow_le_pow_right (by decide : 0 < 5) (show 1 ≤ 1 + M by omega); omega)
    hmem_r hodd_eq
  rw [pow_one] at hstep
  exact ⟨hodd_eq, by rw [hodd_eq, hm1_eq]; omega, hstep⟩

/-- Exact quadratic growth window for `r = 5^(1 + M) - 1`: `5*z*(1-z) > 1` iff
`(5 - √5)/10 < z < (5 + √5)/10`, giving `4/5` at `α_crit^(5)`, `5/4` at `α = 1`, and blow-up inside. -/
theorem syracuse_neg_one_j1_window5 :
    (∀ z : ℝ, 1 < 5 * z * (1 - z) ↔ (5 - Real.sqrt 5) / 10 < z ∧ z < (5 + Real.sqrt 5) / 10) ∧
    (5 * (2 : ℝ) ^ (-syracuseAlphaCrit5) * (1 - (2 : ℝ) ^ (-syracuseAlphaCrit5)) = 4 / 5) ∧
    (5 * (2 : ℝ) ^ (-(1 : ℝ)) * (1 - (2 : ℝ) ^ (-(1 : ℝ))) = 5 / 4) ∧
    (∀ α : ℝ, 0 < α → 1 < 5 * (2 : ℝ) ^ (-α) * (1 - (2 : ℝ) ^ (-α)) →
      Tendsto (fun M : ℕ => normalizedSyracuseDensity 5 1 α M (5 ^ (1 + M) - 1))
        atTop atTop) := by
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hiff : ∀ z : ℝ,
      1 < 5 * z * (1 - z) ↔ (5 - Real.sqrt 5) / 10 < z ∧ z < (5 + Real.sqrt 5) / 10 := by
    intro z
    have hfac : 5 * z * (1 - z) - 1 =
        5 * (z - (5 - Real.sqrt 5) / 10) * ((5 + Real.sqrt 5) / 10 - z) := by nlinarith [hsq5]
    refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => by nlinarith⟩
    have hpos : 0 < (z - (5 - Real.sqrt 5) / 10) * ((5 + Real.sqrt 5) / 10 - z) := by linarith
    have hsum : 0 < (z - (5 - Real.sqrt 5) / 10) + ((5 + Real.sqrt 5) / 10 - z) := by
      have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5); linarith
    rcases le_or_gt (z - (5 - Real.sqrt 5) / 10) 0 with ha | ha
    · have : (5 + Real.sqrt 5) / 10 - z ≤ 0 := by nlinarith
      linarith
    · exact ⟨by linarith, by nlinarith⟩
  refine ⟨hiff, by rw [syracuseAlphaCrit5_two_rpow]; norm_num,
    by rw [show (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 by norm_num]; norm_num, fun α hα hgt => ?_⟩
  have hz_b := two_rpow_neg_bounds hα
  set μ : ℝ := 5 * (2 : ℝ) ^ (-α) * (1 - (2 : ℝ) ^ (-α))
  have hlb : ∀ M : ℕ, μ ^ M ≤ normalizedSyracuseDensity 5 1 α M (5 ^ (1 + M) - 1) := by
    intro M; induction M with
    | zero => simp [normalizedSyracuseDensity, klLiftIter]
    | succ M ih =>
        have hrec := (syracuse_neg_one_j1_recurrence5 α hα M).2.2
        have hden_pos : 0 < 1 - ((2 : ℝ) ^ (-α)) ^ (4 * 5 ^ (M + 1)) := by
          linarith [pow_lt_one₀ hz_b.1.le hz_b.2 (by positivity : 4 * 5 ^ (M + 1) ≠ 0)]
        have hfac_ge : μ ≤ μ / (1 - ((2 : ℝ) ^ (-α)) ^ (4 * 5 ^ (M + 1))) := by
          rw [le_div_iff₀ hden_pos]; nlinarith [pow_nonneg hz_b.1.le (4 * 5 ^ (M + 1))]
        rw [show 1 + (M + 1) = 2 + M by omega, pow_succ']
        exact (mul_le_mul hfac_ge ih (pow_nonneg (by linarith) M) (by linarith)).trans hrec
  exact tendsto_atTop_mono hlb (tendsto_pow_atTop_atTop_of_one_lt hgt)

/-- Explicit `BddAbove` witness (upper bound `1`) for the `p = 5` Fekete supremum range. -/
theorem p5_fekete_bddAbove {α : ℝ} (hα : 0 < α) :
    BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
      (minSyracuseDensity 5 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) := by
  refine ⟨1, ?_⟩; rintro _ ⟨M, rfl⟩
  exact Real.rpow_le_one (minSyracuseDensity_nonneg (by decide : Nat.Prime 5) hα)
    (minSyracuseDensity_le_one (by decide : Nat.Prime 5) (by decide) (by norm_num) hα) (by positivity)

/-! ## Section 6: Explicit Non-Vacuity Witnesses -/

example : (1 / 4 : ℝ) < syracuseAlphaCrit5 ∧ 5 < syracuseGamma5 (1 / 4) :=
  subcritical_quarter_band5 (1 / 4) (by norm_num) le_rfl

example :
    syracuseAlphaCrit5 < 1 ∧
    Tendsto (fun M : ℕ => normalizedSyracuseDensity 5 1 1 M (5 ^ (1 + M) - 1)) atTop atTop :=
  ⟨critical_point_identities5.2.1,
    syracuse_neg_one_j1_window5.2.2.2 1 one_pos (by rw [syracuse_neg_one_j1_window5.2.2.1]; norm_num)⟩

example : (1 : ℝ) < normalizedSyracuseDensity 5 1 syracuseAlphaCrit5 1 8 := by
  rw [critical_syracuse_neg_one_third_growth5.2.1]; norm_num

end CollatzAnalytic

/- APAF Bioinformatics | SyracuseMinEntropy5TransitionBase.lean | Approved | 2026-12-31 -/
