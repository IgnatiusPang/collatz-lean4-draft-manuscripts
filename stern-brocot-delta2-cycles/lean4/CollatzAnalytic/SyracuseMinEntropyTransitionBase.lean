/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovFeketeSupermultBase
import CollatzAnalytic.SyracusePrimitiveAliasingAndCosetBase
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Syracuse Min-Entropy Critical Transition and Pure-`Finset` Shell Bridges (`SB #753` Pillar 1)

Unconditional formalisation of the `p = 3` Syracuse min-entropy critical transition at
`α_crit = log_2(3 / 2)` (`z = 2^(-α_crit) = 2 / 3`, `γ = 3`, `H_∞ = log 3`), including:
1. Critical-point identities and regime equivalences (`α < α_crit`, `α = α_crit`, `α > α_crit`,
   and the half-band `0 < α ≤ 1 / 2`).
2. Subcritical strict contraction (`3^L * w_α(a) ≤ (3 / γ_α)^L < 1`) and exponential decay
   of the single-defect word sum.
3. Critical non-contraction (`= 1` on all-ones, `(2 / 3) * L` on single-defects), the exact
   `r = 3^(1 + M) - 1` recurrence, uniform lower bounds `≥ 1` (all `M`) and `≥ 873 / 665`
   (all `M ≥ 1`), and conditional feeder-floor linear growth `≥ 1 + (16 / 81) * c₀ * (M - 2)`.
4. Supercritical exponential divergence of `normalizedSyracuseDensity 3 1 α M (3^(1 + M) - 1)`.
5. Pure-`Finset` shell-transfer and Fekete bridges (`shell_r_inf_uniform_floor`,
   `shell_r2_cs_uniform_floor`, `p3_fekete_bddAbove`,
   `odd_prime_uniform_floor_implies_fekete_eq_one`), plus explicit non-vacuity witnesses.

Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
Zero unfinished proofs, kernel-only reduction, default heartbeat limits, pure `Finset` sums.
-/

namespace CollatzAnalytic

open scoped BigOperators Classical
open Filter Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
open CollatzAnalytic.KrasikovFeketeSupermultBase

/-! ## Section 1: Core Definitions -/

/-- Critical exponent `α_crit = log_2(3 / 2) = log (3 / 2) / log 2`. -/
noncomputable def syracuseAlphaCrit : ℝ :=
  Real.log (3 / 2) / Real.log 2

/-- Geometric step-count branching factor `γ_α = (1 - 2^(-α))⁻¹`. -/
noncomputable def syracuseGamma (α : ℝ) : ℝ :=
  (1 - (2 : ℝ) ^ (-α))⁻¹

/-- Step-count min-entropy `H_∞(α) = log γ_α`. -/
noncomputable def syracuseMinEntropy (α : ℝ) : ℝ :=
  Real.log (syracuseGamma α)

/-- Geometric word weight `∏_i (1 - 2^(-α)) * 2^(-α * (a_i - 1))` on a word `a : Fin L → ℕ`. -/
noncomputable def syracuseWordWeight (α : ℝ) {L : ℕ} (a : Fin L → ℕ) : ℝ :=
  ∏ i : Fin L, (1 - (2 : ℝ) ^ (-α)) * ((2 : ℝ) ^ (-α)) ^ (a i - 1)

/-! ## Section 2: Critical-Point Identities and Subcritical / Supercritical Thresholds -/

/-- Exact identity `2^(-α_crit) = 2 / 3`. -/
theorem syracuseAlphaCrit_two_rpow : (2 : ℝ) ^ (-syracuseAlphaCrit) = 2 / 3 := by
  unfold syracuseAlphaCrit
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [show Real.log 2 * -(Real.log (3 / 2) / Real.log 2) = -Real.log (3 / 2) by
    field_simp [hlog2_ne], Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
  norm_num

/-- Fundamental identities at the critical exponent `α_crit = log_2(3 / 2)`. -/
theorem critical_point_identities :
    0 < syracuseAlphaCrit ∧ syracuseAlphaCrit < 1 ∧
      (2 : ℝ) ^ (-syracuseAlphaCrit) = 2 / 3 ∧
      syracuseGamma syracuseAlphaCrit = 3 ∧
      syracuseMinEntropy syracuseAlphaCrit = Real.log 3 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog32_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)
  have hlog32_lt : Real.log (3 / 2) < Real.log 2 :=
    Real.log_lt_log (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2)
  have hpow := syracuseAlphaCrit_two_rpow
  have hgamma : syracuseGamma syracuseAlphaCrit = 3 := by unfold syracuseGamma; rw [hpow]; norm_num
  exact ⟨div_pos hlog32_pos hlog2_pos, (div_lt_one hlog2_pos).mpr hlog32_lt,
    hpow, hgamma, by unfold syracuseMinEntropy; rw [hgamma]⟩

/-- Strict positivity of `syracuseGamma α` for `α > 0`. -/
lemma syracuseGamma_pos {α : ℝ} (hα : 0 < α) : 0 < syracuseGamma α := by
  unfold syracuseGamma; exact inv_pos.mpr (by linarith [(two_rpow_neg_bounds hα).2])

/-- Exact algebraic form `3 / γ_α = 3 * (1 - 2^(-α))`. -/
lemma three_div_syracuseGamma (α : ℝ) : 3 / syracuseGamma α = 3 * (1 - (2 : ℝ) ^ (-α)) := by
  unfold syracuseGamma; rw [div_inv_eq_mul]

/-- Exact subcritical equivalence `2 / 3 < 2^(-α) ↔ α < α_crit`. -/
theorem two_rpow_neg_gt_two_thirds_iff {α : ℝ} :
    (2 / 3 : ℝ) < (2 : ℝ) ^ (-α) ↔ α < syracuseAlphaCrit := by
  rw [← syracuseAlphaCrit_two_rpow, Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
  constructor <;> intro h <;> linarith

/-- Exact supercritical equivalence `2^(-α) < 2 / 3 ↔ α_crit < α`. -/
theorem two_rpow_neg_lt_two_thirds_iff {α : ℝ} :
    (2 : ℝ) ^ (-α) < 2 / 3 ↔ syracuseAlphaCrit < α := by
  rw [← syracuseAlphaCrit_two_rpow, Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
  constructor <;> intro h <;> linarith

/-- Elementary kernel-checked proof that `2 / 3 < 2^(-1/2)`. -/
theorem two_rpow_neg_half_gt_two_thirds : (2 / 3 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hnn : 0 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  nlinarith

/-- Every `α ∈ (0, 1 / 2]` lies strictly in the subcritical regime `α < α_crit`. -/
theorem subcritical_half_band (α : ℝ) (hα : 0 < α) (hle : α ≤ 1 / 2) :
    α < syracuseAlphaCrit ∧ 3 < syracuseGamma α := by
  have hmono : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-α) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
  have hgt : (2 / 3 : ℝ) < (2 : ℝ) ^ (-α) := lt_of_lt_of_le two_rpow_neg_half_gt_two_thirds hmono
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-α) := by linarith [(two_rpow_neg_bounds hα).2]
  exact ⟨two_rpow_neg_gt_two_thirds_iff.mp hgt, by
    unfold syracuseGamma; rw [lt_inv_comm₀ (by norm_num : (0 : ℝ) < 3) hden_pos]; linarith⟩

/-! ## Section 3: Subcritical Strict Contraction and One-Defect Exponential Decay -/

/-- Universal strict contraction across all word lengths `L ≥ 1` for `0 < α < α_crit`. -/
theorem subcritical_strict_contraction (α : ℝ) (hα : 0 < α) (hcrit : α < syracuseAlphaCrit) :
    3 < syracuseGamma α ∧ Real.log 3 < syracuseMinEntropy α ∧
      ∀ L : ℕ, 1 ≤ L → ∀ a : Fin L → ℕ, (∀ i, 1 ≤ a i) →
        (3 : ℝ) ^ L * syracuseWordWeight α a ≤ (3 / syracuseGamma α) ^ L ∧
          (3 / syracuseGamma α) ^ L < 1 := by
  have hz_gt : (2 / 3 : ℝ) < (2 : ℝ) ^ (-α) := two_rpow_neg_gt_two_thirds_iff.mpr hcrit
  have hz_b := two_rpow_neg_bounds hα
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-α) := by linarith [hz_b.2]
  have hgamma : 3 < syracuseGamma α := by
    unfold syracuseGamma; rw [lt_inv_comm₀ (by norm_num : (0 : ℝ) < 3) hden_pos]; linarith
  have hent : Real.log 3 < syracuseMinEntropy α := by
    unfold syracuseMinEntropy; exact Real.log_lt_log (by norm_num : (0 : ℝ) < 3) hgamma
  have hr_pos : 0 < 3 / syracuseGamma α := div_pos (by norm_num) (by linarith)
  have hr_lt : 3 / syracuseGamma α < 1 := (div_lt_one (by linarith)).mpr hgamma
  refine ⟨hgamma, hent, fun L hL a _ha => ⟨?_, pow_lt_one₀ hr_pos.le hr_lt (by omega)⟩⟩
  unfold syracuseWordWeight
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← mul_assoc, ← mul_pow, ← three_div_syracuseGamma]
  have hprod_le : ∏ i : Fin L, ((2 : ℝ) ^ (-α)) ^ (a i - 1) ≤ 1 := by
    rw [Finset.prod_pow_eq_pow_sum]; exact pow_le_one₀ hz_b.1.le hz_b.2.le
  calc
    (3 / syracuseGamma α) ^ L * ∏ i : Fin L, ((2 : ℝ) ^ (-α)) ^ (a i - 1)
        ≤ (3 / syracuseGamma α) ^ L * 1 := mul_le_mul_of_nonneg_left hprod_le (pow_nonneg hr_pos.le L)
    _ = (3 / syracuseGamma α) ^ L := mul_one _

/-- Exact closed form for the sum over all single-defect (`a_t = 2`, others `1`) words. -/
theorem one_defect_word_sum_eq (α : ℝ) (L : ℕ) :
    ∑ t : Fin L, (3 : ℝ) ^ L * syracuseWordWeight α (fun i => if i = t then 2 else 1) =
      (L : ℝ) * (2 : ℝ) ^ (-α) * (3 / syracuseGamma α) ^ L := by
  have hterm : ∀ t : Fin L,
      (3 : ℝ) ^ L * syracuseWordWeight α (fun i => if i = t then 2 else 1) =
        (2 : ℝ) ^ (-α) * (3 / syracuseGamma α) ^ L := by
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
    rw [hrest, three_div_syracuseGamma]; simp only [↓reduceIte, Nat.reduceSub, pow_one]
    rw [show (3 : ℝ) ^ L * ((1 - (2 : ℝ) ^ (-α)) * (2 : ℝ) ^ (-α) *
        (1 - (2 : ℝ) ^ (-α)) ^ (L - 1)) =
      (2 : ℝ) ^ (-α) * ((3 : ℝ) ^ L * ((1 - (2 : ℝ) ^ (-α)) *
        (1 - (2 : ℝ) ^ (-α)) ^ (L - 1))) by ring, hpowL, mul_pow]
  rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; ring

/-- Subcritical exponential decay of the single-defect word sum to `0` as `L → ∞`. -/
theorem subcritical_one_defect_tendsto_zero (α : ℝ) (hα : 0 < α) (hcrit : α < syracuseAlphaCrit) :
    Tendsto
      (fun L : ℕ =>
        ∑ t : Fin L, (3 : ℝ) ^ L * syracuseWordWeight α (fun i => if i = t then 2 else 1))
      atTop (nhds 0) := by
  have hsc := subcritical_strict_contraction α hα hcrit
  have hr_pos : 0 < 3 / syracuseGamma α := div_pos (by norm_num) (by linarith [hsc.1])
  have hr_lt : 3 / syracuseGamma α < 1 := (div_lt_one (by linarith [hsc.1])).mpr hsc.1
  rw [show (fun L : ℕ =>
      ∑ t : Fin L, (3 : ℝ) ^ L * syracuseWordWeight α (fun i => if i = t then 2 else 1)) =
      fun L : ℕ => (2 : ℝ) ^ (-α) * ((L : ℝ) ^ 1 * (3 / syracuseGamma α) ^ L) by
    ext L; rw [one_defect_word_sum_eq, pow_one]; ring]
  simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 1 hr_pos.le hr_lt).const_mul
    ((2 : ℝ) ^ (-α))

/-! ## Section 4: Critical Non-Contraction, `r = -1` Recurrence, and Supercritical Blow-Up -/

/-- At `α = α_crit`, every all-one word has scaled weight identically `1`. -/
theorem critical_all_one_word_eq_one (L : ℕ) :
    (3 : ℝ) ^ L * syracuseWordWeight syracuseAlphaCrit (L := L) (fun _ => 1) = 1 := by
  unfold syracuseWordWeight
  simp only [Nat.sub_self, pow_zero, mul_one, syracuseAlphaCrit_two_rpow,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← mul_pow]; norm_num

/-- At `α = α_crit`, the sum over all single-defect words grows linearly as `(2 / 3) * L`. -/
theorem critical_one_defect_word_sum_eq (L : ℕ) :
    ∑ t : Fin L,
        (3 : ℝ) ^ L * syracuseWordWeight syracuseAlphaCrit (fun i => if i = t then 2 else 1) =
      (2 / 3 : ℝ) * (L : ℝ) := by
  have hci := critical_point_identities
  rw [one_defect_word_sum_eq, hci.2.2.1, hci.2.2.2.1]; norm_num; ring

private lemma kirchhoffLamP_three_eq {α : ℝ} (hα : 0 < α) :
    ((3 : ℝ) / 2) ^ α / kirchhoffLamP 3 α = 3 * (1 - (2 : ℝ) ^ (-α)) := by
  have h2p : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
  have h3p : (0 : ℝ) < (3 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
  have h2gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα
  unfold kirchhoffLamP
  rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num, Real.div_rpow (by norm_num) (by norm_num),
    Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one, Real.rpow_neg (by norm_num) α]
  have hsub_ne : (2 : ℝ) ^ α - 1 ≠ 0 := by linarith
  field_simp [h2p.ne', h3p.ne', hsub_ne]

private lemma oddChildModP_three_sub_eq {M a b : ℕ} (ha : a ≤ 3 ^ (1 + M))
    (hb : b ≤ 3 ^ (2 + M)) (hb_pos : 1 ≤ b) (hab : 3 * a = 2 * b + 1) :
    oddChildModP 3 1 (2 + M) (3 ^ (1 + M) - a) = 3 ^ (2 + M) - b := by
  set P : ℤ := ((3 ^ (2 + M) : ℕ) : ℤ) with hP_def
  set inv2 : ℤ := (((3 ^ (2 + M) + 1) / 2 : ℕ) : ℤ) with hinv_def
  have h2invZ : 2 * inv2 = P + 1 := by
    rw [hP_def, hinv_def]
    exact_mod_cast two_mul_inv2_pow_p (p := 3) (k := 2 + M) (by decide)
  have h3p : 3 * 3 ^ (1 + M) = 3 ^ (2 + M) := by rw [show 2 + M = (1 + M) + 1 by omega, pow_succ']
  have hmul : (3 : ℤ) * ((3 ^ (1 + M) - a : ℕ) : ℤ) + 1 = P - 2 * (b : ℤ) := by
    rw [Nat.cast_sub ha]
    have h3pZ : (3 : ℤ) * ((3 ^ (1 + M) : ℕ) : ℤ) = P := by rw [hP_def]; exact_mod_cast h3p
    have habZ : (3 : ℤ) * (a : ℤ) = 2 * (b : ℤ) + 1 := by exact_mod_cast hab
    linarith
  have hZ : (((3 : ℕ) : ℤ) * ((3 ^ (1 + M) - a : ℕ) : ℤ) + 1) * inv2 ≡
      ((3 ^ (2 + M) - b : ℕ) : ℤ) [ZMOD P] := by
    rw [show ((3 : ℕ) : ℤ) = 3 by norm_num, hmul, Nat.cast_sub hb, ← hP_def, Int.modEq_iff_dvd]
    refine ⟨1 - inv2 + (b : ℤ), ?_⟩
    linear_combination (b : ℤ) * h2invZ
  have hcast := oddChildModP_cast_eq (p := 3) (k := 2 + M) 1 (by decide) (3 ^ (1 + M) - a)
  have hlt : 3 ^ (2 + M) - b < 3 ^ (2 + M) := by omega
  have hmod : (oddChildModP 3 1 (2 + M) (3 ^ (1 + M) - a) : ℤ) =
      ((3 ^ (2 + M) - b : ℕ) : ℤ) := by
    rw [hcast]
    have hm : ((((3 : ℕ) : ℤ) * ((3 ^ (1 + M) - a : ℕ) : ℤ) + 1) * inv2) % P =
        ((3 ^ (2 + M) - b : ℕ) : ℤ) % P := hZ
    rw [hm, Int.emod_eq_of_lt (by positivity) (by rw [hP_def]; exact_mod_cast hlt)]
  exact_mod_cast hmod

private lemma oddChildModP_three_neg_one (M : ℕ) :
    oddChildModP 3 1 (2 + M) (3 ^ (1 + M) - 1) = 3 ^ (2 + M) - 1 :=
  oddChildModP_three_sub_eq (Nat.one_le_pow _ _ (by decide))
    (Nat.one_le_pow _ _ (by decide)) le_rfl rfl

private lemma oddChildModP_three_neg_eleven {M : ℕ} (hM : 2 ≤ M) :
    oddChildModP 3 1 (2 + M) (3 ^ (1 + M) - 11) = mul2PowP 3 (2 + M) 4 (3 ^ (2 + M) - 1) := by
  have h27 : 27 ≤ 3 ^ (1 + M) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (show 3 ≤ 1 + M by omega)
    norm_num at this; exact this
  have h81 : 81 ≤ 3 ^ (2 + M) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (show 4 ≤ 2 + M by omega)
    norm_num at this; exact this
  rw [oddChildModP_three_sub_eq (a := 11) (b := 16) (by omega) (by omega) (by decide) (by decide)]
  unfold mul2PowP
  have h16 : 2 ^ 4 * (3 ^ (2 + M) - 1) = 3 ^ (2 + M) * 15 + (3 ^ (2 + M) - 16) := by omega
  rw [h16, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private lemma mul2PowP_zero_neg_one (k : ℕ) :
    mul2PowP 3 k 0 (3 ^ k - 1) = 3 ^ k - 1 := by
  unfold mul2PowP
  have hpow : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by decide)
  simp [Nat.mod_eq_of_lt (by omega : 3 ^ k - 1 < 3 ^ k)]

private lemma mem_coprimeModP_three_neg_one (k : ℕ) (hk : 1 ≤ k) :
    3 ^ k - 1 ∈ coprimeModP 3 k := by
  have h3 : 3 ≤ 3 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 3) hk
  have hd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  exact coprimeModP_mem_iff.mpr ⟨by omega, by omega⟩

private lemma mem_coprimeModP_three_neg_eleven {M : ℕ} (hM : 2 ≤ M) :
    3 ^ (1 + M) - 11 ∈ coprimeModP 3 (1 + M) := by
  have h27 : 27 ≤ 3 ^ (1 + M) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (show 3 ≤ 1 + M by omega)
    norm_num at this; exact this
  have hd : 3 ∣ 3 ^ (1 + M) := dvd_pow_self 3 (by omega)
  exact coprimeModP_mem_iff.mpr ⟨by omega, by omega⟩

private lemma dualCP_term_le {p k : ℕ} {c : ℤ} {lam : ℕ → ℝ} {r₀ s : ℕ}
    (hlam : ∀ u ∈ coprimeModP p (k - 1), 0 ≤ lam u)
    (hr₀ : r₀ ∈ coprimeModP p (k - 1)) (heq : oddChildModP p c k r₀ = s) :
    lam r₀ ≤ dualCP p c k lam s := by
  unfold dualCP
  simpa [heq] using Finset.single_le_sum
    (f := fun u => if oddChildModP p c k u = s then lam u else 0)
    (fun u hu => by split_ifs; exact hlam u hu; rfl) hr₀

private lemma klLiftIter_three_nonneg {α : ℝ} (hα : 0 < α) (M : ℕ) :
    ∀ u ∈ coprimeModP 3 (1 + M), 0 ≤ klLiftIter 3 1 α 1 (fun _ => 1) M u :=
  fun u hu => klLiftIter_nonneg_on (by decide : Nat.Prime 3) hα (k₀ := 1) (f := fun _ => 1)
    (fun _ _ => by norm_num) M u hu

private lemma totient_three_pow_eq (M : ℕ) :
    Nat.totient (3 ^ (2 + M)) = 2 * 3 ^ (1 + M) := by
  rw [Nat.totient_prime_pow (by decide : Nat.Prime 3) (by omega : 0 < 2 + M),
    show 2 + M - 1 = 1 + M by omega]; ring

private lemma rpow_neg_nat_mul (n : ℕ) (α : ℝ) :
    (2 : ℝ) ^ (-((n : ℕ) : ℝ) * α) = ((2 : ℝ) ^ (-α)) ^ n := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1; ring

/-- Exact one-step recurrence for `normalizedSyracuseDensity 3 1 α M (3^(1 + M) - 1)`. -/
theorem syracuse_neg_one_recurrence (α : ℝ) (hα : 0 < α) (M : ℕ) :
    (3 * (1 - (2 : ℝ) ^ (-α)) / (1 - ((2 : ℝ) ^ (-α)) ^ (2 * 3 ^ (M + 1)))) *
        normalizedSyracuseDensity 3 1 α M (3 ^ (1 + M) - 1) ≤
      normalizedSyracuseDensity 3 1 α (M + 1) (3 ^ (2 + M) - 1) := by
  have hz_b := two_rpow_neg_bounds hα
  have hlam_pos := kirchhoffLamP_pos (by decide : Nat.Prime 3) hα
  have hD : Nat.totient (3 ^ (2 + M)) = 2 * 3 ^ (M + 1) := by
    rw [totient_three_pow_eq, show 1 + M = M + 1 by omega]
  have hD_pos : 0 < 2 * 3 ^ (M + 1) := by positivity
  have hden_pos : 0 < 1 - ((2 : ℝ) ^ (-α)) ^ (2 * 3 ^ (M + 1)) := by
    linarith [pow_lt_one₀ hz_b.1.le hz_b.2 hD_pos.ne']
  have hterm0 :
      ((3 : ℝ) / 2) ^ α * klLiftIter 3 1 α 1 (fun _ => 1) M (3 ^ (1 + M) - 1) ≤
        ∑ j ∈ Finset.range (Nat.totient (3 ^ (2 + M))),
          (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((3 : ℝ) / 2) ^ α *
            dualCP 3 1 (2 + M) (klLiftIter 3 1 α 1 (fun _ => 1) M)
              (mul2PowP 3 (2 + M) j (3 ^ (2 + M) - 1)) := by
    have hmem0 : 0 ∈ Finset.range (Nat.totient (3 ^ (2 + M))) :=
      Finset.mem_range.mpr (by rw [hD]; exact hD_pos)
    have hle := Finset.single_le_sum
      (s := Finset.range (Nat.totient (3 ^ (2 + M))))
      (f := fun j => (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((3 : ℝ) / 2) ^ α *
        dualCP 3 1 (2 + M) (klLiftIter 3 1 α 1 (fun _ => 1) M)
          (mul2PowP 3 (2 + M) j (3 ^ (2 + M) - 1)))
      (fun j _ => mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_nonneg (by norm_num) _))
        (dualCP_nonneg (by rw [show 2 + M - 1 = 1 + M by omega]; exact klLiftIter_three_nonneg hα M) _))
      hmem0
    have hdual0 := dualCP_term_le
      (by rw [show 2 + M - 1 = 1 + M by omega]; exact klLiftIter_three_nonneg hα M)
      (by rw [show 2 + M - 1 = 1 + M by omega]; exact mem_coprimeModP_three_neg_one (1 + M) (by omega))
      (oddChildModP_three_neg_one M)
    rw [show (2 : ℝ) ^ (-((0 : ℕ) : ℝ) * α) = 1 by simp, one_mul, mul2PowP_zero_neg_one] at hle
    exact (mul_le_mul_of_nonneg_left hdual0 (Real.rpow_nonneg (by norm_num) _)).trans hle
  unfold normalizedSyracuseDensity
  change _ ≤ klCycleSum 3 1 (1 + M + 1) α (klLiftIter 3 1 α 1 (fun _ => 1) M) (3 ^ (2 + M) - 1) /
      (kirchhoffLamP 3 α) ^ (M + 1)
  rw [show 1 + M + 1 = 2 + M by omega]
  unfold klCycleSum; dsimp only
  rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num, hD, rpow_neg_nat_mul]
  rw [hD] at hterm0
  have hstep := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hterm0 (div_nonneg (inv_nonneg.mpr hden_pos.le) hlam_pos.le))
    (pow_nonneg hlam_pos.le M)
  have hgoal_eq :
      (1 - ((2 : ℝ) ^ (-α)) ^ (2 * 3 ^ (M + 1)))⁻¹ *
        (∑ j ∈ Finset.range (2 * 3 ^ (M + 1)),
          (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((3 : ℝ) / 2) ^ α *
            dualCP 3 1 (2 + M) (klLiftIter 3 1 α 1 (fun _ => 1) M)
              (mul2PowP 3 (2 + M) j (3 ^ (2 + M) - 1))) /
        (kirchhoffLamP 3 α) ^ (M + 1) =
      (1 - ((2 : ℝ) ^ (-α)) ^ (2 * 3 ^ (M + 1)))⁻¹ / kirchhoffLamP 3 α *
        (∑ j ∈ Finset.range (2 * 3 ^ (M + 1)),
          (2 : ℝ) ^ (-((j : ℕ) : ℝ) * α) * ((3 : ℝ) / 2) ^ α *
            dualCP 3 1 (2 + M) (klLiftIter 3 1 α 1 (fun _ => 1) M)
              (mul2PowP 3 (2 + M) j (3 ^ (2 + M) - 1))) /
        (kirchhoffLamP 3 α) ^ M := by
    rw [pow_succ (kirchhoffLamP 3 α) M, mul_comm ((kirchhoffLamP 3 α) ^ M) (kirchhoffLamP 3 α),
      ← div_div, mul_div_right_comm]
  rw [hgoal_eq]
  have hlhs_eq :
      (1 - ((2 : ℝ) ^ (-α)) ^ (2 * 3 ^ (M + 1)))⁻¹ / kirchhoffLamP 3 α *
        (((3 : ℝ) / 2) ^ α * klLiftIter 3 1 α 1 (fun _ => 1) M (3 ^ (1 + M) - 1)) /
          (kirchhoffLamP 3 α) ^ M =
      (3 * (1 - (2 : ℝ) ^ (-α)) / (1 - ((2 : ℝ) ^ (-α)) ^ (2 * 3 ^ (M + 1)))) *
        (klLiftIter 3 1 α 1 (fun _ => 1) M (3 ^ (1 + M) - 1) / (kirchhoffLamP 3 α) ^ M) := by
    rw [← kirchhoffLamP_three_eq hα]; field_simp [hlam_pos.ne', hden_pos.ne']
  rwa [hlhs_eq] at hstep

private lemma critical_h1_eight_eq :
    normalizedSyracuseDensity 3 1 syracuseAlphaCrit 1 8 = 873 / 665 := by
  have hci := critical_point_identities
  have hα : 0 < syracuseAlphaCrit := hci.1
  have hz : (2 : ℝ) ^ (-syracuseAlphaCrit) = 2 / 3 := hci.2.2.1
  have hratio : ((3 : ℝ) / 2) ^ syracuseAlphaCrit / kirchhoffLamP 3 syracuseAlphaCrit = 1 := by
    rw [kirchhoffLamP_three_eq hα, hz]; norm_num
  have hd : ∀ j ∈ Finset.range 6,
      dualCP 3 1 2 (fun _ => 1) (mul2PowP 3 2 j 8) = if j = 0 ∨ j = 4 then (1 : ℝ) else 0 := by
    intro j hj; unfold dualCP
    rw [show 2 - 1 = 1 by decide, show coprimeModP 3 1 = {1, 2} by decide]
    simp only [Finset.mem_range] at hj
    interval_cases j <;> (simp [oddChildModP, mul2PowP]; first | done | decide)
  unfold normalizedSyracuseDensity
  change klCycleSum 3 1 2 syracuseAlphaCrit (fun _ => 1) 8 /
      (kirchhoffLamP 3 syracuseAlphaCrit) ^ 1 = _
  unfold klCycleSum; dsimp only
  rw [pow_one, show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num, show Nat.totient (3 ^ 2) = 6 by decide]
  have hsum :
      ∑ j ∈ Finset.range 6,
          (2 : ℝ) ^ (-((j : ℕ) : ℝ) * syracuseAlphaCrit) * ((3 : ℝ) / 2) ^ syracuseAlphaCrit *
            dualCP 3 1 2 (fun _ => 1) (mul2PowP 3 2 j 8) =
        ((3 : ℝ) / 2) ^ syracuseAlphaCrit * (1 + (2 / 3 : ℝ) ^ 4) := by
    calc _ = ∑ j ∈ Finset.range 6,
              (2 : ℝ) ^ (-((j : ℕ) : ℝ) * syracuseAlphaCrit) * ((3 : ℝ) / 2) ^ syracuseAlphaCrit *
                (if j = 0 ∨ j = 4 then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun j hj => by rw [hd j hj]
      _ = ((3 : ℝ) / 2) ^ syracuseAlphaCrit * (1 + (2 : ℝ) ^ (-((4 : ℕ) : ℝ) * syracuseAlphaCrit)) := by
            simp [Finset.sum_range_succ]; ring
      _ = ((3 : ℝ) / 2) ^ syracuseAlphaCrit * (1 + (2 / 3 : ℝ) ^ 4) := by
            rw [rpow_neg_nat_mul 4, hz]
  rw [hsum, rpow_neg_nat_mul 6, hz,
    show (1 - (2 / 3 : ℝ) ^ 6)⁻¹ * (((3 : ℝ) / 2) ^ syracuseAlphaCrit * (1 + (2 / 3 : ℝ) ^ 4)) /
        kirchhoffLamP 3 syracuseAlphaCrit =
      (1 - (2 / 3 : ℝ) ^ 6)⁻¹ * (((3 : ℝ) / 2) ^ syracuseAlphaCrit /
        kirchhoffLamP 3 syracuseAlphaCrit) * (1 + (2 / 3 : ℝ) ^ 4) by ring, hratio]
  norm_num

/-- Critical-point `r = 3^(1 + M) - 1` growth bounds: `≥ 1` for all `M`, `≥ 873 / 665` for all
`M ≥ 1`, and linear growth `≥ 1 + (16 / 81) * c₀ * (M - 2)` under a uniform feeder floor. -/
theorem critical_syracuse_neg_one_growth :
    (∀ M : ℕ, 1 ≤ normalizedSyracuseDensity 3 1 syracuseAlphaCrit M (3 ^ (1 + M) - 1)) ∧
    (∀ M : ℕ, 1 ≤ M →
      873 / 665 ≤ normalizedSyracuseDensity 3 1 syracuseAlphaCrit M (3 ^ (1 + M) - 1)) ∧
    (∀ c₀ : ℝ, 0 < c₀ →
      (∀ M : ℕ, 2 ≤ M →
        c₀ ≤ normalizedSyracuseDensity 3 1 syracuseAlphaCrit M (3 ^ (1 + M) - 11)) →
      ∀ M : ℕ, 2 ≤ M →
        1 + (16 / 81 : ℝ) * c₀ * ((M - 2 : ℕ) : ℝ) ≤
          normalizedSyracuseDensity 3 1 syracuseAlphaCrit M (3 ^ (1 + M) - 1)) := by
  have hci := critical_point_identities
  have hα : 0 < syracuseAlphaCrit := hci.1
  have hz : (2 : ℝ) ^ (-syracuseAlphaCrit) = 2 / 3 := hci.2.2.1
  have hstep_ge : ∀ M : ℕ,
      normalizedSyracuseDensity 3 1 syracuseAlphaCrit M (3 ^ (1 + M) - 1) ≤
        normalizedSyracuseDensity 3 1 syracuseAlphaCrit (M + 1) (3 ^ (2 + M) - 1) := by
    intro M; have hrec := syracuse_neg_one_recurrence syracuseAlphaCrit hα M; rw [hz] at hrec
    have hden_pos : 0 < 1 - (2 / 3 : ℝ) ^ (2 * 3 ^ (M + 1)) := by
      linarith [pow_lt_one₀ (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
        (by positivity : 2 * 3 ^ (M + 1) ≠ 0)]
    have hfac : 1 ≤ 3 * (1 - (2 / 3 : ℝ)) / (1 - (2 / 3 : ℝ) ^ (2 * 3 ^ (M + 1))) := by
      rw [le_div_iff₀ hden_pos]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2 / 3) (2 * 3 ^ (M + 1))]
    have hnn : 0 ≤ normalizedSyracuseDensity 3 1 syracuseAlphaCrit M (3 ^ (1 + M) - 1) :=
      div_nonneg (klLiftIter_three_nonneg hα M _ (mem_coprimeModP_three_neg_one (1 + M) (by omega)))
        (pow_nonneg (kirchhoffLamP_pos (by decide : Nat.Prime 3) hα).le M)
    exact (le_mul_of_one_le_left hnn hfac).trans hrec
  have hge1 : ∀ M : ℕ, 1 ≤ normalizedSyracuseDensity 3 1 syracuseAlphaCrit M (3 ^ (1 + M) - 1) := by
    intro M; induction M with
    | zero => simp [normalizedSyracuseDensity, klLiftIter]
    | succ M ih => rw [show 1 + (M + 1) = 2 + M by omega]; exact ih.trans (hstep_ge M)
  have hge873 : ∀ M : ℕ, 1 ≤ M →
      873 / 665 ≤ normalizedSyracuseDensity 3 1 syracuseAlphaCrit M (3 ^ (1 + M) - 1) := by
    intro M hM; induction M with
    | zero => omega
    | succ M ih => cases M with
      | zero => rw [show 3 ^ (1 + 1) - 1 = 8 by norm_num, critical_h1_eight_eq]
      | succ M' => rw [show 1 + (M' + 1 + 1) = 2 + (M' + 1) by omega]
                   exact (ih (by omega)).trans (hstep_ge (M' + 1))
  refine ⟨hge1, hge873, fun c₀ hc₀ hfeed M hM => ?_⟩
  induction M with
  | zero => omega
  | succ M ih =>
      by_cases hM2 : M + 1 = 2
      · rw [hM2]; simp; exact hge1 2
      · have hMge2 : 2 ≤ M := by omega
        have hih := ih hMge2
        have hlam_pos := kirchhoffLamP_pos (by decide : Nat.Prime 3) hα
        have hratio : ((3 : ℝ) / 2) ^ syracuseAlphaCrit / kirchhoffLamP 3 syracuseAlphaCrit = 1 := by
          rw [kirchhoffLamP_three_eq hα, hz]; norm_num
        have hD_ge : 54 ≤ Nat.totient (3 ^ (2 + M)) := by
          rw [totient_three_pow_eq]
          have := Nat.pow_le_pow_right (by decide : 0 < 3) (show 3 ≤ 1 + M by omega)
          norm_num at this; omega
        have hden_pos : 0 < 1 - (2 / 3 : ℝ) ^ (Nat.totient (3 ^ (2 + M))) := by
          linarith [pow_lt_one₀ (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
            (by omega : Nat.totient (3 ^ (2 + M)) ≠ 0)]
        have hden_le1 : 1 - (2 / 3 : ℝ) ^ (Nat.totient (3 ^ (2 + M))) ≤ 1 := by
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) (Nat.totient (3 ^ (2 + M)))]
        let f : ℕ → ℝ := fun j =>
          (2 : ℝ) ^ (-((j : ℕ) : ℝ) * syracuseAlphaCrit) * ((3 : ℝ) / 2) ^ syracuseAlphaCrit *
            dualCP 3 1 (2 + M) (klLiftIter 3 1 syracuseAlphaCrit 1 (fun _ => 1) M)
              (mul2PowP 3 (2 + M) j (3 ^ (2 + M) - 1))
        have hf_nn : ∀ j ∈ Finset.range (Nat.totient (3 ^ (2 + M))), 0 ≤ f j := fun j _ =>
          mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
            (Real.rpow_nonneg (by norm_num) _))
            (dualCP_nonneg (by rw [show 2 + M - 1 = 1 + M by omega]; exact klLiftIter_three_nonneg hα M) _)
        have hsub : ({0, 4} : Finset ℕ) ⊆ Finset.range (Nat.totient (3 ^ (2 + M))) := by
          intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          simp only [Finset.mem_range]; omega
        have hsum_pair : f 0 + f 4 ≤ ∑ j ∈ Finset.range (Nat.totient (3 ^ (2 + M))), f j := by
          rw [← Finset.sum_pair (by decide : (0 : ℕ) ≠ 4)]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => hf_nn j hj
        have hf0 : ((3 : ℝ) / 2) ^ syracuseAlphaCrit *
            klLiftIter 3 1 syracuseAlphaCrit 1 (fun _ => 1) M (3 ^ (1 + M) - 1) ≤ f 0 := by
          dsimp only [f]; rw [show (2 : ℝ) ^ (-((0 : ℕ) : ℝ) * syracuseAlphaCrit) = 1 by simp,
            one_mul, mul2PowP_zero_neg_one]
          exact mul_le_mul_of_nonneg_left
            (dualCP_term_le
              (by rw [show 2 + M - 1 = 1 + M by omega]; exact klLiftIter_three_nonneg hα M)
              (by rw [show 2 + M - 1 = 1 + M by omega]; exact mem_coprimeModP_three_neg_one (1 + M) (by omega))
              (oddChildModP_three_neg_one M))
            (Real.rpow_nonneg (by norm_num) _)
        have hf4 : ((3 : ℝ) / 2) ^ syracuseAlphaCrit *
            ((16 / 81 : ℝ) * klLiftIter 3 1 syracuseAlphaCrit 1 (fun _ => 1) M (3 ^ (1 + M) - 11)) ≤ f 4 := by
          dsimp only [f]; rw [rpow_neg_nat_mul 4, hz,
            show (2 / 3 : ℝ) ^ 4 * ((3 : ℝ) / 2) ^ syracuseAlphaCrit =
              ((3 : ℝ) / 2) ^ syracuseAlphaCrit * (16 / 81 : ℝ) by norm_num; ring, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (dualCP_term_le
              (by rw [show 2 + M - 1 = 1 + M by omega]; exact klLiftIter_three_nonneg hα M)
              (by rw [show 2 + M - 1 = 1 + M by omega]; exact mem_coprimeModP_three_neg_eleven hMge2)
              (oddChildModP_three_neg_eleven hMge2)) (by norm_num))
            (Real.rpow_nonneg (by norm_num) _)
        have hstep_lin :
            normalizedSyracuseDensity 3 1 syracuseAlphaCrit M (3 ^ (1 + M) - 1) +
              (16 / 81 : ℝ) * normalizedSyracuseDensity 3 1 syracuseAlphaCrit M (3 ^ (1 + M) - 11) ≤
            normalizedSyracuseDensity 3 1 syracuseAlphaCrit (M + 1) (3 ^ (2 + M) - 1) := by
          unfold normalizedSyracuseDensity
          change _ ≤ klCycleSum 3 1 (1 + M + 1) syracuseAlphaCrit
              (klLiftIter 3 1 syracuseAlphaCrit 1 (fun _ => 1) M) (3 ^ (2 + M) - 1) /
            (kirchhoffLamP 3 syracuseAlphaCrit) ^ (M + 1)
          rw [show 1 + M + 1 = 2 + M by omega]
          unfold klCycleSum; dsimp only
          rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num, rpow_neg_nat_mul, hz]
          have h1 := le_mul_of_one_le_left (Finset.sum_nonneg hf_nn)
            ((one_le_inv₀ hden_pos).mpr hden_le1)
          have hpair :
              ((3 : ℝ) / 2) ^ syracuseAlphaCrit *
                (klLiftIter 3 1 syracuseAlphaCrit 1 (fun _ => 1) M (3 ^ (1 + M) - 1) +
                  (16 / 81 : ℝ) * klLiftIter 3 1 syracuseAlphaCrit 1 (fun _ => 1) M (3 ^ (1 + M) - 11)) ≤
              ∑ j ∈ Finset.range (Nat.totient (3 ^ (2 + M))), f j := by
            linarith [hf0, hf4, hsum_pair]
          have h3 := div_le_div_of_nonneg_right (hpair.trans h1)
            (pow_nonneg hlam_pos.le (M + 1))
          have hlhs_eq :
              ((3 : ℝ) / 2) ^ syracuseAlphaCrit *
                (klLiftIter 3 1 syracuseAlphaCrit 1 (fun _ => 1) M (3 ^ (1 + M) - 1) +
                  (16 / 81 : ℝ) * klLiftIter 3 1 syracuseAlphaCrit 1 (fun _ => 1) M (3 ^ (1 + M) - 11)) /
                (kirchhoffLamP 3 syracuseAlphaCrit) ^ (M + 1) =
              klLiftIter 3 1 syracuseAlphaCrit 1 (fun _ => 1) M (3 ^ (1 + M) - 1) /
                  (kirchhoffLamP 3 syracuseAlphaCrit) ^ M +
                (16 / 81 : ℝ) * (klLiftIter 3 1 syracuseAlphaCrit 1 (fun _ => 1) M (3 ^ (1 + M) - 11) /
                  (kirchhoffLamP 3 syracuseAlphaCrit) ^ M) := by
            have hratio' : (3 / 2 : ℝ) ^ syracuseAlphaCrit = kirchhoffLamP 3 syracuseAlphaCrit :=
              (div_eq_one_iff_eq hlam_pos.ne').mp hratio
            rw [pow_succ (kirchhoffLamP 3 syracuseAlphaCrit) M, hratio']; field_simp [hlam_pos.ne']
          rwa [hlhs_eq] at h3
        have hfm := hfeed M hMge2
        have hcast_eq : ((M + 1 - 2 : ℕ) : ℝ) = ((M - 2 : ℕ) : ℝ) + 1 := by
          rw [show M + 1 - 2 = (M - 2) + 1 by omega]; push_cast; ring
        rw [show 1 + (M + 1) = 2 + M by omega, hcast_eq]; nlinarith

/-- Supercritical exponential blow-up of `normalizedSyracuseDensity 3 1 α M (3^(1 + M) - 1)`. -/
theorem supercritical_exponential_blowup (α : ℝ) (hcrit : syracuseAlphaCrit < α) :
    1 < 3 / syracuseGamma α ∧
      (∀ M : ℕ, (3 / syracuseGamma α) ^ M ≤
        normalizedSyracuseDensity 3 1 α M (3 ^ (1 + M) - 1)) ∧
      Tendsto (fun M : ℕ => normalizedSyracuseDensity 3 1 α M (3 ^ (1 + M) - 1))
        atTop atTop := by
  have hα : 0 < α := critical_point_identities.1.trans hcrit
  have hz_b := two_rpow_neg_bounds hα
  have hratio_gt : 1 < 3 / syracuseGamma α := by
    rw [three_div_syracuseGamma]; linarith [two_rpow_neg_lt_two_thirds_iff.mpr hcrit]
  have hlb : ∀ M : ℕ, (3 / syracuseGamma α) ^ M ≤
      normalizedSyracuseDensity 3 1 α M (3 ^ (1 + M) - 1) := by
    intro M; induction M with
    | zero => simp [normalizedSyracuseDensity, klLiftIter]
    | succ M ih =>
        have hrec := syracuse_neg_one_recurrence α hα M
        have hden_pos : 0 < 1 - ((2 : ℝ) ^ (-α)) ^ (2 * 3 ^ (M + 1)) := by
          linarith [pow_lt_one₀ hz_b.1.le hz_b.2 (by positivity : 2 * 3 ^ (M + 1) ≠ 0)]
        have hfac_ge : 3 / syracuseGamma α ≤
            3 * (1 - (2 : ℝ) ^ (-α)) / (1 - ((2 : ℝ) ^ (-α)) ^ (2 * 3 ^ (M + 1))) := by
          rw [three_div_syracuseGamma, le_div_iff₀ hden_pos]
          nlinarith [hz_b.2, pow_nonneg hz_b.1.le (2 * 3 ^ (M + 1))]
        rw [show 1 + (M + 1) = 2 + M by omega, pow_succ']
        exact (mul_le_mul hfac_ge ih (pow_nonneg (by linarith) M) (by linarith)).trans hrec
  exact ⟨hratio_gt, hlb, tendsto_atTop_mono hlb (tendsto_pow_atTop_atTop_of_one_lt hratio_gt)⟩

/-! ## Section 5: Pure-`Finset` Shell-Transfer and Fekete Bridges -/

private lemma weighted_sum_lb_of_bad_le {ι : Type*} [DecidableEq ι]
    (S G : Finset ι) (w f : ι → ℝ) (B δ : ℝ) (hGS : G ⊆ S)
    (hw_nn : ∀ x ∈ S, 0 ≤ w x) (hw_sum : ∑ x ∈ S, w x = 1)
    (hf_nn : ∀ x ∈ S, 0 ≤ f x) (hf_good : ∀ x ∈ G, δ ≤ f x)
    (hbad_w : ∑ x ∈ S \ G, w x ≤ B) (hδ : 0 < δ) :
    (1 - B) * δ ≤ ∑ x ∈ S, w x * f x := by
  have hsplit : ∑ x ∈ S \ G, w x + ∑ x ∈ G, w x = ∑ x ∈ S, w x := Finset.sum_sdiff hGS
  have hgood_w : 1 - B ≤ ∑ x ∈ G, w x := by linarith
  calc
    (1 - B) * δ ≤ (∑ x ∈ G, w x) * δ := mul_le_mul_of_nonneg_right hgood_w hδ.le
    _ = ∑ x ∈ G, w x * δ := Finset.sum_mul G w δ
    _ ≤ ∑ x ∈ G, w x * f x :=
      Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hf_good x hx) (hw_nn x (hGS hx))
    _ ≤ ∑ x ∈ S, w x * f x :=
      Finset.sum_le_sum_of_subset_of_nonneg hGS fun x hx _ => mul_nonneg (hw_nn x hx) (hf_nn x hx)

/-- Pure-`Finset` `R_∞` uniform-floor shell transfer (zero `MeasureTheory`). -/
theorem shell_r_inf_uniform_floor {ι : Type*} [DecidableEq ι]
    (S G : Finset ι) (w f : ι → ℝ) (R ε δ : ℝ)
    (hS : S.Nonempty) (hGS : G ⊆ S) (hw_nn : ∀ x ∈ S, 0 ≤ w x) (hw_sum : ∑ x ∈ S, w x = 1)
    (hw_inf : ∀ x ∈ S, w x ≤ R / (S.card : ℝ)) (hf_nn : ∀ x ∈ S, 0 ≤ f x)
    (hf_good : ∀ x ∈ G, δ ≤ f x) (hbad : ((S \ G).card : ℝ) ≤ ε * (S.card : ℝ))
    (hδ : 0 < δ) (hR : 0 ≤ R) (hRε : R * ε < 1) :
    0 < (1 - R * ε) * δ ∧ (1 - R * ε) * δ ≤ ∑ x ∈ S, w x * f x := by
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hbad_w : ∑ x ∈ S \ G, w x ≤ R * ε := calc
    ∑ x ∈ S \ G, w x ≤ ∑ _x ∈ S \ G, R / (S.card : ℝ) :=
      Finset.sum_le_sum fun x hx => hw_inf x (Finset.sdiff_subset hx)
    _ = ((S \ G).card : ℝ) * (R / (S.card : ℝ)) := by simp
    _ ≤ (ε * (S.card : ℝ)) * (R / (S.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hbad (div_nonneg hR hScard_pos.le)
    _ = R * ε := by field_simp [hScard_pos.ne']
  exact ⟨mul_pos (by linarith) hδ,
    weighted_sum_lb_of_bad_le S G w f (R * ε) δ hGS hw_nn hw_sum hf_nn hf_good hbad_w hδ⟩

/-- Pure-`Finset` `R_2` Cauchy-Schwarz uniform-floor shell transfer (zero `MeasureTheory`). -/
theorem shell_r2_cs_uniform_floor {ι : Type*} [DecidableEq ι]
    (S G : Finset ι) (w f : ι → ℝ) (C ε δ : ℝ)
    (hS : S.Nonempty) (hGS : G ⊆ S) (hw_nn : ∀ x ∈ S, 0 ≤ w x) (hw_sum : ∑ x ∈ S, w x = 1)
    (hw_r2 : ∑ x ∈ S, (w x) ^ 2 ≤ C / (S.card : ℝ)) (hf_nn : ∀ x ∈ S, 0 ≤ f x)
    (hf_good : ∀ x ∈ G, δ ≤ f x) (hbad : ((S \ G).card : ℝ) ≤ ε * (S.card : ℝ))
    (hδ : 0 < δ) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hCε : C * ε < 1) :
    0 < (1 - Real.sqrt (C * ε)) * δ ∧ (1 - Real.sqrt (C * ε)) * δ ≤ ∑ x ∈ S, w x * f x := by
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (S \ G) (fun _ => (1 : ℝ)) w
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hbad_sq : ∑ x ∈ S \ G, (w x) ^ 2 ≤ C / (S.card : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x _ _ => sq_nonneg (w x)).trans hw_r2
  have hsq_le : (∑ x ∈ S \ G, w x) ^ 2 ≤ C * ε := calc
    (∑ x ∈ S \ G, w x) ^ 2 ≤ ((S \ G).card : ℝ) * ∑ x ∈ S \ G, (w x) ^ 2 := hcs
    _ ≤ (ε * (S.card : ℝ)) * (C / (S.card : ℝ)) :=
      mul_le_mul hbad hbad_sq (Finset.sum_nonneg fun x _ => sq_nonneg (w x))
        (mul_nonneg hε hScard_pos.le)
    _ = C * ε := by field_simp [hScard_pos.ne']
  have hbad_w : ∑ x ∈ S \ G, w x ≤ Real.sqrt (C * ε) := by
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun x hx => hw_nn x (Finset.sdiff_subset hx))]
    exact Real.sqrt_le_sqrt hsq_le
  have hsqrt_lt : Real.sqrt (C * ε) < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (mul_nonneg hC hε) hCε
  exact ⟨mul_pos (by linarith) hδ,
    weighted_sum_lb_of_bad_le S G w f (Real.sqrt (C * ε)) δ hGS hw_nn hw_sum hf_nn hf_good hbad_w hδ⟩

/-- Explicit `BddAbove` witness (upper bound `1`) for the `p = 3` Fekete supremum range. -/
theorem p3_fekete_bddAbove {α : ℝ} (hα : 0 < α) :
    BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
      (minSyracuseDensity 3 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) := by
  refine ⟨1, ?_⟩; rintro _ ⟨M, rfl⟩
  exact Real.rpow_le_one (minSyracuseDensity_nonneg (by decide : Nat.Prime 3) hα)
    (minSyracuseDensity_le_one (by decide : Nat.Prime 3) (by decide) (by norm_num) hα) (by positivity)

/-- Uniform lower floor on `normalizedSyracuseDensity p 1 α` forces `feketeKrasikovFloor p α = 1`. -/
theorem odd_prime_uniform_floor_implies_fekete_eq_one {p : ℕ} {α : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hα : 0 < α)
    (hfloor : ∃ l : ℝ, 0 < l ∧
      ∀ M : ℕ, 1 ≤ M → ∀ r ∈ coprimeModP p (1 + M), l ≤ normalizedSyracuseDensity p 1 α M r) :
    feketeKrasikovFloor p α = 1 := by
  obtain ⟨l, hl_pos, hl_ge⟩ := hfloor
  have hmin_ge : ∀ M : ℕ, 1 ≤ M → l ≤ minSyracuseDensity p 1 α M := by
    intro M hM; rw [minSyracuseDensity_eq_inf' hp]
    exact Finset.le_inf' _ _ fun r hr => hl_ge M hM r hr
  have hfk := fekete_supermult_tendsto_iSup hp hp_odd hα fun M hM => hl_pos.trans_le (hmin_ge M hM)
  have hbdd : BddAbove (Set.range fun M : {M : ℕ // 1 ≤ M} =>
      (minSyracuseDensity p 1 α M.1) ^ ((1 : ℝ) / (M.1 : ℝ))) := by
    refine ⟨1, ?_⟩; rintro _ ⟨M, rfl⟩
    exact Real.rpow_le_one (minSyracuseDensity_nonneg hp hα)
      (minSyracuseDensity_le_one hp hp_odd (by
        intro h; have := Int.le_of_dvd (by norm_num) h; have := hp.two_le; omega) hα) (by positivity)
  have ht_l : Tendsto (fun M : ℕ => l ^ ((1 : ℝ) / (M : ℝ))) atTop (nhds 1) := by
    have hc := (Real.continuousAt_const_rpow hl_pos.ne').tendsto.comp
      tendsto_one_div_atTop_nhds_zero_nat
    rwa [Real.rpow_zero] at hc
  have hle_ev : ∀ᶠ M : ℕ in atTop, l ^ ((1 : ℝ) / (M : ℝ)) ≤ feketeKrasikovFloor p α := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    exact (Real.rpow_le_rpow hl_pos.le (hmin_ge M hM) (by positivity)).trans (le_ciSup hbdd ⟨M, hM⟩)
  linarith [hfk.2.1, le_of_tendsto_of_tendsto ht_l tendsto_const_nhds hle_ev]

/-! ## Section 6: Explicit Non-Vacuity Witnesses -/

/-- Non-vacuity witness: `α = 1 / 2` lies strictly in the subcritical regime `α < α_crit`. -/
example : (1 / 2 : ℝ) < syracuseAlphaCrit ∧ 3 < syracuseGamma (1 / 2) :=
  subcritical_half_band (1 / 2) (by norm_num) le_rfl

/-- Non-vacuity witness for `shell_r_inf_uniform_floor` (`4`-element shell, `R = 2, ε = 1/4, δ = 1/2`). -/
example :
    0 < (1 - (2 : ℝ) * (1 / 4)) * (1 / 2) ∧
      (1 - (2 : ℝ) * (1 / 4)) * (1 / 2) ≤
        ∑ x ∈ (Finset.range 4), (if x = 0 then (1 / 2 : ℝ) else 1 / 6) *
          (if x = 0 then (0 : ℝ) else 1 / 2) :=
  shell_r_inf_uniform_floor (Finset.range 4) {1, 2, 3}
    (fun x => if x = 0 then (1 / 2 : ℝ) else 1 / 6) (fun x => if x = 0 then (0 : ℝ) else 1 / 2)
    2 (1 / 4) (1 / 2) ⟨0, by decide⟩ (by decide)
    (fun x _ => by split_ifs <;> norm_num) (by simp [Finset.sum_range_succ]; norm_num)
    (fun x _ => by split_ifs <;> norm_num) (fun x _ => by split_ifs <;> norm_num)
    (fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl | rfl <;> norm_num)
    (by rw [show Finset.range 4 \ ({1, 2, 3} : Finset ℕ) = {0} by decide]; norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Non-vacuity witness for `shell_r2_cs_uniform_floor` (`4`-element shell, `C = 4/3, ε = 1/4, δ = 1/2`). -/
example :
    0 < (1 - Real.sqrt ((4 / 3 : ℝ) * (1 / 4))) * (1 / 2) ∧
      (1 - Real.sqrt ((4 / 3 : ℝ) * (1 / 4))) * (1 / 2) ≤
        ∑ x ∈ (Finset.range 4), (if x = 0 then (1 / 2 : ℝ) else 1 / 6) *
          (if x = 0 then (0 : ℝ) else 1 / 2) :=
  shell_r2_cs_uniform_floor (Finset.range 4) {1, 2, 3}
    (fun x => if x = 0 then (1 / 2 : ℝ) else 1 / 6) (fun x => if x = 0 then (0 : ℝ) else 1 / 2)
    (4 / 3) (1 / 4) (1 / 2) ⟨0, by decide⟩ (by decide)
    (fun x _ => by split_ifs <;> norm_num) (by simp [Finset.sum_range_succ]; norm_num)
    (by simp [Finset.sum_range_succ]; norm_num) (fun x _ => by split_ifs <;> norm_num)
    (fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl | rfl <;> norm_num)
    (by rw [show Finset.range 4 \ ({1, 2, 3} : Finset ℕ) = {0} by decide]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end CollatzAnalytic

/- APAF Bioinformatics | SyracuseMinEntropyTransitionBase.lean | Approved | 2026-12-31 -/
