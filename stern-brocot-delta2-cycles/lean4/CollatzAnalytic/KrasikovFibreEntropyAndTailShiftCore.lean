/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovAffineCarryRotationAndPoleNoGoCore

/-!
# Fibre Word Entropy, Short-Sum Floor & Non-Wieferich Tail-Shift Carry Bounds (`SB #688`)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; zero legacy `#613`/`#614`/`#689` hub imports)
formalisation of the `SB #688` Side-A blueprint (`DE-0517`):
1. `fibre_word_entropy_and_smin_floor`: exact `H(V | X_L = u)` and `w_max(u)` identities,
   short-sum floor `S_min(u) ≥ L * σ_*(p, q) + log((p - 1) / (p * H_L(u))) / log(1 / q)`,
   and phase equivalence `1 / (1 - q) > σ_*(p, q) ↔ s_sim(p, q) > 1`.
   (`u ∈ coprimeModP p L` is kept in the signature to match the `DE-0517` domain statement.)
2. `non_wieferich_tail_shift_carry_bounds`: for every odd prime `p ≥ 3` with
   `v_p(2^o - 1) = 1` (`o = ord_p(2)`, `ρ = q^o`), proves the conditional law of `c_L mod p`
   given `X_L = u` is a convex mixture of affine permutations of `π_j(p, ρ) = (1 - ρ) ρ^j / (1 - ρ^p)`,
   yielding `w_max(u) ≤ 1 - ρ`, `max_c P(c_L = c | X_L = u) ≤ (1 - ρ) / (1 - ρ^p)`,
   `min_y P(p ∤ (y - c_L) | X_L = u) ≥ ρ (1 - ρ^(p-1)) / (1 - ρ^p) > 0`,
   `E_2(c_L mod p | X_L = u) ≤ p ∑ π_j^2`, and `H(c_L mod p | X_L = u) ≥ H(π(p, ρ)) > 0`.
3. `krasikov_fibre_entropy_and_tail_shift_core`: principal `SB #688` bundle + `p = 3, 5` witnesses.
-/

namespace CollatzAnalytic.KrasikovFibreEntropyAndTailShiftCore

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase
open CollatzAnalytic.KrasikovOdometerShellAndHenselOverlapBase
open CollatzAnalytic.KrasikovAffineCarryRotationAndPoleNoGoCore

/-! ## 1. Definitions & Word-Law Identities -/

def fibreCondProb (p : ℕ) (q : ℝ) (L u : ℕ) (v : Fin L → ℕ) : ℝ :=
  if syrPrefixVal p L L v = u then wordProb q v / syrProb p q L u else 0
def fibreCondExpSum (p : ℕ) (q : ℝ) (L u : ℕ) : ℝ :=
  ∑' v : Fin L → ℕ, fibreCondProb p q L u v * (wordSum v : ℝ)
def fibreWordEntropy (p : ℕ) (q : ℝ) (L u : ℕ) : ℝ :=
  ∑' v : Fin L → ℕ, -(fibreCondProb p q L u v * Real.log (fibreCondProb p q L u v))
def sigmaStar (p : ℕ) (q : ℝ) : ℝ := 1 + Real.log ((p : ℝ) * (1 - q)) / Real.log (1 / q)
def sSim (p : ℕ) (q : ℝ) : ℝ := (-Real.log (1 - q) + (q / (1 - q)) * Real.log (1 / q)) / Real.log (p : ℝ)
def fibreSMin (p L u : ℕ) : ℕ :=
  if h : ∃ s : ℕ, ∃ v : Fin L → ℕ, syrPrefixVal p L L v = u ∧ wordSum v = s then Nat.find h else 0
def fibreWMax (p : ℕ) (q : ℝ) (L u : ℕ) : ℝ :=
  (((p : ℝ) - 1) / (p : ℝ)) * (((p : ℝ) * (1 - q)) ^ L * q ^ (fibreSMin p L u - L)) / syrDensity p q L u
def piGeom (p : ℕ) (ρ : ℝ) (j : ℕ) : ℝ := (1 - ρ) * ρ ^ j / (1 - ρ ^ p)
def piGeomEntropy (p : ℕ) (ρ : ℝ) : ℝ := ∑ j ∈ Finset.range p, -(piGeom p ρ j * Real.log (piGeom p ρ j))
def condCarryProb (p : ℕ) (q : ℝ) (L u c : ℕ) : ℝ :=
  (∑' v : Fin L → ℕ, if syrPrefixVal p L L v = u ∧ carryQuot p L 1 v = c then wordProb q v else 0) / syrProb p q L u
def condCarryE2 (p : ℕ) (q : ℝ) (L u : ℕ) : ℝ := (p : ℝ) * ∑ c ∈ Finset.range p, (condCarryProb p q L u c) ^ 2
def condCarryEntropy (p : ℕ) (q : ℝ) (L u : ℕ) : ℝ :=
  ∑ c ∈ Finset.range p, -(condCarryProb p q L u c * Real.log (condCarryProb p q L u c))
def condCarryUnitProb (p : ℕ) (q : ℝ) (L u y : ℕ) : ℝ :=
  ∑ c ∈ Finset.range p, if ¬ ((p : ℤ) ∣ ((y : ℤ) - (c : ℤ))) then condCarryProb p q L u c else 0

lemma wordSum_ge_len {L : ℕ} (v : Fin L → ℕ) : L ≤ wordSum v := by
  unfold wordSum; calc L = ∑ _j : Fin L, 1 := by simp
    _ ≤ ∑ j : Fin L, (v j + 1) := Finset.sum_le_sum fun _ _ => Nat.le_add_left 1 _

lemma wordSum_sub_eq {L : ℕ} (v : Fin L → ℕ) : wordSum v - L = ∑ j : Fin L, v j := by
  unfold wordSum; rw [Finset.sum_add_distrib]; simp

lemma wordProb_eq_sum (q : ℝ) {L : ℕ} (v : Fin L → ℕ) : wordProb q v = (1 - q) ^ L * q ^ (wordSum v - L) := by
  unfold wordProb geomStepWeight
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum, wordSum_sub_eq]

lemma wordProb_div_syrProb_eq_density {p L u : ℕ} {q : ℝ} (hp : p.Prime) (hL : 1 ≤ L) (v : Fin L → ℕ) :
    wordProb q v / syrProb p q L u =
      (((p : ℝ) - 1) / (p : ℝ)) * (((p : ℝ) * (1 - q)) ^ L * q ^ (wordSum v - L)) / syrDensity p q L u := by
  have hphi : (totientPPow p L : ℝ) = (((p : ℝ) - 1) / (p : ℝ)) * (p : ℝ) ^ L := by
    unfold totientPPow; rw [Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one, Nat.cast_pow,
      show (p : ℝ) ^ L = (p : ℝ) * (p : ℝ) ^ (L - 1) by conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']]
    field_simp [(by exact_mod_cast hp.ne_zero : (p : ℝ) ≠ 0)]
  rw [wordProb_eq_sum]; unfold syrDensity; rw [hphi, mul_pow]
  field_simp [(by exact_mod_cast hp.ne_zero : (p : ℝ) ≠ 0), (sub_pos.mpr (by exact_mod_cast hp.one_lt : (1 : ℝ) < p)).ne']

private lemma hasSum_wordProb_mul_sum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∀ L : ℕ, HasSum (fun v : Fin L → ℕ => wordProb q v * ((wordSum v - L : ℕ) : ℝ)) ((L : ℝ) * (q / (1 - q)))
  | 0 => by
      rw [show (fun v : Fin 0 → ℕ => wordProb q v * ((wordSum v - 0 : ℕ) : ℝ)) = 0 from funext fun _ => by simp [wordSum]]
      simp only [CharP.cast_eq_zero, zero_mul]; exact hasSum_zero
  | L + 1 => by
      have ih := hasSum_wordProb_mul_sum hq0 hq1 L; have hwL := hasSum_wordProb hq0 hq1 L; have hg0 := hasSum_wordProb hq0 hq1 1
      have h1 : HasSum (fun k : ℕ => (1 - q) * q ^ k * (k : ℝ)) (q / (1 - q)) := by
        have h := (hasSum_coe_mul_geometric_of_norm_lt_one (r := q) (by rwa [Real.norm_eq_abs, abs_of_nonneg hq0])).mul_left (1 - q)
        rw [show (1 - q) * (q / (1 - q) ^ 2) = q / (1 - q) by field_simp [(sub_pos.mpr hq1).ne']] at h
        exact h.congr_fun fun _ => by ring
      let e1 : (Fin 1 → ℕ) ≃ ℕ := { toFun := fun v => v 0, invFun := fun n _ => n, left_inv := fun v => funext fun i => by fin_cases i; rfl, right_inv := fun _ => rfl }
      have h1' : HasSum (fun w : Fin 1 → ℕ => wordProb q w * ((wordSum w - 1 : ℕ) : ℝ)) (q / (1 - q)) :=
        (e1.hasSum_iff.mpr h1).congr_fun fun _ => by simp [e1, wordProb, wordSum, geomStepWeight]
      have hsnA := Summable.mul_of_nonneg ih.summable hg0.summable (fun _ => mul_nonneg (wordProb_nonneg hq0 hq1.le _) (Nat.cast_nonneg _)) (fun _ => wordProb_nonneg hq0 hq1.le _)
      have hsnB := Summable.mul_of_nonneg hwL.summable h1'.summable (fun _ => wordProb_nonneg hq0 hq1.le _) (fun _ => mul_nonneg (wordProb_nonneg hq0 hq1.le _) (Nat.cast_nonneg _))
      have hA : HasSum (fun pr : (Fin L → ℕ) × (Fin 1 → ℕ) => (wordProb q pr.1 * ((wordSum pr.1 - L : ℕ) : ℝ)) * wordProb q pr.2) ((L : ℝ) * (q / (1 - q))) :=
        (by rw [← Summable.tsum_mul_tsum ih.summable hg0.summable hsnA, ih.tsum_eq, hg0.tsum_eq, mul_one] : (∑' pr, _) = _) ▸ hsnA.hasSum
      have hB : HasSum (fun pr : (Fin L → ℕ) × (Fin 1 → ℕ) => wordProb q pr.1 * (wordProb q pr.2 * ((wordSum pr.2 - 1 : ℕ) : ℝ))) (q / (1 - q)) :=
        (by rw [← Summable.tsum_mul_tsum hwL.summable h1'.summable hsnB, hwL.tsum_eq, h1'.tsum_eq, one_mul] : (∑' pr, _) = _) ▸ hsnB.hasSum
      have hadd := hA.add hB; rw [show (L : ℝ) * (q / (1 - q)) + q / (1 - q) = ((L + 1 : ℕ) : ℝ) * (q / (1 - q)) by push_cast; ring] at hadd
      refine ((finAddSplitEquiv L 1).hasSum_iff.mpr hadd).congr_fun fun v => ?_
      have hwp : wordProb q v = wordProb q (finAddSplitEquiv L 1 v).1 * wordProb q (finAddSplitEquiv L 1 v).2 := by
        have h := wordProb_append q (finAddSplitEquiv L 1 v).1 (finAddSplitEquiv L 1 v).2
        rw [show Fin.append (finAddSplitEquiv L 1 v).1 (finAddSplitEquiv L 1 v).2 = v from (finAddSplitEquiv L 1).left_inv v] at h; exact h
      have hws : wordSum v - (L + 1) = (wordSum (finAddSplitEquiv L 1 v).1 - L) + (wordSum (finAddSplitEquiv L 1 v).2 - 1) := by
        rw [wordSum_sub_eq, wordSum_sub_eq, wordSum_sub_eq, Fin.sum_univ_add]; rfl
      show wordProb q v * ((wordSum v - (L + 1) : ℕ) : ℝ) = (wordProb q (finAddSplitEquiv L 1 v).1 * ((wordSum (finAddSplitEquiv L 1 v).1 - L : ℕ) : ℝ)) * wordProb q (finAddSplitEquiv L 1 v).2 +
        wordProb q (finAddSplitEquiv L 1 v).1 * (wordProb q (finAddSplitEquiv L 1 v).2 * ((wordSum (finAddSplitEquiv L 1 v).2 - 1 : ℕ) : ℝ))
      rw [hwp, hws, Nat.cast_add]; ring

private lemma summable_fibreCondProb {p L u : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : Summable (fibreCondProb p q L u) :=
  ((summable_wordProb_ite hq0 hq1 (fun v : Fin L → ℕ => syrPrefixVal p L L v = u)).div_const (syrProb p q L u)).congr
    fun v => by unfold fibreCondProb; by_cases h : syrPrefixVal p L L v = u <;> simp [h]

private lemma tsum_fibreCondProb_eq_one {p L u : ℕ} {q : ℝ} (hpos : 0 < syrProb p q L u) :
    ∑' v : Fin L → ℕ, fibreCondProb p q L u v = 1 := by
  have heq : fibreCondProb p q L u = fun v => (if syrPrefixVal p L L v = u then wordProb q v else 0) / syrProb p q L u :=
    funext fun v => by unfold fibreCondProb; by_cases h : syrPrefixVal p L L v = u <;> simp [h]
  rw [heq, tsum_div_const]; exact div_self hpos.ne'

private lemma summable_fibreCondProb_mul_sub {p L u : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun v : Fin L → ℕ => fibreCondProb p q L u v * ((wordSum v - L : ℕ) : ℝ)) := by
  have hp_nn : 0 ≤ syrProb p q L u := tsum_nonneg fun v => by split_ifs; exact wordProb_nonneg hq0 hq1.le v; exact le_rfl
  exact Summable.of_nonneg_of_le
    (fun v => mul_nonneg (by unfold fibreCondProb; split_ifs; exact div_nonneg (wordProb_nonneg hq0 hq1.le v) hp_nn; exact le_rfl) (Nat.cast_nonneg _))
    (fun v => by
      unfold fibreCondProb; by_cases h : syrPrefixVal p L L v = u
      · rw [ite_eq_left h, div_mul_eq_mul_div]
      · rw [ite_eq_right h, zero_mul]; exact div_nonneg (mul_nonneg (wordProb_nonneg hq0 hq1.le v) (Nat.cast_nonneg _)) hp_nn)
    ((hasSum_wordProb_mul_sum hq0 hq1 L).summable.div_const _)

private lemma exists_fibre_of_prob_pos {p L u : ℕ} {q : ℝ} (hpos : 0 < syrProb p q L u) :
    ∃ s : ℕ, ∃ v : Fin L → ℕ, syrPrefixVal p L L v = u ∧ wordSum v = s := by
  by_contra hne; have hz : syrProb p q L u = 0 := (tsum_congr fun v => ite_eq_right fun hv => hne ⟨wordSum v, v, hv, rfl⟩).trans tsum_zero; linarith

/-! ## 2. Theorem 1: `fibre_word_entropy_and_smin_floor` -/

/-- **Theorem 1 (`fibre_word_entropy_and_smin_floor`, `SB #688`):** -/
theorem fibre_word_entropy_and_smin_floor {p L u : ℕ} {q : ℝ}
    (hp : p.Prime) (hL : 1 ≤ L) (hq0 : 0 < q) (hq1 : q < 1) (_hu : u ∈ coprimeModP p L) (hpos : 0 < syrProb p q L u) :
    fibreWordEntropy p q L u = Real.log (syrDensity p q L u) - Real.log (((p : ℝ) - 1) / (p : ℝ)) +
        (L : ℝ) * Real.log (1 / ((p : ℝ) * (1 - q))) + (fibreCondExpSum p q L u - (L : ℝ)) * Real.log (1 / q) ∧
    (∀ v : Fin L → ℕ, syrPrefixVal p L L v = u → fibreCondProb p q L u v ≤ fibreWMax p q L u) ∧
    (∃ v : Fin L → ℕ, syrPrefixVal p L L v = u ∧ wordSum v = fibreSMin p L u ∧ fibreCondProb p q L u v = fibreWMax p q L u) ∧
    (L : ℝ) * sigmaStar p q + Real.log ((((p : ℝ) - 1) / (p : ℝ)) / syrDensity p q L u) / Real.log (1 / q) ≤ (fibreSMin p L u : ℝ) ∧
    (1 / (1 - q) > sigmaStar p q ↔ sSim p q > 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hq_sub_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hH_pos : 0 < syrDensity p q L u := mul_pos (Nat.cast_pos.mpr (totientPPow_pos hp)) hpos
  have hlog_invq_pos : 0 < Real.log (1 / q) := Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hq0).mpr hq1)
  have hlog_p_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hc_pos : 0 < ((p : ℝ) - 1) / (p : ℝ) := div_pos (sub_pos.mpr (by exact_mod_cast hp.one_lt)) hp_pos
  have hA_pos : 0 < (p : ℝ) * (1 - q) := mul_pos hp_pos hq_sub_pos
  set C : ℝ := Real.log (syrDensity p q L u) - Real.log (((p : ℝ) - 1) / (p : ℝ)) + (L : ℝ) * Real.log (1 / ((p : ℝ) * (1 - q)))
  have hpt : ∀ v : Fin L → ℕ, -(fibreCondProb p q L u v * Real.log (fibreCondProb p q L u v)) =
      fibreCondProb p q L u v * C + fibreCondProb p q L u v * ((wordSum v - L : ℕ) : ℝ) * Real.log (1 / q) := fun v => by
    unfold fibreCondProb; by_cases hv : syrPrefixVal p L L v = u
    · rw [ite_eq_left hv]; set w := wordProb q v / syrProb p q L u
      have hpos_num : 0 < ((p : ℝ) * (1 - q)) ^ L * q ^ (wordSum v - L) := mul_pos (pow_pos hA_pos L) (pow_pos hq0 _)
      have hlog : -Real.log w = C + ((wordSum v - L : ℕ) : ℝ) * Real.log (1 / q) := by
        rw [show w = _ from wordProb_div_syrProb_eq_density hp hL v, Real.log_div (mul_pos hc_pos hpos_num).ne' hH_pos.ne',
            Real.log_mul hc_pos.ne' hpos_num.ne', Real.log_mul (pow_pos hA_pos L).ne' (pow_pos hq0 _).ne', Real.log_pow, Real.log_pow]
        dsimp only [C]; rw [one_div, Real.log_inv, one_div, Real.log_inv]; ring
      rw [show -(w * Real.log w) = w * (-Real.log w) by ring, hlog]; ring
    · rw [ite_eq_right hv]; simp
  have hsum_exp : fibreCondExpSum p q L u - (L : ℝ) = ∑' v : Fin L → ℕ, fibreCondProb p q L u v * ((wordSum v - L : ℕ) : ℝ) := by
    unfold fibreCondExpSum
    have heq : (fun v : Fin L → ℕ => fibreCondProb p q L u v * (wordSum v : ℝ)) =
        fun v => fibreCondProb p q L u v * ((wordSum v - L : ℕ) : ℝ) + fibreCondProb p q L u v * (L : ℝ) := funext fun v => by
      rw [show (wordSum v : ℝ) = ((wordSum v - L : ℕ) : ℝ) + (L : ℝ) by rw [Nat.cast_sub (wordSum_ge_len v)]; ring]; ring
    rw [heq, Summable.tsum_add (summable_fibreCondProb_mul_sub hq0.le hq1) ((summable_fibreCondProb hq0.le hq1).mul_right (L : ℝ)),
      tsum_mul_right, tsum_fibreCondProb_eq_one hpos, one_mul]; ring
  have hH_eq : fibreWordEntropy p q L u = C + (fibreCondExpSum p q L u - (L : ℝ)) * Real.log (1 / q) := by
    unfold fibreWordEntropy
    rw [tsum_congr hpt, Summable.tsum_add ((summable_fibreCondProb hq0.le hq1).mul_right C)
        ((summable_fibreCondProb_mul_sub hq0.le hq1).mul_right (Real.log (1 / q))),
      tsum_mul_right, tsum_fibreCondProb_eq_one hpos, one_mul, tsum_mul_right, ← hsum_exp]
  have hex := exists_fibre_of_prob_pos hpos; have hsmin_eq : fibreSMin p L u = Nat.find hex := dite_eq_left hex
  obtain ⟨vMin, hvMin_u, hvMin_s⟩ := Nat.find_spec hex
  have hwmax_le : ∀ v : Fin L → ℕ, syrPrefixVal p L L v = u → fibreCondProb p q L u v ≤ fibreWMax p q L u := fun v hv => by
    unfold fibreCondProb fibreWMax; rw [ite_eq_left hv, wordProb_div_syrProb_eq_density hp hL v]
    have hle_s : fibreSMin p L u ≤ wordSum v := by rw [hsmin_eq]; exact Nat.find_min' hex ⟨v, hv, rfl⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le (Nat.sub_le_sub_right hle_s L)) (pow_nonneg hA_pos.le L)) hc_pos.le) hH_pos.le
  have hwmax_att : fibreCondProb p q L u vMin = fibreWMax p q L u := by
    unfold fibreCondProb fibreWMax; rw [ite_eq_left hvMin_u, wordProb_div_syrProb_eq_density hp hL, hvMin_s, hsmin_eq]
  have hwmax_le1 : fibreWMax p q L u ≤ 1 := by
    rw [← hwmax_att, ← tsum_fibreCondProb_eq_one hpos]
    exact Summable.le_tsum (summable_fibreCondProb hq0.le hq1) vMin fun v _ => by
      unfold fibreCondProb; split_ifs; exact div_nonneg (wordProb_nonneg hq0.le hq1.le v) hpos.le; exact le_rfl
  have hsmin_floor : (L : ℝ) * sigmaStar p q + Real.log ((((p : ℝ) - 1) / (p : ℝ)) / syrDensity p q L u) / Real.log (1 / q) ≤ (fibreSMin p L u : ℝ) := by
    have hnum_pos : 0 < (((p : ℝ) - 1) / (p : ℝ)) * (((p : ℝ) * (1 - q)) ^ L * q ^ (fibreSMin p L u - L)) :=
      mul_pos hc_pos (mul_pos (pow_pos hA_pos L) (pow_pos hq0 _))
    have hlog := Real.log_le_log (div_pos hnum_pos hH_pos) hwmax_le1
    rw [Real.log_one, Real.log_div hnum_pos.ne' hH_pos.ne', Real.log_mul hc_pos.ne' (mul_pos (pow_pos hA_pos L) (pow_pos hq0 _)).ne',
        Real.log_mul (pow_pos hA_pos L).ne' (pow_pos hq0 _).ne', Real.log_pow, Real.log_pow,
        Nat.cast_sub (by rw [hsmin_eq, ← hvMin_s]; exact wordSum_ge_len vMin),
        show Real.log q = -Real.log (1 / q) by rw [one_div, Real.log_inv, neg_neg]] at hlog
    refine le_of_mul_le_mul_right ?_ hlog_invq_pos
    unfold sigmaStar; rw [Real.log_div hc_pos.ne' hH_pos.ne']; field_simp [hlog_invq_pos.ne']; linarith
  have hphase : 1 / (1 - q) > sigmaStar p q ↔ sSim p q > 1 := by
    have hkey : (1 / (1 - q) - sigmaStar p q) * Real.log (1 / q) = (sSim p q - 1) * Real.log (p : ℝ) := by
      unfold sigmaStar sSim; field_simp [hq_sub_pos.ne', hlog_invq_pos.ne', hlog_p_pos.ne']
      rw [mul_comm (1 - q) (p : ℝ), Real.log_mul hp_pos.ne' hq_sub_pos.ne']; ring
    exact ⟨fun h => by linarith [pos_of_mul_pos_left (hkey ▸ mul_pos (sub_pos.mpr h) hlog_invq_pos) hlog_p_pos.le],
           fun h => by linarith [pos_of_mul_pos_left (hkey.symm ▸ mul_pos (sub_pos.mpr h) hlog_p_pos) hlog_invq_pos.le]⟩
  exact ⟨hH_eq, hwmax_le, ⟨vMin, hvMin_u, by rw [hvMin_s, hsmin_eq], hwmax_att⟩, hsmin_floor, hphase⟩

/-! ## 3. Non-Wieferich Last-Digit Tail-Shift Mechanics -/

def shiftLast (L o k : ℕ) (hL : 1 ≤ L) (v : Fin L → ℕ) : Fin L → ℕ :=
  Function.update v ⟨L - 1, by omega⟩ (v ⟨L - 1, by omega⟩ + k * o)
def baseLast (L o : ℕ) (hL : 1 ≤ L) (v : Fin L → ℕ) : Fin L → ℕ :=
  Function.update v ⟨L - 1, by omega⟩ (v ⟨L - 1, by omega⟩ % o)
def carryDeltaZMod (p m L : ℕ) (v : Fin L → ℕ) : ZMod p := -((m : ZMod p) * ((2 : ZMod p) ^ prefSum v (L - 1))⁻¹)
private abbrev BaseOrbit (L o : ℕ) (hL : 1 ≤ L) : Type := {v₀ : Fin L → ℕ // v₀ ⟨L - 1, by omega⟩ < o}

lemma shiftLast_baseLast {L o : ℕ} (hL : 1 ≤ L) (v : Fin L → ℕ) :
    shiftLast L o (v ⟨L - 1, by omega⟩ / o) hL (baseLast L o hL v) = v := by
  ext i; unfold shiftLast baseLast; by_cases hi : i = ⟨L - 1, by omega⟩
  · subst hi; simp only [Function.update_self]; rw [mul_comm, Nat.mod_add_div]
  · simp [Function.update_of_ne hi]

lemma baseLast_shiftLast {L o k : ℕ} (hL : 1 ≤ L) {v₀ : Fin L → ℕ} (hv₀ : v₀ ⟨L - 1, by omega⟩ < o) :
    baseLast L o hL (shiftLast L o k hL v₀) = v₀ := by
  ext i; unfold shiftLast baseLast; by_cases hi : i = ⟨L - 1, by omega⟩
  · subst hi; simp only [Function.update_self, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv₀]
  · simp [Function.update_of_ne hi]

lemma shiftLast_div_eq {L o k : ℕ} (hL : 1 ≤ L) (ho : 0 < o) {v₀ : Fin L → ℕ} (hv₀ : v₀ ⟨L - 1, by omega⟩ < o) :
    shiftLast L o k hL v₀ ⟨L - 1, by omega⟩ / o = k := by
  unfold shiftLast; simp only [Function.update_self]; rw [Nat.add_mul_div_right _ _ ho, Nat.div_eq_of_lt hv₀, zero_add]

private def splitLastEquiv (L o : ℕ) (hL : 1 ≤ L) (ho : 0 < o) : BaseOrbit L o hL × ℕ ≃ (Fin L → ℕ) := {
  toFun := fun pr => shiftLast L o pr.2 hL pr.1.1,
  invFun := fun v => (⟨baseLast L o hL v, by unfold baseLast; simp only [Function.update_self]; exact Nat.mod_lt _ ho⟩, v ⟨L - 1, by omega⟩ / o),
  left_inv := fun ⟨⟨_, hv₀⟩, _⟩ => Prod.ext (Subtype.ext (baseLast_shiftLast hL hv₀)) (shiftLast_div_eq hL ho hv₀),
  right_inv := fun v => shiftLast_baseLast hL v }

private lemma prefSum_shiftLast_lt {L o k : ℕ} (hL : 1 ≤ L) (v : Fin L → ℕ) {j : ℕ} (hj : j < L - 1) :
    prefSum (shiftLast L o k hL v) j = prefSum v j :=
  Finset.sum_congr rfl fun i _ => by
    by_cases hle : i.val ≤ j
    · simp [hle, shiftLast, Function.update_of_ne (show i ≠ ⟨L - 1, by omega⟩ from fun h => by have hv : i.val = L - 1 := congrArg Fin.val h; omega)]
    · simp [hle]

private lemma prefSum_shiftLast_last {L o k : ℕ} (hL : 1 ≤ L) (v : Fin L → ℕ) :
    prefSum (shiftLast L o k hL v) (L - 1) = prefSum v (L - 1) + k * o := by
  let idx : Fin L := ⟨L - 1, by omega⟩; unfold prefSum shiftLast
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx), ← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
  have hrest : ∑ x ∈ Finset.univ.erase idx, (if x.val ≤ L - 1 then Function.update v idx (v idx + k * o) x + 1 else 0) =
      ∑ x ∈ Finset.univ.erase idx, (if x.val ≤ L - 1 then v x + 1 else 0) :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  simp only [idx, Function.update_self, le_refl, ↓reduceIte, hrest]; omega

private lemma wordProb_shiftLast (q : ℝ) {L o k : ℕ} (hL : 1 ≤ L) (v : Fin L → ℕ) :
    wordProb q (shiftLast L o k hL v) = wordProb q v * (q ^ o) ^ k := by
  let idx : Fin L := ⟨L - 1, by omega⟩; rw [wordProb_eq_sum, wordProb_eq_sum]
  have hsum : wordSum (shiftLast L o k hL v) - L = (wordSum v - L) + k * o := by
    rw [wordSum_sub_eq, wordSum_sub_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ idx), ← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
    unfold shiftLast; have hrest : ∑ x ∈ Finset.univ.erase idx, Function.update v idx (v idx + k * o) x = ∑ x ∈ Finset.univ.erase idx, v x :=
      Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
    simp only [idx, Function.update_self, hrest]; omega
  rw [hsum, pow_add, ← pow_mul, mul_comm o k]; ring

private lemma two_pow_ord_modEq_one (p : ℕ) : (2 : ℤ) ^ orderOf (2 : ZMod p) ≡ 1 [ZMOD (p : ℤ)] :=
  (ZMod.intCast_eq_intCast_iff _ _ p).mp (by push_cast; exact pow_orderOf_eq_one (2 : ZMod p))

private lemma pow_one_add_mul_modEq {p m : ℤ} : ∀ k : ℕ, (1 + p * m) ^ k ≡ 1 + (k : ℤ) * p * m [ZMOD p ^ 2]
  | 0 => by simp [Int.ModEq]
  | k + 1 => by
      have hmul := (pow_one_add_mul_modEq (p := p) (m := m) k).mul_right (1 + p * m); rw [← pow_succ] at hmul
      exact hmul.trans (Int.modEq_iff_dvd.mpr ⟨-((k : ℤ) * m ^ 2), by push_cast; ring⟩)

private lemma ord_two_ge_two {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) : 2 ≤ orderOf (2 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hne0 : (2 : ZMod p) ≠ 0 := fun h => by
    have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)); have := hp.two_le; omega
  have hpos := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨p - 1, Nat.sub_pos_of_lt hp.one_lt, ZMod.pow_card_sub_one_eq_one hne0⟩)
  have hne1 : orderOf (2 : ZMod p) ≠ 1 := fun h1 => hp.not_dvd_one ((ZMod.natCast_eq_zero_iff 1 p).mp (by
    have hsub := congrArg (fun x : ZMod p => x - 1) (by simpa [h1] using pow_orderOf_eq_one (2 : ZMod p) : (2 : ZMod p) = 1); norm_num at hsub))
  omega

private lemma one_mem_cop {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : (1 : ℕ) ∈ coprimeModP p k :=
  coprimeModP_mem_iff.mpr ⟨Nat.one_lt_pow (by omega) hp.one_lt, by rw [Nat.mod_eq_of_lt hp.one_lt]; exact one_ne_zero⟩

lemma syrPrefixVal_shiftLast_eq {p L k : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hL : 1 ≤ L) (v : Fin L → ℕ) :
    syrPrefixVal p L L (shiftLast L (orderOf (2 : ZMod p)) k hL v) = syrPrefixVal p L L v := by
  set o := orderOf (2 : ZMod p); let idx : Fin L := ⟨L - 1, by omega⟩; have h1L := one_mem_cop hp hL
  have hdiff : (syrPrefixVal p L L (shiftLast L o k hL v) : ℤ) ≡ (syrPrefixVal p L L v : ℤ) [ZMOD (p : ℤ) ^ L] := by
    refine (syrPrefixVal_modEq_sum _).trans ((?_ : _ ≡ _ [ZMOD _]).trans (syrPrefixVal_modEq_sum _).symm)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx), ← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
    have hrest : ∑ j ∈ Finset.univ.erase idx, (p : ℤ) ^ j.val * (div2PowP p L (prefSum (shiftLast L o k hL v) j.val) 1 : ℤ) =
        ∑ j ∈ Finset.univ.erase idx, (p : ℤ) ^ j.val * (div2PowP p L (prefSum v j.val) 1 : ℤ) :=
      Finset.sum_congr rfl fun j hj => by rw [prefSum_shiftLast_lt hL v (by have := j.isLt; have hne : j.val ≠ L - 1 := fun h => Finset.ne_of_mem_erase hj (Fin.ext h); omega)]
    rw [hrest, show idx.val = L - 1 from rfl, prefSum_shiftLast_last hL v]
    have h2ko : (2 : ℤ) ^ (k * o) ≡ 1 [ZMOD (p : ℤ)] := by rw [mul_comm, pow_mul]; simpa only [one_pow] using (two_pow_ord_modEq_one p).pow k
    have ha : (2 : ℤ) ^ (prefSum v (L - 1) + k * o) * (div2PowP p L (prefSum v (L - 1) + k * o) 1 : ℤ) ≡ 1 [ZMOD (p : ℤ)] := by
      simpa only [Nat.cast_pow, Nat.cast_one] using (div2PowP_modEq_mul_two_pow hp hp_odd (j := prefSum v (L - 1) + k * o) h1L).of_dvd (dvd_pow_self (p : ℤ) (by omega))
    have hb : (2 : ℤ) ^ (prefSum v (L - 1)) * (div2PowP p L (prefSum v (L - 1)) 1 : ℤ) ≡ 1 [ZMOD (p : ℤ)] := by
      simpa only [Nat.cast_pow, Nat.cast_one] using (div2PowP_modEq_mul_two_pow hp hp_odd (j := prefSum v (L - 1)) h1L).of_dvd (dvd_pow_self (p : ℤ) (by omega))
    have hcancel : (div2PowP p L (prefSum v (L - 1) + k * o) 1 : ℤ) ≡ (div2PowP p L (prefSum v (L - 1)) 1 : ℤ) [ZMOD (p : ℤ)] := by
      rw [pow_add] at ha
      rcases Int.modEq_iff_dvd.mp ((by simpa only [mul_one] using (((h2ko.symm.mul_left ((2 : ℤ) ^ prefSum v (L - 1))).mul_right _).trans ha) : _ ≡ 1 [ZMOD (p : ℤ)]).trans hb.symm) with ⟨q, hq⟩
      have hcop : IsCoprime (p : ℤ) ((2 : ℤ) ^ prefSum v (L - 1)) := by
        simpa only [pow_one, Nat.cast_pow] using coprime_p_pow_two_pow (p := p) (a := 1) (b := prefSum v (L - 1)) hp_odd
      exact Int.modEq_iff_dvd.mpr (hcop.dvd_of_dvd_mul_left ⟨q, by linarith⟩)
    rcases Int.modEq_iff_dvd.mp hcancel with ⟨q, hq⟩
    exact Int.modEq_iff_dvd.mpr ⟨q, by
      rw [show (p : ℤ) ^ L = (p : ℤ) ^ (L - 1) * (p : ℤ) by conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ]]
      linear_combination (p : ℤ) ^ (L - 1) * hq⟩
  rcases Int.modEq_iff_dvd.mp hdiff with ⟨q, hq⟩
  have h1 : (syrPrefixVal p L L (shiftLast L o k hL v) : ℤ) < (p : ℤ) ^ L := by exact_mod_cast syrPrefixVal_lt_pow hp (shiftLast L o k hL v) (M := L)
  have h2 : (syrPrefixVal p L L v : ℤ) < (p : ℤ) ^ L := by exact_mod_cast syrPrefixVal_lt_pow hp v (M := L)
  have hpL : (0 : ℤ) < (p : ℤ) ^ L := pow_pos (by exact_mod_cast hp.pos) L
  have hq0 : q = 0 := by
    by_contra hne; have := Int.one_le_abs hne
    have hlt : |(syrPrefixVal p L L v : ℤ) - (syrPrefixVal p L L (shiftLast L o k hL v) : ℤ)| < (p : ℤ) ^ L := by
      rw [abs_lt]; constructor <;> linarith [Nat.cast_nonneg (α := ℤ) (syrPrefixVal p L L v), Nat.cast_nonneg (α := ℤ) (syrPrefixVal p L L (shiftLast L o k hL v))]
    rw [hq, abs_mul, abs_of_pos hpL] at hlt; nlinarith
  subst hq0; omega

lemma carryDeltaZMod_ne_zero {p m L : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hm_nd : ¬ (p ∣ m)) (v : Fin L → ℕ) :
    carryDeltaZMod p m L v ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩; unfold carryDeltaZMod
  have h2 : (2 : ZMod p) ≠ 0 := fun h => by
    have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)); have := hp.two_le; omega
  exact neg_ne_zero.mpr (mul_ne_zero (fun h => hm_nd ((ZMod.natCast_eq_zero_iff m p).mp h)) (inv_ne_zero (pow_ne_zero _ h2)))

lemma carryQuot_shiftLast_zmod {p m L k : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hL : 1 ≤ L)
    (hm_eq : (2 : ℤ) ^ orderOf (2 : ZMod p) = 1 + (p : ℤ) * (m : ℤ)) (v : Fin L → ℕ) :
    (carryQuot p L 1 (shiftLast L (orderOf (2 : ZMod p)) k hL v) : ZMod p) =
      (carryQuot p L 1 v : ZMod p) + (k : ZMod p) * carryDeltaZMod p m L v := by
  set o := orderOf (2 : ZMod p); set S := prefSum v (L - 1); let idx : Fin L := ⟨L - 1, by omega⟩
  have h1L1 := one_mem_cop hp (show 1 ≤ L + 1 by omega)
  have hfull : (p : ℤ) ^ L * ((carryQuot p L 1 (shiftLast L o k hL v) : ℤ) - (carryQuot p L 1 v : ℤ)) ≡
      (p : ℤ) ^ (L - 1) * ((div2PowP p (L + 1) (S + k * o) 1 : ℤ) - (div2PowP p (L + 1) S 1 : ℤ)) [ZMOD (p : ℤ) ^ (L + 1)] := by
    have hsp1 : (syrPrefixVal p (L + 1) L (shiftLast L o k hL v) : ℤ) = (syrPrefixVal p L L v : ℤ) + (p : ℤ) ^ L * (carryQuot p L 1 (shiftLast L o k hL v) : ℤ) := by
      have h := syrPrefixVal_split_eq hp hp_odd hL (shiftLast L o k hL v) (d := 1); rw [syrPrefixVal_shiftLast_eq hp hp_odd hL v] at h; exact_mod_cast h
    have hsp2 : (syrPrefixVal p (L + 1) L v : ℤ) = (syrPrefixVal p L L v : ℤ) + (p : ℤ) ^ L * (carryQuot p L 1 v : ℤ) := by exact_mod_cast syrPrefixVal_split_eq hp hp_odd hL v (d := 1)
    rw [show (p : ℤ) ^ L * ((carryQuot p L 1 (shiftLast L o k hL v) : ℤ) - (carryQuot p L 1 v : ℤ)) = (syrPrefixVal p (L + 1) L (shiftLast L o k hL v) : ℤ) - (syrPrefixVal p (L + 1) L v : ℤ) by linarith]
    have hsub := (syrPrefixVal_modEq_sum (p := p) (M := L + 1) (shiftLast L o k hL v)).sub (syrPrefixVal_modEq_sum (p := p) (M := L + 1) v)
    have hsum_eq : (∑ j : Fin L, (p : ℤ) ^ j.val * (div2PowP p (L + 1) (prefSum (shiftLast L o k hL v) j.val) 1 : ℤ)) -
        (∑ j : Fin L, (p : ℤ) ^ j.val * (div2PowP p (L + 1) (prefSum v j.val) 1 : ℤ)) = (p : ℤ) ^ (L - 1) * ((div2PowP p (L + 1) (S + k * o) 1 : ℤ) - (div2PowP p (L + 1) S 1 : ℤ)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx), ← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
      have hrest : ∑ j ∈ Finset.univ.erase idx, (p : ℤ) ^ j.val * (div2PowP p (L + 1) (prefSum (shiftLast L o k hL v) j.val) 1 : ℤ) =
          ∑ j ∈ Finset.univ.erase idx, (p : ℤ) ^ j.val * (div2PowP p (L + 1) (prefSum v j.val) 1 : ℤ) :=
        Finset.sum_congr rfl fun j hj => by rw [prefSum_shiftLast_lt hL v (by have := j.isLt; have hne : j.val ≠ L - 1 := fun h => Finset.ne_of_mem_erase hj (Fin.ext h); omega)]
      rw [hrest, show idx.val = L - 1 from rfl, prefSum_shiftLast_last hL v]; ring
    exact hsum_eq ▸ hsub
  have hc_p2 : (p : ℤ) * ((carryQuot p L 1 (shiftLast L o k hL v) : ℤ) - (carryQuot p L 1 v : ℤ)) ≡
      (div2PowP p (L + 1) (S + k * o) 1 : ℤ) - (div2PowP p (L + 1) S 1 : ℤ) [ZMOD (p : ℤ) ^ 2] := by
    rcases Int.modEq_iff_dvd.mp hfull with ⟨q, hq⟩
    exact Int.modEq_iff_dvd.mpr ⟨q, mul_left_cancel₀ (pow_ne_zero (L - 1) (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)) (by
      rw [show (p : ℤ) ^ L = (p : ℤ) ^ (L - 1) * (p : ℤ) by conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ],
          show (p : ℤ) ^ (L + 1) = (p : ℤ) ^ (L - 1) * (p : ℤ) ^ 2 by rw [← pow_add, show (L - 1) + 2 = L + 1 by omega]] at hq; linarith)⟩
  have ha : (2 : ℤ) ^ (S + k * o) * (div2PowP p (L + 1) (S + k * o) 1 : ℤ) ≡ 1 [ZMOD (p : ℤ) ^ 2] := by
    simpa only [Nat.cast_pow, Nat.cast_one] using (div2PowP_modEq_mul_two_pow hp hp_odd (j := S + k * o) h1L1).of_dvd (pow_dvd_pow (p : ℤ) (by omega))
  have hb : (2 : ℤ) ^ S * (div2PowP p (L + 1) S 1 : ℤ) ≡ 1 [ZMOD (p : ℤ) ^ 2] := by
    simpa only [Nat.cast_pow, Nat.cast_one] using (div2PowP_modEq_mul_two_pow hp hp_odd (j := S) h1L1).of_dvd (pow_dvd_pow (p : ℤ) (by omega))
  have h2ko_p2 : (2 : ℤ) ^ (k * o) ≡ 1 + (k : ℤ) * (p : ℤ) * (m : ℤ) [ZMOD (p : ℤ) ^ 2] := by rw [mul_comm, pow_mul, hm_eq]; exact pow_one_add_mul_modEq k
  have hrhs : (2 : ℤ) ^ (S + k * o) * ((div2PowP p (L + 1) (S + k * o) 1 : ℤ) - (div2PowP p (L + 1) S 1 : ℤ)) ≡ -(k : ℤ) * (p : ℤ) * (m : ℤ) [ZMOD (p : ℤ) ^ 2] := by
    rw [show (2 : ℤ) ^ (S + k * o) * ((div2PowP p (L + 1) (S + k * o) 1 : ℤ) - (div2PowP p (L + 1) S 1 : ℤ)) =
        (2 : ℤ) ^ (S + k * o) * (div2PowP p (L + 1) (S + k * o) 1 : ℤ) - (2 : ℤ) ^ (k * o) * ((2 : ℤ) ^ S * (div2PowP p (L + 1) S 1 : ℤ)) by rw [pow_add]; ring]
    exact (ha.sub (by simpa only [mul_one] using h2ko_p2.mul hb)).trans (Int.modEq_iff_dvd.mpr ⟨0, by ring⟩)
  have hlhs : (2 : ℤ) ^ S * (p : ℤ) * ((carryQuot p L 1 (shiftLast L o k hL v) : ℤ) - (carryQuot p L 1 v : ℤ)) ≡
      (2 : ℤ) ^ (S + k * o) * (p : ℤ) * ((carryQuot p L 1 (shiftLast L o k hL v) : ℤ) - (carryQuot p L 1 v : ℤ)) [ZMOD (p : ℤ) ^ 2] := by
    rcases Int.modEq_iff_dvd.mp (by rw [mul_comm, pow_mul]; simpa only [one_pow] using (two_pow_ord_modEq_one p).pow k : (2 : ℤ) ^ (k * o) ≡ 1 [ZMOD (p : ℤ)]) with ⟨t, ht⟩
    set d : ℤ := (carryQuot p L 1 (shiftLast L o k hL v) : ℤ) - (carryQuot p L 1 v : ℤ)
    exact Int.modEq_iff_dvd.mpr ⟨-(2 : ℤ) ^ S * t * d, by rw [pow_add]; linear_combination -(p : ℤ) * (2 : ℤ) ^ S * d * ht⟩
  have hfin_p : (2 : ℤ) ^ S * ((carryQuot p L 1 (shiftLast L o k hL v) : ℤ) - (carryQuot p L 1 v : ℤ)) ≡ -(k : ℤ) * (m : ℤ) [ZMOD (p : ℤ)] := by
    rcases Int.modEq_iff_dvd.mp ((hlhs.trans (by simpa only [mul_assoc] using hc_p2.mul_left ((2 : ℤ) ^ (S + k * o)))).trans hrhs) with ⟨q, hq⟩
    exact Int.modEq_iff_dvd.mpr ⟨q, mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) (by linarith)⟩
  have : Fact p.Prime := ⟨hp⟩; have hz := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hfin_p; push_cast at hz
  have h2S_ne : (2 : ZMod p) ^ S ≠ 0 := pow_ne_zero S fun h => by
    have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)); have := hp.two_le; omega
  have hmul := congrArg (fun x : ZMod p => ((2 : ZMod p) ^ S)⁻¹ * x) hz
  rw [← mul_assoc, inv_mul_cancel₀ h2S_ne, one_mul] at hmul; unfold carryDeltaZMod; linear_combination hmul

private lemma ts_geom_stride {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {p j : ℕ} (hp : 1 ≤ p) :
    HasSum (fun t : ℕ => ρ ^ (j + p * t)) (ρ ^ j / (1 - ρ ^ p)) := by
  have h := (hasSum_geometric_of_lt_one (pow_nonneg hρ0 p) (pow_lt_one₀ hρ0 hρ1 (by omega))).mul_left (ρ ^ j)
  rw [← div_eq_mul_inv] at h; exact h.congr_fun fun _ => by rw [pow_add, pow_mul]

private lemma tsum_eq_sum_mod {f : ℕ → ℝ} {p : ℕ} (hp : 1 ≤ p) (hs : Summable f) :
    ∑' k : ℕ, f k = ∑ j ∈ Finset.range p, ∑' t : ℕ, f (j + p * t) := by
  let e : (Fin p × ℕ) ≃ ℕ := {
    toFun := fun pr => pr.1.val + p * pr.2, invFun := fun k => (⟨k % p, Nat.mod_lt k (by omega)⟩, k / p),
    left_inv := fun ⟨j, _⟩ => Prod.ext (Fin.ext (by simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]))
      (by simp [Nat.add_mul_div_left _ _ (by omega : 0 < p), Nat.div_eq_of_lt j.isLt]),
    right_inv := fun _ => by simp [Nat.mod_add_div] }
  have hsp : Summable (fun pr : Fin p × ℕ => f (e pr)) := hs.comp_injective e.injective
  rw [← e.tsum_eq, hsp.tsum_prod' fun j => hs.comp_injective fun _ _ h => Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (Nat.add_left_cancel (by dsimp [e] at h; exact h)),
    tsum_fintype, ← Fin.sum_univ_eq_sum_range]; rfl

private lemma neg_mul_log_le_one {x : ℝ} (hx0 : 0 ≤ x) : -(x * Real.log x) ≤ 1 := by
  by_cases hx : x = 0; · simp [hx]
  · have hxp := lt_of_le_of_ne hx0 (Ne.symm hx); have hlg := Real.log_le_sub_one_of_pos (inv_pos.mpr hxp); rw [Real.log_inv] at hlg
    have := mul_le_mul_of_nonneg_left hlg hxp.le; rw [mul_sub, mul_inv_cancel₀ hxp.ne', mul_one] at this; linarith

private lemma tail_jensen_entropy_le {α f : ℕ → ℝ} (hα_nn : ∀ n, 0 ≤ α n) (hα_sum : HasSum α 1)
    (hf_nn : ∀ n, 0 ≤ f n) (hf_le1 : ∀ n, f n ≤ 1) :
    (∑' n : ℕ, α n * (-(f n * Real.log (f n)))) ≤ -((∑' n : ℕ, α n * f n) * Real.log (∑' n : ℕ, α n * f n)) := by
  have hs_f := Summable.of_nonneg_of_le (fun n => mul_nonneg (hα_nn n) (hf_nn n)) (fun n => mul_le_of_le_one_right (hα_nn n) (hf_le1 n)) hα_sum.summable
  set m := ∑' n : ℕ, α n * f n; have hm_nn : 0 ≤ m := tsum_nonneg fun n => mul_nonneg (hα_nn n) (hf_nn n)
  have hs_ent := Summable.of_nonneg_of_le (fun n => mul_nonneg (hα_nn n) (by nlinarith [hf_nn n, Real.log_nonpos (hf_nn n) (hf_le1 n)]))
    (fun n => mul_le_of_le_one_right (hα_nn n) (neg_mul_log_le_one (hf_nn n))) hα_sum.summable
  by_cases hm0 : m = 0
  · have hz : (fun n => α n * (-(f n * Real.log (f n)))) = fun _ => 0 := funext fun n => by
      rcases mul_eq_zero.mp (le_antisymm (by linarith [Summable.le_tsum hs_f n fun k _ => mul_nonneg (hα_nn k) (hf_nn k)]) (mul_nonneg (hα_nn n) (hf_nn n))) with h1 | h2 <;> simp [*]
    rw [hz, tsum_zero, hm0]; simp
  · have hm_pos := lt_of_le_of_ne hm_nn (Ne.symm hm0)
    have htan : ∀ n, α n * (-(f n * Real.log (f n))) ≤ m * α n - (Real.log m + 1) * (α n * f n) := fun n => by
      suffices -(f n * Real.log (f n)) ≤ m - (Real.log m + 1) * f n by linarith [mul_le_mul_of_nonneg_left this (hα_nn n)]
      by_cases hf0 : f n = 0; · simp [hf0]; linarith
      · have hfp := lt_of_le_of_ne (hf_nn n) (Ne.symm hf0); have hlg := Real.log_le_sub_one_of_pos (div_pos hm_pos hfp); rw [Real.log_div hm_pos.ne' hfp.ne'] at hlg
        have hm1 := mul_le_mul_of_nonneg_left hlg hfp.le; rw [mul_sub (f n) (m / f n) 1, mul_div_cancel₀ m hfp.ne', mul_one] at hm1; linarith
    have hle := Summable.tsum_le_tsum htan hs_ent ((hα_sum.summable.mul_left m).sub (hs_f.mul_left (Real.log m + 1)))
    rw [Summable.tsum_sub (hα_sum.summable.mul_left m) (hs_f.mul_left (Real.log m + 1)), tsum_mul_left, hα_sum.tsum_eq, tsum_mul_left] at hle; linarith

private lemma tail_jensen_sq_le {α f : ℕ → ℝ} (hα_nn : ∀ n, 0 ≤ α n) (hα_sum : HasSum α 1)
    (hf_nn : ∀ n, 0 ≤ f n) (hf_le1 : ∀ n, f n ≤ 1) : (∑' n : ℕ, α n * f n) ^ 2 ≤ ∑' n : ℕ, α n * (f n) ^ 2 := by
  have hs_f := Summable.of_nonneg_of_le (fun n => mul_nonneg (hα_nn n) (hf_nn n)) (fun n => mul_le_of_le_one_right (hα_nn n) (hf_le1 n)) hα_sum.summable
  have hs_f2 := Summable.of_nonneg_of_le (fun n => mul_nonneg (hα_nn n) (sq_nonneg _)) (fun n => mul_le_of_le_one_right (hα_nn n) (by nlinarith [hf_nn n, hf_le1 n])) hα_sum.summable
  set m := ∑' n : ℕ, α n * f n; have hnn : 0 ≤ ∑' n : ℕ, α n * (f n - m) ^ 2 := tsum_nonneg fun n => mul_nonneg (hα_nn n) (sq_nonneg _)
  rw [show (fun n => α n * (f n - m) ^ 2) = fun n => (α n * (f n) ^ 2 - (2 * m) * (α n * f n)) + m ^ 2 * α n from funext fun _ => by ring,
    Summable.tsum_add (hs_f2.sub (hs_f.mul_left (2 * m))) (hα_sum.summable.mul_left (m ^ 2)),
    Summable.tsum_sub hs_f2 (hs_f.mul_left (2 * m)), tsum_mul_left, tsum_mul_left, hα_sum.tsum_eq] at hnn; linarith

/-! ## 4. Theorem 2: `non_wieferich_tail_shift_carry_bounds` -/

lemma non_wieferich_exists_m {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hNW : padicValNat p (2 ^ orderOf (2 : ZMod p) - 1) = 1) :
    ∃ m : ℕ, (2 : ℤ) ^ orderOf (2 : ZMod p) = 1 + (p : ℤ) * (m : ℤ) ∧ ¬ (p ∣ m) := by
  set o := orderOf (2 : ZMod p); have hge1 : 1 ≤ 2 ^ o := Nat.one_le_pow o 2 (by decide)
  rcases (Int.natCast_dvd_natCast.mp (by rcases Int.modEq_iff_dvd.mp (two_pow_ord_modEq_one p) with ⟨t, ht⟩; exact ⟨-t, by rw [Nat.cast_sub hge1]; push_cast; linarith⟩ : (p : ℤ) ∣ ((2 ^ o - 1 : ℕ) : ℤ))) with ⟨m, hm⟩
  refine ⟨m, by have hz : ((2 ^ o - 1 : ℕ) : ℤ) = (p : ℤ) * (m : ℤ) := by exact_mod_cast hm
                rw [Nat.cast_sub hge1] at hz; push_cast at hz; linarith, fun ⟨t, ht⟩ => ?_⟩
  have hpos : 2 ^ o - 1 ≠ 0 := by have : 2 ^ 2 ≤ 2 ^ o := Nat.pow_le_pow_right (by decide) (ord_two_ge_two hp hp_odd); omega
  have h2le : 2 ≤ padicValNat p (2 ^ o - 1) := by have : Fact p.Prime := ⟨hp⟩; rw [Nat.padicValNat_def]; exact (multiplicity_dvd_iff_le hpos).mp ⟨t, by rw [hm, ht]; ring⟩
  omega

private lemma carry_bounds_of_perm_mixture {ι : Type*} [Countable ι] {p : ℕ} {ρ : ℝ} {μ : ℕ → ℝ} {α : ι → ℝ} {τ : ι → ℕ → ℕ}
    (hp : 2 ≤ p) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα_nn : ∀ i, 0 ≤ α i) (hα_sum : HasSum α 1)
    (hμ_eq : ∀ c ∈ Finset.range p, μ c = ∑' i : ι, α i * piGeom p ρ (τ i c))
    (hτ_bij : ∀ (i : ι) (g : ℕ → ℝ), ∑ c ∈ Finset.range p, g (τ i c) = ∑ j ∈ Finset.range p, g j) :
    (∀ c ∈ Finset.range p, μ c ≤ (1 - ρ) / (1 - ρ ^ p)) ∧
    (∀ y : ℕ, ρ * (1 - ρ ^ (p - 1)) / (1 - ρ ^ p) ≤ ∑ c ∈ Finset.range p, if ¬ ((p : ℤ) ∣ ((y : ℤ) - (c : ℤ))) then μ c else 0) ∧
    0 < ρ * (1 - ρ ^ (p - 1)) / (1 - ρ ^ p) ∧
    (p : ℝ) * ∑ c ∈ Finset.range p, (μ c) ^ 2 ≤ (p : ℝ) * ∑ j ∈ Finset.range p, (piGeom p ρ j) ^ 2 ∧
    piGeomEntropy p ρ ≤ ∑ c ∈ Finset.range p, -(μ c * Real.log (μ c)) ∧ 0 < piGeomEntropy p ρ := by
  have hp_pos : 0 < p := by omega
  have h1mρ := sub_pos.mpr hρ1; have h1mρp := sub_pos.mpr (pow_lt_one₀ hρ0.le hρ1 (by omega : p ≠ 0))
  have hpi_nn : ∀ j, 0 ≤ piGeom p ρ j := fun j => div_nonneg (mul_nonneg h1mρ.le (pow_nonneg hρ0.le j)) h1mρp.le
  have hpi_le0 : ∀ j, piGeom p ρ j ≤ (1 - ρ) / (1 - ρ ^ p) := fun j => div_le_div_of_nonneg_right (mul_le_of_le_one_right h1mρ.le (pow_le_one₀ hρ0.le hρ1.le)) h1mρp.le
  have hpi_le1 : ∀ j, piGeom p ρ j ≤ 1 := fun j => (hpi_le0 j).trans ((div_le_one h1mρp).mpr (by linarith [show ρ ^ p ≤ ρ by simpa only [pow_one] using pow_le_pow_of_le_one hρ0.le hρ1.le (by omega : 1 ≤ p)]))
  have hpi_sum1 : ∑ j ∈ Finset.range p, piGeom p ρ j = 1 := by unfold piGeom; rw [← Finset.sum_div, ← Finset.mul_sum, geom_sum_eq hρ1.ne]; field_simp [h1mρ.ne', h1mρp.ne', sub_ne_zero.mpr hρ1.ne]; ring
  have hs_pi : ∀ c, Summable (fun i : ι => α i * piGeom p ρ (τ i c)) := fun c => Summable.of_nonneg_of_le (fun i => mul_nonneg (hα_nn i) (hpi_nn _)) (fun i => mul_le_of_le_one_right (hα_nn i) (hpi_le1 _)) hα_sum.summable
  have hcmax : ∀ c ∈ Finset.range p, μ c ≤ (1 - ρ) / (1 - ρ ^ p) := fun c hc => by
    rw [hμ_eq c hc]; exact (Summable.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (hpi_le0 _) (hα_nn i)) (hs_pi c) (hα_sum.summable.mul_right _)).trans_eq (by rw [tsum_mul_right, hα_sum.tsum_eq, one_mul])
  have hsum1 : ∑ c ∈ Finset.range p, μ c = 1 := by rw [Finset.sum_congr rfl hμ_eq, ← Summable.tsum_finsetSum fun c _ => hs_pi c, tsum_congr fun i => by rw [← Finset.mul_sum, hτ_bij i (piGeom p ρ), hpi_sum1, mul_one], hα_sum.tsum_eq]
  have hpunit_pos : 0 < ρ * (1 - ρ ^ (p - 1)) / (1 - ρ ^ p) := div_pos (mul_pos hρ0 (sub_pos.mpr (pow_lt_one₀ hρ0.le hρ1 (by omega)))) h1mρp
  have hpunit : ∀ y : ℕ, ρ * (1 - ρ ^ (p - 1)) / (1 - ρ ^ p) ≤ ∑ c ∈ Finset.range p, if ¬ ((p : ℤ) ∣ ((y : ℤ) - (c : ℤ))) then μ c else 0 := fun y => by
    have hym := Finset.mem_range.mpr (Nat.mod_lt y hp_pos); rw [← Finset.sum_erase_add (Finset.range p) μ hym] at hsum1
    have hsplit : (∑ c ∈ Finset.range p, if ¬ ((p : ℤ) ∣ ((y : ℤ) - (c : ℤ))) then μ c else 0) = ∑ c ∈ (Finset.range p).erase (y % p), μ c := by
      rw [← Finset.add_sum_erase _ _ hym, ite_eq_right (by
        push Not; refine ⟨((y / p : ℕ) : ℤ), ?_⟩
        have hz : (y : ℤ) = ((y % p : ℕ) : ℤ) + (p : ℤ) * ((y / p : ℕ) : ℤ) := by
          have h := congrArg (Nat.cast (R := ℤ)) (Nat.mod_add_div y p).symm
          rw [Nat.cast_add, Nat.cast_mul] at h; exact h
        rw [hz]; ring), zero_add]
      exact Finset.sum_congr rfl fun c hc => ite_eq_left fun ⟨t, ht⟩ => Finset.ne_of_mem_erase hc (by
        have h := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ⟨-t, by linarith⟩ : (y : ℤ) ≡ (c : ℤ) [ZMOD (p : ℤ)])
        change y % p = c % p at h; rw [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_of_mem_erase hc))] at h; exact h.symm)
    have hpow_eq : ρ * ρ ^ (p - 1) = ρ ^ p := by conv_rhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
    linarith [hsplit, hcmax (y % p) hym, show 1 - (1 - ρ) / (1 - ρ ^ p) = ρ * (1 - ρ ^ (p - 1)) / (1 - ρ ^ p) by field_simp [h1mρp.ne']; linarith [hpow_eq]]
  obtain ⟨e, he_inj⟩ := Countable.exists_injective_nat ι
  have heq_ts : ∀ (g : ι → ℝ), ∑' i : ι, g i = ∑' n : ℕ, if hn : ∃ i, e i = n then g hn.choose else 0 := fun g => by
    let gN : ℕ → ℝ := fun n => if hn : ∃ i, e i = n then g hn.choose else 0
    have h1 : ∑' i : ι, gN (e i) = ∑' n : ℕ, gN n := he_inj.tsum_eq fun n hn => by by_contra hc; exact hn (dite_eq_right fun ⟨i, hi⟩ => hc ⟨i, hi⟩)
    exact (tsum_congr fun i => by have hi : ∃ j, e j = e i := ⟨i, rfl⟩; exact (dite_eq_left hi).trans (congrArg g (he_inj hi.choose_spec))).symm.trans h1
  let αN : ℕ → ℝ := fun n => if hn : ∃ i, e i = n then α hn.choose else 0
  have hαN_nn : ∀ n, 0 ≤ αN n := fun n => by dsimp [αN]; split_ifs; exact hα_nn _; exact le_rfl
  have hαN_sum : HasSum αN 1 := by
    have hcomp : αN ∘ e = α := funext fun i => by dsimp [αN]; have hi : ∃ j, e j = e i := ⟨i, rfl⟩; rw [dite_eq_left hi, he_inj hi.choose_spec]
    exact ((heq_ts α).symm.trans hα_sum.tsum_eq) ▸ ((he_inj.summable_iff fun n hn => dite_eq_right (by simpa [Set.mem_range] using hn)).mp (hcomp.symm ▸ hα_sum.summable)).hasSum
  have hs_sq : ∀ c ∈ Finset.range p, Summable (fun i : ι => α i * (piGeom p ρ (τ i c)) ^ 2) := fun c _ =>
    Summable.of_nonneg_of_le (fun i => mul_nonneg (hα_nn i) (sq_nonneg _)) (fun i => mul_le_of_le_one_right (hα_nn i) (by nlinarith [hpi_nn (τ i c), hpi_le1 (τ i c)])) hα_sum.summable
  have hs_e : ∀ c ∈ Finset.range p, Summable (fun i : ι => α i * (-(piGeom p ρ (τ i c) * Real.log (piGeom p ρ (τ i c))))) := fun c _ =>
    Summable.of_nonneg_of_le (fun i => mul_nonneg (hα_nn i) (by nlinarith [hpi_nn (τ i c), Real.log_nonpos (hpi_nn (τ i c)) (hpi_le1 (τ i c))]))
      (fun i => mul_le_of_le_one_right (hα_nn i) (neg_mul_log_le_one (hpi_nn _))) hα_sum.summable
  have he2 : (p : ℝ) * ∑ c ∈ Finset.range p, (μ c) ^ 2 ≤ (p : ℝ) * ∑ j ∈ Finset.range p, (piGeom p ρ j) ^ 2 := by
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun c hc => ?_).trans_eq
      (by rw [← Summable.tsum_finsetSum hs_sq, tsum_congr fun i => by rw [← Finset.mul_sum, hτ_bij i (fun j => (piGeom p ρ j) ^ 2)], tsum_mul_right, hα_sum.tsum_eq, one_mul])) (Nat.cast_nonneg _)
    let fN : ℕ → ℝ := fun n => if hn : ∃ i, e i = n then piGeom p ρ (τ hn.choose c) else 0
    have h1 : ∑' n : ℕ, αN n * fN n = μ c := by rw [hμ_eq c hc, heq_ts _]; exact tsum_congr fun n => by dsimp [αN, fN]; split_ifs <;> simp
    have h2 : ∑' n : ℕ, αN n * (fN n) ^ 2 = ∑' i : ι, α i * (piGeom p ρ (τ i c)) ^ 2 := by rw [heq_ts _]; exact tsum_congr fun n => by dsimp [αN, fN]; split_ifs <;> simp
    rw [← h1, ← h2]; exact tail_jensen_sq_le hαN_nn hαN_sum (fun n => by dsimp [fN]; split_ifs; exact hpi_nn _; exact le_rfl) (fun n => by dsimp [fN]; split_ifs; exact hpi_le1 _; exact zero_le_one)
  have hent : piGeomEntropy p ρ ≤ ∑ c ∈ Finset.range p, -(μ c * Real.log (μ c)) := by
    calc piGeomEntropy p ρ = ∑' i : ι, α i * piGeomEntropy p ρ := by rw [tsum_mul_right, hα_sum.tsum_eq, one_mul]
      _ = ∑ c ∈ Finset.range p, ∑' i : ι, α i * (-(piGeom p ρ (τ i c) * Real.log (piGeom p ρ (τ i c)))) := by
          rw [← Summable.tsum_finsetSum hs_e]; exact tsum_congr fun i => by rw [← Finset.mul_sum, hτ_bij i (fun j => -(piGeom p ρ j * Real.log (piGeom p ρ j)))]; rfl
      _ ≤ ∑ c ∈ Finset.range p, -(μ c * Real.log (μ c)) := Finset.sum_le_sum fun c hc => by
          let fN : ℕ → ℝ := fun n => if hn : ∃ i, e i = n then piGeom p ρ (τ hn.choose c) else 0
          have h1 : ∑' n : ℕ, αN n * fN n = μ c := by rw [hμ_eq c hc, heq_ts _]; exact tsum_congr fun n => by dsimp [αN, fN]; split_ifs <;> simp
          have h2 : ∑' n : ℕ, αN n * (-(fN n * Real.log (fN n))) = ∑' i : ι, α i * (-(piGeom p ρ (τ i c) * Real.log (piGeom p ρ (τ i c)))) := by rw [heq_ts _]; exact tsum_congr fun n => by dsimp [αN, fN]; split_ifs <;> simp
          rw [← h1, ← h2]; exact tail_jensen_entropy_le hαN_nn hαN_sum (fun n => by dsimp [fN]; split_ifs; exact hpi_nn _; exact le_rfl) (fun n => by dsimp [fN]; split_ifs; exact hpi_le1 _; exact zero_le_one)
  have hent_pos : 0 < piGeomEntropy p ρ := by
    have hpi0_pos : 0 < piGeom p ρ 0 := by unfold piGeom; positivity
    have hpi0_lt1 : piGeom p ρ 0 < 1 := by unfold piGeom; rw [pow_zero, mul_one, div_lt_one h1mρp]; linarith [show ρ ^ p < ρ by simpa only [pow_one] using pow_lt_pow_right_of_lt_one₀ hρ0 hρ1 (by omega : 1 < p)]
    exact lt_of_lt_of_le (by nlinarith [Real.log_neg hpi0_pos hpi0_lt1]) (Finset.single_le_sum (fun j _ => by nlinarith [hpi_nn j, Real.log_nonpos (hpi_nn j) (hpi_le1 j)]) (Finset.mem_range.mpr hp_pos))
  exact ⟨hcmax, hpunit, hpunit_pos, he2, hent, hent_pos⟩

private lemma carry_mod_iff_tau {p m L k c : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hL : 1 ≤ L)
    (hm_eq : (2 : ℤ) ^ orderOf (2 : ZMod p) = 1 + (p : ℤ) * (m : ℤ)) (hm_nd : ¬ (p ∣ m)) (hc_lt : c < p) (v₀ : Fin L → ℕ) :
    carryQuot p L 1 (shiftLast L (orderOf (2 : ZMod p)) k hL v₀) = c ↔ k % p = (((c : ZMod p) - (carryQuot p L 1 v₀ : ZMod p)) * (carryDeltaZMod p m L v₀)⁻¹).val := by
  have : Fact p.Prime := ⟨hp⟩; have hΔ_ne := carryDeltaZMod_ne_zero hp hp_odd hm_nd v₀
  have hlt1 : carryQuot p L 1 (shiftLast L (orderOf (2 : ZMod p)) k hL v₀) < p := by simpa only [pow_one] using carryQuot_lt hp (shiftLast L (orderOf (2 : ZMod p)) k hL v₀) (L := L) (d := 1)
  have hz := carryQuot_shiftLast_zmod hp hp_odd hL hm_eq v₀ (k := k)
  exact ⟨fun heq => by rw [heq] at hz; have h := congrArg (fun x : ZMod p => (x - (carryQuot p L 1 v₀ : ZMod p)) * (carryDeltaZMod p m L v₀)⁻¹) hz; rw [add_sub_cancel_left, mul_assoc, mul_inv_cancel₀ hΔ_ne, mul_one] at h; simpa only [ZMod.val_natCast] using congrArg ZMod.val h.symm,
    fun hmod => by rw [show (k : ZMod p) = ((c : ZMod p) - (carryQuot p L 1 v₀ : ZMod p)) * (carryDeltaZMod p m L v₀)⁻¹ by rw [← ZMod.natCast_mod k p, hmod]; exact ZMod.natCast_zmod_val _, mul_assoc, inv_mul_cancel₀ hΔ_ne, mul_one, add_sub_cancel] at hz; have hval := congrArg ZMod.val hz; rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hc_lt] at hval⟩

private lemma summable_splitLast_ite {L o : ℕ} {q : ℝ} (hL : 1 ≤ L) (ho : 0 < o) (hq0 : 0 ≤ q) (hq1 : q < 1) (P : (Fin L → ℕ) → Prop) [DecidablePred P] :
    Summable (fun pr : BaseOrbit L o hL × ℕ => if P (splitLastEquiv L o hL ho pr) then wordProb q (splitLastEquiv L o hL ho pr) else 0) :=
  (summable_wordProb_ite hq0 hq1 P).comp_injective (splitLastEquiv L o hL ho).injective

private lemma tail_shift_base_sum {p L u : ℕ} {q : ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hL : 1 ≤ L) (hq0 : 0 < q) (hq1 : q < 1) (hpos : 0 < syrProb p q L u) :
    let o := orderOf (2 : ZMod p); let ρ := q ^ o
    HasSum (fun v₀ : BaseOrbit L o hL => (if syrPrefixVal p L L v₀.1 = u then wordProb q v₀.1 / (1 - ρ) else 0) / syrProb p q L u) 1 := by
  intro o ρ; have ho_ge2 := ord_two_ge_two hp hp_odd; have ho_pos : 0 < o := by omega
  have hρ0 : 0 < ρ := pow_pos hq0 o; have hρ1 : ρ < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have hsp := summable_splitLast_ite hL ho_pos hq0.le hq1 (fun v : Fin L → ℕ => syrPrefixVal p L L v = u)
  have hinner : ∀ v₀ : BaseOrbit L o hL, (∑' k : ℕ, if syrPrefixVal p L L (splitLastEquiv L o hL ho_pos (v₀, k)) = u then wordProb q (splitLastEquiv L o hL ho_pos (v₀, k)) else 0) =
      if syrPrefixVal p L L v₀.1 = u then wordProb q v₀.1 / (1 - ρ) else 0 := fun v₀ => by
    by_cases hv : syrPrefixVal p L L v₀.1 = u
    · rw [tsum_congr fun k => by show (if syrPrefixVal p L L (shiftLast L o k hL v₀.1) = u then wordProb q (shiftLast L o k hL v₀.1) else 0) = wordProb q v₀.1 * ρ ^ k; rw [syrPrefixVal_shiftLast_eq hp hp_odd hL v₀.1, hv, ite_eq_left rfl, wordProb_shiftLast]]
      rw [ite_eq_left hv, tsum_mul_left, tsum_geometric_of_lt_one hρ0.le hρ1, div_eq_mul_inv]
    · rw [tsum_congr fun k => by show (if syrPrefixVal p L L (shiftLast L o k hL v₀.1) = u then wordProb q (shiftLast L o k hL v₀.1) else 0) = 0; rw [syrPrefixVal_shiftLast_eq hp hp_odd hL v₀.1, ite_eq_right hv], tsum_zero, ite_eq_right hv]
  have htot : ∑' v₀ : BaseOrbit L o hL, (if syrPrefixVal p L L v₀.1 = u then wordProb q v₀.1 / (1 - ρ) else 0) = syrProb p q L u := by
    rw [← tsum_congr hinner, ← hsp.tsum_prod' fun v₀ => hsp.comp_injective fun _ _ h => congrArg Prod.snd h]
    exact (splitLastEquiv L o hL ho_pos).tsum_eq (fun v : Fin L → ℕ => if syrPrefixVal p L L v = u then wordProb q v else 0)
  have hs_b : Summable (fun v₀ : BaseOrbit L o hL => if syrPrefixVal p L L v₀.1 = u then wordProb q v₀.1 / (1 - ρ) else 0) :=
    (((summable_wordProb_ite hq0.le hq1 (fun v : Fin L → ℕ => syrPrefixVal p L L v = u)).comp_injective
      (Subtype.val_injective (p := fun v₀ : Fin L → ℕ => v₀ ⟨L - 1, by omega⟩ < o))).div_const (1 - ρ)).congr
      fun v₀ => by by_cases h : syrPrefixVal p L L v₀.1 = u <;> simp [h]
  have hts1 : ∑' v₀ : BaseOrbit L o hL,
      (if syrPrefixVal p L L v₀.1 = u then wordProb q v₀.1 / (1 - ρ) else 0) / syrProb p q L u = 1 := by
    rw [tsum_div_const, htot, div_self hpos.ne']
  have hsum := (hs_b.div_const (syrProb p q L u)).hasSum
  rwa [hts1] at hsum

private lemma tail_shift_mix_eq {p m L u c : ℕ} {q : ℝ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hL : 1 ≤ L) (hq0 : 0 < q) (hq1 : q < 1)
    (hm_eq : (2 : ℤ) ^ orderOf (2 : ZMod p) = 1 + (p : ℤ) * (m : ℤ)) (hm_nd : ¬ (p ∣ m)) (hpos : 0 < syrProb p q L u) (hc_lt : c < p) :
    let o := orderOf (2 : ZMod p); let ρ := q ^ o
    condCarryProb p q L u c = ∑' v₀ : BaseOrbit L o hL,
      ((if syrPrefixVal p L L v₀.1 = u then wordProb q v₀.1 / (1 - ρ) else 0) / syrProb p q L u) *
      piGeom p ρ (((c : ZMod p) - (carryQuot p L 1 v₀.1 : ZMod p)) * (carryDeltaZMod p m L v₀.1)⁻¹).val := by
  intro o ρ; have ho_ge2 := ord_two_ge_two hp hp_odd; have ho_pos : 0 < o := by omega
  have hρ0 : 0 < ρ := pow_pos hq0 o; have hρ1 : ρ < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have h1mρ := sub_pos.mpr hρ1; have h1mρp := sub_pos.mpr (pow_lt_one₀ hρ0.le hρ1 hp.ne_zero)
  have hsp_c := summable_splitLast_ite hL ho_pos hq0.le hq1 (fun v : Fin L → ℕ => syrPrefixVal p L L v = u ∧ carryQuot p L 1 v = c)
  have hts : (∑' v : Fin L → ℕ, if syrPrefixVal p L L v = u ∧ carryQuot p L 1 v = c then wordProb q v else 0) =
      ∑' v₀ : BaseOrbit L o hL, ∑' k : ℕ, if syrPrefixVal p L L (splitLastEquiv L o hL ho_pos (v₀, k)) = u ∧ carryQuot p L 1 (splitLastEquiv L o hL ho_pos (v₀, k)) = c then wordProb q (splitLastEquiv L o hL ho_pos (v₀, k)) else 0 := by
    rw [← (splitLastEquiv L o hL ho_pos).tsum_eq (fun v : Fin L → ℕ => if syrPrefixVal p L L v = u ∧ carryQuot p L 1 v = c then wordProb q v else 0)]
    exact hsp_c.tsum_prod' fun v₀ => hsp_c.comp_injective fun _ _ h => congrArg Prod.snd h
  unfold condCarryProb; rw [hts, ← tsum_div_const]; refine tsum_congr fun v₀ => ?_
  by_cases hv : syrPrefixVal p L L v₀.1 = u
  · set j₀ := (((c : ZMod p) - (carryQuot p L 1 v₀.1 : ZMod p)) * (carryDeltaZMod p m L v₀.1)⁻¹).val
    have hj₀_lt : j₀ < p := by have : NeZero p := ⟨hp.ne_zero⟩; exact ZMod.val_lt _
    have hs_k : Summable (fun k : ℕ => if k % p = j₀ then wordProb q v₀.1 * ρ ^ k else 0) := Summable.of_nonneg_of_le
      (fun _ => by split_ifs; exact mul_nonneg (wordProb_nonneg hq0.le hq1.le _) (pow_nonneg hρ0.le _); exact le_rfl)
      (fun _ => by split_ifs; exact le_rfl; exact mul_nonneg (wordProb_nonneg hq0.le hq1.le _) (pow_nonneg hρ0.le _)) ((hasSum_geometric_of_lt_one hρ0.le hρ1).summable.mul_left _)
    have hrew : (fun k : ℕ => if syrPrefixVal p L L (splitLastEquiv L o hL ho_pos (v₀, k)) = u ∧ carryQuot p L 1 (splitLastEquiv L o hL ho_pos (v₀, k)) = c then wordProb q (splitLastEquiv L o hL ho_pos (v₀, k)) else 0) =
        fun k : ℕ => if k % p = j₀ then wordProb q v₀.1 * ρ ^ k else 0 := funext fun k => by
      have hcnd : (syrPrefixVal p L L (shiftLast L o k hL v₀.1) = u ∧ carryQuot p L 1 (shiftLast L o k hL v₀.1) = c) ↔ k % p = j₀ := by
        rw [syrPrefixVal_shiftLast_eq hp hp_odd hL v₀.1, hv, eq_self_iff_true, true_and]; exact carry_mod_iff_tau hp hp_odd hL hm_eq hm_nd hc_lt v₀.1
      show (if syrPrefixVal p L L (shiftLast L o k hL v₀.1) = u ∧ carryQuot p L 1 (shiftLast L o k hL v₀.1) = c then wordProb q (shiftLast L o k hL v₀.1) else 0) = _
      rw [wordProb_shiftLast]; by_cases hk : k % p = j₀
      · rw [ite_eq_left (hcnd.mpr hk), ite_eq_left hk]
      · rw [ite_eq_right (fun h => hk (hcnd.mp h)), ite_eq_right hk]
    rw [hrew, tsum_eq_sum_mod hp.one_le hs_k, Finset.sum_eq_single j₀ (fun j hj hne => (tsum_congr fun t => ite_eq_right fun hm => by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] at hm; exact hne hm).trans tsum_zero)
        (fun hnot => absurd (Finset.mem_range.mpr hj₀_lt) hnot),
      tsum_congr fun t => by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj₀_lt, ite_eq_left rfl], tsum_mul_left, (ts_geom_stride hρ0.le hρ1 hp.one_le).tsum_eq]
    unfold piGeom; rw [ite_eq_left hv]; field_simp [h1mρ.ne', h1mρp.ne', hpos.ne']
  · rw [tsum_congr fun k => by show (if syrPrefixVal p L L (shiftLast L o k hL v₀.1) = u ∧ _ then _ else 0) = 0; exact ite_eq_right fun h => hv (by rw [← syrPrefixVal_shiftLast_eq hp hp_odd hL v₀.1 (k := k)]; exact h.1),
      tsum_zero, zero_div, ite_eq_right hv, zero_div, zero_mul]

/-- **Theorem 2 (`non_wieferich_tail_shift_carry_bounds`, `SB #688`):** -/
theorem non_wieferich_tail_shift_carry_bounds {p L u : ℕ} {q : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hNW : padicValNat p (2 ^ orderOf (2 : ZMod p) - 1) = 1)
    (hL : 1 ≤ L) (hq0 : 0 < q) (hq1 : q < 1) (hu : u ∈ coprimeModP p L) (hpos : 0 < syrProb p q L u) :
    let o := orderOf (2 : ZMod p); let ρ := q ^ o
    fibreWMax p q L u ≤ 1 - ρ ∧ (∀ c ∈ Finset.range p, condCarryProb p q L u c ≤ (1 - ρ) / (1 - ρ ^ p)) ∧
    (∀ y : ℕ, ρ * (1 - ρ ^ (p - 1)) / (1 - ρ ^ p) ≤ condCarryUnitProb p q L u y ∧ 0 < ρ * (1 - ρ ^ (p - 1)) / (1 - ρ ^ p)) ∧
    condCarryE2 p q L u ≤ (p : ℝ) * ∑ j ∈ Finset.range p, (piGeom p ρ j) ^ 2 ∧
    (piGeomEntropy p ρ ≤ condCarryEntropy p q L u ∧ 0 < piGeomEntropy p ρ) := by
  intro o ρ; have ho_ge2 := ord_two_ge_two hp hp_odd; have ho_pos : 0 < o := by omega
  have hρ0 : 0 < ρ := pow_pos hq0 o; have hρ1 : ρ < 1 := pow_lt_one₀ hq0.le hq1 (by omega); have h1mρ := sub_pos.mpr hρ1
  obtain ⟨m, hm_eq, hm_nd⟩ := non_wieferich_exists_m hp hp_odd hNW
  have hwmax_bd : fibreWMax p q L u ≤ 1 - ρ := by
    obtain ⟨vMin, hvMin_u, _, hw_att⟩ := (fibre_word_entropy_and_smin_floor hp hL hq0 hq1 hu hpos).2.2.1
    rw [← hw_att]; unfold fibreCondProb; rw [ite_eq_left hvMin_u, div_le_iff₀ hpos]; let v0 := baseLast L o hL vMin
    have hv0_u : syrPrefixVal p L L v0 = u := by have h := syrPrefixVal_shiftLast_eq hp hp_odd hL v0 (k := vMin ⟨L - 1, by omega⟩ / o); rw [shiftLast_baseLast hL vMin, hvMin_u] at h; exact h.symm
    have hinj : Function.Injective (fun k : ℕ => shiftLast L o k hL v0) := fun _ _ hk => by have h1' := congrFun hk ⟨L - 1, by omega⟩; unfold shiftLast at h1'; simp only [Function.update_self] at h1'; exact Nat.eq_of_mul_eq_mul_right ho_pos (by omega)
    have hge_ts : wordProb q v0 / (1 - ρ) ≤ syrProb p q L u := by
      have hgeom : HasSum (fun k : ℕ => wordProb q v0 * ρ ^ k) (wordProb q v0 / (1 - ρ)) := by simpa only [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hρ0.le hρ1).mul_left (wordProb q v0)
      rw [← hgeom.tsum_eq]; unfold syrProb
      rw [show (fun k : ℕ => wordProb q v0 * ρ ^ k) = (fun v : Fin L → ℕ => if syrPrefixVal p L L v = u then wordProb q v else 0) ∘ (fun k => shiftLast L o k hL v0) from funext fun k => by dsimp only [Function.comp_apply]; rw [syrPrefixVal_shiftLast_eq hp hp_odd hL v0, hv0_u, ite_eq_left rfl, wordProb_shiftLast]]
      exact tsum_comp_le_tsum_of_inj (summable_wordProb_ite hq0.le hq1 _) (fun v => by split_ifs; exact wordProb_nonneg hq0.le hq1.le v; exact le_rfl) hinj
    have hwp_le : wordProb q vMin ≤ wordProb q v0 := by
      have h1 := wordProb_shiftLast q (o := o) (k := vMin ⟨L - 1, by omega⟩ / o) hL v0
      rw [shiftLast_baseLast hL vMin] at h1; rw [h1]
      exact mul_le_of_le_one_right (wordProb_nonneg hq0.le hq1.le v0) (pow_le_one₀ hρ0.le hρ1.le)
    have hmul := mul_le_mul_of_nonneg_left hge_ts h1mρ.le; rw [mul_div_cancel₀ _ h1mρ.ne'] at hmul; linarith
  let α : BaseOrbit L o hL → ℝ := fun v₀ => (if syrPrefixVal p L L v₀.1 = u then wordProb q v₀.1 / (1 - ρ) else 0) / syrProb p q L u
  let τ : BaseOrbit L o hL → ℕ → ℕ := fun v₀ c => (((c : ZMod p) - (carryQuot p L 1 v₀.1 : ZMod p)) * (carryDeltaZMod p m L v₀.1)⁻¹).val
  have hτ_bij : ∀ (v₀ : BaseOrbit L o hL) (g : ℕ → ℝ), ∑ c ∈ Finset.range p, g (τ v₀ c) = ∑ j ∈ Finset.range p, g j := fun v₀ _ => by
    have : Fact p.Prime := ⟨hp⟩; have hΔ_ne := carryDeltaZMod_ne_zero hp hp_odd hm_nd v₀.1
    refine Finset.sum_bij (fun c _ => τ v₀ c) (fun _ _ => Finset.mem_range.mpr (ZMod.val_lt _))
      (fun c1 hc1 c2 hc2 heq => by have h3 := congrArg ZMod.val (by linear_combination mul_right_cancel₀ (inv_ne_zero hΔ_ne) (ZMod.val_injective p heq) : (c1 : ZMod p) = (c2 : ZMod p)); rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hc1), Nat.mod_eq_of_lt (Finset.mem_range.mp hc2)] at h3)
      (fun j hj => ⟨((carryQuot p L 1 v₀.1 : ZMod p) + (j : ZMod p) * carryDeltaZMod p m L v₀.1).val, Finset.mem_range.mpr (ZMod.val_lt _), by
        show ZMod.val ((((((carryQuot p L 1 v₀.1 : ZMod p) + (j : ZMod p) * carryDeltaZMod p m L v₀.1).val : ℕ) : ZMod p) - (carryQuot p L 1 v₀.1 : ZMod p)) * (carryDeltaZMod p m L v₀.1)⁻¹) = j
        rw [ZMod.natCast_zmod_val, add_sub_cancel_left, mul_assoc, mul_inv_cancel₀ hΔ_ne, mul_one, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]⟩) (fun _ _ => rfl)
  have hcb := carry_bounds_of_perm_mixture (ι := BaseOrbit L o hL) (p := p) (ρ := ρ) (μ := condCarryProb p q L u) (α := α) (τ := τ)
    hp.two_le hρ0 hρ1 (fun _ => div_nonneg (by split_ifs; exact div_nonneg (wordProb_nonneg hq0.le hq1.le _) h1mρ.le; exact le_rfl) hpos.le)
    (tail_shift_base_sum hp hp_odd hL hq0 hq1 hpos) (fun c hc => tail_shift_mix_eq hp hp_odd hL hq0 hq1 hm_eq hm_nd hpos (Finset.mem_range.mp hc)) hτ_bij
  exact ⟨hwmax_bd, hcb.1, fun y => ⟨hcb.2.1 y, hcb.2.2.1⟩, hcb.2.2.2.1, ⟨hcb.2.2.2.2.1, hcb.2.2.2.2.2⟩⟩

/-! ## 5. Certified `p = 3` and `p = 5` Witnesses & Principal Declaration (`SB #688`) -/

theorem tail_shift_p3_p5_certified_witnesses :
    (orderOf (2 : ZMod 3) = 2 ∧ padicValNat 3 (2 ^ orderOf (2 : ZMod 3) - 1) = 1 ∧
      (∀ L u : ℕ, 1 ≤ L → u ∈ coprimeModP 3 L → 0 < syrProb 3 (1 / 2) L u →
        fibreWMax 3 (1 / 2) L u ≤ 3 / 4 ∧ (∀ c ∈ Finset.range 3, condCarryProb 3 (1 / 2) L u c ≤ 16 / 21) ∧
        (∀ y : ℕ, 5 / 21 ≤ condCarryUnitProb 3 (1 / 2) L u y) ∧ 0 < piGeomEntropy 3 (1 / 4))) ∧
    (orderOf (2 : ZMod 5) = 4 ∧ padicValNat 5 (2 ^ orderOf (2 : ZMod 5) - 1) = 1 ∧
      (∀ L u : ℕ, 1 ≤ L → u ∈ coprimeModP 5 L → 0 < syrProb 5 (1 / 2) L u →
        fibreWMax 5 (1 / 2) L u ≤ 15 / 16 ∧ (∀ c ∈ Finset.range 5, condCarryProb 5 (1 / 2) L u c ≤ 65536 / 69905) ∧
        (∀ y : ℕ, 4369 / 69905 ≤ condCarryUnitProb 5 (1 / 2) L u y) ∧ 0 < piGeomEntropy 5 (1 / 16))) := by
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hord3 : orderOf (2 : ZMod 3) = 2 := by
    have := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one (by decide : (2 : ZMod 3) ^ 2 = 1)); have := ord_two_ge_two hp3 (by decide); omega
  have hnw3 : padicValNat 3 (2 ^ orderOf (2 : ZMod 3) - 1) = 1 := by
    rw [hord3, show 2 ^ 2 - 1 = 3 by decide, Nat.padicValNat_def]; exact Nat.multiplicity_self (by decide : 1 < 3)
  have hord5 : orderOf (2 : ZMod 5) = 4 := by
    have hd := orderOf_dvd_of_pow_eq_one (by decide : (2 : ZMod 5) ^ 4 = 1); have hge := ord_two_ge_two hp5 (by decide)
    have hne2 : orderOf (2 : ZMod 5) ≠ 2 := fun h2 => absurd (by rw [← h2]; exact pow_orderOf_eq_one _ : (2 : ZMod 5) ^ 2 = 1) (by decide)
    have hle := Nat.le_of_dvd (by decide) hd; interval_cases h : orderOf (2 : ZMod 5) <;> simp_all
  have hnw5 : padicValNat 5 (2 ^ orderOf (2 : ZMod 5) - 1) = 1 := by
    rw [hord5, show 2 ^ 4 - 1 = 5 * 3 by decide, Nat.padicValNat_def]; have : Fact (Nat.Prime 5) := ⟨hp5⟩
    have hm3 : multiplicity 5 3 = 0 := by
      rw [multiplicity_eq_zero]
      · exact by decide
      · exact Nat.finiteMultiplicity_iff.mpr ⟨by decide, by decide⟩
    rw [Nat.multiplicity_mul (by decide : 5 ≠ 0) (by decide : 3 ≠ 0), Nat.multiplicity_self (by decide : 1 < 5), hm3]
  refine ⟨⟨hord3, hnw3, fun L u hL hu hpos => ?_⟩, ⟨hord5, hnw5, fun L u hL hu hpos => ?_⟩⟩
  · have h := non_wieferich_tail_shift_carry_bounds (p := 3) (L := L) (u := u) (q := 1 / 2) hp3 (by decide) hnw3 hL (by norm_num) (by norm_num) hu hpos
    dsimp only at h; rw [hord3] at h; exact ⟨h.1.trans_eq (by norm_num), fun c hc => (h.2.1 c hc).trans_eq (by norm_num), fun y => (by norm_num : (5 / 21 : ℝ) = _).trans_le (h.2.2.1 y).1, by convert h.2.2.2.2.2 using 2; norm_num⟩
  · have h := non_wieferich_tail_shift_carry_bounds (p := 5) (L := L) (u := u) (q := 1 / 2) hp5 (by decide) hnw5 hL (by norm_num) (by norm_num) hu hpos
    dsimp only at h; rw [hord5] at h; exact ⟨h.1.trans_eq (by norm_num), fun c hc => (h.2.1 c hc).trans_eq (by norm_num), fun y => (by norm_num : (4369 / 69905 : ℝ) = _).trans_le (h.2.2.1 y).1, by convert h.2.2.2.2.2 using 2; norm_num⟩

/-- **Principal Declaration (`SB #688`: `krasikov_fibre_entropy_and_tail_shift_core`):**
Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`) bundle integrating `fibre_word_entropy_and_smin_floor`,
`non_wieferich_tail_shift_carry_bounds`, and certified `p = 3, 5` witnesses. -/
theorem krasikov_fibre_entropy_and_tail_shift_core :
    (∀ {p L u : ℕ} {q : ℝ}, p.Prime → 1 ≤ L → 0 < q → q < 1 → u ∈ coprimeModP p L → 0 < syrProb p q L u →
      fibreWordEntropy p q L u = Real.log (syrDensity p q L u) - Real.log (((p : ℝ) - 1) / (p : ℝ)) +
          (L : ℝ) * Real.log (1 / ((p : ℝ) * (1 - q))) + (fibreCondExpSum p q L u - (L : ℝ)) * Real.log (1 / q) ∧
      (∀ v : Fin L → ℕ, syrPrefixVal p L L v = u → fibreCondProb p q L u v ≤ fibreWMax p q L u) ∧
      (∃ v : Fin L → ℕ, syrPrefixVal p L L v = u ∧ wordSum v = fibreSMin p L u ∧ fibreCondProb p q L u v = fibreWMax p q L u) ∧
      (L : ℝ) * sigmaStar p q + Real.log ((((p : ℝ) - 1) / (p : ℝ)) / syrDensity p q L u) / Real.log (1 / q) ≤ (fibreSMin p L u : ℝ) ∧
      (1 / (1 - q) > sigmaStar p q ↔ sSim p q > 1)) ∧
    (∀ {p L u : ℕ} {q : ℝ}, p.Prime → p % 2 = 1 → padicValNat p (2 ^ orderOf (2 : ZMod p) - 1) = 1 →
      1 ≤ L → 0 < q → q < 1 → u ∈ coprimeModP p L → 0 < syrProb p q L u →
      let ρ := q ^ orderOf (2 : ZMod p)
      fibreWMax p q L u ≤ 1 - ρ ∧ (∀ c ∈ Finset.range p, condCarryProb p q L u c ≤ (1 - ρ) / (1 - ρ ^ p)) ∧
      (∀ y : ℕ, ρ * (1 - ρ ^ (p - 1)) / (1 - ρ ^ p) ≤ condCarryUnitProb p q L u y ∧ 0 < ρ * (1 - ρ ^ (p - 1)) / (1 - ρ ^ p)) ∧
      condCarryE2 p q L u ≤ (p : ℝ) * ∑ j ∈ Finset.range p, (piGeom p ρ j) ^ 2 ∧
      (piGeomEntropy p ρ ≤ condCarryEntropy p q L u ∧ 0 < piGeomEntropy p ρ)) ∧
    (orderOf (2 : ZMod 3) = 2 ∧ padicValNat 3 (2 ^ orderOf (2 : ZMod 3) - 1) = 1 ∧
      orderOf (2 : ZMod 5) = 4 ∧ padicValNat 5 (2 ^ orderOf (2 : ZMod 5) - 1) = 1) :=
  ⟨fun hp hL hq0 hq1 hu hpos => fibre_word_entropy_and_smin_floor hp hL hq0 hq1 hu hpos,
   fun hp ho hnw hL hq0 hq1 hu hpos => non_wieferich_tail_shift_carry_bounds hp ho hnw hL hq0 hq1 hu hpos,
   let h := tail_shift_p3_p5_certified_witnesses; ⟨h.1.1, h.1.2.1, h.2.1, h.2.2.1⟩⟩

end

end CollatzAnalytic.KrasikovFibreEntropyAndTailShiftCore

-- APAF Bioinformatics | KrasikovFibreEntropyAndTailShiftCore.lean | Approved | 2026-12-27
