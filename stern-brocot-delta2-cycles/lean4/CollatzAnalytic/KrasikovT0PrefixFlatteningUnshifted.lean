/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovT0PrefixFlatteningBase
import CollatzAnalytic.KrasikovT0PrefixFlatteningShifted

/-!
# Unconditional `T0-prefix-unshifted` Flattening (`SB #723` Unshifted)

Shared helpers and unconditional `T0-prefix-unshifted` flattening on `p = 3`, all `3 ∤ c`,
`α = 1`, all `1 ≤ q < 2`, all `A ≥ 1`, and all fixed `d ≥ 1`
(`collatz_conjecture_closed = false`, `wall3_q1_closed = false`; zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides, zero legacy `#613`/`#614`/`#689`
hub imports).

Scope limit: `collatz_conjecture_closed = false`, `wall3_q1_closed = false`. Does not prove
proportional `0 < d / b < s_q - 1` bounds, `p = 5` unfrozen flattening, or `T2`/`Q1`.
-/

namespace CollatzAnalytic.KrasikovT0PrefixFlatteningUnshifted

noncomputable section

open scoped BigOperators Classical
open Complex Real Filter Topology CollatzLean CollatzAnalytic CollatzSynthesis CollatzSynthesis.Tier3BClosure
open CollatzAnalytic.KrasikovRawCarryMartingaleFlatteningBase
open CollatzAnalytic.KrasikovT0PrefixFlatteningBase
open CollatzAnalytic.KrasikovT0PrefixFlatteningShifted

/-! ## 1. Compact Shared Helpers -/

lemma core_p3Unit_nonempty (k : ℕ) (hk : 1 ≤ k) : Nonempty (P3Unit k) :=
  ⟨⟨1, fun h3 => by
    have : Fact (1 < 3 ^ k) := ⟨Nat.one_lt_pow (by omega) (by decide)⟩
    have hv : (1 : ZMod (3 ^ k)).val = 1 := ZMod.val_one (3 ^ k)
    rw [hv] at h3; omega⟩⟩

lemma core_sum_p3Unit_le (k : ℕ) (f : ZMod (3 ^ k) → ℝ) (hf : ∀ w, 0 ≤ f w) :
    ∑ x : P3Unit k, f x.val ≤ ∑ w : ZMod (3 ^ k), f w :=
  (Finset.sum_bij (fun (x : P3Unit k) _ => x.val)
    (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun w hw => ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)).trans_le (Finset.sum_le_univ_sum_of_nonneg hf)

lemma core_proj_comp {b d : ℕ} (w : ZMod (3 ^ (b + (d + 1)))) :
    projMod3Pow (b + d) b (Nat.le_add_right b d) (projMod3Pow (b + d + 1) (b + d) (Nat.le_succ _) w) =
      projMod3Pow (b + (d + 1)) b (Nat.le_add_right b (d + 1)) w := by
  have h1 : ((projMod3Pow (b + d) b (Nat.le_add_right b d)).comp
      (projMod3Pow (b + d + 1) (b + d) (Nat.le_succ _))) w =
      projMod3Pow (b + (d + 1)) b (Nat.le_add_right b (d + 1)) w := by
    simp only [projMod3Pow, ZMod.castHom_comp]
  exact h1

lemma core_interp_params {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2) (A : ℕ) :
    let β : ℝ := 2 * (q - 1) / q
    let p_deg : ℕ := Nat.ceil (((A : ℝ) + 3) / (1 - β)) + 1
    0 ≤ β ∧ 0 < 1 - β ∧ 1 ≤ p_deg ∧ (5 / 2 : ℝ) * β - (p_deg : ℝ) * (1 - β) ≤ -(A : ℝ) := by
  have hq_pos : 0 < q := by linarith
  have hβ_eq : 1 - 2 * (q - 1) / q = (2 - q) / q := by field_simp [hq_pos.ne']; ring
  have h1mβ : 0 < 1 - 2 * (q - 1) / q := by rw [hβ_eq]; exact div_pos (by linarith) hq_pos
  have hβ_le1 : 2 * (q - 1) / q ≤ 1 := by rw [div_le_one hq_pos]; linarith
  have hm : (A : ℝ) + 3 ≤ ((Nat.ceil (((A : ℝ) + 3) / (1 - 2 * (q - 1) / q)) + 1 : ℕ) : ℝ) * (1 - 2 * (q - 1) / q) :=
    (div_le_iff₀ h1mβ).mp ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
  exact ⟨by positivity, h1mβ, by omega, by linarith⟩

lemma core_succ_avg_eq (m : ℕ) (f : ZMod (3 ^ m) → ℝ) :
    (1 / 3 : ℝ) * ∑ w : ZMod (3 ^ (m + 1)), f (projMod3Pow (m + 1) m (Nat.le_succ m) w) =
      ∑ u : ZMod (3 ^ m), f u := by
  have hp := projMod3Pow_succ_avg m f
  simp only [one_div] at hp
  set S : ℝ := ∑ w : ZMod (3 ^ (m + 1)), f (projMod3Pow (m + 1) m (Nat.le_succ m) w)
  have h3m_ne : (3 : ℝ) ^ m ≠ 0 := by positivity
  have hmul : (3 : ℝ) ^ m * (((3 : ℝ) ^ (m + 1))⁻¹ * S) = (3 : ℝ) ^ m * (((3 : ℝ) ^ m)⁻¹ * ∑ u : ZMod (3 ^ m), f u) :=
    congrArg ((3 : ℝ) ^ m * ·) hp
  rw [pow_succ'] at hmul
  calc (1 / 3 : ℝ) * S = (3 : ℝ) ^ m * ((3 * (3 : ℝ) ^ m)⁻¹ * S) := by field_simp [h3m_ne]
    _ = (3 : ℝ) ^ m * (((3 : ℝ) ^ m)⁻¹ * ∑ u : ZMod (3 ^ m), f u) := hmul
    _ = ∑ u : ZMod (3 ^ m), f u := by field_simp [h3m_ne]

lemma core_lpNorm_triangle {α : Type*} [Fintype α] [Nonempty α]
    {q : ℝ} (hq1 : 1 ≤ q) (f g : α → ℝ) :
    lpNorm q (fun x => f x + g x) ≤ lpNorm q f + lpNorm q g := by
  have hk : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  have heq : ∀ h : α → ℝ, (Fintype.card α : ℝ)⁻¹ ^ (1 / q) * (∑ x : α, |h x| ^ q) ^ (1 / q) = lpNorm q h := fun h => by
    rw [← Real.mul_rpow (inv_nonneg.mpr hk.le) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) q)]
    simp [lpNorm, lpMean, div_eq_inv_mul]
  have hm := mul_le_mul_of_nonneg_left (Real.Lp_add_le Finset.univ f g hq1)
    (Real.rpow_nonneg (inv_nonneg.mpr hk.le) (1 / q))
  rw [heq (fun x => f x + g x), mul_add, heq f, heq g] at hm; exact hm

private lemma core_stat_l1_telescope (p_deg : ℕ) (hp1 : 1 ≤ p_deg) :
    ∃ C : ℝ, 0 < C ∧ ∀ b d : ℕ, 1 ≤ b →
      ∑ w : ZMod (3 ^ (b + d)),
        |syracIterDist (b + d) (b + d) w -
          (1 / (3 : ℝ) ^ d) * syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right b d) w)| ≤
        ((d : ℝ) * C) / ((b + 1 : ℕ) : ℝ) ^ p_deg := by
  obtain ⟨c₁, _, hstep_de⟩ :=
    twisted_liftDiffC_l1_double_exp_decay CollatzAnalytic.tao_twisted_proposition_1_17_double_exp
  refine ⟨Real.exp (Real.exp (c₁ * (p_deg : ℝ))), by positivity, fun b d _ => ?_⟩
  induction d with
  | zero =>
    have h0 : ∀ w : ZMod (3 ^ b), syracIterDist b b w - syracIterDist b b (projMod3Pow b b le_rfl w) = 0 := fun w => by
      have : projMod3Pow b b le_rfl w = w := by simp [projMod3Pow]
      rw [this, sub_self]
    simp [h0]
  | succ d ih =>
    have := neZero_three_pow (b + d + 1); have := neZero_three_pow (b + d)
    have htri : ∀ w : ZMod (3 ^ (b + (d + 1))),
        |syracIterDist (b + (d + 1)) (b + (d + 1)) w -
            (1 / (3 : ℝ) ^ (d + 1)) * syracIterDist b b (projMod3Pow (b + (d + 1)) b (Nat.le_add_right _ _) w)| ≤
          |syracIterDist (b + d + 1) (b + d + 1) w -
              (1 / 3 : ℝ) * syracIterDist (b + d) (b + d) (projMod3Pow (b + d + 1) (b + d) (Nat.le_succ _) w)| +
          (1 / 3 : ℝ) * |syracIterDist (b + d) (b + d) (projMod3Pow (b + d + 1) (b + d) (Nat.le_succ _) w) -
              (1 / (3 : ℝ) ^ d) * syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right _ _)
                (projMod3Pow (b + d + 1) (b + d) (Nat.le_succ _) w))| := fun w => by
      rw [core_proj_comp w]
      set x0 := syracIterDist (b + (d + 1)) (b + (d + 1)) w
      set x1 := syracIterDist (b + d) (b + d) (projMod3Pow (b + d + 1) (b + d) (Nat.le_succ _) w)
      set x2 := syracIterDist b b (projMod3Pow (b + (d + 1)) b (Nat.le_add_right _ _) w)
      have hdecomp : x0 - (1 / (3 : ℝ) ^ (d + 1)) * x2 =
          (x0 - (1 / 3 : ℝ) * x1) + (1 / 3 : ℝ) * (x1 - (1 / (3 : ℝ) ^ d) * x2) := by
        rw [show (1 / (3 : ℝ) ^ (d + 1)) = (1 / 3 : ℝ) * (1 / (3 : ℝ) ^ d) by rw [pow_succ']; ring]; ring
      change |x0 - (1 / (3 : ℝ) ^ (d + 1)) * x2| ≤ |x0 - (1 / 3 : ℝ) * x1| + (1 / 3 : ℝ) * |x1 - (1 / (3 : ℝ) ^ d) * x2|
      rw [hdecomp]; exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)])
    have hstep0 : ∑ w : ZMod (3 ^ (b + d + 1)),
        |syracIterDist (b + d + 1) (b + d + 1) w -
          (1 / 3 : ℝ) * syracIterDist (b + d) (b + d) (projMod3Pow (b + d + 1) (b + d) (Nat.le_succ _) w)| ≤
        Real.exp (Real.exp (c₁ * (p_deg : ℝ))) / ((b + 1 : ℕ) : ℝ) ^ p_deg := by
      have ht := hstep_de p_deg hp1 0 (b + d)
      have htau0 : twistedStepChar 0 = 1 := by simp [twistedStepChar]; norm_num
      have hsd0 : ∀ k : ℕ, ∀ u : ZMod (3 ^ k), syrTwistedDist k 0 u = (syracIterDist k k u : ℂ) := fun k u => by
        unfold syrTwistedDist syracIterDist
        rw [← geomTupleExpect_ofReal k 1 (by norm_num) _ (fun _ _ _ => by split_ifs <;> norm_num)]
        exact geomTupleExpect_congr_len k _ _ fun _ _ => by split_ifs <;> simp
      simp_rw [htau0, mul_one, hsd0] at ht
      have hnorm_eq : ∀ w : ZMod (3 ^ (b + d + 1)),
          ‖(syracIterDist (b + d + 1) (b + d + 1) w : ℂ) -
            (1 / 3 : ℂ) * (syracIterDist (b + d) (b + d) (projMod3Pow (b + d + 1) (b + d) (Nat.le_succ _) w) : ℂ)‖ =
          |syracIterDist (b + d + 1) (b + d + 1) w -
            (1 / 3 : ℝ) * syracIterDist (b + d) (b + d) (projMod3Pow (b + d + 1) (b + d) (Nat.le_succ _) w)| := fun w => by
        rw [show (syracIterDist (b + d + 1) (b + d + 1) w : ℂ) -
            (1 / 3 : ℂ) * (syracIterDist (b + d) (b + d) (projMod3Pow (b + d + 1) (b + d) (Nat.le_succ _) w) : ℂ) =
          ((syracIterDist (b + d + 1) (b + d + 1) w -
            (1 / 3 : ℝ) * syracIterDist (b + d) (b + d) (projMod3Pow (b + d + 1) (b + d) (Nat.le_succ _) w) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs]
      simp_rw [hnorm_eq] at ht
      exact ht.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : b + 1 ≤ b + d + 1)) p_deg))
    have havg := core_succ_avg_eq (b + d) (fun u =>
      |syracIterDist (b + d) (b + d) u - (1 / (3 : ℝ) ^ d) * syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right _ _) u)|)
    refine (Finset.sum_le_sum fun w _ => htri w).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact (add_le_add hstep0 (havg.trans_le ih)).trans_eq (by push_cast; ring)

private lemma core_proj_l2_avg {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) (b d : ℕ) (hb : 1 ≤ b) :
    (∑ y : P3Unit b × ZMod (3 ^ d),
      ((Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * y.1.val)) ^ 2) /
      (Nat.totient (3 ^ (b + d)) : ℝ) ≤ (44 / 3 : ℝ) * ((b + 1 : ℕ) : ℝ) ^ 5 := by
  have h0 := (p3_a1_pref_l2_poly_bound hc b 0 hb).1; simp only [add_zero, pow_zero, mul_one] at h0
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum]
  set S : ℝ := ∑ x : P3Unit b, ((Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * x.val)) ^ 2
  have hEq : ((3 ^ d : ℕ) : ℝ) * S / (Nat.totient (3 ^ (b + d)) : ℝ) = (1 / (Nat.totient (3 ^ b) : ℝ)) * S := by
    rw [totient_three_pow_eq_two_thirds (b + d) (by omega), totient_three_pow_eq_two_thirds b hb, pow_add]
    push_cast; field_simp [pow_ne_zero d (by norm_num : (3 : ℝ) ≠ 0)]
  rw [hEq]
  exact (mul_le_mul_of_nonneg_left (core_sum_p3Unit_le b (fun w => (p3PrefDensity c b 0 w) ^ 2) fun _ => sq_nonneg _) (by positivity)).trans h0

private lemma core_unshifted_l2_diff_le {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) (b d : ℕ) (hb : 1 ≤ b) :
    (∑ y : P3Unit b × ZMod (3 ^ d),
      (p3PrefDensity c b d (p3UnitLiftEquiv b d hb y).val -
        (Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * y.1.val)) ^ 2) /
      (Fintype.card (P3Unit b × ZMod (3 ^ d)) : ℝ) ≤
      (Real.sqrt (132 * (3 : ℝ) ^ d) * ((b + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ)) ^ 2 := by
  have hsum_p : (∑ y : P3Unit b × ZMod (3 ^ d), (p3PrefDensity c b d (p3UnitLiftEquiv b d hb y).val) ^ 2) /
      (Nat.totient (3 ^ (b + d)) : ℝ) ≤ (44 / 3 : ℝ) * (3 : ℝ) ^ d * ((b + 1 : ℕ) : ℝ) ^ 5 := by
    rw [Fintype.sum_equiv (p3UnitLiftEquiv b d hb) _ (fun z => (p3PrefDensity c b d z.val) ^ 2) (fun _ => rfl), ← one_div_mul_eq_div]
    exact (mul_le_mul_of_nonneg_left (core_sum_p3Unit_le (b + d) (fun w => (p3PrefDensity c b d w) ^ 2) fun _ => sq_nonneg _) (by positivity)).trans
      (p3_a1_pref_l2_poly_bound hc b d hb).1
  have hsum_b := core_proj_l2_avg hc b d hb
  have hM2_sq : (Real.sqrt (132 * (3 : ℝ) ^ d) * ((b + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ)) ^ 2 =
      132 * (3 : ℝ) ^ d * ((b + 1 : ℕ) : ℝ) ^ 5 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (((b + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ)) 2,
      ← Real.rpow_mul (by positivity), show (5 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [sh_card_p3Unit_prod b d hb, hM2_sq]
  have hsq : ∑ y : P3Unit b × ZMod (3 ^ d),
        (p3PrefDensity c b d (p3UnitLiftEquiv b d hb y).val -
          (Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * y.1.val)) ^ 2 ≤
      2 * ∑ y : P3Unit b × ZMod (3 ^ d), (p3PrefDensity c b d (p3UnitLiftEquiv b d hb y).val) ^ 2 +
      2 * ∑ y : P3Unit b × ZMod (3 ^ d), ((Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * y.1.val)) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun y _ => by nlinarith [sq_nonneg (p3PrefDensity c b d (p3UnitLiftEquiv b d hb y).val +
      (Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * y.1.val))]
  have hdiv := div_le_div_of_nonneg_right hsq (Nat.cast_nonneg (α := ℝ) (Nat.totient (3 ^ (b + d))))
  rw [add_div, mul_div_assoc, mul_div_assoc] at hdiv
  nlinarith [hdiv, hsum_p, hsum_b, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := d)]

lemma core_small_b_pow_le {b B₀ A : ℕ} {C_l2 : ℝ} (hCl2 : 0 ≤ C_l2) (hsmall : b ≤ B₀) :
    C_l2 * ((b + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ) ≤
      (((B₀ + 1 : ℕ) : ℝ) ^ A * (C_l2 * ((B₀ + 1 : ℕ) : ℝ) ^ 3 + 1)) / ((b + 1 : ℕ) : ℝ) ^ A := by
  have hbl : ((b + 1 : ℕ) : ℝ) ≤ ((B₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ B₀ + 1)
  have h52 : ((b + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ) ≤ ((B₀ + 1 : ℕ) : ℝ) ^ 3 :=
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos b) (by norm_num : (5 / 2 : ℝ) ≤ 3)).trans
      (by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact pow_le_pow_left₀ (by positivity) hbl 3)
  refine (le_div_iff₀ (by positivity)).mpr ?_
  calc C_l2 * ((b + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ) * ((b + 1 : ℕ) : ℝ) ^ A
      ≤ C_l2 * ((B₀ + 1 : ℕ) : ℝ) ^ 3 * ((B₀ + 1 : ℕ) : ℝ) ^ A :=
          mul_le_mul (mul_le_mul_of_nonneg_left h52 hCl2) (pow_le_pow_left₀ (by positivity) hbl A) (by positivity) (by positivity)
    _ ≤ ((B₀ + 1 : ℕ) : ℝ) ^ A * (C_l2 * ((B₀ + 1 : ℕ) : ℝ) ^ 3 + 1) := by linarith [pow_nonneg (Nat.cast_nonneg (B₀ + 1) : (0 : ℝ) ≤ ((B₀ + 1 : ℕ) : ℝ)) A]

private lemma core_stat_lq_tendsto {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c))
    {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2) (A d : ℕ) (hA1 : 1 ≤ A) (hd : 1 ≤ d) :
    Tendsto (fun b : ℕ =>
      lpNorm q (fun w : P3Unit (b + d) =>
        (Nat.totient (3 ^ (b + d)) : ℝ) * syracIterDist (b + d) (b + d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val) -
        (Nat.totient (3 ^ (b + d)) : ℝ) * ((1 / (3 : ℝ) ^ d) * syracIterDist b b
          (projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val))))) atTop (𝓝 0) := by
  have hq_pos : 0 < q := by linarith
  let β : ℝ := 2 * (q - 1) / q
  let p_deg : ℕ := Nat.ceil (((A : ℝ) + 3) / (1 - β)) + 1
  obtain ⟨hβ0, h1mβ_pos, hp1, hexp_ok⟩ := core_interp_params hq1 hq2 A
  obtain ⟨C_tel, hCtel_pos, htel⟩ := core_stat_l1_telescope p_deg hp1
  let C_s : ℝ := ((d : ℝ) * C_tel) ^ (1 - β) * (Real.sqrt (176 / 3 : ℝ) * (d + 1 : ℝ) ^ 3) ^ β
  refine squeeze_zero' (g := fun b : ℕ => C_s / ((b + 1 : ℕ) : ℝ) ^ A)
    (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (lpMean_nonneg q _) _)
    (Filter.eventually_atTop.mpr ⟨1, fun b hb => ?_⟩)
    (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega : A ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))))
  have : Nonempty (P3Unit (b + d)) := core_p3Unit_nonempty (b + d) (by omega)
  have hrel : (Nat.totient (3 ^ (b + d)) : ℝ) * (1 / (3 : ℝ) ^ d) = (Nat.totient (3 ^ b) : ℝ) := by
    rw [totient_three_pow_eq_two_thirds (b + d) (by omega), totient_three_pow_eq_two_thirds b hb, pow_add]
    field_simp [pow_ne_zero d (by norm_num : (3 : ℝ) ≠ 0)]
  have hL1 : (∑ w : P3Unit (b + d), |(Nat.totient (3 ^ (b + d)) : ℝ) * syracIterDist (b + d) (b + d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val) -
      (Nat.totient (3 ^ (b + d)) : ℝ) * ((1 / (3 : ℝ) ^ d) * syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val)))|) /
      (Fintype.card (P3Unit (b + d)) : ℝ) ≤ ((d : ℝ) * C_tel) / ((b + 1 : ℕ) : ℝ) ^ p_deg := by
    rw [card_p3Unit (b + d) (by omega)]
    simp_rw [show ∀ w : P3Unit (b + d), |(Nat.totient (3 ^ (b + d)) : ℝ) * syracIterDist (b + d) (b + d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val) -
        (Nat.totient (3 ^ (b + d)) : ℝ) * ((1 / (3 : ℝ) ^ d) * syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val)))| =
        (Nat.totient (3 ^ (b + d)) : ℝ) * |syracIterDist (b + d) (b + d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val) -
        (1 / (3 : ℝ) ^ d) * syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val))| from
      fun _ => by rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)], ← Finset.mul_sum]
    rw [mul_div_cancel_left₀ _ (by exact_mod_cast (Nat.totient_pos.mpr (pow_pos (by decide) _)).ne')]
    exact (core_sum_p3Unit_le (b + d) (fun w => |syracIterDist (b + d) (b + d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w) -
      (1 / (3 : ℝ) ^ d) * syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w))|) (fun _ => abs_nonneg _)).trans
      ((Fintype.sum_equiv (shMulEquiv hc (b + d)) _
        (fun w => |syracIterDist (b + d) (b + d) w - (1 / (3 : ℝ) ^ d) * syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right b d) w)|)
        (fun _ => rfl)).trans_le (htel b d hb))
  have hL2 : (∑ w : P3Unit (b + d), ((Nat.totient (3 ^ (b + d)) : ℝ) * syracIterDist (b + d) (b + d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val) -
      (Nat.totient (3 ^ (b + d)) : ℝ) * ((1 / (3 : ℝ) ^ d) * syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val)))) ^ 2) /
      (Fintype.card (P3Unit (b + d)) : ℝ) ≤ ((Real.sqrt (176 / 3 : ℝ) * (d + 1 : ℝ) ^ 3) * ((b + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ)) ^ 2 := by
    have h0 := (p3_a1_pref_l2_poly_bound hc (b + d) 0 (by omega)).1; simp only [add_zero, pow_zero, mul_one] at h0
    have hsum1 : (∑ w : P3Unit (b + d), ((Nat.totient (3 ^ (b + d)) : ℝ) * syracIterDist (b + d) (b + d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val)) ^ 2) /
        (Fintype.card (P3Unit (b + d)) : ℝ) ≤ (44 / 3 : ℝ) * ((b + d + 1 : ℕ) : ℝ) ^ 5 := by
      rw [card_p3Unit (b + d) (by omega), ← one_div_mul_eq_div]
      exact (mul_le_mul_of_nonneg_left (core_sum_p3Unit_le (b + d) (fun w => (p3PrefDensity c (b + d) 0 w) ^ 2) fun _ => sq_nonneg _) (by positivity)).trans h0
    have hsum2 : (∑ w : P3Unit (b + d), ((Nat.totient (3 ^ b) : ℝ) * syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val))) ^ 2) /
        (Fintype.card (P3Unit (b + d)) : ℝ) ≤ (44 / 3 : ℝ) * ((b + 1 : ℕ) : ℝ) ^ 5 := by
      rw [card_p3Unit (b + d) (by omega)]
      have heq_s : ∑ w : P3Unit (b + d), ((Nat.totient (3 ^ b) : ℝ) * syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val))) ^ 2 =
          ∑ y : P3Unit b × ZMod (3 ^ d), ((Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * y.1.val)) ^ 2 :=
        (Fintype.sum_equiv (p3UnitLiftEquiv b d hb)
          (fun y => ((Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * y.1.val)) ^ 2)
          (fun z => ((Nat.totient (3 ^ b) : ℝ) * syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : ZMod (3 ^ (b + d)))⁻¹ * z.val))) ^ 2)
          (fun y => by
            have hp : projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : ZMod (3 ^ (b + d)))⁻¹ * (p3UnitLiftEquiv b d hb y).val) =
                (c : ZMod (3 ^ b))⁻¹ * y.1.val := by
              rw [map_mul, sh_proj_inv_c hc b d]; congr 1; exact congrArg (fun p => p.1.val) ((p3UnitLiftEquiv b d hb).left_inv y)
            rw [hp])).symm
      rw [heq_s]; exact core_proj_l2_avg hc b d hb
    have hbd5 : ((b + d + 1 : ℕ) : ℝ) ^ 5 ≤ (d + 1 : ℝ) ^ 6 * ((b + 1 : ℕ) : ℝ) ^ 5 :=
      (pow_le_pow_left₀ (by positivity) (by push_cast; nlinarith : ((b + d + 1 : ℕ) : ℝ) ≤ (d + 1 : ℝ) * ((b + 1 : ℕ) : ℝ)) 5).trans
        (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by decide : 5 ≤ 6)) (by positivity))
    have hrhs : ((Real.sqrt (176 / 3 : ℝ) * (d + 1 : ℝ) ^ 3) * ((b + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ)) ^ 2 =
        (176 / 3 : ℝ) * (d + 1 : ℝ) ^ 6 * ((b + 1 : ℕ) : ℝ) ^ 5 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul, ← Real.rpow_natCast (((b + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by positivity), show (5 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hsq2 : ∑ w : P3Unit (b + d), ((Nat.totient (3 ^ (b + d)) : ℝ) * syracIterDist (b + d) (b + d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val) -
          (Nat.totient (3 ^ (b + d)) : ℝ) * ((1 / (3 : ℝ) ^ d) * syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val)))) ^ 2 ≤
        2 * ∑ w : P3Unit (b + d), ((Nat.totient (3 ^ (b + d)) : ℝ) * syracIterDist (b + d) (b + d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val)) ^ 2 +
        2 * ∑ w : P3Unit (b + d), ((Nat.totient (3 ^ b) : ℝ) * syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val))) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun w _ => by
        rw [← mul_assoc, hrel]
        nlinarith [sq_nonneg ((Nat.totient (3 ^ (b + d)) : ℝ) * syracIterDist (b + d) (b + d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val) +
          (Nat.totient (3 ^ b) : ℝ) * syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val)))]
    rw [hrhs]
    have hdiv := div_le_div_of_nonneg_right hsq2 (Nat.cast_nonneg (α := ℝ) (Fintype.card (P3Unit (b + d))))
    rw [add_div, mul_div_assoc, mul_div_assoc] at hdiv
    nlinarith [hdiv, hsum1, hsum2, hbd5, one_le_pow₀ (by linarith : (1 : ℝ) ≤ (d + 1 : ℝ)) (n := 6)]
  refine (sh_holder_lq_interp _ (fun _ => abs_nonneg _) hq1 hq2 (by positivity)
    (M2 := (Real.sqrt (176 / 3 : ℝ) * (d + 1 : ℝ) ^ 3) * ((b + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ)) (by positivity) hL1 (by simpa [sq_abs] using hL2)).trans ?_
  have h1 : (((d : ℝ) * C_tel) / ((b + 1 : ℕ) : ℝ) ^ p_deg) ^ (1 - β) =
      ((d : ℝ) * C_tel) ^ (1 - β) * ((b + 1 : ℕ) : ℝ) ^ (-(p_deg : ℝ) * (1 - β)) := by
    rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast ((b + 1 : ℕ) : ℝ) p_deg,
      ← Real.rpow_mul (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by positivity)]; ring_nf
  have h2 : ((Real.sqrt (176 / 3 : ℝ) * (d + 1 : ℝ) ^ 3) * ((b + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ)) ^ β =
      (Real.sqrt (176 / 3 : ℝ) * (d + 1 : ℝ) ^ 3) ^ β * ((b + 1 : ℕ) : ℝ) ^ ((5 / 2 : ℝ) * β) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
  change (((d : ℝ) * C_tel) / ((b + 1 : ℕ) : ℝ) ^ p_deg) ^ (1 - β) *
    ((Real.sqrt (176 / 3 : ℝ) * (d + 1 : ℝ) ^ 3) * ((b + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ)) ^ β ≤ C_s / ((b + 1 : ℕ) : ℝ) ^ A
  rw [h1, h2]
  calc _ = C_s * (((b + 1 : ℕ) : ℝ) ^ (-(p_deg : ℝ) * (1 - β)) * ((b + 1 : ℕ) : ℝ) ^ ((5 / 2 : ℝ) * β)) := by dsimp [C_s]; ring
    _ = C_s * ((b + 1 : ℕ) : ℝ) ^ ((5 / 2 : ℝ) * β - (p_deg : ℝ) * (1 - β)) := by
        rw [← Real.rpow_add (by positivity)]; congr 2; ring
    _ ≤ C_s * ((b + 1 : ℕ) : ℝ) ^ (-(A : ℝ)) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos b) hexp_ok) (by positivity)
    _ = _ := by rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_eq_mul_inv]

/-! ## 2. Unconditional `T0-prefix-unshifted` Flattening (Theorem 1a) -/

private lemma core_lpNorm_ratio_tendsto {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) {q : ℝ} (hq1 : 1 ≤ q) {A d : ℕ} (hA1 : 1 ≤ A)
    {C₀ : ℝ} (Hb : (b : ℕ) → P3Unit b → ℝ) (Hpref : (b : ℕ) → 1 ≤ b → P3Unit b × ZMod (3 ^ d) → ℝ)
    (hHb_eq : ∀ b, Hb b = fun x => (Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * x.val))
    (hbd : ∀ b (hb : 1 ≤ b), lpNorm q (fun y => Hpref b hb y - Hb b y.1) ≤ C₀ / ((b + 1 : ℕ) : ℝ) ^ A) :
    Tendsto (fun b : ℕ => lpMean q (Hpref (b + 1) (Nat.succ_pos b)) / lpMean q (Hb (b + 1))) atTop (𝓝 1) := by
  have hq_pos : 0 < q := by linarith
  have hnorm_diff : Tendsto (fun b : ℕ => lpNorm q (fun y : P3Unit (b + 1) × ZMod (3 ^ d) => Hpref (b + 1) (Nat.succ_pos b) y - Hb (b + 1) y.1)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Real.rpow_nonneg (lpMean_nonneg q _) _) (fun b => hbd (b + 1) (Nat.succ_pos b))
      (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega : A ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))))
  have hge1 : ∀ b : ℕ, 1 ≤ lpNorm q (Hb (b + 1)) := fun b => by
    have : Nonempty (P3Unit (b + 1)) := core_p3Unit_nonempty (b + 1) (Nat.succ_pos b)
    have hpos : ∀ x : P3Unit (b + 1), 0 < Hb (b + 1) x := fun x => by rw [hHb_eq]; exact p3_unit_Hb_pos hc (b + 1) (Nat.succ_pos b) x
    have hk : (0 : ℝ) < (Fintype.card (P3Unit (b + 1)) : ℝ) := by exact_mod_cast Fintype.card_pos
    have hj := (convexOn_rpow hq1).map_sum_le (t := Finset.univ) (w := fun _ : P3Unit (b + 1) => (Fintype.card (P3Unit (b + 1)) : ℝ)⁻¹) (p := Hb (b + 1))
      (fun _ _ => inv_nonneg.mpr hk.le) (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hk.ne'])
      (fun x _ => Set.mem_Ici.mpr (hpos x).le)
    simp only [smul_eq_mul, inv_mul_eq_div] at hj
    have hsum1 : ∑ x : P3Unit (b + 1), Hb (b + 1) x = (Fintype.card (P3Unit (b + 1)) : ℝ) := by rw [hHb_eq]; exact sh_unit_Hb_avg_eq_one hc (b + 1) (Nat.succ_pos b)
    rw [← Finset.sum_div, hsum1, div_self hk.ne', Real.one_rpow, ← Finset.sum_div] at hj
    exact Real.one_le_rpow (hj.trans_eq (by unfold lpMean; congr 1; exact Finset.sum_congr rfl fun x _ => by rw [abs_of_pos (hpos x)])) (by positivity)
  have hpull : ∀ b : ℕ, lpNorm q (fun y : P3Unit (b + 1) × ZMod (3 ^ d) => Hb (b + 1) y.1) = lpNorm q (Hb (b + 1)) := fun b => by
    apply congrArg (· ^ (1 / q))
    change (∑ y : P3Unit (b + 1) × ZMod (3 ^ d), |Hb (b + 1) y.1| ^ q) / (Fintype.card (P3Unit (b + 1) × ZMod (3 ^ d)) : ℝ) =
      (∑ x : P3Unit (b + 1), |Hb (b + 1) x| ^ q) / (Fintype.card (P3Unit (b + 1)) : ℝ)
    rw [Fintype.card_prod, ZMod.card, Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum]
    push_cast; field_simp [pow_ne_zero d (by norm_num : (3 : ℝ) ≠ 0)]
  have hnorm_rat : Tendsto (fun b : ℕ => lpNorm q (Hpref (b + 1) (Nat.succ_pos b)) / lpNorm q (Hb (b + 1))) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub hnorm_diff) (by simpa using tendsto_const_nhds.add hnorm_diff)
      (fun b => by
        have : Nonempty (P3Unit (b + 1)) := core_p3Unit_nonempty (b + 1) (Nat.succ_pos b)
        have ht := core_lpNorm_triangle hq1 (Hpref (b + 1) (Nat.succ_pos b)) (fun y => Hb (b + 1) y.1 - Hpref (b + 1) (Nat.succ_pos b) y)
        rw [show (fun y => Hpref (b + 1) (Nat.succ_pos b) y + (Hb (b + 1) y.1 - Hpref (b + 1) (Nat.succ_pos b) y)) = fun y => Hb (b + 1) y.1 by funext _; ring,
          hpull b, show lpNorm q (fun y => Hb (b + 1) y.1 - Hpref (b + 1) (Nat.succ_pos b) y) = lpNorm q (fun y => Hpref (b + 1) (Nat.succ_pos b) y - Hb (b + 1) y.1) by
            unfold lpNorm lpMean; congr 2; exact Finset.sum_congr rfl fun _ _ => by rw [abs_sub_comm]] at ht
        rw [le_div_iff₀ (lt_of_lt_of_le zero_lt_one (hge1 b))]
        have hnn : 0 ≤ lpNorm q (fun y => Hpref (b + 1) (Nat.succ_pos b) y - Hb (b + 1) y.1) := Real.rpow_nonneg (lpMean_nonneg q _) _
        nlinarith [ht, hge1 b, hnn])
      (fun b => by
        have : Nonempty (P3Unit (b + 1)) := core_p3Unit_nonempty (b + 1) (Nat.succ_pos b)
        have ht := core_lpNorm_triangle hq1 (fun y : P3Unit (b + 1) × ZMod (3 ^ d) => Hb (b + 1) y.1) (fun y => Hpref (b + 1) (Nat.succ_pos b) y - Hb (b + 1) y.1)
        rw [show (fun y => Hb (b + 1) y.1 + (Hpref (b + 1) (Nat.succ_pos b) y - Hb (b + 1) y.1)) = Hpref (b + 1) (Nat.succ_pos b) by funext _; ring, hpull b] at ht
        rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one (hge1 b))]
        have hnn : 0 ≤ lpNorm q (fun y => Hpref (b + 1) (Nat.succ_pos b) y - Hb (b + 1) y.1) := Real.rpow_nonneg (lpMean_nonneg q _) _
        nlinarith [ht, hge1 b, hnn])
  refine ((by simpa [Real.one_rpow] using hnorm_rat.rpow_const (Or.inr hq_pos.le)) :
      Tendsto (fun b : ℕ => (lpNorm q (Hpref (b + 1) (Nat.succ_pos b)) / lpNorm q (Hb (b + 1))) ^ q) atTop (𝓝 1)).congr fun b => ?_
  unfold lpNorm
  rw [Real.div_rpow (Real.rpow_nonneg (lpMean_nonneg q _) _) (Real.rpow_nonneg (lpMean_nonneg q _) _),
    ← Real.rpow_mul (lpMean_nonneg q _), ← Real.rpow_mul (lpMean_nonneg q _), one_div_mul_cancel hq_pos.ne', Real.rpow_one, Real.rpow_one]

private lemma core_unshifted_lpNorm_bd {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c))
    {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2) (A : ℕ) (_hA1 : 1 ≤ A) (d : ℕ) (_hd : 1 ≤ d) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ b : ℕ, ∀ hb : 1 ≤ b,
      lpNorm q (fun y : P3Unit b × ZMod (3 ^ d) =>
        p3PrefDensity c b d (p3UnitLiftEquiv b d hb y).val -
        (Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * y.1.val)) ≤
      C₀ / ((b + 1 : ℕ) : ℝ) ^ A := by
  obtain ⟨c₁, _, hhi⟩ := p3_a1_pref_high_shell_twisted_l1_superpoly
  let β : ℝ := 2 * (q - 1) / q
  let p_deg : ℕ := Nat.ceil (((A : ℝ) + 3) / (1 - β)) + 1
  obtain ⟨hβ0, _, hp1, hexp_ok⟩ := core_interp_params hq1 hq2 A
  let B₀ : ℕ := max 60 (20 * ((512 * d) ^ 16 + 1))
  let C_hi : ℝ := Real.exp (Real.exp (c₁ * (p_deg : ℝ)))
  let C_l2 : ℝ := Real.sqrt (132 * (3 : ℝ) ^ d)
  let C₀ : ℝ := max ((2 : ℝ) ^ ((p_deg : ℝ) * (1 - β)) * C_hi ^ (1 - β) * C_l2 ^ β)
    (((B₀ + 1 : ℕ) : ℝ) ^ A * (C_l2 * ((B₀ + 1 : ℕ) : ℝ) ^ 3 + 1))
  refine ⟨C₀, by positivity, fun b hb => ?_⟩
  have : Nonempty (P3Unit b) := core_p3Unit_nonempty b hb
  let f : P3Unit b × ZMod (3 ^ d) → ℝ := fun y =>
    p3PrefDensity c b d (p3UnitLiftEquiv b d hb y).val -
    (Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * y.1.val)
  have hL2_diff : (∑ y : P3Unit b × ZMod (3 ^ d), (f y) ^ 2) /
      (Fintype.card (P3Unit b × ZMod (3 ^ d)) : ℝ) ≤ (C_l2 * ((b + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ)) ^ 2 :=
    core_unshifted_l2_diff_le hc b d hb
  by_cases hbig : B₀ ≤ b
  · have hb60 : 60 ≤ b := le_trans (le_max_left _ _) hbig
    have hgap : (512 * d) ^ 16 ≤ (b / 20) ^ 9 :=
      (by have := le_trans (le_max_right _ _) hbig; omega : (512 * d) ^ 16 ≤ b / 20).trans (Nat.le_self_pow (by decide) _)
    have hL1 : (∑ y : P3Unit b × ZMod (3 ^ d), |f y|) /
        (Fintype.card (P3Unit b × ZMod (3 ^ d)) : ℝ) ≤ C_hi / (b : ℝ) ^ p_deg := by
      rw [sh_card_p3Unit_prod b d hb]
      have hsum_eq : ∑ y : P3Unit b × ZMod (3 ^ d), |f y| ≤
          ∑ w : ZMod (3 ^ (b + d)), ‖p3TwistedDensity c b d 0 w -
            (Nat.totient (3 ^ b) : ℂ) * (syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w)) : ℂ)‖ := by
        rw [Fintype.sum_equiv (p3UnitLiftEquiv b d hb) _ (fun z => ‖p3TwistedDensity c b d 0 z.val -
          (Nat.totient (3 ^ b) : ℂ) * (syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : ZMod (3 ^ (b + d)))⁻¹ * z.val)) : ℂ)‖)
          (fun y => by
            have hp_eq : projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : ZMod (3 ^ (b + d)))⁻¹ * (p3UnitLiftEquiv b d hb y).val) =
                (c : ZMod (3 ^ b))⁻¹ * y.1.val := by
              rw [map_mul, sh_proj_inv_c hc b d]; congr 1; exact congrArg (fun p => p.1.val) ((p3UnitLiftEquiv b d hb).left_inv y)
            dsimp [f]; rw [hp_eq]; unfold p3TwistedDensity; rw [p3TwistedDist_zero]
            rw [show (Nat.totient (3 ^ (b + d)) : ℂ) * (p3PrefDist c b d _ : ℂ) - (Nat.totient (3 ^ b) : ℂ) * (syracIterDist b b _ : ℂ) =
              ((p3PrefDensity c b d _ - (Nat.totient (3 ^ b) : ℝ) * syracIterDist b b _ : ℝ) : ℂ) by unfold p3PrefDensity; push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs])]
        exact core_sum_p3Unit_le (b + d) _ fun _ => norm_nonneg _
      exact ((div_le_div_of_nonneg_right hsum_eq (Nat.cast_nonneg _)).trans_eq
        (sh_avg_over_units_eq c hc b d hb).2).trans (hhi p_deg hp1 b d hb60 hgap 0)
    have hint := sh_holder_lq_interp (fun y => |f y|) (fun _ => abs_nonneg _)
      hq1 hq2 (by positivity) (M2 := C_l2 * ((b + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ)) (by positivity) hL1 (by simpa [sq_abs] using hL2_diff)
    have h1 : (C_hi / (b : ℝ) ^ p_deg) ^ (1 - β) = C_hi ^ (1 - β) * (b : ℝ) ^ (-(p_deg : ℝ) * (1 - β)) := by
      rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast (b : ℝ) p_deg,
        ← Real.rpow_mul (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by positivity)]; ring_nf
    have h2 : (C_l2 * ((b + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ)) ^ β = C_l2 ^ β * ((b + 1 : ℕ) : ℝ) ^ ((5 / 2 : ℝ) * β) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
    have hfin : lpNorm q f ≤ C_hi ^ (1 - β) * C_l2 ^ β *
        ((b : ℝ) ^ (-(p_deg : ℝ) * (1 - β)) * ((b + 1 : ℕ) : ℝ) ^ ((5 / 2 : ℝ) * β)) := by
      refine hint.trans_eq ?_
      change (C_hi / (b : ℝ) ^ p_deg) ^ (1 - β) * (C_l2 * ((b + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ)) ^ β = _
      rw [h1, h2]; ring
    exact hfin.trans ((sh_asym_rpow_le hb hβ0 (by positivity) (by positivity) hexp_ok).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)))
  · exact (sh_lpNorm_le_l2 f hq1 hq2 (by positivity) hL2_diff).trans
      ((core_small_b_pow_le (by positivity) (Nat.le_of_lt (Nat.lt_of_not_ge hbig))).trans
        (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- **Unconditional `T0-prefix-unshifted` flattening (Theorem 1a).** -/
theorem p3_a1_t0_prefix_unshifted_flattening {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c))
    {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2) (A : ℕ) (hA1 : 1 ≤ A) (d : ℕ) (hd : 1 ≤ d) :
    let Hb (b : ℕ) : P3Unit b → ℝ := fun x =>
      (Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * x.val)
    let Hpref (b : ℕ) (hb : 1 ≤ b) : P3Unit b × ZMod (3 ^ d) → ℝ := fun y =>
      p3PrefDensity c b d (p3UnitLiftEquiv b d hb y).val
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ b : ℕ, ∀ hb : 1 ≤ b,
      lpNorm q (fun y => Hpref b hb y - Hb b y.1) ≤ C₁ / ((b + 1 : ℕ) : ℝ) ^ A ∧
      (1 < q → nuExpect (Hb b) (fun x => (d : ℝ) * condGamma 3 d q (rawCarry (Hb b) (Hpref b hb) x)) ≤
        C₁ / ((b + 1 : ℕ) : ℝ) ^ A)) ∧
    Tendsto (fun b : ℕ =>
      lpNorm q (fun w : P3Unit (b + d) =>
        p3PrefDensity c b d w.val - (Nat.totient (3 ^ (b + d)) : ℝ) *
          syracIterDist (b + d) (b + d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val))) atTop (𝓝 0) ∧
    Tendsto (fun b : ℕ =>
      lpMean q (Hpref (b + 1) (Nat.succ_pos b)) / lpMean q (Hb (b + 1))) atTop (𝓝 1) := by
  intro Hb Hpref
  obtain ⟨C₀, hC0_pos, hbd_raw⟩ := core_unshifted_lpNorm_bd hc hq1 hq2 A hA1 d hd
  have hmart_ok : ∀ b : ℕ, ∀ hb : 1 ≤ b, ∀ x : P3Unit b,
      (∑ c' : ZMod (3 ^ d), Hpref b hb (x, c')) / (Fintype.card (ZMod (3 ^ d)) : ℝ) = Hb b x := fun b hb x => by
    dsimp [Hpref, Hb]; unfold p3PrefDensity
    rw [← Finset.mul_sum, sh_pref_sum_eq hc b d hb x, ZMod.card, Nat.cast_pow, Nat.cast_ofNat,
      totient_three_pow_eq_two_thirds (b + d) (by omega), totient_three_pow_eq_two_thirds b hb, pow_add]
    field_simp [pow_ne_zero d (by norm_num : (3 : ℝ) ≠ 0)]
  have hpref_tend : Tendsto (fun b : ℕ => lpNorm q (fun w : P3Unit (b + d) =>
      p3PrefDensity c b d w.val - (Nat.totient (3 ^ (b + d)) : ℝ) * ((1 / (3 : ℝ) ^ d) *
        syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val))))) atTop (𝓝 0) :=
    squeeze_zero' (g := fun b : ℕ => C₀ / ((b + 1 : ℕ) : ℝ) ^ A)
      (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (lpMean_nonneg q _) _)
      (Filter.eventually_atTop.mpr ⟨1, fun b hb => by
        have heq_mean : lpMean q (fun w : P3Unit (b + d) => p3PrefDensity c b d w.val -
            (Nat.totient (3 ^ (b + d)) : ℝ) * ((1 / (3 : ℝ) ^ d) * syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val)))) =
            lpMean q (fun y : P3Unit b × ZMod (3 ^ d) => Hpref b hb y - Hb b y.1) := by
          unfold lpMean; rw [card_p3Unit (b + d) (by omega), sh_card_p3Unit_prod b d hb]; congr 1
          symm; exact Fintype.sum_equiv (p3UnitLiftEquiv b d hb) _ _ fun y => by
            have hp_eq : projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : ZMod (3 ^ (b + d)))⁻¹ * (p3UnitLiftEquiv b d hb y).val) =
                (c : ZMod (3 ^ b))⁻¹ * y.1.val := by
              rw [map_mul, sh_proj_inv_c hc b d]; congr 1; exact congrArg (fun p => p.1.val) ((p3UnitLiftEquiv b d hb).left_inv y)
            have hrel : (Nat.totient (3 ^ (b + d)) : ℝ) * (1 / (3 : ℝ) ^ d) = (Nat.totient (3 ^ b) : ℝ) := by
              rw [totient_three_pow_eq_two_thirds (b + d) (by omega), totient_three_pow_eq_two_thirds b hb, pow_add]
              field_simp [pow_ne_zero d (by norm_num : (3 : ℝ) ≠ 0)]
            dsimp [Hpref, Hb]; rw [hp_eq, ← mul_assoc, hrel]
        exact (congrArg (· ^ (1 / q)) heq_mean).trans_le (hbd_raw b hb)⟩)
      (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega : A ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))))
  have hdiff_stat : Tendsto (fun b : ℕ => lpNorm q (fun w : P3Unit (b + d) =>
      p3PrefDensity c b d w.val - (Nat.totient (3 ^ (b + d)) : ℝ) * syracIterDist (b + d) (b + d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val))) atTop (𝓝 0) :=
    squeeze_zero
      (g := fun b : ℕ =>
        lpNorm q (fun w : P3Unit (b + d) =>
          p3PrefDensity c b d w.val - (Nat.totient (3 ^ (b + d)) : ℝ) * ((1 / (3 : ℝ) ^ d) *
            syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val)))) +
        lpNorm q (fun w : P3Unit (b + d) =>
          (Nat.totient (3 ^ (b + d)) : ℝ) * syracIterDist (b + d) (b + d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val) -
          (Nat.totient (3 ^ (b + d)) : ℝ) * ((1 / (3 : ℝ) ^ d) * syracIterDist b b
            (projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val)))))
      (fun _ => Real.rpow_nonneg (lpMean_nonneg q _) _)
      (fun b => by
        have : Nonempty (P3Unit (b + d)) := core_p3Unit_nonempty (b + d) (by omega)
        let f1 : P3Unit (b + d) → ℝ := fun w => p3PrefDensity c b d w.val -
          (Nat.totient (3 ^ (b + d)) : ℝ) * ((1 / (3 : ℝ) ^ d) * syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val)))
        let f2 : P3Unit (b + d) → ℝ := fun w =>
          (Nat.totient (3 ^ (b + d)) : ℝ) * ((1 / (3 : ℝ) ^ d) * syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val))) -
          (Nat.totient (3 ^ (b + d)) : ℝ) * syracIterDist (b + d) (b + d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val)
        have hadd_eq : (fun w : P3Unit (b + d) => p3PrefDensity c b d w.val - (Nat.totient (3 ^ (b + d)) : ℝ) *
            syracIterDist (b + d) (b + d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val)) = fun w => f1 w + f2 w :=
          funext fun _ => by dsimp [f1, f2]; ring
        have hf2_eq : lpNorm q f2 = lpNorm q (fun w : P3Unit (b + d) =>
            (Nat.totient (3 ^ (b + d)) : ℝ) * syracIterDist (b + d) (b + d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val) -
            (Nat.totient (3 ^ (b + d)) : ℝ) * ((1 / (3 : ℝ) ^ d) * syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w.val)))) :=
          congrArg (· ^ (1 / q)) (congrArg (· / _) (Finset.sum_congr rfl fun _ _ => by dsimp [f2]; rw [abs_sub_comm]))
        rw [hadd_eq]; exact (core_lpNorm_triangle hq1 f1 f2).trans_eq (by rw [hf2_eq]))
      (by
        have hsum := hpref_tend.add (core_stat_lq_tendsto hc hq1 hq2 A d hA1 hd)
        rwa [add_zero] at hsum)
  refine ⟨⟨max C₀ (q / ((q - 1) * Real.log 3) * C₀), by positivity, fun b hb => ?_⟩, hdiff_stat,
    core_lpNorm_ratio_tendsto hc hq1 hA1 Hb Hpref (fun _ => rfl) hbd_raw⟩
  refine ⟨(hbd_raw b hb).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)), fun hq_gt1 => ?_⟩
  have : Nonempty (P3Unit b) := core_p3Unit_nonempty b hb
  have h1 : nuExpect (Hb b) (fun x => (d : ℝ) * condGamma 3 d q (rawCarry (Hb b) (Hpref b hb) x)) ≤
      (q / ((q - 1) * Real.log 3)) * lpNorm q (fun y => Hpref b hb y - Hb b y.1) :=
    pref_carry_minkowski_jensen_c0_free (κ := P3Unit b) (γ := ZMod (3 ^ d)) (p := 3) (d := d)
      (by decide) hd hq_gt1 (p3_unit_Hb_pos hc b hb) (fun _ => p3PrefDensity_nonneg c b d _) (hmart_ok b hb)
  have h2 : (q / ((q - 1) * Real.log 3)) * lpNorm q (fun y => Hpref b hb y - Hb b y.1) ≤
      (q / ((q - 1) * Real.log 3)) * (C₀ / ((b + 1 : ℕ) : ℝ) ^ A) :=
    mul_le_mul_of_nonneg_left (hbd_raw b hb) (div_nonneg (by linarith)
      (mul_nonneg (sub_nonneg.mpr hq_gt1.le) (Real.log_pos (by norm_num)).le))
  have h3 : (q / ((q - 1) * Real.log 3)) * (C₀ / ((b + 1 : ℕ) : ℝ) ^ A) ≤
      max C₀ (q / ((q - 1) * Real.log 3) * C₀) / ((b + 1 : ℕ) : ℝ) ^ A := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  exact (h1.trans h2).trans h3

end

end CollatzAnalytic.KrasikovT0PrefixFlatteningUnshifted

/- APAF Bioinformatics | KrasikovT0PrefixFlatteningUnshifted.lean | Approved | 2026-12-28 -/
