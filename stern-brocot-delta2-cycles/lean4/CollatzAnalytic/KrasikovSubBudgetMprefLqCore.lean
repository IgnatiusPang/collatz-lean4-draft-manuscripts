/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovSubBudgetMprefLqBase

/-!
# Sub-Budget `ExactPrefixGood` `L^{q'}` Bound & Polynomial-Block `T0-prefix-unshifted` (`SB #724`)

Unconditional, non-closing Side-A formalisation on `p = 3`, all `3 ∤ c`, `α = 1`
(`collatz_conjecture_closed = false`, `wall3_q1_closed = false`; zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides, zero legacy `#613`/`#614`/`#689`
hub imports):

1. Re-exports Theorem 1 (`p3_a1_pref_subbudget_lq_poly_bound`,
   `p3_a1_pref_subbudget_lq_poly_bound_of_le_budget`) and shared definitions from
   `KrasikovSubBudgetMprefLqBase`.
2. **Polynomial-block `T0-prefix-unshifted` upgrade** (`p3_a1_t0_prefix_unshifted_polyblock_upgrade`):
   interpolates Theorem 1 at `q' = (q + 2) / 2` with `p3_a1_pref_high_shell_twisted_l1_superpoly`
   to upgrade `T0-prefix-unshifted` from `d = O(log b)` to `(512 * d)^16 ≤ (b / 20)^9` with
   `d`-independent constants `C₁(q, A)` and `C_unif(q)`, covering `L^q` distance to `H_b`,
   uniform `L^q` boundedness, and the `nuExpect` carry Rényi deficit bound for `1 < q < 2`.
3. **Sharp `T0-prefix-shifted` CLT lower bound** (`p3_a1_t0_prefix_shifted_clt_lower_bound`):
   `‖twistedStepChar (π / 3^(d - 1))‖^b ≤ lpNorm q (‖p3TwistedDensity ...‖)`, proving `T0-prefix-shifted`
   fails on polynomial blocks and `SB #723`'s `O(log b)` range is asymptotically sharp.
4. **Unconditional Wieferich `p = 1093` Q2 refutation** (`exactSecondMomentB1_eq_collision_sum`,
   `wieferich_1093_subadditive_collision_refutation`): exact kernel-verified
   `orderOf (2 : ZMod 1093) = 364` and `orderOf (2 : ZMod (1093^2)) = 364` (zero `native_decide`)
   showing `Off_{1,1} = 1093 * Off_{1,0}` and `D_{1,1,2} + E[H_1^2] < E[H_{1,1}^2]` at `q_0 = 999/1000`.
5. **Non-vacuity witness & principal theorem**
   (`krasikov_subbudget_nonvacuity_and_wieferich_witness`,
   `krasikov_subbudget_mpref_lq_and_polyblock_t0_prefix_core`).

Scope limit: `collatz_conjecture_closed = false`, `wall3_q1_closed = false`. Does not prove
uniform `O_{q,θ}(1)` boundedness on `b^{9/16} ≪ d ≤ θ b`, `p = 5` unfrozen flattening, or `T2`/`Q1`.
-/

namespace CollatzAnalytic.KrasikovSubBudgetMprefLqCore

noncomputable section

open scoped BigOperators Classical
open Complex Real CollatzLean CollatzAnalytic CollatzSynthesis CollatzSynthesis.Tier3BClosure
open CollatzAnalytic.KrasikovRawCarryMartingaleFlatteningBase
open CollatzAnalytic.KrasikovT0PrefixFlatteningBase
open CollatzAnalytic.KrasikovT0PrefixFlatteningShifted
open CollatzAnalytic.KrasikovT0PrefixFlatteningUnshifted
open CollatzAnalytic.KrasikovSubBudgetMprefLqBase

export CollatzAnalytic.KrasikovSubBudgetMprefLqBase
  (p3HbOnUnit p3PrefDensityOnUnit p3TwistedDensityOnUnit
   diagCollisionB1 offDiagCollisionB1 exactSecondMomentB1
   p3_a1_pref_subbudget_lq_poly_bound p3_a1_pref_subbudget_lq_poly_bound_of_le_budget)

/-! ## 1. Polynomial-Block `T0-prefix-unshifted` Upgrade (Theorem 2) -/

private lemma sb_stationary_lp_uniform_on_unit {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c))
    {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    ∃ C_hb : ℝ, 0 < C_hb ∧ ∀ b : ℕ, 1 ≤ b → lpNorm q (p3HbOnUnit c b) ≤ C_hb := by
  obtain ⟨C_stat, hCs_pos, hst⟩ := unconditional_stationary_lp_uniform_bound q hq1 hq2
  refine ⟨(2 / 3 : ℝ) ^ ((q - 1) / q) * C_stat ^ (1 / q), by positivity, fun b hb => ?_⟩
  have hq_pos : 0 < q := by linarith
  have hmean : lpMean q (p3HbOnUnit c b) ≤ (2 / 3 : ℝ) ^ (q - 1) * C_stat := by
    have hφ := totient_three_pow_eq_two_thirds b hb
    have hsum_le : ∑ x : P3Unit b, |p3HbOnUnit c b x| ^ q ≤
        (2 / 3 : ℝ) ^ q * ∑ w : ZMod (3 ^ b), ((3 : ℝ) ^ b * syracIterDist b b w) ^ q := by
      refine (core_sum_p3Unit_le b (fun w => |(Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * w)| ^ q)
        fun _ => Real.rpow_nonneg (abs_nonneg _) q).trans_eq ?_
      have hreidx : ∑ w : ZMod (3 ^ b), |(Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * w)| ^ q =
          ∑ w : ZMod (3 ^ b), |(Nat.totient (3 ^ b) : ℝ) * syracIterDist b b w| ^ q :=
        Fintype.sum_equiv (shMulEquiv hc b) _ _ fun _ => rfl
      rw [hreidx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (syracIterDist_nonneg b b w)), hφ, mul_assoc,
        Real.mul_rpow (by norm_num) (mul_nonneg (by positivity) (syracIterDist_nonneg b b w))]
    unfold lpMean; rw [card_p3Unit b hb, hφ]
    calc (∑ x : P3Unit b, |p3HbOnUnit c b x| ^ q) / ((2 / 3 : ℝ) * (3 : ℝ) ^ b)
        ≤ ((2 / 3 : ℝ) ^ q * ∑ w : ZMod (3 ^ b), ((3 : ℝ) ^ b * syracIterDist b b w) ^ q) / ((2 / 3 : ℝ) * (3 : ℝ) ^ b) :=
          div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = (2 / 3 : ℝ) ^ (q - 1) * ((1 / (3 : ℝ) ^ b) * ∑ w : ZMod (3 ^ b), ((3 : ℝ) ^ b * syracIterDist b b w) ^ q) := by
          rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2 / 3), Real.rpow_one]; ring
      _ ≤ (2 / 3 : ℝ) ^ (q - 1) * C_stat := mul_le_mul_of_nonneg_left (hst b hb) (by positivity)
  exact (Real.rpow_le_rpow (lpMean_nonneg q _) hmean (by positivity)).trans_eq (by
    rw [Real.mul_rpow (by positivity) hCs_pos.le, ← Real.rpow_mul (by norm_num)]; congr 2; ring)

private lemma sb_lpNorm_le_of_lt {α : Type*} [Fintype α] [Nonempty α]
    {q q' : ℝ} (hq_pos : 0 < q) (hqq' : q < q') (f : α → ℝ) :
    lpNorm q f ≤ lpNorm q' f := by
  have hk : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have hj := (convexOn_rpow ((one_le_div hq_pos).mpr hqq'.le)).map_sum_le
    (t := Finset.univ) (w := fun _ => (Fintype.card α : ℝ)⁻¹)
    (p := fun y => |f y| ^ q) (fun _ _ => inv_nonneg.mpr hk.le)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hk.ne'])
    (fun _ _ => Set.mem_Ici.mpr (Real.rpow_nonneg (abs_nonneg _) q))
  simp only [smul_eq_mul, inv_mul_eq_div, ← Finset.sum_div] at hj
  have hrew : (∑ y, (|f y| ^ q) ^ (q' / q)) = ∑ y, |f y| ^ q' :=
    Finset.sum_congr rfl fun _ _ => by rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hq_pos.ne']
  rw [hrew] at hj
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (lpMean_nonneg q f) _) hj (div_nonneg zero_le_one (by linarith : 0 ≤ q'))
  rwa [← Real.rpow_mul (lpMean_nonneg q f), show q' / q * (1 / q') = 1 / q by field_simp [(by linarith : q' ≠ 0), hq_pos.ne']] at h1

private lemma sb_budget_of_gap {q' s_gap δ : ℝ} (hq'1 : 1 < q') (hs_pos : 0 < s_gap)
    (hsgap_eq : s_gap = ((2 : ℝ) ^ q' - 1) / (3 : ℝ) ^ (q' - 1))
    (hδ_eq : δ = Real.log s_gap / ((q' - 1) * Real.log 3)) (hδ_pos : 0 < δ)
    {b d : ℕ} (hgap : (512 * d) ^ 16 ≤ (b / 20) ^ 9) (hb_ge : (1 / δ) ^ 16 ≤ (b : ℝ)) :
    (3 : ℝ) ^ ((q' - 1) * ((b + d : ℕ) : ℝ)) ≤ ((2 : ℝ) ^ q' - 1) ^ b := by
  have hb1 : 1 ≤ b := by
    by_contra h0; push Not at h0
    have : (b : ℝ) = 0 := by exact_mod_cast (by omega : b = 0)
    linarith [pow_pos (div_pos one_pos hδ_pos) 16]
  have h1 : (d : ℝ) ^ 16 ≤ (b : ℝ) ^ 9 := by
    exact_mod_cast ((Nat.pow_le_pow_left (by omega : d ≤ 512 * d) 16).trans hgap).trans
      (Nat.pow_le_pow_left (Nat.div_le_self b 20) 9)
  have h16 : (1 : ℝ) ≤ δ ^ 16 * (b : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hb_ge (pow_nonneg hδ_pos.le 16)
    have hlhs : δ ^ 16 * (1 / δ) ^ 16 = 1 := by
      rw [one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero 16 hδ_pos.ne')]
    linarith [h1, hlhs]
  have hδb7 : (1 : ℝ) ≤ δ ^ 16 * (b : ℝ) ^ 7 := by
    have hb_le7 : (b : ℝ) ≤ (b : ℝ) ^ 7 := by
      have h1 : (b : ℝ) ^ 1 ≤ (b : ℝ) ^ 7 := pow_le_pow_right₀ (by exact_mod_cast hb1 : (1 : ℝ) ≤ b) (by decide)
      simpa using h1
    exact h16.trans (mul_le_mul_of_nonneg_left hb_le7 (pow_nonneg hδ_pos.le 16))
  have h2 : (d : ℝ) ^ 16 ≤ (δ * (b : ℝ)) ^ 16 := by
    rw [mul_pow]
    calc (d : ℝ) ^ 16 ≤ 1 * (b : ℝ) ^ 9 := by linarith
      _ ≤ (δ ^ 16 * (b : ℝ) ^ 7) * (b : ℝ) ^ 9 := mul_le_mul_of_nonneg_right hδb7 (by positivity)
      _ = δ ^ 16 * (b : ℝ) ^ 16 := by rw [mul_assoc, ← pow_add]
  have hd_le_δb : (d : ℝ) ≤ δ * (b : ℝ) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 16 ≠ 0)).mp h2
  have hlog_le : (d : ℝ) * ((q' - 1) * Real.log 3) ≤ (b : ℝ) * Real.log s_gap := by
    have hmul := mul_le_mul_of_nonneg_right hd_le_δb (mul_pos (by linarith : 0 < q' - 1) (Real.log_pos (by norm_num : (1 : ℝ) < 3))).le
    rw [hδ_eq] at hmul; field_simp [(by linarith : q' - 1 ≠ 0), (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'] at hmul ⊢; linarith
  have h3d : (3 : ℝ) ^ ((q' - 1) * (d : ℝ)) ≤ s_gap ^ b := by
    have := Real.exp_le_exp.mpr hlog_le
    rw [show (d : ℝ) * ((q' - 1) * Real.log 3) = Real.log 3 * ((q' - 1) * (d : ℝ)) by ring,
      show (b : ℝ) * Real.log s_gap = Real.log s_gap * (b : ℝ) by ring,
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), ← Real.rpow_def_of_pos hs_pos, Real.rpow_natCast] at this
    exact this
  have hm := mul_le_mul_of_nonneg_left h3d (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) ((q' - 1) * (b : ℝ)))
  have hl : (3 : ℝ) ^ ((q' - 1) * (b : ℝ)) * (3 : ℝ) ^ ((q' - 1) * (d : ℝ)) =
      (3 : ℝ) ^ ((q' - 1) * ((b + d : ℕ) : ℝ)) := by rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
  have hr : (3 : ℝ) ^ ((q' - 1) * (b : ℝ)) * s_gap ^ b = ((2 : ℝ) ^ q' - 1) ^ b := by
    rw [show (3 : ℝ) ^ ((q' - 1) * (b : ℝ)) = ((3 : ℝ) ^ (q' - 1)) ^ b by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ (q' - 1)) b, ← Real.rpow_mul (by norm_num)], ← mul_pow]
    congr 1; rw [hsgap_eq]; field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (q' - 1)).ne']
  linarith [hm, hl, hr]

/-- **Theorem 2 (Polynomial-block upgrade of `T0-prefix-unshifted` to `(512 * d)^16 ≤ (b / 20)^9`):**
Upgrades `SB #723`'s `T0-prefix-unshifted` from `d = O(log b)` to `d ≤ c₀ * b^{9/16}` with
completely `d`-independent constants `C₁(q, A)` and `C_unif(q)` across all `3 ∤ c`, `1 ≤ q < 2`,
and `A ≥ 1`, including the `nuExpect` carry Rényi deficit bound for `1 < q < 2`. -/
theorem p3_a1_t0_prefix_unshifted_polyblock_upgrade {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c))
    {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2) (A : ℕ) (hA1 : 1 ≤ A) :
    ∃ C₁ C_unif : ℝ, 0 < C₁ ∧ 0 < C_unif ∧
      ∀ b d : ℕ, ∀ hb : 1 ≤ b, (512 * d) ^ 16 ≤ (b / 20) ^ 9 →
      lpNorm q (fun y => p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1) ≤
        C₁ / ((b + 1 : ℕ) : ℝ) ^ A ∧
      lpNorm q (p3PrefDensityOnUnit c b d hb) ≤ C_unif ∧
      (1 < q →
        nuExpect (p3HbOnUnit c b) (fun x => (d : ℝ) *
          condGamma 3 d q (rawCarry (p3HbOnUnit c b) (p3PrefDensityOnUnit c b d hb) x)) ≤
          (q / ((q - 1) * Real.log 3)) * C₁ / ((b + 1 : ℕ) : ℝ) ^ A) := by
  obtain ⟨c₁, _, hhi⟩ := p3_a1_pref_high_shell_twisted_l1_superpoly
  have hmart_ok : ∀ b d : ℕ, ∀ hb : 1 ≤ b, ∀ x : P3Unit b,
      (∑ c' : ZMod (3 ^ d), p3PrefDensityOnUnit c b d hb (x, c')) / (Fintype.card (ZMod (3 ^ d)) : ℝ) =
        p3HbOnUnit c b x := fun b d hb x => by
    unfold p3PrefDensityOnUnit p3HbOnUnit p3PrefDensity
    rw [← Finset.mul_sum, sh_pref_sum_eq hc b d hb x, ZMod.card, Nat.cast_pow, Nat.cast_ofNat,
      totient_three_pow_eq_two_thirds (b + d) (by omega), totient_three_pow_eq_two_thirds b hb, pow_add]
    field_simp [pow_ne_zero d (by norm_num : (3 : ℝ) ≠ 0)]
  have hl1_eq : ∀ b d : ℕ, ∀ hb : 1 ≤ b, 60 ≤ b → (512 * d) ^ 16 ≤ (b / 20) ^ 9 →
      ∀ p_deg : ℕ, 1 ≤ p_deg →
      (∑ y : P3Unit b × ZMod (3 ^ d), |p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1|) /
        (Fintype.card (P3Unit b × ZMod (3 ^ d)) : ℝ) ≤
        Real.exp (Real.exp (c₁ * (p_deg : ℝ))) / (b : ℝ) ^ p_deg := fun b d hb hb60 hgap p_deg hp1 => by
    rw [sh_card_p3Unit_prod b d hb]
    have hsum_eq : ∑ y : P3Unit b × ZMod (3 ^ d), |p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1| ≤
        ∑ w : ZMod (3 ^ (b + d)), ‖p3TwistedDensity c b d 0 w -
          (Nat.totient (3 ^ b) : ℂ) * (syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : ZMod (3 ^ (b + d)))⁻¹ * w)) : ℂ)‖ := by
      rw [Fintype.sum_equiv (p3UnitLiftEquiv b d hb) _ (fun z => ‖p3TwistedDensity c b d 0 z.val -
        (Nat.totient (3 ^ b) : ℂ) * (syracIterDist b b (projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : ZMod (3 ^ (b + d)))⁻¹ * z.val)) : ℂ)‖)
        (fun y => by
          have hp_eq : projMod3Pow (b + d) b (Nat.le_add_right b d) ((c : ZMod (3 ^ (b + d)))⁻¹ * (p3UnitLiftEquiv b d hb y).val) =
              (c : ZMod (3 ^ b))⁻¹ * y.1.val := by
            rw [map_mul, sh_proj_inv_c hc b d]; congr 1
            exact congrArg (fun p => p.1.val) ((p3UnitLiftEquiv b d hb).left_inv y)
          unfold p3PrefDensityOnUnit p3HbOnUnit p3TwistedDensity
          rw [hp_eq, p3TwistedDist_zero,
            show (Nat.totient (3 ^ (b + d)) : ℂ) * (p3PrefDist c b d _ : ℂ) - (Nat.totient (3 ^ b) : ℂ) * (syracIterDist b b _ : ℂ) =
              ((p3PrefDensity c b d _ - (Nat.totient (3 ^ b) : ℝ) * syracIterDist b b _ : ℝ) : ℂ) by
                unfold p3PrefDensity; push_cast; ring, Complex.norm_real, Real.norm_eq_abs])]
      exact core_sum_p3Unit_le (b + d) _ fun _ => norm_nonneg _
    exact ((div_le_div_of_nonneg_right hsum_eq (Nat.cast_nonneg _)).trans_eq
      (sh_avg_over_units_eq c hc b d hb).2).trans (hhi p_deg hp1 b d hb60 hgap 0)
  by_cases hqe : q = 1
  · subst hqe
    let C₁ : ℝ := (2 : ℝ) ^ A * Real.exp (Real.exp (c₁ * (A : ℝ)))
    refine ⟨C₁, 1, by positivity, by norm_num, fun b d hb hgap => ?_⟩
    have : Nonempty (P3Unit b) := core_p3Unit_nonempty b hb
    have hdiff : lpNorm 1 (fun y => p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1) ≤ C₁ / ((b + 1 : ℕ) : ℝ) ^ A := by
      by_cases h60 : 60 ≤ b
      · have hbp : ((b + 1 : ℕ) : ℝ) ^ A ≤ (2 : ℝ) ^ A * (b : ℝ) ^ A :=
          (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : b + 1 ≤ 2 * b)) A).trans_eq (mul_pow _ _ _)
        have hnorm1 : lpNorm 1 (fun y => p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1) =
            (∑ y : P3Unit b × ZMod (3 ^ d), |p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1|) /
              (Fintype.card (P3Unit b × ZMod (3 ^ d)) : ℝ) := by unfold lpNorm lpMean; simp [Real.rpow_one]
        rw [hnorm1]; exact (hl1_eq b d hb h60 hgap A hA1).trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
          dsimp [C₁]; nlinarith [Real.exp_pos (Real.exp (c₁ * (A : ℝ))), hbp]))
      · have hd0 : d = 0 := by
          by_contra hd_ne
          have h1 : (512 : ℕ) ^ 16 ≤ (b / 20) ^ 9 := (Nat.pow_le_pow_left (by omega : 512 ≤ 512 * d) 16).trans hgap
          have h2 : (b / 20) ^ 9 ≤ 2 ^ 9 := Nat.pow_le_pow_left (by omega) 9
          norm_num at h1 h2; omega
        subst hd0
        have hz : ∀ y : P3Unit b × ZMod (3 ^ 0), p3PrefDensityOnUnit c b 0 hb y - p3HbOnUnit c b y.1 = 0 := fun y => by
          have := hmart_ok b 0 hb y.1
          have hss : Subsingleton (ZMod (3 ^ 0)) := by change Subsingleton (ZMod 1); infer_instance
          have huniv : (Finset.univ : Finset (ZMod (3 ^ 0))) = {y.2} := by ext z; simp [Subsingleton.elim z default, Subsingleton.elim y.2 default]; rfl
          rw [huniv, Finset.sum_singleton, ZMod.card, show ((3 ^ 0 : ℕ) : ℝ) = 1 by norm_num, div_one] at this; linarith
        simp [lpNorm, lpMean, hz]; positivity
    have hnorm_pref : lpNorm 1 (p3PrefDensityOnUnit c b d hb) ≤ 1 := by
      unfold lpNorm lpMean; simp only [one_div_one, Real.rpow_one]
      have hsum : ∑ y : P3Unit b × ZMod (3 ^ d), |p3PrefDensityOnUnit c b d hb y| = (Fintype.card (P3Unit b × ZMod (3 ^ d)) : ℝ) := by
        rw [Fintype.sum_prod_type]
        calc ∑ x : P3Unit b, ∑ c' : ZMod (3 ^ d), |p3PrefDensityOnUnit c b d hb (x, c')|
            = ∑ x : P3Unit b, ∑ c' : ZMod (3 ^ d), p3PrefDensityOnUnit c b d hb (x, c') :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => abs_of_nonneg (p3PrefDensity_nonneg c b d _)
          _ = ∑ x : P3Unit b, (Fintype.card (ZMod (3 ^ d)) : ℝ) * p3HbOnUnit c b x :=
              Finset.sum_congr rfl fun x _ => by
                have := hmart_ok b d hb x
                field_simp [show (Fintype.card (ZMod (3 ^ d)) : ℝ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero] at this; linarith
          _ = (Fintype.card (ZMod (3 ^ d)) : ℝ) * ∑ x : P3Unit b, p3HbOnUnit c b x := by rw [← Finset.mul_sum]
          _ = (Fintype.card (P3Unit b × ZMod (3 ^ d)) : ℝ) := by
              rw [show ∑ x : P3Unit b, p3HbOnUnit c b x = (Fintype.card (P3Unit b) : ℝ) from sh_unit_Hb_avg_eq_one hc b hb,
                Fintype.card_prod]; push_cast; ring
      rw [hsum, div_self (by exact_mod_cast Fintype.card_pos (α := P3Unit b × ZMod (3 ^ d)) |>.ne')]
    exact ⟨hdiff, hnorm_pref, fun h => absurd rfl (ne_of_gt h)⟩
  · have hq_gt1 : 1 < q := lt_of_le_of_ne hq1 (Ne.symm hqe)
    set q' : ℝ := (q + 2) / 2
    have hq'_lo : q < q' := by dsimp [q']; linarith
    have hq'_hi : q' < 2 := by dsimp [q']; linarith
    have hq'1 : 1 < q' := by dsimp [q']; linarith
    let C_sub : ℝ := subBudgetConst q'
    have hCsub_pos : 0 < C_sub := subBudgetConst_pos hq'1 hq'_hi
    obtain ⟨C_hb, hChb_pos, hhb_bd⟩ := sb_stationary_lp_uniform_on_unit hc hq_gt1 hq2
    set β : ℝ := q' * (q - 1) / (q * (q' - 1))
    have hβ_pos : 0 < β := div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
    have h1mβ_pos : 0 < 1 - β := by
      dsimp [β]; rw [show 1 - q' * (q - 1) / (q * (q' - 1)) = (q' - q) / (q * (q' - 1)) by
        field_simp [(by linarith : q ≠ 0), (by linarith : q' - 1 ≠ 0)]; ring]
      exact div_pos (by linarith) (mul_pos (by linarith) (by linarith))
    set p_deg : ℕ := Nat.ceil (((A : ℝ) + 2 * β) / (1 - β)) + 1
    have hp1 : 1 ≤ p_deg := by omega
    have hexp_ok : 2 * β - (p_deg : ℝ) * (1 - β) ≤ -(A : ℝ) := by
      linarith [(div_le_iff₀ h1mβ_pos).mp ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _ : _ ≤ (p_deg : ℝ)))]
    set s_gap : ℝ := ((2 : ℝ) ^ q' - 1) / (3 : ℝ) ^ (q' - 1)
    have hsgap_gt1 : 1 < s_gap := (one_lt_div (Real.rpow_pos_of_pos (by norm_num) _)).mpr (sb_two_rpow_sub_one_gt_three_rpow hq'1 hq'_hi)
    set δ : ℝ := Real.log s_gap / ((q' - 1) * Real.log 3)
    have hδ_pos : 0 < δ := div_pos (Real.log_pos hsgap_gt1) (mul_pos (by linarith) (Real.log_pos (by norm_num)))
    let B₀ : ℕ := max 60 (Nat.ceil ((1 / δ) ^ 16) + 1)
    let C_hi : ℝ := Real.exp (Real.exp (c₁ * (p_deg : ℝ)))
    let C_big : ℝ := (2 : ℝ) ^ ((p_deg : ℝ) * (1 - β)) * C_hi ^ (1 - β) * (2 * C_sub) ^ β
    let C_small : ℝ := ((B₀ + 1 : ℕ) : ℝ) ^ A * (C_sub * ((B₀ + 1 : ℕ) : ℝ) ^ 2 * ((3 : ℝ) ^ (2 * B₀) + 1))
    let C₁ : ℝ := max C_big C_small
    refine ⟨C₁, C₁ + C_hb, by positivity, by positivity, fun b d hb hgap => ?_⟩
    have : Nonempty (P3Unit b) := core_p3Unit_nonempty b hb
    have hdiff : lpNorm q (fun y => p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1) ≤ C₁ / ((b + 1 : ℕ) : ℝ) ^ A := by
      let f : P3Unit b × ZMod (3 ^ d) → ℝ := fun y => p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1
      have hpull_hb : lpNorm q' (fun y : P3Unit b × ZMod (3 ^ d) => p3HbOnUnit c b y.1) = lpNorm q' (p3PrefDensityOnUnit c b 0 hb) := by
        apply congrArg (· ^ (1 / q'))
        change (∑ y : P3Unit b × ZMod (3 ^ d), |p3HbOnUnit c b y.1| ^ q') / (Fintype.card (P3Unit b × ZMod (3 ^ d)) : ℝ) =
          (∑ y : P3Unit b × ZMod (3 ^ 0), |p3PrefDensityOnUnit c b 0 hb y| ^ q') / (Fintype.card (P3Unit b × ZMod (3 ^ 0)) : ℝ)
        have h0_eq : ∀ x : P3Unit b, ∀ z : ZMod (3 ^ 0), p3PrefDensityOnUnit c b 0 hb (x, z) = p3HbOnUnit c b x := fun x z => by
          have := hmart_ok b 0 hb x
          have hss : Subsingleton (ZMod (3 ^ 0)) := by change Subsingleton (ZMod 1); infer_instance
          have huniv : (Finset.univ : Finset (ZMod (3 ^ 0))) = {z} := by ext u; simp [Subsingleton.elim u default, Subsingleton.elim z default]; rfl
          rw [huniv, Finset.sum_singleton, ZMod.card, show ((3 ^ 0 : ℕ) : ℝ) = 1 by norm_num, div_one] at this; exact this
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card]
        simp_rw [h0_eq, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum]
        push_cast; field_simp [pow_ne_zero d (by norm_num : (3 : ℝ) ≠ 0)]
      have hneg_eq : lpNorm q' (fun y : P3Unit b × ZMod (3 ^ d) => -p3HbOnUnit c b y.1) = lpNorm q' (fun y : P3Unit b × ZMod (3 ^ d) => p3HbOnUnit c b y.1) := by
        unfold lpNorm lpMean; congr 2; exact Finset.sum_congr rfl fun _ _ => by rw [abs_neg]
      have hbud_0 : (3 : ℝ) ^ ((q' - 1) * ((b + 0 : ℕ) : ℝ)) ≤ ((2 : ℝ) ^ q' - 1) ^ b := by
        rw [add_zero, show (3 : ℝ) ^ ((q' - 1) * (b : ℝ)) = ((3 : ℝ) ^ (q' - 1)) ^ b by
          rw [← Real.rpow_natCast ((3 : ℝ) ^ (q' - 1)) b, ← Real.rpow_mul (by norm_num)]]
        exact pow_le_pow_left₀ (by positivity) (sb_two_rpow_sub_one_gt_three_rpow hq'1 hq'_hi).le b
      have hden_pos : 0 < ((2 : ℝ) ^ q' - 1) ^ b := pow_pos
        (by linarith [sb_two_rpow_sub_one_gt_three_rpow hq'1 hq'_hi, Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (q' - 1)]) b
      have hhb_lqp : lpNorm q' (p3PrefDensityOnUnit c b 0 hb) ≤ C_sub * ((b + 1 : ℕ) : ℝ) ^ 2 := by
        have hdiag0 : ((3 : ℝ) ^ ((q' - 1) * ((b + 0 : ℕ) : ℝ)) / ((2 : ℝ) ^ q' - 1) ^ b) ^ (1 / q') ≤ 1 :=
          (Real.rpow_le_rpow (by positivity) ((div_le_one hden_pos).mpr hbud_0) (by positivity)).trans_eq (Real.one_rpow _)
        have hres := p3_a1_pref_subbudget_lq_poly_bound_with_factor hc hq'1 hq'_hi b 0 hb (Nat.zero_le b)
        rwa [max_eq_left hdiag0, mul_one] at hres
      have hd_le_b : d ≤ b := by have := sb_gap_implies_d_le_b hgap; omega
      by_cases hbig : B₀ ≤ b
      · have hb60 : 60 ≤ b := le_trans (le_max_left _ _) hbig
        have hb_ge_δ : (1 / δ) ^ 16 ≤ (b : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (by have := le_trans (le_max_right _ _) hbig; omega : Nat.ceil ((1 / δ) ^ 16) ≤ b))
        have hbud_d := sb_budget_of_gap hq'1 (by linarith) rfl rfl hδ_pos hgap hb_ge_δ
        have hpref_lqp : lpNorm q' (p3PrefDensityOnUnit c b d hb) ≤ C_sub * ((b + 1 : ℕ) : ℝ) ^ 2 := by
          have hdiag_d : ((3 : ℝ) ^ ((q' - 1) * ((b + d : ℕ) : ℝ)) / ((2 : ℝ) ^ q' - 1) ^ b) ^ (1 / q') ≤ 1 :=
            (Real.rpow_le_rpow (by positivity) ((div_le_one hden_pos).mpr hbud_d) (by positivity)).trans_eq (Real.one_rpow _)
          have hres := p3_a1_pref_subbudget_lq_poly_bound_with_factor hc hq'1 hq'_hi b d hb hd_le_b
          rwa [max_eq_left hdiag_d, mul_one] at hres
        have hLqp : lpNorm q' f ≤ 2 * C_sub * ((b + 1 : ℕ) : ℝ) ^ 2 := by
          rw [show f = fun y => p3PrefDensityOnUnit c b d hb y + (-p3HbOnUnit c b y.1) from funext fun _ => by dsimp [f]; ring]
          exact (core_lpNorm_triangle hq'1.le _ _).trans (by rw [hneg_eq, hpull_hb]; linarith [hpref_lqp, hhb_lqp])
        have hint := sb_holder_interp_l1_lqp (fun y => |f y|) (fun _ => abs_nonneg _) hq_gt1 hq'_lo
          (by positivity) (Mqp := 2 * C_sub * ((b + 1 : ℕ) : ℝ) ^ 2) (by positivity)
          (hl1_eq b d hb hb60 hgap p_deg hp1) (by simpa [lpNorm, lpMean, abs_abs] using hLqp)
        have hb1_pos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
        have h1 : (C_hi / (b : ℝ) ^ p_deg) ^ (1 - β) = C_hi ^ (1 - β) * (b : ℝ) ^ (-(p_deg : ℝ) * (1 - β)) := by
          rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast (b : ℝ) p_deg,
            ← Real.rpow_mul (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by positivity)]; ring_nf
        have h2 : (2 * C_sub * ((b + 1 : ℕ) : ℝ) ^ 2) ^ β = (2 * C_sub) ^ β * ((b + 1 : ℕ) : ℝ) ^ (2 * β) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ((b + 1 : ℕ) : ℝ) 2,
            ← Real.rpow_mul hb1_pos.le]; push_cast; rfl
        have hle_b : (b : ℝ) ^ (-(p_deg : ℝ) * (1 - β)) ≤
            (2 : ℝ) ^ ((p_deg : ℝ) * (1 - β)) * ((b + 1 : ℕ) : ℝ) ^ (-(p_deg : ℝ) * (1 - β)) := by
          have hb_half : ((b + 1 : ℕ) : ℝ) / 2 ≤ (b : ℝ) :=
            (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by exact_mod_cast (by omega : b + 1 ≤ b * 2))
          have hstep := Real.rpow_le_rpow_of_nonpos (div_pos hb1_pos (by norm_num : (0 : ℝ) < 2)) hb_half (by nlinarith : -(p_deg : ℝ) * (1 - β) ≤ 0)
          exact hstep.trans_eq (by
            rw [Real.div_rpow hb1_pos.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
              ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
              show -(-(p_deg : ℝ) * (1 - β)) = (p_deg : ℝ) * (1 - β) by ring, mul_comm])
        have hcomb : ((b + 1 : ℕ) : ℝ) ^ (-(p_deg : ℝ) * (1 - β)) * ((b + 1 : ℕ) : ℝ) ^ (2 * β) ≤ 1 / ((b + 1 : ℕ) : ℝ) ^ A := by
          rw [← Real.rpow_add hb1_pos, one_div, ← Real.rpow_natCast ((b + 1 : ℕ) : ℝ) A, ← Real.rpow_neg hb1_pos.le]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos b) (by linarith)
        have hfin : lpNorm q f ≤ C_big / ((b + 1 : ℕ) : ℝ) ^ A := by
          have h0 : lpNorm q f ≤ C_hi ^ (1 - β) * (2 * C_sub) ^ β *
              ((b : ℝ) ^ (-(p_deg : ℝ) * (1 - β)) * ((b + 1 : ℕ) : ℝ) ^ (2 * β)) :=
            hint.trans_eq (by change (C_hi / (b : ℝ) ^ p_deg) ^ (1 - β) * (2 * C_sub * ((b + 1 : ℕ) : ℝ) ^ 2) ^ β = _; rw [h1, h2]; ring)
          calc _ ≤ C_hi ^ (1 - β) * (2 * C_sub) ^ β * (((2 : ℝ) ^ ((p_deg : ℝ) * (1 - β)) * ((b + 1 : ℕ) : ℝ) ^ (-(p_deg : ℝ) * (1 - β))) * ((b + 1 : ℕ) : ℝ) ^ (2 * β)) :=
                h0.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle_b (by positivity)) (by positivity))
            _ = C_big * (((b + 1 : ℕ) : ℝ) ^ (-(p_deg : ℝ) * (1 - β)) * ((b + 1 : ℕ) : ℝ) ^ (2 * β)) := by dsimp [C_big]; ring
            _ ≤ C_big * (1 / ((b + 1 : ℕ) : ℝ) ^ A) := mul_le_mul_of_nonneg_left hcomb (by positivity)
            _ = _ := by ring
        exact hfin.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
      · have hb_le : b ≤ B₀ := Nat.le_of_lt (Nat.lt_of_not_ge hbig)
        have hdiag_le : ((3 : ℝ) ^ ((q' - 1) * ((b + d : ℕ) : ℝ)) / ((2 : ℝ) ^ q' - 1) ^ b) ^ (1 / q') ≤ (3 : ℝ) ^ (2 * B₀) := by
          have hden_ge1 : (1 : ℝ) ≤ ((2 : ℝ) ^ q' - 1) ^ b := one_le_pow₀
            (by linarith [sb_two_rpow_sub_one_gt_three_rpow hq'1 hq'_hi, Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 3) (by linarith : 0 ≤ q' - 1)])
          have hnum_le : (3 : ℝ) ^ ((q' - 1) * ((b + d : ℕ) : ℝ)) ≤ (3 : ℝ) ^ ((2 * B₀ : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
              have : ((b + d : ℕ) : ℝ) ≤ ((2 * B₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : b + d ≤ 2 * B₀)
              nlinarith [show q' - 1 ≤ 1 by linarith])
          exact (Real.rpow_le_rpow (by positivity) ((div_le_self (by positivity) hden_ge1).trans hnum_le) (by positivity)).trans
            ((Real.rpow_le_rpow_of_exponent_le (by rw [Real.rpow_natCast]; exact one_le_pow₀ (by norm_num))
              (by rw [div_le_one (by linarith)]; linarith)).trans_eq (by rw [Real.rpow_one, Real.rpow_natCast]))
        have hqp_bd : lpNorm q' (p3PrefDensityOnUnit c b d hb) ≤ C_sub * ((b + 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ (2 * B₀) :=
          (p3_a1_pref_subbudget_lq_poly_bound_with_factor hc hq'1 hq'_hi b d hb hd_le_b).trans
            (mul_le_mul_of_nonneg_left (max_le (one_le_pow₀ (by norm_num)) hdiag_le) (by positivity))
        have hLqp : lpNorm q' f ≤ C_sub * ((b + 1 : ℕ) : ℝ) ^ 2 * ((3 : ℝ) ^ (2 * B₀) + 1) := by
          rw [show f = fun y => p3PrefDensityOnUnit c b d hb y + (-p3HbOnUnit c b y.1) from funext fun _ => by dsimp [f]; ring]
          exact (core_lpNorm_triangle hq'1.le _ _).trans (by rw [hneg_eq, hpull_hb]; linarith [hqp_bd, hhb_lqp])
        have hbl2 : ((b + 1 : ℕ) : ℝ) ^ 2 ≤ ((B₀ + 1 : ℕ) : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : b + 1 ≤ B₀ + 1)) 2
        have hblA : ((b + 1 : ℕ) : ℝ) ^ A ≤ ((B₀ + 1 : ℕ) : ℝ) ^ A :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : b + 1 ≤ B₀ + 1)) A
        refine ((sb_lpNorm_le_of_lt (by linarith) hq'_lo f).trans hLqp).trans ?_
        refine (le_div_iff₀ (by positivity)).mpr ?_
        calc _ ≤ C_sub * ((B₀ + 1 : ℕ) : ℝ) ^ 2 * ((3 : ℝ) ^ (2 * B₀) + 1) * ((B₀ + 1 : ℕ) : ℝ) ^ A :=
              mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbl2 hCsub_pos.le) (by positivity))
                hblA (by positivity) (by positivity)
          _ = C_small := by dsimp [C_small]; ring
          _ ≤ C₁ := le_max_right _ _
    have hnorm_pref : lpNorm q (p3PrefDensityOnUnit c b d hb) ≤ C₁ + C_hb := by
      have hpull : lpNorm q (fun y : P3Unit b × ZMod (3 ^ d) => p3HbOnUnit c b y.1) = lpNorm q (p3HbOnUnit c b) := by
        apply congrArg (· ^ (1 / q))
        change (∑ y : P3Unit b × ZMod (3 ^ d), |p3HbOnUnit c b y.1| ^ q) / (Fintype.card (P3Unit b × ZMod (3 ^ d)) : ℝ) =
          (∑ x : P3Unit b, |p3HbOnUnit c b x| ^ q) / (Fintype.card (P3Unit b) : ℝ)
        rw [Fintype.sum_prod_type, Fintype.card_prod, ZMod.card]
        simp_rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum]
        push_cast; field_simp [pow_ne_zero d (by norm_num : (3 : ℝ) ≠ 0)]
      rw [show p3PrefDensityOnUnit c b d hb = fun y => (p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1) + p3HbOnUnit c b y.1 from funext fun _ => by ring]
      have h1 : C₁ / ((b + 1 : ℕ) : ℝ) ^ A ≤ C₁ := div_le_self (by positivity) (one_le_pow₀ (by exact_mod_cast Nat.succ_pos b))
      calc _ ≤ lpNorm q (fun y => p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1) + lpNorm q (fun y : P3Unit b × ZMod (3 ^ d) => p3HbOnUnit c b y.1) :=
            core_lpNorm_triangle hq1 _ _
        _ ≤ C₁ + C_hb := by rw [hpull]; linarith [hdiff, h1, hhb_bd b hb]
    refine ⟨hdiff, hnorm_pref, fun hq_gt => ?_⟩
    by_cases hd0 : d = 0
    · subst hd0
      have hl0 : nuExpect (p3HbOnUnit c b) (fun x => ((0 : ℕ) : ℝ) *
          condGamma 3 0 q (rawCarry (p3HbOnUnit c b) (p3PrefDensityOnUnit c b 0 hb) x)) = 0 := by
        simp [nuExpect]
      rw [hl0]; exact div_nonneg (mul_nonneg (div_nonneg (by linarith) (mul_nonneg (sub_nonneg.mpr hq_gt.le) (Real.log_pos (by norm_num)).le)) (by positivity)) (by positivity)
    · have hmj := pref_carry_minkowski_jensen_c0_free (κ := P3Unit b) (γ := ZMod (3 ^ d)) (p := 3) (d := d)
        (by decide) (Nat.pos_of_ne_zero hd0) hq_gt (p3_unit_Hb_pos hc b hb)
        (fun y => p3PrefDensity_nonneg c b d (p3UnitLiftEquiv b d hb y).val) (hmart_ok b d hb)
      have hc_nn : 0 ≤ q / ((q - 1) * Real.log 3) :=
        div_nonneg (by linarith) (mul_nonneg (sub_nonneg.mpr hq_gt.le) (Real.log_pos (by norm_num)).le)
      exact hmj.trans ((mul_le_mul_of_nonneg_left hdiff hc_nn).trans_eq (by ring))

/-! ## 2. Sharp CLT Lower Bound for `T0-prefix-shifted` (Theorem 3) -/

private lemma sb_geomTupleExpect_exp_sum (θ : ℝ) :
    ∀ b : ℕ, geomTupleExpect b (fun l => Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I)) =
      (twistedStepChar θ) ^ b
  | 0 => by simp [geomTupleExpect]
  | b + 1 => by
    have hih : ∀ a : ℕ,
        geomTupleExpect b (fun l => Complex.exp (((θ * ((a :: l).sum : ℝ) : ℝ) : ℂ) * Complex.I)) =
          (twistedStepChar θ) ^ b * Complex.exp (((θ * (a : ℝ) : ℝ) : ℂ) * Complex.I) := fun a => by
      have hfac : (fun l : List ℕ => Complex.exp (((θ * ((a :: l).sum : ℝ) : ℝ) : ℂ) * Complex.I)) =
          fun l => Complex.exp (((θ * (a : ℝ) : ℝ) : ℂ) * Complex.I) * Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) :=
        funext fun l => by rw [List.sum_cons, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hfac, geomTupleExpect_mul_left, sb_geomTupleExpect_exp_sum θ b, mul_comm]
    change geomExpect (fun a => geomTupleExpect b (fun l => Complex.exp (((θ * ((a :: l).sum : ℝ) : ℝ) : ℂ) * Complex.I))) = _
    simp_rw [hih]; unfold geomExpect
    have hterm : ∀ k : ℕ, ((1 / 2 : ℂ) ^ (k + 1)) * ((twistedStepChar θ) ^ b *
          Complex.exp (((θ * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) =
        (twistedStepChar θ) ^ b * ((1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (k + 1) := fun k => by
      rw [mul_pow, ← Complex.exp_nat_mul]
      have he : (((θ * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) = ((k + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) := by
        push_cast; ring
      rw [he]; ring
    simp_rw [hterm]
    rw [tsum_mul_left, twisted_geometric_characteristic_modulus_and_gaussian_decay.1 θ, pow_succ]

/-- **Theorem 3 (Sharp CLT lower bound for `T0-prefix-shifted`):**
For every `3 ∤ c`, `q ≥ 1`, `b ≥ 1`, and `d ≥ 1`, the `L^q(Haar)` norm of the `j = 1`
twisted density (`θ₁ = π / 3^(d - 1)`) is bounded below by `‖twistedStepChar θ₁‖^b`. -/
theorem p3_a1_t0_prefix_shifted_clt_lower_bound {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c))
    {q : ℝ} (hq1 : 1 ≤ q) (b d : ℕ) (hb : 1 ≤ b) (hd : 1 ≤ d) :
    ‖twistedStepChar (Real.pi / (3 : ℝ) ^ (d - 1))‖ ^ b ≤
      lpNorm q (fun w : P3Unit (b + d) => ‖p3TwistedDensityOnUnit c b d (Real.pi / (3 : ℝ) ^ (d - 1)) w‖) := by
  have : Nonempty (P3Unit (b + d)) := core_p3Unit_nonempty (b + d) (by omega)
  have := neZero_three_pow (b + d)
  set θ : ℝ := Real.pi / (3 : ℝ) ^ (d - 1)
  have hsum_all : ∑ w : ZMod (3 ^ (b + d)), p3TwistedDist c b d θ w = (twistedStepChar θ) ^ b := by
    unfold p3TwistedDist
    rw [← geomTupleExpect_finset_sum_of_bd Finset.univ b 1 (by norm_num) _
      (fun _ _ _ _ _ => by split_ifs <;> simp only [norm_exp_twist, norm_zero, le_refl, zero_le_one])]
    refine (geomTupleExpect_congr_len b _ (fun l => Complex.exp (((θ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I)) fun l _ => ?_).trans
      (sb_geomTupleExpect_exp_sum θ b)
    rw [Finset.sum_eq_single ((c : ZMod (3 ^ (b + d))) * syracIterOffset (halfMod3Pow (b + d)) l)
      (fun w _ hne => ite_eq_right_iff.mpr fun h => absurd (by
        have h1 := congrArg ((c : ZMod (3 ^ (b + d))) * ·) h
        rw [← mul_assoc, ZMod.mul_inv_of_unit _ (isUnit_intCast_zmod_three_pow hc (b + d)), one_mul] at h1
        exact h1.symm) hne)
      (by simp)]
    simp [← mul_assoc, ZMod.inv_mul_of_unit _ (isUnit_intCast_zmod_three_pow hc (b + d))]
  have hsum_unit : ∑ w : P3Unit (b + d), p3TwistedDist c b d θ w.val = (twistedStepChar θ) ^ b := by
    rw [← hsum_all]
    refine (Finset.sum_bij (fun (w : P3Unit (b + d)) _ => w.val)
      (fun w _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.property⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun w hw => ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)).trans (Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_)
    have hz := (sh_avg_over_units_eq c hc b d hb).1 w (by simpa using hw)
    unfold p3PrefDensity at hz
    have hp0 : p3PrefDist c b d w = 0 := (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast (Nat.totient_pos.mpr (pow_pos (by decide) _)).ne')
    exact norm_eq_zero.mp (le_antisymm ((norm_p3TwistedDist_le_pref c b d θ w).trans_eq hp0) (norm_nonneg _))
  have hl1_lb : ‖twistedStepChar θ‖ ^ b ≤
      (∑ w : P3Unit (b + d), ‖p3TwistedDensityOnUnit c b d θ w‖) / (Fintype.card (P3Unit (b + d)) : ℝ) := by
    have hφ_pos : (0 : ℝ) < (Nat.totient (3 ^ (b + d)) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (pow_pos (by decide) _)
    rw [card_p3Unit (b + d) (by omega), le_div_iff₀ hφ_pos]
    calc ‖twistedStepChar θ‖ ^ b * (Nat.totient (3 ^ (b + d)) : ℝ)
        = (Nat.totient (3 ^ (b + d)) : ℝ) * ‖∑ w : P3Unit (b + d), p3TwistedDist c b d θ w.val‖ := by rw [hsum_unit, norm_pow, mul_comm]
      _ ≤ (Nat.totient (3 ^ (b + d)) : ℝ) * ∑ w : P3Unit (b + d), ‖p3TwistedDist c b d θ w.val‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) hφ_pos.le
      _ = ∑ w : P3Unit (b + d), ‖p3TwistedDensityOnUnit c b d θ w‖ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by
            unfold p3TwistedDensityOnUnit p3TwistedDensity; rw [norm_mul, Complex.norm_natCast]
  have hk : (0 : ℝ) < (Fintype.card (P3Unit (b + d)) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hj := (convexOn_rpow hq1).map_sum_le (t := Finset.univ)
    (w := fun _ => (Fintype.card (P3Unit (b + d)) : ℝ)⁻¹) (p := fun w => ‖p3TwistedDensityOnUnit c b d θ w‖)
    (fun _ _ => inv_nonneg.mpr hk.le) (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hk.ne'])
    (fun _ _ => Set.mem_Ici.mpr (norm_nonneg _))
  simp only [smul_eq_mul, inv_mul_eq_div, ← Finset.sum_div] at hj
  have hnn : 0 ≤ (∑ w : P3Unit (b + d), ‖p3TwistedDensityOnUnit c b d θ w‖) / (Fintype.card (P3Unit (b + d)) : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hk.le
  refine hl1_lb.trans ?_
  calc _ = (((∑ w : P3Unit (b + d), ‖p3TwistedDensityOnUnit c b d θ w‖) / (Fintype.card (P3Unit (b + d)) : ℝ)) ^ q) ^ (1 / q) := by
        rw [← Real.rpow_mul hnn, mul_one_div_cancel (by linarith), Real.rpow_one]
    _ ≤ lpNorm q (fun w => ‖p3TwistedDensityOnUnit c b d θ w‖) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hnn q) (by simpa [lpMean, abs_of_nonneg (norm_nonneg _)] using hj) (by positivity)

/-! ## 3. Exact Wieferich `p = 1093` Refutation of Universal Q2 (Theorem 4) -/

private lemma zmod_mul_eq_of_mod {m a b c : ℕ} (_hm : 0 < m) (h : (a * b) % m = c) (hc : c < m) :
    ((a : ZMod m) * (b : ZMod m)) = (c : ZMod m) := by
  rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by rw [Nat.ModEq, h, Nat.mod_eq_of_lt hc])

private lemma wieferich_1093_order_eq :
    orderOf (2 : ZMod 1093) = 364 ∧ orderOf (2 : ZMod (1093 ^ 2)) = 364 := by
  have hm2 : ∀ a b c : ℕ, (a * b) % 1093 ^ 2 = c → c < 1093 ^ 2 → ((a : ZMod (1093 ^ 2)) * (b : ZMod (1093 ^ 2))) = (c : ZMod (1093 ^ 2)) :=
    fun _ _ _ h hc => zmod_mul_eq_of_mod (by norm_num) h hc
  have hm1 : ∀ a b c : ℕ, (a * b) % 1093 = c → c < 1093 → ((a : ZMod 1093) * (b : ZMod 1093)) = (c : ZMod 1093) :=
    fun _ _ _ h hc => zmod_mul_eq_of_mod (by norm_num) h hc
  have h16 : (2 : ZMod (1093 ^ 2)) ^ 16 = 65536 := by norm_num
  have h32 : (2 : ZMod (1093 ^ 2)) ^ 32 = 204141 := by rw [show 32 = 16 + 16 by rfl, pow_add, h16]; exact hm2 65536 65536 204141 (by norm_num) (by norm_num)
  have h64 : (2 : ZMod (1093 ^ 2)) ^ 64 = 606814 := by rw [show 64 = 32 + 32 by rfl, pow_add, h32]; exact hm2 204141 204141 606814 (by norm_num) (by norm_num)
  have h128 : (2 : ZMod (1093 ^ 2)) ^ 128 = 153273 := by rw [show 128 = 64 + 64 by rfl, pow_add, h64]; exact hm2 606814 606814 153273 (by norm_num) (by norm_num)
  have h256 : (2 : ZMod (1093 ^ 2)) ^ 256 = 1034593 := by rw [show 256 = 128 + 128 by rfl, pow_add, h128]; exact hm2 153273 153273 1034593 (by norm_num) (by norm_num)
  have hpow2 : (2 : ZMod (1093 ^ 2)) ^ 364 = 1 := by
    rw [show 364 = 256 + (64 + (32 + (8 + 4))) by rfl, pow_add, pow_add, pow_add, pow_add, h256, h64, h32,
      show (2 : ZMod (1093 ^ 2)) ^ 8 = ((256 : ℕ) : ZMod (1093 ^ 2)) by norm_num,
      show (2 : ZMod (1093 ^ 2)) ^ 4 = ((16 : ℕ) : ZMod (1093 ^ 2)) by norm_num,
      show (204141 : ZMod (1093 ^ 2)) = ((204141 : ℕ) : ZMod (1093 ^ 2)) by norm_num,
      show (606814 : ZMod (1093 ^ 2)) = ((606814 : ℕ) : ZMod (1093 ^ 2)) by norm_num,
      show (1034593 : ZMod (1093 ^ 2)) = ((1034593 : ℕ) : ZMod (1093 ^ 2)) by norm_num,
      hm2 256 16 4096 (by norm_num) (by norm_num), hm2 204141 4096 1101885 (by norm_num) (by norm_num),
      hm2 606814 1101885 172335 (by norm_num) (by norm_num), hm2 1034593 172335 1 (by norm_num) (by norm_num)]; norm_num
  let φ : ZMod (1093 ^ 2) →+* ZMod 1093 := ZMod.castHom ⟨1093, by norm_num⟩ (ZMod 1093)
  have hpow1 : (2 : ZMod 1093) ^ 364 = 1 := by
    have h0 := congrArg φ hpow2
    rwa [map_pow, map_ofNat, map_one] at h0
  have : Fact (1 < 1093) := ⟨by norm_num⟩
  have h1_4 : (2 : ZMod 1093) ^ 4 = ((16 : ℕ) : ZMod 1093) := by norm_num
  have h1_8 : (2 : ZMod 1093) ^ 8 = ((256 : ℕ) : ZMod 1093) := by norm_num
  have h1_16 : (2 : ZMod 1093) ^ 16 = ((1049 : ℕ) : ZMod 1093) := by rw [show 16 = 8 + 8 by rfl, pow_add, h1_8]; exact hm1 256 256 1049 (by norm_num) (by norm_num)
  have h1_32 : (2 : ZMod 1093) ^ 32 = ((843 : ℕ) : ZMod 1093) := by rw [show 32 = 16 + 16 by rfl, pow_add, h1_16]; exact hm1 1049 1049 843 (by norm_num) (by norm_num)
  have h1_64 : (2 : ZMod 1093) ^ 64 = ((199 : ℕ) : ZMod 1093) := by rw [show 64 = 32 + 32 by rfl, pow_add, h1_32]; exact hm1 843 843 199 (by norm_num) (by norm_num)
  have h1_128 : (2 : ZMod 1093) ^ 128 = ((253 : ℕ) : ZMod 1093) := by rw [show 128 = 64 + 64 by rfl, pow_add, h1_64]; exact hm1 199 199 253 (by norm_num) (by norm_num)
  have hne182 : (2 : ZMod 1093) ^ 182 ≠ 1 := by
    rw [show 182 = 128 + (32 + (16 + (4 + 2))) by rfl, pow_add, pow_add, pow_add, pow_add, h1_128, h1_32, h1_16, h1_4,
      show (2 : ZMod 1093) ^ 2 = ((4 : ℕ) : ZMod 1093) by norm_num,
      hm1 16 4 64 (by norm_num) (by norm_num), hm1 1049 64 463 (by norm_num) (by norm_num),
      hm1 843 463 108 (by norm_num) (by norm_num), hm1 253 108 1092 (by norm_num) (by norm_num)]
    intro h; have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by norm_num : 1092 < 1093), ZMod.val_one] at hv; omega
  have hne52 : (2 : ZMod 1093) ^ 52 ≠ 1 := by
    rw [show 52 = 32 + (16 + 4) by rfl, pow_add, pow_add, h1_32, h1_16, h1_4,
      hm1 1049 16 389 (by norm_num) (by norm_num), hm1 843 389 27 (by norm_num) (by norm_num)]
    intro h; have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by norm_num : 27 < 1093), ZMod.val_one] at hv; omega
  have hne28 : (2 : ZMod 1093) ^ 28 ≠ 1 := by
    rw [show 28 = 16 + (8 + 4) by rfl, pow_add, pow_add, h1_16, h1_8, h1_4,
      hm1 256 16 817 (by norm_num) (by norm_num), hm1 1049 817 121 (by norm_num) (by norm_num)]
    intro h; have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by norm_num : 121 < 1093), ZMod.val_one] at hv; omega
  have hdvd1 := orderOf_dvd_of_pow_eq_one hpow1
  have hord1 : orderOf (2 : ZMod 1093) = 364 := by
    have hnot182 : ¬ orderOf (2 : ZMod 1093) ∣ 182 := fun h => hne182 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hnot52 : ¬ orderOf (2 : ZMod 1093) ∣ 52 := fun h => hne52 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hnot28 : ¬ orderOf (2 : ZMod 1093) ∣ 28 := fun h => hne28 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hdiv_mem : orderOf (2 : ZMod 1093) ∈ Nat.divisors 364 := Nat.mem_divisors.mpr ⟨hdvd1, by decide⟩
    have hfin : ∀ d ∈ Nat.divisors 364, ¬ d ∣ 182 → ¬ d ∣ 52 → ¬ d ∣ 28 → d = 364 := by decide
    exact hfin _ hdiv_mem hnot182 hnot52 hnot28
  have hdvd2 := orderOf_dvd_of_pow_eq_one hpow2
  have h1_dvd_2 : orderOf (2 : ZMod 1093) ∣ orderOf (2 : ZMod (1093 ^ 2)) :=
    orderOf_dvd_of_pow_eq_one (by
      have h0 := congrArg φ (pow_orderOf_eq_one (2 : ZMod (1093 ^ 2)))
      rwa [map_pow, map_ofNat, map_one] at h0)
  exact ⟨hord1, Nat.dvd_antisymm hdvd2 (hord1 ▸ h1_dvd_2)⟩

/-- Exact `b = 1` collision probability identity connecting `exactSecondMomentB1` to the
geometric-step collision sum `φ(p^(1+d)) * ∑_{k, k' ≥ 1} w_k w_{k'} [2^k ≡ 2^{k'} mod p^(1+d)]`. -/
theorem exactSecondMomentB1_eq_collision_sum {p d : ℕ} (hp : Nat.Prime p) (hodd : p ≠ 2)
    {q0 : ℝ} (hq0 : 0 < q0) (hq1 : q0 < 1) :
    (Nat.totient (p ^ (1 + d)) : ℝ) *
      (∑' k : ℕ, ∑' k' : ℕ, ((1 - q0) * q0 ^ k) * ((1 - q0) * q0 ^ k') *
        (if (2 : ZMod (p ^ (1 + d))) ^ k = (2 : ZMod (p ^ (1 + d))) ^ k' then (1 : ℝ) else 0)) =
      exactSecondMomentB1 p d q0 := by
  set G : ℕ := orderOf (2 : ZMod (p ^ (1 + d)))
  have hu : IsUnit (2 : ZMod (p ^ (1 + d))) := (ZMod.isUnit_iff_coprime 2 (p ^ (1 + d))).mpr
    ((Nat.coprime_pow_right_iff (by omega) 2 p).mpr
      ((hp.coprime_iff_not_dvd.mpr fun h => hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)).symm))
  have hG_pos : 0 < G := by
    dsimp [G]; rw [show (2 : ZMod (p ^ (1 + d))) = (hu.unit : ZMod (p ^ (1 + d))) from rfl, orderOf_units]; exact orderOf_pos hu.unit
  have hpow_eq : ∀ k k' : ℕ, ((2 : ZMod (p ^ (1 + d))) ^ k = (2 : ZMod (p ^ (1 + d))) ^ k') ↔ k ≡ k' [MOD G] := fun k k' => by
    have h1 : ((2 : ZMod (p ^ (1 + d))) ^ k = (2 : ZMod (p ^ (1 + d))) ^ k') ↔ hu.unit ^ k = hu.unit ^ k' :=
      ⟨fun h => Units.ext (by simpa using h), fun h => by simpa using congrArg Units.val h⟩
    have hord_u : orderOf hu.unit = G := by dsimp [G]; exact (orderOf_units (y := hu.unit)).symm
    rw [h1, pow_eq_pow_iff_modEq, hord_u]
  have hqG : q0 ^ G < 1 := pow_lt_one₀ hq0.le hq1 hG_pos.ne'
  have hq2 : q0 ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have hts_mod : ∀ (r : ℕ) (f : ℕ → ℝ), r < G →
      (∑' k : ℕ, if k % G = r then f k else 0) = ∑' m : ℕ, f (r + m * G) := fun r f hrlt => by
    have hinj : Function.Injective (fun m : ℕ => r + m * G) := fun m₁ m₂ h => Nat.eq_of_mul_eq_mul_right hG_pos (Nat.add_left_cancel h)
    have hf : ∀ k : ℕ, (if k % G = r then f k else 0) = if ∃ m : ℕ, r + m * G = k then f k else 0 := fun k => by
      by_cases hkr : k % G = r
      · simp [hkr, show ∃ m, r + m * G = k from ⟨k / G, by have := Nat.mod_add_div k G; rw [hkr, mul_comm] at this; exact this⟩]
      · simp [hkr, show ¬ ∃ m, r + m * G = k from fun ⟨m, hm⟩ => hkr (by rw [← hm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrlt])]
    simp_rw [hf]; rw [← Function.Injective.tsum_eq hinj (f := fun k => if ∃ m, r + m * G = k then f k else 0)]
    · exact tsum_congr fun m => by simp
    · intro k hk; simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hk
      rcases hk.1 with ⟨m, rfl⟩; exact ⟨m, rfl⟩
  have hinner : ∀ k : ℕ, (∑' k' : ℕ, q0 ^ k' * (if k ≡ k' [MOD G] then (1 : ℝ) else 0)) = q0 ^ (k % G) / (1 - q0 ^ G) := fun k => by
    rw [show (fun k' : ℕ => q0 ^ k' * (if k ≡ k' [MOD G] then (1 : ℝ) else 0)) =
      fun k' => if k' % G = k % G then q0 ^ k' else 0 from funext fun k' => by
        by_cases h : k' % G = k % G
        · simp [Nat.ModEq, h]
        · simp [Nat.ModEq, h, Ne.symm h],
      hts_mod (k % G) (fun k' => q0 ^ k') (Nat.mod_lt k hG_pos)]
    have hpow_m : ∀ m : ℕ, q0 ^ (k % G + m * G) = q0 ^ (k % G) * (q0 ^ G) ^ m := fun m => by
      rw [pow_add, mul_comm m G, pow_mul]
    simp_rw [hpow_m]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (pow_nonneg hq0.le G) hqG, div_eq_mul_inv]
  have hsum_k : (∑' k : ℕ, q0 ^ k * (q0 ^ (k % G) / (1 - q0 ^ G))) = ((1 + q0 ^ G) / (1 - q0 ^ G)) * (1 / (1 - q0 ^ 2)) := by
    rw [show (fun k : ℕ => q0 ^ k * (q0 ^ (k % G) / (1 - q0 ^ G))) = fun k => (q0 ^ k * q0 ^ (k % G)) / (1 - q0 ^ G) from
      funext fun _ => by ring, tsum_div_const]
    have hsplit : ∀ k : ℕ, q0 ^ k * q0 ^ (k % G) = ∑ r ∈ Finset.range G, if k % G = r then q0 ^ r * q0 ^ k else 0 := fun k => by
      rw [Finset.sum_eq_single (k % G) (fun _ _ hne => by simp [Ne.symm hne])
        (fun h => absurd (Finset.mem_range.mpr (Nat.mod_lt k hG_pos)) h)]; simp [mul_comm]
    simp_rw [hsplit]
    rw [Summable.tsum_finsetSum fun r _ => Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun k => by split_ifs <;> [exact mul_le_of_le_one_left (pow_nonneg hq0.le _) (pow_le_one₀ hq0.le hq1.le); exact pow_nonneg hq0.le _])
      (summable_geometric_of_lt_one hq0.le hq1)]
    have hfin : ∑ r ∈ Finset.range G, (∑' k : ℕ, if k % G = r then q0 ^ r * q0 ^ k else 0) =
        ∑ r ∈ Finset.range G, (q0 ^ 2) ^ r / (1 - q0 ^ G) := Finset.sum_congr rfl fun r hr => by
      rw [hts_mod r (fun k => q0 ^ r * q0 ^ k) (Finset.mem_range.mp hr)]
      have hpow_m : ∀ m : ℕ, q0 ^ r * q0 ^ (r + m * G) = (q0 ^ 2) ^ r * (q0 ^ G) ^ m := fun m => by
        rw [pow_add, mul_comm m G, pow_mul, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      simp_rw [hpow_m]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (pow_nonneg hq0.le G) hqG, div_eq_mul_inv]
    rw [hfin, ← Finset.sum_div, geom_sum_eq hq2.ne,
      show (q0 ^ 2) ^ G = (q0 ^ G) ^ 2 by rw [← pow_mul, ← pow_mul, mul_comm]]
    have h1 : 1 - q0 ^ G ≠ 0 := by linarith
    have h2 : 1 - q0 ^ 2 ≠ 0 := by linarith
    have h3 : q0 ^ 2 - 1 ≠ 0 := by linarith
    field_simp [h1, h2, h3]; ring
  calc _ = (Nat.totient (p ^ (1 + d)) : ℝ) * (1 - q0) ^ 2 *
          (∑' k : ℕ, q0 ^ k * ∑' k' : ℕ, q0 ^ k' * (if k ≡ k' [MOD G] then (1 : ℝ) else 0)) := by
        rw [mul_assoc]; congr 1
        simp_rw [hpow_eq, show ∀ k k' : ℕ, ((1 - q0) * q0 ^ k) * ((1 - q0) * q0 ^ k') * (if k ≡ k' [MOD G] then (1 : ℝ) else 0) =
          (1 - q0) ^ 2 * (q0 ^ k * (q0 ^ k' * (if k ≡ k' [MOD G] then (1 : ℝ) else 0))) from fun _ _ => by ring, tsum_mul_left]
    _ = (Nat.totient (p ^ (1 + d)) : ℝ) * (1 - q0) ^ 2 * (((1 + q0 ^ G) / (1 - q0 ^ G)) * (1 / (1 - q0 ^ 2))) := by
        simp_rw [hinner]; rw [hsum_k]
    _ = exactSecondMomentB1 p d q0 := by
        unfold exactSecondMomentB1 offDiagCollisionB1 diagCollisionB1; dsimp [G]
        field_simp [(by linarith [pow_lt_one₀ hq0.le hq1 hG_pos.ne'] : 1 - q0 ^ orderOf (2 : ZMod (p ^ (1 + d))) ≠ 0),
          (by linarith : 1 - q0 ^ 2 ≠ 0)]; ring

private lemma sb_q0_pow_bounds (n : ℕ) (hn0 : 0 < n) (hn : n < 666) :
    (1 / 3 : ℝ) < (999 / 1000 : ℝ) ^ n ∧ (999 / 1000 : ℝ) ^ n < 1 := by
  have hbern : ∀ m : ℕ, 1 - (m : ℝ) * (1 / 1000) ≤ (999 / 1000 : ℝ) ^ m := by
    intro m; induction m with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ, Nat.cast_succ]
      have h1 : 1 - ((m : ℝ) + 1) * (1 / 1000) ≤ (1 - (m : ℝ) * (1 / 1000)) * (999 / 1000) := by
        have hnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
      exact h1.trans (mul_le_mul_of_nonneg_right ih (by norm_num))
  have h1 : (1 / 3 : ℝ) < 1 - (n : ℝ) * (1 / 1000) := by
    have : (n : ℝ) < 666 := by exact_mod_cast hn
    linarith
  exact ⟨lt_of_lt_of_le h1 (hbern n), pow_lt_one₀ (by norm_num) (by norm_num) hn0.ne'⟩

private lemma sb_wieferich_excess_aux (D0 r : ℝ) (hD0 : 0 < D0) (h1 : 1 / 3 < r) (h2 : r < 1) :
    1093 * D0 + (D0 + D0 * (2 * r / (1 - r))) < 1093 * D0 + 1093 * (D0 * (2 * r / (1 - r))) := by
  have hf : 1 < 2 * r / (1 - r) := (one_lt_div (by linarith)).mpr (by linarith)
  have hO : D0 < D0 * (2 * r / (1 - r)) := lt_mul_of_one_lt_right hD0 hf
  linarith

private lemma sb_wieferich_excess_pow (n : ℕ) (hn0 : 0 < n) (hn : n < 666) (D0 : ℝ) (hD0 : 0 < D0) :
    1093 * D0 + (D0 + D0 * (2 * (999 / 1000 : ℝ) ^ n / (1 - (999 / 1000 : ℝ) ^ n))) <
      1093 * D0 + 1093 * (D0 * (2 * (999 / 1000 : ℝ) ^ n / (1 - (999 / 1000 : ℝ) ^ n))) := by
  obtain ⟨h1, h2⟩ := sb_q0_pow_bounds n hn0 hn
  exact sb_wieferich_excess_aux D0 ((999 / 1000 : ℝ) ^ n) hD0 h1 h2

private lemma sb_zmod_orderOf_congr {m n : ℕ} (h : m = n) :
    orderOf (2 : ZMod m) = orderOf (2 : ZMod n) := by subst h; rfl

/-- **Theorem 4 (Unconditional Wieferich `p = 1093` refutation of universal Q2):**
At the Wieferich prime `p = 1093` (`G₁ = G₂ = 364`), `Off_{1,1} = 1093 * Off_{1,0}` and
`D_{1,1,2} + E[H₁²] < E[H_{1,1}²]` at `q₀ = 999/1000`. -/
theorem wieferich_1093_subadditive_collision_refutation :
    let p := 1093; let G := 364; let q0 : ℝ := 999 / 1000
    orderOf (2 : ZMod p) = G ∧ orderOf (2 : ZMod (p ^ 2)) = G ∧
    offDiagCollisionB1 p 1 q0 = (p : ℝ) * offDiagCollisionB1 p 0 q0 ∧
    diagCollisionB1 p 1 q0 + exactSecondMomentB1 p 0 q0 < exactSecondMomentB1 p 1 q0 := by
  have h1093_prime : Nat.Prime 1093 := by norm_num
  obtain ⟨hord1, hord2⟩ := wieferich_1093_order_eq
  have htot_rel : (Nat.totient (1093 ^ 2) : ℝ) = 1093 * (Nat.totient 1093 : ℝ) := by
    rw [Nat.totient_prime_pow h1093_prime (by decide : 0 < 2), Nat.totient_prime h1093_prime]; push_cast; ring
  have hD_rel : diagCollisionB1 1093 1 (999 / 1000) = 1093 * diagCollisionB1 1093 0 (999 / 1000) := by
    unfold diagCollisionB1; rw [show (1 + 1 : ℕ) = 2 by rfl, show (1 + 0 : ℕ) = 1 by rfl, pow_one, htot_rel]; ring
  have hOff_rel : offDiagCollisionB1 1093 1 (999 / 1000) = 1093 * offDiagCollisionB1 1093 0 (999 / 1000) := by
    unfold offDiagCollisionB1
    rw [sb_zmod_orderOf_congr (rfl : 1093 ^ (1 + 1) = 1093 ^ 2),
      sb_zmod_orderOf_congr (show 1093 ^ (1 + 0) = 1093 by norm_num), hord2, hord1, hD_rel, mul_assoc]
  have hD0_pos : 0 < diagCollisionB1 1093 0 (999 / 1000) := by
    unfold diagCollisionB1; rw [show 1093 ^ (1 + 0) = 1093 by norm_num, Nat.totient_prime h1093_prime]; norm_num
  have hlt : diagCollisionB1 1093 1 (999 / 1000) + exactSecondMomentB1 1093 0 (999 / 1000) <
      exactSecondMomentB1 1093 1 (999 / 1000) := by
    have hO0 : offDiagCollisionB1 1093 0 (999 / 1000) =
        diagCollisionB1 1093 0 (999 / 1000) * (2 * (999 / 1000 : ℝ) ^ 364 / (1 - (999 / 1000 : ℝ) ^ 364)) := by
      unfold offDiagCollisionB1; rw [sb_zmod_orderOf_congr (show 1093 ^ (1 + 0) = 1093 by norm_num), hord1]
    unfold exactSecondMomentB1
    rw [hOff_rel, hD_rel, hO0]
    generalize hG_eq : (364 : ℕ) = k
    exact sb_wieferich_excess_pow k (by omega) (by omega) (diagCollisionB1 1093 0 (999 / 1000)) hD0_pos
  exact ⟨hord1, hord2, hOff_rel, hlt⟩

/-! ## 4. Non-Vacuity Witness & Principal Bundled Theorem (`SB #724`) -/

/-- Explicit non-vacuity witness instantiating Theorems 1, 2, and the Wieferich `p = 1093` witness. -/
theorem krasikov_subbudget_nonvacuity_and_wieferich_witness :
    (¬ ((3 : ℤ) ∣ (1 : ℤ)) ∧ (1 : ℝ) < (3 / 2 : ℝ) ∧ (3 / 2 : ℝ) < 2) ∧
    (3 : ℝ) ^ (((3 / 2 : ℝ) - 1) * ((1 + 0 : ℕ) : ℝ)) ≤ ((2 : ℝ) ^ (3 / 2 : ℝ) - 1) ^ 1 ∧
    (orderOf (2 : ZMod 1093) = 364 ∧ orderOf (2 : ZMod (1093 ^ 2)) = 364) :=
  ⟨⟨by decide, by norm_num, by norm_num⟩,
   by simpa using (sb_two_rpow_sub_one_gt_three_rpow (q' := 3 / 2) (by norm_num) (by norm_num)).le,
   wieferich_1093_order_eq⟩

/-- **Principal `SB #724` theorem (`collatz_conjecture_closed = false`, `wall3_q1_closed = false`):**
Unconditionally bundles (1) the sub-budget `ExactPrefixGood` `L^{q'}` polynomial bound (zero `3^d` loss),
(2) the polynomial-block `(512 * d)^16 ≤ (b / 20)^9` upgrade of `T0-prefix-unshifted` on `p = 3`,
all `3 ∤ c`, `α = 1`, `1 ≤ q < 2`, `A ≥ 1`, (3) the sharp `T0-prefix-shifted` CLT lower bound, and
(4) the unconditional Wieferich `p = 1093` refutation of the universal Q2 subadditive collision bound. -/
theorem krasikov_subbudget_mpref_lq_and_polyblock_t0_prefix_core :
    (∀ {c : ℤ} {q' : ℝ}, ¬ ((3 : ℤ) ∣ c) → 1 < q' → q' < 2 →
      ∃ C_sub : ℝ, 0 < C_sub ∧ ∀ b d : ℕ, ∀ hb : 1 ≤ b,
        (3 : ℝ) ^ ((q' - 1) * ((b + d : ℕ) : ℝ)) ≤ ((2 : ℝ) ^ q' - 1) ^ b →
        lpNorm q' (p3PrefDensityOnUnit c b d hb) ≤ C_sub * ((b + 1 : ℕ) : ℝ) ^ 2) ∧
    (∀ {c : ℤ} {q : ℝ}, ¬ ((3 : ℤ) ∣ c) → 1 ≤ q → q < 2 → ∀ A : ℕ, 1 ≤ A →
      ∃ C₁ C_unif : ℝ, 0 < C₁ ∧ 0 < C_unif ∧
        ∀ b d : ℕ, ∀ hb : 1 ≤ b, (512 * d) ^ 16 ≤ (b / 20) ^ 9 →
        lpNorm q (fun y => p3PrefDensityOnUnit c b d hb y - p3HbOnUnit c b y.1) ≤
          C₁ / ((b + 1 : ℕ) : ℝ) ^ A ∧
        lpNorm q (p3PrefDensityOnUnit c b d hb) ≤ C_unif ∧
        (1 < q →
          nuExpect (p3HbOnUnit c b) (fun x => (d : ℝ) *
            condGamma 3 d q (rawCarry (p3HbOnUnit c b) (p3PrefDensityOnUnit c b d hb) x)) ≤
            (q / ((q - 1) * Real.log 3)) * C₁ / ((b + 1 : ℕ) : ℝ) ^ A)) ∧
    (∀ {c : ℤ} {q : ℝ}, ¬ ((3 : ℤ) ∣ c) → 1 ≤ q → ∀ b d : ℕ, 1 ≤ b → 1 ≤ d →
      ‖twistedStepChar (Real.pi / (3 : ℝ) ^ (d - 1))‖ ^ b ≤
        lpNorm q (fun w : P3Unit (b + d) => ‖p3TwistedDensityOnUnit c b d (Real.pi / (3 : ℝ) ^ (d - 1)) w‖)) ∧
    (let p := 1093; let G := 364; let q0 : ℝ := 999 / 1000
      orderOf (2 : ZMod p) = G ∧ orderOf (2 : ZMod (p ^ 2)) = G ∧
      offDiagCollisionB1 p 1 q0 = (p : ℝ) * offDiagCollisionB1 p 0 q0 ∧
      diagCollisionB1 p 1 q0 + exactSecondMomentB1 p 0 q0 < exactSecondMomentB1 p 1 q0) :=
  ⟨fun hc hq1 hq2 => p3_a1_pref_subbudget_lq_poly_bound_of_le_budget hc hq1 hq2,
   fun hc hq1 hq2 A hA1 => p3_a1_t0_prefix_unshifted_polyblock_upgrade hc hq1 hq2 A hA1,
   fun hc hq1 b d hb hd => p3_a1_t0_prefix_shifted_clt_lower_bound hc hq1 b d hb hd,
   wieferich_1093_subadditive_collision_refutation⟩

end

end CollatzAnalytic.KrasikovSubBudgetMprefLqCore

/- APAF Bioinformatics | KrasikovSubBudgetMprefLqCore.lean | Approved | 2026-12-28 -/
