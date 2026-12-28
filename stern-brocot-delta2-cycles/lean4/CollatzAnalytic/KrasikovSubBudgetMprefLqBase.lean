/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.KrasikovT0PrefixFlatteningBase
import CollatzAnalytic.KrasikovT0PrefixFlatteningShifted
import CollatzAnalytic.KrasikovT0PrefixFlatteningUnshifted

/-!
# Sub-Budget `ExactPrefixGood` `L^{q'}` Bound Base (`SB #724` Base)

Definitions, modular analytic helpers, and Theorem 1 (`p3_a1_pref_subbudget_lq_poly_bound`,
`p3_a1_pref_subbudget_lq_poly_bound_of_le_budget`) for `SB #724` on `p = 3`, all `3 ∤ c`,
`α = 1`, `1 < q' < 2` (`collatz_conjecture_closed = false`, `wall3_q1_closed = false`;
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides).
-/

namespace CollatzAnalytic.KrasikovSubBudgetMprefLqBase

noncomputable section

open scoped BigOperators Classical
open Complex Real CollatzLean CollatzAnalytic CollatzSynthesis CollatzSynthesis.Tier3BClosure
open CollatzAnalytic.KrasikovRawCarryMartingaleFlatteningBase
open CollatzAnalytic.KrasikovT0PrefixFlatteningBase
open CollatzAnalytic.KrasikovT0PrefixFlatteningShifted
open CollatzAnalytic.KrasikovT0PrefixFlatteningUnshifted

/-! ## 1. Definitions & Elementary Analytic Helpers -/

/-- Stationary density `H_b` restricted to `3`-adic units `P3Unit b`. -/
def p3HbOnUnit (c : ℤ) (b : ℕ) : P3Unit b → ℝ := fun x =>
  (Nat.totient (3 ^ b) : ℝ) * syracIterDist b b ((c : ZMod (3 ^ b))⁻¹ * x.val)

/-- Prefix density `H_{b,d}^{pref}` pulled back to `P3Unit b × ZMod (3^d)`. -/
def p3PrefDensityOnUnit (c : ℤ) (b d : ℕ) (hb : 1 ≤ b) : P3Unit b × ZMod (3 ^ d) → ℝ := fun y =>
  p3PrefDensity c b d (p3UnitLiftEquiv b d hb y).val

/-- Twisted density `H_{b,d}^{(θ)}` restricted to `P3Unit (b + d)`. -/
def p3TwistedDensityOnUnit (c : ℤ) (b d : ℕ) (θ : ℝ) : P3Unit (b + d) → ℂ := fun w =>
  p3TwistedDensity c b d θ w.val

/-- Exact diagonal `b = 1` collision term `D_{1,d,2} = φ(p^(1+d)) * (1 - q₀)² / (1 - q₀²)`. -/
def diagCollisionB1 (p d : ℕ) (q0 : ℝ) : ℝ :=
  (Nat.totient (p ^ (1 + d)) : ℝ) * ((1 - q0) ^ 2 / (1 - q0 ^ 2))

/-- Exact off-diagonal `b = 1` collision excess `Off_{1,d}`. -/
def offDiagCollisionB1 (p d : ℕ) (q0 : ℝ) : ℝ :=
  let G := orderOf (2 : ZMod (p ^ (1 + d)))
  diagCollisionB1 p d q0 * (2 * q0 ^ G / (1 - q0 ^ G))

/-- Exact `b = 1` second-moment Haar expectation `E[H_{1,d}²] = D_{1,d,2} + Off_{1,d}`. -/
def exactSecondMomentB1 (p d : ℕ) (q0 : ℝ) : ℝ :=
  diagCollisionB1 p d q0 + offDiagCollisionB1 p d q0

lemma sb_list_take_sum_ge {l₀ : List ℕ} (hl₀ : ∀ a ∈ l₀, 1 ≤ a) :
    ∀ k ≤ l₀.length, k ≤ (l₀.take k).sum := by
  induction l₀ with
  | nil => intro k hk; simp at hk; subst hk; simp
  | cons a l' ih =>
    intro k hk; cases k with
    | zero => simp
    | succ k' =>
      simp only [List.take_succ_cons, List.sum_cons]
      have ha1 := hl₀ a (by simp)
      have hih := ih (fun x hx => hl₀ x (by simp [hx])) k' (by simp at hk; omega); omega

lemma sb_fiber_card_bound {b d D S : ℕ} (u : ZMod (3 ^ (b + d))) :
    (((boundedTuples S b).filter (fun l =>
      ExactPrefixGood D l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow (b + d)) l = u)).card : ℝ) ≤
      (b : ℝ) * (2 : ℝ) ^ D * (2 : ℝ) ^ S / (3 : ℝ) ^ (b + d) + 1 := by
  have := neZero_three_pow (b + d)
  let F := (boundedTuples S b).filter (fun l =>
    ExactPrefixGood D l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow (b + d)) l = u)
  let Q : ℕ := 3 ^ (b + d); let M : ℕ := b * 2 ^ D * 2 ^ S
  let qmap : List ℕ → ℕ := fun l => syracIterScaledNat S l / Q
  have hmap : ∀ l ∈ F, qmap l ∈ Finset.range (M / Q + 1) := fun l hl => by
    rcases Finset.mem_filter.mp hl with ⟨hbd, hpg, hsum, _⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by
      rw [← hsum]; exact (syracIterScaledNat_le_of_exactPrefixGood hpg).trans_eq
        (by rw [(mem_boundedTuples_iff.mp hbd).1, hsum]))))
  have hinj : Set.InjOn qmap F := fun l₁ hl₁ l₂ hl₂ heq => by
    rcases Finset.mem_filter.mp hl₁ with ⟨hbd1, _, hsum1, hoff1⟩
    rcases Finset.mem_filter.mp hl₂ with ⟨hbd2, _, hsum2, hoff2⟩
    have hz1 : ((syracIterScaledNat S l₁ : ℕ) : ZMod Q) = (2 : ZMod Q) ^ S * u := by
      rw [show syracIterScaledNat S l₁ = syracIterScaledNat l₁.sum l₁ by rw [hsum1],
        syracIterScaledNat_zmod_eq (b + d) l₁, hsum1, hoff1]
    have hz2 : ((syracIterScaledNat S l₂ : ℕ) : ZMod Q) = (2 : ZMod Q) ^ S * u := by
      rw [show syracIterScaledNat S l₂ = syracIterScaledNat l₂.sum l₂ by rw [hsum2],
        syracIterScaledNat_zmod_eq (b + d) l₂, hsum2, hoff2]
    refine syracIterScaledNat_injective
      ((mem_boundedTuples_iff.mp hbd1).1.trans (mem_boundedTuples_iff.mp hbd2).1.symm)
      (hsum1.trans hsum2.symm) (fun a ha => ((mem_boundedTuples_iff.mp hbd1).2 a ha).1)
      (fun a ha => ((mem_boundedTuples_iff.mp hbd2).2 a ha).1) ?_
    rw [hsum1, hsum2]
    calc syracIterScaledNat S l₁ = Q * qmap l₁ + syracIterScaledNat S l₁ % Q := (Nat.div_add_mod _ Q).symm
      _ = Q * qmap l₂ + syracIterScaledNat S l₂ % Q := by
          rw [heq, ← ZMod.val_natCast, hz1, ← hz2, ZMod.val_natCast]
      _ = syracIterScaledNat S l₂ := Nat.div_add_mod _ Q
  have hc1 : (F.card : ℝ) ≤ ((M / Q : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_card_of_injOn qmap hmap hinj).trans_eq (Finset.card_range _)
  have hdiv : ((M / Q : ℕ) : ℝ) ≤ (M : ℝ) / (Q : ℝ) :=
    (le_div_iff₀ (by dsimp [Q]; positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self M Q)
  calc (F.card : ℝ) ≤ (M : ℝ) / (Q : ℝ) + 1 := by linarith
    _ = _ := by dsimp [M, Q]; push_cast; ring

lemma sb_bucket_tail_prob_le {b D : ℕ} (hb : 1 ≤ b) :
    geomRealTupleExpect b (fun l => if IsExactBucket D l then (1 : ℝ) else 0) ≤
      2 * ((b + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(D : ℝ)) := by
  by_cases hD0 : D = 0
  · subst hD0
    exact (geomRealTupleExpect_le_const b 1 (by norm_num) _ fun _ _ _ => by split_ifs <;> norm_num).trans
      (by simp; exact_mod_cast (by omega : 1 ≤ 2 * (b + 1)))
  · have hD1 : 1 ≤ D := Nat.pos_of_ne_zero hD0
    have hbad : geomRealTupleExpect b (fun l => if IsExactBucket D l then (1 : ℝ) else 0) ≤
        geomRealTupleExpect b (fun l => if ¬ ExactPrefixGood (D - 1) l then (1 : ℝ) else 0) :=
      geomRealTupleExpect_mono_of_bd b 1 (by norm_num) _ _
        (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
        (fun _ _ _ => by split_ifs <;> constructor <;> norm_num)
        (fun l _ _ => by by_cases hbk : IsExactBucket D l <;> [simp [hbk, hbk.2.resolve_left hD0]; (simp only [hbk, ↓reduceIte]; split_ifs <;> norm_num)])
    have hsumm := summable_geomRealExpect_pow_ratio (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have hval : geomRealExpect (fun a : ℕ => (1 / 2 : ℝ) ^ a) = 1 / 3 := by
      rw [geomRealExpect_pow_ratio (by norm_num) (by norm_num)]; norm_num
    let ind : ℕ → List ℕ → ℝ := fun r l =>
      if 2 ^ ((l.take r).sum + (D - 1)) < 3 ^ (r - 1) ∨ (r = b ∧ 2 ^ ((l.take r).sum + (D - 1)) < 3 ^ b) then 1 else 0
    have hmono := geomRealTupleExpect_mono_of_bd b (max 1 (b : ℝ)) (by positivity)
      (fun l => if ¬ ExactPrefixGood (D - 1) l then (1 : ℝ) else 0)
      (fun l => ∑ r ∈ Finset.Icc 1 b, ind r l)
      (fun _ _ _ => by split_ifs <;> exact ⟨by norm_num, le_trans (by norm_num) (le_max_left _ _)⟩)
      (fun _ _ _ => ⟨Finset.sum_nonneg fun _ _ => by dsimp [ind]; split_ifs <;> norm_num,
        (Finset.sum_le_sum fun _ _ => (by dsimp [ind]; split_ifs <;> norm_num : _ ≤ (1 : ℝ))).trans
          (by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
              exact le_trans (by exact_mod_cast (by omega : b + 1 - 1 ≤ b)) (le_max_right _ _))⟩)
      (fun l hlen _ => by
        by_cases hpg : ExactPrefixGood (D - 1) l
        · simp only [hpg, not_true_eq_false, ↓reduceIte]; exact Finset.sum_nonneg fun _ _ => by dsimp [ind]; split_ifs <;> norm_num
        · simp only [hpg, not_false_eq_true, ↓reduceIte]; unfold ExactPrefixGood at hpg; push Not at hpg
          by_cases h1 : ∀ r < l.length, 3 ^ r ≤ 2 ^ ((l.take (r + 1)).sum + (D - 1))
          · have hlt : 2 ^ ((l.take b).sum + (D - 1)) < 3 ^ b := by rw [← hlen, List.take_length]; exact hpg h1
            linarith [Finset.single_le_sum (s := Finset.Icc 1 b) (f := fun r => ind r l)
              (fun _ _ => by dsimp [ind]; split_ifs <;> norm_num) (Finset.mem_Icc.mpr ⟨hb, le_rfl⟩),
              show ind b l = 1 by dsimp [ind]; simp [hlt]]
          · push Not at h1; obtain ⟨r0, hr0, hbad0⟩ := h1
            linarith [Finset.single_le_sum (s := Finset.Icc 1 b) (f := fun r => ind r l)
              (fun _ _ => by dsimp [ind]; split_ifs <;> norm_num) (Finset.mem_Icc.mpr ⟨Nat.succ_pos r0, by omega⟩),
              show ind (r0 + 1) l = 1 by dsimp [ind]; simp [hbad0]])
    rw [geomRealTupleExpect_finset_sum_of_bd (Finset.Icc 1 b) b 1 (by norm_num) _
      (fun _ _ _ _ _ => by dsimp [ind]; split_ifs <;> norm_num)] at hmono
    have htail : geomRealTupleExpect b (fun l => if ¬ ExactPrefixGood (D - 1) l then (1 : ℝ) else 0) ≤
        (b : ℝ) * (2 : ℝ) ^ (-((D - 1 : ℕ) : ℝ)) := by
      calc _ ≤ ∑ _r ∈ Finset.Icc 1 b, (2 : ℝ) ^ (-((D - 1 : ℕ) : ℝ)) := hmono.trans (Finset.sum_le_sum fun r hr => by
            rw [Finset.mem_Icc] at hr
            let ind₁ : List ℕ → ℝ := fun l₁ =>
              if 2 ^ (l₁.sum + (D - 1)) < 3 ^ (r - 1) ∨ (r = b ∧ 2 ^ (l₁.sum + (D - 1)) < 3 ^ b) then 1 else 0
            rw [show geomRealTupleExpect b (ind r) = geomRealTupleExpect (r + (b - r)) (fun l => ind₁ (l.take r)) by
                conv_lhs => arg 1; rw [show b = r + (b - r) by omega],
              geomRealTupleExpect_append_split r (b - r) (fun l₁ _ => ind₁ l₁)]
            simp_rw [show ∀ l₁, geomRealTupleExpect (b - r) (fun _ => ind₁ l₁) = ind₁ l₁ from fun l₁ => by
              rw [show (fun _ : List ℕ => ind₁ l₁) = fun _ => ind₁ l₁ * 1 by funext _; ring,
                geomRealTupleExpect_mul_left, geomRealTupleExpect_const_one, mul_one]]
            have hind := geomRealTupleExpect_indicator_le_prod (m := r)
              (P := fun l₁ => 2 ^ (l₁.sum + (D - 1)) < 3 ^ (r - 1) ∨ (r = b ∧ 2 ^ (l₁.sum + (D - 1)) < 3 ^ b))
              (f := fun a : ℕ => (1 / 2 : ℝ) ^ a) (C := (3 : ℝ) ^ r * (2 : ℝ) ^ (-((D - 1 : ℕ) : ℝ)))
              (by positivity) (fun _ => by positivity) hsumm fun l₁ _ _ hP => by
              have h3r : 2 ^ (l₁.sum + (D - 1)) < 3 ^ r := by
                rcases hP with h1 | ⟨rfl, h2⟩ <;> [exact h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega)); exact h2]
              have hp_le : (2 : ℝ) ^ l₁.sum * (2 : ℝ) ^ (D - 1) ≤ (3 : ℝ) ^ r := by rw [← pow_add]; exact_mod_cast h3r.le
              rw [list_map_pow_prod, show ((1 / 2 : ℝ) ^ l₁.sum) = ((2 : ℝ) ^ l₁.sum)⁻¹ by simp [one_div],
                show (2 : ℝ) ^ (-((D - 1 : ℕ) : ℝ)) = ((2 : ℝ) ^ (D - 1))⁻¹ by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]]
              calc (1 : ℝ) = ((2 : ℝ) ^ l₁.sum * (2 : ℝ) ^ (D - 1)) * ((2 : ℝ) ^ (D - 1))⁻¹ * ((2 : ℝ) ^ l₁.sum)⁻¹ := by
                    field_simp [show (2 : ℝ) ^ l₁.sum ≠ 0 by positivity, show (2 : ℝ) ^ (D - 1) ≠ 0 by positivity]
                _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp_le (by positivity)) (by positivity)
            rw [hval] at hind; exact hind.trans_eq (by
              rw [show (3 : ℝ) ^ r * (2 : ℝ) ^ (-((D - 1 : ℕ) : ℝ)) * (1 / 3 : ℝ) ^ r =
                ((3 : ℝ) * (1 / 3 : ℝ)) ^ r * (2 : ℝ) ^ (-((D - 1 : ℕ) : ℝ)) by rw [mul_pow]; ring]; norm_num))
        _ = _ := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    have ht := hbad.trans htail
    rw [show (2 : ℝ) ^ (-((D - 1 : ℕ) : ℝ)) = 2 * (2 : ℝ) ^ (-(D : ℝ)) by
      rw [Nat.cast_sub hD1, Nat.cast_one, show -((D : ℝ) - 1) = 1 + -(D : ℝ) by ring, Real.rpow_add (by norm_num), Real.rpow_one]] at ht
    linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ b : (b : ℝ) ≤ ((b + 1 : ℕ) : ℝ))
      (show 0 ≤ 2 * (2 : ℝ) ^ (-(D : ℝ)) by positivity)]

lemma sb_geomRealTupleExpect_pow_sum {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t < 2) :
    ∀ m : ℕ, geomRealTupleExpect m (fun l => t ^ l.sum) = (t / (2 - t)) ^ m
  | 0 => by simp [geomRealTupleExpect]
  | m + 1 => by
    have hih : ∀ a : ℕ, geomRealTupleExpect m (fun l => t ^ (a + l.sum)) =
        (t / (2 - t)) ^ m * t ^ a := fun a => by
      simp_rw [pow_add]; rw [geomRealTupleExpect_mul_left, sb_geomRealTupleExpect_pow_sum ht0 ht2 m, mul_comm]
    change geomRealExpect (fun a => geomRealTupleExpect m (fun l => t ^ (a + l.sum))) = _
    simp_rw [hih]; unfold geomRealExpect
    simp_rw [show ∀ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * ((t / (2 - t)) ^ m * t ^ (k + 1)) =
      (t / (2 - t)) ^ m * ((1 / 2 : ℝ) ^ (k + 1) * t ^ (k + 1)) from fun _ => by ring]
    rw [tsum_mul_left]; change (t / (2 - t)) ^ m * geomRealExpect (fun a => t ^ a) = _
    rw [geomRealExpect_pow_ratio ht0 ht2, pow_succ]

lemma sb_two_rpow_sub_one_gt_three_rpow {q' : ℝ} (hq1 : 1 < q') (hq2 : q' < 2) :
    (3 : ℝ) ^ (q' - 1) < (2 : ℝ) ^ q' - 1 := by
  set t : ℝ := q' - 1
  have ht0 : 0 < t := by linarith
  have ht1 : t < 1 := by linarith
  have h1 : (3 / 2 : ℝ) ^ t < 1 + t / 2 := by
    have hsc := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log (3 / 2)))
      (ne_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2))) (by linarith : 0 < 1 - t) ht0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)] at hsc
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2), mul_comm]; linarith
  have h2 : (1 / 2 : ℝ) ^ t < 1 - t / 2 := by
    have hsc := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log (1 / 2)))
      (ne_of_gt (Real.log_neg (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num))) (by linarith : 0 < 1 - t) ht0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)] at hsc
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_comm]; linarith
  have hm := mul_lt_mul_of_pos_right (by linarith : (3 / 2 : ℝ) ^ t + (1 / 2 : ℝ) ^ t < 2)
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) t)
  rw [add_mul, ← Real.mul_rpow (by norm_num) (by norm_num), ← Real.mul_rpow (by norm_num) (by norm_num)] at hm
  norm_num at hm
  have h2q : (2 : ℝ) ^ q' = 2 * (2 : ℝ) ^ t := by
    rw [show q' = 1 + t by dsimp [t]; ring, Real.rpow_add (by norm_num), Real.rpow_one]
  linarith

lemma sb_two_rpow_sub_one_le_nine_rpow {q' : ℝ} (hq1 : 1 < q') (hq2 : q' < 2) :
    (2 : ℝ) ^ q' - 1 ≤ (3 : ℝ) ^ (2 * (q' - 1)) := by
  set t : ℝ := q' - 1
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t ≤ 1 := by linarith
  have h2t : (2 : ℝ) ^ t ≤ 1 + t := by
    have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
      (by linarith : 0 ≤ 1 - t) ht0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hc
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]; linarith
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)]
    have h1 := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 4) (by decide)
    have hs : (∑ m ∈ Finset.range 4, (1 : ℝ) ^ m / (m.factorial : ℝ)) = 8 / 3 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    rw [hs] at h1; norm_num at h1; linarith [(abs_lt.mp (lt_of_le_of_lt h1 (by norm_num : _ < (1 / 3 : ℝ)))).2]
  have h3t : 1 + 2 * t ≤ (3 : ℝ) ^ (2 * t) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    nlinarith [hlog3, ht0, Real.add_one_le_exp (Real.log 3 * (2 * t))]
  have h2q : (2 : ℝ) ^ q' = 2 * (2 : ℝ) ^ t := by
    rw [show q' = 1 + t by dsimp [t]; ring, Real.rpow_add (by norm_num), Real.rpow_one]
  linarith

lemma sb_lpNorm_sum_le {α : Type*} [Fintype α] [Nonempty α]
    {ι : Type*} [DecidableEq ι] (S : Finset ι) {q : ℝ} (hq1 : 1 ≤ q) (F : ι → α → ℝ) :
    lpNorm q (fun x => ∑ i ∈ S, F i x) ≤ ∑ i ∈ S, lpNorm q (F i) := by
  have hq_pos : 0 < q := by linarith
  induction S using Finset.induction_on with
  | empty => simp [lpNorm, lpMean, Real.zero_rpow hq_pos.ne', Real.zero_rpow (inv_ne_zero hq_pos.ne')]
  | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (core_lpNorm_triangle hq1 _ _).trans (add_le_add le_rfl ih)

lemma sb_holder_interp_l1_lqp {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) {q q' L1 Mqp : ℝ}
    (hq1 : 1 < q) (hqq' : q < q') (hL1 : 0 ≤ L1) (hMqp : 0 < Mqp)
    (h1 : (∑ x : α, f x) / (Fintype.card α : ℝ) ≤ L1)
    (h2 : ((∑ x : α, (f x) ^ q') / (Fintype.card α : ℝ)) ^ (1 / q') ≤ Mqp) :
    let β : ℝ := q' * (q - 1) / (q * (q' - 1))
    ((∑ x : α, (f x) ^ q) / (Fintype.card α : ℝ)) ^ (1 / q) ≤ L1 ^ (1 - β) * Mqp ^ β := by
  intro β; by_cases hL0 : L1 = 0
  · have hk : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
    have hf0 : ∀ x : α, f x = 0 := fun x => le_antisymm
      ((Finset.single_le_sum (fun y _ => hf y) (Finset.mem_univ x)).trans
        (by rw [hL0, div_le_iff₀ hk, zero_mul] at h1; exact h1)) (hf x)
    have h1mβ : 0 < 1 - β := by
      dsimp [β]; rw [show 1 - q' * (q - 1) / (q * (q' - 1)) = (q' - q) / (q * (q' - 1)) by
        field_simp [(by linarith : q ≠ 0), (by linarith : q' - 1 ≠ 0)]; ring]
      exact div_pos (by linarith) (mul_pos (by linarith) (by linarith))
    simp only [hf0, hL0, Real.zero_rpow (by linarith : q ≠ 0), Finset.sum_const_zero, zero_div,
      Real.zero_rpow (by positivity : (1 : ℝ) / q ≠ 0), Real.zero_rpow h1mβ.ne', zero_mul, le_refl]
  · have hq'_pos : 0 < q' := by linarith
    have h2' : (∑ x : α, (f x) ^ q') / (Fintype.card α : ℝ) ≤ Mqp ^ q' := by
      have hm := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (hf x) q')
        (Nat.cast_nonneg _)) _) h2 hq'_pos.le
      rwa [← Real.rpow_mul (div_nonneg (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (hf x) q')
        (Nat.cast_nonneg _)), one_div_mul_cancel hq'_pos.ne', Real.rpow_one] at hm
    have hinterp := finset_lp_holder_interp_l1_lp (Finset.univ : Finset α) Finset.univ_nonempty f
      (fun x _ => hf x) q q' L1 Mqp hq1 hqq' (lt_of_le_of_ne hL1 (Ne.symm hL0)) hMqp
      (by simpa [div_eq_inv_mul] using h1) (by simpa [div_eq_inv_mul] using h2')
    have heq : (q' - q) / (q * (q' - 1)) = 1 - β := by
      dsimp [β]; field_simp [(by linarith : q ≠ 0), (by linarith : q' - 1 ≠ 0)]; ring
    have hinterp' : ((∑ x : α, (f x) ^ q) / (Fintype.card α : ℝ)) ^ (1 / q) ≤
        Mqp ^ β * L1 ^ (1 - β) := by
      have h0 : ((∑ x : α, (f x) ^ q) / (Fintype.card α : ℝ)) ^ (1 / q) ≤
          Mqp ^ (q' * (q - 1) / (q * (q' - 1))) * L1 ^ ((q' - q) / (q * (q' - 1))) := by
        simpa [Finset.card_univ, div_eq_inv_mul] using hinterp
      rwa [heq] at h0
    simpa [mul_comm] using hinterp'

lemma sb_gap_implies_d_le_b {b d : ℕ} (hgap : (512 * d) ^ 16 ≤ (b / 20) ^ 9) : 40 * d ≤ b := by
  by_cases hd0 : d = 0
  · omega
  · have h1 : (40 * d) ^ 9 ≤ (b / 20) ^ 9 :=
      (Nat.pow_le_pow_left (by omega : 40 * d ≤ 512 * d) 9).trans
        ((Nat.pow_le_pow_right (by omega : 0 < 512 * d) (by decide : 9 ≤ 16)).trans hgap)
    have h2 := (Nat.pow_le_pow_iff_left (by decide : 9 ≠ 0)).mp h1; omega

/-! ## 2. Direct Sub-Budget `ExactPrefixGood` `L^{q'}` Bound (Theorem 1) -/

/-- **Theorem 1 (Sub-budget `ExactPrefixGood` `L^{q'}` polynomial bound, zero `3^d` loss):**
Pointwise smooth/diagonal split of the `ExactPrefixGood` fibre cardinality bound plus
Markov `t = 3/2` tail bound for `l.sum > 6b` on `p = 3`, all `3 ∤ c`, `α = 1`, `1 < q' < 2`,
and `d ≤ b`. -/
theorem p3_a1_pref_subbudget_lq_poly_bound {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c))
    {q' : ℝ} (hq1 : 1 < q') (hq2 : q' < 2) (b d : ℕ) (hb : 1 ≤ b) (hd : d ≤ b) :
    lpNorm q' (p3PrefDensityOnUnit c b d hb) ≤
      (2 / 3 : ℝ) ^ ((q' - 1) / q') *
        ((12 : ℝ) ^ (1 / q') / (1 - (2 : ℝ) ^ (-(2 - q') / q')) * ((b + 1 : ℕ) : ℝ) ^ 2 +
         (6 * ((b + 1 : ℕ) : ℝ) ^ 2) ^ ((q' - 1) / q') *
           ((3 : ℝ) ^ ((q' - 1) * ((b + d : ℕ) : ℝ)) / ((2 : ℝ) ^ q' - 1) ^ b) ^ (1 / q') + 1) := by
  have := neZero_three_pow (b + d)
  have hq'_pos : 0 < q' := by linarith
  have hqm1_pos : 0 < q' - 1 := by linarith
  have hqm1_lt1 : q' - 1 < 1 := by linarith
  set Q : ℝ := (3 : ℝ) ^ (b + d)
  have hQ_pos : 0 < Q := by dsimp [Q]; positivity
  let gDS : ℕ → ℕ → ZMod (3 ^ (b + d)) → ℝ := fun D S w => Q * geomRealTupleExpect b (fun l =>
    if IsExactBucket D l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow (b + d)) l = w then 1 else 0)
  let aDS : ℕ → ℕ → ZMod (3 ^ (b + d)) → ℝ := fun D S w => min (gDS D S w) ((b : ℝ) * (2 : ℝ) ^ D)
  let cDS : ℕ → ℕ → ZMod (3 ^ (b + d)) → ℝ := fun D S w => gDS D S w - aDS D S w
  let gTail : ZMod (3 ^ (b + d)) → ℝ := fun w => Q * geomRealTupleExpect b (fun l =>
    if 6 * b < l.sum ∧ syracIterOffset (halfMod3Pow (b + d)) l = w then 1 else 0)
  let AD : ℕ → ZMod (3 ^ (b + d)) → ℝ := fun D w => ∑ S ∈ Finset.Icc b (6 * b), aDS D S w
  let Afun : ZMod (3 ^ (b + d)) → ℝ := fun w => ∑ D ∈ Finset.range (b + 1), AD D w
  let idx := Finset.range (b + 1) ×ˢ Finset.Icc b (6 * b)
  let Cfun : ZMod (3 ^ (b + d)) → ℝ := fun w => ∑ p ∈ idx, cDS p.1 p.2 w
  let gAll : ZMod (3 ^ (b + d)) → ℝ := fun w => Q * syracIterDist b (b + d) w
  have hgDS_nn : ∀ D S w, 0 ≤ gDS D S w := fun _ _ _ => mul_nonneg hQ_pos.le (geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num)
  have haDS_nn : ∀ D S w, 0 ≤ aDS D S w := fun D S w => le_min (hgDS_nn D S w) (by positivity)
  have hcDS_nn : ∀ D S w, 0 ≤ cDS D S w := fun D S w => sub_nonneg.mpr (min_le_left _ _)
  have hcDS_le_g : ∀ D S w, cDS D S w ≤ gDS D S w := fun D S w => sub_le_self _ (haDS_nn D S w)
  have hgt_nn : ∀ w, 0 ≤ gTail w := fun _ => mul_nonneg hQ_pos.le (geomRealTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num)
  have hdecomp : ∀ w, gAll w = Afun w + Cfun w + gTail w := fun w => by
    have hAC : Afun w + Cfun w = ∑ D ∈ Finset.range (b + 1), ∑ S ∈ Finset.Icc b (6 * b), gDS D S w := by
      dsimp [Afun, AD, Cfun, idx]; rw [Finset.sum_product, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun D _ => by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun S _ => by dsimp [cDS]; ring
    rw [hAC]; dsimp [gAll, syracIterDist, gDS, gTail]
    have hsp : geomRealTupleExpect b (fun l => if syracIterOffset (halfMod3Pow (b + d)) l = w then (1 : ℝ) else 0) =
        (∑ D ∈ Finset.range (b + 1), ∑ S ∈ Finset.Icc b (6 * b), geomRealTupleExpect b (fun l =>
          if IsExactBucket D l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow (b + d)) l = w then 1 else 0)) +
          geomRealTupleExpect b (fun l => if 6 * b < l.sum ∧ syracIterOffset (halfMod3Pow (b + d)) l = w then 1 else 0) := by
      have hinner_eq : ∀ D ∈ Finset.range (b + 1),
          (∑ S ∈ Finset.Icc b (6 * b), geomRealTupleExpect b (fun l =>
            if IsExactBucket D l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow (b + d)) l = w then (1 : ℝ) else 0)) =
          geomRealTupleExpect b (fun l =>
            if IsExactBucket D l ∧ l.sum ≤ 6 * b ∧ syracIterOffset (halfMod3Pow (b + d)) l = w then 1 else 0) := fun D _ => by
        rw [← geomRealTupleExpect_finset_sum_of_bd (Finset.Icc b (6 * b)) b 1 (by norm_num) _ (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
        refine geomRealTupleExpect_congr_len b _ _ fun l hlen hpos => ?_
        by_cases hc' : IsExactBucket D l ∧ l.sum ≤ 6 * b ∧ syracIterOffset (halfMod3Pow (b + d)) l = w
        · rw [Finset.sum_eq_single l.sum (fun _ _ hne => ite_eq_right_iff.mpr fun h => absurd h.2.1.symm hne)
            (fun h => absurd (Finset.mem_Icc.mpr ⟨by rw [← hlen]; simpa using sb_list_take_sum_ge hpos l.length le_rfl, hc'.2.1⟩) h)]; simp [hc']
        · rw [Finset.sum_eq_zero fun S hS => ite_eq_right_iff.mpr fun (h : IsExactBucket D l ∧ l.sum = S ∧ _) =>
            absurd ⟨h.1, h.2.1 ▸ (Finset.mem_Icc.mp hS).2, h.2.2⟩ hc']; simp [hc']
      rw [Finset.sum_congr rfl hinner_eq,
        ← geomRealTupleExpect_finset_sum_of_bd (Finset.range (b + 1)) b 1 (by norm_num) _ (fun _ _ _ _ _ => by split_ifs <;> norm_num),
        ← geomRealTupleExpect_add_of_bd b (b + 1 : ℝ) (by positivity) _ _
          (fun _ _ _ => ⟨Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num,
            (Finset.sum_le_sum fun _ _ => (by split_ifs <;> norm_num : _ ≤ (1 : ℝ))).trans (by simp)⟩)
          (fun _ _ _ => ⟨by split_ifs <;> norm_num, by split_ifs <;> [exact_mod_cast Nat.le_add_left 1 b; positivity]⟩)]
      refine geomRealTupleExpect_congr_len b _ _ fun l hlen hpos => ?_
      by_cases hw : syracIterOffset (halfMod3Pow (b + d)) l = w
      · by_cases h6 : l.sum ≤ 6 * b
        · obtain ⟨d₀, hd₀, hbk₀⟩ := exists_isExactBucket_le (exactPrefixGood_of_ge_len le_rfl hlen hpos)
          have hsd : (∑ D ∈ Finset.range (b + 1), if IsExactBucket D l ∧ l.sum ≤ 6 * b ∧ syracIterOffset (halfMod3Pow (b + d)) l = w then (1 : ℝ) else 0) = 1 := by
            rw [Finset.sum_eq_single d₀ (fun _ _ hne => ite_eq_right_iff.mpr fun h => absurd (isExactBucket_unique h.1 hbk₀) hne) (fun h => absurd hd₀ h)]
            simp [hbk₀, h6, hw]
          rw [show (if 6 * b < l.sum ∧ syracIterOffset (halfMod3Pow (b + d)) l = w then (1 : ℝ) else 0) = 0 by simp [not_lt.mpr h6], add_zero]
          simpa [hw, h6] using hsd.symm
        · simp [hw, h6, show 6 * b < l.sum by omega]
      · simp [hw]
    rw [hsp, mul_add, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  have hgDS_bound : ∀ D S w, gDS D S w ≤ (b : ℝ) * (2 : ℝ) ^ D + Q * (1 / 2 : ℝ) ^ S := fun D S w => by
    let F := (boundedTuples S b).filter (fun l => IsExactBucket D l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow (b + d)) l = w)
    have hce : geomRealTupleExpect b (fun l => if IsExactBucket D l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow (b + d)) l = w then (1 : ℝ) else 0) =
        (F.card : ℝ) * (1 / 2 : ℝ) ^ S := by
      have h1 := geomRealTupleExpect_eq_finset_sum_of_sum_eq b S S le_rfl (fun l => IsExactBucket D l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow (b + d)) l = w)
      rw [show ((boundedTuples S b).filter (fun l => l.sum = S ∧ (IsExactBucket D l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow (b + d)) l = w))).card = F.card by
        congr 1; ext l; simp only [Finset.mem_filter, F]; tauto] at h1
      exact (geomRealTupleExpect_congr_len b _ _ fun l _ _ => by by_cases hc' : IsExactBucket D l ∧ l.sum = S ∧ syracIterOffset (halfMod3Pow (b + d)) l = w <;> simp [hc']).trans h1
    have hcl : (F.card : ℝ) ≤ (b : ℝ) * (2 : ℝ) ^ D * (2 : ℝ) ^ S / Q + 1 :=
      (Nat.cast_le.mpr (Finset.card_le_card fun l hl => by rcases Finset.mem_filter.mp hl with ⟨h1, h2, h3, h4⟩; exact Finset.mem_filter.mpr ⟨h1, h2.1, h3, h4⟩)).trans
        (sb_fiber_card_bound w)
    dsimp [gDS]; rw [hce]
    calc Q * ((F.card : ℝ) * (1 / 2 : ℝ) ^ S)
        ≤ Q * (((b : ℝ) * (2 : ℝ) ^ D * (2 : ℝ) ^ S / Q + 1) * (1 / 2 : ℝ) ^ S) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcl (by positivity)) hQ_pos.le
      _ = (b : ℝ) * (2 : ℝ) ^ D + Q * (1 / 2 : ℝ) ^ S := by
          rw [one_div, inv_pow]; field_simp [show (2 : ℝ) ^ S ≠ 0 by positivity, hQ_pos.ne']
  have hcDS_le_diag : ∀ D S w, cDS D S w ≤ Q * (1 / 2 : ℝ) ^ S := fun D S w => by
    dsimp [cDS, aDS]; by_cases h : gDS D S w ≤ (b : ℝ) * (2 : ℝ) ^ D
    · rw [min_eq_left h, sub_self]; positivity
    · rw [min_eq_right (le_of_not_ge h)]; linarith [hgDS_bound D S w]
  have hsum_gDS_eq : ∀ D S : ℕ, (1 / Q) * ∑ w : ZMod (3 ^ (b + d)), gDS D S w =
      geomRealTupleExpect b (fun l => if IsExactBucket D l ∧ l.sum = S then (1 : ℝ) else 0) := fun D S => by
    dsimp [gDS]; rw [← Finset.mul_sum, ← geomRealTupleExpect_finset_sum_of_bd Finset.univ b 1 (by norm_num) _
      (fun _ _ _ _ _ => by split_ifs <;> norm_num), ← mul_assoc, one_div_mul_cancel hQ_pos.ne', one_mul]
    refine geomRealTupleExpect_congr_len b _ _ fun l _ _ => ?_
    by_cases hls : IsExactBucket D l ∧ l.sum = S
    · rw [Finset.sum_eq_single (syracIterOffset (halfMod3Pow (b + d)) l) (fun _ _ hne => by simp [hls, Ne.symm hne]) (by simp)]; simp [hls]
    · rw [Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.mpr fun h => absurd ⟨h.1, h.2.1⟩ hls]; simp [hls]
  set rA : ℝ := (2 : ℝ) ^ (-(2 - q') / q')
  have hrA_pos : 0 < rA := Real.rpow_pos_of_pos (by norm_num) _
  have hrA_lt1 : rA < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by rw [neg_div]; exact neg_neg_of_pos (div_pos (by linarith) hq'_pos))
  -- Part 1: Smooth part ‖A‖_{L^{q'}}
  have hA_norm : lpNorm q' Afun ≤ (12 : ℝ) ^ (1 / q') / (1 - rA) * ((b + 1 : ℕ) : ℝ) ^ 2 := by
    have hAD_norm : ∀ D ∈ Finset.range (b + 1),
        lpNorm q' (AD D) ≤ (12 : ℝ) ^ (1 / q') * ((b + 1 : ℕ) : ℝ) ^ 2 * rA ^ D := fun D _ => by
      let MD : ℝ := 6 * ((b + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ D
      have hAD_nn : ∀ w, 0 ≤ AD D w := fun w => Finset.sum_nonneg fun S _ => haDS_nn D S w
      have hAD_linf : ∀ w, AD D w ≤ MD := fun w => by
        have hcard : ((Finset.Icc b (6 * b)).card : ℝ) = (5 * b + 1 : ℝ) := by
          rw [Nat.card_Icc]; exact_mod_cast (by omega : 6 * b + 1 - b = 5 * b + 1)
        calc AD D w ≤ ∑ _S ∈ Finset.Icc b (6 * b), ((b : ℝ) * (2 : ℝ) ^ D) := Finset.sum_le_sum fun S _ => min_le_right _ _
          _ = (5 * (b : ℝ) + 1) * (b : ℝ) * (2 : ℝ) ^ D := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
          _ ≤ MD := by dsimp [MD]; push_cast; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) D]
      have hAD_l1 : (1 / Q) * ∑ w, AD D w ≤ 2 * ((b + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(D : ℝ)) := by
        have h1 : (1 / Q) * ∑ w, AD D w ≤ ∑ S ∈ Finset.Icc b (6 * b), (1 / Q) * ∑ w, gDS D S w := by
          dsimp [AD]; rw [Finset.sum_comm, Finset.mul_sum]
          exact Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => min_le_left _ _) (by positivity)
        simp_rw [hsum_gDS_eq D] at h1
        rw [← geomRealTupleExpect_finset_sum_of_bd (Finset.Icc b (6 * b)) b 1 (by norm_num) _ (fun _ _ _ _ _ => by split_ifs <;> norm_num)] at h1
        have h2 := geomRealTupleExpect_mono_of_bd b 1 (by norm_num)
          (fun l => ∑ S ∈ Finset.Icc b (6 * b), if IsExactBucket D l ∧ l.sum = S then (1 : ℝ) else 0)
          (fun l => if IsExactBucket D l then (1 : ℝ) else 0)
          (fun l _ _ => by
            by_cases hbk : IsExactBucket D l
            · by_cases hm : l.sum ∈ Finset.Icc b (6 * b)
              · rw [Finset.sum_eq_single l.sum (fun _ _ hne => by simp [hbk, Ne.symm hne]) (fun h => absurd hm h)]; simp [hbk]
              · rw [Finset.sum_eq_zero fun S hS => by simp [hbk, show l.sum ≠ S from fun h => hm (h ▸ hS)]]; norm_num
            · simp [hbk])
          (fun _ _ _ => by split_ifs <;> norm_num)
          (fun l _ _ => by
            by_cases hbk : IsExactBucket D l
            · by_cases hm : l.sum ∈ Finset.Icc b (6 * b)
              · rw [Finset.sum_eq_single l.sum (fun _ _ hne => by simp [hbk, Ne.symm hne]) (fun h => absurd hm h)]; simp [hbk]
              · rw [Finset.sum_eq_zero fun S hS => by simp [hbk, show l.sum ≠ S from fun h => hm (h ▸ hS)]]; simp [hbk]
            · simp [hbk])
        exact (h1.trans h2).trans (sb_bucket_tail_prob_le hb)
      have hmean_le : lpMean q' (AD D) ≤ 12 * ((b + 1 : ℕ) : ℝ) ^ (2 * q') * (2 : ℝ) ^ (-(2 - q') * (D : ℝ)) := by
        have hpt : ∑ w, |AD D w| ^ q' ≤ MD ^ (q' - 1) * ∑ w, AD D w := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun w _ => ?_
          rw [abs_of_nonneg (hAD_nn w), show (AD D w) ^ q' = (AD D w) ^ (q' - 1) * AD D w by
            calc (AD D w) ^ q' = (AD D w) ^ ((q' - 1) + 1) := by congr 1; ring
              _ = (AD D w) ^ (q' - 1) * (AD D w) ^ (1 : ℝ) := Real.rpow_add_of_nonneg (hAD_nn w) hqm1_pos.le zero_le_one
              _ = (AD D w) ^ (q' - 1) * AD D w := by rw [Real.rpow_one]]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hAD_nn w) (hAD_linf w) hqm1_pos.le) (hAD_nn w)
        have hMD_rpow : MD ^ (q' - 1) ≤ 6 * ((b + 1 : ℕ) : ℝ) ^ (2 * (q' - 1)) * (2 : ℝ) ^ ((q' - 1) * (D : ℝ)) := by
          dsimp [MD]; rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) (by positivity),
            ← Real.rpow_natCast ((b + 1 : ℕ) : ℝ) 2, ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast (2 : ℝ) D, ← Real.rpow_mul (by norm_num)]
          push_cast; rw [mul_comm (D : ℝ) (q' - 1)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hqm1_lt1.le).trans_eq (Real.rpow_one 6))
            (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg (by norm_num) _)
        have hb_pow : ((b + 1 : ℕ) : ℝ) ^ (2 * (q' - 1)) * ((b + 1 : ℕ) : ℝ) ≤ ((b + 1 : ℕ) : ℝ) ^ (2 * q') := by
          conv_lhs => arg 2; rw [← Real.rpow_one ((b + 1 : ℕ) : ℝ)]
          rw [← Real.rpow_add (by positivity)]; exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos b) (by linarith)
        have h2_pow : (2 : ℝ) ^ ((q' - 1) * (D : ℝ)) * (2 : ℝ) ^ (-(D : ℝ)) = (2 : ℝ) ^ (-(2 - q') * (D : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        have hl_eq : lpMean q' (AD D) = (1 / Q) * ∑ w, |AD D w| ^ q' := by unfold lpMean; rw [ZMod.card]; dsimp [Q]; push_cast; ring
        rw [hl_eq]
        calc (1 / Q) * ∑ w, |AD D w| ^ q' ≤ MD ^ (q' - 1) * ((1 / Q) * ∑ w, AD D w) := by
              have := mul_le_mul_of_nonneg_left hpt (by positivity : 0 ≤ 1 / Q)
              exact this.trans_eq (by ring)
          _ ≤ (6 * ((b + 1 : ℕ) : ℝ) ^ (2 * (q' - 1)) * (2 : ℝ) ^ ((q' - 1) * (D : ℝ))) * (2 * ((b + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(D : ℝ))) :=
              mul_le_mul hMD_rpow hAD_l1 (mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => hAD_nn w)) (by positivity)
          _ = 12 * (((b + 1 : ℕ) : ℝ) ^ (2 * (q' - 1)) * ((b + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ ((q' - 1) * (D : ℝ)) * (2 : ℝ) ^ (-(D : ℝ))) := by ring
          _ ≤ 12 * ((b + 1 : ℕ) : ℝ) ^ (2 * q') * (2 : ℝ) ^ (-(2 - q') * (D : ℝ)) := by
              rw [h2_pow]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb_pow (by norm_num)) (by positivity)
      have h2p_pos : 0 < (2 : ℝ) ^ q' - 1 := by linarith [sb_two_rpow_sub_one_gt_three_rpow hq1 hq2, Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (q' - 1)]
      exact (Real.rpow_le_rpow (lpMean_nonneg q' _) hmean_le (by positivity)).trans_eq (by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) (by positivity),
          ← Real.rpow_mul (by positivity), show 2 * q' * (1 / q') = (2 : ℕ) by field_simp [hq'_pos.ne']; norm_num,
          Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast rA D, ← Real.rpow_mul (by norm_num)]
        congr 2; ring)
    have hgeom : ∑ D ∈ Finset.range (b + 1), rA ^ D ≤ 1 / (1 - rA) :=
      (le_div_iff₀' (by linarith)).mpr (by linarith [geom_sum_mul rA (b + 1), pow_nonneg hrA_pos.le (b + 1)])
    calc lpNorm q' Afun ≤ ∑ D ∈ Finset.range (b + 1), lpNorm q' (AD D) := sb_lpNorm_sum_le (Finset.range (b + 1)) hq1.le AD
      _ ≤ (12 : ℝ) ^ (1 / q') * ((b + 1 : ℕ) : ℝ) ^ 2 * ∑ D ∈ Finset.range (b + 1), rA ^ D := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hAD_norm
      _ ≤ (12 : ℝ) ^ (1 / q') * ((b + 1 : ℕ) : ℝ) ^ 2 * (1 / (1 - rA)) := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = _ := by ring
  -- Part 2: Diagonal part ‖C‖_{L^{q'}}
  have hC_norm : lpNorm q' Cfun ≤ (6 * ((b + 1 : ℕ) : ℝ) ^ 2) ^ ((q' - 1) / q') *
      ((3 : ℝ) ^ ((q' - 1) * ((b + d : ℕ) : ℝ)) / ((2 : ℝ) ^ q' - 1) ^ b) ^ (1 / q') := by
    have hidx_pos : (0 : ℝ) < (idx.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨(0, b), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩⟩
    have hidx_le : (idx.card : ℝ) ≤ 6 * ((b + 1 : ℕ) : ℝ) ^ 2 := by
      have hc1 : idx.card = (b + 1) * (5 * b + 1) := by dsimp [idx]; rw [Finset.card_product, Finset.card_range, Nat.card_Icc]; congr 1; omega
      rw [hc1]; push_cast; nlinarith
    have hjen : ∀ w, (Cfun w) ^ q' ≤ (idx.card : ℝ) ^ (q' - 1) * ∑ p ∈ idx, (cDS p.1 p.2 w) ^ q' := fun w => by
      have hj := (convexOn_rpow hq1.le).map_sum_le (t := idx) (w := fun _ => (idx.card : ℝ)⁻¹)
        (p := fun p => cDS p.1 p.2 w) (fun _ _ => inv_nonneg.mpr hidx_pos.le)
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hidx_pos.ne'])
        (fun p _ => Set.mem_Ici.mpr (hcDS_nn p.1 p.2 w))
      simp only [smul_eq_mul, ← Finset.mul_sum] at hj
      have hm := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hidx_pos.le q')
      have hl : (idx.card : ℝ) ^ q' * ((idx.card : ℝ)⁻¹ * Cfun w) ^ q' = (Cfun w) ^ q' := by
        rw [Real.mul_rpow (inv_nonneg.mpr hidx_pos.le) (Finset.sum_nonneg fun p _ => hcDS_nn p.1 p.2 w),
          ← mul_assoc, Real.inv_rpow hidx_pos.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hidx_pos q').ne', one_mul]
      have hr : (idx.card : ℝ) ^ q' * ((idx.card : ℝ)⁻¹ * ∑ p ∈ idx, (cDS p.1 p.2 w) ^ q') =
          (idx.card : ℝ) ^ (q' - 1) * ∑ p ∈ idx, (cDS p.1 p.2 w) ^ q' := by
        rw [← mul_assoc, Real.rpow_sub hidx_pos, Real.rpow_one, div_eq_mul_inv]
      linarith [hm, hl, hr]
    set t : ℝ := (2 : ℝ) ^ (-(q' - 1))
    have ht_pos : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
    have ht_lt1 : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hsum_c : (1 / Q) * ∑ w, ∑ p ∈ idx, (cDS p.1 p.2 w) ^ q' ≤ Q ^ (q' - 1) * (t / (2 - t)) ^ b := by
      have h1 : (1 / Q) * ∑ w, ∑ p ∈ idx, (cDS p.1 p.2 w) ^ q' ≤
          Q ^ (q' - 1) * ∑ S ∈ Finset.Icc b (6 * b), t ^ S * ∑ D ∈ Finset.range (b + 1), (1 / Q) * ∑ w, gDS D S w := by
        rw [Finset.sum_comm, Finset.mul_sum]; dsimp [idx]; rw [Finset.sum_product, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun S _ => ?_; rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun D _ => ?_
        have hpt : ∑ w, (cDS D S w) ^ q' ≤ (Q * (1 / 2 : ℝ) ^ S) ^ (q' - 1) * ∑ w, gDS D S w := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun w _ => ?_
          rw [show (cDS D S w) ^ q' = (cDS D S w) ^ (q' - 1) * cDS D S w by
            calc (cDS D S w) ^ q' = (cDS D S w) ^ ((q' - 1) + 1) := by congr 1; ring
              _ = (cDS D S w) ^ (q' - 1) * (cDS D S w) ^ (1 : ℝ) := Real.rpow_add_of_nonneg (hcDS_nn D S w) hqm1_pos.le zero_le_one
              _ = (cDS D S w) ^ (q' - 1) * cDS D S w := by rw [Real.rpow_one]]
          exact mul_le_mul (Real.rpow_le_rpow (hcDS_nn D S w) (hcDS_le_diag D S w) hqm1_pos.le) (hcDS_le_g D S w) (hcDS_nn D S w) (by positivity)
        have hpow_eq : (Q * (1 / 2 : ℝ) ^ S) ^ (q' - 1) = Q ^ (q' - 1) * t ^ S := by
          rw [Real.mul_rpow hQ_pos.le (by positivity), one_div, inv_pow, Real.inv_rpow (by positivity),
            ← Real.rpow_natCast (2 : ℝ) S, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast t S, ← Real.rpow_mul (by norm_num)]; congr 2; ring
        rw [hpow_eq] at hpt
        calc (1 / Q) * ∑ w, (cDS D S w) ^ q' ≤ (1 / Q) * (Q ^ (q' - 1) * t ^ S * ∑ w, gDS D S w) :=
              mul_le_mul_of_nonneg_left hpt (by positivity)
          _ = Q ^ (q' - 1) * (t ^ S * ((1 / Q) * ∑ w, gDS D S w)) := by ring
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hinner_S : ∀ S ∈ Finset.Icc b (6 * b), ∑ D ∈ Finset.range (b + 1), (1 / Q) * ∑ w, gDS D S w ≤
          geomRealTupleExpect b (fun l => if l.sum = S then (1 : ℝ) else 0) := fun S _ => by
        simp_rw [hsum_gDS_eq]
        rw [← geomRealTupleExpect_finset_sum_of_bd (Finset.range (b + 1)) b 1 (by norm_num) _ (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
        have heq_f : ∀ l, l.length = b → (∀ a ∈ l, 1 ≤ a) →
            (∑ D ∈ Finset.range (b + 1), if IsExactBucket D l ∧ l.sum = S then (1 : ℝ) else 0) = if l.sum = S then 1 else 0 := fun l hlen hpos => by
          by_cases hs : l.sum = S
          · obtain ⟨d₀, hd₀, hbk₀⟩ := exists_isExactBucket_le (exactPrefixGood_of_ge_len le_rfl hlen hpos)
            rw [Finset.sum_eq_single d₀ (fun _ _ hne => by simp [show ¬ IsExactBucket _ l from fun h => hne (isExactBucket_unique h hbk₀)]) (fun h => absurd hd₀ h)]
            simp [hbk₀, hs]
          · simp [hs]
        exact (geomRealTupleExpect_congr_len b _ _ heq_f).le
      have h2 : ∑ S ∈ Finset.Icc b (6 * b), t ^ S * ∑ D ∈ Finset.range (b + 1), (1 / Q) * ∑ w, gDS D S w ≤
          geomRealTupleExpect b (fun l => ∑ S ∈ Finset.Icc b (6 * b), t ^ S * if l.sum = S then (1 : ℝ) else 0) := by
        rw [geomRealTupleExpect_finset_sum_of_bd (Finset.Icc b (6 * b)) b 1 (by norm_num) _
          (fun _ _ _ _ _ => by split_ifs <;> exact ⟨by positivity, by simp [pow_le_one₀ ht_pos.le ht_lt1.le]⟩)]
        exact Finset.sum_le_sum fun S hS => by rw [geomRealTupleExpect_mul_left]; exact mul_le_mul_of_nonneg_left (hinner_S S hS) (by positivity)
      have h3 := geomRealTupleExpect_mono_of_bd b 1 (by norm_num)
        (fun l => ∑ S ∈ Finset.Icc b (6 * b), t ^ S * if l.sum = S then (1 : ℝ) else 0) (fun l => t ^ l.sum)
        (fun l _ _ => by by_cases hm : l.sum ∈ Finset.Icc b (6 * b) <;>
          [rw [Finset.sum_eq_single l.sum (fun _ _ hne => by simp [Ne.symm hne]) (fun h => absurd hm h)];
           rw [Finset.sum_eq_zero fun S hS => by simp [show l.sum ≠ S from fun h => hm (h ▸ hS)]]] <;>
          simp [pow_le_one₀ ht_pos.le ht_lt1.le, pow_nonneg ht_pos.le])
        (fun l _ _ => ⟨pow_nonneg ht_pos.le _, pow_le_one₀ ht_pos.le ht_lt1.le⟩)
        (fun l _ _ => by by_cases hm : l.sum ∈ Finset.Icc b (6 * b) <;>
          [rw [Finset.sum_eq_single l.sum (fun _ _ hne => by simp [Ne.symm hne]) (fun h => absurd hm h)];
           rw [Finset.sum_eq_zero fun S hS => by simp [show l.sum ≠ S from fun h => hm (h ▸ hS)]]] <;>
          simp [pow_nonneg ht_pos.le])
      exact (h2.trans h3).trans_eq (sb_geomRealTupleExpect_pow_sum ht_pos.le (by linarith) b)
    have ht_frac : t / (2 - t) = 1 / ((2 : ℝ) ^ q' - 1) := by
      have h2q : (2 : ℝ) ^ q' = 2 * (2 : ℝ) ^ (q' - 1) := by
        calc (2 : ℝ) ^ q' = (2 : ℝ) ^ (1 + (q' - 1)) := by congr 1; ring
          _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (q' - 1) := Real.rpow_add (by norm_num) _ _
          _ = 2 * (2 : ℝ) ^ (q' - 1) := by rw [Real.rpow_one]
      have hprod : t * (2 : ℝ) ^ (q' - 1) = 1 := by dsimp [t]; rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
      rw [div_eq_div_iff (by linarith) (by linarith [sb_two_rpow_sub_one_gt_three_rpow hq1 hq2, Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (q' - 1)]), one_mul, h2q]
      nlinarith [hprod]
    have hmean_le : lpMean q' Cfun ≤ (6 * ((b + 1 : ℕ) : ℝ) ^ 2) ^ (q' - 1) *
        ((3 : ℝ) ^ ((q' - 1) * ((b + d : ℕ) : ℝ)) / ((2 : ℝ) ^ q' - 1) ^ b) := by
      have hl_eq : lpMean q' Cfun = (1 / Q) * ∑ w, (Cfun w) ^ q' := by
        unfold lpMean; rw [ZMod.card, div_eq_inv_mul, ← one_div]; dsimp [Q]; push_cast; congr 1
        exact Finset.sum_congr rfl fun w _ => by rw [abs_of_nonneg (Finset.sum_nonneg fun p _ => hcDS_nn p.1 p.2 w)]
      rw [hl_eq]
      have h2p_pos : 0 < (2 : ℝ) ^ q' - 1 := by linarith [sb_two_rpow_sub_one_gt_three_rpow hq1 hq2, Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (q' - 1)]
      have hsum_jen : (1 / Q) * ∑ w, (Cfun w) ^ q' ≤
          (idx.card : ℝ) ^ (q' - 1) * ((1 / Q) * ∑ w, ∑ p ∈ idx, (cDS p.1 p.2 w) ^ q') := by
        have h1 : ∑ w, (Cfun w) ^ q' ≤ (idx.card : ℝ) ^ (q' - 1) * ∑ w, ∑ p ∈ idx, (cDS p.1 p.2 w) ^ q' := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w _ => hjen w
        exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / Q)).trans_eq (by ring)
      calc (1 / Q) * ∑ w, (Cfun w) ^ q'
          ≤ (idx.card : ℝ) ^ (q' - 1) * ((1 / Q) * ∑ w, ∑ p ∈ idx, (cDS p.1 p.2 w) ^ q') := hsum_jen
        _ ≤ (6 * ((b + 1 : ℕ) : ℝ) ^ 2) ^ (q' - 1) * (Q ^ (q' - 1) * (t / (2 - t)) ^ b) :=
            mul_le_mul (Real.rpow_le_rpow hidx_pos.le hidx_le hqm1_pos.le) hsum_c
              (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun p _ => Real.rpow_nonneg (hcDS_nn p.1 p.2 _) _))
              (by positivity)
        _ = _ := by
            rw [ht_frac, one_div, inv_pow, ← div_eq_mul_inv]; congr 2; dsimp [Q]
            rw [← Real.rpow_natCast (3 : ℝ) (b + d), ← Real.rpow_mul (by norm_num), mul_comm]
    have h2p_pos : 0 < (2 : ℝ) ^ q' - 1 := by linarith [sb_two_rpow_sub_one_gt_three_rpow hq1 hq2, Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (q' - 1)]
    exact (Real.rpow_le_rpow (lpMean_nonneg q' _) hmean_le (by positivity)).trans_eq (by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]; congr 2; ring)
  -- Part 3: Tail part ‖gTail‖_{L^{q'}} ≤ 1 (Markov t = 3/2)
  have hT_norm : lpNorm q' gTail ≤ 1 := by
    have hl1_t : (1 / Q) * ∑ w, gTail w ≤ (64 / 243 : ℝ) ^ b := by
      dsimp [gTail]; rw [← Finset.mul_sum, ← geomRealTupleExpect_finset_sum_of_bd Finset.univ b 1 (by norm_num) _ (fun _ _ _ _ _ => by split_ifs <;> norm_num)]
      have hws : (fun l => ∑ w : ZMod (3 ^ (b + d)), if 6 * b < l.sum ∧ syracIterOffset (halfMod3Pow (b + d)) l = w then (1 : ℝ) else 0) =
          fun l => if 6 * b < l.sum then 1 else 0 := funext fun l => by
        by_cases h6 : 6 * b < l.sum <;>
          [rw [Finset.sum_eq_single (syracIterOffset (halfMod3Pow (b + d)) l) (fun _ _ hne => by simp [h6, Ne.symm hne]) (by simp)];
           rw [Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.mpr fun h => absurd h.1 h6]] <;> simp [h6]
      rw [hws, ← mul_assoc, one_div_mul_cancel hQ_pos.ne', one_mul]
      have hind := geomRealTupleExpect_indicator_le_prod (m := b) (P := fun l => 6 * b < l.sum)
        (f := fun a => (3 / 2 : ℝ) ^ a) (C := (2 / 3 : ℝ) ^ (6 * b)) (by positivity) (fun _ => by positivity)
        (summable_geomRealExpect_pow_ratio (t := (3 / 2 : ℝ)) (by norm_num) (by norm_num)) fun l _ _ hlt => by
        rw [list_map_pow_prod]; calc (1 : ℝ) = (2 / 3 : ℝ) ^ (6 * b) * (3 / 2 : ℝ) ^ (6 * b) := by rw [← mul_pow]; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hlt.le) (by positivity)
      rw [geomRealExpect_pow_ratio (by norm_num) (by norm_num), show (3 / 2 : ℝ) / (2 - 3 / 2) = (3 : ℝ) by norm_num] at hind
      exact hind.trans_eq (by rw [pow_mul, ← mul_pow]; norm_num)
    have hlinf_t : ∀ w, gTail w ≤ (3 : ℝ) ^ d * (64 / 81 : ℝ) ^ b := fun w => by
      have hsb : ∑ u, gTail u ≤ Q * (64 / 243 : ℝ) ^ b := by
        have := mul_le_mul_of_nonneg_left hl1_t hQ_pos.le; rwa [← mul_assoc, mul_one_div_cancel hQ_pos.ne', one_mul] at this
      exact (Finset.single_le_sum (fun u _ => hgt_nn u) (Finset.mem_univ w)).trans
        (hsb.trans_eq (by dsimp [Q]; rw [pow_add, mul_right_comm ((3 : ℝ) ^ b), ← mul_pow]; norm_num; ring))
    have hmean_le : lpMean q' gTail ≤ 1 := by
      have hpt : ∑ w, |gTail w| ^ q' ≤ ((3 : ℝ) ^ d * (64 / 81 : ℝ) ^ b) ^ (q' - 1) * ∑ w, gTail w := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun w _ => ?_
        rw [abs_of_nonneg (hgt_nn w), show (gTail w) ^ q' = (gTail w) ^ (q' - 1) * gTail w by
          calc (gTail w) ^ q' = (gTail w) ^ ((q' - 1) + 1) := by congr 1; ring
            _ = (gTail w) ^ (q' - 1) * (gTail w) ^ (1 : ℝ) := Real.rpow_add_of_nonneg (hgt_nn w) hqm1_pos.le zero_le_one
            _ = (gTail w) ^ (q' - 1) * gTail w := by rw [Real.rpow_one]]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hgt_nn w) (hlinf_t w) hqm1_pos.le) (hgt_nn w)
      have hbound : ((3 : ℝ) ^ d * (64 / 81 : ℝ) ^ b) ^ (q' - 1) ≤ (3 : ℝ) ^ b :=
        (Real.rpow_le_rpow (by positivity)
          ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (by norm_num))).trans (pow_le_pow_right₀ (by norm_num) hd))
          hqm1_pos.le).trans ((Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hqm1_lt1.le).trans_eq (Real.rpow_one _))
      have hl_eq : lpMean q' gTail = (1 / Q) * ∑ w, |gTail w| ^ q' := by unfold lpMean; rw [ZMod.card]; dsimp [Q]; push_cast; ring
      rw [hl_eq]
      calc (1 / Q) * ∑ w, |gTail w| ^ q' ≤ ((3 : ℝ) ^ d * (64 / 81 : ℝ) ^ b) ^ (q' - 1) * ((1 / Q) * ∑ w, gTail w) := by
            have := mul_le_mul_of_nonneg_left hpt (by positivity : 0 ≤ 1 / Q)
            exact this.trans_eq (by ring)
        _ ≤ (3 : ℝ) ^ b * (64 / 243 : ℝ) ^ b :=
            mul_le_mul hbound hl1_t (mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => hgt_nn w)) (by positivity)
        _ = (64 / 81 : ℝ) ^ b := by rw [← mul_pow]; norm_num
        _ ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    exact (Real.rpow_le_rpow (lpMean_nonneg q' _) hmean_le (by positivity)).trans_eq (Real.one_rpow _)
  -- Combine via Minkowski and transfer from ZMod Q to Haar on units
  have hgAll_norm : lpNorm q' gAll ≤ (12 : ℝ) ^ (1 / q') / (1 - rA) * ((b + 1 : ℕ) : ℝ) ^ 2 +
      (6 * ((b + 1 : ℕ) : ℝ) ^ 2) ^ ((q' - 1) / q') *
        ((3 : ℝ) ^ ((q' - 1) * ((b + d : ℕ) : ℝ)) / ((2 : ℝ) ^ q' - 1) ^ b) ^ (1 / q') + 1 := by
    have : Nonempty (ZMod (3 ^ (b + d))) := ⟨0⟩
    rw [show gAll = fun w => (Afun w + Cfun w) + gTail w from funext hdecomp]
    exact (core_lpNorm_triangle hq1.le _ _).trans (add_le_add ((core_lpNorm_triangle hq1.le _ _).trans (add_le_add hA_norm hC_norm)) hT_norm)
  have hhaar : lpNorm q' (p3PrefDensityOnUnit c b d hb) ≤ (2 / 3 : ℝ) ^ ((q' - 1) / q') * lpNorm q' gAll := by
    have hmean_le : lpMean q' (p3PrefDensityOnUnit c b d hb) ≤ (2 / 3 : ℝ) ^ (q' - 1) * lpMean q' gAll := by
      have hφ_eq := totient_three_pow_eq_two_thirds (b + d) (by omega)
      have hsum_u : ∑ y : P3Unit b × ZMod (3 ^ d), |p3PrefDensityOnUnit c b d hb y| ^ q' ≤
          (2 / 3 : ℝ) ^ q' * ∑ w : ZMod (3 ^ (b + d)), |gAll w| ^ q' := by
        dsimp only [p3PrefDensityOnUnit]
        rw [Fintype.sum_equiv (p3UnitLiftEquiv b d hb) _ (fun z => |p3PrefDensity c b d z.val| ^ q') (fun _ => rfl)]
        refine (core_sum_p3Unit_le (b + d) (fun w => |p3PrefDensity c b d w| ^ q') fun _ => Real.rpow_nonneg (abs_nonneg _) q').trans_eq ?_
        have hconj : ∑ w : ZMod (3 ^ (b + d)), |p3PrefDensity c b d w| ^ q' = ∑ w : ZMod (3 ^ (b + d)), |p3PrefDensity 1 b d w| ^ q' :=
          Fintype.sum_equiv (shMulEquiv hc (b + d)) _ _ fun w => by unfold p3PrefDensity p3PrefDist; simp [shMulEquiv]
        rw [hconj, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
        have he : p3PrefDensity 1 b d w = (2 / 3 : ℝ) * gAll w := by
          unfold p3PrefDensity p3PrefDist; dsimp [gAll]
          rw [hφ_eq, Int.cast_one, show (1 : ZMod (3 ^ (b + d)))⁻¹ = 1 by simp, one_mul]; dsimp [Q]; ring
        rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3), Real.mul_rpow (by norm_num) (abs_nonneg _)]
      unfold lpMean; rw [sh_card_p3Unit_prod b d hb, hφ_eq, ZMod.card]
      calc (∑ y : P3Unit b × ZMod (3 ^ d), |p3PrefDensityOnUnit c b d hb y| ^ q') / ((2 / 3 : ℝ) * Q)
          ≤ ((2 / 3 : ℝ) ^ q' * ∑ w : ZMod (3 ^ (b + d)), |gAll w| ^ q') / ((2 / 3 : ℝ) * Q) := div_le_div_of_nonneg_right hsum_u (by positivity)
        _ = (2 / 3 : ℝ) ^ (q' - 1) * ((∑ w : ZMod (3 ^ (b + d)), |gAll w| ^ q') / ((3 ^ (b + d) : ℕ) : ℝ)) := by
            rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2 / 3), Real.rpow_one]; dsimp [Q]; push_cast; ring
    exact (Real.rpow_le_rpow (lpMean_nonneg q' _) hmean_le (by positivity)).trans_eq (by
      rw [Real.mul_rpow (by positivity) (lpMean_nonneg q' _), ← Real.rpow_mul (by norm_num)]; congr 2; ring)
  exact hhaar.trans (mul_le_mul_of_nonneg_left hgAll_norm (by positivity))

/-- Explicit sub-budget constant `C_sub(q')` for Theorem 1. -/
def subBudgetConst (q' : ℝ) : ℝ :=
  (2 / 3 : ℝ) ^ ((q' - 1) / q') *
    ((12 : ℝ) ^ (1 / q') / (1 - (2 : ℝ) ^ (-(2 - q') / q')) + (6 : ℝ) ^ ((q' - 1) / q') + 1)

lemma subBudgetConst_pos {q' : ℝ} (hq1 : 1 < q') (hq2 : q' < 2) : 0 < subBudgetConst q' := by
  have hrA_lt1 : (2 : ℝ) ^ (-(2 - q') / q') < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by rw [neg_div]; exact neg_neg_of_pos (div_pos (by linarith) (by linarith)))
  dsimp [subBudgetConst]; positivity

lemma p3_a1_pref_subbudget_lq_poly_bound_with_factor {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c))
    {q' : ℝ} (hq1 : 1 < q') (hq2 : q' < 2) (b d : ℕ) (hb : 1 ≤ b) (hd : d ≤ b) :
    lpNorm q' (p3PrefDensityOnUnit c b d hb) ≤
      subBudgetConst q' * ((b + 1 : ℕ) : ℝ) ^ 2 *
        max 1 (((3 : ℝ) ^ ((q' - 1) * ((b + d : ℕ) : ℝ)) / ((2 : ℝ) ^ q' - 1) ^ b) ^ (1 / q')) := by
  have hbase := p3_a1_pref_subbudget_lq_poly_bound hc hq1 hq2 b d hb hd
  have h1_le_b : (1 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast Nat.succ_pos b)
  have hrA_lt1 : (2 : ℝ) ^ (-(2 - q') / q') < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by rw [neg_div]; exact neg_neg_of_pos (div_pos (by linarith) (by linarith)))
  have hbp_le : (6 * ((b + 1 : ℕ) : ℝ) ^ 2) ^ ((q' - 1) / q') ≤ (6 : ℝ) ^ ((q' - 1) / q') * ((b + 1 : ℕ) : ℝ) ^ 2 := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le h1_le_b (by rw [div_le_one (by linarith)]; linarith)).trans_eq (Real.rpow_one _))
      (by positivity)
  set M := max 1 (((3 : ℝ) ^ ((q' - 1) * ((b + d : ℕ) : ℝ)) / ((2 : ℝ) ^ q' - 1) ^ b) ^ (1 / q'))
  have h2p_pos : 0 < (2 : ℝ) ^ q' - 1 := by linarith [sb_two_rpow_sub_one_gt_three_rpow hq1 hq2, Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (q' - 1)]
  have h1 : (12 : ℝ) ^ (1 / q') / (1 - (2 : ℝ) ^ (-(2 - q') / q')) * ((b + 1 : ℕ) : ℝ) ^ 2 ≤
      (12 : ℝ) ^ (1 / q') / (1 - (2 : ℝ) ^ (-(2 - q') / q')) * ((b + 1 : ℕ) : ℝ) ^ 2 * M :=
    le_mul_of_one_le_right (by positivity) (le_max_left _ _)
  have h2 : (6 * ((b + 1 : ℕ) : ℝ) ^ 2) ^ ((q' - 1) / q') *
      ((3 : ℝ) ^ ((q' - 1) * ((b + d : ℕ) : ℝ)) / ((2 : ℝ) ^ q' - 1) ^ b) ^ (1 / q') ≤
      (6 : ℝ) ^ ((q' - 1) / q') * ((b + 1 : ℕ) : ℝ) ^ 2 * M :=
    mul_le_mul hbp_le (le_max_right _ _) (by positivity) (by positivity)
  have h3 : (1 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) ^ 2 * M := h1_le_b.trans (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
  refine hbase.trans ?_; dsimp [subBudgetConst]
  calc _ ≤ (2 / 3 : ℝ) ^ ((q' - 1) / q') *
          ((12 : ℝ) ^ (1 / q') / (1 - (2 : ℝ) ^ (-(2 - q') / q')) * ((b + 1 : ℕ) : ℝ) ^ 2 * M +
           (6 : ℝ) ^ ((q' - 1) / q') * ((b + 1 : ℕ) : ℝ) ^ 2 * M + ((b + 1 : ℕ) : ℝ) ^ 2 * M) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

/-- Sub-budget corollary of Theorem 1 with an explicit `d`-independent constant `C_sub(q')`. -/
theorem p3_a1_pref_subbudget_lq_poly_bound_of_le_budget {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c))
    {q' : ℝ} (hq1 : 1 < q') (hq2 : q' < 2) :
    ∃ C_sub : ℝ, 0 < C_sub ∧ ∀ b d : ℕ, ∀ hb : 1 ≤ b,
      (3 : ℝ) ^ ((q' - 1) * ((b + d : ℕ) : ℝ)) ≤ ((2 : ℝ) ^ q' - 1) ^ b →
      lpNorm q' (p3PrefDensityOnUnit c b d hb) ≤ C_sub * ((b + 1 : ℕ) : ℝ) ^ 2 := by
  refine ⟨subBudgetConst q', subBudgetConst_pos hq1 hq2, fun b d hb hbud => ?_⟩
  have hden_pos : 0 < ((2 : ℝ) ^ q' - 1) ^ b := pow_pos
    (by linarith [sb_two_rpow_sub_one_gt_three_rpow hq1 hq2,
      Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (q' - 1)]) b
  have hd_le_b : d ≤ b := by
    have hbase_nn : 0 ≤ (2 : ℝ) ^ q' - 1 := by
      linarith [sb_two_rpow_sub_one_gt_three_rpow hq1 hq2,
        Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (q' - 1)]
    have h2 : ((2 : ℝ) ^ q' - 1) ^ b ≤ (3 : ℝ) ^ ((q' - 1) * ((2 * b : ℕ) : ℝ)) := by
      have h1 := pow_le_pow_left₀ hbase_nn (sb_two_rpow_sub_one_le_nine_rpow hq1 hq2) b
      refine h1.trans_eq ?_
      rw [← Real.rpow_natCast ((3 : ℝ) ^ (2 * (q' - 1))) b, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    have h4 : (q' - 1) * ((b + d : ℕ) : ℝ) ≤ (q' - 1) * ((2 * b : ℕ) : ℝ) := by
      by_contra hlt; push Not at hlt
      exact absurd (hbud.trans h2) (not_le_of_gt (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) hlt))
    have h6 : b + d ≤ 2 * b := by exact_mod_cast le_of_mul_le_mul_left h4 (by linarith : 0 < q' - 1)
    omega
  have hdiag : ((3 : ℝ) ^ ((q' - 1) * ((b + d : ℕ) : ℝ)) / ((2 : ℝ) ^ q' - 1) ^ b) ^ (1 / q') ≤ 1 :=
    (Real.rpow_le_rpow (by positivity) ((div_le_one hden_pos).mpr hbud) (by positivity)).trans_eq (Real.one_rpow _)
  have hres := p3_a1_pref_subbudget_lq_poly_bound_with_factor hc hq1 hq2 b d hb hd_le_b
  rwa [max_eq_left hdiag, mul_one] at hres

end

end CollatzAnalytic.KrasikovSubBudgetMprefLqBase

/- APAF Bioinformatics | KrasikovSubBudgetMprefLqBase.lean | Approved | 2026-12-28 -/
