/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseCharCore
import CollatzAnalytic.Section7TriangleGeometry
import CollatzAnalytic.Section7WhiteContraction
import CollatzAnalytic.Section7PairCombinators
import CollatzAnalytic.Section7Lemma710LargeTriangles
import CollatzAnalytic.Section7EpochPigeonhole
import CollatzAnalytic.Section7Proposition117
import CollatzAnalytic.TwistedProposition71

/-!
# `CollatzAnalytic.TwistedProposition117`
-/

namespace CollatzAnalytic

open scoped BigOperators
open CollatzLean
noncomputable section

/-- **Twisted Proposition 7.1 (`tao_twisted_proposition_7_1`):**
    Uniformly over all `θ : ℝ`, `‖syracTwistedShiftChar θ n t L (2 * m + rem) ξ‖` is bounded by
    the identical `θ`-independent upper bound `whiteBeta ^ R + ℙ(whiteCount < R)` as Proposition 7.1. -/
theorem tao_twisted_proposition_7_1 (θ : ℝ) (n t L m rem R : ℕ) (htm : t + 2 * m ≤ n)
    (ξ : ZMod (3 ^ n)) :
    ‖syracTwistedShiftChar θ n t L (2 * m + rem) ξ‖ ≤
      whiteBeta ^ R +
        geomPairTupleExpect m (fun cs => if whiteCount n t L ξ cs < R then 1 else 0) := by
  induction m generalizing t L R with
  | zero =>
    have hbd1 := norm_syracTwistedShiftChar_le_one θ n t L (2 * 0 + rem) ξ
    cases R with
    | zero =>
      simp only [pow_zero]
      have h0 : 0 ≤ geomPairTupleExpect 0 (fun cs => if whiteCount n t L ξ cs < 0 then 1 else 0) :=
        geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num
      linarith
    | succ R' =>
      simp only [geomPairTupleExpect, whiteCount, Nat.zero_lt_succ, ↓reduceIte]
      have h0 : 0 ≤ whiteBeta ^ (R' + 1) := pow_nonneg whiteBeta_pos_lt_one.1.le _
      linarith
  | succ m ih =>
    cases R with
    | zero =>
      simp only [pow_zero]
      have hbd1 := norm_syracTwistedShiftChar_le_one θ n t L (2 * (m + 1) + rem) ξ
      have h0 : 0 ≤ geomPairTupleExpect (m + 1)
          (fun cs => if whiteCount n t L ξ cs < 0 then 1 else 0) :=
        geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num
      linarith
    | succ R' =>
      have hpair := syracTwistedShiftChar_pair_le_expect θ n t L m rem (by omega) ξ
      let rest : ℕ → ℝ := fun c => ‖syracTwistedShiftChar θ n (t + 2) (L + c) (2 * m + rem) ξ‖
      let ind : ℕ → ℝ := fun c => geomPairTupleExpect m
        (fun cs => if whiteCount n t L ξ (c :: cs) < R' + 1 then 1 else 0)
      have hrest_bd : ∀ c, 2 ≤ c → 0 ≤ rest c ∧ rest c ≤ 1 := fun c _ =>
        ⟨norm_nonneg _, norm_syracTwistedShiftChar_le_one θ n (t + 2) (L + c) (2 * m + rem) ξ⟩
      have hind_bd : ∀ c, 2 ≤ c → 0 ≤ ind c ∧ ind c ≤ 1 := fun c _ =>
        ⟨geomPairTupleExpect_nonneg fun _ _ _ => by split_ifs <;> norm_num,
         geomPairTupleExpect_le_const m 1 (by norm_num) _
           fun _ _ _ => by split_ifs <;> constructor <;> norm_num⟩
      change ‖syracTwistedShiftChar θ n t L (2 * (m + 1) + rem) ξ‖ ≤
        geomPairExpect (fun c => geomPairFactor n (n - t) L c ξ * rest c) at hpair
      change ‖syracTwistedShiftChar θ n t L (2 * (m + 1) + rem) ξ‖ ≤
        whiteBeta ^ (R' + 1) + geomPairExpect ind
      by_cases hw : isWhite n (n - t) (L + 2) ξ
      · rcases hw with ⟨hk_le, hk13, hwhite⟩
        refine le_trans hpair
          (geomPairExpect_white_step_bound hk_le hk13 ξ hwhite rest ind hrest_bd hind_bd fun s => ?_)
        have hrec := ih (t + 2) (L + (s + 2)) R' (by omega)
        have hwt : isWhite n (n - t) (L + 2) ξ := ⟨hk_le, hk13, hwhite⟩
        have hwc : ∀ cs : List ℕ,
            (if whiteCount n (t + 2) (L + (s + 2)) ξ cs < R' then (1 : ℝ) else 0) =
              (if whiteCount n t L ξ ((s + 2) :: cs) < R' + 1 then (1 : ℝ) else 0) := by
          intro cs
          have hwc_eq : whiteCount n t L ξ ((s + 2) :: cs) =
              1 + whiteCount n (t + 2) (L + (s + 2)) ξ cs := by
            simp [whiteCount, hwt]
          rw [hwc_eq]
          by_cases hc : whiteCount n (t + 2) (L + (s + 2)) ξ cs < R'
          · have hc' : 1 + whiteCount n (t + 2) (L + (s + 2)) ξ cs < R' + 1 := by omega
            simp [hc, hc']
          · have hc' : ¬ (1 + whiteCount n (t + 2) (L + (s + 2)) ξ cs < R' + 1) := by omega
            simp [hc, hc']
        have hcongr : geomPairTupleExpect m
            (fun cs => if whiteCount n (t + 2) (L + (s + 2)) ξ cs < R' then (1 : ℝ) else 0) =
            ind (s + 2) := by
          dsimp [ind]; simp_rw [hwc]
        rwa [hcongr] at hrec
      · refine le_trans hpair
          (geomPairExpect_nonwhite_step_bound ξ rest ind hrest_bd hind_bd fun s => ?_)
        have hrec := ih (t + 2) (L + (s + 2)) (R' + 1) (by omega)
        have hwc : ∀ cs : List ℕ,
            (if whiteCount n (t + 2) (L + (s + 2)) ξ cs < R' + 1 then (1 : ℝ) else 0) =
              (if whiteCount n t L ξ ((s + 2) :: cs) < R' + 1 then (1 : ℝ) else 0) := by
          intro cs
          have hwc_eq : whiteCount n t L ξ ((s + 2) :: cs) =
              whiteCount n (t + 2) (L + (s + 2)) ξ cs := by
            simp [whiteCount, hw]
          rw [hwc_eq]
        have hcongr : geomPairTupleExpect m
            (fun cs => if whiteCount n (t + 2) (L + (s + 2)) ξ cs < R' + 1 then (1 : ℝ) else 0) =
            ind (s + 2) := by
          dsimp [ind]; simp_rw [hwc]
        rwa [hcongr] at hrec

private theorem twProp_whiteCount_append (n t L : ℕ) (ξ : ZMod (3 ^ n)) (cs₁ cs₂ : List ℕ) :
    whiteCount n t L ξ (cs₁ ++ cs₂) =
      whiteCount n t L ξ cs₁ + whiteCount n (t + 2 * cs₁.length) (L + cs₁.sum) ξ cs₂ := by
  induction cs₁ generalizing t L with
  | nil => simp [whiteCount]
  | cons c cs₁ ih =>
    simp only [List.cons_append, whiteCount, List.length_cons, List.sum_cons]
    rw [ih (t + 2) (L + c)]
    have ht : t + 2 + 2 * cs₁.length = t + 2 * (cs₁.length + 1) := by omega
    have hL : L + c + cs₁.sum = L + (c + cs₁.sum) := by omega
    rw [ht, hL]
    ring

private theorem twProp_stageT_eq_two_mul_stageSumM (N s : ℕ) :
    stageT N s = 2 * stageSumM N s := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [stageT, stageSumM]; omega

private theorem twProp_stageT_add_stageK (N s : ℕ) :
    stageT N s + stageK N s = N := by
  induction s with
  | zero => simp [stageT, stageK]
  | succ s ih =>
    simp only [stageT, stageK, stageM]
    have h2m : 2 * ((99 * stageK N s) / 200) ≤ stageK N s := by omega
    omega

private theorem twProp_N_le_hundred_pow_mul_stageK (N s : ℕ) :
    N ≤ 100 ^ s * stageK N s := by
  induction s with
  | zero => simp [stageK]
  | succ s ih =>
    have hstep : stageK N s ≤ 100 * stageK N (s + 1) := by
      simp only [stageK]
      have h100 : 100 * (2 * ((99 * stageK N s) / 200)) ≤ 99 * stageK N s := by omega
      omega
    calc N ≤ 100 ^ s * stageK N s := ih
      _ ≤ 100 ^ s * (100 * stageK N (s + 1)) := Nat.mul_le_mul_left _ hstep
      _ = 100 ^ (s + 1) * stageK N (s + 1) := by ring

private theorem twProp_stageGoodCount_le (N : ℕ) (ξ : ZMod (3 ^ N)) (R_stage s : ℕ) (cs : List ℕ) :
    stageGoodCount N ξ R_stage s cs ≤ s := by
  induction s generalizing cs with
  | zero => exact le_rfl
  | succ s ih =>
    simp only [stageGoodCount]
    have h1 := ih (cs.take (stageSumM N s))
    split_ifs <;> omega

private theorem twProp_stageGoodCount_mul_R_le_whiteCount (N : ℕ) (ξ : ZMod (3 ^ N))
    (R_stage s : ℕ) (cs : List ℕ) (hlen : stageSumM N s ≤ cs.length) :
    stageGoodCount N ξ R_stage s cs * R_stage ≤ whiteCount N 0 0 ξ cs := by
  induction s generalizing cs with
  | zero => simp [stageGoodCount]
  | succ s ih =>
    have hsm_le : stageSumM N s ≤ stageSumM N (s + 1) := by simp [stageSumM]
    have hs_len : stageSumM N s ≤ (cs.take (stageSumM N s)).length := by simp; omega
    have ih' := ih (cs.take (stageSumM N s)) hs_len
    have hp_len : (cs.take (stageSumM N s)).length = stageSumM N s := by simp; omega
    have hsplit : whiteCount N 0 0 ξ cs =
        whiteCount N 0 0 ξ (cs.take (stageSumM N s)) +
          whiteCount N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ (cs.drop (stageSumM N s)) := by
      conv_lhs => rw [← List.take_append_drop (stageSumM N s) cs]
      rw [twProp_whiteCount_append, hp_len, zero_add, zero_add, twProp_stageT_eq_two_mul_stageSumM]
    rw [hsplit]
    simp only [stageGoodCount]
    split_ifs with hR
    · calc (stageGoodCount N ξ R_stage s (cs.take (stageSumM N s)) + 1) * R_stage
          = stageGoodCount N ξ R_stage s (cs.take (stageSumM N s)) * R_stage + R_stage := by ring
        _ ≤ whiteCount N 0 0 ξ (cs.take (stageSumM N s)) +
              whiteCount N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ (cs.drop (stageSumM N s)) :=
            Nat.add_le_add ih' hR
    · calc (stageGoodCount N ξ R_stage s (cs.take (stageSumM N s)) + 0) * R_stage
          = stageGoodCount N ξ R_stage s (cs.take (stageSumM N s)) * R_stage := by ring
        _ ≤ whiteCount N 0 0 ξ (cs.take (stageSumM N s)) +
              whiteCount N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ (cs.drop (stageSumM N s)) :=
            le_trans ih' (Nat.le_add_right _ _)

private theorem twProp_stageProd_eq_pow (N : ℕ) (ξ : ZMod (3 ^ N)) (R_stage : ℕ) (W : ℝ) (s : ℕ)
    (cs : List ℕ) :
    stageProd N ξ R_stage W s cs =
      W ^ (s - stageGoodCount N ξ R_stage s cs) *
        (1 / 2 : ℝ) ^ (stageGoodCount N ξ R_stage s cs) := by
  induction s generalizing cs with
  | zero => simp [stageProd, stageGoodCount]
  | succ s ih =>
    simp only [stageProd, stageGoodCount, stageFactor]
    rw [ih (cs.take (stageSumM N s))]
    set g := stageGoodCount N ξ R_stage s (cs.take (stageSumM N s))
    have hg_le : g ≤ s := twProp_stageGoodCount_le N ξ R_stage s (cs.take (stageSumM N s))
    by_cases hR : R_stage ≤ whiteCount N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ
        (cs.drop (stageSumM N s))
    · have hnot : ¬ whiteCount N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ
          (cs.drop (stageSumM N s)) < R_stage := by omega
      simp only [hR, hnot, ↓reduceIte]
      rw [show (s + 1) - (g + 1) = s - g by omega, pow_succ]
      ring
    · have hlt : whiteCount N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ
          (cs.drop (stageSumM N s)) < R_stage := by omega
      simp only [hR, hlt, ↓reduceIte, add_zero]
      rw [show (s + 1) - g = (s - g) + 1 by omega, pow_succ]
      ring

private theorem twProp_stageProd_bounds (N : ℕ) (ξ : ZMod (3 ^ N)) (R_stage : ℕ) (W : ℝ)
    (hW1 : 1 ≤ W) (s : ℕ) (cs : List ℕ) :
    0 ≤ stageProd N ξ R_stage W s cs ∧ stageProd N ξ R_stage W s cs ≤ W ^ s := by
  rw [twProp_stageProd_eq_pow]
  have h1 : 0 ≤ W ^ (s - stageGoodCount N ξ R_stage s cs) := pow_nonneg (by linarith) _
  have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (stageGoodCount N ξ R_stage s cs) := by positivity
  refine ⟨mul_nonneg h1 h2, ?_⟩
  have ha : W ^ (s - stageGoodCount N ξ R_stage s cs) ≤ W ^ s :=
    pow_le_pow_right₀ hW1 (Nat.sub_le s _)
  have hb : (1 / 2 : ℝ) ^ (stageGoodCount N ξ R_stage s cs) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  calc W ^ (s - stageGoodCount N ξ R_stage s cs) * (1 / 2 : ℝ) ^ (stageGoodCount N ξ R_stage s cs)
      ≤ W ^ s * 1 := mul_le_mul ha hb h2 (pow_nonneg (by linarith) s)
    _ = W ^ s := mul_one _

private theorem twProp_geomPairTupleExpect_append_nonneg_mul (a b : ℕ) (B_F B_G M : ℝ)
    (F : List ℕ → ℝ) (G : List ℕ → List ℕ → ℝ)
    (hF : ∀ cs₁, cs₁.length = a → (∀ c ∈ cs₁, 2 ≤ c) → 0 ≤ F cs₁ ∧ F cs₁ ≤ B_F)
    (hG : ∀ cs₁ cs₂, cs₁.length = a → cs₂.length = b →
      (∀ c ∈ cs₁, 2 ≤ c) → (∀ c ∈ cs₂, 2 ≤ c) → 0 ≤ G cs₁ cs₂ ∧ G cs₁ cs₂ ≤ B_G)
    (hmul : ∀ cs₁, cs₁.length = a → (∀ c ∈ cs₁, 2 ≤ c) →
      geomPairTupleExpect b (fun cs₂ => G cs₁ cs₂) ≤ M)
    (hM0 : 0 ≤ M) :
    geomPairTupleExpect (a + b) (fun cs => F (cs.take a) * G (cs.take a) (cs.drop a)) ≤
      M * geomPairTupleExpect a F := by
  induction a generalizing F G with
  | zero =>
    simp only [zero_add, List.take_zero, List.drop_zero, geomPairTupleExpect]
    have hF0 := hF [] rfl fun _ h => by simp at h
    have hcon : geomPairTupleExpect b (fun cs => F [] * G [] cs) =
        F [] * geomPairTupleExpect b (fun cs => G [] cs) := by
      rw [geomPairTupleExpect_mul_const]
    rw [hcon, mul_comm M (F [])]
    exact mul_le_mul_of_nonneg_left (hmul [] rfl fun _ h => by simp at h) hF0.1
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [geomPairTupleExpect]
    have hB_F : 0 ≤ B_F := by
      have hh := hF (List.replicate (a + 1) 2) List.length_replicate fun x hx => by
        simp at hx; omega
      exact le_trans hh.1 hh.2
    have hB_G : 0 ≤ B_G := by
      have hh := hG (List.replicate (a + 1) 2) (List.replicate b 2)
        List.length_replicate List.length_replicate
        (fun x hx => by simp at hx; omega) (fun x hx => by simp at hx; omega)
      exact le_trans hh.1 hh.2
    have hpt : ∀ c, 2 ≤ c →
        geomPairTupleExpect (a + b) (fun cs =>
          F ((c :: cs).take (a + 1)) * G ((c :: cs).take (a + 1)) ((c :: cs).drop (a + 1))) ≤
        M * geomPairTupleExpect a (fun cs₁ => F (c :: cs₁)) := by
      intro c hc
      have hcon :
          geomPairTupleExpect (a + b) (fun cs =>
            F ((c :: cs).take (a + 1)) * G ((c :: cs).take (a + 1)) ((c :: cs).drop (a + 1))) =
          geomPairTupleExpect (a + b) (fun cs => F (c :: cs.take a) * G (c :: cs.take a) (cs.drop a)) :=
        geomPairTupleExpect_congr_len (a + b) _ _ fun cs _ _ => by
          simp [List.take_succ_cons, List.drop_succ_cons]
      rw [hcon]
      exact ih (fun cs₁ => F (c :: cs₁)) (fun cs₁ cs₂ => G (c :: cs₁) cs₂)
        (fun cs₁ hlen h2 => hF (c :: cs₁) (by simp [hlen])
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2 x hm]))
        (fun cs₁ cs₂ h1 h2 hc1 hc2 => hG (c :: cs₁) cs₂ (by simp [h1]) h2
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact hc1 x hm]) hc2)
        (fun cs₁ hlen h2 => hmul (c :: cs₁) (by simp [hlen])
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2 x hm]))
    let B : ℝ := max (B_F * B_G) (M * B_F)
    have hmono :
        geomPairExpect (fun c => geomPairTupleExpect (a + b) (fun cs =>
          F ((c :: cs).take (a + 1)) * G ((c :: cs).take (a + 1)) ((c :: cs).drop (a + 1)))) ≤
        geomPairExpect (fun c => M * geomPairTupleExpect a (fun cs₁ => F (c :: cs₁))) := by
      refine geomPairExpect_mono_of_bd B
        (fun c hc => geomPairTupleExpect_nonneg fun cs hlen h2 => ?_)
        hpt (fun c hc => ?_)
      · have htlen : ((c :: cs).take (a + 1)).length = a + 1 := by simp; omega
        have hdlen : ((c :: cs).drop (a + 1)).length = b := by simp; omega
        have hc2 : ∀ x ∈ c :: cs, 2 ≤ x := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2 x hm]
        exact mul_nonneg
          (hF ((c :: cs).take (a + 1)) htlen fun x hx => hc2 x (List.mem_of_mem_take hx)).1
          (hG ((c :: cs).take (a + 1)) ((c :: cs).drop (a + 1)) htlen hdlen
            (fun x hx => hc2 x (List.mem_of_mem_take hx))
            (fun x hx => hc2 x (List.mem_of_mem_drop hx))).1
      · have h1 : geomPairTupleExpect a (fun cs₁ => F (c :: cs₁)) ≤ B_F :=
          geomPairTupleExpect_le_const a B_F hB_F _ fun cs₁ hlen h2 =>
            hF (c :: cs₁) (by simp [hlen])
              (fun x hx => by rcases List.mem_cons.mp hx with rfl | hm <;> [exact hc; exact h2 x hm])
        exact le_trans (mul_le_mul_of_nonneg_left h1 hM0) (le_max_right _ _)
    exact le_trans hmono (le_of_eq (geomPairExpect_mul_left M _))

private theorem twProp_stageProd_expect_le_one
    {N R_stage P_exp q : ℕ} {ξ : ZMod (3 ^ N)} (hN1 : 1 ≤ N) (hξ : ¬ 3 ∣ ξ.val)
    (hR1 : 1 ≤ R_stage)
    (hq : ∀ s < q, max (100 + kc710) (2 ^ (P_exp + 24 + Nat.ceil c1_710) + 4 * R_stage + 40) ≤
      Nat.sqrt (Nat.sqrt (Nat.log 2 (stageK N s) + 2))) :
    geomPairTupleExpect (stageSumM N q) (stageProd N ξ R_stage ((2 : ℝ) ^ P_exp) q) ≤ 1 := by
  let W : ℝ := (2 : ℝ) ^ P_exp
  have hW1 : 1 ≤ W := one_le_pow₀ (by norm_num)
  induction q with
  | zero => simp only [stageSumM, stageProd, geomPairTupleExpect]; exact le_rfl
  | succ q ih =>
    have ih' := ih fun s hs => hq s (Nat.lt_succ_of_lt hs)
    have hlast := hq q (Nat.lt_succ_self q)
    simp only [stageSumM]
    have heq :
        geomPairTupleExpect (stageSumM N q + stageM N q) (stageProd N ξ R_stage W (q + 1)) =
          geomPairTupleExpect (stageSumM N q + stageM N q) (fun cs =>
            stageProd N ξ R_stage W q (cs.take (stageSumM N q)) *
              stageFactor N q ((cs.take (stageSumM N q)).sum) ξ R_stage W
                (cs.drop (stageSumM N q))) := rfl
    rw [heq]
    have happ := twProp_geomPairTupleExpect_append_nonneg_mul (stageSumM N q) (stageM N q)
      (W ^ q) W 1 (stageProd N ξ R_stage W q)
      (fun cs₁ cs₂ => stageFactor N q cs₁.sum ξ R_stage W cs₂)
      (fun cs₁ _ _ => twProp_stageProd_bounds N ξ R_stage W hW1 q cs₁)
      (fun _ _ _ _ _ _ => by dsimp only [stageFactor]; split_ifs <;> constructor <;> linarith)
      (fun cs₁ _ _ => by
        have hwhite_shift : ∀ cs₂ : List ℕ,
            whiteCount N (stageT N q) cs₁.sum ξ cs₂ =
              whiteCount N (stageT N q) 0 (ξ * (halfMod3Pow N) ^ cs₁.sum) cs₂ := fun cs₂ => by
          simpa using whiteCount_shift_L N (stageT N q) cs₁.sum 0 ξ cs₂
        have hξ' : ¬ 3 ∣ (ξ * (halfMod3Pow N) ^ cs₁.sum).val :=
          not_three_dvd_mul_halfMod3Pow hN1 hξ
        have hst := stage_whiteCount_le_inv_two_pow (L₀ := 0) hξ'
          (twProp_stageT_add_stageK N q) rfl hR1 hlast
        have hrewrite :
            geomPairTupleExpect (stageM N q) (fun cs₂ => stageFactor N q cs₁.sum ξ R_stage W cs₂) =
              1 / 2 + (W - 1 / 2) * geomPairTupleExpect (stageM N q) (fun cs₂ =>
                if whiteCount N (stageT N q) 0 (ξ * (halfMod3Pow N) ^ cs₁.sum) cs₂ < R_stage
                then (1 : ℝ) else 0) := by
          have hcon :
              geomPairTupleExpect (stageM N q) (fun cs₂ => stageFactor N q cs₁.sum ξ R_stage W cs₂) =
                geomPairTupleExpect (stageM N q) (fun cs₂ =>
                  1 / 2 + (W - 1 / 2) * (if whiteCount N (stageT N q) 0
                    (ξ * (halfMod3Pow N) ^ cs₁.sum) cs₂ < R_stage then (1 : ℝ) else 0)) :=
            geomPairTupleExpect_congr_len (stageM N q) _ _ fun cs₂ _ _ => by
              dsimp only [stageFactor]; rw [hwhite_shift cs₂]; split_ifs <;> ring
          rw [hcon]
          have hadd := geomPairTupleExpect_add_of_bd (stageM N q) W
            (fun _ => (1 / 2 : ℝ))
            (fun cs₂ => (W - 1 / 2) * (if whiteCount N (stageT N q) 0
              (ξ * (halfMod3Pow N) ^ cs₁.sum) cs₂ < R_stage then (1 : ℝ) else 0))
            (fun _ _ _ => ⟨by norm_num, by linarith⟩)
            (fun _ _ _ => by split_ifs <;> constructor <;> linarith)
          rw [hadd, geomPairTupleExpect_const (stageM N q) (1 / 2), geomPairTupleExpect_mul_const]
        rw [hrewrite]
        have hW_sub : 0 ≤ W - 1 / 2 := by linarith
        have hmul_le :
            (W - 1 / 2) * geomPairTupleExpect (stageM N q) (fun cs₂ =>
              if whiteCount N (stageT N q) 0 (ξ * (halfMod3Pow N) ^ cs₁.sum) cs₂ < R_stage
              then (1 : ℝ) else 0) ≤ (W - 1 / 2) * (1 / 2 : ℝ) ^ (P_exp + 1) :=
          mul_le_mul_of_nonneg_left hst hW_sub
        have hW_half : (W - 1 / 2) * (1 / 2 : ℝ) ^ (P_exp + 1) ≤ 1 / 2 := by
          have hW_eq : W * (1 / 2 : ℝ) ^ (P_exp + 1) = 1 / 2 := by
            dsimp [W]; rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
          nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (P_exp + 1) by positivity]
        linarith)
      (by norm_num)
    exact le_trans happ (by linarith)

private theorem twProp_stage_nat_exponent_ineq {A P_exp q g E_low : ℕ}
    (hP : P_exp = 32 * A + 32)
    (hE : E_low ≤ 16 * A * (q + 1)) (h4g : 4 * g ≤ q) (hq : 4 ≤ q) :
    E_low + g ≤ P_exp * (q - g) := by
  have hg_lt : g ≤ q + 1 := by omega
  have h2qm : q + 1 ≤ 2 * (q - g) := by omega
  have h1 : E_low + g ≤ (16 * A + 1) * (q + 1) := by nlinarith
  have h2 : (16 * A + 1) * (q + 1) ≤ 16 * (A + 1) * (q + 1) := by nlinarith
  have h3 : 16 * (A + 1) * (q + 1) ≤ P_exp * (q - g) := by
    have hP_eq : P_exp = 16 * (A + 1) * 2 := by omega
    calc 16 * (A + 1) * (q + 1) ≤ 16 * (A + 1) * (2 * (q - g)) :=
          Nat.mul_le_mul_left (16 * (A + 1)) h2qm
      _ = P_exp * (q - g) := by rw [hP_eq]; ring
  exact le_trans (le_trans h1 h2) h3

private theorem twProp_stage_nat_kr_ineq {A K1 R_stage q E_low : ℕ}
    (hR : R_stage = 128 * K1 * (A + 1) + 1)
    (hE : E_low ≤ 16 * A * (q + 1)) (hq : 4 ≤ q) :
    K1 * E_low ≤ ((q + 1) / 4) * R_stage := by
  have hq8 : q + 1 ≤ 8 * ((q + 1) / 4) := by omega
  calc K1 * E_low ≤ K1 * (16 * A * (q + 1)) := Nat.mul_le_mul_left K1 hE
    _ ≤ K1 * (16 * A * (8 * ((q + 1) / 4))) :=
        Nat.mul_le_mul_left K1 (Nat.mul_le_mul_left (16 * A) hq8)
    _ = ((q + 1) / 4) * (128 * K1 * A) := by ring
    _ ≤ ((q + 1) / 4) * R_stage := by
        refine Nat.mul_le_mul_left ((q + 1) / 4) ?_
        have : 128 * K1 * A ≤ 128 * K1 * (A + 1) + 1 := by nlinarith
        omega

/-- Double-exponential quantitative twisted `3`-adic Fourier decay (`C_out(A) ≤ exp(exp(c₀ * A))`). -/
def DoubleExpTwistedFourierDecay : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ A : ℕ, 1 ≤ A → ∀ N m : ℕ, 1 ≤ N → N ≤ m →
    ∀ ξ : ZMod (3 ^ N), ¬ 3 ∣ ξ.val → ∀ θ : ℝ,
      ‖syracTwistedCharAt θ N m ξ‖ ≤
        Real.exp (Real.exp (c₀ * (A : ℝ))) * (N : ℝ) ^ (-(A : ℝ))

private lemma tao_twisted_proposition_1_17_explicit (K1 A : ℕ) (hK1_le : whiteBeta ^ K1 ≤ 1 / 2) :
    let R_stage : ℕ := 128 * K1 * (A + 1) + 1
    let P_exp : ℕ := 32 * A + 32
    let T_req : ℕ := max (100 + kc710) (2 ^ (P_exp + 24 + Nat.ceil c1_710) + 4 * R_stage + 40)
    let L_cut : ℕ := 2 * (T_req ^ 4 + 2)
    let N₀ : ℕ := 2 ^ (16 * L_cut + 64)
    let C_out : ℝ := max 1 ((N₀ : ℝ) ^ A + (2 : ℝ) ^ (32 * A + 1) + 2)
    ∀ N m : ℕ, 1 ≤ N → N - m ≤ stageK N ((Nat.log 2 N) / 16) →
      ∀ ξ : ZMod (3 ^ N), ¬ 3 ∣ ξ.val → ∀ θ : ℝ,
        ‖syracTwistedCharAt θ N m ξ‖ ≤ C_out * (N : ℝ) ^ (-(A : ℝ)) := by
  intro R_stage P_exp T_req L_cut N₀ C_out N m hN1 hNm ξ hξ θ
  have hred : syracTwistedCharAt θ N m ξ = syracTwistedShiftChar θ N 0 0 m ξ := by
    simp [syracTwistedCharAt, syracTwistedShiftChar]
  by_cases hN_small : N < N₀
  · have h1 : ‖syracTwistedShiftChar θ N 0 0 m ξ‖ ≤ 1 :=
      norm_syracTwistedShiftChar_le_one θ N 0 0 m ξ
    have hN_r : (N : ℝ) ≤ N₀ := by exact_mod_cast hN_small.le
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hpowA : (N : ℝ) ^ (A : ℝ) ≤ (N₀ : ℝ) ^ A := by
      rw [Real.rpow_natCast]; exact pow_le_pow_left₀ hN_pos.le hN_r A
    have hrpow : (1 : ℝ) ≤ (N₀ : ℝ) ^ A * (N : ℝ) ^ (-(A : ℝ)) := by
      rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hN_pos _)]
      exact hpowA
    have hmax : (N₀ : ℝ) ^ A ≤ C_out :=
      le_trans (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (32 * A + 1) + 2 by positivity])
        (le_max_right _ _)
    calc ‖syracTwistedCharAt θ N m ξ‖ = ‖syracTwistedShiftChar θ N 0 0 m ξ‖ := by rw [hred]
      _ ≤ 1 := h1
      _ ≤ (N₀ : ℝ) ^ A * (N : ℝ) ^ (-(A : ℝ)) := hrpow
      _ ≤ C_out * (N : ℝ) ^ (-(A : ℝ)) :=
          mul_le_mul_of_nonneg_right hmax (Real.rpow_nonneg hN_pos.le _)
  · have hN_ge : N₀ ≤ N := Nat.not_lt.mp hN_small
    set q : ℕ := (Nat.log 2 N) / 16
    have hlog_ge : 16 * L_cut + 64 ≤ Nat.log 2 N := by
      by_contra hnot
      have hlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide) N
      have h2 : 2 ^ (Nat.log 2 N + 1) ≤ 2 ^ (16 * L_cut + 64) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hq_ge : 4 ≤ q := by dsimp [q]; omega
    have hLcut_le_q : L_cut ≤ q := by dsimp [q]; omega
    have hstage_req : ∀ s < q, T_req ≤ Nat.sqrt (Nat.sqrt (Nat.log 2 (stageK N s) + 2)) := by
      intro s hs
      have hN_k : 2 ^ (7 * q + L_cut) ≤ 2 ^ (7 * q) * stageK N s := by
        have h100 : 100 ^ s ≤ 2 ^ (7 * q) := by
          calc 100 ^ s ≤ (2 ^ 7) ^ s := Nat.pow_le_pow_left (by decide : 100 ≤ 2 ^ 7) s
            _ = 2 ^ (7 * s) := by rw [← pow_mul]
            _ ≤ 2 ^ (7 * q) := Nat.pow_le_pow_right (by decide) (by omega)
        have h7qL : 7 * q + L_cut ≤ Nat.log 2 N := by dsimp [q] at hLcut_le_q ⊢; omega
        calc 2 ^ (7 * q + L_cut) ≤ 2 ^ Nat.log 2 N := Nat.pow_le_pow_right (by decide) h7qL
          _ ≤ N := Nat.pow_log_le_self 2 (by omega)
          _ ≤ 100 ^ s * stageK N s := twProp_N_le_hundred_pow_mul_stageK N s
          _ ≤ 2 ^ (7 * q) * stageK N s := Nat.mul_le_mul_right _ h100
      rw [pow_add] at hN_k
      have h2L_k : 2 ^ L_cut ≤ stageK N s :=
        Nat.le_of_mul_le_mul_left hN_k (pow_pos (by decide) (7 * q))
      have hLcut_log : L_cut ≤ Nat.log 2 (stageK N s) := by
        by_contra hnot
        have hlt : stageK N s < 2 ^ (Nat.log 2 (stageK N s) + 1) :=
          Nat.lt_pow_succ_log_self (by decide) (stageK N s)
        have h2 : 2 ^ (Nat.log 2 (stageK N s) + 1) ≤ 2 ^ L_cut :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hT4 : T_req ^ 4 ≤ Nat.log 2 (stageK N s) + 2 := by dsimp [L_cut] at hLcut_log; omega
      have hT2 : T_req ^ 2 ≤ Nat.sqrt (Nat.log 2 (stageK N s) + 2) :=
        Nat.le_sqrt.mpr (by calc T_req ^ 2 * T_req ^ 2 = T_req ^ 4 := by ring
          _ ≤ Nat.log 2 (stageK N s) + 2 := hT4)
      exact Nat.le_sqrt.mpr (by calc T_req * T_req = T_req ^ 2 := by ring
        _ ≤ Nat.sqrt (Nat.log 2 (stageK N s) + 2) := hT2)
    let W : ℝ := (2 : ℝ) ^ P_exp
    have hW1 : 1 ≤ W := one_le_pow₀ (by norm_num)
    let m_tot : ℕ := stageSumM N q
    let rem : ℕ := m - 2 * m_tot
    have hm_tot_le : 2 * m_tot ≤ N := by
      rw [← twProp_stageT_eq_two_mul_stageSumM N q]; have := twProp_stageT_add_stageK N q; omega
    have hm_tot_le_m : 2 * m_tot ≤ m := by
      have htk := twProp_stageT_add_stageK N q
      rw [twProp_stageT_eq_two_mul_stageSumM N q] at htk
      change 2 * m_tot + stageK N q = N at htk
      have hgap : N - m ≤ stageK N q := hNm
      omega
    have hm_split : 2 * m_tot + rem = m := by omega
    let R_total : ℕ := ((q + 1) / 4) * R_stage
    have htri := tao_twisted_proposition_7_1 θ N 0 0 m_tot rem R_total (by omega) ξ
    rw [hm_split] at htri
    have hexp_one : geomPairTupleExpect m_tot (stageProd N ξ R_stage W q) ≤ 1 :=
      twProp_stageProd_expect_le_one hN1 hξ (by omega) hstage_req
    let E_low : ℕ := A * (Nat.log 2 N + 1)
    have h_Elow_le : E_low ≤ 16 * A * (q + 1) := by
      have hlog_lt : Nat.log 2 N + 1 ≤ 16 * (q + 1) := by dsimp [q]; omega
      calc E_low = A * (Nat.log 2 N + 1) := rfl
        _ ≤ A * (16 * (q + 1)) := Nat.mul_le_mul_left A hlog_lt
        _ = 16 * A * (q + 1) := by ring
    have h_pt_markov : ∀ cs, cs.length = m_tot → (∀ c ∈ cs, 2 ≤ c) →
        (if whiteCount N 0 0 ξ cs < R_total then (1 : ℝ) else 0) ≤
          (1 / 2 : ℝ) ^ E_low * stageProd N ξ R_stage W q cs := by
      intro cs hlen _
      by_cases hwc : whiteCount N 0 0 ξ cs < R_total
      · simp only [hwc, ↓reduceIte]
        have hgd : stageGoodCount N ξ R_stage q cs * R_stage ≤ whiteCount N 0 0 ξ cs :=
          twProp_stageGoodCount_mul_R_le_whiteCount N ξ R_stage q cs (le_of_eq hlen.symm)
        have hgd_lt : stageGoodCount N ξ R_stage q cs < (q + 1) / 4 := by
          by_contra hnot
          have h1 : ((q + 1) / 4) * R_stage ≤ stageGoodCount N ξ R_stage q cs * R_stage :=
            Nat.mul_le_mul_right R_stage (Nat.not_lt.mp hnot)
          omega
        set g := stageGoodCount N ξ R_stage q cs
        have h4g : 4 * g ≤ q := by omega
        have hexp_nat : E_low + g ≤ P_exp * (q - g) :=
          twProp_stage_nat_exponent_ineq rfl h_Elow_le h4g hq_ge
        have h2pow : (2 : ℝ) ^ (E_low + g) ≤ (2 : ℝ) ^ (P_exp * (q - g)) :=
          pow_le_pow_right₀ (by norm_num) hexp_nat
        rw [twProp_stageProd_eq_pow]
        change (1 : ℝ) ≤ (1 / 2 : ℝ) ^ E_low * (W ^ (q - g) * (1 / 2 : ℝ) ^ g)
        have hW_eq : W ^ (q - g) = (2 : ℝ) ^ (P_exp * (q - g)) := by dsimp [W]; rw [← pow_mul]
        rw [hW_eq, show (1 / 2 : ℝ) ^ E_low = ((2 : ℝ) ^ E_low)⁻¹ by simp [one_div],
          show (1 / 2 : ℝ) ^ g = ((2 : ℝ) ^ g)⁻¹ by simp [one_div]]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (E_low + g) := by positivity
        rw [show ((2 : ℝ) ^ E_low)⁻¹ * ((2 : ℝ) ^ (P_exp * (q - g)) * ((2 : ℝ) ^ g)⁻¹) =
            (2 : ℝ) ^ (P_exp * (q - g)) / (2 : ℝ) ^ (E_low + g) by rw [pow_add]; ring]
        exact (one_le_div hpos).mpr h2pow
      · simp only [hwc, ↓reduceIte]
        exact mul_nonneg (by positivity) (twProp_stageProd_bounds N ξ R_stage W hW1 q cs).1
    have hmarkov_mono :
        geomPairTupleExpect m_tot (fun cs => if whiteCount N 0 0 ξ cs < R_total then (1 : ℝ) else 0) ≤
          (1 / 2 : ℝ) ^ E_low * geomPairTupleExpect m_tot (stageProd N ξ R_stage W q) := by
      have h1 :
          geomPairTupleExpect m_tot (fun cs =>
              if whiteCount N 0 0 ξ cs < R_total then (1 : ℝ) else 0) ≤
            geomPairTupleExpect m_tot (fun cs =>
              (1 / 2 : ℝ) ^ E_low * stageProd N ξ R_stage W q cs) :=
        geomPairTupleExpect_mono_of_bd m_tot (W ^ q) _ _
          (fun _ _ _ => by split_ifs <;> norm_num)
          h_pt_markov
          (fun cs _ _ => le_trans
            (mul_le_mul_of_nonneg_left (twProp_stageProd_bounds N ξ R_stage W hW1 q cs).2 (by positivity))
            (mul_le_of_le_one_left (pow_nonneg (by linarith) q) (pow_le_one₀ (by norm_num) (by norm_num))))
      rw [geomPairTupleExpect_mul_const] at h1; exact h1
    have hmarkov_le :
        geomPairTupleExpect m_tot (fun cs => if whiteCount N 0 0 ξ cs < R_total then (1 : ℝ) else 0) ≤
          (1 / 2 : ℝ) ^ E_low := le_trans hmarkov_mono (mul_le_of_le_one_right (by positivity) hexp_one)
    have hKR_le : K1 * E_low ≤ R_total := twProp_stage_nat_kr_ineq rfl h_Elow_le hq_ge
    have hbeta_le : whiteBeta ^ R_total ≤ (1 / 2 : ℝ) ^ E_low := by
      calc whiteBeta ^ R_total ≤ whiteBeta ^ (K1 * E_low) :=
            pow_le_pow_of_le_one whiteBeta_pos_lt_one.1.le whiteBeta_pos_lt_one.2.le hKR_le
        _ = (whiteBeta ^ K1) ^ E_low := by rw [pow_mul]
        _ ≤ (1 / 2 : ℝ) ^ E_low := pow_le_pow_left₀ (pow_nonneg whiteBeta_pos_lt_one.1.le K1) hK1_le E_low
    have hhalf_rpow : (1 / 2 : ℝ) ^ E_low ≤ (N : ℝ) ^ (-(A : ℝ)) := by
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      have hN_lt : (N : ℝ) < (2 : ℝ) ^ (Nat.log 2 N + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by decide) N
      have h_inv : (1 / 2 : ℝ) ^ (Nat.log 2 N + 1) ≤ (N : ℝ)⁻¹ := by
        rw [show (1 / 2 : ℝ) ^ (Nat.log 2 N + 1) = ((2 : ℝ) ^ (Nat.log 2 N + 1))⁻¹ by simp [one_div]]
        exact inv_anti₀ hN_pos hN_lt.le
      calc (1 / 2 : ℝ) ^ E_low = ((1 / 2 : ℝ) ^ (Nat.log 2 N + 1)) ^ A := by
            dsimp [E_low]; rw [mul_comm, pow_mul]
        _ ≤ ((N : ℝ)⁻¹) ^ A := pow_le_pow_left₀ (by positivity) h_inv A
        _ = (N : ℝ) ^ (-(A : ℝ)) := by rw [Real.rpow_neg hN_pos.le, Real.rpow_natCast, inv_pow]
    have h2_le_Cout : (2 : ℝ) ≤ C_out := by
      have h0 : (0 : ℝ) ≤ (N₀ : ℝ) ^ A + (2 : ℝ) ^ (32 * A + 1) := by positivity
      exact le_trans (by linarith) (le_max_right _ _)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    calc ‖syracTwistedCharAt θ N m ξ‖
        = ‖syracTwistedShiftChar θ N 0 0 m ξ‖ := by rw [hred]
      _ ≤ whiteBeta ^ R_total +
            geomPairTupleExpect m_tot
              (fun cs => if whiteCount N 0 0 ξ cs < R_total then (1 : ℝ) else 0) := htri
      _ ≤ (1 / 2 : ℝ) ^ E_low + (1 / 2 : ℝ) ^ E_low := add_le_add hbeta_le hmarkov_le
      _ ≤ (N : ℝ) ^ (-(A : ℝ)) + (N : ℝ) ^ (-(A : ℝ)) := add_le_add hhalf_rpow hhalf_rpow
      _ = 2 * (N : ℝ) ^ (-(A : ℝ)) := by ring
      _ ≤ C_out * (N : ℝ) ^ (-(A : ℝ)) :=
          mul_le_mul_of_nonneg_right h2_le_Cout (Real.rpow_nonneg hN_pos.le _)

private lemma twProp_two_pow_two_pow_le_exp_exp (m : ℕ) :
    (2 : ℝ) ^ (2 ^ m) ≤ Real.exp (Real.exp (m : ℝ)) := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hm_exp : (2 : ℝ) ^ m ≤ Real.exp (m : ℝ) := by
    calc (2 : ℝ) ^ m ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) h2e m
      _ = Real.exp ((m : ℝ) * 1) := (Real.exp_nat_mul 1 m).symm
      _ = Real.exp (m : ℝ) := by ring_nf
  calc (2 : ℝ) ^ (2 ^ m) ≤ (Real.exp 1) ^ (2 ^ m) := pow_le_pow_left₀ (by norm_num) h2e _
    _ = Real.exp (((2 ^ m : ℕ) : ℝ) * 1) := (Real.exp_nat_mul 1 (2 ^ m)).symm
    _ = Real.exp ((2 : ℝ) ^ m) := by push_cast; ring_nf
    _ ≤ Real.exp (Real.exp (m : ℝ)) := Real.exp_le_exp.mpr hm_exp

/-- **Uniform Twisted Proposition 1.17 (`tao_twisted_proposition_1_17`):**
    For every `A : ℕ`, there exists `C_out > 0` independent of `N, m, ξ, θ` such that
    `‖syracTwistedCharAt θ N m ξ‖ ≤ C_out * (N : ℝ) ^ (-(A : ℝ))` for all `1 ≤ N ≤ m`,
    all primitive frequencies `¬ 3 ∣ ξ.val`, and all real halving-sum twists `θ : ℝ`. -/
theorem tao_twisted_proposition_1_17 : AllLevelTwistedFourierDecay := by
  intro A
  obtain ⟨K_β, hK_β_le⟩ :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one whiteBeta_pos_lt_one.1.le
      whiteBeta_pos_lt_one.2).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)) |>.exists_forall_of_atTop
  set K1 : ℕ := max 1 K_β
  have hK1_le : whiteBeta ^ K1 ≤ 1 / 2 := hK_β_le K1 (le_max_right _ _)
  exact ⟨_, by positivity, fun N m hN1 hNm ξ hξ θ =>
    tao_twisted_proposition_1_17_explicit K1 A hK1_le N m hN1 (by omega) ξ hξ θ⟩

private lemma twProp_succ_le_two_pow : ∀ n : ℕ, n + 1 ≤ 2 ^ n
  | 0 => by norm_num
  | n + 1 => by have := twProp_succ_le_two_pow n; rw [pow_succ]; omega

private lemma twProp_cout_double_exp_bound (A L_cut M D₀ : ℕ)
    (hA1 : 1 ≤ A) (hL1 : 1 ≤ L_cut) (h16L : 16 * L_cut + 64 ≤ 2 ^ (4 * M + 16))
    (hM_eq : M = (32 + D₀) * A) :
    max (1 : ℝ) (((2 ^ (16 * L_cut + 64) : ℕ) : ℝ) ^ A + (2 : ℝ) ^ (32 * A + 1) + 2) ≤
      Real.exp (Real.exp (((4 * (32 + D₀) + 20 : ℕ) : ℝ) * (A : ℝ))) := by
  let N₀ : ℕ := 2 ^ (16 * L_cut + 64)
  have hexp_all : (16 * L_cut + 64) * A + 2 ≤ 2 ^ ((4 * (32 + D₀) + 1) * A + 19) := by
    have hA_pow : A + 1 ≤ 2 ^ A := twProp_succ_le_two_pow A
    have hm1 : (16 * L_cut + 64) * A + 2 ≤ 2 ^ (4 * M + 16) * A + 2 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right A h16L) 2
    have h1 : 2 ≤ 2 ^ (4 * M + 16) := Nat.le_self_pow (by omega) 2
    calc (16 * L_cut + 64) * A + 2 ≤ 2 ^ (4 * M + 16) * A + 2 := hm1
      _ ≤ 2 ^ (4 * M + 16) * (A + 1) := by nlinarith [h1]
      _ ≤ 2 ^ (4 * M + 16) * 2 ^ A := Nat.mul_le_mul_left _ hA_pow
      _ = 2 ^ ((4 * (32 + D₀) + 1) * A + 16) := by
          rw [← pow_add, hM_eq]; congr 1; ring
      _ ≤ 2 ^ ((4 * (32 + D₀) + 1) * A + 19) := Nat.pow_le_pow_right (by decide) (by omega)
  have hN0_eq : (N₀ : ℝ) ^ A = (2 : ℝ) ^ ((16 * L_cut + 64) * A) := by
    dsimp [N₀]; push_cast; rw [← pow_mul]
  have h32_le : (2 : ℝ) ^ (32 * A + 1) + 2 ≤ (N₀ : ℝ) ^ A := by
    rw [hN0_eq]
    have h1 : 32 * A + 2 ≤ (16 * L_cut + 64) * A := by nlinarith
    have h21 : (2 : ℝ) ^ (32 * A + 1) + 2 ≤ (2 : ℝ) ^ (32 * A + 2) := by
      have : (2 : ℝ) ≤ (2 : ℝ) ^ (32 * A + 1) := le_self_pow₀ (by norm_num) (by omega)
      rw [show 32 * A + 2 = (32 * A + 1) + 1 by omega, pow_succ (2 : ℝ) (32 * A + 1)]; linarith
    exact h21.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h1)
  have hCout_le :
      max (1 : ℝ) ((N₀ : ℝ) ^ A + (2 : ℝ) ^ (32 * A + 1) + 2) ≤ (2 : ℝ) ^ ((16 * L_cut + 64) * A + 2) := by
    have hsum_le : (N₀ : ℝ) ^ A + (2 : ℝ) ^ (32 * A + 1) + 2 ≤ (2 : ℝ) ^ ((16 * L_cut + 64) * A + 2) := by
      have h2_le_4 : (2 : ℝ) * (2 : ℝ) ^ ((16 * L_cut + 64) * A) ≤
          4 * (2 : ℝ) ^ ((16 * L_cut + 64) * A) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      calc (N₀ : ℝ) ^ A + (2 : ℝ) ^ (32 * A + 1) + 2 ≤ (N₀ : ℝ) ^ A + (N₀ : ℝ) ^ A := by linarith
        _ = 2 * (2 : ℝ) ^ ((16 * L_cut + 64) * A) := by rw [hN0_eq]; ring
        _ ≤ 4 * (2 : ℝ) ^ ((16 * L_cut + 64) * A) := h2_le_4
        _ = (2 : ℝ) ^ ((16 * L_cut + 64) * A + 2) := by
            rw [pow_add]; norm_num [mul_comm]
    exact max_le (one_le_pow₀ (by norm_num)) hsum_le
  calc max (1 : ℝ) ((N₀ : ℝ) ^ A + (2 : ℝ) ^ (32 * A + 1) + 2)
      ≤ (2 : ℝ) ^ ((16 * L_cut + 64) * A + 2) := hCout_le
    _ ≤ (2 : ℝ) ^ (2 ^ ((4 * (32 + D₀) + 1) * A + 19)) := pow_le_pow_right₀ (by norm_num) hexp_all
    _ ≤ Real.exp (Real.exp (((4 * (32 + D₀) + 1) * A + 19 : ℕ) : ℝ)) :=
        twProp_two_pow_two_pow_le_exp_exp _
    _ ≤ Real.exp (Real.exp (((4 * (32 + D₀) + 20 : ℕ) : ℝ) * (A : ℝ))) := by
        apply Real.exp_le_exp.mpr; apply Real.exp_le_exp.mpr
        have hlin : (4 * (32 + D₀) + 1) * A + 19 ≤ (4 * (32 + D₀) + 20) * A := by nlinarith
        exact_mod_cast hlin

/-- Pure-`Nat` and real lower bounds on `stageK N (⌊log₂ N / 16⌋)`. -/
theorem twProp_stageK_lower_bound {N : ℕ} (hN1 : 1 ≤ N) :
    2 ^ (9 * ((Nat.log 2 N) / 16)) ≤ stageK N ((Nat.log 2 N) / 16) ∧
    (N : ℝ) ^ ((9 : ℝ) / 16) / 512 ≤ (stageK N ((Nat.log 2 N) / 16) : ℝ) := by
  set q : ℕ := (Nat.log 2 N) / 16
  have h1 : 2 ^ (16 * q) ≤ 2 ^ (7 * q) * stageK N q := by
    calc 2 ^ (16 * q) ≤ 2 ^ Nat.log 2 N := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ N := Nat.pow_log_le_self 2 (by omega)
      _ ≤ 100 ^ q * stageK N q := twProp_N_le_hundred_pow_mul_stageK N q
      _ ≤ (2 ^ 7) ^ q * stageK N q := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) q)
      _ = 2 ^ (7 * q) * stageK N q := by rw [← pow_mul]
  have hnat : 2 ^ (9 * q) ≤ stageK N q :=
    Nat.le_of_mul_le_mul_left ((by rw [← pow_add]; congr 1; omega : 2 ^ (16 * q) = 2 ^ (7 * q) * 2 ^ (9 * q)) ▸ h1)
      (pow_pos (by decide) (7 * q))
  refine ⟨hnat, ?_⟩
  have hN_lt : (N : ℝ) ≤ (2 : ℝ) ^ (16 * (q + 1)) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide) N).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hrpow : (N : ℝ) ^ ((9 : ℝ) / 16) ≤ 512 * (2 : ℝ) ^ (9 * q) := by
    calc (N : ℝ) ^ ((9 : ℝ) / 16)
        ≤ ((2 : ℝ) ^ (16 * (q + 1))) ^ ((9 : ℝ) / 16) := Real.rpow_le_rpow (Nat.cast_nonneg N) hN_lt (by norm_num)
      _ = (2 : ℝ) ^ (((16 * (q + 1) : ℕ) : ℝ) * ((9 : ℝ) / 16)) := by rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^ (9 * q + 9) := by rw [show ((16 * (q + 1) : ℕ) : ℝ) * ((9 : ℝ) / 16) = ((9 * q + 9 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      _ = 512 * (2 : ℝ) ^ (9 * q) := by rw [pow_add]; norm_num; ring
  linarith [show (2 : ℝ) ^ (9 * q) ≤ (stageK N q : ℝ) by exact_mod_cast hnat]

/-- **Sub-Gap Double-Exponential Twisted Proposition 1.17 (`tao_twisted_proposition_1_17_double_exp_subgap`):**
    Extends `tao_twisted_proposition_1_17_double_exp` from `N ≤ m` to all
    `N - m ≤ stageK N ((Nat.log 2 N) / 16)` with identical constant `c₀`. -/
theorem tao_twisted_proposition_1_17_double_exp_subgap :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ A : ℕ, 1 ≤ A → ∀ N m : ℕ, 1 ≤ N →
      N - m ≤ stageK N ((Nat.log 2 N) / 16) →
      ∀ ξ : ZMod (3 ^ N), ¬ 3 ∣ ξ.val → ∀ θ : ℝ,
        ‖syracTwistedCharAt θ N m ξ‖ ≤
          Real.exp (Real.exp (c₀ * (A : ℝ))) * (N : ℝ) ^ (-(A : ℝ)) := by
  obtain ⟨K_β, hK_β_le⟩ :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one whiteBeta_pos_lt_one.1.le
      whiteBeta_pos_lt_one.2).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)) |>.exists_forall_of_atTop
  let K1 : ℕ := max 1 K_β
  have hK1_le : whiteBeta ^ K1 ≤ 1 / 2 := hK_β_le K1 (le_max_right _ _)
  let D₀ : ℕ := max (100 + kc710) (max (24 + Nat.ceil c1_710 + 32) (1024 * K1 + 100))
  let c₀ : ℝ := ((4 * (32 + D₀) + 20 : ℕ) : ℝ)
  refine ⟨c₀, by dsimp [c₀]; positivity, fun A hA1 N m hN1 hNm ξ hξ θ => ?_⟩
  let R_stage : ℕ := 128 * K1 * (A + 1) + 1
  let P_exp : ℕ := 32 * A + 32
  let T_req : ℕ := max (100 + kc710) (2 ^ (P_exp + 24 + Nat.ceil c1_710) + 4 * R_stage + 40)
  let L_cut : ℕ := 2 * (T_req ^ 4 + 2)
  let N₀ : ℕ := 2 ^ (16 * L_cut + 64)
  let C_out : ℝ := max 1 ((N₀ : ℝ) ^ A + (2 : ℝ) ^ (32 * A + 1) + 2)
  have h_ex := tao_twisted_proposition_1_17_explicit K1 A hK1_le N m hN1 hNm ξ hξ θ
  let M : ℕ := (32 + D₀) * A
  have hD0_kc : 100 + kc710 ≤ D₀ := le_max_left _ _
  have hD0_p : 24 + Nat.ceil c1_710 + 32 ≤ D₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hD0_K : 1024 * K1 + 100 ≤ D₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hD0_le_M : D₀ ≤ M := by
    calc D₀ = D₀ * 1 := (Nat.mul_one _).symm
      _ ≤ D₀ * A := Nat.mul_le_mul_left D₀ hA1
      _ ≤ (32 + D₀) * A := Nat.mul_le_mul_right A (Nat.le_add_left D₀ 32)
  have h1_lt : 100 + kc710 ≤ 2 ^ M :=
    (le_trans hD0_kc hD0_le_M).trans Nat.lt_two_pow_self.le
  have hP_le : P_exp + 24 + Nat.ceil c1_710 ≤ M := by
    have : 24 + Nat.ceil c1_710 + 32 ≤ D₀ * A := le_trans hD0_p (Nat.le_mul_of_pos_right D₀ hA1)
    dsimp [P_exp, M]; rw [add_mul]; omega
  have hR_le : 4 * R_stage + 40 ≤ 2 ^ M := by
    have hA_mul : 4 * R_stage + 40 ≤ D₀ * A := by
      have hA2 : A + 1 ≤ 2 * A := by omega
      have h1 : 4 * R_stage + 40 = 512 * K1 * (A + 1) + 44 := by dsimp [R_stage]; ring
      have h2 : 512 * K1 * (A + 1) ≤ 1024 * K1 * A := by
        calc 512 * K1 * (A + 1) ≤ 512 * K1 * (2 * A) := Nat.mul_le_mul_left _ hA2
          _ = 1024 * K1 * A := by ring
      have h3 : 1024 * K1 * A + 44 ≤ (1024 * K1 + 100) * A := by
        rw [add_mul]; have h44 : 44 ≤ 100 * A := by omega
        exact Nat.add_le_add_left h44 _
      exact le_trans (by omega) (le_trans h3 (Nat.mul_le_mul_right A hD0_K))
    exact (le_trans hA_mul (Nat.le_trans (Nat.mul_le_mul_right A (Nat.le_add_left D₀ 32))
      Nat.lt_two_pow_self.le))
  have hT_le : T_req ≤ 2 ^ (M + 2) := by
    have hsum : 2 ^ (P_exp + 24 + Nat.ceil c1_710) + (4 * R_stage + 40) ≤ 2 ^ M + 2 ^ M :=
      Nat.add_le_add (Nat.pow_le_pow_right (by decide) hP_le) hR_le
    have h2m2 : 2 ^ M + 2 ^ M ≤ 2 ^ (M + 2) := by
      calc 2 ^ M + 2 ^ M = 2 ^ (M + 1) := by rw [pow_succ]; ring
        _ ≤ 2 ^ (M + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    exact max_le (h1_lt.trans (Nat.pow_le_pow_right (by decide) (by omega))) (by omega)
  have hL_le : L_cut ≤ 2 ^ (4 * M + 11) := by
    have hT4 : T_req ^ 4 ≤ 2 ^ (4 * M + 8) := by
      calc T_req ^ 4 ≤ (2 ^ (M + 2)) ^ 4 := Nat.pow_le_pow_left hT_le 4
        _ = 2 ^ (4 * M + 8) := by rw [← pow_mul]; ring_nf
    calc L_cut = 2 * (T_req ^ 4 + 2) := rfl
      _ ≤ 2 * (2 ^ (4 * M + 8) + 2 ^ (4 * M + 8)) := by
          gcongr; exact (by decide : 2 ≤ 2 ^ 8).trans (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 2 ^ (4 * M + 10) := by rw [pow_succ, pow_succ]; ring
      _ ≤ 2 ^ (4 * M + 11) := Nat.pow_le_pow_right (by decide) (by omega)
  have h16L : 16 * L_cut + 64 ≤ 2 ^ (4 * M + 16) := by
    calc 16 * L_cut + 64 ≤ 2 ^ 4 * 2 ^ (4 * M + 11) + 2 ^ 6 := by
          have : 16 * L_cut ≤ 16 * 2 ^ (4 * M + 11) := Nat.mul_le_mul_left 16 hL_le
          omega
      _ ≤ 2 ^ (4 * M + 15) + 2 ^ (4 * M + 15) := by
          rw [← pow_add]; refine Nat.add_le_add (Nat.pow_le_pow_right (by decide) (by omega))
            (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 2 ^ (4 * M + 16) := by rw [pow_succ]; ring
  have hCout_ee : C_out ≤ Real.exp (Real.exp (c₀ * (A : ℝ))) :=
    twProp_cout_double_exp_bound A L_cut M D₀ hA1 (by dsimp [L_cut]; omega) h16L rfl
  exact h_ex.trans (mul_le_mul_of_nonneg_right hCout_ee (Real.rpow_nonneg (Nat.cast_nonneg N) _))

/-- **Double-Exponential Uniform Twisted Proposition 1.17 (`tao_twisted_proposition_1_17_double_exp`):**
    Refines `tao_twisted_proposition_1_17` with the explicit prefactor `C_out(A) ≤ exp(exp(c₀ * A))`
    obtained by fixing `K₁` once outside `A ≥ 1`. -/
theorem tao_twisted_proposition_1_17_double_exp : DoubleExpTwistedFourierDecay := by
  obtain ⟨c₀, hc0, h⟩ := tao_twisted_proposition_1_17_double_exp_subgap
  exact ⟨c₀, hc0, fun A hA N m hN hNm ξ hξ θ => h A hA N m hN (by omega) ξ hξ θ⟩

end
end CollatzAnalytic

/- APAF Bioinformatics | TwistedProposition117.lean | Approved | 2026-12-07 -/
